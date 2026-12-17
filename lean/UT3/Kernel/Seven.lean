import UT3.Kernel.Geometry
import UT3.Kernel.Lock
import UT3.Kernel.Spread

/-! The complete seven-field ending. A five-field line-free set is enough. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical


def clique (S : Sites) : Grid := fun i j => S i ∧ S j
def Within (T : Sites) (v : Profile) : Prop := ∀ p, ¬T p → v p=0
def Sym (e : Grid) := ∀ i j, e i j ↔ e j i

theorem Sym.both {e : Grid} (h : Sym e) (i j : Sq) : Sym (UT3.Kernel.both e i j) := by
  unfold Sym UT3.Kernel.both erase
  unfold Sym at h
  grind

theorem Within.add {T : Sites} {p : Sq} {v : Profile} (h : Within T v) (hp : T p) :
    Within T (UT3.Kernel.add p v) := by
  intro i ni
  rw [add_other (by grind),h _ ni]

def cageData := [171, 355, 397, 229, 174, 334]
def member (m : Nat) (i : Sq) : Bool := m.testBit i.val
def countCode (m : Nat) := tally (fun i => if member m i then 1 else 0)

set_option maxHeartbeats 4000000 in
theorem cages : ∀ z i : Sq, z≠4 → i≠4 → i≠z →
    ∃ m ∈ cageData, member m i = true ∧ member m 4 = false ∧ member m z = false ∧
      countCode m = 5 ∧ aligns (member m) = false := by
  decide +kernel

theorem cage {a b i : Sq} (ab : a≠b) (centre : a=4 ∨ b=4) (ini : others a b i) :
    ∃ T : Sites, (∀ j, T j → others a b j) ∧ T i ∧ size T = 5 ∧ noLine T := by
  obtain ⟨z,hz,eq⟩ : ∃ z : Sq, z≠4 ∧ ∀ j, others a b j ↔ j≠4 ∧ j≠z := by
    rcases centre with h|h
    · exact ⟨b,by grind,by simp [others,h]⟩
    · exact ⟨a,by grind,by simp [others,h,and_comm]⟩
  obtain ⟨hi,neq⟩ := (eq i).mp ini
  obtain ⟨m,_,mi,m4,mz,nm,ok⟩ := cages z i hz hi neq
  refine ⟨fun j => member m j,?_,mi,?_,?_⟩
  · intro j hj
    rw [eq]
    grind
  · have code (j) : bit (member m j = true) = if member m j then 1 else 0 := by
      cases member m j <;> simp
    simp only [size,code]
    exact nm
  · intro l hl win
    have all := (touch_three l).mp win
    have yes : aligns (member m) = true := List.any_eq_true.mpr ⟨l,hl,by simp [all]⟩
    grind

def choices (e : Grid) (i : Sq) (T : Sites) : Sites :=
  fun p => T p ∧ e i p ∧ e p p

theorem choices_drop {e : Grid} {i k : Sq} {T : Sites} (ok : choices e i T k)
    (ne : i≠k) :
    size (choices (both e i k) i T) + 1 = size (choices e i T) := by
  have eq : choices (both e i k) i T = fun p => choices e i T p ∧ p≠k := by
    funext p
    apply propext
    unfold choices both erase
    grind
  rw [eq,drop_eq ok]

theorem tether {n : Nat} {e : Grid} {i k : Sq} {T : Sites} {B : Goal}
    (sym : Sym e) (spent : ¬e i i) (ti : T i) (ok : choices e i T k)
    (many : n ≤ size (choices e i T))
    (play : Race n (erase e i k) (some k) B) : ∃ v, B v ∧ Within T v := by
  induction n generalizing e k B with
  | zero => exact ⟨nilV,play,by simp [Within,nilV]⟩
  | succ n ih =>
    have ne : i≠k := fun eq => spent (eq.symm ▸ ok.2.1)
    have left := choices_drop ok ne
    have enough : n ≤ size (choices (both e i k) i T) := by omega
    have gone : ¬both e i k i i := fun h => spent h.1.1
    have ki := (sym _ _).mp ok.2.1
    rcases play.at with stop|⟨q,eq,O⟩
    · exact ⟨nilV,stop,by simp [Within,nilV]⟩
    by_cases ri : q=i
    · subst q
      cases n with
      | zero =>
        exact ⟨add k nilV,O.1 rfl,Within.add (by simp [Within,nilV]) ok.1⟩
      | succ n =>
        obtain ⟨r,nr⟩ := pick (Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) enough)
        have other : i≠r := fun h => gone (h.symm ▸ nr.2.1)
        have next := O.next nr.2.1 ⟨r,nr.2.2,by grind⟩
        obtain ⟨v,hv,cap⟩ := ih (sym.both i k) gone nr enough next
        exact ⟨add k v,hv,cap.add ok.1⟩
    by_cases rk : q=k
    · subst q
      have back : erase (erase e i k) k k k i := ⟨⟨ki,by grind⟩,by grind⟩
      have reset := O.here back
      let w := erase (erase (erase e i k) k k) k i
      have symmetric : ∀ r, w i r ↔ w r i := by
        intro r
        have := sym i r
        unfold w erase
        grind
      have no : ¬ w i i := by unfold w erase; grind
      have count : n ≤ size (w i) := by
        apply Nat.le_trans enough
        apply size_mono
        unfold choices both w erase
        grind
      obtain ⟨v,hv,alone⟩ := locked no symmetric count _ reset
      have cap : Within T v := fun j h => alone j (by grind)
      exact ⟨add k v,hv,cap.add ok.1⟩
    have back : erase (erase e i k) k q q k :=
      ⟨⟨(sym _ _).mp eq.1,by grind⟩,by grind⟩
    let w := both e k q
    have re : erase (erase (erase e i k) k q) q k = erase w i k := by
      apply grid_eq
      unfold w both erase
      grind
    have keep : choices w i T = choices e i T := by
      funext j
      apply propext
      unfold choices w both erase
      grind
    have ok' : choices w i T k := by rw [keep]; exact ok
    have play' := O.here back
    rw [re,aim_open (p:=k) (j:=k) (e:=erase w i k) ⟨ok'.2.2,by grind⟩] at play'
    have no : ¬w i i := by unfold w both erase; grind
    obtain ⟨v,hv,cap⟩ := ih (sym.both k q) no ok' (by rw [keep]; omega) play'
    exact ⟨add k v,hv,cap.add ok.1⟩

theorem seven_same {a b i : Sq} {B : Goal} (ne : a≠b) (centre : a=4 ∨ b=4)
    (ini : others a b i)
    (O : Replies 4 (erase (clique (others a b)) i i)
        (aim (erase (clique (others a b)) i i) i) (shift B i)) :
    ∃ v, B v ∧ noLine (fun j => 0 < v j) := by
  obtain ⟨T,sub,ti,num,ok⟩ := cage ne centre ini
  let e := erase (clique (others a b)) i i
  have sym : Sym e := by unfold Sym e erase clique; grind
  have spent : ¬e i i := by simp [e,erase]
  have count : size (choices e i T) = 4 := by
    have d := drop_eq ti
    rw [num] at d
    have eq : size (choices e i T) = size (fun j => T j ∧ j≠i) := by
      apply size_eq
      unfold choices e erase clique
      grind
    omega
  obtain ⟨k,hk⟩ := pick (S:=choices e i T) (by omega)
  have other : i≠k := fun h => spent (h.symm ▸ hk.2.1)
  have next := O.next hk.2.1 ⟨k,hk.2.2,by grind⟩
  obtain ⟨v,hv,hkeep⟩ := tether sym spent ti hk (by omega) next
  have s := hkeep.add ti
  exact ⟨add i v,hv,ok.sub (fun j hj => Classical.byContradiction
    fun z => Nat.ne_of_gt hj (s _ z))⟩

theorem seven_distinct {a b i j : Sq} {B : Goal} (ab : a≠b) (ij : i≠j)
    (ini : others a b i) (inj : others a b j)
    (O : Replies 4 (erase (clique (others a b)) i j)
        (aim (erase (clique (others a b)) i j) j) (shift B i)) :
    ∃ v, B v ∧ noLine (fun p => 0 < v p) := by
  let Z := others a b
  let e := erase (erase (clique Z) i j) j j
  have loop : erase (clique Z) i j j j := ⟨⟨inj,inj⟩,by grind⟩
  have ji : e j i := ⟨⟨⟨inj,ini⟩,by grind⟩,by grind⟩
  have spent : ¬e j j := by simp [e,erase]
  have mirror : ∀ q, q≠i → e j q → e q j := by
    unfold e erase clique
    grind
  have again := O.next loop ⟨i,ji⟩
  rcases sweep spent ji mirror again with ⟨v,hv,hj⟩|⟨D,valid,low,tail⟩
  · refine ⟨add i v,hv,(noLine.pair i j).sub ?_⟩
    intro p hp
    by_cases pi : p=i
    · exact Or.inl pi
    rw [add_other pi] at hp
    exact Or.inr (Classical.byContradiction fun z => Nat.ne_of_gt hp (hj _ z))
  have noti : ¬ D i := fun d => (valid _ d).1 rfl
  let w := erase (clip e j D) j i
  have ii : w i i := by
    have ii : Z i := ini
    unfold w clip e erase clique
    grind
  have no : ¬erase w i i i i := by simp [erase]
  have sym : ∀ q, erase w i i i q ↔ erase w i i q i := by
    unfold w clip e erase clique
    grind
  have ct : 4-(size D+1) ≤ size (erase w i i i) := by
    have num : size Z = 7 := num_others ab
    have d := drop_eq (S:=Z) ini
    have d2 := drop_eq (S:=fun r => Z r ∧ r≠i) (p:=j) ⟨inj,Ne.symm ij⟩
    have lower : size (fun r => (Z r ∧ r≠i) ∧ r≠j) ≤ size (erase w i i i) := by
      apply size_mono
      have : Z i := ini
      unfold w clip e erase clique
      grind
    omega
  obtain ⟨v,hv,alone⟩ := locked no sym ct _ (tail.here ii)
  refine ⟨add i (inc j (size D+1) v),hv,(noLine.pair i j).sub ?_⟩
  intro p hp
  by_cases pi : p=i
  · exact Or.inl pi
  by_cases pj : p=j
  · exact Or.inr pj
  rw [add_other pi,inc_other pj,alone _ pi] at hp
  omega

theorem seven {a b : Sq} (ne : a≠b) (centre : a=4 ∨ b=4) :
    Secure 5 (clique (others a b)) none (fun v => noLine (fun i => 0 < v i)) := by
  intro B play
  rcases play.open with stop|⟨i,j,_,both,O⟩
  · exact ⟨nilV,stop,(noLine.pair 0 1).sub (by simp [nilV])⟩
  by_cases h : i=j
  · subst j
    exact seven_same ne centre both.1 O
  exact seven_distinct ne h both.1 both.2 O

end
end UT3.Kernel
