import UT3.Kernel.Perimeter

/-! A matching on the seven exterior fields. Only a matched pair of extra visits can cost the defence the game. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Ring
open Rim

variable {a b c f g h i j k p q r t x y z : Sq} {m n : Nat} {Z U W S T R : Sites} {v d : Profile}
    {e w F : Grid} {P : Goal}


def col (e : Grid) (i : Sq) : Sites := fun p => e p i

def LastTwo (F : Grid) (v : Profile) : Prop :=
  ∃ i j, ¬F i j ∧ ∀ p, v p ≤ bit (p=i)+bit (p=j)

def Shot (e : Grid) (h : Sq) (T : Sites) : Prop :=
  ∃ p j, allows (aim e h) p ∧ e p j ∧ ¬T j ∧ ∃ q, erase e p j j q

def Plan (e : Grid) (g : Sq) (F : Grid) : Prop :=
  ∃ r j, allows (aim e g) r ∧ e r j ∧
    ∀ i h, allows (aim (erase e r j) j) i → erase e r j i h →
      Shot (erase (erase e r j) i h) h (F i)

structure Matching (Z U : Sites) (b : Sq) (F : Grid) : Prop where
  seven : size Z=7
  three : size U=3
  nb : ¬Z b
  sub : ∀ i, U i → Z i
  sym : Sym F
  degree : ∀ i, size (F i) ≤ 1
  noneB : ∀ i, ¬F b i
  cold : ∃ p q, Z p ∧ Z q ∧ p≠q ∧ (∀ i, ¬F p i) ∧ (∀ i, ¬F q i)
  noLoop : ∀ i, U i → ¬F i i

theorem Matching.notB (s : Matching Z U b F) (i) : ¬F i b :=
  fun t => s.noneB i ((s.sym _ _).mp t)

theorem Matching.unique (s : Matching Z U b F) (rel : F i j) :
    ∀ q, F i q → q=j := fun q h => small_iff.mp (s.degree i) q j h rel

theorem Matching.other (s : Matching Z U b F) (zi : Z i) : i≠b :=
  fun eq => s.nb (eq ▸ zi)

theorem Shot.fromHere (use : e h j) (safe : ¬T j) (room : ∃ q,erase e h j j q) :
    Shot e h T := ⟨h,j,.inr (aim_open use),use,safe,room⟩

theorem Shot.go (use : e h j) (safe : ¬T j) (ne : j≠h)
    (room : 0<size (e j)) : Shot e h T := by
  obtain ⟨q,hq⟩ := pick room
  exact Shot.fromHere use safe ⟨q,hq,fun m => ne m.1⟩

theorem sumOne : add i v p = v p + bit (p=i) := by
  by_cases eq : p=i <;> simp [eq,add]

theorem Shot.one (s : Shot e h (F i)) (O : Replies 1 e (aim e h) (shift P i)) :
    ∃ v, P v ∧ LastTwo F v := by
  obtain ⟨q,j,hq,leg,safe,room⟩ := s
  have play := O.send hq leg room
  rcases play.at with stop|⟨z,_,reply⟩
  · refine ⟨add i nilV,stop,i,j,safe,?_⟩
    intro p
    by_cases pi : p=i <;> simp [add,nilV,pi]
  refine ⟨add i (add j nilV),reply.1 rfl,i,j,safe,?_⟩
  intro p
  rw [sumOne,sumOne]
  unfold nilV
  omega

theorem Plan.tail (s : Matching Z U b F) (plan : Plan e g F) :
    Defend 2 e (aim e g) (LastTwo F) := by
  intro B O
  obtain ⟨r,j,act,leg,reply⟩ := plan
  rcases (O.2 r j act leg).open with stop|⟨i,h,allow,ih,O'⟩
  · exact ⟨nilV,stop,b,b,s.noneB b,fun _ => Nat.zero_le _⟩
  exact (reply i h allow ih).one O'

theorem empty_of_zero (h : size (e i)=0) : emptyRow e i :=
  fun _ he => (Nat.ne_of_gt (size_pos he)) h

theorem lost (use : e i j) (p : Sq) :
    size (erase e i j p)+bit (p=i) = size (e p) := by
  by_cases pi : p=i
  · subst p
    have eq : size (erase e i j i) = size (without (e i) j) := by apply size_eq;intro q;simp [erase,without]
    rw [eq,bit_true rfl,Attack.drop use]
  have eq : erase e i j p = e p := by funext q;simp [erase,pi]
  rw [eq,bit_false pi,Nat.add_zero]

theorem lostCol (use : e i j) (p : Sq) :
    size (col (erase e i j) p)+bit (p=j) = size (col e p) := by
  by_cases pj : p=j
  · subst p
    have eq : size (col (erase e i j) j) = size (without (col e j) i) := by apply size_eq;intro q;simp [col,erase,without]
    rw [eq,bit_true rfl,Attack.drop (show col e j i from use)]
  have eq : col (erase e i j) p = col e p := by funext q;simp [col,erase,pj]
  rw [eq,bit_false pj,Nat.add_zero]

theorem avoid (hn : size S + size T < size R) : ∃ i, R i ∧ ¬S i ∧ ¬T i := by
  have l := union_bound S T
  obtain ⟨i,hi,no⟩ := choose_outside (Nat.lt_of_le_of_lt l hn)
  exact ⟨i,hi,fun h => no (.inl h),fun h => no (.inr h)⟩

theorem two (cnt : size S=2) : ∃ i j, S i ∧ S j ∧ i≠j ∧ ∀ p, S p → p=i ∨ p=j := by
  obtain ⟨i,hi⟩ := pick (S:=S) (by omega)
  have t := Attack.drop hi
  obtain ⟨j,hj,ne⟩ := pick (S:=without S i) (by omega)
  refine ⟨i,j,hi,hj,Ne.symm ne,fun p hp => ?_⟩
  by_cases pi : p=i
  · exact .inl pi
  exact .inr ((small_iff (S:=without S i)).mp (by omega) p j ⟨hp,pi⟩ ⟨hj,ne⟩)

theorem part (d : Profile) (i : Sq) : d i ≤ tally d := by
  have sub := tally_le (f:=fun p => if p=i then d i else 0) (g:=d)
    (by intro p;split <;> grind)
  have eq : tally (fun p => if p=i then d i else 0) = d i := by
    generalize d i = n
    induction n with
    | zero => simp [tally]
    | succ n ih =>
      have plus : (fun p => if p=i then n+1 else 0) =
          (fun p => (if p=i then n else 0) + single i p) := by funext p;simp [single];split <;>simp
      rw [plus,tally_plus,ih,total_unit]
  omega

theorem parts (d : Profile) (ne : i≠j) : d i + d j ≤ tally d := by
  let skip : Profile := fun p => if p=j then 0 else d p
  have h := part skip i
  have a : skip i = d i := by simp [skip,ne]
  let one : Profile := fun p => if p=j then d j else 0
  have c : d j ≤ tally one := by simpa [one] using part one j
  have t : tally d = tally skip + tally one := by
    rw [← tally_plus]
    apply congrArg tally
    funext p
    by_cases e : p=j <;> simp [skip,e,one]
  omega

theorem threeParts (d : Profile) (ne : i≠j) (iq : i≠q) (jq : j≠q) :
    d i + d j + d q ≤ tally d := by
  let one : Profile := fun p => if p=q then d q else 0
  let skip : Profile := fun p => if p=q then 0 else d p
  have h := parts skip ne
  have a : skip i = d i := by simp [skip,iq]
  have b : skip j = d j := by simp [skip,jq]
  have c : d q ≤ tally one := by simpa [one] using part one q
  have t : tally d = tally skip + tally one := by
    rw [← tally_plus]
    apply congrArg tally
    funext p
    by_cases e : p=q <;> simp [skip,e,one]
  omega

/-- State after seven distinct X visits, just before O chooses the
penultimate destination. The common case is a clique and three spokes. -/
structure Seven (e : Grid) (Z U : Sites) (b g : Sq) (d : Profile) (F : Grid)
    : Prop extends Matching Z U b F where
  atG : Z g ∨ g=b
  source : ∀ i j, e i j → Z i ∨ i=b
  dest : ∀ i j, e i j → Z j ∨ j=b
  group : ∀ i, e b i → U i
  turns : tally d = 6
  rows : ∀ i, Z i → size (e i) + d i = 6 + bit (U i)
  hub : size (e b) + d b = 3
  balance : size (col e b) + bit (g=b) = size (e b)
  column : ∀ i, Z i → size (col e i) ≤ size (e i) + 1
  incoming : ∀ i, Z i → size (e i) ≤ size (col e i)+1
  witness : Z g → (∃ j, e g j ∧ (j=g ∨ ¬e j g ∨ j=b)) ∨ emptyRow e g
  shared : ∀ h, Z h → d h + d b = 6 → (g=h ∨ g=b) →
    (¬U h → ¬e h h) ∧ ((¬U h ∨ e b h ∧ e h h) →
      ∀ j, j≠h → e b j → ¬e h j)

end Ring
end
end UT3.Kernel
