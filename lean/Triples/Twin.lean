import Triples.Wheel

namespace Triples
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000

variable {Sq : Type} [Table Sq]
local notation "Sites" => SetV Sq
local notation "Profile" => ProfileV Sq
local notation "Grid" => GridV Sq
local notation "Goal" => GoalV Sq
local notation "Line" => Triple Sq
local notation "lines" => (Table.lines (V:=Sq))
local notation "Dim" => (Table.extra (V:=Sq) + 4)

def fromZ (e : Grid) (a b p : Sq) : Sites := fun i => others a b i ∧ e i p
def intoZ (e : Grid) (a b p : Sq) : Sites := fun i => others a b i ∧ e p i
def extra (e : Grid) (a b : Sq) : Sites := fun i => fromZ e a b b i ∧ ¬e i a

def credit (e : Grid) (a b : Sq) :=
  Dim + 1 + size (fromZ e a b a) + size (fromZ e a b b) + bit (e a b)

structure Twin (e : Grid) (a b f : Sq) (A : Prop) (F : Sites) : Prop where
  ne : a≠b
  atF : f=a ∨ f=b
  aa : ¬e a a
  bb : ¬e b b
  internal : e a b ↔ e b a
  free : ∀ i j, others a b i → others a b j → e i j
  matchZ : ∀ i, others a b i →
    bit (e a i) + bit (e b i) = bit (e i a) + bit (e i b)
  path : size (fromZ e a b a) = size (intoZ e a b a) + bit (f=b)
  left : 0 < size (fromZ e a b a)
  small : A → size (extra e a b) ≤ 1
  /-- An outside field with a prior X mark and a return to a must be
  the field of departure. Its return is the first one used. -/
  early : A → ∀ z, others a b z → ¬F z → e z a →
    f=b ∧ 1 < size (fromZ e a b a) ∧ ∀ y, others a b y → y≠z → e b y → e y b

variable {e : GridV Sq} {a b i j f g c : Sq} {A : Prop} {F : SetV Sq} {n : Nat}

theorem Twin.pathB (s : Twin e a b f A F) :
    size (intoZ e a b b) = size (fromZ e a b b) + bit (f=b) := by
  have total : size (intoZ e a b a) + size (intoZ e a b b) =
      size (fromZ e a b a) + size (fromZ e a b b) := by
    apply eq_on_sum
    intro k
    by_cases ko : others a b k
    · simpa [intoZ,fromZ,ko] using s.matchZ k ko
    · simp [intoZ,fromZ,ko]
  have := s.path
  omega

theorem Twin.open (s : Twin e a b f A F) : ∃ i, e f i := by
  have path := s.path
  have pathb := s.pathB
  have left := s.left
  have ne := s.ne
  rcases s.atF with rfl|rfl
  · rw [bit_false ne,Nat.add_zero] at path
    obtain ⟨k,_,ok⟩ := pick (S:=intoZ e _ _ _) (path ▸ left)
    exact ⟨k,ok⟩
  · rw [bit_true rfl] at pathb
    obtain ⟨k,_,ok⟩ := pick (S:=intoZ e a f f) (by omega)
    exact ⟨k,ok⟩

theorem Twin.inside (s : Twin e a b f A F) (pair : e a b) :
    Twin (both e a b) a b f A F ∧ credit (both e a b) a b + 1 = credit e a b := by
  have ne := s.ne
  have input (p : Sq) : fromZ (both e a b) a b p = fromZ e a b p := by
    funext k
    apply propext
    unfold fromZ both erase others
    grind
  have out (p : Sq) : intoZ (both e a b) a b p = intoZ e a b p := by
    funext k
    apply propext
    unfold intoZ both erase others
    grind
  have ext : extra (both e a b) a b = extra e a b := by
    funext k
    apply propext
    unfold extra fromZ both erase others
    grind
  constructor
  · refine ⟨ne,s.atF,fun t => s.aa t.1.1,fun t => s.bb t.1.1,?_,?_,?_,?_,?_,?_,?_⟩
    · simp [both,erase]
    · intro k l hk hl
      exact ⟨⟨s.free _ _ hk hl,fun x => hk.1 x.1⟩,fun x => hk.2 x.1⟩
    · intro k hk
      have ak := Ne.symm hk.1
      have bk := Ne.symm hk.2
      simpa [both,erase,ak,bk,hk.1,hk.2] using s.matchZ k hk
    · rw [input,out]; exact s.path
    · rw [input]; exact s.left
    · rw [ext]; exact s.small
    · intro ha k hk nk arc
      obtain ⟨eq,wide,rev⟩ := s.early ha k hk nk arc.1.1
      rw [input]
      refine ⟨eq,wide,?_⟩
      intro i hi ne hit
      exact ⟨⟨rev i hi ne hit.1.1,fun z => hi.1 z.1⟩,fun z => hi.2 z.1⟩
  · unfold credit
    rw [input,input,bit_true pair,bit_false (by simp [both,erase] : ¬both e a b a b)]

def turn (e : Grid) (f z g : Sq) := erase (erase e f z) z g

theorem count_turn_out {p : Sq} (atF : f=a ∨ f=b) (z : others a b c)
    (used : e f c) (g : Sq) (atG : g=a ∨ g=b) :
    size (intoZ (turn e f c g) a b p) + bit (f=p) = size (intoZ e a b p) := by
  by_cases eq : f=p
  · subst p
    have eq : intoZ (turn e f c g) a b f = fun k => intoZ e a b f k ∧ k≠c := by
      funext k
      apply propext
      unfold intoZ turn erase
      unfold others at z
      grind
    rw [eq,bit_true rfl]
    exact drop_eq ⟨z,used⟩
  · have same : intoZ (turn e f c g) a b p = intoZ e a b p := by
      funext k
      apply propext
      unfold intoZ turn erase others
      grind
    rw [same,bit_false eq,Nat.add_zero]

theorem count_turn_in {p : Sq} (atF : f=a ∨ f=b) (z : others a b c)
    (used : e c g) :
    size (fromZ (turn e f c g) a b p) + bit (g=p) = size (fromZ e a b p) := by
  by_cases eq : g=p
  · subst p
    have eq : fromZ (turn e f c g) a b g = fun k => fromZ e a b g k ∧ k≠c := by
      funext k
      apply propext
      unfold fromZ turn erase others
      grind
    rw [eq,bit_true rfl]
    exact drop_eq ⟨z,used⟩
  · have same : fromZ (turn e f c g) a b p = fromZ e a b p := by
      funext k
      apply propext
      unfold fromZ turn erase others
      grind
    rw [same,bit_false eq,Nat.add_zero]

theorem Twin.returnable (s : Twin e a b f A F) (z : others a b c) (used : e f c) :
    e c b ∨ e c a := by
  have mh := s.matchZ c z
  by_cases hb : e c b
  · exact Or.inl hb
  by_cases ha : e c a
  · exact Or.inr ha
  rw [bit_false hb,bit_false ha] at mh
  rcases s.atF with rfl|rfl <;> rw [bit_true used] at mh <;> omega

theorem split_bit {a b p : Sq} (ab : a≠b) (h : p=a ∨ p=b) :
    bit (p=a) + bit (p=b) = 1 := by
  rcases h with h|h <;> simp [h,ab,Ne.symm ab]

theorem Twin.outer_step (s : Twin e a b f A F) (z : others a b c)
    (used : e f c) (back : e c g) (atG : g=a ∨ g=b)
    (priority : e c b → g=b)
    (notLast : g=a → 1 < size (fromZ e a b a)) :
    Twin (turn e f c g) a b g A F ∧ credit (turn e f c g) a b + 1 = credit e a b := by
  have ca := z.1
  have cb := z.2
  have ab := s.ne
  have atF := s.atF
  have xi := split_bit ab atF
  have go := split_bit ab atG
  have za := count_turn_in (p:=a) atF z back
  have zb := count_turn_in (p:=b) atF z back
  have az := count_turn_out (p:=a) atF z used g atG
  have path := s.path
  have same : turn e f c g a b = e a b := by simp [turn,erase,Ne.symm ca,Ne.symm cb]
  constructor
  · refine ⟨ab,atG,fun h => s.aa h.1.1,fun h => s.bb h.1.1,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa [turn,erase,cb,ca,Ne.symm ca,Ne.symm cb] using s.internal
    · intro k l hk hl
      have := s.free k l hk hl
      unfold others at hk hl
      unfold turn erase
      grind
    · intro k hk
      have hold := s.matchZ k hk
      have ka := hk.1
      have kb := hk.2
      by_cases key : k=c
      · subst k
        rcases atF with u|u <;> rcases atG with v|v <;>
          subst f <;> subst g <;>
          simp [turn,erase,ab,Ne.symm ab,ca,cb,Ne.symm ca,Ne.symm cb,used,back] at hold ⊢ <;>
          omega
      have af : k≠f := by grind
      simp [turn,erase,Ne.symm ca,Ne.symm cb,key,af]
      exact hold
    · omega
    · have := s.left
      by_cases eq : g=a
      · have := notLast eq; omega
      rw [bit_false eq] at za
      omega
    · intro ha
      apply Nat.le_trans _ (s.small ha)
      apply size_mono
      unfold extra fromZ turn erase others
      grind
    · intro hA x ox bad arc
      obtain ⟨fb,wide,rev⟩ := s.early hA x ox bad arc.1.1
      have gb : g=b := by
        by_cases xc : x=c
        · exact atG.resolve_left fun h => arc.2 ⟨xc,h.symm⟩
        exact priority (rev c z (Ne.symm xc) (fb ▸ used))
      have ga : g≠a := fun eq => ab (eq.symm.trans gb)
      rw [bit_false ga] at za
      refine ⟨gb,by omega,?_⟩
      intro y oy ne hit
      have yn : y≠c := fun eq => hit.1.2 ⟨fb.symm,eq⟩
      exact ⟨⟨rev y oy ne hit.1.1,fun h => cb h.2.symm⟩,fun h => yn h.1⟩
  · unfold credit
    rw [same]
    omega

theorem Twin.final (s : Twin e a b f A F) (z : others a b c)
    (used : e f c) (cb : ¬e c b) (one : size (fromZ e a b a) ≤ 1)
    (time : n+1 ≤ credit e a b) :
    Defend n (erase e f c) (aim (erase e f c) c) (safePair a b A F) := by
  have ca := (s.returnable z used).resolve_left cb
  have diff : different a b c := ⟨s.ne,Ne.symm z.1,Ne.symm z.2⟩
  have atF := s.atF
  have ab := s.ne
  have ac := z.1
  have bc := z.2
  let U := fromZ e a b b
  have sub : ∀ i, U i → outer a b c i := fun i h =>
    ⟨h.1,fun eq => cb (eq ▸ h.2)⟩
  have single (i : Sq) (hi : others a b i) : e i a ↔ i=c := by
    exact ⟨fun h => small_iff.mp one i c ⟨hi,h⟩ ⟨z,ca⟩, fun eq => eq.symm ▸ ca⟩
  have small : A → size U ≤ 1 := by
    intro a'
    apply Nat.le_trans _ (s.small a')
    apply size_mono
    intro i hi
    exact ⟨hi,fun h => (sub _ hi).2 ((single _ hi.1).mp h)⟩
  have no_out (i : Sq) (hi : others a b i) (eh : e a i) : f=a ∧ i=c := by
    have path := s.path
    have pos := size_pos (S:=intoZ e a b a) (p:=i) ⟨hi,eh⟩
    have active : f=a := by
      rcases atF with h|h
      · exact h
      · rw [bit_true h] at path
        omega
    have unit : size (intoZ e a b a) ≤ 1 := by omega
    have hc : intoZ e a b a c := ⟨z,by rw [← active]; exact used⟩
    exact ⟨active,small_iff.mp unit i c ⟨hi,eh⟩ hc⟩
  have rem_a (i : Sq) (hi : others a b i) : ¬ erase e f c a i := by
    rintro ⟨h,k⟩
    obtain ⟨x,y⟩ := no_out _ hi h
    exact k ⟨x.symm,y⟩
  have rem_b (i : Sq) (hi : others a b i) : erase e f c b i ↔ U i := by
    have bal := s.matchZ i hi
    have eq := single i hi
    have no := no_out i hi
    change (e b i ∧ ¬ (b=f ∧ i=c)) ↔ others a b i ∧ e i b
    by_cases ic : i=c
    · subst i
      rcases atF with af|bf
      · rw [af] at used
        simp [used,ca,cb] at bal
        by_cases x : e b c <;> simp [x] at bal <;> grind
      · grind
    have gone : ¬e a i := fun (h : e a i) => ic (no h).2
    have gone2 : ¬e i a := fun (h : e i a) => ic (eq.mp h)
    simp [gone,gone2] at bal
    by_cases p : e b i <;> by_cases q : e i b <;> simp [p,q] at bal <;> grind
  have eq : erase e f c = edge (links (wheel a b U) a b (e a b)) c a := by
    have na : ¬ U a := fun h => h.1.1 rfl
    have nb : ¬ U b := fun h => h.1.2 rfl
    have aa := s.aa
    have bb := s.bb
    have ba := s.internal
    apply grid_eq
    intro i j
    by_cases ia : i=a
    · subst i
      have h := rem_a j
      unfold edge links wheel
      unfold erase others at *
      grind
    by_cases ib : i=b
    · subst i
      have h := rem_b j
      unfold edge links wheel
      unfold erase others at *
      grind
    have hi : others a b i := ⟨ia,ib⟩
    have ii := single i hi
    have fr := s.free i j hi
    have ui : U i ↔ e i b := ⟨fun h => h.2,fun q => ⟨hi,q⟩⟩
    unfold edge links wheel erase
    unfold others at *
    grind
  rw [eq]
  have high (hA : A) : F c := by
    apply Classical.byContradiction
    intro low
    exact Nat.not_le_of_gt (s.early hA c z low ca).2.1 one
  apply rim diff sub small high
  unfold credit at time
  unfold U
  omega

theorem Twin.holds (s : Twin e a b f A F) (time : n ≤ credit e a b) :
    Secure n e (some f) (safePair a b A F) := by
  induction n generalizing e f with
  | zero => exact fun _ play => ⟨nilV,play,safePair.zero a b A⟩
  | succ n ih =>
    intro P play
    rcases play.at with stop|⟨z,hz,O⟩
    · exact ⟨nilV,stop,safePair.zero _ _ _⟩
    have atF := s.atF
    have ne := s.ne
    have claim (w : Grid) (g : Sq) (inv : Twin w a b g A F)
        (cost : credit w a b + 1 = credit e a b)
        (again : Race n w (aim w g) (shift P f)) :
        ∃ v, P v ∧ safePair a b A F v := by
      obtain ⟨x,hx⟩ := inv.open
      rw [aim_open hx] at again
      obtain ⟨v,hv,ok⟩ := ih inv (by omega) _ again
      exact ⟨add f v,hv,ok.add atF⟩
    by_cases outer : others a b z
    · have proceed (g : Sq) (hg : e z g) (gB : g=a ∨ g=b)
          (pr : e z b → g=b) (remain : g=a → 1 < size (fromZ e a b a)) :
          ∃ v, P v ∧ safePair a b A F v := by
        obtain ⟨inv,cost⟩ := s.outer_step outer hz hg gB pr remain
        exact claim _ _ inv cost (O.here ⟨hg,by unfold others at outer; grind⟩)
      by_cases back : e z b
      · exact proceed b back (.inr rfl) (by simp) (by grind)
      by_cases last : size (fromZ e a b a) ≤ 1
      · obtain ⟨v,hv,ok⟩ := s.final outer hz back last time _ O
        exact ⟨add f v,hv,ok.add atF⟩
      exact proceed a ((s.returnable outer hz).resolve_left back) (.inl rfl)
        (by grind) (by omega)
    have aa := s.aa
    have bb := s.bb
    have link := s.internal
    unfold others at outer
    have eab : e a b := by grind
    have eba : e b a := link.mp eab
    obtain ⟨inv,cost⟩ := s.inside eab
    rcases atF with u|u
    · subst f
      have : z=b := by grind
      subst z
      exact claim _ _ inv cost (O.here ⟨eba,by grind⟩)
    · subst f
      have : z=a := by grind
      subst z
      have flip : both e a b = both e b a := by
        apply grid_eq
        unfold both erase
        grind
      rw [flip] at inv cost
      exact claim _ _ inv cost (O.here ⟨eab,by grind⟩)


end
end Triples
