import UT3.Kernel.Pressure

/-! Prior to the first use of a spot off three non-collinear labels, no field is won by X. This uses actual board moves. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Three
open Guard Late

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L : Sites}
    {v : Profile} {e w : Grid} {B : Goal} {u : Board} {z' : Tile} {o : Option Sq} {turn : Bool}

theorem raw_min {ls : List Line}
    (price : ∀ r ∈ ls, m ≤ triple (spotCost z') r) (le : m ≤ n) :
    m ≤ raw z' ls n := by
  induction ls generalizing n with
  | nil => exact le
  | cons r rs ih =>
    exact ih (fun a ha => price _ (.tail _ ha))
      (Nat.le_min.mpr ⟨le,price r (List.mem_cons_self)⟩)

theorem min_price (no : owner z' ≠ 1)
    (price : ∀ r ∈ lines, n ≤ triple (spotCost z') r) (le : n ≤ 32) :
    n ≤ cost z' := by
  rw [show cost z' = smallCost z' from infoCost.property z']
  rw [smallCost,ite_eq_right no]
  split
  · exact le
  exact raw_min price le

theorem low_cost (no : owner z' ≠ 1)
    (safe : noLine (fun i => digit z' i=1)) : 1 ≤ cost z' := by
  apply min_price no _ (by decide)
  intro r hr
  by_cases a : 1 ≤ triple (spotCost z') r
  · exact a
  have empty (i : Sq) (hi : touches r i) : spotCost z' i = 0 := by
    rcases hi with rfl|rfl|rfl <;> unfold triple at a <;> omega
  have yes : ∀ i, touches r i → digit z' i=1 := by
    intro i hi
    have num := empty i hi
    unfold spotCost at num
    split at num <;> grind
  exact (safe r hr yes).elim

def Marks (u : Board) (b h : Sq) := ∀ i j, digit (u.atF i) j=1 → trio 4 b h j

theorem Marks.step (m : Marks u b h) (leg : (i,j)∈u.moves) (ok : turn=true → trio 4 b h j) :
    Marks (u.play turn (i,j)) b h := by
  intro p q x
  rw [cells_after leg] at x
  by_cases qj : q=j
  · subst q
    split at x
    · cases turn
      · contradiction
      exact ok rfl
    exact m _ _ x
  exact m _ _ (by simpa [qj] using x)

structure Dry (u : Board) (h b : Sq) (S L : Sites) : Prop where
  marks : Marks u b h
  flat : noLine (trio 4 b h)
  one : ∀ i, 1 ≤ charge u i
  two : ∀ i, i≠h → ¬S i → L i → 2 ≤ charge u i ∨ i=b ∧ noLine (plus S b)
  safe : noLine (plus S h) ∨ (noLine S ∧ 32≤charge u h)

theorem Dry.hit (t : Dry u h b S L) (leg : (i,j)∈u.moves) (ok : j=h ∨ j=b)
    (allow : noLine (plus S h) ∨ i≠h)
    (next : ∀ r, r≠h → ¬S r → T r → r≠i ∧ L r) :
    Dry (u.play true (i,j)) h b S T := by
  have m := t.marks.step (turn:=true) leg (fun _ => by unfold trio;grind)
  have safe : noLine (plus S h) ∨ (noLine S ∧ 32≤charge (u.play true (i,j)) h) := by
    rcases t.safe with yes|⟨nl,old⟩
    · exact .inl yes
    rcases allow with yes|ih
    · exact .inl yes
    exact .inr ⟨nl,by simpa [Ne.symm ih] using Nat.le_trans old (cost_step leg true h)⟩
  refine ⟨m,t.flat,?_,?_,safe⟩
  · intro r
    apply low_cost _ (t.flat.sub (m r))
    by_cases ri : r=i
    · subst r
      have p : (u.play true (i,j)).atF i = put (u.atF i) true j := by
        simp [Board.atF,Board.play]
      have old : owner (u.atF i)≠1 := by
        intro bad
        have := t.one i
        unfold charge at this
        rw [owner_zero bad] at this
        omega
      intro bad
      rw [p] at bad
      obtain ⟨cells,update⟩ := put_spec _ true _ (legal_parts leg).2
      have hit : aligns (fun r => digit (put (u.atF i) true j) r == 1) = true := by
        rw [update] at bad
        simp [updatedOwner,color] at bad
        simp only [cells]
        grind
      obtain ⟨l,hl,y⟩ := List.any_eq_true.mp hit
      simp at y
      apply t.flat l hl
      intro a ha
      apply m i a
      rw [p]
      unfold touches at ha
      grind
    intro bad
    have lo := cost_step leg true r
    simp [ri] at lo
    have high := t.one r
    have z := owner_zero bad
    unfold charge at lo high
    omega
  intro r rh ns tr
  obtain ⟨ri,lr⟩ := next r rh ns tr
  have lo := cost_step leg true r
  simp [ri] at lo
  exact (t.two r rh ns lr).imp (fun z => Nat.le_trans z lo) id

theorem Dry.send (t : Dry u h b S L) (leg : (i,j)∈u.moves) :
    Dry (u.play false (i,j)) h b S L := by
  have low (r : Sq) : charge u r ≤ charge (u.play false (i,j)) r := by
    simpa using cost_step leg false r
  exact ⟨t.marks.step leg (by simp),t.flat,fun r => Nat.le_trans (t.one _) (low r),
    fun r rh nr lr => (t.two _ rh nr lr).imp (fun z => Nat.le_trans z (low r)) id,
    t.safe.imp_right (fun a => ⟨a.1,Nat.le_trans a.2 (low h)⟩)⟩

structure Armed (u : Board) (h b : Sq) (S L : Sites) : Prop where
  mark : Pressure u h b S
  one : ∀ i, ¬S i → 1 ≤ charge u i
  two : ∀ i, i≠h → ¬S i → L i → 2 ≤ charge u i
  safe : noLine (plus S h) ∨ (noLine S ∧ 32≤charge u h)

theorem Armed.hit (t : Armed u h b S L) (leg : (i,j)∈u.moves)
    (ih : i≠h) (ib : i≠b) (act : S i ∨ L i)
    (next : ∀ r, r≠h → ¬S r → T r → r≠i ∧ L r) :
    Armed (u.play true (i,j)) h b S T := by
  have rise : charge u h ≤ charge (u.play true (i,j)) h := by simpa [Ne.symm ih] using cost_step leg true h
  refine ⟨t.mark.step t.one leg (by grind),?_,?_,t.safe.imp_right (fun r => ⟨r.1,Nat.le_trans r.2 rise⟩)⟩
  · intro r nr
    have step := cost_step leg true r
    by_cases ri : r=i
    · subst r
      have := t.two i ih nr (act.resolve_left nr)
      simp at step;omega
    simpa [ri] using Nat.le_trans (t.one r nr) step
  intro r rh ns tr
  obtain ⟨ri,lr⟩ := next r rh ns tr
  simpa [ri] using Nat.le_trans (t.two r rh ns lr) (cost_step leg true r)

theorem Armed.send (t : Armed u h b S L) (leg : (i,j)∈u.moves) :
    Armed (u.play false (i,j)) h b S L := by
  have low (r : Sq) : charge u r ≤ charge (u.play false (i,j)) r := by
    simpa using cost_step leg false r
  exact ⟨t.mark.step t.one leg (by simp),fun i ns => Nat.le_trans (t.one i ns) (low i),
    fun i ih ns li => Nat.le_trans (t.two _ ih ns li) (low i),t.safe.imp_right (fun r => ⟨r.1,Nat.le_trans r.2 (low h)⟩)⟩

def Poised (u : Board) (h b : Sq) (S L : Sites) := Dry u h b S L ∨ Armed u h b S L

theorem Poised.hit (t : Poised u h b S L) (leg : (i,j)∈u.moves) (ok : j=h ∨ j=b)
    (ih : i≠h) (ib : i≠b) (act : S i ∨ L i)
    (next : ∀ r, r≠h → ¬S r → T r → r≠i ∧ L r) :
    Poised (u.play true (i,j)) h b S T :=
  t.imp (fun d => d.hit leg ok (.inr ih) next) (fun a => a.hit leg ih ib act next)

theorem Poised.send (t : Poised u h b S L) (leg : (i,j)∈u.moves) :
    Poised (u.play false (i,j)) h b S L :=
  t.imp (fun d => d.send leg) (fun a => a.send leg)

def Chase (h b : Sq) (S L : Sites) (turn : Bool) (n : Nat) (e : Grid) (o : Option Sq) :=
  ∃ u, Poised u h b S L ∧ n<32 ∧ grid u=e ∧ u.active=o ∧
    Force (2*n + (if turn then 0 else 1)) turn u

def Hit (h b : Sq) (S L : Sites) (n : Nat) (e : Grid) (i j : Sq) :=
  ∃ u, Poised u h b S L ∧ n+1<32 ∧ grid u=e ∧ (i,j)∈u.moves ∧ Force (2*n+1) false (u.play true (i,j))

def Stop (h b : Sq) (S L : Sites) (v : Profile) :=
  (v h=0 ∨ v b=0) ∧ ∀ i, i≠h → ¬S i → v i ≤ 1 ∧ (¬L i → v i = 0)

theorem Dry.contra (t : Dry u h b S L) (tiny : m<32) (need : Kernel.Budget u m v) (done : Stop h b S L v) : False := by
  obtain ⟨l,hl,pay⟩ := need
  have basic (i : Sq) (hi : touches l i) (ih : i≠h) (si : ¬S i) :
      i=b ∧ noLine (plus S b) := by
    have lo := (pay i hi).1
    obtain ⟨one,no⟩ := done.2 _ ih si
    have low := t.one i
    have li : L i := Classical.byContradiction (fun nl => by have := no nl;omega)
    exact (t.two _ ih si li).resolve_left (by omega)
  have cover : ¬∀ i, touches l i → plus S h i := by
    rcases t.safe with yes|⟨ns,ban⟩
    · exact yes l hl
    intro all
    apply ns l hl
    intro i hi
    rcases all i hi with si|eq
    · exact si
    subst i
    have := pay _ hi
    omega
  apply cover
  intro i hi
  by_cases ih : i=h
  · exact .inr ih
  left
  apply Classical.byContradiction
  intro si
  obtain ⟨rfl,clean⟩ := basic i hi ih si
  have pos (k : Sq) (hk : touches l k) : v k≠0 := by
    have a := (pay k hk).1
    have b := t.one k
    omega
  have nh := done.1.resolve_right (pos _ hi)
  apply clean l hl
  intro k hk
  by_cases sk : S k
  · exact .inl sk
  exact .inr (basic k hk (fun eq => pos _ hk (eq.symm ▸ nh)) sk).1

theorem Poised.contra (t : Poised u h b S L) (tiny : m<32) (need : Kernel.Budget u m v)
    (done : Stop h b S L v) : False := by
  rcases t with d|p
  · exact d.contra tiny need done
  obtain ⟨l,hl,pay⟩ := need
  have stop : ¬∀ i, touches l i → plus S h i := by
    rcases p.safe with safe|⟨ns,ban⟩
    · exact safe l hl
    intro all
    apply ns l hl
    intro i hi
    rcases all i hi with si|eq
    · exact si
    subst i;have := pay _ hi;omega
  apply stop
  intro i hi
  have lo := (pay i hi).1
  by_cases ih : i=h
  · exact .inr ih
  left
  apply Classical.byContradiction
  intro ns
  obtain ⟨one,no⟩ := done.2 _ ih ns
  have low := p.one i ns
  have li : L i := Classical.byContradiction (fun nl => by have := no nl;omega)
  have := p.two i ih ns li
  omega

theorem Poised.safe (t : Poised u h b S L) : ¬u.won true=true :=
  fun x => t.contra (by decide) (won_budget x 0) (by simp [Stop,nilV])

theorem Poised.landed (t : Poised u h b S L) (leg : (i,j)∈u.moves)
    (ih : i≠h) (act : S i ∨ L i) : ¬(u.play true (i,j)).won true=true := by
  intro won
  apply t.contra (by decide) (budget_pull leg (won_budget won 0))
  refine ⟨.inl (by rw [add_other (Ne.symm ih)];rfl),?_⟩
  intro k _ ns
  by_cases ki : k=i
  · subst k
    have li := act.resolve_left ns
    simp [nilV,li]
  simp [add_other ki,nilV]

theorem Chase.zero (s : Chase h b S L turn 0 e o) : False := by
  obtain ⟨u,t,_,_,_,f⟩ := s
  cases turn
  · have r := no_force_first (n:=0) f t.safe
    exact t.contra (by decide) (r.1 rfl) (by simp [Stop,nilV])
  exact t.safe f

theorem Chase.small (s : Chase h b S L false n e o) (few : n≤2)
    (ee : ∀ j, e h j → ¬S j) (last : size (e h)≤1) (bb : ∀ j, e b j → ¬S j) : False := by
  obtain ⟨u,t,_,rfl,_,f⟩ := s
  have no := t.safe
  rcases t with t|fire
  · obtain ⟨z,_,bound⟩ := f.afford
    have a := t.one z.1
    have c := t.one z.2.1
    have d := t.one z.2.2
    simp [triple,quota] at bound
    omega
  have victory := fire.mark.wins ee last bb
  change Force (2*n+1) false u at f
  rw [Force] at f
  have := (f.resolve_left no).1
  grind

theorem Chase.at (s : Chase h b S L true (n+1) e (some k)) :
    ∃ j, e k j ∧ Hit h b S L n e k j := by
  obtain ⟨u,t,tiny,rfl,a,f⟩ := s
  change Force (2*(n+1)) true u at f
  rw [Nat.mul_succ] at f
  obtain ⟨i,j,allow,slot,win⟩ := force_take f t.safe
  have leg := (move_iff _ _ _).mpr ⟨allow,slot⟩
  rw [a,allows_some] at allow
  subst i
  exact ⟨j,slot,u,t,tiny,rfl,leg,win⟩

theorem Hit.next (s : Hit h b S L n e k j) (target : j=h ∨ j=b)
    (kh : k≠h) (kb : k≠b) (act : S k ∨ L k)
    (step : ∀ i, i≠h → ¬S i → T i → i≠k ∧ L i) :
    Chase h b S T false n (erase e k j) (aim (erase e k j) j) := by
  obtain ⟨u,t,tiny,rfl,leg,win⟩ := s
  exact ⟨_,t.hit leg target kh kb act step,by omega,grid_play leg true,
    (next_active _ _ _ _).trans (congrArg (fun e => aim e j) (grid_play leg true)),win⟩

theorem Hit.safe (s : Hit h b S L n e k j) (target : j=h ∨ j=b) (sk : S k)
    (kh : k≠h) (kb : k≠b) :
    Chase h b S L false n (erase e k j) (aim (erase e k j) j) :=
  s.next target kh kb (.inl sk) (fun i _ ns li => ⟨by grind,li⟩)

theorem Chase.move (s : Chase h b S L false n e (aim e k)) (slot : e k i)
    (space : ∃ q, erase e k i i q) :
    Chase h b S L true n (erase e k i) (some i) := by
  obtain ⟨u,t,tiny,rfl,a,f⟩ := s
  have ok : allows u.active k := .inr (a.trans (aim_open slot))
  have leg := (move_iff _ _ _).mpr ⟨ok,slot⟩
  obtain ⟨q,hq⟩ := space
  have y : grid (u.play false (k,i)) i q := by rw [grid_play leg];exact hq
  exact ⟨_,t.send leg,tiny,grid_play leg false,(next_active _ _ _ _).trans (aim_open y),
    force_send f t.safe ok slot⟩

theorem Chase.block (s : Chase h b S L false n e o) (cap : Defend n e o (Stop h b S L)) :
    False := by
  obtain ⟨u,t,tiny,rfl,rfl,win⟩ := s
  obtain ⟨v,hv,ok⟩ := cap _ (no_force_first (n:=n) win t.safe)
  exact t.contra tiny hv ok

theorem Hit.block (s : Hit h b S L n e k j) (kh : k≠h) (act : S k ∨ L k) (cap :
    Defend n (erase e k j) (aim (erase e k j) j) (fun v => Stop h b S L (add k v))) :
    False := by
  obtain ⟨u,t,tiny,rfl,leg,win⟩ := s
  have safe := t.landed leg kh act
  have rpt := no_force_first (n:=n) win safe
  rw [next_active,grid_play leg] at rpt
  obtain ⟨v,hv,ok⟩ := cap _ rpt
  exact t.contra tiny (budget_pull leg hv) ok

end Three
end
end UT3.Kernel
