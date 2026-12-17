import UT3.Kernel.EndSpecial

/-! When b and h are opposite, O may complete the meta-line b,4,h even if the routing-only defence is a move short. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Three
open Guard Late

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L : Sites}
    {v : Profile} {e w : Grid} {B : Goal} {u : Board} {z' : Tile} {o : Option Sq} {turn : Bool}


def OLine (z : Tile) := aligns (fun i => digit z i == 2) = true

structure Reliable (z : Tile) : Prop where
  good : OLine z → owner z=2

theorem Reliable.send (t : j∈vacant z') (no : owner z'≠1) :
    Reliable (put z' false j) := by
  constructor
  intro win
  have upd := put_spec _ false _ t
  have limit := z'.isLt
  have order : owner z' < 3 := by unfold owner;omega
  have eq := upd.2
  simp [updatedOwner,color] at eq
  have form : aligns (fun i => updateDigit z' false j i == 2) = true := by
    unfold OLine at win
    simpa only [upd.1] using win
  simp [form] at eq
  split at eq <;> omega

theorem Reliable.step (t : Reliable (u.atF i)) (no : 1 ≤ charge u i)
    (leg : (j,k)∈u.moves) (stay : turn=true → i≠j) :
    Reliable ((u.play turn (j,k)).atF i) := by
  by_cases ij : i=j
  · subst i
    have noX : owner (u.atF j)≠1 := by
      intro yes
      unfold charge at no
      rw [owner_zero yes] at no
      omega
    have eq : turn=false := by cases turn <;> grind
    subst turn
    have new : (u.play false (j,k)).atF j = put (u.atF j) false k := by
      simp [Board.atF,Board.play]
    rw [new]
    exact Reliable.send (legal_parts leg).2 noX
  have ne : j.val ≠ i.val := fun x => ij (Fin.ext x.symm)
  simpa [Board.atF,Board.play,Vector.getElem_set_ne,ne] using t

structure Band (u : Board) (i : Sq) (S : Sites) : Prop where
  valid : Reliable (u.atF i)
  arrow : ∃ l∈lines, ∀ j, touches l j → digit (u.atF i) j=2 ∨ (S j ∧ grid u i j)

theorem Band.step (t : Band u i S) (no : 1 ≤ charge u i)
    (leg : (j,k)∈u.moves) (stay : turn=true → i≠j) :
    Band (u.play turn (j,k)) i S := by
  obtain ⟨l,hl,ok⟩ := t.arrow
  refine ⟨t.valid.step no leg stay,l,hl,?_⟩
  intro p hp
  have := ok p hp
  rw [cells_after leg,grid_play leg]
  cases turn <;> simp only [color,erase] <;> grind

theorem Band.earned (t : Band u i S) (empty : ∀ j, grid u i j → ¬S j) :
    owner (u.atF i)=2 := by
  apply t.valid.good
  obtain ⟨l,hl,ok⟩ := t.arrow
  have full (j : Sq) (hj : touches l j) : digit (u.atF i) j=2 :=
    (ok _ hj).resolve_right (fun z => empty _ z.2 z.1)
  obtain ⟨x,y,z⟩ := (touch_three _).mp full
  exact List.any_eq_true.mpr ⟨l,hl,by simp [x,y,z]⟩

def HighMark (u : Board) (h : Sq) (S : Sites) :=
  Band u h S ∨ ∃ p q, p≠q ∧ Band u h (plus S p) ∧ Band u h (plus S q)

theorem HighMark.step (t : HighMark u h S) (one : 1≤charge u h)
    (leg : (j,k)∈u.moves) (stay : turn=true → h≠j) : HighMark (u.play turn (j,k)) h S := by
  rcases t with a|⟨p,q,ne,r,s⟩
  · exact .inl (a.step one leg stay)
  exact .inr ⟨p,q,ne,r.step one leg stay,s.step one leg stay⟩

theorem HighMark.earned (t : HighMark u h S) (empty : ∀ j, grid u h j → ¬S j)
    (last : size (grid u h)≤1) : owner (u.atF h)=2 := by
  rcases t with a|⟨p,q,ne,r,s⟩
  · exact a.earned empty
  by_cases left : grid u h p
  · apply s.earned
    rintro j hj (sj|eq)
    · exact empty _ hj sj
    subst j
    exact ne (small_iff.mp last _ _ left hj)
  exact r.earned (fun j hj => by unfold plus;grind)

structure Pressure (u : Board) (h b : Sq) (S : Sites) : Prop where
  line : ∃ l∈lines, ∀ i, touches l i → trio 4 b h i
  middle : owner (u.atF 4)=2
  high : HighMark u h S
  low : Band u b S
  noH : ¬S h
  noB : ¬S b

theorem Pressure.wins (p : Pressure u h b S)
    (hh : ∀ j, grid u h j → ¬S j) (last : size (grid u h)≤1) (bb : ∀ j, grid u b j → ¬S j) : u.won false = true := by
  obtain ⟨l,hl,ok⟩ := p.line
  have high := p.high.earned hh last
  have low := p.low.earned bb
  have mid := p.middle
  have full (i : Sq) (hi : touches l i) : owner (u.atF i)=2 := by
    have := ok _ hi
    unfold trio at this;grind
  obtain ⟨x,y,z⟩ := (touch_three _).mp full
  exact List.any_eq_true.mpr ⟨l,hl,by simp [x,y,z,color]⟩

theorem Pressure.step (p : Pressure u h b S) (one : ∀ i, ¬S i → 1 ≤ charge u i)
    (leg : (j,k)∈u.moves) (stay : turn=true → j≠h ∧ j≠b) :
    Pressure (u.play turn (j,k)) h b S := by
  refine ⟨p.line,?_,p.high.step (one _ p.noH) leg (by grind),
    p.low.step (one _ p.noB) leg (by grind),p.noH,p.noB⟩
  by_cases eq : j=4
  · subst j
    have new : (u.play turn (4,k)).atF 4 = put (u.atF 4) turn k := by
      simp [Board.atF,Board.play]
    rw [new,(put_spec _ turn _ (legal_parts leg).2).2]
    simp [updatedOwner,p.middle]
  have ne : j.val ≠ (4 : Sq).val := fun x => eq (Fin.ext x)
  simpa [Board.atF,Board.play,Vector.getElem_set_ne,ne] using p.middle

end Three
end
end UT3.Kernel
