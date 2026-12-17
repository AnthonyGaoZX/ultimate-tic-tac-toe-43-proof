import UT3.Kernel.Count

/-! A routing game in which X specifies a target set of visit profiles. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical


def erase (e : Grid) (i j : Sq) : Grid :=
  fun a b => e a b ∧ ¬ (a=i ∧ b=j)

def emptyRow (e : Grid) (p : Sq) : Prop := ∀ j, ¬ e p j
def aim (e : Grid) (p : Sq) : Option Sq :=
  if emptyRow e p then none else some p
def allows (g : Option Sq) (p : Sq) : Prop := g=none ∨ g=some p

@[simp] theorem allows_some (p q : Sq) : allows (some p) q ↔ p=q := by simp [allows]
@[simp] theorem allows_free (p : Sq) : allows none p := Or.inl rfl

theorem aim_open {e : Grid} {p j : Sq} (h : e p j) : aim e p = some p := by
  simp [aim,show ¬emptyRow e p from fun hh => hh _ h]
theorem aim_empty {e : Grid} {p : Sq} (h : emptyRow e p) : aim e p = none :=
  ite_eq_left h

theorem grid_eq {e w : Grid} (h : ∀ i j, e i j ↔ w i j) : e=w :=
  funext fun i => funext fun j => propext (h i j)

def nilV : Profile := fun _ => 0
def add (p : Sq) (v : Profile) : Profile :=
  fun i => v i + (if i=p then 1 else 0)
def shift (B : Goal) (p : Sq) : Goal := fun v => B (add p v)

@[simp] theorem add_here (p : Sq) (v : Profile) : add p v p = v p + 1 := by simp [add]
theorem add_other {p i : Sq} (h : i ≠ p) (v : Profile) : add p v i = v i := by
  simp [add,h]

/-- X may stop after any number of visits and claim a profile in B. Otherwise
X chooses a legal edge and must succeed for every legal reply. -/
def Race : Nat → Grid → Option Sq → Goal → Prop
  | 0, _, _, B => B nilV
  | n+1, e, g, B => B nilV ∨
      ∃ i j, allows g i ∧ e i j ∧
      (n=0 → shift B i nilV) ∧
      ∀ q r, allows (aim (erase e i j) j) q → erase e i j q r →
        Race n (erase (erase e i j) q r) (aim (erase (erase e i j) q r) r) (shift B i)

def Replies (n : Nat) (e : Grid) (g : Option Sq) (B : Goal) : Prop :=
  (n=0 → B nilV) ∧ ∀ q r, allows g q → e q r → Race n (erase e q r) (aim (erase e q r) r) B

theorem Race.open {n : Nat} {e : Grid} {g : Option Sq} {B : Goal}
    (play : Race (n+1) e g B) : B nilV ∨
      ∃ i j, allows g i ∧ e i j ∧ Replies n (erase e i j) (aim (erase e i j) j) (shift B i) :=
  play

theorem Race.at {n : Nat} {e : Grid} {i : Sq} {B : Goal}
    (play : Race (n+1) e (some i) B) : B nilV ∨
      ∃ j, e i j ∧ Replies n (erase e i j) (aim (erase e i j) j) (shift B i) := by
  rcases play.open with h | ⟨p,j,ha,hj,h⟩
  · exact .inl h
  simp only [allows_some] at ha
  subst p
  exact .inr ⟨j,hj,h⟩

theorem Replies.send {n : Nat} {e : Grid} {g : Option Sq} {q r : Sq} {B : Goal}
    (play : Replies n e g B) (ha : allows g q) (move : e q r)
    (space : ∃ k, erase e q r r k) :
    Race n (erase e q r) (some r) B := by
  obtain ⟨k,h⟩ := space
  simpa only [aim_open h] using play.2 _ _ ha move

theorem Replies.here {n : Nat} {e : Grid} {q r : Sq} {B : Goal}
    (play : Replies n e (aim e q) B) (move : e q r) :
    Race n (erase e q r) (aim (erase e q r) r) B :=
  play.2 _ _ (Or.inr (aim_open move)) move

theorem Replies.next {n : Nat} {e : Grid} {q r : Sq} {B : Goal}
    (play : Replies n e (aim e q) B) (move : e q r)
    (space : ∃ k, erase e q r r k) :
    Race n (erase e q r) (some r) B :=
  play.send (Or.inr (aim_open move)) move space

def Secure (n : Nat) (e : Grid) (g : Option Sq) (R : Goal) : Prop :=
  ∀ B, Race n e g B → ∃ v, B v ∧ R v

def Defend (n : Nat) (e : Grid) (g : Option Sq) (R : Goal) : Prop :=
  ∀ B, Replies n e g B → ∃ v, B v ∧ R v

theorem Secure.mono {n : Nat} {e : Grid} {g : Option Sq} {R S : Goal}
    (h : Secure n e g R) (step : ∀ v, R v → S v) : Secure n e g S := by
  intro B play
  obtain ⟨v,hv,hs⟩ := h B play
  exact ⟨v,hv,step v hs⟩

def touches (l : Line) (i : Sq) := i=l.1 ∨ i=l.2.1 ∨ i=l.2.2
def noLine (S : Sites) := ∀ l ∈ lines, ¬ ∀ i, touches l i → S i

theorem noLine.sub {S T : Sites} (ht : noLine T) (hs : ∀ i, S i → T i) :
    noLine S := fun l hl h => ht l hl fun i hi => hs i (h i hi)

theorem noLine.small {S : Sites} (h : size S ≤ 2) : noLine S := by
  intro l hl he
  have three : ∀ m ∈ lines, size (touches m) = 3 := by
    simp [lines, size, tally, touches]
  have h' := size_mono he
  rw [three l hl] at h'
  omega

end
end UT3.Kernel
