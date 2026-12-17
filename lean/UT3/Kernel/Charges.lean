import UT3.Kernel.Full

/-! A sharper accounting rule for two labels that occur on no common line. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Far
open Attack

variable {a b c d i j k p q : Sq} {x : Bool} {n : Nat} {U W M : Sites} {v : Profile}
    {e : Grid} {g : Option Sq} {u : Plain}


def Apart (a b : Sq) : Prop := a≠b ∧ ∀ l ∈ lines, ¬ (touches l a ∧ touches l b)

theorem Apart.two (apart : Apart a b) (l : Line) (hl : l∈lines) :
    2 ≤ size (fun i => touches l i ∧ others a b i) := by
  have order : ∀ m ∈ lines, size (touches m) = 3 := by simp [lines,size,tally,touches]
  have three := order l hl
  have sub : size (fun i => touches l i ∧ ¬others a b i) ≤ 1 := by
    apply small_iff.mpr
    have := apart.2 l hl
    unfold others
    grind
  have := partition (touches l) (others a b)
  omega

def paid (u : Plain) (a b i : Sq) : Sites :=
  fun j => others a b j ∧ u.spot i j=1

/-- v counts some of X's visits. All moves outside the two designated
spot labels must be counted. The others can be counted or omitted. -/
structure Fits (u : Plain) (a b : Sq) (v : Profile) : Prop where
  apart : Apart a b
  full : emptyRow (slots u) a
  holds : ∀ i, u.owns i=1 → i≠a ∧ 2 ≤ v i
  amount : ∀ i, i≠a → size (paid u a b i) ≤ v i

def Threat (a : Sq) (v : Profile) : Goal := fun w =>
  ∃ l ∈ lines, ∀ i, touches l i → i≠a ∧ 2 ≤ v i + w i

theorem Fits.threat (s : Fits u a b v) (h : u.won true = true) :
    Threat a v nilV := by
  obtain ⟨l,hl,m⟩ := List.any_eq_true.mp h
  simp [color] at m
  exact ⟨l,hl,fun i hi => s.holds _ (by unfold touches at hi; grind)⟩

theorem Fits.o (s : Fits u a b v) : Fits (putO u i j) a b v := by
  refine ⟨s.apart,?_,?_,?_⟩
  · rw [o_slot]
    exact fun k t => s.full k t.1
  · intro p h
    apply s.holds
    by_cases ne : p≠i
    · rw [o_other ne] at h; exact h
    simp [putO,Plain.play,color] at h
    grind
  intro p hp
  apply Nat.le_trans _ (s.amount p hp)
  apply size_mono
  intro k m
  simp [paid,putO,Plain.play,color] at m ⊢
  grind

theorem Fits.attack (s : Fits u a b v) (legal : slots u i j)
    {w : Profile} (extra : ∀ p, v p ≤ w p) (bill : others a b j → v i+1 ≤ w i) :
    Fits (putX u i j) a b w := by
  have ia : i≠a := by intro h; subst i; exact s.full j legal
  have bound (p : Sq) (hp : p≠a) : size (paid (putX u i j) a b p) ≤ w p := by
    have before := s.amount p hp
    by_cases pi : p=i
    · subst p
      by_cases ab : others a b j
      · have sub : size (paid (putX u i j) a b i) ≤ size (expand (paid u a b i) j) := by
          apply size_mono
          intro t h
          by_cases tj : t=j
          · exact .inr tj
          exact .inl ⟨h.1,by have := h.2; rw [x_keep tj] at this; exact this⟩
        have empty : ¬paid u a b i j := by unfold slots at legal; simp [paid,legal]
        have more : size (expand (paid u a b i) j) = size (paid u a b i) + 1 := insert_eq empty
        have := bill ab
        omega
      apply Nat.le_trans _ (Nat.le_trans before (extra i))
      apply size_mono
      intro t h
      have m := h.2
      rw [x_keep (show t≠j from fun e => ab (e ▸ h.1))] at m
      exact ⟨h.1,m⟩
    have eq : paid (putX u i j) a b p = paid u a b p := by
      funext t
      simp [paid,x_spot pi]
    rw [eq]
    exact Nat.le_trans before (extra p)
  refine ⟨s.apart,?_,?_,bound⟩
  · rw [x_slot]
    exact fun k t => s.full k t.1
  intro p win
  by_cases old : u.owns p=1
  · obtain ⟨pa,val⟩ := s.holds p old
    exact ⟨pa,Nat.le_trans val (extra p)⟩
  have pi : p=i := Classical.byContradiction fun ne => old (by rw [x_other ne] at win; exact win)
  subst p
  refine ⟨ia,?_⟩
  have line : aligns (fun t => (putX u i j).spot i t == 1) = true := by
    simp [putX,Plain.play,color] at win ⊢
    grind
  obtain ⟨l,hl,hit⟩ := List.any_eq_true.mp line
  simp at hit
  apply Nat.le_trans (s.apart.two l hl)
  apply Nat.le_trans _ (bound i ia)
  apply size_mono
  intro t h
  have ht := h.1
  unfold touches at ht
  exact ⟨h.2,by grind⟩

def Pursuit (a b : Sq) (x : Bool) (n : Nat) (e : Grid) (g : Option Sq) (v : Profile) :=
  ∃ u, Fits u a b v ∧ slots u=e ∧ u.active=g ∧ Can (2*n + (if x then 0 else 1)) x u

def Next (a b : Sq) (n : Nat) (e : Grid) (v : Profile) (i j : Sq) :=
  ∀ w : Profile, (∀ t, v t ≤ w t) → (others a b j → v i+1 ≤ w i) →
    Pursuit a b false n (erase e i j) (aim (erase e i j) j) w

theorem Next.pay (h : Next a b n e v i j) :
    Pursuit a b false n (erase e i j) (aim (erase e i j) j) (add i v) :=
  h _ (by intro t; unfold add; omega) (by simp)

theorem Next.free (h : Next a b n e v i j) (spec : j=a ∨ j=b) :
    Pursuit a b false n (erase e i j) (aim (erase e i j) j) v :=
  h _ (fun _ => Nat.le_refl _) (by unfold others; grind)

theorem Pursuit.done (h : Pursuit a b x 0 e g v) : Threat a v nilV := by
  obtain ⟨u,s,_,_,win⟩ := h
  apply s.threat
  cases x with
  | true => exact win
  | false =>
    change Can 1 false u at win
    rw [Can] at win
    rcases win with hw|⟨_,moves,steps⟩
    · exact hw
    obtain ⟨⟨i,j⟩,m⟩ := List.exists_mem_of_ne_nil _ moves
    have h' : (putO u i j).won true = true := steps _ m
    obtain ⟨l,hl,hits⟩ := List.any_eq_true.mp h'
    simp [color] at hits
    have old (p : Sq) (won : (putO u i j).owns p=1) : u.owns p=1 := by
      simp [putO,Plain.play,color] at won
      grind
    apply List.any_eq_true.mpr
    exact ⟨l,hl,by simp [color,old _ hits.1.1,old _ hits.1.2,old _ hits.2]⟩

theorem Pursuit.take (h : Pursuit a b true (n+1) e g v) (no : ¬Threat a v nilV) :
    ∃ i j, allows g i ∧ e i j ∧ Next a b n e v i j := by
  obtain ⟨u,s,rfl,rfl,win⟩ := h
  change Can (2*(n+1)) true u at win
  rw [Nat.mul_succ,Can] at win
  have play := (win.resolve_left fun z => no (s.threat z)).2.2
  simp only [↓reduceIte] at play
  obtain ⟨⟨i,j⟩,mem,next⟩ := play
  obtain ⟨per,vac⟩ := legal.mp mem
  refine ⟨i,j,per,vac,fun w inc f => ⟨putX u i j,s.attack vac inc f,x_slot,?_,next⟩⟩
  rw [← x_slot]
  exact active_step _ _ _ _

theorem Pursuit.at (h : Pursuit a b true (n+1) e (some i) v)
    (no : ¬Threat a v nilV) : ∃ j, e i j ∧ Next a b n e v i j := by
  obtain ⟨k,j,ha,open',next⟩ := h.take no
  rw [allows_some] at ha
  subst k
  exact ⟨j,open',next⟩

theorem Pursuit.reply (h : Pursuit a b false n e g v) (no : ¬Threat a v nilV)
    (a1 : allows g i) (leg : e i j) :
    Pursuit a b true n (erase e i j) (aim (erase e i j) j) v := by
  obtain ⟨u,s,rfl,rfl,win⟩ := h
  change Can (2*n+1) false u at win
  rw [Can] at win
  have move := (win.resolve_left fun z => no (s.threat z)).2.2
  refine ⟨putO u i j,s.o,o_slot,?_,move (i,j) (legal.mpr ⟨a1,leg⟩)⟩
  rw [← o_slot]
  exact active_step _ _ _ _

theorem Pursuit.send (h : Pursuit a b false n e (aim e i) v) (no : ¬Threat a v nilV)
    (leg : e i j) (room : ∃ q, erase e i j j q) :
    Pursuit a b true n (erase e i j) (some j) v := by
  obtain ⟨_,hq⟩ := room
  simpa only [aim_open hq] using h.reply no (.inr (aim_open leg)) leg

theorem Threat.plus (ok : Threat a (add i v) e') : Threat a v (add i e') := by
  obtain ⟨l,hl,s⟩ := ok
  refine ⟨l,hl,?_⟩
  intro p h
  have := s _ h
  unfold add at *
  grind

theorem Pursuit.race (h : Pursuit a b true n e g v) :
    Race n e g (Threat a v) := by
  induction n generalizing e g v with
  | zero => exact h.done
  | succ n ih =>
    rw [Race]
    by_cases stop : Threat a v nilV
    · exact .inl stop
    obtain ⟨i,j,hi,hj,next⟩ := h.take stop
    refine .inr ⟨i,j,hi,hj,?_,?_⟩
    · intro hz
      subst n
      exact Threat.plus next.pay.done
    intro p q per leg
    by_cases done : Threat a (add i v) nilV
    · cases n <;> rw [Race]
      · exact Threat.plus done
      exact .inl (Threat.plus done)
    exact (ih (next.pay.reply done per leg)).mono (fun _ ok => Threat.plus ok)

theorem Pursuit.replies (h : Pursuit a b false n e g v) (no : ¬Threat a v nilV) :
    Replies n e g (Threat a v) := by
  constructor
  · intro hn
    subst n
    exact h.done
  exact fun _ _ a1 m => (h.reply no a1 m).race

theorem safe2 (c d : Sq) (ok : ∀ i, i≠c → i≠d → v i < 2) :
    ¬ Threat a v nilV := by
  rintro ⟨l,hl,claim⟩
  apply noLine.pair c d l hl
  intro i hi
  have high := (claim i hi).2
  unfold pair
  unfold nilV at high
  grind

theorem safe0 : ¬Threat a nilV nilV := safe2 a a (by simp [nilV])

end Far
end
end UT3.Kernel
