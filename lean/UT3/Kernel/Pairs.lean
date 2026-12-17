import UT3.Kernel.Nine

/-! Reduction of the nine-visit bound to forbidden pairs of hot fields. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Ring
open Rim

variable {a b c f g h i j k p q r t x y z : Sq} {m n : Nat} {Z U W S T R : Sites} {v d : Profile}
    {e w F : Grid} {P : Goal}


def hot (a b : Sq) (C : Sites) : Sites := fun i => others a b i ∧ ¬C i
def danger (a b k : Sq) (C : Sites) : Grid := fun i j =>
  (i=k ∧ j=k) ∨ hot a b C i ∧ hot a b C j ∧ (through a i j ∨ through b i j)

theorem rotate {a b c : Sq} (h : through a b c) : through b c a := by
  obtain ⟨ab,ca,cb,l,hl,x,y,z⟩ := h
  exact ⟨Ne.symm cb,ab,Ne.symm ca,l,hl,y,z,x⟩

theorem flip {a b c : Sq} (h : through a b c) : through a c b :=
  swap_through (rotate (rotate h))

theorem symDanger (a b k : Sq) (C : Sites) : Sym (danger a b k C) := by
  have symm (i j : Sq) : danger a b k C i j → danger a b k C j i := by
    rintro (⟨u,v⟩|⟨hi,hj,w⟩)
    · exact .inl ⟨v,u⟩
    exact .inr ⟨hj,hi,w.imp flip flip⟩
  exact fun i j => ⟨symm i j,symm j i⟩

theorem single (ck : T k)
    (clean : ∀ i j, hot a b T i → hot a b T j → ¬through b i j) :
    ∀ i, size (danger a b k T i) ≤ 1 := by
  intro i
  by_cases ik : i=k
  · rw [small_iff]
    have miss : ¬hot a b T i := fun h => h.2 (ik.symm ▸ ck)
    unfold danger
    grind
  apply Nat.le_trans _ (one_third a i)
  apply size_mono
  intro j t
  obtain ⟨hi,hj,pair⟩ := t.resolve_left fun p => ik p.1
  exact pair.resolve_right (clean i j hi hj)

theorem make (col : through a b k) (sub : ∀ i, U i → outer a b k i)
    (three : size U=3) (small : size (hot a b T)≤4)
    (degree : ∀ i, size (danger a b k T i) ≤ 1) :
    Matching (others a b) U b (danger a b k T) := by
  have n := num_others col.1
  have kb := col.2.2.1
  refine ⟨n,three,by simp [others],fun i u => (sub _ u).1,
    symDanger _ _ _ _,degree,?_,?_,?_⟩
  · intro i
    unfold danger hot others
    grind
  · let W := fun i => outer a b k i ∧ ¬hot a b T i
    have count : 2 ≤ size W := by
      have bound := diff_bound (outer a b k) (hot a b T)
      rw [num_outer ⟨col.1,Ne.symm col.2.1,Ne.symm kb⟩] at bound
      unfold W
      omega
    obtain ⟨p,hp⟩ := pick (S:=W) (by omega)
    obtain ⟨q,hq,qp⟩ := pick (S:=without W p) (by have := Attack.drop hp;omega)
    have cold (r) (h : W r) (t) : ¬danger a b k T r t :=
      fun m => m.elim (fun x => h.1.2 x.1) fun x => h.2 x.1
    exact ⟨p,q,hp.1.1,hq.1.1,qp.symm,cold p hp,cold q hq⟩
  intro i ui h
  rcases h with m|⟨_,_,v⟩
  · exact (sub _ ui).2 m.1
  exact v.elim (fun t => t.2.2.1 rfl) fun t => t.2.2.1 rfl

theorem Two.delay (s : Two b (others a b) (danger a b k T) v)
    (col : through a b k) (ck : T k) : Delay a b T v := by
  obtain ⟨x,y,safe,cap⟩ := s
  let V := fun i => others a b i ∧ 2 ≤ v i ∧ (T i → 3 ≤ v i)
  have hit (i) (h : V i) : (i=x ∨ i=y) ∧ (T i → i=x ∧ i=y) := by
    have low := cap _ h.1.2
    rw [bit_true h.1] at low
    obtain ⟨_,hi,hi'⟩ := h
    by_cases ix : i=x
    · by_cases iy : i=y
      · exact ⟨.inl ix,fun _ => ⟨ix,iy⟩⟩
      rw [bit_true ix,bit_false iy] at low
      exact ⟨.inl ix,fun t => by have := hi' t;omega⟩
    rw [bit_false ix] at low
    by_cases iy : i=y
    · rw [bit_true iy] at low
      exact ⟨.inr iy,fun t => by have := hi' t;omega⟩
    rw [bit_false iy] at low
    omega
  have avoid (i) (hi : V i) : ¬through a b i := by
    intro line
    have ik := small_iff.mp (one_third a b) _ _ line col
    subst i
    obtain ⟨kx,ky⟩ := (hit _ hi).2 ck
    exact safe (.inl ⟨kx.symm,ky.symm⟩)
  have both (i j) (hi : V i) (hj : V j) (ne : i≠j) :
      ¬(through a i j ∨ through b i j) := by
    intro other
    obtain ⟨u,v1⟩ := hit _ hi
    obtain ⟨w,v2⟩ := hit _ hj
    have danger' : danger a b k T i j :=
      .inr ⟨⟨hi.1,by grind⟩,⟨hj.1,by grind⟩,other⟩
    have danger'' := (symDanger a b k T _ _).mp danger'
    grind
  have none : noLine V := (noLine.pair x y).sub fun i h => (hit i h).1
  have first : noLine (expand V a) := none.insert fun i j hi hj bad =>
    (both _ _ hi hj bad.1) (.inl (rotate (rotate bad)))
  have sec : noLine (expand (expand V a) b) := by
    apply first.insert
    rintro i j (hi|rfl) (hj|rfl) h
    · exact both _ _ hi hj h.1 (.inr (rotate (rotate h)))
    · exact avoid _ hi (rotate h)
    · exact avoid _ hj (flip h)
    exact h.1 rfl
  apply sec.sub
  unfold V expand
  grind

end Ring
end
end UT3.Kernel
