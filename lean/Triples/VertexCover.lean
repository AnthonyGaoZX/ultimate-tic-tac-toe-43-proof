import Triples.Hub

namespace Triples
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000

namespace Cone
open Point
variable {V E : Type} {G : Graph V E}

/- A list may have repetitions. This leaves the minimum unchanged. -/
def Covers (G : Graph V E) (S : List V) :=
  ∀ e, G.left e ∈ S ∨ G.right e ∈ S

def Minimum (G : Graph V E) (k : Nat) :=
  (∃ S, Covers G S ∧ S.length = k) ∧ ∀ T, Covers G T → k ≤ T.length

def orig (G : Graph V E) (x : V) : Point G := node (.inl x)

def proxy (G : Graph V E) (x : V) : Point G → V
  | node (.inl y) => y
  | node (.inr e) => G.left e
  | _ => x

def omissions (S : SetV (Point G)) := fun i => ¬S i ∧ i≠hub

variable {S : SetV (Point G)} {k : Nat}

theorem omission_count (away : ¬S hub) :
    size S + size (omissions S) + 1 = order G := by
  have n := complement S
  have d := drop_eq (S:=fun i => ¬S i) (p:=hub) away
  have c := points_len G
  rw [Table.order] at c
  unfold omissions
  omega

theorem from_board (x : V) (ok : noLine S) :
    Covers G ((members (omissions S)).map (proxy G x)) := by
  intro e
  apply Classical.byContradiction
  intro bad
  have keep (p : Point G) (np : p≠hub)
      (link : proxy G x p = G.left e ∨ proxy G x p = G.right e) : S p := by
    apply Classical.byContradiction
    intro outside
    have mem : proxy G x p ∈ (members (omissions S)).map (proxy G x) := List.mem_map.mpr
      (show ∃ t ∈ members (omissions S), proxy G x t = proxy G x p
        from ⟨p,(mem_members _ _).mpr ⟨outside,np⟩,rfl⟩)
    rcases link with eq|eq
    · exact bad (.inl (eq ▸ mem))
    exact bad (.inr (eq ▸ mem))
  apply ok (edgeLine G e) (block_cases.mpr (.inr ⟨e,rfl⟩))
  refine (touch_three _ (P:=S)).mpr ?_
  exact ⟨keep _ (by simp [edgeLine]) (.inl rfl),keep _ (by simp [edgeLine]) (.inr rfl),
    keep _ (by simp [edgeLine]) (.inl rfl)⟩

theorem cut_off (min : Minimum G k) (away : ¬S hub) (ok : noLine S) :
    size S + k + 1 ≤ order G := by
  obtain ⟨x,_⟩ := vertex G
  have h := min.2 _ (from_board x ok)
  rw [List.length_map,members_size] at h
  have := omission_count away
  omega

def retain (G : Graph V E) (C : List V) : SetV (Point G) :=
  fun i => i≠hub ∧ i∉C.map (orig G)

theorem keep_cap {C : List V} (cover : Covers G C) : noLine (retain G C) := by
  intro l hl all
  rcases block_cases.mp hl with ⟨u,rfl⟩|⟨e,rfl⟩
  · exact (all hub (.inl rfl)).1 rfl
  rcases cover e with mem|mem
  · exact (all _ (.inl rfl)).2 (List.mem_map.mpr ⟨_,mem,rfl⟩)
  exact (all _ (.inr (.inl rfl))).2 (List.mem_map.mpr ⟨_,mem,rfl⟩)

theorem keep_count (G : Graph V E) (C : List V) :
    order G ≤ size (retain G C) + C.length + 1 := by
  have sub : members (omissions (retain G C)) ⊆ C.map (orig G) := by
    intro x hx
    obtain ⟨no,ne⟩ := (mem_members _ x).mp hx
    exact Classical.byContradiction fun out => no ⟨ne,out⟩
  have n := (members_nodup _).length_le_of_subset sub
  rw [members_size,List.length_map] at n
  have := omission_count (S:=retain G C) (by simp [retain])
  omega

def value (G : Graph V E) (k : Nat) := order G - 1 - k

theorem guard (min : Minimum G k) :
    Defenders (Point G) (value G k) := by
  intro a full
  obtain rfl : a=hub := only full
  obtain ⟨C,cov,len⟩ := min.1
  obtain ⟨v,_⟩ := vertex G
  obtain ⟨e,_⟩ := G.apart v
  obtain ⟨x,mem⟩ : ∃ x, x∈C := (cov e).elim (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩)
  have ne : (hub : Point G) ≠ orig G x := by simp [orig]
  refine ⟨orig G x,ne,uncovered _ _ _ ne,leaf (.inl x),?_,retain G C,?_,?_,?_,keep_cap cov⟩
  · exact ⟨ne,by simp,by simp [orig],spoke G (.inl x),
      block_cases.mpr (.inl ⟨_,rfl⟩),.inl rfl,.inr (.inl rfl),.inr (.inr rfl)⟩
  · intro i hi
    exact ⟨hi.1,fun eq => hi.2 (List.mem_map.mpr ⟨_,mem,eq.symm⟩)⟩
  · simp [retain,orig]
  have := keep_count G C
  unfold value
  omega

theorem aim_high (min : Minimum G k) :
    AttackPoint (hub : Point G) (value G k) := by
  intro b ne
  obtain ⟨d,ln⟩ := centre G b ne
  refine ⟨d,ln,?_⟩
  intro T sub _ ok
  have away : ¬ T hub := fun h => (sub _ h).1 rfl
  have := cut_off min away ok
  unfold value
  omega

/-- Vertex-cover reduction, including the construction of the board,
the winning time and uniqueness of the supplied opening. -/
theorem vertex_cover (min : Minimum G k) :
    Uncovered (Point G) ∧
    (∀ p : Point G, Universal p ↔ p=hub) ∧
    Exact (Point G) (6*order G-5-2*k) ∧
    ∀ x : Point G × Point G, first (6*order G-5-2*k) x ↔ x=(hub,hub) := by
  have defenders := guard min
  have full := centre G
  obtain ⟨b,ne,hit,root⟩ := defenders _ full
  have limit := root.bound hit
  have size := Table.order (V:=Point G)
  have len := points_len G
  have h : value G k ≤ (Table.points (V:=Point G)).length-3 := by omega
  have result := criterion (aim_high min) defenders h
  have eq : deadline (Point G) (value G k) = 6*order G-5-2*k := by
    have bound : k ≤ G.vertices.length :=
      min.2 _ (fun e => .inl (G.memV (G.left e)))
    have count := G.three
    unfold deadline value
    rw [len]
    unfold order
    omega
  rw [← eq]
  refine ⟨uncovered G,fun x => ⟨only,fun e => e.symm ▸ full⟩,result.1,?_⟩
  rintro ⟨x,y⟩
  constructor
  · intro good
    obtain ⟨eq,ux⟩ := result.2.2 _ good
    have u := only ux
    have v : y=hub := eq.symm.trans u
    change x=hub at u
    rw [u,v]
  intro same
  rw [same]
  exact result.2.1

#print axioms vertex_cover

end Cone

end
end Triples
