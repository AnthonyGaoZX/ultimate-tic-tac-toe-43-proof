import Triples.Degree
import Triples.Matching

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

namespace Matching

def inner (a b : Sq) :=
  (lines).filter (fun l => decide (∀ x, touches l x → others a b x))
def allowed (d : Sq) (l : Line) (i : Sq) := touches l i ∧ i≠d

variable {a b d : Sq} {l : Triple Sq} {h k : Nat}

theorem inside :
    l∈inner a b ↔ l∈lines ∧ ∀ i, touches l i → others a b i := by simp [inner]

theorem available (a b d : Sq) (l : Line) (h : l∈inner a b) :
    ∃ i, allowed d l i := by
  have ne := (Table.three _ (inside.mp h).1).1
  by_cases xd : l.1=d
  · exact ⟨_,.inr (.inl rfl),fun eq => ne (xd.trans eq.symm)⟩
  exact ⟨_,.inl rfl,xd⟩

theorem twice (nd : (lines).Nodup) (uni : Universal a)
    (bound : ∀ x, x≠a → valency x ≤ 3) (b d : Sq) :
    Twice (allowed d) (inner a b) := by
  intro i
  let H := (inner a b).filter (fun l => decide (allowed d l i))
  have fact (l) (hl : l∈H) : l∈lines ∧ (∀ j, touches l j → others a b j) ∧ touches l i := by
    obtain ⟨own,t⟩ := List.mem_filter.mp hl
    have r := inside.mp own
    exact ⟨r.1,r.2,(show allowed d l i from of_decide_eq_true t).1⟩
  change H.length ≤ 2
  by_cases empty : H=[]
  · simp [empty]
  obtain ⟨l,hl⟩ : ∃ l, l∈H := by
    cases eq : H with
    | nil => exact (empty eq).elim
    | cons x xs => exact ⟨x,by simp⟩
  obtain ⟨_,ok,hit⟩ := fact _ hl
  have ia := (ok i hit).1
  obtain ⟨_,_,_,_,m,hm,ma,mi,_⟩ := uni i (Ne.symm ia)
  have diff : m∉H := fun p => (fact m p).2.1 a ma |>.1 rfl
  have nd' : H.Nodup :=
    List.filter_sublist.nodup (List.filter_sublist.nodup nd)
  have sub : (m::H) ⊆ (lines).filter (fun l => decide (touches l i)) := by
    intro k hk
    apply List.mem_filter.mpr
    rcases List.mem_cons.mp hk with rfl|live
    · exact ⟨hm,decide_eq_true mi⟩
    exact ⟨(fact k live).1,decide_eq_true (fact k live).2.2⟩
  have num : (m::H).length ≤ valency i :=
    (List.nodup_cons.mpr ⟨diff,nd'⟩).length_le_of_subset sub
  have := bound i ia
  rw [List.length_cons] at num
  omega

theorem partition_count {Z T : SetV Sq} (sub : ∀ i, T i → Z i) :
    size T + size (fun i => Z i ∧ ¬ T i) = size Z := by
  have part := partition Z T
  rw [size_eq (T:=T) (fun i => and_iff_right_of_imp (sub i))] at part
  exact part

theorem delete {T : SetV Sq} (ok : noLine T) (td : T d) (a b : Sq) :
    Covers (allowed d) (inner a b) (members (fun i => others a b i ∧ ¬T i)) := by
  intro l hl
  obtain ⟨line,verts⟩ := inside.mp hl
  apply Classical.byContradiction
  intro no
  apply ok _ line
  intro i hi
  apply Classical.byContradiction
  intro out
  exact no ⟨i,(mem_members _ _).mpr ⟨verts i hi,out⟩,hi,fun eq => out (eq.symm ▸ td)⟩

theorem retain {C : List Sq} (cover : Covers (allowed d) (inner a b) C)
    (ad : others a b d) :
    ∃ T : Sites, (∀ x, T x → others a b x) ∧ T d ∧ noLine T ∧
      size (others a b) ≤ size T + C.length := by
  let T := fun i => others a b i ∧ (i=d ∨ i∉C)
  have sub (i) (hi : T i) : others a b i := hi.1
  refine ⟨T,sub,⟨ad,.inl rfl⟩,?_,?_⟩
  · intro l hl all
    have live := (inside (a:=a) (b:=b) (l:=l)).mpr ⟨hl,fun i hi => (all i hi).1⟩
    obtain ⟨i,mem,li,ne⟩ := cover _ live
    exact ((all i li).2.resolve_left ne) mem
  have del : members (fun i => others a b i ∧ ¬ T i) ⊆ C := by
    intro i hi
    obtain ⟨io,miss⟩ := (mem_members _ i).mp hi
    exact Classical.byContradiction fun out => miss ⟨io,.inr out⟩
  have bound := (members_nodup _).length_le_of_subset del
  rw [members_size] at bound
  have := partition_count sub
  omega

/-- The inner independence problem is a maximum matching problem.
The graph has one vertex per surviving line and an edge for every
shared point other than d. -/
theorem matching_formula (nd : (lines).Nodup) (uni : Universal a)
    (bound : ∀ x, x≠a → valency x ≤ 3) (line : through a b d)
    (big : Maximum (allowed d) (inner a b) k) (h : Nat) :
    Rooted a b h ↔ h + (inner a b).length ≤
        (Table.points (V:=Sq)).length - 2 + k := by
  rw [Table.order]
  have count := num_others line.1
  have tiny := twice nd uni bound b d
  constructor
  · rintro ⟨x,link,T,sub,tx,num,cap⟩
    have eq := small_iff.mp (one_third a b) _ _ link line
    subst x
    obtain ⟨j,pairs,len⟩ := from_cover (delete cap tx a b) tiny
    rw [members_size] at len
    have := partition_count sub
    have := big.2 _ pairs
    omega
  intro enough
  obtain ⟨C,cov,num⟩ := big.1.cover (available a b d)
  obtain ⟨T,sub,td,ok,width⟩ := retain cov ⟨line.2.1,line.2.2.1⟩
  exact ⟨d,line,T,sub,td,by omega,ok⟩

#print axioms matching_formula
end Matching

end
end Triples
