import Triples.Combine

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

def clique (S : Sites) : Grid := fun i j => S i ∧ S j
def Within (T : Sites) (v : Profile) : Prop := ∀ p, ¬T p → v p=0
def Sym (e : Grid) := ∀ i j, e i j ↔ e j i

theorem Sym.both {e : Grid} (h : Sym e) (i j : Sq) : Sym (Triples.both e i j) := by
  unfold Sym Triples.both erase
  unfold Sym at h
  grind

theorem Within.add {T : Sites} {p : Sq} {v : Profile} (h : Within T v) (hp : T p) :
    Within T (Triples.add p v) := by
  intro i ni
  rw [add_other (by grind),h _ ni]

structure Core (e : Grid) (W : Sites) (b c : Sq) : Prop where
  ne : b≠c
  nb : ¬W b
  nc : ¬W c
  width : size W = Dim
  sym : Sym e
  cover : ∀ i j, e i j → W i ∨ i=b ∨ i=c
  full : ∀ i j, W i → W j → e i j

def costed (e : Grid) (W : Sites) (b c : Sq) :=
  supply e W b + supply e W c + bit (e b c)

variable {e : GridV Sq} {W : SetV Sq} {b c p : Sq} {n : Nat}

theorem supply_count (e : Grid) (W : Sites) (p b : Sq) (inW : W p) :
    VisitControl.degree e b (p::members (without W p)) = supply e W b := by
  have filter :
      VisitControl.select (e b) (members (without W p)) =
      members (fun i => (e b i ∧ W i) ∧ i≠p) := by
    unfold members VisitControl.select
    rw [List.filter_filter]
    congr 1
    funext i
    by_cases x : e b i <;> by_cases y : W i <;> by_cases z : i=p <;>
      simp [x,y,z,without] at * <;> grind
  unfold VisitControl.degree supply
  rw [VisitControl.select_cons,filter]
  have s := size_decomp (fun i => e b i ∧ W i) p
  by_cases t : e b p <;> simp [t,inW,members_size] at s ⊢ <;> omega

def Restricted (e : Grid) (W : Sites) (p b c : Sq) (v : Profile) :=
  ∀ i, i≠p → 0 < v i → v i ≤ 1 ∧ W i ∧ e b i ∧ e c i


open VisitControl in
theorem missing_count (P Q : Sites) (l : List Sq) :
    (select P l).length + (select Q l).length +
      (select (fun x => ¬P x ∧ ¬Q x) l).length =
      l.length + (select (fun i => P i ∧ Q i) l).length := by
  induction l with
  | nil => simp [select]
  | cons i l ih =>
    by_cases a : P i <;> by_cases b : Q i <;> simp [select_cons,a,b] <;> omega

open VisitControl in
theorem capacity_count {Z : List Sq} (s : Layout e p b c Z) :
    cap e p b c Z = degree e b (p::Z) + degree e c (p::Z) +
      (select (fun x => ¬e b x ∧ ¬e c x) Z).length := by
  have all : select (e p) Z = Z := by
    apply List.filter_eq_self.mpr
    intro i mem
    exact decide_eq_true (s.clique p (by simp) i (by simp [mem]))
  have enough := missing_count (e b) (e c) Z
  have sb := s.symm b p
  have sc := s.symm c p
  unfold cap degree
  by_cases x : e p b <;> by_cases y : e p c <;>
    simp only [select_cons,all,sb,sc,x,y,ite_true,ite_false,List.length_cons] <;> omega

theorem Core.focus (s : Core e W b c) (inW : W p)
    (time : n ≤ costed e W b c)
    (spare : e b c → ∃ k, W k ∧ k≠p ∧ ¬e b k ∧ ¬e c k) :
    Defend n e none (Restricted e W p b c) := by
  let Z := members (without W p)
  have mem (i : Sq) : i∈Z ↔ W i ∧ i≠p := by simp [Z,without]
  have all (i : Sq) : i∈p::Z ↔ W i := by
    rw [List.mem_cons,mem]
    grind
  have layout : VisitControl.Layout e p b c Z := by
    refine ⟨?_,?_,s.sym,?_,?_⟩
    · have nd : Z.Nodup := members_nodup _
      have := s.ne
      have := s.nb
      have := s.nc
      simp only [List.nodup_cons,List.mem_cons,mem]
      grind
    · have width := s.width
      have z := drop_eq inW
      rw [show Z.length = size (without W p) from members_size _]
      unfold without
      omega
    · exact fun i a j q => s.full _ _ ((all i).mp a) ((all j).mp q)
    · intro i j arc
      have h := s.cover _ _ arc
      rw [List.mem_cons,List.mem_cons,all]
      grind
  have num : n ≤ VisitControl.cap e p b c Z := by
    have extra : bit (e b c) ≤
        (VisitControl.select (fun i => ¬e b i ∧ ¬e c i) Z).length := by
      by_cases bc : e b c
      · rw [bit_true bc]
        obtain ⟨i,wi,ne,x,y⟩ := spare bc
        exact List.length_pos_of_mem (a:=i) ((VisitControl.selected _ _ _).mpr
          ⟨(mem _).mpr ⟨wi,ne⟩,x,y⟩)
      simp [bc]
    rw [capacity_count layout]
    unfold Z at *
    rw [supply_count e W p b inW,supply_count e W p c inW]
    unfold costed at time
    omega
  intro P play
  obtain ⟨v,l,hv,⟨k,t,eq,nd,hit⟩,cover⟩ := meet_free play (layout.limits.1 n num)
  refine ⟨v,hv,?_⟩
  intro i ne pos
  have lim := cover i
  rw [eq,visits_common ne] at lim
  have m : i∈t := Classical.byContradiction fun bad =>
    (Nat.not_le_of_lt pos) (Nat.le_trans lim (Nat.le_of_eq (visits_off bad)))
  have h := hit i m
  exact ⟨Nat.le_trans lim (visits_bound nd i),((mem i).mp h.1).1,h.2⟩

theorem Core.pivot {S : Sites} (h : Core e W b c)
    (no : ¬ e b c) (time : n ≤ costed e W b c)
    {a : Sq} (sub : ∀ i, S i → trio a b c i) (ok : noLine S) :
    Defend n e none (fun v => noLine (fun i => S i ∨ 2 ≤ v i)) := by
  obtain ⟨p,hp,safe⟩ := extend_trio (T:=W) (by rw [h.width]; omega) sub ok
  intro P play
  obtain ⟨v,hv,cap⟩ := h.focus hp time (fun edge => (no edge).elim) _ play
  refine ⟨v,hv,safe.sub ?_⟩
  intro i hi
  rcases hi with si|twice
  · exact .inl si
  right
  exact Classical.byContradiction fun ne => by
    have := (cap i ne (by omega)).1
    omega

end
end Triples
