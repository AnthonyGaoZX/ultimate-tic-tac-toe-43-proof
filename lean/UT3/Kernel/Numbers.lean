import UT3.Kernel.CentralPlay

/-! Counting distinct histories via finite lists, without materializing the lists or merging permutations. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Optimal
open Prefix Late Shift Three Cross

variable {n t : Nat} {x : Bool} {z : Plain} {u : Board} {past rest plan : List Move}
    {A B D : Player} {m : Move}


variable {b d f g i j k p : Sq} {path : List Sq} {K : Sites} {m₁ m₂ m₃ m₄ : Move}

variable {α β : Type} {P Q : α → Prop} {R : β → Prop}

def Count (P : α → Prop) (n : Nat) : Prop :=
  ∃ l : List α, l.Nodup ∧ l.length=n ∧ ∀ x, x∈l ↔ P x

theorem Count.congr (c : Count P n) (eq : ∀ x, P x ↔ Q x) : Count Q n := by
  obtain ⟨l,nd,len,all⟩ := c
  exact ⟨l,nd,len,fun x => (all x).trans (eq x)⟩

theorem Count.zero (h : ∀ x, ¬P x) : Count P 0 :=
  ⟨[],by simp,rfl,by simp [h]⟩

theorem Count.one (x : α) : Count (fun y => y=x) 1 :=
  ⟨[x],by simp,rfl,by simp⟩

theorem Count.unique (h : Count P n) (g : Count P t) : n=t := by
  obtain ⟨l,nd,rfl,all⟩ := h
  obtain ⟨s,nd',rfl,all'⟩ := g
  exact ((List.perm_ext_iff_of_nodup nd nd').mpr
    (fun x => (all x).trans (all' x).symm)).length_eq

theorem Count.union (a : Count P n) (b : Count Q t) (dis : ∀ x, P x → ¬Q x) :
    Count (fun x => P x ∨ Q x) (n+t) := by
  obtain ⟨l,nd,rfl,al⟩ := a
  obtain ⟨s,nd',rfl,ar⟩ := b
  refine ⟨l++s,List.nodup_append.mpr ⟨nd,nd',?_⟩,List.length_append,by simp [al,ar]⟩
  intro i hi j hj eq
  subst i
  exact dis j ((al j).mp hi) ((ar j).mp hj)

theorem Count.map (a : Count P n) (f : α → β)
    (inj : ∀ x y, P x → P y → f x=f y → x=y) :
    Count (fun y => ∃ x, P x ∧ f x=y) n := by
  obtain ⟨l,nd,rfl,al⟩ := a
  refine ⟨l.map f,?_,List.length_map f,by simp [al]⟩
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ nd
  intro x y hx hy ne hit
  exact ne (inj x y ((al x).mp hx) ((al y).mp hy) hit)

theorem sumList (l : List α) (F : α → β → Prop) (cost : α → Nat)
    (nd : l.Nodup) (cards : ∀ i ∈ l, Count (F i) (cost i))
    (dis : ∀ i ∈ l, ∀ j ∈ l, ∀ x, F i x → F j x → i=j) :
    Count (fun x => ∃ i ∈ l, F i x) (l.map cost).sum := by
  induction l with
  | nil => exact Count.zero (by simp)
  | cons i l ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    have a := cards i (by simp)
    have b := ih nd (fun j hj => cards j (List.mem_cons_of_mem _ hj))
        (fun j hj k hk => dis j (List.mem_cons_of_mem _ hj) k (List.mem_cons_of_mem _ hk))
    have d : ∀ x, F i x → ¬∃ j ∈ l, F j x := by
      rintro x hit ⟨j,hj,g⟩
      have eq := dis i (by simp) j (List.mem_cons_of_mem _ hj) x hit g
      exact fresh (eq.symm ▸ hj)
    rw [List.map_cons,List.sum_cons]
    exact (a.union b d).congr (by simp)

def sumOver (Y : Sites) (f : Sq → Nat) := tally (fun i => if Y i then f i else 0)

theorem sum9 (Y : Sites) (F : Sq → α → Prop) (f : Sq → Nat)
    (cards : ∀ i, Y i → Count (F i) (f i))
    (dis : ∀ i j, Y i → Y j → ∀ x, F i x → F j x → i=j) :
    Count (fun x => ∃ i, Y i ∧ F i x) (sumOver Y f) := by
  have a (i : Sq) (_ : i∈squares) : Count (fun x => Y i ∧ F i x) (if Y i then f i else 0) := by
    by_cases y : Y i
    · rw [ite_eq_left y]
      exact (cards i y).congr (by simp [y])
    rw [ite_eq_right y]
    exact Count.zero (by simp [y])
  let g := fun i => if Y i then f i else 0
  have h := sumList squares (fun i x => Y i ∧ F i x) g (by decide) a
    (fun i _ j _ x p q => dis i j p.1 q.1 x p.2 q.2)
  have eq : (squares.map g).sum=tally g := by
    rw [show squares=[0,1,2,3,4,5,6,7,8] from rfl]
    simp [tally,Nat.add_assoc]
  rw [eq] at h
  exact h.congr (by simp [squares])


theorem total_mul (v : Profile) (n : Nat) :
    tally (fun i => v i*n)=tally v*n := by simp only [tally,Nat.add_mul]

theorem sum_fixed (K : Sites) (n : Nat) : sumOver K (fun _ => n)=size K*n := by
  have eq : (fun i => if K i then n else 0) = fun i => bit (K i)*n := by
    funext i;unfold bit;split <;> simp
  rw [sumOver,eq,total_mul];rfl

theorem bySite (K : Sites) : Count K (size K) := by
  have a := sum9 K (fun i j => j=i) (fun _ => 1) (fun i _ => Count.one i)
    (fun i j _ _ _ p q => p.symm.trans q)
  rw [sum_fixed,Nat.mul_one] at a
  exact a.congr (by simp)

theorem sumUniform {F : α → β → Prop} (c : Count P n)
    (card : ∀ i, P i → Count (F i) t)
    (dis : ∀ i j, P i → P j → ∀ x, F i x → F j x → i=j) :
    Count (fun x => ∃ i, P i ∧ F i x) (n*t) := by
  obtain ⟨xs,nd,rfl,ok⟩ := c
  have a := sumList xs F (fun _ => t) nd (fun i hi => card i ((ok i).mp hi))
    (fun i hi j hj => dis i j ((ok i).mp hi) ((ok j).mp hj))
  have eq : (xs.map (fun _ => t)).sum=xs.length*t := by
    clear a nd ok
    induction xs with
    | nil => simp
    | cons i l ih => simp [ih,Nat.succ_mul,Nat.add_comm]
  rw [eq] at a
  exact a.congr (by simp [ok])

theorem Count.cons {P : List α → Prop} (c : Count P n) (i : α) :
    Count (fun l => ∃ r, P r ∧ i::r=l) n :=
  c.map (i :: ·) (by simp)

theorem Count.before {P : List α → Prop} (c : Count P n) (l : List α) :
    Count (fun a => ∃ r, P r ∧ l++r=a) n :=
  c.map (l ++ ·) (by simp)

def Tuples (K : Sites) (t : Nat) (xs : List Sq) :=
  xs.length=t ∧ xs.Nodup ∧ ∀ i∈xs, K i

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fact n

theorem tuples (sz : size K=t) : Count (Tuples K t) (fact t) := by
  induction t generalizing K with
  | zero =>
    rw [fact]
    exact (Count.one ([] : List Sq)).congr (by simp [Tuples])
  | succ t ih =>
    let F := fun i l => ∃ r, Tuples (without K i) t r ∧ i::r=l
    have a : ∀ i, K i → Count (F i) (fact t) := by
      intro i y
      have d : size (without K i)+1=size K := drop_eq y
      exact (ih (by exact Nat.succ.inj (d.trans sz))).cons i
    have dis : ∀ i j, K i → K j → ∀ x, F i x → F j x → i=j := by
      rintro i j _ _ x ⟨r,_,rfl⟩ ⟨s,_,eq⟩
      exact (List.cons.inj eq).1.symm
    have c := sumUniform (bySite K) a dis
    rw [sz] at c
    rw [fact]
    apply c.congr
    intro l
    cases l with
    | nil => simp [F,Tuples]
    | cons i is =>
      simp [F,Tuples,without,List.nodup_cons]
      grind

#print axioms tuples


end Optimal
end
end UT3.Kernel
