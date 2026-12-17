import Init

/-!
Visit control in a directed graph. An arc can be taken only once. Its
head prescribes the next source unless the head has no remaining exit.
The quantifiers in Keep and Send explicitly require legal moves on both
sides, up to and including the stated number of visits by X.

This file is independent of the nine-vertex game. It uses no finiteness
hypothesis on the vertex type. The finite sets we count are given by lists.
-/
namespace VisitControl
universe u
variable {V : Type u}
abbrev Graph (V : Type u) := V → V → Prop
abbrev Goal (V : Type u) := List V → Prop

def useArc (e : Graph V) (i j : V) : Graph V :=
  fun a b => e a b ∧ ¬ (a = i ∧ b = j)

def Live (e : Graph V) (i : V) := ∃ j, e i j

def May (e : Graph V) (d : Option V) (i : V) :=
  d = none ∨ d = some i ∨ ∃ j, d = some j ∧ ¬ Live e j

def add (B : Goal V) (i : V) : Goal V := fun rest => B (i :: rest)

/-- X to move. O can enforce B on the list of the next n X sources.
We require the existence of a legal X move at every nonempty step. -/
def Keep : Nat → Graph V → Option V → Goal V → Prop
  | 0, _, _, B => B []
  | n+1, e, d, B =>
    (∃ i j, May e d i ∧ e i j) ∧
    ∀ i j, May e d i → e i j →
      (n = 0 ∧ B [i]) ∨
      ∃ q r, May (useArc e i j) (some j) q ∧ useArc e i j q r ∧
        Keep n (useArc (useArc e i j) q r) (some r) (add B i)

/-- O to move. Stop when the requested number of visits has been made. -/
def Send (n : Nat) (e : Graph V) (d : Option V) (B : Goal V) :=
  (n = 0 ∧ B []) ∨
  ∃ i j, May e d i ∧ e i j ∧ Keep n (useArc e i j) (some j) B

variable {e : Graph V} {d : Option V} {i j p q r : V} {B : Goal V}
    {n : Nat} {T : V → Prop}

theorem May.unique (h : May e (some p) i) (live : Live e p) : i=p := by
  unfold May at h
  grind

theorem keep_at (live : Live e p)
    (go : ∀ j, e p j → Send n (useArc e p j) (some j) (add B p)) :
    Keep (n+1) e (some p) B := by
  rw [Keep]
  obtain ⟨k,hk⟩ := live
  refine ⟨⟨p,k,.inr (.inl rfl),hk⟩,?_⟩
  intro i j h arc
  obtain rfl := h.unique ⟨k,hk⟩
  exact go j arc

def Many (n : Nat) (T : V → Prop) :=
  ∃ l : List V, l.Nodup ∧ n ≤ l.length ∧ ∀ i ∈ l, T i

def drop (T : V → Prop) (p : V) : V → Prop := fun i => T i ∧ i ≠ p

theorem Many.pick (h : Many (n+1) T) : ∃ g, T g := by
  obtain ⟨l,_,enough,inside⟩ := h
  obtain ⟨g,mem⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0<l.length)
  exact ⟨g,inside g mem⟩

theorem Many.less (h : Many (n+1) T) (g : V) : Many n (drop T g) := by
  classical
  obtain ⟨l,nd,enough,inside⟩ := h
  refine ⟨l.erase g,nd.erase _,?_,?_⟩
  · by_cases mem : g∈l
    · rw [List.length_erase_of_mem mem]
      omega
    · rw [List.erase_of_not_mem mem]
      omega
  · intro i mem
    obtain ⟨ne,hit⟩ := nd.mem_erase_iff.mp mem
    exact ⟨inside i hit,ne⟩

/-- At an O turn the only missing entry to a fresh target may be
the arc just taken by X to the prescribed vertex itself. -/
structure Supply (e : Graph V) (T : V → Prop) (d : Option V) : Prop where
  fresh : ∀ g, T g → e g g ∧ ∃ h, h≠g ∧ e g h
  reach : ∀ i g, Live e i → T g → d ≠ some g → e i g

theorem Supply.afterX (h : Supply e T none) (outside : ¬T i) (j : V) :
    Supply (useArc e i j) T (some j) := by
  constructor
  · intro g tg
    obtain ⟨loop,k,ne,hk⟩ := h.fresh g tg
    have gi : g≠i := by grind
    exact ⟨⟨loop,by grind⟩,k,ne,hk,by grind⟩
  · rintro a g ⟨w,aw,_⟩ tg forced
    exact ⟨h.reach a g ⟨w,aw⟩ tg (by simp),by grind⟩

theorem Supply.choose (h : Supply e T d) (existsTarget : ∃ g, T g) :
    ∃ i g, May e d i ∧ e i g ∧ T g ∧ Live (useArc e i g) g ∧
      Supply (useArc e i g) (drop T g) none := by
  have aux (i g : V) (may : May e d i) (arc : e i g) (tg : T g)
      (start : T i → i=g) (forced : ∀ k, T k → d=some k → k=g) :
      ∃ i g, May e d i ∧ e i g ∧ T g ∧ Live (useArc e i g) g ∧
        Supply (useArc e i g) (drop T g) none := by
    obtain ⟨_,j,jg,hj⟩ := h.fresh _ tg
    refine ⟨i,g,may,arc,tg,⟨j,hj,by grind⟩,?_,?_⟩
    · rintro k ⟨tk,kg⟩
      obtain ⟨loop,r,rk,kr⟩ := h.fresh k tk
      have ki : k≠i := by grind
      exact ⟨⟨loop,by grind⟩,r,rk,kr,by grind⟩
    · rintro a k ⟨w,aw,_⟩ ⟨tk,kg⟩ _
      exact ⟨h.reach a k ⟨w,aw⟩ tk (by grind),by grind⟩
  obtain ⟨g,tg⟩ := existsTarget
  cases d with
  | none =>
    exact aux g g (.inl rfl) (h.fresh g tg).1 tg (by simp) (by simp)
  | some i =>
    by_cases active : Live e i
    · by_cases ti : T i
      · exact aux i i (.inr (.inl rfl)) (h.fresh i ti).1 ti (by simp) (by grind)
      · have ne : i≠g := by grind
        exact aux i g (.inr (.inl rfl)) (h.reach _ _ active tg (by grind)) tg
          (by grind) (by grind)
    · have out : ¬T i := fun ti => active ⟨i,(h.fresh i ti).1⟩
      exact aux g g (.inr (.inr ⟨i,rfl,active⟩)) (h.fresh g tg).1 tg (by simp) (by grind)

def Spread (T : V → Prop) (l : List V) := l.Nodup ∧ ∀ i ∈ l, T i

theorem Spread.cons {l : List V} (tp : T p) (h : Spread (drop T p) l) :
    Spread T (p::l) := by
  apply And.intro
  · exact List.nodup_cons.mpr ⟨fun mem => (h.2 p mem).2 rfl,h.1⟩
  · intro i mem
    rcases List.mem_cons.mp mem with rfl|hit
    · exact tp
    · exact (h.2 i hit).1

theorem scatter_aux (h : Supply e T d) (num : Many n T)
    (goal : ∀ l, Spread T l → B l) : Send n e d B := by
  induction n generalizing e T d B with
  | zero => exact .inl ⟨rfl,goal [] ⟨by simp,by simp⟩⟩
  | succ n ih =>
    obtain ⟨i,g,may,ig,tg,live,stock⟩ := h.choose num.pick
    refine .inr ⟨i,g,may,ig,keep_at live ?_⟩
    intro j _
    exact ih (stock.afterX (by simp [drop] : ¬drop T g g) j) (num.less g)
      (fun l ok => goal (g::l) (ok.cons tg))

/-- The distinct-visits lemma. Any forced O source or a free O move works. -/
theorem scatter (h : Supply e T none) (num : Many n T) (d : Option V) :
    Send n e d (Spread T) :=
  scatter_aux ⟨h.fresh,fun i g live tg _ => h.reach i g live tg (by simp)⟩ num
    (fun _ ok => ok)

/-- X may instead start in a specified fresh field. This includes
every possible choice of starting vertex from T. -/
theorem scatter_first (h : Supply e T none) (num : Many (n+1) T) (tp : T p) :
    Keep (n+1) e (some p) (Spread T) := by
  refine keep_at ⟨p,(h.fresh p tp).1⟩ ?_
  intro j _
  have rest : Supply e (drop T p) none :=
    ⟨fun i hit => h.fresh i hit.1,fun i g live tg ne => h.reach i g live tg.1 ne⟩
  exact scatter_aux (rest.afterX (by simp [drop] : ¬drop T p p) j) (num.less p)
    (fun _ ok => ok.cons tp)


/-- Resources for a subsequent distribution, ignoring the distinguished vertex. -/
structure Reserve (e : Graph V) (p : V) (T : V → Prop) : Prop where
  out : ¬ T p
  loop : ∀ g, T g → e g g
  reach : ∀ i g, i≠p → Live e i → T g → e i g

theorem Reserve.thin {w : Graph V} (h : Reserve e p T)
    (sub : ∀ i j, w i j → e i j)
    (stay : ∀ i j, i≠p → j≠p → e i j → w i j) : Reserve w p T := by
  refine ⟨h.out,?_,?_⟩
  · intro g tg
    have gp : g≠p := fun eq => h.out (eq ▸ tg)
    exact stay g g gp gp (h.loop g tg)
  · rintro i g ip ⟨j,ij⟩ tg
    have gp : g≠p := fun eq => h.out (eq ▸ tg)
    exact stay i g ip gp (h.reach i g ip ⟨j,sub _ _ ij⟩ tg)

/-- The last reverse arc q → p is still available. This matters when
a single target q has no second exit away from p. -/
theorem Reserve.finish (h : Reserve e p T) (spent : ¬Live e p) (back : e q p)
    (num : Many n T) (goal : ∀ l, Spread T l → B l) :
    Send n e (some q) B := by
  have qp : q≠p := fun eq => spent ⟨p,eq ▸ back⟩
  have reach (i g : V) (live : Live e i) (tg : T g) : e i g :=
    h.reach i g (by grind) live tg
  match n with
  | 0 => exact .inl ⟨rfl,goal [] ⟨by simp,by simp⟩⟩
  | 1 =>
    obtain ⟨g,tg⟩ := num.pick
    have hit := reach q g ⟨p,back⟩ tg
    have live : Live (useArc e q g) g := by
      by_cases eq : q=g
      · subst g
        exact ⟨p,back,by grind⟩
      · exact ⟨g,h.loop g tg,by grind⟩
    refine .inr ⟨q,g,.inr (.inl rfl),hit,keep_at live ?_⟩
    intro j _
    exact .inl ⟨rfl,goal [g] ⟨by simp,by simpa⟩⟩
  | k+2 =>
    refine scatter_aux ⟨?_,fun i g live tg _ => reach i g live tg⟩ num goal
    intro g tg
    obtain ⟨r,tr,rg⟩ := (num.less g).pick
    exact ⟨h.loop g tg,r,rg,reach g r ⟨g,h.loop g tg⟩ tr⟩

/-- The remaining exits from p all have their reverse. The converse
is unnecessary, since we do not return on the last exit. -/
structure Fan (e : Graph V) (p : V) (R : List V) : Prop where
  nd : R.Nodup
  other : p∉R
  exits : ∀ q, e p q ↔ q∈R
  back : ∀ q ∈ R, e q p

def Together (p : V) (T : V → Prop) (l : List V) :=
  ∃ k rest, l = List.replicate k p ++ rest ∧ Spread T rest

theorem Together.more {l : List V} (h : Together p T l) : Together p T (p::l) := by
  obtain ⟨k,z,rfl,ok⟩ := h
  exact ⟨k+1,z,by simp [List.replicate_succ],ok⟩

theorem Together.start {l : List V} (p : V) (h : Spread T l) : Together p T l :=
  ⟨0,l,rfl,h⟩

variable {R : List V} {m : Nat}

theorem hold (fan : Fan e p R) (reserve : Reserve e p T) (many : Many m T)
    (positive : 0 < R.length) (enough : n ≤ R.length + m)
    (goal : ∀ l, Together p T l → B l) :
    Keep n e (some p) B := by
  classical
  induction n generalizing e R B with
  | zero => exact goal [] (Together.start p ⟨by simp,by simp⟩)
  | succ n ih =>
    obtain ⟨f,hf⟩ := List.length_pos_iff_exists_mem.mp positive
    refine keep_at ⟨f,(fan.exits f).mpr hf⟩ ?_
    intro q pq
    have qr := (fan.exits q).mp pq
    have qp : q ≠ p := by intro eq; exact fan.other (eq ▸ qr)
    have ret : useArc e p q q p := ⟨fan.back q qr,by grind⟩
    have newRes : Reserve (useArc e p q) p T :=
      reserve.thin (fun _ _ h => h.1) (fun _ _ _ _ h => ⟨h,by grind⟩)
    have len := List.length_erase_of_mem qr
    have exits (j) : useArc e p q p j ↔ j∈R.erase q := by
      simp only [useArc,fan.exits,fan.nd.mem_erase_iff]
      grind
    by_cases done : (R.erase q).length = 0
    · have full : ¬Live (useArc e p q) p := by
        rintro ⟨j,pj⟩
        have nn := List.length_pos_iff_exists_mem.mpr ⟨j,(exits j).mp pj⟩
        omega
      have left : Many n T := by
        obtain ⟨l,nd,sz,ts⟩ := many
        exact ⟨l,nd,by omega,ts⟩
      exact newRes.finish full ret left
        (fun l good => goal (p::l) (Together.start p good).more)
    · let w := useArc (useArc e p q) q p
      have next : Fan w p (R.erase q) := by
        refine ⟨fan.nd.erase _,fun mem => fan.other (List.mem_of_mem_erase mem),?_,?_⟩
        · intro j
          change useArc e p q p j ∧ ¬(p=q ∧ j=p) ↔ _
          rw [exits]
          grind
        · intro j mem
          obtain ⟨diff,jr⟩ := fan.nd.mem_erase_iff.mp mem
          exact ⟨⟨fan.back j jr,by grind⟩,by grind⟩
      have nextRes : Reserve w p T :=
        newRes.thin (fun _ _ h => h.1) (fun _ _ _ _ h => ⟨h,by grind⟩)
      exact .inr ⟨q,p,.inr (.inl rfl),ret,
        ih next nextRes (by omega) (by omega) (fun l good => goal (p::l) good.more)⟩


noncomputable section
open scoped Classical

def select (P : V → Prop) (l : List V) := l.filter (fun i => decide (P i))

@[simp] theorem selected (P : V → Prop) (l : List V) (i : V) :
    i ∈ select P l ↔ i∈l ∧ P i := by simp [select]

theorem select_cons (P : V → Prop) (i : V) (l : List V) :
    select P (i::l) = if P i then i::select P l else select P l := by
  simp [select,List.filter_cons]

theorem intersection (P Q : V → Prop) (l : List V) :
    (select P l).length + (select Q l).length ≤
      l.length + (select (fun i => P i ∧ Q i) l).length := by
  induction l with
  | nil => simp [select]
  | cons i l ih =>
    by_cases a : P i <;> by_cases b : Q i <;> simp [select_cons,a,b] <;> omega

/-- The clique is p :: W. We allow any pattern of extra arcs between
b and c, even loops, provided the graph is symmetric. -/
structure Layout (e : Graph V) (p b c : V) (W : List V) : Prop where
  distinct : (b::c::p::W).Nodup
  large : 1 ≤ W.length
  symm : ∀ i j, e i j ↔ e j i
  clique : ∀ i ∈ p::W, ∀ j ∈ p::W, e i j
  closed : ∀ i j, e i j → i∈b::c::p::W

def Common (e : Graph V) (b c : V) (W : List V) :=
  fun i => i∈W ∧ e b i ∧ e c i

def degree (e : Graph V) (i : V) (l : List V) := (select (e i) l).length

variable {b c : V} {W : List V}

theorem Layout.reserved (h : Layout e p b c W) :
    Reserve e p (Common e b c W) := by
  have dis := h.distinct
  simp only [List.nodup_cons,List.mem_cons,not_or] at dis
  have pw : p∉W := by grind
  constructor
  · exact fun mem => pw mem.1
  · rintro g ⟨gw,_⟩
    exact h.clique g (by simp [gw]) g (by simp [gw])
  · rintro i g _ ⟨j,ij⟩ ⟨gw,bg,cg⟩
    have mem := h.closed i j ij
    simp only [List.mem_cons] at mem
    rcases mem with rfl|rfl|inside
    · exact bg
    · exact cg
    · exact h.clique i (List.mem_cons.mpr inside) g (by simp [gw])

theorem Layout.fan (h : Layout e p b c W) :
    Fan (useArc e p p) p (select (e p) (b::c::W)) := by
  have dis := h.distinct
  simp only [List.nodup_cons,List.mem_cons,not_or] at dis
  have nd : (b::c::W).Nodup := by simp only [List.nodup_cons,List.mem_cons]; grind
  have out : p∉b::c::W := by simp only [List.mem_cons]; grind
  refine ⟨List.filter_sublist.nodup nd,?_,?_,?_⟩
  · simp [out]
  · intro q
    rw [selected]
    have covers : e p q → q∈b::c::p::W := fun hit => h.closed q p ((h.symm _ _).mp hit)
    simp only [List.mem_cons] at covers out ⊢
    unfold useArc
    grind
  · intro q hit
    obtain ⟨mem,pq⟩ := (selected _ _ _).mp hit
    exact ⟨(h.symm _ _).mp pq,by grind⟩

theorem Layout.bound (h : Layout e p b c W) :
    degree e b (p::W) + degree e c (p::W) ≤
    (select (e p) (b::c::W)).length + (select (fun i => e b i ∧ e c i) W).length := by
  have all : select (e p) W = W := by
    apply List.filter_eq_self.mpr
    intro i mem
    exact decide_eq_true (h.clique p (by simp) i (by simp [mem]))
  have enough := intersection (e b) (e c) W
  have sb := h.symm b p
  have sc := h.symm c p
  unfold degree
  by_cases x : e p b <;> by_cases y : e p c <;>
    simp only [select_cons,all,sb,sc,x,y,ite_true,ite_false,List.length_cons] <;> omega



/-! A converse. An X player who takes the loop on first entering p
while that loop is available cannot be made to use more moves at p
than the original number of nonloop exits. -/

/-- R covers nonloop exits and reserves at least one slot while the loop
is available. R may overestimate the actual remaining exits. -/
structure Budget (e : Graph V) (p : V) (R : List V) : Prop where
  other : ∀ q, e p q → q≠p → q∈R
  loop : e p p → 0 < R.length

theorem Budget.thin {w : Graph V} (cover : Budget e p R)
    (sub : ∀ i j, w i j → e i j) : Budget w p R :=
  ⟨fun _ hit => cover.other _ (sub _ _ hit),fun loop => cover.loop (sub _ _ loop)⟩

theorem Budget.pick (cover : Budget e p R) (live : ∃ i j, May e d i ∧ e i j) :
    ∃ i j, May e d i ∧ e i j ∧ (if i=p then 1 else 0) ≤ R.length ∧
    ∀ q r, May (useArc e i j) (some j) q → useArc e i j q r →
      ∃ S, Budget (useArc (useArc e i j) q r) p S ∧
           S.length + (if i=p then 1 else 0) ≤ R.length := by
  obtain ⟨i,j,may,hit⟩ := live
  by_cases eq : i=p
  · subst i
    by_cases loop : e p p
    · have pos := cover.loop loop
      refine ⟨p,p,may,loop,by simp; omega,?_⟩
      intro q r legal arc
      by_cases left : Live (useArc e p p) p
      · have hq := legal.unique left
        subst q
        have rp : r≠p := fun eq => arc.2 ⟨rfl,eq⟩
        have mem := cover.other r arc.1 rp
        have len := List.length_erase_of_mem mem
        refine ⟨R.erase r,⟨?_,?_⟩,by simp; omega⟩
        · intro z hz zp
          have zr : z≠r := fun eq => hz.2 ⟨rfl,eq⟩
          exact (List.mem_erase_of_ne zr).mpr (cover.other z hz.1.1 zp)
        · intro u
          exact False.elim (u.1.2 ⟨rfl,rfl⟩)
      · refine ⟨[],⟨?_,?_⟩,by simp; omega⟩
        · intro z hz _
          exact False.elim (left ⟨z,hz.1⟩)
        · intro u
          exact False.elim (left ⟨p,u.1⟩)
    · have jp : j≠p := fun eq => loop (eq ▸ hit)
      have mem := cover.other j hit jp
      have len := List.length_erase_of_mem mem
      have pos := List.length_pos_iff_exists_mem.mpr ⟨j,mem⟩
      refine ⟨p,j,may,hit,by simp; omega,?_⟩
      intro q r _ _
      refine ⟨R.erase j,⟨?_,fun h => False.elim (loop h.1.1)⟩,by simp; omega⟩
      intro z hz zp
      have zj : z≠j := fun eq => hz.1.2 ⟨rfl,eq⟩
      exact (List.mem_erase_of_ne zj).mpr (cover.other z hz.1.1 zp)
  · refine ⟨i,j,may,hit,by simp [eq],?_⟩
    intro q r _ _
    exact ⟨R,cover.thin (fun _ _ h => h.1.1),by simp [eq]⟩

theorem witness (h : Keep n e d B) (cover : Budget e p R) :
    ∃ l : List V, B l ∧ l.length=n ∧ l.count p ≤ R.length := by
  induction n generalizing e d B R with
  | zero => exact ⟨[],h,rfl,by simp⟩
  | succ n ih =>
    rw [Keep] at h
    obtain ⟨i,j,may,hit,cost,next⟩ := cover.pick h.1
    rcases h.2 i j may hit with ⟨rfl,done⟩|⟨q,r,ok,edge,cont⟩
    · refine ⟨[i],done,rfl,?_⟩
      simpa [List.count_cons] using cost
    · obtain ⟨S,small,limit⟩ := next q r ok edge
      obtain ⟨l,good,len,num⟩ := ih cont small
      refine ⟨i::l,good,by simp [len],?_⟩
      simp only [List.count_cons,beq_iff_eq]
      omega

/-- Each visit is either at p or in T, with no repeated member of T
other than p. No restriction on the order of those visits. -/
def OneEach (p : V) (T : V → Prop) (l : List V) :=
  Spread T (select (fun i => i≠p) l)

theorem weaker {l : List V} (h : Together p T l) : OneEach p T l := by
  obtain ⟨k,rest,rfl,nd,ts⟩ := h
  unfold OneEach select
  rw [List.filter_append,List.filter_replicate]
  simp only [ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false,List.nil_append]
  refine ⟨List.filter_sublist.nodup nd,?_⟩
  exact fun i mem => ts i (List.mem_filter.mp mem).1

theorem counted (p : V) (l : List V) :
    l.length = l.count p + (select (fun i => i≠p) l).length := by
  induction l with
  | nil => simp [select]
  | cons i l ih =>
    rw [List.length_cons,List.count_cons,select_cons]
    by_cases eq : i=p
    · rw [ite_eq_left (beq_iff_eq.mpr eq),ite_eq_right (show ¬(i≠p) from fun h => h eq)]
      omega
    · rw [ite_eq_right (mt beq_iff_eq.mp eq),ite_eq_left eq,List.length_cons]
      omega

theorem ceiling (h : Send n e d (OneEach p T)) (cover : Budget e p R)
    {L : List V} (outside : ∀ i, T i → i ∈ L) : n ≤ R.length + L.length := by
  rcases h with ⟨rfl,_⟩|⟨i,j,_,_,keep⟩
  · omega
  obtain ⟨l,⟨nd,ok⟩,len,used⟩ := witness keep (cover.thin (fun _ _ h => h.1))
  have small : (select (fun i => i≠p) l).length ≤ L.length :=
    nd.length_le_of_subset (fun {i} mem => outside i (ok i mem))
  have := counted p l
  omega


/-- Enforcing a stronger condition on the visit list suffices. -/
theorem Keep.relax {C : Goal V} (h : Keep n e d B)
    (f : ∀ l, B l → C l) : Keep n e d C := by
  induction n generalizing e d B C with
  | zero => exact f [] h
  | succ n ih =>
    rw [Keep] at h ⊢
    refine ⟨h.1,?_⟩
    intro i j may arc
    rcases h.2 i j may arc with ⟨last,ok⟩|⟨q,r,a,b,cont⟩
    · exact .inl ⟨last,f _ ok⟩
    · exact .inr ⟨q,r,a,b,ih cont (fun l good => f (i::l) good)⟩

theorem Send.relax {C : Goal V} (h : Send n e d B)
    (f : ∀ l, B l → C l) : Send n e d C := by
  rcases h with ⟨last,ok⟩|⟨q,r,a,b,cont⟩
  · exact .inl ⟨last,f _ ok⟩
  · exact .inr ⟨q,r,a,b,cont.relax f⟩

/-- The exact maximum number of controlled visits in a directed graph.
R lists the nonloop exits of p. L lists the allowed single-use targets.
The winning policy may insist on taking the visits to p first. For the
upper bound on its power we allow any order and any initial O source. -/
theorem visit_bound {L : List V}
    (pp : e p p) (fan : Fan (useArc e p p) p R) (pos : 0 < R.length)
    (reserve : Reserve e p T) (nd : L.Nodup) (set : ∀ i, i∈L ↔ T i) :
    (∀ n, n ≤ R.length + L.length → Send n e none (Together p T)) ∧
    (∀ n d, Send n e d (OneEach p T) → n ≤ R.length + L.length) := by
  constructor
  · intro n bound
    have count : Many L.length T := ⟨L,nd,Nat.le_refl _,fun i mem => (set i).mp mem⟩
    have after : Reserve (useArc e p p) p T :=
      reserve.thin (fun _ _ z => z.1) (fun _ _ _ _ arc => ⟨arc,by grind⟩)
    exact .inr ⟨p,p,.inl rfl,pp,hold fan after count pos bound (fun _ z => z)⟩
  · intro n d play
    have cov : Budget e p R := by
      refine ⟨?_,fun _ => pos⟩
      intro j arc jp
      exact (fan.exits j).mp ⟨arc,by grind⟩
    exact ceiling play cov (fun i hit => (set i).mpr hit)

theorem visit_iff {L : List V}
    (pp : e p p) (fan : Fan (useArc e p p) p R) (pos : 0 < R.length)
    (reserve : Reserve e p T) (nd : L.Nodup) (set : ∀ i, i∈L ↔ T i) :
    Send n e none (OneEach p T) ↔ n ≤ R.length + L.length := by
  have result := visit_bound pp fan pos reserve nd set
  exact ⟨result.2 n none,fun h => (result.1 n h).relax (fun _ t => weaker t)⟩

def cap (e : Graph V) (p b c : V) (W : List V) :=
  degree e p (b::c::W) + (select (fun i => e b i ∧ e c i) W).length

theorem Layout.limits (h : Layout e p b c W) :
    (∀ n, n ≤ cap e p b c W → Send n e none (Together p (Common e b c W))) ∧
    (∀ n d, Send n e d (OneEach p (Common e b c W)) → n ≤ cap e p b c W) := by
  have pp := h.clique p (by simp) p (by simp)
  have nd : W.Nodup :=
    (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp h.distinct).2).2).2
  have pos : 0 < (select (e p) (b::c::W)).length := by
    have large := h.large
    obtain ⟨g,gw⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0<W.length)
    exact List.length_pos_iff_exists_mem.mpr
      ⟨g,(selected _ _ _).mpr ⟨by simp [gw],h.clique p (by simp) g (by simp [gw])⟩⟩
  exact visit_bound pp h.fan pos h.reserved
    (L:=select (fun i => e b i ∧ e c i) W)
    (List.filter_sublist.nodup nd) (fun i => selected _ _ i)

/-- The number of nonloop exits at p plus the number of common
neighbours outside p is the exact limit, even for interleaved visits. -/
theorem capacity (h : Layout e p b c W) :
    Send n e none (OneEach p (Common e b c W)) ↔ n ≤ cap e p b c W :=
  ⟨h.limits.2 _ _,fun le => (h.limits.1 n le).relax (fun _ t => weaker t)⟩

/-- With two additional vertices the guaranteed number of visits
is at least the sum of their degrees into the clique. -/
theorem two_extra (h : Layout e p b c W) :
    Send (degree e b (p::W) + degree e c (p::W)) e none
      (Together p (Common e b c W)) :=
  h.limits.1 _ h.bound

end

#print axioms scatter
#print axioms scatter_first
#print axioms visit_bound
#print axioms visit_iff
#print axioms capacity
#print axioms two_extra

end VisitControl
