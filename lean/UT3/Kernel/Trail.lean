import UT3.Kernel.Patch

/-! The path b→c→d removes the asymmetry immediately when the two selected ordinary fields are compatible. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Cross
open Guard Late Prefix Shift Attack Three

variable {a b c d f g h i j k p q r t x y z : Sq} {m n l : Nat} {Z U W S T R V L P D J K : Sites}
    {v : Profile} {e w : Grid} {B : Goal} {u : Board} {z' : Tile} {o : Option Sq} {turn : Bool}


def trail (w : Grid) (b d c : Sq) (J R : Sites) :=
  edge (edge (patch w d b J R) b c) c d

structure Walk (w : Grid) (b d c : Sq) (W S J R : Sites) (m : Nat) : Prop
    extends Layout d b W S, Links w W m where
  subJ : ∀ i, J i → W i
  subR : ∀ i, R i → W i
  num : size J=4
  many : 4≤size R
  jc : ¬J c
  rc : ¬R c
  sc : S c
  safe : noLine (plus S d)
  cover : ∀ i, W i → ¬S i → J i

theorem Walk.use (s : Walk w b d c W S J R m) (time : n+m≤size R+3) :
    Defend n (trail w b d c J R) (aim (trail w b d c J R) b) (Cap d b S W) := by
  let F := trail w b d c J R
  have wc := s.sub _ s.sc
  have nb := s.nb
  have nd := s.nh
  have bd := s.bh
  have no : ¬w d c := fun a => nd (s.src _ _ a)
  have rc := s.rc
  have rd : ¬R d := fun a => nd (s.subR _ a)
  have jd : ¬J d := fun a => nd (s.subJ _ a)
  have bc : F b c := .inl (.inr ⟨rfl,rfl⟩)
  have eq : erase F b c=erase (patch w d b J (plus R c)) d c := by
    have jc := s.jc
    have jb : ¬J b := fun a => nb (s.subJ _ a)
    have rb : ¬R b := fun a => nb (s.subR _ a)
    have wb : ¬w b c := fun a => nb (s.src _ _ a)
    apply grid_eq;unfold F trail edge erase patch plus;grind
  intro B reply
  have play := reply.next bc ⟨d,.inr ⟨rfl,rfl⟩,by grind⟩
  rw [show erase (trail w b d c J R) b c=_ from eq] at play
  have sub : ∀ i, plus R c i → W i := fun i r => r.elim (s.subR _) (fun eq => eq.symm ▸ wc)
  have card : size (plus R c)=size R+1 := insert_eq s.rc
  have many := s.many
  exact s.toLinks.secure s.toLayout s.subJ sub (by omega) s.num (.inr rfl) s.sc (n:=n)
    (by omega) _ play

theorem Walk.doubled (s : Walk w b d c W S J R m) (sp : S p) (np : ¬J p)
    (pc : p≠c) (time : n+m≤size R+3) :
    Secure n (erase (trail w b d c J R) p p) (some b) (Ceiling (pair b d) J) := by
  let e := erase (trail w b d c J R) p p
  have wp := s.sub _ sp
  have wc := s.sub _ s.sc
  have nb := s.nb
  have nd := s.nh
  have bd := s.bh
  have left : e b=plus J c := by
    have wb : ∀ i, ¬w b i := fun i y => nb (s.src _ _ y)
    have jb : ¬J b := fun y => nb (s.subJ _ y)
    have rb : ¬R b := fun y => nb (s.subR _ y)
    funext;unfold e erase trail edge patch plus;grind
  have right : e d=R := by
    have row := s.toLinks.row s.toLayout s.subJ s.subR
    funext i
    have := congrFun row i
    unfold e erase trail edge;grind
  have bounds : Bounds e b d W := by
    refine ⟨bd,nb,nd,s.six,?_⟩
    intro i j y
    have := s.src i j
    have jB := s.subJ i
    have rD := s.subR i
    unfold e erase trail edge patch at y;grind
  have dense : Dense e b d W p m :=
    s.toLinks.close bounds (fun _ _ ip a => ⟨.inl (.inl (.inl a)),by grind⟩)
  have jd : ¬J d := fun a => nd (s.subJ _ a)
  have jb : ¬J b := fun a => nb (s.subJ _ a)
  have rd : ¬R d := fun a => nd (s.subR _ a)
  have jump : Jump e b d c := by
    refine ⟨by grind,by grind,by rw [left];exact .inr rfl,⟨.inr ⟨rfl,rfl⟩,by grind⟩,
      by rw [left];unfold plus;grind,by rw [right];exact rd,by rw [left];unfold plus;grind,?_⟩
    intro i ic y
    rw [left] at y
    exact ⟨.inl (.inl (.inr (.inr (.inr (.inr ⟨rfl,y.resolve_right ic⟩))))),by grind⟩
  have mirror (i : Sq) : e d i ↔ e i d ∧ i≠c := by
    have wd : ¬w i d := fun a => nd (s.src _ _ ((s.sym _ _).mp a))
    have rc := s.rc
    rw [right]
    unfold e erase trail edge patch;grind
  exact (dense.pathway jump mirror s.subJ np s.jc (Nat.le_of_eq s.num)
    (by rw [left];exact fun _ y => .inl y) (n:=n) (by rw [right,s.num];omega))

#print axioms Walk.use


def Pencil (b d p : Sq) (S W J : Sites) (v : Profile) :=
  Cap d b S W v ∨ Ceiling (trio b d p) J v

theorem Pencil.step (v0 : Pencil b d p S W J v) (g : Layout d b W S) (sp : S p) :
    Pencil b d p S W J (add p v) :=
  v0.imp (fun h => h.safe sp g) (fun h => h.step (.inr (.inr rfl)))

theorem Walk.pending (s : Walk w b d c W S J R m) (sp : S p) (np : ¬J p) (nr : ¬R p)
    (pc : p≠c) (time : n+m≤size R+4) :
    Secure n (edge (trail w b d c J R) p b) (some p) (Pencil b d p S W J) := by
  induction n generalizing m w with
  | zero => exact fun _ play => ⟨_,play,.inr .zero⟩
  | succ n ih =>
    intro B play
    rcases play.at with stop|⟨j,x,reply⟩
    · exact ⟨_,stop,.inr .zero⟩
    let F := trail w b d c J R
    let e := edge F p b
    have wp := s.sub _ sp
    have pb : p≠b := fun y => s.nb (y ▸ wp)
    have pd : p≠d := fun y => s.nh (y ▸ wp)
    have bd := s.bh
    have wc := s.sub _ s.sc
    have wb : ¬w p b := fun y => s.nb (s.src _ _ ((s.sym _ _).mp y))
    have off : ¬F p b := by unfold F trail edge patch;grind
    by_cases jb : j=b
    · subst j
      have eq : erase (edge (trail w b d c J R) p b) p b=F := remove_edge off
      rw [eq] at reply
      obtain ⟨v,hv,h⟩ := s.use (n:=n) (by omega) _ reply
      exact ⟨_,hv,.inl (h.safe sp s.toLayout)⟩
    have pj : w p j := by unfold trail edge patch at x;grind
    have wj := s.src _ _ ((s.sym _ _).mp pj)
    have nd := s.nh
    by_cases jp : j=p
    · subst j
      have back : erase e p p p b := ⟨.inr ⟨rfl,rfl⟩,by grind⟩
      have first : F b c := .inl (.inr ⟨rfl,rfl⟩)
      have nxt := reply.next back ⟨c,⟨.inl first,by grind⟩,by grind⟩
      have eq : erase (erase (edge F p b) p p) p b=erase F p p := by
        apply grid_eq;unfold erase edge;grind
      change Race n (erase (erase (edge F p b) p p) p b) _ _ at nxt
      rw [eq] at nxt
      obtain ⟨v,hv,cap⟩ := s.doubled sp np pc (n:=n) (by omega) _ nxt
      exact ⟨_,hv,.inr ((cap.widen (P:=pair b d) (S:=trio b d p)
        (by unfold pair trio;grind) (fun _ y => y)).step (.inr (.inr rfl)))⟩
    have back : erase e p j j p :=
      ⟨.inl (.inl (.inl (.inl ((s.sym _ _).mp pj)))),by grind⟩
    have nxt := reply.next back ⟨b,⟨.inr ⟨rfl,rfl⟩,by grind⟩,by grind⟩
    have eq : erase (erase (edge (trail w b d c J R) p b) p j) j p=
        edge (trail (both w p j) b d c J R) p b := by
      have nb := s.nb
      apply grid_eq;unfold trail edge patch both erase;grind
    rw [eq] at nxt
    have new : Walk (both w p j) b d c W S J R (m+1) :=
      {s with toLinks := s.toLinks.take (Ne.symm jp)}
    obtain ⟨v,hv,c⟩ := ih new (by omega) _ nxt
    exact ⟨_,hv,c.step s.toLayout sp⟩

#print axioms Walk.pending

end Cross
end
end UT3.Kernel
