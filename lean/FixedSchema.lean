import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Push
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
/- DB -/







namespace Fixed

structure Label (A : Type) where
  ex : Bool
  read : A
  dir : Bool

structure DB (A : Type) where
  V : Type
  root : V
  edge : V → Label A → V → Prop
  stop : V → Prop
  aux : V → V → Prop
  mark : V → Prop

variable {A : Type} {G H J : DB A}

structure Hom (G H : DB A) where
  f : G.V → H.V
  root : f G.root = H.root
  edge : ∀ {x l y}, G.edge x l y → H.edge (f x) l (f y)
  stop : ∀ {x}, G.stop x → H.stop (f x)
  aux : ∀ {x y}, G.aux x y → H.aux (f x) (f y)
  mark : ∀ {x}, G.mark x → H.mark (f x)

def Hom.comp (h : Hom G H) (k : Hom H J) : Hom G J where
  f x := k.f (h.f x)
  root := by rw [h.root,k.root]
  edge e := k.edge (h.edge e)
  stop e := k.stop (h.stop e)
  aux e := k.aux (h.aux e)
  mark e := k.mark (h.mark e)

def To (G H : DB A) := Nonempty (Hom G H)

lemma To.trans (h : To G H) (k : To H J) : To G J :=
  h.elim fun f => k.elim fun g => ⟨f.comp g⟩

def DB.fact (D : DB A) (x : D.V) (l : Option (Label A)) (y : D.V) : Prop :=
  match l with
  | some b => D.edge x b y
  | none => D.aux x y

def DB.link (D : DB A) (x y : D.V) : Prop := ∃ l, D.fact x l y

def DB.safe (D : DB A) : Prop :=
  D.stop D.root ∨ D.mark D.root ∨ ∃ y, D.link D.root y ∨ D.link y D.root

def Query (D : DB A) := Finite D.V ∧ D.safe

/- A rank and the unique parent condition describe a tree. No two
   differently labeled atoms may join the same unordered vertex pair. -/
structure Tree (D : DB A) : Prop where
  query : Query D
  simple : ∀ x y l m, D.fact x l y → D.fact x m y → l = m
  asymm : ∀ x y, D.link x y → ¬D.link y x
  depth : ∃ d : D.V → ℕ, d D.root = 0 ∧
    (∀ x y, D.link x y → d x + 1 = d y ∨ d y + 1 = d x) ∧
    ∀ y, y ≠ D.root → ∃! x, (D.link x y ∨ D.link y x) ∧ d x + 1 = d y

structure Sample (A I : Type) where
  pos : I → DB A
  neg : DB A

variable {I : Type}

def Fits (E : Sample A I) (D : DB A) : Prop :=
  (∀ i, To D (E.pos i)) ∧ ¬ To D E.neg

def Weak (E : Sample A I) (C : DB A → Prop) (D : DB A) : Prop :=
  C D ∧ Fits E D ∧ ∀ Q : DB A, C Q → Fits E Q → To Q D → To D Q

def ExistsWeak (E : Sample A I) (C : DB A → Prop) : Prop :=
  ∃ D : DB A, Weak E C D

end Fixed

/- Obstruction -/


namespace Fixed

variable {A : Type} {D G : DB A}

inductive Bad (D : DB A) : D.V → Prop where
  | halt {x} : D.stop x → Bad D x
  | one {x a b y} : D.edge x ⟨false,a,b⟩ y → Bad D y → Bad D x
  | two {x a c y z} : D.edge x ⟨true,a,false⟩ y → D.edge x ⟨true,c,true⟩ z →
      Bad D y → Bad D z → Bad D x

def Guard (D : DB A) : Prop := ∀ a b y, ¬ D.edge D.root ⟨true,a,b⟩ y

def ChoiceEdge (x : Option Bool) (l : Label A) (y : Option Bool) : Prop :=
  ∀ b, x = some b → (l.ex = false ∨ l.dir = b) → y ≠ none

def negative (A : Type) : DB A where
  V := Option Bool × Bool
  root := (some false,false)
  edge x l y := ChoiceEdge x.1 l y.1
  stop x := x.1 = none
  aux x y := x.2 = y.2
  mark x := x.2 = true

lemma Bad.map {x : D.V} (h : Bad D x) (f : Hom D G) : Bad G (f.f x) := by
  induction h with
  | halt a => exact .halt (f.stop a)
  | one e _ h => exact .one (f.edge e) h
  | two e d _ _ h k => exact .two (f.edge e) (f.edge d) h k

lemma Bad.wild {x : (negative A).V} (h : Bad (negative A) x) : x.1 = none := by
  induction h with
  | halt p => exact p
  | @one x a b y e _ ih =>
    cases eq : x.1 with
    | none => rfl
    | some d => exact False.elim ((show ChoiceEdge x.1 ⟨false,a,b⟩ y.1 from e)
        d eq (.inl rfl) ih)
  | @two x a c y z e f _ _ ih ik =>
    cases eq : x.1 with
    | none => rfl
    | some d =>
      cases d
      · exact False.elim ((show ChoiceEdge x.1 ⟨true,a,false⟩ y.1 from e)
          false eq (.inr rfl) ih)
      · exact False.elim ((show ChoiceEdge x.1 ⟨true,c,true⟩ z.1 from f)
          true eq (.inr rfl) ik)

lemma Bad.blocks (h : Bad D D.root) : ¬ To D (negative A) := by
  rintro ⟨f⟩
  have b := h.map f
  rw [f.root] at b
  have k : (some false : Option Bool) = none := b.wild
  contradiction

def Darts (D : DB A) (x : D.V) (b : Bool) :=
  ∃ a y, D.edge x ⟨true,a,b⟩ y ∧ Bad D y

noncomputable section
open Classical

def colour (D : DB A) (x : D.V) : Option Bool :=
  if Bad D x then none else some (if Darts D x false then true else false)

lemma colour_root (h : Guard D) (z : ¬ Bad D D.root) :
    colour D D.root = some false := by
  have no : ¬ Darts D D.root false := by
    rintro ⟨a,y,e,_⟩
    exact h _ _ y e
  simp [colour,z,no]

lemma colour_edge {x y : D.V} {l : Label A} (e : D.edge x l y) :
    ChoiceEdge (colour D x) l (colour D y) := by
  intro b eq h
  have nx : ¬ Bad D x := by intro t; simp [colour,t] at eq
  have ny : ¬ Bad D y := by
    intro t
    rcases l with ⟨u,a,d⟩
    cases u
    · exact nx (.one e t)
    have db : d = b := h.resolve_left (by simp)
    subst b
    have s : (if Darts D x false then true else false) = d :=
      Option.some.inj (by simpa only [colour,if_neg nx] using eq)
    cases d
    · have u : Darts D x false := ⟨a,y,e,t⟩
      simp [u] at s
    · by_cases r : Darts D x false
      · obtain ⟨c,z,g,p⟩ := r
        exact nx (.two g e p t)
      · simp [r] at s
  simp [colour,ny]

def Adj (D : DB A) (x y : D.V) := D.aux x y ∨ D.aux y x

lemma Adj.flip {x y : D.V} (a : Adj D x y) : Adj D y x := Or.symm a

inductive Walk (D : DB A) : ℕ → D.V → Prop where
  | root : Walk D 0 D.root
  | step {x y n} : Walk D n x → Adj D x y → Walk D (n+1) y

def Hit (D : DB A) := ∃ n y, Walk D n y ∧ D.mark y

lemma Walk.map {x : D.V} {n : ℕ} (w : Walk D n x) (f : Hom D G) :
    Walk G n (f.f x) := by
  induction w with
  | root => rw [f.root]; exact .root
  | step _ a h =>
    exact .step h (a.imp (fun e => f.aux e) (fun e => f.aux e))

lemma Hit.blocks (h : Hit D) : ¬ To D (negative A) := by
  obtain ⟨n,y,w,p⟩ := h
  rintro ⟨f⟩
  have b : ∀ {k} {z : (negative A).V}, Walk (negative A) k z → z.2 = false := by
    intro k z w
    induction w with
    | root => rfl
    | @step x y _ _ a ih =>
      have e : x.2 = y.2 := a.elim (fun h => h) (fun h => Eq.symm h)
      exact e.symm.trans ih
  have t : (f.f y).2 = true := f.mark p
  exact Bool.noConfusion (t.symm.trans (b (w.map f)))

def seen (D : DB A) (x : D.V) := ∃ n, Walk D n x

lemma negative_map (g : Guard D) (no : ¬ Bad D D.root) (miss : ¬ Hit D) :
    To D (negative A) := by
  let f : D.V → (negative A).V := fun x => (colour D x,if seen D x then false else true)
  refine ⟨f,?_,?_,?_,?_,?_⟩
  · have r : seen D D.root := ⟨0,.root⟩
    change (colour D D.root,if seen D D.root then false else true) = (some false,false)
    rw [if_pos r,colour_root g no]
  · exact fun e => colour_edge e
  · intro x p
    change colour D x = none
    simp [colour,show Bad D x from .halt p]
  · intro x y a
    have b : seen D x ↔ seen D y := by
      constructor
      · rintro ⟨k,w⟩; exact ⟨_,w.step (.inl a)⟩
      · rintro ⟨k,w⟩; exact ⟨_,w.step (.inr a)⟩
    change (if seen D x then false else true) = (if seen D y then false else true)
    simp [b]
  · intro x m
    have b : ¬ seen D x := by rintro ⟨n,w⟩; exact miss ⟨n,x,w,m⟩
    exact if_neg b

lemma obstruction (g : Guard D) :
    ¬ To D (negative A) ↔ Bad D D.root ∨ Hit D := by
  constructor
  · intro h; by_contra! no; exact h (negative_map g no.1 no.2)
  exact fun p => p.elim Bad.blocks Hit.blocks

end
end Fixed

/- Syntax -/


namespace Fixed

inductive Plan (A : Type) where
  | terminal
  | single (a : A) (b : Bool) (t : Plan A)
  | split (a c : A) (s t : Plan A)

namespace Plan
variable {A : Type} {p s t u : Plan A} {G : DB A} {a b : Label A} {w : List Bool}

inductive Next : Plan A → Label A → Plan A → Prop where
  | single {a : A} {b : Bool} {t : Plan A} : Next (.single a b t) ⟨false,a,b⟩ t
  | left {a c : A} {s t : Plan A} : Next (.split a c s t) ⟨true,a,false⟩ s
  | right {a c : A} {s t : Plan A} : Next (.split a c s t) ⟨true,c,true⟩ t

lemma Next.unique (h : Next p a s) (g : Next p b t) (e : a.dir=b.dir) :
    a=b ∧ s=t := by
  cases h <;> cases g <;> simp_all

def height : Plan A → ℕ
  | .terminal => 0
  | .single _ _ s => height s + 1
  | .split _ _ s t => height s + height t + 1

lemma Next.lt (h : Next p a t) : t.height < p.height := by
  cases h <;> simp only [height] <;> omega

inductive At (p : Plan A) : List Bool → Plan A → Prop where
  | root : At p [] p
  | step {w : List Bool} {s t : Plan A} {l : Label A} : At p w s → Next s l t → At p (l.dir :: w) t

lemma At.bound (h : At p w s) : w.length + s.height ≤ p.height := by
  induction h with
  | root => simp
  | step _ n ih => simp only [List.length_cons]; have := n.lt; omega

lemma At.inv {d : Bool} (h : At p (d::w) t) :
    ∃ q l, At p w q ∧ Next q l t ∧ l.dir = d := by
  cases h with
  | step a b => exact ⟨_,_,a,b,rfl⟩

lemma At.unique (h : At p w s) (g : At p w t) : s=t := by
  induction h generalizing t with
  | root => cases g; rfl
  | step h e ih =>
    obtain ⟨q,l,h',e',eq⟩ := At.inv g
    have eq' := ih h'
    subst q
    exact (e.unique e' eq.symm).2

abbrev Node (p : Plan A) := {v : List Bool × Plan A // At p v.1 v.2}

def word (x : Node p) := x.val.1
def shape (x : Node p) := x.val.2

lemma valid (x : Node p) : At p (word x) (shape x) := x.property

lemma node_ext {x y : Node p} (w : word x = word y) : x=y := by
  have e := valid x
  rw [w] at e
  exact Subtype.ext (Prod.ext w (e.unique (valid y)))

lemma bounded_words (n : ℕ) : {w : List Bool | w.length ≤ n}.Finite := by
  induction n with
  | zero =>
    exact (Set.finite_singleton []).subset fun w h => by
      change w.length ≤ 0 at h
      simpa using h
  | succ n ih =>
    apply ((Set.finite_singleton []).union ((ih.image (List.cons false)).union
      (ih.image (List.cons true)))).subset
    intro w hw
    change w.length ≤ n+1 at hw
    cases w with
    | nil => exact .inl rfl
    | cons x w =>
      have t := Nat.le_of_succ_le_succ hw
      cases x
      · exact .inr (.inl ⟨w,t,rfl⟩)
      · exact .inr (.inr ⟨w,t,rfl⟩)

instance (p : Plan A) : Finite (Node p) := by
  let W := {w : List Bool | w.length ≤ p.height}
  let : Finite W := (bounded_words p.height).to_subtype
  let f : Node p → W := fun x =>
    ⟨word x,le_trans (Nat.le_add_right _ _) (valid x).bound⟩
  exact Finite.of_injective f (fun _ _ h => node_ext (congrArg Subtype.val h))

def top (p : Plan A) : Node p := ⟨([],p),.root⟩
def child (x : Node p) (h : Next (shape x) a s) : Node p :=
  ⟨(a.dir :: word x,s),.step (valid x) h⟩

def graph (p : Plan A) : DB A where
  V := Node p
  root := top p
  edge x l y := Next (shape x) l (shape y) ∧ word y = l.dir :: word x
  stop x := shape x = .terminal
  aux _ _ := False
  mark _ := False

lemma go (x : Node p) (h : Next (shape x) a s) :
    p.graph.edge x a (child x h) := ⟨h,rfl⟩

lemma source {x y : Node p} (h : p.graph.link x y) :
    ∃ l, Next (shape x) l (shape y) ∧ word y = l.dir :: word x := by
  obtain ⟨l,e⟩ := h
  cases l with
  | none => exact False.elim e
  | some l => exact ⟨l,e⟩

lemma rank {x y : Node p} (h : p.graph.link x y) :
    (word x).length + 1 = (word y).length := by
  obtain ⟨_,_,e⟩ := source h
  simp [e]

end Plan
end Fixed

/- Evaluate -/


namespace Fixed.Plan
variable {A : Type} {p s t : Plan A} {G : DB A} {l : Label A}

lemma parent (y : Node p) (h : y ≠ top p) :
    ∃ x : Node p, p.graph.link x y := by
  have v := valid y
  cases e : word y with
  | nil => exact False.elim (h (node_ext e))
  | cons d w =>
    rw [e] at v
    obtain ⟨q,l,hx,ed,eq⟩ := At.inv v
    refine ⟨⟨(w,q),hx⟩,some l,ed,?_⟩
    rw [e,eq]; rfl

lemma safe (p : Plan A) : p.graph.safe := by
  cases p with
  | terminal => exact .inl rfl
  | single a d s =>
    let e : Next (.single a d s) ⟨false,a,d⟩ s := .single
    exact .inr (.inr ⟨_,.inl ⟨some _,go (top (.single a d s)) e⟩⟩)
  | split a b s t =>
    let e : Next (.split a b s t) ⟨true,a,false⟩ s := .left
    exact .inr (.inr ⟨_,.inl ⟨some _,go (top (.split a b s t)) e⟩⟩)

theorem tree (p : Plan A) : Tree p.graph where
  query := ⟨inferInstanceAs (Finite (Node p)),p.safe⟩
  simple := by
    intro x y l m h k
    cases l with
    | none => exact False.elim h
    | some l =>
      cases m with
      | none => exact False.elim k
      | some m =>
        change Next (shape x) l (shape y) ∧ word y = l.dir :: word x at h
        change Next (shape x) m (shape y) ∧ word y = m.dir :: word x at k
        exact congrArg some (h.1.unique k.1 (List.cons.inj (h.2.symm.trans k.2)).1).1
  asymm := by
    intro x y h k
    have := rank h; have := rank k; omega
  depth := by
    refine ⟨fun x => (word x).length,rfl,fun _ _ e => .inl (rank e),?_⟩
    intro y hy
    obtain ⟨x,h⟩ := parent y hy
    refine ⟨x,⟨.inl h,rank h⟩,?_⟩
    rintro z ⟨a,b⟩
    rcases a with a|a
    · obtain ⟨_,_,hx⟩ := source h
      obtain ⟨_,_,hz⟩ := source a
      exact node_ext (List.cons.inj (hz.symm.trans hx)).2
    · change (word z).length + 1 = (word y).length at b
      have := rank a; omega

def Holds (D : DB A) (x : D.V) : Plan A → Prop
  | .terminal => D.stop x
  | .single a b s => ∃ y, D.edge x ⟨false,a,b⟩ y ∧ Holds D y s
  | .split a c s t => (∃ y, D.edge x ⟨true,a,false⟩ y ∧ Holds D y s) ∧
      (∃ y, D.edge x ⟨true,c,true⟩ y ∧ Holds D y t)

lemma subholds {x : G.V} (e : Next p l s) (h : Holds G x p) :
    ∃ y, G.edge x l y ∧ Holds G y s := by
  cases e with
  | single => exact h
  | left => rw [Holds] at h; exact h.1
  | right => rw [Holds] at h; exact h.2

lemma cert {x : G.V} (h : Bad G x) : ∃ p, Holds G x p := by
  induction h with
  | halt a => exact ⟨.terminal,a⟩
  | @one x a b y e _ ih =>
    obtain ⟨t,r⟩ := ih
    exact ⟨.single a b t,y,e,r⟩
  | @two x a c y z e f _ _ ih ik =>
    obtain ⟨s,r⟩ := ih
    obtain ⟨t,u⟩ := ik
    exact ⟨.split a c s t,⟨y,e,r⟩,z,f,u⟩

lemma graph_bad (p : Plan A) : Bad p.graph p.graph.root := by
  suffices ∀ s, ∀ x : Node p, shape x = s → Bad p.graph x from this p (top p) rfl
  intro s
  induction s with
  | terminal => exact fun _ h => .halt h
  | single a b s ih =>
    intro x h
    have e : Next (shape x) ⟨false,a,b⟩ s := by rw [h]; exact .single
    exact .one (go x e) (ih _ rfl)
  | split a c s t ih ik =>
    intro x h
    have e : Next (shape x) ⟨true,a,false⟩ s := by rw [h]; exact .left
    have f : Next (shape x) ⟨true,c,true⟩ t := by rw [h]; exact .right
    exact .two (go x e) (go x f) (ih _ rfl) (ik _ rfl)

end Fixed.Plan

/- Represent -/


namespace Fixed.Plan
noncomputable section
open Classical
variable {A : Type} {p s t : Plan A} {G : DB A} {l : Label A} {w : List Bool}

def fitsChild (p : Plan A) (D : DB A) (w : List Bool) (b : Bool) (x y : D.V) : Prop :=
  ∀ {s l t}, At p w s → Next s l t → l.dir = b → D.edge x l y ∧ Holds D y t

def chooseChild (p : Plan A) (D : DB A) (w : List Bool) (b : Bool) (x : D.V) : D.V :=
  if h : ∃ y, fitsChild p D w b x y then h.choose else x

def reach (p : Plan A) (D : DB A) : List Bool → D.V
  | [] => D.root
  | b::w => chooseChild p D w b (reach p D w)

lemma realiseStep (v : At p w s) (e : Next s l t) (h : Holds G (reach p G w) s) :
    G.edge (reach p G w) l (reach p G (l.dir::w)) ∧ Holds G (reach p G (l.dir::w)) t := by
  have ex : ∃ y, fitsChild p G w l.dir (reach p G w) y := by
    obtain ⟨y,g,k⟩ := subholds e h
    refine ⟨y,?_⟩
    intro q m u v' e' b
    have eq := v.unique v'
    subst q
    obtain ⟨rfl,rfl⟩ := e.unique e' b.symm
    exact ⟨g,k⟩
  rw [reach,chooseChild,dif_pos ex]
  exact ex.choose_spec v e rfl

lemma reaches (h : Holds G G.root p) (v : At p w s) : Holds G (reach p G w) s := by
  induction v with
  | root => exact h
  | step v e ih => exact (realiseStep v e ih).2

theorem represent (h : Holds G G.root p) : To p.graph G := by
  refine ⟨fun x => reach p G (word x),rfl,?_,?_,?_,?_⟩
  · intro x l y e
    change Next (shape x) l (shape y) ∧ word y = l.dir :: word x at e
    rw [e.2]
    exact (realiseStep (valid x) e.1 (reaches h (valid x))).1
  · intro x e
    have z := reaches h (valid x)
    change shape x = .terminal at e
    rw [e] at z
    exact z
  · intro _ _ f; exact False.elim f
  · intro _ f; exact False.elim f

lemma reflect_bad (f : Hom G p.graph) {x : G.V} (b : Bad G x) :
    Holds G x (shape (f.f x)) := by
  induction b with
  | halt h =>
    have e : shape (f.f _) = .terminal := f.stop h
    rw [e]; exact h
  | @one x a b y h _ ih =>
    have n : Next (shape (f.f x)) ⟨false,a,b⟩ (shape (f.f y)) := (f.edge h).1
    have ident : ∀ {m s : Plan A}, Next m ⟨false,a,b⟩ s → m = .single a b s := by
      intro m s h; cases h; rfl
    rw [ident n]
    exact ⟨y,h,ih⟩
  | @two x a c y z h k _ _ ih ik =>
    have n : Next (shape (f.f x)) ⟨true,a,false⟩ (shape (f.f y)) := (f.edge h).1
    have r : Next (shape (f.f x)) ⟨true,c,true⟩ (shape (f.f z)) := (f.edge k).1
    have ident : ∀ {m s t : Plan A}, Next m ⟨true,a,false⟩ s → Next m ⟨true,c,true⟩ t →
        m = .split a c s t := by
      intro m s t h k; cases h; cases k; rfl
    rw [ident n r]
    exact ⟨⟨y,h,ih⟩,z,k,ik⟩

lemma reflect (f : Hom G p.graph) (b : Bad G G.root) : To p.graph G := by
  have h := reflect_bad f b
  rw [f.root] at h
  exact represent h

end
end Fixed.Plan

/- Zigzag -/


namespace Fixed
variable {A : Type} {D : DB A} {n : ℕ} {x : D.V}

lemma Walk.extend (w : Walk D n x) (ne : x ≠ D.root) : Walk D (n+2) x := by
  cases w with
  | root => contradiction
  | step h a => exact ((h.step a).step a.flip).step a

lemma Walk.sequence (w : Walk D n x) :
    ∃ f : ℕ → D.V, f 0 = D.root ∧ f n = x ∧ ∀ t < n, Adj D (f t) (f (t+1)) := by
  induction w with
  | root => exact ⟨fun _ => D.root,rfl,rfl,by simp⟩
  | @step u v m h a ih =>
    obtain ⟨f,r,e,p⟩ := ih
    refine ⟨fun t => if t ≤ m then f t else v,by simp [r],by simp,?_⟩
    intro t ht
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ht) with eq|lt
    · subst t; simpa [e,show ¬m+1 ≤ m from by omega] using a
    · simp only [if_pos lt.le,if_pos (show t+1 ≤ m from lt)]
      exact p t lt

def chain (D : DB A) (n : ℕ) (f : ℕ → D.V) : DB A where
  V := Fin (n+1)
  root := 0
  edge _ _ _ := False
  stop _ := False
  aux i j := (i.val + 1 = j.val ∧ D.aux (f i.val) (f j.val)) ∨
    (j.val + 1 = i.val ∧ ¬ D.aux (f j.val) (f i.val))
  mark x := x.val = n

namespace chain
variable {f : ℕ → D.V} {i j : Fin (n+1)}

lemma next (h : i.val+1 = j.val) : Adj (chain D n f) i j := by
  by_cases e : D.aux (f i.val) (f j.val)
  · exact .inl (.inl ⟨h,e⟩)
  · exact .inr (.inr ⟨h,e⟩)

lemma criterion (h : (chain D n f).link i j) : (chain D n f).aux i j := by
  obtain ⟨l,e⟩ := h
  cases l with
  | some _ => exact False.elim e
  | none => exact e

lemma consecutive (h : (chain D n f).link i j) : i.val+1=j.val ∨ j.val+1=i.val :=
  (criterion h).imp And.left And.left

lemma reached (D : DB A) (n : ℕ) (f : ℕ → D.V) (k : ℕ) (le : k ≤ n) :
    Walk (chain D n f) k (⟨k,by omega⟩ : Fin (n+1)) := by
  induction k with
  | zero => exact .root
  | succ k ih => exact .step (ih (by omega)) (next rfl)

lemma hits (D : DB A) (n : ℕ) (f : ℕ → D.V) : Hit (chain D n f) :=
  ⟨n,_,reached D n f n le_rfl,rfl⟩

lemma depth {k : ℕ} {i : (chain D n f).V} (w : Walk (chain D n f) k i) : i.val ≤ k := by
  induction w with
  | root => exact le_rfl
  | @step u v k w a h =>
    have e : (u : Fin (n+1)).val + 1 = (v : Fin (n+1)).val ∨ v.val + 1 = u.val :=
      a.elim (fun g => consecutive ⟨none,g⟩) (fun g => Or.symm (consecutive ⟨none,g⟩))
    omega

lemma tree (D : DB A) (n : ℕ) (f : ℕ → D.V) (a : 0 < n) : Tree (chain D n f) where
  query := by
    refine ⟨inferInstanceAs (Finite (Fin (n+1))),.inr (.inr ?_)⟩
    let j : Fin (n+1) := ⟨1,by omega⟩
    exact ⟨j,(next (D:=D) (f:=f) (i:=(0 : Fin (n+1))) (j:=j) rfl).imp
      (fun e => ⟨none,e⟩) (fun e => ⟨none,e⟩)⟩
  simple := by
    intro x y l m h k
    cases l <;> cases m
    · rfl
    · exact False.elim k
    · exact False.elim h
    · exact False.elim h
  asymm := by
    intro x y h k
    rcases criterion h with ⟨e,p⟩|⟨e,p⟩ <;> rcases criterion k with ⟨a,b⟩|⟨a,b⟩
    · omega
    · exact b p
    · exact p b
    · omega
  depth := by
    refine ⟨fun i : Fin (n+1) => i.val,rfl,fun _ _ => consecutive,?_⟩
    intro y hy
    change y ≠ (0 : Fin (n+1)) at hy
    have pos : y.val ≠ 0 := fun eq => hy (Fin.ext eq)
    let z : Fin (n+1) := ⟨y.val-1,by omega⟩
    have e : z.val+1=y.val := by dsimp [z]; omega
    refine ⟨z,⟨(next (D:=D) (f:=f) e).imp (fun h => ⟨none,h⟩) (fun h => ⟨none,h⟩),e⟩,?_⟩
    rintro w ⟨_,ew⟩
    exact Fin.ext (Nat.succ.inj (ew.trans e.symm))

lemma map (r : f 0 = D.root) (m : D.mark (f n)) (a : ∀ t < n, Adj D (f t) (f (t+1))) :
    To (chain D n f) D := by
  refine ⟨fun x : Fin (n+1) => f x.val,r,?_,?_,?_,?_⟩
  · intro _ _ _ e; exact False.elim e
  · intro _ e; exact False.elim e
  · intro x y e
    rcases e with ⟨_,b⟩|⟨eq,b⟩
    · exact b
    have h := a y.val (by omega)
    rw [eq] at h
    exact h.resolve_left b
  · intro x h
    change x.val = n at h
    rw [h]; exact m

end chain

lemma stretch (h : Hit D) (no : ¬ D.mark D.root) :
    ∃ Q, Tree Q ∧ Hit Q ∧ To Q D ∧ ¬ To D Q := by
  obtain ⟨n,x,w,m⟩ := h
  obtain ⟨f,r,e,p⟩ := (w.extend (fun eq => no (eq ▸ m))).sequence
  refine ⟨chain D (n+2) f,chain.tree D _ _ (by omega),chain.hits _ _ _,
    chain.map r (e.symm ▸ m) p,?_⟩
  rintro ⟨g⟩
  have le := chain.depth (w.map g)
  have eq : (g.f x).val = n+2 := g.mark m
  omega

end Fixed

/- Tape -/




namespace Fixed
variable {A Q I : Type}

/- The two distinguished modes are indicated by ex; final q has final q = some r,
   with r = true for rejection. Only the current cell symbol is consulted. -/
structure Configuration (Q I A : Type) where
  state : Q
  head : I
  tape : I → A

structure Machine (Q I A : Type) where
  init : Configuration Q I A
  final : Q → Option Bool
  ex : Q → Bool
  start : ex init.state = false
  trans : Q → I → A → Bool → Q × I × A

abbrev Cell (Q I A : Type) := Q × I × A
abbrev Point (Q I A : Type) := Cell Q I A × Bool

def project (c : Configuration Q I A) (i : I) : Cell Q I A := (c.state,c.head,c.tape i)
def pack (c : Configuration Q I A) : I → Point Q I A := fun i => (project c i,false)

def Sync (x : I → Point Q I A) (c : Configuration Q I A) : Prop :=
  ∀ i, (x i).1 = project c i

namespace Machine
variable [DecidableEq I] (M : Machine Q I A)

def step (c : Configuration Q I A) (b : Bool) : Configuration Q I A :=
  let t := M.trans c.state c.head (c.tape c.head) b
  ⟨t.1,t.2.1,fun i => if i = c.head then t.2.2 else c.tape i⟩

inductive Rejects (M : Machine Q I A) : Configuration Q I A → Prop where
  | halt (c : Configuration Q I A) : M.final c.state = some true → Rejects M c
  | one (c : Configuration Q I A) (b : Bool) : M.final c.state = none → M.ex c.state = false →
      Rejects M (M.step c b) → Rejects M c
  | two (c : Configuration Q I A) : M.final c.state = none → M.ex c.state = true →
      Rejects M (M.step c false) → Rejects M (M.step c true) → Rejects M c

def update (i : I) (u : Cell Q I A) (a : A) (b : Bool) : Cell Q I A :=
  let t := M.trans u.1 u.2.1 a b
  (t.1,t.2.1,if i = u.2.1 then t.2.2 else u.2.2)

def localEdge (i : I) (x : Point Q I A) (l : Label A) (y : Point Q I A) : Prop :=
  M.final x.1.1 = none ∧ M.ex x.1.1 = l.ex ∧
    (i = x.1.2.1 → x.1.2.2 = l.read) ∧ y.1 = M.update i x.1 l.read l.dir

def localDB (i : I) : DB A where
  V := Point Q I A
  root := pack M.init i
  edge := M.localEdge i
  stop x := M.final x.1.1 = some true
  aux x y := x.2 = false ∧ y.2 = true
  mark x := x.2 = true

def cube : DB A where
  V := I → Point Q I A
  root := pack M.init
  edge x l y := ∀ i, M.localEdge i (x i) l (y i)
  stop x := ∀ i, M.final (x i).1.1 = some true
  aux x y := ∀ i, (x i).2 = false ∧ (y i).2 = true
  mark x := ∀ i, (x i).2 = true

def data : Sample A I := ⟨M.localDB,negative A⟩

lemma product (D : DB A) :
    (∀ i, To D (M.localDB i)) ↔ To D M.cube := by
  constructor
  · intro h
    let f (i : I) := Classical.choice (h i)
    exact ⟨fun x i => (f i).f x,funext (fun i => (f i).root),
      fun e i => (f i).edge e,fun e i => (f i).stop e,
      fun e i => (f i).aux e,fun e i => (f i).mark e⟩
  rintro ⟨f⟩ i
  exact ⟨fun x => f.f x i,congrFun f.root i,
    fun e => f.edge e i,fun e => f.stop e i,fun e => f.aux e i,fun e => f.mark e i⟩

lemma guard : Guard M.cube := by
  intro a b y e
  have z : M.ex M.init.state = true := (e M.init.head).2.1
  rw [M.start] at z
  contradiction

lemma unmarked : ¬ M.cube.mark M.cube.root := by
  intro h
  have z : false = true := h M.init.head
  contradiction

lemma step_edge (c : Configuration Q I A) (b u : Bool)
    (h : M.final c.state = none) (e : M.ex c.state = u) :
    M.cube.edge (pack c) ⟨u,c.tape c.head,b⟩ (pack (M.step c b)) := by
  intro i
  exact ⟨h,e,fun p => congrArg c.tape p,rfl⟩

lemma read_edge {x y : I → Point Q I A} {c : Configuration Q I A} {l : Label A}
    (h : Sync x c) (e : M.cube.edge x l y) :
    M.final c.state = none ∧ M.ex c.state = l.ex ∧ Sync y (M.step c l.dir) := by
  have a := e c.head
  unfold localEdge at a
  rw [h c.head] at a
  have read : c.tape c.head = l.read := a.2.2.1 rfl
  refine ⟨a.1,a.2.1,?_⟩
  intro i
  rw [(e i).2.2.2,h i,← read]
  rfl

lemma bad {c : Configuration Q I A} (h : M.Rejects c) : Bad M.cube (pack c) := by
  induction h with
  | halt c p => exact .halt (fun _ => p)
  | one c b p e _ ih => exact .one (M.step_edge c b false p e) ih
  | two c p e _ _ ih ik =>
    exact .two (M.step_edge c false true p e) (M.step_edge c true true p e) ih ik

lemma rejects {x : M.cube.V} (b : Bad M.cube x) :
    ∀ c, Sync x c → M.Rejects c := by
  induction b with
  | @halt x h =>
    intro c p
    have val : M.final (x c.head).1.1 = some true := h c.head
    rw [p c.head] at val
    exact .halt c val
  | @one x a d y e _ ih =>
    intro c p
    have h := M.read_edge p e
    exact .one c d h.1 h.2.1 (ih _ h.2.2)
  | @two x a s y z e f _ _ ih ik =>
    intro c p
    have h := M.read_edge p e
    have k := M.read_edge p f
    exact .two c h.1 h.2.1 (ih _ h.2.2) (ik _ k.2.2)

theorem encode : Bad M.cube M.cube.root ↔ M.Rejects M.init :=
  ⟨fun h => M.rejects h _ (fun _ => rfl), M.bad⟩

lemma size_pos [Fintype A] [Fintype I] [Fintype Q] (i : I) :
    Fintype.card (Point Q I A) =
    (Fintype.card Q * (Fintype.card I * Fintype.card A)) * 2 ∧
    (M.localDB i).V = Point Q I A := by
  exact ⟨by simp [Point,Cell],rfl⟩

lemma size_neg : (negative A).V = (Option Bool × Bool) ∧
    Fintype.card (Option Bool × Bool) = 6 := by
  exact ⟨rfl,by simp⟩

end Machine
end Fixed

/- Main -/




namespace Fixed
variable {A Q I : Type} {D H : DB A}

lemma Guard.pull (g : Guard H) (h : To D H) : Guard D := by
  obtain ⟨f⟩ := h
  intro a b y e
  have z := f.edge e
  rw [f.root] at z
  exact g _ _ _ z

lemma Bad.push (h : Bad D D.root) (f : To D H) : Bad H H.root := by
  obtain ⟨g⟩ := f
  have z := h.map g
  rw [g.root] at z
  exact z

namespace Machine
variable [DecidableEq I] (M : Machine Q I A)

lemma fits_iff (D : DB A) : Fits M.data D ↔ To D M.cube ∧ ¬ To D (negative A) :=
  and_congr (M.product D) Iff.rfl

theorem yes (r : M.Rejects M.init) :
    ∃ P, Tree P ∧ Fits M.data P ∧ ∀ D, Fits M.data D → To D P → To P D := by
  obtain ⟨p,h⟩ := Plan.cert (M.encode.mpr r)
  refine ⟨p.graph,p.tree,(M.fits_iff _).mpr ⟨Plan.represent h,p.graph_bad.blocks⟩,?_⟩
  intro D d f
  obtain ⟨a,b⟩ := (M.fits_iff _).mp d
  obtain ⟨g⟩ := f
  rcases (obstruction (M.guard.pull a)).mp b with bad|hit
  · exact Plan.reflect g bad
  · obtain ⟨n,y,_,m⟩ := hit
    exact False.elim (g.mark m)

theorem no (r : ¬ M.Rejects M.init) (D : DB A) (d : Fits M.data D) :
    ∃ Y, Tree Y ∧ Fits M.data Y ∧ To Y D ∧ ¬ To D Y := by
  obtain ⟨a,b⟩ := (M.fits_iff _).mp d
  have u : ¬ D.mark D.root := by
    obtain ⟨f⟩ := a
    intro e
    have z := f.mark e
    rw [f.root] at z
    exact M.unmarked z
  have hit := ((obstruction (M.guard.pull a)).mp b).resolve_left
    (fun h => r (M.encode.mp (Bad.push h a)))
  obtain ⟨y,t,e,f,k⟩ := stretch hit u
  exact ⟨y,t,(M.fits_iff _).mpr ⟨f.trans a,e.blocks⟩,f,k⟩

/- A sandwich principle: one incidence-tree witness works against all
   pointed structures, or each fit is defeated by an incidence tree. -/
theorem complete (C : DB A → Prop) (incl : ∀ D, Tree D → C D) :
    ExistsWeak M.data C ↔ M.Rejects M.init := by
  constructor
  · rintro ⟨P,_,fit,w⟩
    by_contra no
    obtain ⟨Y,t,e,f,k⟩ := M.no no P fit
    exact k (w Y (incl Y t) e f)
  · intro r
    obtain ⟨P,t,f,w⟩ := M.yes r
    exact ⟨P,incl P t,f,fun D _ d => w D d⟩

theorem arbitrary : ExistsWeak M.data Query ↔ M.Rejects M.init :=
  M.complete Query (fun _ t => t.query)

theorem restricted : ExistsWeak M.data Tree ↔ M.Rejects M.init :=
  M.complete Tree (fun _ t => t)

theorem promise : ∃ P, Tree P ∧ Fits M.data P ∧ P.V = Fin 2 := by
  let f : ℕ → M.cube.V := fun k i => (project M.init i, if k = 0 then false else true)
  have r : f 0 = M.cube.root := rfl
  have m : M.cube.mark (f 1) := fun _ => rfl
  have a : ∀ t < 1, Adj M.cube (f t) (f (t+1)) := by
    intro t ht
    have : t = 0 := by omega
    subst t
    exact .inl fun _ => ⟨rfl,rfl⟩
  exact ⟨chain M.cube 1 f,chain.tree _ _ _ (by decide),
    (M.fits_iff _).mpr ⟨chain.map r m a,(chain.hits _ _ _).blocks⟩,rfl⟩

end Machine
end Fixed

#print axioms Fixed.obstruction
#print axioms Fixed.Plan.tree
#print axioms Fixed.Plan.represent
#print axioms Fixed.Plan.reflect
#print axioms Fixed.stretch
#print axioms Fixed.Machine.product
#print axioms Fixed.Machine.encode
#print axioms Fixed.Machine.yes
#print axioms Fixed.Machine.no
#print axioms Fixed.Machine.complete
#print axioms Fixed.Machine.arbitrary
#print axioms Fixed.Machine.restricted
#print axioms Fixed.Machine.promise
#print axioms Fixed.Machine.size_pos
#print axioms Fixed.Machine.size_neg

