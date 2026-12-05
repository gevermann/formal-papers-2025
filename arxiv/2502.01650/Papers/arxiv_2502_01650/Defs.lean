module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Edward Tisdell, "Solving infinitary
   Rubik's cubes", arXiv:2502.01650, https://arxiv.org/abs/2502.01650v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Commute.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Papers.arxiv_2502_01650.Clusters

/-!
# Infinitary Rubik's Cubes: Configurations, Basic Twists, and Sequence Algebra

Colors, labellings, configurations, the solved configuration $f_{\mathrm{solved}}$, basic twists,
commutativity of parallel twists, and the monoid $\mathbf{m}_L$ of transfinite basic twist
sequences under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_01650.CubeColor`, `Papers.arxiv_2502_01650.faceColor`,
  `Papers.arxiv_2502_01650.Labelling`, `Papers.arxiv_2502_01650.Config`,
  `Papers.arxiv_2502_01650.fSolved`: six legal cube colors, arbitrary labellings (with `none`
  modelling $\varnothing$), color configurations, and $f_{\mathrm{solved}}$.
* `Papers.arxiv_2502_01650.TwistPower`, `Papers.arxiv_2502_01650.BasicTwist`: quarter-turns,
  half-turns, and reverse quarter-turns of a single layer or face, and commutativity of parallel
  twists.
* `Papers.arxiv_2502_01650.BasicSeq`, `Papers.arxiv_2502_01650.BasicSeq.concat`,
  `Papers.arxiv_2502_01650.BasicSeq.take`, `Papers.arxiv_2502_01650.BasicSeq.drop`,
  `Papers.arxiv_2502_01650.BasicSeq.ofList`: transfinite basic twist sequences $\mathbf{m}_L$,
  concatenation, prefix/suffix decomposition, monoid structure, and finite list embedding.

## Source correspondence

* `sec:definitions` (`arXiv:2502.01650v1`, Section 2, lines 107–148): parallel twists,
  configurations, $f_{\mathrm{solved}}$, basic twists, and transfinite sequence concatenation.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_01650

universe u v w

/-! ### 1. Colors, Labellings, Configurations, and the Solved Configuration -/

/-- The six legal sticker colors (`red`, `white`, `green`, `orange`, `yellow`, `blue`); the seventh
gamut value $\varnothing$ ("not a color") is represented by `none : Option CubeColor`. -/
inductive CubeColor : Type
  | red | white | green | orange | yellow | blue
  deriving DecidableEq, Repr

/-- Finite enumeration of the six legal `CubeColor` values. -/
instance CubeColor.instFintype : Fintype CubeColor where
  elems := {.red, .white, .green, .orange, .yellow, .blue}
  complete c := by cases c <;> simp

@[simp] theorem CubeColor.card : Fintype.card CubeColor = 6 := by decide

/-- Color assigned to each face in the solved configuration $f_{\mathrm{solved}}$:
Right $\mapsto$ red, Up $\mapsto$ blue, Front $\mapsto$ white, Left $\mapsto$ orange,
Down $\mapsto$ green, Back $\mapsto$ yellow. -/
@[expose] def faceColor (f : Face) : CubeColor :=
  match f.axis, f.sign with
  | .x, .pos => .red
  | .y, .pos => .blue
  | .z, .pos => .white
  | .x, .neg => .orange
  | .y, .neg => .green
  | .z, .neg => .yellow

@[simp] theorem faceColor_right : faceColor Face.right = .red := by rfl
@[simp] theorem faceColor_up : faceColor Face.up = .blue := by rfl
@[simp] theorem faceColor_front : faceColor Face.front = .white := by rfl
@[simp] theorem faceColor_left : faceColor Face.left = .orange := by rfl
@[simp] theorem faceColor_down : faceColor Face.down = .green := by rfl
@[simp] theorem faceColor_back : faceColor Face.back = .yellow := by rfl

/-- Inverse of `faceColor`, mapping each `CubeColor` to its unique solved `Face`. -/
@[expose] def colorFace : CubeColor → Face
  | .red => Face.right
  | .blue => Face.up
  | .white => Face.front
  | .orange => Face.left
  | .green => Face.down
  | .yellow => Face.back

/-- Bijection between the six cube faces and the six legal cube colors. -/
def faceColorEquiv : Face ≃ CubeColor where
  toFun := faceColor
  invFun := colorFace
  left_inv f := by rcases f with ⟨ax, s⟩; cases ax <;> cases s <;> rfl
  right_inv c := by cases c <;> rfl

@[simp] theorem faceColorEquiv_apply (f : Face) : faceColorEquiv f = faceColor f := by rfl
@[simp] theorem faceColorEquiv_symm_apply (c : CubeColor) :
    faceColorEquiv.symm c = colorFace c := by rfl

theorem faceColor_bijective : Function.Bijective faceColor := faceColorEquiv.bijective
theorem faceColor_injective : Function.Injective faceColor := faceColorEquiv.injective

@[simp] theorem faceColor_inj {f₁ f₂ : Face} : faceColor f₁ = faceColor f₂ ↔ f₁ = f₂ :=
  faceColor_injective.eq_iff

/-- An $X$-valued labelling $f : \mathcal{Q} \to X \cup \{\varnothing\}$ of the cube cells, with
`none` representing the colorless value $\varnothing$. -/
abbrev Labelling (p : Parity) (k : CubeKind) (L : Type u) (X : Type v) : Type (max u v) :=
  Cell p k L → Option X

/-- A configuration $f : \mathcal{Q} \to \Gamma$ of the cube, i.e., a `CubeColor`-valued labelling
taking values in `Option CubeColor`. -/
abbrev Config (p : Parity) (k : CubeKind) (L : Type u) : Type u :=
  Labelling p k L CubeColor

/-- A labelling (or configuration) is *legal* if no cell takes the value $\varnothing$ (`none`). -/
def Labelling.IsLegal {p : Parity} {k : CubeKind} {L : Type u} {X : Type v}
    (f : Labelling p k L X) : Prop :=
  ∀ c : Cell p k L, f c ≠ none

theorem Labelling.isLegal_def {p : Parity} {k : CubeKind} {L : Type u} {X : Type v}
    (f : Labelling p k L X) : f.IsLegal ↔ ∀ c, f c ≠ none := by rfl

/-- Pushforward $g \circ f$ of a labelling $f : \mathcal{Q} \to X \cup \{\varnothing\}$ along
$g : X \to Y$ (preserving $\varnothing$). -/
def Labelling.map {p : Parity} {k : CubeKind} {L : Type u} {X : Type v} {Y : Type w}
    (g : X → Y) (f : Labelling p k L X) : Labelling p k L Y :=
  fun c => Option.map g (f c)

theorem Labelling.map_def {p : Parity} {k : CubeKind} {L : Type u} {X : Type v} {Y : Type w}
    (g : X → Y) (f : Labelling p k L X) :
    Labelling.map g f = fun c => Option.map g (f c) := by rfl

@[simp] theorem Labelling.map_apply {p : Parity} {k : CubeKind} {L : Type u}
    {X : Type v} {Y : Type w} (g : X → Y) (f : Labelling p k L X) (c : Cell p k L) :
    Labelling.map g f c = Option.map g (f c) := by rfl

@[simp] theorem Labelling.isLegal_map_iff {p : Parity} {k : CubeKind} {L : Type u}
    {X : Type v} {Y : Type w} (g : X → Y) (f : Labelling p k L X) :
    (Labelling.map g f).IsLegal ↔ f.IsLegal := by
  simp [Labelling.isLegal_def]

/-- Canonical identity labelling $\mathrm{id}_{\mathcal{Q}} : c \mapsto \mathrm{some}\;c$. -/
def idLabelling {p : Parity} {k : CubeKind} {L : Type u} : Labelling p k L (Cell p k L) :=
  fun c => some c

theorem idLabelling_def {p : Parity} {k : CubeKind} {L : Type u} :
    (idLabelling : Labelling p k L (Cell p k L)) = fun c => some c := by rfl

@[simp] theorem idLabelling_apply {p : Parity} {k : CubeKind} {L : Type u} (c : Cell p k L) :
    idLabelling c = some c := by rfl

@[simp] theorem isLegal_idLabelling {p : Parity} {k : CubeKind} {L : Type u} :
    (idLabelling : Labelling p k L (Cell p k L)).IsLegal :=
  fun _ => Option.some_ne_none _

/-- Distinguished solved configuration $f_{\mathrm{solved}}$ assigning to each cell the unique
color of its face. -/
def fSolved {p : Parity} {k : CubeKind} {L : Type u} : Config p k L :=
  fun c => some (faceColor c.face)

theorem fSolved_def {p : Parity} {k : CubeKind} {L : Type u} :
    (fSolved : Config p k L) = fun c => some (faceColor c.face) := by rfl

@[simp] theorem fSolved_apply {p : Parity} {k : CubeKind} {L : Type u} (c : Cell p k L) :
    fSolved c = some (faceColor c.face) := by rfl

@[simp] theorem isLegal_fSolved {p : Parity} {k : CubeKind} {L : Type u} :
    (fSolved : Config p k L).IsLegal :=
  fun _ => Option.some_ne_none _

/-- Left action $(\sigma f)(c) = f(\sigma^{-1} c)$ of a cell permutation $\sigma$ on a labelling. -/
def permAct {p : Parity} {k : CubeKind} {L : Type u} {X : Type v}
    (σ : Equiv.Perm (Cell p k L)) (f : Labelling p k L X) : Labelling p k L X :=
  fun c => f (σ⁻¹ c)

theorem permAct_def {p : Parity} {k : CubeKind} {L : Type u} {X : Type v}
    (σ : Equiv.Perm (Cell p k L)) (f : Labelling p k L X) :
    permAct σ f = fun c => f (σ⁻¹ c) := by rfl

@[simp] theorem permAct_apply {p : Parity} {k : CubeKind} {L : Type u} {X : Type v}
    (σ : Equiv.Perm (Cell p k L)) (f : Labelling p k L X) (c : Cell p k L) :
    permAct σ f c = f (σ⁻¹ c) := by rfl

@[simp] theorem permAct_one {p : Parity} {k : CubeKind} {L : Type u} {X : Type v}
    (f : Labelling p k L X) : permAct 1 f = f := by rfl

@[simp] theorem permAct_mul {p : Parity} {k : CubeKind} {L : Type u} {X : Type v}
    (τ σ : Equiv.Perm (Cell p k L)) (f : Labelling p k L X) :
    permAct (τ * σ) f = permAct τ (permAct σ f) := by
  ext c; simp [mul_inv_rev]

@[simp] theorem isLegal_permAct_iff {p : Parity} {k : CubeKind} {L : Type u} {X : Type v}
    (σ : Equiv.Perm (Cell p k L)) (f : Labelling p k L X) :
    (permAct σ f).IsLegal ↔ f.IsLegal :=
  ⟨fun h c => by simpa using h (σ c), fun h c => h (σ⁻¹ c)⟩

@[simp] theorem map_permAct {p : Parity} {k : CubeKind} {L : Type u} {X : Type v} {Y : Type w}
    (g : X → Y) (σ : Equiv.Perm (Cell p k L)) (f : Labelling p k L X) :
    Labelling.map g (permAct σ f) = permAct σ (Labelling.map g f) := by
  ext c; simp

/-! ### 2. Basic Twists and Parallel Commutativity -/

/-- Parallel quarter-turn twists (sharing the same rotation axis `i`) commute. -/
theorem quarterTurn_comm_of_axis_eq {p : Parity} {k : CubeKind} {L : Type u}
    (i : Axis) (α β : ExtCoord p L) :
    Commute (quarterTurn (p := p) (k := k) (L := L) i α) (quarterTurn i β) := by
  by_cases hαβ : α = β
  · subst hαβ; exact Commute.refl _
  · ext c : 1
    simp only [Equiv.Perm.mul_apply]
    by_cases hα : c.coord i = α
    · have hβ : c.coord i ≠ β := hα ▸ hαβ
      have hβ' : (quarterTurn i α c).coord i ≠ β := by rw [quarterTurn_coord_self]; exact hβ
      rw [quarterTurn_apply_of_ne i β hβ, quarterTurn_apply_of_ne i β hβ']
    · by_cases hβ : c.coord i = β
      · have hα' : (quarterTurn i β c).coord i ≠ α := by rw [quarterTurn_coord_self]; exact hα
        rw [quarterTurn_apply_of_ne i α hα, quarterTurn_apply_of_ne i α hα']
      · rw [quarterTurn_apply_of_ne i α hα, quarterTurn_apply_of_ne i β hβ,
          quarterTurn_apply_of_ne i α hα]

/-- Non-trivial power $m \in \{1, 2, 3\}$ of a single-slice twist: quarter-turn (`one`), half-turn
(`two`), or reverse quarter-turn (`three`). -/
inductive TwistPower : Type
  | one | two | three
  deriving DecidableEq, Repr

/-- Finite enumeration of `TwistPower`. -/
instance TwistPower.instFintype : Fintype TwistPower where
  elems := {.one, .two, .three}
  complete m := by cases m <;> simp

namespace TwistPower

@[simp] theorem card : Fintype.card TwistPower = 3 := by decide

/-- Exponent in `{1, 2, 3}` corresponding to a `TwistPower`. -/
@[expose] def toNat : TwistPower → ℕ
  | .one => 1 | .two => 2 | .three => 3

@[simp] theorem toNat_one : TwistPower.one.toNat = 1 := by rfl
@[simp] theorem toNat_two : TwistPower.two.toNat = 2 := by rfl
@[simp] theorem toNat_three : TwistPower.three.toNat = 3 := by rfl

/-- Inverse `TwistPower` modulo 4 (`1 ↔ 3`, `2 ↔ 2`). -/
@[expose] def inv : TwistPower → TwistPower
  | .one => .three | .two => .two | .three => .one

@[simp] theorem inv_one : TwistPower.one.inv = .three := by rfl
@[simp] theorem inv_two : TwistPower.two.inv = .two := by rfl
@[simp] theorem inv_three : TwistPower.three.inv = .one := by rfl
@[simp] theorem inv_inv (m : TwistPower) : m.inv.inv = m := by cases m <;> rfl

end TwistPower

/-- A *basic twist* $T_{i,\alpha}^m$ ($m \in \{1, 2, 3\}$) of a single plane $i = \alpha$ (either an
internal slice or an extreme face $\alpha = \pm\infty$). -/
@[ext]
structure BasicTwist (p : Parity) (k : CubeKind) (L : Type u) : Type u where
  /-- Rotation axis $i \in \{x, y, z\}$. -/
  axis : Axis
  /-- Coordinate plane $\alpha \in \bar{L}^\dagger$ rotated by the twist. -/
  slice : ExtCoord p L
  /-- Non-trivial quarter-turn exponent $m \in \{1, 2, 3\}$. -/
  power : TwistPower
  deriving DecidableEq

namespace BasicTwist

/-- Underlying cell permutation of a basic twist $T_{i,\alpha}^m$. -/
noncomputable def toPerm {p : Parity} {k : CubeKind} {L : Type u}
    (t : BasicTwist p k L) : Equiv.Perm (Cell p k L) :=
  (quarterTurn t.axis t.slice) ^ t.power.toNat

theorem toPerm_def {p : Parity} {k : CubeKind} {L : Type u} (t : BasicTwist p k L) :
    t.toPerm = (quarterTurn t.axis t.slice) ^ t.power.toNat := by rfl

/-- Inverse basic twist $T_{i,\alpha}^{4-m}$. -/
def inv {p : Parity} {k : CubeKind} {L : Type u} (t : BasicTwist p k L) : BasicTwist p k L :=
  ⟨t.axis, t.slice, t.power.inv⟩

theorem inv_def {p : Parity} {k : CubeKind} {L : Type u} (t : BasicTwist p k L) :
    t.inv = ⟨t.axis, t.slice, t.power.inv⟩ := by rfl

@[simp] theorem inv_axis {p : Parity} {k : CubeKind} {L : Type u} (t : BasicTwist p k L) :
    t.inv.axis = t.axis := by rfl
@[simp] theorem inv_slice {p : Parity} {k : CubeKind} {L : Type u} (t : BasicTwist p k L) :
    t.inv.slice = t.slice := by rfl
@[simp] theorem inv_power {p : Parity} {k : CubeKind} {L : Type u} (t : BasicTwist p k L) :
    t.inv.power = t.power.inv := by rfl
@[simp] theorem inv_inv {p : Parity} {k : CubeKind} {L : Type u} (t : BasicTwist p k L) :
    t.inv.inv = t := by cases t with | mk ax sl pw => simp [inv]

@[simp] theorem toPerm_inv {p : Parity} {k : CubeKind} {L : Type u} (t : BasicTwist p k L) :
    t.inv.toPerm = t.toPerm⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, toPerm, toPerm, inv, ← pow_add]
  have h4 : t.power.inv.toNat + t.power.toNat = 4 := by cases t.power <;> rfl
  rw [h4, quarterTurn_pow_four]

theorem toPerm_apply_of_ne {p : Parity} {k : CubeKind} {L : Type u}
    (t : BasicTwist p k L) {c : Cell p k L} (h : c.coord t.axis ≠ t.slice) :
    t.toPerm c = c :=
  quarterTurn_pow_of_ne t.axis t.slice t.power.toNat h

theorem toPerm_apply_of_eq {p : Parity} {k : CubeKind} {L : Type u}
    (t : BasicTwist p k L) {c : Cell p k L} (h : c.coord t.axis = t.slice) :
    t.toPerm c = ((rotCell t.axis) ^ t.power.toNat) c :=
  quarterTurn_pow_of_eq t.axis t.slice t.power.toNat h

@[simp] theorem toPerm_coord_axis {p : Parity} {k : CubeKind} {L : Type u}
    (t : BasicTwist p k L) (c : Cell p k L) :
    (t.toPerm c).coord t.axis = c.coord t.axis := by
  by_cases h : c.coord t.axis = t.slice
  · rw [toPerm_apply_of_eq t h]
    cases t.power <;> simp [TwistPower.toNat, pow_succ, Equiv.Perm.mul_apply]
  · rw [toPerm_apply_of_ne t h]

@[simp] theorem toPerm_mem_clusterSet {p : Parity} {k : CubeKind} {L : Type u}
    (t : BasicTwist p k L) (c : Cell p k L) :
    t.toPerm c ∈ clusterSet c := by
  rw [← clusterSet_eq_iff, toPerm]
  cases t.power <;>
    simp [TwistPower.toNat, pow_succ, Equiv.Perm.mul_apply, clusterSet_quarterTurn]

@[simp] theorem clusterSet_toPerm {p : Parity} {k : CubeKind} {L : Type u}
    (t : BasicTwist p k L) (c : Cell p k L) :
    clusterSet (t.toPerm c) = clusterSet c :=
  clusterSet_eq_iff.mpr (t.toPerm_mem_clusterSet c)

@[simp] theorem image_toPerm_clusterSet {p : Parity} {k : CubeKind} {L : Type u}
    (t : BasicTwist p k L) (c : Cell p k L) :
    t.toPerm '' clusterSet c = clusterSet c := by
  ext d; constructor
  · rintro ⟨e, he, rfl⟩
    rw [← clusterSet_eq_iff.mpr he]
    exact t.toPerm_mem_clusterSet e
  · intro hd
    refine ⟨t.toPerm⁻¹ d, ?_, t.toPerm.apply_symm_apply d⟩
    rw [← toPerm_inv, ← clusterSet_eq_iff.mpr hd]
    exact t.inv.toPerm_mem_clusterSet d

/-- Two basic twists are *parallel* if they have the same rotation axis. -/
def IsParallel {p : Parity} {k : CubeKind} {L : Type u} (t₁ t₂ : BasicTwist p k L) : Prop :=
  t₁.axis = t₂.axis

theorem isParallel_def {p : Parity} {k : CubeKind} {L : Type u}
    (t₁ t₂ : BasicTwist p k L) : t₁.IsParallel t₂ ↔ t₁.axis = t₂.axis := by rfl

theorem commute_toPerm_of_isParallel {p : Parity} {k : CubeKind} {L : Type u}
    {t₁ t₂ : BasicTwist p k L} (h : t₁.IsParallel t₂) :
    Commute t₁.toPerm t₂.toPerm := by
  rw [toPerm, toPerm, h]
  exact (quarterTurn_comm_of_axis_eq t₂.axis t₁.slice t₂.slice).pow_pow _ _

end BasicTwist

/-! ### 3. Transfinite Basic Sequences $\mathbf{m}_L$, Ordinal Traces, and Actions -/

private theorem ord_add_lt_add_left (a b c : Ordinal.{u}) :
    a + b < a + c ↔ b < c :=
  (Ordinal.isNormal_add_right a).strictMono.lt_iff_lt

private theorem ord_add_le_add_left (a b c : Ordinal.{u}) :
    a + b ≤ a + c ↔ b ≤ c :=
  (Ordinal.isNormal_add_right a).strictMono.le_iff_le

private theorem ord_lt_add_one (a : Ordinal.{u}) : a < a + 1 := by
  have h := (ord_add_lt_add_left a 0 1).mpr zero_lt_one
  rwa [add_zero] at h

private theorem ord_lt_of_add_one_le {a b : Ordinal.{u}} (h : a + 1 ≤ b) : a < b :=
  (ord_lt_add_one a).trans_le h

/-- A transfinite *basic sequence* $\langle \sigma_\eta : \eta < \theta \rangle \in \mathbf{m}_L$ of
ordinal length `len` with moves in `BasicTwist p k L`. -/
structure BasicSeq (p : Parity) (k : CubeKind) (L : Type u) : Type (u + 1) where
  /-- Ordinal length $\theta$ of the move sequence. -/
  len : Ordinal.{u}
  /-- Basic twist applied at each stage $\eta < \theta$. -/
  moves : Set.Iio len → BasicTwist p k L

namespace BasicSeq

/-- Extensionality for `BasicSeq`: two sequences are equal iff their lengths match and their moves
agree at every stage below `len`. -/
theorem ext_iff {p : Parity} {k : CubeKind} {L : Type u} (s₁ s₂ : BasicSeq p k L) :
    s₁ = s₂ ↔ ∃ h : s₁.len = s₂.len,
      ∀ η (hη : η < s₁.len), s₁.moves ⟨η, hη⟩ = s₂.moves ⟨η, h ▸ hη⟩ := by
  constructor
  · rintro rfl; exact ⟨rfl, fun _ _ => rfl⟩
  · rcases s₁ with ⟨l₁, m₁⟩; rcases s₂ with ⟨l₂, m₂⟩
    rintro ⟨h, hm⟩
    dsimp only at h hm
    subst h
    congr; funext ⟨η, hη⟩; exact hm η hη

/-- Empty basic sequence $\varepsilon$ of ordinal length `0`. -/
@[expose] def empty {p : Parity} {k : CubeKind} {L : Type u} : BasicSeq p k L where
  len := 0
  moves := fun ⟨η, h⟩ => (not_lt_of_ge zero_le (show η < 0 from h)).elim

@[simp] theorem empty_len {p : Parity} {k : CubeKind} {L : Type u} :
    (empty : BasicSeq p k L).len = 0 := by rfl

/-- Single-move basic sequence $\langle t \rangle$ of ordinal length `1`. -/
@[expose] def singleton {p : Parity} {k : CubeKind} {L : Type u}
    (t : BasicTwist p k L) : BasicSeq p k L where
  len := 1
  moves := fun _ => t

@[simp] theorem singleton_len {p : Parity} {k : CubeKind} {L : Type u} (t : BasicTwist p k L) :
    (singleton t).len = 1 := by rfl
@[simp] theorem singleton_moves {p : Parity} {k : CubeKind} {L : Type u} (t : BasicTwist p k L)
    (i : Set.Iio (singleton t).len) : (singleton t).moves i = t := by rfl

/-- Left-to-right concatenation $s {}^\frown t$ of transfinite basic sequences ($s$ followed by
$t$), of ordinal length `s.len + t.len`. -/
@[expose] noncomputable def concat {p : Parity} {k : CubeKind} {L : Type u}
    (s t : BasicSeq p k L) : BasicSeq p k L where
  len := s.len + t.len
  moves := fun ⟨η, hη⟩ => by
    classical
    exact if h : η < s.len then s.moves ⟨η, h⟩
      else t.moves ⟨η - s.len, (Ordinal.sub_lt_of_le (not_lt.mp h)).mpr hη⟩

@[simp] theorem concat_len {p : Parity} {k : CubeKind} {L : Type u} (s t : BasicSeq p k L) :
    (s.concat t).len = s.len + t.len := by rfl

@[simp] theorem concat_moves_left {p : Parity} {k : CubeKind} {L : Type u}
    (s t : BasicSeq p k L) {η : Ordinal.{u}} (hη : η < s.len) :
    (s.concat t).moves ⟨η, hη.trans_le le_self_add⟩ = s.moves ⟨η, hη⟩ := by
  classical
  change (if h : η < s.len then s.moves ⟨η, h⟩ else _) = s.moves ⟨η, hη⟩
  split_ifs
  rfl

@[simp] theorem concat_moves_right {p : Parity} {k : CubeKind} {L : Type u}
    (s t : BasicSeq p k L) {ξ : Ordinal.{u}} (hξ : ξ < t.len) :
    (s.concat t).moves
      ⟨s.len + ξ, (Ordinal.isNormal_add_right s.len).strictMono.lt_iff_lt.mpr hξ⟩ =
      t.moves ⟨ξ, hξ⟩ := by
  classical
  have hnot : ¬ (s.len + ξ < s.len) := not_lt.mpr le_self_add
  change (if h : s.len + ξ < s.len then s.moves ⟨s.len + ξ, h⟩ else _) = t.moves ⟨ξ, hξ⟩
  split_ifs
  congr 1; exact Subtype.ext (Ordinal.add_sub_cancel s.len ξ)

@[simp] theorem empty_concat {p : Parity} {k : CubeKind} {L : Type u} (s : BasicSeq p k L) :
    empty.concat s = s := by
  rw [ext_iff]
  refine ⟨zero_add s.len, fun η hη => ?_⟩
  have hnot : ¬ (η < 0) := not_lt_of_ge zero_le
  classical
  change (if h : η < 0 then empty.moves ⟨η, h⟩ else _) = _
  split_ifs
  congr 1; exact Subtype.ext (Ordinal.sub_zero η)

@[simp] theorem concat_empty {p : Parity} {k : CubeKind} {L : Type u} (s : BasicSeq p k L) :
    s.concat empty = s := by
  rw [ext_iff]
  refine ⟨add_zero s.len, fun η hη => ?_⟩
  have hlt : η < s.len := by simpa using hη
  simpa using concat_moves_left s empty hlt

theorem concat_assoc {p : Parity} {k : CubeKind} {L : Type u} (r s t : BasicSeq p k L) :
    (r.concat s).concat t = r.concat (s.concat t) := by
  rw [ext_iff]
  refine ⟨add_assoc r.len s.len t.len, fun η hη => ?_⟩
  by_cases hr : η < r.len
  · have hrs : η < r.len + s.len := hr.trans_le le_self_add
    rw [concat_moves_left (r.concat s) t hrs, concat_moves_left r s hr]
    symm
    simpa using concat_moves_left r (s.concat t) hr
  · have hr_le : r.len ≤ η := not_lt.mp hr
    obtain ⟨ξ, rfl⟩ : ∃ ξ, η = r.len + ξ :=
      ⟨η - r.len, (Ordinal.add_sub_cancel_of_le hr_le).symm⟩
    have hξ_st : ξ < s.len + t.len :=
      (ord_add_lt_add_left r.len ξ (s.len + t.len)).mp (by simpa [add_assoc] using hη)
    by_cases hs : ξ < s.len
    · have hrs : r.len + ξ < (r.concat s).len := (ord_add_lt_add_left r.len ξ s.len).mpr hs
      rw [concat_moves_left (r.concat s) t hrs, concat_moves_right r s hs]
      symm
      simpa [concat_moves_left s t hs] using concat_moves_right r (s.concat t) hξ_st
    · have hs_le : s.len ≤ ξ := not_lt.mp hs
      obtain ⟨ζ, rfl⟩ : ∃ ζ, ξ = s.len + ζ :=
        ⟨ξ - s.len, (Ordinal.add_sub_cancel_of_le hs_le).symm⟩
      have hζ : ζ < t.len := (ord_add_lt_add_left s.len ζ t.len).mp hξ_st
      have h1 := concat_moves_right (r.concat s) t hζ
      have h2 := concat_moves_right r (s.concat t) hξ_st
      rw [concat_moves_right s t hζ] at h2
      convert h1.trans h2.symm using 2
      exact Subtype.ext (add_assoc r.len s.len ζ).symm

/-- Prefix $\langle \sigma_\eta : \eta < \theta \rangle$ of `s` at $\theta \le s.\mathrm{len}$. -/
@[expose] def take {p : Parity} {k : CubeKind} {L : Type u} (s : BasicSeq p k L)
    (θ : Ordinal.{u}) (hθ : θ ≤ s.len) : BasicSeq p k L where
  len := θ
  moves := fun ⟨η, hη⟩ => s.moves ⟨η, hη.trans_le hθ⟩

@[simp] theorem take_len {p : Parity} {k : CubeKind} {L : Type u} (s : BasicSeq p k L)
    (θ : Ordinal.{u}) (hθ : θ ≤ s.len) : (s.take θ hθ).len = θ := by rfl

@[simp] theorem take_moves {p : Parity} {k : CubeKind} {L : Type u} (s : BasicSeq p k L)
    (θ : Ordinal.{u}) (hθ : θ ≤ s.len) (i : Set.Iio θ) :
    (s.take θ hθ).moves i = s.moves ⟨i.1, i.2.trans_le hθ⟩ := by rfl

/-- Suffix $\langle \sigma_{\theta + \xi} : \xi < s.\mathrm{len} - \theta \rangle$ of `s` starting
at $\theta \le s.\mathrm{len}$. -/
@[expose] noncomputable def drop {p : Parity} {k : CubeKind} {L : Type u} (s : BasicSeq p k L)
    (θ : Ordinal.{u}) (hθ : θ ≤ s.len) : BasicSeq p k L where
  len := s.len - θ
  moves := fun ⟨ξ, hξ⟩ => s.moves ⟨θ + ξ, by
    have hlt := (ord_add_lt_add_left θ ξ (s.len - θ)).mpr hξ
    rwa [Ordinal.add_sub_cancel_of_le hθ] at hlt⟩

@[simp] theorem drop_len {p : Parity} {k : CubeKind} {L : Type u} (s : BasicSeq p k L)
    (θ : Ordinal.{u}) (hθ : θ ≤ s.len) : (s.drop θ hθ).len = s.len - θ := by rfl

@[simp] theorem take_concat_drop {p : Parity} {k : CubeKind} {L : Type u} (s : BasicSeq p k L)
    (θ : Ordinal.{u}) (hθ : θ ≤ s.len) :
    (s.take θ hθ).concat (s.drop θ hθ) = s := by
  rw [ext_iff]
  refine ⟨Ordinal.add_sub_cancel_of_le hθ, fun η hη => ?_⟩
  by_cases hlt : η < θ
  · have hc := concat_moves_left (s.take θ hθ) (s.drop θ hθ) hlt
    exact hc.trans (take_moves s θ hθ ⟨η, hlt⟩)
  · have hle : θ ≤ η := not_lt.mp hlt
    have hsub : η - θ < s.len - θ := (Ordinal.sub_lt_of_le hle).mpr
      (by simpa [Ordinal.add_sub_cancel_of_le hθ] using hη)
    have hcr := concat_moves_right (s.take θ hθ) (s.drop θ hθ) hsub
    have hcr' : ((s.take θ hθ).concat (s.drop θ hθ)).moves
        ⟨θ + (η - θ), (Ordinal.isNormal_add_right θ).strictMono.lt_iff_lt.mpr hsub⟩ =
        s.moves ⟨θ + (η - θ), _⟩ := hcr
    convert hcr' using 2
    · exact Subtype.ext (Ordinal.add_sub_cancel_of_le hle).symm
    · exact Subtype.ext (Ordinal.add_sub_cancel_of_le hle).symm

/-- Monoid structure on $\mathbf{m}_L$ (`BasicSeq p k L`) under composition $\vec{\tau} \cdot
\vec{\sigma} = \vec{\sigma} {}^\frown \vec{\tau}$ ($\vec{\sigma}$ followed by $\vec{\tau}$),
matching $[\vec{\tau}][\vec{\sigma}] = [\vec{\tau}\vec{\sigma}]$ in the source paper. -/
noncomputable instance instMonoid {p : Parity} {k : CubeKind} {L : Type u} :
    Monoid (BasicSeq p k L) where
  one := empty
  mul τ σ := σ.concat τ
  one_mul s := concat_empty s
  mul_one s := empty_concat s
  mul_assoc a b c := (concat_assoc c b a).symm

theorem one_def {p : Parity} {k : CubeKind} {L : Type u} :
    (1 : BasicSeq p k L) = empty := by rfl

theorem mul_def {p : Parity} {k : CubeKind} {L : Type u} (τ σ : BasicSeq p k L) :
    τ * σ = σ.concat τ := by rfl

@[simp] theorem one_len {p : Parity} {k : CubeKind} {L : Type u} :
    (1 : BasicSeq p k L).len = 0 := by rfl

@[simp] theorem mul_len {p : Parity} {k : CubeKind} {L : Type u} (τ σ : BasicSeq p k L) :
    (τ * σ).len = σ.len + τ.len := by rfl

@[simp] theorem pow_len {p : Parity} {k : CubeKind} {L : Type u} (s : BasicSeq p k L) (n : ℕ) :
    (s ^ n).len = s.len * (n : Ordinal.{u}) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_len, ih, Nat.cast_add, Nat.cast_one, mul_add, mul_one]

/-- Finite basic sequence obtained by reading a list of basic twists left-to-right. -/
noncomputable def ofList {p : Parity} {k : CubeKind} {L : Type u} :
    List (BasicTwist p k L) → BasicSeq p k L
  | [] => empty
  | t :: ts => (singleton t).concat (ofList ts)

@[simp] theorem ofList_nil {p : Parity} {k : CubeKind} {L : Type u} :
    (ofList [] : BasicSeq p k L) = empty := by rfl

@[simp] theorem ofList_cons {p : Parity} {k : CubeKind} {L : Type u}
    (t : BasicTwist p k L) (ts : List (BasicTwist p k L)) :
    ofList (t :: ts) = (singleton t).concat (ofList ts) := by rfl

@[simp] theorem ofList_append {p : Parity} {k : CubeKind} {L : Type u}
    (l₁ l₂ : List (BasicTwist p k L)) :
    ofList (l₁ ++ l₂) = (ofList l₁).concat (ofList l₂) := by
  induction l₁ with
  | nil => simp
  | cons t ts ih => simp [ih, concat_assoc]

@[simp] theorem ofList_len {p : Parity} {k : CubeKind} {L : Type u}
    (l : List (BasicTwist p k L)) :
    (ofList l).len = (l.length : Ordinal.{u}) := by
  induction l with
  | nil => simp
  | cons t ts ih =>
    rw [ofList_cons, concat_len, singleton_len, ih, List.length_cons]
    have h1 : (1 : Ordinal.{u}) + (ts.length : Ordinal.{u}) =
        ((1 + ts.length : ℕ) : Ordinal.{u}) := by norm_cast
    rw [h1, Nat.add_comm 1 ts.length]

end BasicSeq

end Papers.arxiv_2502_01650
