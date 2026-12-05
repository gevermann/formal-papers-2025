module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. W. Burby, D. A. Kaltsas, P. J. Morrison,
   E. Tassi, G. N. Throumoulopoulos, "Hamiltonian formulation of the quasineutral Vlasov-Poisson
   system", arXiv:2506.21415 (v2), https://arxiv.org/abs/2506.21415. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21415.VlasovPoisson

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Semidirect-Product Lie Algebra $\mathfrak{s} = \mathfrak{h} \ltimes \mathfrak{g}$

This module formalizes the semidirect-product Lie algebra construction in Section II
(`manuscript.tex:185-201`) of `arXiv:2506.21415v2`, under standard Lean axioms:

1. **Fluid Lie algebra $\mathfrak{h}$ and embedding into $\mathfrak{g}$**: the carrier
   `FluidAlg`, smoothness predicate `IsSmoothFluid`, Lie bracket `fluidLieBracket`, injective
   subalgebra embedding `fluidEmbed` ($\psi(\bm{q}) + \bm{v} \cdot \bm{u}(\bm{q})$),
   intertwining with `singleParticleBracket`, skew-symmetry, and `fluidLieBracket_jacobi`.
2. **Lie derivation action and semidirect product $\mathfrak{s} = \mathfrak{h} \ltimes
   \mathfrak{g}$**: the action `fluidAction` of $\mathfrak{h}$ on $\mathfrak{g}$ by Lie
   derivations, regularity predicates `IsRegularAmbient` (on `AmbientTriple`) and
   `IsRegularCovec` (on `SemidirectAlg`), the semidirect-product Lie bracket
   `semidirectLieBracket`, skew-symmetry, and `semidirectLieBracket_jacobi`.

## Main declarations

* `Papers.«arxiv-2506.21415».FluidAlg`, `Papers.«arxiv-2506.21415».SemidirectAlg`,
  `Papers.«arxiv-2506.21415».AmbientTriple`: algebraic carriers for $\mathfrak{h}$,
  $\mathfrak{s} = \mathfrak{h} \times \mathfrak{g}$, and $\mathfrak{s}^*$.
* `Papers.«arxiv-2506.21415».IsSmoothFluid`, `Papers.«arxiv-2506.21415».IsRegularAmbient`,
  `Papers.«arxiv-2506.21415».IsRegularCovec`: smoothness and Schwartz regularity predicates.
* `Papers.«arxiv-2506.21415».fluidLieBracket`,
  `Papers.«arxiv-2506.21415».fluidLieBracket_jacobi`, `Papers.«arxiv-2506.21415».fluidEmbed`:
  fluid Lie bracket, Jacobi identity, and injective subalgebra embedding into $\mathfrak{g}$.
* `Papers.«arxiv-2506.21415».fluidAction`, `Papers.«arxiv-2506.21415».semidirectLieBracket`,
  `Papers.«arxiv-2506.21415».semidirectLieBracket_jacobi`: Lie derivation action and semidirect
  product Lie bracket on $\mathfrak{s} = \mathfrak{h} \ltimes \mathfrak{g}$ with its Jacobi
  identity.

## Source correspondence

* `manuscript.tex:185-201`: fluid Lie algebra $\mathfrak{h}$, subalgebra embedding
  $(\psi, \bm{u}) \mapsto \psi + \bm{v} \cdot \bm{u}$, derivation action `fluidAction`, and
  semidirect-product Lie bracket $[\cdot, \cdot]_{\mathfrak{s}}$ on
  $\mathfrak{s} = \mathfrak{h} \ltimes \mathfrak{g}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_21415

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace

/-! ### 1. Semidirect-Product Lie Algebra $\mathfrak{s} = \mathfrak{h} \ltimes \mathfrak{g}$ -/

/-- Fluid Lie algebra carrier $\mathfrak{h} = C^\infty(\mathbb{T}^2) \times
\mathfrak{X}(\mathbb{T}^2)$ of pairs $(\psi, \bm{u})$. -/
abbrev FluidAlg : Type := (Torus2 → ℝ) × (Torus2 → Vec2)

/-- Semidirect-product Lie algebra carrier $\mathfrak{s} = \mathfrak{h} \times \mathfrak{g}$. -/
abbrev SemidirectAlg : Type := FluidAlg × PhaseFn

/-- Dual ambient space $\mathfrak{s}^* = \mathfrak{h}^* \times \mathfrak{g}^*$ of triples
$(n, \bm{P}, f)$. -/
abbrev AmbientTriple : Type := (Torus2 → ℝ) × (Torus2 → Vec2) × PhaseFn

/-- Smoothness predicate on $\mathfrak{h}$ (`FluidAlg`). -/
def IsSmoothFluid (x : FluidAlg) : Prop :=
  IsSmoothTorus x.1 ∧ IsSmoothTorusVec x.2

theorem isSmoothFluid_def (x : FluidAlg) :
    IsSmoothFluid x = (IsSmoothTorus x.1 ∧ IsSmoothTorusVec x.2) := by rfl

theorem isSmoothFluid_iff (x : FluidAlg) :
    IsSmoothFluid x ↔ IsSmoothTorus x.1 ∧ IsSmoothTorusVec x.2 := by rfl

/-- Regularity predicate on $\mathfrak{s}^*$ (`AmbientTriple`): smooth density $n$, smooth
momentum density $\bm{P}$, and Schwartz-in-velocity distribution $f$. -/
def IsRegularAmbient (m : AmbientTriple) : Prop :=
  IsSmoothTorus m.1 ∧ IsSmoothTorusVec m.2.1 ∧ IsSchwartzPhase m.2.2

theorem isRegularAmbient_def (m : AmbientTriple) :
    IsRegularAmbient m =
      (IsSmoothTorus m.1 ∧ IsSmoothTorusVec m.2.1 ∧ IsSchwartzPhase m.2.2) := by rfl

theorem isRegularAmbient_iff (m : AmbientTriple) :
    IsRegularAmbient m ↔
      IsSmoothTorus m.1 ∧ IsSmoothTorusVec m.2.1 ∧ IsSchwartzPhase m.2.2 := by rfl

/-- Regularity predicate on covectors in $\mathfrak{s}$ (`SemidirectAlg`): smooth $\psi$, smooth
vector field $\bm{u}$, and polynomial-growth observable $\chi$. -/
def IsRegularCovec (α : SemidirectAlg) : Prop :=
  IsSmoothTorus α.1.1 ∧ IsSmoothTorusVec α.1.2 ∧ IsPolyGrowthPhase α.2

theorem isRegularCovec_def (α : SemidirectAlg) :
    IsRegularCovec α =
      (IsSmoothTorus α.1.1 ∧ IsSmoothTorusVec α.1.2 ∧ IsPolyGrowthPhase α.2) := by rfl

theorem isRegularCovec_iff (α : SemidirectAlg) :
    IsRegularCovec α ↔
      IsSmoothTorus α.1.1 ∧ IsSmoothTorusVec α.1.2 ∧ IsPolyGrowthPhase α.2 := by rfl

/-- Fluid Lie bracket $[(\psi_1, \bm{u}_1), (\psi_2, \bm{u}_2)]_{\mathfrak{h}}$ on `FluidAlg`
(`manuscript.tex:191`). -/
def fluidLieBracket (ε : ℝ) (B : Torus2 → ℝ) (x y : FluidAlg) : FluidAlg :=
  (-(fun z ↦ ε * (⟪x.2 z, torusGrad y.1 z⟫_ℝ - ⟪y.2 z, torusGrad x.1 z⟫_ℝ) -
      B z * ⟪x.2 z, rotJ (y.2 z)⟫_ℝ),
    -(fun z ↦ ε • vecBracket x.2 y.2 z))

theorem fluidLieBracket_def (ε : ℝ) (B : Torus2 → ℝ) (x y : FluidAlg) :
    fluidLieBracket ε B x y =
      (-(fun z ↦ ε * (⟪x.2 z, torusGrad y.1 z⟫_ℝ - ⟪y.2 z, torusGrad x.1 z⟫_ℝ) -
          B z * ⟪x.2 z, rotJ (y.2 z)⟫_ℝ),
        -(fun z ↦ ε • vecBracket x.2 y.2 z)) := by rfl

/-- Subalgebra embedding $\mathfrak{h} \hookrightarrow \mathfrak{g}$ given by
$(\psi, \bm{u}) \mapsto ((z, \bm{v}) \mapsto \psi(z) + \bm{v} \cdot \bm{u}(z))$
(`manuscript.tex:194`). -/
def fluidEmbed (x : FluidAlg) : PhaseFn :=
  fun z v ↦ x.1 z + ⟪v, x.2 z⟫_ℝ

theorem fluidEmbed_def (x : FluidAlg) (z : Torus2) (v : Vec2) :
    fluidEmbed x z v = x.1 z + ⟪v, x.2 z⟫_ℝ := by rfl

theorem fluidEmbed_apply (x : FluidAlg) (z : Torus2) (v : Vec2) :
    fluidEmbed x z v = x.1 z + ⟪v, x.2 z⟫_ℝ := by rfl

@[simp]
theorem fluidEmbed_zero : fluidEmbed 0 = 0 := by
  ext z v; simp [fluidEmbed_apply]

theorem fluidEmbed_add (x y : FluidAlg) :
    fluidEmbed (x + y) = fun z v ↦ fluidEmbed x z v + fluidEmbed y z v := by
  ext z v; simp [fluidEmbed_apply, inner_add_right]; ring

theorem fluidEmbed_neg (x : FluidAlg) :
    fluidEmbed (-x) = fun z v ↦ -fluidEmbed x z v := by
  ext z v; simp [fluidEmbed_apply, inner_neg_right]; ring

theorem IsSmoothFluid.isPolyGrowthPhase_fluidEmbed {x : FluidAlg} (hx : IsSmoothFluid x) :
    IsPolyGrowthPhase (Papers.arxiv_2506_21415.fluidEmbed x) :=
  hx.1.isPolyGrowthPhase_spatial.add hx.2.isPolyGrowthPhase_inner

/-- Injectivity of the subalgebra embedding `fluidEmbed` (`manuscript.tex:194`). -/
theorem fluidEmbed_injective : Function.Injective fluidEmbed := by
  intro x y hxy
  have h1 : x.1 = y.1 := by
    ext z
    have h0 := congr_fun (congr_fun hxy z) 0
    simpa [fluidEmbed_apply] using h0
  have h2 : x.2 = y.2 := by
    ext z i
    have hi := congr_fun (congr_fun hxy z) (EuclideanSpace.single i 1)
    simp only [fluidEmbed_apply, h1, add_right_inj, EuclideanSpace.inner_single_left,
      one_mul, RCLike.conj_to_real] at hi
    exact hi
  exact Prod.ext h1 h2

/-- Intertwining identity $\{\mathrm{fluidEmbed}(x), \mathrm{fluidEmbed}(y)\}_0 =
\mathrm{fluidEmbed}([x, y]_{\mathfrak{h}})$ (`manuscript.tex:191-194`). -/
theorem singleParticleBracket_fluidEmbed (ε : ℝ) (B : Torus2 → ℝ) {x y : FluidAlg}
    (hx : IsSmoothFluid x) (hy : IsSmoothFluid y) (z : Torus2) (v : Vec2) :
    singleParticleBracket ε B (fluidEmbed x) (fluidEmbed y) z v =
      fluidEmbed (fluidLieBracket ε B x y) z v := by
  have hv_emb : ∀ (w : FluidAlg) (i : Fin 2),
      velPartial i (fluidEmbed w) z v = w.2 z i := fun w i ↦ by
    rw [velPartial_def]
    have hpt : (fun s : ℝ ↦ fluidEmbed w z (v + s • EuclideanSpace.single i 1)) =
        fun s : ℝ ↦ (w.1 z + ⟪v, w.2 z⟫_ℝ) + s * w.2 z i := by
      ext s
      simp [fluidEmbed_apply, inner_add_left, inner_smul_left,
        EuclideanSpace.inner_single_left]
      ring
    rw [hpt]
    simp
  have hp_emb : ∀ (w : FluidAlg), IsSmoothFluid w → ∀ i : Fin 2,
      phaseSpatialPartial i (fluidEmbed w) z v =
        torusPartial i w.1 z + v 0 * torusPartial i (fun q ↦ w.2 q 0) z +
          v 1 * torusPartial i (fun q ↦ w.2 q 1) z := fun w hw i ↦ by
    have hwv := (isSmoothTorusVec_iff w.2).mp hw.2
    have hpt : (fun q ↦ fluidEmbed w q v) =
        fun q ↦ w.1 q + (v 0 * w.2 q 0 + v 1 * w.2 q 1) := by
      ext q; simp [fluidEmbed_apply, inner_vec2_eq]
    rw [phaseSpatialPartial_def, hpt,
      torusPartial_add hw.1 (((hwv 0).const_mul (v 0)).add_fun ((hwv 1).const_mul (v 1))),
      torusPartial_add ((hwv 0).const_mul (v 0)) ((hwv 1).const_mul (v 1)),
      torusPartial_const_mul, torusPartial_const_mul]
    ring
  rw [singleParticleBracket_eq_partials, hv_emb x 0, hv_emb x 1, hv_emb y 0, hv_emb y 1,
    hp_emb x hx 0, hp_emb x hx 1, hp_emb y hy 0, hp_emb y hy 1]
  simp only [fluidEmbed_apply, fluidLieBracket_def, Pi.neg_apply, inner_vec2_eq,
    torusGrad_apply, rotJ_apply_zero, rotJ_apply_one, PiLp.neg_apply, PiLp.smul_apply,
    vecBracket_def, PiLp.sub_apply, vecAdvect_apply, smul_eq_mul]
  ring

theorem fluidLieBracket_skew (ε : ℝ) (B : Torus2 → ℝ) (x y : FluidAlg) :
    fluidLieBracket ε B x y = -fluidLieBracket ε B y x := by
  refine Prod.ext ?_ ?_
  · ext z
    simp only [fluidLieBracket_def, Prod.fst_neg, Pi.neg_apply, inner_vec2_eq, rotJ_apply_zero,
      rotJ_apply_one]
    ring
  · ext z i
    simp only [fluidLieBracket_def, Prod.snd_neg, Pi.neg_apply, PiLp.neg_apply, PiLp.smul_apply,
      vecBracket_def, PiLp.sub_apply, smul_eq_mul]
    ring

theorem IsSmoothFluid.fluidLieBracket (ε : ℝ) {B : Torus2 → ℝ} (hB : IsSmoothTorus B)
    {x y : FluidAlg} (hx : IsSmoothFluid x) (hy : IsSmoothFluid y) :
    IsSmoothFluid (Papers.arxiv_2506_21415.fluidLieBracket ε B x y) := by
  refine ⟨?_, ?_⟩
  · exact ((((hx.2.inner_fun hy.1.torusGrad).sub_fun
      (hy.2.inner_fun hx.1.torusGrad)).const_mul ε).sub_fun
      (hB.mul_fun (hx.2.inner_fun hy.2.rotJ))).neg
  · exact ((hx.2.vecBracket hy.2).const_smul ε).neg

/-- Jacobi identity for `fluidLieBracket` on $\mathfrak{h}$, deduced from
`singleParticleBracket_jacobi` via `fluidEmbed_injective`. -/
theorem fluidLieBracket_jacobi (ε : ℝ) {B : Torus2 → ℝ} (hB : IsSmoothTorus B)
    {x y w : FluidAlg} (hx : IsSmoothFluid x) (hy : IsSmoothFluid y) (hw : IsSmoothFluid w) :
    fluidLieBracket ε B (fluidLieBracket ε B x y) w +
      fluidLieBracket ε B (fluidLieBracket ε B y w) x +
      fluidLieBracket ε B (fluidLieBracket ε B w x) y = 0 := by
  apply fluidEmbed_injective
  ext z v
  rw [fluidEmbed_add, fluidEmbed_add, fluidEmbed_zero]
  simp only [← singleParticleBracket_fluidEmbed ε B (hx.fluidLieBracket ε hB hy) hw,
    ← singleParticleBracket_fluidEmbed ε B (hy.fluidLieBracket ε hB hw) hx,
    ← singleParticleBracket_fluidEmbed ε B (hw.fluidLieBracket ε hB hx) hy]
  have hxy : singleParticleBracket ε B (fluidEmbed x) (fluidEmbed y) =
      fluidEmbed (fluidLieBracket ε B x y) :=
    funext₂ (singleParticleBracket_fluidEmbed ε B hx hy)
  have hyw : singleParticleBracket ε B (fluidEmbed y) (fluidEmbed w) =
      fluidEmbed (fluidLieBracket ε B y w) :=
    funext₂ (singleParticleBracket_fluidEmbed ε B hy hw)
  have hwx : singleParticleBracket ε B (fluidEmbed w) (fluidEmbed x) =
      fluidEmbed (fluidLieBracket ε B w x) :=
    funext₂ (singleParticleBracket_fluidEmbed ε B hw hx)
  rw [← hxy, ← hyw, ← hwx]
  simpa using singleParticleBracket_jacobi ε hB hx.isPolyGrowthPhase_fluidEmbed.isSmoothPhase
    hy.isPolyGrowthPhase_fluidEmbed.isSmoothPhase hw.isPolyGrowthPhase_fluidEmbed.isSmoothPhase
    z v

/-- Lie derivation action $(\psi, \bm{u}) \cdot \chi = \{\psi + \bm{v} \cdot \bm{u}, \chi\}_0$ of
$\mathfrak{h}$ on $\mathfrak{g}$ (`manuscript.tex:196`). -/
def fluidAction (ε : ℝ) (B : Torus2 → ℝ) (x : FluidAlg) (χ : PhaseFn) : PhaseFn :=
  singleParticleBracket ε B (fluidEmbed x) χ

theorem fluidAction_def (ε : ℝ) (B : Torus2 → ℝ) (x : FluidAlg) (χ : PhaseFn) :
    fluidAction ε B x χ = singleParticleBracket ε B (fluidEmbed x) χ := by rfl

/-- `fluidAction` acts by Lie derivations of `singleParticleBracket` on $\mathfrak{g}$. -/
theorem fluidAction_singleParticleBracket (ε : ℝ) {B : Torus2 → ℝ} (hB : IsSmoothTorus B)
    {x : FluidAlg} (hx : IsSmoothFluid x) {χ₁ χ₂ : PhaseFn}
    (hχ₁ : IsSmoothPhase χ₁) (hχ₂ : IsSmoothPhase χ₂) (z : Torus2) (v : Vec2) :
    fluidAction ε B x (singleParticleBracket ε B χ₁ χ₂) z v =
      singleParticleBracket ε B (fluidAction ε B x χ₁) χ₂ z v +
        singleParticleBracket ε B χ₁ (fluidAction ε B x χ₂) z v := by
  have hjac := singleParticleBracket_jacobi ε hB hx.isPolyGrowthPhase_fluidEmbed.isSmoothPhase
    hχ₁ hχ₂ z v
  simp only [fluidAction_def, singleParticleBracket_skew ε B (singleParticleBracket ε B χ₁ χ₂)]
    at hjac ⊢
  have hneg : singleParticleBracket ε B (fun w ξ ↦ -singleParticleBracket ε B (fluidEmbed x) χ₂ w ξ)
      χ₁ z v = -singleParticleBracket ε B (singleParticleBracket ε B (fluidEmbed x) χ₂) χ₁ z v := by
    have hfun : (fun w ξ ↦ -singleParticleBracket ε B (fluidEmbed x) χ₂ w ξ) =
        fun w ξ ↦ (-1 : ℝ) * singleParticleBracket ε B (fluidEmbed x) χ₂ w ξ := by ext w ξ; ring
    rw [hfun, singleParticleBracket_smul_left]; ring
  have heq_neg : singleParticleBracket ε B χ₂ (fluidEmbed x) =
      fun w ξ ↦ -singleParticleBracket ε B (fluidEmbed x) χ₂ w ξ :=
    funext₂ (singleParticleBracket_skew ε B χ₂ (fluidEmbed x))
  rw [heq_neg, hneg,
    singleParticleBracket_skew ε B (singleParticleBracket ε B (fluidEmbed x) χ₂) χ₁] at hjac
  linarith

/-- Lie algebra action homomorphism $[x, y]_{\mathfrak{h}} \cdot \chi = x \cdot (y \cdot \chi) -
y \cdot (x \cdot \chi)$ (`manuscript.tex:195-198`). -/
theorem fluidAction_fluidLieBracket (ε : ℝ) {B : Torus2 → ℝ} (hB : IsSmoothTorus B)
    {x y : FluidAlg} (hx : IsSmoothFluid x) (hy : IsSmoothFluid y)
    {χ : PhaseFn} (hχ : IsSmoothPhase χ) (z : Torus2) (v : Vec2) :
    fluidAction ε B (fluidLieBracket ε B x y) χ z v =
      fluidAction ε B x (fluidAction ε B y χ) z v -
        fluidAction ε B y (fluidAction ε B x χ) z v := by
  have hemb : fluidEmbed (fluidLieBracket ε B x y) =
      singleParticleBracket ε B (fluidEmbed x) (fluidEmbed y) :=
    (funext₂ (singleParticleBracket_fluidEmbed ε B hx hy)).symm
  have hjac := singleParticleBracket_jacobi ε hB hx.isPolyGrowthPhase_fluidEmbed.isSmoothPhase
    hy.isPolyGrowthPhase_fluidEmbed.isSmoothPhase hχ z v
  rw [fluidAction_def, hemb]
  have h1 : singleParticleBracket ε B (singleParticleBracket ε B (fluidEmbed y) χ)
      (fluidEmbed x) z v = -fluidAction ε B x (fluidAction ε B y χ) z v :=
    singleParticleBracket_skew ε B _ _ z v
  have h2 : singleParticleBracket ε B χ (fluidEmbed x) =
      fun w ξ ↦ (-1 : ℝ) * fluidAction ε B x χ w ξ := by
    ext w ξ; rw [fluidAction_def, singleParticleBracket_skew]; ring
  have h3 : singleParticleBracket ε B (singleParticleBracket ε B χ (fluidEmbed x))
      (fluidEmbed y) z v = fluidAction ε B y (fluidAction ε B x χ) z v := by
    rw [h2, singleParticleBracket_smul_left, singleParticleBracket_skew, fluidAction_def]
    simp only [fluidAction_def]; ring
  linarith

/-- Semidirect-product Lie bracket $[X, Y]_{\mathfrak{s}}$ on
$\mathfrak{s} = \mathfrak{h} \ltimes \mathfrak{g}$ (`manuscript.tex:200`). -/
def semidirectLieBracket (ε : ℝ) (B : Torus2 → ℝ) (X Y : SemidirectAlg) : SemidirectAlg :=
  (fluidLieBracket ε B X.1 Y.1,
    singleParticleBracket ε B X.2 Y.2 + fluidAction ε B X.1 Y.2 - fluidAction ε B Y.1 X.2)

theorem semidirectLieBracket_def (ε : ℝ) (B : Torus2 → ℝ) (X Y : SemidirectAlg) :
    semidirectLieBracket ε B X Y =
      (fluidLieBracket ε B X.1 Y.1,
        singleParticleBracket ε B X.2 Y.2 +
          fluidAction ε B X.1 Y.2 - fluidAction ε B Y.1 X.2) := by rfl

theorem semidirectLieBracket_skew (ε : ℝ) (B : Torus2 → ℝ) (X Y : SemidirectAlg) :
    semidirectLieBracket ε B X Y = -semidirectLieBracket ε B Y X := by
  refine Prod.ext (fluidLieBracket_skew ε B X.1 Y.1) ?_
  ext z v
  simp only [semidirectLieBracket_def, Prod.snd_neg, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
    fluidAction_def, singleParticleBracket_skew ε B X.2 Y.2]
  ring

theorem IsRegularCovec.semidirectLieBracket (ε : ℝ) {B : Torus2 → ℝ} (hB : IsSmoothTorus B)
    {X Y : SemidirectAlg} (hX : IsRegularCovec X) (hY : IsRegularCovec Y) :
    IsRegularCovec (Papers.arxiv_2506_21415.semidirectLieBracket ε B X Y) := by
  have hfX : IsSmoothFluid X.1 := ⟨hX.1, hX.2.1⟩
  have hfY : IsSmoothFluid Y.1 := ⟨hY.1, hY.2.1⟩
  have hfl := hfX.fluidLieBracket ε hB hfY
  refine ⟨hfl.1, hfl.2, ?_⟩
  exact ((hX.2.2.singleParticleBracket ε hB hY.2.2).add
    (hfX.isPolyGrowthPhase_fluidEmbed.singleParticleBracket ε hB hY.2.2)).sub
    (hfY.isPolyGrowthPhase_fluidEmbed.singleParticleBracket ε hB hX.2.2)

/-- Under $(x, \chi) \mapsto \mathrm{fluidEmbed}(x) + \chi$, `semidirectLieBracket` intertwines
with `singleParticleBracket`. -/
theorem fluidEmbed_add_semidirectLieBracket (ε : ℝ) (B : Torus2 → ℝ)
    {X Y : SemidirectAlg} (hx : IsSmoothFluid X.1) (hX2 : IsSmoothPhase X.2)
    (hy : IsSmoothFluid Y.1) (hY2 : IsSmoothPhase Y.2) (z : Torus2) (v : Vec2) :
    fluidEmbed (semidirectLieBracket ε B X Y).1 z v +
        (semidirectLieBracket ε B X Y).2 z v =
      singleParticleBracket ε B (fun w ξ ↦ fluidEmbed X.1 w ξ + X.2 w ξ)
        (fun w ξ ↦ fluidEmbed Y.1 w ξ + Y.2 w ξ) z v := by
  have heX := hx.isPolyGrowthPhase_fluidEmbed.isSmoothPhase
  have heY := hy.isPolyGrowthPhase_fluidEmbed.isSmoothPhase
  rw [singleParticleBracket_add_left ε B heX hX2,
    singleParticleBracket_add_right ε B (fluidEmbed X.1) heY hY2,
    singleParticleBracket_add_right ε B X.2 heY hY2,
    singleParticleBracket_fluidEmbed ε B hx hy,
    singleParticleBracket_skew ε B X.2 (fluidEmbed Y.1)]
  simp only [semidirectLieBracket_def, fluidAction_def, Pi.add_apply, Pi.sub_apply]
  ring

/-- Jacobi identity for `semidirectLieBracket` on $\mathfrak{s} = \mathfrak{h} \ltimes \mathfrak{g}$
(`manuscript.tex:198-201`). -/
theorem semidirectLieBracket_jacobi (ε : ℝ) {B : Torus2 → ℝ} (hB : IsSmoothTorus B)
    {X Y W : SemidirectAlg} (hX : IsRegularCovec X) (hY : IsRegularCovec Y)
    (hW : IsRegularCovec W) :
    semidirectLieBracket ε B (semidirectLieBracket ε B X Y) W +
      semidirectLieBracket ε B (semidirectLieBracket ε B Y W) X +
      semidirectLieBracket ε B (semidirectLieBracket ε B W X) Y = 0 := by
  have hfX : IsSmoothFluid X.1 := ⟨hX.1, hX.2.1⟩
  have hfY : IsSmoothFluid Y.1 := ⟨hY.1, hY.2.1⟩
  have hfW : IsSmoothFluid W.1 := ⟨hW.1, hW.2.1⟩
  have hXY := hX.semidirectLieBracket ε hB hY
  have hYW := hY.semidirectLieBracket ε hB hW
  have hWX := hW.semidirectLieBracket ε hB hX
  have h1 : (semidirectLieBracket ε B (semidirectLieBracket ε B X Y) W +
      semidirectLieBracket ε B (semidirectLieBracket ε B Y W) X +
      semidirectLieBracket ε B (semidirectLieBracket ε B W X) Y).1 = 0 :=
    fluidLieBracket_jacobi ε hB hfX hfY hfW
  refine Prod.ext h1 ?_
  ext z v
  let sX : PhaseFn := fun w ξ ↦ fluidEmbed X.1 w ξ + X.2 w ξ
  let sY : PhaseFn := fun w ξ ↦ fluidEmbed Y.1 w ξ + Y.2 w ξ
  let sW : PhaseFn := fun w ξ ↦ fluidEmbed W.1 w ξ + W.2 w ξ
  have hsX : IsSmoothPhase sX := hfX.isPolyGrowthPhase_fluidEmbed.isSmoothPhase.add
    hX.2.2.isSmoothPhase
  have hsY : IsSmoothPhase sY := hfY.isPolyGrowthPhase_fluidEmbed.isSmoothPhase.add
    hY.2.2.isSmoothPhase
  have hsW : IsSmoothPhase sW := hfW.isPolyGrowthPhase_fluidEmbed.isSmoothPhase.add
    hW.2.2.isSmoothPhase
  have hsum : fluidEmbed (semidirectLieBracket ε B (semidirectLieBracket ε B X Y) W +
        semidirectLieBracket ε B (semidirectLieBracket ε B Y W) X +
        semidirectLieBracket ε B (semidirectLieBracket ε B W X) Y).1 z v +
      (semidirectLieBracket ε B (semidirectLieBracket ε B X Y) W +
        semidirectLieBracket ε B (semidirectLieBracket ε B Y W) X +
        semidirectLieBracket ε B (semidirectLieBracket ε B W X) Y).2 z v = 0 := by
    have heXY : (fun w ξ ↦ fluidEmbed (semidirectLieBracket ε B X Y).1 w ξ +
        (semidirectLieBracket ε B X Y).2 w ξ) = singleParticleBracket ε B sX sY :=
      funext₂ (fluidEmbed_add_semidirectLieBracket ε B hfX hX.2.2.isSmoothPhase
        hfY hY.2.2.isSmoothPhase)
    have heYW : (fun w ξ ↦ fluidEmbed (semidirectLieBracket ε B Y W).1 w ξ +
        (semidirectLieBracket ε B Y W).2 w ξ) = singleParticleBracket ε B sY sW :=
      funext₂ (fluidEmbed_add_semidirectLieBracket ε B hfY hY.2.2.isSmoothPhase
        hfW hW.2.2.isSmoothPhase)
    have heWX : (fun w ξ ↦ fluidEmbed (semidirectLieBracket ε B W X).1 w ξ +
        (semidirectLieBracket ε B W X).2 w ξ) = singleParticleBracket ε B sW sX :=
      funext₂ (fluidEmbed_add_semidirectLieBracket ε B hfW hW.2.2.isSmoothPhase
        hfX hX.2.2.isSmoothPhase)
    calc _ = (fluidEmbed (semidirectLieBracket ε B (semidirectLieBracket ε B X Y) W).1 z v +
            (semidirectLieBracket ε B (semidirectLieBracket ε B X Y) W).2 z v) +
          (fluidEmbed (semidirectLieBracket ε B (semidirectLieBracket ε B Y W) X).1 z v +
            (semidirectLieBracket ε B (semidirectLieBracket ε B Y W) X).2 z v) +
          (fluidEmbed (semidirectLieBracket ε B (semidirectLieBracket ε B W X) Y).1 z v +
            (semidirectLieBracket ε B (semidirectLieBracket ε B W X) Y).2 z v) := by
            simp only [Prod.fst_add, Prod.snd_add, fluidEmbed_add, Pi.add_apply]; ring
      _ = singleParticleBracket ε B (singleParticleBracket ε B sX sY) sW z v +
          singleParticleBracket ε B (singleParticleBracket ε B sY sW) sX z v +
          singleParticleBracket ε B (singleParticleBracket ε B sW sX) sY z v := by
            rw [fluidEmbed_add_semidirectLieBracket ε B ⟨hXY.1, hXY.2.1⟩ hXY.2.2.isSmoothPhase
                hfW hW.2.2.isSmoothPhase,
              fluidEmbed_add_semidirectLieBracket ε B ⟨hYW.1, hYW.2.1⟩ hYW.2.2.isSmoothPhase
                hfX hX.2.2.isSmoothPhase,
              fluidEmbed_add_semidirectLieBracket ε B ⟨hWX.1, hWX.2.1⟩ hWX.2.2.isSmoothPhase
                hfY hY.2.2.isSmoothPhase,
              heXY, heYW, heWX]
      _ = 0 := singleParticleBracket_jacobi ε hB hsX hsY hsW z v
  rw [h1, fluidEmbed_zero] at hsum
  simpa using hsum

end Papers.arxiv_2506_21415
