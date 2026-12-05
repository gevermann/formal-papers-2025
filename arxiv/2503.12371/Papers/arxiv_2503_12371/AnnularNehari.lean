module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrei Stan, "Localization of critical points in annular conical sets via the method of Nehari
manifold", arXiv:2503.12371 (v1), https://arxiv.org/abs/2503.12371. Original paper copyright (c)
2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import TauCeti.Analysis.Calculus.Gradient

import PaperLib.Analysis.Variational.Ekeland
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Localization of Critical Points in Annular Conical Sets via the Nehari Manifold

This module formalizes the abstract Hilbert-space critical-point localization theory via conical
Nehari manifolds from Section 2 of Andrei Stan, *Localization of critical points in annular
conical sets via the method of Nehari manifold* (`arXiv:2503.12371v1`, lines 170–397).

Given a twice Fréchet differentiable energy functional $E : H \to \mathbb{R}$ on a real Hilbert
space $H$, a closed nondegenerate cone $K \subseteq H$ invariant under $N(u) = u - \nabla E(u)$,
and radii $0 < r < R < \infty$, the annular conical Nehari shell
$\tilde{\mathcal{N}} = \{u \in K_{r,R} \mid \langle \nabla E(u), u \rangle_{\mathbb{R}} = 0\}$
coincides under `(h1)` with $\mathcal{N} = \{s(u) \cdot u \mid u \in K \setminus \{0\}\}$.
Differentiating $s(u + t v)$ from the right at $t = 0$ without $C^2$ assumptions and applying
Ekeland's variational principle on $\mathcal{N}$ yields a minimizing Palais–Smale sequence in
$\mathcal{N}$, a localized critical ground state when $N$ is completely continuous, and $m$
norm-ordered critical points across pairwise separated annular conical shells.

## Main declarations

- `Papers.«arxiv-2503.12371».IsAlgebraicCone`, `Papers.«arxiv-2503.12371».IsNondegenerateCone`,
  `Papers.«arxiv-2503.12371».annularCone`: algebraic cones, closed nondegenerate cones, and annular
  conical
  slices $K_{r,R}$.
- `Papers.«arxiv-2503.12371».secondDerivForm`, `Papers.«arxiv-2503.12371».fixedPointOp`,
  `Papers.«arxiv-2503.12371».IsCompletelyContinuous`: second-derivative bilinear form $E''(x)(z,
  y)$, gradient
  perturbation operator $N(u) = u - \nabla E(u)$, and nonlinear completely continuous maps.
- `Papers.«arxiv-2503.12371».HasAnnularFiberSignChange`, `Papers.«arxiv-2503.12371».nehariScale`,
  `Papers.«arxiv-2503.12371».annularNehariShell`, `Papers.«arxiv-2503.12371».annularNehariManifold`,
  `Papers.«arxiv-2503.12371».annularNehariManifold_eq_shell`: assumption `(h1)`, fiber scale $s(u)$,
  radial
  stationarity and concavity, scaling homogeneity, and $\mathcal{N} = \tilde{\mathcal{N}}$.
- `Papers.«arxiv-2503.12371».hasDerivWithinAt_nehariScale_Ici`,
  `Papers.«arxiv-2503.12371».tendsto_nehariScale_slope_nhdsGT_zero`: right directional derivative of
  $s(u + t v)$ at $u \in \mathcal{N}$ assuming only twice Fréchet differentiability.
- `Papers.«arxiv-2503.12371».exists_palaisSmale_annularNehariManifold`,
  `Papers.«arxiv-2503.12371».exists_criticalPoint_annularNehariManifold`,
  `Papers.«arxiv-2503.12371».exists_multiplicity_annularNehariManifold`: minimizing Palais–Smale
  sequence,
  critical ground state under complete continuity of $N$, and $m$-shell multiplicity.

## Source correspondence

Read against `main.tex` (`arXiv:2503.12371v1`, Section 2):

- Lines 172–190 (`\label{N}`, `\label{conical set}`): `Papers.«arxiv-2503.12371».IsAlgebraicCone`,
  `Papers.«arxiv-2503.12371».IsNondegenerateCone`, `Papers.«arxiv-2503.12371».secondDerivForm`,
  `Papers.«arxiv-2503.12371».hasDerivWithinAt_inner_gradient_eq_secondDerivForm`,
  `Papers.«arxiv-2503.12371».secondDerivForm_comm`, `Papers.«arxiv-2503.12371».fixedPointOp`,
  `Papers.«arxiv-2503.12371».annularCone`, `Papers.«arxiv-2503.12371».isClosed_annularCone`,
  `Papers.«arxiv-2503.12371».isBounded_annularCone`.
- Lines 192–216 (`(h1)`, `\label{caracterizare puncte de pe varietate}`):
  `Papers.«arxiv-2503.12371».HasAnnularFiberSignChange`, `Papers.«arxiv-2503.12371».nehariScale`,
  `Papers.«arxiv-2503.12371».inner_gradient_nehariScale_eq_zero`,
  `Papers.«arxiv-2503.12371».deriv_fiber_nehariScale_eq_zero`,
  `Papers.«arxiv-2503.12371».deriv_deriv_fiber_nehariScale_eq`,
  `Papers.«arxiv-2503.12371».deriv_deriv_fiber_nehariScale_nonpos`,
  `Papers.«arxiv-2503.12371».nehariScale_smul`,
  `Papers.«arxiv-2503.12371».annularNehariShell`, `Papers.«arxiv-2503.12371».annularNehariManifold`,
  `Papers.«arxiv-2503.12371».annularNehariManifold_eq_shell`,
  `Papers.«arxiv-2503.12371».isClosed_annularNehariManifold`.
- Lines 245–308 (`\label{lema_principala}`):
  `Papers.«arxiv-2503.12371».hasDerivWithinAt_nehariScale_Ici`,
  `Papers.«arxiv-2503.12371».tendsto_nehariScale_slope_nhdsGT_zero`.
- Lines 222–243, 311–367 (`\label{th principala}`):
  `Papers.«arxiv-2503.12371».exists_palaisSmale_annularNehariManifold`.
- Lines 371–396 (`\label{corolar}` and multiplicity remark):
  `Papers.«arxiv-2503.12371».IsCompletelyContinuous`,
  `Papers.«arxiv-2503.12371».exists_criticalPoint_annularNehariManifold`,
  `Papers.«arxiv-2503.12371».exists_multiplicity_annularNehariManifold`.

-/

@[expose] public section

open Filter Set
open scoped ContDiff InnerProductSpace Pointwise Topology

namespace Papers.arxiv_2503_12371

/-! ### Cones, second derivative form, fixed-point operator, and complete continuity -/

section AlgebraicCone

variable {H : Type*} [AddCommMonoid H] [Module ℝ H]

/-- A subset `K` of a real module is an *algebraic cone* if `K \ {0}` is nonempty, `K` is closed
under nonnegative real scalar multiplication, and `K + K ⊆ K`. -/
def IsAlgebraicCone (K : Set H) : Prop :=
  (K \ {0}).Nonempty ∧ (∀ c : ℝ, 0 ≤ c → c • K ⊆ K) ∧ K + K ⊆ K

/-- Definitional equality for `Papers.«arxiv-2503.12371».IsAlgebraicCone`. -/
theorem isAlgebraicCone_def (K : Set H) :
    IsAlgebraicCone K = ((K \ {0}).Nonempty ∧ (∀ c : ℝ, 0 ≤ c → c • K ⊆ K) ∧ K + K ⊆ K) := rfl

@[simp, grind =]
theorem isAlgebraicCone_iff {K : Set H} :
    IsAlgebraicCone K ↔ (K \ {0}).Nonempty ∧ (∀ c : ℝ, 0 ≤ c → c • K ⊆ K) ∧ K + K ⊆ K := Iff.rfl

/-- An algebraic cone is closed under nonnegative scalar multiplication of elements. -/
theorem IsAlgebraicCone.smul_mem {K : Set H} (hK : IsAlgebraicCone K) {c : ℝ} (hc : 0 ≤ c)
    {u : H} (hu : u ∈ K) : c • u ∈ K := hK.2.1 c hc ⟨u, hu, rfl⟩

/-- An algebraic cone is closed under addition of elements. -/
theorem IsAlgebraicCone.add_mem {K : Set H} (hK : IsAlgebraicCone K) {u v : H}
    (hu : u ∈ K) (hv : v ∈ K) : u + v ∈ K := hK.2.2 ⟨u, hu, v, hv, rfl⟩

/-- Every algebraic cone contains `0`. -/
theorem IsAlgebraicCone.zero_mem {K : Set H} (hK : IsAlgebraicCone K) : (0 : H) ∈ K := by
  obtain ⟨u, hu, -⟩ := hK.1; simpa using hK.smul_mem le_rfl hu

/-- Every algebraic cone is convex over `ℝ`. -/
theorem IsAlgebraicCone.convex {K : Set H} (hK : IsAlgebraicCone K) : Convex ℝ K :=
  fun _ hx _ hy _ _ ha hb _ ↦ hK.add_mem (hK.smul_mem ha hx) (hK.smul_mem hb hy)

/-- Positive scalar multiples preserve `K \ {0}` for any algebraic cone `K`. -/
theorem IsAlgebraicCone.smul_mem_diff_zero {K : Set H} (hK : IsAlgebraicCone K) {c : ℝ}
    (hc : 0 < c) {u : H} (hu : u ∈ K \ {0}) : c • u ∈ K \ {0} :=
  ⟨hK.smul_mem hc.le hu.1, fun hzero : c • u = 0 ↦ hu.2 <| by
    rw [← inv_smul_smul₀ hc.ne' u, hzero, smul_zero]; rfl⟩

end AlgebraicCone

section NondegenerateCone

variable {H : Type*} [TopologicalSpace H] [AddCommMonoid H] [Module ℝ H]

/-- A subset `K` of a topological real module is a *nondegenerate cone* if it is closed and
satisfies the algebraic cone axioms. -/
def IsNondegenerateCone (K : Set H) : Prop := IsClosed K ∧ IsAlgebraicCone K

/-- Definitional equality for `Papers.«arxiv-2503.12371».IsNondegenerateCone`. -/
theorem isNondegenerateCone_def (K : Set H) :
    IsNondegenerateCone K = (IsClosed K ∧ IsAlgebraicCone K) := rfl

@[simp, grind =]
theorem isNondegenerateCone_iff {K : Set H} :
    IsNondegenerateCone K ↔ IsClosed K ∧ IsAlgebraicCone K := Iff.rfl

/-- Closedness projection for `Papers.«arxiv-2503.12371».IsNondegenerateCone`. -/
theorem IsNondegenerateCone.isClosed {K : Set H} (hK : IsNondegenerateCone K) : IsClosed K := hK.1

/-- Algebraic-cone projection for `Papers.«arxiv-2503.12371».IsNondegenerateCone`. -/
theorem IsNondegenerateCone.isAlgebraicCone {K : Set H} (hK : IsNondegenerateCone K) :
    IsAlgebraicCone K := hK.2

end NondegenerateCone

section SecondDerivForm

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The second Fréchet derivative bilinear form `E''(x)(z, y)` of `E : H → ℝ` at `x`,
differentiating `x' ↦ fderiv ℝ E x' z` in the direction `y`. -/
noncomputable def secondDerivForm (E : H → ℝ) (x z y : H) : ℝ := fderiv ℝ (fderiv ℝ E) x y z

/-- Definitional equality for `Papers.«arxiv-2503.12371».secondDerivForm`. -/
theorem secondDerivForm_def (E : H → ℝ) :
    secondDerivForm E = fun x z y ↦ fderiv ℝ (fderiv ℝ E) x y z := rfl

@[simp, grind =]
theorem secondDerivForm_apply (E : H → ℝ) (x z y : H) :
    secondDerivForm E x z y = fderiv ℝ (fderiv ℝ E) x y z := rfl

/-- Symmetry of the second-derivative bilinear form `E''(x)(z, y) = E''(x)(y, z)` when `E` is
Fréchet differentiable on `H` and `fderiv ℝ E` is Fréchet differentiable at `x`. -/
theorem secondDerivForm_comm {E : H → ℝ} (hE : Differentiable ℝ E) {x : H}
    (hx : DifferentiableAt ℝ (fderiv ℝ E) x) (z y : H) :
    secondDerivForm E x z y = secondDerivForm E x y z :=
  second_derivative_symmetric (fun w ↦ (hE w).hasFDerivAt) hx.hasFDerivAt y z

private lemma abs_secondDerivForm_le_of_unit_bound {E : H → ℝ} {u : H} {C₁ : ℝ}
    (hbound : ∀ w₁ w₂ : H, ‖w₁‖ = 1 → ‖w₂‖ = 1 → |secondDerivForm E u w₁ w₂| ≤ C₁)
    (v₁ v₂ : H) : |secondDerivForm E u v₁ v₂| ≤ C₁ * ‖v₁‖ * ‖v₂‖ := by
  by_cases hv₁ : v₁ = 0; · simp [hv₁]
  by_cases hv₂ : v₂ = 0; · simp [hv₂]
  have hn₁ : 0 < ‖v₁‖ := norm_pos_iff.mpr hv₁
  have hn₂ : 0 < ‖v₂‖ := norm_pos_iff.mpr hv₂
  have hw₁ : ‖‖v₁‖⁻¹ • v₁‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn₁.ne']
  have hw₂ : ‖‖v₂‖⁻¹ • v₂‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn₂.ne']
  have h1 := hbound (‖v₁‖⁻¹ • v₁) (‖v₂‖⁻¹ • v₂) hw₁ hw₂
  have hscale : secondDerivForm E u (‖v₁‖⁻¹ • v₁) (‖v₂‖⁻¹ • v₂) =
      ‖v₁‖⁻¹ * ‖v₂‖⁻¹ * secondDerivForm E u v₁ v₂ := by
    simp only [secondDerivForm_apply, map_smul, _root_.smul_apply, smul_eq_mul]; ring
  rw [hscale, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hn₁), abs_of_pos (inv_pos.mpr hn₂)] at h1
  have hmul := mul_le_mul_of_nonneg_left h1 (mul_nonneg hn₁.le hn₂.le)
  have hcancel : ‖v₁‖ * ‖v₂‖ * (‖v₁‖⁻¹ * ‖v₂‖⁻¹ * |secondDerivForm E u v₁ v₂|) =
      |secondDerivForm E u v₁ v₂| := by field_simp [hn₁.ne', hn₂.ne']
  linarith

end SecondDerivForm

section HilbertOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- On a real Hilbert space, `secondDerivForm E x z y` equals the right-hand derivative at `0` of
`t ↦ ⟪gradient E (x + t • y), z⟫_ℝ`, i.e. the limit as `t ↘ 0` of
`t⁻¹ * ⟪gradient E (x + t • y) - gradient E x, z⟫_ℝ`. -/
theorem hasDerivWithinAt_inner_gradient_eq_secondDerivForm {E : H → ℝ} {x : H}
    (hx : DifferentiableAt ℝ (fderiv ℝ E) x) (y z : H) :
    HasDerivWithinAt (fun t : ℝ ↦ ⟪gradient E (x + t • y), z⟫_ℝ)
        (secondDerivForm E x z y) (Ici 0) 0 ∧
      Tendsto (fun t : ℝ ↦ t⁻¹ * ⟪gradient E (x + t • y) - gradient E x, z⟫_ℝ)
        (𝓝[>] 0) (𝓝 (secondDerivForm E x z y)) := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • y) y 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add x
  have hx0 : x + (0 : ℝ) • y = x := by simp
  have hfd : HasDerivAt (fun t : ℝ ↦ fderiv ℝ E (x + t • y)) (fderiv ℝ (fderiv ℝ E) x y) 0 :=
    HasFDerivAt.comp_hasDerivAt 0 (hx0.symm ▸ hx.hasFDerivAt) hline
  have hgrad : HasDerivAt (fun t : ℝ ↦ ⟪gradient E (x + t • y), z⟫_ℝ)
      (secondDerivForm E x z y) 0 := by
    simpa only [inner_gradient_left, secondDerivForm_apply, map_zero, add_zero] using
      hfd.clm_apply (hasDerivAt_const (0 : ℝ) z)
  refine ⟨hgrad.hasDerivWithinAt, ?_⟩
  exact ((hasDerivWithinAt_iff_tendsto_slope' (s := Ioi 0) (by simp)).mp
    hgrad.hasDerivWithinAt).congr fun t ↦ by simp [slope, inner_sub_left]

/-- The gradient perturbation fixed-point operator `N(u) = u - gradient E u`, whose fixed points
coincide with the critical points of `E`. -/
noncomputable def fixedPointOp (E : H → ℝ) (u : H) : H := u - gradient E u

/-- Definitional equality for `Papers.«arxiv-2503.12371».fixedPointOp`. -/
theorem fixedPointOp_def (E : H → ℝ) : fixedPointOp E = fun u ↦ u - gradient E u := rfl

@[simp, grind =]
theorem fixedPointOp_apply (E : H → ℝ) (u : H) : fixedPointOp E u = u - gradient E u := rfl

/-- Fixed points of `fixedPointOp E` are precisely critical points `gradient E u = 0`. -/
theorem fixedPointOp_eq_self_iff_gradient_eq_zero {E : H → ℝ} {u : H} :
    fixedPointOp E u = u ↔ gradient E u = 0 := by simp [sub_eq_self]

end HilbertOperators

section CompletelyContinuous

/-- A nonlinear operator `T : E₁ → E₂` from a seminormed group into a topological space is
*completely continuous* if it is continuous and maps every bounded set into a set with compact
closure. -/
def IsCompletelyContinuous {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁] [TopologicalSpace E₂]
    (T : E₁ → E₂) : Prop :=
  Continuous T ∧ ∀ S : Set E₁, Bornology.IsBounded S → IsCompact (closure (T '' S))

/-- Definitional equality for `Papers.«arxiv-2503.12371».IsCompletelyContinuous`. -/
theorem isCompletelyContinuous_def {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁]
    [TopologicalSpace E₂] (T : E₁ → E₂) :
    IsCompletelyContinuous T =
      (Continuous T ∧ ∀ S : Set E₁, Bornology.IsBounded S → IsCompact (closure (T '' S))) := rfl

@[simp, grind =]
theorem isCompletelyContinuous_iff {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁]
    [TopologicalSpace E₂] {T : E₁ → E₂} :
    IsCompletelyContinuous T ↔
      Continuous T ∧ ∀ S : Set E₁, Bornology.IsBounded S → IsCompact (closure (T '' S)) := Iff.rfl

/-- Every completely continuous map sends any bounded sequence in `E₁` to a sequence with a
convergent subsequence in a first-countable target `E₂`. -/
theorem IsCompletelyContinuous.exists_subseq_tendsto {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁]
    [TopologicalSpace E₂] [FirstCountableTopology E₂] {T : E₁ → E₂}
    (hT : IsCompletelyContinuous T) {u : ℕ → E₁} (hu : Bornology.IsBounded (range u)) :
    ∃ y : E₂, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k ↦ T (u (φ k))) atTop (𝓝 y) := by
  obtain ⟨y, -, φ, hφ, hlim⟩ := (hT.2 (range u) hu).tendsto_subseq (x := fun n ↦ T (u n))
    fun n ↦ subset_closure ⟨u n, mem_range_self n, rfl⟩
  exact ⟨y, φ, hφ, hlim⟩

/-- Every continuous map from a proper seminormed space into a Hausdorff topological space is
completely continuous. -/
theorem IsCompletelyContinuous.of_continuous {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁]
    [ProperSpace E₁] [TopologicalSpace E₂] [T2Space E₂] {T : E₁ → E₂} (hT : Continuous T) :
    IsCompletelyContinuous T := by
  refine ⟨hT, fun S hS ↦ ?_⟩
  have hcomp := (Metric.isCompact_of_isClosed_isBounded isClosed_closure hS.closure).image hT
  exact hcomp.of_isClosed_subset isClosed_closure
    (closure_minimal (image_mono subset_closure) hcomp.isClosed)

end CompletelyContinuous

section AnnularCone

variable {H : Type*} [NormedAddCommGroup H]

/-- The annular conical set `K_{r,R} = {u ∈ K \ {0} | r ≤ ‖u‖ ∧ ‖u‖ ≤ R}`. -/
def annularCone (K : Set H) (r R : ℝ) : Set H := {u ∈ K \ {0} | r ≤ ‖u‖ ∧ ‖u‖ ≤ R}

/-- Definitional equality for `Papers.«arxiv-2503.12371».annularCone`. -/
theorem annularCone_def (K : Set H) (r R : ℝ) :
    annularCone K r R = {u ∈ K \ {0} | r ≤ ‖u‖ ∧ ‖u‖ ≤ R} := rfl

@[simp, grind =]
theorem mem_annularCone_iff {K : Set H} {r R : ℝ} {u : H} :
    u ∈ annularCone K r R ↔ u ∈ K \ {0} ∧ r ≤ ‖u‖ ∧ ‖u‖ ≤ R := Iff.rfl

/-- For `IsClosed K` and `0 < r`, the annular conical set `annularCone K r R` is closed in `H`. -/
theorem isClosed_annularCone {K : Set H} (hK : IsClosed K) {r R : ℝ} (hr : 0 < r) :
    IsClosed (annularCone K r R) := by
  have heq : annularCone K r R = K ∩ (fun u : H ↦ ‖u‖) ⁻¹' Icc r R := by
    ext u; simp only [mem_annularCone_iff, Set.mem_sdiff, mem_singleton_iff, mem_inter_iff,
      mem_preimage, mem_Icc]
    refine ⟨fun ⟨⟨huK, _⟩, h1, h2⟩ ↦ ⟨huK, h1, h2⟩, fun ⟨huK, h1, h2⟩ ↦ ⟨⟨huK, ?_⟩, h1, h2⟩⟩
    rintro rfl; simp only [norm_zero] at h1; linarith
  exact heq ▸ hK.inter (isClosed_Icc.preimage continuous_norm)

/-- The annular conical set `annularCone K r R` is metric-bounded in `H`. -/
theorem isBounded_annularCone (K : Set H) (r R : ℝ) :
    Bornology.IsBounded (annularCone K r R) :=
  Metric.isBounded_closedBall (x := (0 : H)) (r := R) |>.subset fun _ hu ↦ by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hu.2.2

end AnnularCone

/-! ### Annular fiber sign-change condition `(h1)` and the conical Nehari shell -/

section FiberSignChange

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Assumption `(h1)`: for every `u ∈ K \ {0}`, there exists a unique scaling factor
`s ∈ (r / ‖u‖, R / ‖u‖)` such that `τ ↦ ⟪gradient E (τ • u), u⟫_ℝ` is strictly positive on
`[r / ‖u‖, s)` and strictly negative on `(s, R / ‖u‖]`. -/
def HasAnnularFiberSignChange (E : H → ℝ) (K : Set H) (r R : ℝ) : Prop :=
  ∀ u ∈ K \ {0}, ∃! s : ℝ, s ∈ Ioo (r / ‖u‖) (R / ‖u‖) ∧
    (∀ τ ∈ Ico (r / ‖u‖) s, 0 < ⟪gradient E (τ • u), u⟫_ℝ) ∧
    (∀ τ ∈ Ioc s (R / ‖u‖), ⟪gradient E (τ • u), u⟫_ℝ < 0)

/-- Definitional equality for `Papers.«arxiv-2503.12371».HasAnnularFiberSignChange`. -/
theorem hasAnnularFiberSignChange_def (E : H → ℝ) (K : Set H) (r R : ℝ) :
    HasAnnularFiberSignChange E K r R =
      (∀ u ∈ K \ {0}, ∃! s : ℝ, s ∈ Ioo (r / ‖u‖) (R / ‖u‖) ∧
        (∀ τ ∈ Ico (r / ‖u‖) s, 0 < ⟪gradient E (τ • u), u⟫_ℝ) ∧
        (∀ τ ∈ Ioc s (R / ‖u‖), ⟪gradient E (τ • u), u⟫_ℝ < 0)) := rfl

@[simp, grind =]
theorem hasAnnularFiberSignChange_iff {E : H → ℝ} {K : Set H} {r R : ℝ} :
    HasAnnularFiberSignChange E K r R ↔
      ∀ u ∈ K \ {0}, ∃! s : ℝ, s ∈ Ioo (r / ‖u‖) (R / ‖u‖) ∧
        (∀ τ ∈ Ico (r / ‖u‖) s, 0 < ⟪gradient E (τ • u), u⟫_ℝ) ∧
        (∀ τ ∈ Ioc s (R / ‖u‖), ⟪gradient E (τ • u), u⟫_ℝ < 0) := Iff.rfl

private lemma eq_of_annular_sign_change {E : H → ℝ} {u : H} {a b s₁ s₂ : ℝ}
    (hs₁ : s₁ ∈ Ioo a b ∧ (∀ τ ∈ Ico a s₁, 0 < ⟪gradient E (τ • u), u⟫_ℝ) ∧
      (∀ τ ∈ Ioc s₁ b, ⟪gradient E (τ • u), u⟫_ℝ < 0))
    (hs₂ : s₂ ∈ Ioo a b ∧ (∀ τ ∈ Ico a s₂, 0 < ⟪gradient E (τ • u), u⟫_ℝ) ∧
      (∀ τ ∈ Ioc s₂ b, ⟪gradient E (τ • u), u⟫_ℝ < 0)) : s₁ = s₂ := by
  rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
  · linarith [hs₂.2.1 ((s₁ + s₂) / 2) ⟨by linarith [hs₁.1.1], by linarith⟩,
      hs₁.2.2 ((s₁ + s₂) / 2) ⟨by linarith, by linarith [hs₂.1.2]⟩]
  · rfl
  · linarith [hs₁.2.1 ((s₁ + s₂) / 2) ⟨by linarith [hs₂.1.1], by linarith⟩,
      hs₂.2.2 ((s₁ + s₂) / 2) ⟨by linarith, by linarith [hs₁.1.2]⟩]

/-- Existence of a sign-change scale `s ∈ (r / ‖u‖, R / ‖u‖)` for every `u ∈ K \ {0}` automatically
upgrades to unique existence `HasAnnularFiberSignChange E K r R`. -/
theorem HasAnnularFiberSignChange.of_exists {E : H → ℝ} {K : Set H} {r R : ℝ}
    (h : ∀ u ∈ K \ {0}, ∃ s : ℝ, s ∈ Ioo (r / ‖u‖) (R / ‖u‖) ∧
      (∀ τ ∈ Ico (r / ‖u‖) s, 0 < ⟪gradient E (τ • u), u⟫_ℝ) ∧
      (∀ τ ∈ Ioc s (R / ‖u‖), ⟪gradient E (τ • u), u⟫_ℝ < 0)) :
    HasAnnularFiberSignChange E K r R := fun u hu ↦ by
  obtain ⟨s, hs⟩ := h u hu; exact ⟨s, hs, fun _ hs' ↦ eq_of_annular_sign_change hs' hs⟩

/-- The fiber scaling factor `s(u)` on `K \ {0}` selected by `(h1)` (and `0` otherwise). -/
noncomputable def nehariScale (E : H → ℝ) (K : Set H) (r R : ℝ) (u : H) : ℝ := by
  classical
  exact if h : u ∈ K \ {0} ∧ ∃ s : ℝ, s ∈ Ioo (r / ‖u‖) (R / ‖u‖) ∧
      (∀ τ ∈ Ico (r / ‖u‖) s, 0 < ⟪gradient E (τ • u), u⟫_ℝ) ∧
      (∀ τ ∈ Ioc s (R / ‖u‖), ⟪gradient E (τ • u), u⟫_ℝ < 0)
    then h.2.choose else 0

/-- Definitional characterization of `Papers.«arxiv-2503.12371».nehariScale`. -/
theorem nehariScale_def (E : H → ℝ) (K : Set H) (r R : ℝ) (u : H) :
    nehariScale E K r R u =
      @dite ℝ (u ∈ K \ {0} ∧ ∃ s : ℝ, s ∈ Ioo (r / ‖u‖) (R / ‖u‖) ∧
        (∀ τ ∈ Ico (r / ‖u‖) s, 0 < ⟪gradient E (τ • u), u⟫_ℝ) ∧
        (∀ τ ∈ Ioc s (R / ‖u‖), ⟪gradient E (τ • u), u⟫_ℝ < 0))
      (Classical.propDecidable _) (fun h ↦ h.2.choose) (fun _ ↦ 0) := by
  classical simp only [nehariScale]; congr

/-- Specification of `nehariScale E K r R u` under `HasAnnularFiberSignChange E K r R` for
`u ∈ K \ {0}`. -/
theorem nehariScale_spec {E : H → ℝ} {K : Set H} {r R : ℝ}
    (hh1 : HasAnnularFiberSignChange E K r R) {u : H} (hu : u ∈ K \ {0}) :
    nehariScale E K r R u ∈ Ioo (r / ‖u‖) (R / ‖u‖) ∧
      (∀ τ ∈ Ico (r / ‖u‖) (nehariScale E K r R u), 0 < ⟪gradient E (τ • u), u⟫_ℝ) ∧
      (∀ τ ∈ Ioc (nehariScale E K r R u) (R / ‖u‖), ⟪gradient E (τ • u), u⟫_ℝ < 0) := by
  classical
  rw [nehariScale_def]
  split_ifs with hex
  · exact hex.2.choose_spec
  · exact absurd ⟨hu, (hh1 u hu).exists⟩ hex

/-- Uniqueness characterization of `nehariScale E K r R u` from the fiber sign-change property. -/
theorem eq_nehariScale_of_sign_change {E : H → ℝ} {K : Set H} {r R : ℝ}
    (hh1 : HasAnnularFiberSignChange E K r R) {u : H} (hu : u ∈ K \ {0}) {s : ℝ}
    (hs : s ∈ Ioo (r / ‖u‖) (R / ‖u‖) ∧
      (∀ τ ∈ Ico (r / ‖u‖) s, 0 < ⟪gradient E (τ • u), u⟫_ℝ) ∧
      (∀ τ ∈ Ioc s (R / ‖u‖), ⟪gradient E (τ • u), u⟫_ℝ < 0)) :
    s = nehariScale E K r R u := eq_of_annular_sign_change hs (nehariScale_spec hh1 hu)

/-- Under `(h1)`, `nehariScale E K r R u ∈ (r / ‖u‖, R / ‖u‖)` for every `u ∈ K \ {0}`. -/
theorem nehariScale_mem_Ioo {E : H → ℝ} {K : Set H} {r R : ℝ}
    (hh1 : HasAnnularFiberSignChange E K r R) {u : H} (hu : u ∈ K \ {0}) :
    nehariScale E K r R u ∈ Ioo (r / ‖u‖) (R / ‖u‖) := (nehariScale_spec hh1 hu).1

/-- Under `0 < r` and `(h1)`, `0 < nehariScale E K r R u` for every `u ∈ K \ {0}`. -/
theorem nehariScale_pos {E : H → ℝ} {K : Set H} {r R : ℝ} (hr : 0 < r)
    (hh1 : HasAnnularFiberSignChange E K r R) {u : H} (hu : u ∈ K \ {0}) :
    0 < nehariScale E K r R u :=
  (div_pos hr (norm_pos_iff.mpr hu.2)).trans (nehariScale_mem_Ioo hh1 hu).1

/-- For `τ ∈ [r / ‖u‖, nehariScale E K r R u)`, `0 < ⟪gradient E (τ • u), u⟫_ℝ`. -/
theorem pos_inner_gradient_of_lt_nehariScale {E : H → ℝ} {K : Set H} {r R : ℝ}
    (hh1 : HasAnnularFiberSignChange E K r R) {u : H} (hu : u ∈ K \ {0}) {τ : ℝ}
    (hτ₁ : r / ‖u‖ ≤ τ) (hτ₂ : τ < nehariScale E K r R u) :
    0 < ⟪gradient E (τ • u), u⟫_ℝ := (nehariScale_spec hh1 hu).2.1 τ ⟨hτ₁, hτ₂⟩

/-- For `τ ∈ (nehariScale E K r R u, R / ‖u‖]`, `⟪gradient E (τ • u), u⟫_ℝ < 0`. -/
theorem neg_inner_gradient_of_nehariScale_lt {E : H → ℝ} {K : Set H} {r R : ℝ}
    (hh1 : HasAnnularFiberSignChange E K r R) {u : H} (hu : u ∈ K \ {0}) {τ : ℝ}
    (hτ₁ : nehariScale E K r R u < τ) (hτ₂ : τ ≤ R / ‖u‖) :
    ⟪gradient E (τ • u), u⟫_ℝ < 0 := (nehariScale_spec hh1 hu).2.2 τ ⟨hτ₁, hτ₂⟩

/-- When `fderiv ℝ E` is continuous, `⟪gradient E (nehariScale E K r R u • u), u⟫_ℝ = 0` for every
`u ∈ K \ {0}`. -/
theorem inner_gradient_nehariScale_eq_zero {E : H → ℝ} {K : Set H} {r R : ℝ}
    (hE' : Continuous (fderiv ℝ E)) (hh1 : HasAnnularFiberSignChange E K r R) {u : H}
    (hu : u ∈ K \ {0}) : ⟪gradient E (nehariScale E K r R u • u), u⟫_ℝ = 0 := by
  set s := nehariScale E K r R u
  obtain ⟨hs_lt, hs_gt⟩ := nehariScale_mem_Ioo hh1 hu
  have hcont : Continuous (fun τ : ℝ ↦ ⟪gradient E (τ • u), u⟫_ℝ) := by
    simp_rw [inner_gradient_left]
    exact (hE'.comp (continuous_id.smul continuous_const)).clm_apply continuous_const
  have hge : 0 ≤ ⟪gradient E (s • u), u⟫_ℝ := by
    refine ge_of_tendsto (hcont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio s))) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hs_lt)] with τ h1 h2
    exact (pos_inner_gradient_of_lt_nehariScale hh1 hu (le_of_lt h2) h1).le
  have hle : ⟪gradient E (s • u), u⟫_ℝ ≤ 0 := by
    refine le_of_tendsto (hcont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi s))) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hs_gt)] with τ h1 h2
    exact (neg_inner_gradient_of_nehariScale_lt hh1 hu h1 (le_of_lt h2)).le
  exact le_antisymm hle hge

/-- Within `[r / ‖u‖, R / ‖u‖]`, `nehariScale E K r R u` is the unique zero of
`τ ↦ ⟪gradient E (τ • u), u⟫_ℝ`. -/
theorem inner_gradient_eq_zero_iff_eq_nehariScale {E : H → ℝ} {K : Set H} {r R : ℝ}
    (hE' : Continuous (fderiv ℝ E)) (hh1 : HasAnnularFiberSignChange E K r R) {u : H}
    (hu : u ∈ K \ {0}) {τ : ℝ} (hτ : τ ∈ Icc (r / ‖u‖) (R / ‖u‖)) :
    ⟪gradient E (τ • u), u⟫_ℝ = 0 ↔ τ = nehariScale E K r R u := by
  refine ⟨fun hzero ↦ ?_, fun h ↦ h ▸ inner_gradient_nehariScale_eq_zero hE' hh1 hu⟩
  rcases lt_trichotomy τ (nehariScale E K r R u) with hlt | rfl | hgt
  · linarith [pos_inner_gradient_of_lt_nehariScale hh1 hu hτ.1 hlt]
  · rfl
  · linarith [neg_inner_gradient_of_nehariScale_lt hh1 hu hgt hτ.2]

private lemma hasDerivAt_fiber {E : H → ℝ} (hE₁ : Differentiable ℝ E) (u : H) (τ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ E (t • u)) ⟪gradient E (τ • u), u⟫_ℝ τ := by
  have hline : HasDerivAt (fun t : ℝ ↦ t • u) u τ := by simpa using (hasDerivAt_id τ).smul_const u
  have hcomp : HasDerivAt (fun t : ℝ ↦ E (t • u)) (fderiv ℝ E (τ • u) u) τ :=
    HasFDerivAt.comp_hasDerivAt τ (hE₁ (τ • u)).hasFDerivAt hline
  rwa [← inner_gradient_left] at hcomp

/-- The fiber map `α_u(τ) = E (τ • u)` has zero first derivative at `nehariScale E K r R u`. -/
theorem deriv_fiber_nehariScale_eq_zero {E : H → ℝ} {K : Set H} {r R : ℝ}
    (hE₁ : Differentiable ℝ E) (hE' : Continuous (fderiv ℝ E))
    (hh1 : HasAnnularFiberSignChange E K r R) {u : H} (hu : u ∈ K \ {0}) :
    deriv (fun τ : ℝ ↦ E (τ • u)) (nehariScale E K r R u) = 0 := by
  rw [(hasDerivAt_fiber hE₁ u _).deriv]; exact inner_gradient_nehariScale_eq_zero hE' hh1 hu

/-- For twice Fréchet differentiable `E`, the second derivative of the fiber map `τ ↦ E (τ • u)`
at `nehariScale E K r R u` equals `secondDerivForm E (nehariScale E K r R u • u) u u`. -/
theorem deriv_deriv_fiber_nehariScale_eq {E : H → ℝ} {K : Set H} {r R : ℝ}
    (hE₁ : Differentiable ℝ E) (hE₂ : Differentiable ℝ (fderiv ℝ E)) (u : H) :
    deriv (deriv fun τ : ℝ ↦ E (τ • u)) (nehariScale E K r R u) =
      secondDerivForm E (nehariScale E K r R u • u) u u := by
  have hderiv_eq : deriv (fun τ : ℝ ↦ E (τ • u)) = fun τ : ℝ ↦ fderiv ℝ E (τ • u) u := by
    ext τ; rw [(hasDerivAt_fiber hE₁ u τ).deriv, inner_gradient_left]
  rw [hderiv_eq]
  set s := nehariScale E K r R u
  have hline : HasDerivAt (fun t : ℝ ↦ t • u) u s := by simpa using (hasDerivAt_id s).smul_const u
  have hfd : HasDerivAt (fun t : ℝ ↦ fderiv ℝ E (t • u)) (fderiv ℝ (fderiv ℝ E) (s • u) u) s :=
    (hE₂ (s • u)).hasFDerivAt.comp_hasDerivAt s hline
  exact (show HasDerivAt (fun t : ℝ ↦ fderiv ℝ E (t • u) u) (secondDerivForm E (s • u) u u) s by
    simpa [secondDerivForm_apply] using hfd.clm_apply (hasDerivAt_const s u)).deriv

/-- Under `(h1)`, the fiber map `τ ↦ E (τ • u)` has nonpositive second derivative at
`nehariScale E K r R u`. -/
theorem deriv_deriv_fiber_nehariScale_nonpos {E : H → ℝ} {K : Set H} {r R : ℝ}
    (hE₁ : Differentiable ℝ E) (hE₂ : Differentiable ℝ (fderiv ℝ E))
    (hh1 : HasAnnularFiberSignChange E K r R) {u : H} (hu : u ∈ K \ {0}) :
    deriv (deriv fun τ : ℝ ↦ E (τ • u)) (nehariScale E K r R u) ≤ 0 := by
  rw [deriv_deriv_fiber_nehariScale_eq hE₁ hE₂ u]
  set s := nehariScale E K r R u
  have hline : HasDerivAt (fun t : ℝ ↦ t • u) u s := by simpa using (hasDerivAt_id s).smul_const u
  have hfd : HasDerivAt (fun t : ℝ ↦ fderiv ℝ E (t • u)) (fderiv ℝ (fderiv ℝ E) (s • u) u) s :=
    (hE₂ (s • u)).hasFDerivAt.comp_hasDerivAt s hline
  have hg : HasDerivAt (fun t : ℝ ↦ ⟪gradient E (t • u), u⟫_ℝ)
      (secondDerivForm E (s • u) u u) s := by
    simpa only [inner_gradient_left, secondDerivForm_apply, map_zero, add_zero] using
      hfd.clm_apply (hasDerivAt_const s u)
  have hslope := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi s) (by simp)).mp
    hg.hasDerivWithinAt
  have hs_zero : ⟪gradient E (s • u), u⟫_ℝ = 0 :=
    inner_gradient_nehariScale_eq_zero hE₂.continuous hh1 hu
  refine le_of_tendsto hslope ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (nehariScale_mem_Ioo hh1 hu).2)] with τ hτ_gt hτ_lt
  simp only [slope, hs_zero, sub_zero, vsub_eq_sub, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (sub_nonneg.mpr (le_of_lt hτ_gt)))
    (neg_inner_gradient_of_nehariScale_lt hh1 hu hτ_gt (le_of_lt hτ_lt)).le

/-- Positive degree-`-1` homogeneity: `s(k • u) = s(u) / k` for `0 < k` and `u ∈ K \ {0}`. -/
theorem nehariScale_smul {E : H → ℝ} {K : Set H} {r R : ℝ} (hK : IsAlgebraicCone K)
    (hh1 : HasAnnularFiberSignChange E K r R) {k : ℝ} (hk : 0 < k) {u : H} (hu : u ∈ K \ {0}) :
    nehariScale E K r R (k • u) = nehariScale E K r R u / k := by
  have hku : k • u ∈ K \ {0} := hK.smul_mem_diff_zero hk hu
  have hnorm : ‖k • u‖ = ‖u‖ * k := by rw [norm_smul, Real.norm_of_nonneg hk.le, mul_comm]
  have hr_eq : r / ‖k • u‖ = (r / ‖u‖) / k := by rw [hnorm, div_mul_eq_div_div]
  have hR_eq : R / ‖k • u‖ = (R / ‖u‖) / k := by rw [hnorm, div_mul_eq_div_div]
  symm; refine eq_nehariScale_of_sign_change hh1 hku ⟨?_, ?_, ?_⟩
  · rw [hr_eq, hR_eq]; obtain ⟨h1, h2⟩ := nehariScale_mem_Ioo hh1 hu
    exact ⟨div_lt_div_of_pos_right h1 hk, div_lt_div_of_pos_right h2 hk⟩
  · rintro τ ⟨hτ₁, hτ₂⟩; rw [hr_eq] at hτ₁; rw [smul_smul, inner_smul_right]
    exact mul_pos hk (pos_inner_gradient_of_lt_nehariScale hh1 hu
      ((div_le_iff₀ hk).mp hτ₁) ((lt_div_iff₀ hk).mp hτ₂))
  · rintro τ ⟨hτ₁, hτ₂⟩; rw [hR_eq] at hτ₂; rw [smul_smul, inner_smul_right]
    exact mul_neg_of_pos_of_neg hk (neg_inner_gradient_of_nehariScale_lt hh1 hu
      ((div_lt_iff₀ hk).mp hτ₁) ((le_div_iff₀ hk).mp hτ₂))

/-- The conical Nehari shell
`\tilde{\mathcal{N}} = {u ∈ annularCone K r R | ⟪gradient E u, u⟫_ℝ = 0}`. -/
def annularNehariShell (E : H → ℝ) (K : Set H) (r R : ℝ) : Set H :=
  {u ∈ annularCone K r R | ⟪gradient E u, u⟫_ℝ = 0}

/-- Definitional equality for `Papers.«arxiv-2503.12371».annularNehariShell`. -/
theorem annularNehariShell_def (E : H → ℝ) (K : Set H) (r R : ℝ) :
    annularNehariShell E K r R = {u ∈ annularCone K r R | ⟪gradient E u, u⟫_ℝ = 0} := rfl

@[simp, grind =]
theorem mem_annularNehariShell_iff {E : H → ℝ} {K : Set H} {r R : ℝ} {u : H} :
    u ∈ annularNehariShell E K r R ↔ u ∈ annularCone K r R ∧ ⟪gradient E u, u⟫_ℝ = 0 := Iff.rfl

/-- The radially projected annular Nehari manifold
`\mathcal{N} = {nehariScale E K r R u • u | u ∈ K \ {0}}`. -/
def annularNehariManifold (E : H → ℝ) (K : Set H) (r R : ℝ) : Set H :=
  {w : H | ∃ u ∈ K \ {0}, nehariScale E K r R u • u = w}

/-- Definitional equality for `Papers.«arxiv-2503.12371».annularNehariManifold`. -/
theorem annularNehariManifold_def (E : H → ℝ) (K : Set H) (r R : ℝ) :
    annularNehariManifold E K r R = {w : H | ∃ u ∈ K \ {0}, nehariScale E K r R u • u = w} := rfl

@[simp, grind =]
theorem mem_annularNehariManifold_iff {E : H → ℝ} {K : Set H} {r R : ℝ} {w : H} :
    w ∈ annularNehariManifold E K r R ↔ ∃ u ∈ K \ {0}, nehariScale E K r R u • u = w := Iff.rfl

/-- Every element of `annularNehariManifold E K r R` has `nehariScale` equal to `1`. -/
theorem nehariScale_eq_one_of_mem {E : H → ℝ} {K : Set H} {r R : ℝ} (hK : IsAlgebraicCone K)
    (hr : 0 < r) (hh1 : HasAnnularFiberSignChange E K r R) {w : H}
    (hw : w ∈ annularNehariManifold E K r R) : nehariScale E K r R w = 1 := by
  obtain ⟨u, hu, rfl⟩ := hw; have hs := nehariScale_pos hr hh1 hu
  rw [nehariScale_smul hK hh1 hs hu, div_self hs.ne']

/-- Every element `u ∈ annularNehariManifold E K r R` satisfies `r < ‖u‖ ∧ ‖u‖ < R`. -/
theorem norm_mem_Ioo_of_mem_annularNehariManifold {E : H → ℝ} {K : Set H} {r R : ℝ} (hr : 0 < r)
    (hh1 : HasAnnularFiberSignChange E K r R) {u : H}
    (hu : u ∈ annularNehariManifold E K r R) : r < ‖u‖ ∧ ‖u‖ < R := by
  obtain ⟨v, hv, rfl⟩ := hu
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv.2
  obtain ⟨h1, h2⟩ := nehariScale_mem_Ioo hh1 hv
  rw [norm_smul, Real.norm_of_nonneg (nehariScale_pos hr hh1 hv).le]
  exact ⟨(div_lt_iff₀ hv_pos).mp h1, (lt_div_iff₀ hv_pos).mp h2⟩

/-- Every element of `annularNehariManifold E K r R` lies in `K \ {0}`. -/
theorem mem_diff_zero_of_mem_annularNehariManifold {E : H → ℝ} {K : Set H} {r R : ℝ}
    (hK : IsAlgebraicCone K) (hr : 0 < r) (hh1 : HasAnnularFiberSignChange E K r R) {u : H}
    (hu : u ∈ annularNehariManifold E K r R) : u ∈ K \ {0} := by
  obtain ⟨v, hv, rfl⟩ := hu; exact hK.smul_mem_diff_zero (nehariScale_pos hr hh1 hv) hv

/-- Identity between the radially projected Nehari manifold `\mathcal{N}` and the conical shell
`\tilde{\mathcal{N}}`. -/
theorem annularNehariManifold_eq_shell {E : H → ℝ} {K : Set H} {r R : ℝ}
    (hK : IsAlgebraicCone K) (hr : 0 < r) (hE' : Continuous (fderiv ℝ E))
    (hh1 : HasAnnularFiberSignChange E K r R) :
    annularNehariManifold E K r R = annularNehariShell E K r R := by
  ext w; refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := norm_mem_Ioo_of_mem_annularNehariManifold hr hh1 hw
    refine ⟨⟨mem_diff_zero_of_mem_annularNehariManifold hK hr hh1 hw, h1.le, h2.le⟩, ?_⟩
    obtain ⟨u, hu, rfl⟩ := hw
    rw [inner_smul_right, inner_gradient_nehariScale_eq_zero hE' hh1 hu, mul_zero]
  · obtain ⟨⟨hwK, h1, h2⟩, hgrad⟩ := hw
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hwK.2
    have hmem : (1 : ℝ) ∈ Icc (r / ‖w‖) (R / ‖w‖) :=
      ⟨(div_le_one hw_pos).mpr h1, (one_le_div hw_pos).mpr h2⟩
    have hs1 : (1 : ℝ) = nehariScale E K r R w :=
      (inner_gradient_eq_zero_iff_eq_nehariScale hE' hh1 hwK hmem).mp (by simpa using hgrad)
    exact ⟨w, hwK, by rw [← hs1, one_smul]⟩

/-- For any algebraic cone `K`, `annularNehariManifold E K r R` is nonempty. -/
theorem nonempty_annularNehariManifold {E : H → ℝ} {K : Set H} {r R : ℝ}
    (hK : IsAlgebraicCone K) : (annularNehariManifold E K r R).Nonempty :=
  let ⟨u, hu⟩ := hK.1; ⟨nehariScale E K r R u • u, u, hu, rfl⟩

/-- Under `0 < r` and `(h1)`, `annularNehariManifold E K r R` is metric-bounded in `H`. -/
theorem isBounded_annularNehariManifold {E : H → ℝ} {K : Set H} {r R : ℝ} (hr : 0 < r)
    (hh1 : HasAnnularFiberSignChange E K r R) :
    Bornology.IsBounded (annularNehariManifold E K r R) :=
  Metric.isBounded_closedBall (x := (0 : H)) (r := R) |>.subset fun _ hu ↦ by
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      (norm_mem_Ioo_of_mem_annularNehariManifold hr hh1 hu).2.le

/-- When `K` is a closed nondegenerate cone, `0 < r`, `fderiv ℝ E` is continuous, and `(h1)` holds,
`annularNehariManifold E K r R` is closed in `H`. -/
theorem isClosed_annularNehariManifold {E : H → ℝ} {K : Set H} {r R : ℝ}
    (hK : IsNondegenerateCone K) (hr : 0 < r) (hE' : Continuous (fderiv ℝ E))
    (hh1 : HasAnnularFiberSignChange E K r R) :
    IsClosed (annularNehariManifold E K r R) := by
  rw [annularNehariManifold_eq_shell hK.isAlgebraicCone hr hE' hh1]
  have hcont : Continuous (fun u : H ↦ ⟪gradient E u, u⟫_ℝ) := by
    simp_rw [inner_gradient_left]; exact hE'.clm_apply continuous_id
  exact (isClosed_annularCone hK.isClosed hr).inter (isClosed_singleton.preimage hcont)

end FiberSignChange

/-! ### Right directional differentiability of the fiber scale `s(u + t • v)` -/

section FiberScaleDeriv

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma tendsto_nehariScale_nhdsGE_zero {E : H → ℝ} {K : Set H} {r R : ℝ}
    (hr : 0 < r) (hK : IsAlgebraicCone K) (hE' : Continuous (fderiv ℝ E))
    (hh1 : HasAnnularFiberSignChange E K r R) {u v : H}
    (hu : u ∈ annularNehariManifold E K r R) {ε : ℝ} (hε : 0 < ε)
    (huv : ∀ t ∈ Icc 0 ε, u + t • v ∈ K) :
    Tendsto (fun t : ℝ ↦ nehariScale E K r R (u + t • v)) (𝓝[≥] 0) (𝓝 1) := by
  have huK : u ∈ K \ {0} := mem_diff_zero_of_mem_annularNehariManifold hK hr hh1 hu
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr huK.2
  have hsu : nehariScale E K r R u = 1 := nehariScale_eq_one_of_mem hK hr hh1 hu
  obtain ⟨hr_lt, hR_gt⟩ : r / ‖u‖ < 1 ∧ 1 < R / ‖u‖ := hsu ▸ nehariScale_mem_Ioo hh1 huK
  have hline : Continuous (fun t : ℝ ↦ u + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hev_K0 : ∀ᶠ t in 𝓝[≥] (0 : ℝ), u + t • v ∈ K \ {0} := by
    have h0 : 0 < ‖u + (0 : ℝ) • v‖ := by simpa using hu_pos
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hε),
      nhdsWithin_le_nhds ((continuous_norm.comp hline).continuousAt.eventually
        (Ioi_mem_nhds h0))] with t ht0 htε hpos
    exact ⟨huv t ⟨ht0, htε.le⟩, norm_pos_iff.mp hpos⟩
  have hr_cont : ContinuousAt (fun t : ℝ ↦ r / ‖u + t • v‖) 0 :=
    continuousAt_const.div (continuous_norm.comp hline).continuousAt (by simpa using hu_pos.ne')
  have hR_cont : ContinuousAt (fun t : ℝ ↦ R / ‖u + t • v‖) 0 :=
    continuousAt_const.div (continuous_norm.comp hline).continuousAt (by simpa using hu_pos.ne')
  have hg_cont (c : ℝ) : Continuous (fun t : ℝ ↦ ⟪gradient E (c • (u + t • v)), u + t • v⟫_ℝ) := by
    simp_rw [inner_gradient_left]
    exact (hE'.comp (continuous_const.smul hline)).clm_apply hline
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · set a' := max a ((r / ‖u‖ + 1) / 2)
    have ha'_gt : r / ‖u‖ < a' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have ha'_lt1 : a' < 1 := max_lt ha (by linarith)
    have hpos0 := pos_inner_gradient_of_lt_nehariScale hh1 huK ha'_gt.le (hsu.symm ▸ ha'_lt1)
    filter_upwards [hev_K0,
      nhdsWithin_le_nhds
        ((hg_cont a').continuousAt.eventually (Ioi_mem_nhds (by simpa using hpos0))),
      nhdsWithin_le_nhds (hr_cont.eventually (Iio_mem_nhds (by simpa using ha'_gt))),
      nhdsWithin_le_nhds (hR_cont.eventually
        (Ioi_mem_nhds (by simpa using ha'_lt1.trans hR_gt)))] with t htK htg _ htR
    refine (show a ≤ a' from le_max_left _ _).trans_lt ?_
    by_contra! hle; rcases hle.eq_or_lt with heq | hlt
    · have h0 := inner_gradient_nehariScale_eq_zero hE' hh1 htK; rw [heq] at h0; linarith
    · linarith [neg_inner_gradient_of_nehariScale_lt hh1 htK hlt htR.le]
  · set b' := min b ((1 + R / ‖u‖) / 2)
    have hb'_gt1 : 1 < b' := lt_min hb (by linarith)
    have hb'_lt : b' < R / ‖u‖ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hneg0 := neg_inner_gradient_of_nehariScale_lt hh1 huK (hsu.symm ▸ hb'_gt1) hb'_lt.le
    filter_upwards [hev_K0,
      nhdsWithin_le_nhds
        ((hg_cont b').continuousAt.eventually (Iio_mem_nhds (by simpa using hneg0))),
      nhdsWithin_le_nhds (hr_cont.eventually (Iio_mem_nhds (by simpa using hr_lt.trans hb'_gt1))),
      nhdsWithin_le_nhds (hR_cont.eventually (Ioi_mem_nhds (by simpa using hb'_lt)))]
      with t htK htg htr _
    refine (?_ : nehariScale E K r R (u + t • v) < b').trans_le (show b' ≤ b from min_le_left _ _)
    by_contra! hge; rcases hge.eq_or_lt with heq | hgt
    · have h0 := inner_gradient_nehariScale_eq_zero hE' hh1 htK; rw [← heq] at h0; linarith
    · linarith [pos_inner_gradient_of_lt_nehariScale hh1 htK htr.le hgt]

/-- Right directional differentiability of the fiber scale `t ↦ nehariScale E K r R (u + t • v)` at
`t = 0` for `u ∈ annularNehariManifold E K r R`, assuming only that `fderiv ℝ E` is Fréchet
differentiable (without `C²` continuity of the second derivative). -/
theorem hasDerivWithinAt_nehariScale_Ici {E : H → ℝ} {K : Set H} {r R : ℝ}
    (hr : 0 < r) (hK : IsAlgebraicCone K) (hE₂ : Differentiable ℝ (fderiv ℝ E))
    (hh1 : HasAnnularFiberSignChange E K r R)
    (hh4 : ∃ C₂ > (0 : ℝ), ∀ w ∈ annularNehariManifold E K r R, C₂ ≤ |secondDerivForm E w w w|)
    {u v : H} (hu : u ∈ annularNehariManifold E K r R) {ε : ℝ} (hε : 0 < ε)
    (huv : ∀ t ∈ Icc 0 ε, u + t • v ∈ K) :
    HasDerivWithinAt (fun t : ℝ ↦ nehariScale E K r R (u + t • v))
      (-(secondDerivForm E u u v + ⟪gradient E u, v⟫_ℝ) / secondDerivForm E u u u)
      (Ici 0) 0 := by
  set σ : ℝ → ℝ := fun t ↦ nehariScale E K r R (u + t • v)
  set Δ : ℝ → ℝ := fun t ↦ σ t - 1
  set B : H →L[ℝ] H →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ E) u
  set A : ℝ := secondDerivForm E u u u
  set L : ℝ := -(secondDerivForm E u u v + ⟪gradient E u, v⟫_ℝ) / A
  have hsu : nehariScale E K r R u = 1 := nehariScale_eq_one_of_mem hK hr hh1 hu
  have hσ0 : σ 0 = 1 := by simp [σ, hsu]
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := hh4
  have hA_pos : 0 < |A| := hC₂_pos.trans_le (hC₂ u hu)
  have hA_ne : A ≠ 0 := abs_pos.mp hA_pos
  have huK : u ∈ K \ {0} := mem_diff_zero_of_mem_annularNehariManifold hK hr hh1 hu
  have hfu0 : fderiv ℝ E u u = 0 := by
    rw [← inner_gradient_left]
    have h0 := inner_gradient_nehariScale_eq_zero hE₂.continuous hh1 huK
    rwa [hsu, one_smul] at h0
  have hσ_lim : Tendsto σ (𝓝[>] 0) (𝓝 1) :=
    (tendsto_nehariScale_nhdsGE_zero hr hK hE₂.continuous hh1 hu hε huv).mono_left
      (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  set w : ℝ → H := fun t ↦ σ t • (u + t • v) - u
  have hw_eq (t : ℝ) : w t = Δ t • u + (σ t * t) • v := by
    simp only [w, Δ, smul_add, sub_smul, one_smul, smul_smul]; abel
  have hw_lim : Tendsto w (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ Δ t • u) (𝓝[>] 0) (𝓝 0) := by
      simpa [Δ] using (hσ_lim.sub_const 1).smul_const u
    have h2 : Tendsto (fun t : ℝ ↦ (σ t * t) • v) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hσ_lim.mul (tendsto_id.mono_left nhdsWithin_le_nhds)).smul_const v
    exact (show Tendsto (fun t : ℝ ↦ Δ t • u + (σ t * t) • v) (𝓝[>] 0) (𝓝 0) by
      simpa using h1.add h2).congr fun t ↦ (hw_eq t).symm
  set R₁ : H → H →L[ℝ] ℝ := fun h ↦ fderiv ℝ E (u + h) - fderiv ℝ E u - B h
  have hR₁_o : R₁ =o[𝓝 0] id := hasFDerivAt_iff_isLittleO_nhds_zero.mp (hE₂ u).hasFDerivAt
  have hev_K0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), u + t • v ∈ K \ {0} := by
    have hu_pos : 0 < ‖u + (0 : ℝ) • v‖ := by simpa using norm_pos_iff.mpr huK.2
    have hline : Continuous (fun t : ℝ ↦ u + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hε),
      nhdsWithin_le_nhds ((continuous_norm.comp hline).continuousAt.eventually
        (Ioi_mem_nhds hu_pos))] with t ht0 htε hpos
    exact ⟨huv t ⟨ht0.le, htε.le⟩, norm_pos_iff.mp hpos⟩
  set q : ℝ → ℝ := fun t ↦ -(⟪gradient E u, v⟫_ℝ + σ t * secondDerivForm E u u v +
    σ t * t * B v v)
  have hLA : L * A = -(secondDerivForm E u u v + ⟪gradient E u, v⟫_ℝ) := div_mul_cancel₀ _ hA_ne
  have hq_lim : Tendsto q (𝓝[>] 0) (𝓝 (L * A)) := by
    have h1 := hσ_lim.mul_const (secondDerivForm E u u v)
    have h2 : Tendsto (fun t : ℝ ↦ σ t * t * B v v) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hσ_lim.mul (tendsto_id.mono_left nhdsWithin_le_nhds)).mul_const (B v v)
    simpa [q, hLA, add_comm] using
      (((tendsto_const_nhds (x := ⟪gradient E u, v⟫_ℝ)).add h1).add h2).neg
  have hident : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ((Δ t / t) - L) * (A + t * B u v) =
        (q t - L * A) - L * (t * B u v) - t⁻¹ * R₁ (w t) (u + t • v) := by
    filter_upwards [self_mem_nhdsWithin, hev_K0] with t ht_pos htK
    change 0 < t at ht_pos
    have hzero : fderiv ℝ E (u + w t) (u + t • v) = 0 := by
      rw [add_sub_cancel u _, ← inner_gradient_left]
      exact inner_gradient_nehariScale_eq_zero hE₂.continuous hh1 htK
    have hexp : fderiv ℝ E (u + w t) (u + t • v) =
        fderiv ℝ E u (u + t • v) + B (w t) (u + t • v) + R₁ (w t) (u + t • v) := by
      simp only [R₁, _root_.sub_apply]; ring
    have hterm1 : fderiv ℝ E u (u + t • v) = t * ⟪gradient E u, v⟫_ℝ := by
      rw [map_add, map_smul, hfu0, zero_add, smul_eq_mul, inner_gradient_left]
    have hBw : B (w t) = Δ t • B u + (σ t * t) • B v := by rw [hw_eq t, map_add, map_smul, map_smul]
    have hterm2 : B (w t) (u + t • v) =
        Δ t * (A + t * B u v) + σ t * t * secondDerivForm E u u v + σ t * t ^ 2 * B v v := by
      rw [hBw, _root_.add_apply, _root_.smul_apply, _root_.smul_apply, map_add, map_add,
        map_smul, map_smul]
      simp only [smul_eq_mul, A, B, secondDerivForm_apply]; ring
    have hlin : Δ t * (A + t * B u v) = t * q t - R₁ (w t) (u + t • v) := by
      simp only [q]; linarith
    have ht_ne : t ≠ 0 := ht_pos.ne'
    have hdiv : t⁻¹ * (Δ t * (A + t * B u v)) = t⁻¹ * (t * q t - R₁ (w t) (u + t • v)) :=
      congrArg (fun x ↦ t⁻¹ * x) hlin
    field_simp [ht_ne] at hdiv ⊢; linarith
  have hD_lim : Tendsto (fun t : ℝ ↦ (Δ t / t) - L) (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro δ hδ
    set C_u : ℝ := ‖u‖ + 1
    set C_v : ℝ := ‖u‖ * |L| + 2 * ‖v‖ + 1
    have hCu : 0 < C_u := by positivity
    have hCv : 0 < C_v := by positivity
    have hAd8 : 0 < |A| * δ / 8 := by positivity
    set η : ℝ := min (|A| / (4 * C_u ^ 2)) (|A| * δ / (8 * C_u * C_v))
    have hη : 0 < η := lt_min (by positivity) (by positivity)
    have hcont_tB : Continuous (fun t : ℝ ↦ t * B u v) := continuous_id.mul continuous_const
    have hev_σ2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), |σ t| ≤ 2 := by
      filter_upwards [hσ_lim.eventually (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1)
        (by norm_num : (1 : ℝ) < 2))] with t ht using abs_le.mpr ⟨by linarith [ht.1], ht.2.le⟩
    have hev_uv : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖u + t • v‖ ≤ C_u := by
      have hc : Continuous (fun t : ℝ ↦ ‖u + t • v‖) :=
        continuous_norm.comp (continuous_const.add (continuous_id.smul continuous_const))
      filter_upwards [nhdsWithin_le_nhds (hc.continuousAt.eventually
        (Iio_mem_nhds (by simp [C_u] : ‖u + (0 : ℝ) • v‖ < C_u)))] with t ht using ht.le
    have hev_q : ∀ᶠ t in 𝓝[>] (0 : ℝ), |q t - L * A| < |A| * δ / 8 := by
      filter_upwards [Metric.tendsto_nhds.mp hq_lim (|A| * δ / 8) hAd8] with t ht
      simpa only [Real.dist_eq] using ht
    have hev_tB1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), |t * B u v| ≤ |A| / 4 := by
      filter_upwards [nhdsWithin_le_nhds ((continuous_abs.comp hcont_tB).continuousAt.eventually
        (Iio_mem_nhds (by simp [hA_pos] : |(0 : ℝ) * B u v| < |A| / 4)))] with t ht using ht.le
    have hev_tB2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), |L * (t * B u v)| < |A| * δ / 8 := by
      have hc : Continuous (fun t : ℝ ↦ |L * (t * B u v)|) :=
        continuous_abs.comp (continuous_const.mul hcont_tB)
      filter_upwards [nhdsWithin_le_nhds (hc.continuousAt.eventually
        (Iio_mem_nhds (by simp [hAd8] : |L * ((0 : ℝ) * B u v)| < |A| * δ / 8)))] with t ht using ht
    filter_upwards [self_mem_nhdsWithin, hident, hev_σ2, hev_uv, hev_q, hev_tB1, hev_tB2,
      hw_lim.eventually (hR₁_o.bound hη)] with t ht_pos hid hσ2 huv_n hq_d htB1 htB2 hR₁_η
    change 0 < t at ht_pos
    set D : ℝ := (Δ t / t) - L
    rw [Real.dist_eq, sub_zero]
    have hΔ_abs : |Δ t| ≤ t * (|L| + |D|) := by
      have heq : Δ t = t * (L + D) := by simp only [D]; field_simp [ht_pos.ne']; ring
      rw [heq, abs_mul, abs_of_pos ht_pos]
      exact mul_le_mul_of_nonneg_left (abs_add_le L D) ht_pos.le
    have hw_t : ‖w t‖ ≤ t * (C_u * |D| + C_v) := by
      rw [hw_eq t]
      calc
        ‖Δ t • u + (σ t * t) • v‖ ≤ ‖Δ t • u‖ + ‖(σ t * t) • v‖ := norm_add_le _ _
        _ = |Δ t| * ‖u‖ + |σ t| * t * ‖v‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
              abs_of_pos ht_pos]
        _ ≤ (t * (|L| + |D|)) * ‖u‖ + 2 * t * ‖v‖ := by gcongr
        _ ≤ t * (C_u * |D| + C_v) := by simp only [C_u, C_v]; nlinarith [abs_nonneg D, ht_pos]
    have hR₁_bound : |t⁻¹ * R₁ (w t) (u + t • v)| ≤ (|A| / 4) * |D| + |A| * δ / 8 := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr ht_pos)]
      have hop : ‖R₁ (w t)‖ ≤ η * (t * (C_u * |D| + C_v)) :=
        hR₁_η.trans (mul_le_mul_of_nonneg_left hw_t hη.le)
      have happ : |R₁ (w t) (u + t • v)| ≤ (η * (t * (C_u * |D| + C_v))) * C_u :=
        ((Real.norm_eq_abs _ ▸ (R₁ (w t)).le_opNorm (u + t • v))).trans
          (mul_le_mul hop huv_n (norm_nonneg _) (by positivity))
      have hdiv : t⁻¹ * |R₁ (w t) (u + t • v)| ≤ (η * C_u ^ 2) * |D| + η * C_u * C_v := by
        calc t⁻¹ * |R₁ (w t) (u + t • v)| ≤ t⁻¹ * ((η * (t * (C_u * |D| + C_v))) * C_u) :=
              mul_le_mul_of_nonneg_left happ (inv_nonneg.mpr ht_pos.le)
          _ = (η * C_u ^ 2) * |D| + η * C_u * C_v := by field_simp [ht_pos.ne']
      have hη1 : η * C_u ^ 2 ≤ |A| / 4 := by
        calc η * C_u ^ 2 ≤ (|A| / (4 * C_u ^ 2)) * C_u ^ 2 :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
          _ = |A| / 4 := by field_simp [hCu.ne']
      have hη2 : η * C_u * C_v ≤ |A| * δ / 8 := by
        calc η * C_u * C_v ≤ (|A| * δ / (8 * C_u * C_v)) * C_u * C_v :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (min_le_right _ _) hCu.le) hCv.le
          _ = |A| * δ / 8 := by field_simp [hCu.ne', hCv.ne']
      exact hdiv.trans (add_le_add (mul_le_mul_of_nonneg_right hη1 (abs_nonneg D)) hη2)
    have hlhs : (3 * |A| / 4) * |D| ≤ |D * (A + t * B u v)| := by
      rw [abs_mul, mul_comm |D|]
      have htri : |A| - |t * B u v| ≤ |A + t * B u v| := by
        simpa using abs_sub_abs_le_abs_sub A (-(t * B u v))
      have hA34 : 3 * |A| / 4 ≤ |A + t * B u v| := by linarith [htri, htB1]
      exact mul_le_mul_of_nonneg_right hA34 (abs_nonneg D)
    have hrhs : |D * (A + t * B u v)| < (|A| / 4) * |D| + 3 * |A| * δ / 8 := by
      rw [hid]
      have htri1 := abs_add_le ((q t - L * A) - L * (t * B u v)) (-(t⁻¹ * R₁ (w t) (u + t • v)))
      have htri2 := abs_add_le (q t - L * A) (-(L * (t * B u v)))
      rw [abs_neg, ← sub_eq_add_neg] at htri1 htri2
      linarith
    exact lt_of_mul_lt_mul_left (show (|A| / 2) * |D| < (|A| / 2) * δ by linarith) (by positivity)
  have hslope_lim : Tendsto (fun t : ℝ ↦ t⁻¹ * (σ t - σ 0)) (𝓝[>] 0) (𝓝 L) := by
    have hadd := hD_lim.add_const L; rw [zero_add] at hadd
    exact hadd.congr fun t ↦ by simp only [hσ0, Δ, sub_add_cancel, div_eq_inv_mul]
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hdiff_eq : Ici (0 : ℝ) \ {0} = Ioi 0 := by
    ext t; simp only [Set.mem_sdiff, mem_Ici, mem_singleton_iff, mem_Ioi]
    exact ⟨fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne h1 (Ne.symm h2), fun h ↦ ⟨h.le, h.ne'⟩⟩
  rw [hdiff_eq]
  exact hslope_lim.congr fun t ↦ by simp [slope]

/-- Difference-quotient formulation of `hasDerivWithinAt_nehariScale_Ici`: as `t ↘ 0`,
`(nehariScale E K r R (u + t • v) - nehariScale E K r R u) / t` converges to
`-(secondDerivForm E u u v + ⟪gradient E u, v⟫_ℝ) / secondDerivForm E u u u`. -/
theorem tendsto_nehariScale_slope_nhdsGT_zero {E : H → ℝ} {K : Set H} {r R : ℝ}
    (hr : 0 < r) (hK : IsAlgebraicCone K) (hE₂ : Differentiable ℝ (fderiv ℝ E))
    (hh1 : HasAnnularFiberSignChange E K r R)
    (hh4 : ∃ C₂ > (0 : ℝ), ∀ w ∈ annularNehariManifold E K r R, C₂ ≤ |secondDerivForm E w w w|)
    {u v : H} (hu : u ∈ annularNehariManifold E K r R) {ε : ℝ} (hε : 0 < ε)
    (huv : ∀ t ∈ Icc 0 ε, u + t • v ∈ K) :
    Tendsto (fun t : ℝ ↦ (nehariScale E K r R (u + t • v) - nehariScale E K r R u) / t)
      (𝓝[>] 0)
      (𝓝 (-(secondDerivForm E u u v + ⟪gradient E u, v⟫_ℝ) / secondDerivForm E u u u)) := by
  have hd := (hasDerivWithinAt_nehariScale_Ici hr hK hE₂ hh1 hh4 hu hε huv).mono
    Ioi_subset_Ici_self
  exact ((hasDerivWithinAt_iff_tendsto_slope' (s := Ioi 0) (by simp)).mp hd).congr fun t ↦ by
    simp [slope, div_eq_inv_mul]

end FiberScaleDeriv

/-! ### Palais–Smale localization, ground-state critical points, and shell multiplicity -/

section MainLocalization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma exists_ekeland_step_annularNehariManifold {E : H → ℝ} {K : Set H} {r R C₁ C₂ ε : ℝ}
    (hr : 0 < r) (hR_pos : 0 < R) (hK : IsNondegenerateCone K)
    (hE₁ : Differentiable ℝ E) (hE₂ : Differentiable ℝ (fderiv ℝ E))
    (hN_inv : MapsTo (fixedPointOp E) K K)
    (hh1 : HasAnnularFiberSignChange E K r R)
    (hh2 : BddBelow (E '' annularNehariManifold E K r R))
    (hC₁_pos : 0 < C₁)
    (hC₁ : ∀ u ∈ annularNehariManifold E K r R,
      ∀ w₁ w₂ : H, ‖w₁‖ = 1 → ‖w₂‖ = 1 → |secondDerivForm E u w₁ w₂| ≤ C₁)
    (hC₂_pos : 0 < C₂)
    (hC₂ : ∀ u ∈ annularNehariManifold E K r R, C₂ ≤ |secondDerivForm E u u u|) (hε : 0 < ε) :
    ∃ un ∈ annularNehariManifold E K r R,
      sInf (E '' annularNehariManifold E K r R) ≤ E un ∧
      E un ≤ sInf (E '' annularNehariManifold E K r R) + ε ∧
      ‖gradient E un‖ ≤ ε * ((C₁ * R ^ 2 / C₂ + 1) + (R / C₂) * ‖gradient E un‖) := by
  set M_set := annularNehariManifold E K r R
  have hM_closed : IsClosed M_set := isClosed_annularNehariManifold hK hr hE₂.continuous hh1
  have hM_ne : M_set.Nonempty := nonempty_annularNehariManifold hK.isAlgebraicCone
  have hE_lsc : LowerSemicontinuousOn E M_set :=
    hE₁.continuous.lowerSemicontinuous.lowerSemicontinuousOn M_set
  obtain ⟨x₀, hx₀, -⟩ := TauCeti.exists_isApproxMinOn hM_ne hh2 hε
  obtain ⟨un, hun_mem, hun_le, -, hun_ek⟩ :=
    TauCeti.ekeland_on_isClosed hM_closed hE_lsc hh2 hε one_pos hx₀.1 hx₀.2
  have hun_inf : sInf (E '' M_set) ≤ E un := csInf_le hh2 (mem_image_of_mem E hun_mem)
  have hun_up : E un ≤ sInf (E '' M_set) + ε := by
    linarith [hx₀.2, show 0 ≤ (ε / 1) * dist un x₀ by positivity]
  refine ⟨un, hun_mem, hun_inf, hun_up, ?_⟩
  have hun_shell : un ∈ annularNehariShell E K r R := by
    rwa [← annularNehariManifold_eq_shell hK.isAlgebraicCone hr hE₂.continuous hh1]
  have hun_ortho : ⟪gradient E un, un⟫_ℝ = 0 := hun_shell.2
  have hun_K : un ∈ K := hun_shell.1.1.1
  obtain ⟨hun_gt_r, hun_lt_R⟩ := norm_mem_Ioo_of_mem_annularNehariManifold hr hh1 hun_mem
  set φ : ℝ → H := fun t ↦ un + t • (-gradient E un)
  have hφ_mem_K : ∀ t ∈ Icc (0 : ℝ) 1, φ t ∈ K := by
    rintro t ⟨ht0, ht1⟩
    have heq : φ t = (1 - t) • un + t • fixedPointOp E un := by
      simp only [φ, fixedPointOp_apply, smul_neg, smul_sub, sub_smul, one_smul]; abel
    exact heq ▸ hK.isAlgebraicCone.add_mem (hK.isAlgebraicCone.smul_mem (by linarith) hun_K)
      (hK.isAlgebraicCone.smul_mem ht0 (hN_inv hun_K))
  have hφ_ne_zero : ∀ t : ℝ, φ t ≠ 0 := by
    intro t hzero
    have hinner : ⟪φ t, un⟫_ℝ = ‖un‖ ^ 2 := by
      simp only [φ]
      rw [inner_add_left, inner_smul_left, inner_neg_left, hun_ortho, RCLike.conj_to_real,
        neg_zero, mul_zero, add_zero, real_inner_self_eq_norm_sq]
    rw [hzero, inner_zero_left] at hinner
    nlinarith [hr.trans hun_gt_r]
  set ψ : ℝ → H := fun t ↦ nehariScale E K r R (φ t) • φ t
  have hφ0 : φ 0 = un := by simp [φ]
  have hs_un : nehariScale E K r R un = 1 :=
    nehariScale_eq_one_of_mem hK.isAlgebraicCone hr hh1 hun_mem
  have hψ0 : ψ 0 = un := by simp [ψ, hφ0, hs_un]
  set zn : ℝ := -(secondDerivForm E un un (-gradient E un) +
      ⟪gradient E un, -gradient E un⟫_ℝ) / secondDerivForm E un un un
  have hs_deriv : HasDerivWithinAt (fun t : ℝ ↦ nehariScale E K r R (φ t)) zn (Ici 0) 0 :=
    hasDerivWithinAt_nehariScale_Ici hr hK.isAlgebraicCone hE₂ hh1 ⟨C₂, hC₂_pos, hC₂⟩ hun_mem
      one_pos hφ_mem_K
  have hφ_deriv : HasDerivWithinAt φ (-gradient E un) (Ici 0) 0 := by
    simpa [φ] using (((hasDerivAt_id (0 : ℝ)).smul_const (-gradient E un)).const_add
      un).hasDerivWithinAt
  have hψ_deriv : HasDerivWithinAt ψ (zn • un - gradient E un) (Ici 0) 0 := by
    have heq_der : nehariScale E K r R (φ 0) • (-gradient E un) + zn • φ 0 =
        zn • un - gradient E un := by rw [hφ0, hs_un, one_smul, add_comm, sub_eq_add_neg]
    exact heq_der ▸ hs_deriv.smul hφ_deriv
  have hEψ_deriv : HasDerivWithinAt (fun t : ℝ ↦ E (ψ t)) (-‖gradient E un‖ ^ 2) (Ici 0) 0 := by
    have hval : fderiv ℝ E (ψ 0) (zn • un - gradient E un) = -‖gradient E un‖ ^ 2 := by
      rw [hψ0, ← inner_gradient_left, inner_sub_right, inner_smul_right, hun_ortho, mul_zero,
        zero_sub, real_inner_self_eq_norm_sq]
    exact hval ▸ (hE₁ (ψ 0)).hasFDerivAt.comp_hasDerivWithinAt 0 hψ_deriv
  have hlhs_lim : Tendsto (fun t : ℝ ↦ t⁻¹ * (E (ψ 0) - E (ψ t))) (𝓝[>] 0)
      (𝓝 (‖gradient E un‖ ^ 2)) := by
    have hsl := ((hasDerivWithinAt_iff_tendsto_slope' (s := Ioi 0) (by simp)).mp
      (hEψ_deriv.mono Ioi_subset_Ici_self)).neg
    rw [neg_neg] at hsl
    exact hsl.congr fun t ↦ by simp only [slope, sub_zero, vsub_eq_sub, smul_eq_mul]; ring
  have hrhs_lim : Tendsto (fun t : ℝ ↦ ε * ‖t⁻¹ • (ψ t - ψ 0)‖) (𝓝[>] 0)
      (𝓝 (ε * ‖zn • un - gradient E un‖)) := by
    have hsl := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi 0) (by simp)).mp
      (hψ_deriv.mono Ioi_subset_Ici_self)
    exact (((continuous_norm.tendsto _).comp hsl).const_mul ε).congr fun t ↦ by simp [slope]
  have hek_ineq : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t⁻¹ * (E (ψ 0) - E (ψ t)) ≤ ε * ‖t⁻¹ • (ψ t - ψ 0)‖ := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with t ht_pos ht1
    change 0 < t at ht_pos
    have hψt_mem : ψ t ∈ M_set := ⟨φ t, ⟨hφ_mem_K t ⟨ht_pos.le, ht1.le⟩, hφ_ne_zero t⟩, rfl⟩
    have hek_t : E un ≤ E (ψ t) + ε * ‖ψ t - un‖ := by
      by_cases hne : ψ t = un; · simp [hne]
      have hlt := hun_ek (ψ t) hψt_mem hne; rw [div_one, dist_eq_norm] at hlt; exact hlt.le
    rw [← hψ0] at hek_t
    calc
      t⁻¹ * (E (ψ 0) - E (ψ t)) ≤ t⁻¹ * (ε * ‖ψ t - ψ 0‖) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr ht_pos.le)
      _ = ε * ‖t⁻¹ • (ψ t - ψ 0)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]; ring
  have hgrad_sq_le : ‖gradient E un‖ ^ 2 ≤ ε * ‖zn • un - gradient E un‖ :=
    le_of_tendsto_of_tendsto hlhs_lim hrhs_lim hek_ineq
  have hsec_le : |secondDerivForm E un un (-gradient E un)| ≤ C₁ * ‖un‖ * ‖gradient E un‖ := by
    simpa only [norm_neg] using
      abs_secondDerivForm_le_of_unit_bound (hC₁ un hun_mem) un (-gradient E un)
  have hzn_le : |zn| ≤ (C₁ * R * ‖gradient E un‖ + ‖gradient E un‖ ^ 2) / C₂ := by
    simp only [zn, abs_div, abs_neg]
    have hnum : |secondDerivForm E un un (-gradient E un) + ⟪gradient E un, -gradient E un⟫_ℝ| ≤
        C₁ * R * ‖gradient E un‖ + ‖gradient E un‖ ^ 2 := by
      rw [inner_neg_right, real_inner_self_eq_norm_sq]
      have htri := abs_add_le (secondDerivForm E un un (-gradient E un)) (-‖gradient E un‖ ^ 2)
      rw [abs_neg, abs_of_nonneg (sq_nonneg ‖gradient E un‖)] at htri
      have hR_mul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hun_lt_R.le hC₁_pos.le) (norm_nonneg (gradient E un))
      linarith
    exact (div_le_div_of_nonneg_right hnum (abs_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity) hC₂_pos (hC₂ un hun_mem))
  have hψ'_norm : ‖zn • un - gradient E un‖ ≤
      ‖gradient E un‖ * ((C₁ * R ^ 2 / C₂ + 1) + (R / C₂) * ‖gradient E un‖) := by
    calc
      ‖zn • un - gradient E un‖ ≤ ‖zn • un‖ + ‖gradient E un‖ := norm_sub_le _ _
      _ = |zn| * ‖un‖ + ‖gradient E un‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ((C₁ * R * ‖gradient E un‖ + ‖gradient E un‖ ^ 2) / C₂) * R + ‖gradient E un‖ := by
          linarith [mul_le_mul_of_nonneg_left hun_lt_R.le (abs_nonneg zn),
            mul_le_mul_of_nonneg_right hzn_le hR_pos.le]
      _ = ‖gradient E un‖ * ((C₁ * R ^ 2 / C₂ + 1) + (R / C₂) * ‖gradient E un‖) := by ring
  by_cases hg0 : ‖gradient E un‖ = 0
  · rw [hg0]; positivity
  · refine le_of_mul_le_mul_left ?_ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hg0))
    calc
      ‖gradient E un‖ * ‖gradient E un‖ = ‖gradient E un‖ ^ 2 := (sq _).symm
      _ ≤ ε * ‖zn • un - gradient E un‖ := hgrad_sq_le
      _ ≤ ε * (‖gradient E un‖ * ((C₁ * R ^ 2 / C₂ + 1) + (R / C₂) * ‖gradient E un‖)) :=
          mul_le_mul_of_nonneg_left hψ'_norm hε.le
      _ = ‖gradient E un‖ * (ε * ((C₁ * R ^ 2 / C₂ + 1) + (R / C₂) * ‖gradient E un‖)) := by ring

/-- Existence of a minimizing Palais–Smale sequence localized in the conical Nehari manifold
`annularNehariManifold E K r R` under cone invariance of `fixedPointOp E` and conditions
`(h1)`–`(h4)`. -/
theorem exists_palaisSmale_annularNehariManifold {E : H → ℝ} {K : Set H} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hK : IsNondegenerateCone K)
    (hE₁ : Differentiable ℝ E) (hE₂ : Differentiable ℝ (fderiv ℝ E))
    (hN_inv : MapsTo (fixedPointOp E) K K)
    (hh1 : HasAnnularFiberSignChange E K r R)
    (hh2 : BddBelow (E '' annularNehariManifold E K r R))
    (hh3 : ∃ C₁ > (0 : ℝ), ∀ u ∈ annularNehariManifold E K r R,
      ∀ w₁ w₂ : H, ‖w₁‖ = 1 → ‖w₂‖ = 1 → |secondDerivForm E u w₁ w₂| ≤ C₁)
    (hh4 : ∃ C₂ > (0 : ℝ), ∀ u ∈ annularNehariManifold E K r R,
      C₂ ≤ |secondDerivForm E u u u|) :
    ∃ u : ℕ → H, (∀ n, u n ∈ annularNehariManifold E K r R) ∧
      Tendsto (E ∘ u) atTop (𝓝 (sInf (E '' annularNehariManifold E K r R))) ∧
      Tendsto (fun n ↦ gradient E (u n)) atTop (𝓝 0) := by
  have hR_pos : 0 < R := hr.trans hrR
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := hh3
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := hh4
  choose u hu_mem hu_low hu_up hu_grad using fun n : ℕ ↦
    exists_ekeland_step_annularNehariManifold hr hR_pos hK hE₁ hE₂ hN_inv hh1 hh2
      hC₁_pos hC₁ hC₂_pos hC₂ (one_div_pos.mpr (Nat.cast_add_one_pos (α := ℝ) n))
  have h0_lim := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hE_lim : Tendsto (E ∘ u) atTop (𝓝 (sInf (E '' annularNehariManifold E K r R))) := by
    have hup := (tendsto_const_nhds (x := sInf (E '' annularNehariManifold E K r R))).add h0_lim
    rw [add_zero] at hup
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup hu_low hu_up
  have hgrad_lim : Tendsto (fun n ↦ gradient E (u n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    set K₁ : ℝ := C₁ * R ^ 2 / C₂ + 1
    set K₂ : ℝ := R / C₂
    have hlimK₂ : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * K₂) atTop (𝓝 (0 * K₂)) :=
      h0_lim.mul_const K₂
    rw [zero_mul] at hlimK₂
    have hub_lim : Tendsto (fun n : ℕ ↦ 2 * K₁ * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using h0_lim.const_mul (2 * K₁)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hub_lim
    filter_upwards [hlimK₂.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
    have hbound := hu_grad n
    nlinarith [norm_nonneg (gradient E (u n)), hn.le]
  exact ⟨u, hu_mem, hE_lim, hgrad_lim⟩

/-- Existence of a ground-state critical point in the annular conical Nehari manifold
`annularNehariManifold E K r R` when `fixedPointOp E` is completely continuous and `(h1)`–`(h4)`
hold. -/
theorem exists_criticalPoint_annularNehariManifold {E : H → ℝ} {K : Set H} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hK : IsNondegenerateCone K)
    (hE₁ : Differentiable ℝ E) (hE₂ : Differentiable ℝ (fderiv ℝ E))
    (hN_inv : MapsTo (fixedPointOp E) K K)
    (hN_comp : IsCompletelyContinuous (fixedPointOp E))
    (hh1 : HasAnnularFiberSignChange E K r R)
    (hh2 : BddBelow (E '' annularNehariManifold E K r R))
    (hh3 : ∃ C₁ > (0 : ℝ), ∀ u ∈ annularNehariManifold E K r R,
      ∀ w₁ w₂ : H, ‖w₁‖ = 1 → ‖w₂‖ = 1 → |secondDerivForm E u w₁ w₂| ≤ C₁)
    (hh4 : ∃ C₂ > (0 : ℝ), ∀ u ∈ annularNehariManifold E K r R,
      C₂ ≤ |secondDerivForm E u u u|) :
    ∃ uStar ∈ annularNehariManifold E K r R,
      E uStar = sInf (E '' annularNehariManifold E K r R) ∧
      gradient E uStar = 0 ∧ fderiv ℝ E uStar = 0 ∧ r < ‖uStar‖ ∧ ‖uStar‖ < R := by
  obtain ⟨u, hu_mem, hu_E, hu_grad⟩ :=
    exists_palaisSmale_annularNehariManifold hr hrR hK hE₁ hE₂ hN_inv hh1 hh2 hh3 hh4
  have hbdd_range : Bornology.IsBounded (range u) :=
    (isBounded_annularNehariManifold hr hh1).subset (by rintro _ ⟨n, rfl⟩; exact hu_mem n)
  obtain ⟨uStar, φ, hφ_mono, hN_sub⟩ := hN_comp.exists_subseq_tendsto hbdd_range
  have hu_sub : Tendsto (u ∘ φ) atTop (𝓝 uStar) := by
    have hsum := hN_sub.add (hu_grad.comp hφ_mono.tendsto_atTop); rw [add_zero] at hsum
    exact hsum.congr fun k ↦ by simp [fixedPointOp_apply]
  have huStar_mem : uStar ∈ annularNehariManifold E K r R :=
    (isClosed_annularNehariManifold hK hr hE₂.continuous hh1).mem_of_tendsto hu_sub
      (Eventually.of_forall fun k ↦ hu_mem (φ k))
  have hE_eq : E uStar = sInf (E '' annularNehariManifold E K r R) :=
    tendsto_nhds_unique ((hE₁.continuous.tendsto uStar).comp hu_sub)
      (hu_E.comp hφ_mono.tendsto_atTop)
  have hgrad_cont : Continuous (gradient E) :=
    (InnerProductSpace.toDual ℝ H).symm.continuous.comp hE₂.continuous
  have hgrad_eq : gradient E uStar = 0 :=
    tendsto_nhds_unique ((hgrad_cont.tendsto uStar).comp hu_sub)
      (hu_grad.comp hφ_mono.tendsto_atTop)
  obtain ⟨hr_lt, hR_gt⟩ := norm_mem_Ioo_of_mem_annularNehariManifold hr hh1 huStar_mem
  exact ⟨uStar, huStar_mem, hE_eq, hgrad_eq, TauCeti.gradient_eq_zero_iff.mp hgrad_eq,
    hr_lt, hR_gt⟩

/-- Multiplicity of critical points across `m` pairwise separated annular conical shells
`0 < rSeq 0 < RSeq 0 < rSeq 1 < RSeq 1 < ⋯ < rSeq (m - 1) < RSeq (m - 1)`. -/
theorem exists_multiplicity_annularNehariManifold {E : H → ℝ} {K : Set H} {m : ℕ}
    {rSeq RSeq : Fin m → ℝ}
    (hrR : ∀ i : Fin m, 0 < rSeq i ∧ rSeq i < RSeq i)
    (hsep : ∀ i j : Fin m, i < j → RSeq i < rSeq j)
    (hK : IsNondegenerateCone K)
    (hE₁ : Differentiable ℝ E) (hE₂ : Differentiable ℝ (fderiv ℝ E))
    (hN_inv : MapsTo (fixedPointOp E) K K)
    (hN_comp : IsCompletelyContinuous (fixedPointOp E))
    (hh1 : ∀ i : Fin m, HasAnnularFiberSignChange E K (rSeq i) (RSeq i))
    (hh2 : ∀ i : Fin m, BddBelow (E '' annularNehariManifold E K (rSeq i) (RSeq i)))
    (hh3 : ∀ i : Fin m, ∃ C₁ > (0 : ℝ),
      ∀ u ∈ annularNehariManifold E K (rSeq i) (RSeq i),
      ∀ w₁ w₂ : H, ‖w₁‖ = 1 → ‖w₂‖ = 1 → |secondDerivForm E u w₁ w₂| ≤ C₁)
    (hh4 : ∀ i : Fin m, ∃ C₂ > (0 : ℝ),
      ∀ u ∈ annularNehariManifold E K (rSeq i) (RSeq i),
      C₂ ≤ |secondDerivForm E u u u|) :
    ∃ uStar : Fin m → H,
      (∀ i : Fin m, uStar i ∈ annularNehariManifold E K (rSeq i) (RSeq i) ∧
        E (uStar i) = sInf (E '' annularNehariManifold E K (rSeq i) (RSeq i)) ∧
        gradient E (uStar i) = 0) ∧
      (∀ i j : Fin m, i < j → ‖uStar i‖ < ‖uStar j‖) ∧ Function.Injective uStar := by
  choose uStar huStar using fun i : Fin m ↦
    exists_criticalPoint_annularNehariManifold (hrR i).1 (hrR i).2 hK hE₁ hE₂ hN_inv hN_comp
      (hh1 i) (hh2 i) (hh3 i) (hh4 i)
  have hnorm_mono : ∀ i j : Fin m, i < j → ‖uStar i‖ < ‖uStar j‖ := fun i j hij ↦
    ((huStar i).2.2.2.2.2.trans (hsep i j hij)).trans (huStar j).2.2.2.2.1
  refine ⟨uStar, fun i ↦ ⟨(huStar i).1, (huStar i).2.1, (huStar i).2.2.1⟩, hnorm_mono, ?_⟩
  intro i j heq; rcases lt_trichotomy i j with hij | rfl | hji
  · exact absurd (congrArg norm heq) (hnorm_mono i j hij).ne
  · rfl
  · exact absurd (congrArg norm heq) (hnorm_mono j i hji).ne'

end MainLocalization

end Papers.arxiv_2503_12371
