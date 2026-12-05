module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Gao, Kui Wang, "An isoperimetric
   inequality for lower order Neumann eigenvalues in Gauss space", arXiv:2503.15813,
   https://arxiv.org/abs/2503.15813. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_15813/README.md.
-/

public import PaperLib.Analysis.Spectral.VariationalInertia
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2503_15813.GaussianSobolev
public import TauCeti.Analysis.InnerProductSpace.Variational.Spectrum

import PaperLib.Analysis.Spectral.CompactCoercive
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-!
# Neumann Eigenvalue Problem in Gauss Space and Courant–Fischer Min-Max Theory

This module develops the weak Neumann eigenvalue problem in $m$-dimensional Gauss space
$(\Omega, d\gamma_m)$,
$$-\Delta u + x \cdot \nabla u = \mu u \quad \text{in } \Omega, \qquad
  \frac{\partial u}{\partial \nu} = 0 \quad \text{on } \partial \Omega,$$
together with the shifted coercive bilinear form $(u, v) \mapsto \langle u, v \rangle_{H^1}$,
complete orthonormal Hilbert eigenbases when the Sobolev embedding
`GaussianH1.valueL m Ω : GaussianH1 m Ω →L[ℝ] Lp ℝ 2 ((gaussianMeasure m).restrict Ω)` is
compact, and the unconditional Courant–Fischer variational eigenvalues `neumannEigenvalue m Ω k`
matching `(1.3)`–`(1.4)`.

## Main declarations

* `Papers.arxiv_2503_15813.IsNeumannEigenpair`: weak Neumann eigenvalue equation
  $\int_\Omega \langle \nabla u, \nabla v \rangle\,d\gamma_m = \mu \int_\Omega u v\,d\gamma_m$.
* `Papers.arxiv_2503_15813.shiftedNeumannForm`,
  `Papers.arxiv_2503_15813.isCoercive_shiftedNeumannForm`,
  `Papers.arxiv_2503_15813.neumannSolutionOperator`,
  `Papers.arxiv_2503_15813.exists_neumannEigenbasis_of_isCompactOperator`,
  `Papers.arxiv_2503_15813.exists_neumannEigenbasis_of_isBounded`: shifted coercive solution
  operator and complete orthonormal $L^2(\Omega, d\gamma_m)$ eigenbasis with
  $0 = \mu_0(\Omega) < \mu_1(\Omega) \le \mu_2(\Omega) \le \cdots \to +\infty$.
* `Papers.arxiv_2503_15813.gaussianDirichletBilin`,
  `Papers.arxiv_2503_15813.gaussianL2Bilin`,
  `Papers.arxiv_2503_15813.neumannRayleigh`,
  `Papers.arxiv_2503_15813.neumannEigenvalue`,
  `Papers.arxiv_2503_15813.neumannEigenvalue_nonneg`,
  `Papers.arxiv_2503_15813.neumannEigenvalue_mono`,
  `Papers.arxiv_2503_15813.neumannEigenvalue_one_pos_of_isCompactOperator`,
  `Papers.arxiv_2503_15813.neumannEigenvalue_one_eq_sInf_meanZero`,
  `Papers.arxiv_2503_15813.neumannEigenvalue_eq_sInf_ortho`,
  `Papers.arxiv_2503_15813.neumannEigenvalue_mul_norm_sq_le_of_orthogonal`: Courant–Fischer
  variational characterization `(1.4)`, equality with the spectral sequence under compact resolvent,
  and the variational inequality `(3.3)` for orthogonal trial functions.

## Source correspondence

* `main.tex` (`arXiv:2503.15813`), Section 1, eqs. `(1.3)`–`(1.4)`,
  and Section 3, eqs. `(3.1)`–`(3.3)`.

## Formalization Notes

* On unbounded connected origin-symmetric Lipschitz domains, `GaussianH1.valueL m Ω` need not be
  compact and `neumannEigenvalue m Ω 1` can be `0` (proven in `UnboundedCounterexample.lean`).
  Accordingly, spectral discreteness theorems take `IsCompactOperator (GaussianH1.valueL m Ω)`
  (discharged unconditionally for bounded Lipschitz domains by
  `exists_neumannEigenbasis_of_isBounded`).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace Real Topology

namespace Papers.arxiv_2503_15813

/-! ### 1. Weak Neumann Eigenpairs and Shifted Coercive Form -/

section WeakEigenproblem

/-- Weak Neumann eigenpair condition in Gauss space: `u ≠ 0` in `GaussianH1 m Ω` and
$\int_\Omega \langle \nabla u, \nabla v \rangle\,d\gamma_m = \mu \int_\Omega u v\,d\gamma_m$
for all $v \in H^1(\Omega, d\gamma_m)$. -/
@[expose] def IsNeumannEigenpair {m : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (μ : ℝ) (u : GaussianH1 m Ω) : Prop :=
  u ≠ 0 ∧ ∀ v : GaussianH1 m Ω,
    ⟪GaussianH1.gradient u, GaussianH1.gradient v⟫_ℝ =
      μ * ⟪GaussianH1.value u, GaussianH1.value v⟫_ℝ

theorem isNeumannEigenpair_def {m : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (μ : ℝ) (u : GaussianH1 m Ω) :
    IsNeumannEigenpair Ω μ u =
      (u ≠ 0 ∧ ∀ v : GaussianH1 m Ω,
        ⟪GaussianH1.gradient u, GaussianH1.gradient v⟫_ℝ =
          μ * ⟪GaussianH1.value u, GaussianH1.value v⟫_ℝ) := rfl

/-- Shifted Neumann bilinear form `(u, v) ↦ ⟪u, v⟫_{H^1}` on `GaussianH1 m Ω`. -/
@[expose] def shiftedNeumannForm (m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin m))) :
    GaussianH1 m Ω →L[ℝ] GaussianH1 m Ω →L[ℝ] ℝ :=
  innerSL ℝ

theorem shiftedNeumannForm_apply {m : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (u v : GaussianH1 m Ω) :
    shiftedNeumannForm m Ω u v = ⟪u, v⟫_ℝ := rfl

/-- `shiftedNeumannForm m Ω` is symmetric. -/
theorem shiftedNeumannForm_comm {m : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (u v : GaussianH1 m Ω) :
    shiftedNeumannForm m Ω u v = shiftedNeumannForm m Ω v u := by
  rw [shiftedNeumannForm_apply, shiftedNeumannForm_apply, real_inner_comm]

/-- `shiftedNeumannForm m Ω` is coercive with coercivity constant `1`. -/
theorem isCoercive_shiftedNeumannForm (m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin m))) :
    IsCoercive (shiftedNeumannForm m Ω) := by
  refine ⟨1, zero_lt_one, fun u ↦ ?_⟩
  rw [shiftedNeumannForm_apply, real_inner_self_eq_norm_sq, one_mul, sq]

/-- `IsNeumannEigenpair Ω μ u` holds iff `u` solves the shifted variational problem for
`shiftedNeumannForm m Ω` with eigenvalue `μ + 1`. -/
theorem isNeumannEigenpair_iff_shifted {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    {μ : ℝ} {u : GaussianH1 m Ω} :
    IsNeumannEigenpair Ω μ u ↔
      u ≠ 0 ∧ ∀ v : GaussianH1 m Ω,
        shiftedNeumannForm m Ω u v = (μ + 1) * ⟪GaussianH1.value u, GaussianH1.value v⟫_ℝ := by
  refine and_congr_right fun _ ↦ forall_congr' fun v ↦ ?_
  rw [shiftedNeumannForm_apply, GaussianH1.inner_eq]
  constructor <;> intro h <;> linarith

/-- Every weak Neumann eigenvalue `μ` is nonnegative. -/
theorem nonneg_of_isNeumannEigenpair {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    {μ : ℝ} {u : GaussianH1 m Ω} (h : IsNeumannEigenpair Ω μ u) :
    0 ≤ μ := by
  have hval_ne : GaussianH1.value u ≠ 0 :=
    fun hz ↦ h.1 (GaussianH1.ext_value (hz.trans (map_zero (GaussianH1.valueL m Ω)).symm))
  have hpos : 0 < ⟪GaussianH1.value u, GaussianH1.value u⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_iff.2 (norm_ne_zero_iff.2 hval_ne)
  have heq := h.2 u
  have hgrad : 0 ≤ ⟪GaussianH1.gradient u, GaussianH1.gradient u⟫_ℝ :=
    real_inner_self_nonneg
  rw [heq] at hgrad
  exact nonneg_of_mul_nonneg_left hgrad hpos

/-- On a connected open set $\Omega$, `0` is a Neumann eigenvalue with constant eigenfunctions,
and every `0`-eigenfunction is a nonzero constant. -/
theorem isNeumannEigenpair_zero_iff {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin m))))
    {u : GaussianH1 m Ω} :
    IsNeumannEigenpair Ω 0 u ↔ u ≠ 0 ∧ ∃ c : ℝ, u = GaussianH1.const c := by
  constructor
  · rintro ⟨hu, heq⟩
    have hgrad_zero : GaussianH1.gradient u = 0 := by
      have h0 := heq u
      rw [zero_mul, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at h0
      exact h0
    exact ⟨hu, GaussianH1.exists_value_ae_eq_const_of_gradient_eq_zero hconn hgrad_zero⟩
  · rintro ⟨hu, c, rfl⟩
    refine ⟨hu, fun v ↦ ?_⟩
    rw [GaussianH1.gradient_const, inner_zero_left, zero_mul]

/-- Weak Neumann eigenfunctions with distinct eigenvalues are orthogonal in
$L^2(\Omega, d\gamma_m)$. -/
theorem inner_value_eq_zero_of_isNeumannEigenpair_ne {m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin m))} {μ₁ μ₂ : ℝ} {u₁ u₂ : GaussianH1 m Ω}
    (h₁ : IsNeumannEigenpair Ω μ₁ u₁) (h₂ : IsNeumannEigenpair Ω μ₂ u₂) (hne : μ₁ ≠ μ₂) :
    ⟪GaussianH1.value u₁, GaussianH1.value u₂⟫_ℝ = 0 := by
  have heq1 := h₁.2 u₂
  have heq2 := h₂.2 u₁
  rw [real_inner_comm (GaussianH1.gradient u₁) (GaussianH1.gradient u₂),
    real_inner_comm (GaussianH1.value u₁) (GaussianH1.value u₂)] at heq2
  have hmul : (μ₁ - μ₂) * ⟪GaussianH1.value u₁, GaussianH1.value u₂⟫_ℝ = 0 := by linarith
  exact (mul_eq_zero.1 hmul).resolve_left (sub_ne_zero.2 hne)

/-- Shifted Neumann solution operator `(I - Δ_N)⁻¹ : L²(Ω, dγ_m) →L[ℝ] L²(Ω, dγ_m)`. -/
@[expose] def neumannSolutionOperator (m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin m))) :
    Lp ℝ 2 ((gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) →L[ℝ]
      Lp ℝ 2 ((gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) :=
  IsCoercive.formSolutionOperator (isCoercive_shiftedNeumannForm m Ω) (GaussianH1.valueL m Ω)

end WeakEigenproblem

/-! ### 2. Variational Forms, Courant–Fischer Eigenvalues, and Counting Function -/

section VariationalForms

/-- The Gaussian Neumann Dirichlet bilinear form
$(u, v) \mapsto \int_\Omega \langle \nabla u, \nabla v \rangle\,d\gamma_m$ on
`GaussianH1 m Ω`. -/
@[expose] def gaussianDirichletBilin (m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin m))) :
    LinearMap.BilinForm ℝ (GaussianH1 m Ω) :=
  LinearMap.mk₂ ℝ (fun u v ↦ ⟪GaussianH1.gradient u, GaussianH1.gradient v⟫_ℝ)
    (fun u₁ u₂ v ↦ by simp only [← GaussianH1.gradientL_apply, map_add, inner_add_left])
    (fun c u v ↦ by
      simp only [← GaussianH1.gradientL_apply, map_smul, real_inner_smul_left, smul_eq_mul])
    (fun u v₁ v₂ ↦ by simp only [← GaussianH1.gradientL_apply, map_add, inner_add_right])
    (fun c u v ↦ by
      simp only [← GaussianH1.gradientL_apply, map_smul, real_inner_smul_right, smul_eq_mul])

/-- The Gaussian $L^2(\Omega, d\gamma_m)$ bilinear form
$(u, v) \mapsto \int_\Omega u v\,d\gamma_m$ on `GaussianH1 m Ω`. -/
@[expose] def gaussianL2Bilin (m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin m))) :
    LinearMap.BilinForm ℝ (GaussianH1 m Ω) :=
  LinearMap.mk₂ ℝ (fun u v ↦ ⟪GaussianH1.value u, GaussianH1.value v⟫_ℝ)
    (fun u₁ u₂ v ↦ by simp only [← GaussianH1.valueL_apply, map_add, inner_add_left])
    (fun c u v ↦ by
      simp only [← GaussianH1.valueL_apply, map_smul, real_inner_smul_left, smul_eq_mul])
    (fun u v₁ v₂ ↦ by simp only [← GaussianH1.valueL_apply, map_add, inner_add_right])
    (fun c u v ↦ by
      simp only [← GaussianH1.valueL_apply, map_smul, real_inner_smul_right, smul_eq_mul])

@[simp]
theorem gaussianDirichletBilin_apply {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (u v : GaussianH1 m Ω) :
    gaussianDirichletBilin m Ω u v = ⟪GaussianH1.gradient u, GaussianH1.gradient v⟫_ℝ :=
  rfl

@[simp]
theorem gaussianL2Bilin_apply {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (u v : GaussianH1 m Ω) :
    gaussianL2Bilin m Ω u v = ⟪GaussianH1.value u, GaussianH1.value v⟫_ℝ :=
  rfl

theorem gaussianDirichletBilin_self {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (u : GaussianH1 m Ω) :
    gaussianDirichletBilin m Ω u u = ‖GaussianH1.gradient u‖ ^ 2 := by
  rw [gaussianDirichletBilin_apply, real_inner_self_eq_norm_sq]

theorem gaussianL2Bilin_self {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (u : GaussianH1 m Ω) :
    gaussianL2Bilin m Ω u u = ‖GaussianH1.value u‖ ^ 2 := by
  rw [gaussianL2Bilin_apply, real_inner_self_eq_norm_sq]

theorem gaussianDirichletBilin_symm (m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin m))) :
    (gaussianDirichletBilin m Ω).IsSymm :=
  ⟨fun _ _ ↦ by
    rw [gaussianDirichletBilin_apply, gaussianDirichletBilin_apply, real_inner_comm]⟩

theorem gaussianL2Bilin_symm (m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin m))) :
    (gaussianL2Bilin m Ω).IsSymm :=
  ⟨fun _ _ ↦ by rw [gaussianL2Bilin_apply, gaussianL2Bilin_apply, real_inner_comm]⟩

theorem gaussianL2Bilin_isPosDefOn_top (m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin m))) :
    (gaussianL2Bilin m Ω).IsPosDefOn ⊤ := by
  intro u _ hu
  rw [gaussianL2Bilin_self]
  refine sq_pos_of_ne_zero (norm_ne_zero_iff.mpr fun h0 ↦ hu (GaussianH1.ext_value ?_))
  simpa [← GaussianH1.valueL_apply] using h0

/-- The Gaussian Neumann Rayleigh quotient
$\int_\Omega |\nabla u|^2\,d\gamma_m / \int_\Omega u^2\,d\gamma_m$. -/
@[expose] def neumannRayleigh (m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (u : GaussianH1 m Ω) : ℝ :=
  (gaussianDirichletBilin m Ω).rayleighQuotient (gaussianL2Bilin m Ω) u

theorem neumannRayleigh_def (m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (u : GaussianH1 m Ω) :
    neumannRayleigh m Ω u =
      ‖GaussianH1.gradient u‖ ^ 2 / ‖GaussianH1.value u‖ ^ 2 := by
  rw [neumannRayleigh, LinearMap.BilinForm.rayleighQuotient_def,
    gaussianDirichletBilin_self, gaussianL2Bilin_self]

/-- The $k$-th variational Gaussian Neumann eigenvalue $\mu_k(\Omega)$ ($0$-indexed, so
$\mu_0(\Omega) = 0 \le \mu_1(\Omega) \le \cdots$) defined by Courant–Fischer min-max on
`GaussianH1 m Ω`. -/
@[expose] def neumannEigenvalue (m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin m))) (k : ℕ) : ℝ :=
  (gaussianDirichletBilin m Ω).courantFischer (gaussianL2Bilin m Ω) ⊤ k

theorem neumannEigenvalue_def (m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin m))) (k : ℕ) :
    neumannEigenvalue m Ω k =
      (gaussianDirichletBilin m Ω).courantFischer (gaussianL2Bilin m Ω) ⊤ k :=
  rfl

/-- The variational Gaussian Neumann eigenvalue counting function on `GaussianH1 m Ω`. -/
@[expose] def neumannCounting (m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin m))) (lam : ℝ) : ℕ :=
  (gaussianDirichletBilin m Ω - lam • gaussianL2Bilin m Ω).negInertiaIndex ⊤

theorem neumannCounting_def (m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin m))) (lam : ℝ) :
    neumannCounting m Ω lam =
      (gaussianDirichletBilin m Ω - lam • gaussianL2Bilin m Ω).negInertiaIndex ⊤ :=
  rfl

/-- Every variational Gaussian Neumann eigenvalue is nonnegative. -/
theorem neumannEigenvalue_nonneg (m : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin m))) (k : ℕ) :
    0 ≤ neumannEigenvalue m Ω k := by
  rw [neumannEigenvalue_def, LinearMap.BilinForm.courantFischer_def]
  refine Real.sInf_nonneg ?_
  rintro r ⟨W, _, _, _, rfl⟩
  rw [LinearMap.BilinForm.subspaceRayleighSup_def]
  refine Real.sSup_nonneg ?_
  rintro q ⟨u, _, rfl⟩
  rw [LinearMap.BilinForm.rayleighQuotient_def,
    gaussianDirichletBilin_self, gaussianL2Bilin_self]
  positivity

/-- Subspace upper bound for Courant–Fischer Gaussian Neumann eigenvalues: if `W ≤ GaussianH1 m Ω`
has dimension `k + 1` and `‖∇u‖² ≤ C ‖u‖²` on `W`, then `neumannEigenvalue m Ω k ≤ C`. -/
theorem neumannEigenvalue_le_of_finrank {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    {W : Submodule ℝ (GaussianH1 m Ω)} [Module.Finite ℝ W] {k : ℕ}
    (hdim : Module.finrank ℝ W = k + 1) {C : ℝ}
    (hW : ∀ u ∈ W, u ≠ 0 → ‖GaussianH1.gradient u‖ ^ 2 ≤ C * ‖GaussianH1.value u‖ ^ 2) :
    neumannEigenvalue m Ω k ≤ C := by
  rw [neumannEigenvalue_def, LinearMap.BilinForm.courantFischer_def]
  have hbdd :
      BddBelow ((gaussianDirichletBilin m Ω).courantFischerSet (gaussianL2Bilin m Ω) ⊤ k) := by
    refine ⟨0, ?_⟩
    rintro r ⟨U, _, _, _, rfl⟩
    rw [LinearMap.BilinForm.subspaceRayleighSup_def]
    refine Real.sSup_nonneg ?_
    rintro q ⟨u, _, rfl⟩
    rw [LinearMap.BilinForm.rayleighQuotient_def,
      gaussianDirichletBilin_self, gaussianL2Bilin_self]
    positivity
  have hmem : (gaussianDirichletBilin m Ω).subspaceRayleighSup (gaussianL2Bilin m Ω) W ∈
      (gaussianDirichletBilin m Ω).courantFischerSet (gaussianL2Bilin m Ω) ⊤ k :=
    ⟨W, ⟨le_top, inferInstance, hdim⟩, rfl⟩
  refine (csInf_le hbdd hmem).trans ?_
  obtain ⟨u₀, hu₀W, hu₀ne⟩ :=
    LinearMap.BilinForm.exists_ne_zero_of_finrank_pos (by omega : 0 < Module.finrank ℝ W)
  rw [LinearMap.BilinForm.subspaceRayleighSup_def]
  refine csSup_le ⟨_, u₀, ⟨hu₀W, hu₀ne⟩, rfl⟩ ?_
  rintro r ⟨u, ⟨huW, hune⟩, rfl⟩
  rw [LinearMap.BilinForm.rayleighQuotient_le_iff
    (gaussianL2Bilin_isPosDefOn_top m Ω u trivial hune),
    gaussianDirichletBilin_self, gaussianL2Bilin_self]
  exact hW u huW hune

/-- On every nonempty open set $\Omega \subseteq \mathbb{R}^m$, the lowest Gaussian Neumann
eigenvalue is $\mu_0(\Omega) = 0$. -/
theorem neumannEigenvalue_zero_eq_zero {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin m))).Nonempty) :
    neumannEigenvalue m Ω 0 = 0 := by
  let c₁ : GaussianH1 m Ω := GaussianH1.const 1
  have hc₁_ne : c₁ ≠ 0 := by
    intro h0
    have hpos := norm_value_const_one_pos hne
    rw [show (GaussianH1.const (1 : ℝ) : GaussianH1 m Ω) = c₁ from rfl, h0,
      ← GaussianH1.valueL_apply, map_zero, norm_zero] at hpos
    exact lt_irrefl 0 hpos
  refine le_antisymm ?_ (neumannEigenvalue_nonneg m Ω 0)
  have hdim : Module.finrank ℝ (Submodule.span ℝ {c₁}) = 0 + 1 := finrank_span_singleton hc₁_ne
  refine neumannEigenvalue_le_of_finrank (W := Submodule.span ℝ {c₁}) hdim fun u hu _ ↦ ?_
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hu
  rw [← GaussianH1.gradientL_apply, map_smul, GaussianH1.gradientL_apply,
    show GaussianH1.gradient c₁ = 0 from GaussianH1.gradient_const 1, smul_zero, norm_zero]
  simp

end VariationalForms

/-! ### 3. Complete Orthonormal Eigenbasis and Variational Identification -/

section SpectralSequence

private lemma not_finiteDimensional_lp_gaussian {m : ℕ} (hm : 1 ≤ m)
    (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin m))).Nonempty) :
    ¬ FiniteDimensional ℝ
      (Lp ℝ 2 ((gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))) := by
  intro hfin
  let μ := (gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 Ω.isOpen x₀ hx₀
  let idx0 : Fin m := ⟨0, hm⟩
  let center : ℕ → EuclideanSpace ℝ (Fin m) :=
    fun n ↦ x₀ + ((δ / 2) * (1 - (1 / 2 : ℝ) ^ n)) • EuclideanSpace.single idx0 1
  let rad : ℕ → ℝ := fun n ↦ (δ / 8) * (1 / 2 : ℝ) ^ n
  have hrad_pos : ∀ n, 0 < rad n := fun n ↦ by dsimp [rad]; positivity
  have hsub : ∀ n, ball (center n) (rad n) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin m))) := by
    intro n y hy
    refine hball (mem_ball.2 ?_)
    have hnorm1 : ‖EuclideanSpace.single idx0 (1 : ℝ)‖ = 1 := by simp
    have h1n : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    have hdist_c : dist (center n) x₀ = (δ / 2) * (1 - (1 / 2 : ℝ) ^ n) := by
      dsimp [center]
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hnorm1, mul_one,
        Real.norm_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 h1n))]
    calc
      dist y x₀ ≤ dist y (center n) + dist (center n) x₀ := dist_triangle _ _ _
      _ < rad n + (δ / 2) * (1 - (1 / 2 : ℝ) ^ n) := by
        rw [hdist_c]
        exact add_lt_add_of_lt_of_le (mem_ball.1 hy) le_rfl
      _ < δ := by
        dsimp [rad]
        have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
        nlinarith
  have hdisj : Pairwise fun j k ↦ Disjoint (ball (center j) (rad j)) (ball (center k) (rad k)) := by
    suffices hlt : ∀ {j k : ℕ}, j < k →
        Disjoint (ball (center j) (rad j)) (ball (center k) (rad k)) by
      intro j k hjk
      rcases lt_or_gt_of_ne hjk with h | h
      · exact hlt h
      · exact (hlt h).symm
    intro j k hjk
    have hpow_le : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ (j + 1) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hjk
    have hjk_le : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ j :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hjk.le
    have hdiff : center k - center j =
        ((δ / 2) * ((1 / 2 : ℝ) ^ j - (1 / 2 : ℝ) ^ k)) • EuclideanSpace.single idx0 1 := by
      dsimp [center]
      rw [add_sub_add_left_eq_sub, ← sub_smul]
      congr 1
      ring
    have hdist : dist (center j) (center k) =
        (δ / 2) * ((1 / 2 : ℝ) ^ j - (1 / 2 : ℝ) ^ k) := by
      have hnorm1 : ‖EuclideanSpace.single idx0 (1 : ℝ)‖ = 1 := by simp
      rw [dist_comm, dist_eq_norm, hdiff, norm_smul, hnorm1, mul_one,
        Real.norm_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 hjk_le))]
    rw [Set.disjoint_left]
    intro z hzj hzk
    have htri : dist (center j) (center k) < rad j + rad k := by
      calc
        dist (center j) (center k) ≤ dist (center j) z + dist z (center k) :=
          dist_triangle _ _ _
        _ < rad j + rad k := add_lt_add (mem_ball'.1 hzj) (mem_ball.1 hzk)
    rw [hdist] at htri
    dsimp [rad] at htri
    have hpj1 : (1 / 2 : ℝ) ^ (j + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j := by ring
    nlinarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ j by positivity]
  let φ : ℕ → Lp ℝ 2 μ := fun n ↦
    indicatorConstLp 2 measurableSet_ball (measure_ne_top μ (ball (center n) (rad n))) (1 : ℝ)
  have hφ_ne : ∀ n, φ n ≠ 0 := by
    intro n h0
    have hnorm0 : ‖φ n‖ = 0 := by rw [h0, norm_zero]
    have hnorm_eq :
        ‖φ n‖ = ‖(1 : ℝ)‖ * μ.real (ball (center n) (rad n)) ^ (1 / (2 : ℝ≥0∞).toReal) :=
      norm_indicatorConstLp (by norm_num) (by simp)
    rw [hnorm_eq, norm_one, one_mul, ENNReal.toReal_ofNat, Real.rpow_eq_zero] at hnorm0
    · have hμ_pos : 0 < μ (ball (center n) (rad n)) := by
        dsimp only [μ]
        rw [Measure.restrict_apply measurableSet_ball, inter_eq_left.2 (hsub n)]
        exact isOpen_ball.measure_pos (gaussianMeasure m) ⟨center n, mem_ball_self (hrad_pos n)⟩
      have hreal_pos : 0 < μ.real (ball (center n) (rad n)) :=
        ENNReal.toReal_pos hμ_pos.ne' (measure_ne_top μ _)
      exact hreal_pos.ne' hnorm0
    · exact measureReal_nonneg
    · norm_num
  have hφ_orth : ∀ j k, j ≠ k → ⟪φ j, φ k⟫_ℝ = 0 := by
    intro j k hjk
    rw [L2.inner_def]
    have hae : (fun x ↦ ⟪φ j x, φ k x⟫_ℝ) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := μ)
          (s := ball (center j) (rad j)) (hs := measurableSet_ball)
          (hμs := measure_ne_top μ _) (c := (1 : ℝ)),
        indicatorConstLp_coeFn (p := 2) (μ := μ)
          (s := ball (center k) (rad k)) (hs := measurableSet_ball)
          (hμs := measure_ne_top μ _) (c := (1 : ℝ))] with x hxj hxk
      rw [hxj, hxk, RCLike.inner_apply, conj_trivial]
      by_cases hx : x ∈ ball (center j) (rad j)
      · have hxk_not : x ∉ ball (center k) (rad k) := (hdisj hjk).notMem_of_mem_left hx
        simp [hx, hxk_not]
      · simp [hx]
    rw [integral_congr_ae hae, integral_zero]
  let N : ℕ := Module.finrank ℝ (Lp ℝ 2 μ)
  have hli : LinearIndependent ℝ (fun i : Fin (N + 1) ↦ φ i.1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hinner : ⟪∑ j : Fin (N + 1), c j • φ j.1, φ i.1⟫_ℝ = 0 := by
      rw [hc, inner_zero_left]
    rw [sum_inner] at hinner
    have hsum : (∑ j : Fin (N + 1), ⟪c j • φ j.1, φ i.1⟫_ℝ) = c i * ⟪φ i.1, φ i.1⟫_ℝ := by
      rw [Finset.sum_eq_single i]
      · rw [real_inner_smul_left]
      · intro j _ hji
        rw [real_inner_smul_left, hφ_orth j.1 i.1 (Fin.val_injective.ne hji), mul_zero]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hsum, real_inner_self_eq_norm_sq, mul_eq_zero, sq_eq_zero_iff, norm_eq_zero] at hinner
    exact hinner.resolve_right (hφ_ne i.1)
  have hle := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hle
  omega

private theorem orthonormal_inner_eq_ite {ι H : Type*} [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : ι → H} (hb : Orthonormal ℝ b)
    (i j : ι) : ⟪b i, b j⟫_ℝ = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h; simp [hb.1 i]
  · simp [h, hb.2 h]

/-- **Bessel–Parseval lower bound on orthogonal complements**: if `(basis, eigvec, μ)` is an
$L^2(\Omega, d\gamma_m)$-orthonormal Neumann eigenbasis with monotone eigenvalues `μ`, then any
$v \in H^1(\Omega, d\gamma_m)$ orthogonal to `basis 0, …, basis (k - 1)` satisfies
$\mu_k \int_\Omega v^2\,d\gamma_m \le \int_\Omega |\nabla v|^2\,d\gamma_m$. -/
theorem mul_norm_value_sq_le_norm_gradient_sq_of_ortho {m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    {basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 ((gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))))}
    {μ : ℕ → ℝ} {eigvec : ℕ → GaussianH1 m Ω}
    (hmono : Monotone μ)
    (hval : ∀ j, GaussianH1.value (eigvec j) = basis j)
    (heig : ∀ j (v : GaussianH1 m Ω),
      gaussianDirichletBilin m Ω (eigvec j) v = μ j * gaussianL2Bilin m Ω (eigvec j) v)
    (k : ℕ) (v : GaussianH1 m Ω)
    (hortho : ∀ i < k, ⟪basis i, GaussianH1.value v⟫_ℝ = 0) :
    μ k * ‖GaussianH1.value v‖ ^ 2 ≤ ‖GaussianH1.gradient v‖ ^ 2 := by
  let c : ℕ → ℝ := fun j ↦ basis.repr (GaussianH1.value v) j
  have hc_eq (j : ℕ) : c j = ⟪basis j, GaussianH1.value v⟫_ℝ :=
    basis.repr_apply_apply (GaussianH1.value v) j
  have hgram (N : ℕ) : ∑ j ∈ Finset.range N, μ j * (c j) ^ 2 ≤ ‖GaussianH1.gradient v‖ ^ 2 := by
    let sN : GaussianH1 m Ω := ∑ j ∈ Finset.range N, c j • eigvec j
    have hnn : 0 ≤ gaussianDirichletBilin m Ω (v - sN) (v - sN) := by
      rw [gaussianDirichletBilin_self]; positivity
    have hae (i j : ℕ) :
        gaussianDirichletBilin m Ω (eigvec i) (eigvec j) = if i = j then μ i else 0 := by
      rw [heig i (eigvec j), gaussianL2Bilin_apply, hval i, hval j,
        orthonormal_inner_eq_ite basis.orthonormal i j]
      split_ifs <;> ring
    have hsNv : gaussianDirichletBilin m Ω sN v = ∑ j ∈ Finset.range N, μ j * (c j) ^ 2 := by
      simp only [sN, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        heig, gaussianL2Bilin_apply, hval, ← hc_eq]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hvsN : gaussianDirichletBilin m Ω v sN = ∑ j ∈ Finset.range N, μ j * (c j) ^ 2 := by
      rw [(gaussianDirichletBilin_symm m Ω).eq v sN, hsNv]
    have hsNsN : gaussianDirichletBilin m Ω sN sN = ∑ j ∈ Finset.range N, μ j * (c j) ^ 2 := by
      simp only [sN, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        hae]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hinner : (∑ x ∈ Finset.range N, c x * if x = j then μ x else 0) = c j * μ j := by
        rw [Finset.sum_eq_single j (fun x _ hxj ↦ by simp [hxj]) (fun h ↦ (h hj).elim)]
        simp
      rw [hinner]; ring
    have hexp : gaussianDirichletBilin m Ω (v - sN) (v - sN) =
        ‖GaussianH1.gradient v‖ ^ 2 - ∑ j ∈ Finset.range N, μ j * (c j) ^ 2 := by
      simp only [map_sub, LinearMap.sub_apply, gaussianDirichletBilin_self, hsNv, hvsN, hsNsN]
      ring
    linarith
  have hpartial (N : ℕ) : μ k * ∑ j ∈ Finset.range N, (c j) ^ 2 ≤ ‖GaussianH1.gradient v‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans (hgram N)
    by_cases hjk : j < k
    · have hcj : c j = 0 := by rw [hc_eq, hortho j hjk]
      simp [hcj]
    · exact mul_le_mul_of_nonneg_right (hmono (not_lt.mp hjk)) (sq_nonneg _)
  have hparseval : HasSum (fun j : ℕ ↦ (c j) ^ 2) (‖GaussianH1.value v‖ ^ 2) := by
    have h := lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      (basis.repr (GaussianH1.value v))
    rw [ENNReal.toReal_ofNat, Real.rpow_two, basis.repr.norm_map] at h
    exact h.congr_fun fun j ↦ by simp [c, Real.norm_eq_abs, sq_abs]
  exact le_of_tendsto (hparseval.tendsto_sum_nat.const_mul (μ k)) (Eventually.of_forall hpartial)

/-- Any $L^2(\Omega, d\gamma_m)$-orthonormal Neumann eigenbasis with monotone divergent
eigenvalues `μ` coincides with `neumannEigenvalue m Ω`. -/
theorem neumannEigenvalue_eq_of_hilbertBasis {m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    {basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 ((gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))))}
    {μ : ℕ → ℝ} {eigvec : ℕ → GaussianH1 m Ω}
    (hmono : Monotone μ)
    (hval : ∀ j, GaussianH1.value (eigvec j) = basis j)
    (heig : ∀ j (v : GaussianH1 m Ω),
      gaussianDirichletBilin m Ω (eigvec j) v = μ j * gaussianL2Bilin m Ω (eigvec j) v) :
    ∀ k, neumannEigenvalue m Ω k = μ k := by
  have hcomp := mul_norm_value_sq_le_norm_gradient_sq_of_ortho hmono hval heig
  have hortho (i j : ℕ) :
      gaussianL2Bilin m Ω (eigvec i) (eigvec j) = if i = j then 1 else 0 := by
    rw [gaussianL2Bilin_apply, hval i, hval j, orthonormal_inner_eq_ite basis.orthonormal i j]
  intro k
  rw [neumannEigenvalue_def]
  refine LinearMap.BilinForm.courantFischer_eq_eigenvalue_of_b_orthonormal
    (gaussianL2Bilin_isPosDefOn_top m Ω) (e := fun i : Fin (k + 1) ↦ eigvec i.1)
    (μ := fun i : Fin (k + 1) ↦ μ i.1) (fun _ _ hij ↦ hmono hij)
    (fun i ↦ ⟨trivial, fun v _ ↦ heig i.1 v⟩)
    (fun i j ↦ by simpa [Fin.ext_iff] using hortho i.1 j.1)
    (fun v _ hv ↦ ?_)
  rw [gaussianL2Bilin_self, gaussianDirichletBilin_self]
  exact hcomp k v fun i hi ↦ by
    have h := hv ⟨i, hi⟩
    rwa [gaussianL2Bilin_apply, hval] at h

/-- **Discrete Neumann spectrum and orthonormal eigenbasis**: on any nonempty open set
$\Omega \subseteq \mathbb{R}^m$ ($1 \le m$) with compact embedding
`GaussianH1.valueL m Ω`, there exist an `ℕ`-indexed orthonormal Hilbert basis `basis` of
$L^2(\Omega, d\gamma_m)$, monotone divergent nonnegative eigenvalues `μ`, and weak Neumann
eigenfunctions `eigvec : ℕ → GaussianH1 m Ω` whose values are `basis` and whose eigenvalues
coincide with `neumannEigenvalue m Ω`. -/
theorem exists_neumannEigenbasis_of_isCompactOperator {m : ℕ} (hm : 1 ≤ m)
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin m))).Nonempty)
    (hK : IsCompactOperator (GaussianH1.valueL m Ω)) :
    ∃ (basis : HilbertBasis ℕ ℝ
        (Lp ℝ 2 ((gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))))
      (μ : ℕ → ℝ) (eigvec : ℕ → GaussianH1 m Ω),
      (∀ k, 0 ≤ μ k) ∧
      Monotone μ ∧
      Tendsto μ atTop atTop ∧
      (∀ k, GaussianH1.value (eigvec k) = basis k) ∧
      (∀ k, IsNeumannEigenpair Ω (μ k) (eigvec k)) ∧
      ∀ k, μ k = neumannEigenvalue m Ω k := by
  have hdense := GaussianH1.denseRange_valueL m Ω
  have hinf := not_finiteDimensional_lp_gaussian hm Ω hne
  obtain ⟨basis, kappa, eigvec, _, hmono_k, htend_k, hvalL, heig_k, -⟩ :=
    (isCoercive_shiftedNeumannForm m Ω).exists_hilbertBasis_nat_forall_apply_eq_smul_inner
      hK hdense (shiftedNeumannForm_comm Ω) hinf
  have hval (k : ℕ) : GaussianH1.value (eigvec k) = basis k := by
    simpa only [GaussianH1.valueL_apply] using hvalL k
  let μ : ℕ → ℝ := fun k ↦ kappa k - 1
  have heig_bilin : ∀ (k : ℕ) (v : GaussianH1 m Ω),
      gaussianDirichletBilin m Ω (eigvec k) v = μ k * gaussianL2Bilin m Ω (eigvec k) v := by
    intro k v
    have h := heig_k k v
    rw [shiftedNeumannForm_apply, GaussianH1.inner_eq,
      GaussianH1.valueL_apply, GaussianH1.valueL_apply] at h
    simp only [gaussianDirichletBilin_apply, gaussianL2Bilin_apply, μ]
    linarith
  have heig : ∀ k, IsNeumannEigenpair Ω (μ k) (eigvec k) := by
    intro k
    refine ⟨fun h0 ↦ ?_, fun v ↦ heig_bilin k v⟩
    have hnorm := basis.orthonormal.1 k
    rw [← hval k, h0, ← GaussianH1.valueL_apply, map_zero, norm_zero] at hnorm
    exact one_ne_zero hnorm.symm
  have hnn : ∀ k, 0 ≤ μ k := fun k ↦ nonneg_of_isNeumannEigenpair (heig k)
  have hmono : Monotone μ := fun i j hij ↦ sub_le_sub_right (hmono_k hij) 1
  have htend : Tendsto μ atTop atTop := htend_k.atTop_add tendsto_const_nhds
  have hcf := neumannEigenvalue_eq_of_hilbertBasis hmono hval heig_bilin
  exact ⟨basis, μ, eigvec, hnn, hmono, htend, hval, heig, fun k ↦ (hcf k).symm⟩

/-- Bounded Lipschitz domains admit a complete orthonormal Gaussian Neumann eigenbasis. -/
theorem exists_neumannEigenbasis_of_isBounded {m : ℕ} (hm : 1 ≤ m)
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin m))).Nonempty)
    (hLip : (Ω : Set (EuclideanSpace ℝ (Fin m))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin (m - 1))))
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin m)))) :
    ∃ (basis : HilbertBasis ℕ ℝ
        (Lp ℝ 2 ((gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))))
      (μ : ℕ → ℝ) (eigvec : ℕ → GaussianH1 m Ω),
      (∀ k, 0 ≤ μ k) ∧
      Monotone μ ∧
      Tendsto μ atTop atTop ∧
      (∀ k, GaussianH1.value (eigvec k) = basis k) ∧
      (∀ k, IsNeumannEigenpair Ω (μ k) (eigvec k)) ∧
      ∀ k, μ k = neumannEigenvalue m Ω k :=
  exists_neumannEigenbasis_of_isCompactOperator hm hne
    (isCompactOperator_valueL_of_isBounded hm Ω hLip hb)

/-- Monotonicity $\mu_j(\Omega) \le \mu_k(\Omega)$ under compact resolvent. -/
theorem neumannEigenvalue_mono {m : ℕ} (hm : 1 ≤ m)
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin m))).Nonempty)
    (hK : IsCompactOperator (GaussianH1.valueL m Ω)) :
    Monotone (neumannEigenvalue m Ω) := by
  obtain ⟨_, μ, _, _, hmono, _, _, _, hμ⟩ := exists_neumannEigenbasis_of_isCompactOperator hm hne hK
  intro i j hij
  rw [← hμ i, ← hμ j]
  exact hmono hij

/-- Divergence $\mu_k(\Omega) \to +\infty$ under compact resolvent. -/
theorem tendsto_neumannEigenvalue_atTop {m : ℕ} (hm : 1 ≤ m)
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin m))).Nonempty)
    (hK : IsCompactOperator (GaussianH1.valueL m Ω)) :
    Tendsto (neumannEigenvalue m Ω) atTop atTop := by
  obtain ⟨_, μ, _, _, _, htend, _, _, hμ⟩ := exists_neumannEigenbasis_of_isCompactOperator hm hne hK
  exact htend.congr hμ

/-- On a nonempty connected domain with compact embedding `GaussianH1.valueL m Ω`, the first
nonzero Neumann eigenvalue $\mu_1(\Omega)$ is strictly positive. -/
theorem neumannEigenvalue_one_pos_of_isCompactOperator {m : ℕ} (hm : 1 ≤ m)
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin m))).Nonempty)
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (hK : IsCompactOperator (GaussianH1.valueL m Ω)) :
    0 < neumannEigenvalue m Ω 1 := by
  obtain ⟨basis, μ, eigvec, _, hmono, _, hval, heig, hμ⟩ :=
    exists_neumannEigenbasis_of_isCompactOperator hm hne hK
  refine lt_of_le_of_ne (neumannEigenvalue_nonneg m Ω 1) fun h0 ↦ ?_
  have hμ1 : μ 1 = 0 := (hμ 1).trans h0.symm
  have hμ0 : μ 0 = 0 := by
    have h01 := hmono (Nat.zero_le 1)
    have hnn := nonneg_of_isNeumannEigenpair (heig 0)
    linarith
  have heig0 : IsNeumannEigenpair Ω 0 (eigvec 0) := hμ0 ▸ heig 0
  have heig1 : IsNeumannEigenpair Ω 0 (eigvec 1) := hμ1 ▸ heig 1
  obtain ⟨_, c₀, hc₀⟩ := (isNeumannEigenpair_zero_iff hconn).1 heig0
  obtain ⟨_, c₁, hc₁⟩ := (isNeumannEigenpair_zero_iff hconn).1 heig1
  have horth : ⟪basis 0, basis 1⟫_ℝ = 0 := basis.orthonormal.2 (by decide)
  rw [← hval 0, ← hval 1, hc₀, hc₁] at horth
  have hsmul : ∀ c : ℝ,
      (GaussianH1.value (GaussianH1.const c : GaussianH1 m Ω)) =
        c • GaussianH1.value (GaussianH1.const (1 : ℝ) : GaussianH1 m Ω) := fun c ↦ by
    rw [← GaussianH1.valueL_apply, ← GaussianH1.valueL_apply]
    have hconst : (GaussianH1.const c : GaussianH1 m Ω) = c • GaussianH1.const (1 : ℝ) := by
      apply GaussianH1.ext_value
      rw [GaussianH1.value_const, ← GaussianH1.valueL_apply, map_smul,
        GaussianH1.valueL_apply, GaussianH1.value_const]
      apply Lp.ext
      filter_upwards [Lp.coeFn_const 2 ((gaussianMeasure m).restrict (Ω : Set _)) c,
        Lp.coeFn_smul c (Lp.const 2 ((gaussianMeasure m).restrict (Ω : Set _)) (1 : ℝ)),
        Lp.coeFn_const 2 ((gaussianMeasure m).restrict (Ω : Set _)) (1 : ℝ)]
        with x hx1 hx2 hx3
      rw [hx1, hx2, Pi.smul_apply, hx3, Function.const_apply, Function.const_apply, smul_eq_mul,
        mul_one]
    rw [hconst, map_smul]
  rw [hsmul c₀, hsmul c₁, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_value_const_one_sq Ω] at horth
  have hmeas_pos : 0 < (gaussianMeasure m (Ω : Set (EuclideanSpace ℝ (Fin m)))).toReal := by
    have hpos := norm_value_const_one_pos hne
    rw [← norm_value_const_one_sq Ω]
    exact sq_pos_of_pos hpos
  have hc_zero : c₀ = 0 ∨ c₁ = 0 := by
    rcases mul_eq_zero.1 horth with h0' | h1'
    · exact Or.inl h0'
    · rcases mul_eq_zero.1 h1' with h1'' | hmeas0
      · exact Or.inr h1''
      · exact (hmeas_pos.ne' hmeas0).elim
  have hconst_zero : (GaussianH1.const (0 : ℝ) : GaussianH1 m Ω) = 0 := by
    apply GaussianH1.ext_value
    have hval0 : GaussianH1.value (0 : GaussianH1 m Ω) = 0 := map_zero (GaussianH1.valueL m Ω)
    rw [GaussianH1.value_const, hval0]
    apply Lp.ext
    filter_upwards [Lp.coeFn_const 2 ((gaussianMeasure m).restrict (Ω : Set _)) (0 : ℝ),
      Lp.coeFn_zero ℝ 2 ((gaussianMeasure m).restrict (Ω : Set _))] with x hx1 hx2
    exact hx1.trans hx2.symm
  rcases hc_zero with rfl | rfl
  · exact (heig0.1 (hc₀.trans hconst_zero))
  · exact (heig1.1 (hc₁.trans hconst_zero))

/-- On a nonempty connected bounded Lipschitz domain $\Omega \subseteq \mathbb{R}^m$ ($1 \le m$),
$\mu_1(\Omega) > 0$. -/
theorem neumannEigenvalue_one_pos_of_isBounded {m : ℕ} (hm : 1 ≤ m)
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin m))).Nonempty)
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (hLip : (Ω : Set (EuclideanSpace ℝ (Fin m))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin (m - 1))))
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin m)))) :
    0 < neumannEigenvalue m Ω 1 :=
  neumannEigenvalue_one_pos_of_isCompactOperator hm hne hconn
    (isCompactOperator_valueL_of_isBounded hm Ω hLip hb)

/-- Orthogonal Rayleigh lower bound: relative to an orthonormal Neumann eigenbasis
`(basis, μ, eigvec)` whose eigenvalues satisfy `μ k = neumannEigenvalue m Ω k`, any
$v \in H^1(\Omega, d\gamma_m)$ orthogonal to `eigvec 0, …, eigvec (k - 1)` satisfies
$\mu_k(\Omega) \int_\Omega v^2\,d\gamma_m \le \int_\Omega |\nabla v|^2\,d\gamma_m$. -/
theorem neumannEigenvalue_mul_norm_sq_le_of_orthogonal {m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    {basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 ((gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))))}
    {μ : ℕ → ℝ} {eigvec : ℕ → GaussianH1 m Ω}
    (hmono : Monotone μ)
    (hval : ∀ j, GaussianH1.value (eigvec j) = basis j)
    (heig : ∀ j (v : GaussianH1 m Ω),
      gaussianDirichletBilin m Ω (eigvec j) v = μ j * gaussianL2Bilin m Ω (eigvec j) v)
    (k : ℕ) (v : GaussianH1 m Ω)
    (hortho : ∀ j < k, ⟪GaussianH1.value v, GaussianH1.value (eigvec j)⟫_ℝ = 0) :
    neumannEigenvalue m Ω k * ‖GaussianH1.value v‖ ^ 2 ≤ ‖GaussianH1.gradient v‖ ^ 2 := by
  rw [neumannEigenvalue_eq_of_hilbertBasis hmono hval heig k]
  refine mul_norm_value_sq_le_norm_gradient_sq_of_ortho hmono hval heig k v fun i hi ↦ ?_
  rw [← hval i, real_inner_comm]
  exact hortho i hi

/-- Orthogonal Rayleigh infimum characterization: relative to an orthonormal Neumann eigenbasis
`(basis, μ, eigvec)`, `neumannEigenvalue m Ω k` is the infimum of `neumannRayleigh m Ω u` over
nonzero $u \in H^1(\Omega, d\gamma_m)$ orthogonal in $L^2(\Omega, d\gamma_m)$ to
`eigvec 0, …, eigvec (k - 1)`. -/
theorem neumannEigenvalue_eq_sInf_ortho {m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    {basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 ((gaussianMeasure m).restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))))}
    {μ : ℕ → ℝ} {eigvec : ℕ → GaussianH1 m Ω}
    (hmono : Monotone μ)
    (hval : ∀ j, GaussianH1.value (eigvec j) = basis j)
    (heig : ∀ j (v : GaussianH1 m Ω),
      gaussianDirichletBilin m Ω (eigvec j) v = μ j * gaussianL2Bilin m Ω (eigvec j) v)
    (k : ℕ) :
    neumannEigenvalue m Ω k =
      sInf {r : ℝ | ∃ u : GaussianH1 m Ω, u ≠ 0 ∧
        (∀ j < k, ⟪GaussianH1.value u, GaussianH1.value (eigvec j)⟫_ℝ = 0) ∧
        r = neumannRayleigh m Ω u} := by
  have heigvec_ne : eigvec k ≠ 0 := by
    intro h0
    have hnorm := basis.orthonormal.1 k
    rw [← hval k, h0, ← GaussianH1.valueL_apply, map_zero, norm_zero] at hnorm
    exact one_ne_zero hnorm.symm
  have hmem : neumannEigenvalue m Ω k ∈
      {r : ℝ | ∃ u : GaussianH1 m Ω, u ≠ 0 ∧
        (∀ j < k, ⟪GaussianH1.value u, GaussianH1.value (eigvec j)⟫_ℝ = 0) ∧
        r = neumannRayleigh m Ω u} := by
    refine ⟨eigvec k, heigvec_ne, fun j hj ↦ ?_, ?_⟩
    · rw [hval k, hval j, basis.orthonormal.2 (by omega)]
    · rw [neumannRayleigh_def, ← gaussianDirichletBilin_self, ← gaussianL2Bilin_self,
        heig k (eigvec k), gaussianL2Bilin_self, hval k, basis.orthonormal.1 k, one_pow,
        mul_one, div_one, neumannEigenvalue_eq_of_hilbertBasis hmono hval heig k]
  refine le_antisymm (le_csInf ⟨_, hmem⟩ ?_) (csInf_le ⟨0, ?_⟩ hmem)
  · rintro r ⟨u, hu_ne, hortho, rfl⟩
    have hpos : 0 < ‖GaussianH1.value u‖ ^ 2 :=
      sq_pos_of_ne_zero (norm_ne_zero_iff.2 fun h0 ↦
        hu_ne (GaussianH1.ext_value (h0.trans (map_zero (GaussianH1.valueL m Ω)).symm)))
    rw [neumannRayleigh_def, le_div_iff₀ hpos]
    exact neumannEigenvalue_mul_norm_sq_le_of_orthogonal hmono hval heig k u hortho
  · rintro r ⟨u, -, -, rfl⟩
    rw [neumannRayleigh_def]
    positivity

/-- Variational characterization of the first nonzero eigenvalue $\mu_1(\Omega)$ as the infimum of
the Rayleigh quotient over nonzero $u \in H^1(\Omega, d\gamma_m)$ with zero Gaussian mean
$\int_\Omega u\,d\gamma_m = 0$. -/
theorem neumannEigenvalue_one_eq_sInf_meanZero {m : ℕ} (hm : 1 ≤ m)
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin m))).Nonempty)
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (hK : IsCompactOperator (GaussianH1.valueL m Ω)) :
    neumannEigenvalue m Ω 1 =
      sInf {r : ℝ | ∃ u : GaussianH1 m Ω, u ≠ 0 ∧
        ⟪GaussianH1.value u, GaussianH1.value (GaussianH1.const (1 : ℝ))⟫_ℝ = 0 ∧
        r = neumannRayleigh m Ω u} := by
  obtain ⟨basis, μ, eigvec, _, hmono, _, hval, heig, hμ⟩ :=
    exists_neumannEigenbasis_of_isCompactOperator hm hne hK
  have heig_bilin : ∀ j v,
      gaussianDirichletBilin m Ω (eigvec j) v = μ j * gaussianL2Bilin m Ω (eigvec j) v :=
    fun j v ↦ (heig j).2 v
  have hμ0 : μ 0 = 0 := by
    have h := hμ 0
    rw [neumannEigenvalue_zero_eq_zero hne] at h
    exact h
  obtain ⟨_, c₀, hc₀⟩ := (isNeumannEigenpair_zero_iff hconn).1 (hμ0 ▸ heig 0)
  have hc₀_ne : c₀ ≠ 0 := by
    rintro rfl
    have hzero : (GaussianH1.const (0 : ℝ) : GaussianH1 m Ω) = 0 := by
      apply GaussianH1.ext_value
      have hval0 : GaussianH1.value (0 : GaussianH1 m Ω) = 0 := map_zero (GaussianH1.valueL m Ω)
      rw [GaussianH1.value_const, hval0]
      apply Lp.ext
      filter_upwards [Lp.coeFn_const 2 ((gaussianMeasure m).restrict (Ω : Set _)) (0 : ℝ),
        Lp.coeFn_zero ℝ 2 ((gaussianMeasure m).restrict (Ω : Set _))] with x hx1 hx2
      exact hx1.trans hx2.symm
    exact (heig 0).1 (hc₀.trans hzero)
  have hconst_smul :
      GaussianH1.value (GaussianH1.const c₀ : GaussianH1 m Ω) =
        c₀ • GaussianH1.value (GaussianH1.const (1 : ℝ) : GaussianH1 m Ω) := by
    have hconst : (GaussianH1.const c₀ : GaussianH1 m Ω) = c₀ • GaussianH1.const (1 : ℝ) := by
      apply GaussianH1.ext_value
      rw [GaussianH1.value_const, ← GaussianH1.valueL_apply, map_smul,
        GaussianH1.valueL_apply, GaussianH1.value_const]
      apply Lp.ext
      filter_upwards [Lp.coeFn_const 2 ((gaussianMeasure m).restrict (Ω : Set _)) c₀,
        Lp.coeFn_smul c₀ (Lp.const 2 ((gaussianMeasure m).restrict (Ω : Set _)) (1 : ℝ)),
        Lp.coeFn_const 2 ((gaussianMeasure m).restrict (Ω : Set _)) (1 : ℝ)]
        with x hx1 hx2 hx3
      rw [hx1, hx2, Pi.smul_apply, hx3, Function.const_apply, Function.const_apply, smul_eq_mul,
        mul_one]
    rw [← GaussianH1.valueL_apply, ← GaussianH1.valueL_apply, hconst, map_smul]
  have hortho_iff : ∀ u : GaussianH1 m Ω,
      (∀ j < 1, ⟪GaussianH1.value u, GaussianH1.value (eigvec j)⟫_ℝ = 0) ↔
        ⟪GaussianH1.value u, GaussianH1.value (GaussianH1.const (1 : ℝ))⟫_ℝ = 0 := by
    intro u
    constructor
    · intro h
      have h0 := h 0 zero_lt_one
      rw [hc₀, hconst_smul, real_inner_smul_right] at h0
      exact (mul_eq_zero.1 h0).resolve_left hc₀_ne
    · intro h j hj
      have hj0 : j = 0 := Nat.lt_one_iff.1 hj
      subst hj0
      rw [hc₀, hconst_smul, real_inner_smul_right, h, mul_zero]
  rw [neumannEigenvalue_eq_sInf_ortho hmono hval heig_bilin 1]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  constructor <;> rintro ⟨u, hu_ne, hortho, rfl⟩
  · exact ⟨u, hu_ne, (hortho_iff u).1 hortho, rfl⟩
  · exact ⟨u, hu_ne, (hortho_iff u).2 hortho, rfl⟩

end SpectralSequence

end Papers.arxiv_2503_15813

end

