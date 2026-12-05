module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebecca Maria Kuntz, Heinrich von Campe,
   Björn Malte Schäfer, "Rényi-Induced Information Geometry and Hartigan's Prior Family",
   arXiv:2506.12028v1, https://arxiv.org/abs/2506.12028v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12028.RenyiGeometry

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Generalized Vector Calculus and Dual Rényi–Laplace–Beltrami Operators

This module formalizes connection-induced vector-field divergences `connectionDiv`, the
Levi-Civita divergence formula in terms of `\sqrt{\det g}`, metric gradients `metricGrad`, and
generalized Laplace–Beltrami operators `laplaceBeltrami` on open parameter domains, specializes
them to Amari's `\alpha`-geometry and Rényi's `\rho`-geometry, proves the conformal invariance of
the Rényi Levi-Civita divergence `{}^{\mathrm{LC}, (\rho)}\mathrm{div} X =
{}^{\mathrm{LC}}\mathrm{div} X`, derives the dual Rényi–Laplace–Beltrami operators
`{}^{(\rho)}\Delta h = {}^{(m)}\Delta h + (\rho^{-1} - 1){}^{(e)}\Delta h` and
`{}^{(\rho^*)}\Delta h = {}^{(e)}\Delta h + (\rho^{-1} - 1){}^{(m)}\Delta h`, and proves that
for any `\rho \neq 1` there is no reparameterization `\rho(\alpha)` making `{}^{(\rho)}\Delta`
coincide with Amari's `\alpha`-Laplace–Beltrami operator `{}^{(\alpha)}\Delta`.

## Main declarations

- `Papers.arxiv_2506_12028.connectionDiv`,
  `Papers.arxiv_2506_12028.connectionDiv_eq_trace_openChristoffelConnection`,
  `Papers.arxiv_2506_12028.leviCivitaDiv_eq_metric_det`: Connection divergence of a vector field,
  agreement with the covariant-derivative trace `\sum_i e^i(\nabla_{e_i} X)`, and the Levi-Civita
  volume-density divergence formula.
- `Papers.arxiv_2506_12028.metricGrad`,
  `Papers.arxiv_2506_12028.laplaceBeltrami`: Metric gradient `(grad_g h)^i = g^{ij} \partial_j h`
  and generalized Laplace–Beltrami operator `\Delta_{g, \nabla} h = \mathrm{div}_\nabla
  (\mathrm{grad}_g h)`.
- `Papers.arxiv_2506_12028.alphaDiv_eq`,
  `Papers.arxiv_2506_12028.alphaLaplacian_eq`: Amari's `\alpha`-divergence of a vector field and
  `\alpha`-Laplace–Beltrami operator.
- `Papers.arxiv_2506_12028.renyiLCDiv_eq_fisherLCDiv`,
  `Papers.arxiv_2506_12028.renyiPrimalDiv_eq`,
  `Papers.arxiv_2506_12028.renyiDualDiv_eq`,
  `Papers.arxiv_2506_12028.renyiPrimalDiv_reparam_alpha`,
  `Papers.arxiv_2506_12028.renyiGrad_eq`,
  `Papers.arxiv_2506_12028.renyiPrimalLaplacian_eq`,
  `Papers.arxiv_2506_12028.renyiDualLaplacian_eq`,
  `Papers.arxiv_2506_12028.renyiPrimalLaplacian_ne_alphaLaplacian`: Conformal invariance of the
  Rényi Levi-Civita divergence, dual Rényi vector-field divergences, Rényi gradient scaling,
  dual Rényi–Laplace–Beltrami operators, and non-reparameterizability against `{}^{(\alpha)}\Delta`.

## Source correspondence

- `renyi_volume_forms.tex`:
  - Section 3.1: `connectionDiv`,
    `connectionDiv_eq_trace_openChristoffelConnection`, `leviCivitaDiv_eq_metric_det`,
    `metricGrad`, `laplaceBeltrami`.
  - Section 3.2:
    `alphaDiv`, `alphaDiv_eq`, `alphaLaplacian`, `alphaLaplacian_eq`.
  - Section 3.3: `renyiLCDiv_eq_fisherLCDiv`, `renyiPrimalDiv_eq`,
    `renyiDualDiv_eq`, `renyiPrimalDiv_reparam_alpha`, `renyiGrad_eq`,
    `renyiPrimalLaplacian_eq`, `renyiDualLaplacian_eq`, `renyiPrimalLaplacian_ne_alphaLaplacian`.
-/

public section

noncomputable section

open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal NNReal Topology ContDiff Manifold Matrix

namespace Papers.arxiv_2506_12028

section LaplaceBeltrami

variable {n : ℕ}

/-! ### Generalized Vector Calculus: Connection Divergence, Gradient, and Laplacian -/

/-- Divergence of a coordinate vector field `X = X^i \partial_i` with respect to an affine
connection with second-kind Christoffel symbols `\Gamma^k_{ij}`:
`\mathrm{div}_\nabla X(\theta) = \sum_i \partial_i X^i(\theta) + \sum_{i, k}
\Gamma^i_{ik}(\theta) X^k(\theta)`. -/
@[expose] def connectionDiv (Γ : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → Fin n → ℝ)
    (X : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ i : Fin n, coordPartial i (fun x ↦ X x i) θ) +
    ∑ i : Fin n, ∑ k : Fin n, Γ θ i k i * X θ k

theorem connectionDiv_def (Γ : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → Fin n → ℝ)
    (X : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    connectionDiv Γ X θ =
      (∑ i : Fin n, coordPartial i (fun x ↦ X x i) θ) +
        ∑ i : Fin n, ∑ k : Fin n, Γ θ i k i * X θ k :=
  rfl

/-- `connectionDiv Γ X θ` equals the trace `\sum_i e^i(\nabla_{e_i} X)` of the covariant
derivative `openChristoffelConnection Θ Γ`. -/
theorem connectionDiv_eq_trace_openChristoffelConnection
    (Θ : Opens (EuclideanSpace ℝ (Fin n)))
    (Γ : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → Fin n → ℝ)
    (X : EuclideanSpace ℝ (Fin n) → Fin n → ℝ)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ Θ) :
    let Xfield : Π x : Θ, TangentSpace (𝓡 n) x :=
      fun x ↦ ∑ j : Fin n, X x.1 j • openCoordVecField Θ j x
    ∑ i : Fin n, openCoordCoframe ⟨θ, hθ⟩ i
      ((openChristoffelConnection Θ Γ Xfield ⟨θ, hθ⟩)
        (openCoordVecField Θ i ⟨θ, hθ⟩)) =
      connectionDiv Γ X θ := by
  intro Xfield
  have hcoord : ∀ x : Θ, ∀ j : Fin n,
      (openTangentEquiv x (Xfield x)).ofLp j = X x.1 j := by
    intro x j
    simp [Xfield, openTangentEquiv_openCoordVecField, coordVec_ofLp]
  rw [connectionDiv_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [openCoordCoframe_apply, openTangentEquiv_openChristoffelConnection,
    openTangentEquiv_openCoordVecField]
  have hev : (fun z ↦ (extendOpenVecField Xfield z).ofLp i) =ᶠ[𝓝 θ] fun z ↦ X z i := by
    filter_upwards [Θ.isOpen.mem_nhds hθ] with z hz
    rw [show extendOpenVecField Xfield z = openTangentEquiv ⟨z, hz⟩ (Xfield ⟨z, hz⟩) from
      extendOpenVecField_eq_of_mem Xfield ⟨z, hz⟩]
    exact hcoord ⟨z, hz⟩ i
  have h1 : fderiv ℝ (fun z ↦ (extendOpenVecField Xfield z).ofLp i) θ (coordVec i) =
      coordPartial i (fun x ↦ X x i) θ := by
    rw [← coordPartial_def, coordPartial_congr hev]
  have h2 : (∑ i' : Fin n, ∑ k : Fin n,
      (coordVec i).ofLp i' * (openTangentEquiv ⟨θ, hθ⟩ (Xfield ⟨θ, hθ⟩)).ofLp k *
        Γ θ i' k i) =
      ∑ k : Fin n, Γ θ i k i * X θ k := by
    simp only [coordVec_ofLp, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hcoord ⟨θ, hθ⟩]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h1, h2]

private lemma differentiableAt_finset_prod {s : Finset (Fin n)}
    {f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {θ : EuclideanSpace ℝ (Fin n)}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) θ) :
    DifferentiableAt ℝ (fun x ↦ ∏ i ∈ s, f i x) θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfn : (fun x ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x := by
      funext x; exact Finset.prod_insert ha
    rw [hfn]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma differentiableAt_matrix_det
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {θ : EuclideanSpace ℝ (Fin n)}
    (hg : ∀ i j, DifferentiableAt ℝ (fun x ↦ g x i j) θ) :
    DifferentiableAt ℝ (fun x ↦ (g x).det) θ := by
  have hexp : (fun x ↦ (g x).det) = fun x ↦ ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, g x (σ i) i := by
    funext x; rw [Matrix.det_apply]; simp [Units.smul_def]
  rw [hexp]
  exact DifferentiableAt.fun_sum fun σ _ ↦
    (differentiableAt_const _).mul (differentiableAt_finset_prod fun i _ ↦ hg (σ i) i)

/-- **Levi-Civita divergence formula in terms of `\sqrt{\det g}`**:
`\mathrm{div}_{\mathrm{LC}}(g)\,X(\theta) = \frac{1}{\sqrt{\det g(\theta)}} \sum_j
\partial_j (\sqrt{\det g(\cdot)} X^j(\cdot))(\theta)`. -/
theorem leviCivitaDiv_eq_metric_det
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hg_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun θ ↦ g θ i j) U)
    (hg_pos : ∀ θ ∈ U, (g θ).PosDef)
    {X : EuclideanSpace ℝ (Fin n) → Fin n → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ U)
    (hX : ∀ j, DifferentiableAt ℝ (fun x ↦ X x j) θ) :
    connectionDiv (leviCivitaChristoffel2 g) X θ =
      (1 / Real.sqrt (g θ).det) *
        ∑ j : Fin n, coordPartial j (fun x ↦ Real.sqrt (g x).det * X x j) θ := by
  classical
  have hdet_pos : ∀ x ∈ U, 0 < (g x).det := fun x hx ↦ (hg_pos x hx).det_pos
  have hsqrt_pos : 0 < Real.sqrt (g θ).det := Real.sqrt_pos.mpr (hdet_pos θ hθ)
  have hg_diff_at : ∀ a b, DifferentiableAt ℝ (fun x ↦ g x a b) θ := fun a b ↦
    ((hg_smooth a b).differentiableOn (by simp) θ hθ).differentiableAt (hU.mem_nhds hθ)
  have hsqrt_diff : DifferentiableAt ℝ (fun x ↦ Real.sqrt (g x).det) θ :=
    ((Real.hasDerivAt_sqrt (hdet_pos θ hθ).ne').comp_hasFDerivAt θ
      (differentiableAt_matrix_det hg_diff_at).hasFDerivAt).differentiableAt
  let g' : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ :=
    fun x ↦ if hx : x ∈ U then g x else 1
  have hg'_ev : g' =ᶠ[𝓝 θ] g := by
    filter_upwards [hU.mem_nhds hθ] with x hx
    exact dite_eq_left hx
  have hg'_sym : ∀ x, (g' x).IsSymm := fun x ↦ by
    dsimp only [g']
    split_ifs with hx
    · exact (hg_pos x hx).isHermitian
    · exact Matrix.isSymm_one
  have hg'_diff : ∀ a b, DifferentiableAt ℝ (fun x ↦ g' x a b) θ := fun a b ↦
    (hg_diff_at a b).congr_of_eventuallyEq (hg'_ev.mono fun _ hx ↦ by simp only [hx])
  have hg'_pos : (g' θ).PosDef := by
    have : g' θ = g θ := dite_eq_left hθ
    rw [this]; exact hg_pos θ hθ
  have hlc_eq : ∀ i k, leviCivitaChristoffel2 g θ i k i = leviCivitaChristoffel2 g' θ i k i := by
    intro i k
    have hgθ : g' θ = g θ := dite_eq_left hθ
    have hcp : ∀ a b c, coordPartial a (fun x ↦ g' x b c) θ =
        coordPartial a (fun x ↦ g x b c) θ := fun a b c ↦
      coordPartial_congr (hg'_ev.mono fun _ hx ↦ by simp only [hx])
    simp only [leviCivitaChristoffel2_def, raiseChristoffel_def, leviCivitaChristoffel1_def,
      hgθ, hcp]
  rw [connectionDiv_def, Finset.mul_sum]
  have htrace : (∑ i : Fin n, ∑ k : Fin n, leviCivitaChristoffel2 g θ i k i * X θ k) =
      ∑ j : Fin n, (1 / Real.sqrt (g θ).det) *
        (coordPartial j (fun x ↦ Real.sqrt (g x).det) θ * X θ j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [hlc_eq, leviCivitaChristoffel2_symm hg'_sym θ _ j]
    rw [← Finset.sum_mul, (sum_leviCivitaChristoffel2_self j hg'_sym hg'_diff hg'_pos).2]
    have hlog_ev : (fun x ↦ Real.log (Real.sqrt ((g' x).det))) =ᶠ[𝓝 θ]
        fun x ↦ Real.log (Real.sqrt ((g x).det)) :=
      hg'_ev.mono fun _ hx ↦ by simp only [hx]
    rw [coordPartial_congr hlog_ev, coordPartial_log j hsqrt_diff hsqrt_pos.ne']
    field_simp [hsqrt_pos.ne']
  rw [htrace, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coordPartial_mul j hsqrt_diff (hX j)]
  field_simp [hsqrt_pos.ne']
  ring

/-- Metric gradient of a scalar function `h` with respect to a matrix metric `g`:
`(\mathrm{grad}_g h)^i(\theta) = \sum_j g^{ij}(\theta) \partial_j h(\theta)`. -/
@[expose] def metricGrad (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (θ : EuclideanSpace ℝ (Fin n)) (i : Fin n) : ℝ :=
  ∑ j : Fin n, (g θ)⁻¹ i j * coordPartial j h θ

theorem metricGrad_def (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (θ : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    metricGrad g h θ i = ∑ j : Fin n, (g θ)⁻¹ i j * coordPartial j h θ :=
  rfl

/-- Generalized Laplace–Beltrami operator of `(g, \nabla)` on scalar functions `h`:
`\Delta_{g, \nabla} h(\theta) = \mathrm{div}_\nabla (\mathrm{grad}_g h)(\theta)`. -/
@[expose] def laplaceBeltrami
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (Γ : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → Fin n → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  connectionDiv Γ (metricGrad g h) θ

theorem laplaceBeltrami_def
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (Γ : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → Fin n → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    laplaceBeltrami g Γ h θ = connectionDiv Γ (metricGrad g h) θ :=
  rfl

/-! ### Amari's $\alpha$-Divergence of Vector Fields and $\alpha$-Laplace–Beltrami Operator -/

section StatisticalOperators

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
variable (M : RegularStatisticalModel n Y μ)

/-- Exponential-connection divergence `{}^{(e)}\mathrm{div} X`. -/
@[expose] def expDiv (X : EuclideanSpace ℝ (Fin n) → Fin n → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  connectionDiv (fun x i j k ↦ M.expChristoffel2 x k i j) X θ

/-- Mixture-connection divergence `{}^{(m)}\mathrm{div} X`. -/
@[expose] def mixDiv (X : EuclideanSpace ℝ (Fin n) → Fin n → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  connectionDiv (fun x i j k ↦ M.mixChristoffel2 x k i j) X θ

/-- Levi-Civita divergence `{}^{\mathrm{LC}}\mathrm{div} X` of the Fisher metric. -/
@[expose] def lcDiv (X : EuclideanSpace ℝ (Fin n) → Fin n → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  connectionDiv (leviCivitaChristoffel2 M.fisherMatrix) X θ

/-- Amari's `\alpha`-divergence of a vector field `{}^{(\alpha)}\mathrm{div} X`. -/
@[expose] def alphaDiv (α : ℝ) (X : EuclideanSpace ℝ (Fin n) → Fin n → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  connectionDiv
    (fun x i j k ↦ M.expChristoffel2 x k i j + ((1 - α) / 2) * M.amariChentsov2 x k i j) X θ

/-- Decomposition of Amari's `\alpha`-divergence of a vector field:
`{}^{(\alpha)}\mathrm{div} X = \frac{1 - \alpha}{2} {}^{(m)}\mathrm{div} X +
\frac{1 + \alpha}{2} {}^{(e)}\mathrm{div} X`. -/
theorem alphaDiv_eq (α : ℝ) (X : EuclideanSpace ℝ (Fin n) → Fin n → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    alphaDiv M α X θ =
      ((1 - α) / 2) * mixDiv M X θ + ((1 + α) / 2) * expDiv M X θ := by
  have hmix : ∀ (z : EuclideanSpace ℝ (Fin n)) (a b c : Fin n),
      M.mixChristoffel2 z a b c = M.expChristoffel2 z a b c + M.amariChentsov2 z a b c :=
    fun z a b c ↦ by linarith [M.mixChristoffel2_sub_expChristoffel2 z a b c]
  simp only [alphaDiv, mixDiv, expDiv, connectionDiv_def, hmix, mul_add]
  have hsum : (∑ i : Fin n, ∑ k : Fin n,
      (M.expChristoffel2 θ i i k + (1 - α) / 2 * M.amariChentsov2 θ i i k) * X θ k) =
      ((1 - α) / 2) * (∑ i : Fin n, ∑ k : Fin n,
        (M.expChristoffel2 θ i i k + M.amariChentsov2 θ i i k) * X θ k) +
      ((1 + α) / 2) * (∑ i : Fin n, ∑ k : Fin n, M.expChristoffel2 θ i i k * X θ k) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  linear_combination
    (∑ i : Fin n, coordPartial i (fun x ↦ X x i) θ) *
      (by ring : (1 : ℝ) = (1 - α) / 2 + (1 + α) / 2) + hsum

/-- Exponential Laplace–Beltrami operator `{}^{(e)}\Delta h`. -/
@[expose] def expLaplacian (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  laplaceBeltrami M.fisherMatrix (fun x i j k ↦ M.expChristoffel2 x k i j) h θ

/-- Mixture Laplace–Beltrami operator `{}^{(m)}\Delta h`. -/
@[expose] def mixLaplacian (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  laplaceBeltrami M.fisherMatrix (fun x i j k ↦ M.mixChristoffel2 x k i j) h θ

/-- Fisher Levi-Civita Laplace–Beltrami operator `{}^{\mathrm{LC}}\Delta h`. -/
@[expose] def lcLaplacian (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  laplaceBeltrami M.fisherMatrix (leviCivitaChristoffel2 M.fisherMatrix) h θ

/-- Amari's `\alpha`-Laplace–Beltrami operator `{}^{(\alpha)}\Delta h`. -/
@[expose] def alphaLaplacian (α : ℝ) (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  laplaceBeltrami M.fisherMatrix
    (fun x i j k ↦ M.expChristoffel2 x k i j + ((1 - α) / 2) * M.amariChentsov2 x k i j) h θ

/-- **Amari's `\alpha`-Laplace–Beltrami operator identity**:
`{}^{(\alpha)}\Delta h = {}^{\mathrm{LC}}\Delta h - \frac{\alpha}{2}({}^{(m)}\Delta h -
{}^{(e)}\Delta h) = \frac{1 + \alpha}{2} {}^{(e)}\Delta h + \frac{1 - \alpha}{2}
{}^{(m)}\Delta h`. -/
theorem alphaLaplacian_eq (α : ℝ) (h : EuclideanSpace ℝ (Fin n) → ℝ)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain) :
    alphaLaplacian M α h θ =
      lcLaplacian M h θ - (α / 2) * (mixLaplacian M h θ - expLaplacian M h θ) ∧
    alphaLaplacian M α h θ =
      ((1 + α) / 2) * expLaplacian M h θ + ((1 - α) / 2) * mixLaplacian M h θ := by
  have h2 : alphaLaplacian M α h θ =
      ((1 + α) / 2) * expLaplacian M h θ + ((1 - α) / 2) * mixLaplacian M h θ := by
    rw [alphaLaplacian, laplaceBeltrami_def]
    change alphaDiv M α (metricGrad M.fisherMatrix h) θ = _
    rw [alphaDiv_eq]
    simp only [expLaplacian, mixLaplacian, laplaceBeltrami_def, expDiv, mixDiv]
    ring
  refine ⟨?_, h2⟩
  have hmix : ∀ (z : EuclideanSpace ℝ (Fin n)) (a b c : Fin n),
      M.mixChristoffel2 z a b c = M.expChristoffel2 z a b c + M.amariChentsov2 z a b c :=
    fun z a b c ↦ by linarith [M.mixChristoffel2_sub_expChristoffel2 z a b c]
  have hlc : lcLaplacian M h θ =
      (1 / 2 : ℝ) * expLaplacian M h θ + (1 / 2 : ℝ) * mixLaplacian M h θ := by
    simp only [lcLaplacian, expLaplacian, mixLaplacian, laplaceBeltrami_def, connectionDiv_def,
      leviCivitaChristoffel2_def, raiseChristoffel_def,
      RegularStatisticalModel.expChristoffel2_apply, hmix,
      RegularStatisticalModel.amariChentsov2_apply, mul_add]
    have hsum : (∑ i : Fin n, ∑ k : Fin n,
        (∑ l : Fin n, (M.fisherMatrix θ)⁻¹ i l *
          leviCivitaChristoffel1 M.fisherMatrix θ i k l) *
          metricGrad M.fisherMatrix h θ k) =
        (1 / 2 : ℝ) * (∑ i : Fin n, ∑ k : Fin n,
          (∑ l : Fin n, (M.fisherMatrix θ)⁻¹ i l * M.expChristoffel1 θ i k l) *
            metricGrad M.fisherMatrix h θ k) +
        (1 / 2 : ℝ) * (∑ i : Fin n, ∑ k : Fin n,
          ((∑ l : Fin n, (M.fisherMatrix θ)⁻¹ i l * M.expChristoffel1 θ i k l) +
            ∑ l : Fin n, (M.fisherMatrix θ)⁻¹ i l * M.amariChentsov1 θ i k l) *
            metricGrad M.fisherMatrix h θ k) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hmid : (∑ l : Fin n, (M.fisherMatrix θ)⁻¹ i l *
          leviCivitaChristoffel1 M.fisherMatrix θ i k l) =
          (∑ l : Fin n, (M.fisherMatrix θ)⁻¹ i l * M.expChristoffel1 θ i k l) +
            (1 / 2 : ℝ) * ∑ l : Fin n, (M.fisherMatrix θ)⁻¹ i l * M.amariChentsov1 θ i k l := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [(kl_leviCivita_midpoint M hθ i k l).2.2]; ring
      rw [hmid]; ring
    linear_combination
      (∑ i : Fin n, coordPartial i (fun x ↦ metricGrad M.fisherMatrix h x i) θ) *
        (by ring : (1 : ℝ) = 1 / 2 + 1 / 2) + hsum
  rw [h2, hlc]; ring

/-! ### Conformal Invariance of Rényi LC Divergence and Dual Rényi–Laplace–Beltrami Operators -/

/-- **Conformal invariance of the Rényi Levi-Civita divergence**: for `\rho > 0`, the
Levi-Civita divergence of the
Rényi metric `{}^{(\rho)} g = \rho {}^{\mathrm{F}} g` equals the Fisher Levi-Civita divergence
`{}^{\mathrm{LC}}\mathrm{div} X`. -/
theorem renyiLCDiv_eq_fisherLCDiv {ρ : ℝ} (hρ_pos : 0 < ρ)
    (X : EuclideanSpace ℝ (Fin n) → Fin n → ℝ)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain)
    (hX : ∀ j, DifferentiableAt ℝ (fun x ↦ X x j) θ) :
    connectionDiv (leviCivitaChristoffel2 (fun x ↦ ρ • M.fisherMatrix x)) X θ =
      lcDiv M X θ := by
  have hcd_entry : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ M.fisherMatrix x i j) M.domain :=
    fun i j ↦ contDiffOn_pi.mp (contDiffOn_pi.mp M.contDiffOn_fisherMatrix i) j
  rw [leviCivitaDiv_eq_metric_det (g := fun x ↦ ρ • M.fisherMatrix x) M.domain.isOpen
      (fun i j ↦ contDiffOn_const.mul (hcd_entry i j))
      (fun _ hx ↦ (M.fisherMatrix_posDef hx).smul hρ_pos) hθ hX,
    lcDiv, leviCivitaDiv_eq_metric_det (g := M.fisherMatrix) M.domain.isOpen
      hcd_entry (fun _ hx ↦ M.fisherMatrix_posDef hx) hθ hX]
  have hdet_pos : 0 < (M.fisherMatrix θ).det := (M.fisherMatrix_posDef hθ).det_pos
  have hsqrt_f_pos : 0 < Real.sqrt (M.fisherMatrix θ).det := Real.sqrt_pos.mpr hdet_pos
  have hpow_pos : 0 < ρ ^ n := pow_pos hρ_pos n
  have hsqrt_p_pos : 0 < Real.sqrt (ρ ^ n) := Real.sqrt_pos.mpr hpow_pos
  have hdet_eq : ∀ x : EuclideanSpace ℝ (Fin n),
      (ρ • M.fisherMatrix x).det = ρ ^ n * (M.fisherMatrix x).det := fun x ↦ by
    rw [Matrix.det_smul, Fintype.card_fin]
  have hsqrt_eq : ∀ x : EuclideanSpace ℝ (Fin n),
      Real.sqrt ((ρ • M.fisherMatrix x).det) =
        Real.sqrt (ρ ^ n) * Real.sqrt (M.fisherMatrix x).det := fun x ↦ by
    rw [hdet_eq, Real.sqrt_mul hpow_pos.le]
  rw [hsqrt_eq θ, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfun : (fun x ↦ Real.sqrt ((ρ • M.fisherMatrix x).det) * X x j) =
      fun x ↦ Real.sqrt (ρ ^ n) * (Real.sqrt (M.fisherMatrix x).det * X x j) := by
    ext x; rw [hsqrt_eq x, mul_assoc]
  rw [hfun, coordPartial_smul]
  field_simp [hsqrt_p_pos.ne', hsqrt_f_pos.ne']

/-- Rényi primal divergence of a vector field `{}^{(\rho)}\mathrm{div} X`. -/
@[expose] def renyiPrimalDiv (ρ : ℝ) (X : EuclideanSpace ℝ (Fin n) → Fin n → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  connectionDiv (fun x i j k ↦ M.expChristoffel2 x k i j + ρ * M.amariChentsov2 x k i j) X θ

/-- Rényi dual divergence of a vector field `{}^{(\rho^*)}\mathrm{div} X`. -/
@[expose] def renyiDualDiv (ρ : ℝ) (X : EuclideanSpace ℝ (Fin n) → Fin n → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  connectionDiv
    (fun x i j k ↦ M.expChristoffel2 x k i j + (1 - ρ) * M.amariChentsov2 x k i j) X θ

/-- **Dual Rényi vector-field divergences**:
`{}^{(\rho)}\mathrm{div} X = \rho \cdot {}^{(m)}\mathrm{div} X + (1 - \rho)
{}^{(e)}\mathrm{div} X` and
`{}^{(\rho^*)}\mathrm{div} X = \rho \cdot {}^{(e)}\mathrm{div} X + (1 - \rho)
{}^{(m)}\mathrm{div} X`. -/
theorem renyiDualDivs_eq (ρ : ℝ) (X : EuclideanSpace ℝ (Fin n) → Fin n → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    renyiPrimalDiv M ρ X θ = ρ * mixDiv M X θ + (1 - ρ) * expDiv M X θ ∧
    renyiDualDiv M ρ X θ = ρ * expDiv M X θ + (1 - ρ) * mixDiv M X θ := by
  have hmix : ∀ (z : EuclideanSpace ℝ (Fin n)) (a b c : Fin n),
      M.mixChristoffel2 z a b c = M.expChristoffel2 z a b c + M.amariChentsov2 z a b c :=
    fun z a b c ↦ by linarith [M.mixChristoffel2_sub_expChristoffel2 z a b c]
  refine ⟨?_, ?_⟩
  · simp only [renyiPrimalDiv, mixDiv, expDiv, connectionDiv_def, hmix, mul_add]
    have hsum : (∑ i : Fin n, ∑ k : Fin n,
        (M.expChristoffel2 θ i i k + ρ * M.amariChentsov2 θ i i k) * X θ k) =
        ρ * (∑ i : Fin n, ∑ k : Fin n,
          (M.expChristoffel2 θ i i k + M.amariChentsov2 θ i i k) * X θ k) +
        (1 - ρ) * (∑ i : Fin n, ∑ k : Fin n, M.expChristoffel2 θ i i k * X θ k) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    linear_combination
      (∑ i : Fin n, coordPartial i (fun x ↦ X x i) θ) * (by ring : (1 : ℝ) = ρ + (1 - ρ)) + hsum
  · simp only [renyiDualDiv, mixDiv, expDiv, connectionDiv_def, hmix, mul_add]
    have hsum : (∑ i : Fin n, ∑ k : Fin n,
        (M.expChristoffel2 θ i i k + (1 - ρ) * M.amariChentsov2 θ i i k) * X θ k) =
        ρ * (∑ i : Fin n, ∑ k : Fin n, M.expChristoffel2 θ i i k * X θ k) +
        (1 - ρ) * (∑ i : Fin n, ∑ k : Fin n,
          (M.expChristoffel2 θ i i k + M.amariChentsov2 θ i i k) * X θ k) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    linear_combination
      (∑ i : Fin n, coordPartial i (fun x ↦ X x i) θ) * (by ring : (1 : ℝ) = ρ + (1 - ρ)) + hsum

/-- Reparametrizing `\rho(\alpha) = \frac{1 - \alpha}{2}` identifies the Rényi vector-field
divergence `{}^{(\rho)}\mathrm{div} X` with Amari's `{}^{(\alpha)}\mathrm{div} X`. -/
theorem renyiPrimalDiv_reparam_alpha (α : ℝ) (X : EuclideanSpace ℝ (Fin n) → Fin n → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    renyiPrimalDiv M ((1 - α) / 2) X θ = alphaDiv M α X θ :=
  rfl

/-- **Rényi gradient scaling**: for `\rho \neq 0`,
`({}^{(\rho)}\mathrm{grad} h)^i = \rho^{-1} \cdot ({}^{\mathrm{F}}\mathrm{grad}
h)^i`. -/
theorem renyiGrad_eq {ρ : ℝ} (hρ0 : ρ ≠ 0) (h : EuclideanSpace ℝ (Fin n) → ℝ)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain) (i : Fin n) :
    metricGrad (fun x ↦ ρ • M.fisherMatrix x) h θ i =
      ρ⁻¹ * metricGrad M.fisherMatrix h θ i := by
  have hinv : (ρ • M.fisherMatrix θ)⁻¹ = ρ⁻¹ • (M.fisherMatrix θ)⁻¹ := by
    have hunit : IsUnit (M.fisherMatrix θ).det :=
      (M.fisherMatrix_posDef hθ).det_pos.ne'.isUnit
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hρ0, one_smul,
      Matrix.mul_nonsing_inv _ hunit]
  simp only [metricGrad_def, hinv, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Primal Rényi–Laplace–Beltrami operator `{}^{(\rho)}\Delta h`. -/
@[expose] def renyiPrimalLaplacian (ρ : ℝ) (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  laplaceBeltrami (fun x ↦ ρ • M.fisherMatrix x)
    (fun x i j k ↦ M.expChristoffel2 x k i j + ρ * M.amariChentsov2 x k i j) h θ

/-- Dual Rényi–Laplace–Beltrami operator `{}^{(\rho^*)}\Delta h`. -/
@[expose] def renyiDualLaplacian (ρ : ℝ) (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  laplaceBeltrami (fun x ↦ ρ • M.fisherMatrix x)
    (fun x i j k ↦ M.expChristoffel2 x k i j + (1 - ρ) * M.amariChentsov2 x k i j) h θ

/-- Rényi Levi-Civita Laplace–Beltrami operator `{}^{\mathrm{LC}, (\rho)}\Delta h`. -/
@[expose] def renyiLCLaplacian (ρ : ℝ) (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  laplaceBeltrami (fun x ↦ ρ • M.fisherMatrix x)
    (leviCivitaChristoffel2 (fun x ↦ ρ • M.fisherMatrix x)) h θ

private lemma connectionDiv_const_mul
    (Γ : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → Fin n → ℝ)
    (c : ℝ) (X : EuclideanSpace ℝ (Fin n) → Fin n → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    connectionDiv Γ (fun x i ↦ c * X x i) θ = c * connectionDiv Γ X θ := by
  simp only [connectionDiv_def, mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ coordPartial_smul i c (fun x ↦ X x i) θ
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

private lemma diffAt_metricGrad_fisher
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain)
    (hh : ContDiffOn ℝ (2 : ℕ) h M.domain) (i : Fin n) :
    DifferentiableAt ℝ (fun x ↦ metricGrad M.fisherMatrix h x i) θ := by
  have hdet_pos : ∀ x ∈ M.domain, 0 < (M.fisherMatrix x).det :=
    fun _ hx ↦ (M.fisherMatrix_posDef hx).det_pos
  refine DifferentiableAt.fun_sum fun j _ ↦ ?_
  have hinv_ij : DifferentiableAt ℝ (fun x ↦ (M.fisherMatrix x)⁻¹ i j) θ := by
    have hcd_ij : ContDiffOn ℝ ∞ (fun x ↦ (M.fisherMatrix x)⁻¹ i j) M.domain :=
      contDiffOn_matrix_inv_entry
        (fun a b ↦ contDiffOn_pi.mp (contDiffOn_pi.mp M.contDiffOn_fisherMatrix a) b)
        (fun x hx ↦ (hdet_pos x hx).ne') i j
    exact ((hcd_ij.differentiableOn (by simp)) θ hθ).differentiableAt
      (M.domain.isOpen.mem_nhds hθ)
  have hdh : DifferentiableAt ℝ (coordPartial j h) θ := by
    have hhAt : ContDiffAt ℝ 2 h θ := (hh θ hθ).contDiffAt (M.domain.isOpen.mem_nhds hθ)
    have hfn : coordPartial j h = fun x ↦ fderiv ℝ h x (coordVec j) := funext (coordPartial_def j h)
    rw [hfn]
    have hcd_j : ContDiffAt ℝ 1 (fun x ↦ fderiv ℝ h x (coordVec j)) θ :=
      (hhAt.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := coordVec j))
    exact hcd_j.differentiableAt (by simp)
  exact hinv_ij.mul hdh

/-- **Dual Rényi–Laplace–Beltrami operators and Levi-Civita scaling**: for `\rho \neq 0` and a
`C^2` function `h`,
- `{}^{(\rho)}\Delta h = {}^{(m)}\Delta h + (\rho^{-1} - 1) {}^{(e)}\Delta h`,
- `{}^{(\rho^*)}\Delta h = {}^{(e)}\Delta h + (\rho^{-1} - 1) {}^{(m)}\Delta h`,
- at `\rho = 1`, `{}^{(1)}\Delta h = {}^{(m)}\Delta h`,
- for `\rho > 0`, `{}^{\mathrm{LC}, (\rho)}\Delta h = \rho^{-1} {}^{\mathrm{LC}}\Delta h`. -/
theorem renyiLaplacians_eq {ρ : ℝ} (hρ_pos : 0 < ρ)
    {h : EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain)
    (hh : ContDiffOn ℝ (2 : ℕ) h M.domain) :
    renyiPrimalLaplacian M ρ h θ =
      mixLaplacian M h θ + (ρ⁻¹ - 1) * expLaplacian M h θ ∧
    renyiDualLaplacian M ρ h θ =
      expLaplacian M h θ + (ρ⁻¹ - 1) * mixLaplacian M h θ ∧
    renyiPrimalLaplacian M 1 h θ = mixLaplacian M h θ ∧
    renyiLCLaplacian M ρ h θ = ρ⁻¹ * lcLaplacian M h θ := by
  have hρ0 : ρ ≠ 0 := hρ_pos.ne'
  have hgrad_ev : ∀ i : Fin n,
      (fun x ↦ metricGrad (fun z ↦ ρ • M.fisherMatrix z) h x i) =ᶠ[𝓝 θ]
        fun x ↦ ρ⁻¹ * metricGrad M.fisherMatrix h x i := by
    intro i
    filter_upwards [M.domain.isOpen.mem_nhds hθ] with x hx
    exact renyiGrad_eq M hρ0 h hx i
  have hdiv_scale (Γ : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → Fin n → ℝ) :
      connectionDiv Γ (metricGrad (fun z ↦ ρ • M.fisherMatrix z) h) θ =
        ρ⁻¹ * connectionDiv Γ (metricGrad M.fisherMatrix h) θ := by
    have hcongr : connectionDiv Γ (metricGrad (fun z ↦ ρ • M.fisherMatrix z) h) θ =
        connectionDiv Γ (fun x i ↦ ρ⁻¹ * metricGrad M.fisherMatrix h x i) θ := by
      simp only [connectionDiv_def]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ coordPartial_congr (i := i) (hgrad_ev i)
      · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        rw [(hgrad_ev k).eq_of_nhds]
    rw [hcongr, connectionDiv_const_mul Γ ρ⁻¹ _ θ]
  have h1 : renyiPrimalLaplacian M ρ h θ =
      mixLaplacian M h θ + (ρ⁻¹ - 1) * expLaplacian M h θ := by
    rw [renyiPrimalLaplacian, laplaceBeltrami_def, hdiv_scale]
    change ρ⁻¹ * renyiPrimalDiv M ρ (metricGrad M.fisherMatrix h) θ = _
    rw [(renyiDualDivs_eq M ρ _ θ).1]
    simp only [mixLaplacian, expLaplacian, laplaceBeltrami_def, mixDiv, expDiv]
    field_simp [hρ0]
  have h2 : renyiDualLaplacian M ρ h θ =
      expLaplacian M h θ + (ρ⁻¹ - 1) * mixLaplacian M h θ := by
    rw [renyiDualLaplacian, laplaceBeltrami_def, hdiv_scale]
    change ρ⁻¹ * renyiDualDiv M ρ (metricGrad M.fisherMatrix h) θ = _
    rw [(renyiDualDivs_eq M ρ _ θ).2]
    simp only [mixLaplacian, expLaplacian, laplaceBeltrami_def, mixDiv, expDiv]
    field_simp [hρ0]
  have h3 : renyiPrimalLaplacian M 1 h θ = mixLaplacian M h θ := by
    have h1' : renyiPrimalLaplacian M 1 h θ =
        mixLaplacian M h θ + ((1 : ℝ)⁻¹ - 1) * expLaplacian M h θ := by
      rw [renyiPrimalLaplacian, laplaceBeltrami_def]
      have hscale1 : connectionDiv
          (fun x i j k ↦ M.expChristoffel2 x k i j + 1 * M.amariChentsov2 x k i j)
          (metricGrad (fun z ↦ (1 : ℝ) • M.fisherMatrix z) h) θ =
          (1 : ℝ)⁻¹ * connectionDiv
            (fun x i j k ↦ M.expChristoffel2 x k i j + 1 * M.amariChentsov2 x k i j)
            (metricGrad M.fisherMatrix h) θ := by
        simp only [one_smul, inv_one, one_mul]
      rw [hscale1]
      change (1 : ℝ)⁻¹ * renyiPrimalDiv M 1 (metricGrad M.fisherMatrix h) θ = _
      rw [(renyiDualDivs_eq M 1 _ θ).1]
      simp only [mixLaplacian, expLaplacian, laplaceBeltrami_def, mixDiv, expDiv]
      ring
    rw [h1']; norm_num
  have h4 : renyiLCLaplacian M ρ h θ = ρ⁻¹ * lcLaplacian M h θ := by
    rw [renyiLCLaplacian, laplaceBeltrami_def]
    have hdiff_g : ∀ j : Fin n,
        DifferentiableAt ℝ (fun x ↦ metricGrad (fun z ↦ ρ • M.fisherMatrix z) h x j) θ := by
      intro j
      exact ((diffAt_metricGrad_fisher M hθ hh j).const_mul ρ⁻¹).congr_of_eventuallyEq
        (hgrad_ev j)
    rw [renyiLCDiv_eq_fisherLCDiv M hρ_pos _ hθ hdiff_g, lcDiv,
      hdiv_scale, lcLaplacian, laplaceBeltrami_def]
  exact ⟨h1, h2, h3, h4⟩

/-- **Non-reparameterizability of the Rényi–Laplace–Beltrami operator**:
if at `\theta \in M.domain` there exist `C^2` functions `h_1, h_2` whose `m`- and `e`-Laplacians
are linearly independent (`{}^{(m)}\Delta h_1(\theta) \cdot {}^{(e)}\Delta h_2(\theta) \neq
{}^{(m)}\Delta h_2(\theta) \cdot {}^{(e)}\Delta h_1(\theta)`), then for every `\rho > 0` with
`\rho \neq 1` and every `\alpha \in \mathbb{R}`, `{}^{(\rho)}\Delta \neq {}^{(\alpha)}\Delta`. -/
theorem renyiPrimalLaplacian_ne_alphaLaplacian {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ1 : ρ ≠ 1) (α : ℝ)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ M.domain)
    {h₁ h₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh₁ : ContDiffOn ℝ (2 : ℕ) h₁ M.domain)
    (hh₂ : ContDiffOn ℝ (2 : ℕ) h₂ M.domain)
    (hindep : mixLaplacian M h₁ θ * expLaplacian M h₂ θ ≠
      mixLaplacian M h₂ θ * expLaplacian M h₁ θ) :
    renyiPrimalLaplacian M ρ h₁ θ ≠ alphaLaplacian M α h₁ θ ∨
    renyiPrimalLaplacian M ρ h₂ θ ≠ alphaLaplacian M α h₂ θ := by
  by_contra hboth
  push Not at hboth
  obtain ⟨heq1, heq2⟩ := hboth
  rw [(renyiLaplacians_eq M hρ_pos hθ hh₁).1, (alphaLaplacian_eq M α h₁ hθ).2] at heq1
  rw [(renyiLaplacians_eq M hρ_pos hθ hh₂).1, (alphaLaplacian_eq M α h₂ hθ).2] at heq2
  let m₁ := mixLaplacian M h₁ θ
  let e₁ := expLaplacian M h₁ θ
  let m₂ := mixLaplacian M h₂ θ
  let e₂ := expLaplacian M h₂ θ
  have hc1 : (1 - (1 - α) / 2) * m₁ + ((ρ⁻¹ - 1) - (1 + α) / 2) * e₁ = 0 := by linarith
  have hc2 : (1 - (1 - α) / 2) * m₂ + ((ρ⁻¹ - 1) - (1 + α) / 2) * e₂ = 0 := by linarith
  have hdet_m : (1 - (1 - α) / 2) * (m₁ * e₂ - m₂ * e₁) = 0 := by
    calc (1 - (1 - α) / 2) * (m₁ * e₂ - m₂ * e₁)
      _ = ((1 - (1 - α) / 2) * m₁ + ((ρ⁻¹ - 1) - (1 + α) / 2) * e₁) * e₂ -
          ((1 - (1 - α) / 2) * m₂ + ((ρ⁻¹ - 1) - (1 + α) / 2) * e₂) * e₁ := by ring
      _ = 0 * e₂ - 0 * e₁ := by rw [hc1, hc2]
      _ = 0 := by ring
  have hdet_e : ((ρ⁻¹ - 1) - (1 + α) / 2) * (m₁ * e₂ - m₂ * e₁) = 0 := by
    calc ((ρ⁻¹ - 1) - (1 + α) / 2) * (m₁ * e₂ - m₂ * e₁)
      _ = m₁ * ((1 - (1 - α) / 2) * m₂ + ((ρ⁻¹ - 1) - (1 + α) / 2) * e₂) -
          m₂ * ((1 - (1 - α) / 2) * m₁ + ((ρ⁻¹ - 1) - (1 + α) / 2) * e₁) := by ring
      _ = m₁ * 0 - m₂ * 0 := by rw [hc2, hc1]
      _ = 0 := by ring
  have hsub_ne : m₁ * e₂ - m₂ * e₁ ≠ 0 := sub_ne_zero.mpr hindep
  have ha : 1 - (1 - α) / 2 = 0 := (mul_eq_zero.mp hdet_m).resolve_right hsub_ne
  have hb : (ρ⁻¹ - 1) - (1 + α) / 2 = 0 := (mul_eq_zero.mp hdet_e).resolve_right hsub_ne
  have hinv_eq : ρ⁻¹ = 1 := by linarith
  have hρ_eq : ρ = 1 := inv_eq_one.mp hinv_eq
  exact hρ1 hρ_eq

end StatisticalOperators

end LaplaceBeltrami

end Papers.arxiv_2506_12028
