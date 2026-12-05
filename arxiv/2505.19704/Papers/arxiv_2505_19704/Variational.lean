module

public import PaperLib.Analysis.Variational.Ekeland
public import Papers.arxiv_2505_19704.GraphCalculus

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Variational Energy, Sub- and Supersolutions, and Palais–Smale Compactness

This module develops the variational formulation of the generalized Tzitzéica equation on connected
finite weighted graphs in Kaizhe Chen and Heng Zhang, *"Existence results for Tzitzéica equation
via topological degree method on graphs"* (`arXiv:2505.19704v1`), Section 4.

It defines the $\mu$-weighted symmetric bilinear pairing on `V → ℝ` and the smooth energy
functional
$$J(u) = \frac{1}{2} \int_V \left(|\nabla u|^2 + \frac{1}{A} h_1(x)(e^{Au(x)} - 1)^2
  - \frac{1}{B} h_2(x)(e^{-Bu(x)} - 1)^2\right) d\mu,$$
identifies its Fréchet derivative with `Papers.arxiv_2505_19704.genTzitzeicaMap` under
`Papers.arxiv_2505_19704.muBilin`, establishes existence of an interior local-minimum critical point
in an ordered sub- and supersolution box alongside both coefficient regimes
$A \max_V h_1 < B \min_V h_2$ and $B \max_V h_2 < A \min_V h_1$, proves quantitative $L^\infty$ a
priori bounds from operator-norm bounds on `Papers.arxiv_2505_19704.genTzitzeicaMap`, and deduces
the global Palais–Smale compactness property (`TauCeti.IsPalaisSmale`) together with critical-point
convergence of Palais–Smale subsequences.

## Main declarations

- **Weighted bilinear pairing**:
  `Papers.arxiv_2505_19704.muBilin`, `Papers.arxiv_2505_19704.muBilin_symm`,
  `Papers.arxiv_2505_19704.muBilin_self_nonneg`, `Papers.arxiv_2505_19704.muBilin_self_pos`,
  `Papers.arxiv_2505_19704.forall_muBilin_eq_zero_iff`.
- **Energy functional and Fréchet calculus**:
  `Papers.arxiv_2505_19704.genTzitzeicaEnergy`, `Papers.arxiv_2505_19704.genTzitzeicaEnergy_zero`,
  `Papers.arxiv_2505_19704.genTzitzeicaEnergy_eq_gamma`,
  `Papers.arxiv_2505_19704.contDiff_genTzitzeicaEnergy`,
  `Papers.arxiv_2505_19704.contDiff_two_genTzitzeicaEnergy`,
  `Papers.arxiv_2505_19704.continuous_genTzitzeicaEnergy`,
  `Papers.arxiv_2505_19704.differentiable_genTzitzeicaEnergy`,
  `Papers.arxiv_2505_19704.hasFDerivAt_genTzitzeicaEnergy`,
  `Papers.arxiv_2505_19704.fderiv_genTzitzeicaEnergy_apply`,
  `Papers.arxiv_2505_19704.fderiv_genTzitzeicaEnergy_eq_zero_iff`.
- **Ordered box minimization and variational existence**:
  `Papers.arxiv_2505_19704.exists_isLocalMin_in_open_box`,
  `Papers.arxiv_2505_19704.exists_pos_const_sub_super_genTzitzeicaMap`,
  `Papers.arxiv_2505_19704.exists_neg_pos_const_sub_super_genTzitzeicaMap`,
  `Papers.arxiv_2505_19704.exists_isLocalMin_genTzitzeicaEnergy`,
  `Papers.arxiv_2505_19704.exists_genTzitzeicaMap_eq_zero`.
- **Quantitative $L^\infty$ estimates and Palais–Smale compactness**:
  `Papers.arxiv_2505_19704.exists_norm_le_of_norm_genTzitzeicaMap_le`,
  `Papers.arxiv_2505_19704.norm_genTzitzeicaMap_le_div_vertexInf_mu`,
  `Papers.arxiv_2505_19704.isPalaisSmale_genTzitzeicaEnergy`,
  `Papers.arxiv_2505_19704.critical_of_isPalaisSmaleSeqAt_tendsto_genTzitzeicaEnergy`,
  `Papers.arxiv_2505_19704.exists_critical_subseq_of_isPalaisSmaleSeqAt_genTzitzeicaEnergy`.

## Source correspondence

Anchored to `main.tex` (Section 4, lines 450–531):

- Equation `\eqref{energyfunc}` and Euler–Lagrange derivative identities (lines 468–471, 484, 530):
  `Papers.arxiv_2505_19704.muBilin`, `Papers.arxiv_2505_19704.genTzitzeicaEnergy`,
  `Papers.arxiv_2505_19704.contDiff_genTzitzeicaEnergy`,
  `Papers.arxiv_2505_19704.contDiff_two_genTzitzeicaEnergy`,
  `Papers.arxiv_2505_19704.hasFDerivAt_genTzitzeicaEnergy`,
  `Papers.arxiv_2505_19704.fderiv_genTzitzeicaEnergy_apply`,
  `Papers.arxiv_2505_19704.fderiv_genTzitzeicaEnergy_eq_zero_iff`.
- Equations `\eqref{eq:Gdelta}`, `\eqref{eq:Gbeta}`, `\eqref{eq:Jmin}`, `\eqref{eq:region}`,
  `\eqref{eq:pertuba}`, and the Section 4 variational existence lemma (lines 453–495):
  `Papers.arxiv_2505_19704.exists_isLocalMin_in_open_box`,
  `Papers.arxiv_2505_19704.exists_pos_const_sub_super_genTzitzeicaMap`,
  `Papers.arxiv_2505_19704.exists_neg_pos_const_sub_super_genTzitzeicaMap`,
  `Papers.arxiv_2505_19704.exists_isLocalMin_genTzitzeicaEnergy`,
  `Papers.arxiv_2505_19704.exists_genTzitzeicaMap_eq_zero`.
- Section 4 global Palais–Smale claim and critical-point subsequence convergence (lines 526–528):
  `Papers.arxiv_2505_19704.exists_norm_le_of_norm_genTzitzeicaMap_le`,
  `Papers.arxiv_2505_19704.norm_genTzitzeicaMap_le_div_vertexInf_mu`,
  `Papers.arxiv_2505_19704.isPalaisSmale_genTzitzeicaEnergy`,
  `Papers.arxiv_2505_19704.critical_of_isPalaisSmaleSeqAt_tendsto_genTzitzeicaEnergy`,
  `Papers.arxiv_2505_19704.exists_critical_subseq_of_isPalaisSmaleSeqAt_genTzitzeicaEnergy`.
-/

@[expose] public section

open Filter Set TauCeti Topology

namespace Papers.arxiv_2505_19704

open SimpleGraph

/-! ### Weighted Symmetric Bilinear Pairing -/

section BilinearPairing

variable {V : Type*} [Fintype V]

/-- Discrete `μ`-weighted symmetric bilinear pairing `(u, v) ↦ ∫_V u v dμ` on `V → ℝ`. -/
def muBilin (μ : V → ℝ) : (V → ℝ) →ₗ[ℝ] (V → ℝ) →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦ muIntegral μ (fun x ↦ u x * v x)
      map_add' := fun v₁ v₂ ↦ by
        have h : (fun x ↦ u x * (v₁ + v₂) x) = (fun x ↦ u x * v₁ x) + fun x ↦ u x * v₂ x := by
          ext x; simp [mul_add]
        rw [h, muIntegral_add]
      map_smul' := fun c v ↦ by
        have h : (fun x ↦ u x * (c • v) x) = c • fun x ↦ u x * v x := by
          ext x; simp only [Pi.smul_apply, smul_eq_mul]; ring
        rw [h, muIntegral_smul, RingHom.id_apply, smul_eq_mul] }
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ by
    have h : (fun x ↦ (u₁ + u₂) x * v x) = (fun x ↦ u₁ x * v x) + fun x ↦ u₂ x * v x := by
      ext x; simp [add_mul]
    change muIntegral μ _ = muIntegral μ _ + muIntegral μ _
    rw [h, muIntegral_add]
  map_smul' c u := LinearMap.ext fun v ↦ by
    have h : (fun x ↦ (c • u) x * v x) = c • fun x ↦ u x * v x := by
      ext x; simp only [Pi.smul_apply, smul_eq_mul]; ring
    change muIntegral μ _ = c * muIntegral μ _
    rw [h, muIntegral_smul]

lemma muBilin_def (μ u v : V → ℝ) : muBilin μ u v = muIntegral μ (fun x ↦ u x * v x) := rfl

@[simp, grind =]
lemma muBilin_apply (μ u v : V → ℝ) : muBilin μ u v = muIntegral μ (fun x ↦ u x * v x) := rfl

/-- Symmetry of the discrete `μ`-weighted bilinear pairing `SimpleGraph.muBilin`. -/
theorem muBilin_symm (μ u v : V → ℝ) : muBilin μ u v = muBilin μ v u := by
  simp only [muBilin_apply]
  congr 1; ext x; exact mul_comm (u x) (v x)

/-- Nonnegativity of `muBilin μ u u` when the vertex measure `μ` is nonnegative. -/
theorem muBilin_self_nonneg {μ : V → ℝ} (hμ : ∀ x, 0 ≤ μ x) (u : V → ℝ) :
    0 ≤ muBilin μ u u := by
  rw [muBilin_apply]
  exact muIntegral_nonneg hμ fun x ↦ mul_self_nonneg (u x)

/-- Strict positivity of `muBilin μ u u` for strictly positive measure `μ` and nonzero `u`. -/
theorem muBilin_self_pos {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {u : V → ℝ} (hu : u ≠ 0) :
    0 < muBilin μ u u := by
  rw [muBilin_apply]
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hu
  exact muIntegral_pos_of_nonneg_of_exists_pos hμ (fun x ↦ mul_self_nonneg (u x))
    ⟨x₀, mul_self_pos.mpr hx₀⟩

/-- Nondegeneracy of `SimpleGraph.muBilin` under a strictly positive vertex measure `μ`. -/
theorem forall_muBilin_eq_zero_iff {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {u : V → ℝ} :
    (∀ φ, muBilin μ u φ = 0) ↔ u = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra hu
    exact (muBilin_self_pos hμ hu).ne' (h u)
  · rintro rfl φ; simp

private lemma muBilin_single_one [DecidableEq V] (μ v : V → ℝ) (x₀ : V) :
    muBilin μ v (Pi.single x₀ 1) = μ x₀ * v x₀ := by
  rw [muBilin_apply, muIntegral_def, Finset.sum_eq_single x₀]
  · simp
  · intro x _ hx; simp [hx]
  · intro hx₀; exact absurd (Finset.mem_univ x₀) hx₀

private lemma norm_single_one_le [DecidableEq V] (x₀ : V) :
    ‖(Pi.single x₀ 1 : V → ℝ)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun x ↦ ?_
  rcases eq_or_ne x x₀ with rfl | hx <;> simp [*]

end BilinearPairing

/-! ### Generalized Tzitzéica Energy Functional and Fréchet Calculus -/

section EnergyFunctional

variable {V : Type*} [Fintype V]

/-- Variational energy functional
`J(u) := (1 / 2) ∫_V (|∇u|² + A⁻¹ h₁ (e^{A u} - 1)² - B⁻¹ h₂ (e^{-B u} - 1)²) dμ`
associated with the generalized Tzitzéica equation on a finite weighted graph. -/
noncomputable def genTzitzeicaEnergy (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℝ)
    (μ : V → ℝ) (A B : ℝ) (h₁ h₂ : V → ℝ) (u : V → ℝ) : ℝ :=
  (1 / 2) * muIntegral μ (fun x ↦ gradNorm G w μ u x ^ 2 +
    A⁻¹ * h₁ x * (Real.exp (A * u x) - 1) ^ 2 -
    B⁻¹ * h₂ x * (Real.exp (-B * u x) - 1) ^ 2)

lemma genTzitzeicaEnergy_def (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℝ) (μ : V → ℝ)
    (A B : ℝ) (h₁ h₂ u : V → ℝ) :
    genTzitzeicaEnergy G w μ A B h₁ h₂ u =
      (1 / 2) * muIntegral μ (fun x ↦ gradNorm G w μ u x ^ 2 +
        A⁻¹ * h₁ x * (Real.exp (A * u x) - 1) ^ 2 -
        B⁻¹ * h₂ x * (Real.exp (-B * u x) - 1) ^ 2) := rfl

@[simp]
lemma genTzitzeicaEnergy_zero (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℝ) (μ : V → ℝ)
    (A B : ℝ) (h₁ h₂ : V → ℝ) :
    genTzitzeicaEnergy G w μ A B h₁ h₂ 0 = 0 := by
  rw [genTzitzeicaEnergy_def]
  have hzero : (fun x ↦ gradNorm G w μ 0 x ^ 2 +
      A⁻¹ * h₁ x * (Real.exp (A * (0 : V → ℝ) x) - 1) ^ 2 -
      B⁻¹ * h₂ x * (Real.exp (-B * (0 : V → ℝ) x) - 1) ^ 2) = 0 := by
    ext x; simp
  rw [hzero, muIntegral_zero, mul_zero]

/-- Under positive symmetric edge weights and strictly positive vertex measure,
`genTzitzeicaEnergy` replaces `gradNorm ^ 2` by `SimpleGraph.gamma`. -/
theorem genTzitzeicaEnergy_eq_gamma {G : SimpleGraph V} [G.LocallyFinite] {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) (A B : ℝ) (h₁ h₂ u : V → ℝ) :
    genTzitzeicaEnergy G w μ A B h₁ h₂ u =
      (1 / 2) * muIntegral μ (fun x ↦ G.gamma w μ u x +
        A⁻¹ * h₁ x * (Real.exp (A * u x) - 1) ^ 2 -
        B⁻¹ * h₂ x * (Real.exp (-B * u x) - 1) ^ 2) := by
  rw [genTzitzeicaEnergy_def]
  congr 2; ext x; rw [sq_gradNorm hw (hμ x) u]

private lemma genTzitzeicaEnergy_split {G : SimpleGraph V} [G.LocallyFinite] {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) (A B : ℝ) (h₁ h₂ : V → ℝ) :
    genTzitzeicaEnergy G w μ A B h₁ h₂ =
      fun v ↦ (1 / 2) * muIntegral μ (G.gamma w μ v) +
        ∑ x : V, (1 / 2) * μ x * (A⁻¹ * h₁ x * (Real.exp (A * v x) - 1) ^ 2 -
          B⁻¹ * h₂ x * (Real.exp (-B * v x) - 1) ^ 2) := by
  ext v
  rw [genTzitzeicaEnergy_eq_gamma hw hμ A B h₁ h₂ v]
  have hfun : (fun x ↦ G.gamma w μ v x + A⁻¹ * h₁ x * (Real.exp (A * v x) - 1) ^ 2 -
      B⁻¹ * h₂ x * (Real.exp (-B * v x) - 1) ^ 2) =
        G.gamma w μ v + fun x ↦ A⁻¹ * h₁ x * (Real.exp (A * v x) - 1) ^ 2 -
          B⁻¹ * h₂ x * (Real.exp (-B * v x) - 1) ^ 2 := by
    ext x; simp [Pi.add_apply, add_sub_assoc]
  rw [hfun, muIntegral_add, mul_add]
  congr 1
  rw [muIntegral_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

private abbrev evalCLM (x : V) : (V → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj x

/-- `genTzitzeicaEnergy` is $C^\infty$ smooth on `V → ℝ` under positive symmetric edge
weights and strictly positive vertex measure. -/
theorem contDiff_genTzitzeicaEnergy {G : SimpleGraph V} [G.LocallyFinite] {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) (A B : ℝ) (h₁ h₂ : V → ℝ) :
    ContDiff ℝ ⊤ (genTzitzeicaEnergy G w μ A B h₁ h₂) := by
  rw [genTzitzeicaEnergy_split hw hμ A B h₁ h₂]
  have hdir : ContDiff ℝ ⊤ (fun v : V → ℝ ↦ (1 / 2) * muIntegral μ (G.gamma w μ v)) := by
    have heq : (fun v : V → ℝ ↦ (1 / 2) * muIntegral μ (G.gamma w μ v)) =
        fun v ↦ (1 / 2) * ∑ x : V, μ x * (v x * negWeightedLaplacianCLM G w μ v x) := by
      ext v
      rw [muIntegral_gamma_eq_neg_mul_weightedLaplacian G hw.symm hμ v, muIntegral_def,
        ← Finset.sum_neg_distrib]
      exact congrArg ((1 / 2) * ·) (Finset.sum_congr rfl fun _ _ ↦ by
        simp only [negWeightedLaplacianCLM_apply]; ring)
    rw [heq]
    refine contDiff_const.mul (ContDiff.sum fun x _ ↦ contDiff_const.mul ?_)
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) x).contDiff.mul
      (((ContinuousLinearMap.proj x).comp (negWeightedLaplacianCLM G w μ)).contDiff)
  refine hdir.add (ContDiff.sum fun x _ ↦ contDiff_const.mul ?_)
  have hp : ContDiff ℝ ⊤ (fun v : V → ℝ ↦ v x) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) x).contDiff
  have hexpA : ContDiff ℝ ⊤ (fun v : V → ℝ ↦ (Real.exp (A * v x) - 1) ^ 2) :=
    ((Real.contDiff_exp.comp (contDiff_const.mul hp)).sub contDiff_const).pow 2
  have hexpB : ContDiff ℝ ⊤ (fun v : V → ℝ ↦ (Real.exp (-B * v x) - 1) ^ 2) :=
    ((Real.contDiff_exp.comp (contDiff_const.mul hp)).sub contDiff_const).pow 2
  exact (contDiff_const.mul hexpA).sub (contDiff_const.mul hexpB)

/-- `genTzitzeicaEnergy` is $C^2$ smooth on `V → ℝ` under positive symmetric edge
weights and strictly positive vertex measure. -/
theorem contDiff_two_genTzitzeicaEnergy {G : SimpleGraph V} [G.LocallyFinite] {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) (A B : ℝ) (h₁ h₂ : V → ℝ) :
    ContDiff ℝ 2 (genTzitzeicaEnergy G w μ A B h₁ h₂) :=
  (contDiff_genTzitzeicaEnergy hw hμ A B h₁ h₂).of_le le_top

/-- Continuity of `genTzitzeicaEnergy` on `V → ℝ` under positive symmetric edge weights
and strictly positive vertex measure. -/
theorem continuous_genTzitzeicaEnergy {G : SimpleGraph V} [G.LocallyFinite] {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) (A B : ℝ) (h₁ h₂ : V → ℝ) :
    Continuous (genTzitzeicaEnergy G w μ A B h₁ h₂) :=
  (contDiff_genTzitzeicaEnergy hw hμ A B h₁ h₂).continuous

/-- Fréchet differentiability of `genTzitzeicaEnergy` on `V → ℝ` under positive
symmetric edge weights and strictly positive vertex measure. -/
theorem differentiable_genTzitzeicaEnergy {G : SimpleGraph V} [G.LocallyFinite] {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) (A B : ℝ) (h₁ h₂ : V → ℝ) :
    Differentiable ℝ (genTzitzeicaEnergy G w μ A B h₁ h₂) :=
  (contDiff_genTzitzeicaEnergy hw hμ A B h₁ h₂).differentiable (by decide)

private lemma hasDerivAt_half_exp_sq_term {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (μx c₁ c₂ s : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ (1 / 2) * μx * (A⁻¹ * c₁ * (Real.exp (A * t) - 1) ^ 2 -
        B⁻¹ * c₂ * (Real.exp (-B * t) - 1) ^ 2))
      (μx * (c₁ * Real.exp (A * s) * (Real.exp (A * s) - 1) +
        c₂ * Real.exp (-B * s) * (Real.exp (-B * s) - 1))) s := by
  simp_rw [sq]
  have gA : HasDerivAt (fun t : ℝ ↦ Real.exp (A * t) - 1) (Real.exp (A * s) * (A * 1)) s :=
    ((hasDerivAt_id s).const_mul A).exp.sub_const 1
  have gB : HasDerivAt (fun t : ℝ ↦ Real.exp (-B * t) - 1) (Real.exp (-B * s) * (-B * 1)) s :=
    ((hasDerivAt_id s).const_mul (-B)).exp.sub_const 1
  convert (((gA.mul gA).const_mul (A⁻¹ * c₁)).sub ((gB.mul gB).const_mul (B⁻¹ * c₂))).const_mul
    ((1 / 2) * μx) using 1
  have hAne : A ≠ 0 := hA.ne'; have hBne : B ≠ 0 := hB.ne'
  field_simp [hAne, hBne]; ring

/-- Explicit Fréchet derivative of `genTzitzeicaEnergy`: at `u : V → ℝ`, its derivative
is represented against `muBilin` by `genTzitzeicaMap`. -/
theorem hasFDerivAt_genTzitzeicaEnergy {G : SimpleGraph V} [G.LocallyFinite] {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {A B : ℝ} (hA : 0 < A)
    (hB : 0 < B) (h₁ h₂ u : V → ℝ) :
    HasFDerivAt (genTzitzeicaEnergy G w μ A B h₁ h₂)
      (muBilin μ (genTzitzeicaMap G w μ A B h₁ h₂ u)).toContinuousLinearMap u := by
  rw [genTzitzeicaEnergy_split hw hμ A B h₁ h₂]
  have hdir := hasFDerivAt_half_muIntegral_gamma G hw.symm hμ u
  have hpot : HasFDerivAt
      (fun v : V → ℝ ↦ ∑ x : V, (1 / 2) * μ x * (A⁻¹ * h₁ x * (Real.exp (A * v x) - 1) ^ 2 -
        B⁻¹ * h₂ x * (Real.exp (-B * v x) - 1) ^ 2))
      (∑ x : V, (μ x * (h₁ x * Real.exp (A * u x) * (Real.exp (A * u x) - 1) +
        h₂ x * Real.exp (-B * u x) * (Real.exp (-B * u x) - 1))) • evalCLM x) u := by
    refine HasFDerivAt.fun_sum fun x _ ↦ ?_
    have hstep := (hasDerivAt_half_exp_sq_term hA hB (μ x) (h₁ x) (h₂ x) (u x)).comp_hasFDerivAt u
      (evalCLM x).hasFDerivAt
    exact hstep
  convert hdir.add hpot using 1
  ext φ
  change muBilin μ (genTzitzeicaMap G w μ A B h₁ h₂ u) φ = _
  rw [muBilin_apply, muIntegral_def]
  simp only [add_apply, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    genTzitzeicaMap_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

/-- Evaluation of the Fréchet derivative of `genTzitzeicaEnergy` at `u` on a test
function `φ` equals `muBilin μ (genTzitzeicaMap G w μ A B h₁ h₂ u) φ`. -/
theorem fderiv_genTzitzeicaEnergy_apply {G : SimpleGraph V} [G.LocallyFinite] {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {A B : ℝ} (hA : 0 < A)
    (hB : 0 < B) (h₁ h₂ u φ : V → ℝ) :
    fderiv ℝ (genTzitzeicaEnergy G w μ A B h₁ h₂) u φ =
      muBilin μ (genTzitzeicaMap G w μ A B h₁ h₂ u) φ := by
  rw [(hasFDerivAt_genTzitzeicaEnergy hw hμ hA hB h₁ h₂ u).fderiv]
  rfl

/-- Critical points of `genTzitzeicaEnergy` coincide with solutions of
`genTzitzeicaMap G w μ A B h₁ h₂ u = 0`. -/
theorem fderiv_genTzitzeicaEnergy_eq_zero_iff {G : SimpleGraph V} [G.LocallyFinite]
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {A B : ℝ}
    (hA : 0 < A) (hB : 0 < B) (h₁ h₂ u : V → ℝ) :
    fderiv ℝ (genTzitzeicaEnergy G w μ A B h₁ h₂) u = 0 ↔
      genTzitzeicaMap G w μ A B h₁ h₂ u = 0 := by
  rw [ContinuousLinearMap.ext_iff]
  simp_rw [fderiv_genTzitzeicaEnergy_apply hw hμ hA hB h₁ h₂ u, zero_apply]
  exact forall_muBilin_eq_zero_iff hμ

end EnergyFunctional

/-! ### Ordered Box Minimization and Variational Existence -/

/-- Sub- and supersolution box minimization for `genTzitzeicaEnergy`: if constants
`α < β` satisfy `𝓖_{h₁, h₂}(α) < 0` and `0 < 𝓖_{h₁, h₂}(β)` at every vertex, then the energy
functional attains a local minimum strictly inside `(α, β)^V` which solves
`𝓖_{h₁, h₂}(u) = 0`. -/
theorem exists_isLocalMin_in_open_box
    {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x)
    {h₁ h₂ : V → ℝ} {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    {α β : ℝ} (hαβ : α < β)
    (hα : ∀ x, genTzitzeicaMap G w μ A B h₁ h₂ (fun _ ↦ α) x < 0)
    (hβ : ∀ x, 0 < genTzitzeicaMap G w μ A B h₁ h₂ (fun _ ↦ β) x) :
    ∃ u : V → ℝ, (∀ x, α < u x ∧ u x < β) ∧
      IsLocalMin (genTzitzeicaEnergy G w μ A B h₁ h₂) u ∧
      genTzitzeicaMap G w μ A B h₁ h₂ u = 0 := by
  let J := genTzitzeicaEnergy G w μ A B h₁ h₂
  let K : Set (V → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc α β
  have hK_comp : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hK_ne : K.Nonempty :=
    ⟨fun _ ↦ (α + β) / 2, fun _ _ ↦ ⟨by linarith, by linarith⟩⟩
  obtain ⟨u, huK, hu_min⟩ :=
    hK_comp.exists_isMinOn hK_ne (continuous_genTzitzeicaEnergy hw hμ A B h₁ h₂).continuousOn
  have hu_bounds : ∀ x, α ≤ u x ∧ u x ≤ β := fun x ↦ huK x (Set.mem_univ x)
  have hu_open : ∀ x, α < u x ∧ u x < β := by
    classical
    intro x₀
    refine ⟨lt_of_le_of_ne (hu_bounds x₀).1 fun h_eq ↦ ?_,
      lt_of_le_of_ne (hu_bounds x₀).2 fun h_eq ↦ ?_⟩
    · let δ₀ : V → ℝ := Pi.single x₀ 1
      have htan : δ₀ ∈ posTangentConeAt K u := by
        refine mem_posTangentConeAt_of_frequently_mem (Filter.Eventually.frequently ?_)
        filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hαβ)] with t ht x _
        rcases eq_or_ne x x₀ with rfl | hx
        · simp only [Pi.add_apply, Pi.smul_apply, δ₀, Pi.single_eq_same, smul_eq_mul, mul_one,
            ← h_eq]
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
        · simp only [Pi.add_apply, Pi.smul_apply, δ₀, Pi.single_eq_of_ne hx, smul_eq_mul, mul_zero,
            add_zero]
          exact hu_bounds x
      have hdf := hu_min.isLocalMinOn.hasFDerivWithinAt_nonneg
        (hasFDerivAt_genTzitzeicaEnergy hw hμ hA hB h₁ h₂ u).hasFDerivWithinAt htan
      change 0 ≤ muBilin μ (genTzitzeicaMap G w μ A B h₁ h₂ u) δ₀ at hdf
      rw [muBilin_single_one] at hdf
      have hge : 0 ≤ genTzitzeicaMap G w μ A B h₁ h₂ u x₀ :=
        nonneg_of_mul_nonneg_right hdf (hμ x₀)
      have hlap : -G.weightedLaplacian w μ u x₀ ≤ 0 :=
        neg_weightedLaplacian_nonpos_of_forall_ge hw (hμ x₀) fun y ↦
          h_eq.symm.trans_le (hu_bounds y).1
      have hval : genTzitzeicaMap G w μ A B h₁ h₂ u x₀ =
          -G.weightedLaplacian w μ u x₀ +
            genTzitzeicaMap G w μ A B h₁ h₂ (fun _ ↦ α) x₀ := by
        simp only [genTzitzeicaMap_apply, ← h_eq, weightedLaplacian_const, neg_zero, zero_add]
        ring
      linarith [hα x₀]
    · let δ₁ : V → ℝ := -Pi.single x₀ 1
      have htan : δ₁ ∈ posTangentConeAt K u := by
        refine mem_posTangentConeAt_of_frequently_mem (Filter.Eventually.frequently ?_)
        filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hαβ)] with t ht x _
        rcases eq_or_ne x x₀ with rfl | hx
        · simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, δ₁, Pi.single_eq_same, smul_eq_mul,
            mul_neg, mul_one, h_eq]
          exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
        · simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, δ₁, Pi.single_eq_of_ne hx,
            smul_eq_mul, neg_zero, mul_zero, add_zero]
          exact hu_bounds x
      have hdf := hu_min.isLocalMinOn.hasFDerivWithinAt_nonneg
        (hasFDerivAt_genTzitzeicaEnergy hw hμ hA hB h₁ h₂ u).hasFDerivWithinAt htan
      change 0 ≤ muBilin μ (genTzitzeicaMap G w μ A B h₁ h₂ u) δ₁ at hdf
      rw [map_neg, muBilin_single_one] at hdf
      have hle : genTzitzeicaMap G w μ A B h₁ h₂ u x₀ ≤ 0 :=
        nonpos_of_mul_nonpos_right (by linarith) (hμ x₀)
      have hlap : 0 ≤ -G.weightedLaplacian w μ u x₀ :=
        neg_weightedLaplacian_nonneg_of_forall_le hw (hμ x₀) fun y ↦
          (hu_bounds y).2.trans_eq h_eq.symm
      have hval : genTzitzeicaMap G w μ A B h₁ h₂ u x₀ =
          -G.weightedLaplacian w μ u x₀ +
            genTzitzeicaMap G w μ A B h₁ h₂ (fun _ ↦ β) x₀ := by
        simp only [genTzitzeicaMap_apply, h_eq, weightedLaplacian_const, neg_zero, zero_add]
        ring
      linarith [hβ x₀]
  let U : Set (V → ℝ) := Set.pi Set.univ fun _ ↦ Set.Ioo α β
  have hU_open : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have huU : u ∈ U := fun x _ ↦ hu_open x
  have hUK : U ⊆ K := fun v hv x hx ↦ Ioo_subset_Icc_self (hv x hx)
  have hloc : IsLocalMin J u :=
    hu_min.isLocalMin (Filter.mem_of_superset (hU_open.mem_nhds huU) hUK)
  exact ⟨u, hu_open, hloc,
    (fderiv_genTzitzeicaEnergy_eq_zero_iff hw hμ hA hB h₁ h₂ u).mp hloc.fderiv_eq_zero⟩

private lemma neg_quarter_le_mul_sub_one (y : ℝ) : -(1 / 4 : ℝ) ≤ y * (y - 1) := by
  nlinarith [sq_nonneg (y - 1 / 2)]

private lemma neg_quarter_vertexSup_le_reaction {V : Type*} [Fintype V] [Nonempty V] {h : V → ℝ}
    (hh : ∀ x, 0 < h x) (x : V) (s : ℝ) :
    -(vertexSup h / 4) ≤ h x * Real.exp s * (Real.exp s - 1) := by
  have hq := neg_quarter_le_mul_sub_one (Real.exp s)
  have hle : -(h x / 4) ≤ h x * (Real.exp s * (Real.exp s - 1)) := by nlinarith [hh x]
  linarith [le_vertexSup h x]

private lemma le_add_two_of_mul_sub_one_le {y K : ℝ} (hK : 0 ≤ K) (hy : y * (y - 1) ≤ K) :
    y ≤ K + 2 := by
  by_contra hlt; push Not at hlt; nlinarith

private lemma hasDerivAt_const_reaction (A B c₁ c₂ : ℝ) :
    HasDerivAt
      (fun c : ℝ ↦ c₁ * Real.exp (A * c) * (Real.exp (A * c) - 1) +
        c₂ * Real.exp (-B * c) * (Real.exp (-B * c) - 1))
      (A * c₁ - B * c₂) 0 := by
  have eA : HasDerivAt (fun c : ℝ ↦ Real.exp (A * c)) (Real.exp (A * 0) * (A * 1)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_mul A).exp
  have eB : HasDerivAt (fun c : ℝ ↦ Real.exp (-B * c)) (Real.exp (-B * 0) * (-B * 1)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_mul (-B)).exp
  have hd : HasDerivAt
      (fun c : ℝ ↦ c₁ * Real.exp (A * c) * (Real.exp (A * c) - 1) +
        c₂ * Real.exp (-B * c) * (Real.exp (-B * c) - 1)) _ 0 :=
    ((eA.const_mul c₁).mul (eA.sub_const 1)).add ((eB.const_mul c₂).mul (eB.sub_const 1))
  convert hd using 1
  simp only [mul_zero, Real.exp_zero]; ring

/-- Existence of positive constant sub- and supersolutions `0 < δ < β` when
`A * vertexSup h₁ < B * vertexInf h₂`. -/
theorem exists_pos_const_sub_super_genTzitzeicaMap
    {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) [G.LocallyFinite]
    (w : V → V → ℝ) (μ : V → ℝ) {h₁ h₂ : V → ℝ} (hh₁ : ∀ x, 0 < h₁ x) (hh₂ : ∀ x, 0 < h₂ x)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (hlt : A * vertexSup h₁ < B * vertexInf h₂) :
    ∃ δ β : ℝ, 0 < δ ∧ δ < β ∧
      (∀ x, genTzitzeicaMap G w μ A B h₁ h₂ (fun _ ↦ δ) x < 0) ∧
      (∀ x, 0 < genTzitzeicaMap G w μ A B h₁ h₂ (fun _ ↦ β) x) := by
  let r : V → ℝ → ℝ := fun x c ↦
    h₁ x * Real.exp (A * c) * (Real.exp (A * c) - 1) +
      h₂ x * Real.exp (-B * c) * (Real.exp (-B * c) - 1)
  have hr_eq : ∀ c x, genTzitzeicaMap G w μ A B h₁ h₂ (fun _ ↦ c) x = r x c := fun c x ↦ by
    simp [r]
  have hev : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ x : V, r x c < 0 := by
    refine Filter.eventually_all.mpr fun x ↦ ?_
    have hdx : A * h₁ x - B * h₂ x < 0 := by
      have h1 : A * h₁ x ≤ A * vertexSup h₁ := mul_le_mul_of_nonneg_left (le_vertexSup h₁ x) hA.le
      have h2 : B * vertexInf h₂ ≤ B * h₂ x := mul_le_mul_of_nonneg_left (vertexInf_le h₂ x) hB.le
      linarith
    have hsl := (hasDerivAt_const_reaction A B (h₁ x) (h₂ x)).tendsto_slope_zero_right
    filter_upwards [hsl.eventually (gt_mem_nhds hdx), self_mem_nhdsWithin] with c hc hc_pos
    have hc' : c⁻¹ * r x c < 0 := by simpa [r] using hc
    exact neg_of_mul_neg_right hc' (inv_nonneg.mpr (Set.mem_Ioi.mp hc_pos).le)
  obtain ⟨δ, hδ_neg, hδ_pos⟩ := (hev.and self_mem_nhdsWithin).exists
  have hinf_h₁ : 0 < vertexInf h₁ := lt_vertexInf_iff.mpr hh₁
  have hsup_h₂ : 0 < vertexSup h₂ := by
    obtain ⟨x₀⟩ := ‹Nonempty V›; exact (hh₂ x₀).trans_le (le_vertexSup h₂ x₀)
  let M : ℝ := 2 + vertexSup h₂ / vertexInf h₁
  have hM_gt_two : 2 < M := lt_add_of_pos_right 2 (div_pos hsup_h₂ hinf_h₁)
  let β : ℝ := max (δ + 1) (Real.log M / A)
  have hδβ : δ < β := (lt_add_one δ).trans_le (le_max_left _ _)
  refine ⟨δ, β, hδ_pos, hδβ, fun x ↦ by rw [hr_eq]; exact hδ_neg x, fun x ↦ ?_⟩
  rw [hr_eq]
  have hAβ : Real.log M ≤ A * β := by
    have hle : Real.log M / A ≤ β := le_max_right _ _
    rwa [div_le_iff₀ hA, mul_comm] at hle
  have hexp_ge : M ≤ Real.exp (A * β) := by
    rw [← Real.exp_log (by linarith : 0 < M)]
    exact Real.exp_le_exp.mpr hAβ
  have hterm1 : vertexInf h₁ * (M - 1) ≤ h₁ x * Real.exp (A * β) * (Real.exp (A * β) - 1) := by
    have hsub : M - 1 ≤ Real.exp (A * β) - 1 := by linarith
    have h1 : 1 ≤ Real.exp (A * β) := by linarith
    calc
      vertexInf h₁ * (M - 1) ≤ h₁ x * (M - 1) :=
        mul_le_mul_of_nonneg_right (vertexInf_le h₁ x) (by linarith)
      _ ≤ h₁ x * (Real.exp (A * β) * (Real.exp (A * β) - 1)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (hh₁ x).le
      _ = h₁ x * Real.exp (A * β) * (Real.exp (A * β) - 1) := by ring
  have hterm2 := neg_quarter_vertexSup_le_reaction hh₂ x (-B * β)
  have hprod : vertexInf h₁ * (M - 1) = vertexInf h₁ + vertexSup h₂ := by
    dsimp [M]; field_simp [hinf_h₁.ne']; ring
  dsimp [r]; linarith

/-- Existence of constant sub- and supersolutions `-δ < 0 < δ` when
`B * vertexSup h₂ < A * vertexInf h₁`. -/
theorem exists_neg_pos_const_sub_super_genTzitzeicaMap
    {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) [G.LocallyFinite]
    (w : V → V → ℝ) (μ : V → ℝ) {h₁ h₂ : V → ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hgt : B * vertexSup h₂ < A * vertexInf h₁) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ x, genTzitzeicaMap G w μ A B h₁ h₂ (fun _ ↦ -δ) x < 0) ∧
      (∀ x, 0 < genTzitzeicaMap G w μ A B h₁ h₂ (fun _ ↦ δ) x) := by
  let r : V → ℝ → ℝ := fun x c ↦
    h₁ x * Real.exp (A * c) * (Real.exp (A * c) - 1) +
      h₂ x * Real.exp (-B * c) * (Real.exp (-B * c) - 1)
  have hr_eq : ∀ c x, genTzitzeicaMap G w μ A B h₁ h₂ (fun _ ↦ c) x = r x c := fun c x ↦ by
    simp [r]
  have hev_nhdsNE : ∀ᶠ c in 𝓝[≠] (0 : ℝ), ∀ x : V, 0 < c⁻¹ * r x c := by
    refine Filter.eventually_all.mpr fun x ↦ ?_
    have hdx : 0 < A * h₁ x - B * h₂ x := by
      have h1 : A * vertexInf h₁ ≤ A * h₁ x := mul_le_mul_of_nonneg_left (vertexInf_le h₁ x) hA
      have h2 : B * h₂ x ≤ B * vertexSup h₂ := mul_le_mul_of_nonneg_left (le_vertexSup h₂ x) hB
      linarith
    have hsl := (hasDerivAt_const_reaction A B (h₁ x) (h₂ x)).tendsto_slope_zero
    filter_upwards [hsl.eventually (lt_mem_nhds hdx)] with c hc
    simpa [r] using hc
  have hev_pos : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (∀ x : V, 0 < δ⁻¹ * r x δ) ∧ (∀ x : V, 0 < (-δ)⁻¹ * r x (-δ)) := by
    have hright : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x : V, 0 < δ⁻¹ * r x δ :=
      hev_nhdsNE.filter_mono (nhdsGT_le_nhdsNE 0)
    have hneg_tendsto : Tendsto (fun δ : ℝ ↦ -δ) (𝓝[>] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using (tendsto_neg (0 : ℝ)).mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) ↦ neg_ne_zero.mpr hδ.ne'⟩
    exact hright.and (hneg_tendsto.eventually hev_nhdsNE)
  obtain ⟨δ, ⟨hpos_δ, hneg_δ⟩, hδ_pos⟩ := (hev_pos.and self_mem_nhdsWithin).exists
  refine ⟨δ, hδ_pos, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [hr_eq]
    have hinv_neg : (-δ)⁻¹ < 0 := inv_lt_zero.mpr (neg_lt_zero.mpr hδ_pos)
    nlinarith [hneg_δ x]
  · rw [hr_eq]
    have hinv_pos : 0 < δ⁻¹ := inv_pos.mpr hδ_pos
    exact pos_of_mul_pos_right (hpos_δ x) hinv_pos.le

/-- Existence of a local-minimum critical point of `SimpleGraph.genTzitzeicaEnergy` solving the
generalized Tzitzéica equation under either `A * vertexSup h₁ < B * vertexInf h₂` or
`B * vertexSup h₂ < A * vertexInf h₁`. -/
theorem exists_isLocalMin_genTzitzeicaEnergy
    {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite] (hG : G.Connected)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x)
    {h₁ h₂ : V → ℝ} (hh₁ : ∀ x, 0 < h₁ x) (hh₂ : ∀ x, 0 < h₂ x)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hcond : have := hG.nonempty
      A * vertexSup h₁ < B * vertexInf h₂ ∨ B * vertexSup h₂ < A * vertexInf h₁) :
    ∃ u : V → ℝ, IsLocalMin (genTzitzeicaEnergy G w μ A B h₁ h₂) u ∧
      genTzitzeicaMap G w μ A B h₁ h₂ u = 0 := by
  have := hG.nonempty
  rcases hcond with hlt | hgt
  · obtain ⟨δ, β, _, hδβ, hδ, hβ⟩ :=
      exists_pos_const_sub_super_genTzitzeicaMap G w μ hh₁ hh₂ hA hB hlt
    obtain ⟨u, _, hloc, hzero⟩ := exists_isLocalMin_in_open_box hw hμ hA hB hδβ hδ hβ
    exact ⟨u, hloc, hzero⟩
  · obtain ⟨δ, hδ_pos, hneg, hpos⟩ :=
      exists_neg_pos_const_sub_super_genTzitzeicaMap G w μ hA.le hB.le hgt
    obtain ⟨u, _, hloc, hzero⟩ :=
      exists_isLocalMin_in_open_box hw hμ hA hB (by linarith : -δ < δ) hneg hpos
    exact ⟨u, hloc, hzero⟩

/-- Variational existence of at least one solution to `genTzitzeicaMap G w μ A B h₁ h₂ u = 0` on a
connected finite weighted graph when either `A * vertexSup h₁ < B * vertexInf h₂` or
`B * vertexSup h₂ < A * vertexInf h₁`. -/
theorem exists_genTzitzeicaMap_eq_zero
    {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite] (hG : G.Connected)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x)
    {h₁ h₂ : V → ℝ} (hh₁ : ∀ x, 0 < h₁ x) (hh₂ : ∀ x, 0 < h₂ x)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hcond : have := hG.nonempty
      A * vertexSup h₁ < B * vertexInf h₂ ∨ B * vertexSup h₂ < A * vertexInf h₁) :
    ∃ u : V → ℝ, genTzitzeicaMap G w μ A B h₁ h₂ u = 0 := by
  obtain ⟨u, _, hzero⟩ := exists_isLocalMin_genTzitzeicaEnergy hG hw hμ hh₁ hh₂ hA hB hcond
  exact ⟨u, hzero⟩

/-! ### Quantitative $L^\infty$ Bounds and Palais–Smale Compactness -/

/-- Quantitative $L^\infty$ coercivity of `genTzitzeicaMap`: for every `M ≥ 0`, there
exists `L ≥ 0` such that any `u : V → ℝ` with `‖genTzitzeicaMap G w μ A B h₁ h₂ u‖ ≤ M` satisfies
`‖u‖ ≤ L`. -/
theorem exists_norm_le_of_norm_genTzitzeicaMap_le
    {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite] (hG : G.Connected)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x)
    {h₁ h₂ : V → ℝ} (hh₁ : ∀ x, 0 < h₁ x) (hh₂ : ∀ x, 0 < h₂ x)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {M : ℝ} (hM : 0 ≤ M) :
    ∃ L ≥ 0, ∀ u : V → ℝ, ‖genTzitzeicaMap G w μ A B h₁ h₂ u‖ ≤ M → ‖u‖ ≤ L := by
  have := hG.nonempty
  obtain ⟨x_inh⟩ := hG.nonempty
  have hinf_h₁ : 0 < vertexInf h₁ := lt_vertexInf_iff.mpr hh₁
  have hinf_h₂ : 0 < vertexInf h₂ := lt_vertexInf_iff.mpr hh₂
  have hinf_μ : 0 < vertexInf μ := lt_vertexInf_iff.mpr hμ
  have hsup_h₁ : 0 < vertexSup h₁ := (hh₁ x_inh).trans_le (le_vertexSup h₁ x_inh)
  have hsup_h₂ : 0 < vertexSup h₂ := (hh₂ x_inh).trans_le (le_vertexSup h₂ x_inh)
  have hvol : 0 < graphVol μ := graphVol_pos hμ
  let K₁ : ℝ := (M + vertexSup h₂ / 4) / vertexInf h₁
  have hK₁_nn : 0 ≤ K₁ := div_nonneg (by linarith) hinf_h₁.le
  let C₁ : ℝ := Real.log (K₁ + 2) / A
  have hC₁_nn : 0 ≤ C₁ := div_nonneg (Real.log_nonneg (by linarith)) hA.le
  have hnum₂_nn : 0 ≤ (M + (vertexSup h₁ + vertexSup h₂) / 4) * graphVol μ :=
    mul_nonneg (by linarith) hvol.le
  let K₂ : ℝ :=
    ((M + (vertexSup h₁ + vertexSup h₂) / 4) * graphVol μ) / (vertexInf μ * vertexInf h₂)
  have hK₂_nn : 0 ≤ K₂ := div_nonneg hnum₂_nn (mul_pos hinf_μ hinf_h₂).le
  let C₃ : ℝ := Real.log (K₂ + 2) / B
  refine ⟨max C₁ C₃, hC₁_nn.trans (le_max_left _ _), fun u hu ↦ ?_⟩
  have hpt : ∀ x, |genTzitzeicaMap G w μ A B h₁ h₂ u x| ≤ M := abs_le_iff.mpr hu
  -- Step 1: Upper bound `vertexSup u ≤ C₁` via the maximum principle at a maximizer `x₀`.
  have hsup_bound : vertexSup u ≤ C₁ := by
    obtain ⟨x₀, hx₀⟩ := exists_eq_vertexSup u
    have hlap : 0 ≤ -G.weightedLaplacian w μ u x₀ :=
      neg_weightedLaplacian_nonneg_of_forall_le hw (hμ x₀) fun y ↦
        (le_vertexSup u y).trans_eq hx₀.symm
    have hε₀ : genTzitzeicaMap G w μ A B h₁ h₂ u x₀ ≤ M := (le_abs_self _).trans (hpt x₀)
    rw [genTzitzeicaMap_apply] at hε₀
    have hlow₂ := neg_quarter_vertexSup_le_reaction hh₂ x₀ (-B * u x₀)
    have hprod₁ : h₁ x₀ * (Real.exp (A * u x₀) * (Real.exp (A * u x₀) - 1)) ≤
        M + vertexSup h₂ / 4 := by linarith
    have hdiv₁ : Real.exp (A * u x₀) * (Real.exp (A * u x₀) - 1) ≤ K₁ :=
      ((le_div_iff₀' (hh₁ x₀)).mpr hprod₁).trans
        (div_le_div_of_nonneg_left (by linarith) hinf_h₁ (vertexInf_le h₁ x₀))
    have hexp₁ : Real.exp (A * u x₀) ≤ K₁ + 2 := le_add_two_of_mul_sub_one_le hK₁_nn hdiv₁
    have hlog₁ : A * u x₀ ≤ Real.log (K₁ + 2) := by
      rw [← Real.log_exp (A * u x₀)]; exact Real.log_le_log (Real.exp_pos _) hexp₁
    rw [← hx₀]; exact (le_div_iff₀' hA).mpr hlog₁
  -- Step 2: Lower bound `-vertexInf u ≤ C₃` by integrating against `μ`.
  have hinf_bound : -vertexInf u ≤ C₃ := by
    obtain ⟨x₁, hx₁⟩ := exists_eq_vertexInf u
    let f₁ : V → ℝ := fun x ↦ h₁ x * Real.exp (A * u x) * (Real.exp (A * u x) - 1)
    let f₂ : V → ℝ := fun x ↦ h₂ x * Real.exp (-B * u x) * (Real.exp (-B * u x) - 1)
    have hint_eq : muIntegral μ f₁ + muIntegral μ f₂ =
        muIntegral μ (genTzitzeicaMap G w μ A B h₁ h₂ u) := by
      have hfun : genTzitzeicaMap G w μ A B h₁ h₂ u = -G.weightedLaplacian w μ u + f₁ + f₂ := by
        ext x; simp [genTzitzeicaMap_apply, f₁, f₂]
      rw [hfun, muIntegral_add, muIntegral_add, muIntegral_neg,
        muIntegral_weightedLaplacian_eq_zero G hw.symm hμ u, neg_zero, zero_add]
    have hint_le : muIntegral μ (genTzitzeicaMap G w μ A B h₁ h₂ u) ≤ M * graphVol μ := by
      rw [← muIntegral_const μ M]
      exact muIntegral_mono (fun x ↦ (hμ x).le) fun x ↦ (le_abs_self _).trans (hpt x)
    have hf₁_ge : -(vertexSup h₁ / 4) * graphVol μ ≤ muIntegral μ f₁ := by
      rw [← muIntegral_const μ (-(vertexSup h₁ / 4))]
      exact muIntegral_mono (fun x ↦ (hμ x).le) fun x ↦
        neg_quarter_vertexSup_le_reaction hh₁ x (A * u x)
    let g₂ : V → ℝ := fun x ↦ f₂ x + vertexSup h₂ / 4
    have hg₂_nn : ∀ x, 0 ≤ g₂ x := fun x ↦ by
      have := neg_quarter_vertexSup_le_reaction hh₂ x (-B * u x); dsimp [g₂, f₂]; linarith
    have hsingle : μ x₁ * g₂ x₁ ≤ muIntegral μ g₂ := by
      rw [muIntegral_def]
      exact Finset.single_le_sum (fun x _ ↦ mul_nonneg (hμ x).le (hg₂_nn x)) (Finset.mem_univ x₁)
    have hg₂_int : muIntegral μ g₂ = muIntegral μ f₂ + (vertexSup h₂ / 4) * graphVol μ := by
      change muIntegral μ (f₂ + fun _ ↦ vertexSup h₂ / 4) = _
      rw [muIntegral_add, muIntegral_const]
    have hf₂_x₁ : (μ x₁ * h₂ x₁) * (Real.exp (-B * u x₁) * (Real.exp (-B * u x₁) - 1)) ≤
        (M + (vertexSup h₁ + vertexSup h₂) / 4) * graphVol μ := by
      have hnn : 0 ≤ μ x₁ * (vertexSup h₂ / 4) := mul_nonneg (hμ x₁).le (by linarith)
      have hexp : μ x₁ * g₂ x₁ =
          (μ x₁ * h₂ x₁) * (Real.exp (-B * u x₁) * (Real.exp (-B * u x₁) - 1)) +
            μ x₁ * (vertexSup h₂ / 4) := by dsimp [g₂, f₂]; ring
      linarith
    have hdiv₂ : Real.exp (-B * u x₁) * (Real.exp (-B * u x₁) - 1) ≤ K₂ := by
      have h1 : Real.exp (-B * u x₁) * (Real.exp (-B * u x₁) - 1) ≤
          ((M + (vertexSup h₁ + vertexSup h₂) / 4) * graphVol μ) / (μ x₁ * h₂ x₁) :=
        (le_div_iff₀' (mul_pos (hμ x₁) (hh₂ x₁))).mpr hf₂_x₁
      have hden : vertexInf μ * vertexInf h₂ ≤ μ x₁ * h₂ x₁ :=
        mul_le_mul (vertexInf_le μ x₁) (vertexInf_le h₂ x₁) hinf_h₂.le (hμ x₁).le
      exact h1.trans (div_le_div_of_nonneg_left hnum₂_nn (mul_pos hinf_μ hinf_h₂) hden)
    have hexp₂ : Real.exp (-B * u x₁) ≤ K₂ + 2 := le_add_two_of_mul_sub_one_le hK₂_nn hdiv₂
    have hlog₂ : -B * u x₁ ≤ Real.log (K₂ + 2) := by
      rw [← Real.log_exp (-B * u x₁)]
      exact Real.log_le_log (Real.exp_pos _) hexp₂
    rw [← hx₁]
    exact (le_div_iff₀' hB).mpr (by linarith)
  rw [norm_eq_max_vertexSup_neg_vertexInf]
  exact max_le_max hsup_bound hinf_bound

/-- Quantitative operator-norm comparison: the $L^\infty$ norm of `genTzitzeicaMap` at
`u` is bounded by `‖fderiv ℝ (genTzitzeicaEnergy G w μ A B h₁ h₂) u‖ / vertexInf μ`. -/
theorem norm_genTzitzeicaMap_le_div_vertexInf_mu
    {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} [G.LocallyFinite]
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (h₁ h₂ u : V → ℝ) :
    ‖genTzitzeicaMap G w μ A B h₁ h₂ u‖ ≤
      ‖fderiv ℝ (genTzitzeicaEnergy G w μ A B h₁ h₂) u‖ / vertexInf μ := by
  classical
  have hinf_μ : 0 < vertexInf μ := lt_vertexInf_iff.mpr hμ
  refine abs_le_iff.mp fun x ↦ ?_
  let δx : V → ℝ := Pi.single x 1
  have happ := fderiv_genTzitzeicaEnergy_apply hw hμ hA hB h₁ h₂ u δx
  rw [muBilin_single_one] at happ
  have hop : |μ x * genTzitzeicaMap G w μ A B h₁ h₂ u x| ≤
      ‖fderiv ℝ (genTzitzeicaEnergy G w μ A B h₁ h₂) u‖ := by
    rw [← happ, ← Real.norm_eq_abs]
    calc
      ‖fderiv ℝ (genTzitzeicaEnergy G w μ A B h₁ h₂) u δx‖ ≤
          ‖fderiv ℝ (genTzitzeicaEnergy G w μ A B h₁ h₂) u‖ * ‖δx‖ :=
        (fderiv ℝ (genTzitzeicaEnergy G w μ A B h₁ h₂) u).le_opNorm δx
      _ ≤ ‖fderiv ℝ (genTzitzeicaEnergy G w μ A B h₁ h₂) u‖ * 1 :=
        mul_le_mul_of_nonneg_left (norm_single_one_le x) (norm_nonneg _)
      _ = ‖fderiv ℝ (genTzitzeicaEnergy G w μ A B h₁ h₂) u‖ := mul_one _
  rw [abs_mul, abs_of_pos (hμ x)] at hop
  exact ((le_div_iff₀' (hμ x)).mpr hop).trans
    (div_le_div_of_nonneg_left (norm_nonneg _) hinf_μ (vertexInf_le μ x))

private lemma tendsto_norm_genTzitzeicaMap_zero
    {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} [G.LocallyFinite]
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {h₁ h₂ : V → ℝ} {c : ℝ} {u : ℕ → V → ℝ}
    (hu : IsPalaisSmaleSeqAt (genTzitzeicaEnergy G w μ A B h₁ h₂) c u) :
    Tendsto (fun n ↦ ‖genTzitzeicaMap G w μ A B h₁ h₂ (u n)‖) atTop (𝓝 0) := by
  have hdiv : Tendsto
      (fun n ↦ ‖fderiv ℝ (genTzitzeicaEnergy G w μ A B h₁ h₂) (u n)‖ / vertexInf μ)
      atTop (𝓝 0) := by
    simpa [zero_div] using hu.tendsto_norm_fderiv.div_const (vertexInf μ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv
    (fun _ ↦ norm_nonneg _) fun n ↦ norm_genTzitzeicaMap_le_div_vertexInf_mu hw hμ hA hB h₁ h₂ _

/-- Global Palais–Smale compactness property (`TauCeti.IsPalaisSmale`) of
`genTzitzeicaEnergy` on a connected finite weighted graph with positive coefficients
`h₁, h₂ > 0` and positive parameters `A, B > 0`. -/
theorem isPalaisSmale_genTzitzeicaEnergy
    {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite] (hG : G.Connected)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x)
    {h₁ h₂ : V → ℝ} (hh₁ : ∀ x, 0 < h₁ x) (hh₂ : ∀ x, 0 < h₂ x)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    IsPalaisSmale (genTzitzeicaEnergy G w μ A B h₁ h₂) := by
  have := hG.nonempty
  rw [isPalaisSmale_iff]
  intro c
  rw [isPalaisSmaleAt_iff]
  intro u hu
  have hlim_map := tendsto_norm_genTzitzeicaMap_zero hw hμ hA hB hu
  obtain ⟨L, _, hL⟩ :=
    exists_norm_le_of_norm_genTzitzeicaMap_le hG hw hμ hh₁ hh₂ hA hB zero_le_one
  have hev : ∀ᶠ n in atTop, u n ∈ Metric.closedBall (0 : V → ℝ) L := by
    filter_upwards [hlim_map.eventually (gt_mem_nhds zero_lt_one)] with n hn
    rw [Metric.mem_closedBall, dist_zero_right]; exact hL (u n) hn.le
  obtain ⟨u_star, -, σ, hσ, hlim⟩ :=
    (isCompact_closedBall (0 : V → ℝ) L).tendsto_subseq' hev.frequently
  exact ⟨u_star, σ, hσ, hlim⟩

/-- Every subsequential limit `u_star` of a Palais–Smale sequence for
`genTzitzeicaEnergy` at level `c` attains energy `c`, is a critical point of the energy,
and solves `genTzitzeicaMap G w μ A B h₁ h₂ u_star = 0`. -/
theorem critical_of_isPalaisSmaleSeqAt_tendsto_genTzitzeicaEnergy
    {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} [G.LocallyFinite]
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {h₁ h₂ : V → ℝ} {c : ℝ} {u : ℕ → V → ℝ}
    (hu : IsPalaisSmaleSeqAt (genTzitzeicaEnergy G w μ A B h₁ h₂) c u)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) {u_star : V → ℝ}
    (hlim : Tendsto (u ∘ σ) atTop (𝓝 u_star)) :
    genTzitzeicaEnergy G w μ A B h₁ h₂ u_star = c ∧
      fderiv ℝ (genTzitzeicaEnergy G w μ A B h₁ h₂) u_star = 0 ∧
      genTzitzeicaMap G w μ A B h₁ h₂ u_star = 0 := by
  have hsub := hu.comp_strictMono hσ
  have hval : genTzitzeicaEnergy G w μ A B h₁ h₂ u_star = c :=
    tendsto_nhds_unique
      (((continuous_genTzitzeicaEnergy hw hμ A B h₁ h₂).tendsto u_star).comp hlim)
      hsub.tendsto_apply
  have hmap_zero : genTzitzeicaMap G w μ A B h₁ h₂ u_star = 0 :=
    tendsto_nhds_unique
      (((continuous_genTzitzeicaMap G w μ A B h₁ h₂).tendsto u_star).comp hlim)
      (tendsto_zero_iff_norm_tendsto_zero.mpr
        (tendsto_norm_genTzitzeicaMap_zero hw hμ hA hB hsub))
  exact ⟨hval,
    (fderiv_genTzitzeicaEnergy_eq_zero_iff hw hμ hA hB h₁ h₂ u_star).mpr hmap_zero,
    hmap_zero⟩

/-- Every Palais–Smale sequence for `genTzitzeicaEnergy` at level `c` on a connected
finite weighted graph admits a norm-convergent subsequence whose limit is a critical point at level
`c` solving the generalized Tzitzéica equation. -/
theorem exists_critical_subseq_of_isPalaisSmaleSeqAt_genTzitzeicaEnergy
    {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite] (hG : G.Connected)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x)
    {h₁ h₂ : V → ℝ} (hh₁ : ∀ x, 0 < h₁ x) (hh₂ : ∀ x, 0 < h₂ x)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {c : ℝ} {u : ℕ → V → ℝ}
    (hu : IsPalaisSmaleSeqAt (genTzitzeicaEnergy G w μ A B h₁ h₂) c u) :
    ∃ u_star : V → ℝ, ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (u ∘ σ) atTop (𝓝 u_star) ∧
      genTzitzeicaEnergy G w μ A B h₁ h₂ u_star = c ∧
      fderiv ℝ (genTzitzeicaEnergy G w μ A B h₁ h₂) u_star = 0 ∧
      genTzitzeicaMap G w μ A B h₁ h₂ u_star = 0 := by
  have := hG.nonempty
  obtain ⟨u_star, σ, hσ, hlim⟩ :=
    (isPalaisSmale_genTzitzeicaEnergy hG hw hμ hh₁ hh₂ hA hB).isPalaisSmaleAt c u hu
  obtain ⟨hval, hdf, hmap⟩ :=
    critical_of_isPalaisSmaleSeqAt_tendsto_genTzitzeicaEnergy hw hμ hA hB hu hσ hlim
  exact ⟨u_star, σ, hσ, hlim, hval, hdf, hmap⟩

end Papers.arxiv_2505_19704
