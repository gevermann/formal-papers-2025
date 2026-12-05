module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Cabaña, E. M. Cabaña, "Brownian sheet
   and uniformity tests on the hypercube", arXiv:2509.06134, https://arxiv.org/abs/2509.06134v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.CubeMultilinear
public import Papers.arxiv_2509_06134.RampDecomposition

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Probability.StrongLaw

/-!
# Empirical $H$-Tents, Closed-Form Squared Norms, and Consistency

This module formalizes Section 3.4 (`\label{ele}`, Eq. (5) `\label{des}`, Theorem 3
`\label{empiricaltheo}`, Eq. (6) `\label{empsqnorm}`) and the almost-sure divergence under
non-uniform alternatives in Section 3.1 of A. Cabaña and E. M. Cabaña, *"Brownian sheet and
uniformity tests on the hypercube"* (`arXiv:2509.06134v1`).

## Main definitions and results

- **Sample empirical CDF, empirical process, and single-point tent decomposition (Section 3.4)**:
  `empiricalCdfSample`, `empiricalProcessSample`, `singlePointTent`, `isTent_singlePointTent`,
  `cubeQuadrantIndicator_sub_coordProd_eq_sum` (Eq. (5)), and
  `tentOp_singlePoint`.
- **Empirical $H$-tents and squared-norm formula (Theorem 3)**:
  `empiricalTent`, `tentOp_empiricalProcessSample` (Theorem 3(i)), `empiricalTentSqNorm`,
  `empiricalTentSqNorm_nonneg`, and `integral_sq_empiricalTent` (Theorem 3(ii)).
- **Uniformity characterization and non-uniform divergence (Section 3.1)**:
  `eq_volume_of_cubeCdf_eq_coordProd`, `integral_sq_cubeCdf_sub_coordProd_pos`,
  `ae_tendsto_integral_sq_empiricalProcessSample_atTop`,
  `ae_tendsto_sum_empiricalTentSqNorm_atTop`, and `ae_tendsto_sup_empiricalTentSqNorm_atTop`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2509_06134

/-! ### 1. Sample Empirical CDF, Empirical Process, and Single-Point Ramp Decomposition -/

/-- Empirical cumulative distribution function
$F_{\mathcal{U}_n}(\mathbf{t}) =
\frac{1}{n} \sum_{i=1}^n \mathbf{1}_{\{\mathbf{U}_i \le \mathbf{t}\}}$
of a finite sample `U : Fin n → Cube01 p`. -/
def empiricalCdfSample {p : ℕ} (n : ℕ) (U : Fin n → Cube01 p) (t : Cube01 p) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, cubeQuadrantIndicator t (U i)

theorem empiricalCdfSample_def {p : ℕ} (n : ℕ) (U : Fin n → Cube01 p) (t : Cube01 p) :
    empiricalCdfSample n U t = (1 / (n : ℝ)) * ∑ i : Fin n, cubeQuadrantIndicator t (U i) := by
  rw [empiricalCdfSample]

@[simp]
theorem empiricalCdfSample_apply {p : ℕ} (n : ℕ) (U : Fin n → Cube01 p) (t : Cube01 p) :
    empiricalCdfSample n U t = (n : ℝ)⁻¹ * ∑ i : Fin n, cubeQuadrantIndicator t (U i) := by
  rw [empiricalCdfSample_def, one_div]

theorem empiricalCdfSample_mono {p : ℕ} (n : ℕ) (U : Fin n → Cube01 p) :
    Monotone (empiricalCdfSample n U) :=
  fun _ _ hst ↦ mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun _ _ ↦ cubeQuadrantIndicator_mono hst _) (by positivity)

/-- Bridge between finite-sample `empiricalCdfSample` and sequence-indexed
`ProbabilityTheory.cubeEmpiricalCdf`. -/
theorem empiricalCdfSample_eq_cubeEmpiricalCdf {p : ℕ} {Ω : Type*} (n : ℕ)
    (Y : ℕ → Ω → Cube01 p) (ω : Ω) (t : Cube01 p) :
    empiricalCdfSample n (fun i : Fin n ↦ Y i.1 ω) t = cubeEmpiricalCdf n Y ω t := by
  rw [empiricalCdfSample_apply, cubeEmpiricalCdf_def,
    Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ cubeQuadrantIndicator t (Y i ω))]

/-- Empirical process $W_{\mathcal{U}_n}(\mathbf{t}) =
\frac{1}{\sqrt{n}} \sum_{i=1}^n (\mathbf{1}_{\{\mathbf{U}_i \le \mathbf{t}\}} - |\mathbf{t}|)$
with respect to the uniform distribution on `Cube01 p`. -/
def empiricalProcessSample {p : ℕ} (n : ℕ) (U : Fin n → Cube01 p) (t : Cube01 p) : ℝ :=
  (1 / √(n : ℝ)) * ∑ i : Fin n, (cubeQuadrantIndicator t (U i) - coordProd t)

theorem empiricalProcessSample_def {p : ℕ} (n : ℕ) (U : Fin n → Cube01 p) (t : Cube01 p) :
    empiricalProcessSample n U t =
      (1 / √(n : ℝ)) * ∑ i : Fin n, (cubeQuadrantIndicator t (U i) - coordProd t) := by
  rw [empiricalProcessSample]

@[simp]
theorem empiricalProcessSample_apply {p : ℕ} (n : ℕ) (U : Fin n → Cube01 p) (t : Cube01 p) :
    empiricalProcessSample n U t =
      (√(n : ℝ))⁻¹ * ∑ i : Fin n, (cubeQuadrantIndicator t (U i) - coordProd t) := by
  rw [empiricalProcessSample_def, one_div]

/-- Bridge between `empiricalProcessSample` and `ProbabilityTheory.cubeEmpiricalProcess`
centered at `cubeCdf (volume : Measure (Cube01 p))`. -/
theorem empiricalProcessSample_eq_cubeEmpiricalProcess {p : ℕ} {Ω : Type*} (n : ℕ)
    (Y : ℕ → Ω → Cube01 p) (ω : Ω) (t : Cube01 p) :
    empiricalProcessSample n (fun i : Fin n ↦ Y i.1 ω) t =
      cubeEmpiricalProcess n Y (cubeCdf (volume : Measure (Cube01 p))) ω t := by
  rw [empiricalProcessSample_apply, cubeEmpiricalProcess_eq_inv_sqrt_mul_sum]
  simp_rw [cubeCdf_volume, coordProd_def]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦
    cubeQuadrantIndicator t (Y i ω) - ∏ j : Fin p, (t j : ℝ))]

theorem empiricalProcessSample_eq_sqrt_mul_sub {p : ℕ} {n : ℕ} (hn : 0 < n)
    (U : Fin n → Cube01 p) (t : Cube01 p) :
    empiricalProcessSample n U t = √(n : ℝ) * (empiricalCdfSample n U t - coordProd t) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq : √(n : ℝ) * (n : ℝ)⁻¹ = (√(n : ℝ))⁻¹ := by
    calc √(n : ℝ) * (n : ℝ)⁻¹
      _ = √(n : ℝ) * (√(n : ℝ) * √(n : ℝ))⁻¹ := by rw [Real.mul_self_sqrt hn_pos.le]
      _ = (√(n : ℝ))⁻¹ := by
          rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hn_pos), one_mul]
  rw [empiricalProcessSample_apply, empiricalCdfSample_apply, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub, ← mul_assoc,
    ← hsq, mul_sub, mul_assoc (√(n : ℝ)) (n : ℝ)⁻¹ (n : ℝ), inv_mul_cancel₀ hn_pos.ne']
  ring

/-- Single-point $H$-tent $\prod_{j \in H} (\mathbf{1}_{\{u_j \le t_j\}} - t_j)$ associated to
a point `u : Cube01 p`. -/
def singlePointTent {p : ℕ} (H : Finset (Fin p)) (u t : Cube01 p) : ℝ :=
  ∏ j ∈ H, ((if u j ≤ t j then (1 : ℝ) else 0) - (t j : ℝ))

theorem singlePointTent_def {p : ℕ} (H : Finset (Fin p)) (u t : Cube01 p) :
    singlePointTent H u t = ∏ j ∈ H, ((if u j ≤ t j then (1 : ℝ) else 0) - (t j : ℝ)) := by
  rw [singlePointTent]

@[simp]
theorem singlePointTent_apply {p : ℕ} (H : Finset (Fin p)) (u t : Cube01 p) :
    singlePointTent H u t = ∏ j ∈ H, ((if u j ≤ t j then (1 : ℝ) else 0) - (t j : ℝ)) := by
  rw [singlePointTent_def]

theorem singlePointTent_empty {p : ℕ} (u t : Cube01 p) :
    singlePointTent (∅ : Finset (Fin p)) u t = 1 := by
  simp

theorem singlePointTent_faceProj {p : ℕ} (H : Finset (Fin p)) (u t : Cube01 p) :
    singlePointTent H u (faceProj H t) = singlePointTent H u t := by
  rw [singlePointTent_def, singlePointTent_def]
  exact Finset.prod_congr rfl fun j hj ↦ by simp [faceProj_apply_of_mem hj]

theorem rampOfTent_singlePointTent {p : ℕ} (H : Finset (Fin p)) (u t : Cube01 p) :
    rampOfTent H (singlePointTent H u) t = offFaceProd H t * singlePointTent H u t := by
  rw [rampOfTent_def, singlePointTent_faceProj]

/-- When `u j > 0` for all `j ∈ H`, `singlePointTent H u` vanishes on `faceBoundary H`. -/
theorem isTent_singlePointTent {p : ℕ} {H : Finset (Fin p)} {u : Cube01 p}
    (hu : ∀ j ∈ H, 0 < (u j : ℝ)) : IsTent H (singlePointTent H u) := by
  rw [isTent_def]
  intro t ht
  rw [singlePointTent_def]
  rcases mem_faceBoundary_iff.mp ht with ⟨_, j, hjH, h0 | h1⟩
  · refine Finset.prod_eq_zero hjH ?_
    have hnotle : ¬ u j ≤ t j := by
      intro hle
      have hreal : (u j : ℝ) ≤ (t j : ℝ) := hle
      rw [h0] at hreal
      change (u j : ℝ) ≤ 0 at hreal
      linarith [hu j hjH]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnotle, h0]
    norm_num
  · refine Finset.prod_eq_zero hjH ?_
    have hle : u j ≤ t j := h1 ▸ (u j).2.2
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h, h1]
    norm_num

private theorem vanishesOnLowerBoundary_singlePointProcess {p : ℕ} {u : Cube01 p}
    (hu : ∀ j : Fin p, 0 < (u j : ℝ)) :
    vanishesOnLowerBoundary (fun t ↦ cubeQuadrantIndicator t u - coordProd t) := by
  rw [vanishesOnLowerBoundary_def]
  intro t ht
  rcases mem_lowerBoundary_iff.mp ht with ⟨j, htj⟩
  have hnotmem : u ∉ cubeQuadrant t := by
    intro hmem
    have hreal : (u j : ℝ) ≤ (t j : ℝ) := mem_cubeQuadrant.mp hmem j
    rw [htj] at hreal
    change (u j : ℝ) ≤ 0 at hreal
    linarith [hu j]
  have hprod : coordProd t = 0 := by
    rw [coordProd_def]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [htj])
  rw [cubeQuadrantIndicator_of_notMem hnotmem, hprod, sub_zero]

private theorem cubeQuadrantIndicator_eq_prod {p : ℕ} (t u : Cube01 p) :
    cubeQuadrantIndicator t u = ∏ j : Fin p, if u j ≤ t j then (1 : ℝ) else 0 := by
  by_cases hu : u ∈ cubeQuadrant t
  · rw [cubeQuadrantIndicator_of_mem hu]
    exact (Finset.prod_eq_one fun j _ ↦ by simp [mem_cubeQuadrant.mp hu j]).symm
  · rw [cubeQuadrantIndicator_of_notMem hu]
    have hex : ∃ j : Fin p, ¬ u j ≤ t j := by
      by_contra! hall
      exact hu (mem_cubeQuadrant.mpr hall)
    obtain ⟨j, hj⟩ := hex
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])).symm

/-- Ramp decomposition of a single-point empirical process
$W_{\{\mathbf{u}\}}(\mathbf{t}) = \mathbf{1}_{\{\mathbf{u} \le \mathbf{t}\}} - |\mathbf{t}|$
(Eq. (5)). -/
theorem cubeQuadrantIndicator_sub_coordProd_eq_sum {p : ℕ} (u t : Cube01 p) :
    cubeQuadrantIndicator t u - coordProd t =
      ∑ H ∈ Finset.univ.filter Finset.Nonempty, offFaceProd H t * singlePointTent H u t := by
  classical
  have hprod : cubeQuadrantIndicator t u =
      ∑ H : Finset (Fin p), offFaceProd H t * singlePointTent H u t := by
    rw [cubeQuadrantIndicator_eq_prod]
    have hsplit : ∀ j ∈ (Finset.univ : Finset (Fin p)),
        (if u j ≤ t j then (1 : ℝ) else 0) =
          ((if u j ≤ t j then (1 : ℝ) else 0) - (t j : ℝ)) + (t j : ℝ) := fun j _ ↦ by ring
    rw [Finset.prod_congr rfl hsplit, Finset.prod_add, Finset.powerset_univ]
    refine Finset.sum_congr rfl fun H _ ↦ ?_
    rw [offFaceProd_def, singlePointTent_def, mul_comm]
  have huniv : (Finset.univ : Finset (Finset (Fin p))) =
      insert ∅ (Finset.univ.filter Finset.Nonempty) := by
    ext H
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
      Finset.nonempty_iff_ne_empty]
    tauto
  conv_lhs =>
    rw [hprod, huniv, Finset.sum_insert (by simp), offFaceProd_empty, singlePointTent_empty,
      mul_one, add_sub_cancel_left]

/-- The $H$-tent of a single-point empirical process $W_{\{\mathbf{u}\}}$ is
`singlePointTent H u` when `u` has strictly positive coordinates and `H` is nonempty. -/
theorem tentOp_singlePoint {p : ℕ} {H : Finset (Fin p)} (hH : H.Nonempty)
    {u : Cube01 p} (hu : ∀ j : Fin p, 0 < (u j : ℝ)) :
    tentOp H (fun t ↦ cubeQuadrantIndicator t u - coordProd t) = singlePointTent H u := by
  classical
  let g : Cube01 p → ℝ := fun t ↦ cubeQuadrantIndicator t u - coordProd t
  have hg : vanishesOnLowerBoundary g := vanishesOnLowerBoundary_singlePointProcess hu
  let T : Finset (Fin p) → Cube01 p → ℝ :=
    fun K ↦ if K.Nonempty then singlePointTent K u else 0
  have hTent : ∀ K, IsTent K (T K) := by
    intro K
    by_cases hK : K.Nonempty
    · simp only [T, hK, ↓reduceIte]
      exact isTent_singlePointTent fun j _ ↦ hu j
    · simp only [T, hK, ↓reduceIte]
      exact IsTent.zero K
  have hProj : ∀ K t, T K (faceProj K t) = T K t := by
    intro K t
    by_cases hK : K.Nonempty
    · simp only [T, hK, ↓reduceIte, singlePointTent_faceProj]
    · simp only [T, hK, ↓reduceIte, Pi.zero_apply]
  have hEq : g = fun t ↦ ∑ K : Finset (Fin p), rampOfTent K (T K) t := by
    ext t
    have huniv : (Finset.univ : Finset (Finset (Fin p))) =
        insert ∅ (Finset.univ.filter Finset.Nonempty) := by
      ext K
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
        Finset.nonempty_iff_ne_empty]
      tauto
    rw [huniv, Finset.sum_insert (by simp)]
    have hempty : rampOfTent (∅ : Finset (Fin p)) (T ∅) t = 0 := by
      simp [T, rampOfTent_def]
    rw [hempty, zero_add]
    dsimp only [g]
    rw [cubeQuadrantIndicator_sub_coordProd_eq_sum u t]
    refine Finset.sum_congr rfl fun K hK ↦ ?_
    have hKne : K.Nonempty := (Finset.mem_filter.mp hK).2
    simp [T, hKne, rampOfTent_singlePointTent]
  have hT_eq : T = fun K ↦ tentOp K g :=
    (existsUnique_ramp_decomposition hg).unique ⟨hTent, hProj, hEq⟩
      ⟨isTent_tentOp hg, fun K t ↦ tentOp_faceProj K g t, funext fun t ↦ by
        rw [← sum_rampOp_eq hg t]
        exact Finset.sum_congr rfl fun K _ ↦ congrFun (rampOp_def K g) t⟩
  have hH_eq : T H = tentOp H g := congrFun hT_eq H
  simpa [T, hH] using hH_eq.symm

/-! ### 2. Explicit Empirical $H$-Tent and Closed-Form Squared Norm (Theorem 3) -/

private theorem tentOp_zero {p : ℕ} (H : Finset (Fin p)) :
    tentOp H (0 : Cube01 p → ℝ) = 0 := by
  ext t
  simp [tentOp_eq_altTent]

private theorem tentOp_sum {p : ℕ} {ι : Type*} (H : Finset (Fin p)) (s : Finset ι)
    (f : ι → Cube01 p → ℝ) :
    tentOp H (fun t ↦ ∑ i ∈ s, f i t) = fun t ↦ ∑ i ∈ s, tentOp H (f i) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa [Pi.zero_def] using tentOp_zero H
  | @insert a s ha ih =>
    have hfun : (fun t ↦ ∑ i ∈ insert a s, f i t) = f a + fun t ↦ ∑ i ∈ s, f i t := by
      ext t; simp [Finset.sum_insert ha]
    rw [hfun, tentOp_add, ih]
    ext t; simp [Finset.sum_insert ha]

/-- Explicit empirical $H$-tent
$T_{n,H}(\mathbf{t}) = \frac{1}{\sqrt{n}} \sum_{i=1}^n
\prod_{j \in H} (\mathbf{1}_{\{U_{i,j} \le t_j\}} - t_j)$
(Theorem 3(i)). -/
def empiricalTent {p : ℕ} (n : ℕ) (U : Fin n → Cube01 p) (H : Finset (Fin p))
    (t : Cube01 p) : ℝ :=
  (1 / √(n : ℝ)) * ∑ i : Fin n, singlePointTent H (U i) t

theorem empiricalTent_def {p : ℕ} (n : ℕ) (U : Fin n → Cube01 p) (H : Finset (Fin p))
    (t : Cube01 p) :
    empiricalTent n U H t = (1 / √(n : ℝ)) * ∑ i : Fin n, singlePointTent H (U i) t := by
  rw [empiricalTent]

@[simp]
theorem empiricalTent_apply {p : ℕ} (n : ℕ) (U : Fin n → Cube01 p) (H : Finset (Fin p))
    (t : Cube01 p) :
    empiricalTent n U H t = (√(n : ℝ))⁻¹ * ∑ i : Fin n, singlePointTent H (U i) t := by
  rw [empiricalTent_def, one_div]

theorem empiricalProcessSample_eq_sum_rampOfTent_empiricalTent {p : ℕ} (n : ℕ)
    (U : Fin n → Cube01 p) (t : Cube01 p) :
    empiricalProcessSample n U t =
      ∑ H ∈ Finset.univ.filter Finset.Nonempty, rampOfTent H (empiricalTent n U H) t := by
  rw [empiricalProcessSample_apply]
  simp_rw [cubeQuadrantIndicator_sub_coordProd_eq_sum _ t]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun H _ ↦ ?_
  rw [rampOfTent_def, empiricalTent_apply]
  simp_rw [singlePointTent_faceProj]
  rw [← Finset.mul_sum]
  ring

/-- Theorem 3(i): when $n > 0$, all sample coordinates are strictly
positive, and $H \neq \emptyset$, the $H$-tent operator applied to `empiricalProcessSample n U`
equals `empiricalTent n U H`. -/
theorem tentOp_empiricalProcessSample {p : ℕ} {n : ℕ} (hn : 0 < n)
    {U : Fin n → Cube01 p} (hU : ∀ (i : Fin n) (j : Fin p), 0 < (U i j : ℝ))
    {H : Finset (Fin p)} (hH : H.Nonempty) :
    tentOp H (empiricalProcessSample n U) = empiricalTent n U H := by
  have _ := hn
  have hproc : empiricalProcessSample n U =
      (1 / √(n : ℝ)) • (fun t ↦ ∑ i : Fin n, (cubeQuadrantIndicator t (U i) - coordProd t)) := by
    ext t; simp
  rw [hproc, tentOp_smul, tentOp_sum]
  ext t
  simp only [Pi.smul_apply, smul_eq_mul, empiricalTent_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact congrFun (tentOp_singlePoint hH (hU i)) t

/-- Closed-form squared $L^2(C_H)$ norm
$\|T_{n,H}\|^2 = \frac{1}{n} \sum_{h,i=1}^n \prod_{j \in H}
\left(\frac{U_{h,j}^2 + U_{i,j}^2}{2} - U_{h,j} \vee U_{i,j} + \frac{1}{3}\right)$
of the empirical $H$-tent (Eq. (6)). -/
def empiricalTentSqNorm {p : ℕ} (n : ℕ) (U : Fin n → Cube01 p)
    (H : Finset (Fin p)) : ℝ :=
  (1 / (n : ℝ)) * ∑ h : Fin n, ∑ i : Fin n,
    ∏ j ∈ H, (((U h j : ℝ) ^ 2 + (U i j : ℝ) ^ 2) / 2 - max (U h j : ℝ) (U i j : ℝ) + 1 / 3)

theorem empiricalTentSqNorm_def {p : ℕ} (n : ℕ) (U : Fin n → Cube01 p)
    (H : Finset (Fin p)) :
    empiricalTentSqNorm n U H = (1 / (n : ℝ)) * ∑ h : Fin n, ∑ i : Fin n,
      ∏ j ∈ H, (((U h j : ℝ) ^ 2 + (U i j : ℝ) ^ 2) / 2 -
        max (U h j : ℝ) (U i j : ℝ) + 1 / 3) := by
  rw [empiricalTentSqNorm]

private theorem integrable_finset_sum_cube {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum_cube {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_cube s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem integral_unitInterval_coe_eq_interval {f : ℝ → ℝ} :
    ∫ t : unitInterval, f (t : ℝ) = ∫ x in (0 : ℝ)..1, f x := by
  have hmp : MeasurePreserving ((↑) : unitInterval → ℝ) volume (volume.restrict unitInterval) :=
    unitInterval.measurePreserving_coe
  have hcomp : ∫ x in unitInterval, f x = ∫ t : unitInterval, f (t : ℝ) := by
    rw [← hmp.map_eq, unitInterval.measurableEmbedding_coe.integral_map]
  rw [← hcomp, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]

private theorem intervalIntegral_indicator_le_one (a : unitInterval) :
    ∫ x in (0 : ℝ)..1, (if (a : ℝ) ≤ x then (1 : ℝ) else 0) = 1 - (a : ℝ) := by
  have ha0 : (0 : ℝ) ≤ (a : ℝ) := a.2.1
  have ha1 : (a : ℝ) ≤ 1 := a.2.2
  have hint1 :
      IntervalIntegrable (fun x : ℝ ↦ if (a : ℝ) ≤ x then (1 : ℝ) else 0) volume 0 (a : ℝ) :=
    ⟨((integrableOn_const (s := Set.Ioo 0 (a : ℝ)) (C := (0 : ℝ))
        (hs := measure_Ioo_lt_top.ne)).congr_fun
      (fun x hx ↦ by simp [not_le.mpr hx.2]) measurableSet_Ioo).congr_set_ae
        (Ioo_ae_eq_Ioc (μ := volume)).symm,
      by rw [Set.Ioc_eq_empty (not_lt.mpr ha0)]; exact integrableOn_empty⟩
  have hint2 :
      IntervalIntegrable (fun x : ℝ ↦ if (a : ℝ) ≤ x then (1 : ℝ) else 0) volume (a : ℝ) 1 :=
    ⟨(integrableOn_const (s := Set.Ioc (a : ℝ) 1) (C := (1 : ℝ))
        (hs := measure_Ioc_lt_top.ne)).congr_fun
      (fun x hx ↦ by simp [hx.1.le]) measurableSet_Ioc,
      by rw [Set.Ioc_eq_empty (not_lt.mpr ha1)]; exact integrableOn_empty⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have h1 : ∫ x in (0 : ℝ)..(a : ℝ), (if (a : ℝ) ≤ x then (1 : ℝ) else 0) = 0 := by
    rw [intervalIntegral.integral_of_le ha0, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    simp [not_le.mpr hx.2]
  have h2 : ∫ x in (a : ℝ)..1, (if (a : ℝ) ≤ x then (1 : ℝ) else 0) = 1 - (a : ℝ) := by
    have hcongr : ∫ x in (a : ℝ)..1, (if (a : ℝ) ≤ x then (1 : ℝ) else 0) =
        ∫ _x in (a : ℝ)..1, (1 : ℝ) := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx ↦ ?_)
      rw [Set.uIoc_of_le ha1] at hx
      simp [hx.1.le]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  rw [h1, h2, zero_add]

private theorem intervalIntegral_indicator_le_mul_id (a : unitInterval) :
    ∫ x in (0 : ℝ)..1, (if (a : ℝ) ≤ x then x else 0) = (1 - (a : ℝ) ^ 2) / 2 := by
  have ha0 : (0 : ℝ) ≤ (a : ℝ) := a.2.1
  have ha1 : (a : ℝ) ≤ 1 := a.2.2
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ if (a : ℝ) ≤ x then x else 0) volume 0 (a : ℝ) :=
    ⟨((integrableOn_const (s := Set.Ioo 0 (a : ℝ)) (C := (0 : ℝ))
        (hs := measure_Ioo_lt_top.ne)).congr_fun
      (fun x hx ↦ by simp [not_le.mpr hx.2]) measurableSet_Ioo).congr_set_ae
        (Ioo_ae_eq_Ioc (μ := volume)).symm,
      by rw [Set.Ioc_eq_empty (not_lt.mpr ha0)]; exact integrableOn_empty⟩
  have hint2 : IntervalIntegrable (fun x : ℝ ↦ if (a : ℝ) ≤ x then x else 0) volume (a : ℝ) 1 :=
    ⟨intervalIntegral.intervalIntegrable_id.1.congr_fun
      (fun x hx ↦ by simp [hx.1.le]) measurableSet_Ioc,
      by rw [Set.Ioc_eq_empty (not_lt.mpr ha1)]; exact integrableOn_empty⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have h1 : ∫ x in (0 : ℝ)..(a : ℝ), (if (a : ℝ) ≤ x then x else 0) = 0 := by
    rw [intervalIntegral.integral_of_le ha0, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    simp [not_le.mpr hx.2]
  have h2 : ∫ x in (a : ℝ)..1, (if (a : ℝ) ≤ x then x else 0) = (1 - (a : ℝ) ^ 2) / 2 := by
    have hcongr : ∫ x in (a : ℝ)..1, (if (a : ℝ) ≤ x then x else 0) =
        ∫ x in (a : ℝ)..1, x := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx ↦ ?_)
      rw [Set.uIoc_of_le ha1] at hx
      simp [hx.1.le]
    rw [hcongr, integral_id]
    ring
  rw [h1, h2, zero_add]

private theorem integral_unitInterval_singlePointFactor_mul (u v : unitInterval) :
    ∫ t : unitInterval,
        ((if u ≤ t then (1 : ℝ) else 0) - (t : ℝ)) *
          ((if v ≤ t then (1 : ℝ) else 0) - (t : ℝ)) =
      ((u : ℝ) ^ 2 + (v : ℝ) ^ 2) / 2 - max (u : ℝ) (v : ℝ) + 1 / 3 := by
  have hpoint : ∀ x : ℝ,
      ((if (u : ℝ) ≤ x then (1 : ℝ) else 0) - x) *
        ((if (v : ℝ) ≤ x then (1 : ℝ) else 0) - x) =
      (if ((max u v : unitInterval) : ℝ) ≤ x then (1 : ℝ) else 0) -
        (if (u : ℝ) ≤ x then x else 0) - (if (v : ℝ) ≤ x then x else 0) + x ^ 2 := by
    intro x
    by_cases hu : (u : ℝ) ≤ x <;> by_cases hv : (v : ℝ) ≤ x
    · have hm : ((max u v : unitInterval) : ℝ) ≤ x := max_le hu hv
      simp [hu, hv]; ring
    · have hm : ¬ ((max u v : unitInterval) : ℝ) ≤ x :=
        not_le.mpr (lt_max_of_lt_right (not_le.mp hv))
      simp [hu, hv]; ring
    · have hm : ¬ ((max u v : unitInterval) : ℝ) ≤ x :=
        not_le.mpr (lt_max_of_lt_left (not_le.mp hu))
      simp [hu, hv]; ring
    · have hm : ¬ ((max u v : unitInterval) : ℝ) ≤ x :=
        not_le.mpr (lt_max_of_lt_left (not_le.mp hu))
      simp [hu, hv]; ring
  have hint_ind : ∀ a : unitInterval,
      IntervalIntegrable (fun x : ℝ ↦ if (a : ℝ) ≤ x then (1 : ℝ) else 0) volume 0 1 := by
    intro a
    refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
      (measurable_const.indicator measurableSet_Ici).aestronglyMeasurable ?_
    refine ae_of_all _ fun x ↦ ?_
    dsimp only
    split_ifs <;> simp
  have hint_id : ∀ a : unitInterval,
      IntervalIntegrable (fun x : ℝ ↦ if (a : ℝ) ≤ x then x else 0) volume 0 1 := by
    intro a
    have hmeas : Measurable (fun x : ℝ ↦ if (a : ℝ) ≤ x then x else 0) :=
      measurable_id.indicator measurableSet_Ici
    refine ((intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
      hmeas.aestronglyMeasurable ?_)
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
    refine ae_of_all _ fun x hx ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hx
    split_ifs <;> simp [abs_of_nonneg hx.1.le, hx.2]
  have hint_sq : IntervalIntegrable (fun x : ℝ ↦ x ^ 2) volume 0 1 :=
    (continuous_pow 2).intervalIntegrable 0 1
  change ∫ t : unitInterval,
      ((if (u : ℝ) ≤ (t : ℝ) then (1 : ℝ) else 0) - (t : ℝ)) *
        ((if (v : ℝ) ≤ (t : ℝ) then (1 : ℝ) else 0) - (t : ℝ)) = _
  rw [integral_unitInterval_coe_eq_interval
    (f := fun x : ℝ ↦
      ((if (u : ℝ) ≤ x then (1 : ℝ) else 0) - x) *
        ((if (v : ℝ) ≤ x then (1 : ℝ) else 0) - x))]
  simp_rw [hpoint]
  rw [intervalIntegral.integral_add ((hint_ind _).sub (hint_id _)|>.sub (hint_id _)) hint_sq,
    intervalIntegral.integral_sub ((hint_ind _).sub (hint_id _)) (hint_id _),
    intervalIntegral.integral_sub (hint_ind _) (hint_id _),
    intervalIntegral_indicator_le_one, intervalIntegral_indicator_le_mul_id,
    intervalIntegral_indicator_le_mul_id, integral_pow]
  have hmax : ((max u v : unitInterval) : ℝ) = max (u : ℝ) (v : ℝ) := rfl
  rw [hmax]
  norm_num
  ring

private theorem integral_prod_singlePointTent {p : ℕ} (H : Finset (Fin p)) (u v : Cube01 p) :
    ∫ z : H → unitInterval,
        singlePointTent H u (fun j ↦ if hj : j ∈ H then z ⟨j, hj⟩ else 1) *
          singlePointTent H v (fun j ↦ if hj : j ∈ H then z ⟨j, hj⟩ else 1) =
      ∏ j ∈ H, (((u j : ℝ) ^ 2 + (v j : ℝ) ^ 2) / 2 - max (u j : ℝ) (v j : ℝ) + 1 / 3) := by
  have hrew : ∀ z : H → unitInterval,
      singlePointTent H u (fun j ↦ if hj : j ∈ H then z ⟨j, hj⟩ else 1) *
        singlePointTent H v (fun j ↦ if hj : j ∈ H then z ⟨j, hj⟩ else 1) =
      ∏ j : H,
        (((if u j.1 ≤ z j then (1 : ℝ) else 0) - (z j : ℝ)) *
          ((if v j.1 ≤ z j then (1 : ℝ) else 0) - (z j : ℝ))) := by
    intro z
    rw [singlePointTent_def, singlePointTent_def, ← Finset.prod_coe_sort H,
      ← Finset.prod_coe_sort H, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [j.2]
  simp_rw [hrew]
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod
    (fun (j : H) (x : unitInterval) ↦
      ((if u j.1 ≤ x then (1 : ℝ) else 0) - (x : ℝ)) *
        ((if v j.1 ≤ x then (1 : ℝ) else 0) - (x : ℝ)))]
  simp_rw [integral_unitInterval_singlePointFactor_mul]
  exact Finset.prod_coe_sort H fun j ↦
    ((u j : ℝ) ^ 2 + (v j : ℝ) ^ 2) / 2 - max (u j : ℝ) (v j : ℝ) + 1 / 3

private theorem finset_prod_abs_le_one {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, |f i| ≤ 1) : |∏ i ∈ s, f i| ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, abs_mul]
    have ha1 := hf a (Finset.mem_insert_self a s)
    have hs1 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    nlinarith [abs_nonneg (f a), abs_nonneg (∏ i ∈ s, f i)]

private theorem integrable_singlePointTent_mul {p : ℕ} (H : Finset (Fin p)) (u v : Cube01 p) :
    Integrable (fun z : H → unitInterval ↦
      singlePointTent H u (fun j ↦ if hj : j ∈ H then z ⟨j, hj⟩ else 1) *
        singlePointTent H v (fun j ↦ if hj : j ∈ H then z ⟨j, hj⟩ else 1)) volume := by
  have hmeas : Measurable (fun z : H → unitInterval ↦
      singlePointTent H u (fun j ↦ if hj : j ∈ H then z ⟨j, hj⟩ else 1) *
        singlePointTent H v (fun j ↦ if hj : j ∈ H then z ⟨j, hj⟩ else 1)) := by
    have h1 : ∀ w : Cube01 p, Measurable (fun z : H → unitInterval ↦
        singlePointTent H w (fun j ↦ if hj : j ∈ H then z ⟨j, hj⟩ else 1)) := by
      intro w
      simp only [singlePointTent_def]
      refine Finset.measurable_prod H fun j hj ↦ Measurable.sub ?_ ?_
      · have hcomp : (fun z : H → unitInterval ↦
              if w j ≤ (if hj' : j ∈ H then z ⟨j, hj'⟩ else 1) then (1 : ℝ) else 0) =
            (Set.Ici (w j)).indicator (fun _ ↦ (1 : ℝ)) ∘
              (fun z : H → unitInterval ↦ z ⟨j, hj⟩) := by
          ext z; simp [hj, Set.indicator_apply]
        rw [hcomp]
        exact (measurable_const.indicator measurableSet_Ici).comp (measurable_pi_apply _)
      · have h2 : Measurable (fun z : H → unitInterval ↦ ((z ⟨j, hj⟩ : unitInterval) : ℝ)) :=
          continuous_subtype_val.measurable.comp (measurable_pi_apply (⟨j, hj⟩ : H))
        simpa [hj] using h2
    exact (h1 u).mul (h1 v)
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun z ↦ ?_)
  have h1 : ∀ w : Cube01 p,
      |singlePointTent H w (fun j ↦ if hj : j ∈ H then z ⟨j, hj⟩ else 1)| ≤ 1 := by
    intro w
    rw [singlePointTent_def]
    refine finset_prod_abs_le_one H fun j hj ↦ ?_
    simp only [hj, ↓reduceDIte]
    have hz0 : 0 ≤ (z ⟨j, hj⟩ : ℝ) := (z ⟨j, hj⟩).2.1
    have hz1 : (z ⟨j, hj⟩ : ℝ) ≤ 1 := (z ⟨j, hj⟩).2.2
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [abs_nonneg (singlePointTent H u (fun j ↦ if hj : j ∈ H then z ⟨j, hj⟩ else 1)),
    abs_nonneg (singlePointTent H v (fun j ↦ if hj : j ∈ H then z ⟨j, hj⟩ else 1)), h1 u, h1 v]

/-- Theorem 3(ii): for $n > 0$ and any sample `U : Fin n → Cube01 p`,
the squared $L^2(C_H)$ norm of `empiricalTent n U H` equals `empiricalTentSqNorm n U H`. -/
theorem integral_sq_empiricalTent {p : ℕ} {n : ℕ} (hn : 0 < n) (U : Fin n → Cube01 p)
    (H : Finset (Fin p)) :
    ∫ u : H → unitInterval,
        (empiricalTent n U H (fun j ↦ if hj : j ∈ H then u ⟨j, hj⟩ else 1)) ^ 2 =
      empiricalTentSqNorm n U H := by
  have _ := hn
  have hsq : ∀ z : H → unitInterval,
      (empiricalTent n U H (fun j ↦ if hj : j ∈ H then z ⟨j, hj⟩ else 1)) ^ 2 =
        (1 / (n : ℝ)) * ∑ h : Fin n, ∑ i : Fin n,
          singlePointTent H (U h) (fun j ↦ if hj : j ∈ H then z ⟨j, hj⟩ else 1) *
            singlePointTent H (U i) (fun j ↦ if hj : j ∈ H then z ⟨j, hj⟩ else 1) := by
    intro z
    rw [empiricalTent_def, mul_pow,
      sq (∑ i : Fin n, singlePointTent H (U i) (fun j ↦ if hj : j ∈ H then z ⟨j, hj⟩ else 1)),
      Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hc : (1 / √(n : ℝ)) ^ 2 = 1 / (n : ℝ) := by
      rw [one_div, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), one_div]
    rw [hc]
  simp_rw [hsq]
  rw [MeasureTheory.integral_const_mul,
    integral_finset_sum_cube _ fun h _ ↦
      integrable_finset_sum_cube _ fun i _ ↦ integrable_singlePointTent_mul H (U h) (U i)]
  rw [empiricalTentSqNorm_def]
  congr 1
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [integral_finset_sum_cube _ fun i _ ↦ integrable_singlePointTent_mul H (U h) (U i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact integral_prod_singlePointTent H (U h) (U i)

/-- Nonnegativity of `empiricalTentSqNorm n U H` for every `n`, `U`, and `H`. -/
theorem empiricalTentSqNorm_nonneg {p : ℕ} (n : ℕ) (U : Fin n → Cube01 p)
    (H : Finset (Fin p)) :
    0 ≤ empiricalTentSqNorm n U H := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [empiricalTentSqNorm_def]
  · rw [← integral_sq_empiricalTent hn U H]
    exact integral_nonneg fun _ ↦ sq_nonneg _

/-! ### 3. Uniformity Characterization and Non-Uniform Divergence (Section 3.1) -/

private theorem continuous_coordProd {p : ℕ} : Continuous (coordProd (p := p)) := by
  have heq : coordProd (p := p) = fun t ↦ ∏ j : Fin p, (t j : ℝ) := funext coordProd_def
  rw [heq]
  fun_prop

private theorem coordProd_mem_Icc {p : ℕ} (t : Cube01 p) : coordProd t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [coordProd_def, ← cubeCdf_volume]
  exact ⟨cubeCdf_nonneg volume t, cubeCdf_le_one volume t⟩

private theorem tendsto_prod_finset {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (l i))) :
    Tendsto (fun k ↦ ∏ i ∈ s, f i k) atTop (nhds (∏ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Uniqueness of the uniform measure on `Cube01 p` from its cumulative distribution function:
any Borel probability measure `μ` on `Cube01 p` satisfying `cubeCdf μ t = coordProd t` for all
`t : Cube01 p` equals `volume`. -/
theorem eq_volume_of_cubeCdf_eq_coordProd {p : ℕ} (μ : Measure (Cube01 p))
    [IsProbabilityMeasure μ] (hμ : ∀ t : Cube01 p, cubeCdf μ t = coordProd t) :
    μ = volume := by
  let C : Set (Set (Cube01 p)) := Set.range (cubeQuadrant (l := p))
  have hpi : IsPiSystem C := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ _
    exact ⟨x ⊓ y, cubeQuadrant_inf x y⟩
  have hgen : (inferInstance : MeasurableSpace (Cube01 p)) = MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · rw [MeasurableSpace.pi_eq_generateFrom_projections]
      refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨r, A, hA, rfl⟩
      rw [BorelSpace.measurable_eq (α := unitInterval),
        borel_eq_generateFrom_Iic unitInterval] at hA
      induction A, hA using MeasurableSpace.generateFrom_induction with
      | hC s hs _ =>
        rcases hs with ⟨a, rfl⟩
        refine MeasurableSpace.measurableSet_generateFrom ⟨Function.update 1 r a, ?_⟩
        rw [cubeQuadrant_update_one]
        rfl
      | empty => simp
      | compl s _ ih => exact ih.compl
      | iUnion f _ ih =>
        rw [Set.preimage_iUnion]
        exact MeasurableSet.iUnion ih
    · rintro _ ⟨t, rfl⟩
      exact measurableSet_cubeQuadrant t
  refine MeasureTheory.ext_of_generate_finite C hgen hpi ?_ (by simp)
  rintro _ ⟨t, rfl⟩
  have hfin1 : μ (cubeQuadrant t) ≠ ⊤ := measure_ne_top μ _
  have hfin2 : (volume : Measure (Cube01 p)) (cubeQuadrant t) ≠ ⊤ := measure_ne_top volume _
  rw [← ENNReal.toReal_eq_toReal_iff' hfin1 hfin2, ← measureReal_def, ← measureReal_def,
    ← cubeCdf_def, ← cubeCdf_def, hμ t, cubeCdf_volume, coordProd_def]

private theorem exists_lt_one_cubeCdf_ne {p : ℕ} (μ : Measure (Cube01 p))
    [IsProbabilityMeasure μ] (hμ : μ ≠ volume) :
    ∃ s : Cube01 p, (∀ r : Fin p, (s r : ℝ) < 1) ∧ cubeCdf μ s ≠ coordProd s := by
  by_contra! hall
  refine hμ (eq_volume_of_cubeCdf_eq_coordProd μ fun t ↦ ?_)
  let a : ℕ → Cube01 p := fun k _ ↦ ⟨1 - 1 / ((k : ℝ) + 2), by
    have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    rw [sub_nonneg, div_le_one hk]
    linarith, by
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    linarith⟩
  have ha_lt : ∀ (k : ℕ) (r : Fin p), (a k r : ℝ) < 1 := by
    intro k r
    dsimp [a]
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    linarith
  have ha_mono : Monotone a := by
    intro m n hmn r
    dsimp [a]
    change 1 - 1 / ((m : ℝ) + 2) ≤ 1 - 1 / ((n : ℝ) + 2)
    have hmn' : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
    have hdiv : 1 / ((n : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) hmn'
    linarith
  have ha_tendsto : ∀ r : Fin p, Tendsto (fun k ↦ (a k r : ℝ)) atTop (nhds 1) := by
    intro r
    have h0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (nhds 0) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1)).congr fun k ↦ by
          dsimp [Function.comp_def]
          push_cast
          ring_nf
    simpa [a] using tendsto_const_nhds.sub h0
  let U : Set (Cube01 p) := {z : Cube01 p | ∀ r : Fin p, (z r : ℝ) < 1}
  have hU_union : (⋃ k : ℕ, cubeQuadrant (a k)) = U := by
    ext z
    simp only [Set.mem_iUnion, mem_cubeQuadrant, U, Set.mem_ofPred_eq]
    refine ⟨fun ⟨k, hk⟩ r ↦ lt_of_le_of_lt (hk r) (ha_lt k r), fun hz ↦ ?_⟩
    have hex : ∀ r : Fin p, ∃ k : ℕ, (z r : ℝ) ≤ (a k r : ℝ) := by
      intro r
      have hev := (ha_tendsto r).eventually (lt_mem_nhds (hz r))
      obtain ⟨k, hk⟩ := hev.exists
      exact ⟨k, hk.le⟩
    choose K hK using hex
    refine ⟨Finset.univ.sup K, fun r ↦ (hK r).trans ?_⟩
    exact ha_mono (Finset.le_sup (Finset.mem_univ r)) r
  have hU_meas : MeasurableSet U := by
    rw [← hU_union]
    exact MeasurableSet.iUnion fun k ↦ measurableSet_cubeQuadrant _
  have hμ_U : μ U = 1 := by
    have hlim : Tendsto (fun k ↦ μ (cubeQuadrant (a k))) atTop
        (nhds (μ (⋃ k, cubeQuadrant (a k)))) :=
      tendsto_measure_iUnion_atTop fun m n hmn ↦ cubeQuadrant_mono (ha_mono hmn)
    rw [hU_union] at hlim
    have hval : ∀ k : ℕ, μ (cubeQuadrant (a k)) = ENNReal.ofReal (coordProd (a k)) := by
      intro k
      have heq := hall (a k) (ha_lt k)
      rw [cubeCdf_def, measureReal_def] at heq
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), heq]
    simp_rw [hval] at hlim
    have hprod_lim : Tendsto (fun k ↦ ENNReal.ofReal (coordProd (a k))) atTop (nhds 1) := by
      have hreal : Tendsto (fun k ↦ coordProd (a k)) atTop (nhds 1) := by
        simpa [coordProd_def] using
          tendsto_prod_finset (Finset.univ : Finset (Fin p)) fun r _ ↦ ha_tendsto r
      have hcomp := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
      simpa [Function.comp_def] using hcomp
    exact tendsto_nhds_unique hlim hprod_lim
  have hμ_t_eq : μ (cubeQuadrant t) = μ (cubeQuadrant t ∩ U) := by
    have hcompl : μ (cubeQuadrant t \ U) = 0 :=
      measure_mono_null (Set.sdiff_subset_compl (s := cubeQuadrant t) (t := U))
        (by rw [prob_compl_eq_zero_iff hU_meas]; exact hμ_U)
    have hpart := measure_inter_add_sdiff (cubeQuadrant t) hU_meas (μ := μ)
    rw [hcompl, add_zero] at hpart
    exact hpart.symm
  have hcap_union : (⋃ k : ℕ, cubeQuadrant (t ⊓ a k)) = cubeQuadrant t ∩ U := by
    ext z
    simp only [Set.mem_iUnion, mem_cubeQuadrant, Pi.inf_apply, le_inf_iff, Set.mem_inter_iff]
    refine ⟨fun ⟨k, h⟩ ↦ ⟨fun r ↦ (h r).1, ?_⟩, fun ⟨hzt, hzU⟩ ↦ ?_⟩
    · have : z ∈ ⋃ k, cubeQuadrant (a k) := Set.mem_iUnion.mpr ⟨k, fun r ↦ (h r).2⟩
      rwa [hU_union] at this
    · rw [← hU_union, Set.mem_iUnion] at hzU
      obtain ⟨k, hka⟩ := hzU
      exact ⟨k, fun r ↦ ⟨hzt r, hka r⟩⟩
  have hlim_t : Tendsto (fun k ↦ μ (cubeQuadrant (t ⊓ a k))) atTop
      (nhds (μ (⋃ k, cubeQuadrant (t ⊓ a k)))) :=
    tendsto_measure_iUnion_atTop fun m n hmn ↦
      cubeQuadrant_mono (inf_le_inf_left t (ha_mono hmn))
  rw [hcap_union, ← hμ_t_eq] at hlim_t
  have hval_t : ∀ k : ℕ, μ (cubeQuadrant (t ⊓ a k)) = ENNReal.ofReal (coordProd (t ⊓ a k)) := by
    intro k
    have hlt : ∀ r : Fin p, ((t ⊓ a k) r : ℝ) < 1 := fun r ↦
      lt_of_le_of_lt (inf_le_right : (t ⊓ a k) r ≤ a k r) (ha_lt k r)
    have heq := hall (t ⊓ a k) hlt
    rw [cubeCdf_def, measureReal_def] at heq
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), heq]
  simp_rw [hval_t] at hlim_t
  have hprod_t : Tendsto (fun k ↦ ENNReal.ofReal (coordProd (t ⊓ a k))) atTop
      (nhds (ENNReal.ofReal (coordProd t))) := by
    have hreal : Tendsto (fun k ↦ coordProd (t ⊓ a k)) atTop (nhds (coordProd t)) := by
      simp only [coordProd_def, Pi.inf_apply]
      refine tendsto_prod_finset (Finset.univ : Finset (Fin p)) fun r _ ↦ ?_
      have hmin : min (t r : ℝ) 1 = (t r : ℝ) := min_eq_left (t r).2.2
      rw [← hmin]
      exact (tendsto_const_nhds (x := (t r : ℝ))).min (ha_tendsto r)
    have hcomp := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
    simpa [Function.comp_def] using hcomp
  have heq_enn : μ (cubeQuadrant t) = ENNReal.ofReal (coordProd t) :=
    tendsto_nhds_unique hlim_t hprod_t
  rw [cubeCdf_def, measureReal_def, heq_enn,
    ENNReal.toReal_ofReal (coordProd_mem_Icc t).1]

private theorem exists_box_cubeCdf_gap {p : ℕ} (μ : Measure (Cube01 p))
    [IsProbabilityMeasure μ] (hμ : μ ≠ volume) :
    ∃ (s₀ : Cube01 p) (B : Set (Cube01 p)) (Δ : ℝ),
      MeasurableSet B ∧ 0 < volume.real B ∧ 0 < Δ ∧
      ((∀ t ∈ B, s₀ ≤ t ∧ coordProd t + Δ ≤ cubeCdf μ s₀) ∨
       (∀ t ∈ B, t ≤ s₀ ∧ cubeCdf μ s₀ + Δ ≤ coordProd t)) := by
  obtain ⟨s₀, hs₀_lt, hne⟩ := exists_lt_one_cubeCdf_ne μ hμ
  have hcont : Continuous (coordProd (p := p)) := continuous_coordProd
  set Δ := |cubeCdf μ s₀ - coordProd s₀| / 2
  have hΔ : 0 < Δ := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
  obtain ⟨η, hη_pos, hη_cont⟩ := Metric.continuousAt_iff.mp hcont.continuousAt Δ hΔ
  have hp_pos : 0 < p := by
    by_contra! hp0
    have hp : p = 0 := Nat.eq_zero_of_le_zero hp0
    subst hp
    have heq0 : s₀ = 1 := Subsingleton.elim _ _
    rw [heq0, cubeCdf_one, coordProd_one] at hne
    exact hne rfl
  have huniv_ne : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp_pos⟩, Finset.mem_univ _⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hdiff : cubeCdf μ s₀ + 2 * Δ = coordProd s₀ := by
      dsimp only [Δ]
      rw [abs_of_neg (sub_neg.mpr hlt)]
      linarith
    have hs₀_pos : ∀ r : Fin p, 0 < (s₀ r : ℝ) := by
      by_contra! hex
      obtain ⟨r₀, hr₀⟩ := hex
      have hr0 : (s₀ r₀ : ℝ) = 0 := le_antisymm hr₀ (s₀ r₀).2.1
      have hcp0 : coordProd s₀ = 0 := by
        rw [coordProd_def]
        exact Finset.prod_eq_zero (Finset.mem_univ r₀) hr0
      linarith [cubeCdf_nonneg μ s₀]
    let δ : ℝ := min (η / 2) (Finset.univ.inf' huniv_ne fun r : Fin p ↦ (s₀ r : ℝ))
    have hδ_pos : 0 < δ := by
      refine lt_min (half_pos hη_pos) ?_
      rw [Finset.lt_inf'_iff huniv_ne]
      intro r _; exact hs₀_pos r
    let lo : Fin p → unitInterval := fun r ↦ ⟨(s₀ r : ℝ) - δ, by
      have : δ ≤ (s₀ r : ℝ) := (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ r))
      linarith, by linarith [(s₀ r).2.2]⟩
    let B : Set (Cube01 p) :=
      {t : Cube01 p | ∀ r : Fin p, (s₀ r : ℝ) - δ ≤ (t r : ℝ) ∧ t r ≤ s₀ r}
    have hB_pi : B = Set.univ.pi fun r : Fin p ↦ Set.Icc (lo r) (s₀ r) := by
      ext t
      simp only [B, lo, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc]
      rfl
    have hB_meas : MeasurableSet B := by
      rw [hB_pi]
      exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    have hB_vol : 0 < volume.real B := by
      rw [hB_pi, measureReal_def, show (volume : Measure (Cube01 p)) =
          Measure.pi (fun _ : Fin p ↦ (volume : Measure unitInterval)) from rfl, Measure.pi_pi]
      have hfac : ∀ r : Fin p,
          (volume : Measure unitInterval) (Set.Icc (lo r) (s₀ r)) = ENNReal.ofReal δ := by
        intro r
        rw [unitInterval.volume_def, Measure.comap_apply Subtype.val Subtype.val_injective
          (fun _ hs ↦ unitInterval.measurableEmbedding_coe.measurableSet_image.mpr hs)
          volume measurableSet_Icc]
        have himg : Subtype.val '' Set.Icc (lo r) (s₀ r) =
            Set.Icc ((s₀ r : ℝ) - δ) (s₀ r : ℝ) := by
          ext x
          constructor
          · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
            exact ⟨hy1, hy2⟩
          · rintro ⟨h1, h2⟩
            have h0 : 0 ≤ x := by
              have : δ ≤ (s₀ r : ℝ) :=
                (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ r))
              linarith
            exact ⟨⟨x, h0, h2.trans (s₀ r).2.2⟩, ⟨h1, h2⟩, rfl⟩
        rw [himg, Real.volume_Icc]
        congr 1; ring
      simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← ENNReal.ofReal_pow hδ_pos.le, ENNReal.toReal_ofReal (pow_nonneg hδ_pos.le _)]
      exact pow_pos hδ_pos p
    refine ⟨s₀, B, Δ, hB_meas, hB_vol, hΔ, Or.inr fun t ht ↦ ⟨fun r ↦ (ht r).2, ?_⟩⟩
    have hdist : dist t s₀ < η := by
      rw [dist_pi_lt_iff hη_pos]
      intro r
      have htr : (t r : ℝ) ≤ (s₀ r : ℝ) := (ht r).2
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr htr)]
      have hle1 : (s₀ r : ℝ) - (t r : ℝ) ≤ δ := by linarith [(ht r).1]
      have hle2 : δ ≤ η / 2 := min_le_left _ _
      linarith
    have hclose := abs_lt.mp (hη_cont hdist)
    linarith [hclose.1]
  · have hdiff : coordProd s₀ + 2 * Δ = cubeCdf μ s₀ := by
      dsimp only [Δ]
      rw [abs_of_pos (sub_pos.mpr hgt)]
      linarith
    let δ : ℝ := min (η / 2) (Finset.univ.inf' huniv_ne fun r : Fin p ↦ 1 - (s₀ r : ℝ))
    have hδ_pos : 0 < δ := by
      refine lt_min (half_pos hη_pos) ?_
      rw [Finset.lt_inf'_iff huniv_ne]
      intro r _; linarith [hs₀_lt r]
    let hi : Fin p → unitInterval := fun r ↦ ⟨(s₀ r : ℝ) + δ, by linarith [(s₀ r).2.1], by
      have : δ ≤ 1 - (s₀ r : ℝ) :=
        (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ r))
      linarith⟩
    let B : Set (Cube01 p) :=
      {t : Cube01 p | ∀ r : Fin p, s₀ r ≤ t r ∧ (t r : ℝ) ≤ (s₀ r : ℝ) + δ}
    have hB_pi : B = Set.univ.pi fun r : Fin p ↦ Set.Icc (s₀ r) (hi r) := by
      ext t
      simp only [B, hi, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc]
      rfl
    have hB_meas : MeasurableSet B := by
      rw [hB_pi]
      exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    have hB_vol : 0 < volume.real B := by
      rw [hB_pi, measureReal_def, show (volume : Measure (Cube01 p)) =
          Measure.pi (fun _ : Fin p ↦ (volume : Measure unitInterval)) from rfl, Measure.pi_pi]
      have hfac : ∀ r : Fin p,
          (volume : Measure unitInterval) (Set.Icc (s₀ r) (hi r)) = ENNReal.ofReal δ := by
        intro r
        rw [unitInterval.volume_def, Measure.comap_apply Subtype.val Subtype.val_injective
          (fun _ hs ↦ unitInterval.measurableEmbedding_coe.measurableSet_image.mpr hs)
          volume measurableSet_Icc]
        have himg : Subtype.val '' Set.Icc (s₀ r) (hi r) =
            Set.Icc (s₀ r : ℝ) ((s₀ r : ℝ) + δ) := by
          ext x
          constructor
          · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
            exact ⟨hy1, hy2⟩
          · rintro ⟨h1, h2⟩
            have h1' : x ≤ 1 := by
              have : δ ≤ 1 - (s₀ r : ℝ) :=
                (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ r))
              linarith
            exact ⟨⟨x, (s₀ r).2.1.trans h1, h1'⟩, ⟨h1, h2⟩, rfl⟩
        rw [himg, Real.volume_Icc]
        congr 1; ring
      simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← ENNReal.ofReal_pow hδ_pos.le, ENNReal.toReal_ofReal (pow_nonneg hδ_pos.le _)]
      exact pow_pos hδ_pos p
    refine ⟨s₀, B, Δ, hB_meas, hB_vol, hΔ, Or.inl fun t ht ↦ ⟨fun r ↦ (ht r).1, ?_⟩⟩
    have hdist : dist t s₀ < η := by
      rw [dist_pi_lt_iff hη_pos]
      intro r
      have htr : (s₀ r : ℝ) ≤ (t r : ℝ) := (ht r).1
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htr)]
      have hle1 : (t r : ℝ) - (s₀ r : ℝ) ≤ δ := by linarith [(ht r).2]
      have hle2 : δ ≤ η / 2 := min_le_left _ _
      linarith
    have hclose := abs_lt.mp (hη_cont hdist)
    linarith [hclose.2]

private theorem integrable_sq_cubeCdf_sub_coordProd {p : ℕ} (μ : Measure (Cube01 p))
    [IsProbabilityMeasure μ] :
    Integrable (fun t : Cube01 p ↦ (cubeCdf μ t - coordProd t) ^ 2) volume := by
  have husc : UpperSemicontinuous (cubeCdf μ) := by
    intro t y hy
    have hk_pos : ∀ k : ℕ, (0 : ℝ) < (k : ℝ) + 1 := fun k ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) k]
    let a : ℕ → Cube01 p := fun k r ↦ ⟨min 1 ((t r : ℝ) + 1 / ((k : ℝ) + 1)),
      le_min zero_le_one (add_nonneg (t r).2.1 (one_div_nonneg.mpr (hk_pos k).le)),
      min_le_left _ _⟩
    have ha_anti : Antitone a := by
      intro m n hmn r
      dsimp [a]
      change min 1 ((t r : ℝ) + 1 / ((n : ℝ) + 1)) ≤ min 1 ((t r : ℝ) + 1 / ((m : ℝ) + 1))
      refine min_le_min le_rfl (add_le_add_right ?_ _)
      have hmn' : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
      exact one_div_le_one_div_of_le (by linarith [Nat.cast_nonneg (α := ℝ) m]) hmn'
    have hinter : (⋂ k : ℕ, cubeQuadrant (a k)) = cubeQuadrant t := by
      ext z
      simp only [Set.mem_iInter, mem_cubeQuadrant]
      refine ⟨fun hz r ↦ ?_, fun hz k r ↦ ?_⟩
      · have hlim : Tendsto (fun k : ℕ ↦ (a k r : ℝ)) atTop (nhds (t r : ℝ)) := by
          have h0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (nhds 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          have h1 : Tendsto (fun k : ℕ ↦ min 1 ((t r : ℝ) + 1 / ((k : ℝ) + 1))) atTop
              (nhds (min 1 ((t r : ℝ) + 0))) :=
            tendsto_const_nhds.min (tendsto_const_nhds.add h0)
          simpa [a, min_eq_right (t r).2.2] using h1
        have hz_real : ∀ k : ℕ, (z r : ℝ) ≤ (a k r : ℝ) := fun k ↦ hz k r
        exact ge_of_tendsto' (f := fun k : ℕ ↦ (a k r : ℝ)) hlim hz_real
      · change (z r : ℝ) ≤ min 1 ((t r : ℝ) + 1 / ((k : ℝ) + 1))
        have hpos : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) :=
          one_div_nonneg.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
        have hzt : (z r : ℝ) ≤ (t r : ℝ) := hz r
        exact le_min (z r).2.2 (by linarith)
    have hlim_cdf : Tendsto (fun k : ℕ ↦ cubeCdf μ (a k)) atTop (nhds (cubeCdf μ t)) := by
      have hmeas_lim := tendsto_measure_iInter_atTop
        (fun k ↦ (measurableSet_cubeQuadrant (a k)).nullMeasurableSet)
        (fun m n hmn ↦ cubeQuadrant_mono (ha_anti hmn))
        ⟨0, measure_ne_top μ _⟩
      rw [hinter] at hmeas_lim
      have hreal := (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp hmeas_lim
      simpa [Function.comp_def, cubeCdf_def, measureReal_def] using hreal
    obtain ⟨k, hk⟩ := (hlim_cdf.eventually (gt_mem_nhds hy)).exists
    have hpos_k : (0 : ℝ) < 1 / ((k : ℝ) + 1) :=
      one_div_pos.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hball : ∀ s ∈ Metric.ball t (1 / ((k : ℝ) + 1)), cubeCdf μ s < y := by
      intro s hs
      rw [Metric.mem_ball, dist_pi_lt_iff hpos_k] at hs
      have hs_le : s ≤ a k := by
        intro r
        have hsr := abs_lt.mp (by simpa [Subtype.dist_eq, Real.dist_eq] using hs r)
        have hsr2 : (s r : ℝ) - (t r : ℝ) < 1 / ((k : ℝ) + 1) := by simpa [one_div] using hsr.2
        change (s r : ℝ) ≤ min 1 ((t r : ℝ) + 1 / ((k : ℝ) + 1))
        exact le_min (s r).2.2 (by linarith)
      exact (monotone_cubeCdf μ hs_le).trans_lt hk
    exact Filter.eventually_of_mem (Metric.ball_mem_nhds t hpos_k) hball
  have hmeas : Measurable (fun t : Cube01 p ↦ (cubeCdf μ t - coordProd t) ^ 2) :=
    ((husc.measurable.sub continuous_coordProd.measurable).pow_const 2)
  refine Integrable.of_bound hmeas.aestronglyMeasurable 4 (ae_of_all _ fun t ↦ ?_)
  have h1 : 0 ≤ cubeCdf μ t := cubeCdf_nonneg μ t
  have h2 : cubeCdf μ t ≤ 1 := cubeCdf_le_one μ t
  have h3 : 0 ≤ coordProd t := (coordProd_mem_Icc t).1
  have h4 : coordProd t ≤ 1 := (coordProd_mem_Icc t).2
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith

/-- Positivity of the $L^2(C)$ discrepancy $\int_C (F_\mu(\mathbf{t}) - |\mathbf{t}|)^2 \,
d\mathbf{t} > 0$ whenever $\mu$ is a non-uniform probability measure on `Cube01 p`. -/
theorem integral_sq_cubeCdf_sub_coordProd_pos {p : ℕ} (μ : Measure (Cube01 p))
    [IsProbabilityMeasure μ] (hμ : μ ≠ volume) :
    0 < ∫ t : Cube01 p, (cubeCdf μ t - coordProd t) ^ 2 := by
  obtain ⟨s₀, B, Δ, hB_meas, hB_vol, hΔ, hcase⟩ := exists_box_cubeCdf_gap μ hμ
  have hlow : ∀ t ∈ B, Δ ^ 2 ≤ (cubeCdf μ t - coordProd t) ^ 2 := by
    intro t ht
    rcases hcase with h1 | h2
    · obtain ⟨hst, hgap⟩ := h1 t ht
      have hmono : cubeCdf μ s₀ ≤ cubeCdf μ t := monotone_cubeCdf μ hst
      nlinarith
    · obtain ⟨hts, hgap⟩ := h2 t ht
      have hmono : cubeCdf μ t ≤ cubeCdf μ s₀ := monotone_cubeCdf μ hts
      nlinarith
  have hint := integrable_sq_cubeCdf_sub_coordProd μ
  have hset : Δ ^ 2 * volume.real B ≤ ∫ t in B, (cubeCdf μ t - coordProd t) ^ 2 := by
    calc Δ ^ 2 * volume.real B
      _ = ∫ _t in B, Δ ^ 2 := by rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ t in B, (cubeCdf μ t - coordProd t) ^ 2 :=
          MeasureTheory.setIntegral_mono_on (integrableOn_const (hs := measure_ne_top volume B))
            hint.integrableOn hB_meas hlow
  have hle : ∫ t in B, (cubeCdf μ t - coordProd t) ^ 2 ≤
      ∫ t : Cube01 p, (cubeCdf μ t - coordProd t) ^ 2 :=
    MeasureTheory.setIntegral_le_integral hint (ae_of_all _ fun _ ↦ sq_nonneg _)
  exact lt_of_lt_of_le (mul_pos (sq_pos_of_pos hΔ) hB_vol) (hset.trans hle)

private theorem integrable_sq_empiricalProcessSample {p : ℕ} (n : ℕ) (U : Fin n → Cube01 p) :
    Integrable (fun t : Cube01 p ↦ (empiricalProcessSample n U t) ^ 2) volume := by
  have hmeas_proc : Measurable
      (fun t : Cube01 p ↦ (empiricalProcessSample n U t) ^ 2) := by
    have h1 : Measurable (fun t : Cube01 p ↦
        ∑ i : Fin n, (cubeQuadrantIndicator t (U i) - coordProd t)) := by
      refine Finset.measurable_sum Finset.univ fun i _ ↦ Measurable.sub ?_ ?_
      · have hset : ∀ t : Cube01 p, (U i ∈ cubeQuadrant t) ↔ (t ∈ Set.Ici (U i)) :=
          fun _ ↦ Iff.rfl
        have heq : (fun t : Cube01 p ↦ cubeQuadrantIndicator t (U i)) =
            (Set.Ici (U i)).indicator (fun _ ↦ (1 : ℝ)) := by
          ext t
          by_cases ht : U i ∈ cubeQuadrant t
          · rw [cubeQuadrantIndicator_of_mem ht, Set.indicator_of_mem ((hset t).mp ht)]
          · rw [cubeQuadrantIndicator_of_notMem ht, Set.indicator_of_notMem (mt (hset t).mpr ht)]
        rw [heq]
        exact measurable_const.indicator measurableSet_Ici
      · exact continuous_coordProd.measurable
    exact (h1.const_mul _).pow_const 2
  refine Integrable.of_bound hmeas_proc.aestronglyMeasurable
    (((√(n : ℝ))⁻¹ * (n : ℝ)) ^ 2) (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), empiricalProcessSample_apply, mul_pow, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have habs : |∑ i : Fin n, (cubeQuadrantIndicator t (U i) - coordProd t)| ≤ (n : ℝ) := by
    calc |∑ i : Fin n, (cubeQuadrantIndicator t (U i) - coordProd t)|
      _ ≤ ∑ i : Fin n, |cubeQuadrantIndicator t (U i) - coordProd t| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have h1 := cubeQuadrantIndicator_nonneg t (U i)
          have h2 := cubeQuadrantIndicator_le_one t (U i)
          have h3 := (coordProd_mem_Icc t).1
          have h4 := (coordProd_mem_Icc t).2
          rw [abs_le]; constructor <;> linarith
      _ = (n : ℝ) := by simp
  calc (∑ i : Fin n, (cubeQuadrantIndicator t (U i) - coordProd t)) ^ 2
    _ = |∑ i : Fin n, (cubeQuadrantIndicator t (U i) - coordProd t)| ^ 2 := (sq_abs _).symm
    _ ≤ (n : ℝ) ^ 2 := by
        nlinarith [abs_nonneg (∑ i : Fin n, (cubeQuadrantIndicator t (U i) - coordProd t))]

private theorem isProbabilityMeasure_of_map_eq {p : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → Cube01 p} (hmeas : Measurable U) {μ : Measure (Cube01 p)}
    (hlaw : P.map U = μ) : IsProbabilityMeasure μ := by
  have hmap : IsProbabilityMeasure (P.map U) :=
    ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  rwa [hlaw] at hmap

private theorem pos_of_ne_volume {p : ℕ} (μ : Measure (Cube01 p)) [IsProbabilityMeasure μ]
    (hμ : μ ≠ volume) : 0 < p := by
  by_contra! hp0
  have hp : p = 0 := Nat.eq_zero_of_le_zero hp0
  subst hp
  refine hμ (eq_volume_of_cubeCdf_eq_coordProd μ fun t ↦ ?_)
  have ht1 : t = 1 := Subsingleton.elim _ _
  rw [ht1, cubeCdf_one, coordProd_one]

/-- Almost-sure $L^2$ divergence of the empirical process $W_{\mathcal{U}_n}$ under any
non-uniform alternative $\mu \neq \mathrm{volume}$ (Section 3.1). -/
theorem ae_tendsto_integral_sq_empiricalProcessSample_atTop {p : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℕ → Ω → Cube01 p} (hmeas : ∀ i : ℕ, Measurable (U i))
    (hindep : iIndepFun U P) {μ : Measure (Cube01 p)}
    (hlaw : ∀ i : ℕ, P.map (U i) = μ) (hμ : μ ≠ volume) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ ∫ t : Cube01 p, (empiricalProcessSample n (fun i : Fin n ↦ U i.1 ω) t) ^ 2)
      atTop atTop := by
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_of_map_eq (hmeas 0) (hlaw 0)
  obtain ⟨s₀, B, Δ, hB_meas, hB_vol, hΔ, hcase⟩ := exists_box_cubeCdf_gap μ hμ
  let X : ℕ → Ω → ℝ := fun i ω ↦ cubeQuadrantIndicator s₀ (U i ω)
  have hX_meas : ∀ i : ℕ, Measurable (X i) := fun i ↦
    (measurable_cubeQuadrantIndicator s₀).comp (hmeas i)
  have hX_int : Integrable (X 0) P :=
    Integrable.of_bound (hX_meas 0).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (cubeQuadrantIndicator_nonneg _ _)]
      exact cubeQuadrantIndicator_le_one _ _)
  have hX_indep : Pairwise (fun i j ↦ X i ⟂ᵢ[P] X j) := fun i j hij ↦
    (hindep.indepFun hij).comp (measurable_cubeQuadrantIndicator s₀)
      (measurable_cubeQuadrantIndicator s₀)
  have hX_ident : ∀ i : ℕ, IdentDistrib (X i) (X 0) P P := fun i ↦
    { aemeasurable_fst := (hX_meas i).aemeasurable
      aemeasurable_snd := (hX_meas 0).aemeasurable
      map_eq := by
        have hmap : ∀ k : ℕ, P.map (X k) = μ.map (cubeQuadrantIndicator s₀) := fun k ↦ by
          rw [← hlaw k, Measure.map_map (measurable_cubeQuadrantIndicator s₀) (hmeas k)]
          rfl
        rw [hmap i, hmap 0] }
  have hX_mean : ∫ ω, X 0 ω ∂P = cubeCdf μ s₀ := by
    have hmap : ∫ ω, cubeQuadrantIndicator s₀ (U 0 ω) ∂P =
        ∫ z, cubeQuadrantIndicator s₀ z ∂P.map (U 0) :=
      (integral_map (μ := P) (hmeas 0).aemeasurable
        (measurable_cubeQuadrantIndicator s₀).aestronglyMeasurable).symm
    rw [hlaw 0] at hmap
    exact hmap.trans (integral_cubeQuadrantIndicator μ s₀)
  have hslln := ProbabilityTheory.strong_law_ae_real X hX_int hX_indep hX_ident
  rw [hX_mean] at hslln
  filter_upwards [hslln] with ω hω
  have hω_cdf : Tendsto (fun n : ℕ ↦ empiricalCdfSample n (fun i : Fin n ↦ U i.1 ω) s₀)
      atTop (nhds (cubeCdf μ s₀)) := by
    have heq : (fun n : ℕ ↦ empiricalCdfSample n (fun i : Fin n ↦ U i.1 ω) s₀) =
        fun n : ℕ ↦ (∑ i ∈ Finset.range n, X i ω) / (n : ℝ) := by
      ext n
      rw [empiricalCdfSample_apply, Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ X i ω), div_eq_inv_mul]
    rwa [heq]
  have hconst_pos : 0 < (Δ / 2) ^ 2 * volume.real B :=
    mul_pos (sq_pos_of_pos (half_pos hΔ)) hB_vol
  have hlin : Tendsto (fun n : ℕ ↦ (n : ℝ) * ((Δ / 2) ^ 2 * volume.real B)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hconst_pos
  refine tendsto_atTop_mono' atTop ?_ hlin
  have hev_close : ∀ᶠ n : ℕ in atTop,
      |empiricalCdfSample n (fun i : Fin n ↦ U i.1 ω) s₀ - cubeCdf μ s₀| < Δ / 2 :=
    hω_cdf.eventually (Metric.ball_mem_nhds _ (half_pos hΔ))
  filter_upwards [hev_close, eventually_ge_atTop 1] with n hn_close hn1
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (by omega)
  have hint_proc := integrable_sq_empiricalProcessSample n (fun i : Fin n ↦ U i.1 ω)
  have hpoint_B : ∀ t ∈ B,
      (n : ℝ) * (Δ / 2) ^ 2 ≤ (empiricalProcessSample n (fun i : Fin n ↦ U i.1 ω) t) ^ 2 := by
    intro t ht
    rw [empiricalProcessSample_eq_sqrt_mul_sub hn_pos, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg n)]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
    have hclose := abs_lt.mp hn_close
    rcases hcase with h1 | h2
    · obtain ⟨hst, hgap⟩ := h1 t ht
      have hmono := empiricalCdfSample_mono n (fun i : Fin n ↦ U i.1 ω) hst
      nlinarith
    · obtain ⟨hts, hgap⟩ := h2 t ht
      have hmono := empiricalCdfSample_mono n (fun i : Fin n ↦ U i.1 ω) hts
      nlinarith
  calc (n : ℝ) * ((Δ / 2) ^ 2 * volume.real B)
    _ = ((n : ℝ) * (Δ / 2) ^ 2) * volume.real B := by ring
    _ = ∫ _t in B, (n : ℝ) * (Δ / 2) ^ 2 := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ t in B, (empiricalProcessSample n (fun i : Fin n ↦ U i.1 ω) t) ^ 2 :=
        MeasureTheory.setIntegral_mono_on (integrableOn_const (hs := measure_ne_top volume B))
          hint_proc.integrableOn hB_meas hpoint_B
    _ ≤ ∫ t : Cube01 p, (empiricalProcessSample n (fun i : Fin n ↦ U i.1 ω) t) ^ 2 :=
        MeasureTheory.setIntegral_le_integral hint_proc (ae_of_all _ fun _ ↦ sq_nonneg _)

private theorem integrable_sq_rampOfTent_empiricalTent {p : ℕ} (n : ℕ) (U : Fin n → Cube01 p)
    (H : Finset (Fin p)) :
    Integrable (fun t : Cube01 p ↦ (rampOfTent H (empiricalTent n U H) t) ^ 2) volume := by
  have hmeas : Measurable (fun t : Cube01 p ↦ (rampOfTent H (empiricalTent n U H) t) ^ 2) := by
    have h1 : Measurable (fun t : Cube01 p ↦ empiricalTent n U H (faceProj H t)) := by
      simp_rw [empiricalTent_apply]
      refine (Finset.measurable_sum Finset.univ fun i _ ↦ ?_).const_mul _
      simp only [singlePointTent_def]
      refine Finset.measurable_prod H fun j _ ↦ Measurable.sub ?_ ?_
      · have heq : (fun t : Cube01 p ↦
              if U i j ≤ faceProj H t j then (1 : ℝ) else 0) =
            (Set.Ici (U i j)).indicator (fun _ ↦ (1 : ℝ)) ∘
              (fun t : Cube01 p ↦ faceProj H t j) := by
          ext t; simp [Set.indicator_apply]
        rw [heq]
        exact (measurable_const.indicator measurableSet_Ici).comp
          ((continuous_apply j).comp (continuous_faceProj H)).measurable
      · exact (continuous_subtype_val.comp ((continuous_apply j).comp
          (continuous_faceProj H))).measurable
    have heq : (fun t : Cube01 p ↦ (rampOfTent H (empiricalTent n U H) t) ^ 2) =
        fun t ↦ (offFaceProd H t * empiricalTent n U H (faceProj H t)) ^ 2 := by
      ext t; rw [rampOfTent_def]
    rw [heq]
    exact ((continuous_offFaceProd H).measurable.mul h1).pow_const 2
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    (((√(n : ℝ))⁻¹ * (n : ℝ)) ^ 2) (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), rampOfTent_def, mul_pow]
  have hoff1 : (offFaceProd H t) ^ 2 ≤ 1 := by
    have h0 := offFaceProd_nonneg H t
    have h1 := offFaceProd_le_one H t
    nlinarith
  have htent_abs : |empiricalTent n U H (faceProj H t)| ≤ (√(n : ℝ))⁻¹ * (n : ℝ) := by
    rw [empiricalTent_apply, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
    calc |∑ i : Fin n, singlePointTent H (U i) (faceProj H t)|
      _ ≤ ∑ i : Fin n, |singlePointTent H (U i) (faceProj H t)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [singlePointTent_def]
          refine finset_prod_abs_le_one H fun j _ ↦ ?_
          have ht0 : 0 ≤ (faceProj H t j : ℝ) := (faceProj H t j).2.1
          have ht1 : (faceProj H t j : ℝ) ≤ 1 := (faceProj H t j).2.2
          split_ifs <;> rw [abs_le] <;> constructor <;> linarith
      _ = (n : ℝ) := by simp
  have hnonneg_c : 0 ≤ (√(n : ℝ))⁻¹ * (n : ℝ) :=
    mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Nat.cast_nonneg n)
  have htent_sq : (empiricalTent n U H (faceProj H t)) ^ 2 ≤ ((√(n : ℝ))⁻¹ * (n : ℝ)) ^ 2 := by
    refine sq_le_sq.mpr ?_
    rw [abs_of_nonneg hnonneg_c]
    exact htent_abs
  calc (offFaceProd H t) ^ 2 * (empiricalTent n U H (faceProj H t)) ^ 2
    _ ≤ 1 * ((√(n : ℝ))⁻¹ * (n : ℝ)) ^ 2 :=
        mul_le_mul hoff1 htent_sq (sq_nonneg _) zero_le_one
    _ = ((√(n : ℝ))⁻¹ * (n : ℝ)) ^ 2 := one_mul _

private theorem sq_sum_le_card_mul_sum_sq_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, f i ^ 2) - 2 * (∑ i ∈ s, f i) ^ 2 := by
    have h1 : ∀ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
        (s.card : ℝ) * f i ^ 2 - 2 * (f i * (∑ j ∈ s, f j)) + ∑ j ∈ s, f j ^ 2 := by
      intro i _
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, mul_assoc 2 (f i), ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1]
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul, sq]
    ring
  linarith

private theorem integral_sq_empiricalProcessSample_le_sum {p : ℕ} {n : ℕ} (hn : 0 < n)
    (U : Fin n → Cube01 p) :
    ∫ t : Cube01 p, (empiricalProcessSample n U t) ^ 2 ≤
      ((Finset.univ.filter (Finset.Nonempty (α := Fin p))).card : ℝ) *
        ∑ H ∈ Finset.univ.filter Finset.Nonempty, empiricalTentSqNorm n U H := by
  let ℋ : Finset (Finset (Fin p)) := Finset.univ.filter Finset.Nonempty
  have hpoint : ∀ t : Cube01 p,
      (empiricalProcessSample n U t) ^ 2 ≤
        (ℋ.card : ℝ) * ∑ H ∈ ℋ, (rampOfTent H (empiricalTent n U H) t) ^ 2 := by
    intro t
    rw [empiricalProcessSample_eq_sum_rampOfTent_empiricalTent]
    exact sq_sum_le_card_mul_sum_sq_finset ℋ _
  have hint_lhs := integrable_sq_empiricalProcessSample n U
  have hint_rhs : Integrable (fun t : Cube01 p ↦
      (ℋ.card : ℝ) * ∑ H ∈ ℋ, (rampOfTent H (empiricalTent n U H) t) ^ 2) volume :=
    (integrable_finset_sum_cube ℋ
      fun H _ ↦ integrable_sq_rampOfTent_empiricalTent n U H).const_mul _
  calc ∫ t : Cube01 p, (empiricalProcessSample n U t) ^ 2
    _ ≤ ∫ t : Cube01 p, (ℋ.card : ℝ) * ∑ H ∈ ℋ, (rampOfTent H (empiricalTent n U H) t) ^ 2 :=
        MeasureTheory.integral_mono hint_lhs hint_rhs hpoint
    _ = (ℋ.card : ℝ) * ∑ H ∈ ℋ, ∫ t : Cube01 p, (rampOfTent H (empiricalTent n U H) t) ^ 2 := by
        rw [MeasureTheory.integral_const_mul,
          integral_finset_sum_cube ℋ fun H _ ↦ integrable_sq_rampOfTent_empiricalTent n U H]
    _ ≤ (ℋ.card : ℝ) * ∑ H ∈ ℋ, empiricalTentSqNorm n U H := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun H _ ↦ ?_) (Nat.cast_nonneg _)
        rw [integral_sq_rampOfTent, integral_sq_empiricalTent hn]
        have hpow : (1 / 3 : ℝ) ^ (p - H.card) ≤ 1 :=
          pow_le_one₀ (by norm_num) (by norm_num)
        exact mul_le_of_le_one_left (empiricalTentSqNorm_nonneg n U H) hpow

/-- Almost-sure divergence of the total empirical tent energy
$\sum_{H \neq \emptyset} \|T_{n,H}\|^2 \to \infty$ under any non-uniform alternative
$\mu \neq \mathrm{volume}$ (Section 3.1). -/
theorem ae_tendsto_sum_empiricalTentSqNorm_atTop {p : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℕ → Ω → Cube01 p} (hmeas : ∀ i : ℕ, Measurable (U i))
    (hindep : iIndepFun U P) {μ : Measure (Cube01 p)}
    (hlaw : ∀ i : ℕ, P.map (U i) = μ) (hμ : μ ≠ volume) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ ∑ H ∈ Finset.univ.filter Finset.Nonempty,
        empiricalTentSqNorm n (fun i : Fin n ↦ U i.1 ω) H)
      atTop atTop := by
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_of_map_eq (hmeas 0) (hlaw 0)
  have hp_pos : 0 < p := pos_of_ne_volume μ hμ
  let ℋ : Finset (Finset (Fin p)) := Finset.univ.filter Finset.Nonempty
  have hℋ_ne : ℋ.Nonempty :=
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.univ_nonempty_iff.mpr
      ⟨⟨0, hp_pos⟩⟩⟩⟩
  have hcard_pos : (0 : ℝ) < (ℋ.card : ℝ) := Nat.cast_pos.mpr hℋ_ne.card_pos
  filter_upwards [ae_tendsto_integral_sq_empiricalProcessSample_atTop hmeas hindep hlaw hμ]
    with ω hω
  have hscaled : Tendsto
      (fun n : ℕ ↦ (ℋ.card : ℝ)⁻¹ *
        ∫ t : Cube01 p, (empiricalProcessSample n (fun i : Fin n ↦ U i.1 ω) t) ^ 2)
      atTop atTop :=
    hω.const_mul_atTop (inv_pos.mpr hcard_pos)
  refine tendsto_atTop_mono' atTop ?_ hscaled
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (by omega)
  have hbound := integral_sq_empiricalProcessSample_le_sum hn_pos (fun i : Fin n ↦ U i.1 ω)
  calc (ℋ.card : ℝ)⁻¹ *
        ∫ t : Cube01 p, (empiricalProcessSample n (fun i : Fin n ↦ U i.1 ω) t) ^ 2
    _ ≤ (ℋ.card : ℝ)⁻¹ * ((ℋ.card : ℝ) *
          ∑ H ∈ ℋ, empiricalTentSqNorm n (fun i : Fin n ↦ U i.1 ω) H) :=
        mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hcard_pos.le)
    _ = ∑ H ∈ ℋ, empiricalTentSqNorm n (fun i : Fin n ↦ U i.1 ω) H := by
        rw [← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul]

/-- Almost-sure divergence of the maximal empirical tent squared norm
$\max_{H \neq \emptyset} \|T_{n,H}\|^2 \to \infty$ under any non-uniform alternative
$\mu \neq \mathrm{volume}$ (Section 3.1). -/
theorem ae_tendsto_sup_empiricalTentSqNorm_atTop {p : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℕ → Ω → Cube01 p} (hmeas : ∀ i : ℕ, Measurable (U i))
    (hindep : iIndepFun U P) {μ : Measure (Cube01 p)}
    (hlaw : ∀ i : ℕ, P.map (U i) = μ) (hμ : μ ≠ volume) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦
        (Finset.univ.filter (Finset.Nonempty (α := Fin p))).sup'
          (⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.univ_nonempty_iff.mpr
              ⟨⟨0, by
                have : IsProbabilityMeasure μ := isProbabilityMeasure_of_map_eq (hmeas 0) (hlaw 0)
                exact pos_of_ne_volume μ hμ⟩⟩⟩⟩)
          (fun H ↦ empiricalTentSqNorm n (fun i : Fin n ↦ U i.1 ω) H))
      atTop atTop := by
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_of_map_eq (hmeas 0) (hlaw 0)
  let ℋ : Finset (Finset (Fin p)) := Finset.univ.filter Finset.Nonempty
  have hp_pos : 0 < p := pos_of_ne_volume μ hμ
  have hℋ_ne : ℋ.Nonempty :=
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.univ_nonempty_iff.mpr
      ⟨⟨0, hp_pos⟩⟩⟩⟩
  have hcard_pos : (0 : ℝ) < (ℋ.card : ℝ) := Nat.cast_pos.mpr hℋ_ne.card_pos
  filter_upwards [ae_tendsto_sum_empiricalTentSqNorm_atTop hmeas hindep hlaw hμ] with ω hω
  have hscaled : Tendsto
      (fun n : ℕ ↦ (ℋ.card : ℝ)⁻¹ *
        ∑ H ∈ ℋ, empiricalTentSqNorm n (fun i : Fin n ↦ U i.1 ω) H)
      atTop atTop :=
    hω.const_mul_atTop (inv_pos.mpr hcard_pos)
  refine tendsto_atTop_mono' atTop ?_ hscaled
  filter_upwards with n
  have hsum_le : ∑ H ∈ ℋ, empiricalTentSqNorm n (fun i : Fin n ↦ U i.1 ω) H ≤
      (ℋ.card : ℝ) * ℋ.sup' hℋ_ne (fun H ↦ empiricalTentSqNorm n (fun i : Fin n ↦ U i.1 ω) H) := by
    calc ∑ H ∈ ℋ, empiricalTentSqNorm n (fun i : Fin n ↦ U i.1 ω) H
      _ ≤ ∑ _H ∈ ℋ,
            ℋ.sup' hℋ_ne (fun H ↦ empiricalTentSqNorm n (fun i : Fin n ↦ U i.1 ω) H) :=
          Finset.sum_le_sum fun H hH ↦ Finset.le_sup' _ hH
      _ = (ℋ.card : ℝ) *
            ℋ.sup' hℋ_ne (fun H ↦ empiricalTentSqNorm n (fun i : Fin n ↦ U i.1 ω) H) := by
          simp
  calc (ℋ.card : ℝ)⁻¹ * ∑ H ∈ ℋ, empiricalTentSqNorm n (fun i : Fin n ↦ U i.1 ω) H
    _ ≤ (ℋ.card : ℝ)⁻¹ * ((ℋ.card : ℝ) *
          ℋ.sup' hℋ_ne (fun H ↦ empiricalTentSqNorm n (fun i : Fin n ↦ U i.1 ω) H)) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hcard_pos.le)
    _ = ℋ.sup' hℋ_ne (fun H ↦ empiricalTentSqNorm n (fun i : Fin n ↦ U i.1 ω) H) := by
        rw [← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul]

end Papers.arxiv_2509_06134
