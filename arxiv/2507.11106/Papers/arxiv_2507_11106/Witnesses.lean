module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor Blanco, Inmaculada Espejo, Raúl
   Páez, Antonio M. Rodríguez-Chía, "A Mathematical Optimization Approach to Multisphere
   Support Vector Data Description", arXiv:2507.11106, https://arxiv.org/abs/2507.11106.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11106.Primal
public import Papers.arxiv_2507_11106.Properties
public import Papers.arxiv_2507_11106.Dual
public import Papers.arxiv_2507_11106.KernelDual

/-!
# Section 4.3 Optimality Gap, Non-Vacuity Witnesses, and Counterexamples

Formalization of the relative optimality gap metric from Section 4.3 of Blanco, Espejo, Páez,
and Rodríguez-Chía (`arXiv:2507.11106`), together with concrete intended-domain witnesses in
`EuclideanSpace ℝ (Fin 2)` across all primal, relaxed, dual, and single-sphere formulations, and
compiling counterexamples and universal refutations for the source clarifications
documented in `Papers/arxiv-2507.11106/README.md` (`## Formalization Notes`).

## Main declarations

- `Papers.«arxiv-2507.11106».relativeOptimalityGap`,
  `Papers.«arxiv-2507.11106».relativeOptimalityGap_nonneg`,
  `Papers.«arxiv-2507.11106».relativeOptimalityGap_le_one`,
  `Papers.«arxiv-2507.11106».relativeOptimalityGap_eq_zero_iff`,
  `Papers.«arxiv-2507.11106».relativeOptimalityGap_msvdd_nonneg_le_one`: relative optimality gap
  $\mathrm{gap} = (Z_{\mathrm{incumbent}} - Z_{\mathrm{optimal}}) / Z_{\mathrm{incumbent}}$ from
  Section 4.3 (`\label{sec:Optim_vs_metrics}`).
- `Papers.«arxiv-2507.11106».svddWitness2D_isMinOn`,
  `Papers.«arxiv-2507.11106».bimodalWitness2D_feasible_positive_radii_and_outlier`,
  `Papers.«arxiv-2507.11106».twoClusterWitness2D_isMSVDDPrimalOptimal`,
  `Papers.«arxiv-2507.11106».relaxedWitness2D_isMSVDDRelaxedOptimal`,
  `Papers.«arxiv-2507.11106».kernelDualWitness2D_optimal_and_decisionRule`,
  `Papers.«arxiv-2507.11106».singleSphereDualWitness2D_optimal`: joint non-vacuity witnesses on
  `EuclideanSpace ℝ (Fin 2)` with strictly positive radii, active outlier slacks, symmetry
  breaking, kernelized decision rules, and certified global optimality.
- `Papers.«arxiv-2507.11106».counterexample_prop22_empty_sphere`,
  `Papers.«arxiv-2507.11106».counterexample_prop23_negative_radius_at_equality`,
  `Papers.«arxiv-2507.11106».counterexample_thm21_paperKernelBigM_too_small`,
  `Papers.«arxiv-2507.11106».counterexample_prop24_primal_opt_not_dsvdd_opt`,
  `Papers.«arxiv-2507.11106».not_forall_isMSVDDPrimalOptimal_one_le_sum_z`,
  `Papers.«arxiv-2507.11106».not_forall_isMSVDDRelaxedOptimal_radius_nonneg`,
  `Papers.«arxiv-2507.11106».not_forall_kernelQuadForm_le_paperKernelBigM`,
  `Papers.«arxiv-2507.11106».not_forall_isKernelMSVDDOptimal_fin1_imp_dsvdd`: concrete
  counterexamples and explicit universal refutations for the four source clarifications in
  `Papers/arxiv-2507.11106/README.md` (`## Formalization Notes`).
-/

@[expose] public section

open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2507_11106

/-! ### Section 4.3: Relative Optimality Gap of Incumbent Solutions -/

section OptimalityGap

/-- Relative optimality gap $\mathrm{gap} = (Z_{\mathrm{incumbent}} - Z_{\mathrm{optimal}}) /
Z_{\mathrm{incumbent}}$ evaluating an incumbent objective value against the global optimal
objective value. -/
noncomputable def relativeOptimalityGap (zIncumbent zOptimal : ℝ) : ℝ :=
  (zIncumbent - zOptimal) / zIncumbent

lemma relativeOptimalityGap_def (zIncumbent zOptimal : ℝ) :
    relativeOptimalityGap zIncumbent zOptimal = (zIncumbent - zOptimal) / zIncumbent := rfl

/-- When $0 < Z_{\mathrm{incumbent}}$ and $Z_{\mathrm{optimal}} \le Z_{\mathrm{incumbent}}$, the
relative optimality gap is non-negative. -/
theorem relativeOptimalityGap_nonneg {zIncumbent zOptimal : ℝ}
    (hpos : 0 < zIncumbent) (hle : zOptimal ≤ zIncumbent) :
    0 ≤ relativeOptimalityGap zIncumbent zOptimal :=
  div_nonneg (sub_nonneg.mpr hle) hpos.le

/-- When $0 < Z_{\mathrm{incumbent}}$ and $0 \le Z_{\mathrm{optimal}}$, the relative optimality gap
is bounded above by $1$. -/
theorem relativeOptimalityGap_le_one {zIncumbent zOptimal : ℝ}
    (hpos : 0 < zIncumbent) (hopt_nn : 0 ≤ zOptimal) :
    relativeOptimalityGap zIncumbent zOptimal ≤ 1 := by
  rw [relativeOptimalityGap_def, div_le_one hpos]
  linarith

/-- For $Z_{\mathrm{incumbent}} \ne 0$, the relative optimality gap vanishes if and only if the
incumbent achieves the optimal objective value. -/
theorem relativeOptimalityGap_eq_zero_iff {zIncumbent zOptimal : ℝ} (hne : zIncumbent ≠ 0) :
    relativeOptimalityGap zIncumbent zOptimal = 0 ↔ zIncumbent = zOptimal := by
  rw [relativeOptimalityGap_def, div_eq_zero_iff, sub_eq_zero]
  exact or_iff_left hne

/-- For any primal feasible incumbent $(R, \mathbf{c}, \boldsymbol{\xi}, \mathbf{z})$ of
$\mathrm{(F_{MSVDD})}$ with positive objective value and any globally optimal solution
$(R^*, \mathbf{c}^*, \boldsymbol{\xi}^*, \mathbf{z}^*)$ under $C \ge 0$, the relative optimality
gap satisfies $0 \le \mathrm{gap} \le 1$. -/
theorem relativeOptimalityGap_msvdd_nonneg_le_one {ι κ H : Type*} [NormedAddCommGroup H]
    [Fintype ι] [Fintype κ] {x : ι → H} {Δ : ι → ℝ} {C : ℝ} (hC : 0 ≤ C)
    {R : κ → ℝ} {c : κ → H} {ξ : ι → ℝ} {z : ι → κ → ℝ}
    (hfeas : IsMSVDDPrimalFeasible x Δ R c ξ z)
    {Rstar : κ → ℝ} {cstar : κ → H} {ξstar : ι → ℝ} {zstar : ι → κ → ℝ}
    (hopt : IsMSVDDPrimalOptimal x Δ C Rstar cstar ξstar zstar)
    (hpos : 0 < msvddPrimalObj C R ξ) :
    0 ≤ relativeOptimalityGap (msvddPrimalObj C R ξ) (msvddPrimalObj C Rstar ξstar) ∧
      relativeOptimalityGap (msvddPrimalObj C R ξ) (msvddPrimalObj C Rstar ξstar) ≤ 1 := by
  have hle : msvddPrimalObj C Rstar ξstar ≤ msvddPrimalObj C R ξ := hopt.2 R c ξ z hfeas
  have hopt_nn : 0 ≤ msvddPrimalObj C Rstar ξstar := by
    rw [msvddPrimalObj_def]
    exact add_nonneg
      (Finset.sum_nonneg fun j _ ↦ hopt.1.1 j)
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg hC (hopt.1.2.1 i))
  exact ⟨relativeOptimalityGap_nonneg hpos hle, relativeOptimalityGap_le_one hpos hopt_nn⟩

end OptimalityGap

/-! ### Joint Non-Vacuity Witnesses in $\mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`) -/

section NonVacuityWitnesses

/-- Planar point $(a, b) \in \mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`). -/
noncomputable def pt2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a, b]

private lemma norm_pt2_sub_sq (a₁ b₁ a₂ b₂ : ℝ) :
    ‖pt2 a₁ b₁ - pt2 a₂ b₂‖ ^ 2 = (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
  simp [pt2, Matrix.cons_val_zero, Matrix.cons_val_one, sq]

private lemma norm_pt2_sub_any_sq (a b : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    ‖pt2 a b - y‖ ^ 2 = (a - y 0) ^ 2 + (b - y 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
  simp [pt2, sq]

private lemma inner_pt2 (a₁ b₁ a₂ b₂ : ℝ) :
    ⟪pt2 a₁ b₁, pt2 a₂ b₂⟫_ℝ = a₁ * a₂ + b₁ * b₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [pt2, mul_comm]

/-- Seven-point bimodal planar sample with two regular clusters around $(0, 0)$ and $(10, 0)$
and one distant outlier at $(10, 8)$. -/
noncomputable def bimodalSample2D : Fin 7 → EuclideanSpace ℝ (Fin 2)
  | 0 => pt2 (-1) 0
  | 1 => pt2 1 0
  | 2 => pt2 0 0
  | 3 => pt2 8 0
  | 4 => pt2 12 0
  | 5 => pt2 10 (-2)
  | 6 => pt2 10 8

/-- Joint non-vacuity witness in `EuclideanSpace ℝ (Fin 2)` with $n = 7$ points, $p = 2$
hyperspheres, regularization $C = 1/3$, strictly positive radii $R_0 = 1$ and $R_1 = 4$,
symmetry breaking $R_0 \le R_1$, active outlier slack $\xi_6 = 60$, regular classification of
the 6 inliers, and outlier classification of $\mathbf{x}_6 = (10, 8)$. -/
theorem bimodalWitness2D_feasible_positive_radii_and_outlier :
    let Δ : Fin 7 → ℝ := fun i ↦ msvddBigM bimodalSample2D i
    let R : Fin 2 → ℝ := ![1, 4]
    let c : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![pt2 0 0, pt2 10 0]
    let ξ : Fin 7 → ℝ := ![0, 0, 0, 0, 0, 0, 60]
    let z : Fin 7 → Fin 2 → ℝ := fun i j ↦
      if (i.val < 3 ∧ j = 0) ∨ (3 ≤ i.val ∧ j = 1) then 1 else 0
    IsMSVDDPrimalFeasible bimodalSample2D Δ R c ξ z ∧
      msvddSymmetryBreaking R ∧
      (∀ j : Fin 2, 0 < R j) ∧
      (∀ j : Fin 2, 1 ≤ ∑ i : Fin 7, (1 / 3 : ℝ) * z i j) ∧
      (∀ i : Fin 6, msvddDecisionRule c R (bimodalSample2D i.castSucc) = DetectionLabel.regular) ∧
      msvddDecisionRule c R (bimodalSample2D 6) = DetectionLabel.outlier := by
  intro Δ R c ξ z
  have hR : ∀ j : Fin 2, 0 ≤ R j := by
    intro j; fin_cases j <;> simp [R]
  have hξ : ∀ i : Fin 7, 0 ≤ ξ i := by
    intro i; fin_cases i <;> simp [ξ]
  have hzbin : ∀ (i : Fin 7) (j : Fin 2), z i j = 0 ∨ z i j = 1 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [z]
  have hzsum : ∀ i : Fin 7, ∑ j : Fin 2, z i j = 1 := by
    intro i; fin_cases i <;> simp [z]
  have hΔ_ge : ∀ (i k : Fin 7), ‖bimodalSample2D i - bimodalSample2D k‖ ^ 2 ≤ Δ i :=
    fun i k ↦ norm_sub_sq_le_msvddBigM bimodalSample2D i k
  have hball : ∀ (i : Fin 7) (j : Fin 2),
      ‖bimodalSample2D i - c j‖ ^ 2 ≤ R j + ξ i + Δ i * (1 - z i j) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      (dsimp only [bimodalSample2D, c, R, ξ, z]
       simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
         Fin.zero_eta, Fin.mk_one]
       rw [norm_pt2_sub_sq]
       simp)
    all_goals norm_num
    all_goals
      have h0 := hΔ_ge 0 4
      have h1 := hΔ_ge 1 4
      have h2 := hΔ_ge 2 4
      have h3 := hΔ_ge 3 0
      have h4 := hΔ_ge 4 0
      have h5 := hΔ_ge 5 0
      have h6 := hΔ_ge 6 0
      simp only [bimodalSample2D, norm_pt2_sub_sq] at h0 h1 h2 h3 h4 h5 h6
      linarith
  have hsym : msvddSymmetryBreaking R := by
    intro j hj
    fin_cases j
    · simp [R]
    · simp at hj
  have hRpos : ∀ j : Fin 2, 0 < R j := by
    intro j; fin_cases j <;> simp [R]
  have hzC : ∀ j : Fin 2, 1 ≤ ∑ i : Fin 7, (1 / 3 : ℝ) * z i j := by
    intro j; fin_cases j <;> simp [Fin.sum_univ_succ, z] <;> norm_num
  have hreg : ∀ i : Fin 6,
      msvddDecisionRule c R (bimodalSample2D i.castSucc) = DetectionLabel.regular := by
    intro i
    rw [msvddDecisionRule_def]
    split_ifs with hex
    · rfl
    · exfalso; apply hex
      fin_cases i
      · exact ⟨0, by dsimp [bimodalSample2D, c, R]; rw [norm_pt2_sub_sq]; norm_num⟩
      · exact ⟨0, by dsimp [bimodalSample2D, c, R]; rw [norm_pt2_sub_sq]; norm_num⟩
      · exact ⟨0, by dsimp [bimodalSample2D, c, R]; rw [norm_pt2_sub_sq]; norm_num⟩
      · exact ⟨1, by dsimp [bimodalSample2D, c, R]; rw [norm_pt2_sub_sq]; norm_num⟩
      · exact ⟨1, by dsimp [bimodalSample2D, c, R]; rw [norm_pt2_sub_sq]; norm_num⟩
      · exact ⟨1, by dsimp [bimodalSample2D, c, R]; rw [norm_pt2_sub_sq]; norm_num⟩
  have hout : msvddDecisionRule c R (bimodalSample2D 6) = DetectionLabel.outlier := by
    rw [msvddDecisionRule_def]
    split_ifs with hex
    · exfalso
      rcases hex with ⟨j, hj⟩
      fin_cases j <;>
        simp [bimodalSample2D, c, R, norm_pt2_sub_sq] at hj <;> linarith
    · rfl
  exact ⟨⟨hR, hξ, hzbin, hzsum, hball⟩, hsym, hRpos, hzC, hreg, hout⟩

/-- Three-point two-cluster planar sample $\{(-1, 0), (1, 0), (10, 0)\} \subset \mathbb{R}^2$. -/
noncomputable def threePointSample2D : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => pt2 (-1) 0
  | 1 => pt2 1 0
  | 2 => pt2 10 0

/-- Certified global primal optimality in `EuclideanSpace ℝ (Fin 2)` for $n = 3$ points
$\mathbf{x}_0 = (-1, 0), \mathbf{x}_1 = (1, 0), \mathbf{x}_2 = (10, 0)$ and $p = 2$ spheres with
$C = 1$, achieving optimal objective $R_0 + R_1 + \sum \xi_i = 1 + 0 + 0 = 1$. -/
theorem twoClusterWitness2D_isMSVDDPrimalOptimal :
    let Δ : Fin 3 → ℝ := fun i ↦ msvddBigM threePointSample2D i
    let R : Fin 2 → ℝ := ![1, 0]
    let c : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![pt2 0 0, pt2 10 0]
    let ξ : Fin 3 → ℝ := ![0, 0, 0]
    let z : Fin 3 → Fin 2 → ℝ := fun i j ↦
      if (i.val < 2 ∧ j = 0) ∨ (i.val = 2 ∧ j = 1) then 1 else 0
    IsMSVDDPrimalOptimal threePointSample2D Δ 1 R c ξ z ∧
      msvddPrimalObj 1 R ξ = 1 := by
  intro Δ R c ξ z
  have hobj : msvddPrimalObj 1 R ξ = 1 := by
    rw [msvddPrimalObj_def]
    simp [Fin.sum_univ_two, Fin.sum_univ_three, R, ξ]
  have hfeas : IsMSVDDPrimalFeasible threePointSample2D Δ R c ξ z := by
    refine ⟨fun j ↦ by fin_cases j <;> simp [R],
      fun i ↦ by fin_cases i <;> simp [ξ],
      fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [z],
      fun i ↦ by fin_cases i <;> simp [z],
      fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;>
      (dsimp only [threePointSample2D, c, R, ξ, z]
       simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
         Fin.zero_eta, Fin.mk_one]
       rw [norm_pt2_sub_sq]
       simp)
    all_goals norm_num
    all_goals
      have h0 := norm_sub_sq_le_msvddBigM threePointSample2D 0 2
      have h1 := norm_sub_sq_le_msvddBigM threePointSample2D 1 2
      have h2 := norm_sub_sq_le_msvddBigM threePointSample2D 2 0
      simp only [threePointSample2D, norm_pt2_sub_sq] at h0 h1 h2
      linarith
  refine ⟨⟨hfeas, fun R' c' ξ' z' hfeas' ↦ ?_⟩, hobj⟩
  rw [hobj]
  rcases hfeas' with ⟨hR', hξ', hzbin', hzsum', hball'⟩
  have hpair : ∀ (a b : Fin 3) (j : Fin 2), z' a j = 1 → z' b j = 1 →
      ‖threePointSample2D a - threePointSample2D b‖ ^ 2 ≤ 4 * R' j + 2 * ξ' a + 2 * ξ' b := by
    intro a b j hza hzb
    have ha := hball' a j
    have hb := hball' b j
    rw [hza, sub_self, mul_zero, add_zero] at ha
    rw [hzb, sub_self, mul_zero, add_zero] at hb
    have htri : ‖threePointSample2D a - threePointSample2D b‖ ≤
        ‖threePointSample2D a - c' j‖ + ‖threePointSample2D b - c' j‖ := by
      have ht := norm_sub_le_norm_sub_add_norm_sub (threePointSample2D a) (c' j)
        (threePointSample2D b)
      rwa [norm_sub_rev (c' j)] at ht
    have hsq : ‖threePointSample2D a - threePointSample2D b‖ ^ 2 ≤
        2 * ‖threePointSample2D a - c' j‖ ^ 2 + 2 * ‖threePointSample2D b - c' j‖ ^ 2 := by
      nlinarith [norm_nonneg (threePointSample2D a - threePointSample2D b),
        sq_nonneg (‖threePointSample2D a - c' j‖ - ‖threePointSample2D b - c' j‖)]
    linarith
  have hge1 : ∃ (a b : Fin 3) (j : Fin 2), a ≠ b ∧ z' a j = 1 ∧ z' b j = 1 := by
    have hz0 := hzsum' 0; have hz1 := hzsum' 1; have hz2 := hzsum' 2
    simp only [Fin.sum_univ_two] at hz0 hz1 hz2
    rcases hzbin' 0 0 with h0 | h0 <;> rcases hzbin' 1 0 with h1 | h1 <;>
    rcases hzbin' 2 0 with h2 | h2
    · exact ⟨0, 1, 1, by decide, by linarith, by linarith⟩
    · exact ⟨0, 1, 1, by decide, by linarith, by linarith⟩
    · exact ⟨0, 2, 1, by decide, by linarith, by linarith⟩
    · exact ⟨1, 2, 0, by decide, h1, h2⟩
    · exact ⟨1, 2, 1, by decide, by linarith, by linarith⟩
    · exact ⟨0, 2, 0, by decide, h0, h2⟩
    · exact ⟨0, 1, 0, by decide, h0, h1⟩
    · exact ⟨0, 1, 0, by decide, h0, h1⟩
  rcases hge1 with ⟨a, b, j, hab, hza, hzb⟩
  have hp := hpair a b j hza hzb
  have hdist4 : (4 : ℝ) ≤ ‖threePointSample2D a - threePointSample2D b‖ ^ 2 := by
    fin_cases a <;> fin_cases b
    all_goals first | exact absurd rfl hab | (simp [threePointSample2D, norm_pt2_sub_sq]; norm_num)
  have hsum_ge : 1 ≤ R' j + ξ' a + ξ' b := by linarith [hR' j, hξ' a, hξ' b]
  have hR_le : R' j ≤ ∑ k : Fin 2, R' k := by
    fin_cases j <;> simp [Fin.sum_univ_two, hR' 0, hR' 1]
  have hξ_le : ξ' a + ξ' b ≤ ∑ i : Fin 3, ξ' i := by
    fin_cases a <;> fin_cases b
    all_goals
      first
      | exact absurd rfl hab
      | (simp only [Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
         linarith [hξ' 0, hξ' 1, hξ' 2])
  rw [msvddPrimalObj_def]
  simp only [one_mul]
  linarith

/-- Joint non-vacuity witness in `EuclideanSpace ℝ (Fin 2)` for the single-sphere SVDD epigraph
equivalence `isMinOn_svddUnconstrainedObj_iff`: $6$ planar observations consisting of $4$
unit-circle inliers $(\pm 1, 0), (0, \pm 1)$ and $2$ distant outliers $(\pm 10, 0)$ with
$C = 1/3$, strictly positive optimal squared radius $R = 1$, center $\mathbf{c} = (0, 0)$, and
active outlier slacks $\xi_4 = \xi_5 = 99 > 0$. -/
theorem svddWitness2D_isMinOn :
    let x : Fin 6 → EuclideanSpace ℝ (Fin 2) :=
      ![pt2 (-1) 0, pt2 1 0, pt2 0 1, pt2 0 (-1), pt2 10 0, pt2 (-10) 0]
    let C : ℝ := 1 / 3
    let R : ℝ := 1
    let c : EuclideanSpace ℝ (Fin 2) := pt2 0 0
    (∀ R' c', 0 ≤ R' → svddUnconstrainedObj x C R c ≤ svddUnconstrainedObj x C R' c') ∧
      (∃ ξ : Fin 6 → ℝ, IsSVDDPrimalFeasible x R c ξ ∧
        (∀ R' c' ξ', IsSVDDPrimalFeasible x R' c' ξ' →
          svddPrimalObj C R ξ ≤ svddPrimalObj C R' ξ') ∧
        0 < ξ 4 ∧ 0 < ξ 5) ∧
      0 < R := by
  intro x C R c
  have hc0 : ‖x 0 - c‖ ^ 2 = 1 := by simp [x, c, norm_pt2_sub_sq]
  have hc1 : ‖x 1 - c‖ ^ 2 = 1 := by simp [x, c, norm_pt2_sub_sq]
  have hc2 : ‖x 2 - c‖ ^ 2 = 1 := by simp [x, c, norm_pt2_sub_sq]
  have hc3 : ‖x 3 - c‖ ^ 2 = 1 := by simp [x, c, norm_pt2_sub_sq]
  have hc4 : ‖x 4 - c‖ ^ 2 = 100 := by simp [x, c, norm_pt2_sub_sq]; norm_num
  have hc5 : ‖x 5 - c‖ ^ 2 = 100 := by simp [x, c, norm_pt2_sub_sq]; norm_num
  have hval : svddUnconstrainedObj x C R c = 67 := by
    rw [svddUnconstrainedObj_def, Fin.sum_univ_six, hc0, hc1, hc2, hc3, hc4, hc5]
    dsimp only [C, R]
    norm_num
  have hmin :
      ∀ R' c', 0 ≤ R' → svddUnconstrainedObj x C R c ≤ svddUnconstrainedObj x C R' c' := by
    intro R' c' _
    rw [hval, svddUnconstrainedObj_def, Fin.sum_univ_six]
    set u : ℝ := c' 0
    set v : ℝ := c' 1
    have h0 : ‖x 0 - c'‖ ^ 2 = (-1 - u) ^ 2 + v ^ 2 := by
      simpa [x] using norm_pt2_sub_any_sq (-1) 0 c'
    have h1 : ‖x 1 - c'‖ ^ 2 = (1 - u) ^ 2 + v ^ 2 := by
      simpa [x] using norm_pt2_sub_any_sq 1 0 c'
    have h2 : ‖x 2 - c'‖ ^ 2 = u ^ 2 + (1 - v) ^ 2 := by
      simpa [x, sub_zero, zero_sub] using norm_pt2_sub_any_sq 0 1 c'
    have h3 : ‖x 3 - c'‖ ^ 2 = u ^ 2 + (-1 - v) ^ 2 := by
      simpa [x, sub_zero] using norm_pt2_sub_any_sq 0 (-1) c'
    have h4 : ‖x 4 - c'‖ ^ 2 = (10 - u) ^ 2 + v ^ 2 := by
      simpa [x] using norm_pt2_sub_any_sq 10 0 c'
    have h5 : ‖x 5 - c'‖ ^ 2 = (-10 - u) ^ 2 + v ^ 2 := by
      simpa [x] using norm_pt2_sub_any_sq (-10) 0 c'
    have hm0 : 0 ≤ max 0 (‖x 0 - c'‖ ^ 2 - R') := le_max_left _ _
    have hm1 : 0 ≤ max 0 (‖x 1 - c'‖ ^ 2 - R') := le_max_left _ _
    have hm2 : 0 ≤ max 0 (‖x 2 - c'‖ ^ 2 - R') := le_max_left _ _
    have hm3 : 0 ≤ max 0 (‖x 3 - c'‖ ^ 2 - R') := le_max_left _ _
    have hm4 : ‖x 4 - c'‖ ^ 2 - R' ≤ max 0 (‖x 4 - c'‖ ^ 2 - R') := le_max_right _ _
    have hm5 : ‖x 5 - c'‖ ^ 2 - R' ≤ max 0 (‖x 5 - c'‖ ^ 2 - R') := le_max_right _ _
    rcases le_total R' 1 with hle1 | hge1
    · have hm0' : ‖x 0 - c'‖ ^ 2 - R' ≤ max 0 (‖x 0 - c'‖ ^ 2 - R') := le_max_right _ _
      have hm1' : ‖x 1 - c'‖ ^ 2 - R' ≤ max 0 (‖x 1 - c'‖ ^ 2 - R') := le_max_right _ _
      have hm2' : ‖x 2 - c'‖ ^ 2 - R' ≤ max 0 (‖x 2 - c'‖ ^ 2 - R') := le_max_right _ _
      have hm3' : ‖x 3 - c'‖ ^ 2 - R' ≤ max 0 (‖x 3 - c'‖ ^ 2 - R') := le_max_right _ _
      dsimp only [C]
      nlinarith [sq_nonneg u, sq_nonneg v]
    · dsimp only [C]
      nlinarith [sq_nonneg u, sq_nonneg v]
  obtain ⟨ξ, hfeas, hopt⟩ :=
    (isMinOn_svddUnconstrainedObj_iff (by norm_num : (0 : ℝ) ≤ 1 / 3)
      (by norm_num : (0 : ℝ) ≤ 1)).mp hmin
  have hξ4 : 0 < ξ 4 := by
    have hb := hfeas.2.2 4
    linarith
  have hξ5 : 0 < ξ 5 := by
    have hb := hfeas.2.2 5
    linarith
  exact ⟨hmin, ⟨ξ, hfeas, hopt, hξ4, hξ5⟩, by simp [R]⟩

/-- Four-point two-cluster planar sample $\{(-1, 0), (1, 0), (9, 0), (11, 0)\} \subset
\mathbb{R}^2$. -/
noncomputable def fourPointSample2D : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![pt2 (-1) 0, pt2 1 0, pt2 9 0, pt2 11 0]

private lemma fourPointSample2D_obj_ge_two
    {R' : Fin 2 → ℝ} {c' : Fin 2 → EuclideanSpace ℝ (Fin 2)}
    {ξ' : Fin 4 → ℝ} {z' : Fin 4 → Fin 2 → ℝ}
    (hξ' : ∀ i : Fin 4, 0 ≤ ξ' i)
    (hzbin' : ∀ (i : Fin 4) (j : Fin 2), z' i j = 0 ∨ z' i j = 1)
    (hzsum' : ∀ i : Fin 4, ∑ j : Fin 2, z' i j = 1)
    (hball' : ∀ (i : Fin 4) (j : Fin 2), z' i j = 1 →
      ‖fourPointSample2D i - c' j‖ ^ 2 ≤ R' j + ξ' i)
    (hz1' : ∀ j : Fin 2, 1 ≤ ∑ i : Fin 4, z' i j) :
    2 ≤ msvddPrimalObj 1 R' ξ' := by
  have hassign : ∀ (i : Fin 4) (j : Fin 2), z' i j = 1 → 0 ≤ R' j + ξ' i :=
    fun i j hzij ↦ (sq_nonneg _).trans (hball' i j hzij)
  have hpair : ∀ (a b : Fin 4) (j : Fin 2), z' a j = 1 → z' b j = 1 →
      ‖fourPointSample2D a - fourPointSample2D b‖ ^ 2 ≤ 4 * R' j + 2 * ξ' a + 2 * ξ' b := by
    intro a b j hza hzb
    have ha := hball' a j hza
    have hb := hball' b j hzb
    have htri : ‖fourPointSample2D a - fourPointSample2D b‖ ≤
        ‖fourPointSample2D a - c' j‖ + ‖fourPointSample2D b - c' j‖ := by
      have ht := norm_sub_le_norm_sub_add_norm_sub (fourPointSample2D a) (c' j)
        (fourPointSample2D b)
      rwa [norm_sub_rev (c' j)] at ht
    have hsq : ‖fourPointSample2D a - fourPointSample2D b‖ ^ 2 ≤
        2 * ‖fourPointSample2D a - c' j‖ ^ 2 + 2 * ‖fourPointSample2D b - c' j‖ ^ 2 := by
      nlinarith [norm_nonneg (fourPointSample2D a - fourPointSample2D b),
        sq_nonneg (‖fourPointSample2D a - c' j‖ - ‖fourPointSample2D b - c' j‖)]
    linarith
  have hpair1 : ∀ (a b : Fin 4) (j : Fin 2), a ≠ b → z' a j = 1 → z' b j = 1 →
      1 ≤ R' j + (1 / 2 : ℝ) * ξ' a + (1 / 2 : ℝ) * ξ' b := by
    intro a b j hab hza hzb
    have hp := hpair a b j hza hzb
    have hdist4 : (4 : ℝ) ≤ ‖fourPointSample2D a - fourPointSample2D b‖ ^ 2 := by
      fin_cases a <;> fin_cases b
      all_goals first | exact absurd rfl hab | (simp [fourPointSample2D, norm_pt2_sub_sq]; norm_num)
    linarith
  have hpair_cross : ∀ (a b : Fin 4) (j : Fin 2), a.1 < 2 → 2 ≤ b.1 →
      z' a j = 1 → z' b j = 1 →
      16 ≤ R' j + (1 / 2 : ℝ) * ξ' a + (1 / 2 : ℝ) * ξ' b := by
    intro a b j ha2 hb2 hza hzb
    have hp := hpair a b j hza hzb
    have hdist64 : (64 : ℝ) ≤ ‖fourPointSample2D a - fourPointSample2D b‖ ^ 2 := by
      fin_cases a <;> fin_cases b <;> simp at ha2 hb2 ⊢
      all_goals simp [fourPointSample2D, norm_pt2_sub_sq]; norm_num
    linarith
  have hz0 := hzsum' 0; have hz1 := hzsum' 1; have hz2 := hzsum' 2; have hz3 := hzsum' 3
  have hs0 := hz1' 0; have hs1 := hz1' 1
  simp only [Fin.sum_univ_two, Fin.sum_univ_four] at hz0 hz1 hz2 hz3 hs0 hs1
  rw [msvddPrimalObj_def]
  simp only [Fin.sum_univ_two, Fin.sum_univ_four, one_mul]
  rcases hzbin' 0 0 with h0 | h0 <;> rcases hzbin' 1 0 with h1 | h1 <;>
  rcases hzbin' 2 0 with h2 | h2 <;> rcases hzbin' 3 0 with h3 | h3
  all_goals try linarith
  · linarith [hpair_cross 0 2 1 (by decide) (by decide) (by linarith) (by linarith),
      hassign 3 0 h3, hξ' 0, hξ' 1, hξ' 2]
  · linarith [hpair_cross 0 3 1 (by decide) (by decide) (by linarith) (by linarith),
      hassign 2 0 h2, hξ' 0, hξ' 1, hξ' 3]
  · linarith [hpair1 0 1 1 (by decide) (by linarith) (by linarith),
      hpair1 2 3 0 (by decide) h2 h3, hξ' 0, hξ' 1, hξ' 2, hξ' 3]
  · linarith [hpair_cross 0 2 1 (by decide) (by decide) (by linarith) (by linarith),
      hassign 1 0 h1, hξ' 0, hξ' 2, hξ' 3]
  · linarith [hpair1 0 2 1 (by decide) (by linarith) (by linarith),
      hpair1 1 3 0 (by decide) h1 h3, hξ' 0, hξ' 1, hξ' 2, hξ' 3]
  · linarith [hpair1 0 3 1 (by decide) (by linarith) (by linarith),
      hpair1 1 2 0 (by decide) h1 h2, hξ' 0, hξ' 1, hξ' 2, hξ' 3]
  · linarith [hpair_cross 1 2 0 (by decide) (by decide) h1 h2,
      hassign 0 1 (by linarith), hξ' 1, hξ' 2, hξ' 3]
  · linarith [hpair_cross 1 2 1 (by decide) (by decide) (by linarith) (by linarith),
      hassign 0 0 h0, hξ' 1, hξ' 2, hξ' 3]
  · linarith [hpair1 1 2 1 (by decide) (by linarith) (by linarith),
      hpair1 0 3 0 (by decide) h0 h3, hξ' 0, hξ' 1, hξ' 2, hξ' 3]
  · linarith [hpair1 1 3 1 (by decide) (by linarith) (by linarith),
      hpair1 0 2 0 (by decide) h0 h2, hξ' 0, hξ' 1, hξ' 2, hξ' 3]
  · linarith [hpair_cross 0 2 0 (by decide) (by decide) h0 h2,
      hassign 1 1 (by linarith), hξ' 0, hξ' 2, hξ' 3]
  · linarith [hpair1 2 3 1 (by decide) (by linarith) (by linarith),
      hpair1 0 1 0 (by decide) h0 h1, hξ' 0, hξ' 1, hξ' 2, hξ' 3]
  · linarith [hpair_cross 0 3 0 (by decide) (by decide) h0 h3,
      hassign 2 1 (by linarith), hξ' 0, hξ' 1, hξ' 3]
  · linarith [hpair_cross 0 2 0 (by decide) (by decide) h0 h2,
      hassign 3 1 (by linarith), hξ' 0, hξ' 1, hξ' 2]

/-- Joint non-vacuity witness in `EuclideanSpace ℝ (Fin 2)` for the $R$-unconstrained relaxed
MSVDD formulation `IsMSVDDRelaxedOptimal` on `fourPointSample2D` with $p = 2$, $C = 1$,
$\Delta = \mathrm{msvddBigM}(\text{fourPointSample2D})$, strictly positive optimal radii
$R = (1, 1)$, and strict cluster sizes $\sum_i z_{ij} = 2 > 1 = 1/C$. -/
theorem relaxedWitness2D_isMSVDDRelaxedOptimal :
    let Δ : Fin 4 → ℝ := msvddBigM fourPointSample2D
    let R : Fin 2 → ℝ := ![1, 1]
    let c : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![pt2 0 0, pt2 10 0]
    let ξ : Fin 4 → ℝ := ![0, 0, 0, 0]
    let z : Fin 4 → Fin 2 → ℝ := fun i j ↦
      if (i.val < 2 ∧ j = 0) ∨ (2 ≤ i.val ∧ j = 1) then 1 else 0
    IsMSVDDRelaxedOptimal fourPointSample2D Δ 1 R c ξ z ∧
      (∀ j : Fin 2, 0 < R j) ∧
      (∀ j : Fin 2, (1 : ℝ) / 1 < ∑ i : Fin 4, z i j) := by
  intro Δ R c ξ z
  have hfeas : IsMSVDDRelaxedFeasible fourPointSample2D Δ R c ξ z := by
    refine ⟨fun i ↦ by fin_cases i <;> simp [ξ],
      fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [z],
      fun i ↦ by fin_cases i <;> simp [z],
      fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;>
      simp [fourPointSample2D, c, R, ξ, z, norm_pt2_sub_sq]
    all_goals norm_num
    all_goals
      have h0 := norm_sub_sq_le_msvddBigM fourPointSample2D 0 3
      have h1 := norm_sub_sq_le_msvddBigM fourPointSample2D 1 3
      have h2 := norm_sub_sq_le_msvddBigM fourPointSample2D 2 0
      have h3 := norm_sub_sq_le_msvddBigM fourPointSample2D 3 0
      have hx03 : ‖fourPointSample2D 0 - fourPointSample2D 3‖ ^ 2 = 144 := by
        simp [fourPointSample2D, norm_pt2_sub_sq]; norm_num
      have hx13 : ‖fourPointSample2D 1 - fourPointSample2D 3‖ ^ 2 = 100 := by
        simp [fourPointSample2D, norm_pt2_sub_sq]; norm_num
      have hx20 : ‖fourPointSample2D 2 - fourPointSample2D 0‖ ^ 2 = 100 := by
        simp [fourPointSample2D, norm_pt2_sub_sq]; norm_num
      have hx30 : ‖fourPointSample2D 3 - fourPointSample2D 0‖ ^ 2 = 144 := by
        simp [fourPointSample2D, norm_pt2_sub_sq]; norm_num
      linarith
  have hzgt : ∀ j : Fin 2, (1 : ℝ) / 1 < ∑ i : Fin 4, z i j := by
    intro j; fin_cases j <;> simp only [Fin.sum_univ_four, z] <;> norm_num
  have hobj : msvddPrimalObj 1 R ξ = 2 := by
    rw [msvddPrimalObj_def]
    simp only [Fin.sum_univ_two, Fin.sum_univ_four, R, ξ]
    norm_num
  refine ⟨⟨⟨hfeas, fun j ↦ (hzgt j).le⟩, fun R' c' ξ' z' ⟨hξ', hzbin', hzsum', hball'⟩ hzC' ↦ ?_⟩,
    fun j ↦ by fin_cases j <;> simp [R], hzgt⟩
  rw [hobj]
  refine fourPointSample2D_obj_ge_two (c' := c') hξ' hzbin' hzsum'
    (fun i j hzij ↦ ?_) (fun j ↦ ?_)
  · have hb := hball' i j
    rwa [hzij, sub_self, mul_zero, add_zero] at hb
  · simpa using hzC' j

/-- Joint non-vacuity witness in `EuclideanSpace ℝ (Fin 2)` for feature-space MSVDD
(`IsFeatureMSVDDOptimal`), kernelized dual MSVDD (`IsKernelMSVDDOptimal`), and the kernelized
outlier decision rule (`kernelMsvddDecisionRule`, classifying `(0, 0)` as `regular` and `(5, 0)`
as `outlier`) on `fourPointSample2D` with linear kernel $\mathcal{K}(\mathbf{a}, \mathbf{b}) =
\langle \mathbf{a}, \mathbf{b} \rangle$ and sign-corrected big-$M$ `kernelBigM`. -/
theorem kernelDualWitness2D_optimal_and_decisionRule :
    let K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ := fun a b ↦ ⟪a, b⟫_ℝ
    let Δ : Fin 4 → ℝ := kernelBigM K 1 fourPointSample2D
    let R : Fin 2 → ℝ := ![1, 1]
    let c : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![pt2 0 0, pt2 10 0]
    let ξ : Fin 4 → ℝ := ![0, 0, 0, 0]
    let α : Fin 4 → Fin 2 → ℝ := fun i j ↦
      if (i.val < 2 ∧ j = 0) ∨ (2 ≤ i.val ∧ j = 1) then 1 / 2 else 0
    let z : Fin 4 → Fin 2 → ℝ := fun i j ↦
      if (i.val < 2 ∧ j = 0) ∨ (2 ≤ i.val ∧ j = 1) then 1 else 0
    IsFeatureMSVDDOptimal id fourPointSample2D Δ 1 R c ξ z ∧
      IsKernelMSVDDOptimal K fourPointSample2D Δ 1 R ξ α z ∧
      (∀ j : Fin 2, 0 < R j) ∧
      kernelMsvddDecisionRule K fourPointSample2D α R (pt2 0 0) = DetectionLabel.regular ∧
      kernelMsvddDecisionRule K fourPointSample2D α R (pt2 5 0) = DetectionLabel.outlier := by
  intro K Δ R c ξ α z
  have hK : ∀ a b : EuclideanSpace ℝ (Fin 2), K a b = ⟪id a, id b⟫_ℝ := fun _ _ ↦ rfl
  have hc_eq : ∀ j : Fin 2, ∑ i : Fin 4, α i j • id (fourPointSample2D i) = c j := by
    intro j
    fin_cases j
    · ext k; fin_cases k <;> simp [pt2, fourPointSample2D, α, c, Fin.sum_univ_four]
    · ext k; fin_cases k <;> simp [pt2, fourPointSample2D, α, c, Fin.sum_univ_four]; norm_num
  have hαbox : ∀ (i : Fin 4) (j : Fin 2), 0 ≤ α i j ∧ α i j ≤ 1 * z i j := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [α, z] <;> norm_num
  have hαC : ∀ (j : Fin 2) (k : Fin 4), 0 ≤ α k j ∧ α k j ≤ 1 := by
    intro j k
    refine ⟨(hαbox k j).1, (hαbox k j).2.trans ?_⟩
    fin_cases k <;> fin_cases j <;> simp [z]
  have hobj : msvddPrimalObj 1 R ξ = 2 := by
    rw [msvddPrimalObj_def]
    simp only [Fin.sum_univ_two, Fin.sum_univ_four, R, ξ]
    norm_num
  have hfeat_feas : IsFeatureMSVDDFeasible id fourPointSample2D Δ 1 R c ξ z := by
    refine ⟨fun i ↦ by fin_cases i <;> simp [ξ],
      fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [z],
      fun i ↦ by fin_cases i <;> simp [z],
      fun i j ↦ ?_,
      fun j ↦ by fin_cases j <;> simp only [Fin.sum_univ_four, z] <;> norm_num⟩
    rcases (by fin_cases i <;> fin_cases j <;> simp [z] : z i j = 0 ∨ z i j = 1) with hz0 | hz1
    · rw [hz0, sub_zero, mul_one, ← hc_eq j, norm_sub_weightedSum_sq_eq_kernelQuadForm hK]
      have h0 : 0 ≤ R j := by fin_cases j <;> simp [R]
      have h1 : 0 ≤ ξ i := by fin_cases i <;> simp [ξ]
      linarith [kernelQuadForm_le_kernelBigM K zero_le_one fourPointSample2D (hαC j) i]
    · rw [hz1, sub_self, mul_zero, add_zero]
      fin_cases i <;> fin_cases j <;> simp [z] at hz1
      · simp [fourPointSample2D, c, R, ξ, norm_pt2_sub_sq]
      · simp [fourPointSample2D, c, R, ξ, norm_pt2_sub_sq]
      · simp [fourPointSample2D, c, R, ξ, norm_pt2_sub_sq]; norm_num
      · simp [fourPointSample2D, c, R, ξ, norm_pt2_sub_sq]; norm_num
  have hfeat_opt : IsFeatureMSVDDOptimal id fourPointSample2D Δ 1 R c ξ z := by
    refine ⟨hfeat_feas, fun R' c' ξ' z' ⟨hξ', hzbin', hzsum', hball', hzC'⟩ ↦ ?_⟩
    rw [hobj]
    refine fourPointSample2D_obj_ge_two (c' := c') hξ' hzbin' hzsum'
      (fun i j hzij ↦ ?_) (fun j ↦ ?_)
    · have hb := hball' i j
      rwa [hzij, sub_self, mul_zero, add_zero] at hb
    · simpa only [one_mul] using hzC' j
  have hkern_feas : IsKernelMSVDDFeasible K fourPointSample2D Δ 1 R ξ α z := by
    refine ⟨hfeat_feas.1, hfeat_feas.2.1, hfeat_feas.2.2.1, fun i j ↦ ?_, hαbox,
      fun j ↦ by fin_cases j <;> simp only [Fin.sum_univ_four, α] <;> norm_num⟩
    rw [← norm_sub_weightedSum_sq_eq_kernelQuadForm hK, hc_eq j]
    exact hfeat_feas.2.2.2.1 i j
  have hkern_opt : IsKernelMSVDDOptimal K fourPointSample2D Δ 1 R ξ α z := by
    refine ⟨hkern_feas, fun R' ξ' α' z' ⟨hξ', hzbin', hzsum', hdual', hαbox', hαsum'⟩ ↦ ?_⟩
    refine hfeat_opt.2 R' (fun j : Fin 2 ↦ ∑ i : Fin 4, α' i j • id (fourPointSample2D i)) ξ' z'
      ⟨hξ', hzbin', hzsum', fun i j ↦ ?_, fun j ↦ ?_⟩
    · dsimp only
      rw [norm_sub_weightedSum_sq_eq_kernelQuadForm hK]
      exact hdual' i j
    · calc
        (1 : ℝ) = ∑ i : Fin 4, α' i j := (hαsum' j).symm
        _ ≤ ∑ i : Fin 4, 1 * z' i j := Finset.sum_le_sum fun i _ ↦ (hαbox' i j).2
  have hreg : kernelMsvddDecisionRule K fourPointSample2D α R (pt2 0 0) =
      DetectionLabel.regular := by
    rw [kernelMsvddDecisionRule_eq_primal hK]
    simp_rw [hc_eq]
    rw [msvddDecisionRule_def]
    split_ifs with hex
    · rfl
    · exfalso
      exact hex ⟨0, by simp [c, R]⟩
  have hout : kernelMsvddDecisionRule K fourPointSample2D α R (pt2 5 0) =
      DetectionLabel.outlier := by
    rw [kernelMsvddDecisionRule_eq_primal hK]
    simp_rw [hc_eq]
    rw [msvddDecisionRule_def]
    split_ifs with hex
    · exfalso
      rcases hex with ⟨j, hj⟩
      fin_cases j <;> simp [c, R, norm_pt2_sub_sq] at hj; norm_num at hj
    · rfl
  exact ⟨hfeat_opt, hkern_opt, fun j ↦ by fin_cases j <;> simp [R], hreg, hout⟩

/-- Joint non-vacuity witness in `EuclideanSpace ℝ (Fin 2)` for Proposition 3.4 (single-sphere
equivalence between $\mathrm{(F_1^{\mathcal{K}}_{MSVDD})}$ and classical dual SVDD
$\mathrm{(F^{\mathcal{K}}_{DSVDD})}$) on $\{(-1, 0), (1, 0)\}$ with linear kernel,
$C = 1$, $R = (1)$, $\alpha = (1/2, 1/2)$, matching objective value $1$, and $0 < R_0$. -/
theorem singleSphereDualWitness2D_optimal :
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![pt2 (-1) 0, pt2 1 0]
    let K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ := fun a b ↦ ⟪a, b⟫_ℝ
    let Δ : Fin 2 → ℝ := kernelBigM K 1 x
    let R : Fin 1 → ℝ := ![1]
    let ξ : Fin 2 → ℝ := ![0, 0]
    let α : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1 / 2
    let z : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1
    IsKernelMSVDDOptimal K x Δ 1 R ξ α z ∧
      IsClassicalDualSVDDOptimal K x 1 (fun i ↦ α i 0) ∧
      msvddPrimalObj 1 R ξ = classicalDualSVDDObj K x (fun i ↦ α i 0) ∧
      0 < R 0 := by
  intro x K Δ R ξ α z
  have hK : ∀ a b : EuclideanSpace ℝ (Fin 2), K a b = ⟪id a, id b⟫_ℝ := fun _ _ ↦ rfl
  have hc0 : ∑ i : Fin 2, α i 0 • x i = pt2 0 0 := by
    ext k; fin_cases k <;> simp [pt2, x, α, Fin.sum_univ_two]
  have hfeas : IsKernelMSVDDFeasible K x Δ 1 R ξ α z := by
    refine ⟨fun i ↦ by fin_cases i <;> simp [ξ],
      fun _ _ ↦ Or.inr rfl,
      fun _ ↦ by simp [z],
      fun i j ↦ ?_,
      fun _ _ ↦ ⟨by norm_num, by simp [α, z]; norm_num⟩,
      fun _ ↦ by simp only [α, Fin.sum_univ_two]; norm_num⟩
    fin_cases j
    rw [← norm_sub_weightedSum_sq_eq_kernelQuadForm hK]
    dsimp only [id_eq]
    rw [hc0]
    fin_cases i <;> simp [x, R, ξ, z, norm_pt2_sub_sq]
  have hobj : msvddPrimalObj 1 R ξ = 1 := by
    rw [msvddPrimalObj_def]
    simp [Fin.sum_univ_two, R, ξ]
  have hopt : IsKernelMSVDDOptimal K x Δ 1 R ξ α z := by
    refine ⟨hfeas, fun R' ξ' α' z' hfeas' ↦ ?_⟩
    rw [hobj]
    have hz1 : ∀ i : Fin 2, z' i 0 = 1 := fun i ↦ by
      have hs := hfeas'.2.2.1 i
      simpa using hs
    set c' : EuclideanSpace ℝ (Fin 2) := ∑ k : Fin 2, α' k 0 • x k
    have h0 : ‖x 0 - c'‖ ^ 2 ≤ R' 0 + ξ' 0 := by
      have hd := hfeas'.2.2.2.1 0 0
      rw [hz1 0, sub_self, mul_zero, add_zero,
        ← norm_sub_weightedSum_sq_eq_kernelQuadForm hK] at hd
      exact hd
    have h1 : ‖x 1 - c'‖ ^ 2 ≤ R' 0 + ξ' 1 := by
      have hd := hfeas'.2.2.2.1 1 0
      rw [hz1 1, sub_self, mul_zero, add_zero,
        ← norm_sub_weightedSum_sq_eq_kernelQuadForm hK] at hd
      exact hd
    have htri : ‖x 0 - x 1‖ ≤ ‖x 0 - c'‖ + ‖x 1 - c'‖ := by
      have ht := norm_sub_le_norm_sub_add_norm_sub (x 0) c' (x 1)
      rwa [norm_sub_rev c'] at ht
    have hsq : ‖x 0 - x 1‖ ^ 2 ≤ 2 * ‖x 0 - c'‖ ^ 2 + 2 * ‖x 1 - c'‖ ^ 2 := by
      nlinarith [norm_nonneg (x 0 - x 1), sq_nonneg (‖x 0 - c'‖ - ‖x 1 - c'‖)]
    have hdist4 : (4 : ℝ) ≤ ‖x 0 - x 1‖ ^ 2 := by
      simp [x, norm_pt2_sub_sq]; norm_num
    rw [msvddPrimalObj_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul,
      Fin.sum_univ_two]
    linarith [hfeas'.1 0, hfeas'.1 1]
  have hdobj : msvddPrimalObj 1 R ξ = classicalDualSVDDObj K x (fun i ↦ α i 0) := by
    rw [hobj, classicalDualSVDDObj_def]
    dsimp only [K, x, α]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, inner_pt2]
    norm_num
  have hdopt : IsClassicalDualSVDDOptimal K x 1 (fun i ↦ α i 0) :=
    ((single_sphere_kernel_msvdd_equiv_classical_dual_of_posSemidef
      (posSemidef_of_inner fun _ _ ↦ rfl) zero_lt_one
      (by simp)).1 R ξ α z hopt).2.2.mpr hdobj.symm
  exact ⟨hopt, hdopt, hdobj, by simp [R]⟩

end NonVacuityWitnesses

/-! ### Compiling Counterexamples and Universal Refutations -/

section SourceCounterexamples

/-- **Counterexample 1 (empty sphere when all slacks vanish)**: for $n = 3, p = 2, C = 1$
and coincident points $\mathbf{x}_0 = \mathbf{x}_1 = \mathbf{x}_2 = 0 \in \mathbb{R}$, the
solution with $\bar{R} = (0, 0), \bar{c} = (0, 0), \bar{\xi} = (0, 0, 0)$ and all points
assigned to sphere $0$ ($\bar{z}_{i, 0} = 1, \bar{z}_{i, 1} = 0$) is globally optimal with
objective value $0$, yet $\sum_{i \in N} \bar{z}_{i, 1} = 0 < 1$. -/
theorem counterexample_prop22_empty_sphere :
    let x : Fin 3 → ℝ := fun _ ↦ 0
    let Δ : Fin 3 → ℝ := fun _ ↦ 0
    let R : Fin 2 → ℝ := fun _ ↦ 0
    let c : Fin 2 → ℝ := fun _ ↦ 0
    let ξ : Fin 3 → ℝ := fun _ ↦ 0
    let z : Fin 3 → Fin 2 → ℝ := fun _ j ↦ if j = 0 then 1 else 0
    IsMSVDDPrimalOptimal x Δ 1 R c ξ z ∧ ∑ i : Fin 3, z i 1 = 0 := by
  intro x Δ R c ξ z
  refine ⟨⟨⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ j ↦ by fin_cases j <;> simp [z],
    fun _ ↦ by simp [z], fun _ j ↦ by fin_cases j <;> simp [x, c, R, ξ, Δ, z]⟩,
    fun R' _ ξ' _ ⟨hR', hξ', _, _, _⟩ ↦ ?_⟩, by simp [z]⟩
  rw [msvddPrimalObj_def, msvddPrimalObj_def]
  simp only [R, ξ, Finset.sum_const_zero, mul_zero, add_zero, one_mul]
  exact add_nonneg (Finset.sum_nonneg fun j _ ↦ hR' j) (Finset.sum_nonneg fun i _ ↦ hξ' i)

/-- **Universal refutation of unconditioned Proposition 3.2 (`\label{prop:allocation}`)**: even
over inner product spaces with $p < n$, $C > 0$, and exact big-$M$ constants `msvddBigM x`,
global primal optimality in $\mathrm{(F_{MSVDD})}$ does not imply $\sum_{i \in N} \bar{z}_{ij} \ge
1$
for all $j \in P$ (when all optimal slacks vanish). -/
theorem not_forall_isMSVDDPrimalOptimal_one_le_sum_z :
    ¬ ∀ {ι κ H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι] [Fintype κ]
      (_hcard : Fintype.card κ < Fintype.card ι)
      (x : ι → H) {C : ℝ} (_hC : 0 < C)
      {R : κ → ℝ} {c : κ → H} {ξ : ι → ℝ} {z : ι → κ → ℝ},
      IsMSVDDPrimalOptimal x (msvddBigM x) C R c ξ z →
        ∀ j : κ, 1 ≤ ∑ i : ι, z i j := by
  intro hall
  obtain ⟨hopt, hsum0⟩ := counterexample_prop22_empty_sphere
  have hΔ : (fun _ : Fin 3 ↦ (0 : ℝ)) = msvddBigM (fun _ : Fin 3 ↦ (0 : ℝ)) := by
    ext i
    rw [msvddBigM_def]
    refine le_antisymm ?_ (Finset.sup'_le _ _ fun _ _ ↦ by simp)
    have hle := Finset.le_sup' (fun i' : Fin 3 ↦ ‖(0 : ℝ) - 0‖ ^ 2) (Finset.mem_univ i)
    simpa using hle
  have hopt' : IsMSVDDPrimalOptimal (fun _ : Fin 3 ↦ (0 : ℝ))
      (msvddBigM fun _ : Fin 3 ↦ (0 : ℝ)) 1 (fun _ : Fin 2 ↦ (0 : ℝ))
      (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ : Fin 3 ↦ (0 : ℝ))
      (fun (_ : Fin 3) (j : Fin 2) ↦ if j = 0 then 1 else 0) :=
    (congrArg (fun d ↦ IsMSVDDPrimalOptimal (fun _ : Fin 3 ↦ (0 : ℝ)) d 1
      (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ : Fin 3 ↦ (0 : ℝ))
      (fun (_ : Fin 3) (j : Fin 2) ↦ if j = 0 then 1 else 0)) hΔ).mp hopt
  have h1 := hall (by decide : Fintype.card (Fin 2) < Fintype.card (Fin 3))
    (fun _ : Fin 3 ↦ (0 : ℝ)) zero_lt_one hopt' 1
  linarith

/-- **Counterexample 2 (negative optimal radius at equality $\sum_{i \in N} \bar{z}_{ij} = 1/C$)**:
for $n = 5, p = 2, C = 1/2$, $\mathbf{x} = (-10, -10, -10, 8, 12) \in \mathbb{R}^5$, and the exact
paper big-$M$ constants $\Delta_i = \mathrm{msvddBigM}(\mathbf{x})_i$, in the $R$-unconstrained
relaxation with cluster-size constraints $\sum_i z_{ij} \ge 1/C = 2$, the solution
$\bar{R} = (0, -1), \bar{c} = (-10, 10), \bar{\xi} = (0, 0, 0, 5, 5)$ with
$\bar{z}_{i,0} = 1$ ($i < 3$) and $\bar{z}_{i,1} = 1$ ($3 \le i$) satisfies
$\sum_{i} \bar{z}_{i,1} = 2 = 1/C$ and is globally optimal with objective $0 + (-1) + \frac{1}{2}(5
+ 5) = 4$, yet $\bar{R}_1 = -1 < 0$. -/
theorem counterexample_prop23_negative_radius_at_equality :
    let x : Fin 5 → ℝ := ![-10, -10, -10, 8, 12]
    let Δ : Fin 5 → ℝ := fun i ↦ msvddBigM x i
    let R : Fin 2 → ℝ := ![0, -1]
    let c : Fin 2 → ℝ := ![-10, 10]
    let ξ : Fin 5 → ℝ := ![0, 0, 0, 5, 5]
    let z : Fin 5 → Fin 2 → ℝ := fun i j ↦
      if (i.val < 3 ∧ j = 0) ∨ (3 ≤ i.val ∧ j = 1) then 1 else 0
    IsMSVDDRelaxedOptimal x Δ (1 / 2) R c ξ z ∧
      ∑ i : Fin 5, z i 1 = 1 / (1 / 2 : ℝ) ∧
      R 1 < 0 := by
  intro x Δ R c ξ z
  have hobj : msvddPrimalObj (1 / 2) R ξ = 4 := by
    rw [msvddPrimalObj_def]
    simp [Fin.sum_univ_two, Fin.sum_univ_five, R, ξ]
    norm_num
  have hfeas : IsMSVDDRelaxedFeasible x Δ R c ξ z := by
    refine ⟨fun i ↦ by fin_cases i <;> simp [ξ],
      fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [z],
      fun i ↦ by fin_cases i <;> simp [z],
      fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;>
      (dsimp only [x, c, R, ξ, z]
       simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
         Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val_fin_one, Fin.zero_eta,
         Fin.mk_one, Fin.reduceFinMk, Real.norm_eq_abs, sq_abs]
       simp)
    all_goals norm_num
    all_goals
      have h0 := norm_sub_sq_le_msvddBigM x 0 4
      have h1 := norm_sub_sq_le_msvddBigM x 1 4
      have h2 := norm_sub_sq_le_msvddBigM x 2 4
      have h3 := norm_sub_sq_le_msvddBigM x 3 0
      have h4 := norm_sub_sq_le_msvddBigM x 4 0
      simp only [Real.norm_eq_abs, sq_abs] at h0 h1 h2 h3 h4
      have hx04 : (x 0 - x 4) ^ 2 = 484 := by simp [x]; norm_num
      have hx14 : (x 1 - x 4) ^ 2 = 484 := by simp [x]; norm_num
      have hx24 : (x 2 - x 4) ^ 2 = 484 := by simp [x]; norm_num
      have hx30 : (x 3 - x 0) ^ 2 = 324 := by simp [x]; norm_num
      have hx40 : (x 4 - x 0) ^ 2 = 484 := by simp [x]; norm_num
      dsimp only [Δ]
      linarith
  have hzC : ∀ j : Fin 2, 1 / (1 / 2 : ℝ) ≤ ∑ i : Fin 5, z i j := by
    intro j; fin_cases j <;> simp only [Fin.sum_univ_five, z] <;> norm_num
  refine ⟨⟨⟨hfeas, hzC⟩, fun R' c' ξ' z' ⟨hξ', hzbin', hzsum', hball'⟩ hzC' ↦ ?_⟩,
    by simp only [Fin.sum_univ_five, z]; norm_num, by simp [R]⟩
  rw [hobj, msvddPrimalObj_def]
  simp only [Fin.sum_univ_two, Fin.sum_univ_five]
  have hassign : ∀ (i : Fin 5) (j : Fin 2), z' i j = 1 → 0 ≤ R' j + ξ' i := by
    intro i j hzij
    have hb := hball' i j
    rw [hzij, sub_self, mul_zero, add_zero] at hb
    exact (sq_nonneg _).trans hb
  have hpair : ∀ (a b : Fin 5) (j : Fin 2), z' a j = 1 → z' b j = 1 →
      (x a - x b) ^ 2 ≤ 4 * R' j + 2 * ξ' a + 2 * ξ' b := by
    intro a b j hza hzb
    have ha := hball' a j
    have hb := hball' b j
    rw [hza, sub_self, mul_zero, add_zero, Real.norm_eq_abs, sq_abs] at ha
    rw [hzb, sub_self, mul_zero, add_zero, Real.norm_eq_abs, sq_abs] at hb
    nlinarith [sq_nonneg ((x a - c' j) + (x b - c' j))]
  have hz0 := hzsum' 0; have hz1 := hzsum' 1; have hz2 := hzsum' 2
  have hz3 := hzsum' 3; have hz4 := hzsum' 4
  have hc0 := hzC' 0; have hc1 := hzC' 1
  simp only [Fin.sum_univ_two, Fin.sum_univ_five] at hz0 hz1 hz2 hz3 hz4 hc0 hc1
  have hge8 : 8 ≤ 2 * R' 0 + 2 * R' 1 + (ξ' 0 + ξ' 1 + ξ' 2 + ξ' 3 + ξ' 4) := by
    rcases hzbin' 3 0 with h3 | h3 <;> rcases hzbin' 4 0 with h4 | h4
    · have hp34 : 8 ≤ 2 * R' 1 + ξ' 3 + ξ' 4 := by
        have hp := hpair 3 4 1 (by linarith) (by linarith)
        have hx34 : (x 3 - x 4) ^ 2 = 16 := by simp [x]; norm_num
        linarith
      have h012 : 0 ≤ 2 * R' 0 + ξ' 0 + ξ' 1 + ξ' 2 := by
        rcases hzbin' 0 0 with h0 | h0 <;> rcases hzbin' 1 0 with h1 | h1 <;>
        rcases hzbin' 2 0 with h2 | h2
        all_goals try linarith
        · linarith [hassign 1 0 h1, hassign 2 0 h2, hξ' 0]
        · linarith [hassign 0 0 h0, hassign 2 0 h2, hξ' 1]
        · linarith [hassign 0 0 h0, hassign 1 0 h1, hξ' 2]
        · linarith [hassign 0 0 h0, hassign 1 0 h1, hξ' 2]
      linarith
    · have hex0 : ∃ a : Fin 3, z' (Fin.castAdd 2 a) 0 = 1 := by
        by_contra! hall
        have ha0 : z' 0 0 = 0 := (hzbin' 0 0).resolve_right (hall 0)
        have ha1 : z' 1 0 = 0 := (hzbin' 1 0).resolve_right (hall 1)
        have ha2 : z' 2 0 = 0 := (hzbin' 2 0).resolve_right (hall 2)
        linarith
      have hex1 : ∃ b : Fin 3, z' (Fin.castAdd 2 b) 1 = 1 := by
        by_contra! hall
        have hb0 : z' 0 1 = 0 := (hzbin' 0 1).resolve_right (hall 0)
        have hb1 : z' 1 1 = 0 := (hzbin' 1 1).resolve_right (hall 1)
        have hb2 : z' 2 1 = 0 := (hzbin' 2 1).resolve_right (hall 2)
        linarith
      rcases hex0 with ⟨a, ha⟩
      rcases hex1 with ⟨b, hb⟩
      have hab : a ≠ b := by
        intro heq; subst heq
        have hza := hzsum' (Fin.castAdd 2 a)
        simp only [Fin.sum_univ_two] at hza
        linarith
      have hpa4 : 242 ≤ 2 * R' 0 + ξ' (Fin.castAdd 2 a) + ξ' 4 := by
        have hp := hpair (Fin.castAdd 2 a) 4 0 ha h4
        have hxa4 : (x (Fin.castAdd 2 a) - x 4) ^ 2 = 484 := by
          fin_cases a <;> simp [Fin.castAdd, x] <;> norm_num
        linarith
      have hpb3 : 162 ≤ 2 * R' 1 + ξ' (Fin.castAdd 2 b) + ξ' 3 := by
        have hp := hpair (Fin.castAdd 2 b) 3 1 hb (by linarith)
        have hxb3 : (x (Fin.castAdd 2 b) - x 3) ^ 2 = 324 := by
          fin_cases b <;> simp [Fin.castAdd, x] <;> norm_num
        linarith
      have hξab_le : ξ' (Fin.castAdd 2 a) + ξ' (Fin.castAdd 2 b) ≤ ξ' 0 + ξ' 1 + ξ' 2 := by
        fin_cases a <;> fin_cases b
        all_goals
          first
          | exact absurd rfl hab
          | (simp [Fin.castAdd]; linarith [hξ' 0, hξ' 1, hξ' 2])
      linarith
    · have hex0 : ∃ a : Fin 3, z' (Fin.castAdd 2 a) 0 = 1 := by
        by_contra! hall
        have ha0 : z' 0 0 = 0 := (hzbin' 0 0).resolve_right (hall 0)
        have ha1 : z' 1 0 = 0 := (hzbin' 1 0).resolve_right (hall 1)
        have ha2 : z' 2 0 = 0 := (hzbin' 2 0).resolve_right (hall 2)
        linarith
      have hex1 : ∃ b : Fin 3, z' (Fin.castAdd 2 b) 1 = 1 := by
        by_contra! hall
        have hb0 : z' 0 1 = 0 := (hzbin' 0 1).resolve_right (hall 0)
        have hb1 : z' 1 1 = 0 := (hzbin' 1 1).resolve_right (hall 1)
        have hb2 : z' 2 1 = 0 := (hzbin' 2 1).resolve_right (hall 2)
        linarith
      rcases hex0 with ⟨a, ha⟩
      rcases hex1 with ⟨b, hb⟩
      have hab : a ≠ b := by
        intro heq; subst heq
        have hza := hzsum' (Fin.castAdd 2 a)
        simp only [Fin.sum_univ_two] at hza
        linarith
      have hpa3 : 162 ≤ 2 * R' 0 + ξ' (Fin.castAdd 2 a) + ξ' 3 := by
        have hp := hpair (Fin.castAdd 2 a) 3 0 ha h3
        have hxa3 : (x (Fin.castAdd 2 a) - x 3) ^ 2 = 324 := by
          fin_cases a <;> simp [Fin.castAdd, x] <;> norm_num
        linarith
      have hpb4 : 242 ≤ 2 * R' 1 + ξ' (Fin.castAdd 2 b) + ξ' 4 := by
        have hp := hpair (Fin.castAdd 2 b) 4 1 hb (by linarith)
        have hxb4 : (x (Fin.castAdd 2 b) - x 4) ^ 2 = 484 := by
          fin_cases b <;> simp [Fin.castAdd, x] <;> norm_num
        linarith
      have hξab_le : ξ' (Fin.castAdd 2 a) + ξ' (Fin.castAdd 2 b) ≤ ξ' 0 + ξ' 1 + ξ' 2 := by
        fin_cases a <;> fin_cases b
        all_goals
          first
          | exact absurd rfl hab
          | (simp [Fin.castAdd]; linarith [hξ' 0, hξ' 1, hξ' 2])
      linarith
    · have hp34 : 8 ≤ 2 * R' 0 + ξ' 3 + ξ' 4 := by
        have hp := hpair 3 4 0 h3 h4
        have hx34 : (x 3 - x 4) ^ 2 = 16 := by simp [x]; norm_num
        linarith
      have h012 : 0 ≤ 2 * R' 1 + ξ' 0 + ξ' 1 + ξ' 2 := by
        rcases hzbin' 0 0 with h0 | h0 <;> rcases hzbin' 1 0 with h1 | h1 <;>
        rcases hzbin' 2 0 with h2 | h2
        all_goals try linarith
        · linarith [hassign 0 1 (by linarith), hassign 1 1 (by linarith), hξ' 2]
        · linarith [hassign 0 1 (by linarith), hassign 1 1 (by linarith), hξ' 2]
        · linarith [hassign 0 1 (by linarith), hassign 2 1 (by linarith), hξ' 1]
        · linarith [hassign 1 1 (by linarith), hassign 2 1 (by linarith), hξ' 0]
      linarith
  linarith

/-- **Universal refutation of unconditioned Proposition 3.3 (`\label{propo:C}`)**: even over
inner product spaces with $C > 0$ and exact big-$M$ constants `msvddBigM x`, optimality in the
$R$-unconstrained relaxation with $\sum_{i \in N} \bar{z}_{ij} \ge 1/C$ does not imply
$\bar{R}_j \ge 0$ when equality $\sum_{i \in N} \bar{z}_{ij} = 1/C$ holds. -/
theorem not_forall_isMSVDDRelaxedOptimal_radius_nonneg :
    ¬ ∀ {ι κ H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι] [Fintype κ]
      (x : ι → H) {C : ℝ} (_hC : 0 < C)
      {R : κ → ℝ} {c : κ → H} {ξ : ι → ℝ} {z : ι → κ → ℝ},
      IsMSVDDRelaxedOptimal x (msvddBigM x) C R c ξ z →
        ∀ j : κ, 0 ≤ R j := by
  intro hall
  obtain ⟨hopt, _, hneg⟩ := counterexample_prop23_negative_radius_at_equality
  have hnonneg := hall ![-10, -10, -10, 8, 12] (by norm_num : (0 : ℝ) < 1 / 2) hopt 1
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hnonneg hneg
  linarith

/-- **Counterexample 2b (unconstrained relaxation without $\sum_i z_{ij'} \ge 1/C$ on other
spheres)**: for $n = 4, p = 2, C = 1/2$, $\mathbf{x} = (0, 0, 0, 10) \in \mathbb{R}^4$, and
exact big-$M$ constants $\Delta_i = \mathrm{msvddBigM}(\mathbf{x})_i$, in the $R$-unconstrained
relaxation `IsMSVDDRelaxedUnconstrainedOptimal`, the tuple $\bar{R} = (-1, -101)$,
$\bar{c} = (5/2, 5/2)$, $\bar{\xi} = (29/4, 29/4, 29/4, 229/4)$, $\bar{z}_{i,0} = 1$,
$\bar{z}_{i,1} = 0$ is globally optimal with objective value $-125/2$ and satisfies strict
inequality $\sum_{i} \bar{z}_{i,0} = 4 > 2 = 1/C$, yet $\bar{R}_0 = -1 < 0$. -/
theorem counterexample_prop23_unconstrained_negative_radius :
    let x : Fin 4 → ℝ := ![0, 0, 0, 10]
    let Δ : Fin 4 → ℝ := fun i ↦ msvddBigM x i
    let R : Fin 2 → ℝ := ![-1, -101]
    let c : Fin 2 → ℝ := ![5 / 2, 5 / 2]
    let ξ : Fin 4 → ℝ := ![29 / 4, 29 / 4, 29 / 4, 229 / 4]
    let z : Fin 4 → Fin 2 → ℝ := fun _ j ↦ if j = 0 then 1 else 0
    IsMSVDDRelaxedUnconstrainedOptimal x Δ (1 / 2) R c ξ z ∧
      1 / (1 / 2 : ℝ) < ∑ i : Fin 4, z i 0 ∧
      R 0 < 0 := by
  intro x Δ R c ξ z
  have hobj : msvddPrimalObj (1 / 2) R ξ = -125 / 2 := by
    rw [msvddPrimalObj_def]
    simp [Fin.sum_univ_two, Fin.sum_univ_four, R, ξ]
    norm_num
  have hfeas : IsMSVDDRelaxedFeasible x Δ R c ξ z := by
    refine ⟨fun i ↦ by fin_cases i <;> simp [ξ] <;> norm_num,
      fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [z],
      fun i ↦ by fin_cases i <;> simp [z],
      fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;>
      (dsimp only [x, c, R, ξ, z]
       simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
         Matrix.cons_val_three, Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one,
         Fin.reduceFinMk, Real.norm_eq_abs, sq_abs]
       simp)
    all_goals norm_num
    all_goals
      have h0 := norm_sub_sq_le_msvddBigM x 0 3
      have h1 := norm_sub_sq_le_msvddBigM x 1 3
      have h2 := norm_sub_sq_le_msvddBigM x 2 3
      have h3 := norm_sub_sq_le_msvddBigM x 3 0
      simp only [Real.norm_eq_abs, sq_abs] at h0 h1 h2 h3
      have hx03 : (x 0 - x 3) ^ 2 = 100 := by simp [x]; norm_num
      have hx13 : (x 1 - x 3) ^ 2 = 100 := by simp [x]; norm_num
      have hx23 : (x 2 - x 3) ^ 2 = 100 := by simp [x]; norm_num
      have hx30 : (x 3 - x 0) ^ 2 = 100 := by simp [x]; norm_num
      dsimp only [Δ]
      linarith
  have hΔ_le : ∀ i : Fin 4, Δ i ≤ 100 := by
    intro i
    dsimp only [Δ]
    rw [msvddBigM_def]
    refine Finset.sup'_le _ _ fun i' _ ↦ ?_
    fin_cases i <;> fin_cases i' <;> simp [x] <;> norm_num
  refine ⟨⟨hfeas, fun R' c' ξ' z' ⟨hξ', hzbin', hzsum', hball'⟩ ↦ ?_⟩,
    by simp only [Fin.sum_univ_four, z]; norm_num, by simp [R]⟩
  rw [hobj, msvddPrimalObj_def]
  simp only [Fin.sum_univ_two, Fin.sum_univ_four]
  have hz_nn : ∀ (i : Fin 4) (j : Fin 2), 0 ≤ 1 - z' i j := fun i j ↦ by
    rcases hzbin' i j with h0 | h1 <;> linarith
  have hb100 : ∀ (i : Fin 4) (j : Fin 2),
      (x i - c' j) ^ 2 ≤ R' j + ξ' i + 100 * (1 - z' i j) := by
    intro i j
    have hb := hball' i j
    rw [Real.norm_eq_abs, sq_abs] at hb
    nlinarith [hΔ_le i, hz_nn i j]
  have h00 := hb100 0 0; have h01 := hb100 0 1
  have h10 := hb100 1 0; have h11 := hb100 1 1
  have h20 := hb100 2 0; have h21 := hb100 2 1
  have h30 := hb100 3 0; have h31 := hb100 3 1
  have hs0 := hzsum' 0; have hs1 := hzsum' 1; have hs2 := hzsum' 2; have hs3 := hzsum' 3
  simp only [Fin.sum_univ_two] at hs0 hs1 hs2 hs3
  simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at h00 h01 h10 h11 h20 h21 h30 h31
  nlinarith [sq_nonneg (2 * c' 0 - 5), sq_nonneg (2 * c' 1 - 5)]

/-- **Universal refutation of unconditioned Proposition 3.3 without $\sum_i z_{ij'} \ge 1/C$**:
in the $R$-unconstrained relaxation `IsMSVDDRelaxedUnconstrainedOptimal`, even strict inequality
$\sum_{i \in N} \bar{z}_{i j_0} > 1/C$ for sphere $j_0$ does not imply $\bar{R}_{j_0} \ge 0$
when another sphere has $\sum_{i \in N} \bar{z}_{ij} < 1/C$. -/
theorem not_forall_isMSVDDRelaxedUnconstrainedOptimal_radius_nonneg :
    ¬ ∀ {ι κ H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι] [Fintype κ]
      (x : ι → H) {C : ℝ} (_hC : 0 < C)
      {R : κ → ℝ} {c : κ → H} {ξ : ι → ℝ} {z : ι → κ → ℝ},
      IsMSVDDRelaxedUnconstrainedOptimal x (msvddBigM x) C R c ξ z →
        ∀ j₀ : κ, 1 / C < ∑ i : ι, z i j₀ → 0 ≤ R j₀ := by
  intro hall
  obtain ⟨hopt, hgt, hneg⟩ := counterexample_prop23_unconstrained_negative_radius
  have hnonneg := hall ![0, 0, 0, 10] (by norm_num : (0 : ℝ) < 1 / 2) hopt 0 hgt
  simp only [Matrix.cons_val_zero] at hnonneg hneg
  linarith

/-- **Counterexample 3 (kernel big-$M$ cross-term sign)**: for $n = 2, C = 1$, linear kernel
$\mathcal{K}(a, b) = a b$, and $\mathbf{x}_0 = 1, \mathbf{x}_1 = -1 \in \mathbb{R}$, the
uncorrected formula `paperKernelBigM K 1 x 0` evaluates to $1$, whereas at $\alpha = (0, 1)$ the
kernelized squared distance is $\|\mathbf{x}_0 - \mathbf{x}_1\|^2 = 4 > 1$. -/
theorem counterexample_thm21_paperKernelBigM_too_small :
    let K : ℝ → ℝ → ℝ := fun a b ↦ a * b
    let x : Fin 2 → ℝ := ![1, -1]
    let α : Fin 2 → ℝ := ![0, 1]
    paperKernelBigM K 1 x 0 = 1 ∧
      kernelQuadForm K x α (x 0) = 4 ∧
      paperKernelBigM K 1 x 0 < kernelQuadForm K x α (x 0) := by
  intro K x α
  have h1 : paperKernelBigM K 1 x 0 = 1 := by
    rw [paperKernelBigM_def]
    simp [kernelPi_def, Fin.sum_univ_two, K, x]
    norm_num
  have h2 : kernelQuadForm K x α (x 0) = 4 := by
    rw [kernelQuadForm_def]
    simp [Fin.sum_univ_two, K, x, α]
    norm_num
  exact ⟨h1, h2, by linarith⟩

/-- **Universal refutation of the uncorrected Theorem 3.1 big-$M$ bound `paperKernelBigM`**: even
for an inner-product kernel $\mathcal{K}(\mathbf{a}, \mathbf{b}) = \langle \Phi(\mathbf{a}),
\Phi(\mathbf{b}) \rangle$, $C > 0$, $0 \le \alpha_k \le C$, and $\sum_{k \in N} \alpha_k = 1$,
`kernelQuadForm K x α (x i) ≤ paperKernelBigM K C x i` fails in general. -/
theorem not_forall_kernelQuadForm_le_paperKernelBigM :
    ¬ ∀ {X H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι]
      (Φ : X → H) (K : X → X → ℝ) (_hK : ∀ a b : X, K a b = ⟪Φ a, Φ b⟫_ℝ)
      {C : ℝ} (_hC : 0 < C) (x : ι → X) (α : ι → ℝ)
      (_hα : ∀ k : ι, 0 ≤ α k ∧ α k ≤ C) (_hsum : ∑ k : ι, α k = 1) (i : ι),
      kernelQuadForm K x α (x i) ≤ paperKernelBigM K C x i := by
  intro hall
  obtain ⟨_, _, hlt⟩ := counterexample_thm21_paperKernelBigM_too_small
  have hle := hall (id : ℝ → ℝ) (fun a b : ℝ ↦ a * b) (fun a b ↦ by simp [mul_comm])
    zero_lt_one (![1, -1] : Fin 2 → ℝ) (![0, 1] : Fin 2 → ℝ)
    (fun k ↦ by fin_cases k <;> simp)
    (by simp [Fin.sum_univ_two]) 0
  simp only [Matrix.cons_val_zero] at hle hlt
  linarith

/-- **Counterexample 4 (primal-to-dual solution optimality for $p = 1$)**: for $n = 4, p = 1,
C = 1$, linear kernel $\mathcal{K}(a, b) = a b$, $\mathbf{x} = (0, 0, 1, -1) \in \mathbb{R}$, and
exact Theorem 3.1 kernel big-$M$ constants $\Delta_i = \mathrm{kernelBigM}(\mathcal{K}, 1,
\mathbf{x})_i$, the tuple $(R = (1), \boldsymbol{\xi} = (0, 0, 0, 0), \boldsymbol{\alpha} =
(1/2, 1/2, 0, 0), \mathbf{z} = \mathbf{1})$ is globally optimal for
$\mathrm{(F_1^{\mathcal{K}}_{MSVDD})}$ with objective value $1$, whereas
$\hat{\alpha} = (1/2, 1/2, 0, 0)$ has classical dual SVDD objective
$0 < 1 = \mathrm{obj_{DSVDD}}(0, 0, 1/2, 1/2)$ and is therefore not optimal for
$\mathrm{(F^{\mathcal{K}}_{DSVDD})}$. -/
theorem counterexample_prop24_primal_opt_not_dsvdd_opt :
    let K : ℝ → ℝ → ℝ := fun a b ↦ a * b
    let x : Fin 4 → ℝ := fun i ↦ if i.val < 2 then 0 else if i.val = 2 then 1 else -1
    let Δ : Fin 4 → ℝ := fun i ↦ kernelBigM K 1 x i
    let R : Fin 1 → ℝ := fun _ ↦ 1
    let ξ : Fin 4 → ℝ := fun _ ↦ 0
    let α : Fin 4 → Fin 1 → ℝ := fun i _ ↦ if i.val < 2 then 1 / 2 else 0
    let z : Fin 4 → Fin 1 → ℝ := fun _ _ ↦ 1
    IsKernelMSVDDOptimal K x Δ 1 R ξ α z ∧
      ¬ IsClassicalDualSVDDOptimal K x 1 (fun i ↦ α i 0) := by
  intro K x Δ R ξ α z
  have hK : ∀ a b : ℝ, K a b = ⟪a, b⟫_ℝ := fun a b ↦ by simp [K, mul_comm]
  have hfeas : IsKernelMSVDDFeasible K x Δ 1 R ξ α z := by
    refine ⟨fun _ ↦ le_rfl, fun _ _ ↦ Or.inr rfl, fun _ ↦ by simp [z],
      fun i _ ↦ ?_, fun i _ ↦ ?_, ?_⟩
    · fin_cases i <;>
        (rw [kernelQuadForm_def]; simp [Fin.sum_univ_four, K, x, α, R, ξ, z])
    · fin_cases i <;> simp [α, z]
      all_goals norm_num
    · simp [Fin.sum_univ_four, α]; norm_num
  have hopt : IsKernelMSVDDOptimal K x Δ 1 R ξ α z := by
    refine ⟨hfeas, fun R' ξ' α' z' hfeas' ↦ ?_⟩
    have hz1 : ∀ i : Fin 4, z' i 0 = 1 := fun i ↦ by
      have hs := hfeas'.2.2.1 i
      simpa using hs
    set c' : ℝ := ∑ k : Fin 4, α' k 0 • x k
    have h2 : (1 - c') ^ 2 ≤ R' 0 + ξ' 2 := by
      have hd := hfeas'.2.2.2.1 2 0
      rw [hz1 2, sub_self, mul_zero, add_zero,
        ← norm_sub_weightedSum_sq_eq_kernelQuadForm hK] at hd
      have hx2 : x 2 = 1 := by simp [x]
      rw [hx2, Real.norm_eq_abs, sq_abs] at hd
      exact hd
    have h3 : (-1 - c') ^ 2 ≤ R' 0 + ξ' 3 := by
      have hd := hfeas'.2.2.2.1 3 0
      rw [hz1 3, sub_self, mul_zero, add_zero,
        ← norm_sub_weightedSum_sq_eq_kernelQuadForm hK] at hd
      have hx3 : x 3 = -1 := by simp [x]
      rw [hx3, Real.norm_eq_abs, sq_abs] at hd
      exact hd
    have hsq2 : 2 ≤ 2 * R' 0 + ξ' 2 + ξ' 3 := by nlinarith [sq_nonneg c']
    rw [msvddPrimalObj_def, msvddPrimalObj_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul, R, ξ,
      Finset.sum_const_zero, add_zero, Fin.sum_univ_four]
    linarith [hfeas'.1 0, hfeas'.1 1, hfeas'.1 2, hfeas'.1 3]
  refine ⟨hopt, fun ⟨_, hmax⟩ ↦ ?_⟩
  have hcomp := hmax ![0, 0, 1 / 2, 1 / 2]
    ⟨fun i ↦ by fin_cases i <;> simp <;> norm_num, by simp [Fin.sum_univ_four]; norm_num⟩
  have h0 : classicalDualSVDDObj K x (fun i ↦ α i 0) = 0 := by
    rw [classicalDualSVDDObj_def]
    simp [Fin.sum_univ_four, K, x, α]
  have h1 : classicalDualSVDDObj K x ![0, 0, 1 / 2, 1 / 2] = 1 := by
    rw [classicalDualSVDDObj_def]
    simp [Fin.sum_univ_four, K, x]; norm_num
  linarith

/-- **Universal refutation of unconditioned Proposition 3.4**: even for an inner-product kernel
$\mathcal{K}(\mathbf{a}, \mathbf{b}) = \langle \Phi(\mathbf{a}), \Phi(\mathbf{b}) \rangle$,
$C > 0$, $1 \le \sum_{i \in N} C$, and exact Theorem 3.1 kernel big-$M$ constants
`kernelBigM K C x`, optimality of $(R^*, \boldsymbol{\xi}^*, \boldsymbol{\alpha}^*, \mathbf{z}^*)$
for single-sphere $\mathrm{(F_1^{\mathcal{K}}_{MSVDD})}$ does not imply optimality of
$\hat{\alpha}^*_i = \alpha^*_{i,0}$ for classical dual SVDD $\mathrm{(F^{\mathcal{K}}_{DSVDD})}$
without complementary slackness. -/
theorem not_forall_isKernelMSVDDOptimal_fin1_imp_dsvdd :
    ¬ ∀ {X H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι]
      (Φ : X → H) (K : X → X → ℝ) (_hK : ∀ a b : X, K a b = ⟪Φ a, Φ b⟫_ℝ)
      (x : ι → X) {C : ℝ} (_hC : 0 < C) (_hwC : 1 ≤ ∑ _i : ι, C * (1 : ℝ))
      {R : Fin 1 → ℝ} {ξ : ι → ℝ} {α : ι → Fin 1 → ℝ} {z : ι → Fin 1 → ℝ},
      IsKernelMSVDDOptimal K x (kernelBigM K C x) C R ξ α z →
        IsClassicalDualSVDDOptimal K x C (fun i ↦ α i 0) := by
  intro hall
  obtain ⟨hopt, hnot⟩ := counterexample_prop24_primal_opt_not_dsvdd_opt
  exact hnot (hall (id : ℝ → ℝ) (fun a b : ℝ ↦ a * b) (fun a b ↦ by simp [mul_comm])
    (fun i : Fin 4 ↦ if i.val < 2 then 0 else if i.val = 2 then 1 else -1)
    zero_lt_one (by simp) hopt)

end SourceCounterexamples

end Papers.arxiv_2507_11106
