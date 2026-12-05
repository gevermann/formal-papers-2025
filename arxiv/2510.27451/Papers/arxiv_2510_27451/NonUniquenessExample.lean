module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karol Bołbotowski, "Bi-martingale optimal
   transport and its applications", arXiv:2510.27451, https://arxiv.org/abs/2510.27451v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27451.KernelDiscrepancy

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient

/-!
# Non-Uniqueness of the Zolotarev Projection and Optimal Convex Dominants

This module formalizes Subsection 7.1 (`\label{ex:non-uniqueness}` and its accompanying Remark in
Section `\label{sec:examples}`) of Karol Bołbotowski, *"Bi-martingale optimal transport and its
applications"* (`arXiv:2510.27451v1`), proved under standard Lean axioms:

1. **Planar basis API**: standard orthonormal basis vectors `e1`, `e2` on
   `EuclideanSpace ℝ (Fin 2)` together with coordinate, inner-product, and norm identities shared
   with downstream two-dimensional examples.
2. **Non-uniqueness construction**: centered planar marginals
   `\mu = \frac{1}{2}\mu_1 + \frac{1}{2}\mu_2` and `\nu = \frac{1}{2}\nu_1 + \frac{1}{2}\nu_2`
   supported on orthogonal coordinate axes, two bi-martingale plans `\overline{\gamma}` and
   `\overline{\gamma}'` with coupling map `\overline{\zeta}(x, y) = x + y`, smooth `1`-Lipschitz-
   gradient potential `\overline{u}(x) = \frac{1}{2}\langle e_1, x\rangle^2 -
   \frac{1}{2}\langle e_2, x\rangle^2`, exact values `Z_2(\mu, \nu) = 5/2` and
   `\mathcal{C}(\mu, \nu) = 5`, and distinct optimal common convex dominants `\overline{\rho}`,
   `\overline{\rho}'`, and `\frac{1}{2}(\overline{\rho} + \overline{\rho}') = \mu * \nu` belonging
   simultaneously to `\Pi_{\succeq_c \mu}(\nu)` and `\mu \curlyvee \nu`.
3. **Accompanying Remark**: explicit formula `\overline{\zeta}(x, y) = \langle e_1, x\rangle e_1 +
   \langle e_2, y\rangle e_2` and agreement `\overline{\zeta}(x, y) = x + y` on
   `\mathrm{spt}\,\mu \times \mathrm{spt}\,\nu`.

## Main declarations

* `Papers.arxiv_2510_27451.e1`, `Papers.arxiv_2510_27451.e2`: standard orthonormal basis of
  `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2510_27451.nonUniqMu`, `Papers.arxiv_2510_27451.nonUniqNu`,
  `Papers.arxiv_2510_27451.nonUniqGamma1`, `Papers.arxiv_2510_27451.nonUniqGamma2`,
  `Papers.arxiv_2510_27451.nonUniqPot`, `Papers.arxiv_2510_27451.nonUniqRho1`,
  `Papers.arxiv_2510_27451.nonUniqRho2`, `Papers.arxiv_2510_27451.nonUniqRhoMid`: planar data,
  bi-martingale couplings, Zolotarev potential, and optimal convex dominants.
* `Papers.arxiv_2510_27451.zolotarev2Dist_and_minDomQuadCost_nonUniq`: exact evaluations
  `Z_2(\mu, \nu) = 5/2` and `\mathcal{C}(\mu, \nu) = 5`.
* `Papers.arxiv_2510_27451.ovZeta_nonUniqPot_eqOn_support`: agreement
  `\overline{\zeta}(x, y) = x + y` on `\mathrm{spt}\,\mu \times \mathrm{spt}\,\nu`.
* `Papers.arxiv_2510_27451.nonUniqRho_mem_zolotarevProj_and_minQuadCommonDominants`,
  `Papers.arxiv_2510_27451.nonUniqRho1_ne_nonUniqRho2`,
  `Papers.arxiv_2510_27451.nontrivial_zolotarevProj_nonUniq`: optimality, distinctness, and
  nontriviality of `\Pi_{\succeq_c \mu}(\nu)` and `\mu \curlyvee \nu`.

## Source correspondence

* Section `\label{sec:examples}`, Subsection 7.1 (`\label{ex:non-uniqueness}` and Remark).

## Formalization Notes

None.
-/

public section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2510_27451

/-! ### Planar orthonormal basis API -/

section PlanarBasis

/-- First standard basis vector `e_1 = (1, 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)

/-- Second standard basis vector `e_2 = (0, 1)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def e2 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)

/-- Coordinate evaluation of `e1`. -/
lemma e1_coord (i : Fin 2) : e1 i = if i = 0 then 1 else 0 := by fin_cases i <;> simp [e1]

/-- Coordinate evaluation of `e2`. -/
lemma e2_coord (i : Fin 2) : e2 i = if i = 1 then 1 else 0 := by fin_cases i <;> simp [e2]

private lemma inner_e1_eq (x : EuclideanSpace ℝ (Fin 2)) : ⟪e1, x⟫ = x 0 := by
  rw [e1, EuclideanSpace.inner_single_left]; simp

private lemma inner_e2_eq (x : EuclideanSpace ℝ (Fin 2)) : ⟪e2, x⟫ = x 1 := by
  rw [e2, EuclideanSpace.inner_single_left]; simp

private lemma inner_e1_e1 : ⟪e1, e1⟫ = 1 := by simp [e1]

private lemma inner_e2_e2 : ⟪e2, e2⟫ = 1 := by simp [e2]

/-- Orthogonality `⟪e1, e2⟫ = 0` of the planar basis vectors. -/
lemma inner_e1_e2 : ⟪e1, e2⟫ = 0 := by simp [inner_e1_eq, e2_coord]

/-- Orthogonality `⟪e2, e1⟫ = 0` of the planar basis vectors. -/
lemma inner_e2_e1 : ⟪e2, e1⟫ = 0 := by rw [real_inner_comm, inner_e1_e2]

/-- Unit norm `‖e1‖ = 1` of the first standard basis vector. -/
lemma norm_e1 : ‖e1‖ = 1 := by
  have hsq : ‖e1‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [e1_coord]
  nlinarith [norm_nonneg e1]

/-- Unit norm `‖e2‖ = 1` of the second standard basis vector. -/
lemma norm_e2 : ‖e2‖ = 1 := by
  have hsq : ‖e2‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [e2_coord]
  nlinarith [norm_nonneg e2]

private lemma eq_inner_e1_smul_add_inner_e2_smul (x : EuclideanSpace ℝ (Fin 2)) :
    x = ⟪e1, x⟫ • e1 + ⟪e2, x⟫ • e2 := by
  ext i; fin_cases i <;> simp [inner_e1_eq, inner_e2_eq, e1_coord, e2_coord]

/-- Parseval identity `‖x‖^2 = ⟪e1, x⟫^2 + ⟪e2, x⟫^2` in `EuclideanSpace ℝ (Fin 2)`. -/
lemma norm_sq_eq_inner_e1_sq_add_inner_e2_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = ⟪e1, x⟫ ^ 2 + ⟪e2, x⟫ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, inner_e1_eq, inner_e2_eq]

end PlanarBasis

/-! ### Non-uniqueness of the Zolotarev projection and minimal quadratic dominant -/

section NonUniquenessExample

/-- Inner horizontal component `\mu_1 = \frac{1}{2}\delta_{-e_1} + \frac{1}{2}\delta_{e_1}`. -/
noncomputable def mu1 : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac (-e1) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac e1

/-- Outer horizontal component `\mu_2 = \frac{1}{2}\delta_{-2e_1} + \frac{1}{2}\delta_{2e_1}`. -/
noncomputable def mu2 : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac (-((2 : ℝ) • e1)) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac ((2 : ℝ) • e1)

/-- Horizontal planar marginal `\mu = \frac{1}{2}\mu_1 + \frac{1}{2}\mu_2`. -/
noncomputable def nonUniqMu : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (2 : ℝ≥0∞)⁻¹ • mu1 + (2 : ℝ≥0∞)⁻¹ • mu2

/-- Inner vertical component `\nu_1 = \frac{1}{2}\delta_{-e_2} + \frac{1}{2}\delta_{e_2}`. -/
noncomputable def nu1 : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac (-e2) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac e2

/-- Outer vertical component `\nu_2 = \frac{1}{2}\delta_{-2e_2} + \frac{1}{2}\delta_{2e_2}`. -/
noncomputable def nu2 : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac (-((2 : ℝ) • e2)) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac ((2 : ℝ) • e2)

/-- Vertical planar marginal `\nu = \frac{1}{2}\nu_1 + \frac{1}{2}\nu_2`. -/
noncomputable def nonUniqNu : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (2 : ℝ≥0∞)⁻¹ • nu1 + (2 : ℝ≥0∞)⁻¹ • nu2

/-- First optimal bi-martingale coupling
`\overline{\gamma} = \frac{1}{2}\mu_1 \otimes \nu_1 + \frac{1}{2}\mu_2 \otimes \nu_2`. -/
noncomputable def nonUniqGamma1 : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
  (2 : ℝ≥0∞)⁻¹ • (mu1.prod nu1) + (2 : ℝ≥0∞)⁻¹ • (mu2.prod nu2)

/-- Second optimal bi-martingale coupling
`\overline{\gamma}' = \frac{1}{2}\mu_1 \otimes \nu_2 + \frac{1}{2}\mu_2 \otimes \nu_1`. -/
noncomputable def nonUniqGamma2 : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
  (2 : ℝ≥0∞)⁻¹ • (mu1.prod nu2) + (2 : ℝ≥0∞)⁻¹ • (mu2.prod nu1)

/-- Optimal `HasOneLipGrad` Zolotarev potential
`\overline{u}(x) = \frac{1}{2}\langle e_1, x \rangle^2 - \frac{1}{2}\langle e_2, x \rangle^2`. -/
noncomputable def nonUniqPot (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪e1, x⟫ ^ 2 / 2 - ⟪e2, x⟫ ^ 2 / 2

/-- First optimal convex dominant `\overline{\rho} = \overline{\zeta}_\# \overline{\gamma}`. -/
noncomputable def nonUniqRho1 : Measure (EuclideanSpace ℝ (Fin 2)) :=
  nonUniqGamma1.map fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.1 + p.2

/-- Second optimal convex dominant `\overline{\rho}' = \overline{\zeta}_\# \overline{\gamma}'`. -/
noncomputable def nonUniqRho2 : Measure (EuclideanSpace ℝ (Fin 2)) :=
  nonUniqGamma2.map fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.1 + p.2

/-- Midpoint optimal convex dominant `\frac{1}{2}\overline{\rho} + \frac{1}{2}\overline{\rho}'`. -/
noncomputable def nonUniqRhoMid : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (2 : ℝ≥0∞)⁻¹ • nonUniqRho1 + (2 : ℝ≥0∞)⁻¹ • nonUniqRho2

private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

private lemma isProb_half_add_half {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    (hμ : IsProbabilityMeasure μ) (hν : IsProbabilityMeasure ν) :
    IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • μ + (2 : ℝ≥0∞)⁻¹ • ν) :=
  ⟨by simp [hμ.measure_univ, hν.measure_univ, ENNReal.inv_two_add_inv_two]⟩

private lemma memLp_two_id_two_dirac (a b : E2) :
    MemLp (id : E2 → E2) 2 ((2 : ℝ≥0∞)⁻¹ • Measure.dirac a + (2 : ℝ≥0∞)⁻¹ • Measure.dirac b) :=
  (((memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).mpr
    (integrable_dirac eNorm_lt_top)).smul_measure (by simp)).add_measure
    (((memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).mpr
      (integrable_dirac eNorm_lt_top)).smul_measure (by simp))

private lemma integral_two_dirac {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] (a b : E2) (f : E2 → G) :
    ∫ z, f z ∂((2 : ℝ≥0∞)⁻¹ • Measure.dirac a + (2 : ℝ≥0∞)⁻¹ • Measure.dirac b) =
      (2 : ℝ)⁻¹ • f a + (2 : ℝ)⁻¹ • f b := by
  rw [integral_add_measure ((integrable_dirac eNorm_lt_top).smul_measure (by simp))
      ((integrable_dirac eNorm_lt_top).smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]; simp

private lemma integral_half_add_half {α G : Type*} [MeasurableSpace α] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {μ ν : Measure α} {f : α → G}
    (hμ : Integrable f μ) (hν : Integrable f ν) :
    ∫ z, f z ∂((2 : ℝ≥0∞)⁻¹ • μ + (2 : ℝ≥0∞)⁻¹ • ν) =
      (2 : ℝ)⁻¹ • (∫ z, f z ∂μ) + (2 : ℝ)⁻¹ • (∫ z, f z ∂ν) := by
  rw [integral_add_measure (hμ.smul_measure (by simp)) (hν.smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure]; simp

private lemma integrable_symm_two_dirac {G : Type*} [NormedAddCommGroup G]
    (a b : E2) (f : E2 → G) :
    Integrable f ((2 : ℝ≥0∞)⁻¹ • Measure.dirac a + (2 : ℝ≥0∞)⁻¹ • Measure.dirac b) :=
  ((integrable_dirac eNorm_lt_top).smul_measure (by simp)).add_measure
    ((integrable_dirac eNorm_lt_top).smul_measure (by simp))

private lemma measureMean_symm_two_dirac (v : E2) :
    measureMean ((2 : ℝ≥0∞)⁻¹ • Measure.dirac (-v) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac v) = 0 := by
  rw [measureMean_def, integral_two_dirac]; change (2 : ℝ)⁻¹ • (-v) + (2 : ℝ)⁻¹ • v = 0; module

/-- `mu1`, `mu2`, `nu1`, `nu2`, `nonUniqMu`, and `nonUniqNu` are Borel probability measures. -/
lemma isProbabilityMeasure_nonUniqMarginals :
    IsProbabilityMeasure mu1 ∧ IsProbabilityMeasure mu2 ∧ IsProbabilityMeasure nonUniqMu ∧
      IsProbabilityMeasure nu1 ∧ IsProbabilityMeasure nu2 ∧ IsProbabilityMeasure nonUniqNu :=
  have hd : ∀ a b : E2, IsProbabilityMeasure
      ((2 : ℝ≥0∞)⁻¹ • Measure.dirac a + (2 : ℝ≥0∞)⁻¹ • Measure.dirac b) :=
    fun _ _ ↦ ⟨by simp [ENNReal.inv_two_add_inv_two]⟩
  ⟨hd _ _, hd _ _, isProb_half_add_half (hd _ _) (hd _ _),
   hd _ _, hd _ _, isProb_half_add_half (hd _ _) (hd _ _)⟩

/-- Square-integrability of the identity on `nonUniqMu` and `nonUniqNu`. -/
lemma memLp_two_id_nonUniqMu_and_nonUniqNu :
    MemLp (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2 nonUniqMu ∧
      MemLp (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2 nonUniqNu :=
  ⟨((memLp_two_id_two_dirac _ _).smul_measure (by simp)).add_measure
      ((memLp_two_id_two_dirac _ _).smul_measure (by simp)),
    ((memLp_two_id_two_dirac _ _).smul_measure (by simp)).add_measure
      ((memLp_two_id_two_dirac _ _).smul_measure (by simp))⟩

/-- Both `nonUniqMu` and `nonUniqNu` are centered (`measureMean = 0`). -/
lemma measureMean_nonUniqMu_and_nonUniqNu :
    measureMean nonUniqMu = 0 ∧ measureMean nonUniqNu = 0 := by
  have hm1 : Integrable (fun x : E2 ↦ x) mu1 := integrable_symm_two_dirac _ _ _
  have hm2 : Integrable (fun x : E2 ↦ x) mu2 := integrable_symm_two_dirac _ _ _
  have hn1 : Integrable (fun x : E2 ↦ x) nu1 := integrable_symm_two_dirac _ _ _
  have hn2 : Integrable (fun x : E2 ↦ x) nu2 := integrable_symm_two_dirac _ _ _
  refine ⟨?_, ?_⟩
  · rw [measureMean_def, nonUniqMu, integral_half_add_half hm1 hm2,
      ← measureMean_def, ← measureMean_def, mu1, mu2,
      measureMean_symm_two_dirac, measureMean_symm_two_dirac]; simp
  · rw [measureMean_def, nonUniqNu, integral_half_add_half hn1 hn2,
      ← measureMean_def, ← measureMean_def, nu1, nu2,
      measureMean_symm_two_dirac, measureMean_symm_two_dirac]; simp

/-- Exact second moments `m_2(\mu) = 5/2` and `m_2(\nu) = 5/2` of `nonUniqMu` and `nonUniqNu`. -/
theorem probMoment_two_nonUniqMu_and_nonUniqNu :
    probMoment nonUniqMu 2 = 5 / 2 ∧ probMoment nonUniqNu 2 = 5 / 2 := by
  have hm1 : probMoment mu1 2 = 1 := by
    rw [probMoment_two_eq, mu1, integral_two_dirac]; simp [norm_e1]; norm_num
  have hm2 : probMoment mu2 2 = 4 := by
    rw [probMoment_two_eq, mu2, integral_two_dirac]; simp [norm_smul, norm_e1]; norm_num
  have hn1 : probMoment nu1 2 = 1 := by
    rw [probMoment_two_eq, nu1, integral_two_dirac]; simp [norm_e2]; norm_num
  have hn2 : probMoment nu2 2 = 4 := by
    rw [probMoment_two_eq, nu2, integral_two_dirac]; simp [norm_smul, norm_e2]; norm_num
  have him1 : Integrable (fun x : E2 ↦ ‖x‖ ^ 2) mu1 := integrable_symm_two_dirac _ _ _
  have him2 : Integrable (fun x : E2 ↦ ‖x‖ ^ 2) mu2 := integrable_symm_two_dirac _ _ _
  have hin1 : Integrable (fun x : E2 ↦ ‖x‖ ^ 2) nu1 := integrable_symm_two_dirac _ _ _
  have hin2 : Integrable (fun x : E2 ↦ ‖x‖ ^ 2) nu2 := integrable_symm_two_dirac _ _ _
  exact ⟨by rw [probMoment_two_eq, nonUniqMu, integral_half_add_half him1 him2,
        ← probMoment_two_eq, ← probMoment_two_eq, hm1, hm2]; norm_num,
    by rw [probMoment_two_eq, nonUniqNu, integral_half_add_half hin1 hin2,
        ← probMoment_two_eq, ← probMoment_two_eq, hn1, hn2]; norm_num⟩

private lemma hasFDerivAt_nonUniqPot (x : E2) :
    HasFDerivAt nonUniqPot (toDual ℝ E2 (⟪e1, x⟫ • e1 - ⟪e2, x⟫ • e2)) x := by
  have h1 : HasFDerivAt (fun z : E2 ↦ ⟪e1, z⟫ ^ 2 / 2) (⟪e1, x⟫ • innerSL ℝ e1) x := by
    convert (((innerSL ℝ e1).hasFDerivAt (x := x)).pow 2).mul_const (2⁻¹ : ℝ) using 1
    · ext z; simp [div_eq_mul_inv]
    · ext v; simp [innerSL_apply_apply]; ring
  have h2 : HasFDerivAt (fun z : E2 ↦ ⟪e2, z⟫ ^ 2 / 2) (⟪e2, x⟫ • innerSL ℝ e2) x := by
    convert (((innerSL ℝ e2).hasFDerivAt (x := x)).pow 2).mul_const (2⁻¹ : ℝ) using 1
    · ext z; simp [div_eq_mul_inv]
    · ext v; simp [innerSL_apply_apply]; ring
  refine (h1.sub h2).congr_fderiv ?_; ext v; simp [toDual_apply_apply]

/-- Exact gradient `\nabla \overline{u}(x) = \langle e_1, x \rangle e_1 -
\langle e_2, x \rangle e_2` of `nonUniqPot`. -/
theorem gradient_nonUniqPot (x : EuclideanSpace ℝ (Fin 2)) :
    gradient nonUniqPot x = ⟪e1, x⟫ • e1 - ⟪e2, x⟫ • e2 :=
  (hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_nonUniqPot x)).gradient

/-- `nonUniqPot` has `1`-Lipschitz gradient (`\nabla \overline{u}` is a linear isometry). -/
theorem hasOneLipGrad_nonUniqPot : HasOneLipGrad nonUniqPot := by
  rw [hasOneLipGrad_iff_fderiv]
  refine ⟨fun x ↦ (hasFDerivAt_nonUniqPot x).differentiableAt,
    LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [(hasFDerivAt_nonUniqPot x).fderiv, (hasFDerivAt_nonUniqPot y).fderiv,
    dist_eq_norm, ← map_sub, LinearIsometryEquiv.norm_map, NNReal.coe_one, one_mul, dist_eq_norm]
  have hdiff : (⟪e1, x⟫ • e1 - ⟪e2, x⟫ • e2) - (⟪e1, y⟫ • e1 - ⟪e2, y⟫ • e2) =
      ⟪e1, x - y⟫ • e1 - ⟪e2, x - y⟫ • e2 := by simp only [inner_sub_right]; module
  rw [hdiff]; refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, real_inner_smul_left, real_inner_smul_right, inner_e1_e2,
    mul_zero, mul_zero, ← real_inner_self_eq_norm_sq e1, ← real_inner_self_eq_norm_sq e2,
    inner_e1_e1, inner_e2_e2, sq_abs, sq_abs, mul_one, mul_one, mul_zero, sub_zero,
    norm_sq_eq_inner_e1_sq_add_inner_e2_sq]

/-- Potential gap evaluation `\int \overline{u}\,\mathrm{d}(\mu - \nu) = 5/2`. -/
theorem integral_nonUniqPot_sub :
    (∫ x, nonUniqPot x ∂nonUniqMu) - (∫ y, nonUniqPot y ∂nonUniqNu) = 5 / 2 := by
  have hm_mu : ∫ x, nonUniqPot x ∂nonUniqMu = 5 / 4 := by
    have h1 : ∫ x, nonUniqPot x ∂mu1 = 1 / 2 := by
      rw [mu1, integral_two_dirac]
      simp [nonUniqPot, inner_neg_right, inner_e2_e1, norm_e1]; norm_num
    have h2 : ∫ x, nonUniqPot x ∂mu2 = 2 := by
      rw [mu2, integral_two_dirac]
      simp [nonUniqPot, inner_neg_right, real_inner_smul_right, inner_e2_e1, norm_e1]; norm_num
    have hi1 : Integrable nonUniqPot mu1 := integrable_symm_two_dirac _ _ _
    have hi2 : Integrable nonUniqPot mu2 := integrable_symm_two_dirac _ _ _
    rw [nonUniqMu, integral_half_add_half hi1 hi2, h1, h2]; norm_num
  have hm_nu : ∫ y, nonUniqPot y ∂nonUniqNu = -(5 / 4) := by
    have h1 : ∫ y, nonUniqPot y ∂nu1 = -(1 / 2) := by
      rw [nu1, integral_two_dirac]
      simp [nonUniqPot, inner_neg_right, inner_e1_e2, norm_e2]; norm_num
    have h2 : ∫ y, nonUniqPot y ∂nu2 = -2 := by
      rw [nu2, integral_two_dirac]
      simp [nonUniqPot, inner_neg_right, real_inner_smul_right, inner_e1_e2, norm_e2]; norm_num
    have hi1 : Integrable nonUniqPot nu1 := integrable_symm_two_dirac _ _ _
    have hi2 : Integrable nonUniqPot nu2 := integrable_symm_two_dirac _ _ _
    rw [nonUniqNu, integral_half_add_half hi1 hi2, h1, h2]; norm_num
  rw [hm_mu, hm_nu]; norm_num

/-- Explicit coupling map `\overline{\zeta}(x, y) = \langle e_1, x \rangle e_1 +
\langle e_2, y \rangle e_2` associated with `nonUniqPot`. -/
theorem ovZeta_nonUniqPot (x y : EuclideanSpace ℝ (Fin 2)) :
    ovZeta nonUniqPot x y = ⟪e1, x⟫ • e1 + ⟪e2, y⟫ • e2 := by
  rw [ovZeta_apply, gradient_nonUniqPot x, gradient_nonUniqPot y]
  conv_lhs =>
    lhs; arg 2; rw [eq_inner_e1_smul_add_inner_e2_smul x, eq_inner_e1_smul_add_inner_e2_smul y]
  module

/-- `ovZeta nonUniqPot x y = x + y` whenever `x` lies in `\mathrm{span}\{e_1\}` and `y` lies in
`\mathrm{span}\{e_2\}`. -/
theorem ovZeta_nonUniqPot_eq_add_of_mem_span {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Submodule.span ℝ ({e1} : Set (EuclideanSpace ℝ (Fin 2))))
    (hy : y ∈ Submodule.span ℝ ({e2} : Set (EuclideanSpace ℝ (Fin 2)))) :
    ovZeta nonUniqPot x y = x + y := by
  rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
  rcases Submodule.mem_span_singleton.mp hy with ⟨b, rfl⟩
  rw [ovZeta_nonUniqPot, real_inner_smul_right, inner_e1_e1, mul_one,
    real_inner_smul_right, inner_e2_e2, mul_one]

/-- `ovZeta nonUniqPot x y = x + y` everywhere on `\mathrm{spt}\,\mu \times \mathrm{spt}\,\nu` for
`nonUniqMu` and `nonUniqNu`. -/
theorem ovZeta_nonUniqPot_eqOn_support {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ nonUniqMu.support) (hy : y ∈ nonUniqNu.support) :
    ovZeta nonUniqPot x y = x + y := by
  let S1 : Set E2 := (Submodule.span ℝ ({e1} : Set E2) : Set E2)
  let S2 : Set E2 := (Submodule.span ℝ ({e2} : Set E2) : Set E2)
  have hmu_null : nonUniqMu S1ᶜ = 0 := by
    have h0 : e1 ∈ S1 := Submodule.subset_span (Set.mem_singleton e1)
    simp [nonUniqMu, mu1, mu2, S1, h0, Submodule.neg_mem _ h0, Submodule.smul_mem _ (2 : ℝ) h0,
      Submodule.neg_mem _ (Submodule.smul_mem _ (2 : ℝ) h0)]
  have hnu_null : nonUniqNu S2ᶜ = 0 := by
    have h0 : e2 ∈ S2 := Submodule.subset_span (Set.mem_singleton e2)
    simp [nonUniqNu, nu1, nu2, S2, h0, Submodule.neg_mem _ h0, Submodule.smul_mem _ (2 : ℝ) h0,
      Submodule.neg_mem _ (Submodule.smul_mem _ (2 : ℝ) h0)]
  have hxS : x ∈ Submodule.span ℝ ({e1} : Set E2) := by
    by_contra hnot
    exact ((Measure.mem_support_iff_forall x).mp hx S1ᶜ
      ((Submodule.isClosed_of_finiteDimensional _).isOpen_compl.mem_nhds hnot)).ne' hmu_null
  have hyS : y ∈ Submodule.span ℝ ({e2} : Set E2) := by
    by_contra hnot
    exact ((Measure.mem_support_iff_forall y).mp hy S2ᶜ
      ((Submodule.isClosed_of_finiteDimensional _).isOpen_compl.mem_nhds hnot)).ne' hnu_null
  exact ovZeta_nonUniqPot_eq_add_of_mem_span hxS hyS

private lemma pair_bimartingale_of_half_prod {α₁ α₂ β₁ β₂ : Measure E2}
    (hα₁ : IsProbabilityMeasure α₁) (hα₂ : IsProbabilityMeasure α₂)
    (hβ₁ : IsProbabilityMeasure β₁) (hβ₂ : IsProbabilityMeasure β₂)
    (hα₁_lp : MemLp (id : E2 → E2) 2 α₁) (hα₂_lp : MemLp (id : E2 → E2) 2 α₂)
    (hβ₁_lp : MemLp (id : E2 → E2) 2 β₁) (hβ₂_lp : MemLp (id : E2 → E2) 2 β₂)
    (hm_α₁ : measureMean α₁ = 0) (hm_α₂ : measureMean α₂ = 0)
    (hm_β₁ : measureMean β₁ = 0) (hm_β₂ : measureMean β₂ = 0) :
    let μ := (2 : ℝ≥0∞)⁻¹ • α₁ + (2 : ℝ≥0∞)⁻¹ • α₂
    let ν := (2 : ℝ≥0∞)⁻¹ • β₁ + (2 : ℝ≥0∞)⁻¹ • β₂
    let γ := (2 : ℝ≥0∞)⁻¹ • (α₁.prod β₁) + (2 : ℝ≥0∞)⁻¹ • (α₂.prod β₂)
    let ζ : E2 × E2 → E2 := fun p ↦ p.1 + p.2
    (γ, γ.withDensityᵥ ζ) ∈ bimartingalePairs μ ν ∧
      m2otPairCost symQuadCost (γ, γ.withDensityᵥ ζ) =
        (((probMoment μ 2 + probMoment ν 2) / 2 : ℝ) : EReal) ∧
      m2otPairCost quadNormSqCost (γ, γ.withDensityᵥ ζ) =
        ((probMoment μ 2 + probMoment ν 2 : ℝ) : EReal) := by
  intro μ ν γ ζ
  have hγ_prob : IsProbabilityMeasure γ := isProb_half_add_half inferInstance inferInstance
  have hfst_smul (c : ℝ≥0∞) (η : Measure (E2 × E2)) : (c • η).fst = c • η.fst := by
    ext s hs; simp [Measure.fst_apply hs]
  have hsnd_smul (c : ℝ≥0∞) (η : Measure (E2 × E2)) : (c • η).snd = c • η.snd := by
    ext s hs; simp [Measure.snd_apply hs]
  have hcoup : TauCeti.IsCoupling γ μ ν :=
    ⟨by simp [γ, μ, Measure.fst_add, hfst_smul],
     by simp [γ, ν, Measure.snd_add, hsnd_smul]⟩
  have hμ_prob : IsProbabilityMeasure μ := isProb_half_add_half hα₁ hα₂
  have hν_prob : IsProbabilityMeasure ν := isProb_half_add_half hβ₁ hβ₂
  have hμ2 : MemLp (id : E2 → E2) 2 μ :=
    (hα₁_lp.smul_measure (by simp)).add_measure (hα₂_lp.smul_measure (by simp))
  have hν2 : MemLp (id : E2 → E2) 2 ν :=
    (hβ₁_lp.smul_measure (by simp)).add_measure (hβ₂_lp.smul_measure (by simp))
  have hfst_lp : MemLp (Prod.fst : E2 × E2 → E2) 2 γ :=
    (memLp_map_measure_iff continuous_id.aestronglyMeasurable measurable_fst.aemeasurable).mp
      (by rw [← Measure.fst, hcoup.fst_eq]; exact hμ2)
  have hsnd_lp : MemLp (Prod.snd : E2 × E2 → E2) 2 γ :=
    (memLp_map_measure_iff continuous_id.aestronglyMeasurable measurable_snd.aemeasurable).mp
      (by rw [← Measure.snd, hcoup.snd_eq]; exact hν2)
  have hζ_int : Integrable ζ γ := (hfst_lp.add hsnd_lp).integrable one_le_two
  have hζ_int₁ : Integrable ζ (α₁.prod β₁) :=
    ((TauCeti.isCoupling_prod α₁ β₁).integrable_comp_fst (hα₁_lp.integrable one_le_two)).add
      ((TauCeti.isCoupling_prod α₁ β₁).integrable_comp_snd (hβ₁_lp.integrable one_le_two))
  have hζ_int₂ : Integrable ζ (α₂.prod β₂) :=
    ((TauCeti.isCoupling_prod α₂ β₂).integrable_comp_fst (hα₂_lp.integrable one_le_two)).add
      ((TauCeti.isCoupling_prod α₂ β₂).integrable_comp_snd (hβ₂_lp.integrable one_le_two))
  have h_prod_fst : ∀ (α β : Measure E2) [IsProbabilityMeasure α] [IsProbabilityMeasure β],
      Integrable (id : E2 → E2) α → Integrable (id : E2 → E2) β → measureMean β = 0 →
      ∀ s : Set E2, MeasurableSet s →
        ∫ p in s ×ˢ Set.univ, (p.1 + p.2) ∂(α.prod β) = ∫ x in s, x ∂α :=
    fun α β _ _ hα_i hβ_i hmβ s hs ↦ by
      have hp_i : Integrable ζ (α.prod β) :=
        ((TauCeti.isCoupling_prod α β).integrable_comp_fst hα_i).add
          ((TauCeti.isCoupling_prod α β).integrable_comp_snd hβ_i)
      have hβ_fn : Integrable (fun y : E2 ↦ y) β := hβ_i
      rw [setIntegral_prod ζ hp_i.integrableOn]
      refine setIntegral_congr_fun hs fun x _ ↦ ?_; dsimp only [ζ]
      rw [Measure.restrict_univ, integral_add (integrable_const x) hβ_fn, integral_const,
        probReal_univ, one_smul, ← measureMean_def, hmβ, add_zero]
  have h_prod_snd : ∀ (α β : Measure E2) [IsProbabilityMeasure α] [IsProbabilityMeasure β],
      Integrable (id : E2 → E2) α → Integrable (id : E2 → E2) β → measureMean α = 0 →
      ∀ s : Set E2, MeasurableSet s →
        ∫ p in Set.univ ×ˢ s, (p.1 + p.2) ∂(α.prod β) = ∫ y in s, y ∂β :=
    fun α β _ _ hα_i hβ_i hmα s hs ↦ by
      have hp_i : Integrable ζ (α.prod β) :=
        ((TauCeti.isCoupling_prod α β).integrable_comp_fst hα_i).add
          ((TauCeti.isCoupling_prod α β).integrable_comp_snd hβ_i)
      have hp_swap : Integrable (fun p : E2 × E2 ↦ ζ p.swap) (β.prod α) := by
        rw [← Measure.prod_swap]
        exact (integrable_map_measure ((continuous_fst.add continuous_snd).comp
          continuous_swap).aestronglyMeasurable measurable_swap.aemeasurable).mpr
          (by simpa [Function.comp_def] using hp_i)
      have hα_fn : Integrable (fun x : E2 ↦ x) α := hα_i
      rw [← setIntegral_prod_swap Set.univ s ζ, setIntegral_prod _ hp_swap.integrableOn]
      refine setIntegral_congr_fun hs fun y _ ↦ ?_; dsimp only [ζ, Prod.swap]
      rw [Measure.restrict_univ, integral_add hα_fn (integrable_const y), integral_const,
        probReal_univ, one_smul, ← measureMean_def, hmα, zero_add]
  have hpair : (γ, γ.withDensityᵥ ζ) ∈ bimartingalePairs μ ν := by
    rw [mem_bimartingalePairs_iff, mem_couplingSpaceQ_iff]
    refine ⟨hcoup, ⟨?_, ?_⟩, withDensityᵥ_absolutelyContinuous_toENNReal γ ζ⟩
    · ext s hs
      rw [VectorMeasure.map_apply _ measurable_fst hs,
        withDensityᵥ_apply hζ_int (measurable_fst hs),
        withDensityᵥ_apply (hμ2.integrable one_le_two) hs,
        show Prod.fst ⁻¹' s = s ×ˢ Set.univ by ext; simp]
      dsimp only [γ, μ]
      rw [Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
        Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
        integral_add_measure (hζ_int₁.integrableOn.smul_measure (by simp))
          (hζ_int₂.integrableOn.smul_measure (by simp)),
        integral_add_measure ((hα₁_lp.integrable one_le_two).integrableOn.smul_measure (by simp))
          ((hα₂_lp.integrable one_le_two).integrableOn.smul_measure (by simp)),
        integral_smul_measure, integral_smul_measure, integral_smul_measure,
        integral_smul_measure,
        h_prod_fst α₁ β₁ (hα₁_lp.integrable one_le_two) (hβ₁_lp.integrable one_le_two) hm_β₁ s hs,
        h_prod_fst α₂ β₂ (hα₂_lp.integrable one_le_two) (hβ₂_lp.integrable one_le_two) hm_β₂ s hs]
      rfl
    · ext s hs
      rw [VectorMeasure.map_apply _ measurable_snd hs,
        withDensityᵥ_apply hζ_int (measurable_snd hs),
        withDensityᵥ_apply (hν2.integrable one_le_two) hs,
        show Prod.snd ⁻¹' s = Set.univ ×ˢ s by ext; simp]
      dsimp only [γ, ν]
      rw [Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
        Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
        integral_add_measure (hζ_int₁.integrableOn.smul_measure (by simp))
          (hζ_int₂.integrableOn.smul_measure (by simp)),
        integral_add_measure ((hβ₁_lp.integrable one_le_two).integrableOn.smul_measure (by simp))
          ((hβ₂_lp.integrable one_le_two).integrableOn.smul_measure (by simp)),
        integral_smul_measure, integral_smul_measure, integral_smul_measure,
        integral_smul_measure,
        h_prod_snd α₁ β₁ (hα₁_lp.integrable one_le_two) (hβ₁_lp.integrable one_le_two) hm_α₁ s hs,
        h_prod_snd α₂ β₂ (hα₂_lp.integrable one_le_two) (hβ₂_lp.integrable one_le_two) hm_α₂ s hs]
      rfl
  have hsym : m2otPairCost symQuadCost (γ, γ.withDensityᵥ ζ) =
      (((probMoment μ 2 + probMoment ν 2) / 2 : ℝ) : EReal) := by
    rw [m2otPairCost_withDensityᵥ symQuadCost hζ_int]
    have hpt : (fun z : E2 × E2 ↦ symQuadCost (z.1, z.2, ζ z)) =
        fun p : E2 × E2 ↦ (((‖p.2‖ ^ 2 + ‖p.1‖ ^ 2) / 2 : ℝ) : EReal) := by
      ext p; simp [symQuadCost_apply, ζ]
    have h1_sq := hfst_lp.integrable_norm_pow two_ne_zero
    have h2_sq := hsnd_lp.integrable_norm_pow two_ne_zero
    have hsum_int : Integrable (fun p : E2 × E2 ↦ (‖p.2‖ ^ 2 + ‖p.1‖ ^ 2) / 2) γ :=
      (h2_sq.add h1_sq).div_const 2
    rw [hpt, erealIntegral_coe_of_integrable hsum_int, integral_div, integral_add h2_sq h1_sq]
    have hm1 : ∫ p : E2 × E2, ‖p.1‖ ^ 2 ∂γ = probMoment μ 2 := by
      rw [probMoment_two_eq, ← hcoup.fst_eq, Measure.fst]
      exact (integral_map measurable_fst.aemeasurable
        (continuous_norm.pow 2).aestronglyMeasurable).symm
    have hm2 : ∫ p : E2 × E2, ‖p.2‖ ^ 2 ∂γ = probMoment ν 2 := by
      rw [probMoment_two_eq, ← hcoup.snd_eq, Measure.snd]
      exact (integral_map measurable_snd.aemeasurable
        (continuous_norm.pow 2).aestronglyMeasurable).symm
    rw [hm1, hm2, add_comm (probMoment ν 2)]
  have hquad : m2otPairCost quadNormSqCost (γ, γ.withDensityᵥ ζ) =
      ((probMoment μ 2 + probMoment ν 2 : ℝ) : EReal) := by
    have heq := m2otPairCost_symQuadCost_eq hμ2 hν2 hpair; rw [hsym] at heq
    let c : ℝ := (probMoment μ 2 + probMoment ν 2) / 2
    have hadd := congrArg (· + (c : EReal)) heq
    rw [EReal.sub_add_cancel, ← EReal.coe_add] at hadd
    convert hadd.symm using 2; dsimp only [c]; ring
  exact ⟨hpair, hsym, hquad⟩

private lemma nonUniq_setup :
    IsProbabilityMeasure nonUniqMu ∧ IsProbabilityMeasure nonUniqNu ∧
      MemLp (id : E2 → E2) 2 nonUniqMu ∧ MemLp (id : E2 → E2) 2 nonUniqNu ∧
      measureMean nonUniqMu = measureMean nonUniqNu :=
  ⟨isProbabilityMeasure_nonUniqMarginals.2.2.1, isProbabilityMeasure_nonUniqMarginals.2.2.2.2.2,
    memLp_two_id_nonUniqMu_and_nonUniqNu.1, memLp_two_id_nonUniqMu_and_nonUniqNu.2,
    measureMean_nonUniqMu_and_nonUniqNu.1.trans measureMean_nonUniqMu_and_nonUniqNu.2.symm⟩

private lemma nonUniqGammas_summary :
    ((nonUniqGamma1, nonUniqGamma1.withDensityᵥ fun p : E2 × E2 ↦ p.1 + p.2) ∈
        bimartingalePairs nonUniqMu nonUniqNu ∧
      m2otPairCost symQuadCost
          (nonUniqGamma1, nonUniqGamma1.withDensityᵥ fun p : E2 × E2 ↦ p.1 + p.2) =
        ((5 / 2 : ℝ) : EReal) ∧
      m2otPairCost quadNormSqCost
          (nonUniqGamma1, nonUniqGamma1.withDensityᵥ fun p : E2 × E2 ↦ p.1 + p.2) =
        ((5 : ℝ) : EReal)) ∧
    ((nonUniqGamma2, nonUniqGamma2.withDensityᵥ fun p : E2 × E2 ↦ p.1 + p.2) ∈
        bimartingalePairs nonUniqMu nonUniqNu ∧
      m2otPairCost symQuadCost
          (nonUniqGamma2, nonUniqGamma2.withDensityᵥ fun p : E2 × E2 ↦ p.1 + p.2) =
        ((5 / 2 : ℝ) : EReal) ∧
      m2otPairCost quadNormSqCost
          (nonUniqGamma2, nonUniqGamma2.withDensityᵥ fun p : E2 × E2 ↦ p.1 + p.2) =
        ((5 : ℝ) : EReal)) := by
  have hp := isProbabilityMeasure_nonUniqMarginals
  have hm := probMoment_two_nonUniqMu_and_nonUniqNu
  have h1 := pair_bimartingale_of_half_prod hp.1 hp.2.1 hp.2.2.2.1 hp.2.2.2.2.1
    (memLp_two_id_two_dirac _ _) (memLp_two_id_two_dirac _ _)
    (memLp_two_id_two_dirac _ _) (memLp_two_id_two_dirac _ _)
    (measureMean_symm_two_dirac _) (measureMean_symm_two_dirac _)
    (measureMean_symm_two_dirac _) (measureMean_symm_two_dirac _)
  have h2 := pair_bimartingale_of_half_prod hp.1 hp.2.1 hp.2.2.2.2.1 hp.2.2.2.1
    (memLp_two_id_two_dirac _ _) (memLp_two_id_two_dirac _ _)
    (memLp_two_id_two_dirac _ _) (memLp_two_id_two_dirac _ _)
    (measureMean_symm_two_dirac _) (measureMean_symm_two_dirac _)
    (measureMean_symm_two_dirac _) (measureMean_symm_two_dirac _)
  dsimp only at h1 h2
  have h52 : ((5 / 2 + 5 / 2) / 2 : ℝ) = 5 / 2 := by norm_num
  have h5 : (5 / 2 + 5 / 2 : ℝ) = 5 := by norm_num
  rw [← nonUniqMu, ← nonUniqNu, ← nonUniqGamma1, hm.1, hm.2, h52, h5] at h1
  rw [← nonUniqMu, add_comm ((2 : ℝ≥0∞)⁻¹ • nu2), ← nonUniqNu, ← nonUniqGamma2, hm.1, hm.2,
    h52, h5] at h2
  exact ⟨h1, h2⟩

/-- Exact Zolotarev distance `Z_2(\mu, \nu) = 5/2` and minimal dominant quadratic cost
`\mathcal{C}(\mu, \nu) = 5` for `nonUniqMu` and `nonUniqNu`. -/
theorem zolotarev2Dist_and_minDomQuadCost_nonUniq :
    zolotarev2Dist nonUniqMu nonUniqNu = 5 / 2 ∧ minDomQuadCost nonUniqMu nonUniqNu = 5 := by
  obtain ⟨_, _, hlp1, hlp2, hmean⟩ := nonUniq_setup
  have hlow : 5 / 2 ≤ zolotarev2Dist nonUniqMu nonUniqNu := by
    rw [← integral_nonUniqPot_sub]
    exact integral_sub_left_le_zolotarev2Dist hasOneLipGrad_nonUniqPot
      (zolotarev2EDist_ne_top_of_measureMean_eq hlp1 hlp2 hmean)
  have hup_ereal :
      ((zolotarev2Dist nonUniqMu nonUniqNu : ℝ) : EReal) ≤ ((5 / 2 : ℝ) : EReal) := by
    rw [zolotarev2Dist_eq_iInf_m2otPairCost_symQuadCost hlp1 hlp2 hmean]
    exact (iInf₂_le _ nonUniqGammas_summary.1.1).trans_eq nonUniqGammas_summary.1.2.1
  have hZ := le_antisymm (EReal.coe_le_coe_iff.mp hup_ereal) hlow
  have hCZ := zolotarev2Dist_eq_minDomQuadCost_sub hlp1 hlp2 hmean
  have hmom := probMoment_two_nonUniqMu_and_nonUniqNu
  exact ⟨hZ, by linarith⟩

/-- Both `nonUniqGamma1` and `nonUniqGamma2` belong to `\overline{\Gamma}(\mu, \nu)` and both
induced pairs belong to `\overline{\Gamma Q}(\mu, \nu)`. -/
theorem nonUniqGamma_mem_ovGamma_and_optBimartingalePairs :
    nonUniqGamma1 ∈ ovGamma nonUniqPot nonUniqMu nonUniqNu ∧
      nonUniqGamma2 ∈ ovGamma nonUniqPot nonUniqMu nonUniqNu ∧
      (nonUniqGamma1, nonUniqGamma1.withDensityᵥ fun p : EuclideanSpace ℝ (Fin 2) ×
        EuclideanSpace ℝ (Fin 2) ↦ p.1 + p.2) ∈ optBimartingalePairs nonUniqMu nonUniqNu ∧
      (nonUniqGamma2, nonUniqGamma2.withDensityᵥ fun p : EuclideanSpace ℝ (Fin 2) ×
        EuclideanSpace ℝ (Fin 2) ↦ p.1 + p.2) ∈ optBimartingalePairs nonUniqMu nonUniqNu := by
  obtain ⟨_, _, hlp1, hlp2, hmean⟩ := nonUniq_setup
  have hZC := zolotarev2Dist_and_minDomQuadCost_nonUniq
  have hu_opt := integral_nonUniqPot_sub.trans hZC.1.symm
  have hs := nonUniqGammas_summary
  have hopt1 : (nonUniqGamma1, nonUniqGamma1.withDensityᵥ fun p : E2 × E2 ↦ p.1 + p.2) ∈
      optBimartingalePairs nonUniqMu nonUniqNu :=
    (mem_optBimartingalePairs_iff_m2otPairCost_quadNormSqCost_eq hlp1 hlp2 hmean).mpr
      ⟨hs.1.1, hs.1.2.2.trans (congrArg _ hZC.2.symm)⟩
  have hopt2 : (nonUniqGamma2, nonUniqGamma2.withDensityᵥ fun p : E2 × E2 ↦ p.1 + p.2) ∈
      optBimartingalePairs nonUniqMu nonUniqNu :=
    (mem_optBimartingalePairs_iff_m2otPairCost_quadNormSqCost_eq hlp1 hlp2 hmean).mpr
      ⟨hs.2.1, hs.2.2.2.trans (congrArg _ hZC.2.symm)⟩
  exact ⟨(ae_eq_ovZeta_of_mem_optBimartingalePairs hlp1 hlp2 hmean
      hasOneLipGrad_nonUniqPot hu_opt hopt1).2.1,
    (ae_eq_ovZeta_of_mem_optBimartingalePairs hlp1 hlp2 hmean
      hasOneLipGrad_nonUniqPot hu_opt hopt2).2.1, hopt1, hopt2⟩

/-- `nonUniqRho1`, `nonUniqRho2`, and `nonUniqRhoMid` all belong to `zolotarevProj nonUniqMu
nonUniqNu` and `minQuadCommonDominants nonUniqMu nonUniqNu`, and
`nonUniqRhoMid = (nonUniqMu.prod nonUniqNu).map (fun p ↦ p.1 + p.2)`. -/
theorem nonUniqRho_mem_zolotarevProj_and_minQuadCommonDominants :
    nonUniqRho1 ∈ zolotarevProj nonUniqMu nonUniqNu ∧
      nonUniqRho2 ∈ zolotarevProj nonUniqMu nonUniqNu ∧
      nonUniqRhoMid ∈ zolotarevProj nonUniqMu nonUniqNu ∧
      nonUniqRho1 ∈ minQuadCommonDominants nonUniqMu nonUniqNu ∧
      nonUniqRho2 ∈ minQuadCommonDominants nonUniqMu nonUniqNu ∧
      nonUniqRhoMid ∈ minQuadCommonDominants nonUniqMu nonUniqNu ∧
      nonUniqRhoMid = (nonUniqMu.prod nonUniqNu).map
        (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.1 + p.2) := by
  obtain ⟨_, _, hlp1, hlp2, hmean⟩ := nonUniq_setup
  have hp := isProbabilityMeasure_nonUniqMarginals
  have hopt := nonUniqGamma_mem_ovGamma_and_optBimartingalePairs
  have hu_opt := integral_nonUniqPot_sub.trans zolotarev2Dist_and_minDomQuadCost_nonUniq.1.symm
  have hproj : ∀ {γ : Measure (E2 × E2)}, γ ∈ ovGamma nonUniqPot nonUniqMu nonUniqNu →
      (γ, γ.withDensityᵥ fun p : E2 × E2 ↦ p.1 + p.2) ∈
        optBimartingalePairs nonUniqMu nonUniqNu →
      γ.map (fun p : E2 × E2 ↦ p.1 + p.2) ∈ zolotarevProj nonUniqMu nonUniqNu :=
    fun {γ} hγ hγ_opt ↦ by
      have hcoup := (mem_bimartingalePairs_iff.mp hγ_opt.1).1
      have _ := hcoup.isFiniteMeasure
      have h1_lp : MemLp (Prod.fst : E2 × E2 → E2) 2 γ :=
        (memLp_map_measure_iff continuous_id.aestronglyMeasurable measurable_fst.aemeasurable).mp
          (by rw [← Measure.fst, hcoup.fst_eq]; exact hlp1)
      have h2_lp : MemLp (Prod.snd : E2 × E2 → E2) 2 γ :=
        (memLp_map_measure_iff continuous_id.aestronglyMeasurable measurable_snd.aemeasurable).mp
          (by rw [← Measure.snd, hcoup.snd_eq]; exact hlp2)
      have hae := (ae_eq_vecRnDeriv_of_withDensityᵥ_eq ((h1_lp.add h2_lp).integrable one_le_two)
        rfl).trans (ae_eq_ovZeta_of_mem_optBimartingalePairs hlp1 hlp2 hmean
          hasOneLipGrad_nonUniqPot hu_opt hγ_opt).1
      have hp0 := (map_ovZeta_mem_zolotarevProj_of_mem_ovGamma hlp1 hlp2 hmean
        hasOneLipGrad_nonUniqPot hu_opt hγ).1
      rwa [← Measure.map_congr hae] at hp0
  have h1 := hproj hopt.1 hopt.2.2.1
  have h2 := hproj hopt.2.1 hopt.2.2.2
  have hmid := smul_add_smul_mem_zolotarevProj hlp1 hlp2 hmean ENNReal.inv_two_add_inv_two h1 h2
  have hdom_iff := zolotarevProj_eq_minQuadCommonDominants hlp1 hlp2 hmean
  have hmid_conv :
      nonUniqRhoMid = (nonUniqMu.prod nonUniqNu).map (fun p : E2 × E2 ↦ p.1 + p.2) := by
    have : IsProbabilityMeasure mu1 := hp.1
    have : IsProbabilityMeasure mu2 := hp.2.1
    have : IsProbabilityMeasure nu1 := hp.2.2.2.1
    have : IsProbabilityMeasure nu2 := hp.2.2.2.2.1
    have : IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • mu1 + (2 : ℝ≥0∞)⁻¹ • mu2) :=
      isProb_half_add_half hp.1 hp.2.1
    have : IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • nu1 + (2 : ℝ≥0∞)⁻¹ • nu2) :=
      isProb_half_add_half hp.2.2.2.1 hp.2.2.2.2.1
    have hadd_meas : Measurable (fun p : E2 × E2 ↦ p.1 + p.2) :=
      (continuous_fst.add continuous_snd).measurable
    ext s hs
    simp only [nonUniqRhoMid, nonUniqRho1, nonUniqRho2, nonUniqGamma1, nonUniqGamma2,
      nonUniqMu, nonUniqNu, Measure.map_apply hadd_meas hs, add_apply, smul_apply, smul_eq_mul,
      Measure.prod_add, Measure.add_prod, Measure.prod_smul_left, Measure.prod_smul_right]
    ring
  exact ⟨h1, h2, hmid, hdom_iff ▸ h1, hdom_iff ▸ h2, hdom_iff ▸ hmid, hmid_conv⟩

private lemma prod_two_dirac_preimage_add_e1_e2 (a₁ a₂ b₁ b₂ : E2) :
    (((2 : ℝ≥0∞)⁻¹ • Measure.dirac a₁ + (2 : ℝ≥0∞)⁻¹ • Measure.dirac a₂).prod
      ((2 : ℝ≥0∞)⁻¹ • Measure.dirac b₁ + (2 : ℝ≥0∞)⁻¹ • Measure.dirac b₂))
      ((fun p : E2 × E2 ↦ p.1 + p.2) ⁻¹' ({e1 + e2} : Set E2)) =
    (4 : ℝ≥0∞)⁻¹ *
      (({e1 + e2} : Set E2).indicator 1 (a₁ + b₁) + ({e1 + e2} : Set E2).indicator 1 (a₁ + b₂) +
       ({e1 + e2} : Set E2).indicator 1 (a₂ + b₁) +
         ({e1 + e2} : Set E2).indicator 1 (a₂ + b₂)) := by
  let f : E2 × E2 → E2 := fun p ↦ p.1 + p.2
  let t : Set E2 := {e1 + e2}
  have hmeas : MeasurableSet (f ⁻¹' t) :=
    (continuous_fst.add continuous_snd).measurable (measurableSet_singleton (e1 + e2))
  change (((2 : ℝ≥0∞)⁻¹ • Measure.dirac a₁ + (2 : ℝ≥0∞)⁻¹ • Measure.dirac a₂).prod
      ((2 : ℝ≥0∞)⁻¹ • Measure.dirac b₁ + (2 : ℝ≥0∞)⁻¹ • Measure.dirac b₂)) (f ⁻¹' t) =
    (4 : ℝ≥0∞)⁻¹ * (t.indicator 1 (f (a₁, b₁)) + t.indicator 1 (f (a₁, b₂)) +
      t.indicator 1 (f (a₂, b₁)) + t.indicator 1 (f (a₂, b₂)))
  simp only [Measure.add_prod, Measure.prod_add, Measure.prod_smul_left, Measure.prod_smul_right,
    Measure.dirac_prod_dirac, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hmeas]
  have hq : (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ = (4 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.mul_inv (by norm_num) (by norm_num)]; norm_num
  have hind (p : E2 × E2) : (f ⁻¹' t).indicator (1 : E2 × E2 → ℝ≥0∞) p = t.indicator 1 (f p) :=
    rfl
  simp only [hind]; rw [← hq]; ring

private lemma not_mem_add_e1_e2 (a b : ℝ) (h : a ≠ 1 ∨ b ≠ 1) :
    a • e1 + b • e2 ∉ ({e1 + e2} : Set E2) := by
  rw [Set.mem_singleton_iff]; intro heq
  rcases h with ha | hb
  · have h0 := congrArg (fun z : E2 ↦ z 0) heq
    change a * e1 0 + b * e2 0 = e1 0 + e2 0 at h0
    simp only [e1_coord, e2_coord, ↓reduceIte, zero_ne_one, mul_one, mul_zero, add_zero] at h0
    exact ha h0
  · have h1 := congrArg (fun z : E2 ↦ z 1) heq
    change a * e1 1 + b * e2 1 = e1 1 + e2 1 at h1
    simp only [e1_coord, e2_coord, ↓reduceIte, one_ne_zero, mul_one, mul_zero, zero_add] at h1
    exact hb h1

private lemma symm_axis_prod_e1_e2_eq_zero {a b : ℝ}
    (ha : (a ≠ 1 ∧ a ≠ -1) ∨ (b ≠ 1 ∧ b ≠ -1)) :
    (((2 : ℝ≥0∞)⁻¹ • Measure.dirac (-(a • e1)) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (a • e1)).prod
      ((2 : ℝ≥0∞)⁻¹ • Measure.dirac (-(b • e2)) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (b • e2)))
      ((fun p : E2 × E2 ↦ p.1 + p.2) ⁻¹' ({e1 + e2} : Set E2)) = 0 := by
  have hnn : -a ≠ 1 ∨ -b ≠ 1 :=
    ha.imp (fun h h' ↦ h.2 (by linarith)) (fun h h' ↦ h.2 (by linarith))
  have hnp : -a ≠ 1 ∨ b ≠ 1 := ha.imp (fun h h' ↦ h.2 (by linarith)) (fun h ↦ h.1)
  have hpn : a ≠ 1 ∨ -b ≠ 1 := ha.imp (fun h ↦ h.1) (fun h h' ↦ h.2 (by linarith))
  have hpp : a ≠ 1 ∨ b ≠ 1 := ha.imp (fun h ↦ h.1) (fun h ↦ h.1)
  have hm1 : -(a • e1) + -(b • e2) ∉ ({e1 + e2} : Set E2) := by
    rw [← neg_smul, ← neg_smul]; exact not_mem_add_e1_e2 (-a) (-b) hnn
  have hm2 : -(a • e1) + b • e2 ∉ ({e1 + e2} : Set E2) := by
    rw [← neg_smul]; exact not_mem_add_e1_e2 (-a) b hnp
  have hm3 : a • e1 + -(b • e2) ∉ ({e1 + e2} : Set E2) := by
    rw [← neg_smul]; exact not_mem_add_e1_e2 a (-b) hpn
  rw [prod_two_dirac_preimage_add_e1_e2, Set.indicator_of_notMem hm1,
    Set.indicator_of_notMem hm2, Set.indicator_of_notMem hm3,
    Set.indicator_of_notMem (not_mem_add_e1_e2 a b hpp)]; simp

/-- Exact separation at `{e1 + e2}`: `nonUniqRho1 {e1 + e2} = 1/8` and
`nonUniqRho2 {e1 + e2} = 0`, hence `nonUniqRho1 ≠ nonUniqRho2`. -/
theorem nonUniqRho1_ne_nonUniqRho2 :
    nonUniqRho1 ({e1 + e2} : Set (EuclideanSpace ℝ (Fin 2))) = (8 : ℝ≥0∞)⁻¹ ∧
      nonUniqRho2 ({e1 + e2} : Set (EuclideanSpace ℝ (Fin 2))) = 0 ∧
      nonUniqRho1 ≠ nonUniqRho2 := by
  have hadd_meas : Measurable (fun p : E2 × E2 ↦ p.1 + p.2) :=
    (continuous_fst.add continuous_snd).measurable
  have hs_meas : MeasurableSet ({e1 + e2} : Set E2) := measurableSet_singleton _
  have h11 : (mu1.prod nu1) ((fun p : E2 × E2 ↦ p.1 + p.2) ⁻¹' ({e1 + e2} : Set E2)) =
      (4 : ℝ≥0∞)⁻¹ := by
    have hm1 : -e1 + -e2 ∉ ({e1 + e2} : Set E2) := by
      simpa only [neg_one_smul] using not_mem_add_e1_e2 (-1) (-1) (Or.inl (by norm_num))
    have hm2 : -e1 + e2 ∉ ({e1 + e2} : Set E2) := by
      simpa only [neg_one_smul, one_smul] using not_mem_add_e1_e2 (-1) 1 (Or.inl (by norm_num))
    have hm3 : e1 + -e2 ∉ ({e1 + e2} : Set E2) := by
      simpa only [neg_one_smul, one_smul] using not_mem_add_e1_e2 1 (-1) (Or.inr (by norm_num))
    rw [mu1, nu1, prod_two_dirac_preimage_add_e1_e2, Set.indicator_of_notMem hm1,
      Set.indicator_of_notMem hm2, Set.indicator_of_notMem hm3,
      Set.indicator_of_mem (Set.mem_singleton _)]; simp
  have h22 : (mu2.prod nu2) ((fun p : E2 × E2 ↦ p.1 + p.2) ⁻¹' ({e1 + e2} : Set E2)) = 0 :=
    symm_axis_prod_e1_e2_eq_zero (Or.inl ⟨by norm_num, by norm_num⟩)
  have h12 : (mu1.prod nu2) ((fun p : E2 × E2 ↦ p.1 + p.2) ⁻¹' ({e1 + e2} : Set E2)) = 0 := by
    simpa [mu1, nu2] using
      symm_axis_prod_e1_e2_eq_zero (a := 1) (b := 2) (Or.inr ⟨by norm_num, by norm_num⟩)
  have h21 : (mu2.prod nu1) ((fun p : E2 × E2 ↦ p.1 + p.2) ⁻¹' ({e1 + e2} : Set E2)) = 0 := by
    simpa [mu2, nu1] using
      symm_axis_prod_e1_e2_eq_zero (a := 2) (b := 1) (Or.inl ⟨by norm_num, by norm_num⟩)
  have hr1 : nonUniqRho1 ({e1 + e2} : Set E2) = (8 : ℝ≥0∞)⁻¹ := by
    rw [nonUniqRho1, Measure.map_apply hadd_meas hs_meas, nonUniqGamma1,
      add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, h11, h22, mul_zero, add_zero,
      ← ENNReal.mul_inv (by norm_num) (by norm_num)]; norm_num
  have hr2 : nonUniqRho2 ({e1 + e2} : Set E2) = 0 := by
    rw [nonUniqRho2, Measure.map_apply hadd_meas hs_meas, nonUniqGamma2,
      add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, h12, h21]; norm_num
  exact ⟨hr1, hr2, fun heq ↦ by
    have h0 := congrArg (fun η : Measure E2 ↦ η ({e1 + e2} : Set E2)) heq
    rw [hr1, hr2] at h0; norm_num at h0⟩

/-- Both `zolotarevProj nonUniqMu nonUniqNu` and `minQuadCommonDominants nonUniqMu nonUniqNu` are
nontrivial (non-singleton). -/
theorem nontrivial_zolotarevProj_nonUniq :
    (zolotarevProj nonUniqMu nonUniqNu).Nontrivial ∧
      (minQuadCommonDominants nonUniqMu nonUniqNu).Nontrivial := by
  have hmem := nonUniqRho_mem_zolotarevProj_and_minQuadCommonDominants
  have hne := nonUniqRho1_ne_nonUniqRho2.2.2
  exact ⟨⟨nonUniqRho1, hmem.1, nonUniqRho2, hmem.2.1, hne⟩,
    ⟨nonUniqRho1, hmem.2.2.2.1, nonUniqRho2, hmem.2.2.2.2.1, hne⟩⟩

end NonUniquenessExample

end Papers.arxiv_2510_27451
