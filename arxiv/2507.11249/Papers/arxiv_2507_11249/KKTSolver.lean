module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruohai Guo, Jiang Zhu, Xing Jiang,
   Fengzhong Qu, "Fast and Efficient Implementation of the Maximum Likelihood Estimation for the
   Linear Regression with Gaussian Model Uncertainty", arXiv:2507.11249 (v1),
   https://arxiv.org/abs/2507.11249v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11249.KKTCaseNuZero
public import Papers.arxiv_2507_11249.KKTCaseNuNonzero

/-!
# Complete KKT Solver, Boundary-Mode Pole Analysis, and Exhaustive Dichotomy (`§§3.1–3.2`)

This module combines the `ν = 0` (`KKTCaseNuZero`) and `ν ≠ 0` / secular-equation
(`KKTCaseNuNonzero`) analyses of Ruohai Guo, Jiang Zhu, Xing Jiang, and Fengzhong Qu, *"Fast and
Efficient Implementation of the Maximum Likelihood Estimation for the Linear Regression with
Gaussian Model Uncertainty"*, `arXiv:2507.11249v1`, providing:

* Forward KKT characterization in the `ν ≠ 0` positive-denominator regime (`\label{subcasenunot0}`,
  `\label{wjwithzwi0}`–`\label{Rnufunc}`).
* Complete boundary-mode analysis at the minimal-singular-value pole `νCrit = -λ_R^2 / (2 σ_e^2)`
  when `R = N` and `ỹ_j = 0` on all minimal singular modes.
* Unconditional existence of an exact `IsGeneralKKT` solution across every parameter regime.

## Main declarations

* `Papers.arxiv_2507_11249.kkt_nu_nonzero_w_eq_dual`,
  `Papers.arxiv_2507_11249.kkt_nu_nonzero_prefix_mode`,
  `Papers.arxiv_2507_11249.kkt_nu_nonzero_characterization`: forward KKT characterization in the
  `ν ≠ 0` regime.
* `Papers.arxiv_2507_11249.dualResidualGCrit`,
  `Papers.arxiv_2507_11249.tendsto_dualResidualG_nhdsWithin_Ioi_dualResidualGCrit`,
  `Papers.arxiv_2507_11249.existsUnique_root_dualResidualG_of_dualResidualGCrit_neg`,
  `Papers.arxiv_2507_11249.boundaryCritZ`, `Papers.arxiv_2507_11249.boundaryCritW`,
  `Papers.arxiv_2507_11249.boundaryCritEta`,
  `Papers.arxiv_2507_11249.isGeneralKKT_boundaryCrit_of_dualResidualGCrit_nonneg`: boundary-mode
  critical-pole analysis when `ỹ_j = 0` on all minimal singular modes.
* `Papers.arxiv_2507_11249.exists_isGeneralKKT`: unconditional existence of a general KKT point
  for every `(lam, yTilde, σeSq, σepsSq)` with `1 ≤ M`, `0 < σeSq`, `0 < σepsSq`, `Antitone lam`,
  and `∀ j, 0 < lam j`.

## Source correspondence

* `main_SP.tex`, Subsections 3.1–3.2 (`\label{subcasenu0}`,
  `\label{wjwithzwi0}`–`\label{Rnufunc}`, lines 644–652):
  `kkt_nu_nonzero_w_eq_dual`, `kkt_nu_nonzero_prefix_mode`, `kkt_nu_nonzero_characterization`,
  `exists_isGeneralKKT`.

## Formalization Notes

See `README.md#formalization-notes` for boundary refinements when `ỹ_j = 0` on singular modes
and for the critical-pole KKT branch at `ν* = -λ_R^2 / (2 σ_e^2)` when `R = N`, `ỹ_j = 0` on all
minimal singular modes, and `0 ≤ dualResidualGCrit`.
-/

public section

namespace Papers.arxiv_2507_11249

open scoped BigOperators Topology

/-! ### 1. Forward KKT Characterization in the `ν ≠ 0` Regime (`§3.2`) -/

/-- Intermediate primal-in-terms-of-dual expression for `w_j` when `w_j > 0`
(`main_SP.tex`, Eq. `\label{wjwithzwi0}`). -/
theorem kkt_nu_nonzero_w_eq_dual {M N R : ℕ} {hRM : R ≤ M} {hRN : R ≤ N}
    {lam : Fin R → ℝ} {yTilde : Fin M → ℝ} {σeSq : ℝ}
    {w : Fin N → ℝ} {z ν : ℝ} {η : Fin N → ℝ} {j : Fin R}
    (hz : 0 ≤ z) (hw : 0 < w (Fin.castLE hRN j)) (hlam : 0 ≤ lam j)
    (hdenom : lam j ^ 2 + 2 * ν * σeSq - 2 * η (Fin.castLE hRN j) ≠ 0)
    (hgradw :
      (1 / 2 : ℝ) * lam j ^ 2 -
        (1 / 2 : ℝ) * |yTilde (Fin.castLE hRM j)| * lam j *
          Real.sqrt z / Real.sqrt (w (Fin.castLE hRN j)) +
        ν * σeSq - η (Fin.castLE hRN j) = 0) :
    0 < lam j ^ 2 + 2 * ν * σeSq - 2 * η (Fin.castLE hRN j) ∧
      w (Fin.castLE hRN j) =
        yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 * z /
          (lam j ^ 2 + 2 * ν * σeSq - 2 * η (Fin.castLE hRN j)) ^ 2 := by
  have hsqrtw_pos : 0 < Real.sqrt (w (Fin.castLE hRN j)) := Real.sqrt_pos.mpr hw
  have hrel :
      (lam j ^ 2 + 2 * ν * σeSq - 2 * η (Fin.castLE hRN j)) *
          Real.sqrt (w (Fin.castLE hRN j)) =
        |yTilde (Fin.castLE hRM j)| * lam j * Real.sqrt z := by
    have hmul := congrArg (· * (2 * Real.sqrt (w (Fin.castLE hRN j)))) hgradw
    field_simp [hsqrtw_pos.ne'] at hmul
    linarith
  have hrhs_nonneg : 0 ≤ |yTilde (Fin.castLE hRM j)| * lam j * Real.sqrt z :=
    mul_nonneg (mul_nonneg (abs_nonneg _) hlam) (Real.sqrt_nonneg z)
  have hd_nonneg : 0 ≤ lam j ^ 2 + 2 * ν * σeSq - 2 * η (Fin.castLE hRN j) :=
    nonneg_of_mul_nonneg_left (hrel ▸ hrhs_nonneg) hsqrtw_pos
  have hd_pos : 0 < lam j ^ 2 + 2 * ν * σeSq - 2 * η (Fin.castLE hRN j) :=
    lt_of_le_of_ne hd_nonneg hdenom.symm
  refine ⟨hd_pos, ?_⟩
  have hsq := congrArg (· ^ 2) hrel
  rw [mul_pow, Real.sq_sqrt hw.le, mul_pow, mul_pow, sq_abs, Real.sq_sqrt hz] at hsq
  exact eq_div_of_mul_eq (pow_ne_zero 2 hdenom) (by linarith)

/-- Mode-by-mode KKT characterization for `j < R` whenever `0 < λ_j^2 + 2 ν σ_e^2`
(`main_SP.tex`, Eqs. `\label{etaj0wi0}`). -/
theorem kkt_nu_nonzero_prefix_mode {M N R : ℕ} {hRM : R ≤ M} {hRN : R ≤ N}
    {lam : Fin R → ℝ} {yTilde : Fin M → ℝ} {σeSq σepsSq : ℝ}
    {w : Fin N → ℝ} {z ν : ℝ} {η : Fin N → ℝ}
    (hlam : ∀ j : Fin R, 0 < lam j)
    (hKKT : IsGeneralKKT hRM hRN lam yTilde σeSq σepsSq w z ν η)
    {j : Fin R} (hdenomj : 0 < lam j ^ 2 + 2 * ν * σeSq) :
    ((yTilde (Fin.castLE hRM j) ≠ 0 →
        0 < w (Fin.castLE hRN j) ∧ η (Fin.castLE hRN j) = 0) ∧
      (yTilde (Fin.castLE hRM j) = 0 →
        w (Fin.castLE hRN j) = 0 ∧
          η (Fin.castLE hRN j) = (1 / 2 : ℝ) * lam j ^ 2 + ν * σeSq)) ∧
      w (Fin.castLE hRN j) =
        z * (yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 / (lam j ^ 2 + 2 * ν * σeSq) ^ 2) ∧
      η (Fin.castLE hRN j) = dualEta hRM lam yTilde σeSq ν (Fin.castLE hRN j) := by
  rw [isGeneralKKT_def] at hKKT
  rcases hKKT with ⟨hfeas, _, hcomp, hmode, _, _⟩
  have hz : 0 < z := (isLiftedFeasible_iff _ _ _ _).mp hfeas |>.1
  have hsqrtz_pos : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz
  have hlj : 0 < lam j := hlam j
  rcases hmode j with ⟨hw_pos, hgrad⟩ | ⟨hw_zero, hy_zero, hgrad⟩
  · have hη_zero : η (Fin.castLE hRN j) = 0 :=
      (mul_eq_zero.mp (hcomp (Fin.castLE hRN j))).resolve_right hw_pos.ne'
    have hsqrtw_pos : 0 < Real.sqrt (w (Fin.castLE hRN j)) := Real.sqrt_pos.mpr hw_pos
    have hrel :
        (lam j ^ 2 + 2 * ν * σeSq) * Real.sqrt (w (Fin.castLE hRN j)) =
          |yTilde (Fin.castLE hRM j)| * lam j * Real.sqrt z := by
      have hmul := congrArg (· * (2 * Real.sqrt (w (Fin.castLE hRN j)))) hgrad
      rw [hη_zero, sub_zero] at hmul
      field_simp [hsqrtw_pos.ne'] at hmul
      linarith
    have hy_ne : yTilde (Fin.castLE hRM j) ≠ 0 := by
      intro hy0
      rw [hy0, abs_zero, zero_mul, zero_mul] at hrel
      exact (mul_pos hdenomj hsqrtw_pos).ne' hrel
    have hw_eq :
        w (Fin.castLE hRN j) =
          z * (yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 / (lam j ^ 2 + 2 * ν * σeSq) ^ 2) := by
      have hsq := congrArg (· ^ 2) hrel
      rw [mul_pow, Real.sq_sqrt hw_pos.le, mul_pow, mul_pow, sq_abs, Real.sq_sqrt hz.le] at hsq
      field_simp [hdenomj.ne']
      linarith
    refine ⟨⟨fun _ ↦ ⟨hw_pos, hη_zero⟩, fun h ↦ absurd h hy_ne⟩, hw_eq, ?_⟩
    simp [dualEta_castLE, hy_ne, hη_zero]
  · have hη_val : η (Fin.castLE hRN j) = (1 / 2 : ℝ) * lam j ^ 2 + ν * σeSq := by linarith
    refine ⟨⟨fun h ↦ absurd hy_zero h, fun _ ↦ ⟨hw_zero, hη_val⟩⟩, ?_, ?_⟩
    · simp [hy_zero, hw_zero]
    · simp [dualEta_castLE, hy_zero, hη_val]

/-- Forward KKT characterization when `ν ≠ 0` and all singular modes lie strictly above the poles
(`0 < λ_j^2 + 2 ν σ_e^2` for all `j : Fin R`): necessarily `z = dualZ`, `w = dualW`, `η = dualEta`,
and `dualResidualG ... ν = 0` (`main_SP.tex`, Eqs. `\label{zwnu}`–`\label{Rnufunc}`). -/
theorem kkt_nu_nonzero_characterization {M N R : ℕ} {hRM : R ≤ M} {hRN : R ≤ N}
    {lam : Fin R → ℝ} {yTilde : Fin M → ℝ} {σeSq σepsSq : ℝ}
    {w : Fin N → ℝ} {z ν : ℝ} {η : Fin N → ℝ}
    (hσe : 0 < σeSq) (hσeps : 0 < σepsSq) (hlam : ∀ j : Fin R, 0 < lam j)
    (hν : ν ≠ 0) (hdenom : ∀ j : Fin R, 0 < lam j ^ 2 + 2 * ν * σeSq)
    (hKKT : IsGeneralKKT hRM hRN lam yTilde σeSq σepsSq w z ν η) :
    z = dualZ hRM lam yTilde σeSq σepsSq ν ∧
      w = dualW hRM lam yTilde σeSq σepsSq ν ∧
      η = dualEta hRM lam yTilde σeSq ν ∧
      dualResidualG hRM lam yTilde σeSq σepsSq ν = 0 := by
  have hmode := fun j ↦ kkt_nu_nonzero_prefix_mode hlam hKKT (hdenom j)
  have htail_w : ∀ i : Fin N, R ≤ (i : ℕ) → w i = 0 :=
    fun i hi ↦ w_tail_eq_zero_of_nu_ne_zero hσe hKKT hν hi
  have htail_η : ∀ i : Fin N, R ≤ (i : ℕ) → η i = ν * σeSq :=
    fun i hi ↦ (eta_tail_eq hKKT hi).1
  rw [isGeneralKKT_def] at hKKT
  rcases hKKT with ⟨hfeas, _, _, _, _, hgradz⟩
  rw [isLiftedFeasible_iff] at hfeas
  rcases hfeas with ⟨hz, _, hsum1⟩
  have hsqrtz_pos : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz
  have hden_pos :
      0 < (∑ j : Fin R, σeSq * yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 /
          (lam j ^ 2 + 2 * ν * σeSq) ^ 2) + σepsSq := by
    have hs : 0 ≤ ∑ j : Fin R, σeSq * yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 /
        (lam j ^ 2 + 2 * ν * σeSq) ^ 2 := Finset.sum_nonneg fun j _ ↦ by positivity
    linarith
  have hz_eq : z = dualZ hRM lam yTilde σeSq σepsSq ν := by
    rw [sum_fin_eq_sum_prefix_add_tail hRN] at hsum1
    have htail_sum :
        ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ R ≤ (i : ℕ)), σeSq * w i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [htail_w i (Finset.mem_filter.mp hi).2, mul_zero]
    have hpref_sum :
        ∑ j : Fin R, σeSq * w (Fin.castLE hRN j) =
          (∑ j : Fin R, σeSq * yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 /
            (lam j ^ 2 + 2 * ν * σeSq) ^ 2) * z := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [(hmode j).2.1]
      ring
    rw [hpref_sum, htail_sum, add_zero, ← add_mul] at hsum1
    rw [dualZ_def]
    exact eq_one_div_of_mul_eq_one_right hsum1
  have hw_eq : w = dualW hRM lam yTilde σeSq σepsSq ν := by
    funext i
    by_cases hi : (i : ℕ) < R
    · have hwj := (hmode ⟨i.1, hi⟩).2.1
      rw [dualW_def]
      simp only [hi, ↓reduceDIte]
      simpa [hz_eq] using hwj
    · rw [htail_w i (not_lt.mp hi), dualW_of_ge hRM lam yTilde σeSq σepsSq ν (not_lt.mp hi)]
  have hη_eq : η = dualEta hRM lam yTilde σeSq ν := by
    funext i
    by_cases hi : (i : ℕ) < R
    · exact (hmode ⟨i.1, hi⟩).2.2
    · rw [htail_η i (not_lt.mp hi), dualEta_of_ge hRM lam yTilde σeSq ν (not_lt.mp hi)]
  have hroot : dualResidualG hRM lam yTilde σeSq σepsSq ν = 0 := by
    have hsum_diff :
        (∑ j : Fin R, (1 / 2 : ℝ) * yTilde (Fin.castLE hRM j) ^ 2) -
            (∑ j : Fin R, (1 / 2 : ℝ) * |yTilde (Fin.castLE hRM j)| * lam j *
              Real.sqrt (w (Fin.castLE hRN j)) / Real.sqrt z) =
          ∑ j : Fin R, yTilde (Fin.castLE hRM j) ^ 2 * ν * σeSq / (lam j ^ 2 + 2 * ν * σeSq) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hd : 0 < lam j ^ 2 + 2 * ν * σeSq := hdenom j
      have hlj : 0 < lam j := hlam j
      have hsqrtw :
          Real.sqrt (w (Fin.castLE hRN j)) =
            Real.sqrt z * (|yTilde (Fin.castLE hRM j)| * lam j / (lam j ^ 2 + 2 * ν * σeSq)) := by
        rw [(hmode j).2.1]
        have hsq :
            z * (yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 / (lam j ^ 2 + 2 * ν * σeSq) ^ 2) =
              (Real.sqrt z *
                (|yTilde (Fin.castLE hRM j)| * lam j / (lam j ^ 2 + 2 * ν * σeSq))) ^ 2 := by
          rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hz.le, sq_abs]
        rw [hsq, Real.sqrt_sq]
        exact mul_nonneg hsqrtz_pos.le (div_nonneg (mul_nonneg (abs_nonneg _) hlj.le) hd.le)
      rw [hsqrtw]
      have hterm :
          (1 / 2 : ℝ) * |yTilde (Fin.castLE hRM j)| * lam j *
              (Real.sqrt z *
                (|yTilde (Fin.castLE hRM j)| * lam j / (lam j ^ 2 + 2 * ν * σeSq))) /
              Real.sqrt z =
            (1 / 2 : ℝ) * yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 /
              (lam j ^ 2 + 2 * ν * σeSq) := by
        field_simp [hsqrtz_pos.ne', hd.ne']
        rw [sq_abs]
      rw [hterm]
      field_simp [hd.ne']
      ring
    have hz_inv :
        (1 / 2 : ℝ) * (M : ℝ) / z =
          ((M : ℝ) / 2) *
            ((∑ j : Fin R, σeSq * yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 /
                (lam j ^ 2 + 2 * ν * σeSq) ^ 2) + σepsSq) := by
      rw [hz_eq, dualZ_def, div_div_eq_mul_div, div_one]
      ring
    rw [dualResidualG_def]
    linarith [hgradz, hsum_diff, hz_inv]
  exact ⟨hz_eq, hw_eq, hη_eq, hroot⟩

/-! ### 2. Complete Boundary-Mode Analysis at the Minimal Singular Value Pole (`§3.2`) -/

/-- Truncated secular limit `g(νCrit⁺)` at `νCrit = -λ_R^2 / (2 σ_e^2)`, summing only over strictly
larger singular values `{j : Fin R | λ_R < λ_j}` (matching `g(ν)` as `ν → νCrit⁺` whenever
`ỹ_j = 0` on all minimal singular modes `λ_j = λ_R`). -/
noncomputable def dualResidualGCrit {M R : ℕ} (hRM : R ≤ M) (hR : 0 < R)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (σeSq σepsSq : ℝ) : ℝ :=
  let lamMin := lam ⟨R - 1, Nat.sub_lt hR Nat.zero_lt_one⟩
  let νCrit := -lamMin ^ 2 / (2 * σeSq)
  (∑ j ∈ Finset.univ.filter (fun j : Fin R ↦ lamMin < lam j),
      yTilde (Fin.castLE hRM j) ^ 2 * νCrit * σeSq / (lam j ^ 2 + 2 * νCrit * σeSq)) +
    (1 / 2 : ℝ) * tailNormSq R yTilde -
    ((M : ℝ) / 2) *
      ((∑ j ∈ Finset.univ.filter (fun j : Fin R ↦ lamMin < lam j),
          σeSq * yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 /
            (lam j ^ 2 + 2 * νCrit * σeSq) ^ 2) + σepsSq) +
    νCrit * σepsSq

theorem dualResidualGCrit_def {M R : ℕ} (hRM : R ≤ M) (hR : 0 < R)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (σeSq σepsSq : ℝ) :
    dualResidualGCrit hRM hR lam yTilde σeSq σepsSq =
      let lamMin := lam ⟨R - 1, Nat.sub_lt hR Nat.zero_lt_one⟩
      let νCrit := -lamMin ^ 2 / (2 * σeSq)
      (∑ j ∈ Finset.univ.filter (fun j : Fin R ↦ lamMin < lam j),
          yTilde (Fin.castLE hRM j) ^ 2 * νCrit * σeSq / (lam j ^ 2 + 2 * νCrit * σeSq)) +
        (1 / 2 : ℝ) * tailNormSq R yTilde -
        ((M : ℝ) / 2) *
          ((∑ j ∈ Finset.univ.filter (fun j : Fin R ↦ lamMin < lam j),
              σeSq * yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 /
                (lam j ^ 2 + 2 * νCrit * σeSq) ^ 2) + σepsSq) +
        νCrit * σepsSq := by rfl

/-- When `ỹ_j = 0` for every minimal singular mode (`lam j = lamMin`), `g(ν)` extends continuously
to `νCrit = -λ_R^2 / (2 σ_e^2)` with right-hand limit `dualResidualGCrit`. -/
theorem tendsto_dualResidualG_nhdsWithin_Ioi_dualResidualGCrit {M R : ℕ} (hRM : R ≤ M) (hR : 0 < R)
    {lam : Fin R → ℝ} {yTilde : Fin M → ℝ} {σeSq : ℝ} (σepsSq : ℝ)
    (hσe : 0 < σeSq) (hanti : Antitone lam) (hlam : ∀ j : Fin R, 0 < lam j)
    (hyMin : ∀ j : Fin R, lam j = lam ⟨R - 1, Nat.sub_lt hR Nat.zero_lt_one⟩ →
      yTilde (Fin.castLE hRM j) = 0) :
    Filter.Tendsto (dualResidualG hRM lam yTilde σeSq σepsSq)
      (𝓝[>] (-lam ⟨R - 1, Nat.sub_lt hR Nat.zero_lt_one⟩ ^ 2 / (2 * σeSq)))
      (𝓝 (dualResidualGCrit hRM hR lam yTilde σeSq σepsSq)) := by
  let lamMin := lam ⟨R - 1, Nat.sub_lt hR Nat.zero_lt_one⟩
  let νCrit := -lamMin ^ 2 / (2 * σeSq)
  let S : Finset (Fin R) := Finset.univ.filter (fun j : Fin R ↦ lamMin < lam j)
  let gTrunc : ℝ → ℝ := fun ν ↦
    (∑ j ∈ S, yTilde (Fin.castLE hRM j) ^ 2 * ν * σeSq / (lam j ^ 2 + 2 * ν * σeSq)) +
      (1 / 2 : ℝ) * tailNormSq R yTilde -
      ((M : ℝ) / 2) *
        ((∑ j ∈ S, σeSq * yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 /
            (lam j ^ 2 + 2 * ν * σeSq) ^ 2) + σepsSq) +
      ν * σepsSq
  have heq : dualResidualG hRM lam yTilde σeSq σepsSq = gTrunc := by
    funext ν
    rw [dualResidualG_def]
    have hzero_off : ∀ j : Fin R, j ∉ S → yTilde (Fin.castLE hRM j) = 0 := by
      intro j hj
      have hj_le : j ≤ ⟨R - 1, Nat.sub_lt hR Nat.zero_lt_one⟩ := by
        change (j : ℕ) ≤ R - 1
        omega
      have hge : lamMin ≤ lam j := hanti hj_le
      have hnotlt : ¬ lamMin < lam j := by
        simpa [S] using hj
      exact hyMin j (le_antisymm (not_lt.mp hnotlt) hge)
    have hs1 :
        ∑ j : Fin R, yTilde (Fin.castLE hRM j) ^ 2 * ν * σeSq / (lam j ^ 2 + 2 * ν * σeSq) =
          ∑ j ∈ S, yTilde (Fin.castLE hRM j) ^ 2 * ν * σeSq / (lam j ^ 2 + 2 * ν * σeSq) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ ?_
      rw [hzero_off j hj]
      simp
    have hs2 :
        ∑ j : Fin R, σeSq * yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 /
            (lam j ^ 2 + 2 * ν * σeSq) ^ 2 =
          ∑ j ∈ S, σeSq * yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 /
            (lam j ^ 2 + 2 * ν * σeSq) ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ ?_
      rw [hzero_off j hj]
      simp
    dsimp only [gTrunc]
    rw [hs1, hs2]
  have hden_crit : ∀ j ∈ S, lam j ^ 2 + 2 * νCrit * σeSq ≠ 0 := by
    intro j hj
    have hlt : lamMin < lam j := (Finset.mem_filter.mp hj).2
    have hlamMin_pos : 0 < lamMin := hlam ⟨R - 1, Nat.sub_lt hR Nat.zero_lt_one⟩
    have hsq : lamMin ^ 2 < lam j ^ 2 :=
      sq_lt_sq' (by linarith [hlam j, hlamMin_pos]) hlt
    have h2ν : 2 * νCrit * σeSq = -lamMin ^ 2 := by
      dsimp only [νCrit]
      field_simp [hσe.ne']
    linarith
  have hcont_at : ContinuousAt gTrunc νCrit := by
    have hcont_sum : ∀ (f : Fin R → ℝ → ℝ),
        (∀ j ∈ S, ContinuousAt (f j) νCrit) →
        ContinuousAt (fun ν ↦ ∑ j ∈ S, f j ν) νCrit := by
      intro f hf
      have hgen : ∀ (T : Finset (Fin R)),
          (∀ j ∈ T, ContinuousAt (f j) νCrit) →
          ContinuousAt (fun ν ↦ ∑ j ∈ T, f j ν) νCrit := by
        intro T
        refine Finset.induction_on T ?_ ?_
        · intro _
          simpa using (continuousAt_const (y := (0 : ℝ)))
        · intro a s ha ih hsub
          have hsum : (fun ν ↦ ∑ j ∈ insert a s, f j ν) = fun ν ↦ f a ν + ∑ j ∈ s, f j ν := by
            funext ν
            exact Finset.sum_insert ha
          rw [hsum]
          exact (hsub a (Finset.mem_insert_self a s)).add
            (ih fun j hj ↦ hsub j (Finset.mem_insert_of_mem hj))
      exact hgen S hf
    have hc1 : ContinuousAt
        (fun ν ↦ ∑ j ∈ S, yTilde (Fin.castLE hRM j) ^ 2 * ν * σeSq / (lam j ^ 2 + 2 * ν * σeSq))
        νCrit := by
      refine hcont_sum _ fun j hj ↦ ?_
      exact ContinuousAt.div (by fun_prop) (by fun_prop) (hden_crit j hj)
    have hc2 : ContinuousAt
        (fun ν ↦ ∑ j ∈ S, σeSq * yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 /
          (lam j ^ 2 + 2 * ν * σeSq) ^ 2) νCrit := by
      refine hcont_sum _ fun j hj ↦ ?_
      exact ContinuousAt.div continuousAt_const (by fun_prop) (pow_ne_zero 2 (hden_crit j hj))
    exact (((hc1.add continuousAt_const).sub
      (continuousAt_const.mul (hc2.add continuousAt_const))).add (by fun_prop))
  rw [heq]
  have hval : gTrunc νCrit = dualResidualGCrit hRM hR lam yTilde σeSq σepsSq := by
    rw [dualResidualGCrit_def]
  rw [← hval]
  exact hcont_at.tendsto.mono_left nhdsWithin_le_nhds

/-- If `ỹ_j = 0` on all minimal singular modes and `dualResidualGCrit < 0`, then `g(ν)` still
takes strictly negative values above `νCrit`, so a unique interior root `ν* ∈ (νCrit, M / 2]`
exists. -/
theorem existsUnique_root_dualResidualG_of_dualResidualGCrit_neg {M R : ℕ} (hRM : R ≤ M)
    (hR : 0 < R) {lam : Fin R → ℝ} {yTilde : Fin M → ℝ} {σeSq σepsSq : ℝ}
    (hσe : 0 < σeSq) (hσeps : 0 < σepsSq) (hanti : Antitone lam)
    (hlam : ∀ j : Fin R, 0 < lam j)
    (hyMin : ∀ j : Fin R, lam j = lam ⟨R - 1, Nat.sub_lt hR Nat.zero_lt_one⟩ →
      yTilde (Fin.castLE hRM j) = 0)
    (hcrit_neg : dualResidualGCrit hRM hR lam yTilde σeSq σepsSq < 0) :
    let νCrit := -lam ⟨R - 1, Nat.sub_lt hR Nat.zero_lt_one⟩ ^ 2 / (2 * σeSq)
    ∃! ν : ℝ, ν ∈ Set.Ioc νCrit ((M : ℝ) / 2) ∧ dualResidualG hRM lam yTilde σeSq σepsSq ν = 0 := by
  intro νCrit
  have htend :=
    tendsto_dualResidualG_nhdsWithin_Ioi_dualResidualGCrit hRM hR σepsSq hσe hanti hlam hyMin
  have hev : ∀ᶠ ν in 𝓝[>] νCrit, dualResidualG hRM lam yTilde σeSq σepsSq ν < 0 :=
    htend.eventually (Iio_mem_nhds hcrit_neg)
  have hev_gt : ∀ᶠ ν in 𝓝[>] νCrit, νCrit < ν := self_mem_nhdsWithin
  obtain ⟨ν₁, hν₁_gt, hν₁_neg⟩ := (hev_gt.and hev).exists
  exact existsUnique_root_dualResidualG_Ioc_of_exists_le_zero hRM hR hσe hσeps hanti hlam
    ⟨ν₁, hν₁_gt, hν₁_neg.le⟩

/-- Critical-pole `z*` value when `R = N`, `ỹ_j = 0` on all minimal singular modes, and
`0 ≤ dualResidualGCrit` (`ν* = -λ_R^2 / (2 σ_e^2)`). -/
noncomputable def boundaryCritZ {M R : ℕ} (hRM : R ≤ M) (hR : 0 < R)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (σeSq σepsSq : ℝ) : ℝ :=
  let lamMin := lam ⟨R - 1, Nat.sub_lt hR Nat.zero_lt_one⟩
  let νCrit := -lamMin ^ 2 / (2 * σeSq)
  (M : ℝ) /
    (2 * (∑ j ∈ Finset.univ.filter (fun j : Fin R ↦ lamMin < lam j),
        yTilde (Fin.castLE hRM j) ^ 2 * νCrit * σeSq / (lam j ^ 2 + 2 * νCrit * σeSq)) +
      tailNormSq R yTilde + 2 * νCrit * σepsSq)

theorem boundaryCritZ_def {M R : ℕ} (hRM : R ≤ M) (hR : 0 < R)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (σeSq σepsSq : ℝ) :
    boundaryCritZ hRM hR lam yTilde σeSq σepsSq =
      let lamMin := lam ⟨R - 1, Nat.sub_lt hR Nat.zero_lt_one⟩
      let νCrit := -lamMin ^ 2 / (2 * σeSq)
      (M : ℝ) /
        (2 * (∑ j ∈ Finset.univ.filter (fun j : Fin R ↦ lamMin < lam j),
            yTilde (Fin.castLE hRM j) ^ 2 * νCrit * σeSq / (lam j ^ 2 + 2 * νCrit * σeSq)) +
          tailNormSq R yTilde + 2 * νCrit * σepsSq) := by rfl

/-- Critical-pole primal vector `w*` when `R = N`, `ỹ_j = 0` on all minimal singular modes, and
`0 ≤ dualResidualGCrit`: active modes `λ_j > λ_R` follow Eq. `\label{wnu}` with `z = boundaryCritZ`,
the minimal mode `R - 1` absorbs the nonnegative slack `rem`, and other minimal modes are `0`. -/
noncomputable def boundaryCritW {M N R : ℕ} (hRM : R ≤ M) (hR : 0 < R)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (σeSq σepsSq : ℝ) (i : Fin N) : ℝ :=
  let lamMin := lam ⟨R - 1, Nat.sub_lt hR Nat.zero_lt_one⟩
  let νCrit := -lamMin ^ 2 / (2 * σeSq)
  let zStar := boundaryCritZ hRM hR lam yTilde σeSq σepsSq
  if hi : (i : ℕ) < R then
    let j : Fin R := ⟨i.1, hi⟩
    if lamMin < lam j then
      zStar * (yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 / (lam j ^ 2 + 2 * νCrit * σeSq) ^ 2)
    else if i.1 = R - 1 then
      (1 -
          ((∑ k ∈ Finset.univ.filter (fun k : Fin R ↦ lamMin < lam k),
              σeSq * yTilde (Fin.castLE hRM k) ^ 2 * lam k ^ 2 /
                (lam k ^ 2 + 2 * νCrit * σeSq) ^ 2) + σepsSq) * zStar) / σeSq
    else 0
  else 0

theorem boundaryCritW_def {M N R : ℕ} (hRM : R ≤ M) (hR : 0 < R)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (σeSq σepsSq : ℝ) (i : Fin N) :
    boundaryCritW hRM hR lam yTilde σeSq σepsSq i =
      let lamMin := lam ⟨R - 1, Nat.sub_lt hR Nat.zero_lt_one⟩
      let νCrit := -lamMin ^ 2 / (2 * σeSq)
      let zStar := boundaryCritZ hRM hR lam yTilde σeSq σepsSq
      if hi : (i : ℕ) < R then
        let j : Fin R := ⟨i.1, hi⟩
        if lamMin < lam j then
          zStar * (yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 / (lam j ^ 2 + 2 * νCrit * σeSq) ^ 2)
        else if i.1 = R - 1 then
          (1 -
              ((∑ k ∈ Finset.univ.filter (fun k : Fin R ↦ lamMin < lam k),
                  σeSq * yTilde (Fin.castLE hRM k) ^ 2 * lam k ^ 2 /
                    (lam k ^ 2 + 2 * νCrit * σeSq) ^ 2) + σepsSq) * zStar) / σeSq
        else 0
      else 0 := by rfl

theorem boundaryCritW_castLE {M N R : ℕ} (hRM : R ≤ M) (hRN : R ≤ N) (hR : 0 < R)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (σeSq σepsSq : ℝ) (j : Fin R) :
    boundaryCritW hRM hR lam yTilde σeSq σepsSq (Fin.castLE hRN j) =
      let lamMin := lam ⟨R - 1, Nat.sub_lt hR Nat.zero_lt_one⟩
      let νCrit := -lamMin ^ 2 / (2 * σeSq)
      let zStar := boundaryCritZ hRM hR lam yTilde σeSq σepsSq
      if lamMin < lam j then
        zStar * (yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 / (lam j ^ 2 + 2 * νCrit * σeSq) ^ 2)
      else if (j : ℕ) = R - 1 then
        (1 -
            ((∑ k ∈ Finset.univ.filter (fun k : Fin R ↦ lamMin < lam k),
                σeSq * yTilde (Fin.castLE hRM k) ^ 2 * lam k ^ 2 /
                  (lam k ^ 2 + 2 * νCrit * σeSq) ^ 2) + σepsSq) * zStar) / σeSq
      else 0 := by
  rw [boundaryCritW_def]
  simp only [Fin.val_castLE, j.2, ↓reduceDIte, Fin.eta]

/-- Critical-pole dual multiplier vector `η*` at `νCrit = -λ_R^2 / (2 σ_e^2)`. -/
noncomputable def boundaryCritEta {M N R : ℕ} (hRM : R ≤ M) (hR : 0 < R)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (σeSq : ℝ) (i : Fin N) : ℝ :=
  let lamMin := lam ⟨R - 1, Nat.sub_lt hR Nat.zero_lt_one⟩
  let νCrit := -lamMin ^ 2 / (2 * σeSq)
  if hi : (i : ℕ) < R then
    let j : Fin R := ⟨i.1, hi⟩
    if lamMin < lam j ∧ yTilde (Fin.castLE hRM j) = 0 then
      (1 / 2 : ℝ) * lam j ^ 2 + νCrit * σeSq
    else 0
  else
    0

theorem boundaryCritEta_def {M N R : ℕ} (hRM : R ≤ M) (hR : 0 < R)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (σeSq : ℝ) (i : Fin N) :
    boundaryCritEta hRM hR lam yTilde σeSq i =
      let lamMin := lam ⟨R - 1, Nat.sub_lt hR Nat.zero_lt_one⟩
      let νCrit := -lamMin ^ 2 / (2 * σeSq)
      if hi : (i : ℕ) < R then
        let j : Fin R := ⟨i.1, hi⟩
        if lamMin < lam j ∧ yTilde (Fin.castLE hRM j) = 0 then
          (1 / 2 : ℝ) * lam j ^ 2 + νCrit * σeSq
        else 0
      else
        0 := by rfl

theorem boundaryCritEta_castLE {M N R : ℕ} (hRM : R ≤ M) (hRN : R ≤ N) (hR : 0 < R)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (σeSq : ℝ) (j : Fin R) :
    boundaryCritEta hRM hR lam yTilde σeSq (Fin.castLE hRN j) =
      let lamMin := lam ⟨R - 1, Nat.sub_lt hR Nat.zero_lt_one⟩
      let νCrit := -lamMin ^ 2 / (2 * σeSq)
      if lamMin < lam j ∧ yTilde (Fin.castLE hRM j) = 0 then
        (1 / 2 : ℝ) * lam j ^ 2 + νCrit * σeSq
      else 0 := by
  rw [boundaryCritEta_def]
  simp only [Fin.val_castLE, j.2, ↓reduceDIte, Fin.eta]

/-- Complete boundary-mode KKT construction at the pole `νCrit = -λ_R^2 / (2 σ_e^2)`: when `R = N`,
`ỹ_j = 0` on all minimal singular modes, and `0 ≤ dualResidualGCrit`, the pair
`(boundaryCritW, boundaryCritZ)` with multipliers `(νCrit, boundaryCritEta)` is an exact
`IsGeneralKKT` solution. -/
theorem isGeneralKKT_boundaryCrit_of_dualResidualGCrit_nonneg {M N R : ℕ}
    (hRM : R ≤ M) (hRN : R ≤ N) (hR : 0 < R)
    {lam : Fin R → ℝ} {yTilde : Fin M → ℝ} {σeSq σepsSq : ℝ}
    (hRN_eq : R = N) (hM : 1 ≤ M) (hσe : 0 < σeSq) (hσeps : 0 < σepsSq)
    (hanti : Antitone lam) (hlam : ∀ j : Fin R, 0 < lam j)
    (hyMin : ∀ j : Fin R, lam j = lam ⟨R - 1, Nat.sub_lt hR Nat.zero_lt_one⟩ →
      yTilde (Fin.castLE hRM j) = 0)
    (hcrit : 0 ≤ dualResidualGCrit hRM hR lam yTilde σeSq σepsSq) :
    let lamMin := lam ⟨R - 1, Nat.sub_lt hR Nat.zero_lt_one⟩
    let νCrit := -lamMin ^ 2 / (2 * σeSq)
    IsGeneralKKT hRM hRN lam yTilde σeSq σepsSq
      (boundaryCritW hRM hR lam yTilde σeSq σepsSq)
      (boundaryCritZ hRM hR lam yTilde σeSq σepsSq)
      νCrit
      (boundaryCritEta hRM hR lam yTilde σeSq) := by
  intro lamMin νCrit
  let S : Finset (Fin R) := Finset.univ.filter (fun j : Fin R ↦ lamMin < lam j)
  let A : ℝ :=
    (∑ j ∈ S, yTilde (Fin.castLE hRM j) ^ 2 * νCrit * σeSq / (lam j ^ 2 + 2 * νCrit * σeSq)) +
      (1 / 2 : ℝ) * tailNormSq R yTilde + νCrit * σepsSq
  let C : ℝ :=
    (∑ j ∈ S, σeSq * yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 /
      (lam j ^ 2 + 2 * νCrit * σeSq) ^ 2) + σepsSq
  set zStar := boundaryCritZ hRM hR lam yTilde σeSq σepsSq
  have h2ν : 2 * νCrit * σeSq = -lamMin ^ 2 := by
    dsimp only [νCrit]
    field_simp [hσe.ne']
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  have hC_pos : 0 < C := by
    have hsum : 0 ≤ ∑ j ∈ S, σeSq * yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 /
        (lam j ^ 2 + 2 * νCrit * σeSq) ^ 2 := Finset.sum_nonneg fun j _ ↦ by positivity
    dsimp only [C]
    linarith
  have hcrit_eq : dualResidualGCrit hRM hR lam yTilde σeSq σepsSq = A - ((M : ℝ) / 2) * C := by
    rw [dualResidualGCrit_def]
    dsimp only [A, C, S, lamMin, νCrit]
    ring
  have hA_ge : ((M : ℝ) / 2) * C ≤ A := by linarith [hcrit, hcrit_eq]
  have hA_pos : 0 < A := lt_of_lt_of_le (mul_pos (by positivity) hC_pos) hA_ge
  have hzStar_eq : zStar = ((M : ℝ) / 2) / A := by
    change boundaryCritZ hRM hR lam yTilde σeSq σepsSq = ((M : ℝ) / 2) / A
    rw [boundaryCritZ_def]
    have h2A :
        2 * (∑ j ∈ S, yTilde (Fin.castLE hRM j) ^ 2 * νCrit * σeSq /
            (lam j ^ 2 + 2 * νCrit * σeSq)) +
          tailNormSq R yTilde + 2 * νCrit * σepsSq = 2 * A := by
      dsimp only [A, S]
      ring
    change (M : ℝ) /
        (2 * (∑ j ∈ S, yTilde (Fin.castLE hRM j) ^ 2 * νCrit * σeSq /
            (lam j ^ 2 + 2 * νCrit * σeSq)) +
          tailNormSq R yTilde + 2 * νCrit * σepsSq) = ((M : ℝ) / 2) / A
    rw [h2A]
    field_simp [hA_pos.ne']
  have hz_pos : 0 < zStar := by
    rw [hzStar_eq]
    exact div_pos (by positivity) hA_pos
  have hsqrtz_pos : 0 < Real.sqrt zStar := Real.sqrt_pos.mpr hz_pos
  have hCz_le : C * zStar ≤ 1 := by
    rw [hzStar_eq, ← mul_div_assoc, div_le_one hA_pos]
    linarith [hA_ge]
  have hrem_nonneg : 0 ≤ (1 - C * zStar) / σeSq :=
    div_nonneg (sub_nonneg.mpr hCz_le) hσe.le
  have hden_pos : ∀ j ∈ S, 0 < lam j ^ 2 + 2 * νCrit * σeSq := by
    intro j hj
    have hlt : lamMin < lam j := (Finset.mem_filter.mp hj).2
    have hsq : lamMin ^ 2 < lam j ^ 2 :=
      sq_lt_sq' (by linarith [hlam j, hlam ⟨R - 1, Nat.sub_lt hR Nat.zero_lt_one⟩]) hlt
    linarith [h2ν]
  have hnot_gt_of_eq : ∀ j : Fin R, ¬ lamMin < lam j → lam j = lamMin := by
    intro j hnot
    have hj_le : j ≤ ⟨R - 1, Nat.sub_lt hR Nat.zero_lt_one⟩ := by
      change (j : ℕ) ≤ R - 1
      omega
    exact le_antisymm (not_lt.mp hnot) (hanti hj_le)
  have hw_active : ∀ j : Fin R, lamMin < lam j →
      boundaryCritW hRM hR lam yTilde σeSq σepsSq (Fin.castLE hRN j) =
        zStar * (yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 / (lam j ^ 2 + 2 * νCrit * σeSq) ^ 2) :=
    by
      intro j hgt
      rw [boundaryCritW_castLE]
      dsimp only [lamMin, νCrit, zStar] at hgt ⊢
      simp only [hgt, ↓reduceIte]
  have hw_last :
      boundaryCritW hRM hR lam yTilde σeSq σepsSq
          (Fin.castLE hRN ⟨R - 1, Nat.sub_lt hR Nat.zero_lt_one⟩) =
        (1 - C * zStar) / σeSq := by
    rw [boundaryCritW_castLE]
    dsimp only [C, S, lamMin, νCrit, zStar]
    have hnot : ¬ lam ⟨R - 1, Nat.sub_lt hR Nat.zero_lt_one⟩ <
        lam ⟨R - 1, Nat.sub_lt hR Nat.zero_lt_one⟩ := lt_irrefl _
    simp only [hnot, ↓reduceIte]
  have hw_min_other : ∀ j : Fin R, ¬ lamMin < lam j → (j : ℕ) ≠ R - 1 →
      boundaryCritW hRM hR lam yTilde σeSq σepsSq (Fin.castLE hRN j) = 0 := by
    intro j hnot hne
    rw [boundaryCritW_castLE]
    dsimp only [lamMin] at hnot ⊢
    simp only [hnot, hne, ↓reduceIte]
  have hη_active_zero : ∀ j : Fin R, lamMin < lam j → yTilde (Fin.castLE hRM j) = 0 →
      boundaryCritEta hRM hR lam yTilde σeSq (Fin.castLE hRN j) =
        (1 / 2 : ℝ) * lam j ^ 2 + νCrit * σeSq := by
    intro j hgt hy0
    rw [boundaryCritEta_castLE]
    dsimp only [lamMin, νCrit] at hgt ⊢
    simp only [hgt, hy0, and_self, ↓reduceIte]
  have hη_active_ne : ∀ j : Fin R, lamMin < lam j → yTilde (Fin.castLE hRM j) ≠ 0 →
      boundaryCritEta hRM hR lam yTilde σeSq (Fin.castLE hRN j) = 0 := by
    intro j hgt hyne
    rw [boundaryCritEta_castLE]
    dsimp only
    simp only [hyne, and_false, ↓reduceIte]
  have hη_min : ∀ j : Fin R, ¬ lamMin < lam j →
      boundaryCritEta hRM hR lam yTilde σeSq (Fin.castLE hRN j) = 0 := by
    intro j hnot
    rw [boundaryCritEta_castLE]
    dsimp only [lamMin] at hnot ⊢
    simp only [hnot, false_and, ↓reduceIte]
  have hsqrtw_S : ∀ j ∈ S,
      Real.sqrt (boundaryCritW hRM hR lam yTilde σeSq σepsSq (Fin.castLE hRN j)) =
        Real.sqrt zStar *
          (|yTilde (Fin.castLE hRM j)| * lam j / (lam j ^ 2 + 2 * νCrit * σeSq)) := by
    intro j hj
    have hgt : lamMin < lam j := (Finset.mem_filter.mp hj).2
    have hlj : 0 < lam j := hlam j
    have hd : 0 < lam j ^ 2 + 2 * νCrit * σeSq := hden_pos j hj
    rw [hw_active j hgt]
    have hsq :
        zStar * (yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 / (lam j ^ 2 + 2 * νCrit * σeSq) ^ 2) =
          (Real.sqrt zStar *
            (|yTilde (Fin.castLE hRM j)| * lam j / (lam j ^ 2 + 2 * νCrit * σeSq))) ^ 2 := by
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hz_pos.le, sq_abs]
    rw [hsq, Real.sqrt_sq]
    exact mul_nonneg hsqrtz_pos.le (div_nonneg (mul_nonneg (abs_nonneg _) hlj.le) hd.le)
  rw [isGeneralKKT_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isLiftedFeasible_iff]
    refine ⟨hz_pos, fun i ↦ ?_, ?_⟩
    · have hi : (i : ℕ) < R := hRN_eq ▸ i.2
      have hi_eq : i = Fin.castLE hRN ⟨i.1, hi⟩ := Fin.ext rfl
      rw [hi_eq]
      by_cases hgt : lamMin < lam ⟨i.1, hi⟩
      · rw [hw_active ⟨i.1, hi⟩ hgt]
        exact mul_nonneg hz_pos.le (by positivity)
      · by_cases hlast : i.1 = R - 1
        · have hj_eq : (⟨i.1, hi⟩ : Fin R) = ⟨R - 1, Nat.sub_lt hR Nat.zero_lt_one⟩ :=
            Fin.ext hlast
          rw [hj_eq, hw_last]
          exact hrem_nonneg
        · rw [hw_min_other ⟨i.1, hi⟩ hgt hlast]
    · rw [sum_fin_eq_sum_prefix_add_tail hRN]
      have htail_zero :
          ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ R ≤ (i : ℕ)),
              σeSq * boundaryCritW hRM hR lam yTilde σeSq σepsSq i = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hge : R ≤ (i : ℕ) := (Finset.mem_filter.mp hi).2
        omega
      rw [htail_zero, add_zero]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin R ↦ lamMin < lam j)]
      have hs_active :
          ∑ j ∈ S, σeSq * boundaryCritW hRM hR lam yTilde σeSq σepsSq (Fin.castLE hRN j) =
            (C - σepsSq) * zStar := by
        dsimp only [C]
        rw [add_sub_cancel_right, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [hw_active j (Finset.mem_filter.mp hj).2]
        ring
      let jLast : Fin R := ⟨R - 1, Nat.sub_lt hR Nat.zero_lt_one⟩
      have hs_min :
          ∑ j ∈ Finset.univ.filter (fun j : Fin R ↦ ¬ lamMin < lam j),
              σeSq * boundaryCritW hRM hR lam yTilde σeSq σepsSq (Fin.castLE hRN j) =
            1 - C * zStar := by
        rw [Finset.sum_eq_single jLast]
        · rw [hw_last]
          exact mul_div_cancel₀ _ hσe.ne'
        · intro j hj hj_ne
          have hnot : ¬ lamMin < lam j := (Finset.mem_filter.mp hj).2
          have hval_ne : (j : ℕ) ≠ R - 1 := fun h ↦ hj_ne (Fin.ext h)
          rw [hw_min_other j hnot hval_ne, mul_zero]
        · intro hnot
          exact absurd
            (Finset.mem_filter.mpr ⟨Finset.mem_univ jLast, lt_irrefl lamMin⟩) hnot
      change (∑ j ∈ S, σeSq * boundaryCritW hRM hR lam yTilde σeSq σepsSq (Fin.castLE hRN j)) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin R ↦ ¬ lamMin < lam j),
            σeSq * boundaryCritW hRM hR lam yTilde σeSq σepsSq (Fin.castLE hRN j)) +
          σepsSq * zStar = 1
      rw [hs_active, hs_min]
      ring
  · intro i
    have hi : (i : ℕ) < R := hRN_eq ▸ i.2
    have hi_eq : i = Fin.castLE hRN ⟨i.1, hi⟩ := Fin.ext rfl
    rw [hi_eq]
    by_cases hgt : lamMin < lam ⟨i.1, hi⟩
    · by_cases hy0 : yTilde (Fin.castLE hRM ⟨i.1, hi⟩) = 0
      · rw [hη_active_zero ⟨i.1, hi⟩ hgt hy0]
        have hjS : (⟨i.1, hi⟩ : Fin R) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
        linarith [hden_pos ⟨i.1, hi⟩ hjS]
      · rw [hη_active_ne ⟨i.1, hi⟩ hgt hy0]
    · rw [hη_min ⟨i.1, hi⟩ hgt]
  · intro i
    have hi : (i : ℕ) < R := hRN_eq ▸ i.2
    have hi_eq : i = Fin.castLE hRN ⟨i.1, hi⟩ := Fin.ext rfl
    rw [hi_eq]
    by_cases hgt : lamMin < lam ⟨i.1, hi⟩
    · by_cases hy0 : yTilde (Fin.castLE hRM ⟨i.1, hi⟩) = 0
      · rw [hw_active ⟨i.1, hi⟩ hgt, hy0]
        ring
      · rw [hη_active_ne ⟨i.1, hi⟩ hgt hy0, zero_mul]
    · rw [hη_min ⟨i.1, hi⟩ hgt, zero_mul]
  · intro j
    by_cases hj : lamMin < lam j
    · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      have hd : 0 < lam j ^ 2 + 2 * νCrit * σeSq := hden_pos j hjS
      have hlj : 0 < lam j := hlam j
      by_cases hy : yTilde (Fin.castLE hRM j) = 0
      · right
        refine ⟨?_, hy, ?_⟩
        · rw [hw_active j hj, hy]; ring
        · rw [hη_active_zero j hj hy]; ring
      · left
        have hw_pos : 0 < boundaryCritW hRM hR lam yTilde σeSq σepsSq (Fin.castLE hRN j) := by
          rw [hw_active j hj]
          have hy2 : 0 < yTilde (Fin.castLE hRM j) ^ 2 := sq_pos_of_ne_zero hy
          positivity
        refine ⟨hw_pos, ?_⟩
        rw [hsqrtw_S j hjS, hη_active_ne j hj hy]
        have habs_ne : |yTilde (Fin.castLE hRM j)| ≠ 0 := abs_ne_zero.mpr hy
        field_simp [hsqrtz_pos.ne', hlj.ne', hd.ne', habs_ne]
        ring
    · have hjeq : lam j = lamMin := hnot_gt_of_eq j hj
      have hy0 : yTilde (Fin.castLE hRM j) = 0 := hyMin j hjeq
      have hη0 : boundaryCritEta hRM hR lam yTilde σeSq (Fin.castLE hRN j) = 0 := hη_min j hj
      have hgrad_zero : (1 / 2 : ℝ) * lam j ^ 2 + νCrit * σeSq = 0 := by
        rw [hjeq]
        linarith [h2ν]
      by_cases hw0 : boundaryCritW hRM hR lam yTilde σeSq σepsSq (Fin.castLE hRN j) = 0
      · right
        refine ⟨hw0, hy0, ?_⟩
        rw [hη0]
        linarith [hgrad_zero]
      · left
        have hw_nonneg :
            0 ≤ boundaryCritW hRM hR lam yTilde σeSq σepsSq (Fin.castLE hRN j) := by
          by_cases hlast : (j : ℕ) = R - 1
          · have hj_eq : j = ⟨R - 1, Nat.sub_lt hR Nat.zero_lt_one⟩ := Fin.ext hlast
            rw [hj_eq, hw_last]
            exact hrem_nonneg
          · rw [hw_min_other j hj hlast]
        refine ⟨lt_of_le_of_ne hw_nonneg (Ne.symm hw0), ?_⟩
        rw [hy0, hη0]
        simp only [abs_zero, mul_zero, zero_mul, zero_div, sub_zero]
        exact hgrad_zero
  · intro i hi
    omega
  · have hsum_diff :
        (∑ j : Fin R, (1 / 2 : ℝ) * yTilde (Fin.castLE hRM j) ^ 2) -
            (∑ j : Fin R, (1 / 2 : ℝ) * |yTilde (Fin.castLE hRM j)| * lam j *
              Real.sqrt (boundaryCritW hRM hR lam yTilde σeSq σepsSq (Fin.castLE hRN j)) /
              Real.sqrt zStar) =
          ∑ j ∈ S, yTilde (Fin.castLE hRM j) ^ 2 * νCrit * σeSq /
            (lam j ^ 2 + 2 * νCrit * σeSq) := by
      rw [← Finset.sum_sub_distrib]
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hd : 0 < lam j ^ 2 + 2 * νCrit * σeSq := hden_pos j hj
        rw [hsqrtw_S j hj]
        have hterm :
            (1 / 2 : ℝ) * |yTilde (Fin.castLE hRM j)| * lam j *
                (Real.sqrt zStar *
                  (|yTilde (Fin.castLE hRM j)| * lam j / (lam j ^ 2 + 2 * νCrit * σeSq))) /
                Real.sqrt zStar =
              (1 / 2 : ℝ) * yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 /
                (lam j ^ 2 + 2 * νCrit * σeSq) := by
          field_simp [hsqrtz_pos.ne', hd.ne']
          rw [sq_abs]
          ring
        rw [hterm]
        field_simp [hd.ne']
        ring
      · intro j _ hj
        have hnot : ¬ lamMin < lam j := by simpa [S] using hj
        have hy0 : yTilde (Fin.castLE hRM j) = 0 := hyMin j (hnot_gt_of_eq j hnot)
        simp [hy0]
    have hz_term : (1 / 2 : ℝ) * (M : ℝ) / zStar = A := by
      rw [hzStar_eq]
      field_simp [hM_pos.ne', hA_pos.ne']
    rw [hsum_diff, hz_term]
    dsimp only [A]
    ring

/-! ### 3. Unconditional KKT Solvability Across All Parameter Regimes (`§§3.1–3.2`) -/

/-- Unconditional existence of an exact general KKT solution for every valid parameter tuple
`(lam, yTilde, σeSq, σepsSq)` with `1 ≤ M`, `0 < σ_e^2`, `0 < σ_ε^2`, nonincreasing positive
singular values `lam`, and `R ≤ M`, `R ≤ N`. -/
theorem exists_isGeneralKKT {M N R : ℕ} (hRM : R ≤ M) (hRN : R ≤ N)
    {lam : Fin R → ℝ} (yTilde : Fin M → ℝ) {σeSq σepsSq : ℝ}
    (hM : 1 ≤ M) (hσe : 0 < σeSq) (hσeps : 0 < σepsSq)
    (hanti : Antitone lam) (hlam : ∀ j : Fin R, 0 < lam j) :
    ∃ w z ν η, IsGeneralKKT hRM hRN lam yTilde σeSq σepsSq w z ν η := by
  by_cases hg0 : dualResidualG hRM lam yTilde σeSq σepsSq 0 ≤ 0
  · obtain ⟨νStar, ⟨hmem, hroot⟩, _⟩ :=
      existsUnique_root_dualResidualG_Icc_zero_half_M hRM hσe.le hσeps hlam hg0
    refine ⟨dualW hRM lam yTilde σeSq σepsSq νStar, dualZ hRM lam yTilde σeSq σepsSq νStar,
      νStar, dualEta hRM lam yTilde σeSq νStar, ?_⟩
    refine isGeneralKKT_of_dualResidualG_eq_zero hRM hRN hσe hσeps hlam (fun j ↦ ?_) hroot
      (Or.inr hmem.1)
    have hlj : 0 < lam j := hlam j
    have hν0 : 0 ≤ νStar := hmem.1
    positivity
  · push Not at hg0
    have htail_pos : 0 < tailNormSq R yTilde := by
      have htail_nonneg : 0 ≤ tailNormSq R yTilde := by
        rw [tailNormSq_def]
        exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      refine lt_of_le_of_ne htail_nonneg fun h0 ↦ ?_
      have hneg := dualResidualG_zero_neg_of_tailNormSq_eq_zero hRM hM hσe.le hσeps
        (fun j ↦ (hlam j).ne') h0.symm
      linarith
    rcases lt_or_eq_of_le hRN with hRN_lt | hRN_eq
    · have hS_pos : 0 < thresholdS hRM lam yTilde σeSq σepsSq :=
        (thresholdS_sign_iff_dualResidualG_zero hRM (fun j ↦ (hlam j).ne') htail_pos hσe).1.mpr hg0
      exact ⟨_, _, 0, _,
        isGeneralKKT_nu_zero_of_thresholdS_nonneg hRM hRN_lt hM hσe hlam htail_pos hS_pos.le⟩
    · by_cases hR0 : R = 0
      · have hN0 : N = 0 := hRN_eq.symm.trans hR0
        subst hR0; subst hN0
        let νStar : ℝ := ((M : ℝ) / 2) - tailNormSq 0 yTilde / (2 * σepsSq)
        have hroot : dualResidualG hRM lam yTilde σeSq σepsSq νStar = 0 := by
          rw [dualResidualG_def]
          simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
          dsimp only [νStar]
          field_simp [hσeps.ne']
          ring
        exact ⟨dualW hRM lam yTilde σeSq σepsSq νStar, dualZ hRM lam yTilde σeSq σepsSq νStar,
          νStar, dualEta hRM lam yTilde σeSq νStar,
          isGeneralKKT_of_dualResidualG_eq_zero hRM hRN hσe hσeps hlam (fun j ↦ Fin.elim0 j) hroot
            (Or.inl rfl)⟩
      · have hR_pos : 0 < R := Nat.pos_of_ne_zero hR0
        let lamMin := lam ⟨R - 1, Nat.sub_lt hR_pos Nat.zero_lt_one⟩
        by_cases hMinActive : ∃ j₀ : Fin R, lam j₀ = lamMin ∧ yTilde (Fin.castLE hRM j₀) ≠ 0
        · rcases hMinActive with ⟨j₀, hj₀_min, hy₀⟩
          obtain ⟨⟨νStar, ⟨hmem, hroot⟩, _⟩, _⟩ :=
            existsUnique_root_dualResidualG_Ioc hRM hR_pos hM hσe hσeps hanti hlam hj₀_min hy₀
          refine ⟨dualW hRM lam yTilde σeSq σepsSq νStar, dualZ hRM lam yTilde σeSq σepsSq νStar,
            νStar, dualEta hRM lam yTilde σeSq νStar, ?_⟩
          refine isGeneralKKT_of_dualResidualG_eq_zero hRM hRN hσe hσeps hlam (fun j ↦ ?_) hroot
            (Or.inl hRN_eq)
          have hj_le : j ≤ ⟨R - 1, Nat.sub_lt hR_pos Nat.zero_lt_one⟩ := by
            change (j : ℕ) ≤ R - 1
            omega
          have hsq : lamMin ^ 2 ≤ lam j ^ 2 :=
            sq_le_sq' (by linarith [hlam ⟨R - 1, Nat.sub_lt hR_pos Nat.zero_lt_one⟩, hlam j])
              (hanti hj_le)
          have hgt : -lamMin ^ 2 < 2 * νStar * σeSq := by
            have hmul := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * σeSq)).mp hmem.1
            linarith
          linarith
        · push Not at hMinActive
          by_cases hcrit : dualResidualGCrit hRM hR_pos lam yTilde σeSq σepsSq < 0
          · obtain ⟨νStar, ⟨hmem, hroot⟩, _⟩ :=
              existsUnique_root_dualResidualG_of_dualResidualGCrit_neg hRM hR_pos hσe hσeps hanti
                hlam hMinActive hcrit
            refine ⟨dualW hRM lam yTilde σeSq σepsSq νStar, dualZ hRM lam yTilde σeSq σepsSq νStar,
              νStar, dualEta hRM lam yTilde σeSq νStar, ?_⟩
            refine isGeneralKKT_of_dualResidualG_eq_zero hRM hRN hσe hσeps hlam (fun j ↦ ?_) hroot
              (Or.inl hRN_eq)
            have hj_le : j ≤ ⟨R - 1, Nat.sub_lt hR_pos Nat.zero_lt_one⟩ := by
              change (j : ℕ) ≤ R - 1
              omega
            have hsq : lamMin ^ 2 ≤ lam j ^ 2 :=
              sq_le_sq' (by linarith [hlam ⟨R - 1, Nat.sub_lt hR_pos Nat.zero_lt_one⟩, hlam j])
                (hanti hj_le)
            have hgt : -lamMin ^ 2 < 2 * νStar * σeSq := by
              have hmul := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * σeSq)).mp hmem.1
              linarith
            linarith
          · exact ⟨_, _, _, _,
              isGeneralKKT_boundaryCrit_of_dualResidualGCrit_nonneg hRM hRN hR_pos hRN_eq hM hσe
                hσeps hanti hlam hMinActive (not_lt.mp hcrit)⟩

end Papers.arxiv_2507_11249
