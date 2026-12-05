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

public import Papers.arxiv_2507_11249.Defs

/-!
# Structural KKT Dichotomy and Case `ν = 0` Analysis

This module formalizes the nullspace KKT dichotomy and the complete `ν = 0` regime (Subsection 3.1)
of Ruohai Guo, Jiang Zhu, Xing Jiang, and Fengzhong Qu, *"Fast and Efficient Implementation of the
Maximum Likelihood Estimation for the Linear Regression with Gaussian Model Uncertainty"*,
`arXiv:2507.11249v1`.

## Main declarations

* `Papers.arxiv_2507_11249.sum_fin_eq_sum_prefix_add_tail`, `IsInteriorKKT.toGeneralKKT`,
  `eta_tail_eq`, `nu_nonneg_of_rank_lt`, `nu_pos_and_tail_zero_of_nu_ne_zero`,
  `w_tail_eq_zero_of_nu_ne_zero`: prefix-tail sum splitting and structural KKT dichotomy on
  nullspace coordinates `R ≤ i < N`.
* `Papers.arxiv_2507_11249.kkt_nu_zero_w_eq_dual`, `kkt_nu_zero_z_eq_dual`: intermediate
  dual-eliminated formulas for `w_{1:R}` and `z` when `ν = 0`.
* `Papers.arxiv_2507_11249.nuZeroW`, `nuZeroEta`, `kkt_nu_zero_prefix_mode`,
  `kkt_nu_zero_characterization`, `thresholdS_eq_zero_of_kkt_nu_zero_rank_eq`,
  `isGeneralKKT_nu_zero_of_tail_sum`, `isInteriorKKT_nu_zero_of_tail_sum`,
  `isGeneralKKT_nu_zero_of_thresholdS_nonneg`,
  `isGeneralKKT_nu_zero_of_rank_eq_of_thresholdS_eq_zero`, `recoverRotXFromLifted_nuZeroW`,
  `liftedObj_nuZeroW_le_of_mem_liftedDomain`: forward and converse KKT characterizations, primal
  recovery, and unconstrained optimality in the `ν = 0` regime.

## Source correspondence

* `main_SP.tex`, lines 367–388: `eta_tail_eq`, `nu_nonneg_of_rank_lt`,
  `nu_pos_and_tail_zero_of_nu_ne_zero`, `w_tail_eq_zero_of_nu_ne_zero`.
* Subsection 3.1 (`\label{subcasenu0}`, line 507): `kkt_nu_zero_w_eq_dual`, `kkt_nu_zero_z_eq_dual`,
  `kkt_nu_zero_prefix_mode`, `kkt_nu_zero_characterization`,
  `thresholdS_eq_zero_of_kkt_nu_zero_rank_eq`, `isGeneralKKT_nu_zero_of_tail_sum`,
  `isInteriorKKT_nu_zero_of_tail_sum`, `isGeneralKKT_nu_zero_of_thresholdS_nonneg`,
  `isGeneralKKT_nu_zero_of_rank_eq_of_thresholdS_eq_zero`, `recoverRotXFromLifted_nuZeroW`,
  `liftedObj_nuZeroW_le_of_mem_liftedDomain`.

## Formalization Notes

See `README.md#formalization-notes` for boundary refinements when `ỹ_j = 0` on a singular mode
`j < R` (`w_j = 0` and `η_j = (1/2) λ_j^2` rather than `η_j = 0`, while the primal formulas for
`w_j`, `z`, and `x̃_j` remain valid unchanged).
-/

public section

namespace Papers.arxiv_2507_11249

open scoped BigOperators

/-! ### 1. Prefix-Tail Index Splitting and Structural KKT Dichotomy (`§3`, Eqs. 19–20) -/

/-- Split a sum over `Fin N` into its leading `R` coordinates (`Fin.castLE hRN`) and its tail
coordinates `R ≤ i < N`. -/
theorem sum_fin_eq_sum_prefix_add_tail {N R : ℕ} (hRN : R ≤ N) (f : Fin N → ℝ) :
    ∑ i : Fin N, f i =
      (∑ j : Fin R, f (Fin.castLE hRN j)) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ R ≤ (i : ℕ)), f i := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N ↦ (i : ℕ) < R)]
  congr 1
  · refine (Finset.sum_bij (fun (j : Fin R) _ ↦ Fin.castLE hRN j) ?_ ?_ ?_ ?_).symm
    · intro j _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
    · intro j₁ _ j₂ _ h
      exact Fin.castLE_injective hRN h
    · intro i hi
      exact ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩
    · intro j _
      rfl
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i
    simp [not_lt]

/-- Every interior KKT solution (`w_j > 0` for `j < R`) is a general KKT solution. -/
theorem IsInteriorKKT.toGeneralKKT {M N R : ℕ} {hRM : R ≤ M} {hRN : R ≤ N}
    {lam : Fin R → ℝ} {yTilde : Fin M → ℝ} {σeSq σepsSq : ℝ}
    {w : Fin N → ℝ} {z ν : ℝ} {η : Fin N → ℝ}
    (h : IsInteriorKKT hRM hRN lam yTilde σeSq σepsSq w z ν η) :
    IsGeneralKKT hRM hRN lam yTilde σeSq σepsSq w z ν η := by
  rw [isInteriorKKT_def] at h
  rcases h with ⟨hfeas, hwpos, hη, hcomp, hgradw, hgradtail, hgradz⟩
  rw [isGeneralKKT_def]
  exact ⟨hfeas, hη, hcomp, fun j ↦ Or.inl ⟨hwpos j, hgradw j⟩, hgradtail, hgradz⟩

/-- Nullspace KKT equations (`main_SP.tex`, Eqs. `\label{nueta}`–`\label{wieta}`): for every
`i : Fin N` with `R ≤ i`, `η_i = ν σ_e^2` and `η_i w_i = 0`. -/
theorem eta_tail_eq {M N R : ℕ} {hRM : R ≤ M} {hRN : R ≤ N}
    {lam : Fin R → ℝ} {yTilde : Fin M → ℝ} {σeSq σepsSq : ℝ}
    {w : Fin N → ℝ} {z ν : ℝ} {η : Fin N → ℝ}
    (hKKT : IsGeneralKKT hRM hRN lam yTilde σeSq σepsSq w z ν η)
    {i : Fin N} (hi : R ≤ (i : ℕ)) :
    η i = ν * σeSq ∧ η i * w i = 0 := by
  rw [isGeneralKKT_def] at hKKT
  rcases hKKT with ⟨_, _, hcomp, _, htail, _⟩
  exact ⟨by linarith [htail i hi], hcomp i⟩

/-- In the column-rank-deficient regime `R < N`, `0 < σ_e^2` and KKT dual nonnegativity force
`0 ≤ ν` (`main_SP.tex`, lines 375–382). -/
theorem nu_nonneg_of_rank_lt {M N R : ℕ} {hRM : R ≤ M} {hRN : R ≤ N}
    {lam : Fin R → ℝ} {yTilde : Fin M → ℝ} {σeSq σepsSq : ℝ}
    {w : Fin N → ℝ} {z ν : ℝ} {η : Fin N → ℝ}
    (hσe : 0 < σeSq) (hRN_lt : R < N)
    (hKKT : IsGeneralKKT hRM hRN lam yTilde σeSq σepsSq w z ν η) :
    0 ≤ ν := by
  let i₀ : Fin N := ⟨R, hRN_lt⟩
  have hη_eq : η i₀ = ν * σeSq := (eta_tail_eq hKKT (le_refl R)).1
  rw [isGeneralKKT_def] at hKKT
  have hη_nonneg : 0 ≤ η i₀ := hKKT.2.1 i₀
  exact nonneg_of_mul_nonneg_left (hη_eq ▸ hη_nonneg) hσe

/-- In the column-rank-deficient regime `R < N`, any KKT point with `ν ≠ 0` and `0 < σ_e^2`
satisfies `0 < ν` together with `0 < η_i` and `w_i = 0` for all `R ≤ i < N`
(`main_SP.tex`, Eqs. `\label{wi0}`). -/
theorem nu_pos_and_tail_zero_of_nu_ne_zero {M N R : ℕ} {hRM : R ≤ M} {hRN : R ≤ N}
    {lam : Fin R → ℝ} {yTilde : Fin M → ℝ} {σeSq σepsSq : ℝ}
    {w : Fin N → ℝ} {z ν : ℝ} {η : Fin N → ℝ}
    (hσe : 0 < σeSq) (hRN_lt : R < N)
    (hKKT : IsGeneralKKT hRM hRN lam yTilde σeSq σepsSq w z ν η) (hν : ν ≠ 0) :
    0 < ν ∧ ∀ i : Fin N, R ≤ (i : ℕ) → 0 < η i ∧ w i = 0 := by
  have hν_pos : 0 < ν := lt_of_le_of_ne (nu_nonneg_of_rank_lt hσe hRN_lt hKKT) hν.symm
  refine ⟨hν_pos, fun i hi ↦ ?_⟩
  obtain ⟨hηi, hcompi⟩ := eta_tail_eq hKKT hi
  have hη_pos : 0 < η i := by
    rw [hηi]
    exact mul_pos hν_pos hσe
  exact ⟨hη_pos, (mul_eq_zero.mp hcompi).resolve_left hη_pos.ne'⟩

/-- Whenever `0 < σ_e^2` and `ν ≠ 0`, every nullspace primal coordinate `w_i` (`R ≤ i`) of a KKT
point vanishes (`main_SP.tex`, Eq. `\label{wi0}`). -/
theorem w_tail_eq_zero_of_nu_ne_zero {M N R : ℕ} {hRM : R ≤ M} {hRN : R ≤ N}
    {lam : Fin R → ℝ} {yTilde : Fin M → ℝ} {σeSq σepsSq : ℝ}
    {w : Fin N → ℝ} {z ν : ℝ} {η : Fin N → ℝ}
    (hσe : 0 < σeSq) (hKKT : IsGeneralKKT hRM hRN lam yTilde σeSq σepsSq w z ν η)
    (hν : ν ≠ 0) {i : Fin N} (hi : R ≤ (i : ℕ)) :
    w i = 0 :=
  ((nu_pos_and_tail_zero_of_nu_ne_zero hσe (lt_of_le_of_lt hi i.2) hKKT hν).2 i hi).2

/-! ### 2. Case `ν = 0`: Dual Elimination, KKT Characterization, and Recovery (`§3.1`) -/

/-- Intermediate primal-in-terms-of-dual expression for `w_j` when `ν = 0` and `w_j > 0`
(`main_SP.tex`, Eq. `\label{wjresult}`). -/
theorem kkt_nu_zero_w_eq_dual {M N R : ℕ} {hRM : R ≤ M} {hRN : R ≤ N}
    {lam : Fin R → ℝ} {yTilde : Fin M → ℝ}
    {w : Fin N → ℝ} {z : ℝ} {η : Fin N → ℝ} {j : Fin R}
    (hz : 0 ≤ z) (hw : 0 < w (Fin.castLE hRN j)) (hlam : 0 ≤ lam j)
    (hdenom : lam j ^ 2 - 2 * η (Fin.castLE hRN j) ≠ 0)
    (hgradw :
      (1 / 2 : ℝ) * lam j ^ 2 -
        (1 / 2 : ℝ) * |yTilde (Fin.castLE hRM j)| * lam j *
          Real.sqrt z / Real.sqrt (w (Fin.castLE hRN j)) -
        η (Fin.castLE hRN j) = 0) :
    0 < lam j ^ 2 - 2 * η (Fin.castLE hRN j) ∧
      w (Fin.castLE hRN j) =
        yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 * z /
          (lam j ^ 2 - 2 * η (Fin.castLE hRN j)) ^ 2 := by
  have hsqrtw_pos : 0 < Real.sqrt (w (Fin.castLE hRN j)) := Real.sqrt_pos.mpr hw
  have hrel :
      (lam j ^ 2 - 2 * η (Fin.castLE hRN j)) * Real.sqrt (w (Fin.castLE hRN j)) =
        |yTilde (Fin.castLE hRM j)| * lam j * Real.sqrt z := by
    have hmul := congrArg (· * (2 * Real.sqrt (w (Fin.castLE hRN j)))) hgradw
    field_simp [hsqrtw_pos.ne'] at hmul
    linarith
  have hrhs_nonneg : 0 ≤ |yTilde (Fin.castLE hRM j)| * lam j * Real.sqrt z :=
    mul_nonneg (mul_nonneg (abs_nonneg _) hlam) (Real.sqrt_nonneg z)
  have hd_nonneg : 0 ≤ lam j ^ 2 - 2 * η (Fin.castLE hRN j) :=
    nonneg_of_mul_nonneg_left (hrel ▸ hrhs_nonneg) hsqrtw_pos
  have hd_pos : 0 < lam j ^ 2 - 2 * η (Fin.castLE hRN j) :=
    lt_of_le_of_ne hd_nonneg hdenom.symm
  refine ⟨hd_pos, ?_⟩
  have hsq := congrArg (· ^ 2) hrel
  rw [mul_pow, Real.sq_sqrt hw.le, mul_pow, mul_pow, sq_abs, Real.sq_sqrt hz] at hsq
  exact eq_div_of_mul_eq (pow_ne_zero 2 hdenom) (by linarith)

/-- Intermediate dual-eliminated `z`-equation and dual representations of `z` and `w_j` when
`ν = 0` (`main_SP.tex`, Eqs. `\label{zequ}`). -/
theorem kkt_nu_zero_z_eq_dual {M N R : ℕ} {hRM : R ≤ M} {hRN : R ≤ N}
    {lam : Fin R → ℝ} {yTilde : Fin M → ℝ}
    {w : Fin N → ℝ} {z : ℝ} {η : Fin N → ℝ}
    (hM : 1 ≤ M) (hz : 0 < z)
    (hw : ∀ j : Fin R, 0 < w (Fin.castLE hRN j))
    (hlam : ∀ j : Fin R, 0 < lam j)
    (hdenom : ∀ j : Fin R, lam j ^ 2 - 2 * η (Fin.castLE hRN j) ≠ 0)
    (hgradw : ∀ j : Fin R,
      (1 / 2 : ℝ) * lam j ^ 2 -
        (1 / 2 : ℝ) * |yTilde (Fin.castLE hRM j)| * lam j *
          Real.sqrt z / Real.sqrt (w (Fin.castLE hRN j)) -
        η (Fin.castLE hRN j) = 0)
    (hgradz :
      (∑ j : Fin R, (1 / 2 : ℝ) * yTilde (Fin.castLE hRM j) ^ 2) -
        (∑ j : Fin R, (1 / 2 : ℝ) * |yTilde (Fin.castLE hRM j)| * lam j *
          Real.sqrt (w (Fin.castLE hRN j)) / Real.sqrt z) +
        (1 / 2 : ℝ) * tailNormSq R yTilde - (1 / 2 : ℝ) * (M : ℝ) / z = 0) :
    let denomZ :=
      (∑ j : Fin R,
          yTilde (Fin.castLE hRM j) ^ 2 *
            (1 - lam j ^ 2 / |lam j ^ 2 - 2 * η (Fin.castLE hRN j)|)) +
        tailNormSq R yTilde
    ((∑ j : Fin R, (1 / 2 : ℝ) * yTilde (Fin.castLE hRM j) ^ 2) -
        (∑ j : Fin R,
          yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 /
            (2 * |lam j ^ 2 - 2 * η (Fin.castLE hRN j)|)) +
        (1 / 2 : ℝ) * tailNormSq R yTilde - (1 / 2 : ℝ) * (M : ℝ) / z = 0) ∧
      0 < denomZ ∧
      z = (M : ℝ) / denomZ ∧
      ∀ j : Fin R,
        w (Fin.castLE hRN j) =
          (yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 /
              (lam j ^ 2 - 2 * η (Fin.castLE hRN j)) ^ 2) *
            ((M : ℝ) / denomZ) := by
  intro denomZ
  have hsqrtz_pos : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz
  have hterm : ∀ j : Fin R,
      (1 / 2 : ℝ) * |yTilde (Fin.castLE hRM j)| * lam j *
          Real.sqrt (w (Fin.castLE hRN j)) / Real.sqrt z =
        yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 /
          (2 * |lam j ^ 2 - 2 * η (Fin.castLE hRN j)|) := by
    intro j
    obtain ⟨hd_pos, hwj⟩ :=
      kkt_nu_zero_w_eq_dual hz.le (hw j) (hlam j).le (hdenom j) (hgradw j)
    have hsqrtw :
        Real.sqrt (w (Fin.castLE hRN j)) =
          |yTilde (Fin.castLE hRM j)| * lam j * Real.sqrt z /
            |lam j ^ 2 - 2 * η (Fin.castLE hRN j)| := by
      rw [hwj, abs_of_pos hd_pos]
      have hsq_eq :
          yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 * z /
              (lam j ^ 2 - 2 * η (Fin.castLE hRN j)) ^ 2 =
            (|yTilde (Fin.castLE hRM j)| * lam j * Real.sqrt z /
              (lam j ^ 2 - 2 * η (Fin.castLE hRN j))) ^ 2 := by
        rw [div_pow, mul_pow, mul_pow, sq_abs, Real.sq_sqrt hz.le]
      rw [hsq_eq, Real.sqrt_sq]
      exact div_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (hlam j).le) hsqrtz_pos.le) hd_pos.le
    rw [hsqrtw]
    have habs_ne : |lam j ^ 2 - 2 * η (Fin.castLE hRN j)| ≠ 0 := abs_ne_zero.mpr (hdenom j)
    field_simp [hsqrtz_pos.ne', habs_ne]
    rw [sq_abs]
    ring
  have hzequ :
      (∑ j : Fin R, (1 / 2 : ℝ) * yTilde (Fin.castLE hRM j) ^ 2) -
        (∑ j : Fin R,
          yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 /
            (2 * |lam j ^ 2 - 2 * η (Fin.castLE hRN j)|)) +
        (1 / 2 : ℝ) * tailNormSq R yTilde - (1 / 2 : ℝ) * (M : ℝ) / z = 0 := by
    rwa [Finset.sum_congr rfl fun j _ ↦ hterm j] at hgradz
  have hsum_combine :
      (∑ j : Fin R, (1 / 2 : ℝ) * yTilde (Fin.castLE hRM j) ^ 2) -
          (∑ j : Fin R,
            yTilde (Fin.castLE hRM j) ^ 2 * lam j ^ 2 /
              (2 * |lam j ^ 2 - 2 * η (Fin.castLE hRN j)|)) +
          (1 / 2 : ℝ) * tailNormSq R yTilde =
        (1 / 2 : ℝ) * denomZ := by
    simp only [denomZ, mul_add, Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hdiv_assoc : (1 / 2 : ℝ) * (M : ℝ) / z = (1 / 2 : ℝ) * ((M : ℝ) / z) := by ring
  have hdenomZ_eq : denomZ = (M : ℝ) / z := by linarith [hzequ, hsum_combine, hdiv_assoc]
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  have hdenomZ_pos : 0 < denomZ := by
    rw [hdenomZ_eq]
    exact div_pos hM_pos hz
  have hz_eq : z = (M : ℝ) / denomZ := by
    rw [hdenomZ_eq, div_div_cancel₀ hM_pos.ne']
  refine ⟨hzequ, hdenomZ_pos, hz_eq, fun j ↦ ?_⟩
  obtain ⟨_, hwj⟩ := kkt_nu_zero_w_eq_dual hz.le (hw j) (hlam j).le (hdenom j) (hgradw j)
  rw [hwj, hz_eq]
  ring

/-- Primal vector `w*` in the `ν = 0` regime (`main_SP.tex`, Eq. `\label{wjresultend}` on `j < R`,
and tail values `wTail i` on `R ≤ i`). -/
noncomputable def nuZeroW {M N R : ℕ} (hRM : R ≤ M)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (wTail : Fin N → ℝ) (zStar : ℝ) (i : Fin N) : ℝ :=
  if hi : (i : ℕ) < R then
    (yTilde (Fin.castLE hRM ⟨i.1, hi⟩) ^ 2 / lam ⟨i.1, hi⟩ ^ 2) * zStar
  else
    wTail i

theorem nuZeroW_def {M N R : ℕ} (hRM : R ≤ M)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (wTail : Fin N → ℝ) (zStar : ℝ) (i : Fin N) :
    nuZeroW hRM lam yTilde wTail zStar i =
      if hi : (i : ℕ) < R then
        (yTilde (Fin.castLE hRM ⟨i.1, hi⟩) ^ 2 / lam ⟨i.1, hi⟩ ^ 2) * zStar
      else
        wTail i := by rfl

@[simp, grind =]
theorem nuZeroW_castLE {M N R : ℕ} (hRM : R ≤ M) (hRN : R ≤ N)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (wTail : Fin N → ℝ) (zStar : ℝ) (j : Fin R) :
    nuZeroW hRM lam yTilde wTail zStar (Fin.castLE hRN j) =
      (yTilde (Fin.castLE hRM j) ^ 2 / lam j ^ 2) * zStar := by
  simp [nuZeroW_def, j.2]

@[simp, grind =]
theorem nuZeroW_of_ge {M N R : ℕ} (hRM : R ≤ M)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (wTail : Fin N → ℝ) (zStar : ℝ)
    {i : Fin N} (hi : R ≤ (i : ℕ)) :
    nuZeroW hRM lam yTilde wTail zStar i = wTail i := by
  have hnot : ¬ ((i : ℕ) < R) := not_lt.mpr hi
  simp [nuZeroW_def, hnot]

/-- Dual multiplier vector `η*` in the `ν = 0` regime (`0` when `ỹ_j ≠ 0` or `i ≥ R` as in
`\label{etai0}` and `\label{etaj0}`, and `(1/2) λ_j^2` on boundary modes `ỹ_j = 0`). -/
noncomputable def nuZeroEta {M N R : ℕ} (hRM : R ≤ M)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (i : Fin N) : ℝ :=
  if hi : (i : ℕ) < R then
    if yTilde (Fin.castLE hRM ⟨i.1, hi⟩) = 0 then (1 / 2 : ℝ) * lam ⟨i.1, hi⟩ ^ 2 else 0
  else
    0

theorem nuZeroEta_def {M N R : ℕ} (hRM : R ≤ M)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (i : Fin N) :
    nuZeroEta hRM lam yTilde i =
      if hi : (i : ℕ) < R then
        if yTilde (Fin.castLE hRM ⟨i.1, hi⟩) = 0 then (1 / 2 : ℝ) * lam ⟨i.1, hi⟩ ^ 2 else 0
      else
        0 := by rfl

@[simp, grind =]
theorem nuZeroEta_castLE {M N R : ℕ} (hRM : R ≤ M) (hRN : R ≤ N)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) (j : Fin R) :
    nuZeroEta hRM lam yTilde (Fin.castLE hRN j) =
      if yTilde (Fin.castLE hRM j) = 0 then (1 / 2 : ℝ) * lam j ^ 2 else 0 := by
  simp [nuZeroEta_def, j.2]

@[simp, grind =]
theorem nuZeroEta_of_ge {M N R : ℕ} (hRM : R ≤ M)
    (lam : Fin R → ℝ) (yTilde : Fin M → ℝ) {i : Fin N} (hi : R ≤ (i : ℕ)) :
    nuZeroEta hRM lam yTilde i = 0 := by
  have hnot : ¬ ((i : ℕ) < R) := not_lt.mpr hi
  simp [nuZeroEta_def, hnot]

/-- Mode-by-mode KKT characterization for `j < R` when `ν = 0`, covering both interior modes
`ỹ_j ≠ 0` and boundary modes `ỹ_j = 0`. -/
theorem kkt_nu_zero_prefix_mode {M N R : ℕ} {hRM : R ≤ M} {hRN : R ≤ N}
    {lam : Fin R → ℝ} {yTilde : Fin M → ℝ} {σeSq σepsSq : ℝ}
    {w : Fin N → ℝ} {z : ℝ} {η : Fin N → ℝ}
    (hlam : ∀ j : Fin R, 0 < lam j)
    (hKKT : IsGeneralKKT hRM hRN lam yTilde σeSq σepsSq w z 0 η) (j : Fin R) :
    ((yTilde (Fin.castLE hRM j) ≠ 0 →
        0 < w (Fin.castLE hRN j) ∧ η (Fin.castLE hRN j) = 0) ∧
      (yTilde (Fin.castLE hRM j) = 0 →
        w (Fin.castLE hRN j) = 0 ∧ η (Fin.castLE hRN j) = (1 / 2 : ℝ) * lam j ^ 2)) ∧
      |yTilde (Fin.castLE hRM j)| * lam j *
          Real.sqrt (w (Fin.castLE hRN j)) / Real.sqrt z =
        yTilde (Fin.castLE hRM j) ^ 2 ∧
      w (Fin.castLE hRN j) = (yTilde (Fin.castLE hRM j) ^ 2 / lam j ^ 2) * z ∧
      η (Fin.castLE hRN j) = nuZeroEta hRM lam yTilde (Fin.castLE hRN j) := by
  rw [isGeneralKKT_def] at hKKT
  rcases hKKT with ⟨hfeas, _, hcomp, hmode, _, _⟩
  have hz : 0 < z := (isLiftedFeasible_iff _ _ _ _).mp hfeas |>.1
  have hsqrtz_pos : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz
  have hlamj : 0 < lam j := hlam j
  rcases hmode j with ⟨hw_pos, hgrad⟩ | ⟨hw_zero, hy_zero, hgrad⟩
  · have hη_zero : η (Fin.castLE hRN j) = 0 :=
      (mul_eq_zero.mp (hcomp (Fin.castLE hRN j))).resolve_right hw_pos.ne'
    have hsqrtw_pos : 0 < Real.sqrt (w (Fin.castLE hRN j)) := Real.sqrt_pos.mpr hw_pos
    have hrel :
        lam j * Real.sqrt (w (Fin.castLE hRN j)) =
          |yTilde (Fin.castLE hRM j)| * Real.sqrt z := by
      have hmul := congrArg (· * (2 * Real.sqrt (w (Fin.castLE hRN j)))) hgrad
      rw [hη_zero, zero_mul, add_zero, sub_zero] at hmul
      field_simp [hsqrtw_pos.ne'] at hmul
      exact mul_left_cancel₀ hlamj.ne' (by linarith)
    have hy_ne : yTilde (Fin.castLE hRM j) ≠ 0 := by
      intro hy0
      rw [hy0, abs_zero, zero_mul] at hrel
      exact (mul_pos hlamj hsqrtw_pos).ne' hrel
    have hcross :
        |yTilde (Fin.castLE hRM j)| * lam j *
            Real.sqrt (w (Fin.castLE hRN j)) / Real.sqrt z =
          yTilde (Fin.castLE hRM j) ^ 2 := by
      calc
        |yTilde (Fin.castLE hRM j)| * lam j *
            Real.sqrt (w (Fin.castLE hRN j)) / Real.sqrt z
            = |yTilde (Fin.castLE hRM j)| *
                (lam j * Real.sqrt (w (Fin.castLE hRN j))) / Real.sqrt z := by ring
        _ = |yTilde (Fin.castLE hRM j)| *
              (|yTilde (Fin.castLE hRM j)| * Real.sqrt z) / Real.sqrt z := by rw [hrel]
        _ = yTilde (Fin.castLE hRM j) ^ 2 := by
              field_simp [hsqrtz_pos.ne']
              exact sq_abs _
    have hw_eq : w (Fin.castLE hRN j) = (yTilde (Fin.castLE hRM j) ^ 2 / lam j ^ 2) * z := by
      have hsq := congrArg (· ^ 2) hrel
      rw [mul_pow, Real.sq_sqrt hw_pos.le, mul_pow, sq_abs, Real.sq_sqrt hz.le] at hsq
      field_simp [hlamj.ne']
      linarith
    refine ⟨⟨fun _ ↦ ⟨hw_pos, hη_zero⟩, fun h ↦ absurd h hy_ne⟩, hcross, hw_eq, ?_⟩
    simp [nuZeroEta_castLE, hy_ne, hη_zero]
  · have hη_val : η (Fin.castLE hRN j) = (1 / 2 : ℝ) * lam j ^ 2 := by linarith
    refine ⟨⟨fun h ↦ absurd hy_zero h, fun _ ↦ ⟨hw_zero, hη_val⟩⟩, ?_, ?_, ?_⟩
    · simp [hy_zero, hw_zero]
    · simp [hy_zero, hw_zero]
    · simp [nuZeroEta_castLE, hy_zero, hη_val]

/-- Complete forward characterization of any general KKT solution with `ν = 0`
(`main_SP.tex`, Eqs. `\label{etai0}`). -/
theorem kkt_nu_zero_characterization {M N R : ℕ} {hRM : R ≤ M} {hRN : R ≤ N}
    {lam : Fin R → ℝ} {yTilde : Fin M → ℝ} {σeSq σepsSq : ℝ}
    {w : Fin N → ℝ} {z : ℝ} {η : Fin N → ℝ}
    (hM : 1 ≤ M) (hσe : 0 < σeSq) (hlam : ∀ j : Fin R, 0 < lam j)
    (hKKT : IsGeneralKKT hRM hRN lam yTilde σeSq σepsSq w z 0 η) :
    (∀ i : Fin N, R ≤ (i : ℕ) → η i = 0) ∧
      0 < tailNormSq R yTilde ∧
      R < M ∧
      z = (M : ℝ) / tailNormSq R yTilde ∧
      (∀ j : Fin R,
        w (Fin.castLE hRN j) =
          (yTilde (Fin.castLE hRM j) ^ 2 / lam j ^ 2) * ((M : ℝ) / tailNormSq R yTilde)) ∧
      η = nuZeroEta hRM lam yTilde ∧
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ R ≤ (i : ℕ)), w i =
        thresholdS hRM lam yTilde σeSq σepsSq ∧
      0 ≤ thresholdS hRM lam yTilde σeSq σepsSq := by
  have htail_η : ∀ i : Fin N, R ≤ (i : ℕ) → η i = 0 := by
    intro i hi
    have h := (eta_tail_eq hKKT hi).1
    linarith
  have hmode := fun j ↦ kkt_nu_zero_prefix_mode hlam hKKT j
  rw [isGeneralKKT_def] at hKKT
  rcases hKKT with ⟨hfeas, _, _, _, _, hgradz⟩
  rw [isLiftedFeasible_iff] at hfeas
  rcases hfeas with ⟨hz, hw_nonneg, hsum1⟩
  have hcancel :
      ∑ j : Fin R, (1 / 2 : ℝ) * |yTilde (Fin.castLE hRM j)| * lam j *
          Real.sqrt (w (Fin.castLE hRN j)) / Real.sqrt z =
        ∑ j : Fin R, (1 / 2 : ℝ) * yTilde (Fin.castLE hRM j) ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcj := (hmode j).2.1
    calc
      (1 / 2 : ℝ) * |yTilde (Fin.castLE hRM j)| * lam j *
          Real.sqrt (w (Fin.castLE hRN j)) / Real.sqrt z
          = (1 / 2 : ℝ) * (|yTilde (Fin.castLE hRM j)| * lam j *
              Real.sqrt (w (Fin.castLE hRN j)) / Real.sqrt z) := by ring
      _ = (1 / 2 : ℝ) * yTilde (Fin.castLE hRM j) ^ 2 := by rw [hcj]
  rw [hcancel, zero_mul, add_zero, sub_self, zero_add] at hgradz
  have hdiv_assoc : (1 / 2 : ℝ) * (M : ℝ) / z = (1 / 2 : ℝ) * ((M : ℝ) / z) := by ring
  have htail_eq_div : tailNormSq R yTilde = (M : ℝ) / z := by linarith [hgradz, hdiv_assoc]
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  have htail_pos : 0 < tailNormSq R yTilde := by
    rw [htail_eq_div]
    exact div_pos hM_pos hz
  have hRM_lt : R < M := by
    by_contra hnot
    have hMR : M ≤ R := not_lt.mp hnot
    rw [tailNormSq_of_le hMR] at htail_pos
    exact lt_irrefl 0 htail_pos
  have hz_eq : z = (M : ℝ) / tailNormSq R yTilde := by
    rw [htail_eq_div, div_div_cancel₀ hM_pos.ne']
  have hw_prefix : ∀ j : Fin R,
      w (Fin.castLE hRN j) =
        (yTilde (Fin.castLE hRM j) ^ 2 / lam j ^ 2) * ((M : ℝ) / tailNormSq R yTilde) := by
    intro j
    rw [(hmode j).2.2.1, hz_eq]
  have hη_eq : η = nuZeroEta hRM lam yTilde := by
    funext i
    by_cases hi : (i : ℕ) < R
    · exact (hmode ⟨i.1, hi⟩).2.2.2
    · rw [htail_η i (not_lt.mp hi), nuZeroEta_of_ge hRM lam yTilde (not_lt.mp hi)]
  have hsum_tail :
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ R ≤ (i : ℕ)), w i =
        thresholdS hRM lam yTilde σeSq σepsSq := by
    rw [sum_fin_eq_sum_prefix_add_tail hRN (fun i ↦ σeSq * w i)] at hsum1
    have hpref_sum :
        ∑ j : Fin R, σeSq * w (Fin.castLE hRN j) =
          (∑ j : Fin R, σeSq * (yTilde (Fin.castLE hRM j) ^ 2 / lam j ^ 2)) *
            ((M : ℝ) / tailNormSq R yTilde) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hw_prefix j]
      ring
    have htail_sum_eq :
        ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ R ≤ (i : ℕ)), σeSq * w i =
          σeSq * ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ R ≤ (i : ℕ)), w i :=
      (Finset.mul_sum _ _ _).symm
    rw [hpref_sum, htail_sum_eq, hz_eq] at hsum1
    rw [thresholdS_def]
    apply mul_left_cancel₀ hσe.ne'
    have hdist :
        σeSq * (1 / σeSq -
            ((∑ j : Fin R, yTilde (Fin.castLE hRM j) ^ 2 / lam j ^ 2) + σepsSq / σeSq) *
              ((M : ℝ) / tailNormSq R yTilde)) =
          1 - ((∑ j : Fin R, σeSq * (yTilde (Fin.castLE hRM j) ^ 2 / lam j ^ 2)) + σepsSq) *
            ((M : ℝ) / tailNormSq R yTilde) := by
      have h1 : σeSq * (1 / σeSq) = 1 := mul_one_div_cancel hσe.ne'
      have h2 : σeSq * (σepsSq / σeSq) = σepsSq := mul_div_cancel₀ σepsSq hσe.ne'
      calc
        σeSq * (1 / σeSq -
            ((∑ j : Fin R, yTilde (Fin.castLE hRM j) ^ 2 / lam j ^ 2) + σepsSq / σeSq) *
              ((M : ℝ) / tailNormSq R yTilde))
            = σeSq * (1 / σeSq) -
                (σeSq * ∑ j : Fin R, yTilde (Fin.castLE hRM j) ^ 2 / lam j ^ 2 +
                  σeSq * (σepsSq / σeSq)) * ((M : ℝ) / tailNormSq R yTilde) := by ring
        _ = 1 - ((∑ j : Fin R, σeSq * (yTilde (Fin.castLE hRM j) ^ 2 / lam j ^ 2)) + σepsSq) *
              ((M : ℝ) / tailNormSq R yTilde) := by
              rw [h1, h2, Finset.mul_sum]
    rw [hdist]
    linarith
  have hS_nonneg : 0 ≤ thresholdS hRM lam yTilde σeSq σepsSq := by
    rw [← hsum_tail]
    exact Finset.sum_nonneg fun i _ ↦ hw_nonneg i
  exact ⟨htail_η, htail_pos, hRM_lt, hz_eq, hw_prefix, hη_eq, hsum_tail, hS_nonneg⟩

/-- In the full-column-rank case `R = N`, any `ν = 0` KKT point forces `thresholdS = 0`
(`main_SP.tex`, Subsubsection `\label{subsubcase2}`, line 646). -/
theorem thresholdS_eq_zero_of_kkt_nu_zero_rank_eq {M N R : ℕ} {hRM : R ≤ M} {hRN : R ≤ N}
    {lam : Fin R → ℝ} {yTilde : Fin M → ℝ} {σeSq σepsSq : ℝ}
    {w : Fin N → ℝ} {z : ℝ} {η : Fin N → ℝ}
    (hM : 1 ≤ M) (hσe : 0 < σeSq) (hlam : ∀ j : Fin R, 0 < lam j) (hRN_eq : R = N)
    (hKKT : IsGeneralKKT hRM hRN lam yTilde σeSq σepsSq w z 0 η) :
    thresholdS hRM lam yTilde σeSq σepsSq = 0 := by
  have hsum := (kkt_nu_zero_characterization hM hσe hlam hKKT).2.2.2.2.2.2.1
  rw [← hsum]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hge : R ≤ (i : ℕ) := (Finset.mem_filter.mp hi).2
  omega

/-- Converse KKT verification for Case `ν = 0` given any nonnegative tail allocation `wTail`
summing to `thresholdS` (`main_SP.tex`, Subsections `\label{subsubcase1}`–`\label{subsubcase2}`). -/
theorem isGeneralKKT_nu_zero_of_tail_sum {M N R : ℕ} (hRM : R ≤ M) (hRN : R ≤ N)
    {lam : Fin R → ℝ} {yTilde : Fin M → ℝ} {σeSq σepsSq : ℝ} {wTail : Fin N → ℝ}
    (hM : 1 ≤ M) (hσe : 0 < σeSq) (hlam : ∀ j : Fin R, 0 < lam j)
    (htail : 0 < tailNormSq R yTilde)
    (hwTail_nonneg : ∀ i : Fin N, R ≤ (i : ℕ) → 0 ≤ wTail i)
    (hwTail_sum :
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ R ≤ (i : ℕ)), wTail i =
        thresholdS hRM lam yTilde σeSq σepsSq) :
    let zStar := (M : ℝ) / tailNormSq R yTilde
    IsGeneralKKT hRM hRN lam yTilde σeSq σepsSq
      (nuZeroW hRM lam yTilde wTail zStar) zStar 0 (nuZeroEta hRM lam yTilde) := by
  intro zStar
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  have hz_pos : 0 < zStar := div_pos hM_pos htail
  have hsqrtz_pos : 0 < Real.sqrt zStar := Real.sqrt_pos.mpr hz_pos
  rw [isGeneralKKT_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isLiftedFeasible_iff]
    refine ⟨hz_pos, fun i ↦ ?_, ?_⟩
    · by_cases hi : (i : ℕ) < R
      · simp only [nuZeroW_def, hi, ↓reduceDIte]
        exact mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) hz_pos.le
      · rw [nuZeroW_of_ge hRM lam yTilde wTail zStar (not_lt.mp hi)]
        exact hwTail_nonneg i (not_lt.mp hi)
    · rw [sum_fin_eq_sum_prefix_add_tail hRN]
      have hpref :
          ∑ j : Fin R, σeSq * nuZeroW hRM lam yTilde wTail zStar (Fin.castLE hRN j) =
            (∑ j : Fin R, σeSq * (yTilde (Fin.castLE hRM j) ^ 2 / lam j ^ 2)) * zStar := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [nuZeroW_castLE]
        ring
      have htail_eq :
          ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ R ≤ (i : ℕ)),
              σeSq * nuZeroW hRM lam yTilde wTail zStar i =
            σeSq * thresholdS hRM lam yTilde σeSq σepsSq := by
        rw [← hwTail_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [nuZeroW_of_ge hRM lam yTilde wTail zStar (Finset.mem_filter.mp hi).2]
      rw [hpref, htail_eq, thresholdS_def]
      have h1 : σeSq * (1 / σeSq) = 1 := mul_one_div_cancel hσe.ne'
      have h2 : σeSq * (σepsSq / σeSq) = σepsSq := mul_div_cancel₀ σepsSq hσe.ne'
      calc
        (∑ j : Fin R, σeSq * (yTilde (Fin.castLE hRM j) ^ 2 / lam j ^ 2)) * zStar +
            σeSq * (1 / σeSq -
              ((∑ j : Fin R, yTilde (Fin.castLE hRM j) ^ 2 / lam j ^ 2) + σepsSq / σeSq) *
                zStar) + σepsSq * zStar
            = σeSq * (1 / σeSq) +
                ((∑ j : Fin R, σeSq * (yTilde (Fin.castLE hRM j) ^ 2 / lam j ^ 2)) -
                  σeSq * (∑ j : Fin R, yTilde (Fin.castLE hRM j) ^ 2 / lam j ^ 2) +
                  (σepsSq - σeSq * (σepsSq / σeSq))) * zStar := by ring
        _ = 1 := by rw [h1, h2, Finset.mul_sum]; ring
  · intro i
    by_cases hi : (i : ℕ) < R
    · simp only [nuZeroEta_def, hi, ↓reduceDIte]
      split_ifs
      · exact mul_nonneg (by norm_num) (sq_nonneg _)
      · exact le_refl 0
    · simp [nuZeroEta_of_ge hRM lam yTilde (not_lt.mp hi)]
  · intro i
    by_cases hi : (i : ℕ) < R
    · rw [nuZeroEta_def, nuZeroW_def]
      simp only [hi, ↓reduceDIte]
      split_ifs with hy
      · rw [hy]; ring
      · ring
    · simp [nuZeroEta_of_ge hRM lam yTilde (not_lt.mp hi)]
  · intro j
    have hlamj : 0 < lam j := hlam j
    by_cases hy : yTilde (Fin.castLE hRM j) = 0
    · right
      simp [nuZeroW_castLE, nuZeroEta_castLE, hy]
    · left
      have hw_pos : 0 < nuZeroW hRM lam yTilde wTail zStar (Fin.castLE hRN j) := by
        rw [nuZeroW_castLE]
        exact mul_pos (div_pos (sq_pos_of_ne_zero hy) (sq_pos_of_pos hlamj)) hz_pos
      refine ⟨hw_pos, ?_⟩
      have hsqrtw :
          Real.sqrt (nuZeroW hRM lam yTilde wTail zStar (Fin.castLE hRN j)) =
            (|yTilde (Fin.castLE hRM j)| / lam j) * Real.sqrt zStar := by
        rw [nuZeroW_castLE]
        have hsq :
            (yTilde (Fin.castLE hRM j) ^ 2 / lam j ^ 2) * zStar =
              ((|yTilde (Fin.castLE hRM j)| / lam j) * Real.sqrt zStar) ^ 2 := by
          rw [mul_pow, div_pow, sq_abs, Real.sq_sqrt hz_pos.le]
        rw [hsq, Real.sqrt_sq]
        exact mul_nonneg (div_nonneg (abs_nonneg _) hlamj.le) hsqrtz_pos.le
      have hηj : nuZeroEta hRM lam yTilde (Fin.castLE hRN j) = 0 := by
        rw [nuZeroEta_castLE, ite_eq_right_iff]
        exact fun h ↦ absurd h hy
      rw [hsqrtw, hηj]
      have habs_ne : |yTilde (Fin.castLE hRM j)| ≠ 0 := abs_ne_zero.mpr hy
      field_simp [hlamj.ne', hsqrtz_pos.ne', habs_ne]
      ring
  · intro i hi
    simp [nuZeroEta_of_ge hRM lam yTilde hi]
  · have hcross :
        ∑ j : Fin R, (1 / 2 : ℝ) * |yTilde (Fin.castLE hRM j)| * lam j *
            Real.sqrt (nuZeroW hRM lam yTilde wTail zStar (Fin.castLE hRN j)) /
            Real.sqrt zStar =
          ∑ j : Fin R, (1 / 2 : ℝ) * yTilde (Fin.castLE hRM j) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hlamj : 0 < lam j := hlam j
      have hsqrtw :
          Real.sqrt (nuZeroW hRM lam yTilde wTail zStar (Fin.castLE hRN j)) =
            (|yTilde (Fin.castLE hRM j)| / lam j) * Real.sqrt zStar := by
        rw [nuZeroW_castLE]
        have hsq :
            (yTilde (Fin.castLE hRM j) ^ 2 / lam j ^ 2) * zStar =
              ((|yTilde (Fin.castLE hRM j)| / lam j) * Real.sqrt zStar) ^ 2 := by
          rw [mul_pow, div_pow, sq_abs, Real.sq_sqrt hz_pos.le]
        rw [hsq, Real.sqrt_sq]
        exact mul_nonneg (div_nonneg (abs_nonneg _) hlamj.le) hsqrtz_pos.le
      rw [hsqrtw]
      field_simp [hlamj.ne', hsqrtz_pos.ne']
      rw [sq_abs]
    rw [hcross]
    have hdiv : (1 / 2 : ℝ) * (M : ℝ) / zStar = (1 / 2 : ℝ) * tailNormSq R yTilde := by
      dsimp only [zStar]
      field_simp [hM_pos.ne', htail.ne']
    linarith

/-- When all prefix coordinates `ỹ_j` (`j < R`) are nonzero, the `ν = 0` KKT construction
satisfies the interior KKT system with dual multiplier `η = 0`. -/
theorem isInteriorKKT_nu_zero_of_tail_sum {M N R : ℕ} (hRM : R ≤ M) (hRN : R ≤ N)
    {lam : Fin R → ℝ} {yTilde : Fin M → ℝ} {σeSq σepsSq : ℝ} {wTail : Fin N → ℝ}
    (hM : 1 ≤ M) (hσe : 0 < σeSq) (hlam : ∀ j : Fin R, 0 < lam j)
    (htail : 0 < tailNormSq R yTilde)
    (hy_ne : ∀ j : Fin R, yTilde (Fin.castLE hRM j) ≠ 0)
    (hwTail_nonneg : ∀ i : Fin N, R ≤ (i : ℕ) → 0 ≤ wTail i)
    (hwTail_sum :
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ R ≤ (i : ℕ)), wTail i =
        thresholdS hRM lam yTilde σeSq σepsSq) :
    let zStar := (M : ℝ) / tailNormSq R yTilde
    IsInteriorKKT hRM hRN lam yTilde σeSq σepsSq
      (nuZeroW hRM lam yTilde wTail zStar) zStar 0 0 := by
  intro zStar
  have hgen :=
    isGeneralKKT_nu_zero_of_tail_sum hRM hRN hM hσe hlam htail hwTail_nonneg hwTail_sum
  have hη_zero : nuZeroEta hRM lam yTilde = (0 : Fin N → ℝ) := by
    funext i
    by_cases hi : (i : ℕ) < R
    · rw [nuZeroEta_def]
      simp only [hi, ↓reduceDIte, Pi.zero_apply, ite_eq_right_iff]
      exact fun h ↦ absurd h (hy_ne ⟨i.1, hi⟩)
    · simp [nuZeroEta_of_ge hRM lam yTilde (not_lt.mp hi)]
  rw [hη_zero] at hgen
  rw [isGeneralKKT_def] at hgen
  rcases hgen with ⟨hfeas, hη, hcomp, hmode, htail_g, hgradz⟩
  rw [isInteriorKKT_def]
  refine ⟨hfeas, fun j ↦ ?_, hη, hcomp, fun j ↦ ?_, htail_g, hgradz⟩
  · rcases hmode j with ⟨hw, _⟩ | ⟨_, hy0, _⟩
    · exact hw
    · exact absurd hy0 (hy_ne j)
  · rcases hmode j with ⟨_, hg⟩ | ⟨_, hy0, _⟩
    · exact hg
    · exact absurd hy0 (hy_ne j)

/-- Canonical converse KKT construction in the rank-deficient regime `R < N` whenever
`0 ≤ thresholdS` (`main_SP.tex`, Subsubsection `\label{subsubcase1}`, Eq. `\label{sumgeq0}`). -/
theorem isGeneralKKT_nu_zero_of_thresholdS_nonneg {M N R : ℕ} (hRM : R ≤ M)
    {lam : Fin R → ℝ} {yTilde : Fin M → ℝ} {σeSq σepsSq : ℝ}
    (hRN_lt : R < N) (hM : 1 ≤ M) (hσe : 0 < σeSq) (hlam : ∀ j : Fin R, 0 < lam j)
    (htail : 0 < tailNormSq R yTilde)
    (hS : 0 ≤ thresholdS hRM lam yTilde σeSq σepsSq) :
    let zStar := (M : ℝ) / tailNormSq R yTilde
    let wTail : Fin N → ℝ :=
      fun i ↦ if (i : ℕ) = R then thresholdS hRM lam yTilde σeSq σepsSq else 0
    IsGeneralKKT hRM hRN_lt.le lam yTilde σeSq σepsSq
      (nuZeroW hRM lam yTilde wTail zStar) zStar 0 (nuZeroEta hRM lam yTilde) := by
  intro zStar wTail
  refine isGeneralKKT_nu_zero_of_tail_sum hRM hRN_lt.le hM hσe hlam htail (fun i _ ↦ ?_) ?_
  · dsimp only [wTail]
    split_ifs
    · exact hS
    · exact le_refl 0
  · rw [Finset.sum_eq_single (⟨R, hRN_lt⟩ : Fin N)]
    · simp [wTail]
    · intro i _ hi_ne
      have hval_ne : (i : ℕ) ≠ R := fun h ↦ hi_ne (Fin.ext h)
      simp [wTail, hval_ne]
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨R, hRN_lt⟩ : Fin N), le_refl R⟩) hnot

/-- Converse KKT construction in the full-column-rank regime `R = N` when `thresholdS = 0`
(`main_SP.tex`, Subsubsection `\label{subsubcase2}`). -/
theorem isGeneralKKT_nu_zero_of_rank_eq_of_thresholdS_eq_zero {M N R : ℕ}
    (hRM : R ≤ M) (hRN : R ≤ N)
    {lam : Fin R → ℝ} {yTilde : Fin M → ℝ} {σeSq σepsSq : ℝ}
    (hRN_eq : R = N) (hM : 1 ≤ M) (hσe : 0 < σeSq) (hlam : ∀ j : Fin R, 0 < lam j)
    (htail : 0 < tailNormSq R yTilde)
    (hS : thresholdS hRM lam yTilde σeSq σepsSq = 0) :
    let zStar := (M : ℝ) / tailNormSq R yTilde
    IsGeneralKKT hRM hRN lam yTilde σeSq σepsSq
      (nuZeroW hRM lam yTilde 0 zStar) zStar 0 (nuZeroEta hRM lam yTilde) := by
  refine isGeneralKKT_nu_zero_of_tail_sum hRM hRN hM hσe hlam htail (fun _ _ ↦ le_refl 0) ?_
  rw [hS]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hge : R ≤ (i : ℕ) := (Finset.mem_filter.mp hi).2
  omega

/-- Primal recovery identity for Case `ν = 0` (`main_SP.tex`, Eqs. `\label{widetildexjMLnu0}`). -/
theorem recoverRotXFromLifted_nuZeroW {M N R : ℕ} (hRM : R ≤ M)
    {lam : Fin R → ℝ} (yTilde : Fin M → ℝ) (wTail sgn : Fin N → ℝ) {zStar : ℝ}
    (hlam : ∀ j : Fin R, 0 < lam j) (hz : 0 < zStar) :
    recoverRotXFromLifted hRM yTilde sgn (nuZeroW hRM lam yTilde wTail zStar) zStar =
      reconstructRotXNuZero hRM lam yTilde wTail sgn zStar := by
  funext i
  rw [recoverRotXFromLifted_def, reconstructRotXNuZero_def]
  split_ifs with hi
  · let j : Fin R := ⟨i.1, hi⟩
    have hlamj : 0 < lam j := hlam j
    have hdiv :
        nuZeroW hRM lam yTilde wTail zStar i / zStar =
          (|yTilde (Fin.castLE hRM j)| / lam j) ^ 2 := by
      simp only [nuZeroW_def, hi, ↓reduceDIte]
      rw [mul_div_cancel_right₀ _ hz.ne', div_pow, sq_abs]
    rw [hdiv, Real.sqrt_sq (div_nonneg (abs_nonneg _) hlamj.le)]
    calc
      realSign (yTilde (Fin.castLE hRM j)) * (|yTilde (Fin.castLE hRM j)| / lam j)
          = (realSign (yTilde (Fin.castLE hRM j)) * |yTilde (Fin.castLE hRM j)|) / lam j := by ring
      _ = yTilde (Fin.castLE hRM j) / lam j := by rw [realSign_mul_abs]
  · simp [nuZeroW_def, hi]

/-- Unconstrained minimization property in `main_SP.tex`, Subsubsection `\label{subsubcase2}`,
line 507: for any `ỹ` with `0 < tailNormSq R ỹ`, `(w*, z*)` with `z* = M / ‖ỹ_{R+1:M}‖_2^2` and
`w*_j = (ỹ_j^2 / λ_j^2) z*` globally minimizes `liftedObj` over the entire unconstrained domain
`liftedDomain N`. -/
theorem liftedObj_nuZeroW_le_of_mem_liftedDomain {M N R : ℕ} (hRM : R ≤ M) (hRN : R ≤ N)
    {lam : Fin R → ℝ} {yTilde : Fin M → ℝ} (wTail : Fin N → ℝ)
    (hM : 1 ≤ M) (hlam : ∀ j : Fin R, 0 < lam j) (htail : 0 < tailNormSq R yTilde)
    {w : Fin N → ℝ} {z : ℝ} (hdom : (w, z) ∈ liftedDomain N) :
    let zStar := (M : ℝ) / tailNormSq R yTilde
    liftedObj hRM hRN lam yTilde (nuZeroW hRM lam yTilde wTail zStar) zStar ≤
      liftedObj hRM hRN lam yTilde w z := by
  intro zStar
  rw [mem_liftedDomain_iff] at hdom
  rcases hdom with ⟨hw_nonneg, hz_pos⟩
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  have hzStar_pos : 0 < zStar := div_pos hM_pos htail
  have hsq_decomp : ∀ (w' : Fin N → ℝ) (z' : ℝ), (∀ j : Fin R, 0 ≤ w' (Fin.castLE hRN j)) →
      0 < z' →
      liftedObj hRM hRN lam yTilde w' z' =
        (∑ j : Fin R,
            (1 / 2 : ℝ) *
              (|yTilde (Fin.castLE hRM j)| * Real.sqrt z' -
                lam j * Real.sqrt (w' (Fin.castLE hRN j))) ^ 2) +
          ((1 / 2 : ℝ) * tailNormSq R yTilde * z' - (1 / 2 : ℝ) * (M : ℝ) * Real.log z') := by
    intro w' z' hw' hz'
    rw [liftedObj_def, add_sub_assoc]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.sqrt_mul (hw' j)]
    have hsz : Real.sqrt z' ^ 2 = z' := Real.sq_sqrt hz'.le
    have hsw : Real.sqrt (w' (Fin.castLE hRN j)) ^ 2 = w' (Fin.castLE hRN j) :=
      Real.sq_sqrt (hw' j)
    have hy2 : |yTilde (Fin.castLE hRM j)| ^ 2 = yTilde (Fin.castLE hRM j) ^ 2 := sq_abs _
    calc
      (1 / 2 : ℝ) * (yTilde (Fin.castLE hRM j) ^ 2 * z' + lam j ^ 2 * w' (Fin.castLE hRN j) -
          2 * |yTilde (Fin.castLE hRM j)| * lam j *
            (Real.sqrt (w' (Fin.castLE hRN j)) * Real.sqrt z'))
          = (1 / 2 : ℝ) *
              (|yTilde (Fin.castLE hRM j)| ^ 2 * Real.sqrt z' ^ 2 +
                lam j ^ 2 * Real.sqrt (w' (Fin.castLE hRN j)) ^ 2 -
                2 * |yTilde (Fin.castLE hRM j)| * lam j *
                  (Real.sqrt (w' (Fin.castLE hRN j)) * Real.sqrt z')) := by
              rw [hsz, hsw, hy2]
      _ = (1 / 2 : ℝ) *
            (|yTilde (Fin.castLE hRM j)| * Real.sqrt z' -
              lam j * Real.sqrt (w' (Fin.castLE hRN j))) ^ 2 := by ring
  have hwStar_nonneg : ∀ j : Fin R, 0 ≤ nuZeroW hRM lam yTilde wTail zStar (Fin.castLE hRN j) := by
    intro j
    rw [nuZeroW_castLE]
    exact mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) hzStar_pos.le
  rw [hsq_decomp _ _ hwStar_nonneg hzStar_pos,
    hsq_decomp w z (fun j ↦ hw_nonneg _) hz_pos]
  have hstar_sq_zero :
      ∑ j : Fin R,
          (1 / 2 : ℝ) *
            (|yTilde (Fin.castLE hRM j)| * Real.sqrt zStar -
              lam j * Real.sqrt (nuZeroW hRM lam yTilde wTail zStar (Fin.castLE hRN j))) ^ 2 =
        0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hlamj : 0 < lam j := hlam j
    have hsqrtw :
        Real.sqrt (nuZeroW hRM lam yTilde wTail zStar (Fin.castLE hRN j)) =
          (|yTilde (Fin.castLE hRM j)| / lam j) * Real.sqrt zStar := by
      rw [nuZeroW_castLE]
      have hsq :
          (yTilde (Fin.castLE hRM j) ^ 2 / lam j ^ 2) * zStar =
            ((|yTilde (Fin.castLE hRM j)| / lam j) * Real.sqrt zStar) ^ 2 := by
        rw [mul_pow, div_pow, sq_abs, Real.sq_sqrt hzStar_pos.le]
      rw [hsq, Real.sqrt_sq]
      exact mul_nonneg (div_nonneg (abs_nonneg _) hlamj.le) (Real.sqrt_nonneg _)
    rw [hsqrtw]
    have hcancel : lam j * ((|yTilde (Fin.castLE hRM j)| / lam j) * Real.sqrt zStar) =
        |yTilde (Fin.castLE hRM j)| * Real.sqrt zStar := by
      field_simp [hlamj.ne']
    rw [hcancel, sub_self]
    ring
  rw [hstar_sq_zero, zero_add]
  have hsq_nonneg :
      0 ≤ ∑ j : Fin R,
        (1 / 2 : ℝ) *
          (|yTilde (Fin.castLE hRM j)| * Real.sqrt z -
            lam j * Real.sqrt (w (Fin.castLE hRN j))) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (by norm_num) (sq_nonneg _)
  have hlog_le : Real.log (z / zStar) ≤ z / zStar - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hz_pos hzStar_pos)
  have hlog_div : Real.log (z / zStar) = Real.log z - Real.log zStar :=
    Real.log_div hz_pos.ne' hzStar_pos.ne'
  have hTzStar : tailNormSq R yTilde * zStar = (M : ℝ) :=
    mul_div_cancel₀ (M : ℝ) htail.ne'
  have hMz : (M : ℝ) * (z / zStar) = tailNormSq R yTilde * z := by
    dsimp only [zStar]
    field_simp [hM_pos.ne', htail.ne']
  have hz_bound :
      (1 / 2 : ℝ) * tailNormSq R yTilde * zStar - (1 / 2 : ℝ) * (M : ℝ) * Real.log zStar ≤
        (1 / 2 : ℝ) * tailNormSq R yTilde * z - (1 / 2 : ℝ) * (M : ℝ) * Real.log z := by
    have hmul := mul_le_mul_of_nonneg_left (hlog_div ▸ hlog_le) (show (0 : ℝ) ≤ (1 / 2 : ℝ) * M by
      positivity)
    linarith [hTzStar, hMz]
  linarith

end Papers.arxiv_2507_11249
