module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Anastasiou, Piotr Fryzlewicz,
   "Non-parametric multiple change-point detection", arXiv:2504.21379,
   https://arxiv.org/abs/2504.21379v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_21379.Isolation

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Dirac

/-!
# Main Consistency Theorems, Solution Path, BIC, Sparse Grid, and Witness for NPID

Main theoretical and algorithmic results from Andreas Anastasiou and Piotr Fryzlewicz,
*"Non-parametric multiple change-point detection"* (`arXiv:2504.21379`):
1. Universal threshold constants `C₁Const = 132`, `CUnderConst = 400`,
   `C₂Const = 1 / √6 - 4 / 400`.
2. Finite-sample probability bound `npid_finiteSample_consistency` for arbitrary `T ≥ 13`, `N ≥ 1`,
   `3 * lam ≤ δ_T`, combining `GoodEmpiricalEvent`, Assumption `(A1)`, and left/right peeling.
3. Asymptotic consistency: `consistency_theorem` (repaired Theorem 1 with growing `N(T)`,
   `3 * λ_T ≤ δ_T`, uniform signal condition, and `N(T) exp(-d_T c_min² / 16384) → 0`),
   `consistency_theorem_fixed_N` (unrestricted `d_T → ∞` when `N` is fixed), and
   `consistency_theorem_no_cp` (`N = 0` homogeneous null case).
4. Section 3.1 initial schedule bound `npid_initial_schedule_length_le` (`≤ 2 K`), Section 2.3
   solution-path & profile-BIC properties, and Section 3.3 sparse quantile grid monotonicity.
5. Joint intended-domain non-vacuity witness `exists_nontrivial_npid_consistency_witness` with
   `N = 2`, `δ = 10⁸`, `T = 3 * 10⁸`, `L_∞` mean-dominant norm, and success probability `> 1 / 2`.

## Main declarations

* `Papers.arxiv_2504_21379.C₁Const`, `C₁_const_def`, `CUnderConst`, `C_under_const_def`,
  `C₂Const`, `C₂_const_def`
* `Papers.arxiv_2504_21379.npid_finiteSample_consistency`
* `Papers.arxiv_2504_21379.consistency_theorem`,
  `Papers.arxiv_2504_21379.consistency_theorem_fixed_N`,
  `Papers.arxiv_2504_21379.consistency_theorem_no_cp`
* `Papers.arxiv_2504_21379.npid_initial_schedule_length_le`
* `Papers.arxiv_2504_21379.solutionPath_perm`, `solutionPath_length`,
  `bicModel_zero`, `bicModel_length_le`, `bicModel_pairwise_le`, `bicModel_subset`,
  `segEcdf_nonneg`, `segEcdf_le_one`, `profileLogLik_nonpos`, `npidBic_zero`, `npidBic_nonneg`,
  `sparseGrid_mono`, `sparseGrid_mem_Icc`
* `Papers.arxiv_2504_21379.exists_nontrivial_npid_consistency_witness`

## Source correspondence

* `main_arxiv.tex` (`arXiv:2504.21379v1`):
  * Theorem 1 (`main_arxiv.tex:461–470`) and Supplement §S3 Eq. (S35) (`main_arxiv.tex:1662`):
    `C₁Const`, `CUnderConst`, `C₂Const`, `npid_finiteSample_consistency`,
    `consistency_theorem`, `consistency_theorem_fixed_N`, `consistency_theorem_no_cp`.
  * Section 3.1 (`main_arxiv.tex:607`): `npid_initial_schedule_length_le`.
  * Section 2.3 Eqs. (12)–(14) (`main_arxiv.tex:503–520`):
    `solutionPath_perm` .. `npidBic_nonneg`.
  * Section 3.3 Eq. (15) (`main_arxiv.tex:678`): `sparseGrid_mono`, `sparseGrid_mem_Icc`.

## Formalization Notes

See `README.md#formalization-notes`, `Papers/arxiv_2504_21379/ErrataIsolation.lean`, and
`Papers/arxiv_2504_21379/Errata.lean` for discrepancies regarding `λ_T < δ_T` vs `λ_T ≤ δ_T / 3`
and growing-`N(T)` uniformity.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2504_21379

/-! ### 1. Threshold Constants and Finite-Sample Consistency -/

section ConsistencyTheory

/-- Universal lower threshold constant `C₁ = 132 > 4`
(Supplement §S3 Eq. (S35), `main_arxiv.tex:1662`). -/
@[expose] def C₁Const : ℝ := 132

/-- Definitional identity `C₁Const = 132`. -/
theorem C₁_const_def : C₁Const = 132 := rfl

/-- Universal Assumption `(A1)` minimum signal constant `\underline{C} = 400`
(Supplement §S3 Eq. (S35), `main_arxiv.tex:1662`). -/
@[expose] def CUnderConst : ℝ := 400

/-- Definitional identity `CUnderConst = 400`. -/
theorem C_under_const_def : CUnderConst = 400 := rfl

/-- Universal upper threshold constant `C₂ = 1 / √6 - 4 / \underline{C}`
(Supplement §S3 Eq. (S35), `main_arxiv.tex:1662`). -/
@[expose] def C₂Const : ℝ := 1 / √6 - 4 / CUnderConst

/-- Definitional identity `C₂Const = 1 / √6 - 4 / CUnderConst`. -/
theorem C₂_const_def : C₂Const = 1 / √6 - 4 / CUnderConst := rfl

/-- `4 < C₁Const`. -/
theorem C₁_const_gt_four : 4 < C₁Const := by
  rw [C₁Const]
  norm_num

/-- `0 < CUnderConst`. -/
theorem C_under_const_pos : 0 < CUnderConst := by
  rw [CUnderConst]
  norm_num

/-- `0 < C₂Const`. -/
theorem C₂_const_pos : 0 < C₂Const := by
  rw [C₂Const, CUnderConst]
  have h6_pos : (0 : ℝ) < √6 := Real.sqrt_pos.mpr (by norm_num)
  have hlt : √6 < 100 := by
    have hsq : (√6) ^ 2 < (100 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith
  have hdiv : (1 : ℝ) / 100 < 1 / √6 := one_div_lt_one_div_of_lt h6_pos hlt
  linarith

/-- Non-emptiness of the admissible threshold interval: `C₁Const < C₂Const * CUnderConst`. -/
theorem C₁_const_lt_C₂_mul_C_under : C₁Const < C₂Const * CUnderConst := by
  rw [C₁Const, C₂Const, CUnderConst]
  have h6_pos : (0 : ℝ) < √6 := Real.sqrt_pos.mpr (by norm_num)
  have hlt : 136 * √6 < 400 := by
    have hsq : (136 * √6) ^ 2 < (400 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith
  have hdiv : (136 : ℝ) < 400 / √6 := (lt_div_iff₀ h6_pos).mpr hlt
  have heq : (1 / √6 - 4 / 400) * 400 = 400 / √6 - 4 := by ring
  linarith

private lemma nat_abs_sub_le_of_lt_succ {a b k : ℕ} (h1 : a - b < k + 1) (h2 : b - a < k + 1) :
    |(a : ℝ) - (b : ℝ)| ≤ (k : ℝ) := by
  rw [abs_le]
  constructor
  · have : b - a ≤ k := by omega
    have hcast : ((b - a : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr this
    by_cases hba : a ≤ b
    · have : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := Nat.cast_sub hba
      linarith
    · have hab : (b : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr (by omega)
      linarith [Nat.cast_nonneg (α := ℝ) k]
  · have : a - b ≤ k := by omega
    have hcast : ((a - b : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr this
    by_cases hab : b ≤ a
    · have : ((a - b : ℕ) : ℝ) = (a : ℝ) - (b : ℝ) := Nat.cast_sub hab
      linarith
    · have hba : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr (by omega)
      linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma measureReal_compl_union_ge {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Good Bad : Set Ω) (hsub : Goodᶜ ⊆ Bad) :
    1 - P.real Bad ≤ P.real Good := by
  have huniv : (1 : ℝ) = P.real (Good ∪ Goodᶜ) := by
    rw [Set.union_compl_self, probReal_univ]
  have hle1 : P.real (Good ∪ Goodᶜ) ≤ P.real Good + P.real Goodᶜ := measureReal_union_le Good Goodᶜ
  have hle2 : P.real Goodᶜ ≤ P.real Bad := measureReal_mono hsub
  linarith

/-- **Finite-Sample NPID Consistency Bound (`1 ≤ N`):**
Under `IsPiecewiseLaw`, `13 ≤ T`, `1 ≤ N`, `1 ≤ lam`, `3 * lam ≤ minSpacing N r`,
`CUnderConst * √(log T) ≤ minSignalStrength`, threshold `C₁Const √(log T) ≤ zeta < C₂Const m_T`,
and `524288 ≤ d * C_tilde j ^ 2`, `npidSorted` recovers `N` change-points localized within
`d * (gamma j)^2` with probability at least
`1 - (2/T + ∑ P(sig fail) + ∑ 8 exp(-d C_tilde_j² / 16384))`. -/
theorem npid_finiteSample_consistency {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {T N lam : ℕ} {r : ℕ → ℕ}
    {segDist : ℕ → Measure ℝ} (hLaw : IsPiecewiseLaw P X T N r segDist)
    (hT : 13 ≤ T) (hN : 1 ≤ N)
    (hlam1 : 1 ≤ lam) (hlam3 : 3 * lam ≤ minSpacing N r)
    (L : MeanDominantNorm (Fin T)) {C_tilde gamma : ℕ → ℝ} {zeta d : ℝ}
    (hCpos : ∀ j, 1 ≤ j → j ≤ N → 0 < C_tilde j)
    (hgpos : ∀ j, 1 ≤ j → j ≤ N → 0 < gamma j)
    (hA1 : CUnderConst * √(Real.log T) ≤ minSignalStrength N hN r C_tilde gamma)
    (hzeta : C₁Const * √(Real.log T) ≤ zeta ∧
      zeta < C₂Const * minSignalStrength N hN r C_tilde gamma)
    (hd_pos : 0 < d)
    (hpeel_cond : ∀ j, 1 ≤ j → j ≤ N → 524288 ≤ d * (C_tilde j) ^ 2) :
    1 - (2 / (T : ℝ) +
        ∑ j ∈ Finset.Icc 1 N,
          P.real {ω | L (fun i ↦ segJump segDist j (X (i.val + 1) ω)) < C_tilde j / gamma j} +
        ∑ j ∈ Finset.Icc 1 N, 8 * Real.exp (-(d * (C_tilde j) ^ 2) / 16384)) ≤
      P.real {ω | (npidSorted (fun t ↦ X t ω) T lam zeta L).length = N ∧
        ∀ j, 1 ≤ j → j ≤ N →
          ∀ hj : j - 1 < (npidSorted (fun t ↦ X t ω) T lam zeta L).length,
            |(npidSorted (fun t ↦ X t ω) T lam zeta L)[j - 1]'hj - (r j : ℝ)| /
              (gamma j) ^ 2 ≤ d} := by
  let m₀ : ℕ → ℕ := fun j ↦ Nat.floor (d * (gamma j) ^ 2) + 1
  have hm₀_pos : ∀ j, 1 ≤ j → j ≤ N → 1 ≤ m₀ j := fun j _ _ ↦ Nat.succ_pos _
  let Good : Set Ω := {ω | (npidSorted (fun t ↦ X t ω) T lam zeta L).length = N ∧
    ∀ j, 1 ≤ j → j ≤ N →
      ∀ hj : j - 1 < (npidSorted (fun t ↦ X t ω) T lam zeta L).length,
        |(npidSorted (fun t ↦ X t ω) T lam zeta L)[j - 1]'hj - (r j : ℝ)| /
          (gamma j) ^ 2 ≤ d}
  let E_emp : Set Ω := {ω | ¬ GoodEmpiricalEvent P X T ω}
  let E_sig : Set Ω := ⋃ j ∈ Finset.Icc 1 N,
    {ω | L (fun i ↦ segJump segDist j (X (i.val + 1) ω)) < C_tilde j / gamma j}
  let E_peel : Set Ω := ⋃ j ∈ Finset.Icc 1 N,
    ({ω | leftPeelBad P X r segDist j (m₀ j) (C_tilde j / (32 * gamma j)) ω} ∪
     {ω | rightPeelBad P X r segDist j (m₀ j) (C_tilde j / (32 * gamma j)) ω})
  have hsub_compl : Goodᶜ ⊆ E_emp ∪ (E_sig ∪ E_peel) := by
    intro ω hω_not
    by_cases hgood : GoodEmpiricalEvent P X T ω
    · by_cases hsig : ∀ j, 1 ≤ j → j ≤ N →
          C_tilde j / gamma j ≤ L (fun i ↦ segJump segDist j (X (i.val + 1) ω))
      · by_cases hpeel : ∀ j, 1 ≤ j → j ≤ N →
            ¬ leftPeelBad P X r segDist j (m₀ j) (C_tilde j / (32 * gamma j)) ω ∧
            ¬ rightPeelBad P X r segDist j (m₀ j) (C_tilde j / (32 * gamma j)) ω
        · exfalso
          apply hω_not
          have hzeta132 : 132 * √(Real.log T) ≤ zeta := by
            simpa only [C₁Const] using hzeta.1
          have hsig_ok : ∀ j, 1 ≤ j → j ≤ N →
              0 < C_tilde j ∧ 0 < gamma j ∧
              C_tilde j / gamma j ≤ L (fun i ↦ segJump segDist j (X (i.val + 1) ω)) ∧
              zeta < (C_tilde j * √(min (segSpacing r j) (segSpacing r (j + 1)) : ℝ) / gamma j) /
                √6 - 4 * √(Real.log T) := by
            intro j hj1 hjN
            refine ⟨hCpos j hj1 hjN, hgpos j hj1 hjN, hsig j hj1 hjN, ?_⟩
            let m_j : ℝ := C_tilde j * √(min (segSpacing r j) (segSpacing r (j + 1)) : ℝ) / gamma j
            have hm_le : minSignalStrength N hN r C_tilde gamma ≤ m_j :=
              minSignalStrength_le hN r C_tilde gamma hj1 hjN
            have hm_log : CUnderConst * √(Real.log T) ≤ m_j := hA1.trans hm_le
            have h4_le : 4 * √(Real.log T) ≤ (4 / CUnderConst) * minSignalStrength N hN r
                C_tilde gamma := by
              have hC_ne : CUnderConst ≠ 0 := C_under_const_pos.ne'
              have h4nn : (0 : ℝ) ≤ 4 / CUnderConst :=
                div_nonneg (by norm_num) C_under_const_pos.le
              linarith [mul_le_mul_of_nonneg_left hA1 h4nn,
                show (4 / CUnderConst) * (CUnderConst * √(Real.log T)) =
                    4 * √(Real.log T) by
                  field_simp [hC_ne]]
            have h6_pos : (0 : ℝ) < √6 := Real.sqrt_pos.mpr (by norm_num)
            have hC2_le : C₂Const * minSignalStrength N hN r C_tilde gamma ≤
                m_j / √6 - 4 * √(Real.log T) := by
              rw [C₂Const, sub_mul, div_mul_eq_mul_div, one_mul]
              have hdiv6 : minSignalStrength N hN r C_tilde gamma / √6 ≤ m_j / √6 :=
                div_le_div_of_nonneg_right hm_le h6_pos.le
              linarith
            exact hzeta.2.trans_le hC2_le
          obtain ⟨hlen, hloc⟩ := npidSorted_correct_of_good hLaw hN hlam1 hlam3 L ω hgood
            hzeta132 hm₀_pos hsig_ok hpeel
          refine ⟨hlen, fun j hj1 hjN hj ↦ ?_⟩
          obtain ⟨h1, h2⟩ := hloc j hj1 hjN hj
          have habs := nat_abs_sub_le_of_lt_succ (k := Nat.floor (d * (gamma j) ^ 2)) h1 h2
          have hfloor : (Nat.floor (d * (gamma j) ^ 2) : ℝ) ≤ d * (gamma j) ^ 2 :=
            Nat.floor_le (by positivity)
          have hg_sq : 0 < (gamma j) ^ 2 := sq_pos_of_pos (hgpos j hj1 hjN)
          exact (div_le_iff₀ hg_sq).mpr (habs.trans hfloor)
        · right; right
          push Not at hpeel
          obtain ⟨j, hj1, hjN, hbad⟩ := hpeel
          refine Set.mem_iUnion₂.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjN⟩, ?_⟩
          by_cases hL : leftPeelBad P X r segDist j (m₀ j) (C_tilde j / (32 * gamma j)) ω
          · exact Set.mem_union_left _ hL
          · exact Set.mem_union_right _ (hbad hL)
      · right; left
        push Not at hsig
        obtain ⟨j, hj1, hjN, hlt⟩ := hsig
        exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjN⟩, hlt⟩
    · exact Set.mem_union_left _ hgood
  have hE_emp : P.real E_emp ≤ 2 / (T : ℝ) := measureReal_not_goodEmpiricalEvent_le hLaw hT
  have hE_sig : P.real E_sig ≤ ∑ j ∈ Finset.Icc 1 N,
      P.real {ω | L (fun i ↦ segJump segDist j (X (i.val + 1) ω)) < C_tilde j / gamma j} :=
    measureReal_biUnion_finset_le (Finset.Icc 1 N) _
  have hE_peel : P.real E_peel ≤
      ∑ j ∈ Finset.Icc 1 N, 8 * Real.exp (-(d * (C_tilde j) ^ 2) / 16384) := by
    refine (measureReal_biUnion_finset_le (Finset.Icc 1 N) _).trans
      (Finset.sum_le_sum fun j hj ↦ ?_)
    obtain ⟨hj1, hjN⟩ := Finset.mem_Icc.mp hj
    have hCj := hCpos j hj1 hjN
    have hgj := hgpos j hj1 hjN
    have hη_pos : 0 < C_tilde j / (32 * gamma j) := by positivity
    have hprod_ge : d * (C_tilde j) ^ 2 / 1024 ≤
        (m₀ j : ℝ) * (C_tilde j / (32 * gamma j)) ^ 2 := by
      have hm_gt : d * (gamma j) ^ 2 ≤ (m₀ j : ℝ) := by
        simpa only [m₀, Nat.cast_add, Nat.cast_one] using
          (Nat.lt_floor_add_one (d * (gamma j) ^ 2)).le
      have heq : (d * (gamma j) ^ 2) * (C_tilde j / (32 * gamma j)) ^ 2 =
          d * (C_tilde j) ^ 2 / 1024 := by
        have hg_ne : gamma j ≠ 0 := hgj.ne'
        field_simp [hg_ne]
        ring
      calc d * (C_tilde j) ^ 2 / 1024
          = (d * (gamma j) ^ 2) * (C_tilde j / (32 * gamma j)) ^ 2 := heq.symm
        _ ≤ (m₀ j : ℝ) * (C_tilde j / (32 * gamma j)) ^ 2 :=
            mul_le_mul_of_nonneg_right hm_gt (sq_nonneg _)
    have hcond_512 : 512 ≤ (m₀ j : ℝ) * (C_tilde j / (32 * gamma j)) ^ 2 := by
      have h512 : (512 : ℝ) ≤ d * (C_tilde j) ^ 2 / 1024 := by
        have := hpeel_cond j hj1 hjN
        linarith
      exact h512.trans hprod_ge
    have hexp_le : Real.exp (-((m₀ j : ℝ) * (C_tilde j / (32 * gamma j)) ^ 2) / 16) ≤
        Real.exp (-(d * (C_tilde j) ^ 2) / 16384) := by
      rw [Real.exp_le_exp]
      linarith
    have hL := (measureReal_leftPeelBad_le hLaw hj1 hjN (hm₀_pos j hj1 hjN) hη_pos hcond_512).trans
      (mul_le_mul_of_nonneg_left hexp_le (by norm_num))
    have hR := (measureReal_rightPeelBad_le hLaw hj1 hjN (hm₀_pos j hj1 hjN) hη_pos hcond_512).trans
      (mul_le_mul_of_nonneg_left hexp_le (by norm_num))
    have hu := measureReal_union_le (μ := P)
      {ω | leftPeelBad P X r segDist j (m₀ j) (C_tilde j / (32 * gamma j)) ω}
      {ω | rightPeelBad P X r segDist j (m₀ j) (C_tilde j / (32 * gamma j)) ω}
    linarith
  have hbad_le : P.real (E_emp ∪ (E_sig ∪ E_peel)) ≤
      2 / (T : ℝ) +
        ∑ j ∈ Finset.Icc 1 N,
          P.real {ω | L (fun i ↦ segJump segDist j (X (i.val + 1) ω)) < C_tilde j / gamma j} +
        ∑ j ∈ Finset.Icc 1 N, 8 * Real.exp (-(d * (C_tilde j) ^ 2) / 16384) := by
    calc P.real (E_emp ∪ (E_sig ∪ E_peel))
        ≤ P.real E_emp + P.real (E_sig ∪ E_peel) := measureReal_union_le _ _
      _ ≤ P.real E_emp + (P.real E_sig + P.real E_peel) :=
          add_le_add le_rfl (measureReal_union_le _ _)
      _ ≤ _ := by linarith
  exact (sub_le_sub_left hbad_le 1).trans (measureReal_compl_union_ge P Good _ hsub_compl)

/-- **Repaired Asymptotic Consistency Theorem:**
When `T n → ∞`, `1 ≤ N n`, `1 ≤ lam n` with `3 * lam n ≤ minSpacing (N n) (r n)`, uniform positive
signal constant `c_min ≤ C_tilde n j`, uniform Assumption `(A1)` signal concentration and magnitude
bound `CUnderConst * √(log (T n)) ≤ minSignalStrength`, admissible threshold
`C₁Const √(log (T n)) ≤ zeta n < C₂Const minSignalStrength`, and `d n → ∞` fast enough that
`N n * exp(-(d n * c_min^2) / 16384) → 0`, `npidSorted` is consistent in count and localization. -/
theorem consistency_theorem {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : ∀ n, ℕ → Ω n → ℝ} {T N lam : ℕ → ℕ} {r : ℕ → ℕ → ℕ} {segDist : ℕ → ℕ → Measure ℝ}
    (hLaw : ∀ n, IsPiecewiseLaw (P n) (X n) (T n) (N n) (r n) (segDist n))
    (hT : Tendsto (fun n ↦ (T n : ℝ)) atTop atTop)
    (hN : ∀ᶠ n in atTop, 1 ≤ N n)
    (hlam : ∀ᶠ n in atTop, 1 ≤ lam n ∧ 3 * lam n ≤ minSpacing (N n) (r n))
    (L : ∀ n, MeanDominantNorm (Fin (T n)))
    {C_tilde gamma : ℕ → ℕ → ℝ} {c_min : ℝ} (hc_min : 0 < c_min)
    (hC_min : ∀ᶠ n in atTop, ∀ j, 1 ≤ j → j ≤ N n → c_min ≤ C_tilde n j)
    (hgpos : ∀ᶠ n in atTop, ∀ j, 1 ≤ j → j ≤ N n → 0 < gamma n j)
    (hA1_prob : Tendsto (fun n ↦ ∑ j ∈ Finset.Icc 1 (N n),
      (P n).real {ω | L n (fun i ↦ segJump (segDist n) j (X n (i.val + 1) ω)) <
        C_tilde n j / gamma n j}) atTop (𝓝 0))
    (hA1_sig : ∀ᶠ n in atTop, ∀ hN' : 1 ≤ N n,
      CUnderConst * √(Real.log (T n)) ≤
        minSignalStrength (N n) hN' (r n) (C_tilde n) (gamma n))
    {zeta : ℕ → ℝ}
    (hzeta : ∀ᶠ n in atTop, ∀ hN' : 1 ≤ N n,
      C₁Const * √(Real.log (T n)) ≤ zeta n ∧
        zeta n < C₂Const * minSignalStrength (N n) hN' (r n) (C_tilde n) (gamma n))
    {d : ℕ → ℝ} (hd : Tendsto d atTop atTop)
    (hdN : Tendsto (fun n ↦ (N n : ℝ) * Real.exp (-(d n * c_min ^ 2) / 16384))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ (P n).real {ω |
      (npidSorted (fun t ↦ X n t ω) (T n) (lam n) (zeta n) (L n)).length = N n ∧
      ∀ j, 1 ≤ j → j ≤ N n →
        ∀ hj : j - 1 < (npidSorted (fun t ↦ X n t ω) (T n) (lam n) (zeta n) (L n)).length,
          |(npidSorted (fun t ↦ X n t ω) (T n) (lam n) (zeta n) (L n))[j - 1]'hj -
            (r n j : ℝ)| / (gamma n j) ^ 2 ≤ d n}) atTop (𝓝 1) := by
  let goodProb : ℕ → ℝ := fun n ↦ (P n).real {ω |
    (npidSorted (fun t ↦ X n t ω) (T n) (lam n) (zeta n) (L n)).length = N n ∧
    ∀ j, 1 ≤ j → j ≤ N n →
      ∀ hj : j - 1 < (npidSorted (fun t ↦ X n t ω) (T n) (lam n) (zeta n) (L n)).length,
        |(npidSorted (fun t ↦ X n t ω) (T n) (lam n) (zeta n) (L n))[j - 1]'hj -
          (r n j : ℝ)| / (gamma n j) ^ 2 ≤ d n}
  let err : ℕ → ℝ := fun n ↦
    2 / (T n : ℝ) +
      (∑ j ∈ Finset.Icc 1 (N n),
        (P n).real {ω | L n (fun i ↦ segJump (segDist n) j (X n (i.val + 1) ω)) <
          C_tilde n j / gamma n j}) +
      8 * ((N n : ℝ) * Real.exp (-(d n * c_min ^ 2) / 16384))
  have hT13 : ∀ᶠ n in atTop, 13 ≤ T n := by
    filter_upwards [hT.eventually (eventually_ge_atTop (13 : ℝ))] with n hn
    exact_mod_cast hn
  have hd_big : ∀ᶠ n in atTop, 524288 / c_min ^ 2 ≤ d n ∧ 0 < d n := by
    have h1 := hd.eventually (eventually_ge_atTop (524288 / c_min ^ 2))
    have h2 := hd.eventually (eventually_gt_atTop (0 : ℝ))
    exact h1.and h2
  have hlow : ∀ᶠ n in atTop, 1 - err n ≤ goodProb n := by
    filter_upwards [hT13, hN, hlam, hC_min, hgpos, hA1_sig, hzeta, hd_big] with
      n hnT hnN hnlam hnC hng hnA1 hnzeta ⟨hnd1, hnd0⟩
    have hc_pos : ∀ j, 1 ≤ j → j ≤ N n → 0 < C_tilde n j := fun j hj1 hjN ↦
      lt_of_lt_of_le hc_min (hnC j hj1 hjN)
    have hpeel : ∀ j, 1 ≤ j → j ≤ N n → 524288 ≤ d n * (C_tilde n j) ^ 2 := by
      intro j hj1 hjN
      have hc2 : c_min ^ 2 ≤ (C_tilde n j) ^ 2 := by
        nlinarith [hc_min, hnC j hj1 hjN]
      have hd1 : 524288 ≤ d n * c_min ^ 2 := (div_le_iff₀ (sq_pos_of_pos hc_min)).mp hnd1
      exact hd1.trans (mul_le_mul_of_nonneg_left hc2 hnd0.le)
    have hfin := npid_finiteSample_consistency (hLaw n) hnT hnN hnlam.1 hnlam.2 (L n)
      hc_pos hng (hnA1 hnN) (hnzeta hnN) hnd0 hpeel
    have hsum_peel : ∑ j ∈ Finset.Icc 1 (N n), 8 * Real.exp (-(d n * (C_tilde n j) ^ 2) / 16384) ≤
        8 * ((N n : ℝ) * Real.exp (-(d n * c_min ^ 2) / 16384)) := by
      have hterm : ∀ j ∈ Finset.Icc 1 (N n),
          8 * Real.exp (-(d n * (C_tilde n j) ^ 2) / 16384) ≤
            8 * Real.exp (-(d n * c_min ^ 2) / 16384) := by
        intro j hj
        obtain ⟨hj1, hjN⟩ := Finset.mem_Icc.mp hj
        have hc2 : c_min ^ 2 ≤ (C_tilde n j) ^ 2 := by nlinarith [hc_min, hnC j hj1 hjN]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
        nlinarith [hnd0]
      calc ∑ j ∈ Finset.Icc 1 (N n), 8 * Real.exp (-(d n * (C_tilde n j) ^ 2) / 16384)
          ≤ ∑ _ ∈ Finset.Icc 1 (N n), 8 * Real.exp (-(d n * c_min ^ 2) / 16384) :=
            Finset.sum_le_sum hterm
        _ = (N n : ℝ) * (8 * Real.exp (-(d n * c_min ^ 2) / 16384)) := by
            simp [Nat.card_Icc]
        _ = 8 * ((N n : ℝ) * Real.exp (-(d n * c_min ^ 2) / 16384)) := by ring
    have herr_le : 2 / (T n : ℝ) +
          (∑ j ∈ Finset.Icc 1 (N n),
            (P n).real {ω | L n (fun i ↦ segJump (segDist n) j (X n (i.val + 1) ω)) <
              C_tilde n j / gamma n j}) +
          ∑ j ∈ Finset.Icc 1 (N n), 8 * Real.exp (-(d n * (C_tilde n j) ^ 2) / 16384) ≤
        err n :=
      add_le_add le_rfl hsum_peel
    exact (sub_le_sub_left herr_le 1).trans hfin
  have hT_inv : Tendsto (fun n ↦ 2 / (T n : ℝ)) atTop (𝓝 0) := by
    have h0 := (tendsto_inv_atTop_zero.comp hT).const_mul (2 : ℝ)
    simpa only [mul_zero, Function.comp_def, div_eq_mul_inv] using h0
  have herr_tendsto : Tendsto (fun n ↦ 1 - err n) atTop (𝓝 1) := by
    have h0 : Tendsto err atTop (𝓝 0) := by
      simpa only [err, add_zero, mul_zero] using (hT_inv.add hA1_prob).add (hdN.const_mul 8)
    simpa only [sub_zero] using tendsto_const_nhds.sub h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' herr_tendsto tendsto_const_nhds hlow
    (Eventually.of_forall fun _ ↦ measureReal_le_one)

/-- **Fixed-`N` Theorem 1:**
When the true number of change-points `N ≥ 1` is fixed (`T n → ∞`),
`3 * lam n ≤ minSpacing N (r n)`,
pointwise Assumption `(A1)` holds for each `j ∈ {1, ..., N}`, and `d n → ∞` arbitrarily,
`npidSorted` is consistent without requiring any growth rate linking `d n` and `N`. -/
theorem consistency_theorem_fixed_N {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : ∀ n, ℕ → Ω n → ℝ} {T lam : ℕ → ℕ} {N : ℕ} (hN : 1 ≤ N)
    {r : ℕ → ℕ → ℕ} {segDist : ℕ → ℕ → Measure ℝ}
    (hLaw : ∀ n, IsPiecewiseLaw (P n) (X n) (T n) N (r n) (segDist n))
    (hT : Tendsto (fun n ↦ (T n : ℝ)) atTop atTop)
    (hlam : ∀ᶠ n in atTop, 1 ≤ lam n ∧ 3 * lam n ≤ minSpacing N (r n))
    (L : ∀ n, MeanDominantNorm (Fin (T n)))
    {C_tilde : ℕ → ℝ} (hCpos : ∀ j, 1 ≤ j → j ≤ N → 0 < C_tilde j)
    {gamma : ℕ → ℕ → ℝ} (hgpos : ∀ᶠ n in atTop, ∀ j, 1 ≤ j → j ≤ N → 0 < gamma n j)
    (hA1_prob : ∀ j, 1 ≤ j → j ≤ N → Tendsto (fun n ↦
      (P n).real {ω | L n (fun i ↦ segJump (segDist n) j (X n (i.val + 1) ω)) <
        C_tilde j / gamma n j}) atTop (𝓝 0))
    (hA1_sig : ∀ᶠ n in atTop,
      CUnderConst * √(Real.log (T n)) ≤
        minSignalStrength N hN (r n) C_tilde (gamma n))
    {zeta : ℕ → ℝ}
    (hzeta : ∀ᶠ n in atTop,
      C₁Const * √(Real.log (T n)) ≤ zeta n ∧
        zeta n < C₂Const * minSignalStrength N hN (r n) C_tilde (gamma n))
    {d : ℕ → ℝ} (hd : Tendsto d atTop atTop) :
    Tendsto (fun n ↦ (P n).real {ω |
      (npidSorted (fun t ↦ X n t ω) (T n) (lam n) (zeta n) (L n)).length = N ∧
      ∀ j, 1 ≤ j → j ≤ N →
        ∀ hj : j - 1 < (npidSorted (fun t ↦ X n t ω) (T n) (lam n) (zeta n) (L n)).length,
          |(npidSorted (fun t ↦ X n t ω) (T n) (lam n) (zeta n) (L n))[j - 1]'hj -
            (r n j : ℝ)| / (gamma n j) ^ 2 ≤ d n}) atTop (𝓝 1) := by
  let c_min : ℝ := (Finset.Icc 1 N).inf' (Finset.nonempty_Icc.mpr hN) C_tilde
  have hc_min_pos : 0 < c_min := by
    rw [Finset.lt_inf'_iff]
    intro j hj
    exact hCpos j (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2
  have hc_min_le : ∀ (_ : ℕ) j, 1 ≤ j → j ≤ N → c_min ≤ C_tilde j := fun _ j hj1 hjN ↦
    Finset.inf'_le C_tilde (Finset.mem_Icc.mpr ⟨hj1, hjN⟩)
  have hsum_prob : Tendsto (fun n ↦ ∑ j ∈ Finset.Icc 1 N,
      (P n).real {ω | L n (fun i ↦ segJump (segDist n) j (X n (i.val + 1) ω)) <
        C_tilde j / gamma n j}) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum (Finset.Icc 1 N) fun j hj ↦
        hA1_prob j (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2
  have hd_neg : Tendsto (fun n ↦ -(d n * c_min ^ 2) / 16384) atTop atBot := by
    have hmul : Tendsto (fun n ↦ d n * (c_min ^ 2 / 16384)) atTop atTop :=
      hd.atTop_mul_const (by positivity : 0 < c_min ^ 2 / 16384)
    have hneg := Filter.tendsto_neg_atTop_atBot.comp hmul
    exact hneg.congr fun n ↦ by dsimp only [Function.comp_def]; ring
  have hdN : Tendsto (fun n ↦ (N : ℝ) * Real.exp (-(d n * c_min ^ 2) / 16384))
      atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      (Real.tendsto_exp_atBot.comp hd_neg).const_mul (N : ℝ)
  exact consistency_theorem hLaw hT (Eventually.of_forall fun _ ↦ hN) hlam L hc_min_pos
    (Eventually.of_forall hc_min_le) hgpos hsum_prob
    (hA1_sig.mono fun _ h _ ↦ h) (hzeta.mono fun _ h _ ↦ h) hd hdN

/-- **No-Change-Point Consistency (`N = 0`):**
Finite-sample (`1 - 2 / T`) and asymptotic probability `1` recovery of `[]` for
`4 √(log T) ≤ zeta`. -/
theorem consistency_theorem_no_cp_finiteSample {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {T lam : ℕ} {r : ℕ → ℕ}
    {segDist : ℕ → Measure ℝ} (hLaw : IsPiecewiseLaw P X T 0 r segDist) (hT : 13 ≤ T)
    (L : MeanDominantNorm (Fin T)) {zeta : ℝ} (hzeta : 4 * √(Real.log T) ≤ zeta) :
    1 - 2 / (T : ℝ) ≤ P.real {ω | npidSorted (fun t ↦ X t ω) T lam zeta L = []} := by
  have hgood := measureReal_goodEmpiricalEvent_ge hLaw hT
  refine hgood.trans (measureReal_mono fun ω hω ↦ ?_)
  exact npidSorted_eq_nil_of_no_cp hLaw L ω hω hzeta

/-- **Asymptotic No-Change-Point Consistency (`N = 0`):**
When `T n → ∞` and `4 √(log (T n)) ≤ zeta n` eventually, `P_n(npidSorted ... = []) → 1`. -/
theorem consistency_theorem_no_cp {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : ∀ n, ℕ → Ω n → ℝ} {T lam : ℕ → ℕ} {r : ℕ → ℕ → ℕ} {segDist : ℕ → ℕ → Measure ℝ}
    (hLaw : ∀ n, IsPiecewiseLaw (P n) (X n) (T n) 0 (r n) (segDist n))
    (hT : Tendsto (fun n ↦ (T n : ℝ)) atTop atTop)
    (L : ∀ n, MeanDominantNorm (Fin (T n))) {zeta : ℕ → ℝ}
    (hzeta : ∀ᶠ n in atTop, 4 * √(Real.log (T n)) ≤ zeta n) :
    Tendsto (fun n ↦ (P n).real {ω |
      npidSorted (fun t ↦ X n t ω) (T n) (lam n) (zeta n) (L n) = []}) atTop (𝓝 1) := by
  have hT13 : ∀ᶠ n in atTop, 13 ≤ T n := by
    filter_upwards [hT.eventually (eventually_ge_atTop (13 : ℝ))] with n hn
    exact_mod_cast hn
  have hlow : ∀ᶠ n in atTop, 1 - 2 / (T n : ℝ) ≤
      (P n).real {ω | npidSorted (fun t ↦ X n t ω) (T n) (lam n) (zeta n) (L n) = []} := by
    filter_upwards [hT13, hzeta] with n hnT hnzeta
    exact consistency_theorem_no_cp_finiteSample (hLaw n) hnT (L n) hnzeta
  have hT_inv : Tendsto (fun n ↦ 2 / (T n : ℝ)) atTop (𝓝 0) := by
    have h0 := (tendsto_inv_atTop_zero.comp hT).const_mul (2 : ℝ)
    simpa only [mul_zero, Function.comp_def, div_eq_mul_inv] using h0
  have htend_low : Tendsto (fun n ↦ 1 - 2 / (T n : ℝ)) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hT_inv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_low tendsto_const_nhds hlow
    (Eventually.of_forall fun _ ↦ measureReal_le_one)

end ConsistencyTheory

/-! ### 2. Algorithmic Properties (§3.1, §2.3, §3.3) -/

section AlgorithmicProperties

/-- Right-endpoint list length on `[1, T]` is at most `numBlocks T lam = ⌈T / λ_T⌉`
when `1 ≤ T` and `1 ≤ lam`. -/
theorem rightEndpoints_one_T_length_le {T lam : ℕ} (hT : 1 ≤ T) (hlam : 1 ≤ lam) :
    (rightEndpoints T lam 1 T).length ≤ numBlocks T lam := by
  rw [rightEndpoints_def, List.length_append, List.length_singleton]
  have hK1 : 1 ≤ numBlocks T lam := by
    rw [numBlocks_def]
    exact Nat.div_pos (by omega) hlam
  have hKT : T ≤ numBlocks T lam * lam := by
    rw [numBlocks_def]
    have hmod := Nat.div_add_mod (T + lam - 1) lam
    have hlt := Nat.mod_lt (T + lam - 1) hlam
    rw [mul_comm lam ((T + lam - 1) / lam)] at hmod
    omega
  set K := numBlocks T lam
  have hK_eq : rightGridPoint T lam K = T := by
    rw [rightGridPoint_def]
    exact min_eq_right (by omega)
  have hsplit : List.range' 1 K = List.range' 1 (K - 1) ++ [K] := by
    have heq : K = (K - 1) + 1 := (Nat.sub_add_cancel hK1).symm
    conv_lhs => rw [heq, List.range'_concat]
    rw [one_mul, show 1 + (K - 1) = K by omega]
  have hfilt : ((List.range' 1 K).map (rightGridPoint T lam)).filter (fun x ↦ 1 < x ∧ x < T) =
      ((List.range' 1 (K - 1)).map (rightGridPoint T lam)).filter (fun x ↦ 1 < x ∧ x < T) := by
    rw [hsplit, List.map_append, List.map_singleton, List.filter_append, List.filter_cons, hK_eq]
    simp only [lt_irrefl, and_false, decide_false, Bool.false_eq_true, ↓reduceIte,
      List.filter_nil, List.append_nil]
  rw [hfilt]
  have hle := List.length_filter_le (fun x ↦ decide (1 < x ∧ x < T))
    ((List.range' 1 (K - 1)).map (rightGridPoint T lam))
  rw [List.length_map, List.length_range'] at hle
  omega

/-- Left-endpoint list length on `[1, T]` is at most `numBlocks T lam = ⌈T / λ_T⌉`
when `1 ≤ T` and `1 ≤ lam`. -/
theorem leftEndpoints_one_T_length_le {T lam : ℕ} (hT : 1 ≤ T) (hlam : 1 ≤ lam) :
    (leftEndpoints T lam 1 T).length ≤ numBlocks T lam := by
  rw [leftEndpoints_def, List.length_append, List.length_singleton]
  have hK1 : 1 ≤ numBlocks T lam := by
    rw [numBlocks_def]
    exact Nat.div_pos (by omega) hlam
  have hKT : T ≤ numBlocks T lam * lam := by
    rw [numBlocks_def]
    have hmod := Nat.div_add_mod (T + lam - 1) lam
    have hlt := Nat.mod_lt (T + lam - 1) hlam
    rw [mul_comm lam ((T + lam - 1) / lam)] at hmod
    omega
  set K := numBlocks T lam
  have hK_eq : leftGridPoint T lam K = 1 := by
    rw [leftGridPoint_def]
    simp only [show T ≤ K * lam + 1 by omega, ↓reduceIte]
  have hsplit : List.range' 1 K = List.range' 1 (K - 1) ++ [K] := by
    have heq : K = (K - 1) + 1 := (Nat.sub_add_cancel hK1).symm
    conv_lhs => rw [heq, List.range'_concat]
    rw [one_mul, show 1 + (K - 1) = K by omega]
  have hfilt : ((List.range' 1 K).map (leftGridPoint T lam)).filter (fun x ↦ 1 < x ∧ x < T) =
      ((List.range' 1 (K - 1)).map (leftGridPoint T lam)).filter (fun x ↦ 1 < x ∧ x < T) := by
    rw [hsplit, List.map_append, List.map_singleton, List.filter_append, List.filter_cons, hK_eq]
    simp only [lt_irrefl, false_and, decide_false, Bool.false_eq_true, ↓reduceIte,
      List.filter_nil, List.append_nil]
  rw [hfilt]
  have hle := List.length_filter_le (fun x ↦ decide (1 < x ∧ x < T))
    ((List.range' 1 (K - 1)).map (leftGridPoint T lam))
  rw [List.length_map, List.length_range'] at hle
  omega

/-- **Section 3.1 Schedule Bound (`main_arxiv.tex:607`):** The full initial alternating interval
schedule on `[1, T]` has length at most `2 * numBlocks T lam = 2 ⌈T / λ_T⌉`. -/
theorem npid_initial_schedule_length_le {T lam : ℕ} (hT : 1 ≤ T) (hlam : 1 ≤ lam) :
    (interleaveIntervals 1 T (rightEndpoints T lam 1 T) (leftEndpoints T lam 1 T)).length ≤
      2 * numBlocks T lam := by
  have h1 := interleaveIntervals_length_le 1 T (rightEndpoints T lam 1 T)
    (leftEndpoints T lam 1 T)
  have h2 := rightEndpoints_one_T_length_le hT hlam
  have h3 := leftEndpoints_one_T_length_le hT hlam
  omega

private lemma foldl_best_mem (S : List ℕ)
    (l : List (ℕ × ℕ × ℝ)) (hl : ∀ c ∈ l, S[c.1]? = some c.2.1)
    (a : ℕ × ℕ × ℝ) (ha : S[a.1]? = some a.2.1) :
    S[(l.foldl (fun a c ↦ if c.2.2 < a.2.2 then c else a) a).1]? =
      some (l.foldl (fun a c ↦ if c.2.2 < a.2.2 then c else a) a).2.1 := by
  induction l generalizing a with
  | nil => exact ha
  | cons c cs ih =>
    rw [List.foldl_cons]
    refine ih (fun z hz ↦ hl z (List.mem_cons_of_mem c hz)) _ ?_
    split_ifs
    · exact hl c List.mem_cons_self
    · exact ha

private lemma perm_cons_eraseIdx : ∀ (S : List ℕ) (k : ℕ) (hk : k < S.length),
    (S[k] :: S.eraseIdx k).Perm S
  | [], _, hk => absurd hk (Nat.not_lt_zero _)
  | x :: _, 0, _ => List.Perm.refl _
  | x :: xs, k + 1, hk => by
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at hk
    rw [List.getElem_cons_succ, List.eraseIdx_cons_succ]
    exact (List.Perm.swap x (xs[k]) (xs.eraseIdx k)).trans
      ((perm_cons_eraseIdx xs k hk).cons x)

private lemma removeLeastContrast_perm (X : ℕ → ℝ) (T : ℕ) (L : MeanDominantNorm (Fin T))
    (r0 : ℕ) (rs : List ℕ) :
    let res := removeLeastContrast X T L (r0 :: rs)
    (res.1 :: res.2).Perm (r0 :: rs) := by
  dsimp only
  let S : List ℕ := r0 :: rs
  let padded := [0] ++ S ++ [T]
  let scores := (List.range S.length).map fun j ↦
    let s := padded.getD j 0
    let b := padded.getD (j + 1) r0
    let e := padded.getD (j + 2) T
    (j, b, aggregation X T (s + 1) e L b)
  let init : ℕ × ℕ × ℝ := (0, r0, aggregation X T 1 (padded.getD 2 T) L r0)
  let best := scores.foldl (fun a c ↦ if c.2.2 < a.2.2 then c else a) init
  change (best.2.1 :: S.eraseIdx (min best.1 (S.length - 1))).Perm S
  have hscores : ∀ c ∈ scores, S[c.1]? = some c.2.1 := by
    intro c hc
    simp only [scores, List.mem_map, List.mem_range] at hc
    obtain ⟨j, hj, rfl⟩ := hc
    have hpad : padded[j + 1]? = some S[j] := by
      simp only [padded, List.append_assoc, List.cons_append, List.nil_append,
        List.getElem?_cons_succ]
      rw [List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
    have hget : padded.getD (j + 1) r0 = S[j] := by
      simp only [List.getD_eq_getElem?_getD, hpad, Option.getD_some]
    rw [hget, List.getElem?_eq_getElem hj]
  have hinit : S[init.1]? = some init.2.1 := rfl
  have hbest := foldl_best_mem S scores hscores init hinit
  have hlt : best.1 < S.length := List.getElem?_eq_some_iff.mp hbest |>.1
  have heq : S[best.1] = best.2.1 := by
    have h2 := List.getElem?_eq_some_iff.mp hbest
    exact h2.2.symm ▸ rfl
  have hmin : min best.1 (S.length - 1) = best.1 := by omega
  rw [hmin, ← heq]
  exact perm_cons_eraseIdx S best.1 hlt

private lemma solutionPathAux_perm (X : ℕ → ℝ) (T : ℕ) (L : MeanDominantNorm (Fin T)) :
    ∀ n (S acc : List ℕ), S.length = n → (solutionPathAux X T L S acc).Perm (S ++ acc)
  | 0, [], acc, _ => by simp
  | _ + 1, [], _, h => absurd h (by simp)
  | n + 1, r0 :: rs, acc, hlen => by
    rw [solutionPathAux_cons]
    have hres := removeLeastContrast_perm X T L r0 rs
    have hlen2 : (removeLeastContrast X T L (r0 :: rs)).2.length = n := by
      have hp := hres.length_eq
      simp only [List.length_cons] at hp hlen
      omega
    have ih := solutionPathAux_perm X T L n (removeLeastContrast X T L (r0 :: rs)).2
      ((removeLeastContrast X T L (r0 :: rs)).1 :: acc) hlen2
    refine ih.trans ?_
    refine List.Perm.trans ?_ (hres.append_right acc)
    exact List.perm_middle

/-- **Section 2.3 Permutation Property (Eq. (12), `main_arxiv.tex:503`):** `solutionPath X T L S`
is a permutation of the input change-point list `S`. -/
theorem solutionPath_perm (X : ℕ → ℝ) (T : ℕ) (L : MeanDominantNorm (Fin T)) (S : List ℕ) :
    (solutionPath X T L S).Perm S := by
  rw [solutionPath_def]
  have h1 := solutionPathAux_perm X T L _ (S.mergeSort (· ≤ ·)) [] rfl
  rw [List.append_nil] at h1
  exact h1.trans (List.mergeSort_perm S (· ≤ ·))

/-- Length preservation for `solutionPath`. -/
theorem solutionPath_length (X : ℕ → ℝ) (T : ℕ) (L : MeanDominantNorm (Fin T)) (S : List ℕ) :
    (solutionPath X T L S).length = S.length :=
  (solutionPath_perm X T L S).length_eq

/-- Empty candidate model at `j = 0` (`\mathcal{M}_0 = \emptyset`). -/
@[simp]
theorem bicModel_zero (b : List ℕ) : bicModel b 0 = [] := by
  simp [bicModel_def]

/-- Length bound for candidate model `\mathcal{M}_j`. -/
theorem bicModel_length_le (b : List ℕ) (j : ℕ) : (bicModel b j).length ≤ b.length := by
  rw [bicModel_def, (List.mergeSort_perm (b.take j) (· ≤ ·)).length_eq, List.length_take]
  exact Nat.min_le_right j b.length

/-- Every candidate model `bicModel b j` is sorted in nondecreasing order. -/
theorem bicModel_pairwise_le (b : List ℕ) (j : ℕ) : (bicModel b j).Pairwise (· ≤ ·) := by
  rw [bicModel_def]
  simpa only [decide_eq_true_eq] using List.pairwise_mergeSort' (r := (· ≤ ·)) (b.take j)

/-- Membership containment `bicModel b j ⊆ b`. -/
theorem bicModel_subset (b : List ℕ) (j : ℕ) : ∀ x ∈ bicModel b j, x ∈ b := by
  intro x hx
  rw [bicModel_def] at hx
  exact List.take_subset j b ((List.mergeSort_perm (b.take j) (· ≤ ·)).subset hx)

/-- Nonnegativity of the segment empirical CDF `segEcdf`. -/
theorem segEcdf_nonneg (X : ℕ → ℝ) (a b : ℕ) (u : ℝ) : 0 ≤ segEcdf X a b u := by
  rw [segEcdf_def]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ ?_)
  split_ifs <;> norm_num

/-- Upper bound `segEcdf X a b u ≤ 1`. -/
theorem segEcdf_le_one (X : ℕ → ℝ) (a b : ℕ) (u : ℝ) : segEcdf X a b u ≤ 1 := by
  rw [segEcdf_def]
  by_cases hab : a < b
  · have hpos : (0 : ℝ) < ((b - a : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsum : ∑ t ∈ Finset.Icc (a + 1) b, (if X t ≤ u then (1 : ℝ) else 0) ≤
        ((b - a : ℕ) : ℝ) := by
      calc ∑ t ∈ Finset.Icc (a + 1) b, (if X t ≤ u then (1 : ℝ) else 0)
          ≤ ∑ _ ∈ Finset.Icc (a + 1) b, (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
        _ = ((b - a : ℕ) : ℝ) := by
            simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
            exact_mod_cast (show b + 1 - (a + 1) = b - a by omega)
    calc (((b - a : ℕ) : ℝ)⁻¹) * ∑ t ∈ Finset.Icc (a + 1) b, (if X t ≤ u then (1 : ℝ) else 0)
        ≤ (((b - a : ℕ) : ℝ)⁻¹) * ((b - a : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  · have hzero : b - a = 0 := by omega
    rw [hzero]
    norm_num

private lemma mul_log_nonpos_of_mem_Icc {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1) :
    f * Real.log f ≤ 0 := by
  by_cases h0 : f = 0
  · subst h0; norm_num
  · exact mul_nonpos_of_nonneg_of_nonpos hf0 (Real.log_nonpos hf0 hf1)

/-- Nonpositivity of the integrated empirical profile log-likelihood `profileLogLik`
(Eq. (14), `main_arxiv.tex:516`). -/
theorem profileLogLik_nonpos (X : ℕ → ℝ) (T : ℕ) (pts : List ℕ) :
    profileLogLik X T pts ≤ 0 := by
  rw [profileLogLik_def]
  refine mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg T) ?_
  refine Finset.sum_nonpos fun p _ ↦ Finset.sum_nonpos fun l _ ↦ ?_
  set ord := ((List.range' 1 T).map X).mergeSort (· ≤ ·)
  set fhat := segEcdf X p.1 p.2 (ord.getD (l - 1) 0)
  have hf0 : 0 ≤ fhat := segEcdf_nonneg _ _ _ _
  have hf1 : fhat ≤ 1 := segEcdf_le_one _ _ _ _
  have h1 : fhat * Real.log fhat ≤ 0 := mul_log_nonpos_of_mem_Icc hf0 hf1
  have h2 : (1 - fhat) * Real.log (1 - fhat) ≤ 0 :=
    mul_log_nonpos_of_mem_Icc (sub_nonneg.mpr hf1) (sub_le_self 1 hf0)
  have hcoeff : 0 ≤ ((p.2 - p.1 : ℕ) : ℝ) / ((l : ℝ) * ((T - l : ℕ) : ℝ)) := by positivity
  exact mul_nonpos_of_nonneg_of_nonpos hcoeff (add_nonpos h1 h2)

/-- BIC evaluation at the empty model `j = 0` (Eq. (13), `main_arxiv.tex:511`). -/
theorem npidBic_zero (X : ℕ → ℝ) (T : ℕ) (L : MeanDominantNorm (Fin T)) (S : List ℕ)
    (pT : ℝ) :
    npidBic X T L S pT 0 = -profileLogLik X T [0, T] := by
  rw [npidBic_def X T L S pT 0]
  simp

/-- Nonnegativity of `npidBic` whenever `0 ≤ pT`. -/
theorem npidBic_nonneg (X : ℕ → ℝ) (T : ℕ) (L : MeanDominantNorm (Fin T)) (S : List ℕ)
    {pT : ℝ} (hpT : 0 ≤ pT) (j : ℕ) :
    0 ≤ npidBic X T L S pT j := by
  rw [npidBic_def]
  have hll := neg_nonneg.mpr
    (profileLogLik_nonpos X T (0 :: bicModel (solutionPath X T L S) j ++ [T]))
  have hpen : 0 ≤ (j : ℝ) * pT := mul_nonneg (Nat.cast_nonneg j) hpT
  linarith

private lemma pairwise_le_head_le_mem {l : List ℝ} (hl : l.Pairwise (· ≤ ·)) :
    ∀ x ∈ l, l.headD 0 ≤ x := by
  cases l with
  | nil => intro _ hx; simp at hx
  | cons a as =>
    intro x hx
    simp only [List.headD_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact le_rfl
    · exact (List.pairwise_cons.mp hl).1 x hmem

private lemma pairwise_le_mem_le_last {l : List ℝ} (hl : l.Pairwise (· ≤ ·)) :
    ∀ x ∈ l, ∀ d : ℝ, x ≤ l.getLastD d := by
  induction l with
  | nil => intro _ hx _; simp at hx
  | cons a as ih =>
    intro x hx d
    cases as with
    | nil =>
      simp only [List.mem_singleton] at hx
      subst hx
      simp [List.getLastD]
    | cons b bs =>
      have hsub : (b :: bs).Pairwise (· ≤ ·) := (List.pairwise_cons.mp hl).2
      have hhead : a ≤ b := (List.pairwise_cons.mp hl).1 b List.mem_cons_self
      have hlast : b ≤ (b :: bs).getLastD d := ih hsub b List.mem_cons_self d
      have hlast_eq : (a :: b :: bs).getLastD d = (b :: bs).getLastD d := by
        simp [List.getLastD]
      rw [hlast_eq]
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact hhead.trans hlast
      · exact ih hsub x hmem d

private lemma sparseGrid_endpoints_le (X : ℕ → ℝ) (T : ℕ) :
    let ord := ((List.range' 1 T).map X).mergeSort (· ≤ ·)
    ord.headD 0 ≤ ord.getLastD (ord.headD 0) := by
  intro ord
  have hpw : ord.Pairwise (· ≤ ·) := by
    simpa only [ord, decide_eq_true_eq] using
      List.pairwise_mergeSort' (r := (· ≤ ·)) ((List.range' 1 T).map X)
  cases hord : ord with
  | nil => simp [List.getLastD]
  | cons a as =>
    have ha : a ∈ ord := hord ▸ List.mem_cons_self
    have h1 := pairwise_le_mem_le_last hpw a ha a
    simpa only [hord, List.headD_cons] using h1

/-- Monotonicity of the §3.3 sparse quantile grid `sparseGrid X T Q j` in `j`
(Eq. (15), `main_arxiv.tex:678`). -/
theorem sparseGrid_mono (X : ℕ → ℝ) (T Q : ℕ) {j₁ j₂ : ℕ} (hjj : j₁ ≤ j₂) :
    sparseGrid X T Q j₁ ≤ sparseGrid X T Q j₂ := by
  rw [sparseGrid_def, sparseGrid_def]
  dsimp only
  have hdiff : 0 ≤ (((List.range' 1 T).map X).mergeSort (· ≤ ·)).getLastD
        ((((List.range' 1 T).map X).mergeSort (· ≤ ·)).headD 0) -
      (((List.range' 1 T).map X).mergeSort (· ≤ ·)).headD 0 :=
    sub_nonneg.mpr (sparseGrid_endpoints_le X T)
  have hj : (j₁ : ℝ) ≤ (j₂ : ℝ) := Nat.cast_le.mpr hjj
  have hQ : (0 : ℝ) ≤ ((Q + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  gcongr

/-- Order-statistic bracketing for the §3.3 sparse quantile grid (Eq. (15), `main_arxiv.tex:678`):
when `j ≤ Q + 1`, `X_t ∈ [X_{[1]}, X_{[T]}]` and `l_j ∈ [X_{[1]}, X_{[T]}]`. -/
theorem sparseGrid_mem_Icc (X : ℕ → ℝ) {T Q j : ℕ} (hj : j ≤ Q + 1) :
    sparseGrid X T Q 0 ≤ sparseGrid X T Q j ∧
      sparseGrid X T Q j ≤ sparseGrid X T Q (Q + 1) ∧
      ∀ t ∈ Finset.Icc 1 T, sparseGrid X T Q 0 ≤ X t ∧ X t ≤ sparseGrid X T Q (Q + 1) := by
  set ord := ((List.range' 1 T).map X).mergeSort (· ≤ ·)
  set xMin := ord.headD 0
  set xMax := ord.getLastD xMin
  have hQ : ((Q + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero Q)
  have h0_eq : sparseGrid X T Q 0 = xMin := by
    rw [sparseGrid_def]
    dsimp only
    change xMin + ((0 : ℕ) : ℝ) * (xMax - xMin) / ((Q + 1 : ℕ) : ℝ) = xMin
    simp
  have h1_eq : sparseGrid X T Q (Q + 1) = xMax := by
    rw [sparseGrid_def]
    dsimp only
    change xMin + ((Q + 1 : ℕ) : ℝ) * (xMax - xMin) / ((Q + 1 : ℕ) : ℝ) = xMax
    field_simp [hQ]
    ring
  refine ⟨sparseGrid_mono X T Q (Nat.zero_le j), sparseGrid_mono X T Q hj, fun t ht ↦ ?_⟩
  rw [h0_eq, h1_eq]
  have ht_Icc := Finset.mem_Icc.mp ht
  have ht_mem : X t ∈ ord := by
    refine (List.mergeSort_perm _ _).mem_iff.mpr (List.mem_map.mpr ⟨t, ?_, rfl⟩)
    exact List.mem_range'.mpr ⟨t - 1, by omega, by omega⟩
  have hpw : ord.Pairwise (· ≤ ·) := by
    simpa only [ord, decide_eq_true_eq] using
      List.pairwise_mergeSort' (r := (· ≤ ·)) ((List.range' 1 T).map X)
  exact ⟨pairwise_le_head_le_mem hpw (X t) ht_mem,
    pairwise_le_mem_le_last hpw (X t) ht_mem xMin⟩

end AlgorithmicProperties

/-! ### 3. Joint Intended-Domain Non-Vacuity Witness -/

section NonVacuityWitness

private lemma cdf_dirac_zero (u : ℝ) :
    cdf (Measure.dirac (0 : ℝ)) u = if (0 : ℝ) ≤ u then 1 else 0 :=
  TauCeti.Probability.cdf_dirac 0 u

private lemma cdf_dirac_one (u : ℝ) :
    cdf (Measure.dirac (1 : ℝ)) u = if (1 : ℝ) ≤ u then 1 else 0 :=
  TauCeti.Probability.cdf_dirac 1 u

private lemma cdf_half_dirac (u : ℝ) :
    cdf ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) u =
      (if (0 : ℝ) ≤ u then (1 / 2 : ℝ) else 0) + (if (1 : ℝ) ≤ u then (1 / 2 : ℝ) else 0) := by
  let μ := (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)
  have hprob : IsProbabilityMeasure μ := by
    constructor
    simp [μ, ENNReal.inv_two_add_inv_two]
  change cdf μ u = _
  rw [cdf_eq_real, measureReal_def]
  have hval : μ (Set.Iic u) =
      (1 / 2 : ℝ≥0∞) * (if (0 : ℝ) ≤ u then 1 else 0) +
        (1 / 2 : ℝ≥0∞) * (if (1 : ℝ) ≤ u then 1 else 0) := by
    simp only [μ, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_apply, Set.mem_Iic,
      Pi.one_apply]
  rw [hval, ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofNat]
  split_ifs <;> norm_num

private lemma map_bool_indicator {μ : Measure Bool} [IsProbabilityMeasure μ]
    {a b : ℝ} {p : ℝ≥0∞} (hp : p = μ {false}) (hq : 1 - p = μ {true}) :
    μ.map (fun b' : Bool ↦ if b' then b else a) =
      p • Measure.dirac a + (1 - p) • Measure.dirac b := by
  classical
  ext s hs
  rw [Measure.map_apply (Measurable.ite measurableSet_eq measurable_const measurable_const) hs,
    add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs]
  have hpre : (fun b' : Bool ↦ if b' then b else a) ⁻¹' s =
      (if a ∈ s then {false} else (∅ : Set Bool)) ∪ (if b ∈ s then {true} else (∅ : Set Bool)) := by
    ext x
    cases x <;> simp
  have hdisj : Disjoint (if a ∈ s then ({false} : Set Bool) else ∅)
      (if b ∈ s then ({true} : Set Bool) else ∅) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    split_ifs at hx1 hx2 <;> simp_all
  have hsum : μ {false} + μ {true} = 1 := by
    have hu : ({false} : Set Bool) ∪ {true} = Set.univ := by ext x; cases x <;> simp
    rw [← measure_union (by simp) MeasurableSet.of_discrete, hu, measure_univ]
  rw [hpre, measure_union hdisj (by split_ifs <;> exact MeasurableSet.of_discrete), hq, hp]
  by_cases has : a ∈ s <;> by_cases hbs : b ∈ s <;> simp [has, hbs, hsum]

private def witDelta : ℕ := 10 ^ 8
private def witT : ℕ := 3 * witDelta
private def witN : ℕ := 2
private def witr (k : ℕ) : ℕ := k * witDelta
private def witSegDist (k : ℕ) : Measure ℝ :=
  if k ≤ 1 then Measure.dirac 0
  else if k = 2 then (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
  else Measure.dirac 1
private def witCoordMeasure (i : Fin witT) : Measure Bool :=
  if i.val < witDelta then Measure.dirac false
  else if i.val < 2 * witDelta then
    (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
  else Measure.dirac true
private def witX (t : ℕ) (ω : Fin witT → Bool) : ℝ :=
  if h : 1 ≤ t ∧ t ≤ witT then if ω ⟨t - 1, by omega⟩ then 1 else 0 else 0

/-- **Joint Intended-Domain Non-Vacuity Witness:**
With `N = 2`, `δ = 10^8`, `T = 3 * 10^8`, `r = [0, δ, 2δ, 3δ]`, `lam = 1`, probability space
`Fin T → Bool` under `Measure.pi`, laws `Dirac 0`, `(1/2)(Dirac 0 + Dirac 1)`, `Dirac 1`,
`L = lInfMeanDominantNorm (Fin T)`, `zeta = C₁Const * √(log T)`, and `d = 2097152`,
every hypothesis of `npid_finiteSample_consistency` holds simultaneously and NPID succeeds with
probability strictly greater than `1 / 2`. -/
theorem exists_nontrivial_npid_consistency_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ) (T N lam : ℕ) (r : ℕ → ℕ) (segDist : ℕ → Measure ℝ)
      (L : MeanDominantNorm (Fin T)) (C_tilde gamma : ℕ → ℝ) (zeta d : ℝ),
      IsPiecewiseLaw P X T N r segDist ∧ 13 ≤ T ∧ 1 ≤ N ∧ 1 ≤ lam ∧ 3 * lam ≤ minSpacing N r ∧
      (∀ j, 1 ≤ j → j ≤ N → 0 < C_tilde j) ∧ (∀ j, 1 ≤ j → j ≤ N → 0 < gamma j) ∧
      (∀ hN' : 1 ≤ N,
        CUnderConst * √(Real.log T) ≤ minSignalStrength N hN' r C_tilde gamma ∧
        C₁Const * √(Real.log T) ≤ zeta ∧
        zeta < C₂Const * minSignalStrength N hN' r C_tilde gamma) ∧
      0 < d ∧ (d : ℝ) < (minSpacing N r : ℝ) ∧
      (1 / 2 : ℝ) < P.real {ω | (npidSorted (fun t ↦ X t ω) T lam zeta L).length = N ∧
        ∀ j, 1 ≤ j → j ≤ N →
          ∀ hj : j - 1 < (npidSorted (fun t ↦ X t ω) T lam zeta L).length,
            |(npidSorted (fun t ↦ X t ω) T lam zeta L)[j - 1]'hj - (r j : ℝ)| /
              (gamma j) ^ 2 ≤ d} := by
  have hδ_val : witDelta = 10 ^ 8 := rfl
  have hT_val : witT = 3 * witDelta := rfl
  have hN_val : witN = 2 := rfl
  have hδ_pos : 0 < witDelta := by rw [hδ_val]; norm_num
  have hTpos : 0 < witT := by rw [hT_val]; omega
  have hμb_prob : ∀ i : Fin witT, IsProbabilityMeasure (witCoordMeasure i) := by
    intro i
    dsimp only [witCoordMeasure]
    split_ifs <;> constructor <;> simp [ENNReal.inv_two_add_inv_two]
  let P : Measure (Fin witT → Bool) := Measure.pi witCoordMeasure
  let L : MeanDominantNorm (Fin witT) := lInfMeanDominantNorm (Fin witT)
  let C_tilde : ℕ → ℝ := fun _ ↦ 1 / 2
  let gamma : ℕ → ℝ := fun _ ↦ 1
  let zeta : ℝ := C₁Const * √(Real.log witT)
  let d : ℝ := 2097152
  have hpart : IsChangePointPartition witT witN witr := by
    refine ⟨by simp [witr], by simp [witr, witN, witT], fun k _ ↦ ?_⟩
    simp only [witr]
    rw [Nat.add_mul, one_mul]
    omega
  have hprob : ∀ k, 1 ≤ k → k ≤ witN + 1 → IsProbabilityMeasure (witSegDist k) := by
    intro k _ _
    dsimp only [witSegDist]
    split_ifs <;> constructor <;> simp [ENNReal.inv_two_add_inv_two]
  have hneq : ∀ k, 1 ≤ k → k ≤ witN → witSegDist k ≠ witSegDist (k + 1) := by
    intro k hk1 hk2 hEq
    rw [hN_val] at hk2
    have hcdf := congrArg (fun ν ↦ cdf ν 0) hEq
    interval_cases k
    · have hc1 : cdf (witSegDist 1) 0 = 1 := by
        simpa only [witSegDist, le_rfl, ↓reduceIte] using cdf_dirac_zero 0
      have hc2 : cdf (witSegDist 2) 0 = 1 / 2 := by
        dsimp only [witSegDist]
        simp only [show ¬ (2 ≤ 1) by omega, ↓reduceIte]
        rw [cdf_half_dirac]
        norm_num
      linarith
    · have hc2 : cdf (witSegDist 2) 0 = 1 / 2 := by
        dsimp only [witSegDist]
        simp only [show ¬ (2 ≤ 1) by omega, ↓reduceIte]
        rw [cdf_half_dirac]
        norm_num
      have hc3 : cdf (witSegDist 3) 0 = 0 := by
        dsimp only [witSegDist]
        simp only [show ¬ (3 ≤ 1) by omega, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte, cdf_dirac_one]
        norm_num
      linarith
  have hmeas : ∀ t, 1 ≤ t → t ≤ witT → Measurable (witX t) := by
    intro t ht1 htT
    have heq : witX t = fun ω ↦ if ω ⟨t - 1, by omega⟩ then (1 : ℝ) else 0 := by
      ext ω; simp [witX, ht1, htT]
    rw [heq]
    exact Measurable.ite (measurableSet_eq.preimage (measurable_pi_apply _))
      measurable_const measurable_const
  have hind : iIndepFun (fun i : Fin witT ↦ witX (i.val + 1)) P := by
    have hmap : ∀ i : Fin witT,
        AEMeasurable (fun b : Bool ↦ if b then (1 : ℝ) else 0) (witCoordMeasure i) :=
      fun _ ↦ (Measurable.ite measurableSet_eq measurable_const measurable_const).aemeasurable
    have hpi := iIndepFun_pi (X := fun (_ : Fin witT) (b : Bool) ↦ if b then (1 : ℝ) else 0) hmap
    refine hpi.congr fun i ↦ Filter.Eventually.of_forall fun ω ↦ ?_
    have h1 : 1 ≤ i.val + 1 := by omega
    have h2 : i.val + 1 ≤ witT := i.isLt
    simp only [witX, h1, h2, and_self, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
  have hlaw_t : ∀ k, 1 ≤ k → k ≤ witN + 1 → ∀ t, witr (k - 1) + 1 ≤ t → t ≤ witr k →
      P.map (witX t) = witSegDist k := by
    intro k hk1 hk2 t hlo hhi
    have ht1 : 1 ≤ t := by simp only [witr] at hlo; omega
    have htT : t ≤ witT := by
      have : witr k ≤ witr (witN + 1) := hpart.mono hk2 le_rfl
      rw [hpart.2.1] at this
      exact hhi.trans this
    let idx : Fin witT := ⟨t - 1, by omega⟩
    have hX_eq : witX t =
        (fun b : Bool ↦ if b then (1 : ℝ) else 0) ∘ (fun ω : Fin witT → Bool ↦ ω idx) := by
      ext ω; simp [witX, ht1, htT, idx]
    have hcomp_meas : Measurable (fun b : Bool ↦ if b then (1 : ℝ) else 0) :=
      Measurable.ite measurableSet_eq measurable_const measurable_const
    have hmap_eval : P.map (fun ω : Fin witT → Bool ↦ ω idx) = witCoordMeasure idx :=
      (measurePreserving_eval witCoordMeasure idx).map_eq
    rw [hX_eq, ← Measure.map_map hcomp_meas (measurable_pi_apply idx), hmap_eval]
    rw [hN_val] at hk2
    interval_cases k
    · have hlt : idx.val < witDelta := by simp only [idx, witr] at *; omega
      dsimp only [witSegDist, witCoordMeasure]
      simp only [le_rfl, hlt, ↓reduceIte]
      exact Measure.map_dirac' hcomp_meas false
    · have hge : ¬ idx.val < witDelta := by simp only [idx, witr] at *; omega
      have hlt2 : idx.val < 2 * witDelta := by simp only [idx, witr] at *; omega
      let μbhalf : Measure Bool :=
        (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
      have hprob_half : IsProbabilityMeasure μbhalf := by
        constructor
        simp [μbhalf, ENNReal.inv_two_add_inv_two]
      have hsub_half : (1 : ℝ≥0∞) - 1 / 2 = 1 / 2 := by
        simpa only [one_div] using ENNReal.one_sub_inv_two
      dsimp only [witSegDist, witCoordMeasure]
      simp only [show ¬ (2 ≤ 1) by omega, hge, hlt2, ↓reduceIte]
      have hres := map_bool_indicator (μ := μbhalf) (a := 0) (b := 1)
        (p := 1 / 2) (by simp [μbhalf]) (by rw [hsub_half]; simp [μbhalf])
      rwa [hsub_half] at hres
    · have hge1 : ¬ idx.val < witDelta := by simp only [idx, witr] at *; omega
      have hge2 : ¬ idx.val < 2 * witDelta := by simp only [idx, witr] at *; omega
      dsimp only [witSegDist, witCoordMeasure]
      simp only [show ¬ (3 ≤ 1) by omega, show (3 : ℕ) ≠ 2 by omega, hge1, hge2, ↓reduceIte]
      exact Measure.map_dirac' hcomp_meas true
  have hLaw : IsPiecewiseLaw P witX witT witN witr witSegDist :=
    ⟨hpart, hprob, hneq, hmeas, hind, hlaw_t⟩
  have hsp : ∀ j, 1 ≤ j → segSpacing witr j = witDelta := fun j hj1 ↦ by
    rw [segSpacing_def, witr, witr, ← Nat.sub_mul, show j - (j - 1) = 1 by omega, one_mul]
  have hminSp : minSpacing witN witr = witDelta := by
    refine le_antisymm ?_ (le_minSpacing_iff.mpr fun j hj1 _ ↦ (hsp j hj1).ge)
    exact (minSpacing_le (N := witN) (r := witr) le_rfl (by rw [hN_val]; omega)).trans_eq
      (hsp 1 le_rfl)
  have hms_eq : ∀ hN' : 1 ≤ witN, minSignalStrength witN hN' witr C_tilde gamma = 5000 := by
    intro hN'
    have hconst : ∀ j, 1 ≤ j →
        C_tilde j * √(min (segSpacing witr j) (segSpacing witr (j + 1)) : ℝ) / gamma j =
          (5000 : ℝ) := by
      intro j hj1
      rw [hsp j hj1, hsp (j + 1) (by omega), min_self]
      have hsq : √(witDelta : ℝ) = 10000 := by
        rw [hδ_val, show ((10 ^ 8 : ℕ) : ℝ) = (10000 : ℝ) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      dsimp only [C_tilde, gamma]
      rw [hsq]
      norm_num
    refine le_antisymm ?_ ?_
    · exact (minSignalStrength_le hN' witr C_tilde gamma le_rfl hN').trans_eq (hconst 1 le_rfl)
    · rw [minSignalStrength_def, Finset.le_inf'_iff]
      intro j hj
      exact (hconst j (Finset.mem_Icc.mp hj).1).ge
  have hlog29 : √(Real.log witT) < 6 := by
    have h2e : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
      linarith
    have hTlt : (witT : ℝ) < Real.exp 29 := by
      have h1 : (witT : ℝ) < (2 : ℝ) ^ 29 := by rw [hT_val, hδ_val]; norm_num
      have h2 : (2 : ℝ) ^ 29 < (Real.exp 1) ^ 29 := pow_lt_pow_left₀ h2e (by norm_num) (by norm_num)
      have h3 : (Real.exp 1) ^ 29 = Real.exp 29 := by
        rw [← Real.exp_nat_mul]
        norm_num
      linarith
    have hloglt : Real.log witT < 29 :=
      (Real.log_lt_iff_lt_exp (by positivity)).mpr hTlt
    have hsq : √(Real.log witT) ^ 2 < (6 : ℝ) ^ 2 := by
      by_cases hlog0 : 0 ≤ Real.log witT
      · rw [Real.sq_sqrt hlog0]; linarith
      · push Not at hlog0
        rw [Real.sqrt_eq_zero_of_nonpos hlog0.le]
        norm_num
    nlinarith [Real.sqrt_nonneg (Real.log witT)]
  have hlog_nn : 0 ≤ √(Real.log witT) := Real.sqrt_nonneg _
  have hN1 : 1 ≤ witN := by rw [hN_val]; norm_num
  have hA1_sig :
      CUnderConst * √(Real.log witT) ≤ minSignalStrength witN hN1 witr C_tilde gamma := by
    rw [hms_eq hN1, CUnderConst]
    linarith
  have hzeta_lt : zeta < C₂Const * minSignalStrength witN hN1 witr C_tilde gamma := by
    rw [hms_eq hN1, C₂Const, CUnderConst]
    dsimp only [zeta]
    rw [C₁Const]
    have h6_lt : √6 < 3 := by
      have hsq : √6 ^ 2 < (3 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 6]
    have h6_pos : (0 : ℝ) < √6 := Real.sqrt_pos.mpr (by norm_num)
    have hinv6 : (1 : ℝ) / 3 < 1 / √6 := one_div_lt_one_div_of_lt h6_pos h6_lt
    linarith
  have hsig_zero : ∀ j, 1 ≤ j → j ≤ witN →
      P.real {ω | L (fun i ↦ segJump witSegDist j (witX (i.val + 1) ω)) <
        C_tilde j / gamma j} = 0 := by
    intro j hj1 hjN
    rw [hN_val] at hjN
    have hsub : {ω | L (fun i ↦ segJump witSegDist j (witX (i.val + 1) ω)) <
          C_tilde j / gamma j} ⊆
        {ω : Fin witT → Bool | ω ⟨0, hTpos⟩ = true} := by
      intro ω hlt
      by_contra hfalse
      have hω0 : ω ⟨0, hTpos⟩ = false := Bool.eq_false_iff.mpr hfalse
      have hX1 : witX 1 ω = 0 := by
        have h1T : 1 ≤ witT := by omega
        simp [witX, h1T, hω0]
      have hjump : |segJump witSegDist j (witX (0 + 1) ω)| = 1 / 2 := by
        rw [Nat.zero_add, hX1, segJump_def]
        interval_cases j
        · have hc1 : cdf (witSegDist 1) 0 = 1 := by
            simpa only [witSegDist, le_rfl, ↓reduceIte] using cdf_dirac_zero 0
          have hc2 : cdf (witSegDist 2) 0 = 1 / 2 := by
            dsimp only [witSegDist]
            simp only [show ¬ (2 ≤ 1) by omega, ↓reduceIte]
            rw [cdf_half_dirac]
            norm_num
          rw [hc2, hc1]; norm_num
        · have hc2 : cdf (witSegDist 2) 0 = 1 / 2 := by
            dsimp only [witSegDist]
            simp only [show ¬ (2 ≤ 1) by omega, ↓reduceIte]
            rw [cdf_half_dirac]
            norm_num
          have hc3 : cdf (witSegDist 3) 0 = 0 := by
            dsimp only [witSegDist]
            simp only [show ¬ (3 ≤ 1) by omega, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte,
              cdf_dirac_one]
            norm_num
          rw [hc3, hc2]; norm_num
      have hge : 1 / 2 ≤ L (fun i ↦ segJump witSegDist j (witX (i.val + 1) ω)) := by
        dsimp only [L]
        rw [lInfMeanDominantNorm_apply]
        have hle := le_ciSup
          (f := fun i : Fin witT ↦ |segJump witSegDist j (witX (i.val + 1) ω)|)
          (Finite.bddAbove_range _) ⟨0, hTpos⟩
        exact hjump.ge.trans hle
      rw [Set.mem_ofPred_eq] at hlt
      dsimp only [C_tilde, gamma] at hlt
      linarith
    have hmeas0 : P {ω : Fin witT → Bool | ω ⟨0, hTpos⟩ = true} = 0 := by
      have hmp := (measurePreserving_eval witCoordMeasure ⟨0, hTpos⟩).measure_preimage
        (s := ({true} : Set Bool)) MeasurableSet.of_discrete.nullMeasurableSet
      have heq_set : (fun ω : Fin witT → Bool ↦ ω ⟨0, hTpos⟩) ⁻¹' {true} =
          {ω : Fin witT → Bool | ω ⟨0, hTpos⟩ = true} := rfl
      rw [← heq_set, hmp]
      have h0 : (⟨0, hTpos⟩ : Fin witT).val < witDelta := hδ_pos
      simp [witCoordMeasure, h0]
    exact le_antisymm
      ((measureReal_mono (μ := P) hsub).trans_eq (by simp [measureReal_def, hmeas0]))
      measureReal_nonneg
  have h13T : 13 ≤ witT := by rw [hT_val, hδ_val]; norm_num
  have h3lam : 3 * 1 ≤ minSpacing witN witr := by rw [hminSp, hδ_val]; norm_num
  have hfin := npid_finiteSample_consistency hLaw h13T hN1 (lam := 1) (d := d) le_rfl h3lam L
    (fun _ _ _ ↦ by norm_num [C_tilde]) (fun _ _ _ ↦ by norm_num [gamma])
    hA1_sig ⟨le_rfl, hzeta_lt⟩ (by norm_num [d]) (fun _ _ _ ↦ by norm_num [d, C_tilde])
  have hsig_sum : ∑ j ∈ Finset.Icc 1 witN,
      P.real {ω | L (fun i ↦ segJump witSegDist j (witX (i.val + 1) ω)) <
        C_tilde j / gamma j} = 0 :=
    Finset.sum_eq_zero fun j hj ↦ hsig_zero j (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2
  have hexp32 : 16 * Real.exp (-32) < 1 / 10 := by
    have h2e : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
      linarith
    have hpow : (2 : ℝ) ^ 32 < Real.exp 32 := by
      have h1 : (2 : ℝ) ^ 32 < (Real.exp 1) ^ 32 := pow_lt_pow_left₀ h2e (by norm_num) (by norm_num)
      have h2 : (Real.exp 1) ^ 32 = Real.exp 32 := by rw [← Real.exp_nat_mul]; norm_num
      linarith
    rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos 32)]
    linarith [show (160 : ℝ) < (2 : ℝ) ^ 32 by norm_num]
  have hpeel_sum : ∑ j ∈ Finset.Icc 1 witN, 8 * Real.exp (-(d * (C_tilde j) ^ 2) / 16384) =
      16 * Real.exp (-32) := by
    have hterm : ∀ j, 8 * Real.exp (-(d * (C_tilde j) ^ 2) / 16384) = 8 * Real.exp (-32) := by
      intro j
      dsimp only [d, C_tilde]
      norm_num
    simp_rw [hterm]
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, hN_val]
    norm_num
    ring
  have hT_inv : 2 / (witT : ℝ) < 1 / 100 := by rw [hT_val, hδ_val]; norm_num
  have hgt_half : (1 / 2 : ℝ) <
      P.real {ω | (npidSorted (fun t ↦ witX t ω) witT 1 zeta L).length = witN ∧
        ∀ j, 1 ≤ j → j ≤ witN →
          ∀ hj : j - 1 < (npidSorted (fun t ↦ witX t ω) witT 1 zeta L).length,
            |(npidSorted (fun t ↦ witX t ω) witT 1 zeta L)[j - 1]'hj - (witr j : ℝ)| /
              (gamma j) ^ 2 ≤ d} := by
    linarith [hfin, hsig_sum, hpeel_sum, hT_inv, hexp32]
  refine ⟨Fin witT → Bool, inferInstance, P, inferInstance, witX, witT, witN, 1, witr, witSegDist,
    L, C_tilde, gamma, zeta, d, hLaw, h13T, hN1, le_rfl, h3lam,
    fun _ _ _ ↦ by norm_num [C_tilde], fun _ _ _ ↦ by norm_num [gamma],
    fun _ ↦ ⟨hA1_sig, le_rfl, hzeta_lt⟩, by norm_num [d],
    by rw [hminSp, hδ_val]; norm_num [d], hgt_half⟩

end NonVacuityWitness

end Papers.arxiv_2504_21379

end
