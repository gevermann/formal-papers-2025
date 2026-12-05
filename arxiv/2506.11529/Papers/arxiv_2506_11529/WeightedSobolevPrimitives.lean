module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksym Kyselov, "Error Analysis of
   Truncation Legendre Method for Solving Numerical Differentiation", arXiv:2506.11529,
   https://arxiv.org/abs/2506.11529. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11529.WeightedSobolevForward

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Weighted Sobolev Primitives and Interior Integrability

Proves interior interval integrability and the Hardy-type weighted $L^2$ primitive estimate
needed for the converse inclusion $W_2^r \subseteq L_2^r$ (up to a.e. equality) in Remark
`\ref{Tom}`: if $(1 - t^2)^{j+1} (g_1 t)^2$ is integrable on $(-1, 1)$, then the primitive
$g_0(t) = \int_0^t g_1(u)\,du$ satisfies $(1 - t^2)^j (g_0 t)^2 \in L^1(-1, 1)$.

## Main declarations

* `Papers.arxiv_2506_11529.intervalIntegrable_on_subinterval_of_weighted_sq`: interior interval
  integrability on compact subintervals $[a, b] \subset (-1, 1)$.
* `Papers.arxiv_2506_11529.weighted_sq_integrable_primitive`: weighted $L^2$ primitive bound
  from weight index $j + 1$ to $j$.

## Source correspondence

* `Legandre_Kyselov_fin.tex`: Section 1 (lines 160–179, Remark
  `\label{Tom}`).
-/

namespace Papers.arxiv_2506_11529

open scoped ENNReal
open Filter MeasureTheory

public section

/-- If `(1 - t^2)^j (g t)^2` is integrable on `(-1, 1)` and `g` is `a.e.` strongly measurable,
then `g` is interval integrable on every compact subinterval `[a, b] ⊆ (-1, 1)`. -/
theorem intervalIntegrable_on_subinterval_of_weighted_sq {j : ℕ} {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioc (-1 : ℝ) 1)))
    (hg_int : IntervalIntegrable (fun t ↦ weightedSobolevWeight j t * (g t) ^ 2) volume (-1) 1)
    {a b : ℝ} (ha1 : -1 < a) (ha2 : a < 1) (hb1 : -1 < b) (hb2 : b < 1) :
    IntervalIntegrable g volume a b := by
  let α := min a b
  let β := max a b
  have hα : -1 < α := lt_min ha1 hb1
  have hβ : β < 1 := max_lt ha2 hb2
  let c := min (1 - β) (1 + α)
  have hc : 0 < c := lt_min (by linarith) (by linarith)
  let C := (c ^ (2 * j))⁻¹
  have hsub : Set.uIoc a b ⊆ Set.Ioc (-1 : ℝ) 1 := Set.Ioc_subset_Ioc hα.le hβ.le
  rw [intervalIntegrable_iff]
  refine (((by fun_prop : Continuous fun _ : ℝ ↦ (1 : ℝ)).integrableOn_Ioc).add
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hg_int).mono_set
      hsub |>.const_mul C)).mono' (hg_meas.mono_measure (Measure.restrict_mono hsub le_rfl)) ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  refine Eventually.of_forall fun t ht ↦ ?_
  have htIcc : t ∈ Set.Icc α β := Set.Ioc_subset_Icc_self ht
  have hw_le : c ^ (2 * j) ≤ weightedSobolevWeight j t := by
    rw [weightedSobolevWeight_def, two_mul, pow_add]
    exact mul_le_mul (pow_le_pow_left₀ hc.le ((min_le_left _ _).trans (by linarith [htIcc.2])) j)
      (pow_le_pow_left₀ hc.le ((min_le_right _ _).trans (by linarith [htIcc.1])) j)
      (pow_nonneg hc.le j) (pow_nonneg (by linarith [htIcc.2, hβ]) j)
  have hsq : (g t) ^ 2 ≤ C * (weightedSobolevWeight j t * (g t) ^ 2) :=
    (le_inv_mul_iff₀ (pow_pos hc _)).mpr (mul_le_mul_of_nonneg_right hw_le (sq_nonneg _))
  have habs : |g t| ≤ 1 + (g t) ^ 2 := by nlinarith [sq_nonneg (1 - |g t|), sq_abs (g t)]
  rw [Real.norm_eq_abs]; dsimp; linarith

private lemma integrableOn_one_sub_rpow_neg_half :
    IntegrableOn (fun t : ℝ ↦ (1 - t) ^ (-1 / 2 : ℝ)) (Set.Ioo (0 : ℝ) 1) volume := by
  let f : ℝ → ℝ := fun t ↦ (1 - t) ^ (-1 / 2 : ℝ)
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioo 0 1)) :=
    ((continuousOn_const.sub continuousOn_id).rpow_const fun t ht ↦
      Or.inl (by change 1 - t ≠ 0; linarith [ht.2])).aestronglyMeasurable measurableSet_Ioo
  let b : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  let g : ℕ → ℝ → ℝ≥0∞ := fun n ↦ (Set.Ioo (0 : ℝ) (b n)).indicator fun t ↦ ‖f t‖ₑ
  have hg_eq : ∀ n, g n = (Set.Ioo (0 : ℝ) (b n)).indicator fun t ↦ ENNReal.ofReal (f t) := by
    intro n; ext t; by_cases ht : t ∈ Set.Ioo (0 : ℝ) (b n)
    · dsimp [g]; rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have hnn : 0 ≤ f t := Real.rpow_nonneg (by dsimp [b] at ht; linarith [ht.2]) _
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn]
    · simp [g, ht]
  have hg_meas : ∀ n, Measurable (g n) := fun n ↦ by
    rw [hg_eq n]
    exact (ENNReal.measurable_ofReal.comp
      ((measurable_const.sub measurable_id).pow_const (-1 / 2 : ℝ))).indicator measurableSet_Ioo
  have hg_mono : Monotone g := fun m n hmn t ↦ by
    by_cases htm : t ∈ Set.Ioo (0 : ℝ) (b m)
    · have hbm : b m ≤ b n := by
        have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
        have hle : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
        have hdiv : 1 / ((n : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) := one_div_le_one_div_of_le hm hle
        dsimp [b]; linarith
      have htn : t ∈ Set.Ioo (0 : ℝ) (b n) := ⟨htm.1, lt_of_lt_of_le htm.2 hbm⟩
      dsimp [g]; rw [Set.indicator_of_mem htm, Set.indicator_of_mem htn]
    · dsimp [g]; rw [Set.indicator_of_notMem htm]; exact zero_le
  have hsup : ∀ t : ℝ, (⨆ n : ℕ, g n t) = (Set.Ioo (0 : ℝ) 1).indicator (fun t ↦ ‖f t‖ₑ) t := by
    intro t; by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem ht]
      refine le_antisymm (iSup_le fun n ↦ ?_) ?_
      · by_cases htn : t ∈ Set.Ioo (0 : ℝ) (b n)
        · dsimp [g]; rw [Set.indicator_of_mem htn]
        · simp [g, htn]
      · obtain ⟨N, hN⟩ := exists_nat_gt (1 / (1 - t))
        have htN : t ∈ Set.Ioo (0 : ℝ) (b N) := ⟨ht.1, by
          have : 1 / ((N : ℝ) + 2) < 1 - t := by
            rw [div_lt_comm₀ (by positivity) (by linarith [ht.2])]; linarith
          dsimp [b]; linarith⟩
        exact le_iSup_of_le N (by dsimp [g]; rw [Set.indicator_of_mem htN])
    · have hnot : ∀ n : ℕ, t ∉ Set.Ioo (0 : ℝ) (b n) := fun n hn ↦ by
        have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        dsimp [b] at hn; exact ht ⟨hn.1, by linarith [hn.2]⟩
      simp [g, ht, hnot]
  refine ⟨hf_meas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, ← lintegral_indicator measurableSet_Ioo,
    show (∫⁻ t, (Set.Ioo (0 : ℝ) 1).indicator (fun t ↦ ‖f t‖ₑ) t) = ∫⁻ t, ⨆ n : ℕ, g n t from
      lintegral_congr fun t ↦ (hsup t).symm,
    lintegral_iSup hg_meas hg_mono]
  refine (iSup_le fun n ↦ ?_).trans_lt (ENNReal.ofReal_lt_top (r := 2))
  have hb0 : 0 < b n := by
    have : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    dsimp [b]; linarith
  have hb1 : b n < 1 := by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    dsimp [b]; linarith
  have hcont : ContinuousOn f (Set.uIcc (0 : ℝ) (b n)) :=
    (continuousOn_const.sub continuousOn_id).rpow_const fun t ht ↦ by
      rw [Set.uIcc_of_le hb0.le] at ht; exact Or.inl (by change 1 - t ≠ 0; linarith [ht.2])
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (b n),
      HasDerivAt (fun x : ℝ ↦ -2 * (1 - x) ^ (1 / 2 : ℝ)) (f t) t := fun t ht ↦ by
    rw [Set.uIcc_of_le hb0.le] at ht
    convert ((Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ))
      (Or.inl (by linarith [ht.2] : 1 - t ≠ 0))).comp t
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t))).const_mul (-2) using 1
    · dsimp [f]
    · dsimp [f]; rw [show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num]; ring
  have hint_bn : ∫ t in (0 : ℝ)..(b n), f t ≤ 2 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((hcont.mono Set.Icc_subset_uIcc).intervalIntegrable_of_Icc hb0.le)
    have hnn : 0 ≤ (1 - b n) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
    simp only [sub_zero, Real.one_rpow] at hftc; linarith
  rw [hg_eq n]
  rw [lintegral_indicator measurableSet_Ioo, setLIntegral_congr Ioo_ae_eq_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb0.le).mp
        ((hcont.mono Set.Icc_subset_uIcc).intervalIntegrable_of_Icc hb0.le))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
        Real.rpow_nonneg (by linarith [ht.2]) _),
    ← intervalIntegral.integral_of_le hb0.le]
  exact ENNReal.ofReal_le_ofReal hint_bn

private lemma integrableOn_one_add_rpow_neg_half :
    IntegrableOn (fun t : ℝ ↦ (1 + t) ^ (-1 / 2 : ℝ)) (Set.Ioo (-1 : ℝ) 0) volume := by
  let f : ℝ → ℝ := fun t ↦ (1 + t) ^ (-1 / 2 : ℝ)
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioo (-1) 0)) :=
    ((continuousOn_const.add continuousOn_id).rpow_const fun t ht ↦
      Or.inl (by change 1 + t ≠ 0; linarith [ht.1])).aestronglyMeasurable measurableSet_Ioo
  let a : ℕ → ℝ := fun n ↦ -1 + 1 / ((n : ℝ) + 2)
  let g : ℕ → ℝ → ℝ≥0∞ := fun n ↦ (Set.Ioo (a n) 0).indicator fun t ↦ ‖f t‖ₑ
  have hg_eq : ∀ n, g n = (Set.Ioo (a n) 0).indicator fun t ↦ ENNReal.ofReal (f t) := by
    intro n; ext t; by_cases ht : t ∈ Set.Ioo (a n) 0
    · dsimp [g]; rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have hnn : 0 ≤ f t := Real.rpow_nonneg (by dsimp [a] at ht; linarith [ht.1]) _
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn]
    · simp [g, ht]
  have hg_meas : ∀ n, Measurable (g n) := fun n ↦ by
    rw [hg_eq n]
    exact (ENNReal.measurable_ofReal.comp
      ((measurable_const.add measurable_id).pow_const (-1 / 2 : ℝ))).indicator measurableSet_Ioo
  have hg_mono : Monotone g := fun m n hmn t ↦ by
    by_cases htm : t ∈ Set.Ioo (a m) 0
    · have han : a n ≤ a m := by
        have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
        have hle : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
        have hdiv : 1 / ((n : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) := one_div_le_one_div_of_le hm hle
        dsimp [a]; linarith
      have htn : t ∈ Set.Ioo (a n) 0 := ⟨lt_of_le_of_lt han htm.1, htm.2⟩
      dsimp [g]; rw [Set.indicator_of_mem htm, Set.indicator_of_mem htn]
    · dsimp [g]; rw [Set.indicator_of_notMem htm]; exact zero_le
  have hsup : ∀ t : ℝ, (⨆ n : ℕ, g n t) = (Set.Ioo (-1 : ℝ) 0).indicator (fun t ↦ ‖f t‖ₑ) t := by
    intro t; by_cases ht : t ∈ Set.Ioo (-1 : ℝ) 0
    · rw [Set.indicator_of_mem ht]
      refine le_antisymm (iSup_le fun n ↦ ?_) ?_
      · by_cases htn : t ∈ Set.Ioo (a n) 0
        · dsimp [g]; rw [Set.indicator_of_mem htn]
        · simp [g, htn]
      · obtain ⟨N, hN⟩ := exists_nat_gt (1 / (1 + t))
        have htN : t ∈ Set.Ioo (a N) 0 := ⟨by
          have : 1 / ((N : ℝ) + 2) < 1 + t := by
            rw [div_lt_comm₀ (by positivity) (by linarith [ht.1])]; linarith
          dsimp [a]; linarith, ht.2⟩
        exact le_iSup_of_le N (by dsimp [g]; rw [Set.indicator_of_mem htN])
    · have hnot : ∀ n : ℕ, t ∉ Set.Ioo (a n) 0 := fun n hn ↦ by
        have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        dsimp [a] at hn; exact ht ⟨by linarith [hn.1], hn.2⟩
      simp [g, ht, hnot]
  refine ⟨hf_meas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, ← lintegral_indicator measurableSet_Ioo,
    show (∫⁻ t, (Set.Ioo (-1 : ℝ) 0).indicator (fun t ↦ ‖f t‖ₑ) t) = ∫⁻ t, ⨆ n : ℕ, g n t from
      lintegral_congr fun t ↦ (hsup t).symm,
    lintegral_iSup hg_meas hg_mono]
  refine (iSup_le fun n ↦ ?_).trans_lt (ENNReal.ofReal_lt_top (r := 2))
  have ha0 : a n < 0 := by
    have : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    dsimp [a]; linarith
  have hcont : ContinuousOn f (Set.uIcc (a n) 0) :=
    (continuousOn_const.add continuousOn_id).rpow_const fun t ht ↦ by
      rw [Set.uIcc_of_le ha0.le] at ht
      have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      dsimp [a] at ht; exact Or.inl (by change 1 + t ≠ 0; linarith [ht.1])
  have hderiv : ∀ t ∈ Set.uIcc (a n) 0,
      HasDerivAt (fun x : ℝ ↦ 2 * (1 + x) ^ (1 / 2 : ℝ)) (f t) t := fun t ht ↦ by
    rw [Set.uIcc_of_le ha0.le] at ht
    have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    dsimp [a] at ht
    convert ((Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ))
      (Or.inl (by linarith [ht.1] : 1 + t ≠ 0))).comp t
      ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t))).const_mul 2 using 1
    · dsimp [f]
    · dsimp [f]; rw [show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num]; ring
  have hint_an : ∫ t in (a n)..(0 : ℝ), f t ≤ 2 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((hcont.mono Set.Icc_subset_uIcc).intervalIntegrable_of_Icc ha0.le)
    have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have hnn : 0 ≤ (1 + a n) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by dsimp [a]; linarith) _
    simp only [add_zero, Real.one_rpow] at hftc; linarith
  rw [hg_eq n]
  rw [lintegral_indicator measurableSet_Ioo, setLIntegral_congr Ioo_ae_eq_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha0.le).mp
        ((hcont.mono Set.Icc_subset_uIcc).intervalIntegrable_of_Icc ha0.le))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ Real.rpow_nonneg (by
        have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        dsimp [a] at ht; linarith [ht.1]) _),
    ← intervalIntegral.integral_of_le ha0.le]
  exact ENNReal.ofReal_le_ofReal hint_an

/-- Hardy-type weighted $L^2$ primitive bound: if $(1 - t^2)^{j+1} (g_1 t)^2$ is integrable on
$(-1, 1)$, then the zero-anchored primitive $g_0(t) = \int_0^t g_1(u)\,du$ satisfies
$(1 - t^2)^j (g_0 t)^2 \in L^1(-1, 1)$. -/
theorem weighted_sq_integrable_primitive {j : ℕ} {g₁ : ℝ → ℝ}
    (hg₁_meas : AEStronglyMeasurable g₁ (volume.restrict (Set.Ioc (-1 : ℝ) 1)))
    (hg₁_int : IntervalIntegrable
      (fun t ↦ weightedSobolevWeight (j + 1) t * (g₁ t) ^ 2) volume (-1) 1) :
    let g₀ : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, g₁ u
    AEStronglyMeasurable g₀ (volume.restrict (Set.Ioc (-1 : ℝ) 1)) ∧
      IntervalIntegrable (fun t ↦ weightedSobolevWeight j t * (g₀ t) ^ 2) volume (-1) 1 := by
  intro g₀
  have hpos_bound : ∀ {h₁ : ℝ → ℝ},
      AEStronglyMeasurable h₁ (volume.restrict (Set.Ioc (-1 : ℝ) 1)) →
      IntervalIntegrable (fun t ↦ weightedSobolevWeight (j + 1) t * (h₁ t) ^ 2) volume (-1) 1 →
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        weightedSobolevWeight j t * (∫ u in (0 : ℝ)..t, h₁ u) ^ 2 ≤
          ((∫ s in (-1 : ℝ)..1, weightedSobolevWeight (j + 1) s * (h₁ s) ^ 2) + 1) *
            (if j = 0 then 2 * (1 - t) ^ (-1 / 2 : ℝ) else 2 ^ j) := by
    intro h₁ hh₁_meas hh₁_int t ht
    let M := (∫ s in (-1 : ℝ)..1, weightedSobolevWeight (j + 1) s * (h₁ s) ^ 2) + 1
    have hM_pos : 0 < M := by
      have hnn : 0 ≤ ∫ s in (-1 : ℝ)..1, weightedSobolevWeight (j + 1) s * (h₁ s) ^ 2 :=
        intervalIntegral.integral_nonneg (by norm_num) fun s hs ↦
          mul_nonneg (weightedSobolevWeight_nonneg (j + 1) hs) (sq_nonneg _)
      linarith
    let I_t := ∫ u in (0 : ℝ)..t, (1 - u) ^ (-((j + 1 : ℕ) : ℝ))
    have hI_cont : ContinuousOn (fun u : ℝ ↦ (1 - u) ^ (-((j + 1 : ℕ) : ℝ))) (Set.Icc 0 t) :=
      (continuousOn_const.sub continuousOn_id).rpow_const fun u hu ↦
        Or.inl (by change 1 - u ≠ 0; linarith [hu.2, ht.2])
    have hI_pos : 0 < I_t :=
      intervalIntegral.integral_pos ht.1 hI_cont
        (fun u hu ↦ Real.rpow_nonneg (by linarith [hu.2, ht.2]) _)
        ⟨0, Set.left_mem_Icc.mpr ht.1.le, by norm_num⟩
    let α := Real.sqrt (M / I_t)
    have hα_pos : 0 < α := Real.sqrt_pos.mpr (div_pos hM_pos hI_pos)
    have hh₁_0t := intervalIntegrable_on_subinterval_of_weighted_sq hh₁_meas hh₁_int
      (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1) (by linarith [ht.1]) ht.2
    have hsub_0t : Set.uIcc 0 t ⊆ Set.uIcc (-1 : ℝ) 1 := by
      rw [Set.uIcc_of_le ht.1.le, Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc (by norm_num) ht.2.le
    have hpt_le : ∀ u ∈ Set.Icc (0 : ℝ) t,
        |h₁ u| ≤ (1 / 2) * ((1 / α) * (weightedSobolevWeight (j + 1) u * (h₁ u) ^ 2) +
          α * (1 - u) ^ (-((j + 1 : ℕ) : ℝ))) := by
      intro u hu
      have h1u : 0 < 1 - u := by linarith [hu.2, ht.2]
      have hw_ge : (1 - u) ^ (j + 1) ≤ weightedSobolevWeight (j + 1) u := by
        rw [weightedSobolevWeight_def]
        exact le_mul_of_one_le_right (pow_nonneg h1u.le _) (one_le_pow₀ (by linarith [hu.1]))
      have hw_pos : 0 < weightedSobolevWeight (j + 1) u := lt_of_lt_of_le (pow_pos h1u _) hw_ge
      have hinv_le : 1 / weightedSobolevWeight (j + 1) u ≤ (1 - u) ^ (-((j + 1 : ℕ) : ℝ)) := by
        rw [one_div, Real.rpow_neg h1u.le, Real.rpow_natCast]
        exact inv_anti₀ (pow_pos h1u _) hw_ge
      have hsq_nn : 0 ≤ (weightedSobolevWeight (j + 1) u * |h₁ u| - α) ^ 2 := sq_nonneg _
      have hmul : 2 * α * weightedSobolevWeight (j + 1) u * |h₁ u| ≤
          weightedSobolevWeight (j + 1) u ^ 2 * (h₁ u) ^ 2 + α ^ 2 := by
        nlinarith [sq_abs (h₁ u)]
      have h1 : |h₁ u| ≤ (1 / 2) * ((1 / α) * (weightedSobolevWeight (j + 1) u * (h₁ u) ^ 2) +
          α * (1 / weightedSobolevWeight (j + 1) u)) := by
        have hden : 0 < 2 * α * weightedSobolevWeight (j + 1) u := by positivity
        rw [← mul_le_mul_iff_of_pos_left hden]
        have hne1 : α ≠ 0 := hα_pos.ne'
        have hne2 : weightedSobolevWeight (j + 1) u ≠ 0 := hw_pos.ne'
        calc 2 * α * weightedSobolevWeight (j + 1) u * |h₁ u|
            ≤ weightedSobolevWeight (j + 1) u ^ 2 * (h₁ u) ^ 2 + α ^ 2 := hmul
          _ = 2 * α * weightedSobolevWeight (j + 1) u *
                ((1 / 2) * ((1 / α) * (weightedSobolevWeight (j + 1) u * (h₁ u) ^ 2) +
                  α * (1 / weightedSobolevWeight (j + 1) u))) := by
              field_simp [hne1, hne2]
      nlinarith
    have hint_0t_le : ∫ u in (0 : ℝ)..t, weightedSobolevWeight (j + 1) u * (h₁ u) ^ 2 ≤ M := by
      dsimp [M]
      rw [intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_of_le (by norm_num)]
      have hset := MeasureTheory.setIntegral_mono_set
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hh₁_int)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦
          mul_nonneg (weightedSobolevWeight_nonneg (j + 1) (Set.Ioc_subset_Icc_self hu))
            (sq_nonneg _))
        (Eventually.of_forall (Set.Ioc_subset_Ioc (by norm_num : (-1 : ℝ) ≤ 0) ht.2.le))
      linarith
    have habs_int : |∫ u in (0 : ℝ)..t, h₁ u| ≤ Real.sqrt (M * I_t) := by
      have h1 := (intervalIntegral.abs_integral_le_integral_abs ht.1.le).trans
        (intervalIntegral.integral_mono_on ht.1.le hh₁_0t.abs
          (((hh₁_int.mono_set hsub_0t).const_mul (1 / α)).add
            ((hI_cont.intervalIntegrable_of_Icc ht.1.le).const_mul α) |>.const_mul (1 / 2))
          hpt_le)
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
          ((hh₁_int.mono_set hsub_0t).const_mul (1 / α))
          ((hI_cont.intervalIntegrable_of_Icc ht.1.le).const_mul α),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h1
      have h2 : (1 / 2 : ℝ) * ((1 / α) * M + α * I_t) = Real.sqrt (M * I_t) := by
        have hα_sq : α ^ 2 = M / I_t := Real.sq_sqrt (div_nonneg hM_pos.le hI_pos.le)
        have hne_α : α ≠ 0 := hα_pos.ne'
        have hne_I : I_t ≠ 0 := hI_pos.ne'
        have h1' : (1 / 2 : ℝ) * ((1 / α) * M + α * I_t) = M / α := by
          have hmul_eq : α * I_t = M / α := by
            rw [eq_div_iff hne_α]
            calc α * I_t * α = α ^ 2 * I_t := by ring
              _ = (M / I_t) * I_t := by rw [hα_sq]
              _ = M := div_mul_cancel₀ _ hne_I
          rw [hmul_eq]; ring
        rw [h1', div_eq_iff hne_α]
        dsimp [α]
        rw [← Real.sqrt_mul (mul_nonneg hM_pos.le hI_pos.le),
          show M * I_t * (M / I_t) = M ^ 2 by field_simp [hne_I],
          Real.sqrt_sq hM_pos.le]
      have hinv_pos : 0 < 1 / α := div_pos zero_lt_one hα_pos
      nlinarith
    have hsq_int : (∫ u in (0 : ℝ)..t, h₁ u) ^ 2 ≤ M * I_t := by
      rw [← sq_abs, Real.sq_sqrt (mul_nonneg hM_pos.le hI_pos.le) |>.symm]
      exact pow_le_pow_left₀ (abs_nonneg _) habs_int 2
    split_ifs with hj0
    · subst hj0
      have hI_le : I_t ≤ 2 * (1 - t) ^ (-1 / 2 : ℝ) := by
        have hle_u : ∀ u ∈ Set.Icc (0 : ℝ) t,
            (1 - u) ^ (-((0 + 1 : ℕ) : ℝ)) ≤ (1 - t) ^ (-1 / 2 : ℝ) * (1 - u) ^ (-1 / 2 : ℝ) := by
          intro u hu
          have h1u : 0 < 1 - u := by linarith [hu.2, ht.2]
          have h1t : 0 < 1 - t := by linarith [ht.2]
          have hrpow_le : (1 - u) ^ (-1 / 2 : ℝ) ≤ (1 - t) ^ (-1 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_nonpos h1t (by linarith [hu.2]) (by norm_num)
          calc (1 - u) ^ (-((0 + 1 : ℕ) : ℝ)) = (1 - u) ^ ((-1 / 2 : ℝ) + (-1 / 2 : ℝ)) := by
                norm_num
            _ = (1 - u) ^ (-1 / 2 : ℝ) * (1 - u) ^ (-1 / 2 : ℝ) := Real.rpow_add h1u _ _
            _ ≤ (1 - t) ^ (-1 / 2 : ℝ) * (1 - u) ^ (-1 / 2 : ℝ) :=
                mul_le_mul_of_nonneg_right hrpow_le (Real.rpow_nonneg h1u.le _)
        have hint_half : ∫ u in (0 : ℝ)..t, (1 - u) ^ (-1 / 2 : ℝ) ≤ 2 := by
          have hcont2 : ContinuousOn (fun u : ℝ ↦ (1 - u) ^ (-1 / 2 : ℝ)) (Set.uIcc 0 t) :=
            (continuousOn_const.sub continuousOn_id).rpow_const fun u hu ↦ by
              rw [Set.uIcc_of_le ht.1.le] at hu
              exact Or.inl (by change 1 - u ≠ 0; linarith [hu.2, ht.2])
          have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu ↦ by
            rw [Set.uIcc_of_le ht.1.le] at hu
            convert ((Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ))
              (Or.inl (by linarith [hu.2, ht.2] : 1 - u ≠ 0))).comp u
              ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u))).const_mul (-2) using 1
            rw [show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num]; ring)
            ((hcont2.mono Set.Icc_subset_uIcc).intervalIntegrable_of_Icc ht.1.le)
          have hnn := Real.rpow_nonneg (by linarith [ht.2] : 0 ≤ 1 - t) (1 / 2 : ℝ)
          dsimp only [Function.comp_apply] at hftc2
          simp only [sub_zero, Real.one_rpow, mul_one] at hftc2; linarith
        calc I_t ≤ ∫ u in (0 : ℝ)..t, (1 - t) ^ (-1 / 2 : ℝ) * (1 - u) ^ (-1 / 2 : ℝ) :=
              intervalIntegral.integral_mono_on ht.1.le (hI_cont.intervalIntegrable_of_Icc ht.1.le)
                (((continuousOn_const.sub continuousOn_id).rpow_const fun u hu ↦
                  Or.inl (by change 1 - u ≠ 0; linarith [hu.2, ht.2])).const_mul
                  _ |>.intervalIntegrable_of_Icc ht.1.le) hle_u
          _ = (1 - t) ^ (-1 / 2 : ℝ) * ∫ u in (0 : ℝ)..t, (1 - u) ^ (-1 / 2 : ℝ) :=
              intervalIntegral.integral_const_mul _ _
          _ ≤ (1 - t) ^ (-1 / 2 : ℝ) * 2 :=
              mul_le_mul_of_nonneg_left hint_half (Real.rpow_nonneg (by linarith [ht.2]) _)
          _ = 2 * (1 - t) ^ (-1 / 2 : ℝ) := by ring
      rw [weightedSobolevWeight_def, pow_zero, pow_zero, mul_one, one_mul]
      exact hsq_int.trans (mul_le_mul_of_nonneg_left hI_le hM_pos.le)
    · have hj1 : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hj0)
      have hI_le : I_t ≤ (1 - t) ^ (-(j : ℝ)) := by
        have hftc_j := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu ↦ by
          rw [Set.uIcc_of_le ht.1.le] at hu
          convert ((Real.hasDerivAt_rpow_const
            (Or.inl (by linarith [hu.2, ht.2] : 1 - u ≠ 0))).comp u
            ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u))).const_mul
            (1 / (j : ℝ)) using 1
          push_cast; rw [show -(j : ℝ) - 1 = -((j : ℝ) + 1) by ring]
          have hj_ne : (j : ℝ) ≠ 0 := by positivity
          field_simp [hj_ne]; ring)
          (hI_cont.intervalIntegrable_of_Icc ht.1.le)
        dsimp only [Function.comp_apply] at hftc_j
        simp only [sub_zero, Real.one_rpow, mul_one] at hftc_j
        have hge1 : 1 ≤ (1 - t) ^ (-(j : ℝ)) :=
          Real.one_le_rpow_of_pos_of_le_one_of_nonpos
            (by linarith [ht.2]) (by linarith [ht.1]) (neg_nonpos.mpr (Nat.cast_nonneg j))
        have hone : 1 / (j : ℝ) ≤ 1 := by simpa using one_div_le_one_div_of_le zero_lt_one hj1
        have hmul_le : (1 / (j : ℝ)) * ((1 - t) ^ (-(j : ℝ)) - 1) ≤
            1 * ((1 - t) ^ (-(j : ℝ)) - 1) :=
          mul_le_mul_of_nonneg_right hone (by linarith)
        change ∫ u in (0 : ℝ)..t, (1 - u) ^ (-((j + 1 : ℕ) : ℝ)) ≤ (1 - t) ^ (-(j : ℝ))
        linarith
      have hw_le : weightedSobolevWeight j t * (1 - t) ^ (-(j : ℝ)) ≤ 2 ^ j := by
        rw [weightedSobolevWeight_def, mul_right_comm, ← Real.rpow_natCast (1 - t) j,
          ← Real.rpow_add (by linarith [ht.2]), add_neg_cancel, Real.rpow_zero, one_mul]
        exact pow_le_pow_left₀ (by linarith [ht.1]) (by linarith [ht.2]) j
      calc weightedSobolevWeight j t * (∫ u in (0 : ℝ)..t, h₁ u) ^ 2
          ≤ weightedSobolevWeight j t * (M * I_t) :=
            mul_le_mul_of_nonneg_left hsq_int
              (weightedSobolevWeight_nonneg j ⟨by linarith [ht.1], ht.2.le⟩)
        _ = M * (weightedSobolevWeight j t * I_t) := by ring
        _ ≤ M * (weightedSobolevWeight j t * (1 - t) ^ (-(j : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hI_le
              (weightedSobolevWeight_nonneg j ⟨by linarith [ht.1], ht.2.le⟩)) hM_pos.le
        _ ≤ M * 2 ^ j := mul_le_mul_of_nonneg_left hw_le hM_pos.le
  have hg₀_meas : AEStronglyMeasurable g₀ (volume.restrict (Set.Ioc (-1 : ℝ) 1)) := by
    refine aesm_Ioc_of_Icc_exhaustion fun n ↦ ?_
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have h12 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hint_n := intervalIntegrable_on_subinterval_of_weighted_sq hg₁_meas hg₁_int
      (a := -1 + 1 / ((n : ℝ) + 2)) (b := 1 - 1 / ((n : ℝ) + 2))
      (by linarith) (by linarith) (by linarith) (by linarith)
    exact (hint_n.absolutelyContinuousOnInterval_intervalIntegral (c := 0)
      (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith, by linarith⟩)).continuousOn
        |>.intervalIntegrable
  refine ⟨hg₀_meas, ?_⟩
  let M := (∫ s in (-1 : ℝ)..1, weightedSobolevWeight (j + 1) s * (g₁ s) ^ 2) + 1
  have hM_pos : 0 < M := by
    have hnn : 0 ≤ ∫ s in (-1 : ℝ)..1, weightedSobolevWeight (j + 1) s * (g₁ s) ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num : (-1 : ℝ) ≤ 1) fun s hs ↦
        mul_nonneg (weightedSobolevWeight_nonneg (j + 1) hs) (sq_nonneg _)
    linarith
  let B_fun : ℝ → ℝ := fun t ↦ M *
    (if j = 0 then 2 * (1 - t) ^ (-1 / 2 : ℝ) + 2 * (1 + t) ^ (-1 / 2 : ℝ) else 2 ^ j)
  have hB_int : IntegrableOn B_fun (Set.Ioo (-1 : ℝ) 1) volume := by
    dsimp [B_fun]; split_ifs with hj0
    · have h_eq : Set.Ioo (-1 : ℝ) 1 = Set.Ioo (-1 : ℝ) 0 ∪ Set.Ioo 0 1 ∪ {(0 : ℝ)} := by
        ext x; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff]; constructor
        · intro ⟨h1, h2⟩; rcases lt_trichotomy x 0 with hlt | rfl | hgt
          · exact Or.inl (Or.inl ⟨h1, hlt⟩)
          · exact Or.inr rfl
          · exact Or.inl (Or.inr ⟨hgt, h2⟩)
        · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | rfl) <;> exact ⟨by linarith, by linarith⟩
      have h1 : IntegrableOn (fun t : ℝ ↦ 2 * (1 - t) ^ (-1 / 2 : ℝ))
          (Set.Ioo (-1 : ℝ) 1) volume := by
        rw [h_eq]
        refine ((IntegrableOn.union ?_ (integrableOn_one_sub_rpow_neg_half.const_mul 2))).union
          (integrableOn_singleton (x := (0 : ℝ)) (hx := by simp))
        refine (((by fun_prop : Continuous fun _ : ℝ ↦ (2 : ℝ)).integrableOn_Ioc.mono_set
          Set.Ioo_subset_Ioc_self).mono'
          ((((continuousOn_const.sub continuousOn_id).rpow_const
            fun t ht ↦ Or.inl (by change 1 - t ≠ 0; linarith [ht.2])).const_mul 2)
              |>.aestronglyMeasurable measurableSet_Ioo) ?_)
        rw [ae_restrict_iff' measurableSet_Ioo]
        refine Eventually.of_forall fun t ht ↦ ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num)
          (Real.rpow_nonneg (by linarith [ht.2]) _))]
        have : (1 - t) ^ (-1 / 2 : ℝ) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith [ht.2]) (by norm_num)
        linarith
      have h2 : IntegrableOn (fun t : ℝ ↦ 2 * (1 + t) ^ (-1 / 2 : ℝ))
          (Set.Ioo (-1 : ℝ) 1) volume := by
        rw [h_eq]
        refine ((IntegrableOn.union (integrableOn_one_add_rpow_neg_half.const_mul 2) ?_)).union
          (integrableOn_singleton (x := (0 : ℝ)) (hx := by simp))
        refine (((by fun_prop : Continuous fun _ : ℝ ↦ (2 : ℝ)).integrableOn_Ioc.mono_set
          Set.Ioo_subset_Ioc_self).mono'
          ((((continuousOn_const.add continuousOn_id).rpow_const
            fun t ht ↦ Or.inl (by change 1 + t ≠ 0; linarith [ht.1])).const_mul 2)
              |>.aestronglyMeasurable measurableSet_Ioo) ?_)
        rw [ae_restrict_iff' measurableSet_Ioo]
        refine Eventually.of_forall fun t ht ↦ ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num)
          (Real.rpow_nonneg (by linarith [ht.1]) _))]
        have : (1 + t) ^ (-1 / 2 : ℝ) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith [ht.1]) (by norm_num)
        linarith
      exact (h1.add h2).const_mul M
    · exact ((by fun_prop : Continuous fun _ : ℝ ↦ M * (2 : ℝ) ^ j).integrableOn_Ioc.mono_set
        Set.Ioo_subset_Ioc_self)
  have hw_cont : Continuous (weightedSobolevWeight j) := continuous_weightedSobolevWeight j
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
  refine IntegrableOn.congr_set_ae (hB_int.mono'
    (hw_cont.aestronglyMeasurable.mul
      ((hg₀_meas.mono_measure (Measure.restrict_mono Set.Ioo_subset_Ioc_self le_rfl)).pow 2)) ?_)
    Ioo_ae_eq_Ioc.symm
  rw [ae_restrict_iff' measurableSet_Ioo]
  refine Eventually.of_forall fun t ht ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
    (weightedSobolevWeight_nonneg j (Set.Ioo_subset_Icc_self ht)) (sq_nonneg _))]
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · let g₁_neg : ℝ → ℝ := fun u ↦ -g₁ (-u)
    have hmeas_neg : AEStronglyMeasurable g₁_neg (volume.restrict (Set.Ioc (-1 : ℝ) 1)) := by
      have hmap : Measure.map (Neg.neg : ℝ → ℝ) (volume.restrict (Set.Ioo (-1 : ℝ) 1)) =
          volume.restrict (Set.Ioo (-1 : ℝ) 1) := by
        refine Measure.ext_of_Ioc _ _ fun a b hab ↦ ?_
        rw [Measure.map_apply measurable_neg measurableSet_Ioc,
          Measure.restrict_apply (measurable_neg measurableSet_Ioc),
          Measure.restrict_apply measurableSet_Ioc]
        have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioc a b = Set.Ico (-b) (-a) := by
          ext x; simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_Ico]
          constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
        rw [hpre]
        have heq1 : Set.Ico (-b) (-a) ∩ Set.Ioo (-1 : ℝ) 1 =ᵐ[volume]
            Set.Ioo (max (-b) (-1)) (min (-a) 1) := by
          have hset : Set.Ico (-b) (-a) ∩ Set.Ioo (-1 : ℝ) 1 =
              Set.Ioo (max (-b) (-1)) (min (-a) 1) ∪
                (if -b ∈ Set.Ioo (-1 : ℝ) 1 ∧ -b < -a then {-b} else ∅) := by
            ext x; simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_Ioo, lt_min_iff,
              max_lt_iff, Set.mem_union]
            split_ifs with h
            · simp only [Set.mem_singleton_iff]
              constructor
              · rintro ⟨⟨h1, h2⟩, h3, h4⟩
                rcases eq_or_lt_of_le h1 with rfl | hgt
                · exact Or.inr rfl
                · exact Or.inl ⟨⟨hgt, h3⟩, h2, h4⟩
              · rintro (⟨⟨h1, h2⟩, h3, h4⟩ | rfl)
                · exact ⟨⟨h1.le, h3⟩, h2, h4⟩
                · exact ⟨⟨le_rfl, h.2⟩, h.1.1, h.1.2⟩
            · simp only [Set.mem_empty_iff_false, or_false]
              constructor
              · rintro ⟨⟨h1, h2⟩, h3, h4⟩
                refine ⟨⟨?_, h3⟩, h2, h4⟩
                rcases eq_or_lt_of_le h1 with rfl | hgt
                · exact absurd ⟨⟨h3, h4⟩, h2⟩ h
                · exact hgt
              · rintro ⟨⟨h1, h2⟩, h3, h4⟩
                exact ⟨⟨h1.le, h3⟩, h2, h4⟩
          rw [hset]; split_ifs
          · exact union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.mpr (measure_singleton (-b)))
          · simp
        have heq2 : Set.Ioc a b ∩ Set.Ioo (-1 : ℝ) 1 =ᵐ[volume]
            Set.Ioo (max a (-1)) (min b 1) := by
          have hset : Set.Ioc a b ∩ Set.Ioo (-1 : ℝ) 1 =
              Set.Ioo (max a (-1)) (min b 1) ∪
                (if b ∈ Set.Ioo (-1 : ℝ) 1 ∧ a < b then {b} else ∅) := by
            ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioo, lt_min_iff,
              max_lt_iff, Set.mem_union]
            split_ifs with h
            · simp only [Set.mem_singleton_iff]
              constructor
              · rintro ⟨⟨h1, h2⟩, h3, h4⟩
                rcases eq_or_lt_of_le h2 with rfl | hlt
                · exact Or.inr rfl
                · exact Or.inl ⟨⟨h1, h3⟩, hlt, h4⟩
              · rintro (⟨⟨h1, h2⟩, h3, h4⟩ | rfl)
                · exact ⟨⟨h1, h3.le⟩, h2, h4⟩
                · exact ⟨⟨h.2, le_rfl⟩, h.1.1, h.1.2⟩
            · simp only [Set.mem_empty_iff_false, or_false]
              constructor
              · rintro ⟨⟨h1, h2⟩, h3, h4⟩
                refine ⟨⟨h1, h3⟩, ?_, h4⟩
                rcases eq_or_lt_of_le h2 with rfl | hlt
                · exact absurd ⟨⟨h3, h4⟩, h1⟩ h
                · exact hlt
              · rintro ⟨⟨h1, h2⟩, h3, h4⟩
                exact ⟨⟨h1, h3.le⟩, h2, h4⟩
          rw [hset]; split_ifs
          · exact union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.mpr (measure_singleton b))
          · simp
        rw [measure_congr heq1, measure_congr heq2, Real.volume_Ioo, Real.volume_Ioo]
        congr 1
        have h1 : min (-a) 1 = -max a (-1) := by
          rcases le_total a (-1) with h | h
          · rw [max_eq_right h, min_eq_right (by linarith)]; ring
          · rw [max_eq_left h, min_eq_left (by linarith)]
        have h2 : max (-b) (-1) = -min b 1 := by
          rcases le_total b 1 with h | h
          · rw [min_eq_left h, max_eq_left (by linarith)]
          · rw [min_eq_right h, max_eq_right (by linarith)]
        rw [h1, h2]; ring
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm] at hg₁_meas ⊢
      have hg₁' : AEStronglyMeasurable g₁
          (Measure.map (Neg.neg : ℝ → ℝ) (volume.restrict (Set.Ioo (-1 : ℝ) 1))) := by
        rwa [hmap]
      exact (hg₁'.comp_aemeasurable measurable_neg.aemeasurable).neg
    have hint_neg : IntervalIntegrable (fun u ↦ weightedSobolevWeight (j + 1) u * (g₁_neg u) ^ 2)
        volume (-1) 1 := by
      have h1 := (IntervalIntegrable.iff_comp_neg).mp hg₁_int
      simp only [neg_neg] at h1
      exact h1.symm.congr fun u _ ↦ by
        dsimp [g₁_neg]
        rw [weightedSobolevWeight_eq_one_sub_sq_pow, weightedSobolevWeight_eq_one_sub_sq_pow]; ring
    have hb_neg := hpos_bound hmeas_neg hint_neg (-t) ⟨by linarith [hlt], by linarith [ht.1]⟩
    have hg₀_eq : g₀ t = ∫ u in (0 : ℝ)..(-t), g₁_neg u := by
      have hcomp := intervalIntegral.integral_comp_neg (f := g₁) (a := 0) (b := -t)
      simp only [neg_zero, neg_neg] at hcomp
      dsimp [g₀, g₁_neg]
      rw [intervalIntegral.integral_neg, hcomp, intervalIntegral.integral_symm]
    have hw_eq : weightedSobolevWeight j t = weightedSobolevWeight j (-t) := by
      rw [weightedSobolevWeight_eq_one_sub_sq_pow, weightedSobolevWeight_eq_one_sub_sq_pow]; ring
    have hM_eq : ∫ s in (-1 : ℝ)..1, weightedSobolevWeight (j + 1) s * (g₁_neg s) ^ 2 =
        ∫ s in (-1 : ℝ)..1, weightedSobolevWeight (j + 1) s * (g₁ s) ^ 2 := by
      have h1 := intervalIntegral.integral_comp_neg
        (f := fun s ↦ weightedSobolevWeight (j + 1) s * (g₁ s) ^ 2) (a := -1) (b := 1)
      simp only [neg_neg] at h1
      refine (intervalIntegral.integral_congr fun s _ ↦ ?_).trans h1
      dsimp [g₁_neg]
      rw [weightedSobolevWeight_eq_one_sub_sq_pow, weightedSobolevWeight_eq_one_sub_sq_pow]; ring
    rw [← hw_eq, ← hg₀_eq, hM_eq] at hb_neg
    refine hb_neg.trans ?_
    dsimp [M, B_fun]; split_ifs
    · rw [show 1 - -t = 1 + t by ring]
      have hnn := Real.rpow_nonneg (by linarith [ht.2] : 0 ≤ 1 - t) (-1 / 2 : ℝ)
      have hM_nn : 0 ≤ (∫ s in (-1 : ℝ)..1, weightedSobolevWeight (j + 1) s * (g₁ s) ^ 2) + 1 :=
        hM_pos.le
      nlinarith
    · exact le_rfl
  · simp only [g₀, B_fun, intervalIntegral.integral_same, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero]
    split_ifs <;> positivity
  · refine (hpos_bound hg₁_meas hg₁_int t ⟨hgt, ht.2⟩).trans ?_
    dsimp [M, B_fun]; split_ifs
    · have hnn := Real.rpow_nonneg (by linarith [ht.1] : 0 ≤ 1 + t) (-1 / 2 : ℝ)
      nlinarith
    · exact le_rfl

end

end Papers.arxiv_2506_11529
