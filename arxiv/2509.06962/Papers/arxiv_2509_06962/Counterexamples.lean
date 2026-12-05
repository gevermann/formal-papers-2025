module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Elvin Rada, "Fixed Point Theorems for Kannan and Chatterjea-type Mappings in Probabilistic Cone
Metric Spaces", arXiv:2509.06962, https://arxiv.org/abs/2509.06962v1.
Original paper copyright (c) 2025 Elvin Rada, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2509_06962.FixedPointTheorems

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Counterexamples for Definition 2.3 and Theorems 3.1–3.3 (`arXiv:2509.06962`)

This module establishes compiling counterexamples on canonical `Mathlib` and `PaperLib`
carriers for the discrepancies in Sections 2 and 3.1–3.3 of Elvin Rada, *"Fixed Point Theorems for
Kannan and Chatterjea-type Mappings in Probabilistic Cone Metric Spaces"* (`arXiv:2509.06962`):

1. **Definition 2.3(4) (`F_{x, y}(t) ∈ P` in an arbitrary Banach cone)**:
   `def23_cone_order_incompatibility`: on the standard 2D normal Banach cone
   `P = {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ v 0 ∧ 0 ≤ v 1}` (normal constant `1`), the scalar
   embedding `t ↦ !₂[t, 0]` is not cone-comparable with arbitrary cone vectors such as
   `!₂[0, 1] ∈ P`, and real distribution values do not directly inhabit an arbitrary Banach space
   `E` without an explicit embedding `ι`.
2. **Proof-step constants in Theorems 3.1, 3.2, and 3.3**:
   - `thm31_four_alpha_ge_one`: for `α ∈ [1/4, 1/2)`, `1 ≤ 4 * α`, so `t / (4 * α) ≤ t`.
   - `thm32_eight_alpha_ge_one`: for `α ∈ [1/8, 1/2)`, `1 ≤ 8 * α`, so `t / (8 * α) ≤ t`.
   - `thm33_two_beta_div_one_sub_beta_ge_one`: for `β ∈ [1/3, 1/2)`, `1 ≤ 2 * β / (1 - β)`.
3. **Theorem 3.2 & Theorem 3.3(1)**:
   Constructs `hadzicShiftDistFun : ℕ → ℕ → ℝ → ℝ` via
   `hadzicScaleLoss u = if u ≤ 1 then 1 / u else 1 / (1 + Real.log u)` and
   `F m n t = if t ≤ 0 then 0 else exp (- ∑ j ∈ Ico (min m n) (max m n),
     hadzicScaleLoss (2^j * t))`:
   - `(ℕ, hadzicShiftDistFun, tNormProd)` and `(ℕ, hadzicShiftDistFun, tNormLukasiewicz)` are
     nonempty complete standard probabilistic cone metric spaces (`IsStdProbConeMetric` and
     `IsComplete`).
   - `Nat.succ` is simultaneously a probabilistic Banach contraction (`α = 1/2`), a probabilistic
     Chatterjea contraction (`α = 1/4`), and a probabilistic Zamfirescu contraction, yet admits no
     fixed point — refuting Theorems 3.2 and 3.3 without `IsHTypeTNorm T`
     (`thm32_fails_without_hType`, `thm33_fails_without_hType`).

## Main declarations

- `Papers.arxiv_2509_06962.def23_cone_order_incompatibility`.
- `Papers.arxiv_2509_06962.thm31_four_alpha_ge_one`,
  `Papers.arxiv_2509_06962.thm32_eight_alpha_ge_one`,
  `Papers.arxiv_2509_06962.thm33_two_beta_div_one_sub_beta_ge_one`.
- `Papers.arxiv_2509_06962.hadzicScaleLoss`, `Papers.arxiv_2509_06962.hadzicShiftDistFun`,
  `Papers.arxiv_2509_06962.hadzicShiftDistFun_isStdProbConeMetric_prod`,
  `Papers.arxiv_2509_06962.hadzicShiftDistFun_isStdProbConeMetric_lukasiewicz`,
  `Papers.arxiv_2509_06962.hadzicShiftDistFun_isComplete`,
  `Papers.arxiv_2509_06962.succ_isProbBanachContraction_hadzic`,
  `Papers.arxiv_2509_06962.succ_isProbChatterjeaContraction_hadzic`,
  `Papers.arxiv_2509_06962.succ_isProbZamfirescuContraction_hadzic`,
  `Papers.arxiv_2509_06962.succ_no_fixedPt`,
  `Papers.arxiv_2509_06962.thm32_fails_without_hType`,
  `Papers.arxiv_2509_06962.thm33_fails_without_hType`.

## Source correspondence

- `arXiv:2509.06962` (main compiled TeX source):
  - Section 2, Definition 2.3(4) (line 142):
    `Papers.arxiv_2509_06962.def23_cone_order_incompatibility`.
  - Section 3.1, Theorem 3.1 proof (lines 225–227):
    `Papers.arxiv_2509_06962.thm31_four_alpha_ge_one`.
  - Section 3.2, Theorem 3.2 (`\label{thm:chatterjea-pcm}`, lines 238–270):
    `Papers.arxiv_2509_06962.hadzicShiftDistFun_isStdProbConeMetric_prod`,
    `Papers.arxiv_2509_06962.hadzicShiftDistFun_isComplete`,
    `Papers.arxiv_2509_06962.succ_isProbChatterjeaContraction_hadzic`,
    `Papers.arxiv_2509_06962.succ_no_fixedPt`,
    `Papers.arxiv_2509_06962.thm32_fails_without_hType`,
    `Papers.arxiv_2509_06962.thm32_eight_alpha_ge_one`.
  - Section 3.3, Theorem 3.3 (`\label{thm:zamfirescu-pcm}`, lines 274–296):
    `Papers.arxiv_2509_06962.succ_isProbBanachContraction_hadzic`,
    `Papers.arxiv_2509_06962.succ_isProbZamfirescuContraction_hadzic`,
    `Papers.arxiv_2509_06962.thm33_fails_without_hType`,
    `Papers.arxiv_2509_06962.thm33_two_beta_div_one_sub_beta_ge_one`.

## Formalization notes

See `Papers/arxiv_2509_06962/README.md` (`## Formalization Notes`) for full mathematical
exposition of each discrepancy.
-/

public section

namespace Papers.arxiv_2509_06962

open PaperLib.ConeMetric Filter PaperLib.ProbabilisticMetric Set
open scoped ENNReal NNReal Topology

section DefinitionAndConstants

/-- The positive quadrant cone in `EuclideanSpace ℝ (Fin 2)` satisfies `IsCone` and `IsNormalCone`
(with normal constant `1`), yet the standard scalar probability embedding `t ↦ !₂[t, 0]` is not
cone-comparable with arbitrary positive-cone vectors such as `!₂[0, 1]`. -/
theorem def23_cone_order_incompatibility :
    let E := EuclideanSpace ℝ (Fin 2)
    let P : Set E := {v | 0 ≤ v 0 ∧ 0 ≤ v 1}
    let ι : ℝ → E := fun t ↦ !₂[t, 0]
    let e₂ : E := !₂[0, 1]
    IsCone P ∧ IsNormalCone P ∧ e₂ ∈ P ∧
      (∀ t : ℝ, 0 < t → ¬ coneLe P (ι t) e₂ ∧ ¬ coneLe P e₂ (ι t)) := by
  intro E P ι e₂
  have hclosed : IsClosed P :=
    (isClosed_le continuous_const ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0))).inter
      (isClosed_le continuous_const ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1)))
  have he₂_mem : e₂ ∈ P := by
    change 0 ≤ (!₂[(0 : ℝ), 1] : E) 0 ∧ 0 ≤ (!₂[(0 : ℝ), 1] : E) 1
    norm_num
  have hne0 : P ≠ {(0 : E)} := by
    intro h
    have hmem : e₂ ∈ ({(0 : E)} : Set E) := h ▸ he₂_mem
    have h0 := congrArg (fun v : E ↦ v 1) (Set.mem_singleton_iff.mp hmem)
    norm_num [e₂] at h0
  have hnormal : IsNormalCone P := by
    refine isNormalCone_iff.mpr ⟨1, isNormalConeWith_iff.mpr ⟨zero_lt_one, fun x y hx hxy ↦ ?_⟩⟩
    have hx' : x ∈ P := coneLe_zero_left.mp hx
    have hxy' : y - x ∈ P := coneLe_iff.mp hxy
    have hxy0 : 0 ≤ y 0 - x 0 := hxy'.1
    have hxy1 : 0 ≤ y 1 - x 1 := hxy'.2
    rw [one_mul, EuclideanSpace.norm_eq x, EuclideanSpace.norm_eq y]
    refine Real.sqrt_le_sqrt ?_
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    nlinarith [hx'.1, hx'.2, hxy0, hxy1]
  refine ⟨⟨hclosed, ⟨e₂, he₂_mem⟩, hne0, ?_, ?_⟩, hnormal, he₂_mem, ?_⟩
  · intro a b ha hb x hx y hy
    refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
      add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)⟩
  · intro x hx hnx
    have hnx0 : 0 ≤ -x 0 := hnx.1
    have hnx1 : 0 ≤ -x 1 := hnx.2
    ext i
    fin_cases i
    · change x 0 = 0
      linarith [hx.1]
    · change x 1 = 0
      linarith [hx.2]
  · intro t ht
    refine ⟨?_, ?_⟩
    · intro hle
      have h0 : 0 ≤ (e₂ - ι t) 0 := (coneLe_iff.mp hle).1
      change 0 ≤ (e₂ 0) - (ι t 0) at h0
      norm_num [ι, e₂] at h0
      linarith
    · intro hle
      have h1 : 0 ≤ (ι t - e₂) 1 := (coneLe_iff.mp hle).2
      change 0 ≤ (ι t 1) - (e₂ 1) at h1
      norm_num [ι, e₂] at h1

/-- Proof-step constant discrepancy in Theorem 3.1 (line 227): for `α ∈ [1/4, 1/2)`, we have
`1 ≤ 4 * α`, so `t / (4 * α) ≤ t`. -/
theorem thm31_four_alpha_ge_one :
    ∀ α : ℝ, 1 / 4 ≤ α → α < 1 / 2 → 1 ≤ 4 * α ∧ ∀ t : ℝ, 0 < t → t / (4 * α) ≤ t := by
  intro α h1 _
  refine ⟨by linarith, fun t ht ↦ ?_⟩
  exact div_le_self ht.le (by linarith)

/-- Proof-step constant discrepancy in Theorem 3.2 (line 267): for `α ∈ [1/8, 1/2)`, we have
`1 ≤ 8 * α`, so `t / (8 * α) ≤ t`. -/
theorem thm32_eight_alpha_ge_one :
    ∀ α : ℝ, 1 / 8 ≤ α → α < 1 / 2 → 1 ≤ 8 * α ∧ ∀ t : ℝ, 0 < t → t / (8 * α) ≤ t := by
  intro α h1 _
  refine ⟨by linarith, fun t ht ↦ ?_⟩
  exact div_le_self ht.le (by linarith)

/-- Proof-step constant discrepancy in Theorem 3.3 (line 295): for `β ∈ [1/3, 1/2)`,
`1 ≤ 2 * β / (1 - β)`, so `max {α, 2β/(1-β), 2γ/(1-γ)} < 1` fails. -/
theorem thm33_two_beta_div_one_sub_beta_ge_one :
    ∀ β : ℝ, 1 / 3 ≤ β → β < 1 / 2 → 1 ≤ 2 * β / (1 - β) := by
  intro β h1 _
  have hpos : 0 < 1 - β := by linarith
  rw [le_div_iff₀ hpos]
  linarith

end DefinitionAndConstants

section ChatterjeaCounterexample

/-- Positive antitone loss function `hadzicScaleLoss u = if u ≤ 1 then 1 / u else 1 / (1 + log u)`
on `(0, ∞)`, satisfying `hadzicScaleLoss u → 0` as `u → ∞`, `hadzicScaleLoss u → ∞` as `u → 0⁺`,
and `∑_{j} hadzicScaleLoss (2^j / 2) = +∞`. -/
@[expose] noncomputable def hadzicScaleLoss (u : ℝ) : ℝ :=
  if u ≤ 1 then 1 / u else 1 / (1 + Real.log u)

lemma hadzicScaleLoss_def (u : ℝ) :
    hadzicScaleLoss u = if u ≤ 1 then 1 / u else 1 / (1 + Real.log u) := rfl

lemma hadzicScaleLoss_pos {u : ℝ} (hu : 0 < u) : 0 < hadzicScaleLoss u := by
  rw [hadzicScaleLoss_def]
  split_ifs with h
  · positivity
  · have hlog : 0 < Real.log u := Real.log_pos (not_le.mp h)
    positivity

lemma hadzicScaleLoss_anti {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    hadzicScaleLoss v ≤ hadzicScaleLoss u := by
  rw [hadzicScaleLoss_def, hadzicScaleLoss_def]
  split_ifs with hv1 hu1 hu1
  · exact one_div_le_one_div_of_le hu huv
  · exact absurd (huv.trans hv1) hu1
  · have hv_gt : 1 < v := not_le.mp hv1
    have hlog : 0 < Real.log v := Real.log_pos hv_gt
    have h1 : 1 / (1 + Real.log v) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have h2 : 1 ≤ 1 / u := one_le_one_div hu hu1
    exact h1.trans h2
  · have hu_gt : 1 < u := not_le.mp hu1
    have hlog_pos : 0 < 1 + Real.log u := by linarith [Real.log_pos hu_gt]
    exact one_div_le_one_div_of_le hlog_pos (by linarith [Real.log_le_log hu huv])

lemma continuousWithinAt_hadzicScaleLoss {u : ℝ} (hu : 0 < u) :
    ContinuousWithinAt hadzicScaleLoss (Set.Iic u) u := by
  have hfun : hadzicScaleLoss = fun x : ℝ ↦ if x ≤ 1 then 1 / x else 1 / (1 + Real.log x) :=
    funext hadzicScaleLoss_def
  rw [hfun]
  rcases lt_trichotomy u 1 with hlt | rfl | hgt
  · have hux : (if u ≤ 1 then 1 / u else 1 / (1 + Real.log u)) = 1 / u :=
      ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h
    exact (continuousAt_const.div continuousAt_id hu.ne').continuousWithinAt.congr
      (fun x hx ↦ ite_eq_left_iff.mpr fun h ↦ absurd ((Set.mem_Iic.mp hx).trans hlt.le) h) hux
  · refine Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ?_
    refine ⟨min (1 / 2) (ε / (1 + ε)), lt_min (by norm_num) (div_pos hε (by linarith)),
      fun x hx hdist ↦ ?_⟩
    have hx1 : x ≤ 1 := Set.mem_Iic.mp hx
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx1), neg_sub] at hdist
    have hx_gt : 1 / 2 < x := by linarith [min_le_left (1 / 2 : ℝ) (ε / (1 + ε))]
    have hlt_eps : 1 - x < ε / (1 + ε) :=
      hdist.trans_le (min_le_right (1 / 2 : ℝ) (ε / (1 + ε)))
    have hx_pos : 0 < x := by linarith
    have h1x : 1 / (1 + ε) < x := by
      have hpos : 0 < 1 + ε := by linarith
      rw [lt_div_iff₀ hpos] at hlt_eps
      rw [div_lt_iff₀ hpos]
      linarith
    simp only [le_refl, ↓reduceIte, div_one, hx1]
    have hge1 : 1 ≤ 1 / x := one_le_one_div hx_pos hx1
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge1), sub_lt_iff_lt_add']
    calc
      1 / x < 1 / (1 / (1 + ε)) := one_div_lt_one_div_of_lt (by positivity) h1x
      _ = 1 + ε := one_div_one_div (1 + ε)
  · have hmem : Set.Ioi (1 : ℝ) ∈ 𝓝[Set.Iic u] u := nhdsWithin_le_nhds (Ioi_mem_nhds hgt)
    have hux : (if u ≤ 1 then 1 / u else 1 / (1 + Real.log u)) = 1 / (1 + Real.log u) :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hgt.not_ge
    refine ((continuousAt_const.div (continuousAt_const.add (Real.continuousAt_log hu.ne'))
      (by
        rw [Pi.add_apply]
        linarith [Real.log_pos hgt])).continuousWithinAt).congr_of_eventuallyEq ?_ hux
    filter_upwards [hmem] with x hx
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (Set.mem_Ioi.mp hx))

lemma tendsto_hadzicScaleLoss_atTop : Tendsto hadzicScaleLoss atTop (𝓝 0) := by
  have hlog1 : Tendsto (fun u : ℝ ↦ 1 + Real.log u) atTop atTop :=
    (Real.tendsto_log_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))).congr
      fun u ↦ add_comm _ _
  have hlim : Tendsto (fun u : ℝ ↦ 1 / (1 + Real.log u)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog1
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu
  rw [hadzicScaleLoss_def, ite_eq_right_iff.mpr fun h ↦ absurd h hu.not_ge]

lemma tendsto_hadzicScaleLoss_nhdsGT_zero : Tendsto hadzicScaleLoss (𝓝[>] 0) atTop := by
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ tendsto_inv_nhdsGT_zero
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one), self_mem_nhdsWithin]
    with u hu1 _
  rw [hadzicScaleLoss_def, ite_eq_left_iff.mpr fun h ↦ absurd (Set.mem_Iio.mp hu1).le h, one_div]

lemma one_div_succ_le_hadzicScaleLoss_half (j : ℕ) :
    1 / ((j : ℝ) + 1) ≤ hadzicScaleLoss ((2 : ℝ) ^ j * (1 / 2)) := by
  rw [hadzicScaleLoss_def]
  rcases eq_or_ne j 0 with rfl | hj
  · norm_num
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    have hpow : (2 : ℝ) ^ (k + 1) * (1 / 2) = (2 : ℝ) ^ k := by
      rw [pow_succ]
      ring
    rw [hpow]
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
    · norm_num
    · have hgt1 : 1 < (2 : ℝ) ^ k := one_lt_pow₀ (by norm_num) hk.ne'
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt1.not_ge]
      have hlog : Real.log ((2 : ℝ) ^ k) ≤ k := by
        rw [Real.log_pow]
        have hlt1 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
        nlinarith [show (0 : ℝ) ≤ k by positivity]
      refine one_div_le_one_div_of_le (by linarith [Real.log_pos hgt1]) ?_
      push_cast
      linarith

private lemma continuousWithinAt_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {x : ℝ} {t : Set ℝ} (hf : ∀ i ∈ s, ContinuousWithinAt (f i) t x) :
    ContinuousWithinAt (fun y ↦ ∑ i ∈ s, f i y) t x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousWithinAt_const
  | @insert a s ha ih =>
    have hfun : (fun y ↦ ∑ i ∈ insert a s, f i y) = fun y ↦ f a y + ∑ i ∈ s, f i y := by
      ext y; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_sum_zero {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun y ↦ ∑ i ∈ s, f i y) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfun : (fun y ↦ ∑ i ∈ insert a s, f i y) = fun y ↦ f a y + ∑ i ∈ s, f i y := by
      ext y; exact Finset.sum_insert ha
    rw [hfun, ← zero_add (0 : ℝ)]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_harmonic_range_atTop :
    Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 1)) atTop atTop := by
  have hdyad : ∀ m : ℕ, (m : ℝ) / 2 ≤
      ∑ j ∈ Finset.range (2 ^ m), (1 : ℝ) / ((j : ℝ) + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hle : (2 ^ m : ℕ) ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m)
      have hsplit : ∑ j ∈ Finset.range (2 ^ (m + 1)), (1 : ℝ) / ((j : ℝ) + 1) =
          (∑ j ∈ Finset.range (2 ^ m), (1 : ℝ) / ((j : ℝ) + 1)) +
            ∑ j ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1)), (1 : ℝ) / ((j : ℝ) + 1) :=
        (Finset.sum_range_add_sum_Ico (fun j : ℕ ↦ (1 : ℝ) / ((j : ℝ) + 1)) hle).symm
      have hblock : (1 / 2 : ℝ) ≤
          ∑ j ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1)), (1 : ℝ) / ((j : ℝ) + 1) := by
        have hterm : ∀ j ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1)),
            (1 : ℝ) / ((2 : ℝ) ^ (m + 1)) ≤ (1 : ℝ) / ((j : ℝ) + 1) := fun j hj ↦ by
          have hj_lt : j < 2 ^ (m + 1) := (Finset.mem_Ico.mp hj).2
          have hj_le : (j : ℝ) + 1 ≤ (2 : ℝ) ^ (m + 1) := by exact_mod_cast hj_lt
          exact one_div_le_one_div_of_le (by positivity) hj_le
        have hcard : (Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1))).card = 2 ^ m := by
          rw [Nat.card_Ico, pow_succ]
          omega
        have hhalf : (1 / 2 : ℝ) = (2 ^ m : ℝ) * ((1 : ℝ) / ((2 : ℝ) ^ (m + 1))) := by
          rw [pow_succ]
          field_simp
        calc
          (1 / 2 : ℝ) = (2 ^ m : ℝ) * ((1 : ℝ) / ((2 : ℝ) ^ (m + 1))) := hhalf
          _ = ∑ _j ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1)), (1 : ℝ) / ((2 : ℝ) ^ (m + 1)) := by
                rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          _ ≤ ∑ j ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1)), (1 : ℝ) / ((j : ℝ) + 1) :=
                Finset.sum_le_sum hterm
      rw [hsplit]
      push_cast
      linarith
  refine Filter.tendsto_atTop.mpr fun B ↦ ?_
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * max B 0)
  refine Filter.eventually_atTop.mpr ⟨2 ^ M, fun k hk ↦ ?_⟩
  have hmono : ∑ j ∈ Finset.range (2 ^ M), (1 : ℝ) / ((j : ℝ) + 1) ≤
      ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) fun _ _ _ ↦ by positivity
  have hB : B ≤ (M : ℝ) / 2 := by
    have hmax : B ≤ max B 0 := le_max_left B 0
    linarith
  exact hB.trans ((hdyad M).trans hmono)

/-- Nonnegative Menger distance function on `ℕ` built from `hadzicScaleLoss` and `tNormProd`:
for `t ≤ 0`, `0`; for `t > 0`, `exp (- ∑ j ∈ Ico (min m n) (max m n), hadzicScaleLoss (2^j * t))`.
Notice that `(ℕ, hadzicShiftDistFun, tNormProd)` is a complete Menger space in which `Nat.succ`
is simultaneously a probabilistic Banach contraction (`α = 1/2`), a probabilistic Chatterjea
contraction (`α = 1/4`), and a probabilistic Zamfirescu contraction, yet has no fixed point. -/
@[expose] noncomputable def hadzicShiftDistFun (m n : ℕ) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else Real.exp (- ∑ j ∈ Finset.Ico (min m n) (max m n), hadzicScaleLoss ((2 : ℝ) ^ j * t))

lemma hadzicShiftDistFun_def (m n : ℕ) (t : ℝ) :
    hadzicShiftDistFun m n t =
      if t ≤ 0 then 0
      else Real.exp
        (- ∑ j ∈ Finset.Ico (min m n) (max m n), hadzicScaleLoss ((2 : ℝ) ^ j * t)) := rfl

@[simp]
lemma hadzicShiftDistFun_nonpos {m n : ℕ} {t : ℝ} (ht : t ≤ 0) :
    hadzicShiftDistFun m n t = 0 := by
  simp [hadzicShiftDistFun_def, ht]

lemma hadzicShiftDistFun_pos {m n : ℕ} {t : ℝ} (ht : 0 < t) :
    hadzicShiftDistFun m n t =
      Real.exp (- ∑ j ∈ Finset.Ico (min m n) (max m n), hadzicScaleLoss ((2 : ℝ) ^ j * t)) := by
  simp [hadzicShiftDistFun_def, ht.not_ge]

lemma hadzicShiftDistFun_self {m : ℕ} {t : ℝ} (ht : 0 < t) :
    hadzicShiftDistFun m m t = 1 := by
  simp [hadzicShiftDistFun_pos ht]

private lemma isDistFun_hadzicShiftDistFun (m n : ℕ) : IsDistFun (hadzicShiftDistFun m n) := by
  by_cases hmn : m = n
  · subst hmn
    have heq : hadzicShiftDistFun m m = unitStepDist 0 := by
      ext t
      by_cases ht : t ≤ 0
      · simp [unitStepDist_apply, ht]
      · simp [hadzicShiftDistFun_def, unitStepDist_apply, ht, lt_of_not_ge ht]
    rw [heq]
    exact isDistFun_unitStepDist 0
  · let S : ℝ → ℝ := fun t ↦
      ∑ j ∈ Finset.Ico (min m n) (max m n), hadzicScaleLoss ((2 : ℝ) ^ j * t)
    have hS_pos : ∀ {t : ℝ}, 0 < t → 0 < S t := fun {t} ht ↦ by
      have hne : (Finset.Ico (min m n) (max m n)).Nonempty := by
        refine ⟨min m n, Finset.mem_Ico.mpr ⟨le_rfl, ?_⟩⟩
        omega
      refine Finset.sum_pos (fun j _ ↦ hadzicScaleLoss_pos (by positivity)) hne
    have hS_anti : ∀ {x y : ℝ}, 0 < x → x ≤ y → S y ≤ S x := fun hx hxy ↦
      Finset.sum_le_sum fun j _ ↦ hadzicScaleLoss_anti (by positivity) (by gcongr)
    refine isDistFun_iff.mpr ⟨fun x y hxy ↦ ?_, fun t ↦ ?_, ?_, ?_⟩
    · rw [hadzicShiftDistFun_def, hadzicShiftDistFun_def]
      split_ifs with hx hy hy
      · exact le_rfl
      · positivity
      · linarith
      · exact Real.exp_le_exp.mpr (neg_le_neg (hS_anti (not_le.mp hx) hxy))
    · rcases le_or_gt t 0 with ht0 | ht0
      · refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_
          (hadzicShiftDistFun_nonpos ht0)
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact hadzicShiftDistFun_nonpos ((Set.mem_Iic.mp hy).trans ht0)
      · have hS_cont : ContinuousWithinAt S (Set.Iic t) t :=
          continuousWithinAt_sum _ _ fun j _ ↦
            (continuousWithinAt_hadzicScaleLoss (by positivity)).comp
              (continuousWithinAt_id.const_mul _)
              (fun y hy ↦ Set.mem_Iic.mpr
                (mul_le_mul_of_nonneg_left (Set.mem_Iic.mp hy) (by positivity)))
        have hexp_cont : ContinuousWithinAt (fun y ↦ Real.exp (-S y)) (Set.Iic t) t :=
          (Real.continuous_exp.tendsto (-S t)).comp hS_cont.neg
        refine hexp_cont.congr_of_eventuallyEq ?_ (hadzicShiftDistFun_pos ht0)
        have hmem : Set.Ioi (0 : ℝ) ∈ 𝓝[Set.Iic t] t := nhdsWithin_le_nhds (Ioi_mem_nhds ht0)
        filter_upwards [hmem] with y hy
        exact hadzicShiftDistFun_pos (Set.mem_Ioi.mp hy)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_le_atBot (0 : ℝ)] with y hy
      exact (hadzicShiftDistFun_nonpos hy).symm
    · have hS_lim : Tendsto S atTop (𝓝 0) :=
        tendsto_sum_zero _ _ fun j _ ↦
          tendsto_hadzicScaleLoss_atTop.comp (Tendsto.const_mul_atTop (by positivity) tendsto_id)
      have hexp : Tendsto (fun y ↦ Real.exp (- S y)) atTop (𝓝 1) := by
        have h0 : Real.exp (-0 : ℝ) = 1 := by simp
        rw [← h0]
        exact (Real.continuous_exp.tendsto (-0 : ℝ)).comp hS_lim.neg
      refine hexp.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      exact (hadzicShiftDistFun_pos hy).symm

/-- `(ℕ, hadzicShiftDistFun, tNormProd)` is a standard probabilistic cone metric space (a
Menger space with the continuous product `t`-norm `tNormProd`). -/
theorem hadzicShiftDistFun_isStdProbConeMetric_prod :
    IsStdProbConeMetric hadzicShiftDistFun tNormProd := by
  refine isStdProbConeMetric_iff_isMengerSpace.mpr ⟨isContinuousTNorm_tNormProd,
    isMengerSpace_iff.mpr ⟨isTNorm_tNormProd, isDistFun_hadzicShiftDistFun, fun m n ↦ ?_,
      fun m n ↦ ?_, fun m p n t s ht hs ↦ ?_⟩⟩
  · constructor
    · intro h
      by_contra hne
      have h1 := h 1 zero_lt_one
      rw [hadzicShiftDistFun_pos zero_lt_one] at h1
      have hne_ico : (Finset.Ico (min m n) (max m n)).Nonempty :=
        ⟨min m n, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
      have hpos : 0 < ∑ j ∈ Finset.Ico (min m n) (max m n), hadzicScaleLoss ((2 : ℝ) ^ j * 1) :=
        Finset.sum_pos (fun j _ ↦ hadzicScaleLoss_pos (by positivity)) hne_ico
      have hlt : Real.exp
          (- ∑ j ∈ Finset.Ico (min m n) (max m n), hadzicScaleLoss ((2 : ℝ) ^ j * 1)) < 1 :=
        Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpos)
      linarith
    · rintro rfl t ht
      exact hadzicShiftDistFun_self ht
  · ext t
    rw [hadzicShiftDistFun_def, hadzicShiftDistFun_def]
    simp only [min_comm, max_comm]
  · rw [tNormProd_apply, hadzicShiftDistFun_pos ht, hadzicShiftDistFun_pos hs,
      hadzicShiftDistFun_pos (add_pos ht hs), ← Real.exp_add, Real.exp_le_exp, ← neg_add,
      neg_le_neg_iff]
    let A := Finset.Ico (min m p) (max m p)
    let B := Finset.Ico (min p n) (max p n)
    let C := Finset.Ico (min m n) (max m n)
    have hsub : C ⊆ A ∪ B := fun j hj ↦ by
      simp only [Finset.mem_union, Finset.mem_Ico, C, A, B] at hj ⊢
      omega
    have hdisj : Disjoint (C \ A) (C ∩ A) :=
      Finset.sdiff_disjoint.mono_right Finset.inter_subset_right
    have hunion : (C \ A) ∪ (C ∩ A) = C := Finset.sdiff_union_inter C A
    have hsubA : C ∩ A ⊆ A := Finset.inter_subset_right
    have hsubB : C \ A ⊆ B := fun j hj ↦ by
      rw [Finset.mem_sdiff] at hj
      have hjAB := hsub hj.1
      rcases Finset.mem_union.mp hjAB with hA | hB
      · exact absurd hA hj.2
      · exact hB
    have hsum1 : ∑ j ∈ C ∩ A, hadzicScaleLoss ((2 : ℝ) ^ j * (t + s)) ≤
        ∑ j ∈ A, hadzicScaleLoss ((2 : ℝ) ^ j * t) :=
      calc
        ∑ j ∈ C ∩ A, hadzicScaleLoss ((2 : ℝ) ^ j * (t + s))
            ≤ ∑ j ∈ C ∩ A, hadzicScaleLoss ((2 : ℝ) ^ j * t) :=
              Finset.sum_le_sum fun j _ ↦ hadzicScaleLoss_anti (by positivity)
                (by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) j])
        _ ≤ ∑ j ∈ A, hadzicScaleLoss ((2 : ℝ) ^ j * t) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsubA
                fun j _ _ ↦ (hadzicScaleLoss_pos (by positivity)).le
    have hsum2 : ∑ j ∈ C \ A, hadzicScaleLoss ((2 : ℝ) ^ j * (t + s)) ≤
        ∑ j ∈ B, hadzicScaleLoss ((2 : ℝ) ^ j * s) :=
      calc
        ∑ j ∈ C \ A, hadzicScaleLoss ((2 : ℝ) ^ j * (t + s))
            ≤ ∑ j ∈ C \ A, hadzicScaleLoss ((2 : ℝ) ^ j * s) :=
              Finset.sum_le_sum fun j _ ↦ hadzicScaleLoss_anti (by positivity)
                (by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) j])
        _ ≤ ∑ j ∈ B, hadzicScaleLoss ((2 : ℝ) ^ j * s) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsubB
                fun j _ _ ↦ (hadzicScaleLoss_pos (by positivity)).le
    calc
      ∑ j ∈ C, hadzicScaleLoss ((2 : ℝ) ^ j * (t + s))
          = ∑ j ∈ (C \ A) ∪ (C ∩ A), hadzicScaleLoss ((2 : ℝ) ^ j * (t + s)) := by rw [hunion]
      _ = ∑ j ∈ C \ A, hadzicScaleLoss ((2 : ℝ) ^ j * (t + s)) +
            ∑ j ∈ C ∩ A, hadzicScaleLoss ((2 : ℝ) ^ j * (t + s)) := Finset.sum_union hdisj
      _ ≤ ∑ j ∈ B, hadzicScaleLoss ((2 : ℝ) ^ j * s) +
            ∑ j ∈ A, hadzicScaleLoss ((2 : ℝ) ^ j * t) := add_le_add hsum2 hsum1
      _ = ∑ j ∈ A, hadzicScaleLoss ((2 : ℝ) ^ j * t) +
            ∑ j ∈ B, hadzicScaleLoss ((2 : ℝ) ^ j * s) := add_comm _ _

/-- `(ℕ, hadzicShiftDistFun, tNormLukasiewicz)` is likewise a standard probabilistic cone metric
space. -/
theorem hadzicShiftDistFun_isStdProbConeMetric_lukasiewicz :
    IsStdProbConeMetric hadzicShiftDistFun tNormLukasiewicz := by
  have hM := hadzicShiftDistFun_isStdProbConeMetric_prod.isMengerSpace
  refine isStdProbConeMetric_iff_isMengerSpace.mpr ⟨isContinuousTNorm_tNormLukasiewicz,
    isMengerSpace_iff.mpr ⟨isTNorm_tNormLukasiewicz, hM.isDistFun, hM.eq_iff, hM.symm,
      fun m p n t s ht hs ↦ ?_⟩⟩
  have htri := hM.triangle m p n ht hs
  rw [tNormProd_apply] at htri
  rw [tNormLukasiewicz_apply]
  have ha := (hM.isDistFun m p).mem_Icc t
  have hb := (hM.isDistFun p n).mem_Icc s
  have hsub : max (hadzicShiftDistFun m p t + hadzicShiftDistFun p n s - 1) 0 ≤
      hadzicShiftDistFun m p t * hadzicShiftDistFun p n s :=
    max_le (by nlinarith [ha.2, hb.2]) (mul_nonneg ha.1 hb.1)
  exact hsub.trans htri

/-- Every Cauchy sequence in `(ℕ, hadzicShiftDistFun)` is bounded above and therefore eventually
constant; hence `(ℕ, hadzicShiftDistFun)` is complete (`IsComplete`). -/
theorem hadzicShiftDistFun_isComplete : IsComplete hadzicShiftDistFun := by
  intro u hu
  have hu_bdd : ∃ K : ℕ, ∀ n : ℕ, u n ≤ K := by
    by_contra! h_unbdd
    obtain ⟨N, hN⟩ := hu (1 / 2) (by norm_num)
    have hdiv_tail : Tendsto
        (fun k : ℕ ↦ ∑ j ∈ Finset.Ico (u N) k, hadzicScaleLoss ((2 : ℝ) ^ j * (1 / 2)))
        atTop atTop := by
      have hge : ∀ k : ℕ, (∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 1)) -
          (∑ j ∈ Finset.range (u N), (1 : ℝ) / ((j : ℝ) + 1)) ≤
          ∑ j ∈ Finset.Ico (u N) k, hadzicScaleLoss ((2 : ℝ) ^ j * (1 / 2)) := fun k ↦ by
        rcases le_or_gt (u N) k with hle | hlt
        · have hsub : ∑ j ∈ Finset.Ico (u N) k, (1 : ℝ) / ((j : ℝ) + 1) =
              (∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 1)) -
                ∑ j ∈ Finset.range (u N), (1 : ℝ) / ((j : ℝ) + 1) := by
            have hadd := Finset.sum_range_add_sum_Ico (fun j : ℕ ↦ (1 : ℝ) / ((j : ℝ) + 1)) hle
            linarith
          rw [← hsub]
          exact Finset.sum_le_sum fun j _ ↦ one_div_succ_le_hadzicScaleLoss_half j
        · have hempty : Finset.Ico (u N) k = ∅ := Finset.Ico_eq_empty_of_le hlt.le
          rw [hempty, Finset.sum_empty]
          have hle_sum : ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 1) ≤
              ∑ j ∈ Finset.range (u N), (1 : ℝ) / ((j : ℝ) + 1) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hlt.le) fun _ _ _ ↦ by
              positivity
          linarith
      exact tendsto_atTop_mono hge (tendsto_harmonic_range_atTop.atTop_add tendsto_const_nhds)
    obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp ((Filter.tendsto_atTop.mp hdiv_tail) 1)
    let M : ℕ := Finset.sup (Finset.range (N + 1)) u
    obtain ⟨n, hn_gt⟩ := h_unbdd (max M B)
    have hn_ge_N : N ≤ n := by
      by_contra hlt
      have hleM : u n ≤ M := Finset.le_sup (Finset.mem_range.mpr (by omega))
      exact absurd hn_gt (not_lt.mpr (hleM.trans (le_max_left M B)))
    have hn_gtB : B ≤ u n := (le_max_right M B).trans hn_gt.le
    have huN_le_M : u N ≤ M := Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_self N))
    have huN_lt : u N < u n := lt_of_le_of_lt (huN_le_M.trans (le_max_left M B)) hn_gt
    have hsum1 : 1 ≤ ∑ j ∈ Finset.Ico (min (u n) (u N)) (max (u n) (u N)),
        hadzicScaleLoss ((2 : ℝ) ^ j * (1 / 2)) := by
      rw [min_eq_right huN_lt.le, max_eq_left huN_lt.le]
      exact hB (u n) hn_gtB
    have hdist_le : hadzicShiftDistFun (u n) (u N) (1 / 2) ≤ 1 / 2 := by
      rw [hadzicShiftDistFun_pos (by norm_num)]
      have hexp : Real.exp (- ∑ j ∈ Finset.Ico (min (u n) (u N)) (max (u n) (u N)),
          hadzicScaleLoss ((2 : ℝ) ^ j * (1 / 2))) ≤ Real.exp (-1) :=
        Real.exp_le_exp.mpr (neg_le_neg hsum1)
      exact hexp.trans Real.exp_neg_one_lt_half.le
    have hgt := hN n hn_ge_N N le_rfl
    linarith
  obtain ⟨K, hK⟩ := hu_bdd
  let c : ℝ := Real.exp (- hadzicScaleLoss ((2 : ℝ) ^ K * (1 / 2)))
  have hc_lt : c < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (hadzicScaleLoss_pos (by positivity)))
  let δ : ℝ := min (1 / 2) (1 - c)
  have hδ : 0 < δ := lt_min (by norm_num) (sub_pos.mpr hc_lt)
  obtain ⟨N, hN⟩ := hu δ hδ
  refine ⟨u N, fun ε hε ↦ ⟨N, fun n hn ↦ ?_⟩⟩
  have h_eq : u n = u N := by
    by_contra hne
    have hgt := hN n hn N le_rfl
    have hmin_le : min (u n) (u N) ≤ K := min_le_of_left_le (hK n)
    have hmem_min : min (u n) (u N) ∈ Finset.Ico (min (u n) (u N)) (max (u n) (u N)) :=
      Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    have hloss_ge : hadzicScaleLoss ((2 : ℝ) ^ K * (1 / 2)) ≤
        ∑ j ∈ Finset.Ico (min (u n) (u N)) (max (u n) (u N)),
          hadzicScaleLoss ((2 : ℝ) ^ j * δ) := by
      have hterm := Finset.single_le_sum
        (fun j _ ↦ (hadzicScaleLoss_pos (by positivity : 0 < (2 : ℝ) ^ j * δ)).le) hmem_min
      have harg : (2 : ℝ) ^ (min (u n) (u N)) * δ ≤ (2 : ℝ) ^ K * (1 / 2) :=
        mul_le_mul (pow_le_pow_right₀ (by norm_num) hmin_le) (min_le_left _ _) hδ.le (by positivity)
      exact (hadzicScaleLoss_anti (by positivity) harg).trans hterm
    have hle_c : hadzicShiftDistFun (u n) (u N) δ ≤ c := by
      rw [hadzicShiftDistFun_pos hδ]
      exact Real.exp_le_exp.mpr (neg_le_neg hloss_ge)
    linarith [min_le_right (1 / 2 : ℝ) (1 - c)]
  rw [h_eq, hadzicShiftDistFun_self hε]
  linarith

/-- `Nat.succ : ℕ → ℕ` is a probabilistic Banach contraction with parameter `α = 1 / 2` on
`(ℕ, hadzicShiftDistFun)`. -/
theorem succ_isProbBanachContraction_hadzic :
    IsProbBanachContraction hadzicShiftDistFun (1 / 2) Nat.succ := by
  refine isProbBanachContraction_iff.mpr ⟨by norm_num, by norm_num, fun m n t ht ↦ ?_⟩
  have ht2 : 0 < t / (1 / 2) := by linarith
  rw [hadzicShiftDistFun_pos ht2, hadzicShiftDistFun_pos ht, Real.exp_le_exp, neg_le_neg_iff]
  have hIco : Finset.Ico (min (m + 1) (n + 1)) (max (m + 1) (n + 1)) =
      (Finset.Ico (min m n) (max m n)).image Nat.succ := by
    have hmin : min (m + 1) (n + 1) = min m n + 1 := by omega
    have hmax : max (m + 1) (n + 1) = max m n + 1 := by omega
    rw [hmin, hmax]
    ext k
    simp only [Finset.mem_Ico, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      exact ⟨j, ⟨by omega, by omega⟩, rfl⟩
    · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
      exact ⟨by omega, by omega⟩
  rw [hIco, Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hpow : (2 : ℝ) ^ (j + 1) * t = (2 : ℝ) ^ j * (t / (1 / 2)) := by
    rw [pow_succ']
    ring
  rw [hpow]

/-- `Nat.succ : ℕ → ℕ` is a probabilistic Chatterjea contraction with parameter `α = 1 / 4` on
`(ℕ, hadzicShiftDistFun)`. -/
theorem succ_isProbChatterjeaContraction_hadzic :
    IsProbChatterjeaContraction hadzicShiftDistFun (1 / 4) Nat.succ := by
  refine isProbChatterjeaContraction_iff.mpr ⟨by norm_num, by norm_num, fun m n t ht ↦ ?_⟩
  have hdiv : t / (2 * (1 / 4 : ℝ)) = 2 * t := by ring
  rw [hdiv]
  have ht2 : 0 < 2 * t := by linarith
  have hshift : hadzicShiftDistFun m n (2 * t) ≤ hadzicShiftDistFun (m + 1) (n + 1) t := by
    have hB := succ_isProbBanachContraction_hadzic.2.2 m n t ht
    simpa only [show t / (1 / 2 : ℝ) = 2 * t by ring] using hB
  rcases le_total m n with hmn | hnm
  · refine (min_le_left _ _).trans (le_trans ?_ hshift)
    rw [hadzicShiftDistFun_pos ht2, hadzicShiftDistFun_pos ht2, Real.exp_le_exp, neg_le_neg_iff]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_)
      fun _ _ _ ↦ (hadzicScaleLoss_pos (by positivity)).le
    simp only [Finset.mem_Ico] at hj ⊢
    omega
  · refine (min_le_right _ _).trans (le_trans ?_ hshift)
    rw [hadzicShiftDistFun_pos ht2, hadzicShiftDistFun_pos ht2, Real.exp_le_exp, neg_le_neg_iff]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_)
      fun _ _ _ ↦ (hadzicScaleLoss_pos (by positivity)).le
    simp only [Finset.mem_Ico] at hj ⊢
    omega

/-- Consequently `Nat.succ` is also a probabilistic Zamfirescu contraction on
`(ℕ, hadzicShiftDistFun)`. -/
theorem succ_isProbZamfirescuContraction_hadzic :
    IsProbZamfirescuContraction hadzicShiftDistFun (1 / 2) (1 / 4) (1 / 4) Nat.succ := by
  refine isProbZamfirescuContraction_iff.mpr ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, fun m n t ht ↦ ?_⟩
  exact Or.inl (succ_isProbBanachContraction_hadzic.2.2 m n t ht)

/-- `Nat.succ` has no fixed point in `ℕ`, demonstrating that Theorems 3.2 and 3.3(1) fail without
the Hadžić `H`-type hypothesis `IsHTypeTNorm T` (in particular under `tNormProd` and
`tNormLukasiewicz`). -/
theorem succ_no_fixedPt : ¬ ∃ n : ℕ, Function.IsFixedPt Nat.succ n := by
  rintro ⟨n, hn⟩
  exact Nat.succ_ne_self n hn

/-- Explicit disproof of Theorem 3.2 without the Hadžić `H`-type hypothesis `IsHTypeTNorm T`,
jointly witnessed by `(ℕ, hadzicShiftDistFun, tNormProd)` and
`(ℕ, hadzicShiftDistFun, tNormLukasiewicz)` with `Nat.succ` (`α = 1 / 4`). -/
theorem thm32_fails_without_hType :
    (¬ ∀ (X : Type) [Nonempty X] (F : X → X → ℝ → ℝ) (T : ℝ → ℝ → ℝ),
      IsStdProbConeMetric F T → IsComplete F →
      ∀ (α : ℝ) (f : X → X), IsProbChatterjeaContraction F α f →
        ∃! p : X, Function.IsFixedPt f p) ∧
    (IsStdProbConeMetric hadzicShiftDistFun tNormProd ∧
      IsStdProbConeMetric hadzicShiftDistFun tNormLukasiewicz ∧
      IsComplete hadzicShiftDistFun ∧
      IsProbChatterjeaContraction hadzicShiftDistFun (1 / 4) Nat.succ ∧
      ¬ ∃ n : ℕ, Function.IsFixedPt Nat.succ n) := by
  refine ⟨fun h ↦ ?_,
    hadzicShiftDistFun_isStdProbConeMetric_prod,
    hadzicShiftDistFun_isStdProbConeMetric_lukasiewicz,
    hadzicShiftDistFun_isComplete,
    succ_isProbChatterjeaContraction_hadzic,
    succ_no_fixedPt⟩
  obtain ⟨n, hn, _⟩ := h ℕ hadzicShiftDistFun tNormProd
    hadzicShiftDistFun_isStdProbConeMetric_prod hadzicShiftDistFun_isComplete
    (1 / 4) Nat.succ succ_isProbChatterjeaContraction_hadzic
  exact succ_no_fixedPt ⟨n, hn⟩

/-- Explicit disproof of Theorem 3.3 without the Hadžić `H`-type hypothesis `IsHTypeTNorm T`,
jointly witnessed by `(ℕ, hadzicShiftDistFun, tNormProd)` and
`(ℕ, hadzicShiftDistFun, tNormLukasiewicz)` with `Nat.succ` (`α = 1 / 2`, `β = γ = 1 / 4`). -/
theorem thm33_fails_without_hType :
    (¬ ∀ (X : Type) [Nonempty X] (F : X → X → ℝ → ℝ) (T : ℝ → ℝ → ℝ),
      IsStdProbConeMetric F T → IsComplete F →
      ∀ (α β γ : ℝ) (f : X → X), IsProbZamfirescuContraction F α β γ f →
        ∃! p : X, Function.IsFixedPt f p) ∧
    (IsStdProbConeMetric hadzicShiftDistFun tNormProd ∧
      IsStdProbConeMetric hadzicShiftDistFun tNormLukasiewicz ∧
      IsComplete hadzicShiftDistFun ∧
      IsProbZamfirescuContraction hadzicShiftDistFun (1 / 2) (1 / 4) (1 / 4) Nat.succ ∧
      ¬ ∃ n : ℕ, Function.IsFixedPt Nat.succ n) := by
  refine ⟨fun h ↦ ?_,
    hadzicShiftDistFun_isStdProbConeMetric_prod,
    hadzicShiftDistFun_isStdProbConeMetric_lukasiewicz,
    hadzicShiftDistFun_isComplete,
    succ_isProbZamfirescuContraction_hadzic,
    succ_no_fixedPt⟩
  obtain ⟨n, hn, _⟩ := h ℕ hadzicShiftDistFun tNormProd
    hadzicShiftDistFun_isStdProbConeMetric_prod hadzicShiftDistFun_isComplete
    (1 / 2) (1 / 4) (1 / 4) Nat.succ succ_isProbZamfirescuContraction_hadzic
  exact succ_no_fixedPt ⟨n, hn⟩

end ChatterjeaCounterexample

end Papers.arxiv_2509_06962
