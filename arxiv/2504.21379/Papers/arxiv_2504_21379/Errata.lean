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

public import Papers.arxiv_2504_21379.ErrataIsolation

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Dirac

/-!
# Growing Change-Point Count Counterexample (`arXiv:2504.21379`, Erratum 2)

Machine-checked counterexample on genuine `IsPiecewiseLaw` product-Bernoulli models witnessing the
growing-`N(T)` vs arbitrary `d(T) → ∞` discrepancy in Theorem 1 of compiled
`main_arxiv.tex` (`arXiv:2504.21379`):

Theorem 1 (`\label{consistency_theorem}`, line 461; with line 459 explicitly allowing `N` to grow
up to `T / δ_T - 1`) asserts that Assumption `(A1)` implies localization within
`d(T) * γ_{j,T}^2` uniformly over all `j = 1, ..., N(T)` for any `d(T) → ∞`. With
`δ(n) = 4^(n+2)`, `m(n) = 4^(2(n+2))`, `N(n) = 2 m(n)`, alternating laws `Dirac 0` and
`(1/4) Dirac 0 + (3/4) Dirac 1`, `λ(n) = 1` (`3 * λ ≤ δ`), and `d(n) = n → ∞`, all stated
conditions hold while the probability of locating all `N(n)` change-points within `d(n)` converges
to `0` (`erratum_growing_N_d_not_arbitrary`).

See `Papers/arxiv_2504_21379/ErrataIsolation.lean` for Erratum 1 (`λ_T < δ_T` vs `λ_T ≤ δ_T / 3`).

## Main declarations

* `Papers.arxiv_2504_21379.err2Delta`, `err2Count`, `err2N`, `err2T`, `err2r`,
  `err2SegDist`, `err2CoordMeasure`, `err2P`, `err2X`
* `Papers.arxiv_2504_21379.instIsProbabilityMeasureErr2Coord`,
  `Papers.arxiv_2504_21379.instIsProbabilityMeasureErr2P`
* `Papers.arxiv_2504_21379.erratum_growing_N_d_not_arbitrary`

## Source correspondence

* `main_arxiv.tex` (`arXiv:2504.21379`, lines 459–468).

## Formalization Notes

Documents and witnesses Erratum 2 in `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2504_21379

/-! ### 1. Erratum 2: Growing `N(T)` vs Arbitrary `d(T) → ∞` in Theorem 1 -/

section ErratumGrowingN

/-- Minimum spacing `δ n = 4^(n+2)` for Erratum 2. -/
def err2Delta (n : ℕ) : ℕ := 4 ^ (n + 2)

/-- Half the change-point count `m n = 4^(2(n+2))` for Erratum 2. -/
def err2Count (n : ℕ) : ℕ := 4 ^ (2 * (n + 2))

/-- Change-point count `N n = 2 m n` for Erratum 2. -/
def err2N (n : ℕ) : ℕ := 2 * err2Count n

/-- Sample size `T n = (2 m n + 1) * δ n` for Erratum 2. -/
def err2T (n : ℕ) : ℕ := (2 * err2Count n + 1) * err2Delta n

/-- Change-point locations `r n k = k * δ n` for Erratum 2. -/
def err2r (n k : ℕ) : ℕ := k * err2Delta n

/-- Segment laws alternating `Dirac 0` (odd segments) and `(1/4) Dirac 0 + (3/4) Dirac 1`
(even segments). -/
def err2SegDist (k : ℕ) : Measure ℝ :=
  if k % 2 = 1 then Measure.dirac 0
  else (1 / 4 : ℝ≥0∞) • Measure.dirac 0 + (3 / 4 : ℝ≥0∞) • Measure.dirac 1

/-- Coordinate Bernoulli laws matching `err2SegDist`. -/
def err2CoordMeasure (n : ℕ) (i : Fin (err2T n)) : Measure Bool :=
  if (i.val / err2Delta n) % 2 = 0 then Measure.dirac false
  else (1 / 4 : ℝ≥0∞) • Measure.dirac false + (3 / 4 : ℝ≥0∞) • Measure.dirac true

/-- Product probability measure on `Fin (err2T n) → Bool`. -/
def err2P (n : ℕ) : Measure (Fin (err2T n) → Bool) :=
  Measure.pi (err2CoordMeasure n)

/-- Piecewise-stationary binary process on `[1, err2T n]`. -/
def err2X (n t : ℕ) (ω : Fin (err2T n) → Bool) : ℝ :=
  if h : 1 ≤ t ∧ t ≤ err2T n then if ω ⟨t - 1, by omega⟩ then 1 else 0 else 0

private lemma ennreal_one_quarter_add_three_quarters :
    (1 / 4 : ℝ≥0∞) + (3 / 4 : ℝ≥0∞) = 1 := by
  have h4 : (4 : ℝ≥0∞) ≠ 0 := by norm_num
  rw [div_eq_mul_inv, div_eq_mul_inv, ← add_mul, show (1 : ℝ≥0∞) + 3 = 4 by norm_num,
    ENNReal.mul_inv_cancel h4 (by norm_num)]

private lemma ennreal_one_sub_one_quarter : (1 : ℝ≥0∞) - 1 / 4 = 3 / 4 := by
  calc (1 : ℝ≥0∞) - 1 / 4
      = (1 / 4 + 3 / 4) - 1 / 4 := by rw [ennreal_one_quarter_add_three_quarters]
    _ = 3 / 4 := ENNReal.add_sub_cancel_left (by finiteness)

/-- Probability measure instance on each coordinate law `err2CoordMeasure n i`. -/
instance instIsProbabilityMeasureErr2Coord (n : ℕ) (i : Fin (err2T n)) :
    IsProbabilityMeasure (err2CoordMeasure n i) := by
  dsimp only [err2CoordMeasure]
  split_ifs
  · infer_instance
  · constructor
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _),
      mul_one]
    exact ennreal_one_quarter_add_three_quarters

/-- Product probability measure instance on `err2P n`. -/
instance instIsProbabilityMeasureErr2P (n : ℕ) : IsProbabilityMeasure (err2P n) := by
  dsimp only [err2P]
  infer_instance

private lemma err2_map_bool {μ : Measure Bool} [IsProbabilityMeasure μ]
    {a b : ℝ} {p : ℝ≥0∞} (hp : p = μ {false}) (hq : 1 - p = μ {true}) :
    μ.map (fun b' : Bool ↦ if b' then b else a) =
      p • Measure.dirac a + (1 - p) • Measure.dirac b := by
  classical
  ext s hs
  rw [Measure.map_apply (Measurable.ite measurableSet_eq measurable_const measurable_const) hs,
    add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs]
  have hpre : (fun b' : Bool ↦ if b' then b else a) ⁻¹' s =
      (if a ∈ s then {false} else (∅ : Set Bool)) ∪
        (if b ∈ s then {true} else (∅ : Set Bool)) := by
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

private lemma err2_cdf_even (u : ℝ) :
    cdf ((1 / 4 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (3 / 4 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) u =
      (if (0 : ℝ) ≤ u then (1 / 4 : ℝ) else 0) + (if (1 : ℝ) ≤ u then (3 / 4 : ℝ) else 0) := by
  let μ := (1 / 4 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (3 / 4 : ℝ≥0∞) • Measure.dirac (1 : ℝ)
  have hprob : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _),
      mul_one]
    exact ennreal_one_quarter_add_three_quarters
  change cdf μ u = _
  rw [cdf_eq_real, measureReal_def]
  have hval : μ (Set.Iic u) =
      (1 / 4 : ℝ≥0∞) * (if (0 : ℝ) ≤ u then 1 else 0) +
        (3 / 4 : ℝ≥0∞) * (if (1 : ℝ) ≤ u then 1 else 0) := by
    simp only [μ, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_apply, Set.mem_Iic,
      Pi.one_apply]
  rw [hval, ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_div,
    ENNReal.toReal_one, ENNReal.toReal_ofNat]
  split_ifs <;> norm_num

private lemma err2_isPiecewiseLaw (n : ℕ) :
    IsPiecewiseLaw (err2P n) (err2X n) (err2T n) (err2N n) (err2r n) err2SegDist := by
  have hδ : 16 ≤ err2Delta n :=
    calc 16 = 4 ^ 2 := by norm_num
      _ ≤ 4 ^ (n + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpart : IsChangePointPartition (err2T n) (err2N n) (err2r n) := by
    refine ⟨by simp [err2r], by simp [err2r, err2N, err2T], fun k _ ↦ ?_⟩
    dsimp only [err2r]
    rw [Nat.add_mul, one_mul]
    omega
  refine ⟨hpart, ?_, ?_, ?_, ?_, ?_⟩
  · intro k _ _
    dsimp only [err2SegDist]
    split_ifs
    · infer_instance
    · constructor
      simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _),
        mul_one]
      exact ennreal_one_quarter_add_three_quarters
  · intro k _ _ hEq
    have hcdf := congrArg (fun ν ↦ cdf ν 0) hEq
    dsimp only [err2SegDist] at hcdf
    have hdirac0 : cdf (Measure.dirac (0 : ℝ)) 0 = 1 := by simp [TauCeti.Probability.cdf_dirac]
    have heven0 : cdf ((1 / 4 : ℝ≥0∞) • Measure.dirac (0 : ℝ) +
        (3 / 4 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) 0 = 1 / 4 := by
      rw [err2_cdf_even]
      norm_num
    by_cases hk : k % 2 = 1
    · have hk1 : ¬ ((k + 1) % 2 = 1) := by omega
      simp only [hk, hk1, ↓reduceIte, hdirac0, heven0] at hcdf
      linarith
    · have hk1 : (k + 1) % 2 = 1 := by omega
      simp only [hk, hk1, ↓reduceIte, hdirac0, heven0] at hcdf
      linarith
  · intro t ht1 htT
    have heq : err2X n t = fun ω ↦ if ω ⟨t - 1, by omega⟩ then (1 : ℝ) else 0 := by
      ext ω; simp [err2X, ht1, htT]
    rw [heq]
    exact Measurable.ite (measurableSet_eq.preimage (measurable_pi_apply _))
      measurable_const measurable_const
  · have hmap : ∀ i : Fin (err2T n),
        AEMeasurable (fun b : Bool ↦ if b then (1 : ℝ) else 0) (err2CoordMeasure n i) :=
      fun _ ↦ (Measurable.ite measurableSet_eq measurable_const measurable_const).aemeasurable
    have hpi := iIndepFun_pi (X := fun (_ : Fin (err2T n)) (b : Bool) ↦ if b then (1 : ℝ) else 0)
      hmap
    refine hpi.congr fun i ↦ Filter.Eventually.of_forall fun ω ↦ ?_
    have h1 : 1 ≤ i.val + 1 := by omega
    have h2 : i.val + 1 ≤ err2T n := i.isLt
    simp only [err2X, h1, h2, and_self, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
  · intro k hk1 hk2 t hlo hhi
    have ht1 : 1 ≤ t := by dsimp only [err2r] at hlo; omega
    have htT : t ≤ err2T n := by
      have hmono := hpart.mono hk2 le_rfl
      rw [hpart.2.1] at hmono
      exact hhi.trans hmono
    let idx : Fin (err2T n) := ⟨t - 1, by omega⟩
    have hX_eq : err2X n t =
        (fun b : Bool ↦ if b then (1 : ℝ) else 0) ∘ (fun ω : Fin (err2T n) → Bool ↦ ω idx) := by
      ext ω; simp [err2X, ht1, htT, idx]
    have hcomp_meas : Measurable (fun b : Bool ↦ if b then (1 : ℝ) else 0) :=
      Measurable.ite measurableSet_eq measurable_const measurable_const
    have hmap_eval : (err2P n).map (fun ω : Fin (err2T n) → Bool ↦ ω idx) =
        err2CoordMeasure n idx :=
      (measurePreserving_eval (err2CoordMeasure n) idx).map_eq
    rw [hX_eq, ← Measure.map_map hcomp_meas (measurable_pi_apply idx), hmap_eval]
    have hdiv : idx.val / err2Delta n = k - 1 := by
      have hsub1 : (k - 1) * err2Delta n ≤ idx.val := by
        dsimp only [idx, err2r] at *; omega
      have hsub2 : idx.val < (k - 1) * err2Delta n + err2Delta n := by
        dsimp only [idx, err2r] at hhi ⊢
        have : (k - 1) * err2Delta n + err2Delta n = k * err2Delta n := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel hk1]
        omega
      have hdecomp : idx.val = (idx.val - (k - 1) * err2Delta n) + (k - 1) * err2Delta n := by
        omega
      rw [hdecomp, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
    dsimp only [err2SegDist, err2CoordMeasure]
    rw [hdiv]
    by_cases hk_odd : k % 2 = 1
    · have hk_even : (k - 1) % 2 = 0 := by omega
      simp only [hk_odd, hk_even, ↓reduceIte]
      exact Measure.map_dirac' hcomp_meas false
    · have hk_not : ¬ (k - 1) % 2 = 0 := by omega
      simp only [hk_odd, hk_not, ↓reduceIte]
      let μbeven : Measure Bool :=
        (1 / 4 : ℝ≥0∞) • Measure.dirac false + (3 / 4 : ℝ≥0∞) • Measure.dirac true
      have hprob_even : IsProbabilityMeasure μbeven := by
        constructor
        simp only [μbeven, add_apply, smul_apply, smul_eq_mul,
          Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
        exact ennreal_one_quarter_add_three_quarters
      have hp : (1 / 4 : ℝ≥0∞) = μbeven {false} := by
        simp [μbeven, add_apply, smul_apply]
      have hq : 1 - (1 / 4 : ℝ≥0∞) = μbeven {true} := by
        rw [ennreal_one_sub_one_quarter]
        simp [μbeven, add_apply, smul_apply]
      have hres := err2_map_bool (μ := μbeven) (a := 0) (b := 1) hp hq
      rwa [ennreal_one_sub_one_quarter] at hres

private lemma sum_Icc_le_zero_eq_card {X : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b + 1)
    (hzero : ∀ t ∈ Finset.Icc a b, X t ≤ 0) :
    ∑ t ∈ Finset.Icc a b, (if X t ≤ 0 then (1 : ℝ) else 0) = ((b + 1 - a : ℕ) : ℝ) := by
  have heq : ∑ t ∈ Finset.Icc a b, (if X t ≤ 0 then (1 : ℝ) else 0) =
      ∑ _ ∈ Finset.Icc a b, (1 : ℝ) :=
    Finset.sum_congr rfl fun t ht ↦ by simp [hzero t ht]
  have _ := hab
  rw [heq, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]

private lemma nonparamCusum_zero_of_all_zero_run {X : ℕ → ℝ} {s b₀ e k : ℕ}
    (hsk : s ≤ k) (hke : k < e) (hb₀ : k ≤ b₀) (hb₀e : b₀ ≤ e)
    (hzero : ∀ t ∈ Finset.Icc s b₀, X t ≤ 0) :
    let n₁ : ℝ := ((e - b₀ : ℕ) : ℝ) - ∑ t ∈ Finset.Icc (b₀ + 1) e, if X t ≤ 0 then (1 : ℝ) else 0
    nonparamCusum X s k e 0 =
      √(((k - s + 1 : ℕ) : ℝ) / (((e - k : ℕ) : ℝ) * ((e - s + 1 : ℕ) : ℝ))) * n₁ := by
  intro n₁
  rw [nonparamCusum_def]
  have hL : ∑ t ∈ Finset.Icc s k, (if X t ≤ 0 then (1 : ℝ) else 0) = ((k - s + 1 : ℕ) : ℝ) := by
    rw [sum_Icc_le_zero_eq_card (by omega) fun t ht ↦
      hzero t (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.1 ht).1, (Finset.mem_Icc.1 ht).2.trans hb₀⟩)]
    exact_mod_cast (show k + 1 - s = k - s + 1 by omega)
  have hsplit : Finset.Icc (k + 1) e = Finset.Icc (k + 1) b₀ ∪ Finset.Icc (b₀ + 1) e := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc (k + 1) b₀) (Finset.Icc (b₀ + 1) e) := by
    rw [Finset.disjoint_left]; intro t ht1 ht2; simp only [Finset.mem_Icc] at ht1 ht2; omega
  have hmid : ∑ t ∈ Finset.Icc (k + 1) b₀, (if X t ≤ 0 then (1 : ℝ) else 0) =
      ((b₀ - k : ℕ) : ℝ) := by
    rw [sum_Icc_le_zero_eq_card (by omega) fun t ht ↦
      hzero t (Finset.mem_Icc.mpr ⟨hsk.trans (by
        have := (Finset.mem_Icc.1 ht).1; omega), (Finset.mem_Icc.1 ht).2⟩)]
    exact_mod_cast (show b₀ + 1 - (k + 1) = b₀ - k by omega)
  have hR : ∑ t ∈ Finset.Icc (k + 1) e, (if X t ≤ 0 then (1 : ℝ) else 0) =
      ((e - k : ℕ) : ℝ) - n₁ := by
    rw [hsplit, Finset.sum_union hdisj, hmid]
    dsimp only [n₁]
    have hid : ((b₀ - k : ℕ) : ℝ) + ((e - b₀ : ℕ) : ℝ) = ((e - k : ℕ) : ℝ) := by
      exact_mod_cast (show (b₀ - k) + (e - b₀) = e - k by omega)
    linarith
  rw [hL, hR]
  have hbal := cusum_weights_balanced (s := s) hke
  set wL := √(((e - k : ℕ) : ℝ) / (((k - s + 1 : ℕ) : ℝ) * ((e - s + 1 : ℕ) : ℝ)))
  set wR := √(((k - s + 1 : ℕ) : ℝ) / (((e - k : ℕ) : ℝ) * ((e - s + 1 : ℕ) : ℝ)))
  have hid : wL * ((k - s + 1 : ℕ) : ℝ) = wR * ((e - k : ℕ) : ℝ) := by
    linarith [mul_comm wL ((k - s + 1 : ℕ) : ℝ), mul_comm wR ((e - k : ℕ) : ℝ)]
  calc wL * ((k - s + 1 : ℕ) : ℝ) - wR * (((e - k : ℕ) : ℝ) - n₁)
      = wR * ((e - k : ℕ) : ℝ) - wR * (((e - k : ℕ) : ℝ) - n₁) := by rw [hid]
    _ = wR * n₁ := by ring

private lemma intervalArgmax_ge_of_all_zero_prefix {X : ℕ → ℝ} {T s b₀ e : ℕ}
    (h1T : 0 < T) (hs1 : 1 ≤ s) (hsb₀ : s ≤ b₀) (heT : e ≤ T)
    (hbin : ∀ t ∈ Finset.Icc 1 T, X t = 0 ∨ X t = 1) (hX1 : X 1 = 0)
    (hzero : ∀ t ∈ Finset.Icc s b₀, X t = 0)
    (hpos : 0 < aggregation X T s e (lInfMeanDominantNorm (Fin T))
      (intervalArgmax X T s e (lInfMeanDominantNorm (Fin T)))) :
    b₀ < e ∧ b₀ ≤ intervalArgmax X T s e (lInfMeanDominantNorm (Fin T)) := by
  have hse : s < e := by
    by_contra hnot
    rw [aggregation_def] at hpos
    have hb : intervalArgmax X T s e (lInfMeanDominantNorm (Fin T)) = s := by
      rw [intervalArgmax_def]; simp [hnot]
    have hzero_vec : aggVec X T s s e = 0 := by
      ext i
      rw [aggVec_apply, nonparamCusum_def]
      have hIcc2 : Finset.Icc (s + 1) e = ∅ := by ext t; simp; omega
      have he0 : e - s = 0 := by omega
      simp [he0, hIcc2]
    rw [hb, hzero_vec, (lInfMeanDominantNorm (Fin T)).map_zero] at hpos
    linarith
  have : Nonempty (Fin T) := ⟨⟨0, h1T⟩⟩
  have hagg_eq : ∀ b, s ≤ b → b < e →
      aggregation X T s e (lInfMeanDominantNorm (Fin T)) b = |nonparamCusum X s b e 0| := by
    intro b hsb hbe
    rw [aggregation_def, lInfMeanDominantNorm_apply]
    refine le_antisymm (ciSup_le fun i ↦ ?_) ?_
    · rw [aggVec_apply]
      rcases hbin (i.val + 1) (Finset.mem_Icc.mpr ⟨by omega, i.isLt⟩) with h0 | h1
      · rw [h0]
      · rw [h1]
        have hcus1 : nonparamCusum X s b e 1 = 0 := by
          rw [nonparamCusum_def]
          have hL : ∑ t ∈ Finset.Icc s b, (if X t ≤ 1 then (1 : ℝ) else 0) =
              ((b - s + 1 : ℕ) : ℝ) := by
            have heq : ∑ t ∈ Finset.Icc s b, (if X t ≤ 1 then (1 : ℝ) else 0) =
                ∑ _ ∈ Finset.Icc s b, (1 : ℝ) :=
              Finset.sum_congr rfl fun t ht ↦ by
                have ht1 : 1 ≤ t := hs1.trans (Finset.mem_Icc.1 ht).1
                have htT : t ≤ T := ((Finset.mem_Icc.1 ht).2.trans hbe.le).trans heT
                rcases hbin t (Finset.mem_Icc.mpr ⟨ht1, htT⟩) with h | h <;> simp [h]
            rw [heq, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one,
              show b + 1 - s = b - s + 1 by omega]
          have hR : ∑ t ∈ Finset.Icc (b + 1) e, (if X t ≤ 1 then (1 : ℝ) else 0) =
              ((e - b : ℕ) : ℝ) := by
            have heq : ∑ t ∈ Finset.Icc (b + 1) e, (if X t ≤ 1 then (1 : ℝ) else 0) =
                ∑ _ ∈ Finset.Icc (b + 1) e, (1 : ℝ) :=
              Finset.sum_congr rfl fun t ht ↦ by
                have ht1 : 1 ≤ t := hs1.trans (hsb.trans (by
                  have := (Finset.mem_Icc.1 ht).1; omega))
                have htT : t ≤ T := (Finset.mem_Icc.1 ht).2.trans heT
                rcases hbin t (Finset.mem_Icc.mpr ⟨ht1, htT⟩) with h | h <;> simp [h]
            rw [heq, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one,
              show e + 1 - (b + 1) = e - b by omega]
          rw [hL, hR]
          have hbal := cusum_weights_balanced (s := s) hbe
          linarith [mul_comm ((b - s + 1 : ℕ) : ℝ)
              √(((e - b : ℕ) : ℝ) / (((b - s + 1 : ℕ) : ℝ) * ((e - s + 1 : ℕ) : ℝ))),
            mul_comm ((e - b : ℕ) : ℝ)
              √(((b - s + 1 : ℕ) : ℝ) / (((e - b : ℕ) : ℝ) * ((e - s + 1 : ℕ) : ℝ)))]
        rw [hcus1, abs_zero]
        exact abs_nonneg _
    · have h0 : |nonparamCusum X s b e 0| = |aggVec X T s b e ⟨0, h1T⟩| := by
        rw [aggVec_apply]; simp [hX1]
      rw [h0]
      exact le_ciSup (f := fun i : Fin T ↦ |aggVec X T s b e i|)
        (Finite.bddAbove_range _) ⟨0, h1T⟩
  have hb₀e : b₀ < e := by
    by_contra hnot
    push Not at hnot
    set bStar := intervalArgmax X T s e (lInfMeanDominantNorm (Fin T))
    have hbStar := intervalArgmax_mem (X := X) (T := T) (L := lInfMeanDominantNorm (Fin T)) hse
    have hall0 : ∀ t ∈ Finset.Icc s e, X t = 0 := fun t ht ↦
      hzero t (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.1 ht).1, (Finset.mem_Icc.1 ht).2.trans hnot⟩)
    have hcus0 : nonparamCusum X s bStar e 0 = 0 :=
      nonparamCusum_eq_zero_of_const hbStar.1 hbStar.2 hall0 0
    rw [hagg_eq bStar hbStar.1 hbStar.2, hcus0, abs_zero] at hpos
    linarith
  let n₁ : ℝ := ((e - b₀ : ℕ) : ℝ) - ∑ t ∈ Finset.Icc (b₀ + 1) e, if X t ≤ 0 then (1 : ℝ) else 0
  have hn₁_pos : 0 < n₁ := by
    have hn₁_nn : 0 ≤ n₁ := by
      dsimp only [n₁]
      have hle : ∑ t ∈ Finset.Icc (b₀ + 1) e, (if X t ≤ 0 then (1 : ℝ) else 0) ≤
          ((e - b₀ : ℕ) : ℝ) := by
        calc ∑ t ∈ Finset.Icc (b₀ + 1) e, (if X t ≤ 0 then (1 : ℝ) else 0)
            ≤ ∑ _ ∈ Finset.Icc (b₀ + 1) e, (1 : ℝ) :=
              Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
          _ = ((e - b₀ : ℕ) : ℝ) := by
              rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one,
                show e + 1 - (b₀ + 1) = e - b₀ by omega]
      linarith
    by_contra hnot
    have hn₁_eq : n₁ = 0 := le_antisymm (not_lt.mp hnot) hn₁_nn
    set bStar := intervalArgmax X T s e (lInfMeanDominantNorm (Fin T))
    have hbStar := intervalArgmax_mem (X := X) (T := T) (L := lInfMeanDominantNorm (Fin T)) hse
    by_cases hlt : bStar ≤ b₀
    · have hcus := nonparamCusum_zero_of_all_zero_run hbStar.1 hbStar.2 hlt hb₀e.le
        (fun t ht ↦ (hzero t ht).le)
      dsimp only at hcus
      change nonparamCusum X s bStar e 0 = _ * n₁ at hcus
      rw [hagg_eq bStar hbStar.1 hbStar.2, hcus, hn₁_eq, mul_zero, abs_zero] at hpos
      linarith
    · have hall0 : ∀ t ∈ Finset.Icc s e, X t = 0 := by
        intro t ht
        by_cases ht1 : t ≤ b₀
        · exact hzero t (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.1 ht).1, ht1⟩)
        · have hmem : t ∈ Finset.Icc (b₀ + 1) e :=
            Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.1 ht).2⟩
          have hsum_eq : ∑ u ∈ Finset.Icc (b₀ + 1) e, (if X u ≤ 0 then (1 : ℝ) else 0) =
              ∑ _ ∈ Finset.Icc (b₀ + 1) e, (1 : ℝ) := by
            have hcard : ∑ _ ∈ Finset.Icc (b₀ + 1) e, (1 : ℝ) = ((e - b₀ : ℕ) : ℝ) := by
              rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one,
                show e + 1 - (b₀ + 1) = e - b₀ by omega]
            dsimp only [n₁] at hn₁_eq
            linarith
          have hdiff : ∑ u ∈ Finset.Icc (b₀ + 1) e,
              ((1 : ℝ) - if X u ≤ 0 then (1 : ℝ) else 0) = 0 := by
            rw [Finset.sum_sub_distrib, hsum_eq, sub_self]
          have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ ↦ by
            split_ifs <;> norm_num)).mp hdiff t hmem
          have hXle : X t ≤ 0 := by
            by_contra hgt
            simp [hgt] at hterm
          have ht1' : 1 ≤ t := hs1.trans (Finset.mem_Icc.1 ht).1
          have htT' : t ≤ T := (Finset.mem_Icc.1 ht).2.trans heT
          rcases hbin t (Finset.mem_Icc.mpr ⟨ht1', htT'⟩) with h | h
          · exact h
          · linarith
      have hcus0 := nonparamCusum_eq_zero_of_const hbStar.1 hbStar.2 hall0 0
      rw [hagg_eq bStar hbStar.1 hbStar.2, hcus0, abs_zero] at hpos
      linarith
  refine ⟨hb₀e, ?_⟩
  by_contra hlt_b₀
  push Not at hlt_b₀
  set bStar := intervalArgmax X T s e (lInfMeanDominantNorm (Fin T))
  have hbStar := intervalArgmax_mem (X := X) (T := T) (L := lInfMeanDominantNorm (Fin T)) hse
  have hmax := le_aggregation_intervalArgmax (X := X) (T := T)
    (L := lInfMeanDominantNorm (Fin T)) hse hsb₀ hb₀e
  have hc1 := nonparamCusum_zero_of_all_zero_run hbStar.1 hbStar.2 hlt_b₀.le hb₀e.le
    (fun t ht ↦ (hzero t ht).le)
  have hc2 := nonparamCusum_zero_of_all_zero_run hsb₀ hb₀e le_rfl hb₀e.le
    (fun t ht ↦ (hzero t ht).le)
  dsimp only at hc1 hc2
  change nonparamCusum X s bStar e 0 = _ * n₁ at hc1
  change nonparamCusum X s b₀ e 0 = _ * n₁ at hc2
  rw [hagg_eq bStar hbStar.1 hbStar.2, hagg_eq b₀ hsb₀ hb₀e, hc1, hc2,
    abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hn₁_pos.le),
    abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hn₁_pos.le)] at hmax
  have hrad_lt : ((bStar - s + 1 : ℕ) : ℝ) / (((e - bStar : ℕ) : ℝ) * ((e - s + 1 : ℕ) : ℝ)) <
      ((b₀ - s + 1 : ℕ) : ℝ) / (((e - b₀ : ℕ) : ℝ) * ((e - s + 1 : ℕ) : ℝ)) := by
    have h1 : (0 : ℝ) < ((e - b₀ : ℕ) : ℝ) * ((e - s + 1 : ℕ) : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
    have h2 : (0 : ℝ) < ((e - bStar : ℕ) : ℝ) * ((e - s + 1 : ℕ) : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
    rw [div_lt_div_iff₀ h2 h1]
    have hnum_lt : ((bStar - s + 1 : ℕ) : ℝ) < ((b₀ - s + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : bStar - s + 1 < b₀ - s + 1)
    have hden_le : ((e - b₀ : ℕ) : ℝ) ≤ ((e - bStar : ℕ) : ℝ) := by
      exact_mod_cast (by omega : e - b₀ ≤ e - bStar)
    have hle1 : ((bStar - s + 1 : ℕ) : ℝ) * (((e - b₀ : ℕ) : ℝ) * ((e - s + 1 : ℕ) : ℝ)) <
        ((b₀ - s + 1 : ℕ) : ℝ) * (((e - b₀ : ℕ) : ℝ) * ((e - s + 1 : ℕ) : ℝ)) :=
      mul_lt_mul_of_pos_right hnum_lt h1
    have hle2 : ((b₀ - s + 1 : ℕ) : ℝ) * (((e - b₀ : ℕ) : ℝ) * ((e - s + 1 : ℕ) : ℝ)) ≤
        ((b₀ - s + 1 : ℕ) : ℝ) * (((e - bStar : ℕ) : ℝ) * ((e - s + 1 : ℕ) : ℝ)) := by
      gcongr
    linarith
  have hsqrt_lt :
      √(((bStar - s + 1 : ℕ) : ℝ) / (((e - bStar : ℕ) : ℝ) * ((e - s + 1 : ℕ) : ℝ))) <
        √(((b₀ - s + 1 : ℕ) : ℝ) / (((e - b₀ : ℕ) : ℝ) * ((e - s + 1 : ℕ) : ℝ))) :=
    Real.sqrt_lt_sqrt (by positivity) hrad_lt
  linarith [mul_lt_mul_of_pos_right hsqrt_lt hn₁_pos]

private lemma err2_all_odd_zero_prob (n : ℕ) :
    (err2P n).real {ω | ∃ i : Fin (err2T n), (i.val / err2Delta n) % 2 = 0 ∧ ω i = true} = 0 := by
  let S : Finset (Fin (err2T n)) := Finset.univ.filter fun i ↦ (i.val / err2Delta n) % 2 = 0
  have hsub : {ω : Fin (err2T n) → Bool |
        ∃ i : Fin (err2T n), (i.val / err2Delta n) % 2 = 0 ∧ ω i = true} =
      ⋃ i ∈ S, {ω | ω i = true} := by
    ext ω
    simp [S]
  rw [hsub]
  refine le_antisymm ?_ measureReal_nonneg
  refine (measureReal_biUnion_finset_le S _).trans ?_
  have hzero : ∀ i ∈ S, (err2P n).real {ω : Fin (err2T n) → Bool | ω i = true} = 0 := by
    intro i hi
    have hi0 : (i.val / err2Delta n) % 2 = 0 := (Finset.mem_filter.mp hi).2
    have hmp := (measurePreserving_eval (err2CoordMeasure n) i).measure_preimage
      (s := ({true} : Set Bool)) MeasurableSet.of_discrete.nullMeasurableSet
    have heq : ((fun ω : Fin (err2T n) → Bool ↦ ω i) ⁻¹' ({true} : Set Bool)) =
        {ω : Fin (err2T n) → Bool | ω i = true} := rfl
    rw [measureReal_def, ← heq, err2P, hmp]
    simp [err2CoordMeasure, hi0]
  rw [Finset.sum_eq_zero hzero]

private lemma err2_n_add_one_lt_delta (n : ℕ) : n + 1 < err2Delta n := by
  dsimp only [err2Delta]
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ]
    omega

private lemma err2_block_all_fail_prob_le (n : ℕ) :
    (err2P n).real {ω | ∀ k : Fin (err2Count n), ∃ a : Fin (n + 1),
        ω ⟨(2 * k.val + 1) * err2Delta n + a.val, by
          have hk := k.isLt
          have ha := a.isLt
          have hlt := err2_n_add_one_lt_delta n
          dsimp only [err2T]
          nlinarith⟩ = true} ≤
      Real.exp (-(4 : ℝ) ^ (n + 3)) := by
  have hlt_δ := err2_n_add_one_lt_delta n
  let idx : Fin (err2Count n) → Fin (n + 1) → Fin (err2T n) := fun k a ↦
    ⟨(2 * k.val + 1) * err2Delta n + a.val, by
      have hk := k.isLt; have ha := a.isLt; dsimp only [err2T]; nlinarith⟩
  have hidx_inj : ∀ k₁ a₁ k₂ a₂, idx k₁ a₁ = idx k₂ a₂ → k₁ = k₂ ∧ a₁ = a₂ := by
    intro k₁ a₁ k₂ a₂ heq
    have hval := congrArg Fin.val heq
    dsimp only [idx] at hval
    have ha₁ := a₁.isLt
    have ha₂ := a₂.isLt
    have hk_eq : 2 * k₁.val + 1 = 2 * k₂.val + 1 := by
      rcases lt_trichotomy k₁.val k₂.val with h | h | h
      · have : (2 * k₁.val + 1) * err2Delta n + a₁.val <
            (2 * k₂.val + 1) * err2Delta n + a₂.val := by nlinarith
        omega
      · omega
      · have : (2 * k₂.val + 1) * err2Delta n + a₂.val <
            (2 * k₁.val + 1) * err2Delta n + a₁.val := by nlinarith
        omega
    exact ⟨Fin.ext (by omega), Fin.ext (by nlinarith)⟩
  let B : Fin (err2Count n) → Finset (Fin (err2T n)) := fun k ↦
    Finset.univ.image (idx k)
  have hB_card : ∀ k, (B k).card = n + 1 := fun k ↦ by
    rw [Finset.card_image_of_injective _ (fun a₁ a₂ h ↦ (hidx_inj k a₁ k a₂ h).2),
      Finset.card_fin]
  have hB_disj : ∀ {k₁ k₂}, k₁ ≠ k₂ → Disjoint (B k₁) (B k₂) := by
    intro k₁ k₂ hne
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.mp hi₁
    obtain ⟨a₂, _, h₂⟩ := Finset.mem_image.mp hi₂
    exact hne (hidx_inj k₂ a₂ k₁ a₁ h₂).1.symm
  let Ev : Fin (err2Count n) → Set (Fin (err2T n) → Bool) := fun k ↦
    {ω | ∃ a : Fin (n + 1), ω (idx k a) = true}
  have hEv_zero : ∀ k, (Ev k)ᶜ = ((B k : Set (Fin (err2T n))).pi fun _ ↦ {false}) := by
    intro k
    ext ω
    simp only [Ev, B, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, Set.mem_pi,
      Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_singleton_iff]
    constructor
    · rintro h _ ⟨a, rfl⟩
      exact Bool.eq_false_iff.mpr (h a)
    · intro h a
      have ha := h (idx k a) ⟨a, rfl⟩
      simp [ha]
  have hEv_prob : ∀ k, err2P n (Ev k) = 1 - (1 / 4 : ℝ≥0∞) ^ (n + 1) := by
    intro k
    have hcomp_meas : MeasurableSet (Ev k) := by
      have heq : Ev k = ⋃ a : Fin (n + 1),
          ((fun ω : Fin (err2T n) → Bool ↦ ω (idx k a)) ⁻¹' ({true} : Set Bool)) := by
        ext ω; simp [Ev]
      rw [heq]
      exact MeasurableSet.iUnion fun a ↦
        MeasurableSet.of_discrete.preimage (measurable_pi_apply _)
    have hcompl_eq : err2P n (Ev k)ᶜ = (1 / 4 : ℝ≥0∞) ^ (n + 1) := by
      rw [hEv_zero k, err2P, Measure.pi_pi_finset]
      have hterm : ∀ i ∈ B k, err2CoordMeasure n i {false} = (1 / 4 : ℝ≥0∞) := by
        intro i hi
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
        have hdiv : (idx k a).val / err2Delta n = 2 * k.val + 1 := by
          dsimp only [idx]
          have ha := a.isLt
          have hnot : a.val < err2Delta n := ha.trans hlt_δ
          rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hnot, zero_add]
        have hodd : ¬ ((idx k a).val / err2Delta n) % 2 = 0 := by rw [hdiv]; omega
        dsimp only [err2CoordMeasure]
        simp [hodd, add_apply, smul_apply]
      rw [Finset.prod_congr rfl hterm, Finset.prod_const, hB_card k]
    have hcompl := prob_compl_eq_one_sub (μ := err2P n) hcomp_meas.compl
    rwa [compl_compl, hcompl_eq] at hcompl
  have hind : iIndepFun (fun (i : Fin (err2T n)) (ω : Fin (err2T n) → Bool) ↦ ω i) (err2P n) :=
    iIndepFun_pi (X := fun (_ : Fin (err2T n)) (b : Bool) ↦ b) (fun _ ↦ measurable_id.aemeasurable)
  have hprod : ∀ K : Finset (Fin (err2Count n)),
      err2P n (⋂ k ∈ K, Ev k) = ∏ k ∈ K, err2P n (Ev k) := by
    intro K
    refine Finset.induction_on K (by simp) fun k K hk ih ↦ ?_
    rw [Finset.set_biInter_insert, Finset.prod_insert hk, ← ih]
    let Tset : Finset (Fin (err2T n)) := K.biUnion B
    have hdisj_ST : Disjoint (B k) Tset := by
      rw [Finset.disjoint_right]
      intro i hiT hiBk
      obtain ⟨j, hjK, hjB⟩ := Finset.mem_biUnion.mp hiT
      exact Finset.disjoint_left.mp (hB_disj (fun heq : k = j ↦ hk (heq ▸ hjK))) hiBk hjB
    have hind_ST := hind.indepFun_finset (B k) Tset hdisj_ST (fun _ ↦ measurable_pi_apply _)
    let A1 : Set (B k → Bool) := ⋃ a : Fin (n + 1),
      ((fun f : B k → Bool ↦ f ⟨idx k a, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩) ⁻¹'
        ({true} : Set Bool))
    let A2 : Set (Tset → Bool) := ⋂ (j : Fin (err2Count n)) (hj : j ∈ K), ⋃ a : Fin (n + 1),
      ((fun f : Tset → Bool ↦ f ⟨idx j a, Finset.mem_biUnion.mpr ⟨j, hj,
        Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩⟩) ⁻¹' ({true} : Set Bool))
    have hA1_meas : MeasurableSet A1 := MeasurableSet.iUnion fun a ↦
      MeasurableSet.of_discrete.preimage (measurable_pi_apply _)
    have hA2_meas : MeasurableSet A2 :=
      MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
        MeasurableSet.iUnion fun a ↦ MeasurableSet.of_discrete.preimage (measurable_pi_apply _)
    have hpre1 : (fun ω (i : B k) ↦ ω i) ⁻¹' A1 = Ev k := by
      ext ω
      simp [A1, Ev]
    have hpre2 : (fun ω (i : Tset) ↦ ω i) ⁻¹' A2 = ⋂ j ∈ K, Ev j := by
      ext ω
      simp [A2, Ev]
    have hmul := hind_ST.measure_inter_preimage_eq_mul A1 A2 hA1_meas hA2_meas
    simpa only [hpre1, hpre2] using hmul
  have hall_eq : {ω : Fin (err2T n) → Bool | ∀ k : Fin (err2Count n), ∃ a : Fin (n + 1),
      ω (idx k a) = true} = ⋂ k ∈ (Finset.univ : Finset (Fin (err2Count n))), Ev k := by
    ext ω
    simp [Ev]
  have herr_eq : (err2P n).real {ω | ∀ k : Fin (err2Count n), ∃ a : Fin (n + 1),
      ω (idx k a) = true} = (1 - (1 / 4 : ℝ) ^ (n + 1)) ^ (err2Count n) := by
    rw [measureReal_def, hall_eq, hprod]
    have hprod_val : ∏ _ ∈ (Finset.univ : Finset (Fin (err2Count n))),
        (1 - (1 / 4 : ℝ≥0∞) ^ (n + 1)) = (1 - (1 / 4 : ℝ≥0∞) ^ (n + 1)) ^ (err2Count n) := by
      rw [Finset.prod_const, Finset.card_fin]
    have heq_p : (∏ k ∈ (Finset.univ : Finset (Fin (err2Count n))), err2P n (Ev k)) =
        (1 - (1 / 4 : ℝ≥0∞) ^ (n + 1)) ^ (err2Count n) := by
      rw [Finset.prod_congr rfl (fun k _ ↦ hEv_prob k), hprod_val]
    rw [heq_p, ENNReal.toReal_pow]
    have hle1 : (1 / 4 : ℝ≥0∞) ^ (n + 1) ≤ 1 := by
      calc (1 / 4 : ℝ≥0∞) ^ (n + 1) ≤ (1 : ℝ≥0∞) ^ (n + 1) :=
            pow_le_pow_left' (by norm_num) (n + 1)
        _ = 1 := one_pow _
    rw [ENNReal.toReal_sub_of_le hle1 (by finiteness), ENNReal.toReal_one, ENNReal.toReal_pow,
      ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  rw [herr_eq]
  have hbase_nn : 0 ≤ 1 - (1 / 4 : ℝ) ^ (n + 1) := by
    have hle : (1 / 4 : ℝ) ^ (n + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hexp_step : 1 - (1 / 4 : ℝ) ^ (n + 1) ≤ Real.exp (-(1 / 4 : ℝ) ^ (n + 1)) := by
    simpa [sub_eq_neg_add] using Real.add_one_le_exp (-(1 / 4 : ℝ) ^ (n + 1))
  calc (1 - (1 / 4 : ℝ) ^ (n + 1)) ^ (err2Count n)
      ≤ (Real.exp (-(1 / 4 : ℝ) ^ (n + 1))) ^ (err2Count n) :=
        pow_le_pow_left₀ hbase_nn hexp_step _
    _ = Real.exp (((err2Count n : ℕ) : ℝ) * -(1 / 4 : ℝ) ^ (n + 1)) := by
        rw [← Real.exp_nat_mul]
    _ = Real.exp (-(4 : ℝ) ^ (n + 3)) := by
        congr 1
        dsimp only [err2Count]
        push_cast
        have hsplit : 2 * (n + 2) = (n + 1) + (n + 3) := by omega
        rw [hsplit, pow_add, one_div, inv_pow, mul_neg, mul_comm ((4 : ℝ) ^ (n + 1)) _,
          mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]

private lemma exp_one_lt_four' : Real.exp 1 < 4 := by
  have hhalf : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by
    have h := Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)
    linarith
  have hhalf_pos : (0 : ℝ) < Real.exp (1 / 2) := Real.exp_pos _
  have hlt2 : Real.exp (1 / 2) < 2 := by
    have hprod : (1 / 2 : ℝ) * Real.exp (1 / 2) < 1 := by
      calc (1 / 2 : ℝ) * Real.exp (1 / 2)
          < Real.exp (-1 / 2) * Real.exp (1 / 2) := mul_lt_mul_of_pos_right hhalf hhalf_pos
        _ = 1 := by rw [← Real.exp_add]; norm_num
    linarith
  have hsq : Real.exp 1 = (Real.exp (1 / 2)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [hsq]
  nlinarith [hhalf_pos]

private lemma two_lt_log_of_ge_sixteen' {T : ℕ} (hT : 16 ≤ T) : 2 < Real.log (T : ℝ) := by
  have hexp2 : Real.exp 2 < 16 := by
    have h1 : Real.exp 2 = (Real.exp 1) ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h1]
    nlinarith [Real.exp_pos (1 : ℝ), exp_one_lt_four']
  have hT_gt : Real.exp 2 < (T : ℝ) := hexp2.trans_le (by exact_mod_cast hT)
  exact (Real.lt_log_iff_exp_lt (by exact_mod_cast (by omega : 0 < T))).mpr hT_gt

private lemma log_err2T_lt (n : ℕ) :
    Real.log (err2T n : ℝ) < 6 * ((n + 3 : ℕ) : ℝ) := by
  have h2e : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith
  have h4e : (4 : ℝ) < Real.exp 2 := by
    have h1 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    nlinarith
  have hT_le : (err2T n : ℝ) ≤ 3 * (4 : ℝ) ^ (3 * (n + 2)) := by
    dsimp only [err2T, err2Count, err2Delta]
    push_cast
    have hc1 : (1 : ℝ) ≤ (4 : ℝ) ^ (2 * (n + 2)) := one_le_pow₀ (by norm_num)
    have hpow : (4 : ℝ) ^ (2 * (n + 2)) * (4 : ℝ) ^ (n + 2) = (4 : ℝ) ^ (3 * (n + 2)) := by
      rw [← pow_add]; congr 1; omega
    have hlin : (2 * (4 : ℝ) ^ (2 * (n + 2)) + 1) ≤ 3 * (4 : ℝ) ^ (2 * (n + 2)) := by linarith
    calc (2 * (4 : ℝ) ^ (2 * (n + 2)) + 1) * (4 : ℝ) ^ (n + 2)
        ≤ (3 * (4 : ℝ) ^ (2 * (n + 2))) * (4 : ℝ) ^ (n + 2) :=
          mul_le_mul_of_nonneg_right hlin (by positivity)
      _ = 3 * (4 : ℝ) ^ (3 * (n + 2)) := by rw [mul_assoc, hpow]
  have hT_lt : (err2T n : ℝ) < Real.exp (6 * ((n + 3 : ℕ) : ℝ)) := by
    have hhexp : Real.exp (6 * ((n + 3 : ℕ) : ℝ)) = (Real.exp 2) ^ (3 * (n + 3)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hpow : (4 : ℝ) ^ (3 * (n + 2)) < (Real.exp 2) ^ (3 * (n + 2)) :=
      pow_lt_pow_left₀ h4e (by norm_num) (by omega)
    have h3lt : (3 : ℝ) < (Real.exp 2) ^ 3 := by
      have h1 : (4 : ℝ) ^ 3 < (Real.exp 2) ^ 3 := pow_lt_pow_left₀ h4e (by norm_num) (by norm_num)
      linarith [show (3 : ℝ) < (4 : ℝ) ^ 3 by norm_num]
    rw [hhexp, show 3 * (n + 3) = 3 + 3 * (n + 2) by omega, pow_add]
    have hmul : 3 * (4 : ℝ) ^ (3 * (n + 2)) < (Real.exp 2) ^ 3 * (Real.exp 2) ^ (3 * (n + 2)) :=
      mul_lt_mul' h3lt.le hpow (by positivity) (by positivity)
    exact lt_of_le_of_lt hT_le hmul
  have hT_pos : (0 : ℝ) < (err2T n : ℝ) := by
    dsimp only [err2T, err2Count, err2Delta]
    positivity
  exact (Real.log_lt_iff_lt_exp hT_pos).mpr hT_lt

private lemma sqrt_six_mul_eventually_lt_pow (A : ℝ) (_hA : 0 < A) :
    ∀ᶠ n : ℕ in atTop, A * √(6 * ((n + 3 : ℕ) : ℝ)) < (2 : ℝ) ^ (n + 2) := by
  have hpow_atTop : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hbig : ∀ᶠ n : ℕ in atTop, 6 * A ^ 2 < (2 : ℝ) ^ n :=
    hpow_atTop.eventually (eventually_gt_atTop (6 * A ^ 2))
  filter_upwards [hbig] with n hn
  have h_lin : ∀ k : ℕ, k + 3 ≤ 2 ^ (k + 2) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ']
      have hk4 : 4 ≤ 2 ^ (k + 2) :=
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  have hlin_r : ((n + 3 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n + 2) := by exact_mod_cast h_lin n
  have h6n_lt : 6 * A ^ 2 * ((n + 3 : ℕ) : ℝ) < (2 : ℝ) ^ (n + 2) * (2 : ℝ) ^ (n + 2) := by
    have h2 : 6 * A ^ 2 < (2 : ℝ) ^ (n + 2) := by
      have : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (n + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    calc 6 * A ^ 2 * ((n + 3 : ℕ) : ℝ)
        < (2 : ℝ) ^ (n + 2) * ((n + 3 : ℕ) : ℝ) := mul_lt_mul_of_pos_right h2 (by positivity)
      _ ≤ (2 : ℝ) ^ (n + 2) * (2 : ℝ) ^ (n + 2) := mul_le_mul_of_nonneg_left hlin_r (by positivity)
  have hsq : (A * √(6 * ((n + 3 : ℕ) : ℝ))) ^ 2 < ((2 : ℝ) ^ (n + 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), sq]
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq

/-- **Erratum 2 Counterexample (Growing `N(T)` with Arbitrary `d(T) → ∞`):**
For every `C₁ : ℝ` and `C₂, C_under > 0`, taking `err2P n, err2X n, err2T n, err2N n, err2r n,
err2SegDist` with `lam n = 1` (satisfying `3 * lam ≤ δ`),
`L n = lInfMeanDominantNorm (Fin (err2T n))`, `C_tilde = 3/4`, `gamma = 1`,
`zeta n = max C₁ 4 * √(log (err2T n))`, and `d n = (n : ℝ) → ∞` satisfies all `(A1)` and
`3 * λ ≤ δ` hypotheses of Theorem 1, yet the joint localization event probability converges to `0`
rather than `1`. -/
theorem erratum_growing_N_d_not_arbitrary (C₁ C₂ C_under : ℝ)
    (hC₂ : 0 < C₂) (hCu : 0 < C_under) :
    let lam : ℕ → ℕ := fun _ ↦ 1
    let L : ∀ n : ℕ, MeanDominantNorm (Fin (err2T n)) :=
      fun n ↦ lInfMeanDominantNorm (Fin (err2T n))
    let C_tilde : ℕ → ℕ → ℝ := fun _ _ ↦ 3 / 4
    let gamma : ℕ → ℕ → ℝ := fun _ _ ↦ 1
    let zeta : ℕ → ℝ := fun n ↦ max C₁ 4 * √(Real.log (err2T n))
    let d : ℕ → ℝ := fun n ↦ (n : ℝ)
    (∀ n, IsProbabilityMeasure (err2P n)) ∧
      (∀ n, IsPiecewiseLaw (err2P n) (err2X n) (err2T n) (err2N n) (err2r n) err2SegDist) ∧
      Tendsto (fun n ↦ (err2T n : ℝ)) atTop atTop ∧
      Tendsto (fun n ↦ (minSpacing (err2N n) (err2r n) : ℝ)) atTop atTop ∧
      (∀ n, 1 ≤ err2N n ∧ 1 ≤ lam n ∧ 3 * lam n ≤ minSpacing (err2N n) (err2r n)) ∧
      Tendsto (fun n ↦ ∑ j ∈ Finset.Icc 1 (err2N n),
        (err2P n).real {ω | L n (fun i ↦ segJump err2SegDist j (err2X n (i.val + 1) ω)) <
          C_tilde n j / gamma n j}) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, ∀ hN' : 1 ≤ err2N n,
        C_under * √(Real.log (err2T n)) ≤
          minSignalStrength (err2N n) hN' (err2r n) (C_tilde n) (gamma n)) ∧
      (∀ᶠ n in atTop, ∀ hN' : 1 ≤ err2N n,
        C₁ * √(Real.log (err2T n)) ≤ zeta n ∧
          zeta n < C₂ * minSignalStrength (err2N n) hN' (err2r n) (C_tilde n) (gamma n)) ∧
      Tendsto d atTop atTop ∧
      Tendsto (fun n ↦ (err2P n).real {ω |
        (npidSorted (fun t ↦ err2X n t ω) (err2T n) (lam n) (zeta n) (L n)).length = err2N n ∧
        ∀ j, 1 ≤ j → j ≤ err2N n →
          ∀ hj : j - 1 <
              (npidSorted (fun t ↦ err2X n t ω) (err2T n) (lam n) (zeta n) (L n)).length,
            |(npidSorted (fun t ↦ err2X n t ω) (err2T n) (lam n) (zeta n) (L n))[j - 1]'hj -
              (err2r n j : ℝ)| / (gamma n j) ^ 2 ≤ d n})
        atTop (𝓝 0) := by
  let lam : ℕ → ℕ := fun _ ↦ 1
  let L : ∀ n : ℕ, MeanDominantNorm (Fin (err2T n)) :=
    fun n ↦ lInfMeanDominantNorm (Fin (err2T n))
  let C_tilde : ℕ → ℕ → ℝ := fun _ _ ↦ 3 / 4
  let gamma : ℕ → ℕ → ℝ := fun _ _ ↦ 1
  let zeta : ℕ → ℝ := fun n ↦ max C₁ 4 * √(Real.log (err2T n))
  let d : ℕ → ℝ := fun n ↦ (n : ℝ)
  have hδ16 : ∀ n, 16 ≤ err2Delta n := fun n ↦
    calc 16 = 4 ^ 2 := by norm_num
      _ ≤ 4 ^ (n + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have herr2T16 : ∀ n, 16 ≤ err2T n := fun n ↦ by
    have h1 := hδ16 n
    have h2 : err2Delta n ≤ err2T n := Nat.le_mul_of_pos_left _ (by omega)
    exact h1.trans h2
  have hN1 : ∀ n, 1 ≤ err2N n := fun n ↦ by
    dsimp only [err2N, err2Count]
    have : 1 ≤ 4 ^ (2 * (n + 2)) := Nat.one_le_pow _ _ (by norm_num)
    omega
  have hsp : ∀ n j, 1 ≤ j → segSpacing (err2r n) j = err2Delta n := fun n j hj1 ↦ by
    rw [segSpacing_def]
    simp only [err2r]
    rw [← Nat.sub_mul, show j - (j - 1) = 1 by omega, one_mul]
  have hminSp : ∀ n, minSpacing (err2N n) (err2r n) = err2Delta n := fun n ↦ by
    refine le_antisymm ?_ (le_minSpacing_iff.mpr fun j hj1 _ ↦ (hsp n j hj1).ge)
    exact (minSpacing_le (N := err2N n) (r := err2r n) le_rfl (by have := hN1 n; omega)).trans_eq
      (hsp n 1 le_rfl)
  have hms_eq : ∀ n (hN' : 1 ≤ err2N n),
      minSignalStrength (err2N n) hN' (err2r n) (C_tilde n) (gamma n) =
        (3 / 4 : ℝ) * (2 : ℝ) ^ (n + 2) := by
    intro n hN'
    have hconst : ∀ j, 1 ≤ j →
        C_tilde n j * √(min (segSpacing (err2r n) j) (segSpacing (err2r n) (j + 1)) : ℝ) /
            gamma n j = (3 / 4 : ℝ) * (2 : ℝ) ^ (n + 2) := by
      intro j hj1
      rw [hsp n j hj1, hsp n (j + 1) (by omega), min_self]
      have hsq : √((err2Delta n : ℕ) : ℝ) = (2 : ℝ) ^ (n + 2) := by
        have hid : ((err2Delta n : ℕ) : ℝ) = ((2 : ℝ) ^ (n + 2)) ^ 2 := by
          dsimp only [err2Delta]
          push_cast
          rw [← pow_mul, mul_comm (n + 2) 2, pow_mul]
          norm_num
        rw [hid, Real.sqrt_sq (by positivity)]
      dsimp only [C_tilde, gamma]
      rw [hsq]
      ring
    refine le_antisymm ?_ ?_
    · exact (minSignalStrength_le hN' (err2r n) (C_tilde n) (gamma n) le_rfl hN').trans_eq
        (hconst 1 le_rfl)
    · rw [minSignalStrength_def, Finset.le_inf'_iff]
      intro j hj
      exact (hconst j (Finset.mem_Icc.mp hj).1).ge
  have hsig_ge_of_false : ∀ n j (ω : Fin (err2T n) → Bool), ω ⟨0, by
      have := herr2T16 n; omega⟩ = false →
      3 / 4 ≤ L n (fun i ↦ segJump err2SegDist j (err2X n (i.val + 1) ω)) := by
    intro n j ω hω0
    dsimp only [L]
    rw [lInfMeanDominantNorm_apply]
    have hTpos : 0 < err2T n := by have := herr2T16 n; omega
    have hX1 : err2X n 1 ω = 0 := by
      have h1T : 1 ≤ err2T n := by omega
      simp [err2X, h1T, hω0]
    have hjump : |segJump err2SegDist j (err2X n (0 + 1) ω)| = 3 / 4 := by
      rw [Nat.zero_add, hX1, segJump_def]
      dsimp only [err2SegDist]
      have h1 : cdf (Measure.dirac (0 : ℝ)) 0 = 1 := by simp [TauCeti.Probability.cdf_dirac]
      have h2 : cdf ((1 / 4 : ℝ≥0∞) • Measure.dirac (0 : ℝ) +
          (3 / 4 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) 0 = 1 / 4 := by
        rw [err2_cdf_even]
        norm_num
      by_cases hj_odd : j % 2 = 1
      · have hj1 : ¬ ((j + 1) % 2 = 1) := by omega
        simp only [hj_odd, hj1, ↓reduceIte, h1, h2]
        norm_num
      · have hj1 : (j + 1) % 2 = 1 := by omega
        simp only [hj_odd, hj1, ↓reduceIte, h1, h2]
        norm_num
    have hle := le_ciSup
      (f := fun i : Fin (err2T n) ↦ |segJump err2SegDist j (err2X n (i.val + 1) ω)|)
      (Finite.bddAbove_range _) ⟨0, hTpos⟩
    exact hjump.ge.trans hle
  have hsig_zero : ∀ n j,
      (err2P n).real {ω | L n (fun i ↦ segJump err2SegDist j (err2X n (i.val + 1) ω)) <
        C_tilde n j / gamma n j} = 0 := by
    intro n j
    have hTpos : 0 < err2T n := by have := herr2T16 n; omega
    have hsub : {ω | L n (fun i ↦ segJump err2SegDist j (err2X n (i.val + 1) ω)) <
        C_tilde n j / gamma n j} ⊆ {ω : Fin (err2T n) → Bool | ω ⟨0, hTpos⟩ = true} := by
      intro ω hlt
      by_contra hfalse
      have hω0 : ω ⟨0, hTpos⟩ = false := Bool.eq_false_iff.mpr hfalse
      have hge := hsig_ge_of_false n j ω hω0
      rw [Set.mem_ofPred_eq] at hlt
      dsimp only [C_tilde, gamma] at hlt
      linarith
    have hmeas0 : err2P n {ω : Fin (err2T n) → Bool | ω ⟨0, hTpos⟩ = true} = 0 := by
      have hmp := (measurePreserving_eval (err2CoordMeasure n) ⟨0, hTpos⟩).measure_preimage
        (s := ({true} : Set Bool)) MeasurableSet.of_discrete.nullMeasurableSet
      have heq : ((fun ω : Fin (err2T n) → Bool ↦ ω ⟨0, hTpos⟩) ⁻¹' ({true} : Set Bool)) =
          {ω : Fin (err2T n) → Bool | ω ⟨0, hTpos⟩ = true} := rfl
      rw [← heq, err2P, hmp]
      simp [err2CoordMeasure]
    exact le_antisymm
      ((measureReal_mono (μ := err2P n) hsub).trans_eq (by simp [measureReal_def, hmeas0]))
      measureReal_nonneg
  have hlog_bound : ∀ n, √(Real.log (err2T n)) < √(6 * ((n + 3 : ℕ) : ℝ)) := fun n ↦
    Real.sqrt_lt_sqrt (Real.log_nonneg (by
      have := herr2T16 n; exact_mod_cast (by omega : 1 ≤ err2T n)))
      (log_err2T_lt n)
  have hmax_pos : 0 < max C₁ 4 := lt_of_lt_of_le (by norm_num) (le_max_right C₁ 4)
  have hbig1 := sqrt_six_mul_eventually_lt_pow ((4 / 3) * C_under) (by positivity)
  have hbig2 := sqrt_six_mul_eventually_lt_pow ((4 / (3 * C₂)) * max C₁ 4) (by positivity)
  have h6_pos : (0 : ℝ) < √6 := Real.sqrt_pos.mpr (by norm_num)
  have hbig3 := sqrt_six_mul_eventually_lt_pow ((4 * √6 / 3) * (max C₁ 4 + 4)) (by positivity)
  have hA1_ev : ∀ᶠ n in atTop, ∀ hN' : 1 ≤ err2N n,
      C_under * √(Real.log (err2T n)) ≤
        minSignalStrength (err2N n) hN' (err2r n) (C_tilde n) (gamma n) := by
    filter_upwards [hbig1] with n hn hN'
    rw [hms_eq n hN']
    have h1 := mul_lt_mul_of_pos_left (hlog_bound n) hCu
    linarith [hn]
  have hzeta_ev : ∀ᶠ n in atTop, ∀ hN' : 1 ≤ err2N n,
      C₁ * √(Real.log (err2T n)) ≤ zeta n ∧
        zeta n < C₂ * minSignalStrength (err2N n) hN' (err2r n) (C_tilde n) (gamma n) := by
    filter_upwards [hbig2] with n hn hN'
    refine ⟨mul_le_mul_of_nonneg_right (le_max_left C₁ 4) (Real.sqrt_nonneg _), ?_⟩
    rw [hms_eq n hN']
    dsimp only [zeta]
    have hlt1 : max C₁ 4 * √(Real.log (err2T n)) < max C₁ 4 * √(6 * ((n + 3 : ℕ) : ℝ)) :=
      mul_lt_mul_of_pos_left (hlog_bound n) hmax_pos
    have hlt2 : (4 / (3 * C₂)) * (max C₁ 4 * √(6 * ((n + 3 : ℕ) : ℝ))) < (2 : ℝ) ^ (n + 2) := by
      linarith
    have hmul := mul_lt_mul_of_pos_left hlt2 (by positivity : 0 < (3 / 4 : ℝ) * C₂)
    have hid : ((3 / 4 : ℝ) * C₂) * ((4 / (3 * C₂)) * (max C₁ 4 * √(6 * ((n + 3 : ℕ) : ℝ)))) =
        max C₁ 4 * √(6 * ((n + 3 : ℕ) : ℝ)) := by
      field_simp [hC₂.ne']
    rw [hid] at hmul
    linarith
  have hgood_bound : ∀ᶠ n in atTop, (err2P n).real {ω |
      (npidSorted (fun t ↦ err2X n t ω) (err2T n) (lam n) (zeta n) (L n)).length = err2N n ∧
      ∀ j, 1 ≤ j → j ≤ err2N n →
        ∀ hj : j - 1 < (npidSorted (fun t ↦ err2X n t ω) (err2T n) (lam n) (zeta n) (L n)).length,
          |(npidSorted (fun t ↦ err2X n t ω) (err2T n) (lam n) (zeta n) (L n))[j - 1]'hj -
            (err2r n j : ℝ)| / (gamma n j) ^ 2 ≤ d n} ≤
      2 / (err2T n : ℝ) + Real.exp (-(4 : ℝ) ^ (n + 3)) := by
    filter_upwards [hbig3] with n hn
    have hT16 : 16 ≤ err2T n := herr2T16 n
    have hTpos : 0 < err2T n := by omega
    have hT13 : 13 ≤ err2T n := by omega
    let GoodEvt := {ω : Fin (err2T n) → Bool |
      (npidSorted (fun t ↦ err2X n t ω) (err2T n) (lam n) (zeta n) (L n)).length = err2N n ∧
      ∀ j, 1 ≤ j → j ≤ err2N n →
        ∀ hj : j - 1 < (npidSorted (fun t ↦ err2X n t ω) (err2T n) (lam n) (zeta n) (L n)).length,
          |(npidSorted (fun t ↦ err2X n t ω) (err2T n) (lam n) (zeta n) (L n))[j - 1]'hj -
            (err2r n j : ℝ)| / (gamma n j) ^ 2 ≤ d n}
    let BadEmp : Set (Fin (err2T n) → Bool) :=
      {ω | ¬ GoodEmpiricalEvent (err2P n) (err2X n) (err2T n) ω}
    let BadOdd : Set (Fin (err2T n) → Bool) :=
      {ω | ∃ i : Fin (err2T n), (i.val / err2Delta n) % 2 = 0 ∧ ω i = true}
    let BadBlk : Set (Fin (err2T n) → Bool) := {ω | ∀ k : Fin (err2Count n), ∃ a : Fin (n + 1),
      ω ⟨(2 * k.val + 1) * err2Delta n + a.val, by
        have hk := k.isLt; have ha := a.isLt; have hlt := err2_n_add_one_lt_delta n
        dsimp only [err2T]; nlinarith⟩ = true}
    have hsub : GoodEvt ⊆ BadEmp ∪ (BadOdd ∪ BadBlk) := by
      intro ω hω_good
      by_cases hEmp : GoodEmpiricalEvent (err2P n) (err2X n) (err2T n) ω
      · by_cases hOdd : ∃ i : Fin (err2T n), (i.val / err2Delta n) % 2 = 0 ∧ ω i = true
        · exact Set.mem_union_right _ (Set.mem_union_left _ hOdd)
        · by_cases hBlk : ∀ k : Fin (err2Count n), ∃ a : Fin (n + 1),
              ω ⟨(2 * k.val + 1) * err2Delta n + a.val, by
                have hk := k.isLt; have ha := a.isLt; have hlt := err2_n_add_one_lt_delta n
                dsimp only [err2T]; nlinarith⟩ = true
          · exact Set.mem_union_right _ (Set.mem_union_right _ hBlk)
          · exfalso
            push Not at hOdd hBlk
            obtain ⟨k, hk_zero⟩ := hBlk
            have hω0 : ω ⟨0, hTpos⟩ = false := by
              have h := hOdd ⟨0, hTpos⟩ (by simp [Nat.zero_div])
              exact Bool.eq_false_iff.mpr h
            have hzeta4 : 4 * √(Real.log (err2T n)) ≤ zeta n :=
              mul_le_mul_of_nonneg_right (le_max_right C₁ 4) (Real.sqrt_nonneg _)
            have hsig_ok : ∀ j, 1 ≤ j → j ≤ err2N n →
                0 ≤ C_tilde n j ∧ 0 < gamma n j ∧
                C_tilde n j / gamma n j ≤
                  L n (fun i ↦ segJump err2SegDist j (err2X n (i.val + 1) ω)) ∧
                zeta n < (C_tilde n j * √(min (segSpacing (err2r n) j)
                  (segSpacing (err2r n) (j + 1)) : ℝ) / gamma n j) / √6 -
                  4 * √(Real.log (err2T n)) := by
              intro j hj1 _
              refine ⟨by norm_num [C_tilde], by norm_num [gamma], ?_, ?_⟩
              · simpa only [C_tilde, gamma, div_one] using hsig_ge_of_false n j ω hω0
              · rw [hsp n j hj1, hsp n (j + 1) (by omega), min_self]
                have hsq : √((err2Delta n : ℕ) : ℝ) = (2 : ℝ) ^ (n + 2) := by
                  have hid : ((err2Delta n : ℕ) : ℝ) = ((2 : ℝ) ^ (n + 2)) ^ 2 := by
                    dsimp only [err2Delta]
                    push_cast
                    rw [← pow_mul, mul_comm (n + 2) 2, pow_mul]
                    norm_num
                  rw [hid, Real.sqrt_sq (by positivity)]
                dsimp only [C_tilde, gamma, zeta]
                rw [div_one, hsq]
                have hlt1 : (max C₁ 4 + 4) * √(Real.log (err2T n)) <
                    (max C₁ 4 + 4) * √(6 * ((n + 3 : ℕ) : ℝ)) :=
                  mul_lt_mul_of_pos_left (hlog_bound n) (by positivity)
                have hlt2 : (4 * √6 / 3) * ((max C₁ 4 + 4) * √(6 * ((n + 3 : ℕ) : ℝ))) <
                    (2 : ℝ) ^ (n + 2) := by
                  linarith
                have hmul := mul_lt_mul_of_pos_left hlt2 (by positivity : 0 < (3 / (4 * √6) : ℝ))
                have hid : (3 / (4 * √6) : ℝ) *
                    ((4 * √6 / 3) * ((max C₁ 4 + 4) * √(6 * ((n + 3 : ℕ) : ℝ)))) =
                    (max C₁ 4 + 4) * √(6 * ((n + 3 : ℕ) : ℝ)) := by
                  field_simp [h6_pos.ne']
                rw [hid] at hmul
                have hrhs_eq : ((3 / 4 : ℝ) * (2 : ℝ) ^ (n + 2)) / √6 =
                    (3 / (4 * √6) : ℝ) * (2 : ℝ) ^ (n + 2) := by
                  ring
                rw [hrhs_eq]
                linarith
            obtain ⟨hlen, hiso⟩ := npidSorted_isolates_of_good (err2_isPiecewiseLaw n) (hN1 n)
              le_rfl (by rw [hminSp]; have := hδ16 n; omega)
              (L n) ω hEmp hzeta4 hsig_ok
            let j : ℕ := 2 * k.val + 1
            have hk_lt := k.isLt
            have hj1 : 1 ≤ j := by omega
            have hjN : j ≤ err2N n := by dsimp only [err2N]; omega
            obtain ⟨s_j, e_j, hscp, hagg_gt, hget⟩ := hiso j hj1 hjN
            have h0_lt_zeta : 0 < zeta n := by
              have hlog2 := two_lt_log_of_ge_sixteen' hT16
              have hsqrt0 : 0 < √(Real.log (err2T n)) := Real.sqrt_pos.mpr (by linarith)
              dsimp only [zeta]
              exact mul_pos hmax_pos hsqrt0
            have hpos_agg : 0 < aggregation (fun t ↦ err2X n t ω) (err2T n) s_j e_j (L n)
                (intervalArgmax (fun t ↦ err2X n t ω) (err2T n) s_j e_j (L n)) :=
              h0_lt_zeta.trans hagg_gt
            let b₀ : ℕ := err2r n j + (n + 1)
            have hs1 : 1 ≤ s_j := by
              have := hscp.1; dsimp only [err2r] at this; omega
            have hsb₀ : s_j ≤ b₀ := hscp.2.1.trans (Nat.le_add_right _ _)
            have heT : e_j ≤ err2T n := by
              have hmono := (err2_isPiecewiseLaw n).1.mono (by omega : j + 1 ≤ err2N n + 1) le_rfl
              rw [(err2_isPiecewiseLaw n).1.2.1] at hmono
              exact hscp.2.2.2.trans hmono
            have hbin : ∀ t ∈ Finset.Icc 1 (err2T n), err2X n t ω = 0 ∨ err2X n t ω = 1 := by
              intro t ht
              obtain ⟨ht1, htT⟩ := Finset.mem_Icc.mp ht
              simp only [err2X, ht1, htT, and_self, ↓reduceDIte]
              cases ω ⟨t - 1, by omega⟩ <;> simp
            have hX1 : err2X n 1 ω = 0 := by
              have h1T : 1 ≤ err2T n := by omega
              simp [err2X, h1T, hω0]
            have hzero_run : ∀ t ∈ Finset.Icc s_j b₀, err2X n t ω = 0 := by
              intro t ht
              obtain ⟨hts, htb⟩ := Finset.mem_Icc.mp ht
              have ht1 : 1 ≤ t := hs1.trans hts
              have htT : t ≤ err2T n := by
                have hltδ := err2_n_add_one_lt_delta n
                have hj_val : j = 2 * k.val + 1 := rfl
                dsimp only [b₀, err2r, err2T] at htb ⊢
                rw [hj_val] at htb
                nlinarith
              by_cases htr : t ≤ err2r n j
              · have hdiv_eq : (t - 1) / err2Delta n = 2 * k.val := by
                  have hlo : (2 * k.val) * err2Delta n ≤ t - 1 := by
                    have hscp1 : (j - 1) * err2Delta n < s_j := hscp.1
                    have hj_sub : j - 1 = 2 * k.val := by dsimp only [j]; omega
                    rw [hj_sub] at hscp1
                    omega
                  have hhi : t - 1 < (2 * k.val) * err2Delta n + err2Delta n := by
                    have htr' : t ≤ (2 * k.val + 1) * err2Delta n := htr
                    have hid : (2 * k.val + 1) * err2Delta n =
                        (2 * k.val) * err2Delta n + err2Delta n := by ring
                    omega
                  have hdecomp : t - 1 =
                      (t - 1 - (2 * k.val) * err2Delta n) + (2 * k.val) * err2Delta n := by
                    omega
                  rw [hdecomp, Nat.add_mul_div_right _ _ (by have := hδ16 n; omega),
                    Nat.div_eq_of_lt (by omega), zero_add]
                have hmod : ((⟨t - 1, by omega⟩ : Fin (err2T n)).val / err2Delta n) % 2 = 0 := by
                  simp [hdiv_eq]
                have hωt : ω ⟨t - 1, by omega⟩ = false := Bool.eq_false_iff.mpr (hOdd _ hmod)
                simp [err2X, ht1, htT, hωt]
              · push Not at htr
                let a : Fin (n + 1) := ⟨t - (err2r n j + 1), by dsimp only [b₀] at htb; omega⟩
                have hidx_val : ((2 * k.val + 1) * err2Delta n + a.val) = t - 1 := by
                  have htr' : (2 * k.val + 1) * err2Delta n < t := htr
                  have ha_eq : a.val = t - ((2 * k.val + 1) * err2Delta n + 1) := rfl
                  omega
                have hω_a : ω ⟨t - 1, by omega⟩ = false := by
                  have hfalse := hk_zero a
                  have hfin : (⟨t - 1, by omega⟩ : Fin (err2T n)) =
                      ⟨(2 * k.val + 1) * err2Delta n + a.val, by
                        have ha := a.isLt; have hlt := err2_n_add_one_lt_delta n
                        dsimp only [err2T]; nlinarith⟩ := Fin.ext hidx_val.symm
                  rw [hfin]
                  exact Bool.eq_false_iff.mpr hfalse
                simp [err2X, ht1, htT, hω_a]
            obtain ⟨_, hb₀_le⟩ := intervalArgmax_ge_of_all_zero_prefix hTpos hs1 hsb₀ heT hbin hX1
              hzero_run hpos_agg
            have hj_lt : j - 1 < (npidSorted (fun t ↦ err2X n t ω) (err2T n) (lam n)
                (zeta n) (L n)).length := by
              rw [hω_good.1]
              omega
            have hbound := hω_good.2 j hj1 hjN hj_lt
            rw [hget hj_lt] at hbound
            dsimp only [gamma, d] at hbound
            rw [one_pow, div_one, abs_of_nonneg (by
              have : (err2r n j : ℝ) ≤
                  (intervalArgmax (fun t ↦ err2X n t ω) (err2T n) s_j e_j (L n) : ℝ) := by
                exact_mod_cast (Nat.le_add_right (err2r n j) (n + 1)).trans hb₀_le
              linarith)] at hbound
            have hge_n1 : ((n + 1 : ℕ) : ℝ) ≤
                (intervalArgmax (fun t ↦ err2X n t ω) (err2T n) s_j e_j (L n) : ℝ) -
                  (err2r n j : ℝ) := by
              have : err2r n j + (n + 1) ≤
                  intervalArgmax (fun t ↦ err2X n t ω) (err2T n) s_j e_j (L n) := hb₀_le
              have hcast : (err2r n j : ℝ) + ((n + 1 : ℕ) : ℝ) ≤
                  (intervalArgmax (fun t ↦ err2X n t ω) (err2T n) s_j e_j (L n) : ℝ) := by
                exact_mod_cast this
              linarith
            push_cast at hge_n1
            linarith
      · exact Set.mem_union_left _ hEmp
    have hEmp_le : (err2P n).real BadEmp ≤ 2 / (err2T n : ℝ) :=
      measureReal_not_goodEmpiricalEvent_le (err2_isPiecewiseLaw n) hT13
    have hOdd_eq : (err2P n).real BadOdd = 0 := err2_all_odd_zero_prob n
    have hBlk_le : (err2P n).real BadBlk ≤ Real.exp (-(4 : ℝ) ^ (n + 3)) :=
      err2_block_all_fail_prob_le n
    calc (err2P n).real GoodEvt
        ≤ (err2P n).real (BadEmp ∪ (BadOdd ∪ BadBlk)) := measureReal_mono (μ := err2P n) hsub
      _ ≤ (err2P n).real BadEmp + ((err2P n).real BadOdd + (err2P n).real BadBlk) :=
          (measureReal_union_le (μ := err2P n) _ _).trans
            (add_le_add le_rfl (measureReal_union_le (μ := err2P n) _ _))
      _ ≤ 2 / (err2T n : ℝ) + Real.exp (-(4 : ℝ) ^ (n + 3)) := by linarith
  have hpow4 : Tendsto (fun n : ℕ ↦ (4 : ℝ) ^ (n + 2)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4)).comp
      (tendsto_add_atTop_nat 2)
  have hminSp_atTop : Tendsto (fun n ↦ (minSpacing (err2N n) (err2r n) : ℝ)) atTop atTop := by
    simpa only [hminSp, err2Delta, Nat.cast_pow, Nat.cast_ofNat] using hpow4
  have hT_atTop : Tendsto (fun n ↦ (err2T n : ℝ)) atTop atTop := by
    have hle : ∀ n : ℕ, (4 : ℝ) ^ (n + 2) ≤ (err2T n : ℝ) := fun n ↦ by
      dsimp only [err2T, err2Delta, err2Count]
      exact_mod_cast Nat.le_mul_of_pos_left (4 ^ (n + 2)) (by omega)
    exact tendsto_atTop_mono hle hpow4
  have hsig_tendsto : Tendsto (fun n ↦ ∑ j ∈ Finset.Icc 1 (err2N n),
      (err2P n).real {ω | L n (fun i ↦ segJump err2SegDist j (err2X n (i.val + 1) ω)) <
        C_tilde n j / gamma n j}) atTop (𝓝 0) := by
    have hsum0 : ∀ n, ∑ j ∈ Finset.Icc 1 (err2N n),
        (err2P n).real {ω | L n (fun i ↦ segJump err2SegDist j (err2X n (i.val + 1) ω)) <
          C_tilde n j / gamma n j} = 0 := fun n ↦
      Finset.sum_eq_zero fun j _ ↦ hsig_zero n j
    simpa only [hsum0] using tendsto_const_nhds
  have herr_tendsto : Tendsto (fun n ↦ 2 / (err2T n : ℝ) + Real.exp (-(4 : ℝ) ^ (n + 3)))
      atTop (𝓝 0) := by
    have hT_inv : Tendsto (fun n ↦ 2 / (err2T n : ℝ)) atTop (𝓝 0) := by
      have h0 := (tendsto_inv_atTop_zero.comp hT_atTop).const_mul (2 : ℝ)
      simpa only [mul_zero, Function.comp_def, div_eq_mul_inv] using h0
    have h4_atTop : Tendsto (fun n : ℕ ↦ (4 : ℝ) ^ (n + 3)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4)).comp
        (tendsto_add_atTop_nat 3)
    have hexp_zero : Tendsto (fun n ↦ Real.exp (-(4 : ℝ) ^ (n + 3))) atTop (𝓝 0) := by
      simpa only [Function.comp_def] using
        Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp h4_atTop)
    simpa only [add_zero] using hT_inv.add hexp_zero
  refine ⟨fun n ↦ inferInstance, err2_isPiecewiseLaw, hT_atTop, hminSp_atTop,
    fun n ↦ ⟨hN1 n, le_rfl, by change 3 * 1 ≤ _; rw [hminSp]; have := hδ16 n; omega⟩,
    hsig_tendsto, hA1_ev, hzeta_ev, tendsto_natCast_atTop_atTop,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr_tendsto
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) hgood_bound⟩

end ErratumGrowingN

end Papers.arxiv_2504_21379

end
