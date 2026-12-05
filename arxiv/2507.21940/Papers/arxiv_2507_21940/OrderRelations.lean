module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Néstor Jara, Claudio A. Gallegos, "The
   interplay of $μ$-dichotomy, bounded growth, and spectral properties via growth rate
   comparisons", arXiv:2507.21940, https://arxiv.org/abs/2507.21940. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21940.WeakComparisons
import Mathlib.Analysis.Calculus.MeanValue


/-!
# Order Relations on Growth Rates

Order-theoretic structure on discrete and continuous growth rates induced by $\prec$ and $\ll$:
non-antisymmetry witnesses for weak comparison, almost-faster and almost-slower relations
($\mu \succdot \omega$ and $\omega \precdot \mu$), positive-exponent characterizations, universal
equivalence $\omega \precdot \mu \iff \mu \succdot \omega$ for positive functions, composition with
$\ll$, bundled containers (`DiscreteGrowthRate`, `ContGrowthRate`), equivalence relations ($\sim$,
$\approx$), quotient partial orders on $\mathcal{G}/\sim$ and $\mathcal{G}/\approx$, comparison
invariance laws, and concrete Section 5 separation examples under standard Lean axioms.

## Main declarations

- Non-antisymmetry of weak comparisons (`discreteAltExpZRate`,
  `not_antisymmetric_isDiscreteWeaklyFaster`, `contAltExpRate`,
  `not_antisymmetric_isContWeaklyFaster`).
- Almost-faster/slower relations (`IsDiscreteAlmostFaster`, `IsDiscreteAlmostSlower`,
  `IsContAlmostFaster`, `IsContAlmostSlower`), positive-exponent characterizations (`*_iff_pos`),
  preorder laws, weak-comparison implications, and universal equivalences
  (`isDiscreteAlmostSlower_iff_almostFaster`, `isContAlmostSlower_iff_almostFaster`).
- Composition lemmas (`isDiscreteFaster_of_faster_of_almostSlower`,
  `isDiscreteFaster_of_almostFaster_of_faster`, `isContFaster_of_faster_of_almostSlower`,
  `isContFaster_of_almostFaster_of_faster`).
- Bundled growth rates (`DiscreteGrowthRate`, `ContGrowthRate`), equivalences
  (`IsDiscreteWeakEquiv`, `IsDiscreteEquiv`, `IsContWeakEquiv`, `IsContEquiv`), preorders
  (`IsDiscreteTripleLE`, `IsContTripleLE`), quotient partial orders (`DiscreteWeakQuot`,
  `DiscreteEquivQuot`, `ContWeakQuot`, `ContEquivQuot`), and comparison invariance
  (`isDiscreteEquiv_faster_slower_iff`, `isContEquiv_faster_slower_iff`,
  `isDiscreteTripleLE_faster_slower`, `isContTripleLE_faster_slower`).
- Section 5 examples: `existsUnique_root_contCubeExpRate_eq_contPolyRate`,
  `piecewiseCubePolyRate`, `isContEquiv_exp_three_mul`, `not_isContWeakEquiv_exp_three_mul`,
  `isDiscreteEquiv_rpow`, `not_isDiscreteWeakEquiv_rpow`, `isContEquiv_rpow`,
  `not_isContWeakEquiv_rpow`, and `discreteExpQuadSepRate`.

## Source correspondence

Corresponds to the order-theoretic portion of Section 5 (`manuscript.tex:1074-1203`) of
`arXiv:2507.21940`: non-antisymmetry of $\prec$ (`manuscript.tex:1079`), Def. `\ref{almostfaster}`
(`1083-1099`), Lem. `\ref{903}` (`1103-1142`), Def. `\ref{equivalences}` (`1152-1158`),
examples (`1160-1174`), and Prop. `\ref{909}` & Corollary (`1178-1202`).

## Formalization Notes

- Section 5 (`manuscript.tex:1099`) states that $\omega \precdot \mu \iff \mu \succdot \omega$
  fails for Definition `\ref{almostfaster}` because the parameters are selected in different
  orders. For all positive functions $\mu, \omega$ (and in particular all discrete and continuous
  growth rates), both directions hold by positive-power rescaling from exponent $-1$; see
  `isDiscreteAlmostSlower_iff_almostFaster` and `isContAlmostSlower_iff_almostFaster`.
-/

@[expose] public section

open Dynamics Filter Function Set
open scoped Topology

namespace Papers.arxiv_2507_21940

/-! ### 1. Non-antisymmetry of weak comparisons -/

section NonAntisymmetry

private lemma ratio_bounds_of_factor {ι : Type*} {f g c : ι → ℝ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hg : ∀ i, 0 < g i)
    (hfg : ∀ i, f i = c i * g i) (hcb : ∀ i, a ≤ c i ∧ c i ≤ b) (k n : ι) :
    (a / b) * (g k / g n) ≤ f k / f n ∧ f k / f n ≤ (b / a) * (g k / g n) := by
  have hck := hcb k
  have hcn := hcb n
  have hcr : a / b ≤ c k / c n ∧ c k / c n ≤ b / a :=
    ⟨div_le_div₀ (ha.le.trans hck.1) hck.1 (ha.trans_le hcn.1) hcn.2,
     div_le_div₀ hb.le hck.2 ha hcn.1⟩
  have hgnn : 0 ≤ g k / g n := (_root_.div_pos (hg k) (hg n)).le
  rw [show f k / f n = (c k / c n) * (g k / g n) by rw [hfg k, hfg n]; ring]
  exact ⟨mul_le_mul_of_nonneg_right hcr.1 hgnn, mul_le_mul_of_nonneg_right hcr.2 hgnn⟩

/-- Modified discrete exponential rate equal to `1` at `0` and `2 * exp k` for `k ≠ 0`, witnessing
non-antisymmetry of `IsDiscreteWeaklyFaster` against `discreteExpZRate`. -/
noncomputable def discreteAltExpZRate (k : ℤ) : ℝ :=
  if k = 0 then 1 else 2 * discreteExpZRate k

lemma discreteAltExpZRate_def (k : ℤ) :
    discreteAltExpZRate k = if k = 0 then 1 else 2 * discreteExpZRate k := rfl

@[simp, grind =] lemma discreteAltExpZRate_zero : discreteAltExpZRate 0 = 1 := by
  simp [discreteAltExpZRate_def]

@[simp, grind =] lemma discreteAltExpZRate_of_ne_zero {k : ℤ} (hk : k ≠ 0) :
    discreteAltExpZRate k = 2 * discreteExpZRate k := by simp [discreteAltExpZRate_def, hk]

private lemma two_lt_exp_one : (2 : ℝ) < Real.exp 1 := by
  have hsum := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat] at hsum
  linarith

/-- `discreteAltExpZRate` is a two-sided discrete growth rate on `ℤ`. -/
theorem isTwoSidedDiscreteGrowthRate_discreteAltExpZRate :
    IsTwoSidedDiscreteGrowthRate discreteAltExpZRate := by
  have he := isTwoSidedDiscreteGrowthRate_discreteExpZRate
  have hneg1 : 2 * discreteExpZRate (-1) < 1 := by
    rw [discreteExpZRate_apply, Int.cast_neg, Int.cast_one, Real.exp_neg, ← div_eq_mul_inv,
      div_lt_one (Real.exp_pos 1)]
    exact two_lt_exp_one
  refine ⟨fun k ↦ ?_, discreteAltExpZRate_zero, fun m n hmn ↦ ?_, ?_, ?_⟩
  · by_cases hk : k = 0
    · simp [hk]
    · rw [discreteAltExpZRate_of_ne_zero hk]; exact mul_pos (by norm_num) (he.pos k)
  · rcases lt_trichotomy m 0 with hm | rfl | hm <;> rcases lt_trichotomy n 0 with hn | rfl | hn
    · simp only [discreteAltExpZRate_of_ne_zero hm.ne, discreteAltExpZRate_of_ne_zero hn.ne]
      exact mul_le_mul_of_nonneg_left (he.le_of_le hmn) (by norm_num)
    · rw [discreteAltExpZRate_of_ne_zero hm.ne, discreteAltExpZRate_zero]
      exact (mul_le_mul_of_nonneg_left (he.le_of_le (by omega : m ≤ -1)) (by norm_num)).trans
        hneg1.le
    · rw [discreteAltExpZRate_of_ne_zero hm.ne, discreteAltExpZRate_of_ne_zero hn.ne']
      exact (mul_le_mul_of_nonneg_left (he.le_of_le (by omega : m ≤ -1)) (by norm_num)).trans
        (hneg1.le.trans (by linarith [he.one_le_of_nonneg hn.le]))
    · omega
    · simp
    · rw [discreteAltExpZRate_zero, discreteAltExpZRate_of_ne_zero hn.ne']
      linarith [he.one_le_of_nonneg hn.le]
    · omega
    · omega
    · simp only [discreteAltExpZRate_of_ne_zero hm.ne', discreteAltExpZRate_of_ne_zero hn.ne']
      exact mul_le_mul_of_nonneg_left (he.le_of_le hmn) (by norm_num)
  · refine (he.tendsto_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℤ)] with k hk
    exact (discreteAltExpZRate_of_ne_zero (by omega)).symm
  · have h0 : Tendsto (fun k : ℤ ↦ 2 * discreteExpZRate k) atBot (𝓝 0) := by
      simpa using he.tendsto_atBot.const_mul 2
    refine h0.congr' ?_
    filter_upwards [eventually_le_atBot (-1 : ℤ)] with k hk
    exact (discreteAltExpZRate_of_ne_zero (by omega)).symm

private lemma discreteAltExpZRate_ratio_bounds (k n : ℤ) :
    (1 / 2 : ℝ) * (discreteExpZRate k / discreteExpZRate n) ≤
        discreteAltExpZRate k / discreteAltExpZRate n ∧
      discreteAltExpZRate k / discreteAltExpZRate n ≤
        2 * (discreteExpZRate k / discreteExpZRate n) := by
  have h := ratio_bounds_of_factor (f := discreteAltExpZRate) (g := discreteExpZRate)
    (c := fun j : ℤ ↦ if j = 0 then (1 : ℝ) else 2) (a := (1 : ℝ)) (b := (2 : ℝ))
    zero_lt_one (by norm_num) isTwoSidedDiscreteGrowthRate_discreteExpZRate.pos
    (fun j ↦ by by_cases hj : j = 0 <;> simp [hj])
    (fun j ↦ by by_cases hj : j = 0 <;> simp [hj]) k n
  norm_num at h
  exact h

/-- `discreteAltExpZRate` is weakly faster than `discreteExpZRate`. -/
theorem isDiscreteWeaklyFaster_discreteAltExpZRate_exp :
    IsDiscreteWeaklyFaster discreteAltExpZRate discreteExpZRate :=
  (isDiscreteWeaklyFaster_iff_exists_mul_div_le
    isTwoSidedDiscreteGrowthRate_discreteAltExpZRate
    isTwoSidedDiscreteGrowthRate_discreteExpZRate).mpr
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩,
      fun k n _ ↦ (discreteAltExpZRate_ratio_bounds k n).1⟩

/-- `discreteExpZRate` is weakly faster than `discreteAltExpZRate`. -/
theorem isDiscreteWeaklyFaster_exp_discreteAltExpZRate :
    IsDiscreteWeaklyFaster discreteExpZRate discreteAltExpZRate :=
  (isDiscreteWeaklyFaster_iff_exists_mul_div_le
    isTwoSidedDiscreteGrowthRate_discreteExpZRate
    isTwoSidedDiscreteGrowthRate_discreteAltExpZRate).mpr
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩,
      fun k n _ ↦ by linarith [(discreteAltExpZRate_ratio_bounds k n).2]⟩

/-- `discreteAltExpZRate` is distinct from `discreteExpZRate`. -/
theorem discreteAltExpZRate_ne_exp : discreteAltExpZRate ≠ discreteExpZRate := fun h ↦ by
  have h1 := congrFun h 1
  rw [discreteAltExpZRate_of_ne_zero one_ne_zero] at h1
  linarith [isTwoSidedDiscreteGrowthRate_discreteExpZRate.pos 1]

/-- Discrete weak comparison is not antisymmetric on two-sided discrete growth rates. -/
theorem not_antisymmetric_isDiscreteWeaklyFaster :
    ∃ μ₁ μ₂ : ℤ → ℝ,
      IsTwoSidedDiscreteGrowthRate μ₁ ∧ IsTwoSidedDiscreteGrowthRate μ₂ ∧
      IsDiscreteWeaklyFaster μ₁ μ₂ ∧ IsDiscreteWeaklyFaster μ₂ μ₁ ∧ μ₁ ≠ μ₂ :=
  ⟨discreteAltExpZRate, discreteExpZRate,
    isTwoSidedDiscreteGrowthRate_discreteAltExpZRate,
    isTwoSidedDiscreteGrowthRate_discreteExpZRate,
    isDiscreteWeaklyFaster_discreteAltExpZRate_exp,
    isDiscreteWeaklyFaster_exp_discreteAltExpZRate, discreteAltExpZRate_ne_exp⟩

/-- Modified continuous exponential rate equal to `1` at `0`, `2 * exp t` for `t > 0`, and
`exp t / 2` for `t < 0`, witnessing non-antisymmetry of `IsContWeaklyFaster`. -/
noncomputable def contAltExpRate (t : ℝ) : ℝ :=
  if t = 0 then 1 else if 0 < t then 2 * Real.exp t else Real.exp t / 2

lemma contAltExpRate_def (t : ℝ) :
    contAltExpRate t = if t = 0 then 1 else if 0 < t then 2 * Real.exp t else Real.exp t / 2 :=
  rfl

@[simp, grind =] lemma contAltExpRate_zero : contAltExpRate 0 = 1 := by simp [contAltExpRate_def]

@[simp, grind =] lemma contAltExpRate_of_pos {t : ℝ} (ht : 0 < t) :
    contAltExpRate t = 2 * Real.exp t := by simp [contAltExpRate_def, ht.ne', ht]

@[simp, grind =] lemma contAltExpRate_of_neg {t : ℝ} (ht : t < 0) :
    contAltExpRate t = Real.exp t / 2 := by
  simp [contAltExpRate_def, ht.ne, not_lt.mpr ht.le]

/-- `contAltExpRate` is a continuous growth rate on `ℝ`. -/
theorem isContGrowthRate_contAltExpRate : IsContGrowthRate contAltExpRate := by
  refine ⟨fun t ↦ ?_, contAltExpRate_zero, fun s t hst ↦ ?_, ?_, ?_⟩
  · rcases lt_trichotomy t 0 with ht | rfl | ht
    · rw [contAltExpRate_of_neg ht]; exact half_pos (Real.exp_pos t)
    · simp
    · rw [contAltExpRate_of_pos ht]; exact mul_pos (by norm_num) (Real.exp_pos t)
  · rcases lt_trichotomy s 0 with hs | rfl | hs <;> rcases lt_trichotomy t 0 with ht | rfl | ht
    · rw [contAltExpRate_of_neg hs, contAltExpRate_of_neg ht]
      exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hst) (by norm_num)
    · rw [contAltExpRate_of_neg hs, contAltExpRate_zero]; linarith [Real.exp_le_one_iff.mpr hs.le]
    · rw [contAltExpRate_of_neg hs, contAltExpRate_of_pos ht]
      linarith [Real.exp_le_one_iff.mpr hs.le, Real.one_le_exp ht.le]
    · linarith
    · simp
    · rw [contAltExpRate_zero, contAltExpRate_of_pos ht]; linarith [Real.one_le_exp ht.le]
    · linarith
    · linarith
    · rw [contAltExpRate_of_pos hs, contAltExpRate_of_pos ht]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hst) (by norm_num)
  · refine (Real.tendsto_exp_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (contAltExpRate_of_pos ht).symm
  · have h0 : Tendsto (fun t : ℝ ↦ Real.exp t / 2) atBot (𝓝 0) := by
      simpa using Real.tendsto_exp_atBot.div_const 2
    refine h0.congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
    exact (contAltExpRate_of_neg ht).symm

private lemma contAltExpRate_ratio_bounds (t s : ℝ) :
    (1 / 4 : ℝ) * (Real.exp t / Real.exp s) ≤ contAltExpRate t / contAltExpRate s ∧
      contAltExpRate t / contAltExpRate s ≤ 4 * (Real.exp t / Real.exp s) := by
  have h := ratio_bounds_of_factor (f := contAltExpRate) (g := Real.exp)
    (c := fun u : ℝ ↦ if u = 0 then (1 : ℝ) else if 0 < u then 2 else 1 / 2)
    (a := (1 / 2 : ℝ)) (b := (2 : ℝ)) (by norm_num) (by norm_num) Real.exp_pos
    (fun u ↦ by
      rcases lt_trichotomy u 0 with hu | rfl | hu
      · rw [contAltExpRate_of_neg hu]; simp [hu.ne, not_lt.mpr hu.le]; ring
      · simp
      · rw [contAltExpRate_of_pos hu]; simp [hu.ne', hu])
    (fun u ↦ by
      rcases lt_trichotomy u 0 with hu | rfl | hu
      · simp [hu.ne, not_lt.mpr hu.le]; norm_num
      · simp; norm_num
      · simp [hu.ne', hu]; norm_num) t s
  norm_num at h
  exact h

/-- `contAltExpRate` is weakly faster than `Real.exp`. -/
theorem isContWeaklyFaster_contAltExpRate_exp : IsContWeaklyFaster contAltExpRate Real.exp :=
  (isContWeaklyFaster_iff_exists_mul_div_le
    isContGrowthRate_contAltExpRate isContGrowthRate_exp).mpr
    ⟨1 / 4, ⟨by norm_num, by norm_num⟩, fun t s _ ↦ (contAltExpRate_ratio_bounds t s).1⟩

/-- `Real.exp` is weakly faster than `contAltExpRate`. -/
theorem isContWeaklyFaster_exp_contAltExpRate : IsContWeaklyFaster Real.exp contAltExpRate :=
  (isContWeaklyFaster_iff_exists_mul_div_le
    isContGrowthRate_exp isContGrowthRate_contAltExpRate).mpr
    ⟨1 / 4, ⟨by norm_num, by norm_num⟩,
      fun t s _ ↦ by linarith [(contAltExpRate_ratio_bounds t s).2]⟩

/-- `contAltExpRate` is distinct from `Real.exp`. -/
theorem contAltExpRate_ne_exp : contAltExpRate ≠ Real.exp := fun h ↦ by
  have h1 := congrFun h 1
  rw [contAltExpRate_of_pos zero_lt_one] at h1
  linarith [Real.exp_pos 1]

/-- Continuous weak comparison is not antisymmetric on continuous growth rates. -/
theorem not_antisymmetric_isContWeaklyFaster :
    ∃ μ₁ μ₂ : ℝ → ℝ,
      IsContGrowthRate μ₁ ∧ IsContGrowthRate μ₂ ∧
      IsContWeaklyFaster μ₁ μ₂ ∧ IsContWeaklyFaster μ₂ μ₁ ∧ μ₁ ≠ μ₂ :=
  ⟨contAltExpRate, Real.exp,
    isContGrowthRate_contAltExpRate, isContGrowthRate_exp,
    isContWeaklyFaster_contAltExpRate_exp, isContWeaklyFaster_exp_contAltExpRate,
    contAltExpRate_ne_exp⟩

end NonAntisymmetry

/-! ### 2. Almost-faster and almost-slower comparisons -/

section AlmostComparisons

/-- Discrete almost-faster comparison `μ ⋗ ω`: for every `α' < 0`, there exist `M ≥ 1` and
`α < 0` such that `(μ k / μ n)^α ≤ M * (ω k / ω n)^α'` for all `n ≤ k`. -/
def IsDiscreteAlmostFaster (μ ω : ℤ → ℝ) : Prop :=
  ∀ α' : ℝ, α' < 0 → ∃ M α : ℝ, 1 ≤ M ∧ α < 0 ∧
    ∀ k n : ℤ, n ≤ k → (μ k / μ n) ^ α ≤ M * (ω k / ω n) ^ α'
lemma isDiscreteAlmostFaster_def (μ ω : ℤ → ℝ) :
    IsDiscreteAlmostFaster μ ω = (∀ α' : ℝ, α' < 0 → ∃ M α : ℝ, 1 ≤ M ∧ α < 0 ∧
      ∀ k n : ℤ, n ≤ k → (μ k / μ n) ^ α ≤ M * (ω k / ω n) ^ α') := rfl
@[simp, grind =] lemma isDiscreteAlmostFaster_iff {μ ω : ℤ → ℝ} :
    IsDiscreteAlmostFaster μ ω ↔ ∀ α' : ℝ, α' < 0 → ∃ M α : ℝ, 1 ≤ M ∧ α < 0 ∧
      ∀ k n : ℤ, n ≤ k → (μ k / μ n) ^ α ≤ M * (ω k / ω n) ^ α' := Iff.rfl

/-- Discrete almost-slower comparison `ω ⋖ μ`: for every `α < 0`, there exist `M ≥ 1` and
`α' < 0` such that `(μ k / μ n)^α ≤ M * (ω k / ω n)^α'` for all `n ≤ k`. -/
def IsDiscreteAlmostSlower (ω μ : ℤ → ℝ) : Prop :=
  ∀ α : ℝ, α < 0 → ∃ M α' : ℝ, 1 ≤ M ∧ α' < 0 ∧
    ∀ k n : ℤ, n ≤ k → (μ k / μ n) ^ α ≤ M * (ω k / ω n) ^ α'
lemma isDiscreteAlmostSlower_def (ω μ : ℤ → ℝ) :
    IsDiscreteAlmostSlower ω μ = (∀ α : ℝ, α < 0 → ∃ M α' : ℝ, 1 ≤ M ∧ α' < 0 ∧
      ∀ k n : ℤ, n ≤ k → (μ k / μ n) ^ α ≤ M * (ω k / ω n) ^ α') := rfl
@[simp, grind =] lemma isDiscreteAlmostSlower_iff {ω μ : ℤ → ℝ} :
    IsDiscreteAlmostSlower ω μ ↔ ∀ α : ℝ, α < 0 → ∃ M α' : ℝ, 1 ≤ M ∧ α' < 0 ∧
      ∀ k n : ℤ, n ≤ k → (μ k / μ n) ^ α ≤ M * (ω k / ω n) ^ α' := Iff.rfl

/-- Continuous almost-faster comparison `μ ⋗ ω`: for every `α' < 0`, there exist `M ≥ 1` and
`α < 0` such that `(μ t / μ s)^α ≤ M * (ω t / ω s)^α'` for all `s ≤ t`. -/
def IsContAlmostFaster (μ ω : ℝ → ℝ) : Prop :=
  ∀ α' : ℝ, α' < 0 → ∃ M α : ℝ, 1 ≤ M ∧ α < 0 ∧
    ∀ t s : ℝ, s ≤ t → (μ t / μ s) ^ α ≤ M * (ω t / ω s) ^ α'
lemma isContAlmostFaster_def (μ ω : ℝ → ℝ) :
    IsContAlmostFaster μ ω = (∀ α' : ℝ, α' < 0 → ∃ M α : ℝ, 1 ≤ M ∧ α < 0 ∧
      ∀ t s : ℝ, s ≤ t → (μ t / μ s) ^ α ≤ M * (ω t / ω s) ^ α') := rfl
@[simp, grind =] lemma isContAlmostFaster_iff {μ ω : ℝ → ℝ} :
    IsContAlmostFaster μ ω ↔ ∀ α' : ℝ, α' < 0 → ∃ M α : ℝ, 1 ≤ M ∧ α < 0 ∧
      ∀ t s : ℝ, s ≤ t → (μ t / μ s) ^ α ≤ M * (ω t / ω s) ^ α' := Iff.rfl

/-- Continuous almost-slower comparison `ω ⋖ μ`: for every `α < 0`, there exist `M ≥ 1` and
`α' < 0` such that `(μ t / μ s)^α ≤ M * (ω t / ω s)^α'` for all `s ≤ t`. -/
def IsContAlmostSlower (ω μ : ℝ → ℝ) : Prop :=
  ∀ α : ℝ, α < 0 → ∃ M α' : ℝ, 1 ≤ M ∧ α' < 0 ∧
    ∀ t s : ℝ, s ≤ t → (μ t / μ s) ^ α ≤ M * (ω t / ω s) ^ α'
lemma isContAlmostSlower_def (ω μ : ℝ → ℝ) :
    IsContAlmostSlower ω μ = (∀ α : ℝ, α < 0 → ∃ M α' : ℝ, 1 ≤ M ∧ α' < 0 ∧
      ∀ t s : ℝ, s ≤ t → (μ t / μ s) ^ α ≤ M * (ω t / ω s) ^ α') := rfl
@[simp, grind =] lemma isContAlmostSlower_iff {ω μ : ℝ → ℝ} :
    IsContAlmostSlower ω μ ↔ ∀ α : ℝ, α < 0 → ∃ M α' : ℝ, 1 ≤ M ∧ α' < 0 ∧
      ∀ t s : ℝ, s ≤ t → (μ t / μ s) ^ α ≤ M * (ω t / ω s) ^ α' := Iff.rfl

private lemma div_rpow_eq_symm_neg_ord {a b p : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a / b) ^ p = (b / a) ^ (-p) := by
  have hba : 0 ≤ b / a := (_root_.div_pos hb ha).le
  rw [← inv_div b a, Real.inv_rpow hba, ← Real.rpow_neg hba]

private lemma almost_pos_iff_forall_neg {ι : Type*} [Preorder ι] {f g : ι → ℝ}
    (hf : ∀ i, 0 < f i) (hg : ∀ i, 0 < g i) :
    (∀ α' : ℝ, α' < 0 → ∃ M α : ℝ, 1 ≤ M ∧ α < 0 ∧ ∀ k n : ι, n ≤ k →
      (f k / f n) ^ α ≤ M * (g k / g n) ^ α') ↔
    (∀ β' : ℝ, 0 < β' → ∃ M β : ℝ, 1 ≤ M ∧ 0 < β ∧ ∀ k n : ι, k ≤ n →
      (f k / f n) ^ β ≤ M * (g k / g n) ^ β') := by
  constructor
  · intro h β' hβ'
    obtain ⟨M, α, hM, hα, hbd⟩ := h (-β') (neg_lt_zero.mpr hβ')
    refine ⟨M, -α, hM, neg_pos.mpr hα, fun k n hkn ↦ ?_⟩
    rw [div_rpow_eq_symm_neg_ord (hf k) (hf n), div_rpow_eq_symm_neg_ord (hg k) (hg n), neg_neg]
    exact hbd n k hkn
  · intro h α' hα'
    obtain ⟨M, β, hM, hβ, hbd⟩ := h (-α') (neg_pos.mpr hα')
    refine ⟨M, -β, hM, neg_lt_zero.mpr hβ, fun k n hnk ↦ ?_⟩
    rw [div_rpow_eq_symm_neg_ord (hf k) (hf n), div_rpow_eq_symm_neg_ord (hg k) (hg n), neg_neg]
    exact hbd n k hnk

private lemma almost_pos_iff_exists_neg {ι : Type*} [Preorder ι] {f g : ι → ℝ}
    (hf : ∀ i, 0 < f i) (hg : ∀ i, 0 < g i) :
    (∀ α : ℝ, α < 0 → ∃ M α' : ℝ, 1 ≤ M ∧ α' < 0 ∧ ∀ k n : ι, n ≤ k →
      (f k / f n) ^ α ≤ M * (g k / g n) ^ α') ↔
    (∀ β : ℝ, 0 < β → ∃ M β' : ℝ, 1 ≤ M ∧ 0 < β' ∧ ∀ k n : ι, k ≤ n →
      (f k / f n) ^ β ≤ M * (g k / g n) ^ β') := by
  constructor
  · intro h β hβ
    obtain ⟨M, α', hM, hα', hbd⟩ := h (-β) (neg_lt_zero.mpr hβ)
    refine ⟨M, -α', hM, neg_pos.mpr hα', fun k n hkn ↦ ?_⟩
    rw [div_rpow_eq_symm_neg_ord (hf k) (hf n), div_rpow_eq_symm_neg_ord (hg k) (hg n), neg_neg]
    exact hbd n k hkn
  · intro h α hα
    obtain ⟨M, β', hM, hβ', hbd⟩ := h (-α) (neg_pos.mpr hα)
    refine ⟨M, -β', hM, neg_lt_zero.mpr hβ', fun k n hnk ↦ ?_⟩
    rw [div_rpow_eq_symm_neg_ord (hf k) (hf n), div_rpow_eq_symm_neg_ord (hg k) (hg n), neg_neg]
    exact hbd n k hnk

/-- Positive-exponent characterization of `IsDiscreteAlmostFaster` on `k ≤ n`. -/
theorem isDiscreteAlmostFaster_iff_pos {μ ω : ℤ → ℝ}
    (hμ : IsTwoSidedDiscreteGrowthRate μ) (hω : IsTwoSidedDiscreteGrowthRate ω) :
    IsDiscreteAlmostFaster μ ω ↔ ∀ β' : ℝ, 0 < β' → ∃ M β : ℝ, 1 ≤ M ∧ 0 < β ∧
      ∀ k n : ℤ, k ≤ n → (μ k / μ n) ^ β ≤ M * (ω k / ω n) ^ β' :=
  almost_pos_iff_forall_neg hμ.pos hω.pos

/-- Positive-exponent characterization of `IsDiscreteAlmostSlower` on `k ≤ n`. -/
theorem isDiscreteAlmostSlower_iff_pos {ω μ : ℤ → ℝ}
    (hω : IsTwoSidedDiscreteGrowthRate ω) (hμ : IsTwoSidedDiscreteGrowthRate μ) :
    IsDiscreteAlmostSlower ω μ ↔ ∀ β : ℝ, 0 < β → ∃ M β' : ℝ, 1 ≤ M ∧ 0 < β' ∧
      ∀ k n : ℤ, k ≤ n → (μ k / μ n) ^ β ≤ M * (ω k / ω n) ^ β' :=
  almost_pos_iff_exists_neg hμ.pos hω.pos

/-- Positive-exponent characterization of `IsContAlmostFaster` on `t ≤ s`. -/
theorem isContAlmostFaster_iff_pos {μ ω : ℝ → ℝ}
    (hμ : IsContGrowthRate μ) (hω : IsContGrowthRate ω) :
    IsContAlmostFaster μ ω ↔ ∀ β' : ℝ, 0 < β' → ∃ M β : ℝ, 1 ≤ M ∧ 0 < β ∧
      ∀ t s : ℝ, t ≤ s → (μ t / μ s) ^ β ≤ M * (ω t / ω s) ^ β' :=
  almost_pos_iff_forall_neg hμ.pos hω.pos

/-- Positive-exponent characterization of `IsContAlmostSlower` on `t ≤ s`. -/
theorem isContAlmostSlower_iff_pos {ω μ : ℝ → ℝ}
    (hω : IsContGrowthRate ω) (hμ : IsContGrowthRate μ) :
    IsContAlmostSlower ω μ ↔ ∀ β : ℝ, 0 < β → ∃ M β' : ℝ, 1 ≤ M ∧ 0 < β' ∧
      ∀ t s : ℝ, t ≤ s → (μ t / μ s) ^ β ≤ M * (ω t / ω s) ^ β' :=
  almost_pos_iff_exists_neg hμ.pos hω.pos

/-- Reflexivity of `IsDiscreteAlmostFaster`. -/
theorem isDiscreteAlmostFaster_refl (μ : ℤ → ℝ) : IsDiscreteAlmostFaster μ μ :=
  fun α' hα' ↦ ⟨1, α', le_rfl, hα', fun _ _ _ ↦ (one_mul _).symm.le⟩

/-- Reflexivity of `IsDiscreteAlmostSlower`. -/
theorem isDiscreteAlmostSlower_refl (μ : ℤ → ℝ) : IsDiscreteAlmostSlower μ μ :=
  fun α hα ↦ ⟨1, α, le_rfl, hα, fun _ _ _ ↦ (one_mul _).symm.le⟩

/-- Reflexivity of `IsContAlmostFaster`. -/
theorem isContAlmostFaster_refl (μ : ℝ → ℝ) : IsContAlmostFaster μ μ :=
  fun α' hα' ↦ ⟨1, α', le_rfl, hα', fun _ _ _ ↦ (one_mul _).symm.le⟩

/-- Reflexivity of `IsContAlmostSlower`. -/
theorem isContAlmostSlower_refl (μ : ℝ → ℝ) : IsContAlmostSlower μ μ :=
  fun α hα ↦ ⟨1, α, le_rfl, hα, fun _ _ _ ↦ (one_mul _).symm.le⟩

private lemma chain_rpow_le {a b c M₁ M₂ p q r : ℝ} (hM₁ : 1 ≤ M₁) (_ : 1 ≤ M₂)
    (h1 : a ^ p ≤ M₁ * b ^ q) (h2 : b ^ q ≤ M₂ * c ^ r) :
    a ^ p ≤ (M₁ * M₂) * c ^ r :=
  h1.trans ((mul_le_mul_of_nonneg_left h2 (by linarith)).trans_eq (by ring))

/-- Transitivity of `IsDiscreteAlmostFaster`. -/
theorem IsDiscreteAlmostFaster.trans {μ η ω : ℤ → ℝ}
    (h₁ : IsDiscreteAlmostFaster μ η) (h₂ : IsDiscreteAlmostFaster η ω) :
    IsDiscreteAlmostFaster μ ω := fun α' hα' ↦ by
  obtain ⟨M₂, γ, hM₂, hγ, hbd₂⟩ := h₂ α' hα'
  obtain ⟨M₁, α, hM₁, hα, hbd₁⟩ := h₁ γ hγ
  exact ⟨M₁ * M₂, α, one_le_mul_of_one_le_of_one_le hM₁ hM₂, hα,
    fun k n hnk ↦ chain_rpow_le hM₁ hM₂ (hbd₁ k n hnk) (hbd₂ k n hnk)⟩

/-- Transitivity of `IsDiscreteAlmostSlower`. -/
theorem IsDiscreteAlmostSlower.trans {μ η ω : ℤ → ℝ}
    (h₁ : IsDiscreteAlmostSlower μ η) (h₂ : IsDiscreteAlmostSlower η ω) :
    IsDiscreteAlmostSlower μ ω := fun α hα ↦ by
  obtain ⟨M₂, γ, hM₂, hγ, hbd₂⟩ := h₂ α hα
  obtain ⟨M₁, α', hM₁, hα', hbd₁⟩ := h₁ γ hγ
  exact ⟨M₂ * M₁, α', one_le_mul_of_one_le_of_one_le hM₂ hM₁, hα',
    fun k n hnk ↦ chain_rpow_le hM₂ hM₁ (hbd₂ k n hnk) (hbd₁ k n hnk)⟩

/-- Transitivity of `IsContAlmostFaster`. -/
theorem IsContAlmostFaster.trans {μ η ω : ℝ → ℝ}
    (h₁ : IsContAlmostFaster μ η) (h₂ : IsContAlmostFaster η ω) :
    IsContAlmostFaster μ ω := fun α' hα' ↦ by
  obtain ⟨M₂, γ, hM₂, hγ, hbd₂⟩ := h₂ α' hα'
  obtain ⟨M₁, α, hM₁, hα, hbd₁⟩ := h₁ γ hγ
  exact ⟨M₁ * M₂, α, one_le_mul_of_one_le_of_one_le hM₁ hM₂, hα,
    fun t s hst ↦ chain_rpow_le hM₁ hM₂ (hbd₁ t s hst) (hbd₂ t s hst)⟩

/-- Transitivity of `IsContAlmostSlower`. -/
theorem IsContAlmostSlower.trans {μ η ω : ℝ → ℝ}
    (h₁ : IsContAlmostSlower μ η) (h₂ : IsContAlmostSlower η ω) :
    IsContAlmostSlower μ ω := fun α hα ↦ by
  obtain ⟨M₂, γ, hM₂, hγ, hbd₂⟩ := h₂ α hα
  obtain ⟨M₁, α', hM₁, hα', hbd₁⟩ := h₁ γ hγ
  exact ⟨M₂ * M₁, α', one_le_mul_of_one_le_of_one_le hM₂ hM₁, hα',
    fun t s hst ↦ chain_rpow_le hM₂ hM₁ (hbd₂ t s hst) (hbd₁ t s hst)⟩

/-- Discrete weakly faster implies almost faster. -/
theorem IsDiscreteWeaklyFaster.isDiscreteAlmostFaster {μ ω : ℤ → ℝ}
    (h : IsDiscreteWeaklyFaster μ ω) : IsDiscreteAlmostFaster μ ω := fun α' hα' ↦
  let ⟨M, hM, hbd⟩ := h α' hα'
  ⟨M, α', hM, hα', hbd⟩

/-- Discrete weakly faster `μ ≻ ω` implies `ω` is almost slower than `μ`. -/
theorem IsDiscreteWeaklyFaster.isDiscreteAlmostSlower {μ ω : ℤ → ℝ}
    (h : IsDiscreteWeaklyFaster μ ω) : IsDiscreteAlmostSlower ω μ := fun α hα ↦
  let ⟨M, hM, hbd⟩ := h α hα
  ⟨M, α, hM, hα, hbd⟩

/-- Discrete weakly slower implies almost slower. -/
theorem IsDiscreteWeaklySlower.isDiscreteAlmostSlower {ω μ : ℤ → ℝ}
    (h : IsDiscreteWeaklySlower ω μ) : IsDiscreteAlmostSlower ω μ :=
  IsDiscreteWeaklyFaster.isDiscreteAlmostSlower h

/-- Continuous weakly faster implies almost faster. -/
theorem IsContWeaklyFaster.isContAlmostFaster {μ ω : ℝ → ℝ}
    (h : IsContWeaklyFaster μ ω) : IsContAlmostFaster μ ω := fun α' hα' ↦
  let ⟨M, hM, hbd⟩ := h α' hα'
  ⟨M, α', hM, hα', hbd⟩

/-- Continuous weakly faster `μ ≻ ω` implies `ω` is almost slower than `μ`. -/
theorem IsContWeaklyFaster.isContAlmostSlower {μ ω : ℝ → ℝ}
    (h : IsContWeaklyFaster μ ω) : IsContAlmostSlower ω μ := fun α hα ↦
  let ⟨M, hM, hbd⟩ := h α hα
  ⟨M, α, hM, hα, hbd⟩

/-- Continuous weakly slower implies almost slower. -/
theorem IsContWeaklySlower.isContAlmostSlower {ω μ : ℝ → ℝ}
    (h : IsContWeaklySlower ω μ) : IsContAlmostSlower ω μ :=
  IsContWeaklyFaster.isContAlmostSlower h

private lemma rpow_le_mul_rpow_rescale {a b M γ δ c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hM : 1 ≤ M) (hc : 0 < c) (h : a ^ γ ≤ M * b ^ δ) :
    a ^ (γ * c) ≤ M ^ c * b ^ (δ * c) := by
  have hp := Real.rpow_le_rpow (Real.rpow_nonneg ha.le γ) h hc.le
  rwa [← Real.rpow_mul ha.le, Real.mul_rpow (by linarith) (Real.rpow_nonneg hb.le δ),
    ← Real.rpow_mul hb.le] at hp

private lemma almost_flip_universal {ι : Type*} [Preorder ι] {f g : ι → ℝ}
    (hf : ∀ i, 0 < f i) (hg : ∀ i, 0 < g i) :
    (∀ α : ℝ, α < 0 → ∃ M α' : ℝ, 1 ≤ M ∧ α' < 0 ∧ ∀ k n : ι, n ≤ k →
      (f k / f n) ^ α ≤ M * (g k / g n) ^ α') ↔
    (∀ α' : ℝ, α' < 0 → ∃ M α : ℝ, 1 ≤ M ∧ α < 0 ∧ ∀ k n : ι, n ≤ k →
      (f k / f n) ^ α ≤ M * (g k / g n) ^ α') := by
  constructor
  · intro h α' hα'
    obtain ⟨M₀, γ, hM₀, hγ, hbd⟩ := h (-1) (by norm_num)
    set c : ℝ := α' / γ
    have hc : 0 < c := div_pos_of_neg_of_neg hα' hγ
    refine ⟨M₀ ^ c, -1 * c, by simpa using Real.rpow_le_rpow zero_le_one hM₀ hc.le,
      by linarith, fun k n hnk ↦ ?_⟩
    have hr := rpow_le_mul_rpow_rescale (_root_.div_pos (hf k) (hf n))
      (_root_.div_pos (hg k) (hg n)) hM₀ hc (hbd k n hnk)
    rwa [show γ * c = α' by dsimp [c]; field_simp [hγ.ne]] at hr
  · intro h α hα
    obtain ⟨M₀, γ, hM₀, hγ, hbd⟩ := h (-1) (by norm_num)
    set c : ℝ := α / γ
    have hc : 0 < c := div_pos_of_neg_of_neg hα hγ
    refine ⟨M₀ ^ c, -1 * c, by simpa using Real.rpow_le_rpow zero_le_one hM₀ hc.le,
      by linarith, fun k n hnk ↦ ?_⟩
    have hr := rpow_le_mul_rpow_rescale (_root_.div_pos (hf k) (hf n))
      (_root_.div_pos (hg k) (hg n)) hM₀ hc (hbd k n hnk)
    rwa [show γ * c = α by dsimp [c]; field_simp [hγ.ne]] at hr

/-- Universal equivalence between almost-slower and almost-faster for arbitrary positive discrete
functions (via positive-power rescaling of the inequality at exponent `-1`). -/
theorem isDiscreteAlmostSlower_iff_almostFaster {μ ω : ℤ → ℝ}
    (hμ : ∀ k : ℤ, 0 < μ k) (hω : ∀ k : ℤ, 0 < ω k) :
    IsDiscreteAlmostSlower ω μ ↔ IsDiscreteAlmostFaster μ ω :=
  almost_flip_universal hμ hω

/-- Universal equivalence between almost-slower and almost-faster for arbitrary positive
continuous functions (via positive-power rescaling of the inequality at exponent `-1`). -/
theorem isContAlmostSlower_iff_almostFaster {μ ω : ℝ → ℝ}
    (hμ : ∀ t : ℝ, 0 < μ t) (hω : ∀ t : ℝ, 0 < ω t) :
    IsContAlmostSlower ω μ ↔ IsContAlmostFaster μ ω :=
  almost_flip_universal hμ hω

end AlmostComparisons

/-! ### 3. Composition lemma -/

section CompositionLemma

/-- Composition of slower and almost-slower (discrete): `ω ≪ μ₁` and `μ₁ ⋖ μ₂` imply
`ω ≪ μ₂`. -/
theorem isDiscreteFaster_of_faster_of_almostSlower {μ₁ μ₂ ω : ℤ → ℝ}
    (h₁ : IsDiscreteFaster μ₁ ω) (h₂ : IsDiscreteAlmostSlower μ₁ μ₂) :
    IsDiscreteFaster μ₂ ω := fun α α' hα hα' ↦ by
  obtain ⟨M, αhat, hM, hαhat, hbd₂⟩ := h₂ α hα
  obtain ⟨Mhat, hMhat, hbd₁⟩ := h₁ αhat α' hαhat hα'
  exact ⟨M * Mhat, one_le_mul_of_one_le_of_one_le hM hMhat,
    fun k n hnk ↦ chain_rpow_le hM hMhat (hbd₂ k n hnk) (hbd₁ k n hnk)⟩

/-- Slower-oriented form of `isDiscreteFaster_of_faster_of_almostSlower`. -/
theorem isDiscreteSlower_of_slower_of_almostSlower {ω μ₁ μ₂ : ℤ → ℝ}
    (h₁ : IsDiscreteSlower ω μ₁) (h₂ : IsDiscreteAlmostSlower μ₁ μ₂) :
    IsDiscreteSlower ω μ₂ :=
  isDiscreteFaster_of_faster_of_almostSlower h₁ h₂

/-- Composition of faster and almost-faster (discrete): `ω ≫ μ₁` and `μ₁ ⋗ μ₂` imply
`ω ≫ μ₂`. -/
theorem isDiscreteFaster_of_almostFaster_of_faster {ω μ₁ μ₂ : ℤ → ℝ}
    (h₁ : IsDiscreteFaster ω μ₁) (h₂ : IsDiscreteAlmostFaster μ₁ μ₂) :
    IsDiscreteFaster ω μ₂ := fun α α' hα hα' ↦ by
  obtain ⟨M, αhat, hM, hαhat, hbd₂⟩ := h₂ α' hα'
  obtain ⟨Mhat, hMhat, hbd₁⟩ := h₁ α αhat hα hαhat
  exact ⟨Mhat * M, one_le_mul_of_one_le_of_one_le hMhat hM,
    fun k n hnk ↦ chain_rpow_le hMhat hM (hbd₁ k n hnk) (hbd₂ k n hnk)⟩

/-- Composition of slower and almost-slower (continuous): `ω ≪ μ₁` and `μ₁ ⋖ μ₂` imply
`ω ≪ μ₂`. -/
theorem isContFaster_of_faster_of_almostSlower {μ₁ μ₂ ω : ℝ → ℝ}
    (h₁ : IsContFaster μ₁ ω) (h₂ : IsContAlmostSlower μ₁ μ₂) :
    IsContFaster μ₂ ω := fun α α' hα hα' ↦ by
  obtain ⟨M, αhat, hM, hαhat, hbd₂⟩ := h₂ α hα
  obtain ⟨Mhat, hMhat, hbd₁⟩ := h₁ αhat α' hαhat hα'
  exact ⟨M * Mhat, one_le_mul_of_one_le_of_one_le hM hMhat,
    fun t s hst ↦ chain_rpow_le hM hMhat (hbd₂ t s hst) (hbd₁ t s hst)⟩

/-- Slower-oriented form of `isContFaster_of_faster_of_almostSlower`. -/
theorem isContSlower_of_slower_of_almostSlower {ω μ₁ μ₂ : ℝ → ℝ}
    (h₁ : IsContSlower ω μ₁) (h₂ : IsContAlmostSlower μ₁ μ₂) :
    IsContSlower ω μ₂ :=
  isContFaster_of_faster_of_almostSlower h₁ h₂

/-- Composition of faster and almost-faster (continuous): `ω ≫ μ₁` and `μ₁ ⋗ μ₂` imply
`ω ≫ μ₂`. -/
theorem isContFaster_of_almostFaster_of_faster {ω μ₁ μ₂ : ℝ → ℝ}
    (h₁ : IsContFaster ω μ₁) (h₂ : IsContAlmostFaster μ₁ μ₂) :
    IsContFaster ω μ₂ := fun α α' hα hα' ↦ by
  obtain ⟨M, αhat, hM, hαhat, hbd₂⟩ := h₂ α' hα'
  obtain ⟨Mhat, hMhat, hbd₁⟩ := h₁ α αhat hα hαhat
  exact ⟨Mhat * M, one_le_mul_of_one_le_of_one_le hMhat hM,
    fun t s hst ↦ chain_rpow_le hMhat hM (hbd₁ t s hst) (hbd₂ t s hst)⟩

end CompositionLemma

/-! ### 4. Bundled growth rates, equivalence relations, quotients, and partial orders -/

section GrowthRateContainers

/-- Bundled two-sided discrete growth rate on `ℤ`. -/
structure DiscreteGrowthRate where
  /-- Underlying discrete rate function `ℤ → ℝ`. -/
  toFun : ℤ → ℝ
  /-- Proof that `toFun` is a two-sided discrete growth rate. -/
  isRate : IsTwoSidedDiscreteGrowthRate toFun

instance : DFunLike DiscreteGrowthRate ℤ fun _ ↦ ℝ where
  coe μ := μ.toFun
  coe_injective μ ω h := by cases μ; cases ω; congr

namespace DiscreteGrowthRate
@[ext] lemma ext {μ ω : DiscreteGrowthRate} (h : ∀ k : ℤ, μ k = ω k) : μ = ω :=
  DFunLike.ext μ ω h
@[simp] lemma coe_mk (f : ℤ → ℝ) (hf : IsTwoSidedDiscreteGrowthRate f) :
    (DiscreteGrowthRate.mk f hf : ℤ → ℝ) = f := rfl
lemma toFun_eq_coe (μ : DiscreteGrowthRate) : μ.toFun = μ := rfl
lemma pos (μ : DiscreteGrowthRate) (k : ℤ) : 0 < μ k := μ.isRate.pos k
lemma ne_zero (μ : DiscreteGrowthRate) (k : ℤ) : μ k ≠ 0 := μ.isRate.ne_zero k
@[simp] lemma apply_zero (μ : DiscreteGrowthRate) : μ 0 = 1 := μ.isRate.apply_zero
lemma monotone (μ : DiscreteGrowthRate) : Monotone μ := μ.isRate.monotone
lemma tendsto_atTop (μ : DiscreteGrowthRate) : Tendsto μ atTop atTop := μ.isRate.tendsto_atTop
lemma tendsto_atBot (μ : DiscreteGrowthRate) : Tendsto μ atBot (𝓝 0) := μ.isRate.tendsto_atBot
lemma div_pos (μ : DiscreteGrowthRate) (k n : ℤ) : 0 < μ k / μ n := μ.isRate.div_pos k n
/-- Positive power `k ↦ ω k ^ θ` of a bundled discrete growth rate. -/
noncomputable def rpow (ω : DiscreteGrowthRate) {θ : ℝ} (hθ : 0 < θ) : DiscreteGrowthRate :=
  ⟨fun k ↦ ω k ^ θ, isTwoSidedDiscreteGrowthRate_rpow ω.isRate hθ⟩
@[simp, grind =] lemma rpow_apply (ω : DiscreteGrowthRate) {θ : ℝ} (hθ : 0 < θ) (k : ℤ) :
    ω.rpow hθ k = ω k ^ θ := rfl
end DiscreteGrowthRate

/-- Bundled continuous growth rate on `ℝ`. -/
structure ContGrowthRate where
  /-- Underlying continuous rate function `ℝ → ℝ`. -/
  toFun : ℝ → ℝ
  /-- Proof that `toFun` is a continuous growth rate. -/
  isRate : IsContGrowthRate toFun

instance : DFunLike ContGrowthRate ℝ fun _ ↦ ℝ where
  coe μ := μ.toFun
  coe_injective μ ω h := by cases μ; cases ω; congr

namespace ContGrowthRate
@[ext] lemma ext {μ ω : ContGrowthRate} (h : ∀ t : ℝ, μ t = ω t) : μ = ω := DFunLike.ext μ ω h
@[simp] lemma coe_mk (f : ℝ → ℝ) (hf : IsContGrowthRate f) :
    (ContGrowthRate.mk f hf : ℝ → ℝ) = f := rfl
lemma toFun_eq_coe (μ : ContGrowthRate) : μ.toFun = μ := rfl
lemma pos (μ : ContGrowthRate) (t : ℝ) : 0 < μ t := μ.isRate.pos t
lemma ne_zero (μ : ContGrowthRate) (t : ℝ) : μ t ≠ 0 := μ.isRate.ne_zero t
@[simp] lemma apply_zero (μ : ContGrowthRate) : μ 0 = 1 := μ.isRate.apply_zero
lemma monotone (μ : ContGrowthRate) : Monotone μ := μ.isRate.monotone
lemma tendsto_atTop (μ : ContGrowthRate) : Tendsto μ atTop atTop := μ.isRate.tendsto_atTop
lemma tendsto_atBot (μ : ContGrowthRate) : Tendsto μ atBot (𝓝 0) := μ.isRate.tendsto_atBot
lemma div_pos (μ : ContGrowthRate) (t s : ℝ) : 0 < μ t / μ s := μ.isRate.div_pos t s
/-- Positive power `t ↦ ω t ^ θ` of a bundled continuous growth rate. -/
noncomputable def rpow (ω : ContGrowthRate) {θ : ℝ} (hθ : 0 < θ) : ContGrowthRate :=
  ⟨fun t ↦ ω t ^ θ, isContGrowthRate_rpow ω.isRate hθ⟩
@[simp, grind =] lemma rpow_apply (ω : ContGrowthRate) {θ : ℝ} (hθ : 0 < θ) (t : ℝ) :
    ω.rpow hθ t = ω t ^ θ := rfl
end ContGrowthRate

/-- Canonical bundled discrete polynomial growth rate. -/
noncomputable def discretePolyGrowthRate : DiscreteGrowthRate :=
  ⟨discretePolyZRate, isTwoSidedDiscreteGrowthRate_discretePolyZRate⟩
/-- Canonical bundled discrete exponential growth rate. -/
noncomputable def discreteExpGrowthRate : DiscreteGrowthRate :=
  ⟨discreteExpZRate, isTwoSidedDiscreteGrowthRate_discreteExpZRate⟩
/-- Canonical bundled discrete quadratic-exponential growth rate. -/
noncomputable def discreteQuadExpGrowthRate : DiscreteGrowthRate :=
  ⟨discreteQuadExpZRate, isTwoSidedDiscreteGrowthRate_discreteQuadExpZRate⟩
/-- Canonical bundled discrete cubic-exponential growth rate. -/
noncomputable def discreteCubeExpGrowthRate : DiscreteGrowthRate :=
  ⟨discreteCubeExpZRate, isTwoSidedDiscreteGrowthRate_discreteCubeExpZRate⟩
/-- Canonical bundled continuous polynomial growth rate. -/
noncomputable def contPolyGrowthRate : ContGrowthRate :=
  ⟨contPolyRate, isContGrowthRate_contPolyRate⟩
/-- Canonical bundled continuous exponential growth rate. -/
noncomputable def contExpGrowthRate : ContGrowthRate :=
  ⟨Real.exp, isContGrowthRate_exp⟩
/-- Canonical bundled continuous quadratic-exponential growth rate. -/
noncomputable def contQuadExpGrowthRate : ContGrowthRate :=
  ⟨contQuadExpRate, isContGrowthRate_contQuadExpRate⟩
/-- Canonical bundled continuous cubic-exponential growth rate. -/
noncomputable def contCubeExpGrowthRate : ContGrowthRate :=
  ⟨contCubeExpRate, isContGrowthRate_contCubeExpRate⟩

end GrowthRateContainers

section EquivalencesAndOrders

/-- Discrete weak equivalence `ω ~ μ`: `ω ≺ μ` and `μ ≺ ω`. -/
def IsDiscreteWeakEquiv (ω μ : ℤ → ℝ) : Prop :=
  IsDiscreteWeaklySlower ω μ ∧ IsDiscreteWeaklySlower μ ω
lemma isDiscreteWeakEquiv_def (ω μ : ℤ → ℝ) :
    IsDiscreteWeakEquiv ω μ = (IsDiscreteWeaklySlower ω μ ∧ IsDiscreteWeaklySlower μ ω) := rfl
@[simp, grind =] lemma isDiscreteWeakEquiv_iff {ω μ : ℤ → ℝ} :
    IsDiscreteWeakEquiv ω μ ↔ IsDiscreteWeaklySlower ω μ ∧ IsDiscreteWeaklySlower μ ω := Iff.rfl

/-- Continuous weak equivalence `ω ~ μ`: `ω ≺ μ` and `μ ≺ ω`. -/
def IsContWeakEquiv (ω μ : ℝ → ℝ) : Prop :=
  IsContWeaklySlower ω μ ∧ IsContWeaklySlower μ ω
lemma isContWeakEquiv_def (ω μ : ℝ → ℝ) :
    IsContWeakEquiv ω μ = (IsContWeaklySlower ω μ ∧ IsContWeaklySlower μ ω) := rfl
@[simp, grind =] lemma isContWeakEquiv_iff {ω μ : ℝ → ℝ} :
    IsContWeakEquiv ω μ ↔ IsContWeaklySlower ω μ ∧ IsContWeaklySlower μ ω := Iff.rfl

/-- Discrete strong equivalence `ω ≈ μ`: `ω ⋖ μ ⋖ ω` and `ω ⋗ μ ⋗ ω`. -/
def IsDiscreteEquiv (ω μ : ℤ → ℝ) : Prop :=
  IsDiscreteAlmostSlower ω μ ∧ IsDiscreteAlmostSlower μ ω ∧
    IsDiscreteAlmostFaster ω μ ∧ IsDiscreteAlmostFaster μ ω
lemma isDiscreteEquiv_def (ω μ : ℤ → ℝ) :
    IsDiscreteEquiv ω μ = (IsDiscreteAlmostSlower ω μ ∧ IsDiscreteAlmostSlower μ ω ∧
      IsDiscreteAlmostFaster ω μ ∧ IsDiscreteAlmostFaster μ ω) := rfl
@[simp, grind =] lemma isDiscreteEquiv_iff {ω μ : ℤ → ℝ} :
    IsDiscreteEquiv ω μ ↔ IsDiscreteAlmostSlower ω μ ∧ IsDiscreteAlmostSlower μ ω ∧
      IsDiscreteAlmostFaster ω μ ∧ IsDiscreteAlmostFaster μ ω := Iff.rfl

/-- Continuous strong equivalence `ω ≈ μ`: `ω ⋖ μ ⋖ ω` and `ω ⋗ μ ⋗ ω`. -/
def IsContEquiv (ω μ : ℝ → ℝ) : Prop :=
  IsContAlmostSlower ω μ ∧ IsContAlmostSlower μ ω ∧
    IsContAlmostFaster ω μ ∧ IsContAlmostFaster μ ω
lemma isContEquiv_def (ω μ : ℝ → ℝ) :
    IsContEquiv ω μ = (IsContAlmostSlower ω μ ∧ IsContAlmostSlower μ ω ∧
      IsContAlmostFaster ω μ ∧ IsContAlmostFaster μ ω) := rfl
@[simp, grind =] lemma isContEquiv_iff {ω μ : ℝ → ℝ} :
    IsContEquiv ω μ ↔ IsContAlmostSlower ω μ ∧ IsContAlmostSlower μ ω ∧
      IsContAlmostFaster ω μ ∧ IsContAlmostFaster μ ω := Iff.rfl

/-- Discrete order relation `μ₁ ⋘ μ₂`: `μ₁ ⋖ μ₂` and `μ₂ ⋗ μ₁`. -/
def IsDiscreteTripleLE (μ₁ μ₂ : ℤ → ℝ) : Prop :=
  IsDiscreteAlmostSlower μ₁ μ₂ ∧ IsDiscreteAlmostFaster μ₂ μ₁
lemma isDiscreteTripleLE_def (μ₁ μ₂ : ℤ → ℝ) :
    IsDiscreteTripleLE μ₁ μ₂ = (IsDiscreteAlmostSlower μ₁ μ₂ ∧ IsDiscreteAlmostFaster μ₂ μ₁) := rfl
@[simp, grind =] lemma isDiscreteTripleLE_iff {μ₁ μ₂ : ℤ → ℝ} :
    IsDiscreteTripleLE μ₁ μ₂ ↔ IsDiscreteAlmostSlower μ₁ μ₂ ∧ IsDiscreteAlmostFaster μ₂ μ₁ :=
  Iff.rfl

/-- Continuous order relation `μ₁ ⋘ μ₂`: `μ₁ ⋖ μ₂` and `μ₂ ⋗ μ₁`. -/
def IsContTripleLE (μ₁ μ₂ : ℝ → ℝ) : Prop :=
  IsContAlmostSlower μ₁ μ₂ ∧ IsContAlmostFaster μ₂ μ₁
lemma isContTripleLE_def (μ₁ μ₂ : ℝ → ℝ) :
    IsContTripleLE μ₁ μ₂ = (IsContAlmostSlower μ₁ μ₂ ∧ IsContAlmostFaster μ₂ μ₁) := rfl
@[simp, grind =] lemma isContTripleLE_iff {μ₁ μ₂ : ℝ → ℝ} :
    IsContTripleLE μ₁ μ₂ ↔ IsContAlmostSlower μ₁ μ₂ ∧ IsContAlmostFaster μ₂ μ₁ := Iff.rfl

lemma isDiscreteWeakEquiv_refl (μ : ℤ → ℝ) : IsDiscreteWeakEquiv μ μ :=
  ⟨isDiscreteWeaklyFaster_refl μ, isDiscreteWeaklyFaster_refl μ⟩
lemma IsDiscreteWeakEquiv.symm {ω μ : ℤ → ℝ} (h : IsDiscreteWeakEquiv ω μ) :
    IsDiscreteWeakEquiv μ ω := ⟨h.2, h.1⟩
lemma IsDiscreteWeakEquiv.trans {μ₁ μ₂ μ₃ : ℤ → ℝ}
    (h₁₂ : IsDiscreteWeakEquiv μ₁ μ₂) (h₂₃ : IsDiscreteWeakEquiv μ₂ μ₃) :
    IsDiscreteWeakEquiv μ₁ μ₃ := ⟨h₂₃.1.trans h₁₂.1, h₁₂.2.trans h₂₃.2⟩
lemma isContWeakEquiv_refl (μ : ℝ → ℝ) : IsContWeakEquiv μ μ :=
  ⟨isContWeaklyFaster_refl μ, isContWeaklyFaster_refl μ⟩
lemma IsContWeakEquiv.symm {ω μ : ℝ → ℝ} (h : IsContWeakEquiv ω μ) : IsContWeakEquiv μ ω :=
  ⟨h.2, h.1⟩
lemma IsContWeakEquiv.trans {μ₁ μ₂ μ₃ : ℝ → ℝ}
    (h₁₂ : IsContWeakEquiv μ₁ μ₂) (h₂₃ : IsContWeakEquiv μ₂ μ₃) :
    IsContWeakEquiv μ₁ μ₃ := ⟨h₂₃.1.trans h₁₂.1, h₁₂.2.trans h₂₃.2⟩
lemma isDiscreteEquiv_refl (μ : ℤ → ℝ) : IsDiscreteEquiv μ μ :=
  ⟨isDiscreteAlmostSlower_refl μ, isDiscreteAlmostSlower_refl μ,
    isDiscreteAlmostFaster_refl μ, isDiscreteAlmostFaster_refl μ⟩
lemma IsDiscreteEquiv.symm {ω μ : ℤ → ℝ} (h : IsDiscreteEquiv ω μ) : IsDiscreteEquiv μ ω :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩
lemma IsDiscreteEquiv.trans {μ₁ μ₂ μ₃ : ℤ → ℝ}
    (h₁₂ : IsDiscreteEquiv μ₁ μ₂) (h₂₃ : IsDiscreteEquiv μ₂ μ₃) : IsDiscreteEquiv μ₁ μ₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₂₃.2.1.trans h₁₂.2.1, h₁₂.2.2.1.trans h₂₃.2.2.1,
    h₂₃.2.2.2.trans h₁₂.2.2.2⟩
lemma isContEquiv_refl (μ : ℝ → ℝ) : IsContEquiv μ μ :=
  ⟨isContAlmostSlower_refl μ, isContAlmostSlower_refl μ,
    isContAlmostFaster_refl μ, isContAlmostFaster_refl μ⟩
lemma IsContEquiv.symm {ω μ : ℝ → ℝ} (h : IsContEquiv ω μ) : IsContEquiv μ ω :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩
lemma IsContEquiv.trans {μ₁ μ₂ μ₃ : ℝ → ℝ}
    (h₁₂ : IsContEquiv μ₁ μ₂) (h₂₃ : IsContEquiv μ₂ μ₃) : IsContEquiv μ₁ μ₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₂₃.2.1.trans h₁₂.2.1, h₁₂.2.2.1.trans h₂₃.2.2.1,
    h₂₃.2.2.2.trans h₁₂.2.2.2⟩

/-- Weak equivalence implies strong equivalence (discrete time). -/
theorem IsDiscreteWeakEquiv.isDiscreteEquiv {ω μ : ℤ → ℝ} (h : IsDiscreteWeakEquiv ω μ) :
    IsDiscreteEquiv ω μ :=
  ⟨h.1.isDiscreteAlmostSlower, h.2.isDiscreteAlmostSlower,
    h.2.isDiscreteAlmostFaster, h.1.isDiscreteAlmostFaster⟩

/-- Weak equivalence implies strong equivalence (continuous time). -/
theorem IsContWeakEquiv.isContEquiv {ω μ : ℝ → ℝ} (h : IsContWeakEquiv ω μ) :
    IsContEquiv ω μ :=
  ⟨h.1.isContAlmostSlower, h.2.isContAlmostSlower,
    h.2.isContAlmostFaster, h.1.isContAlmostFaster⟩

lemma isDiscreteTripleLE_refl (μ : ℤ → ℝ) : IsDiscreteTripleLE μ μ :=
  ⟨isDiscreteAlmostSlower_refl μ, isDiscreteAlmostFaster_refl μ⟩
lemma IsDiscreteTripleLE.trans {μ₁ μ₂ μ₃ : ℤ → ℝ}
    (h₁₂ : IsDiscreteTripleLE μ₁ μ₂) (h₂₃ : IsDiscreteTripleLE μ₂ μ₃) :
    IsDiscreteTripleLE μ₁ μ₃ := ⟨h₁₂.1.trans h₂₃.1, h₂₃.2.trans h₁₂.2⟩
lemma isContTripleLE_refl (μ : ℝ → ℝ) : IsContTripleLE μ μ :=
  ⟨isContAlmostSlower_refl μ, isContAlmostFaster_refl μ⟩
lemma IsContTripleLE.trans {μ₁ μ₂ μ₃ : ℝ → ℝ}
    (h₁₂ : IsContTripleLE μ₁ μ₂) (h₂₃ : IsContTripleLE μ₂ μ₃) :
    IsContTripleLE μ₁ μ₃ := ⟨h₁₂.1.trans h₂₃.1, h₂₃.2.trans h₁₂.2⟩
lemma IsDiscreteWeaklySlower.isDiscreteTripleLE {μ₁ μ₂ : ℤ → ℝ}
    (h : IsDiscreteWeaklySlower μ₁ μ₂) : IsDiscreteTripleLE μ₁ μ₂ :=
  ⟨h.isDiscreteAlmostSlower, h.isDiscreteAlmostFaster⟩
lemma IsContWeaklySlower.isContTripleLE {μ₁ μ₂ : ℝ → ℝ}
    (h : IsContWeaklySlower μ₁ μ₂) : IsContTripleLE μ₁ μ₂ :=
  ⟨h.isContAlmostSlower, h.isContAlmostFaster⟩
lemma isDiscreteEquiv_iff_tripleLE_and_tripleLE {μ₁ μ₂ : ℤ → ℝ} :
    IsDiscreteEquiv μ₁ μ₂ ↔ IsDiscreteTripleLE μ₁ μ₂ ∧ IsDiscreteTripleLE μ₂ μ₁ :=
  ⟨fun h ↦ ⟨⟨h.1, h.2.2.2⟩, ⟨h.2.1, h.2.2.1⟩⟩, fun h ↦ ⟨h.1.1, h.2.1, h.2.2, h.1.2⟩⟩
lemma isContEquiv_iff_tripleLE_and_tripleLE {μ₁ μ₂ : ℝ → ℝ} :
    IsContEquiv μ₁ μ₂ ↔ IsContTripleLE μ₁ μ₂ ∧ IsContTripleLE μ₂ μ₁ :=
  ⟨fun h ↦ ⟨⟨h.1, h.2.2.2⟩, ⟨h.2.1, h.2.2.1⟩⟩, fun h ↦ ⟨h.1.1, h.2.1, h.2.2, h.1.2⟩⟩
lemma isDiscreteEquiv_iff_almostSlower {ω μ : ℤ → ℝ}
    (hω : ∀ k : ℤ, 0 < ω k) (hμ : ∀ k : ℤ, 0 < μ k) :
    IsDiscreteEquiv ω μ ↔ IsDiscreteAlmostSlower ω μ ∧ IsDiscreteAlmostSlower μ ω := by
  rw [isDiscreteEquiv_iff, isDiscreteAlmostSlower_iff_almostFaster hω hμ,
    isDiscreteAlmostSlower_iff_almostFaster hμ hω]
  tauto
lemma isContEquiv_iff_almostSlower {ω μ : ℝ → ℝ}
    (hω : ∀ t : ℝ, 0 < ω t) (hμ : ∀ t : ℝ, 0 < μ t) :
    IsContEquiv ω μ ↔ IsContAlmostSlower ω μ ∧ IsContAlmostSlower μ ω := by
  rw [isContEquiv_iff, isContAlmostSlower_iff_almostFaster hω hμ,
    isContAlmostSlower_iff_almostFaster hμ hω]
  tauto

/-- `IsDiscreteWeakEquiv` is an equivalence relation on `DiscreteGrowthRate`. -/
def discreteWeakSetoid : Setoid DiscreteGrowthRate where
  r μ ω := IsDiscreteWeakEquiv μ ω
  iseqv := ⟨fun μ ↦ isDiscreteWeakEquiv_refl μ, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
/-- `IsDiscreteEquiv` is an equivalence relation on `DiscreteGrowthRate`. -/
def discreteEquivSetoid : Setoid DiscreteGrowthRate where
  r μ ω := IsDiscreteEquiv μ ω
  iseqv := ⟨fun μ ↦ isDiscreteEquiv_refl μ, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
/-- `IsContWeakEquiv` is an equivalence relation on `ContGrowthRate`. -/
def contWeakSetoid : Setoid ContGrowthRate where
  r μ ω := IsContWeakEquiv μ ω
  iseqv := ⟨fun μ ↦ isContWeakEquiv_refl μ, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
/-- `IsContEquiv` is an equivalence relation on `ContGrowthRate`. -/
def contEquivSetoid : Setoid ContGrowthRate where
  r μ ω := IsContEquiv μ ω
  iseqv := ⟨fun μ ↦ isContEquiv_refl μ, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Quotient of discrete growth rates modulo weak equivalence `~`, ordered by `≺`. -/
def DiscreteWeakQuot : Type := Quotient discreteWeakSetoid

namespace DiscreteWeakQuot
/-- Canonical projection `DiscreteGrowthRate → DiscreteWeakQuot`. -/
def mk (μ : DiscreteGrowthRate) : DiscreteWeakQuot := Quotient.mk discreteWeakSetoid μ
@[elab_as_elim] lemma ind {motive : DiscreteWeakQuot → Prop}
    (h : ∀ μ : DiscreteGrowthRate, motive (mk μ)) (q : DiscreteWeakQuot) : motive q :=
  Quotient.ind h q
lemma sound {μ ω : DiscreteGrowthRate} (h : IsDiscreteWeakEquiv μ ω) : mk μ = mk ω :=
  Quotient.sound h
@[simp, grind =] lemma mk_eq_mk {μ ω : DiscreteGrowthRate} :
    mk μ = mk ω ↔ IsDiscreteWeakEquiv μ ω := Quotient.eq (r := discreteWeakSetoid)
/-- Representative discrete growth rate chosen from a weak equivalence class. -/
noncomputable def out (q : DiscreteWeakQuot) : DiscreteGrowthRate := Quotient.out q
@[simp] lemma mk_out (q : DiscreteWeakQuot) : mk q.out = q := Quotient.out_eq q
instance : PartialOrder DiscreteWeakQuot where
  le := Quotient.lift₂ (fun μ ω : DiscreteGrowthRate ↦ IsDiscreteWeaklySlower μ ω)
    fun _ _ _ _ h₁ h₂ ↦ propext
      ⟨fun h ↦ h₂.1.trans (h.trans h₁.2), fun h ↦ h₂.2.trans (h.trans h₁.1)⟩
  le_refl q := q.ind fun μ ↦ isDiscreteWeaklyFaster_refl μ
  le_trans q₁ q₂ q₃ := q₁.ind fun _ ↦ q₂.ind fun _ ↦ q₃.ind fun _ h₁₂ h₂₃ ↦ h₂₃.trans h₁₂
  le_antisymm q₁ q₂ := q₁.ind fun _ ↦ q₂.ind fun _ h₁₂ h₂₁ ↦ sound ⟨h₁₂, h₂₁⟩
@[simp, grind =] lemma mk_le_mk {μ ω : DiscreteGrowthRate} :
    mk μ ≤ mk ω ↔ IsDiscreteWeaklySlower μ ω := Iff.rfl
end DiscreteWeakQuot

/-- Quotient of discrete growth rates modulo equivalence `≈`, ordered by `⋘`. -/
def DiscreteEquivQuot : Type := Quotient discreteEquivSetoid

namespace DiscreteEquivQuot
/-- Canonical projection `DiscreteGrowthRate → DiscreteEquivQuot`. -/
def mk (μ : DiscreteGrowthRate) : DiscreteEquivQuot := Quotient.mk discreteEquivSetoid μ
@[elab_as_elim] lemma ind {motive : DiscreteEquivQuot → Prop}
    (h : ∀ μ : DiscreteGrowthRate, motive (mk μ)) (q : DiscreteEquivQuot) : motive q :=
  Quotient.ind h q
lemma sound {μ ω : DiscreteGrowthRate} (h : IsDiscreteEquiv μ ω) : mk μ = mk ω :=
  Quotient.sound h
@[simp, grind =] lemma mk_eq_mk {μ ω : DiscreteGrowthRate} :
    mk μ = mk ω ↔ IsDiscreteEquiv μ ω := Quotient.eq (r := discreteEquivSetoid)
/-- Representative discrete growth rate chosen from a strong equivalence class. -/
noncomputable def out (q : DiscreteEquivQuot) : DiscreteGrowthRate := Quotient.out q
@[simp] lemma mk_out (q : DiscreteEquivQuot) : mk q.out = q := Quotient.out_eq q
instance : PartialOrder DiscreteEquivQuot where
  le := Quotient.lift₂ (fun μ ω : DiscreteGrowthRate ↦ IsDiscreteTripleLE μ ω)
    fun _ _ _ _ h₁ h₂ ↦ propext
      ⟨fun h ↦ ⟨h₁.2.1.trans (h.1.trans h₂.1), h₂.2.2.2.trans (h.2.trans h₁.2.2.1)⟩,
       fun h ↦ ⟨h₁.1.trans (h.1.trans h₂.2.1), h₂.2.2.1.trans (h.2.trans h₁.2.2.2)⟩⟩
  le_refl q := q.ind fun μ ↦ isDiscreteTripleLE_refl μ
  le_trans q₁ q₂ q₃ := q₁.ind fun _ ↦ q₂.ind fun _ ↦ q₃.ind fun _ h₁₂ h₂₃ ↦ h₁₂.trans h₂₃
  le_antisymm q₁ q₂ := q₁.ind fun _ ↦ q₂.ind fun _ h₁₂ h₂₁ ↦
    sound (isDiscreteEquiv_iff_tripleLE_and_tripleLE.mpr ⟨h₁₂, h₂₁⟩)
@[simp, grind =] lemma mk_le_mk {μ ω : DiscreteGrowthRate} :
    mk μ ≤ mk ω ↔ IsDiscreteTripleLE μ ω := Iff.rfl
end DiscreteEquivQuot

/-- Quotient of continuous growth rates modulo weak equivalence `~`, ordered by `≺`. -/
def ContWeakQuot : Type := Quotient contWeakSetoid

namespace ContWeakQuot
/-- Canonical projection `ContGrowthRate → ContWeakQuot`. -/
def mk (μ : ContGrowthRate) : ContWeakQuot := Quotient.mk contWeakSetoid μ
@[elab_as_elim] lemma ind {motive : ContWeakQuot → Prop}
    (h : ∀ μ : ContGrowthRate, motive (mk μ)) (q : ContWeakQuot) : motive q := Quotient.ind h q
lemma sound {μ ω : ContGrowthRate} (h : IsContWeakEquiv μ ω) : mk μ = mk ω := Quotient.sound h
@[simp, grind =] lemma mk_eq_mk {μ ω : ContGrowthRate} :
    mk μ = mk ω ↔ IsContWeakEquiv μ ω := Quotient.eq (r := contWeakSetoid)
/-- Representative continuous growth rate chosen from a weak equivalence class. -/
noncomputable def out (q : ContWeakQuot) : ContGrowthRate := Quotient.out q
@[simp] lemma mk_out (q : ContWeakQuot) : mk q.out = q := Quotient.out_eq q
instance : PartialOrder ContWeakQuot where
  le := Quotient.lift₂ (fun μ ω : ContGrowthRate ↦ IsContWeaklySlower μ ω)
    fun _ _ _ _ h₁ h₂ ↦ propext
      ⟨fun h ↦ h₂.1.trans (h.trans h₁.2), fun h ↦ h₂.2.trans (h.trans h₁.1)⟩
  le_refl q := q.ind fun μ ↦ isContWeaklyFaster_refl μ
  le_trans q₁ q₂ q₃ := q₁.ind fun _ ↦ q₂.ind fun _ ↦ q₃.ind fun _ h₁₂ h₂₃ ↦ h₂₃.trans h₁₂
  le_antisymm q₁ q₂ := q₁.ind fun _ ↦ q₂.ind fun _ h₁₂ h₂₁ ↦ sound ⟨h₁₂, h₂₁⟩
@[simp, grind =] lemma mk_le_mk {μ ω : ContGrowthRate} :
    mk μ ≤ mk ω ↔ IsContWeaklySlower μ ω := Iff.rfl
end ContWeakQuot

/-- Quotient of continuous growth rates modulo equivalence `≈`, ordered by `⋘`. -/
def ContEquivQuot : Type := Quotient contEquivSetoid

namespace ContEquivQuot
/-- Canonical projection `ContGrowthRate → ContEquivQuot`. -/
def mk (μ : ContGrowthRate) : ContEquivQuot := Quotient.mk contEquivSetoid μ
@[elab_as_elim] lemma ind {motive : ContEquivQuot → Prop}
    (h : ∀ μ : ContGrowthRate, motive (mk μ)) (q : ContEquivQuot) : motive q := Quotient.ind h q
lemma sound {μ ω : ContGrowthRate} (h : IsContEquiv μ ω) : mk μ = mk ω := Quotient.sound h
@[simp, grind =] lemma mk_eq_mk {μ ω : ContGrowthRate} :
    mk μ = mk ω ↔ IsContEquiv μ ω := Quotient.eq (r := contEquivSetoid)
/-- Representative continuous growth rate chosen from a strong equivalence class. -/
noncomputable def out (q : ContEquivQuot) : ContGrowthRate := Quotient.out q
@[simp] lemma mk_out (q : ContEquivQuot) : mk q.out = q := Quotient.out_eq q
instance : PartialOrder ContEquivQuot where
  le := Quotient.lift₂ (fun μ ω : ContGrowthRate ↦ IsContTripleLE μ ω)
    fun _ _ _ _ h₁ h₂ ↦ propext
      ⟨fun h ↦ ⟨h₁.2.1.trans (h.1.trans h₂.1), h₂.2.2.2.trans (h.2.trans h₁.2.2.1)⟩,
       fun h ↦ ⟨h₁.1.trans (h.1.trans h₂.2.1), h₂.2.2.1.trans (h.2.trans h₁.2.2.2)⟩⟩
  le_refl q := q.ind fun μ ↦ isContTripleLE_refl μ
  le_trans q₁ q₂ q₃ := q₁.ind fun _ ↦ q₂.ind fun _ ↦ q₃.ind fun _ h₁₂ h₂₃ ↦ h₁₂.trans h₂₃
  le_antisymm q₁ q₂ := q₁.ind fun _ ↦ q₂.ind fun _ h₁₂ h₂₁ ↦
    sound (isContEquiv_iff_tripleLE_and_tripleLE.mpr ⟨h₁₂, h₂₁⟩)
@[simp, grind =] lemma mk_le_mk {μ ω : ContGrowthRate} :
    mk μ ≤ mk ω ↔ IsContTripleLE μ ω := Iff.rfl
end ContEquivQuot

/-- Canonical order-preserving projection from `DiscreteWeakQuot` to `DiscreteEquivQuot`. -/
def discreteWeakToEquivQuot : DiscreteWeakQuot →o DiscreteEquivQuot where
  toFun := Quotient.lift DiscreteEquivQuot.mk fun _ _ h ↦ DiscreteEquivQuot.sound h.isDiscreteEquiv
  monotone' q₁ q₂ := q₁.ind fun _ ↦ q₂.ind fun _ h ↦ h.isDiscreteTripleLE

/-- Canonical order-preserving projection from `ContWeakQuot` to `ContEquivQuot`. -/
def contWeakToEquivQuot : ContWeakQuot →o ContEquivQuot where
  toFun := Quotient.lift ContEquivQuot.mk fun _ _ h ↦ ContEquivQuot.sound h.isContEquiv
  monotone' q₁ q₂ := q₁.ind fun _ ↦ q₂.ind fun _ h ↦ h.isContTripleLE

/-- Equivalence `μ₁ ≈ μ₂` preserves the families of discrete growth rates slower and faster than
them. -/
theorem isDiscreteEquiv_faster_slower_iff {μ₁ μ₂ : ℤ → ℝ} (h : IsDiscreteEquiv μ₁ μ₂)
    (ω : ℤ → ℝ) :
    (IsDiscreteSlower ω μ₁ ↔ IsDiscreteSlower ω μ₂) ∧
      (IsDiscreteFaster ω μ₁ ↔ IsDiscreteFaster ω μ₂) :=
  ⟨⟨fun hs ↦ isDiscreteFaster_of_faster_of_almostSlower hs h.1,
    fun hs ↦ isDiscreteFaster_of_faster_of_almostSlower hs h.2.1⟩,
   ⟨fun hf ↦ isDiscreteFaster_of_almostFaster_of_faster hf h.2.2.1,
    fun hf ↦ isDiscreteFaster_of_almostFaster_of_faster hf h.2.2.2⟩⟩

/-- Equivalence `μ₁ ≈ μ₂` preserves the families of continuous growth rates slower and faster than
them. -/
theorem isContEquiv_faster_slower_iff {μ₁ μ₂ : ℝ → ℝ} (h : IsContEquiv μ₁ μ₂) (ω : ℝ → ℝ) :
    (IsContSlower ω μ₁ ↔ IsContSlower ω μ₂) ∧
      (IsContFaster ω μ₁ ↔ IsContFaster ω μ₂) :=
  ⟨⟨fun hs ↦ isContFaster_of_faster_of_almostSlower hs h.1,
    fun hs ↦ isContFaster_of_faster_of_almostSlower hs h.2.1⟩,
   ⟨fun hf ↦ isContFaster_of_almostFaster_of_faster hf h.2.2.1,
    fun hf ↦ isContFaster_of_almostFaster_of_faster hf h.2.2.2⟩⟩

/-- Monotonicity of slower and faster families along `μ₁ ⋘ μ₂` (discrete time). -/
theorem isDiscreteTripleLE_faster_slower {μ₁ μ₂ : ℤ → ℝ} (h : IsDiscreteTripleLE μ₁ μ₂)
    (ω : ℤ → ℝ) :
    (IsDiscreteSlower ω μ₁ → IsDiscreteSlower ω μ₂) ∧
      (IsDiscreteFaster ω μ₂ → IsDiscreteFaster ω μ₁) :=
  ⟨fun hs ↦ isDiscreteFaster_of_faster_of_almostSlower hs h.1,
   fun hf ↦ isDiscreteFaster_of_almostFaster_of_faster hf h.2⟩

/-- Monotonicity of slower and faster families along `μ₁ ⋘ μ₂` (continuous time). -/
theorem isContTripleLE_faster_slower {μ₁ μ₂ : ℝ → ℝ} (h : IsContTripleLE μ₁ μ₂) (ω : ℝ → ℝ) :
    (IsContSlower ω μ₁ → IsContSlower ω μ₂) ∧
      (IsContFaster ω μ₂ → IsContFaster ω μ₁) :=
  ⟨fun hs ↦ isContFaster_of_faster_of_almostSlower hs h.1,
   fun hf ↦ isContFaster_of_almostFaster_of_faster hf h.2⟩

end EquivalencesAndOrders

/-! ### 5. Section 5 concrete examples and separations -/

section ConcreteExamples

/-- Existence of a positive intersection `a* ∈ (1/2, 1)` where `contCubeExpRate a* = contPolyRate
a*`. -/
theorem exists_root_contCubeExpRate_eq_contPolyRate_Ioo :
    ∃ a ∈ Ioo (1 / 2 : ℝ) 1, contCubeExpRate a = contPolyRate a := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (t ^ 3) - (1 + t)
  have hcont : Continuous g :=
    (Real.continuous_exp.comp (continuous_pow 3)).sub (continuous_const.add continuous_id)
  have hhalf_neg : g (1 / 2) < 0 := by
    have hadd : (-(1 / 8 : ℝ)) + 1 < Real.exp (-(1 / 8 : ℝ)) :=
      Real.add_one_lt_exp (by norm_num)
    rw [Real.exp_neg] at hadd
    have h1 := (lt_inv_comm₀ (by norm_num : (0 : ℝ) < 7 / 8) (Real.exp_pos (1 / 8))).mp
      (by linarith)
    dsimp only [g]; rw [show ((1 / 2 : ℝ) ^ 3 : ℝ) = 1 / 8 by norm_num]; linarith
  have hone_pos : 0 < g 1 := by
    have hadd : (1 : ℝ) + 1 < Real.exp 1 := Real.add_one_lt_exp one_ne_zero
    dsimp only [g]; simpa using hadd
  obtain ⟨a, ha, hga⟩ := intermediate_value_Ioo (by norm_num : (1 / 2 : ℝ) ≤ 1)
    hcont.continuousOn ⟨hhalf_neg, hone_pos⟩
  refine ⟨a, ha, ?_⟩
  rw [contCubeExpRate_apply, contPolyRate_of_nonneg (by linarith [ha.1])]
  linarith

/-- Unique positive root `a* > 0` solving `contCubeExpRate a* = contPolyRate a*`. -/
theorem existsUnique_root_contCubeExpRate_eq_contPolyRate :
    ∃! a : ℝ, 0 < a ∧ contCubeExpRate a = contPolyRate a := by
  obtain ⟨a, haIoo, ha_eq⟩ := exists_root_contCubeExpRate_eq_contPolyRate_Ioo
  refine ⟨a, ⟨by linarith [haIoo.1], ha_eq⟩, fun b ⟨hb0, hb_eq⟩ ↦ ?_⟩
  by_contra hne
  let g : ℝ → ℝ := fun t ↦ Real.exp (t ^ 3) - (1 + t)
  have hg_cont : Continuous g :=
    (Real.continuous_exp.comp (continuous_pow 3)).sub (continuous_const.add continuous_id)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (Real.exp (t ^ 3) * (3 * t ^ 2) - 1) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (s ^ 3)) (Real.exp (t ^ 3) * (3 * t ^ 2)) t := by
      simpa [Nat.cast_ofNat] using (hasDerivAt_pow 3 t).exp
    have h2 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add 1
    exact h1.sub h2
  have hg0 : g 0 = 0 := by simp [g]
  have hga : g a = 0 := by
    dsimp [g]
    rw [← contCubeExpRate_apply, ← contPolyRate_of_nonneg (by linarith [haIoo.1] : 0 ≤ a), ha_eq,
      sub_self]
  have hgb : g b = 0 := by
    dsimp [g]
    rw [← contCubeExpRate_apply, ← contPolyRate_of_nonneg hb0.le, hb_eq, sub_self]
  have hrolle : ∀ x y : ℝ, 0 < x → x < y → g x = 0 → g y = 0 → False := by
    intro x y hx hxy hgx hgy
    obtain ⟨c₁, hc₁, hdc₁⟩ := exists_hasDerivAt_eq_zero hx hg_cont.continuousOn
      (hg0.trans hgx.symm) (fun t _ ↦ hg_deriv t)
    obtain ⟨c₂, hc₂, hdc₂⟩ := exists_hasDerivAt_eq_zero hxy hg_cont.continuousOn
      (hgx.trans hgy.symm) (fun t _ ↦ hg_deriv t)
    have hc1_pos : 0 < c₁ := hc₁.1
    have hc12 : c₁ < c₂ := hc₁.2.trans hc₂.1
    have hsq : c₁ ^ 2 < c₂ ^ 2 := sq_lt_sq' (by linarith) hc12
    have hexp : Real.exp (c₁ ^ 3) < Real.exp (c₂ ^ 3) :=
      Real.exp_lt_exp.mpr (pow_lt_pow_left₀ hc12 hc1_pos.le (by norm_num))
    have hstrict : Real.exp (c₁ ^ 3) * (3 * c₁ ^ 2) < Real.exp (c₂ ^ 3) * (3 * c₂ ^ 2) :=
      mul_lt_mul hexp (by linarith) (by positivity) (Real.exp_pos _).le
    linarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hrolle b a hb0 hlt hgb hga
  · exact hrolle a b (by linarith [haIoo.1]) hgt hga hgb

/-- Piecewise continuous growth rate switching between `contPolyRate` on `(-a, a)` and
`contCubeExpRate` for `|t| ≥ a`. -/
noncomputable def piecewiseCubePolyRate (a : ℝ) (t : ℝ) : ℝ :=
  if a ≤ |t| then contCubeExpRate t else contPolyRate t

lemma piecewiseCubePolyRate_def (a t : ℝ) :
    piecewiseCubePolyRate a t = if a ≤ |t| then contCubeExpRate t else contPolyRate t := rfl

@[simp, grind =] lemma piecewiseCubePolyRate_of_le_abs {a t : ℝ} (ht : a ≤ |t|) :
    piecewiseCubePolyRate a t = contCubeExpRate t := by simp [piecewiseCubePolyRate_def, ht]

@[simp, grind =] lemma piecewiseCubePolyRate_of_abs_lt {a t : ℝ} (ht : |t| < a) :
    piecewiseCubePolyRate a t = contPolyRate t := by simp [piecewiseCubePolyRate_def, not_le.mpr ht]

/-- At the positive root `a` of `contCubeExpRate a = contPolyRate a`, `piecewiseCubePolyRate a`
is a continuous growth rate on `ℝ`. -/
theorem isContGrowthRate_piecewiseCubePolyRate {a : ℝ} (ha : 0 < a)
    (heq : contCubeExpRate a = contPolyRate a) :
    IsContGrowthRate (piecewiseCubePolyRate a) := by
  let ν : ℝ → ℝ := fun t ↦ if a ≤ t then contCubeExpRate t else contPolyRate t
  have hsymm : piecewiseCubePolyRate a = symmWholeLineGrowthRate ν := by
    ext t
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · rw [symmWholeLineGrowthRate_of_neg ν ht, piecewiseCubePolyRate_def, abs_of_neg ht]
      by_cases hat : a ≤ -t
      · simp only [hat, ↓reduceIte, ν, contCubeExpRate_def, show (-t) ^ 3 = -(t ^ 3) by ring,
          Real.exp_neg, inv_inv]
      · simp only [hat, ↓reduceIte, ν]
        rw [contPolyRate_of_neg ht, contPolyRate_of_nonneg (neg_pos.mpr ht).le, sub_eq_add_neg]
    · simp [piecewiseCubePolyRate_def, ν, not_le.mpr ha]
    · rw [symmWholeLineGrowthRate_of_nonneg ν ht.le, piecewiseCubePolyRate_def, abs_of_pos ht]
  rw [hsymm]
  refine isContGrowthRate_symmWholeLineGrowthRate (by simp [ν, not_le.mpr ha])
    (fun s hs t ht hst ↦ ?_) ?_
  · have hc := isContGrowthRate_contCubeExpRate
    have hp := isContGrowthRate_contPolyRate
    by_cases has : a ≤ s
    · simpa [ν, has, has.trans hst] using hc.le_of_le hst
    · by_cases hat : a ≤ t
      · simp only [ν, has, ↓reduceIte, hat]
        exact (hp.le_of_le (not_le.mp has).le).trans (heq.symm.le.trans (hc.le_of_le hat))
      · simpa [ν, has, hat] using hp.le_of_le hst
  · refine isContGrowthRate_contCubeExpRate.tendsto_atTop.congr' ?_
    filter_upwards [eventually_ge_atTop a] with t ht
    simp [ν, ht]

private lemma isContWeakEquiv_of_const_mul_bounds {μ ω : ℝ → ℝ}
    (hμ : IsContGrowthRate μ) (hω : IsContGrowthRate ω) {c : ℝ} (hc0 : 0 < c)
    (hbd : ∀ t : ℝ, c * ω t ≤ μ t ∧ μ t ≤ c⁻¹ * ω t) :
    IsContWeakEquiv μ ω := by
  have hratio : ∀ t s : ℝ, c ^ 2 * (ω t / ω s) ≤ μ t / μ s ∧ μ t / μ s ≤ c⁻¹ ^ 2 * (ω t / ω s) :=
    fun t s ↦ by
      have hts : 0 < c * ω s := mul_pos hc0 (hω.pos s)
      refine ⟨?_, ?_⟩
      · calc
          c ^ 2 * (ω t / ω s) = (c * ω t) / (c⁻¹ * ω s) := by
            field_simp [hc0.ne', (hω.pos s).ne']
          _ ≤ μ t / μ s := div_le_div₀ (hμ.pos t).le (hbd t).1 (hμ.pos s) (hbd s).2
      · calc
          μ t / μ s ≤ (c⁻¹ * ω t) / (c * ω s) :=
            div_le_div₀ (mul_pos (inv_pos.mpr hc0) (hω.pos t)).le (hbd t).2 hts (hbd s).1
          _ = c⁻¹ ^ 2 * (ω t / ω s) := by field_simp [hc0.ne', (hω.pos s).ne']
  set m : ℝ := min (1 / 2) (c ^ 2)
  have hm0 : 0 < m := lt_min (by norm_num) (sq_pos_of_pos hc0)
  have hm1 : m < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hm_le : m ≤ c ^ 2 := min_le_right _ _
  have hm_inv : m * c⁻¹ ^ 2 ≤ 1 :=
    (mul_le_mul_of_nonneg_right hm_le (by positivity)).trans
      (by field_simp [hc0.ne'] : c ^ 2 * c⁻¹ ^ 2 = 1).le
  refine ⟨(isContWeaklyFaster_iff_exists_mul_div_le hω hμ).mpr ⟨m, ⟨hm0, hm1⟩, fun t s _ ↦ ?_⟩,
    (isContWeaklyFaster_iff_exists_mul_div_le hμ hω).mpr ⟨m, ⟨hm0, hm1⟩, fun t s _ ↦ ?_⟩⟩
  · calc
      m * (μ t / μ s) ≤ m * (c⁻¹ ^ 2 * (ω t / ω s)) :=
        mul_le_mul_of_nonneg_left (hratio t s).2 hm0.le
      _ = (m * c⁻¹ ^ 2) * (ω t / ω s) := by ring
      _ ≤ 1 * (ω t / ω s) := mul_le_mul_of_nonneg_right hm_inv (hω.div_pos t s).le
      _ = ω t / ω s := one_mul _
  · exact (mul_le_mul_of_nonneg_right hm_le (hω.div_pos t s).le).trans (hratio t s).1

/-- At the positive root `a` of `contCubeExpRate a = contPolyRate a`, `piecewiseCubePolyRate a`
is weakly equivalent to `contCubeExpRate`. -/
theorem isContWeakEquiv_piecewiseCubePolyRate {a : ℝ} (ha : 0 < a)
    (heq : contCubeExpRate a = contPolyRate a) :
    IsContWeakEquiv (piecewiseCubePolyRate a) contCubeExpRate := by
  have hpc := isContGrowthRate_piecewiseCubePolyRate ha heq
  have hc := isContGrowthRate_contCubeExpRate
  set C : ℝ := contCubeExpRate a
  have hC1 : 1 ≤ C := hc.one_le_of_nonneg ha.le
  have hCpos : 0 < C := hc.pos a
  have hc_neg : contCubeExpRate (-a) = C⁻¹ := by
    rw [contCubeExpRate_apply, show (-a) ^ 3 = -(a ^ 3) by ring, Real.exp_neg,
      ← contCubeExpRate_apply]
  have hpc_neg : piecewiseCubePolyRate a (-a) = C⁻¹ := by
    rw [piecewiseCubePolyRate_of_le_abs (by rw [abs_neg, abs_of_pos ha]), hc_neg]
  have hpc_pos : piecewiseCubePolyRate a a = C :=
    piecewiseCubePolyRate_of_le_abs (by rw [abs_of_pos ha])
  have hc0 : 0 < (C ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hCpos)
  have hc1 : (C ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hC1)
  refine isContWeakEquiv_of_const_mul_bounds hpc hc hc0 fun t ↦ ?_
  by_cases hat : a ≤ |t|
  · rw [piecewiseCubePolyRate_of_le_abs hat, inv_inv]
    exact ⟨mul_le_of_le_one_left (hc.pos t).le hc1,
      le_mul_of_one_le_left (hc.pos t).le (one_le_pow₀ hC1)⟩
  · have ht := not_le.mp hat
    have hta : t ≤ a := (le_abs_self t).trans ht.le
    have hna : -a ≤ t := by linarith [neg_abs_le t, ht.le]
    have hp1 : C⁻¹ ≤ piecewiseCubePolyRate a t := hpc_neg ▸ hpc.le_of_le hna
    have hp2 : piecewiseCubePolyRate a t ≤ C := hpc_pos ▸ hpc.le_of_le hta
    have hc1' : C⁻¹ ≤ contCubeExpRate t := hc_neg ▸ hc.le_of_le hna
    have hc2' : contCubeExpRate t ≤ C := hc.le_of_le hta
    rw [inv_inv]
    exact ⟨by calc
        (C ^ 2)⁻¹ * contCubeExpRate t ≤ (C ^ 2)⁻¹ * C := mul_le_mul_of_nonneg_left hc2' hc0.le
        _ = C⁻¹ := by field_simp [hCpos.ne']
        _ ≤ piecewiseCubePolyRate a t := hp1,
      by calc
        piecewiseCubePolyRate a t ≤ C := hp2
        _ = C ^ 2 * C⁻¹ := by field_simp [hCpos.ne']
        _ ≤ C ^ 2 * contCubeExpRate t := mul_le_mul_of_nonneg_left hc1' (sq_nonneg C)⟩

private lemma equiv_rpow_aux {ι : Type*} [Preorder ι] {ω : ι → ℝ} (hω : ∀ i, 0 < ω i)
    {θ : ℝ} (hθ : 0 < θ) :
    (∀ α : ℝ, α < 0 → ∃ M α' : ℝ, 1 ≤ M ∧ α' < 0 ∧ ∀ k n : ι, n ≤ k →
      (ω k / ω n) ^ α ≤ M * (ω k ^ θ / ω n ^ θ) ^ α') ∧
    (∀ α : ℝ, α < 0 → ∃ M α' : ℝ, 1 ≤ M ∧ α' < 0 ∧ ∀ k n : ι, n ≤ k →
      (ω k ^ θ / ω n ^ θ) ^ α ≤ M * (ω k / ω n) ^ α') := by
  have hrpow : ∀ k n : ι, ω k ^ θ / ω n ^ θ = (ω k / ω n) ^ θ := fun k n ↦
    (Real.div_rpow (hω k).le (hω n).le θ).symm
  refine ⟨fun α hα ↦ ⟨1, α / θ, le_rfl, div_neg_of_neg_of_pos hα hθ, fun k n _ ↦ ?_⟩,
    fun α hα ↦ ⟨1, α * θ, le_rfl, mul_neg_of_neg_of_pos hα hθ, fun k n _ ↦ ?_⟩⟩
  · rw [one_mul, hrpow, ← Real.rpow_mul (_root_.div_pos (hω k) (hω n)).le,
      mul_div_cancel₀ _ hθ.ne']
  · rw [one_mul, hrpow, ← Real.rpow_mul (_root_.div_pos (hω k) (hω n)).le, mul_comm θ α]

/-- Positive powers `k ↦ ω k ^ θ` (`θ > 0`) are strongly equivalent (`≈`) to `ω` (discrete). -/
theorem isDiscreteEquiv_rpow {ω : ℤ → ℝ} (hω : ∀ k : ℤ, 0 < ω k) {θ : ℝ} (hθ : 0 < θ) :
    IsDiscreteEquiv (fun k ↦ ω k ^ θ) ω :=
  (isDiscreteEquiv_iff_almostSlower (fun k ↦ Real.rpow_pos_of_pos (hω k) θ) hω).mpr
    (equiv_rpow_aux hω hθ)

/-- Positive powers `t ↦ ω t ^ θ` (`θ > 0`) are strongly equivalent (`≈`) to `ω` (continuous). -/
theorem isContEquiv_rpow {ω : ℝ → ℝ} (hω : ∀ t : ℝ, 0 < ω t) {θ : ℝ} (hθ : 0 < θ) :
    IsContEquiv (fun t ↦ ω t ^ θ) ω :=
  (isContEquiv_iff_almostSlower (fun t ↦ Real.rpow_pos_of_pos (hω t) θ) hω).mpr
    (equiv_rpow_aux hω hθ)

private lemma not_rpow_weaklySlower_of_gt_one {m θ x : ℝ} (hm0 : 0 < m) (hθ : 1 < θ)
    (hx : 0 < x) (h1 : m * (x ^ θ / (1 : ℝ) ^ θ) ≤ x / 1) :
    x ≤ m⁻¹ ^ (θ - 1)⁻¹ := by
  have hθ1 : 0 < θ - 1 := sub_pos.mpr hθ
  rw [Real.one_rpow, div_one, div_one] at h1
  have hsplit : x ^ θ = x * x ^ (θ - 1) := by
    nth_rw 2 [← Real.rpow_one x]
    rw [← Real.rpow_add hx, add_sub_cancel]
  rw [hsplit] at h1
  have hpow_le : m * x ^ (θ - 1) ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_right h1 (inv_pos.mpr hx).le, mul_inv_cancel₀ hx.ne']
  have hpow_le' : x ^ (θ - 1) ≤ m⁻¹ := by
    calc
      x ^ (θ - 1) = m⁻¹ * (m * x ^ (θ - 1)) := by field_simp [hm0.ne']
      _ ≤ m⁻¹ * 1 := mul_le_mul_of_nonneg_left hpow_le (inv_pos.mpr hm0).le
      _ = m⁻¹ := mul_one _
  have hres := Real.rpow_le_rpow (Real.rpow_nonneg hx.le _) hpow_le' (inv_nonneg.mpr hθ1.le)
  rwa [← Real.rpow_mul hx.le, mul_inv_cancel₀ hθ1.ne', Real.rpow_one] at hres

/-- For `θ > 1`, `k ↦ ω k ^ θ` is not weakly equivalent (`≁`) to `ω` (discrete). -/
theorem not_isDiscreteWeakEquiv_rpow {ω : ℤ → ℝ} (hω : IsTwoSidedDiscreteGrowthRate ω)
    {θ : ℝ} (hθ : 1 < θ) :
    ¬ IsDiscreteWeakEquiv (fun k ↦ ω k ^ θ) ω := fun h ↦ by
  obtain ⟨m, ⟨hm0, _⟩, hbd⟩ := (isDiscreteWeaklyFaster_iff_exists_mul_div_le
    hω (isTwoSidedDiscreteGrowthRate_rpow hω (by linarith))).mp h.1
  obtain ⟨k, hkM, hk0⟩ := ((hω.tendsto_atTop.eventually_gt_atTop (m⁻¹ ^ (θ - 1)⁻¹)).and
    (eventually_ge_atTop (0 : ℤ))).exists
  have h1 := hbd k 0 hk0
  rw [hω.apply_zero] at h1
  linarith [not_rpow_weaklySlower_of_gt_one hm0 hθ (hω.pos k) h1]

/-- For `θ > 1`, `t ↦ ω t ^ θ` is not weakly equivalent (`≁`) to `ω` (continuous). -/
theorem not_isContWeakEquiv_rpow {ω : ℝ → ℝ} (hω : IsContGrowthRate ω) {θ : ℝ} (hθ : 1 < θ) :
    ¬ IsContWeakEquiv (fun t ↦ ω t ^ θ) ω := fun h ↦ by
  obtain ⟨m, ⟨hm0, _⟩, hbd⟩ := (isContWeaklyFaster_iff_exists_mul_div_le
    hω (isContGrowthRate_rpow hω (by linarith))).mp h.1
  obtain ⟨t, htM, ht0⟩ := ((hω.tendsto_atTop.eventually_gt_atTop (m⁻¹ ^ (θ - 1)⁻¹)).and
    (eventually_ge_atTop (0 : ℝ))).exists
  have h1 := hbd t 0 ht0
  rw [hω.apply_zero] at h1
  linarith [not_rpow_weaklySlower_of_gt_one hm0 hθ (hω.pos t) h1]

/-- Concrete witness `θ = 2` on `discreteExpZRate`: `exp(2k) ≈ exp(k)`. -/
theorem isDiscreteEquiv_exp_sq :
    IsDiscreteEquiv (fun k ↦ discreteExpZRate k ^ (2 : ℝ)) discreteExpZRate :=
  isDiscreteEquiv_rpow isTwoSidedDiscreteGrowthRate_discreteExpZRate.pos (by norm_num)

/-- Concrete witness `θ = 2` on `discreteExpZRate`: `exp(2k) ≁ exp(k)`. -/
theorem not_isDiscreteWeakEquiv_exp_sq :
    ¬ IsDiscreteWeakEquiv (fun k ↦ discreteExpZRate k ^ (2 : ℝ)) discreteExpZRate :=
  not_isDiscreteWeakEquiv_rpow isTwoSidedDiscreteGrowthRate_discreteExpZRate (by norm_num)

private lemma exp_three_mul_eq_rpow :
    (fun t : ℝ ↦ Real.exp (3 * t)) = (fun t : ℝ ↦ Real.exp t ^ (3 : ℝ)) := by
  funext t; rw [Real.rpow_def_of_pos (Real.exp_pos t), Real.log_exp, mul_comm]

/-- `t ↦ exp (3 * t)` is a continuous growth rate. -/
theorem isContGrowthRate_exp_three_mul : IsContGrowthRate (fun t ↦ Real.exp (3 * t)) := by
  rw [exp_three_mul_eq_rpow]; exact isContGrowthRate_rpow isContGrowthRate_exp (by norm_num)

/-- `t ↦ exp (3 * t)` is equivalent (`≈`) to `Real.exp`. -/
theorem isContEquiv_exp_three_mul : IsContEquiv (fun t ↦ Real.exp (3 * t)) Real.exp := by
  rw [exp_three_mul_eq_rpow]; exact isContEquiv_rpow Real.exp_pos (by norm_num)

/-- `t ↦ exp (3 * t)` is not weakly equivalent (`≁`) to `Real.exp`. -/
theorem not_isContWeakEquiv_exp_three_mul :
    ¬ IsContWeakEquiv (fun t ↦ Real.exp (3 * t)) Real.exp := by
  rw [exp_three_mul_eq_rpow]; exact not_isContWeakEquiv_rpow isContGrowthRate_exp (by norm_num)

/-- `t ↦ exp (3 * t)` is not faster (`≫`) than `Real.exp`. -/
theorem not_isContFaster_exp_three_mul :
    ¬ IsContFaster (fun t ↦ Real.exp (3 * t)) Real.exp := by
  rw [exp_three_mul_eq_rpow]; exact not_isContFaster_rpow isContGrowthRate_exp (by norm_num)

/-- `Real.exp` is not faster (`≫`) than `t ↦ exp (3 * t)`. -/
theorem not_isContFaster_exp_of_three_mul :
    ¬ IsContFaster Real.exp (fun t ↦ Real.exp (3 * t)) := fun hf ↦
  not_isContWeakEquiv_exp_three_mul ⟨hf.isContWeaklyFaster, by
    rw [exp_three_mul_eq_rpow]; exact isContWeaklyFaster_rpow isContGrowthRate_exp (by norm_num)⟩

/-- Hybrid discrete growth rate equal to `discreteQuadExpZRate` on `k ≥ 0` and
`discreteExpZRate` on `k < 0`, strictly separating `≪` from `⋘`. -/
noncomputable def discreteExpQuadSepRate (k : ℤ) : ℝ :=
  if 0 ≤ k then discreteQuadExpZRate k else discreteExpZRate k

lemma discreteExpQuadSepRate_def (k : ℤ) :
    discreteExpQuadSepRate k = if 0 ≤ k then discreteQuadExpZRate k else discreteExpZRate k := rfl

@[simp, grind =] lemma discreteExpQuadSepRate_of_nonneg {k : ℤ} (hk : 0 ≤ k) :
    discreteExpQuadSepRate k = discreteQuadExpZRate k := by simp [discreteExpQuadSepRate_def, hk]

@[simp, grind =] lemma discreteExpQuadSepRate_of_neg {k : ℤ} (hk : k < 0) :
    discreteExpQuadSepRate k = discreteExpZRate k := by
  simp [discreteExpQuadSepRate_def, not_le.mpr hk]

/-- `discreteExpQuadSepRate` is a two-sided discrete growth rate on `ℤ`. -/
theorem isTwoSidedDiscreteGrowthRate_discreteExpQuadSepRate :
    IsTwoSidedDiscreteGrowthRate discreteExpQuadSepRate := by
  have he := isTwoSidedDiscreteGrowthRate_discreteExpZRate
  have hq := isTwoSidedDiscreteGrowthRate_discreteQuadExpZRate
  refine ⟨fun k ↦ ?_, by simp, fun m n hmn ↦ ?_, ?_, ?_⟩
  · by_cases hk : 0 ≤ k
    · rw [discreteExpQuadSepRate_of_nonneg hk]; exact hq.pos k
    · rw [discreteExpQuadSepRate_of_neg (not_le.mp hk)]; exact he.pos k
  · by_cases hm : 0 ≤ m
    · rw [discreteExpQuadSepRate_of_nonneg hm, discreteExpQuadSepRate_of_nonneg (hm.trans hmn)]
      exact hq.le_of_le hmn
    · have hmlt : m < 0 := not_le.mp hm
      rw [discreteExpQuadSepRate_of_neg hmlt]
      by_cases hn : 0 ≤ n
      · rw [discreteExpQuadSepRate_of_nonneg hn]
        exact (he.le_one_of_nonpos hmlt.le).trans (hq.one_le_of_nonneg hn)
      · rw [discreteExpQuadSepRate_of_neg (not_le.mp hn)]; exact he.le_of_le hmn
  · refine hq.tendsto_atTop.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℤ)] with k hk
    exact (discreteExpQuadSepRate_of_nonneg hk).symm
  · refine he.tendsto_atBot.congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℤ)] with k hk
    exact (discreteExpQuadSepRate_of_neg hk).symm

/-- `discreteExpQuadSepRate` is weakly faster than `discreteExpZRate`, hence
`discreteExpZRate ⋘ discreteExpQuadSepRate`. -/
theorem isDiscreteTripleLE_exp_sep :
    IsDiscreteTripleLE discreteExpZRate discreteExpQuadSepRate := by
  have hwf : IsDiscreteWeaklyFaster discreteExpQuadSepRate discreteExpZRate := fun α hα ↦ by
    refine ⟨1, le_rfl, fun k n hnk ↦ ?_⟩
    rw [one_mul]
    have hratio : discreteExpZRate k / discreteExpZRate n ≤
        discreteExpQuadSepRate k / discreteExpQuadSepRate n := by
      by_cases hn : 0 ≤ n
      · have hk : 0 ≤ k := hn.trans hnk
        rw [discreteExpQuadSepRate_of_nonneg hk, discreteExpQuadSepRate_of_nonneg hn,
          discreteQuadExpZRate_of_nonneg hk, discreteQuadExpZRate_of_nonneg hn,
          discreteExpZRate_apply, discreteExpZRate_apply, ← Real.exp_sub, ← Real.exp_sub]
        refine Real.exp_le_exp.mpr ?_
        have hnk_r : (n : ℝ) ≤ (k : ℝ) := Int.cast_le.mpr hnk
        rcases hn.eq_or_lt with rfl | hn_pos
        · have hk_int : (0 : ℤ) ≤ k := by omega
          rcases hk_int.eq_or_lt with rfl | hk_pos
          · simp
          · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
            push_cast; nlinarith
        · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by linarith
          nlinarith
      · have hnlt : n < 0 := not_le.mp hn
        rw [discreteExpQuadSepRate_of_neg hnlt]
        by_cases hk : 0 ≤ k
        · rw [discreteExpQuadSepRate_of_nonneg hk, discreteQuadExpZRate_of_nonneg hk,
            discreteExpZRate_apply, discreteExpZRate_apply, ← Real.exp_sub, ← Real.exp_sub]
          refine Real.exp_le_exp.mpr ?_
          rcases hk.eq_or_lt with rfl | hk_pos
          · simp
          · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
            nlinarith
        · rw [discreteExpQuadSepRate_of_neg (not_le.mp hk)]
    exact Real.rpow_le_rpow_of_nonpos
      (isTwoSidedDiscreteGrowthRate_discreteExpZRate.div_pos k n) hratio hα.le
  exact ⟨hwf.isDiscreteAlmostSlower, hwf.isDiscreteAlmostFaster⟩

/-- `discreteExpZRate` and `discreteExpQuadSepRate` are not equivalent (`≉`). -/
theorem not_isDiscreteEquiv_exp_sep :
    ¬ IsDiscreteEquiv discreteExpZRate discreteExpQuadSepRate := fun h ↦ by
  obtain ⟨M, α', hM, hα', hbd⟩ := h.2.1 (-1) (by norm_num)
  have hneg_pos : 0 < -α' := neg_pos.mpr hα'
  have hle : ∀ n : ℕ, (-α') * (n : ℝ) ^ 2 - (n : ℝ) ≤ Real.log M := fun n ↦ by
    have h1 := hbd (n : ℤ) 0 (Int.natCast_nonneg n)
    rw [discreteExpQuadSepRate_of_nonneg (Int.natCast_nonneg n),
      discreteExpQuadSepRate_of_nonneg le_rfl, discreteQuadExpZRate_zero, div_one,
      discreteQuadExpZRate_of_nonneg (Int.natCast_nonneg n), discreteExpZRate_apply,
      discreteExpZRate_apply, Int.cast_zero, Real.exp_zero, div_one,
      Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
      Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp] at h1
    push_cast at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-((n : ℝ) ^ 2 * α'))).le
    rw [mul_assoc M] at h2
    nth_rw 2 [← Real.exp_add] at h2
    rw [add_neg_cancel, Real.exp_zero, mul_one, ← Real.exp_add] at h2
    have hlog := Real.log_le_log (Real.exp_pos _) h2
    rw [Real.log_exp] at hlog
    linarith
  have hm0 : 0 ≤ Real.log M := Real.log_nonneg hM
  obtain ⟨N, hN⟩ := exists_nat_gt ((Real.log M + 1) / (-α') + 1)
  have hpos_q : 0 < (Real.log M + 1) / (-α') := by positivity
  have hN_pos : (1 : ℝ) ≤ (N : ℝ) := by linarith
  have h2 : Real.log M + 1 < (-α') * (N : ℝ) := (div_lt_iff₀' hneg_pos).mp (by linarith)
  have h3 : (N : ℝ) * (Real.log M + 1) < (N : ℝ) * ((-α') * (N : ℝ)) :=
    mul_lt_mul_of_pos_left h2 (by linarith)
  have h4 : Real.log M ≤ (N : ℝ) * Real.log M := le_mul_of_one_le_left hm0 hN_pos
  have h5 : (N : ℝ) * (-α' * (N : ℝ)) = (-α') * (N : ℝ) ^ 2 := by ring
  have h6 : (N : ℝ) * (Real.log M + 1) = (N : ℝ) * Real.log M + (N : ℝ) := by ring
  rw [h5, h6] at h3
  linarith [hle N]

/-- `discreteExpQuadSepRate` is not faster (`≫`) than `discreteExpZRate`. -/
theorem not_isDiscreteFaster_sep_exp :
    ¬ IsDiscreteFaster discreteExpQuadSepRate discreteExpZRate := fun h ↦ by
  obtain ⟨M, _, hbd⟩ := h (-1) (-2) (by norm_num) (by norm_num)
  have hle : ∀ n : ℕ, 1 ≤ n → Real.exp (n : ℝ) ≤ M := fun n hn ↦ by
    have h1 := hbd 0 (-(n : ℤ)) (by omega)
    rw [discreteExpQuadSepRate_of_nonneg le_rfl, discreteExpQuadSepRate_of_neg (by omega),
      discreteQuadExpZRate_zero, discreteExpZRate_apply, discreteExpZRate_apply,
      Int.cast_zero, Int.cast_neg, Int.cast_natCast, Real.exp_zero, one_div,
      Real.rpow_neg_one, inv_inv, ← Real.exp_neg, Real.rpow_def_of_pos (Real.exp_pos _),
      Real.log_exp] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (2 * (n : ℝ))).le
    rw [← Real.exp_add, show -(n : ℝ) + 2 * (n : ℝ) = (n : ℝ) by ring, mul_assoc M,
      ← Real.exp_add, show _ + _ = (0 : ℝ) by ring, Real.exp_zero, mul_one] at h2
    exact h2
  obtain ⟨N, hN⟩ := exists_nat_gt M
  have hexp : ((N + 1 : ℕ) : ℝ) < Real.exp ((N + 1 : ℕ) : ℝ) := by
    linarith [Real.add_one_lt_exp (by positivity : ((N + 1 : ℕ) : ℝ) ≠ 0)]
  have hMlt : M < ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
  linarith [hle (N + 1) (by omega)]

/-- Quotient separation witnesses: `discreteExpGrowthRate < discreteExpQuadSepGrowthRate` in
`DiscreteEquivQuot` while `¬ IsDiscreteFaster discreteExpQuadSepRate discreteExpZRate`. -/
theorem discreteEquivQuot_exp_lt_sep :
    DiscreteEquivQuot.mk discreteExpGrowthRate <
      DiscreteEquivQuot.mk
        ⟨discreteExpQuadSepRate, isTwoSidedDiscreteGrowthRate_discreteExpQuadSepRate⟩ :=
  lt_of_le_not_ge isDiscreteTripleLE_exp_sep fun hge ↦
    not_isDiscreteEquiv_exp_sep
      (isDiscreteEquiv_iff_tripleLE_and_tripleLE.mpr ⟨isDiscreteTripleLE_exp_sep, hge⟩)

/-- Quotient witness on `DiscreteWeakQuot`: `discreteAltExpZRate` and `discreteExpZRate` define
the same weak equivalence class despite being distinct functions. -/
theorem discreteWeakQuot_altExp_eq_exp :
    DiscreteWeakQuot.mk ⟨discreteAltExpZRate, isTwoSidedDiscreteGrowthRate_discreteAltExpZRate⟩ =
      DiscreteWeakQuot.mk discreteExpGrowthRate :=
  DiscreteWeakQuot.sound
    ⟨isDiscreteWeaklyFaster_exp_discreteAltExpZRate, isDiscreteWeaklyFaster_discreteAltExpZRate_exp⟩

/-- Quotient witness on `ContWeakQuot`: `contAltExpRate` and `Real.exp` define the same weak
equivalence class despite being distinct functions. -/
theorem contWeakQuot_altExp_eq_exp :
    ContWeakQuot.mk ⟨contAltExpRate, isContGrowthRate_contAltExpRate⟩ =
      ContWeakQuot.mk contExpGrowthRate :=
  ContWeakQuot.sound ⟨isContWeaklyFaster_exp_contAltExpRate, isContWeaklyFaster_contAltExpRate_exp⟩

/-- Quotient witnesses on `ContEquivQuot` vs `ContWeakQuot`: `t ↦ exp(3t)` equals `exp` in
`ContEquivQuot` while remaining distinct in `ContWeakQuot`. -/
theorem contEquivQuot_expThree_eq_and_weak_ne :
    ContEquivQuot.mk ⟨fun t ↦ Real.exp (3 * t), isContGrowthRate_exp_three_mul⟩ =
        ContEquivQuot.mk contExpGrowthRate ∧
      ContWeakQuot.mk ⟨fun t ↦ Real.exp (3 * t), isContGrowthRate_exp_three_mul⟩ ≠
        ContWeakQuot.mk contExpGrowthRate :=
  ⟨ContEquivQuot.sound isContEquiv_exp_three_mul,
   fun h ↦ not_isContWeakEquiv_exp_three_mul (ContWeakQuot.mk_eq_mk.mp h)⟩

end ConcreteExamples

end Papers.arxiv_2507_21940
