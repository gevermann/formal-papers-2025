module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lisa Sauermann, Zixuan Xu, "Improved lower
   bound for hypercube edge slicing", arXiv:2510.16592, https://arxiv.org/abs/2510.16592.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16592.ConstructX
public import Papers.arxiv_2510_16592.HyperplaneWiggle

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Main Lower Bound for Hypercube Edge Slicing

This module completes the formalization of Sauermann and Xu ("Improved lower bound for hypercube
edge slicing", `arXiv:2510.16592`) under standard Lean axioms, proving the main lower bound
$|\mathcal{H}| > n^{13/19} / (10^{11} \log^{32/19} n)$ for hyperplane collections slicing all
edges of the $n$-dimensional hypercube $\{\pm 1\}^n$ (and $\{0, 1\}^n$) for $n \ge 2 \cdot 10^8$.

## Main declarations

* `n₀Main`, `n₀Main_def`: explicit dimension threshold `2 * 10 ^ 8`.
* `combineParts`, `combineParts_def`, `combineParts_mem_left`, `combineParts_mem_right`,
  `sum_mul_bangSignVec_combineParts`: sign-vector assembly from coordinate parts `(N₁, N₂)`.
* `exists_good_X_and_w`: existence of a fractional vector `X : ↥N₁ → ℝ` in `[-1 / 2, 1 / 2]` and
  a sign vector `w : ↥N₂ → Bool` separating all `K₂` hyperplanes and all but at most
  `√n / 200` hyperplanes in `K₁`.
* `prob_far_hyperplane_slice_le`: Chernoff–Hoeffding tail bound `2 / n^4` for far hyperplanes in
  `K₁ \ K₁*`.
* `prob_close_hyperplane_slice_le`: biased Erdős–Littlewood–Offord bound `100 / √n` averaged over
  a uniformly random coordinate `h ∈ N₁`.
* `card_gt_of_signSlicesAllEdges`, `exists_threshold_card_gt_of_signSlicesAllEdges`: main lower
  bound on $\{\pm 1\}^n$ edge-slicing families.
* `card_gt_of_booleanCube_slicesAllEdges`,
  `exists_threshold_card_gt_of_booleanCube_slicesAllEdges`: transported lower bound on $\{0, 1\}^n$
  edge-slicing families.
* `signSlicesAllEdges_n₀Main_witness`: concrete non-vacuity witness at dimension `n₀Main`.

## Source correspondence

* Main theorem (`thm:main` in `main.tex`): `card_gt_of_signSlicesAllEdges`,
  `exists_threshold_card_gt_of_signSlicesAllEdges`, `card_gt_of_booleanCube_slicesAllEdges`,
  `exists_threshold_card_gt_of_booleanCube_slicesAllEdges`.
* Key separation lemma (`lem:key-lemma` in `main.tex`): `exists_good_X_and_w`.
* Far-hyperplane slicing bound (`claim:prob-far-hyperplane-slice` in `main.tex`):
  `prob_far_hyperplane_slice_le`.
* Close-hyperplane slicing bound (`claim:prob-close-hyperplane-slice` in `main.tex`):
  `prob_close_hyperplane_slice_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_16592

open MeasureTheory ProbabilityTheory
open scoped ENNReal Finset

/-! ### Dimension Threshold and Assembly Helpers -/

section ThresholdAndAssembly

/-- Explicit dimension threshold `2 * 10 ^ 8` for the main edge-slicing lower bound. -/
def n₀Main : ℕ := 2 * 10 ^ 8

/-- Definitional unfolding of `n₀Main`. -/
theorem n₀Main_def : n₀Main = 2 * 10 ^ 8 := rfl

private lemma measurable_of_finite_singleton {α β : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) : Measurable f :=
  fun s _ ↦ (Set.to_countable (f ⁻¹' s)).measurableSet

private lemma measurableSet_of_finite_singleton {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Set α) : MeasurableSet s :=
  (Set.to_countable s).measurableSet

private lemma lowerBound_negRpow_eq_div {n : ℕ} (hn : 2 ≤ n) :
    (10 : ℝ)⁻¹ ^ 11 * (n : ℝ) ^ (13 / 19 : ℝ) * (Real.log (n : ℝ)) ^ (-32 / 19 : ℝ) =
      (n : ℝ) ^ (13 / 19 : ℝ) / ((10 : ℝ) ^ 11 * (Real.log (n : ℝ)) ^ (32 / 19 : ℝ)) := by
  have hn_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_pos : 0 < Real.log (n : ℝ) :=
    lt_of_lt_of_le (by linarith [Real.log_two_gt_d9]) (Real.log_le_log (by norm_num) hn_ge)
  rw [show (-32 / 19 : ℝ) = -(32 / 19) by norm_num, Real.rpow_neg hlog_pos.le, inv_pow]
  field_simp

/-- Assemble a Boolean sign vector on `Fin n` from `y : Fin N₁.card → Bool` (indexed via
`eN : ↥N₁ ≃ Fin N₁.card`) on `N₁` and `w : ↥N₂ → Bool` on `N₂`, given `N₁ ∪ N₂ = Finset.univ`. -/
def combineParts {n : ℕ} {N₁ N₂ : Finset (Fin n)} (hN_union : N₁ ∪ N₂ = Finset.univ)
    (eN : ↥N₁ ≃ Fin N₁.card) (y : Fin N₁.card → Bool) (w : ↥N₂ → Bool) (j : Fin n) : Bool :=
  if hj₁ : j ∈ N₁ then y (eN ⟨j, hj₁⟩)
  else
    w ⟨j, (Finset.mem_union.mp (hN_union ▸ Finset.mem_univ j)).resolve_left hj₁⟩

/-- Definitional unfolding of `combineParts`. -/
theorem combineParts_def {n : ℕ} {N₁ N₂ : Finset (Fin n)} (hN_union : N₁ ∪ N₂ = Finset.univ)
    (eN : ↥N₁ ≃ Fin N₁.card) (y : Fin N₁.card → Bool) (w : ↥N₂ → Bool) (j : Fin n) :
    combineParts hN_union eN y w j =
      if hj₁ : j ∈ N₁ then y (eN ⟨j, hj₁⟩)
      else
        w ⟨j, (Finset.mem_union.mp (hN_union ▸ Finset.mem_univ j)).resolve_left hj₁⟩ :=
  rfl

/-- On coordinates `j ∈ N₁`, `combineParts` evaluates to `y (eN ⟨j, hj₁⟩)`. -/
theorem combineParts_mem_left {n : ℕ} {N₁ N₂ : Finset (Fin n)} (hN_union : N₁ ∪ N₂ = Finset.univ)
    (eN : ↥N₁ ≃ Fin N₁.card) (y : Fin N₁.card → Bool) (w : ↥N₂ → Bool)
    {j : Fin n} (hj₁ : j ∈ N₁) :
    combineParts hN_union eN y w j = y (eN ⟨j, hj₁⟩) := by
  simp [combineParts, hj₁]

/-- On coordinates `j ∈ N₂`, `combineParts` evaluates to `w ⟨j, hj₂⟩` whenever `N₁` and `N₂`
are disjoint. -/
theorem combineParts_mem_right {n : ℕ} {N₁ N₂ : Finset (Fin n)}
    (hN_disj : Disjoint N₁ N₂) (hN_union : N₁ ∪ N₂ = Finset.univ)
    (eN : ↥N₁ ≃ Fin N₁.card) (y : Fin N₁.card → Bool) (w : ↥N₂ → Bool)
    {j : Fin n} (hj₂ : j ∈ N₂) :
    combineParts hN_union eN y w j = w ⟨j, hj₂⟩ := by
  have hj₁ : j ∉ N₁ := Finset.disjoint_right.mp hN_disj hj₂
  simp [combineParts, hj₁]

/-- Splitting the inner product of `a : Fin n → ℝ` with `Matrix.bangSignVec (combineParts ...)`
into the `Fin N₁.card` sum and the `↥N₂` sum. -/
theorem sum_mul_bangSignVec_combineParts {n : ℕ} {N₁ N₂ : Finset (Fin n)}
    (hN_disj : Disjoint N₁ N₂) (hN_union : N₁ ∪ N₂ = Finset.univ)
    (eN : ↥N₁ ≃ Fin N₁.card) (a : Fin n → ℝ) (y : Fin N₁.card → Bool) (w : ↥N₂ → Bool) :
    ∑ j : Fin n, a j * Matrix.bangSignVec (combineParts hN_union eN y w) j =
      (∑ r : Fin N₁.card, a (eN.symm r).1 * Matrix.bangSignVec y r) +
        ∑ j : ↥N₂, a j.1 * Matrix.bangSignVec w j := by
  rw [← hN_union, Finset.sum_union hN_disj]
  congr 1
  · rw [← Finset.sum_coe_sort N₁]
    have hcongr : ∑ j : ↥N₁, a j.1 * Matrix.bangSignVec (combineParts hN_union eN y w) j.1 =
        ∑ j : ↥N₁, a (eN.symm (eN j)).1 * Matrix.bangSignVec y (eN j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.bangSignVec_apply, combineParts_mem_left hN_union eN y w j.2,
        ← Matrix.bangSignVec_apply, eN.symm_apply_apply]
    rw [hcongr]
    exact eN.sum_comp (fun r : Fin N₁.card ↦ a (eN.symm r).1 * Matrix.bangSignVec y r)
  · rw [← Finset.sum_coe_sort N₂]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.bangSignVec_apply, combineParts_mem_right hN_disj hN_union eN y w j.2,
      ← Matrix.bangSignVec_apply]

end ThresholdAndAssembly

/-! ### Key Separation Lemma -/

section KeyLemma

private lemma exists_good_w {k n : ℕ} (hn : n₀Main ≤ n)
    (hk : (k : ℝ) ≤ (10 : ℝ)⁻¹ ^ 11 * (n : ℝ) ^ (13 / 19 : ℝ) * (Real.log (n : ℝ)) ^ (-32 / 19 : ℝ))
    (A : Matrix (Fin k) (Fin n) ℝ) (b : Fin k → ℝ)
    (K₂ : Finset (Fin k)) (N₂ : Finset (Fin n))
    (hK₂ : ∀ i ∈ K₂, ContainsScales (fun j : ↥N₂ ↦ A i j.1) ⌈250 * Real.log (n : ℝ)⌉₊ 100) :
    ∃ w : ↥N₂ → Bool,
      ∀ i ∈ K₂, 2 * Real.sqrt (n : ℝ) < |∑ j : ↥N₂, A i j.1 * Matrix.bangSignVec w j - b i| := by
  classical
  have hm0_n : m₀ConstructX ≤ n :=
    (by norm_num [m₀ConstructX_def, n₀Main_def] : m₀ConstructX ≤ n₀Main).trans hn
  have hn_ge : (2 * 10 ^ 8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (n₀Main_def ▸ hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog18 : (18 : ℝ) < Real.log (n : ℝ) := eighteen_lt_log_of_m0_le hm0_n
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  let s : ℕ := ⌈250 * Real.log (n : ℝ)⌉₊
  let s' : ℕ := ⌈200 * Real.log (n : ℝ)⌉₊
  have hs'_ge100 : 100 ≤ s' := by
    have h100 : (100 : ℝ) ≤ 200 * Real.log (n : ℝ) := by linarith
    have hle : (100 : ℝ) ≤ (s' : ℝ) := h100.trans (Nat.le_ceil _)
    exact_mod_cast hle
  have hs'_pos : 0 < s' := lt_of_lt_of_le (by norm_num) hs'_ge100
  have hs's : s' ≤ s := Nat.ceil_mono (by linarith)
  have hexp4_le : Real.exp 4 ≤ 100 := by
    have hpow : Real.exp 1 ^ 4 ≤ (3 : ℝ) ^ 4 := by
      gcongr; linarith [Real.exp_one_lt_d9]
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow
    linarith
  have hscale_le : 10 * (2 * Real.sqrt (n : ℝ)) ≤ (100 : ℝ) ^ (s - s') * 100 := by
    have hsqrt20 : 20 * Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      have h20 : (20 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 20)]
        exact Real.sqrt_le_sqrt (by linarith)
      calc 20 * Real.sqrt (n : ℝ) ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
            mul_le_mul_of_nonneg_right h20 (Real.sqrt_nonneg _)
        _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    have hdiff_ge : Real.log (n : ℝ) ≤ 4 * ((s - s' + 1 : ℕ) : ℝ) := by
      have hs_ge : 250 * Real.log (n : ℝ) ≤ (s : ℝ) := Nat.le_ceil _
      have hs'_lt : (s' : ℝ) < 200 * Real.log (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have hcast : ((s - s' + 1 : ℕ) : ℝ) = (s : ℝ) - (s' : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub hs's, Nat.cast_one]
      linarith
    calc 10 * (2 * Real.sqrt (n : ℝ)) = 20 * Real.sqrt (n : ℝ) := by ring
      _ ≤ (n : ℝ) := hsqrt20
      _ = Real.exp (Real.log (n : ℝ)) := (Real.exp_log hn_pos).symm
      _ ≤ Real.exp (4 * ((s - s' + 1 : ℕ) : ℝ)) := Real.exp_le_exp.mpr hdiff_ge
      _ = Real.exp 4 ^ (s - s' + 1) := by rw [← Real.exp_nat_mul]; simp [mul_comm]
      _ ≤ (100 : ℝ) ^ (s - s' + 1) := pow_le_pow_left₀ (Real.exp_pos _).le hexp4_le _
      _ = (100 : ℝ) ^ (s - s') * 100 := by rw [pow_succ]
  have hexp_s' : Real.exp (-(s' : ℝ) / 100) ≤ 1 / (n : ℝ) ^ 2 := by
    have hs'_ge : 200 * Real.log (n : ℝ) ≤ (s' : ℝ) := Nat.le_ceil _
    have hexp_le : -(s' : ℝ) / 100 ≤ -(2 * Real.log (n : ℝ)) := by linarith
    calc Real.exp (-(s' : ℝ) / 100) ≤ Real.exp (-(2 * Real.log (n : ℝ))) :=
          Real.exp_le_exp.mpr hexp_le
      _ = 1 / (n : ℝ) ^ 2 := by
          rw [Real.exp_neg, show 2 * Real.log (n : ℝ) = Real.log ((n : ℝ) ^ 2) by
            rw [Real.log_pow]; norm_num, Real.exp_log (pow_pos hn_pos 2), one_div]
  let μ := ProbabilityTheory.uniformBoolCubeMeasure ↥N₂
  let E : Fin k → Set (↥N₂ → Bool) := fun i ↦
    {w : ↥N₂ → Bool | |∑ j : ↥N₂, A i j.1 * Matrix.bangSignVec w j - b i| ≤ 2 * Real.sqrt (n : ℝ)}
  have hE_le : ∀ i ∈ K₂, μ.real (E i) ≤ 1 / (n : ℝ) ^ 2 := fun i hi ↦ by
    have hcs : ContainsScales (fun j : ↥N₂ ↦ A i j.1) s' (10 * (2 * Real.sqrt (n : ℝ))) :=
      ((hK₂ i hi).prefix_of_le hs's hs'_pos).mono (by positivity) hscale_le
    have hanti := many_scale_anticoncentration_fintype (δ := 2 * Real.sqrt (n : ℝ))
      (by positivity) hs'_ge100 hcs (b i)
    have hE_eq : E i = {w : ↥N₂ → Bool |
        |∑ j : ↥N₂, Matrix.bangSignVec w j * A i j.1 - b i| ≤ 2 * Real.sqrt (n : ℝ)} := by
      ext w
      simp only [E, Set.mem_ofPred_eq]
      rw [Finset.sum_congr rfl fun j _ ↦ mul_comm _ _]
    rw [hE_eq]
    exact hanti.trans hexp_s'
  let U : Set (↥N₂ → Bool) := ⋃ i ∈ K₂, E i
  have hU_lt : μ.real U < 1 := by
    have hk_le_n : (k : ℝ) ≤ (n : ℝ) := by
      have hn13 : (n : ℝ) ^ (13 / 19 : ℝ) ≤ (n : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : (13 / 19 : ℝ) ≤ 1)).trans_eq
          (Real.rpow_one _)
      have hlog_le : (Real.log (n : ℝ)) ^ (-32 / 19 : ℝ) ≤ 1 := by
        rw [← Real.rpow_zero (Real.log (n : ℝ))]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      calc (k : ℝ) ≤ (10 : ℝ)⁻¹ ^ 11 * (n : ℝ) ^ (13 / 19 : ℝ) *
            (Real.log (n : ℝ)) ^ (-32 / 19 : ℝ) := hk
        _ ≤ 1 * (n : ℝ) * 1 :=
            mul_le_mul (mul_le_mul (by norm_num) hn13 (by positivity) (by norm_num)) hlog_le
              (by positivity) (by positivity)
        _ = (n : ℝ) := by ring
    have hK₂_le_k : K₂.card ≤ k := (Finset.card_le_univ K₂).trans_eq (Fintype.card_fin k)
    have hK₂_le : (K₂.card : ℝ) ≤ (n : ℝ) :=
      (by exact_mod_cast hK₂_le_k : (K₂.card : ℝ) ≤ (k : ℝ)).trans hk_le_n
    calc μ.real U ≤ ∑ i ∈ K₂, μ.real (E i) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _i ∈ K₂, (1 / (n : ℝ) ^ 2) := Finset.sum_le_sum fun i hi ↦ hE_le i hi
      _ = (K₂.card : ℝ) * (1 / (n : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (1 / (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hK₂_le (by positivity)
      _ = 1 / (n : ℝ) := by field_simp
      _ < 1 := by rw [div_lt_one hn_pos]; linarith
  have hne : Uᶜ.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
    rw [h, probReal_univ] at hU_lt
    exact lt_irrefl 1 hU_lt
  obtain ⟨w, hw⟩ := hne
  refine ⟨w, fun i hi ↦ ?_⟩
  have hnot : w ∉ E i := fun hmem ↦ hw (Set.mem_iUnion₂.mpr ⟨i, hi, hmem⟩)
  simpa [E] using hnot

/-- Existence of a fractional vector `X : ↥N₁ → ℝ` in `[-1 / 2, 1 / 2]` and a sign vector
`w : ↥N₂ → Bool` separating all `K₂` hyperplanes by `2 √n` and all but at most `√n / 200`
hyperplanes in `K₁` by `4 √(log n)`. -/
theorem exists_good_X_and_w {k n : ℕ} (hn : n₀Main ≤ n)
    (hk : (k : ℝ) ≤ (10 : ℝ)⁻¹ ^ 11 * (n : ℝ) ^ (13 / 19 : ℝ) * (Real.log (n : ℝ)) ^ (-32 / 19 : ℝ))
    (A : Matrix (Fin k) (Fin n) ℝ) (b : Fin k → ℝ)
    (K₁ K₂ : Finset (Fin k)) (N₁ N₂ : Finset (Fin n))
    (hN_union : N₁ ∪ N₂ = Finset.univ)
    (hN₂_card : (N₂.card : ℝ) ≤ (n : ℝ) / 2)
    (hrow : ∀ i : Fin k, Real.sqrt (∑ j ∈ N₁, A i j ^ 2) = 1)
    (hcol : ∀ j ∈ N₁, Real.sqrt (∑ i ∈ K₁, A i j ^ 2) ≤
      (10 : ℝ) ^ 4 * Real.sqrt ((k : ℝ) * Real.log (n : ℝ) / (n : ℝ)))
    (hK₂ : ∀ i ∈ K₂, ContainsScales (fun j : ↥N₂ ↦ A i j.1) ⌈250 * Real.log (n : ℝ)⌉₊ 100) :
    ∃ (X : ↥N₁ → ℝ) (w : ↥N₂ → Bool),
      (∀ j : ↥N₁, |X j| ≤ 1 / 2) ∧
      (((K₁.filter fun i : Fin k ↦
        |∑ j : ↥N₁, A i j.1 * X j + ∑ j : ↥N₂, A i j.1 * Matrix.bangSignVec w j - b i| ≤
          4 * Real.sqrt (Real.log (n : ℝ))).card : ℝ) ≤
        Real.sqrt (n : ℝ) / 200) ∧
      (∀ i ∈ K₂,
        2 * Real.sqrt (n : ℝ) < |∑ j : ↥N₂, A i j.1 * Matrix.bangSignVec w j - b i|) := by
  classical
  obtain ⟨w, hw⟩ := exists_good_w hn hk A b K₂ N₂ hK₂
  let eK : ↥K₁ ≃ Fin K₁.card := K₁.equivFin
  let eN : ↥N₁ ≃ Fin N₁.card := N₁.equivFin
  let m : ℕ := N₁.card
  let ℓ : ℕ := K₁.card
  have hn_le_sum : n ≤ N₁.card + N₂.card := by
    calc n = (Finset.univ : Finset (Fin n)).card := (Fintype.card_fin n).symm
      _ = (N₁ ∪ N₂).card := by rw [hN_union]
      _ ≤ N₁.card + N₂.card := Finset.card_union_le N₁ N₂
  have hm_ge_half : (n : ℝ) / 2 ≤ (m : ℝ) := by
    have hcast : (n : ℝ) ≤ (m : ℝ) + (N₂.card : ℝ) := by exact_mod_cast hn_le_sum
    linarith
  have hm_le_n : m ≤ n := by
    calc m = N₁.card := rfl
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ N₁
      _ = n := Fintype.card_fin n
  have hm_le_n_r : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm_le_n
  have hm0 : m₀ConstructX ≤ m := by
    have hn_ge : (2 * 10 ^ 8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (n₀Main_def ▸ hn)
    have hm_ge : (10 ^ 8 : ℝ) ≤ (m : ℝ) := by linarith
    rw [m₀ConstructX_def]
    exact_mod_cast hm_ge
  have hm_ge : (10 : ℝ) ^ 8 ≤ (m : ℝ) := by exact_mod_cast (m₀ConstructX_def ▸ hm0)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogm_gt : 18 < Real.log (m : ℝ) := eighteen_lt_log_of_m0_le hm0
  have hlogm_pos : 0 < Real.log (m : ℝ) := by linarith
  have hlogn_pos : 0 < Real.log (n : ℝ) :=
    lt_of_lt_of_le hlogm_pos (Real.log_le_log hm_pos hm_le_n_r)
  have hlog_mono : Real.log (m : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hm_pos hm_le_n_r
  have hℓ_bound : (ℓ : ℝ) ≤
      (10 : ℝ)⁻¹ ^ 10 * (m : ℝ) ^ (13 / 19 : ℝ) * (Real.log (m : ℝ)) ^ (-32 / 19 : ℝ) := by
    have hℓ_le_k : (ℓ : ℝ) ≤ (k : ℝ) := by
      have hnat : ℓ ≤ k := (Finset.card_le_univ K₁).trans_eq (Fintype.card_fin k)
      exact_mod_cast hnat
    have hn_le_2m : (n : ℝ) ≤ 2 * (m : ℝ) := by linarith
    have hm_rpow : (n : ℝ) ^ (13 / 19 : ℝ) ≤ 2 * (m : ℝ) ^ (13 / 19 : ℝ) := by
      have h1 := Real.rpow_le_rpow hn_pos.le hn_le_2m (by positivity : (0 : ℝ) ≤ 13 / 19)
      rw [Real.mul_rpow (by norm_num) hm_pos.le] at h1
      have h2 : (2 : ℝ) ^ (13 / 19 : ℝ) ≤ 2 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (13 / 19 : ℝ) ≤ 1)).trans_eq
          (Real.rpow_one 2)
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
    have hlog_rpow : (Real.log (n : ℝ)) ^ (-32 / 19 : ℝ) ≤ (Real.log (m : ℝ)) ^ (-32 / 19 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hlogm_pos hlog_mono (by norm_num)
    calc (ℓ : ℝ) ≤ (k : ℝ) := hℓ_le_k
      _ ≤ (10 : ℝ)⁻¹ ^ 11 * (n : ℝ) ^ (13 / 19 : ℝ) * (Real.log (n : ℝ)) ^ (-32 / 19 : ℝ) := hk
      _ ≤ (10 : ℝ)⁻¹ ^ 11 * (2 * (m : ℝ) ^ (13 / 19 : ℝ)) *
            (Real.log (m : ℝ)) ^ (-32 / 19 : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hm_rpow (by positivity)) hlog_rpow
            (by positivity) (by positivity)
      _ = (2 * (10 : ℝ)⁻¹) *
            ((10 : ℝ)⁻¹ ^ 10 * (m : ℝ) ^ (13 / 19 : ℝ) * (Real.log (m : ℝ)) ^ (-32 / 19 : ℝ)) := by
          ring
      _ ≤ 1 * ((10 : ℝ)⁻¹ ^ 10 * (m : ℝ) ^ (13 / 19 : ℝ) * (Real.log (m : ℝ)) ^ (-32 / 19 : ℝ)) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (10 : ℝ)⁻¹ ^ 10 * (m : ℝ) ^ (13 / 19 : ℝ) * (Real.log (m : ℝ)) ^ (-32 / 19 : ℝ) :=
          one_mul _
  let V : Fin ℓ → Fin m → ℝ := fun i r ↦ A (eK.symm i).1 (eN.symm r).1
  let lam : Fin ℓ → ℝ := fun i ↦ b (eK.symm i).1 - ∑ j : ↥N₂, A (eK.symm i).1 j.1 *
    Matrix.bangSignVec w j
  have hV_row : ∀ i : Fin ℓ, Real.sqrt (∑ r : Fin m, V i r ^ 2) = 1 := fun i ↦ by
    have hsum : ∑ r : Fin m, V i r ^ 2 = ∑ j ∈ N₁, A (eK.symm i).1 j ^ 2 := by
      rw [← Finset.sum_coe_sort N₁]
      exact (eN.symm.sum_comp (fun j : ↥N₁ ↦ A (eK.symm i).1 j.1 ^ 2))
    rw [hsum]
    exact hrow (eK.symm i).1
  have hV_col : ∀ j : Fin m, Real.sqrt (∑ i : Fin ℓ, V i j ^ 2) ≤
      (10 : ℝ)⁻¹ * (m : ℝ) ^ (-3 / 19 : ℝ) * (Real.log (m : ℝ)) ^ (-13 / 38 : ℝ) := fun j ↦ by
    have hsum : ∑ i : Fin ℓ, V i j ^ 2 = ∑ i ∈ K₁, A i (eN.symm j).1 ^ 2 := by
      rw [← Finset.sum_coe_sort K₁]
      exact (eK.symm.sum_comp (fun i : ↥K₁ ↦ A i.1 (eN.symm j).1 ^ 2))
    rw [hsum]
    refine (hcol (eN.symm j).1 (eN.symm j).2).trans ?_
    let B : ℝ := (10 : ℝ)⁻¹ * (m : ℝ) ^ (-3 / 19 : ℝ) * (Real.log (m : ℝ)) ^ (-13 / 38 : ℝ)
    have hB_nonneg : 0 ≤ B := by positivity
    have hB_sq : B ^ 2 =
        (100 : ℝ)⁻¹ * (m : ℝ) ^ (-6 / 19 : ℝ) * (Real.log (m : ℝ)) ^ (-13 / 19 : ℝ) := by
      dsimp [B]
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ _), ← Real.rpow_mul hm_pos.le,
        ← Real.rpow_natCast ((Real.log (m : ℝ)) ^ _), ← Real.rpow_mul hlogm_pos.le]
      norm_num
    have hsq_le : (10 : ℝ) ^ 8 * ((k : ℝ) * Real.log (n : ℝ) / (n : ℝ)) ≤ B ^ 2 := by
      have hn_exp : (n : ℝ) ^ (13 / 19 : ℝ) / (n : ℝ) = (n : ℝ) ^ (-6 / 19 : ℝ) := by
        conv_lhs => arg 2; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_sub hn_pos]; norm_num
      have hlog_exp : (Real.log (n : ℝ)) ^ (-32 / 19 : ℝ) * Real.log (n : ℝ) =
          (Real.log (n : ℝ)) ^ (-13 / 19 : ℝ) := by
        conv_lhs => arg 2; rw [← Real.rpow_one (Real.log (n : ℝ))]
        rw [← Real.rpow_add hlogn_pos]; norm_num
      have hn_neg : (n : ℝ) ^ (-6 / 19 : ℝ) ≤ (m : ℝ) ^ (-6 / 19 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos hm_pos hm_le_n_r (by norm_num)
      have hlog_neg : (Real.log (n : ℝ)) ^ (-13 / 19 : ℝ) ≤ (Real.log (m : ℝ)) ^ (-13 / 19 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos hlogm_pos hlog_mono (by norm_num)
      calc (10 : ℝ) ^ 8 * ((k : ℝ) * Real.log (n : ℝ) / (n : ℝ))
          ≤ (10 : ℝ) ^ 8 * (((10 : ℝ)⁻¹ ^ 11 * (n : ℝ) ^ (13 / 19 : ℝ) *
              (Real.log (n : ℝ)) ^ (-32 / 19 : ℝ)) * Real.log (n : ℝ) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hk hlogn_pos.le) hn_pos.le)
              (by positivity)
        _ = ((10 : ℝ) ^ 8 * (10 : ℝ)⁻¹ ^ 11) * ((n : ℝ) ^ (13 / 19 : ℝ) / (n : ℝ)) *
              ((Real.log (n : ℝ)) ^ (-32 / 19 : ℝ) * Real.log (n : ℝ)) := by ring
        _ = ((10 : ℝ) ^ 8 * (10 : ℝ)⁻¹ ^ 11) * (n : ℝ) ^ (-6 / 19 : ℝ) *
              (Real.log (n : ℝ)) ^ (-13 / 19 : ℝ) := by rw [hn_exp, hlog_exp]
        _ ≤ (100 : ℝ)⁻¹ * (m : ℝ) ^ (-6 / 19 : ℝ) * (Real.log (m : ℝ)) ^ (-13 / 19 : ℝ) :=
            mul_le_mul (mul_le_mul (by norm_num) hn_neg (by positivity) (by norm_num)) hlog_neg
              (by positivity) (by positivity)
        _ = B ^ 2 := hB_sq.symm
    calc (10 : ℝ) ^ 4 * Real.sqrt ((k : ℝ) * Real.log (n : ℝ) / (n : ℝ))
        = Real.sqrt ((10 : ℝ) ^ 8 * ((k : ℝ) * Real.log (n : ℝ) / (n : ℝ))) := by
          rw [Real.sqrt_mul (by norm_num),
            show (10 : ℝ) ^ 8 = ((10 : ℝ) ^ 4) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
      _ ≤ Real.sqrt (B ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = B := Real.sqrt_sq hB_nonneg
  obtain ⟨X', hX', hcard'⟩ := exists_linf_le_half_card_isClose_le hm0 hℓ_bound hV_row hV_col lam
  refine ⟨fun j ↦ X' (eN j), w, fun j ↦ hX' (eN j), ?_, hw⟩
  have hsqrt_log_le : 4 * Real.sqrt (Real.log (n : ℝ)) ≤ 5 * Real.sqrt (Real.log (m : ℝ)) := by
    have hlog_n_le : Real.log (n : ℝ) ≤ Real.log (m : ℝ) + Real.log 2 := by
      have hn_le_2m : (n : ℝ) ≤ 2 * (m : ℝ) := by linarith
      calc Real.log (n : ℝ) ≤ Real.log (2 * (m : ℝ)) := Real.log_le_log hn_pos hn_le_2m
        _ = Real.log (m : ℝ) + Real.log 2 := by rw [Real.log_mul (by norm_num) hm_pos.ne']; ring
    have hsq : 16 * Real.log (n : ℝ) ≤ 25 * Real.log (m : ℝ) := by
      linarith [Real.log_two_lt_d9]
    calc 4 * Real.sqrt (Real.log (n : ℝ)) = Real.sqrt (16 * Real.log (n : ℝ)) := by
          rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt (25 * Real.log (m : ℝ)) := Real.sqrt_le_sqrt hsq
      _ = 5 * Real.sqrt (Real.log (m : ℝ)) := by
          rw [Real.sqrt_mul (by norm_num), show (25 : ℝ) = 5 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
  let S₁ := K₁.filter fun i : Fin k ↦
    |∑ j : ↥N₁, A i j.1 * X' (eN j) + ∑ j : ↥N₂, A i j.1 * Matrix.bangSignVec w j - b i| ≤
      4 * Real.sqrt (Real.log (n : ℝ))
  let S₂ := Finset.univ.filter fun i : Fin ℓ ↦
    |∑ r : Fin m, V i r * X' r - lam i| ≤ 5 * Real.sqrt (Real.log (m : ℝ))
  rcases Nat.eq_zero_or_pos ℓ with hℓ0 | hℓ_pos
  · have hK₁_empty : K₁ = ∅ := Finset.card_eq_zero.mp hℓ0
    simp only [hK₁_empty, Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
    positivity
  · have hS_card : S₁.card ≤ S₂.card := by
      refine Finset.card_le_card_of_injOn
        (fun i ↦ if hi : i ∈ K₁ then eK ⟨i, hi⟩ else ⟨0, hℓ_pos⟩) ?_ ?_
      · intro i hi
        have hiK₁ : i ∈ K₁ := (Finset.mem_filter.mp hi).1
        have hi_bd := (Finset.mem_filter.mp hi).2
        simp only [dite_eq_left hiK₁, Finset.mem_coe, S₂, Finset.mem_filter, Finset.mem_univ,
          true_and]
        have hdot : ∑ r : Fin m, V (eK ⟨i, hiK₁⟩) r * X' r = ∑ j : ↥N₁, A i j.1 * X' (eN j) := by
          have hcomp := eN.symm.sum_comp (fun j : ↥N₁ ↦ A i j.1 * X' (eN j))
          refine Eq.trans ?_ hcomp
          exact Finset.sum_congr rfl fun r _ ↦ by simp [V]
        have hlam : lam (eK ⟨i, hiK₁⟩) = b i - ∑ j : ↥N₂, A i j.1 * Matrix.bangSignVec w j := by
          simp [lam]
        rw [hdot, hlam, show ∑ j : ↥N₁, A i j.1 * X' (eN j) -
            (b i - ∑ j : ↥N₂, A i j.1 * Matrix.bangSignVec w j) =
            ∑ j : ↥N₁, A i j.1 * X' (eN j) + ∑ j : ↥N₂, A i j.1 * Matrix.bangSignVec w j - b i
          by ring]
        exact hi_bd.trans hsqrt_log_le
      · intro i₁ hi₁ i₂ hi₂ heq
        have h1 : i₁ ∈ K₁ := (Finset.mem_filter.mp hi₁).1
        have h2 : i₂ ∈ K₁ := (Finset.mem_filter.mp hi₂).1
        simp only [dite_eq_left h1, dite_eq_left h2] at heq
        exact congrArg Subtype.val (eK.injective heq)
    have hS_le : (S₁.card : ℝ) ≤ Real.sqrt (m : ℝ) / 200 :=
      (by exact_mod_cast hS_card : (S₁.card : ℝ) ≤ (S₂.card : ℝ)).trans hcard'
    exact hS_le.trans (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hm_le_n_r) (by norm_num))

end KeyLemma

/-! ### Far-Hyperplane and Close-Hyperplane Slicing Bounds -/

section SliceProbabilities

/-- Probability bound `2 / n^4` for slicing a coordinate edge by a far hyperplane in `K₁ \ K₁*`. -/
theorem prob_far_hyperplane_slice_le {n : ℕ} (hn : n₀Main ≤ n)
    {N₁ N₂ : Finset (Fin n)} (hN_disj : Disjoint N₁ N₂) (hN_union : N₁ ∪ N₂ = Finset.univ)
    (eN : ↥N₁ ≃ Fin N₁.card) {a : Fin n → ℝ} {b : ℝ}
    (ha_norm : Real.sqrt (∑ j ∈ N₁, a j ^ 2) = 1)
    {X : ↥N₁ → ℝ} (hX : ∀ j : ↥N₁, |X j| ≤ 1 / 2) {w : ↥N₂ → Bool}
    (hfar : 4 * Real.sqrt (Real.log (n : ℝ)) <
      |∑ j : ↥N₁, a j.1 * X j + ∑ j : ↥N₂, a j.1 * Matrix.bangSignVec w j - b|) :
    ((muP (fun r ↦ X (eN.symm r))).prod
        (Measure.uniformOfFinset (Finset.univ : Finset (Fin N₁.card)))).real
      {yh : (Fin N₁.card → Bool) × Fin N₁.card |
        |∑ j : Fin n, a j * Matrix.bangSignVec (combineParts hN_union eN yh.1 w) j - b| <
          2 * |a (eN.symm yh.2).1|} ≤
      2 / (n : ℝ) ^ 4 := by
  classical
  have hm0_n : m₀ConstructX ≤ n :=
    (by norm_num [m₀ConstructX_def, n₀Main_def] : m₀ConstructX ≤ n₀Main).trans hn
  have hlog18 : 18 < Real.log (n : ℝ) := eighteen_lt_log_of_m0_le hm0_n
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : (2 * 10 ^ 8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (n₀Main_def ▸ hn)
    linarith
  have ha_sq_N₁ : ∑ j ∈ N₁, a j ^ 2 = 1 := by
    rw [← Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), ha_norm, one_pow]
  have hN₁_ne : N₁.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at ha_sq_N₁
    norm_num at ha_sq_N₁
  have hm_pos : 0 < N₁.card := hN₁_ne.card_pos
  have : Nonempty (Fin N₁.card) := ⟨⟨0, hm_pos⟩⟩
  let μy := muP (fun r ↦ X (eN.symm r))
  let μh : Measure (Fin N₁.card) := Measure.uniformOfFinset Finset.univ
  have hμh_prob : IsProbabilityMeasure μh :=
    TauCeti.Probability.isProbabilityMeasure_uniformOfFinset_univ
  let v : Fin N₁.card → ℝ := fun r ↦ a (eN.symm r).1
  let p : Fin N₁.card → ℝ := fun r ↦ X (eN.symm r)
  have hv_sq : ∑ r : Fin N₁.card, v r ^ 2 = 1 := by
    rw [← ha_sq_N₁, ← Finset.sum_coe_sort N₁]
    exact eN.symm.sum_comp (fun j : ↥N₁ ↦ a j.1 ^ 2)
  have hv_le1 : ∀ r : Fin N₁.card, |v r| ≤ 1 := fun r ↦ by
    have hsq : v r ^ 2 ≤ 1 := by
      calc v r ^ 2 ≤ ∑ s : Fin N₁.card, v s ^ 2 :=
            Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r)
        _ = 1 := hv_sq
    nlinarith [abs_nonneg (v r), sq_abs (v r)]
  have hp_le1 : ∀ r : Fin N₁.card, |p r| ≤ 1 := fun r ↦ (hX (eN.symm r)).trans (by norm_num)
  have hsqrt_log_gt : 2 < Real.sqrt (Real.log (n : ℝ)) := by
    have h4 : (2 : ℝ) ^ 2 < Real.log (n : ℝ) := by linarith
    calc (2 : ℝ) = Real.sqrt ((2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_lt_sqrt (by positivity) h4
  let Sy : Set (Fin N₁.card → Bool) := {y : Fin N₁.card → Bool |
    3 * Real.sqrt (Real.log (n : ℝ)) ≤
      |∑ r : Fin N₁.card, Matrix.bangSignVec y r * v r - ∑ r : Fin N₁.card, p r * v r|}
  have hsub : {yh : (Fin N₁.card → Bool) × Fin N₁.card |
        |∑ j : Fin n, a j * Matrix.bangSignVec (combineParts hN_union eN yh.1 w) j - b| <
          2 * |a (eN.symm yh.2).1|} ⊆ Sy ×ˢ Set.univ := by
    rintro ⟨y, h⟩ hyh
    refine ⟨?_, Set.mem_univ h⟩
    rw [Set.mem_ofPred_eq, sum_mul_bangSignVec_combineParts hN_disj hN_union eN a y w] at hyh
    have h2 : 2 * |a (eN.symm h).1| ≤ 2 := by linarith [hv_le1 h]
    have hlt_log : |∑ r : Fin N₁.card, a (eN.symm r).1 * Matrix.bangSignVec y r +
        ∑ j : ↥N₂, a j.1 * Matrix.bangSignVec w j - b| < Real.sqrt (Real.log (n : ℝ)) := by
      linarith
    have hsum_X : ∑ j : ↥N₁, a j.1 * X j = ∑ r : Fin N₁.card, p r * v r := by
      rw [← eN.symm.sum_comp (fun j : ↥N₁ ↦ a j.1 * X j)]
      exact Finset.sum_congr rfl fun r _ ↦ by dsimp [p, v]; ring
    have hsum_y : ∑ r : Fin N₁.card, a (eN.symm r).1 * Matrix.bangSignVec y r =
        ∑ r : Fin N₁.card, Matrix.bangSignVec y r * v r :=
      Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    rw [hsum_X] at hfar
    rw [hsum_y] at hlt_log
    let u₁ : ℝ := ∑ r : Fin N₁.card, p r * v r + ∑ j : ↥N₂, a j.1 * Matrix.bangSignVec w j - b
    let u₂ : ℝ := ∑ r : Fin N₁.card, Matrix.bangSignVec y r * v r +
      ∑ j : ↥N₂, a j.1 * Matrix.bangSignVec w j - b
    have htri : |u₁| ≤ |u₁ - u₂| + |u₂| := by
      simpa [sub_add_cancel] using abs_add_le (u₁ - u₂) u₂
    have hdiff : u₁ - u₂ =
        -(∑ r : Fin N₁.card, Matrix.bangSignVec y r * v r - ∑ r : Fin N₁.card, p r * v r) := by
      dsimp [u₁, u₂]; ring
    rw [hdiff, abs_neg] at htri
    rw [Set.mem_ofPred_eq]
    have hfar' : 4 * Real.sqrt (Real.log (n : ℝ)) < |u₁| := hfar
    have hlt_log' : |u₂| < Real.sqrt (Real.log (n : ℝ)) := hlt_log
    linarith
  have hprod_le : (μy.prod μh).real
      {yh : (Fin N₁.card → Bool) × Fin N₁.card |
        |∑ j : Fin n, a j * Matrix.bangSignVec (combineParts hN_union eN yh.1 w) j - b| <
          2 * |a (eN.symm yh.2).1|} ≤ μy.real Sy := by
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans_eq ?_
    rw [measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def]
  let Z : Fin N₁.card → (Fin N₁.card → Bool) → ℝ := fun r y ↦ Matrix.bangSignVec y r * v r
  have hZ_ind : ProbabilityTheory.iIndepFun Z μy :=
    (iIndepFun_bangSignVec_muP p).comp
      (fun r t ↦ t * v r) (fun _ ↦ measurable_id.mul measurable_const)
  have hZ_meas : ∀ r : Fin N₁.card, AEMeasurable (Z r) μy :=
    fun r ↦ (measurable_of_finite_singleton (Z r)).aemeasurable
  have hZ_bdd : ∀ r : Fin N₁.card, ∀ᵐ y ∂μy, Z r y ∈ Set.Icc (-|v r|) |v r| := fun r ↦
    ae_of_all _ fun y ↦ by
      rw [Set.mem_Icc, ← abs_le]
      change |Matrix.bangSignVec y r * v r| ≤ |v r|
      rw [abs_mul, Matrix.bangSignVec_abs, one_mul]
  have hZ_int : ∫ y, (∑ r : Fin N₁.card, Z r y) ∂μy = ∑ r : Fin N₁.card, p r * v r :=
    integral_dotProduct_bangSignVec_muP hp_le1 v
  have hSy_eq : Sy = {y | 3 * Real.sqrt (Real.log (n : ℝ)) ≤
      |∑ r : Fin N₁.card, Z r y - ∫ y', (∑ r : Fin N₁.card, Z r y') ∂μy|} := by
    ext y
    simp only [Sy, Set.mem_ofPred_eq, Z, hZ_int]
  have hch := chernoff_hoeffding hZ_ind hZ_meas hZ_bdd (by positivity :
    0 < 3 * Real.sqrt (Real.log (n : ℝ)))
  rw [← hSy_eq] at hch
  have hwidth : ∑ r : Fin N₁.card, (|v r| - -|v r|) ^ 2 = 4 := by
    have hterm : ∀ r : Fin N₁.card, (|v r| - -|v r|) ^ 2 = 4 * v r ^ 2 := fun r ↦ by
      rw [sub_neg_eq_add, show |v r| + |v r| = 2 * |v r| by ring, mul_pow, sq_abs]; ring
    simp_rw [hterm, ← Finset.mul_sum, hv_sq, mul_one]
  rw [hwidth] at hch
  have hexp_le :
      2 * Real.exp (-2 * (3 * Real.sqrt (Real.log (n : ℝ))) ^ 2 / 4) ≤ 2 / (n : ℝ) ^ 4 := by
    have harg : -2 * (3 * Real.sqrt (Real.log (n : ℝ))) ^ 2 / 4 ≤ -(4 * Real.log (n : ℝ)) := by
      rw [mul_pow, Real.sq_sqrt hlog_pos.le]
      linarith
    calc 2 * Real.exp (-2 * (3 * Real.sqrt (Real.log (n : ℝ))) ^ 2 / 4)
        ≤ 2 * Real.exp (-(4 * Real.log (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (by norm_num)
      _ = 2 / (n : ℝ) ^ 4 := by
          rw [Real.exp_neg, show 4 * Real.log (n : ℝ) = Real.log ((n : ℝ) ^ 4) by
            rw [Real.log_pow]; norm_num, Real.exp_log (pow_pos hn_pos 4), div_eq_mul_inv]
  exact hprod_le.trans (hch.trans hexp_le)

private lemma rank_lt_of_precedes {m : ℕ} (v : Fin m → ℝ) {r₁ r₂ : Fin m}
    (hlt : |v r₂| < |v r₁| ∨ (|v r₂| = |v r₁| ∧ r₁ < r₂)) :
    (Finset.univ.filter fun s : Fin m ↦ |v r₁| < |v s| ∨ (|v r₁| = |v s| ∧ s < r₁)).card <
      (Finset.univ.filter fun s : Fin m ↦ |v r₂| < |v s| ∨ (|v r₂| = |v s| ∧ s < r₂)).card := by
  refine Finset.card_lt_card ⟨fun s hs ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    rcases hs with hs1 | ⟨hs1, hsr1⟩ <;> rcases hlt with h12 | ⟨h12, hr12⟩
    · exact Or.inl (lt_trans h12 hs1)
    · exact Or.inl (h12 ▸ hs1)
    · exact Or.inl (hs1 ▸ h12)
    · exact Or.inr ⟨h12.trans hs1, lt_trans hsr1 hr12⟩
  · have hr₁_mem : r₁ ∈ Finset.univ.filter fun s : Fin m ↦
        |v r₂| < |v s| ∨ (|v r₂| = |v s| ∧ s < r₂) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ r₁, hlt⟩
    have hr₁_sub := (Finset.mem_filter.mp (hsub hr₁_mem)).2
    rcases hr₁_sub with h | ⟨_, h⟩
    · exact lt_irrefl _ h
    · exact lt_irrefl _ h

private lemma inv_sqrt_add_one_le_two_mul_sub_sqrt (k : ℕ) :
    1 / Real.sqrt ((k : ℝ) + 1) ≤ 2 * (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) := by
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hk1_pos : 0 < (k : ℝ) + 1 := by linarith
  have hsqrt_pos : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr hk1_pos
  have hsum_le : Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ) ≤ 2 * Real.sqrt ((k : ℝ) + 1) := by
    have hle : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    linarith
  have hdiff_sq : (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) *
      (Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ)) = 1 := by
    have h1 := Real.sq_sqrt hk1_pos.le
    have h2 := Real.sq_sqrt hk_nn
    nlinarith
  have hdiff_nn : 0 ≤ Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ) := by
    have hle : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    linarith
  have hmul : 1 ≤ 2 * Real.sqrt ((k : ℝ) + 1) * (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) := by
    nlinarith
  rw [div_le_iff₀ hsqrt_pos]
  linarith

/-- Probability bound `100 / √n` for slicing a uniformly random coordinate edge `h ∈ N₁` by any
hyperplane. -/
theorem prob_close_hyperplane_slice_le {n : ℕ} (hn : 2 ≤ n)
    {N₁ N₂ : Finset (Fin n)} (hN_disj : Disjoint N₁ N₂) (hN_union : N₁ ∪ N₂ = Finset.univ)
    (hN₂_card : (N₂.card : ℝ) ≤ (n : ℝ) / 2)
    (eN : ↥N₁ ≃ Fin N₁.card) (a : Fin n → ℝ) (b : ℝ)
    {X : ↥N₁ → ℝ} (hX : ∀ j : ↥N₁, |X j| ≤ 1 / 2) (w : ↥N₂ → Bool) :
    ((muP (fun r ↦ X (eN.symm r))).prod
        (Measure.uniformOfFinset (Finset.univ : Finset (Fin N₁.card)))).real
      {yh : (Fin N₁.card → Bool) × Fin N₁.card |
        |∑ j : Fin n, a j * Matrix.bangSignVec (combineParts hN_union eN yh.1 w) j - b| <
          2 * |a (eN.symm yh.2).1|} ≤
      100 / Real.sqrt (n : ℝ) := by
  classical
  let m : ℕ := N₁.card
  have hn_le_sum : n ≤ N₁.card + N₂.card := by
    calc n = (Finset.univ : Finset (Fin n)).card := (Fintype.card_fin n).symm
      _ = (N₁ ∪ N₂).card := by rw [hN_union]
      _ ≤ N₁.card + N₂.card := Finset.card_union_le N₁ N₂
  have hm_ge_half : (n : ℝ) / 2 ≤ (m : ℝ) := by
    have hcast : (n : ℝ) ≤ (m : ℝ) + (N₂.card : ℝ) := by exact_mod_cast hn_le_sum
    linarith
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := by
    have hn_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hm_pos : 0 < m := by exact_mod_cast hm_pos_r
  have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  let μy := muP (fun r ↦ X (eN.symm r))
  let μh : Measure (Fin m) := Measure.uniformOfFinset Finset.univ
  have hμh_prob : IsProbabilityMeasure μh :=
    TauCeti.Probability.isProbabilityMeasure_uniformOfFinset_univ
  let v : Fin m → ℝ := fun r ↦ a (eN.symm r).1
  let p : Fin m → ℝ := fun r ↦ X (eN.symm r)
  let b' : ℝ := b - ∑ j : ↥N₂, a j.1 * Matrix.bangSignVec w j
  let E : Set ((Fin m → Bool) × Fin m) := {yh |
    |∑ j : Fin n, a j * Matrix.bangSignVec (combineParts hN_union eN yh.1 w) j - b| <
      2 * |a (eN.symm yh.2).1|}
  have hE_meas : MeasurableSet E := measurableSet_of_finite_singleton E
  let slice : Fin m → Set (Fin m → Bool) := fun r ↦
    {y | |∑ s : Fin m, Matrix.bangSignVec y s * v s - b'| < 2 * |v r|}
  have hprod_eq : (μy.prod μh).real E = (m : ℝ)⁻¹ * ∑ r : Fin m, μy.real (slice r) := by
    rw [← integral_indicator_one hE_meas, integral_prod_symm _ Integrable.of_finite]
    have hinner : ∀ r : Fin m,
        ∫ y : Fin m → Bool, E.indicator (1 : (Fin m → Bool) × Fin m → ℝ) (y, r) ∂μy =
          μy.real (slice r) := fun r ↦ by
      have hind : (fun y ↦ E.indicator (1 : (Fin m → Bool) × Fin m → ℝ) (y, r)) =
          (slice r).indicator (1 : (Fin m → Bool) → ℝ) := funext fun y ↦ by
        have hiff : (y, r) ∈ E ↔ y ∈ slice r := by
          simp only [E, slice, Set.mem_ofPred_eq,
            sum_mul_bangSignVec_combineParts hN_disj hN_union eN a y w]
          have hsum_comm : ∑ s : Fin m, a (eN.symm s).1 * Matrix.bangSignVec y s =
              ∑ s : Fin m, Matrix.bangSignVec y s * v s :=
            Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
          rw [hsum_comm]
          dsimp [b', v]
          ring_nf
        by_cases hmem : (y, r) ∈ E
        · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (hiff.mp hmem)]; rfl
        · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem ((not_congr hiff).mp hmem)]
      rw [hind, integral_indicator_one (measurableSet_of_finite_singleton _)]
    rw [integral_congr_ae (ae_of_all _ hinner), integral_fintype Integrable.of_finite]
    have hterm : ∀ r : Fin m, μh.real {r} • μy.real (slice r) = (m : ℝ)⁻¹ * μy.real (slice r) :=
      fun r ↦ by
      rw [smul_eq_mul, measureReal_def,
        Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ r),
        ENNReal.toReal_inv, ENNReal.toReal_natCast, Finset.card_univ, Fintype.card_fin]
    simp_rw [hterm, ← Finset.mul_sum]
  let rank : Fin m → ℕ := fun r ↦
    (Finset.univ.filter fun s : Fin m ↦ |v r| < |v s| ∨ (|v r| = |v s| ∧ s < r)).card
  have hrank_lt : ∀ r : Fin m, rank r < m := fun r ↦ by
    have hsub : Finset.univ.filter (fun s : Fin m ↦ |v r| < |v s| ∨ (|v r| = |v s| ∧ s < r)) ⊆
        Finset.univ.erase r := fun s hs ↦ by
      refine Finset.mem_erase.mpr ⟨fun hsr ↦ ?_, Finset.mem_univ s⟩
      subst hsr
      rcases (Finset.mem_filter.mp hs).2 with h | ⟨_, h⟩ <;> exact lt_irrefl _ h
    exact (Finset.card_le_card hsub).trans_lt
      ((Finset.card_erase_lt_of_mem (Finset.mem_univ r)).trans_eq (Fintype.card_fin m))
  let rankFin : Fin m → Fin m := fun r ↦ ⟨rank r, hrank_lt r⟩
  have hrankFin_inj : Function.Injective rankFin := fun r₁ r₂ heq ↦ by
    by_contra hne
    have hlt_or : (|v r₂| < |v r₁| ∨ (|v r₂| = |v r₁| ∧ r₁ < r₂)) ∨
        (|v r₁| < |v r₂| ∨ (|v r₁| = |v r₂| ∧ r₂ < r₁)) := by
      rcases lt_trichotomy |v r₁| |v r₂| with h | h | h
      · exact Or.inr (Or.inl h)
      · rcases lt_or_gt_of_ne hne with h12 | h21
        · exact Or.inl (Or.inr ⟨h.symm, h12⟩)
        · exact Or.inr (Or.inr ⟨h, h21⟩)
      · exact Or.inl (Or.inl h)
    have hval := congrArg Fin.val heq
    rcases hlt_or with hlt | hlt
    · exact absurd hval (rank_lt_of_precedes v hlt).ne
    · exact absurd hval.symm (rank_lt_of_precedes v hlt).ne
  let eRank : Fin m ≃ Fin m :=
    Equiv.ofBijective rankFin ((Fintype.bijective_iff_injective_and_card rankFin).mpr
      ⟨hrankFin_inj, rfl⟩)
  have hslice_le : ∀ r : Fin m, μy.real (slice r) ≤ 30 / Real.sqrt ((rank r : ℝ) + 1) := by
    intro r
    by_cases hvr : v r = 0
    · have hempty : slice r = ∅ := by
        ext y
        simp only [slice, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, hvr, abs_zero,
          mul_zero, not_lt]
        exact abs_nonneg _
      rw [hempty, measureReal_empty]
      positivity
    · let t : ℝ := |v r|
      have ht_pos : 0 < t := abs_pos.mpr hvr
      let B₁ : Set (Fin m → Bool) :=
        {y | |∑ s : Fin m, Matrix.bangSignVec y s * v s - (b' - t)| < t}
      let B₂ : Set (Fin m → Bool) := {y | |∑ s : Fin m, Matrix.bangSignVec y s * v s - b'| < t}
      let B₃ : Set (Fin m → Bool) :=
        {y | |∑ s : Fin m, Matrix.bangSignVec y s * v s - (b' + t)| < t}
      have hcov : slice r ⊆ B₁ ∪ B₂ ∪ B₃ := fun y hy ↦ by
        rw [Set.mem_ofPred_eq] at hy
        set u : ℝ := ∑ s : Fin m, Matrix.bangSignVec y s * v s
        change |u - b'| < 2 * t at hy
        rw [abs_lt] at hy
        by_cases h1 : u - b' ≤ -t
        · exact Or.inl (Or.inl (Set.mem_ofPred_eq.mpr (abs_lt.mpr ⟨by linarith, by linarith⟩)))
        · by_cases h2 : u - b' < t
          · exact Or.inl (Or.inr (Set.mem_ofPred_eq.mpr (abs_lt.mpr ⟨by linarith, h2⟩)))
          · exact Or.inr (Set.mem_ofPred_eq.mpr (abs_lt.mpr ⟨by linarith, by linarith⟩))
      have hcard_ge : rank r + 1 ≤ (Finset.univ.filter fun s : Fin m ↦ t ≤ |v s|).card := by
        let F₁ := Finset.univ.filter fun s : Fin m ↦ |v r| < |v s| ∨ (|v r| = |v s| ∧ s < r)
        let F₂ := Finset.univ.filter fun s : Fin m ↦ t ≤ |v s|
        have hr_not_F₁ : r ∉ F₁ := fun hr ↦ by
          rcases (Finset.mem_filter.mp hr).2 with h | ⟨_, h⟩ <;> exact lt_irrefl _ h
        have hsub_ins : insert r F₁ ⊆ F₂ := by
          intro s hs
          rcases Finset.mem_insert.mp hs with rfl | hs₁
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ s, le_rfl⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ s, ?_⟩
            rcases (Finset.mem_filter.mp hs₁).2 with h | ⟨h, _⟩
            · exact h.le
            · exact h.le
        calc rank r + 1 = (insert r F₁).card := (Finset.card_insert_of_notMem hr_not_F₁).symm
          _ ≤ F₂.card := Finset.card_le_card hsub_ins
      have hm_filter_ge : 1 ≤ (Finset.univ.filter fun s : Fin m ↦ t ≤ |v s|).card :=
        le_trans (Nat.succ_le_succ (Nat.zero_le _)) hcard_ge
      have hp_half : ∀ s : Fin m, |p s| ≤ 1 / 2 := fun s ↦ hX (eN.symm s)
      have hElo_bound :
          10 / Real.sqrt ((Finset.univ.filter fun s : Fin m ↦ t ≤ |v s|).card : ℝ) ≤
            10 / Real.sqrt ((rank r : ℝ) + 1) := by
        refine div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by positivity)) ?_
        exact Real.sqrt_le_sqrt (by exact_mod_cast hcard_ge)
      have hB1 := (biased_erdos_littlewood_offord v p hp_half ht_pos hm_filter_ge (b' - t)).trans
        hElo_bound
      have hB2 := (biased_erdos_littlewood_offord v p hp_half ht_pos hm_filter_ge b').trans
        hElo_bound
      have hB3 := (biased_erdos_littlewood_offord v p hp_half ht_pos hm_filter_ge (b' + t)).trans
        hElo_bound
      calc μy.real (slice r) ≤ μy.real (B₁ ∪ B₂ ∪ B₃) := measureReal_mono hcov (measure_ne_top _ _)
        _ ≤ μy.real (B₁ ∪ B₂) + μy.real B₃ := measureReal_union_le _ _
        _ ≤ μy.real B₁ + μy.real B₂ + μy.real B₃ := add_le_add (measureReal_union_le _ _) le_rfl
        _ ≤ 10 / Real.sqrt ((rank r : ℝ) + 1) + 10 / Real.sqrt ((rank r : ℝ) + 1) +
              10 / Real.sqrt ((rank r : ℝ) + 1) := by linarith
        _ = 30 / Real.sqrt ((rank r : ℝ) + 1) := by ring
  have hsum_ranks : ∑ r : Fin m, 1 / Real.sqrt ((rank r : ℝ) + 1) ≤ 2 * Real.sqrt (m : ℝ) := by
    have hcomp : ∑ r : Fin m, 1 / Real.sqrt ((rank r : ℝ) + 1) =
        ∑ k : Fin m, 1 / Real.sqrt ((k : ℝ) + 1) := by
      have h1 : (fun r : Fin m ↦ 1 / Real.sqrt ((rank r : ℝ) + 1)) =
          fun r : Fin m ↦ 1 / Real.sqrt (((eRank r : Fin m) : ℝ) + 1) := rfl
      rw [h1]
      exact eRank.sum_comp (fun k : Fin m ↦ 1 / Real.sqrt ((k : ℝ) + 1))
    rw [hcomp, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ 1 / Real.sqrt ((k : ℝ) + 1)) m]
    calc ∑ k ∈ Finset.range m, 1 / Real.sqrt ((k : ℝ) + 1)
        ≤ ∑ k ∈ Finset.range m, 2 * (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) :=
          Finset.sum_le_sum fun k _ ↦ inv_sqrt_add_one_le_two_mul_sub_sqrt k
      _ = 2 * ∑ k ∈ Finset.range m, (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Nat.cast_succ]
      _ = 2 * (Real.sqrt (m : ℝ) - Real.sqrt ((0 : ℕ) : ℝ)) := by
          rw [Finset.sum_range_sub (fun k : ℕ ↦ Real.sqrt (k : ℝ)) m]
      _ = 2 * Real.sqrt (m : ℝ) := by simp
  have h60_le : 60 / Real.sqrt (m : ℝ) ≤ 100 / Real.sqrt (n : ℝ) := by
    have hn_pos_r : (0 : ℝ) < (n : ℝ) := by positivity
    have hsqrt_m_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos_r
    have hsqrt_n_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos_r
    have hsqrt_cmp : Real.sqrt (n : ℝ) / Real.sqrt 2 ≤ Real.sqrt (m : ℝ) := by
      rw [← Real.sqrt_div hn_pos_r.le]
      exact Real.sqrt_le_sqrt hm_ge_half
    have hnum : 60 * Real.sqrt 2 ≤ 100 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 100)]
      have hsq : (60 * Real.sqrt 2) ^ 2 ≤ 100 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      calc 60 * Real.sqrt 2 = Real.sqrt ((60 * Real.sqrt 2) ^ 2) :=
            (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (100 ^ 2) := Real.sqrt_le_sqrt hsq
    calc 60 / Real.sqrt (m : ℝ) ≤ 60 / (Real.sqrt (n : ℝ) / Real.sqrt 2) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrt_cmp
      _ = (60 * Real.sqrt 2) / Real.sqrt (n : ℝ) := by rw [div_div_eq_mul_div, mul_comm (60 : ℝ)]
      _ ≤ 100 / Real.sqrt (n : ℝ) := div_le_div_of_nonneg_right hnum hsqrt_n_pos.le
  calc (μy.prod μh).real E = (m : ℝ)⁻¹ * ∑ r : Fin m, μy.real (slice r) := hprod_eq
    _ ≤ (m : ℝ)⁻¹ * ∑ r : Fin m, 30 / Real.sqrt ((rank r : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ hslice_le r) (by positivity)
    _ = (m : ℝ)⁻¹ * (30 * ∑ r : Fin m, 1 / Real.sqrt ((rank r : ℝ) + 1)) := by
        congr 1; simp_rw [div_eq_mul_inv, one_mul, Finset.mul_sum]
    _ ≤ (m : ℝ)⁻¹ * (30 * (2 * Real.sqrt (m : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_ranks (by norm_num))
          (by positivity)
    _ = 60 * Real.sqrt (m : ℝ) / (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) := by
        rw [Real.mul_self_sqrt hm_pos_r.le]; ring
    _ = 60 / Real.sqrt (m : ℝ) := by
        have hs : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos_r).ne'
        field_simp
    _ ≤ 100 / Real.sqrt (n : ℝ) := h60_le

end SliceProbabilities

/-! ### Main Edge-Slicing Lower Bounds and Non-Vacuity Witness -/

section MainTheorems

open PaperLib

private lemma abs_lt_of_mul_neg {u v : ℝ} (huv : u * v < 0) : |u| < |u - v| := by
  rcases mul_neg_iff.mp huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · rw [abs_of_pos hu, abs_of_pos (by linarith : 0 < u - v)]
    linarith
  · rw [abs_of_neg hu, abs_of_neg (by linarith : u - v < 0)]
    linarith

/-- Main lower bound for hyperplane collections slicing all edges of the sign hypercube
`{-1, 1}^n`: for every `n ≥ n₀Main`, any edge-slicing collection `ℋ` has cardinality strictly
greater than `n^(13/19) / (10^11 * (log n)^(32/19))`. -/
theorem card_gt_of_signSlicesAllEdges {n : ℕ} (hn : n₀Main ≤ n)
    {ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)))}
    (hℋ : SignSlicesAllEdges ℋ) :
    (n : ℝ) ^ (13 / 19 : ℝ) / ((10 : ℝ) ^ 11 * (Real.log (n : ℝ)) ^ (32 / 19 : ℝ)) <
      (ℋ.card : ℝ) := by
  classical
  have hn2 : 2 ≤ n := (by norm_num [n₀Main_def] : 2 ≤ n₀Main).trans hn
  have hm0_n : m₀ConstructX ≤ n :=
    (by norm_num [m₀ConstructX_def, n₀Main_def] : m₀ConstructX ≤ n₀Main).trans hn
  have hn_ge : (2 * 10 ^ 8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (n₀Main_def ▸ hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog18 : 18 < Real.log (n : ℝ) := eighteen_lt_log_of_m0_le hm0_n
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  by_contra hle
  push Not at hle
  let k : ℕ := ℋ.card
  have hk : (k : ℝ) ≤
      (10 : ℝ)⁻¹ ^ 11 * (n : ℝ) ^ (13 / 19 : ℝ) * (Real.log (n : ℝ)) ^ (-32 / 19 : ℝ) := by
    rwa [lowerBound_negRpow_eq_div hn2]
  obtain ⟨A₀, b₀, hA₀_nz, _, hA₀_slice⟩ := exists_nonzero_coeff_bangSign_of_signSlicesAllEdges hℋ
  obtain ⟨K₁, K₂, N₁, N₂, A, hK_disj, hK_union, hN_disj, hN_union, hN₂_card, hresc,
    hrow, hcol, hK₂⟩ := exists_matrix_decomposition_containsScales hn2 A₀ hA₀_nz
  obtain ⟨φ, hφ_ne, hφ_mul⟩ := isRowRescaling_iff.mp hresc
  let b : Fin k → ℝ := fun i ↦ φ i * b₀ i
  have hA_slice : ∀ (x : Fin n → Bool) (h : Fin n), ∃ i : Fin k,
      (∑ j : Fin n, A i j * Matrix.bangSignVec x j - b i) *
        (∑ j : Fin n, A i j * Matrix.bangSignVec (Function.update x h (!x h)) j - b i) < 0 := by
    intro x h
    obtain ⟨i, hi⟩ := hA₀_slice x h
    refine ⟨i, ?_⟩
    have hscale : ∀ y : Fin n → Bool,
        ∑ j : Fin n, A i j * Matrix.bangSignVec y j - b i =
          φ i * (∑ j : Fin n, A₀ i j * Matrix.bangSignVec y j - b₀ i) := fun y ↦ by
      simp_rw [hφ_mul i, mul_assoc, ← Finset.mul_sum, b, ← mul_sub]
    rw [hscale x, hscale (Function.update x h (!x h))]
    have hprod : (φ i * (∑ j : Fin n, A₀ i j * Matrix.bangSignVec x j - b₀ i)) *
          (φ i * (∑ j : Fin n, A₀ i j * Matrix.bangSignVec (Function.update x h (!x h)) j - b₀ i)) =
        φ i ^ 2 * ((∑ j : Fin n, A₀ i j * Matrix.bangSignVec x j - b₀ i) *
          (∑ j : Fin n, A₀ i j * Matrix.bangSignVec (Function.update x h (!x h)) j - b₀ i)) := by
      ring
    rw [hprod]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (hφ_ne i)) hi
  obtain ⟨X, w, hX, hK₁_card, hK₂_far⟩ := exists_good_X_and_w hn hk A b K₁ K₂ N₁ N₂ hN_union
    hN₂_card hrow hcol (fun i hi ↦ (hK₂ i hi).1)
  let eN : ↥N₁ ≃ Fin N₁.card := N₁.equivFin
  have hn_le_sum : n ≤ N₁.card + N₂.card := by
    calc n = (Finset.univ : Finset (Fin n)).card := (Fintype.card_fin n).symm
      _ = (N₁ ∪ N₂).card := by rw [hN_union]
      _ ≤ N₁.card + N₂.card := Finset.card_union_le N₁ N₂
  have hm_ge_half : (n : ℝ) / 2 ≤ (N₁.card : ℝ) := by
    have hcast : (n : ℝ) ≤ (N₁.card : ℝ) + (N₂.card : ℝ) := by exact_mod_cast hn_le_sum
    linarith
  have hm_pos : 0 < N₁.card := by
    have : (0 : ℝ) < (N₁.card : ℝ) := by linarith
    exact_mod_cast this
  have : Nonempty (Fin N₁.card) := ⟨⟨0, hm_pos⟩⟩
  let μy := muP (fun r ↦ X (eN.symm r))
  let μh : Measure (Fin N₁.card) := Measure.uniformOfFinset Finset.univ
  have hμh_prob : IsProbabilityMeasure μh :=
    TauCeti.Probability.isProbabilityMeasure_uniformOfFinset_univ
  let P := μy.prod μh
  let B : Fin k → Set ((Fin N₁.card → Bool) × Fin N₁.card) := fun i ↦ {yh |
    |∑ j : Fin n, A i j * Matrix.bangSignVec (combineParts hN_union eN yh.1 w) j - b i| <
      2 * |A i (eN.symm yh.2).1|}
  have hB_K₂ : ∀ i ∈ K₂, B i = ∅ := fun i hi ↦ by
    ext ⟨y, h⟩
    simp only [B, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    rw [sum_mul_bangSignVec_combineParts hN_disj hN_union eN (A i) y w]
    have hN₁_sq : ∑ j ∈ N₁, A i j ^ 2 = 1 := by
      rw [← Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), hrow i, one_pow]
    have hcs : |∑ r : Fin N₁.card, A i (eN.symm r).1 * Matrix.bangSignVec y r| ≤
        Real.sqrt (n : ℝ) := by
      have hsq_le : (∑ r : Fin N₁.card, A i (eN.symm r).1 * Matrix.bangSignVec y r) ^ 2 ≤
          (∑ r : Fin N₁.card, A i (eN.symm r).1 ^ 2) *
            (∑ r : Fin N₁.card, Matrix.bangSignVec y r ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      have hA_sq : ∑ r : Fin N₁.card, A i (eN.symm r).1 ^ 2 = 1 := by
        rw [← hN₁_sq, ← Finset.sum_coe_sort N₁]
        exact eN.symm.sum_comp (fun j : ↥N₁ ↦ A i j.1 ^ 2)
      have hy_sq : ∑ r : Fin N₁.card, Matrix.bangSignVec y r ^ 2 = (N₁.card : ℝ) := by
        simp
      have hN₁_le : (N₁.card : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (Finset.card_le_univ N₁).trans_eq (Fintype.card_fin n)
      rw [hA_sq, hy_sq, one_mul] at hsq_le
      calc |∑ r : Fin N₁.card, A i (eN.symm r).1 * Matrix.bangSignVec y r|
          = Real.sqrt ((∑ r : Fin N₁.card, A i (eN.symm r).1 * Matrix.bangSignVec y r) ^ 2) :=
            (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (N₁.card : ℝ) := Real.sqrt_le_sqrt hsq_le
        _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hN₁_le
    have hA_le1 : |A i (eN.symm h).1| ≤ 1 := by
      have hsq : A i (eN.symm h).1 ^ 2 ≤ 1 := by
        calc A i (eN.symm h).1 ^ 2 ≤ ∑ j ∈ N₁, A i j ^ 2 :=
              Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (eN.symm h).2
          _ = 1 := hN₁_sq
      nlinarith [abs_nonneg (A i (eN.symm h).1), sq_abs (A i (eN.symm h).1)]
    have hsqrt_gt2 : 2 < Real.sqrt (n : ℝ) := by
      calc (2 : ℝ) = Real.sqrt ((2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt (n : ℝ) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    let s₁ : ℝ := ∑ r : Fin N₁.card, A i (eN.symm r).1 * Matrix.bangSignVec y r
    let s₂ : ℝ := ∑ j : ↥N₂, A i j.1 * Matrix.bangSignVec w j - b i
    have htri : |s₂| ≤ |s₁ + s₂| + |s₁| := by
      simpa [add_sub_cancel_left] using abs_sub (s₁ + s₂) s₁
    have heq : (∑ r : Fin N₁.card, A i (eN.symm r).1 * Matrix.bangSignVec y r) +
          (∑ j : ↥N₂, A i j.1 * Matrix.bangSignVec w j) - b i = s₁ + s₂ := by
      dsimp [s₁, s₂]; ring
    rw [heq]
    have hfar_i : 2 * Real.sqrt (n : ℝ) < |s₂| := hK₂_far i hi
    have hcs' : |s₁| ≤ Real.sqrt (n : ℝ) := hcs
    linarith
  let K₁star := K₁.filter fun i : Fin k ↦
    |∑ j : ↥N₁, A i j.1 * X j + ∑ j : ↥N₂, A i j.1 * Matrix.bangSignVec w j - b i| ≤
      4 * Real.sqrt (Real.log (n : ℝ))
  have hk_le_n : (k : ℝ) ≤ (n : ℝ) := by
    have hn13 : (n : ℝ) ^ (13 / 19 : ℝ) ≤ (n : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : (13 / 19 : ℝ) ≤ 1)).trans_eq
        (Real.rpow_one _)
    have hlog_le : (Real.log (n : ℝ)) ^ (-32 / 19 : ℝ) ≤ 1 := by
      rw [← Real.rpow_zero (Real.log (n : ℝ))]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    calc (k : ℝ) ≤ (10 : ℝ)⁻¹ ^ 11 * (n : ℝ) ^ (13 / 19 : ℝ) *
          (Real.log (n : ℝ)) ^ (-32 / 19 : ℝ) := hk
      _ ≤ 1 * (n : ℝ) * 1 :=
          mul_le_mul (mul_le_mul (by norm_num) hn13 (by positivity) (by norm_num)) hlog_le
            (by positivity) (by positivity)
      _ = (n : ℝ) := by ring
  have hunion_lt1 : P.real (⋃ i : Fin k, B i) < 1 := by
    have hsplit_univ : ∑ i : Fin k, P.real (B i) =
        ∑ i ∈ K₁ \ K₁star, P.real (B i) + ∑ i ∈ K₁star, P.real (B i) +
          ∑ i ∈ K₂, P.real (B i) := by
      have h1 : ∑ i : Fin k, P.real (B i) = ∑ i ∈ K₁, P.real (B i) + ∑ i ∈ K₂, P.real (B i) := by
        rw [← Finset.sum_union hK_disj, hK_union]
      have h2 : ∑ i ∈ K₁, P.real (B i) =
          ∑ i ∈ K₁ \ K₁star, P.real (B i) + ∑ i ∈ K₁star, P.real (B i) := by
        rw [← Finset.sum_union Finset.sdiff_disjoint,
          Finset.sdiff_union_of_subset (Finset.filter_subset _ _)]
      linarith
    have hsum_K₂ : ∑ i ∈ K₂, P.real (B i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hB_K₂ i hi, measureReal_empty]
    have hsum_far : ∑ i ∈ K₁ \ K₁star, P.real (B i) ≤ 2 / (n : ℝ) ^ 3 := by
      have hle_each : ∀ i ∈ K₁ \ K₁star, P.real (B i) ≤ 2 / (n : ℝ) ^ 4 := fun i hi ↦ by
        have hiK₁ : i ∈ K₁ := (Finset.mem_sdiff.mp hi).1
        have hi_not : i ∉ K₁star := (Finset.mem_sdiff.mp hi).2
        have hfar_i : 4 * Real.sqrt (Real.log (n : ℝ)) <
            |∑ j : ↥N₁, A i j.1 * X j + ∑ j : ↥N₂, A i j.1 * Matrix.bangSignVec w j - b i| := by
          by_contra hle_i
          exact hi_not (Finset.mem_filter.mpr ⟨hiK₁, not_lt.mp hle_i⟩)
        exact prob_far_hyperplane_slice_le hn hN_disj hN_union eN (hrow i) hX hfar_i
      have hcard_le_n : ((K₁ \ K₁star).card : ℝ) ≤ (n : ℝ) := by
        have h1 : (K₁ \ K₁star).card ≤ k := (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
        exact (by exact_mod_cast h1 : ((K₁ \ K₁star).card : ℝ) ≤ (k : ℝ)).trans hk_le_n
      calc ∑ i ∈ K₁ \ K₁star, P.real (B i)
          ≤ ∑ _i ∈ K₁ \ K₁star, (2 / (n : ℝ) ^ 4) := Finset.sum_le_sum hle_each
        _ = ((K₁ \ K₁star).card : ℝ) * (2 / (n : ℝ) ^ 4) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) * (2 / (n : ℝ) ^ 4) := mul_le_mul_of_nonneg_right hcard_le_n (by positivity)
        _ = 2 / (n : ℝ) ^ 3 := by field_simp
    have hsum_close : ∑ i ∈ K₁star, P.real (B i) ≤ 1 / 2 := by
      have hle_each : ∀ i ∈ K₁star, P.real (B i) ≤ 100 / Real.sqrt (n : ℝ) := fun i _ ↦
        prob_close_hyperplane_slice_le hn2 hN_disj hN_union hN₂_card eN (A i) (b i) hX w
      have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      calc ∑ i ∈ K₁star, P.real (B i)
          ≤ ∑ _i ∈ K₁star, (100 / Real.sqrt (n : ℝ)) := Finset.sum_le_sum hle_each
        _ = (K₁star.card : ℝ) * (100 / Real.sqrt (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Real.sqrt (n : ℝ) / 200) * (100 / Real.sqrt (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hK₁_card (by positivity)
        _ = 1 / 2 := by field_simp; norm_num
    have htail : 2 / (n : ℝ) ^ 3 < 1 / 2 := by
      rw [div_lt_div_iff₀ (pow_pos hn_pos 3) (by norm_num)]
      have hn3 : (4 : ℝ) < (n : ℝ) ^ 3 := by
        calc (4 : ℝ) < (n : ℝ) := by linarith
          _ = (n : ℝ) * 1 := by ring
          _ ≤ (n : ℝ) * (n : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) hn_pos.le
          _ = (n : ℝ) ^ 3 := by ring
      linarith
    calc P.real (⋃ i : Fin k, B i) ≤ ∑ i : Fin k, P.real (B i) := measureReal_iUnion_fintype_le B
      _ = ∑ i ∈ K₁ \ K₁star, P.real (B i) + ∑ i ∈ K₁star, P.real (B i) +
            ∑ i ∈ K₂, P.real (B i) := hsplit_univ
      _ ≤ 2 / (n : ℝ) ^ 3 + 1 / 2 + 0 := by linarith
      _ < 1 := by linarith
  have hne : (⋃ i : Fin k, B i)ᶜ.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
    rw [h, probReal_univ] at hunion_lt1
    exact lt_irrefl 1 hunion_lt1
  obtain ⟨⟨y, h⟩, hyh_compl⟩ := hne
  let z : Fin n → Bool := combineParts hN_union eN y w
  let h₁ : Fin n := (eN.symm h).1
  have hgood : ∀ i : Fin k,
      2 * |A i h₁| ≤ |∑ j : Fin n, A i j * Matrix.bangSignVec z j - b i| := fun i ↦ by
    have hnot : (y, h) ∉ B i := fun hmem ↦ hyh_compl (Set.mem_iUnion.mpr ⟨i, hmem⟩)
    simpa [B, z, h₁] using hnot
  obtain ⟨i, hi_neg⟩ := hA_slice z h₁
  let u : ℝ := ∑ j : Fin n, A i j * Matrix.bangSignVec z j - b i
  let v : ℝ := ∑ j : Fin n, A i j * Matrix.bangSignVec (Function.update z h₁ (!z h₁)) j - b i
  have huv_diff : |u - v| = 2 * |A i h₁| := by
    have hsub : u - v = (2 * A i h₁) * Matrix.bangSignVec z h₁ := by
      dsimp only [u, v]
      rw [show (∑ j : Fin n, A i j * Matrix.bangSignVec z j - b i) -
            (∑ j : Fin n, A i j * Matrix.bangSignVec (Function.update z h₁ (!z h₁)) j - b i) =
            ∑ j : Fin n, A i j *
              (Matrix.bangSignVec z j - Matrix.bangSignVec (Function.update z h₁ (!z h₁)) j) by
          rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring]
      refine (Finset.sum_eq_single h₁ (fun j _ hj ↦ ?_)
        (fun hmem ↦ absurd (Finset.mem_univ h₁) hmem)).trans ?_
      · rw [Matrix.bangSignVec_apply, Matrix.bangSignVec_apply, Function.update_of_ne hj,
          sub_self, mul_zero]
      · rw [Matrix.bangSignVec_apply, Matrix.bangSignVec_apply, Function.update_self]
        cases hz : z h₁ <;> simp <;> ring
    calc |u - v| = |(2 * A i h₁) * Matrix.bangSignVec z h₁| := by rw [hsub]
      _ = |2 * A i h₁| * |Matrix.bangSignVec z h₁| := abs_mul _ _
      _ = |2| * |A i h₁| * 1 := by rw [abs_mul, Matrix.bangSignVec_abs]
      _ = 2 * |A i h₁| := by norm_num
  have hlt : |u| < |u - v| := abs_lt_of_mul_neg hi_neg
  linarith [hgood i]

/-- Existential threshold form of the main lower bound for hyperplane collections slicing all
edges of `{-1, 1}^n`. -/
theorem exists_threshold_card_gt_of_signSlicesAllEdges :
    ∃ n₀ : ℕ, ∀ {n : ℕ}, n₀ ≤ n →
      ∀ {ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)))},
        SignSlicesAllEdges ℋ →
        (n : ℝ) ^ (13 / 19 : ℝ) / ((10 : ℝ) ^ 11 * (Real.log (n : ℝ)) ^ (32 / 19 : ℝ)) <
          (ℋ.card : ℝ) :=
  ⟨n₀Main, fun hn _ hℋ ↦ card_gt_of_signSlicesAllEdges hn hℋ⟩

/-- Main lower bound transported via `boolToSignAffineEquiv` to hyperplane collections slicing all
edges of the standard Boolean hypercube `{0, 1}^n`. -/
theorem card_gt_of_booleanCube_slicesAllEdges {n : ℕ} (hn : n₀Main ≤ n)
    {ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)))}
    (hℋ : BooleanCube.SlicesAllEdges ℋ) :
    (n : ℝ) ^ (13 / 19 : ℝ) / ((10 : ℝ) ^ 11 * (Real.log (n : ℝ)) ^ (32 / 19 : ℝ)) <
      (ℋ.card : ℝ) := by
  let emb := (affineSubspaceMapEquiv (boolToSignAffineEquiv (Fin n))).toEmbedding
  have hsign : SignSlicesAllEdges (ℋ.map emb) :=
    signSlicesAllEdges_map_boolToSign_iff.mpr hℋ
  simpa [Finset.card_map] using card_gt_of_signSlicesAllEdges hn hsign

/-- Existential threshold form of the main lower bound for hyperplane collections slicing all
edges of the standard Boolean hypercube `{0, 1}^n`. -/
theorem exists_threshold_card_gt_of_booleanCube_slicesAllEdges :
    ∃ n₀ : ℕ, ∀ {n : ℕ}, n₀ ≤ n →
      ∀ {ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)))},
        BooleanCube.SlicesAllEdges ℋ →
        (n : ℝ) ^ (13 / 19 : ℝ) / ((10 : ℝ) ^ 11 * (Real.log (n : ℝ)) ^ (32 / 19 : ℝ)) <
          (ℋ.card : ℝ) :=
  ⟨n₀Main, fun hn _ hℋ ↦ card_gt_of_booleanCube_slicesAllEdges hn hℋ⟩

/-- Intended-domain witness at dimension `n₀Main`: the `n₀Main` coordinate mid-hyperplanes
slice all edges of `{-1, 1}^n₀Main`, have cardinality `n₀Main`, and satisfy the main lower
bound non-vacuously. -/
theorem signSlicesAllEdges_n₀Main_witness :
    ∃ ℋ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin n₀Main))),
      n₀Main ≤ n₀Main ∧ SignSlicesAllEdges ℋ ∧ ℋ.card = n₀Main ∧
      (n₀Main : ℝ) ^ (13 / 19 : ℝ) / ((10 : ℝ) ^ 11 * (Real.log (n₀Main : ℝ)) ^ (32 / 19 : ℝ)) <
        (ℋ.card : ℝ) := by
  obtain ⟨ℋ, hℋ, hcard⟩ := exists_signSlicesAllEdges_card_eq n₀Main
  exact ⟨ℋ, le_rfl, hℋ, hcard, card_gt_of_signSlicesAllEdges le_rfl hℋ⟩

end MainTheorems

end Papers.arxiv_2510_16592

end
