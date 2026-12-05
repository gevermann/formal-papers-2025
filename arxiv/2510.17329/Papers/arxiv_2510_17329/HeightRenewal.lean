module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claude Godrèche, Jean-Marc Luck, "The first
   positive position of a lattice random walk", arXiv:2510.17329 (v1),
   https://arxiv.org/abs/2510.17329, DOI: https://doi.org/10.1088/1742-5468/ae2ed2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17329.Defs
public import Papers.arxiv_2510_17329.Renewal
import Papers.arxiv_2510_17329.Enhancement
import Papers.arxiv_2510_17329.Factorization
import Papers.arxiv_2510_17329.FirstPositive
import Papers.arxiv_2510_17329.FirstPositiveMoments
import Papers.arxiv_2510_17329.Survival
import Papers.arxiv_2510_17329.WienerHopf
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Height Renewal Process of the First Positive Position

Formalizes Section 2.7 (eqs. `(2.64)`--`(2.74)`) and Appendix `\ref{appb}` (`\ref{navelin}`,
eq. `(B.10)`) of `paper.tex` (`arXiv:2510.17329v1`). Specializes the
integer renewal framework to `firstPosPMF`, proving `G_k = 1 + ⟨N_k⟩`, the exponential asymptotic
expansion of `⟨N_k⟩`, finite-`x` backward and forward length distributions and equilibrium limits,
equilibrium PGFs (`\ref{zbres}`), and the first two moments of `B` and `E`.

## Main declarations

* `Papers.«arxiv-2510.17329».firstPosPMF`, `pmfGenFun_firstPosPMF`,
  `tsum_firstPosPMF_mul_eq_firstPosMoment`, `homWienerHopfSeq_eq_one_add_mean_renewalCount`,
  `renewal_offset_eq_extrap`, `mean_renewalCount_firstPosPMF_asymptotic`.
* `Papers.«arxiv-2510.17329».prob_backwardLength_firstPosPMF`,
  `tendsto_prob_backwardLength_firstPosPMF`, `prob_forwardLength_firstPosPMF`,
  `tendsto_prob_forwardLength_firstPosPMF`, `tsum_eqBackwardProb_mul_pow`,
  `tsum_eqBackwardProb_mul_pow_eq_exp_factorialCumulant`, `eqBackwardGenFun_firstPosPMF`,
  `eqForwardGenFun_firstPosPMF`, `eqBackwardMoment_one`, `eqBackwardMoment_two`,
  `eqForwardMoment_one`, `eqForwardMoment_two`.

## Source correspondence

* `paper.tex` (`arXiv:2510.17329v1`), Section `\ref{key}`,
  Subsection 2.7 (`\ref{gnrel}`--`\ref{zbres}`, eqs. `(2.64)`--`(2.74)`), and Appendix
  `\ref{appb}` (`\ref{navelin}`, eq. `(B.10)`).
-/

namespace Papers.arxiv_2510_17329

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter

public section

/-! ### Private Measure, Power-Series, and Polynomial Helpers -/

private lemma summable_norm_mul_pow_of_linear {f : ℕ → ℂ} (C : ℝ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hbd : ∀ m : ℕ, ‖f m‖ ≤ C * ((m : ℝ) + 1)) :
    Summable (fun m : ℕ ↦ ‖f m‖ * r ^ m) := by
  have h1 : Summable (fun m : ℕ ↦ (m : ℝ) * r ^ m) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (r := r)
      (by simpa [Real.norm_of_nonneg hr0] using hr1)
  refine Summable.of_norm_bounded ((h1.mul_left C).add
    ((summable_geometric_of_lt_one hr0 hr1).mul_left C)) fun m ↦ ?_
  rw [Real.norm_of_nonneg (by positivity)]
  calc ‖f m‖ * r ^ m ≤ C * ((m : ℝ) + 1) * r ^ m :=
        mul_le_mul_of_nonneg_right (hbd m) (by positivity)
    _ = C * ((m : ℝ) * r ^ m) + C * r ^ m := by ring

private lemma summable_mul_pow_of_linear {f : ℕ → ℂ} (C : ℝ)
    (hbd : ∀ m : ℕ, ‖f m‖ ≤ C * ((m : ℝ) + 1)) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun m : ℕ ↦ f m * z ^ m) :=
  Summable.of_norm_bounded (summable_norm_mul_pow_of_linear C (norm_nonneg z) hz hbd) fun m ↦ by
    rw [norm_mul, norm_pow]

private lemma powerSeries_coeff_eq_zero_of_vanish_near_zero {f : ℕ → ℂ}
    (hsum : Summable (fun n : ℕ ↦ ‖f n‖ * (1 / 2 : ℝ) ^ n)) {δ : ℝ} (hδ : 0 < δ)
    (hzero : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < δ → (∑' n : ℕ, f n * z ^ n) = 0) (n : ℕ) :
    f n = 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_contra hne
    let tail : ℕ → ℝ := fun j ↦ ‖f (j + (n + 1))‖ * (1 / 2 : ℝ) ^ (j + (n + 1))
    have htail : Summable tail := (summable_nat_add_iff (n + 1)).mpr hsum
    let M : ℝ := (2 : ℝ) ^ (n + 1) * ∑' j : ℕ, tail j
    have hM : 0 ≤ M :=
      mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by dsimp [tail]; positivity)
    let t : ℝ := min (min (1 / 2) (δ / 2)) (‖f n‖ / (2 * (M + 1)))
    have ht0 : 0 < t := by have := norm_pos_iff.mpr hne; dsimp [t]; positivity
    have hth : t ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have htδ : t < δ := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith)
    have htM : t * M < ‖f n‖ :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hM).trans_lt <| by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith [norm_pos_iff.mpr hne]
    let z : ℂ := (t : ℂ)
    have hzn : ‖z‖ = t := by simp [z, Real.norm_of_nonneg ht0.le]
    have hzsum : Summable (fun k : ℕ ↦ f k * z ^ k) :=
      Summable.of_norm_bounded hsum fun k ↦ by
        rw [norm_mul, norm_pow, hzn]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0.le hth k) (norm_nonneg _)
    have hsp := (hzsum.sum_add_tsum_nat_add (n + 1)).trans (hzero z (hzn ▸ ht0) (hzn ▸ htδ))
    rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun m hm ↦ by
      rw [ih m (Finset.mem_range.mp hm), zero_mul]), zero_add] at hsp
    have hfn : z ^ n * (f n + z * ∑' j : ℕ, f (j + (n + 1)) * z ^ j) = 0 := by
      calc z ^ n * (f n + z * ∑' j : ℕ, f (j + (n + 1)) * z ^ j)
          = f n * z ^ n + ∑' j : ℕ, z ^ (n + 1) * (f (j + (n + 1)) * z ^ j) := by
              rw [tsum_mul_left, pow_succ]; ring
        _ = f n * z ^ n + ∑' j : ℕ, f (j + (n + 1)) * z ^ (j + (n + 1)) := by
              congr 1; exact tsum_congr fun j ↦ by rw [pow_add]; ring
        _ = 0 := hsp
    have hval := eq_neg_of_add_eq_zero_left
      ((mul_eq_zero.mp hfn).resolve_left (pow_ne_zero n (Complex.ofReal_ne_zero.mpr ht0.ne')))
    have hbd : ∀ j : ℕ, ‖f (j + (n + 1)) * z ^ j‖ ≤ (2 : ℝ) ^ (n + 1) * tail j := fun j ↦ by
      rw [norm_mul, norm_pow, hzn]; dsimp [tail]
      have hpow : (2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ (j + (n + 1)) = (1 / 2 : ℝ) ^ j := by
        rw [pow_add (1 / 2 : ℝ) j (n + 1), ← mul_assoc, mul_comm ((2 : ℝ) ^ (n + 1)), mul_assoc,
          ← mul_pow]; norm_num
      calc ‖f (j + (n + 1))‖ * t ^ j ≤ ‖f (j + (n + 1))‖ * (1 / 2 : ℝ) ^ j :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0.le hth j) (norm_nonneg _)
        _ = (2 : ℝ) ^ (n + 1) * (‖f (j + (n + 1))‖ * (1 / 2 : ℝ) ^ (j + (n + 1))) := by
            rw [← mul_assoc, mul_comm ((2 : ℝ) ^ (n + 1)), mul_assoc, hpow]
    have htz := Summable.of_norm_bounded (htail.mul_left _) hbd
    have hle : ‖f n‖ ≤ t * M := by
      rw [hval, norm_neg, norm_mul, hzn]
      exact mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm htz.norm).trans
        ((Summable.tsum_le_tsum hbd htz.norm (htail.mul_left _)).trans tsum_mul_left.le)) ht0.le
    linarith

private lemma elemSymmZero_nonneg {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) (k : ℕ) :
    0 ≤ elemSymmZero rf k := by
  suffices ∀ d k : ℕ, K - k = d → 0 ≤ elemSymmZero rf k from this (K - k) k rfl
  intro d; induction d with
  | zero => intro k hk; rw [elemSymmZero_of_range_le rf hρ.one_le_range (by omega)]
  | succ d ih =>
    intro k hk
    have h1 : 0 ≤ elemSymmZero rf (k + 1) :=
      if h : k + 1 < K then ih (k + 1) (by omega)
      else (elemSymmZero_of_range_le rf hρ.one_le_range (by omega)).ge
    have hf := firstPosProb_eq_elemSymmZero_sub hρ rf (by omega : 1 ≤ k + 1)
    simp only [Nat.add_sub_cancel] at hf; linarith [firstPosProb_nonneg hρ (k + 1)]

private lemma finset_range_mul_tsum_pow {K : ℕ} (A B : ℕ → ℂ) {z : ℂ}
    (hB : Summable (fun m : ℕ ↦ B m * z ^ m)) :
    HasSum (fun x : ℕ ↦ (∑ r ∈ Finset.range (min (x + 1) K), A r * B (x - r)) * z ^ x)
      ((∑ r ∈ Finset.range K, A r * z ^ r) * ∑' m : ℕ, B m * z ^ m) := by
  have hterm : ∀ r ∈ Finset.range K,
      HasSum (fun x : ℕ ↦ (if r ≤ x then A r * B (x - r) else 0) * z ^ x)
        ((A r * z ^ r) * ∑' m : ℕ, B m * z ^ m) := fun r _ ↦ by
    have hinit : ∑ i ∈ Finset.range r, (if r ≤ i then A r * B (i - r) else 0) * z ^ i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [not_le.mpr (Finset.mem_range.mp hi)]
    have hshift := (hasSum_nat_add_iff r
      (f := fun x : ℕ ↦ (if r ≤ x then A r * B (x - r) else 0) * z ^ x)).mp (by
        convert (hB.hasSum.mul_left (A r * z ^ r)) using 1
        ext m; simp only [le_add_iff_nonneg_left, zero_le, ↓reduceIte, add_tsub_cancel_right]
        rw [pow_add]; ring)
    rwa [hinit, add_zero] at hshift
  have hsum := hasSum_sum hterm
  rw [← Finset.sum_mul] at hsum
  refine hsum.congr_fun fun x ↦ ?_
  rw [← Finset.sum_mul, ← Finset.sum_filter]
  congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext r; simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]; omega

private lemma coeff_eq_of_doubleGenFun_eq (S : ℕ → Finset ℕ) (p c : ℕ → ℕ → ℝ) (C₀ : ℝ)
    (_hC₀ : 0 ≤ C₀)
    (hp_bd : ∀ m : ℕ, ∑ j ∈ S m, |p m j| ≤ C₀ * ((m : ℝ) + 1))
    (hc_bd : ∀ m : ℕ, ∑ j ∈ S m, |c m j| ≤ C₀ * ((m : ℝ) + 1))
    (hgen : ∀ y : ℂ, ‖y‖ < 1 → ∃ δ : ℝ, 0 < δ ∧
      ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < δ → ‖z‖ < 1 →
        (∑' m : ℕ, (∑ j ∈ S m, (p m j : ℂ) * y ^ j) * z ^ m) =
          ∑' m : ℕ, (∑ j ∈ S m, (c m j : ℂ) * y ^ j) * z ^ m)
    (x k : ℕ) (hk : k ∈ S x) : p x k = c x k := by
  let P (n : ℕ) : Polynomial ℂ := ∑ j ∈ S n, Polynomial.C (p n j : ℂ) * Polynomial.X ^ j
  let Q (n : ℕ) : Polynomial ℂ := ∑ j ∈ S n, Polynomial.C (c n j : ℂ) * Polynomial.X ^ j
  have heval_sum : ∀ (a : ℕ → ℕ → ℝ) (n : ℕ) (w : ℂ),
      (∑ j ∈ S n, Polynomial.C (a n j : ℂ) * Polynomial.X ^ j).eval w =
        ∑ j ∈ S n, (a n j : ℂ) * w ^ j := fun a n w ↦ by
    rw [← Polynomial.coe_evalRingHom w, map_sum]; simp [Polynomial.coe_evalRingHom]
  have hbd_eval : ∀ (a : ℕ → ℕ → ℝ) (ha : ∀ m : ℕ, ∑ j ∈ S m, |a m j| ≤ C₀ * ((m : ℝ) + 1))
      (y : ℂ) (hy : ‖y‖ < 1) (m : ℕ),
      ‖(∑ j ∈ S m, Polynomial.C (a m j : ℂ) * Polynomial.X ^ j).eval y‖ ≤
        C₀ * ((m : ℝ) + 1) := fun a ha y hy m ↦ by
    rw [heval_sum]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans (ha m))
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) hy.le)
  have heval : ∀ y : ℂ, ‖y‖ < 1 → (P x).eval y = (Q x).eval y := fun y hy ↦ by
    let d : ℕ → ℂ := fun m ↦ (P m).eval y - (Q m).eval y
    have hP_le := hbd_eval p hp_bd y hy
    have hQ_le := hbd_eval c hc_bd y hy
    have hsum_d : Summable (fun m : ℕ ↦ ‖d m‖ * (1 / 2 : ℝ) ^ m) :=
      summable_norm_mul_pow_of_linear (2 * C₀) (by norm_num) (by norm_num) fun m ↦ by
        linarith [norm_sub_le ((P m).eval y) ((Q m).eval y), hP_le m, hQ_le m]
    obtain ⟨δ, hδ, hfg⟩ := hgen y hy
    have hzero : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < min δ 1 → (∑' m : ℕ, d m * z ^ m) = 0 :=
      fun z hz0 hzmin ↦ by
        have hz1 : ‖z‖ < 1 := lt_of_lt_of_le hzmin (min_le_right _ _)
        have hsub : (fun m : ℕ ↦ d m * z ^ m) =
            fun m ↦ (P m).eval y * z ^ m - (Q m).eval y * z ^ m :=
          funext fun m ↦ by dsimp [d]; ring
        rw [hsub, ((summable_mul_pow_of_linear C₀ hP_le hz1).hasSum.sub
          (summable_mul_pow_of_linear C₀ hQ_le hz1).hasSum).tsum_eq]
        simp_rw [heval_sum]
        rw [hfg z hz0 (lt_of_lt_of_le hzmin (min_le_left _ _)) hz1, sub_self]
    exact sub_eq_zero.mp
      (powerSeries_coeff_eq_zero_of_vanish_near_zero hsum_d (lt_min hδ zero_lt_one) hzero x)
  have hpoly : P x = Q x := Polynomial.eq_of_infinite_eval_eq (P x) (Q x) <|
    (Set.infinite_range_of_injective (f := fun n : ℕ ↦ ((n + 2 : ℕ) : ℂ)⁻¹) fun a b h ↦ by
      have := Nat.cast_injective (R := ℂ) (inv_injective h); omega).mono <| by
      rintro w ⟨n, rfl⟩
      exact heval _ (by
        rw [norm_inv, Complex.norm_natCast]
        exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < n + 2)))
  have hc := congrArg (fun r : Polynomial ℂ ↦ r.coeff k) hpoly
  dsimp [P, Q] at hc
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow] at hc
  have hsum_k : ∀ a : ℕ → ℝ, (∑ j ∈ S x, if k = j then (a j : ℂ) else 0) = (a k : ℂ) := fun a ↦ by
    rw [Finset.sum_eq_single k (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hj)
      (fun h ↦ absurd hk h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  rw [hsum_k (p x), hsum_k (c x)] at hc
  exact Complex.ofReal_inj.mp hc

private lemma prod_one_add_roots_eq_real {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) :
    (∏ a : Fin (K - 1), (1 + rf.roots a)) =
      (enhancementFactor hρ * Real.sqrt (diffusionCoeff K ρ) : ℂ) := by
  rw [← Complex.ofReal_mul]
  exact Complex.ext (enhancementFactor_mul_sqrt_diffusionCoeff hρ rf).symm
    (rootFactorization_im_eq_zero hρ rf).2.1

private lemma ed_ne_zero {K : ℕ} {ρ : ℤ → ℝ} (hρ : IsSymmFiniteRangeStepDist K ρ) :
    enhancementFactor hρ * Real.sqrt (diffusionCoeff K ρ) ≠ 0 :=
  mul_ne_zero (by linarith [one_le_enhancementFactor hρ])
    (Real.sqrt_pos.mpr (diffusionCoeff_pos hρ)).ne'

private lemma summable_survivalGreen_div_sq {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun m : ℕ ↦
      ((survivalGreen hρ m / enhancementFactor hρ ^ 2 : ℝ) : ℂ) * z ^ m) := by
  have hE2_pos : 0 < enhancementFactor hρ ^ 2 :=
    pow_pos (by linarith [one_le_enhancementFactor hρ]) 2
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg z) hz) fun m ↦ ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg
    (div_nonneg (survivalGreen_nonneg hρ m) hE2_pos.le)]
  exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg z) m)
    ((div_le_one hE2_pos).mpr (survivalGreen_le hρ m))

private lemma tsum_survivalGreen_div_sq {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (z : ℂ) :
    (∑' m : ℕ, ((survivalGreen hρ m / enhancementFactor hρ ^ 2 : ℝ) : ℂ) * z ^ m) =
      survivalGenFun hρ z / (enhancementFactor hρ : ℂ) ^ 2 := by
  rw [survivalGenFun_def, ← tsum_div_const]
  exact tsum_congr fun m ↦ by push_cast; ring

private lemma firstPosProb_eq_zero_of_notMem_Icc {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) {k : ℕ} (hk : k ∉ Finset.Icc 1 K) :
    firstPosProb hρ k = 0 := by
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
  rcases hk with hk0 | hkK
  · rw [show k = 0 by omega, firstPosProb_zero]
  · exact firstPosProb_eq_zero_of_range_lt hρ hkK

/-! ### `firstPosPMF` and Basic Moment / Generating-Function Identifications -/

/-- The first positive position distribution `k ↦ f_k` packaged as a canonical `PMF ℕ`. -/
noncomputable def firstPosPMF {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) : PMF ℕ :=
  ⟨fun k ↦ ENNReal.ofReal (firstPosProb hρ k), by
    have hsub : Function.support (fun k : ℕ ↦ ENNReal.ofReal (firstPosProb hρ k)) ⊆
        (Finset.Icc 1 K : Set ℕ) := fun k hk ↦ by
      rw [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le] at hk
      by_contra hnot; rw [Finset.mem_coe] at hnot
      rw [firstPosProb_eq_zero_of_notMem_Icc hρ hnot] at hk; exact lt_irrefl 0 hk
    rw [← hasSum_subtype_iff_of_support_subset hsub]
    have heq : (∑ k : Finset.Icc 1 K, ENNReal.ofReal (firstPosProb hρ k)) = 1 := by
      rw [Finset.sum_coe_sort (Finset.Icc 1 K) (fun k ↦ ENNReal.ofReal (firstPosProb hρ k)),
        ← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ firstPosProb_nonneg hρ k),
        sum_firstPosProb_eq_one hρ, ENNReal.ofReal_one]
    rw [← heq]; exact hasSum_fintype _⟩

/-- Application lemma for `firstPosPMF`. -/
theorem firstPosPMF_apply {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (k : ℕ) :
    firstPosPMF hρ k = ENNReal.ofReal (firstPosProb hρ k) := by rfl

/-- Real-valued probability mass `(firstPosPMF hρ k).toReal = f_k`. -/
@[simp]
theorem firstPosPMF_toReal {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (k : ℕ) :
    (firstPosPMF hρ k).toReal = firstPosProb hρ k := by
  rw [firstPosPMF_apply, ENNReal.toReal_ofReal (firstPosProb_nonneg hρ k)]

/-- Vanishing mass at `0` for `firstPosPMF`. -/
@[simp]
theorem firstPosPMF_zero {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) :
    firstPosPMF hρ 0 = 0 := by simp [firstPosPMF_apply]

/-- Identification of the `PMF` generating series of `firstPosPMF` with `firstPosGenFun`. -/
theorem pmfGenFun_firstPosPMF {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (z : ℂ) :
    pmfGenFun (firstPosPMF hρ) z = firstPosGenFun hρ z := by
  rw [pmfGenFun_def, firstPosGenFun_eq_sum_Icc hρ z, tsum_eq_sum (s := Finset.Icc 1 K)]
  · exact Finset.sum_congr rfl fun k _ ↦ by rw [firstPosPMF_toReal]
  · intro k hk
    rw [firstPosPMF_toReal, firstPosProb_eq_zero_of_notMem_Icc hρ hk, Complex.ofReal_zero,
      zero_mul]

/-- Summability of moments of any order `m : ℕ` under `firstPosPMF`. -/
theorem summable_firstPosPMF_mul {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (m : ℕ) :
    Summable (fun k : ℕ ↦ (k : ℝ) ^ m * (firstPosPMF hρ k).toReal) :=
  summable_of_ne_finset_zero (s := Finset.Icc 1 K) fun k hk ↦ by
    rw [firstPosPMF_toReal, firstPosProb_eq_zero_of_notMem_Icc hρ hk, mul_zero]

/-- Identification of the `m`-th moment sum under `firstPosPMF` with `firstPosMoment`. -/
theorem tsum_firstPosPMF_mul_eq_firstPosMoment {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (m : ℕ) :
    ∑' k : ℕ, (k : ℝ) ^ m * (firstPosPMF hρ k).toReal = firstPosMoment hρ m := by
  rw [tsum_eq_sum (s := Finset.Icc 1 K), firstPosMoment_def]
  · exact Finset.sum_congr rfl fun k _ ↦ by rw [firstPosPMF_toReal]
  · intro k hk; rw [firstPosPMF_toReal, firstPosProb_eq_zero_of_notMem_Icc hρ hk, mul_zero]

/-! ### Homogeneous Wiener--Hopf Sequence and Renewal Count Asymptotics -/

/-- Expression of the homogeneous Wiener--Hopf generating series in terms of `firstPosGenFun`
on `‖z‖ < 1`. -/
theorem homWienerHopfGenFun_eq_inv_one_sub_mul {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ)
    {z : ℂ} (hz : ‖z‖ < 1) :
    homWienerHopfGenFun (homWienerHopfSeq rf) z =
      1 / ((1 - z) * (1 - firstPosGenFun hρ z)) := by
  rw [homWienerHopfGenFun_eq hρ rf hz, firstPosGenFun_eq_prod hρ rf z]; ring

/-- Renewal interpretation `G_k = 1 + 𝔼[N_k]` of the homogeneous Wiener--Hopf sequence under the
height renewal law `renewalLaw (firstPosPMF hρ)`. -/
theorem homWienerHopfSeq_eq_one_add_mean_renewalCount {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) (k : ℕ) :
    homWienerHopfSeq rf k =
      1 + ∫ X : ℕ → ℕ, (renewalCount X k : ℝ) ∂renewalLaw (firstPosPMF hρ) := by
  let μ : Measure (ℕ → ℕ) := renewalLaw (firstPosPMF hρ)
  let mN : ℕ → ℝ := fun j ↦ ∫ X : ℕ → ℕ, (renewalCount X j : ℝ) ∂μ
  have hae_le : ∀ j : ℕ, ∀ᵐ X ∂μ, (renewalCount X j : ℝ) ≤ (j : ℝ) := fun j ↦ by
    filter_upwards [ae_zero_and_strictMono_renewalLaw (firstPosPMF_zero hρ)] with X ⟨h0, hm⟩
    exact_mod_cast renewalCount_le h0 hm j
  have hint : ∀ j : ℕ, Integrable (fun X : ℕ → ℕ ↦ (renewalCount X j : ℝ)) μ := fun j ↦
    Integrable.of_bound
      (measurable_from_top.comp (measurable_renewalCount j)).aestronglyMeasurable (j : ℝ) <| by
        filter_upwards [hae_le j] with X hle
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact hle
  have hmN_nn : ∀ j : ℕ, 0 ≤ mN j := fun j ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _
  have hmN_le : ∀ j : ℕ, mN j ≤ j := fun j ↦ by
    simpa [μ, mN] using integral_mono_ae (hint j) (integrable_const (j : ℝ)) (hae_le j)
  let d : ℕ → ℂ := fun j ↦ ((1 + mN j - homWienerHopfSeq rf j : ℝ) : ℂ)
  obtain ⟨C, _, hG_le⟩ := homWienerHopfSeq_le_linear hρ rf
  have hsum_d : Summable (fun j : ℕ ↦ ‖d j‖ * (1 / 2 : ℝ) ^ j) :=
    summable_norm_mul_pow_of_linear (1 + C) (by norm_num) (by norm_num) fun j ↦ by
      dsimp [d]; rw [Complex.norm_real, Real.norm_eq_abs]
      calc |1 + mN j - homWienerHopfSeq rf j|
            ≤ |1 + mN j| + |homWienerHopfSeq rf j| := abs_sub _ _
        _ ≤ (1 + (j : ℝ)) + C * ((j + 1 : ℕ) : ℝ) := by
              rw [abs_of_nonneg (by linarith [hmN_nn j])]
              exact add_le_add (by linarith [hmN_le j]) (hG_le j)
        _ = (1 + C) * ((j : ℝ) + 1) := by push_cast; ring
  have hzero : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < 1 → (∑' j : ℕ, d j * z ^ j) = 0 := fun z _ hz ↦ by
    have h1 : HasSum (fun j : ℕ ↦ (1 : ℂ) * z ^ j) (1 / (1 - z)) := by
      simpa [one_div] using hasSum_geometric_of_norm_lt_one hz
    have hmN_sum : Summable (fun j : ℕ ↦ (mN j : ℂ) * z ^ j) :=
      summable_mul_pow_of_linear 1 (fun j ↦ by
        rw [Complex.norm_real, Real.norm_of_nonneg (hmN_nn j)]; linarith [hmN_le j]) hz
    have hmN_coe : ∀ j : ℕ, (mN j : ℂ) = ∫ X : ℕ → ℕ, ((renewalCount X j : ℝ) : ℂ) ∂μ :=
      fun j ↦ by simpa [mN] using (Complex.ofRealCLM.integral_comp_comm (hint j)).symm
    have hsum_eq : (∑' j : ℕ, (mN j : ℂ) * z ^ j) =
        firstPosGenFun hρ z / ((1 - z) * (1 - firstPosGenFun hρ z)) := by
      simp_rw [hmN_coe]; dsimp only [μ]
      rw [tsum_mean_renewalCount_mul_pow (firstPosPMF_zero hρ) hz, pmfGenFun_firstPosPMF]
    have h3 : HasSum (fun j : ℕ ↦ (homWienerHopfSeq rf j : ℂ) * z ^ j)
        (1 / ((1 - z) * (1 - firstPosGenFun hρ z))) := by
      rw [← homWienerHopfGenFun_eq_inv_one_sub_mul hρ rf hz, homWienerHopfGenFun_def]
      exact (summable_homWienerHopfSeq_mul_pow hρ rf hz).hasSum
    have hcomb := (h1.add (hsum_eq ▸ hmN_sum.hasSum)).sub h3
    have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by rw [← h] at hz; simp at hz
    have h1f : 1 - firstPosGenFun hρ z ≠ 0 := by
      rw [← pmfGenFun_firstPosPMF]; exact one_sub_pmfGenFun_ne_zero (firstPosPMF_zero hρ) hz
    have hval : 1 / (1 - z) + firstPosGenFun hρ z / ((1 - z) * (1 - firstPosGenFun hρ z)) -
        1 / ((1 - z) * (1 - firstPosGenFun hρ z)) = 0 := by field_simp [h1z, h1f]; ring
    rw [hval] at hcomb
    exact (hcomb.congr_fun fun j ↦ by dsimp [d]; push_cast; ring).tsum_eq
  have hd0 := Complex.ofReal_inj.mp (powerSeries_coeff_eq_zero_of_vanish_near_zero
    hsum_d one_pos hzero k)
  change 1 + mN k - homWienerHopfSeq rf k = 0 at hd0; linarith

/-- Algebraic identity equating the renewal asymptotic offset
`(⟨H^2⟩ + ⟨H⟩ - 2 ⟨H⟩^2) / (2 ⟨H⟩^2)` to `ℓ / (ℰ √D) - 1`. -/
theorem renewal_offset_eq_extrap {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) :
    (firstPosMoment hρ 2 + firstPosMoment hρ 1 - 2 * firstPosMoment hρ 1 ^ 2) /
      (2 * firstPosMoment hρ 1 ^ 2) =
      extrapolationLength rf / (enhancementFactor hρ * Real.sqrt (diffusionCoeff K ρ)) - 1 := by
  have ⟨hE_ne, hD_ne⟩ := mul_ne_zero_iff.mp (ed_ne_zero hρ)
  rw [firstPosMoment_one hρ, firstPosMoment_two_eq_extrap hρ rf]
  field_simp [hE_ne, hD_ne]; ring

/-- Exponential asymptotic expansion of the mean renewal count `𝔼[N_k]` under `firstPosPMF`. -/
theorem mean_renewalCount_firstPosPMF_asymptotic {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) :
    (∃ c C : ℝ, 0 < c ∧ c < 1 ∧ 0 ≤ C ∧ ∀ k : ℕ,
      |∫ X : ℕ → ℕ, (renewalCount X k : ℝ) ∂renewalLaw (firstPosPMF hρ) -
        ((k : ℝ) / firstPosMoment hρ 1 +
          (firstPosMoment hρ 2 + firstPosMoment hρ 1 - 2 * firstPosMoment hρ 1 ^ 2) /
            (2 * firstPosMoment hρ 1 ^ 2))| ≤ C * c ^ k) ∧
      Tendsto (fun k : ℕ ↦
        ∫ X : ℕ → ℕ, (renewalCount X k : ℝ) ∂renewalLaw (firstPosPMF hρ) -
          ((k : ℝ) / firstPosMoment hρ 1 +
            (firstPosMoment hρ 2 + firstPosMoment hρ 1 - 2 * firstPosMoment hρ 1 ^ 2) /
              (2 * firstPosMoment hρ 1 ^ 2))) atTop (nhds 0) := by
  rcases exists_rootFactorization hρ with ⟨rf⟩
  have heq : ∀ k : ℕ,
      ∫ X : ℕ → ℕ, (renewalCount X k : ℝ) ∂renewalLaw (firstPosPMF hρ) -
        ((k : ℝ) / firstPosMoment hρ 1 +
          (firstPosMoment hρ 2 + firstPosMoment hρ 1 - 2 * firstPosMoment hρ 1 ^ 2) /
            (2 * firstPosMoment hρ 1 ^ 2)) =
        homWienerHopfSeq rf k - ((k : ℝ) + extrapolationLength rf) /
          (enhancementFactor hρ * Real.sqrt (diffusionCoeff K ρ)) := fun k ↦ by
    rw [homWienerHopfSeq_eq_one_add_mean_renewalCount hρ rf k, renewal_offset_eq_extrap hρ rf,
      firstPosMoment_one hρ, add_div]
    ring
  simpa only [heq] using homWienerHopfSeq_asymptotic hρ rf

/-! ### Equilibrium Backward and Forward Renewal Distributions -/

/-- Nonnegativity of the equilibrium backward length distribution `eqBackwardProb`. -/
theorem eqBackwardProb_nonneg {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) (k : ℕ) :
    0 ≤ eqBackwardProb hρ rf k := by
  rw [eqBackwardProb_def]
  exact div_nonneg (elemSymmZero_nonneg hρ rf k)
    (mul_nonneg (by linarith [one_le_enhancementFactor hρ]) (Real.sqrt_nonneg _))

/-- Support cutoff `eqBackwardProb hρ rf k = 0` for `K ≤ k`. -/
theorem eqBackwardProb_eq_zero_of_range_le {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) {k : ℕ} (hk : K ≤ k) :
    eqBackwardProb hρ rf k = 0 := by
  rw [eqBackwardProb_def, elemSymmZero_of_range_le rf hρ.one_le_range hk, zero_div]

/-- Finite normalization `∑_{k=0}^{K-1} eqBackwardProb hρ rf k = 1`. -/
theorem sum_eqBackwardProb_eq_one {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) :
    ∑ k ∈ Finset.range K, eqBackwardProb hρ rf k = 1 := by
  have hprod := prod_one_add_mul_root_eq_sum_elemSymmZero hρ rf 1
  simp only [one_mul, one_pow, mul_one, ← Complex.ofReal_sum] at hprod
  have hre := congrArg Complex.re hprod
  rw [Complex.ofReal_re, ← enhancementFactor_mul_sqrt_diffusionCoeff hρ rf] at hre
  simp_rw [eqBackwardProb_def]
  rw [← Finset.sum_div, ← hre, div_self (ed_ne_zero hρ)]

/-- Series normalization `∑'_{k ≥ 0} eqBackwardProb hρ rf k = 1`. -/
theorem tsum_eqBackwardProb_eq_one {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) :
    ∑' k : ℕ, eqBackwardProb hρ rf k = 1 := by
  rw [tsum_eq_sum (s := Finset.range K), sum_eqBackwardProb_eq_one hρ rf]
  intro k hk; rw [Finset.mem_range, not_lt] at hk
  exact eqBackwardProb_eq_zero_of_range_le hρ rf hk

/-- Nonnegativity of the equilibrium forward length distribution `eqForwardProb`. -/
theorem eqForwardProb_nonneg {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) (k : ℕ) :
    0 ≤ eqForwardProb hρ rf k := by
  rw [eqForwardProb_def]; split_ifs
  · exact le_rfl
  · exact eqBackwardProb_nonneg hρ rf (k - 1)

/-- Shift identity `eqForwardProb hρ rf (k + 1) = eqBackwardProb hρ rf k`. -/
@[simp]
theorem eqForwardProb_succ {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) (k : ℕ) :
    eqForwardProb hρ rf (k + 1) = eqBackwardProb hρ rf k := by
  simp [eqForwardProb_def]

/-- Support cutoff `eqForwardProb hρ rf k = 0` for `K < k`. -/
theorem eqForwardProb_eq_zero_of_range_lt {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) {k : ℕ} (hk : K < k) :
    eqForwardProb hρ rf k = 0 := by
  rw [eqForwardProb_def, ite_eq_right_iff.mpr (by omega)]
  exact eqBackwardProb_eq_zero_of_range_le hρ rf (by omega)

private lemma sum_Icc_eqForwardProb_mul {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) (g : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 K, g k * eqForwardProb hρ rf k =
      ∑ j ∈ Finset.range K, g (j + 1) * eqBackwardProb hρ rf j :=
  Finset.sum_nbij' (· - 1) (· + 1)
    (fun _ hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
    (fun _ hj ↦ Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hj; omega))
    (fun _ hk ↦ by have := Finset.mem_Icc.mp hk; omega) (fun _ _ ↦ by omega)
    fun k hk ↦ by
      have := Finset.mem_Icc.mp hk
      rw [show k = (k - 1) + 1 by omega, eqForwardProb_succ, Nat.add_sub_cancel]

/-- Finite normalization `∑_{k=1}^K eqForwardProb hρ rf k = 1`. -/
theorem sum_eqForwardProb_eq_one {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) :
    ∑ k ∈ Finset.Icc 1 K, eqForwardProb hρ rf k = 1 := by
  have h := sum_Icc_eqForwardProb_mul hρ rf (fun _ ↦ 1)
  simp only [one_mul] at h; rw [h, sum_eqBackwardProb_eq_one hρ rf]

/-- Series normalization `∑'_{k ≥ 0} eqForwardProb hρ rf k = 1`. -/
theorem tsum_eqForwardProb_eq_one {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) :
    ∑' k : ℕ, eqForwardProb hρ rf k = 1 := by
  rw [tsum_eq_sum (s := Finset.Icc 1 K), sum_eqForwardProb_eq_one hρ rf]
  intro k hk; rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
  rcases hk with hk0 | hkK
  · rw [show k = 0 by omega, eqForwardProb_zero]
  · exact eqForwardProb_eq_zero_of_range_lt hρ rf hkK

/-! ### Finite-`x` Distributions and Convergence to Equilibrium -/

private lemma integral_pow_eq_sum_prob {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (f : (ℕ → ℕ) → ℕ) (S : Finset ℕ)
    (hmeas : ∀ j : ℕ, MeasurableSet {X : ℕ → ℕ | f X = j})
    (hae : ∀ᵐ X ∂renewalLaw (firstPosPMF hρ), f X ∈ S) (y : ℂ) :
    ∫ X : ℕ → ℕ, y ^ f X ∂renewalLaw (firstPosPMF hρ) =
      ∑ j ∈ S, ((renewalLaw (firstPosPMF hρ)).real {X : ℕ → ℕ | f X = j} : ℂ) * y ^ j := by
  let μ : Measure (ℕ → ℕ) := renewalLaw (firstPosPMF hρ)
  have hae_sum : ∀ᵐ X ∂μ, y ^ f X =
      ∑ j ∈ S, ({X : ℕ → ℕ | f X = j}).indicator (fun _ ↦ y ^ j) X := by
    filter_upwards [hae] with X hmem
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    rw [Finset.sum_eq_single (f X) (fun _ _ hj ↦ by simp [hj.symm]) (fun h ↦ absurd hmem h)]
    simp
  rw [integral_congr_ae hae_sum, integral_finsetSum _ fun j _ ↦
    Integrable.indicator (integrable_const (y ^ j)) (hmeas j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_indicator (hmeas j), setIntegral_const, Complex.real_smul, Measure.real_def]

/-- Exact finite-`x` distribution of the backward renewal length `B_x` under `firstPosPMF`. -/
theorem prob_backwardLength_firstPosPMF {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) (x k : ℕ) :
    (renewalLaw (firstPosPMF hρ)).real {X : ℕ → ℕ | backwardLength X x = k} =
      if k ≤ x then elemSymmZero rf k * (survivalGreen hρ (x - k) / enhancementFactor hρ ^ 2)
      else 0 := by
  let μ : Measure (ℕ → ℕ) := renewalLaw (firstPosPMF hρ)
  let pB (n j : ℕ) : ℝ := μ.real {X : ℕ → ℕ | backwardLength X n = j}
  let cB (n j : ℕ) : ℝ :=
    if j ≤ n then elemSymmZero rf j * (survivalGreen hρ (n - j) / enhancementFactor hρ ^ 2) else 0
  have hE2_pos : 0 < enhancementFactor hρ ^ 2 :=
    pow_pos (by linarith [one_le_enhancementFactor hρ]) 2
  let C₀ : ℝ := 1 + ∑ j ∈ Finset.range K, |elemSymmZero rf j|
  have hC₀_nn : 0 ≤ C₀ := by positivity
  have hC₀_ge : 1 ≤ C₀ := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hp_bd : ∀ m : ℕ, ∑ j ∈ Finset.range (m + 1), |pB m j| ≤ C₀ * ((m : ℝ) + 1) := fun m ↦
    (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun _ _ ↦ by
      rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one).trans <| by
        simpa [Nat.cast_add] using
          mul_le_mul_of_nonneg_right hC₀_ge (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)
  have hc_bd : ∀ m : ℕ, ∑ j ∈ Finset.range (m + 1), |cB m j| ≤ C₀ * ((m : ℝ) + 1) := fun m ↦ by
    have hsub : ∑ j ∈ Finset.range (m + 1), |elemSymmZero rf j| ≤ C₀ := by
      rcases le_or_gt (m + 1) K with hmK | hmK
      · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmK)
          fun _ _ _ ↦ abs_nonneg _).trans (by dsimp [C₀]; linarith)
      · rw [← Finset.sum_subset (Finset.range_mono hmK.le) fun j _ hj ↦ by
          simp [elemSymmZero_of_range_le rf hρ.one_le_range (by simpa using hj)]]
        dsimp [C₀]; linarith
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans
      (hsub.trans (le_mul_of_one_le_right hC₀_nn (by linarith [Nat.cast_nonneg (α := ℝ) m])))
    dsimp [cB]; split_ifs
    · rw [abs_mul, abs_of_nonneg (div_nonneg (survivalGreen_nonneg hρ _) hE2_pos.le)]
      exact mul_le_of_le_one_right (abs_nonneg _)
        ((div_le_one hE2_pos).mpr (survivalGreen_le hρ _))
    · simp
  have hgen : ∀ y : ℂ, ‖y‖ < 1 → ∃ δ : ℝ, 0 < δ ∧
      ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < δ → ‖z‖ < 1 →
        (∑' m : ℕ, (∑ j ∈ Finset.range (m + 1), (pB m j : ℂ) * y ^ j) * z ^ m) =
          ∑' m : ℕ, (∑ j ∈ Finset.range (m + 1), (cB m j : ℂ) * y ^ j) * z ^ m := fun y hy ↦ by
    refine ⟨1, zero_lt_one, fun z _ _ hz ↦ ?_⟩
    have hP_val : (∑' m : ℕ, (∑ j ∈ Finset.range (m + 1), (pB m j : ℂ) * y ^ j) * z ^ m) =
        backwardLengthGenFun (firstPosPMF hρ) y z := by
      rw [backwardLengthGenFun_def]; refine tsum_congr fun m ↦ ?_
      rw [integral_pow_eq_sum_prob hρ (fun X ↦ backwardLength X m) (Finset.range (m + 1))
        (fun j ↦ (measurable_backwardLength m) (measurableSet_singleton j))
        (ae_of_all _ fun X ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (backwardLength_le X m))) y,
        mul_comm]
    have hyz : ‖y * z‖ < 1 := by
      rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hy.le).trans_lt hz
    have hbg : backwardLengthGenFun (firstPosPMF hρ) y z =
        (∏ a : Fin (K - 1), (1 + (y * z) * rf.roots a)) *
          (survivalGenFun hρ z / (enhancementFactor hρ : ℂ) ^ 2) := by
      rw [backwardLengthGenFun_eq (firstPosPMF_zero hρ) hy.le hz, pmfGenFun_firstPosPMF,
        pmfGenFun_firstPosPMF, firstPosGenFun_eq_prod hρ rf (y * z),
        firstPosGenFun_eq_survivalGenFun hρ hz, sub_sub_cancel, sub_sub_cancel,
        mul_div_mul_left _ _ (sub_ne_zero.mpr fun h ↦ by rw [← h] at hyz; simp at hyz),
        div_div_eq_mul_div, mul_div_assoc]
    have hmul := finset_range_mul_tsum_pow (K := K) (fun j ↦ (elemSymmZero rf j : ℂ) * y ^ j)
      (fun m ↦ ((survivalGreen hρ m / enhancementFactor hρ ^ 2 : ℝ) : ℂ))
      (summable_survivalGreen_div_sq hρ hz)
    have hfac1 : (∑ j ∈ Finset.range K, ((elemSymmZero rf j : ℂ) * y ^ j) * z ^ j) =
        ∏ a : Fin (K - 1), (1 + (y * z) * rf.roots a) := by
      rw [prod_one_add_mul_root_eq_sum_elemSymmZero hρ rf (y * z)]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow]; ring
    rw [hfac1, tsum_survivalGreen_div_sq hρ z, ← hbg] at hmul
    rw [hP_val, ← hmul.tsum_eq]
    refine tsum_congr fun m ↦ congrArg (· * z ^ m) ?_
    have heq_sub : (∑ j ∈ Finset.range (min (m + 1) K), ((elemSymmZero rf j : ℂ) * y ^ j) *
        ((survivalGreen hρ (m - j) / enhancementFactor hρ ^ 2 : ℝ) : ℂ)) =
        ∑ j ∈ Finset.range (min (m + 1) K), (cB m j : ℂ) * y ^ j :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hjm : j ≤ m := by have := Finset.mem_range.mp hj; omega
        dsimp [cB]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hjm h]; push_cast; ring
    rw [heq_sub]
    rcases le_or_gt (m + 1) K with hmK | hmK
    · rw [min_eq_left hmK]
    · rw [min_eq_right hmK.le]
      refine Finset.sum_subset (Finset.range_mono hmK.le) fun j _ hj2 ↦ ?_
      rw [Finset.mem_range, not_lt] at hj2
      dsimp [cB]; simp [elemSymmZero_of_range_le rf hρ.one_le_range hj2]
  by_cases hkx : k ≤ x
  · exact coeff_eq_of_doubleGenFun_eq (fun n ↦ Finset.range (n + 1)) pB cB C₀ hC₀_nn hp_bd
      hc_bd hgen x k (Finset.mem_range.mpr (by omega))
  · push Not at hkx
    have hempty : {X : ℕ → ℕ | backwardLength X x = k} = ∅ := by
      ext X; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro heq; linarith [backwardLength_le X x]
    rw [Measure.real_def, hempty, measure_empty, ENNReal.toReal_zero,
      ite_eq_right_iff.mpr (by omega)]

/-- Pointwise convergence of the finite-`x` backward length distribution to equilibrium. -/
theorem tendsto_prob_backwardLength_firstPosPMF {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) (k : ℕ) :
    Tendsto (fun x : ℕ ↦
        (renewalLaw (firstPosPMF hρ)).real {X : ℕ → ℕ | backwardLength X x = k})
      atTop (nhds (eqBackwardProb hρ rf k)) := by
  have hshift : Tendsto (fun x : ℕ ↦ x - k) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b + k, fun _ hx ↦ by omega⟩
  have hlim := (((survivalGreen_tendsto hρ).comp hshift).div_const
    (enhancementFactor hρ ^ 2)).const_mul (elemSymmZero rf k)
  have hE_ne : enhancementFactor hρ ≠ 0 := by linarith [one_le_enhancementFactor hρ]
  rw [show elemSymmZero rf k *
      (enhancementFactor hρ / Real.sqrt (diffusionCoeff K ρ) / enhancementFactor hρ ^ 2) =
      eqBackwardProb hρ rf k by rw [eqBackwardProb_def]; field_simp [hE_ne]] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop k] with x hx
  dsimp only [Function.comp_apply]
  rw [prob_backwardLength_firstPosPMF hρ rf x k, ite_eq_left_iff.mpr (by omega)]

private lemma ae_forwardLength_mem_Icc {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (x : ℕ) :
    ∀ᵐ X ∂renewalLaw (firstPosPMF hρ), forwardLength X x ∈ Finset.Icc 1 K := by
  have hstep : ∀ n : ℕ, ∀ᵐ X ∂renewalLaw (firstPosPMF hρ), X (n + 1) - X n ≤ K := fun n ↦ by
    rw [ae_iff]
    have hset : {X : ℕ → ℕ | ¬ X (n + 1) - X n ≤ K} =
        (fun X : ℕ → ℕ ↦ (X n, X (n + 1))) ⁻¹' {ab : ℕ × ℕ | K < ab.2 - ab.1} := by
      ext X; simp only [Set.mem_ofPred_eq, Set.mem_preimage, not_le]
    have hmeas : MeasurableSet {ab : ℕ × ℕ | K < ab.2 - ab.1} :=
      measurableSet_lt measurable_const (measurable_snd.sub measurable_fst)
    rw [hset, ← Measure.map_apply
        ((measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1))) hmeas,
      renewalLaw_def, TauCeti.Probability.markovChainLaw_map_pair_succ,
      Measure.compProd_apply hmeas]
    have hzero : ∀ a : ℕ,
        (firstPosPMF hρ).toMeasure.additiveWalk a
          (Prod.mk a ⁻¹' {ab : ℕ × ℕ | K < ab.2 - ab.1}) = 0 := fun a ↦ by
      rw [Measure.additiveWalk_apply' _ _ (measurable_prodMk_left hmeas)]
      have hpre : (fun b : ℕ ↦ a + b) ⁻¹' (Prod.mk a ⁻¹' {ab : ℕ × ℕ | K < ab.2 - ab.1}) =
          {b : ℕ | K < b} := by ext b; simp only [Set.mem_preimage, Set.mem_ofPred_eq]; omega
      rw [hpre, PMF.toMeasure_apply_eq_tsum, tsum_eq_zero_iff]
      intro b; by_cases hb : K < b <;>
        simp [hb, firstPosPMF_apply, firstPosProb_eq_zero_of_range_lt hρ]
    simp_rw [hzero]; simp
  filter_upwards [ae_zero_and_strictMono_renewalLaw (firstPosPMF_zero hρ), ae_all_iff.mpr hstep]
    with X ⟨h0, hm⟩ hbd
  rw [Finset.mem_Icc]; refine ⟨forwardLength_pos h0 hm x, ?_⟩
  have hspec := renewalCount_spec h0 hm x
  have hle := hbd (renewalCount X x)
  rw [forwardLength_def]; omega

/-- Exact finite-`x` distribution of the forward renewal length `E_x` under `firstPosPMF`. -/
theorem prob_forwardLength_firstPosPMF {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (x k : ℕ) :
    (renewalLaw (firstPosPMF hρ)).real {X : ℕ → ℕ | forwardLength X x = k} =
      if k = 0 then 0
      else ∑ r ∈ Finset.range (min (x + 1) K),
        firstPosProb hρ (r + k) * (survivalGreen hρ (x - r) / enhancementFactor hρ ^ 2) := by
  let μ : Measure (ℕ → ℕ) := renewalLaw (firstPosPMF hρ)
  let pE (n j : ℕ) : ℝ := μ.real {X : ℕ → ℕ | forwardLength X n = j}
  let cE (n j : ℕ) : ℝ :=
    ∑ r ∈ Finset.range (min (n + 1) K),
      firstPosProb hρ (r + j) * (survivalGreen hρ (n - r) / enhancementFactor hρ ^ 2)
  have hpE_out : ∀ n j : ℕ, j ∉ Finset.Icc 1 K → pE n j = 0 := fun n j hj ↦ by
    have hsub : {X : ℕ → ℕ | forwardLength X n = j} ⊆
        {X : ℕ → ℕ | ¬ forwardLength X n ∈ Finset.Icc 1 K} := fun X hX hmem ↦ hj (hX ▸ hmem)
    rw [show pE n j = μ.real _ from rfl, Measure.real_def,
      measure_mono_null hsub (ae_iff.mp (ae_forwardLength_mem_Icc hρ n)), ENNReal.toReal_zero]
  have hE2_pos : 0 < enhancementFactor hρ ^ 2 :=
    pow_pos (by linarith [one_le_enhancementFactor hρ]) 2
  let C₀ : ℝ := (K : ℝ) * K + K
  have hC₀_nn : 0 ≤ C₀ := by positivity
  have hm1 : ∀ m : ℕ, 1 ≤ (m : ℝ) + 1 := fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hp_bd : ∀ m : ℕ, ∑ j ∈ Finset.Icc 1 K, |pE m j| ≤ C₀ * ((m : ℝ) + 1) := fun m ↦
    (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun _ _ ↦ by
      rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one).trans <| by
        simpa using (le_add_of_nonneg_left (by positivity) : (K : ℝ) ≤ C₀).trans
          (le_mul_of_one_le_right hC₀_nn (hm1 m))
  have hc_bd : ∀ m : ℕ, ∑ j ∈ Finset.Icc 1 K, |cE m j| ≤ C₀ * ((m : ℝ) + 1) := fun m ↦
    ((Finset.sum_le_sum (g := fun _ ↦ (K : ℝ)) fun j _ ↦ by
      rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (firstPosProb_nonneg hρ _)
        (div_nonneg (survivalGreen_nonneg hρ _) hE2_pos.le))]
      exact (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun _ _ ↦ le_trans
        (mul_le_of_le_one_left (div_nonneg (survivalGreen_nonneg hρ _) hE2_pos.le)
          (firstPosProb_le_one hρ _))
        ((div_le_one hE2_pos).mpr (survivalGreen_le hρ _))).trans (by simp)).trans
      (le_of_eq (by simp [nsmul_eq_mul]))).trans <|
      (le_add_of_nonneg_right (Nat.cast_nonneg K) : (K : ℝ) * K ≤ C₀).trans
        (le_mul_of_one_le_right hC₀_nn (hm1 m))
  have hgen : ∀ y : ℂ, ‖y‖ < 1 → ∃ δ : ℝ, 0 < δ ∧
      ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < δ → ‖z‖ < 1 →
        (∑' m : ℕ, (∑ j ∈ Finset.Icc 1 K, (pE m j : ℂ) * y ^ j) * z ^ m) =
          ∑' m : ℕ, (∑ j ∈ Finset.Icc 1 K, (cE m j : ℂ) * y ^ j) * z ^ m := fun y hy ↦ by
    let δ : ℝ := if y = 0 then 1 else min 1 ‖y‖
    have hδ : 0 < δ := by
      dsimp [δ]; split_ifs with hy0
      · exact zero_lt_one
      · exact lt_min zero_lt_one (norm_pos_iff.mpr hy0)
    refine ⟨δ, hδ, fun z hz0 hzδ hz ↦ ?_⟩
    have hzy : z ≠ y := by
      dsimp [δ] at hzδ; split_ifs at hzδ with hy0
      · subst hy0; exact norm_pos_iff.mp hz0
      · intro heq; linarith [congrArg norm heq, lt_of_lt_of_le hzδ (min_le_right _ _)]
    have hP_val : (∑' m : ℕ, (∑ j ∈ Finset.Icc 1 K, (pE m j : ℂ) * y ^ j) * z ^ m) =
        forwardLengthGenFun (firstPosPMF hρ) y z := by
      rw [forwardLengthGenFun_def]; refine tsum_congr fun m ↦ ?_
      rw [integral_pow_eq_sum_prob hρ (fun X ↦ forwardLength X m) (Finset.Icc 1 K)
        (fun j ↦ (measurable_forwardLength m) (measurableSet_singleton j))
        (ae_forwardLength_mem_Icc hρ m) y, mul_comm]
    have hzy0 : z - y ≠ 0 := sub_ne_zero.mpr hzy
    have hnum_expand : y * (firstPosGenFun hρ z - firstPosGenFun hρ y) / (z - y) =
        ∑ r ∈ Finset.range K,
          (∑ j ∈ Finset.Icc 1 K, (firstPosProb hρ (r + j) : ℂ) * y ^ j) * z ^ r := by
      rw [firstPosGenFun_eq_sum_Icc hρ z, firstPosGenFun_eq_sum_Icc hρ y,
        ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
      have hterm_id : ∀ m ∈ Finset.Icc 1 K,
          y * ((firstPosProb hρ m : ℂ) * z ^ m - (firstPosProb hρ m : ℂ) * y ^ m) / (z - y) =
            ∑ r ∈ Finset.range m, (firstPosProb hρ m : ℂ) * z ^ r * y ^ (m - r) :=
        fun m hm ↦ by
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have hpow_shift : ∑ r ∈ Finset.range m, (firstPosProb hρ m : ℂ) * z ^ r * y ^ (m - r) =
              (firstPosProb hρ m : ℂ) * y * ∑ r ∈ Finset.range m, z ^ r * y ^ (m - 1 - r) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
            have hr' : r < m := Finset.mem_range.mp hr
            rw [show m - r = (m - 1 - r) + 1 by omega, pow_succ']; ring
          rw [hpow_shift, (by rw [eq_div_iff hzy0]; exact geom_sum₂_mul z y m :
            ∑ r ∈ Finset.range m, z ^ r * y ^ (m - 1 - r) = (z ^ m - y ^ m) / (z - y))]; ring
      rw [Finset.sum_congr rfl hterm_id, Finset.sum_sigma']
      have htrunc : ∀ r ∈ Finset.range K,
          (∑ j ∈ Finset.Icc 1 K, (firstPosProb hρ (r + j) : ℂ) * y ^ j) * z ^ r =
            ∑ j ∈ Finset.Icc 1 (K - r), (firstPosProb hρ (r + j) : ℂ) * y ^ j * z ^ r :=
        fun r _ ↦ by
          rw [Finset.sum_mul]
          refine (Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.sub_le K r))
            fun j hj1 hj2 ↦ ?_).symm
          rw [Finset.mem_Icc] at hj1 hj2
          simp [firstPosProb_eq_zero_of_range_lt hρ (by omega : K < r + j)]
      rw [Finset.sum_congr rfl htrunc, Finset.sum_sigma']
      refine Finset.sum_nbij'
        (fun p : Σ _ : ℕ, ℕ ↦ (⟨p.2, p.1 - p.2⟩ : Σ _ : ℕ, ℕ))
        (fun q : Σ _ : ℕ, ℕ ↦ (⟨q.1 + q.2, q.1⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_ ?_ <;>
        simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range]
      · intro p hp; omega
      · intro q hq; omega
      · intro p hp; exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
      · intro q hq; exact Sigma.ext rfl (heq_of_eq (by dsimp; omega))
      · intro p hp; rw [show p.2 + (p.1 - p.2) = p.1 by omega]; ring
    have hfg : forwardLengthGenFun (firstPosPMF hρ) y z =
        (∑ r ∈ Finset.range K,
          (∑ j ∈ Finset.Icc 1 K, (firstPosProb hρ (r + j) : ℂ) * y ^ j) * z ^ r) *
          (survivalGenFun hρ z / (enhancementFactor hρ : ℂ) ^ 2) := by
      rw [forwardLengthGenFun_eq (firstPosPMF_zero hρ) hy hz hzy, pmfGenFun_firstPosPMF,
        pmfGenFun_firstPosPMF, div_mul_eq_div_div, ← hnum_expand,
        firstPosGenFun_eq_survivalGenFun hρ hz, sub_sub_cancel, div_div_eq_mul_div, mul_div_assoc]
    have hmul := finset_range_mul_tsum_pow (K := K)
      (fun r ↦ ∑ j ∈ Finset.Icc 1 K, (firstPosProb hρ (r + j) : ℂ) * y ^ j)
      (fun m ↦ ((survivalGreen hρ m / enhancementFactor hρ ^ 2 : ℝ) : ℂ))
      (summable_survivalGreen_div_sq hρ hz)
    rw [tsum_survivalGreen_div_sq hρ z, ← hfg] at hmul
    rw [hP_val, ← hmul.tsum_eq]
    refine tsum_congr fun m ↦ congrArg (· * z ^ m) ?_
    symm; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [cE]; push_cast; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ ↦ by ring
  by_cases hk0 : k = 0
  · subst hk0; change pE x 0 = _; rw [hpE_out x 0 (by simp)]; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk0)]
    by_cases hkK : k ≤ K
    · exact coeff_eq_of_doubleGenFun_eq (fun _ ↦ Finset.Icc 1 K) pE cE C₀ hC₀_nn hp_bd hc_bd
        hgen x k (Finset.mem_Icc.mpr ⟨by omega, hkK⟩)
    · push Not at hkK
      change pE x k = _
      rw [hpE_out x k (by rw [Finset.mem_Icc]; omega)]
      exact (Finset.sum_eq_zero fun r _ ↦ by
        rw [firstPosProb_eq_zero_of_range_lt hρ (by omega), zero_mul]).symm

/-- Pointwise convergence of the finite-`x` forward length distribution to equilibrium. -/
theorem tendsto_prob_forwardLength_firstPosPMF {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) (k : ℕ) :
    Tendsto (fun x : ℕ ↦
        (renewalLaw (firstPosPMF hρ)).real {X : ℕ → ℕ | forwardLength X x = k})
      atTop (nhds (eqForwardProb hρ rf k)) := by
  cases k with
  | zero =>
    rw [eqForwardProb_zero]
    exact tendsto_const_nhds.congr fun x ↦ by simp [prob_forwardLength_firstPosPMF hρ x 0]
  | succ m =>
    have hsum_tele :
        (∑ r ∈ Finset.range K, firstPosProb hρ (r + (m + 1))) = elemSymmZero rf m := by
      have hterm : ∀ r ∈ Finset.range K, firstPosProb hρ (r + (m + 1)) =
          elemSymmZero rf (m + r) - elemSymmZero rf (m + (r + 1)) := fun r _ ↦ by
        rw [firstPosProb_eq_elemSymmZero_sub hρ rf (by omega : 1 ≤ r + (m + 1))]
        congr 2 <;> omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub' (fun r ↦ elemSymmZero rf (m + r)) K,
        add_zero, elemSymmZero_of_range_le rf hρ.one_le_range (by omega : K ≤ m + K), sub_zero]
    have hshift : ∀ r : ℕ, Tendsto (fun x : ℕ ↦ x - r) atTop atTop := fun r ↦
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b + r, fun _ hx ↦ by omega⟩
    have hsum_lim := tendsto_finsetSum (Finset.range K) fun r _ ↦
      (((survivalGreen_tendsto hρ).comp (hshift r)).div_const
        (enhancementFactor hρ ^ 2)).const_mul (firstPosProb hρ (r + (m + 1)))
    have hE_ne : enhancementFactor hρ ≠ 0 := by linarith [one_le_enhancementFactor hρ]
    rw [show (∑ r ∈ Finset.range K, firstPosProb hρ (r + (m + 1)) *
        ((enhancementFactor hρ / Real.sqrt (diffusionCoeff K ρ)) / enhancementFactor hρ ^ 2)) =
        eqForwardProb hρ rf (m + 1) by
      rw [← Finset.sum_mul, hsum_tele, eqForwardProb_succ, eqBackwardProb_def]
      field_simp [hE_ne]] at hsum_lim
    refine hsum_lim.congr' ?_
    filter_upwards [eventually_ge_atTop K] with x hx
    dsimp only [Function.comp_apply]
    rw [prob_forwardLength_firstPosPMF hρ x (m + 1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)), min_eq_right (by omega)]

/-! ### Equilibrium Generating Functions and Moments -/

/-- Product generating function `∑'_{k ≥ 0} ℙ(B = k) z^k = ∏_a ((1 + z z_a) / (1 + z_a))`
of the equilibrium backward renewal length. -/
theorem tsum_eqBackwardProb_mul_pow {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) (z : ℂ) :
    ∑' k : ℕ, (eqBackwardProb hρ rf k : ℂ) * z ^ k =
      ∏ a : Fin (K - 1), ((1 + z * rf.roots a) / (1 + rf.roots a)) := by
  rw [tsum_eq_sum (s := Finset.range K)]
  · simp_rw [eqBackwardProb_def, Complex.ofReal_div, div_mul_eq_mul_div, ← Finset.sum_div,
      Complex.ofReal_mul]
    rw [← prod_one_add_mul_root_eq_sum_elemSymmZero hρ rf z, ← prod_one_add_roots_eq_real hρ rf,
      Finset.prod_div_distrib]
  · intro k hk; rw [Finset.mem_range, not_lt] at hk
    rw [eqBackwardProb_eq_zero_of_range_le hρ rf hk, Complex.ofReal_zero, zero_mul]

/-- Exponential factorial cumulant expansion around `z = 1` of the equilibrium backward length
probability generating function. -/
theorem tsum_eqBackwardProb_mul_pow_eq_exp_factorialCumulant {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) {z : ℂ}
    (hz : ∀ a : Fin (K - 1), ‖(z - 1) * (rf.roots a / (1 + rf.roots a))‖ < 1) :
    ∑' k : ℕ, (eqBackwardProb hρ rf k : ℂ) * z ^ k =
      Complex.exp (∑' m : ℕ,
        (factorialCumulant rf (m + 1) / ((m + 1).factorial : ℝ) : ℂ) * (z - 1) ^ (m + 1)) := by
  by_cases hz1 : z = 1
  · subst hz1
    simp only [sub_self, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
      zero_pow, mul_zero, tsum_zero, Complex.exp_zero, tsum_eqBackwardProb_mul_pow hρ rf 1]
    exact Finset.prod_eq_one fun a _ ↦ by rw [one_mul, div_self (rf.one_add_ne_zero a)]
  · have h1 := firstPosGenFun_eq_prod hρ rf z
    have h2 := firstPosGenFun_eq_exp_factorialCumulant hρ rf hz
    rw [h1, ← prod_one_add_roots_eq_real hρ rf] at h2
    have hexp : (∏ a : Fin (K - 1), (1 + z * rf.roots a)) /
          (∏ a : Fin (K - 1), (1 + rf.roots a)) =
        Complex.exp (∑' m : ℕ,
          (factorialCumulant rf (m + 1) / ((m + 1).factorial : ℝ) : ℂ) * (z - 1) ^ (m + 1)) := by
      rw [div_eq_iff (Finset.prod_ne_zero_iff.mpr fun a _ ↦ rf.one_add_ne_zero a)]
      exact mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm hz1)) (by linear_combination -h2)
    rw [tsum_eqBackwardProb_mul_pow hρ rf z, Finset.prod_div_distrib, hexp]

/-- Closed-form identification of `eqBackwardGenFun (firstPosPMF hρ) z` for `z ≠ 1`. -/
theorem eqBackwardGenFun_firstPosPMF {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) {z : ℂ} (hz : z ≠ 1) :
    eqBackwardGenFun (firstPosPMF hρ) z =
      ∏ a : Fin (K - 1), ((1 + z * rf.roots a) / (1 + rf.roots a)) := by
  have hm1 : (∑' k : ℕ, (k : ℝ) * (firstPosPMF hρ k).toReal) = firstPosMoment hρ 1 := by
    simpa only [pow_one] using tsum_firstPosPMF_mul_eq_firstPosMoment hρ 1
  rw [eqBackwardGenFun_def, pmfGenFun_firstPosPMF, firstPosGenFun_eq_prod hρ rf z,
    hm1, firstPosMoment_one hρ, Complex.ofReal_mul,
    show 1 - (1 - (1 - z) * ∏ a : Fin (K - 1), (1 + z * rf.roots a)) =
      (1 - z) * ∏ a : Fin (K - 1), (1 + z * rf.roots a) by ring,
    mul_div_mul_left _ _ (sub_ne_zero.mpr (Ne.symm hz)), ← prod_one_add_roots_eq_real hρ rf,
    Finset.prod_div_distrib]

/-- Closed-form identification of `eqForwardGenFun (firstPosPMF hρ) z` for `z ≠ 1`. -/
theorem eqForwardGenFun_firstPosPMF {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) {z : ℂ} (hz : z ≠ 1) :
    eqForwardGenFun (firstPosPMF hρ) z =
      z * ∏ a : Fin (K - 1), ((1 + z * rf.roots a) / (1 + rf.roots a)) := by
  rw [eqForwardGenFun_eq_mul_eqBackwardGenFun, eqBackwardGenFun_firstPosPMF hρ rf hz]

private lemma sum_Icc_firstPosProb_mul_div {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ)
    (f : ℕ → ℝ) (hf0 : f 0 = 0) :
    (∑ k ∈ Finset.Icc 1 K, f k * firstPosProb hρ k) /
        (enhancementFactor hρ * Real.sqrt (diffusionCoeff K ρ)) =
      ∑ k ∈ Finset.range K, (f (k + 1) - f k) * eqBackwardProb hρ rf k := by
  have hsplit : ∑ k ∈ Finset.Icc 1 K, f k * firstPosProb hρ k =
      (∑ k ∈ Finset.Icc 1 K, f k * elemSymmZero rf (k - 1)) -
        ∑ k ∈ Finset.Icc 1 K, f k * elemSymmZero rf k := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [firstPosProb_eq_elemSymmZero_sub hρ rf (Finset.mem_Icc.mp hk).1]; ring
  have h1 : (∑ k ∈ Finset.Icc 1 K, f k * elemSymmZero rf (k - 1)) =
      ∑ j ∈ Finset.range K, f (j + 1) * elemSymmZero rf j :=
    Finset.sum_nbij' (fun k ↦ k - 1) (fun j ↦ j + 1)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
      (fun j hj ↦ by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk; omega) (fun _ _ ↦ by omega)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [show (k - 1) + 1 = k by omega])
  have h2 : (∑ k ∈ Finset.Icc 1 K, f k * elemSymmZero rf k) =
      ∑ k ∈ Finset.range K, f k * elemSymmZero rf k := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_succ_top hρ.one_le_range,
      elemSymmZero_of_range_le rf hρ.one_le_range le_rfl, mul_zero, add_zero,
      Finset.sum_range_eq_add_Ico _ hρ.range_pos, hf0, zero_mul, zero_add]
  rw [hsplit, h1, h2, ← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← sub_mul, eqBackwardProb_def, mul_div_assoc]

/-- First moment `⟨B⟩ = c_1` of the equilibrium backward length. -/
theorem eqBackwardMoment_one {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) :
    ∑ k ∈ Finset.range K, (k : ℝ) * eqBackwardProb hρ rf k = factorialCumulant rf 1 := by
  have hid := sum_Icc_firstPosProb_mul_div hρ rf (fun k : ℕ ↦ (k : ℝ) ^ 2) (by simp)
  rw [← firstPosMoment_def, firstPosMoment_two hρ rf, mul_div_cancel_left₀ _ (ed_ne_zero hρ),
    show (∑ k ∈ Finset.range K, (((k + 1 : ℕ) : ℝ) ^ 2 - (k : ℝ) ^ 2) *
      eqBackwardProb hρ rf k) = 2 * (∑ k ∈ Finset.range K, (k : ℝ) * eqBackwardProb hρ rf k) +
      ∑ k ∈ Finset.range K, eqBackwardProb hρ rf k by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring,
    sum_eqBackwardProb_eq_one hρ rf] at hid
  linarith

/-- Second moment `⟨B^2⟩ = c_2 + c_1^2 + c_1` of the equilibrium backward length. -/
theorem eqBackwardMoment_two {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) :
    ∑ k ∈ Finset.range K, (k : ℝ) ^ 2 * eqBackwardProb hρ rf k =
      factorialCumulant rf 2 + factorialCumulant rf 1 ^ 2 + factorialCumulant rf 1 := by
  have hid := sum_Icc_firstPosProb_mul_div hρ rf (fun k : ℕ ↦ (k : ℝ) ^ 3) (by simp)
  rw [← firstPosMoment_def, firstPosMoment_three hρ rf, mul_div_cancel_left₀ _ (ed_ne_zero hρ),
    show (∑ k ∈ Finset.range K, (((k + 1 : ℕ) : ℝ) ^ 3 - (k : ℝ) ^ 3) *
      eqBackwardProb hρ rf k) =
      3 * (∑ k ∈ Finset.range K, (k : ℝ) ^ 2 * eqBackwardProb hρ rf k) +
        3 * (∑ k ∈ Finset.range K, (k : ℝ) * eqBackwardProb hρ rf k) +
        ∑ k ∈ Finset.range K, eqBackwardProb hρ rf k by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring,
    eqBackwardMoment_one hρ rf, sum_eqBackwardProb_eq_one hρ rf] at hid
  linarith

/-- First moment `⟨E⟩ = c_1 + 1` of the equilibrium forward length. -/
theorem eqForwardMoment_one {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) :
    ∑ k ∈ Finset.Icc 1 K, (k : ℝ) * eqForwardProb hρ rf k = factorialCumulant rf 1 + 1 := by
  rw [sum_Icc_eqForwardProb_mul hρ rf (fun k : ℕ ↦ (k : ℝ)),
    show ∑ j ∈ Finset.range K, ((j + 1 : ℕ) : ℝ) * eqBackwardProb hρ rf j =
      (∑ j ∈ Finset.range K, (j : ℝ) * eqBackwardProb hρ rf j) +
      ∑ j ∈ Finset.range K, eqBackwardProb hρ rf j by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring,
    eqBackwardMoment_one hρ rf, sum_eqBackwardProb_eq_one hρ rf]

/-- Second moment `⟨E^2⟩ = c_2 + c_1^2 + 3 c_1 + 1` of the equilibrium forward length. -/
theorem eqForwardMoment_two {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) :
    ∑ k ∈ Finset.Icc 1 K, (k : ℝ) ^ 2 * eqForwardProb hρ rf k =
      factorialCumulant rf 2 + factorialCumulant rf 1 ^ 2 + 3 * factorialCumulant rf 1 + 1 := by
  rw [sum_Icc_eqForwardProb_mul hρ rf (fun k : ℕ ↦ (k : ℝ) ^ 2),
    show ∑ j ∈ Finset.range K, ((j + 1 : ℕ) : ℝ) ^ 2 * eqBackwardProb hρ rf j =
      (∑ j ∈ Finset.range K, (j : ℝ) ^ 2 * eqBackwardProb hρ rf j) +
        2 * (∑ j ∈ Finset.range K, (j : ℝ) * eqBackwardProb hρ rf j) +
        ∑ j ∈ Finset.range K, eqBackwardProb hρ rf j by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring,
    eqBackwardMoment_two hρ rf, eqBackwardMoment_one hρ rf, sum_eqBackwardProb_eq_one hρ rf]
  ring

end

end Papers.arxiv_2510_17329
