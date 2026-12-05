module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinling Wang, Xiaoyu Shen, Fang Fang, "A
   Note on the Conditions for COS Convergence", arXiv:2512.02745 (v1),
   https://arxiv.org/abs/2512.02745. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2512_02745.CosMethod1D

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# One-Dimensional Tail-Block Partition and Parseval Bounds for COS

This module formalizes the positive and negative tail-block decomposition, Riemann zeta series
identities, power-convexity inequalities, weighted Cauchy-Schwarz bounds, and blockwise Parseval
estimates underlying Proposition 1 in Section 3 of Wang, Shen, and Fang (`arXiv:2512.02745v1`).

## Main declarations

* `cosPosTailIntegral`, `cosNegTailIntegral`, `cosTailBlock`: positive and negative tail cosine
  integrals $I_k^+(L)$, $I_k^-(L)$ and block intervals $I_j = [(2j - 1)L, (2j + 1)L]$.
* `memLp_abs_rpow_half_mul_iff_integrable`: equivalence between
  $|x|^{p/2} f(x) \in L^2(\mathbb{R})$ and $\int_{\mathbb{R}} |x|^p f(x)^2\,dx < \infty$.
* `re_riemannZeta_eq_tsum_inv_rpow`, `re_riemannZeta_pos`: real-series representation and
  positivity of $\zeta(p) = (\mathrm{riemannZeta}\;p).\mathrm{re}$ for $p > 1$.
* `rpow_add_le_two_rpow_sub_one_mul`, `nat_rpow_le_half_div_rpow_add_one`: convexity inequality
  $(a + b)^p \le 2^{p - 1}(a^p + b^p)$ and the block-index bound
  $j^p \le 2^{-p}(x/L + 1)^p \le \frac{1}{2}((x/L)^p + 1)$ on $I_j$.
* `hasSum_cosTailBlock_integral`, `cosPosTailIntegral_sq_le_zeta_mul_tsum`,
  `tsum_cosPosTailIntegral_sq_le_two_mul_zeta_blocks`: block decomposition, weighted
  Cauchy-Schwarz, and blockwise Parseval sum over modes $k \ge 0$.
* `tsum_cosPosTailIntegral_sq_le`, `tsum_cosNegTailIntegral_sq_le`: positive and negative tail
  series bounds in terms of $\zeta(p)$ and tail moments.

## Source correspondence

* `main.tex` (`arXiv:2512.02745v1`, Section 3):
  * Proposition 1 (`\label{prop:moment}`, lines 141–196):
    * Parenthetical moment equivalence (line 142): `memLp_abs_rpow_half_mul_iff_integrable`.
    * Tail integrals and block partition (lines 161–172): `cosPosTailIntegral`,
      `cosNegTailIntegral`, `cosTailBlock`, `hasSum_cosTailBlock_integral`.
    * Weighted Cauchy-Schwarz and blockwise Parseval (lines 173–182):
      `cosPosTailIntegral_sq_le_zeta_mul_tsum`,
      `tsum_cosPosTailIntegral_sq_le_two_mul_zeta_blocks`.
    * Convexity and block weight bound `\label{eq:jx-bound}` (lines 183–191):
      `rpow_add_le_two_rpow_sub_one_mul`, `nat_rpow_le_half_div_rpow_add_one`.
    * Positive and negative tail bounds (lines 192–196):
      `tsum_cosPosTailIntegral_sq_le`, `tsum_cosNegTailIntegral_sq_le`.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2512_02745

section TailDefinitions

/-- Positive tail cosine integral
$I_k^+(L) = \int_L^\infty f(x) \cos\left(\frac{k\pi(x + L)}{2L}\right)\,dx$. -/
def cosPosTailIntegral (f : ℝ → ℝ) (L : ℝ) (k : ℕ) : ℝ :=
  ∫ x in Ici L, f x * Real.cos ((k : ℝ) * Real.pi * (x + L) / (2 * L))

/-- Unfolding lemma for `cosPosTailIntegral`. -/
lemma cosPosTailIntegral_def (f : ℝ → ℝ) (L : ℝ) (k : ℕ) :
    cosPosTailIntegral f L k =
      ∫ x in Ici L, f x * Real.cos ((k : ℝ) * Real.pi * (x + L) / (2 * L)) :=
  (rfl)

/-- Negative tail cosine integral
$I_k^-(L) = \int_{-\infty}^{-L} f(x) \cos\left(\frac{k\pi(x + L)}{2L}\right)\,dx$. -/
def cosNegTailIntegral (f : ℝ → ℝ) (L : ℝ) (k : ℕ) : ℝ :=
  ∫ x in Iio (-L), f x * Real.cos ((k : ℝ) * Real.pi * (x + L) / (2 * L))

/-- Unfolding lemma for `cosNegTailIntegral`. -/
lemma cosNegTailIntegral_def (f : ℝ → ℝ) (L : ℝ) (k : ℕ) :
    cosNegTailIntegral f L k =
      ∫ x in Iio (-L), f x * Real.cos ((k : ℝ) * Real.pi * (x + L) / (2 * L)) :=
  (rfl)

/-- Closed block interval $I_j = [(2j - 1)L, (2j + 1)L]$ of length $2L$ used to partition the
positive tail $[L, \infty)$ for $j \ge 1$. -/
def cosTailBlock (L : ℝ) (j : ℕ) : Set ℝ :=
  Icc ((2 * (j : ℝ) - 1) * L) ((2 * (j : ℝ) + 1) * L)

/-- Unfolding lemma for `cosTailBlock`. -/
lemma cosTailBlock_def (L : ℝ) (j : ℕ) :
    cosTailBlock L j = Icc ((2 * (j : ℝ) - 1) * L) ((2 * (j : ℝ) + 1) * L) :=
  (rfl)

end TailDefinitions

section ZetaAndConvexity

/-- Equivalence between $|x|^{p/2} f(x) \in L^2(\mathbb{R})$ and integrability of
$|x|^p f(x)^2$ on $\mathbb{R}$ for $p \ge 0$ and a.e.-strongly measurable $f$. -/
theorem memLp_abs_rpow_half_mul_iff_integrable {f : ℝ → ℝ} {p : ℝ} (hp : 0 ≤ p)
    (hf : AEStronglyMeasurable f volume) :
    MemLp (fun x : ℝ ↦ |x| ^ (p / 2) * f x) 2 volume ↔
      Integrable (fun x : ℝ ↦ |x| ^ p * f x ^ 2) volume := by
  have hmeas_pow : Measurable fun x : ℝ ↦ |x| ^ (p / 2) :=
    (continuous_abs.rpow_const fun _ ↦ Or.inr (div_nonneg hp zero_le_two)).measurable
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ |x| ^ (p / 2) * f x) volume :=
    hmeas_pow.aestronglyMeasurable.mul hf
  rw [memLp_two_iff_integrable_sq hmeas]
  refine integrable_congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [mul_pow, ← Real.rpow_natCast (|x| ^ (p / 2)) 2, ← Real.rpow_mul (abs_nonneg x)]
  have hp2 : p / 2 * ((2 : ℕ) : ℝ) = p := by norm_num
  rw [hp2]

/-- Series representation of the real Riemann zeta value
$\zeta(p) = \sum_{n=0}^\infty (n + 1)^{-p}$ for $p > 1$. -/
theorem re_riemannZeta_eq_tsum_inv_rpow {p : ℝ} (hp : 1 < p) :
    (riemannZeta (p : ℂ)).re = ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ p)⁻¹ := by
  have hs : 1 < (p : ℂ).re := by simp [hp]
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  have hterm : ∀ n : ℕ,
      (1 / (n + 1 : ℂ) ^ (p : ℂ)) = (((((n + 1 : ℕ) : ℝ) ^ p)⁻¹ : ℝ) : ℂ) := by
    intro n
    have hn_cast : (n + 1 : ℂ) = (((n + 1 : ℕ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hn_cast, ← Complex.ofReal_cpow (Nat.cast_nonneg (n + 1)) p]
    push_cast
    rw [one_div]
  simp_rw [hterm, ← Complex.ofReal_tsum, Complex.ofReal_re]

private lemma summable_inv_nat_add_one_rpow {p : ℝ} (hp : 1 < p) :
    Summable fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ p)⁻¹ := by
  have h1 : Summable fun n : ℕ ↦ 1 / (n : ℝ) ^ p := Real.summable_one_div_nat_rpow.mpr hp
  have h2 : Summable fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) ^ p) := (summable_nat_add_iff 1).mpr h1
  simpa [one_div] using h2

/-- Strict positivity of $\zeta(p) = (\mathrm{riemannZeta}\;p).\mathrm{re}$ for $p > 1$. -/
theorem re_riemannZeta_pos {p : ℝ} (hp : 1 < p) : 0 < (riemannZeta (p : ℂ)).re := by
  rw [re_riemannZeta_eq_tsum_inv_rpow hp]
  have hsum := summable_inv_nat_add_one_rpow hp
  have h0 : 0 < (((0 + 1 : ℕ) : ℝ) ^ p)⁻¹ := by simp
  exact lt_of_lt_of_le h0 (hsum.le_tsum 0 fun k _ ↦ inv_nonneg.mpr (by positivity))

/-- Nonnegativity of $\zeta(p) = (\mathrm{riemannZeta}\;p).\mathrm{re}$ for $p > 1$. -/
lemma re_riemannZeta_nonneg {p : ℝ} (hp : 1 < p) : 0 ≤ (riemannZeta (p : ℂ)).re :=
  (re_riemannZeta_pos hp).le

/-- Power convexity inequality $(a + b)^p \le 2^{p - 1}(a^p + b^p)$ for $a, b \ge 0$ and
$p \ge 1$. -/
theorem rpow_add_le_two_rpow_sub_one_mul {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    (a + b) ^ p ≤ (2 : ℝ) ^ (p - 1) * (a ^ p + b ^ p) := by
  let a' : ℝ≥0 := ⟨a, ha⟩
  let b' : ℝ≥0 := ⟨b, hb⟩
  have hnn := NNReal.rpow_add_le_mul_rpow_add_rpow a' b' hp
  exact_mod_cast hnn

/-- Block-index moment inequality on $I_j = [(2j - 1)L, (2j + 1)L]$: for $p > 1$, $L > 0$,
$j \ge 1$, and $x \in I_j$, one has
$j^p \le 2^{-p}(x / L + 1)^p \le \frac{1}{2}((x / L)^p + 1)$. -/
theorem nat_rpow_le_half_div_rpow_add_one {p L x : ℝ} {j : ℕ} (hp : 1 < p) (hL : 0 < L)
    (hj : 1 ≤ j) (hx : x ∈ cosTailBlock L j) :
    (j : ℝ) ^ p ≤ (2 : ℝ) ^ (-p) * (x / L + 1) ^ p ∧
      (2 : ℝ) ^ (-p) * (x / L + 1) ^ p ≤ (1 / 2 : ℝ) * ((x / L) ^ p + 1) := by
  rw [cosTailBlock_def] at hx
  have hj_real : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hx_ge_L : L ≤ x := by
    have h1 : L ≤ (2 * (j : ℝ) - 1) * L := by nlinarith
    exact h1.trans hx.1
  have hxL_nonneg : 0 ≤ x / L := div_nonneg (hL.le.trans hx_ge_L) hL.le
  have hj_le : (j : ℝ) ≤ (x / L + 1) / 2 := by
    have hdiv : 2 * (j : ℝ) - 1 ≤ x / L := (le_div_iff₀ hL).mpr hx.1
    linarith
  have hfirst : (j : ℝ) ^ p ≤ (2 : ℝ) ^ (-p) * (x / L + 1) ^ p := by
    have hpow : (j : ℝ) ^ p ≤ ((x / L + 1) / 2) ^ p :=
      Real.rpow_le_rpow (Nat.cast_nonneg j) hj_le (by linarith)
    have hrhs : ((x / L + 1) / 2) ^ p = (2 : ℝ) ^ (-p) * (x / L + 1) ^ p := by
      rw [Real.div_rpow (by linarith) zero_le_two, div_eq_mul_inv, mul_comm,
        Real.rpow_neg zero_le_two]
    exact hpow.trans_eq hrhs
  have hsecond : (2 : ℝ) ^ (-p) * (x / L + 1) ^ p ≤ (1 / 2 : ℝ) * ((x / L) ^ p + 1) := by
    have hconv := rpow_add_le_two_rpow_sub_one_mul hxL_nonneg zero_le_one hp.le
    rw [Real.one_rpow] at hconv
    have h2pow : (2 : ℝ) ^ (-p) * (2 : ℝ) ^ (p - 1) = (1 / 2 : ℝ) := by
      rw [← Real.rpow_add two_pos]
      have hexp : -p + (p - 1) = -1 := by ring
      rw [hexp, Real.rpow_neg_one]
      norm_num
    calc
      (2 : ℝ) ^ (-p) * (x / L + 1) ^ p
        ≤ (2 : ℝ) ^ (-p) * ((2 : ℝ) ^ (p - 1) * ((x / L) ^ p + 1)) := by
          gcongr
      _ = ((2 : ℝ) ^ (-p) * (2 : ℝ) ^ (p - 1)) * ((x / L) ^ p + 1) := by ring
      _ = (1 / 2 : ℝ) * ((x / L) ^ p + 1) := by rw [h2pow]
  exact ⟨hfirst, hsecond⟩

end ZetaAndConvexity

section BlockPartition

private def cosHalfOpenBlock (L : ℝ) (n : ℕ) : Set ℝ :=
  Ioc ((2 * ((n + 1 : ℕ) : ℝ) - 1) * L) ((2 * ((n + 1 : ℕ) : ℝ) + 1) * L)

private lemma cosHalfOpenBlock_ae_eq_cosTailBlock (L : ℝ) (n : ℕ) :
    cosHalfOpenBlock L n =ᵐ[volume] cosTailBlock L (n + 1) := by
  rw [cosHalfOpenBlock, cosTailBlock_def]
  exact Ioc_ae_eq_Icc

private lemma pairwise_disjoint_cosHalfOpenBlock {L : ℝ} (hL : 0 < L) :
    Pairwise (Disjoint on cosHalfOpenBlock L) := by
  intro m n hmn
  wlog hlt : m < n generalizing m n
  · exact (this hmn.symm (Nat.lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)).symm
  change Disjoint (cosHalfOpenBlock L m) (cosHalfOpenBlock L n)
  rw [Set.disjoint_left]
  intro x hxm hxn
  have hle_nat : m + 1 ≤ n := hlt
  have hle_real : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle_nat
  have hsep : (2 * ((m + 1 : ℕ) + 1 : ℝ) - 1) * L ≤ (2 * ((n + 1 : ℕ) : ℝ) - 1) * L := by
    have hcoeff : 2 * ((m + 1 : ℕ) + 1 : ℝ) - 1 ≤ 2 * ((n + 1 : ℕ) : ℝ) - 1 := by
      push_cast at hle_real ⊢
      linarith
    exact mul_le_mul_of_nonneg_right hcoeff hL.le
  have hxm_hi : x ≤ (2 * ((m + 1 : ℕ) : ℝ) + 1) * L := hxm.2
  have hxn_lo : (2 * ((n + 1 : ℕ) : ℝ) - 1) * L < x := hxn.1
  have heq_m : (2 * ((m + 1 : ℕ) : ℝ) + 1) * L = (2 * ((m + 1 : ℕ) + 1 : ℝ) - 1) * L := by ring
  linarith

private lemma iUnion_cosHalfOpenBlock_eq_Ioi {L : ℝ} (hL : 0 < L) :
    (⋃ n : ℕ, cosHalfOpenBlock L n) = Ioi L := by
  ext x
  simp only [mem_iUnion, cosHalfOpenBlock, mem_Ioc, mem_Ioi]
  constructor
  · rintro ⟨n, hleft, _⟩
    have hn : (1 : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) - 1 := by
      push_cast
      linarith
    have hL_le : L ≤ (2 * ((n + 1 : ℕ) : ℝ) - 1) * L := by nlinarith
    exact lt_of_le_of_lt hL_le hleft
  · intro hx
    have hxL : 1 < x / L := (one_lt_div hL).mpr hx
    have hu_pos : 0 < (x / L - 1) / 2 := by linarith
    have hceil_pos : 0 < ⌈(x / L - 1) / 2⌉₊ := Nat.ceil_pos.mpr hu_pos
    let m : ℕ := ⌈(x / L - 1) / 2⌉₊ - 1
    have hm_succ : m + 1 = ⌈(x / L - 1) / 2⌉₊ := Nat.sub_add_cancel hceil_pos
    have hm_succ_real : ((m + 1 : ℕ) : ℝ) = (⌈(x / L - 1) / 2⌉₊ : ℝ) := by
      exact_mod_cast hm_succ
    refine ⟨m, ?_, ?_⟩
    · have hnot_le : ¬ ⌈(x / L - 1) / 2⌉₊ ≤ m := by omega
      have hgt : (m : ℝ) < (x / L - 1) / 2 := lt_of_not_ge (mt Nat.ceil_le.mpr hnot_le)
      have hm_cast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; rfl
      have hdiv : 2 * ((m + 1 : ℕ) : ℝ) - 1 < x / L := by linarith
      exact (lt_div_iff₀ hL).mp hdiv
    · have hle : (x / L - 1) / 2 ≤ (⌈(x / L - 1) / 2⌉₊ : ℝ) := Nat.le_ceil _
      have hdiv : x / L ≤ 2 * ((m + 1 : ℕ) : ℝ) + 1 := by linarith
      exact (div_le_iff₀ hL).mp hdiv

private lemma hasSum_setIntegral_cosTailBlock {g : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hg : IntegrableOn g (Ici L) volume) :
    HasSum (fun n : ℕ ↦ ∫ x in cosTailBlock L (n + 1), g x) (∫ x in Ici L, g x) := by
  have hg_Ioi : IntegrableOn g (Ioi L) volume := hg.mono_set Ioi_subset_Ici_self
  have hu_eq : (⋃ n : ℕ, cosHalfOpenBlock L n) = Ioi L := iUnion_cosHalfOpenBlock_eq_Ioi hL
  rw [← hu_eq] at hg_Ioi
  have hsum : HasSum (fun n : ℕ ↦ ∫ x in cosHalfOpenBlock L n, g x)
      (∫ x in ⋃ n : ℕ, cosHalfOpenBlock L n, g x) :=
    hasSum_integral_iUnion (fun _ ↦ measurableSet_Ioc)
      (pairwise_disjoint_cosHalfOpenBlock hL) hg_Ioi
  rw [hu_eq, setIntegral_congr_set Ioi_ae_eq_Ici] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  exact setIntegral_congr_set (cosHalfOpenBlock_ae_eq_cosTailBlock L n).symm

/-- Decomposition of the positive tail cosine integral $I_k^+(L)$ as an absolutely convergent sum
over the disjoint-interior blocks $I_{n + 1} = [(2n + 1)L, (2n + 3)L]$. -/
theorem hasSum_cosTailBlock_integral {f : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hf_int : Integrable f volume) (k : ℕ) :
    HasSum
      (fun n : ℕ ↦ ∫ x in cosTailBlock L (n + 1),
        f x * Real.cos ((k : ℝ) * Real.pi * (x + L) / (2 * L)))
      (cosPosTailIntegral f L k) := by
  rw [cosPosTailIntegral_def]
  have hmeas : Measurable fun x : ℝ ↦ Real.cos ((k : ℝ) * Real.pi * (x + L) / (2 * L)) := by
    fun_prop
  have hint : Integrable (fun x : ℝ ↦ f x * Real.cos ((k : ℝ) * Real.pi * (x + L) / (2 * L)))
      volume := by
    refine hf_int.mono (hf_int.aestronglyMeasurable.mul hmeas.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg (f x)) (Real.abs_cos_le_one _)
  exact hasSum_setIntegral_cosTailBlock hL hint.integrableOn

end BlockPartition

section PositiveAndNegativeTailBounds

private lemma sq_tsum_le_tsum_sq_mul_tsum_sq {u v : ℕ → ℝ} (hu_nn : ∀ n, 0 ≤ u n)
    (hv_nn : ∀ n, 0 ≤ v n) (hu : Summable fun n ↦ u n ^ 2) (hv : Summable fun n ↦ v n ^ 2) :
    Summable (fun n ↦ u n * v n) ∧
      (∑' n, u n * v n) ^ 2 ≤ (∑' n, u n ^ 2) * (∑' n, v n ^ 2) := by
  have hpq : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hu_rpow : Summable fun n ↦ u n ^ (2 : ℝ) := by simpa [Real.rpow_two] using hu
  have hv_rpow : Summable fun n ↦ v n ^ (2 : ℝ) := by simpa [Real.rpow_two] using hv
  have hprod_sum : Summable fun n ↦ u n * v n := by
    refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hu_nn n) (hv_nn n))
      (fun n ↦ ?_) ((hu.add hv).mul_left (1 / 2))
    have hsq : 0 ≤ (u n - v n) ^ 2 := sq_nonneg _
    linarith
  have hcs := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg hpq hu_nn hv_nn hu_rpow hv_rpow
  have hnonneg_lhs : 0 ≤ ∑' n, u n * v n :=
    tsum_nonneg fun n ↦ mul_nonneg (hu_nn n) (hv_nn n)
  have hsq_le : (∑' n, u n * v n) ^ 2 ≤
      ((∑' n, u n ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * (∑' n, v n ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hnonneg_lhs hcs 2
  have hrpow_sq : ∀ {S : ℝ}, 0 ≤ S → (S ^ (1 / 2 : ℝ)) ^ 2 = S := by
    intro S hS
    rw [← Real.rpow_natCast (S ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hS]
    norm_num
  have hu_sum_nn : 0 ≤ ∑' n, u n ^ (2 : ℝ) :=
    tsum_nonneg fun n ↦ Real.rpow_nonneg (hu_nn n) 2
  have hv_sum_nn : 0 ≤ ∑' n, v n ^ (2 : ℝ) :=
    tsum_nonneg fun n ↦ Real.rpow_nonneg (hv_nn n) 2
  rw [mul_pow, hrpow_sq hu_sum_nn, hrpow_sq hv_sum_nn] at hsq_le
  simp only [Real.rpow_two] at hsq_le
  exact ⟨hprod_sum, hsq_le⟩

private lemma summable_block_weighted_sq {f : ℝ → ℝ} {p L : ℝ} (hp : 1 < p) (hL : 0 < L)
    (hf_L2 : MemLp f 2 volume) (hm : Integrable (fun x : ℝ ↦ |x| ^ p * f x ^ 2) volume) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ p * ∫ x in cosTailBlock L (n + 1), f x ^ 2) ∧
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ p * ∫ x in cosTailBlock L (n + 1), f x ^ 2) ≤
        (1 / 2 : ℝ) * L ^ (-p) * (∫ x in Ici L, |x| ^ p * f x ^ 2) +
          (1 / 2 : ℝ) * ∫ x in Ici L, f x ^ 2 := by
  let g : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * (L ^ (-p) * (|x| ^ p * f x ^ 2) + f x ^ 2)
  have hf_sq : Integrable (fun x : ℝ ↦ f x ^ 2) volume := hf_L2.integrable_sq
  have hg_int : Integrable g volume := ((hm.const_mul (L ^ (-p))).add hf_sq).const_mul (1 / 2)
  have hg_hasSum := hasSum_setIntegral_cosTailBlock hL hg_int.integrableOn
  have hterm_nn : ∀ n : ℕ,
      0 ≤ ((n + 1 : ℕ) : ℝ) ^ p * ∫ x in cosTailBlock L (n + 1), f x ^ 2 := fun n ↦
    mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)
  have hterm_le : ∀ n : ℕ,
      ((n + 1 : ℕ) : ℝ) ^ p * ∫ x in cosTailBlock L (n + 1), f x ^ 2 ≤
        ∫ x in cosTailBlock L (n + 1), g x := by
    intro n
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hf_sq.integrableOn.const_mul _) hg_int.integrableOn
      measurableSet_Icc fun x hx ↦ ?_
    have hjx := nat_rpow_le_half_div_rpow_add_one hp hL (Nat.le_add_left 1 n) hx
    have hj_le : ((n + 1 : ℕ) : ℝ) ^ p ≤ (1 / 2 : ℝ) * ((x / L) ^ p + 1) := hjx.1.trans hjx.2
    have hx_ge_L : L ≤ x := by
      rw [cosTailBlock_def] at hx
      have h1 : L ≤ (2 * ((n + 1 : ℕ) : ℝ) - 1) * L := by
        have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 n
        nlinarith
      exact h1.trans hx.1
    have hx_pos : 0 ≤ x := hL.le.trans hx_ge_L
    have hxL_rpow : (x / L) ^ p = L ^ (-p) * |x| ^ p := by
      rw [Real.div_rpow hx_pos hL.le, abs_of_nonneg hx_pos, div_eq_mul_inv, mul_comm,
        Real.rpow_neg hL.le]
    calc
      ((n + 1 : ℕ) : ℝ) ^ p * f x ^ 2
        ≤ ((1 / 2 : ℝ) * ((x / L) ^ p + 1)) * f x ^ 2 :=
          mul_le_mul_of_nonneg_right hj_le (sq_nonneg _)
      _ = (1 / 2 : ℝ) * (L ^ (-p) * (|x| ^ p * f x ^ 2) + f x ^ 2) := by
          rw [hxL_rpow]; ring
  have hsumm : Summable fun n : ℕ ↦
      ((n + 1 : ℕ) : ℝ) ^ p * ∫ x in cosTailBlock L (n + 1), f x ^ 2 :=
    Summable.of_nonneg_of_le hterm_nn hterm_le hg_hasSum.summable
  have hint_g : ∫ x in Ici L, g x =
      (1 / 2 : ℝ) * L ^ (-p) * (∫ x in Ici L, |x| ^ p * f x ^ 2) +
        (1 / 2 : ℝ) * ∫ x in Ici L, f x ^ 2 := by
    change ∫ x in Ici L, (1 / 2 : ℝ) * (L ^ (-p) * (|x| ^ p * f x ^ 2) + f x ^ 2) = _
    rw [integral_const_mul, integral_add (hm.integrableOn.const_mul _) hf_sq.integrableOn,
      integral_const_mul]
    ring
  refine ⟨hsumm, ?_⟩
  exact (Summable.tsum_le_tsum hterm_le hsumm hg_hasSum.summable).trans_eq
    (hg_hasSum.tsum_eq.trans hint_g)

/-- Weighted Cauchy-Schwarz inequality on the positive tail blocks: for each mode $k$,
$|I_k^+(L)|^2 \le \zeta(p) \sum_{j=1}^\infty j^p
\left|\int_{I_j} f(x)\cos(\dots)\,dx\right|^2$. -/
theorem cosPosTailIntegral_sq_le_zeta_mul_tsum {f : ℝ → ℝ} {p L : ℝ} (hp : 1 < p) (hL : 0 < L)
    (hf_int : Integrable f volume) (k : ℕ)
    (hsumm_k : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ p *
      (∫ x in cosTailBlock L (n + 1),
        f x * Real.cos ((k : ℝ) * Real.pi * (x + L) / (2 * L))) ^ 2) :
    cosPosTailIntegral f L k ^ 2 ≤
      (riemannZeta (p : ℂ)).re *
        ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ p *
          (∫ x in cosTailBlock L (n + 1),
            f x * Real.cos ((k : ℝ) * Real.pi * (x + L) / (2 * L))) ^ 2 := by
  let a : ℕ → ℝ := fun n ↦
    ∫ x in cosTailBlock L (n + 1), f x * Real.cos ((k : ℝ) * Real.pi * (x + L) / (2 * L))
  let u : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ) ^ (-p / 2)
  let v : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ) ^ (p / 2) * |a n|
  have hu_nn : ∀ n, 0 ≤ u n := fun _ ↦ by positivity
  have hv_nn : ∀ n, 0 ≤ v n := fun _ ↦ mul_nonneg (by positivity) (abs_nonneg _)
  have hu_sq : ∀ n, u n ^ 2 = (((n + 1 : ℕ) : ℝ) ^ p)⁻¹ := by
    intro n
    dsimp only [u]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg (n + 1))]
    have hexp : -p / 2 * ((2 : ℕ) : ℝ) = -p := by norm_num
    rw [hexp, Real.rpow_neg (Nat.cast_nonneg (n + 1))]
  have hv_sq : ∀ n, v n ^ 2 = ((n + 1 : ℕ) : ℝ) ^ p * a n ^ 2 := by
    intro n
    dsimp only [v]
    rw [mul_pow, sq_abs, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg (n + 1))]
    have hexp : p / 2 * ((2 : ℕ) : ℝ) = p := by norm_num
    rw [hexp]
  have huv : ∀ n, u n * v n = |a n| := by
    intro n
    dsimp only [u, v]
    rw [← mul_assoc, ← Real.rpow_add (by positivity : 0 < ((n + 1 : ℕ) : ℝ))]
    have hexp : -p / 2 + p / 2 = 0 := by ring
    rw [hexp, Real.rpow_zero, one_mul]
  have hu_summ : Summable fun n ↦ u n ^ 2 := by
    simp_rw [hu_sq]
    exact summable_inv_nat_add_one_rpow hp
  have hv_summ : Summable fun n ↦ v n ^ 2 := by
    simp_rw [hv_sq]
    exact hsumm_k
  obtain ⟨habs_summ, hcs⟩ := sq_tsum_le_tsum_sq_mul_tsum_sq hu_nn hv_nn hu_summ hv_summ
  simp_rw [huv, hu_sq, hv_sq] at habs_summ hcs
  rw [← re_riemannZeta_eq_tsum_inv_rpow hp] at hcs
  have hhasSum := hasSum_cosTailBlock_integral hL hf_int k
  have habs_le : |cosPosTailIntegral f L k| ≤ ∑' n, |a n| := by
    rw [← hhasSum.tsum_eq]
    have hnorm_summ : Summable fun n ↦ ‖a n‖ := by
      simp_rw [Real.norm_eq_abs]
      exact habs_summ
    have hnorm := norm_tsum_le_tsum_norm hnorm_summ
    simp_rw [Real.norm_eq_abs] at hnorm
    exact hnorm
  have hsq_abs : cosPosTailIntegral f L k ^ 2 ≤ (∑' n, |a n|) ^ 2 := by
    rw [← sq_abs (cosPosTailIntegral f L k)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs_le 2
  exact hsq_abs.trans hcs

/-- Blockwise Parseval bound summed over modes $k \ge 0$ for the positive tail:
$\sum_{k=0}^\infty \frac{1}{L}|I_k^+(L)|^2 \le
2\zeta(p) \sum_{j=1}^\infty j^p \int_{I_j} f(x)^2\,dx$. -/
theorem tsum_cosPosTailIntegral_sq_le_two_mul_zeta_blocks {f : ℝ → ℝ} {p L : ℝ} (hp : 1 < p)
    (hL : 0 < L) (hf_int : Integrable f volume) (hf_L2 : MemLp f 2 volume)
    (hm : Integrable (fun x : ℝ ↦ |x| ^ p * f x ^ 2) volume) :
    Summable (fun k : ℕ ↦ (1 / L) * cosPosTailIntegral f L k ^ 2) ∧
      (∑' k : ℕ, (1 / L) * cosPosTailIntegral f L k ^ 2) ≤
        2 * (riemannZeta (p : ℂ)).re *
          ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ p * ∫ x in cosTailBlock L (n + 1), f x ^ 2 := by
  obtain ⟨hblock_summ, _⟩ := summable_block_weighted_sq hp hL hf_L2 hm
  let c : ℕ × ℕ → ℝ := fun nk ↦
    ((nk.1 + 1 : ℕ) : ℝ) ^ p *
      ((1 / L) * (∫ x in cosTailBlock L (nk.1 + 1),
        f x * Real.cos ((nk.2 : ℝ) * Real.pi * (x + L) / (2 * L))) ^ 2)
  have hc_nn : 0 ≤ c := fun nk ↦
    mul_nonneg (by positivity) (mul_nonneg (one_div_nonneg.mpr hL.le) (sq_nonneg _))
  have hrow_parseval : ∀ n : ℕ,
      Summable (fun k : ℕ ↦ c (n, k)) ∧
        (∑' k : ℕ, c (n, k)) ≤
          2 * (((n + 1 : ℕ) : ℝ) ^ p * ∫ x in cosTailBlock L (n + 1), f x ^ 2) := by
    intro n
    have hf_restr : MemLp f 2
        (volume.restrict
          (Icc ((2 * ((n + 1 : ℕ) : ℝ) - 1) * L) ((2 * ((n + 1 : ℕ) : ℝ) + 1) * L))) :=
      hf_L2.restrict _
    obtain ⟨hs, hle⟩ := tsum_cos_shift_sq_le_two_mul_setIntegral_sq hL (n + 1) hf_restr
    rw [← cosTailBlock_def] at hs hle
    refine ⟨hs.mul_left (((n + 1 : ℕ) : ℝ) ^ p), ?_⟩
    calc
      ∑' k : ℕ, c (n, k)
        = ((n + 1 : ℕ) : ℝ) ^ p * ∑' k : ℕ, (1 / L) *
            (∫ x in cosTailBlock L (n + 1),
              f x * Real.cos ((k : ℝ) * Real.pi * (x + L) / (2 * L))) ^ 2 := by
          dsimp only [c]
          exact tsum_mul_left
      _ ≤ ((n + 1 : ℕ) : ℝ) ^ p * (2 * ∫ x in cosTailBlock L (n + 1), f x ^ 2) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 2 * (((n + 1 : ℕ) : ℝ) ^ p * ∫ x in cosTailBlock L (n + 1), f x ^ 2) := by ring
  have hsum_rows : Summable fun n : ℕ ↦ ∑' k : ℕ, c (n, k) :=
    Summable.of_nonneg_of_le
      (fun n ↦ tsum_nonneg fun k ↦ hc_nn (n, k))
      (fun n ↦ (hrow_parseval n).2)
      (hblock_summ.mul_left 2)
  have hc_summ : Summable c :=
    (summable_prod_of_nonneg hc_nn).mpr ⟨fun n ↦ (hrow_parseval n).1, hsum_rows⟩
  have hc_swap_summ : Summable (fun kn : ℕ × ℕ ↦ c (kn.2, kn.1)) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr hc_summ
  have hcol_summ : ∀ k : ℕ, Summable fun n : ℕ ↦ c (n, k) :=
    fun k ↦ ((summable_prod_of_nonneg fun kn ↦ hc_nn (kn.2, kn.1)).mp hc_swap_summ).1 k
  have hsum_cols : Summable fun k : ℕ ↦ ∑' n : ℕ, c (n, k) :=
    ((summable_prod_of_nonneg fun kn ↦ hc_nn (kn.2, kn.1)).mp hc_swap_summ).2
  have hmode_le : ∀ k : ℕ,
      (1 / L) * cosPosTailIntegral f L k ^ 2 ≤ (riemannZeta (p : ℂ)).re * ∑' n : ℕ, c (n, k) := by
    intro k
    have hsumm_k : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ p *
        (∫ x in cosTailBlock L (n + 1),
          f x * Real.cos ((k : ℝ) * Real.pi * (x + L) / (2 * L))) ^ 2 := by
      have hmul := (hcol_summ k).mul_left L
      refine hmul.congr fun n ↦ ?_
      dsimp only [c]
      field_simp [hL.ne']
    have hcs_k := cosPosTailIntegral_sq_le_zeta_mul_tsum hp hL hf_int k hsumm_k
    have hpull : (1 / L) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ p *
          (∫ x in cosTailBlock L (n + 1),
            f x * Real.cos ((k : ℝ) * Real.pi * (x + L) / (2 * L))) ^ 2 =
        ∑' n : ℕ, c (n, k) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      dsimp only [c]
      ring
    calc
      (1 / L) * cosPosTailIntegral f L k ^ 2
        ≤ (1 / L) * ((riemannZeta (p : ℂ)).re * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ p *
            (∫ x in cosTailBlock L (n + 1),
              f x * Real.cos ((k : ℝ) * Real.pi * (x + L) / (2 * L))) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs_k (one_div_nonneg.mpr hL.le)
      _ = (riemannZeta (p : ℂ)).re * ((1 / L) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ p *
            (∫ x in cosTailBlock L (n + 1),
              f x * Real.cos ((k : ℝ) * Real.pi * (x + L) / (2 * L))) ^ 2) := by ring
      _ = (riemannZeta (p : ℂ)).re * ∑' n : ℕ, c (n, k) := by rw [hpull]
  have hpos_summ : Summable fun k : ℕ ↦ (1 / L) * cosPosTailIntegral f L k ^ 2 :=
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (one_div_nonneg.mpr hL.le) (sq_nonneg _))
      hmode_le
      (hsum_cols.mul_left (riemannZeta (p : ℂ)).re)
  refine ⟨hpos_summ, ?_⟩
  have hzeta_nn := re_riemannZeta_nonneg hp
  have hcomm : (∑' k : ℕ, ∑' n : ℕ, c (n, k)) = ∑' n : ℕ, ∑' k : ℕ, c (n, k) :=
    Summable.tsum_comm (f := fun n k ↦ c (n, k)) hc_summ
  calc
    ∑' k : ℕ, (1 / L) * cosPosTailIntegral f L k ^ 2
      ≤ ∑' k : ℕ, (riemannZeta (p : ℂ)).re * ∑' n : ℕ, c (n, k) :=
        Summable.tsum_le_tsum hmode_le hpos_summ (hsum_cols.mul_left _)
    _ = (riemannZeta (p : ℂ)).re * ∑' k : ℕ, ∑' n : ℕ, c (n, k) := tsum_mul_left
    _ = (riemannZeta (p : ℂ)).re * ∑' n : ℕ, ∑' k : ℕ, c (n, k) := by rw [hcomm]
    _ ≤ (riemannZeta (p : ℂ)).re *
          ∑' n : ℕ, 2 * (((n + 1 : ℕ) : ℝ) ^ p * ∫ x in cosTailBlock L (n + 1), f x ^ 2) :=
        mul_le_mul_of_nonneg_left
          (Summable.tsum_le_tsum (fun n ↦ (hrow_parseval n).2) hsum_rows
            (hblock_summ.mul_left 2))
          hzeta_nn
    _ = 2 * (riemannZeta (p : ℂ)).re *
          ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ p * ∫ x in cosTailBlock L (n + 1), f x ^ 2 := by
        rw [tsum_mul_left]; ring

/-- Positive tail bound:
$\sum_{k=0}^\infty \frac{1}{L}|I_k^+(L)|^2 \le \zeta(p)\left(L^{-p}\int_{x \ge L}|x|^p f(x)^2\,dx
+ \int_{x \ge L} f(x)^2\,dx\right)$. -/
theorem tsum_cosPosTailIntegral_sq_le {f : ℝ → ℝ} {p L : ℝ} (hp : 1 < p) (hL : 0 < L)
    (hf_int : Integrable f volume) (hf_L2 : MemLp f 2 volume)
    (hm : Integrable (fun x : ℝ ↦ |x| ^ p * f x ^ 2) volume) :
    Summable (fun k : ℕ ↦ (1 / L) * cosPosTailIntegral f L k ^ 2) ∧
      (∑' k : ℕ, (1 / L) * cosPosTailIntegral f L k ^ 2) ≤
        (riemannZeta (p : ℂ)).re *
          (L ^ (-p) * (∫ x in Ici L, |x| ^ p * f x ^ 2) + ∫ x in Ici L, f x ^ 2) := by
  obtain ⟨hsumm, hparseval⟩ :=
    tsum_cosPosTailIntegral_sq_le_two_mul_zeta_blocks hp hL hf_int hf_L2 hm
  obtain ⟨_, hblocks⟩ := summable_block_weighted_sq hp hL hf_L2 hm
  have hzeta_nn := re_riemannZeta_nonneg hp
  refine ⟨hsumm, ?_⟩
  calc
    ∑' k : ℕ, (1 / L) * cosPosTailIntegral f L k ^ 2
      ≤ 2 * (riemannZeta (p : ℂ)).re *
          ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ p * ∫ x in cosTailBlock L (n + 1), f x ^ 2 := hparseval
    _ ≤ 2 * (riemannZeta (p : ℂ)).re *
          ((1 / 2 : ℝ) * L ^ (-p) * (∫ x in Ici L, |x| ^ p * f x ^ 2) +
            (1 / 2 : ℝ) * ∫ x in Ici L, f x ^ 2) :=
        mul_le_mul_of_nonneg_left hblocks (by positivity)
    _ = (riemannZeta (p : ℂ)).re *
          (L ^ (-p) * (∫ x in Ici L, |x| ^ p * f x ^ 2) + ∫ x in Ici L, f x ^ 2) := by ring

private lemma cosNegTailIntegral_eq_sign_mul_pos {f : ℝ → ℝ} {L : ℝ} (hL : 0 < L) (k : ℕ) :
    cosNegTailIntegral f L k = (-1 : ℝ) ^ k * cosPosTailIntegral (fun x ↦ f (-x)) L k := by
  rw [cosNegTailIntegral_def, cosPosTailIntegral_def, setIntegral_congr_set Iio_ae_eq_Iic,
    ← setIntegral_congr_set Ioi_ae_eq_Ici, ← integral_comp_neg_Ioi, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  have hcos : Real.cos ((k : ℝ) * Real.pi * (-x + L) / (2 * L)) =
      (-1 : ℝ) ^ k * Real.cos ((k : ℝ) * Real.pi * (x + L) / (2 * L)) := by
    have harg : (k : ℝ) * Real.pi * (-x + L) / (2 * L) =
        -((k : ℝ) * Real.pi * (x + L) / (2 * L)) + (k : ℝ) * Real.pi := by
      field_simp [hL.ne']; ring
    rw [harg, Real.cos_add_nat_mul_pi, Real.cos_neg, mul_comm]
  rw [hcos]
  ring

/-- Negative tail bound obtained via the reflection $x \mapsto -x$:
$\sum_{k=0}^\infty \frac{1}{L}|I_k^-(L)|^2 \le \zeta(p)\left(L^{-p}\int_{x < -L}|x|^p f(x)^2\,dx
+ \int_{x < -L} f(x)^2\,dx\right)$. -/
theorem tsum_cosNegTailIntegral_sq_le {f : ℝ → ℝ} {p L : ℝ} (hp : 1 < p) (hL : 0 < L)
    (hf_int : Integrable f volume) (hf_L2 : MemLp f 2 volume)
    (hm : Integrable (fun x : ℝ ↦ |x| ^ p * f x ^ 2) volume) :
    Summable (fun k : ℕ ↦ (1 / L) * cosNegTailIntegral f L k ^ 2) ∧
      (∑' k : ℕ, (1 / L) * cosNegTailIntegral f L k ^ 2) ≤
        (riemannZeta (p : ℂ)).re *
          (L ^ (-p) * (∫ x in Iio (-L), |x| ^ p * f x ^ 2) + ∫ x in Iio (-L), f x ^ 2) := by
  let g : ℝ → ℝ := fun x ↦ f (-x)
  have hg_int : Integrable g volume := hf_int.comp_neg
  have hg_L2 : MemLp g 2 volume := by
    rw [memLp_two_iff_integrable_sq hg_int.aestronglyMeasurable]
    exact hf_L2.integrable_sq.comp_neg
  have hgm : Integrable (fun x : ℝ ↦ |x| ^ p * g x ^ 2) volume := by
    have hcomp := hm.comp_neg
    simpa [g, abs_neg] using hcomp
  obtain ⟨hsumm_g, hle_g⟩ := tsum_cosPosTailIntegral_sq_le hp hL hg_int hg_L2 hgm
  have hsq_eq : ∀ k : ℕ, cosNegTailIntegral f L k ^ 2 = cosPosTailIntegral g L k ^ 2 := by
    intro k
    rw [cosNegTailIntegral_eq_sign_mul_pos hL k, mul_pow, ← pow_mul, mul_comm k 2, pow_mul,
      neg_one_sq, one_pow, one_mul]
  simp_rw [hsq_eq]
  have hint_mom : ∫ x in Ici L, |x| ^ p * g x ^ 2 = ∫ x in Iio (-L), |x| ^ p * f x ^ 2 := by
    rw [← setIntegral_congr_set Ioi_ae_eq_Ici, setIntegral_congr_set Iio_ae_eq_Iic,
      ← integral_comp_neg_Ioi]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    simp [g, abs_neg]
  have hint_sq : ∫ x in Ici L, g x ^ 2 = ∫ x in Iio (-L), f x ^ 2 := by
    rw [← setIntegral_congr_set Ioi_ae_eq_Ici, setIntegral_congr_set Iio_ae_eq_Iic,
      ← integral_comp_neg_Ioi]
  rw [hint_mom, hint_sq] at hle_g
  exact ⟨hsumm_g, hle_g⟩

end PositiveAndNegativeTailBounds

end Papers.arxiv_2512_02745
