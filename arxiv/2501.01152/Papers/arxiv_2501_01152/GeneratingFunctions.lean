module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Yan, "Lattice paths enumerations
   weighted by ascent lengths", arXiv:2501.01152, https://arxiv.org/abs/2501.01152, DOI:
   https://doi.org/10.1016/j.disc.2025.114783. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Papers.arxiv_2501_01152.Basic

import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.Ring

/-!
# Formal Generating Functions and Bivariate Evaluation

This module formalizes the formal generating series and substitution operators used throughout
Section 2–5 of Jun Yan's *Lattice paths enumerations weighted by ascent lengths*
(`arXiv:2501.01152`):

- `weightSeries` ($F(x) = 1 + \sum_{\ell \ge 1} f(\ell) x^\ell$),
  `pathSeries` ($P(x) = \sum_{n \ge 0} p_n x^n$),
  `bivariateStepSeries` ($\sum_{i \in I} x^{r_i} y^{s_i}$), and
  `univarStepSeries` ($W(x) = \sum_{k \in K} x^{r_k}$).
- `evalOuter` ($G(x, y_0(x))$), `evalOuterHom`, and `evalFstOne` ($G(1, y)$), together with
  finite truncation (`coeff_evalOuter_bivariate_trunc`) and linear factorization
  (`bivariateStepSeries_coeff_eq_C_mul_X_of_fst_eq_one`).
- Explicit rational closed forms of `weightSeries` for standard linear weight families.

## Main declarations

- `Papers.arxiv_2501_01152.weightSeries`, `Papers.arxiv_2501_01152.pathSeries`,
  `Papers.arxiv_2501_01152.bivariateStepSeries`,
  `Papers.arxiv_2501_01152.univarStepSeries`: formal power series for weights, paths, and
  allowed steps.
- `Papers.arxiv_2501_01152.evalOuter`, `Papers.arxiv_2501_01152.evalOuterHom`,
  `Papers.arxiv_2501_01152.evalFstOne`: formal bivariate evaluations and coefficient extraction.
- `Papers.arxiv_2501_01152.weightSeries_const_one`,
  `Papers.arxiv_2501_01152.weightSeries_const_one_eq_mk_one`,
  `Papers.arxiv_2501_01152.weightSeries_id`,
  `Papers.arxiv_2501_01152.weightSeries_mul_id`,
  `Papers.arxiv_2501_01152.weightSeries_one_add_id`,
  `Papers.arxiv_2501_01152.weightSeries_one_add_mul_id`,
  `Papers.arxiv_2501_01152.weightSeries_one_add_two_mul_id`: closed-form generating series for
  linear ascent-length weights.

## Source correspondence

- `main.tex`, Section 2 (lines 76–79, 141–146) and Sections 3–5
  linear weight specializations.

## Formalization Notes

- None.
-/

public section

namespace Papers.arxiv_2501_01152

open Finset
open scoped PowerSeries

section GeneratingFunctions

/-- The weight generating function $F(x) = 1 + \sum_{\ell = 1}^\infty f(\ell) x^\ell$. -/
noncomputable def weightSeries {R : Type*} [CommRing R] (f : ℕ+ → R) : R⟦X⟧ :=
  1 + PowerSeries.mk fun n ↦ if hn : n = 0 then 0 else f ⟨n, Nat.pos_of_ne_zero hn⟩

/-- Explicit unfolding of `weightSeries`. -/
theorem weightSeries_def {R : Type*} [CommRing R] (f : ℕ+ → R) :
    weightSeries f =
      1 + PowerSeries.mk fun n ↦ if hn : n = 0 then 0 else f ⟨n, Nat.pos_of_ne_zero hn⟩ := by
  rfl

@[simp, grind =]
theorem constantCoeff_weightSeries {R : Type*} [CommRing R] (f : ℕ+ → R) :
    PowerSeries.constantCoeff (weightSeries f) = 1 := by
  simp [weightSeries_def]

@[simp, grind =]
theorem coeff_zero_weightSeries {R : Type*} [CommRing R] (f : ℕ+ → R) :
    PowerSeries.coeff 0 (weightSeries f) = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_weightSeries]

@[simp, grind =]
theorem coeff_succ_weightSeries {R : Type*} [CommRing R] (f : ℕ+ → R) (n : ℕ) :
    PowerSeries.coeff (n + 1) (weightSeries f) = f ⟨n + 1, Nat.succ_pos n⟩ := by
  simp [weightSeries_def, PowerSeries.coeff_one]

/-- The weighted path generating function $P(x) = \sum_{n=0}^\infty p_n x^n$. -/
noncomputable def pathSeries {I J K R : Type*} [CommRing R] (rU : I → ℕ+) (sU : I → ℕ)
    (rV : J → ℕ+) (sV : J → ℕ) (rW : K → ℕ+) (f : ℕ+ → R) : R⟦X⟧ :=
  PowerSeries.mk (weightedPathSum rU sU rV sV rW f)

/-- Explicit unfolding of `pathSeries`. -/
theorem pathSeries_def {I J K R : Type*} [CommRing R] (rU : I → ℕ+) (sU : I → ℕ)
    (rV : J → ℕ+) (sV : J → ℕ) (rW : K → ℕ+) (f : ℕ+ → R) :
    pathSeries rU sU rV sV rW f = PowerSeries.mk (weightedPathSum rU sU rV sV rW f) := by
  rfl

@[simp, grind =]
theorem coeff_pathSeries {I J K R : Type*} [CommRing R] (rU : I → ℕ+) (sU : I → ℕ)
    (rV : J → ℕ+) (sV : J → ℕ) (rW : K → ℕ+) (f : ℕ+ → R) (n : ℕ) :
    PowerSeries.coeff n (pathSeries rU sU rV sV rW f) = weightedPathSum rU sU rV sV rW f n := by
  simp [pathSeries_def]

@[simp, grind =]
theorem constantCoeff_pathSeries {I J K R : Type*} [CommRing R] (rU : I → ℕ+) (sU : I → ℕ)
    (rV : J → ℕ+) (sV : J → ℕ) (rW : K → ℕ+) (f : ℕ+ → R) :
    PowerSeries.constantCoeff (pathSeries rU sU rV sV rW f) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_pathSeries, weightedPathSum_zero]

/-- The bivariate step generating function $\sum_{i \in I} x^{r_i} y^{s_i}$ in `(R⟦X⟧)⟦X⟧`,
where the inner indeterminate is `x` and the outer indeterminate is `y`. -/
noncomputable def bivariateStepSeries {I R : Type*} [CommRing R]
    (r : I → ℕ+) (s : I → ℕ) : (R⟦X⟧)⟦X⟧ :=
  PowerSeries.mk fun k ↦ PowerSeries.mk fun d ↦
    ∑ᶠ i : I, if (r i : ℕ) = d ∧ s i = k then (1 : R) else 0

/-- Explicit unfolding of `bivariateStepSeries`. -/
theorem bivariateStepSeries_def {I R : Type*} [CommRing R] (r : I → ℕ+) (s : I → ℕ) :
    bivariateStepSeries (R := R) r s =
      PowerSeries.mk fun k ↦ PowerSeries.mk fun d ↦
        ∑ᶠ i : I, if (r i : ℕ) = d ∧ s i = k then (1 : R) else 0 := by
  rfl

@[simp]
theorem constantCoeff_coeff_bivariateStepSeries {I R : Type*} [CommRing R]
    (r : I → ℕ+) (s : I → ℕ) (k : ℕ) :
    PowerSeries.constantCoeff (PowerSeries.coeff k (bivariateStepSeries (R := R) r s)) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, bivariateStepSeries_def,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  have hzero : ∀ i : I, ¬ ((r i : ℕ) = 0 ∧ s i = k) := fun i h ↦ (r i).ne_zero h.1
  simp_rw [ite_eq_right_iff.mpr fun h ↦ absurd h (hzero _), finsum_zero]

/-- Under injective step indexing, the `(k, d)`-coefficient of `bivariateStepSeries r s` equals
`1` when `(r i₀, s i₀) = (d, k)`. -/
theorem coeff_coeff_bivariateStepSeries_eq_one {I R : Type*} [CommRing R]
    {r : I → ℕ+} {s : I → ℕ} (hinj : Function.Injective fun i ↦ (r i, s i))
    {d k : ℕ} {i₀ : I} (hi₀ : (r i₀ : ℕ) = d ∧ s i₀ = k) :
    PowerSeries.coeff d (PowerSeries.coeff k (bivariateStepSeries (R := R) r s)) = 1 := by
  classical
  rw [bivariateStepSeries_def, PowerSeries.coeff_mk, PowerSeries.coeff_mk, finsum_eq_single _ i₀]
  · simp [hi₀]
  · intro i hi
    have hne : ¬ ((r i : ℕ) = d ∧ s i = k) := fun h ↦ hi <| hinj <|
      Prod.ext (PNat.coe_injective (h.1.trans hi₀.1.symm)) (h.2.trans hi₀.2.symm)
    simp [hne]

/-- The `(k, d)`-coefficient of `bivariateStepSeries r s` vanishes when no index `i` realizes
`(d, k)`. -/
theorem coeff_coeff_bivariateStepSeries_eq_zero {I R : Type*} [CommRing R]
    (r : I → ℕ+) (s : I → ℕ) {d k : ℕ} (hnone : ∀ i : I, ¬ ((r i : ℕ) = d ∧ s i = k)) :
    PowerSeries.coeff d (PowerSeries.coeff k (bivariateStepSeries (R := R) r s)) = 0 := by
  classical
  rw [bivariateStepSeries_def, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  have hzero : ∀ i : I, (if (r i : ℕ) = d ∧ s i = k then (1 : R) else 0) = 0 :=
    fun i ↦ by simp [hnone i]
  simp_rw [hzero, finsum_zero]

/-- For finite `I`, `bivariateStepSeries r s` equals the finite sum
`∑ i, C (X ^ r i) * X ^ s i`. -/
theorem bivariateStepSeries_eq_sum_of_fintype {I R : Type*} [CommRing R] [Fintype I]
    (r : I → ℕ+) (s : I → ℕ) :
    bivariateStepSeries (R := R) r s =
      ∑ i : I, PowerSeries.C (PowerSeries.X ^ (r i : ℕ) : R⟦X⟧) *
        (PowerSeries.X : (R⟦X⟧)⟦X⟧) ^ (s i) := by
  classical
  ext k d
  rw [bivariateStepSeries_def, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    finsum_eq_sum_of_fintype]
  simp only [map_sum, PowerSeries.coeff_C_mul_X_pow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hk : s i = k
  · subst hk
    simp [PowerSeries.coeff_X_pow, eq_comm]
  · simp [hk, Ne.symm hk]

/-- The univariate step generating function $W(x) = \sum_{k \in K} x^{r_k}$ in `R⟦X⟧`. -/
noncomputable def univarStepSeries {K R : Type*} [CommRing R] (rW : K → ℕ+) : R⟦X⟧ :=
  PowerSeries.mk fun d ↦ ∑ᶠ k : K, if (rW k : ℕ) = d then (1 : R) else 0

/-- Explicit unfolding of `univarStepSeries`. -/
theorem univarStepSeries_def {K R : Type*} [CommRing R] (rW : K → ℕ+) :
    univarStepSeries (R := R) rW =
      PowerSeries.mk fun d ↦ ∑ᶠ k : K, if (rW k : ℕ) = d then (1 : R) else 0 := by
  rfl

@[simp, grind =]
theorem constantCoeff_univarStepSeries {K R : Type*} [CommRing R] (rW : K → ℕ+) :
    PowerSeries.constantCoeff (univarStepSeries (R := R) rW) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, univarStepSeries_def, PowerSeries.coeff_mk]
  have hzero : ∀ k : K, (rW k : ℕ) ≠ 0 := fun k ↦ (rW k).ne_zero
  simp_rw [ite_eq_right_iff.mpr fun h ↦ absurd h (hzero _), finsum_zero]

/-- Under injective `rW`, the degree-`d` coefficient of `univarStepSeries rW` equals `1` when
`rW k₀ = d`. -/
theorem coeff_univarStepSeries_eq_one {K R : Type*} [CommRing R] {rW : K → ℕ+}
    (hinj : Function.Injective rW) {d : ℕ} {k₀ : K} (hk₀ : (rW k₀ : ℕ) = d) :
    PowerSeries.coeff d (univarStepSeries (R := R) rW) = 1 := by
  classical
  rw [univarStepSeries_def, PowerSeries.coeff_mk, finsum_eq_single _ k₀]
  · simp [hk₀]
  · intro k hk
    have hne : (rW k : ℕ) ≠ d := fun h ↦ hk (hinj (PNat.coe_injective (h.trans hk₀.symm)))
    simp [hne]

/-- The degree-`d` coefficient of `univarStepSeries rW` vanishes when no index `k` has
`rW k = d`. -/
theorem coeff_univarStepSeries_eq_zero {K R : Type*} [CommRing R] (rW : K → ℕ+) {d : ℕ}
    (hnone : ∀ k : K, (rW k : ℕ) ≠ d) :
    PowerSeries.coeff d (univarStepSeries (R := R) rW) = 0 := by
  classical
  rw [univarStepSeries_def, PowerSeries.coeff_mk]
  have hzero : ∀ k : K, (if (rW k : ℕ) = d then (1 : R) else 0) = 0 :=
    fun k ↦ by simp [hnone k]
  simp_rw [hzero, finsum_zero]

/-- For finite `K`, `univarStepSeries rW` equals the finite sum `∑ k, X ^ rW k`. -/
theorem univarStepSeries_eq_sum_of_fintype {K R : Type*} [CommRing R] [Fintype K]
    (rW : K → ℕ+) :
    univarStepSeries (R := R) rW = ∑ k : K, (PowerSeries.X : R⟦X⟧) ^ (rW k : ℕ) := by
  classical
  ext d
  rw [univarStepSeries_def, PowerSeries.coeff_mk, finsum_eq_sum_of_fintype, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [PowerSeries.coeff_X_pow, eq_comm]

/-- Evaluates a bivariate formal power series
$G(x, y) \in R\llbracket x \rrbracket\llbracket y \rrbracket$ at $y \mapsto y_0 \in R\llbracket x
\rrbracket$. This gives the exact formal substitution whenever `constantCoeff y₀ = 0`. -/
noncomputable def evalOuter {R : Type*} [CommRing R] (y₀ : R⟦X⟧) (G : (R⟦X⟧)⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ k ∈ Finset.range (n + 1),
    PowerSeries.coeff n (PowerSeries.coeff k G * y₀ ^ k)

/-- Explicit unfolding of `evalOuter`. -/
theorem evalOuter_def {R : Type*} [CommRing R] (y₀ : R⟦X⟧) (G : (R⟦X⟧)⟦X⟧) :
    evalOuter y₀ G = PowerSeries.mk fun n ↦ ∑ k ∈ Finset.range (n + 1),
      PowerSeries.coeff n (PowerSeries.coeff k G * y₀ ^ k) := by
  rfl

@[simp]
theorem coeff_evalOuter {R : Type*} [CommRing R] (y₀ : R⟦X⟧) (G : (R⟦X⟧)⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (evalOuter y₀ G) =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff n (PowerSeries.coeff k G * y₀ ^ k) := by
  rw [evalOuter_def, PowerSeries.coeff_mk]

private theorem coeff_mul_pow_eq_zero_of_lt {R : Type*} [CommRing R] {y₀ : R⟦X⟧}
    (hy₀ : PowerSeries.constantCoeff y₀ = 0) (g : R⟦X⟧) {n k : ℕ} (hnk : n < k) :
    PowerSeries.coeff n (g * y₀ ^ k) = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ij hij ↦ ?_
  have hij' : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
  have hlt : (ij.2 : ℕ∞) < (y₀ ^ k).order :=
    (Nat.cast_lt.mpr (by omega : ij.2 < k)).trans_le
      (PowerSeries.le_order_pow_of_constantCoeff_eq_zero k hy₀)
  rw [PowerSeries.coeff_of_lt_order _ hlt, mul_zero]

private theorem coeff_evalOuter_mul_L {R : Type*} [CommRing R] {y₀ : R⟦X⟧}
    (hy₀ : PowerSeries.constantCoeff y₀ = 0) (G H : (R⟦X⟧)⟦X⟧) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      ∑ ab ∈ Finset.antidiagonal k,
        PowerSeries.coeff n (PowerSeries.coeff ab.1 G * PowerSeries.coeff ab.2 H * y₀ ^ k)) =
      ∑ p ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1),
        PowerSeries.coeff n
          (PowerSeries.coeff p.1 G * y₀ ^ p.1 * (PowerSeries.coeff p.2 H * y₀ ^ p.2)) := by
  rw [Finset.sum_sigma']
  symm
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.range (n + 1) ×ˢ Finset.range (n + 1))
    (p := fun p ↦ p.1 + p.2 ≤ n)]
  have hhi :
      ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p ↦ ¬ p.1 + p.2 ≤ n),
        PowerSeries.coeff n
          (PowerSeries.coeff p.1 G * y₀ ^ p.1 * (PowerSeries.coeff p.2 H * y₀ ^ p.2)) = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    simp only [Finset.mem_filter, not_le] at hp
    rw [show PowerSeries.coeff p.1 G * y₀ ^ p.1 * (PowerSeries.coeff p.2 H * y₀ ^ p.2) =
        (PowerSeries.coeff p.1 G * PowerSeries.coeff p.2 H) * y₀ ^ (p.1 + p.2) by
      rw [pow_add]; ring]
    exact coeff_mul_pow_eq_zero_of_lt hy₀ _ hp.2
  rw [hhi, add_zero]
  refine Finset.sum_bij (fun p _ ↦ ⟨p.1 + p.2, p⟩) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
    (fun ⟨k, ab⟩ hk ↦ ?_) (fun p _ ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
      Finset.mem_antidiagonal.mpr rfl⟩
  · exact congrArg Sigma.snd h
  · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hk
    have hsum : ab.1 + ab.2 = k := hk.2
    refine ⟨ab, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · subst hsum
      rfl
  · simp only
    rw [show PowerSeries.coeff p.1 G * y₀ ^ p.1 * (PowerSeries.coeff p.2 H * y₀ ^ p.2) =
        (PowerSeries.coeff p.1 G * PowerSeries.coeff p.2 H) * y₀ ^ (p.1 + p.2) by
      rw [pow_add]; ring]

private theorem coeff_evalOuter_mul_R {R : Type*} [CommRing R] {y₀ : R⟦X⟧}
    (hy₀ : PowerSeries.constantCoeff y₀ = 0) (G H : (R⟦X⟧)⟦X⟧) (n : ℕ) :
    (∑ ij ∈ Finset.antidiagonal n,
      ∑ a ∈ Finset.range (ij.1 + 1), ∑ b ∈ Finset.range (ij.2 + 1),
        PowerSeries.coeff ij.1 (PowerSeries.coeff a G * y₀ ^ a) *
          PowerSeries.coeff ij.2 (PowerSeries.coeff b H * y₀ ^ b)) =
      ∑ p ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1),
        PowerSeries.coeff n
          (PowerSeries.coeff p.1 G * y₀ ^ p.1 * (PowerSeries.coeff p.2 H * y₀ ^ p.2)) := by
  have hswap : ∀ ij ∈ Finset.antidiagonal n,
      (∑ a ∈ Finset.range (ij.1 + 1), ∑ b ∈ Finset.range (ij.2 + 1),
        PowerSeries.coeff ij.1 (PowerSeries.coeff a G * y₀ ^ a) *
          PowerSeries.coeff ij.2 (PowerSeries.coeff b H * y₀ ^ b)) =
        ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
          PowerSeries.coeff ij.1 (PowerSeries.coeff a G * y₀ ^ a) *
            PowerSeries.coeff ij.2 (PowerSeries.coeff b H * y₀ ^ b) := by
    intro ij hij
    have hij' : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
    rw [← Finset.sum_subset (Finset.range_mono (by omega : ij.1 + 1 ≤ n + 1))]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      refine Finset.sum_subset (Finset.range_mono (by omega : ij.2 + 1 ≤ n + 1))
        fun b hb hbn ↦ ?_
      simp only [Finset.mem_range, not_lt] at hb hbn
      rw [coeff_mul_pow_eq_zero_of_lt hy₀ _ hbn, mul_zero]
    · intro a ha han
      simp only [Finset.mem_range, not_lt] at ha han
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [coeff_mul_pow_eq_zero_of_lt hy₀ _ han, zero_mul]
  rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.antidiagonal n)]
  rw [← Finset.sum_product']
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← PowerSeries.coeff_mul]

/-- When `constantCoeff y₀ = 0`, `evalOuter y₀` is a ring homomorphism `(R⟦X⟧)⟦X⟧ →+* R⟦X⟧`. -/
noncomputable def evalOuterHom {R : Type*} [CommRing R] (y₀ : R⟦X⟧)
    (hy₀ : PowerSeries.constantCoeff y₀ = 0) : (R⟦X⟧)⟦X⟧ →+* R⟦X⟧ where
  toFun := evalOuter y₀
  map_one' := PowerSeries.ext fun n ↦ by
    rw [coeff_evalOuter, Finset.sum_eq_single 0]
    · simp
    · intro k _ hk
      simp [PowerSeries.coeff_one, hk]
    · simp
  map_mul' G H := PowerSeries.ext fun n ↦ by
    have hmul : ∀ k, PowerSeries.coeff k (G * H) * y₀ ^ k =
        ∑ ab ∈ Finset.antidiagonal k,
          PowerSeries.coeff ab.1 G * PowerSeries.coeff ab.2 H * y₀ ^ k := fun k ↦ by
      rw [PowerSeries.coeff_mul, Finset.sum_mul]
    rw [coeff_evalOuter, PowerSeries.coeff_mul]
    simp_rw [coeff_evalOuter, hmul, map_sum, Finset.sum_mul, Finset.mul_sum]
    rw [coeff_evalOuter_mul_L hy₀ G H n, ← coeff_evalOuter_mul_R hy₀ G H n]
  map_zero' := PowerSeries.ext fun n ↦ by simp
  map_add' G H := PowerSeries.ext fun n ↦ by
    simp only [coeff_evalOuter, map_add, add_mul, Finset.sum_add_distrib]

@[simp]
theorem evalOuterHom_apply {R : Type*} [CommRing R] (y₀ : R⟦X⟧)
    (hy₀ : PowerSeries.constantCoeff y₀ = 0) (G : (R⟦X⟧)⟦X⟧) :
    evalOuterHom y₀ hy₀ G = evalOuter y₀ G := by
  rfl

@[simp]
theorem evalOuter_C {R : Type*} [CommRing R] (y₀ : R⟦X⟧) (f : R⟦X⟧) :
    evalOuter y₀ (PowerSeries.C f) = f := PowerSeries.ext fun n ↦ by
  rw [coeff_evalOuter, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    simp [PowerSeries.coeff_C, hk]
  · simp

@[simp]
theorem evalOuter_X {R : Type*} [CommRing R] (y₀ : R⟦X⟧) (hy₀ : PowerSeries.constantCoeff y₀ = 0) :
    evalOuter y₀ (PowerSeries.X : (R⟦X⟧)⟦X⟧) = y₀ := by
  ext n
  rw [coeff_evalOuter]
  cases n with
  | zero => simp [hy₀]
  | succ m =>
    rw [Finset.sum_eq_single 1]
    · simp
    · intro k _ hk
      simp [PowerSeries.coeff_X, hk]
    · simp

/-- If every `y`-coefficient of `G` has zero `x`-constant term, then `evalOuter y₀ G` has zero
constant term. -/
theorem constantCoeff_evalOuter {R : Type*} [CommRing R] (y₀ : R⟦X⟧) {G : (R⟦X⟧)⟦X⟧}
    (hG : ∀ k, PowerSeries.constantCoeff (PowerSeries.coeff k G) = 0) :
    PowerSeries.constantCoeff (evalOuter y₀ G) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_evalOuter,
    Finset.range_one, Finset.sum_singleton, pow_zero, mul_one,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact hG 0

/-- When `constantCoeff y₀ = 0` and `(r, s)` is injective, evaluating `bivariateStepSeries r s`
at `y₀` matches the finite truncated sum over `B` up to degree `n`. -/
theorem coeff_evalOuter_bivariate_trunc {I R : Type*} [CommRing R]
    {r : I → ℕ+} {s : I → ℕ} (hinj : Function.Injective fun i ↦ (r i, s i))
    {y₀ : R⟦X⟧} (hy₀ : PowerSeries.constantCoeff y₀ = 0) {n : ℕ}
    {B : Finset (ℕ × ℕ)}
    (hB : ∀ dk : ℕ × ℕ, dk ∈ B ↔
      1 ≤ dk.1 ∧ dk.1 ≤ n ∧ dk.2 ≤ n ∧ ((dk.1 : ℤ), (dk.2 : ℤ)) ∈ stepSetU r s)
    {m : ℕ} (hm : m ≤ n) :
    PowerSeries.coeff m (evalOuter y₀ (bivariateStepSeries r s)) =
      PowerSeries.coeff m (∑ dk ∈ B, (PowerSeries.X : R⟦X⟧) ^ dk.1 * y₀ ^ dk.2) := by
  classical
  rw [coeff_evalOuter, map_sum]
  have hstep1 :
      (∑ k ∈ Finset.range (m + 1),
        PowerSeries.coeff m (PowerSeries.coeff k (bivariateStepSeries (R := R) r s) * y₀ ^ k)) =
      ∑ k ∈ Finset.range (m + 1), ∑ d ∈ Finset.Icc 1 m,
        (if ((d : ℤ), (k : ℤ)) ∈ stepSetU r s then (1 : R) else 0) *
          PowerSeries.coeff (m - d) (y₀ ^ k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun d e ↦ PowerSeries.coeff d (PowerSeries.coeff k (bivariateStepSeries (R := R) r s)) *
        PowerSeries.coeff e (y₀ ^ k)),
      Finset.sum_range_succ', PowerSeries.coeff_zero_eq_constantCoeff,
      constantCoeff_coeff_bivariateStepSeries, zero_mul, add_zero]
    symm
    refine Finset.sum_bij (fun d _ ↦ d - 1) (fun d hd ↦ ?_) (fun d₁ hd₁ d₂ hd₂ h ↦ ?_)
      (fun d hd ↦ ?_) (fun d hd ↦ ?_)
    · simp only [Finset.mem_Icc] at hd
      exact Finset.mem_range.mpr (by omega)
    · simp only [Finset.mem_Icc] at hd₁ hd₂
      omega
    · simp only [Finset.mem_range] at hd
      exact ⟨d + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
    · have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hd_eq : d - 1 + 1 = d := Nat.sub_add_cancel hd1
      by_cases hmem : ((d : ℤ), (k : ℤ)) ∈ stepSetU r s
      · obtain ⟨i, hi⟩ := mem_stepSetU_iff.mp hmem
        have h1 : (r i : ℕ) = d := by have := congrArg Prod.fst hi; omega
        have h2 : s i = k := by have := congrArg Prod.snd hi; omega
        rw [hd_eq, coeff_coeff_bivariateStepSeries_eq_one hinj ⟨h1, h2⟩, ite_eq_left_iff.mpr fun h ↦
          absurd hmem h]
      · have hnone : ∀ i : I, ¬ ((r i : ℕ) = d ∧ s i = k) := fun i _ ↦
          hmem (mem_stepSetU_iff.mpr ⟨i, Prod.ext (by omega) (by omega)⟩)
        rw [hd_eq, coeff_coeff_bivariateStepSeries_eq_zero r s hnone, zero_mul,
          ite_eq_right_iff.mpr fun h ↦ absurd h hmem, zero_mul]
  rw [hstep1]
  have hstep2 :
      (∑ dk ∈ B, PowerSeries.coeff m ((PowerSeries.X : R⟦X⟧) ^ dk.1 * y₀ ^ dk.2)) =
        ∑ dk ∈ B.filter (fun dk ↦ dk.1 ≤ m ∧ dk.2 ≤ m),
          PowerSeries.coeff (m - dk.1) (y₀ ^ dk.2) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := B) (p := fun dk ↦ dk.1 ≤ m ∧ dk.2 ≤ m)]
    have hzero :
        ∑ dk ∈ B.filter (fun dk ↦ ¬ (dk.1 ≤ m ∧ dk.2 ≤ m)),
          PowerSeries.coeff m ((PowerSeries.X : R⟦X⟧) ^ dk.1 * y₀ ^ dk.2) = 0 := by
      refine Finset.sum_eq_zero fun dk hdk ↦ ?_
      simp only [Finset.mem_filter] at hdk
      rw [PowerSeries.coeff_X_pow_mul']
      split_ifs with hle
      · have hgt : m - dk.1 < dk.2 := by
          have := (hB dk).mp hdk.1
          omega
        exact PowerSeries.coeff_of_lt_order _
          ((Nat.cast_lt.mpr hgt).trans_le (PowerSeries.le_order_pow_of_constantCoeff_eq_zero _ hy₀))
      · rfl
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun dk hdk ↦ ?_
    simp only [Finset.mem_filter] at hdk
    rw [PowerSeries.coeff_X_pow_mul', ite_eq_left_iff.mpr fun h ↦ absurd hdk.2.1 h]
  rw [hstep2]
  have hstep1' :
      (∑ k ∈ Finset.range (m + 1), ∑ d ∈ Finset.Icc 1 m,
        (if ((d : ℤ), (k : ℤ)) ∈ stepSetU r s then (1 : R) else 0) *
          PowerSeries.coeff (m - d) (y₀ ^ k)) =
      ∑ k ∈ Finset.range (m + 1), ∑ d ∈ (Finset.Icc 1 m).filter
        (fun d : ℕ ↦ ((d : ℤ), (k : ℤ)) ∈ stepSetU r s),
          PowerSeries.coeff (m - d) (y₀ ^ k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.Icc 1 m)
      (p := fun d : ℕ ↦ ((d : ℤ), (k : ℤ)) ∈ stepSetU r s)]
    have hzero :
        ∑ d ∈ (Finset.Icc 1 m).filter (fun d : ℕ ↦ ((d : ℤ), (k : ℤ)) ∉ stepSetU r s),
          (if ((d : ℤ), (k : ℤ)) ∈ stepSetU r s then (1 : R) else 0) *
            PowerSeries.coeff (m - d) (y₀ ^ k) = 0 := by
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      simp [(Finset.mem_filter.mp hd).2]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    simp [(Finset.mem_filter.mp hd).2]
  rw [hstep1', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
    (fun dk hdk ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc] at hp
    refine Finset.mem_filter.mpr ⟨(hB (p.2, p.1)).mpr ?_, ?_⟩
    · exact ⟨hp.2.1.1, by omega, by omega, hp.2.2⟩
    · exact ⟨hp.2.1.2, by omega⟩
  · exact Sigma.ext (Prod.mk.inj h).2 (heq_of_eq (Prod.mk.inj h).1)
  · simp only [Finset.mem_filter] at hdk
    have hdkB := (hB dk).mp hdk.1
    refine ⟨⟨dk.2, dk.1⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨by omega, ⟨hdkB.1, hdk.2.1⟩, hdkB.2.2.2⟩

/-- Evaluates $G(1, y) \in R\llbracket y \rrbracket$ by summing coefficient polynomials in `x`
along each $y$-degree `k`. -/
noncomputable def evalFstOne {R : Type*} [CommRing R] (G : (R⟦X⟧)⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun k ↦ ∑ᶠ d : ℕ, PowerSeries.coeff d (PowerSeries.coeff k G)

/-- Explicit unfolding of `evalFstOne`. -/
theorem evalFstOne_def {R : Type*} [CommRing R] (G : (R⟦X⟧)⟦X⟧) :
    evalFstOne G =
      PowerSeries.mk fun k ↦ ∑ᶠ d : ℕ, PowerSeries.coeff d (PowerSeries.coeff k G) := by
  rfl

@[simp]
theorem coeff_evalFstOne {R : Type*} [CommRing R] (G : (R⟦X⟧)⟦X⟧) (k : ℕ) :
    PowerSeries.coeff k (evalFstOne G) = ∑ᶠ d : ℕ, PowerSeries.coeff d (PowerSeries.coeff k G) := by
  rw [evalFstOne_def, PowerSeries.coeff_mk]

/-- When `∀ j, rV j = 1` and `(rV, sV)` is injective, the degree-`k` coefficient of
`evalFstOne (bivariateStepSeries rV sV)` equals `1` if `sV j₀ = k`. -/
theorem coeff_evalFstOne_bivariateStepSeries_eq_one {J R : Type*} [CommRing R]
    {rV : J → ℕ+} {sV : J → ℕ} (hrV : ∀ j, rV j = 1)
    (hinj : Function.Injective fun j ↦ (rV j, sV j)) {k : ℕ} {j₀ : J} (hj₀ : sV j₀ = k) :
    PowerSeries.coeff k (evalFstOne (bivariateStepSeries (R := R) rV sV)) = 1 := by
  rw [coeff_evalFstOne, finsum_eq_single _ 1]
  · exact coeff_coeff_bivariateStepSeries_eq_one hinj ⟨by simp [hrV j₀], hj₀⟩
  · intro d hd
    refine coeff_coeff_bivariateStepSeries_eq_zero rV sV fun j h ↦ hd ?_
    rw [← h.1, hrV j, PNat.val_ofNat]

/-- The degree-`k` coefficient of `evalFstOne (bivariateStepSeries rV sV)` vanishes when no
index `j` satisfies `sV j = k`. -/
theorem coeff_evalFstOne_bivariateStepSeries_eq_zero {J R : Type*} [CommRing R]
    {rV : J → ℕ+} {sV : J → ℕ} (k : ℕ) (hnone : ∀ j : J, sV j ≠ k) :
    PowerSeries.coeff k (evalFstOne (bivariateStepSeries (R := R) rV sV)) = 0 := by
  rw [coeff_evalFstOne]
  have hzero : ∀ d : ℕ,
      PowerSeries.coeff d (PowerSeries.coeff k (bivariateStepSeries (R := R) rV sV)) = 0 :=
    fun d ↦ coeff_coeff_bivariateStepSeries_eq_zero rV sV fun j h ↦ hnone j h.2
  simp_rw [hzero, finsum_zero]

/-- When `∀ j, rV j = 1` and `(rV, sV)` is injective, the `k`-th `y`-coefficient of
`bivariateStepSeries rV sV` factors as
`C (coeff k (evalFstOne (bivariateStepSeries rV sV))) * X`. -/
theorem bivariateStepSeries_coeff_eq_C_mul_X_of_fst_eq_one {J R : Type*} [CommRing R]
    {rV : J → ℕ+} {sV : J → ℕ} (hrV : ∀ j, rV j = 1)
    (hinj : Function.Injective fun j ↦ (rV j, sV j)) (k : ℕ) :
    PowerSeries.coeff k (bivariateStepSeries (R := R) rV sV) =
      PowerSeries.C (PowerSeries.coeff k (evalFstOne (bivariateStepSeries (R := R) rV sV))) *
        PowerSeries.X := by
  classical
  ext d
  rcases d with _ | _ | d
  · simp
  · rw [mul_comm, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.constantCoeff_C]
    by_cases h : ∃ j : J, sV j = k
    · obtain ⟨j₀, hj₀⟩ := h
      rw [coeff_coeff_bivariateStepSeries_eq_one hinj ⟨by simp [hrV j₀], hj₀⟩,
        coeff_evalFstOne_bivariateStepSeries_eq_one hrV hinj hj₀]
    · push Not at h
      rw [coeff_coeff_bivariateStepSeries_eq_zero rV sV fun j hj ↦ h j hj.2,
        coeff_evalFstOne_bivariateStepSeries_eq_zero k h]
  · rw [mul_comm, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_C]
    refine coeff_coeff_bivariateStepSeries_eq_zero rV sV fun j hj ↦ ?_
    have := hj.1
    rw [hrV j, PNat.val_ofNat] at this
    omega

private lemma inv_one_sub_X_eq_mk_one : (1 - (PowerSeries.X : ℂ⟦X⟧))⁻¹ = PowerSeries.mk 1 := by
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp)]
  exact PowerSeries.mk_one_mul_one_sub_eq_one ℂ

private lemma coeff_inv_one_sub_X_pow (d m : ℕ) :
    PowerSeries.coeff m ((1 - (PowerSeries.X : ℂ⟦X⟧))⁻¹ ^ (d + 1)) =
      ((Nat.choose (d + m) d : ℕ) : ℂ) := by
  rw [inv_one_sub_X_eq_mk_one, PowerSeries.mk_one_pow_eq_mk_choose_add, PowerSeries.coeff_mk]

/-- Closed-form generating series for constant weight `f ≡ 1`:
`weightSeries (fun _ ↦ 1) = PowerSeries.mk 1`. -/
theorem weightSeries_const_one_eq_mk_one :
    weightSeries (fun _ : ℕ+ ↦ (1 : ℂ)) = PowerSeries.mk 1 := by
  ext (_ | n) <;> simp

/-- Closed-form generating series for constant weight `f ≡ 1`:
`weightSeries (fun _ ↦ 1) = (1 - X)⁻¹`. -/
theorem weightSeries_const_one :
    weightSeries (fun _ : ℕ+ ↦ (1 : ℂ)) = (1 - (PowerSeries.X : ℂ⟦X⟧))⁻¹ := by
  rw [inv_one_sub_X_eq_mk_one, weightSeries_const_one_eq_mk_one]

/-- Closed-form generating series for linear weight `f ℓ = m * ℓ`. -/
theorem weightSeries_mul_id (m : ℂ) :
    weightSeries (fun ℓ : ℕ+ ↦ m * (ℓ : ℂ)) =
      1 + PowerSeries.C m * PowerSeries.X * (1 - (PowerSeries.X : ℂ⟦X⟧))⁻¹ ^ 2 := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_succ_weightSeries, map_add, PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero n), zero_add, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, coeff_inv_one_sub_X_pow 1 n, Nat.choose_one_right]
    simp [add_comm]

/-- Closed-form generating series for `f ℓ = ℓ`:
`weightSeries (fun ℓ ↦ ℓ) = (1 - X + X^2) * (1 - X)⁻¹ ^ 2`. -/
theorem weightSeries_id :
    weightSeries (fun ℓ : ℕ+ ↦ (ℓ : ℂ)) =
      (1 - PowerSeries.X + PowerSeries.X ^ 2) * (1 - (PowerSeries.X : ℂ⟦X⟧))⁻¹ ^ 2 := by
  have h1 : weightSeries (fun ℓ : ℕ+ ↦ (ℓ : ℂ)) =
      1 + PowerSeries.X * (1 - (PowerSeries.X : ℂ⟦X⟧))⁻¹ ^ 2 := by
    simpa using weightSeries_mul_id 1
  have hcancel : (1 - (PowerSeries.X : ℂ⟦X⟧)) ^ 2 * (1 - (PowerSeries.X : ℂ⟦X⟧))⁻¹ ^ 2 = 1 := by
    rw [← mul_pow, PowerSeries.mul_inv_cancel _ (by simp), one_pow]
  calc weightSeries (fun ℓ : ℕ+ ↦ (ℓ : ℂ))
      = (1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X)⁻¹ ^ 2 +
          PowerSeries.X * (1 - PowerSeries.X)⁻¹ ^ 2 := by rw [h1, hcancel]
    _ = (1 - PowerSeries.X + PowerSeries.X ^ 2) * (1 - (PowerSeries.X : ℂ⟦X⟧))⁻¹ ^ 2 := by ring

/-- Closed-form generating series for `f ℓ = 1 + m * ℓ`. -/
theorem weightSeries_one_add_mul_id (m : ℂ) :
    weightSeries (fun ℓ : ℕ+ ↦ 1 + m * (ℓ : ℂ)) =
      (1 + PowerSeries.C (m - 1) * PowerSeries.X) * (1 - (PowerSeries.X : ℂ⟦X⟧))⁻¹ ^ 2 := by
  have h1 : (1 - (PowerSeries.X : ℂ⟦X⟧)) * (1 - (PowerSeries.X : ℂ⟦X⟧))⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  have hsplit :
      (1 + PowerSeries.C (m - 1) * PowerSeries.X) * (1 - (PowerSeries.X : ℂ⟦X⟧))⁻¹ ^ 2 =
        (1 - PowerSeries.X)⁻¹ +
          PowerSeries.C m * PowerSeries.X * (1 - (PowerSeries.X : ℂ⟦X⟧))⁻¹ ^ 2 := by
    have hcalc : (1 + PowerSeries.C (m - 1) * PowerSeries.X) * (1 - PowerSeries.X)⁻¹ ^ 2 =
        ((1 - PowerSeries.X) + PowerSeries.C m * PowerSeries.X) *
          (1 - PowerSeries.X)⁻¹ ^ 2 := by
      rw [map_sub, map_one]; ring
    have hmul' : (1 - (PowerSeries.X : ℂ⟦X⟧)) * ((1 - (PowerSeries.X : ℂ⟦X⟧))⁻¹ ^ 2) =
        (1 - (PowerSeries.X : ℂ⟦X⟧))⁻¹ := by
      rw [sq, ← mul_assoc, h1, one_mul]
    rw [hcalc, add_mul, hmul']
  rw [hsplit]
  ext n
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_succ_weightSeries, map_add,
      show (1 - (PowerSeries.X : ℂ⟦X⟧))⁻¹ ^ 2 = (1 - (PowerSeries.X : ℂ⟦X⟧))⁻¹ ^ (1 + 1) by rfl]
    nth_rw 1 [show (1 - (PowerSeries.X : ℂ⟦X⟧))⁻¹ =
        (1 - (PowerSeries.X : ℂ⟦X⟧))⁻¹ ^ (0 + 1) by simp]
    rw [coeff_inv_one_sub_X_pow 0 (n + 1), Nat.choose_zero_right, Nat.cast_one, mul_assoc,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, coeff_inv_one_sub_X_pow 1 n,
      Nat.choose_one_right]
    simp [add_comm]

/-- Closed-form generating series for `f ℓ = 1 + ℓ`:
`weightSeries (fun ℓ ↦ 1 + ℓ) = (1 - X)⁻¹ ^ 2`. -/
theorem weightSeries_one_add_id :
    weightSeries (fun ℓ : ℕ+ ↦ 1 + (ℓ : ℂ)) = (1 - (PowerSeries.X : ℂ⟦X⟧))⁻¹ ^ 2 := by
  simpa using weightSeries_one_add_mul_id 1

/-- Closed-form generating series for `f ℓ = 1 + 2 * ℓ`:
`weightSeries (fun ℓ ↦ 1 + 2 * ℓ) = (1 + X) * (1 - X)⁻¹ ^ 2`. -/
theorem weightSeries_one_add_two_mul_id :
    weightSeries (fun ℓ : ℕ+ ↦ 1 + 2 * (ℓ : ℂ)) =
      (1 + PowerSeries.X) * (1 - (PowerSeries.X : ℂ⟦X⟧))⁻¹ ^ 2 := by
  rw [weightSeries_one_add_mul_id 2,
    show (2 : ℂ) - 1 = 1 from by rw [← one_add_one_eq_two, add_sub_cancel_right],
    map_one, one_mul]

end GeneratingFunctions

end Papers.arxiv_2501_01152
