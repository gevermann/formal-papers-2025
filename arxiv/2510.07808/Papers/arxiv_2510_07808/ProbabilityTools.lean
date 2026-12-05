module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Grier, Daniel M. Kane, Jackson
   Morris, Anthony Ostuni, Kewen Wu, "Quantum Advantage from Sampling Shallow Circuits: Beyond
   Hardness of Marginals", arXiv:2510.07808, https://arxiv.org/abs/2510.07808. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Basic.Complex.Basic
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Filter
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.StatisticalDistance.Coupling
import CslibFrontier.Probability.StatisticalDistance.Event
import CslibFrontier.Probability.StatisticalDistance.OptimalCoupling
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probability and Concentration Preliminaries

This module proves the probabilistic tools from Section 3 of `arXiv:2510.07808` unconditionally
under standard Lean axioms, building on `Cslib.Probability.PMF`:

## Main definitions

* `expectReal`, `expectComplex`: finite real and complex expectations under a `PMF`.

## Main results

* `chernoff_lower_tail` (`fct:chernoff`): multiplicative Chernoff lower-tail bound for sums of
  independent `[0, 1]`-valued random variables.
* `tvDist_eq_sSup_event`, `tvDist_eq_sInf_coupling`, `prob_eq_le_one_sub_dist` (`fct:tvdist`):
  event-supremum and optimal-coupling characterizations of total variation distance.
* `tvDist_product_lower_bound` (`lem:tvdist_after_product`): heterogeneous product total variation
  lower bound `1 - 2 exp (-ε² b / 2)` (Kane–Ostuni–Wu, STOC 2024, Lemma 4.2).
* `tvDist_mixture_of_tv_or_expect` (`lem:tvdist_after_conditioning`): mixture lower bound from
  either large total variation or potential gap (Kane–Ostuni–Wu, STOC 2025, Lemma 4.7).
* `tvDist_filter_le`, `tvDist_map_filter_le` (`fct:mult_apx`): conditioning stability of total
  variation distance.
-/

public section

namespace Papers.arxiv_2510_07808

open Cslib.Probability.PMF
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF

/-! ### Helper Lemmas on `PMF.toOuterMeasure` -/

private theorem toOuterMeasure_toReal_mono' {α : Type*} (p : PMF α) {s t : Set α} (h : s ⊆ t) :
    (p.toOuterMeasure s).toReal ≤ (p.toOuterMeasure t).toReal :=
  ENNReal.toReal_mono (toOuterMeasure_ne_top p t) (MeasureTheory.measure_mono h)

private theorem toOuterMeasure_toReal_le_one' {α : Type*} (p : PMF α) (s : Set α) :
    (p.toOuterMeasure s).toReal ≤ 1 := by
  simpa only [ENNReal.toReal_one] using
    ENNReal.toReal_mono ENNReal.one_ne_top (toOuterMeasure_le_one p s)

/-! ### Finite Real and Complex Expectations -/

/-- Expectation of a real-valued function under a finite `PMF`. -/
noncomputable def expectReal {α : Type*} [Fintype α] (μ : PMF α) (f : α → ℝ) : ℝ :=
  ∑ a : α, (μ a).toReal * f a

theorem expectReal_eq {α : Type*} [Fintype α] (μ : PMF α) (f : α → ℝ) :
    expectReal μ f = ∑ a : α, (μ a).toReal * f a := by
  rfl

/-- Expectation of a complex-valued function under a finite `PMF`. -/
noncomputable def expectComplex {α : Type*} [Fintype α] (μ : PMF α) (f : α → ℂ) : ℂ :=
  ∑ a : α, ((μ a).toReal : ℂ) * f a

theorem expectComplex_eq {α : Type*} [Fintype α] (μ : PMF α) (f : α → ℂ) :
    expectComplex μ f = ∑ a : α, ((μ a).toReal : ℂ) * f a := by
  rfl

/-- Pushforward of real expectation along `PMF.map`. -/
theorem expectReal_map {α β : Type*} [Fintype α] [Fintype β]
    (μ : PMF α) (g : α → β) (f : β → ℝ) :
    expectReal (μ.map g) f = expectReal μ (f ∘ g) :=
  sum_map_mul μ g f

/-- Law of total expectation for `expectReal` under `PMF.bind`. -/
theorem expectReal_bind {α β : Type*} [Fintype α] [Fintype β]
    (μ : PMF α) (K : α → PMF β) (f : β → ℝ) :
    expectReal (μ.bind K) f = expectReal μ (fun a ↦ expectReal (K a) f) :=
  sum_bind_mul μ K f

/-- Monotonicity of `expectReal`. -/
theorem expectReal_mono {α : Type*} [Fintype α] (μ : PMF α) {f g : α → ℝ}
    (h : ∀ a, f a ≤ g a) : expectReal μ f ≤ expectReal μ g :=
  Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (h a) ENNReal.toReal_nonneg

/-- Constant expectation equals the constant. -/
theorem expectReal_const {α : Type*} [Fintype α] (μ : PMF α) (c : ℝ) :
    expectReal μ (fun _ ↦ c) = c := by
  simp [expectReal, ← Finset.sum_mul, sum_toReal]

/-- Linearity of `expectReal` under subtraction. -/
theorem expectReal_sub {α : Type*} [Fintype α] (μ : PMF α) (f g : α → ℝ) :
    expectReal μ (fun a ↦ f a - g a) = expectReal μ f - expectReal μ g := by
  simp [expectReal, mul_sub, Finset.sum_sub_distrib]

/-- Real part of `expectComplex` equals `expectReal` of the real part. -/
theorem re_expectComplex {α : Type*} [Fintype α] (μ : PMF α) (f : α → ℂ) :
    (expectComplex μ f).re = expectReal μ (fun a ↦ (f a).re) := by
  simp [expectComplex, expectReal]

/-- Triangle inequality for `expectComplex`: `‖𝔼[f]‖ ≤ 𝔼[‖f‖]`. -/
theorem norm_expectComplex_le {α : Type*} [Fintype α] (μ : PMF α) (f : α → ℂ) :
    ‖expectComplex μ f‖ ≤ expectReal μ (fun a ↦ ‖f a‖) := by
  calc ‖∑ a : α, ((μ a).toReal : ℂ) * f a‖
      ≤ ∑ a : α, ‖((μ a).toReal : ℂ) * f a‖ := norm_sum_le _ _
    _ = ∑ a : α, (μ a).toReal * ‖f a‖ := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]

/-- Pushforward of `expectComplex` along `PMF.map`. -/
theorem expectComplex_map {α β : Type*} [Fintype α] [Fintype β]
    (μ : PMF α) (g : α → β) (f : β → ℂ) :
    expectComplex (μ.map g) f = expectComplex μ (f ∘ g) := by
  classical
  simp only [expectComplex, map_apply_toReal, Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single (g a)]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Law of total expectation for `expectComplex` under `PMF.bind`. -/
theorem expectComplex_bind {α β : Type*} [Fintype α] [Fintype β]
    (μ : PMF α) (K : α → PMF β) (f : β → ℂ) :
    expectComplex (μ.bind K) f = expectComplex μ (fun a ↦ expectComplex (K a) f) := by
  simp only [expectComplex, bind_apply_toReal, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Expectation of a product of independent coordinate functions factors into the product of
expectations. -/
theorem expectComplex_pi_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (f : ∀ i, α i → ℂ) :
    expectComplex (pi p) (fun ω ↦ ∏ i, f i (ω i)) =
      ∏ i, expectComplex (p i) (f i) := by
  simp only [expectComplex]
  have hprod (ω : ∀ i, α i) :
      ((pi p ω).toReal : ℂ) = ∏ i, ((p i (ω i)).toReal : ℂ) := by
    rw [pi_apply, ENNReal.toReal_prod, Complex.ofReal_prod]
  simp_rw [hprod, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun i a ↦ ((p i a).toReal : ℂ) * f i a).symm

/-- For `[0, M]`-valued functions, `𝔼_Q[f] - 𝔼_P[f] ≤ M · dist P Q`. -/
theorem expectReal_sub_le_mul_dist {α : Type*} [Fintype α] (P Q : PMF α) (f : α → ℝ)
    {M : ℝ} (hf0 : ∀ a, 0 ≤ f a) (hfM : ∀ a, f a ≤ M) :
    expectReal Q f - expectReal P f ≤ M * dist P Q := by
  classical
  have hM : 0 ≤ M := by
    obtain ⟨a, _⟩ := P.support_nonempty
    exact (hf0 a).trans (hfM a)
  rw [expectReal, expectReal, ← Finset.sum_sub_distrib, dist_comm, dist_eq_sum_filter_lt,
    Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [← sub_mul]
  split_ifs with hlt
  · have hpos : 0 ≤ (Q a).toReal - (P a).toReal := sub_nonneg.mpr hlt.le
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hfM a) hpos
  · have hnp : (Q a).toReal - (P a).toReal ≤ 0 := sub_nonpos.mpr (not_lt.mp hlt)
    exact mul_nonpos_of_nonpos_of_nonneg hnp (hf0 a)

/-! ### Fact 3.1: Multiplicative Chernoff Lower Tail -/

private theorem exp_neg_le_one_sub_add_half_sq {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  have hquad : 1 + t + t ^ 2 / 2 ≤ Real.exp t := by
    have h := Real.sum_le_exp_of_nonneg ht 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at h
    linarith
  have hpos : 0 < 1 + t + t ^ 2 / 2 := by positivity
  have hprod : 1 ≤ (1 + t + t ^ 2 / 2) * (1 - t + t ^ 2 / 2) := by
    have h4 : 0 ≤ t ^ 4 := by positivity
    nlinarith [show (1 + t + t ^ 2 / 2) * (1 - t + t ^ 2 / 2) = 1 + t ^ 4 / 4 by ring]
  calc Real.exp (-t)
      = (Real.exp t)⁻¹ := Real.exp_neg t
    _ ≤ (1 + t + t ^ 2 / 2)⁻¹ := inv_anti₀ hpos hquad
    _ ≤ 1 - t + t ^ 2 / 2 := (inv_le_iff_one_le_mul₀' hpos).mpr hprod

private theorem exp_neg_mul_le_linear {t x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (-t * x) ≤ 1 - (1 - Real.exp (-t)) * x := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-t))
    (show 0 ≤ 1 - x by linarith) hx0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have harg : x * -t = -t * x := by ring
  rw [harg] at hconv
  linarith

/-- **Chernoff's Inequality (lower tail)** (`fct:chernoff`): for independent `[0, 1]`-valued
random variables `X_i` under `pi p` with `μ = ∑ i, 𝔼[X_i]` and `δ ≥ 0`,
`Pr[∑ X_i ≤ (1 - δ) μ] ≤ exp (-δ² μ / 2)`. -/
theorem chernoff_lower_tail {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (X : ∀ i, α i → ℝ)
    (hX : ∀ i a, X i a ∈ Set.Icc (0 : ℝ) 1) {δ : ℝ} (hδ0 : 0 ≤ δ) :
    let μ := ∑ i, expectReal (p i) (X i)
    ((pi p).toOuterMeasure {ω | ∑ i, X i (ω i) ≤ (1 - δ) * μ}).toReal ≤
      Real.exp (-(δ ^ 2 * μ / 2)) := by
  classical
  intro μ
  have hμ_nn : 0 ≤ μ := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun a _ ↦
    mul_nonneg ENNReal.toReal_nonneg (hX i a).1
  have hmgf_coord (i : ι) :
      ∑ a : α i, (p i a).toReal * Real.exp (-δ * X i a) ≤
        Real.exp (-(1 - Real.exp (-δ)) * expectReal (p i) (X i)) := by
    calc ∑ a : α i, (p i a).toReal * Real.exp (-δ * X i a)
        ≤ ∑ a : α i, (p i a).toReal * (1 - (1 - Real.exp (-δ)) * X i a) :=
          Finset.sum_le_sum fun a _ ↦
            mul_le_mul_of_nonneg_left (exp_neg_mul_le_linear (hX i a).1 (hX i a).2)
              ENNReal.toReal_nonneg
      _ = 1 - (1 - Real.exp (-δ)) * expectReal (p i) (X i) := by
          simp only [expectReal, mul_sub, mul_one, mul_left_comm _ (1 - Real.exp (-δ)),
            Finset.sum_sub_distrib, sum_toReal, ← Finset.mul_sum]
      _ ≤ Real.exp (-(1 - Real.exp (-δ)) * expectReal (p i) (X i)) := by
          have h := Real.add_one_le_exp (-(1 - Real.exp (-δ)) * expectReal (p i) (X i))
          linarith
  have hmgf_all :
      ∑ ω : ∀ i, α i, (pi p ω).toReal * Real.exp (-δ * ∑ i, X i (ω i)) ≤
        Real.exp (-(1 - Real.exp (-δ)) * μ) := by
    have hfactor :
        ∑ ω : ∀ i, α i, (pi p ω).toReal * Real.exp (-δ * ∑ i, X i (ω i)) =
          ∏ i : ι, ∑ a : α i, (p i a).toReal * Real.exp (-δ * X i a) := by
      have hterm (ω : ∀ i, α i) :
          (pi p ω).toReal * Real.exp (-δ * ∑ i, X i (ω i)) =
            ∏ i : ι, ((p i (ω i)).toReal * Real.exp (-δ * X i (ω i))) := by
        rw [pi_apply, ENNReal.toReal_prod, Finset.mul_sum, Real.exp_sum,
          Finset.prod_mul_distrib]
      simp_rw [hterm]
      exact (Fintype.prod_sum fun i a ↦ (p i a).toReal * Real.exp (-δ * X i a)).symm
    rw [hfactor]
    calc ∏ i : ι, ∑ a : α i, (p i a).toReal * Real.exp (-δ * X i a)
        ≤ ∏ i : ι, Real.exp (-(1 - Real.exp (-δ)) * expectReal (p i) (X i)) := by
          gcongr with i _
          exact hmgf_coord i
      _ = Real.exp (-(1 - Real.exp (-δ)) * μ) := by
          rw [← Real.exp_sum, ← Finset.mul_sum]
  set E : Set (∀ i, α i) := {ω | ∑ i, X i (ω i) ≤ (1 - δ) * μ}
  have hmarkov :
      ((pi p).toOuterMeasure E).toReal * Real.exp (-δ * ((1 - δ) * μ)) ≤
        ∑ ω : ∀ i, α i, (pi p ω).toReal * Real.exp (-δ * ∑ i, X i (ω i)) := by
    rw [toOuterMeasure_apply_toReal, Finset.sum_mul]
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    split_ifs with hω
    · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      exact Real.exp_le_exp.mpr (by nlinarith [Set.mem_ofPred_eq.mp hω])
    · rw [zero_mul]
      exact mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
  have h1 :
      ((pi p).toOuterMeasure E).toReal * Real.exp (-δ * ((1 - δ) * μ)) ≤
        Real.exp (-(1 - Real.exp (-δ)) * μ) :=
    hmarkov.trans hmgf_all
  have h2 :
      ((pi p).toOuterMeasure E).toReal ≤
        Real.exp (-(1 - Real.exp (-δ)) * μ) * Real.exp (δ * ((1 - δ) * μ)) := by
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (δ * ((1 - δ) * μ))).le
    rw [mul_assoc, ← Real.exp_add] at hmul
    simpa using hmul
  rw [← Real.exp_add] at h2
  refine h2.trans (Real.exp_le_exp.mpr ?_)
  have hexp_le : -(1 - Real.exp (-δ)) + δ * (1 - δ) ≤ -(δ ^ 2 / 2) := by
    linarith [exp_neg_le_one_sub_add_half_sq hδ0]
  have hmul_le := mul_le_mul_of_nonneg_right hexp_le hμ_nn
  linarith

/-! ### Fact 3.2: Characterizations of Total Variation Distance -/

/-- Event-supremum characterization of total variation distance (`fct:tvdist`). -/
theorem tvDist_eq_sSup_event {α : Type*} [Fintype α] (P Q : PMF α) :
    dist P Q =
      sSup (Set.range fun E : Set α ↦
        (P.toOuterMeasure E).toReal - (Q.toOuterMeasure E).toReal) := by
  classical
  set S : Set α := {a | (Q a).toReal < (P a).toReal}
  have hS : (P.toOuterMeasure S).toReal - (Q.toOuterMeasure S).toReal = dist P Q := by
    rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, dist_eq_sum_filter_lt,
      ← Finset.sum_sub_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [S, Set.mem_ofPred_eq]
    split_ifs <;> ring
  symm
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨E, rfl⟩
    exact (le_abs_self _).trans (abs_toOuterMeasure_toReal_sub_le_dist P Q E)
  · rw [← hS]
    refine le_csSup ?_ ⟨S, rfl⟩
    refine ⟨dist P Q, ?_⟩
    rintro _ ⟨E, rfl⟩
    exact (le_abs_self _).trans (abs_toOuterMeasure_toReal_sub_le_dist P Q E)

/-- Optimal-coupling characterization of total variation distance (`fct:tvdist`). -/
theorem tvDist_eq_sInf_coupling {α : Type*} [Fintype α] (P Q : PMF α) :
    dist P Q =
      sInf {r : ℝ | ∃ ω : PMF (α × α), ω.map Prod.fst = P ∧ ω.map Prod.snd = Q ∧
        r = (ω.toOuterMeasure {p | p.1 ≠ p.2}).toReal} := by
  obtain ⟨ω₀, h1, h2, h3⟩ := exists_coupling_toReal_eq_dist P Q
  have hmem : dist P Q ∈ {r : ℝ | ∃ ω : PMF (α × α), ω.map Prod.fst = P ∧ ω.map Prod.snd = Q ∧
      r = (ω.toOuterMeasure {p | p.1 ≠ p.2}).toReal} := ⟨ω₀, h1, h2, h3.symm⟩
  have hlb : ∀ r ∈ {r : ℝ | ∃ ω : PMF (α × α), ω.map Prod.fst = P ∧ ω.map Prod.snd = Q ∧
      r = (ω.toOuterMeasure {p | p.1 ≠ p.2}).toReal}, dist P Q ≤ r := by
    rintro r ⟨ω, hfst, hsnd, rfl⟩
    have hc : CoupledWithin P Q (ω.toOuterMeasure {p | p.1 ≠ p.2}) := ⟨ω, hfst, hsnd, le_rfl⟩
    exact hc.dist_le (toOuterMeasure_ne_top _ _)
  symm
  exact le_antisymm (csInf_le ⟨dist P Q, hlb⟩ hmem) (le_csInf ⟨dist P Q, hmem⟩ hlb)

/-- For any coupling `(X, Y)` with marginals `P` and `Q`, `Pr[X = Y] ≤ 1 - dist P Q`. -/
theorem prob_eq_le_one_sub_dist {α : Type*} [Fintype α] {P Q : PMF α}
    (ω : PMF (α × α)) (hfst : ω.map Prod.fst = P) (hsnd : ω.map Prod.snd = Q) :
    (ω.toOuterMeasure {p : α × α | p.1 = p.2}).toReal ≤ 1 - dist P Q := by
  have hc : CoupledWithin P Q (ω.toOuterMeasure {p | p.1 ≠ p.2}) := ⟨ω, hfst, hsnd, le_rfl⟩
  have hdist : dist P Q ≤ (ω.toOuterMeasure {p | p.1 ≠ p.2}).toReal :=
    hc.dist_le (toOuterMeasure_ne_top _ _)
  have hcompl : ({p : α × α | p.1 = p.2} : Set (α × α))ᶜ = {p : α × α | p.1 ≠ p.2} := by
    ext p; simp
  have hsum := toOuterMeasure_toReal_add_compl ω {p : α × α | p.1 = p.2}
  rw [hcompl] at hsum
  linarith

/-! ### Lemma 3.3: Total Variation Distance of Heterogeneous Products -/

/-- **Product lower bound for total variation distance** (`lem:tvdist_after_product`,
Kane–Ostuni–Wu, STOC 2024, Lemma 4.2): if the marginals of `P` and `W` on a coordinate
set `B` are product distributions whose single-coordinate marginals are all at distance at least
`ε ≥ 0`, then `dist P W ≥ 1 - 2 exp (-ε² |B| / 2)`. -/
theorem tvDist_product_lower_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (P W : PMF (∀ i, α i)) (B : Finset ι)
    (pB wB : ∀ i : B, PMF (α i))
    (hP : P.map (fun x (i : B) ↦ x i) = pi pB)
    (hW : W.map (fun x (i : B) ↦ x i) = pi wB)
    {ε : ℝ} (hε : 0 ≤ ε) (hdist : ∀ i : B, ε ≤ dist (pB i) (wB i)) :
    1 - 2 * Real.exp (-(ε ^ 2 * (B.card : ℝ) / 2)) ≤ dist P W := by
  classical
  let S : ∀ i : B, Set (α i) := fun i ↦ {a | (wB i a).toReal < (pB i a).toReal}
  let score : ∀ i : B, α i → ℝ := fun i a ↦ if a ∈ S i then 1 else 0
  have hscore_range : ∀ (i : B) (a : α i), score i a ∈ Set.Icc (0 : ℝ) 1 := fun i a ↦ by
    by_cases ha : a ∈ S i <;> simp [score, ha]
  let μP : ℝ := ∑ i : B, ∑ a : α i, (pB i a).toReal * score i a
  let μW : ℝ := ∑ i : B, ∑ a : α i, (wB i a).toReal * score i a
  have hgap_coord (i : B) :
      (∑ a : α i, (pB i a).toReal * score i a) - (∑ a : α i, (wB i a).toReal * score i a) =
        dist (pB i) (wB i) := by
    rw [← Finset.sum_sub_distrib, dist_eq_sum_filter_lt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [score, S, Set.mem_ofPred_eq]
    split_ifs <;> ring
  have hgap : (B.card : ℝ) * ε ≤ μP - μW := by
    have hsum : μP - μW = ∑ i : B, dist (pB i) (wB i) := by
      simp only [μP, μW, ← Finset.sum_sub_distrib, hgap_coord]
    rw [hsum]
    calc (B.card : ℝ) * ε
        = ∑ _i : B, ε := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ ≤ ∑ i : B, dist (pB i) (wB i) := Finset.sum_le_sum fun i _ ↦ hdist i
  let τ : ℝ := (μP + μW) / 2
  let E : Set (∀ i : B, α i) := {x | τ ≤ ∑ i : B, score i (x i)}
  have hexp :
      -2 * (Fintype.card B : ℝ) * (ε / 2) ^ 2 = -(ε ^ 2 * (B.card : ℝ) / 2) := by
    rw [Fintype.card_coe]
    ring
  have hW_tail : ((pi wB).toOuterMeasure E).toReal ≤ Real.exp (-(ε ^ 2 * (B.card : ℝ) / 2)) := by
    have hsub : E ⊆ {x | μW + (Fintype.card B : ℝ) * (ε / 2) ≤ ∑ i : B, score i (x i)} := by
      intro x hx
      simp only [E, Set.mem_ofPred_eq, τ, Fintype.card_coe] at hx ⊢
      linarith
    have hhoeff := pi_sum_ge_mean_add_card_mul wB score (fun i a _ ↦ hscore_range i a)
      (show 0 ≤ ε / 2 by linarith)
    rw [hexp] at hhoeff
    exact (toOuterMeasure_toReal_mono' (pi wB) hsub).trans hhoeff
  have hP_tail : ((pi pB).toOuterMeasure Eᶜ).toReal ≤ Real.exp (-(ε ^ 2 * (B.card : ℝ) / 2)) := by
    have hsub : Eᶜ ⊆ {x | ∑ i : B, score i (x i) ≤ μP - (Fintype.card B : ℝ) * (ε / 2)} := by
      intro x hx
      simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, τ, Fintype.card_coe] at hx ⊢
      linarith
    have hhoeff := pi_sum_le_mean_sub_card_mul pB score (fun i a _ ↦ hscore_range i a)
      (show 0 ≤ ε / 2 by linarith)
    rw [hexp] at hhoeff
    exact (toOuterMeasure_toReal_mono' (pi pB) hsub).trans hhoeff
  have hP_event :
      1 - Real.exp (-(ε ^ 2 * (B.card : ℝ) / 2)) ≤ ((pi pB).toOuterMeasure E).toReal := by
    linarith [toOuterMeasure_toReal_add_compl (pi pB) E]
  have hB_dist : 1 - 2 * Real.exp (-(ε ^ 2 * (B.card : ℝ) / 2)) ≤ dist (pi pB) (pi wB) := by
    linarith [(le_abs_self _).trans (abs_toOuterMeasure_toReal_sub_le_dist (pi pB) (pi wB) E)]
  calc 1 - 2 * Real.exp (-(ε ^ 2 * (B.card : ℝ) / 2))
      ≤ dist (pi pB) (pi wB) := hB_dist
    _ = dist (P.map (fun x (i : B) ↦ x i)) (W.map (fun x (i : B) ↦ x i)) := by rw [hP, hW]
    _ ≤ dist P W := dist_map_le P W _

/-! ### Lemma 3.4: Mixture Lower Bound via TV or Potential Gap -/

/-- **Mixture lower bound** (`lem:tvdist_after_conditioning`, Kane–Ostuni–Wu, STOC 2025, Lemma 4.7):
if every component `P i` in a mixture `w.bind P` is either `(1 - η₁)`-far from `Q` or has
`𝔼_Q[φ] - 𝔼_{P i}[φ] ≥ η₂` for a `[a, b]`-valued function `φ`, then
`dist (w.bind P) Q ≥ η₂ / (b - a) - (|ι| + 1) · η₁`. -/
theorem tvDist_mixture_of_tv_or_expect {ι α : Type*} [Fintype ι] [Fintype α]
    (P : ι → PMF α) (w : PMF ι) (Q : PMF α) (φ : α → ℝ) {a b η₁ η₂ : ℝ}
    (hab : a < b) (hφ : ∀ x, φ x ∈ Set.Icc a b) (hη₁ : 0 ≤ η₁) (hη₂ : η₂ ≤ b - a)
    (hcase : ∀ i : ι, (1 - η₁ ≤ dist (P i) Q) ∨ (η₂ ≤ expectReal Q φ - expectReal (P i) φ)) :
    η₂ / (b - a) - ((Fintype.card ι : ℝ) + 1) * η₁ ≤ dist (w.bind P) Q := by
  classical
  have hba : 0 < b - a := sub_pos.mpr hab
  let I₁ : Finset ι := Finset.univ.filter fun i ↦ 1 - η₁ ≤ dist (P i) Q
  let E_i : ι → Set α := fun i ↦ {x | (P i x).toReal < (Q x).toReal}
  have hEi_gap (i : ι) :
      (Q.toOuterMeasure (E_i i)).toReal - ((P i).toOuterMeasure (E_i i)).toReal = dist (P i) Q := by
    rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, dist_comm, dist_eq_sum_filter_lt,
      ← Finset.sum_sub_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [E_i, Set.mem_ofPred_eq]
    split_ifs <;> ring
  have hEi_Q (i : ι) (hi : i ∈ I₁) : (Q.toOuterMeasure (E_i i)ᶜ).toReal ≤ η₁ := by
    have hd : 1 - η₁ ≤ dist (P i) Q := (Finset.mem_filter.mp hi).2
    have h1 := hEi_gap i
    have h2 := toOuterMeasure_toReal_add_compl Q (E_i i)
    have h3 : 0 ≤ ((P i).toOuterMeasure (E_i i)).toReal := ENNReal.toReal_nonneg
    linarith
  have hEi_P (i : ι) (hi : i ∈ I₁) : ((P i).toOuterMeasure (E_i i)).toReal ≤ η₁ := by
    have hd : 1 - η₁ ≤ dist (P i) Q := (Finset.mem_filter.mp hi).2
    have h1 := hEi_gap i
    have h2 : (Q.toOuterMeasure (E_i i)).toReal ≤ 1 := toOuterMeasure_toReal_le_one' Q _
    linarith
  let E : Set α := ⋂ i ∈ I₁, E_i i
  have hQ_Ec : (Q.toOuterMeasure Eᶜ).toReal ≤ (Fintype.card ι : ℝ) * η₁ := by
    have hcompl : Eᶜ = ⋃ i ∈ I₁, (E_i i)ᶜ := by simp [E]
    rw [hcompl]
    have hsub : (Q.toOuterMeasure (⋃ i ∈ I₁, (E_i i)ᶜ)).toReal ≤
        ∑ i ∈ I₁, (Q.toOuterMeasure (E_i i)ᶜ).toReal := by
      have hle : Q.toOuterMeasure (⋃ i ∈ I₁, (E_i i)ᶜ) ≤
          ∑ i ∈ I₁, Q.toOuterMeasure (E_i i)ᶜ := by
        simpa using MeasureTheory.measure_biUnion_finset_le (μ := Q.toOuterMeasure) I₁
          (fun i ↦ (E_i i)ᶜ)
      calc (Q.toOuterMeasure (⋃ i ∈ I₁, (E_i i)ᶜ)).toReal
          ≤ (∑ i ∈ I₁, Q.toOuterMeasure (E_i i)ᶜ).toReal :=
            ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ toOuterMeasure_ne_top _ _) hle
        _ = ∑ i ∈ I₁, (Q.toOuterMeasure (E_i i)ᶜ).toReal :=
            ENNReal.toReal_sum fun _ _ ↦ toOuterMeasure_ne_top _ _
    calc (Q.toOuterMeasure (⋃ i ∈ I₁, (E_i i)ᶜ)).toReal
        ≤ ∑ i ∈ I₁, (Q.toOuterMeasure (E_i i)ᶜ).toReal := hsub
      _ ≤ ∑ _i ∈ I₁, η₁ := Finset.sum_le_sum fun i hi ↦ hEi_Q i hi
      _ = (I₁.card : ℝ) * η₁ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card ι : ℝ) * η₁ := by
          gcongr
          exact_mod_cast I₁.card_le_univ
  have hP_E (i : ι) (hi : i ∈ I₁) : ((P i).toOuterMeasure E).toReal ≤ η₁ := by
    have hsub : E ⊆ E_i i := Set.biInter_subset_of_mem hi
    exact (toOuterMeasure_toReal_mono' (P i) hsub).trans (hEi_P i hi)
  by_cases hI₂ : ∃ i : ι, i ∉ I₁
  · obtain ⟨i₀, hi₀⟩ := hI₂
    have hi₀_gap : η₂ ≤ expectReal Q φ - expectReal (P i₀) φ := by
      rcases hcase i₀ with h | h
      · exfalso
        exact hi₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, h⟩)
      · exact h
    have hQ_shift : η₂ ≤ expectReal Q (fun x ↦ φ x - a) := by
      have hPi₀ : a ≤ expectReal (P i₀) φ := by
        rw [← expectReal_const (P i₀) a]
        exact expectReal_mono (P i₀) fun x ↦ (hφ x).1
      rw [expectReal_sub, expectReal_const]
      linarith
    let ψ : α → ℝ := fun x ↦ if x ∈ E then φ x - a else 0
    have hψ0 (x : α) : 0 ≤ ψ x := by
      dsimp only [ψ]; split_ifs
      · linarith [(hφ x).1]
      · exact le_rfl
    have hψM (x : α) : ψ x ≤ b - a := by
      dsimp only [ψ]; split_ifs
      · linarith [(hφ x).2]
      · exact hba.le
    have hQ_ψ : expectReal Q (fun x ↦ φ x - a) - (Fintype.card ι : ℝ) * η₁ * (b - a) ≤
        expectReal Q ψ := by
      have hdiff : expectReal Q (fun x ↦ φ x - a) - expectReal Q ψ =
          ∑ x : α, (Q x).toReal * (if x ∈ Eᶜ then φ x - a else 0) := by
        rw [expectReal, expectReal, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hx : x ∈ E <;> simp [ψ, hx]
      have hbound : ∑ x : α, (Q x).toReal * (if x ∈ Eᶜ then φ x - a else 0) ≤
          (Q.toOuterMeasure Eᶜ).toReal * (b - a) := by
        rw [toOuterMeasure_apply_toReal, Finset.sum_mul]
        refine Finset.sum_le_sum fun x _ ↦ ?_
        split_ifs
        · exact mul_le_mul_of_nonneg_left (by linarith [(hφ x).2]) ENNReal.toReal_nonneg
        · simp
      have hmul := mul_le_mul_of_nonneg_right hQ_Ec hba.le
      linarith
    have hcomp (i : ι) :
        η₂ - ((Fintype.card ι : ℝ) + 1) * η₁ * (b - a) ≤ expectReal Q ψ - expectReal (P i) ψ := by
      by_cases hi : i ∈ I₁
      · have hPi_ψ : expectReal (P i) ψ ≤ η₁ * (b - a) := by
          calc expectReal (P i) ψ
              ≤ ∑ x : α, (if x ∈ E then (P i x).toReal else 0) * (b - a) := by
                refine Finset.sum_le_sum fun x _ ↦ ?_
                by_cases hx : x ∈ E
                · simp only [ψ, hx, ↓reduceIte]
                  exact mul_le_mul_of_nonneg_left (by linarith [(hφ x).2]) ENNReal.toReal_nonneg
                · simp [ψ, hx]
            _ = ((P i).toOuterMeasure E).toReal * (b - a) := by
                rw [toOuterMeasure_apply_toReal, Finset.sum_mul]
            _ ≤ η₁ * (b - a) := mul_le_mul_of_nonneg_right (hP_E i hi) hba.le
        linarith
      · have hi_gap : η₂ ≤ expectReal Q φ - expectReal (P i) φ := by
          rcases hcase i with h | h
          · exfalso
            exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
          · exact h
        have hPi_le : expectReal (P i) ψ ≤ expectReal (P i) (fun x ↦ φ x - a) :=
          expectReal_mono (P i) fun x ↦ by
            dsimp only [ψ]; split_ifs
            · exact le_rfl
            · linarith [(hφ x).1]
        have hshift_eq : expectReal Q (fun x ↦ φ x - a) - expectReal (P i) (fun x ↦ φ x - a) =
            expectReal Q φ - expectReal (P i) φ := by
          simp [expectReal_sub, expectReal_const]
        have hηba : 0 ≤ η₁ * (b - a) := mul_nonneg hη₁ hba.le
        linarith
    have hmix_gap :
        η₂ - ((Fintype.card ι : ℝ) + 1) * η₁ * (b - a) ≤
          expectReal Q ψ - expectReal (w.bind P) ψ := by
      rw [expectReal_bind]
      have hrew : expectReal Q ψ - expectReal w (fun i ↦ expectReal (P i) ψ) =
          expectReal w (fun i ↦ expectReal Q ψ - expectReal (P i) ψ) := by
        rw [expectReal_sub, expectReal_const]
      rw [hrew]
      calc η₂ - ((Fintype.card ι : ℝ) + 1) * η₁ * (b - a)
          = expectReal w (fun _ ↦ η₂ - ((Fintype.card ι : ℝ) + 1) * η₁ * (b - a)) :=
            (expectReal_const w _).symm
        _ ≤ expectReal w (fun i ↦ expectReal Q ψ - expectReal (P i) ψ) :=
            expectReal_mono w hcomp
    have hdist_mul := expectReal_sub_le_mul_dist (w.bind P) Q ψ hψ0 hψM
    have hdiv := (div_le_iff₀ hba).mpr (show η₂ - ((Fintype.card ι : ℝ) + 1) * η₁ * (b - a) ≤
        dist (w.bind P) Q * (b - a) by linarith)
    have hlhs : (η₂ - ((Fintype.card ι : ℝ) + 1) * η₁ * (b - a)) / (b - a) =
        η₂ / (b - a) - ((Fintype.card ι : ℝ) + 1) * η₁ := by
      field_simp
    linarith
  · push Not at hI₂
    have hP_mix_E : ((w.bind P).toOuterMeasure E).toReal ≤ η₁ := by
      have hEq : ((w.bind P).toOuterMeasure E).toReal =
          expectReal w (fun i ↦ ((P i).toOuterMeasure E).toReal) := by
        rw [toOuterMeasure_apply_toReal]
        simp only [bind_apply_toReal, expectReal, toOuterMeasure_apply_toReal, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hx : x ∈ E <;> simp [hx]
      rw [hEq]
      calc expectReal w (fun i ↦ ((P i).toOuterMeasure E).toReal)
          ≤ expectReal w (fun _ ↦ η₁) := expectReal_mono w fun i ↦ hP_E i (hI₂ i)
        _ = η₁ := expectReal_const w η₁
    have hQ_E : 1 - (Fintype.card ι : ℝ) * η₁ ≤ (Q.toOuterMeasure E).toReal := by
      linarith [toOuterMeasure_toReal_add_compl Q E]
    have hdist_E : (Q.toOuterMeasure E).toReal - ((w.bind P).toOuterMeasure E).toReal ≤
        dist (w.bind P) Q := by
      rw [dist_comm]
      exact (le_abs_self _).trans (abs_toOuterMeasure_toReal_sub_le_dist Q (w.bind P) E)
    have hη2_div : η₂ / (b - a) ≤ 1 := (div_le_one hba).mpr hη₂
    linarith

/-! ### Fact 3.5: Conditioning Preserves Closeness in TV Distance -/

/-- Conditioning two `ε`-close distributions on an event `E` multiplies their total variation
distance by at most `2 / Q(E)`. -/
theorem tvDist_filter_le {α : Type*} [Fintype α] (P Q : PMF α) (E : Set α)
    (hP : ∃ a ∈ E, a ∈ P.support) (hQ : ∃ a ∈ E, a ∈ Q.support)
    {ε : ℝ} (hε : dist P Q ≤ ε) :
    dist (P.filter E hP) (Q.filter E hQ) ≤ 2 * ε / (Q.toOuterMeasure E).toReal := by
  classical
  have hPpos : 0 < (P.toOuterMeasure E).toReal := (toOuterMeasure_toReal_pos_iff P E).mpr hP
  have hQpos : 0 < (Q.toOuterMeasure E).toReal := (toOuterMeasure_toReal_pos_iff Q E).mpr hQ
  have hsum_P : ∑ a : α, (if a ∈ E then (P a).toReal else 0) = (P.toOuterMeasure E).toReal :=
    (toOuterMeasure_apply_toReal P E).symm
  have hterm (a : α) :
      |((P.filter E hP) a).toReal - ((Q.filter E hQ) a).toReal| =
        (Q.toOuterMeasure E).toReal⁻¹ *
          if a ∈ E then
            |((Q.toOuterMeasure E).toReal / (P.toOuterMeasure E).toReal) * (P a).toReal
              - (Q a).toReal|
          else 0 := by
    rw [filter_apply_toReal, filter_apply_toReal]
    by_cases ha : a ∈ E
    · simp only [ha, ↓reduceIte]
      have hfactor :
          (P a).toReal / (P.toOuterMeasure E).toReal - (Q a).toReal / (Q.toOuterMeasure E).toReal =
            (Q.toOuterMeasure E).toReal⁻¹ *
              (((Q.toOuterMeasure E).toReal / (P.toOuterMeasure E).toReal) * (P a).toReal -
                (Q a).toReal) := by
        field_simp
      rw [hfactor, abs_mul, abs_of_pos (inv_pos.mpr hQpos)]
    · simp [ha]
  have hsum_le :
      ∑ a : α, (if a ∈ E then
          |((Q.toOuterMeasure E).toReal / (P.toOuterMeasure E).toReal) * (P a).toReal
            - (Q a).toReal|
        else 0) ≤
        |(Q.toOuterMeasure E).toReal - (P.toOuterMeasure E).toReal| + 2 * dist P Q := by
    have htri (a : α) :
        (if a ∈ E then
          |((Q.toOuterMeasure E).toReal / (P.toOuterMeasure E).toReal) * (P a).toReal
            - (Q a).toReal|
        else 0) ≤
          |(Q.toOuterMeasure E).toReal / (P.toOuterMeasure E).toReal - 1| *
            (if a ∈ E then (P a).toReal else 0) + |(P a).toReal - (Q a).toReal| := by
      by_cases ha : a ∈ E
      · simp only [ha, ↓reduceIte]
        have hsp :
            ((Q.toOuterMeasure E).toReal / (P.toOuterMeasure E).toReal) * (P a).toReal -
                (Q a).toReal =
              ((Q.toOuterMeasure E).toReal / (P.toOuterMeasure E).toReal - 1) * (P a).toReal +
                ((P a).toReal - (Q a).toReal) := by ring
        rw [hsp]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      · simp only [ha, ↓reduceIte, mul_zero, zero_add, abs_nonneg]
    calc ∑ a : α, (if a ∈ E then
            |((Q.toOuterMeasure E).toReal / (P.toOuterMeasure E).toReal) * (P a).toReal -
              (Q a).toReal|
          else 0)
        ≤ ∑ a : α, (|(Q.toOuterMeasure E).toReal / (P.toOuterMeasure E).toReal - 1| *
            (if a ∈ E then (P a).toReal else 0) + |(P a).toReal - (Q a).toReal|) :=
          Finset.sum_le_sum fun a _ ↦ htri a
      _ = |(Q.toOuterMeasure E).toReal / (P.toOuterMeasure E).toReal - 1| *
            (P.toOuterMeasure E).toReal + 2 * dist P Q := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_P, dist_eq]
          ring
      _ = |(Q.toOuterMeasure E).toReal - (P.toOuterMeasure E).toReal| + 2 * dist P Q := by
          congr 1
          have hPabs : |(P.toOuterMeasure E).toReal| = (P.toOuterMeasure E).toReal :=
            abs_of_pos hPpos
          rw [← hPabs, ← abs_mul, hPabs, sub_mul, div_mul_cancel₀ _ hPpos.ne', one_mul]
  have hev : |(Q.toOuterMeasure E).toReal - (P.toOuterMeasure E).toReal| ≤ dist P Q := by
    rw [abs_sub_comm]
    exact abs_toOuterMeasure_toReal_sub_le_dist P Q E
  rw [dist_eq]
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  have h1 : (Q.toOuterMeasure E).toReal⁻¹ *
      (∑ a : α, if a ∈ E then
        |((Q.toOuterMeasure E).toReal / (P.toOuterMeasure E).toReal) * (P a).toReal - (Q a).toReal|
      else 0) / 2 ≤
      (Q.toOuterMeasure E).toReal⁻¹ * (3 * dist P Q) / 2 := by
    have h3 : (∑ a : α, if a ∈ E then
        |((Q.toOuterMeasure E).toReal / (P.toOuterMeasure E).toReal) * (P a).toReal - (Q a).toReal|
      else 0) ≤ 3 * dist P Q := by linarith
    have hinv : 0 ≤ (Q.toOuterMeasure E).toReal⁻¹ := (inv_pos.mpr hQpos).le
    nlinarith
  have h2 : (Q.toOuterMeasure E).toReal⁻¹ * (3 * dist P Q) / 2 ≤
      2 * ε / (Q.toOuterMeasure E).toReal := by
    have hnn : 0 ≤ dist P Q := dist_nonneg
    rw [div_eq_mul_inv (2 * ε), mul_comm (2 * ε)]
    have hinv : 0 ≤ (Q.toOuterMeasure E).toReal⁻¹ := (inv_pos.mpr hQpos).le
    nlinarith
  exact h1.trans h2

/-- Conditioning stability with deterministic postprocessing (`fct:mult_apx`). -/
theorem tvDist_map_filter_le {α β : Type*} [Fintype α] [Fintype β]
    (P Q : PMF α) (E : Set α)
    (hP : ∃ a ∈ E, a ∈ P.support) (hQ : ∃ a ∈ E, a ∈ Q.support)
    (f : α → β) {ε : ℝ} (hε : dist P Q ≤ ε) :
    dist ((P.filter E hP).map f) ((Q.filter E hQ).map f) ≤
      2 * ε / (Q.toOuterMeasure E).toReal :=
  (dist_map_le _ _ f).trans (tvDist_filter_le P Q E hP hQ hε)

end Papers.arxiv_2510_07808
