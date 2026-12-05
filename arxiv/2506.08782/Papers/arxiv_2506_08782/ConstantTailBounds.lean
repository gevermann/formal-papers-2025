module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Volkov, Magnus Wiktorsson, "First
   to reach $n$ game", arXiv:2506.08782 (v4), https://arxiv.org/abs/2506.08782v4. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_08782.Defs
public import Mathlib.Probability.Distributions.Gamma
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Moments.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.NegativeBinomial.Transforms

/-!
# Tail Bounds and Negative Binomial Approximation for the Constant-Probability Model

This module formalizes Lemma `lemMarkov` and Theorem `T2`(a) from Sections 2.2 and 5 of
Volkov and Wiktorsson, *First to reach $n$ game* (`arXiv:2506.08782v4`).

## Main declarations

- `Papers.arxiv_2506_08782.gammaMeasure_prod_sub_ge_zero_le`: Lemma `lemMarkov`(a) — Cramér tail
  bound $\mathbb{P}(\tau_X - \tau_Y \ge 0) \le (4\lambda / (\lambda + 1)^2)^n \to 0$ for independent
  $\tau_X \sim \Gamma(n, 1)$ and $\tau_Y \sim \Gamma(n, \lambda)$ with $0 < \lambda < 1$.
- `Papers.arxiv_2506_08782.negativeBinomialMeasure_half_nat_abs_sub_ge_le`: Lemma `lemMarkov`(b) —
  two-sided Chernoff bound $\mathbb{P}(|\eta - m| \ge a) \le 2 \exp(-a^2 / (4(a + m)))$.
- `Papers.arxiv_2506_08782.constRoundMeasure_real_opponentWins_sub_le`: Theorem `T2`(a) —
  negative binomial bound $|\mathbb{P}(W_{n,p} = k) - \binom{n+k-1}{n-1} q^k p^n| \le (4pq)^n$.

## Axioms

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2506_08782

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### Lemma `lemMarkov`: Gamma race and symmetric negative binomial concentration -/

section TailLemmas

/-- For $n \ge 1$ and $0 < \lambda < 1$, independent random variables
$\tau_X \sim \Gamma(n, 1)$ and $\tau_Y \sim \Gamma(n, \lambda)$ satisfy
$\mathbb{P}(\tau_X - \tau_Y \ge 0) \le (4\lambda / (\lambda + 1)^2)^n$. -/
theorem gammaMeasure_prod_sub_ge_zero_le {n : ℕ} (hn : 1 ≤ n) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ((gammaMeasure (n : ℝ) 1).prod (gammaMeasure (n : ℝ) lam)).real
        {p : ℝ × ℝ | 0 ≤ p.1 - p.2} ≤
      (4 * lam / (lam + 1) ^ 2) ^ n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let μX := gammaMeasure (n : ℝ) 1
  let μY := gammaMeasure (n : ℝ) lam
  have : IsProbabilityMeasure μX := isProbabilityMeasure_gammaMeasure hn_pos zero_lt_one
  have : IsProbabilityMeasure μY := isProbabilityMeasure_gammaMeasure hn_pos hlam0
  let P := μX.prod μY
  let t : ℝ := (1 - lam) / 2
  have ht0 : 0 < t := by dsimp [t]; linarith
  have ht1 : t < 1 := by dsimp [t]; linarith
  have ht_lam : -t < lam := by dsimp [t]; linarith
  have hintX : Integrable (fun x : ℝ ↦ Real.exp (t * x)) μX :=
    TauCeti.Probability.integrable_exp_mul_id_gammaMeasure hn_pos zero_lt_one ht1
  have hintY : Integrable (fun y : ℝ ↦ Real.exp ((-t) * y)) μY :=
    TauCeti.Probability.integrable_exp_mul_id_gammaMeasure hn_pos hlam0 ht_lam
  have hint : Integrable (fun p : ℝ × ℝ ↦ Real.exp (t * (p.1 - p.2))) P := by
    have hprod := hintX.mul_prod hintY
    refine hprod.congr (Eventually.of_forall fun p ↦ ?_)
    dsimp only
    rw [← Real.exp_add]
    congr 1
    ring
  have hchernoff := ProbabilityTheory.measure_ge_le_exp_mul_mgf (μ := P)
    (X := fun p : ℝ × ℝ ↦ p.1 - p.2) 0 ht0.le hint
  have hmgf : mgf (fun p : ℝ × ℝ ↦ p.1 - p.2) P t = (4 * lam / (lam + 1) ^ 2) ^ n := by
    rw [mgf]
    have heq :
        (∫ p : ℝ × ℝ, Real.exp (t * (p.1 - p.2)) ∂P) =
          (∫ x : ℝ, Real.exp (t * x) ∂μX) * (∫ y : ℝ, Real.exp ((-t) * y) ∂μY) := by
      have h1 :
          (∫ p : ℝ × ℝ, Real.exp (t * (p.1 - p.2)) ∂P) =
            ∫ p : ℝ × ℝ, Real.exp (t * p.1) * Real.exp ((-t) * p.2) ∂P := by
        refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
        dsimp only
        rw [← Real.exp_add]
        congr 1
        ring
      rw [h1]
      exact integral_prod_mul (fun x : ℝ ↦ Real.exp (t * x)) (fun y : ℝ ↦ Real.exp ((-t) * y))
    rw [heq]
    have hX : (∫ x : ℝ, Real.exp (t * x) ∂μX) = (1 - t) ^ (-(n : ℝ)) := by
      simpa [mgf] using TauCeti.Probability.mgf_id_gammaMeasure hn_pos zero_lt_one ht1
    have hY : (∫ y : ℝ, Real.exp ((-t) * y) ∂μY) = (1 - (-t) / lam) ^ (-(n : ℝ)) := by
      simpa [mgf] using TauCeti.Probability.mgf_id_gammaMeasure hn_pos hlam0 ht_lam
    have h1t_nonneg : 0 ≤ 1 - t := by linarith
    have h2t_nonneg : 0 ≤ 1 - (-t) / lam := by
      have : (-t) / lam < 1 := (div_lt_one hlam0).mpr ht_lam
      linarith
    rw [hX, hY, ← Real.mul_rpow h1t_nonneg h2t_nonneg]
    have hbase : (1 - t) * (1 - (-t) / lam) = (lam + 1) ^ 2 / (4 * lam) := by
      dsimp [t]
      field_simp [hlam0.ne']
      ring
    rw [hbase, Real.rpow_neg (by positivity), Real.rpow_natCast, ← inv_pow, inv_div]
  simpa [hmgf] using hchernoff

/-- The Cramér base $4\lambda / (\lambda + 1)^2$ lies in $[0, 1)$ for $0 < \lambda < 1$, so its
$n$-th power tends to $0$ as $n \to \infty$. -/
theorem tendsto_gamma_race_bound {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    Tendsto (fun n : ℕ ↦ (4 * lam / (lam + 1) ^ 2) ^ n) atTop (𝓝 0) := by
  refine tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ?_
  rw [div_lt_one (by positivity)]
  nlinarith [sq_pos_of_pos (sub_pos.mpr hlam1)]

private noncomputable def nbUpperRate (y : ℝ) : ℝ :=
  (1 + y) * Real.log (1 + y) + (2 + y) * Real.log 2 - (2 + y) * Real.log (2 + y)

private noncomputable def nbUpperRateDeriv (y : ℝ) : ℝ :=
  Real.log (1 + y) + Real.log 2 - Real.log (2 + y)

private noncomputable def nbUpperLowerBound (y : ℝ) : ℝ :=
  y ^ 2 / (4 * (y + 1))

private noncomputable def nbUpperLowerBoundDeriv (y : ℝ) : ℝ :=
  (y ^ 2 + 2 * y) / (4 * (y + 1) ^ 2)

private lemma hasDerivAt_nbUpperRate {y : ℝ} (hy : 0 ≤ y) :
    HasDerivAt nbUpperRate (nbUpperRateDeriv y) y := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 y := (hasDerivAt_id y).const_add 1
  have h2 : HasDerivAt (fun x : ℝ ↦ 2 + x) 1 y := (hasDerivAt_id y).const_add 2
  have hne1 : 1 + y ≠ 0 := by linarith
  have hne2 : 2 + y ≠ 0 := by linarith
  have ht1 := h1.mul (h1.log hne1)
  have ht2 := h2.mul_const (Real.log 2)
  have ht3 := h2.mul (h2.log hne2)
  refine ((ht1.add ht2).sub ht3).congr_deriv ?_
  simp only [nbUpperRateDeriv]
  field_simp [hne1, hne2]
  ring

private lemma hasDerivAt_nbUpperRateDeriv {y : ℝ} (hy : 0 ≤ y) :
    HasDerivAt nbUpperRateDeriv (1 / ((1 + y) * (2 + y))) y := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 y := (hasDerivAt_id y).const_add 1
  have h2 : HasDerivAt (fun x : ℝ ↦ 2 + x) 1 y := (hasDerivAt_id y).const_add 2
  have hne1 : 1 + y ≠ 0 := by linarith
  have hne2 : 2 + y ≠ 0 := by linarith
  refine (((h1.log hne1).add (hasDerivAt_const y (Real.log 2))).sub (h2.log hne2)).congr_deriv ?_
  field_simp [hne1, hne2]
  ring

private lemma hasDerivAt_nbUpperLowerBound {y : ℝ} (hy : 0 ≤ y) :
    HasDerivAt nbUpperLowerBound (nbUpperLowerBoundDeriv y) y := by
  have hnum : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * y) y :=
    ((hasDerivAt_id y).pow 2).congr_deriv (by simp)
  have hden : HasDerivAt (fun x : ℝ ↦ 4 * (x + 1)) 4 y :=
    (((hasDerivAt_id y).add_const 1).const_mul 4).congr_deriv (by simp)
  have hne : 4 * (y + 1) ≠ 0 := by linarith
  refine (hnum.div hden hne).congr_deriv ?_
  simp only [nbUpperLowerBoundDeriv]
  field_simp [hne]
  ring

private lemma hasDerivAt_nbUpperLowerBoundDeriv {y : ℝ} (hy : 0 ≤ y) :
    HasDerivAt nbUpperLowerBoundDeriv (1 / (2 * (1 + y) ^ 3)) y := by
  have hnum : HasDerivAt (fun x : ℝ ↦ x ^ 2 + 2 * x) (2 * y + 2) y :=
    (((hasDerivAt_id y).pow 2).add ((hasDerivAt_id y).const_mul 2)).congr_deriv (by simp)
  have hden : HasDerivAt (fun x : ℝ ↦ 4 * (x + 1) ^ 2) (8 * (y + 1)) y :=
    ((((hasDerivAt_id y).add_const 1).pow 2).const_mul 4).congr_deriv (by simp; ring)
  have hne : 4 * (y + 1) ^ 2 ≠ 0 := by positivity
  refine (hnum.div hden hne).congr_deriv ?_
  have hne1 : 1 + y ≠ 0 := by linarith
  field_simp [hne, hne1]
  ring

private lemma nbUpperLowerBound_le_nbUpperRate {y : ℝ} (hy : 0 ≤ y) :
    y ^ 2 / (4 * (y + 1)) ≤ nbUpperRate y := by
  let d₁ : ℝ → ℝ := fun x ↦ nbUpperRateDeriv x - nbUpperLowerBoundDeriv x
  have hd₁ : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt d₁ (1 / ((1 + x) * (2 + x)) - 1 / (2 * (1 + x) ^ 3)) x :=
    fun x hx ↦ (hasDerivAt_nbUpperRateDeriv hx).sub (hasDerivAt_nbUpperLowerBoundDeriv hx)
  have hmono₁ : MonotoneOn d₁ (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x hx ↦ (hd₁ x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hd₁ x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ ?_)
    rw [interior_Ici] at hx
    have hx0 : 0 < x := hx
    rw [(hd₁ x hx0.le).deriv, sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff : 1 * (2 * (1 + x) ^ 3) - 1 * ((1 + x) * (2 + x)) =
        (1 + x) * (3 * x + 2 * x ^ 2) := by ring
    have hnonneg : 0 ≤ 1 * (2 * (1 + x) ^ 3) - 1 * ((1 + x) * (2 + x)) := by
      rw [hdiff]
      positivity
    linarith
  have hd₁_nonneg : ∀ x ∈ Ici (0 : ℝ), 0 ≤ d₁ x := by
    intro x hx
    have h0 : d₁ 0 = 0 := by simp [d₁, nbUpperRateDeriv, nbUpperLowerBoundDeriv]
    exact h0 ▸ hmono₁ (mem_Ici.mpr le_rfl) hx hx
  let d₀ : ℝ → ℝ := fun x ↦ nbUpperRate x - nbUpperLowerBound x
  have hd₀ : ∀ x ∈ Ici (0 : ℝ), HasDerivAt d₀ (d₁ x) x :=
    fun x hx ↦ (hasDerivAt_nbUpperRate hx).sub (hasDerivAt_nbUpperLowerBound hx)
  have hmono₀ : MonotoneOn d₀ (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x hx ↦ (hd₀ x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hd₀ x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ ?_)
    rw [(hd₀ x (interior_subset hx)).deriv]
    exact hd₁_nonneg x (interior_subset hx)
  have h0 : d₀ 0 = 0 := by simp [d₀, nbUpperRate, nbUpperLowerBound]
  have hle : 0 ≤ d₀ y := h0 ▸ hmono₀ (mem_Ici.mpr le_rfl) hy hy
  exact sub_nonneg.mp hle

private noncomputable def nbLowerRate (y : ℝ) : ℝ :=
  (1 - y) * Real.log (1 - y) + (2 - y) * Real.log 2 - (2 - y) * Real.log (2 - y)

private noncomputable def nbLowerRateDeriv (y : ℝ) : ℝ :=
  Real.log (2 - y) - Real.log 2 - Real.log (1 - y)

private lemma hasDerivAt_nbLowerRate {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) :
    HasDerivAt nbLowerRate (nbLowerRateDeriv y) y := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) y := by
    simpa using (hasDerivAt_id y).const_sub 1
  have h2 : HasDerivAt (fun x : ℝ ↦ 2 - x) (-1) y := by
    simpa using (hasDerivAt_id y).const_sub 2
  have hne1 : 1 - y ≠ 0 := by linarith [hy.2]
  have hne2 : 2 - y ≠ 0 := by linarith [hy.2]
  have ht1 := h1.mul (h1.log hne1)
  have ht2 := h2.mul_const (Real.log 2)
  have ht3 := h2.mul (h2.log hne2)
  refine ((ht1.add ht2).sub ht3).congr_deriv ?_
  simp only [nbLowerRateDeriv]
  field_simp [hne1, hne2]
  ring

private lemma hasDerivAt_nbLowerRateDeriv {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) :
    HasDerivAt nbLowerRateDeriv (1 / ((1 - y) * (2 - y))) y := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) y := by
    simpa using (hasDerivAt_id y).const_sub 1
  have h2 : HasDerivAt (fun x : ℝ ↦ 2 - x) (-1) y := by
    simpa using (hasDerivAt_id y).const_sub 2
  have hne1 : 1 - y ≠ 0 := by linarith [hy.2]
  have hne2 : 2 - y ≠ 0 := by linarith [hy.2]
  refine (((h2.log hne2).sub (hasDerivAt_const y (Real.log 2))).sub (h1.log hne1)).congr_deriv ?_
  field_simp [hne1, hne2]
  ring

private lemma sq_div_four_le_nbLowerRate {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) :
    y ^ 2 / 4 ≤ nbLowerRate y := by
  let e₁ : ℝ → ℝ := fun x ↦ nbLowerRateDeriv x - x / 2
  have he₁ : ∀ x ∈ Ico (0 : ℝ) 1,
      HasDerivAt e₁ (1 / ((1 - x) * (2 - x)) - 1 / 2) x := by
    intro x hx
    have hx' : HasDerivAt (fun z : ℝ ↦ z / 2) (1 / 2) x :=
      ((hasDerivAt_id x).div_const 2).congr_deriv (by simp)
    exact (hasDerivAt_nbLowerRateDeriv hx).sub hx'
  have hmono₁ : MonotoneOn e₁ (Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      (fun x hx ↦ (he₁ x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (he₁ x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ ?_)
    rw [interior_Ico] at hx
    rw [(he₁ x (Ioo_subset_Ico_self hx)).deriv, sub_nonneg,
      div_le_div_iff₀ (by norm_num) (mul_pos (sub_pos.mpr hx.2) (by linarith [hx.2]))]
    nlinarith [hx.1, hx.2]
  have he₁_nonneg : ∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ e₁ x := by
    intro x hx
    have h0 : e₁ 0 = 0 := by simp [e₁, nbLowerRateDeriv]
    exact h0 ▸ hmono₁ ⟨le_rfl, zero_lt_one⟩ hx hx.1
  let e₀ : ℝ → ℝ := fun x ↦ nbLowerRate x - x ^ 2 / 4
  have he₀ : ∀ x ∈ Ico (0 : ℝ) 1, HasDerivAt e₀ (e₁ x) x := by
    intro x hx
    have hx' : HasDerivAt (fun z : ℝ ↦ z ^ 2 / 4) (x / 2) x :=
      (((hasDerivAt_id x).pow 2).div_const 4).congr_deriv (by simp; ring)
    exact (hasDerivAt_nbLowerRate hx).sub hx'
  have hmono₀ : MonotoneOn e₀ (Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      (fun x hx ↦ (he₀ x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (he₀ x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ ?_)
    rw [(he₀ x (interior_subset hx)).deriv]
    exact he₁_nonneg x (interior_subset hx)
  have h0 : e₀ 0 = 0 := by simp [e₀, nbLowerRate]
  have hle : 0 ≤ e₀ y := h0 ▸ hmono₀ ⟨le_rfl, zero_lt_one⟩ hy hy.1
  exact sub_nonneg.mp hle

private lemma isProbabilityMeasure_nb_half (m : ℕ) :
    IsProbabilityMeasure (TauCeti.Probability.negativeBinomialMeasure (m : ℝ) (1 / 2)) :=
  TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure (Nat.cast_nonneg m)
    (by norm_num) (by norm_num)

private lemma integrable_exp_mul_nb_half {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht : (1 - (1 / 2 : ℝ)) * Real.exp t < 1) :
    Integrable (fun k : ℕ ↦ Real.exp (t * (k : ℝ)))
      (TauCeti.Probability.negativeBinomialMeasure (m : ℝ) (1 / 2)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hiff := TauCeti.Probability.integrable_exp_mul_id_map_cast_negativeBinomialMeasure_iff
    hm_pos (by norm_num : (0 : ℝ) < 1 / 2) t
  have hcomp : ((fun x : ℝ ↦ Real.exp (t * x)) ∘ (Nat.cast : ℕ → ℝ)) =
      fun k : ℕ ↦ Real.exp (t * (k : ℝ)) := rfl
  rw [← hcomp, ← (MeasurableEmbedding.natCast (α := ℝ)).integrable_map_iff]
  exact hiff.mpr ht

private lemma mgf_cast_nb_half (m : ℕ) {t : ℝ}
    (ht : (1 - (1 / 2 : ℝ)) * Real.exp t < 1) :
    mgf (Nat.cast : ℕ → ℝ) (TauCeti.Probability.negativeBinomialMeasure (m : ℝ) (1 / 2)) t =
      ((1 / 2 : ℝ) / (1 - (1 - 1 / 2) * Real.exp t)) ^ (m : ℝ) := by
  let μ := TauCeti.Probability.negativeBinomialMeasure (m : ℝ) (1 / 2)
  have hmap : mgf (Nat.cast : ℕ → ℝ) μ t = mgf id (μ.map (Nat.cast : ℕ → ℝ)) t :=
    congrFun (ProbabilityTheory.mgf_id_map
      (by fun_prop : AEMeasurable (Nat.cast : ℕ → ℝ) μ)).symm t
  rw [hmap, TauCeti.Probability.mgf_id_map_cast_negativeBinomialMeasure
    (Nat.cast_nonneg m) (by norm_num) (by norm_num) ht]
  rfl

private lemma negativeBinomialMeasure_half_upper_tail {m : ℕ} (hm : 1 ≤ m) {a : ℝ} (ha : 0 < a) :
    (TauCeti.Probability.negativeBinomialMeasure (m : ℝ) (1 / 2)).real
        {k : ℕ | (m : ℝ) + a ≤ (k : ℝ)} ≤
      Real.exp (-a ^ 2 / (4 * (a + (m : ℝ)))) := by
  let μ := TauCeti.Probability.negativeBinomialMeasure (m : ℝ) (1 / 2)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_nb_half m
  let y : ℝ := a / (m : ℝ)
  have hy_pos : 0 < y := div_pos ha hm_pos
  have hratio_gt : 1 < 2 * (1 + y) / (2 + y) := by
    rw [one_lt_div (by positivity)]
    linarith
  let t : ℝ := Real.log (2 * (1 + y) / (2 + y))
  have ht_pos : 0 < t := Real.log_pos hratio_gt
  have hexp_t : Real.exp t = 2 * (1 + y) / (2 + y) := Real.exp_log (by positivity)
  have hdom : (1 - (1 / 2 : ℝ)) * Real.exp t < 1 := by
    rw [hexp_t]
    have hsimp : (1 - (1 / 2 : ℝ)) * (2 * (1 + y) / (2 + y)) = (1 + y) / (2 + y) := by
      field_simp [show (2 + y) ≠ 0 by positivity]
      ring
    rw [hsimp, div_lt_one (by positivity)]
    linarith
  have hint := integrable_exp_mul_nb_half hm hdom
  have hchernoff := ProbabilityTheory.measure_ge_le_exp_mul_mgf (μ := μ)
    (X := (Nat.cast : ℕ → ℝ)) ((m : ℝ) + a) ht_pos.le hint
  have hmgf : mgf (Nat.cast : ℕ → ℝ) μ t =
      Real.exp ((Real.log (2 + y) - Real.log 2) * (m : ℝ)) := by
    rw [mgf_cast_nb_half m hdom]
    have hbase : (1 / 2 : ℝ) / (1 - (1 - 1 / 2) * Real.exp t) = (2 + y) / 2 := by
      rw [hexp_t]
      field_simp [show (2 + y) ≠ 0 by positivity]
      ring
    rw [hbase, Real.rpow_def_of_pos (by positivity), Real.log_div (by positivity) (by norm_num)]
  have hexp_eq :
      -t * ((m : ℝ) + a) + (Real.log (2 + y) - Real.log 2) * (m : ℝ) =
        -(m : ℝ) * nbUpperRate y := by
    have ht_eq : t = Real.log 2 + Real.log (1 + y) - Real.log (2 + y) := by
      dsimp [t]
      rw [Real.log_div (by positivity) (by positivity),
        Real.log_mul (by norm_num) (by positivity)]
    have ha_eq : a = (m : ℝ) * y := by
      dsimp [y]
      field_simp [hm_pos.ne']
    rw [ht_eq, ha_eq]
    simp only [nbUpperRate]
    ring
  rw [hmgf, ← Real.exp_add, hexp_eq] at hchernoff
  refine hchernoff.trans (Real.exp_le_exp.mpr ?_)
  have hrate := nbUpperLowerBound_le_nbUpperRate hy_pos.le
  have hmul : -(m : ℝ) * nbUpperRate y ≤ -(m : ℝ) * (y ^ 2 / (4 * (y + 1))) := by
    nlinarith [hm_pos]
  refine hmul.trans_eq ?_
  dsimp [y]
  field_simp [hm_pos.ne']

private lemma negativeBinomialMeasure_half_lower_tail {m : ℕ} (hm : 1 ≤ m) {a : ℝ} (ha : 0 < a) :
    (TauCeti.Probability.negativeBinomialMeasure (m : ℝ) (1 / 2)).real
        {k : ℕ | (k : ℝ) ≤ (m : ℝ) - a} ≤
      Real.exp (-a ^ 2 / (4 * (a + (m : ℝ)))) := by
  let μ := TauCeti.Probability.negativeBinomialMeasure (m : ℝ) (1 / 2)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_nb_half m
  rcases lt_trichotomy a (m : ℝ) with ham | rfl | hma
  · let y : ℝ := a / (m : ℝ)
    have hy_pos : 0 < y := div_pos ha hm_pos
    have hy_mem : y ∈ Ico (0 : ℝ) 1 := ⟨hy_pos.le, (div_lt_one hm_pos).mpr ham⟩
    have hratio_gt : 1 < (2 - y) / (2 * (1 - y)) := by
      rw [one_lt_div (by linarith [hy_mem.2])]
      linarith [hy_pos]
    let t : ℝ := Real.log ((2 - y) / (2 * (1 - y)))
    have ht_pos : 0 < t := Real.log_pos hratio_gt
    have hexp_neg_t : Real.exp (-t) = 2 * (1 - y) / (2 - y) := by
      rw [Real.exp_neg, Real.exp_log (by linarith [hy_mem.2]), inv_div]
    have hdom : (1 - (1 / 2 : ℝ)) * Real.exp (-t) < 1 := by
      rw [hexp_neg_t]
      have hsimp : (1 - (1 / 2 : ℝ)) * (2 * (1 - y) / (2 - y)) = (1 - y) / (2 - y) := by
        field_simp [show (2 - y) ≠ 0 by linarith [hy_mem.2]]
        ring
      rw [hsimp, div_lt_one (by linarith [hy_mem.2])]
      linarith
    have hint := integrable_exp_mul_nb_half hm hdom
    have hchernoff := ProbabilityTheory.measure_le_le_exp_mul_mgf (μ := μ)
      (X := (Nat.cast : ℕ → ℝ)) ((m : ℝ) - a) (neg_nonpos.mpr ht_pos.le) hint
    have hmgf : mgf (Nat.cast : ℕ → ℝ) μ (-t) =
        Real.exp ((Real.log (2 - y) - Real.log 2) * (m : ℝ)) := by
      rw [mgf_cast_nb_half m hdom]
      have hbase : (1 / 2 : ℝ) / (1 - (1 - 1 / 2) * Real.exp (-t)) = (2 - y) / 2 := by
        rw [hexp_neg_t]
        field_simp [show (2 - y) ≠ 0 by linarith [hy_mem.2]]
        ring
      rw [hbase, Real.rpow_def_of_pos (by linarith [hy_mem.2]),
        Real.log_div (by linarith [hy_mem.2]) (by norm_num)]
    have hexp_eq :
        -(-t) * ((m : ℝ) - a) + (Real.log (2 - y) - Real.log 2) * (m : ℝ) =
          -(m : ℝ) * nbLowerRate y := by
      have ht_eq : t = Real.log (2 - y) - (Real.log 2 + Real.log (1 - y)) := by
        dsimp [t]
        rw [Real.log_div (by linarith [hy_mem.2]) (by linarith [hy_mem.2]),
          Real.log_mul (by norm_num) (by linarith [hy_mem.2])]
      have ha_eq : a = (m : ℝ) * y := by
        dsimp [y]
        field_simp [hm_pos.ne']
      rw [ht_eq, ha_eq]
      simp only [nbLowerRate]
      ring
    rw [hmgf, ← Real.exp_add, hexp_eq] at hchernoff
    refine hchernoff.trans (Real.exp_le_exp.mpr ?_)
    have hrate := sq_div_four_le_nbLowerRate hy_mem
    have hdiv : y ^ 2 / (4 * (y + 1)) ≤ y ^ 2 / 4 :=
      div_le_div_of_nonneg_left (sq_nonneg y) (by norm_num) (by linarith [hy_mem.1])
    have hmul : -(m : ℝ) * nbLowerRate y ≤ -(m : ℝ) * (y ^ 2 / (4 * (y + 1))) := by
      nlinarith [hm_pos]
    refine hmul.trans_eq ?_
    dsimp [y]
    field_simp [hm_pos.ne']
  · have hset : {k : ℕ | (k : ℝ) ≤ (m : ℝ) - (m : ℝ)} = ({0} : Set ℕ) := by
      ext k
      simp only [sub_self, mem_ofPred_eq, Nat.cast_nonpos, mem_singleton_iff]
    rw [hset, TauCeti.Probability.negativeBinomialMeasure_real_singleton_zero
      (Nat.cast_nonneg m) (by norm_num) (by norm_num)]
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2), one_div, Real.log_inv]
    refine Real.exp_le_exp.mpr ?_
    have hrhs : -(m : ℝ) ^ 2 / (4 * ((m : ℝ) + (m : ℝ))) = -(m : ℝ) / 8 := by
      field_simp [hm_pos.ne']
      ring
    rw [hrhs]
    nlinarith [Real.log_two_gt_d9, hm_pos]
  · have hset : {k : ℕ | (k : ℝ) ≤ (m : ℝ) - a} = ∅ := by
      ext k
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    rw [hset, measureReal_empty]
    positivity

/-- Two-sided Chernoff tail bound for a negative binomial random variable
$\eta \sim \mathrm{NB}(m, 1 / 2)$ with integer shape $m \in \mathbb{N}$ and deviation $a \ge 0$. -/
theorem negativeBinomialMeasure_half_nat_abs_sub_ge_le (m : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (TauCeti.Probability.negativeBinomialMeasure (m : ℝ) (1 / 2)).real
        {k : ℕ | a ≤ |(k : ℝ) - (m : ℝ)|} ≤
      2 * Real.exp (-a ^ 2 / (4 * (a + (m : ℝ)))) := by
  let μ := TauCeti.Probability.negativeBinomialMeasure (m : ℝ) (1 / 2)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_nb_half m
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hle : μ.real {k : ℕ | (0 : ℝ) ≤ |(k : ℝ) - (m : ℝ)|} ≤ 1 :=
      (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    have hrhs : Real.exp (-(0 : ℝ) ^ 2 / (4 * (0 + (m : ℝ)))) = 1 := by simp
    rw [hrhs]
    linarith
  · rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have hzero : μ = Measure.dirac 0 := by
        simpa [μ] using TauCeti.Probability.negativeBinomialMeasure_zero (by norm_num) (by norm_num)
      have h0 : (0 : ℕ) ∉ {k : ℕ | a ≤ |(k : ℝ) - ((0 : ℕ) : ℝ)|} := by
        simp only [mem_ofPred_eq, Nat.cast_zero, sub_zero, abs_zero, not_le]
        exact ha_pos
      change μ.real {k : ℕ | a ≤ |(k : ℝ) - ((0 : ℕ) : ℝ)|} ≤ _
      rw [hzero, Measure.dirac_real_apply, Set.indicator_of_notMem h0]
      positivity
    · have hsub :
          {k : ℕ | a ≤ |(k : ℝ) - (m : ℝ)|} ⊆
            {k : ℕ | (m : ℝ) + a ≤ (k : ℝ)} ∪ {k : ℕ | (k : ℝ) ≤ (m : ℝ) - a} := by
        intro k hk
        simp only [mem_ofPred_eq, mem_union] at hk ⊢
        rcases le_abs'.mp hk with h1 | h2
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)
      have hunion := (measureReal_mono (μ := μ) hsub).trans
        (measureReal_union_le (μ := μ) {k : ℕ | (m : ℝ) + a ≤ (k : ℝ)}
          {k : ℕ | (k : ℝ) ≤ (m : ℝ) - a})
      have hup := negativeBinomialMeasure_half_upper_tail hm_pos ha_pos
      have hlo := negativeBinomialMeasure_half_lower_tail hm_pos ha_pos
      linarith

end TailLemmas

/-! ### Negative binomial coupling and Theorem `T2`(a) -/

section NegativeBinomialBridge

private lemma sum_negBinom_range_eq_player1Wins {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range n,
        (Nat.choose (n + k - 1) k : ℝ) * p ^ n * (1 - p) ^ k =
      (constRoundMeasure p n).real {ω | player1Wins n ω} := by
  have hterm :
      ∀ k ∈ Finset.range n,
        (Nat.choose (n + k - 1) k : ℝ) * p ^ n * (1 - p) ^ k =
          (constRoundMeasure p n).real {ω | player1Wins n ω ∧ opponentWins n ω = k} :=
    fun k hk ↦ (constRoundMeasure_real_player1Wins_and_opponentWins hp0 hp1 hn
      (Finset.mem_range.mp hk)).symm
  rw [Finset.sum_congr rfl hterm]
  have hunion :
      {ω : GamePath n | player1Wins n ω} =
        ⋃ k ∈ Finset.range n, {ω : GamePath n | player1Wins n ω ∧ opponentWins n ω = k} := by
    ext ω
    simp [opponentWins_lt hn ω]
  rw [hunion, measureReal_biUnion_finset
    (fun k₁ _ k₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ by
      simp only [Set.mem_ofPred_eq] at h1 h2
      exact hne (h1.2.symm.trans h2.2))
    (fun _ _ ↦ (Set.to_countable _).measurableSet)]

private lemma sum_negBinom_range_eq_player2Wins {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range n,
        (Nat.choose (n + k - 1) k : ℝ) * (1 - p) ^ n * p ^ k =
      (constRoundMeasure p n).real {ω | player2Wins n ω} := by
  have hterm :
      ∀ k ∈ Finset.range n,
        (Nat.choose (n + k - 1) k : ℝ) * (1 - p) ^ n * p ^ k =
          (constRoundMeasure p n).real {ω | player2Wins n ω ∧ opponentWins n ω = k} :=
    fun k hk ↦ (constRoundMeasure_real_player2Wins_and_opponentWins hp0 hp1 hn
      (Finset.mem_range.mp hk)).symm
  rw [Finset.sum_congr rfl hterm]
  have hunion :
      {ω : GamePath n | player2Wins n ω} =
        ⋃ k ∈ Finset.range n, {ω : GamePath n | player2Wins n ω ∧ opponentWins n ω = k} := by
    ext ω
    simp [opponentWins_lt hn ω]
  rw [hunion, measureReal_biUnion_finset
    (fun k₁ _ k₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ by
      simp only [Set.mem_ofPred_eq] at h1 h2
      exact hne (h1.2.symm.trans h2.2))
    (fun _ _ ↦ (Set.to_countable _).measurableSet)]

/-- Singleton probability mass of `negativeBinomialMeasure (n : ℝ) p` for integer shape `n ≥ 1`. -/
theorem negativeBinomialMeasure_nat_real_singleton {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (TauCeti.Probability.negativeBinomialMeasure (n : ℝ) p).real {k} =
      (Nat.choose (n + k - 1) k : ℝ) * p ^ n * (1 - p) ^ k := by
  rw [TauCeti.Probability.negativeBinomialMeasure_real_singleton (Nat.cast_nonneg n) hp0 hp1 k,
    TauCeti.Probability.negativeBinomialWeightReal_eq_coeff (Nat.cast_nonneg n) k]
  rw [show p.rpow (n : ℝ) = p ^ n from Real.rpow_natCast p n]
  have hmc : Ring.multichoose (n : ℝ) k = (Nat.choose (n + k - 1) k : ℝ) := by
    rw [Ring.multichoose_eq,
      show (n : ℝ) + (k : ℝ) - 1 = ((n + k - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega)]; push_cast; ring,
      Ring.choose_natCast]
  rw [hmc]

/-- Upper-tail bound $\mathbb{P}(\mathrm{NB}(n, p) \ge n) \le (4pq)^n$ for $p \in (1/2, 1]$. -/
theorem negativeBinomialMeasure_ge_le {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) :
    (TauCeti.Probability.negativeBinomialMeasure (n : ℝ) p).real {k : ℕ | n ≤ k} ≤
      (4 * p * (1 - p)) ^ n := by
  rcases eq_or_lt_of_le hp1 with rfl | hp1'
  · have hdir : TauCeti.Probability.negativeBinomialMeasure (n : ℝ) 1 = Measure.dirac 0 :=
      TauCeti.Probability.negativeBinomialMeasure_eq_dirac_of_successProbability_eq_one
        (Nat.cast_nonneg n)
    have h0 : (0 : ℕ) ∉ {k : ℕ | n ≤ k} := by
      simp only [mem_ofPred_eq, not_le]
      omega
    rw [hdir, Measure.dirac_real_apply, Set.indicator_of_notMem h0]
    simp
  · let q : ℝ := 1 - p
    have hq0 : 0 < q := sub_pos.mpr hp1'
    have h2q_lt : 2 * q < 1 := by dsimp [q]; linarith
    let μ := TauCeti.Probability.negativeBinomialMeasure (n : ℝ) p
    have : IsProbabilityMeasure μ :=
      TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure (Nat.cast_nonneg n)
        (by linarith) hp1
    let t : ℝ := -Real.log (2 * q)
    have ht0 : 0 ≤ t := neg_nonneg.mpr (Real.log_nonpos (by positivity) h2q_lt.le)
    have hexp_t : Real.exp t = (2 * q)⁻¹ := by
      rw [Real.exp_neg, Real.exp_log (by positivity)]
    have hdom : (1 - p) * Real.exp t < 1 := by
      change q * Real.exp t < 1
      rw [hexp_t]
      have : q * (2 * q)⁻¹ = 1 / 2 := by field_simp [hq0.ne']
      linarith
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hint : Integrable (fun k : ℕ ↦ Real.exp (t * (k : ℝ))) μ := by
      have hiff := TauCeti.Probability.integrable_exp_mul_id_map_cast_negativeBinomialMeasure_iff
        hn_pos (by linarith : 0 < p) t
      have hcomp : ((fun x : ℝ ↦ Real.exp (t * x)) ∘ (Nat.cast : ℕ → ℝ)) =
          fun k : ℕ ↦ Real.exp (t * (k : ℝ)) := rfl
      rw [← hcomp, ← (MeasurableEmbedding.natCast (α := ℝ)).integrable_map_iff]
      exact hiff.mpr hdom
    have hset : {k : ℕ | n ≤ k} = {k : ℕ | (n : ℝ) ≤ (k : ℝ)} := by
      ext k; simp
    rw [hset]
    have hchernoff := ProbabilityTheory.measure_ge_le_exp_mul_mgf (μ := μ)
      (X := (Nat.cast : ℕ → ℝ)) (n : ℝ) ht0 hint
    have hmgf : mgf (Nat.cast : ℕ → ℝ) μ t = (2 * p) ^ n := by
      have hmap : mgf (Nat.cast : ℕ → ℝ) μ t = mgf id (μ.map (Nat.cast : ℕ → ℝ)) t :=
        congrFun (ProbabilityTheory.mgf_id_map
          (by fun_prop : AEMeasurable (Nat.cast : ℕ → ℝ) μ)).symm t
      rw [hmap, TauCeti.Probability.mgf_id_map_cast_negativeBinomialMeasure
        (Nat.cast_nonneg n) (by linarith) hp1 hdom]
      rw [show (p / (1 - (1 - p) * Real.exp t)).rpow (n : ℝ) =
        (p / (1 - (1 - p) * Real.exp t)) ^ n from Real.rpow_natCast _ n]
      congr 1
      change (p / (1 - q * Real.exp t)) = 2 * p
      rw [hexp_t]
      have hhalf : 1 - q * (2 * q)⁻¹ = 1 / 2 := by field_simp [hq0.ne']; norm_num
      rw [hhalf]
      ring
    have hexp_tn : Real.exp (-t * (n : ℝ)) = (2 * q) ^ n := by
      have : -t * (n : ℝ) = (n : ℝ) * Real.log (2 * q) := by dsimp [t]; ring
      rw [this, Real.exp_nat_mul, Real.exp_log (by positivity)]
    rw [hmgf, hexp_tn] at hchernoff
    refine hchernoff.trans_eq ?_
    rw [← mul_pow]
    congr 1
    dsimp [q]
    ring

/-- The probability that Player 2 wins the match equals $\mathbb{P}(\mathrm{NB}(n, p) \ge n)$. -/
theorem player2Wins_real_eq_nb_ge {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) :
    (constRoundMeasure p n).real {ω | player2Wins n ω} =
      (TauCeti.Probability.negativeBinomialMeasure (n : ℝ) p).real {k : ℕ | n ≤ k} := by
  let μ := TauCeti.Probability.negativeBinomialMeasure (n : ℝ) p
  have : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure (Nat.cast_nonneg n) hp0 hp1
  have hcomp :
      (constRoundMeasure p n).real {ω | player1Wins n ω} +
        (constRoundMeasure p n).real {ω | player2Wins n ω} = 1 := by
    rw [← sum_negBinom_range_eq_player1Wins hp0.le hp1 hn,
      ← sum_negBinom_range_eq_player2Wins hp0.le hp1 hn, ← Finset.sum_add_distrib]
    convert sum_choose_mul_pow_add_pow_eq_one hp0.le hp1 hn using 2 with k
    ring
  have hnb_lt : μ.real {k : ℕ | k < n} =
      (constRoundMeasure p n).real {ω | player1Wins n ω} := by
    have hset : {k : ℕ | k < n} = ⋃ k ∈ Finset.range n, ({k} : Set ℕ) := by
      ext k; simp
    rw [hset, measureReal_biUnion_finset
      (fun k₁ _ k₂ _ hne ↦ Set.disjoint_singleton.mpr hne) (fun _ _ ↦ measurableSet_singleton _),
      ← sum_negBinom_range_eq_player1Wins hp0.le hp1 hn]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact negativeBinomialMeasure_nat_real_singleton hp0 hp1 hn k
  have hnb_compl : μ.real {k : ℕ | k < n} + μ.real {k : ℕ | n ≤ k} = 1 := by
    have hunion : {k : ℕ | k < n} ∪ {k : ℕ | n ≤ k} = Set.univ := by
      ext k; simp [lt_or_ge]
    have hdisj : Disjoint {k : ℕ | k < n} {k : ℕ | n ≤ k} := by
      rw [Set.disjoint_left]; intro k h1 h2; simp at h1 h2; omega
    rw [← measureReal_union hdisj measurableSet_Ici, hunion, probReal_univ]
  linarith

/-- The probability that Player 2 wins the match is at most $(4pq)^n$ for $p \in [1/2, 1]$. -/
theorem player2Wins_real_le {p : ℝ} (hp0 : 1 / 2 ≤ p) (hp1 : p ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) :
    (constRoundMeasure p n).real {ω | player2Wins n ω} ≤ (4 * p * (1 - p)) ^ n := by
  rcases eq_or_lt_of_le hp0 with rfl | hp0'
  · have hle : (constRoundMeasure (1 / 2) n).real {ω | player2Wins n ω} ≤ 1 :=
      (measureReal_mono (subset_univ _)).trans_eq (by simp)
    have h4 : 4 * (1 / 2 : ℝ) * (1 - 1 / 2) = 1 := by norm_num
    rw [h4, one_pow]
    exact hle
  · rw [player2Wins_real_eq_nb_ge (by linarith) hp1 hn]
    exact negativeBinomialMeasure_ge_le hp0' hp1 hn

/-- Negative binomial approximation error bound: for $p \in [1/2, 1]$ ($q = 1 - p$) and all
$0 \le k < n$, $|\mathbb{P}(W_{n,p} = k) - \binom{n + k - 1}{n - 1} q^k p^n| \le (4pq)^n$. -/
theorem constRoundMeasure_real_opponentWins_sub_le {p : ℝ} (hp0 : 1 / 2 ≤ p) (hp1 : p ≤ 1)
    {n k : ℕ} (hn : 1 ≤ n) (hk : k < n) :
    |(constRoundMeasure p n).real {ω | opponentWins n ω = k} -
        (Nat.choose (n + k - 1) (n - 1) : ℝ) * (1 - p) ^ k * p ^ n| ≤
      (4 * p * (1 - p)) ^ n := by
  rw [constRoundMeasure_real_opponentWins (by linarith) hp1 hn hk]
  have hchoose : Nat.choose (n + k - 1) (n - 1) = Nat.choose (n + k - 1) k := by
    have hsymm := Nat.choose_symm (by omega : n - 1 ≤ n + k - 1)
    have hsubk : n + k - 1 - (n - 1) = k := by omega
    rw [hsubk] at hsymm
    exact hsymm.symm
  rw [hchoose]
  have hdiff :
      (Nat.choose (n + k - 1) k : ℝ) * (p ^ n * (1 - p) ^ k + (1 - p) ^ n * p ^ k) -
          (Nat.choose (n + k - 1) k : ℝ) * (1 - p) ^ k * p ^ n =
        (constRoundMeasure p n).real {ω | player2Wins n ω ∧ opponentWins n ω = k} := by
    rw [constRoundMeasure_real_player2Wins_and_opponentWins (by linarith) hp1 hn hk]
    ring
  rw [hdiff, abs_of_nonneg measureReal_nonneg]
  refine (measureReal_mono ?_).trans (player2Wins_real_le hp0 hp1 hn)
  intro ω hω
  exact hω.1

end NegativeBinomialBridge

end Papers.arxiv_2506_08782
