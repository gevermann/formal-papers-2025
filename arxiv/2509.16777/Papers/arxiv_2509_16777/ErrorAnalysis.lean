module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seonggeun Park, "Explicit Quantum Circuits
   for Simulating Linear Differential Equations via Dilation", arXiv:2509.16777,
   https://arxiv.org/abs/2509.16777. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2509_16777.ContinuousDilation
public import Papers.arxiv_2509_16777.Discretization
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Local Consistency and Finite Propagation Lemmas (Section 3)

Formalization of Lemmas 5, 6, 9, and Corollary 7 of Seonggeun Park, *Explicit Quantum Circuits for
Simulating Linear Differential Equations via Dilation* (`arXiv:2509.16777`, `main.tex:467-655`).

## Main definitions

* `Papers.arxiv_2509_16777.idealDecay`, `idealProfile`: exact dilation decay `y(t)` and
  separated profile `u(t, p) = y(t) g(p)` (`lem:kappa`).
* `Papers.arxiv_2509_16777.constC`: consistency constant `C(θ) = (θ/12) β(β-1)(2β-1)`
  (`main.tex:453`, `cor:g`).
* `Papers.arxiv_2509_16777.projP`, `opFhHat`: interior projector `P = I - e_M e_Mᵀ` and
  projected skew-Hermitian operator `F̂_h = P F_h P` (`main.tex:583`).

## Main results

* `Papers.arxiv_2509_16777.idealProfile_solves_pde`: Lemma 5 (`lem:kappa`, `main.tex:469-489`).
* `Papers.arxiv_2509_16777.lem_interior_literal_counterexample`: explicit degree-11 polynomial
  counterexample to the literal statement of Lemma 6 (`lem:interior`, `main.tex:512-522`), where
  `ξ_i ≠ p_i` prevents bounding `|v''(p_i) + (2p_i/3) v'''(ξ_i)|` by `‖v'' + (2p/3) v'''‖_∞`.
* `Papers.arxiv_2509_16777.lem_interior_exact_remainder`, `lem_interior_repaired`,
  `lem_interior_zero_bound`: exact integral-remainder identity and sharp repaired bounds for
  Lemma 6 (`main.tex:512-546`).
* `Papers.arxiv_2509_16777.cor_g_all_nonlast`: Corollary 7 (`cor:g`, `main.tex:548-566`),
  established for all `0 ≤ i ≤ M - 1`.
* `Papers.arxiv_2509_16777.opFh_pow_eq_zero_of_dist_gt` and `opFh_pow_norm_le`: Lemma 9
  (`lem:cone`, `main.tex:626-655`).
* `Papers.arxiv_2509_16777.exp_opFh_entry_last_bound`: tail bound
  `|(exp(c F_h))_{i,M}| ≤ 2·2^{-M/4}` for `i ≤ 3M/4` and `|c| ≤ 1/(8e)` (`main.tex:727-740`).
-/

public section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace Papers.arxiv_2509_16777

section IdealSolution

/-- Exact scalar decay `y(t) = exp(-∫₀ᵗ κ(s) ds)` solving `y'(t) = -κ(t) y(t)`, `y(0) = 1`
(`lem:kappa`, `main.tex:476-480`). -/
noncomputable def idealDecay (κ : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-(∫ s in (0 : ℝ)..t, κ s))

theorem idealDecay_eq (κ : ℝ → ℝ) (t : ℝ) :
    idealDecay κ t = Real.exp (-(∫ s in (0 : ℝ)..t, κ s)) := by
  unfold idealDecay; rfl

/-- Separated exact dilation profile `u(t, p) = y(t) g(p)` (`lem:kappa`, `main.tex:472`). -/
noncomputable def idealProfile (θ : ℝ) (κ : ℝ → ℝ) (t p : ℝ) : ℂ :=
  ((idealDecay κ t : ℝ) : ℂ) * continuousR θ p

theorem idealProfile_eq (θ : ℝ) (κ : ℝ → ℝ) (t p : ℝ) :
    idealProfile θ κ t p = ((idealDecay κ t : ℝ) : ℂ) * continuousR θ p := by
  unfold idealProfile; rfl

theorem idealDecay_zero (κ : ℝ → ℝ) : idealDecay κ 0 = 1 := by
  simp [idealDecay]

theorem idealDecay_pos (κ : ℝ → ℝ) (t : ℝ) : 0 < idealDecay κ t :=
  Real.exp_pos _

theorem idealDecay_le_one {κ : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hκ : ∀ s ∈ Set.Icc 0 t, 0 ≤ κ s) :
    idealDecay κ t ≤ 1 := by
  unfold idealDecay
  rw [Real.exp_le_one_iff, neg_nonpos]
  exact intervalIntegral.integral_nonneg ht hκ

theorem hasDerivAt_idealDecay {κ : ℝ → ℝ} (hκ : Continuous κ) (t : ℝ) :
    HasDerivAt (idealDecay κ) (-κ t * idealDecay κ t) t := by
  unfold idealDecay
  have hint : HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..x, κ s) (κ t) t :=
    intervalIntegral.integral_hasDerivAt_right (hκ.intervalIntegrable 0 t)
      (hκ.stronglyMeasurableAtFilter _ _) hκ.continuousAt
  have hneg : HasDerivAt (fun x ↦ -(∫ s in (0 : ℝ)..x, κ s)) (-κ t) t := hint.neg
  simpa [mul_comm] using hneg.exp

theorem continuous_idealDecay {κ : ℝ → ℝ} (hκ : Continuous κ) : Continuous (idealDecay κ) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_idealDecay hκ t).continuousAt

/-- **Lemma 5** (`lem:kappa`, `main.tex:469-489`):
`u(t, p) = y(t) g(p)` solves the exact dilation PDE `u_t(t, p) = -θ κ(t) F u(t, p)` with
`u(0, p) = g(p)` for `p > 0`, with `0 < y(t) ≤ 1` whenever `κ ≥ 0` on `[0, t]`. -/
theorem idealProfile_solves_pde {θ : ℝ} (hθ : θ ≠ 0) {κ : ℝ → ℝ} (hκ : Continuous κ)
    {p : ℝ} (hp : 0 < p) (t : ℝ) :
    idealProfile θ κ 0 p = continuousR θ p ∧
      HasDerivAt (fun s ↦ idealProfile θ κ s p)
        (-((θ * κ t : ℝ) : ℂ) * continuousF (idealProfile θ κ t) p) t := by
  constructor
  · simp [idealProfile, idealDecay_zero]
  · have hdy : HasDerivAt (fun s ↦ ((idealDecay κ s : ℝ) : ℂ))
        (((-κ t * idealDecay κ t : ℝ) : ℂ)) t :=
      (hasDerivAt_idealDecay hκ t).ofReal_comp
    have hdu : HasDerivAt (fun s ↦ idealProfile θ κ s p)
        (((-κ t * idealDecay κ t : ℝ) : ℂ) * continuousR θ p) t := by
      simpa [idealProfile] using hdy.mul_const (continuousR θ p)
    have hFu : continuousF (idealProfile θ κ t) p =
        ((idealDecay κ t : ℝ) : ℂ) * continuousF (continuousR θ) p := by
      rw [continuousF_apply, continuousF_apply]
      have hfn : idealProfile θ κ t = fun x ↦ ((idealDecay κ t : ℝ) : ℂ) * continuousR θ x := by
        funext x; unfold idealProfile; rfl
      rw [hfn, deriv_const_mul_field]
      ring
    have heig := continuousFTheta_r_eq_of_pos hθ hp
    rw [continuousFTheta_apply] at heig
    convert hdu using 1
    rw [hFu]
    calc -((θ * κ t : ℝ) : ℂ) * (((idealDecay κ t : ℝ) : ℂ) * continuousF (continuousR θ) p)
        = -((κ t : ℂ) * ((idealDecay κ t : ℝ) : ℂ)) *
            ((θ : ℂ) * continuousF (continuousR θ) p) := by
          push_cast; ring
      _ = -((κ t : ℂ) * ((idealDecay κ t : ℝ) : ℂ)) * continuousR θ p := by rw [heig]
      _ = (((-κ t * idealDecay κ t : ℝ) : ℂ)) * continuousR θ p := by push_cast; ring

end IdealSolution

section InteriorConsistency

private lemma iteratedDerivWithin_Icc_eq_iteratedDeriv {v : ℝ → ℝ} {a b x : ℝ} {n k : ℕ}
    (hv : ContDiffOn ℝ n v (Set.Icc a b)) (hx : x ∈ Set.Ioo a b) (hk : k ≤ n) :
    iteratedDerivWithin k v (Set.Icc a b) x = iteratedDeriv k v x :=
  iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (lt_trans hx.1 hx.2))
    ((hv.contDiffAt (Filter.mem_of_superset (IsOpen.mem_nhds isOpen_Ioo hx)
      Set.Ioo_subset_Icc_self)).of_le (by exact_mod_cast hk))
    (Set.Ioo_subset_Icc_self hx)

private lemma iteratedDerivWithin_subset_eq {v : ℝ → ℝ} {s t : Set ℝ} {n : ℕ}
    (hv : ContDiffOn ℝ n v t) (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t) (hst : s ⊆ t) :
    ∀ k ≤ n, ∀ x ∈ s, iteratedDerivWithin k v s x = iteratedDerivWithin k v t x := by
  intro k
  induction k with
  | zero =>
    intro _ x _
    simp [iteratedDerivWithin_zero]
  | succ k ih =>
    intro hk x hx
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ]
    have heq : Set.EqOn (iteratedDerivWithin k v s) (iteratedDerivWithin k v t) s :=
      fun y hy ↦ ih (by omega) y hy
    rw [derivWithin_congr heq (heq hx)]
    exact derivWithin_subset hst (hs x hx)
      ((hv.differentiableOn_iteratedDerivWithin (by exact_mod_cast (by omega : k < n)) ht) x
        (hst hx))

private lemma taylorWithinEval_two_eq {v : ℝ → ℝ} {s : Set ℝ} {x₀ x : ℝ}
    (h1 : iteratedDerivWithin 1 v s x₀ = deriv v x₀)
    (h2 : iteratedDerivWithin 2 v s x₀ = iteratedDeriv 2 v x₀) :
    taylorWithinEval v 2 s x₀ x =
      v x₀ + (x - x₀) * deriv v x₀ + (x - x₀) ^ 2 / 2 * iteratedDeriv 2 v x₀ := by
  rw [taylor_within_apply]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
    pow_zero, pow_one, inv_one, one_mul, iteratedDerivWithin_zero, h1, h2, smul_eq_mul]
  ring

/-- **Repaired Lemma 6 (Exact Taylor/Peano representation)** (`lem:interior`, `main.tex:535`):
For `v ∈ C³[0, 1]`, `M ≥ 2`, and any interior index `1 ≤ i ≤ M - 1`, there exists
`ξ ∈ [p_{i-1}, p_{i+1}]` such that
`(F_h v)_i - (F v)(p_i) = (h² / 4) v''(p_i) + (p_i h² / 6) v'''_{[0,1]}(ξ)`. -/
theorem lem_interior_exact_remainder {v : ℝ → ℝ}
    (hv : ContDiffOn ℝ 3 v (Set.Icc (0 : ℝ) 1))
    {M : ℕ} (hM : 2 ≤ M) (i : Fin (M + 1)) (hi1 : 1 ≤ i.val) (hiM : i.val ≤ M - 1) :
    ∃ ξ ∈ Set.Icc (gridNode M ⟨i.val - 1, by omega⟩) (gridNode M ⟨i.val + 1, by omega⟩),
      (opFh M *ᵥ (fun j ↦ (v (gridNode M j) : ℂ))) i -
          continuousF (fun p ↦ (v p : ℂ)) (gridNode M i) =
        (((gridStep M ^ 2 / 4 * iteratedDeriv 2 v (gridNode M i) +
            gridNode M i * gridStep M ^ 2 / 6 *
              iteratedDerivWithin 3 v (Set.Icc (0 : ℝ) 1) ξ : ℝ) : ℂ)) := by
  have hM_pos : 0 < M := by omega
  have hM_rpos : (0 : ℝ) < M := by positivity
  set h : ℝ := gridStep M
  set p : ℝ := gridNode M i
  set pm : ℝ := gridNode M ⟨i.val - 1, by omega⟩
  set pp : ℝ := gridNode M ⟨i.val + 1, by omega⟩
  have hh_pos : 0 < h := gridStep_pos hM_pos
  have hp_pos : 0 < p := by
    rw [show p = (i.val : ℝ) / (M : ℝ) from gridNode_eq M i]
    have : (0 : ℝ) < i.val := by exact_mod_cast (by omega : 0 < i.val)
    positivity
  have hpp_eq : pp = p + h := by
    rw [show pp = ((i.val + 1 : ℕ) : ℝ) / (M : ℝ) from gridNode_eq M _,
      show p = (i.val : ℝ) / (M : ℝ) from gridNode_eq M i,
      show h = 1 / (M : ℝ) from gridStep_eq M]
    push_cast
    ring
  have hpm_eq : pm = p - h := by
    rw [show pm = ((i.val - 1 : ℕ) : ℝ) / (M : ℝ) from gridNode_eq M _,
      show p = (i.val : ℝ) / (M : ℝ) from gridNode_eq M i,
      show h = 1 / (M : ℝ) from gridStep_eq M]
    rw [Nat.cast_sub hi1, Nat.cast_one]
    ring
  have hsub_right : Set.uIcc p pp ⊆ Set.Icc (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le (by linarith : p ≤ pp)]
    intro x hx
    exact ⟨le_trans (gridNode_nonneg M i) hx.1, le_trans hx.2 (gridNode_le_one hM_pos _)⟩
  have hsub_left : Set.uIcc p pm ⊆ Set.Icc (0 : ℝ) 1 := by
    rw [Set.uIcc_of_ge (by linarith : pm ≤ p)]
    intro x hx
    exact ⟨le_trans (gridNode_nonneg M _) hx.1, le_trans hx.2 (gridNode_le_one hM_pos i)⟩
  have hsub_both : Set.Icc pm pp ⊆ Set.Icc (0 : ℝ) 1 := fun x hx ↦
    ⟨le_trans (gridNode_nonneg M _) hx.1, le_trans hx.2 (gridNode_le_one hM_pos _)⟩
  have hp_mem_Ioo : p ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨hp_pos, ?_⟩
    rw [show p = (i.val : ℝ) / (M : ℝ) from gridNode_eq M i, div_lt_one hM_rpos]
    exact_mod_cast (by omega : i.val < M)
  have hv_right : ContDiffOn ℝ ((2 + 1 : ℕ) : ℕ) v (Set.uIcc p pp) := hv.mono hsub_right
  have hv_left : ContDiffOn ℝ ((2 + 1 : ℕ) : ℕ) v (Set.uIcc p pm) := hv.mono hsub_left
  have htr := taylor_integral_remainder (f := v) (x := pp) (x₀ := p) (n := 2) hv_right
  have htl := taylor_integral_remainder (f := v) (x := pm) (x₀ := p) (n := 2) hv_left
  have hIcc_d1 : iteratedDerivWithin 1 v (Set.Icc (0 : ℝ) 1) p = deriv v p := by
    rw [iteratedDerivWithin_Icc_eq_iteratedDeriv (n := 3) hv hp_mem_Ioo (by omega),
      iteratedDeriv_one]
  have hIcc_d2 : iteratedDerivWithin 2 v (Set.Icc (0 : ℝ) 1) p = iteratedDeriv 2 v p :=
    iteratedDerivWithin_Icc_eq_iteratedDeriv (n := 3) hv hp_mem_Ioo (by omega)
  have hderiv_agree : ∀ (s : Set ℝ), UniqueDiffOn ℝ s → s ⊆ Set.Icc (0 : ℝ) 1 → p ∈ s →
      ∀ k ≤ 2, iteratedDerivWithin k v s p = iteratedDerivWithin k v (Set.Icc (0 : ℝ) 1) p :=
    fun s hs hsub hps k hk ↦
      iteratedDerivWithin_subset_eq (n := 3) hv hs (uniqueDiffOn_Icc zero_lt_one) hsub k
        (by omega) p hps
  have htr1 : iteratedDerivWithin 1 v (Set.uIcc p pp) p = deriv v p := by
    rw [hderiv_agree (Set.uIcc p pp)
      (by rw [Set.uIcc_of_le (by linarith : p ≤ pp)]; exact uniqueDiffOn_Icc (by linarith))
      hsub_right Set.left_mem_uIcc 1 (by omega), hIcc_d1]
  have htr2 : iteratedDerivWithin 2 v (Set.uIcc p pp) p = iteratedDeriv 2 v p := by
    rw [hderiv_agree (Set.uIcc p pp)
      (by rw [Set.uIcc_of_le (by linarith : p ≤ pp)]; exact uniqueDiffOn_Icc (by linarith))
      hsub_right Set.left_mem_uIcc 2 (by omega), hIcc_d2]
  have htl1 : iteratedDerivWithin 1 v (Set.uIcc p pm) p = deriv v p := by
    rw [hderiv_agree (Set.uIcc p pm)
      (by rw [Set.uIcc_of_ge (by linarith : pm ≤ p)]; exact uniqueDiffOn_Icc (by linarith))
      hsub_left Set.left_mem_uIcc 1 (by omega), hIcc_d1]
  have htl2 : iteratedDerivWithin 2 v (Set.uIcc p pm) p = iteratedDeriv 2 v p := by
    rw [hderiv_agree (Set.uIcc p pm)
      (by rw [Set.uIcc_of_ge (by linarith : pm ≤ p)]; exact uniqueDiffOn_Icc (by linarith))
      hsub_left Set.left_mem_uIcc 2 (by omega), hIcc_d2]
  rw [taylorWithinEval_two_eq htr1 htr2] at htr
  rw [taylorWithinEval_two_eq htl1 htl2] at htl
  set w3 : ℝ → ℝ := iteratedDerivWithin 3 v (Set.Icc (0 : ℝ) 1)
  have hw3_cont : ContinuousOn w3 (Set.Icc (0 : ℝ) 1) :=
    hv.continuousOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Icc zero_lt_one)
  have htr_int : v pp - (v p + h * deriv v p + h ^ 2 / 2 * iteratedDeriv 2 v p) =
      ∫ t in p..pp, ((pp - t) ^ 2 / 2) * w3 t := by
    have hsub_eq : pp - p = h := by linarith
    rw [hsub_eq] at htr
    rw [htr]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have hdw : iteratedDerivWithin (2 + 1) v (Set.uIcc p pp) t = w3 t :=
      iteratedDerivWithin_subset_eq hv
        (by rw [Set.uIcc_of_le (by linarith : p ≤ pp)]; exact uniqueDiffOn_Icc (by linarith))
        (uniqueDiffOn_Icc zero_lt_one) hsub_right 3 le_rfl t ht
    simp only [smul_eq_mul, Nat.factorial_two, Nat.cast_ofNat, hdw]
  have htl_int : v pm - (v p - h * deriv v p + h ^ 2 / 2 * iteratedDeriv 2 v p) =
      -(∫ t in pm..p, ((t - pm) ^ 2 / 2) * w3 t) := by
    have hsub_eq : pm - p = -h := by linarith
    rw [hsub_eq] at htl
    have htl' : v pm - (v p - h * deriv v p + h ^ 2 / 2 * iteratedDeriv 2 v p) =
        ∫ t in p..pm, ((pm - t) ^ 2 / 2) * w3 t := by
      have hl : v p + -h * deriv v p + (-h) ^ 2 / 2 * iteratedDeriv 2 v p =
          v p - h * deriv v p + h ^ 2 / 2 * iteratedDeriv 2 v p := by ring
      rw [← hl, htl]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      have hdw : iteratedDerivWithin (2 + 1) v (Set.uIcc p pm) t = w3 t :=
        iteratedDerivWithin_subset_eq hv
          (by rw [Set.uIcc_of_ge (by linarith : pm ≤ p)]; exact uniqueDiffOn_Icc (by linarith))
          (uniqueDiffOn_Icc zero_lt_one) hsub_left 3 le_rfl t ht
      simp only [smul_eq_mul, Nat.factorial_two, Nat.cast_ofNat, hdw]
    rw [htl', intervalIntegral.integral_symm pm p]
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  set c_plus : ℝ := (2 * (i.val : ℝ) + 1) / 4
  set c_minus : ℝ := (2 * (i.val : ℝ) - 1) / 4
  have hc_plus_pos : 0 < c_plus := by unfold c_plus; positivity
  have hc_minus_pos : 0 < c_minus := by
    unfold c_minus
    have : (1 : ℝ) ≤ i.val := by exact_mod_cast hi1
    linarith
  have hcp_cm_sub : c_plus - c_minus = 1 / 2 := by unfold c_plus c_minus; ring
  have hcp_cm_add : (c_plus + c_minus) * h = p := by
    rw [show p = (i.val : ℝ) / (M : ℝ) from gridNode_eq M i,
      show h = 1 / (M : ℝ) from gridStep_eq M]
    unfold c_plus c_minus
    ring
  set R : ℝ := c_plus * (∫ t in p..pp, ((pp - t) ^ 2 / 2) * w3 t) +
      c_minus * (∫ t in pm..p, ((t - pm) ^ 2 / 2) * w3 t)
  have hreal_defect : c_plus * v pp - c_minus * v pm - (p * deriv v p + (1 / 2) * v p) =
      h ^ 2 / 4 * iteratedDeriv 2 v p + R := by
    have hvpp : v pp = (v p + h * deriv v p + h ^ 2 / 2 * iteratedDeriv 2 v p) +
        ∫ t in p..pp, ((pp - t) ^ 2 / 2) * w3 t := by linarith [htr_int]
    have hvpm : v pm = (v p - h * deriv v p + h ^ 2 / 2 * iteratedDeriv 2 v p) -
        ∫ t in pm..p, ((t - pm) ^ 2 / 2) * w3 t := by linarith [htl_int]
    rw [hvpp, hvpm]
    calc c_plus * (v p + h * deriv v p + h ^ 2 / 2 * iteratedDeriv 2 v p +
            ∫ t in p..pp, ((pp - t) ^ 2 / 2) * w3 t) -
          c_minus * (v p - h * deriv v p + h ^ 2 / 2 * iteratedDeriv 2 v p -
            ∫ t in pm..p, ((t - pm) ^ 2 / 2) * w3 t) -
          (p * deriv v p + 1 / 2 * v p)
        = (c_plus - c_minus - 1 / 2) * v p + ((c_plus + c_minus) * h - p) * deriv v p +
            (c_plus - c_minus) * (h ^ 2 / 2) * iteratedDeriv 2 v p + R := by unfold R; ring
      _ = h ^ 2 / 4 * iteratedDeriv 2 v p + R := by
          rw [hcp_cm_sub, hcp_cm_add]; ring
  have hw_right : ∫ t in p..pp, ((pp - t) ^ 2 / 2) = h ^ 3 / 6 := by
    have hftc : ∫ t in p..pp, ((pp - t) ^ 2 / 2) =
        (-(pp - pp) ^ 3 / 6) - (-(pp - p) ^ 3 / 6) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ -(pp - t) ^ 3 / 6)
        (fun t _ ↦ ?_)
        (((continuous_const.sub continuous_id).pow 2 |>.div_const 2).intervalIntegrable p pp)
      have hd1 : HasDerivAt (fun t ↦ pp - t) (-1) t := by
        simpa using (hasDerivAt_const t pp).fun_sub (hasDerivAt_id t)
      have hd2 := hd1.pow 3
      convert (hd2.neg.div_const 6) using 1
      ring
    rw [hftc, sub_self]
    have hsub : pp - p = h := by linarith
    rw [hsub]
    ring
  have hw_left : ∫ t in pm..p, ((t - pm) ^ 2 / 2) = h ^ 3 / 6 := by
    have hftc : ∫ t in pm..p, ((t - pm) ^ 2 / 2) =
        ((p - pm) ^ 3 / 6) - ((pm - pm) ^ 3 / 6) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ (t - pm) ^ 3 / 6)
        (fun t _ ↦ ?_)
        (((continuous_id.sub continuous_const).pow 2 |>.div_const 2).intervalIntegrable pm p)
      have hd1 : HasDerivAt (fun t ↦ t - pm) 1 t := by
        simpa using (hasDerivAt_id t).fun_sub (hasDerivAt_const t pm)
      have hd2 := hd1.pow 3
      convert (hd2.div_const 6) using 1
      ring
    rw [hftc, sub_self]
    have hsub : p - pm = h := by linarith
    rw [hsub]
    ring
  have hweight_total : c_plus * (h ^ 3 / 6) + c_minus * (h ^ 3 / 6) = p * h ^ 2 / 6 := by
    calc c_plus * (h ^ 3 / 6) + c_minus * (h ^ 3 / 6)
        = ((c_plus + c_minus) * h) * h ^ 2 / 6 := by ring
      _ = p * h ^ 2 / 6 := by rw [hcp_cm_add]
  have hne_Icc : (Set.Icc pm pp).Nonempty := ⟨p, by linarith, by linarith⟩
  obtain ⟨xmin, hxmin_mem, hxmin⟩ := isCompact_Icc.exists_isMinOn hne_Icc (hw3_cont.mono hsub_both)
  obtain ⟨xmax, hxmax_mem, hxmax⟩ := isCompact_Icc.exists_isMaxOn hne_Icc (hw3_cont.mono hsub_both)
  have hint_r : IntervalIntegrable (fun t ↦ (pp - t) ^ 2 / 2 * w3 t) MeasureTheory.volume p pp :=
    (((continuous_const.sub continuous_id).pow 2 |>.div_const 2).continuousOn.mul
      (hw3_cont.mono hsub_right)).intervalIntegrable
  have hint_l : IntervalIntegrable (fun t ↦ (t - pm) ^ 2 / 2 * w3 t) MeasureTheory.volume pm p :=
    (((continuous_id.sub continuous_const).pow 2 |>.div_const 2).continuousOn.mul
      (hw3_cont.mono (by rw [Set.uIcc_comm]; exact hsub_left))).intervalIntegrable
  have hR_ge : w3 xmin * (p * h ^ 2 / 6) ≤ R := by
    have h1 : w3 xmin * (h ^ 3 / 6) ≤ ∫ t in p..pp, ((pp - t) ^ 2 / 2) * w3 t := by
      rw [← hw_right, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by linarith)
        ((continuous_const.mul
          ((continuous_const.sub continuous_id).pow 2 |>.div_const 2)).intervalIntegrable p pp)
        hint_r fun t ht ↦ ?_
      rw [mul_comm (w3 xmin)]
      exact mul_le_mul_of_nonneg_left (hxmin ⟨by linarith [ht.1], ht.2⟩) (by positivity)
    have h2 : w3 xmin * (h ^ 3 / 6) ≤ ∫ t in pm..p, ((t - pm) ^ 2 / 2) * w3 t := by
      rw [← hw_left, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by linarith)
        ((continuous_const.mul
          ((continuous_id.sub continuous_const).pow 2 |>.div_const 2)).intervalIntegrable pm p)
        hint_l fun t ht ↦ ?_
      rw [mul_comm (w3 xmin)]
      exact mul_le_mul_of_nonneg_left (hxmin ⟨ht.1, by linarith [ht.2]⟩) (by positivity)
    have hcomb : c_plus * (w3 xmin * (h ^ 3 / 6)) + c_minus * (w3 xmin * (h ^ 3 / 6)) ≤ R :=
      add_le_add (mul_le_mul_of_nonneg_left h1 hc_plus_pos.le)
        (mul_le_mul_of_nonneg_left h2 hc_minus_pos.le)
    calc w3 xmin * (p * h ^ 2 / 6)
        = w3 xmin * (c_plus * (h ^ 3 / 6) + c_minus * (h ^ 3 / 6)) := by rw [hweight_total]
      _ = c_plus * (w3 xmin * (h ^ 3 / 6)) + c_minus * (w3 xmin * (h ^ 3 / 6)) := by ring
      _ ≤ R := hcomb
  have hR_le : R ≤ w3 xmax * (p * h ^ 2 / 6) := by
    have h1 : (∫ t in p..pp, ((pp - t) ^ 2 / 2) * w3 t) ≤ w3 xmax * (h ^ 3 / 6) := by
      rw [← hw_right, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by linarith) hint_r
        ((continuous_const.mul
          ((continuous_const.sub continuous_id).pow 2 |>.div_const 2)).intervalIntegrable p pp)
        fun t ht ↦ ?_
      rw [mul_comm (w3 xmax)]
      exact mul_le_mul_of_nonneg_left (hxmax ⟨by linarith [ht.1], ht.2⟩) (by positivity)
    have h2 : (∫ t in pm..p, ((t - pm) ^ 2 / 2) * w3 t) ≤ w3 xmax * (h ^ 3 / 6) := by
      rw [← hw_left, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by linarith) hint_l
        ((continuous_const.mul
          ((continuous_id.sub continuous_const).pow 2 |>.div_const 2)).intervalIntegrable pm p)
        fun t ht ↦ ?_
      rw [mul_comm (w3 xmax)]
      exact mul_le_mul_of_nonneg_left (hxmax ⟨ht.1, by linarith [ht.2]⟩) (by positivity)
    have hcomb : R ≤ c_plus * (w3 xmax * (h ^ 3 / 6)) + c_minus * (w3 xmax * (h ^ 3 / 6)) :=
      add_le_add (mul_le_mul_of_nonneg_left h1 hc_plus_pos.le)
        (mul_le_mul_of_nonneg_left h2 hc_minus_pos.le)
    calc R
        ≤ c_plus * (w3 xmax * (h ^ 3 / 6)) + c_minus * (w3 xmax * (h ^ 3 / 6)) := hcomb
      _ = w3 xmax * (c_plus * (h ^ 3 / 6) + c_minus * (h ^ 3 / 6)) := by ring
      _ = w3 xmax * (p * h ^ 2 / 6) := by rw [hweight_total]
  have hwt_pos : 0 < p * h ^ 2 / 6 := by positivity
  have hmem_val : R / (p * h ^ 2 / 6) ∈ Set.Icc (w3 xmin) (w3 xmax) := by
    constructor
    · rw [le_div_iff₀ hwt_pos]; exact hR_ge
    · rw [div_le_iff₀ hwt_pos]; exact hR_le
  have huIcc_sub : Set.uIcc xmin xmax ⊆ Set.Icc pm pp :=
    Set.uIcc_subset_Icc hxmin_mem hxmax_mem
  have hivt := intermediate_value_uIcc (hw3_cont.mono (huIcc_sub.trans hsub_both))
  have hmem_u : R / (p * h ^ 2 / 6) ∈ Set.uIcc (w3 xmin) (w3 xmax) := by
    rw [Set.uIcc_of_le (hxmin hxmax_mem)]
    exact hmem_val
  obtain ⟨ξ, hξ_u, hξ_eq⟩ := hivt hmem_u
  have hξ_Icc : ξ ∈ Set.Icc pm pp := huIcc_sub hξ_u
  have hR_eq : R = p * h ^ 2 / 6 * w3 ξ := by
    have := (eq_div_iff hwt_pos.ne').mp hξ_eq
    linarith
  -- Relate the complex defect to the real defect
  have hv_diff_p : DifferentiableAt ℝ v p :=
    (hv.differentiableOn (by norm_num)).differentiableAt
      (Filter.mem_of_superset (IsOpen.mem_nhds isOpen_Ioo hp_mem_Ioo) Set.Ioo_subset_Icc_self)
  have hderiv_c : deriv (fun x : ℝ ↦ (v x : ℂ)) p = ((deriv v p : ℝ) : ℂ) :=
    (hv_diff_p.hasDerivAt.ofReal_comp).deriv
  refine ⟨ξ, hξ_Icc, ?_⟩
  rw [opFh_mulVec_interior _ i hi1 hiM, continuousF_apply, hderiv_c]
  have hreal_full : c_plus * v pp - c_minus * v pm - (p * deriv v p + (1 / 2) * v p) =
      h ^ 2 / 4 * iteratedDeriv 2 v p + p * h ^ 2 / 6 * w3 ξ := by
    rw [hreal_defect, hR_eq]
  have hc_full := congrArg Complex.ofReal hreal_full
  simpa [c_plus, c_minus, pp, pm, p, h, w3] using hc_full

/-- **Repaired Lemma 6 (General `C³[0, 1]` bound)** (`lem:interior`, `main.tex:512-522`):
Under separate `L∞` bounds `|v''| ≤ B₂` and `|v'''| ≤ B₃` on `[0, 1]`, for `M ≥ 2` and
`1 ≤ i ≤ M - 1`, `‖(F_h v)_i - (F v)(p_i)‖ ≤ (1 / 4) h² (B₂ + (2 / 3) B₃)`. -/
theorem lem_interior_repaired {v : ℝ → ℝ} (hv : ContDiffOn ℝ 3 v (Set.Icc (0 : ℝ) 1))
    {B2 B3 : ℝ}
    (hB2 : ∀ p ∈ Set.Ioo (0 : ℝ) 1, |iteratedDeriv 2 v p| ≤ B2)
    (hB3 : ∀ p ∈ Set.Icc (0 : ℝ) 1, |iteratedDerivWithin 3 v (Set.Icc (0 : ℝ) 1) p| ≤ B3)
    {M : ℕ} (hM : 2 ≤ M) (i : Fin (M + 1)) (hi1 : 1 ≤ i.val) (hiM : i.val ≤ M - 1) :
    ‖(opFh M *ᵥ (fun j ↦ (v (gridNode M j) : ℂ))) i -
        continuousF (fun p ↦ (v p : ℂ)) (gridNode M i)‖ ≤
      (1 / 4 : ℝ) * gridStep M ^ 2 * (B2 + (2 / 3 : ℝ) * B3) := by
  have hM_pos : 0 < M := by omega
  obtain ⟨ξ, hξ_Icc, heq⟩ := lem_interior_exact_remainder hv hM i hi1 hiM
  rw [heq, Complex.norm_real, Real.norm_eq_abs]
  have hp_Ioo : gridNode M i ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · rw [gridNode_eq]
      have : (0 : ℝ) < i.val := by exact_mod_cast (by omega : 0 < i.val)
      positivity
    · rw [gridNode_eq, div_lt_one (by positivity : (0 : ℝ) < M)]
      exact_mod_cast (by omega : i.val < M)
  have hξ_01 : ξ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_trans (gridNode_nonneg M _) hξ_Icc.1, le_trans hξ_Icc.2 (gridNode_le_one hM_pos _)⟩
  have hp_nn : 0 ≤ gridNode M i := gridNode_nonneg M i
  have hp_le : gridNode M i ≤ 1 := gridNode_le_one hM_pos i
  have hh_nn : 0 ≤ gridStep M ^ 2 := sq_nonneg _
  have hB3_nn : 0 ≤ B3 := le_trans (abs_nonneg _) (hB3 ξ hξ_01)
  calc |gridStep M ^ 2 / 4 * iteratedDeriv 2 v (gridNode M i) +
          gridNode M i * gridStep M ^ 2 / 6 *
            iteratedDerivWithin 3 v (Set.Icc (0 : ℝ) 1) ξ|
      ≤ |gridStep M ^ 2 / 4 * iteratedDeriv 2 v (gridNode M i)| +
          |gridNode M i * gridStep M ^ 2 / 6 *
            iteratedDerivWithin 3 v (Set.Icc (0 : ℝ) 1) ξ| := abs_add_le _ _
    _ = gridStep M ^ 2 / 4 * |iteratedDeriv 2 v (gridNode M i)| +
          gridNode M i * gridStep M ^ 2 / 6 *
            |iteratedDerivWithin 3 v (Set.Icc (0 : ℝ) 1) ξ| := by
        rw [abs_mul, abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ gridStep M ^ 2 / 4),
          abs_of_nonneg (by positivity : 0 ≤ gridNode M i * gridStep M ^ 2 / 6)]
    _ ≤ gridStep M ^ 2 / 4 * B2 + 1 * gridStep M ^ 2 / 6 * B3 := by
        gcongr
        · exact hB2 _ hp_Ioo
        · exact hB3 ξ hξ_01
    _ = (1 / 4 : ℝ) * gridStep M ^ 2 * (B2 + (2 / 3 : ℝ) * B3) := by ring

/-- **Lemma 6 boundary bound at `i = 0`** (`main.tex:521, 540-545`):
If `v ∈ C²[0, 1]` with `v(0) = 0`, `v'(0) = 0`, and `|v''_{[0,1]}| ≤ B₂` on `[0, 1]`,
then for `M ≥ 1`, `‖(F_h v)_0 - (F v)(0)‖ ≤ (1 / 8) h² B₂` (hence `O(h²)`). -/
theorem lem_interior_zero_bound {v : ℝ → ℝ} (hv : ContDiffOn ℝ 2 v (Set.Icc (0 : ℝ) 1))
    (hv0 : v 0 = 0) (hv'0 : derivWithin v (Set.Icc (0 : ℝ) 1) 0 = 0)
    {B2 : ℝ} (hB2 : ∀ p ∈ Set.Icc (0 : ℝ) 1, |iteratedDerivWithin 2 v (Set.Icc (0 : ℝ) 1) p| ≤ B2)
    {M : ℕ} (hM : 0 < M) :
    ‖(opFh M *ᵥ (fun j ↦ (v (gridNode M j) : ℂ))) 0 -
        continuousF (fun p ↦ (v p : ℂ)) (gridNode M 0)‖ ≤
      (1 / 8 : ℝ) * gridStep M ^ 2 * B2 := by
  have hF0 : continuousF (fun p ↦ (v p : ℂ)) (gridNode M 0) = 0 := by
    rw [continuousF_apply, gridNode_zero, hv0]
    simp
  rw [opFh_mulVec_zero hM, hF0, sub_zero, gridNode_one hM]
  have hh_pos : 0 < gridStep M := gridStep_pos hM
  have hh_le1 : gridStep M ≤ 1 := gridStep_le_one hM
  have hsub : Set.uIcc (0 : ℝ) (gridStep M) ⊆ Set.Icc (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le hh_pos.le]
    exact Set.Icc_subset_Icc_right hh_le1
  have hv_sub : ContDiffOn ℝ ((1 + 1 : ℕ) : ℕ) v (Set.uIcc 0 (gridStep M)) := hv.mono hsub
  obtain ⟨ξ, hξ_uoo, hrem⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (f := v) (x := gridStep M) (x₀ := 0) (n := 1)
      hh_pos.ne hv_sub
  have hdv0 : derivWithin v (Set.uIcc 0 (gridStep M)) 0 = 0 := by
    rw [derivWithin_subset hsub
      (by rw [Set.uIcc_of_le hh_pos.le]; exact uniqueDiffOn_Icc hh_pos 0 ⟨le_rfl, hh_pos.le⟩)
      ((hv.differentiableOn (by norm_num)) 0 ⟨le_rfl, zero_le_one⟩), hv'0]
  have ht1 : taylorWithinEval v 1 (Set.uIcc (0 : ℝ) (gridStep M)) 0 (gridStep M) = 0 := by
    rw [taylor_within_apply]
    simp [Finset.sum_range_succ, iteratedDerivWithin_one, hv0, hdv0]
  rw [ht1, sub_zero, sub_zero] at hrem
  have hξ_Ioo : ξ ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [Set.uIoo_of_le hh_pos.le] at hξ_uoo
    exact ⟨hξ_uoo.1, lt_of_lt_of_le hξ_uoo.2 hh_le1⟩
  have hξ_eq : iteratedDeriv 2 v ξ = iteratedDerivWithin 2 v (Set.Icc (0 : ℝ) 1) ξ :=
    (iteratedDerivWithin_Icc_eq_iteratedDeriv (n := 2) hv hξ_Ioo le_rfl).symm
  have hnorm_v : ‖(1 / 4 : ℂ) * (v (gridStep M) : ℂ)‖ = (1 / 4 : ℝ) * |v (gridStep M)| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hq : ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) := by norm_num
    rw [hq]
  rw [hnorm_v, hrem, hξ_eq]
  have hfact : ((1 + 1 : ℕ).factorial : ℝ) = 2 := by norm_num
  rw [hfact, abs_div, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ gridStep M ^ (1 + 1)),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
  have hbd := hB2 ξ (Set.Ioo_subset_Icc_self hξ_Ioo)
  have hsq : gridStep M ^ (1 + 1) = gridStep M ^ 2 := rfl
  rw [hsq]
  nlinarith [sq_nonneg (gridStep M)]

/-- Explicit degree-11 polynomial counterexample to the literal statement of Lemma 6
(`lem:interior`, `main.tex:512-522`). -/
private noncomputable def counterexamplePoly (p : ℝ) : ℝ :=
  ∑ k : Fin 10,
    (3 * (if k.val = 0 then (-1 : ℝ) else -2 * (-1 : ℝ) ^ k.val * (Nat.choose 9 k.val : ℝ)) /
      (((2 * k.val + 3 : ℕ) : ℝ) * ((k.val + 1 : ℕ) : ℝ) * ((k.val + 2 : ℕ) : ℝ))) *
      p ^ (k.val + 2)

/-- **Counterexample to literal Lemma 6** (`lem:interior`, `main.tex:512-522`):
There exists a smooth function `v ∈ C^∞(ℝ)` (in fact a degree-11 polynomial) satisfying
`|v''(p) + (2p / 3) v'''(p)| ≤ 1` for all `p ∈ [0, 1]`, yet for `M = 2` (`h = 1/2`) and
interior index `i = 1` (`p₁ = 1/2`),
`‖(F_h v)_1 - (F v)(p₁)‖ > (1 / 4) h² · 1 = 1 / 16`. -/
theorem lem_interior_literal_counterexample :
    ∃ (v : ℝ → ℝ),
      ContDiff ℝ ⊤ v ∧
      (∀ p ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv 2 v p + (2 * p / 3) * iteratedDeriv 3 v p| ≤ 1) ∧
      (1 / 4 : ℝ) * gridStep 2 ^ 2 * 1 <
        ‖(opFh 2 *ᵥ (fun j ↦ (v (gridNode 2 j) : ℂ))) ⟨1, by omega⟩ -
          continuousF (fun p ↦ (v p : ℂ)) (gridNode 2 ⟨1, by omega⟩)‖ := by
  let coeff : Fin 10 → ℝ := fun k ↦
    3 * (if k.val = 0 then (-1 : ℝ) else -2 * (-1 : ℝ) ^ k.val * (Nat.choose 9 k.val : ℝ)) /
      (((2 * k.val + 3 : ℕ) : ℝ) * ((k.val + 1 : ℕ) : ℝ) * ((k.val + 2 : ℕ) : ℝ))
  have hv_eq : counterexamplePoly = fun p ↦ ∑ k : Fin 10, coeff k * p ^ (k.val + 2) := rfl
  have hv_smooth : ContDiff ℝ ⊤ counterexamplePoly := by
    rw [hv_eq]
    refine ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_id.pow _)
  have hd1 : ∀ p : ℝ, deriv counterexamplePoly p =
      ∑ k : Fin 10, coeff k * ((k.val + 2 : ℕ) : ℝ) * p ^ (k.val + 1) := by
    intro p
    have hhas : HasDerivAt counterexamplePoly
        (∑ k : Fin 10, coeff k * ((k.val + 2 : ℕ) : ℝ) * p ^ (k.val + 1)) p := by
      rw [hv_eq]
      refine HasDerivAt.fun_sum fun k _ ↦ ?_
      have hp := (hasDerivAt_pow (k.val + 2) p).const_mul (coeff k)
      have hsub : k.val + 2 - 1 = k.val + 1 := by omega
      rw [hsub] at hp
      convert hp using 1
      ring
    exact hhas.deriv
  have hd2 : ∀ p : ℝ, iteratedDeriv 2 counterexamplePoly p =
      ∑ k : Fin 10, coeff k * ((k.val + 2 : ℕ) : ℝ) * ((k.val + 1 : ℕ) : ℝ) * p ^ k.val := by
    intro p
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hfun : deriv counterexamplePoly =
        fun x ↦ ∑ k : Fin 10, coeff k * ((k.val + 2 : ℕ) : ℝ) * x ^ (k.val + 1) := funext hd1
    rw [hfun]
    have hhas : HasDerivAt
        (fun x ↦ ∑ k : Fin 10, coeff k * ((k.val + 2 : ℕ) : ℝ) * x ^ (k.val + 1))
        (∑ k : Fin 10, coeff k * ((k.val + 2 : ℕ) : ℝ) * ((k.val + 1 : ℕ) : ℝ) * p ^ k.val) p := by
      refine HasDerivAt.fun_sum fun k _ ↦ ?_
      have hp := (hasDerivAt_pow (k.val + 1) p).const_mul (coeff k * ((k.val + 2 : ℕ) : ℝ))
      have hsub : k.val + 1 - 1 = k.val := by omega
      rw [hsub] at hp
      convert hp using 1
      ring
    exact hhas.deriv
  have hd3 : ∀ p : ℝ, iteratedDeriv 3 counterexamplePoly p =
      ∑ k : Fin 10, coeff k * ((k.val + 2 : ℕ) : ℝ) * ((k.val + 1 : ℕ) : ℝ) *
        (k.val : ℝ) * p ^ (k.val - 1) := by
    intro p
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv 2 counterexamplePoly =
        fun x ↦ ∑ k : Fin 10, coeff k * ((k.val + 2 : ℕ) : ℝ) * ((k.val + 1 : ℕ) : ℝ) *
          x ^ k.val := funext hd2
    rw [hfun]
    have hhas : HasDerivAt
        (fun x ↦ ∑ k : Fin 10, coeff k * ((k.val + 2 : ℕ) : ℝ) * ((k.val + 1 : ℕ) : ℝ) *
          x ^ k.val)
        (∑ k : Fin 10, coeff k * ((k.val + 2 : ℕ) : ℝ) * ((k.val + 1 : ℕ) : ℝ) *
          (k.val : ℝ) * p ^ (k.val - 1)) p := by
      refine HasDerivAt.fun_sum fun k _ ↦ ?_
      have hp := (hasDerivAt_pow k.val p).const_mul
        (coeff k * ((k.val + 2 : ℕ) : ℝ) * ((k.val + 1 : ℕ) : ℝ))
      convert hp using 1
      ring
    exact hhas.deriv
  have hw_eq : ∀ p : ℝ,
      iteratedDeriv 2 counterexamplePoly p + (2 * p / 3) * iteratedDeriv 3 counterexamplePoly p =
        1 - 2 * (1 - p) ^ 9 := by
    intro p
    rw [hd2 p, hd3 p, Finset.mul_sum, ← Finset.sum_add_distrib]
    have hterm : ∀ k : Fin 10,
        coeff k * ((k.val + 2 : ℕ) : ℝ) * ((k.val + 1 : ℕ) : ℝ) * p ^ k.val +
          2 * p / 3 * (coeff k * ((k.val + 2 : ℕ) : ℝ) * ((k.val + 1 : ℕ) : ℝ) *
            (k.val : ℝ) * p ^ (k.val - 1)) =
          (if k.val = 0 then (-1 : ℝ) else -2 * (-1 : ℝ) ^ k.val * (Nat.choose 9 k.val : ℝ)) *
            p ^ k.val := by
      intro k
      rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
      · simp only [coeff, hk0, ↓reduceIte, Nat.cast_zero, mul_zero, zero_add,
          pow_zero, mul_one]
        norm_num
      · have hne0 : k.val ≠ 0 := hkpos.ne'
        have hpow : p * p ^ (k.val - 1) = p ^ k.val := by
          rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hkpos]
        have h1 : 2 * p / 3 * (coeff k * ((k.val + 2 : ℕ) : ℝ) * ((k.val + 1 : ℕ) : ℝ) *
            (k.val : ℝ) * p ^ (k.val - 1)) =
            (2 * (k.val : ℝ) / 3) * (coeff k * ((k.val + 2 : ℕ) : ℝ) *
              ((k.val + 1 : ℕ) : ℝ)) * p ^ k.val := by
          calc 2 * p / 3 * (coeff k * ((k.val + 2 : ℕ) : ℝ) * ((k.val + 1 : ℕ) : ℝ) *
                (k.val : ℝ) * p ^ (k.val - 1))
              = (2 * (k.val : ℝ) / 3) * (coeff k * ((k.val + 2 : ℕ) : ℝ) *
                  ((k.val + 1 : ℕ) : ℝ)) * (p * p ^ (k.val - 1)) := by ring
            _ = _ := by rw [hpow]
        rw [h1]
        simp only [coeff, hne0, ↓reduceIte]
        have hd_ne1 : (((2 * k.val + 3 : ℕ) : ℝ)) ≠ 0 := by positivity
        have hd_ne2 : (((k.val + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
        have hd_ne3 : (((k.val + 2 : ℕ) : ℝ)) ≠ 0 := by positivity
        field_simp [hd_ne1, hd_ne2, hd_ne3]
        push_cast
        ring
    simp_rw [hterm]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, ↓reduceIte, pow_zero, mul_one]
    have hbinom : (1 - p) ^ 9 =
        ∑ k ∈ Finset.range 10, ((-p) ^ k * (1 : ℝ) ^ (9 - k) * (Nat.choose 9 k : ℝ)) := by
      have h := add_pow (-p) (1 : ℝ) 9
      simpa [sub_eq_add_neg, add_comm] using h
    rw [hbinom, Finset.sum_range_succ']
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one]
    have htail : ∑ i : Fin 9,
        (if i.succ.val = 0 then (-1 : ℝ) else
          -2 * (-1 : ℝ) ^ i.succ.val * (Nat.choose 9 i.succ.val : ℝ)) * p ^ i.succ.val =
        -2 * ∑ k ∈ Finset.range 9, (-p) ^ (k + 1) * (Nat.choose 9 (k + 1) : ℝ) := by
      simp only [Fin.val_succ]
      rw [Fin.sum_univ_eq_sum_range (fun k ↦
        (if k + 1 = 0 then (-1 : ℝ) else
          -2 * (-1 : ℝ) ^ (k + 1) * (Nat.choose 9 (k + 1) : ℝ)) * p ^ (k + 1)) 9,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Nat.succ_ne_zero, ↓reduceIte, neg_eq_neg_one_mul p, mul_pow]
      ring
    rw [htail]
    ring
  have hM3 : ∀ p ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDeriv 2 counterexamplePoly p +
        (2 * p / 3) * iteratedDeriv 3 counterexamplePoly p| ≤ 1 := by
    intro p hp
    rw [hw_eq p, abs_le]
    have h1mp_nn : 0 ≤ 1 - p := by linarith [hp.2]
    have h1mp_le : 1 - p ≤ 1 := by linarith [hp.1]
    have hpow_nn : 0 ≤ (1 - p) ^ 9 := pow_nonneg h1mp_nn 9
    have hpow_le : (1 - p) ^ 9 ≤ 1 := pow_le_one₀ h1mp_nn h1mp_le
    constructor <;> linarith
  refine ⟨counterexamplePoly, hv_smooth, hM3, ?_⟩
  have hderiv_c : deriv (fun p : ℝ ↦ (counterexamplePoly p : ℂ)) (1 / 2) =
      ((deriv counterexamplePoly (1 / 2) : ℝ) : ℂ) :=
    ((hv_smooth.differentiable (by decide) (1 / 2)).hasDerivAt.ofReal_comp).deriv
  have hi_node : gridNode 2 ⟨1, by omega⟩ = (1 / 2 : ℝ) := by rw [gridNode_eq]; norm_num
  have hp_node : gridNode 2 2 = (1 : ℝ) := by rw [gridNode_eq]; norm_num
  have hm_node : gridNode 2 0 = (0 : ℝ) := by rw [gridNode_eq]; norm_num
  rw [opFh_mulVec_interior _ ⟨1, by omega⟩ (by simp) (by simp), continuousF_apply, hi_node,
    hderiv_c]
  have hreal_val : (3 / 4 : ℝ) * counterexamplePoly 1 - (1 / 4 : ℝ) * counterexamplePoly 0 -
      ((1 / 2 : ℝ) * deriv counterexamplePoly (1 / 2) + (1 / 2 : ℝ) * counterexamplePoly (1 / 2)) =
      83150437 / 1324331008 := by
    rw [hd1 (1 / 2), hv_eq]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, coeff]
    norm_num [Nat.choose]
  have hc_eq :
      ((2 * ((⟨1, by omega⟩ : Fin 3).val : ℂ) + 1) / 4) *
          (counterexamplePoly (gridNode 2 ⟨1 + 1, by omega⟩) : ℂ) -
        ((2 * ((⟨1, by omega⟩ : Fin 3).val : ℂ) - 1) / 4) *
          (counterexamplePoly (gridNode 2 ⟨1 - 1, by omega⟩) : ℂ) -
        (((1 / 2 : ℝ) : ℂ) * ((deriv counterexamplePoly (1 / 2) : ℝ) : ℂ) +
          (1 / 2 : ℂ) * (counterexamplePoly (1 / 2) : ℂ)) =
      (((83150437 / 1324331008 : ℝ) : ℂ)) := by
    have hcast := congrArg Complex.ofReal hreal_val
    have h11 : (⟨1 + 1, by omega⟩ : Fin 3) = 2 := rfl
    have h10 : (⟨1 - 1, by omega⟩ : Fin 3) = 0 := rfl
    rw [h11, h10, hp_node, hm_node]
    have h34 : ((2 * ((⟨1, by omega⟩ : Fin 3).val : ℂ) + 1) / 4) = ((3 / 4 : ℝ) : ℂ) := by
      norm_num
    have h14 : ((2 * ((⟨1, by omega⟩ : Fin 3).val : ℂ) - 1) / 4) = ((1 / 4 : ℝ) : ℂ) := by
      norm_num
    rw [h34, h14]
    simpa using hcast
  rw [hc_eq, Complex.norm_real, Real.norm_eq_abs, gridStep_eq]
  norm_num

end InteriorConsistency

section CorollaryG

/-- Consistency constant `C(θ) := (θ / 12) β (β - 1) (2β - 1)` (`main.tex:453`, `cor:g`). -/
noncomputable def constC (θ : ℝ) : ℝ :=
  (θ / 12) * betaOfTheta θ * (betaOfTheta θ - 1) * (2 * betaOfTheta θ - 1)

theorem constC_eq (θ : ℝ) :
    constC θ = (θ / 12) * betaOfTheta θ * (betaOfTheta θ - 1) * (2 * betaOfTheta θ - 1) := by
  unfold constC; rfl

theorem three_le_betaOfTheta {θ : ℝ} (hθ_pos : 0 < θ) (hθ_le : θ ≤ 2 / 7) :
    3 ≤ betaOfTheta θ := by
  rw [betaOfTheta_eq]
  have h1 : (7 / 2 : ℝ) ≤ 1 / θ := by
    rw [le_div_iff₀ hθ_pos]
    linarith
  linarith

theorem constC_pos {θ : ℝ} (hθ_pos : 0 < θ) (hθ_le : θ ≤ 2 / 7) :
    0 < constC θ := by
  have hβ := three_le_betaOfTheta hθ_pos hθ_le
  unfold constC
  have h1 : 0 < betaOfTheta θ := by linarith
  have h2 : 0 < betaOfTheta θ - 1 := by linarith
  have h3 : 0 < 2 * betaOfTheta θ - 1 := by linarith
  positivity

private lemma hasDerivAt_rpow_of_ge_one {r p : ℝ} (hr : 1 ≤ r) (hp : 0 ≤ p) :
    HasDerivAt (fun x : ℝ ↦ x ^ r) (r * p ^ (r - 1)) p := by
  rcases hp.eq_or_lt with rfl | hpos
  · exact Real.hasDerivAt_rpow_const (p := r) (Or.inr hr)
  · exact Real.hasDerivAt_rpow_const (p := r) (Or.inl hpos.ne')

private lemma contDiffOn_rpow_three {β : ℝ} (hβ : 3 ≤ β) :
    ContDiffOn ℝ 3 (fun x : ℝ ↦ x ^ β) (Set.Icc (0 : ℝ) 1) := by
  have h1 : ∀ p ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun x : ℝ ↦ x ^ β) (β * p ^ (β - 1)) (Set.Icc (0 : ℝ) 1) p :=
    fun p hp ↦ (hasDerivAt_rpow_of_ge_one (by linarith) hp.1).hasDerivWithinAt
  have h2 : ∀ p ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun x : ℝ ↦ β * x ^ (β - 1))
        (β * (β - 1) * p ^ (β - 2)) (Set.Icc (0 : ℝ) 1) p := by
    intro p hp
    have hd := (hasDerivAt_rpow_of_ge_one (by linarith : 1 ≤ β - 1) hp.1).const_mul β
    convert hd.hasDerivWithinAt using 1
    ring_nf
  have h3 : ∀ p ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun x : ℝ ↦ β * (β - 1) * x ^ (β - 2))
        (β * (β - 1) * (β - 2) * p ^ (β - 3)) (Set.Icc (0 : ℝ) 1) p := by
    intro p hp
    have hd := (hasDerivAt_rpow_of_ge_one (by linarith : 1 ≤ β - 2) hp.1).const_mul (β * (β - 1))
    convert hd.hasDerivWithinAt using 1
    ring_nf
  have hcont3 : ContinuousOn (fun x : ℝ ↦ β * (β - 1) * (β - 2) * x ^ (β - 3))
      (Set.Icc (0 : ℝ) 1) :=
    continuousOn_const.mul
      (fun x _ ↦ (Real.continuousAt_rpow_const x (β - 3) (Or.inr (by linarith))).continuousWithinAt)
  have hcd0 : ContDiffOn ℝ 0 (fun x : ℝ ↦ β * (β - 1) * (β - 2) * x ^ (β - 3))
      (Set.Icc (0 : ℝ) 1) := contDiffOn_zero.mpr hcont3
  have hcd1 : ContDiffOn ℝ 1 (fun x : ℝ ↦ β * (β - 1) * x ^ (β - 2)) (Set.Icc (0 : ℝ) 1) := by
    change ContDiffOn ℝ (0 + 1) _ _
    rw [contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)]
    refine ⟨fun x hx ↦ (h3 x hx).differentiableWithinAt, fun h ↦ by simp at h,
      hcd0.congr fun x hx ↦ (h3 x hx).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)⟩
  have hcd2 : ContDiffOn ℝ 2 (fun x : ℝ ↦ β * x ^ (β - 1)) (Set.Icc (0 : ℝ) 1) := by
    change ContDiffOn ℝ (1 + 1) _ _
    rw [contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)]
    refine ⟨fun x hx ↦ (h2 x hx).differentiableWithinAt, fun h ↦ by simp at h,
      hcd1.congr fun x hx ↦ (h2 x hx).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)⟩
  change ContDiffOn ℝ (2 + 1) _ _
  rw [contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)]
  exact ⟨fun x hx ↦ (h1 x hx).differentiableWithinAt, fun h ↦ by simp at h,
    hcd2.congr fun x hx ↦ (h1 x hx).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)⟩

private lemma iteratedDeriv_rpow_two {β p : ℝ} (hp : 0 < p) :
    iteratedDeriv 2 (fun x : ℝ ↦ x ^ β) p = β * (β - 1) * p ^ (β - 2) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have heq : deriv (fun x : ℝ ↦ x ^ β) =ᶠ[nhds p] fun x : ℝ ↦ β * x ^ (β - 1) := by
    filter_upwards [eventually_gt_nhds hp] with q hq
    exact (Real.hasDerivAt_rpow_const (p := β) (Or.inl hq.ne')).deriv
  rw [heq.deriv_eq]
  have hd := (Real.hasDerivAt_rpow_const (p := β - 1) (Or.inl hp.ne')).const_mul β
  convert hd.deriv using 1
  ring_nf

private lemma iteratedDerivWithin_rpow_three {β p : ℝ} (hβ : 3 ≤ β) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    iteratedDerivWithin 3 (fun x : ℝ ↦ x ^ β) (Set.Icc (0 : ℝ) 1) p =
      β * (β - 1) * (β - 2) * p ^ (β - 3) := by
  have hu := uniqueDiffOn_Icc (zero_lt_one (α := ℝ))
  have h1 : ∀ q ∈ Set.Icc (0 : ℝ) 1,
      derivWithin (fun x : ℝ ↦ x ^ β) (Set.Icc (0 : ℝ) 1) q = β * q ^ (β - 1) :=
    fun q hq ↦
      ((hasDerivAt_rpow_of_ge_one (by linarith) hq.1).hasDerivWithinAt
        (s := Set.Icc (0 : ℝ) 1)).derivWithin (hu q hq)
  have h2 : ∀ q ∈ Set.Icc (0 : ℝ) 1,
      derivWithin (fun x : ℝ ↦ β * x ^ (β - 1)) (Set.Icc (0 : ℝ) 1) q =
        β * (β - 1) * q ^ (β - 2) := by
    intro q hq
    have hd :=
      ((hasDerivAt_rpow_of_ge_one (by linarith : 1 ≤ β - 1) hq.1).const_mul β).hasDerivWithinAt
        (s := Set.Icc (0 : ℝ) 1)
    rw [hd.derivWithin (hu q hq)]
    ring_nf
  have h3 : ∀ q ∈ Set.Icc (0 : ℝ) 1,
      derivWithin (fun x : ℝ ↦ β * (β - 1) * x ^ (β - 2)) (Set.Icc (0 : ℝ) 1) q =
        β * (β - 1) * (β - 2) * q ^ (β - 3) := by
    intro q hq
    have hd := ((hasDerivAt_rpow_of_ge_one (by linarith : 1 ≤ β - 2) hq.1).const_mul
      (β * (β - 1))).hasDerivWithinAt (s := Set.Icc (0 : ℝ) 1)
    rw [hd.derivWithin (hu q hq)]
    ring_nf
  rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ, iteratedDerivWithin_one]
  have heq1 : Set.EqOn (derivWithin (fun x : ℝ ↦ x ^ β) (Set.Icc (0 : ℝ) 1))
      (fun x : ℝ ↦ β * x ^ (β - 1)) (Set.Icc (0 : ℝ) 1) := h1
  have heq2 : Set.EqOn
      (derivWithin (derivWithin (fun x : ℝ ↦ x ^ β) (Set.Icc (0 : ℝ) 1)) (Set.Icc (0 : ℝ) 1))
      (fun x : ℝ ↦ β * (β - 1) * x ^ (β - 2)) (Set.Icc (0 : ℝ) 1) := by
    intro q hq
    rw [derivWithin_congr heq1 (heq1 hq), h2 q hq]
  rw [derivWithin_congr heq2 (heq2 hp), h3 p hp]

/-- **Corollary 7** (`cor:g`, `main.tex:548-566`, extended to `i = 0` for `lem:ex-error`):
If `0 < θ ≤ 2/7` (so `β = 1/θ - 1/2 ≥ 3`) and `M ≥ 1`, then for every non-right-boundary index
`i ≠ Fin.last M` (`0 ≤ i ≤ M - 1`),
`θ ‖(F_h g)_i - (F g)(p_i)‖ ≤ C(θ) h²`. -/
theorem cor_g_all_nonlast {θ : ℝ} (hθ_pos : 0 < θ) (hθ_le : θ ≤ 2 / 7)
    {M : ℕ} (hM : 0 < M) (i : Fin (M + 1)) (hi : i ≠ Fin.last M) :
    θ * ‖(opFh M *ᵥ discreteProfileVec M (betaOfTheta θ)) i -
        continuousF (continuousR θ) (gridNode M i)‖ ≤
      constC θ * gridStep M ^ 2 := by
  set β : ℝ := betaOfTheta θ
  have hβ : 3 ≤ β := three_le_betaOfTheta hθ_pos hθ_le
  have hi_lt : i.val < M := by
    have hle : i.val ≤ M := Nat.le_of_lt_succ i.isLt
    exact lt_of_le_of_ne hle (fun h ↦ hi (Fin.ext h))
  rcases Nat.eq_zero_or_pos i.val with hi0 | hi_pos
  · have hi_eq : i = 0 := Fin.ext hi0
    subst hi_eq
    have hF0 : continuousF (continuousR θ) (gridNode M 0) = 0 := by
      have h0 : (0 : ℝ) ^ β = 0 := Real.zero_rpow (by linarith)
      rw [continuousF_apply, gridNode_zero, continuousR_apply]
      simp [β, h0]
    rw [opFh_mulVec_zero hM, hF0, sub_zero]
    have hh_nn : 0 ≤ gridStep M := (gridStep_pos hM).le
    have hh_le1 : gridStep M ≤ 1 := gridStep_le_one hM
    have hnorm : ‖(1 / 4 : ℂ) * discreteProfileVec M β ⟨1, by omega⟩‖ =
        (1 / 4 : ℝ) * gridStep M ^ β := by
      rw [discreteProfileVec_apply, gridNode_one hM, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hh_nn β)]
      have hq : ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) := by norm_num
      rw [hq]
    rw [hnorm]
    have hpow_le : gridStep M ^ β ≤ gridStep M ^ 2 := by
      calc gridStep M ^ β
          ≤ gridStep M ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge' hh_nn hh_le1 (by norm_num) (by linarith)
        _ = gridStep M ^ 2 := Real.rpow_two (gridStep M)
    have hC_ge : (1 / 4 : ℝ) * θ ≤ constC θ := by
      unfold constC
      have hquad : (6 : ℝ) ≤ β * (β - 1) := by nlinarith
      have hprod : (30 : ℝ) ≤ β * (β - 1) * (2 * β - 1) := by nlinarith
      nlinarith
    calc θ * ((1 / 4 : ℝ) * gridStep M ^ β)
        = ((1 / 4 : ℝ) * θ) * gridStep M ^ β := by ring
      _ ≤ constC θ * gridStep M ^ 2 :=
          mul_le_mul hC_ge hpow_le (Real.rpow_nonneg hh_nn β)
            (constC_pos hθ_pos hθ_le).le
  · have hM2 : 2 ≤ M := by omega
    have hv : ContDiffOn ℝ 3 (fun x : ℝ ↦ x ^ β) (Set.Icc (0 : ℝ) 1) := contDiffOn_rpow_three hβ
    have hB2 : ∀ p ∈ Set.Ioo (0 : ℝ) 1,
        |iteratedDeriv 2 (fun x : ℝ ↦ x ^ β) p| ≤ β * (β - 1) := by
      intro p hp
      rw [iteratedDeriv_rpow_two hp.1, abs_of_nonneg (by
        have : 0 ≤ p ^ (β - 2) := Real.rpow_nonneg hp.1.le _
        have h1 : 0 ≤ β := by linarith
        have h2 : 0 ≤ β - 1 := by linarith
        positivity)]
      have hple : p ^ (β - 2) ≤ 1 := Real.rpow_le_one hp.1.le hp.2.le (by linarith)
      have hnn : 0 ≤ β * (β - 1) := by nlinarith
      nlinarith
    have hB3 : ∀ p ∈ Set.Icc (0 : ℝ) 1,
        |iteratedDerivWithin 3 (fun x : ℝ ↦ x ^ β) (Set.Icc (0 : ℝ) 1) p| ≤
          β * (β - 1) * (β - 2) := by
      intro p hp
      rw [iteratedDerivWithin_rpow_three hβ hp, abs_of_nonneg (by
        have : 0 ≤ p ^ (β - 3) := Real.rpow_nonneg hp.1 _
        have h1 : 0 ≤ β := by linarith
        have h2 : 0 ≤ β - 1 := by linarith
        have h3 : 0 ≤ β - 2 := by linarith
        positivity)]
      have hple : p ^ (β - 3) ≤ 1 := Real.rpow_le_one hp.1 hp.2 (by linarith)
      have hnn : 0 ≤ β * (β - 1) * (β - 2) := by
        have h1 : 0 ≤ β := by linarith
        have h2 : 0 ≤ β - 1 := by linarith
        have h3 : 0 ≤ β - 2 := by linarith
        positivity
      nlinarith
    have hrep := lem_interior_repaired hv hB2 hB3 hM2 i hi_pos (by omega)
    have hvec : (fun j : Fin (M + 1) ↦ ((gridNode M j ^ β : ℝ) : ℂ)) =
        discreteProfileVec M β := funext fun j ↦ (discreteProfileVec_apply M β j).symm
    have hfun : (fun p : ℝ ↦ ((p ^ β : ℝ) : ℂ)) = continuousR θ :=
      funext fun p ↦ (continuousR_apply θ p).symm
    rw [hvec, hfun] at hrep
    have hmul := mul_le_mul_of_nonneg_left hrep hθ_pos.le
    calc θ * ‖(opFh M *ᵥ discreteProfileVec M β) i -
            continuousF (continuousR θ) (gridNode M i)‖
        ≤ θ * ((1 / 4 : ℝ) * gridStep M ^ 2 *
            (β * (β - 1) + 2 / 3 * (β * (β - 1) * (β - 2)))) := hmul
      _ = constC θ * gridStep M ^ 2 := by unfold constC; ring

end CorollaryG

section UnitaryPropagatorAndExError

/-- Matrix exponential of a skew-Hermitian matrix is unitary. -/
theorem exp_mem_unitary_of_mem_skewAdjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A ∈ skewAdjoint (Matrix ι ι ℂ)) :
    NormedSpace.exp A ∈ Matrix.unitaryGroup ι ℂ := by
  have hstar : star (NormedSpace.exp A) = NormedSpace.exp (-A) := by
    rw [NormedSpace.star_exp, skewAdjoint.mem_iff.mp hA]
  have hcomm : Commute (-A) A := Commute.neg_left rfl
  refine Matrix.mem_unitaryGroup_iff'.mpr ?_
  change star (NormedSpace.exp A) * NormedSpace.exp A = 1
  have hrad : (NormedSpace.expSeries ℝ (Matrix ι ι ℂ)).radius = ⊤ :=
    NormedSpace.expSeries_radius_eq_top ℝ (Matrix ι ι ℂ)
  rw [hstar, ← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hcomm
    (by simp [hrad]) (by simp [hrad]), neg_add_cancel, NormedSpace.exp_zero]

/-- Derivative of `t ↦ exp((f t : ℝ) • A)` for constant matrix `A` and scalar `f : ℝ → ℝ`. -/
theorem hasDerivAt_exp_real_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ NormedSpace.exp (f s • A))
      ((f' • A) * NormedSpace.exp (f t • A)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A))
      (A * NormedSpace.exp (f t • A)) (f t) :=
    hasDerivAt_exp_smul_const' A (f t)
  have hcomp := h1.scomp t hf
  rw [smul_mul_assoc]
  exact hcomp

/-- Left-boundary/interior projection matrix `P = I - e_M e_Mᵀ` (`main.tex:583`). -/
def projP (M : ℕ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ :=
  Matrix.diagonal fun i ↦ if i = Fin.last M then 0 else 1

/-- Projected skew-Hermitian operator `F̂_h := P F_h P` (`main.tex:583`). -/
noncomputable def opFhHat (M : ℕ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ :=
  projP M * opFh M * projP M

theorem projP_apply (M : ℕ) (i j : Fin (M + 1)) :
    projP M i j = if i = j then (if i = Fin.last M then 0 else 1) else 0 := by
  unfold projP
  by_cases h : i = j
  · subst h; simp
  · simp [h]

theorem opFhHat_eq (M : ℕ) : opFhHat M = projP M * opFh M * projP M := by
  unfold opFhHat; rfl

theorem projP_isHermitian (M : ℕ) : (projP M).IsHermitian := by
  ext i j
  by_cases h : i = j
  · subst h
    unfold projP
    rw [Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq]
    split_ifs <;> simp
  · simp [projP, Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne, h, Ne.symm h]

theorem opFhHat_mem_skewAdjoint (M : ℕ) :
    opFhHat M ∈ skewAdjoint (Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) := by
  rw [skewAdjoint.mem_iff]
  change (opFhHat M)ᴴ = -opFhHat M
  have hF : (opFh M)ᴴ = -opFh M := skewAdjoint.mem_iff.mp (opFh_mem_skewAdjoint M)
  unfold opFhHat
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (projP_isHermitian M).eq, hF,
    Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]

theorem opFhHat_mulVec_of_last_zero {M : ℕ} {v : Fin (M + 1) → ℂ} (hv : v (Fin.last M) = 0)
    (i : Fin (M + 1)) :
    (opFhHat M *ᵥ v) i = if i = Fin.last M then 0 else (opFh M *ᵥ v) i := by
  have hPv : projP M *ᵥ v = v := by
    ext j
    unfold projP
    rw [Matrix.mulVec_diagonal]
    split_ifs with hj
    · simp [hj, hv]
    · simp
  unfold opFhHat
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPv]
  unfold projP
  rw [Matrix.mulVec_diagonal]
  split_ifs <;> simp

end UnitaryPropagatorAndExError

section FinitePropagation

/-- **Lemma 9, part 1** (`lem:cone`, `main.tex:630`):
Finite propagation property of powers of `F_h`: `(F_h^k)_{i, j} = 0` whenever `|i - j| > k`. -/
theorem opFh_pow_eq_zero_of_dist_gt (M : ℕ) :
    ∀ (k : ℕ) (i j : Fin (M + 1)),
      k < Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) → (opFh M ^ k) i j = 0 := by
  intro k
  induction k with
  | zero =>
    intro i j hdist
    have hne : i ≠ j := fun h ↦ by subst h; simp at hdist
    rw [pow_zero, Matrix.one_apply_ne hne]
  | succ k ih =>
    intro i j hdist
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hstep : Int.natAbs ((i.val : ℤ) - (r.val : ℤ)) ≤ 1
    · have hrest : k < Int.natAbs ((r.val : ℤ) - (j.val : ℤ)) := by omega
      rw [ih r j hrest, mul_zero]
    · have h1 : r.val ≠ i.val + 1 := by omega
      have h2 : i.val ≠ r.val + 1 := by omega
      have h0 : opFh M i r = 0 := by rw [opFh_apply]; simp [h1, h2]
      rw [h0, zero_mul]

/-- Row-sum `ℓ¹` bound for powers of `F_h`: `∑_j ‖(F_h^k)_{i, j}‖ ≤ M^k` for `M ≥ 1`. -/
theorem opFh_pow_row_norm_sum_le {M : ℕ} (hM : 0 < M) :
    ∀ (k : ℕ) (i : Fin (M + 1)), ∑ j : Fin (M + 1), ‖(opFh M ^ k) i j‖ ≤ (M : ℝ) ^ k := by
  intro k
  induction k with
  | zero =>
    intro i
    rw [pow_zero, pow_zero]
    have hsum : ∑ j : Fin (M + 1), ‖(1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) i j‖ = 1 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hne; simp [Matrix.one_apply_ne (Ne.symm hne)]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact hsum.le
  | succ k ih =>
    intro i
    rw [pow_succ', pow_succ']
    calc ∑ j : Fin (M + 1), ‖(opFh M * opFh M ^ k) i j‖
        ≤ ∑ j : Fin (M + 1), ∑ r : Fin (M + 1), ‖opFh M i r‖ * ‖(opFh M ^ k) r j‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [Matrix.mul_apply]
          calc ‖∑ r : Fin (M + 1), opFh M i r * (opFh M ^ k) r j‖
              ≤ ∑ r : Fin (M + 1), ‖opFh M i r * (opFh M ^ k) r j‖ := norm_sum_le _ _
            _ = ∑ r : Fin (M + 1), ‖opFh M i r‖ * ‖(opFh M ^ k) r j‖ := by
                simp_rw [norm_mul]
      _ = ∑ r : Fin (M + 1), ‖opFh M i r‖ * (∑ j : Fin (M + 1), ‖(opFh M ^ k) r j‖) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ r : Fin (M + 1), ‖opFh M i r‖ * (M : ℝ) ^ k :=
          Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (ih r) (norm_nonneg _)
      _ = (∑ r : Fin (M + 1), ‖opFh M i r‖) * (M : ℝ) ^ k := (Finset.sum_mul _ _ _).symm
      _ ≤ (M : ℝ) * (M : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right (opFh_row_norm_sum_le hM i) (by positivity)

/-- **Lemma 9, part 2** (`lem:cone`, `main.tex:634`):
Entrywise magnitude bound `‖(F_h^k)_{i, j}‖ ≤ h^{-k} = M^k` for all `k ≥ 0` and `M ≥ 1`. -/
theorem opFh_pow_norm_le {M : ℕ} (hM : 0 < M) (k : ℕ) (i j : Fin (M + 1)) :
    ‖(opFh M ^ k) i j‖ ≤ (gridStep M)⁻¹ ^ k := by
  rw [gridStep_inv M]
  exact le_trans
    (Finset.single_le_sum (fun r _ ↦ norm_nonneg ((opFh M ^ k) i r)) (Finset.mem_univ j))
    (opFh_pow_row_norm_sum_le hM k i)

/-- Tail bound for `(exp(c • F_h))_{i, M}` when `i ≤ 3M/4` and `|c| ≤ 1 / (8 e)`
(`main.tex:727-740`): `‖(exp(c • F_h)) i (Fin.last M)‖ ≤ 2 · 2^{-M/4}`. -/
theorem exp_opFh_entry_last_bound {M : ℕ} (hM : 0 < M) {c : ℝ}
    (hc : |c| ≤ 1 / (8 * Real.exp 1)) {i : Fin (M + 1)}
    (hi : (i.val : ℝ) ≤ 3 * (M : ℝ) / 4) :
    ‖NormedSpace.exp (c • opFh M) i (Fin.last M)‖ ≤ 2 * (2 : ℝ) ^ (-(M : ℝ) / 4) := by
  set N0 : ℕ := Nat.ceil ((M : ℝ) / 4)
  have hM_rpos : (0 : ℝ) < M := by positivity
  have hN0_ge : (M : ℝ) / 4 ≤ (N0 : ℝ) := Nat.le_ceil _
  have hN0_pos : 0 < N0 := by
    have : (0 : ℝ) < (N0 : ℝ) := lt_of_lt_of_le (by positivity) hN0_ge
    exact_mod_cast this
  have hdist : N0 ≤ Int.natAbs ((i.val : ℤ) - ((Fin.last M).val : ℤ)) := by
    have hiM : i.val ≤ M := Nat.le_of_lt_succ i.isLt
    have habs :
        (Int.natAbs ((i.val : ℤ) - ((Fin.last M).val : ℤ)) : ℝ) = (M : ℝ) - (i.val : ℝ) := by
      have : Int.natAbs ((i.val : ℤ) - (M : ℤ)) = M - i.val := by omega
      rw [Fin.val_last, this, Nat.cast_sub hiM]
    have hle_r : (M : ℝ) / 4 ≤ (Int.natAbs ((i.val : ℤ) - ((Fin.last M).val : ℤ)) : ℝ) := by
      rw [habs]; linarith
    exact Nat.ceil_le.mpr hle_r
  have hexp_sum : NormedSpace.exp (c • opFh M) =
      ∑' m : ℕ, ((m.factorial : ℝ)⁻¹ : ℝ) • (c • opFh M) ^ m :=
    congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℝ)) (c • opFh M)
  let ev : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ A i (Fin.last M)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have hval : NormedSpace.exp (c • opFh M) i (Fin.last M) =
      ∑' m : ℕ, ((m.factorial : ℝ)⁻¹ * c ^ m) • (opFh M ^ m) i (Fin.last M) := by
    change ev (NormedSpace.exp (c • opFh M)) = _
    rw [hexp_sum, ev.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℝ) (c • opFh M))]
    refine tsum_congr fun m ↦ ?_
    rw [smul_pow, smul_smul, map_smul]
    rfl
  rw [hval]
  have hterm_le : ∀ m : ℕ,
      ‖((m.factorial : ℝ)⁻¹ * c ^ m) • (opFh M ^ m) i (Fin.last M)‖ ≤
        if N0 ≤ m then ((2 : ℝ)⁻¹ ^ m) else 0 := by
    intro m
    by_cases hm : N0 ≤ m
    · simp only [hm, ↓reduceIte]
      have hm_pos : 0 < m := lt_of_lt_of_le hN0_pos hm
      have hm_rpos : (0 : ℝ) < m := by positivity
      have hm_ge : (M : ℝ) / 4 ≤ (m : ℝ) := le_trans hN0_ge (by exact_mod_cast hm)
      have hstirling : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp 1 ^ m := by
        rw [← Real.exp_nat_mul, mul_one]
        exact Real.pow_div_factorial_le_exp (m : ℝ) (by positivity) m
      have hinv_fact : (m.factorial : ℝ)⁻¹ ≤ (Real.exp 1 / (m : ℝ)) ^ m := by
        rw [div_pow, le_div_iff₀ (pow_pos hm_rpos m)]
        calc (m.factorial : ℝ)⁻¹ * (m : ℝ) ^ m = (m : ℝ) ^ m / (m.factorial : ℝ) := by ring
          _ ≤ Real.exp 1 ^ m := hstirling
      have hpow_bd := opFh_pow_norm_le hM m i (Fin.last M)
      rw [gridStep_inv M] at hpow_bd
      have hbase_le : |c| * (M : ℝ) * (Real.exp 1 / (m : ℝ)) ≤ (2 : ℝ)⁻¹ := by
        have hM_div : (M : ℝ) / (m : ℝ) ≤ 4 := by
          rw [div_le_iff₀ hm_rpos]; linarith
        have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
        calc |c| * (M : ℝ) * (Real.exp 1 / (m : ℝ))
            = (|c| * Real.exp 1) * ((M : ℝ) / (m : ℝ)) := by ring
          _ ≤ ((1 / (8 * Real.exp 1)) * Real.exp 1) * 4 := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right hc he_pos.le) hM_div
                (by positivity) (by positivity)
          _ = (2 : ℝ)⁻¹ := by field_simp [he_pos.ne']; ring
      calc ‖((m.factorial : ℝ)⁻¹ * c ^ m) • (opFh M ^ m) i (Fin.last M)‖
          = (m.factorial : ℝ)⁻¹ * |c| ^ m * ‖(opFh M ^ m) i (Fin.last M)‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_pow]
        _ ≤ (Real.exp 1 / (m : ℝ)) ^ m * |c| ^ m * (M : ℝ) ^ m := by gcongr
        _ = (|c| * (M : ℝ) * (Real.exp 1 / (m : ℝ))) ^ m := by ring
        _ ≤ (2 : ℝ)⁻¹ ^ m := pow_le_pow_left₀ (by positivity) hbase_le m
    · simp only [hm, ↓reduceIte]
      have hlt : m < Int.natAbs ((i.val : ℤ) - ((Fin.last M).val : ℤ)) := by omega
      rw [opFh_pow_eq_zero_of_dist_gt M m i (Fin.last M) hlt, smul_zero, norm_zero]
  have hs_dom : Summable (fun m : ℕ ↦ if N0 ≤ m then ((2 : ℝ)⁻¹ ^ m) else 0) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1)).of_nonneg_of_le
      (fun m ↦ by split_ifs <;> positivity)
      (fun m ↦ by split_ifs <;> [exact le_rfl; positivity])
  have hs_norm : Summable
      (fun m : ℕ ↦ ‖((m.factorial : ℝ)⁻¹ * c ^ m) • (opFh M ^ m) i (Fin.last M)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hs_dom
  have h2pow : (2 : ℝ)⁻¹ ^ N0 ≤ (2 : ℝ) ^ (-(M : ℝ) / 4) := by
    have h1 : (2 : ℝ)⁻¹ ^ N0 = (2 : ℝ) ^ (-(N0 : ℝ)) := by
      rw [inv_pow, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    rw [h1]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
  calc ‖∑' m : ℕ, ((m.factorial : ℝ)⁻¹ * c ^ m) • (opFh M ^ m) i (Fin.last M)‖
      ≤ ∑' m : ℕ, ‖((m.factorial : ℝ)⁻¹ * c ^ m) • (opFh M ^ m) i (Fin.last M)‖ :=
        norm_tsum_le_tsum_norm hs_norm
    _ ≤ ∑' m : ℕ, (if N0 ≤ m then ((2 : ℝ)⁻¹ ^ m) else 0) :=
        hs_norm.tsum_le_tsum hterm_le hs_dom
    _ = 2 * (2 : ℝ)⁻¹ ^ N0 := tsum_geometric_inv_two_ge N0
    _ ≤ 2 * (2 : ℝ) ^ (-(M : ℝ) / 4) := by gcongr

end FinitePropagation

end Papers.arxiv_2509_16777
