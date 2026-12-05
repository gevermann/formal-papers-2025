module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farshid Jafarpour, "Exactly Solvable
   Population Model with Square-Root Growth Noise and Cell-Size Regulation", arXiv:2512.05190
   (v2), https://arxiv.org/abs/2512.05190, DOI: https://doi.org/10.1103/tld7-xr8p. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerAsymptotics

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bellman–Harris Mapping and Generation-Time Laplace Transforms

Formalization of Section 3.2 (and the exponential growth prefactor of Section 3.3) of
Farshid Jafarpour, "Exactly Solvable Population Model with Square-Root Growth Noise and Cell-Size
Regulation" (`arXiv:2512.05190v2`).

## Main declarations

- `survivalLaplace` & `genTimeLaplace`: Laplace transforms `\tilde S(p | s)` and `\tilde ρ(p)` of
  the survival probability and waiting-time density (`\label{eq:survival_PDE}`, Eqs. 13–17),
  together with `survivalLaplace_ode` and boundary
  values.
- `divProb`, `absProb`, `kummerM_one_sub_natCast`, & `genTimeLaplace_natCast`: division and
  absorption probabilities (Eq. 18), Laguerre polynomial reduction of `{}_1F_1(1 - m; 2; -x)`
  (Eq. 20), integer evaluations `genTimeLaplace_one` (Euler–Lotka), `genTimeLaplace_two`, and
  `genTimeLaplace_three` (`\label{eq:rho_int}`, Eq. 21).
- `expGrowthPrefactor` & `expGrowthPrefactor_eq`: exponential population-growth prefactor `c` in
  terms of the exponential integral `Real.expIntegralE1` (`\label{eq:exp_prefactor}`, Eq. 22).

## Source correspondence

- `main.tex`, Section 3.2 (`\label{eq:survival_PDE}`, Eqs. 13–21) and Section 3.3
  (`\label{eq:exp_prefactor}`, Eq. 22).
-/

namespace Papers.arxiv_2512_05190

open Filter Real Topology

public section

/-! ### Section 3.2: Survival Probability and Generation-Time Laplace Transforms -/

/-- Laplace transform `\tilde S(p | s)` of the survival probability of a cell starting at size `s`
with division threshold `s_d` and dimensionless noise `σ`. -/
noncomputable def survivalLaplace (σ s_d p s : ℝ) : ℝ :=
  (1 / p) * (1 - (s / s_d) * Real.kummerM (1 - p) 2 (-s / σ ^ 2) /
    Real.kummerM (1 - p) 2 (-s_d / σ ^ 2))

@[simp]
lemma survivalLaplace_apply (σ s_d p s : ℝ) :
    survivalLaplace σ s_d p s =
      (1 / p) * (1 - (s / s_d) * Real.kummerM (1 - p) 2 (-s / σ ^ 2) /
        Real.kummerM (1 - p) 2 (-s_d / σ ^ 2)) := by unfold survivalLaplace; rfl

/-- Laplace transform `\tilde ρ(p)` of the division waiting-time density starting from birth size
`s_b` up to division size `s_d`. -/
noncomputable def genTimeLaplace (σ s_b s_d p : ℝ) : ℝ :=
  (s_b / s_d) * Real.kummerM (1 - p) 2 (-s_b / σ ^ 2) /
    Real.kummerM (1 - p) 2 (-s_d / σ ^ 2)

@[simp]
lemma genTimeLaplace_apply (σ s_b s_d p : ℝ) :
    genTimeLaplace σ s_b s_d p =
      (s_b / s_d) * Real.kummerM (1 - p) 2 (-s_b / σ ^ 2) /
        Real.kummerM (1 - p) 2 (-s_d / σ ^ 2) := by unfold genTimeLaplace; rfl

/-- Relation `\tilde ρ(p | s_b) = -p * \tilde S(p | s_b) + 1` between waiting-time and survival
Laplace transforms. -/
theorem genTimeLaplace_eq_neg_mul_survivalLaplace_add_one {σ s_b s_d p : ℝ} (hp : p ≠ 0) :
    genTimeLaplace σ s_b s_d p = -p * survivalLaplace σ s_d p s_b + 1 := by
  simp only [genTimeLaplace_apply, survivalLaplace_apply]; field_simp [hp]; ring

/-- Boundary value `\tilde S(p | 0) = 1 / p` at the absorbing origin `s = 0`. -/
theorem survivalLaplace_zero {σ s_d p : ℝ} : survivalLaplace σ s_d p 0 = 1 / p := by
  simp [survivalLaplace_apply]

/-- Boundary value `\tilde S(p | s_d) = 0` at the division threshold `s = s_d`. -/
theorem survivalLaplace_self {σ s_d p : ℝ} (hs_d : s_d ≠ 0)
    (hM : Real.kummerM (1 - p) 2 (-s_d / σ ^ 2) ≠ 0) : survivalLaplace σ s_d p s_d = 0 := by
  simp only [survivalLaplace_apply]; rw [div_self hs_d, one_mul, div_self hM, sub_self, mul_zero]

private lemma two_add_natCast_ne_zero (n : ℕ) : (2 : ℝ) + n ≠ 0 := by positivity

private lemma mul_kummerM_scaled_ode (a σ s : ℝ) (hσ : σ ≠ 0) :
    let g : ℝ → ℝ := fun t ↦ t * Real.kummerM a 2 (-t / σ ^ 2)
    Differentiable ℝ g ∧ Differentiable ℝ (deriv g) ∧
      s * deriv g s + σ ^ 2 * s * deriv (deriv g) s = (1 - a) * g s := by
  have h3 : ∀ n : ℕ, (3 : ℝ) + n ≠ 0 := fun _ ↦ by positivity
  have h23 : (2 : ℝ) + 1 = 3 := by norm_num
  have hdM : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ Real.kummerM a 2 (-u / σ ^ 2))
      (-(1 / σ ^ 2) * (a / 2 * Real.kummerM (a + 1) 3 (-t / σ ^ 2))) t := fun t ↦ by
    have h_in : HasDerivAt (fun u : ℝ ↦ -u / σ ^ 2) (-1 / σ ^ 2) t :=
      (hasDerivAt_id t).neg.div_const (σ ^ 2)
    have h1 := (Real.hasDerivAt_kummerM a two_add_natCast_ne_zero (-t / σ ^ 2)).comp t h_in
    rw [h23] at h1; exact h1.congr_deriv (by ring)
  have hdg : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ u * Real.kummerM a 2 (-u / σ ^ 2))
      (Real.kummerM a 2 (-t / σ ^ 2) -
        (t / σ ^ 2) * (a / 2 * Real.kummerM (a + 1) 3 (-t / σ ^ 2))) t := fun t ↦
    ((hasDerivAt_id t).mul (hdM t)).congr_deriv (by simp only [id_eq]; ring)
  have hdM_eq : deriv (Real.kummerM a 2) = fun u ↦ (a / 2) * Real.kummerM (a + 1) 3 u :=
    funext fun u ↦ by
      rw [← h23]; exact (Real.hasDerivAt_kummerM a two_add_natCast_ne_zero u).deriv
  have hdM2 : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ a / 2 * Real.kummerM (a + 1) 3 (-u / σ ^ 2))
      (-(1 / σ ^ 2) * deriv (deriv (Real.kummerM a 2)) (-t / σ ^ 2)) t := fun t ↦ by
    have hdiff : DifferentiableAt ℝ (fun y ↦ a / 2 * Real.kummerM (a + 1) 3 y) (-t / σ ^ 2) :=
      (((Real.contDiff_kummerM (a + 1) h3).differentiable (by simp)).const_mul
        (a / 2)).differentiableAt
    have h_in : HasDerivAt (fun u : ℝ ↦ -u / σ ^ 2) (-1 / σ ^ 2) t :=
      (hasDerivAt_id t).neg.div_const (σ ^ 2)
    have hc := hdiff.hasDerivAt.comp t h_in
    have hd2 : deriv (fun y ↦ a / 2 * Real.kummerM (a + 1) 3 y) (-t / σ ^ 2) =
        deriv (deriv (Real.kummerM a 2)) (-t / σ ^ 2) := by rw [← hdM_eq]
    rw [hd2] at hc
    exact hc.congr_deriv (by ring)
  have hdg2 : ∀ t : ℝ,
      HasDerivAt (deriv (fun u : ℝ ↦ u * Real.kummerM a 2 (-u / σ ^ 2)))
        (-(2 / σ ^ 2) * (a / 2 * Real.kummerM (a + 1) 3 (-t / σ ^ 2)) +
          (t / σ ^ 4) * deriv (deriv (Real.kummerM a 2)) (-t / σ ^ 2)) t := fun t ↦ by
    rw [funext fun u ↦ (hdg u).deriv]
    refine ((hdM t).sub (((hasDerivAt_id t).div_const (σ ^ 2)).mul (hdM2 t))).congr_deriv ?_
    simp only [id_eq]; ring
  refine ⟨fun t ↦ (hdg t).differentiableAt, fun t ↦ (hdg2 t).differentiableAt, ?_⟩
  dsimp only; rw [(hdg s).deriv, (hdg2 s).deriv]
  have hode := Real.kummerM_ode a two_add_natCast_ne_zero (-s / σ ^ 2)
  have hd1 : deriv (Real.kummerM a 2) (-s / σ ^ 2) =
      a / 2 * Real.kummerM (a + 1) 3 (-s / σ ^ 2) := by rw [hdM_eq]
  have hode' : (-s / σ ^ 2) * deriv (deriv (Real.kummerM a 2)) (-s / σ ^ 2) +
      (2 - (-s / σ ^ 2)) * (a / 2 * Real.kummerM (a + 1) 3 (-s / σ ^ 2)) -
      a * Real.kummerM a 2 (-s / σ ^ 2) = 0 := by rwa [hd1] at hode
  have halg :
      s * (Real.kummerM a 2 (-s / σ ^ 2) -
          s / σ ^ 2 * (a / 2 * Real.kummerM (a + 1) 3 (-s / σ ^ 2))) +
      σ ^ 2 * s * (-(2 / σ ^ 2) * (a / 2 * Real.kummerM (a + 1) 3 (-s / σ ^ 2)) +
        s / σ ^ 4 * deriv (deriv (Real.kummerM a 2)) (-s / σ ^ 2)) -
      (1 - a) * (s * Real.kummerM a 2 (-s / σ ^ 2)) =
      -s * ((-s / σ ^ 2) * deriv (deriv (Real.kummerM a 2)) (-s / σ ^ 2) +
        (2 - (-s / σ ^ 2)) * (a / 2 * Real.kummerM (a + 1) 3 (-s / σ ^ 2)) -
        a * Real.kummerM a 2 (-s / σ ^ 2)) := by field_simp [hσ]; ring
  rw [hode', mul_zero, sub_eq_zero] at halg
  exact halg

/-- The Laplace-transformed survival probability `survivalLaplace σ s_d p` solves the backward
Fokker–Planck ODE `s * S'(s) + σ ^ 2 * s * S''(s) = p * S(s) - 1` with boundary condition
`S(s_d) = 0`. -/
theorem survivalLaplace_ode {σ s_d p : ℝ} (hσ : σ ≠ 0) (hs_d : s_d ≠ 0) (hp : p ≠ 0)
    (hM : Real.kummerM (1 - p) 2 (-s_d / σ ^ 2) ≠ 0) (s : ℝ) :
    (s * deriv (survivalLaplace σ s_d p) s +
        σ ^ 2 * s * deriv (deriv (survivalLaplace σ s_d p)) s =
        p * survivalLaplace σ s_d p s - 1) ∧
      survivalLaplace σ s_d p s_d = 0 := by
  refine ⟨?_, survivalLaplace_self hs_d hM⟩
  set c : ℝ := 1 / (p * s_d * Real.kummerM (1 - p) 2 (-s_d / σ ^ 2))
  set g : ℝ → ℝ := fun t ↦ t * Real.kummerM (1 - p) 2 (-t / σ ^ 2)
  obtain ⟨hg1, hg2, hode⟩ := mul_kummerM_scaled_ode (1 - p) σ s hσ
  have hS : survivalLaplace σ s_d p = fun t ↦ 1 / p - c * g t := by
    ext t; simp only [survivalLaplace_apply, c, g]; field_simp [hp, hs_d]
  have hd1 : deriv (survivalLaplace σ s_d p) = fun t ↦ -c * deriv g t := funext fun t ↦ by
    rw [hS]
    exact (((hasDerivAt_const t (1 / p)).sub ((hg1 t).hasDerivAt.const_mul c)).congr_deriv
      (by ring)).deriv
  rw [hd1, deriv_const_mul (-c) (hg2 s), hS, show 1 - (1 - p) = p by ring] at *
  have h1p : p * (1 / p) = 1 := mul_one_div_cancel hp
  linear_combination -c * hode - h1p

/-! ### Section 3.2: Division/Absorption Probabilities and Integer Evaluations -/

private lemma ascPochhammer_eval_two_nat (n : ℕ) :
    (ascPochhammer ℂ n).eval 2 = ((n + 1).factorial : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ih,
      show (n + 1 + 1).factorial = (n + 1 + 1) * (n + 1).factorial from
        Nat.factorial_succ (n + 1)]
    push_cast; ring

/-- Closed form `Real.kummerM 1 2 (-x) = (1 - Real.exp (-x)) / x` for `x ≠ 0`. -/
theorem kummerM_one_two_neg {x : ℝ} (hx : x ≠ 0) :
    Real.kummerM 1 2 (-x) = (1 - Real.exp (-x)) / x := by
  have hb : ∀ n : ℕ, (2 : ℂ) + n ≠ 0 := fun n ↦ by exact_mod_cast two_add_natCast_ne_zero n
  have hsum_k := (Complex.hasSum_kummerM 1 hb ((-x : ℝ) : ℂ)).mul_left ((-x : ℝ) : ℂ)
  have hsum_e : HasSum (fun n : ℕ ↦ ((-x : ℝ) : ℂ) ^ (n + 1) / ((n + 1).factorial : ℂ))
      (Complex.exp ((-x : ℝ) : ℂ) - 1) := by
    rw [Complex.exp_eq_exp_ℂ]
    simpa [Finset.range_one] using
      (hasSum_nat_add_iff' 1).mpr (NormedSpace.expSeries_div_hasSum_exp ((-x : ℝ) : ℂ))
  have hcongr :
      (fun n : ℕ ↦ ((-x : ℝ) : ℂ) * ((ascPochhammer ℂ n).eval 1 /
        ((ascPochhammer ℂ n).eval 2 * (n.factorial : ℂ)) * ((-x : ℝ) : ℂ) ^ n)) =
      fun n : ℕ ↦ ((-x : ℝ) : ℂ) ^ (n + 1) / ((n + 1).factorial : ℂ) := by
    ext n; rw [ascPochhammer_eval_one, ascPochhammer_eval_two_nat, pow_succ]
    field_simp [(Nat.cast_ne_zero.mpr n.factorial_ne_zero : (n.factorial : ℂ) ≠ 0)]
  rw [hcongr] at hsum_k
  have hre := congrArg Complex.re (hsum_k.unique hsum_e)
  rw [← Complex.ofReal_exp] at hre
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.sub_re, Complex.one_re] at hre
  rw [Real.kummerM_def]
  have hcast : ((1 : ℝ) : ℂ) = 1 ∧ ((2 : ℝ) : ℂ) = 2 ∧ ((-x : ℝ) : ℂ) = (-x : ℝ) := by
    norm_num
  rw [hcast.1, hcast.2.1]
  have hx_mul : x * (Complex.kummerM 1 2 ((-x : ℝ) : ℂ)).re = 1 - Real.exp (-x) := by linarith
  field_simp [hx]; linarith

/-- Division probability `p_div = \tilde ρ(0)` before absorption at size zero. -/
noncomputable def divProb (σ : ℝ) : ℝ := genTimeLaplace σ 1 2 0

@[simp]
lemma divProb_apply (σ : ℝ) : divProb σ = genTimeLaplace σ 1 2 0 := by unfold divProb; rfl

/-- Absorption probability `p_abs = 1 - p_div` at size zero before reaching `s_d = 2`. -/
noncomputable def absProb (σ : ℝ) : ℝ := 1 - divProb σ

@[simp]
lemma absProb_apply (σ : ℝ) : absProb σ = 1 - divProb σ := by unfold absProb; rfl

/-- Explicit division probability `p_div = (1 - exp (-σ⁻¹ ^ 2)) / (1 - exp (-2 * σ⁻¹ ^ 2))`. -/
theorem divProb_eq {σ : ℝ} (hσ : σ ≠ 0) :
    divProb σ = (1 - Real.exp (-σ⁻¹ ^ 2)) / (1 - Real.exp (-2 * σ⁻¹ ^ 2)) := by
  have hx1 : σ⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero hσ)
  have hx2 : 2 * σ⁻¹ ^ 2 ≠ 0 := mul_ne_zero two_ne_zero hx1
  have hden : 1 - Real.exp (-2 * σ⁻¹ ^ 2) ≠ 0 :=
    ne_of_gt (sub_pos.mpr (Real.exp_lt_one_iff.mpr
      (by linarith [show 0 < 2 * σ⁻¹ ^ 2 by positivity])))
  simp only [divProb_apply, genTimeLaplace_apply, sub_zero]
  rw [show -1 / σ ^ 2 = -(σ⁻¹ ^ 2) by field_simp [hσ],
    show -2 / σ ^ 2 = -(2 * σ⁻¹ ^ 2) by field_simp [hσ],
    kummerM_one_two_neg hx1, kummerM_one_two_neg hx2]
  field_simp [hx1, hx2, hden]

/-- Explicit absorption probability
`p_abs = (exp (-σ⁻¹ ^ 2) - exp (-2 * σ⁻¹ ^ 2)) / (1 - exp (-2 * σ⁻¹ ^ 2))`. -/
theorem absProb_eq {σ : ℝ} (hσ : σ ≠ 0) :
    absProb σ =
      (Real.exp (-σ⁻¹ ^ 2) - Real.exp (-2 * σ⁻¹ ^ 2)) / (1 - Real.exp (-2 * σ⁻¹ ^ 2)) := by
  have hden : 1 - Real.exp (-2 * σ⁻¹ ^ 2) ≠ 0 :=
    ne_of_gt (sub_pos.mpr (Real.exp_lt_one_iff.mpr
      (by linarith [show 0 < 2 * σ⁻¹ ^ 2 by positivity])))
  rw [absProb_apply, divProb_eq hσ, one_sub_div hden]; ring

private lemma ascPochhammer_eval_neg_nat (k n : ℕ) :
    (ascPochhammer ℂ n).eval (-(k : ℂ)) =
      if n ≤ k then (-1 : ℂ) ^ n * (k.choose n : ℂ) * (n.factorial : ℂ) else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ih]
    split_ifs with hnk hnk1
    · rcases eq_or_lt_of_le hnk with rfl | hlt
      · omega
      · rw [show -(k : ℂ) + (n : ℂ) = -((k - n : ℕ) : ℂ) by rw [Nat.cast_sub hnk]; ring]
        have hchoose : ((k.choose (n + 1) * (n + 1) : ℕ) : ℂ) =
            ((k.choose n * (k - n) : ℕ) : ℂ) := by exact_mod_cast Nat.choose_succ_right_eq k n
        push_cast at hchoose; rw [Nat.factorial_succ, pow_succ]; push_cast
        linear_combination (-1 : ℂ) ^ n * (n.factorial : ℂ) * hchoose
    · rcases eq_or_lt_of_le hnk with rfl | hlt
      · simp
      · omega
    · omega
    · simp

/-- Polynomial reduction of Kummer's function at negative integer first parameter `1 - m`. -/
theorem kummerM_one_sub_natCast {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    Real.kummerM (1 - (m : ℝ)) 2 (-x) =
      ∑ n ∈ Finset.range m, ((m - 1).choose n : ℝ) * x ^ n / ((n + 1).factorial : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Real.kummerM_def, Complex.kummerM_def,
    show ((1 - ((1 + k : ℕ) : ℝ) : ℝ) : ℂ) = -(k : ℂ) by push_cast; ring,
    add_comm 1 k, Nat.add_sub_cancel, tsum_eq_sum (s := Finset.range (k + 1))]
  · rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnk : n ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    rw [ascPochhammer_eval_neg_nat]
    simp only [hnk, ↓reduceIte]
    rw [show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num, ascPochhammer_eval_two_nat]
    have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by rw [← mul_pow]; norm_num
    have hsimp : (-1 : ℂ) ^ n * (k.choose n : ℂ) * (n.factorial : ℂ) /
        (((n + 1).factorial : ℂ) * (n.factorial : ℂ)) * ((-x : ℝ) : ℂ) ^ n =
        (((k.choose n : ℝ) * x ^ n / ((n + 1).factorial : ℝ) : ℝ) : ℂ) := by
      push_cast; rw [show (-x : ℂ) = (-1 : ℂ) * (x : ℂ) by ring, mul_pow]
      calc (-1 : ℂ) ^ n * (k.choose n : ℂ) * (n.factorial : ℂ) /
            (((n + 1).factorial : ℂ) * (n.factorial : ℂ)) * ((-1 : ℂ) ^ n * (x : ℂ) ^ n)
        _ = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * (k.choose n : ℂ) * (x : ℂ) ^ n *
              (n.factorial : ℂ) / (((n + 1).factorial : ℂ) * (n.factorial : ℂ)) := by ring
        _ = (k.choose n : ℂ) * (x : ℂ) ^ n / ((n + 1).factorial : ℂ) := by
              rw [hsign, one_mul]; field_simp [hfac]
    rw [hsimp, Complex.ofReal_re]
  · intro n hn
    rw [Finset.mem_range] at hn
    rw [ascPochhammer_eval_neg_nat]
    simp only [show ¬ n ≤ k by omega, ↓reduceIte]; simp

/-- Closed-form ratio for `genTimeLaplace σ 1 2 m` at positive integers `m ≥ 1`. -/
theorem genTimeLaplace_natCast {σ : ℝ} (hσ : σ ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    genTimeLaplace σ 1 2 m =
      (∑ k ∈ Finset.range m,
          ((m - 1).choose k : ℝ) / (((k + 1).factorial : ℝ) * σ ^ (2 * k))) /
        (∑ k ∈ Finset.range m,
          ((m - 1).choose k : ℝ) * 2 ^ (k + 1) / (((k + 1).factorial : ℝ) * σ ^ (2 * k))) := by
  simp only [genTimeLaplace_apply]
  rw [show -1 / σ ^ 2 = -(1 / σ ^ 2) by ring, show -2 / σ ^ 2 = -(2 / σ ^ 2) by ring,
    kummerM_one_sub_natCast hm (1 / σ ^ 2), kummerM_one_sub_natCast hm (2 / σ ^ 2)]
  have hnum : (1 / 2 : ℝ) * ∑ k ∈ Finset.range m,
      ((m - 1).choose k : ℝ) * (1 / σ ^ 2) ^ k / ((k + 1).factorial : ℝ) =
      (1 / 2 : ℝ) * ∑ k ∈ Finset.range m,
        ((m - 1).choose k : ℝ) / (((k + 1).factorial : ℝ) * σ ^ (2 * k)) := by
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [one_div_pow, ← pow_mul]; field_simp [hσ]
  have hden : ∑ k ∈ Finset.range m,
      ((m - 1).choose k : ℝ) * (2 / σ ^ 2) ^ k / ((k + 1).factorial : ℝ) =
      (1 / 2 : ℝ) * ∑ k ∈ Finset.range m,
        ((m - 1).choose k : ℝ) * 2 ^ (k + 1) / (((k + 1).factorial : ℝ) * σ ^ (2 * k)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [div_pow, ← pow_mul, pow_succ]; field_simp [hσ]
  have hden_pos : 0 < ∑ k ∈ Finset.range m,
      ((m - 1).choose k : ℝ) * 2 ^ (k + 1) / (((k + 1).factorial : ℝ) * σ ^ (2 * k)) :=
    Finset.sum_pos' (fun k _ ↦ by
      have : 0 ≤ σ ^ (2 * k) := by rw [pow_mul]; positivity
      positivity) ⟨0, Finset.mem_range.mpr hm, by norm_num⟩
  rw [hnum, hden]; field_simp [hden_pos.ne']

/-- Euler–Lotka equation `\tilde ρ(1) = 1 / 2`, confirming population growth rate `Λ = 1`. -/
theorem genTimeLaplace_one (σ : ℝ) : genTimeLaplace σ 1 2 1 = 1 / 2 := by
  simp [genTimeLaplace_apply]

/-- Second integer moment transform `\tilde ρ(2) = (1 + 2 * σ ^ 2) / (4 + 4 * σ ^ 2)`. -/
theorem genTimeLaplace_two {σ : ℝ} (hσ : σ ≠ 0) :
    genTimeLaplace σ 1 2 2 = (1 + 2 * σ ^ 2) / (4 + 4 * σ ^ 2) := by
  have h2 : genTimeLaplace σ 1 2 2 = genTimeLaplace σ 1 2 ((2 : ℕ) : ℝ) := by norm_num
  rw [h2, genTimeLaplace_natCast hσ (by decide), Finset.sum_range_succ, Finset.sum_range_one,
    Finset.sum_range_succ, Finset.sum_range_one]
  norm_num; field_simp [hσ]; ring

/-- Third integer moment transform
`\tilde ρ(3) = (1 + 6 * σ ^ 2 + 6 * σ ^ 4) / (8 + 24 * σ ^ 2 + 12 * σ ^ 4)`. -/
theorem genTimeLaplace_three {σ : ℝ} (hσ : σ ≠ 0) :
    genTimeLaplace σ 1 2 3 = (1 + 6 * σ ^ 2 + 6 * σ ^ 4) / (8 + 24 * σ ^ 2 + 12 * σ ^ 4) := by
  have h3 : genTimeLaplace σ 1 2 3 = genTimeLaplace σ 1 2 ((3 : ℕ) : ℝ) := by norm_num
  rw [h3, genTimeLaplace_natCast hσ (by decide), Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num; field_simp [hσ]; ring

/-! ### Section 3.3: Exponential Growth Prefactor -/

/-- Exponential population-growth prefactor `c = -1 / (4 * \tilde ρ'(1))` in `\langle N_t \rangle ~
c * e^{Λ t}`. -/
noncomputable def expGrowthPrefactor (σ : ℝ) : ℝ := -1 / (4 * deriv (genTimeLaplace σ 1 2) 1)

@[simp]
lemma expGrowthPrefactor_apply (σ : ℝ) :
    expGrowthPrefactor σ = -1 / (4 * deriv (genTimeLaplace σ 1 2) 1) := by
  unfold expGrowthPrefactor; rfl

private lemma abs_ascPochhammer_eval_le_factorial {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 2) (n : ℕ) :
    |(ascPochhammer ℝ n).eval a| ≤ ((n + 1).factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, abs_mul, Nat.factorial_succ]
    have hnonneg : 0 ≤ a + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [abs_of_nonneg hnonneg]; push_cast
    calc |(ascPochhammer ℝ n).eval a| * (a + (n : ℝ))
      _ ≤ ((n + 1).factorial : ℝ) * ((n + 2 : ℕ) : ℝ) :=
          mul_le_mul ih (by push_cast; linarith) hnonneg (by positivity)
      _ = ((n : ℝ) + 1 + 1) * ((n + 1).factorial : ℝ) := by push_cast; ring

private lemma hasSum_kummerM_two_real (a y : ℝ) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℝ n).eval a /
        (((n + 1).factorial : ℝ) * (n.factorial : ℝ)) * y ^ n)
      (Real.kummerM a 2 y) := by
  have hb : ∀ n : ℕ, (2 : ℂ) + n ≠ 0 := fun n ↦ by exact_mod_cast two_add_natCast_ne_zero n
  have hsum := Complex.hasSum_kummerM (a : ℂ) hb (y : ℂ)
  have hcongr :
      (fun n : ℕ ↦ (ascPochhammer ℂ n).eval (a : ℂ) /
        ((ascPochhammer ℂ n).eval 2 * (n.factorial : ℂ)) * (y : ℂ) ^ n) =
      fun n : ℕ ↦ (((ascPochhammer ℝ n).eval a /
        (((n + 1).factorial : ℝ) * (n.factorial : ℝ)) * y ^ n : ℝ) : ℂ) := by
    ext n; rw [ascPochhammer_eval_two_nat]
    have h1 : (ascPochhammer ℂ n).eval (a : ℂ) = (((ascPochhammer ℝ n).eval a : ℝ) : ℂ) := by
      induction n with | zero => simp | succ k ih => simp [ascPochhammer_succ_eval, ih]
    rw [h1]; push_cast; rfl
  rw [hcongr] at hsum
  have hre := Complex.reCLM.hasSum hsum
  have hterm : (fun n : ℕ ↦ Complex.reCLM (((ascPochhammer ℝ n).eval a /
      (((n + 1).factorial : ℝ) * (n.factorial : ℝ)) * y ^ n : ℝ) : ℂ)) =
      fun n : ℕ ↦ (ascPochhammer ℝ n).eval a /
        (((n + 1).factorial : ℝ) * (n.factorial : ℝ)) * y ^ n :=
    funext fun _ ↦ Complex.ofReal_re _
  rw [hterm] at hre; simpa [Real.kummerM_def] using hre

private lemma eval_ascPochhammer_succ_left_real (n : ℕ) (a : ℝ) :
    (ascPochhammer ℝ (n + 1)).eval a = a * (ascPochhammer ℝ n).eval (a + 1) := by
  induction n with
  | zero => simp [ascPochhammer_one]
  | succ n ih => rw [ascPochhammer_succ_eval, ih, ascPochhammer_succ_eval]; push_cast; ring

private lemma hasDerivAt_kummerM_first_zero {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun a : ℝ ↦ Real.kummerM a 2 (-x))
      (-eulerMascheroniConstant - Real.log x - Real.expIntegralE1 x -
        (1 - Real.exp (-x)) / x + 1) 0 := by
  let f : ℝ → ℕ → ℝ := fun a n ↦
    (ascPochhammer ℝ n).eval (a + 1) / (((n + 2).factorial : ℝ) * ((n + 1).factorial : ℝ)) *
      (-x) ^ (n + 1)
  let g : ℕ → ℝ := fun n ↦
    (-x) ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * ((n + 2).factorial : ℝ))
  let bound : ℕ → ℝ := fun n ↦ x ^ (n + 1) / ((n + 2).factorial : ℝ)
  have hbound_sum' : Summable bound := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by dsimp [bound]; positivity) (fun n ↦ ?_)
      ((NormedSpace.expSeries_div_hasSum_exp x).summable.comp_injective
        (add_left_injective 1))
    dsimp [bound]; exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by exact_mod_cast Nat.factorial_le (Nat.le_succ (n + 1)))
  have hlim : Tendsto (fun a : ℝ ↦ ∑' n : ℕ, f a n) (𝓝[≠] 0) (𝓝 (∑' n : ℕ, g n)) := by
    refine tendsto_tsum_of_dominated_convergence hbound_sum' (fun n ↦ ?_) ?_
    · have hcont : Continuous (fun a : ℝ ↦ (ascPochhammer ℝ n).eval (a + 1)) := by
        induction n with
        | zero => simp only [ascPochhammer_zero, Polynomial.eval_one]; exact continuous_const
        | succ k ih =>
          simp only [ascPochhammer_succ_eval]
          exact ih.mul (by fun_prop)
      have h0 : Tendsto (fun a : ℝ ↦ (ascPochhammer ℝ n).eval (a + 1)) (𝓝[≠] 0)
          (𝓝 ((n.factorial : ℝ))) := by
        simpa [ascPochhammer_eval_one] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      have hmul := (h0.div_const (((n + 2).factorial : ℝ) * ((n + 1).factorial : ℝ))).mul_const
        ((-x) ^ (n + 1))
      have hg_eq : (n.factorial : ℝ) / (((n + 2).factorial : ℝ) * ((n + 1).factorial : ℝ)) *
          (-x) ^ (n + 1) = g n := by
        dsimp [g]
        have hfac1 : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        rw [hfac1]; field_simp [(by positivity : (n.factorial : ℝ) ≠ 0),
          (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0)]
      exact hg_eq ▸ hmul
    · filter_upwards [inter_mem_nhdsWithin {0}ᶜ (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)]
        with a ha
      intro n
      have ha_abs : |a| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ha.2
      have hp := abs_ascPochhammer_eval_le_factorial (a := a + 1)
        (by linarith [(abs_lt.mp ha_abs).1]) (by linarith [(abs_lt.mp ha_abs).2]) n
      dsimp [f, bound]
      rw [abs_mul, abs_div,
        abs_of_pos (by positivity : (0 : ℝ) < ((n + 2).factorial : ℝ) * ((n + 1).factorial : ℝ)),
        abs_pow, abs_neg, abs_of_pos hx]
      have hfac : (0 : ℝ) < ((n + 1).factorial : ℝ) := by positivity
      calc |(ascPochhammer ℝ n).eval (a + 1)| /
            (((n + 2).factorial : ℝ) * ((n + 1).factorial : ℝ)) * x ^ (n + 1)
        _ ≤ ((n + 1).factorial : ℝ) /
            (((n + 2).factorial : ℝ) * ((n + 1).factorial : ℝ)) * x ^ (n + 1) := by gcongr
        _ = x ^ (n + 1) / ((n + 2).factorial : ℝ) := by field_simp [hfac.ne']
  have hslope : ∀ᶠ a in 𝓝[≠] (0 : ℝ),
      (Real.kummerM a 2 (-x) - Real.kummerM 0 2 (-x)) / a = ∑' n : ℕ, f a n := by
    filter_upwards [self_mem_nhdsWithin] with a (ha : a ≠ 0)
    have hsum := hasSum_kummerM_two_real a (-x)
    rw [Real.kummerM_zero_left, ← hsum.tsum_eq, hsum.summable.tsum_eq_zero_add]
    simp only [ascPochhammer_zero, Polynomial.eval_one, zero_add, Nat.factorial_zero,
      Nat.cast_one, mul_one, pow_zero, Nat.factorial_one, div_one, add_sub_cancel_left]
    rw [← tsum_div_const]
    refine tsum_congr fun n ↦ ?_
    dsimp [f]; rw [eval_ascPochhammer_succ_left_real]; field_simp [ha]
  let t1 : ℕ → ℝ := fun n ↦
    (-1 : ℝ) ^ n * x ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ))
  let t2 : ℕ → ℝ := fun n ↦ (-x) ^ (n + 1) / ((n + 2).factorial : ℝ)
  have ht1_sum : Summable t1 := by
    refine Summable.of_norm_bounded
      ((NormedSpace.expSeries_div_hasSum_exp x).summable.comp_injective
        (add_left_injective 1)) fun n ↦ ?_
    dsimp [t1]
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.succ_pos n))
  have ht2_sum : Summable t2 := by
    refine (((NormedSpace.expSeries_div_hasSum_exp (-x)).summable.comp_injective
      (add_left_injective 2)).div_const (-x)).congr fun n ↦ ?_
    dsimp [t2]; rw [pow_succ (-x) (n + 1)]; field_simp [hx.ne']
  have hg_term : g = fun n : ℕ ↦ -t1 n - t2 n := by
    ext n; dsimp [g, t1, t2]
    have hfac2 : ((n + 2).factorial : ℝ) = ((n + 2 : ℕ) : ℝ) * ((n + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [neg_pow, pow_succ (-1 : ℝ) n, hfac2]
    field_simp [(by positivity : ((n + 1).factorial : ℝ) ≠ 0),
      (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0), (by positivity : ((n + 2 : ℕ) : ℝ) ≠ 0)]
    push_cast; ring
  have ht2_eq : ∑' n : ℕ, t2 n = (1 - Real.exp (-x)) / x - 1 := by
    have hshift :=
      ((hasSum_nat_add_iff' 2).mpr (NormedSpace.expSeries_div_hasSum_exp (-x))).div_const (-x)
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hshift
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
      Nat.factorial_one, ← Real.exp_eq_exp_ℝ] at hshift
    have hcongr2 : (fun n : ℕ ↦ (-x) ^ (n + 2) / ((n + 2).factorial : ℝ) / (-x)) = t2 := by
      ext n; dsimp [t2]; rw [pow_succ (-x) (n + 1)]; field_simp [hx.ne']
    rw [hcongr2] at hshift; rw [hshift.tsum_eq]; field_simp [hx.ne']; ring
  have hg_val : ∑' n : ℕ, g n =
      -eulerMascheroniConstant - Real.log x - Real.expIntegralE1 x -
        (1 - Real.exp (-x)) / x + 1 := by
    have ht1_eq : ∑' n : ℕ, t1 n = Real.expIntegralE1 x + eulerMascheroniConstant + Real.log x := by
      linarith [Real.expIntegralE1_eq_tsum hx]
    rw [hg_term, ht1_sum.neg.tsum_sub ht2_sum, tsum_neg, ht1_eq, ht2_eq]; ring
  rw [hasDerivAt_iff_tendsto_slope]
  have hlim' : Tendsto (fun a : ℝ ↦ ∑' n : ℕ, f a n) (𝓝[≠] 0)
      (𝓝 (-eulerMascheroniConstant - Real.log x - Real.expIntegralE1 x -
        (1 - Real.exp (-x)) / x + 1)) := hg_val ▸ hlim
  refine hlim'.congr' ?_
  filter_upwards [hslope] with a ha; simpa [slope_def_field, div_eq_inv_mul] using ha.symm

/-- Closed form of the exponential population-growth prefactor `c` in terms of
`Real.expIntegralE1`. -/
theorem expGrowthPrefactor_eq {σ : ℝ} (hσ : σ ≠ 0) :
    expGrowthPrefactor σ =
      (2 * (Real.log 2 - Real.expIntegralE1 (1 / σ ^ 2) + Real.expIntegralE1 (2 / σ ^ 2)) -
        σ ^ 2 * (1 - Real.exp (-1 / σ ^ 2)) ^ 2)⁻¹ := by
  have hu1 : 0 < 1 / σ ^ 2 := by positivity
  have hu2 : 0 < 2 / σ ^ 2 := by positivity
  have h0 : (1 : ℝ) - 1 = 0 := sub_self 1
  have hp : HasDerivAt (fun p : ℝ ↦ 1 - p) (-1) 1 :=
    ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (1 : ℝ))).congr_deriv (by ring)
  have hd1 := (h0 ▸ hasDerivAt_kummerM_first_zero hu1).comp (1 : ℝ) hp
  have hd2 := (h0 ▸ hasDerivAt_kummerM_first_zero hu2).comp (1 : ℝ) hp
  have hdiv := ((hd1.div hd2 (by simp [Real.kummerM_zero_left])).const_mul (1 / 2 : ℝ))
  have hfun : (fun p : ℝ ↦ (1 / 2) * (Real.kummerM (1 - p) 2 (-(1 / σ ^ 2)) /
      Real.kummerM (1 - p) 2 (-(2 / σ ^ 2)))) = genTimeLaplace σ 1 2 := by
    ext p; simp only [genTimeLaplace_apply]; ring
  have hrho : HasDerivAt (genTimeLaplace σ 1 2) _ 1 := hdiv.congr_of_eventuallyEq
    (Eventually.of_forall fun p ↦ congrFun hfun.symm p)
  rw [expGrowthPrefactor_apply, hrho.deriv]
  have hlog : Real.log (2 / σ ^ 2) = Real.log 2 + Real.log (1 / σ ^ 2) := by
    rw [show 2 / σ ^ 2 = 2 * (1 / σ ^ 2) by ring, Real.log_mul two_ne_zero hu1.ne']
  have hexp2 : Real.exp (-(2 / σ ^ 2)) = (Real.exp (-1 / σ ^ 2)) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  simp only [Function.comp_def, sub_self, Real.kummerM_zero_left]
  rw [hlog, hexp2, show -(1 / σ ^ 2) = -1 / σ ^ 2 by ring]
  have hden_eq :
      4 * ((1 / 2) *
        (((-eulerMascheroniConstant - Real.log (1 / σ ^ 2) - Real.expIntegralE1 (1 / σ ^ 2) -
            (1 - Real.exp (-1 / σ ^ 2)) / (1 / σ ^ 2) + 1) * -1 * 1 -
          1 * ((-eulerMascheroniConstant - (Real.log 2 + Real.log (1 / σ ^ 2)) -
            Real.expIntegralE1 (2 / σ ^ 2) -
            (1 - Real.exp (-1 / σ ^ 2) ^ 2) / (2 / σ ^ 2) + 1) * -1)) / 1 ^ 2)) =
      -(2 * (Real.log 2 - Real.expIntegralE1 (1 / σ ^ 2) + Real.expIntegralE1 (2 / σ ^ 2)) -
        σ ^ 2 * (1 - Real.exp (-1 / σ ^ 2)) ^ 2) := by
    field_simp [hσ]; ring
  rw [hden_eq, neg_div_neg_eq, one_div]

end

end Papers.arxiv_2512_05190
