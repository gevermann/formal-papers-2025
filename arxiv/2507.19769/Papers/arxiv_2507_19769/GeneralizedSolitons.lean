module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Khare, Avadh Saxena, "Solitons of
   the Symmetric $ϕ^4$-$ϕ^2 |ϕ|$-$ϕ^2$ Triple Well Model", arXiv:2507.19769 (v1),
   https://arxiv.org/abs/2507.19769v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2507_19769.GeneralizedPotential
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Soliton Solutions and Non-Existence Results for the Generalized Triple-Well Model

Formalization of Eqs. `(2.9)`–`(2.26)` of Khare and Saxena (`arXiv:2507.19769v1`), covering
critical kink and antikink solutions at `μ = 2n / (2n + 1)^2`, Pulse Solution I (including the
corrected kink–antikink superposition prefactor vs. Eq. `(2.15)`), the exact second-derivative
formula vs. Eq. `(2.17)`, and non-existence of Pulse Solution II for all `n ≥ 2`. All proofs use
standard Lean axioms.

## Source correspondence

* `asphi8.tex`: Section 4.2–4.4 (lines 581–709), Eqs. `(2.9)`–`(2.26)`.

## Formalization Notes

* Eq. `(2.15)` (`asphi8.tex`, line 642) prints prefactor `(n * μ) / 2 ^ (1 / (2n - 1))` in place of
  `((n * μ) / 2) ^ (1 / (2 * (2n - 1)))` (`genPulseOne_tanh_superposition` and
  `genPulseOne_eq_two_fifteen_counterexample`).
* Eq. `(2.17)` (`asphi8.tex`, lines 657–662) omits the factor
  `A * f(x) ^ (1 / (2n - 1) - 2) * (B + cosh(β x) ^ 2) ^ (-4)` from the second derivative of
  Eq. `(2.16)` (`hasDerivAt_genPulseTwoAnsatz_second` and
  `genPulseTwoAnsatz_eq_two_seventeen_counterexample`).
* Eqs. `(2.16)`–`(2.26)` (`asphi8.tex`, lines 648–709): Pulse Solution II admits no solution for
  any integer `n ≥ 2` (`genPulseTwoAnsatz_not_solution`), and line 706 misprints `D = 2n` at
  `μ = 2n / (2n + 1)^2` in place of `D = 2n / (2n + 1)` (`genPulseTwo_line706_crit_D`).
-/

public section

noncomputable section

namespace Papers.arxiv_2507_19769

private lemma gen_two_mul_sub_one_add_one {n : ℕ} (hn : 1 ≤ n) :
    (2 * n - 1) + 1 = 2 * n := by omega

/-! ### 1. Critical Kink and Antikink Solutions at `μ = 2n / (2n + 1)^2` (Eqs. `(2.9)`–`(2.12)`) -/

/-- Critical wave number `β = √(n(2n - 1)^2 / (2(2n + 1)^2))` of Eq. `(2.10)`. -/
@[expose] def genCritBeta (n : ℕ) : ℝ :=
  √((n : ℝ) * (2 * n - 1 : ℝ) ^ 2 / (2 * (2 * n + 1 : ℝ) ^ 2))

/-- Pointwise evaluation of `genCritBeta`. -/
@[simp]
theorem genCritBeta_apply (n : ℕ) :
    genCritBeta n = √((n : ℝ) * (2 * n - 1 : ℝ) ^ 2 / (2 * (2 * n + 1 : ℝ) ^ 2)) := rfl

/-- Positive critical kink (`s = 1`) and antikink (`s = -1`) of Eq. `(2.11)`. -/
@[expose] def genCritKinkPos (n : ℕ) (s x : ℝ) : ℝ :=
  ((n : ℝ) / (2 * n + 1 : ℝ)) ^ (1 / (2 * n - 1 : ℝ)) *
    (1 + s * Real.tanh (genCritBeta n * x)) ^ (1 / (2 * n - 1 : ℝ))

/-- Pointwise evaluation of `genCritKinkPos`. -/
@[simp]
theorem genCritKinkPos_apply (n : ℕ) (s x : ℝ) :
    genCritKinkPos n s x =
      ((n : ℝ) / (2 * n + 1 : ℝ)) ^ (1 / (2 * n - 1 : ℝ)) *
        (1 + s * Real.tanh (genCritBeta n * x)) ^ (1 / (2 * n - 1 : ℝ)) := rfl

/-- Negative critical kink (`s = 1`) and antikink (`s = -1`) of Eq. `(2.12)`. -/
@[expose] def genCritKinkNeg (n : ℕ) (s x : ℝ) : ℝ :=
  -genCritKinkPos n s x

/-- Pointwise evaluation of `genCritKinkNeg`. -/
@[simp]
theorem genCritKinkNeg_apply (n : ℕ) (s x : ℝ) :
    genCritKinkNeg n s x = -genCritKinkPos n s x := rfl

private lemma gen_tanh_bounds (y : ℝ) : -1 < Real.tanh y ∧ Real.tanh y < 1 := by
  have h1 : 1 - Real.tanh y ^ 2 = 1 / Real.cosh y ^ 2 := Real.one_sub_tanh_sq y
  have h2 : 0 < 1 / Real.cosh y ^ 2 := div_pos zero_lt_one (sq_pos_of_pos (Real.cosh_pos y))
  have hsq : Real.tanh y ^ 2 < 1 := by linarith
  exact ⟨by nlinarith, by nlinarith⟩

private lemma gen_one_add_sign_tanh_pos {s : ℝ} (hs : s ∈ ({1, -1} : Set ℝ)) (y : ℝ) :
    0 < 1 + s * Real.tanh y := by
  have hb := gen_tanh_bounds y
  rcases hs with rfl | h
  · linarith
  · rw [Set.mem_singleton_iff] at h; subst h; linarith

/-- Positivity of `genCritBeta` for all `n ≥ 1`. -/
lemma genCritBeta_pos {n : ℕ} (hn : 1 ≤ n) : 0 < genCritBeta n := by
  apply Real.sqrt_pos.mpr
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have h2n1 : (0 : ℝ) < 2 * n - 1 := by linarith
  positivity

/-- Positivity of `genCritKinkPos` for all `n ≥ 1`, `s ∈ {1, -1}`, and `x : ℝ`. -/
theorem genCritKinkPos_pos {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : s ∈ ({1, -1} : Set ℝ)) (x : ℝ) :
    0 < genCritKinkPos n s x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine mul_pos (Real.rpow_pos_of_pos (by positivity) _) ?_
  exact Real.rpow_pos_of_pos (gen_one_add_sign_tanh_pos hs _) _

/-- Negativity of `genCritKinkNeg` for all `n ≥ 1`, `s ∈ {1, -1}`, and `x : ℝ`. -/
theorem genCritKinkNeg_neg {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : s ∈ ({1, -1} : Set ℝ)) (x : ℝ) :
    genCritKinkNeg n s x < 0 :=
  neg_lt_zero.mpr (genCritKinkPos_pos hn hs x)

/-- `genCritKinkPos` is an exact smooth solution of Eq. `(2.8)` at `μ = 2n / (2n + 1)^2`. -/
theorem genCritKinkPos_isSmoothSolution {n : ℕ} (hn : 1 ≤ n) {s : ℝ}
    (hs : s ∈ ({1, -1} : Set ℝ)) :
    ∃ dϕ d2ϕ : ℝ → ℝ,
      IsGenSmoothFieldEqSolution n ((2 * n : ℝ) / (2 * n + 1 : ℝ) ^ 2)
        (genCritKinkPos n s) dϕ d2ϕ := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h2n1_pos : (0 : ℝ) < 2 * n - 1 := by linarith
  have h2n1_ne : (2 * n - 1 : ℝ) ≠ 0 := h2n1_pos.ne'
  have hs_sq : s ^ 2 = 1 := by
    rcases hs with rfl | h
    · norm_num
    · rw [Set.mem_singleton_iff] at h; subst h; norm_num
  let p : ℝ := 1 / (2 * n - 1 : ℝ)
  let β : ℝ := genCritBeta n
  let C : ℝ := ((n : ℝ) / (2 * n + 1 : ℝ)) ^ p
  let u : ℝ → ℝ := fun x ↦ 1 + s * Real.tanh (β * x)
  have hβ_sq : β ^ 2 = (n : ℝ) * (2 * n - 1 : ℝ) ^ 2 / (2 * (2 * n + 1 : ℝ) ^ 2) :=
    Real.sq_sqrt (by positivity)
  have hC_pos : 0 < C := Real.rpow_pos_of_pos (by positivity) _
  have hC_pow : C ^ (2 * n - 1) = (n : ℝ) / (2 * n + 1 : ℝ) := by
    have hr : C ^ (2 * n - 1) = C ^ ((2 * n - 1 : ℕ) : ℝ) := (Real.rpow_natCast C _).symm
    rw [hr]
    simp only [C, p, ← Real.rpow_mul (show (0 : ℝ) ≤ n / (2 * n + 1 : ℝ) by positivity)]
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
      one_div_mul_cancel h2n1_ne, Real.rpow_one]
  have hu_pos : ∀ x : ℝ, 0 < u x := fun x ↦ gen_one_add_sign_tanh_pos hs (β * x)
  have hu_deriv : ∀ x : ℝ, HasDerivAt u (s * β * u x * (2 - u x)) x := by
    intro x
    have hlin : HasDerivAt (fun y : ℝ ↦ β * y) β x := by
      simpa using (hasDerivAt_id x).const_mul β
    have ht : HasDerivAt (fun y : ℝ ↦ Real.tanh (β * y))
        ((1 / Real.cosh (β * x) ^ 2) * β) x :=
      (Real.hasDerivAt_tanh (β * x)).comp x hlin
    have h1 : HasDerivAt u (s * ((1 / Real.cosh (β * x) ^ 2) * β)) x :=
      (ht.const_mul s).const_add 1
    convert h1 using 1
    have hsech : 1 / Real.cosh (β * x) ^ 2 = 1 - Real.tanh (β * x) ^ 2 :=
      (Real.one_sub_tanh_sq (β * x)).symm
    rw [hsech]
    dsimp only [u]
    linear_combination -β * Real.tanh (β * x) ^ 2 * s * hs_sq
  let dϕ : ℝ → ℝ := fun x ↦ p * s * β * genCritKinkPos n s x * (2 - u x)
  let d2ϕ : ℝ → ℝ := fun x ↦
    p * β ^ 2 * genCritKinkPos n s x * (2 - u x) * (2 * p - (p + 1) * u x)
  refine ⟨dϕ, d2ϕ, fun x ↦ ?_⟩
  have hup_deriv : HasDerivAt (fun y : ℝ ↦ u y ^ p)
      (p * u x ^ (p - 1) * (s * β * u x * (2 - u x))) x :=
    ((hu_deriv x).rpow_const (p := p) (Or.inl (hu_pos x).ne')).congr_deriv (by ring)
  have hϕ_deriv : HasDerivAt (genCritKinkPos n s) (dϕ x) x := by
    have hfn : ∀ y : ℝ, genCritKinkPos n s y = C * u y ^ p := fun _ ↦ rfl
    refine ((hup_deriv.const_mul C).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hfn)).congr_deriv ?_
    have hup : u x ^ (p - 1) * u x = u x ^ p := by
      calc u x ^ (p - 1) * u x = u x ^ (p - 1) * u x ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = u x ^ ((p - 1) + 1) := (Real.rpow_add (hu_pos x) _ _).symm
        _ = u x ^ p := by ring_nf
    dsimp only [dϕ, genCritKinkPos, C, p, β, u]
    calc C * (p * u x ^ (p - 1) * (s * β * u x * (2 - u x)))
        = p * s * β * (C * (u x ^ (p - 1) * u x)) * (2 - u x) := by ring
      _ = p * s * β * (C * u x ^ p) * (2 - u x) := by rw [hup]
  have hdϕ_deriv : HasDerivAt dϕ (d2ϕ x) x := by
    have h2u : HasDerivAt (fun y : ℝ ↦ 2 - u y) (-(s * β * u x * (2 - u x))) x :=
      (hu_deriv x).const_sub 2
    have hprod := hϕ_deriv.mul h2u
    have hcm := hprod.const_mul (p * s * β)
    have hfn : ∀ y : ℝ, dϕ y = p * s * β * (genCritKinkPos n s * fun y ↦ 2 - u y) y := by
      intro y; dsimp only [dϕ, Pi.mul_apply]; ring
    refine (hcm.congr_of_eventuallyEq (Filter.Eventually.of_forall hfn)).congr_deriv ?_
    dsimp only [d2ϕ, dϕ]
    calc p * s * β * (p * s * β * genCritKinkPos n s x * (2 - u x) * (2 - u x) +
          genCritKinkPos n s x * -(s * β * u x * (2 - u x)))
        = s ^ 2 * (p * β ^ 2 * genCritKinkPos n s x * (2 - u x) * (2 * p - (p + 1) * u x)) := by
          ring
      _ = p * β ^ 2 * genCritKinkPos n s x * (2 - u x) * (2 * p - (p + 1) * u x) := by
          rw [hs_sq, one_mul]
  refine ⟨hϕ_deriv, hdϕ_deriv, ?_⟩
  have hϕ_pow : genCritKinkPos n s x ^ (2 * n - 1) = ((n : ℝ) / (2 * n + 1 : ℝ)) * u x := by
    have hup_pow : (u x ^ p) ^ (2 * n - 1) = u x := by
      have hr : (u x ^ p) ^ (2 * n - 1) = (u x ^ p) ^ ((2 * n - 1 : ℕ) : ℝ) :=
        (Real.rpow_natCast _ _).symm
      rw [hr, ← Real.rpow_mul (hu_pos x).le]
      dsimp only [p]
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
        one_div_mul_cancel h2n1_ne, Real.rpow_one]
    dsimp only [genCritKinkPos]
    rw [mul_pow]
    change C ^ (2 * n - 1) * (u x ^ p) ^ (2 * n - 1) = _
    rw [hC_pow, hup_pow]
  have h2n_pow : genCritKinkPos n s x ^ (2 * n) =
      genCritKinkPos n s x * genCritKinkPos n s x ^ (2 * n - 1) := by
    rw [← pow_succ', gen_two_mul_sub_one_add_one hn]
  have h4n1_pow : genCritKinkPos n s x ^ (4 * n - 1) =
      genCritKinkPos n s x * (genCritKinkPos n s x ^ (2 * n - 1)) ^ 2 := by
    have hexp : 4 * n - 1 = 1 + 2 * (2 * n - 1) := by omega
    rw [hexp, pow_add, pow_one, pow_mul']
  rw [h2n_pow, h4n1_pow, hϕ_pow]
  dsimp only [d2ϕ, p]
  have h2n1_pos' : (0 : ℝ) < 2 * n + 1 := by positivity
  calc (1 / (2 * n - 1 : ℝ)) * β ^ 2 * genCritKinkPos n s x * (2 - u x) *
        (2 * (1 / (2 * n - 1 : ℝ)) - (1 / (2 * n - 1 : ℝ) + 1) * u x)
      = genCritKinkPos n s x * ((2 * n - 1 : ℝ)⁻¹ ^ 2 * β ^ 2 * (2 - u x) *
          (2 - 2 * n * u x)) := by
        field_simp [h2n1_ne]
        ring
    _ = genCritKinkPos n s x * ((2 * n - 1 : ℝ)⁻¹ ^ 2 *
          ((n : ℝ) * (2 * n - 1 : ℝ) ^ 2 / (2 * (2 * n + 1 : ℝ) ^ 2)) *
          (2 - u x) * (2 - 2 * n * u x)) := by rw [hβ_sq]
    _ = genCritKinkPos n s x * ((n : ℝ) / (2 * n + 1 : ℝ) * u x) ^ 2 -
          genCritKinkPos n s x * ((n : ℝ) / (2 * n + 1 : ℝ) * u x) +
          2 * n / (2 * n + 1 : ℝ) ^ 2 * genCritKinkPos n s x := by
        field_simp [h2n1_ne, h2n1_pos'.ne']
        ring

/-- `genCritKinkPos` solves the full rescaled field equation `(2.7)` at `μ = 2n / (2n + 1)^2`. -/
theorem genCritKinkPos_isSolution {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : s ∈ ({1, -1} : Set ℝ)) :
    ∃ dϕ d2ϕ : ℝ → ℝ,
      IsGenFieldEqSolution n ((2 * n : ℝ) / (2 * n + 1 : ℝ) ^ 2)
        (genCritKinkPos n s) dϕ d2ϕ := by
  obtain ⟨dϕ, d2ϕ, h⟩ := genCritKinkPos_isSmoothSolution hn hs
  exact ⟨dϕ, d2ϕ, (isGenSmoothFieldEqSolution_iff_of_nonneg hn _
    (fun x ↦ (genCritKinkPos_pos hn hs x).le)).mp h⟩

/-- `genCritKinkNeg` solves the full rescaled field equation `(2.7)` at `μ = 2n / (2n + 1)^2`. -/
theorem genCritKinkNeg_isSolution {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : s ∈ ({1, -1} : Set ℝ)) :
    ∃ dϕ d2ϕ : ℝ → ℝ,
      IsGenFieldEqSolution n ((2 * n : ℝ) / (2 * n + 1 : ℝ) ^ 2)
        (genCritKinkNeg n s) dϕ d2ϕ := by
  obtain ⟨dϕ, d2ϕ, h⟩ := genCritKinkPos_isSmoothSolution hn hs
  refine ⟨fun x ↦ -dϕ x, fun x ↦ -d2ϕ x, ?_⟩
  apply (isGenSmoothFieldEqSolution_neg_iff_of_nonpos hn _
    (fun x ↦ (genCritKinkNeg_neg hn hs x).le)).mp
  have hneg_eq : (fun x ↦ -genCritKinkNeg n s x) = genCritKinkPos n s := by
    ext x; rw [genCritKinkNeg_apply, neg_neg]
  have hdϕ_eq : (fun x ↦ -(-dϕ x)) = dϕ := by ext x; ring
  have hd2ϕ_eq : (fun x ↦ -(-d2ϕ x)) = d2ϕ := by ext x; ring
  rw [hneg_eq, hdϕ_eq, hd2ϕ_eq]
  exact h

/-- Asymptotic limits of the positive critical kink (`s = 1`) and antikink (`s = -1`) as
    `x → +∞` and `x → -∞`. -/
theorem genCritKinkPos_tendsto {n : ℕ} (hn : 1 ≤ n) :
    Filter.Tendsto (genCritKinkPos n 1) Filter.atTop
      (nhds (((2 * n : ℝ) / (2 * n + 1 : ℝ)) ^ (1 / (2 * n - 1 : ℝ)))) ∧
    Filter.Tendsto (genCritKinkPos n 1) Filter.atBot (nhds 0) ∧
    Filter.Tendsto (genCritKinkPos n (-1)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (genCritKinkPos n (-1)) Filter.atBot
      (nhds (((2 * n : ℝ) / (2 * n + 1 : ℝ)) ^ (1 / (2 * n - 1 : ℝ)))) := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have h2n1_pos : (0 : ℝ) < 2 * n - 1 := by linarith
  have hβ_pos : 0 < genCritBeta n := genCritBeta_pos hn
  have htop_lin : Filter.Tendsto (fun x : ℝ ↦ genCritBeta n * x) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.const_mul_atTop hβ_pos
  have hbot_lin : Filter.Tendsto (fun x : ℝ ↦ genCritBeta n * x) Filter.atBot Filter.atBot :=
    Filter.tendsto_id.const_mul_atBot hβ_pos
  have ht_top : Filter.Tendsto (fun x : ℝ ↦ Real.tanh (genCritBeta n * x))
      Filter.atTop (nhds 1) := Real.tendsto_tanh_atTop.comp htop_lin
  have ht_bot : Filter.Tendsto (fun x : ℝ ↦ Real.tanh (genCritBeta n * x))
      Filter.atBot (nhds (-1)) := Real.tendsto_tanh_atBot.comp hbot_lin
  have hp_pos : 0 < 1 / (2 * n - 1 : ℝ) := one_div_pos.mpr h2n1_pos
  have hC_nonneg : (0 : ℝ) ≤ (n : ℝ) / (2 * n + 1 : ℝ) := by positivity
  have hlim_eq : ((n : ℝ) / (2 * n + 1 : ℝ)) ^ (1 / (2 * n - 1 : ℝ)) *
      (2 : ℝ) ^ (1 / (2 * n - 1 : ℝ)) =
      ((2 * n : ℝ) / (2 * n + 1 : ℝ)) ^ (1 / (2 * n - 1 : ℝ)) := by
    rw [← Real.mul_rpow hC_nonneg zero_le_two]
    congr 1; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hu : Filter.Tendsto (fun x : ℝ ↦ 1 + (1 : ℝ) * Real.tanh (genCritBeta n * x))
        Filter.atTop (nhds 2) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).mul ht_top)
      rwa [show (1 : ℝ) + 1 * 1 = 2 by norm_num] at h
    have hpow := (hu.rpow_const (Or.inr hp_pos.le)).const_mul
      (((n : ℝ) / (2 * n + 1 : ℝ)) ^ (1 / (2 * n - 1 : ℝ)))
    rw [hlim_eq] at hpow
    exact hpow
  · have hu : Filter.Tendsto (fun x : ℝ ↦ 1 + (1 : ℝ) * Real.tanh (genCritBeta n * x))
        Filter.atBot (nhds 0) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).mul ht_bot)
      rwa [show (1 : ℝ) + 1 * (-1) = 0 by norm_num] at h
    have hpow := (hu.rpow_const (Or.inr hp_pos.le)).const_mul
      (((n : ℝ) / (2 * n + 1 : ℝ)) ^ (1 / (2 * n - 1 : ℝ)))
    rw [Real.zero_rpow hp_pos.ne', mul_zero] at hpow
    exact hpow
  · have hu : Filter.Tendsto (fun x : ℝ ↦ 1 + (-1 : ℝ) * Real.tanh (genCritBeta n * x))
        Filter.atTop (nhds 0) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (-1 : ℝ))).mul ht_top)
      rwa [show (1 : ℝ) + (-1) * 1 = 0 by norm_num] at h
    have hpow := (hu.rpow_const (Or.inr hp_pos.le)).const_mul
      (((n : ℝ) / (2 * n + 1 : ℝ)) ^ (1 / (2 * n - 1 : ℝ)))
    rw [Real.zero_rpow hp_pos.ne', mul_zero] at hpow
    exact hpow
  · have hu : Filter.Tendsto (fun x : ℝ ↦ 1 + (-1 : ℝ) * Real.tanh (genCritBeta n * x))
        Filter.atBot (nhds 2) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (-1 : ℝ))).mul ht_bot)
      rwa [show (1 : ℝ) + (-1) * (-1) = 2 by norm_num] at h
    have hpow := (hu.rpow_const (Or.inr hp_pos.le)).const_mul
      (((n : ℝ) / (2 * n + 1 : ℝ)) ^ (1 / (2 * n - 1 : ℝ)))
    rw [hlim_eq] at hpow
    exact hpow

/-! ### 2. Generalized Pulse Solution I and Kink–Antikink Superposition (Eqs. `(2.13)`–`(2.15)`) -/

/-- Parameter `μ(B) = 8 n B (B + 1) / ((2n + 1)^2 (2B + 1)^2)` of Eq. `(2.14)`. -/
@[expose] def genPulseOneMu (n : ℕ) (B : ℝ) : ℝ :=
  8 * (n : ℝ) * B * (B + 1) / ((2 * n + 1 : ℝ) ^ 2 * (2 * B + 1) ^ 2)

/-- Pointwise evaluation of `genPulseOneMu`. -/
@[simp]
theorem genPulseOneMu_apply (n : ℕ) (B : ℝ) :
    genPulseOneMu n B =
      8 * (n : ℝ) * B * (B + 1) / ((2 * n + 1 : ℝ) ^ 2 * (2 * B + 1) ^ 2) := rfl

/-- Wave number `β(B) = (2n - 1) √(μ(B)) / 2` of Eq. `(2.14)`. -/
@[expose] def genPulseOneBeta (n : ℕ) (B : ℝ) : ℝ :=
  (2 * n - 1 : ℝ) * √(genPulseOneMu n B) / 2

/-- Pointwise evaluation of `genPulseOneBeta`. -/
@[simp]
theorem genPulseOneBeta_apply (n : ℕ) (B : ℝ) :
    genPulseOneBeta n B = (2 * n - 1 : ℝ) * √(genPulseOneMu n B) / 2 := rfl

/-- Amplitude `A(B) = ((2B + 1)(2n + 1) μ(B) / 2)^(1 / (2n - 1))` of Eq. `(2.14)`. -/
@[expose] def genPulseOneAmp (n : ℕ) (B : ℝ) : ℝ :=
  ((2 * B + 1) * (2 * n + 1 : ℝ) * genPulseOneMu n B / 2) ^ (1 / (2 * n - 1 : ℝ))

/-- Pointwise evaluation of `genPulseOneAmp`. -/
@[simp]
theorem genPulseOneAmp_apply (n : ℕ) (B : ℝ) :
    genPulseOneAmp n B =
      ((2 * B + 1) * (2 * n + 1 : ℝ) * genPulseOneMu n B / 2) ^ (1 / (2 * n - 1 : ℝ)) := rfl

/-- Generalized Pulse Solution I of Eq. `(2.13)`. -/
@[expose] def genPulseOne (n : ℕ) (B x : ℝ) : ℝ :=
  genPulseOneAmp n B / (B + Real.cosh (genPulseOneBeta n B * x) ^ 2) ^ (1 / (2 * n - 1 : ℝ))

/-- Pointwise evaluation of `genPulseOne`. -/
@[simp]
theorem genPulseOne_apply (n : ℕ) (B x : ℝ) :
    genPulseOne n B x =
      genPulseOneAmp n B /
        (B + Real.cosh (genPulseOneBeta n B * x) ^ 2) ^ (1 / (2 * n - 1 : ℝ)) := rfl

/-- Subcriticality `0 < μ(B) < 2n / (2n + 1)^2` for all `n ≥ 1` and `B > 0`, Eq. `(2.14)`. -/
theorem genPulseOneMu_bounds {n : ℕ} (hn : 1 ≤ n) {B : ℝ} (hB : 0 < B) :
    0 < genPulseOneMu n B ∧ genPulseOneMu n B < (2 * n : ℝ) / (2 * n + 1 : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h2n1 : (0 : ℝ) < 2 * n + 1 := by positivity
  have h2B1 : (0 : ℝ) < 2 * B + 1 := by positivity
  refine ⟨by unfold genPulseOneMu; positivity, ?_⟩
  simp only [genPulseOneMu]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hlt : 4 * B * (B + 1) < (2 * B + 1) ^ 2 := by nlinarith
  nlinarith [sq_pos_of_pos h2n1]

/-- Positivity of `genPulseOne` for all `n ≥ 1`, `B > 0`, and `x : ℝ`. -/
theorem genPulseOne_pos {n : ℕ} (hn : 1 ≤ n) {B : ℝ} (hB : 0 < B) (x : ℝ) :
    0 < genPulseOne n B x := by
  have hμ := (genPulseOneMu_bounds hn hB).1
  have hA : 0 < genPulseOneAmp n B := Real.rpow_pos_of_pos (by positivity) _
  have hw : 0 < B + Real.cosh (genPulseOneBeta n B * x) ^ 2 := by
    have : 0 < Real.cosh (genPulseOneBeta n B * x) ^ 2 := sq_pos_of_pos (Real.cosh_pos _)
    linarith
  exact div_pos hA (Real.rpow_pos_of_pos hw _)

/-- `genPulseOne` is an exact smooth solution of Eq. `(2.8)` at `μ = genPulseOneMu n B`. -/
theorem genPulseOne_isSmoothSolution {n : ℕ} (hn : 1 ≤ n) {B : ℝ} (hB : 0 < B) :
    ∃ dϕ d2ϕ : ℝ → ℝ,
      IsGenSmoothFieldEqSolution n (genPulseOneMu n B) (genPulseOne n B) dϕ d2ϕ := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h2n1_pos : (0 : ℝ) < 2 * n - 1 := by linarith
  have h2n1_ne : (2 * n - 1 : ℝ) ≠ 0 := h2n1_pos.ne'
  have h2n_plus : (0 : ℝ) < 2 * n + 1 := by positivity
  have h2B1 : (0 : ℝ) < 2 * B + 1 := by positivity
  let p : ℝ := 1 / (2 * n - 1 : ℝ)
  let μ : ℝ := genPulseOneMu n B
  let β : ℝ := genPulseOneBeta n B
  let A : ℝ := genPulseOneAmp n B
  have hμ_pos : 0 < μ := (genPulseOneMu_bounds hn hB).1
  have hβ_sq : β ^ 2 = (2 * n - 1 : ℝ) ^ 2 * μ / 4 := by
    dsimp only [β, genPulseOneBeta]
    rw [div_pow, mul_pow, Real.sq_sqrt hμ_pos.le]
    ring
  have hA_pos : 0 < A := Real.rpow_pos_of_pos (by positivity) _
  have hA_pow : A ^ (2 * n - 1) = (2 * B + 1) * (2 * n + 1 : ℝ) * μ / 2 := by
    have hr : A ^ (2 * n - 1) = A ^ ((2 * n - 1 : ℕ) : ℝ) := (Real.rpow_natCast A _).symm
    rw [hr]
    simp only [A, genPulseOneAmp]
    rw [← Real.rpow_mul (show (0 : ℝ) ≤ (2 * B + 1) * (2 * n + 1 : ℝ) * μ / 2 by positivity),
      Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
      one_div_mul_cancel h2n1_ne, Real.rpow_one]
  let w : ℝ → ℝ := fun x ↦ B + Real.cosh (β * x) ^ 2
  have hw_pos : ∀ x : ℝ, 0 < w x := fun x ↦ by
    have : 0 < Real.cosh (β * x) ^ 2 := sq_pos_of_pos (Real.cosh_pos _)
    dsimp only [w]; linarith
  have hw_deriv : ∀ x : ℝ, HasDerivAt w (2 * β * Real.sinh (β * x) * Real.cosh (β * x)) x := by
    intro x
    have hlin : HasDerivAt (fun y : ℝ ↦ β * y) β x := by
      simpa using (hasDerivAt_id x).const_mul β
    have hc : HasDerivAt (fun y : ℝ ↦ Real.cosh (β * y)) (Real.sinh (β * x) * β) x :=
      (Real.hasDerivAt_cosh (β * x)).comp x hlin
    have hsq : HasDerivAt (fun y : ℝ ↦ Real.cosh (β * y) ^ 2)
        (2 * Real.cosh (β * x) ^ 1 * (Real.sinh (β * x) * β)) x :=
      hc.pow 2
    convert hsq.const_add B using 1
    ring
  have hsc_deriv : ∀ x : ℝ,
      HasDerivAt (fun y : ℝ ↦ Real.sinh (β * y) * Real.cosh (β * y))
        (β * (2 * w x - 2 * B - 1)) x := by
    intro x
    have hlin : HasDerivAt (fun y : ℝ ↦ β * y) β x := by
      simpa using (hasDerivAt_id x).const_mul β
    have hs : HasDerivAt (fun y : ℝ ↦ Real.sinh (β * y)) (Real.cosh (β * x) * β) x :=
      (Real.hasDerivAt_sinh (β * x)).comp x hlin
    have hc : HasDerivAt (fun y : ℝ ↦ Real.cosh (β * y)) (Real.sinh (β * x) * β) x :=
      (Real.hasDerivAt_cosh (β * x)).comp x hlin
    convert hs.mul hc using 1
    have hch : Real.cosh (β * x) ^ 2 - Real.sinh (β * x) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
    dsimp only [w]
    linear_combination β * hch
  have hϕ_eq : ∀ x : ℝ, genPulseOne n B x = A * w x ^ (-p) := by
    intro x
    simp only [genPulseOne, A, w, p, β, Real.rpow_neg (hw_pos x).le, div_eq_mul_inv]
  let dϕ : ℝ → ℝ := fun x ↦
    -2 * p * β * genPulseOne n B x * (Real.sinh (β * x) * Real.cosh (β * x)) * (w x)⁻¹
  let d2ϕ : ℝ → ℝ := fun x ↦
    2 * p * β ^ 2 * genPulseOne n B x * (w x)⁻¹ ^ 2 *
      (2 * p * w x ^ 2 - (2 * p + 1) * (2 * B + 1) * w x + 2 * (p + 1) * B * (B + 1))
  refine ⟨dϕ, d2ϕ, fun x ↦ ?_⟩
  have hwp_deriv : HasDerivAt (fun y : ℝ ↦ w y ^ (-p))
      ((-p) * w x ^ (-p - 1) * (2 * β * Real.sinh (β * x) * Real.cosh (β * x))) x := by
    have h := (hw_deriv x).rpow_const (p := -p) (Or.inl (hw_pos x).ne')
    convert h using 1
    ring
  have hϕ_deriv : HasDerivAt (genPulseOne n B) (dϕ x) x := by
    have h := (hwp_deriv.const_mul A).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hϕ_eq)
    refine h.congr_deriv ?_
    have hwp : w x ^ (-p - 1) = w x ^ (-p) * (w x)⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add (hw_pos x), Real.rpow_neg_one]
    dsimp only [dϕ]
    rw [hϕ_eq x, hwp]
    ring
  have hdϕ_deriv : HasDerivAt dϕ (d2ϕ x) x := by
    have hwinv : HasDerivAt (fun y : ℝ ↦ (w y)⁻¹)
        (-(2 * β * Real.sinh (β * x) * Real.cosh (β * x)) / w x ^ 2) x :=
      (hw_deriv x).inv (hw_pos x).ne'
    have h1 := hϕ_deriv.mul (hsc_deriv x)
    have h2 := h1.mul hwinv
    have h3 := h2.const_mul (-2 * p * β)
    have hdϕ_eq : ∀ y : ℝ,
        dϕ y = -2 * p * β * (((genPulseOne n B *
          (fun y ↦ Real.sinh (β * y) * Real.cosh (β * y))) * (fun y ↦ (w y)⁻¹)) y) := by
      intro y; dsimp only [dϕ, Pi.mul_apply]; ring
    refine (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall hdϕ_eq)).congr_deriv ?_
    have hch : Real.cosh (β * x) ^ 2 - Real.sinh (β * x) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
    have hsc_sq : (Real.sinh (β * x) * Real.cosh (β * x)) ^ 2 =
        w x ^ 2 - (2 * B + 1) * w x + B * (B + 1) := by
      have hc2 : Real.cosh (β * x) ^ 2 = w x - B := by dsimp only [w]; ring
      have hs2 : Real.sinh (β * x) ^ 2 = w x - B - 1 := by linear_combination hc2 - hch
      calc (Real.sinh (β * x) * Real.cosh (β * x)) ^ 2
          = Real.sinh (β * x) ^ 2 * Real.cosh (β * x) ^ 2 := by ring
        _ = (w x - B - 1) * (w x - B) := by rw [hs2, hc2]
        _ = w x ^ 2 - (2 * B + 1) * w x + B * (B + 1) := by ring
    have hsub : 2 * p * w x ^ 2 - (2 * p + 1) * (2 * B + 1) * w x + 2 * (p + 1) * B * (B + 1) =
        2 * (p + 1) * (Real.sinh (β * x) * Real.cosh (β * x)) ^ 2 -
          w x * (2 * w x - 2 * B - 1) := by
      rw [hsc_sq]; ring
    dsimp only [d2ϕ, dϕ, Pi.mul_apply]
    rw [hsub]
    have hw_ne : w x ≠ 0 := (hw_pos x).ne'
    field_simp [hw_ne]
    ring
  refine ⟨hϕ_deriv, hdϕ_deriv, ?_⟩
  have hϕ_pow : genPulseOne n B x ^ (2 * n - 1) = A ^ (2 * n - 1) * (w x)⁻¹ := by
    rw [hϕ_eq x, mul_pow]
    have hwp_pow : (w x ^ (-p)) ^ (2 * n - 1) = (w x)⁻¹ := by
      have hr : (w x ^ (-p)) ^ (2 * n - 1) = (w x ^ (-p)) ^ ((2 * n - 1 : ℕ) : ℝ) :=
        (Real.rpow_natCast _ _).symm
      rw [hr, ← Real.rpow_mul (hw_pos x).le]
      dsimp only [p]
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      have hexp : -(1 / (2 * n - 1 : ℝ)) * (2 * n - 1 : ℝ) = -1 := by field_simp [h2n1_ne]
      rw [hexp, Real.rpow_neg_one]
    rw [hwp_pow]
  have h2n_pow : genPulseOne n B x ^ (2 * n) =
      genPulseOne n B x * genPulseOne n B x ^ (2 * n - 1) := by
    rw [← pow_succ', gen_two_mul_sub_one_add_one hn]
  have h4n1_pow : genPulseOne n B x ^ (4 * n - 1) =
      genPulseOne n B x * (genPulseOne n B x ^ (2 * n - 1)) ^ 2 := by
    have hexp : 4 * n - 1 = 1 + 2 * (2 * n - 1) := by omega
    rw [hexp, pow_add, pow_one, pow_mul']
  rw [h2n_pow, h4n1_pow, hϕ_pow, hA_pow]
  dsimp only [d2ϕ, p]
  have hw_ne : w x ≠ 0 := (hw_pos x).ne'
  have hμ_def : μ = 8 * (n : ℝ) * B * (B + 1) / ((2 * n + 1 : ℝ) ^ 2 * (2 * B + 1) ^ 2) := rfl
  calc 2 * (1 / (2 * n - 1 : ℝ)) * β ^ 2 * genPulseOne n B x * (w x)⁻¹ ^ 2 *
        (2 * (1 / (2 * n - 1 : ℝ)) * w x ^ 2 -
          (2 * (1 / (2 * n - 1 : ℝ)) + 1) * (2 * B + 1) * w x +
          2 * (1 / (2 * n - 1 : ℝ) + 1) * B * (B + 1))
      = genPulseOne n B x * ((2 * n - 1 : ℝ)⁻¹ ^ 2 * β ^ 2 * (w x)⁻¹ ^ 2 *
          (4 * w x ^ 2 - 2 * (2 * n + 1 : ℝ) * (2 * B + 1) * w x +
            8 * (n : ℝ) * B * (B + 1))) := by
        field_simp [h2n1_ne, hw_ne]
        ring
    _ = genPulseOne n B x * ((2 * n - 1 : ℝ)⁻¹ ^ 2 *
          ((2 * n - 1 : ℝ) ^ 2 * μ / 4) * (w x)⁻¹ ^ 2 *
          (4 * w x ^ 2 - 2 * (2 * n + 1 : ℝ) * (2 * B + 1) * w x +
            8 * (n : ℝ) * B * (B + 1))) := by rw [hβ_sq]
    _ = genPulseOne n B x * (((2 * B + 1) * (2 * n + 1 : ℝ) * μ / 2) * (w x)⁻¹) ^ 2 -
          genPulseOne n B x * (((2 * B + 1) * (2 * n + 1 : ℝ) * μ / 2) * (w x)⁻¹) +
          μ * genPulseOne n B x := by
        conv_lhs => rw [hμ_def]
        conv_rhs => rw [hμ_def]
        field_simp [h2n1_ne, hw_ne, h2n_plus.ne', h2B1.ne']
        ring

/-- `genPulseOne` solves the full rescaled field equation `(2.7)` at `μ = genPulseOneMu n B`. -/
theorem genPulseOne_isSolution {n : ℕ} (hn : 1 ≤ n) {B : ℝ} (hB : 0 < B) :
    ∃ dϕ d2ϕ : ℝ → ℝ,
      IsGenFieldEqSolution n (genPulseOneMu n B) (genPulseOne n B) dϕ d2ϕ := by
  obtain ⟨dϕ, d2ϕ, h⟩ := genPulseOne_isSmoothSolution hn hB
  exact ⟨dϕ, d2ϕ, (isGenSmoothFieldEqSolution_iff_of_nonneg hn _
    (fun x ↦ (genPulseOne_pos hn hB x).le)).mp h⟩

private lemma gen_hyperbolic_identity (y Δ : ℝ) :
    Real.tanh (y + Δ) - Real.tanh (y - Δ) =
      Real.sinh (2 * Δ) / (Real.sinh Δ ^ 2 + Real.cosh y ^ 2) := by
  have hcp : Real.cosh (y + Δ) ≠ 0 := (Real.cosh_pos _).ne'
  have hcm : Real.cosh (y - Δ) ≠ 0 := (Real.cosh_pos _).ne'
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, div_sub_div _ _ hcp hcm]
  have hnum : Real.sinh (y + Δ) * Real.cosh (y - Δ) - Real.cosh (y + Δ) * Real.sinh (y - Δ) =
      Real.sinh (2 * Δ) := by
    have hs := Real.sinh_sub (y + Δ) (y - Δ)
    have h2 : (y + Δ) - (y - Δ) = 2 * Δ := by ring
    rw [h2] at hs
    linarith
  have hden : Real.cosh (y + Δ) * Real.cosh (y - Δ) = Real.sinh Δ ^ 2 + Real.cosh y ^ 2 := by
    rw [Real.cosh_add, Real.cosh_sub]
    have h1 : Real.cosh y ^ 2 - Real.sinh y ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq y
    have h2 : Real.cosh Δ ^ 2 - Real.sinh Δ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq Δ
    nlinarith
  rw [hnum, hden]

/-- Exact kink–antikink superposition form of Pulse Solution I when `B = sinh(Δ)^2` (`Δ > 0`),
    with the corrected prefactor `((n * μ) / 2)^(1 / (2 * (2n - 1)))`. -/
theorem genPulseOne_tanh_superposition {n : ℕ} (hn : 1 ≤ n) {Δ : ℝ} (hΔ : 0 < Δ) (x : ℝ) :
    genPulseOne n (Real.sinh Δ ^ 2) x =
      ((n : ℝ) * genPulseOneMu n (Real.sinh Δ ^ 2) / 2) ^ (1 / (2 * (2 * n - 1 : ℝ))) *
        (Real.tanh (genPulseOneBeta n (Real.sinh Δ ^ 2) * x + Δ) -
          Real.tanh (genPulseOneBeta n (Real.sinh Δ ^ 2) * x - Δ)) ^ (1 / (2 * n - 1 : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h2n1_pos : (0 : ℝ) < 2 * n - 1 := by linarith
  have h2n1_ne : (2 * n - 1 : ℝ) ≠ 0 := h2n1_pos.ne'
  have h2n_plus : (0 : ℝ) < 2 * n + 1 := by positivity
  let B : ℝ := Real.sinh Δ ^ 2
  have hB : 0 < B := sq_pos_of_pos (Real.sinh_pos_iff.mpr hΔ)
  let μ : ℝ := genPulseOneMu n B
  let β : ℝ := genPulseOneBeta n B
  let p : ℝ := 1 / (2 * n - 1 : ℝ)
  have hμ_pos : 0 < μ := (genPulseOneMu_bounds hn hB).1
  have hB1 : B + 1 = Real.cosh Δ ^ 2 := by
    have h := Real.cosh_sq_sub_sinh_sq Δ
    dsimp only [B]; linarith
  have h2B1 : 2 * B + 1 = Real.cosh (2 * Δ) := by
    rw [Real.cosh_two_mul]
    have h := Real.cosh_sq_sub_sinh_sq Δ
    dsimp only [B]; linarith
  have h4BB1 : 4 * B * (B + 1) = Real.sinh (2 * Δ) ^ 2 := by
    rw [hB1, Real.sinh_two_mul]
    dsimp only [B]; ring
  have hsh2_pos : 0 < Real.sinh (2 * Δ) := Real.sinh_pos_iff.mpr (by positivity)
  have hch2_pos : 0 < Real.cosh (2 * Δ) := Real.cosh_pos _
  have hpref_sq : ((2 * B + 1) * (2 * n + 1 : ℝ) * μ / 2 / Real.sinh (2 * Δ)) ^ 2 =
      (n : ℝ) * μ / 2 := by
    have hμ_def : μ = 8 * (n : ℝ) * B * (B + 1) / ((2 * n + 1 : ℝ) ^ 2 * (2 * B + 1) ^ 2) := rfl
    rw [hμ_def, div_pow, ← h4BB1]
    field_simp [hB.ne', (show B + 1 ≠ 0 by positivity), h2n_plus.ne',
      (show 2 * B + 1 ≠ 0 by positivity)]
    ring
  have hpref_nonneg : 0 ≤ (2 * B + 1) * (2 * n + 1 : ℝ) * μ / 2 / Real.sinh (2 * Δ) := by
    positivity
  have hpref_eq : (2 * B + 1) * (2 * n + 1 : ℝ) * μ / 2 / Real.sinh (2 * Δ) =
      ((n : ℝ) * μ / 2) ^ (1 / 2 : ℝ) := by
    rw [← hpref_sq, ← Real.rpow_two, ← Real.rpow_mul hpref_nonneg]
    norm_num
  have hpow_pref : ((2 * B + 1) * (2 * n + 1 : ℝ) * μ / 2 / Real.sinh (2 * Δ)) ^ p =
      ((n : ℝ) * μ / 2) ^ (1 / (2 * (2 * n - 1 : ℝ))) := by
    rw [hpref_eq, ← Real.rpow_mul (by positivity)]
    congr 1; dsimp only [p]; field_simp [h2n1_ne]
  have hw_pos : 0 < B + Real.cosh (β * x) ^ 2 := by
    have : 0 < Real.cosh (β * x) ^ 2 := sq_pos_of_pos (Real.cosh_pos _)
    linarith
  simp only [genPulseOne, genPulseOneAmp]
  change ((2 * B + 1) * (2 * n + 1 : ℝ) * μ / 2) ^ p / (B + Real.cosh (β * x) ^ 2) ^ p =
    ((n : ℝ) * μ / 2) ^ (1 / (2 * (2 * n - 1 : ℝ))) *
      (Real.tanh (β * x + Δ) - Real.tanh (β * x - Δ)) ^ p
  rw [gen_hyperbolic_identity, ← Real.div_rpow (by positivity) hw_pos.le]
  dsimp only [B] at hpref_nonneg hw_pos hpow_pref ⊢
  have h1 : (2 * Real.sinh Δ ^ 2 + 1) * (2 * ↑n + 1) * μ / 2 /
      (Real.sinh Δ ^ 2 + Real.cosh (β * x) ^ 2) =
      ((2 * Real.sinh Δ ^ 2 + 1) * (2 * ↑n + 1) * μ / 2 / Real.sinh (2 * Δ)) *
        (Real.sinh (2 * Δ) / (Real.sinh Δ ^ 2 + Real.cosh (β * x) ^ 2)) := by
    field_simp [hsh2_pos.ne', hw_pos.ne']
  rw [h1, Real.mul_rpow hpref_nonneg (div_nonneg hsh2_pos.le hw_pos.le), hpow_pref]

/-- Counterexample at `n = 2, B = 1, x = 0` disproving the printed Eq. `(2.15)` prefactor
    `(n * μ) / 2 ^ (1 / (2 * n - 1 : ℝ))` when `B = Real.sinh Δ ^ 2`. -/
theorem genPulseOne_eq_two_fifteen_counterexample :
    ∃ Δ : ℝ, 0 < Δ ∧ Real.sinh Δ ^ 2 = 1 ∧
      genPulseOne 2 1 0 ≠
        ((2 : ℝ) * genPulseOneMu 2 1 / (2 : ℝ) ^ (1 / (2 * (2 : ℕ) - 1 : ℝ))) *
          (Real.tanh (genPulseOneBeta 2 1 * 0 + Δ) -
            Real.tanh (genPulseOneBeta 2 1 * 0 - Δ)) ^ (1 / (2 * (2 : ℕ) - 1 : ℝ)) := by
  let Δ : ℝ := Real.log (1 + √2)
  have hs2_pos : 0 < √2 := Real.sqrt_pos.mpr zero_lt_two
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h1s2_pos : 0 < 1 + √2 := by positivity
  have hexp : Real.exp Δ = 1 + √2 := Real.exp_log h1s2_pos
  have hexp_neg : Real.exp (-Δ) = √2 - 1 := by
    rw [Real.exp_neg, hexp]
    exact inv_eq_of_mul_eq_one_right (by linear_combination hs2)
  have hΔ : 0 < Δ := Real.log_pos (by linarith)
  have hsh : Real.sinh Δ = 1 := by
    rw [Real.sinh_eq, hexp, hexp_neg]; ring
  have hch : Real.cosh Δ = √2 := by
    rw [Real.cosh_eq, hexp, hexp_neg]; ring
  have hB : Real.sinh Δ ^ 2 = 1 := by rw [hsh]; norm_num
  refine ⟨Δ, hΔ, hB, ?_⟩
  have hsup := genPulseOne_tanh_superposition (by decide : 1 ≤ 2) hΔ 0
  rw [hB] at hsup
  rw [hsup]
  intro heq
  have hμ : genPulseOneMu 2 1 = 32 / 225 := by norm_num [genPulseOneMu]
  have hdiff : Real.tanh (genPulseOneBeta 2 1 * 0 + Δ) -
      Real.tanh (genPulseOneBeta 2 1 * 0 - Δ) = √2 := by
    simp only [mul_zero, zero_add, zero_sub, Real.tanh_eq_sinh_div_cosh, Real.sinh_neg,
      Real.cosh_neg, hsh, hch]
    field_simp [hs2_pos.ne']
    linarith
  rw [hμ, hdiff] at heq
  have hpos_rhs : 0 < √2 ^ (1 / (2 * (2 : ℕ) - 1 : ℝ)) := Real.rpow_pos_of_pos hs2_pos _
  have hcancel :
      ((2 : ℝ) * (32 / 225) / 2) ^ (1 / (2 * (2 * (2 : ℕ) - 1 : ℝ))) =
        (2 : ℝ) * (32 / 225) / (2 : ℝ) ^ (1 / (2 * (2 : ℕ) - 1 : ℝ)) :=
    mul_right_cancel₀ hpos_rhs.ne' heq
  norm_num at hcancel
  have hpow6 := congrArg (· ^ 6) hcancel
  rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by norm_num), div_pow,
    ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 3 : ℝ)) 6, ← Real.rpow_mul zero_le_two] at hpow6
  norm_num at hpow6

/-! ### 3. Non-Existence of Pulse Solution II for `n ≥ 2` (Eqs. `(2.16)`–`(2.26)`) -/

/-- Pulse Solution II ansatz of Eq. `(2.16)`. -/
@[expose] def genPulseTwoAnsatz (n : ℕ) (B D β A x : ℝ) : ℝ :=
  ((D * Real.cosh (β * x) ^ 2 + D * B - A) / (B + Real.cosh (β * x) ^ 2)) ^
    (1 / (2 * n - 1 : ℝ))

/-- Pointwise evaluation of `genPulseTwoAnsatz`. -/
@[simp]
theorem genPulseTwoAnsatz_apply (n : ℕ) (B D β A x : ℝ) :
    genPulseTwoAnsatz n B D β A x =
      ((D * Real.cosh (β * x) ^ 2 + D * B - A) / (B + Real.cosh (β * x) ^ 2)) ^
        (1 / (2 * n - 1 : ℝ)) := rfl

/-- Bracketed cubic polynomial in `cosh(β x)^2` from Eq. `(2.17)` (`asphi8.tex`, lines
658–661). -/
@[expose] def genPulseTwoEq217Poly (n : ℕ) (B D β A x : ℝ) : ℝ :=
  let c := Real.cosh (β * x) ^ 2;
  -2 * D * (2 * n - 1 : ℝ) * c ^ 3 + (3 * (2 * n - 1 : ℝ) * D + 2 * A) * c ^ 2 +
    (2 * (2 * n - 1 : ℝ) * D * B * (1 + B) - 2 * (2 * n - 1 : ℝ) * A * B -
      (2 * n + 1 : ℝ) * A) * c -
    (2 * n - 1 : ℝ) * B * (B * D - A)

/-- Printed right-hand side of Eq. `(2.17)` (`asphi8.tex`, lines 657–662), missing the prefactor
`A * f(x) ^ (1 / (2n - 1) - 2) * (B + cosh(β x) ^ 2) ^ (-4)`. -/
@[expose] def genPulseTwoEq217PrintedRHS (n : ℕ) (B D β A x : ℝ) : ℝ :=
  (2 * β ^ 2 / (2 * n - 1 : ℝ) ^ 2) * genPulseTwoEq217Poly n B D β A x

/-- Exact first and second derivatives of `genPulseTwoAnsatz` (repairing Eq. `(2.17)` of
`asphi8.tex`, lines 657–662). -/
theorem hasDerivAt_genPulseTwoAnsatz_second {n : ℕ} (hn : 1 ≤ n)
    {B D β A : ℝ} (hB : 0 < B) (hD : 0 < D) (hpos_top : 0 < D * (B + 1) - A) :
    let p : ℝ := 1 / (2 * n - 1 : ℝ)
    let w : ℝ → ℝ := fun x ↦ B + Real.cosh (β * x) ^ 2
    let f : ℝ → ℝ := fun x ↦ (D * w x - A) / w x
    let g1 : ℝ → ℝ := fun x ↦
      2 * p * A * β * f x ^ (p - 1) * (Real.sinh (β * x) * Real.cosh (β * x)) * (w x)⁻¹ ^ 2
    let g2 : ℝ → ℝ := fun x ↦
      (2 * A * β ^ 2 / (2 * n - 1 : ℝ) ^ 2) * f x ^ (p - 2) * (w x)⁻¹ ^ 4 *
        genPulseTwoEq217Poly n B D β A x
    (∀ x : ℝ, HasDerivAt (genPulseTwoAnsatz n B D β A) (g1 x) x) ∧
      (∀ x : ℝ, HasDerivAt g1 (g2 x) x) := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have h2n1_pos : (0 : ℝ) < 2 * n - 1 := by linarith
  have h2n1_ne : (2 * n - 1 : ℝ) ≠ 0 := h2n1_pos.ne'
  let p : ℝ := 1 / (2 * n - 1 : ℝ)
  let w : ℝ → ℝ := fun x ↦ B + Real.cosh (β * x) ^ 2
  let f : ℝ → ℝ := fun x ↦ (D * w x - A) / w x
  have hw_pos : ∀ x : ℝ, 0 < w x := fun x ↦ by
    have : 0 < Real.cosh (β * x) ^ 2 := sq_pos_of_pos (Real.cosh_pos _)
    dsimp only [w]; linarith
  have hf_pos : ∀ x : ℝ, 0 < f x := fun x ↦ by
    apply div_pos _ (hw_pos x)
    have hch1 : 1 ≤ Real.cosh (β * x) ^ 2 := by
      have : 1 ≤ Real.cosh (β * x) := Real.one_le_cosh _
      nlinarith
    dsimp only [w]
    nlinarith
  have hϕ_eq : ∀ x : ℝ, genPulseTwoAnsatz n B D β A x = f x ^ p := fun x ↦ by
    simp only [genPulseTwoAnsatz, f, w, p]
    congr 1; ring
  have hw_deriv : ∀ x : ℝ, HasDerivAt w (2 * β * Real.sinh (β * x) * Real.cosh (β * x)) x := by
    intro x
    have hlin : HasDerivAt (fun y : ℝ ↦ β * y) β x := by
      simpa using (hasDerivAt_id x).const_mul β
    have hc : HasDerivAt (fun y : ℝ ↦ Real.cosh (β * y)) (Real.sinh (β * x) * β) x :=
      (Real.hasDerivAt_cosh (β * x)).comp x hlin
    convert (hc.pow 2).const_add B using 1
    ring
  have hf_deriv : ∀ x : ℝ,
      HasDerivAt f (2 * A * β * Real.sinh (β * x) * Real.cosh (β * x) / w x ^ 2) x := by
    intro x
    have hfeq : f = fun y : ℝ ↦ D - A * (w y)⁻¹ := by
      ext y; dsimp only [f]; field_simp [(hw_pos y).ne']
    rw [hfeq]
    have hwinv := ((hw_deriv x).inv (hw_pos x).ne').const_mul A
    convert hwinv.const_sub D using 1
    ring
  have hsc_deriv : ∀ x : ℝ,
      HasDerivAt (fun y : ℝ ↦ Real.sinh (β * y) * Real.cosh (β * y))
        (β * (2 * w x - 2 * B - 1)) x := by
    intro x
    have hlin : HasDerivAt (fun y : ℝ ↦ β * y) β x := by
      simpa using (hasDerivAt_id x).const_mul β
    have hs : HasDerivAt (fun y : ℝ ↦ Real.sinh (β * y)) (Real.cosh (β * x) * β) x :=
      (Real.hasDerivAt_sinh (β * x)).comp x hlin
    have hc : HasDerivAt (fun y : ℝ ↦ Real.cosh (β * y)) (Real.sinh (β * x) * β) x :=
      (Real.hasDerivAt_cosh (β * x)).comp x hlin
    convert hs.mul hc using 1
    have hch : Real.cosh (β * x) ^ 2 - Real.sinh (β * x) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
    dsimp only [w]
    linear_combination β * hch
  let g1 : ℝ → ℝ := fun x ↦
    2 * p * A * β * f x ^ (p - 1) * (Real.sinh (β * x) * Real.cosh (β * x)) * (w x)⁻¹ ^ 2
  let Q : ℝ → ℝ := fun u ↦
    -2 * D * u ^ 3 + (3 * D * (2 * B + 1) + 2 * p * A) * u ^ 2 -
      (4 * D * B * (B + 1) + (2 * p + 1) * A * (2 * B + 1)) * u +
      2 * (p + 1) * A * B * (B + 1)
  have hQ_eq : ∀ x : ℝ, (2 * n - 1 : ℝ) * Q (w x) = genPulseTwoEq217Poly n B D β A x := by
    intro x
    dsimp only [Q, genPulseTwoEq217Poly, w, p]
    field_simp [h2n1_ne]
    ring
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · have hfp := (hf_deriv x).rpow_const (p := p) (Or.inl (hf_pos x).ne')
    refine (hfp.congr_of_eventuallyEq (Filter.Eventually.of_forall hϕ_eq)).congr_deriv ?_
    dsimp only [g1]
    rw [div_eq_mul_inv, inv_pow]
    ring
  · have hfp1 : HasDerivAt (fun y : ℝ ↦ f y ^ (p - 1))
        ((p - 1) * f x ^ (p - 2) *
          (2 * A * β * Real.sinh (β * x) * Real.cosh (β * x) / w x ^ 2)) x := by
      refine ((hf_deriv x).rpow_const (p := p - 1) (Or.inl (hf_pos x).ne')).congr_deriv ?_
      rw [show p - 1 - 1 = p - 2 by ring]
      ring
    have hwinv2 : HasDerivAt (fun y : ℝ ↦ (w y)⁻¹ ^ 2)
        (2 * (w x)⁻¹ ^ 1 * (-(2 * β * Real.sinh (β * x) * Real.cosh (β * x)) / w x ^ 2)) x :=
      ((hw_deriv x).inv (hw_pos x).ne').pow 2
    have hprod := ((hfp1.mul (hsc_deriv x)).mul hwinv2).const_mul (2 * p * A * β)
    have hg1_eq : ∀ y : ℝ,
        g1 y = 2 * p * A * β * (((fun y ↦ f y ^ (p - 1)) *
          (fun y ↦ Real.sinh (β * y) * Real.cosh (β * y))) * (fun y ↦ (w y)⁻¹ ^ 2)) y := by
      intro y; dsimp only [g1, Pi.mul_apply]; ring
    refine (hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall hg1_eq)).congr_deriv ?_
    have hfp_rel : f x ^ (p - 1) = f x ^ (p - 2) * ((D * w x - A) / w x) := by
      change f x ^ (p - 1) = f x ^ (p - 2) * f x
      calc f x ^ (p - 1) = f x ^ ((p - 2) + 1) := by congr 1; ring
        _ = f x ^ (p - 2) * f x ^ (1 : ℝ) := Real.rpow_add (hf_pos x) _ _
        _ = f x ^ (p - 2) * f x := by rw [Real.rpow_one]
    have hch : Real.cosh (β * x) ^ 2 - Real.sinh (β * x) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
    have hsc_sq : (Real.sinh (β * x) * Real.cosh (β * x)) ^ 2 =
        w x ^ 2 - (2 * B + 1) * w x + B * (B + 1) := by
      have hc2 : Real.cosh (β * x) ^ 2 = w x - B := by dsimp only [w]; ring
      have hs2 : Real.sinh (β * x) ^ 2 = w x - B - 1 := by linear_combination hc2 - hch
      calc (Real.sinh (β * x) * Real.cosh (β * x)) ^ 2
          = Real.sinh (β * x) ^ 2 * Real.cosh (β * x) ^ 2 := by ring
        _ = (w x - B - 1) * (w x - B) := by rw [hs2, hc2]
        _ = w x ^ 2 - (2 * B + 1) * w x + B * (B + 1) := by ring
    have hsub : Q (w x) =
        2 * (p - 1) * A * (Real.sinh (β * x) * Real.cosh (β * x)) ^ 2 +
          (D * w x - A) * w x * (2 * w x - 2 * B - 1) -
          4 * (D * w x - A) * (Real.sinh (β * x) * Real.cosh (β * x)) ^ 2 := by
      rw [hsc_sq]; dsimp only [Q]; ring
    change _ = (2 * A * β ^ 2 / (2 * n - 1 : ℝ) ^ 2) * f x ^ (p - 2) * (w x)⁻¹ ^ 4 *
      genPulseTwoEq217Poly n B D β A x
    dsimp only [Pi.mul_apply]
    rw [hfp_rel, ← hQ_eq x, hsub]
    generalize f x ^ (p - 2) = fp2
    have hw_ne : w x ≠ 0 := (hw_pos x).ne'
    dsimp only [p]
    field_simp [hw_ne, h2n1_ne]
    ring

/-- Concrete counterexample at `n = 1, B = 1, D = 1, β = 1, A = 1, x = 0` refuting Eq. `(2.17)`
(`asphi8.tex`, lines 657–662): the true second derivative at `x = 0` is `1 / 2`, whereas the
printed right-hand side evaluates to `4`. -/
theorem genPulseTwoAnsatz_eq_two_seventeen_counterexample :
    (0 < (1 : ℝ) ∧ 0 < (1 : ℝ) ∧ 0 < (1 : ℝ) * (1 + 1) - 1) ∧
      deriv (deriv (genPulseTwoAnsatz 1 1 1 1 1)) 0 = 1 / 2 ∧
      genPulseTwoEq217PrintedRHS 1 1 1 1 1 0 = 4 ∧
      deriv (deriv (genPulseTwoAnsatz 1 1 1 1 1)) 0 ≠
        genPulseTwoEq217PrintedRHS 1 1 1 1 1 0 := by
  obtain ⟨hg1, hg2⟩ := hasDerivAt_genPulseTwoAnsatz_second (by decide : 1 ≤ 1)
    (B := 1) (D := 1) (β := 1) (A := 1) one_pos one_pos (by norm_num)
  have hd2_val : deriv (deriv (genPulseTwoAnsatz 1 1 1 1 1)) 0 = 1 / 2 := by
    have hg2_0 :=
      (hg2 0).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ (hg1 x).deriv)
    rw [hg2_0.deriv]
    dsimp only [genPulseTwoEq217Poly]
    simp only [mul_zero, Real.cosh_zero, one_pow]
    have hbase : ((1 : ℝ) * (1 + 1) - 1) / (1 + 1) = 1 / 2 := by norm_num
    have hexp : (1 / (2 * (1 : ℕ) - 1 : ℝ) - 2 : ℝ) = -1 := by norm_num
    rw [hbase, hexp, Real.rpow_neg_one]
    norm_num
  have hrhs_val : genPulseTwoEq217PrintedRHS 1 1 1 1 1 0 = 4 := by
    dsimp only [genPulseTwoEq217PrintedRHS, genPulseTwoEq217Poly]
    simp only [mul_zero, Real.cosh_zero]
    norm_num
  refine ⟨by norm_num, hd2_val, hrhs_val, ?_⟩
  rw [hd2_val, hrhs_val]
  norm_num

private lemma gen_poly4_coeffs_zero {c₄ c₃ c₂ c₁ c₀ : ℝ} (B_dummy : ℝ)
    (h : ∀ i : Fin 5,
      let w : Fin 5 → ℝ := fun k ↦ B_dummy + Real.cosh (k : ℝ) ^ 2
      c₄ * w i ^ 4 + c₃ * w i ^ 3 + c₂ * w i ^ 2 + c₁ * w i + c₀ = 0) :
    c₄ = 0 ∧ c₃ = 0 ∧ c₂ = 0 ∧ c₁ = 0 ∧ c₀ = 0 := by
  let w : Fin 5 → ℝ := fun k ↦ B_dummy + Real.cosh (k : ℝ) ^ 2
  have hcosh_lt : ∀ {a b : ℝ}, 0 ≤ a → a < b → Real.cosh a < Real.cosh b := by
    intro a b ha hab
    have h1 : Real.exp a < Real.exp b := Real.exp_lt_exp.mpr hab
    have h2 : Real.exp (-b) < Real.exp (-a) := Real.exp_lt_exp.mpr (by linarith)
    have hprod : (Real.exp b - Real.exp a) * (1 - Real.exp (-(a + b))) > 0 := by
      have hpos1 : 0 < Real.exp b - Real.exp a := sub_pos.mpr h1
      have hpos2 : 0 < 1 - Real.exp (-(a + b)) := by
        have : Real.exp (-(a + b)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        linarith
      exact mul_pos hpos1 hpos2
    rw [Real.cosh_eq, Real.cosh_eq]
    have hexp_id : Real.exp (-a) - Real.exp (-b) =
        (Real.exp b - Real.exp a) * Real.exp (-(a + b)) := by
      rw [sub_mul, ← Real.exp_add, ← Real.exp_add]
      congr 2 <;> ring
    linarith
  have hw_lt : ∀ {i j : Fin 5}, i < j → w i < w j := by
    intro i j hij
    dsimp only [w]
    have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
    have hc_lt : Real.cosh (i : ℝ) < Real.cosh (j : ℝ) := hcosh_lt (Nat.cast_nonneg _) hij'
    have hc_pos : 0 < Real.cosh (i : ℝ) := Real.cosh_pos _
    nlinarith
  have hw_ne : ∀ {i j : Fin 5}, i ≠ j → w i ≠ w j := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact (hw_lt hlt).ne
    · exact (hw_lt hgt).ne'
  let P1 : ℝ → ℝ → ℝ := fun a b ↦
    c₄ * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) +
      c₃ * (a ^ 2 + a * b + b ^ 2) + c₂ * (a + b) + c₁
  have hP1 : ∀ {i j : Fin 5}, i ≠ j → P1 (w i) (w j) = 0 := by
    intro i j hij
    have hi := h i; have hj := h j
    dsimp only [w] at hi hj
    have hdiff : (w i - w j) * P1 (w i) (w j) = 0 := by
      dsimp only [P1, w]
      linear_combination hi - hj
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr (hw_ne hij))
  let P2 : ℝ → ℝ → ℝ → ℝ := fun a b c ↦
    c₄ * (a ^ 2 + a * b + b ^ 2 + a * c + b * c + c ^ 2) + c₃ * (a + b + c) + c₂
  have hP2 : ∀ {i j k : Fin 5}, i ≠ j → j ≠ k → i ≠ k → P2 (w i) (w j) (w k) = 0 := by
    intro i j k hij hjk hik
    have hdiff : (w i - w k) * P2 (w i) (w j) (w k) = 0 := by
      have h1 := hP1 hij; have h2 := hP1 hjk
      dsimp only [P2, P1] at h1 h2 ⊢
      linear_combination h1 - h2
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr (hw_ne hik))
  let P3 : ℝ → ℝ → ℝ → ℝ → ℝ := fun a b c d ↦
    c₄ * (a + b + c + d) + c₃
  have hP3 : ∀ {i j k l : Fin 5},
      i ≠ j → j ≠ k → i ≠ k → k ≠ l → j ≠ l → i ≠ l → P3 (w i) (w j) (w k) (w l) = 0 := by
    intro i j k l hij hjk hik hkl hjl hil
    have hdiff : (w i - w l) * P3 (w i) (w j) (w k) (w l) = 0 := by
      have h1 := hP2 hij hjk hik; have h2 := hP2 hjk hkl hjl
      dsimp only [P3, P2] at h1 h2 ⊢
      linear_combination h1 - h2
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr (hw_ne hil))
  have hc4 : c₄ = 0 := by
    have hdiff : (w 0 - w 4) * c₄ = 0 := by
      have h1 := @hP3 0 1 2 3 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
      have h2 := @hP3 1 2 3 4 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
      dsimp only [P3] at h1 h2
      linear_combination h1 - h2
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr (hw_ne (by decide)))
  have hc3 : c₃ = 0 := by
    have h1 := @hP3 0 1 2 3 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    dsimp only [P3] at h1; rw [hc4] at h1; linarith
  have hc2 : c₂ = 0 := by
    have h1 := @hP2 0 1 2 (by decide) (by decide) (by decide)
    dsimp only [P2] at h1; rw [hc4, hc3] at h1; linarith
  have hc1 : c₁ = 0 := by
    have h1 := @hP1 0 1 (by decide)
    dsimp only [P1] at h1; rw [hc4, hc3, hc2] at h1; linarith
  have hc0 : c₀ = 0 := by
    have h0 := h 0
    dsimp only [w] at h0; rw [hc4, hc3, hc2, hc1] at h0; linarith
  exact ⟨hc4, hc3, hc2, hc1, hc0⟩

/-- Non-existence of Pulse Solution II (Eq. `(2.16)`) for every `n ≥ 2` and any non-degenerate
    parameters `B > 0`, `D > 0`, `β ≠ 0`, `A ≠ 0` with `D(B + 1) - A > 0`. -/
theorem genPulseTwoAnsatz_not_solution {n : ℕ} (hn : 2 ≤ n)
    {B D β A μ : ℝ} (hB : 0 < B) (hD : 0 < D) (hβ : β ≠ 0) (hA : A ≠ 0)
    (hpos_top : 0 < D * (B + 1) - A) (dϕ d2ϕ : ℝ → ℝ) :
    ¬ IsGenSmoothFieldEqSolution n μ (genPulseTwoAnsatz n B D β A) dϕ d2ϕ := by
  intro hsol
  have hn1 : 1 ≤ n := by omega
  have hn_ge2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have h2n1_pos : (0 : ℝ) < 2 * n - 1 := by linarith
  have h2n1_ne : (2 * n - 1 : ℝ) ≠ 0 := h2n1_pos.ne'
  let p : ℝ := 1 / (2 * n - 1 : ℝ)
  let w : ℝ → ℝ := fun x ↦ B + Real.cosh (β * x) ^ 2
  let f : ℝ → ℝ := fun x ↦ (D * w x - A) / w x
  have hw_pos : ∀ x : ℝ, 0 < w x := fun x ↦ by
    have : 0 < Real.cosh (β * x) ^ 2 := sq_pos_of_pos (Real.cosh_pos _)
    dsimp only [w]; linarith
  have hf_pos : ∀ x : ℝ, 0 < f x := fun x ↦ by
    apply div_pos _ (hw_pos x)
    have hch1 : 1 ≤ Real.cosh (β * x) ^ 2 := by
      have : 1 ≤ Real.cosh (β * x) := Real.one_le_cosh _
      nlinarith
    dsimp only [w]
    nlinarith
  have hϕ_eq : ∀ x : ℝ, genPulseTwoAnsatz n B D β A x = f x ^ p := fun x ↦ by
    simp only [genPulseTwoAnsatz, f, w, p]
    congr 1; ring
  let g1 : ℝ → ℝ := fun x ↦
    2 * p * A * β * f x ^ (p - 1) * (Real.sinh (β * x) * Real.cosh (β * x)) * (w x)⁻¹ ^ 2
  let Q : ℝ → ℝ := fun u ↦
    -2 * D * u ^ 3 + (3 * D * (2 * B + 1) + 2 * p * A) * u ^ 2 -
      (4 * D * B * (B + 1) + (2 * p + 1) * A * (2 * B + 1)) * u +
      2 * (p + 1) * A * B * (B + 1)
  let g2 : ℝ → ℝ := fun x ↦
    2 * p * A * β ^ 2 * f x ^ (p - 2) * (w x)⁻¹ ^ 4 * Q (w x)
  obtain ⟨hg1, hg2_poly⟩ :=
    hasDerivAt_genPulseTwoAnsatz_second hn1 (β := β) hB hD hpos_top
  have hg2 : ∀ x : ℝ, HasDerivAt g1 (g2 x) x := by
    intro x
    have hpoly_eq : (2 * A * β ^ 2 / (2 * n - 1 : ℝ) ^ 2) * f x ^ (p - 2) * (w x)⁻¹ ^ 4 *
        genPulseTwoEq217Poly n B D β A x = g2 x := by
      dsimp only [g2, Q, genPulseTwoEq217Poly, f, w, p]
      field_simp [h2n1_ne]
      ring
    exact ((hg2_poly x).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ rfl)).congr_deriv (by dsimp only; exact hpoly_eq)
  have hpoly_x : ∀ x : ℝ,
      2 * p * A * β ^ 2 * Q (w x) -
        ((D * w x - A) ^ 4 - (D * w x - A) ^ 3 * w x + μ * (D * w x - A) ^ 2 * w x ^ 2) = 0 := by
    intro x
    obtain ⟨hd1, hd2, heq⟩ := hsol x
    have hdϕ_eq : dϕ = g1 := funext fun y ↦ (hsol y).1.unique (hg1 y)
    have hd2ϕ_eq : d2ϕ x = g2 x := by
      rw [hdϕ_eq] at hd2
      exact hd2.unique (hg2 x)
    rw [hd2ϕ_eq, hϕ_eq x] at heq
    have hfp2n : (f x ^ p) ^ (2 * n) = f x ^ (p - 2) * f x ^ 3 := by
      have hr : (f x ^ p) ^ (2 * n) = (f x ^ p) ^ ((2 * n : ℕ) : ℝ) :=
        (Real.rpow_natCast _ _).symm
      have hr3 : f x ^ 3 = f x ^ (3 : ℝ) := (Real.rpow_natCast _ 3).symm
      rw [hr, hr3, ← Real.rpow_mul (hf_pos x).le, ← Real.rpow_add (hf_pos x)]
      congr 1; dsimp only [p]
      rw [Nat.cast_mul, Nat.cast_ofNat]
      field_simp [h2n1_ne]; ring
    have hfp4n1 : (f x ^ p) ^ (4 * n - 1) = f x ^ (p - 2) * f x ^ 4 := by
      have hr : (f x ^ p) ^ (4 * n - 1) = (f x ^ p) ^ ((4 * n - 1 : ℕ) : ℝ) :=
        (Real.rpow_natCast _ _).symm
      have hr4 : f x ^ 4 = f x ^ (4 : ℝ) := (Real.rpow_natCast _ 4).symm
      rw [hr, hr4, ← Real.rpow_mul (hf_pos x).le, ← Real.rpow_add (hf_pos x)]
      congr 1; dsimp only [p]
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      field_simp [h2n1_ne]; ring
    have hfp1 : f x ^ p = f x ^ (p - 2) * f x ^ 2 := by
      have hr2 : f x ^ 2 = f x ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
      rw [hr2, ← Real.rpow_add (hf_pos x)]
      congr 1; ring
    rw [hfp2n, hfp4n1, hfp1] at heq
    dsimp only [g2] at heq
    have hfp2_ne : f x ^ (p - 2) ≠ 0 := (Real.rpow_pos_of_pos (hf_pos x) _).ne'
    have hw_ne : w x ≠ 0 := (hw_pos x).ne'
    have heq' : 2 * p * A * β ^ 2 * (w x)⁻¹ ^ 4 * Q (w x) =
        f x ^ 4 - f x ^ 3 + μ * f x ^ 2 := by
      apply mul_left_cancel₀ hfp2_ne
      linarith
    have heq'' := congrArg (· * w x ^ 4) heq'
    dsimp only [f] at heq''
    field_simp [hw_ne] at heq''
    linarith
  have hfive : ∀ i : Fin 5,
      let u : Fin 5 → ℝ := fun k ↦ B + Real.cosh (k : ℝ) ^ 2
      (-D ^ 4 + D ^ 3 - μ * D ^ 2) * u i ^ 4 +
        (2 * p * A * β ^ 2 * (-2 * D) + 4 * D ^ 3 * A - 3 * D ^ 2 * A +
          2 * μ * D * A) * u i ^ 3 +
        (2 * p * A * β ^ 2 * (3 * D * (2 * B + 1) + 2 * p * A) - 6 * D ^ 2 * A ^ 2 +
          3 * D * A ^ 2 - μ * A ^ 2) * u i ^ 2 +
        (2 * p * A * β ^ 2 * (-(4 * D * B * (B + 1) + (2 * p + 1) * A * (2 * B + 1))) +
          4 * D * A ^ 3 - A ^ 3) * u i +
        (2 * p * A * β ^ 2 * (2 * (p + 1) * A * B * (B + 1)) - A ^ 4) = 0 := by
    intro i u
    have hx := hpoly_x ((i : ℝ) / β)
    have hβx : β * ((i : ℝ) / β) = (i : ℝ) := mul_div_cancel₀ _ hβ
    have hwx : w ((i : ℝ) / β) = B + Real.cosh (i : ℝ) ^ 2 := by
      dsimp only [w]; rw [hβx]
    rw [hwx] at hx
    dsimp only [Q, u] at hx ⊢
    linear_combination hx
  obtain ⟨hc4, hc3, hc2, hc1, hc0⟩ := gen_poly4_coeffs_zero B hfive
  have hμ_eq : μ = D - D ^ 2 := by
    have hD2 : D ^ 2 ≠ 0 := by positivity
    apply mul_left_cancel₀ hD2
    linarith
  let K : ℝ := 2 * p * β ^ 2
  have hK_pos : 0 < K := by
    dsimp only [K, p]
    have : 0 < β ^ 2 := sq_pos_of_ne_zero hβ
    positivity
  have hK_eq : 2 * K = D * (2 * D - 1) := by
    have hDA : D * A ≠ 0 := mul_ne_zero hD.ne' hA
    apply mul_left_cancel₀ hDA
    dsimp only [K]
    linear_combination -hc3 + 2 * D * A * hμ_eq
  have h2D1_pos : 0 < 2 * D - 1 := by
    have : 0 < D * (2 * D - 1) := by linarith
    exact pos_of_mul_pos_right this hD.le
  let y : ℝ := A / D
  have hy_ne : y ≠ 0 := div_ne_zero hA hD.ne'
  have hA_eq : A = D * y := (mul_div_cancel₀ A hD.ne').symm
  have hy_sq : D * y ^ 2 = (p + 1) * (2 * D - 1) * B * (B + 1) := by
    have hD2y2 : D ^ 2 * y ^ 2 ≠ 0 :=
      mul_ne_zero (sq_pos_of_pos hD).ne' (sq_pos_of_ne_zero hy_ne).ne'
    have hc0' : 2 * (p + 1) * K * B * (B + 1) = D ^ 2 * y ^ 2 := by
      apply mul_left_cancel₀ hD2y2
      dsimp only [K]
      rw [hA_eq] at hc0
      linear_combination hc0
    apply mul_left_cancel₀ hD.ne'
    linear_combination -hc0' + (p + 1) * B * (B + 1) * hK_eq
  have hlin1 : 3 * (2 * D - 1) * (2 * B + 1) =
      2 * ((5 - 2 * p) * D - (2 - p)) * y := by
    have hD2 : D ^ 2 ≠ 0 := (sq_pos_of_pos hD).ne'
    apply mul_left_cancel₀ hD2
    have hc2' : K * (3 * (2 * B + 1) + 2 * p * y) = D * y * (5 * D - 2) := by
      apply mul_left_cancel₀ (mul_ne_zero hD2 hy_ne)
      dsimp only [K]
      rw [hA_eq] at hc2
      linear_combination hc2 + D ^ 2 * y ^ 2 * hμ_eq
    linear_combination 2 * D * hc2' - D * (3 * (2 * B + 1) + 2 * p * y) * hK_eq
  have hlin2 : D * (2 * p + 1) * (2 * B + 1) * y =
      2 * B * (B + 1) * ((4 * p + 2) * D - (p + 1)) := by
    have h2D1_ne : 2 * D - 1 ≠ 0 := h2D1_pos.ne'
    apply mul_left_cancel₀ h2D1_ne
    have hD2 : D ^ 2 ≠ 0 := (sq_pos_of_pos hD).ne'
    have hc1' : K * (4 * B * (B + 1) + (2 * p + 1) * y * (2 * B + 1)) =
        D * y ^ 2 * (4 * D - 1) := by
      apply mul_left_cancel₀ (mul_ne_zero hD2 hy_ne)
      dsimp only [K]
      rw [hA_eq] at hc1
      linear_combination -hc1
    linear_combination 2 * hc1' -
      (4 * B * (B + 1) + (2 * p + 1) * y * (2 * B + 1)) * hK_eq +
      2 * (4 * D - 1) * hy_sq
  let R : ℝ := ((5 - 2 * p) * D - (2 - p)) * (2 * D - (p + 1) / (2 * p + 1)) -
    3 * D * (2 * D - 1)
  have h2p1_pos : 0 < 2 * p + 1 := by dsimp only [p]; positivity
  have hR_rel : 3 * D * (2 * D - 1) = 4 * B * (B + 1) * R := by
    have hmul : (3 * (2 * D - 1) * (2 * B + 1)) * (D * (2 * p + 1) * (2 * B + 1) * y) =
        (2 * ((5 - 2 * p) * D - (2 - p)) * y) *
          (2 * B * (B + 1) * ((4 * p + 2) * D - (p + 1))) := by
      rw [hlin1, hlin2]
    have hcancel : 3 * D * (2 * D - 1) * (2 * B + 1) ^ 2 =
        4 * B * (B + 1) * (((5 - 2 * p) * D - (2 - p)) *
          (2 * D - (p + 1) / (2 * p + 1))) := by
      apply mul_left_cancel₀ (mul_ne_zero hy_ne h2p1_pos.ne')
      have hdiv : (2 * p + 1) * (2 * D - (p + 1) / (2 * p + 1)) = (4 * p + 2) * D - (p + 1) := by
        field_simp [h2p1_pos.ne']; ring
      calc (y * (2 * p + 1)) * (3 * D * (2 * D - 1) * (2 * B + 1) ^ 2)
          = (3 * (2 * D - 1) * (2 * B + 1)) * (D * (2 * p + 1) * (2 * B + 1) * y) := by ring
        _ = (2 * ((5 - 2 * p) * D - (2 - p)) * y) *
              (2 * B * (B + 1) * ((4 * p + 2) * D - (p + 1))) := hmul
        _ = y * (4 * B * (B + 1) * (((5 - 2 * p) * D - (2 - p)) *
              ((2 * p + 1) * (2 * D - (p + 1) / (2 * p + 1))))) := by rw [hdiv]; ring
        _ = (y * (2 * p + 1)) * (4 * B * (B + 1) * (((5 - 2 * p) * D - (2 - p)) *
              (2 * D - (p + 1) / (2 * p + 1)))) := by ring
    have hBsq : (2 * B + 1) ^ 2 = 4 * B * (B + 1) + 1 := by ring
    dsimp only [R]
    linear_combination hcancel - 3 * D * (2 * D - 1) * hBsq
  have hS_rel : 3 * R = (p + 1) * ((5 - 2 * p) * D - (2 - p)) ^ 2 - 9 * D * (2 * D - 1) := by
    have hsq1 : (3 * (2 * D - 1) * (2 * B + 1)) ^ 2 =
        (2 * ((5 - 2 * p) * D - (2 - p)) * y) ^ 2 := by rw [hlin1]
    have h2D1_ne : 2 * D - 1 ≠ 0 := h2D1_pos.ne'
    have hS2 : 9 * D * (2 * D - 1) * (2 * B + 1) ^ 2 =
        4 * B * (B + 1) * ((p + 1) * ((5 - 2 * p) * D - (2 - p)) ^ 2) := by
      apply mul_left_cancel₀ h2D1_ne
      calc (2 * D - 1) * (9 * D * (2 * D - 1) * (2 * B + 1) ^ 2)
          = D * (3 * (2 * D - 1) * (2 * B + 1)) ^ 2 := by ring
        _ = D * (2 * ((5 - 2 * p) * D - (2 - p)) * y) ^ 2 := by rw [hsq1]
        _ = 4 * ((5 - 2 * p) * D - (2 - p)) ^ 2 * (D * y ^ 2) := by ring
        _ = 4 * ((5 - 2 * p) * D - (2 - p)) ^ 2 *
              ((p + 1) * (2 * D - 1) * B * (B + 1)) := by rw [hy_sq]
        _ = (2 * D - 1) * (4 * B * (B + 1) * ((p + 1) * ((5 - 2 * p) * D - (2 - p)) ^ 2)) := by
            ring
    have hBsq : (2 * B + 1) ^ 2 = 4 * B * (B + 1) + 1 := by ring
    have h4BB1_ne : 4 * B * (B + 1) ≠ 0 := by positivity
    apply mul_left_cancel₀ h4BB1_ne
    linear_combination -3 * hR_rel + hS2 - 9 * D * (2 * D - 1) * hBsq
  have h2n1_plus_ne : (2 * n + 1 : ℝ) ≠ 0 := by positivity
  have hp1 : p + 1 = (2 * n : ℝ) / (2 * n - 1 : ℝ) := by
    dsimp only [p]; field_simp [h2n1_ne]; ring
  have h2p1 : 2 * p + 1 = (2 * n + 1 : ℝ) / (2 * n - 1 : ℝ) := by
    dsimp only [p]; field_simp [h2n1_ne]; ring
  have h52p : 5 - 2 * p = (10 * n - 7 : ℝ) / (2 * n - 1 : ℝ) := by
    dsimp only [p]; field_simp [h2n1_ne]; ring
  have h2p : 2 - p = (4 * n - 3 : ℝ) / (2 * n - 1 : ℝ) := by
    dsimp only [p]; field_simp [h2n1_ne]; ring
  have hfact : 2 * ((n : ℝ) - 1) * (2 * n - 3 : ℝ) * ((2 * n + 1 : ℝ) * D - 2 * n) *
      ((10 * n - 7 : ℝ) * D - (4 * n - 3 : ℝ)) = 0 := by
    have h0 : (2 * n - 1 : ℝ) ^ 2 * (2 * n + 1 : ℝ) *
        ((p + 1) * ((5 - 2 * p) * D - (2 - p)) ^ 2 - 9 * D * (2 * D - 1) - 3 * R) = 0 := by
      rw [hS_rel]; ring
    dsimp only [R] at h0
    rw [hp1, h2p1, h52p, h2p] at h0
    field_simp [h2n1_ne, h2n1_plus_ne] at h0
    linear_combination -h0
  rcases mul_eq_zero.mp hfact with h123 | h4
  · rcases mul_eq_zero.mp h123 with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · linarith
      · linarith
    · have hD_val : D = 2 * n / (2 * n + 1 : ℝ) := by
        rw [eq_div_iff h2n1_plus_ne]; linarith
      have hR_zero : R = 0 := by
        have h1 : (5 - 2 * p) * D - (2 - p) = 3 * (2 * D - 1) := by
          rw [h52p, h2p, hD_val]
          have hden : (2 * (n : ℝ) - 1) * (2 * (n : ℝ) + 1) ≠ 0 :=
            mul_ne_zero h2n1_ne h2n1_plus_ne
          rw [div_mul_div_comm, div_sub_div _ _ hden h2n1_ne,
            show 3 * (2 * (2 * (n : ℝ) / (2 * n + 1 : ℝ)) - 1) =
              3 * (2 * n - 1 : ℝ) / (2 * n + 1 : ℝ) by
              rw [eq_div_iff h2n1_plus_ne]
              field_simp [h2n1_plus_ne]
              ring,
            div_eq_div_iff (mul_ne_zero hden h2n1_ne) h2n1_plus_ne]
          ring
        have hp_ratio : (p + 1) / (2 * p + 1) = (2 * n : ℝ) / (2 * n + 1 : ℝ) := by
          rw [hp1, h2p1, div_div_div_cancel_right₀ h2n1_ne]
        have h2 : 2 * D - (p + 1) / (2 * p + 1) = D := by
          rw [hp_ratio, hD_val]; ring
        dsimp only [R]
        rw [h1, h2]; ring
      rw [hR_zero, mul_zero] at hR_rel
      have : 0 < 3 * D * (2 * D - 1) := by positivity
      linarith
  · have hD_eq : (10 * n - 7 : ℝ) * D = 4 * n - 3 := by linarith
    have h10n7_pos : (0 : ℝ) < 10 * n - 7 := by linarith
    have h2D1_neg : 2 * D - 1 < 0 := by
      by_contra hge
      push Not at hge
      have hnonneg : 0 ≤ (10 * n - 7 : ℝ) * (2 * D - 1) := mul_nonneg h10n7_pos.le hge
      linarith [show (10 * n - 7 : ℝ) * (2 * D - 1) = -((2 * n - 1 : ℝ)) by
        linear_combination 2 * hD_eq]
    exact absurd h2D1_pos (not_lt.mpr h2D1_neg.le)

/-- Concrete non-existence of Pulse Solution II at `n = 2` (Eqs. `(2.16)`–`(2.26)`),
    together with an explicit admissible parameter tuple `(B, D, β, A) = (1, 1, 1, 1)`. -/
theorem genPulseTwoAnsatz_not_solution_n_two :
    (0 < (1 : ℝ) ∧ 0 < (1 : ℝ) ∧ (1 : ℝ) ≠ 0 ∧ (1 : ℝ) ≠ 0 ∧ 0 < (1 : ℝ) * (1 + 1) - 1) ∧
    ∀ (B D β A μ : ℝ) (dϕ d2ϕ : ℝ → ℝ),
      0 < B → 0 < D → β ≠ 0 → A ≠ 0 → 0 < D * (B + 1) - A →
        ¬ IsGenSmoothFieldEqSolution 2 μ (genPulseTwoAnsatz 2 B D β A) dϕ d2ϕ :=
  ⟨by norm_num, fun _ _ _ _ _ dϕ d2ϕ hB hD hβ hA htop ↦
    genPulseTwoAnsatz_not_solution (by decide : 2 ≤ 2) hB hD hβ hA htop dϕ d2ϕ⟩

/-- Exact evaluation of Eq. `(2.25)` at $\mu = \frac{2n}{(2n+1)^2}$ for every integer $n \ge 1$:
$D = \frac{1 + \sqrt{1 - 4\mu}}{2} = \frac{2n}{2n + 1} \ne 2n$, refuting the value $D = 2n$ printed
on `asphi8.tex`, line 706. -/
theorem genPulseTwo_line706_crit_D {n : ℕ} (hn : 1 ≤ n) :
    let μ : ℝ := (2 * n : ℝ) / (2 * n + 1 : ℝ) ^ 2
    (1 + √(1 - 4 * μ)) / 2 = (2 * n : ℝ) / (2 * n + 1 : ℝ) ∧
      (2 * n : ℝ) / (2 * n + 1 : ℝ) ≠ (2 * n : ℝ) := by
  intro μ
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have h2n_pos : (0 : ℝ) < 2 * n := by linarith
  have h2n1_pos : (0 : ℝ) < 2 * n + 1 := by linarith
  have hnum_pos : (0 : ℝ) < 2 * n - 1 := by linarith
  have hrad : 1 - 4 * μ = ((2 * n - 1 : ℝ) / (2 * n + 1 : ℝ)) ^ 2 := by
    dsimp only [μ]
    field_simp [h2n1_pos.ne']
    ring
  have hsqrt : √(1 - 4 * μ) = (2 * n - 1 : ℝ) / (2 * n + 1 : ℝ) := by
    rw [hrad, Real.sqrt_sq (div_nonneg hnum_pos.le h2n1_pos.le)]
  refine ⟨?_, ?_⟩
  · rw [hsqrt]
    field_simp [h2n1_pos.ne']
    ring
  · intro heq
    have hmul := (div_eq_iff h2n1_pos.ne').mp heq
    have hzero : (2 * (n : ℝ)) * (2 * n) = 0 := by linarith
    nlinarith

end Papers.arxiv_2507_19769
