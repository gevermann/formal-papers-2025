module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaewook J. Suh, Shiqian Ma, "An Adaptive
   and Parameter-Free Nesterov's Accelerated Gradient Method for Convex Optimization",
   arXiv:2505.11670, https://arxiv.org/abs/2505.11670v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_11670.AdaNAGLocalRates
public import Papers.arxiv_2505_11670.AdaGD
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Counterexamples for Literal AdaNAG and AdaGD Source Discrepancies

Genuine-carrier Lean counterexamples on `ℝ` and `EuclideanSpace ℝ (Fin 2)` for four source
discrepancies in Suh and Ma (`arXiv:2505.11670v1`):
* `adaNAGRelaxed_stepsize_lowerbound_counterexample_quadratic` (Erratum 1b)
* `adaNAG_main_tight_counterexample` & `adaNAGRelaxed_local_smooth_counterexample` (Erratum 1a)
* `adaGD_missing_sqrt_counterexample` (Erratum 2a)
* `adaGD_missing_B1_cond_counterexample` (Erratum 2b)

All theorems are proved under standard Lean axioms.
-/

@[expose] public section
noncomputable section
open Finset Metric Set
open scoped InnerProductSpace RealInnerProductSpace
namespace Papers.arxiv_2505_11670

section Helpers

private theorem hasDerivAt_and_convexOn_of_quad_sandwich {φ φ' : ℝ → ℝ} {L : ℝ}
    (hquad : ∀ x y : ℝ, 0 ≤ φ y - φ x - φ' x * (y - x) ∧
      φ y - φ x - φ' x * (y - x) ≤ (L / 2) * (y - x) ^ 2) :
    (∀ x : ℝ, HasDerivAt φ (φ' x) x) ∧ ConvexOn ℝ univ φ := by
  refine ⟨fun x ↦ hasDerivAt_iff_tendsto.mpr ?_, ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩⟩
  · have hsub : Filter.Tendsto (fun y : ℝ ↦ y - x) (nhds x) (nhds (x - x)) :=
      Filter.tendsto_id.sub tendsto_const_nhds
    have hnorm : Filter.Tendsto (fun y : ℝ ↦ ‖y - x‖) (nhds x) (nhds 0) := by
      simpa using hsub.norm
    have hlim : Filter.Tendsto (fun y : ℝ ↦ (L / 2) * ‖y - x‖) (nhds x) (nhds 0) := by
      simpa using tendsto_const_nhds.mul hnorm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ by positivity) fun y ↦ ?_
    obtain ⟨h0, h1⟩ := hquad x y
    rw [smul_eq_mul, mul_comm (y - x) (φ' x), Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg h0]
    by_cases hyx : y = x
    · simp [hyx]
    · have hp : 0 < |y - x| := abs_pos.mpr (sub_ne_zero.mpr hyx)
      exact (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hp.le)).trans_eq
        (by rw [← sq_abs (y - x)]; field_simp [hp.ne'])
  · set z := a * x + b * y
    have hc := add_nonneg (mul_nonneg ha (hquad z x).1) (mul_nonneg hb (hquad z y).1)
    rw [show a * (φ x - φ z - φ' z * (x - z)) + b * (φ y - φ z - φ' z * (y - z)) =
      a * φ x + b * φ y - (a + b) * φ z - φ' z * (a * x + b * y - (a + b) * z) by ring,
      hab, one_mul, one_mul, show a * x + b * y - z = 0 by dsimp [z]; ring,
      mul_zero, sub_zero] at hc
    simpa [smul_eq_mul] using hc

private theorem hasLipschitzGrad_oneD_of_sandwich {φ φ' : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hquad : ∀ x y : ℝ, 0 ≤ φ y - φ x - φ' x * (y - x) ∧
      φ y - φ x - φ' x * (y - x) ≤ (L / 2) * (y - x) ^ 2)
    (hlip : ∀ x y : ℝ, ‖φ' x - φ' y‖ ≤ L * ‖x - y‖) :
    TauCeti.HasLipschitzGrad L φ φ' ∧ ConvexOn ℝ univ φ := by
  have h1 := hasDerivAt_and_convexOn_of_quad_sandwich hquad
  exact ⟨⟨hL, fun x ↦ (by apply ContinuousLinearMap.ext_ring; simp :
    ContinuousLinearMap.toSpanSingleton ℝ (φ' x) = innerSL ℝ (φ' x)) ▸
    (h1.1 x).hasFDerivAt, hlip⟩, h1.2⟩

end Helpers

section Erratum1b

/-- **Counterexample to `lemma:stepsize_lowerbound_locally_smooth` and
`lemma:stepsize_constant_lowerbound_locally_smooth` at `k = 2`**: on `f x = x ^ 2 / 2` over `ℝ`
with `x₀ = 1` and `x₀Tilde = 0` (`L₀ = 1`), for every `3 ≤ N`, `ε : ℝ`, and
`s₀ ∈ [adaNAGR0 / L₀, 0.4255 / L₀]`, relaxed AdaNAG satisfies `S₂ = 1`,
`s₂ < (adaNAGConst / α₂) * S₂`, and `s₂ < (adaNAGConst / α₂) * (1 / 1)`. -/
theorem adaNAGRelaxed_stepsize_lowerbound_counterexample_quadratic {N : ℕ} (hN : 3 ≤ N) (ε : ℝ) :
    let f : ℝ → ℝ := fun x ↦ x ^ 2 / 2; let g : ℝ → ℝ := id; let x₀ : ℝ := 1
    let L₀ : ℝ := initialGuessL0 g x₀ 0
    ConvexOn ℝ univ f ∧ TauCeti.HasLipschitzGrad 1 f g ∧ IsMinOn f univ 0 ∧ L₀ = 1 ∧
      ∀ s₀ ∈ Set.Icc (adaNAGR0 / L₀) (0.4255 / L₀),
        adaNAGRelaxedBigS N ε f g x₀ s₀ L₀ 2 = 1 ∧
        adaNAGRelaxedS N ε f g x₀ s₀ 2 <
          (adaNAGConst / alphaSeq 2) * adaNAGRelaxedBigS N ε f g x₀ s₀ L₀ 2 ∧
        adaNAGRelaxedS N ε f g x₀ s₀ 2 < (adaNAGConst / alphaSeq 2) * (1 / 1) := by
  intro f g x₀ L₀
  obtain ⟨hL₀, hquad⟩ := adaNAG_stepsize_lowerbound_counterexample_quadratic
  refine ⟨⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      simp only [f, smul_eq_mul]
      rw [show (a * x + b * y) ^ 2 = (a + b) * (a * x ^ 2 + b * y ^ 2) - a * b * (x - y) ^ 2 by
        ring, hab, one_mul]; linarith [show 0 ≤ a * b * (x - y) ^ 2 / 2 by positivity]⟩,
    by simpa [f, g] using (TauCeti.hasLipschitzGrad_half_norm_sq (E := ℝ)),
    fun x _ ↦ by dsimp [f]; rw [zero_pow two_ne_zero, zero_div]; positivity,
    hL₀, fun s₀ hs₀ ↦ ?_⟩
  obtain ⟨hS2, hs2⟩ := hquad s₀ hs₀
  have hLeq {j : ℕ} (hj : j + 1 ≤ N) :
      adaNAGRelaxedL N ε f g x₀ s₀ j = adaNAGL f g x₀ s₀ j := by
    rw [adaNAGRelaxedL_def, adaNAGL_def, adaNAGRelaxedX_def, adaNAGX_def, adaNAGRelaxedX_def,
      adaNAGX_def, adaNAGRelaxedIter_eq_of_le ε f g x₀ s₀ (by omega),
      adaNAGRelaxedIter_eq_of_le ε f g x₀ s₀ hj]
  rw [adaNAGRelaxedBigS_succ, adaNAGRelaxedBigS_succ, adaNAGRelaxedBigS_zero, hLeq (by omega),
    hLeq (by omega), ← adaNAGBigS_zero f g x₀ s₀ L₀, ← adaNAGBigS_succ, ← adaNAGBigS_succ,
    adaNAGRelaxedS_def, adaNAGRelaxedIter_eq_of_le ε f g x₀ s₀ (by omega : 2 ≤ N), ← adaNAGS_def]
  exact ⟨hS2, hs2, by simpa [hS2] using hs2⟩

end Erratum1b

section Erratum1a

/-- Huber-type `1`-smooth function `h₁(t)` (`t^2 / 2` on `[-1, ∞)`, `-t - 1/2` on `(-∞, -1)`). -/
def huberOneD (t : ℝ) : ℝ := if -1 ≤ t then t ^ 2 / 2 else -t - 1 / 2
/-- Definitional unfolding of `huberOneD`. -/
theorem huberOneD_def (t : ℝ) : huberOneD t = if -1 ≤ t then t ^ 2 / 2 else -t - 1 / 2 := rfl
/-- Derivative `h₁'(t) = max t (-1)` of `huberOneD`. -/
def huberOneDGrad (t : ℝ) : ℝ := if -1 ≤ t then t else -1
/-- Definitional unfolding of `huberOneDGrad`. -/
theorem huberOneDGrad_def (t : ℝ) : huberOneDGrad t = if -1 ≤ t then t else -1 := rfl
/-- Separable `1`-smooth convex function on `EuclideanSpace ℝ (Fin 2)` refuting the literal
`(0.14, 2)` rounded energy constant in `thm:main_tight`, `thm:adanag_local_smooth`, and
`prop:adanag_local_smooth`. -/
def adaNAGQuadHuberF (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2) * (1 / 100000 : ℝ) * (u 0) ^ 2 + huberOneD (u 1)
/-- Definitional unfolding of `adaNAGQuadHuberF`. -/
theorem adaNAGQuadHuberF_def (u : EuclideanSpace ℝ (Fin 2)) :
    adaNAGQuadHuberF u = (1 / 2) * (1 / 100000 : ℝ) * (u 0) ^ 2 + huberOneD (u 1) := rfl
/-- Gradient field of `adaNAGQuadHuberF` on `EuclideanSpace ℝ (Fin 2)`. -/
def adaNAGQuadHuberG (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(1 / 100000 : ℝ) * u 0, huberOneDGrad (u 1)]
/-- Definitional unfolding of `adaNAGQuadHuberG`. -/
theorem adaNAGQuadHuberG_def (u : EuclideanSpace ℝ (Fin 2)) :
    adaNAGQuadHuberG u = !₂[(1 / 100000 : ℝ) * u 0, huberOneDGrad (u 1)] := rfl
/-- Initial point `x₀ = !₂[0, 1]` for the Erratum 1a counterexample. -/
def adaNAGQuadHuberX0 : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
/-- Definitional unfolding of `adaNAGQuadHuberX0`. -/
theorem adaNAGQuadHuberX0_def : adaNAGQuadHuberX0 = !₂[0, 1] := rfl
/-- Initial guess point `x₀Tilde = !₂[1, 1]` for the Erratum 1a counterexample. -/
def adaNAGQuadHuberX0Tilde : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
/-- Definitional unfolding of `adaNAGQuadHuberX0Tilde`. -/
theorem adaNAGQuadHuberX0Tilde_def : adaNAGQuadHuberX0Tilde = !₂[1, 1] := rfl

/-- Standing convexity, `1`-smoothness, minimality, and initial-value properties of
`adaNAGQuadHuberF` and `adaNAGQuadHuberG` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem adaNAGQuadHuber_properties :
    ConvexOn ℝ univ adaNAGQuadHuberF ∧
      TauCeti.HasLipschitzGrad 1 adaNAGQuadHuberF adaNAGQuadHuberG ∧
      IsMinOn adaNAGQuadHuberF univ 0 ∧ adaNAGQuadHuberF 0 = 0 ∧
      initialGuessL0 adaNAGQuadHuberG adaNAGQuadHuberX0 adaNAGQuadHuberX0Tilde = 1 / 100000 ∧
      ‖adaNAGQuadHuberX0 - 0‖ ^ 2 = 1 ∧ ‖adaNAGQuadHuberG adaNAGQuadHuberX0‖ ^ 2 = 1 := by
  have h1 := hasDerivAt_and_convexOn_of_quad_sandwich (φ := huberOneD) (φ' := huberOneDGrad)
    (L := 1) fun x y ↦ by
      rw [huberOneD_def, huberOneD_def, huberOneDGrad_def]
      split_ifs <;> constructor <;> nlinarith [sq_nonneg (y - x), sq_nonneg (y + 1)]
  have hconv : ConvexOn ℝ univ adaNAGQuadHuberF := ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ by
    have h0 : (a * u 0 + b * v 0) ^ 2 ≤ a * (u 0) ^ 2 + b * (v 0) ^ 2 := by
      rw [show (a * u 0 + b * v 0) ^ 2 = (a + b) * (a * u 0 ^ 2 + b * v 0 ^ 2) -
        a * b * (u 0 - v 0) ^ 2 by ring, hab, one_mul]; nlinarith [mul_nonneg ha hb]
    have h1c := h1.2.2 (mem_univ (u 1)) (mem_univ (v 1)) ha hb hab
    simp only [adaNAGQuadHuberF_def, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply] at h1c ⊢
    nlinarith⟩
  have hfderiv (u : EuclideanSpace ℝ (Fin 2)) :
      HasFDerivAt adaNAGQuadHuberF (innerSL ℝ (adaNAGQuadHuberG u)) u := by
    have hc0 := (((hasDerivAt_pow 2 (u 0)).const_mul _).congr_deriv (by ring) :
      HasDerivAt (fun t : ℝ ↦ (1 / 2) * (1 / 100000 : ℝ) * t ^ 2) ((1 / 100000 : ℝ) * u 0)
        (u 0)).comp_hasFDerivAt u (EuclideanSpace.proj (0 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    have hc1 := (h1.1 (u 1)).comp_hasFDerivAt u
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    have hclm : ((1 / 100000 : ℝ) * u 0) •
        (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        (huberOneDGrad (u 1)) • (EuclideanSpace.proj (1 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) = innerSL ℝ (adaNAGQuadHuberG u) := by
      ext w; simp [adaNAGQuadHuberG_def, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
    exact hclm ▸ hc0.add hc1
  have hlip (u v : EuclideanSpace ℝ (Fin 2)) :
      ‖adaNAGQuadHuberG u - adaNAGQuadHuberG v‖ ≤ 1 * ‖u - v‖ := by
    have hgl : |huberOneDGrad (u 1) - huberOneDGrad (v 1)| ≤ |u 1 - v 1| := by
      rw [huberOneDGrad_def, huberOneDGrad_def]
      split_ifs <;> rw [abs_le] <;> constructor <;> cases abs_cases (u 1 - v 1) <;> linarith
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, adaNAGQuadHuberG_def, Matrix.cons_val_zero, Matrix.cons_val_one]
    have := pow_le_pow_left₀ (abs_nonneg _) hgl 2; simp only [sq_abs] at this
    nlinarith [sq_nonneg (u 0 - v 0)]
  have hf0 : adaNAGQuadHuberF 0 = 0 := by simp [adaNAGQuadHuberF_def, huberOneD_def]
  have hnorm (v : EuclideanSpace ℝ (Fin 2)) (c : ℝ) (hc : 0 ≤ c)
      (h : v 0 ^ 2 + v 1 ^ 2 = c ^ 2) : ‖v‖ = c := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hc, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, h]
  refine ⟨hconv, ⟨zero_le_one, hfderiv, hlip⟩, fun u _ ↦ by
      have : 0 ≤ huberOneD (u 1) := by rw [huberOneD_def]; split_ifs <;> [positivity; linarith]
      change adaNAGQuadHuberF 0 ≤ adaNAGQuadHuberF u; rw [hf0, adaNAGQuadHuberF_def]; positivity,
    hf0, by rw [initialGuessL0_def,
      hnorm _ (1 / 100000) (by norm_num) (by simp [adaNAGQuadHuberG_def, adaNAGQuadHuberX0_def,
        adaNAGQuadHuberX0Tilde_def, huberOneDGrad_def]),
      hnorm _ 1 zero_le_one (by simp [adaNAGQuadHuberX0_def, adaNAGQuadHuberX0Tilde_def]),
      div_one],
    by rw [sub_zero, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
       simp [adaNAGQuadHuberX0_def],
    by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
       simp [adaNAGQuadHuberG_def, adaNAGQuadHuberX0_def, huberOneDGrad_def]⟩

/-- Linear upper bound `thetaSeq m ≤ 0.505 * m + 8` for all `m : ℕ`. -/
theorem thetaSeq_le_linear (m : ℕ) : thetaSeq m ≤ 0.505 * (m : ℝ) + 8 := by
  have hlin1 (j : ℕ) : thetaSeq j ≤ 1 + (5 / 8 : ℝ) * (j : ℝ) := by
    induction j with
    | zero => simp
    | succ r ih =>
      have := one_le_thetaSeq r
      have := Real.sqrt_le_iff.mpr ⟨by positivity,
        show 1 + 4 * thetaSeq r ^ 2 ≤ (2 * thetaSeq r + 1 / 4) ^ 2 by nlinarith⟩
      rw [thetaSeq_succ]; push_cast; linarith
  by_cases hm : m ≤ 48
  · have : (m : ℝ) ≤ 48 := Nat.cast_le.mpr hm; linarith [hlin1 m]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 48 ≤ m); clear hm
    induction d with
    | zero => exact (hlin1 48).trans (by norm_num)
    | succ r ih =>
      have hj : (48 : ℝ) ≤ ((48 + r : ℕ) : ℝ) := by exact_mod_cast (by omega : 48 ≤ 48 + r)
      have := half_add_two_le_thetaSeq (48 + r); have := (thetaSeq_pos (48 + r)).le
      have := Real.sqrt_le_iff.mpr ⟨by linarith,
        show 1 + 4 * thetaSeq (48 + r) ^ 2 ≤ (2 * thetaSeq (48 + r) + 1 / 100) ^ 2 by nlinarith⟩
      rw [← Nat.add_assoc, thetaSeq_succ]; push_cast at ih ⊢; linarith

local notation "qhF" => adaNAGQuadHuberF
local notation "qhG" => adaNAGQuadHuberG
local notation "qhX0" => adaNAGQuadHuberX0
local notation "qhS0" => (0.4255 / (1 / 100000 : ℝ) : ℝ)
local notation "err1aX" => adaNAGX qhF qhG qhX0 qhS0
local notation "err1aZ" => adaNAGZ qhF qhG qhX0 qhS0
local notation "err1aS" => adaNAGS qhF qhG qhX0 qhS0
local notation "err1aL" => adaNAGL qhF qhG qhX0 qhS0

private theorem huberOneD_of_le_neg_one {t : ℝ} (ht : t ≤ -1) : huberOneD t = -t - 1 / 2 := by
  rw [huberOneD_def]; split_ifs with h <;> [ (rw [le_antisymm ht h]; norm_num); rfl ]

private theorem qhG_of_le {u : EuclideanSpace ℝ (Fin 2)} (hu0 : u 0 = 0) (hu1 : u 1 ≤ -1) :
    qhG u = !₂[0, -1] := by
  ext i; fin_cases i <;> rw [adaNAGQuadHuberG_def]
  · rw [hu0, mul_zero]; rfl
  · change huberOneDGrad (u 1) = -1; rw [huberOneDGrad_def]; split_ifs <;> linarith

private theorem qh_coord_zero (s₀ : ℝ) (k : ℕ) :
    adaNAGX qhF qhG qhX0 s₀ k 0 = 0 ∧ adaNAGZ qhF qhG qhX0 s₀ k 0 = 0 := by
  induction k with
  | zero => simp only [adaNAGX_zero, adaNAGZ_zero, adaNAGQuadHuberX0_def]; exact ⟨rfl, rfl⟩
  | succ m ih =>
    have hg0 : qhG (adaNAGX qhF qhG qhX0 s₀ m) 0 = 0 := by
      rw [adaNAGQuadHuberG_def]; change (1 / 100000 : ℝ) * _ = 0; rw [ih.1, mul_zero]
    have hz0 : adaNAGZ qhF qhG qhX0 s₀ (m + 1) 0 = 0 := by
      simp only [adaNAGZ_succ, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ih.2, hg0,
        mul_zero, sub_zero]
    exact ⟨by simp only [adaNAGX_succ, adaNAGY_def, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, ih.1, hz0, hg0, mul_zero, sub_zero, add_zero], hz0⟩

private theorem qh_step0 :
    err1aX 1 1 < -43000 ∧ err1aZ 1 1 < -43900 ∧ err1aL 0 = 1 ∧
      err1aS 1 = adaNAGConst / alphaSeq 1 := by
  have hg0 : qhG qhX0 = !₂[0, 1] := by
    ext i; fin_cases i <;> rw [adaNAGQuadHuberG_def]
    · change (1 / 100000 : ℝ) * (0 : ℝ) = 0; ring
    · change huberOneDGrad 1 = 1; rw [huberOneDGrad_def]; norm_num
  have hg0_1 : qhG qhX0 1 = 1 := by rw [hg0]; rfl
  have hw1_lt : err1aZ 1 1 < -43900 := by
    have := thetaSeq_two_bounds; have := alphaSeq_zero_bounds
    rw [adaNAGZ_succ, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, adaNAGZ_zero, adaNAGX_zero,
      adaNAGS_zero, show qhX0 1 = 1 from rfl, hg0_1]; nlinarith
  have hv1_lt : err1aX 1 1 < -43000 := by
    have ⟨_, ht3u⟩ := thetaSeq_three_bounds
    have hy1 : adaNAGY qhF qhG qhX0 qhS0 0 1 = -42549 := by
      rw [adaNAGY_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, adaNAGX_zero, adaNAGS_zero,
        show qhX0 1 = 1 from rfl, hg0_1]; norm_num
    have := one_div_lt_one_div_of_lt (by linarith [thetaSeq_three_bounds.1]) ht3u
    rw [adaNAGX_succ, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
      smul_eq_mul, hy1]; nlinarith
  have hL0 : err1aL 0 = 1 := by
    have hx1_0 := (qh_coord_zero qhS0 1).1; have hg1 := qhG_of_le hx1_0 (by linarith)
    rw [adaNAGL_def, stepLipEst_def, adaNAGX_zero,
      show ‖qhG (err1aX 1) - qhG qhX0‖ ^ 2 = 4 by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hg1, hg0]; norm_num,
      show qhF (err1aX 1) = -err1aX 1 1 - 1 / 2 by
        rw [adaNAGQuadHuberF_def, hx1_0, huberOneD_of_le_neg_one (by linarith)]; ring,
      show qhF qhX0 = 1 / 2 by
        rw [adaNAGQuadHuberF_def, adaNAGQuadHuberX0_def, huberOneD_def]; norm_num,
      show ⟪qhG (err1aX 1), qhX0 - err1aX 1⟫_ℝ = -(1 - err1aX 1 1) by
        rw [PiLp.inner_apply, Fin.sum_univ_two, hg1]; simp [adaNAGQuadHuberX0_def],
      show -err1aX 1 1 - 1 / 2 - 1 / 2 + -(1 - err1aX 1 1) = (-2 : ℝ) by ring]; norm_num
  have hS1 : adaNAGBigS qhF qhG qhX0 qhS0 (1 / 100000 : ℝ) 1 = 1 := by
    rw [adaNAGBigS_succ, adaNAGBigS_zero, hL0, adaMinInv_of_ne_zero one_ne_zero, div_one]
    norm_num
  have hlb := adaNAGS_one_ge_adaNAGConst qhF qhG qhX0 (L₀ := 1 / 100000) (by norm_num)
    (div_le_div_of_nonneg_right adaNAGR0_lt.le (by norm_num))
  rw [hS1, mul_one] at hlb
  exact ⟨hv1_lt, hw1_lt, hL0, le_antisymm
    (by rw [adaNAGS_one, hL0]; exact (adaMinInv_le_div one_ne_zero).trans_eq (div_one _)) hlb⟩

private noncomputable def err1aTerm (j : ℕ) : ℝ :=
  0.29 * (0.505 * ((j : ℝ) + 2) + 8) ^ 2 +
    (0.5 * ((j : ℝ) + 3) + 1) * (-43900 + 0.092 * (0.26 * (j : ℝ) ^ 2 + 9.3 * (j : ℝ)))

private noncomputable def err1aAntideriv (x : ℝ) : ℝ :=
  0.01196 * (x * (x - 1) / 2) ^ 2 + 0.562 * ((x - 1) * x * (2 * x - 1) / 6) -
    21945 * (x * (x - 1) / 2) - 109726 * (x - 1)

private theorem err1a_antideriv_step (j : ℕ) :
    err1aAntideriv (j + 1) - err1aAntideriv j =
      0.01196 * (j : ℝ) ^ 3 + 0.562 * (j : ℝ) ^ 2 - 21945 * (j : ℝ) - 109726 := by
  dsimp [err1aAntideriv]; ring

private theorem err1a_sum_le_antideriv {k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ Finset.Ico 1 k, err1aTerm j ≤ err1aAntideriv k := by
  induction k, hk using Nat.le_induction with
  | base => simp only [Finset.Ico_self, Finset.sum_empty]; dsimp [err1aAntideriv]; norm_num
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm]; push_cast
    have : err1aTerm m ≤ err1aAntideriv (m + 1) - err1aAntideriv m := by
      rw [err1a_antideriv_step m]; dsimp [err1aTerm]
      nlinarith [sq_nonneg (m : ℝ), Nat.cast_nonneg (α := ℝ) m]
    linarith

private theorem err1a_antideriv_le {n : ℕ} (hn2 : 2 ≤ n) (hn : n ≤ 1200) :
    err1aAntideriv n ≤ err1aAntideriv 2 := by
  induction n, hn2 using Nat.le_induction with
  | base => exact le_rfl
  | succ r _ ih =>
    have hrr : (r : ℝ) ≤ 1200 := by exact_mod_cast (by omega : r ≤ 1200)
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r; have := err1a_antideriv_step r; push_cast
    nlinarith [ih (by omega), show (r : ℝ) ^ 2 ≤ 1200 ^ 2 by nlinarith]

private theorem qh_traj (k : ℕ) (hk1 : 1 ≤ k) (hk1200 : k ≤ 1200) :
    err1aX k 1 ≤ -1 ∧ err1aS k = adaNAGConst / alphaSeq k ∧
      err1aZ k 1 ≤ -43900 + 0.092 * (0.26 * ((k - 1 : ℕ) : ℝ) ^ 2 + 9.3 * ((k - 1 : ℕ) : ℝ)) ∧
      thetaSeq (k + 2) ^ 2 * err1aX k 1 ≤
        (2.749 : ℝ) ^ 2 * (-43000) + ∑ j ∈ Finset.Ico 1 k, err1aTerm j := by
  induction k, hk1 using Nat.le_induction with
  | base =>
    obtain ⟨hv1, hw1, _, hs1⟩ := qh_step0; have := thetaSeq_three_bounds.1
    refine ⟨by linarith, hs1, by simpa using hw1.le, ?_⟩
    simp only [Finset.Ico_self, Finset.sum_empty, add_zero]; nlinarith
  | succ m hm ih =>
    obtain ⟨hvm, hsm, hwm, hthm⟩ := ih (by omega)
    have hgm := qhG_of_le (qh_coord_zero qhS0 m).1 hvm
    have hgm_1 : qhG (err1aX m) 1 = -1 := by rw [hgm]; rfl
    have hs_lt : err1aS m < 0.29 := by
      rw [hsm]; have ha1 := alphaSeq_one_bounds.1
      have := div_le_div_of_nonneg_left adaNAGConst_pos.le (by linarith)
        (alphaSeq_mono_of_pos le_rfl hm)
      exact this.trans_lt (by rw [div_lt_iff₀ (by linarith)]; linarith [adaNAGConst_bounds.2])
    have hth_ub2 : thetaSeq (m + 2) ≤ 0.505 * ((m : ℝ) + 2) + 8 := by
      have := thetaSeq_le_linear (m + 2); push_cast at this; linarith
    have hwm_next : err1aZ (m + 1) 1 ≤
        -43900 + 0.092 * (0.26 * (m : ℝ) ^ 2 + 9.3 * (m : ℝ)) := by
      have hz_eq : err1aZ (m + 1) 1 = err1aZ m 1 + adaNAGConst * thetaSeq (m + 2) := by
        rw [adaNAGZ_succ, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hgm_1, hsm]
        field_simp [(alphaSeq_pos m).ne']; ring
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        cases m with | zero => omega | succ n => simp
      rw [hcast] at hwm; have := adaNAGConst_bounds.2; have := (thetaSeq_pos (m + 2)).le
      have := Nat.cast_nonneg (α := ℝ) m
      have : adaNAGConst * thetaSeq (m + 2) ≤ 0.092 * (0.52 * (m : ℝ) + 9.04) := by nlinarith
      linarith [show 0.26 * ((m : ℝ) - 1) ^ 2 + 9.3 * ((m : ℝ) - 1) +
        (0.52 * (m : ℝ) + 9.04) = 0.26 * (m : ℝ) ^ 2 + 9.3 * (m : ℝ) by ring]
    have hwm_neg : err1aZ (m + 1) 1 < 0 := by
      have : (m : ℝ) ≤ 1200 := by exact_mod_cast (by omega : m ≤ 1200)
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have hstep_sum : thetaSeq (m + 3) ^ 2 * err1aX (m + 1) 1 ≤
        (2.749 : ℝ) ^ 2 * (-43000) + ∑ j ∈ Finset.Ico 1 (m + 1), err1aTerm j := by
      have hq (t a b : ℝ) (ht : t ≠ 0) :
          t ^ 2 * ((1 - 1 / t) * a + (1 / t) * b) = t * (t - 1) * a + t * b := by field_simp
      have hrec : thetaSeq (m + 3) ^ 2 * err1aX (m + 1) 1 - thetaSeq (m + 2) ^ 2 * err1aX m 1 =
          err1aS m * thetaSeq (m + 2) ^ 2 + thetaSeq (m + 3) * err1aZ (m + 1) 1 := by
        rw [adaNAGX_succ, adaNAGY_def, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
          PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, hgm_1]
        rw [show (1 - 1 / thetaSeq (m + 3)) * (err1aX m 1 - err1aS m * -1) +
            1 / thetaSeq (m + 3) * err1aZ (m + 1) 1 = (1 - 1 / thetaSeq (m + 3)) *
            (err1aX m 1 + err1aS m) + (1 / thetaSeq (m + 3)) * err1aZ (m + 1) 1 by ring,
          hq _ _ _ (thetaSeq_pos _).ne', thetaSeq_mul_sub_one (m + 2)]; ring
      have ht1 : err1aS m * thetaSeq (m + 2) ^ 2 ≤ 0.29 * (0.505 * ((m : ℝ) + 2) + 8) ^ 2 := by
        have := pow_le_pow_left₀ (thetaSeq_pos _).le hth_ub2 2
        nlinarith [sq_nonneg (0.505 * ((m : ℝ) + 2) + 8)]
      have hth_lb : 0.5 * ((m : ℝ) + 3) + 1 ≤ thetaSeq (m + 3) := by
        have := half_add_two_le_thetaSeq (m + 3); push_cast at this; linarith
      have := (mul_le_mul_of_nonpos_right hth_lb hwm_neg.le).trans
        (mul_le_mul_of_nonneg_left hwm_next (by positivity : 0 ≤ 0.5 * ((m : ℝ) + 3) + 1))
      rw [Finset.sum_Ico_succ_top hm]; dsimp [err1aTerm] at *; linarith
    have hv_next : err1aX (m + 1) 1 ≤ -1 := by
      have := err1a_sum_le_antideriv (k := m + 1) (by omega)
      have := err1a_antideriv_le (by omega : 2 ≤ m + 1) hk1200
      have : err1aAntideriv 2 < -131670 := by dsimp [err1aAntideriv]; norm_num
      have hth3 := thetaSeq_le_linear (m + 3); push_cast at hth3
      have : (m : ℝ) + 3 ≤ 1202 := by exact_mod_cast (by omega : m + 3 ≤ 1202)
      have := pow_le_pow_left₀ (thetaSeq_pos (m + 3)).le
        (by linarith : thetaSeq (m + 3) ≤ 0.505 * 1202 + 8) 2
      nlinarith [sq_pos_of_pos (thetaSeq_pos (m + 3))]
    have hs_next : err1aS (m + 1) = adaNAGConst / alphaSeq (m + 1) := by
      have hLz : err1aL m = 0 := by
        rw [adaNAGL_def, stepLipEst_of_grad_eq
          (hgm.trans (qhG_of_le (qh_coord_zero qhS0 (m + 1)).1 hv_next).symm)]
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      rw [adaNAGS_succ_succ, hLz, adaMinInv_zero, hsm, Nat.succ_eq_add_one,
        show r + 1 + 1 = r + 2 from rfl, div_mul_div_comm, mul_comm (alphaSeq (r + 1)),
        mul_div_mul_right _ _ (alphaSeq_pos (r + 1)).ne']
    exact ⟨hv_next, hs_next, hwm_next, hstep_sum⟩

private theorem adaNAGState_ext {E : Type*} {st₁ st₂ : AdaNAGState E}
    (hx : st₁.x = st₂.x) (hz : st₁.z = st₂.z) (hs : st₁.s = st₂.s) : st₁ = st₂ := by
  cases st₁; cases st₂; cases hx; cases hz; cases hs; rfl

/-- For every `N : ℕ`, `ε : ℝ`, and `k ≤ 1200`, relaxed AdaNAG on `adaNAGQuadHuberF` agrees
identically with unrelaxed AdaNAG because `L_{j+1} = 0` for all `1 ≤ j < 1200`. -/
theorem adaNAGQuadHuber_relaxed_eq (N : ℕ) (ε : ℝ) {k : ℕ} (hk : k ≤ 1200) :
    adaNAGRelaxedIter N ε qhF qhG qhX0 qhS0 k = adaNAGIter qhF qhG qhX0 qhS0 k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    have ihm := ih (by omega)
    have hxm : adaNAGRelaxedX N ε qhF qhG qhX0 qhS0 m = err1aX m := congrArg (·.x) ihm
    have hzm : adaNAGRelaxedZ N ε qhF qhG qhX0 qhS0 m = err1aZ m := congrArg (·.z) ihm
    have hsm : adaNAGRelaxedS N ε qhF qhG qhX0 qhS0 m = err1aS m := congrArg (·.s) ihm
    have hz1 : adaNAGRelaxedZ N ε qhF qhG qhX0 qhS0 (m + 1) = err1aZ (m + 1) := by
      rw [adaNAGRelaxedZ_succ, adaNAGZ_succ, hzm, hsm, hxm]
    have hx1 : adaNAGRelaxedX N ε qhF qhG qhX0 qhS0 (m + 1) = err1aX (m + 1) := by
      rw [adaNAGRelaxedX_succ, adaNAGX_succ, adaNAGRelaxedY_def, adaNAGY_def, hxm, hsm, hz1]
    have hL1 : adaNAGRelaxedL N ε qhF qhG qhX0 qhS0 m = err1aL m := by
      rw [adaNAGRelaxedL_def, adaNAGL_def, hxm, hx1]
    refine adaNAGState_ext hx1 hz1 ?_
    change adaNAGRelaxedS N ε qhF qhG qhX0 qhS0 (m + 1) = err1aS (m + 1)
    cases m with
    | zero => rw [adaNAGRelaxedS_one, adaNAGS_one, hL1]
    | succ r =>
      have hLz : err1aL (r + 1) = 0 := by
        rw [adaNAGL_def, stepLipEst_of_grad_eq ((qhG_of_le (qh_coord_zero qhS0 (r + 1)).1
          (qh_traj (r + 1) (by omega) (by omega)).1).trans (qhG_of_le
          (qh_coord_zero qhS0 (r + 2)).1 (qh_traj (r + 2) (by omega) hk).1).symm)]
      rw [adaNAGS_succ_succ, hLz, adaMinInv_zero, ← hsm]
      by_cases hlt : r + 1 < N
      · rw [adaNAGRelaxedS_succ_succ_of_lt ε _ _ _ _ hlt, hL1, hLz, adaMinInv_zero]
      · rw [adaNAGRelaxedS_succ_succ_of_ge ε _ _ _ _ (not_lt.mp hlt), hL1, hLz, adaMinInv_zero]

private theorem qh_f1200_gt :
    (5.5 * 1 / thetaSeq 1202 ^ 2) * (1399972001 : ℝ) < qhF (err1aX 1200) - qhF 0 ∧
      (22 * 1 / ((1200 : ℝ) + 4) ^ 2) * (1399972001 : ℝ) < qhF (err1aX 1200) - qhF 0 := by
  have h1 : thetaSeq 1202 ^ 2 * err1aX 1200 1 ≤
      (2.749 : ℝ) ^ 2 * (-43000) + err1aAntideriv ((1200 : ℕ) : ℝ) :=
    (qh_traj 1200 (by omega) le_rfl).2.2.2.trans
      (add_le_add le_rfl (err1a_sum_le_antideriv (k := 1200) (by omega)))
  have h2 : (2.749 : ℝ) ^ 2 * (-43000) + err1aAntideriv ((1200 : ℕ) : ℝ) < -9406073217 := by
    dsimp [err1aAntideriv]; norm_num
  have h3 : thetaSeq 1202 ^ 2 ≤ 378237.3001 := by
    have := thetaSeq_le_linear 1202; push_cast at this
    nlinarith [thetaSeq_pos 1202, show (0.505 * 1202 + 8 : ℝ) ^ 2 = 378237.3001 by norm_num]
  have hv_lt : err1aX 1200 1 < -24800 := by
    nlinarith [h1, h2, h3, sq_pos_of_pos (thetaSeq_pos 1202)]
  have hf_val : 24799 < qhF (err1aX 1200) - qhF 0 := by
    rw [adaNAGQuadHuber_properties.2.2.2.1, sub_zero, adaNAGQuadHuberF_def,
      (qh_coord_zero qhS0 1200).1, huberOneD_of_le_neg_one (by linarith)]; linarith
  have hpoly_lt : (22 * 1 / ((1200 : ℝ) + 4) ^ 2) * (1399972001 : ℝ) < 24799 := by norm_num
  have h4th : ((1200 : ℝ) + 4) ^ 2 ≤ 4 * thetaSeq 1202 ^ 2 := by
    have := half_add_two_le_thetaSeq 1202; push_cast at this
    have hlb : ((1200 : ℝ) + 4) / 2 ≤ thetaSeq 1202 := by linarith
    nlinarith [pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ ((1200 : ℝ) + 4) / 2) hlb 2]
  have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 22) (by norm_num) h4th
  rw [show (22 : ℝ) / (4 * thetaSeq 1202 ^ 2) = 5.5 * 1 / thetaSeq 1202 ^ 2 by ring,
    show (22 : ℝ) / ((1200 : ℝ) + 4) ^ 2 = 22 * 1 / ((1200 : ℝ) + 4) ^ 2 by ring] at hdiv
  exact ⟨((mul_le_mul_of_nonneg_right hdiv (by norm_num)).trans_lt hpoly_lt).trans hf_val,
    hpoly_lt.trans hf_val⟩

/-- **Counterexample to the literal `(0.14, 2)` constant in `thm:main_tight`**: on
`adaNAGQuadHuberF` over `EuclideanSpace ℝ (Fin 2)` with `x₀ = !₂[0, 1]` and `x₀Tilde = !₂[1, 1]`
(`L₀ = 1 / 100000`), `f (x 1200) - f 0` strictly exceeds `(5.5 / θ₁₂₀₂²) * R_lit` and
`(22 / (1200 + 4)²) * R_lit`. -/
theorem adaNAG_main_tight_counterexample :
    let f := adaNAGQuadHuberF; let g := adaNAGQuadHuberG
    let x₀ := adaNAGQuadHuberX0; let x₀Tilde := adaNAGQuadHuberX0Tilde
    let L₀ := initialGuessL0 g x₀ x₀Tilde; let s₀ := 0.4255 / L₀
    let R_lit := ‖x₀ - 0‖ ^ 2 + 0.14 * (1 / L₀) * (1 / L₀ - 2 / 1) * ‖g x₀‖ ^ 2
    ConvexOn ℝ univ f ∧ TauCeti.HasLipschitzGrad 1 f g ∧ IsMinOn f univ 0 ∧
      L₀ = 1 / 100000 ∧ ‖x₀ - 0‖ ^ 2 = 1 ∧ ‖g x₀‖ ^ 2 = 1 ∧
      (5.5 * 1 / thetaSeq 1202 ^ 2) * R_lit < f (adaNAGX f g x₀ s₀ 1200) - f 0 ∧
      (22 * 1 / ((1200 : ℝ) + 4) ^ 2) * R_lit < f (adaNAGX f g x₀ s₀ 1200) - f 0 := by
  intro f g x₀ x₀Tilde L₀ s₀ R_lit
  obtain ⟨hconv, hsmooth, hmin, _, hL0, hx0_sq, hg0_sq⟩ := adaNAGQuadHuber_properties
  refine ⟨hconv, hsmooth, hmin, hL0, hx0_sq, hg0_sq, ?_, ?_⟩ <;>
    · dsimp only [f, g, x₀, s₀, R_lit, L₀]; rw [hx0_sq, hg0_sq, hL0,
        show (1 : ℝ) + 0.14 * (1 / (1 / 100000)) * (1 / (1 / 100000) - 2 / 1) * 1 =
          1399972001 by norm_num]
      first | exact qh_f1200_gt.1 | exact qh_f1200_gt.2

/-- **Counterexample to the literal `(0.14, 2)` constant in `thm:adanag_local_smooth` and
`prop:adanag_local_smooth`**: for `3 ≤ N` and `0 < ε`, relaxed AdaNAG stays bounded in some
`closedBall 0 Rbar` where `g` is `1`-Lipschitz on `adaNAGLocalRegion x₀Tilde 0 Rbar`, matches
unrelaxed AdaNAG for `k ≤ 1200`, and violates both `(0.14, 2)` rate bounds at `k = 1200`. -/
theorem adaNAGRelaxed_local_smooth_counterexample {N : ℕ} (hN : 3 ≤ N) {ε : ℝ} (hε : 0 < ε) :
    let f := adaNAGQuadHuberF; let g := adaNAGQuadHuberG
    let x₀ := adaNAGQuadHuberX0; let x₀Tilde := adaNAGQuadHuberX0Tilde
    let L₀ := initialGuessL0 g x₀ x₀Tilde; let s₀ := 0.4255 / L₀
    let R_lit := ‖x₀ - 0‖ ^ 2 + 0.14 * (1 / L₀) * (1 / L₀ - 2 / 1) * ‖g x₀‖ ^ 2
    ConvexOn ℝ univ f ∧ IsLocallySmooth f g ∧ IsMinOn f univ 0 ∧ L₀ = 1 / 100000 ∧
      (∃ Rbar > 0, (∀ k : ℕ, adaNAGRelaxedX N ε f g x₀ s₀ k ∈ closedBall 0 Rbar) ∧
        ∀ u ∈ adaNAGLocalRegion x₀Tilde 0 Rbar, ∀ v ∈ adaNAGLocalRegion x₀Tilde 0 Rbar,
          ‖g u - g v‖ ≤ 1 * ‖u - v‖) ∧
      (∀ k : ℕ, k ≤ 1200 → adaNAGRelaxedIter N ε f g x₀ s₀ k = adaNAGIter f g x₀ s₀ k) ∧
      (5.5 * 1 / thetaSeq 1202 ^ 2) * R_lit < f (adaNAGRelaxedX N ε f g x₀ s₀ 1200) - f 0 ∧
      (22 * 1 / ((1200 : ℝ) + 4) ^ 2) * R_lit < f (adaNAGRelaxedX N ε f g x₀ s₀ 1200) - f 0 := by
  intro f g x₀ x₀Tilde L₀ s₀ R_lit
  obtain ⟨hconv, hsmooth, hmin, _, hL0, hx0_sq, hg0_sq⟩ := adaNAGQuadHuber_properties
  have hf := IsLocallySmooth.of_hasLipschitzGrad hsmooth
  have hs₀ : 0 < s₀ := by dsimp only [s₀, L₀, g, x₀, x₀Tilde]; rw [hL0]; norm_num
  obtain ⟨R0, _, _, hx_ball0⟩ := adaNAGRelaxed_boundedness_locally hN hε hconv hf x₀ hmin hs₀
  have heq (k : ℕ) (hk : k ≤ 1200) :
      adaNAGRelaxedIter N ε f g x₀ s₀ k = adaNAGIter f g x₀ s₀ k := by
    dsimp only [f, g, x₀, s₀, L₀]; rw [hL0]; exact adaNAGQuadHuber_relaxed_eq N ε hk
  refine ⟨hconv, hf, hmin, hL0, ⟨max R0 1, lt_of_lt_of_le zero_lt_one (le_max_right R0 1),
    fun k ↦ closedBall_subset_closedBall (le_max_left R0 1) (hx_ball0 k),
    fun u _ v _ ↦ hsmooth.lipschitz u v⟩, heq, ?_, ?_⟩ <;>
    · rw [adaNAGRelaxedX_def, congrArg (·.x) (heq 1200 le_rfl), ← adaNAGX_def]
      dsimp only [f, g, x₀, s₀, R_lit, L₀]; rw [hx0_sq, hg0_sq, hL0,
        show (1 : ℝ) + 0.14 * (1 / (1 / 100000)) * (1 / (1 / 100000) - 2 / 1) * 1 =
          1399972001 by norm_num]
      first | exact qh_f1200_gt.1 | exact qh_f1200_gt.2

end Erratum1a

section Erratum2a

/-- Piecewise convex quadratic `f(t)` on `ℝ` with slope jump from `1` to `10^6` at `c = 3 / 200`,
refuting the missing square root in `closedBall xStar Rbar` / `closedBall xStar (3 * Rbar)`. -/
def adaGDMissingSqrtF (t : ℝ) : ℝ :=
  if t ≤ 3 / 200 then t ^ 2 / 2
  else (3 / 200) ^ 2 / 2 + (3 / 200) * (t - 3 / 200) + ((10 : ℝ) ^ 6 / 2) * (t - 3 / 200) ^ 2
/-- Definitional unfolding of `adaGDMissingSqrtF`. -/
theorem adaGDMissingSqrtF_def (t : ℝ) :
    adaGDMissingSqrtF t = if t ≤ 3 / 200 then t ^ 2 / 2
      else (3 / 200) ^ 2 / 2 + (3 / 200) * (t - 3 / 200) +
        ((10 : ℝ) ^ 6 / 2) * (t - 3 / 200) ^ 2 := rfl
/-- Derivative `g(t)` of `adaGDMissingSqrtF`. -/
def adaGDMissingSqrtG (t : ℝ) : ℝ :=
  if t ≤ 3 / 200 then t else 3 / 200 + (10 : ℝ) ^ 6 * (t - 3 / 200)
/-- Definitional unfolding of `adaGDMissingSqrtG`. -/
theorem adaGDMissingSqrtG_def (t : ℝ) :
    adaGDMissingSqrtG t =
      if t ≤ 3 / 200 then t else 3 / 200 + (10 : ℝ) ^ 6 * (t - 3 / 200) := rfl

/-- **Counterexample to missing square root in `thm:gd`, `cor:adagd_1/k_rate`,
`lemma:gd_lyapunov_analysis`, and `lemma:gd_stepsize_lowerbound`**: on `ℝ` with
`f = adaGDMissingSqrtF`, `A = corAdagdA 1`, `B = corAdagdB 1`, `r = 1 / 4`, `x₀ = 1 / 50`, and
`x₀Tilde = 1 / 1000`, `g` is `1`-Lipschitz on
`closedBall 0 (3 * R̄) ∪ closedBall 0 (3 * |x₀Tilde|)`, yet `x₀ ∉ closedBall 0 R̄`,
`s₁ < r / 1`, `R < 0`, and `f(x₁) - f(0)` violates the rate bounds. -/
theorem adaGD_missing_sqrt_counterexample :
    let f := adaGDMissingSqrtF; let g := adaGDMissingSqrtG
    let A := corAdagdA 1; let B := corAdagdB 1; let r : ℝ := 1 / 4
    let x₀ : ℝ := 1 / 50; let x₀Tilde : ℝ := 1 / 1000
    let L₀ := initialGuessL0 g x₀ x₀Tilde; let s₀ := r * A 0 / L₀
    let Rbar := adaGDRbar B g s₀ x₀ 0; let R := adaGDConst B g s₀ 1 x₀ 0
    AdaGDAdmissible A B r ∧ ConvexOn ℝ univ f ∧ IsLocallySmooth f g ∧ IsMinOn f univ 0 ∧
      0 < L₀ ∧ Rbar < 1 / 1000 ∧
      (∀ u ∈ closedBall (0 : ℝ) (3 * Rbar) ∪ closedBall (0 : ℝ) (3 * ‖x₀Tilde - 0‖),
        ∀ v ∈ closedBall (0 : ℝ) (3 * Rbar) ∪ closedBall (0 : ℝ) (3 * ‖x₀Tilde - 0‖),
          ‖g u - g v‖ ≤ 1 * ‖u - v‖) ∧
      x₀ ∉ closedBall (0 : ℝ) Rbar ∧ adaGDS f g A B s₀ x₀ 1 < r / 1 ∧ R < 0 ∧
      (1 / (2 * r * A 1)) * R < f (adaGDX f g A B s₀ x₀ 1) - f 0 ∧
      (1 / (2 * ∑ i ∈ Finset.Icc 1 1, adaGDS f g A B s₀ x₀ i)) * R <
        (Finset.Icc 1 1).inf' (by simp) (fun i ↦ f (adaGDX f g A B s₀ x₀ i) - f 0) := by
  intro f g A B r x₀ x₀Tilde L₀ s₀ Rbar R
  have hAB : AdaGDAdmissible A B r :=
    (show r = corAdagdR 1 by rw [corAdagdR_def]; norm_num) ▸
      corAdagd_admissible zero_lt_one le_rfl
  obtain ⟨hsmooth, hconv⟩ := hasLipschitzGrad_oneD_of_sandwich (φ := f) (φ' := g)
    (L := (10 : ℝ) ^ 6) (by norm_num)
    (fun x y ↦ by
      dsimp [f, g]; rw [adaGDMissingSqrtF_def, adaGDMissingSqrtF_def, adaGDMissingSqrtG_def]
      split_ifs <;> constructor <;>
        nlinarith [sq_nonneg (y - x), sq_nonneg (3 / 200 - y), sq_nonneg (3 / 200 - x)])
    (fun x y ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; dsimp [g]
      rw [adaGDMissingSqrtG_def, adaGDMissingSqrtG_def]
      split_ifs <;> rw [abs_le] <;> constructor <;> cases abs_cases (x - y) <;> linarith)
  have hf := IsLocallySmooth.of_hasLipschitzGrad hsmooth
  have hmin : IsMinOn f univ 0 := fun t _ ↦ by
    rw [show f 0 = 0 by dsimp [f]; rw [adaGDMissingSqrtF_def]; norm_num]
    dsimp [f]; rw [adaGDMissingSqrtF_def]; split_ifs <;> nlinarith
  have hgx0 : g x₀ = 1000003 / 200 := by dsimp [g, x₀]; rw [adaGDMissingSqrtG_def]; norm_num
  have hL0 : L₀ = 5000014 / 19 := by
    dsimp [L₀]; rw [initialGuessL0_def, hgx0,
      show g x₀Tilde = 1 / 1000 by dsimp [g, x₀Tilde]; rw [adaGDMissingSqrtG_def]; norm_num]
    simp only [x₀, x₀Tilde, Real.norm_eq_abs]; norm_num
  have hA0 : A 0 = 3 := by dsimp [A]; rw [corAdagdA_def]; norm_num
  have hs0 : s₀ = 57 / 20000056 := by dsimp [s₀]; rw [hA0, hL0]; norm_num
  have hRbar : Rbar < 1 / 1000 := by
    dsimp [Rbar]; rw [adaGDRbar_def, show B 0 = 1 by dsimp [B]; rw [corAdagdB_def]; norm_num,
      hs0, hgx0]; simp only [x₀, sub_zero, Real.norm_eq_abs]; norm_num
  have hlip : ∀ u ∈ closedBall (0 : ℝ) (3 * Rbar) ∪ closedBall (0 : ℝ) (3 * ‖x₀Tilde - 0‖),
      ∀ v ∈ closedBall (0 : ℝ) (3 * Rbar) ∪ closedBall (0 : ℝ) (3 * ‖x₀Tilde - 0‖),
        ‖g u - g v‖ ≤ 1 * ‖u - v‖ := by
    have hm {z : ℝ} (hz : z ∈ closedBall (0 : ℝ) (3 * Rbar) ∪
        closedBall (0 : ℝ) (3 * ‖x₀Tilde - 0‖)) : z ≤ 3 / 200 := by
      rcases hz with h1 | h1 <;> rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h1
      · linarith [(abs_le.mp h1).2]
      · rw [show ‖x₀Tilde - 0‖ = 1 / 1000 by simp [x₀Tilde]] at h1; linarith [(abs_le.mp h1).2]
    intro u hu v hv; dsimp only [g]
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, adaGDMissingSqrtG_def, adaGDMissingSqrtG_def,
      ite_eq_left_iff.mpr fun h ↦ absurd (hm hu) h, ite_eq_left_iff.mpr fun h ↦ absurd (hm hv) h]
  have hR_neg : R < 0 := by
    have : 1 < (s₀ / 1) * ‖g x₀‖ ^ 2 := by rw [hs0, hgx0, Real.norm_eq_abs]; norm_num
    dsimp [R]; rw [adaGDConst_def]; linarith
  have := adaGDS_pos hconv hsmooth.hasFDerivAt hAB.A_pos hAB.B_pos
    (s₀ := s₀) (by rw [hs0]; norm_num) x₀ 1
  have := hAB.A_pos 1
  have : 0 ≤ f (adaGDX f g A B s₀ x₀ 1) - f 0 := sub_nonneg.mpr (hmin (mem_univ _))
  refine ⟨hAB, hconv, hf, hmin, by rw [hL0]; norm_num, hRbar, hlip,
    by rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le,
      show |(x₀ : ℝ)| = 1 / 50 by simp [x₀, abs_of_pos]]; linarith,
    by have h1 := adaGDS_succ_le_mul f g A B s₀ x₀ 0
       rw [adaGDS_zero, adaGDRatioS_zero, hA0] at h1; rw [hs0] at h1 ⊢; dsimp only [r]; linarith,
    hR_neg, by linarith [mul_neg_of_pos_of_neg (by positivity : 0 < 1 / (2 * r * A 1)) hR_neg],
    by simp only [Finset.Icc_self, Finset.sum_singleton, Finset.inf'_singleton]
       linarith [mul_neg_of_pos_of_neg (by positivity : 0 < 1 / (2 * adaGDS f g A B s₀ x₀ 1))
         hR_neg]⟩

end Erratum2a

section Erratum2b

/-- Parameter sequence `A_k = k + 3` for the Erratum 2b counterexample. -/
def adaGDMissingB1A (k : ℕ) : ℝ := (k : ℝ) + 3
/-- Definitional unfolding of `adaGDMissingB1A`. -/
theorem adaGDMissingB1A_def (k : ℕ) : adaGDMissingB1A k = (k : ℝ) + 3 := rfl
/-- Parameter sequence `B : ℕ → ℝ` (`0 ↦ 1`, `1 ↦ 100`, `k + 2 ↦ k + 3`). -/
def adaGDMissingB1B : ℕ → ℝ | 0 => 1 | 1 => 100 | k + 2 => (k : ℝ) + 3
/-- Value `adaGDMissingB1B 0 = 1`. -/
@[simp] theorem adaGDMissingB1B_zero : adaGDMissingB1B 0 = 1 := rfl
/-- Value `adaGDMissingB1B 1 = 100`. -/
@[simp] theorem adaGDMissingB1B_one : adaGDMissingB1B 1 = 100 := rfl
/-- Value `adaGDMissingB1B (k + 2) = k + 3`. -/
@[simp] theorem adaGDMissingB1B_succ_succ (k : ℕ) : adaGDMissingB1B (k + 2) = (k : ℝ) + 3 := rfl
/-- Definitional unfolding of `adaGDMissingB1B`. -/
theorem adaGDMissingB1B_def (k : ℕ) :
    adaGDMissingB1B k = match k with | 0 => 1 | 1 => 100 | m + 2 => (m : ℝ) + 3 := by
  cases k with | zero => rfl | succ m => cases m <;> rfl
/-- `1`-smooth convex Huber function on `ℝ` (`t^2 / 2` for `t ≤ 1`, `t - 1/2` for `t > 1`). -/
def adaGDMissingB1F (t : ℝ) : ℝ := if t ≤ 1 then t ^ 2 / 2 else t - 1 / 2
/-- Definitional unfolding of `adaGDMissingB1F`. -/
theorem adaGDMissingB1F_def (t : ℝ) :
    adaGDMissingB1F t = if t ≤ 1 then t ^ 2 / 2 else t - 1 / 2 := rfl
/-- Derivative `g(t) = min t 1` of `adaGDMissingB1F`. -/
def adaGDMissingB1G (t : ℝ) : ℝ := if t ≤ 1 then t else 1
/-- Definitional unfolding of `adaGDMissingB1G`. -/
theorem adaGDMissingB1G_def (t : ℝ) : adaGDMissingB1G t = if t ≤ 1 then t else 1 := rfl

/-- **Counterexample to omitting the `k = -1` case `B₁ ≤ A₀² - 1` of `ineq:gd_A_B_relation`**:
with `A = adaGDMissingB1A`, `B = adaGDMissingB1B`, and `r = 3 / 110`, all literal conditions of
`5_adagd.tex:45-54` hold while `B 1 ≤ A 0 ^ 2 - 1` fails, and on `adaGDMissingB1F` with
`x₀ = 3 / 2`, `x₀Tilde = 0` (`L₀ = 2 / 3`, `s₀ = 27 / 220`), we have `V₀ < V₁`. -/
theorem adaGD_missing_B1_cond_counterexample :
    let A := adaGDMissingB1A; let B := adaGDMissingB1B; let r : ℝ := 3 / 110
    let f := adaGDMissingB1F; let g := adaGDMissingB1G
    let x₀ : ℝ := 3 / 2; let x₀Tilde : ℝ := 0
    let L₀ := initialGuessL0 g x₀ x₀Tilde; let s₀ := r * A 0 / L₀
    (∀ k : ℕ, 0 < A k ∧ 0 < B k) ∧ 0 < r ∧ r ≤ 1 ∧
      (∀ k : ℕ, 1 ≤ (A k + 1) / A (k + 1)) ∧ (∀ k : ℕ, r ≤ adaGDRatioL A B k) ∧
      (∀ k : ℕ, B (k + 2) ≤ A (k + 1) ^ 2 / (A k + 1) - 1) ∧ ¬ (B 1 ≤ A 0 ^ 2 - 1) ∧
      ConvexOn ℝ univ f ∧ TauCeti.HasLipschitzGrad 1 f g ∧ IsMinOn f univ 0 ∧
      L₀ = 2 / 3 ∧ s₀ = 27 / 220 ∧ adaGDV f g A B s₀ x₀ 0 0 < adaGDV f g A B s₀ x₀ 0 1 := by
  intro A B r f g x₀ x₀Tilde L₀ s₀
  have hA_pos (k : ℕ) : 0 < A k := by dsimp [A]; rw [adaGDMissingB1A_def]; positivity
  have hB_pos (k : ℕ) : 0 < B k := by
    dsimp [B]; rcases k with _ | _ | n <;>
      [norm_num; norm_num; (rw [adaGDMissingB1B_succ_succ]; positivity)]
  have hratioL (k : ℕ) : r ≤ adaGDRatioL A B k := by
    rw [adaGDRatioL_def, show r = ((110 : ℝ) / 3)⁻¹ by norm_num]
    refine inv_anti₀ (add_pos (div_pos (hA_pos k) (hB_pos k))
      (div_pos (by linarith [hB_pos (k + 1)]) (hA_pos k))) ?_
    rcases k with _ | _ | n <;> [skip; skip; (
      have hid : A (n + 2) / B (n + 2) + (B (n + 3) + 1) / A (n + 2) =
          ((n : ℝ) + 5) / ((n : ℝ) + 3) + 1 := by
        dsimp [A, B]; simp only [adaGDMissingB1A_def]; push_cast
        field_simp [show (n : ℝ) + 5 ≠ 0 by positivity]; ring
      rw [hid, add_comm, ← le_sub_iff_add_le', div_le_iff₀ (by positivity : 0 < (n : ℝ) + 3)]
      nlinarith)]
    all_goals dsimp [A, B]; simp [adaGDMissingB1A_def]; norm_num
  obtain ⟨hsmooth, hconv⟩ := hasLipschitzGrad_oneD_of_sandwich (φ := f) (φ' := g) (L := 1)
    zero_le_one (fun x y ↦ by
      dsimp [f, g]; rw [adaGDMissingB1F_def, adaGDMissingB1F_def, adaGDMissingB1G_def]
      split_ifs <;> constructor <;> nlinarith [sq_nonneg (y - x), sq_nonneg (y - 1)])
    (fun x y ↦ by
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs]; dsimp [g]
      rw [adaGDMissingB1G_def, adaGDMissingB1G_def]
      split_ifs <;> rw [abs_le] <;> constructor <;> cases abs_cases (x - y) <;> linarith)
  have hf0 : f 0 = 0 := by dsimp [f]; rw [adaGDMissingB1F_def]; norm_num
  have hgx0 : g x₀ = 1 := by dsimp [g, x₀]; rw [adaGDMissingB1G_def]; norm_num
  have hL0 : L₀ = 2 / 3 := by
    dsimp [L₀]; rw [initialGuessL0_def, hgx0,
      show g x₀Tilde = 0 by dsimp [g, x₀Tilde]; rw [adaGDMissingB1G_def]; norm_num]
    simp [x₀, x₀Tilde]
  have hs0 : s₀ = 27 / 220 := by
    dsimp [s₀, A]; rw [hL0, adaGDMissingB1A_def]; norm_num
  have hx1 : adaGDX f g A B s₀ x₀ 1 = 303 / 220 := by
    rw [adaGDX_succ, adaGDX_zero, adaGDS_zero, hs0, hgx0]; norm_num
  have hgx1 : g (303 / 220) = 1 := by dsimp [g]; rw [adaGDMissingB1G_def]; norm_num
  have hs1 : adaGDS f g A B s₀ x₀ 1 = 9 / 220 := by
    rw [adaGDS_succ, adaGDS_zero, adaGDRatioS_zero, adaGDLStep_def, adaGDX_zero, hx1,
      stepLipEst_of_grad_eq (hgx0.trans hgx1.symm), adaMinInv_zero, hs0]
    dsimp [A]; rw [adaGDMissingB1A_def]; norm_num
  have hx2 : adaGDX f g A B s₀ x₀ 2 = 294 / 220 := by rw [adaGDX_succ, hx1, hs1, hgx1]; norm_num
  have hs2 : adaGDS f g A B s₀ x₀ 2 = 9 / 220 := by
    rw [adaGDS_succ, adaGDRatioS_succ, hs1, adaGDLStep_def, hx1, hx2,
      stepLipEst_of_grad_eq (hgx1.trans (show g (294 / 220) = 1 by
        dsimp [g]; rw [adaGDMissingB1G_def]; norm_num).symm), adaMinInv_zero]
    dsimp [A]; simp [adaGDMissingB1A_def]; norm_num
  refine ⟨fun k ↦ ⟨hA_pos k, hB_pos k⟩, by norm_num, by norm_num, fun k ↦ by
      rw [one_le_div (hA_pos (k + 1))]; dsimp [A]; rw [adaGDMissingB1A_def, adaGDMissingB1A_def]
      push_cast; linarith,
    hratioL, fun k ↦ by
      dsimp [A, B]; simp only [adaGDMissingB1A_def]; push_cast
      field_simp [show (k : ℝ) + 4 ≠ 0 by positivity]; ring_nf; exact le_rfl,
    by dsimp [A, B]; simp [adaGDMissingB1A_def]; norm_num, hconv, hsmooth, fun t _ ↦ by
      rw [hf0]; dsimp [f]; rw [adaGDMissingB1F_def]; split_ifs <;> [positivity; linarith],
    hL0, hs0, ?_⟩
  rw [adaGDV_def, adaGDV_def, adaGDX_zero, adaGDS_zero, Nat.zero_add, hx1, hx2, hs1, hs2, hs0,
    hf0, hgx0, hgx1, show f x₀ = 1 by dsimp [f, x₀]; rw [adaGDMissingB1F_def]; norm_num,
    show f (303 / 220) = 193 / 220 by dsimp [f]; rw [adaGDMissingB1F_def]; norm_num]
  dsimp [A, B]; simp [adaGDMissingB1A_def]; norm_num

end Erratum2b

end Papers.arxiv_2505_11670
