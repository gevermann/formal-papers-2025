module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengqi Lou, Guy Bresler, Ashwin Pananjady,
   "Efficient reductions from a Gaussian source with applications to statistical-computational
   tradeoffs", arXiv:2510.07250, https://arxiv.org/abs/2510.07250. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07250.NonlinearHermite

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.MemLp
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal

/-!
# Young–Hölder and Parameter Scaling Bounds (`arXiv:2510.07250`)

Supporting combinatorial/analytic bounds (`r_le_pow_div_lemma`, `thousand_mul_sq_le_pow`,
`eight_mul_le_five_pow`, `integrable_abs_hermiteFunc_mul`, `abs_hermiteFunc_mul_integral_le_one`,
`exp_sub_div_four_integral`, and `young_holder_link_integral`) for Claim 2 of Section 2.3 of
Lou, Bresler, and Pananjady (`arXiv:2510.07250`).
-/

@[expose] public section

noncomputable section

open Filter PaperLib MeasureTheory Polynomial ProbabilityTheory Set
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2510_07250

private lemma two_mul_add_two_le_pow_four (c : ℕ) : 2 * c * (c + 2) ≤ 4 ^ (c + 1) := by
  induction c with
  | zero => norm_num
  | succ c ih =>
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · norm_num
    · have h1 : 2 * (c + 1) * (c + 1 + 2) ≤ 4 * (2 * c * (c + 2)) := by nlinarith
      calc 2 * (c + 1) * (c + 1 + 2) ≤ 4 * (2 * c * (c + 2)) := h1
        _ ≤ 4 * 4 ^ (c + 1) := by gcongr
        _ = 4 ^ (c + 1 + 1) := by ring

/-- Order selection `r` and factorial/power comparison for Claim 2. -/
theorem r_le_pow_div_lemma (cLink N n : ℕ) (hN : constCLinkB cLink ≤ 2 * (N : ℝ) + 1)
    (hn : 2 * N + 2 ≤ n) :
    let r := Nat.floor ((n : ℝ) ^ ((2 * (1 + cLink) : ℝ)⁻¹) /
      (Real.exp 1 * max (cLink : ℝ) 1))
    16 * (cLink + 2) ≤ r ∧ 32 ≤ r ∧ 2 * cLink ≤ r ∧ 1 ≤ r ∧
      (r : ℝ) ^ r * ((cLink * r : ℕ) : ℝ) ^ (cLink * r) / (Real.sqrt (n : ℝ)) ^ r ≤
        Real.exp (1 + (cLink : ℝ)) *
          Real.exp (-((Real.exp 1)⁻¹ * (n : ℝ) ^ ((2 * (1 + cLink) : ℝ)⁻¹))) := by
  intro r
  let b : ℕ := 2 * (1 + cLink)
  have hbpos : (0 : ℝ) < (b : ℝ) := by positivity
  have he1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hm_ge : (1 : ℝ) ≤ max (cLink : ℝ) 1 := le_max_right _ _
  have hm_le : max (cLink : ℝ) 1 ≤ 1 + (cLink : ℝ) := max_le (by linarith) (by linarith)
  let Mr : ℝ := (n : ℝ) ^ ((b : ℝ)⁻¹) / (Real.exp 1 * max (cLink : ℝ) 1)
  have hn_ge : constCLinkB cLink ≤ (n : ℝ) :=
    hN.trans (by exact_mod_cast (by omega : 2 * N + 1 ≤ n))
  have hpi1 : (1 : ℝ) ≤ 32 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hn_pow : (2 * Real.exp 1) ^ (2 * b) * Real.exp ((b : ℝ) ^ 2) ≤ (n : ℝ) := by
    have h1 : (2 * Real.exp 1) ^ (2 * b) * Real.exp ((b : ℝ) ^ 2) ≤ constCLinkB cLink := by
      rw [constCLinkB_def]
      calc (2 * Real.exp 1) ^ (2 * b) * Real.exp ((b : ℝ) ^ 2)
          ≤ (32 * Real.pi ^ 2) * ((2 * Real.exp 1) ^ (2 * b) * Real.exp ((b : ℝ) ^ 2)) :=
            le_mul_of_one_le_left (by positivity) hpi1
        _ = 32 * Real.pi ^ 2 * (2 * Real.exp 1) ^ (4 * (1 + cLink)) *
              Real.exp (4 * (1 + cLink) ^ 2) := by
            dsimp only [b]; rw [show 2 * (2 * (1 + cLink)) = 4 * (1 + cLink) by ring]
            push_cast; ring_nf
    exact h1.trans hn_ge
  have hnb_ge : (2 * Real.exp 1) ^ 2 * Real.exp (b : ℝ) ≤ (n : ℝ) ^ ((b : ℝ)⁻¹) := by
    have h1 : ((2 * Real.exp 1) ^ 2 * Real.exp (b : ℝ)) ^ b ≤ (n : ℝ) := by
      rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul]
      calc (2 * Real.exp 1) ^ (2 * b) * Real.exp ((b : ℝ) * (b : ℝ))
          = (2 * Real.exp 1) ^ (2 * b) * Real.exp ((b : ℝ) ^ 2) := by congr 2; ring
        _ ≤ (n : ℝ) := hn_pow
    have h2 := Real.rpow_le_rpow (by positivity) h1 (inv_nonneg.mpr hbpos.le)
    rwa [← Real.rpow_natCast _ b, ← Real.rpow_mul (by positivity), mul_inv_cancel₀ hbpos.ne',
      Real.rpow_one] at h2
  have hMr_ge : ((16 * (cLink + 2) : ℕ) : ℝ) ≤ Mr := by
    have hsub : 4 * Real.exp 1 * Real.exp (b : ℝ) / max (cLink : ℝ) 1 ≤ Mr := by
      calc 4 * Real.exp 1 * Real.exp (b : ℝ) / max (cLink : ℝ) 1
          = ((2 * Real.exp 1) ^ 2 * Real.exp (b : ℝ)) / (Real.exp 1 * max (cLink : ℝ) 1) := by
            field_simp [(Real.exp_pos 1).ne', (by linarith : (0 : ℝ) < max (cLink : ℝ) 1).ne']
            ring
        _ ≤ Mr := by dsimp only [Mr]; gcongr
    refine le_trans ?_ hsub
    cases cLink with
    | zero =>
      have hmax : max ((0 : ℕ) : ℝ) 1 = 1 := by simp
      have he3 : (8 : ℝ) ≤ Real.exp 1 * Real.exp (b : ℝ) := by
        have hb2' : (b : ℝ) = 2 := by dsimp only [b]; norm_num
        rw [hb2', ← Real.exp_add, show (1 : ℝ) + 2 = 3 by norm_num]
        have h : (2 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ zero_le_two he1 3
        rw [← Real.exp_nat_mul] at h; norm_num at h; exact h
      rw [hmax, div_one]; push_cast; nlinarith
    | succ c =>
      have hc1 : 1 ≤ c + 1 := Nat.succ_pos c
      have hmax : max (((c + 1 : ℕ) : ℝ)) 1 = (c + 1 : ℕ) := max_eq_left (by exact_mod_cast hc1)
      have hexp_b : ((4 ^ ((c + 1) + 1) : ℕ) : ℝ) ≤ Real.exp (b : ℝ) := by
        have h1 : (2 : ℝ) ^ b ≤ (Real.exp 1) ^ b := pow_le_pow_left₀ zero_le_two he1 b
        rw [← Real.exp_nat_mul, mul_one] at h1
        refine le_trans ?_ h1
        dsimp only [b]; push_cast
        rw [show 2 * (1 + (c + 1)) = 2 * ((c + 1) + 1) by ring, pow_mul]
        norm_num
      have h2c : (2 * ((c + 1 : ℕ) : ℝ) * ((c + 1 + 2 : ℕ) : ℝ)) ≤ Real.exp (b : ℝ) := by
        have hnat : ((2 * (c + 1) * (c + 1 + 2) : ℕ) : ℝ) ≤ ((4 ^ ((c + 1) + 1) : ℕ) : ℝ) :=
          Nat.cast_le.mpr (two_mul_add_two_le_pow_four (c + 1))
        calc (2 * ((c + 1 : ℕ) : ℝ) * ((c + 1 + 2 : ℕ) : ℝ))
            = ((2 * (c + 1) * (c + 1 + 2) : ℕ) : ℝ) := by push_cast; ring
          _ ≤ ((4 ^ ((c + 1) + 1) : ℕ) : ℝ) := hnat
          _ ≤ Real.exp (b : ℝ) := hexp_b
      rw [hmax, le_div_iff₀ (by positivity)]
      push_cast at h2c ⊢; nlinarith [he1, h2c]
  have hMr_eq : Mr = (n : ℝ) ^ ((2 * (1 + cLink) : ℝ)⁻¹) /
      (Real.exp 1 * max (cLink : ℝ) 1) := by
    dsimp only [Mr, b]; push_cast; rfl
  have hr_ge : 16 * (cLink + 2) ≤ r := Nat.le_floor (hMr_eq ▸ hMr_ge)
  refine ⟨hr_ge, by omega, by omega, by omega, ?_⟩
  have hr_le : (r : ℝ) ≤ Mr := by
    rw [hMr_eq]; dsimp only [r]; exact Nat.floor_le (by positivity)
  have h1c_le : (max (cLink : ℝ) 1 * (r : ℝ)) ^ (1 + cLink) / Real.sqrt (n : ℝ) ≤
      Real.exp (-(1 + (cLink : ℝ))) := by
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hmul : max (cLink : ℝ) 1 * (r : ℝ) ≤ (n : ℝ) ^ ((b : ℝ)⁻¹) / Real.exp 1 := by
      calc max (cLink : ℝ) 1 * (r : ℝ) ≤ max (cLink : ℝ) 1 * Mr := by gcongr
        _ = (n : ℝ) ^ ((b : ℝ)⁻¹) / Real.exp 1 := by
            dsimp [Mr]; field_simp [(by linarith : (0 : ℝ) < max (cLink : ℝ) 1).ne']
    have hpow := pow_le_pow_left₀ (by positivity) hmul (1 + cLink)
    have hrpow : ((n : ℝ) ^ ((b : ℝ)⁻¹)) ^ (1 + cLink) = Real.sqrt (n : ℝ) := by
      rw [← Real.rpow_natCast _ (1 + cLink), ← Real.rpow_mul hn0.le, Real.sqrt_eq_rpow]
      congr 1; dsimp [b]; push_cast; field_simp
    rw [div_pow, hrpow, ← Real.exp_nat_mul, mul_one] at hpow
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hn0)]
    calc (max (cLink : ℝ) 1 * (r : ℝ)) ^ (1 + cLink)
        ≤ Real.sqrt (n : ℝ) / Real.exp ((1 + cLink : ℕ) : ℝ) := hpow
      _ = Real.exp (-(1 + (cLink : ℝ))) * Real.sqrt (n : ℝ) := by
          rw [Real.exp_neg]; push_cast; ring
  have hnum : (r : ℝ) ^ r * ((cLink * r : ℕ) : ℝ) ^ (cLink * r) ≤
      ((max (cLink : ℝ) 1 * (r : ℝ)) ^ (1 + cLink)) ^ r := by
    have h1 : (r : ℝ) ≤ max (cLink : ℝ) 1 * (r : ℝ) := le_mul_of_one_le_left (by positivity) hm_ge
    have h2 : ((cLink * r : ℕ) : ℝ) ≤ max (cLink : ℝ) 1 * (r : ℝ) := by
      push_cast; gcongr; exact le_max_left _ _
    calc (r : ℝ) ^ r * ((cLink * r : ℕ) : ℝ) ^ (cLink * r)
        ≤ (max (cLink : ℝ) 1 * (r : ℝ)) ^ r * (max (cLink : ℝ) 1 * (r : ℝ)) ^ (cLink * r) := by
          gcongr
      _ = (max (cLink : ℝ) 1 * (r : ℝ)) ^ ((1 + cLink) * r) := by
          rw [← pow_add]; congr 1; ring
      _ = ((max (cLink : ℝ) 1 * (r : ℝ)) ^ (1 + cLink)) ^ r := by rw [pow_mul]
  have hr_gt : Mr - 1 < (r : ℝ) := by
    rw [hMr_eq]; dsimp only [r]
    linarith [Nat.lt_floor_add_one
      ((n : ℝ) ^ ((2 * (1 + cLink) : ℝ)⁻¹) / (Real.exp 1 * max (cLink : ℝ) 1))]
  have hexp_r : Real.exp (-(1 + (cLink : ℝ)) * (r : ℝ)) ≤ Real.exp (1 + (cLink : ℝ)) *
      Real.exp (-((Real.exp 1)⁻¹ * (n : ℝ) ^ ((2 * (1 + cLink) : ℝ)⁻¹))) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1c0 : (0 : ℝ) < 1 + (cLink : ℝ) := by positivity
    have hMr_prod : (Real.exp 1)⁻¹ * (n : ℝ) ^ ((b : ℝ)⁻¹) ≤ (1 + (cLink : ℝ)) * Mr := by
      dsimp only [Mr]
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      calc (Real.exp 1)⁻¹ * (n : ℝ) ^ ((b : ℝ)⁻¹) * (Real.exp 1 * max (cLink : ℝ) 1)
          = (Real.exp 1 * (Real.exp 1)⁻¹) * max (cLink : ℝ) 1 * (n : ℝ) ^ ((b : ℝ)⁻¹) := by ring
        _ ≤ 1 * (1 + (cLink : ℝ)) * (n : ℝ) ^ ((b : ℝ)⁻¹) := by
            rw [mul_inv_cancel₀ (Real.exp_pos 1).ne']; gcongr
        _ = (1 + (cLink : ℝ)) * (n : ℝ) ^ ((b : ℝ)⁻¹) := by ring
    have hb_eq : (b : ℝ) = 2 * (1 + (cLink : ℝ)) := by dsimp only [b]; push_cast; ring
    rw [← hb_eq]
    nlinarith
  calc (r : ℝ) ^ r * ((cLink * r : ℕ) : ℝ) ^ (cLink * r) / (Real.sqrt (n : ℝ)) ^ r
      ≤ ((max (cLink : ℝ) 1 * (r : ℝ)) ^ (1 + cLink)) ^ r / (Real.sqrt (n : ℝ)) ^ r := by gcongr
    _ = ((max (cLink : ℝ) 1 * (r : ℝ)) ^ (1 + cLink) / Real.sqrt (n : ℝ)) ^ r := by rw [div_pow]
    _ ≤ (Real.exp (-(1 + (cLink : ℝ)))) ^ r := pow_le_pow_left₀ (by positivity) h1c_le r
    _ = Real.exp (-(1 + (cLink : ℝ)) * (r : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ _ := hexp_r

/-- Polynomial-vs-exponential bound `1000 * r^2 ≤ (8/5)^r` for `r ≥ 32`. -/
theorem thousand_mul_sq_le_pow : ∀ r : ℕ, 32 ≤ r → 1000 * (r : ℝ) ^ 2 ≤ (8 / 5 : ℝ) ^ r := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    have h5 : (10 : ℝ) ≤ (8 / 5 : ℝ) ^ 5 := by norm_num
    have h30 : (10 ^ 6 : ℝ) ≤ (8 / 5 : ℝ) ^ 30 := by
      rw [show (30 : ℕ) = 5 * 6 by norm_num, pow_mul]
      exact pow_le_pow_left₀ (by norm_num) h5 6
    calc 1000 * ((32 : ℕ) : ℝ) ^ 2 ≤ 10 ^ 6 * (8 / 5 : ℝ) ^ 2 := by norm_num
      _ ≤ (8 / 5 : ℝ) ^ 30 * (8 / 5 : ℝ) ^ 2 := by gcongr
      _ = (8 / 5 : ℝ) ^ 32 := by ring
  | succ r hr ih =>
    push_cast
    have hr32 : (32 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    calc 1000 * ((r : ℝ) + 1) ^ 2 ≤ (8 / 5 : ℝ) * (1000 * (r : ℝ) ^ 2) := by nlinarith
      _ ≤ (8 / 5 : ℝ) * (8 / 5 : ℝ) ^ r := by gcongr
      _ = (8 / 5 : ℝ) ^ (r + 1) := by rw [pow_succ']

/-- Linear-vs-exponential bound `8 * r ≤ 5^r` for `r ≥ 2`. -/
theorem eight_mul_le_five_pow : ∀ r : ℕ, 2 ≤ r → 8 * (r : ℝ) ≤ (5 : ℝ) ^ r := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih =>
    push_cast
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    calc 8 * ((r : ℝ) + 1) ≤ 5 * (8 * (r : ℝ)) := by nlinarith
      _ ≤ 5 * (5 : ℝ) ^ r := by gcongr
      _ = (5 : ℝ) ^ (r + 1) := by rw [pow_succ']

/-- Integrability of `|ψ_i * ψ_j|` over `ℝ`. -/
theorem integrable_abs_hermiteFunc_mul (i j : ℕ) :
    Integrable (fun x : ℝ ↦
      |TauCeti.hermiteFunction i x * TauCeti.hermiteFunction j x|) volume := by
  have hi := (TauCeti.memLp_two_hermiteFunction i).integrable_sq
  have hj := (TauCeti.memLp_two_hermiteFunction j).integrable_sq
  refine ((hi.add hj).div_const 2).mono' ((TauCeti.continuous_hermiteFunction i).mul
    (TauCeti.continuous_hermiteFunction j)).abs.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul]
  dsimp only [Pi.add_apply, Pi.div_apply]
  nlinarith [sq_nonneg (|TauCeti.hermiteFunction i x| - |TauCeti.hermiteFunction j x|),
    sq_abs (TauCeti.hermiteFunction i x), sq_abs (TauCeti.hermiteFunction j x)]

/-- Cauchy–Schwarz bound `∫ |ψ_i * ψ_j| ≤ 1`. -/
theorem abs_hermiteFunc_mul_integral_le_one (i j : ℕ) :
    ∫ x : ℝ, |TauCeti.hermiteFunction i x * TauCeti.hermiteFunction j x| ≤ 1 := by
  have hi : Integrable (fun x : ℝ ↦ TauCeti.hermiteFunction i x ^ 2) volume :=
    (TauCeti.memLp_two_hermiteFunction i).integrable_sq
  have hj : Integrable (fun x : ℝ ↦ TauCeti.hermiteFunction j x ^ 2) volume :=
    (TauCeti.memLp_two_hermiteFunction j).integrable_sq
  have h1 : ∫ x : ℝ, TauCeti.hermiteFunction i x ^ 2 = 1 := by
    simp_rw [sq]; rw [TauCeti.integral_hermiteFunction_mul_hermiteFunction i i, ite_eq_left rfl]
  have h2 : ∫ x : ℝ, TauCeti.hermiteFunction j x ^ 2 = 1 := by
    simp_rw [sq]; rw [TauCeti.integral_hermiteFunction_mul_hermiteFunction j j, ite_eq_left rfl]
  calc ∫ x : ℝ, |TauCeti.hermiteFunction i x * TauCeti.hermiteFunction j x|
      ≤ ∫ x : ℝ, (TauCeti.hermiteFunction i x ^ 2 + TauCeti.hermiteFunction j x ^ 2) / 2 := by
        refine integral_mono (integrable_abs_hermiteFunc_mul i j) ((hi.add hj).div_const 2)
          fun x ↦ ?_
        rw [abs_mul]
        nlinarith [sq_nonneg (|TauCeti.hermiteFunction i x| - |TauCeti.hermiteFunction j x|),
          sq_abs (TauCeti.hermiteFunction i x), sq_abs (TauCeti.hermiteFunction j x)]
    _ = 1 := by rw [integral_div, integral_add hi hj, h1, h2]; norm_num

/-- Gaussian integral `∫ exp(-((y - μ)^2 / 4)) dy = 2√π`. -/
theorem exp_sub_div_four_integral (μ : ℝ) :
    Integrable (fun y : ℝ ↦ Real.exp (-((y - μ) ^ 2 / 4))) volume ∧
      (∫ y : ℝ, Real.exp (-((y - μ) ^ 2 / 4))) = 2 * Real.sqrt Real.pi := by
  have heq : (fun y : ℝ ↦ Real.exp (-((y - μ) ^ 2 / 4))) =
      fun y ↦ Real.exp (-(1 / 4 : ℝ) * (y - μ) ^ 2) := funext fun y ↦ by congr 1; ring
  have hi := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).comp_sub_right μ
  refine ⟨heq ▸ hi, ?_⟩
  rw [heq, integral_sub_right_eq_self (fun t : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * t ^ 2)) μ,
    integral_gaussian (1 / 4 : ℝ),
    show Real.pi / (1 / 4 : ℝ) = (2 : ℝ) ^ 2 * Real.pi by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]

/-- Young–Hölder bound on weighted link-derivative Hermite integrals. -/
theorem young_holder_link_integral {f : ℝ → ℝ} {cLink : ℕ} {cTildeLink τ θ : ℝ}
    (hLink : LinkAssumptions f cLink cTildeLink) (hθ : 2 * Real.sqrt 2 * max 1 |θ| ≤ τ)
    {m r nr : ℕ} (hm : 1 ≤ m) (hmr : m ≤ r) (hr2c : 2 * cLink ≤ r) :
    let d := (m + cLink) / (cLink + 1)
    let m' := m + d
    let p : ℝ := (m' : ℝ) / (m : ℝ)
    let q : ℝ := (m' : ℝ) / (d : ℝ)
    let S : ℝ → ℝ := fun x ↦ ∑ j ∈ Finset.Icc 1 m,
      |iteratedDeriv j f ((θ + Real.sqrt 2 * x) / τ)| / (cTildeLink ^ j * (j ! : ℝ))
    1 ≤ q ∧ q ≤ (cLink : ℝ) + 2 ∧ 0 < p ∧ 1 / p + 1 / q = 1 ∧
      Integrable (fun x : ℝ ↦ S x ^ m * Real.exp (-(x ^ 2 / (2 * p))) *
        |TauCeti.hermiteFunction nr x|) volume ∧
      (∫ x : ℝ, S x ^ m * Real.exp (-(x ^ 2 / (2 * p))) * |TauCeti.hermiteFunction nr x|) ≤
        Real.sqrt (2 * Real.pi) * (Real.exp 2) ^ m *
          ((cLink * r : ℕ) : ℝ) ^ (cLink * r) := by
  intro d m' p q S
  have hcT : 0 < cTildeLink := hLink.cTildePos
  have hd_pos : 1 ≤ d := Nat.div_pos (by omega) (by omega)
  have hd_le_m : d ≤ m := Nat.div_le_of_le_mul (by nlinarith)
  have hm_le_d : m ≤ d * (cLink + 1) := by
    have hlt := Nat.lt_div_mul_add (by omega : 0 < cLink + 1) (a := m + cLink)
    change m + cLink < d * (cLink + 1) + (cLink + 1) at hlt; omega
  have hpq : p.HolderConjugate q := by
    refine Real.holderConjugate_iff.mpr ⟨?_, ?_⟩
    · dsimp only [p]; rw [one_lt_div (by positivity)]; exact_mod_cast (by omega : m < m')
    · dsimp only [p, q]; field_simp [show (m' : ℝ) ≠ 0 by positivity]
      push_cast [m']; ring
  have hq2 : 2 ≤ q := by
    dsimp only [q]; rw [le_div_iff₀ (by positivity)]; exact_mod_cast (by omega : 2 * d ≤ m')
  have hq_ub : q ≤ (cLink : ℝ) + 2 := by
    dsimp only [q]; rw [div_le_iff₀ (by positivity)]
    have hle : m + d ≤ ((cLink : ℕ) + 2) * d := by nlinarith
    exact_mod_cast hle
  have hp0 : 0 < p := hpq.pos
  have h1pq : 1 / p + 1 / q = 1 := by simpa only [one_div] using hpq.inv_add_inv_eq_one
  refine ⟨by linarith, hq_ub, hp0, h1pq, ?_⟩
  let S' : ℝ → ℝ := fun x ↦ ∑ j ∈ Finset.Icc 1 m',
    |iteratedDeriv j f ((θ + Real.sqrt 2 * x) / τ)| / (cTildeLink ^ j * (j ! : ℝ))
  let MA : ℝ := Real.sqrt (2 * Real.pi) * (((cLink * m')! : ℕ) : ℝ)
  have hMA1 : 1 ≤ MA := one_le_mul_of_one_le_of_one_le
    (Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three]))
    (by exact_mod_cast Nat.factorial_pos _)
  have hMA0 : 0 < MA := by linarith
  have hSA_int : Integrable (fun x : ℝ ↦ S' x ^ m' * Real.exp (-(x ^ 2 / 2))) volume := by
    have h1 := (hLink.derivIntegrable m' θ τ (by omega) hθ).const_mul (Real.sqrt (2 * Real.pi))
    refine h1.congr (ae_of_all _ fun t ↦ ?_)
    have hsq : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    dsimp only [S']; field_simp [hsq]
  have hSA_le : (∫ x : ℝ, S' x ^ m' * Real.exp (-(x ^ 2 / 2))) ≤ MA := by
    have h1 := (hLink.derivBound m' θ τ (by omega) hθ)
    have h2 : (∫ x : ℝ, S' x ^ m' * Real.exp (-(x ^ 2 / 2))) =
        Real.sqrt (2 * Real.pi) * ∫ x : ℝ, S' x ^ m' *
          (Real.exp (-(x ^ 2 / 2)) / Real.sqrt (2 * Real.pi)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      have hsq : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hsq]
    rw [h2]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hA_eq : ∀ x : ℝ, (S x ^ m * Real.exp (-(x ^ 2 / (2 * p)))) ^ p =
      S x ^ m' * Real.exp (-(x ^ 2 / 2)) := fun x ↦ by
    have hS0 : 0 ≤ S x := Finset.sum_nonneg fun _ _ ↦ by positivity
    rw [Real.mul_rpow (pow_nonneg hS0 m) (Real.exp_pos _).le, ← Real.rpow_natCast (S x) m,
      ← Real.rpow_mul hS0, ← Real.exp_mul, ← Real.rpow_natCast (S x) m']
    have hmp : (m : ℝ) * p = (m' : ℝ) := by dsimp [p]; field_simp
    have hep : -(x ^ 2 / (2 * p)) * p = -(x ^ 2 / 2) := by field_simp [hp0.ne']
    rw [hmp, hep]
  have hS_cont : Continuous S := by
    have hd : ∀ j : ℕ, Continuous fun x : ℝ ↦
        |iteratedDeriv j f ((θ + Real.sqrt 2 * x) / τ)| / (cTildeLink ^ j * (j ! : ℝ)) := fun j ↦
      ((hLink.smooth.continuous_iteratedDeriv j (by simp)).comp (by fun_prop)).abs.div_const _
    dsimp only [S]; fun_prop
  have hAp_int : Integrable (fun x : ℝ ↦ (S x ^ m * Real.exp (-(x ^ 2 / (2 * p)))) ^ p) volume := by
    refine hSA_int.mono' (((hS_cont.pow m).mul (by fun_prop)).rpow_const
        (fun _ ↦ Or.inr hp0.le)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), hA_eq]
    have hS_le : S x ≤ S' x := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right (by omega)) fun _ _ _ ↦ by positivity
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity)
      hS_le m') (Real.exp_pos _).le
  have hBq_int : Integrable (fun x : ℝ ↦ |TauCeti.hermiteFunction nr x| ^ q) volume := by
    have hpsi := (TauCeti.memLp_two_hermiteFunction nr).integrable_sq
    refine hpsi.mono' ((TauCeti.continuous_hermiteFunction nr).abs.rpow_const
      (fun _ ↦ Or.inr (by linarith))).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    calc |TauCeti.hermiteFunction nr x| ^ q
        ≤ |TauCeti.hermiteFunction nr x| ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _)
            (Real.abs_hermiteFunction_le_one nr x) (by linarith) hq2
      _ = TauCeti.hermiteFunction nr x ^ 2 := by rw [Real.rpow_two, sq_abs]
  have hBq_le : (∫ x : ℝ, |TauCeti.hermiteFunction nr x| ^ q) ≤ 1 := by
    have hpsi := (TauCeti.memLp_two_hermiteFunction nr).integrable_sq
    have h1 : ∫ x : ℝ, TauCeti.hermiteFunction nr x ^ 2 = 1 := by
      simp_rw [sq]; rw [TauCeti.integral_hermiteFunction_mul_hermiteFunction nr nr, ite_eq_left rfl]
    refine (integral_mono hBq_int hpsi fun x ↦ ?_).trans_eq h1
    calc |TauCeti.hermiteFunction nr x| ^ q
        ≤ |TauCeti.hermiteFunction nr x| ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _)
            (Real.abs_hermiteFunction_le_one nr x) (by linarith) hq2
      _ = TauCeti.hermiteFunction nr x ^ 2 := by rw [Real.rpow_two, sq_abs]
  let α : ℝ := MA ^ ((p * q)⁻¹)
  have hα0 : 0 < α := Real.rpow_pos_of_pos hMA0 _
  have hαp : α ^ p = MA ^ (q⁻¹) := by
    rw [← Real.rpow_mul hMA0.le]; congr 1; field_simp [hp0.ne', (by linarith : 0 < q).ne']
  have hαq : α ^ q = MA ^ (p⁻¹) := by
    rw [← Real.rpow_mul hMA0.le]; congr 1; field_simp [hp0.ne', (by linarith : 0 < q).ne']
  have hdom_int : Integrable (fun x : ℝ ↦
      ((S x ^ m * Real.exp (-(x ^ 2 / (2 * p)))) ^ p / α ^ p) / p +
      (α ^ q * |TauCeti.hermiteFunction nr x| ^ q) / q) volume :=
    ((hAp_int.div_const _).div_const _).add ((hBq_int.const_mul _).div_const _)
  have hmeas : Continuous (fun x : ℝ ↦ S x ^ m * Real.exp (-(x ^ 2 / (2 * p))) *
      |TauCeti.hermiteFunction nr x|) :=
    ((hS_cont.pow m).mul (by fun_prop)).mul (TauCeti.continuous_hermiteFunction nr).abs
  have hpt : ∀ x : ℝ, S x ^ m * Real.exp (-(x ^ 2 / (2 * p))) * |TauCeti.hermiteFunction nr x| ≤
      ((S x ^ m * Real.exp (-(x ^ 2 / (2 * p)))) ^ p / α ^ p) / p +
      (α ^ q * |TauCeti.hermiteFunction nr x| ^ q) / q := fun x ↦ by
    have hS0 : 0 ≤ S x := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hA0 : 0 ≤ S x ^ m * Real.exp (-(x ^ 2 / (2 * p))) :=
      mul_nonneg (pow_nonneg hS0 m) (Real.exp_pos _).le
    have hy := Real.young_inequality_of_nonneg (div_nonneg hA0 hα0.le)
      (mul_nonneg hα0.le (abs_nonneg (TauCeti.hermiteFunction nr x))) hpq
    rw [Real.div_rpow hA0 hα0.le,
      Real.mul_rpow hα0.le (abs_nonneg (TauCeti.hermiteFunction nr x))] at hy
    have hmul_eq : S x ^ m * Real.exp (-(x ^ 2 / (2 * p))) * |TauCeti.hermiteFunction nr x| =
        (S x ^ m * Real.exp (-(x ^ 2 / (2 * p))) / α) *
          (α * |TauCeti.hermiteFunction nr x|) := by
      field_simp [hα0.ne']
    rw [hmul_eq]
    exact hy
  have hint : Integrable (fun x : ℝ ↦ S x ^ m * Real.exp (-(x ^ 2 / (2 * p))) *
      |TauCeti.hermiteFunction nr x|) volume :=
    hdom_int.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact hpt x)
  refine ⟨hint, ?_⟩
  have hAp_le : (∫ x : ℝ, (S x ^ m * Real.exp (-(x ^ 2 / (2 * p)))) ^ p) ≤ MA := by
    refine (integral_mono hAp_int hSA_int fun x ↦ ?_).trans hSA_le
    rw [hA_eq]
    have hS_le : S x ≤ S' x := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right (by omega)) fun _ _ _ ↦ by positivity
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity)
      hS_le m') (Real.exp_pos _).le
  have hMA_int_le : (∫ x : ℝ, S x ^ m * Real.exp (-(x ^ 2 / (2 * p))) *
      |TauCeti.hermiteFunction nr x|) ≤ MA ^ (p⁻¹) := by
    calc (∫ x : ℝ, S x ^ m * Real.exp (-(x ^ 2 / (2 * p))) * |TauCeti.hermiteFunction nr x|)
        ≤ ∫ x : ℝ, ((S x ^ m * Real.exp (-(x ^ 2 / (2 * p)))) ^ p / α ^ p) / p +
            (α ^ q * |TauCeti.hermiteFunction nr x| ^ q) / q :=
          integral_mono hint hdom_int hpt
      _ = ((∫ x : ℝ, (S x ^ m * Real.exp (-(x ^ 2 / (2 * p)))) ^ p) / α ^ p) / p +
            (α ^ q * (∫ x : ℝ, |TauCeti.hermiteFunction nr x| ^ q)) / q := by
          rw [integral_add ((hAp_int.div_const _).div_const _) ((hBq_int.const_mul _).div_const _),
            integral_div, integral_div, integral_div, integral_const_mul]
      _ ≤ (MA / α ^ p) / p + (α ^ q * 1) / q := by gcongr
      _ = MA ^ (p⁻¹) := by
          rw [hαp, hαq, mul_one]
          nth_rw 1 [← Real.rpow_one MA]
          rw [← Real.rpow_sub hMA0, show (1 : ℝ) - q⁻¹ = p⁻¹ by linarith [hpq.inv_add_inv_eq_one]]
          calc MA ^ p⁻¹ / p + MA ^ p⁻¹ / q = MA ^ p⁻¹ * (1 / p + 1 / q) := by ring
            _ = MA ^ p⁻¹ := by rw [h1pq, mul_one]
  have hMA_pow : MA ^ (p⁻¹) ≤ Real.sqrt (2 * Real.pi) * (Real.exp 2) ^ m *
      ((cLink * r : ℕ) : ℝ) ^ (cLink * r) := by
    have hp_inv_le : p⁻¹ ≤ 1 := by
      dsimp only [p]; rw [inv_div, div_le_one (by positivity)]; exact_mod_cast (by omega : m ≤ m')
    have hpi_le : (Real.sqrt (2 * Real.pi)) ^ p⁻¹ ≤ Real.sqrt (2 * Real.pi) :=
      Real.rpow_le_self_of_one_le (Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])) hp_inv_le
    have hfac_le : (((cLink * m')! : ℕ) : ℝ) ^ p⁻¹ ≤ ((cLink * m' : ℕ) : ℝ) ^ (cLink * m) := by
      rcases Nat.eq_zero_or_pos cLink with rfl | hc_pos
      · simp
      · have hfc : (((cLink * m')! : ℕ) : ℝ) ≤ ((cLink * m' : ℕ) : ℝ) ^ (cLink * m') := by
          exact_mod_cast Nat.factorial_le_pow (cLink * m')
        have h1 := Real.rpow_le_rpow (by positivity) hfc (inv_nonneg.mpr hp0.le)
        rw [← Real.rpow_natCast _ (cLink * m'), ← Real.rpow_mul (by positivity)] at h1
        have hexp_eq : ((cLink * m' : ℕ) : ℝ) * p⁻¹ = ((cLink * m : ℕ) : ℝ) := by
          dsimp only [p]; rw [inv_div]; push_cast
          field_simp [show (m' : ℝ) ≠ 0 by positivity]
        rw [hexp_eq, Real.rpow_natCast] at h1
        exact h1
    have hcm'_le : ((cLink * m' : ℕ) : ℝ) ^ (cLink * m) ≤
        (Real.exp 2) ^ m * ((cLink * r : ℕ) : ℝ) ^ (cLink * r) := by
      rcases Nat.eq_zero_or_pos cLink with rfl | hc_pos
      · simp only [zero_mul, CharP.cast_eq_zero, pow_zero, mul_one]
        exact one_le_pow₀ (Real.one_le_exp (by norm_num))
      · have hcr1 : (1 : ℝ) ≤ ((cLink * r : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_pos hc_pos (by omega)
        by_cases hcm : cLink ≤ m
        · have hdc : d * cLink ≤ 2 * m := by
            have h1 : d * (cLink + 1) ≤ m + cLink := Nat.div_mul_le_self _ _
            nlinarith
          have hcm'_ub : ((cLink * m' : ℕ) : ℝ) ≤
              (1 + 2 / (cLink : ℝ)) * ((cLink * m : ℕ) : ℝ) := by
            have hnat : cLink * m' ≤ cLink * m + 2 * m := by dsimp [m']; nlinarith
            have hreal : ((cLink * m' : ℕ) : ℝ) ≤ ((cLink * m + 2 * m : ℕ) : ℝ) := by
              exact_mod_cast hnat
            refine hreal.trans_eq ?_
            push_cast; field_simp [show (cLink : ℝ) ≠ 0 by positivity]
          have h12e : ((1 + 2 / (cLink : ℝ)) ^ cLink) ^ m ≤ (Real.exp 2) ^ m := by
            refine pow_le_pow_left₀ (by positivity) ?_ m
            calc (1 + 2 / (cLink : ℝ)) ^ cLink ≤ (Real.exp (2 / (cLink : ℝ))) ^ cLink :=
                  pow_le_pow_left₀ (by positivity)
                    (by linarith [Real.add_one_le_exp (2 / (cLink : ℝ))]) _
              _ = Real.exp 2 := by
                  rw [← Real.exp_nat_mul]; congr 1
                  field_simp [show (cLink : ℝ) ≠ 0 by positivity]
          calc ((cLink * m' : ℕ) : ℝ) ^ (cLink * m)
              ≤ ((1 + 2 / (cLink : ℝ)) * ((cLink * m : ℕ) : ℝ)) ^ (cLink * m) :=
                pow_le_pow_left₀ (by positivity) hcm'_ub _
            _ = ((1 + 2 / (cLink : ℝ)) ^ cLink) ^ m * ((cLink * m : ℕ) : ℝ) ^ (cLink * m) := by
                rw [mul_pow, mul_comm cLink m, pow_mul]; ring
            _ ≤ (Real.exp 2) ^ m * ((cLink * r : ℕ) : ℝ) ^ (cLink * r) := by
                gcongr
                exact (pow_le_pow_left₀ (by positivity)
                  (by exact_mod_cast Nat.mul_le_mul_left cLink hmr) _).trans
                  (pow_le_pow_right₀ hcr1 (Nat.mul_le_mul_left cLink hmr))
        · have hd1 : d = 1 := by
            have h1 : m + cLink < (cLink + 1) * 2 := by omega
            have h2 : (m + cLink) / (cLink + 1) < 2 := Nat.div_lt_of_lt_mul h1
            change d < 2 at h2; omega
          have hm'_le_r : m' ≤ r := by dsimp [m']; omega
          calc ((cLink * m' : ℕ) : ℝ) ^ (cLink * m)
              ≤ ((cLink * r : ℕ) : ℝ) ^ (cLink * m) :=
                pow_le_pow_left₀ (by positivity)
                  (by exact_mod_cast Nat.mul_le_mul_left cLink hm'_le_r) _
            _ ≤ ((cLink * r : ℕ) : ℝ) ^ (cLink * r) :=
                pow_le_pow_right₀ hcr1 (Nat.mul_le_mul_left cLink hmr)
            _ ≤ (Real.exp 2) ^ m * ((cLink * r : ℕ) : ℝ) ^ (cLink * r) :=
                le_mul_of_one_le_left (by positivity) (one_le_pow₀ (Real.one_le_exp (by norm_num)))
    calc MA ^ (p⁻¹) = (Real.sqrt (2 * Real.pi)) ^ (p⁻¹) * (((cLink * m')! : ℕ) : ℝ) ^ (p⁻¹) := by
          dsimp only [MA]; exact Real.mul_rpow (by positivity) (by positivity)
      _ ≤ Real.sqrt (2 * Real.pi) * ((cLink * m' : ℕ) : ℝ) ^ (cLink * m) := by gcongr
      _ ≤ Real.sqrt (2 * Real.pi) * ((Real.exp 2) ^ m * ((cLink * r : ℕ) : ℝ) ^ (cLink * r)) := by
          gcongr
      _ = _ := by ring
  exact hMA_int_le.trans hMA_pow

end Papers.arxiv_2510_07250
