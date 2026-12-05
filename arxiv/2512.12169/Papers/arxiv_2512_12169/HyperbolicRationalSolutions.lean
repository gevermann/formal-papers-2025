module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Khare, Avadh Saxena, "Some Novel
   Aspects of the Plane Pendulum in Classical Mechanics", arXiv:2512.12169 (v1),
   https://arxiv.org/abs/2512.12169v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_12169.Equations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Addition
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic

/-!
# Rational and Superposed Solutions of the Hyperbolic First Anharmonic Pendulum

Formalizes Solutions IX, X, and XI of Appendix B (`Eqs. (B43)–(B56)`) for the hyperbolic plane
pendulum `θ_{tt} = -a sinh(θ)` (`Eq. (20)`) and its defocusing cubic Duffing truncation
`θ_{tt} = -a θ - b θ^3` (`Eq. (B2)`) from Avinash Khare and Avadh Saxena,
*Some Novel Aspects of the Plane Pendulum in Classical Mechanics* (`arXiv:2512.12169v1`).

## Main declarations

* `hypSolIX`, `hypSolIX_ode`, `hypSolIX_pendulum_amplitude`, `hypSolIX_periodic`,
  `hypSolIX_eqB46_counterexample` — complex PT-invariant `(A sn + i B cn) / (D + dn)` solution
  (`Eqs. (B43)–(B46)`, repairing `√6` to `√3` in `Eq. (B46)`)
* `hypSolX`, `hypSolX_ode`, `hypSolX_pendulum_amplitude_repaired`, `hypSolX_eqB49_counterexample`,
  `hypSolX_periodic`, `hypSolX_eqB50_counterexample` — complex PT-invariant
  `(A cn + i B sn) / (D + dn)` solution (`Eqs. (B47)–(B50)`, repairing copy-pasted formulas)
* `hypSolXI`, `hypSolXI_a_coeff_pos_iff`, `hypSolXI_ode`, `hypSolXI_pendulum_amplitude`,
  `hypSolXI_periodic`, `jacDn_sub_sub_jacDn_add`, `hypSolXI_two_pulse_repaired`,
  `hypSolXI_eqB56_counterexample` — rational `A sn cn / (1 + B cn^2)` solution and two-pulse
  `dn` superposition (`Eqs. (B51)–(B56)`, repairing the extraneous `1 / a` factor in `Eq. (B56)`)

## Source correspondence

Compiled source `pendulum4.tex` (`arXiv:2512.12169v1`),
Appendix B (`Eqs. (B43)–(B56)`).

## Formalization Notes

Documents and proves counterexamples with sharp repairs for `Eq. (B46)` (`√6` vs `√3`),
`Eqs. (B49)–(B50)` (copy-pasted `1 - D^2 - n` and factor `n` from Solution IX), and `Eq. (B56)`
(extraneous `1 / a` prefactor).
-/

public section

namespace Papers.arxiv_2512_12169

open Real Filter Set
open scoped Topology

/-! ### 1. Private calculus, algebraic, and periodicity helpers -/

private theorem hasDerivAt_mul_const_left (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c * s) c t := by
  simpa using (hasDerivAt_id t).const_mul c

private theorem hasSecondDerivAt_comp_mul_const {f f' f'' : ℝ → ℝ}
    (hf : ∀ u, HasDerivAt f (f' u) u ∧ HasDerivAt f' (f'' u) u) (β t : ℝ) :
    HasDerivAt (fun s ↦ f (β * s)) (β * f' (β * t)) t ∧
      HasDerivAt (fun s ↦ β * f' (β * s)) (β ^ 2 * f'' (β * t)) t := by
  have hlin := hasDerivAt_mul_const_left β t
  refine ⟨by simpa [Function.comp_def, mul_comm] using (hf (β * t)).1.comp t hlin, ?_⟩
  simpa [Function.comp_def, mul_comm, mul_assoc, mul_left_comm, sq] using
    ((hf (β * t)).2.comp t hlin).const_mul β

private theorem hasSecondDerivAt_jacSn_scaled {n : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1) (β t : ℝ) :
    HasDerivAt (fun s ↦ jacSn (β * s) n) (β * jacCn (β * t) n * jacDn (β * t) n) t ∧
      HasDerivAt (fun s ↦ β * jacCn (β * s) n * jacDn (β * s) n)
        (β ^ 2 * (-(1 + n) * jacSn (β * t) n + 2 * n * jacSn (β * t) n ^ 3)) t := by
  have h := hasSecondDerivAt_comp_mul_const
    (fun u ↦ ⟨hasDerivAt_jacSn hn0 hn1 u,
      (hasDerivAt_jacCn hn0 hn1 u).mul (hasDerivAt_jacDn hn0 hn1 u)⟩) β t
  refine ⟨by convert h.1 using 1; ring, ?_⟩
  convert h.2 using 1
  · ext s; ring
  · have hcn2 : jacCn (β * t) n ^ 2 = 1 - jacSn (β * t) n ^ 2 := by
      linarith [jacSn_sq_add_jacCn_sq (β * t) n]
    have hdn2 := jacDn_sq hn0 hn1.le (β * t)
    linear_combination β ^ 2 * jacSn (β * t) n * (n * hcn2 + hdn2)

private theorem hasSecondDerivAt_jacCn_scaled {n : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1) (β t : ℝ) :
    HasDerivAt (fun s ↦ jacCn (β * s) n) (-β * jacSn (β * t) n * jacDn (β * t) n) t ∧
      HasDerivAt (fun s ↦ -β * jacSn (β * s) n * jacDn (β * s) n)
        (β ^ 2 * ((2 * n - 1) * jacCn (β * t) n - 2 * n * jacCn (β * t) n ^ 3)) t := by
  have h := hasSecondDerivAt_comp_mul_const
    (fun u ↦ ⟨hasDerivAt_jacCn hn0 hn1 u,
      ((hasDerivAt_jacSn hn0 hn1 u).neg).mul (hasDerivAt_jacDn hn0 hn1 u)⟩) β t
  refine ⟨by convert h.1 using 1; ring, ?_⟩
  convert h.2 using 1
  · ext s; ring
  · dsimp only [Pi.neg_apply]
    have hsn2 : jacSn (β * t) n ^ 2 = 1 - jacCn (β * t) n ^ 2 := by
      linarith [jacSn_sq_add_jacCn_sq (β * t) n]
    have hdn2 := jacDn_sq hn0 hn1.le (β * t)
    linear_combination -β ^ 2 * jacCn (β * t) n * (2 * n * hsn2 - hdn2)

private theorem hasSecondDerivAt_jacDn_scaled {n : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1) (β t : ℝ) :
    HasDerivAt (fun s ↦ jacDn (β * s) n) (-n * β * jacSn (β * t) n * jacCn (β * t) n) t ∧
      HasDerivAt (fun s ↦ -n * β * jacSn (β * s) n * jacCn (β * s) n)
        (β ^ 2 * ((2 - n) * jacDn (β * t) n - 2 * jacDn (β * t) n ^ 3)) t := by
  have h := hasSecondDerivAt_comp_mul_const
    (fun u ↦ ⟨hasDerivAt_jacDn hn0 hn1 u,
      ((hasDerivAt_jacSn hn0 hn1 u).const_mul (-n)).mul (hasDerivAt_jacCn hn0 hn1 u)⟩) β t
  refine ⟨by convert h.1 using 1; ring, ?_⟩
  convert h.2 using 1
  · ext s; ring
  · have hcn2 : jacCn (β * t) n ^ 2 = 1 - jacSn (β * t) n ^ 2 := by
      linarith [jacSn_sq_add_jacCn_sq (β * t) n]
    have hdn2 := jacDn_sq hn0 hn1.le (β * t)
    linear_combination -β ^ 2 * jacDn (β * t) n * (2 * hdn2 - n * hcn2)

private theorem hasSecondDerivOn_div (P P' P'' Q Q' Q'' rhs : ℝ → ℝ)
    (hP : ∀ t, HasDerivAt P (P' t) t ∧ HasDerivAt P' (P'' t) t)
    (hQ : ∀ t, HasDerivAt Q (Q' t) t ∧ HasDerivAt Q' (Q'' t) t)
    (hQ0 : ∀ t, Q t ≠ 0)
    (hid : ∀ t, (P'' t * Q t - P t * Q'' t) * Q t - 2 * (P' t * Q t - P t * Q' t) * Q' t =
      rhs t * Q t ^ 3) :
    HasSecondDerivOn (fun t ↦ P t / Q t) rhs univ := by
  refine ⟨fun t ↦ (P' t * Q t - P t * Q' t) / Q t ^ 2, fun t _ ↦ ?_⟩
  obtain ⟨hP1, hP2⟩ := hP t; obtain ⟨hQ1, hQ2⟩ := hQ t; have hQt := hQ0 t
  refine ⟨hP1.div hQ1 hQt, ?_⟩
  have hnum : HasDerivAt (fun s ↦ P' s * Q s - P s * Q' s)
      ((P'' t * Q t + P' t * Q' t) - (P' t * Q' t + P t * Q'' t)) t :=
    (hP2.mul hQ1).sub (hP1.mul hQ2)
  convert hnum.div (hQ1.pow 2) (pow_ne_zero 2 hQt) using 1
  dsimp only [Pi.pow_apply]
  rw [eq_div_iff (pow_ne_zero 2 (pow_ne_zero 2 hQt))]
  linear_combination -Q t * hid t

private theorem hasComplexSecondDerivOn_rat_lin_comb (c₁ c₂ : ℂ)
    (f f' f'' g g' g'' h h' h'' : ℝ → ℝ) (D a b : ℝ)
    (hf : ∀ t, HasDerivAt f (f' t) t ∧ HasDerivAt f' (f'' t) t)
    (hg : ∀ t, HasDerivAt g (g' t) t ∧ HasDerivAt g' (g'' t) t)
    (hh : ∀ t, HasDerivAt h (h' t) t ∧ HasDerivAt h' (h'' t) t)
    (hQ0 : ∀ t, D + h t ≠ 0)
    (hid : ∀ t,
      let P : ℂ := c₁ * (f t : ℂ) + Complex.I * c₂ * (g t : ℂ)
      let P' : ℂ := c₁ * (f' t : ℂ) + Complex.I * c₂ * (g' t : ℂ)
      let P'' : ℂ := c₁ * (f'' t : ℂ) + Complex.I * c₂ * (g'' t : ℂ)
      let Q : ℂ := (D : ℂ) + (h t : ℂ)
      2 * ((P'' * Q - P * (h'' t : ℂ)) * Q - 2 * (P' * Q - P * (h' t : ℂ)) * (h' t : ℂ)) =
        -2 * (a : ℂ) * P * Q ^ 2 - 2 * (b : ℂ) * P ^ 3) :
    IsComplexDefocusingCubicSol a b
      (fun t ↦ (c₁ * (f t : ℂ) + Complex.I * c₂ * (g t : ℂ)) / ((D : ℂ) + (h t : ℂ))) := by
  let P : ℝ → ℂ := fun t ↦ c₁ * (f t : ℂ) + Complex.I * c₂ * (g t : ℂ)
  let P' : ℝ → ℂ := fun t ↦ c₁ * (f' t : ℂ) + Complex.I * c₂ * (g' t : ℂ)
  let P'' : ℝ → ℂ := fun t ↦ c₁ * (f'' t : ℂ) + Complex.I * c₂ * (g'' t : ℂ)
  let Q : ℝ → ℂ := fun t ↦ (D : ℂ) + (h t : ℂ)
  let Q' : ℝ → ℂ := fun t ↦ (h' t : ℂ)
  refine ⟨fun t ↦ (P' t * Q t - P t * Q' t) / Q t ^ 2, fun t _ ↦ ?_⟩
  obtain ⟨hf1, hf2⟩ := hf t; obtain ⟨hg1, hg2⟩ := hg t; obtain ⟨hh1, hh2⟩ := hh t
  have hP1 : HasDerivAt P (P' t) t :=
    (hf1.ofReal_comp.const_mul c₁).add (hg1.ofReal_comp.const_mul (Complex.I * c₂))
  have hP2 : HasDerivAt P' (P'' t) t :=
    (hf2.ofReal_comp.const_mul c₁).add (hg2.ofReal_comp.const_mul (Complex.I * c₂))
  have hQ1 : HasDerivAt Q (Q' t) t := hh1.ofReal_comp.const_add (D : ℂ)
  have hQt : Q t ≠ 0 := by dsimp [Q]; exact_mod_cast hQ0 t
  refine ⟨hP1.div hQ1 hQt, ?_⟩
  have hnum : HasDerivAt (fun s ↦ P' s * Q s - P s * Q' s)
      ((P'' t * Q t + P' t * Q' t) - (P' t * Q' t + P t * (h'' t : ℂ))) t :=
    (hP2.mul hQ1).sub (hP1.mul hh2.ofReal_comp)
  convert hnum.div (hQ1.pow 2) (pow_ne_zero 2 hQt) using 1
  dsimp only [P, P', P'', Q, Q', Pi.pow_apply]
  generalize hPc : c₁ * (f t : ℂ) + Complex.I * c₂ * (g t : ℂ) = Pc
  generalize hP'c : c₁ * (f' t : ℂ) + Complex.I * c₂ * (g' t : ℂ) = P'c
  generalize hP''c : c₁ * (f'' t : ℂ) + Complex.I * c₂ * (g'' t : ℂ) = P''c
  have hQct : (D : ℂ) + (h t : ℂ) ≠ 0 := hQt
  generalize hQc : (D : ℂ) + (h t : ℂ) = Qc at hQct ⊢
  have hq : 2 * ((P''c * Qc - Pc * (h'' t : ℂ)) * Qc -
      2 * (P'c * Qc - Pc * (h' t : ℂ)) * (h' t : ℂ)) =
      -2 * (a : ℂ) * Pc * Qc ^ 2 - 2 * (b : ℂ) * Pc ^ 3 := by
    rw [← hPc, ← hP'c, ← hP''c, ← hQc]; exact hid t
  have hdiv : -(a : ℂ) * (Pc / Qc) - (b : ℂ) * (Pc / Qc) ^ 3 =
      (-(a : ℂ) * Pc * Qc ^ 2 - (b : ℂ) * Pc ^ 3) / Qc ^ 3 := by field_simp [hQct]
  rw [hdiv, div_eq_div_iff (pow_ne_zero 3 hQct) (pow_ne_zero 2 (pow_ne_zero 2 hQct))]
  linear_combination -(1 / 2 : ℂ) * Qc ^ 4 * hq

private theorem complex_two_mul_lin_comb_cube (b A B X Y : ℂ) :
    2 * b * (A * X + Complex.I * B * Y) ^ 3 =
      (2 * b * A ^ 2) * (A * X ^ 3 + 3 * Complex.I * B * X ^ 2 * Y) -
        (2 * b * B ^ 2) * (3 * A * X * Y ^ 2 + Complex.I * B * Y ^ 3) := by
  linear_combination (2 * b * (3 * A * B ^ 2 * X * Y ^ 2 + Complex.I * B ^ 3 * Y ^ 3)) *
    Complex.I_sq

private theorem hyp_pendulum_amplitude_eq {a b c d A2 β2 : ℝ} (ha0 : a ≠ 0) (hd0 : d ≠ 0)
    (hba : b = a / 6) (hb : 2 * b * A2 = c * β2) (ha : a = d * β2 / 2) :
    A2 = 6 * c / d := by
  have hβ0 : β2 ≠ 0 := fun h0 ↦ ha0 (by rw [ha, h0]; ring)
  have h1 : a * A2 = 3 * c * β2 := by rw [hba] at hb; linarith
  calc A2 = (a * A2) / a := by field_simp [ha0]
    _ = (3 * c * β2) / (d * β2 / 2) := by rw [h1, ha]
    _ = 6 * c / d := by field_simp [hd0, hβ0]; ring

private theorem hyp_period_mul_abs_eq {a b d β X K : ℝ} (hβ : β ≠ 0)
    (hd0 : 0 < d) (hba : b = a / 6) (hb : 2 * b * X = d * β ^ 2) :
    |β| * (4 * K * √(3 * d / (a * X))) = 4 * K := by
  have h1 : 3 * d / (a * X) = (1 / |β|) ^ 2 := by
    rw [hba] at hb
    have h3 : a * X = 3 * d * β ^ 2 := by linarith
    have habs : |β| ^ 2 = β ^ 2 := sq_abs β
    rw [h3, ← habs]; field_simp [abs_ne_zero.mpr hβ, hd0.ne']
  rw [h1, Real.sqrt_sq (by positivity)]; field_simp [abs_ne_zero.mpr hβ]

private theorem hyp_periodic_four_km_of_abs {n β T : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1)
    (hβT : |β| * T = 4 * ellipticKM n) :
    Function.Periodic (fun t ↦ jacSn (β * t) n) T ∧
      Function.Periodic (fun t ↦ jacCn (β * t) n) T ∧
        Function.Periodic (fun t ↦ jacDn (β * t) n) T := by
  have hdn := jacDn_periodic hn0 hn1
  have hsn := jacSn_periodic hn0 hn1
  have hcn := jacCn_periodic hn0 hn1
  have hdn4 : Function.Periodic (fun u ↦ jacDn u n) (4 * ellipticKM n) := by
    intro u
    rw [show u + 4 * ellipticKM n = u + 2 * ellipticKM n + 2 * ellipticKM n by ring]
    exact (hdn (u + 2 * ellipticKM n)).trans (hdn u)
  rcases le_total 0 β with hpos | hneg
  · have hmul : β * T = 4 * ellipticKM n := by rwa [abs_of_nonneg hpos] at hβT
    refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
    · dsimp only; rw [mul_add, hmul]; exact hsn (β * t)
    · dsimp only; rw [mul_add, hmul]; exact hcn (β * t)
    · dsimp only; rw [mul_add, hmul]; exact hdn4 (β * t)
  · have hmul : β * T = -(4 * ellipticKM n) := by
      have h1 : (-β) * T = 4 * ellipticKM n := by rwa [abs_of_nonpos hneg] at hβT
      linarith
    have hsub : ∀ t, β * t - 4 * ellipticKM n + 4 * ellipticKM n = β * t := fun _ ↦ by ring
    refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
    · dsimp only; rw [mul_add, hmul, ← sub_eq_add_neg]
      exact (hsn (β * t - 4 * ellipticKM n)).symm.trans (congrArg _ (hsub t))
    · dsimp only; rw [mul_add, hmul, ← sub_eq_add_neg]
      exact (hcn (β * t - 4 * ellipticKM n)).symm.trans (congrArg _ (hsub t))
    · dsimp only; rw [mul_add, hmul, ← sub_eq_add_neg]
      exact (hdn4 (β * t - 4 * ellipticKM n)).symm.trans (congrArg _ (hsub t))

private theorem ellipticKM_pos_of_mem_Ico {n : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1) :
    0 < ellipticKM n := by
  rw [ellipticKM_apply]
  exact TauCeti.Real.legendreK_pos (sqrt_sq_lt_one_of_mem_Ico hn0 hn1)

private theorem jacobiAm_even_km {n : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1) (m : ℤ) :
    TauCeti.Real.jacobiAm (√n) ((2 * m : ℤ) * ellipticKM n) = m * Real.pi := by
  have hk2 : (√n) ^ 2 < 1 := sqrt_sq_lt_one_of_mem_Ico hn0 hn1
  have h := TauCeti.Real.jacobiAm_add_two_mul_int_mul_legendreK hk2 0 m
  rw [TauCeti.Real.jacobiAm_zero] at h
  convert h using 1
  · simp only [ellipticKM_apply]; push_cast; rw [zero_add]
  · ring

private theorem jacobiAm_odd_km {n : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1) (m : ℤ) :
    TauCeti.Real.jacobiAm (√n) ((2 * m + 1 : ℤ) * ellipticKM n) =
      (2 * (m : ℝ) + 1) * Real.pi / 2 := by
  have hk2 : (√n) ^ 2 < 1 := sqrt_sq_lt_one_of_mem_Ico hn0 hn1
  have h :=
    TauCeti.Real.jacobiAm_add_two_mul_int_mul_legendreK hk2 (TauCeti.Real.legendreK (√n)) m
  rw [TauCeti.Real.jacobiAm_legendreK hk2] at h
  have harg : ((2 * m + 1 : ℤ) : ℝ) * ellipticKM n =
      TauCeti.Real.legendreK (√n) + 2 * (m : ℝ) * TauCeti.Real.legendreK (√n) := by
    simp only [ellipticKM_apply]; push_cast; ring
  rw [harg, h]; ring

private theorem jacobiAm_four_sqrt_two_km_bounds {n : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1) :
    5 * Real.pi / 2 < TauCeti.Real.jacobiAm (√n) (4 * √2 * ellipticKM n) ∧
      TauCeti.Real.jacobiAm (√n) (4 * √2 * ellipticKM n) < 3 * Real.pi := by
  have hlo : 5 < 4 * √2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hhi : 4 * √2 < 6 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hK := ellipticKM_pos_of_mem_Ico hn0 hn1
  have hmono := TauCeti.Real.strictMono_jacobiAm (√n)
  have h5 : TauCeti.Real.jacobiAm (√n) (5 * ellipticKM n) = 5 * Real.pi / 2 := by
    convert jacobiAm_odd_km hn0 hn1 2 using 2
    · norm_num
    · push_cast; norm_num
  have h6 : TauCeti.Real.jacobiAm (√n) (6 * ellipticKM n) = 3 * Real.pi := by
    convert jacobiAm_even_km hn0 hn1 3 using 2; push_cast; norm_num
  exact ⟨h5 ▸ hmono (by nlinarith), h6 ▸ hmono (by nlinarith)⟩

private theorem jacSn_four_sqrt_two_km_pos {n : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1) :
    0 < jacSn (4 * √2 * ellipticKM n) n := by
  obtain ⟨h1, h2⟩ := jacobiAm_four_sqrt_two_km_bounds hn0 hn1
  rw [jacSn_apply, TauCeti.Real.jacobiSn_def, ← Real.sin_sub_two_pi]
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith)

private theorem jacCn_four_sqrt_two_km_neg {n : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1) :
    jacCn (4 * √2 * ellipticKM n) n < 0 := by
  obtain ⟨h1, h2⟩ := jacobiAm_four_sqrt_two_km_bounds hn0 hn1
  rw [jacCn_apply, TauCeti.Real.jacobiCn_def, ← Real.cos_sub_two_pi]
  exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith [Real.pi_pos])

private theorem complex_div_ofReal_im_ne_of_pos {a0 b0 c0 a1 b1 c1 : ℝ}
    (hb0 : b0 = 0) (_hc0 : c0 ≠ 0) (hb1 : 0 < b1) (hc1 : 0 < c1) :
    (((a1 : ℂ) + Complex.I * (b1 : ℂ)) / (c1 : ℂ)).im ≠
      (((a0 : ℂ) + Complex.I * (b0 : ℂ)) / (c0 : ℂ)).im := by
  simp only [Complex.div_im, Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, hb0, mul_zero, zero_mul,
    add_zero, one_mul, zero_add, zero_div, sub_zero]
  have hnsq : 0 < Complex.normSq (c1 : ℂ) :=
    Complex.normSq_pos.mpr (Complex.ofReal_ne_zero.mpr hc1.ne')
  have hpos : 0 < b1 * c1 / Complex.normSq (c1 : ℂ) := by positivity
  linarith

private theorem zero_lt_D_add_jacDn {D : ℝ} (hD : 0 < D) (u n : ℝ) : 0 < D + jacDn u n := by
  have hdn : 0 ≤ jacDn u n := TauCeti.Real.jacobiDn_nonneg (√n) u
  linarith

/-! ### 2. Solution IX: complex PT-invariant `(A sn + i B cn) / (D + dn)` (`Eqs. (B43)–(B46)`) -/

/-- Solution IX: complex PT-invariant superposed kink solution
`θ(t) = √n (A sn(β t, n) + i B cn(β t, n)) / (D + dn(β t, n))` (`Eq. (B43)`). -/
@[expose] noncomputable def hypSolIX (A B D β n t : ℝ) : ℂ :=
  ((√n : ℂ) * ((A : ℂ) * (jacSn (β * t) n : ℂ) +
    Complex.I * (B : ℂ) * (jacCn (β * t) n : ℂ))) /
    ((D : ℂ) + (jacDn (β * t) n : ℂ))

@[simp]
theorem hypSolIX_apply (A B D β n t : ℝ) :
    hypSolIX A B D β n t =
      ((√n : ℂ) * ((A : ℂ) * (jacSn (β * t) n : ℂ) +
        Complex.I * (B : ℂ) * (jacCn (β * t) n : ℂ))) /
        ((D : ℂ) + (jacDn (β * t) n : ℂ)) := rfl

/-- Repaired ODE theorem for Solution IX (`Eqs. (B43)–(B44)`): `hypSolIX` satisfies
`θ_{tt} = -a θ - b θ^3` (`Eq. (B2)`) when `0 < n < 1`, `0 < D`, `D^2 < 1 - n`,
`2 b A^2 = (1 - D^2 - n) β^2` (correcting the extraneous `n` in `2 b n A^2` in `Eq. (B44)`),
`2 b B^2 = (1 - D^2) β^2`, and `a = (2 - n) β^2 / 2`. -/
theorem hypSolIX_ode {A B D β n a b : ℝ} (hn0 : 0 < n) (hn1 : n < 1)
    (hD0 : 0 < D) (_hD1 : D ^ 2 < 1 - n)
    (hbA : 2 * b * A ^ 2 = (1 - D ^ 2 - n) * β ^ 2)
    (hbB : 2 * b * B ^ 2 = (1 - D ^ 2) * β ^ 2)
    (ha : a = (2 - n) * β ^ 2 / 2) :
    IsComplexDefocusingCubicSol a b (hypSolIX A B D β n) := by
  have hsol := hasComplexSecondDerivOn_rat_lin_comb ((√n : ℂ) * (A : ℂ)) ((√n : ℂ) * (B : ℂ))
    (fun t ↦ jacSn (β * t) n) (fun t ↦ β * jacCn (β * t) n * jacDn (β * t) n)
    (fun t ↦ β ^ 2 * (-(1 + n) * jacSn (β * t) n + 2 * n * jacSn (β * t) n ^ 3))
    (fun t ↦ jacCn (β * t) n) (fun t ↦ -β * jacSn (β * t) n * jacDn (β * t) n)
    (fun t ↦ β ^ 2 * ((2 * n - 1) * jacCn (β * t) n - 2 * n * jacCn (β * t) n ^ 3))
    (fun t ↦ jacDn (β * t) n) (fun t ↦ -n * β * jacSn (β * t) n * jacCn (β * t) n)
    (fun t ↦ β ^ 2 * ((2 - n) * jacDn (β * t) n - 2 * jacDn (β * t) n ^ 3))
    D a b (hasSecondDerivAt_jacSn_scaled hn0.le hn1 β)
    (hasSecondDerivAt_jacCn_scaled hn0.le hn1 β)
    (hasSecondDerivAt_jacDn_scaled hn0.le hn1 β)
    (fun t ↦ (zero_lt_D_add_jacDn hD0 (β * t) n).ne') ?_
  · convert hsol using 2 with t; simp only [hypSolIX_apply]; ring
  · intro t
    have hsqrt2 : (√n : ℂ) ^ 2 = (n : ℂ) := by exact_mod_cast Real.sq_sqrt hn0.le
    have hsc : (jacSn (β * t) n : ℂ) ^ 2 + (jacCn (β * t) n : ℂ) ^ 2 = 1 := by
      exact_mod_cast jacSn_sq_add_jacCn_sq (β * t) n
    have hcn2 : (jacCn (β * t) n : ℂ) ^ 2 = 1 - (jacSn (β * t) n : ℂ) ^ 2 := by
      linear_combination hsc
    have hdn2 : (jacDn (β * t) n : ℂ) ^ 2 = 1 - (n : ℂ) * (jacSn (β * t) n : ℂ) ^ 2 := by
      exact_mod_cast jacDn_sq hn0.le hn1.le (β * t)
    have hcn3 : (jacCn (β * t) n : ℂ) ^ 3 =
        (1 - (jacSn (β * t) n : ℂ) ^ 2) * (jacCn (β * t) n : ℂ) := by
      linear_combination (jacCn (β * t) n : ℂ) * hcn2
    have hdn3 : (jacDn (β * t) n : ℂ) ^ 3 =
        (1 - (n : ℂ) * (jacSn (β * t) n : ℂ) ^ 2) * (jacDn (β * t) n : ℂ) := by
      linear_combination (jacDn (β * t) n : ℂ) * hdn2
    have h2a : 2 * (a : ℂ) = (2 - (n : ℂ)) * (β : ℂ) ^ 2 := by
      exact_mod_cast show 2 * a = (2 - n) * β ^ 2 by linarith
    have hbAc : 2 * (b : ℂ) * ((√n : ℂ) * (A : ℂ)) ^ 2 =
        (n : ℂ) * (1 - (D : ℂ) ^ 2 - (n : ℂ)) * (β : ℂ) ^ 2 := by
      have hc : 2 * (b : ℂ) * (A : ℂ) ^ 2 =
          (1 - (D : ℂ) ^ 2 - (n : ℂ)) * (β : ℂ) ^ 2 := by exact_mod_cast hbA
      linear_combination (2 * (b : ℂ) * (A : ℂ) ^ 2) * hsqrt2 + (n : ℂ) * hc
    have hbBc : 2 * (b : ℂ) * ((√n : ℂ) * (B : ℂ)) ^ 2 =
        (n : ℂ) * (1 - (D : ℂ) ^ 2) * (β : ℂ) ^ 2 := by
      have hc : 2 * (b : ℂ) * (B : ℂ) ^ 2 = (1 - (D : ℂ) ^ 2) * (β : ℂ) ^ 2 := by exact_mod_cast hbB
      linear_combination (2 * (b : ℂ) * (B : ℂ) ^ 2) * hsqrt2 + (n : ℂ) * hc
    have hdn4 : (jacDn (β * t) n : ℂ) ^ 4 =
        (1 - (n : ℂ) * (jacSn (β * t) n : ℂ) ^ 2) ^ 2 := by
      linear_combination ((jacDn (β * t) n : ℂ) ^ 2 +
        (1 - (n : ℂ) * (jacSn (β * t) n : ℂ) ^ 2)) * hdn2
    dsimp only
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_pow,
      Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat]
    rw [complex_two_mul_lin_comb_cube, hbAc, hbBc,
      show -2 * (a : ℂ) = -(2 * (a : ℂ)) by ring, h2a]
    ring_nf
    rw [hdn4, hdn3, hcn3, hdn2, hcn2]
    ring

/-- Repaired hyperbolic pendulum specialization `b = a / 6` for Solution IX:
`A^2 = 6 (1 - D^2 - n) / (2 - n)` (`Eq. (B45)` without the extraneous `n` from `Eq. (B44)`). -/
theorem hypSolIX_pendulum_amplitude_repaired {A D β n a b : ℝ} (hn1 : n < 1) (ha0 : 0 < a)
    (hba : b = a / 6) (hbA : 2 * b * A ^ 2 = (1 - D ^ 2 - n) * β ^ 2)
    (ha : a = (2 - n) * β ^ 2 / 2) :
    A ^ 2 = 6 * (1 - D ^ 2 - n) / (2 - n) :=
  hyp_pendulum_amplitude_eq ha0.ne' (by linarith) hba hbA ha

/-- Repaired time period `T(n) = 4 K(n) √(3 (1 - D^2 - n) / (a A^2))` of Solution IX
(correcting `6` to `3` and removing the extraneous `n` from `Eq. (B44)` in `Eq. (B46)`). -/
theorem hypSolIX_periodic {A B D β n a b : ℝ} (hn0 : 0 < n) (hn1 : n < 1)
    (hD1 : D ^ 2 < 1 - n) (hβ : β ≠ 0) (hba : b = a / 6)
    (hbA : 2 * b * A ^ 2 = (1 - D ^ 2 - n) * β ^ 2) :
    Function.Periodic (hypSolIX A B D β n)
      (4 * ellipticKM n * √(3 * (1 - D ^ 2 - n) / (a * A ^ 2))) := by
  have hβT : |β| * (4 * ellipticKM n * √(3 * (1 - D ^ 2 - n) / (a * A ^ 2))) =
      4 * ellipticKM n :=
    hyp_period_mul_abs_eq hβ (by linarith) hba hbA
  have hper := hyp_periodic_four_km_of_abs hn0.le hn1 hβT
  intro t; have h1 := hper.1 t; have h2 := hper.2.1 t; have h3 := hper.2.2 t
  dsimp only at h1 h2 h3; simp only [hypSolIX_apply, h1, h2, h3]

/-- Counterexample refuting verbatim `Eq. (B46)` (`4 K(n) √(6 (1 - D^2 - n) / (a A^2))` even
after fixing `Eq. (B44)`) for Solution IX (`n = 1 / 4`, `D = 1 / 2`, `β = 1`, `a = 7 / 8`,
`b = 7 / 48`). -/
theorem hypSolIX_eqB46_counterexample :
    ∃ A B D β n a b : ℝ, 0 < n ∧ n < 1 ∧ 0 < D ∧ D ^ 2 < 1 - n ∧ 0 < a ∧ 0 < b ∧
      b = a / 6 ∧ 2 * b * A ^ 2 = (1 - D ^ 2 - n) * β ^ 2 ∧
      2 * b * B ^ 2 = (1 - D ^ 2) * β ^ 2 ∧ a = (2 - n) * β ^ 2 / 2 ∧
      A ^ 2 = 6 * (1 - D ^ 2 - n) / (2 - n) ∧
      IsComplexDefocusingCubicSol a b (hypSolIX A B D β n) ∧
      ¬ Function.Periodic (hypSolIX A B D β n)
        (4 * ellipticKM n * √(6 * (1 - D ^ 2 - n) / (a * A ^ 2))) := by
  refine ⟨√(12 / 7), √(18 / 7), 1 / 2, 1, 1 / 4, 7 / 8, 7 / 48, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, by norm_num, ?_, ?_,
    ?_⟩
  · rw [Real.sq_sqrt (by norm_num)]; norm_num
  · rw [Real.sq_sqrt (by norm_num)]; norm_num
  · rw [Real.sq_sqrt (by norm_num)]; norm_num
  · exact hypSolIX_ode (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
      (by rw [Real.sq_sqrt (by norm_num)]; norm_num) (by norm_num)
  · intro hper
    have him := congrArg Complex.im (hper 0)
    have harg : 4 * ellipticKM (1 / 4) *
        √(6 * (1 - (1 / 2) ^ 2 - 1 / 4) / ((7 / 8) * √(12 / 7) ^ 2)) =
        4 * √2 * ellipticKM (1 / 4) := by
      rw [Real.sq_sqrt (by norm_num),
        show 6 * (1 - (1 / 2 : ℝ) ^ 2 - 1 / 4) / ((7 / 8) * (12 / 7)) = 2 by norm_num]
      ring
    simp only [hypSolIX_apply, one_mul, mul_zero, zero_add, harg] at him
    have hcn := jacCn_four_sqrt_two_km_neg (n := 1 / 4) (by norm_num) (by norm_num)
    have hdiv_im : ∀ a b c : ℝ, c ≠ 0 →
        (((a : ℂ) + Complex.I * (b : ℂ)) / (c : ℂ)).im = b / c := by
      intro a b c hc
      have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
      have heq : ((a : ℂ) + Complex.I * (b : ℂ)) / (c : ℂ) =
          (((a / c : ℝ) : ℂ) + Complex.I * ((b / c : ℝ) : ℂ)) := by
        rw [div_eq_iff hcC]; push_cast; ring_nf
        rw [mul_assoc (a : ℂ), mul_assoc (Complex.I * (b : ℂ)), mul_inv_cancel₀ hcC, mul_one,
          mul_one]
      rw [heq]; simp
    have hcT : 1 / 2 + jacDn (4 * √2 * ellipticKM (1 / 4)) (1 / 4) ≠ 0 :=
      (zero_lt_D_add_jacDn (by norm_num) _ _).ne'
    have hc0 : (1 / 2 : ℝ) + jacDn 0 (1 / 4) ≠ 0 :=
      (zero_lt_D_add_jacDn (by norm_num) 0 (1 / 4)).ne'
    have hcastT : (√(1 / 4) : ℂ) * ((√(12 / 7) : ℂ) *
        (jacSn (4 * √2 * ellipticKM (1 / 4)) (1 / 4) : ℂ) +
        Complex.I * (√(18 / 7) : ℂ) * (jacCn (4 * √2 * ellipticKM (1 / 4)) (1 / 4) : ℂ)) /
        (((1 / 2 : ℝ) : ℂ) + (jacDn (4 * √2 * ellipticKM (1 / 4)) (1 / 4) : ℂ)) =
        (((√(1 / 4) * (√(12 / 7) * jacSn (4 * √2 * ellipticKM (1 / 4)) (1 / 4)) : ℝ) : ℂ) +
          Complex.I * ((√(1 / 4) * (√(18 / 7) *
            jacCn (4 * √2 * ellipticKM (1 / 4)) (1 / 4)) : ℝ) : ℂ)) /
        ((1 / 2 + jacDn (4 * √2 * ellipticKM (1 / 4)) (1 / 4) : ℝ) : ℂ) := by
      push_cast; ring
    have hcast0 : (√(1 / 4) : ℂ) * ((√(12 / 7) : ℂ) * (jacSn 0 (1 / 4) : ℂ) +
        Complex.I * (√(18 / 7) : ℂ) * (jacCn 0 (1 / 4) : ℂ)) /
        (((1 / 2 : ℝ) : ℂ) + (jacDn 0 (1 / 4) : ℂ)) =
        (((√(1 / 4) * (√(12 / 7) * jacSn 0 (1 / 4)) : ℝ) : ℂ) +
          Complex.I * ((√(1 / 4) * (√(18 / 7) * jacCn 0 (1 / 4)) : ℝ) : ℂ)) /
        ((1 / 2 + jacDn 0 (1 / 4) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcastT, hcast0, hdiv_im _ _ _ hcT, hdiv_im _ _ _ hc0] at him
    have hdenT_pos : 0 < 1 / 2 + jacDn (4 * √2 * ellipticKM (1 / 4)) (1 / 4) :=
      zero_lt_D_add_jacDn (by norm_num) _ _
    have hnumT_neg : √(1 / 4) * (√(18 / 7) * jacCn (4 * √2 * ellipticKM (1 / 4)) (1 / 4)) < 0 :=
      mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr (by norm_num))
        (mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr (by norm_num)) hcn)
    have hT_neg : √(1 / 4) * (√(18 / 7) * jacCn (4 * √2 * ellipticKM (1 / 4)) (1 / 4)) /
        (1 / 2 + jacDn (4 * √2 * ellipticKM (1 / 4)) (1 / 4)) < 0 :=
      div_neg_of_neg_of_pos hnumT_neg hdenT_pos
    have h0_pos : 0 < √(1 / 4) * (√(18 / 7) * jacCn 0 (1 / 4)) /
        (1 / 2 + jacDn 0 (1 / 4)) := by
      have hden0_pos : 0 < 1 / 2 + jacDn 0 (1 / 4) := zero_lt_D_add_jacDn (by norm_num) 0 (1 / 4)
      simp only [jacCn_apply, TauCeti.Real.jacobiCn_zero, mul_one]
      positivity
    linarith

/-! ### 3. Solution X: complex PT-invariant `(A cn + i B sn) / (D + dn)` (`Eqs. (B47)–(B50)`) -/

/-- Solution X: complex PT-invariant superposed pulse solution
`θ(t) = √n (A cn(β t, n) + i B sn(β t, n)) / (D + dn(β t, n))` (`Eq. (B47)`). -/
@[expose] noncomputable def hypSolX (A B D β n t : ℝ) : ℂ :=
  ((√n : ℂ) * ((A : ℂ) * (jacCn (β * t) n : ℂ) +
    Complex.I * (B : ℂ) * (jacSn (β * t) n : ℂ))) /
    ((D : ℂ) + (jacDn (β * t) n : ℂ))

@[simp]
theorem hypSolX_apply (A B D β n t : ℝ) :
    hypSolX A B D β n t =
      ((√n : ℂ) * ((A : ℂ) * (jacCn (β * t) n : ℂ) +
        Complex.I * (B : ℂ) * (jacSn (β * t) n : ℂ))) /
        ((D : ℂ) + (jacDn (β * t) n : ℂ)) := rfl

/-- Repaired ODE theorem for Solution X (`Eqs. (B47)–(B48)`): `hypSolX` satisfies
`θ_{tt} = -a θ - b θ^3` (`Eq. (B2)`) when `0 < n < 1`, `1 < D`, `2 b A^2 = (D^2 - 1) β^2`,
`2 b B^2 = (D^2 - 1 + n) β^2` (correcting the extraneous `n` in `2 b n B^2` in `Eq. (B48)`),
and `a = (2 - n) β^2 / 2`. -/
theorem hypSolX_ode {A B D β n a b : ℝ} (hn0 : 0 < n) (hn1 : n < 1) (hD : 1 < D)
    (hbA : 2 * b * A ^ 2 = (D ^ 2 - 1) * β ^ 2)
    (hbB : 2 * b * B ^ 2 = (D ^ 2 - 1 + n) * β ^ 2)
    (ha : a = (2 - n) * β ^ 2 / 2) :
    IsComplexDefocusingCubicSol a b (hypSolX A B D β n) := by
  have hsol := hasComplexSecondDerivOn_rat_lin_comb ((√n : ℂ) * (A : ℂ)) ((√n : ℂ) * (B : ℂ))
    (fun t ↦ jacCn (β * t) n) (fun t ↦ -β * jacSn (β * t) n * jacDn (β * t) n)
    (fun t ↦ β ^ 2 * ((2 * n - 1) * jacCn (β * t) n - 2 * n * jacCn (β * t) n ^ 3))
    (fun t ↦ jacSn (β * t) n) (fun t ↦ β * jacCn (β * t) n * jacDn (β * t) n)
    (fun t ↦ β ^ 2 * (-(1 + n) * jacSn (β * t) n + 2 * n * jacSn (β * t) n ^ 3))
    (fun t ↦ jacDn (β * t) n) (fun t ↦ -n * β * jacSn (β * t) n * jacCn (β * t) n)
    (fun t ↦ β ^ 2 * ((2 - n) * jacDn (β * t) n - 2 * jacDn (β * t) n ^ 3))
    D a b (hasSecondDerivAt_jacCn_scaled hn0.le hn1 β) (hasSecondDerivAt_jacSn_scaled hn0.le hn1 β)
    (hasSecondDerivAt_jacDn_scaled hn0.le hn1 β)
    (fun t ↦ (zero_lt_D_add_jacDn (by linarith) (β * t) n).ne') ?_
  · convert hsol using 2 with t; simp only [hypSolX_apply]; ring
  · intro t
    have hsqrt2 : (√n : ℂ) ^ 2 = (n : ℂ) := by exact_mod_cast Real.sq_sqrt hn0.le
    have hsc : (jacSn (β * t) n : ℂ) ^ 2 + (jacCn (β * t) n : ℂ) ^ 2 = 1 := by
      exact_mod_cast jacSn_sq_add_jacCn_sq (β * t) n
    have hcn2 : (jacCn (β * t) n : ℂ) ^ 2 = 1 - (jacSn (β * t) n : ℂ) ^ 2 := by
      linear_combination hsc
    have hdn2 : (jacDn (β * t) n : ℂ) ^ 2 = 1 - (n : ℂ) * (jacSn (β * t) n : ℂ) ^ 2 := by
      exact_mod_cast jacDn_sq hn0.le hn1.le (β * t)
    have hcn3 : (jacCn (β * t) n : ℂ) ^ 3 =
        (1 - (jacSn (β * t) n : ℂ) ^ 2) * (jacCn (β * t) n : ℂ) := by
      linear_combination (jacCn (β * t) n : ℂ) * hcn2
    have hdn3 : (jacDn (β * t) n : ℂ) ^ 3 =
        (1 - (n : ℂ) * (jacSn (β * t) n : ℂ) ^ 2) * (jacDn (β * t) n : ℂ) := by
      linear_combination (jacDn (β * t) n : ℂ) * hdn2
    have h2a : 2 * (a : ℂ) = (2 - (n : ℂ)) * (β : ℂ) ^ 2 := by
      exact_mod_cast show 2 * a = (2 - n) * β ^ 2 by linarith
    have hbAc : 2 * (b : ℂ) * ((√n : ℂ) * (A : ℂ)) ^ 2 =
        (n : ℂ) * ((D : ℂ) ^ 2 - 1) * (β : ℂ) ^ 2 := by
      have hc : 2 * (b : ℂ) * (A : ℂ) ^ 2 = ((D : ℂ) ^ 2 - 1) * (β : ℂ) ^ 2 := by
        exact_mod_cast hbA
      linear_combination (2 * (b : ℂ) * (A : ℂ) ^ 2) * hsqrt2 + (n : ℂ) * hc
    have hbBc : 2 * (b : ℂ) * ((√n : ℂ) * (B : ℂ)) ^ 2 =
        (n : ℂ) * ((D : ℂ) ^ 2 - 1 + (n : ℂ)) * (β : ℂ) ^ 2 := by
      have hc : 2 * (b : ℂ) * (B : ℂ) ^ 2 =
          ((D : ℂ) ^ 2 - 1 + (n : ℂ)) * (β : ℂ) ^ 2 := by exact_mod_cast hbB
      linear_combination (2 * (b : ℂ) * (B : ℂ) ^ 2) * hsqrt2 + (n : ℂ) * hc
    have hdn4 : (jacDn (β * t) n : ℂ) ^ 4 =
        (1 - (n : ℂ) * (jacSn (β * t) n : ℂ) ^ 2) ^ 2 := by
      linear_combination ((jacDn (β * t) n : ℂ) ^ 2 +
        (1 - (n : ℂ) * (jacSn (β * t) n : ℂ) ^ 2)) * hdn2
    dsimp only
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_pow,
      Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat]
    rw [complex_two_mul_lin_comb_cube, hbAc, hbBc,
      show -2 * (a : ℂ) = -(2 * (a : ℂ)) by ring, h2a]
    ring_nf
    rw [hdn4, hdn3, hcn3, hdn2, hcn2]
    ring

/-- Repaired hyperbolic pendulum specialization `b = a / 6` for Solution X:
`A^2 = 6 (D^2 - 1) / (2 - n)` (repairing the copy-pasted `Eq. (B49)` formula). -/
theorem hypSolX_pendulum_amplitude_repaired {A D β n a b : ℝ} (ha0 : a ≠ 0) (hn : 2 - n ≠ 0)
    (hba : b = a / 6) (hbA : 2 * b * A ^ 2 = (D ^ 2 - 1) * β ^ 2)
    (ha : a = (2 - n) * β ^ 2 / 2) :
    A ^ 2 = 6 * (D ^ 2 - 1) / (2 - n) :=
  hyp_pendulum_amplitude_eq ha0 hn hba hbA ha

private theorem hasSecondDerivOn_univ_unique {f f''₁ f''₂ : ℝ → ℝ}
    (h1 : HasSecondDerivOn f f''₁ univ) (h2 : HasSecondDerivOn f f''₂ univ) (t : ℝ) :
    f''₁ t = f''₂ t := by
  obtain ⟨f'₁, hf₁⟩ := h1
  obtain ⟨f'₂, hf₂⟩ := h2
  have heq : f'₁ = f'₂ := funext fun s ↦ (hf₁ s trivial).1.unique (hf₂ s trivial).1
  rw [heq] at hf₁
  exact (hf₁ t trivial).2.unique (hf₂ t trivial).2

private theorem hypSolX_half_im_ode_rel {B : ℝ}
    (hsol : IsComplexDefocusingCubicSol (3 / 4) (1 / 8) (hypSolX (2 * √3) B 2 1 (1 / 2))) :
    let g : ℝ → ℝ := fun t ↦ jacSn (1 * t) (1 / 2) / (2 + jacDn (1 * t) (1 / 2))
    ∃ g'' : ℝ → ℝ, HasSecondDerivOn g g'' univ ∧
      let c := √(1 / 2) * g (ellipticKM (1 / 2))
      √(1 / 2) * B * g'' (ellipticKM (1 / 2)) = -(3 / 4) * (B * c) + (1 / 8) * (B * c) ^ 3 := by
  intro g
  have hQ0 : ∀ t : ℝ, 2 + jacDn (1 * t) (1 / 2) ≠ 0 :=
    fun t ↦ (zero_lt_D_add_jacDn (by norm_num) (1 * t) (1 / 2)).ne'
  let P : ℝ → ℝ := fun t ↦ jacSn (1 * t) (1 / 2)
  let P' : ℝ → ℝ := fun t ↦ 1 * jacCn (1 * t) (1 / 2) * jacDn (1 * t) (1 / 2)
  let P'' : ℝ → ℝ := fun t ↦
    1 ^ 2 * (-(1 + 1 / 2) * jacSn (1 * t) (1 / 2) + 2 * (1 / 2) * jacSn (1 * t) (1 / 2) ^ 3)
  let Q : ℝ → ℝ := fun t ↦ 2 + jacDn (1 * t) (1 / 2)
  let Q' : ℝ → ℝ := fun t ↦ -(1 / 2) * 1 * jacSn (1 * t) (1 / 2) * jacCn (1 * t) (1 / 2)
  let Q'' : ℝ → ℝ := fun t ↦
    1 ^ 2 * ((2 - 1 / 2) * jacDn (1 * t) (1 / 2) - 2 * jacDn (1 * t) (1 / 2) ^ 3)
  set g'' : ℝ → ℝ := fun t ↦ ((P'' t * Q t - P t * Q'' t) * Q t -
    2 * (P' t * Q t - P t * Q' t) * Q' t) / Q t ^ 3
  have hg'' : HasSecondDerivOn g g'' univ :=
    hasSecondDerivOn_div P P' P'' Q Q' Q'' g''
      (hasSecondDerivAt_jacSn_scaled (by norm_num) (by norm_num) 1)
      (fun t ↦ ⟨(hasSecondDerivAt_jacDn_scaled (by norm_num) (by norm_num) 1 t).1.const_add 2,
        (hasSecondDerivAt_jacDn_scaled (by norm_num) (by norm_num) 1 t).2⟩)
      hQ0 (fun t ↦ by dsimp only [g'']; rw [div_mul_cancel₀ _ (pow_ne_zero 3 (hQ0 t))])
  refine ⟨g'', hg'', ?_⟩
  intro c
  have him_eq : ∀ t, (hypSolX (2 * √3) B 2 1 (1 / 2) t).im = √(1 / 2) * B * g t := by
    intro t
    have hdenC : ((2 : ℂ) + (jacDn (1 * t) (1 / 2) : ℂ)) ≠ 0 := by exact_mod_cast hQ0 t
    have hcast : hypSolX (2 * √3) B 2 1 (1 / 2) t =
        (((√(1 / 2) * (2 * √3 * jacCn (1 * t) (1 / 2))) / (2 + jacDn (1 * t) (1 / 2)) : ℝ) : ℂ) +
        Complex.I * (((√(1 / 2) * B * g t : ℝ)) : ℂ) := by
      simp only [hypSolX_apply, g]
      push_cast
      field_simp [hdenC]
    rw [hcast, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  obtain ⟨f', hf⟩ := hsol
  have him_ode : HasSecondDerivOn (fun t ↦ (hypSolX (2 * √3) B 2 1 (1 / 2) t).im)
      (fun t ↦ (-((3 / 4 : ℝ) : ℂ) * hypSolX (2 * √3) B 2 1 (1 / 2) t -
        ((1 / 8 : ℝ) : ℂ) * hypSolX (2 * √3) B 2 1 (1 / 2) t ^ 3).im) univ := by
    refine ⟨fun t ↦ (f' t).im, fun t ht ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hf t ht
    exact ⟨Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h1,
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h2⟩
  have him_g : HasSecondDerivOn (fun t ↦ (hypSolX (2 * √3) B 2 1 (1 / 2) t).im)
      (fun t ↦ √(1 / 2) * B * g'' t) univ := by
    obtain ⟨g', hg'⟩ := hg''
    refine ⟨fun t ↦ √(1 / 2) * B * g' t, fun t ht ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hg' t ht
    refine ⟨?_, h2.const_mul (√(1 / 2) * B)⟩
    convert h1.const_mul (√(1 / 2) * B) using 1
    ext s; exact him_eq s
  have heq := hasSecondDerivOn_univ_unique him_g him_ode (ellipticKM (1 / 2))
  set K := ellipticKM (1 / 2)
  have hk2 : (√(1 / 2 : ℝ)) ^ 2 < 1 := sqrt_sq_lt_one_of_mem_Ico (by norm_num) (by norm_num)
  have hcnK : jacCn (1 * K) (1 / 2) = 0 := by
    dsimp only [K]; rw [one_mul, jacCn_apply, ellipticKM_apply]
    exact TauCeti.Real.jacobiCn_legendreK hk2
  have hvalK : hypSolX (2 * √3) B 2 1 (1 / 2) K = Complex.I * ((B * c : ℝ) : ℂ) := by
    have hdenC : ((2 : ℂ) + (jacDn (1 * K) (1 / 2) : ℂ)) ≠ 0 := by exact_mod_cast hQ0 K
    simp only [hypSolX_apply, hcnK, c, g]
    push_cast
    field_simp [hdenC]
    ring
  rw [hvalK] at heq
  have himK : (-((3 / 4 : ℝ) : ℂ) * (Complex.I * ((B * c : ℝ) : ℂ)) -
      ((1 / 8 : ℝ) : ℂ) * (Complex.I * ((B * c : ℝ) : ℂ)) ^ 3).im =
      -(3 / 4) * (B * c) + (1 / 8) * (B * c) ^ 3 := by
    have hI3 : (Complex.I * ((B * c : ℝ) : ℂ)) ^ 3 =
        Complex.I * (-(((B * c) ^ 3 : ℝ) : ℂ)) := by
      calc (Complex.I * ((B * c : ℝ) : ℂ)) ^ 3
          = Complex.I ^ 2 * Complex.I * (((B * c) ^ 3 : ℝ) : ℂ) := by push_cast; ring
        _ = (-1) * Complex.I * (((B * c) ^ 3 : ℝ) : ℂ) := by rw [Complex.I_sq]
        _ = Complex.I * (-(((B * c) ^ 3 : ℝ) : ℂ)) := by ring
    rw [hI3]; simp; norm_cast
  exact heq.trans himK

/-- Counterexample refuting verbatim `Eq. (B48)` (`2 b n B^2 = (D^2 + n - 1) β^2`) for Solution X
(`n = 1 / 2`, `D = 2`, `β = 1`, `a = 3 / 4`, `b = 1 / 8`). -/
theorem hypSolX_eqB48_counterexample :
    ∃ A B D β n a b : ℝ, 0 < n ∧ n < 1 ∧ 1 < D ∧ 0 < a ∧ 0 < b ∧ b = a / 6 ∧
      2 * b * n * B ^ 2 = (D ^ 2 + n - 1) * β ^ 2 ∧ 2 * b * A ^ 2 = (D ^ 2 - 1) * β ^ 2 ∧
      a = (2 - n) * β ^ 2 / 2 ∧ ¬ IsComplexDefocusingCubicSol a b (hypSolX A B D β n) := by
  refine ⟨2 * √3, √28, 2, 1, 1 / 2, 3 / 4, 1 / 8, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_, ?_, by norm_num, ?_⟩
  · rw [Real.sq_sqrt (by norm_num)]; norm_num
  · rw [show (2 * √3) ^ 2 = 4 * √3 ^ 2 by ring, Real.sq_sqrt (by norm_num)]; norm_num
  · intro hbad
    have htrue : IsComplexDefocusingCubicSol (3 / 4) (1 / 8)
        (hypSolX (2 * √3) (√14) 2 1 (1 / 2)) :=
      hypSolX_ode (by norm_num) (by norm_num) (by norm_num)
        (by rw [show (2 * √3) ^ 2 = 4 * √3 ^ 2 by ring, Real.sq_sqrt (by norm_num)]; norm_num)
        (by rw [Real.sq_sqrt (by norm_num)]; norm_num) (by norm_num)
    obtain ⟨g1, hg1, heq1⟩ := hypSolX_half_im_ode_rel htrue
    obtain ⟨g2, hg2, heq2⟩ := hypSolX_half_im_ode_rel hbad
    have hg12 : g1 (ellipticKM (1 / 2)) = g2 (ellipticKM (1 / 2)) :=
      hasSecondDerivOn_univ_unique hg1 hg2 (ellipticKM (1 / 2))
    rw [← hg12] at heq2
    set c := √(1 / 2) * (jacSn (1 * ellipticKM (1 / 2)) (1 / 2) /
      (2 + jacDn (1 * ellipticKM (1 / 2)) (1 / 2)))
    set d := √(1 / 2) * g1 (ellipticKM (1 / 2))
    have hc_pos : 0 < c := by
      have hk2 : (√(1 / 2 : ℝ)) ^ 2 < 1 := sqrt_sq_lt_one_of_mem_Ico (by norm_num) (by norm_num)
      have hsnK : jacSn (1 * ellipticKM (1 / 2)) (1 / 2) = 1 := by
        rw [one_mul, jacSn_apply, ellipticKM_apply]; exact TauCeti.Real.jacobiSn_legendreK hk2
      have hdenK : 0 < 2 + jacDn (1 * ellipticKM (1 / 2)) (1 / 2) :=
        zero_lt_D_add_jacDn (by norm_num) _ _
      dsimp only [c]; rw [hsnK]; positivity
    have h1 : √14 * d = -(3 / 4) * (√14 * c) + (1 / 8) * (√14 * c) ^ 3 := by
      linear_combination heq1
    have h2 : √28 * d = -(3 / 4) * (√28 * c) + (1 / 8) * (√28 * c) ^ 3 := by
      linear_combination heq2
    have h14 : 0 < √14 := Real.sqrt_pos.mpr (by norm_num)
    have h28 : 0 < √28 := Real.sqrt_pos.mpr (by norm_num)
    have h14sq : √14 ^ 2 = 14 := Real.sq_sqrt (by norm_num)
    have h28sq : √28 ^ 2 = 28 := Real.sq_sqrt (by norm_num)
    have hdiff : √28 * (-(3 / 4) * (√14 * c) + (1 / 8) * (√14 * c) ^ 3) -
        √14 * (-(3 / 4) * (√28 * c) + (1 / 8) * (√28 * c) ^ 3) = 0 := by
      rw [← h1, ← h2]; ring
    rw [show √28 * (-(3 / 4) * (√14 * c) + (1 / 8) * (√14 * c) ^ 3) -
        √14 * (-(3 / 4) * (√28 * c) + (1 / 8) * (√28 * c) ^ 3) =
        (1 / 8) * (√14 * √28 * c ^ 3 * (√14 ^ 2 - √28 ^ 2)) by ring, h14sq, h28sq] at hdiff
    have hneg : (1 / 8 : ℝ) * (√14 * √28 * c ^ 3 * (14 - 28)) < 0 := by
      have hp : 0 < (1 / 8 : ℝ) * √14 * √28 * c ^ 3 := by positivity
      linarith
    linarith

/-- Counterexample refuting verbatim `Eq. (B49)` (`A^2 = 6 (1 - D^2 - n) / (n (2 - n))`) for
Solution X (`n = 1 / 2`, `D = 2`, `β = 1`, `a = 3 / 4`, `b = 1 / 8`). -/
theorem hypSolX_eqB49_counterexample :
    ∃ A B D β n a b : ℝ, 0 < n ∧ n < 1 ∧ 1 < D ∧ 0 < a ∧ 0 < b ∧ b = a / 6 ∧
      2 * b * A ^ 2 = (D ^ 2 - 1) * β ^ 2 ∧ 2 * b * B ^ 2 = (D ^ 2 - 1 + n) * β ^ 2 ∧
      a = (2 - n) * β ^ 2 / 2 ∧ IsComplexDefocusingCubicSol a b (hypSolX A B D β n) ∧
      A ^ 2 = 6 * (D ^ 2 - 1) / (2 - n) ∧
      6 * (1 - D ^ 2 - n) / (n * (2 - n)) < 0 ∧
      A ^ 2 ≠ 6 * (1 - D ^ 2 - n) / (n * (2 - n)) := by
  exact ⟨2 * √3, √14, 2, 1, 1 / 2, 3 / 4, 1 / 8, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num,
    by rw [show (2 * √3) ^ 2 = 4 * √3 ^ 2 by ring, Real.sq_sqrt (by norm_num)]; norm_num,
    by rw [Real.sq_sqrt (by norm_num)]; norm_num,
    by norm_num,
    hypSolX_ode (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 * √3) ^ 2 = 4 * √3 ^ 2 by ring, Real.sq_sqrt (by norm_num)]; norm_num)
      (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
      (by norm_num),
    by rw [show (2 * √3) ^ 2 = 4 * √3 ^ 2 by ring, Real.sq_sqrt (by norm_num)]; norm_num,
    by norm_num,
    by intro h
       rw [show (2 * √3) ^ 2 = 4 * √3 ^ 2 by ring, Real.sq_sqrt (by norm_num)] at h
       norm_num at h⟩

/-- Repaired time period `T(n) = 4 K(n) √(3 (D^2 - 1) / (a A^2))` of Solution X
(repairing the copy-pasted `Eq. (B50)` formula). -/
theorem hypSolX_periodic {A B D β n a b : ℝ} (hn0 : 0 < n) (hn1 : n < 1) (hD : 1 < D)
    (hβ : β ≠ 0) (hba : b = a / 6) (hbA : 2 * b * A ^ 2 = (D ^ 2 - 1) * β ^ 2) :
    Function.Periodic (hypSolX A B D β n)
      (4 * ellipticKM n * √(3 * (D ^ 2 - 1) / (a * A ^ 2))) := by
  have hβT : |β| * (4 * ellipticKM n * √(3 * (D ^ 2 - 1) / (a * A ^ 2))) = 4 * ellipticKM n :=
    hyp_period_mul_abs_eq hβ (by nlinarith) hba hbA
  have hper := hyp_periodic_four_km_of_abs hn0.le hn1 hβT
  intro t; have h1 := hper.1 t; have h2 := hper.2.1 t; have h3 := hper.2.2 t
  dsimp only at h1 h2 h3; simp only [hypSolX_apply, h1, h2, h3]

/-- Counterexample refuting verbatim `Eq. (B50)` for Solution X: the verbatim radicand
`6 (1 - D^2 - n) / (n a A^2)` is strictly negative (`< 0`), and even after replacing
`(1 - D^2 - n) / n` by `D^2 - 1`, the factor `6` instead of `3` fails periodicity. -/
theorem hypSolX_eqB50_counterexample :
    ∃ A B D β n a b : ℝ, 0 < n ∧ n < 1 ∧ 1 < D ∧ 0 < a ∧ 0 < b ∧ b = a / 6 ∧
      2 * b * B ^ 2 = (D ^ 2 - 1 + n) * β ^ 2 ∧ 2 * b * A ^ 2 = (D ^ 2 - 1) * β ^ 2 ∧
      a = (2 - n) * β ^ 2 / 2 ∧ IsComplexDefocusingCubicSol a b (hypSolX A B D β n) ∧
      6 * (1 - D ^ 2 - n) / (n * a * A ^ 2) < 0 ∧
      ¬ Function.Periodic (hypSolX A B D β n)
        (4 * ellipticKM n * √(6 * (D ^ 2 - 1) / (a * A ^ 2))) := by
  exact ⟨2 * √3, √14, 2, 1, 1 / 2, 3 / 4, 1 / 8, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num,
    by rw [Real.sq_sqrt (by norm_num)]; norm_num,
    by rw [show (2 * √3) ^ 2 = 4 * √3 ^ 2 by ring, Real.sq_sqrt (by norm_num)]; norm_num,
    by norm_num,
    hypSolX_ode (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (2 * √3) ^ 2 = 4 * √3 ^ 2 by ring, Real.sq_sqrt (by norm_num)]; norm_num)
      (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
      (by norm_num),
    by rw [show (2 * √3) ^ 2 = 4 * √3 ^ 2 by ring, Real.sq_sqrt (by norm_num)]; norm_num,
    by intro hper
       have him := congrArg Complex.im (hper 0)
       have harg : 4 * ellipticKM (1 / 2) *
           √(6 * (2 ^ 2 - 1) / (3 / 4 * (2 * √3) ^ 2)) = 4 * √2 * ellipticKM (1 / 2) := by
         rw [show (2 * √3) ^ 2 = 4 * √3 ^ 2 by ring, Real.sq_sqrt (by norm_num),
           show 6 * ((2 : ℝ) ^ 2 - 1) / (3 / 4 * (4 * 3)) = 2 by norm_num]
         ring
       simp only [hypSolX_apply, one_mul, mul_zero, zero_add, harg] at him
       have hsn := jacSn_four_sqrt_two_km_pos (n := 1 / 2) (by norm_num) (by norm_num)
       have hne := complex_div_ofReal_im_ne_of_pos
         (a0 := √(1 / 2) * (2 * √3 * jacCn 0 (1 / 2)))
         (b0 := √(1 / 2) * (√14 * jacSn 0 (1 / 2)))
         (c0 := 2 + jacDn 0 (1 / 2))
         (a1 := √(1 / 2) * (2 * √3 * jacCn (4 * √2 * ellipticKM (1 / 2)) (1 / 2)))
         (b1 := √(1 / 2) * (√14 * jacSn (4 * √2 * ellipticKM (1 / 2)) (1 / 2)))
         (c1 := 2 + jacDn (4 * √2 * ellipticKM (1 / 2)) (1 / 2))
         (by simp [jacSn_apply, TauCeti.Real.jacobiSn_zero])
         (zero_lt_D_add_jacDn (by norm_num) 0 (1 / 2)).ne'
         (by positivity)
         (zero_lt_D_add_jacDn (by norm_num) _ _)
       apply hne; convert him using 2 <;> push_cast <;> ring⟩

/-! ### 4. Solution XI: rational `sn cn / (1 + B cn^2)` and `Eqs. (B51)–(B56)` -/

/-- Solution XI: rational periodic solution
`θ(t) = A sn(β t, n) cn(β t, n) / (1 + B cn^2(β t, n))` (`Eq. (B51)`). -/
@[expose] noncomputable def hypSolXI (A B β n t : ℝ) : ℝ :=
  A * jacSn (β * t) n * jacCn (β * t) n / (1 + B * jacCn (β * t) n ^ 2)

@[simp]
theorem hypSolXI_apply (A B β n t : ℝ) :
    hypSolXI A B β n t =
      A * jacSn (β * t) n * jacCn (β * t) n / (1 + B * jacCn (β * t) n ^ 2) := rfl

private theorem hypSolXI_denom_ne_zero {n : ℝ} (hn0 : 0 < n) (hn1 : n < 1) (u : ℝ) :
    1 + ((1 - √(1 - n)) / √(1 - n)) * jacCn u n ^ 2 ≠ 0 := by
  have hr0 : 0 < √(1 - n) := Real.sqrt_pos.mpr (by linarith)
  have hr1 : √(1 - n) < 1 := Real.sqrt_lt' one_pos |>.mpr (by norm_num; linarith)
  have hB : 0 < (1 - √(1 - n)) / √(1 - n) := div_pos (sub_pos.mpr hr1) hr0
  have hcn2 : 0 ≤ jacCn u n ^ 2 := sq_nonneg _
  positivity

/-- Sharp positivity threshold for `a = (6 √(1 - n) - 2 + n) β^2 > 0` in Solution XI
(`Eq. (B52)`): on `n ≤ 1`, `6 √(1 - n) - 2 + n > 0` iff `3 - 2 √2 < √(1 - n)`
(equivalently `n < 12 √2 - 16 ≈ 0.97056`, covering `0 < n ≤ 24 / 25`). -/
theorem hypSolXI_a_coeff_pos_iff {n : ℝ} (hn0 : 0 ≤ n) (hn1 : n ≤ 1) :
    0 < 6 * √(1 - n) - 2 + n ↔ 3 - 2 * √2 < √(1 - n) := by
  have hr2 : √(1 - n) ^ 2 = 1 - n := Real.sq_sqrt (by linarith)
  have hr1 : √(1 - n) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have h2r : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2pos : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · intro hpos
    have hsq : (3 - √(1 - n)) ^ 2 < (2 * √2) ^ 2 := by nlinarith
    have hlin : 3 - √(1 - n) < 2 * √2 := by nlinarith
    linarith
  · intro hlt
    have hlin : 3 - √(1 - n) < 2 * √2 := by linarith
    have hsq : (3 - √(1 - n)) ^ 2 < (2 * √2) ^ 2 := by nlinarith
    nlinarith

/-- On `0 ≤ n ≤ 24 / 25`, the linear frequency coefficient `6 √(1 - n) - 2 + n` in `Eq. (B52)` is
strictly positive. -/
theorem hypSolXI_a_coeff_pos_of_le {n : ℝ} (hn0 : 0 ≤ n) (hn : n ≤ 24 / 25) :
    0 < 6 * √(1 - n) - 2 + n := by
  refine (hypSolXI_a_coeff_pos_iff hn0 (by linarith)).mpr ?_
  have h15 : (1 / 5 : ℝ) ≤ √(1 - n) := by
    rw [show (1 / 5 : ℝ) = √((1 / 5) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have h2sq : (14 / 5 : ℝ) ^ 2 < (2 * √2) ^ 2 := by
    rw [show (2 * √2) ^ 2 = 4 * √2 ^ 2 by ring, Real.sq_sqrt (by norm_num)]; norm_num
  have h2 : 14 / 5 < 2 * √2 := by nlinarith [Real.sqrt_nonneg 2]
  linarith

/-- Solution XI satisfies `θ_{tt} = -a θ - b θ^3` (`Eq. (B2)`) when `0 < n < 1`,
`B = (1 - √(1 - n)) / √(1 - n)`, `a = (6 √(1 - n) - 2 + n) β^2`, and
`b A^2 = 8 (1 - √(1 - n))^2 β^2 / √(1 - n)` (`Eqs. (B51)–(B52)`). -/
theorem hypSolXI_ode {A B β n a b : ℝ} (hn0 : 0 < n) (hn1 : n < 1)
    (hB : B = (1 - √(1 - n)) / √(1 - n))
    (ha : a = (6 * √(1 - n) - 2 + n) * β ^ 2)
    (hb : b * A ^ 2 = 8 * (1 - √(1 - n)) ^ 2 * β ^ 2 / √(1 - n)) :
    IsDefocusingCubicSol a b (hypSolXI A B β n) := by
  set r := √(1 - n)
  have hr0 : r ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hr2 : r ^ 2 = 1 - n := Real.sq_sqrt (by linarith)
  have hQ0 : ∀ t, r + (1 - r) * jacCn (β * t) n ^ 2 ≠ 0 := by
    intro t
    have h0 := hypSolXI_denom_ne_zero hn0 hn1 (β * t)
    intro h1; apply h0
    have h2 : 1 + (1 - r) / r * jacCn (β * t) n ^ 2 =
        (r + (1 - r) * jacCn (β * t) n ^ 2) / r := by field_simp [hr0]
    rw [h2, h1, zero_div]
  have hPderiv : ∀ t,
      HasDerivAt (fun s ↦ A * r * jacSn (β * s) n * jacCn (β * s) n)
        (A * r * β * jacDn (β * t) n * (jacCn (β * t) n ^ 2 - jacSn (β * t) n ^ 2)) t ∧
      HasDerivAt (fun s ↦ A * r * β * jacDn (β * s) n * (jacCn (β * s) n ^ 2 - jacSn (β * s) n ^ 2))
        (A * r * β ^ 2 * jacSn (β * t) n * jacCn (β * t) n *
          (-4 - n + 6 * n * jacSn (β * t) n ^ 2)) t := by
    intro t
    obtain ⟨hsn1, _⟩ := hasSecondDerivAt_jacSn_scaled hn0.le hn1 β t
    obtain ⟨hcn1, _⟩ := hasSecondDerivAt_jacCn_scaled hn0.le hn1 β t
    obtain ⟨hdn1, _⟩ := hasSecondDerivAt_jacDn_scaled hn0.le hn1 β t
    refine ⟨?_, ?_⟩
    · convert (hsn1.const_mul (A * r)).mul hcn1 using 1; ring
    · have hsub : HasDerivAt (fun s ↦ jacCn (β * s) n ^ 2 - jacSn (β * s) n ^ 2) _ t :=
        (hcn1.pow 2).sub (hsn1.pow 2)
      convert (hdn1.const_mul (A * r * β)).mul hsub using 1
      have hcn2 : jacCn (β * t) n ^ 2 = 1 - jacSn (β * t) n ^ 2 := by
        linarith [jacSn_sq_add_jacCn_sq (β * t) n]
      have hdn2 := jacDn_sq hn0.le hn1.le (β * t)
      linear_combination A * r * β ^ 2 * jacSn (β * t) n * jacCn (β * t) n *
        (4 * hdn2 + 2 * n * hcn2 - n * jacSn_sq_add_jacCn_sq (β * t) n)
  have hQderiv : ∀ t,
      HasDerivAt (fun s ↦ r + (1 - r) * jacCn (β * s) n ^ 2)
        (2 * (1 - r) * jacCn (β * t) n * (-β * jacSn (β * t) n * jacDn (β * t) n)) t ∧
      HasDerivAt (fun s ↦ 2 * (1 - r) * jacCn (β * s) n * (-β * jacSn (β * s) n * jacDn (β * s) n))
        (2 * (1 - r) * ((-β * jacSn (β * t) n * jacDn (β * t) n) ^ 2 +
          jacCn (β * t) n * (β ^ 2 * ((2 * n - 1) * jacCn (β * t) n -
            2 * n * jacCn (β * t) n ^ 3)))) t := by
    intro t
    obtain ⟨hcn1, hcn2⟩ := hasSecondDerivAt_jacCn_scaled hn0.le hn1 β t
    refine ⟨?_, ?_⟩
    · convert ((hcn1.pow 2).const_mul (1 - r)).const_add r using 1; ring
    · convert (hcn1.const_mul (2 * (1 - r))).mul hcn2 using 1; ring
  have hsol := hasSecondDerivOn_div
    (fun t ↦ A * r * jacSn (β * t) n * jacCn (β * t) n)
    (fun t ↦ A * r * β * jacDn (β * t) n * (jacCn (β * t) n ^ 2 - jacSn (β * t) n ^ 2))
    (fun t ↦ A * r * β ^ 2 * jacSn (β * t) n * jacCn (β * t) n *
      (-4 - n + 6 * n * jacSn (β * t) n ^ 2))
    (fun t ↦ r + (1 - r) * jacCn (β * t) n ^ 2)
    (fun t ↦ 2 * (1 - r) * jacCn (β * t) n * (-β * jacSn (β * t) n * jacDn (β * t) n))
    (fun t ↦ 2 * (1 - r) * ((-β * jacSn (β * t) n * jacDn (β * t) n) ^ 2 +
      jacCn (β * t) n * (β ^ 2 * ((2 * n - 1) * jacCn (β * t) n -
        2 * n * jacCn (β * t) n ^ 3))))
    (fun t ↦ -a * hypSolXI A B β n t - b * hypSolXI A B β n t ^ 3)
    hPderiv hQderiv hQ0 ?_
  · rw [isDefocusingCubicSol_iff]; convert hsol using 1
    ext t; simp only [hypSolXI_apply, hB]; field_simp [hr0]
  · intro t
    set Q := r + (1 - r) * jacCn (β * t) n ^ 2
    have hQt : Q ≠ 0 := hQ0 t
    have hqeq : hypSolXI A B β n t = A * r * jacSn (β * t) n * jacCn (β * t) n / Q := by
      simp only [hypSolXI_apply, hB, Q]; field_simp [hr0]
    have hbr : b * A ^ 2 * r = 8 * (1 - r) ^ 2 * β ^ 2 := by
      rw [hb]; field_simp [hr0]
    rw [hqeq, show (-a * (A * r * jacSn (β * t) n * jacCn (β * t) n / Q) -
        b * (A * r * jacSn (β * t) n * jacCn (β * t) n / Q) ^ 3) * Q ^ 3 =
        -a * (A * r * jacSn (β * t) n * jacCn (β * t) n) * Q ^ 2 -
          (b * A ^ 2 * r) * A * r ^ 2 * jacSn (β * t) n ^ 3 * jacCn (β * t) n ^ 3 by
        field_simp [hQt], ha, hbr]
    have hcn2 : jacCn (β * t) n ^ 2 = 1 - jacSn (β * t) n ^ 2 := by
      linarith [jacSn_sq_add_jacCn_sq (β * t) n]
    have hcn3 : jacCn (β * t) n ^ 3 =
        (1 - jacSn (β * t) n ^ 2) * jacCn (β * t) n := by
      linear_combination jacCn (β * t) n * hcn2
    have hcn5 : jacCn (β * t) n ^ 5 =
        (1 - jacSn (β * t) n ^ 2) ^ 2 * jacCn (β * t) n := by
      linear_combination (jacCn (β * t) n ^ 3 +
        (1 - jacSn (β * t) n ^ 2) * jacCn (β * t) n) * hcn2
    have hcn7 : jacCn (β * t) n ^ 7 =
        (1 - jacSn (β * t) n ^ 2) ^ 3 * jacCn (β * t) n := by
      linear_combination jacCn (β * t) n ^ 5 * hcn2 + (1 - jacSn (β * t) n ^ 2) * hcn5
    have hdn2 : jacDn (β * t) n ^ 2 = 1 - n * jacSn (β * t) n ^ 2 := jacDn_sq hn0.le hn1.le (β * t)
    have hr3 : r ^ 3 = r * (1 - n) := by
      linear_combination r * hr2
    have hr4 : r ^ 4 = (1 - n) ^ 2 := by
      linear_combination (r ^ 2 + (1 - n)) * hr2
    dsimp only [Q]
    ring_nf
    rw [hcn7, hcn5, hcn3, hdn2]
    ring_nf
    rw [hr4, hr3, hr2]
    ring

/-- Hyperbolic pendulum specialization `b = a / 6` for Solution XI:
`A^2 = 48 (1 - √(1 - n))^2 / (√(1 - n) (6 √(1 - n) - (2 - n)))` (`Eq. (B53)`). -/
theorem hypSolXI_pendulum_amplitude {A β n a b : ℝ} (hn1 : n < 1) (ha0 : 0 < a)
    (_hpos : 6 * √(1 - n) - (2 - n) ≠ 0) (hba : b = a / 6)
    (ha : a = (6 * √(1 - n) - 2 + n) * β ^ 2)
    (hb : b * A ^ 2 = 8 * (1 - √(1 - n)) ^ 2 * β ^ 2 / √(1 - n)) :
    A ^ 2 = 48 * (1 - √(1 - n)) ^ 2 / (√(1 - n) * (6 * √(1 - n) - (2 - n))) := by
  have hr0 : √(1 - n) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hβ : β ≠ 0 := fun h0 ↦ ha0.ne' (by rw [ha, h0]; ring)
  have h1 : a * A ^ 2 = 48 * (1 - √(1 - n)) ^ 2 * β ^ 2 / √(1 - n) := by
    rw [hba] at hb; linear_combination 6 * hb
  calc A ^ 2 = (a * A ^ 2) / a := by field_simp [ha0.ne']
    _ = (48 * (1 - √(1 - n)) ^ 2 * β ^ 2 / √(1 - n)) /
          ((6 * √(1 - n) - 2 + n) * β ^ 2) := by rw [h1, ha]
    _ = 48 * (1 - √(1 - n)) ^ 2 / (√(1 - n) * (6 * √(1 - n) - (2 - n))) := by
          have heq : 6 * √(1 - n) - 2 + n = 6 * √(1 - n) - (2 - n) := by ring
          rw [heq]; field_simp [hr0, _hpos, hβ]

/-- Half-periodicity `T(n) = 2 K(n) √(48 (1 - √(1 - n))^2 / (√(1 - n) a A^2))` of Solution XI
(`Eq. (B54)`), using the `2 K(n)`-antiperiodicity of `sn` and `cn`. -/
theorem hypSolXI_periodic {A B β n a b : ℝ} (hn0 : 0 < n) (hn1 : n < 1) (hβ : β ≠ 0)
    (hba : b = a / 6) (hb : b * A ^ 2 = 8 * (1 - √(1 - n)) ^ 2 * β ^ 2 / √(1 - n)) :
    Function.Periodic (hypSolXI A B β n)
      (2 * ellipticKM n * √(48 * (1 - √(1 - n)) ^ 2 / (√(1 - n) * a * A ^ 2))) := by
  have hr0 : 0 < √(1 - n) := Real.sqrt_pos.mpr (by linarith)
  have hr1 : √(1 - n) < 1 := Real.sqrt_lt' one_pos |>.mpr (by norm_num; linarith)
  have hnum_pos : 0 < 48 * (1 - √(1 - n)) ^ 2 := by
    have : 0 < 1 - √(1 - n) := sub_pos.mpr hr1
    positivity
  have haA : a * A ^ 2 = 48 * (1 - √(1 - n)) ^ 2 * β ^ 2 / √(1 - n) := by
    rw [hba] at hb; linear_combination 6 * hb
  have h1 : 48 * (1 - √(1 - n)) ^ 2 / (√(1 - n) * a * A ^ 2) = (1 / |β|) ^ 2 := by
    rw [mul_assoc, haA, ← sq_abs β]; field_simp [hr0.ne', hnum_pos.ne', abs_ne_zero.mpr hβ]
  have hβT : |β| * (2 * ellipticKM n * √(48 * (1 - √(1 - n)) ^ 2 / (√(1 - n) * a * A ^ 2))) =
      2 * ellipticKM n := by
    rw [h1, Real.sqrt_sq (by positivity)]; field_simp [abs_ne_zero.mpr hβ]
  have hk2 : (√n) ^ 2 < 1 := sqrt_sq_lt_one_of_mem_Ico hn0.le hn1
  have hsn_anti : ∀ u, jacSn (u + 2 * ellipticKM n) n = -jacSn u n := by
    intro u; simpa [jacSn_apply, ellipticKM_apply] using TauCeti.Real.jacobiSn_antiperiodic hk2 u
  have hcn_anti : ∀ u, jacCn (u + 2 * ellipticKM n) n = -jacCn u n := by
    intro u; simpa [jacCn_apply, ellipticKM_apply] using TauCeti.Real.jacobiCn_antiperiodic hk2 u
  rcases le_total 0 β with hpos | hneg
  · have hmul : β * (2 * ellipticKM n * √(48 * (1 - √(1 - n)) ^ 2 / (√(1 - n) * a * A ^ 2))) =
        2 * ellipticKM n := by rwa [abs_of_nonneg hpos] at hβT
    intro t
    simp only [hypSolXI_apply, mul_add, hmul, hsn_anti, hcn_anti]
    ring
  · have hmul : β * (2 * ellipticKM n * √(48 * (1 - √(1 - n)) ^ 2 / (√(1 - n) * a * A ^ 2))) =
        -(2 * ellipticKM n) := by
      have h2 : (-β) * (2 * ellipticKM n * √(48 * (1 - √(1 - n)) ^ 2 / (√(1 - n) * a * A ^ 2))) =
          2 * ellipticKM n := by rwa [abs_of_nonpos hneg] at hβT
      linarith
    intro t
    have hsn_sub : jacSn (β * t - 2 * ellipticKM n) n = -jacSn (β * t) n := by
      have h := hsn_anti (β * t - 2 * ellipticKM n)
      rw [sub_add_cancel] at h; linarith
    have hcn_sub : jacCn (β * t - 2 * ellipticKM n) n = -jacCn (β * t) n := by
      have h := hcn_anti (β * t - 2 * ellipticKM n)
      rw [sub_add_cancel] at h; linarith
    simp only [hypSolXI_apply, mul_add, hmul, ← sub_eq_add_neg, hsn_sub, hcn_sub]
    ring

/-- Jacobi elliptic addition identity (`Eq. (B55)`):
`dn(y - Δ, n) - dn(y + Δ, n) = 2 n sn(Δ, n) cn(Δ, n) sn(y, n) cn(y, n) /
  (dn^2(Δ, n) (1 + (n sn^2(Δ, n) / dn^2(Δ, n)) cn^2(y, n)))`. -/
theorem jacDn_sub_sub_jacDn_add {n : ℝ} (hn0 : 0 < n) (hn1 : n < 1) (Δ y : ℝ) :
    jacDn (y - Δ) n - jacDn (y + Δ) n =
      2 * n * jacSn Δ n * jacCn Δ n * jacSn y n * jacCn y n /
        (jacDn Δ n ^ 2 * (1 + (n * jacSn Δ n ^ 2 / jacDn Δ n ^ 2) * jacCn y n ^ 2)) := by
  have hk2 : (√n) ^ 2 < 1 := sqrt_sq_lt_one_of_mem_Ico hn0.le hn1
  have hden_pos : 0 < 1 - (√n) ^ 2 * jacSn y n ^ 2 * jacSn Δ n ^ 2 :=
    TauCeti.Real.one_sub_sq_mul_jacobiSn_sq_mul_jacobiSn_sq_pos hk2 y Δ
  rw [Real.sq_sqrt hn0.le] at hden_pos
  have hden : 1 - n * jacSn y n ^ 2 * jacSn Δ n ^ 2 ≠ 0 := hden_pos.ne'
  have hadd : jacDn (y + Δ) n =
      (jacDn y n * jacDn Δ n - n * jacSn y n * jacCn y n * jacSn Δ n * jacCn Δ n) /
        (1 - n * jacSn y n ^ 2 * jacSn Δ n ^ 2) := by
    simpa only [jacSn_apply, jacCn_apply, jacDn_apply, Real.sq_sqrt hn0.le] using
      TauCeti.Real.jacobiDn_add hk2 y Δ
  have hsub : jacDn (y - Δ) n =
      (jacDn y n * jacDn Δ n + n * jacSn y n * jacCn y n * jacSn Δ n * jacCn Δ n) /
        (1 - n * jacSn y n ^ 2 * jacSn Δ n ^ 2) := by
    have h := TauCeti.Real.jacobiDn_add hk2 y (-Δ)
    rw [← sub_eq_add_neg, Real.sq_sqrt hn0.le, TauCeti.Real.jacobiSn_neg,
      TauCeti.Real.jacobiCn_neg, TauCeti.Real.jacobiDn_neg] at h
    simpa only [jacSn_apply, jacCn_apply, jacDn_apply, mul_neg, neg_mul, neg_sq,
      sub_neg_eq_add] using h
  have hsc : jacSn y n ^ 2 + jacCn y n ^ 2 = 1 := jacSn_sq_add_jacCn_sq y n
  have hdn2 : jacDn Δ n ^ 2 = 1 - n * jacSn Δ n ^ 2 := jacDn_sq hn0.le hn1.le Δ
  have hdn0 : jacDn Δ n ≠ 0 := (jacDn_pos hn0.le hn1 Δ).ne'
  have hden_eq : jacDn Δ n ^ 2 * (1 + (n * jacSn Δ n ^ 2 / jacDn Δ n ^ 2) * jacCn y n ^ 2) =
      1 - n * jacSn y n ^ 2 * jacSn Δ n ^ 2 := by
    have hmul : jacDn Δ n ^ 2 * (1 + (n * jacSn Δ n ^ 2 / jacDn Δ n ^ 2) * jacCn y n ^ 2) =
        jacDn Δ n ^ 2 + n * jacSn Δ n ^ 2 * jacCn y n ^ 2 := by
      field_simp [pow_ne_zero 2 hdn0]
    rw [hmul, hdn2]
    linear_combination (n * jacSn Δ n ^ 2) * hsc
  rw [hsub, hadd, ← sub_div, ← hden_eq]
  congr 1; ring

private theorem jacHalfK_values {n : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1) :
    jacSn (ellipticKM n / 2) n ^ 2 = 1 / (1 + √(1 - n)) ∧
      jacCn (ellipticKM n / 2) n ^ 2 = √(1 - n) / (1 + √(1 - n)) ∧
      jacDn (ellipticKM n / 2) n ^ 2 = √(1 - n) ∧
      0 < jacSn (ellipticKM n / 2) n ∧
      0 < jacCn (ellipticKM n / 2) n := by
  have hk2 : (√n) ^ 2 < 1 := sqrt_sq_lt_one_of_mem_Ico hn0 hn1
  set u := ellipticKM n / 2
  set r := √(1 - n)
  have hr0 : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hr1 : r ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hr2 : r ^ 2 = 1 - n := Real.sq_sqrt (by linarith)
  have hK : u + u = ellipticKM n := add_halves _
  have hcnK : jacCn (u + u) n = 0 := by
    rw [hK, jacCn_apply, ellipticKM_apply]
    exact TauCeti.Real.jacobiCn_legendreK hk2
  have hcn_add := TauCeti.Real.jacobiCn_add hk2 u u
  rw [← jacCn_apply, ← jacSn_apply, ← jacDn_apply, Real.sq_sqrt hn0, hcnK] at hcn_add
  have hden_pos : 0 < 1 - n * jacSn u n ^ 2 * jacSn u n ^ 2 := by
    have h := TauCeti.Real.one_sub_sq_mul_jacobiSn_sq_mul_jacobiSn_sq_pos hk2 u u
    rwa [Real.sq_sqrt hn0, ← jacSn_apply] at h
  have hnum0 : jacCn u n ^ 2 - jacSn u n ^ 2 * jacDn u n ^ 2 = 0 := by
    have h := (div_eq_zero_iff.mp hcn_add.symm).resolve_right hden_pos.ne'
    simp only [← jacCn_apply] at h
    linear_combination h
  have hcn2 : jacCn u n ^ 2 = 1 - jacSn u n ^ 2 := by linarith [jacSn_sq_add_jacCn_sq u n]
  have hdn2 : jacDn u n ^ 2 = 1 - n * jacSn u n ^ 2 := jacDn_sq hn0 hn1.le u
  have hsn_le : jacSn u n ^ 2 ≤ 1 := by linarith [sq_nonneg (jacCn u n)]
  have hquad : (1 - (1 + r) * jacSn u n ^ 2) * (1 - (1 - r) * jacSn u n ^ 2) = 0 := by
    rw [hcn2, hdn2] at hnum0
    linear_combination hnum0 - jacSn u n ^ 4 * hr2
  have hfac2 : 0 < 1 - (1 - r) * jacSn u n ^ 2 := by nlinarith
  have hfac1 : 1 - (1 + r) * jacSn u n ^ 2 = 0 :=
    (mul_eq_zero.mp hquad).resolve_right hfac2.ne'
  have hsn2 : jacSn u n ^ 2 = 1 / (1 + r) := by
    rw [eq_div_iff (by linarith)]; linarith
  have hcn2' : jacCn u n ^ 2 = r / (1 + r) := by
    rw [hcn2, hsn2]; field_simp [show 1 + r ≠ 0 by linarith]; ring
  have hdn2' : jacDn u n ^ 2 = r := by
    rw [hdn2, hsn2]; field_simp [show 1 + r ≠ 0 by linarith]
    linear_combination -hr2
  have hKpos : 0 < ellipticKM n := ellipticKM_pos_of_mem_Ico hn0 hn1
  have hmono := TauCeti.Real.strictMono_jacobiAm (√n)
  have ham0 : 0 < TauCeti.Real.jacobiAm (√n) u := by
    rw [← TauCeti.Real.jacobiAm_zero (√n)]; exact hmono (by linarith)
  have hamK : TauCeti.Real.jacobiAm (√n) u < Real.pi / 2 := by
    rw [← TauCeti.Real.jacobiAm_legendreK hk2, ← ellipticKM_apply]; exact hmono (by linarith)
  refine ⟨hsn2, hcn2', hdn2', ?_, ?_⟩
  · rw [jacSn_apply, TauCeti.Real.jacobiSn_def]
    exact Real.sin_pos_of_pos_of_lt_pi ham0 (by linarith [Real.pi_pos])
  · rw [jacCn_apply, TauCeti.Real.jacobiCn_def]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hamK⟩

/-- Repaired two-pulse superposition formula for Solution XI (`Eq. (B56)` without the
extraneous `1 / a` prefactor):
`θ(t) = ± (2 √3 / √(6 √(1 - n) - (2 - n))) (dn(β t - K(n)/2, n) - dn(β t + K(n)/2, n))`. -/
theorem hypSolXI_two_pulse_repaired {A B β n : ℝ} (hn0 : 0 < n) (hn1 : n < 1)
    (hpos : 0 < 6 * √(1 - n) - (2 - n))
    (hB : B = (1 - √(1 - n)) / √(1 - n))
    (hA : A ^ 2 = 48 * (1 - √(1 - n)) ^ 2 / (√(1 - n) * (6 * √(1 - n) - (2 - n)))) :
    (∀ t, hypSolXI A B β n t =
      2 * √3 / √(6 * √(1 - n) - (2 - n)) *
        (jacDn (β * t - ellipticKM n / 2) n - jacDn (β * t + ellipticKM n / 2) n)) ∨
    (∀ t, hypSolXI A B β n t =
      -(2 * √3 / √(6 * √(1 - n) - (2 - n))) *
        (jacDn (β * t - ellipticKM n / 2) n - jacDn (β * t + ellipticKM n / 2) n)) := by
  set r := √(1 - n)
  set D := 6 * r - (2 - n)
  have hr0 : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hr1 : r < 1 := Real.sqrt_lt' one_pos |>.mpr (by norm_num; linarith)
  have hr2 : r ^ 2 = 1 - n := Real.sq_sqrt (by linarith)
  have hDpos : 0 < D := hpos
  obtain ⟨hsn2, hcn2, hdn2, hsn_pos, hcn_pos⟩ := jacHalfK_values hn0.le hn1
  change jacSn (ellipticKM n / 2) n ^ 2 = 1 / (1 + r) at hsn2
  change jacCn (ellipticKM n / 2) n ^ 2 = r / (1 + r) at hcn2
  change jacDn (ellipticKM n / 2) n ^ 2 = r at hdn2
  have hB_half : n * jacSn (ellipticKM n / 2) n ^ 2 / jacDn (ellipticKM n / 2) n ^ 2 = B := by
    rw [hsn2, hdn2, hB]; field_simp [hr0.ne', show 1 + r ≠ 0 by linarith]
    linear_combination hr2
  have hprod : jacSn (ellipticKM n / 2) n * jacCn (ellipticKM n / 2) n = √r / (1 + r) := by
    have hsq : (jacSn (ellipticKM n / 2) n * jacCn (ellipticKM n / 2) n) ^ 2 =
        (√r / (1 + r)) ^ 2 := by
      rw [mul_pow, hsn2, hcn2, div_pow, Real.sq_sqrt hr0.le]
      field_simp [show 1 + r ≠ 0 by linarith]
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
  have hpref_half : 2 * n * jacSn (ellipticKM n / 2) n * jacCn (ellipticKM n / 2) n /
      jacDn (ellipticKM n / 2) n ^ 2 = 2 * (1 - r) / √r := by
    rw [mul_assoc (2 * n), hprod, hdn2]
    have hsr2 : √r ^ 2 = r := Real.sq_sqrt hr0.le
    have hsr0 : √r ≠ 0 := (Real.sqrt_pos.mpr hr0).ne'
    field_simp [hr0.ne', hsr0, show 1 + r ≠ 0 by linarith]
    rw [hsr2]; linear_combination r * hr2
  have hAsq : A ^ 2 = (4 * (1 - r) * √3 / (√r * √D)) ^ 2 := by
    rw [hA, div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt hr0.le, Real.sq_sqrt hDpos.le]
    ring
  have hident : ∀ t, jacDn (β * t - ellipticKM n / 2) n - jacDn (β * t + ellipticKM n / 2) n =
      (2 * (1 - r) / √r) * jacSn (β * t) n * jacCn (β * t) n /
        (1 + B * jacCn (β * t) n ^ 2) := by
    intro t
    rw [jacDn_sub_sub_jacDn_add hn0 hn1 (ellipticKM n / 2) (β * t), hB_half,
      ← div_div, show 2 * n * jacSn (ellipticKM n / 2) n * jacCn (ellipticKM n / 2) n *
        jacSn (β * t) n * jacCn (β * t) n / jacDn (ellipticKM n / 2) n ^ 2 =
        (2 * n * jacSn (ellipticKM n / 2) n * jacCn (ellipticKM n / 2) n /
          jacDn (ellipticKM n / 2) n ^ 2) * jacSn (β * t) n * jacCn (β * t) n by ring,
      hpref_half]
  have hsr0 : √r ≠ 0 := (Real.sqrt_pos.mpr hr0).ne'
  have hsD0 : √D ≠ 0 := (Real.sqrt_pos.mpr hDpos).ne'
  have hr1ne : 1 - r ≠ 0 := (sub_pos.mpr hr1).ne'
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hAsq with hApos | hAneg
  · left; intro t
    rw [hypSolXI_apply, hident t, hApos]
    field_simp [hsr0, hsD0, hr1ne]; ring
  · right; intro t
    rw [hypSolXI_apply, hident t, hAneg]
    field_simp [hsr0, hsD0, hr1ne]; ring

/-- Counterexample refuting verbatim `Eq. (B56)` (which includes an extraneous `1 / a` factor)
for Solution XI (`n = 24 / 25`, `β = 5`, `a = 4`, `b = 2 / 3`, `A = 8 √15`, `B = 4`). -/
theorem hypSolXI_eqB56_counterexample :
    ∃ A B β n a b : ℝ, 0 < n ∧ n ≤ 24 / 25 ∧ 0 < a ∧ 0 < b ∧ b = a / 6 ∧
      B = (1 - √(1 - n)) / √(1 - n) ∧ a = (6 * √(1 - n) - 2 + n) * β ^ 2 ∧
      b * A ^ 2 = 8 * (1 - √(1 - n)) ^ 2 * β ^ 2 / √(1 - n) ∧
      IsDefocusingCubicSol a b (hypSolXI A B β n) ∧
      ∃ t : ℝ, hypSolXI A B β n t ≠
        2 / a * √(3 / (6 * √(1 - n) - (2 - n))) *
          (jacDn (β * t - ellipticKM n / 2) n - jacDn (β * t + ellipticKM n / 2) n) := by
  have hr : √(1 - (24 / 25 : ℝ)) = 1 / 5 := by
    rw [show (1 - (24 / 25 : ℝ)) = (1 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨8 * √15, 4, 5, 24 / 25, 4, 2 / 3, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hr]; norm_num
  · rw [hr]; norm_num
  · rw [hr, show (8 * √15) ^ 2 = 64 * √15 ^ 2 by ring, Real.sq_sqrt (by norm_num)]; norm_num
  · exact hypSolXI_ode (by norm_num) (by norm_num) (by rw [hr]; norm_num) (by rw [hr]; norm_num)
      (by rw [hr, show (8 * √15) ^ 2 = 64 * √15 ^ 2 by ring, Real.sq_sqrt (by norm_num)]; norm_num)
  · have hbranch := hypSolXI_two_pulse_repaired (A := 8 * √15) (B := 4) (β := 5) (n := 24 / 25)
      (by norm_num) (by norm_num) (by rw [hr]; norm_num) (by rw [hr]; norm_num)
      (by rw [hr, show (8 * √15) ^ 2 = 64 * √15 ^ 2 by ring, Real.sq_sqrt (by norm_num)]; norm_num)
    refine ⟨ellipticKM (24 / 25) / 10, ?_⟩
    have harg : 5 * (ellipticKM (24 / 25) / 10) = ellipticKM (24 / 25) / 2 := by ring
    have hdn0 : jacDn (ellipticKM (24 / 25) / 2 - ellipticKM (24 / 25) / 2) (24 / 25) = 1 := by
      rw [sub_self, jacDn_apply]; exact TauCeti.Real.jacobiDn_zero _
    have hdnK : jacDn (ellipticKM (24 / 25) / 2 + ellipticKM (24 / 25) / 2) (24 / 25) = 1 / 5 := by
      rw [add_halves, jacDn_apply, ellipticKM_apply,
        TauCeti.Real.jacobiDn_legendreK (sqrt_sq_lt_one_of_mem_Ico (by norm_num) (by norm_num)),
        Real.sq_sqrt (by norm_num), hr]
    have hdiff : jacDn (5 * (ellipticKM (24 / 25) / 10) - ellipticKM (24 / 25) / 2) (24 / 25) -
        jacDn (5 * (ellipticKM (24 / 25) / 10) + ellipticKM (24 / 25) / 2) (24 / 25) = 4 / 5 := by
      rw [harg, hdn0, hdnK]; norm_num
    have hden_val : √(6 * √(1 - (24 / 25 : ℝ)) - (2 - 24 / 25)) = 2 / 5 := by
      rw [hr, show 6 * (1 / 5 : ℝ) - (2 - 24 / 25) = (2 / 5) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hsol_val : hypSolXI (8 * √15) 4 5 (24 / 25) (ellipticKM (24 / 25) / 10) = 4 * √3 := by
      rcases hbranch with hpos_br | hneg_br
      · rw [hpos_br, hdiff, hden_val]; ring
      · exfalso
        have hlt : hypSolXI (8 * √15) 4 5 (24 / 25) (ellipticKM (24 / 25) / 10) < 0 := by
          rw [hneg_br, hdiff, hden_val]
          have : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
          linarith
        obtain ⟨_, _, _, hsn_p, hcn_p⟩ := jacHalfK_values (n := 24 / 25) (by norm_num) (by norm_num)
        have hge : 0 ≤ hypSolXI (8 * √15) 4 5 (24 / 25) (ellipticKM (24 / 25) / 10) := by
          simp only [hypSolXI_apply, harg]
          have : 0 < 8 * √15 := by positivity
          positivity
        linarith
    rw [hsol_val, hdiff, Real.sqrt_div (by norm_num), hden_val]
    have h3pos : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
    linarith

end Papers.arxiv_2512_12169
