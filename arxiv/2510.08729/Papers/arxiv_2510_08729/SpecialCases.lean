module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanchita Pramanik, Timir Karmakar, "An
   investigation into the combined effect of steady and pulsatile flow within a wavy channel
   filled with an anisotropic porous medium", arXiv:2510.08729 (v1),
   https://arxiv.org/abs/2510.08729v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_08729.Defs
public import Papers.arxiv_2510_08729.LeadingOrder
public import Papers.arxiv_2510_08729.FirstOrder
public import Papers.arxiv_2510_08729.Formulation
public import Papers.arxiv_2510_08729.ShearAndBoundaryLayer
public import Papers.arxiv_2510_08729.DarcyAsymptotics
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Section 6: Special Cases and Full-Pipeline Joint Non-Vacuity Witnesses

Formalization of Section 6 (`manuscript.tex:750-776`, "Some special cases") and full-pipeline
joint non-vacuity witnesses for Pramanik–Karmakar (`arXiv:2510.08729v1`) under standard Lean
axioms:

1. **Flat-channel ($a = 0$, $M = 1$) reduction** (`manuscript.tex:750-753`): for unperturbed
   clear-fluid channel geometry `wavyWall 0 = fun _ ↦ 1`, the leading-order pulsatile axial
   velocity `up0 α Wo 1 (wavyWall 0) x y * exp (i Wo t)` reduces to `flatPulsatileU0 α Wo y t`
   (Eq. (752)), `P1` and `a1` are constant in `x`, and `vp0`, `firstOrderF`, `firstOrderG`,
   `c1Coeff`, `c3Coeff`, `up1`, `vp1`, `Pp1` vanish identically.
2. **Complex signum `csgn` and square-root branch resolution** (`manuscript.tex:770-775`):
   definition of `csgn` (matching Eq. (771) with `csgn 0 = 0`), proof of the exact global identity
   `Complex.sqrt (z ^ 2) = csgn z * z` for all `z : ℂ`, and proof that `0 < (etaParam Wo).re`
   and `csgn (etaParam Wo) = 1` for all `Wo ≠ 0`.
3. **Loudon–Tordesillas clear-flow $O(\alpha^2)$ asymptotics** (`manuscript.tex:755-769`):
   definition of `loudonTordesillasU0` (Eq. (767)), exact equivalence with the classical Womersley
   clear-flow profile, and rigorous `Asymptotics.IsBigO` proofs as `α → 0` for Eqs. (757), (760),
   (763), and (767).
4. **Full-pipeline joint non-vacuity witnesses** on the wavy channel parameter set
   `a = 3 / 10, α = 10, M = 1, lam = 7 / 4, Wo = 100` (`nonvacuous_wavyChannel_bvps` and
   `nonvacuous_full_pipeline_wavyChannel`).

## Source correspondence

- `manuscript.tex:750-776` (Section 6: Some special cases, Eqs. (752)-(775)).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_08729

open Complex Filter MeasureTheory Real Set
open scoped Asymptotics ContDiff Topology

/-! ### 1. Flat-Channel (`a = 0`, `M = 1`) Reduction -/

/-- Unperturbed flat channel wall profile `wavyWall 0 = fun _ ↦ 1`. -/
theorem wavyWall_zero_eq : wavyWall 0 = fun _ ↦ 1 := by
  funext x
  rw [wavyWall_apply, zero_mul, add_zero]

theorem wavyWall_zero_apply (x : ℝ) : wavyWall 0 x = 1 := by
  rw [wavyWall_apply, zero_mul, add_zero]

theorem wavyWall_zero_pos (x : ℝ) : 0 < wavyWall 0 x := by
  rw [wavyWall_zero_apply]
  exact one_pos

/-- Flat-channel clear-fluid ($a = 0$, $M = 1$) pulsatile axial velocity profile. -/
def flatPulsatileU0 (α Wo y t : ℝ) : ℂ :=
  ((Complex.cosh (xiParam α Wo * (y : ℂ)) - Complex.cosh (xiParam α Wo)) * xiParam α Wo /
    (Complex.sinh (xiParam α Wo) - xiParam α Wo * Complex.cosh (xiParam α Wo))) *
    Complex.exp (Complex.I * ((Wo * t : ℝ) : ℂ))

theorem flatPulsatileU0_def :
    flatPulsatileU0 = fun (α Wo y t : ℝ) ↦
      ((Complex.cosh (xiParam α Wo * (y : ℂ)) - Complex.cosh (xiParam α Wo)) * xiParam α Wo /
        (Complex.sinh (xiParam α Wo) - xiParam α Wo * Complex.cosh (xiParam α Wo))) *
        Complex.exp (Complex.I * ((Wo * t : ℝ) : ℂ)) := by rfl

@[simp]
theorem flatPulsatileU0_apply (α Wo y t : ℝ) :
    flatPulsatileU0 α Wo y t =
      ((Complex.cosh (xiParam α Wo * (y : ℂ)) - Complex.cosh (xiParam α Wo)) * xiParam α Wo /
        (Complex.sinh (xiParam α Wo) - xiParam α Wo * Complex.cosh (xiParam α Wo))) *
        Complex.exp (Complex.I * ((Wo * t : ℝ) : ℂ)) := by rfl

/-- Expression of `xiParam α Wo` as the complex square root of `α ^ 2 + etaParam Wo ^ 2`. -/
theorem xiParam_eq_sqrt_sq_add_etaParam_sq (α Wo : ℝ) :
    xiParam α Wo = Complex.sqrt ((α ^ 2 : ℂ) + etaParam Wo ^ 2) := by
  rw [xiParam_def, etaParam_sq]

/-- Equivalence of `flatPulsatileU0` with the explicit `Complex.sqrt (α ^ 2 + etaParam Wo ^ 2)`
formulation. -/
theorem flatPulsatileU0_eq_sqrt_etaParam (α Wo y t : ℝ) :
    flatPulsatileU0 α Wo y t =
      ((Complex.cosh (Complex.sqrt ((α ^ 2 : ℂ) + etaParam Wo ^ 2) * (y : ℂ)) -
          Complex.cosh (Complex.sqrt ((α ^ 2 : ℂ) + etaParam Wo ^ 2))) *
        Complex.sqrt ((α ^ 2 : ℂ) + etaParam Wo ^ 2) /
        (Complex.sinh (Complex.sqrt ((α ^ 2 : ℂ) + etaParam Wo ^ 2)) -
          Complex.sqrt ((α ^ 2 : ℂ) + etaParam Wo ^ 2) *
            Complex.cosh (Complex.sqrt ((α ^ 2 : ℂ) + etaParam Wo ^ 2)))) *
        Complex.exp (Complex.I * ((Wo * t : ℝ) : ℂ)) := by
  rw [flatPulsatileU0_apply, xiParam_eq_sqrt_sq_add_etaParam_sq]

/-- Reduction of the general leading-order pulsatile axial velocity `up0` to `flatPulsatileU0`
when `a = 0` (`H = wavyWall 0`) and `M = 1` for `α ≠ 0`. -/
theorem up0_flat_eq {α : ℝ} (hα : α ≠ 0) (Wo x y t : ℝ) :
    up0 α Wo 1 (wavyWall 0) x y * Complex.exp (Complex.I * ((Wo * t : ℝ) : ℂ)) =
      flatPulsatileU0 α Wo y t := by
  have hH : 0 < wavyWall 0 x := wavyWall_zero_pos x
  rw [up0_eq_a1_mul_sub hα one_pos hH y, a1_eq hα one_pos hH, leadingDenom_apply,
    wavyWall_zero_apply, Real.sqrt_one, Complex.ofReal_one, div_one, mul_one,
    flatPulsatileU0_apply]
  ring

/-- Constancy of `leadingDenom` in `x` on the flat channel `a = 0, M = 1`. -/
theorem leadingDenom_flat_const (α Wo : ℝ) :
    leadingDenom α Wo 1 (wavyWall 0) = fun _ ↦
      Complex.sinh (xiParam α Wo) - xiParam α Wo * Complex.cosh (xiParam α Wo) := by
  funext x
  rw [leadingDenom_apply, wavyWall_zero_apply, Real.sqrt_one, Complex.ofReal_one, div_one,
    mul_one, one_mul]

/-- Constancy of the leading-order pressure gradient `P1` in `x` when `a = 0` and `M = 1`. -/
theorem P1_flat_const (α Wo : ℝ) :
    P1 α Wo 1 (wavyWall 0) = fun _ ↦ P1 α Wo 1 (wavyWall 0) 0 := by
  funext x
  simp only [P1_apply, leadingDenom_apply, wavyWall_zero_apply]

theorem P1_flat_apply (α Wo x : ℝ) :
    P1 α Wo 1 (wavyWall 0) x = P1 α Wo 1 (wavyWall 0) 0 :=
  congrFun (P1_flat_const α Wo) x

/-- Constancy of the leading-order coefficient `a1` in `x` when `a = 0` and `M = 1`. -/
theorem a1_flat_const (α Wo : ℝ) :
    a1 α Wo 1 (wavyWall 0) = fun _ ↦ a1 α Wo 1 (wavyWall 0) 0 := by
  funext x
  simp only [a1_apply, P1_flat_apply, wavyWall_zero_apply]

theorem a1_flat_apply (α Wo x : ℝ) :
    a1 α Wo 1 (wavyWall 0) x = a1 α Wo 1 (wavyWall 0) 0 :=
  congrFun (a1_flat_const α Wo) x

/-- Vanishing of the leading-order transverse velocity `vp0` on the flat channel
`a = 0, M = 1`. -/
theorem vp0_flat_eq_zero (α Wo x y : ℝ) : vp0 α Wo 1 (wavyWall 0) x y = 0 := by
  rw [vp0_apply, P1_flat_const α Wo, a1_flat_const α Wo, deriv_const, deriv_const]
  simp

/-- Vanishing of the particular-solution forcing `firstOrderF` on the flat channel. -/
theorem firstOrderF_flat_eq_zero (α lam Wo x y : ℝ) :
    firstOrderF α lam Wo 1 (wavyWall 0) x y = 0 := by
  have hdP : deriv (P1 α Wo 1 (wavyWall 0)) = fun _ ↦ (0 : ℂ) := by
    funext t
    rw [P1_flat_const α Wo, deriv_const]
  have hda : deriv (a1 α Wo 1 (wavyWall 0)) = fun _ ↦ (0 : ℂ) := by
    funext t
    rw [a1_flat_const α Wo, deriv_const]
  rw [firstOrderF_apply, hdP, hda, deriv_const]
  simp

/-- Vanishing of the integral `firstOrderG` on the flat channel `a = 0, M = 1`. -/
theorem firstOrderG_flat_eq_zero (α lam Wo x : ℝ) :
    firstOrderG α lam Wo 1 (wavyWall 0) x = 0 := by
  rw [firstOrderG_apply]
  have hfun : (fun y ↦ firstOrderF α lam Wo 1 (wavyWall 0) x y) = fun _ ↦ 0 := by
    funext y
    exact firstOrderF_flat_eq_zero α lam Wo x y
  rw [hfun, intervalIntegral.integral_zero]

/-- Vanishing of the first-order cosh coefficient `c1Coeff` on the flat channel. -/
theorem c1Coeff_flat_eq_zero (α lam Wo x : ℝ) :
    c1Coeff α lam Wo 1 (wavyWall 0) x = 0 := by
  rw [c1Coeff_apply, firstOrderG_flat_eq_zero, firstOrderF_flat_eq_zero]
  simp

/-- Vanishing of the first-order constant coefficient `c3Coeff` on the flat channel. -/
theorem c3Coeff_flat_eq_zero (α lam Wo x : ℝ) :
    c3Coeff α lam Wo 1 (wavyWall 0) x = 0 := by
  rw [c3Coeff_apply, c1Coeff_flat_eq_zero, firstOrderF_flat_eq_zero]
  simp

/-- Vanishing of the first-order axial velocity correction `up1` on the flat channel
`a = 0, M = 1`. -/
theorem up1_flat_eq_zero (α lam Wo x y : ℝ) :
    up1 α lam Wo 1 (wavyWall 0) x y = 0 := by
  rw [up1_apply, c1Coeff_flat_eq_zero, c3Coeff_flat_eq_zero, firstOrderF_flat_eq_zero]
  simp

/-- Vanishing of the first-order transverse velocity correction `vp1` on the flat channel
`a = 0, M = 1`. -/
theorem vp1_flat_eq_zero (α lam Wo x y : ℝ) :
    vp1 α lam Wo 1 (wavyWall 0) x y = 0 := by
  have hpX : ∀ s : ℝ, partialX (up1 α lam Wo 1 (wavyWall 0)) x s = 0 := fun s ↦ by
    have hfun : (fun x' : ℝ ↦ up1 α lam Wo 1 (wavyWall 0) x' s) = fun _ ↦ 0 := by
      funext x'
      exact up1_flat_eq_zero α lam Wo x' s
    rw [partialX_apply, hfun, deriv_const]
  rw [vp1_apply]
  simp_rw [hpX]
  simp

/-- Vanishing of the first-order pressure correction `Pp1` on the flat channel `a = 0, M = 1`. -/
theorem Pp1_flat_eq_zero (α lam Wo x y : ℝ) :
    Pp1 α lam Wo 1 (wavyWall 0) x y = 0 := by
  have hdP : deriv (P1 α Wo 1 (wavyWall 0)) = fun _ ↦ (0 : ℂ) := by
    funext t
    rw [P1_flat_const α Wo, deriv_const]
  have hda : deriv (a1 α Wo 1 (wavyWall 0)) = fun _ ↦ (0 : ℂ) := by
    funext t
    rw [a1_flat_const α Wo, deriv_const]
  have hc3 : c3Coeff α lam Wo 1 (wavyWall 0) = fun _ ↦ (0 : ℂ) := by
    funext t
    exact c3Coeff_flat_eq_zero α lam Wo t
  rw [Pp1_apply, hdP, hda, hc3]
  simp

/-- On the flat channel `a = 0, M = 1`, `(up0, vp0, Pp0)` solves `IsLeadingOrderPulsatile`
and the identically zero triple `(0, 0, 0)` solves `IsFirstOrderPulsatile`. -/
theorem flat_isLeadingOrder_and_firstOrder {α : ℝ} (hα : α ≠ 0) (lam Wo : ℝ) :
    IsLeadingOrderPulsatile 1 α Wo (wavyWall 0)
        (up0 α Wo 1 (wavyWall 0)) (vp0 α Wo 1 (wavyWall 0)) (Pp0 α Wo 1 (wavyWall 0)) ∧
      IsFirstOrderPulsatile 1 α lam Wo (wavyWall 0)
        (up0 α Wo 1 (wavyWall 0)) (vp0 α Wo 1 (wavyWall 0))
        (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) := by
  have hu1 : up1 α lam Wo 1 (wavyWall 0) = fun _ _ ↦ 0 := by
    ext x y
    exact up1_flat_eq_zero α lam Wo x y
  have hv1 : vp1 α lam Wo 1 (wavyWall 0) = fun _ _ ↦ 0 := by
    ext x y
    exact vp1_flat_eq_zero α lam Wo x y
  have hP1 : Pp1 α lam Wo 1 (wavyWall 0) = fun _ _ ↦ 0 := by
    ext x y
    exact Pp1_flat_eq_zero α lam Wo x y
  refine ⟨isLeadingOrderPulsatile_solution hα one_pos wavyWall_zero_pos (contDiff_wavyWall 0), ?_⟩
  have hsol := isFirstOrderPulsatile_solution (lam := lam) (Wo := Wo) hα one_pos
    wavyWall_zero_pos (contDiff_wavyWall 0)
  rwa [hu1, hv1, hP1] at hsol

/-! ### 2. Complex Signum `csgn` and Branch-Cut Resolution -/

/-- Complex signum function on `ℂ` returning `1` on the open right half-plane and positive
imaginary axis, `-1` on the open left half-plane and negative imaginary axis, and `0` at `0`. -/
def csgn (z : ℂ) : ℂ :=
  if 0 < z.re ∨ (z.re = 0 ∧ 0 < z.im) then 1
  else if z.re < 0 ∨ (z.re = 0 ∧ z.im < 0) then -1
  else 0

theorem csgn_def :
    csgn = fun z : ℂ ↦
      if 0 < z.re ∨ (z.re = 0 ∧ 0 < z.im) then 1
      else if z.re < 0 ∨ (z.re = 0 ∧ z.im < 0) then -1
      else 0 := by rfl

@[simp]
theorem csgn_apply (z : ℂ) :
    csgn z =
      if 0 < z.re ∨ (z.re = 0 ∧ 0 < z.im) then 1
      else if z.re < 0 ∨ (z.re = 0 ∧ z.im < 0) then -1
      else 0 := by rfl

theorem csgn_pos_re {z : ℂ} (hz : 0 < z.re) : csgn z = 1 := by
  rw [csgn_apply]
  split_ifs with h1 h2
  · rfl
  · exfalso; exact h1 (Or.inl hz)
  · exfalso; exact h1 (Or.inl hz)

theorem csgn_neg_re {z : ℂ} (hz : z.re < 0) : csgn z = -1 := by
  rw [csgn_apply]
  split_ifs with h1 h2
  · exfalso; rcases h1 with h | ⟨h, _⟩ <;> linarith
  · rfl
  · exfalso; exact h2 (Or.inl hz)

theorem csgn_re_zero_pos_im {z : ℂ} (hre : z.re = 0) (him : 0 < z.im) : csgn z = 1 := by
  rw [csgn_apply]
  split_ifs with h1 h2
  · rfl
  · exfalso; exact h1 (Or.inr ⟨hre, him⟩)
  · exfalso; exact h1 (Or.inr ⟨hre, him⟩)

theorem csgn_re_zero_neg_im {z : ℂ} (hre : z.re = 0) (him : z.im < 0) : csgn z = -1 := by
  rw [csgn_apply]
  split_ifs with h1 h2
  · exfalso; rcases h1 with h | ⟨_, h⟩ <;> linarith
  · rfl
  · exfalso; exact h2 (Or.inr ⟨hre, him⟩)

theorem csgn_zero : csgn 0 = 0 := by
  simp [csgn_apply]

theorem csgn_sq_eq_one {z : ℂ} (hz : z ≠ 0) : csgn z ^ 2 = 1 := by
  rcases lt_trichotomy z.re 0 with hlt | hzero | hgt
  · rw [csgn_neg_re hlt]; norm_num
  · rcases lt_trichotomy z.im 0 with him_lt | him_zero | him_gt
    · rw [csgn_re_zero_neg_im hzero him_lt]; norm_num
    · exact (hz (Complex.ext hzero him_zero)).elim
    · rw [csgn_re_zero_pos_im hzero him_gt]; norm_num
  · rw [csgn_pos_re hgt]; norm_num

/-- Strict positivity of `(etaParam Wo).re` for every nonzero Womersley number `Wo ≠ 0`. -/
theorem re_etaParam_pos {Wo : ℝ} (hWo : Wo ≠ 0) : 0 < (etaParam Wo).re := by
  set z : ℂ := Complex.I * (Wo : ℂ)
  have hz_re : z.re = 0 := by simp [z]
  have hz_im : z.im = Wo := by simp [z]
  have hnorm : ‖z‖ = |Wo| := by
    rw [Complex.norm_def, Complex.normSq_apply, hz_re, hz_im, zero_mul, zero_add, ← sq,
      Real.sqrt_sq_eq_abs]
  have hre_part : (Complex.sqrt z).re = Real.sqrt ((‖z‖ + z.re) / 2) := by
    rw [Complex.sqrt_eq_real_add_ite, Complex.add_re, Complex.ofReal_re]
    have him0 : ((if 0 ≤ z.im then (1 : ℂ) else -1) *
        (Real.sqrt ((‖z‖ - z.re) / 2) : ℂ) * Complex.I).re = 0 := by
      split_ifs <;> simp
    rw [him0, add_zero]
  rw [etaParam_def]
  change 0 < (Complex.sqrt z).re
  rw [hre_part, hnorm, hz_re, add_zero]
  exact Real.sqrt_pos.mpr (div_pos (abs_pos.mpr hWo) zero_lt_two)

theorem etaParam_ne_zero {Wo : ℝ} (hWo : Wo ≠ 0) : etaParam Wo ≠ 0 := by
  intro h
  have hr := re_etaParam_pos hWo
  rw [h, Complex.zero_re] at hr
  exact lt_irrefl 0 hr

/-- Since `(etaParam Wo).re > 0` for `Wo ≠ 0`, `csgn (etaParam Wo) = 1`. -/
theorem csgn_etaParam {Wo : ℝ} (hWo : Wo ≠ 0) : csgn (etaParam Wo) = 1 :=
  csgn_pos_re (re_etaParam_pos hWo)

theorem xiParam_zero_alpha (Wo : ℝ) : xiParam 0 Wo = etaParam Wo := by
  rw [xiParam_def, etaParam_def]
  simp

theorem flatPulsatileU0_denom_ne_zero {α Wo : ℝ} (h : α ≠ 0 ∨ Wo ≠ 0) :
    Complex.sinh (xiParam α Wo) - xiParam α Wo * Complex.cosh (xiParam α Wo) ≠ 0 := by
  have hre : 0 < (xiParam α Wo).re := by
    by_cases hα : α = 0
    · rcases h with h' | hWo
      · exact (h' hα).elim
      · rw [hα, xiParam_zero_alpha]
        exact re_etaParam_pos hWo
    · exact re_xiParam_pos hα Wo
  exact sub_ne_zero.mpr (sinh_ne_mul_cosh_of_re_ne_zero hre.ne')

/-- Exact complex branch-cut identity `Complex.sqrt (z ^ 2) = csgn z * z` for every `z : ℂ`. -/
theorem sqrt_sq_eq_csgn_mul (z : ℂ) : Complex.sqrt (z ^ 2) = csgn z * z := by
  have hsq_re : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by
    rw [sq, Complex.mul_re]
    ring
  have hsq_im : (z ^ 2).im = 2 * z.re * z.im := by
    rw [sq, Complex.mul_im]
    ring
  have hsq_norm : ‖z ^ 2‖ = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.norm_pow, sq, Complex.norm_mul_self_eq_normSq, Complex.normSq_apply]
    ring
  have hre_sqrt : (Complex.sqrt (z ^ 2)).re = |z.re| := by
    rw [Complex.sqrt_eq_real_add_ite, Complex.add_re, Complex.ofReal_re]
    have him0 : ((if 0 ≤ (z ^ 2).im then (1 : ℂ) else -1) *
        (Real.sqrt ((‖z ^ 2‖ - (z ^ 2).re) / 2) : ℂ) * Complex.I).re = 0 := by
      split_ifs <;> simp
    rw [him0, add_zero, hsq_norm, hsq_re,
      show (z.re ^ 2 + z.im ^ 2 + (z.re ^ 2 - z.im ^ 2)) / 2 = z.re ^ 2 by ring,
      Real.sqrt_sq_eq_abs]
  have him_sqrt : (Complex.sqrt (z ^ 2)).im =
      (if 0 ≤ 2 * z.re * z.im then (1 : ℝ) else -1) * |z.im| := by
    rw [Complex.sqrt_eq_real_add_ite, Complex.add_im, Complex.ofReal_im, zero_add, hsq_norm,
      hsq_re, hsq_im, show (z.re ^ 2 + z.im ^ 2 - (z.re ^ 2 - z.im ^ 2)) / 2 = z.im ^ 2 by ring,
      Real.sqrt_sq_eq_abs]
    split_ifs <;> simp
  apply Complex.ext
  · rw [hre_sqrt]
    rcases lt_trichotomy z.re 0 with hlt | hzero | hgt
    · rw [csgn_neg_re hlt, neg_one_mul, Complex.neg_re, abs_of_neg hlt]
    · rcases lt_trichotomy z.im 0 with him_lt | him_zero | him_gt
      · rw [csgn_re_zero_neg_im hzero him_lt, neg_one_mul, Complex.neg_re, hzero, neg_zero,
          abs_zero]
      · rw [show z = 0 from Complex.ext hzero him_zero, csgn_zero, zero_mul, Complex.zero_re,
          abs_zero]
      · rw [csgn_re_zero_pos_im hzero him_gt, one_mul, hzero, abs_zero]
    · rw [csgn_pos_re hgt, one_mul, abs_of_pos hgt]
  · rw [him_sqrt]
    rcases lt_trichotomy z.re 0 with hlt | hzero | hgt
    · rw [csgn_neg_re hlt, neg_one_mul, Complex.neg_im]
      rcases lt_trichotomy z.im 0 with him_lt | him_zero | him_gt
      · split_ifs with hsign
        · rw [one_mul, abs_of_neg him_lt]
        · exfalso; exact hsign (by nlinarith)
      · rw [him_zero, abs_zero, mul_zero, neg_zero]
      · split_ifs with hsign
        · exfalso; linarith [show 2 * z.re * z.im < 0 by nlinarith]
        · rw [neg_one_mul, abs_of_pos him_gt]
    · rw [hzero, mul_zero, zero_mul]
      split_ifs with hsign
      · rw [one_mul]
        rcases lt_trichotomy z.im 0 with him_lt | him_zero | him_gt
        · rw [csgn_re_zero_neg_im hzero him_lt, neg_one_mul, Complex.neg_im, abs_of_neg him_lt]
        · rw [show z = 0 from Complex.ext hzero him_zero, csgn_zero, zero_mul, Complex.zero_im,
            abs_zero]
        · rw [csgn_re_zero_pos_im hzero him_gt, one_mul, abs_of_pos him_gt]
      · exfalso; exact hsign le_rfl
    · rw [csgn_pos_re hgt, one_mul]
      rcases le_or_gt 0 z.im with him_ge | him_lt
      · split_ifs with hsign
        · rw [one_mul, abs_of_nonneg him_ge]
        · exfalso; exact hsign (by nlinarith)
      · split_ifs with hsign
        · exfalso; linarith [show 2 * z.re * z.im < 0 by nlinarith]
        · rw [neg_one_mul, abs_of_neg him_lt, neg_neg]

/-! ### 3. Loudon–Tordesillas Clear-Flow `O(α ^ 2)` Asymptotics -/

/-- Loudon–Tordesillas clear-flow pulsatile axial velocity written in exponential/csgn form. -/
def loudonTordesillasU0 (Wo y t : ℝ) : ℂ :=
  let ζ : ℂ := csgn (etaParam Wo) * etaParam Wo
  let ζy : ℂ := ζ * (y : ℂ)
  (((Complex.exp ζy ^ 2 + 1) / (2 * Complex.exp ζy) -
      (Complex.exp ζ ^ 2 + 1) / (2 * Complex.exp ζ)) * ζ /
    ((Complex.exp ζ ^ 2 - 1) / (2 * Complex.exp ζ) -
      ((Complex.exp ζ ^ 2 + 1) * ζ) / (2 * Complex.exp ζ))) *
    Complex.exp (Complex.I * ((Wo * t : ℝ) : ℂ))

theorem loudonTordesillasU0_def :
    loudonTordesillasU0 = fun (Wo y t : ℝ) ↦
      let ζ : ℂ := csgn (etaParam Wo) * etaParam Wo
      let ζy : ℂ := ζ * (y : ℂ)
      (((Complex.exp ζy ^ 2 + 1) / (2 * Complex.exp ζy) -
          (Complex.exp ζ ^ 2 + 1) / (2 * Complex.exp ζ)) * ζ /
        ((Complex.exp ζ ^ 2 - 1) / (2 * Complex.exp ζ) -
          ((Complex.exp ζ ^ 2 + 1) * ζ) / (2 * Complex.exp ζ))) *
        Complex.exp (Complex.I * ((Wo * t : ℝ) : ℂ)) := by rfl

@[simp]
theorem loudonTordesillasU0_apply (Wo y t : ℝ) :
    loudonTordesillasU0 Wo y t =
      let ζ : ℂ := csgn (etaParam Wo) * etaParam Wo
      let ζy : ℂ := ζ * (y : ℂ)
      (((Complex.exp ζy ^ 2 + 1) / (2 * Complex.exp ζy) -
          (Complex.exp ζ ^ 2 + 1) / (2 * Complex.exp ζ)) * ζ /
        ((Complex.exp ζ ^ 2 - 1) / (2 * Complex.exp ζ) -
          ((Complex.exp ζ ^ 2 + 1) * ζ) / (2 * Complex.exp ζ))) *
        Complex.exp (Complex.I * ((Wo * t : ℝ) : ℂ)) := by rfl

theorem cosh_eq_exp_sq (z : ℂ) :
    Complex.cosh z = (Complex.exp z ^ 2 + 1) / (2 * Complex.exp z) := by
  have hdef : Complex.cosh z = (Complex.exp z + Complex.exp (-z)) / 2 := Complex.ext rfl rfl
  have hexp : Complex.exp z ≠ 0 := Complex.exp_ne_zero z
  rw [hdef, Complex.exp_neg]
  field_simp

theorem sinh_eq_exp_sq (z : ℂ) :
    Complex.sinh z = (Complex.exp z ^ 2 - 1) / (2 * Complex.exp z) := by
  have hdef : Complex.sinh z = (Complex.exp z - Complex.exp (-z)) / 2 := Complex.ext rfl rfl
  have hexp : Complex.exp z ≠ 0 := Complex.exp_ne_zero z
  rw [hdef, Complex.exp_neg]
  field_simp

theorem cosh_csgn_mul (z : ℂ) :
    Complex.cosh (csgn z * z) =
      (Complex.exp (csgn z * z) ^ 2 + 1) / (2 * Complex.exp (csgn z * z)) :=
  cosh_eq_exp_sq (csgn z * z)

theorem sinh_csgn_mul (z : ℂ) :
    Complex.sinh (csgn z * z) =
      (Complex.exp (csgn z * z) ^ 2 - 1) / (2 * Complex.exp (csgn z * z)) :=
  sinh_eq_exp_sq (csgn z * z)

theorem mul_cosh_csgn_mul (z : ℂ) :
    (csgn z * z) * Complex.cosh (csgn z * z) =
      ((Complex.exp (csgn z * z) ^ 2 + 1) * csgn z * z) / (2 * Complex.exp (csgn z * z)) := by
  rw [cosh_csgn_mul]
  ring

theorem loudonTordesillasU0_denom_ne_zero {Wo : ℝ} (hWo : Wo ≠ 0) :
    Complex.sinh (etaParam Wo) - etaParam Wo * Complex.cosh (etaParam Wo) ≠ 0 :=
  sub_ne_zero.mpr (sinh_ne_mul_cosh_of_re_ne_zero (re_etaParam_pos hWo).ne')

/-- Equivalence of `loudonTordesillasU0` with the classical hyperbolic Womersley clear-flow
profile for all `Wo ≠ 0`. -/
theorem loudonTordesillasU0_eq_womersley {Wo : ℝ} (hWo : Wo ≠ 0) (y t : ℝ) :
    loudonTordesillasU0 Wo y t =
      ((Complex.cosh (etaParam Wo * (y : ℂ)) - Complex.cosh (etaParam Wo)) * etaParam Wo /
        (Complex.sinh (etaParam Wo) - etaParam Wo * Complex.cosh (etaParam Wo))) *
        Complex.exp (Complex.I * ((Wo * t : ℝ) : ℂ)) := by
  rw [loudonTordesillasU0_apply]
  dsimp only
  have hmc :
      ((Complex.exp (csgn (etaParam Wo) * etaParam Wo) ^ 2 + 1) *
          (csgn (etaParam Wo) * etaParam Wo)) /
          (2 * Complex.exp (csgn (etaParam Wo) * etaParam Wo)) =
        (csgn (etaParam Wo) * etaParam Wo) *
          Complex.cosh (csgn (etaParam Wo) * etaParam Wo) := by
    rw [mul_cosh_csgn_mul, mul_assoc]
  rw [← cosh_eq_exp_sq, ← cosh_eq_exp_sq, ← sinh_eq_exp_sq, hmc,
    csgn_etaParam hWo, one_mul]

/-- Global and local `O(α ^ 2)` convergence rate of `xiParam α Wo` to `csgn (etaParam Wo) *
etaParam Wo` as `α → 0` for `Wo ≠ 0`. -/
theorem xiParam_sub_etaParam_isBigO {Wo : ℝ} (hWo : Wo ≠ 0) :
    (fun α : ℝ ↦ xiParam α Wo - csgn (etaParam Wo) * etaParam Wo) =O[𝓝 (0 : ℝ)]
      (fun α ↦ α ^ 2) := by
  set w₀ : ℂ := etaParam Wo
  have hw₀_re : 0 < w₀.re := re_etaParam_pos hWo
  rw [csgn_etaParam hWo, one_mul]
  refine Asymptotics.IsBigO.of_bound w₀.re⁻¹ (Eventually.of_forall fun α ↦ ?_)
  have hxi_re_nonneg : 0 ≤ (xiParam α Wo).re := by
    rw [xiParam_def, Complex.sqrt_eq_real_add_ite, Complex.add_re, Complex.ofReal_re]
    have him0 : ((if 0 ≤ (((α : ℂ) ^ 2 + Complex.I * (Wo : ℂ)).im) then (1 : ℂ) else -1) *
        (Real.sqrt ((‖(α : ℂ) ^ 2 + Complex.I * (Wo : ℂ)‖ -
          ((α : ℂ) ^ 2 + Complex.I * (Wo : ℂ)).re) / 2) : ℂ) * Complex.I).re = 0 := by
      split_ifs <;> simp
    rw [him0, add_zero]
    exact Real.sqrt_nonneg _
  have hsum_re : w₀.re ≤ (xiParam α Wo + w₀).re := by
    rw [Complex.add_re]
    linarith
  have hsum_norm : w₀.re ≤ ‖xiParam α Wo + w₀‖ := hsum_re.trans (Complex.re_le_norm _)
  have hsum_ne : xiParam α Wo + w₀ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hsum_norm
    linarith
  have hdiff_sq : (xiParam α Wo - w₀) * (xiParam α Wo + w₀) = ((α ^ 2 : ℝ) : ℂ) := by
    have hsq : xiParam α Wo ^ 2 - w₀ ^ 2 = ((α ^ 2 : ℝ) : ℂ) := by
      rw [xiParam_sq, etaParam_sq]
      push_cast
      ring
    linear_combination hsq
  have hquot : xiParam α Wo - w₀ = ((α ^ 2 : ℝ) : ℂ) / (xiParam α Wo + w₀) :=
    eq_div_of_mul_eq hsum_ne hdiff_sq
  rw [hquot, norm_div, Complex.norm_real, div_eq_mul_inv, mul_comm]
  have hinv_le : ‖xiParam α Wo + w₀‖⁻¹ ≤ w₀.re⁻¹ :=
    inv_anti₀ hw₀_re hsum_norm
  exact mul_le_mul_of_nonneg_right hinv_le (norm_nonneg _)

private lemma tendsto_xiParam_nhds_zero {Wo : ℝ} (hWo : Wo ≠ 0) :
    Tendsto (fun α : ℝ ↦ xiParam α Wo) (𝓝 (0 : ℝ))
      (𝓝 (csgn (etaParam Wo) * etaParam Wo)) := by
  set w₀ : ℂ := csgn (etaParam Wo) * etaParam Wo
  have hpow2 : Tendsto (fun α : ℝ ↦ α ^ 2) (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa using (continuous_pow 2).continuousAt (x := (0 : ℝ)).tendsto
  have hsub : Tendsto (fun α : ℝ ↦ xiParam α Wo - w₀) (𝓝 (0 : ℝ)) (𝓝 0) :=
    (xiParam_sub_etaParam_isBigO hWo).trans_tendsto hpow2
  simpa using hsub.add_const w₀

private lemma comp_xiParam_isBigO {Wo : ℝ} (hWo : Wo ≠ 0) {g : ℂ → ℂ}
    (hg : DifferentiableAt ℂ g (csgn (etaParam Wo) * etaParam Wo)) :
    (fun α : ℝ ↦ g (xiParam α Wo) - g (csgn (etaParam Wo) * etaParam Wo)) =O[𝓝 (0 : ℝ)]
      (fun α ↦ α ^ 2) :=
  (hg.isBigO_sub.comp_tendsto (tendsto_xiParam_nhds_zero hWo)).trans
    (xiParam_sub_etaParam_isBigO hWo)

/-- Asymptotic expansion of `cosh (xiParam α Wo)` up to `O(α ^ 2)` as `α → 0` for `Wo ≠ 0`. -/
theorem cosh_xi_isBigO {Wo : ℝ} (hWo : Wo ≠ 0) :
    (fun α : ℝ ↦ Complex.cosh (xiParam α Wo) -
        (Complex.exp (csgn (etaParam Wo) * etaParam Wo) ^ 2 + 1) /
          (2 * Complex.exp (csgn (etaParam Wo) * etaParam Wo))) =O[𝓝 (0 : ℝ)]
      (fun α ↦ α ^ 2) := by
  have h := comp_xiParam_isBigO hWo
    (Complex.differentiable_cosh (csgn (etaParam Wo) * etaParam Wo))
  simpa only [cosh_csgn_mul] using h

/-- Asymptotic expansion of `sinh (xiParam α Wo)` up to `O(α ^ 2)` as `α → 0` for `Wo ≠ 0`. -/
theorem sinh_xi_isBigO {Wo : ℝ} (hWo : Wo ≠ 0) :
    (fun α : ℝ ↦ Complex.sinh (xiParam α Wo) -
        (Complex.exp (csgn (etaParam Wo) * etaParam Wo) ^ 2 - 1) /
          (2 * Complex.exp (csgn (etaParam Wo) * etaParam Wo))) =O[𝓝 (0 : ℝ)]
      (fun α ↦ α ^ 2) := by
  have h := comp_xiParam_isBigO hWo
    (Complex.differentiable_sinh (csgn (etaParam Wo) * etaParam Wo))
  simpa only [sinh_csgn_mul] using h

/-- Asymptotic expansion of `xiParam α Wo * cosh (xiParam α Wo)` up to `O(α ^ 2)` as `α → 0`
for `Wo ≠ 0`. -/
theorem xi_mul_cosh_isBigO {Wo : ℝ} (hWo : Wo ≠ 0) :
    (fun α : ℝ ↦ xiParam α Wo * Complex.cosh (xiParam α Wo) -
        ((Complex.exp (csgn (etaParam Wo) * etaParam Wo) ^ 2 + 1) *
            csgn (etaParam Wo) * etaParam Wo) /
          (2 * Complex.exp (csgn (etaParam Wo) * etaParam Wo))) =O[𝓝 (0 : ℝ)]
      (fun α ↦ α ^ 2) := by
  let g : ℂ → ℂ := fun z ↦ z * Complex.cosh z
  have hg : DifferentiableAt ℂ g (csgn (etaParam Wo) * etaParam Wo) :=
    differentiableAt_id.mul (Complex.differentiable_cosh _)
  have h := comp_xiParam_isBigO hWo hg
  simpa only [g, mul_cosh_csgn_mul] using h

/-- Loudon–Tordesillas clear-flow asymptotic equivalence `flatPulsatileU0 α Wo y t =
loudonTordesillasU0 Wo y t + O(α ^ 2)` as `α → 0` for any `Wo ≠ 0`. -/
theorem flatPulsatileU0_isBigO_loudonTordesillas {Wo : ℝ} (hWo : Wo ≠ 0) (y t : ℝ) :
    (fun α : ℝ ↦ flatPulsatileU0 α Wo y t - loudonTordesillasU0 Wo y t) =O[𝓝 (0 : ℝ)]
      (fun α ↦ α ^ 2) := by
  set E : ℂ := Complex.exp (Complex.I * ((Wo * t : ℝ) : ℂ))
  let g : ℂ → ℂ := fun z ↦
    ((Complex.cosh (z * (y : ℂ)) - Complex.cosh z) * z /
      (Complex.sinh z - z * Complex.cosh z)) * E
  have hden_ne :
      Complex.sinh (csgn (etaParam Wo) * etaParam Wo) -
        (csgn (etaParam Wo) * etaParam Wo) *
          Complex.cosh (csgn (etaParam Wo) * etaParam Wo) ≠ 0 := by
    rw [csgn_etaParam hWo, one_mul]
    exact loudonTordesillasU0_denom_ne_zero hWo
  have hg_num : DifferentiableAt ℂ
      (fun z ↦ (Complex.cosh (z * (y : ℂ)) - Complex.cosh z) * z)
      (csgn (etaParam Wo) * etaParam Wo) :=
    ((Complex.differentiable_cosh.comp (differentiable_id.mul_const _)).sub
      Complex.differentiable_cosh).mul differentiable_id |>.differentiableAt
  have hg_den : DifferentiableAt ℂ (fun z ↦ Complex.sinh z - z * Complex.cosh z)
      (csgn (etaParam Wo) * etaParam Wo) :=
    (Complex.differentiable_sinh.sub
      (differentiable_id.mul Complex.differentiable_cosh)).differentiableAt
  have hg : DifferentiableAt ℂ g (csgn (etaParam Wo) * etaParam Wo) :=
    (hg_num.div hg_den hden_ne).mul_const E
  have h := comp_xiParam_isBigO hWo hg
  have hval : g (csgn (etaParam Wo) * etaParam Wo) = loudonTordesillasU0 Wo y t := by
    dsimp only [g, E]
    rw [loudonTordesillasU0_eq_womersley hWo y t, csgn_etaParam hWo, one_mul]
  have heq : (fun α : ℝ ↦ g (xiParam α Wo) - g (csgn (etaParam Wo) * etaParam Wo)) =
      fun α : ℝ ↦ flatPulsatileU0 α Wo y t - loudonTordesillasU0 Wo y t := by
    funext α
    rw [hval, flatPulsatileU0_apply]
  rwa [heq] at h

/-- Punctured-neighborhood `O(α ^ 2)` convergence directly from `up0 α Wo 1 (wavyWall 0)` to
`loudonTordesillasU0 Wo y t` as `α → 0, α ≠ 0`. -/
theorem up0_flat_isBigO_loudonTordesillas {Wo : ℝ} (hWo : Wo ≠ 0) (x y t : ℝ) :
    (fun α : ℝ ↦ up0 α Wo 1 (wavyWall 0) x y * Complex.exp (Complex.I * ((Wo * t : ℝ) : ℂ)) -
        loudonTordesillasU0 Wo y t) =O[𝓝[≠] (0 : ℝ)]
      (fun α ↦ α ^ 2) := by
  refine ((flatPulsatileU0_isBigO_loudonTordesillas hWo y t).mono nhdsWithin_le_nhds).congr'
    ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with α hα
  rw [up0_flat_eq hα Wo x y t]

/-! ### 4. Joint Non-Vacuity Witnesses on the Wavy Channel -/

/-- Joint non-vacuity witness on the wavy channel parameter set `a = 3 / 10`, `α = 10`, `M = 1`,
`λ = 7 / 4`, `Wo = 100`: `H = wavyWall (3 / 10)` is strictly positive and `C^4`, `(up0, vp0, Pp0)`
solves `IsLeadingOrderPulsatile`, `(up0, vp0, up1, vp1, Pp1)` solves `IsFirstOrderPulsatile`, and
the steady axial velocity at the crest centerline is strictly positive. -/
theorem nonvacuous_wavyChannel_bvps :
    let H : ℝ → ℝ := wavyWall (3 / 10)
    (∀ x : ℝ, 0 < H x) ∧
    ContDiff ℝ 4 H ∧
    IsLeadingOrderPulsatile 1 10 100 H
      (up0 10 100 1 H) (vp0 10 100 1 H) (Pp0 10 100 1 H) ∧
    IsFirstOrderPulsatile 1 10 (7 / 4) 100 H
      (up0 10 100 1 H) (vp0 10 100 1 H)
      (up1 10 (7 / 4) 100 1 H) (vp1 10 (7 / 4) 100 1 H) (Pp1 10 (7 / 4) 100 1 H) ∧
    0 < us0 10 1 H (1 / 4) 0 := by
  intro H
  have hH_pos : ∀ x : ℝ, 0 < H x := fun x ↦ wavyWall_pos (by norm_num) x
  have hH_c4 : ContDiff ℝ 4 H := contDiff_wavyWall (3 / 10)
  have hα : (10 : ℝ) ≠ 0 := by norm_num
  have hM : (0 : ℝ) < 1 := one_pos
  refine ⟨hH_pos, hH_c4,
    isLeadingOrderPulsatile_solution hα hM hH_pos (hH_c4.of_le (by norm_num)),
    isFirstOrderPulsatile_solution hα hM hH_pos hH_c4,
    us0_pos (by norm_num) hM le_rfl (hH_pos (1 / 4))⟩

/-- Full-pipeline joint witness across `Formulation`, `LeadingOrder`, `FirstOrder`,
`ShearAndBoundaryLayer`, and `DarcyAsymptotics` on the wavy channel `H = wavyWall (3 / 10)` with
`α = 10`, `M = 1`, `λ = 7 / 4`, `Wo = 100`, `δ = 3 / 10`. -/
theorem nonvacuous_full_pipeline_wavyChannel :
    let H : ℝ → ℝ := wavyWall (3 / 10)
    (∀ xStar : ℝ, 0 < dimWavyWall 1 10 (3 / 10) xStar) ∧
    IsLeadingOrderPulsatile 1 10 100 H
      (up0 10 100 1 H) (vp0 10 100 1 H) (Pp0 10 100 1 H) ∧
    IsFirstOrderPulsatile 1 10 (7 / 4) 100 H
      (up0 10 100 1 H) (vp0 10 100 1 H)
      (up1 10 (7 / 4) 100 1 H) (vp1 10 (7 / 4) 100 1 H) (Pp1 10 (7 / 4) 100 1 H) ∧
    P1Steady 10 1 H (1 / 4) < 0 ∧
    0 < pulsBoundaryLayer 1 10 100 ∧
    (∀ t : ℝ,
      tauAvg (2 * Real.pi / 100) 100 1 (3 / 10) (us0 10 1 H) (fun _ _ ↦ 0)
        (up0 10 100 1 H) (vp0 10 100 1 H) (1 / 4) 0 =
      tauS (3 / 10) (us0 10 1 H) (fun _ _ ↦ 0) (1 / 4) 0 ∧
      sigmaDarcy 10 (7 / 4) 100 t ≤ (10 ^ 2 + 100) * (10 ^ 2 * (7 / 4) ^ 2 + 100)) ∧
    Tendsto (fun M ↦ up0 10 100 M H (1 / 4) 0) (nhdsWithin 0 (Ioi 0))
      (nhds (up0Darcy H (1 / 4) 0)) := by
  intro H
  have hbvp := nonvacuous_wavyChannel_bvps
  refine ⟨fun xStar ↦ dimWavyWall_pos one_pos (by norm_num) xStar,
    hbvp.2.2.1, hbvp.2.2.2.1,
    P1Steady_neg (by norm_num) one_pos (hbvp.1 (1 / 4)),
    pulsBoundaryLayer_pos one_pos (by norm_num) 100,
    fun t ↦ ⟨tauAvg_full_period (by norm_num) rfl 1 (3 / 10) _ _ _ _ (1 / 4) 0,
      sigmaDarcy_le 10 (7 / 4) (by norm_num) t⟩,
    tendsto_up0_to_up0Darcy (by norm_num) le_rfl (hbvp.1 (1 / 4))⟩

private lemma partialXX_up0_flat (α Wo x y : ℝ) :
    partialXX (up0 α Wo 1 (wavyWall 0)) x y = 0 := by
  have hx : ∀ x' y' : ℝ, partialX (up0 α Wo 1 (wavyWall 0)) x' y' = 0 := fun x' y' ↦ by
    have hfun : (fun t : ℝ ↦ up0 α Wo 1 (wavyWall 0) t y') =
        fun _ ↦ up0 α Wo 1 (wavyWall 0) 0 y' := by
      funext t
      simp only [up0_apply, a1_flat_apply, P1_flat_apply]
    rw [partialX_apply, hfun, deriv_const]
  rw [partialXX_apply]
  have hfun : (fun x' : ℝ ↦ partialX (up0 α Wo 1 (wavyWall 0)) x' y) = fun _ ↦ 0 := by
    funext x'; exact hx x' y
  rw [hfun, deriv_const]

/-- On the flat channel `H = wavyWall 0`, `(up0, vp0, Pp0)` satisfies the exact unapproximated
2D pulsatile Darcy–Brinkman PDE `IsPulsatileDarcyBrinkman` (and `HasChannelBCAndUnitFlux`) for
every `δ` and `lam`, since `∂_{xx} u_{p0} = 0` and `v_{p0} = 0`. -/
theorem flat_exact_pulsatile_pde {α : ℝ} (hα : α ≠ 0) (lam δ Wo : ℝ) :
    IsPulsatileDarcyBrinkman 1 α lam δ Wo (wavyWall 0)
        (up0 α Wo 1 (wavyWall 0)) (vp0 α Wo 1 (wavyWall 0)) (Pp0 α Wo 1 (wavyWall 0)) ∧
      HasChannelBCAndUnitFlux (wavyWall 0)
        (up0 α Wo 1 (wavyWall 0)) (vp0 α Wo 1 (wavyWall 0)) := by
  have hlead := isLeadingOrderPulsatile_solution (Wo := Wo) hα one_pos wavyWall_zero_pos
    (contDiff_wavyWall 0)
  rw [isLeadingOrderPulsatile_iff] at hlead
  refine ⟨?_, hlead.2⟩
  rw [isPulsatileDarcyBrinkman_iff]
  intro x y hxy
  obtain ⟨h1, h2, h3⟩ := hlead.1 x y hxy
  have hv0 : vp0 α Wo 1 (wavyWall 0) = fun _ _ ↦ 0 := by
    ext a b; exact vp0_flat_eq_zero α Wo a b
  have hpxx_u : partialXX (up0 α Wo 1 (wavyWall 0)) x y = 0 := partialXX_up0_flat α Wo x y
  have hpx_v : partialX (vp0 α Wo 1 (wavyWall 0)) = fun _ _ ↦ 0 := by
    ext a b; rw [hv0, partialX_const]
  have hpxx_v : partialXX (vp0 α Wo 1 (wavyWall 0)) x y = 0 := by
    rw [partialXX_def, hpx_v, partialX_const]
  have hp_v : partialY (vp0 α Wo 1 (wavyWall 0)) = fun _ _ ↦ 0 := by
    ext a b; rw [hv0, partialY_const]
  have hpyy_v : partialYY (vp0 α Wo 1 (wavyWall 0)) x y = 0 := by
    rw [partialYY_def, hp_v, partialY_const]
  refine ⟨?_, ?_, h3⟩
  · rw [hpxx_u, mul_zero, zero_add]
    push_cast at h1 ⊢
    linear_combination -h1
  · rw [hpxx_v, hpyy_v, hv0]
    simp only [mul_zero, add_zero, zero_sub, neg_zero]
    exact (mul_eq_zero_of_right ((α ^ 2 : ℝ) : ℂ) h2).symm

/-- Joint non-vacuity of every dimensional and dimensionless governing PDE predicate
(`IsSteadyDarcyBrinkman`, `IsPulsatileDarcyBrinkman`, `IsSteadyDarcyBrinkmanDim`,
`IsPulsatileDarcyBrinkmanDim`, `IsTimeDepDarcyBrinkmanDim`, `HasChannelBCAndUnitFlux`) on an
explicit physical parameter tuple (`b = 1, L = 10, Qbar = 1, μ = 1, μeff = 1, Kx = 1/100,
Ky = 16/4900, ρf = 1, Ωp = 100, χ = 1, α = 10, λ = 7/4, Wo = 100`) and flat wall
`H = wavyWall 0`. -/
theorem nonvacuous_exact_governing_pdes :
    let H₀ : ℝ → ℝ := wavyWall 0
    let Hstar : ℝ → ℝ := dimWavyWall 1 10 0
    let us : ℝ → ℝ → ℝ := us0 10 1 H₀
    let vs : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let Ps : ℝ → ℝ → ℝ := fun x _ ↦ P1Steady 10 1 H₀ 0 * x
    let up : ℝ → ℝ → ℂ := up0 10 100 1 H₀
    let vp : ℝ → ℝ → ℂ := vp0 10 100 1 H₀
    let Pp : ℝ → ℝ → ℂ := Pp0 10 100 1 H₀
    IsSteadyDarcyBrinkman 1 10 (7 / 4) (1 / 10) H₀ us vs Ps ∧
    IsPulsatileDarcyBrinkman 1 10 (7 / 4) (1 / 10) 100 H₀ up vp Pp ∧
    HasChannelBCAndUnitFlux H₀ up vp ∧
    IsSteadyDarcyBrinkmanDim 1 1 (1 / 100) (16 / 4900) Hstar
      (dimVelU 1 10 1 us) (dimVelV 1 10 1 vs) (dimPres 1 1 10 (1 / 100) 1 Ps) ∧
    IsPulsatileDarcyBrinkmanDim 1 1 1 (1 / 100) (16 / 4900) 100 Hstar
      (dimVelU 1 10 1 up) (dimVelV 1 10 1 vp) (dimPres 1 1 10 (1 / 100) 1 Pp) ∧
    IsTimeDepDarcyBrinkmanDim 1 1 1 (1 / 100) (16 / 4900) Hstar
      (harmonicField 100 1 (dimVelU 1 10 1 us) (dimVelU 1 10 1 up))
      (harmonicField 100 1 (dimVelV 1 10 1 vs) (dimVelV 1 10 1 vp))
      (harmonicField 100 1 (dimPres 1 1 10 (1 / 100) 1 Ps)
        (dimPres 1 1 10 (1 / 100) 1 Pp)) := by
  intro H₀ Hstar us vs Ps up vp Pp
  have hpuls_0 := (flat_exact_pulsatile_pde (α := 10) (by norm_num) (7 / 4) (1 / 10) 0).1
  have hu0_eq : up0 10 0 1 H₀ = fun x y ↦ (us x y : ℂ) := by
    ext x y; exact (us0_coe (by norm_num) H₀ x y).symm
  have hv0_eq : vp0 10 0 1 H₀ = fun x y ↦ (vs x y : ℂ) := by
    ext x y; exact vp0_flat_eq_zero 10 0 x y
  have hP0_eq : Pp0 10 0 1 H₀ = fun x y ↦ (Ps x y : ℂ) := by
    ext x y
    have hfun : P1 10 0 1 H₀ = fun _ ↦ (P1Steady 10 1 H₀ 0 : ℂ) := by
      funext t; rw [P1_flat_apply, P1Steady_coe (by norm_num)]
    rw [Pp0_apply, hfun, intervalIntegral.integral_const, sub_zero, Complex.real_smul]
    dsimp [Ps]; push_cast; ring
  have hsteady : IsSteadyDarcyBrinkman 1 10 (7 / 4) (1 / 10) H₀ us vs Ps := by
    rw [← isPulsatileDarcyBrinkman_zero_wo_iff_steady, ← hu0_eq, ← hv0_eq, ← hP0_eq]
    exact hpuls_0
  obtain ⟨hpuls, hbc⟩ := flat_exact_pulsatile_pde (α := 10) (by norm_num) (7 / 4) (1 / 10) 100
  have hHstar_eq : Hstar = fun xStar ↦ 1 * H₀ (xStar / 10) := by
    ext xStar; rw [show Hstar = dimWavyWall 1 10 0 by rfl, dimWavyWall_apply]
  have hsteadyDim : IsSteadyDarcyBrinkmanDim 1 1 (1 / 100) (16 / 4900) Hstar
      (dimVelU 1 10 1 us) (dimVelV 1 10 1 vs) (dimPres 1 1 10 (1 / 100) 1 Ps) := by
    rw [hHstar_eq]
    refine (isSteadyDarcyBrinkmanDim_iff_dimensionless (b := 1) (L := 10) (Qbar := 1) (μ := 1)
      (μeff := 1) (Kx := 1 / 100) (Ky := 16 / 4900) (α := 10) (lam := 7 / 4)
      one_pos (by norm_num) one_pos one_pos (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) H₀ us vs Ps).mpr ?_
    simpa only [div_one] using hsteady
  have hpulsDim : IsPulsatileDarcyBrinkmanDim 1 1 1 (1 / 100) (16 / 4900) 100 Hstar
      (dimVelU 1 10 1 up) (dimVelV 1 10 1 vp) (dimPres 1 1 10 (1 / 100) 1 Pp) := by
    rw [hHstar_eq]
    refine (isPulsatileDarcyBrinkmanDim_iff_dimensionless (b := 1) (L := 10) (Qbar := 1) (μ := 1)
      (μeff := 1) (Kx := 1 / 100) (Ky := 16 / 4900) (ρf := 1) (Ωp := 100) (α := 10)
      (lam := 7 / 4) one_pos (by norm_num) one_pos one_pos (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) H₀ up vp Pp).mpr ?_
    convert hpuls using 2 <;> norm_num
  have hus_cd : ContDiff ℝ 2 (Function.uncurry (dimVelU 1 10 1 us)) := by
    have hus_base : ContDiff ℝ 2 (Function.uncurry us) := by
      have hu : ContDiff ℝ 2 (Function.uncurry (up0 10 0 1 H₀)) :=
        contDiff_up0 (by norm_num) one_pos wavyWall_zero_pos (contDiff_wavyWall 0)
      have heq : Function.uncurry us =
          fun p : ℝ × ℝ ↦ (Function.uncurry (up0 10 0 1 H₀) p).re := by
        ext p
        rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, hu0_eq]
        rfl
      rw [heq]
      exact Complex.reCLM.contDiff.comp hu
    have hcomp : Function.uncurry (dimVelU 1 10 1 us) =
        fun p : ℝ × ℝ ↦ Function.uncurry us (p.1 / 10, p.2 / 1) := by
      ext p; rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, dimVelU_apply]
      simp [smul_eq_mul]
    rw [hcomp]
    exact hus_base.comp ((contDiff_fst.div_const 10).prodMk (contDiff_snd.div_const 1))
  have hup_cd : ContDiff ℝ 2 (Function.uncurry (dimVelU 1 10 1 up)) := by
    have hu : ContDiff ℝ 2 (Function.uncurry up) :=
      contDiff_up0 (by norm_num) one_pos wavyWall_zero_pos (contDiff_wavyWall 0)
    have hcomp : Function.uncurry (dimVelU 1 10 1 up) =
        fun p : ℝ × ℝ ↦ Function.uncurry up (p.1 / 10, p.2 / 1) := by
      ext p; rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, dimVelU_apply]
      simp
    rw [hcomp]
    exact hu.comp ((contDiff_fst.div_const 10).prodMk (contDiff_snd.div_const 1))
  have hvs_cd : ContDiff ℝ 2 (Function.uncurry (dimVelV 1 10 1 vs)) := by
    have heq : Function.uncurry (dimVelV 1 10 1 vs) = fun _ ↦ 0 := by
      ext p; rw [Function.uncurry_apply_pair, dimVelV_apply]; dsimp [vs]; simp
    rw [heq]; exact contDiff_const
  have hvp_cd : ContDiff ℝ 2 (Function.uncurry (dimVelV 1 10 1 vp)) := by
    have heq : Function.uncurry (dimVelV 1 10 1 vp) = fun _ ↦ 0 := by
      ext p
      rw [Function.uncurry_apply_pair, dimVelV_apply, show vp = vp0 10 100 1 H₀ by rfl,
        vp0_flat_eq_zero, smul_zero]
    rw [heq]; exact contDiff_const
  have hPs_diff : Differentiable ℝ (Function.uncurry (dimPres 1 1 10 (1 / 100) 1 Ps)) := by
    have heq : Function.uncurry (dimPres 1 1 10 (1 / 100) 1 Ps) =
        fun p : ℝ × ℝ ↦ (1 * 1 * 10 / ((1 / 100 : ℝ) * 1)) *
          (P1Steady 10 1 H₀ 0 * (p.1 / 10)) := by
      ext p; rw [Function.uncurry_apply_pair, dimPres_apply]; dsimp [Ps]
    rw [heq]
    have hf : Differentiable ℝ (fun p : ℝ × ℝ ↦ p.1 / 10) :=
      ((contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).div_const 10).differentiable one_ne_zero
    exact (differentiable_const _).mul ((differentiable_const _).mul hf)
  have hPp_diff : Differentiable ℝ (Function.uncurry (dimPres 1 1 10 (1 / 100) 1 Pp)) := by
    have hPp_eq : ∀ x y : ℝ, Pp x y = P1 10 100 1 H₀ 0 * (x : ℂ) := fun x y ↦ by
      have hfun : P1 10 100 1 H₀ = fun _ ↦ P1 10 100 1 H₀ 0 := P1_flat_const 10 100
      rw [show Pp = Pp0 10 100 1 H₀ by rfl, Pp0_apply, hfun, intervalIntegral.integral_const,
        sub_zero, Complex.real_smul, mul_comm]
    have heq : Function.uncurry (dimPres 1 1 10 (1 / 100) 1 Pp) =
        fun p : ℝ × ℝ ↦ ((1 * 1 * 10 / ((1 / 100 : ℝ) * 1) : ℝ) : ℂ) *
          (P1 10 100 1 H₀ 0 * ((p.1 / 10 : ℝ) : ℂ)) := by
      ext p
      rw [Function.uncurry_apply_pair, dimPres_apply, hPp_eq, Complex.real_smul]
    rw [heq]
    have hf : Differentiable ℝ (fun p : ℝ × ℝ ↦ p.1 / 10) :=
      ((contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).div_const 10).differentiable one_ne_zero
    exact (differentiable_const _).mul ((differentiable_const _).mul
      (Complex.ofRealCLM.differentiable.comp hf))
  refine ⟨hsteady, hpuls, hbc, hsteadyDim, hpulsDim, ?_⟩
  exact isTimeDepDarcyBrinkmanDim_of_steady_and_pulsatile
    (fun x y _ ↦ hus_cd.contDiffAt) (fun x y _ ↦ hvs_cd.contDiffAt)
    (fun x y _ ↦ hPs_diff (x, y)) (fun x y _ ↦ hup_cd.contDiffAt)
    (fun x y _ ↦ hvp_cd.contDiffAt) (fun x y _ ↦ hPp_diff (x, y))
    hsteadyDim hpulsDim

end Papers.arxiv_2510_08729

end
