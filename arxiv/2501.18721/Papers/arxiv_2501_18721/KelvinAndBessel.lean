module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ekaterina A. Ladykova, Olga S. Rozanova,
   "On non-uniqueness in the option valuation problem", arXiv:2501.18721 (v1),
   https://arxiv.org/abs/2501.18721. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2501_18721.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Projective Kelvin Duality, Power-Diffeomorphism Calculus, and Bessel $B$-Equation Reduction

Formalization of the projective spatial inversion $x = 1/z$ intertwining CEV exponents $\alpha$
and $2 - \alpha$, positive-half-line power-diffeomorphism calculus lemmas, and Kipriyanov's Bessel
$B$-equation reduction (including the counterexample to the literal printed formula and its sharp
repaired equivalence) from Sections 1 and 5.2 of Ekaterina A. Ladykova and Olga S. Rozanova,
*On non-uniqueness in the option valuation problem* (`arXiv:2501.18721v1`).

## Main declarations

- **Projective Kelvin inversion and exponent duality**:
  - `Papers.arxiv_2501_18721.kelvinInvert`,
    `Papers.arxiv_2501_18721.cevOp_kelvinInvert`,
    `Papers.arxiv_2501_18721.solvesCEVPDEOn_kelvinInvert_iff`,
    `Papers.arxiv_2501_18721.isCEVCauchySol_kelvinInvert_iff`: projective inversion
    $(K V)(z) = z V(z^{-1})$ intertwining the CEV exponents $\alpha$ and $2 - \alpha$.
- **Power-diffeomorphism calculus**:
  - `Papers.arxiv_2501_18721.hasDerivAt_comp_const_mul_rpow`,
    `Papers.arxiv_2501_18721.hasDerivAt_deriv_comp_const_mul_rpow`,
    `Papers.arxiv_2501_18721.differentiableAt_of_comp_const_mul_rpow`,
    `Papers.arxiv_2501_18721.differentiableAt_deriv_of_comp_const_mul_rpow`.
- **Bessel $B$-equation reduction**:
  - `Papers.arxiv_2501_18721.besselBOp`, `Papers.arxiv_2501_18721.SolvesBesselBEqOn`,
    `Papers.arxiv_2501_18721.besselBCoord`,
    `Papers.arxiv_2501_18721.solvesCEVPDEOn_iff_solvesBesselBEqOn`: exact equivalence between
    the CEV equation with exponent $-\beta/(1-\beta)$ and Kipriyanov's Bessel $B$-equation, paired
    with `Papers.arxiv_2501_18721.not_solvesBesselBEqOn_printed_transform`.

## Source correspondence

- **Reciprocal spatial inversion $x = 1/z$** (Section 1,
  `main.tex` line 163; Section 5.2, line 370):
  `Papers.arxiv_2501_18721.kelvinInvert`,
  `Papers.arxiv_2501_18721.cevOp_kelvinInvert`,
  `Papers.arxiv_2501_18721.solvesCEVPDEOn_kelvinInvert_iff`,
  `Papers.arxiv_2501_18721.isCEVCauchySol_kelvinInvert_iff`.
- **Reduction to the Bessel $B$-equation** (Section 1,
  `main.tex` lines 168--173):
  `Papers.arxiv_2501_18721.besselBOp`, `Papers.arxiv_2501_18721.SolvesBesselBEqOn`,
  `Papers.arxiv_2501_18721.besselBCoord`,
  `Papers.arxiv_2501_18721.not_solvesBesselBEqOn_printed_transform`,
  `Papers.arxiv_2501_18721.solvesCEVPDEOn_iff_solvesBesselBEqOn`.

## Formalization Notes

- **Section 1, lines 168--173 of `arXiv:2501.18721v1` (Bessel $B$-equation coordinate change)**:
  The introductory remark states that substituting $x = (y / (1 - \beta))^{1 - \beta}$ with
  $\alpha = \beta / (1 - \beta)$ reduces $U_t = \frac{1}{2}\sigma^2 x^{2\alpha} U_{xx}$ to
  $U_t = U_{yy} + (\beta / y) U_y$. Under the standing assumptions $\sigma > 0$ and $\alpha > 0$,
  taking $\beta = 1/2$ (so $\alpha = 1$) and $U(t, x) = x^2 e^{\sigma^2 t}$ yields a smooth global
  solution of the CEV equation whose composition $W(t, y) = 2 y e^{\sigma^2 t}$ does not solve the
  $B$-equation (`Papers.arxiv_2501_18721.not_solvesBesselBEqOn_printed_transform`).
  Incorporating the diffusion scale $\sigma / \sqrt{2}$, $|1 - \beta|$ for $\beta > 1$, and the
  opposite sign in the elasticity exponent $\alpha = -\beta / (1 - \beta)$ via
  $x = (\sigma y / (\sqrt{2}\,|1 - \beta|))^{1 - \beta}$ yields the exact equivalence
  `Papers.arxiv_2501_18721.solvesCEVPDEOn_iff_solvesBesselBEqOn` for all $\sigma > 0$ and
  $\beta \ne 1$.
-/

public section

open scoped Topology

namespace Papers.arxiv_2501_18721

open Filter Set

/-! ### 1. Projective Kelvin Inversion and Exponent Duality -/

/-- One-dimensional projective Kelvin inversion $(K U)(t, z) = z\,U(t, z^{-1})$ exchanging $0^+$ and
$+\infty$ along the positive half-line. -/
noncomputable def kelvinInvert (U : ℝ → ℝ → ℝ) (t z : ℝ) : ℝ := z * U t z⁻¹

/-- Unfolding formula for `kelvinInvert`. -/
theorem kelvinInvert_def (U : ℝ → ℝ → ℝ) (t z : ℝ) : kelvinInvert U t z = z * U t z⁻¹ := by rfl

@[simp, grind =]
theorem kelvinInvert_apply (U : ℝ → ℝ → ℝ) (t z : ℝ) : kelvinInvert U t z = z * U t z⁻¹ := by rfl

/-- Projective Kelvin inversion is an involution at every nonzero spatial point $z \ne 0$. -/
theorem kelvinInvert_kelvinInvert {U : ℝ → ℝ → ℝ} {t z : ℝ} (hz : z ≠ 0) :
    kelvinInvert (kelvinInvert U) t z = U t z := by
  rw [kelvinInvert_def, kelvinInvert_def, inv_inv, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]

private lemma hasDerivAt_kelvinInvert_space {V : ℝ → ℝ} {w : ℝ} (hw : 0 < w)
    (hV : DifferentiableAt ℝ V w⁻¹) :
    HasDerivAt (fun u ↦ u * V u⁻¹) (V w⁻¹ - w⁻¹ * deriv V w⁻¹) w := by
  have hcomp : HasDerivAt (fun u ↦ V u⁻¹) (deriv V w⁻¹ * -(w ^ 2)⁻¹) w :=
    hV.hasDerivAt.comp w (hasDerivAt_inv hw.ne')
  refine ((hasDerivAt_id' w).mul hcomp).congr_deriv ?_
  have hne : w ≠ 0 := hw.ne'
  field_simp
  ring

/-- Spatial differentiability of the projective Kelvin transform $w \mapsto w V(w^{-1})$ at
$z > 0$. -/
theorem differentiableAt_kelvinInvert_space {V : ℝ → ℝ} {z : ℝ} (hz : 0 < z)
    (hV : ∀ x > 0, DifferentiableAt ℝ V x) :
    DifferentiableAt ℝ (fun w ↦ w * V w⁻¹) z :=
  (hasDerivAt_kelvinInvert_space hz (hV z⁻¹ (inv_pos.mpr hz))).differentiableAt

private lemma hasDerivAt_deriv_kelvinInvert_space {V : ℝ → ℝ} {z : ℝ} (hz : 0 < z)
    (hV : ∀ x > 0, DifferentiableAt ℝ V x) (hdV : DifferentiableAt ℝ (deriv V) z⁻¹) :
    HasDerivAt (deriv (fun w ↦ w * V w⁻¹)) (deriv (deriv V) z⁻¹ / z ^ 3) z := by
  have hEq : deriv (fun w ↦ w * V w⁻¹) =ᶠ[𝓝 z] fun w ↦ V w⁻¹ - w⁻¹ * deriv V w⁻¹ := by
    filter_upwards [Ioi_mem_nhds hz] with w hw
    exact (hasDerivAt_kelvinInvert_space hw (hV w⁻¹ (inv_pos.mpr hw))).deriv
  have h1 : HasDerivAt (fun w ↦ V w⁻¹) (deriv V z⁻¹ * -(z ^ 2)⁻¹) z :=
    (hV z⁻¹ (inv_pos.mpr hz)).hasDerivAt.comp z (hasDerivAt_inv hz.ne')
  have h2 : HasDerivAt (fun w ↦ deriv V w⁻¹) (deriv (deriv V) z⁻¹ * -(z ^ 2)⁻¹) z :=
    HasDerivAt.comp (h₂ := deriv V) z hdV.hasDerivAt (hasDerivAt_inv hz.ne')
  have h3 : HasDerivAt (fun w ↦ w⁻¹ * deriv V w⁻¹)
      (-(z ^ 2)⁻¹ * deriv V z⁻¹ + z⁻¹ * (deriv (deriv V) z⁻¹ * -(z ^ 2)⁻¹)) z :=
    (hasDerivAt_inv hz.ne').mul h2
  refine (h1.sub h3).congr_deriv ?_ |>.congr_of_eventuallyEq hEq
  have hne : z ≠ 0 := hz.ne'
  field_simp
  ring

/-- Second-order spatial differentiability of $w \mapsto w V(w^{-1})$ at $z > 0$. -/
theorem differentiableAt_deriv_kelvinInvert_space {V : ℝ → ℝ} {z : ℝ} (hz : 0 < z)
    (hV : ∀ x > 0, DifferentiableAt ℝ V x) (hdV : DifferentiableAt ℝ (deriv V) z⁻¹) :
    DifferentiableAt ℝ (deriv (fun w ↦ w * V w⁻¹)) z :=
  (hasDerivAt_deriv_kelvinInvert_space hz hV hdV).differentiableAt

/-- Exact second-derivative identity $(w V(w^{-1}))''(z) = z^{-3} V''(z^{-1})$ for $z > 0$. -/
theorem deriv_deriv_kelvinInvert_space {V : ℝ → ℝ} {z : ℝ} (hz : 0 < z)
    (hV : ∀ x > 0, DifferentiableAt ℝ V x) (hdV : DifferentiableAt ℝ (deriv V) z⁻¹) :
    deriv (deriv (fun w ↦ w * V w⁻¹)) z = z ^ (-3 : ℝ) * deriv (deriv V) z⁻¹ := by
  rw [(hasDerivAt_deriv_kelvinInvert_space hz hV hdV).deriv,
    show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hz.le, Real.rpow_natCast,
    div_eq_inv_mul]

/-- Quotient-form second-derivative identity $(w V(w^{-1}))''(z) = V''(z^{-1}) / z^3$ for
$z > 0$. -/
theorem deriv_deriv_kelvinInvert_space_div {V : ℝ → ℝ} {z : ℝ} (hz : 0 < z)
    (hV : ∀ x > 0, DifferentiableAt ℝ V x) (hdV : DifferentiableAt ℝ (deriv V) z⁻¹) :
    deriv (deriv (fun w ↦ w * V w⁻¹)) z = deriv (deriv V) z⁻¹ / z ^ 3 :=
  (hasDerivAt_deriv_kelvinInvert_space hz hV hdV).deriv

/-- Intertwining identity for `cevOp` under projective Kelvin inversion: at $z > 0$, `cevOp` with
exponent $2 - \alpha$ on $w \mapsto w V(w^{-1})$ equals $z$ times `cevOp` with exponent $\alpha$ on
$V$ at $z^{-1}$. -/
theorem cevOp_kelvinInvert {σ α : ℝ} {V : ℝ → ℝ} {z : ℝ} (hz : 0 < z)
    (hV : ∀ x > 0, DifferentiableAt ℝ V x) (hdV : DifferentiableAt ℝ (deriv V) z⁻¹) :
    cevOp σ (2 - α) (fun w ↦ w * V w⁻¹) z = z * cevOp σ α V z⁻¹ := by
  rw [cevOp_def, cevOp_def, deriv_deriv_kelvinInvert_space hz hV hdV]
  have hpow : z ^ (2 * (2 - α)) * z ^ (-3 : ℝ) = z * z⁻¹ ^ (2 * α) := by
    rw [← Real.rpow_add hz, Real.inv_rpow hz.le, ← Real.rpow_neg hz.le]
    nth_rw 2 [← Real.rpow_one z]
    rw [← Real.rpow_add hz]
    congr 1; ring
  calc
    1 / 2 * σ ^ 2 * z ^ (2 * (2 - α)) * (z ^ (-3 : ℝ) * deriv (deriv V) z⁻¹)
      = 1 / 2 * σ ^ 2 * (z ^ (2 * (2 - α)) * z ^ (-3 : ℝ)) * deriv (deriv V) z⁻¹ := by ring
    _ = 1 / 2 * σ ^ 2 * (z * z⁻¹ ^ (2 * α)) * deriv (deriv V) z⁻¹ := by rw [hpow]
    _ = z * (1 / 2 * σ ^ 2 * z⁻¹ ^ (2 * α) * deriv (deriv V) z⁻¹) := by ring

private lemma solvesCEVPDEOn_kelvinInvert_of {σ α : ℝ} {I : Set ℝ} {U : ℝ → ℝ → ℝ}
    (hU : SolvesCEVPDEOn σ α I U) :
    SolvesCEVPDEOn σ (2 - α) I (kelvinInvert U) := by
  rw [solvesCEVPDEOn_iff] at hU ⊢
  intro t ht z hz
  obtain ⟨hdt, _, hdzz, hpde⟩ := hU t ht z⁻¹ (inv_pos.mpr hz)
  have hV : ∀ x > 0, DifferentiableAt ℝ (U t) x := fun x hx ↦ (hU t ht x hx).2.1
  refine ⟨hdt.const_mul z, differentiableAt_kelvinInvert_space hz hV,
    differentiableAt_deriv_kelvinInvert_space hz hV hdzz, ?_⟩
  change deriv (fun s ↦ z * U s z⁻¹) t = cevOp σ (2 - α) (fun w ↦ w * U t w⁻¹) z
  rw [deriv_const_mul_field z, hpde, cevOp_kelvinInvert hz hV hdzz]

/-- Projective Kelvin inversion establishes an exact equivalence between CEV PDE solutions with
exponent $\alpha$ and CEV PDE solutions with dual exponent $2 - \alpha$. -/
theorem solvesCEVPDEOn_kelvinInvert_iff {σ α : ℝ} {I : Set ℝ} {U : ℝ → ℝ → ℝ} :
    SolvesCEVPDEOn σ (2 - α) I (kelvinInvert U) ↔ SolvesCEVPDEOn σ α I U := by
  refine ⟨fun h ↦ ?_, solvesCEVPDEOn_kelvinInvert_of⟩
  have h2 := solvesCEVPDEOn_kelvinInvert_of h
  rw [show 2 - (2 - α) = α by ring] at h2
  exact solvesCEVPDEOn_congr_pos (fun s x hx ↦ kelvinInvert_kelvinInvert hx.ne') h2

private lemma continuousOn_kelvinInvert {T : ℝ} {U : ℝ → ℝ → ℝ}
    (hU : ContinuousOn (Function.uncurry U) (Set.Icc 0 T ×ˢ Set.Ioi 0)) :
    ContinuousOn (Function.uncurry (kelvinInvert U)) (Set.Icc 0 T ×ˢ Set.Ioi 0) := by
  have hinv_cont : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1, p.2⁻¹)) (Set.Icc 0 T ×ˢ Set.Ioi 0) :=
    continuousOn_fst.prodMk (continuousOn_snd.inv₀ fun _ hp ↦ hp.2.ne')
  exact continuousOn_snd.mul (hU.comp hinv_cont fun ⟨_, _⟩ ⟨ht, hz⟩ ↦ ⟨ht, inv_pos.mpr hz⟩)

/-- Projective Kelvin inversion establishes an exact equivalence between the CEV Cauchy problem
with exponent $\alpha$ and initial data $\Phi$ and the dual CEV Cauchy problem with exponent
$2 - \alpha$ and initial data $z \mapsto z \Phi(z^{-1})$. -/
theorem isCEVCauchySol_kelvinInvert_iff {σ α T : ℝ} {Φ : ℝ → ℝ} {U : ℝ → ℝ → ℝ} :
    IsCEVCauchySol σ (2 - α) T (fun z ↦ z * Φ z⁻¹) (kelvinInvert U) ↔
      IsCEVCauchySol σ α T Φ U := by
  rw [isCEVCauchySol_iff, isCEVCauchySol_iff]
  constructor
  · rintro ⟨hcont, hpde, hinit⟩
    refine ⟨(continuousOn_kelvinInvert hcont).congr
        fun ⟨_, _⟩ hp ↦ (kelvinInvert_kelvinInvert hp.2.ne').symm,
      solvesCEVPDEOn_kelvinInvert_iff.mp hpde, fun x hx ↦ ?_⟩
    have hspec := hinit x⁻¹ (inv_pos.mpr hx)
    simp only [kelvinInvert_apply, inv_inv] at hspec
    exact mul_left_cancel₀ (inv_ne_zero hx.ne') hspec
  · rintro ⟨hcont, hpde, hinit⟩
    exact ⟨continuousOn_kelvinInvert hcont, solvesCEVPDEOn_kelvinInvert_iff.mpr hpde,
      fun z hz ↦ by rw [kelvinInvert_def, hinit z⁻¹ (inv_pos.mpr hz)]⟩

/-- Exponent duality between the supercritical CEV regime $\alpha > 3/2$ and the subcritical
attainability regime $2 - \alpha < 1/2$. -/
theorem three_div_two_lt_iff_two_sub_lt_one_div_two {α : ℝ} :
    3 / 2 < α ↔ 2 - α < 1 / 2 := by constructor <;> intro h <;> linarith

/-- Exponent duality between the intermediate supercritical CEV regime $1 < \alpha \le 3/2$ and the
absorbing regime $1/2 \le 2 - \alpha < 1$. -/
theorem one_lt_and_le_three_div_two_iff {α : ℝ} :
    1 < α ∧ α ≤ 3 / 2 ↔ 1 / 2 ≤ 2 - α ∧ 2 - α < 1 := by
  constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩

/-! ### 2. Power-Diffeomorphism Calculus Helpers on $(0, \infty)$ -/

private lemma hasDerivAt_const_mul_rpow_pos {C p u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun s : ℝ ↦ C * s ^ p) (p * (C * u ^ p) / u) u := by
  refine ((Real.hasDerivAt_rpow_const (Or.inl hu.ne')).const_mul C).congr_deriv ?_
  rw [Real.rpow_sub_one hu.ne' p]; ring

/-- First-order chain rule for compositions $s \mapsto V(C s^p)$ at $u > 0$. -/
theorem hasDerivAt_comp_const_mul_rpow {V : ℝ → ℝ} {C p u : ℝ} (hu : 0 < u)
    (hV : DifferentiableAt ℝ V (C * u ^ p)) :
    HasDerivAt (fun s : ℝ ↦ V (C * s ^ p)) (deriv V (C * u ^ p) * (p * (C * u ^ p) / u)) u :=
  hV.hasDerivAt.comp u (hasDerivAt_const_mul_rpow_pos hu)

/-- Second-order chain rule for compositions $s \mapsto V(C s^p)$ at $z > 0$ when $C > 0$. -/
theorem hasDerivAt_deriv_comp_const_mul_rpow {V : ℝ → ℝ} {C p z : ℝ} (hC : 0 < C)
    (hz : 0 < z) (hV : ∀ x > 0, DifferentiableAt ℝ V x)
    (hdV : DifferentiableAt ℝ (deriv V) (C * z ^ p)) :
    HasDerivAt (deriv (fun s : ℝ ↦ V (C * s ^ p)))
      (deriv (deriv V) (C * z ^ p) * (p * (C * z ^ p) / z) ^ 2 +
        deriv V (C * z ^ p) * (p * (p - 1) * (C * z ^ p) / z ^ 2)) z := by
  have hEq : deriv (fun s : ℝ ↦ V (C * s ^ p)) =ᶠ[𝓝 z]
      fun u ↦ deriv V (C * u ^ p) * (p * (C * u ^ p) * u⁻¹) := by
    filter_upwards [Ioi_mem_nhds hz] with u hu
    rw [(hasDerivAt_comp_const_mul_rpow hu
      (hV _ (mul_pos hC (Real.rpow_pos_of_pos hu p)))).deriv, div_eq_mul_inv]
  have h1 : HasDerivAt (fun u : ℝ ↦ deriv V (C * u ^ p))
      (deriv (deriv V) (C * z ^ p) * (p * (C * z ^ p) / z)) z :=
    HasDerivAt.comp (h₂ := deriv V) z hdV.hasDerivAt (hasDerivAt_const_mul_rpow_pos hz)
  have h2 : HasDerivAt (fun u : ℝ ↦ p * (C * u ^ p) * u⁻¹)
      (p * (p * (C * z ^ p) / z) * z⁻¹ + p * (C * z ^ p) * -(z ^ 2)⁻¹) z :=
    ((hasDerivAt_const_mul_rpow_pos hz).const_mul p).mul (hasDerivAt_inv hz.ne')
  refine ((h1.mul h2).congr_deriv ?_).congr_of_eventuallyEq hEq
  have hne : z ≠ 0 := hz.ne'
  field_simp
  ring

private lemma inv_power_right_inv {C p w : ℝ} (hC : 0 < C) (hp : p ≠ 0) (hw : 0 < w) :
    C * ((w / C) ^ (1 / p)) ^ p = w := by
  rw [← Real.rpow_mul (div_pos hw hC).le, one_div_mul_cancel hp, Real.rpow_one,
    mul_div_cancel₀ _ hC.ne']

private lemma inv_power_left_inv {C p u : ℝ} (hC : 0 < C) (hp : p ≠ 0) (hu : 0 < u) :
    (C * u ^ p / C) ^ (1 / p) = u := by
  rw [mul_div_cancel_left₀ _ hC.ne', ← Real.rpow_mul hu.le, mul_one_div_cancel hp, Real.rpow_one]

private lemma differentiableAt_inv_power {C : ℝ} (p : ℝ) {w : ℝ} (hC : 0 < C) (hw : 0 < w) :
    DifferentiableAt ℝ (fun w' : ℝ ↦ (w' / C) ^ (1 / p)) w :=
  (HasDerivAt.comp (h₂ := fun u : ℝ ↦ u ^ (1 / p)) w
    (Real.hasDerivAt_rpow_const (p := 1 / p) (Or.inl (div_pos hw hC).ne'))
    ((hasDerivAt_id' w).div_const C)).differentiableAt

/-- First-order differentiability transfer back along $u \mapsto C u^p$ on $(0, \infty)$. -/
theorem differentiableAt_of_comp_const_mul_rpow {V : ℝ → ℝ} {C p : ℝ}
    (hC : 0 < C) (hp : p ≠ 0)
    (hW : ∀ u > 0, DifferentiableAt ℝ (fun s : ℝ ↦ V (C * s ^ p)) u) :
    ∀ w > 0, DifferentiableAt ℝ V w := by
  intro w hw
  have hψpos : 0 < (w / C) ^ (1 / p) := Real.rpow_pos_of_pos (div_pos hw hC) (1 / p)
  have hcomp : DifferentiableAt ℝ
      (fun w' : ℝ ↦ V (C * ((w' / C) ^ (1 / p)) ^ p)) w :=
    DifferentiableAt.comp (g := fun s : ℝ ↦ V (C * s ^ p)) w
      (hW _ hψpos) (differentiableAt_inv_power p hC hw)
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hw] with w' hw'
  exact (congrArg V (inv_power_right_inv hC hp hw')).symm

/-- Second-order differentiability transfer back along $u \mapsto C u^p$ at $z > 0$. -/
theorem differentiableAt_deriv_of_comp_const_mul_rpow {V : ℝ → ℝ} {C p z : ℝ}
    (hC : 0 < C) (hp : p ≠ 0) (hz : 0 < z)
    (hW : ∀ u > 0, DifferentiableAt ℝ (fun s : ℝ ↦ V (C * s ^ p)) u)
    (hdW : DifferentiableAt ℝ (deriv (fun s : ℝ ↦ V (C * s ^ p))) z) :
    DifferentiableAt ℝ (deriv V) (C * z ^ p) := by
  have hV : ∀ w > 0, DifferentiableAt ℝ V w :=
    differentiableAt_of_comp_const_mul_rpow hC hp hW
  set w := C * z ^ p
  have hw : 0 < w := mul_pos hC (Real.rpow_pos_of_pos hz p)
  have hψw : (w / C) ^ (1 / p) = z := inv_power_left_inv hC hp hz
  have hEq : deriv V =ᶠ[𝓝 w] fun w' : ℝ ↦
      deriv (fun s : ℝ ↦ V (C * s ^ p)) ((w' / C) ^ (1 / p)) *
        (((w' / C) ^ (1 / p)) / (p * w')) := by
    filter_upwards [Ioi_mem_nhds hw] with w' hw'
    have hψpos : 0 < (w' / C) ^ (1 / p) := Real.rpow_pos_of_pos (div_pos hw' hC) (1 / p)
    have hright : C * ((w' / C) ^ (1 / p)) ^ p = w' := inv_power_right_inv hC hp hw'
    have hchain := (hasDerivAt_comp_const_mul_rpow hψpos (by rw [hright]; exact hV w' hw')).deriv
    rw [hright] at hchain
    rw [hchain]
    have hpne : p ≠ 0 := hp
    have hw'ne : w' ≠ 0 := hw'.ne'
    have hψne : (w' / C) ^ (1 / p) ≠ 0 := hψpos.ne'
    field_simp
  have hdW' : DifferentiableAt ℝ (deriv (fun s : ℝ ↦ V (C * s ^ p))) ((w / C) ^ (1 / p)) := by
    rwa [hψw]
  have hd1 : DifferentiableAt ℝ
      (fun w' : ℝ ↦ deriv (fun s : ℝ ↦ V (C * s ^ p)) ((w' / C) ^ (1 / p))) w :=
    DifferentiableAt.comp (g := deriv (fun s : ℝ ↦ V (C * s ^ p))) w
      hdW' (differentiableAt_inv_power p hC hw)
  have hd2 : DifferentiableAt ℝ (fun w' : ℝ ↦ ((w' / C) ^ (1 / p)) / (p * w')) w :=
    (differentiableAt_inv_power p hC hw).div (differentiableAt_id.const_mul p)
      (mul_ne_zero hp hw.ne')
  exact (hd1.fun_mul hd2).congr_of_eventuallyEq hEq

/-! ### 3. Bessel $B$-Equation Reduction and Erratum Counterexample -/

/-- Kipriyanov's Bessel operator $B_y W(y) = W''(y) + (\beta / y) W'(y)$. -/
noncomputable def besselBOp (β : ℝ) (W : ℝ → ℝ) (y : ℝ) : ℝ :=
  deriv (deriv W) y + (β / y) * deriv W y

/-- Unfolding formula for `besselBOp`. -/
theorem besselBOp_def (β : ℝ) (W : ℝ → ℝ) (y : ℝ) :
    besselBOp β W y = deriv (deriv W) y + (β / y) * deriv W y := by rfl

@[simp, grind =]
theorem besselBOp_apply (β : ℝ) (W : ℝ → ℝ) (y : ℝ) :
    besselBOp β W y = deriv (deriv W) y + (β / y) * deriv W y := by rfl

/-- Classical solution of Kipriyanov's Bessel $B$-equation $W_t = W_{yy} + (\beta / y) W_y$ on
$I \times (0, \infty)$. -/
def SolvesBesselBEqOn (β : ℝ) (I : Set ℝ) (W : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ I, ∀ y > 0,
    DifferentiableAt ℝ (fun s ↦ W s y) t ∧
      DifferentiableAt ℝ (W t) y ∧
      DifferentiableAt ℝ (deriv (W t)) y ∧
      deriv (fun s ↦ W s y) t = besselBOp β (W t) y

/-- Unfolding formula for `SolvesBesselBEqOn`. -/
theorem solvesBesselBEqOn_def (β : ℝ) (I : Set ℝ) (W : ℝ → ℝ → ℝ) :
    SolvesBesselBEqOn β I W =
      (∀ t ∈ I, ∀ y > 0,
        DifferentiableAt ℝ (fun s ↦ W s y) t ∧
          DifferentiableAt ℝ (W t) y ∧
          DifferentiableAt ℝ (deriv (W t)) y ∧
          deriv (fun s ↦ W s y) t = besselBOp β (W t) y) := by rfl

@[simp, grind =]
theorem solvesBesselBEqOn_iff {β : ℝ} {I : Set ℝ} {W : ℝ → ℝ → ℝ} :
    SolvesBesselBEqOn β I W ↔
      ∀ t ∈ I, ∀ y > 0,
        DifferentiableAt ℝ (fun s ↦ W s y) t ∧
          DifferentiableAt ℝ (W t) y ∧
          DifferentiableAt ℝ (deriv (W t)) y ∧
          deriv (fun s ↦ W s y) t = besselBOp β (W t) y := Iff.rfl

/-- Standing-assumption counterexample to the literal $B$-equation coordinate substitution
$x = (y / (1 - \beta))^{1 - \beta}$, $\alpha = \beta / (1 - \beta)$: for $\sigma > 0$ and
$\beta = 1/2$ (so $\alpha = 1 > 0$), $U(t, x) = x^2 e^{\sigma^2 t}$ solves the CEV PDE on all of
$\mathbb{R} \times (0, \infty)$, yet $W(t, y) = U(t, (y / (1 - 1/2))^{1 - 1/2})$ does not solve
`SolvesBesselBEqOn (1 / 2) (Set.Ioo 0 1)`. -/
theorem not_solvesBesselBEqOn_printed_transform {σ : ℝ} (hσ : 0 < σ) :
    let U : ℝ → ℝ → ℝ := fun t x ↦ x ^ 2 * Real.exp (σ ^ 2 * t)
    SolvesCEVPDEOn σ 1 Set.univ U ∧
      ¬ SolvesBesselBEqOn (1 / 2) (Set.Ioo 0 1)
          (fun t y ↦ U t ((y / (1 - (1 / 2 : ℝ))) ^ (1 - (1 / 2 : ℝ)))) := by
  refine ⟨solvesCEVPDEOn_iff.mpr fun t _ x _ ↦ ?_, fun hW ↦ ?_⟩
  · have hdt : HasDerivAt (fun s ↦ x ^ 2 * Real.exp (σ ^ 2 * s))
        (x ^ 2 * (Real.exp (σ ^ 2 * t) * (σ ^ 2 * 1))) t :=
      (((hasDerivAt_id' t).const_mul (σ ^ 2)).exp).const_mul (x ^ 2)
    have hd1 : ∀ z : ℝ, HasDerivAt (fun y : ℝ ↦ y ^ 2 * Real.exp (σ ^ 2 * t))
        (2 * z * Real.exp (σ ^ 2 * t)) z := fun z ↦
      (((hasDerivAt_pow 2 z).mul_const (Real.exp (σ ^ 2 * t))).congr_deriv (by ring))
    have hd1_eq : deriv (fun y : ℝ ↦ y ^ 2 * Real.exp (σ ^ 2 * t)) =
        fun z ↦ 2 * z * Real.exp (σ ^ 2 * t) := funext fun z ↦ (hd1 z).deriv
    have hd2 : HasDerivAt (fun z : ℝ ↦ 2 * z * Real.exp (σ ^ 2 * t))
        (2 * 1 * Real.exp (σ ^ 2 * t)) x :=
      ((hasDerivAt_id' x).const_mul 2).mul_const (Real.exp (σ ^ 2 * t))
    refine ⟨hdt.differentiableAt, (hd1 x).differentiableAt, ?_, ?_⟩
    · rw [hd1_eq]; exact hd2.differentiableAt
    · rw [hdt.deriv, cevOp_def, hd1_eq, hd2.deriv, show (2 : ℝ) * 1 = 2 by ring, Real.rpow_two]
      ring
  · have hy : 0 < σ⁻¹ := inv_pos.mpr hσ
    obtain ⟨_, _, _, heq⟩ := hW (1 / 2) ⟨by norm_num, by norm_num⟩ σ⁻¹ hy
    have hsimp : ∀ s z : ℝ, 0 < z →
        ((z / (1 - (1 / 2 : ℝ))) ^ (1 - (1 / 2 : ℝ))) ^ 2 * Real.exp (σ ^ 2 * s) =
          2 * z * Real.exp (σ ^ 2 * s) := fun s z hz ↦ by
      rw [show z / (1 - (1 / 2 : ℝ)) = 2 * z by ring, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring,
        ← Real.rpow_two, ← Real.rpow_mul (by positivity)]; norm_num
    have htime_eq : (fun s ↦ ((σ⁻¹ / (1 - (1 / 2 : ℝ))) ^ (1 - (1 / 2 : ℝ))) ^ 2 *
        Real.exp (σ ^ 2 * s)) = fun s ↦ 2 * σ⁻¹ * Real.exp (σ ^ 2 * s) :=
      funext fun s ↦ hsimp s σ⁻¹ hy
    have hdt : deriv (fun s ↦ 2 * σ⁻¹ * Real.exp (σ ^ 2 * s)) (1 / 2) =
        2 * σ * Real.exp (σ ^ 2 * (1 / 2)) := by
      rw [((((hasDerivAt_id' (1 / 2 : ℝ)).const_mul (σ ^ 2)).exp).const_mul (2 * σ⁻¹)).deriv]
      have hne : σ ≠ 0 := hσ.ne'; field_simp
    have hd_space : (deriv fun y ↦ ((y / (1 - (1 / 2 : ℝ))) ^ (1 - (1 / 2 : ℝ))) ^ 2 *
        Real.exp (σ ^ 2 * (1 / 2))) =ᶠ[𝓝 σ⁻¹] fun _ ↦ 2 * Real.exp (σ ^ 2 * (1 / 2)) := by
      filter_upwards [Ioi_mem_nhds hy] with z hz
      have hloc : (fun y ↦ ((y / (1 - (1 / 2 : ℝ))) ^ (1 - (1 / 2 : ℝ))) ^ 2 *
          Real.exp (σ ^ 2 * (1 / 2))) =ᶠ[𝓝 z] fun y ↦ 2 * y * Real.exp (σ ^ 2 * (1 / 2)) := by
        filter_upwards [Ioi_mem_nhds hz] with y hy' using hsimp (1 / 2) y hy'
      rw [hloc.deriv_eq]
      exact ((((hasDerivAt_id' z).const_mul 2).mul_const
        (Real.exp (σ ^ 2 * (1 / 2)))).congr_deriv (by ring)).deriv
    have hd2_val : deriv (deriv (fun y ↦ ((y / (1 - (1 / 2 : ℝ))) ^ (1 - (1 / 2 : ℝ))) ^ 2 *
        Real.exp (σ ^ 2 * (1 / 2)))) σ⁻¹ = 0 := by rw [hd_space.deriv_eq, deriv_const]
    dsimp only at heq
    rw [htime_eq, hdt, besselBOp_def, hd_space.self_of_nhds, hd2_val, div_inv_eq_mul,
      show 0 + 1 / 2 * σ * (2 * Real.exp (σ ^ 2 * (1 / 2))) =
        σ * Real.exp (σ ^ 2 * (1 / 2)) by ring] at heq
    nlinarith [Real.exp_pos (σ ^ 2 * (1 / 2))]

/-- Repaired Bessel $B$-equation coordinate map
$y \mapsto (\sigma y / (\sqrt{2}\,|1 - \beta|))^{1 - \beta}$. -/
noncomputable def besselBCoord (σ β y : ℝ) : ℝ :=
  (σ * y / (Real.sqrt 2 * |1 - β|)) ^ (1 - β)

/-- Unfolding formula for `besselBCoord`. -/
theorem besselBCoord_def (σ β y : ℝ) :
    besselBCoord σ β y = (σ * y / (Real.sqrt 2 * |1 - β|)) ^ (1 - β) := by rfl

@[simp, grind =]
theorem besselBCoord_apply (σ β y : ℝ) :
    besselBCoord σ β y = (σ * y / (Real.sqrt 2 * |1 - β|)) ^ (1 - β) := by rfl

/-- Positivity of `besselBCoord` for $\sigma > 0$, $\beta \ne 1$, and $y > 0$. -/
theorem besselBCoord_pos {σ β y : ℝ} (hσ : 0 < σ) (hβ : β ≠ 1) (hy : 0 < y) :
    0 < besselBCoord σ β y :=
  Real.rpow_pos_of_pos (div_pos (mul_pos hσ hy)
    (mul_pos (Real.sqrt_pos.mpr zero_lt_two) (abs_pos.mpr (sub_ne_zero.mpr hβ.symm)))) _

private lemma besselBCoord_eq_const_mul_rpow {σ β y : ℝ} (hσ : 0 < σ) (hβ : β ≠ 1) (hy : 0 < y) :
    besselBCoord σ β y =
      (σ / (Real.sqrt 2 * |1 - β|)) ^ (1 - β) * y ^ (1 - β) := by
  have hk : 0 < σ / (Real.sqrt 2 * |1 - β|) :=
    div_pos hσ (mul_pos (Real.sqrt_pos.mpr zero_lt_two) (abs_pos.mpr (sub_ne_zero.mpr hβ.symm)))
  rw [besselBCoord_def, show σ * y / (Real.sqrt 2 * |1 - β|) =
    (σ / (Real.sqrt 2 * |1 - β|)) * y by ring, Real.mul_rpow hk.le hy.le]

/-- Exact operator intertwining between `besselBOp` and `cevOp` with exponent $-\beta / (1 - \beta)$
under `besselBCoord`. -/
theorem besselBOp_comp_besselBCoord {σ β : ℝ} {V : ℝ → ℝ} {y : ℝ}
    (hσ : 0 < σ) (hβ : β ≠ 1) (hy : 0 < y)
    (hV : ∀ x > 0, DifferentiableAt ℝ V x)
    (hdV : DifferentiableAt ℝ (deriv V) (besselBCoord σ β y)) :
    besselBOp β (fun s ↦ V (besselBCoord σ β s)) y =
      cevOp σ (-β / (1 - β)) V (besselBCoord σ β y) := by
  have hp : 1 - β ≠ 0 := sub_ne_zero.mpr hβ.symm
  set k := σ / (Real.sqrt 2 * |1 - β|)
  have hk : 0 < k := div_pos hσ (mul_pos (Real.sqrt_pos.mpr zero_lt_two) (abs_pos.mpr hp))
  set C := k ^ (1 - β)
  have hC : 0 < C := Real.rpow_pos_of_pos hk (1 - β)
  have hcoord : besselBCoord σ β y = C * y ^ (1 - β) :=
    besselBCoord_eq_const_mul_rpow hσ hβ hy
  have hEq : (fun s ↦ V (besselBCoord σ β s)) =ᶠ[𝓝 y] fun s ↦ V (C * s ^ (1 - β)) := by
    filter_upwards [Ioi_mem_nhds hy] with s hs
    exact congrArg V (besselBCoord_eq_const_mul_rpow hσ hβ hs)
  have hd1 : deriv (fun s ↦ V (besselBCoord σ β s)) y =
      deriv V (C * y ^ (1 - β)) * ((1 - β) * (C * y ^ (1 - β)) / y) := by
    rw [hEq.deriv_eq]
    exact (hasDerivAt_comp_const_mul_rpow hy (hcoord ▸ hV _ (besselBCoord_pos hσ hβ hy))).deriv
  have hd2 : deriv (deriv (fun s ↦ V (besselBCoord σ β s))) y =
      deriv (deriv V) (C * y ^ (1 - β)) * ((1 - β) * (C * y ^ (1 - β)) / y) ^ 2 +
        deriv V (C * y ^ (1 - β)) * ((1 - β) * ((1 - β) - 1) * (C * y ^ (1 - β)) / y ^ 2) := by
    rw [hEq.deriv.deriv_eq]
    exact (hasDerivAt_deriv_comp_const_mul_rpow hC hy hV (hcoord ▸ hdV)).deriv
  have halg : (1 - β) ^ 2 * (besselBCoord σ β y) ^ 2 / y ^ 2 =
      1 / 2 * σ ^ 2 * (besselBCoord σ β y) ^ (2 * (-β / (1 - β))) := by
    have hky : 0 < k * y := mul_pos hk hy
    have hphi : besselBCoord σ β y = (k * y) ^ (1 - β) := by
      rw [besselBCoord_def]; congr 1; dsimp [k]; ring
    have hrhs_pow : (besselBCoord σ β y) ^ (2 * (-β / (1 - β))) = (k * y) ^ (-2 * β) := by
      rw [hphi, ← Real.rpow_mul hky.le]; congr 1; field_simp
    have hlhs_pow : (besselBCoord σ β y) ^ 2 / y ^ 2 = k ^ 2 * (k * y) ^ (-2 * β) := by
      rw [hphi, ← Real.rpow_two ((k * y) ^ (1 - β)), ← Real.rpow_mul hky.le,
        show (1 - β) * 2 = (2 : ℝ) + (-2 * β) by ring, Real.rpow_add hky, Real.rpow_two]
      have hyne : y ≠ 0 := hy.ne'; field_simp
    have hk2 : (1 - β) ^ 2 * k ^ 2 = 1 / 2 * σ ^ 2 := by
      have hkne : Real.sqrt 2 * |1 - β| ≠ 0 :=
        mul_ne_zero (Real.sqrt_pos.mpr zero_lt_two).ne' (abs_pos.mpr hp).ne'
      dsimp [k]; rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), sq_abs]; field_simp
    rw [show (1 - β) ^ 2 * (besselBCoord σ β y) ^ 2 / y ^ 2 =
      (1 - β) ^ 2 * ((besselBCoord σ β y) ^ 2 / y ^ 2) by ring, hlhs_pow, hrhs_pow, ← mul_assoc,
      hk2]
  rw [besselBOp_def, hd1, hd2, ← hcoord, cevOp_def]
  have hyne : y ≠ 0 := hy.ne'
  have hcancel : deriv (deriv V) (besselBCoord σ β y) * ((1 - β) * besselBCoord σ β y / y) ^ 2 +
      deriv V (besselBCoord σ β y) * ((1 - β) * (1 - β - 1) * besselBCoord σ β y / y ^ 2) +
      β / y * (deriv V (besselBCoord σ β y) * ((1 - β) * besselBCoord σ β y / y)) =
      ((1 - β) ^ 2 * (besselBCoord σ β y) ^ 2 / y ^ 2) *
        deriv (deriv V) (besselBCoord σ β y) := by field_simp; ring
  rw [hcancel, halg]

/-- Sharp repaired equivalence between the CEV PDE with exponent $-\beta / (1 - \beta)$ and
Kipriyanov's Bessel $B$-equation under `besselBCoord` for $\sigma > 0$ and $\beta \ne 1$. -/
theorem solvesCEVPDEOn_iff_solvesBesselBEqOn {σ β : ℝ} {I : Set ℝ} {U : ℝ → ℝ → ℝ}
    (hσ : 0 < σ) (hβ : β ≠ 1) :
    SolvesCEVPDEOn σ (-β / (1 - β)) I U ↔
      SolvesBesselBEqOn β I (fun t y ↦ U t (besselBCoord σ β y)) := by
  have hp : 1 - β ≠ 0 := sub_ne_zero.mpr hβ.symm
  set k := σ / (Real.sqrt 2 * |1 - β|)
  have hk : 0 < k := div_pos hσ (mul_pos (Real.sqrt_pos.mpr zero_lt_two) (abs_pos.mpr hp))
  set C := k ^ (1 - β)
  have hC : 0 < C := Real.rpow_pos_of_pos hk (1 - β)
  rw [solvesCEVPDEOn_iff]
  constructor
  · intro hU t ht y hy
    have hx : 0 < besselBCoord σ β y := besselBCoord_pos hσ hβ hy
    obtain ⟨hdt, _, hdxx, hpde⟩ := hU t ht _ hx
    have hV : ∀ x' > 0, DifferentiableAt ℝ (U t) x' := fun x' hx' ↦ (hU t ht x' hx').2.1
    have hEq : (fun s ↦ U t (besselBCoord σ β s)) =ᶠ[𝓝 y] fun s ↦ U t (C * s ^ (1 - β)) := by
      filter_upwards [Ioi_mem_nhds hy] with s hs
      exact congrArg (U t) (besselBCoord_eq_const_mul_rpow hσ hβ hs)
    have hcoord : besselBCoord σ β y = C * y ^ (1 - β) :=
      besselBCoord_eq_const_mul_rpow hσ hβ hy
    refine ⟨hdt,
      ((hasDerivAt_comp_const_mul_rpow (V := U t) hy
        (hcoord ▸ hV _ hx)).differentiableAt).congr_of_eventuallyEq hEq,
      ((hasDerivAt_deriv_comp_const_mul_rpow (V := U t) hC hy hV
        (hcoord ▸ hdxx)).differentiableAt).congr_of_eventuallyEq hEq.deriv, ?_⟩
    dsimp only; rw [hpde, besselBOp_comp_besselBCoord hσ hβ hy hV hdxx]
  · intro hW t ht x hx
    have hW_pow : ∀ u > 0, DifferentiableAt ℝ (fun s ↦ U t (C * s ^ (1 - β))) u := fun u hu ↦
      ((hW t ht u hu).2.1).congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds hu)
        fun s hs ↦ (congrArg (U t) (besselBCoord_eq_const_mul_rpow hσ hβ hs)).symm)
    have hUt : ∀ x' > 0, DifferentiableAt ℝ (U t) x' :=
      differentiableAt_of_comp_const_mul_rpow hC hp hW_pow
    set y := (x / C) ^ (1 / (1 - β))
    have hy : 0 < y := Real.rpow_pos_of_pos (div_pos hx hC) _
    have hyx : besselBCoord σ β y = x := by
      rw [besselBCoord_eq_const_mul_rpow hσ hβ hy, inv_power_right_inv hC hp hx]
    obtain ⟨hdt, _, hd2y, hpde⟩ := hW t ht y hy
    have hEq_y : (fun s ↦ U t (C * s ^ (1 - β))) =ᶠ[𝓝 y] fun s ↦ U t (besselBCoord σ β s) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hy)
        fun s hs ↦ (congrArg (U t) (besselBCoord_eq_const_mul_rpow hσ hβ hs)).symm
    have hdxx : DifferentiableAt ℝ (deriv (U t)) x := by
      rw [← inv_power_right_inv hC hp hx]
      exact differentiableAt_deriv_of_comp_const_mul_rpow hC hp hy hW_pow
        (hd2y.congr_of_eventuallyEq hEq_y.deriv)
    have htime : (fun s ↦ U s (besselBCoord σ β y)) = fun s ↦ U s x :=
      funext fun s ↦ congrArg (U s) hyx
    dsimp only at hdt hpde; rw [htime] at hdt hpde
    refine ⟨hdt, hUt x hx, hdxx, ?_⟩
    rw [hpde, besselBOp_comp_besselBCoord hσ hβ hy hUt (hyx ▸ hdxx), hyx]

end Papers.arxiv_2501_18721
