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

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2512_12169.Equations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import PaperLib.Analysis.SpecialFunctions.Arcosh
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Degeneration

/-!
# Ansatz Connections and Exact Solutions (Sections IIa and IIb)

Formalizes the transformations and exact solutions in Sections IIa and IIb of Avinash Khare and
Avadh Saxena, *Some Novel Aspects of the Plane Pendulum in Classical Mechanics*
(`arXiv:2512.12169v1`), proved under standard Lean axioms.

## Main declarations

* `isMasterFirstSol_cos_half`, `isStaticSineGordonSol_two_arccos` — static sine-Gordon and master
  ODE I (`Eqs. (4)–(6), (11)`)
* `isMasterFirstSol_cosh_half`, `isStaticSinhGordonSol_two_arcosh` — static sinh-Gordon and
  master ODE I (`Eqs. (7)–(8), (12)`)
* `isMasterFirstSol_sin_half`, `isScaledPlanePendulumSol_two_arcsin` — plane pendulum and master
  ODE I (`Eqs. (2), (9)–(10), (13)`)
* `isMasterFirstSol_cos_half_inverted`, `isScaledInvertedPendulumSol_two_arccos` — inverted
  pendulum and master ODE I (`Eqs. (2a), (9a), (11a)`)
* `isMasterFirstSol_jacSn_div_sqrt`, `isMasterFirstSol_sqrt_mul_jacSn`, `isMasterFirstSol_tanh`,
  `isMasterFirstSol_sqrt_mul_jacCn_div_jacDn`, `isComplexMasterFirstSol_ptKink` — five exact
  solutions of master ODE I (`Eqs. (14)–(18)`)
* `isMasterSecondSol_cosh_half`, `isScaledHyperbolicPendulumSol_two_arcosh` — hyperbolic plane
  pendulum and master ODE II (`Eqs. (21)–(23), (28)`)
* `isMasterSecondSol_sin_half`, `isStaticSineGordonSol_two_arcsin` — static sine-Gordon and
  master ODE II (`Eqs. (4), (24)–(25), (27)`)
* `isMasterSecondSol_sin_half_inverted`, `isScaledInvertedPendulumSol_two_arcsin` — inverted
  pendulum and master ODE II (`Eqs. (2a), (24a), (27b)`)
* `isMasterSecondSol_cos_half`, `isScaledPlanePendulumSol_two_arccos` — plane pendulum and master
  ODE II (`Eqs. (2), (26), (29)`)
* `isMasterSecondSol_jacCn_div_sqrt`, `isMasterSecondSol_jacDn`, `isMasterSecondSol_sechR`,
  `isMasterSecondSol_sqrt_one_sub_div_jacDn` — four exact solutions of master ODE II
  (`Eqs. (30)–(31), (27a)`)

## Source correspondence

Compiled source `pendulum4.tex` (`arXiv:2512.12169v1`),
Sections IIa and IIb (`Eqs. (4)–(31)`).

## Formalization Notes

None for the statements formalized in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2512_12169

open Real Filter Set
open scoped Topology

/-! ### Private calculus, limit, and inverse-trigonometric helpers -/

private theorem hasDerivAt_cos_half {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun s ↦ Real.cos (f s / 2)) (-Real.sin (f x / 2) * (f' / 2)) x := by
  convert (Real.hasDerivAt_cos (f x / 2)).comp x (hf.div_const 2) using 1
  rfl

private theorem hasDerivAt_sin_half {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun s ↦ Real.sin (f s / 2)) (Real.cos (f x / 2) * (f' / 2)) x := by
  convert (Real.hasDerivAt_sin (f x / 2)).comp x (hf.div_const 2) using 1
  rfl

private theorem hasDerivAt_cosh_half {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun s ↦ Real.cosh (f s / 2)) (Real.sinh (f x / 2) * (f' / 2)) x := by
  convert (Real.hasDerivAt_cosh (f x / 2)).comp x (hf.div_const 2) using 1
  rfl

private theorem hasDerivAt_sinh_half {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun s ↦ Real.sinh (f s / 2)) (Real.cosh (f x / 2) * (f' / 2)) x := by
  convert (Real.hasDerivAt_sinh (f x / 2)).comp x (hf.div_const 2) using 1
  rfl

private theorem hasDerivAt_comp_div_const {g : ℝ → ℝ} {g' c y : ℝ}
    (hg : HasDerivAt g g' (y / c)) :
    HasDerivAt (fun x ↦ g (x / c)) ((1 / c) * g') y := by
  have hz : HasDerivAt (fun x : ℝ ↦ x / c) (1 / c) y := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id y).div_const c
  convert hg.comp y hz using 1
  · rfl
  · ring

private theorem hasSecondDerivAt_comp {f f' g g' : ℝ → ℝ} {d2 dg2 x : ℝ}
    (hf1 : HasDerivAt f (f' (g x)) (g x)) (hf2 : HasDerivAt f' d2 (g x))
    (hg1 : HasDerivAt g (g' x) x) (hg2 : HasDerivAt g' dg2 x) :
    HasDerivAt (fun s ↦ f (g s)) (f' (g x) * g' x) x ∧
      HasDerivAt (fun s ↦ f' (g s) * g' s) (d2 * g' x ^ 2 + f' (g x) * dg2) x := by
  refine ⟨hf1.comp x hg1, ?_⟩
  convert (hf2.comp x hg1).mul hg2 using 1
  · rfl
  · change d2 * g' x ^ 2 + f' (g x) * dg2 = d2 * g' x * g' x + f' (g x) * dg2
    ring

private theorem hasDerivAt_arcsin_deriv {r : ℝ} (hr : |r| < 1) :
    HasDerivAt (fun x ↦ 1 / √(1 - x ^ 2)) (r / ((1 - r ^ 2) * √(1 - r ^ 2))) r := by
  have hpos : 0 < 1 - r ^ 2 := by nlinarith [abs_lt.mp hr]
  have hsq_ne : √(1 - r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * r) r := by
    convert ((hasDerivAt_id r).pow 2).const_sub (1 : ℝ) using 1
    · rfl
    · simp only [id_eq]; ring
  have h2 : HasDerivAt (fun x : ℝ ↦ √(1 - x ^ 2)) ((-2 * r) / (2 * √(1 - r ^ 2))) r :=
    h1.sqrt hpos.ne'
  convert h2.inv hsq_ne using 1
  · ext x; simp [one_div]
  · rw [Real.sq_sqrt hpos.le]
    field_simp [hsq_ne]

private theorem hasDerivAt_arccos_deriv {r : ℝ} (hr : |r| < 1) :
    HasDerivAt (fun x ↦ -(1 / √(1 - x ^ 2))) (-r / ((1 - r ^ 2) * √(1 - r ^ 2))) r := by
  convert (hasDerivAt_arcsin_deriv hr).neg using 1
  ring

private theorem hasDerivAt_arcosh_deriv {r : ℝ} (hr : 1 < r) :
    HasDerivAt (fun x ↦ (√(x ^ 2 - 1))⁻¹) (-r / ((r ^ 2 - 1) * √(r ^ 2 - 1))) r := by
  have hpos : 0 < r ^ 2 - 1 := by nlinarith
  have hsq_ne : √(r ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 - 1) (2 * r) r := by
    convert ((hasDerivAt_id r).pow 2).sub_const (1 : ℝ) using 1
    · rfl
    · simp only [id_eq]; ring
  have h2 : HasDerivAt (fun x : ℝ ↦ √(x ^ 2 - 1)) ((2 * r) / (2 * √(r ^ 2 - 1))) r :=
    h1.sqrt hpos.ne'
  convert h2.inv hsq_ne using 1
  rw [Real.sq_sqrt hpos.le]
  field_simp [hsq_ne]

private theorem hasSecondDerivAt_two_arccos {u u' u'' : ℝ → ℝ} {x : ℝ}
    (hu1 : HasDerivAt u (u' x) x) (hu2 : HasDerivAt u' (u'' x) x) (hx : |u x| < 1) :
    HasDerivAt (fun s ↦ 2 * Real.arccos (u s)) (2 * (-(1 / √(1 - u x ^ 2)) * u' x)) x ∧
      HasDerivAt (fun s ↦ 2 * (-(1 / √(1 - u s ^ 2)) * u' s))
        (2 * (-u x * u' x ^ 2 - (1 - u x ^ 2) * u'' x) / ((1 - u x ^ 2) * √(1 - u x ^ 2))) x := by
  have hne1 : u x ≠ -1 := by linarith [(abs_lt.mp hx).1]
  have hne2 : u x ≠ 1 := by linarith [(abs_lt.mp hx).2]
  have hpos : 0 < 1 - u x ^ 2 := by nlinarith [abs_lt.mp hx]
  have hsq_ne : √(1 - u x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  obtain ⟨hc1, hc2⟩ := hasSecondDerivAt_comp
    (Real.hasDerivAt_arccos hne1 hne2) (hasDerivAt_arccos_deriv hx) hu1 hu2
  refine ⟨hc1.const_mul 2, ?_⟩
  convert hc2.const_mul 2 using 1
  field_simp [hpos.ne', hsq_ne]
  ring

private theorem hasSecondDerivAt_two_arcsin {u u' u'' : ℝ → ℝ} {x : ℝ}
    (hu1 : HasDerivAt u (u' x) x) (hu2 : HasDerivAt u' (u'' x) x) (hx : |u x| < 1) :
    HasDerivAt (fun s ↦ 2 * Real.arcsin (u s)) (2 * (1 / √(1 - u x ^ 2) * u' x)) x ∧
      HasDerivAt (fun s ↦ 2 * (1 / √(1 - u s ^ 2) * u' s))
        (2 * (u x * u' x ^ 2 + (1 - u x ^ 2) * u'' x) / ((1 - u x ^ 2) * √(1 - u x ^ 2))) x := by
  have hne1 : u x ≠ -1 := by linarith [(abs_lt.mp hx).1]
  have hne2 : u x ≠ 1 := by linarith [(abs_lt.mp hx).2]
  have hpos : 0 < 1 - u x ^ 2 := by nlinarith [abs_lt.mp hx]
  have hsq_ne : √(1 - u x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  obtain ⟨hc1, hc2⟩ := hasSecondDerivAt_comp
    (Real.hasDerivAt_arcsin hne1 hne2) (hasDerivAt_arcsin_deriv hx) hu1 hu2
  refine ⟨hc1.const_mul 2, ?_⟩
  convert hc2.const_mul 2 using 1
  field_simp [hpos.ne', hsq_ne]

private theorem hasSecondDerivAt_two_arcosh {u u' u'' : ℝ → ℝ} {x : ℝ}
    (hu1 : HasDerivAt u (u' x) x) (hu2 : HasDerivAt u' (u'' x) x) (hx : 1 < u x) :
    HasDerivAt (fun s ↦ 2 * Real.arcosh (u s)) (2 * ((√(u x ^ 2 - 1))⁻¹ * u' x)) x ∧
      HasDerivAt (fun s ↦ 2 * ((√(u s ^ 2 - 1))⁻¹ * u' s))
        (2 * (-u x * u' x ^ 2 + (u x ^ 2 - 1) * u'' x) / ((u x ^ 2 - 1) * √(u x ^ 2 - 1))) x := by
  have hpos : 0 < u x ^ 2 - 1 := by nlinarith
  have hsq_ne : √(u x ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have h1 : HasDerivAt Real.arcosh ((√(u x ^ 2 - 1))⁻¹) (u x) := by
    simpa using (hasDerivAt_id (u x)).arcosh hx
  obtain ⟨hc1, hc2⟩ := hasSecondDerivAt_comp h1 (hasDerivAt_arcosh_deriv hx) hu1 hu2
  refine ⟨hc1.const_mul 2, ?_⟩
  convert hc2.const_mul 2 using 1
  field_simp [hpos.ne', hsq_ne]

private theorem tendsto_div_sqrt_sub_self_nhdsLT_one (y : ℝ) :
    Tendsto (fun n : ℝ ↦ y / √n - y) (𝓝[<] 1) (𝓝 0) := by
  have hsqrt : Tendsto Real.sqrt (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    simpa using (Real.continuous_sqrt.tendsto 1).mono_left nhdsWithin_le_nhds
  have hdiv : Tendsto (fun n : ℝ ↦ y / √n) (𝓝[<] 1) (𝓝 (y / 1)) :=
    (tendsto_const_nhds (x := y)).div hsqrt one_ne_zero
  simpa using hdiv.sub (tendsto_const_nhds (x := y))

private theorem two_arccos_eq_two_arcsin {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a ^ 2 + b ^ 2 = 1) : 2 * Real.arccos a = 2 * Real.arcsin b := by
  have hb_eq : b = √(1 - a ^ 2) := by
    rw [← Real.sqrt_sq hb]
    congr 1
    linarith
  have hle : Real.arccos a ≤ π / 2 := Real.arccos_le_pi_div_two.mpr ha
  have hge : -(π / 2) ≤ Real.arccos a := by linarith [Real.arccos_nonneg a, Real.pi_pos]
  rw [hb_eq, ← Real.sin_arccos, Real.arcsin_sin hge hle]

private theorem two_arcsin_eq_two_arccos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a ^ 2 + b ^ 2 = 1) : 2 * Real.arcsin a = 2 * Real.arccos b :=
  (two_arccos_eq_two_arcsin hb ha (by linarith)).symm

private theorem isMasterFirstSol_mono {u : ℝ → ℝ} {S T : Set ℝ} (hST : S ⊆ T)
    (hu : IsMasterFirstSol u T) : IsMasterFirstSol u S := by
  obtain ⟨u', u'', hu'⟩ := hu
  exact ⟨u', u'', fun y hy ↦ hu' y (hST hy)⟩

private theorem isMasterSecondSol_mono {v : ℝ → ℝ} {S T : Set ℝ} (hST : S ⊆ T)
    (hv : IsMasterSecondSol v T) : IsMasterSecondSol v S := by
  obtain ⟨v', v'', hv'⟩ := hv
  exact ⟨v', v'', fun y hy ↦ hv' y (hST hy)⟩

/-! ### Section IIa: Ansatz Connections to Master ODE I (`Eqs. (4)–(13)`) -/

/-- Forward connection for Case I (`Eqs. (4)–(6)`): if `ϕ` solves static sine-Gordon
`ϕ_{xx} = sin(ϕ)`, then `u(x) = cos(ϕ(x)/2)` solves master ODE I (`Eq. (3)`). -/
theorem isMasterFirstSol_cos_half {ϕ : ℝ → ℝ} {S : Set ℝ}
    (hϕ : IsStaticSineGordonSol ϕ S) :
    IsMasterFirstSol (fun x ↦ Real.cos (ϕ x / 2)) S := by
  obtain ⟨ϕ', hϕ'⟩ := hϕ
  refine ⟨fun x ↦ -Real.sin (ϕ x / 2) * (ϕ' x / 2),
    fun x ↦ -Real.cos (ϕ x / 2) * (ϕ' x / 2) ^ 2 -
      Real.sin (ϕ x / 2) * (Real.sin (ϕ x) / 2), fun x hx ↦ ?_⟩
  obtain ⟨hd1, hd2⟩ := hϕ' x hx
  refine ⟨hasDerivAt_cos_half hd1, ?_, ?_⟩
  · convert (hasDerivAt_sin_half hd1).neg.mul (hd2.div_const 2) using 1
    simp only [Pi.neg_apply]
    ring
  · dsimp only
    have hsin : Real.sin (ϕ x) = 2 * Real.sin (ϕ x / 2) * Real.cos (ϕ x / 2) := by
      simpa [two_mul] using Real.sin_two_mul (ϕ x / 2)
    have hpyth : Real.sin (ϕ x / 2) ^ 2 + Real.cos (ϕ x / 2) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq (ϕ x / 2)
    rw [hsin]
    simp only [div_eq_mul_inv] at hpyth ⊢
    linear_combination
      ((1 / 4 : ℝ) * Real.cos (ϕ x * 2⁻¹) * ϕ' x ^ 2 -
        Real.cos (ϕ x * 2⁻¹) * (1 - Real.cos (ϕ x * 2⁻¹) ^ 2)) * hpyth

/-- Inverse connection for Case I (`Eq. (11)`): if `u` solves master ODE I (`Eq. (3)`) and
`|u(x)| < 1` on `S`, then `ϕ(x) = 2 arccos(u(x))` solves static sine-Gordon (`Eq. (4)`). -/
theorem isStaticSineGordonSol_two_arccos {u : ℝ → ℝ} {S : Set ℝ}
    (hu : IsMasterFirstSol u S) (hbound : ∀ x ∈ S, |u x| < 1) :
    IsStaticSineGordonSol (fun x ↦ 2 * Real.arccos (u x)) S := by
  obtain ⟨u', u'', hu'⟩ := hu
  refine ⟨fun x ↦ 2 * (-(1 / √(1 - u x ^ 2)) * u' x), fun x hx ↦ ?_⟩
  obtain ⟨hd1, hd2, hode⟩ := hu' x hx
  have hbx : |u x| < 1 := hbound x hx
  obtain ⟨h1, h2⟩ := hasSecondDerivAt_two_arccos hd1 hd2 hbx
  have hpos : 0 < 1 - u x ^ 2 := by nlinarith [abs_lt.mp hbx]
  have hsq_ne : √(1 - u x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  refine ⟨h1, ?_⟩
  dsimp only
  convert h2 using 1
  have hsin : Real.sin (2 * Real.arccos (u x)) = 2 * √(1 - u x ^ 2) * u x := by
    rw [Real.sin_two_mul, Real.sin_arccos, Real.cos_arccos (abs_lt.mp hbx).1.le
      (abs_lt.mp hbx).2.le]
  rw [hsin]
  field_simp [hpos.ne', hsq_ne]
  rw [Real.sq_sqrt hpos.le]
  linear_combination hode

/-- Forward connection for Case II (`Eqs. (7)–(8)`): if `ϕ` solves static sinh-Gordon
`ϕ_{xx} = sinh(ϕ)`, then `u(x) = cosh(ϕ(x)/2)` solves master ODE I (`Eq. (3)`). -/
theorem isMasterFirstSol_cosh_half {ϕ : ℝ → ℝ} {S : Set ℝ}
    (hϕ : IsStaticSinhGordonSol ϕ S) :
    IsMasterFirstSol (fun x ↦ Real.cosh (ϕ x / 2)) S := by
  obtain ⟨ϕ', hϕ'⟩ := hϕ
  refine ⟨fun x ↦ Real.sinh (ϕ x / 2) * (ϕ' x / 2),
    fun x ↦ Real.cosh (ϕ x / 2) * (ϕ' x / 2) ^ 2 +
      Real.sinh (ϕ x / 2) * (Real.sinh (ϕ x) / 2), fun x hx ↦ ?_⟩
  obtain ⟨hd1, hd2⟩ := hϕ' x hx
  refine ⟨hasDerivAt_cosh_half hd1, ?_, ?_⟩
  · convert (hasDerivAt_sinh_half hd1).mul (hd2.div_const 2) using 1
    ring
  · dsimp only
    have hsinh : Real.sinh (ϕ x) = 2 * Real.sinh (ϕ x / 2) * Real.cosh (ϕ x / 2) := by
      simpa [two_mul] using Real.sinh_two_mul (ϕ x / 2)
    have hpyth : Real.cosh (ϕ x / 2) ^ 2 - Real.sinh (ϕ x / 2) ^ 2 = 1 :=
      Real.cosh_sq_sub_sinh_sq (ϕ x / 2)
    rw [hsinh]
    simp only [div_eq_mul_inv] at hpyth ⊢
    linear_combination
      (-(1 / 4 : ℝ) * Real.cosh (ϕ x * 2⁻¹) * ϕ' x ^ 2 -
        Real.cosh (ϕ x * 2⁻¹) * (1 - Real.cosh (ϕ x * 2⁻¹) ^ 2)) * hpyth

/-- Inverse connection for Case II (`Eq. (12)`): if `u` solves master ODE I (`Eq. (3)`) and
`1 < u(x)` on `S`, then `ϕ(x) = 2 arcosh(u(x))` solves static sinh-Gordon (`Eq. (7)`). -/
theorem isStaticSinhGordonSol_two_arcosh {u : ℝ → ℝ} {S : Set ℝ}
    (hu : IsMasterFirstSol u S) (hbound : ∀ x ∈ S, 1 < u x) :
    IsStaticSinhGordonSol (fun x ↦ 2 * Real.arcosh (u x)) S := by
  obtain ⟨u', u'', hu'⟩ := hu
  refine ⟨fun x ↦ 2 * ((√(u x ^ 2 - 1))⁻¹ * u' x), fun x hx ↦ ?_⟩
  obtain ⟨hd1, hd2, hode⟩ := hu' x hx
  have hbx : 1 < u x := hbound x hx
  obtain ⟨h1, h2⟩ := hasSecondDerivAt_two_arcosh hd1 hd2 hbx
  have hpos : 0 < u x ^ 2 - 1 := by nlinarith
  have hsq_ne : √(u x ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  refine ⟨h1, ?_⟩
  dsimp only
  convert h2 using 1
  have hsinh : Real.sinh (2 * Real.arcosh (u x)) = 2 * √(u x ^ 2 - 1) * u x := by
    rw [Real.sinh_two_mul, Real.sinh_arcosh hbx.le, Real.cosh_arcosh hbx.le]
  rw [hsinh]
  field_simp [hpos.ne', hsq_ne]
  rw [Real.sq_sqrt hpos.le]
  linear_combination hode

/-- Forward connection for Case III (`Eqs. (2), (9)–(10)`): if `θ` solves the scaled plane
pendulum equation `θ_{tt} = -sin(θ)`, then `u(t) = sin(θ(t)/2)` solves master ODE I (`Eq. (3)`). -/
theorem isMasterFirstSol_sin_half {θ : ℝ → ℝ} {S : Set ℝ}
    (hθ : IsScaledPlanePendulumSol θ S) :
    IsMasterFirstSol (fun t ↦ Real.sin (θ t / 2)) S := by
  obtain ⟨θ', hθ'⟩ := hθ
  refine ⟨fun t ↦ Real.cos (θ t / 2) * (θ' t / 2),
    fun t ↦ -Real.sin (θ t / 2) * (θ' t / 2) ^ 2 +
      Real.cos (θ t / 2) * (-Real.sin (θ t) / 2), fun t ht ↦ ?_⟩
  obtain ⟨hd1, hd2⟩ := hθ' t ht
  refine ⟨hasDerivAt_sin_half hd1, ?_, ?_⟩
  · convert (hasDerivAt_cos_half hd1).mul (hd2.div_const 2) using 1
    ring
  · dsimp only
    have hsin : Real.sin (θ t) = 2 * Real.sin (θ t / 2) * Real.cos (θ t / 2) := by
      simpa [two_mul] using Real.sin_two_mul (θ t / 2)
    have hpyth : Real.sin (θ t / 2) ^ 2 + Real.cos (θ t / 2) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq (θ t / 2)
    rw [hsin]
    simp only [div_eq_mul_inv] at hpyth ⊢
    linear_combination
      ((1 / 4 : ℝ) * Real.sin (θ t * 2⁻¹) * θ' t ^ 2 -
        Real.sin (θ t * 2⁻¹) * (1 - Real.sin (θ t * 2⁻¹) ^ 2)) * hpyth

/-- Inverse connection for Case III (`Eq. (13)`): if `u` solves master ODE I (`Eq. (3)`) and
`|u(t)| < 1` on `S`, then `θ(t) = 2 arcsin(u(t))` solves the scaled plane pendulum (`Eq. (2)`). -/
theorem isScaledPlanePendulumSol_two_arcsin {u : ℝ → ℝ} {S : Set ℝ}
    (hu : IsMasterFirstSol u S) (hbound : ∀ t ∈ S, |u t| < 1) :
    IsScaledPlanePendulumSol (fun t ↦ 2 * Real.arcsin (u t)) S := by
  obtain ⟨u', u'', hu'⟩ := hu
  refine ⟨fun t ↦ 2 * (1 / √(1 - u t ^ 2) * u' t), fun t ht ↦ ?_⟩
  obtain ⟨hd1, hd2, hode⟩ := hu' t ht
  have hbt : |u t| < 1 := hbound t ht
  obtain ⟨h1, h2⟩ := hasSecondDerivAt_two_arcsin hd1 hd2 hbt
  have hpos : 0 < 1 - u t ^ 2 := by nlinarith [abs_lt.mp hbt]
  have hsq_ne : √(1 - u t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  refine ⟨h1, ?_⟩
  dsimp only
  convert h2 using 1
  have hsin : Real.sin (2 * Real.arcsin (u t)) = 2 * u t * √(1 - u t ^ 2) := by
    rw [Real.sin_two_mul, Real.sin_arcsin (abs_lt.mp hbt).1.le (abs_lt.mp hbt).2.le,
      Real.cos_arcsin]
  rw [hsin]
  field_simp [hpos.ne', hsq_ne]
  rw [Real.sq_sqrt hpos.le]
  linear_combination -hode

/-- Forward connection for Case IV (`Eqs. (2a), (9a)`): if `θ` solves the scaled inverted
pendulum equation `θ_{tt} = sin(θ)`, then `u(t) = cos(θ(t)/2)` solves master ODE I (`Eq. (3)`). -/
theorem isMasterFirstSol_cos_half_inverted {θ : ℝ → ℝ} {S : Set ℝ}
    (hθ : IsScaledInvertedPendulumSol θ S) :
    IsMasterFirstSol (fun t ↦ Real.cos (θ t / 2)) S :=
  isMasterFirstSol_cos_half hθ

/-- Inverse connection for Case IV (`Eq. (11a)`): if `u` solves master ODE I (`Eq. (3)`) and
`|u(t)| < 1` on `S`, then `θ(t) = 2 arccos(u(t))` solves the scaled inverted pendulum
(`Eq. (2a)`). -/
theorem isScaledInvertedPendulumSol_two_arccos {u : ℝ → ℝ} {S : Set ℝ}
    (hu : IsMasterFirstSol u S) (hbound : ∀ t ∈ S, |u t| < 1) :
    IsScaledInvertedPendulumSol (fun t ↦ 2 * Real.arccos (u t)) S :=
  isStaticSineGordonSol_two_arccos hu hbound

/-! ### Section IIa: Five Exact Solutions of Master ODE I (`Eqs. (14)–(18)`) -/

/-- Solution I (`Eq. (14)`): for `0 < n < 1`, `u(y) = sn(y / √n, n)` solves master ODE I
(`Eq. (3)`). -/
theorem isMasterFirstSol_jacSn_div_sqrt {n : ℝ} (hn0 : 0 < n) (hn1 : n < 1) :
    IsMasterFirstSol (fun y ↦ jacSn (y / √n) n) := by
  have hsn : 0 < √n := Real.sqrt_pos.mpr hn0
  have hsn_ne : √n ≠ 0 := hsn.ne'
  refine ⟨fun y ↦ (1 / √n) * (jacCn (y / √n) n * jacDn (y / √n) n),
    fun y ↦ -(1 / n) * jacSn (y / √n) n *
      (jacDn (y / √n) n ^ 2 + n * jacCn (y / √n) n ^ 2), fun y _ ↦ ?_⟩
  set z := y / √n
  have hs := hasDerivAt_comp_div_const (hasDerivAt_jacSn hn0.le hn1 z)
  have hc := hasDerivAt_comp_div_const (hasDerivAt_jacCn hn0.le hn1 z)
  have hd := hasDerivAt_comp_div_const (hasDerivAt_jacDn hn0.le hn1 z)
  refine ⟨hs, ?_, ?_⟩
  · convert (hc.mul hd).const_mul (1 / √n) using 1
    field_simp [hsn_ne, hn0.ne']
    rw [Real.sq_sqrt hn0.le]
    ring
  · dsimp only
    have hpyth1 : jacSn z n ^ 2 + jacCn z n ^ 2 = 1 := jacSn_sq_add_jacCn_sq z n
    have h1u : 1 - jacSn z n ^ 2 = jacCn z n ^ 2 := by linarith
    rw [h1u]
    field_simp [hsn_ne, hn0.ne']
    rw [Real.sq_sqrt hn0.le]
    ring

/-- Static sine-Gordon solution induced by Solution I (`Eqs. (11), (14)`) on `{x | |u(x)| < 1}`. -/
theorem isStaticSineGordonSol_solI {n : ℝ} (hn0 : 0 < n) (hn1 : n < 1) :
    IsStaticSineGordonSol (fun x ↦ 2 * Real.arccos (jacSn (x / √n) n))
      {x | |jacSn (x / √n) n| < 1} :=
  isStaticSineGordonSol_two_arccos
    (isMasterFirstSol_mono (subset_univ _) (isMasterFirstSol_jacSn_div_sqrt hn0 hn1))
    fun _ hx ↦ hx

/-- Scaled plane pendulum solution induced by Solution I (`Eqs. (13)–(14)`) on
`{t | |u(t)| < 1}`. -/
theorem isScaledPlanePendulumSol_solI {n : ℝ} (hn0 : 0 < n) (hn1 : n < 1) :
    IsScaledPlanePendulumSol (fun t ↦ 2 * Real.arcsin (jacSn (t / √n) n))
      {t | |jacSn (t / √n) n| < 1} :=
  isScaledPlanePendulumSol_two_arcsin
    (isMasterFirstSol_mono (subset_univ _) (isMasterFirstSol_jacSn_div_sqrt hn0 hn1))
    fun _ ht ↦ ht

/-- Scaled inverted pendulum solution induced by Solution I (`Eqs. (11a), (14)`) on
`{t | |u(t)| < 1}`. -/
theorem isScaledInvertedPendulumSol_solI {n : ℝ} (hn0 : 0 < n) (hn1 : n < 1) :
    IsScaledInvertedPendulumSol (fun t ↦ 2 * Real.arccos (jacSn (t / √n) n))
      {t | |jacSn (t / √n) n| < 1} :=
  isScaledInvertedPendulumSol_two_arccos
    (isMasterFirstSol_mono (subset_univ _) (isMasterFirstSol_jacSn_div_sqrt hn0 hn1))
    fun _ ht ↦ ht

/-- Solution II (`Eq. (15)`): for `0 < n < 1`, `u(y) = √n sn(y, n)` solves master ODE I
(`Eq. (3)`). -/
theorem isMasterFirstSol_sqrt_mul_jacSn {n : ℝ} (hn0 : 0 < n) (hn1 : n < 1) :
    IsMasterFirstSol (fun y ↦ √n * jacSn y n) := by
  refine ⟨fun y ↦ √n * (jacCn y n * jacDn y n),
    fun y ↦ -√n * jacSn y n * (jacDn y n ^ 2 + n * jacCn y n ^ 2), fun y _ ↦ ?_⟩
  have hs := (hasDerivAt_jacSn hn0.le hn1 y).const_mul (√n)
  have hc := hasDerivAt_jacCn hn0.le hn1 y
  have hd := hasDerivAt_jacDn hn0.le hn1 y
  refine ⟨hs, ?_, ?_⟩
  · convert (hc.mul hd).const_mul (√n) using 1
    ring
  · dsimp only
    have hpyth2 : jacDn y n ^ 2 = 1 - n * jacSn y n ^ 2 := jacDn_sq hn0.le hn1.le y
    have hsq : √n ^ 2 = n := Real.sq_sqrt hn0.le
    have h1u : 1 - (√n * jacSn y n) ^ 2 = jacDn y n ^ 2 := by
      calc 1 - (√n * jacSn y n) ^ 2 = 1 - √n ^ 2 * jacSn y n ^ 2 := by ring
        _ = 1 - n * jacSn y n ^ 2 := by rw [hsq]
        _ = jacDn y n ^ 2 := hpyth2.symm
    rw [h1u]
    calc jacDn y n ^ 2 * (-√n * jacSn y n * (jacDn y n ^ 2 + n * jacCn y n ^ 2)) +
          √n * jacSn y n * (√n * (jacCn y n * jacDn y n)) ^ 2
        = -√n * jacSn y n * jacDn y n ^ 4 +
            (√n ^ 2 - n) * √n * jacSn y n * jacCn y n ^ 2 * jacDn y n ^ 2 := by ring
      _ = -(√n * jacSn y n) * (jacDn y n ^ 2) ^ 2 := by rw [hsq]; ring

/-- Bound `|√n sn(y, n)| < 1` for `0 < n < 1`. -/
theorem abs_sqrt_mul_jacSn_lt_one {n : ℝ} (hn0 : 0 < n) (hn1 : n < 1) (y : ℝ) :
    |√n * jacSn y n| < 1 := by
  have hdn : 0 < jacDn y n := jacDn_pos hn0.le hn1 y
  have hsq : (√n * jacSn y n) ^ 2 < 1 := by
    have hpyth : jacDn y n ^ 2 = 1 - n * jacSn y n ^ 2 := jacDn_sq hn0.le hn1.le y
    have hsn : √n ^ 2 = n := Real.sq_sqrt hn0.le
    nlinarith [sq_pos_of_pos hdn]
  exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩

/-- Global static sine-Gordon solution induced by Solution II (`Eqs. (11), (15)`). -/
theorem isStaticSineGordonSol_solII {n : ℝ} (hn0 : 0 < n) (hn1 : n < 1) :
    IsStaticSineGordonSol (fun x ↦ 2 * Real.arccos (√n * jacSn x n)) :=
  isStaticSineGordonSol_two_arccos (isMasterFirstSol_sqrt_mul_jacSn hn0 hn1)
    fun x _ ↦ abs_sqrt_mul_jacSn_lt_one hn0 hn1 x

/-- Global scaled plane pendulum solution induced by Solution II (`Eqs. (13), (15)`). -/
theorem isScaledPlanePendulumSol_solII {n : ℝ} (hn0 : 0 < n) (hn1 : n < 1) :
    IsScaledPlanePendulumSol (fun t ↦ 2 * Real.arcsin (√n * jacSn t n)) :=
  isScaledPlanePendulumSol_two_arcsin (isMasterFirstSol_sqrt_mul_jacSn hn0 hn1)
    fun t _ ↦ abs_sqrt_mul_jacSn_lt_one hn0 hn1 t

/-- Global scaled inverted pendulum solution induced by Solution II (`Eqs. (11a), (15)`). -/
theorem isScaledInvertedPendulumSol_solII {n : ℝ} (hn0 : 0 < n) (hn1 : n < 1) :
    IsScaledInvertedPendulumSol (fun t ↦ 2 * Real.arccos (√n * jacSn t n)) :=
  isScaledInvertedPendulumSol_two_arccos (isMasterFirstSol_sqrt_mul_jacSn hn0 hn1)
    fun t _ ↦ abs_sqrt_mul_jacSn_lt_one hn0 hn1 t

/-- Solution III (`Eq. (16)`): `u(y) = tanh(y)` solves master ODE I (`Eq. (3)`). -/
theorem isMasterFirstSol_tanh : IsMasterFirstSol Real.tanh := by
  refine ⟨fun y ↦ sechR y ^ 2, fun y ↦ -2 * Real.tanh y * sechR y ^ 2, fun y _ ↦ ?_⟩
  have ht : HasDerivAt Real.tanh (sechR y ^ 2) y := by
    simpa [sechR_apply, one_div, inv_pow] using Real.hasDerivAt_tanh y
  have hs : HasDerivAt sechR (-Real.tanh y * sechR y) y := hasDerivAt_sechR y
  refine ⟨ht, ?_, ?_⟩
  · convert hs.pow 2 using 1
    ring
  · dsimp only
    have hpyth : Real.tanh y ^ 2 + sechR y ^ 2 = 1 := tanh_sq_add_sechR_sq y
    have h1u : 1 - Real.tanh y ^ 2 = sechR y ^ 2 := by linarith
    rw [h1u]
    ring

/-- Degeneration limit `n → 1⁻` from Solution I (`Eq. (14)`) to Solution III (`Eq. (16)`). -/
theorem tendsto_solI_nhdsLT_one (y : ℝ) :
    Tendsto (fun n ↦ jacSn (y / √n) n) (𝓝[<] 1) (𝓝 (Real.tanh y)) := by
  have hdiff : Tendsto (fun n ↦ jacSn (y / √n) n - jacSn y n) (𝓝[<] 1) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using (tendsto_div_sqrt_sub_self_nhdsLT_one y).norm)
    have hlip : LipschitzWith 1 (fun u ↦ jacSn u n) := by
      convert (Real.lipschitzWith_sin).comp (TauCeti.Real.lipschitzWith_jacobiAm (√n)) using 1
      · simp
      · ext u
        rw [jacSn_apply, TauCeti.Real.jacobiSn_def]
        rfl
    simpa [Real.dist_eq] using hlip.dist_le_mul (y / √n) y
  simpa using hdiff.add (tendsto_jacSn_nhdsLT_one y)

/-- Degeneration limit `n → 1⁻` from Solution II (`Eq. (15)`) to Solution III (`Eq. (16)`). -/
theorem tendsto_solII_nhdsLT_one (y : ℝ) :
    Tendsto (fun n ↦ √n * jacSn y n) (𝓝[<] 1) (𝓝 (Real.tanh y)) := by
  have hsqrt : Tendsto Real.sqrt (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    simpa using (Real.continuous_sqrt.tendsto 1).mono_left nhdsWithin_le_nhds
  simpa using hsqrt.mul (tendsto_jacSn_nhdsLT_one y)

/-- Strict bound `|tanh(y)| < 1` for all `y : ℝ`. -/
theorem abs_tanh_lt_one (y : ℝ) : |Real.tanh y| < 1 := by
  have hsech : 0 < sechR y := inv_pos.mpr (Real.cosh_pos y)
  have hsq : Real.tanh y ^ 2 < 1 := by
    nlinarith [tanh_sq_add_sechR_sq y, sq_pos_of_pos hsech]
  exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩

/-- Global static sine-Gordon solution induced by Solution III (`Eqs. (11), (16)`). -/
theorem isStaticSineGordonSol_solIII :
    IsStaticSineGordonSol (fun x ↦ 2 * Real.arccos (Real.tanh x)) :=
  isStaticSineGordonSol_two_arccos isMasterFirstSol_tanh fun x _ ↦ abs_tanh_lt_one x

/-- Global scaled plane pendulum sticking kink solution induced by Solution III
(`Eqs. (13), (16)`). -/
theorem isScaledPlanePendulumSol_solIII :
    IsScaledPlanePendulumSol (fun t ↦ 2 * Real.arcsin (Real.tanh t)) :=
  isScaledPlanePendulumSol_two_arcsin isMasterFirstSol_tanh fun t _ ↦ abs_tanh_lt_one t

/-- Global scaled inverted pendulum solution induced by Solution III (`Eqs. (11a), (16)`). -/
theorem isScaledInvertedPendulumSol_solIII :
    IsScaledInvertedPendulumSol (fun t ↦ 2 * Real.arccos (Real.tanh t)) :=
  isScaledInvertedPendulumSol_two_arccos isMasterFirstSol_tanh fun t _ ↦ abs_tanh_lt_one t

/-- Solution IV (`Eq. (17)`): for `0 < n < 1`, `u(y) = √n cn(y, n) / dn(y, n)` solves master
ODE I (`Eq. (3)`). -/
theorem isMasterFirstSol_sqrt_mul_jacCn_div_jacDn {n : ℝ} (hn0 : 0 < n) (hn1 : n < 1) :
    IsMasterFirstSol (fun y ↦ √n * jacCn y n / jacDn y n) := by
  refine ⟨fun y ↦ -√n * (1 - n) * jacSn y n / jacDn y n ^ 2,
    fun y ↦ -√n * (1 - n) * jacCn y n * (1 + n * jacSn y n ^ 2) / jacDn y n ^ 3,
    fun y _ ↦ ?_⟩
  have hdn_pos : 0 < jacDn y n := jacDn_pos hn0.le hn1 y
  have hdn_ne : jacDn y n ≠ 0 := hdn_pos.ne'
  have hpyth1 : jacSn y n ^ 2 + jacCn y n ^ 2 = 1 := jacSn_sq_add_jacCn_sq y n
  have hpyth2 : jacDn y n ^ 2 = 1 - n * jacSn y n ^ 2 := jacDn_sq hn0.le hn1.le y
  have hdiff : jacDn y n ^ 2 - n * jacCn y n ^ 2 = 1 - n := by
    linear_combination hpyth2 - n * hpyth1
  have hs := hasDerivAt_jacSn hn0.le hn1 y
  have hc := hasDerivAt_jacCn hn0.le hn1 y
  have hd := hasDerivAt_jacDn hn0.le hn1 y
  refine ⟨?_, ?_, ?_⟩
  · have hq := (hc.const_mul (√n)).div hd hdn_ne
    have hnum : √n * (-jacSn y n * jacDn y n) * jacDn y n -
        √n * jacCn y n * (-n * jacSn y n * jacCn y n) = -√n * (1 - n) * jacSn y n := by
      linear_combination -√n * jacSn y n * hdiff
    convert hq using 1
    rw [hnum]
  · have hq := (hs.const_mul (-√n * (1 - n))).div (hd.pow 2) (pow_ne_zero 2 hdn_ne)
    convert hq using 1
    simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp [hdn_ne]
    linear_combination jacCn y n * hpyth2
  · dsimp only
    have h1u : 1 - (√n * jacCn y n / jacDn y n) ^ 2 = (1 - n) / jacDn y n ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt hn0.le, one_sub_div (pow_ne_zero 2 hdn_ne), hdiff]
    rw [h1u]
    field_simp [hdn_ne]
    rw [Real.sq_sqrt hn0.le]
    ring

/-- Bound `|√n cn(y, n) / dn(y, n)| < 1` for `0 < n < 1`. -/
theorem abs_sqrt_mul_jacCn_div_jacDn_lt_one {n : ℝ} (hn0 : 0 < n) (hn1 : n < 1) (y : ℝ) :
    |√n * jacCn y n / jacDn y n| < 1 := by
  have hdn_pos : 0 < jacDn y n := jacDn_pos hn0.le hn1 y
  have hpyth1 : jacSn y n ^ 2 + jacCn y n ^ 2 = 1 := jacSn_sq_add_jacCn_sq y n
  have hpyth2 : jacDn y n ^ 2 = 1 - n * jacSn y n ^ 2 := jacDn_sq hn0.le hn1.le y
  have hsn : √n ^ 2 = n := Real.sq_sqrt hn0.le
  have hsq : (√n * jacCn y n / jacDn y n) ^ 2 < 1 := by
    rw [div_pow, div_lt_one (sq_pos_of_pos hdn_pos)]
    have hdiff : jacDn y n ^ 2 - (√n * jacCn y n) ^ 2 = 1 - n := by
      linear_combination hpyth2 - n * hpyth1 - jacCn y n ^ 2 * hsn
    linarith
  exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩

/-- Global static sine-Gordon solution induced by Solution IV (`Eqs. (11), (17)`). -/
theorem isStaticSineGordonSol_solIV {n : ℝ} (hn0 : 0 < n) (hn1 : n < 1) :
    IsStaticSineGordonSol (fun x ↦ 2 * Real.arccos (√n * jacCn x n / jacDn x n)) :=
  isStaticSineGordonSol_two_arccos (isMasterFirstSol_sqrt_mul_jacCn_div_jacDn hn0 hn1)
    fun x _ ↦ abs_sqrt_mul_jacCn_div_jacDn_lt_one hn0 hn1 x

/-- Global scaled plane pendulum solution induced by Solution IV (`Eqs. (13), (17)`). -/
theorem isScaledPlanePendulumSol_solIV {n : ℝ} (hn0 : 0 < n) (hn1 : n < 1) :
    IsScaledPlanePendulumSol (fun t ↦ 2 * Real.arcsin (√n * jacCn t n / jacDn t n)) :=
  isScaledPlanePendulumSol_two_arcsin (isMasterFirstSol_sqrt_mul_jacCn_div_jacDn hn0 hn1)
    fun t _ ↦ abs_sqrt_mul_jacCn_div_jacDn_lt_one hn0 hn1 t

/-- Global scaled inverted pendulum solution induced by Solution IV (`Eqs. (11a), (17)`). -/
theorem isScaledInvertedPendulumSol_solIV {n : ℝ} (hn0 : 0 < n) (hn1 : n < 1) :
    IsScaledInvertedPendulumSol (fun t ↦ 2 * Real.arccos (√n * jacCn t n / jacDn t n)) :=
  isScaledInvertedPendulumSol_two_arccos (isMasterFirstSol_sqrt_mul_jacCn_div_jacDn hn0 hn1)
    fun t _ ↦ abs_sqrt_mul_jacCn_div_jacDn_lt_one hn0 hn1 t

/-- Solution V (`Eq. (18)`): for any `β : ℂ` with `β ^ 2 = 4`, the complex PT-invariant kink
`u(y) = tanh(β y) + i sech(β y)` solves master ODE I (`Eq. (3)`). -/
theorem isComplexMasterFirstSol_ptKink_of_sq_eq_four {β : ℂ} (hβ : β ^ 2 = 4) :
    IsComplexMasterFirstSol
      (fun y : ℝ ↦ Complex.tanh (β * (y : ℂ)) + Complex.I * sechC (β * (y : ℂ))) := by
  let w : ℂ → ℂ := fun z ↦ Complex.tanh z + Complex.I * sechC z
  have hβ_cases : β = 2 ∨ β = -2 := by
    have hfac : (β - 2) * (β + 2) = 0 := by linear_combination hβ
    rcases mul_eq_zero.mp hfac with h | h
    · left; linear_combination h
    · right; linear_combination h
  have hcosh_ne : ∀ y : ℝ, Complex.cosh (β * (y : ℂ)) ≠ 0 := by
    intro y
    rcases hβ_cases with rfl | rfl
    · have hre : Complex.cosh (2 * (y : ℂ)) = (Real.cosh (2 * y) : ℂ) := by
        simp [Complex.ofReal_cosh]
      rw [hre]
      exact Complex.ofReal_ne_zero.mpr (Real.cosh_pos (2 * y)).ne'
    · have hre : Complex.cosh (-2 * (y : ℂ)) = (Real.cosh (-2 * y) : ℂ) := by
        simp [Complex.ofReal_cosh]
      rw [hre]
      exact Complex.ofReal_ne_zero.mpr (Real.cosh_pos (-2 * y)).ne'
  have hw_riccati : ∀ z : ℂ, Complex.cosh z ≠ 0 →
      HasDerivAt w ((1 - w z ^ 2) / 2) z := by
    intro z hcz
    have hd_cosh : HasDerivAt Complex.cosh (Complex.sinh z) z := Complex.hasDerivAt_cosh z
    have hd_sinh : HasDerivAt Complex.sinh (Complex.cosh z) z := Complex.hasDerivAt_sinh z
    have hd_tanh : HasDerivAt Complex.tanh
        ((Complex.cosh z * Complex.cosh z - Complex.sinh z * Complex.sinh z) /
          Complex.cosh z ^ 2) z := by
      have heq : Complex.tanh = fun s ↦ Complex.sinh s / Complex.cosh s :=
        funext Complex.tanh_eq_sinh_div_cosh
      rw [heq]
      exact hd_sinh.div hd_cosh hcz
    have hd_sech : HasDerivAt sechC (-Complex.sinh z / Complex.cosh z ^ 2) z := by
      have heq : sechC = fun s ↦ (Complex.cosh s)⁻¹ := funext sechC_apply
      rw [heq]
      exact hd_cosh.inv hcz
    convert hd_tanh.add (hd_sech.const_mul Complex.I) using 1
    have hpyth : Complex.cosh z ^ 2 - Complex.sinh z ^ 2 = 1 := Complex.cosh_sq_sub_sinh_sq z
    dsimp only [w]
    rw [Complex.tanh_eq_sinh_div_cosh, sechC_apply]
    field_simp [hcz]
    rw [show Complex.cosh z ^ 2 = 1 + Complex.sinh z ^ 2 by linear_combination hpyth]
    ring_nf
    rw [Complex.I_sq]
    ring
  refine ⟨fun y ↦ β * ((1 - w (β * (y : ℂ)) ^ 2) / 2),
    fun y ↦ -(β ^ 2 / 2) * w (β * (y : ℂ)) * (1 - w (β * (y : ℂ)) ^ 2), fun y _ ↦ ?_⟩
  set z := β * (y : ℂ)
  have hz : HasDerivAt (fun s : ℝ ↦ β * (s : ℂ)) β y := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul β
  have h1 : HasDerivAt (fun s : ℝ ↦ w (β * (s : ℂ)))
      (β * ((1 - w z ^ 2) / 2)) y := by
    convert (hw_riccati z (hcosh_ne y)).comp y hz using 1
    · rfl
    · ring
  have h2 : HasDerivAt (fun s : ℝ ↦ β * ((1 - w (β * (s : ℂ)) ^ 2) / 2))
      (-(β ^ 2 / 2) * w z * (1 - w z ^ 2)) y := by
    have hp : HasDerivAt (fun s : ℝ ↦ (1 - w (β * (s : ℂ)) ^ 2) / 2)
        ((-(2 * w z * (β * ((1 - w z ^ 2) / 2)))) / 2) y := by
      convert ((h1.pow 2).const_sub (1 : ℂ)).div_const 2 using 1
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      rfl
    convert hp.const_mul β using 1
    ring
  refine ⟨h1, h2, ?_⟩
  dsimp only [w, z]
  linear_combination
    (-(1 / 4 : ℂ) * (Complex.tanh (β * (y : ℂ)) + Complex.I * sechC (β * (y : ℂ))) *
      (1 - (Complex.tanh (β * (y : ℂ)) + Complex.I * sechC (β * (y : ℂ))) ^ 2) ^ 2) * hβ

/-- Solution V (`Eq. (18)`): the complex PT-invariant kink `u(y) = tanh(2y) + i sech(2y)` solves
master ODE I (`Eq. (3)`). -/
theorem isComplexMasterFirstSol_ptKink :
    IsComplexMasterFirstSol
      (fun y : ℝ ↦ Complex.tanh (2 * (y : ℂ)) + Complex.I * sechC (2 * (y : ℂ))) :=
  isComplexMasterFirstSol_ptKink_of_sq_eq_four (by norm_num)

/-- PT-symmetry (`(x, i) ↦ (-x, -i)`) of Solution V (`Eq. (18)`): it has PT-eigenvalue `-1`. -/
theorem ptKink_pt_symmetry (β y : ℝ) :
    star (Complex.tanh ((β : ℂ) * ((-y : ℝ) : ℂ)) +
      Complex.I * sechC ((β : ℂ) * ((-y : ℝ) : ℂ))) =
    -(Complex.tanh ((β : ℂ) * (y : ℂ)) + Complex.I * sechC ((β : ℂ) * (y : ℂ))) := by
  have harg : (β : ℂ) * ((-y : ℝ) : ℂ) = ((-(β * y) : ℝ) : ℂ) := by push_cast; ring
  have harg2 : (β : ℂ) * (y : ℂ) = ((β * y : ℝ) : ℂ) := by push_cast; ring
  rw [harg, harg2, ← Complex.ofReal_tanh, sechC_apply, ← Complex.ofReal_cosh, ← Complex.ofReal_inv]
  simp only [star_add, star_mul, Complex.star_def, Complex.conj_ofReal,
    Complex.conj_I, Real.tanh_neg, Real.cosh_neg]
  rw [sechC_apply, ← Complex.ofReal_cosh]
  push_cast
  ring

/-! ### Section IIb: Ansatz Connections to Master ODE II (`Eqs. (22)–(29)`) -/

/-- Forward connection for Section IIb Case I (`Eqs. (21)–(23)`): if `θ` solves the scaled
hyperbolic plane pendulum `θ_{tt} = -sinh(θ)`, then `v(t) = cosh(θ(t)/2)` solves master ODE II
(`Eq. (19)`). -/
theorem isMasterSecondSol_cosh_half {θ : ℝ → ℝ} {S : Set ℝ}
    (hθ : IsScaledHyperbolicPendulumSol θ S) :
    IsMasterSecondSol (fun t ↦ Real.cosh (θ t / 2)) S := by
  obtain ⟨θ', hθ'⟩ := hθ
  refine ⟨fun t ↦ Real.sinh (θ t / 2) * (θ' t / 2),
    fun t ↦ Real.cosh (θ t / 2) * (θ' t / 2) ^ 2 +
      Real.sinh (θ t / 2) * (-Real.sinh (θ t) / 2), fun t ht ↦ ?_⟩
  obtain ⟨hd1, hd2⟩ := hθ' t ht
  refine ⟨hasDerivAt_cosh_half hd1, ?_, ?_⟩
  · convert (hasDerivAt_sinh_half hd1).mul (hd2.div_const 2) using 1
    ring
  · dsimp only
    have hsinh : Real.sinh (θ t) = 2 * Real.sinh (θ t / 2) * Real.cosh (θ t / 2) := by
      simpa [two_mul] using Real.sinh_two_mul (θ t / 2)
    have hpyth : Real.cosh (θ t / 2) ^ 2 - Real.sinh (θ t / 2) ^ 2 = 1 :=
      Real.cosh_sq_sub_sinh_sq (θ t / 2)
    rw [hsinh]
    simp only [div_eq_mul_inv] at hpyth ⊢
    linear_combination
      (-(1 / 4 : ℝ) * Real.cosh (θ t * 2⁻¹) * θ' t ^ 2 +
        Real.cosh (θ t * 2⁻¹) * (1 - Real.cosh (θ t * 2⁻¹) ^ 2)) * hpyth

/-- Inverse connection for Section IIb Case I (`Eq. (28)`): if `v` solves master ODE II
(`Eq. (19)`) and `1 < v(t)` on `S`, then `θ(t) = 2 arcosh(v(t))` solves the scaled hyperbolic
pendulum (`Eq. (21)`). -/
theorem isScaledHyperbolicPendulumSol_two_arcosh {v : ℝ → ℝ} {S : Set ℝ}
    (hv : IsMasterSecondSol v S) (hbound : ∀ t ∈ S, 1 < v t) :
    IsScaledHyperbolicPendulumSol (fun t ↦ 2 * Real.arcosh (v t)) S := by
  obtain ⟨v', v'', hv'⟩ := hv
  refine ⟨fun t ↦ 2 * ((√(v t ^ 2 - 1))⁻¹ * v' t), fun t ht ↦ ?_⟩
  obtain ⟨hd1, hd2, hode⟩ := hv' t ht
  have hbt : 1 < v t := hbound t ht
  obtain ⟨h1, h2⟩ := hasSecondDerivAt_two_arcosh hd1 hd2 hbt
  have hpos : 0 < v t ^ 2 - 1 := by nlinarith
  have hsq_ne : √(v t ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  refine ⟨h1, ?_⟩
  dsimp only
  convert h2 using 1
  have hsinh : Real.sinh (2 * Real.arcosh (v t)) = 2 * √(v t ^ 2 - 1) * v t := by
    rw [Real.sinh_two_mul, Real.sinh_arcosh hbt.le, Real.cosh_arcosh hbt.le]
  rw [hsinh]
  field_simp [hpos.ne', hsq_ne]
  rw [Real.sq_sqrt hpos.le]
  linear_combination hode

/-- Forward connection for Section IIb Case II (`Eqs. (4), (24)–(25)`): if `ϕ` solves static
sine-Gordon `ϕ_{xx} = sin(ϕ)`, then `v(x) = sin(ϕ(x)/2)` solves master ODE II (`Eq. (19)`). -/
theorem isMasterSecondSol_sin_half {ϕ : ℝ → ℝ} {S : Set ℝ}
    (hϕ : IsStaticSineGordonSol ϕ S) :
    IsMasterSecondSol (fun x ↦ Real.sin (ϕ x / 2)) S := by
  obtain ⟨ϕ', hϕ'⟩ := hϕ
  refine ⟨fun x ↦ Real.cos (ϕ x / 2) * (ϕ' x / 2),
    fun x ↦ -Real.sin (ϕ x / 2) * (ϕ' x / 2) ^ 2 +
      Real.cos (ϕ x / 2) * (Real.sin (ϕ x) / 2), fun x hx ↦ ?_⟩
  obtain ⟨hd1, hd2⟩ := hϕ' x hx
  refine ⟨hasDerivAt_sin_half hd1, ?_, ?_⟩
  · convert (hasDerivAt_cos_half hd1).mul (hd2.div_const 2) using 1
    ring
  · dsimp only
    have hsin : Real.sin (ϕ x) = 2 * Real.sin (ϕ x / 2) * Real.cos (ϕ x / 2) := by
      simpa [two_mul] using Real.sin_two_mul (ϕ x / 2)
    have hpyth : Real.sin (ϕ x / 2) ^ 2 + Real.cos (ϕ x / 2) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq (ϕ x / 2)
    rw [hsin]
    simp only [div_eq_mul_inv] at hpyth ⊢
    linear_combination
      ((1 / 4 : ℝ) * Real.sin (ϕ x * 2⁻¹) * ϕ' x ^ 2 +
        Real.sin (ϕ x * 2⁻¹) * (1 - Real.sin (ϕ x * 2⁻¹) ^ 2)) * hpyth

/-- Inverse connection for Section IIb Case II (`Eq. (27)`): if `v` solves master ODE II
(`Eq. (19)`) and `|v(x)| < 1` on `S`, then `ϕ(x) = 2 arcsin(v(x))` solves static sine-Gordon
(`Eq. (4)`). -/
theorem isStaticSineGordonSol_two_arcsin {v : ℝ → ℝ} {S : Set ℝ}
    (hv : IsMasterSecondSol v S) (hbound : ∀ x ∈ S, |v x| < 1) :
    IsStaticSineGordonSol (fun x ↦ 2 * Real.arcsin (v x)) S := by
  obtain ⟨v', v'', hv'⟩ := hv
  refine ⟨fun x ↦ 2 * (1 / √(1 - v x ^ 2) * v' x), fun x hx ↦ ?_⟩
  obtain ⟨hd1, hd2, hode⟩ := hv' x hx
  have hbx : |v x| < 1 := hbound x hx
  obtain ⟨h1, h2⟩ := hasSecondDerivAt_two_arcsin hd1 hd2 hbx
  have hpos : 0 < 1 - v x ^ 2 := by nlinarith [abs_lt.mp hbx]
  have hsq_ne : √(1 - v x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  refine ⟨h1, ?_⟩
  dsimp only
  convert h2 using 1
  have hsin : Real.sin (2 * Real.arcsin (v x)) = 2 * v x * √(1 - v x ^ 2) := by
    rw [Real.sin_two_mul, Real.sin_arcsin (abs_lt.mp hbx).1.le (abs_lt.mp hbx).2.le,
      Real.cos_arcsin]
  rw [hsin]
  field_simp [hpos.ne', hsq_ne]
  rw [Real.sq_sqrt hpos.le]
  linear_combination -hode

/-- Forward connection for Section IIb Case III (`Eqs. (2a), (24a)`): if `θ` solves the scaled
inverted pendulum `θ_{tt} = sin(θ)`, then `v(t) = sin(θ(t)/2)` solves master ODE II (`Eq. (19)`). -/
theorem isMasterSecondSol_sin_half_inverted {θ : ℝ → ℝ} {S : Set ℝ}
    (hθ : IsScaledInvertedPendulumSol θ S) :
    IsMasterSecondSol (fun t ↦ Real.sin (θ t / 2)) S :=
  isMasterSecondSol_sin_half hθ

/-- Inverse connection for Section IIb Case III (`Eq. (27b)`): if `v` solves master ODE II
(`Eq. (19)`) and `|v(t)| < 1` on `S`, then `θ(t) = 2 arcsin(v(t))` solves the scaled inverted
pendulum (`Eq. (2a)`). -/
theorem isScaledInvertedPendulumSol_two_arcsin {v : ℝ → ℝ} {S : Set ℝ}
    (hv : IsMasterSecondSol v S) (hbound : ∀ t ∈ S, |v t| < 1) :
    IsScaledInvertedPendulumSol (fun t ↦ 2 * Real.arcsin (v t)) S :=
  isStaticSineGordonSol_two_arcsin hv hbound

/-- Forward connection for Section IIb Case IV (`Eqs. (2), (26)`): if `θ` solves the scaled plane
pendulum `θ_{tt} = -sin(θ)`, then `v(t) = cos(θ(t)/2)` solves master ODE II (`Eq. (19)`). -/
theorem isMasterSecondSol_cos_half {θ : ℝ → ℝ} {S : Set ℝ}
    (hθ : IsScaledPlanePendulumSol θ S) :
    IsMasterSecondSol (fun t ↦ Real.cos (θ t / 2)) S := by
  obtain ⟨θ', hθ'⟩ := hθ
  refine ⟨fun t ↦ -Real.sin (θ t / 2) * (θ' t / 2),
    fun t ↦ -Real.cos (θ t / 2) * (θ' t / 2) ^ 2 -
      Real.sin (θ t / 2) * (-Real.sin (θ t) / 2), fun t ht ↦ ?_⟩
  obtain ⟨hd1, hd2⟩ := hθ' t ht
  refine ⟨hasDerivAt_cos_half hd1, ?_, ?_⟩
  · convert (hasDerivAt_sin_half hd1).neg.mul (hd2.div_const 2) using 1
    simp only [Pi.neg_apply]
    ring
  · dsimp only
    have hsin : Real.sin (θ t) = 2 * Real.sin (θ t / 2) * Real.cos (θ t / 2) := by
      simpa [two_mul] using Real.sin_two_mul (θ t / 2)
    have hpyth : Real.sin (θ t / 2) ^ 2 + Real.cos (θ t / 2) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq (θ t / 2)
    rw [hsin]
    simp only [div_eq_mul_inv] at hpyth ⊢
    linear_combination
      ((1 / 4 : ℝ) * Real.cos (θ t * 2⁻¹) * θ' t ^ 2 +
        Real.cos (θ t * 2⁻¹) * (1 - Real.cos (θ t * 2⁻¹) ^ 2)) * hpyth

/-- Inverse connection for Section IIb Case IV (`Eq. (29)`): if `v` solves master ODE II
(`Eq. (19)`) and `|v(t)| < 1` on `S`, then `θ(t) = 2 arccos(v(t))` solves the scaled plane
pendulum (`Eq. (2)`). -/
theorem isScaledPlanePendulumSol_two_arccos {v : ℝ → ℝ} {S : Set ℝ}
    (hv : IsMasterSecondSol v S) (hbound : ∀ t ∈ S, |v t| < 1) :
    IsScaledPlanePendulumSol (fun t ↦ 2 * Real.arccos (v t)) S := by
  obtain ⟨v', v'', hv'⟩ := hv
  refine ⟨fun t ↦ 2 * (-(1 / √(1 - v t ^ 2)) * v' t), fun t ht ↦ ?_⟩
  obtain ⟨hd1, hd2, hode⟩ := hv' t ht
  have hbt : |v t| < 1 := hbound t ht
  obtain ⟨h1, h2⟩ := hasSecondDerivAt_two_arccos hd1 hd2 hbt
  have hpos : 0 < 1 - v t ^ 2 := by nlinarith [abs_lt.mp hbt]
  have hsq_ne : √(1 - v t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  refine ⟨h1, ?_⟩
  dsimp only
  convert h2 using 1
  have hsin : Real.sin (2 * Real.arccos (v t)) = 2 * √(1 - v t ^ 2) * v t := by
    rw [Real.sin_two_mul, Real.sin_arccos, Real.cos_arccos (abs_lt.mp hbt).1.le
      (abs_lt.mp hbt).2.le]
  rw [hsin]
  field_simp [hpos.ne', hsq_ne]
  rw [Real.sq_sqrt hpos.le]
  linear_combination hode

/-! ### Section IIb: Four Exact Solutions of Master ODE II (`Eqs. (30)–(31), (27a)`) -/

/-- Solution I of master ODE II (`Eq. (30)`): for `0 < n < 1`, `v(y) = cn(y / √n, n)` solves
master ODE II (`Eq. (19)`). -/
theorem isMasterSecondSol_jacCn_div_sqrt {n : ℝ} (hn0 : 0 < n) (hn1 : n < 1) :
    IsMasterSecondSol (fun y ↦ jacCn (y / √n) n) := by
  have hsn : 0 < √n := Real.sqrt_pos.mpr hn0
  have hsn_ne : √n ≠ 0 := hsn.ne'
  refine ⟨fun y ↦ -(1 / √n) * (jacSn (y / √n) n * jacDn (y / √n) n),
    fun y ↦ -(1 / n) * jacCn (y / √n) n *
      (jacDn (y / √n) n ^ 2 - n * jacSn (y / √n) n ^ 2), fun y _ ↦ ?_⟩
  set z := y / √n
  have hs := hasDerivAt_comp_div_const (hasDerivAt_jacSn hn0.le hn1 z)
  have hc : HasDerivAt (fun x ↦ jacCn (x / √n) n)
      (-(1 / √n) * (jacSn z n * jacDn z n)) y := by
    convert hasDerivAt_comp_div_const (hasDerivAt_jacCn hn0.le hn1 z) using 1
    ring
  have hd := hasDerivAt_comp_div_const (hasDerivAt_jacDn hn0.le hn1 z)
  refine ⟨hc, ?_, ?_⟩
  · convert (hs.mul hd).const_mul (-(1 / √n)) using 1
    field_simp [hsn_ne, hn0.ne']
    rw [Real.sq_sqrt hn0.le]
    ring
  · dsimp only
    have hpyth1 : jacSn z n ^ 2 + jacCn z n ^ 2 = 1 := jacSn_sq_add_jacCn_sq z n
    have h1v : 1 - jacCn z n ^ 2 = jacSn z n ^ 2 := by linarith
    rw [h1v]
    field_simp [hsn_ne, hn0.ne']
    rw [Real.sq_sqrt hn0.le]
    ring

/-- Solution II of master ODE II (`Eq. (30a)`): for `0 < n < 1`, `v(y) = dn(y, n)` solves
master ODE II (`Eq. (19)`). -/
theorem isMasterSecondSol_jacDn {n : ℝ} (hn0 : 0 < n) (hn1 : n < 1) :
    IsMasterSecondSol (fun y ↦ jacDn y n) := by
  refine ⟨fun y ↦ -n * (jacSn y n * jacCn y n),
    fun y ↦ -n * jacDn y n * (jacCn y n ^ 2 - jacSn y n ^ 2), fun y _ ↦ ?_⟩
  have hs := hasDerivAt_jacSn hn0.le hn1 y
  have hc := hasDerivAt_jacCn hn0.le hn1 y
  have hd : HasDerivAt (fun x ↦ jacDn x n) (-n * (jacSn y n * jacCn y n)) y := by
    convert hasDerivAt_jacDn hn0.le hn1 y using 1
    ring
  refine ⟨hd, ?_, ?_⟩
  · convert (hs.mul hc).const_mul (-n) using 1
    ring
  · dsimp only
    have hpyth2 : jacDn y n ^ 2 = 1 - n * jacSn y n ^ 2 := jacDn_sq hn0.le hn1.le y
    have h1v : 1 - jacDn y n ^ 2 = n * jacSn y n ^ 2 := by linarith
    rw [h1v]
    ring

/-- Solution III of master ODE II (`Eq. (31)`): `v(y) = sech(y)` solves master ODE II
(`Eq. (19)`). -/
theorem isMasterSecondSol_sechR : IsMasterSecondSol sechR := by
  refine ⟨fun y ↦ -Real.tanh y * sechR y,
    fun y ↦ sechR y * (Real.tanh y ^ 2 - sechR y ^ 2), fun y _ ↦ ?_⟩
  have ht : HasDerivAt Real.tanh (sechR y ^ 2) y := by
    simpa [sechR_apply, one_div, inv_pow] using Real.hasDerivAt_tanh y
  have hs : HasDerivAt sechR (-Real.tanh y * sechR y) y := hasDerivAt_sechR y
  refine ⟨hs, ?_, ?_⟩
  · convert ht.neg.mul hs using 1
    simp only [Pi.neg_apply]
    ring
  · dsimp only
    have hpyth : Real.tanh y ^ 2 + sechR y ^ 2 = 1 := tanh_sq_add_sechR_sq y
    have h1v : 1 - sechR y ^ 2 = Real.tanh y ^ 2 := by linarith
    rw [h1v]
    ring

/-- Degeneration limit `n → 1⁻` from Section IIb Solution I (`Eq. (30)`) to Solution III
(`Eq. (31)`). -/
theorem tendsto_secondSolI_nhdsLT_one (y : ℝ) :
    Tendsto (fun n ↦ jacCn (y / √n) n) (𝓝[<] 1) (𝓝 (sechR y)) := by
  have hdiff : Tendsto (fun n ↦ jacCn (y / √n) n - jacCn y n) (𝓝[<] 1) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using (tendsto_div_sqrt_sub_self_nhdsLT_one y).norm)
    have hlip : LipschitzWith 1 (fun u ↦ jacCn u n) := by
      convert (Real.lipschitzWith_cos).comp (TauCeti.Real.lipschitzWith_jacobiAm (√n)) using 1
      · simp
      · ext u
        rw [jacCn_apply, TauCeti.Real.jacobiCn_def]
        rfl
    simpa [Real.dist_eq] using hlip.dist_le_mul (y / √n) y
  simpa using hdiff.add (tendsto_jacCn_nhdsLT_one y)

/-- Degeneration limit `n → 1⁻` from Section IIb Solution II (`Eq. (30a)`) to Solution III
(`Eq. (31)`). -/
theorem tendsto_secondSolII_nhdsLT_one (y : ℝ) :
    Tendsto (fun n ↦ jacDn y n) (𝓝[<] 1) (𝓝 (sechR y)) :=
  tendsto_jacDn_nhdsLT_one y

/-- Solution IV of master ODE II (`Eq. (27a)`): for `0 < n < 1`,
`v(y) = √(1 - n) / dn(y, n)` solves master ODE II (`Eq. (19)`). -/
theorem isMasterSecondSol_sqrt_one_sub_div_jacDn {n : ℝ} (hn0 : 0 < n) (hn1 : n < 1) :
    IsMasterSecondSol (fun y ↦ √(1 - n) / jacDn y n) := by
  refine ⟨fun y ↦ n * √(1 - n) * (jacSn y n * jacCn y n) / jacDn y n ^ 2,
    fun y ↦ n * √(1 - n) *
      (jacDn y n ^ 2 * (jacCn y n ^ 2 - jacSn y n ^ 2) +
        2 * n * jacSn y n ^ 2 * jacCn y n ^ 2) / jacDn y n ^ 3, fun y _ ↦ ?_⟩
  have hdn_pos : 0 < jacDn y n := jacDn_pos hn0.le hn1 y
  have hdn_ne : jacDn y n ≠ 0 := hdn_pos.ne'
  have hpyth1 : jacSn y n ^ 2 + jacCn y n ^ 2 = 1 := jacSn_sq_add_jacCn_sq y n
  have hpyth2 : jacDn y n ^ 2 = 1 - n * jacSn y n ^ 2 := jacDn_sq hn0.le hn1.le y
  have hs := hasDerivAt_jacSn hn0.le hn1 y
  have hc := hasDerivAt_jacCn hn0.le hn1 y
  have hd := hasDerivAt_jacDn hn0.le hn1 y
  refine ⟨?_, ?_, ?_⟩
  · have hq := (hasDerivAt_const y (√(1 - n))).div hd hdn_ne
    convert hq using 1
    field_simp [hdn_ne]
    ring
  · have hq := ((hs.mul hc).const_mul (n * √(1 - n))).div (hd.pow 2) (pow_ne_zero 2 hdn_ne)
    convert hq using 1
    dsimp only [Pi.mul_apply, Pi.pow_apply]
    field_simp [hdn_ne]
    ring
  · dsimp only
    have hnum : jacDn y n ^ 2 - (1 - n) = n * jacCn y n ^ 2 := by
      linear_combination hpyth2 - n * hpyth1
    have h1v : 1 - (√(1 - n) / jacDn y n) ^ 2 = n * jacCn y n ^ 2 / jacDn y n ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by linarith : 0 ≤ 1 - n), one_sub_div (pow_ne_zero 2 hdn_ne), hnum]
    rw [h1v]
    field_simp [hdn_ne]
    rw [Real.sq_sqrt (by linarith : 0 ≤ 1 - n)]
    linear_combination
      (jacCn y n ^ 2 * (jacCn y n ^ 2 - jacSn y n ^ 2)) * hpyth2 +
      (n * jacCn y n ^ 2 * jacSn y n ^ 2) * hpyth1

/-- Static sine-Gordon solution induced by Section IIb Solution I (`Eqs. (27), (30)`) on
`{x | |cn(x / √n, n)| < 1}`. -/
theorem isStaticSineGordonSol_secondSolI {n : ℝ} (hn0 : 0 < n) (hn1 : n < 1) :
    IsStaticSineGordonSol (fun x ↦ 2 * Real.arcsin (jacCn (x / √n) n))
      {x | |jacCn (x / √n) n| < 1} :=
  isStaticSineGordonSol_two_arcsin
    (isMasterSecondSol_mono (subset_univ _) (isMasterSecondSol_jacCn_div_sqrt hn0 hn1))
    fun _ hx ↦ hx

/-- Scaled plane pendulum solution induced by Section IIb Solution I (`Eqs. (29)–(30)`) on
`{t | |cn(t / √n, n)| < 1}`. -/
theorem isScaledPlanePendulumSol_secondSolI {n : ℝ} (hn0 : 0 < n) (hn1 : n < 1) :
    IsScaledPlanePendulumSol (fun t ↦ 2 * Real.arccos (jacCn (t / √n) n))
      {t | |jacCn (t / √n) n| < 1} :=
  isScaledPlanePendulumSol_two_arccos
    (isMasterSecondSol_mono (subset_univ _) (isMasterSecondSol_jacCn_div_sqrt hn0 hn1))
    fun _ ht ↦ ht

/-- Static sine-Gordon solution induced by Section IIb Solution II (`Eqs. (27), (30a)`) on
`{x | |dn(x, n)| < 1}`. -/
theorem isStaticSineGordonSol_secondSolII {n : ℝ} (hn0 : 0 < n) (hn1 : n < 1) :
    IsStaticSineGordonSol (fun x ↦ 2 * Real.arcsin (jacDn x n)) {x | |jacDn x n| < 1} :=
  isStaticSineGordonSol_two_arcsin
    (isMasterSecondSol_mono (subset_univ _) (isMasterSecondSol_jacDn hn0 hn1))
    fun _ hx ↦ hx

/-- Scaled plane pendulum solution induced by Section IIb Solution II (`Eqs. (29), (30a)`) on
`{t | |dn(t, n)| < 1}`. -/
theorem isScaledPlanePendulumSol_secondSolII {n : ℝ} (hn0 : 0 < n) (hn1 : n < 1) :
    IsScaledPlanePendulumSol (fun t ↦ 2 * Real.arccos (jacDn t n)) {t | |jacDn t n| < 1} :=
  isScaledPlanePendulumSol_two_arccos
    (isMasterSecondSol_mono (subset_univ _) (isMasterSecondSol_jacDn hn0 hn1))
    fun _ ht ↦ ht

/-- Static sine-Gordon solution induced by Section IIb Solution III (`Eqs. (27), (31)`) on
`{x | |sech(x)| < 1}`. -/
theorem isStaticSineGordonSol_secondSolIII :
    IsStaticSineGordonSol (fun x ↦ 2 * Real.arcsin (sechR x)) {x | |sechR x| < 1} :=
  isStaticSineGordonSol_two_arcsin
    (isMasterSecondSol_mono (subset_univ _) isMasterSecondSol_sechR) fun _ hx ↦ hx

/-- Scaled plane pendulum solution induced by Section IIb Solution III (`Eqs. (29), (31)`) on
`{t | |sech(t)| < 1}`. -/
theorem isScaledPlanePendulumSol_secondSolIII :
    IsScaledPlanePendulumSol (fun t ↦ 2 * Real.arccos (sechR t)) {t | |sechR t| < 1} :=
  isScaledPlanePendulumSol_two_arccos
    (isMasterSecondSol_mono (subset_univ _) isMasterSecondSol_sechR) fun _ ht ↦ ht

/-- Static sine-Gordon solution induced by Section IIb Solution IV (`Eqs. (27), (27a)`) on
`{x | |√(1 - n) / dn(x, n)| < 1}`. -/
theorem isStaticSineGordonSol_secondSolIV {n : ℝ} (hn0 : 0 < n) (hn1 : n < 1) :
    IsStaticSineGordonSol (fun x ↦ 2 * Real.arcsin (√(1 - n) / jacDn x n))
      {x | |√(1 - n) / jacDn x n| < 1} :=
  isStaticSineGordonSol_two_arcsin
    (isMasterSecondSol_mono (subset_univ _) (isMasterSecondSol_sqrt_one_sub_div_jacDn hn0 hn1))
    fun _ hx ↦ hx

/-- Scaled plane pendulum solution induced by Section IIb Solution IV (`Eqs. (29), (27a)`) on
`{t | |√(1 - n) / dn(t, n)| < 1}`. -/
theorem isScaledPlanePendulumSol_secondSolIV {n : ℝ} (hn0 : 0 < n) (hn1 : n < 1) :
    IsScaledPlanePendulumSol (fun t ↦ 2 * Real.arccos (√(1 - n) / jacDn t n))
      {t | |√(1 - n) / jacDn t n| < 1} :=
  isScaledPlanePendulumSol_two_arccos
    (isMasterSecondSol_mono (subset_univ _) (isMasterSecondSol_sqrt_one_sub_div_jacDn hn0 hn1))
    fun _ ht ↦ ht

/-! ### Equivalence of Solutions I–IV between Sections IIa and IIb -/

/-- Equivalence of Solution I (`Eqs. (14)` and `(30)`) for sine-Gordon and inverted pendulum:
`2 arccos(sn(u, n)) = 2 arcsin(cn(u, n))` when `0 ≤ sn(u, n)` and `0 ≤ cn(u, n)`. -/
theorem solI_equiv_arccos_arcsin {u n : ℝ} (hsn : 0 ≤ jacSn u n) (hcn : 0 ≤ jacCn u n) :
    2 * Real.arccos (jacSn u n) = 2 * Real.arcsin (jacCn u n) :=
  two_arccos_eq_two_arcsin hsn hcn (jacSn_sq_add_jacCn_sq u n)

/-- Equivalence of Solution I (`Eqs. (14)` and `(30)`) for the plane pendulum:
`2 arcsin(sn(u, n)) = 2 arccos(cn(u, n))` when `0 ≤ sn(u, n)` and `0 ≤ cn(u, n)`. -/
theorem solI_equiv_arcsin_arccos {u n : ℝ} (hsn : 0 ≤ jacSn u n) (hcn : 0 ≤ jacCn u n) :
    2 * Real.arcsin (jacSn u n) = 2 * Real.arccos (jacCn u n) :=
  two_arcsin_eq_two_arccos hsn hcn (jacSn_sq_add_jacCn_sq u n)

/-- Equivalence of Solution II (`Eqs. (15)` and `(30a)`) for the plane pendulum:
`2 arcsin(√n sn(u, n)) = 2 arccos(dn(u, n))` when `0 ≤ n ≤ 1` and `0 ≤ sn(u, n)`. -/
theorem solII_equiv_arcsin_arccos {u n : ℝ} (hn0 : 0 ≤ n) (hn1 : n ≤ 1)
    (hsn : 0 ≤ jacSn u n) :
    2 * Real.arcsin (√n * jacSn u n) = 2 * Real.arccos (jacDn u n) := by
  refine two_arcsin_eq_two_arccos (mul_nonneg (Real.sqrt_nonneg n) hsn)
    (TauCeti.Real.jacobiDn_nonneg (√n) u) ?_
  have hpyth : jacDn u n ^ 2 = 1 - n * jacSn u n ^ 2 := jacDn_sq hn0 hn1 u
  have hsq : √n ^ 2 = n := Real.sq_sqrt hn0
  linear_combination hpyth + jacSn u n ^ 2 * hsq

/-- Equivalence of Solution II (`Eqs. (15)` and `(30a)`) for sine-Gordon and inverted pendulum:
`2 arccos(√n sn(u, n)) = 2 arcsin(dn(u, n))` when `0 ≤ n ≤ 1` and `0 ≤ sn(u, n)`. -/
theorem solII_equiv_arccos_arcsin {u n : ℝ} (hn0 : 0 ≤ n) (hn1 : n ≤ 1)
    (hsn : 0 ≤ jacSn u n) :
    2 * Real.arccos (√n * jacSn u n) = 2 * Real.arcsin (jacDn u n) := by
  refine two_arccos_eq_two_arcsin (mul_nonneg (Real.sqrt_nonneg n) hsn)
    (TauCeti.Real.jacobiDn_nonneg (√n) u) ?_
  have hpyth : jacDn u n ^ 2 = 1 - n * jacSn u n ^ 2 := jacDn_sq hn0 hn1 u
  have hsq : √n ^ 2 = n := Real.sq_sqrt hn0
  linear_combination hpyth + jacSn u n ^ 2 * hsq

/-- Equivalence of Solution III (`Eqs. (16)` and `(31)`) for sine-Gordon and inverted pendulum:
`2 arccos(tanh(y)) = 2 arcsin(sech(y))` for `0 ≤ y`. -/
theorem solIII_equiv_arccos_arcsin {y : ℝ} (hy : 0 ≤ y) :
    2 * Real.arccos (Real.tanh y) = 2 * Real.arcsin (sechR y) :=
  two_arccos_eq_two_arcsin (Real.tanh_nonneg hy) (inv_nonneg.mpr (Real.cosh_pos y).le)
    (tanh_sq_add_sechR_sq y)

/-- Equivalence of Solution III (`Eqs. (16)` and `(31)`) for the plane pendulum:
`2 arcsin(tanh(y)) = 2 arccos(sech(y))` for `0 ≤ y`. -/
theorem solIII_equiv_arcsin_arccos {y : ℝ} (hy : 0 ≤ y) :
    2 * Real.arcsin (Real.tanh y) = 2 * Real.arccos (sechR y) :=
  two_arcsin_eq_two_arccos (Real.tanh_nonneg hy) (inv_nonneg.mpr (Real.cosh_pos y).le)
    (tanh_sq_add_sechR_sq y)

/-- Equivalence of Solution IV (`Eqs. (17)` and `(27a)`) for sine-Gordon and inverted pendulum:
`2 arccos(√n cn(u, n) / dn(u, n)) = 2 arcsin(√(1 - n) / dn(u, n))` when `0 ≤ n < 1` and
`0 ≤ cn(u, n)`. -/
theorem solIV_equiv_arccos_arcsin {u n : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1)
    (hcn : 0 ≤ jacCn u n) :
    2 * Real.arccos (√n * jacCn u n / jacDn u n) =
      2 * Real.arcsin (√(1 - n) / jacDn u n) := by
  have hdn : 0 < jacDn u n := jacDn_pos hn0 hn1 u
  refine two_arccos_eq_two_arcsin
    (div_nonneg (mul_nonneg (Real.sqrt_nonneg n) hcn) hdn.le)
    (div_nonneg (Real.sqrt_nonneg (1 - n)) hdn.le) ?_
  have hpyth1 : jacSn u n ^ 2 + jacCn u n ^ 2 = 1 := jacSn_sq_add_jacCn_sq u n
  have hpyth2 : jacDn u n ^ 2 = 1 - n * jacSn u n ^ 2 := jacDn_sq hn0 hn1.le u
  have hsq1 : √n ^ 2 = n := Real.sq_sqrt hn0
  have hsq2 : √(1 - n) ^ 2 = 1 - n := Real.sq_sqrt (by linarith)
  field_simp [hdn.ne']
  linear_combination -hpyth2 + n * hpyth1 + jacCn u n ^ 2 * hsq1 + hsq2

/-- Equivalence of Solution IV (`Eqs. (17)` and `(27a)`) for the plane pendulum:
`2 arcsin(√n cn(u, n) / dn(u, n)) = 2 arccos(√(1 - n) / dn(u, n))` when `0 ≤ n < 1` and
`0 ≤ cn(u, n)`. -/
theorem solIV_equiv_arcsin_arccos {u n : ℝ} (hn0 : 0 ≤ n) (hn1 : n < 1)
    (hcn : 0 ≤ jacCn u n) :
    2 * Real.arcsin (√n * jacCn u n / jacDn u n) =
      2 * Real.arccos (√(1 - n) / jacDn u n) := by
  have hdn : 0 < jacDn u n := jacDn_pos hn0 hn1 u
  refine two_arcsin_eq_two_arccos
    (div_nonneg (mul_nonneg (Real.sqrt_nonneg n) hcn) hdn.le)
    (div_nonneg (Real.sqrt_nonneg (1 - n)) hdn.le) ?_
  have hpyth1 : jacSn u n ^ 2 + jacCn u n ^ 2 = 1 := jacSn_sq_add_jacCn_sq u n
  have hpyth2 : jacDn u n ^ 2 = 1 - n * jacSn u n ^ 2 := jacDn_sq hn0 hn1.le u
  have hsq1 : √n ^ 2 = n := Real.sq_sqrt hn0
  have hsq2 : √(1 - n) ^ 2 = 1 - n := Real.sq_sqrt (by linarith)
  field_simp [hdn.ne']
  linear_combination -hpyth2 + n * hpyth1 + jacCn u n ^ 2 * hsq1 + hsq2

end Papers.arxiv_2512_12169
