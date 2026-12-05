module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Sidorov, Alexander Sinitsyn, David
   Leguizamon, Liguo Wang, "Boundary value problem of magnetically insulated diode: existence of
   solutions and complex bifurcation", arXiv:2505.02155, https://arxiv.org/abs/2505.02155.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Limit System, Reduced BVP, and Effective Potential for the Magnetically Insulated Diode

This module formalizes the singular limit boundary value problem, its reduction via the
substitution `u = 1 + φ`, `v = a`, the associated initial value problem on `[0, ε)`, and the
second-order ODE and first-integral identity for the effective potential `θ = u ^ 2 - 1 - v ^ 2`,
proved under standard Lean axioms.

## Main declarations

- `effectivePotentialUV`, `effectivePotentialPhiA`,
  `effectivePotentialPhiA_eq_effectivePotentialUV`:
  effective potential in `(u, v)` and `(φ, a)` coordinates and their identification under
  `u = 1 + φ`, `v = a`.
- `IsLimitSystemBVP`, `isLimitSystemBVP_def`, `isLimitSystemBVP_iff`:
  predicate for classical `C^1[0, 1] ∩ C^2(0, 1)` solutions of the singular limit BVP.
- `IsReducedBVP`, `isReducedBVP_def`, `isReducedBVP_iff`, `isLimitSystemBVP_iff_isReducedBVP`:
  predicate for the reduced BVP in `(u, v)` variables and its equivalence with `IsLimitSystemBVP`
  augmented by cathode slopes `φ'(0) = 0`, `a'(0) = β`, `α = φ_L + 1`.
- `IsDiodeIVPSol`, `isDiodeIVPSol_def`, `isDiodeIVPSol_iff`, `derivWithin_Ico_eq_derivWithin_Ici`:
  predicate for solutions of the diode IVP on `[0, ε)` and endpoint right-derivative agreement.
- `effectivePotential_properties`:
  regularity, initial conditions, positivity on `(0, ε)`, second-order ODE
  `θ'' = j_x * (6 * √θ + 2 / √θ - 4 * γ)` with `γ = β ^ 2 / (2 * j_x)`, and first-integral
  identity `(θ') ^ 2 = 8 * j_x * θ ^ (3 / 2) - 4 * β ^ 2 * θ + 8 * j_x * √θ`.

## Source correspondence

- Effective potential definition: Section 2, line 152 of `sidsin1251arxivNEW.tex`.
- Limit system `\eqref{eq:systemI}`: Section 2, `IsLimitSystemBVP`.
- Reduced system `\eqref{31}`: Section 3, `IsReducedBVP` and `isLimitSystemBVP_iff_isReducedBVP`.
- Definition 3.1 (IVP on `[0, \varepsilon)`): Section 3, `IsDiodeIVPSol`.
- Proposition `\ref{prop:effectivePot}`: Section 3, `effectivePotential_properties`.
- First-order reduction (Section 3, Insulated case): first-integral identity in
  `effectivePotential_properties`.

## Formalization notes

- In Proposition `\ref{prop:effectivePot}`, the source states `\gamma = -\frac{1}{2j_x}\beta^2`;
  under the IVP conditions `u'(0) = 0`, `v'(0) = \beta`, integrating
  `((u')^2 - (v')^2)' = 2 j_x (\sqrt{\theta})'` from `0` gives
  `(u')^2 - (v')^2 = 2 j_x \sqrt{\theta} - \beta^2`, so
  `\theta'' = j_x (6 \sqrt{\theta} + 2 / \sqrt{\theta} - 4 \gamma)` holds with
  `\gamma = +\beta^2 / (2 j_x)`.
- In Section 3 ("Insulated case"), the displayed first-order ODE writes `+ 4\beta^2` as a
  constant term on the right-hand side instead of `-4\beta^2 \theta` with zero constant term; the
  exact conserved identity vanishing at `\theta(0) = \theta'(0) = 0` is proved in
  `effectivePotential_properties`.
-/

@[expose] public section

open Set

namespace Papers.arxiv_2505_02155

/-! ### Effective potential -/

/-- The effective potential `θ(x) = u(x)^2 - 1 - v(x)^2` in `(u, v)` coordinates. -/
def effectivePotentialUV (u v : ℝ → ℝ) (x : ℝ) : ℝ :=
  u x ^ 2 - 1 - v x ^ 2

/-- Definitional equality for `effectivePotentialUV`. -/
theorem effectivePotentialUV_def (u v : ℝ → ℝ) :
    effectivePotentialUV u v = fun x ↦ u x ^ 2 - 1 - v x ^ 2 :=
  rfl

@[simp]
theorem effectivePotentialUV_apply (u v : ℝ → ℝ) (x : ℝ) :
    effectivePotentialUV u v x = u x ^ 2 - 1 - v x ^ 2 :=
  rfl

/-- The effective potential `θ(x) = (1 + φ(x))^2 - 1 - a(x)^2` in `(φ, a)` coordinates. -/
def effectivePotentialPhiA (φ a : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 + φ x) ^ 2 - 1 - a x ^ 2

/-- Definitional equality for `effectivePotentialPhiA`. -/
theorem effectivePotentialPhiA_def (φ a : ℝ → ℝ) :
    effectivePotentialPhiA φ a = fun x ↦ (1 + φ x) ^ 2 - 1 - a x ^ 2 :=
  rfl

@[simp]
theorem effectivePotentialPhiA_apply (φ a : ℝ → ℝ) (x : ℝ) :
    effectivePotentialPhiA φ a x = (1 + φ x) ^ 2 - 1 - a x ^ 2 :=
  rfl

/-- Identification of the `(φ, a)` effective potential with `effectivePotentialUV` under
`u = 1 + φ` and `v = a`. -/
theorem effectivePotentialPhiA_eq_effectivePotentialUV (φ a : ℝ → ℝ) :
    effectivePotentialPhiA φ a = effectivePotentialUV (fun x ↦ 1 + φ x) a :=
  rfl

/-! ### Limit boundary value problem -/

/-- A pair `(φ, a)` is a classical solution of the singular limit boundary value problem on
`[0, 1]` with current parameter `j_x` and anode boundary values `φ_L`, `a_L` if `φ, a` lie in
`C^1[0, 1] ∩ C^2(0, 1)`, the effective potential is strictly positive on `(0, 1)`, the coupled
second-order ODEs hold on `(0, 1)`, and `φ(0) = 0`, `φ(1) = φ_L`, `a(0) = 0`, `a(1) = a_L`. -/
def IsLimitSystemBVP (j_x φ_L a_L : ℝ) (φ a : ℝ → ℝ) : Prop :=
  (ContDiffOn ℝ 1 φ (Icc 0 1) ∧ ContDiffOn ℝ 2 φ (Ioo 0 1)) ∧
    (ContDiffOn ℝ 1 a (Icc 0 1) ∧ ContDiffOn ℝ 2 a (Ioo 0 1)) ∧
    (∀ x ∈ Ioo 0 1, 0 < effectivePotentialPhiA φ a x) ∧
    (∀ x ∈ Ioo 0 1,
      deriv (deriv φ) x = j_x * (1 + φ x) / Real.sqrt (effectivePotentialPhiA φ a x)) ∧
    (∀ x ∈ Ioo 0 1,
      deriv (deriv a) x = j_x * a x / Real.sqrt (effectivePotentialPhiA φ a x)) ∧
    (φ 0 = 0 ∧ φ 1 = φ_L ∧ a 0 = 0 ∧ a 1 = a_L)

/-- Definitional equality for `IsLimitSystemBVP`. -/
theorem isLimitSystemBVP_def (j_x φ_L a_L : ℝ) (φ a : ℝ → ℝ) :
    IsLimitSystemBVP j_x φ_L a_L φ a =
      ((ContDiffOn ℝ 1 φ (Icc 0 1) ∧ ContDiffOn ℝ 2 φ (Ioo 0 1)) ∧
        (ContDiffOn ℝ 1 a (Icc 0 1) ∧ ContDiffOn ℝ 2 a (Ioo 0 1)) ∧
        (∀ x ∈ Ioo 0 1, 0 < effectivePotentialPhiA φ a x) ∧
        (∀ x ∈ Ioo 0 1,
          deriv (deriv φ) x = j_x * (1 + φ x) / Real.sqrt (effectivePotentialPhiA φ a x)) ∧
        (∀ x ∈ Ioo 0 1,
          deriv (deriv a) x = j_x * a x / Real.sqrt (effectivePotentialPhiA φ a x)) ∧
        (φ 0 = 0 ∧ φ 1 = φ_L ∧ a 0 = 0 ∧ a 1 = a_L)) :=
  rfl

@[simp, grind =]
theorem isLimitSystemBVP_iff (j_x φ_L a_L : ℝ) (φ a : ℝ → ℝ) :
    IsLimitSystemBVP j_x φ_L a_L φ a ↔
      (ContDiffOn ℝ 1 φ (Icc 0 1) ∧ ContDiffOn ℝ 2 φ (Ioo 0 1)) ∧
        (ContDiffOn ℝ 1 a (Icc 0 1) ∧ ContDiffOn ℝ 2 a (Ioo 0 1)) ∧
        (∀ x ∈ Ioo 0 1, 0 < (1 + φ x) ^ 2 - 1 - a x ^ 2) ∧
        (∀ x ∈ Ioo 0 1,
          deriv (deriv φ) x = j_x * (1 + φ x) / Real.sqrt ((1 + φ x) ^ 2 - 1 - a x ^ 2)) ∧
        (∀ x ∈ Ioo 0 1,
          deriv (deriv a) x = j_x * a x / Real.sqrt ((1 + φ x) ^ 2 - 1 - a x ^ 2)) ∧
        (φ 0 = 0 ∧ φ 1 = φ_L ∧ a 0 = 0 ∧ a 1 = a_L) :=
  Iff.rfl

/-! ### Reduced boundary value problem -/

/-- A pair `(u, v)` is a classical solution of the reduced boundary value problem on `[0, 1]` with
parameters `(j_x, α, a_L, β)` if `u, v ∈ C^1[0, 1] ∩ C^2(0, 1)`, the effective potential
`u^2 - 1 - v^2` is strictly positive on `(0, 1)`, the coupled second-order ODEs hold on `(0, 1)`,
and the boundary and cathode-slope conditions `u(0) = 1`, `u(1) = α`, `u'(0) = 0`, `v(0) = 0`,
`v(1) = a_L`, `v'(0) = β` are satisfied. -/
def IsReducedBVP (j_x α a_L β : ℝ) (u v : ℝ → ℝ) : Prop :=
  (ContDiffOn ℝ 1 u (Icc 0 1) ∧ ContDiffOn ℝ 2 u (Ioo 0 1)) ∧
    (ContDiffOn ℝ 1 v (Icc 0 1) ∧ ContDiffOn ℝ 2 v (Ioo 0 1)) ∧
    (∀ x ∈ Ioo 0 1, 0 < effectivePotentialUV u v x) ∧
    (∀ x ∈ Ioo 0 1,
      deriv (deriv u) x = j_x * u x / Real.sqrt (effectivePotentialUV u v x)) ∧
    (∀ x ∈ Ioo 0 1,
      deriv (deriv v) x = j_x * v x / Real.sqrt (effectivePotentialUV u v x)) ∧
    (u 0 = 1 ∧ u 1 = α ∧ derivWithin u (Ici 0) 0 = 0) ∧
    (v 0 = 0 ∧ v 1 = a_L ∧ derivWithin v (Ici 0) 0 = β)

/-- Definitional equality for `IsReducedBVP`. -/
theorem isReducedBVP_def (j_x α a_L β : ℝ) (u v : ℝ → ℝ) :
    IsReducedBVP j_x α a_L β u v =
      ((ContDiffOn ℝ 1 u (Icc 0 1) ∧ ContDiffOn ℝ 2 u (Ioo 0 1)) ∧
        (ContDiffOn ℝ 1 v (Icc 0 1) ∧ ContDiffOn ℝ 2 v (Ioo 0 1)) ∧
        (∀ x ∈ Ioo 0 1, 0 < effectivePotentialUV u v x) ∧
        (∀ x ∈ Ioo 0 1,
          deriv (deriv u) x = j_x * u x / Real.sqrt (effectivePotentialUV u v x)) ∧
        (∀ x ∈ Ioo 0 1,
          deriv (deriv v) x = j_x * v x / Real.sqrt (effectivePotentialUV u v x)) ∧
        (u 0 = 1 ∧ u 1 = α ∧ derivWithin u (Ici 0) 0 = 0) ∧
        (v 0 = 0 ∧ v 1 = a_L ∧ derivWithin v (Ici 0) 0 = β)) :=
  rfl

@[simp, grind =]
theorem isReducedBVP_iff (j_x α a_L β : ℝ) (u v : ℝ → ℝ) :
    IsReducedBVP j_x α a_L β u v ↔
      (ContDiffOn ℝ 1 u (Icc 0 1) ∧ ContDiffOn ℝ 2 u (Ioo 0 1)) ∧
        (ContDiffOn ℝ 1 v (Icc 0 1) ∧ ContDiffOn ℝ 2 v (Ioo 0 1)) ∧
        (∀ x ∈ Ioo 0 1, 0 < u x ^ 2 - 1 - v x ^ 2) ∧
        (∀ x ∈ Ioo 0 1,
          deriv (deriv u) x = j_x * u x / Real.sqrt (u x ^ 2 - 1 - v x ^ 2)) ∧
        (∀ x ∈ Ioo 0 1,
          deriv (deriv v) x = j_x * v x / Real.sqrt (u x ^ 2 - 1 - v x ^ 2)) ∧
        (u 0 = 1 ∧ u 1 = α ∧ derivWithin u (Ici 0) 0 = 0) ∧
        (v 0 = 0 ∧ v 1 = a_L ∧ derivWithin v (Ici 0) 0 = β) :=
  Iff.rfl

private theorem contDiffOn_one_add_iff {n : WithTop ℕ∞} {φ : ℝ → ℝ} {s : Set ℝ} :
    ContDiffOn ℝ n (fun x ↦ 1 + φ x) s ↔ ContDiffOn ℝ n φ s := by
  refine ⟨fun h ↦ ?_, fun h ↦ contDiffOn_const.add h⟩
  have hsub : (fun x ↦ (1 + φ x) - 1) = φ := by
    ext x
    ring
  rw [← hsub]
  exact h.sub contDiffOn_const

private theorem deriv_second_one_add (φ : ℝ → ℝ) (x : ℝ) :
    deriv (deriv (fun y ↦ 1 + φ y)) x = deriv (deriv φ) x := by
  have h1 : deriv (fun y ↦ 1 + φ y) = deriv φ := deriv_const_add' 1
  rw [h1]

private theorem derivWithin_one_add_Ici (φ : ℝ → ℝ) :
    derivWithin (fun y ↦ 1 + φ y) (Ici 0) 0 = derivWithin φ (Ici 0) 0 :=
  derivWithin_const_add 1

/-- Equivalence between the limit BVP `(φ, a)` with cathode slopes `φ'(0) = 0`, `a'(0) = β`
and the reduced BVP `(u, v) = (1 + φ, a)` with `α = φ_L + 1`. -/
theorem isLimitSystemBVP_iff_isReducedBVP (j_x φ_L a_L β : ℝ) (φ a : ℝ → ℝ) :
    (IsLimitSystemBVP j_x φ_L a_L φ a ∧
        derivWithin φ (Ici 0) 0 = 0 ∧ derivWithin a (Ici 0) 0 = β) ↔
      IsReducedBVP j_x (φ_L + 1) a_L β (fun x ↦ 1 + φ x) a := by
  constructor
  · rintro ⟨⟨hφ, ha, hθ, hφ'', ha'', hbc⟩, hφ0, ha0⟩
    refine ⟨⟨contDiffOn_one_add_iff.mpr hφ.1, contDiffOn_one_add_iff.mpr hφ.2⟩, ha, ?_, ?_, ?_,
      ?_, ?_⟩
    · simpa [effectivePotentialPhiA_apply] using hθ
    · intro x hx
      rw [deriv_second_one_add]
      simpa [effectivePotentialPhiA_apply] using hφ'' x hx
    · intro x hx
      simpa [effectivePotentialPhiA_apply] using ha'' x hx
    · refine ⟨?_, ?_, ?_⟩
      · linarith [hbc.1]
      · linarith [hbc.2.1]
      · rw [derivWithin_one_add_Ici, hφ0]
    · exact ⟨hbc.2.2.1, hbc.2.2.2, ha0⟩
  · rintro ⟨hu, hv, hθ, hu'', hv'', hu_bc, hv_bc⟩
    refine ⟨⟨⟨contDiffOn_one_add_iff.mp hu.1, contDiffOn_one_add_iff.mp hu.2⟩, hv, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · simpa [effectivePotentialPhiA_apply] using hθ
    · intro x hx
      have h := hu'' x hx
      rw [deriv_second_one_add] at h
      simpa [effectivePotentialPhiA_apply] using h
    · intro x hx
      simpa [effectivePotentialPhiA_apply] using hv'' x hx
    · linarith [hu_bc.1]
    · linarith [hu_bc.2.1]
    · exact hv_bc.1
    · exact hv_bc.2.1
    · simpa [derivWithin_one_add_Ici] using hu_bc.2.2
    · exact hv_bc.2.2

/-! ### Initial value problem on `[0, ε)` -/

/-- A pair `(u, v)` is a solution of the diode initial value problem on `[0, ε)` with parameters
`(j_x, β)` if `u, v ∈ C^1[0, ε) ∩ C^2(0, ε)`, `u^2 - 1 - v^2 > 0` on `(0, ε)`, the coupled
second-order ODEs hold on `(0, ε)`, and `u(0) = 1`, `u'(0) = 0`, `v(0) = 0`, `v'(0) = β`. -/
def IsDiodeIVPSol (j_x β ε : ℝ) (u v : ℝ → ℝ) : Prop :=
  (ContDiffOn ℝ 1 u (Ico 0 ε) ∧ ContDiffOn ℝ 2 u (Ioo 0 ε)) ∧
    (ContDiffOn ℝ 1 v (Ico 0 ε) ∧ ContDiffOn ℝ 2 v (Ioo 0 ε)) ∧
    (∀ x ∈ Ioo 0 ε, 0 < effectivePotentialUV u v x) ∧
    (∀ x ∈ Ioo 0 ε,
      deriv (deriv u) x = j_x * u x / Real.sqrt (effectivePotentialUV u v x)) ∧
    (∀ x ∈ Ioo 0 ε,
      deriv (deriv v) x = j_x * v x / Real.sqrt (effectivePotentialUV u v x)) ∧
    (u 0 = 1 ∧ derivWithin u (Ici 0) 0 = 0 ∧ v 0 = 0 ∧ derivWithin v (Ici 0) 0 = β)

/-- Definitional equality for `IsDiodeIVPSol`. -/
theorem isDiodeIVPSol_def (j_x β ε : ℝ) (u v : ℝ → ℝ) :
    IsDiodeIVPSol j_x β ε u v =
      ((ContDiffOn ℝ 1 u (Ico 0 ε) ∧ ContDiffOn ℝ 2 u (Ioo 0 ε)) ∧
        (ContDiffOn ℝ 1 v (Ico 0 ε) ∧ ContDiffOn ℝ 2 v (Ioo 0 ε)) ∧
        (∀ x ∈ Ioo 0 ε, 0 < effectivePotentialUV u v x) ∧
        (∀ x ∈ Ioo 0 ε,
          deriv (deriv u) x = j_x * u x / Real.sqrt (effectivePotentialUV u v x)) ∧
        (∀ x ∈ Ioo 0 ε,
          deriv (deriv v) x = j_x * v x / Real.sqrt (effectivePotentialUV u v x)) ∧
        (u 0 = 1 ∧ derivWithin u (Ici 0) 0 = 0 ∧ v 0 = 0 ∧ derivWithin v (Ici 0) 0 = β)) :=
  rfl

@[simp, grind =]
theorem isDiodeIVPSol_iff (j_x β ε : ℝ) (u v : ℝ → ℝ) :
    IsDiodeIVPSol j_x β ε u v ↔
      (ContDiffOn ℝ 1 u (Ico 0 ε) ∧ ContDiffOn ℝ 2 u (Ioo 0 ε)) ∧
        (ContDiffOn ℝ 1 v (Ico 0 ε) ∧ ContDiffOn ℝ 2 v (Ioo 0 ε)) ∧
        (∀ x ∈ Ioo 0 ε, 0 < u x ^ 2 - 1 - v x ^ 2) ∧
        (∀ x ∈ Ioo 0 ε,
          deriv (deriv u) x = j_x * u x / Real.sqrt (u x ^ 2 - 1 - v x ^ 2)) ∧
        (∀ x ∈ Ioo 0 ε,
          deriv (deriv v) x = j_x * v x / Real.sqrt (u x ^ 2 - 1 - v x ^ 2)) ∧
        (u 0 = 1 ∧ derivWithin u (Ici 0) 0 = 0 ∧ v 0 = 0 ∧ derivWithin v (Ici 0) 0 = β) :=
  Iff.rfl

/-- For `0 < ε`, the right-hand derivative within `[0, ε)` at `0` agrees with the right-hand
derivative within `[0, ∞)` at `0`. -/
theorem derivWithin_Ico_eq_derivWithin_Ici (f : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    derivWithin f (Ico 0 ε) 0 = derivWithin f (Ici 0) 0 := by
  have hmem : Ico 0 ε =ᶠ[nhds (0 : ℝ)] Ici 0 := by
    filter_upwards [isOpen_Iio.mem_nhds hε] with x hx
    exact ⟨fun hx' ↦ hx'.1, fun hx' ↦ ⟨hx', hx⟩⟩
  exact derivWithin_congr_set hmem

/-! ### Effective potential ODE and first integral -/

private theorem hasDerivAt_of_contDiffOn_two {f : ℝ → ℝ} {ε x : ℝ}
    (hf : ContDiffOn ℝ 2 f (Ioo 0 ε)) (hx : x ∈ Ioo 0 ε) :
    HasDerivAt f (deriv f x) x ∧ HasDerivAt (deriv f) (deriv (deriv f) x) x := by
  have hfc : ContDiffAt ℝ 2 f x := hf.contDiffAt (isOpen_Ioo.mem_nhds hx)
  have hd1 : DifferentiableAt ℝ f x := hfc.differentiableAt (by norm_num)
  have hd2 : DifferentiableAt ℝ (deriv f) x := by
    have hfd : ContDiffAt ℝ 1 (fderiv ℝ f) x := by
      simpa using hfc.fderiv_right (m := 1) (by norm_num)
    have hderiv : ContDiffAt ℝ 1 (deriv f) x :=
      hfd.clm_apply contDiffAt_const
    exact hderiv.differentiableAt (by norm_num)
  exact ⟨hd1.hasDerivAt, hd2.hasDerivAt⟩

private theorem continuousOn_derivWithin_Ico {f : ℝ → ℝ} {ε : ℝ}
    (hf : ContDiffOn ℝ 1 f (Ico 0 ε)) :
    ContinuousOn (derivWithin f (Ico 0 ε)) (Ico 0 ε) :=
  hf.continuousOn_derivWithin (uniqueDiffOn_Ico 0 ε) le_rfl

private theorem derivWithin_Ico_eqOn_Ioo (f : ℝ → ℝ) {ε : ℝ} :
    EqOn (derivWithin f (Ico 0 ε)) (deriv f) (Ioo 0 ε) := by
  intro x hx
  have hmem : Ico 0 ε ∈ nhds x := mem_nhds_iff.mpr ⟨Ioo 0 ε, Ioo_subset_Ico_self, isOpen_Ioo, hx⟩
  exact derivWithin_of_mem_nhds hmem

private theorem const_on_Ico_of_deriv_eq_zero {g : ℝ → ℝ} {ε : ℝ}
    (hg_cont : ContinuousOn g (Ico 0 ε))
    (hg_deriv : ∀ x ∈ Ioo 0 ε, HasDerivAt g 0 x) :
    ∀ x ∈ Ioo 0 ε, g x = g 0 := by
  intro x hx
  have hsub_cc : Icc 0 x ⊆ Ico 0 ε := Icc_subset_Ico_right hx.2
  have hsub_oo : Ioo 0 x ⊆ Ioo 0 ε := Ioo_subset_Ioo_right hx.2.le
  obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hx.1
    (hg_cont.mono hsub_cc) (fun y hy ↦ hg_deriv y (hsub_oo hy))
  have hsub : g x - g 0 = 0 := by
    have hx0 : x - 0 ≠ 0 := sub_ne_zero.mpr hx.1.ne'
    exact (div_eq_zero_iff.mp hc.symm).resolve_right hx0
  exact sub_eq_zero.mp hsub

private theorem hasDerivAt_theta {u v : ℝ → ℝ} {x : ℝ}
    (hu : HasDerivAt u (deriv u x) x) (hv : HasDerivAt v (deriv v x) x) :
    HasDerivAt (effectivePotentialUV u v) (2 * u x * deriv u x - 2 * v x * deriv v x) x := by
  have h1 := ((hu.fun_pow 2).sub_const 1).fun_sub (hv.fun_pow 2)
  rw [effectivePotentialUV_def]
  convert h1 using 1
  ring

private theorem vel_sq_diff_eq {j_x β ε : ℝ} {u v : ℝ → ℝ} (hε : 0 < ε)
    (hsol : IsDiodeIVPSol j_x β ε u v) :
    ∀ x ∈ Ioo 0 ε,
      deriv u x ^ 2 - deriv v x ^ 2 =
        2 * j_x * Real.sqrt (effectivePotentialUV u v x) - β ^ 2 := by
  set θ := effectivePotentialUV u v
  let g : ℝ → ℝ := fun x ↦
    derivWithin u (Ico 0 ε) x ^ 2 - derivWithin v (Ico 0 ε) x ^ 2 - 2 * j_x * Real.sqrt (θ x)
  have hθ_cont : ContinuousOn θ (Ico 0 ε) := by
    have hθ_c1 : ContDiffOn ℝ 1 θ (Ico 0 ε) :=
      ((hsol.1.1.pow 2).sub contDiffOn_const).sub (hsol.2.1.1.pow 2)
    exact hθ_c1.continuousOn
  have hg_cont : ContinuousOn g (Ico 0 ε) :=
    (((continuousOn_derivWithin_Ico hsol.1.1).pow 2).sub
      ((continuousOn_derivWithin_Ico hsol.2.1.1).pow 2)).sub
      (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn hθ_cont))
  have hg_deriv : ∀ x ∈ Ioo 0 ε, HasDerivAt g 0 x := by
    intro x hx
    obtain ⟨hu1, hu2⟩ := hasDerivAt_of_contDiffOn_two hsol.1.2 hx
    obtain ⟨hv1, hv2⟩ := hasDerivAt_of_contDiffOn_two hsol.2.1.2 hx
    have hθ_pos : 0 < θ x := hsol.2.2.1 x hx
    have hθ_d := hasDerivAt_theta hu1 hv1
    have hsqrt : HasDerivAt (fun y ↦ Real.sqrt (θ y))
        ((2 * u x * deriv u x - 2 * v x * deriv v x) / (2 * Real.sqrt (θ x))) x :=
      hθ_d.sqrt hθ_pos.ne'
    have hg0 : HasDerivAt (fun y ↦ deriv u y ^ 2 - deriv v y ^ 2 - 2 * j_x * Real.sqrt (θ y))
        (2 * deriv u x * deriv (deriv u) x - 2 * deriv v x * deriv (deriv v) x -
          2 * j_x * ((2 * u x * deriv u x - 2 * v x * deriv v x) / (2 * Real.sqrt (θ x)))) x := by
      have hsub := ((hu2.fun_pow 2).fun_sub (hv2.fun_pow 2)).fun_sub (hsqrt.const_mul (2 * j_x))
      convert hsub using 1
      ring
    have hval : 2 * deriv u x * deriv (deriv u) x - 2 * deriv v x * deriv (deriv v) x -
        2 * j_x * ((2 * u x * deriv u x - 2 * v x * deriv v x) / (2 * Real.sqrt (θ x))) = 0 := by
      rw [hsol.2.2.2.1 x hx, hsol.2.2.2.2.1 x hx]
      have hsq_ne : Real.sqrt (θ x) ≠ 0 := (Real.sqrt_pos.mpr hθ_pos).ne'
      change 2 * deriv u x * (j_x * u x / Real.sqrt (θ x)) -
          2 * deriv v x * (j_x * v x / Real.sqrt (θ x)) -
          2 * j_x * ((2 * u x * deriv u x - 2 * v x * deriv v x) / (2 * Real.sqrt (θ x))) = 0
      field_simp [hsq_ne]
      ring
    rw [hval] at hg0
    have heq :
        (fun y ↦ deriv u y ^ 2 - deriv v y ^ 2 - 2 * j_x * Real.sqrt (θ y)) =ᶠ[nhds x] g := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      dsimp only [g]
      rw [derivWithin_Ico_eqOn_Ioo u hy, derivWithin_Ico_eqOn_Ioo v hy]
    exact hg0.congr_of_eventuallyEq heq.symm
  have hconst := const_on_Ico_of_deriv_eq_zero hg_cont hg_deriv
  intro x hx
  have hgx := hconst x hx
  have h0 : g 0 = -β ^ 2 := by
    dsimp only [g, θ, effectivePotentialUV]
    rw [derivWithin_Ico_eq_derivWithin_Ici u hε, derivWithin_Ico_eq_derivWithin_Ici v hε,
      hsol.2.2.2.2.2.1, hsol.2.2.2.2.2.2.1, hsol.2.2.2.2.2.2.2.1, hsol.2.2.2.2.2.2.2.2]
    norm_num
  have hgx' : g x = deriv u x ^ 2 - deriv v x ^ 2 - 2 * j_x * Real.sqrt (θ x) := by
    dsimp only [g]
    rw [derivWithin_Ico_eqOn_Ioo u hx, derivWithin_Ico_eqOn_Ioo v hx]
  linarith

/-- Properties of the effective potential `θ = u^2 - 1 - v^2` for a diode IVP solution on
`[0, ε)`: regularity `θ ∈ C^1[0, ε) ∩ C^2(0, ε)`, initial conditions `θ(0) = θ'(0) = 0` and
positivity `θ > 0` on `(0, ε)`, the second-order ODE
`θ'' = j_x * (6 * √θ + 2 / √θ - 4 * γ)` with `γ = β^2 / (2 * j_x)`, and the first-integral
identity `(θ')^2 = 8 * j_x * θ^(3/2) - 4 * β^2 * θ + 8 * j_x * √θ` on `(0, ε)`. -/
theorem effectivePotential_properties {j_x β ε : ℝ} {u v : ℝ → ℝ}
    (hε : 0 < ε) (hj : j_x ≠ 0) (hsol : IsDiodeIVPSol j_x β ε u v) :
    let θ := effectivePotentialUV u v
    let γ := β ^ 2 / (2 * j_x)
    (ContDiffOn ℝ 1 θ (Ico 0 ε) ∧ ContDiffOn ℝ 2 θ (Ioo 0 ε)) ∧
      (θ 0 = 0 ∧ derivWithin θ (Ici 0) 0 = 0 ∧ ∀ x ∈ Ioo 0 ε, 0 < θ x) ∧
      (∀ x ∈ Ioo 0 ε,
        deriv (deriv θ) x = j_x * (6 * Real.sqrt (θ x) + 2 / Real.sqrt (θ x) - 4 * γ)) ∧
      (∀ x ∈ Ioo 0 ε,
        deriv θ x ^ 2 =
          8 * j_x * θ x ^ (3 / 2 : ℝ) - 4 * β ^ 2 * θ x + 8 * j_x * Real.sqrt (θ x)) := by
  intro θ γ
  have hθ_c1 : ContDiffOn ℝ 1 θ (Ico 0 ε) :=
    ((hsol.1.1.pow 2).sub contDiffOn_const).sub (hsol.2.1.1.pow 2)
  have hθ_c2 : ContDiffOn ℝ 2 θ (Ioo 0 ε) :=
    ((hsol.1.2.pow 2).sub contDiffOn_const).sub (hsol.2.1.2.pow 2)
  have hθ0 : θ 0 = 0 := by
    simp only [θ, effectivePotentialUV_apply, hsol.2.2.2.2.2.1, hsol.2.2.2.2.2.2.2.1]
    norm_num
  have hθ'0 : derivWithin θ (Ici 0) 0 = 0 := by
    have hu_d : HasDerivWithinAt u 0 (Ico 0 ε) 0 := by
      have hd := ((hsol.1.1.differentiableOn one_ne_zero) 0 (left_mem_Ico.mpr hε)).hasDerivWithinAt
      rwa [derivWithin_Ico_eq_derivWithin_Ici u hε, hsol.2.2.2.2.2.2.1] at hd
    have hv_d : HasDerivWithinAt v β (Ico 0 ε) 0 := by
      have hd := ((hsol.2.1.1.differentiableOn one_ne_zero) 0
        (left_mem_Ico.mpr hε)).hasDerivWithinAt
      rwa [derivWithin_Ico_eq_derivWithin_Ici v hε, hsol.2.2.2.2.2.2.2.2] at hd
    have hθ_d : HasDerivWithinAt θ 0 (Ico 0 ε) 0 := by
      have h1 := ((hu_d.fun_pow 2).sub_const 1).fun_sub (hv_d.fun_pow 2)
      change HasDerivWithinAt θ _ (Ico 0 ε) 0 at h1
      convert h1 using 1
      rw [hsol.2.2.2.2.2.1, hsol.2.2.2.2.2.2.2.1]
      ring
    rw [← derivWithin_Ico_eq_derivWithin_Ici θ hε]
    exact hθ_d.derivWithin ((uniqueDiffOn_Ico 0 ε) 0 (left_mem_Ico.mpr hε))
  have hθ_ode : ∀ x ∈ Ioo 0 ε,
      deriv (deriv θ) x = j_x * (6 * Real.sqrt (θ x) + 2 / Real.sqrt (θ x) - 4 * γ) := by
    have hdθ : ∀ y ∈ Ioo 0 ε, deriv θ y = 2 * u y * deriv u y - 2 * v y * deriv v y := by
      intro y hy
      obtain ⟨hu1, _⟩ := hasDerivAt_of_contDiffOn_two hsol.1.2 hy
      obtain ⟨hv1, _⟩ := hasDerivAt_of_contDiffOn_two hsol.2.1.2 hy
      exact (hasDerivAt_theta hu1 hv1).deriv
    intro x hx
    obtain ⟨hu1, hu2⟩ := hasDerivAt_of_contDiffOn_two hsol.1.2 hx
    obtain ⟨hv1, hv2⟩ := hasDerivAt_of_contDiffOn_two hsol.2.1.2 hx
    have h2 : HasDerivAt (fun y ↦ 2 * u y * deriv u y - 2 * v y * deriv v y)
        (2 * deriv u x ^ 2 + 2 * u x * deriv (deriv u) x -
          (2 * deriv v x ^ 2 + 2 * v x * deriv (deriv v) x)) x := by
      have hmul_u := (hu1.const_mul 2).mul hu2
      have hmul_v := (hv1.const_mul 2).mul hv2
      convert hmul_u.fun_sub hmul_v using 1
      ring
    have heq : (fun y ↦ 2 * u y * deriv u y - 2 * v y * deriv v y) =ᶠ[nhds x] deriv θ := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact (hdθ y hy).symm
    have hddθ : deriv (deriv θ) x =
        2 * (deriv u x ^ 2 - deriv v x ^ 2) +
          2 * (u x * deriv (deriv u) x - v x * deriv (deriv v) x) := by
      have h' := (h2.congr_of_eventuallyEq heq.symm).deriv
      linarith
    have hvel := vel_sq_diff_eq hε hsol x hx
    have hθ_pos : 0 < θ x := hsol.2.2.1 x hx
    have hsq_ne : Real.sqrt (θ x) ≠ 0 := (Real.sqrt_pos.mpr hθ_pos).ne'
    have hsq_sq : Real.sqrt (θ x) ^ 2 = θ x := Real.sq_sqrt hθ_pos.le
    have huv_diff : u x ^ 2 - v x ^ 2 = θ x + 1 := by
      simp only [θ, effectivePotentialUV_apply]
      ring
    have hu'' : deriv (deriv u) x = j_x * u x / Real.sqrt (θ x) := hsol.2.2.2.1 x hx
    have hv'' : deriv (deriv v) x = j_x * v x / Real.sqrt (θ x) := hsol.2.2.2.2.1 x hx
    rw [hddθ, hvel, hu'', hv'']
    dsimp only [γ]
    have htarget :
        2 * (2 * j_x * Real.sqrt (θ x) - β ^ 2) * Real.sqrt (θ x) +
            2 * (u x * (j_x * u x) - v x * (j_x * v x)) =
          j_x * (6 * Real.sqrt (θ x) ^ 2 + 2) - 2 * β ^ 2 * Real.sqrt (θ x) := by
      calc
        2 * (2 * j_x * Real.sqrt (θ x) - β ^ 2) * Real.sqrt (θ x) +
            2 * (u x * (j_x * u x) - v x * (j_x * v x))
          = 4 * j_x * Real.sqrt (θ x) ^ 2 - 2 * β ^ 2 * Real.sqrt (θ x) +
              2 * j_x * (u x ^ 2 - v x ^ 2) := by ring
        _ = 4 * j_x * θ x - 2 * β ^ 2 * Real.sqrt (θ x) + 2 * j_x * (θ x + 1) := by
              rw [hsq_sq, huv_diff]
        _ = 6 * j_x * θ x + 2 * j_x - 2 * β ^ 2 * Real.sqrt (θ x) := by ring
        _ = 6 * j_x * Real.sqrt (θ x) ^ 2 + 2 * j_x - 2 * β ^ 2 * Real.sqrt (θ x) := by
              rw [hsq_sq]
        _ = j_x * (6 * Real.sqrt (θ x) ^ 2 + 2) - 2 * β ^ 2 * Real.sqrt (θ x) := by ring
    field_simp [hsq_ne, hj]
    linarith [htarget]
  have hθ_first : ∀ x ∈ Ioo 0 ε,
      deriv θ x ^ 2 =
        8 * j_x * θ x ^ (3 / 2 : ℝ) - 4 * β ^ 2 * θ x + 8 * j_x * Real.sqrt (θ x) := by
    let H : ℝ → ℝ := fun x ↦
      derivWithin θ (Ico 0 ε) x ^ 2 -
        (8 * j_x * θ x ^ (3 / 2 : ℝ) - 4 * β ^ 2 * θ x + 8 * j_x * Real.sqrt (θ x))
    have hH_cont : ContinuousOn H (Ico 0 ε) := by
      have hpow : ContinuousOn (fun x ↦ θ x ^ (3 / 2 : ℝ)) (Ico 0 ε) :=
        hθ_c1.continuousOn.rpow_const (fun _ _ ↦ Or.inr (by norm_num))
      exact ((continuousOn_derivWithin_Ico hθ_c1).pow 2).sub
        (((continuousOn_const.mul hpow).sub (continuousOn_const.mul hθ_c1.continuousOn)).add
          (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn hθ_c1.continuousOn)))
    have hH_deriv : ∀ x ∈ Ioo 0 ε, HasDerivAt H 0 x := by
      intro x hx
      obtain ⟨hθ1, hθ2⟩ := hasDerivAt_of_contDiffOn_two hθ_c2 hx
      have hθ_pos : 0 < θ x := hsol.2.2.1 x hx
      have hsq_ne : Real.sqrt (θ x) ≠ 0 := (Real.sqrt_pos.mpr hθ_pos).ne'
      have hpow_d : HasDerivAt (fun y ↦ θ y ^ (3 / 2 : ℝ))
          (deriv θ x * (3 / 2 : ℝ) * θ x ^ (3 / 2 - 1 : ℝ)) x :=
        hθ1.rpow_const (Or.inl hθ_pos.ne')
      have hsqrt_d : HasDerivAt (fun y ↦ Real.sqrt (θ y))
          (deriv θ x / (2 * Real.sqrt (θ x))) x :=
        hθ1.sqrt hθ_pos.ne'
      have hH0 : HasDerivAt
          (fun y ↦ deriv θ y ^ 2 -
            (8 * j_x * θ y ^ (3 / 2 : ℝ) - 4 * β ^ 2 * θ y + 8 * j_x * Real.sqrt (θ y)))
          (2 * deriv θ x * deriv (deriv θ) x -
            (8 * j_x * (deriv θ x * (3 / 2 : ℝ) * θ x ^ (3 / 2 - 1 : ℝ)) -
              4 * β ^ 2 * deriv θ x + 8 * j_x * (deriv θ x / (2 * Real.sqrt (θ x))))) x := by
        have hsub := (hθ2.fun_pow 2).sub
          (((hpow_d.const_mul (8 * j_x)).sub (hθ1.const_mul (4 * β ^ 2))).add
            (hsqrt_d.const_mul (8 * j_x)))
        convert hsub using 1
        ring
      have hrpow_half : θ x ^ (3 / 2 - 1 : ℝ) = Real.sqrt (θ x) := by
        have hhalf : (3 / 2 - 1 : ℝ) = 1 / 2 := by norm_num
        rw [hhalf, ← Real.sqrt_eq_rpow]
      have hval : 2 * deriv θ x * deriv (deriv θ) x -
          (8 * j_x * (deriv θ x * (3 / 2 : ℝ) * θ x ^ (3 / 2 - 1 : ℝ)) -
            4 * β ^ 2 * deriv θ x + 8 * j_x * (deriv θ x / (2 * Real.sqrt (θ x)))) = 0 := by
        rw [hθ_ode x hx, hrpow_half]
        dsimp only [γ]
        field_simp [hsq_ne, hj]
        ring
      rw [hval] at hH0
      have heq : (fun y ↦ deriv θ y ^ 2 -
            (8 * j_x * θ y ^ (3 / 2 : ℝ) - 4 * β ^ 2 * θ y +
              8 * j_x * Real.sqrt (θ y))) =ᶠ[nhds x] H := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
        dsimp only [H]
        rw [derivWithin_Ico_eqOn_Ioo θ hy]
      exact hH0.congr_of_eventuallyEq heq.symm
    have hconst := const_on_Ico_of_deriv_eq_zero hH_cont hH_deriv
    intro x hx
    have hHx := hconst x hx
    have hH0 : H 0 = 0 := by
      dsimp only [H]
      rw [derivWithin_Ico_eq_derivWithin_Ici θ hε, hθ'0, hθ0]
      norm_num
    have hHx' : H x = deriv θ x ^ 2 -
        (8 * j_x * θ x ^ (3 / 2 : ℝ) - 4 * β ^ 2 * θ x + 8 * j_x * Real.sqrt (θ x)) := by
      dsimp only [H]
      rw [derivWithin_Ico_eqOn_Ioo θ hx]
    linarith
  exact ⟨⟨hθ_c1, hθ_c2⟩, ⟨hθ0, hθ'0, hsol.2.2.1⟩, hθ_ode, hθ_first⟩

end Papers.arxiv_2505_02155

end
