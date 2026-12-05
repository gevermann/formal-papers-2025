module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Placidi, Anil Misra, Gabriele La
   Valle, Casey Rodriguez, "Revised identification of strain gradient elastic parameters",
   arXiv:2506.14932 (v1), https://arxiv.org/abs/2506.14932. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_14932.StrainEnergy
public import PaperLib.Analysis.Elasticity.WalpoleProjector

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Identification of the 2D Isotropic Case

Section 5 (`arXiv:2506.14932v1`) over `EuclideanSpace ℝ (Fin 2)` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations
- `iso2DKeta`, `iso2DKtau`, `stiffnessC2D`, `stiffnessM2D`, `stiffnessD2D`, `stiffnessC2D_eq_kron`,
  `stiffnessC2D_eq_isotropicElasticity`, `isIsotropicTensor_stiffnessC2D`, `stiffnessC2D_groups`,
  `stiffnessC2D_zero_others`, `stiffnessC2D_classification`, `stiffnessM2D_eq_zero`.
- `lameLambda2D`, `lameMu2D`, `young2DOfLame`, `poisson2DOfLame`, `young2D`, `poisson2D`,
  `kBarEtaOfYoungPoisson2D`, `kBarTauOfYoungPoisson2D`, and `_eq`/`_of_inv` identities.
- `d2D_1`..`d2D_6`, `d2D_1_young`..`d2D_6_young`, `stiffnessD2D_eq_kron`,
  `stiffnessD2D_group1`..`group6`, `stiffnessD2D_zero_others`, `stiffnessD2D_classification`,
  `d2D_1_young_eq`..`d2D_6_young_eq`, `nonvacuity_isotropic2D`.

## Source correspondence
- `ZAMM_correction_paper_am.tex` lines 441–556 (Section 5).
-/

public section

namespace Papers.arxiv_2506_14932

open MeasureTheory

/-! ### Isotropic 2D Stiffness Functions and Elastic Constants -/

/-- Isotropic 2D constant normal stiffness `k_η(c) = kBarEta / (2 * π)` on `S¹`. -/
noncomputable def iso2DKeta (kBarEta : ℝ) (_ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  kBarEta / (2 * Real.pi)
theorem iso2DKeta_def (kE : ℝ) : iso2DKeta kE = fun _ ↦ kE / (2 * Real.pi) := by rfl
@[simp, grind =] theorem iso2DKeta_apply (kBarEta : ℝ) (c : EuclideanSpace ℝ (Fin 2)) :
    iso2DKeta kBarEta c = kBarEta / (2 * Real.pi) := by rfl
/-- Isotropic 2D constant tangent stiffness `k_τ(c) = kBarTau / (2 * π)` on `S¹`. -/
noncomputable def iso2DKtau (kBarTau : ℝ) (_ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  kBarTau / (2 * Real.pi)
theorem iso2DKtau_def (kT : ℝ) : iso2DKtau kT = fun _ ↦ kT / (2 * Real.pi) := by rfl
@[simp, grind =] theorem iso2DKtau_apply (kBarTau : ℝ) (c : EuclideanSpace ℝ (Fin 2)) :
    iso2DKtau kBarTau c = kBarTau / (2 * Real.pi) := by rfl

/-- Isotropic 2D fourth-order first-gradient stiffness tensor `ℂ`. -/
noncomputable def stiffnessC2D (kBarEta kBarTau L : ℝ) : Elasticity.FourthOrderTensor (Fin 2) :=
  stiffnessC (iso2DKeta kBarEta) (iso2DKtau kBarTau) L
theorem stiffnessC2D_def (kE kT L : ℝ) :
    stiffnessC2D kE kT L = stiffnessC (iso2DKeta kE) (iso2DKtau kT) L := by rfl
@[simp, grind =] theorem stiffnessC2D_apply (kBarEta kBarTau L : ℝ) (a b i j : Fin 2) :
    stiffnessC2D kBarEta kBarTau L a b i j =
      stiffnessC (iso2DKeta kBarEta) (iso2DKtau kBarTau) L a b i j := by rfl
/-- Isotropic 2D fifth-order coupling stiffness tensor `𝕄`. -/
noncomputable def stiffnessM2D (kBarEta kBarTau L : ℝ) :
    Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ :=
  stiffnessM (iso2DKeta kBarEta) (iso2DKtau kBarTau) L
theorem stiffnessM2D_def (kE kT L : ℝ) :
    stiffnessM2D kE kT L = stiffnessM (iso2DKeta kE) (iso2DKtau kT) L := by rfl
@[simp, grind =] theorem stiffnessM2D_apply (kBarEta kBarTau L : ℝ) (a b i j h : Fin 2) :
    stiffnessM2D kBarEta kBarTau L a b i j h =
      stiffnessM (iso2DKeta kBarEta) (iso2DKtau kBarTau) L a b i j h := by rfl
/-- Isotropic 2D sixth-order second-gradient stiffness tensor `𝔻`. -/
noncomputable def stiffnessD2D (kBarEta kBarTau L : ℝ) :
    Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ :=
  stiffnessD (iso2DKeta kBarEta) (iso2DKtau kBarTau) L
theorem stiffnessD2D_def (kE kT L : ℝ) :
    stiffnessD2D kE kT L = stiffnessD (iso2DKeta kE) (iso2DKtau kT) L := by rfl
@[simp, grind =] theorem stiffnessD2D_apply (kBarEta kBarTau L : ℝ) (a b c' i j h : Fin 2) :
    stiffnessD2D kBarEta kBarTau L a b c' i j h =
      stiffnessD (iso2DKeta kBarEta) (iso2DKtau kBarTau) L a b c' i j h := by rfl

/-- First 2D Lamé parameter `λ = (1 / 8) * L ^ 2 * (kBarEta - 4 * kBarTau)`. -/
noncomputable def lameLambda2D (kBarEta kBarTau L : ℝ) : ℝ :=
  (1 / 8 : ℝ) * L ^ 2 * (kBarEta - 4 * kBarTau)
theorem lameLambda2D_def : lameLambda2D = fun a b L ↦ (1 / 8 : ℝ) * L ^ 2 * (a - 4 * b) := by rfl
@[simp, grind =] theorem lameLambda2D_apply (kBarEta kBarTau L : ℝ) :
    lameLambda2D kBarEta kBarTau L = (1 / 8 : ℝ) * L ^ 2 * (kBarEta - 4 * kBarTau) := by rfl
/-- Second 2D Lamé parameter `μ = (1 / 8) * L ^ 2 * (kBarEta + 4 * kBarTau)`. -/
noncomputable def lameMu2D (kBarEta kBarTau L : ℝ) : ℝ :=
  (1 / 8 : ℝ) * L ^ 2 * (kBarEta + 4 * kBarTau)
theorem lameMu2D_def : lameMu2D = fun a b L ↦ (1 / 8 : ℝ) * L ^ 2 * (a + 4 * b) := by rfl
@[simp, grind =] theorem lameMu2D_apply (kBarEta kBarTau L : ℝ) :
    lameMu2D kBarEta kBarTau L = (1 / 8 : ℝ) * L ^ 2 * (kBarEta + 4 * kBarTau) := by rfl
/-- 2D Young's modulus expressed in terms of Lamé parameters `λ` and `μ`. -/
noncomputable def young2DOfLame (lam mu : ℝ) : ℝ := 4 * mu * (lam + mu) / (lam + 2 * mu)
theorem young2DOfLame_def : young2DOfLame = fun l m ↦ 4 * m * (l + m) / (l + 2 * m) := by rfl
@[simp, grind =] theorem young2DOfLame_apply (lam mu : ℝ) :
    young2DOfLame lam mu = 4 * mu * (lam + mu) / (lam + 2 * mu) := by rfl
/-- 2D Poisson's ratio expressed in terms of Lamé parameters `λ` and `μ`. -/
noncomputable def poisson2DOfLame (lam mu : ℝ) : ℝ := lam / (lam + 2 * mu)
theorem poisson2DOfLame_def : poisson2DOfLame = fun lam mu ↦ lam / (lam + 2 * mu) := by rfl
@[simp, grind =] theorem poisson2DOfLame_apply (lam mu : ℝ) :
    poisson2DOfLame lam mu = lam / (lam + 2 * mu) := by rfl
/-- 2D Young's modulus `Y_2D` in terms of `kBarEta`, `kBarTau`, and `L`. -/
noncomputable def young2D (kBarEta kBarTau L : ℝ) : ℝ :=
  L ^ 2 * kBarEta * (kBarEta + 4 * kBarTau) / (3 * kBarEta + 4 * kBarTau)
theorem young2D_def : young2D = fun a b L ↦ L ^ 2 * a * (a + 4 * b) / (3 * a + 4 * b) := by rfl
@[simp, grind =] theorem young2D_apply (kBarEta kBarTau L : ℝ) :
    young2D kBarEta kBarTau L =
      L ^ 2 * kBarEta * (kBarEta + 4 * kBarTau) / (3 * kBarEta + 4 * kBarTau) := by rfl
/-- 2D Poisson's ratio `ν_2D` in terms of `kBarEta` and `kBarTau`. -/
noncomputable def poisson2D (kBarEta kBarTau _ : ℝ) : ℝ :=
  (kBarEta - 4 * kBarTau) / (3 * kBarEta + 4 * kBarTau)
theorem poisson2D_def : poisson2D = fun kE kT _ ↦ (kE - 4 * kT) / (3 * kE + 4 * kT) := by rfl
@[simp, grind =] theorem poisson2D_apply (kBarEta kBarTau L : ℝ) :
    poisson2D kBarEta kBarTau L = (kBarEta - 4 * kBarTau) / (3 * kBarEta + 4 * kBarTau) := by rfl
/-- Integrated 2D normal stiffness `kBarEta` inverted from `Y_2D`, `ν_2D`, and `L`. -/
noncomputable def kBarEtaOfYoungPoisson2D (Y nu L : ℝ) : ℝ := -(2 * Y) / (L ^ 2 * (nu - 1))
theorem kBarEtaOfYoungPoisson2D_def :
    kBarEtaOfYoungPoisson2D = fun Y nu L ↦ -(2 * Y) / (L ^ 2 * (nu - 1)) := by rfl
@[simp, grind =] theorem kBarEtaOfYoungPoisson2D_apply (Y nu L : ℝ) :
    kBarEtaOfYoungPoisson2D Y nu L = -(2 * Y) / (L ^ 2 * (nu - 1)) := by rfl
/-- Integrated 2D tangent stiffness `kBarTau` inverted from `Y_2D`, `ν_2D`, and `L`. -/
noncomputable def kBarTauOfYoungPoisson2D (Y nu L : ℝ) : ℝ :=
  (3 * nu - 1) * Y / (2 * L ^ 2 * (nu ^ 2 - 1))
theorem kBarTauOfYoungPoisson2D_def :
    kBarTauOfYoungPoisson2D = fun Y nu L ↦ (3 * nu - 1) * Y / (2 * L ^ 2 * (nu ^ 2 - 1)) := by rfl
@[simp, grind =] theorem kBarTauOfYoungPoisson2D_apply (Y nu L : ℝ) :
    kBarTauOfYoungPoisson2D Y nu L = (3 * nu - 1) * Y / (2 * L ^ 2 * (nu ^ 2 - 1)) := by rfl

/-! ### 2D Strain-Gradient Stiffness Group Constants -/

/-- First 2D strain-gradient stiffness constant `d_1` in `(kBarEta, kBarTau, L)`. -/
noncomputable def d2D_1 (kBarEta kBarTau L : ℝ) : ℝ := (L ^ 4 / 256) * (5 * kBarEta + 4 * kBarTau)
theorem d2D_1_def : d2D_1 = fun kE kT L ↦ (L ^ 4 / 256) * (5 * kE + 4 * kT) := by rfl
@[simp, grind =] theorem d2D_1_apply (kBarEta kBarTau L : ℝ) :
    d2D_1 kBarEta kBarTau L = (L ^ 4 / 256) * (5 * kBarEta + 4 * kBarTau) := by rfl
/-- Second 2D strain-gradient stiffness constant `d_2` in `(kBarEta, kBarTau, L)`. -/
noncomputable def d2D_2 (kBarEta kBarTau L : ℝ) : ℝ := (L ^ 4 / 256) * (kBarEta + 4 * kBarTau)
theorem d2D_2_def : d2D_2 = fun kE kT L ↦ (L ^ 4 / 256) * (kE + 4 * kT) := by rfl
@[simp, grind =] theorem d2D_2_apply (kBarEta kBarTau L : ℝ) :
    d2D_2 kBarEta kBarTau L = (L ^ 4 / 256) * (kBarEta + 4 * kBarTau) := by rfl
/-- Third 2D strain-gradient stiffness constant `d_3` in `(kBarEta, kBarTau, L)`. -/
noncomputable def d2D_3 (kBarEta kBarTau L : ℝ) : ℝ := (L ^ 4 / 256) * (kBarEta - 12 * kBarTau)
theorem d2D_3_def : d2D_3 = fun kE kT L ↦ (L ^ 4 / 256) * (kE - 12 * kT) := by rfl
@[simp, grind =] theorem d2D_3_apply (kBarEta kBarTau L : ℝ) :
    d2D_3 kBarEta kBarTau L = (L ^ 4 / 256) * (kBarEta - 12 * kBarTau) := by rfl
/-- Fourth 2D strain-gradient stiffness constant `d_4` in `(kBarEta, kBarTau, L)`. -/
noncomputable def d2D_4 (kBarEta kBarTau L : ℝ) : ℝ := (L ^ 4 / 256) * (kBarEta + 52 * kBarTau)
theorem d2D_4_def : d2D_4 = fun kE kT L ↦ (L ^ 4 / 256) * (kE + 52 * kT) := by rfl
@[simp, grind =] theorem d2D_4_apply (kBarEta kBarTau L : ℝ) :
    d2D_4 kBarEta kBarTau L = (L ^ 4 / 256) * (kBarEta + 52 * kBarTau) := by rfl
/-- Fifth 2D strain-gradient stiffness constant `d_5` in `(kBarEta, kBarTau, L)`. -/
noncomputable def d2D_5 (kBarEta kBarTau L : ℝ) : ℝ := (L ^ 4 / 256) * (kBarEta - 28 * kBarTau)
theorem d2D_5_def : d2D_5 = fun kE kT L ↦ (L ^ 4 / 256) * (kE - 28 * kT) := by rfl
@[simp, grind =] theorem d2D_5_apply (kBarEta kBarTau L : ℝ) :
    d2D_5 kBarEta kBarTau L = (L ^ 4 / 256) * (kBarEta - 28 * kBarTau) := by rfl
/-- Sixth 2D strain-gradient stiffness constant `d_6` in `(kBarEta, kBarTau, L)`. -/
noncomputable def d2D_6 (kBarEta kBarTau L : ℝ) : ℝ := (L ^ 4 / 256) * (kBarEta + 20 * kBarTau)
theorem d2D_6_def : d2D_6 = fun kE kT L ↦ (L ^ 4 / 256) * (kE + 20 * kT) := by rfl
@[simp, grind =] theorem d2D_6_apply (kBarEta kBarTau L : ℝ) :
    d2D_6 kBarEta kBarTau L = (L ^ 4 / 256) * (kBarEta + 20 * kBarTau) := by rfl

/-- First 2D strain-gradient constant `d_1` expressed in `(Y_2D, ν_2D, L)`. -/
noncomputable def d2D_1_young (Y nu L : ℝ) : ℝ := L ^ 2 * (3 + nu) * Y / (64 * (1 - nu ^ 2))
theorem d2D_1_young_def :
    d2D_1_young = fun Y nu L ↦ L ^ 2 * (3 + nu) * Y / (64 * (1 - nu ^ 2)) := by rfl
@[simp, grind =] theorem d2D_1_young_apply (Y nu L : ℝ) :
    d2D_1_young Y nu L = L ^ 2 * (3 + nu) * Y / (64 * (1 - nu ^ 2)) := by rfl
/-- Second 2D strain-gradient constant `d_2` expressed in `(Y_2D, ν_2D, L)`. -/
noncomputable def d2D_2_young (Y nu L : ℝ) : ℝ := L ^ 2 * Y / (64 * (nu + 1))
theorem d2D_2_young_def : d2D_2_young = fun Y nu L ↦ L ^ 2 * Y / (64 * (nu + 1)) := by rfl
@[simp, grind =] theorem d2D_2_young_apply (Y nu L : ℝ) :
    d2D_2_young Y nu L = L ^ 2 * Y / (64 * (nu + 1)) := by rfl
/-- Third 2D strain-gradient constant `d_3` expressed in `(Y_2D, ν_2D, L)`. -/
noncomputable def d2D_3_young (Y nu L : ℝ) : ℝ := L ^ 2 * (1 - 5 * nu) * Y / (64 * (nu ^ 2 - 1))
theorem d2D_3_young_def :
    d2D_3_young = fun Y nu L ↦ L ^ 2 * (1 - 5 * nu) * Y / (64 * (nu ^ 2 - 1)) := by rfl
@[simp, grind =] theorem d2D_3_young_apply (Y nu L : ℝ) :
    d2D_3_young Y nu L = L ^ 2 * (1 - 5 * nu) * Y / (64 * (nu ^ 2 - 1)) := by rfl
/-- Fourth 2D strain-gradient constant `d_4` expressed in `(Y_2D, ν_2D, L)`. -/
noncomputable def d2D_4_young (Y nu L : ℝ) : ℝ := L ^ 2 * (19 * nu - 7) * Y / (64 * (nu ^ 2 - 1))
theorem d2D_4_young_def :
    d2D_4_young = fun Y nu L ↦ L ^ 2 * (19 * nu - 7) * Y / (64 * (nu ^ 2 - 1)) := by rfl
@[simp, grind =] theorem d2D_4_young_apply (Y nu L : ℝ) :
    d2D_4_young Y nu L = L ^ 2 * (19 * nu - 7) * Y / (64 * (nu ^ 2 - 1)) := by rfl
/-- Fifth 2D strain-gradient constant `d_5` expressed in `(Y_2D, ν_2D, L)`. -/
noncomputable def d2D_5_young (Y nu L : ℝ) : ℝ := L ^ 2 * (3 - 11 * nu) * Y / (64 * (nu ^ 2 - 1))
theorem d2D_5_young_def :
    d2D_5_young = fun Y nu L ↦ L ^ 2 * (3 - 11 * nu) * Y / (64 * (nu ^ 2 - 1)) := by rfl
@[simp, grind =] theorem d2D_5_young_apply (Y nu L : ℝ) :
    d2D_5_young Y nu L = L ^ 2 * (3 - 11 * nu) * Y / (64 * (nu ^ 2 - 1)) := by rfl
/-- Sixth 2D strain-gradient constant `d_6` expressed in `(Y_2D, ν_2D, L)`. -/
noncomputable def d2D_6_young (Y nu L : ℝ) : ℝ := L ^ 2 * (7 * nu - 3) * Y / (64 * (nu ^ 2 - 1))
theorem d2D_6_young_def :
    d2D_6_young = fun Y nu L ↦ L ^ 2 * (7 * nu - 3) * Y / (64 * (nu ^ 2 - 1)) := by rfl
@[simp, grind =] theorem d2D_6_young_apply (Y nu L : ℝ) :
    d2D_6_young Y nu L = L ^ 2 * (7 * nu - 3) * Y / (64 * (nu ^ 2 - 1)) := by rfl

/-! ### Closed-Form 2D Stiffness Tensors `ℂ`, `𝕄`, and Elastic Constants -/

private lemma cont2 (i : Fin 2) : Continuous (fun c : EuclideanSpace ℝ (Fin 2) ↦ c i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
private abbrev IO2 (f : EuclideanSpace ℝ (Fin 2) → ℝ) (v : ℝ) : Prop :=
  IntegrableOn f (Metric.sphere 0 1) μHE[1] ∧
    ∫ c in Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, f c ∂μHE[1] = v
private lemma int2_2 (a b : Fin 2) : IO2 (fun c ↦ c a * c b) (Real.pi * kron a b) :=
  ⟨integrableOn_sphere_of_continuousOn ((cont2 a).mul (cont2 b)).continuousOn,
    integral_sphere_fin_two_prod_two a b⟩
private lemma int2_3 (a b e : Fin 2) : IO2 (fun c ↦ c a * c b * c e) 0 :=
  ⟨integrableOn_sphere_of_continuousOn (((cont2 a).mul (cont2 b)).mul (cont2 e)).continuousOn,
    integral_sphere_prod_three_eq_zero (d := 2) a b e⟩
private lemma int2_4 (a b e f : Fin 2) : IO2 (fun c ↦ c a * c b * c e * c f)
    ((Real.pi / 4) * (kron a b * kron e f + kron a e * kron b f + kron a f * kron b e)) :=
  ⟨integrableOn_sphere_of_continuousOn
      ((((cont2 a).mul (cont2 b)).mul (cont2 e)).mul (cont2 f)).continuousOn,
    integral_sphere_fin_two_prod_four a b e f⟩
private lemma int2_lin3 {f₁ f₂ f₃ : EuclideanSpace ℝ (Fin 2) → ℝ} {v₁ v₂ v₃ : ℝ}
    (h₁ : IO2 f₁ v₁) (h₂ : IO2 f₂ v₂) (h₃ : IO2 f₃ v₃) (c₁ c₂ c₃ : ℝ) :
    IO2 (fun c ↦ c₁ * f₁ c + c₂ * f₂ c + c₃ * f₃ c) (c₁ * v₁ + c₂ * v₂ + c₃ * v₃) := by
  have hi₁ := h₁.1.const_mul c₁; have hi₂ := h₂.1.const_mul c₂; have hi₃ := h₃.1.const_mul c₃
  have h12 : IntegrableOn (fun c ↦ c₁ * f₁ c + c₂ * f₂ c) (Metric.sphere 0 1) μHE[1] := hi₁.add hi₂
  exact ⟨h12.add hi₃, by
    rw [show (fun c ↦ c₁ * f₁ c + c₂ * f₂ c + c₃ * f₃ c) =
        (fun c ↦ (c₁ * f₁ c + c₂ * f₂ c) + c₃ * f₃ c) from rfl,
      integral_add h12 hi₃, integral_add hi₁ hi₂, integral_const_mul, integral_const_mul,
      integral_const_mul, h₁.2, h₂.2, h₃.2]⟩

/-- Closed-form Kronecker formula for the 2D isotropic first-gradient stiffness `ℂ_{abij}`. -/
theorem stiffnessC2D_eq_kron (kBarEta kBarTau L : ℝ) (a b i j : Fin 2) :
    stiffnessC2D kBarEta kBarTau L a b i j =
      (1 / 8 : ℝ) * L ^ 2 *
        ((kBarEta - 4 * kBarTau) * (kron a b * kron i j) +
          (kBarEta + 4 * kBarTau) * (kron a i * kron b j + kron a j * kron b i)) := by
  let ke := kBarEta / (2 * Real.pi); let kt := kBarTau / (2 * Real.pi)
  have hB := int2_lin3 (int2_4 i j a b) (int2_2 b j) (int2_2 b i)
    (ke - 4 * kt) (kt * kron i a) (kt * kron j a)
  have hC := int2_lin3 hB (int2_2 a j) (int2_2 a i) 1 (kt * kron i b) (kt * kron j b)
  rw [stiffnessC2D_apply, stiffnessC_apply, show (2 : ℕ) - 1 = 1 from rfl,
    (setIntegral_congr_fun Metric.isClosed_sphere.measurableSet ?_).trans hC.2,
    kron_comm i a, kron_comm j a, kron_comm i b, kron_comm j b]
  · dsimp only [ke, kt]; field_simp [Real.pi_ne_zero]; ring
  · exact fun c _ ↦ by simp only [iso2DKeta_apply, iso2DKtau_apply, ke, kt]; ring

/-- Walpole isotropic representation of the 2D first-gradient stiffness tensor `ℂ`. -/
theorem stiffnessC2D_eq_isotropicElasticity (kBarEta kBarTau L : ℝ) :
    stiffnessC2D kBarEta kBarTau L =
      Elasticity.isotropicElasticity
        (lameLambda2D kBarEta kBarTau L + lameMu2D kBarEta kBarTau L)
        (lameMu2D kBarEta kBarTau L) := by
  funext a b i j
  rw [stiffnessC2D_eq_kron, Elasticity.isotropicElasticity_def, Elasticity.isotropicTensor_apply,
    Elasticity.sphericalProjector_apply, Elasticity.deviatoricProjector_apply,
    Elasticity.symmIdentity_apply, Elasticity.sphericalProjector_apply, lameLambda2D_apply,
    lameMu2D_apply, Fintype.card_fin]
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;> simp [kron_apply] <;> ring

/-- `stiffnessC2D` belongs to the Walpole isotropic span `Elasticity.IsIsotropicTensor`. -/
theorem isIsotropicTensor_stiffnessC2D (kBarEta kBarTau L : ℝ) :
    Elasticity.IsIsotropicTensor (stiffnessC2D kBarEta kBarTau L) := by
  rw [stiffnessC2D_eq_isotropicElasticity]
  exact Elasticity.isIsotropicTensor_isotropicElasticity _ _

/-- The three nonzero component groups of the 2D isotropic first-gradient tensor `ℂ`. -/
theorem stiffnessC2D_groups (kBarEta kBarTau L : ℝ) :
    (stiffnessC2D kBarEta kBarTau L 0 0 0 0 = (1 / 8 : ℝ) * L ^ 2 * (3 * kBarEta + 4 * kBarTau) ∧
      stiffnessC2D kBarEta kBarTau L 1 1 1 1 = (1 / 8 : ℝ) * L ^ 2 * (3 * kBarEta + 4 * kBarTau)) ∧
    (stiffnessC2D kBarEta kBarTau L 0 0 1 1 = (1 / 8 : ℝ) * L ^ 2 * (kBarEta - 4 * kBarTau) ∧
      stiffnessC2D kBarEta kBarTau L 1 1 0 0 = (1 / 8 : ℝ) * L ^ 2 * (kBarEta - 4 * kBarTau)) ∧
    (stiffnessC2D kBarEta kBarTau L 0 1 0 1 = (1 / 8 : ℝ) * L ^ 2 * (kBarEta + 4 * kBarTau) ∧
      stiffnessC2D kBarEta kBarTau L 0 1 1 0 = (1 / 8 : ℝ) * L ^ 2 * (kBarEta + 4 * kBarTau) ∧
      stiffnessC2D kBarEta kBarTau L 1 0 0 1 = (1 / 8 : ℝ) * L ^ 2 * (kBarEta + 4 * kBarTau) ∧
      stiffnessC2D kBarEta kBarTau L 1 0 1 0 = (1 / 8 : ℝ) * L ^ 2 * (kBarEta + 4 * kBarTau)) := by
  simp only [stiffnessC2D_eq_kron, kron_apply, ↓reduceIte,
    show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide]
  refine ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩, ⟨by ring, by ring, by ring, by ring⟩⟩

/-- All remaining 8 components of `stiffnessC2D` (odd index multiplicity) vanish. -/
theorem stiffnessC2D_zero_others (kBarEta kBarTau L : ℝ) (a b i j : Fin 2)
    (h : (a.val + b.val + i.val + j.val) % 2 = 1) :
    stiffnessC2D kBarEta kBarTau L a b i j = 0 := by
  rw [stiffnessC2D_eq_kron]
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;> simp_all [kron_apply]

/-- Complete 16-component classification of `stiffnessC2D`. -/
theorem stiffnessC2D_classification (kBarEta kBarTau L : ℝ) (a b i j : Fin 2) :
    ((a.val + b.val + i.val + j.val) % 2 = 1 ∧
      stiffnessC2D kBarEta kBarTau L a b i j = 0) ∨
    ((a = b ∧ i = j ∧ a = i) ∧
      stiffnessC2D kBarEta kBarTau L a b i j = (1 / 8 : ℝ) * L ^ 2 * (3 * kBarEta + 4 * kBarTau)) ∨
    ((a = b ∧ i = j ∧ a ≠ i) ∧
      stiffnessC2D kBarEta kBarTau L a b i j = (1 / 8 : ℝ) * L ^ 2 * (kBarEta - 4 * kBarTau)) ∨
    (((a = i ∧ b = j ∧ a ≠ b) ∨ (a = j ∧ b = i ∧ a ≠ b)) ∧
      stiffnessC2D kBarEta kBarTau L a b i j = (1 / 8 : ℝ) * L ^ 2 * (kBarEta + 4 * kBarTau)) := by
  have hg := stiffnessC2D_groups kBarEta kBarTau L
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;> first
    | exact Or.inl ⟨rfl, stiffnessC2D_zero_others kBarEta kBarTau L _ _ _ _ rfl⟩
    | exact Or.inr (Or.inl ⟨⟨rfl, rfl, rfl⟩, by first | exact hg.1.1 | exact hg.1.2⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨⟨rfl, rfl, by decide⟩,
        by first | exact hg.2.1.1 | exact hg.2.1.2⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨Or.inl ⟨rfl, rfl, by decide⟩,
        by first | exact hg.2.2.1 | exact hg.2.2.2.2.2⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨Or.inr ⟨rfl, rfl, by decide⟩,
        by first | exact hg.2.2.2.1 | exact hg.2.2.2.2.1⟩))

/-- Every component of the fifth-order 2D isotropic coupling stiffness `𝕄` vanishes. -/
theorem stiffnessM2D_eq_zero (kBarEta kBarTau L : ℝ) (a b i j h : Fin 2) :
    stiffnessM2D kBarEta kBarTau L a b i j h = 0 := by
  let ke := kBarEta / (2 * Real.pi); let kt := kBarTau / (2 * Real.pi)
  have h5 : IO2 (fun c ↦ c a * c b * c i * c j * c h) 0 :=
    ⟨integrableOn_sphere_of_continuousOn (((((cont2 a).mul (cont2 b)).mul (cont2 i)).mul
      (cont2 j)).mul (cont2 h)).continuousOn,
      integral_sphere_prod_five_eq_zero (d := 2) a b i j h⟩
  have ha := int2_lin3 (int2_3 b h j) (int2_3 b h i) (int2_3 b j i)
    (2 * kt * kron i a) (2 * kt * kron j a) (-(2 * kt * kron h a))
  have hb := int2_lin3 (int2_3 a h j) (int2_3 a h i) (int2_3 a j i)
    (2 * kt * kron i b) (2 * kt * kron j b) (-(2 * kt * kron h b))
  have hM := int2_lin3 h5 ha hb (ke - 4 * kt) 1 1
  rw [stiffnessM2D_apply, stiffnessM_apply, show (2 : ℕ) - 1 = 1 from rfl,
    (setIntegral_congr_fun Metric.isClosed_sphere.measurableSet ?_).trans hM.2]
  · ring
  · exact fun c _ ↦ by simp only [iso2DKeta_apply, iso2DKtau_apply, ke, kt]; ring

/-! ### 2D Lamé Parameters, Young's Modulus, Poisson's Ratio, and Inversion -/

/-- Identification of the first 2D Lamé parameter `λ = ℂ_{1122}` (0-based `0 0 1 1`). -/
theorem lameLambda2D_eq (kBarEta kBarTau L : ℝ) :
    lameLambda2D kBarEta kBarTau L = stiffnessC2D kBarEta kBarTau L 0 0 1 1 := by
  rw [(stiffnessC2D_groups kBarEta kBarTau L).2.1.1, lameLambda2D_apply]
/-- Identification of the 2D shear modulus `μ = ℂ_{1212} = (1 / 2) (ℂ_{1111} - ℂ_{1122})`. -/
theorem lameMu2D_eq (kBarEta kBarTau L : ℝ) :
    lameMu2D kBarEta kBarTau L = stiffnessC2D kBarEta kBarTau L 0 1 0 1 ∧
      lameMu2D kBarEta kBarTau L = (1 / 2 : ℝ) *
        (stiffnessC2D kBarEta kBarTau L 0 0 0 0 - stiffnessC2D kBarEta kBarTau L 0 0 1 1) := by
  have hg := stiffnessC2D_groups kBarEta kBarTau L
  rw [hg.2.2.1, hg.1.1, hg.2.1.1, lameMu2D_apply]; exact ⟨rfl, by ring⟩
private lemma lame_den_ne_zero {kE kT L : ℝ} (hL : L ≠ 0) (hk : 3 * kE + 4 * kT ≠ 0) :
    lameLambda2D kE kT L + 2 * lameMu2D kE kT L ≠ 0 := by
  simp only [lameLambda2D_apply, lameMu2D_apply]
  exact fun h ↦ mul_ne_zero (pow_ne_zero 2 hL) hk (by linarith)
/-- Expression of `Y_2D` from `lameLambda2D` and `lameMu2D`. -/
theorem young2DOfLame_eq (kBarEta kBarTau L : ℝ) (hL : L ≠ 0)
    (hk : 3 * kBarEta + 4 * kBarTau ≠ 0) :
    young2DOfLame (lameLambda2D kBarEta kBarTau L) (lameMu2D kBarEta kBarTau L) =
      young2D kBarEta kBarTau L := by
  have hden := lame_den_ne_zero hL hk
  simp only [young2DOfLame_apply, lameLambda2D_apply, lameMu2D_apply, young2D_apply]
  field_simp [hden, hk]; ring
/-- Expression of `ν_2D` from `lameLambda2D` and `lameMu2D`. -/
theorem poisson2DOfLame_eq (kBarEta kBarTau L : ℝ) (hL : L ≠ 0)
    (hk : 3 * kBarEta + 4 * kBarTau ≠ 0) :
    poisson2DOfLame (lameLambda2D kBarEta kBarTau L) (lameMu2D kBarEta kBarTau L) =
      poisson2D kBarEta kBarTau L := by
  have hden := lame_den_ne_zero hL hk
  simp only [poisson2DOfLame_apply, lameLambda2D_apply, lameMu2D_apply, poisson2D_apply]
  field_simp [hden, hk]; ring

/-- Left-inverse identity for `kBarEta` in terms of `young2D` and `poisson2D`. -/
theorem kBarEtaOfYoungPoisson2D_eq (kBarEta kBarTau L : ℝ) (hL : L ≠ 0)
    (hk1 : 3 * kBarEta + 4 * kBarTau ≠ 0) (hk2 : kBarEta + 4 * kBarTau ≠ 0) :
    kBarEtaOfYoungPoisson2D (young2D kBarEta kBarTau L) (poisson2D kBarEta kBarTau L) L =
      kBarEta := by
  have hsub : poisson2D kBarEta kBarTau L - 1 =
      -(2 * (kBarEta + 4 * kBarTau)) / (3 * kBarEta + 4 * kBarTau) := by
    rw [poisson2D_apply, ← div_self hk1, ← sub_div]; ring
  rw [kBarEtaOfYoungPoisson2D_apply, div_eq_iff (mul_ne_zero (pow_ne_zero 2 hL) (by
      rw [hsub]; exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (by norm_num) hk2)) hk1)),
    young2D_apply, hsub]; simp only [div_eq_mul_inv]; ring
/-- Left-inverse identity for `kBarTau` in terms of `young2D` and `poisson2D`. -/
theorem kBarTauOfYoungPoisson2D_eq (kBarEta kBarTau L : ℝ) (hL : L ≠ 0)
    (hk1 : 3 * kBarEta + 4 * kBarTau ≠ 0) (hk2 : kBarEta + 4 * kBarTau ≠ 0) (hk0 : kBarEta ≠ 0) :
    kBarTauOfYoungPoisson2D (young2D kBarEta kBarTau L) (poisson2D kBarEta kBarTau L) L =
      kBarTau := by
  have hsq : poisson2D kBarEta kBarTau L ^ 2 - 1 =
      -(8 * kBarEta * (kBarEta + 4 * kBarTau)) / (3 * kBarEta + 4 * kBarTau) ^ 2 := by
    rw [poisson2D_apply, div_pow, ← div_self (pow_ne_zero 2 hk1), ← sub_div]; ring
  have h3 : 3 * poisson2D kBarEta kBarTau L - 1 = (-16 * kBarTau) / (3 * kBarEta + 4 * kBarTau) :=
    by rw [poisson2D_apply, mul_div_assoc', ← div_self hk1, ← sub_div]; ring
  rw [kBarTauOfYoungPoisson2D_apply, div_eq_iff (mul_ne_zero (mul_ne_zero (by norm_num)
      (pow_ne_zero 2 hL)) (by rw [hsq]; exact div_ne_zero (neg_ne_zero.mpr
        (mul_ne_zero (mul_ne_zero (by norm_num) hk0) hk2)) (pow_ne_zero 2 hk1))),
    h3, young2D_apply, hsq]; simp only [div_eq_mul_inv, ← inv_pow]; ring

private lemma inv_den_props {nu L : ℝ} (hL : L ≠ 0) (hnu1 : nu ≠ 1) (hnu2 : nu ≠ -1) :
    nu - 1 ≠ 0 ∧ nu + 1 ≠ 0 ∧ nu ^ 2 - 1 ≠ 0 ∧ 1 - nu ^ 2 ≠ 0 ∧ L ^ 2 * (nu ^ 2 - 1) ≠ 0 := by
  have h1 : nu - 1 ≠ 0 := sub_ne_zero.mpr hnu1
  have h2 : nu + 1 ≠ 0 := fun h ↦ hnu2 (by linarith)
  have hsq : nu ^ 2 - 1 ≠ 0 := fun h ↦ mul_ne_zero h1 h2 (by linarith)
  exact ⟨h1, h2, hsq, fun h ↦ hsq (by linarith), mul_ne_zero (pow_ne_zero 2 hL) hsq⟩
private lemma inv_lin_comb {Y nu L : ℝ} (hL : L ≠ 0) (hnu1 : nu ≠ 1) (hnu2 : nu ≠ -1) :
    3 * kBarEtaOfYoungPoisson2D Y nu L + 4 * kBarTauOfYoungPoisson2D Y nu L =
      -(8 * Y) / (L ^ 2 * (nu ^ 2 - 1)) ∧
    kBarEtaOfYoungPoisson2D Y nu L + 4 * kBarTauOfYoungPoisson2D Y nu L =
      4 * Y / (L ^ 2 * (nu + 1)) ∧
    kBarEtaOfYoungPoisson2D Y nu L - 4 * kBarTauOfYoungPoisson2D Y nu L =
      -(8 * nu * Y) / (L ^ 2 * (nu ^ 2 - 1)) := by
  obtain ⟨h1, h2, hsq, _, _⟩ := inv_den_props hL hnu1 hnu2
  simp only [kBarEtaOfYoungPoisson2D_apply, kBarTauOfYoungPoisson2D_apply]
  refine ⟨by field_simp [hL, h1, hsq]; ring, by field_simp [hL, h1, h2, hsq]; ring,
    by field_simp [hL, h1, hsq]; ring⟩
/-- Right-inverse recovering `Y` from `(kBarEtaOfYoungPoisson2D, kBarTauOfYoungPoisson2D)`. -/
theorem young2D_of_inv (Y nu L : ℝ) (hL : L ≠ 0) (hnu1 : nu ≠ 1) (hnu2 : nu ≠ -1) (hY : Y ≠ 0) :
    young2D (kBarEtaOfYoungPoisson2D Y nu L) (kBarTauOfYoungPoisson2D Y nu L) L = Y := by
  obtain ⟨h1, h2, _, _, hLsq⟩ := inv_den_props hL hnu1 hnu2
  obtain ⟨h3, hadd, _⟩ := inv_lin_comb hL hnu1 hnu2 (Y := Y)
  rw [young2D_apply, hadd, h3, kBarEtaOfYoungPoisson2D_apply]
  field_simp [hL, h1, h2, hLsq, hY]; ring
/-- Right-inverse recovering `ν` from `(kBarEtaOfYoungPoisson2D, kBarTauOfYoungPoisson2D)`. -/
theorem poisson2D_of_inv (Y nu L : ℝ) (hL : L ≠ 0) (hnu1 : nu ≠ 1) (hnu2 : nu ≠ -1) (hY : Y ≠ 0) :
    poisson2D (kBarEtaOfYoungPoisson2D Y nu L) (kBarTauOfYoungPoisson2D Y nu L) L = nu := by
  obtain ⟨_, _, _, _, hLsq⟩ := inv_den_props hL hnu1 hnu2
  obtain ⟨h3, _, hsub⟩ := inv_lin_comb hL hnu1 hnu2 (Y := Y)
  rw [poisson2D_apply, hsub, h3]; field_simp [hLsq, hY]

/-! ### Sixth-Order 2D Stiffness `𝔻` Classification and Young–Poisson Forms -/

/-- Closed-form Kronecker formula for the 2D isotropic second-gradient stiffness `𝔻_{abc'ijh}`. -/
theorem stiffnessD2D_eq_kron (kBarEta kBarTau L : ℝ) (a b c' i j h : Fin 2) :
    stiffnessD2D kBarEta kBarTau L a b c' i j h =
      (L ^ 4 / 768) * ((kBarEta - 4 * kBarTau) * kronPair6 i j h a b c' +
        24 * kBarTau *
          (kron i a * (kron c' b * kron h j + kron c' h * kron b j + kron c' j * kron b h) +
           kron j a * (kron c' b * kron h i + kron c' h * kron b i + kron c' i * kron b h) -
           kron h a * (kron c' b * kron j i + kron c' j * kron b i + kron c' i * kron b j) +
           kron i b * (kron c' a * kron h j + kron c' h * kron a j + kron c' j * kron a h) +
           kron j b * (kron c' a * kron h i + kron c' h * kron a i + kron c' i * kron a h) -
           kron h b * (kron c' a * kron j i + kron c' j * kron a i + kron c' i * kron a j) -
           kron i c' * (kron b a * kron h j + kron b h * kron a j + kron b j * kron a h) -
           kron j c' * (kron b a * kron h i + kron b h * kron a i + kron b i * kron a h) +
           kron h c' * (kron b a * kron j i + kron b j * kron a i + kron b i * kron a j))) := by
  let ke := kBarEta / (2 * Real.pi); let kt := kBarTau / (2 * Real.pi)
  have h6 : IO2 (fun c ↦ c i * c j * c h * c a * c b * c c')
      ((Real.pi / 24) * kronPair6 i j h a b c') :=
    ⟨integrableOn_sphere_of_continuousOn ((((((cont2 i).mul (cont2 j)).mul (cont2 h)).mul
      (cont2 a)).mul (cont2 b)).mul (cont2 c')).continuousOn,
      integral_sphere_fin_two_prod_six i j h a b c'⟩
  have hA := int2_lin3 (int2_4 c' b h j) (int2_4 c' b h i) (int2_4 c' b j i)
    (4 * kt * kron i a) (4 * kt * kron j a) (-(4 * kt * kron h a))
  have hB := int2_lin3 (int2_4 c' a h j) (int2_4 c' a h i) (int2_4 c' a j i)
    (4 * kt * kron i b) (4 * kt * kron j b) (-(4 * kt * kron h b))
  have hC := int2_lin3 (int2_4 b a h j) (int2_4 b a h i) (int2_4 b a j i)
    (4 * kt * kron i c') (4 * kt * kron j c') (-(4 * kt * kron h c'))
  have hD := int2_lin3 h6 hA hB (ke - 4 * kt) 1 1
  rw [stiffnessD2D_apply, stiffnessD_apply, show (2 : ℕ) - 1 = 1 from rfl,
    (setIntegral_congr_fun Metric.isClosed_sphere.measurableSet ?_).trans
      ((integral_sub hD.1 hC.1).trans (congrArg₂ (· - ·) hD.2 hC.2))]
  · dsimp only [ke, kt]; field_simp [Real.pi_ne_zero]; ring
  · exact fun c _ ↦ by simp only [iso2DKeta_apply, iso2DKtau_apply, ke, kt]; ring

private def kronZ (i j : Fin 2) : ℤ := if i = j then 1 else 0
private def kp4Z (a b c d : Fin 2) : ℤ :=
  kronZ a b * kronZ c d + kronZ a c * kronZ b d + kronZ a d * kronZ b c
private def kp6Z (a b c d e f : Fin 2) : ℤ :=
  kronZ a b * kp4Z c d e f + kronZ a c * kp4Z b d e f + kronZ a d * kp4Z b c e f +
    kronZ a e * kp4Z b c d f + kronZ a f * kp4Z b c d e
private def dTauZ (a b c' i j h : Fin 2) : ℤ :=
  kronZ i a * kp4Z c' b h j + kronZ j a * kp4Z c' b h i - kronZ h a * kp4Z c' b j i +
    kronZ i b * kp4Z c' a h j + kronZ j b * kp4Z c' a h i - kronZ h b * kp4Z c' a j i -
    kronZ i c' * kp4Z b a h j - kronZ j c' * kp4Z b a h i + kronZ h c' * kp4Z b a j i
private def d2DKind (a b c' i j h : Fin 2) : ℕ :=
  if (a.val + b.val + c'.val + i.val + j.val + h.val) % 2 = 1 then 0
  else if a = b ∧ i = j ∧ c' = h then if a = i then if a = c' then 1 else 4 else 3
  else if a ≠ b ∧ i ≠ j ∧ c' = h then 6
  else if (a = b ∧ c' = a ∧ i ≠ j ∧ h ≠ a) ∨ (a ≠ b ∧ i = j ∧ h = i ∧ c' ≠ i) then 2 else 5

private lemma d2D_kron_poly_eq (a b c' i j h : Fin 2) :
    kp6Z i j h a b c' = 3 * (match d2DKind a b c' i j h with
        | 1 => (5 : ℤ) | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 1 | 6 => 1 | _ => 0) ∧
    24 * dTauZ a b c' i j h - 4 * kp6Z i j h a b c' = 3 * (match d2DKind a b c' i j h with
        | 1 => (4 : ℤ) | 2 => 4 | 3 => -12 | 4 => 52 | 5 => -28 | 6 => 20 | _ => 0) := by
  fin_cases a <;> fin_cases b <;> fin_cases c' <;> fin_cases i <;> fin_cases j <;>
    fin_cases h <;> decide
private lemma d2DKind_spec (a b c' i j h : Fin 2) :
    (d2DKind a b c' i j h = 0 ↔ (a.val + b.val + c'.val + i.val + j.val + h.val) % 2 = 1) ∧
    (d2DKind a b c' i j h = 1 ↔ a = b ∧ i = j ∧ c' = h ∧ a = i ∧ a = c') ∧
    (d2DKind a b c' i j h = 2 ↔
      (a = b ∧ c' = a ∧ i ≠ j ∧ h ≠ a) ∨ (a ≠ b ∧ i = j ∧ h = i ∧ c' ≠ i)) ∧
    (d2DKind a b c' i j h = 3 ↔ a = b ∧ i = j ∧ c' = h ∧ a ≠ i) ∧
    (d2DKind a b c' i j h = 4 ↔ a = b ∧ i = j ∧ c' = h ∧ a = i ∧ a ≠ c') ∧
    (d2DKind a b c' i j h = 5 ↔
      (a = b ∧ h = a ∧ i ≠ j ∧ c' ≠ a) ∨ (a ≠ b ∧ i = j ∧ c' = i ∧ h ≠ i)) ∧
    (d2DKind a b c' i j h = 6 ↔ a ≠ b ∧ i ≠ j ∧ c' = h) := by
  fin_cases a <;> fin_cases b <;> fin_cases c' <;> fin_cases i <;> fin_cases j <;>
    fin_cases h <;> decide
private lemma kron_cast (x y : Fin 2) : kron x y = (kronZ x y : ℝ) := by
  fin_cases x <;> fin_cases y <;> simp [kron_apply, kronZ]
private lemma kp4_cast (a b c d : Fin 2) :
    kron a b * kron c d + kron a c * kron b d + kron a d * kron b c = ((kp4Z a b c d : ℤ) : ℝ) := by
  simp only [kp4Z, kron_cast]; push_cast; ring
private lemma kp6_cast (a b c d e f : Fin 2) :
    kronPair6 a b c d e f = (kp6Z a b c d e f : ℝ) := by
  simp only [kronPair6_apply, kp6Z, kp4Z, kron_cast]; push_cast; ring
private lemma dTau_cast (a b c' i j h : Fin 2) :
    (kronZ i a : ℝ) * kp4Z c' b h j + (kronZ j a : ℝ) * kp4Z c' b h i -
      (kronZ h a : ℝ) * kp4Z c' b j i + (kronZ i b : ℝ) * kp4Z c' a h j +
      (kronZ j b : ℝ) * kp4Z c' a h i - (kronZ h b : ℝ) * kp4Z c' a j i -
      (kronZ i c' : ℝ) * kp4Z b a h j - (kronZ j c' : ℝ) * kp4Z b a h i +
      (kronZ h c' : ℝ) * kp4Z b a j i = (dTauZ a b c' i j h : ℝ) := by
  simp only [dTauZ]; push_cast; ring

private lemma stiffnessD2D_eq_match (kBarEta kBarTau L : ℝ) (a b c' i j h : Fin 2) :
    stiffnessD2D kBarEta kBarTau L a b c' i j h =
      match d2DKind a b c' i j h with
      | 1 => d2D_1 kBarEta kBarTau L | 2 => d2D_2 kBarEta kBarTau L
      | 3 => d2D_3 kBarEta kBarTau L | 4 => d2D_4 kBarEta kBarTau L
      | 5 => d2D_5 kBarEta kBarTau L | 6 => d2D_6 kBarEta kBarTau L | _ => 0 := by
  have hp := d2D_kron_poly_eq a b c' i j h
  have hp1 := congrArg (Int.cast (R := ℝ)) hp.1; have hp2 := congrArg (Int.cast (R := ℝ)) hp.2
  push_cast at hp1 hp2
  rw [stiffnessD2D_eq_kron, kp6_cast]; simp only [kp4_cast]; simp only [kron_cast]
  rw [dTau_cast, show (L ^ 4 / 768) * ((kBarEta - 4 * kBarTau) * (kp6Z i j h a b c' : ℝ) +
        24 * kBarTau * (dTauZ a b c' i j h : ℝ)) = (L ^ 4 / 768) * (kBarEta *
        (kp6Z i j h a b c' : ℝ) + kBarTau * (24 * (dTauZ a b c' i j h : ℝ) -
        4 * (kp6Z i j h a b c' : ℝ))) from by ring, hp2, hp1]
  have hrange : d2DKind a b c' i j h < 7 := by dsimp only [d2DKind]; split_ifs <;> omega
  interval_cases d2DKind a b c' i j h <;>
    simp [d2D_1_apply, d2D_2_apply, d2D_3_apply, d2D_4_apply, d2D_5_apply, d2D_6_apply] <;> ring

/-- Group 1 components of 2D `stiffnessD2D` (`111111, 222222`). -/
theorem stiffnessD2D_group1 (kBarEta kBarTau L : ℝ) :
    stiffnessD2D kBarEta kBarTau L 0 0 0 0 0 0 = d2D_1 kBarEta kBarTau L ∧
    stiffnessD2D kBarEta kBarTau L 1 1 1 1 1 1 = d2D_1 kBarEta kBarTau L := by
  simp only [stiffnessD2D_eq_match]; exact ⟨rfl, rfl⟩
/-- Group 2 components of 2D `stiffnessD2D` (`111122 .. 222211`). -/
theorem stiffnessD2D_group2 (kBarEta kBarTau L : ℝ) :
    stiffnessD2D kBarEta kBarTau L 0 0 0 0 1 1 = d2D_2 kBarEta kBarTau L ∧
    stiffnessD2D kBarEta kBarTau L 0 0 0 1 0 1 = d2D_2 kBarEta kBarTau L ∧
    stiffnessD2D kBarEta kBarTau L 0 1 0 1 1 1 = d2D_2 kBarEta kBarTau L ∧
    stiffnessD2D kBarEta kBarTau L 0 1 1 0 0 0 = d2D_2 kBarEta kBarTau L ∧
    stiffnessD2D kBarEta kBarTau L 1 0 0 1 1 1 = d2D_2 kBarEta kBarTau L ∧
    stiffnessD2D kBarEta kBarTau L 1 0 1 0 0 0 = d2D_2 kBarEta kBarTau L ∧
    stiffnessD2D kBarEta kBarTau L 1 1 1 0 1 0 = d2D_2 kBarEta kBarTau L ∧
    stiffnessD2D kBarEta kBarTau L 1 1 1 1 0 0 = d2D_2 kBarEta kBarTau L := by
  simp only [stiffnessD2D_eq_match]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
/-- Group 3 components of 2D `stiffnessD2D` (`111221, 112222, 221111, 222112`). -/
theorem stiffnessD2D_group3 (kBarEta kBarTau L : ℝ) :
    stiffnessD2D kBarEta kBarTau L 0 0 0 1 1 0 = d2D_3 kBarEta kBarTau L ∧
    stiffnessD2D kBarEta kBarTau L 0 0 1 1 1 1 = d2D_3 kBarEta kBarTau L ∧
    stiffnessD2D kBarEta kBarTau L 1 1 0 0 0 0 = d2D_3 kBarEta kBarTau L ∧
    stiffnessD2D kBarEta kBarTau L 1 1 1 0 0 1 = d2D_3 kBarEta kBarTau L := by
  simp only [stiffnessD2D_eq_match]; exact ⟨rfl, rfl, rfl, rfl⟩
/-- Group 4 components of 2D `stiffnessD2D` (`112112, 221221`). -/
theorem stiffnessD2D_group4 (kBarEta kBarTau L : ℝ) :
    stiffnessD2D kBarEta kBarTau L 0 0 1 0 0 1 = d2D_4 kBarEta kBarTau L ∧
    stiffnessD2D kBarEta kBarTau L 1 1 0 1 1 0 = d2D_4 kBarEta kBarTau L := by
  simp only [stiffnessD2D_eq_match]; exact ⟨rfl, rfl⟩
/-- Group 5 components of 2D `stiffnessD2D` (`112121 .. 221212`). -/
theorem stiffnessD2D_group5 (kBarEta kBarTau L : ℝ) :
    stiffnessD2D kBarEta kBarTau L 0 0 1 0 1 0 = d2D_5 kBarEta kBarTau L ∧
    stiffnessD2D kBarEta kBarTau L 0 0 1 1 0 0 = d2D_5 kBarEta kBarTau L ∧
    stiffnessD2D kBarEta kBarTau L 0 1 0 0 0 1 = d2D_5 kBarEta kBarTau L ∧
    stiffnessD2D kBarEta kBarTau L 0 1 1 1 1 0 = d2D_5 kBarEta kBarTau L ∧
    stiffnessD2D kBarEta kBarTau L 1 0 0 0 0 1 = d2D_5 kBarEta kBarTau L ∧
    stiffnessD2D kBarEta kBarTau L 1 0 1 1 1 0 = d2D_5 kBarEta kBarTau L ∧
    stiffnessD2D kBarEta kBarTau L 1 1 0 0 1 1 = d2D_5 kBarEta kBarTau L ∧
    stiffnessD2D kBarEta kBarTau L 1 1 0 1 0 1 = d2D_5 kBarEta kBarTau L := by
  simp only [stiffnessD2D_eq_match]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
/-- Group 6 components of 2D `stiffnessD2D` (`121121 .. 212212`). -/
theorem stiffnessD2D_group6 (kBarEta kBarTau L : ℝ) :
    stiffnessD2D kBarEta kBarTau L 0 1 0 0 1 0 = d2D_6 kBarEta kBarTau L ∧
    stiffnessD2D kBarEta kBarTau L 0 1 0 1 0 0 = d2D_6 kBarEta kBarTau L ∧
    stiffnessD2D kBarEta kBarTau L 0 1 1 0 1 1 = d2D_6 kBarEta kBarTau L ∧
    stiffnessD2D kBarEta kBarTau L 0 1 1 1 0 1 = d2D_6 kBarEta kBarTau L ∧
    stiffnessD2D kBarEta kBarTau L 1 0 0 0 1 0 = d2D_6 kBarEta kBarTau L ∧
    stiffnessD2D kBarEta kBarTau L 1 0 0 1 0 0 = d2D_6 kBarEta kBarTau L ∧
    stiffnessD2D kBarEta kBarTau L 1 0 1 0 1 1 = d2D_6 kBarEta kBarTau L ∧
    stiffnessD2D kBarEta kBarTau L 1 0 1 1 0 1 = d2D_6 kBarEta kBarTau L := by
  simp only [stiffnessD2D_eq_match]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- All remaining 32 components of `stiffnessD2D` (odd index multiplicity) vanish. -/
theorem stiffnessD2D_zero_others (kBarEta kBarTau L : ℝ) (a b c' i j h : Fin 2)
    (hodd : (a.val + b.val + c'.val + i.val + j.val + h.val) % 2 = 1) :
    stiffnessD2D kBarEta kBarTau L a b c' i j h = 0 := by
  rw [stiffnessD2D_eq_match, (d2DKind_spec a b c' i j h).1.mpr hodd]; rfl

/-- Complete 64-component classification of the 2D isotropic second-gradient tensor `𝔻`. -/
theorem stiffnessD2D_classification (kBarEta kBarTau L : ℝ) (a b c' i j h : Fin 2) :
    ((a.val + b.val + c'.val + i.val + j.val + h.val) % 2 = 1 ∧
      stiffnessD2D kBarEta kBarTau L a b c' i j h = 0) ∨
    ((a = b ∧ i = j ∧ c' = h ∧ a = i ∧ a = c') ∧
      stiffnessD2D kBarEta kBarTau L a b c' i j h = d2D_1 kBarEta kBarTau L) ∨
    (((a = b ∧ c' = a ∧ i ≠ j ∧ h ≠ a) ∨ (a ≠ b ∧ i = j ∧ h = i ∧ c' ≠ i)) ∧
      stiffnessD2D kBarEta kBarTau L a b c' i j h = d2D_2 kBarEta kBarTau L) ∨
    ((a = b ∧ i = j ∧ c' = h ∧ a ≠ i) ∧
      stiffnessD2D kBarEta kBarTau L a b c' i j h = d2D_3 kBarEta kBarTau L) ∨
    ((a = b ∧ i = j ∧ c' = h ∧ a = i ∧ a ≠ c') ∧
      stiffnessD2D kBarEta kBarTau L a b c' i j h = d2D_4 kBarEta kBarTau L) ∨
    (((a = b ∧ h = a ∧ i ≠ j ∧ c' ≠ a) ∨ (a ≠ b ∧ i = j ∧ c' = i ∧ h ≠ i)) ∧
      stiffnessD2D kBarEta kBarTau L a b c' i j h = d2D_5 kBarEta kBarTau L) ∨
    ((a ≠ b ∧ i ≠ j ∧ c' = h) ∧
      stiffnessD2D kBarEta kBarTau L a b c' i j h = d2D_6 kBarEta kBarTau L) := by
  have hs := d2DKind_spec a b c' i j h
  have hm := stiffnessD2D_eq_match kBarEta kBarTau L a b c' i j h
  obtain hk | hk | hk | hk | hk | hk | hk :
      d2DKind a b c' i j h = 0 ∨ d2DKind a b c' i j h = 1 ∨ d2DKind a b c' i j h = 2 ∨
      d2DKind a b c' i j h = 3 ∨ d2DKind a b c' i j h = 4 ∨ d2DKind a b c' i j h = 5 ∨
      d2DKind a b c' i j h = 6 := by dsimp only [d2DKind]; split_ifs <;> omega
  · exact Or.inl ⟨hs.1.mp hk, by simpa [hk] using hm⟩
  · exact Or.inr (Or.inl ⟨hs.2.1.mp hk, by simpa [hk] using hm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hs.2.2.1.mp hk, by simpa [hk] using hm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hs.2.2.2.1.mp hk, by simpa [hk] using hm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hs.2.2.2.2.1.mp hk, by simpa [hk] using hm⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hs.2.2.2.2.2.1.mp hk,
      by simpa [hk] using hm⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hs.2.2.2.2.2.2.mp hk,
      by simpa [hk] using hm⟩)))))

/-- Young–Poisson formula for `d_1`. -/
theorem d2D_1_young_eq (Y nu L : ℝ) (hL : L ≠ 0) (hnu1 : nu ≠ 1) (hnu2 : nu ≠ -1) :
    d2D_1 (kBarEtaOfYoungPoisson2D Y nu L) (kBarTauOfYoungPoisson2D Y nu L) L =
      d2D_1_young Y nu L := by
  obtain ⟨h1, _, hsq, h1msq, _⟩ := inv_den_props hL hnu1 hnu2
  rw [d2D_1_apply, kBarEtaOfYoungPoisson2D_apply, kBarTauOfYoungPoisson2D_apply, d2D_1_young_apply]
  field_simp [hL, h1, hsq, h1msq]; ring
/-- Young–Poisson formula for `d_2`. -/
theorem d2D_2_young_eq (Y nu L : ℝ) (hL : L ≠ 0) (hnu1 : nu ≠ 1) (hnu2 : nu ≠ -1) :
    d2D_2 (kBarEtaOfYoungPoisson2D Y nu L) (kBarTauOfYoungPoisson2D Y nu L) L =
      d2D_2_young Y nu L := by
  obtain ⟨h1, h2, hsq, _, _⟩ := inv_den_props hL hnu1 hnu2
  rw [d2D_2_apply, kBarEtaOfYoungPoisson2D_apply, kBarTauOfYoungPoisson2D_apply, d2D_2_young_apply]
  field_simp [hL, h1, h2, hsq]; ring
/-- Young–Poisson formula for `d_3`. -/
theorem d2D_3_young_eq (Y nu L : ℝ) (hL : L ≠ 0) (hnu1 : nu ≠ 1) (hnu2 : nu ≠ -1) :
    d2D_3 (kBarEtaOfYoungPoisson2D Y nu L) (kBarTauOfYoungPoisson2D Y nu L) L =
      d2D_3_young Y nu L := by
  obtain ⟨h1, _, hsq, _, _⟩ := inv_den_props hL hnu1 hnu2
  rw [d2D_3_apply, kBarEtaOfYoungPoisson2D_apply, kBarTauOfYoungPoisson2D_apply, d2D_3_young_apply]
  field_simp [hL, h1, hsq]; ring
/-- Young–Poisson formula for `d_4`. -/
theorem d2D_4_young_eq (Y nu L : ℝ) (hL : L ≠ 0) (hnu1 : nu ≠ 1) (hnu2 : nu ≠ -1) :
    d2D_4 (kBarEtaOfYoungPoisson2D Y nu L) (kBarTauOfYoungPoisson2D Y nu L) L =
      d2D_4_young Y nu L := by
  obtain ⟨h1, _, hsq, _, _⟩ := inv_den_props hL hnu1 hnu2
  rw [d2D_4_apply, kBarEtaOfYoungPoisson2D_apply, kBarTauOfYoungPoisson2D_apply, d2D_4_young_apply]
  field_simp [hL, h1, hsq]; ring
/-- Young–Poisson formula for `d_5`. -/
theorem d2D_5_young_eq (Y nu L : ℝ) (hL : L ≠ 0) (hnu1 : nu ≠ 1) (hnu2 : nu ≠ -1) :
    d2D_5 (kBarEtaOfYoungPoisson2D Y nu L) (kBarTauOfYoungPoisson2D Y nu L) L =
      d2D_5_young Y nu L := by
  obtain ⟨h1, _, hsq, _, _⟩ := inv_den_props hL hnu1 hnu2
  rw [d2D_5_apply, kBarEtaOfYoungPoisson2D_apply, kBarTauOfYoungPoisson2D_apply, d2D_5_young_apply]
  field_simp [hL, h1, hsq]; ring
/-- Young–Poisson formula for `d_6`. -/
theorem d2D_6_young_eq (Y nu L : ℝ) (hL : L ≠ 0) (hnu1 : nu ≠ 1) (hnu2 : nu ≠ -1) :
    d2D_6 (kBarEtaOfYoungPoisson2D Y nu L) (kBarTauOfYoungPoisson2D Y nu L) L =
      d2D_6_young Y nu L := by
  obtain ⟨h1, _, hsq, _, _⟩ := inv_den_props hL hnu1 hnu2
  rw [d2D_6_apply, kBarEtaOfYoungPoisson2D_apply, kBarTauOfYoungPoisson2D_apply, d2D_6_young_apply]
  field_simp [hL, h1, hsq]; ring

/-! ### Non-Vacuity Witness for Section 5 -/

/-- Concrete non-vacuity witness for Section 5 at `kBarEta = 4`, `kBarTau = 1 / 2`, `L = 1`. -/
theorem nonvacuity_isotropic2D :
    (3 * (4 : ℝ) + 4 * (1 / 2 : ℝ) ≠ 0) ∧ ((4 : ℝ) + 4 * (1 / 2 : ℝ) ≠ 0) ∧
    0 < young2D 4 (1 / 2) 1 ∧ (-1 < poisson2D 4 (1 / 2) 1 ∧ poisson2D 4 (1 / 2) 1 < 1) ∧
    kBarEtaOfYoungPoisson2D (young2D 4 (1 / 2) 1) (poisson2D 4 (1 / 2) 1) 1 = 4 ∧
    kBarTauOfYoungPoisson2D (young2D 4 (1 / 2) 1) (poisson2D 4 (1 / 2) 1) 1 = 1 / 2 ∧
    young2D (kBarEtaOfYoungPoisson2D (12 / 7) (1 / 7) 1)
      (kBarTauOfYoungPoisson2D (12 / 7) (1 / 7) 1) 1 = 12 / 7 ∧
    poisson2D (kBarEtaOfYoungPoisson2D (12 / 7) (1 / 7) 1)
      (kBarTauOfYoungPoisson2D (12 / 7) (1 / 7) 1) 1 = 1 / 7 ∧
    Elasticity.IsIsotropicTensor (stiffnessC2D 4 (1 / 2) 1) ∧
    stiffnessM2D 4 (1 / 2) 1 0 0 0 0 0 = 0 ∧
    stiffnessD2D 4 (1 / 2) 1 0 0 0 0 0 0 = d2D_1_young (12 / 7) (1 / 7) 1 ∧
    stiffnessD2D 4 (1 / 2) 1 0 0 0 0 1 1 = d2D_2_young (12 / 7) (1 / 7) 1 ∧
    stiffnessD2D 4 (1 / 2) 1 0 0 0 1 1 0 = d2D_3_young (12 / 7) (1 / 7) 1 ∧
    stiffnessD2D 4 (1 / 2) 1 0 0 1 0 0 1 = d2D_4_young (12 / 7) (1 / 7) 1 ∧
    stiffnessD2D 4 (1 / 2) 1 0 0 1 0 1 0 = d2D_5_young (12 / 7) (1 / 7) 1 ∧
    stiffnessD2D 4 (1 / 2) 1 0 1 0 0 1 0 = d2D_6_young (12 / 7) (1 / 7) 1 ∧
    stiffnessD2D 4 (1 / 2) 1 0 0 0 0 0 1 = 0 := by
  have hkE : kBarEtaOfYoungPoisson2D (12 / 7) (1 / 7) 1 = 4 := by
    simp only [kBarEtaOfYoungPoisson2D_apply]; norm_num
  have hkT : kBarTauOfYoungPoisson2D (12 / 7) (1 / 7) 1 = 1 / 2 := by
    simp only [kBarTauOfYoungPoisson2D_apply]; norm_num
  have h1 : (1 : ℝ) ≠ 0 := one_ne_zero; have hn1 : (1 / 7 : ℝ) ≠ 1 := by norm_num
  have hn2 : (1 / 7 : ℝ) ≠ -1 := by norm_num
  refine ⟨by norm_num, by norm_num, by simp only [young2D_apply]; norm_num,
    by simp only [poisson2D_apply]; constructor <;> norm_num,
    kBarEtaOfYoungPoisson2D_eq 4 (1 / 2) 1 h1 (by norm_num) (by norm_num),
    kBarTauOfYoungPoisson2D_eq 4 (1 / 2) 1 h1 (by norm_num) (by norm_num) (by norm_num),
    young2D_of_inv _ _ _ h1 hn1 hn2 (by norm_num), poisson2D_of_inv _ _ _ h1 hn1 hn2 (by norm_num),
    isIsotropicTensor_stiffnessC2D 4 (1 / 2) 1, stiffnessM2D_eq_zero 4 (1 / 2) 1 0 0 0 0 0,
    ?_, ?_, ?_, ?_, ?_, ?_, stiffnessD2D_zero_others 4 (1 / 2) 1 0 0 0 0 0 1 rfl⟩
  · rw [(stiffnessD2D_group1 _ _ _).1, ← hkE, ← hkT]; exact d2D_1_young_eq _ _ _ h1 hn1 hn2
  · rw [(stiffnessD2D_group2 _ _ _).1, ← hkE, ← hkT]; exact d2D_2_young_eq _ _ _ h1 hn1 hn2
  · rw [(stiffnessD2D_group3 _ _ _).1, ← hkE, ← hkT]; exact d2D_3_young_eq _ _ _ h1 hn1 hn2
  · rw [(stiffnessD2D_group4 _ _ _).1, ← hkE, ← hkT]; exact d2D_4_young_eq _ _ _ h1 hn1 hn2
  · rw [(stiffnessD2D_group5 _ _ _).1, ← hkE, ← hkT]; exact d2D_5_young_eq _ _ _ h1 hn1 hn2
  · rw [(stiffnessD2D_group6 _ _ _).1, ← hkE, ← hkT]; exact d2D_6_young_eq _ _ _ h1 hn1 hn2

end Papers.arxiv_2506_14932
