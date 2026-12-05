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

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Identification of the 3D Isotropic Case

Section 6 of Placidi, Misra, La Valle, and Rodriguez, *Revised identification of strain gradient
elastic parameters* (`arXiv:2506.14932v1`), over `EuclideanSpace ℝ (Fin 3)` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Tensors & isotropy: `iso3DKeta`, `iso3DKtau`, `stiffnessC3D`, `stiffnessM3D`, `stiffnessD3D`,
  `stiffnessC3D_eq_kron`, `stiffnessC3D_eq_isotropicElasticity`, `isIsotropicTensor_stiffnessC3D`,
  `stiffnessC3D_classification`, `stiffnessC3D_group1`–`group3`, `stiffnessC3D_others_eq_zero`,
  `stiffnessM3D_eq_zero`.
- Lamé/Young/Poisson & Errata 2–3: `lameLambda3D`, `lameMu3D`, `lameMu3DPrinted`,
  `young3DOfLamePrinted`, `young3DOfLame`, `poisson3DOfLame`, `young3D`, `poisson3D`,
  `kBarEtaOfYoungPoisson3D`, `kBarTauOfYoungPoisson3D`, `erratum_lameMu3DPrinted_ne`,
  `erratum_young3DOfLamePrinted_ne`, and inversion identities.
- Sixth-order system & Mindlin: `isotropicSixthOrder`, `c3OfFiveD`–`c7OfFiveD`,
  `isotropicSixthOrder_five_components`, `isotropicSixthOrder_five_eq_iff`, `kronPair4`,
  `stiffnessD3D_eq_kron`, `stiffnessD3D_five_eq`, `stiffnessD3D_five_young_eq`,
  `c3_3D`–`c7_3D`, `c3_3D_young`–`c7_3D_young`, `cOfFiveD_stiffnessD3D_eq`,
  `c3_3D_young_eq`–`c7_3D_young_eq`, `mindlinA1`–`mindlinA5`, `mindlinA_3D_eq`,
  `mindlinA_3D_young_eq`, `stiffnessD3D_eq_isotropicSixthOrder`, `nonvacuity_isotropic3D`.

## Source correspondence

- `ZAMM_correction_paper_am.tex` lines 557–656 (Section 6).
- Erratum 2 (`:589`): `\mu = (L^2/8)(\bar{k}_\eta + 6\bar{k}_\tau)` has denominator `8` not `15`.
- Erratum 3 (`:594`): `Y_{3D} = \mu(3\lambda + \mu)/(\lambda + 2\mu)` differs from `Y_{3D}`.
-/

public section
namespace Papers.arxiv_2506_14932
open MeasureTheory
section Isotropic3DTensors

/-- Constant 3D isotropic normal stiffness `k_η = k̄_η / (4π)`. -/
noncomputable def iso3DKeta (kη : ℝ) (_ : EuclideanSpace ℝ (Fin 3)) : ℝ := kη / (4 * Real.pi)
theorem iso3DKeta_def (kη : ℝ) : iso3DKeta kη = fun _ ↦ kη / (4 * Real.pi) := by rfl
@[simp, grind =] theorem iso3DKeta_apply (kη : ℝ) (c : EuclideanSpace ℝ (Fin 3)) :
    iso3DKeta kη c = kη / (4 * Real.pi) := by rfl
/-- Constant 3D isotropic tangent stiffness `k_τ = k̄_τ / (4π)`. -/
noncomputable def iso3DKtau (kτ : ℝ) (_ : EuclideanSpace ℝ (Fin 3)) : ℝ := kτ / (4 * Real.pi)
theorem iso3DKtau_def (kτ : ℝ) : iso3DKtau kτ = fun _ ↦ kτ / (4 * Real.pi) := by rfl
@[simp, grind =] theorem iso3DKtau_apply (kτ : ℝ) (c : EuclideanSpace ℝ (Fin 3)) :
    iso3DKtau kτ c = kτ / (4 * Real.pi) := by rfl
/-- 3D isotropic first-gradient stiffness tensor `\mathbb{C}`. -/
noncomputable def stiffnessC3D (kη kτ L : ℝ) : Elasticity.FourthOrderTensor (Fin 3) :=
  stiffnessC (iso3DKeta kη) (iso3DKtau kτ) L
theorem stiffnessC3D_def (kη kτ L : ℝ) :
    stiffnessC3D kη kτ L = stiffnessC (iso3DKeta kη) (iso3DKtau kτ) L := by rfl
@[simp, grind =] theorem stiffnessC3D_apply (kη kτ L : ℝ) (a b i j : Fin 3) :
    stiffnessC3D kη kτ L a b i j = stiffnessC (iso3DKeta kη) (iso3DKtau kτ) L a b i j := by rfl
/-- 3D isotropic coupling stiffness tensor `\mathbb{M}`. -/
noncomputable def stiffnessM3D (kη kτ L : ℝ) : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ :=
  stiffnessM (iso3DKeta kη) (iso3DKtau kτ) L
theorem stiffnessM3D_def (kη kτ L : ℝ) :
    stiffnessM3D kη kτ L = stiffnessM (iso3DKeta kη) (iso3DKtau kτ) L := by rfl
@[simp, grind =] theorem stiffnessM3D_apply (kη kτ L : ℝ) (a b i j h : Fin 3) :
    stiffnessM3D kη kτ L a b i j h =
      stiffnessM (iso3DKeta kη) (iso3DKtau kτ) L a b i j h := by rfl
/-- 3D isotropic second-gradient stiffness tensor `\mathbb{D}`. -/
noncomputable def stiffnessD3D (kη kτ L : ℝ) :
    Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ :=
  stiffnessD (iso3DKeta kη) (iso3DKtau kτ) L
theorem stiffnessD3D_def (kη kτ L : ℝ) :
    stiffnessD3D kη kτ L = stiffnessD (iso3DKeta kη) (iso3DKtau kτ) L := by rfl
@[simp, grind =] theorem stiffnessD3D_apply (kη kτ L : ℝ) (a b c' i j h : Fin 3) :
    stiffnessD3D kη kτ L a b c' i j h =
      stiffnessD (iso3DKeta kη) (iso3DKtau kτ) L a b c' i j h := by rfl

private abbrev S3Int (f : EuclideanSpace ℝ (Fin 3) → ℝ) (v : ℝ) : Prop :=
  IntegrableOn f (Metric.sphere 0 1) μHE[2] ∧
    ∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, f x ∂μHE[2] = v
private lemma c3 (i : Fin 3) : Continuous (fun c : EuclideanSpace ℝ (Fin 3) ↦ c i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
private lemma s3i {f : EuclideanSpace ℝ (Fin 3) → ℝ} {v : ℝ} (hc : Continuous f)
    (hi : ∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, f x ∂μHE[2] = v) :
    S3Int f v := ⟨integrableOn_sphere_of_continuousOn hc.continuousOn, hi⟩
private lemma int3_p2 (p q : Fin 3) : S3Int (fun c ↦ c p * c q) ((4 * Real.pi / 3) * kron p q) :=
  s3i ((c3 p).mul (c3 q)) (integral_sphere_fin_three_prod_two p q)
private lemma int3_p3 (p q r : Fin 3) : S3Int (fun c ↦ c p * c q * c r) 0 :=
  s3i (((c3 p).mul (c3 q)).mul (c3 r)) (integral_sphere_prod_three_eq_zero (d := 3) p q r)
private lemma int3_p4 (p q r s : Fin 3) : S3Int (fun c ↦ c p * c q * c r * c s)
    ((4 * Real.pi / 15) * (kron p q * kron r s + kron p r * kron q s + kron p s * kron q r)) :=
  s3i ((((c3 p).mul (c3 q)).mul (c3 r)).mul (c3 s)) (integral_sphere_fin_three_prod_four p q r s)
private lemma int3_p5 (p q r s t : Fin 3) : S3Int (fun c ↦ c p * c q * c r * c s * c t) 0 :=
  s3i (((((c3 p).mul (c3 q)).mul (c3 r)).mul (c3 s)).mul (c3 t))
    (integral_sphere_prod_five_eq_zero (d := 3) p q r s t)
private lemma int3_p6 (p q r s t u : Fin 3) : S3Int (fun c ↦ c p * c q * c r * c s * c t * c u)
    ((4 * Real.pi / 105) * kronPair6 p q r s t u) :=
  s3i ((((((c3 p).mul (c3 q)).mul (c3 r)).mul (c3 s)).mul (c3 t)).mul (c3 u))
    (integral_sphere_fin_three_prod_six p q r s t u)
private lemma int3_cmul {f : EuclideanSpace ℝ (Fin 3) → ℝ} {v : ℝ} (c : ℝ) (hf : S3Int f v) :
    S3Int (fun x ↦ c * f x) (c * v) := ⟨hf.1.const_mul c, by rw [integral_const_mul, hf.2]⟩
private lemma int3_add {f g : EuclideanSpace ℝ (Fin 3) → ℝ} {vf vg : ℝ}
    (hf : S3Int f vf) (hg : S3Int g vg) : S3Int (fun x ↦ f x + g x) (vf + vg) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩
private lemma int3_sub {f g : EuclideanSpace ℝ (Fin 3) → ℝ} {vf vg : ℝ}
    (hf : S3Int f vf) (hg : S3Int g vg) : S3Int (fun x ↦ f x - g x) (vf - vg) :=
  ⟨hf.1.sub hg.1, by rw [integral_sub hf.1 hg.1, hf.2, hg.2]⟩
private lemma int3_sub3 {f₁ f₂ f₃ : EuclideanSpace ℝ (Fin 3) → ℝ} {v₁ v₂ v₃ : ℝ}
    (h₁ : S3Int f₁ v₁) (h₂ : S3Int f₂ v₂) (h₃ : S3Int f₃ v₃) (c₁ c₂ c₃ : ℝ) :
    S3Int (fun x ↦ c₁ * f₁ x + c₂ * f₂ x - c₃ * f₃ x) (c₁ * v₁ + c₂ * v₂ - c₃ * v₃) :=
  int3_sub (int3_add (int3_cmul c₁ h₁) (int3_cmul c₂ h₂)) (int3_cmul c₃ h₃)

/-- Closed-form Kronecker formula for the 3D isotropic fourth-order stiffness tensor. -/
theorem stiffnessC3D_eq_kron (kBarEta kBarTau L : ℝ) (a b i j : Fin 3) :
    stiffnessC3D kBarEta kBarTau L a b i j =
      (1 / 15 : ℝ) * L ^ 2 * ((kBarEta - 4 * kBarTau) * (kron a b * kron i j) +
        (kBarEta + 6 * kBarTau) * (kron a i * kron b j + kron a j * kron b i)) := by
  simp only [stiffnessC3D_apply, stiffnessC_apply, iso3DKeta_apply, iso3DKtau_apply]
  let α := kBarEta / (4 * Real.pi) - 4 * (kBarTau / (4 * Real.pi)); let β := kBarTau / (4 * Real.pi)
  have hS := int3_add (int3_cmul α (int3_p4 i j a b)) (int3_add
    (int3_add (int3_cmul (β * kron i a) (int3_p2 b j)) (int3_cmul (β * kron j a) (int3_p2 b i)))
    (int3_add (int3_cmul (β * kron i b) (int3_p2 a j)) (int3_cmul (β * kron j b) (int3_p2 a i))))
  have hd : (3 : ℕ) - 1 = 2 := rfl; rw [hd]
  refine (congrArg (L ^ 2 * ·) ((setIntegral_congr_fun Metric.isClosed_sphere.measurableSet
    fun c _ ↦ by simp only [α, β]; ring).trans hS.2)).trans ?_
  rw [kron_comm i j, kron_comm i a, kron_comm j b, kron_comm i b, kron_comm j a, kron_comm b j,
    kron_comm b i, kron_comm a j, kron_comm a i]
  simp only [α, β]; field_simp [Real.pi_ne_zero]; ring

/-- Vanishing of the fifth-order coupling stiffness tensor `stiffnessM3D`. -/
theorem stiffnessM3D_eq_zero (kBarEta kBarTau L : ℝ) (a b i j h : Fin 3) :
    stiffnessM3D kBarEta kBarTau L a b i j h = 0 := by
  simp only [stiffnessM3D_apply, stiffnessM_apply, iso3DKeta_apply, iso3DKtau_apply]
  let α := kBarEta / (4 * Real.pi) - 4 * (kBarTau / (4 * Real.pi))
  let β := 2 * (kBarTau / (4 * Real.pi))
  have hM := int3_add (int3_cmul α (int3_p5 a b i j h)) (int3_add
    (int3_sub3 (int3_p3 b h j) (int3_p3 b h i) (int3_p3 b j i)
      (β * kron i a) (β * kron j a) (β * kron h a))
    (int3_sub3 (int3_p3 a h j) (int3_p3 a h i) (int3_p3 a j i)
      (β * kron i b) (β * kron j b) (β * kron h b)))
  have hd : (3 : ℕ) - 1 = 2 := rfl; rw [hd]
  refine (congrArg ((L ^ 3 / 4) * ·) ((setIntegral_congr_fun Metric.isClosed_sphere.measurableSet
    fun c _ ↦ by simp only [α, β]; ring).trans hM.2)).trans ?_
  ring

end Isotropic3DTensors
section LameAndYoung3D

/-- First 3D Lamé parameter `\lambda = (L^2 / 15)(\bar{k}_\eta - 4\bar{k}_\tau)`. -/
noncomputable def lameLambda3D (kη kτ L : ℝ) : ℝ := (1 / 15 : ℝ) * L ^ 2 * (kη - 4 * kτ)
theorem lameLambda3D_def :
    lameLambda3D = fun kη kτ L ↦ (1 / 15 : ℝ) * L ^ 2 * (kη - 4 * kτ) := by rfl
@[simp, grind =] theorem lameLambda3D_apply (kη kτ L : ℝ) :
    lameLambda3D kη kτ L = (1 / 15 : ℝ) * L ^ 2 * (kη - 4 * kτ) := by rfl
/-- Second 3D Lamé parameter `\mu = (L^2 / 15)(\bar{k}_\eta + 6\bar{k}_\tau)`. -/
noncomputable def lameMu3D (kη kτ L : ℝ) : ℝ := (1 / 15 : ℝ) * L ^ 2 * (kη + 6 * kτ)
theorem lameMu3D_def : lameMu3D = fun kη kτ L ↦ (1 / 15 : ℝ) * L ^ 2 * (kη + 6 * kτ) := by rfl
@[simp, grind =] theorem lameMu3D_apply (kη kτ L : ℝ) :
    lameMu3D kη kτ L = (1 / 15 : ℝ) * L ^ 2 * (kη + 6 * kτ) := by rfl
/-- Literal printed `\mu = (L^2 / 8)(\bar{k}_\eta + 6\bar{k}_\tau)` from Section 6. -/
noncomputable def lameMu3DPrinted (kη kτ L : ℝ) : ℝ := (L ^ 2 / 8) * (kη + 6 * kτ)
theorem lameMu3DPrinted_def : lameMu3DPrinted = fun kη kτ L ↦ (L ^ 2 / 8) * (kη + 6 * kτ) := by rfl
@[simp, grind =] theorem lameMu3DPrinted_apply (kη kτ L : ℝ) :
    lameMu3DPrinted kη kτ L = (L ^ 2 / 8) * (kη + 6 * kτ) := by rfl
/-- Literal printed `Y_{3D} = \mu (3\lambda + \mu) / (\lambda + 2\mu)`. -/
noncomputable def young3DOfLamePrinted (lam mu : ℝ) : ℝ := mu * (3 * lam + mu) / (lam + 2 * mu)
theorem young3DOfLamePrinted_def :
    young3DOfLamePrinted = fun lam mu ↦ mu * (3 * lam + mu) / (lam + 2 * mu) := by rfl
@[simp, grind =] theorem young3DOfLamePrinted_apply (lam mu : ℝ) :
    young3DOfLamePrinted lam mu = mu * (3 * lam + mu) / (lam + 2 * mu) := by rfl
/-- Repaired standard 3D Young's modulus `Y_{3D} = \mu (3\lambda + 2\mu) / (\lambda + \mu)`. -/
noncomputable def young3DOfLame (lam mu : ℝ) : ℝ := mu * (3 * lam + 2 * mu) / (lam + mu)
theorem young3DOfLame_def :
    young3DOfLame = fun lam mu ↦ mu * (3 * lam + 2 * mu) / (lam + mu) := by rfl
@[simp, grind =] theorem young3DOfLame_apply (lam mu : ℝ) :
    young3DOfLame lam mu = mu * (3 * lam + 2 * mu) / (lam + mu) := by rfl
/-- 3D Poisson's ratio `\nu_{3D} = \lambda / (2 (\lambda + \mu))`. -/
noncomputable def poisson3DOfLame (lam mu : ℝ) : ℝ := lam / (2 * (lam + mu))
theorem poisson3DOfLame_def : poisson3DOfLame = fun lam mu ↦ lam / (2 * (lam + mu)) := by rfl
@[simp, grind =] theorem poisson3DOfLame_apply (lam mu : ℝ) :
    poisson3DOfLame lam mu = lam / (2 * (lam + mu)) := by rfl
/-- 3D Young's modulus `Y_{3D}` in terms of `(\bar{k}_\eta, \bar{k}_\tau, L)`. -/
noncomputable def young3D (kη kτ L : ℝ) : ℝ := L ^ 2 * kη * (kη + 6 * kτ) / (6 * (kη + kτ))
theorem young3D_def :
    young3D = fun kη kτ L ↦ L ^ 2 * kη * (kη + 6 * kτ) / (6 * (kη + kτ)) := by rfl
@[simp, grind =] theorem young3D_apply (kη kτ L : ℝ) :
    young3D kη kτ L = L ^ 2 * kη * (kη + 6 * kτ) / (6 * (kη + kτ)) := by rfl
/-- 3D Poisson's ratio `\nu_{3D}` in terms of `(\bar{k}_\eta, \bar{k}_\tau)`. -/
noncomputable def poisson3D (kη kτ _ : ℝ) : ℝ := (kη - 4 * kτ) / (4 * (kη + kτ))
theorem poisson3D_def : poisson3D = fun kη kτ _ ↦ (kη - 4 * kτ) / (4 * (kη + kτ)) := by rfl
@[simp, grind =] theorem poisson3D_apply (kη kτ L : ℝ) :
    poisson3D kη kτ L = (kη - 4 * kτ) / (4 * (kη + kτ)) := by rfl
/-- Integrated normal stiffness `\bar{k}_\eta` in terms of `(Y_{3D}, \nu_{3D}, L)`. -/
noncomputable def kBarEtaOfYoungPoisson3D (Y nu L : ℝ) : ℝ := 3 * Y / (L ^ 2 * (1 - 2 * nu))
theorem kBarEtaOfYoungPoisson3D_def :
    kBarEtaOfYoungPoisson3D = fun Y nu L ↦ 3 * Y / (L ^ 2 * (1 - 2 * nu)) := by rfl
@[simp, grind =] theorem kBarEtaOfYoungPoisson3D_apply (Y nu L : ℝ) :
    kBarEtaOfYoungPoisson3D Y nu L = 3 * Y / (L ^ 2 * (1 - 2 * nu)) := by rfl
/-- Integrated tangent stiffness `\bar{k}_\tau` in terms of `(Y_{3D}, \nu_{3D}, L)`. -/
noncomputable def kBarTauOfYoungPoisson3D (Y nu L : ℝ) : ℝ :=
  (4 * nu - 1) * (3 * Y) / (4 * L ^ 2 * (2 * nu ^ 2 + nu - 1))
theorem kBarTauOfYoungPoisson3D_def :
    kBarTauOfYoungPoisson3D =
      fun y ν l ↦ (4 * ν - 1) * (3 * y) / (4 * l ^ 2 * (2 * ν ^ 2 + ν - 1)) := by rfl
@[simp, grind =] theorem kBarTauOfYoungPoisson3D_apply (Y nu L : ℝ) :
    kBarTauOfYoungPoisson3D Y nu L =
      (4 * nu - 1) * (3 * Y) / (4 * L ^ 2 * (2 * nu ^ 2 + nu - 1)) := by rfl

/-- Walpole isotropic elasticity identification for `stiffnessC3D`. -/
theorem stiffnessC3D_eq_isotropicElasticity (kBarEta kBarTau L : ℝ) :
    stiffnessC3D kBarEta kBarTau L = Elasticity.isotropicElasticity
        (lameLambda3D kBarEta kBarTau L + (2 / 3 : ℝ) * lameMu3D kBarEta kBarTau L)
        (lameMu3D kBarEta kBarTau L) := by
  funext a b i j
  rw [stiffnessC3D_eq_kron, Elasticity.isotropicElasticity_def, Elasticity.isotropicTensor_apply,
    Elasticity.deviatoricProjector_apply, Elasticity.symmIdentity_apply,
    Elasticity.sphericalProjector_apply]
  simp only [Fintype.card_fin, Matrix.one_apply, ← kron_apply, lameLambda3D_apply, lameMu3D_apply]
  ring
/-- `stiffnessC3D` is an isotropic fourth-order tensor in the Walpole sense. -/
theorem isIsotropicTensor_stiffnessC3D (kBarEta kBarTau L : ℝ) :
    Elasticity.IsIsotropicTensor (stiffnessC3D kBarEta kBarTau L) :=
  (stiffnessC3D_eq_isotropicElasticity kBarEta kBarTau L).symm ▸
    Elasticity.isIsotropicTensor_isotropicElasticity _ _
/-- Complete 4-case classification of all 81 components of `stiffnessC3D`. -/
theorem stiffnessC3D_classification (kBarEta kBarTau L : ℝ) (a b i j : Fin 3) :
    stiffnessC3D kBarEta kBarTau L a b i j =
      if a = b ∧ i = j ∧ a = i then (L ^ 2 / 15) * (3 * kBarEta + 8 * kBarTau)
      else if a = b ∧ i = j then (L ^ 2 / 15) * (kBarEta - 4 * kBarTau)
      else if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then (L ^ 2 / 15) * (kBarEta + 6 * kBarTau)
      else 0 := by
  rw [stiffnessC3D_eq_kron, ← sub_eq_zero]; simp only [kron_apply]
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;> norm_num <;> ring
/-- Diagonal components `\mathbb{C}_{1111} = \mathbb{C}_{2222} = \mathbb{C}_{3333}`. -/
theorem stiffnessC3D_group1 (kBarEta kBarTau L : ℝ) {a b i j : Fin 3} (hab : a = b) (hij : i = j)
    (hai : a = i) :
    stiffnessC3D kBarEta kBarTau L a b i j = (L ^ 2 / 15) * (3 * kBarEta + 8 * kBarTau) := by
  rw [stiffnessC3D_classification, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hab, hij, hai⟩ h]
/-- Mixed symmetric components `\mathbb{C}_{aaii}` for `a ≠ i`. -/
theorem stiffnessC3D_group2 (kBarEta kBarTau L : ℝ) {a b i j : Fin 3} (hab : a = b) (hij : i = j)
    (hai : a ≠ i) :
    stiffnessC3D kBarEta kBarTau L a b i j = (L ^ 2 / 15) * (kBarEta - 4 * kBarTau) := by
  rw [stiffnessC3D_classification, ite_eq_right_iff.mpr fun h ↦ absurd h.2.2 hai,
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨hab, hij⟩ h]
/-- Shear components `\mathbb{C}_{abij}` for `a ≠ b` and `{a, b} = {i, j}`. -/
theorem stiffnessC3D_group3 (kBarEta kBarTau L : ℝ) {a b i j : Fin 3} (hab : a ≠ b)
    (hpair : (a = i ∧ b = j) ∨ (a = j ∧ b = i)) :
    stiffnessC3D kBarEta kBarTau L a b i j = (L ^ 2 / 15) * (kBarEta + 6 * kBarTau) := by
  rw [stiffnessC3D_classification, ite_eq_right_iff.mpr fun h ↦ absurd h.1 hab,
    ite_eq_right_iff.mpr fun h ↦ absurd h.1 hab, ite_eq_left_iff.mpr fun h ↦ absurd hpair h]
/-- Remaining 60 vanishing components of `stiffnessC3D`. -/
theorem stiffnessC3D_others_eq_zero (kBarEta kBarTau L : ℝ) {a b i j : Fin 3}
    (h12 : ¬(a = b ∧ i = j)) (h3 : ¬((a = i ∧ b = j) ∨ (a = j ∧ b = i))) :
    stiffnessC3D kBarEta kBarTau L a b i j = 0 := by
  rw [stiffnessC3D_classification, ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1⟩ h12,
    ite_eq_right_iff.mpr fun h ↦ absurd h h12, ite_eq_right_iff.mpr fun h ↦ absurd h h3]

/-- Identification `\lambda = \mathbb{C}_{1122}`. -/
theorem lameLambda3D_eq (kBarEta kBarTau L : ℝ) :
    lameLambda3D kBarEta kBarTau L = stiffnessC3D kBarEta kBarTau L 0 0 1 1 := by
  rw [stiffnessC3D_group2 kBarEta kBarTau L rfl rfl (by decide), lameLambda3D_apply]; ring
/-- Identification `\mu = \mathbb{C}_{1212}`. -/
theorem lameMu3D_eq (kBarEta kBarTau L : ℝ) :
    lameMu3D kBarEta kBarTau L = stiffnessC3D kBarEta kBarTau L 0 1 0 1 := by
  rw [stiffnessC3D_group3 kBarEta kBarTau L (by decide) (Or.inl ⟨rfl, rfl⟩), lameMu3D_apply]; ring
/-- Identification `\mu = (1 / 2) (\mathbb{C}_{1111} - \mathbb{C}_{1122})`. -/
theorem lameMu3D_eq_half_diff (kBarEta kBarTau L : ℝ) :
    lameMu3D kBarEta kBarTau L = (1 / 2 : ℝ) *
      (stiffnessC3D kBarEta kBarTau L 0 0 0 0 - stiffnessC3D kBarEta kBarTau L 0 0 1 1) := by
  rw [stiffnessC3D_group1 kBarEta kBarTau L rfl rfl rfl,
    stiffnessC3D_group2 kBarEta kBarTau L rfl rfl (by decide), lameMu3D_apply]; ring
/-- Erratum 2 disproof: printed `lameMu3DPrinted` disagrees with `\mathbb{C}_{1212}`. -/
theorem erratum_lameMu3DPrinted_ne : lameMu3DPrinted 1 1 1 ≠ stiffnessC3D 1 1 1 0 1 0 1 := by
  rw [← lameMu3D_eq]; simp only [lameMu3DPrinted_apply, lameMu3D_apply]; norm_num
/-- Erratum 3 disproof: printed `young3DOfLamePrinted` disagrees with `young3D` at `(5, 1, 1)`. -/
theorem erratum_young3DOfLamePrinted_ne :
    young3DOfLamePrinted (lameLambda3D 5 1 1) (lameMu3D 5 1 1) ≠ young3D 5 1 1 ∧
      young3DOfLamePrinted (lameLambda3D 5 1 1) (lameMu3DPrinted 5 1 1) ≠ young3D 5 1 1 ∧
      0 < lameLambda3D 5 1 1 ∧ 0 < lameMu3D 5 1 1 := by
  simp only [young3DOfLamePrinted_apply, lameLambda3D_apply, lameMu3D_apply, lameMu3DPrinted_apply,
    young3D_apply]; norm_num

private lemma lame_sum_eq (kη kτ L : ℝ) :
    lameLambda3D kη kτ L + lameMu3D kη kτ L = (2 / 15 : ℝ) * L ^ 2 * (kη + kτ) := by
  simp only [lameLambda3D_apply, lameMu3D_apply]; ring
/-- Repaired Young's modulus formula `young3DOfLame` agrees with `young3D`. -/
theorem young3DOfLame_eq {kBarEta kBarTau L : ℝ} (hL : L ≠ 0) (hk : kBarEta + kBarTau ≠ 0) :
    young3DOfLame (lameLambda3D kBarEta kBarTau L) (lameMu3D kBarEta kBarTau L) =
      young3D kBarEta kBarTau L := by
  rw [young3DOfLame_apply, lame_sum_eq]
  simp only [lameLambda3D_apply, lameMu3D_apply, young3D_apply]; field_simp [hL, hk]; ring
/-- Poisson's ratio formula `poisson3DOfLame` agrees with `poisson3D`. -/
theorem poisson3DOfLame_eq {kBarEta kBarTau L : ℝ} (hL : L ≠ 0) (hk : kBarEta + kBarTau ≠ 0) :
    poisson3DOfLame (lameLambda3D kBarEta kBarTau L) (lameMu3D kBarEta kBarTau L) =
      poisson3D kBarEta kBarTau L := by
  rw [poisson3DOfLame_apply, lame_sum_eq]
  simp only [lameLambda3D_apply, poisson3D_apply]; field_simp [hL, hk]; ring
/-- Inversion recovering `\bar{k}_\eta` from `(Y_{3D}, \nu_{3D}, L)`. -/
theorem kBarEtaOfYoungPoisson3D_eq {kBarEta kBarTau L : ℝ} (hL : L ≠ 0)
    (hk : kBarEta + kBarTau ≠ 0) (hk6 : kBarEta + 6 * kBarTau ≠ 0) :
    kBarEtaOfYoungPoisson3D (young3D kBarEta kBarTau L) (poisson3D kBarEta kBarTau L) L =
      kBarEta := by
  simp only [kBarEtaOfYoungPoisson3D_apply, young3D_apply, poisson3D_apply]
  rw [show 1 - 2 * ((kBarEta - 4 * kBarTau) / (4 * (kBarEta + kBarTau))) =
    (kBarEta + 6 * kBarTau) / (2 * (kBarEta + kBarTau)) by field_simp [hk]; ring]
  field_simp [hL, hk, hk6]; ring
/-- Inversion recovering `\bar{k}_\tau` from `(Y_{3D}, \nu_{3D}, L)`. -/
theorem kBarTauOfYoungPoisson3D_eq {kBarEta kBarTau L : ℝ} (hL : L ≠ 0)
    (hk : kBarEta + kBarTau ≠ 0) (hk6 : kBarEta + 6 * kBarTau ≠ 0) (hk0 : kBarEta ≠ 0) :
    kBarTauOfYoungPoisson3D (young3D kBarEta kBarTau L) (poisson3D kBarEta kBarTau L) L =
      kBarTau := by
  simp only [kBarTauOfYoungPoisson3D_apply, young3D_apply, poisson3D_apply]
  rw [show 2 * ((kBarEta - 4 * kBarTau) / (4 * (kBarEta + kBarTau))) ^ 2 + (kBarEta - 4 * kBarTau)
      / (4 * (kBarEta + kBarTau)) - 1 = -(5 * kBarEta * (kBarEta + 6 * kBarTau)) /
      (8 * (kBarEta + kBarTau) ^ 2) by field_simp [hk]; ring]
  have hk6' : kBarEta + kBarTau * 6 ≠ 0 := by rwa [mul_comm 6 kBarTau] at hk6
  field_simp [hL, hk, hk6, hk6', hk0]; ring

private lemma two_sq_add_sub_one_eq (nu : ℝ) : 2 * nu ^ 2 + nu - 1 = -(1 - 2 * nu) * (nu + 1) := by
  ring
private lemma kBar_sum_of_inv {Y nu L : ℝ} (hL : L ≠ 0) (h12 : 1 - 2 * nu ≠ 0) (h11 : nu + 1 ≠ 0) :
    kBarEtaOfYoungPoisson3D Y nu L + kBarTauOfYoungPoisson3D Y nu L =
      15 * Y / (4 * L ^ 2 * (1 - 2 * nu) * (nu + 1)) := by
  simp only [kBarEtaOfYoungPoisson3D_apply, kBarTauOfYoungPoisson3D_apply, two_sq_add_sub_one_eq]
  field_simp [hL, h12, h11]; ring
/-- Converse: `young3D` recovers `Y` from `(kBarEtaOfYoungPoisson3D, kBarTauOfYoungPoisson3D)`. -/
theorem young3D_of_inv {Y nu L : ℝ} (hL : L ≠ 0) (h12 : 1 - 2 * nu ≠ 0) (h11 : nu + 1 ≠ 0)
    (hY : Y ≠ 0) :
    young3D (kBarEtaOfYoungPoisson3D Y nu L) (kBarTauOfYoungPoisson3D Y nu L) L = Y := by
  rw [young3D_apply, kBar_sum_of_inv hL h12 h11]; simp only [kBarEtaOfYoungPoisson3D_apply,
    kBarTauOfYoungPoisson3D_apply, two_sq_add_sub_one_eq]; field_simp [hL, h12, h11, hY]; ring
/-- Converse: `poisson3D` recovers `\nu` from `(kBarEtaOfYoungPoisson3D, kBarTauOfYoungPoisson3D)`.
-/
theorem poisson3D_of_inv {Y nu L : ℝ} (hL : L ≠ 0) (h12 : 1 - 2 * nu ≠ 0) (h11 : nu + 1 ≠ 0)
    (hY : Y ≠ 0) :
    poisson3D (kBarEtaOfYoungPoisson3D Y nu L) (kBarTauOfYoungPoisson3D Y nu L) L = nu := by
  rw [poisson3D_apply, kBar_sum_of_inv hL h12 h11]; simp only [kBarEtaOfYoungPoisson3D_apply,
    kBarTauOfYoungPoisson3D_apply, two_sq_add_sub_one_eq]; field_simp [hL, h12, h11, hY]; ring

end LameAndYoung3D
section IsotropicSixthOrderSystem

/-- General 5-parameter isotropic sixth-order tensor representation. -/
noncomputable def isotropicSixthOrder {ι : Type*} [DecidableEq ι] (c₃ c₄ c₅ c₆ c₇ : ℝ)
    (i j k l m n : ι) : ℝ :=
  c₃ * (kron i j * kron k l * kron m n + kron i n * kron j k * kron l m +
      kron i j * kron k m * kron l n + kron i k * kron j n * kron l m) +
    c₄ * (kron i j * kron k n * kron m l) + c₅ * (kron i k * kron j l * kron m n +
      kron i m * kron j k * kron l n + kron i k * kron j m * kron l n +
      kron i l * kron j k * kron m n) + c₆ * (kron i l * kron j m * kron k n +
      kron i m * kron j l * kron k n) + c₇ * (kron i l * kron j n * kron m k +
      kron i m * kron j n * kron l k + kron i n * kron j l * kron k m +
      kron i n * kron j m * kron k l)
theorem isotropicSixthOrder_def {ι : Type*} [DecidableEq ι] (c₃ c₄ c₅ c₆ c₇ : ℝ) :
    (isotropicSixthOrder c₃ c₄ c₅ c₆ c₇ : ι → ι → ι → ι → ι → ι → ℝ) = fun i j k l m n ↦
      c₃ * (kron i j * kron k l * kron m n + kron i n * kron j k * kron l m +
          kron i j * kron k m * kron l n + kron i k * kron j n * kron l m) +
        c₄ * (kron i j * kron k n * kron m l) + c₅ * (kron i k * kron j l * kron m n +
          kron i m * kron j k * kron l n + kron i k * kron j m * kron l n +
          kron i l * kron j k * kron m n) + c₆ * (kron i l * kron j m * kron k n +
          kron i m * kron j l * kron k n) + c₇ * (kron i l * kron j n * kron m k +
          kron i m * kron j n * kron l k + kron i n * kron j l * kron k m +
          kron i n * kron j m * kron k l) := by rfl
@[simp, grind =] theorem isotropicSixthOrder_apply {ι : Type*} [DecidableEq ι]
    (c₃ c₄ c₅ c₆ c₇ : ℝ) (i j k l m n : ι) : isotropicSixthOrder c₃ c₄ c₅ c₆ c₇ i j k l m n =
      c₃ * (kron i j * kron k l * kron m n + kron i n * kron j k * kron l m +
          kron i j * kron k m * kron l n + kron i k * kron j n * kron l m) +
        c₄ * (kron i j * kron k n * kron m l) + c₅ * (kron i k * kron j l * kron m n +
          kron i m * kron j k * kron l n + kron i k * kron j m * kron l n +
          kron i l * kron j k * kron m n) + c₆ * (kron i l * kron j m * kron k n +
          kron i m * kron j l * kron k n) + c₇ * (kron i l * kron j n * kron m k +
          kron i m * kron j n * kron l k + kron i n * kron j l * kron k m +
          kron i n * kron j m * kron k l) := by rfl

/-- Coefficient `c₃` recovered from `(D111111, D221221, D111221, D221122, D112233)`. -/
def c3OfFiveD (_d1 _d2 _d3 _d4 d5 : ℝ) : ℝ := d5
theorem c3OfFiveD_def : c3OfFiveD = fun _ _ _ _ d5 ↦ d5 := by rfl
@[simp, grind =] theorem c3OfFiveD_apply (a b c d e : ℝ) : c3OfFiveD a b c d e = e := by rfl
/-- Coefficient `c₄` recovered from `(D111111, D221221, D111221, D221122, D112233)`. -/
def c4OfFiveD (_d1 _d2 d3 _d4 d5 : ℝ) : ℝ := d3 - 2 * d5
theorem c4OfFiveD_def : c4OfFiveD = fun _ _ d3 _ d5 ↦ d3 - 2 * d5 := by rfl
@[simp, grind =] theorem c4OfFiveD_apply (a b c d e : ℝ) :
    c4OfFiveD a b c d e = c - 2 * e := by rfl
/-- Coefficient `c₅` recovered from `(D111111, D221221, D111221, D221122, D112233)`. -/
noncomputable def c5OfFiveD (d1 d2 _d3 d4 d5 : ℝ) : ℝ :=
  (1 / 4 : ℝ) * (d1 - 2 * d5 - 2 * d4 - d2)
theorem c5OfFiveD_def :
    c5OfFiveD = fun d1 d2 _ d4 d5 ↦ (1 / 4 : ℝ) * (d1 - 2 * d5 - 2 * d4 - d2) := by rfl
@[simp, grind =] theorem c5OfFiveD_apply (a b c d e : ℝ) :
    c5OfFiveD a b c d e = (1 / 4 : ℝ) * (a - 2 * e - 2 * d - b) := by rfl
/-- Coefficient `c₆` recovered from `(D111111, D221221, D111221, D221122, D112233)`. -/
noncomputable def c6OfFiveD (_d1 d2 d3 _d4 d5 : ℝ) : ℝ := (1 / 2 : ℝ) * (-d3 + 2 * d5 + d2)
theorem c6OfFiveD_def : c6OfFiveD = fun _ d2 d3 _ d5 ↦ (1 / 2 : ℝ) * (-d3 + 2 * d5 + d2) := by rfl
@[simp, grind =] theorem c6OfFiveD_apply (a b c d e : ℝ) :
    c6OfFiveD a b c d e = (1 / 2 : ℝ) * (-c + 2 * e + b) := by rfl
/-- Coefficient `c₇` recovered from `(D111111, D221221, D111221, D221122, D112233)`. -/
noncomputable def c7OfFiveD (_d1 _d2 _d3 d4 d5 : ℝ) : ℝ := (1 / 2 : ℝ) * (-d5 + d4)
theorem c7OfFiveD_def : c7OfFiveD = fun _ _ _ d4 d5 ↦ (1 / 2 : ℝ) * (-d5 + d4) := by rfl
@[simp, grind =] theorem c7OfFiveD_apply (a b c d e : ℝ) :
    c7OfFiveD a b c d e = (1 / 2 : ℝ) * (-e + d) := by rfl

/-- Evaluation of `isotropicSixthOrder` at the 5 key index tuples. -/
theorem isotropicSixthOrder_five_components (c₃ c₄ c₅ c₆ c₇ : ℝ) :
    isotropicSixthOrder (ι := Fin 3) c₃ c₄ c₅ c₆ c₇ 0 0 0 0 0 0 =
        4 * c₃ + c₄ + 4 * c₅ + 2 * c₆ + 4 * c₇ ∧
      isotropicSixthOrder (ι := Fin 3) c₃ c₄ c₅ c₆ c₇ 1 1 0 1 1 0 = c₄ + 2 * c₆ ∧
      isotropicSixthOrder (ι := Fin 3) c₃ c₄ c₅ c₆ c₇ 0 0 0 1 1 0 = 2 * c₃ + c₄ ∧
      isotropicSixthOrder (ι := Fin 3) c₃ c₄ c₅ c₆ c₇ 1 1 0 0 1 1 = c₃ + 2 * c₇ ∧
      isotropicSixthOrder (ι := Fin 3) c₃ c₄ c₅ c₆ c₇ 0 0 1 1 2 2 = c₃ := by
  simp only [isotropicSixthOrder_apply, kron_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> ring

/-- Invertibility of the `5 × 5` linear system relating `(c₃..c₇)` and `isotropicSixthOrder`. -/
theorem isotropicSixthOrder_five_eq_iff (d1 d2 d3 d4 d5 c₃ c₄ c₅ c₆ c₇ : ℝ) :
    (isotropicSixthOrder (ι := Fin 3) c₃ c₄ c₅ c₆ c₇ 0 0 0 0 0 0 = d1 ∧
      isotropicSixthOrder (ι := Fin 3) c₃ c₄ c₅ c₆ c₇ 1 1 0 1 1 0 = d2 ∧
      isotropicSixthOrder (ι := Fin 3) c₃ c₄ c₅ c₆ c₇ 0 0 0 1 1 0 = d3 ∧
      isotropicSixthOrder (ι := Fin 3) c₃ c₄ c₅ c₆ c₇ 1 1 0 0 1 1 = d4 ∧
      isotropicSixthOrder (ι := Fin 3) c₃ c₄ c₅ c₆ c₇ 0 0 1 1 2 2 = d5) ↔
    (c₃ = c3OfFiveD d1 d2 d3 d4 d5 ∧ c₄ = c4OfFiveD d1 d2 d3 d4 d5 ∧
      c₅ = c5OfFiveD d1 d2 d3 d4 d5 ∧ c₆ = c6OfFiveD d1 d2 d3 d4 d5 ∧
      c₇ = c7OfFiveD d1 d2 d3 d4 d5) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := isotropicSixthOrder_five_components c₃ c₄ c₅ c₆ c₇
  simp only [h1, h2, h3, h4, h5, c3OfFiveD_apply, c4OfFiveD_apply, c5OfFiveD_apply,
    c6OfFiveD_apply, c7OfFiveD_apply]
  constructor
  · rintro ⟨e1, e2, e3, e4, e5⟩; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

end IsotropicSixthOrderSystem
section StiffnessD3DAndMindlin

/-- Four-index Kronecker pairing polynomial. -/
noncomputable def kronPair4 {α : Type*} [DecidableEq α] (a b c d : α) : ℝ :=
  kron a b * kron c d + kron a c * kron b d + kron a d * kron b c
theorem kronPair4_def {α : Type*} [DecidableEq α] : (kronPair4 (α := α)) = fun a b c d ↦
    kron a b * kron c d + kron a c * kron b d + kron a d * kron b c := by rfl
@[simp, grind =] theorem kronPair4_apply {α : Type*} [DecidableEq α] (a b c d : α) :
    kronPair4 a b c d = kron a b * kron c d + kron a c * kron b d + kron a d * kron b c := by rfl

/-- Closed-form Kronecker formula for `stiffnessD3D`. -/
theorem stiffnessD3D_eq_kron (kBarEta kBarTau L : ℝ) (a b c' i j h : Fin 3) :
    stiffnessD3D kBarEta kBarTau L a b c' i j h =
      (L ^ 4 / 1680) * ((kBarEta - 4 * kBarTau) * kronPair6 i j h a b c' + 28 * kBarTau *
        ((kron i a * kronPair4 c' b h j + kron j a * kronPair4 c' b h i -
            kron h a * kronPair4 c' b j i) + (kron i b * kronPair4 c' a h j +
            kron j b * kronPair4 c' a h i - kron h b * kronPair4 c' a j i) -
          (kron i c' * kronPair4 b a h j + kron j c' * kronPair4 b a h i -
            kron h c' * kronPair4 b a j i))) := by
  simp only [stiffnessD3D_apply, stiffnessD_apply, iso3DKeta_apply, iso3DKtau_apply]
  let α := kBarEta / (4 * Real.pi) - 4 * (kBarTau / (4 * Real.pi))
  let β := 4 * (kBarTau / (4 * Real.pi))
  have hD := int3_sub (int3_add (int3_add (int3_cmul α (int3_p6 i j h a b c'))
    (int3_sub3 (int3_p4 c' b h j) (int3_p4 c' b h i) (int3_p4 c' b j i)
      (β * kron i a) (β * kron j a) (β * kron h a)))
    (int3_sub3 (int3_p4 c' a h j) (int3_p4 c' a h i) (int3_p4 c' a j i)
      (β * kron i b) (β * kron j b) (β * kron h b)))
    (int3_sub3 (int3_p4 b a h j) (int3_p4 b a h i) (int3_p4 b a j i)
      (β * kron i c') (β * kron j c') (β * kron h c'))
  have hd : (3 : ℕ) - 1 = 2 := rfl; rw [hd]
  refine (congrArg ((L ^ 4 / 16) * ·) ((setIntegral_congr_fun Metric.isClosed_sphere.measurableSet
    fun c _ ↦ by simp only [α, β]; ring).trans hD.2)).trans ?_
  simp only [kronPair4_apply, α, β]; field_simp [Real.pi_ne_zero]; ring

/-- The 5 key components of `stiffnessD3D` in terms of `(\bar{k}_\eta, \bar{k}_\tau, L)`. -/
theorem stiffnessD3D_five_eq (kBarEta kBarTau L : ℝ) :
    stiffnessD3D kBarEta kBarTau L 0 0 0 0 0 0 = (L ^ 4 / 560) * (5 * kBarEta + 8 * kBarTau) ∧
      stiffnessD3D kBarEta kBarTau L 1 1 0 1 1 0 = L ^ 4 * (3 * kBarEta + 184 * kBarTau) / 1680 ∧
      stiffnessD3D kBarEta kBarTau L 0 0 0 1 1 0 = L ^ 4 * (3 * kBarEta - 40 * kBarTau) / 1680 ∧
      stiffnessD3D kBarEta kBarTau L 1 1 0 0 1 1 = L ^ 4 * (kBarEta - 32 * kBarTau) / 560 ∧
      stiffnessD3D kBarEta kBarTau L 0 0 1 1 2 2 = L ^ 4 * (kBarEta - 32 * kBarTau) / 1680 := by
  simp only [stiffnessD3D_eq_kron, kronPair6_apply, kronPair4_apply, kron_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> ring

/-- The 5 key components of `stiffnessD3D` in terms of `(Y_{3D}, \nu_{3D}, L)`. -/
theorem stiffnessD3D_five_young_eq {Y nu L : ℝ} (hL : L ≠ 0) (h12 : 1 - 2 * nu ≠ 0)
    (h11 : nu + 1 ≠ 0) :
    stiffnessD3D (kBarEtaOfYoungPoisson3D Y nu L) (kBarTauOfYoungPoisson3D Y nu L) L
        0 0 0 0 0 0 = 3 * L ^ 2 * (3 * nu - 7) * Y / (560 * (2 * nu ^ 2 + nu - 1)) ∧
      stiffnessD3D (kBarEtaOfYoungPoisson3D Y nu L) (kBarTauOfYoungPoisson3D Y nu L) L
        1 1 0 1 1 0 = L ^ 2 * (181 * nu - 49) * Y / (560 * (2 * nu ^ 2 + nu - 1)) ∧
      stiffnessD3D (kBarEtaOfYoungPoisson3D Y nu L) (kBarTauOfYoungPoisson3D Y nu L) L
        0 0 0 1 1 0 = L ^ 2 * (7 - 43 * nu) * Y / (560 * (2 * nu ^ 2 + nu - 1)) ∧
      stiffnessD3D (kBarEtaOfYoungPoisson3D Y nu L) (kBarTauOfYoungPoisson3D Y nu L) L
        1 1 0 0 1 1 = 3 * L ^ 2 * (7 - 33 * nu) * Y / (560 * (2 * nu ^ 2 + nu - 1)) ∧
      stiffnessD3D (kBarEtaOfYoungPoisson3D Y nu L) (kBarTauOfYoungPoisson3D Y nu L) L
        0 0 1 1 2 2 = L ^ 2 * (7 - 33 * nu) * Y / (560 * (2 * nu ^ 2 + nu - 1)) := by
  obtain ⟨e0, e1, e2, e3, e4⟩ :=
    stiffnessD3D_five_eq (kBarEtaOfYoungPoisson3D Y nu L) (kBarTauOfYoungPoisson3D Y nu L) L
  rw [e0, e1, e2, e3, e4]
  simp only [kBarEtaOfYoungPoisson3D_apply, kBarTauOfYoungPoisson3D_apply, two_sq_add_sub_one_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> { field_simp [hL, h12, h11]; ring }

/-- 3D isotropic coefficient `c₃ = (L^4 / 1680)(\bar{k}_\eta - 32\bar{k}_\tau)`. -/
noncomputable def c3_3D (kη kτ L : ℝ) : ℝ := (L ^ 4 / 1680) * (kη - 32 * kτ)
theorem c3_3D_def : c3_3D = fun kη kτ L ↦ (L ^ 4 / 1680) * (kη - 32 * kτ) := by rfl
@[simp, grind =] theorem c3_3D_apply (kη kτ L : ℝ) :
    c3_3D kη kτ L = (L ^ 4 / 1680) * (kη - 32 * kτ) := by rfl
/-- 3D isotropic coefficient `c₄ = (L^4 / 1680)(\bar{k}_\eta + 24\bar{k}_\tau)`. -/
noncomputable def c4_3D (kη kτ L : ℝ) : ℝ := (L ^ 4 / 1680) * (kη + 24 * kτ)
theorem c4_3D_def : c4_3D = fun kη kτ L ↦ (L ^ 4 / 1680) * (kη + 24 * kτ) := by rfl
@[simp, grind =] theorem c4_3D_apply (kη kτ L : ℝ) :
    c4_3D kη kτ L = (L ^ 4 / 1680) * (kη + 24 * kτ) := by rfl
/-- 3D isotropic coefficient `c₅ = (L^4 / 1680)(\bar{k}_\eta + 24\bar{k}_\tau)`. -/
noncomputable def c5_3D (kη kτ L : ℝ) : ℝ := (L ^ 4 / 1680) * (kη + 24 * kτ)
theorem c5_3D_def : c5_3D = fun kη kτ L ↦ (L ^ 4 / 1680) * (kη + 24 * kτ) := by rfl
@[simp, grind =] theorem c5_3D_apply (kη kτ L : ℝ) :
    c5_3D kη kτ L = (L ^ 4 / 1680) * (kη + 24 * kτ) := by rfl
/-- 3D isotropic coefficient `c₆ = (L^4 / 1680)(\bar{k}_\eta + 80\bar{k}_\tau)`. -/
noncomputable def c6_3D (kη kτ L : ℝ) : ℝ := (L ^ 4 / 1680) * (kη + 80 * kτ)
theorem c6_3D_def : c6_3D = fun kη kτ L ↦ (L ^ 4 / 1680) * (kη + 80 * kτ) := by rfl
@[simp, grind =] theorem c6_3D_apply (kη kτ L : ℝ) :
    c6_3D kη kτ L = (L ^ 4 / 1680) * (kη + 80 * kτ) := by rfl
/-- 3D isotropic coefficient `c₇ = (L^4 / 1680)(\bar{k}_\eta - 32\bar{k}_\tau)`. -/
noncomputable def c7_3D (kη kτ L : ℝ) : ℝ := (L ^ 4 / 1680) * (kη - 32 * kτ)
theorem c7_3D_def : c7_3D = fun kη kτ L ↦ (L ^ 4 / 1680) * (kη - 32 * kτ) := by rfl
@[simp, grind =] theorem c7_3D_apply (kη kτ L : ℝ) :
    c7_3D kη kτ L = (L ^ 4 / 1680) * (kη - 32 * kτ) := by rfl

/-- 3D isotropic coefficient `c₃` in terms of `(Y_{3D}, \nu_{3D}, L)`. -/
noncomputable def c3_3D_young (Y nu L : ℝ) : ℝ :=
  L ^ 2 * (7 - 33 * nu) * Y / (560 * (2 * nu ^ 2 + nu - 1))
theorem c3_3D_young_def :
    c3_3D_young = fun y ν l ↦ l ^ 2 * (7 - 33 * ν) * y / (560 * (2 * ν ^ 2 + ν - 1)) := by rfl
@[simp, grind =] theorem c3_3D_young_apply (Y nu L : ℝ) :
    c3_3D_young Y nu L = L ^ 2 * (7 - 33 * nu) * Y / (560 * (2 * nu ^ 2 + nu - 1)) := by rfl
/-- 3D isotropic coefficient `c₄` in terms of `(Y_{3D}, \nu_{3D}, L)`. -/
noncomputable def c4_3D_young (Y nu L : ℝ) : ℝ :=
  L ^ 2 * (23 * nu - 7) * Y / (560 * (2 * nu ^ 2 + nu - 1))
theorem c4_3D_young_def :
    c4_3D_young = fun y ν l ↦ l ^ 2 * (23 * ν - 7) * y / (560 * (2 * ν ^ 2 + ν - 1)) := by rfl
@[simp, grind =] theorem c4_3D_young_apply (Y nu L : ℝ) :
    c4_3D_young Y nu L = L ^ 2 * (23 * nu - 7) * Y / (560 * (2 * nu ^ 2 + nu - 1)) := by rfl
/-- 3D isotropic coefficient `c₅` in terms of `(Y_{3D}, \nu_{3D}, L)`. -/
noncomputable def c5_3D_young (Y nu L : ℝ) : ℝ :=
  L ^ 2 * (23 * nu - 7) * Y / (560 * (2 * nu ^ 2 + nu - 1))
theorem c5_3D_young_def :
    c5_3D_young = fun y ν l ↦ l ^ 2 * (23 * ν - 7) * y / (560 * (2 * ν ^ 2 + ν - 1)) := by rfl
@[simp, grind =] theorem c5_3D_young_apply (Y nu L : ℝ) :
    c5_3D_young Y nu L = L ^ 2 * (23 * nu - 7) * Y / (560 * (2 * nu ^ 2 + nu - 1)) := by rfl
/-- 3D isotropic coefficient `c₆` in terms of `(Y_{3D}, \nu_{3D}, L)`. -/
noncomputable def c6_3D_young (Y nu L : ℝ) : ℝ :=
  L ^ 2 * (79 * nu - 21) * Y / (560 * (2 * nu ^ 2 + nu - 1))
theorem c6_3D_young_def :
    c6_3D_young = fun y ν l ↦ l ^ 2 * (79 * ν - 21) * y / (560 * (2 * ν ^ 2 + ν - 1)) := by rfl
@[simp, grind =] theorem c6_3D_young_apply (Y nu L : ℝ) :
    c6_3D_young Y nu L = L ^ 2 * (79 * nu - 21) * Y / (560 * (2 * nu ^ 2 + nu - 1)) := by rfl
/-- 3D isotropic coefficient `c₇` in terms of `(Y_{3D}, \nu_{3D}, L)`. -/
noncomputable def c7_3D_young (Y nu L : ℝ) : ℝ :=
  L ^ 2 * (7 - 33 * nu) * Y / (560 * (2 * nu ^ 2 + nu - 1))
theorem c7_3D_young_def :
    c7_3D_young = fun y ν l ↦ l ^ 2 * (7 - 33 * ν) * y / (560 * (2 * ν ^ 2 + ν - 1)) := by rfl
@[simp, grind =] theorem c7_3D_young_apply (Y nu L : ℝ) :
    c7_3D_young Y nu L = L ^ 2 * (7 - 33 * nu) * Y / (560 * (2 * nu ^ 2 + nu - 1)) := by rfl

/-- Equivalence of `c3OfFiveD..c7OfFiveD` on `stiffnessD3D` with `c3_3D..c7_3D`. -/
theorem cOfFiveD_stiffnessD3D_eq (kBarEta kBarTau L : ℝ) :
    let d0 := stiffnessD3D kBarEta kBarTau L 0 0 0 0 0 0
    let d1 := stiffnessD3D kBarEta kBarTau L 1 1 0 1 1 0
    let d2 := stiffnessD3D kBarEta kBarTau L 0 0 0 1 1 0
    let d3 := stiffnessD3D kBarEta kBarTau L 1 1 0 0 1 1
    let d4 := stiffnessD3D kBarEta kBarTau L 0 0 1 1 2 2
    c3OfFiveD d0 d1 d2 d3 d4 = c3_3D kBarEta kBarTau L ∧
      c4OfFiveD d0 d1 d2 d3 d4 = c4_3D kBarEta kBarTau L ∧
      c5OfFiveD d0 d1 d2 d3 d4 = c5_3D kBarEta kBarTau L ∧
      c6OfFiveD d0 d1 d2 d3 d4 = c6_3D kBarEta kBarTau L ∧
      c7OfFiveD d0 d1 d2 d3 d4 = c7_3D kBarEta kBarTau L := by
  obtain ⟨e0, e1, e2, e3, e4⟩ := stiffnessD3D_five_eq kBarEta kBarTau L
  simp only [e0, e1, e2, e3, e4, c3OfFiveD_apply, c4OfFiveD_apply, c5OfFiveD_apply,
    c6OfFiveD_apply, c7OfFiveD_apply, c3_3D_apply, c4_3D_apply, c5_3D_apply, c6_3D_apply,
    c7_3D_apply]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Equivalence of `c3_3D` with `c3_3D_young`. -/
theorem c3_3D_young_eq {Y nu L : ℝ} (hL : L ≠ 0) (h12 : 1 - 2 * nu ≠ 0) (h11 : nu + 1 ≠ 0) :
    c3_3D (kBarEtaOfYoungPoisson3D Y nu L) (kBarTauOfYoungPoisson3D Y nu L) L =
      c3_3D_young Y nu L := by
  simp only [c3_3D_apply, c3_3D_young_apply, kBarEtaOfYoungPoisson3D_apply,
    kBarTauOfYoungPoisson3D_apply, two_sq_add_sub_one_eq]; field_simp [hL, h12, h11]; ring
/-- Equivalence of `c4_3D` with `c4_3D_young`. -/
theorem c4_3D_young_eq {Y nu L : ℝ} (hL : L ≠ 0) (h12 : 1 - 2 * nu ≠ 0) (h11 : nu + 1 ≠ 0) :
    c4_3D (kBarEtaOfYoungPoisson3D Y nu L) (kBarTauOfYoungPoisson3D Y nu L) L =
      c4_3D_young Y nu L := by
  simp only [c4_3D_apply, c4_3D_young_apply, kBarEtaOfYoungPoisson3D_apply,
    kBarTauOfYoungPoisson3D_apply, two_sq_add_sub_one_eq]; field_simp [hL, h12, h11]; ring
/-- Equivalence of `c5_3D` with `c5_3D_young`. -/
theorem c5_3D_young_eq {Y nu L : ℝ} (hL : L ≠ 0) (h12 : 1 - 2 * nu ≠ 0) (h11 : nu + 1 ≠ 0) :
    c5_3D (kBarEtaOfYoungPoisson3D Y nu L) (kBarTauOfYoungPoisson3D Y nu L) L =
      c5_3D_young Y nu L := by
  simpa only [c4_3D_apply, c4_3D_young_apply, c5_3D_apply, c5_3D_young_apply] using
    c4_3D_young_eq (Y := Y) (nu := nu) (L := L) hL h12 h11
/-- Equivalence of `c6_3D` with `c6_3D_young`. -/
theorem c6_3D_young_eq {Y nu L : ℝ} (hL : L ≠ 0) (h12 : 1 - 2 * nu ≠ 0) (h11 : nu + 1 ≠ 0) :
    c6_3D (kBarEtaOfYoungPoisson3D Y nu L) (kBarTauOfYoungPoisson3D Y nu L) L =
      c6_3D_young Y nu L := by
  simp only [c6_3D_apply, c6_3D_young_apply, kBarEtaOfYoungPoisson3D_apply,
    kBarTauOfYoungPoisson3D_apply, two_sq_add_sub_one_eq]; field_simp [hL, h12, h11]; ring
/-- Equivalence of `c7_3D` with `c7_3D_young`. -/
theorem c7_3D_young_eq {Y nu L : ℝ} (hL : L ≠ 0) (h12 : 1 - 2 * nu ≠ 0) (h11 : nu + 1 ≠ 0) :
    c7_3D (kBarEtaOfYoungPoisson3D Y nu L) (kBarTauOfYoungPoisson3D Y nu L) L =
      c7_3D_young Y nu L := by
  simpa only [c3_3D_apply, c3_3D_young_apply, c7_3D_apply, c7_3D_young_apply] using
    c3_3D_young_eq (Y := Y) (nu := nu) (L := L) hL h12 h11

/-- Mindlin strain-gradient parameter `a₁ = 2 c₃`. -/
def mindlinA1 (c₃ : ℝ) : ℝ := 2 * c₃
theorem mindlinA1_def : mindlinA1 = fun c₃ ↦ 2 * c₃ := by rfl
@[simp, grind =] theorem mindlinA1_apply (c₃ : ℝ) : mindlinA1 c₃ = 2 * c₃ := by rfl
/-- Mindlin strain-gradient parameter `a₂ = 2 c₄`. -/
def mindlinA2 (c₄ : ℝ) : ℝ := 2 * c₄
theorem mindlinA2_def : mindlinA2 = fun c₄ ↦ 2 * c₄ := by rfl
@[simp, grind =] theorem mindlinA2_apply (c₄ : ℝ) : mindlinA2 c₄ = 2 * c₄ := by rfl
/-- Mindlin strain-gradient parameter `a₃ = 2 c₅`. -/
def mindlinA3 (c₅ : ℝ) : ℝ := 2 * c₅
theorem mindlinA3_def : mindlinA3 = fun c₅ ↦ 2 * c₅ := by rfl
@[simp, grind =] theorem mindlinA3_apply (c₅ : ℝ) : mindlinA3 c₅ = 2 * c₅ := by rfl
/-- Mindlin strain-gradient parameter `a₄ = c₆`. -/
def mindlinA4 (c₆ : ℝ) : ℝ := c₆
theorem mindlinA4_def : mindlinA4 = fun c₆ ↦ c₆ := by rfl
@[simp, grind =] theorem mindlinA4_apply (c₆ : ℝ) : mindlinA4 c₆ = c₆ := by rfl
/-- Mindlin strain-gradient parameter `a₅ = 2 c₇`. -/
def mindlinA5 (c₇ : ℝ) : ℝ := 2 * c₇
theorem mindlinA5_def : mindlinA5 = fun c₇ ↦ 2 * c₇ := by rfl
@[simp, grind =] theorem mindlinA5_apply (c₇ : ℝ) : mindlinA5 c₇ = 2 * c₇ := by rfl

/-- Evaluation of Mindlin parameters `a₁..a₅` in terms of `(\bar{k}_\eta, \bar{k}_\tau, L)`. -/
theorem mindlinA_3D_eq (kBarEta kBarTau L : ℝ) :
    mindlinA1 (c3_3D kBarEta kBarTau L) = (L ^ 4 / 840) * (kBarEta - 32 * kBarTau) ∧
      mindlinA2 (c4_3D kBarEta kBarTau L) = (L ^ 4 / 840) * (kBarEta + 24 * kBarTau) ∧
      mindlinA3 (c5_3D kBarEta kBarTau L) = (L ^ 4 / 840) * (kBarEta + 24 * kBarTau) ∧
      mindlinA4 (c6_3D kBarEta kBarTau L) = (L ^ 4 / 1680) * (kBarEta + 80 * kBarTau) ∧
      mindlinA5 (c7_3D kBarEta kBarTau L) = (L ^ 4 / 840) * (kBarEta - 32 * kBarTau) := by
  simp only [mindlinA1_apply, mindlinA2_apply, mindlinA3_apply, mindlinA4_apply, mindlinA5_apply,
    c3_3D_apply, c4_3D_apply, c5_3D_apply, c6_3D_apply, c7_3D_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | exact trivial | { field_simp; ring }

private lemma div560_eq (A B : ℝ) : 2 * (A / (560 * B)) = A / (280 * B) := by
  by_cases h : B = 0 <;> [simp [h]; (field_simp [h]; ring)]

/-- Evaluation of Mindlin parameters `a₁..a₅` in terms of `(Y_{3D}, \nu_{3D}, L)`. -/
theorem mindlinA_3D_young_eq (Y nu L : ℝ) :
    mindlinA1 (c3_3D_young Y nu L) =
        L ^ 2 * (7 - 33 * nu) * Y / (280 * (2 * nu ^ 2 + nu - 1)) ∧
      mindlinA2 (c4_3D_young Y nu L) =
        L ^ 2 * (23 * nu - 7) * Y / (280 * (2 * nu ^ 2 + nu - 1)) ∧
      mindlinA3 (c5_3D_young Y nu L) =
        L ^ 2 * (23 * nu - 7) * Y / (280 * (2 * nu ^ 2 + nu - 1)) ∧
      mindlinA4 (c6_3D_young Y nu L) =
        L ^ 2 * (79 * nu - 21) * Y / (560 * (2 * nu ^ 2 + nu - 1)) ∧
      mindlinA5 (c7_3D_young Y nu L) =
        L ^ 2 * (7 - 33 * nu) * Y / (280 * (2 * nu ^ 2 + nu - 1)) := by
  simp only [mindlinA1_apply, mindlinA2_apply, mindlinA3_apply, mindlinA4_apply, mindlinA5_apply,
    c3_3D_young_apply, c4_3D_young_apply, c5_3D_young_apply, c6_3D_young_apply, c7_3D_young_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | exact trivial | exact div560_eq _ _

private def kronZ (i j : Fin 3) : ℤ := if i = j then 1 else 0
private def kronPair4Z (a b c d : Fin 3) : ℤ :=
  kronZ a b * kronZ c d + kronZ a c * kronZ b d + kronZ a d * kronZ b c
private def kronPair6Z (a b c d e f : Fin 3) : ℤ :=
  let k := kronZ
  k a b * (k c d * k e f + k c e * k d f + k c f * k d e) + k a c * (k b d * k e f +
    k b e * k d f + k b f * k d e) + k a d * (k b c * k e f + k b e * k c f + k b f * k c e) +
    k a e * (k b c * k d f + k b d * k c f + k b f * k c d) + k a f * (k b c * k d e +
    k b d * k c e + k b e * k c d)
private def d3DTauCoeff (a b c' i j h : Fin 3) : ℤ :=
  28 * ((kronZ i a * kronPair4Z c' b h j + kronZ j a * kronPair4Z c' b h i - kronZ h a *
    kronPair4Z c' b j i) + (kronZ i b * kronPair4Z c' a h j + kronZ j b * kronPair4Z c' a h i -
    kronZ h b * kronPair4Z c' a j i) - (kronZ i c' * kronPair4Z b a h j + kronZ j c' *
    kronPair4Z b a h i - kronZ h c' * kronPair4Z b a j i)) - 4 * kronPair6Z i j h a b c'
private def isoZ (c₃ c₄ c₅ c₆ c₇ : ℤ) (i j k l m n : Fin 3) : ℤ :=
  let δ := kronZ
  c₃ * (δ i j * δ k l * δ m n + δ i n * δ j k * δ l m + δ i j * δ k m * δ l n +
      δ i k * δ j n * δ l m) + c₄ * (δ i j * δ k n * δ m l) + c₅ * (δ i k * δ j l * δ m n +
      δ i m * δ j k * δ l n + δ i k * δ j m * δ l n + δ i l * δ j k * δ m n) +
    c₆ * (δ i l * δ j m * δ k n + δ i m * δ j l * δ k n) + c₇ * (δ i l * δ j n * δ m k +
      δ i m * δ j n * δ l k + δ i n * δ j l * δ k m + δ i n * δ j m * δ k l)
private lemma d3DEtaCoeff_eq_iso :
    ∀ a b c' i j h : Fin 3, kronPair6Z i j h a b c' = isoZ 1 1 1 1 1 a b c' i j h := by decide
private lemma d3DTauCoeff_eq_iso : ∀ a b c' i j h : Fin 3,
    d3DTauCoeff a b c' i j h = isoZ (-32) 24 24 80 (-32) a b c' i j h := by decide
private lemma kronZ_cast (p q : Fin 3) : ((kronZ p q : ℤ) : ℝ) = kron p q := by
  dsimp only [kronZ]; rw [kron_apply]; split_ifs <;> norm_num
private lemma kronPair4Z_cast (p q r s : Fin 3) :
    ((kronPair4Z p q r s : ℤ) : ℝ) = kronPair4 p q r s := by
  dsimp only [kronPair4Z]; rw [kronPair4_apply]; push_cast; simp only [kronZ_cast]
private lemma kronPair6Z_cast (a b c d e f : Fin 3) :
    ((kronPair6Z a b c d e f : ℤ) : ℝ) = kronPair6 a b c d e f := by
  dsimp only [kronPair6Z]; rw [kronPair6_apply]; push_cast; simp only [kronZ_cast]; ring

/-- Master representation theorem: `stiffnessD3D` equals `isotropicSixthOrder` evaluated at
`(c3_3D, c4_3D, c5_3D, c6_3D, c7_3D)` on all `729` entries of `Fin 3`. -/
theorem stiffnessD3D_eq_isotropicSixthOrder (kBarEta kBarTau L : ℝ) (a b c' i j h : Fin 3) :
    stiffnessD3D kBarEta kBarTau L a b c' i j h = isotropicSixthOrder (c3_3D kBarEta kBarTau L)
        (c4_3D kBarEta kBarTau L) (c5_3D kBarEta kBarTau L) (c6_3D kBarEta kBarTau L)
        (c7_3D kBarEta kBarTau L) a b c' i j h := by
  have hd : stiffnessD3D kBarEta kBarTau L a b c' i j h = (L ^ 4 / 1680) *
      ((kronPair6Z i j h a b c' : ℝ) * kBarEta + (d3DTauCoeff a b c' i j h : ℝ) * kBarTau) := by
    rw [stiffnessD3D_eq_kron]; dsimp only [d3DTauCoeff]
    push_cast; simp only [kronZ_cast, kronPair4Z_cast, kronPair6Z_cast]; ring
  have hi : isotropicSixthOrder (c3_3D kBarEta kBarTau L) (c4_3D kBarEta kBarTau L)
        (c5_3D kBarEta kBarTau L) (c6_3D kBarEta kBarTau L) (c7_3D kBarEta kBarTau L)
        a b c' i j h = (L ^ 4 / 1680) * ((isoZ 1 1 1 1 1 a b c' i j h : ℝ) * kBarEta +
          (isoZ (-32) 24 24 80 (-32) a b c' i j h : ℝ) * kBarTau) := by
    rw [isotropicSixthOrder_apply, c3_3D_apply, c4_3D_apply, c5_3D_apply, c6_3D_apply, c7_3D_apply]
    dsimp only [isoZ]; push_cast; simp only [kronZ_cast]; ring
  rw [hd, hi, d3DEtaCoeff_eq_iso, d3DTauCoeff_eq_iso]

/-- Non-vacuity witness for Section 6 at `kBarEta = 5`, `kBarTau = 1`, `L = 1` with positive
3D Lamé and Young parameters. -/
theorem nonvacuity_isotropic3D :
    0 < lameLambda3D 5 1 1 ∧ 0 < lameMu3D 5 1 1 ∧ 0 < young3D 5 1 1 ∧
      0 < poisson3D 5 1 1 ∧ poisson3D 5 1 1 < 1 / 2 ∧
      Elasticity.IsIsotropicTensor (stiffnessC3D 5 1 1) ∧
      (∀ a b i j h : Fin 3, stiffnessM3D 5 1 1 a b i j h = 0) ∧
      (∀ a b c' i j h : Fin 3, stiffnessD3D 5 1 1 a b c' i j h =
        isotropicSixthOrder (c3_3D 5 1 1) (c4_3D 5 1 1) (c5_3D 5 1 1)
          (c6_3D 5 1 1) (c7_3D 5 1 1) a b c' i j h) :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    isIsotropicTensor_stiffnessC3D 5 1 1, stiffnessM3D_eq_zero 5 1 1,
    stiffnessD3D_eq_isotropicSixthOrder 5 1 1⟩

end StiffnessD3DAndMindlin
end Papers.arxiv_2506_14932
