/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Avitabile, Francesca Cavallini,
   Svetlana Dubinkina, Gabriel J. Lord, "Neural Field Equations with random data",
   arXiv:2505.16343, https://arxiv.org/abs/2505.16343. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralEquation.HammersteinCollocation.Evolution
public import Papers.arxiv_2505_16343.RandomData

import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# Volterra Integral Operator for Random Neural Field Equations

Formalizes Theorem `thm:volterra` from Section 4 of *Neural Field Equations with random data*
(`arXiv:2505.16343`, `manuscript.tex:1051-1641`) under standard Lean axioms:

1. **Volterra integral operator (`volterraPhi`, `eq:PsiAux`)**: defines
   `φ(u, ω)(t) = v(ω_v) + ∫₀ᵗ N(s, u(s), ω) ds` mapping `C⁰([0, T], X) × Ω` into `C¹([0, T], X)`.
2. **Property 1 (`prop:phi_u_cont`)**: pathwise Lipschitz continuity of `u ↦ φ(u, ω)` into
   `C⁰([0, T], X)` and `C¹([0, T], X)`.
3. **Property 2 (`prop:phi_rand_1`)**: strong `ℙ`-measurability of `ω ↦ φ(u, ω)` for fixed
   `u ∈ C⁰([0, T], X)`, proved by factoring through the continuous auxiliary operator `volterraPsi`
   (`eq:PsiAux`).
4. **Property 3 (`prop:phi_rand_2`)**: strong `ℙ`-measurability of `ω ↦ φ(u(ω), ω)` when `u` is
   strongly `ℙ`-measurable, via simple-function approximation.
5. **Property 4 (`prop:volterra_sol`)**: pathwise and `ℙ`-a.s. equivalence between solutions of
   the neural field Cauchy problem and fixed points of `volterraPhi`, together with the bridge to
   `IntegralEquation.IsSemilinearEvolutionSolution`.

## Main declarations

* `Papers.arxiv_2505_16343.randVectorFieldTraj`, `Papers.arxiv_2505_16343.volterraPhi`,
  `Papers.arxiv_2505_16343.volterraPsi`, `Papers.arxiv_2505_16343.IsNRNFPathSolution`,
  `Papers.arxiv_2505_16343.randKernelOp`.
* `Papers.arxiv_2505_16343.continuous_volterraPhi`,
  `Papers.arxiv_2505_16343.aestronglyMeasurable_volterraPhi`,
  `Papers.arxiv_2505_16343.aestronglyMeasurable_volterraPhi_comp`,
  `Papers.arxiv_2505_16343.isNRNFPathSolution_iff_eq_volterraPhi`,
  `Papers.arxiv_2505_16343.isNRNFSolution_iff_ae_eq_volterraPhi`.

## Source correspondence

* `thm:volterra` (`manuscript.tex:1051-1641`): `volterraPhi` and Properties 1–4
  (`prop:phi_u_cont`, `prop:phi_rand_1`, `prop:phi_rand_2`, `prop:volterra_sol`).
* `eq:PsiAux` (`manuscript.tex:1129-1190`): `volterraPsi`, `continuous_volterraPsi`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2505_16343

universe u

section VolterraOperator

variable {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
  {T : ℝ} (hT : 0 < T) (mode : ModelMode) (c : PhaseChoice)
  {Ωw Ωf Ωg Ωv : Type u}

/-- Continuous trajectory `s ↦ N(s, u(s), ω)` in `C([0, T], X)` for a fixed `u ∈ C([0, T], X)`
and sample `ω`. -/
def randVectorFieldTraj (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (u : C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    C(Set.Icc (0 : ℝ) T, PhaseSpace D c) where
  toFun s := randVectorField D mode c w f g s (u s) ω
  continuous_toFun :=
    (continuous_randVectorField D mode c w f g ω).comp (continuous_id.prodMk u.continuous)

@[simp]
theorem randVectorFieldTraj_apply (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (u : C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) (s : Set.Icc (0 : ℝ) T) :
    randVectorFieldTraj mode c w f g u ω s = randVectorField D mode c w f g s (u s) ω :=
  rfl

/-- Volterra integral operator `φ(u, ω)(t) = v(ω_v) + ∫₀ᵗ N(s, u(s), ω) ds` taking values in
`C¹([0, T], X)` (`thm:volterra`). -/
def volterraPhi (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (v : Ωv → PhaseSpace D c)
    (u : C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    ContDiffOneIcc T hT (PhaseSpace D c) :=
  ContDiffOneIcc.integral (v (eventV mode ω)) (randVectorFieldTraj mode c w f g u ω)

theorem volterraPhi_def (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (v : Ωv → PhaseSpace D c)
    (u : C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    volterraPhi hT mode c w f g v u ω =
      ContDiffOneIcc.integral (v (eventV mode ω)) (randVectorFieldTraj mode c w f g u ω) :=
  rfl

theorem volterraPhi_apply (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (v : Ωv → PhaseSpace D c)
    (u : C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) (t : Set.Icc (0 : ℝ) T) :
    volterraPhi hT mode c w f g v u ω t =
      v (eventV mode ω) +
        ∫ s in (0 : ℝ)..t.1,
          randVectorField D mode c w f g (Set.projIcc 0 T hT.le s)
            (u (Set.projIcc 0 T hT.le s)) ω := by
  simp [volterraPhi, ContDiffOneIcc.integral_apply]

@[simp]
theorem derivFun_volterraPhi (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (v : Ωv → PhaseSpace D c)
    (u : C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    (volterraPhi hT mode c w f g v u ω).derivFun = randVectorFieldTraj mode c w f g u ω :=
  rfl

@[simp]
theorem derivFun_volterraPhi_apply (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (v : Ωv → PhaseSpace D c)
    (u : C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) (t : Set.Icc (0 : ℝ) T) :
    (volterraPhi hT mode c w f g v u ω).derivFun t =
      randVectorField D mode c w f g t (u t) ω :=
  rfl

@[simp]
theorem volterraPhi_zero (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (v : Ωv → PhaseSpace D c)
    (u : C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    volterraPhi hT mode c w f g v u ω ⟨0, left_mem_Icc.mpr hT.le⟩ = v (eventV mode ω) := by
  rw [volterraPhi_apply, intervalIntegral.integral_same, add_zero]

theorem nonneg_κN (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    0 ≤ κN D mode c w f ω := by
  cases mode with
  | linear =>
      rw [κN_linear]
      have hw : 0 ≤ κw w (eventW .linear ω) := nonneg_κw w _
      positivity
  | nonlinear =>
      rw [κN_nonlinear]
      have hκD : 0 ≤ κD D := (pos_κD D).le
      have hw : 0 ≤ κw w (eventW .nonlinear ω) := nonneg_κw w _
      have hf' : 0 ≤ κf' f (eventF ω) := nonneg_κf' f _
      positivity

theorem nonneg_BN {ν : ℝ} (hν : 0 ≤ ν) (w : Ωw → KernelSpace D c)
    (f : Ωf → BoundedContDiffOne) (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    0 ≤ BN D mode c ν w f g ω := by
  cases mode with
  | linear =>
      rw [BN_linear]
      have hw : 0 ≤ κw w (eventW .linear ω) := nonneg_κw w _
      have hg : 0 ≤ κg g (eventG .linear ω) := nonneg_κg g _
      positivity
  | nonlinear =>
      rw [BN_nonlinear]
      have hκD : 0 ≤ κD D := (pos_κD D).le
      have hw : 0 ≤ κw w (eventW .nonlinear ω) := nonneg_κw w _
      have hf : 0 ≤ κf f (eventF ω) := nonneg_κf f _
      have hg : 0 ≤ κg g (eventG .nonlinear ω) := nonneg_κg g _
      positivity

/-! #### Property 1 (`prop:phi_u_cont`): Lipschitz continuity in `u` -/

theorem norm_volterraPhi_sub_apply_le (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (v : Ωv → PhaseSpace D c)
    (u₁ u₂ : C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) (t : Set.Icc (0 : ℝ) T) :
    ‖volterraPhi hT mode c w f g v u₁ ω t - volterraPhi hT mode c w f g v u₂ ω t‖ ≤
      t.1 * κN D mode c w f ω * ‖u₁ - u₂‖ := by
  have hi₁ : IntervalIntegrable
      (fun s ↦ randVectorFieldTraj mode c w f g u₁ ω (Set.projIcc 0 T hT.le s))
      volume 0 t.1 :=
    ((randVectorFieldTraj mode c w f g u₁ ω).continuous.comp continuous_projIcc).intervalIntegrable
      0 t.1
  have hi₂ : IntervalIntegrable
      (fun s ↦ randVectorFieldTraj mode c w f g u₂ ω (Set.projIcc 0 T hT.le s))
      volume 0 t.1 :=
    ((randVectorFieldTraj mode c w f g u₂ ω).continuous.comp continuous_projIcc).intervalIntegrable
      0 t.1
  have hdiff : volterraPhi hT mode c w f g v u₁ ω t - volterraPhi hT mode c w f g v u₂ ω t =
      ∫ s in (0 : ℝ)..t.1,
        (randVectorFieldTraj mode c w f g u₁ ω (Set.projIcc 0 T hT.le s) -
         randVectorFieldTraj mode c w f g u₂ ω (Set.projIcc 0 T hT.le s)) := by
    rw [volterraPhi_apply, volterraPhi_apply, add_sub_add_left_eq_sub]
    simp only [← randVectorFieldTraj_apply]
    rw [← intervalIntegral.integral_sub hi₁ hi₂]
  rw [hdiff]
  have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) t.1,
      ‖randVectorFieldTraj mode c w f g u₁ ω (Set.projIcc 0 T hT.le s) -
       randVectorFieldTraj mode c w f g u₂ ω (Set.projIcc 0 T hT.le s)‖ ≤
        κN D mode c w f ω * ‖u₁ - u₂‖ := fun s _ ↦ by
    simp only [randVectorFieldTraj_apply]
    refine (norm_randVectorField_sub_le D mode c w f g
      (Set.projIcc 0 T hT.le s) _ _ ω).trans ?_
    gcongr
    · exact nonneg_κN mode c w f ω
    · exact (u₁ - u₂).norm_coe_le_norm (Set.projIcc 0 T hT.le s)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [sub_zero, abs_of_nonneg t.2.1] at hint
  exact hint.trans_eq (by ring)

theorem norm_volterraPhi_sub_toFun_le (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (v : Ωv → PhaseSpace D c)
    (u₁ u₂ : C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    ‖(volterraPhi hT mode c w f g v u₁ ω).toFun -
       (volterraPhi hT mode c w f g v u₂ ω).toFun‖ ≤
      T * κN D mode c w f ω * ‖u₁ - u₂‖ := by
  have hnonneg : 0 ≤ T * κN D mode c w f ω * ‖u₁ - u₂‖ :=
    mul_nonneg (mul_nonneg hT.le (nonneg_κN mode c w f ω)) (norm_nonneg _)
  refine (ContinuousMap.norm_le _ hnonneg).mpr fun t ↦ ?_
  calc ‖(volterraPhi hT mode c w f g v u₁ ω).toFun t -
          (volterraPhi hT mode c w f g v u₂ ω).toFun t‖
      = ‖volterraPhi hT mode c w f g v u₁ ω t - volterraPhi hT mode c w f g v u₂ ω t‖ := rfl
    _ ≤ t.1 * κN D mode c w f ω * ‖u₁ - u₂‖ :=
        norm_volterraPhi_sub_apply_le hT mode c w f g v u₁ u₂ ω t
    _ ≤ T * κN D mode c w f ω * ‖u₁ - u₂‖ := by
        have ht : t.1 ≤ T := t.2.2
        have hκ : 0 ≤ κN D mode c w f ω := nonneg_κN mode c w f ω
        gcongr

theorem norm_volterraPhi_derivFun_sub_le (w : Ωw → KernelSpace D c)
    (f : Ωf → BoundedContDiffOne) (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (v : Ωv → PhaseSpace D c) (u₁ u₂ : C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    ‖(volterraPhi hT mode c w f g v u₁ ω).derivFun -
       (volterraPhi hT mode c w f g v u₂ ω).derivFun‖ ≤
      κN D mode c w f ω * ‖u₁ - u₂‖ := by
  have hnonneg : 0 ≤ κN D mode c w f ω * ‖u₁ - u₂‖ :=
    mul_nonneg (nonneg_κN mode c w f ω) (norm_nonneg _)
  refine (ContinuousMap.norm_le _ hnonneg).mpr fun t ↦ ?_
  change ‖randVectorField D mode c w f g t (u₁ t) ω -
    randVectorField D mode c w f g t (u₂ t) ω‖ ≤ _
  refine (norm_randVectorField_sub_le D mode c w f g t (u₁ t) (u₂ t) ω).trans ?_
  have hκ : 0 ≤ κN D mode c w f ω := nonneg_κN mode c w f ω
  gcongr
  exact (u₁ - u₂).norm_coe_le_norm t

theorem norm_volterraPhi_sub_le (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (v : Ωv → PhaseSpace D c)
    (u₁ u₂ : C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    ‖volterraPhi hT mode c w f g v u₁ ω - volterraPhi hT mode c w f g v u₂ ω‖ ≤
      (1 + T) * κN D mode c w f ω * ‖u₁ - u₂‖ := by
  rw [ContDiffOneIcc.norm_eq, ContDiffOneIcc.toFun_sub, ContDiffOneIcc.derivFun_sub]
  have h1 := norm_volterraPhi_sub_toFun_le hT mode c w f g v u₁ u₂ ω
  have h2 := norm_volterraPhi_derivFun_sub_le hT mode c w f g v u₁ u₂ ω
  linarith

theorem lipschitzWith_volterraPhi (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (v : Ωv → PhaseSpace D c)
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    LipschitzWith ⟨(1 + T) * κN D mode c w f ω,
        mul_nonneg (by positivity) (nonneg_κN mode c w f ω)⟩
      (fun u ↦ volterraPhi hT mode c w f g v u ω) := by
  refine LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  exact norm_volterraPhi_sub_le hT mode c w f g v u₁ u₂ ω

/-- Property 1 (`prop:phi_u_cont`, `C¹` codomain): for every `ω`, `u ↦ φ(u, ω)` is continuous from
`C⁰([0, T], X)` to `C¹([0, T], X)`. -/
theorem continuous_volterraPhi (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (v : Ωv → PhaseSpace D c)
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    Continuous (fun u ↦ volterraPhi hT mode c w f g v u ω) :=
  (lipschitzWith_volterraPhi hT mode c w f g v ω).continuous

/-- Property 1 (`prop:phi_u_cont`, `C⁰` codomain): for every `ω`, `u ↦ φ(u, ω)` is continuous from
`C⁰([0, T], X)` to `C⁰([0, T], X)`. -/
theorem continuous_volterraPhi_toFun (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (v : Ωv → PhaseSpace D c)
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    Continuous (fun u ↦ (volterraPhi hT mode c w f g v u ω).toFun) :=
  ContDiffOneIcc.toC0CLM.continuous.comp (continuous_volterraPhi hT mode c w f g v ω)

/-- Almost-everywhere formulation of Property 1 (`prop:phi_u_cont`). -/
theorem ae_continuous_volterraPhi
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (v : Ωv → PhaseSpace D c) :
    ∀ᵐ ω ∂(eventMeasure mode μw μf μg μv),
      Continuous (fun u ↦ volterraPhi hT mode c w f g v u ω) ∧
      Continuous (fun u ↦ (volterraPhi hT mode c w f g v u ω).toFun) :=
  .of_forall fun ω ↦
    ⟨continuous_volterraPhi hT mode c w f g v ω,
     continuous_volterraPhi_toFun hT mode c w f g v ω⟩

/-! #### Property 2 (`prop:phi_rand_1`): Strong measurability for fixed `u` via `ψ` -/

/-- Integrand `s ↦ -u(s) + A(λ(s)) + γ(s)` of the auxiliary operator `ψ` (`eq:PsiAux`). -/
def volterraPsiIntegrand (u : C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (A : Set.range (kernelOp D c)) (lam gam : C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) :
    C(Set.Icc (0 : ℝ) T, PhaseSpace D c) :=
  -u + A.1.compLeftContinuous ℝ (Set.Icc (0 : ℝ) T) lam + gam

@[simp]
theorem volterraPsiIntegrand_apply (u : C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (A : Set.range (kernelOp D c)) (lam gam : C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (s : Set.Icc (0 : ℝ) T) :
    volterraPsiIntegrand c u A lam gam s = -u s + A.1 (lam s) + gam s := rfl

/-- Auxiliary operator `ψ : C⁰ × X × H(W) × C⁰ × C⁰ → C¹` (`eq:PsiAux`). -/
def volterraPsi
    (p : C(Set.Icc (0 : ℝ) T, PhaseSpace D c) × PhaseSpace D c ×
      Set.range (kernelOp D c) × C(Set.Icc (0 : ℝ) T, PhaseSpace D c) ×
      C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) :
    ContDiffOneIcc T hT (PhaseSpace D c) :=
  ContDiffOneIcc.integral p.2.1 (volterraPsiIntegrand c p.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)

/-- `C⁰`-valued projection of `volterraPsi`. -/
def volterraPsiC0
    (p : C(Set.Icc (0 : ℝ) T, PhaseSpace D c) × PhaseSpace D c ×
      Set.range (kernelOp D c) × C(Set.Icc (0 : ℝ) T, PhaseSpace D c) ×
      C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) :
    C(Set.Icc (0 : ℝ) T, PhaseSpace D c) :=
  (volterraPsi hT c p).toFun

@[simp]
theorem volterraPsiC0_eq_toFun
    (p : C(Set.Icc (0 : ℝ) T, PhaseSpace D c) × PhaseSpace D c ×
      Set.range (kernelOp D c) × C(Set.Icc (0 : ℝ) T, PhaseSpace D c) ×
      C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) :
    volterraPsiC0 hT c p = (volterraPsi hT c p).toFun := rfl

private lemma continuous_contDiffOneIcc_integral :
    Continuous (fun q : PhaseSpace D c × C(Set.Icc (0 : ℝ) T, PhaseSpace D c) ↦
      ContDiffOneIcc.integral (T := T) (hT := hT) q.1 q.2) := by
  rw [continuous_iff_continuousAt]
  intro ⟨v₀, g₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  let δ : ℝ := ε / (2 * (2 + T))
  have hδ : 0 < δ := div_pos hε (by positivity)
  refine ⟨δ, hδ, fun {q} hq ↦ ?_⟩
  rcases q with ⟨v, g⟩
  have hdv : ‖v - v₀‖ < δ :=
    (le_max_left _ _).trans_lt (by simpa [Prod.dist_eq, dist_eq_norm] using hq)
  have hdg : ‖g - g₀‖ < δ :=
    (le_max_right _ _).trans_lt (by simpa [Prod.dist_eq, dist_eq_norm] using hq)
  have hsub : ContDiffOneIcc.integral (T := T) (hT := hT) v g -
      ContDiffOneIcc.integral (T := T) (hT := hT) v₀ g₀ =
      ContDiffOneIcc.integral (T := T) (hT := hT) (v - v₀) (g - g₀) := by
    ext t
    rw [ContDiffOneIcc.sub_apply, ContDiffOneIcc.integral_apply, ContDiffOneIcc.integral_apply,
      ContDiffOneIcc.integral_apply]
    have hi : IntervalIntegrable (fun s ↦ g (Set.projIcc 0 T hT.le s)) volume 0 t.1 :=
      (g.continuous.comp continuous_projIcc).intervalIntegrable 0 t.1
    have hi₀ : IntervalIntegrable (fun s ↦ g₀ (Set.projIcc 0 T hT.le s)) volume 0 t.1 :=
      (g₀.continuous.comp continuous_projIcc).intervalIntegrable 0 t.1
    rw [add_sub_add_comm, ← intervalIntegral.integral_sub hi hi₀]
    rfl
  rw [dist_eq_norm, hsub, ContDiffOneIcc.norm_eq, ContDiffOneIcc.derivFun_integral]
  have htoFun : ‖(ContDiffOneIcc.integral (T := T) (hT := hT) (v - v₀) (g - g₀)).toFun‖ ≤
      ‖v - v₀‖ + T * ‖g - g₀‖ := by
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
    rw [ContDiffOneIcc.toFun_apply, ContDiffOneIcc.integral_apply]
    refine (norm_add_le _ _).trans ?_
    gcongr
    have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) t.1,
        ‖(g - g₀) (Set.projIcc 0 T hT.le s)‖ ≤ ‖g - g₀‖ := fun s _ ↦
      (g - g₀).norm_coe_le_norm _
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [sub_zero, abs_of_nonneg t.2.1] at hint
    exact hint.trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right t.2.2 (norm_nonneg (g - g₀)))
  calc ‖(ContDiffOneIcc.integral (T := T) (hT := hT) (v - v₀) (g - g₀)).toFun‖ + ‖g - g₀‖
      ≤ (‖v - v₀‖ + T * ‖g - g₀‖) + ‖g - g₀‖ := by gcongr
    _ < δ + T * δ + δ := by gcongr
    _ = δ * (2 + T) := by ring
    _ = ε / 2 := by dsimp [δ]; field_simp
    _ < ε := half_lt_self hε

private lemma continuous_clm_compLeftContinuous :
    Continuous (fun q : (PhaseSpace D c →L[ℝ] PhaseSpace D c) ×
        C(Set.Icc (0 : ℝ) T, PhaseSpace D c) ↦
      q.1.compLeftContinuous ℝ (Set.Icc (0 : ℝ) T) q.2) := by
  rw [continuous_iff_continuousAt]
  intro ⟨A₀, lam₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  let M : ℝ := ‖lam₀‖ + 1 + ‖A₀‖
  have hM : 0 < M := by positivity
  let δ : ℝ := min 1 (ε / (2 * M))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  refine ⟨δ, hδ, fun {q} hq ↦ ?_⟩
  rcases q with ⟨A, lam⟩
  have hA : ‖A - A₀‖ < δ :=
    (le_max_left _ _).trans_lt (by simpa [Prod.dist_eq, dist_eq_norm] using hq)
  have hlam : ‖lam - lam₀‖ < δ :=
    (le_max_right _ _).trans_lt (by simpa [Prod.dist_eq, dist_eq_norm] using hq)
  have hlam_norm : ‖lam‖ ≤ ‖lam₀‖ + 1 := by
    calc ‖lam‖ = ‖(lam - lam₀) + lam₀‖ := by congr 1; abel
      _ ≤ ‖lam - lam₀‖ + ‖lam₀‖ := norm_add_le _ _
      _ ≤ δ + ‖lam₀‖ := by gcongr
      _ ≤ 1 + ‖lam₀‖ := by gcongr; exact min_le_left _ _
      _ = ‖lam₀‖ + 1 := add_comm _ _
  have hle : ‖A.compLeftContinuous ℝ (Set.Icc (0 : ℝ) T) lam -
      A₀.compLeftContinuous ℝ (Set.Icc (0 : ℝ) T) lam₀‖ ≤ ε / 2 := by
    refine (ContinuousMap.norm_le _ (half_pos hε).le).mpr fun t ↦ ?_
    change ‖A (lam t) - A₀ (lam₀ t)‖ ≤ ε / 2
    have hsplit : A (lam t) - A₀ (lam₀ t) = (A - A₀) (lam t) + A₀ (lam t - lam₀ t) := by
      simp [map_sub]
    calc ‖A (lam t) - A₀ (lam₀ t)‖
        = ‖(A - A₀) (lam t) + A₀ (lam t - lam₀ t)‖ := by rw [hsplit]
      _ ≤ ‖(A - A₀) (lam t)‖ + ‖A₀ (lam t - lam₀ t)‖ := norm_add_le _ _
      _ ≤ ‖A - A₀‖ * ‖lam t‖ + ‖A₀‖ * ‖lam t - lam₀ t‖ := by
          gcongr
          · exact (A - A₀).le_opNorm _
          · exact A₀.le_opNorm _
      _ ≤ ‖A - A₀‖ * (‖lam₀‖ + 1) + ‖A₀‖ * ‖lam - lam₀‖ := by
          gcongr
          · exact (lam.norm_coe_le_norm t).trans hlam_norm
          · exact (lam - lam₀).norm_coe_le_norm t
      _ ≤ δ * (‖lam₀‖ + 1) + ‖A₀‖ * δ := by
          gcongr
      _ = δ * M := by dsimp [M]; ring
      _ ≤ (ε / (2 * M)) * M := mul_le_mul_of_nonneg_right (min_le_right _ _) hM.le
      _ = ε / 2 := by field_simp
  rw [dist_eq_norm]
  exact hle.trans_lt (half_lt_self hε)

theorem continuous_volterraPsi : Continuous (volterraPsi (D := D) hT c) := by
  have hcomp : Continuous (fun p : C(Set.Icc (0 : ℝ) T, PhaseSpace D c) × PhaseSpace D c ×
      Set.range (kernelOp D c) × C(Set.Icc (0 : ℝ) T, PhaseSpace D c) ×
      C(Set.Icc (0 : ℝ) T, PhaseSpace D c) ↦
      p.2.2.1.1.compLeftContinuous ℝ (Set.Icc (0 : ℝ) T) p.2.2.2.1) :=
    (continuous_clm_compLeftContinuous (D := D) (T := T) c).comp
      ((continuous_subtype_val.comp
        (continuous_fst.comp (continuous_snd.comp continuous_snd))).prodMk
        (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))
  have hint : Continuous (fun p : C(Set.Icc (0 : ℝ) T, PhaseSpace D c) × PhaseSpace D c ×
      Set.range (kernelOp D c) × C(Set.Icc (0 : ℝ) T, PhaseSpace D c) ×
      C(Set.Icc (0 : ℝ) T, PhaseSpace D c) ↦
      volterraPsiIntegrand c p.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) :=
    (continuous_fst.neg.add hcomp).add
      (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  exact (continuous_contDiffOneIcc_integral (D := D) hT c).comp
    ((continuous_fst.comp continuous_snd).prodMk hint)

theorem continuous_volterraPsiC0 : Continuous (volterraPsiC0 (D := D) hT c) :=
  ContDiffOneIcc.toC0CLM.continuous.comp (continuous_volterraPsi (D := D) hT c)

theorem volterraPhi_eq_volterraPsi (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (v : Ωv → PhaseSpace D c)
    (u : C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    volterraPhi hT mode c w f g v u ω =
      volterraPsi hT c
        (u,
         v (eventV mode ω),
         ⟨randW D c w (eventW mode ω), ⟨w (eventW mode ω), rfl⟩⟩,
         ModelMode.casesOn (motive := fun m ↦ EventOmega m Ωw Ωf Ωg Ωv →
             C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) mode
           (fun _ ↦ u)
           (fun ω' ↦ nemytskiiTraj c u (f (eventF ω')))
           ω,
         g (eventG mode ω)) := by
  ext t
  rw [volterraPhi_apply]
  change _ = ContDiffOneIcc.integral (v (eventV mode ω)) _ t
  rw [ContDiffOneIcc.integral_apply]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [randVectorField_def, vectorField_def]
  simp only [volterraPsiIntegrand_apply]
  rw [randW_def]
  cases mode with
  | linear =>
      simp only [nemytskiiOp_linear]
  | nonlinear =>
      simp only [nemytskiiTraj_apply]
      rfl

/-- Property 2 (`prop:phi_rand_1`, `C¹` codomain): for a deterministic `u ∈ C⁰([0, T], X)`,
`ω ↦ φ(u, ω)` is a strongly `ℙ`-measurable `C¹([0, T], X)`-valued random variable. -/
theorem aestronglyMeasurable_volterraPhi
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μw] [IsProbabilityMeasure μf]
    [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    {w : Ωw → KernelSpace D c} {f : Ωf → BoundedContDiffOne}
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c}
    (u : C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (hw : IsStrongRandomVariable μw w)
    (hf : mode = .nonlinear → IsStrongRandomVariable μf f)
    (hg : IsStrongRandomVariable μg g)
    (hv : IsStrongRandomVariable μv v) :
    IsStrongRandomVariable (eventMeasure mode μw μf μg μv)
      (fun ω ↦ volterraPhi hT mode c w f g v u ω) := by
  have hv' : AEStronglyMeasurable (fun ω ↦ v (eventV mode ω))
      (eventMeasure mode μw μf μg μv) :=
    hv.comp_quasiMeasurePreserving
      (measurePreserving_eventV mode μw μf μg μv).quasiMeasurePreserving
  have hW' : AEStronglyMeasurable
      (fun ω ↦ (⟨randW D c w (eventW mode ω), ⟨w (eventW mode ω), rfl⟩⟩ :
        Set.range (kernelOp D c)))
      (eventMeasure mode μw μf μg μv) :=
    (aestronglyMeasurable_randW_range c μw hw).comp_quasiMeasurePreserving
      (measurePreserving_eventW mode μw μf μg μv).quasiMeasurePreserving
  have hg' : AEStronglyMeasurable (fun ω ↦ g (eventG mode ω))
      (eventMeasure mode μw μf μg μv) :=
    hg.comp_quasiMeasurePreserving
      (measurePreserving_eventG mode μw μf μg μv).quasiMeasurePreserving
  have hlam : AEStronglyMeasurable
      (ModelMode.casesOn (motive := fun m ↦ EventOmega m Ωw Ωf Ωg Ωv →
          C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) mode
        (fun _ ↦ u)
        (fun ω ↦ nemytskiiTraj c u (f (eventF ω))))
      (eventMeasure mode μw μf μg μv) := by
    cases mode with
    | linear => exact aestronglyMeasurable_const
    | nonlinear =>
        exact (aestronglyMeasurable_nemytskii_traj c μf u (hf rfl)).comp_quasiMeasurePreserving
          (measurePreserving_eventF μw μf μg μv).quasiMeasurePreserving
  have hρ : AEStronglyMeasurable
      (fun ω ↦ (u,
        v (eventV mode ω),
        (⟨randW D c w (eventW mode ω), ⟨w (eventW mode ω), rfl⟩⟩ :
          Set.range (kernelOp D c)),
        ModelMode.casesOn (motive := fun m ↦ EventOmega m Ωw Ωf Ωg Ωv →
            C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) mode
          (fun _ ↦ u)
          (fun ω' ↦ nemytskiiTraj c u (f (eventF ω')))
          ω,
        g (eventG mode ω)))
      (eventMeasure mode μw μf μg μv) :=
    aestronglyMeasurable_const.prodMk (hv'.prodMk (hW'.prodMk (hlam.prodMk hg')))
  have hpsi : IsStrongRandomVariable (eventMeasure mode μw μf μg μv)
      (fun ω ↦ volterraPsi (D := D) hT c (u,
        v (eventV mode ω),
        ⟨randW D c w (eventW mode ω), ⟨w (eventW mode ω), rfl⟩⟩,
        ModelMode.casesOn (motive := fun m ↦ EventOmega m Ωw Ωf Ωg Ωv →
            C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) mode
          (fun _ ↦ u)
          (fun ω' ↦ nemytskiiTraj c u (f (eventF ω')))
          ω,
        g (eventG mode ω))) :=
    (continuous_volterraPsi (D := D) hT c).comp_aestronglyMeasurable hρ
  exact hpsi.congr (.of_forall fun ω ↦ (volterraPhi_eq_volterraPsi hT mode c w f g v u ω).symm)

/-- Property 2 (`prop:phi_rand_1`, `C⁰` codomain): for a deterministic `u ∈ C⁰([0, T], X)`,
`ω ↦ φ(u, ω)` is a strongly `ℙ`-measurable `C⁰([0, T], X)`-valued random variable. -/
theorem aestronglyMeasurable_volterraPhi_toFun
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μw] [IsProbabilityMeasure μf]
    [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    {w : Ωw → KernelSpace D c} {f : Ωf → BoundedContDiffOne}
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c}
    (u : C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (hw : IsStrongRandomVariable μw w)
    (hf : mode = .nonlinear → IsStrongRandomVariable μf f)
    (hg : IsStrongRandomVariable μg g)
    (hv : IsStrongRandomVariable μv v) :
    IsStrongRandomVariable (eventMeasure mode μw μf μg μv)
      (fun ω ↦ (volterraPhi hT mode c w f g v u ω).toFun) :=
  ContDiffOneIcc.toC0CLM.continuous.comp_aestronglyMeasurable
    (aestronglyMeasurable_volterraPhi hT mode c μw μf μg μv u hw hf hg hv)

/-! #### Property 3 (`prop:phi_rand_2`): Strong measurability under random argument `u(ω)` -/

/-- Property 3 (`prop:phi_rand_2`, `C¹` codomain): if `u` is a strongly `ℙ`-measurable
`C⁰([0, T], X)`-valued random variable, then `ω ↦ φ(u(ω), ω)` is a strongly `ℙ`-measurable
`C¹([0, T], X)`-valued random variable. -/
theorem aestronglyMeasurable_volterraPhi_comp
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μw] [IsProbabilityMeasure μf]
    [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    {w : Ωw → KernelSpace D c} {f : Ωf → BoundedContDiffOne}
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c}
    {u : EventOmega mode Ωw Ωf Ωg Ωv → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)}
    (hw : IsStrongRandomVariable μw w)
    (hf : mode = .nonlinear → IsStrongRandomVariable μf f)
    (hg : IsStrongRandomVariable μg g)
    (hv : IsStrongRandomVariable μv v)
    (hu : IsStrongRandomVariable (eventMeasure mode μw μf μg μv) u) :
    IsStrongRandomVariable (eventMeasure mode μw μf μg μv)
      (fun ω ↦ volterraPhi hT mode c w f g v (u ω) ω) := by
  let μ := eventMeasure mode μw μf μg μv
  let u₀ := hu.mk u
  have hu₀ : StronglyMeasurable u₀ := hu.stronglyMeasurable_mk
  have hae : u =ᵐ[μ] u₀ := hu.ae_eq_mk
  let s : ℕ → SimpleFunc (EventOmega mode Ωw Ωf Ωg Ωv) (C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) :=
    hu₀.approx
  let φ : ℕ → EventOmega mode Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c) :=
    fun n ω ↦ volterraPhi hT mode c w f g v (s n ω) ω
  have hφ_meas : ∀ n : ℕ, AEStronglyMeasurable (φ n) μ := fun n ↦ by
    have hsum : φ n = fun ω ↦ ∑ y ∈ (s n).range,
        ((s n) ⁻¹' {y}).indicator (fun ω' ↦ volterraPhi hT mode c w f g v y ω') ω := by
      ext1 ω
      dsimp only [φ]
      symm
      rw [Finset.sum_eq_single (s n ω)]
      · simp [Set.indicator_of_mem]
      · intro y _ hy
        exact Set.indicator_of_notMem
          (by simpa [Set.mem_preimage, Set.mem_singleton_iff] using hy.symm) _
      · intro hnot
        exact absurd ((s n).mem_range_self ω) hnot
    rw [hsum]
    refine Finset.aestronglyMeasurable_fun_sum (s n).range fun y _ ↦ ?_
    exact (aestronglyMeasurable_volterraPhi hT mode c μw μf μg μv y hw hf hg hv).indicator
      ((s n).measurableSet_fiber y)
  have htend : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ φ n ω) atTop
      (𝓝 (volterraPhi hT mode c w f g v (u ω) ω)) := by
    filter_upwards [hae] with ω hω
    have hs : Tendsto (fun n ↦ s n ω) atTop (𝓝 (u ω)) := by
      rw [hω]
      exact hu₀.tendsto_approx ω
    exact ((continuous_volterraPhi hT mode c w f g v ω).continuousAt.tendsto).comp hs
  exact aestronglyMeasurable_of_tendsto_ae atTop hφ_meas htend

/-- Property 3 (`prop:phi_rand_2`, `C⁰` codomain): if `u` is a strongly `ℙ`-measurable
`C⁰([0, T], X)`-valued random variable, then `ω ↦ (φ(u(ω), ω)).toFun` is a strongly `ℙ`-measurable
`C⁰([0, T], X)`-valued random variable. -/
theorem aestronglyMeasurable_volterraPhi_comp_toFun
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μw] [IsProbabilityMeasure μf]
    [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    {w : Ωw → KernelSpace D c} {f : Ωf → BoundedContDiffOne}
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c}
    {u : EventOmega mode Ωw Ωf Ωg Ωv → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)}
    (hw : IsStrongRandomVariable μw w)
    (hf : mode = .nonlinear → IsStrongRandomVariable μf f)
    (hg : IsStrongRandomVariable μg g)
    (hv : IsStrongRandomVariable μv v)
    (hu : IsStrongRandomVariable (eventMeasure mode μw μf μg μv) u) :
    IsStrongRandomVariable (eventMeasure mode μw μf μg μv)
      (fun ω ↦ (volterraPhi hT mode c w f g v (u ω) ω).toFun) :=
  ContDiffOneIcc.toC0CLM.continuous.comp_aestronglyMeasurable
    (aestronglyMeasurable_volterraPhi_comp hT mode c μw μf μg μv hw hf hg hv hu)

/-- Property 3 (`prop:phi_rand_2`, `C¹` domain and codomain): if `u` is a strongly `ℙ`-measurable
`C¹([0, T], X)`-valued random variable, then `ω ↦ φ(u(ω), ω)` is a strongly `ℙ`-measurable
`C¹([0, T], X)`-valued random variable. -/
theorem aestronglyMeasurable_volterraPhi_comp_contDiffOne
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μw] [IsProbabilityMeasure μf]
    [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    {w : Ωw → KernelSpace D c} {f : Ωf → BoundedContDiffOne}
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c}
    {u : EventOmega mode Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c)}
    (hw : IsStrongRandomVariable μw w)
    (hf : mode = .nonlinear → IsStrongRandomVariable μf f)
    (hg : IsStrongRandomVariable μg g)
    (hv : IsStrongRandomVariable μv v)
    (hu : IsStrongRandomVariable (eventMeasure mode μw μf μg μv) u) :
    IsStrongRandomVariable (eventMeasure mode μw μf μg μv)
      (fun ω ↦ volterraPhi hT mode c w f g v (u ω).toFun ω) :=
  aestronglyMeasurable_volterraPhi_comp hT mode c μw μf μg μv hw hf hg hv
    (ContDiffOneIcc.toC0CLM.continuous.comp_aestronglyMeasurable hu)

/-- Property 3 (`prop:phi_rand_2`, `C¹` domain, `C⁰` codomain). -/
theorem aestronglyMeasurable_volterraPhi_comp_contDiffOne_toFun
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μw] [IsProbabilityMeasure μf]
    [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    {w : Ωw → KernelSpace D c} {f : Ωf → BoundedContDiffOne}
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c}
    {u : EventOmega mode Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c)}
    (hw : IsStrongRandomVariable μw w)
    (hf : mode = .nonlinear → IsStrongRandomVariable μf f)
    (hg : IsStrongRandomVariable μg g)
    (hv : IsStrongRandomVariable μv v)
    (hu : IsStrongRandomVariable (eventMeasure mode μw μf μg μv) u) :
    IsStrongRandomVariable (eventMeasure mode μw μf μg μv)
      (fun ω ↦ (volterraPhi hT mode c w f g v (u ω).toFun ω).toFun) :=
  ContDiffOneIcc.toC0CLM.continuous.comp_aestronglyMeasurable
    (aestronglyMeasurable_volterraPhi_comp_contDiffOne hT mode c μw μf μg μv hw hf hg hv hu)

/-! #### Property 4 (`prop:volterra_sol`) and Semilinear Evolution Bridge -/

/-- Pathwise solution predicate at a fixed sample `ω`: `u ∈ C¹([0, T], X)` satisfies
`u(0) = v(ω_v)` and `u'(t) = N(t, u(t), ω)` for all `t ∈ [0, T]`. -/
def IsNRNFPathSolution (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (v : Ωv → PhaseSpace D c)
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) (u : ContDiffOneIcc T hT (PhaseSpace D c)) : Prop :=
  u ⟨0, left_mem_Icc.mpr hT.le⟩ = v (eventV mode ω) ∧
    ∀ t : Set.Icc (0 : ℝ) T, u.derivFun t = randVectorField D mode c w f g t (u t) ω

theorem isNRNFPathSolution_def (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (v : Ωv → PhaseSpace D c)
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) (u : ContDiffOneIcc T hT (PhaseSpace D c)) :
    IsNRNFPathSolution hT mode c w f g v ω u =
      (u ⟨0, left_mem_Icc.mpr hT.le⟩ = v (eventV mode ω) ∧
        ∀ t : Set.Icc (0 : ℝ) T, u.derivFun t = randVectorField D mode c w f g t (u t) ω) :=
  rfl

@[simp, grind =]
theorem isNRNFPathSolution_iff (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (v : Ωv → PhaseSpace D c)
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) (u : ContDiffOneIcc T hT (PhaseSpace D c)) :
    IsNRNFPathSolution hT mode c w f g v ω u ↔
      (u ⟨0, left_mem_Icc.mpr hT.le⟩ = v (eventV mode ω) ∧
        ∀ t : Set.Icc (0 : ℝ) T, u.derivFun t = randVectorField D mode c w f g t (u t) ω) :=
  Iff.rfl

/-- Sample-wise nonlinear operator `H_ω(x) = W(ω_w)(F(x, ω_f))` on `PhaseSpace D c`. -/
def randKernelOp (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) (x : PhaseSpace D c) : PhaseSpace D c :=
  kernelOp D c (w (eventW mode ω)) (nemytskiiOp mode c x (eventFOrZero mode f ω))

theorem randKernelOp_def (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) (x : PhaseSpace D c) :
    randKernelOp mode c w f ω x =
      randW D c w (eventW mode ω) (nemytskiiOp mode c x (eventFOrZero mode f ω)) :=
  rfl

theorem lipschitzWith_randKernelOp (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    ∃ L : ℝ≥0, LipschitzWith L (randKernelOp mode c (Ωg := Ωg) (Ωv := Ωv) w f ω) := by
  cases mode with
  | linear =>
      refine ⟨⟨κw w (eventW .linear ω), norm_nonneg _⟩,
        LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
      rw [dist_eq_norm, dist_eq_norm, randKernelOp_def, randKernelOp_def,
        nemytskiiOp_linear, nemytskiiOp_linear, ← map_sub]
      refine ((randW D c w (eventW .linear ω)).le_opNorm (x - y)).trans ?_
      exact mul_le_mul_of_nonneg_right (norm_randW_le c w (eventW .linear ω)) (norm_nonneg _)
  | nonlinear =>
      refine ⟨⟨κw w (eventW .nonlinear ω) * κf' f (eventF ω),
          mul_nonneg (norm_nonneg _) (norm_nonneg _)⟩,
        LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
      rw [dist_eq_norm, dist_eq_norm, randKernelOp_def, randKernelOp_def,
        eventFOrZero_nonlinear, ← map_sub]
      refine ((randW D c w (eventW .nonlinear ω)).le_opNorm _).trans ?_
      have hW := norm_randW_le c w (eventW .nonlinear ω)
      have hF := norm_nemytskiiOp_nonlinear_sub_le c x y (f (eventF ω))
      calc ‖randW D c w (eventW .nonlinear ω)‖ *
            ‖nemytskiiOp .nonlinear c x (f (eventF ω)) -
              nemytskiiOp .nonlinear c y (f (eventF ω))‖
          ≤ κw w (eventW .nonlinear ω) * (κf' f (eventF ω) * ‖x - y‖) :=
            mul_le_mul hW hF (norm_nonneg _) (norm_nonneg _)
        _ = (κw w (eventW .nonlinear ω) * κf' f (eventF ω)) * ‖x - y‖ := by ring

theorem isSemilinearEvolutionSolution_iff_hasDerivWithinAt
    (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (v : Ωv → PhaseSpace D c)
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) (u₀ : C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) :
    IntegralEquation.IsSemilinearEvolutionSolution T
        (randKernelOp mode c (Ωg := Ωg) (Ωv := Ωv) w f ω) (v (eventV mode ω))
        (fun s ↦ g (eventG mode ω) (Set.projIcc 0 T hT.le s))
        (fun s ↦ u₀ (Set.projIcc 0 T hT.le s)) ↔
      (u₀ ⟨0, left_mem_Icc.mpr hT.le⟩ = v (eventV mode ω) ∧
        ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T),
          HasDerivWithinAt (fun s ↦ u₀ (Set.projIcc 0 T hT.le s))
            (randVectorField D mode c w f g ⟨t, ht⟩ (u₀ ⟨t, ht⟩) ω) (Set.Icc 0 T) t) := by
  have hcont : ContinuousOn (fun s ↦ u₀ (Set.projIcc 0 T hT.le s)) (Set.Icc 0 T) :=
    (u₀.continuous.comp continuous_projIcc).continuousOn
  have h0 : Set.projIcc 0 T hT.le 0 = ⟨0, left_mem_Icc.mpr hT.le⟩ :=
    Set.projIcc_of_mem hT.le (left_mem_Icc.mpr hT.le)
  have hrhs : ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T),
      -(u₀ (Set.projIcc 0 T hT.le t)) +
          randKernelOp mode c (Ωg := Ωg) (Ωv := Ωv) w f ω (u₀ (Set.projIcc 0 T hT.le t)) +
          g (eventG mode ω) (Set.projIcc 0 T hT.le t) =
        randVectorField D mode c w f g ⟨t, ht⟩ (u₀ ⟨t, ht⟩) ω := fun t ht ↦ by
    rw [Set.projIcc_of_mem hT.le ht]
    rfl
  rw [IntegralEquation.isSemilinearEvolutionSolution_iff]
  constructor
  · rintro ⟨_, hu0, hderiv⟩
    refine ⟨by simpa [h0] using hu0, fun t ht ↦ ?_⟩
    rw [← hrhs t ht]
    exact hderiv t ht
  · rintro ⟨hu0, hderiv⟩
    refine ⟨hcont, by simpa [h0] using hu0, fun t ht ↦ ?_⟩
    rw [hrhs t ht]
    exact hderiv t ht

theorem isSemilinearEvolutionSolution_of_isNRNFPathSolution
    (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (v : Ωv → PhaseSpace D c)
    {ω : EventOmega mode Ωw Ωf Ωg Ωv} {u : ContDiffOneIcc T hT (PhaseSpace D c)}
    (hu : IsNRNFPathSolution hT mode c w f g v ω u) :
    IntegralEquation.IsSemilinearEvolutionSolution T
      (randKernelOp mode c (Ωg := Ωg) (Ωv := Ωv) w f ω) (v (eventV mode ω))
      (fun s ↦ g (eventG mode ω) (Set.projIcc 0 T hT.le s))
      (fun s ↦ u.toFun (Set.projIcc 0 T hT.le s)) := by
  rw [isSemilinearEvolutionSolution_iff_hasDerivWithinAt hT mode c w f g v ω u.toFun]
  refine ⟨hu.1, fun t ht ↦ ?_⟩
  have hd := u.hasDerivWithinAt t ht
  rw [hu.2 ⟨t, ht⟩] at hd
  exact hd

/-- Property 4 (`prop:volterra_sol`, `C¹` pathwise form): `u ∈ C¹([0, T], X)` solves the neural
field ODE at sample `ω` if and only if `u = φ(u.toFun, ω)`. -/
theorem isNRNFPathSolution_iff_eq_volterraPhi
    (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (v : Ωv → PhaseSpace D c)
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) (u : ContDiffOneIcc T hT (PhaseSpace D c)) :
    IsNRNFPathSolution hT mode c w f g v ω u ↔
      u = volterraPhi hT mode c w f g v u.toFun ω := by
  constructor
  · rintro ⟨h0, hJ⟩
    have hderiv : u.derivFun = randVectorFieldTraj mode c w f g u.toFun ω := by
      ext t
      exact hJ t
    calc u = ContDiffOneIcc.integral (u ⟨0, left_mem_Icc.mpr hT.le⟩) u.derivFun :=
          ContDiffOneIcc.eq_integral_self u
      _ = ContDiffOneIcc.integral (v (eventV mode ω))
            (randVectorFieldTraj mode c w f g u.toFun ω) := by
          rw [h0, hderiv]
      _ = volterraPhi hT mode c w f g v u.toFun ω := rfl
  · intro heq
    rw [heq]
    refine ⟨volterraPhi_zero hT mode c w f g v u.toFun ω, fun t ↦ ?_⟩
    rw [derivFun_volterraPhi_apply]
    have hu_t : u.toFun t = volterraPhi hT mode c w f g v u.toFun ω t :=
      DFunLike.congr_fun heq t
    rw [← hu_t]

/-- Property 4 (`prop:volterra_sol`, `C⁰` pathwise form): `u₀ ∈ C⁰([0, T], X)` satisfies the
neural field Cauchy problem at `ω` if and only if `u₀ = (φ(u₀, ω)).toFun`. -/
theorem hasDerivWithinAt_iff_eq_volterraPhi_toFun
    (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (v : Ωv → PhaseSpace D c)
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) (u₀ : C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) :
    (u₀ ⟨0, left_mem_Icc.mpr hT.le⟩ = v (eventV mode ω) ∧
      ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T),
        HasDerivWithinAt (fun s ↦ u₀ (Set.projIcc 0 T hT.le s))
          (randVectorField D mode c w f g ⟨t, ht⟩ (u₀ ⟨t, ht⟩) ω) (Set.Icc 0 T) t) ↔
      u₀ = (volterraPhi hT mode c w f g v u₀ ω).toFun := by
  obtain ⟨L, hL⟩ := lipschitzWith_randKernelOp mode c (Ωg := Ωg) (Ωv := Ωv) w f ω
  have hg_cont : ContinuousOn (fun s ↦ g (eventG mode ω) (Set.projIcc 0 T hT.le s))
      (Set.Icc 0 T) :=
    ((g (eventG mode ω)).continuous.comp continuous_projIcc).continuousOn
  rw [← isSemilinearEvolutionSolution_iff_hasDerivWithinAt hT mode c w f g v ω u₀,
    IntegralEquation.isSemilinearEvolutionSolution_iff_integral hT.le hL.continuous hg_cont]
  have hcont : ContinuousOn (fun s ↦ u₀ (Set.projIcc 0 T hT.le s)) (Set.Icc 0 T) :=
    (u₀.continuous.comp continuous_projIcc).continuousOn
  constructor
  · rintro ⟨_, heq⟩
    ext t
    have hpt := heq t.1 t.2
    rw [Set.projIcc_of_mem hT.le t.2] at hpt
    change u₀ t = (volterraPhi hT mode c w f g v u₀ ω) t
    rw [volterraPhi_apply]
    refine hpt.trans ?_
    congr 1
  · intro heq
    refine ⟨hcont, fun t ht ↦ ?_⟩
    have hpt : u₀ ⟨t, ht⟩ = volterraPhi hT mode c w f g v u₀ ω ⟨t, ht⟩ :=
      DFunLike.congr_fun heq ⟨t, ht⟩
    rw [volterraPhi_apply] at hpt
    rw [Set.projIcc_of_mem hT.le ht]
    refine hpt.trans ?_
    congr 1

/-- Property 4 (`prop:volterra_sol`, `IsNRNFSolution` / `ℙ`-a.s. form). -/
theorem isNRNFSolution_iff_ae_eq_volterraPhi
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (v : Ωv → PhaseSpace D c)
    (u : EventOmega mode Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c)) :
    IsNRNFSolution hT mode c μw μf μg μv w f g v u ↔
      IsStrongRandomVariable (eventMeasure mode μw μf μg μv) u ∧
      ∀ᵐ ω ∂(eventMeasure mode μw μf μg μv),
        u ω = volterraPhi hT mode c w f g v (u ω).toFun ω := by
  rw [isNRNFSolution_def]
  refine and_congr_right fun _ ↦ ?_
  constructor <;> intro h <;> filter_upwards [h] with ω hω
  · exact (isNRNFPathSolution_iff_eq_volterraPhi hT mode c w f g v ω (u ω)).mp hω
  · exact (isNRNFPathSolution_iff_eq_volterraPhi hT mode c w f g v ω (u ω)).mpr hω

/-- Property 4 (`prop:volterra_sol`, `C⁰` `ℙ`-a.s. form). -/
theorem ae_hasDerivWithinAt_iff_eq_volterraPhi_toFun
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (v : Ωv → PhaseSpace D c)
    (u₀ : EventOmega mode Ωw Ωf Ωg Ωv → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) :
    (∀ᵐ ω ∂(eventMeasure mode μw μf μg μv),
      u₀ ω ⟨0, left_mem_Icc.mpr hT.le⟩ = v (eventV mode ω) ∧
      ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T),
        HasDerivWithinAt (fun s ↦ u₀ ω (Set.projIcc 0 T hT.le s))
          (randVectorField D mode c w f g ⟨t, ht⟩ (u₀ ω ⟨t, ht⟩) ω) (Set.Icc 0 T) t) ↔
      ∀ᵐ ω ∂(eventMeasure mode μw μf μg μv),
        u₀ ω = (volterraPhi hT mode c w f g v (u₀ ω) ω).toFun := by
  constructor <;> intro h <;> filter_upwards [h] with ω hω
  · exact (hasDerivWithinAt_iff_eq_volterraPhi_toFun hT mode c w f g v ω (u₀ ω)).mp hω
  · exact (hasDerivWithinAt_iff_eq_volterraPhi_toFun hT mode c w f g v ω (u₀ ω)).mpr hω

end VolterraOperator

end Papers.arxiv_2505_16343
