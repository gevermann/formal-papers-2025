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

public import Papers.arxiv_2506_14932.Kinematics
public import Papers.arxiv_2506_14932.SphereMoments
public import PaperLib.Analysis.Elasticity.WalpoleProjector

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Strain Energy Density and Anisotropic Stiffness Identification

Formalization of Section 4 of Placidi, Misra, La Valle, and Rodriguez, *Revised identification
of strain gradient elastic parameters* (`arXiv:2506.14932v1`), over `EuclideanSpace ℝ (Fin d)`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `strainEnergyDensity`, `strainEnergyDensityOfPlacement`, `strainEnergyDensityOfPlacement_eq`.
- Stiffness tensors (eqs. (19)–(21)): `stiffnessC`, `stiffnessM`, `stiffnessD`,
  `strainEnergyDensity_eq_stiffness_expansion`,
  `strainEnergyDensityOfPlacement_eq_stiffness_expansion`.
- Index symmetries: `hasMinorSymm_stiffnessC`, `hasMajorSymm_stiffnessC`, `stiffnessM_symm_first`,
  `stiffnessM_symm_mid`, `stiffnessD_symm_first`, `stiffnessD_symm_second`, `stiffnessD_majorSymm`.
- Synthetic forms and Erratum 1: `outerSymm4`, `nestedSymm4`, `nestedSymm4_eq`, `stiffnessCSynth`,
  `stiffnessMSynth`, `stiffnessDSynthPrinted`, `stiffnessDSynth`, `stiffnessC_eq_synth`,
  `stiffnessM_eq_synth`, `erratum_stiffnessDSynthPrinted_ne`, `stiffnessD_eq_synth`.
- Non-vacuity witness: `sampleKEta`, `sampleKTau`, `nonvacuity_strainEnergy_fin2`.

## Source correspondence

- `ZAMM_correction_paper_am.tex` lines 348–440 (Section 4).
- Erratum 1 (`ZAMM_correction_paper_am.tex:424`): literal printed eq. (24) omits factor `2` on
  `-\delta_{h(a}\hat{c}_c\hat{c}_{b)}\hat{c}_j\hat{c}_i` (`erratum_stiffnessDSynthPrinted_ne`,
  repaired in `stiffnessD_eq_synth`).
-/

public section

namespace Papers.arxiv_2506_14932

open MeasureTheory

section StrainEnergyDefinitions

/-- Strain energy density `U` integrated over the unit sphere against `μHE[d - 1]`. -/
noncomputable def strainEnergyDensity {d : ℕ} (kEta kTau : EuclideanSpace ℝ (Fin d) → ℝ)
    (G : Matrix (Fin d) (Fin d) ℝ) (dG : Fin d → Fin d → Fin d → ℝ) (L : ℝ) : ℝ :=
  ∫ c in Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
    let u := objRelDisp G (christoffelStrainGrad dG) L c
    (1 / 2 : ℝ) * kEta c * (normalDisp u c) ^ 2 +
      (1 / 2 : ℝ) * kTau c * ∑ i : Fin d, (tangentDisp u c i) ^ 2 ∂μHE[d - 1]

theorem strainEnergyDensity_def {d : ℕ} (kEta kTau : EuclideanSpace ℝ (Fin d) → ℝ)
    (G : Matrix (Fin d) (Fin d) ℝ) (dG : Fin d → Fin d → Fin d → ℝ) :
    strainEnergyDensity kEta kTau G dG = fun L ↦
      ∫ c in Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        let u := objRelDisp G (christoffelStrainGrad dG) L c
        (1 / 2 : ℝ) * kEta c * (normalDisp u c) ^ 2 +
          (1 / 2 : ℝ) * kTau c * ∑ i : Fin d, (tangentDisp u c i) ^ 2 ∂μHE[d - 1] := by rfl

@[simp, grind =]
theorem strainEnergyDensity_apply {d : ℕ} (kEta kTau : EuclideanSpace ℝ (Fin d) → ℝ)
    (G : Matrix (Fin d) (Fin d) ℝ) (dG : Fin d → Fin d → Fin d → ℝ) (L : ℝ) :
    strainEnergyDensity kEta kTau G dG L =
      ∫ c in Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        let u := objRelDisp G (christoffelStrainGrad dG) L c
        (1 / 2 : ℝ) * kEta c * (normalDisp u c) ^ 2 +
          (1 / 2 : ℝ) * kTau c * ∑ i : Fin d, (tangentDisp u c i) ^ 2 ∂μHE[d - 1] := by rfl

/-- Strain energy density of a placement `χ` at `X` via `Matrix.greenStVenant` and
`placementGradProd`. -/
noncomputable def strainEnergyDensityOfPlacement {d : ℕ} (kEta kTau : EuclideanSpace ℝ (Fin d) → ℝ)
    (χ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (X : EuclideanSpace ℝ (Fin d)) (L : ℝ) : ℝ :=
  ∫ c in Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
    let u := objRelDisp (Matrix.greenStVenant (Matrix.deformationMatrix χ X))
      (placementGradProd (Matrix.deformationMatrix χ X) (deformationGradDeriv χ X)) L c
    (1 / 2 : ℝ) * kEta c * (normalDisp u c) ^ 2 +
      (1 / 2 : ℝ) * kTau c * ∑ i : Fin d, (tangentDisp u c i) ^ 2 ∂μHE[d - 1]

theorem strainEnergyDensityOfPlacement_def {d : ℕ} (kEta kTau : EuclideanSpace ℝ (Fin d) → ℝ)
    (χ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (X : EuclideanSpace ℝ (Fin d)) :
    strainEnergyDensityOfPlacement kEta kTau χ X = fun L ↦
      ∫ c in Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        let u := objRelDisp (Matrix.greenStVenant (Matrix.deformationMatrix χ X))
          (placementGradProd (Matrix.deformationMatrix χ X) (deformationGradDeriv χ X)) L c
        (1 / 2 : ℝ) * kEta c * (normalDisp u c) ^ 2 +
          (1 / 2 : ℝ) * kTau c * ∑ i : Fin d, (tangentDisp u c i) ^ 2 ∂μHE[d - 1] := by rfl

@[simp, grind =]
theorem strainEnergyDensityOfPlacement_apply {d : ℕ} (kEta kTau : EuclideanSpace ℝ (Fin d) → ℝ)
    (χ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (X : EuclideanSpace ℝ (Fin d)) (L : ℝ) :
    strainEnergyDensityOfPlacement kEta kTau χ X L =
      ∫ c in Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        let u := objRelDisp (Matrix.greenStVenant (Matrix.deformationMatrix χ X))
          (placementGradProd (Matrix.deformationMatrix χ X) (deformationGradDeriv χ X)) L c
        (1 / 2 : ℝ) * kEta c * (normalDisp u c) ^ 2 +
          (1 / 2 : ℝ) * kTau c * ∑ i : Fin d, (tangentDisp u c i) ^ 2 ∂μHE[d - 1] := by rfl

/-- For a `C²` placement at `X`, `strainEnergyDensityOfPlacement` equals `strainEnergyDensity`
at `greenStVenant` and `greenStVenantDeriv`. -/
theorem strainEnergyDensityOfPlacement_eq {d : ℕ} {kEta kTau : EuclideanSpace ℝ (Fin d) → ℝ}
    {χ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {X : EuclideanSpace ℝ (Fin d)}
    (hχ : ContDiffAt ℝ 2 χ X) (L : ℝ) :
    strainEnergyDensityOfPlacement kEta kTau χ X L =
      strainEnergyDensity kEta kTau (Matrix.greenStVenant (Matrix.deformationMatrix χ X))
        (greenStVenantDeriv χ X) L := by
  simp only [strainEnergyDensityOfPlacement_apply, strainEnergyDensity_apply]
  refine setIntegral_congr_fun Metric.isClosed_sphere.measurableSet fun c _ ↦ ?_
  rw [show objRelDisp (Matrix.greenStVenant (Matrix.deformationMatrix χ X))
      (placementGradProd (Matrix.deformationMatrix χ X) (deformationGradDeriv χ X)) L c =
      objRelDisp (Matrix.greenStVenant (Matrix.deformationMatrix χ X))
        (christoffelStrainGrad (greenStVenantDeriv χ X)) L c from
    funext fun i ↦ objRelDisp_contDiffAt_eq_christoffel hχ L c i]

/-- Fourth-order first-gradient stiffness tensor `\mathbb{C}_{abij}` (eq. (19)). -/
noncomputable def stiffnessC {d : ℕ} (kEta kTau : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ) :
    Elasticity.FourthOrderTensor (Fin d) :=
  fun a b i j ↦ L ^ 2 * ∫ c in Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
    ((kEta c - 4 * kTau c) * (c i * c j * c a * c b) + kTau c * (kron i a * c b * c j +
      kron j a * c b * c i + kron i b * c a * c j + kron j b * c a * c i)) ∂μHE[d - 1]

theorem stiffnessC_def {d : ℕ} (kEta kTau : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ) :
    stiffnessC kEta kTau L = fun a b i j ↦ L ^ 2 *
      ∫ c in Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ((kEta c - 4 * kTau c) *
        (c i * c j * c a * c b) + kTau c * (kron i a * c b * c j + kron j a * c b * c i +
          kron i b * c a * c j + kron j b * c a * c i)) ∂μHE[d - 1] := by rfl

@[simp, grind =]
theorem stiffnessC_apply {d : ℕ} (kEta kTau : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ)
    (a b i j : Fin d) : stiffnessC kEta kTau L a b i j = L ^ 2 *
      ∫ c in Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ((kEta c - 4 * kTau c) *
        (c i * c j * c a * c b) + kTau c * (kron i a * c b * c j + kron j a * c b * c i +
          kron i b * c a * c j + kron j b * c a * c i)) ∂μHE[d - 1] := by rfl

/-- Fifth-order coupling stiffness tensor `\mathbb{M}_{abijh}` (eq. (20)). -/
noncomputable def stiffnessM {d : ℕ} (kEta kTau : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ)
    (a b i j h : Fin d) : ℝ :=
  (L ^ 3 / 4) * ∫ c in Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ((kEta c - 4 * kTau c) *
    (c a * c b * c i * c j * c h) + 2 * kTau c * (kron i a * c b * c h * c j +
      kron j a * c b * c h * c i - kron h a * c b * c j * c i) + 2 * kTau c *
    (kron i b * c a * c h * c j + kron j b * c a * c h * c i -
      kron h b * c a * c j * c i)) ∂μHE[d - 1]

theorem stiffnessM_def {d : ℕ} (kEta kTau : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ) :
    stiffnessM kEta kTau L = fun a b i j h ↦ (L ^ 3 / 4) *
      ∫ c in Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ((kEta c - 4 * kTau c) *
        (c a * c b * c i * c j * c h) + 2 * kTau c * (kron i a * c b * c h * c j +
          kron j a * c b * c h * c i - kron h a * c b * c j * c i) + 2 * kTau c *
        (kron i b * c a * c h * c j + kron j b * c a * c h * c i -
          kron h b * c a * c j * c i)) ∂μHE[d - 1] := by rfl

@[simp, grind =]
theorem stiffnessM_apply {d : ℕ} (kEta kTau : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ)
    (a b i j h : Fin d) : stiffnessM kEta kTau L a b i j h = (L ^ 3 / 4) *
      ∫ c in Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ((kEta c - 4 * kTau c) *
        (c a * c b * c i * c j * c h) + 2 * kTau c * (kron i a * c b * c h * c j +
          kron j a * c b * c h * c i - kron h a * c b * c j * c i) + 2 * kTau c *
        (kron i b * c a * c h * c j + kron j b * c a * c h * c i -
          kron h b * c a * c j * c i)) ∂μHE[d - 1] := by rfl

/-- Sixth-order second-gradient stiffness tensor `\mathbb{D}_{abc'ijh}` (eq. (21)). -/
noncomputable def stiffnessD {d : ℕ} (kEta kTau : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ)
    (a b c' i j h : Fin d) : ℝ :=
  (L ^ 4 / 16) * ∫ c in Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ((kEta c - 4 * kTau c) *
    (c i * c j * c h * c a * c b * c c') + 4 * kTau c * (kron i a * c c' * c b * c h * c j +
      kron j a * c c' * c b * c h * c i - kron h a * c c' * c b * c j * c i) + 4 * kTau c *
    (kron i b * c c' * c a * c h * c j + kron j b * c c' * c a * c h * c i -
      kron h b * c c' * c a * c j * c i) - 4 * kTau c * (kron i c' * c b * c a * c h * c j +
      kron j c' * c b * c a * c h * c i - kron h c' * c b * c a * c j * c i)) ∂μHE[d - 1]

theorem stiffnessD_def {d : ℕ} (kEta kTau : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ) :
    stiffnessD kEta kTau L = fun a b c' i j h ↦ (L ^ 4 / 16) *
      ∫ c in Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ((kEta c - 4 * kTau c) *
        (c i * c j * c h * c a * c b * c c') + 4 * kTau c * (kron i a * c c' * c b * c h * c j +
          kron j a * c c' * c b * c h * c i - kron h a * c c' * c b * c j * c i) + 4 * kTau c *
        (kron i b * c c' * c a * c h * c j + kron j b * c c' * c a * c h * c i -
          kron h b * c c' * c a * c j * c i) - 4 * kTau c * (kron i c' * c b * c a * c h * c j +
          kron j c' * c b * c a * c h * c i - kron h c' * c b * c a * c j * c i)) ∂μHE[d - 1] :=
  by rfl

@[simp, grind =]
theorem stiffnessD_apply {d : ℕ} (kEta kTau : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ)
    (a b c' i j h : Fin d) : stiffnessD kEta kTau L a b c' i j h = (L ^ 4 / 16) *
      ∫ c in Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ((kEta c - 4 * kTau c) *
        (c i * c j * c h * c a * c b * c c') + 4 * kTau c * (kron i a * c c' * c b * c h * c j +
          kron j a * c c' * c b * c h * c i - kron h a * c c' * c b * c j * c i) + 4 * kTau c *
        (kron i b * c c' * c a * c h * c j + kron j b * c c' * c a * c h * c i -
          kron h b * c c' * c a * c j * c i) - 4 * kTau c * (kron i c' * c b * c a * c h * c j +
          kron j c' * c b * c a * c h * c i - kron h c' * c b * c a * c j * c i)) ∂μHE[d - 1] :=
  by rfl

end StrainEnergyDefinitions

section StiffnessExpansion

private lemma cont_coord {d : ℕ} (i : Fin d) :
    Continuous (fun c : EuclideanSpace ℝ (Fin d) ↦ c i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

private lemma continuous_mul_pt {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x ↦ f x * g x) := hf.mul hg

private noncomputable def cIntegrand {d : ℕ} (kEta kTau : EuclideanSpace ℝ (Fin d) → ℝ)
    (a b i j : Fin d) (c : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (kEta c - 4 * kTau c) * (c i * c j * c a * c b) + kTau c * (kron i a * c b * c j +
    kron j a * c b * c i + kron i b * c a * c j + kron j b * c a * c i)

private noncomputable def mIntegrand {d : ℕ} (kEta kTau : EuclideanSpace ℝ (Fin d) → ℝ)
    (a b i j h : Fin d) (c : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (kEta c - 4 * kTau c) * (c a * c b * c i * c j * c h) + 2 * kTau c *
    (kron i a * c b * c h * c j + kron j a * c b * c h * c i - kron h a * c b * c j * c i) +
    2 * kTau c * (kron i b * c a * c h * c j + kron j b * c a * c h * c i -
      kron h b * c a * c j * c i)

private noncomputable def dIntegrand {d : ℕ} (kEta kTau : EuclideanSpace ℝ (Fin d) → ℝ)
    (a b c' i j h : Fin d) (c : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (kEta c - 4 * kTau c) * (c i * c j * c h * c a * c b * c c') + 4 * kTau c *
    (kron i a * c c' * c b * c h * c j + kron j a * c c' * c b * c h * c i -
      kron h a * c c' * c b * c j * c i) + 4 * kTau c * (kron i b * c c' * c a * c h * c j +
    kron j b * c c' * c a * c h * c i - kron h b * c c' * c a * c j * c i) - 4 * kTau c *
    (kron i c' * c b * c a * c h * c j + kron j c' * c b * c a * c h * c i -
      kron h c' * c b * c a * c j * c i)

private lemma contOn_sub_pt {α : Type*} [TopologicalSpace α] {s : Set α} {f g : α → ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x ↦ f x - g x) s := hf.sub hg

private lemma contOn_add_pt {α : Type*} [TopologicalSpace α] {s : Set α} {f g : α → ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x ↦ f x + g x) s := hf.add hg

private lemma contOn_mul_pt {α : Type*} [TopologicalSpace α] {s : Set α} {f g : α → ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x ↦ f x * g x) s := hf.mul hg

private lemma integrableOn_cIntegrand {d : ℕ} {kEta kTau : EuclideanSpace ℝ (Fin d) → ℝ}
    (hkEta : ContinuousOn kEta (Metric.sphere 0 1))
    (hkTau : ContinuousOn kTau (Metric.sphere 0 1)) (a b i j : Fin d) :
    IntegrableOn (cIntegrand kEta kTau a b i j) (Metric.sphere 0 1) μHE[d - 1] :=
  integrableOn_sphere_of_continuousOn <| by
    change ContinuousOn (fun c ↦ cIntegrand kEta kTau a b i j c) _; dsimp only [cIntegrand]
    repeat' (first | exact hkEta | exact hkTau | exact continuousOn_const |
      exact (cont_coord _).continuousOn | apply contOn_sub_pt | apply contOn_add_pt |
      apply contOn_mul_pt)

private lemma integrableOn_mIntegrand {d : ℕ} {kEta kTau : EuclideanSpace ℝ (Fin d) → ℝ}
    (hkEta : ContinuousOn kEta (Metric.sphere 0 1))
    (hkTau : ContinuousOn kTau (Metric.sphere 0 1)) (a b i j h : Fin d) :
    IntegrableOn (mIntegrand kEta kTau a b i j h) (Metric.sphere 0 1) μHE[d - 1] :=
  integrableOn_sphere_of_continuousOn <| by
    change ContinuousOn (fun c ↦ mIntegrand kEta kTau a b i j h c) _; dsimp only [mIntegrand]
    repeat' (first | exact hkEta | exact hkTau | exact continuousOn_const |
      exact (cont_coord _).continuousOn | apply contOn_sub_pt | apply contOn_add_pt |
      apply contOn_mul_pt)

private lemma integrableOn_dIntegrand {d : ℕ} {kEta kTau : EuclideanSpace ℝ (Fin d) → ℝ}
    (hkEta : ContinuousOn kEta (Metric.sphere 0 1))
    (hkTau : ContinuousOn kTau (Metric.sphere 0 1)) (a b c' i j h : Fin d) :
    IntegrableOn (dIntegrand kEta kTau a b c' i j h) (Metric.sphere 0 1) μHE[d - 1] :=
  integrableOn_sphere_of_continuousOn <| by
    change ContinuousOn (fun c ↦ dIntegrand kEta kTau a b c' i j h c) _; dsimp only [dIntegrand]
    repeat' (first | exact hkEta | exact hkTau | exact continuousOn_const |
      exact (cont_coord _).continuousOn | apply contOn_sub_pt | apply contOn_add_pt |
      apply contOn_mul_pt)

private lemma one_matrix_eq_kron {d : ℕ} (p q : Fin d) :
    (1 : Matrix (Fin d) (Fin d) ℝ) p q = kron p q := by rw [Matrix.one_apply, kron_apply]

private lemma integrand_eq_stiffness_expansion {d : ℕ}
    (kEta kTau : EuclideanSpace ℝ (Fin d) → ℝ)
    {G : Matrix (Fin d) (Fin d) ℝ} {dG : Fin d → Fin d → Fin d → ℝ}
    (hG : G.IsSymm) (hdG : ∀ i j h : Fin d, dG i j h = dG j i h) (L : ℝ)
    {c : EuclideanSpace ℝ (Fin d)} (hc : ‖c‖ = 1) :
    let u := objRelDisp G (christoffelStrainGrad dG) L c
    (1 / 2 : ℝ) * kEta c * (normalDisp u c) ^ 2 +
        (1 / 2 : ℝ) * kTau c * ∑ i : Fin d, (tangentDisp u c i) ^ 2 =
      (1 / 2 : ℝ) * L ^ 2 * ∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin d, ∑ j : Fin d,
        G i j * G a b * cIntegrand kEta kTau a b i j c +
      (L ^ 3 / 4) * ∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin d, ∑ j : Fin d, ∑ h : Fin d,
        G a b * dG i j h * mIntegrand kEta kTau a b i j h c +
      (1 / 2 : ℝ) * (L ^ 4 / 16) *
        ∑ a : Fin d, ∑ b : Fin d, ∑ c' : Fin d, ∑ i : Fin d, ∑ j : Fin d, ∑ h : Fin d,
          dG i j h * dG a b c' * dIntegrand kEta kTau a b c' i j h c := by
  intro u
  have hnorm := normalDisp_objRelDisp_sq_eq G dG L c
  have htan := tangentDisp_normSq_symmetrized L hc hG hdG
  simp only [one_matrix_eq_kron] at htan
  dsimp only [u]; rw [hnorm, htan, show ∀ α β x₁ x₂ x₃ y₁ y₂ y₃ : ℝ,
      α * (x₁ + x₂ + x₃) + β * (y₁ + y₂ + y₃) =
      (α * x₁ + β * y₁) + (α * x₂ + β * y₂) + (α * x₃ + β * y₃) from fun _ _ _ _ _ _ _ _ ↦ by
    ring]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;>
    simp only [← mul_assoc, Finset.mul_sum, ← Finset.sum_add_distrib] <;>
    repeat refine Finset.sum_congr rfl fun _ _ ↦ ?_
  · simp only [cIntegrand]; ring
  · simp only [mIntegrand]; ring
  · simp only [dIntegrand]; ring

private lemma sphere_sum_pair {d : ℕ} {f : Fin d → EuclideanSpace ℝ (Fin d) → ℝ} {g : Fin d → ℝ}
    (h : ∀ i, IntegrableOn (f i) (Metric.sphere 0 1) μHE[d - 1] ∧
      ∫ c in Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, f i c ∂μHE[d - 1] = g i) :
    IntegrableOn (fun c ↦ ∑ i : Fin d, f i c) (Metric.sphere 0 1) μHE[d - 1] ∧
      ∫ c in Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ∑ i : Fin d, f i c ∂μHE[d - 1] =
        ∑ i : Fin d, g i := by
  classical
  have hi : ∀ s : Finset (Fin d), IntegrableOn (fun c ↦ ∑ k ∈ s, f k c)
      (Metric.sphere 0 1) μHE[d - 1] := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact integrableOn_zero
    | insert a s ha ih => simp only [Finset.sum_insert ha]; exact (h a).1.add ih
  refine ⟨hi Finset.univ, ?_⟩
  rw [integral_finsetSum Finset.univ fun i _ ↦ (h i).1]
  exact Finset.sum_congr rfl fun i _ ↦ (h i).2

private lemma sphere_sum_mul_fin {d : ℕ} (w : Fin d → ℝ)
    {f : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, IntegrableOn (f i) (Metric.sphere 0 1) μHE[d - 1]) :
    IntegrableOn (fun c ↦ ∑ i : Fin d, w i * f i c) (Metric.sphere 0 1) μHE[d - 1] ∧
      ∫ c in Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ∑ i : Fin d, w i * f i c ∂μHE[d - 1] =
      ∑ i : Fin d, w i * ∫ c in Metric.sphere 0 1, f i c ∂μHE[d - 1] :=
  sphere_sum_pair fun i ↦ ⟨(hf i).const_mul (w i), integral_const_mul _ _⟩

/-- Standard quadratic stiffness expansion of the strain energy density `U` (Section 4). -/
theorem strainEnergyDensity_eq_stiffness_expansion {d : ℕ}
    {kEta kTau : EuclideanSpace ℝ (Fin d) → ℝ}
    (hkEta : ContinuousOn kEta (Metric.sphere 0 1))
    (hkTau : ContinuousOn kTau (Metric.sphere 0 1))
    {G : Matrix (Fin d) (Fin d) ℝ} {dG : Fin d → Fin d → Fin d → ℝ}
    (hG : G.IsSymm) (hdG : ∀ i j h : Fin d, dG i j h = dG j i h) (L : ℝ) :
    strainEnergyDensity kEta kTau G dG L =
      (1 / 2 : ℝ) * ∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin d, ∑ j : Fin d,
        stiffnessC kEta kTau L a b i j * G i j * G a b +
      ∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin d, ∑ j : Fin d, ∑ h : Fin d,
        stiffnessM kEta kTau L a b i j h * G a b * dG i j h +
      (1 / 2 : ℝ) * ∑ a : Fin d, ∑ b : Fin d, ∑ c' : Fin d, ∑ i : Fin d, ∑ j : Fin d,
        ∑ h : Fin d, stiffnessD kEta kTau L a b c' i j h * dG i j h * dG a b c' := by
  have hC := sphere_sum_pair fun a ↦ sphere_sum_pair fun b ↦ sphere_sum_pair fun i ↦
    sphere_sum_mul_fin (fun j ↦ G i j * G a b) (integrableOn_cIntegrand hkEta hkTau a b i)
  have hM := sphere_sum_pair fun a ↦ sphere_sum_pair fun b ↦ sphere_sum_pair fun i ↦
    sphere_sum_pair fun j ↦
      sphere_sum_mul_fin (fun h ↦ G a b * dG i j h) (integrableOn_mIntegrand hkEta hkTau a b i j)
  have hD := sphere_sum_pair fun a ↦ sphere_sum_pair fun b ↦ sphere_sum_pair fun c' ↦
    sphere_sum_pair fun i ↦ sphere_sum_pair fun j ↦
      sphere_sum_mul_fin (fun h ↦ dG i j h * dG a b c')
        (integrableOn_dIntegrand hkEta hkTau a b c' i j)
  have hCM1 : IntegrableOn (fun c ↦
      (1 / 2 : ℝ) * L ^ 2 * ∑ a, ∑ b, ∑ i, ∑ j, G i j * G a b * cIntegrand kEta kTau a b i j c +
      (L ^ 3 / 4) * ∑ a, ∑ b, ∑ i, ∑ j, ∑ h, G a b * dG i j h * mIntegrand kEta kTau a b i j h c)
      (Metric.sphere 0 1) μHE[d - 1] := (hC.1.const_mul _).add (hM.1.const_mul _)
  rw [strainEnergyDensity_apply,
    setIntegral_congr_fun Metric.isClosed_sphere.measurableSet fun c hc ↦
      integrand_eq_stiffness_expansion kEta kTau hG hdG L (mem_sphere_zero_iff_norm.mp hc),
    integral_add hCM1 (hD.1.const_mul _),
    integral_add (hC.1.const_mul _) (hM.1.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    hC.2, hM.2, hD.2, mul_assoc (1 / 2 : ℝ), mul_assoc (1 / 2 : ℝ)]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg ((1 / 2 : ℝ) * ·) ?_) ?_)
    (congrArg ((1 / 2 : ℝ) * ·) ?_)
  · simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show stiffnessC kEta kTau L a b i j = L ^ 2 * ∫ c in Metric.sphere 0 1,
      cIntegrand kEta kTau a b i j c ∂μHE[d - 1] from rfl]; ring
  · simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun h _ ↦ ?_
    rw [show stiffnessM kEta kTau L a b i j h = (L ^ 3 / 4) * ∫ c in Metric.sphere 0 1,
      mIntegrand kEta kTau a b i j h c ∂μHE[d - 1] from rfl]; ring
  · simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c' _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
    rw [show stiffnessD kEta kTau L a b c' i j h = (L ^ 4 / 16) * ∫ c in Metric.sphere 0 1,
      dIntegrand kEta kTau a b c' i j h c ∂μHE[d - 1] from rfl]; ring

/-- Stiffness expansion of the strain energy density for any `C²` placement `χ` at `X`. -/
theorem strainEnergyDensityOfPlacement_eq_stiffness_expansion {d : ℕ}
    {kEta kTau : EuclideanSpace ℝ (Fin d) → ℝ}
    (hkEta : ContinuousOn kEta (Metric.sphere 0 1))
    (hkTau : ContinuousOn kTau (Metric.sphere 0 1))
    {χ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {X : EuclideanSpace ℝ (Fin d)} (hχ : ContDiffAt ℝ 2 χ X) (L : ℝ) :
    strainEnergyDensityOfPlacement kEta kTau χ X L =
      (1 / 2 : ℝ) * ∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin d, ∑ j : Fin d,
        stiffnessC kEta kTau L a b i j *
          Matrix.greenStVenant (Matrix.deformationMatrix χ X) i j *
          Matrix.greenStVenant (Matrix.deformationMatrix χ X) a b +
      ∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin d, ∑ j : Fin d, ∑ h : Fin d,
        stiffnessM kEta kTau L a b i j h *
          Matrix.greenStVenant (Matrix.deformationMatrix χ X) a b *
          greenStVenantDeriv χ X i j h +
      (1 / 2 : ℝ) * ∑ a : Fin d, ∑ b : Fin d, ∑ c' : Fin d, ∑ i : Fin d, ∑ j : Fin d,
        ∑ h : Fin d, stiffnessD kEta kTau L a b c' i j h *
          greenStVenantDeriv χ X i j h * greenStVenantDeriv χ X a b c' := by
  rw [strainEnergyDensityOfPlacement_eq hχ]
  exact strainEnergyDensity_eq_stiffness_expansion hkEta hkTau
    (Matrix.isSymm_greenStVenant _) (fun i j h ↦ greenStVenantDeriv_symm hχ i j h) L

end StiffnessExpansion

section IndexSymmetries

/-- Minor index symmetries of `stiffnessC`: `\mathbb{C}_{baij} = \mathbb{C}_{abij}` and
`\mathbb{C}_{abji} = \mathbb{C}_{abij}`. -/
theorem hasMinorSymm_stiffnessC {d : ℕ} (kEta kTau : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ) :
    Elasticity.HasMinorSymm (stiffnessC kEta kTau L) := by
  rw [Elasticity.hasMinorSymm_iff]; refine fun a b i j ↦ ⟨?_, ?_⟩ <;>
  · simp only [stiffnessC_apply]
    exact congrArg _ <| setIntegral_congr_fun Metric.isClosed_sphere.measurableSet fun _ _ ↦ by ring

/-- Major index symmetry of `stiffnessC`: `\mathbb{C}_{ijab} = \mathbb{C}_{abij}`. -/
theorem hasMajorSymm_stiffnessC {d : ℕ} (kEta kTau : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ) :
    Elasticity.HasMajorSymm (stiffnessC kEta kTau L) := by
  rw [Elasticity.hasMajorSymm_iff]; intro a b i j; simp only [stiffnessC_apply]; congr 1
  refine setIntegral_congr_fun Metric.isClosed_sphere.measurableSet fun c _ ↦ ?_
  rw [kron_comm a i, kron_comm b i, kron_comm a j, kron_comm b j]; ring

/-- First-pair index symmetry of `stiffnessM`: `\mathbb{M}_{baijh} = \mathbb{M}_{abijh}`. -/
theorem stiffnessM_symm_first {d : ℕ} (kEta kTau : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ)
    (a b i j h : Fin d) :
    stiffnessM kEta kTau L b a i j h = stiffnessM kEta kTau L a b i j h := by
  simp only [stiffnessM_apply]; exact congrArg _ <|
    setIntegral_congr_fun Metric.isClosed_sphere.measurableSet fun _ _ ↦ by ring

/-- Middle-pair index symmetry of `stiffnessM`: `\mathbb{M}_{abjih} = \mathbb{M}_{abijh}`. -/
theorem stiffnessM_symm_mid {d : ℕ} (kEta kTau : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ)
    (a b i j h : Fin d) :
    stiffnessM kEta kTau L a b j i h = stiffnessM kEta kTau L a b i j h := by
  simp only [stiffnessM_apply]; exact congrArg _ <|
    setIntegral_congr_fun Metric.isClosed_sphere.measurableSet fun _ _ ↦ by ring

/-- First-pair index symmetry of `stiffnessD`: `\mathbb{D}_{bac'ijh} = \mathbb{D}_{abc'ijh}`. -/
theorem stiffnessD_symm_first {d : ℕ} (kEta kTau : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ)
    (a b c' i j h : Fin d) :
    stiffnessD kEta kTau L b a c' i j h = stiffnessD kEta kTau L a b c' i j h := by
  simp only [stiffnessD_apply]; exact congrArg _ <|
    setIntegral_congr_fun Metric.isClosed_sphere.measurableSet fun _ _ ↦ by ring

/-- Second-pair index symmetry of `stiffnessD`: `\mathbb{D}_{abc'jih} = \mathbb{D}_{abc'ijh}`. -/
theorem stiffnessD_symm_second {d : ℕ} (kEta kTau : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ)
    (a b c' i j h : Fin d) :
    stiffnessD kEta kTau L a b c' j i h = stiffnessD kEta kTau L a b c' i j h := by
  simp only [stiffnessD_apply]; exact congrArg _ <|
    setIntegral_congr_fun Metric.isClosed_sphere.measurableSet fun _ _ ↦ by ring

/-- Major index symmetry of `stiffnessD`: `\mathbb{D}_{ijhabc'} = \mathbb{D}_{abc'ijh}`. -/
theorem stiffnessD_majorSymm {d : ℕ} (kEta kTau : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ)
    (a b c' i j h : Fin d) :
    stiffnessD kEta kTau L i j h a b c' = stiffnessD kEta kTau L a b c' i j h := by
  simp only [stiffnessD_apply]; congr 1
  refine setIntegral_congr_fun Metric.isClosed_sphere.measurableSet fun c _ ↦ ?_
  rw [kron_comm a i, kron_comm b i, kron_comm c' i, kron_comm a j, kron_comm b j,
    kron_comm c' j, kron_comm a h, kron_comm b h, kron_comm c' h]; ring

end IndexSymmetries

section SyntheticIdentificationAndErratum

/-- Single outer-pair symmetrization `A_{(iklj)} = (1 / 2) (A_{iklj} + A_{jkli})`. -/
noncomputable def outerSymm4 {ι : Type*} (A : ι → ι → ι → ι → ℝ) (i k l j : ι) : ℝ :=
  (1 / 2 : ℝ) * (A i k l j + A j k l i)

theorem outerSymm4_def {ι : Type*} (A : ι → ι → ι → ι → ℝ) :
    outerSymm4 A = fun i k l j ↦ (1 / 2 : ℝ) * (A i k l j + A j k l i) := by rfl

@[simp, grind =]
theorem outerSymm4_apply {ι : Type*} (A : ι → ι → ι → ι → ℝ) (i k l j : ι) :
    outerSymm4 A i k l j = (1 / 2 : ℝ) * (A i k l j + A j k l i) := by rfl

/-- Nested symmetrization `A_{(a(bc)d)} = (1 / 2) (A_{(abcd)} + A_{(acbd)})`. -/
noncomputable def nestedSymm4 {ι : Type*} (A : ι → ι → ι → ι → ℝ) (a b c d : ι) : ℝ :=
  (1 / 2 : ℝ) * (outerSymm4 A a b c d + outerSymm4 A a c b d)

theorem nestedSymm4_def {ι : Type*} (A : ι → ι → ι → ι → ℝ) :
    nestedSymm4 A = fun a b c d ↦ (1 / 2 : ℝ) * (outerSymm4 A a b c d + outerSymm4 A a c b d) := by
  rfl

@[simp, grind =]
theorem nestedSymm4_apply {ι : Type*} (A : ι → ι → ι → ι → ℝ) (a b c d : ι) :
    nestedSymm4 A a b c d = (1 / 2 : ℝ) * (outerSymm4 A a b c d + outerSymm4 A a c b d) := by rfl

/-- Expanded four-term formula for `nestedSymm4`. -/
theorem nestedSymm4_eq {ι : Type*} (A : ι → ι → ι → ι → ℝ) (a b c d : ι) :
    nestedSymm4 A a b c d = (1 / 4 : ℝ) * (A a b c d + A a c b d + A d b c a + A d c b a) := by
  simp only [nestedSymm4_apply, outerSymm4_apply]; ring

/-- Synthetic formula for `\mathbb{C}_{abij}` (eq. (22)). -/
noncomputable def stiffnessCSynth {d : ℕ} (kEta kTau : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ) :
    Elasticity.FourthOrderTensor (Fin d) :=
  fun a b i j ↦ L ^ 2 * ∫ c in Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
    ((kEta c - 4 * kTau c) * (c i * c j * c a * c b) +
      4 * kTau c * nestedSymm4 (fun p q r s ↦ kron p q * c r * c s) i a b j) ∂μHE[d - 1]

theorem stiffnessCSynth_def {d : ℕ} (kEta kTau : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ) :
    stiffnessCSynth kEta kTau L = fun a b i j ↦ L ^ 2 *
      ∫ c in Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ((kEta c - 4 * kTau c) *
        (c i * c j * c a * c b) + 4 * kTau c *
        nestedSymm4 (fun p q r s ↦ kron p q * c r * c s) i a b j) ∂μHE[d - 1] := by rfl

@[simp, grind =]
theorem stiffnessCSynth_apply {d : ℕ} (kEta kTau : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ)
    (a b i j : Fin d) : stiffnessCSynth kEta kTau L a b i j = L ^ 2 *
      ∫ c in Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ((kEta c - 4 * kTau c) *
        (c i * c j * c a * c b) + 4 * kTau c *
        nestedSymm4 (fun p q r s ↦ kron p q * c r * c s) i a b j) ∂μHE[d - 1] := by rfl

/-- Synthetic formula for `\mathbb{M}_{abijh}` (eq. (23)). -/
noncomputable def stiffnessMSynth {d : ℕ} (kEta kTau : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ)
    (a b i j h : Fin d) : ℝ :=
  (L ^ 3 / 4) * ∫ c in Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ((kEta c - 4 * kTau c) *
    (c a * c b * c i * c j * c h) + 4 * kTau c * (2 * nestedSymm4 (fun p q r s ↦
      kron p q * c r * c h * c s) i a b j - (1 / 2 : ℝ) * (kron h a * c b + kron h b * c a) *
      c j * c i)) ∂μHE[d - 1]

theorem stiffnessMSynth_def {d : ℕ} (kEta kTau : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ) :
    stiffnessMSynth kEta kTau L = fun a b i j h ↦ (L ^ 3 / 4) *
      ∫ c in Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ((kEta c - 4 * kTau c) *
        (c a * c b * c i * c j * c h) + 4 * kTau c * (2 * nestedSymm4 (fun p q r s ↦
          kron p q * c r * c h * c s) i a b j - (1 / 2 : ℝ) * (kron h a * c b + kron h b * c a) *
          c j * c i)) ∂μHE[d - 1] := by rfl

@[simp, grind =]
theorem stiffnessMSynth_apply {d : ℕ} (kEta kTau : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ)
    (a b i j h : Fin d) : stiffnessMSynth kEta kTau L a b i j h = (L ^ 3 / 4) *
      ∫ c in Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ((kEta c - 4 * kTau c) *
        (c a * c b * c i * c j * c h) + 4 * kTau c * (2 * nestedSymm4 (fun p q r s ↦
          kron p q * c r * c h * c s) i a b j - (1 / 2 : ℝ) * (kron h a * c b + kron h b * c a) *
          c j * c i)) ∂μHE[d - 1] := by rfl

/-- Literal printed synthetic formula for `\mathbb{D}_{abc'ijh}` in eq. (24)
(`ZAMM_correction_paper_am.tex:424`), omitting a factor of `2` in the second `kTau` term. -/
noncomputable def stiffnessDSynthPrinted {d : ℕ} (kEta kTau : EuclideanSpace ℝ (Fin d) → ℝ)
    (L : ℝ) (a b c' i j h : Fin d) : ℝ :=
  (L ^ 4 / 16) * ∫ c in Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ((kEta c - 4 * kTau c) *
    (c i * c j * c h * c a * c b * c c') + 4 * kTau c * (4 * nestedSymm4 (fun p q r s ↦
      kron p q * c c' * c r * c h * c s) i a b j - (1 / 2 : ℝ) * (kron h a * c c' * c b +
      kron h b * c c' * c a) * c j * c i - 2 * outerSymm4 (fun p q r s ↦
      kron p c' * c q * c r * c h * c s) i b a j + kron h c' * c b * c a * c j * c i)) ∂μHE[d - 1]

theorem stiffnessDSynthPrinted_def {d : ℕ} (kEta kTau : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ) :
    stiffnessDSynthPrinted kEta kTau L = fun a b c' i j h ↦ (L ^ 4 / 16) *
      ∫ c in Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ((kEta c - 4 * kTau c) *
        (c i * c j * c h * c a * c b * c c') + 4 * kTau c * (4 * nestedSymm4 (fun p q r s ↦
          kron p q * c c' * c r * c h * c s) i a b j - (1 / 2 : ℝ) * (kron h a * c c' * c b +
          kron h b * c c' * c a) * c j * c i - 2 * outerSymm4 (fun p q r s ↦
          kron p c' * c q * c r * c h * c s) i b a j +
          kron h c' * c b * c a * c j * c i)) ∂μHE[d - 1] := by rfl

@[simp, grind =]
theorem stiffnessDSynthPrinted_apply {d : ℕ}
    (kEta kTau : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ) (a b c' i j h : Fin d) :
    stiffnessDSynthPrinted kEta kTau L a b c' i j h = (L ^ 4 / 16) *
      ∫ c in Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ((kEta c - 4 * kTau c) *
        (c i * c j * c h * c a * c b * c c') + 4 * kTau c * (4 * nestedSymm4 (fun p q r s ↦
          kron p q * c c' * c r * c h * c s) i a b j - (1 / 2 : ℝ) * (kron h a * c c' * c b +
          kron h b * c c' * c a) * c j * c i - 2 * outerSymm4 (fun p q r s ↦
          kron p c' * c q * c r * c h * c s) i b a j +
          kron h c' * c b * c a * c j * c i)) ∂μHE[d - 1] := by rfl

/-- Repaired synthetic formula for `\mathbb{D}_{abc'ijh}` with factor `2` in the
`-\delta_{h(a} \hat{c}_{c'} \hat{c}_{b)} \hat{c}_j \hat{c}_i` term. -/
noncomputable def stiffnessDSynth {d : ℕ} (kEta kTau : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ)
    (a b c' i j h : Fin d) : ℝ :=
  (L ^ 4 / 16) * ∫ c in Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ((kEta c - 4 * kTau c) *
    (c i * c j * c h * c a * c b * c c') + 4 * kTau c * (4 * nestedSymm4 (fun p q r s ↦
      kron p q * c c' * c r * c h * c s) i a b j - 2 * ((1 / 2 : ℝ) * (kron h a * c c' * c b +
      kron h b * c c' * c a) * c j * c i) - 2 * outerSymm4 (fun p q r s ↦
      kron p c' * c q * c r * c h * c s) i b a j + kron h c' * c b * c a * c j * c i)) ∂μHE[d - 1]

theorem stiffnessDSynth_def {d : ℕ} (kEta kTau : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ) :
    stiffnessDSynth kEta kTau L = fun a b c' i j h ↦ (L ^ 4 / 16) *
      ∫ c in Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ((kEta c - 4 * kTau c) *
        (c i * c j * c h * c a * c b * c c') + 4 * kTau c * (4 * nestedSymm4 (fun p q r s ↦
          kron p q * c c' * c r * c h * c s) i a b j - 2 * ((1 / 2 : ℝ) * (kron h a * c c' * c b +
          kron h b * c c' * c a) * c j * c i) - 2 * outerSymm4 (fun p q r s ↦
          kron p c' * c q * c r * c h * c s) i b a j +
          kron h c' * c b * c a * c j * c i)) ∂μHE[d - 1] := by rfl

@[simp, grind =]
theorem stiffnessDSynth_apply {d : ℕ} (kEta kTau : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ)
    (a b c' i j h : Fin d) : stiffnessDSynth kEta kTau L a b c' i j h = (L ^ 4 / 16) *
      ∫ c in Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ((kEta c - 4 * kTau c) *
        (c i * c j * c h * c a * c b * c c') + 4 * kTau c * (4 * nestedSymm4 (fun p q r s ↦
          kron p q * c c' * c r * c h * c s) i a b j - 2 * ((1 / 2 : ℝ) * (kron h a * c c' * c b +
          kron h b * c c' * c a) * c j * c i) - 2 * outerSymm4 (fun p q r s ↦
          kron p c' * c q * c r * c h * c s) i b a j +
          kron h c' * c b * c a * c j * c i)) ∂μHE[d - 1] := by rfl

/-- Equivalence of `stiffnessC` (eq. (19)) and its synthetic form `stiffnessCSynth` (eq. (22)). -/
theorem stiffnessC_eq_synth {d : ℕ} (kEta kTau : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ) :
    stiffnessC kEta kTau L = stiffnessCSynth kEta kTau L := by
  funext a b i j; simp only [stiffnessC_apply, stiffnessCSynth_apply]; exact congrArg _ <|
    setIntegral_congr_fun Metric.isClosed_sphere.measurableSet fun _ _ ↦ by
      rw [nestedSymm4_eq]; ring

/-- Equivalence of `stiffnessM` (eq. (20)) and its synthetic form `stiffnessMSynth` (eq. (23)). -/
theorem stiffnessM_eq_synth {d : ℕ} (kEta kTau : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ) :
    stiffnessM kEta kTau L = stiffnessMSynth kEta kTau L := by
  funext a b i j h; simp only [stiffnessM_apply, stiffnessMSynth_apply]; exact congrArg _ <|
    setIntegral_congr_fun Metric.isClosed_sphere.measurableSet fun _ _ ↦ by
      rw [nestedSymm4_eq]; ring

/-- Sharp repair of eq. (24): `stiffnessD` (eq. (21)) equals `stiffnessDSynth`. -/
theorem stiffnessD_eq_synth {d : ℕ} (kEta kTau : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ) :
    stiffnessD kEta kTau L = stiffnessDSynth kEta kTau L := by
  funext a b c' i j h; simp only [stiffnessD_apply, stiffnessDSynth_apply]; exact congrArg _ <|
    setIntegral_congr_fun Metric.isClosed_sphere.measurableSet fun _ _ ↦ by
      rw [nestedSymm4_eq, outerSymm4_apply]; ring

/-- Erratum 1 disproof: literal printed eq. (24) (`stiffnessDSynthPrinted`) differs from eq. (21)
(`stiffnessD`) already for isotropic 2D stiffnesses `kEta = kTau = 1`, `L = 1`, at `0 0 0 0 0 0`. -/
theorem erratum_stiffnessDSynthPrinted_ne :
    stiffnessDSynthPrinted (fun _ : EuclideanSpace ℝ (Fin 2) ↦ 1) (fun _ ↦ 1) 1 0 0 0 0 0 0 ≠
      stiffnessD (fun _ : EuclideanSpace ℝ (Fin 2) ↦ 1) (fun _ ↦ 1) 1 0 0 0 0 0 0 := by
  have h4 : IntegrableOn (fun c : EuclideanSpace ℝ (Fin 2) ↦ c 0 * c 0 * c 0 * c 0)
      (Metric.sphere 0 1) μHE[1] := integrableOn_sphere_of_continuousOn
    (Continuous.continuousOn (by repeat (first | exact cont_coord _ | apply continuous_mul_pt)))
  have hd := integrableOn_dIntegrand (d := 2) (kEta := fun _ ↦ 1) (kTau := fun _ ↦ 1)
    continuousOn_const continuousOn_const 0 0 0 0 0 0
  have hp :
      stiffnessDSynthPrinted (fun _ : EuclideanSpace ℝ (Fin 2) ↦ 1) (fun _ ↦ 1) 1 0 0 0 0 0 0 =
        stiffnessD (fun _ : EuclideanSpace ℝ (Fin 2) ↦ 1) (fun _ ↦ 1) 1 0 0 0 0 0 0 +
          (1 / 4 : ℝ) * ∫ c in Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
            c 0 * c 0 * c 0 * c 0 ∂μHE[1] := by
    simp only [stiffnessDSynthPrinted_apply, stiffnessD_apply, one_pow, kron_self,
      nestedSymm4_eq, outerSymm4_apply]
    rw [setIntegral_congr_fun Metric.isClosed_sphere.measurableSet
      (g := fun c ↦ dIntegrand (fun _ : EuclideanSpace ℝ (Fin 2) ↦ 1) (fun _ ↦ 1)
        0 0 0 0 0 0 c + 4 * (c 0 * c 0 * c 0 * c 0))
      (fun c _ ↦ by simp only [dIntegrand, kron_self]; ring),
      integral_add hd (h4.const_mul 4), integral_const_mul]
    simp only [dIntegrand, kron_self]; ring
  rw [hp, show ∫ c in Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
    c 0 * c 0 * c 0 * c 0 ∂μHE[1] = 3 * Real.pi / 4 from by
      rw [integral_sphere_fin_two_prod_four 0 0 0 0]; simp only [kron_self]; ring]
  linarith [Real.pi_pos]

end SyntheticIdentificationAndErratum

section NonVacuityWitness

/-- Genuine orientation-dependent normal stiffness `k_η(c) = 1 + c₀` on `ℝ²`. -/
def sampleKEta (c : EuclideanSpace ℝ (Fin 2)) : ℝ := 1 + c 0

theorem sampleKEta_def : sampleKEta = fun c : EuclideanSpace ℝ (Fin 2) ↦ 1 + c 0 := by rfl

@[simp, grind =]
theorem sampleKEta_apply (c : EuclideanSpace ℝ (Fin 2)) : sampleKEta c = 1 + c 0 := by rfl

/-- Genuine orientation-dependent tangent stiffness `k_τ(c) = 1 + c₁²` on `ℝ²`. -/
def sampleKTau (c : EuclideanSpace ℝ (Fin 2)) : ℝ := 1 + c 1 ^ 2

theorem sampleKTau_def : sampleKTau = fun c : EuclideanSpace ℝ (Fin 2) ↦ 1 + c 1 ^ 2 := by rfl

@[simp, grind =]
theorem sampleKTau_apply (c : EuclideanSpace ℝ (Fin 2)) : sampleKTau c = 1 + c 1 ^ 2 := by rfl

private lemma integral_sphere_prod_seven_eq_zero {d : ℕ} (a₁ a₂ a₃ a₄ a₅ a₆ a₇ : Fin d) :
    ∫ c in Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      c a₁ * c a₂ * c a₃ * c a₄ * c a₅ * c a₆ * c a₇ ∂μHE[d - 1] = 0 := by
  rw [setIntegral_sphere_eq_integral_toSphere]
  let γ : Fin (2 * 3 + 1) → Fin d := ![a₁, a₂, a₃, a₄, a₅, a₆, a₇]
  have hprod : ∀ c : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      c.1 a₁ * c.1 a₂ * c.1 a₃ * c.1 a₄ * c.1 a₅ * c.1 a₆ * c.1 a₇ = ∏ r, c.1 (γ r) := by
    intro c; simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one,
      Matrix.cons_val_zero, Matrix.cons_val_succ, γ]; ring
  simp_rw [hprod]; exact integral_toSphere_prod_coord_eq_zero_of_odd a₁.pos γ

private lemma integral_add5 {α : Type*} [MeasurableSpace α] (μ : Measure α) (s : Set α)
    {f₁ f₂ f₃ f₄ f₅ : α → ℝ} (h₁ : IntegrableOn f₁ s μ) (h₂ : IntegrableOn f₂ s μ)
    (h₃ : IntegrableOn f₃ s μ) (h₄ : IntegrableOn f₄ s μ) (h₅ : IntegrableOn f₅ s μ) :
    ∫ c in s, (f₁ c + f₂ c + f₃ c + f₄ c + f₅ c) ∂μ = ∫ c in s, f₁ c ∂μ +
      ∫ c in s, f₂ c ∂μ + ∫ c in s, f₃ c ∂μ + ∫ c in s, f₄ c ∂μ + ∫ c in s, f₅ c ∂μ := by
  have h12 : IntegrableOn (fun c ↦ f₁ c + f₂ c) s μ := h₁.add h₂
  have h123 : IntegrableOn (fun c ↦ f₁ c + f₂ c + f₃ c) s μ := h12.add h₃
  have h1234 : IntegrableOn (fun c ↦ f₁ c + f₂ c + f₃ c + f₄ c) s μ := h123.add h₄
  rw [integral_add h1234 h₅, integral_add h123 h₄, integral_add h12 h₃, integral_add h₁ h₂]

private lemma continuous_sub_pt {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x ↦ f x - g x) := hf.sub hg

private lemma continuous_add_pt {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x ↦ f x + g x) := hf.add hg

/-- Non-vacuity witness for Section 4 on `EuclideanSpace ℝ (Fin 2)` with anisotropic stiffnesses
`sampleKEta`, `sampleKTau`, placement `samplePlacement` at `samplePoint`, and `L = 1`. -/
theorem nonvacuity_strainEnergy_fin2 :
    ContinuousOn sampleKEta (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
    ContinuousOn sampleKTau (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
    ContDiffAt ℝ 2 samplePlacement samplePoint ∧
    stiffnessM sampleKEta sampleKTau 1 ≠ 0 ∧
    0 < strainEnergyDensityOfPlacement sampleKEta sampleKTau samplePlacement samplePoint 1 ∧
    strainEnergyDensityOfPlacement sampleKEta sampleKTau samplePlacement samplePoint 1 =
      (1 / 2 : ℝ) * ∑ a : Fin 2, ∑ b : Fin 2, ∑ i : Fin 2, ∑ j : Fin 2,
        stiffnessC sampleKEta sampleKTau 1 a b i j *
          Matrix.greenStVenant (Matrix.deformationMatrix samplePlacement samplePoint) i j *
          Matrix.greenStVenant (Matrix.deformationMatrix samplePlacement samplePoint) a b +
      ∑ a : Fin 2, ∑ b : Fin 2, ∑ i : Fin 2, ∑ j : Fin 2, ∑ h : Fin 2,
        stiffnessM sampleKEta sampleKTau 1 a b i j h *
          Matrix.greenStVenant (Matrix.deformationMatrix samplePlacement samplePoint) a b *
          greenStVenantDeriv samplePlacement samplePoint i j h +
      (1 / 2 : ℝ) * ∑ a : Fin 2, ∑ b : Fin 2, ∑ c' : Fin 2, ∑ i : Fin 2, ∑ j : Fin 2,
        ∑ h : Fin 2, stiffnessD sampleKEta sampleKTau 1 a b c' i j h *
          greenStVenantDeriv samplePlacement samplePoint i j h *
          greenStVenantDeriv samplePlacement samplePoint a b c' := by
  have hkEta : ContinuousOn sampleKEta (Metric.sphere 0 1) :=
    (continuous_const.add (cont_coord 0)).continuousOn
  have hkTau : ContinuousOn sampleKTau (Metric.sphere 0 1) :=
    (continuous_const.add ((cont_coord 1).pow 2)).continuousOn
  have hAt : ContDiffAt ℝ 2 samplePlacement samplePoint := contDiff_samplePlacement.contDiffAt
  have hM0 : stiffnessM sampleKEta sampleKTau 1 0 0 0 0 0 = 5 * Real.pi / 32 := by
    simp only [stiffnessM_apply, one_pow, kron_self, sampleKEta_apply, sampleKTau_apply]
    rw [setIntegral_congr_fun Metric.isClosed_sphere.measurableSet
        (g := fun c ↦ c 0 * c 0 * c 0 * c 0 * c 0 * c 0 +
          (-3 * (c 0 * c 0 * c 0 * c 0 * c 0)) +
          (-4 * (c 0 * c 0 * c 0 * c 0 * c 0 * c 1 * c 1)) +
          (4 * (c 0 * c 0 * c 0)) + (4 * (c 0 * c 0 * c 0 * c 1 * c 1)))
        (fun c _ ↦ by ring),
      integral_add5]
    · rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
        integral_sphere_fin_two_prod_six 0 0 0 0 0 0,
        integral_sphere_prod_five_eq_zero (d := 2) 0 0 0 0 0,
        integral_sphere_prod_seven_eq_zero (d := 2) 0 0 0 0 0 1 1,
        integral_sphere_prod_three_eq_zero (d := 2) 0 0 0,
        integral_sphere_prod_five_eq_zero (d := 2) 0 0 0 1 1]
      simp only [kronPair6_apply, kron_self]; ring
    all_goals exact integrableOn_sphere_of_continuousOn (Continuous.continuousOn (by
      repeat (first | exact continuous_const | exact cont_coord _ | apply continuous_mul_pt)))
  have hMne : stiffnessM sampleKEta sampleKTau 1 ≠ 0 := fun hz ↦ by
    have h0 : stiffnessM sampleKEta sampleKTau 1 0 0 0 0 0 = 0 :=
      congrFun (congrFun (congrFun (congrFun (congrFun hz 0) 0) 0) 0) 0
    rw [hM0] at h0; linarith [Real.pi_pos]
  have hUpos :
      0 < strainEnergyDensityOfPlacement sampleKEta sampleKTau samplePlacement samplePoint 1 := by
    rw [strainEnergyDensityOfPlacement_apply, setIntegral_sphere_eq_integral_toSphere]
    set uFn : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := fun c ↦
      objRelDisp (Matrix.greenStVenant (Matrix.deformationMatrix samplePlacement samplePoint))
        (placementGradProd (Matrix.deformationMatrix samplePlacement samplePoint)
          (deformationGradDeriv samplePlacement samplePoint)) 1 c
    set g : EuclideanSpace ℝ (Fin 2) → ℝ := fun c ↦
      (1 / 2 : ℝ) * sampleKEta c * (normalDisp (uFn c) c) ^ 2 +
        (1 / 2 : ℝ) * sampleKTau c * ∑ i : Fin 2, (tangentDisp (uFn c) c i) ^ 2
    have hcompCont : Continuous (fun c : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        g (c : EuclideanSpace ℝ (Fin 2))) := by
      refine Continuous.comp (g := g) ?_ continuous_subtype_val
      simp only [g, uFn, sampleKEta_apply, sampleKTau_apply, objRelDisp_apply, normalDisp_apply,
        tangentDisp_apply, Fin.sum_univ_two]
      repeat (first | exact continuous_const | exact cont_coord _ | apply continuous_sub_pt |
        apply continuous_add_pt | apply continuous_mul_pt)
    have hnonneg : 0 ≤ fun c : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        g (c : EuclideanSpace ℝ (Fin 2)) := fun c ↦ by
      have hn := congrArg (· ^ 2) (mem_sphere_zero_iff_norm.mp c.2)
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hn
      change c.1 0 ^ 2 + c.1 1 ^ 2 = 1 ^ 2 at hn
      have hk1 : 0 ≤ sampleKEta c := by
        rw [sampleKEta_apply]; nlinarith [sq_nonneg (c.1 0), sq_nonneg (c.1 1)]
      have hk2 : 0 ≤ sampleKTau c := by rw [sampleKTau_apply]; positivity
      exact add_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have hx0 : g (⟨sampleDir, mem_sphere_zero_iff_norm.mpr norm_sampleDir⟩ :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ≠ 0 := by
      have hk1 : 0 ≤ sampleKEta sampleDir := by rw [sampleKEta_apply, sampleDir_apply]; norm_num
      have hk2 : 0 < sampleKTau sampleDir := by rw [sampleKTau_apply, sampleDir_apply]; norm_num
      have hterm2 : 0 < ∑ i : Fin 2, (tangentDisp (uFn sampleDir) sampleDir i) ^ 2 := by
        rw [Fin.sum_univ_two]
        linarith [sq_pos_of_ne_zero nonvacuity_witness_fin2.2.2.2.2.2.2.2.2.2,
          sq_nonneg (tangentDisp (uFn sampleDir) sampleDir 1)]
      exact (show 0 < g sampleDir by
        dsimp only [g]; nlinarith [sq_nonneg (normalDisp (uFn sampleDir) sampleDir)]).ne'
    exact integral_pos_of_integrable_nonneg_ne_zero hcompCont
      (hcompCont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      hnonneg hx0
  exact ⟨hkEta, hkTau, hAt, hMne, hUpos,
    strainEnergyDensityOfPlacement_eq_stiffness_expansion hkEta hkTau hAt 1⟩

end NonVacuityWitness

end Papers.arxiv_2506_14932
