module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondřej Kubů, Piergiulio Tempesta,
   "Stäckel and Eisenhart lifts, Haantjes geometry and Gravitation", arXiv:2509.19950,
   https://arxiv.org/abs/2509.19950, DOI: https://doi.org/10.1098/rspa.2025.1103. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_19950.HaantjesStackel
public import Papers.arxiv_2509_19950.RiemannianEisenhart

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import TauCeti.Geometry.Manifold.DifferentialForm.Squared

/-!
# Momentum-Dependent Stäckel–Haantjes Example and Parabolic Taub–NUT Conformal Lift

This module formalizes Section 4.2 of Kubů and Tempesta (`arXiv:2509.19950`), constructing the
explicit momentum-dependent Stäckel lift matrix `\ref{Stackel 2}` for the algebra
`𝒜₂ = {H₁, H₃, H₄}` (with `H₂ = 2 H₁ - H₃`), deriving the explicit Haantjes operators
`K₁, K₂, K₃` (`\ref{K1 cart mom}`, `\ref{K2 cart mom}`, and `K₃`), proving their mutual
commutativity, `C^∞`-basis generation of `haantjesAlgebraOn U`, Haantjes chain relations
`K_a^T dH₁ = dH_b`, and an explicit non-projectability witness (`V₁ = p₁`, `V₂ = 1`), together with
the configuration-only metric interpretation (`Remark`, Section 4.2) and the parabolic-cylindrical
Coulomb conformal factor `Ω = 1 - λ / r` (`Remark \ref{rmk:conformal}`, Section 3.6).

## Main declarations

* `cartMomBase2D`, `momStackelLiftMatrix`, `momStackelLiftHamiltonians`,
  `momStackelLiftHamiltonians_zero`, `momStackelLiftHamiltonians_one`,
  `momStackelLiftHamiltonians_two`, `momStackelH₂`: the algebra `𝒜₂ = {H₁, H₃, H₄}`
  associated with `\ref{Stackel 2}` and `H₂ = 2 H₁ - H₃`.
* `poissonBracket_momStackel_eq_zero`: mutual involution of `H₁, H₂, H₃, H₄`.
* `momK₁`, `momK₂`, `momK₃`, `momK₁_apply_basis`, `momK₂_apply_basis`, `momK₃_apply_basis`:
  explicit diagonal entries of `\ref{K1 cart mom}`, `\ref{K2 cart mom}`, and `K₃`.
* `momK_isGeneratedByBasis`, `momK_transposeOneForm_dH₁`,
  `momStackel_generatesHaantjesChain`: symplectic-Haantjes structure and Haantjes chain for
  `𝒜₂ = {H₁, H₃, H₄}`.
* `exists_nonProjectable_momK`: non-projectability of `K₁, K₂, K₃` for `V₁ = p₁, V₂ = 1`.
* `configOnly_momK_isFiberProjectable`, `configOnly_momH_eq_geodesicQuad`: configuration-only
  metric and projectability remark (Section 4.2).
* `parabolicBase2D`, `taubNutConformalFactor`, `taubNutConformalFactor_eq`,
  `taubNutConformalFactor_coulomb`: parabolic-cylindrical Coulomb conformal factor `Ω = 1 - λ / r`
  (`Remark \ref{rmk:conformal}`).

## Source correspondence

* Kubů and Tempesta, *Stäckel and Eisenhart lifts, Haantjes geometry and Gravitation*
  (`arXiv:2509.19950v4`): Section `\ref{sec:3.6}` (`Remark~\ref{rmk:conformal}`, Taub–NUT factor)
  and Section `\ref{sec:4}`, Subsection 4.2 (`\ref{Stackel 2}`–`\ref{K2 cart mom}` and Remark).
-/

public section

noncomputable section

open Bundle Filter Manifold Module Set Topology
open scoped ContDiff Matrix

namespace Papers.arxiv_2509_19950

/-! ### 1. Momentum-dependent Stäckel lift matrix `\ref{Stackel 2}` and Hamiltonians `𝒜₂` -/

section MomStackelExample

/-- Seed `2 × 2` Stäckel matrix `[[1, -1/2], [0, 1/2]]` whose inverse `[[1, 1], [0, 2]]`
generates `{H₁, H₃}` in `𝒜₂ = {H₁, H₃, H₄}`. -/
def cartMomBase2D (_x : PhaseSpace 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, -(1 / 2); 0, 1 / 2]

/-- Unfolding lemma for `cartMomBase2D`. -/
theorem cartMomBase2D_def (x : PhaseSpace 2) :
    cartMomBase2D x = !![1, -(1 / 2); 0, 1 / 2] := by rfl

/-- Determinant of `cartMomBase2D` is `1 / 2`. -/
@[simp] theorem det_cartMomBase2D (x : PhaseSpace 2) :
    (cartMomBase2D x).det = 1 / 2 := by
  rw [cartMomBase2D_def, Matrix.det_fin_two_of]; norm_num

/-- `cartMomBase2D` is configuration-row-separated (constant). -/
theorem isConfigRowSeparated_cartMomBase2D : IsConfigRowSeparated cartMomBase2D := by
  rw [isConfigRowSeparated_iff]; intro _ _ _ _ _; rfl

/-- The `3 × 3` lifting matrix `\ref{Stackel 2}` with arbitrary `V₁(x¹, p₁)` and `V₂(x², p₂)`. -/
def momStackelLiftMatrix (V₁ V₂ : ℝ → ℝ → ℝ) : PhaseSpace 3 → Matrix (Fin 3) (Fin 3) ℝ :=
  stackelLiftMatrix cartMomBase2D (fun i q p ↦ -(if i = 0 then V₁ q p else V₂ q p))
    (fun _ _ ↦ 1)

/-- Explicit `3 × 3` matrix form of `momStackelLiftMatrix` matching `\ref{Stackel 2}`. -/
theorem momStackelLiftMatrix_eq_explicit (V₁ V₂ : ℝ → ℝ → ℝ) (x : PhaseSpace 3) :
    momStackelLiftMatrix V₁ V₂ x =
      !![1, -(1 / 2), -V₁ (x.1 0) (x.2 0);
         0, 1 / 2, -V₂ (x.1 1) (x.2 1);
         0, 0, 1] := by
  ext i j
  cases i using Fin.lastCases with
  | last =>
    cases j using Fin.lastCases with
    | last => rw [momStackelLiftMatrix, stackelLiftMatrix_last_last]; rfl
    | cast j =>
      rw [momStackelLiftMatrix, stackelLiftMatrix_last_castSucc]
      fin_cases j <;> rfl
  | cast i =>
    cases j using Fin.lastCases with
    | last =>
      rw [momStackelLiftMatrix, stackelLiftMatrix_castSucc_last]
      fin_cases i <;> rfl
    | cast j =>
      rw [momStackelLiftMatrix, stackelLiftMatrix_castSucc_castSucc, cartMomBase2D_def]
      fin_cases i <;> fin_cases j <;> rfl

/-- Determinant of `momStackelLiftMatrix` is `1 / 2`. -/
@[simp] theorem det_momStackelLiftMatrix (V₁ V₂ : ℝ → ℝ → ℝ) (x : PhaseSpace 3) :
    (momStackelLiftMatrix V₁ V₂ x).det = 1 / 2 := by
  rw [momStackelLiftMatrix, det_stackelLiftMatrix, det_cartMomBase2D]; norm_num

/-- Explicit inverse `(momStackelLiftMatrix V₁ V₂ x)⁻¹` matching `\ref{Stackel 2}`. -/
theorem inv_momStackelLiftMatrix_eq_explicit (V₁ V₂ : ℝ → ℝ → ℝ) (x : PhaseSpace 3) :
    (momStackelLiftMatrix V₁ V₂ x)⁻¹ =
      !![1, 1, V₁ (x.1 0) (x.2 0) + V₂ (x.1 1) (x.2 1);
         0, 2, 2 * V₂ (x.1 1) (x.2 1);
         0, 0, 1] := by
  refine Matrix.inv_eq_right_inv ?_
  rw [momStackelLiftMatrix_eq_explicit]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Separated kinetic vector `[p₁² / 2, p₂² / 2, p_u² / 2]`. -/
def momStackelVec (x : PhaseSpace 3) : Fin 3 → ℝ :=
  ![(x.2 0) ^ 2 / 2, (x.2 1) ^ 2 / 2, (x.2 2) ^ 2 / 2]

/-- `momStackelVec` is separated. -/
theorem isSeparatedVec_momStackelVec : IsSeparatedVec momStackelVec := by
  rw [isSeparatedVec_iff]
  intro i x y _ hp
  fin_cases i
  · exact congrArg (fun z : ℝ ↦ z ^ 2 / 2) hp
  · exact congrArg (fun z : ℝ ↦ z ^ 2 / 2) hp
  · exact congrArg (fun z : ℝ ↦ z ^ 2 / 2) hp

/-- Smoothness of `momStackelVec` on `PhaseSpace 3`. -/
theorem contDiff_momStackelVec (i : Fin 3) : ContDiff ℝ ∞ (fun x ↦ momStackelVec x i) := by
  fin_cases i
  · exact (((EuclideanSpace.proj (𝕜 :=
    ℝ) (0 : Fin 3)).contDiff.comp contDiff_snd).pow 2).div_const 2
  · exact (((EuclideanSpace.proj (𝕜 :=
    ℝ) (1 : Fin 3)).contDiff.comp contDiff_snd).pow 2).div_const 2
  · exact (((EuclideanSpace.proj (𝕜 :=
    ℝ) (2 : Fin 3)).contDiff.comp contDiff_snd).pow 2).div_const 2

/-- The lifted Hamiltonians `(H₁, H₃, H₄)` associated with `\ref{Stackel 2}`. -/
def momStackelLiftHamiltonians (V₁ V₂ : ℝ → ℝ → ℝ) (x : PhaseSpace 3) : Fin 3 → ℝ :=
  stackelLiftHamiltonians cartMomBase2D (fun i q p ↦ -(if i = 0 then V₁ q p else V₂ q p))
    (fun _ _ ↦ 1) momStackelVec x

/-- Explicit formula for `H₁ = momStackelLiftHamiltonians V₁ V₂ x 0`. -/
theorem momStackelLiftHamiltonians_zero (V₁ V₂ : ℝ → ℝ → ℝ) (x : PhaseSpace 3) :
    momStackelLiftHamiltonians V₁ V₂ x 0 =
      (1 / 2) * ((x.2 0) ^ 2 + (x.2 1) ^ 2 + (V₁ (x.1 0) (x.2 0) + V₂ (x.1 1) (x.2 1)) *
        (x.2 2) ^ 2) := by
  rw [momStackelLiftHamiltonians, stackelLiftHamiltonians_def, stackelHamiltonians_apply]
  change ∑ k : Fin 3, (momStackelLiftMatrix V₁ V₂ x)⁻¹ 0 k * momStackelVec x k = _
  rw [inv_momStackelLiftMatrix_eq_explicit, Fin.sum_univ_three]
  simp [momStackelVec]; ring

/-- Explicit formula for `H₃ = momStackelLiftHamiltonians V₁ V₂ x 1`. -/
theorem momStackelLiftHamiltonians_one (V₁ V₂ : ℝ → ℝ → ℝ) (x : PhaseSpace 3) :
    momStackelLiftHamiltonians V₁ V₂ x 1 =
      (x.2 1) ^ 2 + V₂ (x.1 1) (x.2 1) * (x.2 2) ^ 2 := by
  rw [momStackelLiftHamiltonians, stackelLiftHamiltonians_def, stackelHamiltonians_apply]
  change ∑ k : Fin 3, (momStackelLiftMatrix V₁ V₂ x)⁻¹ 1 k * momStackelVec x k = _
  rw [inv_momStackelLiftMatrix_eq_explicit, Fin.sum_univ_three]
  simp [momStackelVec]; ring

/-- Explicit formula for `H₄ = momStackelLiftHamiltonians V₁ V₂ x 2`. -/
theorem momStackelLiftHamiltonians_two (V₁ V₂ : ℝ → ℝ → ℝ) (x : PhaseSpace 3) :
    momStackelLiftHamiltonians V₁ V₂ x 2 = (1 / 2) * (x.2 2) ^ 2 := by
  rw [momStackelLiftHamiltonians, stackelLiftHamiltonians_def, stackelHamiltonians_apply]
  change ∑ k : Fin 3, (momStackelLiftMatrix V₁ V₂ x)⁻¹ 2 k * momStackelVec x k = _
  rw [inv_momStackelLiftMatrix_eq_explicit, Fin.sum_univ_three]
  simp [momStackelVec]; ring

/-- Complementary integral `H₂ := 2 H₁ - H₃ = p₁² + V₁(x¹, p₁) p_u²` (`L877`). -/
def momStackelH₂ (V₁ V₂ : ℝ → ℝ → ℝ) (x : PhaseSpace 3) : ℝ :=
  2 * momStackelLiftHamiltonians V₁ V₂ x 0 - momStackelLiftHamiltonians V₁ V₂ x 1

/-- Explicit formula for `H₂ = p₁² + V₁(x¹, p₁) p_u²`. -/
theorem momStackelH₂_eq (V₁ V₂ : ℝ → ℝ → ℝ) (x : PhaseSpace 3) :
    momStackelH₂ V₁ V₂ x = (x.2 0) ^ 2 + V₁ (x.1 0) (x.2 0) * (x.2 2) ^ 2 := by
  rw [momStackelH₂, momStackelLiftHamiltonians_zero, momStackelLiftHamiltonians_one]
  ring

/-- Mutual involution of `{H₁, H₃, H₄}` under both `stdOmega 3` and `paperOmega 3`. -/
theorem poissonBracket_momStackel_eq_zero {V₁ V₂ : ℝ → ℝ → ℝ} {x : PhaseSpace 3}
    (hV₁ : DifferentiableAt ℝ (fun y : PhaseSpace 3 ↦ V₁ (y.1 0) (y.2 0)) x)
    (hV₂ : DifferentiableAt ℝ (fun y : PhaseSpace 3 ↦ V₂ (y.1 1) (y.2 1)) x)
    (a b : Fin 3) :
    (stdOmega 3).poissonBracket
        (fun y ↦ momStackelLiftHamiltonians V₁ V₂ y a)
        (fun y ↦ momStackelLiftHamiltonians V₁ V₂ y b) x = 0 ∧
      (paperOmega 3).poissonBracket
        (fun y ↦ momStackelLiftHamiltonians V₁ V₂ y a)
        (fun y ↦ momStackelLiftHamiltonians V₁ V₂ y b) x = 0 := by
  have hcol_diff : ∀ i : Fin 2, DifferentiableAt ℝ
      (fun y : PhaseSpace 3 ↦ -(if i = 0 then V₁ (y.1 i.castSucc) (y.2 i.castSucc)
        else V₂ (y.1 i.castSucc) (y.2 i.castSucc))) x := fun i ↦ by
    fin_cases i
    · simpa using hV₁.neg
    · simpa using hV₂.neg
  have hstd := poissonBracket_stackelLiftHamiltonians_eq_zero
    (col := fun i q p ↦ -(if i = 0 then V₁ q p else V₂ q p)) (bottom := fun _ _ ↦ 1)
    isConfigRowSeparated_cartMomBase2D.isRowSeparated isSeparatedVec_momStackelVec
    (fun _ _ ↦ differentiableAt_const _) hcol_diff (differentiableAt_const _)
    (fun i ↦ (contDiff_momStackelVec i).differentiable (by simp) x)
    (by simp) (by norm_num) a b
  exact ⟨hstd, (poissonBracket_paperOmega_eq_zero_iff _ _ x).mpr hstd⟩

/-! ### 2. Explicit Haantjes operators `K₁, K₂, K₃` (`\ref{K1 cart mom}`--`K3`) -/

/-- Haantjes operator `K₁` (`\ref{K1 cart mom}`) associated with `H₂ = 2 H₁ - H₃`. -/
def momK₁ (U : TopologicalSpace.Opens (PhaseSpace 3)) (V₁ V₂ : ℝ → ℝ → ℝ)
    (hV₁ : ContDiffOn ℝ ∞ (fun x : PhaseSpace 3 ↦ V₁ (x.1 0) (x.2 0)) (U : Set (PhaseSpace 3)))
    (hV₂ : ContDiffOn ℝ ∞ (fun x : PhaseSpace 3 ↦ V₂ (x.1 1) (x.2 1)) (U : Set (PhaseSpace 3)))
    (hsum : ∀ x ∈ (U : Set (PhaseSpace 3)), V₁ (x.1 0) (x.2 0) + V₂ (x.1 1) (x.2 1) ≠ 0) :
    Haantjes.OperatorField 𝓘(ℝ, PhaseSpace 3) U :=
  diagOpOn U ![restrictSmoothOn U (fun _ ↦ 2) contDiffOn_const, 0, restrictSmoothOn U
    (fun x ↦ 2 * V₁ (x.1 0) (x.2 0) / (V₁ (x.1 0) (x.2 0) + V₂ (x.1 1) (x.2 1)))
    ((contDiffOn_const.mul hV₁).div (hV₁.add hV₂) hsum)]

/-- Haantjes operator `K₂` (`\ref{K2 cart mom}`) associated with `H₃`. -/
def momK₂ (U : TopologicalSpace.Opens (PhaseSpace 3)) (V₁ V₂ : ℝ → ℝ → ℝ)
    (hV₁ : ContDiffOn ℝ ∞ (fun x : PhaseSpace 3 ↦ V₁ (x.1 0) (x.2 0)) (U : Set (PhaseSpace 3)))
    (hV₂ : ContDiffOn ℝ ∞ (fun x : PhaseSpace 3 ↦ V₂ (x.1 1) (x.2 1)) (U : Set (PhaseSpace 3)))
    (hsum : ∀ x ∈ (U : Set (PhaseSpace 3)), V₁ (x.1 0) (x.2 0) + V₂ (x.1 1) (x.2 1) ≠ 0) :
    Haantjes.OperatorField 𝓘(ℝ, PhaseSpace 3) U :=
  diagOpOn U ![0, restrictSmoothOn U (fun _ ↦ 2) contDiffOn_const, restrictSmoothOn U
    (fun x ↦ 2 * V₂ (x.1 1) (x.2 1) / (V₁ (x.1 0) (x.2 0) + V₂ (x.1 1) (x.2 1)))
    ((contDiffOn_const.mul hV₂).div (hV₁.add hV₂) hsum)]

/-- Haantjes operator `K₃` associated with `H₄`. -/
def momK₃ (U : TopologicalSpace.Opens (PhaseSpace 3)) (V₁ V₂ : ℝ → ℝ → ℝ)
    (hV₁ : ContDiffOn ℝ ∞ (fun x : PhaseSpace 3 ↦ V₁ (x.1 0) (x.2 0)) (U : Set (PhaseSpace 3)))
    (hV₂ : ContDiffOn ℝ ∞ (fun x : PhaseSpace 3 ↦ V₂ (x.1 1) (x.2 1)) (U : Set (PhaseSpace 3)))
    (hsum : ∀ x ∈ (U : Set (PhaseSpace 3)), V₁ (x.1 0) (x.2 0) + V₂ (x.1 1) (x.2 1) ≠ 0) :
    Haantjes.OperatorField 𝓘(ℝ, PhaseSpace 3) U :=
  diagOpOn U ![0, 0, restrictSmoothOn U
    (fun x ↦ 1 / (V₁ (x.1 0) (x.2 0) + V₂ (x.1 1) (x.2 1)))
    (contDiffOn_const.div (hV₁.add hV₂) hsum)]

private theorem diagOpOn_one_eq {m : ℕ} (U : TopologicalSpace.Opens (PhaseSpace m)) :
    diagOpOn U (fun _ : Fin m ↦ (1 : C^∞⟮𝓘(ℝ, PhaseSpace m), U; ℝ⟯)) = 1 := by
  rcases (mem_haantjesAlgebraOn U _).mp (haantjesAlgebraOn U).one_mem with ⟨lam1, h1⟩
  have hlam : lam1 = fun _ ↦ 1 := by
    ext r x
    have hbasis := congrArg (fun K : Haantjes.OperatorField 𝓘(ℝ, PhaseSpace m) U ↦
      TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, PhaseSpace m)) x
        (K x ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, PhaseSpace m)) x).symm
          (Haantjes.phaseSpaceStdBasis m (Sum.inl r) : TangentSpace 𝓘(ℝ, PhaseSpace m) x.1)))) h1
    have hlhs :
        TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, PhaseSpace m)) x
          ((1 : Haantjes.OperatorField 𝓘(ℝ, PhaseSpace m) U) x
            ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, PhaseSpace m)) x).symm
              (Haantjes.phaseSpaceStdBasis m (Sum.inl r) :
                TangentSpace 𝓘(ℝ, PhaseSpace m) x.1))) =
          (Haantjes.phaseSpaceStdBasis m (Sum.inl r) : TangentSpace 𝓘(ℝ, PhaseSpace m) x.1) := by
      rw [Haantjes.OperatorField.one_apply, ContinuousLinearMap.id_apply]
      exact ContinuousLinearEquiv.apply_symm_apply _ _
    have hrhs :
        TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, PhaseSpace m)) x
          (diagOpOn U lam1 x
            ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, PhaseSpace m)) x).symm
              (Haantjes.phaseSpaceStdBasis m (Sum.inl r) :
                TangentSpace 𝓘(ℝ, PhaseSpace m) x.1))) =
          lam1 r x • (Haantjes.phaseSpaceStdBasis m (Sum.inl r) :
            TangentSpace 𝓘(ℝ, PhaseSpace m) x.1) := by
      rw [diagOpOn_eq_diagBasisOpOn]
      exact diagBasisOpOn_apply_basis U (Haantjes.phaseSpaceStdBasis m) (Sum.elim lam1 lam1) x
        (Sum.inl r)
    have h1x : NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
        (Haantjes.phaseSpaceStdBasis m (Sum.inl r) : TangentSpace 𝓘(ℝ, PhaseSpace m) x.1) =
        Haantjes.phaseSpaceStdBasis m (Sum.inl r) :=
      NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) x.1 _
    have h2x : NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
        (lam1 r x • (Haantjes.phaseSpaceStdBasis m (Sum.inl r) :
          TangentSpace 𝓘(ℝ, PhaseSpace m) x.1)) =
        lam1 r x • Haantjes.phaseSpaceStdBasis m (Sum.inl r) :=
      NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) x.1 _
    have h0' := congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1)
      (hlhs.symm.trans (hbasis.trans hrhs))
    have h0 := congrArg (fun z : PhaseSpace m ↦ z.1 r) (h1x.symm.trans (h0'.trans h2x))
    have hnz : (Haantjes.phaseSpaceStdBasis m (Sum.inl r)).1 r ≠ 0 := by
      rw [Haantjes.phaseSpaceStdBasis_inl]; simp
    simpa [Pi.smul_apply, smul_eq_mul, hnz] using h0.symm
  rw [← hlam, ← h1]

private theorem diagOpOn_const_smul {m : ℕ} (U : TopologicalSpace.Opens (PhaseSpace m)) (c : ℝ)
    (lam : Fin m → C^∞⟮𝓘(ℝ, PhaseSpace m), U; ℝ⟯) :
    diagOpOn U (fun r ↦ c • lam r) = c • diagOpOn U lam := by
  simp only [diagOpOn_def, Finset.smul_sum, smul_assoc]

/-- Action of `momK₁` on the Darboux basis matching `\ref{K1 cart mom}`:
`diag(2, 0, 2 V₁ / (V₁ + V₂), 2, 0, 2 V₁ / (V₁ + V₂))`. -/
theorem momK₁_apply_basis (U : TopologicalSpace.Opens (PhaseSpace 3)) (V₁ V₂ : ℝ → ℝ → ℝ)
    (hV₁ : ContDiffOn ℝ ∞ (fun x : PhaseSpace 3 ↦ V₁ (x.1 0) (x.2 0)) (U : Set (PhaseSpace 3)))
    (hV₂ : ContDiffOn ℝ ∞ (fun x : PhaseSpace 3 ↦ V₂ (x.1 1) (x.2 1)) (U : Set (PhaseSpace 3)))
    (hsum : ∀ x ∈ (U : Set (PhaseSpace 3)), V₁ (x.1 0) (x.2 0) + V₂ (x.1 1) (x.2 1) ≠ 0)
    (x : U) (a : Fin 3 ⊕ Fin 3) :
    TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, PhaseSpace 3)) x
        (momK₁ U V₁ V₂ hV₁ hV₂ hsum x
          ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, PhaseSpace 3)) x).symm
            (Haantjes.phaseSpaceStdBasis 3 a : TangentSpace 𝓘(ℝ, PhaseSpace 3) x.1))) =
      ![2, 0, 2 * V₁ (x.1.1 0) (x.1.2 0) / (V₁ (x.1.1 0) (x.1.2 0) + V₂ (x.1.1 1) (x.1.2 1))]
          (Sum.elim id id a) •
        (Haantjes.phaseSpaceStdBasis 3 a : TangentSpace 𝓘(ℝ, PhaseSpace 3) x.1) := by
  rw [momK₁, diagOpOn_eq_diagBasisOpOn, diagBasisOpOn_apply_basis]
  rcases a with r | r <;> fin_cases r <;> (simp; rfl)

/-- Action of `momK₂` on the Darboux basis matching `\ref{K2 cart mom}`:
`diag(0, 2, 2 V₂ / (V₁ + V₂), 0, 2, 2 V₂ / (V₁ + V₂))`. -/
theorem momK₂_apply_basis (U : TopologicalSpace.Opens (PhaseSpace 3)) (V₁ V₂ : ℝ → ℝ → ℝ)
    (hV₁ : ContDiffOn ℝ ∞ (fun x : PhaseSpace 3 ↦ V₁ (x.1 0) (x.2 0)) (U : Set (PhaseSpace 3)))
    (hV₂ : ContDiffOn ℝ ∞ (fun x : PhaseSpace 3 ↦ V₂ (x.1 1) (x.2 1)) (U : Set (PhaseSpace 3)))
    (hsum : ∀ x ∈ (U : Set (PhaseSpace 3)), V₁ (x.1 0) (x.2 0) + V₂ (x.1 1) (x.2 1) ≠ 0)
    (x : U) (a : Fin 3 ⊕ Fin 3) :
    TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, PhaseSpace 3)) x
        (momK₂ U V₁ V₂ hV₁ hV₂ hsum x
          ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, PhaseSpace 3)) x).symm
            (Haantjes.phaseSpaceStdBasis 3 a : TangentSpace 𝓘(ℝ, PhaseSpace 3) x.1))) =
      ![0, 2, 2 * V₂ (x.1.1 1) (x.1.2 1) / (V₁ (x.1.1 0) (x.1.2 0) + V₂ (x.1.1 1) (x.1.2 1))]
          (Sum.elim id id a) •
        (Haantjes.phaseSpaceStdBasis 3 a : TangentSpace 𝓘(ℝ, PhaseSpace 3) x.1) := by
  rw [momK₂, diagOpOn_eq_diagBasisOpOn, diagBasisOpOn_apply_basis]
  rcases a with r | r <;> fin_cases r <;> (simp; rfl)

/-- Action of `momK₃` on the Darboux basis matching `K₃ = (V₁ + V₂)⁻¹ diag(0, 0, 1, 0, 0, 1)`. -/
theorem momK₃_apply_basis (U : TopologicalSpace.Opens (PhaseSpace 3)) (V₁ V₂ : ℝ → ℝ → ℝ)
    (hV₁ : ContDiffOn ℝ ∞ (fun x : PhaseSpace 3 ↦ V₁ (x.1 0) (x.2 0)) (U : Set (PhaseSpace 3)))
    (hV₂ : ContDiffOn ℝ ∞ (fun x : PhaseSpace 3 ↦ V₂ (x.1 1) (x.2 1)) (U : Set (PhaseSpace 3)))
    (hsum : ∀ x ∈ (U : Set (PhaseSpace 3)), V₁ (x.1 0) (x.2 0) + V₂ (x.1 1) (x.2 1) ≠ 0)
    (x : U) (a : Fin 3 ⊕ Fin 3) :
    TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, PhaseSpace 3)) x
        (momK₃ U V₁ V₂ hV₁ hV₂ hsum x
          ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, PhaseSpace 3)) x).symm
            (Haantjes.phaseSpaceStdBasis 3 a : TangentSpace 𝓘(ℝ, PhaseSpace 3) x.1))) =
      ![0, 0, 1 / (V₁ (x.1.1 0) (x.1.2 0) + V₂ (x.1.1 1) (x.1.2 1))] (Sum.elim id id a) •
        (Haantjes.phaseSpaceStdBasis 3 a : TangentSpace 𝓘(ℝ, PhaseSpace 3) x.1) := by
  rw [momK₃, diagOpOn_eq_diagBasisOpOn, diagBasisOpOn_apply_basis]
  rcases a with r | r <;> fin_cases r <;> (simp; rfl)

/-- Identity `K₁ + K₂ = 2 • 1` corresponding to `H₂ + H₃ = 2 H₁`. -/
theorem momK₁_add_momK₂ (U : TopologicalSpace.Opens (PhaseSpace 3)) (V₁ V₂ : ℝ → ℝ → ℝ)
    (hV₁ : ContDiffOn ℝ ∞ (fun x : PhaseSpace 3 ↦ V₁ (x.1 0) (x.2 0)) (U : Set (PhaseSpace 3)))
    (hV₂ : ContDiffOn ℝ ∞ (fun x : PhaseSpace 3 ↦ V₂ (x.1 1) (x.2 1)) (U : Set (PhaseSpace 3)))
    (hsum : ∀ x ∈ (U : Set (PhaseSpace 3)), V₁ (x.1 0) (x.2 0) + V₂ (x.1 1) (x.2 1) ≠ 0) :
    momK₁ U V₁ V₂ hV₁ hV₂ hsum + momK₂ U V₁ V₂ hV₁ hV₂ hsum =
      (2 : ℝ) • (1 : Haantjes.OperatorField 𝓘(ℝ, PhaseSpace 3) U) := by
  have hsum' : momK₁ U V₁ V₂ hV₁ hV₂ hsum + momK₂ U V₁ V₂ hV₁ hV₂ hsum =
      diagOpOn U (fun _ : Fin 3 ↦ (2 : ℝ) • (1 : C^∞⟮𝓘(ℝ, PhaseSpace 3), U; ℝ⟯)) := by
    rw [momK₁, momK₂, diagOpOn_def, diagOpOn_def, diagOpOn_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← add_smul]
    congr 1
    fin_cases r
    · ext y; simp
    · ext y; simp
    · ext y
      simp
      have hy := hsum y.1 y.2
      field_simp [hy]
  rw [hsum', diagOpOn_const_smul, diagOpOn_one_eq]

private theorem adjugate_momStackelLiftMatrix (V₁ V₂ : ℝ → ℝ → ℝ) (x : PhaseSpace 3)
    (a r : Fin 3) :
    (momStackelLiftMatrix V₁ V₂ x).adjugate a r =
      (1 / 2) * (momStackelLiftMatrix V₁ V₂ x)⁻¹ a r := by
  have h1 : (momStackelLiftMatrix V₁ V₂ x)⁻¹ a r =
      (momStackelLiftMatrix V₁ V₂ x).det⁻¹ * (momStackelLiftMatrix V₁ V₂ x).adjugate a r := by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [h1, det_momStackelLiftMatrix]
  ring

private theorem hadj0_momStackel {V₁ V₂ : ℝ → ℝ → ℝ}
    (U : TopologicalSpace.Opens (PhaseSpace 3))
    (hsum : ∀ x ∈ (U : Set (PhaseSpace 3)), V₁ (x.1 0) (x.2 0) + V₂ (x.1 1) (x.2 1) ≠ 0)
    (x : PhaseSpace 3) (hx : x ∈ (U : Set (PhaseSpace 3))) (r : Fin 3) :
    (stackelLiftMatrix cartMomBase2D (fun i q p ↦ -(if i = 0 then V₁ q p else V₂ q p))
      (fun _ _ ↦ 1) x).adjugate 0 r ≠ 0 := by
  change (momStackelLiftMatrix V₁ V₂ x).adjugate 0 r ≠ 0
  rw [adjugate_momStackelLiftMatrix, inv_momStackelLiftMatrix_eq_explicit]
  fin_cases r
  · norm_num
  · norm_num
  · exact mul_ne_zero (by norm_num) (hsum x hx)

/-- The operators `{K₁, K₂, K₃}` freely generate `haantjesAlgebraOn U` over `C^∞(U)`. -/
theorem momK_isGeneratedByBasis (U : TopologicalSpace.Opens (PhaseSpace 3))
    (V₁ V₂ : ℝ → ℝ → ℝ)
    (hV₁ : ContDiffOn ℝ ∞ (fun x : PhaseSpace 3 ↦ V₁ (x.1 0) (x.2 0)) (U : Set (PhaseSpace 3)))
    (hV₂ : ContDiffOn ℝ ∞ (fun x : PhaseSpace 3 ↦ V₂ (x.1 1) (x.2 1)) (U : Set (PhaseSpace 3)))
    (hsum : ∀ x ∈ (U : Set (PhaseSpace 3)), V₁ (x.1 0) (x.2 0) + V₂ (x.1 1) (x.2 1) ≠ 0) :
    (haantjesAlgebraOn U).IsGeneratedByBasis
      ![momK₁ U V₁ V₂ hV₁ hV₂ hsum, momK₂ U V₁ V₂ hV₁ hV₂ hsum,
        momK₃ U V₁ V₂ hV₁ hV₂ hsum] := by
  let col : Fin 2 → ℝ → ℝ → ℝ := fun i q p ↦ -(if i = 0 then V₁ q p else V₂ q p)
  let bot : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  have hS_cd : ∀ i j, ContDiffOn ℝ ∞
      (fun x : PhaseSpace 3 ↦ cartMomBase2D (dropLastPhase x) i j) (U : Set (PhaseSpace 3)) :=
    fun _ _ ↦ contDiffOn_const
  have hcol_cd : ∀ i : Fin 2, ContDiffOn ℝ ∞
      (fun x : PhaseSpace 3 ↦ col i (x.1 i.castSucc) (x.2 i.castSucc))
      (U : Set (PhaseSpace 3)) := fun i ↦ by
    fin_cases i
    · simpa [col] using hV₁.neg
    · simpa [col] using hV₂.neg
  have hbot_cd : ContDiffOn ℝ ∞ (fun x : PhaseSpace 3 ↦ bot (lastQ x) (lastP x))
      (U : Set (PhaseSpace 3)) := contDiffOn_const
  have hL := stackelLift_isGeneratedByBasis U cartMomBase2D col bot hS_cd hcol_cd hbot_cd
    (fun _ _ ↦ by simp) (fun _ _ ↦ by norm_num) (hadj0_momStackel U hsum)
  let L := liftHaantjesOp U cartMomBase2D col bot hS_cd hcol_cd hbot_cd (hadj0_momStackel U hsum)
  have hL0 : L 0 = 1 := by
    have h0 : liftEigenvalueMap U cartMomBase2D col bot hS_cd hcol_cd hbot_cd
        (hadj0_momStackel U hsum) 0 = fun _ ↦ 1 := by
      funext r; ext x
      rw [liftEigenvalueMap_apply, liftEigenvalue_def,
        div_self (hadj0_momStackel U hsum x.1 x.2 r)]
      rfl
    change liftHaantjesOp U cartMomBase2D col bot hS_cd hcol_cd hbot_cd
        (hadj0_momStackel U hsum) 0 = 1
    rw [liftHaantjesOp_def, h0, diagOpOn_one_eq]
  have hL1 : L 1 = momK₂ U V₁ V₂ hV₁ hV₂ hsum := by
    change liftHaantjesOp U cartMomBase2D col bot hS_cd hcol_cd hbot_cd
        (hadj0_momStackel U hsum) 1 = _
    rw [liftHaantjesOp_def, momK₂]
    congr 1; funext r; ext x
    rw [liftEigenvalueMap_apply, liftEigenvalue_def]
    change (momStackelLiftMatrix V₁ V₂ x.1).adjugate 1 r /
        (momStackelLiftMatrix V₁ V₂ x.1).adjugate 0 r = _
    rw [adjugate_momStackelLiftMatrix, adjugate_momStackelLiftMatrix,
      inv_momStackelLiftMatrix_eq_explicit]
    fin_cases r
    · simp
    · simp
    · have hy := hsum x.1 x.2
      simp
      field_simp [hy]
  have hL2 : L 2 = momK₃ U V₁ V₂ hV₁ hV₂ hsum := by
    change liftHaantjesOp U cartMomBase2D col bot hS_cd hcol_cd hbot_cd
        (hadj0_momStackel U hsum) 2 = _
    rw [liftHaantjesOp_def, momK₃]
    congr 1; funext r; ext x
    rw [liftEigenvalueMap_apply, liftEigenvalue_def]
    change (momStackelLiftMatrix V₁ V₂ x.1).adjugate 2 r /
        (momStackelLiftMatrix V₁ V₂ x.1).adjugate 0 r = _
    rw [adjugate_momStackelLiftMatrix, adjugate_momStackelLiftMatrix,
      inv_momStackelLiftMatrix_eq_explicit]
    fin_cases r
    · simp
    · simp
    · have hy := hsum x.1 x.2
      simp
      field_simp [hy]
  have hK1_eq : momK₁ U V₁ V₂ hV₁ hV₂ hsum = (2 : ℝ) • L 0 - L 1 := by
    have h := momK₁_add_momK₂ U V₁ V₂ hV₁ hV₂ hsum
    rw [← hL0, ← hL1] at h
    exact eq_sub_of_add_eq h
  rw [Haantjes.HaantjesAlgebra.isGeneratedByBasis_iff] at hL ⊢
  rcases hL with ⟨hLindep, hLspan⟩
  refine ⟨?_, le_antisymm (Submodule.span_le.mpr ?_) ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : ((2 : ℝ) • c 0) • L 0 + (c 1 - c 0) • L 1 + c 2 • L 2 = 0 := by
      have hc0 : c 0 • momK₁ U V₁ V₂ hV₁ hV₂ hsum + c 1 • momK₂ U V₁ V₂ hV₁ hV₂ hsum +
          c 2 • momK₃ U V₁ V₂ hV₁ hV₂ hsum = 0 := by
        simpa [Fin.sum_univ_three] using hc
      rw [hK1_eq, ← hL1, ← hL2, two_smul, smul_sub, smul_add] at hc0
      rw [two_smul, add_smul, sub_smul]
      abel_nf at hc0 ⊢
      exact hc0
    have hd : ∀ i : Fin 3, ![(2 : ℝ) • c 0, c 1 - c 0, c 2] i = 0 :=
      (Fintype.linearIndependent_iff.mp hLindep) _ (by simpa [Fin.sum_univ_three] using hc')
    intro i
    have h0 := hd 0
    have h1 := hd 1
    have h2 := hd 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
    have hc0 : c 0 = 0 := by
      ext y
      have hy := congrArg (fun f : C^∞⟮𝓘(ℝ, PhaseSpace 3), U; ℝ⟯ ↦ f y) h0
      rw [two_smul] at hy
      change c 0 y + c 0 y = 0 at hy
      change c 0 y = 0
      linarith
    have hc1 : c 1 = 0 := by rwa [hc0, sub_zero] at h1
    fin_cases i
    · exact hc0
    · exact hc1
    · exact h2
  · rintro _ ⟨a, rfl⟩
    fin_cases a
    · exact (Haantjes.HaantjesAlgebra.mem_toSubmodule _ _).mpr
        ((mem_haantjesAlgebraOn U _).mpr ⟨_, rfl⟩)
    · exact (Haantjes.HaantjesAlgebra.mem_toSubmodule _ _).mpr
        ((mem_haantjesAlgebraOn U _).mpr ⟨_, rfl⟩)
    · exact (Haantjes.HaantjesAlgebra.mem_toSubmodule _ _).mpr
        ((mem_haantjesAlgebraOn U _).mpr ⟨_, rfl⟩)
  · rw [← hLspan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · change L 0 ∈ _
      have h0eq : L 0 = ((1 / 2 : ℝ) • (1 : C^∞⟮𝓘(ℝ, PhaseSpace 3), U; ℝ⟯)) •
          (momK₁ U V₁ V₂ hV₁ hV₂ hsum + momK₂ U V₁ V₂ hV₁ hV₂ hsum) := by
        rw [momK₁_add_momK₂, hL0]
        ext y v
        simp [Haantjes.OperatorField.one_apply]
      rw [h0eq]
      exact Submodule.smul_mem _ _ (Submodule.add_mem _
        (Submodule.subset_span ⟨0, rfl⟩) (Submodule.subset_span ⟨1, rfl⟩))
    · change L 1 ∈ _; rw [hL1]; exact Submodule.subset_span ⟨1, rfl⟩
    · change L 2 ∈ _; rw [hL2]; exact Submodule.subset_span ⟨2, rfl⟩

/-- Smoothness of `H₁ = momStackelLiftHamiltonians V₁ V₂ · 0` on `U`. -/
theorem contDiffOn_momH₁ (U : TopologicalSpace.Opens (PhaseSpace 3)) (V₁ V₂ : ℝ → ℝ → ℝ)
    (hV₁ : ContDiffOn ℝ ∞ (fun x : PhaseSpace 3 ↦ V₁ (x.1 0) (x.2 0)) (U : Set (PhaseSpace 3)))
    (hV₂ : ContDiffOn ℝ ∞ (fun x : PhaseSpace 3 ↦ V₂ (x.1 1) (x.2 1)) (U : Set (PhaseSpace 3))) :
    ContDiffOn ℝ ∞ (fun x ↦ momStackelLiftHamiltonians V₁ V₂ x 0) (U : Set (PhaseSpace 3)) := by
  have hEq : (fun x ↦ momStackelLiftHamiltonians V₁ V₂ x 0) =
      fun x ↦ (1 / 2) * (2 * momStackelVec x 0 + 2 * momStackelVec x 1 +
        (V₁ (x.1 0) (x.2 0) + V₂ (x.1 1) (x.2 1)) * (2 * momStackelVec x 2)) := by
    ext x
    rw [momStackelLiftHamiltonians_zero]
    simp [momStackelVec]
    ring
  rw [hEq]
  exact contDiffOn_const.mul
    (((contDiffOn_const.mul (contDiff_momStackelVec 0).contDiffOn).add
      (contDiffOn_const.mul (contDiff_momStackelVec 1).contDiffOn)).add
      ((hV₁.add hV₂).mul (contDiffOn_const.mul (contDiff_momStackelVec 2).contDiffOn)))

/-- Smoothness of `H₃ = momStackelLiftHamiltonians V₁ V₂ · 1` on `U`. -/
theorem contDiffOn_momH₃ (U : TopologicalSpace.Opens (PhaseSpace 3)) (V₁ V₂ : ℝ → ℝ → ℝ)
    (hV₂ : ContDiffOn ℝ ∞ (fun x : PhaseSpace 3 ↦ V₂ (x.1 1) (x.2 1)) (U : Set (PhaseSpace 3))) :
    ContDiffOn ℝ ∞ (fun x ↦ momStackelLiftHamiltonians V₁ V₂ x 1) (U : Set (PhaseSpace 3)) := by
  have hEq : (fun x ↦ momStackelLiftHamiltonians V₁ V₂ x 1) =
      fun x ↦ 2 * momStackelVec x 1 + V₂ (x.1 1) (x.2 1) * (2 * momStackelVec x 2) := by
    ext x
    rw [momStackelLiftHamiltonians_one]
    simp [momStackelVec]
    ring
  rw [hEq]
  exact (contDiffOn_const.mul (contDiff_momStackelVec 1).contDiffOn).add
    (hV₂.mul (contDiffOn_const.mul (contDiff_momStackelVec 2).contDiffOn))

/-- Smoothness of `H₂ = momStackelH₂ V₁ V₂` on `U`. -/
theorem contDiffOn_momH₂ (U : TopologicalSpace.Opens (PhaseSpace 3)) (V₁ V₂ : ℝ → ℝ → ℝ)
    (hV₁ : ContDiffOn ℝ ∞ (fun x : PhaseSpace 3 ↦ V₁ (x.1 0) (x.2 0)) (U : Set (PhaseSpace 3))) :
    ContDiffOn ℝ ∞ (momStackelH₂ V₁ V₂) (U : Set (PhaseSpace 3)) := by
  have hEq : momStackelH₂ V₁ V₂ =
      fun x ↦ 2 * momStackelVec x 0 + V₁ (x.1 0) (x.2 0) * (2 * momStackelVec x 2) := by
    ext x
    rw [momStackelH₂_eq]
    simp [momStackelVec]
    ring
  rw [hEq]
  exact (contDiffOn_const.mul (contDiff_momStackelVec 0).contDiffOn).add
    (hV₁.mul (contDiffOn_const.mul (contDiff_momStackelVec 2).contDiffOn))

/-- Smoothness of `H₄ = momStackelLiftHamiltonians V₁ V₂ · 2` on `U`. -/
theorem contDiffOn_momH₄ (U : TopologicalSpace.Opens (PhaseSpace 3)) (V₁ V₂ : ℝ → ℝ → ℝ) :
    ContDiffOn ℝ ∞ (fun x ↦ momStackelLiftHamiltonians V₁ V₂ x 2) (U : Set (PhaseSpace 3)) := by
  have hEq : (fun x ↦ momStackelLiftHamiltonians V₁ V₂ x 2) = fun x ↦ momStackelVec x 2 := by
    ext x
    rw [momStackelLiftHamiltonians_two]
    simp [momStackelVec]
    ring
  rw [hEq]
  exact (contDiff_momStackelVec 2).contDiffOn

private theorem differentiableAt_of_contDiffOn3 {U : TopologicalSpace.Opens (PhaseSpace 3)}
    {g : PhaseSpace 3 → ℝ} (hg : ContDiffOn ℝ ∞ g (U : Set (PhaseSpace 3)))
    {x : PhaseSpace 3} (hx : x ∈ U) : DifferentiableAt ℝ g x :=
  (hg.differentiableOn (by simp) x hx).differentiableAt (U.isOpen.mem_nhds hx)

/-- Transposed Haantjes actions on `dH₁`: `K₁^T dH₁ = dH₂`, `K₂^T dH₁ = dH₃`, and
`K₃^T dH₁ = dH₄` (Section 4.2). -/
theorem momK_transposeOneForm_dH₁
    (U : TopologicalSpace.Opens (PhaseSpace 3)) (V₁ V₂ : ℝ → ℝ → ℝ)
    (hV₁ : ContDiffOn ℝ ∞ (fun x : PhaseSpace 3 ↦ V₁ (x.1 0) (x.2 0)) (U : Set (PhaseSpace 3)))
    (hV₂ : ContDiffOn ℝ ∞ (fun x : PhaseSpace 3 ↦ V₂ (x.1 1) (x.2 1)) (U : Set (PhaseSpace 3)))
    (hsum : ∀ x ∈ (U : Set (PhaseSpace 3)), V₁ (x.1 0) (x.2 0) + V₂ (x.1 1) (x.2 1) ≠ 0) :
    let H₁ := restrictSmoothOn U (fun x ↦ momStackelLiftHamiltonians V₁ V₂ x 0)
      (contDiffOn_momH₁ U V₁ V₂ hV₁ hV₂)
    let H₂ := restrictSmoothOn U (momStackelH₂ V₁ V₂) (contDiffOn_momH₂ U V₁ V₂ hV₁)
    let H₃ := restrictSmoothOn U (fun x ↦ momStackelLiftHamiltonians V₁ V₂ x 1)
      (contDiffOn_momH₃ U V₁ V₂ hV₂)
    let H₄ := restrictSmoothOn U (fun x ↦ momStackelLiftHamiltonians V₁ V₂ x 2)
      (contDiffOn_momH₄ U V₁ V₂)
    (momK₁ U V₁ V₂ hV₁ hV₂ hsum).transposeOneForm
        (TauCeti.mextDerivₗ 𝓘(ℝ, PhaseSpace 3) 0 (TauCeti.SmoothForm.ofFunction H₁)) =
      TauCeti.mextDerivₗ 𝓘(ℝ, PhaseSpace 3) 0 (TauCeti.SmoothForm.ofFunction H₂) ∧
    (momK₂ U V₁ V₂ hV₁ hV₂ hsum).transposeOneForm
        (TauCeti.mextDerivₗ 𝓘(ℝ, PhaseSpace 3) 0 (TauCeti.SmoothForm.ofFunction H₁)) =
      TauCeti.mextDerivₗ 𝓘(ℝ, PhaseSpace 3) 0 (TauCeti.SmoothForm.ofFunction H₃) ∧
    (momK₃ U V₁ V₂ hV₁ hV₂ hsum).transposeOneForm
        (TauCeti.mextDerivₗ 𝓘(ℝ, PhaseSpace 3) 0 (TauCeti.SmoothForm.ofFunction H₁)) =
      TauCeti.mextDerivₗ 𝓘(ℝ, PhaseSpace 3) 0 (TauCeti.SmoothForm.ofFunction H₄) := by
  intro H₁ H₂ H₃ H₄
  let col : Fin 2 → ℝ → ℝ → ℝ := fun i q p ↦ -(if i = 0 then V₁ q p else V₂ q p)
  let bot : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  have hcol_diff : ∀ (x : U) (i : Fin 2), DifferentiableAt ℝ
      (fun y : PhaseSpace 3 ↦ col i (y.1 i.castSucc) (y.2 i.castSucc)) x.1 := fun x i ↦ by
    fin_cases i
    · simpa [col] using (differentiableAt_of_contDiffOn3 hV₁ x.2).neg
    · simpa [col] using (differentiableAt_of_contDiffOn3 hV₂ x.2).neg
  have hf_diff (x : U) (i : Fin 3) : DifferentiableAt ℝ (fun y ↦ momStackelVec y i) x.1 :=
    (contDiff_momStackelVec i).differentiable (by simp) x.1
  have hμ₁ (x : U) (r : Fin 3) :
      liftEigenvalue cartMomBase2D col bot x.1 1 r =
        ![0, 2, 2 * V₂ (x.1.1 1) (x.1.2 1) / (V₁ (x.1.1 0) (x.1.2 0) +
          V₂ (x.1.1 1) (x.1.2 1))] r := by
    rw [liftEigenvalue_def]
    change (momStackelLiftMatrix V₁ V₂ x.1).adjugate 1 r /
        (momStackelLiftMatrix V₁ V₂ x.1).adjugate 0 r = _
    rw [adjugate_momStackelLiftMatrix, adjugate_momStackelLiftMatrix,
      inv_momStackelLiftMatrix_eq_explicit]
    fin_cases r
    · simp
    · simp
    · have hy := hsum x.1 x.2
      simp
      field_simp [hy]
  have hμ₂ (x : U) (r : Fin 3) :
      liftEigenvalue cartMomBase2D col bot x.1 2 r =
        ![0, 0, 1 / (V₁ (x.1.1 0) (x.1.2 0) + V₂ (x.1.1 1) (x.1.2 1))] r := by
    rw [liftEigenvalue_def]
    change (momStackelLiftMatrix V₁ V₂ x.1).adjugate 2 r /
        (momStackelLiftMatrix V₁ V₂ x.1).adjugate 0 r = _
    rw [adjugate_momStackelLiftMatrix, adjugate_momStackelLiftMatrix,
      inv_momStackelLiftMatrix_eq_explicit]
    fin_cases r
    · simp
    · simp
    · have hy := hsum x.1 x.2
      simp
      field_simp [hy]
  have hq3 (x : U) (r : Fin 3) :
      pderivQ r (fun y ↦ momStackelLiftHamiltonians V₁ V₂ y 1) x.1 =
        ![0, 2, 2 * V₂ (x.1.1 1) (x.1.2 1) / (V₁ (x.1.1 0) (x.1.2 0) + V₂ (x.1.1 1) (x.1.2 1))] r *
          pderivQ r (fun y ↦ momStackelLiftHamiltonians V₁ V₂ y 0) x.1 := by
    rw [← hμ₁ x r]
    exact pderivQ_stackelLiftHamiltonians_eq_liftEigenvalue
      isConfigRowSeparated_cartMomBase2D.isRowSeparated isSeparatedVec_momStackelVec
      (fun _ _ ↦ differentiableAt_const _) (hcol_diff x) (differentiableAt_const _)
      (hf_diff x) (by simp) (by norm_num) (hadj0_momStackel U hsum x.1 x.2 r) 1
  have hp3 (x : U) (r : Fin 3) :
      pderivP r (fun y ↦ momStackelLiftHamiltonians V₁ V₂ y 1) x.1 =
        ![0, 2, 2 * V₂ (x.1.1 1) (x.1.2 1) / (V₁ (x.1.1 0) (x.1.2 0) + V₂ (x.1.1 1) (x.1.2 1))] r *
          pderivP r (fun y ↦ momStackelLiftHamiltonians V₁ V₂ y 0) x.1 := by
    rw [← hμ₁ x r]
    exact pderivP_stackelLiftHamiltonians_eq_liftEigenvalue
      isConfigRowSeparated_cartMomBase2D.isRowSeparated isSeparatedVec_momStackelVec
      (fun _ _ ↦ differentiableAt_const _) (hcol_diff x) (differentiableAt_const _)
      (hf_diff x) (by simp) (by norm_num) (hadj0_momStackel U hsum x.1 x.2 r) 1
  have hq4 (x : U) (r : Fin 3) :
      pderivQ r (fun y ↦ momStackelLiftHamiltonians V₁ V₂ y 2) x.1 =
        ![0, 0, 1 / (V₁ (x.1.1 0) (x.1.2 0) + V₂ (x.1.1 1) (x.1.2 1))] r *
          pderivQ r (fun y ↦ momStackelLiftHamiltonians V₁ V₂ y 0) x.1 := by
    rw [← hμ₂ x r]
    exact pderivQ_stackelLiftHamiltonians_eq_liftEigenvalue
      isConfigRowSeparated_cartMomBase2D.isRowSeparated isSeparatedVec_momStackelVec
      (fun _ _ ↦ differentiableAt_const _) (hcol_diff x) (differentiableAt_const _)
      (hf_diff x) (by simp) (by norm_num) (hadj0_momStackel U hsum x.1 x.2 r) 2
  have hp4 (x : U) (r : Fin 3) :
      pderivP r (fun y ↦ momStackelLiftHamiltonians V₁ V₂ y 2) x.1 =
        ![0, 0, 1 / (V₁ (x.1.1 0) (x.1.2 0) + V₂ (x.1.1 1) (x.1.2 1))] r *
          pderivP r (fun y ↦ momStackelLiftHamiltonians V₁ V₂ y 0) x.1 := by
    rw [← hμ₂ x r]
    exact pderivP_stackelLiftHamiltonians_eq_liftEigenvalue
      isConfigRowSeparated_cartMomBase2D.isRowSeparated isSeparatedVec_momStackelVec
      (fun _ _ ↦ differentiableAt_const _) (hcol_diff x) (differentiableAt_const _)
      (hf_diff x) (by simp) (by norm_num) (hadj0_momStackel U hsum x.1 x.2 r) 2
  have hq2 (x : U) (r : Fin 3) :
      pderivQ r (momStackelH₂ V₁ V₂) x.1 =
        ![2, 0, 2 * V₁ (x.1.1 0) (x.1.2 0) / (V₁ (x.1.1 0) (x.1.2 0) + V₂ (x.1.1 1) (x.1.2 1))] r *
          pderivQ r (fun y ↦ momStackelLiftHamiltonians V₁ V₂ y 0) x.1 := by
    have hd0 := differentiableAt_of_contDiffOn3 (contDiffOn_momH₁ U V₁ V₂ hV₁ hV₂) x.2
    have hd1 := differentiableAt_of_contDiffOn3 (contDiffOn_momH₃ U V₁ V₂ hV₂) x.2
    have hlin : fderiv ℝ (momStackelH₂ V₁ V₂) x.1 =
        (2 : ℝ) • fderiv ℝ (fun y ↦ momStackelLiftHamiltonians V₁ V₂ y 0) x.1 -
          fderiv ℝ (fun y ↦ momStackelLiftHamiltonians V₁ V₂ y 1) x.1 :=
      ((hd0.hasFDerivAt.const_mul 2).sub hd1.hasFDerivAt).fderiv
    rw [pderivQ_def, hlin, sub_apply, smul_apply, smul_eq_mul, ← pderivQ_def, ← pderivQ_def,
      hq3 x r, ← sub_mul]
    refine congrArg (· * pderivQ r (fun y ↦ momStackelLiftHamiltonians V₁ V₂ y 0) x.1) ?_
    have hy := hsum x.1 x.2
    fin_cases r
    · simp
    · simp
    · change 2 - 2 * V₂ (x.1.1 1) (x.1.2 1) / (V₁ (x.1.1 0) (x.1.2 0) + V₂ (x.1.1 1) (x.1.2 1)) =
        2 * V₁ (x.1.1 0) (x.1.2 0) / (V₁ (x.1.1 0) (x.1.2 0) + V₂ (x.1.1 1) (x.1.2 1))
      field_simp [hy]
      ring
  have hp2 (x : U) (r : Fin 3) :
      pderivP r (momStackelH₂ V₁ V₂) x.1 =
        ![2, 0, 2 * V₁ (x.1.1 0) (x.1.2 0) / (V₁ (x.1.1 0) (x.1.2 0) + V₂ (x.1.1 1) (x.1.2 1))] r *
          pderivP r (fun y ↦ momStackelLiftHamiltonians V₁ V₂ y 0) x.1 := by
    have hd0 := differentiableAt_of_contDiffOn3 (contDiffOn_momH₁ U V₁ V₂ hV₁ hV₂) x.2
    have hd1 := differentiableAt_of_contDiffOn3 (contDiffOn_momH₃ U V₁ V₂ hV₂) x.2
    have hlin : fderiv ℝ (momStackelH₂ V₁ V₂) x.1 =
        (2 : ℝ) • fderiv ℝ (fun y ↦ momStackelLiftHamiltonians V₁ V₂ y 0) x.1 -
          fderiv ℝ (fun y ↦ momStackelLiftHamiltonians V₁ V₂ y 1) x.1 :=
      ((hd0.hasFDerivAt.const_mul 2).sub hd1.hasFDerivAt).fderiv
    rw [pderivP_def, hlin, sub_apply, smul_apply, smul_eq_mul, ← pderivP_def, ← pderivP_def,
      hp3 x r, ← sub_mul]
    refine congrArg (· * pderivP r (fun y ↦ momStackelLiftHamiltonians V₁ V₂ y 0) x.1) ?_
    have hy := hsum x.1 x.2
    fin_cases r
    · simp
    · simp
    · change 2 - 2 * V₂ (x.1.1 1) (x.1.2 1) / (V₁ (x.1.1 0) (x.1.2 0) + V₂ (x.1.1 1) (x.1.2 1)) =
        2 * V₁ (x.1.1 0) (x.1.2 0) / (V₁ (x.1.1 0) (x.1.2 0) + V₂ (x.1.1 1) (x.1.2 1))
      field_simp [hy]
      ring
  refine ⟨?_, ?_, ?_⟩
  · refine transposeOneForm_diagOpOn_ofFunction U _ H₂ H₁ _ _
      (fun _ ↦ restrictSmoothOn_apply _ _ _ _) (fun _ ↦ restrictSmoothOn_apply _ _ _ _)
      (fun x ↦ differentiableAt_of_contDiffOn3 (contDiffOn_momH₂ U V₁ V₂ hV₁) x.2)
      (fun x ↦ differentiableAt_of_contDiffOn3 (contDiffOn_momH₁ U V₁ V₂ hV₁ hV₂) x.2)
      (fun x r ↦ by have hr := hq2 x r; fin_cases r <;> simpa [restrictSmoothOn_apply] using hr)
      (fun x r ↦ by have hr := hp2 x r; fin_cases r <;> simpa [restrictSmoothOn_apply] using hr)
  · refine transposeOneForm_diagOpOn_ofFunction U _ H₃ H₁ _ _
      (fun _ ↦ restrictSmoothOn_apply _ _ _ _) (fun _ ↦ restrictSmoothOn_apply _ _ _ _)
      (fun x ↦ differentiableAt_of_contDiffOn3 (contDiffOn_momH₃ U V₁ V₂ hV₂) x.2)
      (fun x ↦ differentiableAt_of_contDiffOn3 (contDiffOn_momH₁ U V₁ V₂ hV₁ hV₂) x.2)
      (fun x r ↦ by have hr := hq3 x r; fin_cases r <;> simpa [restrictSmoothOn_apply] using hr)
      (fun x r ↦ by have hr := hp3 x r; fin_cases r <;> simpa [restrictSmoothOn_apply] using hr)
  · refine transposeOneForm_diagOpOn_ofFunction U _ H₄ H₁ _ _
      (fun _ ↦ restrictSmoothOn_apply _ _ _ _) (fun _ ↦ restrictSmoothOn_apply _ _ _ _)
      (fun x ↦ differentiableAt_of_contDiffOn3 (contDiffOn_momH₄ U V₁ V₂) x.2)
      (fun x ↦ differentiableAt_of_contDiffOn3 (contDiffOn_momH₁ U V₁ V₂ hV₁ hV₂) x.2)
      (fun x r ↦ by have hr := hq4 x r; fin_cases r <;> simpa [restrictSmoothOn_apply] using hr)
      (fun x r ↦ by have hr := hp4 x r; fin_cases r <;> simpa [restrictSmoothOn_apply] using hr)

/-- Symplectic-Haantjes structure and Haantjes chain generation for `𝒜₂ = {H₁, H₃, H₄}`
(Section 4.2). -/
theorem momStackel_generatesHaantjesChain
    (U : TopologicalSpace.Opens (PhaseSpace 3)) (V₁ V₂ : ℝ → ℝ → ℝ)
    (hV₁ : ContDiffOn ℝ ∞ (fun x : PhaseSpace 3 ↦ V₁ (x.1 0) (x.2 0)) (U : Set (PhaseSpace 3)))
    (hV₂ : ContDiffOn ℝ ∞ (fun x : PhaseSpace 3 ↦ V₂ (x.1 1) (x.2 1)) (U : Set (PhaseSpace 3)))
    (hsum : ∀ x ∈ (U : Set (PhaseSpace 3)), V₁ (x.1 0) (x.2 0) + V₂ (x.1 1) (x.2 1) ≠ 0)
    (hp0 : ∀ x ∈ (U : Set (PhaseSpace 3)), ∀ r : Fin 3,
      pderivP r (fun y ↦ momStackelLiftHamiltonians V₁ V₂ y 0) x ≠ 0) :
    let H₁ := restrictSmoothOn U (fun x ↦ momStackelLiftHamiltonians V₁ V₂ x 0)
      (contDiffOn_momH₁ U V₁ V₂ hV₁ hV₂)
    Haantjes.IsSymplecticHaantjes (paperOmegaOn U) (haantjesAlgebraOn U) ∧
      Haantjes.GeneratesHaantjesChain (haantjesAlgebraOn U) 3 H₁ := by
  intro H₁
  let col : Fin 2 → ℝ → ℝ → ℝ := fun i q p ↦ -(if i = 0 then V₁ q p else V₂ q p)
  let bot : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  have hS_cd : ∀ i j, ContDiffOn ℝ ∞
      (fun x : PhaseSpace 3 ↦ cartMomBase2D (dropLastPhase x) i j) (U : Set (PhaseSpace 3)) :=
    fun _ _ ↦ contDiffOn_const
  have hcol_cd : ∀ i : Fin 2, ContDiffOn ℝ ∞
      (fun x : PhaseSpace 3 ↦ col i (x.1 i.castSucc) (x.2 i.castSucc))
      (U : Set (PhaseSpace 3)) := fun i ↦ by
    fin_cases i
    · simpa [col] using hV₁.neg
    · simpa [col] using hV₂.neg
  have hbot_cd : ContDiffOn ℝ ∞ (fun x : PhaseSpace 3 ↦ bot (lastQ x) (lastP x))
      (U : Set (PhaseSpace 3)) := contDiffOn_const
  have hmain := stackelLift_isSymplecticHaantjes_and_generatesHaantjesChain U cartMomBase2D col bot
    momStackelVec isConfigRowSeparated_cartMomBase2D.isRowSeparated isSeparatedVec_momStackelVec
    hS_cd hcol_cd hbot_cd (fun i ↦ (contDiff_momStackelVec i).contDiffOn)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by norm_num) (hadj0_momStackel U hsum) hp0
  rcases hmain with ⟨hSH, _, _, _, hGen⟩
  refine ⟨hSH, ?_⟩
  convert hGen using 2
  ext x
  simp [H₁, momStackelLiftHamiltonians, col, bot]

/-- Explicit non-projectability witness (`L877--880`): when `V₁(x¹, p₁) = p₁` and
`V₂(x², p₂) = 1` on `U = {x | x.2 0 + 1 ≠ 0}`, all three Haantjes operators `K₁`, `K₂`, and
`K₃` fail `IsFiberProjectable`. -/
theorem exists_nonProjectable_momK :
    ∃ (U : TopologicalSpace.Opens (PhaseSpace 3)) (V₁ V₂ : ℝ → ℝ → ℝ)
      (hV₁ : ContDiffOn ℝ ∞ (fun x : PhaseSpace 3 ↦ V₁ (x.1 0) (x.2 0)) (U : Set (PhaseSpace 3)))
      (hV₂ : ContDiffOn ℝ ∞ (fun x : PhaseSpace 3 ↦ V₂ (x.1 1) (x.2 1)) (U : Set (PhaseSpace 3)))
      (hsum : ∀ x ∈ (U : Set (PhaseSpace 3)), V₁ (x.1 0) (x.2 0) + V₂ (x.1 1) (x.2 1) ≠ 0),
      ¬ IsFiberProjectable (momK₁ U V₁ V₂ hV₁ hV₂ hsum) ∧
      ¬ IsFiberProjectable (momK₂ U V₁ V₂ hV₁ hV₂ hsum) ∧
      ¬ IsFiberProjectable (momK₃ U V₁ V₂ hV₁ hV₂ hsum) := by
  let U : TopologicalSpace.Opens (PhaseSpace 3) :=
    ⟨{ x : PhaseSpace 3 | x.2 0 + 1 ≠ 0 },
      isOpen_ne.preimage (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp
        continuous_snd).add continuous_const)⟩
  let V₁ : ℝ → ℝ → ℝ := fun _ p ↦ p
  let V₂ : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  have hV₁ : ContDiffOn ℝ ∞ (fun x : PhaseSpace 3 ↦ V₁ (x.1 0) (x.2 0)) (U : Set (PhaseSpace 3)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp contDiff_snd).contDiffOn
  have hV₂ : ContDiffOn ℝ ∞ (fun x : PhaseSpace 3 ↦ V₂ (x.1 1) (x.2 1)) (U : Set (PhaseSpace 3)) :=
    contDiffOn_const
  have hsum : ∀ x ∈ (U : Set (PhaseSpace 3)), V₁ (x.1 0) (x.2 0) + V₂ (x.1 1) (x.2 1) ≠ 0 :=
    fun _ hx ↦ hx
  let x₁ : U := ⟨(0, EuclideanSpace.single 0 (1 : ℝ)), by
    change (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 + 1 ≠ 0
    simp⟩
  let x₂ : U := ⟨(0, EuclideanSpace.single 0 (2 : ℝ)), by
    change (EuclideanSpace.single (0 : Fin 3) (2 : ℝ)) 0 + 1 ≠ 0
    simp; norm_num⟩
  have hnp₁ : ¬ IsFiberProjectable (momK₁ U V₁ V₂ hV₁ hV₂ hsum) := by
    rw [momK₁, isFiberProjectable_diagOpOn_iff]
    intro h
    have hmu := h x₁ x₂ rfl 2
    suffices (2 * (1 : ℝ) / (1 + 1)) ≠ (2 * 2 / (2 + 1)) from
      this (by simpa [x₁, x₂, V₁, V₂, restrictSmoothOn_apply] using hmu)
    norm_num
  have hnp₂ : ¬ IsFiberProjectable (momK₂ U V₁ V₂ hV₁ hV₂ hsum) := by
    rw [momK₂, isFiberProjectable_diagOpOn_iff]
    intro h
    have hmu := h x₁ x₂ rfl 2
    suffices (2 * (1 : ℝ) / (1 + 1)) ≠ (2 * 1 / (2 + 1)) from
      this (by simpa [x₁, x₂, V₁, V₂, restrictSmoothOn_apply] using hmu)
    norm_num
  have hnp₃ : ¬ IsFiberProjectable (momK₃ U V₁ V₂ hV₁ hV₂ hsum) := by
    rw [momK₃, isFiberProjectable_diagOpOn_iff]
    intro h
    have hmu := h x₁ x₂ rfl 2
    simp [x₁, x₂, V₁, V₂, restrictSmoothOn_apply] at hmu
  exact ⟨U, V₁, V₂, hV₁, hV₂, hsum, hnp₁, hnp₂, hnp₃⟩

/-! ### 3. Configuration-only specialization (`Remark`,
  Section 4.2) and Taub–NUT conformal factor -/

/-- Inverse metrics `(g₁^{kk}, g₂^{kk}, g₄^{kk})` for the configuration-only case
`V₁ = V₁(x¹), V₂ = V₂(x²)` (`Remark`, Section 4.2). -/
def configOnlyMetric1 (V₁ V₂ : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, 1, 0; 0, 0, V₁ (q 0) + V₂ (q 1)]

/-- Second inverse metric `g₂^{kk}(q) = diag(2, 0, 2 V₁(x¹))`. -/
def configOnlyMetric2 (V₁ : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2, 0, 0; 0, 0, 0; 0, 0, 2 * V₁ (q 0)]

/-- Third inverse metric `g₄^{kk}(q) = diag(0, 0, 1)`. -/
def configOnlyMetric4 (_q : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 0; 0, 0, 0; 0, 0, 1]

/-- Configuration-only Remark (Section 4.2): when `V₁(x¹)` and `V₂(x²)` are independent of momenta,
`K₁, K₂, K₃` are all fiber-projectable and `{H₁, H₂, H₄}` equals the geodesic quadratic forms of
`configOnlyMetric1`, `configOnlyMetric2`, `configOnlyMetric4`. -/
theorem configOnly_momK_isFiberProjectable (U : TopologicalSpace.Opens (PhaseSpace 3))
    (V₁ V₂ : ℝ → ℝ)
    (hV₁ : ContDiffOn ℝ ∞ (fun x : PhaseSpace 3 ↦ V₁ (x.1 0)) (U : Set (PhaseSpace 3)))
    (hV₂ : ContDiffOn ℝ ∞ (fun x : PhaseSpace 3 ↦ V₂ (x.1 1)) (U : Set (PhaseSpace 3)))
    (hsum : ∀ x ∈ (U : Set (PhaseSpace 3)), V₁ (x.1 0) + V₂ (x.1 1) ≠ 0) :
    IsFiberProjectable (momK₁ U (fun q _ ↦ V₁ q) (fun q _ ↦ V₂ q) hV₁ hV₂ hsum) ∧
      IsFiberProjectable (momK₂ U (fun q _ ↦ V₁ q) (fun q _ ↦ V₂ q) hV₁ hV₂ hsum) ∧
      IsFiberProjectable (momK₃ U (fun q _ ↦ V₁ q) (fun q _ ↦ V₂ q) hV₁ hV₂ hsum) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [momK₁, isFiberProjectable_diagOpOn_iff]
    intro x₁ x₂ hq r; fin_cases r <;> simp [hq]
  · rw [momK₂, isFiberProjectable_diagOpOn_iff]
    intro x₁ x₂ hq r; fin_cases r <;> simp [hq]
  · rw [momK₃, isFiberProjectable_diagOpOn_iff]
    intro x₁ x₂ hq r; fin_cases r <;> simp [hq]

/-- Geodesic quadratic form identities for `𝒜₁ = {H₁, H₂, H₄}` in the configuration-only
specialization (`L884--886`). -/
theorem configOnly_momH_eq_geodesicQuad (V₁ V₂ : ℝ → ℝ) (x : PhaseSpace 3) :
    momStackelLiftHamiltonians (fun q _ ↦ V₁ q) (fun q _ ↦ V₂ q) x 0 =
        (1 / 2) * ∑ i : Fin 3, ∑ j : Fin 3, configOnlyMetric1 V₁ V₂ x.1 i j * x.2 i * x.2 j ∧
      momStackelH₂ (fun q _ ↦ V₁ q) (fun q _ ↦ V₂ q) x =
        (1 / 2) * ∑ i : Fin 3, ∑ j : Fin 3, configOnlyMetric2 V₁ x.1 i j * x.2 i * x.2 j ∧
      momStackelLiftHamiltonians (fun q _ ↦ V₁ q) (fun q _ ↦ V₂ q) x 2 =
        (1 / 2) * ∑ i : Fin 3, ∑ j : Fin 3, configOnlyMetric4 x.1 i j * x.2 i * x.2 j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [momStackelLiftHamiltonians_zero]
    simp [configOnlyMetric1, Fin.sum_univ_three]; ring
  · rw [momStackelH₂_eq]
    simp [configOnlyMetric2, Fin.sum_univ_three]; ring
  · rw [momStackelLiftHamiltonians_two]
    simp [configOnlyMetric4, Fin.sum_univ_three]; ring

/-- Standard 2D parabolic-cylindrical Stäckel matrix `[[ξ², -1], [η², 1]]` with determinant
`ξ² + η²` (`Remark \ref{rmk:conformal}`, Section 3.6). -/
def parabolicBase2D (x : PhaseSpace 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(x.1 0) ^ 2, -1; (x.1 1) ^ 2, 1]

/-- Determinant of `parabolicBase2D` equals `ξ² + η²`. -/
@[simp] theorem det_parabolicBase2D (x : PhaseSpace 2) :
    (parabolicBase2D x).det = (x.1 0) ^ 2 + (x.1 1) ^ 2 := by
  rw [parabolicBase2D, Matrix.det_fin_two_of]; ring

/-- Inverse of `parabolicBase2D`. -/
theorem inv_parabolicBase2D (x : PhaseSpace 2) (hdet : (x.1 0) ^ 2 + (x.1 1) ^ 2 ≠ 0) :
    (parabolicBase2D x)⁻¹ =
      !![((x.1 0) ^ 2 + (x.1 1) ^ 2)⁻¹, ((x.1 0) ^ 2 + (x.1 1) ^ 2)⁻¹;
         -(x.1 1) ^ 2 * ((x.1 0) ^ 2 + (x.1 1) ^ 2)⁻¹,
         (x.1 0) ^ 2 * ((x.1 0) ^ 2 + (x.1 1) ^ 2)⁻¹] := by
  refine Matrix.inv_eq_right_inv ?_
  rw [parabolicBase2D]
  ext i j
  fin_cases i <;> fin_cases j
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    change (x.1 0) ^ 2 * ((x.1 0) ^ 2 + (x.1 1) ^ 2)⁻¹ +
      (-1 : ℝ) * (-(x.1 1) ^ 2 * ((x.1 0) ^ 2 + (x.1 1) ^ 2)⁻¹) = 1
    field_simp [hdet]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    change (x.1 1) ^ 2 * ((x.1 0) ^ 2 + (x.1 1) ^ 2)⁻¹ +
      (1 : ℝ) * ((x.1 0) ^ 2 * ((x.1 0) ^ 2 + (x.1 1) ^ 2)⁻¹) = 1
    field_simp [hdet]
    ring

/-- Conformal factor `Ω = 1 - λ V₁` for the parabolic-cylindrical lift with `C = (-λ, 0)`
(`Remark \ref{rmk:conformal}`, Section 3.6). -/
def taubNutConformalFactor (W₁ W₂ : ℝ → ℝ) (lam : ℝ) (x : PhaseSpace 3) : ℝ :=
  conformalFactor parabolicBase2D (fun i q ↦ ![W₁ q, W₂ q] i)
    (fun _ ↦ (-lam) • Pi.single 0 1) x

/-- Explicit parabolic-cylindrical conformal factor `Ω = 1 - λ (W₁(ξ) + W₂(η)) / (ξ² + η²)`. -/
theorem taubNutConformalFactor_eq (W₁ W₂ : ℝ → ℝ) (lam : ℝ) (x : PhaseSpace 3)
    (hdet : (x.1 0) ^ 2 + (x.1 1) ^ 2 ≠ 0) :
    taubNutConformalFactor W₁ W₂ lam x =
      1 - lam * (W₁ (x.1 0) + W₂ (x.1 1)) / ((x.1 0) ^ 2 + (x.1 1) ^ 2) := by
  rw [taubNutConformalFactor, conformalFactor_of_single, quadStackelPotential_apply,
    Fin.sum_univ_two, quadStackelMetric_apply, quadStackelMetric_apply]
  have hinv := inv_parabolicBase2D (dropLastPhase x) (by
    simpa [dropLastPhase_fst_apply] using hdet)
  rw [show (parabolicBase2D (dropLastPhase x))⁻¹ 0 0 = ((x.1 0) ^ 2 + (x.1 1) ^ 2)⁻¹ from by
      simpa [dropLastPhase_fst_apply] using congrFun (congrFun hinv 0) 0,
    show (parabolicBase2D (dropLastPhase x))⁻¹ 0 1 = ((x.1 0) ^ 2 + (x.1 1) ^ 2)⁻¹ from by
      simpa [dropLastPhase_fst_apply] using congrFun (congrFun hinv 0) 1]
  simp [dropLastPhase_fst_apply]
  field_simp [hdet]
  ring

/-- Coulomb-type specialization (`W₁(ξ) = 1`, `W₂(η) = 1`, `r = (ξ² + η²) / 2`) yielding the
Taub–NUT conformal factor `Ω = 1 - λ / r` (`L778`). -/
theorem taubNutConformalFactor_coulomb (lam : ℝ) (x : PhaseSpace 3)
    (hdet : (x.1 0) ^ 2 + (x.1 1) ^ 2 ≠ 0) :
    let r := ((x.1 0) ^ 2 + (x.1 1) ^ 2) / 2
    taubNutConformalFactor (fun _ ↦ 1) (fun _ ↦ 1) lam x = 1 - lam / r := by
  intro r
  rw [taubNutConformalFactor_eq _ _ lam x hdet]
  have hr : r ≠ 0 := by dsimp only [r]; exact div_ne_zero hdet (by norm_num)
  dsimp only [r]
  field_simp [hdet]
  ring

end MomStackelExample

end Papers.arxiv_2509_19950
