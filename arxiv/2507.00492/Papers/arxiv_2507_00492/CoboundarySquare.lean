module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Li, Yanyong Hong, "Infinite-dimensional
   pre-Lie bialgebras via affinization of pre-Novikov bialgebras", arXiv:2507.00492,
   https://arxiv.org/abs/2507.00492. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00492.AffineYangBaxter
import Mathlib.Tactic.Abel

/-!
# Concrete S-Equation Witnesses and the Commutative Coboundary Square

Example 4.5 and Proposition 4.7 from Section 4 of `arXiv:2507.00492v1` (*Infinite-dimensional
pre-Lie bialgebras via affinization of pre-Novikov bialgebras* by Yue Li and Yanyong Hong), proved
under standard Lean axioms:

- **Example 4.5**:
  - Infinite-dimensional Laurent witness `fourDimLaurentR k`,
    `isSymmCompletedTensor_fourDimLaurentR`, `isCompletedSEquationSolution_fourDimLaurentR`,
    `isCompletedPreLieBialgebra_fourDimLaurent`.
  - Eight-dimensional finite-dimensional witness `eightDimS k` on
    `InducedPreLieRightNovikov k (FourDimPreNovikov k) (TwoDimQuadRightNovikov k)`,
    `finrank_fourDim_twoDimQuad_eq_eight`, `eightDimS_eq_induced`, `isSymmTensor_eightDimS`,
    `isPreLieSEquationSolution_eightDimS`, `isPreLieBialgebra_eightDimS`, `eightDimS_ne_zero`,
    `preLieCoboundary_eightDimS_e₄_x`.
- **Proposition 4.7**:
  - `completedPreLieCoboundary_inducedCasimirTensor_eq` and `prop_4_7_commutative_square`:
    commutativity of the square relating symmetric p-NYBE solutions, coboundary pre-Novikov
    bialgebras, symmetric completed `S`-equation solutions, and completed pre-Lie bialgebras.
-/

@[expose] public section
namespace Papers.arxiv_2507_00492

open TensorProduct PreNovikovRing PreNovikovAlgebra
open scoped TensorProduct DirectSum LaurentPolynomial

/-! ### 1. Example 4.5 (Infinite-Dimensional Laurent and 8D Finite-Dimensional Witnesses) -/

section Example45
variable (k : Type*) [Field k]

/-- Infinite-dimensional symmetric completed solution of the `S`-equation on
`InducedPreLieRightNovikov k (FourDimPreNovikov k) (LaurentRightNovikov k)` (Example 4.5). -/
noncomputable def fourDimLaurentR :
    CompletedTensor k
      (inducedPreLieGrading k (FourDimPreNovikov k) (laurentRightNovikovGrading k))
      (inducedPreLieGrading k (FourDimPreNovikov k) (laurentRightNovikovGrading k)) :=
  laurentInducedCasimir (fourDimR k)

theorem isSymmCompletedTensor_fourDimLaurentR :
    IsSymmCompletedTensor (fourDimLaurentR k) :=
  (isSymmCompletedTensor_laurentInducedCasimir_iff (fourDimR k)).mpr (isSymmTensor_fourDimR k)

theorem isCompletedSEquationSolution_fourDimLaurentR :
    IsCompletedSEquationSolution
      (inducedPreLieGrading k (FourDimPreNovikov k) (laurentRightNovikovGrading k))
      (fourDimLaurentR k) :=
  ((isCompletedSEquationSolution_laurentInducedCasimir_iff (fourDimR k)).mpr
    ⟨isSymmTensor_fourDimR k, isPreNovikovYBESolution_fourDimR k⟩).2

theorem isCompletedPreLieBialgebra_fourDimLaurent :
    IsCompletedPreLieBialgebra
      (inducedPreLieGrading k (FourDimPreNovikov k) (laurentRightNovikovGrading k))
      (completedPreLieCoboundary
        (inducedPreLieGrading k (FourDimPreNovikov k) (laurentRightNovikovGrading k))
        (isCompletedSEquationSolution_fourDimLaurentR k).1) :=
  isCompletedPreLieBialgebra_completedPreLieCoboundary _
    (isSymmCompletedTensor_fourDimLaurentR k) (isCompletedSEquationSolution_fourDimLaurentR k)

/-- `InducedPreLieRightNovikov k (FourDimPreNovikov k) (TwoDimQuadRightNovikov k)` is
8-dimensional (`4 × 2 = 8`) (Example 4.5). -/
theorem finrank_fourDim_twoDimQuad_eq_eight :
    Module.finrank k
      (InducedPreLieRightNovikov k (FourDimPreNovikov k) (TwoDimQuadRightNovikov k)) = 8 := by
  have heq : Module.finrank k
      (InducedPreLieRightNovikov k (FourDimPreNovikov k) (TwoDimQuadRightNovikov k)) =
      Module.finrank k (FourDimPreNovikov k ⊗[k] TwoDimQuadRightNovikov k) :=
    (LinearMap.toBilinAlg (inducedPreLieMulRightNovikov k (FourDimPreNovikov k)
      (TwoDimQuadRightNovikov k))).symm.finrank_eq
  rw [heq, Module.finrank_tensorProduct, FourDimPreNovikov.finrank_eq_four,
    TwoDimQuadRightNovikov.finrank_eq_two]

/-- Explicit 8-dimensional symmetric solution of the ordinary `S`-equation (Example 4.5):
`\tilde{r}_L = (e₂ ⊗ x) ⊗ (e₃ ⊗ y) + (e₃ ⊗ x) ⊗ (e₂ ⊗ y) +
 (e₂ ⊗ y) ⊗ (e₃ ⊗ x) + (e₃ ⊗ y) ⊗ (e₂ ⊗ x)`. -/
def eightDimS :
    InducedPreLieRightNovikov k (FourDimPreNovikov k) (TwoDimQuadRightNovikov k) ⊗[k]
      InducedPreLieRightNovikov k (FourDimPreNovikov k) (TwoDimQuadRightNovikov k) :=
  let ι := LinearMap.toBilinAlg
    (inducedPreLieMulRightNovikov k (FourDimPreNovikov k) (TwoDimQuadRightNovikov k))
  let e₂ := FourDimPreNovikov.e₂ k; let e₃ := FourDimPreNovikov.e₃ k
  let x := TwoDimQuadRightNovikov.xBasis k; let y := TwoDimQuadRightNovikov.yBasis k
  ι (e₂ ⊗ₜ[k] x) ⊗ₜ[k] ι (e₃ ⊗ₜ[k] y) + ι (e₃ ⊗ₜ[k] x) ⊗ₜ[k] ι (e₂ ⊗ₜ[k] y) +
    ι (e₂ ⊗ₜ[k] y) ⊗ₜ[k] ι (e₃ ⊗ₜ[k] x) + ι (e₃ ⊗ₜ[k] y) ⊗ₜ[k] ι (e₂ ⊗ₜ[k] x)

/-- Under the trivial `ℤ`-grading on `B`, the induced pre-Lie grading on
`InducedPreLieRightNovikov k A B` coincides with the trivial `ℤ`-grading. -/
theorem inducedPreLieGrading_trivial_eq {A B : Type*}
    [PreNovikovRing A] [PreNovikovAlgebra k A] [RightNovikovRing B] [RightNovikovAlgebra k B] :
    inducedPreLieGrading k A (trivialGrading k B) =
      trivialGrading k (InducedPreLieRightNovikov k A B) := by
  ext i w; by_cases hi : i = 0
  · subst hi; simp only [trivialGrading_zero, Submodule.mem_top, iff_true,
      mem_inducedPreLieGrading_iff]
    induction w.val using TensorProduct.inductionOn with
    | tmul a x => exact tmul_mem_tensorGrading A (trivialGrading k B) a Submodule.mem_top
    | add _ _ ih₁ ih₂ => exact Submodule.add_mem _ ih₁ ih₂
  · simp only [trivialGrading_of_ne k _ hi, Submodule.mem_bot, mem_inducedPreLieGrading_iff]
    refine ⟨fun ht ↦ ?_, fun hw ↦ by
      rw [hw]; exact (tensorGrading A (trivialGrading k B) i).zero_mem⟩
    obtain ⟨u, hu⟩ := (tensorGradingPieceEquiv A (trivialGrading k B) i).surjective ⟨w.val, ht⟩
    have hu0 : u = 0 := by
      clear hu
      have := subsingleton_trivialGrading_of_ne (R := k) (B := B) hi
      induction u using TensorProduct.inductionOn with
      | tmul a x => rw [Subsingleton.elim x 0, tmul_zero]
      | add _ _ ih₁ ih₂ => rw [ih₁, ih₂, add_zero]
    exact LinearMap.BilinAlg.ext (congrArg Subtype.val (hu.symm.trans (by rw [hu0, map_zero])))

/-- `eightDimS k` agrees with the transported induced Casimir tensor `inducedCasimirTensor` of
`fourDimR k` and `TwoDimQuadRightNovikov k` (Example 4.5). -/
theorem eightDimS_eq_induced :
    let L := InducedPreLieRightNovikov k (FourDimPreNovikov k) (TwoDimQuadRightNovikov k)
    let hℒ := inducedPreLieGrading_trivial_eq (k := k) (A := FourDimPreNovikov k)
      (B := TwoDimQuadRightNovikov k)
    let ePiece (i : ℤ) := LinearEquiv.ofEq _ _ (congrFun hℒ i)
    (completedTensorTrivialEquiv k L).symm (eightDimS k) =
      completedTensorCongr ePiece
        (inducedCasimirTensor (fourDimR k)
          ((isQuadraticGradedRightNovikov_trivialGrading_iff (twoDimQuadBilinForm k)).mpr
            (isQuadraticRightNovikov_twoDimQuadBilinForm k))) := by
  intro L hℒ ePiece
  ext p q
  obtain rfl | hp := eq_or_ne p 0; swap
  · have := subsingleton_trivialGrading_of_ne (R := k) (B := L) hp; exact Subsingleton.elim _ _
  obtain rfl | hq := eq_or_ne q 0; swap
  · have := subsingleton_trivialGrading_of_ne (R := k) (B := L) hq; exact Subsingleton.elim _ _
  rw [inducedCasimirTensor_def, inducedTensorCasimir_def, canonicalCasimir_twoDimQuad,
    completedTensorCongr_apply, completedTensorCongr_apply, bullet2_apply,
    completedTensorTrivialEquiv_symm_apply, completedTensorTrivialEquiv_symm_apply, fourDimR_def]
  dsimp only [eightDimS]
  simp only [add_tmul, tmul_add, map_add, TensorProduct.congr_tmul, bullet2PieceEquiv_tmul]
  abel

/-- `eightDimS k` is symmetric (`IsSymmTensor (eightDimS k)`). -/
theorem isSymmTensor_eightDimS : IsSymmTensor (eightDimS k) := by
  rw [isSymmTensor_iff]
  dsimp only [eightDimS]
  simp only [map_add, TensorProduct.comm_tmul]; abel

/-- `eightDimS k` is an ordinary solution of the pre-Lie `S`-equation on the 8-dimensional induced
pre-Lie algebra `InducedPreLieRightNovikov k (FourDimPreNovikov k) (TwoDimQuadRightNovikov k)`
(Example 4.5). -/
theorem isPreLieSEquationSolution_eightDimS : IsPreLieSEquationSolution (eightDimS k) := by
  let L := InducedPreLieRightNovikov k (FourDimPreNovikov k) (TwoDimQuadRightNovikov k)
  let hℒ := inducedPreLieGrading_trivial_eq (k := k) (A := FourDimPreNovikov k)
    (B := TwoDimQuadRightNovikov k)
  let ePiece (i : ℤ) := LinearEquiv.ofEq _ _ (congrFun hℒ i)
  have hB := (isQuadraticGradedRightNovikov_trivialGrading_iff (twoDimQuadBilinForm k)).mpr
    (isQuadraticRightNovikov_twoDimQuadBilinForm k)
  have hsol := isCompletedSEquationSolution_inducedCasimirTensor
    (isSymmTensor_fourDimR k) (isPreNovikovYBESolution_fourDimR k) hB
  have htrans : IsCompletedSEquationSolution (trivialGrading k L)
      (completedTensorCongr ePiece (inducedCasimirTensor (fourDimR k) hB)) :=
    (isCompletedSEquationSolution_transport_iff (LinearEquiv.refl k L) ePiece
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (inducedCasimirTensor (fourDimR k) hB)).mpr hsol
  rw [← eightDimS_eq_induced k] at htrans
  exact (isCompletedSEquationSolution_trivialGrading_iff (eightDimS k)).mp htrans

/-- `preLieCoboundary (eightDimS k)` equips the 8-dimensional pre-Lie algebra
`InducedPreLieRightNovikov k (FourDimPreNovikov k) (TwoDimQuadRightNovikov k)` with an ordinary
pre-Lie bialgebra structure (Example 4.5 + Proposition 4.6). -/
theorem isPreLieBialgebra_eightDimS : IsPreLieBialgebra (preLieCoboundary (eightDimS k)) :=
  isPreLieBialgebra_preLieCoboundary (isSymmTensor_eightDimS k)
    (isPreLieSEquationSolution_eightDimS k)

/-- Non-degeneracy witness: `eightDimS k ≠ 0` over any field `k`. -/
theorem eightDimS_ne_zero : eightDimS k ≠ 0 := by
  let L := InducedPreLieRightNovikov k (FourDimPreNovikov k) (TwoDimQuadRightNovikov k)
  let ι := LinearMap.toBilinAlg
    (inducedPreLieMulRightNovikov k (FourDimPreNovikov k) (TwoDimQuadRightNovikov k))
  let f₁ : FourDimPreNovikov k →ₗ[k] k :=
    { toFun := fun u ↦ u.c₂, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let f₂ : FourDimPreNovikov k →ₗ[k] k :=
    { toFun := fun u ↦ u.c₃, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let g₁ : TwoDimQuadRightNovikov k →ₗ[k] k :=
    { toFun := fun u ↦ u.xCoord, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let g₂ : TwoDimQuadRightNovikov k →ₗ[k] k :=
    { toFun := fun u ↦ u.yCoord, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let φ₁ : L →ₗ[k] k := (TensorProduct.lid k k).toLinearMap ∘ₗ TensorProduct.map f₁ g₁ ∘ₗ
    ι.symm.toLinearMap
  let φ₂ : L →ₗ[k] k := (TensorProduct.lid k k).toLinearMap ∘ₗ TensorProduct.map f₂ g₂ ∘ₗ
    ι.symm.toLinearMap
  let ψ : L ⊗[k] L →ₗ[k] k := (TensorProduct.lid k k).toLinearMap ∘ₗ TensorProduct.map φ₁ φ₂
  intro h0
  have hval : ψ (eightDimS k) = 1 := by
    dsimp only [eightDimS, ψ, φ₁, φ₂, f₁, f₂, g₁, g₂]
    simp [ι]
  rw [h0, map_zero] at hval
  exact zero_ne_one hval

/-- Explicit nontrivial coboundary value on `e₄ ⊗ x`:
`δ(e₄ ⊗ x) = (-2) • ((e₃ ⊗ x) ⊗ (e₃ ⊗ x))` (Example 4.5 + Proposition 4.7). -/
theorem preLieCoboundary_eightDimS_e₄_x :
    let ι := LinearMap.toBilinAlg
      (inducedPreLieMulRightNovikov k (FourDimPreNovikov k) (TwoDimQuadRightNovikov k))
    preLieCoboundary (eightDimS k) (ι (FourDimPreNovikov.e₄ k ⊗ₜ[k]
        TwoDimQuadRightNovikov.xBasis k)) =
      (-2 : k) • (ι (FourDimPreNovikov.e₃ k ⊗ₜ[k] TwoDimQuadRightNovikov.xBasis k) ⊗ₜ[k]
        ι (FourDimPreNovikov.e₃ k ⊗ₜ[k] TwoDimQuadRightNovikov.xBasis k)) := by
  intro ι
  have hmul (a₁ a₂ : FourDimPreNovikov k) (b₁ b₂ : TwoDimQuadRightNovikov k) :
      (LinearMap.toBilinAlg
        (inducedPreLieMulRightNovikov k (FourDimPreNovikov k) (TwoDimQuadRightNovikov k)))
          (a₁ ⊗ₜ[k] b₁) *
        (LinearMap.toBilinAlg
          (inducedPreLieMulRightNovikov k (FourDimPreNovikov k) (TwoDimQuadRightNovikov k)))
            (a₂ ⊗ₜ[k] b₂) =
        ι (succ a₁ a₂ ⊗ₜ[k] (b₁ * b₂) - prec a₂ a₁ ⊗ₜ[k] (b₂ * b₁)) :=
    congrArg ι (inducedPreLieMulRightNovikov_tmul a₁ a₂ b₁ b₂)
  have hR2y :
      ((-2 : k) • FourDimPreNovikov.e₃ k) ⊗ₜ[k] TwoDimQuadRightNovikov.xBasis k -
        FourDimPreNovikov.e₃ k ⊗ₜ[k] ((-2 : k) • TwoDimQuadRightNovikov.xBasis k) = 0 := by
    rw [smul_tmul, sub_self]
  rw [preLieCoboundary_apply]
  dsimp only [eightDimS]
  simp only [map_add, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearMap.mulLeft_apply,
    LinearMap.sub_apply, LinearMap.mulRight_apply]
  dsimp only [ι]
  simp only [hmul, FourDimPreNovikov.succ_e₄_y, FourDimPreNovikov.succ_e₂_e₄,
    FourDimPreNovikov.succ_e₃_y, FourDimPreNovikov.prec_e₂_e₄, FourDimPreNovikov.prec_e₃_e₄,
    FourDimPreNovikov.prec_e₄_e₂, FourDimPreNovikov.prec_e₄_e₃,
    TwoDimQuadRightNovikov.xBasis_mul_xBasis, TwoDimQuadRightNovikov.xBasis_mul_yBasis,
    TwoDimQuadRightNovikov.yBasis_mul_xBasis, zero_tmul, tmul_zero, zero_sub, sub_zero,
    sub_self, hR2y, map_zero, map_neg, neg_tmul, zero_add, add_zero]
  rw [neg_smul, two_smul, neg_add, ← neg_tmul]
  exact congrArg₂ (· + ·) rfl (by rw [neg_tmul, ← tmul_neg])
end Example45

/-! ### 2. Commutative Coboundary Square (Proposition 4.7) -/

section Prop47
variable {k A B : Type*} [Field k]
variable [PreNovikovRing A] [PreNovikovAlgebra k A] [RightNovikovRing B] [RightNovikovAlgebra k B]
variable {ℬ : ℤ → Submodule k B} [DirectSum.Decomposition ℬ] [∀ i, FiniteDimensional k (ℬ i)]
variable {form : LinearMap.BilinForm k B}

private theorem mulLeft_inducedPreLie_tmul (a : A) (b : B) :
    inducedPreLieMulRightNovikov k A B (a ⊗ₜ[k] b) =
      TensorProduct.map (lSucc k A a) (LinearMap.mulLeft k b) -
        TensorProduct.map (rPrec k A a) (LinearMap.mulRight k b) := by
  refine TensorProduct.ext' fun a' b' ↦ ?_
  simp [inducedPreLieMulRightNovikov_tmul]

private theorem ad_inducedPreLie_tmul (a : A) (b : B) :
    inducedPreLieMulRightNovikov k A B (a ⊗ₜ[k] b) -
        (inducedPreLieMulRightNovikov k A B).flip (a ⊗ₜ[k] b) =
      TensorProduct.map (lCirc k A a) (LinearMap.mulLeft k b) -
        TensorProduct.map (rCirc k A a) (LinearMap.mulRight k b) := by
  refine TensorProduct.ext' fun a' b' ↦ ?_
  simp only [LinearMap.sub_apply, LinearMap.flip_apply, inducedPreLieMulRightNovikov_tmul,
    TensorProduct.map_tmul, lCirc_apply, rCirc_apply, circ_def, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, add_tmul]
  abel

omit [∀ i, FiniteDimensional k (ℬ i)] in
private theorem completedMapLeft_sub_tensor (f g : A ⊗[k] B →ₗ[k] A ⊗[k] B)
    (t : CompletedTensor k (tensorGrading A ℬ) (tensorGrading A ℬ)) (ht : IsRowColFinite t) :
    completedMapLeft (tensorGrading A ℬ) (tensorGrading A ℬ) (tensorGrading A ℬ) (f - g) t =
      completedMapLeft (tensorGrading A ℬ) (tensorGrading A ℬ) (tensorGrading A ℬ) f t -
        completedMapLeft (tensorGrading A ℬ) (tensorGrading A ℬ) (tensorGrading A ℬ) g t := by
  ext p q; simp only [completedMapLeft_apply, Pi.sub_apply]
  have hsub (i : ℤ) :
      ((gradedProj (tensorGrading A ℬ) p ∘ₗ (f - g) ∘ₗ
          (tensorGrading A ℬ i).subtype).rTensor (tensorGrading A ℬ q)) (t i q) =
        ((gradedProj (tensorGrading A ℬ) p ∘ₗ f ∘ₗ
            (tensorGrading A ℬ i).subtype).rTensor (tensorGrading A ℬ q)) (t i q) -
          ((gradedProj (tensorGrading A ℬ) p ∘ₗ g ∘ₗ
              (tensorGrading A ℬ i).subtype).rTensor (tensorGrading A ℬ q)) (t i q) := by
    have hcomp : gradedProj (tensorGrading A ℬ) p ∘ₗ (f - g) ∘ₗ (tensorGrading A ℬ i).subtype =
        gradedProj (tensorGrading A ℬ) p ∘ₗ f ∘ₗ (tensorGrading A ℬ i).subtype -
          gradedProj (tensorGrading A ℬ) p ∘ₗ g ∘ₗ (tensorGrading A ℬ i).subtype := by
      ext u; simp
    rw [hcomp, LinearMap.rTensor_sub, LinearMap.sub_apply]
  simp_rw [hsub]
  exact finsum_sub_distrib ((ht.1 q).subset fun _ hi h0 ↦ hi (by simp [h0]))
    ((ht.1 q).subset fun _ hi h0 ↦ hi (by simp [h0]))

omit [∀ i, FiniteDimensional k (ℬ i)] in
private theorem completedMapRight_sub_tensor (f g : A ⊗[k] B →ₗ[k] A ⊗[k] B)
    (t : CompletedTensor k (tensorGrading A ℬ) (tensorGrading A ℬ)) (ht : IsRowColFinite t) :
    completedMapRight (tensorGrading A ℬ) (tensorGrading A ℬ) (tensorGrading A ℬ) (f - g) t =
      completedMapRight (tensorGrading A ℬ) (tensorGrading A ℬ) (tensorGrading A ℬ) f t -
        completedMapRight (tensorGrading A ℬ) (tensorGrading A ℬ) (tensorGrading A ℬ) g t := by
  apply (completedFlip k (tensorGrading A ℬ) (tensorGrading A ℬ)).injective
  rw [completedFlip_completedMapRight, map_sub, completedFlip_completedMapRight,
    completedFlip_completedMapRight]
  exact completedMapLeft_sub_tensor f g _ ht.completedFlip

omit [∀ i, FiniteDimensional k (ℬ i)] in
private theorem completedMapLeft_congr_induced (f : A ⊗[k] B →ₗ[k] A ⊗[k] B)
    (t : CompletedTensor k (tensorGrading A ℬ) (tensorGrading A ℬ)) :
    let ι := LinearMap.toBilinAlg (inducedPreLieMulRightNovikov k A B)
    completedMapLeft (inducedPreLieGrading k A ℬ) (inducedPreLieGrading k A ℬ)
        (inducedPreLieGrading k A ℬ) (ι.toLinearMap ∘ₗ f ∘ₗ ι.symm.toLinearMap)
        (completedTensorCongr (inducedPreLiePieceEquiv k A ℬ) t) =
      completedTensorCongr (inducedPreLiePieceEquiv k A ℬ)
        (completedMapLeft (tensorGrading A ℬ) (tensorGrading A ℬ) (tensorGrading A ℬ) f t) := by
  intro ι
  ext p q
  rw [completedTensorCongr_apply, completedMapLeft_apply, completedMapLeft_apply,
    AddEquivClass.map_finsum]
  refine finsum_congr fun i ↦ ?_
  rw [completedTensorCongr_apply]
  induction t i q using TensorProduct.inductionOn with
  | tmul u v =>
    simp only [TensorProduct.congr_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply,
      LinearEquiv.coe_coe, Submodule.coe_subtype]
    have hproj (w : A ⊗[k] B) :
        gradedProj (inducedPreLieGrading k A ℬ) p (ι w) =
          inducedPreLiePieceEquiv k A ℬ p (gradedProj (tensorGrading A ℬ) p w) := by
      apply Subtype.ext
      change (gradedProj (inducedPreLieGrading k A ℬ) p (ι w)).val =
        ι (gradedProj (tensorGrading A ℬ) p w).val
      induction w using DirectSum.Decomposition.inductionOn (tensorGrading A ℬ) with
      | zero => simp
      | @homogeneous r z =>
        have hz : ι z.val ∈ inducedPreLieGrading k A ℬ r :=
          (mem_inducedPreLieGrading_iff ℬ r (ι z.val)).mpr z.2
        by_cases hr : r = p
        · subst hr
          rw [gradedProj_of_mem_same _ hz, gradedProj_coe]
        · rw [gradedProj_of_mem_ne _ hz hr, gradedProj_coe_of_ne _ z hr,
            Submodule.coe_zero, Submodule.coe_zero, map_zero]
      | add _ _ ih₁ ih₂ => simp only [map_add, Submodule.coe_add, ih₁, ih₂]
    exact congrArg (· ⊗ₜ[k] inducedPreLiePieceEquiv k A ℬ q v) (hproj (f u.val))
  | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]

omit [∀ i, FiniteDimensional k (ℬ i)] in
private theorem completedMapRight_congr_induced (g : A ⊗[k] B →ₗ[k] A ⊗[k] B)
    (t : CompletedTensor k (tensorGrading A ℬ) (tensorGrading A ℬ)) :
    let ι := LinearMap.toBilinAlg (inducedPreLieMulRightNovikov k A B)
    completedMapRight (inducedPreLieGrading k A ℬ) (inducedPreLieGrading k A ℬ)
        (inducedPreLieGrading k A ℬ) (ι.toLinearMap ∘ₗ g ∘ₗ ι.symm.toLinearMap)
        (completedTensorCongr (inducedPreLiePieceEquiv k A ℬ) t) =
      completedTensorCongr (inducedPreLiePieceEquiv k A ℬ)
        (completedMapRight (tensorGrading A ℬ) (tensorGrading A ℬ) (tensorGrading A ℬ) g t) := by
  intro ι
  apply (completedFlip k (inducedPreLieGrading k A ℬ) (inducedPreLieGrading k A ℬ)).injective
  have hfl (s : CompletedTensor k (tensorGrading A ℬ) (tensorGrading A ℬ)) :
      completedFlip k (inducedPreLieGrading k A ℬ) (inducedPreLieGrading k A ℬ)
        (completedTensorCongr (inducedPreLiePieceEquiv k A ℬ) s) =
      completedTensorCongr (inducedPreLiePieceEquiv k A ℬ)
        (completedFlip k (tensorGrading A ℬ) (tensorGrading A ℬ) s) := by
    ext i j; simp only [completedFlip_apply, completedTensorCongr_apply]
    induction s j i using TensorProduct.inductionOn <;> simp_all
  rw [completedFlip_completedMapRight, hfl, completedMapLeft_congr_induced, hfl,
    completedFlip_completedMapRight]

/-- **Proposition 4.7 (coproduct equality)**: for any symmetric `r ∈ A ⊗ A` and piece-finite
quadratic `ℤ`-graded right Novikov algebra `(B, ℬ, form)`, the coboundary coproduct defined from
`r_L = inducedCasimirTensor r hB` coincides with the induced completed
pre-Lie coproduct from `(coboundaryAlpha r, coboundaryBeta r)` and
`dualCompletedCoproduct ℬ form hB`. -/
theorem completedPreLieCoboundary_inducedCasimirTensor_eq {r : A ⊗[k] A} (hr : IsSymmTensor r)
    (hB : IsQuadraticGradedRightNovikov ℬ form) :
    completedPreLieCoboundary (inducedPreLieGrading k A ℬ)
        (isRowColFinite_inducedCasimirTensor r hB) =
      inducedPreLieCompletedCoproduct k A (coboundaryAlpha r) (coboundaryBeta r)
        (dualCompletedCoproduct ℬ form hB) := by
  let ι := LinearMap.toBilinAlg (inducedPreLieMulRightNovikov k A B)
  refine LinearMap.ext fun w ↦ ?_
  obtain ⟨u, rfl⟩ := ι.surjective w
  induction u using TensorProduct.inductionOn with
  | tmul a b =>
    have hML : LinearMap.mulLeft k (ι (a ⊗ₜ[k] b)) =
        ι.toLinearMap ∘ₗ inducedPreLieMulRightNovikov k A B (a ⊗ₜ[k] b) ∘ₗ ι.symm.toLinearMap :=
      LinearMap.ext fun z ↦ by obtain ⟨v, rfl⟩ := ι.surjective z; rfl
    have hAd : LinearMap.mulLeft k (ι (a ⊗ₜ[k] b)) - LinearMap.mulRight k (ι (a ⊗ₜ[k] b)) =
        ι.toLinearMap ∘ₗ
          (inducedPreLieMulRightNovikov k A B (a ⊗ₜ[k] b) -
            (inducedPreLieMulRightNovikov k A B).flip (a ⊗ₜ[k] b)) ∘ₗ
          ι.symm.toLinearMap :=
      LinearMap.ext fun z ↦ by
        obtain ⟨v, rfl⟩ := ι.surjective z
        change ι (inducedPreLieMulRightNovikov k A B (a ⊗ₜ[k] b) v) -
            ι (inducedPreLieMulRightNovikov k A B v (a ⊗ₜ[k] b)) = _
        simp [map_sub]
    rw [completedPreLieCoboundary_apply, inducedCasimirTensor_def, hAd, hML,
      completedMapLeft_congr_induced, completedMapRight_congr_induced, ← map_add]
    change completedTensorCongr (inducedPreLiePieceEquiv k A ℬ) _ =
      completedTensorCongr (inducedPreLiePieceEquiv k A ℬ)
        (inducedCompletedCoproduct (coboundaryAlpha r) (coboundaryBeta r)
          (dualCompletedCoproduct ℬ form hB) (dualCompletedCoproduct ℬ form hB) (a ⊗ₜ[k] b))
    congr 1
    let Ω := canonicalCasimir ℬ form hB
    let hΩ : IsRowColFinite Ω := isRowColFinite_canonicalCasimir (hB := hB)
    let hrT : IsRowColFinite (inducedTensorCasimir r hB) := isRowColFinite_inducedTensorCasimir r hB
    rw [ad_inducedPreLie_tmul, mulLeft_inducedPreLie_tmul,
      completedMapLeft_sub_tensor _ _ _ hrT, completedMapRight_sub_tensor _ _ _ hrT,
      inducedTensorCasimir_def, completedMapLeft_map_bullet2 _ _ r hΩ,
      completedMapLeft_map_bullet2 _ _ r hΩ, completedMapRight_map_bullet2 _ _ r hΩ,
      completedMapRight_map_bullet2 _ _ r hΩ,
      completedMapLeft_mulLeft_canonicalCasimir, completedMapLeft_mulRight_canonicalCasimir,
      completedMapRight_mulLeft_canonicalCasimir, completedMapRight_mulRight_canonicalCasimir,
      inducedCompletedCoproduct_tmul]
    have hcommAlpha : TensorProduct.comm k A A (coboundaryAlpha r a) =
        (lSucc k A a + rPrec k A a).rTensor A r + (lCirc k A a).lTensor A r := by
      have hcomm : (TensorProduct.comm k A A).toLinearMap ∘ₗ
          ((lCirc k A a).rTensor A + (lSucc k A a + rPrec k A a).lTensor A) =
          ((lSucc k A a + rPrec k A a).rTensor A + (lCirc k A a).lTensor A) ∘ₗ
            (TensorProduct.comm k A A).toLinearMap :=
        TensorProduct.ext' fun x y ↦ by
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.add_apply,
            LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.comm_tmul, map_add,
            add_comm]
      have hr' : TensorProduct.comm k A A r = r := (isSymmTensor_iff r).mp hr
      rw [coboundaryAlpha_apply]
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.add_apply, hr'] using
        DFunLike.congr_fun hcomm r
    rw [coboundaryBeta_apply, hcommAlpha]
    simp only [map_neg, map_add, LinearMap.add_apply, LinearMap.neg_apply,
      LinearMap.rTensor_add, LinearMap.lTensor_add]
    abel
  | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]

/-- Commutative square relating symmetric solutions of the p-NYBE, pre-Novikov bialgebras,
symmetric solutions of the completed `S`-equation, and completed pre-Lie bialgebras
on `InducedPreLieRightNovikov k A B`. -/
theorem prop_4_7_commutative_square [SetLike.GradedMul ℬ] {r : A ⊗[k] A}
    (hr : IsSymmTensor r) (hybe : IsPreNovikovYBESolution r)
    (hB : IsQuadraticGradedRightNovikov ℬ form) :
    let δ₁ := inducedPreLieCompletedCoproduct k A (coboundaryAlpha r) (coboundaryBeta r)
      (dualCompletedCoproduct ℬ form hB)
    let δ₂ := completedPreLieCoboundary (inducedPreLieGrading k A ℬ)
      (isCompletedSEquationSolution_inducedCasimirTensor hr hybe hB).1
    δ₂ = δ₁ ∧
      IsCompletedPreLieBialgebra (inducedPreLieGrading k A ℬ) δ₁ ∧
      IsCompletedPreLieBialgebra (inducedPreLieGrading k A ℬ) δ₂ :=
  ⟨completedPreLieCoboundary_inducedCasimirTensor_eq hr hB,
    isCompletedPreLieBialgebra_induced (isPreNovikovBialgebra_coboundary hr hybe) hB,
    isCompletedPreLieBialgebra_completedPreLieCoboundary (inducedPreLieGrading k A ℬ)
      (isSymmCompletedTensor_inducedCasimirTensor hr hB)
      (isCompletedSEquationSolution_inducedCasimirTensor hr hybe hB)⟩
end Prop47

end Papers.arxiv_2507_00492
