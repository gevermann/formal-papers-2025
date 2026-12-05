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

public import Papers.arxiv_2507_00492.CompletedPreLieBialgebra
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Completed Pre-Lie Bialgebra Affinization and Concrete Witnesses

Final part of Section 3.2 of `arXiv:2507.00492v1` (*Infinite-dimensional pre-Lie bialgebras via
affinization of pre-Novikov bialgebras* by Yue Li and Yanyong Hong), proved under standard Lean
axioms:

- **Main declarations**:
  - `inducedPreLieCompletedCoproduct`, `isCompletedPreLieBialgebra_induced_iff_maps`,
    `isCompletedPreLieBialgebra_induced`, `isCompletedPreLieBialgebraMaps_laurentRightNovikov_iff`,
    and `isCompletedPreLieBialgebra_laurentRightNovikov_iff`.
  - Concrete completed and finite-dimensional pre-Lie bialgebra witnesses
    `isCompletedPreLieBialgebra_twoDim_laurentRightNovikov`, `twoDimQuadInducedCoproduct`, and
    `isPreLieBialgebra_twoDim_twoDimQuad` with explicit basis product and coproduct formulas.
-/

@[expose] public section
namespace Papers.arxiv_2507_00492

open TensorProduct PreNovikovRing PreNovikovAlgebra
open scoped TensorProduct DirectSum LaurentPolynomial

/-! ### 1. Bialgebra Affinization -/

section InducedBialgebra
private theorem isCompletedPreLieBialgebra_transport_equiv {R L L' : Type*} [CommRing R]
    [AddCommGroup L] [Module R L] [AddCommGroup L'] [Module R L']
    {ℒ : ℤ → Submodule R L} {ℒ' : ℤ → Submodule R L'}
    [DirectSum.Decomposition ℒ] [DirectSum.Decomposition ℒ']
    (e : L ≃ₗ[R] L') (ePiece : ∀ i : ℤ, ℒ i ≃ₗ[R] ℒ' i)
    (he : ∀ i (u : ℒ i), (ePiece i u : L') = e (u : L))
    (mul : L →ₗ[R] L →ₗ[R] L) (mul' : L' →ₗ[R] L' →ₗ[R] L')
    (hmul : ∀ u v : L, e (mul u v) = mul' (e u) (e v))
    (δ : L →ₗ[R] CompletedTensor R ℒ ℒ) :
    let tc := completedTensorCongr ePiece
    IsCompletedPreLieBialgebraMaps ℒ' mul' (tc.toLinearMap ∘ₗ δ ∘ₗ e.symm.toLinearMap) ↔
      IsCompletedPreLieBialgebraMaps ℒ mul δ := by
  intro tc
  have hgraded : (∀ (i j : ℤ) {x' y' : L'}, x' ∈ ℒ' i → y' ∈ ℒ' j → mul' x' y' ∈ ℒ' (i + j)) ↔
      (∀ (i j : ℤ) {x y : L}, x ∈ ℒ i → y ∈ ℒ j → mul x y ∈ ℒ (i + j)) := by
    constructor
    · intro h i j x y hx hy
      have hmem : e (mul x y) ∈ ℒ' (i + j) := by
        rw [hmul]; exact h i j (he i ⟨x, hx⟩ ▸ (ePiece i ⟨x, hx⟩).2)
          (he j ⟨y, hy⟩ ▸ (ePiece j ⟨y, hy⟩).2)
      obtain ⟨z, hz⟩ := (ePiece (i + j)).surjective ⟨e (mul x y), hmem⟩
      exact e.injective ((he (i + j) z).symm.trans (congrArg Subtype.val hz)) ▸ z.2
    · intro h i j x' y' hx' hy'
      obtain ⟨x, hx⟩ := (ePiece i).surjective ⟨x', hx'⟩
      obtain ⟨y, hy⟩ := (ePiece j).surjective ⟨y', hy'⟩
      have hx_eq : x' = e x.val := (congrArg Subtype.val hx).symm.trans (he i x)
      have hy_eq : y' = e y.val := (congrArg Subtype.val hy).symm.trans (he j y)
      rw [hx_eq, hy_eq, ← hmul, ← he (i + j) ⟨mul x.val y.val, h i j x.2 y.2⟩]
      exact (ePiece (i + j) ⟨mul x.val y.val, h i j x.2 y.2⟩).2
  have hls : LinearMap.IsLeftSymmetric mul' ↔ LinearMap.IsLeftSymmetric mul := by
    refine ⟨fun h u v w ↦ e.injective ?_, fun h u v w ↦ ?_⟩
    · simpa only [LinearMap.mulAssociator_apply, map_sub, hmul] using h (e u) (e v) (e w)
    · obtain ⟨u, rfl⟩ := e.surjective u; obtain ⟨v, rfl⟩ := e.surjective v
      obtain ⟨w, rfl⟩ := e.surjective w
      simpa only [LinearMap.mulAssociator_apply, map_sub, hmul] using congrArg e (h u v w)
  have hflip (t : CompletedTensor R ℒ ℒ) :
      tc (completedFlip R ℒ ℒ t) = completedFlip R ℒ' ℒ' (tc t) := by
    ext i j; simp only [tc, completedTensorCongr_apply, completedFlip_apply]
    induction t j i using TensorProduct.inductionOn <;> simp_all
  have hgp (f : L →ₗ[R] L) (p : ℤ) (w : L) :
      (gradedProj ℒ' p (e (f w)) : L') = e (gradedProj ℒ p (f w) : L) := by
    induction f w using DirectSum.Decomposition.inductionOn ℒ with
    | zero => simp
    | @homogeneous r u =>
      have hu' : e u.val ∈ ℒ' r := he r u ▸ (ePiece r u).2
      by_cases hr : r = p
      · subst hr; rw [gradedProj_of_mem_same ℒ u.2, gradedProj_of_mem_same ℒ' hu']
      · rw [gradedProj_of_mem_ne ℒ u.2 hr, ZeroMemClass.coe_zero, map_zero,
          gradedProj_of_mem_ne ℒ' hu' hr, ZeroMemClass.coe_zero]
    | add _ _ ih₁ ih₂ => simp only [map_add, Submodule.coe_add, ih₁, ih₂]
  have hml (f : L →ₗ[R] L) (t : CompletedTensor R ℒ ℒ) :
      tc (completedMapLeft ℒ ℒ ℒ f t) =
        completedMapLeft ℒ' ℒ' ℒ' (e.toLinearMap ∘ₗ f ∘ₗ e.symm.toLinearMap) (tc t) := by
    ext p q; simp only [tc, completedTensorCongr_apply, completedMapLeft_apply]
    rw [AddEquivClass.map_finsum]; refine finsum_congr fun i ↦ ?_
    induction t i q using TensorProduct.inductionOn with
    | tmul u _ =>
      have hu : e.symm (ePiece i u : L') = u.val := by rw [he, e.symm_apply_apply]
      rw [TensorProduct.congr_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply,
        LinearMap.comp_apply, Submodule.coe_subtype, TensorProduct.congr_tmul,
        LinearMap.rTensor_tmul, LinearMap.comp_apply, LinearMap.comp_apply, Submodule.coe_subtype]
      congr 1; apply Subtype.ext
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hu, he p, hgp]
    | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  have hmr (g : L →ₗ[R] L) (t : CompletedTensor R ℒ ℒ) :
      tc (completedMapRight ℒ ℒ ℒ g t) =
        completedMapRight ℒ' ℒ' ℒ' (e.toLinearMap ∘ₗ g ∘ₗ e.symm.toLinearMap) (tc t) := by
    apply (completedFlip R ℒ' ℒ').injective
    rw [completedFlip_completedMapRight, ← hflip, completedFlip_completedMapRight, hml, hflip]
  have hf_eq (u : L) : e.toLinearMap ∘ₗ mul u ∘ₗ e.symm.toLinearMap = mul' (e u) :=
    LinearMap.ext fun v ↦ by simp [hmul]
  have hff_eq (v : L) : e.toLinearMap ∘ₗ mul.flip v ∘ₗ e.symm.toLinearMap = mul'.flip (e v) :=
    LinearMap.ext fun u ↦ by simp [hmul]
  rw [isCompletedPreLieBialgebraMaps_iff, isCompletedPreLieBialgebraMaps_iff, hls, hgraded]
  refine and_congr Iff.rfl <| and_congr Iff.rfl <| and_congr ?_ (and_congr ?_ ?_)
  · exact isCompletedPreLieCoalgebra_transport_iff ePiece e he δ
  · refine e.surjective.forall.trans <| forall_congr' fun a ↦ e.surjective.forall.trans <|
      forall_congr' fun b ↦ ?_
    let δ' := tc.toLinearMap ∘ₗ δ ∘ₗ e.symm.toLinearMap
    let τ := (completedFlip R ℒ ℒ).toLinearMap
    let τ' := (completedFlip R ℒ' ℒ').toLinearMap
    have hδ' (w : L) : (δ' - τ' ∘ₗ δ') (e w) = tc ((δ - τ ∘ₗ δ) w) := by
      simp only [δ', τ', τ, LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        e.symm_apply_apply, map_sub, hflip]
    have htc : (δ' - τ' ∘ₗ δ') (mul' (e a) (e b)) -
        completedMapLeft ℒ' ℒ' ℒ' (mul' (e a)) ((δ' - τ' ∘ₗ δ') (e b)) -
        completedMapRight ℒ' ℒ' ℒ' (mul' (e a)) ((δ' - τ' ∘ₗ δ') (e b)) -
        completedMapRight ℒ' ℒ' ℒ' (mul'.flip (e b)) (δ' (e a)) +
        completedMapLeft ℒ' ℒ' ℒ' (mul'.flip (e b)) (τ' (δ' (e a))) =
      tc ((δ - τ ∘ₗ δ) (mul a b) -
        completedMapLeft ℒ ℒ ℒ (mul a) ((δ - τ ∘ₗ δ) b) -
        completedMapRight ℒ ℒ ℒ (mul a) ((δ - τ ∘ₗ δ) b) -
        completedMapRight ℒ ℒ ℒ (mul.flip b) (δ a) +
        completedMapLeft ℒ ℒ ℒ (mul.flip b) (τ (δ a))) := by
      have hd_a : δ' (e a) = tc (δ a) := by simp [δ']
      have ht_a : τ' (δ' (e a)) = tc (τ (δ a)) := by dsimp [τ', τ]; rw [hd_a, ← hflip]
      rw [← hmul, hδ', hδ', ht_a, hd_a, ← hf_eq, ← hff_eq, ← hml, ← hmr, ← hmr, ← hml]
      simp only [map_sub, map_add]
    exact (congrArg (· = 0) htc).to_iff.trans tc.map_eq_zero_iff
  · refine e.surjective.forall.trans <| forall_congr' fun a ↦ e.surjective.forall.trans <|
      forall_congr' fun b ↦ ?_
    let δ' := tc.toLinearMap ∘ₗ δ ∘ₗ e.symm.toLinearMap
    have hsub : mul' (e a) (e b) - mul' (e b) (e a) = e (mul a b - mul b a) := by
      rw [map_sub, hmul, hmul]
    have hfm : e.toLinearMap ∘ₗ (mul.flip b - mul b) ∘ₗ e.symm.toLinearMap =
        mul'.flip (e b) - mul' (e b) := LinearMap.ext fun u ↦ by simp [hmul]
    have hmf : e.toLinearMap ∘ₗ (mul a - mul.flip a) ∘ₗ e.symm.toLinearMap =
        mul' (e a) - mul'.flip (e a) := LinearMap.ext fun v ↦ by simp [hmul]
    have htc : δ' (mul' (e a) (e b) - mul' (e b) (e a)) -
        completedMapRight ℒ' ℒ' ℒ' (mul'.flip (e b) - mul' (e b)) (δ' (e a)) -
        completedMapRight ℒ' ℒ' ℒ' (mul' (e a) - mul'.flip (e a)) (δ' (e b)) -
        completedMapLeft ℒ' ℒ' ℒ' (mul' (e a)) (δ' (e b)) +
        completedMapLeft ℒ' ℒ' ℒ' (mul' (e b)) (δ' (e a)) =
      tc (δ (mul a b - mul b a) -
        completedMapRight ℒ ℒ ℒ (mul.flip b - mul b) (δ a) -
        completedMapRight ℒ ℒ ℒ (mul a - mul.flip a) (δ b) -
        completedMapLeft ℒ ℒ ℒ (mul a) (δ b) +
        completedMapLeft ℒ ℒ ℒ (mul b) (δ a)) := by
      have hd (w : L) : δ' (e w) = tc (δ w) := by simp [δ']
      rw [hsub, hd, hd, hd, ← hfm, ← hmf, ← hf_eq, ← hf_eq, ← hmr, ← hmr, ← hml, ← hml]
      simp only [map_sub, map_add]
    exact (congrArg (· = 0) htc).to_iff.trans tc.map_eq_zero_iff

section InducedCoproductDef
variable (k A) {B : Type*} [Field k]
variable [PreNovikovRing A] [PreNovikovAlgebra k A] [RightNovikovRing B] [RightNovikovAlgebra k B]
variable {ℬ : ℤ → Submodule k B} [DirectSum.Decomposition ℬ]

/-- Piece-by-piece `k`-linear equivalence between `tensorGrading A ℬ i` and
`inducedPreLieGrading k A ℬ i`. -/
def inducedPreLiePieceEquiv (ℬ : ℤ → Submodule k B) (i : ℤ) :
    tensorGrading A ℬ i ≃ₗ[k] inducedPreLieGrading k A ℬ i :=
  (LinearMap.toBilinAlg (inducedPreLieMulRightNovikov k A B)).submoduleMap (tensorGrading A ℬ i)

/-- Completed pre-Lie coproduct on `InducedPreLieRightNovikov k A B` transported from
`inducedCompletedCoproduct α β Δ Δ` along `LinearMap.toBilinAlg`. -/
noncomputable def inducedPreLieCompletedCoproduct (α β : A →ₗ[k] A ⊗[k] A)
    (Δ : B →ₗ[k] CompletedTensor k ℬ ℬ) :
    InducedPreLieRightNovikov k A B →ₗ[k]
      CompletedTensor k (inducedPreLieGrading k A ℬ) (inducedPreLieGrading k A ℬ) :=
  (completedTensorCongr (inducedPreLiePieceEquiv k A ℬ)).toLinearMap ∘ₗ
    inducedCompletedCoproduct α β Δ Δ ∘ₗ
    (LinearMap.toBilinAlg (inducedPreLieMulRightNovikov k A B)).symm.toLinearMap

theorem isCompletedPreLieBialgebra_induced_iff_maps [SetLike.GradedMul ℬ]
    (α β : A →ₗ[k] A ⊗[k] A) (Δ : B →ₗ[k] CompletedTensor k ℬ ℬ) :
    IsCompletedPreLieBialgebra (inducedPreLieGrading k A ℬ)
        (inducedPreLieCompletedCoproduct k A α β Δ) ↔
      IsCompletedPreLieBialgebraMaps (tensorGrading A ℬ) (inducedPreLieMulRightNovikov k A B)
        (inducedCompletedCoproduct α β Δ Δ) := by
  rw [isCompletedPreLieBialgebra_iff_maps]
  exact isCompletedPreLieBialgebra_transport_equiv
    (LinearMap.toBilinAlg (inducedPreLieMulRightNovikov k A B))
    (inducedPreLiePieceEquiv k A ℬ) (fun _ _ ↦ rfl)
    (inducedPreLieMulRightNovikov k A B) (LinearMap.mul k (InducedPreLieRightNovikov k A B))
    (fun _ _ ↦ rfl) (inducedCompletedCoproduct α β Δ Δ)
end InducedCoproductDef

section MainTheoremForward
variable {k A B : Type*} [Field k]
variable [PreNovikovRing A] [PreNovikovAlgebra k A] [RightNovikovRing B] [RightNovikovAlgebra k B]
variable {ℬ : ℤ → Submodule k B} [DirectSum.Decomposition ℬ] [SetLike.GradedMul ℬ]
variable [∀ i, FiniteDimensional k (ℬ i)] {form : LinearMap.BilinForm k B}

/-- Forward direction of bialgebra affinization: if `(A, ◁, ▷, α, β)` is a
pre-Novikov bialgebra and `(B, ℬ, ◇, (·, ·))` is a piece-finite quadratic `ℤ`-graded right Novikov
algebra with dual completed coproduct `Δ = dualCompletedCoproduct ℬ form hB`, then
`(A ⊗ B, ∘, δ)` is a completed pre-Lie bialgebra. -/
theorem isCompletedPreLieBialgebra_induced {α β : A →ₗ[k] A ⊗[k] A}
    (hA : IsPreNovikovBialgebra α β) (hB : IsQuadraticGradedRightNovikov ℬ form) :
    IsCompletedPreLieBialgebra (inducedPreLieGrading k A ℬ)
      (inducedPreLieCompletedCoproduct k A α β (dualCompletedCoproduct ℬ form hB)) := by
  rw [isCompletedPreLieBialgebra_induced_iff_maps]
  have hco := isCompletedPreLieCoalgebra_inducedCompletedCoproduct_of_coalgebra hA.1
    (isCompletedRightNovikovCoalgebra_dualCompletedCoproduct hB)
  have h1 := compat1_induced_of_lfd (precBilin k A) (succBilin k A) α β hB
    (fun a b ↦ sub_eq_zero.mpr (hA.lfd3 a b)) (fun a b ↦ sub_eq_zero.mpr (hA.lfd4 a b))
    (fun a b ↦ sub_eq_zero.mpr (hA.lfd7 a b)) (fun a b ↦ sub_eq_zero.mpr (hA.lfd8 a b))
  have h2 := compat2_induced_of_lfd (precBilin k A) (succBilin k A) α β hB
    (fun a b ↦ sub_eq_zero.mpr (hA.lfd1 a b)) (fun a b ↦ sub_eq_zero.mpr (hA.lfd2 a b))
    (fun a b ↦ sub_eq_zero.mpr (hA.lfd5 a b)) (fun a b ↦ sub_eq_zero.mpr (hA.lfd6 a b))
  exact ⟨isLeftSymmetric_inducedPreLieMulRightNovikov k A B,
    fun _ _ {_ _} hu hv ↦ inducedPreLieMulRightNovikov_mem_tensorGrading ℬ hu hv, hco, h1, h2⟩
end MainTheoremForward
end InducedBialgebra

section LaurentConverse
section LaurentConverseMaps
variable {k A : Type*} [Field k] [AddCommGroup A] [Module k A]

private noncomputable def laurentBidegreeExtract (p q : ℤ) :
    CompletedTensor k (tensorGrading A (laurentRightNovikovGrading k))
      (tensorGrading A (laurentRightNovikovGrading k)) →ₗ[k] A ⊗[k] A :=
  let e2 := (bullet2PieceEquiv A (laurentRightNovikovGrading k) p q).symm.toLinearMap
  let sc := TensorProduct.congr (laurentRightNovikovGradingEquiv k p).symm
    (laurentRightNovikovGradingEquiv k q).symm
  (TensorProduct.rid k (A ⊗[k] A)).toLinearMap ∘ₗ
    ((TensorProduct.lid k k).toLinearMap ∘ₗ sc.toLinearMap).lTensor (A ⊗[k] A) ∘ₗ e2 ∘ₗ
    completedEntry p q

private theorem laurentBidegreeExtract_bullet2 (p q : ℤ) (u : A ⊗[k] A)
    (t : CompletedTensor k (laurentRightNovikovGrading k) (laurentRightNovikovGrading k)) :
    laurentBidegreeExtract p q (bullet2 A (laurentRightNovikovGrading k) u t) =
      (TensorProduct.lid k k
        ((TensorProduct.congr (laurentRightNovikovGradingEquiv k p).symm
          (laurentRightNovikovGradingEquiv k q).symm) (t p q))) • u := by
  simp only [laurentBidegreeExtract, LinearMap.comp_apply, LinearEquiv.coe_coe,
    completedEntry_apply, bullet2_apply, LinearEquiv.symm_apply_apply]
  induction u using TensorProduct.inductionOn with
  | tmul a₁ a₂ =>
    induction t p q using TensorProduct.inductionOn with
    | tmul b₁ b₂ => simp
    | add _ _ ih₁ ih₂ => simp only [tmul_add, map_add, add_smul, ih₁, ih₂]
  | add _ _ ih₁ ih₂ => simp only [add_tmul, map_add, smul_add, ih₁, ih₂]

private theorem laurentExtract_D (j m p q : ℤ) :
    let Δ := dualCompletedCoproduct (laurentRightNovikovGrading k)
      (laurentRightNovikovBilinForm k) (isQuadraticGradedRightNovikov_laurentRightNovikov k)
    (TensorProduct.lid k k ((TensorProduct.congr (laurentRightNovikovGradingEquiv k p).symm
        (laurentRightNovikovGradingEquiv k q).symm)
      (Δ (LaurentRightNovikov.T k j * LaurentRightNovikov.T k m) p q))) =
      if p + q = j + m - 5 then -((j : k) * ((p : k) + 2)) else 0 := by
  intro Δ; dsimp only [Δ]
  rw [dualCompletedCoproduct_laurentRightNovikov, LaurentRightNovikov.T_mul_T, map_zsmul]
  change TensorProduct.lid k k ((TensorProduct.congr (laurentRightNovikovGradingEquiv k p).symm
      (laurentRightNovikovGradingEquiv k q).symm)
    (j • (TensorProduct.congr (laurentGradingEquivRightNovikov k p)
      (laurentGradingEquivRightNovikov k q)
      (laurentCompletedCoproduct k (LaurentPolynomial.T (j + m - 1)) p q)))) = _
  rw [laurentCompletedCoproduct_T]
  have hpq : (p + q = j + m - 1 - 4) ↔ (p + q = j + m - 5) := by omega
  simp only [hpq]; split_ifs with h1
  · have hge (r : ℤ) :
        (laurentRightNovikovGradingEquiv k r).symm
          (laurentGradingEquivRightNovikov k r (laurentGradingEquiv k r 1)) = 1 :=
      (laurentRightNovikovGradingEquiv k r).symm_apply_apply 1
    have hunit : TensorProduct.lid k k
        ((TensorProduct.congr (laurentRightNovikovGradingEquiv k p).symm
          (laurentRightNovikovGradingEquiv k q).symm)
          (TensorProduct.congr (laurentGradingEquivRightNovikov k p)
            (laurentGradingEquivRightNovikov k q)
            (laurentGradingEquiv k p 1 ⊗ₜ[k] laurentGradingEquiv k q 1))) = (1 : k) := by
      rw [TensorProduct.congr_tmul, TensorProduct.congr_tmul, hge p, hge q,
        TensorProduct.lid_tmul, one_smul]
    simp only [← Int.cast_smul_eq_zsmul k j, map_smul, hunit, smul_eq_mul, mul_one]
    ring
  · simp

private theorem laurentExtract_flip_D (j m p q : ℤ) :
    let Δ := dualCompletedCoproduct (laurentRightNovikovGrading k)
      (laurentRightNovikovBilinForm k) (isQuadraticGradedRightNovikov_laurentRightNovikov k)
    (TensorProduct.lid k k ((TensorProduct.congr (laurentRightNovikovGradingEquiv k p).symm
        (laurentRightNovikovGradingEquiv k q).symm)
      (completedFlip k (laurentRightNovikovGrading k) (laurentRightNovikovGrading k)
        (Δ (LaurentRightNovikov.T k j * LaurentRightNovikov.T k m)) p q))) =
      if p + q = j + m - 5 then -((j : k) * ((q : k) + 2)) else 0 := by
  intro Δ; dsimp only [Δ]
  rw [completedFlip_apply]
  have hcomm (w : laurentRightNovikovGrading k q ⊗[k] laurentRightNovikovGrading k p) :
      TensorProduct.lid k k ((TensorProduct.congr (laurentRightNovikovGradingEquiv k p).symm
        (laurentRightNovikovGradingEquiv k q).symm)
        (TensorProduct.comm k (laurentRightNovikovGrading k q)
          (laurentRightNovikovGrading k p) w)) =
      TensorProduct.lid k k ((TensorProduct.congr (laurentRightNovikovGradingEquiv k q).symm
        (laurentRightNovikovGradingEquiv k p).symm) w) := by
    induction w using TensorProduct.inductionOn with
    | tmul _ _ => simp [mul_comm]
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  rw [hcomm, laurentExtract_D, add_comm p q]

private theorem laurentExtract_G (j m p q : ℤ) :
    let hB := isQuadraticGradedRightNovikov_laurentRightNovikov k
    (TensorProduct.lid k k ((TensorProduct.congr (laurentRightNovikovGradingEquiv k p).symm
        (laurentRightNovikovGradingEquiv k q).symm)
      (quadHelperG hB (LaurentRightNovikov.T k j) (LaurentRightNovikov.T k m) p q))) =
      if p + q = j + m - 5 then -((j : k) * (m : k)) else 0 := by
  intro _
  have hm := isGradedBilinFormOfShift_laurentRightNovikov k
  let e := LaurentRightNovikov.T k (-p - 2); let f := LaurentRightNovikov.T k (-q - 2)
  have he : e ∈ laurentRightNovikovGrading k (-p - 3) := by
    have : e = LaurentRightNovikov.T k ((-p - 3) + 1) := by dsimp only [e]; congr 1; omega
    rw [this]; exact T_succ_mem_laurentRightNovikovGrading _
  have hf : f ∈ laurentRightNovikovGrading k (-q - 3) := by
    have : f = LaurentRightNovikov.T k ((-q - 3) + 1) := by dsimp only [f]; congr 1; omega
    rw [this]; exact T_succ_mem_laurentRightNovikovGrading _
  have heq_pair : completedPair2 (laurentRightNovikovGrading k) (laurentRightNovikovBilinForm k)
      (quadHelperG (isQuadraticGradedRightNovikov_laurentRightNovikov k)
        (LaurentRightNovikov.T k j) (LaurentRightNovikov.T k m)) (e ⊗ₜ[k] f) =
      TensorProduct.lid k k ((TensorProduct.congr (laurentRightNovikovGradingEquiv k p).symm
        (laurentRightNovikovGradingEquiv k q).symm)
        (quadHelperG (isQuadraticGradedRightNovikov_laurentRightNovikov k)
          (LaurentRightNovikov.T k j) (LaurentRightNovikov.T k m) p q)) := by
    rw [completedPair2_tmul_of_mem hm _ he hf, show -(-p - 3) - 3 = p by omega,
      show -(-q - 3) - 3 = q by omega]
    induction quadHelperG (isQuadraticGradedRightNovikov_laurentRightNovikov k)
        (LaurentRightNovikov.T k j) (LaurentRightNovikov.T k m) p q using
        TensorProduct.inductionOn with
    | tmul u v =>
      obtain ⟨r, rfl⟩ := (laurentRightNovikovGradingEquiv k p).surjective u
      obtain ⟨s, rfl⟩ := (laurentRightNovikovGradingEquiv k q).surjective v
      have hp : p + 1 + (-p - 2) + 1 = 0 := by omega
      have hq : q + 1 + (-q - 2) + 1 = 0 := by omega
      simp [e, f, val_laurentRightNovikovGradingEquiv, laurentRightNovikovBilinForm_T, hp, hq]
    | add _ _ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]
  rw [← heq_pair, completedPair2_quadHelperG_neg]
  dsimp only [e, f]
  rw [LaurentRightNovikov.T_mul_T, mul_smul_comm, LaurentRightNovikov.T_mul_T, map_zsmul,
    map_zsmul, laurentRightNovikovBilinForm_T]
  have hpq' : (-q - 2 + (j + (m + (-p - 2) - 1) - 1) + 1 = 0) ↔ (p + q = j + m - 5) := by omega
  simp only [hpq']; split_ifs with h1
  · simp [zsmul_eq_mul]; ring
  · simp

private theorem laurentExtract_K (j m p q : ℤ) :
    let hB := isQuadraticGradedRightNovikov_laurentRightNovikov k
    (TensorProduct.lid k k ((TensorProduct.congr (laurentRightNovikovGradingEquiv k p).symm
        (laurentRightNovikovGradingEquiv k q).symm)
      (quadHelperK hB (LaurentRightNovikov.T k j) (LaurentRightNovikov.T k m) p q))) =
      if p + q = j + m - 5 then ((p : k) + 2) * ((q : k) + 2) else 0 := by
  intro _
  have hm := isGradedBilinFormOfShift_laurentRightNovikov k
  let e := LaurentRightNovikov.T k (-p - 2); let f := LaurentRightNovikov.T k (-q - 2)
  have he : e ∈ laurentRightNovikovGrading k (-p - 3) := by
    have : e = LaurentRightNovikov.T k ((-p - 3) + 1) := by dsimp only [e]; congr 1; omega
    rw [this]; exact T_succ_mem_laurentRightNovikovGrading _
  have hf : f ∈ laurentRightNovikovGrading k (-q - 3) := by
    have : f = LaurentRightNovikov.T k ((-q - 3) + 1) := by dsimp only [f]; congr 1; omega
    rw [this]; exact T_succ_mem_laurentRightNovikovGrading _
  have heq_pair : completedPair2 (laurentRightNovikovGrading k) (laurentRightNovikovBilinForm k)
      (quadHelperK (isQuadraticGradedRightNovikov_laurentRightNovikov k)
        (LaurentRightNovikov.T k j) (LaurentRightNovikov.T k m)) (e ⊗ₜ[k] f) =
      TensorProduct.lid k k ((TensorProduct.congr (laurentRightNovikovGradingEquiv k p).symm
        (laurentRightNovikovGradingEquiv k q).symm)
        (quadHelperK (isQuadraticGradedRightNovikov_laurentRightNovikov k)
          (LaurentRightNovikov.T k j) (LaurentRightNovikov.T k m) p q)) := by
    rw [completedPair2_tmul_of_mem hm _ he hf, show -(-p - 3) - 3 = p by omega,
      show -(-q - 3) - 3 = q by omega]
    induction quadHelperK (isQuadraticGradedRightNovikov_laurentRightNovikov k)
        (LaurentRightNovikov.T k j) (LaurentRightNovikov.T k m) p q using
        TensorProduct.inductionOn with
    | tmul u v =>
      obtain ⟨r, rfl⟩ := (laurentRightNovikovGradingEquiv k p).surjective u
      obtain ⟨s, rfl⟩ := (laurentRightNovikovGradingEquiv k q).surjective v
      have hp : p + 1 + (-p - 2) + 1 = 0 := by omega
      have hq : q + 1 + (-q - 2) + 1 = 0 := by omega
      simp [e, f, val_laurentRightNovikovGradingEquiv, laurentRightNovikovBilinForm_T, hp, hq]
    | add _ _ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]
  rw [← heq_pair, completedPair2_quadHelperK]
  dsimp only [e, f]
  rw [LaurentRightNovikov.T_mul_T, mul_smul_comm, LaurentRightNovikov.T_mul_T, map_zsmul,
    map_zsmul, laurentRightNovikovBilinForm_T]
  have hpq : (m + (-p - 2 + (-q - 2 + j - 1) - 1) + 1 = 0) ↔ (p + q = j + m - 5) := by omega
  simp only [hpq]; split_ifs with h1
  · simp [zsmul_eq_mul]; ring
  · simp

private theorem eq_zero_of_smul_eq_zero {M : Type*} [AddCommGroup M] [Module k M] {c : k} {v : M}
    (hc : c ≠ 0) (h : c • v = 0) : v = 0 :=
  (smul_eq_zero.mp h).resolve_left hc

private theorem laurent_compat1_extract (precMap succMap : A →ₗ[k] A →ₗ[k] A)
    (α β : A →ₗ[k] A ⊗[k] A)
    (h1 : IsCompletedPreLieBialgebraCompat1Maps (tensorGrading A (laurentRightNovikovGrading k))
      (inducedPreLieMulOfMaps precMap succMap
        (LinearMap.mul k (LaurentRightNovikov k)) (LinearMap.mul k (LaurentRightNovikov k)))
      (inducedCompletedCoproduct α β
        (dualCompletedCoproduct (laurentRightNovikovGrading k) (laurentRightNovikovBilinForm k)
          (isQuadraticGradedRightNovikov_laurentRightNovikov k))
        (dualCompletedCoproduct (laurentRightNovikovGrading k) (laurentRightNovikovBilinForm k)
          (isQuadraticGradedRightNovikov_laurentRightNovikov k))))
    (a b : A) (j m p q : ℤ) (hpq : p + q = j + m - 5) :
    (-((j : k) * ((p : k) + 2))) •
      (lfdRes3 precMap succMap α β a b + lfdRes7 precMap succMap α β a b -
        lfdRes8 precMap succMap α β a b) +
    (-((j : k) * ((q : k) + 2))) •
      (-(TensorProduct.comm k A A).toLinearMap (lfdRes3 precMap succMap α β a b) +
        lfdRes7 precMap succMap α β a b +
        (TensorProduct.comm k A A).toLinearMap (lfdRes8 precMap succMap α β a b)) +
    (-((m : k) * ((p : k) + 2))) • (-lfdRes8 precMap succMap α β a b) +
    (-((m : k) * ((q : k) + 2))) •
      ((TensorProduct.comm k A A).toLinearMap (lfdRes8 precMap succMap α β a b)) +
    (-((j : k) * (m : k))) • (-lfdRes7 precMap succMap α β a b) +
    (((p : k) + 2) * ((q : k) + 2)) •
      (lfdRes4 precMap α β a b - lfdRes8 precMap succMap α β a b +
        (TensorProduct.comm k A A).toLinearMap (lfdRes8 precMap succMap α β a b)) = 0 := by
  have H := congrArg (laurentBidegreeExtract p q)
    ((compat1_induced_tmul precMap succMap α β
      (isQuadraticGradedRightNovikov_laurentRightNovikov k) a b
      (LaurentRightNovikov.T k j) (LaurentRightNovikov.T k m)).symm.trans
      (h1 (a ⊗ₜ[k] LaurentRightNovikov.T k j) (b ⊗ₜ[k] LaurentRightNovikov.T k m)))
  simpa only [LinearMap.map_add (laurentBidegreeExtract p q),
    LinearMap.map_zero (laurentBidegreeExtract p q), laurentBidegreeExtract_bullet2,
    laurentExtract_D, laurentExtract_flip_D, laurentExtract_G, laurentExtract_K,
    add_comm m j, hpq, ↓reduceIte] using H

private theorem laurent_compat2_extract (precMap succMap : A →ₗ[k] A →ₗ[k] A)
    (α β : A →ₗ[k] A ⊗[k] A)
    (h2 : IsCompletedPreLieBialgebraCompat2Maps (tensorGrading A (laurentRightNovikovGrading k))
      (inducedPreLieMulOfMaps precMap succMap
        (LinearMap.mul k (LaurentRightNovikov k)) (LinearMap.mul k (LaurentRightNovikov k)))
      (inducedCompletedCoproduct α β
        (dualCompletedCoproduct (laurentRightNovikovGrading k) (laurentRightNovikovBilinForm k)
          (isQuadraticGradedRightNovikov_laurentRightNovikov k))
        (dualCompletedCoproduct (laurentRightNovikovGrading k) (laurentRightNovikovBilinForm k)
          (isQuadraticGradedRightNovikov_laurentRightNovikov k))))
    (a b : A) (j m p q : ℤ) (hpq : p + q = j + m - 5) :
    (-((j : k) * ((p : k) + 2))) •
      (lfdRes1 precMap succMap α β a b + lfdRes5 precMap succMap α β a b -
        lfdRes6 precMap succMap α β a b) +
    (-((j : k) * ((q : k) + 2))) • (-lfdRes6 precMap succMap α β a b) +
    (-((m : k) * ((p : k) + 2))) •
      (-lfdRes1 precMap succMap α β b a + lfdRes5 precMap succMap α β a b +
        lfdRes6 precMap succMap α β b a) +
    (-((m : k) * ((q : k) + 2))) • (lfdRes6 precMap succMap α β b a) +
    (-((j : k) * (m : k))) •
      (-lfdRes2 precMap succMap α a b + lfdRes6 precMap succMap α β a b -
        lfdRes6 precMap succMap α β b a) +
    (((p : k) + 2) * ((q : k) + 2)) • (lfdRes5 precMap succMap α β a b) = 0 := by
  have H := congrArg (laurentBidegreeExtract p q)
    ((compat2_induced_tmul precMap succMap α β
      (isQuadraticGradedRightNovikov_laurentRightNovikov k) a b
      (LaurentRightNovikov.T k j) (LaurentRightNovikov.T k m)).symm.trans
      (h2 (a ⊗ₜ[k] LaurentRightNovikov.T k j) (b ⊗ₜ[k] LaurentRightNovikov.T k m)))
  simpa only [LinearMap.map_add (laurentBidegreeExtract p q),
    LinearMap.map_zero (laurentBidegreeExtract p q), laurentBidegreeExtract_bullet2,
    laurentExtract_D, laurentExtract_flip_D, laurentExtract_G, laurentExtract_K,
    add_comm m j, hpq, ↓reduceIte] using H

/-- Laurent `iff` characterization of bialgebra affinization in maps form:
over a characteristic-zero field `k`, the induced product and completed coproduct on
`A ⊗[k] LaurentRightNovikov k` form a completed pre-Lie bialgebra if and only if
`(precMap, succMap, α, β)` is a pre-Novikov bialgebra. -/
theorem isCompletedPreLieBialgebraMaps_laurentRightNovikov_iff [CharZero k]
    (precMap succMap : A →ₗ[k] A →ₗ[k] A) (α β : A →ₗ[k] A ⊗[k] A) :
    IsCompletedPreLieBialgebraMaps (tensorGrading A (laurentRightNovikovGrading k))
        (inducedPreLieMulOfMaps precMap succMap
          (LinearMap.mul k (LaurentRightNovikov k)) (LinearMap.mul k (LaurentRightNovikov k)))
        (inducedCompletedCoproduct α β (laurentRightNovikovCompletedCoproduct k)
          (laurentRightNovikovCompletedCoproduct k)) ↔
      IsPreNovikovBialgebraMaps precMap succMap α β := by
  have hB := isQuadraticGradedRightNovikov_laurentRightNovikov k
  rw [← dualCompletedCoproduct_laurentRightNovikov k]
  refine ⟨fun hL ↦ ?_, fun ⟨hP, hA⟩ ↦ ?_⟩
  · have hpair : IsPreNovikovPair precMap succMap :=
      (isGradedPreLie_inducedPreLieMul_laurentRightNovikov_iff precMap succMap).mp
        ⟨hL.1, hL.2.1⟩
    have hco : IsPreNovikovCoalgebra α β :=
      (isCompletedPreLieCoalgebra_inducedCompletedCoproduct_laurentRightNovikov_iff α β).mp
        (by simpa only [dualCompletedCoproduct_laurentRightNovikov] using hL.2.2.1)
    have hc1 := laurent_compat1_extract precMap succMap α β hL.2.2.2.1
    have hc2 := laurent_compat2_extract precMap succMap α β hL.2.2.2.2
    have hR8 (a b : A) : lfdRes8 precMap succMap α β a b = 0 := by
      have H := hc1 a b 0 2 (-1) (-2) (by omega)
      rw [show (-(((0 : ℤ) : k) * (((-1 : ℤ) : k) + 2))) = 0 by norm_num,
          show (-(((0 : ℤ) : k) * (((-2 : ℤ) : k) + 2))) = 0 by norm_num,
          show (-(((2 : ℤ) : k) * (((-1 : ℤ) : k) + 2))) = -2 by norm_num,
          show (-(((2 : ℤ) : k) * (((-2 : ℤ) : k) + 2))) = 0 by norm_num,
          show (-(((0 : ℤ) : k) * ((2 : ℤ) : k))) = 0 by norm_num,
          show ((((-1 : ℤ) : k) + 2) * (((-2 : ℤ) : k) + 2)) = 0 by norm_num] at H
      simp only [zero_smul, zero_add, add_zero, smul_neg, neg_smul, neg_neg, neg_zero] at H
      exact eq_zero_of_smul_eq_zero (by norm_num) H
    have hR7 (a b : A) : lfdRes7 precMap succMap α β a b = 0 := by
      have H := hc1 a b (-1) 2 (-2) (-2) (by omega)
      rw [hR8 a b,
          show (-(((-1 : ℤ) : k) * (((-2 : ℤ) : k) + 2))) = 0 by norm_num,
          show (-(((2 : ℤ) : k) * (((-2 : ℤ) : k) + 2))) = 0 by norm_num,
          show (-(((-1 : ℤ) : k) * ((2 : ℤ) : k))) = 2 by norm_num,
          show ((((-2 : ℤ) : k) + 2) * (((-2 : ℤ) : k) + 2)) = 0 by norm_num] at H
      simp only [zero_smul, smul_zero, map_zero, zero_add, add_zero, sub_zero, neg_zero,
        smul_neg] at H
      exact eq_zero_of_smul_eq_zero (by norm_num) (neg_eq_zero.mp H)
    have hR3 (a b : A) : lfdRes3 precMap succMap α β a b = 0 := by
      have H := hc1 a b 1 (-1) (-3) (-2) (by omega)
      rw [hR7 a b, hR8 a b,
          show (-(((1 : ℤ) : k) * (((-3 : ℤ) : k) + 2))) = 1 by norm_num,
          show (-(((1 : ℤ) : k) * (((-2 : ℤ) : k) + 2))) = 0 by norm_num,
          show (-(((-1 : ℤ) : k) * (((-3 : ℤ) : k) + 2))) = -1 by norm_num,
          show (-(((-1 : ℤ) : k) * (((-2 : ℤ) : k) + 2))) = 0 by norm_num,
          show (-(((1 : ℤ) : k) * ((-1 : ℤ) : k))) = 1 by norm_num,
          show ((((-3 : ℤ) : k) + 2) * (((-2 : ℤ) : k) + 2)) = 0 by norm_num] at H
      simpa only [zero_smul, one_smul, smul_zero, add_zero, sub_zero, map_zero, neg_zero] using H
    have hR4 (a b : A) : lfdRes4 precMap α β a b = 0 := by
      have H := hc1 a b 0 (-1) (-3) (-3) (by omega)
      rw [hR7 a b, hR8 a b,
          show (-(((0 : ℤ) : k) * (((-3 : ℤ) : k) + 2))) = 0 by norm_num,
          show (-(((-1 : ℤ) : k) * (((-3 : ℤ) : k) + 2))) = -1 by norm_num,
          show (-(((0 : ℤ) : k) * ((-1 : ℤ) : k))) = 0 by norm_num,
          show ((((-3 : ℤ) : k) + 2) * (((-3 : ℤ) : k) + 2)) = 1 by norm_num] at H
      simpa only [zero_smul, one_smul, smul_zero, zero_add, add_zero, sub_zero, map_zero,
        neg_zero] using H
    have hR5 (a b : A) : lfdRes5 precMap succMap α β a b = 0 := by
      have H := hc2 a b 0 0 (-4) (-1) (by omega)
      rw [show (-(((0 : ℤ) : k) * (((-4 : ℤ) : k) + 2))) = 0 by norm_num,
          show (-(((0 : ℤ) : k) * (((-1 : ℤ) : k) + 2))) = 0 by norm_num,
          show (-(((0 : ℤ) : k) * ((0 : ℤ) : k))) = 0 by norm_num,
          show ((((-4 : ℤ) : k) + 2) * (((-1 : ℤ) : k) + 2)) = -2 by norm_num] at H
      simp only [zero_smul, zero_add] at H
      exact eq_zero_of_smul_eq_zero (by norm_num) H
    have hR6 (a b : A) : lfdRes6 precMap succMap α β a b = 0 := by
      have H := hc2 a b 2 0 (-2) (-1) (by omega)
      rw [hR5 a b,
          show (-(((2 : ℤ) : k) * (((-2 : ℤ) : k) + 2))) = 0 by norm_num,
          show (-(((2 : ℤ) : k) * (((-1 : ℤ) : k) + 2))) = -2 by norm_num,
          show (-(((0 : ℤ) : k) * (((-2 : ℤ) : k) + 2))) = 0 by norm_num,
          show (-(((0 : ℤ) : k) * (((-1 : ℤ) : k) + 2))) = 0 by norm_num,
          show (-(((2 : ℤ) : k) * ((0 : ℤ) : k))) = 0 by norm_num,
          show ((((-2 : ℤ) : k) + 2) * (((-1 : ℤ) : k) + 2)) = 0 by norm_num] at H
      simp only [zero_smul, zero_add, add_zero, smul_neg, neg_smul, neg_neg] at H
      exact eq_zero_of_smul_eq_zero (by norm_num) H
    have hR1 (a b : A) : lfdRes1 precMap succMap α β a b = 0 := by
      have H := hc2 a b 1 0 (-3) (-1) (by omega)
      rw [hR5 a b, hR6 a b,
          show (-(((1 : ℤ) : k) * (((-3 : ℤ) : k) + 2))) = 1 by norm_num,
          show (-(((1 : ℤ) : k) * (((-1 : ℤ) : k) + 2))) = -1 by norm_num,
          show (-(((0 : ℤ) : k) * (((-3 : ℤ) : k) + 2))) = 0 by norm_num,
          show (-(((0 : ℤ) : k) * (((-1 : ℤ) : k) + 2))) = 0 by norm_num,
          show (-(((1 : ℤ) : k) * ((0 : ℤ) : k))) = 0 by norm_num,
          show ((((-3 : ℤ) : k) + 2) * (((-1 : ℤ) : k) + 2)) = -1 by norm_num] at H
      simpa only [zero_smul, one_smul, smul_zero, add_zero, sub_zero, neg_zero] using H
    have hR2 (a b : A) : lfdRes2 precMap succMap α a b = 0 := by
      have H := hc2 a b 1 1 (-2) (-1) (by omega)
      rw [hR1 a b, hR1 b a, hR5 a b, hR6 a b, hR6 b a,
          show (-(((1 : ℤ) : k) * (((-2 : ℤ) : k) + 2))) = 0 by norm_num,
          show (-(((1 : ℤ) : k) * (((-1 : ℤ) : k) + 2))) = -1 by norm_num,
          show (-(((1 : ℤ) : k) * ((1 : ℤ) : k))) = -1 by norm_num,
          show ((((-2 : ℤ) : k) + 2) * (((-1 : ℤ) : k) + 2)) = 0 by norm_num] at H
      simpa only [zero_smul, smul_zero, zero_add, add_zero, sub_zero, neg_zero, smul_neg,
        neg_smul, one_smul, neg_neg] using H
    exact ⟨hpair, hco, fun a b ↦ eq_of_sub_eq_zero (hR1 a b),
      fun a b ↦ eq_of_sub_eq_zero (hR2 a b), fun a b ↦ eq_of_sub_eq_zero (hR3 a b),
      fun a b ↦ eq_of_sub_eq_zero (hR4 a b), fun a b ↦ eq_of_sub_eq_zero (hR5 a b),
      fun a b ↦ eq_of_sub_eq_zero (hR6 a b), fun a b ↦ eq_of_sub_eq_zero (hR7 a b),
      fun a b ↦ eq_of_sub_eq_zero (hR8 a b)⟩
  · obtain ⟨hleft, hgrad⟩ :=
      (isGradedPreLie_inducedPreLieMul_laurentRightNovikov_iff precMap succMap).mpr hP
    have hco := isCompletedPreLieCoalgebra_inducedCompletedCoproduct_of_coalgebra hA.1
      (isCompletedRightNovikovCoalgebra_dualCompletedCoproduct hB)
    have h1 := compat1_induced_of_lfd precMap succMap α β hB
      (fun a b ↦ sub_eq_zero.mpr (hA.2.2.2.1 a b)) (fun a b ↦ sub_eq_zero.mpr (hA.2.2.2.2.1 a b))
      (fun a b ↦ sub_eq_zero.mpr (hA.2.2.2.2.2.2.2.1 a b))
      (fun a b ↦ sub_eq_zero.mpr (hA.2.2.2.2.2.2.2.2 a b))
    have h2 := compat2_induced_of_lfd precMap succMap α β hB
      (fun a b ↦ sub_eq_zero.mpr (hA.2.1 a b)) (fun a b ↦ sub_eq_zero.mpr (hA.2.2.1 a b))
      (fun a b ↦ sub_eq_zero.mpr (hA.2.2.2.2.2.1 a b))
      (fun a b ↦ sub_eq_zero.mpr (hA.2.2.2.2.2.2.1 a b))
    exact ⟨hleft, hgrad, hco, h1, h2⟩
end LaurentConverseMaps

section LaurentConverseBundled
variable {k A : Type*} [Field k] [CharZero k] [PreNovikovRing A] [PreNovikovAlgebra k A]

/-- Bundled Laurent `iff` characterization of bialgebra affinization: for any
`PreNovikovAlgebra k A` over a characteristic-zero field `k`,
`(InducedPreLieRightNovikov k A (LaurentRightNovikov k), inducedPreLieCompletedCoproduct ...)`
is a completed pre-Lie bialgebra if and only if `(A, α, β)` is a pre-Novikov bialgebra. -/
theorem isCompletedPreLieBialgebra_laurentRightNovikov_iff (α β : A →ₗ[k] A ⊗[k] A) :
    IsCompletedPreLieBialgebra (inducedPreLieGrading k A (laurentRightNovikovGrading k))
        (inducedPreLieCompletedCoproduct k A α β (laurentRightNovikovCompletedCoproduct k)) ↔
      IsPreNovikovBialgebra α β := by
  rw [isCompletedPreLieBialgebra_induced_iff_maps,
    ← isPreNovikovBialgebraMaps_precBilin_succBilin α β]
  exact isCompletedPreLieBialgebraMaps_laurentRightNovikov_iff (precBilin k A) (succBilin k A) α β
end LaurentConverseBundled
end LaurentConverse

/-! ### 6. Two-Dimensional Pre-Lie Bialgebra Examples -/

section Examples
variable (k : Type*) [Field k]

/-- Infinite-dimensional Laurent bialgebra witness:
`InducedPreLieRightNovikov k (TwoDimPreNovikov k) (LaurentRightNovikov k)` equipped with
`inducedPreLieCompletedCoproduct` from `TwoDimPreNovikov k` and `LaurentRightNovikov k` is a
completed pre-Lie bialgebra. -/
theorem isCompletedPreLieBialgebra_twoDim_laurentRightNovikov :
    IsCompletedPreLieBialgebra
      (inducedPreLieGrading k (TwoDimPreNovikov k) (laurentRightNovikovGrading k))
      (inducedPreLieCompletedCoproduct k (TwoDimPreNovikov k) (twoDimAlpha k) (twoDimBeta k)
        (dualCompletedCoproduct (laurentRightNovikovGrading k) (laurentRightNovikovBilinForm k)
          (isQuadraticGradedRightNovikov_laurentRightNovikov k))) :=
  isCompletedPreLieBialgebra_induced (isPreNovikovBialgebra_twoDim k)
    (isQuadraticGradedRightNovikov_laurentRightNovikov k)

section Example1Formulas
local notation "e₁" => TwoDimPreNovikov.e₁ k
local notation "e₂" => TwoDimPreNovikov.e₂ k
local notation "T" => LaurentRightNovikov.T k
local notation "ι" => LinearMap.toBilinAlg
  (inducedPreLieMulRightNovikov k (TwoDimPreNovikov k) (LaurentRightNovikov k))

theorem twoDim_laurent_mul_e₁_e₁ (i j : ℤ) :
    ι (e₁ ⊗ₜ[k] T i) * ι (e₁ ⊗ₜ[k] T j) = -(j • ι (e₁ ⊗ₜ[k] T (i + j - 1))) := by
  change ι (inducedPreLieMulRightNovikov k _ _ (e₁ ⊗ₜ[k] T i) (e₁ ⊗ₜ[k] T j)) = _
  rw [inducedPreLieMulRightNovikov_tmul, TwoDimPreNovikov.succ_eq_zero, zero_tmul, zero_sub,
    LaurentRightNovikov.T_mul_T, show prec e₁ e₁ = e₁ by ext <;> simp,
    ← Int.cast_smul_eq_zsmul k j, tmul_smul, map_neg, map_smul, Int.cast_smul_eq_zsmul,
    add_comm j i]

theorem twoDim_laurent_mul_e₁_e₂ (i j : ℤ) :
    ι (e₁ ⊗ₜ[k] T i) * ι (e₂ ⊗ₜ[k] T j) = -(j • ι (e₂ ⊗ₜ[k] T (i + j - 1))) := by
  change ι (inducedPreLieMulRightNovikov k _ _ (e₁ ⊗ₜ[k] T i) (e₂ ⊗ₜ[k] T j)) = _
  rw [inducedPreLieMulRightNovikov_tmul, TwoDimPreNovikov.succ_eq_zero, zero_tmul, zero_sub,
    LaurentRightNovikov.T_mul_T, show prec e₂ e₁ = e₂ by ext <;> simp,
    ← Int.cast_smul_eq_zsmul k j, tmul_smul, map_neg, map_smul, Int.cast_smul_eq_zsmul,
    add_comm j i]

theorem twoDim_laurent_mul_e₂_e₁ (i j : ℤ) :
    ι (e₂ ⊗ₜ[k] T i) * ι (e₁ ⊗ₜ[k] T j) = -(j • ι (e₂ ⊗ₜ[k] T (i + j - 1))) := by
  change ι (inducedPreLieMulRightNovikov k _ _ (e₂ ⊗ₜ[k] T i) (e₁ ⊗ₜ[k] T j)) = _
  rw [inducedPreLieMulRightNovikov_tmul, TwoDimPreNovikov.succ_eq_zero, zero_tmul, zero_sub,
    LaurentRightNovikov.T_mul_T, show prec e₁ e₂ = e₂ by ext <;> simp,
    ← Int.cast_smul_eq_zsmul k j, tmul_smul, map_neg, map_smul, Int.cast_smul_eq_zsmul,
    add_comm j i]

theorem twoDim_laurent_mul_e₂_e₂ (i j : ℤ) :
    ι (e₂ ⊗ₜ[k] T i) * ι (e₂ ⊗ₜ[k] T j) = 0 := by
  change ι (inducedPreLieMulRightNovikov k _ _ (e₂ ⊗ₜ[k] T i) (e₂ ⊗ₜ[k] T j)) = 0
  rw [inducedPreLieMulRightNovikov_tmul, TwoDimPreNovikov.succ_eq_zero, zero_tmul, zero_sub,
    show prec e₂ e₂ = 0 by ext <;> simp, zero_tmul, neg_zero, map_zero]

theorem twoDim_laurent_coproduct_e₂ (m : ℤ) :
    inducedPreLieCompletedCoproduct k (TwoDimPreNovikov k) (twoDimAlpha k) (twoDimBeta k)
      (laurentRightNovikovCompletedCoproduct k) (ι (e₂ ⊗ₜ[k] T m)) = 0 := by
  simp only [inducedPreLieCompletedCoproduct, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, inducedCompletedCoproduct_tmul, twoDimBeta_apply,
    twoDimAlpha_apply, TwoDimPreNovikov.e₂_fst, zero_smul, neg_zero, map_zero,
    LinearMap.zero_apply, sub_self]

theorem twoDim_laurent_coproduct_e₁ (m : ℤ) :
    inducedCompletedCoproduct (twoDimAlpha k) (twoDimBeta k)
        (laurentRightNovikovCompletedCoproduct k) (laurentRightNovikovCompletedCoproduct k)
        (e₁ ⊗ₜ[k] T m) =
      -(bullet2 (TwoDimPreNovikov k) (laurentRightNovikovGrading k) (e₂ ⊗ₜ[k] e₂)
        (laurentRightNovikovCompletedCoproduct k (T m) +
          completedFlip k (laurentRightNovikovGrading k) (laurentRightNovikovGrading k)
            (laurentRightNovikovCompletedCoproduct k (T m)))) := by
  simp only [inducedCompletedCoproduct_tmul, twoDimBeta_apply, twoDimAlpha_apply,
    TwoDimPreNovikov.e₁_fst, one_smul, TensorProduct.comm_tmul, map_neg, map_add,
    LinearMap.neg_apply]
  abel
end Example1Formulas

/-- Canonical `k`-linear equivalence `tensorGrading A (trivialGrading k B) 0 ≃ₗ[k] A ⊗[k] B`. -/
def tensorGradingTrivialZeroEquiv (A B : Type*) [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] :
    tensorGrading A (trivialGrading k B) 0 ≃ₗ[k] A ⊗[k] B :=
  (tensorGradingPieceEquiv A (trivialGrading k B) 0).symm ≪≫ₗ
    TensorProduct.congr (LinearEquiv.refl k A) (trivialGradingPieceZeroEquiv k B).symm

@[simp] theorem val_tensorGradingTrivialZeroEquiv {A B : Type*} [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] (w : tensorGrading A (trivialGrading k B) 0) :
    tensorGradingTrivialZeroEquiv k A B w = w.val := by
  obtain ⟨u, rfl⟩ := (tensorGradingPieceEquiv A (trivialGrading k B) 0).surjective w
  simp only [tensorGradingTrivialZeroEquiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  induction u using TensorProduct.inductionOn with
  | tmul a b => rfl
  | add _ _ ih₁ ih₂ => simp only [map_add, Submodule.coe_add, ih₁, ih₂]

/-- Explicit ordinary coproduct on `InducedPreLieRightNovikov k (TwoDimPreNovikov k)
(TwoDimQuadRightNovikov k)`. -/
noncomputable def twoDimQuadInducedCoproduct :
    InducedPreLieRightNovikov k (TwoDimPreNovikov k) (TwoDimQuadRightNovikov k) →ₗ[k]
      InducedPreLieRightNovikov k (TwoDimPreNovikov k) (TwoDimQuadRightNovikov k) ⊗[k]
      InducedPreLieRightNovikov k (TwoDimPreNovikov k) (TwoDimQuadRightNovikov k) :=
  let A₀ := TwoDimPreNovikov k
  let B₀ := TwoDimQuadRightNovikov k
  let ι := LinearMap.toBilinAlg (inducedPreLieMulRightNovikov k A₀ B₀)
  let e0 := tensorGradingTrivialZeroEquiv k A₀ B₀ ≪≫ₗ ι
  (TensorProduct.congr e0 e0).toLinearMap ∘ₗ completedEntry 0 0 ∘ₗ
    inducedCompletedCoproduct (twoDimAlpha k) (twoDimBeta k)
      (trivialCompletedCoproduct (twoDimQuadCoproduct k))
      (trivialCompletedCoproduct (twoDimQuadCoproduct k)) ∘ₗ
    ι.symm.toLinearMap

private theorem congr_tensorGradingTrivialZeroEquiv_bullet2
    (A B : Type*) [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    (u : A ⊗[k] A) (v : B ⊗[k] B) :
    (TensorProduct.congr (tensorGradingTrivialZeroEquiv k A B)
      (tensorGradingTrivialZeroEquiv k A B))
      (bullet2 A (trivialGrading k B) u ((completedTensorTrivialEquiv k B).symm v) 0 0) =
      TensorProduct.tensorTensorTensorComm k A A B B (u ⊗ₜ[k] v) := by
  rw [bullet2_apply, completedTensorTrivialEquiv_symm_apply]
  induction u using TensorProduct.inductionOn with
  | tmul a₁ a₂ =>
    induction v using TensorProduct.inductionOn with
    | tmul b₁ b₂ =>
      simp only [TensorProduct.congr_tmul, bullet2PieceEquiv_tmul, tensorGradingTrivialZeroEquiv,
        LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, LinearEquiv.refl_apply,
        TensorProduct.tensorTensorTensorComm_tmul]
    | add _ _ ih₁ ih₂ => simp only [tmul_add, map_add, ih₁, ih₂]
  | add _ _ ih₁ ih₂ => simp only [add_tmul, map_add, ih₁, ih₂]

/-- Four-dimensional pre-Lie bialgebra witness:
`InducedPreLieRightNovikov k (TwoDimPreNovikov k) (TwoDimQuadRightNovikov k)` with
`twoDimQuadInducedCoproduct k` is an ordinary pre-Lie bialgebra. -/
theorem isPreLieBialgebra_twoDim_twoDimQuad :
    IsPreLieBialgebra (twoDimQuadInducedCoproduct k) := by
  let A₀ := TwoDimPreNovikov k; let B₀ := TwoDimQuadRightNovikov k
  let L := InducedPreLieRightNovikov k A₀ B₀
  let ℬ := trivialGrading k B₀
  let ℒ := inducedPreLieGrading k A₀ ℬ
  have hℒ : ℒ = trivialGrading k L := by
    ext i w; by_cases hi : i = 0
    · subst hi; simp only [ℒ, ℬ, trivialGrading_zero, Submodule.mem_top, iff_true,
        mem_inducedPreLieGrading_iff]
      induction w.val using TensorProduct.inductionOn with
      | tmul a x => exact tmul_mem_tensorGrading A₀ ℬ a Submodule.mem_top
      | add _ _ ih₁ ih₂ => exact Submodule.add_mem _ ih₁ ih₂
    · simp only [ℒ, ℬ, trivialGrading_of_ne k _ hi, Submodule.mem_bot, mem_inducedPreLieGrading_iff]
      refine ⟨fun ht ↦ ?_, fun hw ↦ by rw [hw]; exact (tensorGrading A₀ ℬ i).zero_mem⟩
      obtain ⟨u, hu⟩ := (tensorGradingPieceEquiv A₀ ℬ i).surjective ⟨w.val, ht⟩
      have hu0 : u = 0 := by
        clear hu
        have := subsingleton_trivialGrading_of_ne (R := k) (B := B₀) hi
        induction u using TensorProduct.inductionOn with
        | tmul a x => rw [Subsingleton.elim x 0, tmul_zero]
        | add _ _ ih₁ ih₂ => rw [ih₁, ih₂, add_zero]
      exact LinearMap.BilinAlg.ext (congrArg Subtype.val (hu.symm.trans (by rw [hu0, map_zero])))
  have hcomp := isCompletedPreLieBialgebra_induced (isPreNovikovBialgebra_twoDim k)
    ((isQuadraticGradedRightNovikov_trivialGrading_iff (twoDimQuadBilinForm k)).mpr
      (isQuadraticRightNovikov_twoDimQuadBilinForm k))
  rw [isCompletedPreLieBialgebra_iff_maps] at hcomp
  let ePiece (i : ℤ) : ℒ i ≃ₗ[k] trivialGrading k L i :=
    LinearEquiv.ofEq (ℒ i) (trivialGrading k L i) (congrFun hℒ i)
  have htrans := (isCompletedPreLieBialgebra_transport_equiv (LinearEquiv.refl k L) ePiece
    (fun _ _ ↦ rfl) (LinearMap.mul k L) (LinearMap.mul k L) (fun _ _ ↦ rfl)
    (inducedPreLieCompletedCoproduct k A₀ (twoDimAlpha k) (twoDimBeta k)
      (dualCompletedCoproduct ℬ (twoDimQuadBilinForm k)
        ((isQuadraticGradedRightNovikov_trivialGrading_iff _).mpr
          (isQuadraticRightNovikov_twoDimQuadBilinForm k))))).mpr hcomp
  rw [← isCompletedPreLieBialgebra_iff_maps] at htrans
  have htriv : (completedTensorCongr ePiece).toLinearMap ∘ₗ
      inducedPreLieCompletedCoproduct k A₀ (twoDimAlpha k) (twoDimBeta k)
        (dualCompletedCoproduct ℬ (twoDimQuadBilinForm k)
          ((isQuadraticGradedRightNovikov_trivialGrading_iff _).mpr
            (isQuadraticRightNovikov_twoDimQuadBilinForm k))) ∘ₗ
      (LinearEquiv.refl k L).symm.toLinearMap =
      trivialCompletedCoproduct (twoDimQuadInducedCoproduct k) := by
    rw [dualCompletedCoproduct_twoDimQuad]
    refine LinearMap.ext fun w ↦ funext₂ fun p q ↦ ?_
    obtain rfl | hp := eq_or_ne p 0; swap
    · have := subsingleton_trivialGrading_of_ne (R := k) (B := L) hp; exact Subsingleton.elim _ _
    obtain rfl | hq := eq_or_ne q 0; swap
    · have := subsingleton_trivialGrading_of_ne (R := k) (B := L) hq; exact Subsingleton.elim _ _
    dsimp only [A₀, B₀, ℬ, ℒ, inducedPreLieCompletedCoproduct, twoDimQuadInducedCoproduct]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.refl_symm,
      LinearEquiv.refl_apply, completedTensorCongr_apply,
      trivialCompletedCoproduct_apply, completedTensorTrivialEquiv_symm_apply,
      completedEntry_apply]
    generalize (inducedCompletedCoproduct (twoDimAlpha k) (twoDimBeta k)
      (trivialCompletedCoproduct (twoDimQuadCoproduct k))
      (trivialCompletedCoproduct (twoDimQuadCoproduct k))
      ((LinearMap.toBilinAlg
        (inducedPreLieMulRightNovikov k (TwoDimPreNovikov k) (TwoDimQuadRightNovikov k))).symm w))
      0 0 = t00
    induction t00 using TensorProduct.inductionOn with
    | tmul u v =>
      simp only [TensorProduct.congr_tmul, LinearEquiv.trans_apply,
        val_tensorGradingTrivialZeroEquiv]
      exact congrArg₂ (· ⊗ₜ[k] ·) (Subtype.ext rfl) (Subtype.ext rfl)
    | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  rw [htriv, isCompletedPreLieBialgebra_trivialGrading_iff] at htrans; exact htrans

section Example2Formulas
local notation "e₁" => TwoDimPreNovikov.e₁ k
local notation "e₂" => TwoDimPreNovikov.e₂ k
local notation "x₀" => TwoDimQuadRightNovikov.xBasis k
local notation "y₀" => TwoDimQuadRightNovikov.yBasis k
local notation "ι" => LinearMap.toBilinAlg
  (inducedPreLieMulRightNovikov k (TwoDimPreNovikov k) (TwoDimQuadRightNovikov k))

theorem twoDim_quad_mul_e₁y_e₁y : ι (e₁ ⊗ₜ[k] y₀) * ι (e₁ ⊗ₜ[k] y₀) = -ι (e₁ ⊗ₜ[k] y₀) := by
  change ι (inducedPreLieMulRightNovikov k _ _ (e₁ ⊗ₜ[k] y₀) (e₁ ⊗ₜ[k] y₀)) = _
  simp [show prec e₁ e₁ = e₁ by ext <;> simp]

theorem twoDim_quad_mul_e₁x_e₁y : ι (e₁ ⊗ₜ[k] x₀) * ι (e₁ ⊗ₜ[k] y₀) = -ι (e₁ ⊗ₜ[k] x₀) := by
  change ι (inducedPreLieMulRightNovikov k _ _ (e₁ ⊗ₜ[k] x₀) (e₁ ⊗ₜ[k] y₀)) = _
  simp [show prec e₁ e₁ = e₁ by ext <;> simp]

theorem twoDim_quad_mul_e₁x_e₂y : ι (e₁ ⊗ₜ[k] x₀) * ι (e₂ ⊗ₜ[k] y₀) = -ι (e₂ ⊗ₜ[k] x₀) := by
  change ι (inducedPreLieMulRightNovikov k _ _ (e₁ ⊗ₜ[k] x₀) (e₂ ⊗ₜ[k] y₀)) = _
  simp [show prec e₂ e₁ = e₂ by ext <;> simp]

theorem twoDim_quad_mul_e₂x_e₁y : ι (e₂ ⊗ₜ[k] x₀) * ι (e₁ ⊗ₜ[k] y₀) = -ι (e₂ ⊗ₜ[k] x₀) := by
  change ι (inducedPreLieMulRightNovikov k _ _ (e₂ ⊗ₜ[k] x₀) (e₁ ⊗ₜ[k] y₀)) = _
  simp [show prec e₁ e₂ = e₂ by ext <;> simp]

theorem twoDim_quad_mul_e₁y_e₁x :
    ι (e₁ ⊗ₜ[k] y₀) * ι (e₁ ⊗ₜ[k] x₀) = (2 : k) • ι (e₁ ⊗ₜ[k] x₀) := by
  change ι (inducedPreLieMulRightNovikov k _ _ (e₁ ⊗ₜ[k] y₀) (e₁ ⊗ₜ[k] x₀)) = _
  simp [show prec e₁ e₁ = e₁ by ext <;> simp, tmul_neg, tmul_smul]

theorem twoDim_quad_mul_e₁y_e₂x :
    ι (e₁ ⊗ₜ[k] y₀) * ι (e₂ ⊗ₜ[k] x₀) = (2 : k) • ι (e₂ ⊗ₜ[k] x₀) := by
  change ι (inducedPreLieMulRightNovikov k _ _ (e₁ ⊗ₜ[k] y₀) (e₂ ⊗ₜ[k] x₀)) = _
  simp [show prec e₂ e₁ = e₂ by ext <;> simp, tmul_neg, tmul_smul]

theorem twoDim_quad_mul_e₂y_e₁x :
    ι (e₂ ⊗ₜ[k] y₀) * ι (e₁ ⊗ₜ[k] x₀) = (2 : k) • ι (e₂ ⊗ₜ[k] x₀) := by
  change ι (inducedPreLieMulRightNovikov k _ _ (e₂ ⊗ₜ[k] y₀) (e₁ ⊗ₜ[k] x₀)) = _
  simp [show prec e₁ e₂ = e₂ by ext <;> simp, tmul_neg, tmul_smul]

theorem twoDim_quad_mul_e₁y_e₂y : ι (e₁ ⊗ₜ[k] y₀) * ι (e₂ ⊗ₜ[k] y₀) = -ι (e₂ ⊗ₜ[k] y₀) := by
  change ι (inducedPreLieMulRightNovikov k _ _ (e₁ ⊗ₜ[k] y₀) (e₂ ⊗ₜ[k] y₀)) = _
  simp [show prec e₂ e₁ = e₂ by ext <;> simp]

theorem twoDim_quad_mul_e₂y_e₁y : ι (e₂ ⊗ₜ[k] y₀) * ι (e₁ ⊗ₜ[k] y₀) = -ι (e₂ ⊗ₜ[k] y₀) := by
  change ι (inducedPreLieMulRightNovikov k _ _ (e₂ ⊗ₜ[k] y₀) (e₁ ⊗ₜ[k] y₀)) = _
  simp [show prec e₁ e₂ = e₂ by ext <;> simp]

private theorem completedFlip_completedTensorTrivialEquiv_symm
    (B : Type*) [AddCommGroup B] [Module k B] (v : B ⊗[k] B) :
    completedFlip k (trivialGrading k B) (trivialGrading k B)
      ((completedTensorTrivialEquiv k B).symm v) =
      (completedTensorTrivialEquiv k B).symm (TensorProduct.comm k B B v) := by
  ext i j
  obtain rfl | hi := eq_or_ne i 0; swap
  · have := subsingleton_trivialGrading_of_ne (R := k) (B := B) hi; exact Subsingleton.elim _ _
  obtain rfl | hj := eq_or_ne j 0; swap
  · have := subsingleton_trivialGrading_of_ne (R := k) (B := B) hj; exact Subsingleton.elim _ _
  simp only [completedFlip_apply, completedTensorTrivialEquiv_symm_apply]
  induction v using TensorProduct.inductionOn <;> simp_all

private theorem eval_twoDimQuad_bullet2 (u : TwoDimPreNovikov k ⊗[k] TwoDimPreNovikov k)
    (v : TwoDimQuadRightNovikov k ⊗[k] TwoDimQuadRightNovikov k) :
    (TensorProduct.congr
      (tensorGradingTrivialZeroEquiv k (TwoDimPreNovikov k) (TwoDimQuadRightNovikov k) ≪≫ₗ ι)
      (tensorGradingTrivialZeroEquiv k (TwoDimPreNovikov k) (TwoDimQuadRightNovikov k) ≪≫ₗ ι))
      (bullet2 (TwoDimPreNovikov k) (trivialGrading k (TwoDimQuadRightNovikov k)) u
        ((completedTensorTrivialEquiv k (TwoDimQuadRightNovikov k)).symm v) 0 0) =
      TensorProduct.map (LinearEquiv.toLinearMap ι) (LinearEquiv.toLinearMap ι)
        (TensorProduct.tensorTensorTensorComm k _ _ _ _ (u ⊗ₜ[k] v)) := by
  let e0 := tensorGradingTrivialZeroEquiv k (TwoDimPreNovikov k) (TwoDimQuadRightNovikov k) ≪≫ₗ ι
  let tz := tensorGradingTrivialZeroEquiv k (TwoDimPreNovikov k) (TwoDimQuadRightNovikov k)
  have hcongr : (TensorProduct.congr e0 e0).toLinearMap =
      TensorProduct.map (LinearEquiv.toLinearMap ι) (LinearEquiv.toLinearMap ι) ∘ₗ
        (TensorProduct.congr tz tz).toLinearMap := by
    ext a b; rfl
  exact (DFunLike.congr_fun hcongr _).trans
    (congrArg (TensorProduct.map (LinearEquiv.toLinearMap ι) (LinearEquiv.toLinearMap ι))
      (congr_tensorGradingTrivialZeroEquiv_bullet2 k _ _ u v))

theorem twoDim_quad_coproduct_e₁x :
    twoDimQuadInducedCoproduct k (ι (e₁ ⊗ₜ[k] x₀)) =
      -(2 : k) • (ι (e₂ ⊗ₜ[k] x₀) ⊗ₜ[k] ι (e₂ ⊗ₜ[k] x₀)) := by
  dsimp only [twoDimQuadInducedCoproduct]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    inducedCompletedCoproduct_tmul, twoDimBeta_apply, twoDimAlpha_apply, TwoDimPreNovikov.e₁_fst,
    one_smul, TensorProduct.comm_tmul, trivialCompletedCoproduct_apply, twoDimQuadCoproduct_xBasis,
    completedFlip_completedTensorTrivialEquiv_symm, completedEntry_apply, map_neg,
    LinearMap.neg_apply, map_sub, eval_twoDimQuad_bullet2, tensorTensorTensorComm_tmul,
    TensorProduct.map_tmul]
  rw [neg_smul, two_smul]
  abel

theorem twoDim_quad_coproduct_e₁y :
    twoDimQuadInducedCoproduct k (ι (e₁ ⊗ₜ[k] y₀)) =
      ι (e₂ ⊗ₜ[k] x₀) ⊗ₜ[k] ι (e₂ ⊗ₜ[k] y₀) + ι (e₂ ⊗ₜ[k] y₀) ⊗ₜ[k] ι (e₂ ⊗ₜ[k] x₀) := by
  dsimp only [twoDimQuadInducedCoproduct]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    inducedCompletedCoproduct_tmul, twoDimBeta_apply, twoDimAlpha_apply, TwoDimPreNovikov.e₁_fst,
    one_smul, TensorProduct.comm_tmul, trivialCompletedCoproduct_apply, twoDimQuadCoproduct_yBasis,
    completedFlip_completedTensorTrivialEquiv_symm, completedEntry_apply, map_neg,
    LinearMap.neg_apply, map_sub, map_smul, eval_twoDimQuad_bullet2, tensorTensorTensorComm_tmul,
    TensorProduct.map_tmul]
  rw [two_smul, two_smul]
  abel

theorem twoDim_quad_coproduct_e₂x : twoDimQuadInducedCoproduct k (ι (e₂ ⊗ₜ[k] x₀)) = 0 := by
  simp [twoDimQuadInducedCoproduct]

theorem twoDim_quad_coproduct_e₂y : twoDimQuadInducedCoproduct k (ι (e₂ ⊗ₜ[k] y₀)) = 0 := by
  simp [twoDimQuadInducedCoproduct]
end Example2Formulas
end Examples

end Papers.arxiv_2507_00492
