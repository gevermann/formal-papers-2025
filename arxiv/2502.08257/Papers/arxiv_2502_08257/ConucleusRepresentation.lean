module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimiliano Carrara, Michele Pra Baldi,
   "The external version of a subclassical logic", arXiv:2502.08257,
   https://arxiv.org/abs/2502.08257v1, DOI: https://doi.org/10.1017/s1755020325100993. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_08257.BooleanSkeleton
public import PaperLib.Logic.AlgebraicLogic.Czelakowski

/-!
# Conucleus Representation, External Algebraizability, and Separation

Formalization of Fact 4.5, Lemma 4.6, external algebraizability (`Alg(Lᵉ) = ISP(Aᵉ)`),
Theorem 4.7 (representation via complete Boolean conuclei), and Corollary 4.8 (separation `(Sep)`)
from Massimiliano Carrara and Michele Pra Baldi, *The external version of a subclassical logic*
(`arXiv:2502.08257v1`).

## Main declarations

- `reductSubstructure`, `reductEquiv`, `semDeltaOne_eq_truthSup_boolSkeleton`,
  `boolean_conucleus_of_equiv`, `conucleus_eq_deltaOneOp_of_complete_boolean`:
  join characterization and isomorphic pullback of complete Boolean conuclei.
- `extImp`, `semExtImp`, `tauExtOne`, `tauExtHalf`, `rhoExt`, `externalLogic_isAlgebraizable`,
  `algClass_externalLogic_eq_classISP`: algebraizability of `Lᵉ` and `Alg(Lᵉ) = ISP(Aᵉ)`.
- `admitsExternalStructure_iff_admitsCompleteBooleanConucleus`,
  `admitsExternalStructure_iff_admitsCompleteBooleanConucleus_of_mem_algClass`,
  `quasieqSep`, `separating_of_complete_boolean_conucleus`,
  `separating_of_admitsCompleteBooleanConucleus`: representation theorem and `(Sep)`.

## Source correspondence

- `\label{fact: boolean elements invariant conuncleus}`, `\label{lemma: delta is join of booleans}`:
  `boolean_conucleus_of_equiv`, `semDeltaOne_eq_truthSup_boolSkeleton`.
- `\label{thm: external version is algebraizable}`: `externalLogic_isAlgebraizable`,
  `algClass_externalLogic_eq_classISP`.
- `\label{thm: representation via conunclei}`:
  `admitsExternalStructure_iff_admitsCompleteBooleanConucleus`,
  `admitsExternalStructure_iff_admitsCompleteBooleanConucleus_of_mem_algClass`.
- `\label{cor: on separting}`, `\label{quasieq sep}`: `quasieqSep`,
  `separating_of_complete_boolean_conucleus`, `separating_of_admitsCompleteBooleanConucleus`.
-/

public section

universe u v uV uV' w w' w₁

namespace Papers.arxiv_2502_08257

open FirstOrder Language LogicalMatrix
open CategoryTheory (Bundled)

section Fact45AndLemma46

variable {L : Language.{u, v}} (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
  (hM : IsSubclassicalMatrix g M)

/-- Restrict an `(ExternalLang L)`-substructure `C ≤ I → externalMatrix M g hM` to `I → M`. -/
noncomputable def reductSubstructure {I : Type w'}
    (C : (ExternalLang L).Substructure (I → externalMatrix M g hM)) : L.Substructure (I → M) where
  carrier := {x : I → M | (fun i ↦ (externalToBase M g hM).symm (x i)) ∈ C}
  fun_mem f x hx := by
    have hmem := C.fun_mem (ExternalFunc.base f)
      (fun j i ↦ (externalToBase M g hM).symm (x j i)) hx
    have hfun : (fun i ↦ (externalToBase M g hM).symm (Structure.funMap f x i)) =
        Structure.funMap (L := ExternalLang L) (ExternalFunc.base f)
          (fun j i ↦ (externalToBase M g hM).symm (x j i)) := funext fun i ↦ by
      rw [pi_funMap_apply (L := L), externalToBase_symm_funMap,
        pi_funMap_apply (L := ExternalLang L)]
    rw [Set.mem_ofPred_eq, hfun]; exact hmem
theorem reductSubstructure_def {I : Type w'}
    (C : (ExternalLang L).Substructure (I → externalMatrix M g hM)) :
    (reductSubstructure M g hM C : Set (I → M)) =
      {x : I → M | (fun i ↦ (externalToBase M g hM).symm (x i)) ∈ C} := by rfl
@[simp, grind =] theorem mem_reductSubstructure_iff {I : Type w'}
    {C : (ExternalLang L).Substructure (I → externalMatrix M g hM)} {x : I → M} :
    x ∈ reductSubstructure M g hM C ↔
      (fun i ↦ (externalToBase M g hM).symm (x i)) ∈ C := by rfl

/-- Restrict `h : B ≃[ExternalLang L] C` along `externalIncl L`. -/
noncomputable def reductEquiv {I : Type w'}
    {C : (ExternalLang L).Substructure (I → externalMatrix M g hM)} {B : Type w₁} [L.Structure B]
    [(ExternalLang L).Structure B] [(externalIncl L).IsExpansionOn B]
    (h : B ≃[ExternalLang L] C) : B ≃[L] reductSubstructure M g hM C where
  toFun b := ⟨fun i ↦ externalToBase M g hM (((h b : C) : I → externalMatrix M g hM) i),
    by simp only [mem_reductSubstructure_iff, Equiv.symm_apply_apply]; exact (h b).2⟩
  invFun c := h.symm ⟨fun i ↦ (externalToBase M g hM).symm ((c : I → M) i),
    (mem_reductSubstructure_iff M g hM).mp c.2⟩
  left_inv b := by
    have hc : (⟨fun i ↦ (externalToBase M g hM).symm
        (externalToBase M g hM (((h b : C) : I → externalMatrix M g hM) i)),
        by simp only [Equiv.symm_apply_apply]; exact (h b).2⟩ : C) = h b :=
      Subtype.ext (funext fun i ↦ Equiv.symm_apply_apply _ _)
    change h.symm _ = b; rw [hc, h.symm_apply_apply]
  right_inv c := Subtype.ext (funext fun i ↦ by
    change externalToBase M g hM (((h (h.symm ⟨_, _⟩) : C) : I → externalMatrix M g hM) i) =
      (c : I → M) i
    rw [h.apply_symm_apply]; exact Equiv.apply_symm_apply _ _)
  map_fun' {n} f x := Subtype.ext (funext fun i ↦ by
    rw [← (externalIncl L).map_onFunction (M := B) f x, externalIncl_onFunction,
      h.map_fun (ExternalFunc.base f) x]
    change externalToBase M g hM ((C.subtype (Structure.funMap (L := ExternalLang L)
      (ExternalFunc.base f) (fun j ↦ h (x j)))) i) = _
    rw [HomClass.map_fun C.subtype, pi_funMap_apply, externalToBase_funMap_base]; rfl)
  map_rel' {n} r x := by
    rw [← (externalIncl L).map_onRelation (M := B) r x,
      ← h.map_rel ((externalIncl L).onRelation r) x]
    exact forall_congr' fun i ↦ externalToBase_relMap_iff M g hM r _
@[simp, grind =] theorem reductEquiv_apply_coe {I : Type w'}
    {C : (ExternalLang L).Substructure (I → externalMatrix M g hM)} {B : Type w₁} [L.Structure B]
    [(ExternalLang L).Structure B] [(externalIncl L).IsExpansionOn B]
    (h : B ≃[ExternalLang L] C) (b : B) (i : I) :
    ((reductEquiv M g hM h b : reductSubstructure M g hM C) : I → M) i =
      externalToBase M g hM (((h b : C) : I → externalMatrix M g hM) i) := by rfl

private lemma truthSup_externalMatrix {I : Type w'} (S : Set (I → externalMatrix M g hM)) :
    (fun i ↦ externalToBase M g hM (truthSup (externalMatrix M g hM) (externalClassicalHom g)
        (isSubclassicalMatrix_externalMatrix M g hM) S i)) =
      truthSup M g hM {x : I → M | (fun i ↦ (externalToBase M g hM).symm (x i)) ∈ S} := by
  let Me := externalMatrix M g hM; let ge := externalClassicalHom g
  let he := isSubclassicalMatrix_externalMatrix M g hM
  refine truthSup_eq_of_isLUB M g hM (fun s hs ↦ ?_) fun b hb ↦ ?_
  · have hs' : (fun i ↦ (externalToBase M g hM).symm (s i)) ∈ S := hs
    have h1 := (piTruthLE_externalMatrix_iff M g hM _ _).mp (piTruthLE_truthSup Me ge he hs')
    simpa only [Equiv.apply_symm_apply] using h1
  have hb' : ∀ s ∈ S, piTruthLE Me ge he I s (fun i ↦ (externalToBase M g hM).symm (b i)) :=
    fun s hs ↦ (piTruthLE_externalMatrix_iff M g hM _ _).mpr <| by
      simpa only [Equiv.apply_symm_apply] using hb (fun i ↦ externalToBase M g hM (s i))
        (by simp only [Set.mem_ofPred_eq, Equiv.symm_apply_apply]; exact hs)
  simpa only [Equiv.apply_symm_apply] using
    (piTruthLE_externalMatrix_iff M g hM _ _).mp (truthSup_piTruthLE Me ge he hb')
/-- On `I → externalMatrix M g hM`, `semDeltaOne a` lies in `boolSkeletonPower`. -/
theorem semDeltaOne_mem_boolSkeletonPower {I : Type w'} (a : I → externalMatrix M g hM) :
    semDeltaOne (L := L) a ∈ boolSkeletonPower (externalMatrix M g hM) (externalClassicalHom g)
      (isSubclassicalMatrix_externalMatrix M g hM) I := by
  let Me := externalMatrix M g hM; let ge := externalClassicalHom g
  let he := isSubclassicalMatrix_externalMatrix M g hM
  rw [mem_boolSkeletonPower_iff]; intro i; rw [pi_semDeltaOne]
  rcases eq_zeroVal_or_halfVal_or_oneVal Me ge he (a i) with ha | ha | ha <;> rw [ha]
  · exact Or.inl (semDeltaOne_zeroVal_externalMatrix M g hM)
  · exact Or.inl (semDeltaOne_halfVal_externalMatrix M g hM)
  · exact Or.inr (semDeltaOne_oneVal_externalMatrix M g hM)
/-- On `I → externalMatrix M g hM`, `semDeltaOne a ≼ a`. -/
theorem piTruthLE_semDeltaOne_self {I : Type w'} (a : I → externalMatrix M g hM) :
    piTruthLE (externalMatrix M g hM) (externalClassicalHom g)
      (isSubclassicalMatrix_externalMatrix M g hM) I (semDeltaOne (L := L) a) a := by
  let Me := externalMatrix M g hM; let ge := externalClassicalHom g
  let he := isSubclassicalMatrix_externalMatrix M g hM
  rw [piTruthLE_def]; intro i; rw [pi_semDeltaOne]
  rcases eq_zeroVal_or_halfVal_or_oneVal Me ge he (a i) with ha | ha | ha <;> rw [ha]
  · rw [semDeltaOne_zeroVal_externalMatrix]; exact truthLE_refl Me ge he _
  · rw [semDeltaOne_halfVal_externalMatrix]; exact zeroVal_truthLE Me ge he _
  · rw [semDeltaOne_oneVal_externalMatrix]; exact truthLE_refl Me ge he _
/-- Every Boolean tuple `b ≼ a` satisfies `b ≼ semDeltaOne a` in `I → externalMatrix M g hM`. -/
theorem piTruthLE_semDeltaOne_of_mem {I : Type w'} {a b : I → externalMatrix M g hM}
    (hb_bool : b ∈ boolSkeletonPower (externalMatrix M g hM) (externalClassicalHom g)
      (isSubclassicalMatrix_externalMatrix M g hM) I)
    (hb_le : piTruthLE (externalMatrix M g hM) (externalClassicalHom g)
      (isSubclassicalMatrix_externalMatrix M g hM) I b a) :
    piTruthLE (externalMatrix M g hM) (externalClassicalHom g)
      (isSubclassicalMatrix_externalMatrix M g hM) I b (semDeltaOne (L := L) a) := by
  let Me := externalMatrix M g hM; let ge := externalClassicalHom g
  let he := isSubclassicalMatrix_externalMatrix M g hM
  rw [mem_boolSkeletonPower_iff] at hb_bool; rw [piTruthLE_def] at hb_le ⊢
  intro i; rw [pi_semDeltaOne]
  rcases hb_bool i with h0 | h1
  · rw [h0]; exact zeroVal_truthLE Me ge he _
  · have ha1 : a i = oneVal Me ge he := (oneVal_truthLE_iff he).mp (h1 ▸ hb_le i)
    rw [h1, ha1, semDeltaOne_oneVal_externalMatrix]; exact truthLE_refl Me ge he _
/-- `Δ₁ a = ⋁^{(A^e)^I} {b ∈ 𝔅^{(A^e)^I} : b ≼ a}` on `I → externalMatrix M g hM`. -/
theorem semDeltaOne_eq_truthSup_boolSkeleton {I : Type w'} (a : I → externalMatrix M g hM) :
    semDeltaOne (L := L) a =
      truthSup (externalMatrix M g hM) (externalClassicalHom g)
        (isSubclassicalMatrix_externalMatrix M g hM)
        {b : I → externalMatrix M g hM |
          b ∈ boolSkeletonPower (externalMatrix M g hM) (externalClassicalHom g)
            (isSubclassicalMatrix_externalMatrix M g hM) I ∧
          piTruthLE (externalMatrix M g hM) (externalClassicalHom g)
            (isSubclassicalMatrix_externalMatrix M g hM) I b a} :=
  piTruthLE_antisymm (isSubclassicalMatrix_externalMatrix M g hM)
    (piTruthLE_truthSup _ _ _
      ⟨semDeltaOne_mem_boolSkeletonPower M g hM a, piTruthLE_semDeltaOne_self M g hM a⟩)
    (truthSup_piTruthLE _ _ _ fun _ ⟨hb1, hb2⟩ ↦ piTruthLE_semDeltaOne_of_mem M g hM hb1 hb2)
/-- `semDeltaOne` is a Boolean conucleus on any `C ≤ I → externalMatrix M g hM`. -/
theorem isBooleanConucleus_semDeltaOne {I : Type w'}
    (C : (ExternalLang L).Substructure (I → externalMatrix M g hM)) :
    IsBooleanConucleus (externalMatrix M g hM) (externalClassicalHom g)
      (isSubclassicalMatrix_externalMatrix M g hM)
      (Language.Equiv.refl (ExternalLang L) C) (fun c : C ↦ semDeltaOne (L := L) c) := by
  let Me := externalMatrix M g hM; let ge := externalClassicalHom g
  let he := isSubclassicalMatrix_externalMatrix M g hM; let _ := Classical.typeDecidableEq M
  rw [isBooleanConucleus_iff, isConucleus_iff]
  refine ⟨⟨fun a b hab ↦ ?_, fun a ↦ ?_, fun a b ↦ ?_, fun a ↦ ?_⟩, ?_⟩
  · rw [isoTruthLE_iff, piTruthLE_def] at hab ⊢; intro i
    simp only [Language.Equiv.refl_apply, coe_semDeltaOne, pi_semDeltaOne,
      truthLE_externalMatrix_iff, externalToBase_semDeltaOne] at hab ⊢
    exact deltaOneOp_truthLE_mono M g hM (hab i)
  · rw [isoTruthLE_iff, piTruthLE_def]; intro i; simp only [Language.Equiv.refl_apply,
      coe_semDeltaOne]
    exact (piTruthLE_def Me ge he _ _ _).mp (piTruthLE_semDeltaOne_self M g hM (a : I → Me)) i
  · rw [isoTruthLE_iff, piTruthLE_def]; intro i
    simp only [Language.Equiv.refl_apply, coe_semAnd, pi_semAnd, coe_semDeltaOne, pi_semDeltaOne,
      truthLE_externalMatrix_iff, externalToBase_semAnd, externalToBase_semDeltaOne]
    exact deltaOneOp_semAnd_truthLE M g hM _ _
  · apply Subtype.ext; funext i; simp only [coe_semDeltaOne, pi_semDeltaOne]
    rcases eq_zeroVal_or_halfVal_or_oneVal Me ge he ((a : I → Me) i) with ha | ha | ha <;> rw [ha]
    · rw [semDeltaOne_zeroVal_externalMatrix, semDeltaOne_zeroVal_externalMatrix]
    · rw [semDeltaOne_halfVal_externalMatrix, semDeltaOne_zeroVal_externalMatrix]
    · rw [semDeltaOne_oneVal_externalMatrix, semDeltaOne_oneVal_externalMatrix]
  · ext c; refine ⟨?_, fun hc ↦ ?_⟩
    · rintro ⟨d, rfl⟩; rw [mem_boolSkeleton_iff, mem_boolSkeletonPower_iff]; intro i
      simp only [Language.Equiv.refl_apply, coe_semDeltaOne]
      exact (mem_boolSkeletonPower_iff Me ge he).mp (semDeltaOne_mem_boolSkeletonPower M g hM _) i
    · rw [mem_boolSkeleton_iff, mem_boolSkeletonPower_iff] at hc
      simp only [Language.Equiv.refl_apply] at hc
      refine ⟨c, Subtype.ext (funext fun i ↦ ?_)⟩; rw [coe_semDeltaOne, pi_semDeltaOne]
      rcases hc i with h0 | h1
      · rw [h0, semDeltaOne_zeroVal_externalMatrix]
      · rw [h1, semDeltaOne_oneVal_externalMatrix]
/-- `semDeltaOne` is a complete conucleus on any `C ≤ I → externalMatrix M g hM`. -/
theorem isCompleteConucleus_semDeltaOne {I : Type w'}
    (C : (ExternalLang L).Substructure (I → externalMatrix M g hM)) :
    IsCompleteConucleus (externalMatrix M g hM) (externalClassicalHom g)
      (isSubclassicalMatrix_externalMatrix M g hM)
      (Language.Equiv.refl (ExternalLang L) C) (fun c : C ↦ semDeltaOne (L := L) c) := by
  rw [isCompleteConucleus_iff]; intro a; refine ⟨semDeltaOne (L := L) a, ⟨a, rfl⟩, ?_⟩
  simp only [Language.Equiv.refl_apply, coe_semDeltaOne]
  exact semDeltaOne_eq_truthSup_boolSkeleton M g hM (a : I → externalMatrix M g hM)
end Fact45AndLemma46
section Fact45AndLemma46Pullback
variable {L : Language.{u, v}} {M : L.LogicalMatrix.{u, v, w}} {g : classicalPropLang →ᴸ L}
  (hM : IsSubclassicalMatrix g M)

/-- Pulling back a Boolean conucleus along `h : B ≃[ExternalLang L] C` preserves Boolean
conuclearity. -/
theorem boolean_conucleus_of_equiv {I : Type w'}
    {C : (ExternalLang L).Substructure (I → externalMatrix M g hM)} {B : Type w₁} [L.Structure B]
    [(ExternalLang L).Structure B] [(externalIncl L).IsExpansionOn B]
    (h : B ≃[ExternalLang L] C) {σC : C → C}
    (hσC : IsBooleanConucleus (externalMatrix M g hM) (externalClassicalHom g)
      (isSubclassicalMatrix_externalMatrix M g hM) (Language.Equiv.refl (ExternalLang L) C) σC) :
    IsBooleanConucleus M g hM (reductEquiv M g hM h) (fun a ↦ h.symm (σC (h a))) := by
  let Me := externalMatrix M g hM; let ge := externalClassicalHom g
  let he := isSubclassicalMatrix_externalMatrix M g hM
  let σB : B → B := fun a ↦ h.symm (σC (h a))
  have hle : ∀ a b : B, isoTruthLE M g hM (reductEquiv M g hM h) a b ↔
      isoTruthLE Me ge he (Language.Equiv.refl (ExternalLang L) C) (h a) (h b) := fun a b ↦ by
    rw [isoTruthLE_iff, isoTruthLE_iff, piTruthLE_externalMatrix_iff]; rfl
  have hsk : ∀ a : B, a ∈ boolSkeleton M g hM (reductEquiv M g hM h) ↔
      h a ∈ boolSkeleton Me ge he (Language.Equiv.refl (ExternalLang L) C) := fun a ↦ by
    rw [mem_boolSkeleton_iff, mem_boolSkeleton_iff, mem_boolSkeletonPower_externalMatrix_iff]; rfl
  rw [isBooleanConucleus_iff, isConucleus_iff]
  refine ⟨⟨fun a b hab ↦ ?_, fun a ↦ ?_, fun a b ↦ ?_, fun a ↦ ?_⟩, ?_⟩
  · rw [hle] at hab ⊢; simpa only [σB, h.apply_symm_apply] using hσC.isConucleus.mono hab
  · rw [hle]; simpa only [σB, h.apply_symm_apply] using hσC.isConucleus.le_self (h a)
  · rw [hle]
    have hl : h (semAnd g (σB a) (σB b)) = semAnd ge (σC (h a)) (σC (h b)) := by
      rw [← semAnd_comp_of_isExpansionOn (externalIncl L) g, ← externalClassicalHom_def,
        map_semAnd ge h, h.apply_symm_apply, h.apply_symm_apply]
    have hr : h (σB (semAnd g a b)) = σC (semAnd ge (h a) (h b)) := by
      rw [← semAnd_comp_of_isExpansionOn (externalIncl L) g, ← externalClassicalHom_def]
      dsimp only [σB]; rw [h.apply_symm_apply, map_semAnd ge h]
    rw [hl, hr]; exact hσC.isConucleus.and_le (h a) (h b)
  · rw [h.apply_symm_apply, hσC.isConucleus.idem]
  · ext a; constructor
    · rintro ⟨x, rfl⟩; rw [hsk]
      simpa only [σB, h.apply_symm_apply] using hσC.apply_mem_boolSkeleton (h x)
    · intro ha; rw [hsk, ← hσC.range_eq] at ha; rcases ha with ⟨c, hc⟩
      exact ⟨h.symm c, by dsimp only [σB]; rw [h.apply_symm_apply, hc, h.symm_apply_apply]⟩

/-- Pulling back a complete conucleus preserves completeness. -/
theorem complete_conucleus_of_equiv {I : Type w'}
    {C : (ExternalLang L).Substructure (I → externalMatrix M g hM)} {B : Type w₁} [L.Structure B]
    [(ExternalLang L).Structure B] [(externalIncl L).IsExpansionOn B]
    (h : B ≃[ExternalLang L] C) {σC : C → C}
    (hσC : IsCompleteConucleus (externalMatrix M g hM) (externalClassicalHom g)
      (isSubclassicalMatrix_externalMatrix M g hM) (Language.Equiv.refl (ExternalLang L) C) σC) :
    IsCompleteConucleus M g hM (reductEquiv M g hM h) (fun a ↦ h.symm (σC (h a))) := by
  let Me := externalMatrix M g hM; let ge := externalClassicalHom g
  let he := isSubclassicalMatrix_externalMatrix M g hM
  rw [isCompleteConucleus_iff]; intro a
  rcases (isCompleteConucleus_iff Me ge he).mp hσC (h a) with ⟨c, ⟨d, rfl⟩, hdc⟩
  refine ⟨h.symm (σC d), ⟨h.symm d, by dsimp only; rw [h.apply_symm_apply]⟩, funext fun i ↦ ?_⟩
  dsimp only; simp only [Language.Equiv.refl_apply] at hdc
  rw [reductEquiv_apply_coe, h.apply_symm_apply, congr_fun hdc i,
    congr_fun (truthSup_externalMatrix M g hM _) i]; congr 2
  ext x; dsimp only [Me, ge, he]
  simp only [Set.mem_ofPred_eq, mem_boolSkeletonPower_externalMatrix_iff,
    piTruthLE_externalMatrix_iff, Equiv.apply_symm_apply]; rfl

/-- Any complete Boolean conucleus `σ` agrees coordinatewise with `deltaOneOp M g hM`. -/
theorem conucleus_eq_deltaOneOp_of_complete_boolean [DecidableEq M] {I : Type w'}
    {C : L.Substructure (I → M)} {B : Type w₁} [L.Structure B] {h : B ≃[L] C} {σ : B → B}
    (hBool : IsBooleanConucleus M g hM h σ) (hComp : IsCompleteConucleus M g hM h σ) (a : B) :
    ((h (σ a) : C) : I → M) = fun i ↦ deltaOneOp M g hM (((h a : C) : I → M) i) := by
  let u : I → externalMatrix M g hM :=
    fun i ↦ (externalToBase M g hM).symm (((h a : C) : I → M) i)
  have hd_eq : (fun i ↦ deltaOneOp M g hM (((h a : C) : I → M) i)) = truthSup M g hM
      {b : I → M |
        b ∈ boolSkeletonPower M g hM I ∧ piTruthLE M g hM I b ((h a : C) : I → M)} := by
    have hdelta : (fun i ↦ deltaOneOp M g hM (((h a : C) : I → M) i)) =
        fun i ↦ externalToBase M g hM (semDeltaOne (L := L) u i) := funext fun i ↦ by
      rw [pi_semDeltaOne, externalToBase_semDeltaOne]; simp only [u, Equiv.apply_symm_apply]
    rw [hdelta, semDeltaOne_eq_truthSup_boolSkeleton M g hM u, truthSup_externalMatrix]; congr 1
    ext x; simp only [Set.mem_ofPred_eq, mem_boolSkeletonPower_externalMatrix_iff,
      piTruthLE_externalMatrix_iff, u, Equiv.apply_symm_apply]
  rcases (isCompleteConucleus_iff M g hM).mp hComp a with ⟨y, hy_range, hy_eq⟩
  have hy_bool : y ∈ boolSkeleton M g hM h := hBool.range_eq ▸ hy_range
  have hy_coe : ((h y : C) : I → M) = fun i ↦ deltaOneOp M g hM (((h a : C) : I → M) i) :=
    hy_eq.trans hd_eq.symm
  refine piTruthLE_antisymm hM ?_ ?_
  · rw [hd_eq]; exact piTruthLE_truthSup M g hM
      ⟨(mem_boolSkeleton_iff M g hM h).mp (hBool.apply_mem_boolSkeleton a),
        (isoTruthLE_iff M g hM h).mp (hBool.isConucleus.le_self a)⟩
  · rw [← hy_coe, ← hBool.apply_eq_self hy_bool]
    refine (isoTruthLE_iff M g hM h).mp (hBool.isConucleus.mono ?_)
    rw [isoTruthLE_iff, hy_coe, piTruthLE_iff]
    exact fun i ↦ truthLE_deltaOneOp_self M g hM _

end Fact45AndLemma46Pullback

/-! ### 4. Algebraizability of External Versions (`Alg(Lᵉ) = ISP(Aᵉ)`) -/

section ExternalAlgebraizability

variable {L : Language.{u, v}} {Var : Type uV} {Var' : Type uV'}

/-- Defined implication `φ →ₑ ψ` in `ExternalLang L`. -/
def extImp (g : classicalPropLang →ᴸ L) (φ ψ : (ExternalLang L).Term Var) :
    (ExternalLang L).Term Var :=
  fragOr (externalClassicalHom g) (extDeltaZero g φ) (fragOr (externalClassicalHom g)
    (fragAnd (externalClassicalHom g) (extDeltaHalf g φ)
      (fragOr (externalClassicalHom g) (extDeltaHalf g ψ) (extDeltaOne ψ)))
    (fragAnd (externalClassicalHom g) (extDeltaOne φ) (extDeltaOne ψ)))
theorem extImp_def (g : classicalPropLang →ᴸ L) (φ ψ : (ExternalLang L).Term Var) :
    extImp g φ ψ = fragOr (externalClassicalHom g) (extDeltaZero g φ)
      (fragOr (externalClassicalHom g)
        (fragAnd (externalClassicalHom g) (extDeltaHalf g φ)
          (fragOr (externalClassicalHom g) (extDeltaHalf g ψ) (extDeltaOne ψ)))
        (fragAnd (externalClassicalHom g) (extDeltaOne φ) (extDeltaOne ψ))) := by rfl
@[simp, grind =] theorem subst_extImp (g : classicalPropLang →ᴸ L)
    (φ ψ : (ExternalLang L).Term Var) (s : Var → (ExternalLang L).Term Var') :
    (extImp g φ ψ).subst s = extImp g (φ.subst s) (ψ.subst s) := by simp [extImp_def]

/-- Semantic counterpart of `extImp` on an `(ExternalLang L)`-structure `B`. -/
def semExtImp (g : classicalPropLang →ᴸ L) {B : Type w} [(ExternalLang L).Structure B]
    (a b : B) : B :=
  let ge := externalClassicalHom g
  semOr ge (semDeltaOne (L := L) (semNeg ge a)) (semOr ge
    (semAnd ge (semNeg ge (semOr ge (semDeltaOne (L := L) a)
      (semDeltaOne (L := L) (semNeg ge a))))
      (semOr ge (semNeg ge (semOr ge (semDeltaOne (L := L) b)
        (semDeltaOne (L := L) (semNeg ge b)))) (semDeltaOne (L := L) b)))
    (semAnd ge (semDeltaOne (L := L) a) (semDeltaOne (L := L) b)))
theorem semExtImp_def (g : classicalPropLang →ᴸ L) {B : Type w} [(ExternalLang L).Structure B]
    (a b : B) :
    semExtImp g a b =
      let ge := externalClassicalHom g
      semOr ge (semDeltaOne (L := L) (semNeg ge a)) (semOr ge
        (semAnd ge (semNeg ge (semOr ge (semDeltaOne (L := L) a)
          (semDeltaOne (L := L) (semNeg ge a))))
          (semOr ge (semNeg ge (semOr ge (semDeltaOne (L := L) b)
            (semDeltaOne (L := L) (semNeg ge b)))) (semDeltaOne (L := L) b)))
        (semAnd ge (semDeltaOne (L := L) a) (semDeltaOne (L := L) b))) := by rfl
@[simp, grind =] theorem realize_extImp (g : classicalPropLang →ᴸ L) {B : Type w}
    [(ExternalLang L).Structure B] (φ ψ : (ExternalLang L).Term Var) (v : Var → B) :
    (extImp g φ ψ).realize v = semExtImp g (φ.realize v) (ψ.realize v) := by
  simp [extImp_def, semExtImp]

/-- Equation transformer `τ₁ = {(x₀, x₀ →ₑ x₀)}` for strict-designate external logics. -/
def tauExtOne {L : Language.{u, v}} (g : classicalPropLang →ᴸ L) :
    Set ((ExternalLang L).Term (Fin 1) × (ExternalLang L).Term (Fin 1)) :=
  {(Term.var 0, extImp g (Term.var 0) (Term.var 0))}
theorem tauExtOne_def {L : Language.{u, v}} (g : classicalPropLang →ᴸ L) :
    tauExtOne g = {(Term.var 0, extImp g (Term.var 0) (Term.var 0))} := by rfl

/-- Equation transformer `τ_{1/2} = {(Δ₁ x₀ ∨ Δ_{1/2} x₀, x₀ →ₑ x₀)}` for paraconsistent
external logics. -/
def tauExtHalf {L : Language.{u, v}} (g : classicalPropLang →ᴸ L) :
    Set ((ExternalLang L).Term (Fin 1) × (ExternalLang L).Term (Fin 1)) :=
  {(fragOr (externalClassicalHom g) (extDeltaOne (Term.var 0)) (extDeltaHalf g (Term.var 0)),
    extImp g (Term.var 0) (Term.var 0))}
theorem tauExtHalf_def {L : Language.{u, v}} (g : classicalPropLang →ᴸ L) :
    tauExtHalf g =
      {(fragOr (externalClassicalHom g) (extDeltaOne (Term.var 0)) (extDeltaHalf g (Term.var 0)),
        extImp g (Term.var 0) (Term.var 0))} := by rfl

/-- Equivalence formulas `ρ = {x₀ →ₑ x₁, x₁ →ₑ x₀}` for `Lᵉ`. -/
def rhoExt {L : Language.{u, v}} (g : classicalPropLang →ᴸ L) :
    Set ((ExternalLang L).Term (Fin 2)) :=
  {extImp g (Term.var 0) (Term.var 1), extImp g (Term.var 1) (Term.var 0)}
theorem rhoExt_def {L : Language.{u, v}} (g : classicalPropLang →ᴸ L) :
    rhoExt g = {extImp g (Term.var 0) (Term.var 1), extImp g (Term.var 1) (Term.var 0)} := by rfl
private lemma deltaHalf_threeValEquiv (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) (z : ThreeVal) :
    semNeg (externalClassicalHom g) (semOr (externalClassicalHom g)
      (semDeltaOne (L := L) (threeValEquiv (externalMatrix M g hM) (externalClassicalHom g)
        (isSubclassicalMatrix_externalMatrix M g hM) z))
      (semDeltaOne (L := L) (semNeg (externalClassicalHom g) (threeValEquiv
        (externalMatrix M g hM) (externalClassicalHom g)
        (isSubclassicalMatrix_externalMatrix M g hM) z)))) =
      threeValEquiv (externalMatrix M g hM) (externalClassicalHom g)
        (isSubclassicalMatrix_externalMatrix M g hM) z.deltaHalf := by
  let Me := externalMatrix M g hM; let ge := externalClassicalHom g
  let he := isSubclassicalMatrix_externalMatrix M g hM
  have hz : semNeg ge (semOr ge (semDeltaOne (L := L) (threeValEquiv Me ge he z))
      (semDeltaOne (L := L) (semNeg ge (threeValEquiv Me ge he z)))) =
      (extDeltaHalf g (Term.var (0 : Fin 1))).realize (fun _ ↦ threeValEquiv Me ge he z) := by
    simp [ge]
  rw [hz]; exact realize_extDeltaHalf_var_threeValEquiv M g hM (fun _ ↦ z) 0

variable (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
  (hM : IsSubclassicalMatrix g M)
/-- Truth table of `semExtImp` on `externalMatrix M g hM`: `x →ₑ y = 1` iff `x ≤ y`, else `0`. -/
theorem semExtImp_threeValEquiv (x y : ThreeVal) :
    semExtImp g
        (threeValEquiv (externalMatrix M g hM) (externalClassicalHom g)
          (isSubclassicalMatrix_externalMatrix M g hM) x)
        (threeValEquiv (externalMatrix M g hM) (externalClassicalHom g)
          (isSubclassicalMatrix_externalMatrix M g hM) y) =
      threeValEquiv (externalMatrix M g hM) (externalClassicalHom g)
        (isSubclassicalMatrix_externalMatrix M g hM) (ThreeVal.ofBool (decide (x ≤ y))) := by
  let Me := externalMatrix M g hM; let ge := externalClassicalHom g
  let he := isSubclassicalMatrix_externalMatrix M g hM
  have h1 := semDeltaOne_threeValEquiv_externalMatrix M g hM
  have h0 : ∀ z : ThreeVal, semDeltaOne (L := L) (semNeg ge (threeValEquiv Me ge he z)) =
      threeValEquiv Me ge he z.neg.deltaOne := fun z ↦ by rw [semNeg_threeValEquiv, h1]
  dsimp only [semExtImp]
  rw [deltaHalf_threeValEquiv M g hM x, deltaHalf_threeValEquiv M g hM y, h0 x, h1 y, h1 x]
  dsimp only [Me, ge, he]
  cases x <;> cases y <;> simp only [ThreeVal.deltaOne_zero, ThreeVal.deltaOne_half,
    ThreeVal.deltaOne_one, ThreeVal.neg_zero, ThreeVal.neg_half, ThreeVal.neg_one,
    ThreeVal.deltaHalf_zero, ThreeVal.deltaHalf_half, ThreeVal.deltaHalf_one, threeValEquiv_zero,
    threeValEquiv_one, semAnd_zeroVal_zeroVal, semAnd_zeroVal_oneVal, semAnd_oneVal_zeroVal,
    semAnd_oneVal_oneVal, semOr_zeroVal_zeroVal, semOr_zeroVal_oneVal,
    semOr_oneVal_zeroVal] <;> simp only [← threeValEquiv_one, ← threeValEquiv_zero] <;> congr 1
private lemma extImp_self_eq_oneVal (a : externalMatrix M g hM) :
    semExtImp g a a = oneVal (externalMatrix M g hM) (externalClassicalHom g)
        (isSubclassicalMatrix_externalMatrix M g hM) := by
  let Me := externalMatrix M g hM; let ge := externalClassicalHom g
  let he := isSubclassicalMatrix_externalMatrix M g hM
  obtain ⟨x, rfl⟩ := (threeValEquiv Me ge he).surjective a
  rw [semExtImp_threeValEquiv M g hM x x, decide_eq_true le_rfl, ThreeVal.ofBool_true,
    threeValEquiv_one]
private lemma extImp_eq_oneVal_and_symm_iff (a b : externalMatrix M g hM) :
    (semExtImp g a b = oneVal (externalMatrix M g hM) (externalClassicalHom g)
          (isSubclassicalMatrix_externalMatrix M g hM) ∧
      semExtImp g b a = oneVal (externalMatrix M g hM) (externalClassicalHom g)
          (isSubclassicalMatrix_externalMatrix M g hM)) ↔ a = b := by
  let Me := externalMatrix M g hM; let ge := externalClassicalHom g
  let he := isSubclassicalMatrix_externalMatrix M g hM
  obtain ⟨x, rfl⟩ := (threeValEquiv Me ge he).surjective a
  obtain ⟨y, rfl⟩ := (threeValEquiv Me ge he).surjective b
  rw [semExtImp_threeValEquiv M g hM x y, semExtImp_threeValEquiv M g hM y x,
    ← threeValEquiv_one Me ge he, (threeValEquiv Me ge he).injective.eq_iff,
    (threeValEquiv Me ge he).injective.eq_iff, (threeValEquiv Me ge he).injective.eq_iff]
  cases x <;> cases y <;> decide
private lemma externalLogic_isAlgebraizableWith_of_tau
    (τ : Set ((ExternalLang L).Term (Fin 1) × (ExternalLang L).Term (Fin 1)))
    (hτ_single : ∀ (χ : (ExternalLang L).Term Var) (v : Var → externalMatrix M g hM),
      (∀ e ∈ tauSubst τ χ, e.1.realize v = e.2.realize v) ↔
        χ.realize v ∈ (externalMatrix M g hM).designated)
    (hρ_des : ∀ a b : externalMatrix M g hM,
      (semExtImp g a b ∈ (externalMatrix M g hM).designated ∧
        semExtImp g b a ∈ (externalMatrix M g hM).designated) ↔ a = b) :
    (externalLogic M g hM Var).IsAlgebraizableWith
      {Bundled.of (c := (ExternalLang L).Structure) (externalMatrix M g hM)} τ (rhoExt g) := by
  let Me := externalMatrix M g hM; let A_Me := Bundled.of (c := (ExternalLang L).Structure) Me
  have hτ_set : ∀ (Γ : Set ((ExternalLang L).Term Var)) (v : Var → Me),
      (∀ e ∈ tauSubstSet τ Γ, e.1.realize v = e.2.realize v) ↔
        ∀ γ ∈ Γ, γ.realize v ∈ Me.designated := fun Γ v ↦ by
    simp only [mem_tauSubstSet]
    exact ⟨fun h γ hγ ↦ (hτ_single γ v).mp fun e he ↦ h e ⟨γ, hγ, he⟩,
      fun h e ⟨γ, hγ, he⟩ ↦ (hτ_single γ v).mpr (h γ hγ) e he⟩
  have hρ_iff : ∀ (φ ψ : (ExternalLang L).Term Var) (v : Var → Me),
      (∀ e ∈ tauSubstSet τ (rhoSubst (rhoExt g) (φ, ψ)), e.1.realize v = e.2.realize v) ↔
        φ.realize v = ψ.realize v := fun φ ψ v ↦ by
    have hρ_subst : rhoSubst (rhoExt g) (φ, ψ) = {extImp g φ ψ, extImp g ψ φ} := by
      have h1 : substPair (extImp g (Term.var 0) (Term.var 1)) φ ψ = extImp g φ ψ := by
        rw [substPair_def, subst_extImp]; rfl
      have h2 : substPair (extImp g (Term.var 1) (Term.var 0)) φ ψ = extImp g ψ φ := by
        rw [substPair_def, subst_extImp]; rfl
      ext χ; simp [rhoSubst_def, rhoExt, h1, h2, eq_comm]
    rw [hτ_set, hρ_subst, Set.forall_mem_insert, Set.forall_mem_singleton,
      realize_extImp, realize_extImp]
    exact hρ_des (φ.realize v) (ψ.realize v)
  refine ⟨fun Γ φ ↦ ?_, fun φ ψ ↦ ⟨fun e he A hA v hv ↦ ?_, ?_⟩⟩
  · rw [externalLogic_def, logic_entails, entails_iff, equationalEntailsSet_iff]
    refine ⟨fun h e he A hA v hv ↦ ?_, fun h v hv ↦ (hτ_single φ v).mp fun e he ↦
        h e he A_Me (Set.mem_singleton A_Me) v ((hτ_set Γ v).mpr hv)⟩
    rcases Set.mem_singleton_iff.mp hA with rfl
    exact (hτ_single φ v).mpr (h v ((hτ_set Γ v).mp hv)) e he
  · rcases Set.mem_singleton_iff.mp hA with rfl
    exact (hρ_iff φ ψ v).mpr (hv (φ, ψ) (Set.mem_singleton _)) e he
  · rw [equationalEntailsSet_singleton]; intro A hA v hv
    rcases Set.mem_singleton_iff.mp hA with rfl; exact (hρ_iff φ ψ v).mp hv
/-- When `½ ∉ M.designated`, `externalLogic M g hM Var` is algebraizable via `tauExtOne`. -/
theorem externalLogic_isAlgebraizableWith_of_notMem (hhalf : halfVal M g hM ∉ M.designated)
    (Var : Type uV) :
    (externalLogic M g hM Var).IsAlgebraizableWith
      {Bundled.of (c := (ExternalLang L).Structure) (externalMatrix M g hM)}
      (tauExtOne g) (rhoExt g) := by
  let Me := externalMatrix M g hM; let ge := externalClassicalHom g
  let he := isSubclassicalMatrix_externalMatrix M g hM
  have hdes : Me.designated = {oneVal Me ge he} := (designated_eq_singleton_iff Me ge he).mpr
    (by rw [halfVal_externalMatrix, designated_externalMatrix]; exact hhalf)
  refine externalLogic_isAlgebraizableWith_of_tau M g hM (tauExtOne g) (fun χ v ↦ ?_) fun a b ↦ ?_
  · rw [tauExtOne, tauSubst_singleton, Set.forall_mem_singleton, realize_substSingle,
      realize_substSingle]
    change (Term.var (0 : Fin 1)).realize ![χ.realize v] =
        (extImp g (Term.var (0 : Fin 1)) (Term.var (0 : Fin 1))).realize ![χ.realize v] ↔
      χ.realize v ∈ Me.designated
    rw [Term.realize_var, realize_extImp, Term.realize_var, extImp_self_eq_oneVal M g hM,
      hdes, Set.mem_singleton_iff]; rfl
  · rw [hdes, Set.mem_singleton_iff, Set.mem_singleton_iff]
    exact extImp_eq_oneVal_and_symm_iff M g hM a b
/-- When `½ ∈ M.designated`, `externalLogic M g hM Var` is algebraizable via `tauExtHalf`. -/
theorem externalLogic_isAlgebraizableWith_of_mem (hhalf : halfVal M g hM ∈ M.designated)
    (Var : Type uV) :
    (externalLogic M g hM Var).IsAlgebraizableWith
      {Bundled.of (c := (ExternalLang L).Structure) (externalMatrix M g hM)}
      (tauExtHalf g) (rhoExt g) := by
  let Me := externalMatrix M g hM; let ge := externalClassicalHom g
  let he := isSubclassicalMatrix_externalMatrix M g hM
  have hdes : Me.designated = {oneVal Me ge he, halfVal Me ge he} :=
    (designated_eq_pair_iff Me ge he).mpr
      (by rw [halfVal_externalMatrix, designated_externalMatrix]; exact hhalf)
  have hdes_bool : ∀ a b : ThreeVal,
      threeValEquiv Me ge he (ThreeVal.ofBool (decide (a ≤ b))) ∈ Me.designated ↔
        threeValEquiv Me ge he (ThreeVal.ofBool (decide (a ≤ b))) = oneVal Me ge he := fun a b ↦ by
    rw [hdes, Set.mem_insert_iff, Set.mem_singleton_iff, ← threeValEquiv_one Me ge he,
      ← threeValEquiv_half Me ge he, (threeValEquiv Me ge he).injective.eq_iff,
      (threeValEquiv Me ge he).injective.eq_iff]; cases decide (a ≤ b) <;> decide
  refine externalLogic_isAlgebraizableWith_of_tau M g hM (tauExtHalf g) (fun χ v ↦ ?_) fun a b ↦ ?_
  · rw [tauExtHalf, tauSubst_singleton, Set.forall_mem_singleton, realize_substSingle,
      realize_substSingle]
    have hlhs : (fragOr ge (extDeltaOne (Term.var (0 : Fin 1)))
        (extDeltaHalf g (Term.var (0 : Fin 1)))).realize ![χ.realize v] =
        semOr ge (semDeltaOne (L := L) (χ.realize v)) (semNeg ge (semOr ge
          (semDeltaOne (L := L) (χ.realize v))
          (semDeltaOne (L := L) (semNeg ge (χ.realize v))))) :=
      by rw [realize_fragOr, realize_extDeltaOne, realize_extDeltaHalf, Term.realize_var]; rfl
    have hrhs : (extImp g (Term.var (0 : Fin 1)) (Term.var (0 : Fin 1))).realize ![χ.realize v] =
        semExtImp g (χ.realize v) (χ.realize v) := by rw [realize_extImp, Term.realize_var]; rfl
    rw [hlhs, hrhs, extImp_self_eq_oneVal M g hM, hdes, Set.mem_insert_iff, Set.mem_singleton_iff]
    obtain ⟨x, hx⟩ := (threeValEquiv Me ge he).surjective (χ.realize v)
    rw [← hx, deltaHalf_threeValEquiv M g hM x, semDeltaOne_threeValEquiv_externalMatrix M g hM x,
      ← threeValEquiv_one Me ge he, ← threeValEquiv_half Me ge he]
    dsimp only [Me, ge, he]
    cases x <;> simp only [ThreeVal.deltaOne_zero, ThreeVal.deltaOne_half, ThreeVal.deltaOne_one,
      ThreeVal.deltaHalf_zero, ThreeVal.deltaHalf_half, ThreeVal.deltaHalf_one,
      threeValEquiv_zero, threeValEquiv_half, threeValEquiv_one, semOr_zeroVal_zeroVal,
      semOr_zeroVal_oneVal, semOr_oneVal_zeroVal] <;> simp
  · obtain ⟨x, rfl⟩ := (threeValEquiv Me ge he).surjective a
    obtain ⟨y, rfl⟩ := (threeValEquiv Me ge he).surjective b
    rw [semExtImp_threeValEquiv M g hM x y, semExtImp_threeValEquiv M g hM y x, hdes_bool x y,
      hdes_bool y x, ← semExtImp_threeValEquiv M g hM x y, ← semExtImp_threeValEquiv M g hM y x]
    exact extImp_eq_oneVal_and_symm_iff M g hM _ _
/-- `externalLogic M g hM Var` is finitarily algebraizable with algebraic semantics
`{Bundled.of (externalMatrix M g hM)}`. -/
theorem externalLogic_isAlgebraizable (Var : Type uV) :
    (externalLogic M g hM Var).IsAlgebraizable
      {Bundled.of (c := (ExternalLang L).Structure) (externalMatrix M g hM)} := by
  classical
  by_cases hhalf : halfVal M g hM ∈ M.designated
  · refine ⟨{(fragOr (externalClassicalHom g) (extDeltaOne (Term.var 0))
        (extDeltaHalf g (Term.var 0)), extImp g (Term.var 0) (Term.var 0))},
      {extImp g (Term.var 0) (Term.var 1), extImp g (Term.var 1) (Term.var 0)}, ?_⟩
    simpa [tauExtHalf, rhoExt] using externalLogic_isAlgebraizableWith_of_mem M g hM hhalf Var
  · refine ⟨{(Term.var 0, extImp g (Term.var 0) (Term.var 0))},
      {extImp g (Term.var 0) (Term.var 1), extImp g (Term.var 1) (Term.var 0)}, ?_⟩
    simpa [tauExtOne, rhoExt] using externalLogic_isAlgebraizableWith_of_notMem M g hM hhalf Var
/-- For `[L.IsAlgebraic]` and `[Infinite Var]`, `Alg(Lᵉ) = ISP(Aᵉ)`. -/
theorem algClass_externalLogic_eq_classISP [L.IsAlgebraic] (Var : Type uV) [Infinite Var] :
    (externalLogic M g hM Var).algClass.{u, v, uV, w} =
      classISP {Bundled.of (c := (ExternalLang L).Structure) (externalMatrix M g hM)} := by
  let Me := externalMatrix M g hM; let ge := externalClassicalHom g
  let he := isSubclassicalMatrix_externalMatrix M g hM
  have hchar := Me.isCharacteristicFor_logic Var
  have hred := isReducedModelOf_logic_of_isSubclassicalMatrix Me ge he Var
  by_cases hhalf : halfVal M g hM ∈ M.designated
  · exact (externalLogic_isAlgebraizableWith_of_mem M g hM hhalf Var).algClass_eq_classISP
      hchar hred
  · exact (externalLogic_isAlgebraizableWith_of_notMem M g hM hhalf Var).algClass_eq_classISP
      hchar hred
end ExternalAlgebraizability
/-! ### 5. Representation and Separation -/
section MainTheorems
variable {L : Language.{u, v}}
private lemma coe_h_funMap {M : L.LogicalMatrix.{u, v, w}} {I : Type w'}
    {C : L.Substructure (I → M)} {B : Type w₁} [L.Structure B] (h : B ≃[L] C) {n : ℕ}
    (f : L.Functions n) (xs : Fin n → B) (i : I) :
    ((h (Structure.funMap f xs) : C) : I → M) i =
      Structure.funMap (L := L) f (fun j ↦ ((h (xs j) : C) : I → M) i) := by
  rw [h.map_fun f xs]; exact congr_fun (HomClass.map_fun C.subtype f (fun j ↦ h (xs j))) i

/-- **Representation via Conuclei**: `B` admits an `Alg(Lᵉ)`-expansion iff it admits a complete
Boolean conucleus relative to `M`. -/
theorem admitsExternalStructure_iff_admitsCompleteBooleanConucleus [L.IsAlgebraic]
    (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M)
    {Var : Type uV} [Infinite Var] (B : Type w) [L.Structure B] :
    AdmitsExternalStructure M g hM Var B ↔ AdmitsCompleteBooleanConucleus M g hM B := by
  let Me := externalMatrix M g hM; let _ := Classical.typeDecidableEq M
  refine ⟨fun hExt ↦ ?_, fun hCon ↦ ?_⟩
  · rcases (admitsExternalStructure_iff.mp hExt) with ⟨S, hExp, hAlg⟩
    let _ : (ExternalLang L).Structure B := S; have _ : (externalIncl L).IsExpansionOn B := hExp
    have hISP : @Bundled.mk (ExternalLang L).Structure B S ∈
        classISP {Bundled.of (c := (ExternalLang L).Structure) Me} := by
      rwa [← algClass_externalLogic_eq_classISP M g hM Var]
    rcases mem_classISP_singleton_iff.mp hISP with ⟨I, C, ⟨h⟩⟩
    exact (admitsCompleteBooleanConucleus_iff M g hM B).mpr ⟨I, reductSubstructure M g hM C,
      reductEquiv M g hM h, fun a ↦ h.symm (semDeltaOne (L := L) (h a)),
      boolean_conucleus_of_equiv hM h (isBooleanConucleus_semDeltaOne M g hM C),
      complete_conucleus_of_equiv hM h (isCompleteConucleus_semDeltaOne M g hM C)⟩
  · rcases (admitsCompleteBooleanConucleus_iff M g hM B).mp hCon with ⟨I, C, h, σ, hBool, hComp⟩
    rw [admitsExternalStructure_iff_exists_withDeltaOne,
      algClass_externalLogic_eq_classISP M g hM Var]
    have hΔ := conucleus_eq_deltaOneOp_of_complete_boolean hM hBool hComp
    refine ⟨σ, mem_classISP_singleton_iff_embedding.mpr ⟨I, ⟨
      { toFun := fun x i ↦ (externalToBase M g hM).symm (((h x.val : C) : I → M) i)
        inj' := fun x y hxy ↦ WithDeltaOne.ext (h.injective (Subtype.ext (funext fun i ↦
          (externalToBase M g hM).symm.injective (congr_fun hxy i))))
        map_fun' := fun {n} f xs ↦ by
          cases f with
          | base f₀ =>
            funext i; apply (externalToBase M g hM).injective
            rw [pi_funMap_apply, externalToBase_funMap_base]
            change externalToBase M g hM ((externalToBase M g hM).symm
                (((h (Structure.funMap f₀ (fun j ↦ (xs j).val)) : C) : I → M) i)) = _
            rw [Equiv.apply_symm_apply, coe_h_funMap h f₀ (fun j ↦ (xs j).val) i]
            simp only [Function.comp_apply, Equiv.apply_symm_apply]
          | deltaOneSym =>
            funext i; apply (externalToBase M g hM).injective
            change externalToBase M g hM ((externalToBase M g hM).symm
                (((h (σ (xs 0).val) : C) : I → M) i)) =
              externalToBase M g hM (semDeltaOne (L := L)
                (fun i ↦ (externalToBase M g hM).symm (((h (xs 0).val : C) : I → M) i)) i)
            rw [Equiv.apply_symm_apply, pi_semDeltaOne, externalToBase_semDeltaOne,
              Equiv.apply_symm_apply, hΔ (xs 0).val]
        map_rel' := fun {_} r _ ↦ isEmptyElim r }⟩⟩⟩
private lemma admitsExternalStructure_of_equiv
    (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M)
    (Var : Type uV) {B₁ B₂ : Type w} [L.Structure B₁] [L.Structure B₂]
    (e : B₁ ≃[L] B₂) (h₁ : AdmitsExternalStructure M g hM Var B₁) :
    AdmitsExternalStructure M g hM Var B₂ := by
  rcases (admitsExternalStructure_iff_exists_withDeltaOne M g hM Var B₁).mp h₁ with ⟨d₁, hd₁⟩
  let d₂ : B₂ → B₂ := fun b ↦ e (d₁ (e.symm b))
  refine (admitsExternalStructure_iff_exists_withDeltaOne M g hM Var B₂).mpr ⟨d₂, ?_⟩
  rw [← classI_algClass (externalLogic M g hM Var), mem_classI_iff]
  refine ⟨Bundled.of (c := (ExternalLang L).Structure) (WithDeltaOne L B₁ d₁), hd₁, ⟨?_⟩⟩
  exact @Language.Equiv.mk (ExternalLang L) (WithDeltaOne L B₂ d₂) (WithDeltaOne L B₁ d₁) _ _
    { toFun := fun (y : WithDeltaOne L B₂ d₂) ↦ WithDeltaOne.ofVal (e.symm y.val)
      invFun := fun (x : WithDeltaOne L B₁ d₁) ↦ WithDeltaOne.ofVal (e x.val)
      left_inv := fun (y : WithDeltaOne L B₂ d₂) ↦ WithDeltaOne.ext (e.apply_symm_apply y.val)
      right_inv := fun (x : WithDeltaOne L B₁ d₁) ↦ WithDeltaOne.ext (e.symm_apply_apply x.val) }
    (fun {n} f xs ↦ by
      cases f with
      | base f₀ =>
        apply WithDeltaOne.ext
        change e.symm (Structure.funMap f₀ (fun i ↦ (xs i).val)) =
          Structure.funMap f₀ (fun i ↦ e.symm (xs i).val)
        exact e.symm.map_fun f₀ (fun i ↦ (xs i).val)
      | deltaOneSym =>
        apply WithDeltaOne.ext
        change e.symm (e (d₁ (e.symm (xs 0).val))) = d₁ (e.symm (xs 0).val)
        rw [e.symm_apply_apply])
    (fun {n} r xs ↦ e.symm.map_rel r (fun i ↦ (xs i).val))

private lemma admitsCompleteBooleanConucleus_of_equiv
    (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M)
    {B₁ B₂ : Type w} [L.Structure B₁] [L.Structure B₂]
    (e : B₁ ≃[L] B₂) (h₁ : AdmitsCompleteBooleanConucleus M g hM B₁) :
    AdmitsCompleteBooleanConucleus M g hM B₂ := by
  rcases (admitsCompleteBooleanConucleus_iff M g hM B₁).mp h₁ with ⟨I, C, h, σ, hBool, hComp⟩
  let h' : B₂ ≃[L] C :=
    { toEquiv := e.toEquiv.symm.trans h.toEquiv
      map_fun' := fun {n} f xs ↦ by
        change h (e.symm (Structure.funMap f xs)) =
          Structure.funMap f (fun i ↦ h (e.symm (xs i)))
        rw [e.symm.map_fun]; exact h.map_fun f (fun i ↦ e.symm (xs i))
      map_rel' := fun {n} r xs ↦
        (h.map_rel r (fun i ↦ e.symm (xs i))).trans (e.symm.map_rel r xs) }
  let σ' : B₂ → B₂ := fun b ↦ e (σ (e.symm b))
  have hcoe : ∀ b : B₂, ((h' b : C) : I → M) = ((h (e.symm b) : C) : I → M) := fun _ ↦ rfl
  have hcoeσ : ∀ b : B₂, ((h' (σ' b) : C) : I → M) = ((h (σ (e.symm b)) : C) : I → M) :=
    fun b ↦ congrArg (fun x ↦ ((h x : C) : I → M)) (e.symm_apply_apply (σ (e.symm b)))
  have hiso : ∀ a b : B₂, isoTruthLE M g hM h' a b ↔ isoTruthLE M g hM h (e.symm a) (e.symm b) :=
    fun a b ↦ by rw [isoTruthLE_iff, isoTruthLE_iff]; rfl
  refine (admitsCompleteBooleanConucleus_iff M g hM B₂).mpr ⟨I, C, h', σ',
    (isBooleanConucleus_iff M g hM).mpr ⟨(isConucleus_iff M g hM).mpr ⟨?_, ?_, ?_, ?_⟩, ?_⟩,
    (isCompleteConucleus_iff M g hM).mpr ?_⟩
  · intro a b hab; rw [hiso]; simpa only [σ', e.symm_apply_apply] using
      hBool.isConucleus.mono ((hiso a b).mp hab)
  · intro a; rw [hiso]; simpa only [σ', e.symm_apply_apply] using
      hBool.isConucleus.le_self (e.symm a)
  · intro a b; rw [hiso]
    simpa only [σ', e.symm_apply_apply, map_semAnd g e.symm] using
      hBool.isConucleus.and_le (e.symm a) (e.symm b)
  · intro a; simp only [σ', e.symm_apply_apply, hBool.isConucleus.idem]
  · ext b
    rw [Set.mem_range, mem_boolSkeleton_iff M g hM h', hcoe b, ← mem_boolSkeleton_iff M g hM h]
    refine ⟨?_, fun hb ↦ ?_⟩
    · rintro ⟨a, rfl⟩; simp only [σ', e.symm_apply_apply]
      exact hBool.apply_mem_boolSkeleton (e.symm a)
    · obtain ⟨a, ha⟩ := hBool.range_eq.symm ▸ hb
      exact ⟨e a, by simp only [σ', e.symm_apply_apply, ha, e.apply_symm_apply]⟩
  · intro a
    have hset : (fun x : B₂ ↦ ((h' x : C) : I → M)) '' Set.range σ' =
        (fun x : B₁ ↦ ((h x : C) : I → M)) '' Set.range σ := by
      ext y; simp only [Set.mem_image, Set.mem_range]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨b, rfl⟩, rfl⟩; exact ⟨_, ⟨e.symm b, rfl⟩, (hcoeσ b).symm⟩
      · rintro ⟨_, ⟨a₁, rfl⟩, rfl⟩
        exact ⟨_, ⟨e a₁, rfl⟩, (hcoeσ (e a₁)).trans
          (congrArg (fun x ↦ ((h (σ x) : C) : I → M)) (e.symm_apply_apply a₁))⟩
    rw [hcoe a, hset]; exact (isCompleteConucleus_iff M g hM).mp hComp (e.symm a)

/-- Paper-phrased representation corollary for `B ∈ (M.logic Var).algClass` under Assumption 1. -/
theorem admitsExternalStructure_iff_admitsCompleteBooleanConucleus_of_mem_algClass [L.IsAlgebraic]
    (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M)
    {Var : Type uV} [Infinite Var] (B : Type w) [L.Structure B]
    (hAlg : HasQuasivarietyAlg M (M.logic Var))
    (hB : Bundled.of (c := L.Structure) B ∈ (M.logic Var).algClass.{u, v, uV, w}) :
    AdmitsExternalStructure M g hM Var B ↔ AdmitsCompleteBooleanConucleus M g hM B := by
  obtain ⟨_, C₀, ⟨h₀⟩⟩ := exists_iso_substructure_pi_of_mem_algClass hAlg hB
  exact ⟨fun hExt ↦ admitsCompleteBooleanConucleus_of_equiv M g hM h₀.symm
      ((admitsExternalStructure_iff_admitsCompleteBooleanConucleus M g hM C₀).mp
        (admitsExternalStructure_of_equiv M g hM Var h₀ hExt)),
    fun hCon ↦ admitsExternalStructure_of_equiv M g hM Var h₀.symm
      ((admitsExternalStructure_iff_admitsCompleteBooleanConucleus M g hM C₀).mpr
        (admitsCompleteBooleanConucleus_of_equiv M g hM h₀ hCon))⟩
/-- Every `L`-structure admitting a complete Boolean conucleus lies in `(M.logic Var).algClass`.
-/
theorem mem_algClass_of_admitsCompleteBooleanConucleus (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) (Var : Type uV)
    {B : Type w} [L.Structure B] (hCon : AdmitsCompleteBooleanConucleus M g hM B) :
    Bundled.of (c := L.Structure) B ∈ (M.logic Var).algClass.{u, v, uV, w} := by
  rcases (admitsCompleteBooleanConucleus_iff M g hM B).mp hCon with ⟨I, C, h, _, _, _⟩
  exact classISP_subset_algClass_of_isSubclassicalMatrix M g hM Var
    (mem_classISP_singleton_iff.mpr ⟨I, C, ⟨h⟩⟩)
/-- Every `L`-structure admitting an external structure lies in `(M.logic Var).algClass`. -/
theorem mem_algClass_of_admitsExternalStructure [L.IsAlgebraic]
    (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M)
    (Var : Type uV) [Infinite Var] {B : Type w} [L.Structure B]
    (hExt : AdmitsExternalStructure M g hM Var B) :
    Bundled.of (c := L.Structure) B ∈ (M.logic Var).algClass.{u, v, uV, w} :=
  mem_algClass_of_admitsCompleteBooleanConucleus M g hM Var
    ((admitsExternalStructure_iff_admitsCompleteBooleanConucleus M g hM B).mp hExt)
/-- Separating quasi-identity `Δ₁ φ ≈ Δ₁ ψ ∧ Δ₁(¬φ) ≈ Δ₁(¬ψ) → φ ≈ ψ`. -/
def quasieqSep (g : classicalPropLang →ᴸ L) : (ExternalLang L).QuasiIdentity where
  arity := 2
  premises := [(extDeltaOne (Term.var 0), extDeltaOne (Term.var 1)),
    (extDeltaOne (fragNeg (externalClassicalHom g) (Term.var 0)),
      extDeltaOne (fragNeg (externalClassicalHom g) (Term.var 1)))]
  lhs := Term.var 0; rhs := Term.var 1
theorem quasieqSep_holds_iff (g : classicalPropLang →ᴸ L) (A : Type w)
    [(ExternalLang L).Structure A] :
    (quasieqSep g).Holds A ↔
      ∀ a b : A, semDeltaOne (L := L) a = semDeltaOne (L := L) b →
        semDeltaOne (L := L) (semNeg (externalClassicalHom g) a) =
          semDeltaOne (L := L) (semNeg (externalClassicalHom g) b) → a = b := by
  rw [QuasiIdentity.holds_iff]; dsimp [quasieqSep]
  refine ⟨fun h a b h1 h2 ↦ h ![a, b] fun p hp ↦ ?_, fun h v hv ↦ ?_⟩
  · rcases List.mem_cons.mp hp with rfl | hp'
    · simpa using h1
    · rw [List.mem_singleton.mp hp']; simpa using h2
  · exact h (v 0) (v 1) (by simpa using hv _ (List.mem_cons_self ..))
      (by simpa using hv _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
/-- `quasieqSep g` holds in `externalMatrix M g hM`. -/
theorem quasieqSep_holds_externalMatrix (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) :
    (quasieqSep g).Holds (externalMatrix M g hM) := by
  let Me := externalMatrix M g hM; let ge := externalClassicalHom g
  let he := isSubclassicalMatrix_externalMatrix M g hM
  rw [quasieqSep_holds_iff]; intro a b h1 h2
  obtain ⟨x, rfl⟩ := (threeValEquiv Me ge he).surjective a
  obtain ⟨y, rfl⟩ := (threeValEquiv Me ge he).surjective b
  rw [semDeltaOne_threeValEquiv_externalMatrix, semDeltaOne_threeValEquiv_externalMatrix] at h1
  rw [semNeg_threeValEquiv, semNeg_threeValEquiv, semDeltaOne_threeValEquiv_externalMatrix,
    semDeltaOne_threeValEquiv_externalMatrix] at h2
  exact congrArg (threeValEquiv Me ge he) (ThreeVal.eq_of_deltaOne_eq_and_deltaOne_neg_eq
    ((threeValEquiv Me ge he).injective h1) ((threeValEquiv Me ge he).injective h2))
/-- **Separation Property**: every complete Boolean conucleus satisfies `(Sep)`. -/
theorem separating_of_complete_boolean_conucleus {M : L.LogicalMatrix.{u, v, w}}
    {g : classicalPropLang →ᴸ L} (hM : IsSubclassicalMatrix g M) {I : Type w'}
    {C : L.Substructure (I → M)} {B : Type w₁} [L.Structure B] {h : B ≃[L] C} {σ : B → B}
    (hBool : IsBooleanConucleus M g hM h σ) (hComp : IsCompleteConucleus M g hM h σ)
    {a b : B} (hne : a ≠ b) (heq : σ a = σ b) : σ (semNeg g a) ≠ σ (semNeg g b) := by
  intro hneg_eq; let _ := Classical.typeDecidableEq M
  have hΔ := conucleus_eq_deltaOneOp_of_complete_boolean hM hBool hComp
  apply hne; apply h.injective; apply Subtype.ext; funext i
  let Me := externalMatrix M g hM; let ge := externalClassicalHom g
  let ua : Me := (externalToBase M g hM).symm (((h a : C) : I → M) i)
  let ub : Me := (externalToBase M g hM).symm (((h b : C) : I → M) i)
  have h1 : semDeltaOne (L := L) ua = semDeltaOne (L := L) ub := by
    apply (externalToBase M g hM).injective
    rw [externalToBase_semDeltaOne, externalToBase_semDeltaOne]
    simp only [ua, ub, Equiv.apply_symm_apply]
    rw [← congr_fun (hΔ a) i, ← congr_fun (hΔ b) i, heq]
  have h2 : semDeltaOne (L := L) (semNeg ge ua) = semDeltaOne (L := L) (semNeg ge ub) := by
    apply (externalToBase M g hM).injective
    rw [externalToBase_semDeltaOne, externalToBase_semDeltaOne, externalToBase_semNeg,
      externalToBase_semNeg]
    simp only [ua, ub, Equiv.apply_symm_apply]
    have ha := congr_fun (hΔ (semNeg g a)) i; have hb := congr_fun (hΔ (semNeg g b)) i
    rw [map_semNeg g h, coe_semNeg, pi_semNeg] at ha hb; rw [← ha, ← hb, hneg_eq]
  exact (externalToBase M g hM).symm.injective
    ((quasieqSep_holds_iff g Me).mp (quasieqSep_holds_externalMatrix M g hM) ua ub h1 h2)
/-- **Separation Corollary**: if `B` admits a complete Boolean conucleus, it admits one
satisfying `(Sep)`. -/
theorem separating_of_admitsCompleteBooleanConucleus {M : L.LogicalMatrix.{u, v, w}}
    {g : classicalPropLang →ᴸ L} (hM : IsSubclassicalMatrix g M) {B : Type w} [L.Structure B]
    (hAdmit : AdmitsCompleteBooleanConucleus M g hM B) :
    ∃ (I : Type w) (C : L.Substructure (I → M)) (h : B ≃[L] C) (σ : B → B),
      IsBooleanConucleus M g hM h σ ∧ IsCompleteConucleus M g hM h σ ∧
        ∀ ⦃a b : B⦄, a ≠ b → σ a = σ b → σ (semNeg g a) ≠ σ (semNeg g b) := by
  rcases (admitsCompleteBooleanConucleus_iff M g hM B).mp hAdmit with ⟨I, C, h, σ, hBool, hComp⟩
  exact ⟨I, C, h, σ, hBool, hComp,
    fun _ _ hne heq ↦ separating_of_complete_boolean_conucleus hM hBool hComp hne heq⟩
end MainTheorems
end Papers.arxiv_2502_08257
