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

public import Papers.arxiv_2502_08257.Subclassical

/-!
# Truth Order, Boolean Skeletons, and Conuclei

Formalization of truth-degree orders (`0 ≼ ½ ≼ 1`), Boolean skeletons (`𝔅`), and conuclei from
Section 4 (*The semantic meaning of external operators*) of Massimiliano Carrara and Michele Pra
Baldi, *The external version of a subclassical logic* (`arXiv:2502.08257v1`).

## Main declarations

- `Papers.arxiv_2502_08257.truthLE`, `Papers.arxiv_2502_08257.externalToBase`,
  `Papers.arxiv_2502_08257.piTruthLE`, `Papers.arxiv_2502_08257.isoTruthLE`,
  `Papers.arxiv_2502_08257.truthSup`: truth-degree orders (`0 ≼ ½ ≼ 1`) and coordinatewise LUBs.
- `Papers.arxiv_2502_08257.boolSkeletonPower`, `Papers.arxiv_2502_08257.boolSkeletonSub`,
  `Papers.arxiv_2502_08257.boolSkeleton`,
  `Papers.arxiv_2502_08257.boolSkeletonSub_classicalPropLang`,
  `Papers.arxiv_2502_08257.exists_nonempty_substructure_empty_boolSkeleton`:
  Boolean skeletons (`𝔅`) and their substructure closure.
- `Papers.arxiv_2502_08257.IsConucleus`, `Papers.arxiv_2502_08257.IsBooleanConucleus`,
  `Papers.arxiv_2502_08257.IsCompleteConucleus`,
  `Papers.arxiv_2502_08257.AdmitsCompleteBooleanConucleus`,
  `Papers.arxiv_2502_08257.nonempty_boolSkeleton_of_isBooleanConucleus`:
  conucleus definitions and basic properties.

## Source correspondence

- Paper: Massimiliano Carrara and Michele Pra Baldi, *The external version of a subclassical logic*
  (`arXiv:2502.08257`, `main.tex`).
- `\label{sec: semantic meaning}`: `truthLE`, `piTruthLE`, `isoTruthLE`, `truthSup`.
- `\label{def: boolean skeleton 2}`, `\label{def: boolean skeleton}`: `boolSkeletonPower`,
  `boolSkeletonSub`, `boolSkeleton`, `boolSkeletonSub_classicalPropLang`,
  `exists_nonempty_substructure_empty_boolSkeleton`.
- `\label{def: conucleus general}`, `\label{def: conucleus}`: `IsConucleus`,
  `IsBooleanConucleus`, `IsCompleteConucleus`, `AdmitsCompleteBooleanConucleus`,
  `nonempty_boolSkeleton_of_isBooleanConucleus`.

## Formalization Notes

None for the definitions and theorems in this file.
-/

public section

universe u v uV uV' w w' w₁

namespace Papers.arxiv_2502_08257

open FirstOrder Language LogicalMatrix
open CategoryTheory (Bundled)

/-! ### 1. Truth Order `0 ≼ ½ ≼ 1` and Pointwise Least Upper Bounds -/

section TruthOrder

variable {L : Language.{u, v}} (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
  (hM : IsSubclassicalMatrix g M)

/-- Named truth-degree partial order `0 ≼ ½ ≼ 1` on a subclassical matrix `M`. -/
noncomputable def truthLE (a b : M) : Prop :=
  (threeValEquiv M g hM).symm a ≤ (threeValEquiv M g hM).symm b

/-- Definitional equality for `truthLE`. -/
theorem truthLE_def (a b : M) :
    truthLE M g hM a b = ((threeValEquiv M g hM).symm a ≤ (threeValEquiv M g hM).symm b) := by
  rfl

@[simp, grind =] theorem truthLE_threeValEquiv_iff (x y : ThreeVal) :
    truthLE M g hM (threeValEquiv M g hM x) (threeValEquiv M g hM y) ↔ x ≤ y := by
  simp [truthLE_def]

theorem truthLE_refl (a : M) : truthLE M g hM a a := by rw [truthLE_def]

theorem truthLE_total (a b : M) : truthLE M g hM a b ∨ truthLE M g hM b a := by
  rw [truthLE_def, truthLE_def]; exact le_total _ _

@[simp, grind ←] theorem zeroVal_truthLE (a : M) : truthLE M g hM (zeroVal M g hM) a := by
  rw [truthLE_def, threeValEquiv_symm_zeroVal]; exact ThreeVal.zero_le _

@[simp, grind ←] theorem truthLE_oneVal (a : M) : truthLE M g hM a (oneVal M g hM) := by
  rw [truthLE_def, threeValEquiv_symm_oneVal]; exact ThreeVal.le_one _

theorem truthLE_zeroVal_halfVal : truthLE M g hM (zeroVal M g hM) (halfVal M g hM) :=
  zeroVal_truthLE M g hM _

theorem truthLE_halfVal_oneVal : truthLE M g hM (halfVal M g hM) (oneVal M g hM) :=
  truthLE_oneVal M g hM _

/-- Explicit bijection identifying the carrier of `externalMatrix M g hM` with `M`. -/
noncomputable def externalToBase : externalMatrix M g hM ≃ M where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl

theorem externalToBase_zeroVal :
    externalToBase M g hM (zeroVal (externalMatrix M g hM) (externalClassicalHom g)
      (isSubclassicalMatrix_externalMatrix M g hM)) = zeroVal M g hM :=
  zeroVal_externalMatrix M g hM

theorem externalToBase_halfVal :
    externalToBase M g hM (halfVal (externalMatrix M g hM) (externalClassicalHom g)
      (isSubclassicalMatrix_externalMatrix M g hM)) = halfVal M g hM :=
  halfVal_externalMatrix M g hM

theorem externalToBase_oneVal :
    externalToBase M g hM (oneVal (externalMatrix M g hM) (externalClassicalHom g)
      (isSubclassicalMatrix_externalMatrix M g hM)) = oneVal M g hM :=
  oneVal_externalMatrix M g hM

theorem externalToBase_threeValEquiv (x : ThreeVal) :
    externalToBase M g hM (threeValEquiv (externalMatrix M g hM) (externalClassicalHom g)
      (isSubclassicalMatrix_externalMatrix M g hM) x) = threeValEquiv M g hM x := by
  cases x
  · exact externalToBase_zeroVal M g hM
  · exact externalToBase_halfVal M g hM
  · exact externalToBase_oneVal M g hM

theorem externalToBase_funMap_base {n : ℕ} (f : L.Functions n)
    (xs : Fin n → externalMatrix M g hM) :
    externalToBase M g hM (Structure.funMap (L := ExternalLang L) (ExternalFunc.base f) xs) =
      Structure.funMap (L := L) f (fun i ↦ externalToBase M g hM (xs i)) := by rfl

theorem externalToBase_symm_funMap {n : ℕ} (f : L.Functions n) (xs : Fin n → M) :
    (externalToBase M g hM).symm (Structure.funMap (L := L) f xs) =
      Structure.funMap (L := ExternalLang L) (ExternalFunc.base f)
        (fun i ↦ (externalToBase M g hM).symm (xs i)) := by
  apply (externalToBase M g hM).injective
  rw [externalToBase_funMap_base]
  simp only [Equiv.apply_symm_apply]

theorem externalToBase_relMap_iff {n : ℕ} (r : L.Relations n)
    (xs : Fin n → externalMatrix M g hM) :
    Structure.RelMap (L := L) r (fun i ↦ externalToBase M g hM (xs i)) ↔
      Structure.RelMap (L := ExternalLang L) ((externalIncl L).onRelation r) xs := by rfl

theorem externalToBase_semNeg (a : externalMatrix M g hM) :
    externalToBase M g hM (semNeg (externalClassicalHom g) a) =
      semNeg g (externalToBase M g hM a) := by rfl

theorem externalToBase_semAnd (a b : externalMatrix M g hM) :
    externalToBase M g hM (semAnd (externalClassicalHom g) a b) =
      semAnd g (externalToBase M g hM a) (externalToBase M g hM b) := by
  rw [semAnd_def, semAnd_def, externalClassicalHom_def]
  change externalToBase M g hM (Structure.funMap (L := ExternalLang L)
    (ExternalFunc.base (g.onFunction .andSym)) ![a, b]) = _
  rw [externalToBase_funMap_base]; congr 1

theorem externalToBase_semDeltaOne [DecidableEq M] (a : externalMatrix M g hM) :
    externalToBase M g hM (semDeltaOne (L := L) a) =
      deltaOneOp M g hM (externalToBase M g hM a) := by
  let _ := Classical.typeDecidableEq M
  change deltaOneOp M g hM (externalToBase M g hM a) = _
  simp only [deltaOneOp_def]; split_ifs <;> rfl

@[simp] theorem truthLE_externalMatrix_iff (a b : externalMatrix M g hM) :
    truthLE (externalMatrix M g hM) (externalClassicalHom g)
        (isSubclassicalMatrix_externalMatrix M g hM) a b ↔
      truthLE M g hM (externalToBase M g hM a) (externalToBase M g hM b) := by
  let Me := externalMatrix M g hM; let ge := externalClassicalHom g
  let he := isSubclassicalMatrix_externalMatrix M g hM
  obtain ⟨x, rfl⟩ := (threeValEquiv Me ge he).surjective a
  obtain ⟨y, rfl⟩ := (threeValEquiv Me ge he).surjective b
  rw [truthLE_threeValEquiv_iff, externalToBase_threeValEquiv, externalToBase_threeValEquiv,
    truthLE_threeValEquiv_iff]

theorem truthLE_deltaOneOp_self [DecidableEq M] (a : M) :
    truthLE M g hM (deltaOneOp M g hM a) a := by
  rcases eq_zeroVal_or_halfVal_or_oneVal M g hM a with rfl | rfl | rfl <;> simp [truthLE_refl]

theorem deltaOneOp_semAnd_truthLE [DecidableEq M] (a b : M) :
    truthLE M g hM (semAnd g (deltaOneOp M g hM a) (deltaOneOp M g hM b))
      (deltaOneOp M g hM (semAnd g a b)) := by
  rcases eq_zeroVal_or_halfVal_or_oneVal M g hM a with rfl | rfl | rfl <;>
    rcases eq_zeroVal_or_halfVal_or_oneVal M g hM b with rfl | rfl | rfl <;> simp [truthLE_refl]

/-- Coordinatewise truth order `a ≼ b` on `I → M`. -/
noncomputable def piTruthLE (I : Type w') (a b : I → M) : Prop :=
  ∀ i : I, truthLE M g hM (a i) (b i)

/-- Definitional equality for `piTruthLE`. -/
theorem piTruthLE_def (I : Type w') (a b : I → M) :
    piTruthLE M g hM I a b = ∀ i : I, truthLE M g hM (a i) (b i) := by rfl

@[grind =] theorem piTruthLE_iff {I : Type w'} {a b : I → M} :
    piTruthLE M g hM I a b ↔ ∀ i : I, truthLE M g hM (a i) (b i) := by rfl

theorem piTruthLE_refl {I : Type w'} (a : I → M) : piTruthLE M g hM I a a := by
  rw [piTruthLE_def]; exact fun i ↦ truthLE_refl M g hM (a i)

@[simp] theorem piTruthLE_externalMatrix_iff {I : Type w'} (a b : I → externalMatrix M g hM) :
    piTruthLE (externalMatrix M g hM) (externalClassicalHom g)
        (isSubclassicalMatrix_externalMatrix M g hM) I a b ↔
      piTruthLE M g hM I (fun i ↦ externalToBase M g hM (a i))
        (fun i ↦ externalToBase M g hM (b i)) := by
  rw [piTruthLE_def, piTruthLE_def]; simp only [truthLE_externalMatrix_iff]

/-- Truth order `≼_B` induced on `B` by `h : B ≃[L] C` into `C ≤ I → M`. -/
noncomputable def isoTruthLE {I : Type w'} {C : L.Substructure (I → M)} {B : Type w₁}
    [L.Structure B] (h : B ≃[L] C) (a b : B) : Prop :=
  piTruthLE M g hM I ((h a : C) : I → M) ((h b : C) : I → M)

/-- Definitional equality for `isoTruthLE`. -/
theorem isoTruthLE_def {I : Type w'} {C : L.Substructure (I → M)} {B : Type w₁} [L.Structure B]
    (h : B ≃[L] C) (a b : B) :
    isoTruthLE M g hM h a b =
      piTruthLE M g hM I ((h a : C) : I → M) ((h b : C) : I → M) := by rfl

@[grind =] theorem isoTruthLE_iff {I : Type w'} {C : L.Substructure (I → M)} {B : Type w₁}
    [L.Structure B] (h : B ≃[L] C) {a b : B} :
    isoTruthLE M g hM h a b ↔
      piTruthLE M g hM I ((h a : C) : I → M) ((h b : C) : I → M) := by rfl

theorem isoTruthLE_refl {I : Type w'} {C : L.Substructure (I → M)} {B : Type w₁} [L.Structure B]
    (h : B ≃[L] C) (a : B) : isoTruthLE M g hM h a a := by
  rw [isoTruthLE_def]; exact piTruthLE_refl M g hM _

/-- Coordinatewise supremum `⋁^{A^I} S` in `I → M` with respect to `piTruthLE`. -/
noncomputable def truthSup {I : Type w'} (S : Set (I → M)) : I → M :=
  fun i ↦ threeValEquiv M g hM (⨆ s ∈ S, (threeValEquiv M g hM).symm (s i))

/-- Definitional equality for `truthSup`. -/
theorem truthSup_def {I : Type w'} (S : Set (I → M)) :
    truthSup M g hM S =
      fun i ↦ threeValEquiv M g hM (⨆ s ∈ S, (threeValEquiv M g hM).symm (s i)) := by rfl

theorem truthSup_apply {I : Type w'} (S : Set (I → M)) (i : I) :
    truthSup M g hM S i =
      threeValEquiv M g hM (⨆ s ∈ S, (threeValEquiv M g hM).symm (s i)) := by rfl

theorem piTruthLE_truthSup {I : Type w'} {S : Set (I → M)} {s : I → M} (hs : s ∈ S) :
    piTruthLE M g hM I s (truthSup M g hM S) := by
  rw [piTruthLE_def]; intro i
  rw [truthLE_def, truthSup_apply, (threeValEquiv M g hM).symm_apply_apply]
  exact le_biSup (fun t : I → M ↦ (threeValEquiv M g hM).symm (t i)) hs

theorem truthSup_piTruthLE {I : Type w'} {S : Set (I → M)} {b : I → M}
    (hb : ∀ s ∈ S, piTruthLE M g hM I s b) : piTruthLE M g hM I (truthSup M g hM S) b := by
  rw [piTruthLE_def]; intro i
  rw [truthLE_def, truthSup_apply, (threeValEquiv M g hM).symm_apply_apply]
  exact iSup₂_le fun s hs ↦ (piTruthLE_def M g hM _ _ _).mp (hb s hs) i

end TruthOrder

section TruthOrderImplicit

variable {L : Language.{u, v}} {M : L.LogicalMatrix.{u, v, w}} {g : classicalPropLang →ᴸ L}
  (hM : IsSubclassicalMatrix g M)

theorem truthLE_antisymm {a b : M} (hab : truthLE M g hM a b) (hba : truthLE M g hM b a) :
    a = b :=
  (threeValEquiv M g hM).symm.injective
    (le_antisymm ((truthLE_def ..).mp hab) ((truthLE_def ..).mp hba))

theorem truthLE_trans {a b c : M} (hab : truthLE M g hM a b) (hbc : truthLE M g hM b c) :
    truthLE M g hM a c := by
  rw [truthLE_def] at hab hbc ⊢; exact le_trans hab hbc

@[simp, grind =] theorem truthLE_zeroVal_iff {a : M} :
    truthLE M g hM a (zeroVal M g hM) ↔ a = zeroVal M g hM := by
  rw [truthLE_def, threeValEquiv_symm_zeroVal, ThreeVal.le_zero_iff,
    ← threeValEquiv_symm_zeroVal M g hM, (threeValEquiv M g hM).symm.injective.eq_iff]

@[simp, grind =] theorem oneVal_truthLE_iff {a : M} :
    truthLE M g hM (oneVal M g hM) a ↔ a = oneVal M g hM := by
  rw [truthLE_def, threeValEquiv_symm_oneVal, ThreeVal.one_le_iff,
    ← threeValEquiv_symm_oneVal M g hM, (threeValEquiv M g hM).symm.injective.eq_iff]

@[grind =] theorem truthLE_halfVal_iff {a : M} :
    truthLE M g hM a (halfVal M g hM) ↔ a = zeroVal M g hM ∨ a = halfVal M g hM := by
  rcases eq_zeroVal_or_halfVal_or_oneVal M g hM a with rfl | rfl | rfl <;> simp [truthLE_def]

@[grind =] theorem halfVal_truthLE_iff {a : M} :
    truthLE M g hM (halfVal M g hM) a ↔ a = halfVal M g hM ∨ a = oneVal M g hM := by
  rcases eq_zeroVal_or_halfVal_or_oneVal M g hM a with rfl | rfl | rfl <;> simp [truthLE_def]

@[simp, grind =] theorem semNeg_truthLE_semNeg_iff {a b : M} :
    truthLE M g hM (semNeg g a) (semNeg g b) ↔ truthLE M g hM b a := by
  rcases eq_zeroVal_or_halfVal_or_oneVal M g hM a with rfl | rfl | rfl <;>
    rcases eq_zeroVal_or_halfVal_or_oneVal M g hM b with rfl | rfl | rfl <;> simp [truthLE_def]

theorem truthLE_iff_semAnd_eq_of_mem_bool {a b : M}
    (ha : a = zeroVal M g hM ∨ a = oneVal M g hM) (hb : b = zeroVal M g hM ∨ b = oneVal M g hM) :
    truthLE M g hM a b ↔ semAnd g a b = a := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

theorem deltaOneOp_truthLE_mono (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M) [DecidableEq M] {a b : M} (hab : truthLE M g hM a b) :
    truthLE M g hM (deltaOneOp M g hM a) (deltaOneOp M g hM b) := by
  rcases eq_zeroVal_or_halfVal_or_oneVal M g hM a with rfl | rfl | rfl
  · simp
  · simp
  · rw [(oneVal_truthLE_iff hM).mp hab, deltaOneOp_oneVal]; exact truthLE_refl M g hM _

theorem piTruthLE_antisymm {I : Type w'} {a b : I → M} (hab : piTruthLE M g hM I a b)
    (hba : piTruthLE M g hM I b a) : a = b :=
  funext fun i ↦ truthLE_antisymm hM ((piTruthLE_iff ..).mp hab i) ((piTruthLE_iff ..).mp hba i)

theorem piTruthLE_trans {I : Type w'} {a b c : I → M} (hab : piTruthLE M g hM I a b)
    (hbc : piTruthLE M g hM I b c) : piTruthLE M g hM I a c :=
  (piTruthLE_iff ..).mpr fun i ↦
    truthLE_trans hM ((piTruthLE_iff ..).mp hab i) ((piTruthLE_iff ..).mp hbc i)

theorem isoTruthLE_antisymm {I : Type w'} {C : L.Substructure (I → M)} {B : Type w₁}
    [L.Structure B] (h : B ≃[L] C) {a b : B} (hab : isoTruthLE M g hM h a b)
    (hba : isoTruthLE M g hM h b a) : a = b :=
  h.injective (Subtype.ext (piTruthLE_antisymm hM ((isoTruthLE_iff ..).mp hab)
    ((isoTruthLE_iff ..).mp hba)))

theorem isoTruthLE_trans {I : Type w'} {C : L.Substructure (I → M)} {B : Type w₁} [L.Structure B]
    (h : B ≃[L] C) {a b c : B} (hab : isoTruthLE M g hM h a b) (hbc : isoTruthLE M g hM h b c) :
    isoTruthLE M g hM h a c :=
  (isoTruthLE_iff ..).mpr (piTruthLE_trans hM ((isoTruthLE_iff ..).mp hab)
    ((isoTruthLE_iff ..).mp hbc))

theorem truthSup_eq_of_isLUB (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M) {I : Type w'} {S : Set (I → M)} {u : I → M}
    (hub : ∀ s ∈ S, piTruthLE M g hM I s u)
    (hlub : ∀ b : I → M, (∀ s ∈ S, piTruthLE M g hM I s b) → piTruthLE M g hM I u b) :
    u = truthSup M g hM S :=
  piTruthLE_antisymm hM (hlub _ fun _ hs ↦ piTruthLE_truthSup M g hM hs)
    (truthSup_piTruthLE M g hM hub)

end TruthOrderImplicit

/-! ### 2. Boolean Skeletons -/

section BooleanSkeleton

variable {L : Language.{u, v}} (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
  (hM : IsSubclassicalMatrix g M)

/-- Boolean skeleton `𝔅^{A^I}` of `I → M`: tuples taking values in `{0, 1}`. -/
noncomputable def boolSkeletonPower (I : Type w') : Set (I → M) :=
  {b : I → M | ∀ i : I, b i = zeroVal M g hM ∨ b i = oneVal M g hM}

/-- Definitional equality for `boolSkeletonPower`. -/
theorem boolSkeletonPower_def (I : Type w') :
    boolSkeletonPower M g hM I =
      {b : I → M | ∀ i : I, b i = zeroVal M g hM ∨ b i = oneVal M g hM} := by rfl

@[simp, grind =] theorem mem_boolSkeletonPower_iff {I : Type w'} {b : I → M} :
    b ∈ boolSkeletonPower M g hM I ↔
      ∀ i : I, b i = zeroVal M g hM ∨ b i = oneVal M g hM := by rfl

theorem mem_boolSkeletonPower_externalMatrix_iff {I : Type w'} (b : I → externalMatrix M g hM) :
    b ∈ boolSkeletonPower (externalMatrix M g hM) (externalClassicalHom g)
        (isSubclassicalMatrix_externalMatrix M g hM) I ↔
      (fun i ↦ externalToBase M g hM (b i)) ∈ boolSkeletonPower M g hM I := by
  simp only [mem_boolSkeletonPower_iff]
  exact forall_congr' fun i ↦ by
    rw [← externalToBase_zeroVal M g hM, ← externalToBase_oneVal M g hM,
      (externalToBase M g hM).injective.eq_iff, (externalToBase M g hM).injective.eq_iff]

/-- Boolean skeleton `𝔅^C` of a subalgebra `C ≤ I → M`. -/
noncomputable def boolSkeletonSub {I : Type w'} (C : L.Substructure (I → M)) : Set C :=
  {c : C | (c : I → M) ∈ boolSkeletonPower M g hM I}

/-- Definitional equality for `boolSkeletonSub`. -/
theorem boolSkeletonSub_def {I : Type w'} (C : L.Substructure (I → M)) :
    boolSkeletonSub M g hM C = {c : C | (c : I → M) ∈ boolSkeletonPower M g hM I} := by rfl

@[simp, grind =] theorem mem_boolSkeletonSub_iff {I : Type w'} {C : L.Substructure (I → M)}
    {c : C} : c ∈ boolSkeletonSub M g hM C ↔ (c : I → M) ∈ boolSkeletonPower M g hM I := by rfl

/-- Boolean skeleton `𝔅^B := h⁻¹[𝔅^C]` determined by `h : B ≃[L] C`. -/
noncomputable def boolSkeleton {I : Type w'} {C : L.Substructure (I → M)} {B : Type w₁}
    [L.Structure B] (h : B ≃[L] C) : Set B :=
  h ⁻¹' boolSkeletonSub M g hM C

/-- Definitional equality for `boolSkeleton`. -/
theorem boolSkeleton_def {I : Type w'} {C : L.Substructure (I → M)} {B : Type w₁} [L.Structure B]
    (h : B ≃[L] C) : boolSkeleton M g hM h = h ⁻¹' boolSkeletonSub M g hM C := by rfl

@[simp, grind =] theorem mem_boolSkeleton_iff {I : Type w'} {C : L.Substructure (I → M)}
    {B : Type w₁} [L.Structure B] (h : B ≃[L] C) {a : B} :
    a ∈ boolSkeleton M g hM h ↔ ((h a : C) : I → M) ∈ boolSkeletonPower M g hM I := by rfl

end BooleanSkeleton

section BooleanSkeletonOps

variable {L : Language.{u, v}} {M : L.LogicalMatrix.{u, v, w}} {g : classicalPropLang →ᴸ L}
  (hM : IsSubclassicalMatrix g M)

theorem piBool_truthLE_iff_semAnd_eq {I : Type w'} {a b : I → M}
    (ha : a ∈ boolSkeletonPower M g hM I) (hb : b ∈ boolSkeletonPower M g hM I) :
    piTruthLE M g hM I a b ↔ semAnd g a b = a := by
  rw [piTruthLE_iff, funext_iff]; rw [mem_boolSkeletonPower_iff] at ha hb
  exact forall_congr' fun i ↦ by
    rw [pi_semAnd]; exact truthLE_iff_semAnd_eq_of_mem_bool hM (ha i) (hb i)

theorem semNeg_mem_boolSkeletonPower {I : Type w'} {b : I → M}
    (hb : b ∈ boolSkeletonPower M g hM I) : semNeg g b ∈ boolSkeletonPower M g hM I := by
  rw [mem_boolSkeletonPower_iff] at hb ⊢; intro i; rw [pi_semNeg]
  rcases hb i with h0 | h1 <;> [right; left] <;> simp [*]

theorem semAnd_mem_boolSkeletonPower {I : Type w'} {a b : I → M}
    (ha : a ∈ boolSkeletonPower M g hM I) (hb : b ∈ boolSkeletonPower M g hM I) :
    semAnd g a b ∈ boolSkeletonPower M g hM I := by
  rw [mem_boolSkeletonPower_iff] at ha hb ⊢; intro i; rw [pi_semAnd]
  rcases ha i with h0 | h1 <;> rcases hb i with h0' | h1' <;> simp [*]

theorem semOr_mem_boolSkeletonPower {I : Type w'} {a b : I → M}
    (ha : a ∈ boolSkeletonPower M g hM I) (hb : b ∈ boolSkeletonPower M g hM I) :
    semOr g a b ∈ boolSkeletonPower M g hM I := by
  rw [mem_boolSkeletonPower_iff] at ha hb ⊢; intro i; rw [pi_semOr]
  rcases ha i with h0 | h1 <;> rcases hb i with h0' | h1' <;> simp [*]

theorem semAnd_semNeg_of_mem_boolSkeletonPower {I : Type w'} {b : I → M}
    (hb : b ∈ boolSkeletonPower M g hM I) : semAnd g b (semNeg g b) = fun _ ↦ zeroVal M g hM := by
  rw [mem_boolSkeletonPower_iff] at hb; funext i; rw [pi_semAnd, pi_semNeg]
  rcases hb i with h0 | h1 <;> simp [*]

theorem semOr_semNeg_of_mem_boolSkeletonPower {I : Type w'} {b : I → M}
    (hb : b ∈ boolSkeletonPower M g hM I) : semOr g b (semNeg g b) = fun _ ↦ oneVal M g hM := by
  rw [mem_boolSkeletonPower_iff] at hb; funext i; rw [pi_semOr, pi_semNeg]
  rcases hb i with h0 | h1 <;> simp [*]

theorem semNeg_mem_boolSkeletonSub {I : Type w'} {C : L.Substructure (I → M)} {c : C}
    (hc : c ∈ boolSkeletonSub M g hM C) : semNeg g c ∈ boolSkeletonSub M g hM C :=
  (mem_boolSkeletonSub_iff M g hM).mpr
    (by rw [coe_semNeg]; exact semNeg_mem_boolSkeletonPower hM hc)

theorem semAnd_mem_boolSkeletonSub {I : Type w'} {C : L.Substructure (I → M)} {c d : C}
    (hc : c ∈ boolSkeletonSub M g hM C) (hd : d ∈ boolSkeletonSub M g hM C) :
    semAnd g c d ∈ boolSkeletonSub M g hM C :=
  (mem_boolSkeletonSub_iff M g hM).mpr
    (by rw [coe_semAnd]; exact semAnd_mem_boolSkeletonPower hM hc hd)

theorem semOr_mem_boolSkeletonSub {I : Type w'} {C : L.Substructure (I → M)} {c d : C}
    (hc : c ∈ boolSkeletonSub M g hM C) (hd : d ∈ boolSkeletonSub M g hM C) :
    semOr g c d ∈ boolSkeletonSub M g hM C :=
  (mem_boolSkeletonSub_iff M g hM).mpr
    (by rw [coe_semOr]; exact semOr_mem_boolSkeletonPower hM hc hd)

/-- Packages `boolSkeletonSub M (LHom.id classicalPropLang) hM C` as a
`classicalPropLang.Substructure` of `C`. -/
noncomputable def boolSkeletonSub_classicalPropLang
    (M : classicalPropLang.LogicalMatrix.{0, 0, w})
    (hM : IsSubclassicalMatrix (LHom.id classicalPropLang) M) {I : Type w'}
    (C : classicalPropLang.Substructure (I → M)) :
    classicalPropLang.Substructure C where
  carrier := boolSkeletonSub M (LHom.id classicalPropLang) hM C
  fun_mem {n} f xs hxs := by
    cases f with
    | andSym =>
      have hxs' : xs = ![xs 0, xs 1] := funext fun i ↦ by fin_cases i <;> rfl
      rw [hxs']
      exact semAnd_mem_boolSkeletonSub hM (hxs 0) (hxs 1)
    | orSym =>
      have hxs' : xs = ![xs 0, xs 1] := funext fun i ↦ by fin_cases i <;> rfl
      rw [hxs']
      exact semOr_mem_boolSkeletonSub hM (hxs 0) (hxs 1)
    | negSym =>
      have hxs' : xs = ![xs 0] := funext fun i ↦ by fin_cases i; rfl
      rw [hxs']
      exact semNeg_mem_boolSkeletonSub hM (hxs 0)

/-- Definitional equality for the carrier of `boolSkeletonSub_classicalPropLang`. -/
theorem boolSkeletonSub_classicalPropLang_def
    (M : classicalPropLang.LogicalMatrix.{0, 0, w})
    (hM : IsSubclassicalMatrix (LHom.id classicalPropLang) M) {I : Type w'}
    (C : classicalPropLang.Substructure (I → M)) :
    (boolSkeletonSub_classicalPropLang M hM C : Set C) =
      boolSkeletonSub M (LHom.id classicalPropLang) hM C := by rfl

theorem mem_boolSkeletonSub_classicalPropLang_iff
    (M : classicalPropLang.LogicalMatrix.{0, 0, w})
    (hM : IsSubclassicalMatrix (LHom.id classicalPropLang) M) {I : Type w'}
    (C : classicalPropLang.Substructure (I → M)) {c : C} :
    c ∈ boolSkeletonSub_classicalPropLang M hM C ↔
      c ∈ boolSkeletonSub M (LHom.id classicalPropLang) hM C := by rfl

/-- Witness of a nonempty subalgebra `{½}` of `ThreeVal` (with `SK`-style operations) whose
Boolean skeleton is empty. -/
theorem exists_nonempty_substructure_empty_boolSkeleton :
    ∃ (S : classicalPropLang.Structure ThreeVal)
      (hM : IsSubclassicalMatrix (LHom.id classicalPropLang)
        (@LogicalMatrix.of classicalPropLang ThreeVal S {.one}))
      (C : classicalPropLang.Substructure
        (Fin 1 → @LogicalMatrix.of classicalPropLang ThreeVal S {.one})),
      (C : Set (Fin 1 → @LogicalMatrix.of classicalPropLang ThreeVal S {.one})) =
          {fun _ ↦ ThreeVal.half} ∧
        (C : Set (Fin 1 → @LogicalMatrix.of classicalPropLang ThreeVal S {.one})).Nonempty ∧
        boolSkeletonSub (@LogicalMatrix.of classicalPropLang ThreeVal S {.one})
          (LHom.id classicalPropLang) hM C = ∅ := by
  let S : classicalPropLang.Structure ThreeVal :=
    { funMap
        | .andSym, xs => min (xs 0) (xs 1)
        | .orSym, xs => max (xs 0) (xs 1)
        | .negSym, xs => (xs 0).neg
      RelMap r _ := isEmptyElim r }
  let M : classicalPropLang.LogicalMatrix.{0, 0, 0} :=
    @LogicalMatrix.of classicalPropLang ThreeVal S {.one}
  have hM : IsSubclassicalMatrix (LHom.id classicalPropLang) M := by
    have hFin : Finite M := inferInstanceAs (Finite ThreeVal)
    rw [isSubclassicalMatrix_iff]
    refine ⟨hFin, ThreeVal.nat_card, isMatrixSubreduct_iff.mpr ⟨?_, ?_⟩, ThreeVal.neg_neg⟩
    · refine
        { toFun := fun b ↦ ThreeVal.ofBool (b : Bool)
          inj' := fun _ _ h ↦ ThreeVal.ofBool_injective h
          map_fun' := fun {n} f xs ↦ by
            cases f with
            | andSym =>
              change ThreeVal.ofBool ((xs 0 : Bool) && (xs 1 : Bool)) =
                min (ThreeVal.ofBool (xs 0)) (ThreeVal.ofBool (xs 1))
              cases xs 0 <;> cases xs 1 <;> rfl
            | orSym =>
              change ThreeVal.ofBool ((xs 0 : Bool) || (xs 1 : Bool)) =
                max (ThreeVal.ofBool (xs 0)) (ThreeVal.ofBool (xs 1))
              cases xs 0 <;> cases xs 1 <;> rfl
            | negSym =>
              change ThreeVal.ofBool (!(xs 0 : Bool)) = (ThreeVal.ofBool (xs 0)).neg
              cases xs 0 <;> rfl
          map_rel' := fun r _ ↦ isEmptyElim r }
    · ext b; change (b = true) ↔ (ThreeVal.ofBool b = .one); cases b <;> simp
  let C : classicalPropLang.Substructure (Fin 1 → M) :=
    { carrier := {fun _ ↦ (ThreeVal.half : M)}
      fun_mem := fun {n} f xs hxs ↦ by
        cases f with
        | andSym =>
          have h0 : (xs 0 0 : ThreeVal) = ThreeVal.half :=
            congr_fun (Set.mem_singleton_iff.mp (hxs 0)) 0
          have h1 : (xs 1 0 : ThreeVal) = ThreeVal.half :=
            congr_fun (Set.mem_singleton_iff.mp (hxs 1)) 0
          ext i; rw [Fin.eq_zero i]
          change min (α := ThreeVal) (xs 0 0) (xs 1 0) = ThreeVal.half
          rw [h0, h1, min_self]
        | orSym =>
          have h0 : (xs 0 0 : ThreeVal) = ThreeVal.half :=
            congr_fun (Set.mem_singleton_iff.mp (hxs 0)) 0
          have h1 : (xs 1 0 : ThreeVal) = ThreeVal.half :=
            congr_fun (Set.mem_singleton_iff.mp (hxs 1)) 0
          ext i; rw [Fin.eq_zero i]
          change max (α := ThreeVal) (xs 0 0) (xs 1 0) = ThreeVal.half
          rw [h0, h1, max_self]
        | negSym =>
          have h0 : (xs 0 0 : ThreeVal) = ThreeVal.half :=
            congr_fun (Set.mem_singleton_iff.mp (hxs 0)) 0
          ext i; rw [Fin.eq_zero i]
          change (xs 0 0 : ThreeVal).neg = ThreeVal.half
          rw [h0, ThreeVal.neg_half] }
  have h0 : zeroVal M (LHom.id classicalPropLang) hM = ThreeVal.zero :=
    (zeroVal_eq hM (by change ThreeVal.neg .zero ≠ .zero; decide)
      (by change (ThreeVal.zero : ThreeVal) ∉ ({.one} : Set ThreeVal); simp)).symm
  have h1 : oneVal M (LHom.id classicalPropLang) hM = ThreeVal.one :=
    (oneVal_eq hM (by change ThreeVal.neg .one ≠ .one; decide)
      (by change (ThreeVal.one : ThreeVal) ∈ ({.one} : Set ThreeVal); simp)).symm
  refine ⟨S, hM, C, rfl, ⟨fun _ ↦ ThreeVal.half, Set.mem_singleton _⟩, ?_⟩
  ext c; simp only [mem_boolSkeletonSub_iff, mem_boolSkeletonPower_iff, Set.mem_empty_iff_false,
    iff_false, not_forall]
  refine ⟨0, ?_⟩
  have hc0 : (c : Fin 1 → M) 0 = ThreeVal.half := congr_fun (Set.mem_singleton_iff.mp c.2) 0
  rw [hc0, h0, h1]
  rintro (h | h) <;> cases h

/-- Under `HasQuasivarietyAlg`, every `B ∈ Alg(M.logic Var)` is isomorphic to `C ≤ I → M`. -/
theorem exists_iso_substructure_pi_of_mem_algClass {M : L.LogicalMatrix.{u, v, w}} {Var : Type uV}
    (hAlg : HasQuasivarietyAlg M (M.logic Var)) {B : Type w} [L.Structure B]
    (hB : Bundled.of (c := L.Structure) B ∈ (M.logic Var).algClass.{u, v, uV, w}) :
    ∃ (I : Type w) (C : L.Substructure (I → M)), Nonempty (B ≃[L] C) := by
  rw [hasQuasivarietyAlg_iff.mp hAlg] at hB; exact mem_classISP_singleton_iff.mp hB

theorem semNeg_mem_boolSkeleton {I : Type w'} {C : L.Substructure (I → M)} {B : Type w₁}
    [L.Structure B] {h : B ≃[L] C} {a : B} (ha : a ∈ boolSkeleton M g hM h) :
    semNeg g a ∈ boolSkeleton M g hM h := by
  rw [boolSkeleton_def, Set.mem_preimage, map_semNeg g h]; exact semNeg_mem_boolSkeletonSub hM ha

theorem semAnd_mem_boolSkeleton {I : Type w'} {C : L.Substructure (I → M)} {B : Type w₁}
    [L.Structure B] {h : B ≃[L] C} {a b : B} (ha : a ∈ boolSkeleton M g hM h)
    (hb : b ∈ boolSkeleton M g hM h) : semAnd g a b ∈ boolSkeleton M g hM h := by
  rw [boolSkeleton_def, Set.mem_preimage, map_semAnd g h]
  exact semAnd_mem_boolSkeletonSub hM ha hb

theorem semOr_mem_boolSkeleton {I : Type w'} {C : L.Substructure (I → M)} {B : Type w₁}
    [L.Structure B] {h : B ≃[L] C} {a b : B} (ha : a ∈ boolSkeleton M g hM h)
    (hb : b ∈ boolSkeleton M g hM h) : semOr g a b ∈ boolSkeleton M g hM h := by
  rw [boolSkeleton_def, Set.mem_preimage, map_semOr g h]; exact semOr_mem_boolSkeletonSub hM ha hb

theorem semAnd_semNeg_coe_of_mem_boolSkeleton {I : Type w'} {C : L.Substructure (I → M)}
    {B : Type w₁} [L.Structure B] {h : B ≃[L] C} {a : B} (ha : a ∈ boolSkeleton M g hM h) :
    ((h (semAnd g a (semNeg g a)) : C) : I → M) = fun _ ↦ zeroVal M g hM := by
  rw [map_semAnd g h, map_semNeg g h, coe_semAnd, coe_semNeg]
  exact semAnd_semNeg_of_mem_boolSkeletonPower hM ha

theorem semOr_semNeg_coe_of_mem_boolSkeleton {I : Type w'} {C : L.Substructure (I → M)}
    {B : Type w₁} [L.Structure B] {h : B ≃[L] C} {a : B} (ha : a ∈ boolSkeleton M g hM h) :
    ((h (semOr g a (semNeg g a)) : C) : I → M) = fun _ ↦ oneVal M g hM := by
  rw [map_semOr g h, map_semNeg g h, coe_semOr, coe_semNeg]
  exact semOr_semNeg_of_mem_boolSkeletonPower hM ha

end BooleanSkeletonOps

/-! ### 3. Conuclei, Boolean Conuclei, and Completability -/

section ConucleusDefs

variable {L : Language.{u, v}} (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
  (hM : IsSubclassicalMatrix g M)

/-- A *conucleus* on `B` relative to `h : B ≃[L] C ≤ I → M`. -/
noncomputable def IsConucleus {I : Type w'} {C : L.Substructure (I → M)} {B : Type w₁}
    [L.Structure B] (h : B ≃[L] C) (σ : B → B) : Prop :=
  (∀ ⦃a b : B⦄, isoTruthLE M g hM h a b → isoTruthLE M g hM h (σ a) (σ b)) ∧
    (∀ a : B, isoTruthLE M g hM h (σ a) a) ∧
    (∀ a b : B, isoTruthLE M g hM h (semAnd g (σ a) (σ b)) (σ (semAnd g a b))) ∧
    (∀ a : B, σ (σ a) = σ a)

/-- Definitional equality for `IsConucleus`. -/
theorem isConucleus_def {I : Type w'} {C : L.Substructure (I → M)} {B : Type w₁} [L.Structure B]
    (h : B ≃[L] C) (σ : B → B) :
    IsConucleus M g hM h σ =
      ((∀ ⦃a b : B⦄, isoTruthLE M g hM h a b → isoTruthLE M g hM h (σ a) (σ b)) ∧
        (∀ a : B, isoTruthLE M g hM h (σ a) a) ∧
        (∀ a b : B, isoTruthLE M g hM h (semAnd g (σ a) (σ b)) (σ (semAnd g a b))) ∧
        (∀ a : B, σ (σ a) = σ a)) := by rfl

@[grind =] theorem isConucleus_iff {I : Type w'} {C : L.Substructure (I → M)} {B : Type w₁}
    [L.Structure B] {h : B ≃[L] C} {σ : B → B} :
    IsConucleus M g hM h σ ↔
      (∀ ⦃a b : B⦄, isoTruthLE M g hM h a b → isoTruthLE M g hM h (σ a) (σ b)) ∧
        (∀ a : B, isoTruthLE M g hM h (σ a) a) ∧
        (∀ a b : B, isoTruthLE M g hM h (semAnd g (σ a) (σ b)) (σ (semAnd g a b))) ∧
        (∀ a : B, σ (σ a) = σ a) := by rfl

/-- A conucleus `σ` is *Boolean* when `Set.range σ = boolSkeleton`. -/
noncomputable def IsBooleanConucleus {I : Type w'} {C : L.Substructure (I → M)} {B : Type w₁}
    [L.Structure B] (h : B ≃[L] C) (σ : B → B) : Prop :=
  IsConucleus M g hM h σ ∧ Set.range σ = boolSkeleton M g hM h

/-- Definitional equality for `IsBooleanConucleus`. -/
theorem isBooleanConucleus_def {I : Type w'} {C : L.Substructure (I → M)} {B : Type w₁}
    [L.Structure B] (h : B ≃[L] C) (σ : B → B) :
    IsBooleanConucleus M g hM h σ =
      (IsConucleus M g hM h σ ∧ Set.range σ = boolSkeleton M g hM h) := by rfl

@[grind =] theorem isBooleanConucleus_iff {I : Type w'} {C : L.Substructure (I → M)} {B : Type w₁}
    [L.Structure B] {h : B ≃[L] C} {σ : B → B} :
    IsBooleanConucleus M g hM h σ ↔
      IsConucleus M g hM h σ ∧ Set.range σ = boolSkeleton M g hM h := by rfl

/-- A map `σ` is *complete* when `⋁^{A^I} {b ∈ 𝔅^{A^I} : b ≼ h(a)} ∈ (h ∘ σ)[B]`. -/
noncomputable def IsCompleteConucleus {I : Type w'} {C : L.Substructure (I → M)} {B : Type w₁}
    [L.Structure B] (h : B ≃[L] C) (σ : B → B) : Prop :=
  ∀ a : B, truthSup M g hM {b : I → M |
      b ∈ boolSkeletonPower M g hM I ∧ piTruthLE M g hM I b ((h a : C) : I → M)} ∈
    (fun x : B ↦ ((h x : C) : I → M)) '' Set.range σ

/-- Definitional equality for `IsCompleteConucleus`. -/
theorem isCompleteConucleus_def {I : Type w'} {C : L.Substructure (I → M)} {B : Type w₁}
    [L.Structure B] (h : B ≃[L] C) (σ : B → B) :
    IsCompleteConucleus M g hM h σ =
      (∀ a : B, truthSup M g hM {b : I → M |
          b ∈ boolSkeletonPower M g hM I ∧ piTruthLE M g hM I b ((h a : C) : I → M)} ∈
        (fun x : B ↦ ((h x : C) : I → M)) '' Set.range σ) := by rfl

@[grind =] theorem isCompleteConucleus_iff {I : Type w'} {C : L.Substructure (I → M)}
    {B : Type w₁} [L.Structure B] {h : B ≃[L] C} {σ : B → B} :
    IsCompleteConucleus M g hM h σ ↔
      ∀ a : B, truthSup M g hM {b : I → M |
          b ∈ boolSkeletonPower M g hM I ∧ piTruthLE M g hM I b ((h a : C) : I → M)} ∈
        (fun x : B ↦ ((h x : C) : I → M)) '' Set.range σ := by rfl

/-- `B` *admits a complete Boolean conucleus* when `B ≃[L] C ≤ I → M` carries one. -/
noncomputable def AdmitsCompleteBooleanConucleus (B : Type w) [L.Structure B] : Prop :=
  ∃ (I : Type w) (C : L.Substructure (I → M)) (h : B ≃[L] C) (σ : B → B),
    IsBooleanConucleus M g hM h σ ∧ IsCompleteConucleus M g hM h σ

/-- Definitional equality for `AdmitsCompleteBooleanConucleus`. -/
theorem admitsCompleteBooleanConucleus_def (B : Type w) [L.Structure B] :
    AdmitsCompleteBooleanConucleus M g hM B =
      (∃ (I : Type w) (C : L.Substructure (I → M)) (h : B ≃[L] C) (σ : B → B),
        IsBooleanConucleus M g hM h σ ∧ IsCompleteConucleus M g hM h σ) := by rfl

@[grind =] theorem admitsCompleteBooleanConucleus_iff (B : Type w) [L.Structure B] :
    AdmitsCompleteBooleanConucleus M g hM B ↔
      ∃ (I : Type w) (C : L.Substructure (I → M)) (h : B ≃[L] C) (σ : B → B),
        IsBooleanConucleus M g hM h σ ∧ IsCompleteConucleus M g hM h σ := by rfl

end ConucleusDefs

section ConucleusProjections

variable {L : Language.{u, v}} {M : L.LogicalMatrix.{u, v, w}} {g : classicalPropLang →ᴸ L}
  {hM : IsSubclassicalMatrix g M} {I : Type w'} {C : L.Substructure (I → M)} {B : Type w₁}
  [L.Structure B] {h : B ≃[L] C} {σ : B → B}

theorem IsConucleus.mono (hσ : IsConucleus M g hM h σ) {a b : B} (hab : isoTruthLE M g hM h a b) :
    isoTruthLE M g hM h (σ a) (σ b) := ((isConucleus_iff M g hM).mp hσ).1 hab

theorem IsConucleus.le_self (hσ : IsConucleus M g hM h σ) (a : B) :
    isoTruthLE M g hM h (σ a) a := ((isConucleus_iff M g hM).mp hσ).2.1 a

theorem IsConucleus.and_le (hσ : IsConucleus M g hM h σ) (a b : B) :
    isoTruthLE M g hM h (semAnd g (σ a) (σ b)) (σ (semAnd g a b)) :=
  ((isConucleus_iff M g hM).mp hσ).2.2.1 a b

theorem IsConucleus.idem (hσ : IsConucleus M g hM h σ) (a : B) : σ (σ a) = σ a :=
  ((isConucleus_iff M g hM).mp hσ).2.2.2 a

theorem IsBooleanConucleus.isConucleus (hσ : IsBooleanConucleus M g hM h σ) :
    IsConucleus M g hM h σ := ((isBooleanConucleus_iff M g hM).mp hσ).1

theorem IsBooleanConucleus.range_eq (hσ : IsBooleanConucleus M g hM h σ) :
    Set.range σ = boolSkeleton M g hM h := ((isBooleanConucleus_iff M g hM).mp hσ).2

theorem IsBooleanConucleus.apply_mem_boolSkeleton (hσ : IsBooleanConucleus M g hM h σ) (a : B) :
    σ a ∈ boolSkeleton M g hM h := hσ.range_eq ▸ ⟨a, rfl⟩

theorem IsBooleanConucleus.apply_eq_self (hσ : IsBooleanConucleus M g hM h σ) {a : B}
    (ha : a ∈ boolSkeleton M g hM h) : σ a = a := by
  rw [← hσ.range_eq] at ha; rcases ha with ⟨b, rfl⟩; exact hσ.isConucleus.idem b

/-- Whenever `B` is nonempty and carries a Boolean conucleus `σ`, its Boolean skeleton is
nonempty. -/
theorem nonempty_boolSkeleton_of_isBooleanConucleus [Nonempty B]
    (hσ : IsBooleanConucleus M g hM h σ) : (boolSkeleton M g hM h).Nonempty := by
  obtain ⟨b⟩ := ‹Nonempty B›
  exact ⟨σ b, hσ.apply_mem_boolSkeleton b⟩

end ConucleusProjections

end Papers.arxiv_2502_08257
