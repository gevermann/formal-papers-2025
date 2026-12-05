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

public import Papers.arxiv_2502_08257.CanonicalValues

/-!
# Three-Valuedness, Fixed-Algebra Logic Pairs, and External Versions

Reusable three-valuedness theorems (`isNValuedAt_three_of_halfVal_mem`,
`isNValuedAt_three_of_halfVal_notMem`), Assumption 1 (`HasQuasivarietyAlg`), the fixed-algebra
logic pair `(matrixOne, matrixHalf)` / `(logicOne, logicHalf)`, and the external language
expansion `ExternalLang L` by `Δ₁`, derived operators `extDeltaOne`, `extDeltaZero`,
`extDeltaHalf`, explicit expansion carrier `WithDeltaOne`, external matrix `externalMatrix`,
external logics `externalLogic`, `externalLogicOne`, `externalLogicHalf`, conservative extension,
three-valuedness of `Lᵉ`, and `AdmitsExternalStructure` following Massimiliano Carrara and Michele
Pra Baldi, *The external version of a subclassical logic* (`arXiv:2502.08257v1`).

## Main declarations

- `Papers.arxiv_2502_08257.isNValuedAt_three_of_halfVal_mem`,
  `Papers.arxiv_2502_08257.isNValuedAt_three_of_halfVal_notMem`: reusable three-valuedness
  criteria for paraconsistent and strict-designate subclassical matrices.
- `Papers.arxiv_2502_08257.HasQuasivarietyAlg`,
  `Papers.arxiv_2502_08257.hasQuasivarietyAlg_iff_algClass_subset_classISP`: Assumption 1.
- `Papers.arxiv_2502_08257.matrixOne`, `Papers.arxiv_2502_08257.matrixHalf`,
  `Papers.arxiv_2502_08257.logicOne`, `Papers.arxiv_2502_08257.logicHalf`:
  fixed-algebra pair `(L₁, L_{1/2})`.
- `Papers.arxiv_2502_08257.ExternalFunc`, `Papers.arxiv_2502_08257.ExternalLang`,
  `Papers.arxiv_2502_08257.externalIncl`, `Papers.arxiv_2502_08257.externalClassicalHom`,
  `Papers.arxiv_2502_08257.extDeltaOne`, `Papers.arxiv_2502_08257.extDeltaZero`,
  `Papers.arxiv_2502_08257.extDeltaHalf`, `Papers.arxiv_2502_08257.semDeltaOne`,
  `Papers.arxiv_2502_08257.WithDeltaOne`, `Papers.arxiv_2502_08257.deltaOneOp`,
  `Papers.arxiv_2502_08257.externalMatrix`, `Papers.arxiv_2502_08257.externalLogic`,
  `Papers.arxiv_2502_08257.externalLogicOne`, `Papers.arxiv_2502_08257.externalLogicHalf`,
  `Papers.arxiv_2502_08257.AdmitsExternalStructure`,
  `Papers.arxiv_2502_08257.admitsExternalStructure_iff_exists_withDeltaOne`: external language
  expansion, external logics, conservative extension, three-valuedness of `Lᵉ`, and expandability.

## Source correspondence

- Paper: Massimiliano Carrara and Michele Pra Baldi, *The external version of a subclassical logic*
  (`arXiv:2502.08257`, `main.tex`).
- `\label{Sec: external version}`: fixed-algebra pairs (`matrixOne`, `matrixHalf`, `logicOne`,
  `logicHalf`).
- `\label{def: sublcassical logic}`: `isNValuedAt_three_of_halfVal_mem`,
  `isNValuedAt_three_of_halfVal_notMem`.
- `\label{Assumption: Alg}`: `HasQuasivarietyAlg`,
  `hasQuasivarietyAlg_iff_algClass_subset_classISP`.
- `\label{def: external version 3-val logic}`: `ExternalFunc`, `ExternalLang`, `externalIncl`,
  `externalClassicalHom`, `extDeltaOne`, `extDeltaZero`, `extDeltaHalf`, `semDeltaOne`,
  `WithDeltaOne`, `deltaOneOp`, `externalMatrix`, `externalLogic`, `externalLogicOne`,
  `externalLogicHalf`, `AdmitsExternalStructure`, `admitsExternalStructure_iff_exists_withDeltaOne`,
  `externalLogic_entails_onTerm_iff`, `isSubclassicalMatrix_externalMatrix`,
  `isNValuedAt_three_externalLogic`, `isSubclassicalDefiningMatrix_externalMatrix`.

## Formalization Notes

None for the definitions in this file.
-/

@[expose] public section

universe u v uV uV' w w' w₁ w₂

namespace Papers.arxiv_2502_08257

open FirstOrder Language LogicalMatrix
open CategoryTheory (Bundled)

section ThreeValuedAndPairs

variable {L : Language.{u, v}}

private lemma exists_designated_and_notMem_of_characteristic {g : classicalPropLang →ᴸ L}
    {M N : L.LogicalMatrix.{u, v, w}} (hM : IsSubclassicalMatrix g M) {Var : Type uV}
    [Nontrivial Var] (hChar : N.IsCharacteristicFor (M.logic Var)) :
    (∃ t : N, t ∈ N.designated) ∧ (∃ f : N, f ∉ N.designated) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne Var
  refine ⟨?_, ?_⟩
  · by_contra hno; push Not at hno
    have hN_ent : N.Entails ({Term.var x} : Set (L.Term Var)) (Term.var y) :=
      entails_iff.mpr fun u hu ↦ False.elim (hno (u x) (hu (Term.var x) (Set.mem_singleton _)))
    have hM_ent : M.Entails {Term.var x} (Term.var y) :=
      logic_entails M |>.mp ((hChar {Term.var x} (Term.var y)).mpr hN_ent)
    classical
    let v : Var → M := fun z ↦ if z = x then oneVal M g hM else zeroVal M g hM
    have hy : v y ∈ M.designated := entails_iff.mp hM_ent v fun γ hγ ↦ by
      rw [Set.mem_singleton_iff.mp hγ]; simp [v, oneVal_mem_designated M g hM]
    simp only [v, hxy.symm, ↓reduceIte] at hy
    exact zeroVal_notMem_designated M g hM hy
  · by_contra hno; push Not at hno
    have hM_ent : M.Entails (∅ : Set (L.Term Var)) (Term.var x) :=
      logic_entails M |>.mp ((hChar ∅ (Term.var x)).mpr ((N.entails_empty).mpr fun u ↦ hno (u x)))
    exact zeroVal_notMem_designated M g hM
      ((M.entails_empty).mp hM_ent fun _ ↦ zeroVal M g hM)

private lemma two_card_structure_of_characteristic {g : classicalPropLang →ᴸ L}
    {M N : L.LogicalMatrix.{u, v, w}} (hM : IsSubclassicalMatrix g M) {Var : Type uV}
    [Nontrivial Var] [Finite N] (hChar : N.IsCharacteristicFor (M.logic Var))
    (hlt : ¬ 3 ≤ Nat.card N) :
    ∃ t f : N, t ≠ f ∧ N.designated = {t} ∧ (∀ z : N, z = t ∨ z = f) ∧
      semNeg g t = f ∧ semNeg g f = t := by
  classical
  obtain ⟨⟨t, ht⟩, ⟨f, hf⟩⟩ := exists_designated_and_notMem_of_characteristic hM hChar
  have htf : t ≠ f := fun h ↦ hf (h ▸ ht)
  let _ : Fintype N := Fintype.ofFinite N
  have hcard_le : Fintype.card N ≤ 2 := by
    have := Nat.card_eq_fintype_card (α := N); omega
  have hpair_univ : ({t, f} : Finset N) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by rw [Finset.card_univ, Finset.card_pair htf]; omega)
  have hexh : ∀ z : N, z = t ∨ z = f := fun z ↦ by
    have hz : z ∈ ({t, f} : Finset N) := hpair_univ ▸ Finset.mem_univ z
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact Or.inl rfl
    · exact Or.inr (Finset.mem_singleton.mp hz')
  have hdes : N.designated = {t} := Set.ext fun z ↦
    ⟨fun hz ↦ Set.mem_singleton_iff.mpr ((hexh z).resolve_right fun hzf ↦ hf (hzf ▸ hz)),
     fun hz ↦ (Set.mem_singleton_iff.mp hz) ▸ ht⟩
  obtain ⟨x, _, _⟩ := exists_pair_ne Var
  have hnt_ne_t : semNeg g t ≠ t := by
    intro hnt
    have hN_neg : N.Entails ({Term.var x} : Set (L.Term Var)) (fragNeg g (Term.var x)) := by
      rw [entails_iff]; intro u hu
      have hux : u x = t := by simpa [hdes] using hu (Term.var x) (Set.mem_singleton _)
      simp [hdes, hux, hnt]
    have hM_neg : M.Entails {Term.var x} (fragNeg g (Term.var x)) :=
      logic_entails M |>.mp ((hChar _ _).mpr hN_neg)
    have h0mem : semNeg g (oneVal M g hM) ∈ M.designated := by
      simpa using entails_iff.mp hM_neg (fun _ ↦ oneVal M g hM) fun γ hγ ↦ by
        rw [Set.mem_singleton_iff.mp hγ]; exact oneVal_mem_designated M g hM
    rw [semNeg_oneVal M g hM] at h0mem
    exact zeroVal_notMem_designated M g hM h0mem
  have hnt : semNeg g t = f := (hexh (semNeg g t)).resolve_left hnt_ne_t
  have hM_dneg : M.Entails ({Term.var x} : Set (L.Term Var))
      (fragNeg g (fragNeg g (Term.var x))) := by
    rw [entails_iff]; intro v hv
    simpa [IsSubclassicalMatrix.semNeg_semNeg hM (v x)] using hv (Term.var x) (Set.mem_singleton _)
  have hnf_mem : semNeg g (semNeg g t) ∈ N.designated := by
    simpa using entails_iff.mp ((hChar _ _).mp (logic_entails M |>.mpr hM_dneg))
      (fun _ ↦ t) fun γ hγ ↦ by rw [Set.mem_singleton_iff.mp hγ]; exact ht
  rw [hnt, hdes, Set.mem_singleton_iff] at hnf_mem
  exact ⟨t, f, htf, hdes, hexh, hnt, hnf_mem⟩

/-- **Paraconsistent 3-Valuedness Theorem**: over nontrivial `Var`, every subclassical matrix `M`
with `halfVal M g hM ∈ M.designated` induces a `3`-valued logic. -/
theorem isNValuedAt_three_of_halfVal_mem (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M)
    (hhalf : halfVal M g hM ∈ M.designated) (Var : Type uV) [Nontrivial Var] :
    (M.logic Var).IsNValuedAt.{u, v, uV, w} 3 := by
  refine VarSententialLogic.isNValuedAt_iff.mpr
    ⟨⟨M, IsSubclassicalMatrix.finite hM, M.isCharacteristicFor_logic Var,
      isReducedModelOf_logic_of_isSubclassicalMatrix M g hM Var,
      IsSubclassicalMatrix.natCard_eq hM⟩,
     fun N hFin hChar _ ↦ ?_⟩
  by_contra hlt
  obtain ⟨t, f, htf, hdes, _, hnt, _⟩ :=
    @two_card_structure_of_characteristic L g M N hM Var _ hFin hChar hlt
  obtain ⟨x, y, hxy⟩ := exists_pair_ne Var
  have hN_efq : N.Entails ({Term.var x, fragNeg g (Term.var x)} : Set (L.Term Var))
      (Term.var y) := by
    rw [entails_iff]; intro u hu
    have hux : u x = t := by simpa [hdes] using hu (Term.var x) (Set.mem_insert _ _)
    have hnux : semNeg g (u x) = t := by
      simpa [hdes] using hu (fragNeg g (Term.var x)) (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rw [hux, hnt] at hnux; exact False.elim (htf hnux.symm)
  have hM_efq : M.Entails {Term.var x, fragNeg g (Term.var x)} (Term.var y) :=
    logic_entails M |>.mp ((hChar _ _).mpr hN_efq)
  classical
  let v : Var → M := fun z ↦ if z = x then halfVal M g hM else zeroVal M g hM
  have hy_mem : v y ∈ M.designated := entails_iff.mp hM_efq v fun γ hγ ↦ by
    rcases Set.mem_insert_iff.mp hγ with rfl | hγ'
    · simp [v, hhalf]
    · rw [Set.mem_singleton_iff.mp hγ']; simp [v, halfVal_spec M g hM, hhalf]
  simp only [v, hxy.symm, ↓reduceIte] at hy_mem
  exact zeroVal_notMem_designated M g hM hy_mem

/-- **Strict-Designate (`F = {1}`) 3-Valuedness Theorem**: over nontrivial `Var`, every subclassical
matrix `M` with `halfVal ∉ M.designated`, `semOr g halfVal halfVal ≠ oneVal`, and right-unit
symmetry `∀ a b, semOr g a b = oneVal → semOr g b a = oneVal` induces a `3`-valued logic. -/
theorem isNValuedAt_three_of_halfVal_notMem (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M)
    (hhalf : halfVal M g hM ∉ M.designated)
    (hor_half : semOr g (halfVal M g hM) (halfVal M g hM) ≠ oneVal M g hM)
    (hor_symm : ∀ a b : M, semOr g a b = oneVal M g hM → semOr g b a = oneVal M g hM)
    (Var : Type uV) [Nontrivial Var] :
    (M.logic Var).IsNValuedAt.{u, v, uV, w} 3 := by
  refine VarSententialLogic.isNValuedAt_iff.mpr
    ⟨⟨M, IsSubclassicalMatrix.finite hM, M.isCharacteristicFor_logic Var,
      isReducedModelOf_logic_of_isSubclassicalMatrix M g hM Var,
      IsSubclassicalMatrix.natCard_eq hM⟩,
     fun N hFin hChar _ ↦ ?_⟩
  by_contra hlt
  obtain ⟨t, f, htf, hdes, hexh, hnt, hnf⟩ :=
    @two_card_structure_of_characteristic L g M N hM Var _ hFin hChar hlt
  obtain ⟨x, _, _⟩ := exists_pair_ne Var
  have hM_des : M.designated = {oneVal M g hM} := (designated_eq_singleton_iff M g hM).mpr hhalf
  have hN_not_em : ¬ N.Entails (∅ : Set (L.Term Var))
      (fragOr g (Term.var x) (fragNeg g (Term.var x))) := by
    intro hN_em
    have hM_em : M.Entails (∅ : Set (L.Term Var))
        (fragOr g (Term.var x) (fragNeg g (Term.var x))) :=
      (logic_entails M).mp ((hChar ∅ (fragOr g (Term.var x) (fragNeg g (Term.var x)))).mpr hN_em)
    have hmem : semOr g (halfVal M g hM) (semNeg g (halfVal M g hM)) ∈ M.designated := by
      simpa using (M.entails_empty).mp hM_em (fun _ ↦ halfVal M g hM)
    rw [halfVal_spec M g hM, hM_des, Set.mem_singleton_iff] at hmem; exact hor_half hmem
  have hM_right_or : M.Entails ({fragNeg g (Term.var x)} : Set (L.Term Var))
      (fragOr g (Term.var x) (fragNeg g (Term.var x))) := by
    rw [entails_iff]; intro v hv
    have hnx1 : semNeg g (v x) = oneVal M g hM := by
      simpa [hM_des] using hv (fragNeg g (Term.var x)) (Set.mem_singleton _)
    have hx0 : v x = zeroVal M g hM := by
      have := congrArg (semNeg g) hnx1
      rwa [IsSubclassicalMatrix.semNeg_semNeg hM, semNeg_oneVal M g hM] at this
    simp [hM_des, hx0]
  have hN_ft : semOr g f t = t := by
    have hmem := entails_iff.mp ((hChar _ _).mp (logic_entails M |>.mpr hM_right_or))
      (fun _ ↦ f) fun γ hγ ↦ by rw [Set.mem_singleton_iff.mp hγ, hdes]; simp [hnf]
    simpa [hdes, hnf] using hmem
  have hM_symm : M.Entails ({fragOr g (Term.var x) (fragNeg g (Term.var x))} : Set (L.Term Var))
      (fragOr g (fragNeg g (Term.var x)) (Term.var x)) := by
    rw [entails_iff]; intro v hv
    have hmem : semOr g (v x) (semNeg g (v x)) = oneVal M g hM := by
      simpa [hM_des] using hv (fragOr g (Term.var x) (fragNeg g (Term.var x))) (Set.mem_singleton _)
    simpa [hM_des] using hor_symm _ _ hmem
  have hN_tf_ne_t : semOr g t f ≠ t := by
    intro htf_or; apply hN_not_em; rw [N.entails_empty]; intro u
    rcases hexh (u x) with hxt | hxf
    · simp [hdes, hxt, hnt, htf_or]
    · simp [hdes, hxf, hnf, hN_ft]
  have hN_tf : semOr g t f = f := (hexh (semOr g t f)).resolve_left hN_tf_ne_t
  have hN_ft' : semOr g t f = t := by
    have hmem := entails_iff.mp ((hChar _ _).mp (logic_entails M |>.mpr hM_symm))
      (fun _ ↦ f) fun γ hγ ↦ by rw [Set.mem_singleton_iff.mp hγ, hdes]; simp [hnf, hN_ft]
    simpa [hdes, hnf] using hmem
  exact htf (hN_ft'.symm.trans hN_tf)

/-! #### Assumption 1 (`HasQuasivarietyAlg`) and Fixed-Algebra Pair `(L₁, L_{1/2})` -/

/-- **Assumption 1**: `Λ.algClass` at universe `w` equals `classISP {Bundled.of M}`. -/
def HasQuasivarietyAlg (M : L.LogicalMatrix.{u, v, w}) {Var : Type uV}
    (Λ : L.VarSententialLogic Var) : Prop :=
  Λ.algClass.{u, v, uV, w} = classISP {Bundled.of (c := L.Structure) M}
/-- Definitional equality for `LogicalMatrix.HasQuasivarietyAlg`. -/
theorem hasQuasivarietyAlg_def (M : L.LogicalMatrix.{u, v, w}) {Var : Type uV}
    (Λ : L.VarSententialLogic Var) :
    HasQuasivarietyAlg M Λ =
      (Λ.algClass.{u, v, uV, w} = classISP {Bundled.of (c := L.Structure) M}) := rfl
@[grind =] theorem hasQuasivarietyAlg_iff {M : L.LogicalMatrix.{u, v, w}} {Var : Type uV}
    {Λ : L.VarSententialLogic Var} :
    HasQuasivarietyAlg M Λ ↔
      Λ.algClass.{u, v, uV, w} = classISP {Bundled.of (c := L.Structure) M} := Iff.rfl

/-- For any subclassical matrix `M`, `HasQuasivarietyAlg` reduces to `algClass ⊆ classISP`. -/
theorem hasQuasivarietyAlg_iff_algClass_subset_classISP (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) (Var : Type uV) :
    HasQuasivarietyAlg M (M.logic Var) ↔
      (M.logic Var).algClass.{u, v, uV, w} ⊆ classISP {Bundled.of (c := L.Structure) M} :=
  ⟨fun h ↦ h.le, fun hsub ↦ Set.Subset.antisymm hsub
    (classISP_subset_algClass_of_isSubclassicalMatrix M g hM Var)⟩

/-- Strict-designate matrix `⟨A, {1}⟩` sharing the underlying `L`-algebra of `M`. -/
noncomputable def matrixOne (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M) : L.LogicalMatrix.{u, v, w} :=
  LogicalMatrix.of L M {oneVal M g hM}
theorem matrixOne_def (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M) :
    matrixOne M g hM = LogicalMatrix.of L M {oneVal M g hM} := rfl
@[simp] theorem coe_matrixOne (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M) : (matrixOne M g hM : Type w) = M := rfl
@[simp, grind =] theorem designated_matrixOne (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) :
    (matrixOne M g hM).designated = {oneVal M g hM} := rfl

/-- Paraconsistent matrix `⟨A, {1, ½}⟩` sharing the underlying `L`-algebra of `M`. -/
noncomputable def matrixHalf (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M) : L.LogicalMatrix.{u, v, w} :=
  LogicalMatrix.of L M {oneVal M g hM, halfVal M g hM}
theorem matrixHalf_def (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M) :
    matrixHalf M g hM = LogicalMatrix.of L M {oneVal M g hM, halfVal M g hM} := rfl
@[simp] theorem coe_matrixHalf (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M) : (matrixHalf M g hM : Type w) = M := rfl
@[simp, grind =] theorem designated_matrixHalf (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) :
    (matrixHalf M g hM).designated = {oneVal M g hM, halfVal M g hM} := rfl

/-- Strict-designate logic `L₁` induced by `matrixOne M g hM`. -/
noncomputable def logicOne (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M) (Var : Type uV) : L.VarSententialLogic Var :=
  (matrixOne M g hM).logic Var
theorem logicOne_def (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M) (Var : Type uV) :
    logicOne M g hM Var = (matrixOne M g hM).logic Var := rfl

/-- Paraconsistent logic `L_{1/2}` induced by `matrixHalf M g hM`. -/
noncomputable def logicHalf (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M) (Var : Type uV) : L.VarSententialLogic Var :=
  (matrixHalf M g hM).logic Var
theorem logicHalf_def (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M) (Var : Type uV) :
    logicHalf M g hM Var = (matrixHalf M g hM).logic Var := rfl

/-- Every subclassical matrix `M` equals either `matrixOne M g hM` or `matrixHalf M g hM`. -/
theorem eq_matrixOne_or_matrixHalf (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M) : M = matrixOne M g hM ∨ M = matrixHalf M g hM := by
  rcases designated_eq_singleton_or_pair M g hM with hdes | hdes
  · left; cases M with | mk C F => exact congrArg (LogicalMatrix.mk C) hdes
  · right; cases M with | mk C F => exact congrArg (LogicalMatrix.mk C) hdes

/-- `matrixOne M g hM` is a subclassical matrix along `g`. -/
theorem isSubclassicalMatrix_matrixOne (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) :
    IsSubclassicalMatrix g (matrixOne M g hM) := by
  rw [isSubclassicalMatrix_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change Finite M; exact IsSubclassicalMatrix.finite hM
  · change Nat.card M = 3; exact IsSubclassicalMatrix.natCard_eq hM
  · rcases isMatrixSubreduct_iff.mp (IsSubclassicalMatrix.isMatrixSubreduct hM) with ⟨emb, hF⟩
    refine isMatrixSubreduct_iff.mpr ⟨emb, Set.ext fun (b : Bool) ↦ ?_⟩
    change (b : boolClassicalMatrix) ∈ boolClassicalMatrix.designated ↔
      emb b ∈ (matrixOne M g hM).designated
    rw [designated_boolClassicalMatrix, designated_matrixOne]
    have h1 : (b : boolClassicalMatrix) ∈ ({true} : Set boolClassicalMatrix) ↔ b = true :=
      Set.mem_singleton_iff
    have h2 : (emb b : matrixOne M g hM) ∈ ({oneVal M g hM} : Set (matrixOne M g hM)) ↔
        emb b = oneVal M g hM := Set.mem_singleton_iff
    rw [h1, h2]
    cases b
    · rw [boolSubreduct_apply_false M g hM emb hF]
      exact ⟨fun h ↦ Bool.noConfusion h, fun h ↦ False.elim (zeroVal_ne_oneVal M g hM h)⟩
    · rw [boolSubreduct_apply_true M g hM emb hF]; exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  · exact fun a ↦ IsSubclassicalMatrix.semNeg_semNeg hM (a : M)

/-- `matrixHalf M g hM` is a subclassical matrix along `g`. -/
theorem isSubclassicalMatrix_matrixHalf (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) :
    IsSubclassicalMatrix g (matrixHalf M g hM) := by
  rw [isSubclassicalMatrix_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change Finite M; exact IsSubclassicalMatrix.finite hM
  · change Nat.card M = 3; exact IsSubclassicalMatrix.natCard_eq hM
  · rcases isMatrixSubreduct_iff.mp (IsSubclassicalMatrix.isMatrixSubreduct hM) with ⟨emb, hF⟩
    refine isMatrixSubreduct_iff.mpr ⟨emb, Set.ext fun (b : Bool) ↦ ?_⟩
    change (b : boolClassicalMatrix) ∈ boolClassicalMatrix.designated ↔
      emb b ∈ (matrixHalf M g hM).designated
    rw [designated_boolClassicalMatrix, designated_matrixHalf]
    have h1 : (b : boolClassicalMatrix) ∈ ({true} : Set boolClassicalMatrix) ↔ b = true :=
      Set.mem_singleton_iff
    have h2 : (emb b : matrixHalf M g hM) ∈
        ({oneVal M g hM, halfVal M g hM} : Set (matrixHalf M g hM)) ↔
        emb b = oneVal M g hM ∨ emb b = halfVal M g hM :=
      Set.mem_insert_iff
    rw [h1, h2]
    cases b
    · rw [boolSubreduct_apply_false M g hM emb hF]
      refine ⟨fun h ↦ Bool.noConfusion h, ?_⟩
      rintro (h | h) <;> exact False.elim (by simp_all)
    · rw [boolSubreduct_apply_true M g hM emb hF]; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ rfl⟩
  · exact fun a ↦ IsSubclassicalMatrix.semNeg_semNeg hM (a : M)

@[simp] theorem zeroVal_matrixOne (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M) :
    zeroVal (matrixOne M g hM) g (isSubclassicalMatrix_matrixOne M g hM) = zeroVal M g hM := by
  symm; refine zeroVal_eq (M := matrixOne M g hM) (isSubclassicalMatrix_matrixOne M g hM)
    (zeroVal_spec M g hM).1 ?_
  change zeroVal M g hM ∉ ({oneVal M g hM} : Set M)
  rw [Set.mem_singleton_iff]; exact zeroVal_ne_oneVal M g hM
@[simp] theorem halfVal_matrixOne (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M) :
    halfVal (matrixOne M g hM) g (isSubclassicalMatrix_matrixOne M g hM) = halfVal M g hM :=
  (halfVal_eq (M := matrixOne M g hM) (isSubclassicalMatrix_matrixOne M g hM)
    (halfVal_spec M g hM)).symm
@[simp] theorem oneVal_matrixOne (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M) :
    oneVal (matrixOne M g hM) g (isSubclassicalMatrix_matrixOne M g hM) = oneVal M g hM := by
  symm; refine oneVal_eq (M := matrixOne M g hM) (isSubclassicalMatrix_matrixOne M g hM)
    (oneVal_spec M g hM).1 ?_
  change oneVal M g hM ∈ ({oneVal M g hM} : Set M)
  exact Set.mem_singleton _
@[simp] theorem zeroVal_matrixHalf (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M) :
    zeroVal (matrixHalf M g hM) g (isSubclassicalMatrix_matrixHalf M g hM) = zeroVal M g hM := by
  symm; refine zeroVal_eq (M := matrixHalf M g hM) (isSubclassicalMatrix_matrixHalf M g hM)
    (zeroVal_spec M g hM).1 ?_
  change zeroVal M g hM ∉ ({oneVal M g hM, halfVal M g hM} : Set M)
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro (h | h) <;> simp_all
@[simp] theorem halfVal_matrixHalf (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M) :
    halfVal (matrixHalf M g hM) g (isSubclassicalMatrix_matrixHalf M g hM) = halfVal M g hM :=
  (halfVal_eq (M := matrixHalf M g hM) (isSubclassicalMatrix_matrixHalf M g hM)
    (halfVal_spec M g hM)).symm
@[simp] theorem oneVal_matrixHalf (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M) :
    oneVal (matrixHalf M g hM) g (isSubclassicalMatrix_matrixHalf M g hM) = oneVal M g hM := by
  symm; refine oneVal_eq (M := matrixHalf M g hM) (isSubclassicalMatrix_matrixHalf M g hM)
    (oneVal_spec M g hM).1 ?_
  change oneVal M g hM ∈ ({oneVal M g hM, halfVal M g hM} : Set M)
  exact Set.mem_insert _ _

end ThreeValuedAndPairs


/-! ### 4. External Language `ExternalLang`, Expansion Carrier `WithDeltaOne`, and `Lᵉ` -/

/-- Function symbols of the external language `L ∪ {Δ₁}`. -/
inductive ExternalFunc (L : Language.{u, v}) : ℕ → Type u
  /-- Underlying `n`-ary function symbol of `L`. -/
  | base {n : ℕ} (f : L.Functions n) : ExternalFunc L n
  /-- Distinguished unary external truth operator `Δ₁`. -/
  | deltaOneSym : ExternalFunc L 1

namespace ExternalFunc

instance instDecidableEq (L : Language.{u, v}) [∀ n, DecidableEq (L.Functions n)] {n : ℕ} :
    DecidableEq (ExternalFunc L n)
  | .base f₁, .base f₂ =>
    if h : f₁ = f₂ then isTrue (congrArg base h) else isFalse fun h' ↦ h (by cases h'; rfl)
  | .base _, .deltaOneSym => isFalse fun h ↦ by cases h
  | .deltaOneSym, .base _ => isFalse fun h ↦ by cases h
  | .deltaOneSym, .deltaOneSym => isTrue rfl

end ExternalFunc

/-- External language `L ∪ {Δ₁}` preserving relations of `L` and adding unary `deltaOneSym`. -/
abbrev ExternalLang (L : Language.{u, v}) : Language.{u, v} where
  Functions := ExternalFunc L
  Relations := L.Relations

instance instIsAlgebraicExternalLang (L : Language.{u, v}) [L.IsAlgebraic] :
    (ExternalLang L).IsAlgebraic := fun n ↦ inferInstanceAs (IsEmpty (L.Relations n))

/-- Canonical language inclusion `L →ᴸ ExternalLang L`. -/
def externalIncl (L : Language.{u, v}) : L →ᴸ ExternalLang L where
  onFunction _ f := ExternalFunc.base f
  onRelation _ r := r

@[simp] theorem externalIncl_onFunction (L : Language.{u, v}) {n : ℕ} (f : L.Functions n) :
    (externalIncl L).onFunction f = ExternalFunc.base f := rfl
@[simp] theorem externalIncl_onRelation (L : Language.{u, v}) {n : ℕ} (r : L.Relations n) :
    (externalIncl L).onRelation r = r := rfl

theorem externalIncl_injective (L : Language.{u, v}) : (externalIncl L).Injective :=
  ⟨fun {_} _ _ h ↦ by cases h; rfl, fun {_} _ _ h ↦ h⟩

/-- Classical fragment homomorphism into `ExternalLang L` along `g : classicalPropLang →ᴸ L`. -/
def externalClassicalHom {L : Language.{u, v}} (g : classicalPropLang →ᴸ L) :
    classicalPropLang →ᴸ ExternalLang L := (externalIncl L).comp g
theorem externalClassicalHom_def {L : Language.{u, v}} (g : classicalPropLang →ᴸ L) :
    externalClassicalHom g = (externalIncl L).comp g := rfl

section ExternalSyntaxAndSemantics

variable {L : Language.{u, v}} {Var : Type uV} {Var' : Type uV'}

/-- Syntactic external truth operator `Δ₁ φ` in `(ExternalLang L).Term Var`. -/
def extDeltaOne (φ : (ExternalLang L).Term Var) : (ExternalLang L).Term Var :=
  Functions.apply₁ ExternalFunc.deltaOneSym φ
theorem extDeltaOne_def (φ : (ExternalLang L).Term Var) :
    extDeltaOne φ = Functions.apply₁ ExternalFunc.deltaOneSym φ := rfl

@[simp, grind =] theorem subst_extDeltaOne (φ : (ExternalLang L).Term Var)
    (s : Var → (ExternalLang L).Term Var') :
    (extDeltaOne φ).subst s = extDeltaOne (φ.subst s) := by
  change Term.func _ _ = Term.func _ _; congr 1; funext i; rw [Fin.eq_zero i]; rfl

/-- Derived syntactic falsity operator `Δ₀ φ := Δ₁(¬_g φ)` in `(ExternalLang L).Term Var`. -/
def extDeltaZero (g : classicalPropLang →ᴸ L) (φ : (ExternalLang L).Term Var) :
    (ExternalLang L).Term Var := extDeltaOne (fragNeg (externalClassicalHom g) φ)
theorem extDeltaZero_def (g : classicalPropLang →ᴸ L) (φ : (ExternalLang L).Term Var) :
    extDeltaZero g φ = extDeltaOne (fragNeg (externalClassicalHom g) φ) := rfl

@[simp, grind =] theorem subst_extDeltaZero (g : classicalPropLang →ᴸ L)
    (φ : (ExternalLang L).Term Var) (s : Var → (ExternalLang L).Term Var') :
    (extDeltaZero g φ).subst s = extDeltaZero g (φ.subst s) := by
  rw [extDeltaZero_def, extDeltaZero_def, subst_extDeltaOne, subst_fragNeg]

/-- Derived syntactic non-classicality operator `Δ_{1/2} φ := ¬_g(Δ₁ φ ∨_g Δ₁(¬_g φ))`. -/
def extDeltaHalf (g : classicalPropLang →ᴸ L) (φ : (ExternalLang L).Term Var) :
    (ExternalLang L).Term Var :=
  fragNeg (externalClassicalHom g)
    (fragOr (externalClassicalHom g) (extDeltaOne φ)
      (extDeltaOne (fragNeg (externalClassicalHom g) φ)))
theorem extDeltaHalf_def (g : classicalPropLang →ᴸ L) (φ : (ExternalLang L).Term Var) :
    extDeltaHalf g φ =
      fragNeg (externalClassicalHom g)
        (fragOr (externalClassicalHom g) (extDeltaOne φ)
          (extDeltaOne (fragNeg (externalClassicalHom g) φ))) := rfl

@[simp, grind =] theorem subst_extDeltaHalf (g : classicalPropLang →ᴸ L)
    (φ : (ExternalLang L).Term Var) (s : Var → (ExternalLang L).Term Var') :
    (extDeltaHalf g φ).subst s = extDeltaHalf g (φ.subst s) := by
  rw [extDeltaHalf_def, extDeltaHalf_def, subst_fragNeg, subst_fragOr,
    subst_extDeltaOne, subst_extDeltaOne, subst_fragNeg]

/-- Semantic external truth operation `Δ₁^B` on an `(ExternalLang L).Structure B`. -/
def semDeltaOne {B : Type w} [(ExternalLang L).Structure B] (a : B) : B :=
  Structure.funMap (L := ExternalLang L) ExternalFunc.deltaOneSym ![a]
theorem semDeltaOne_def {B : Type w} [(ExternalLang L).Structure B] (a : B) :
    semDeltaOne (L := L) a =
      Structure.funMap (L := ExternalLang L) ExternalFunc.deltaOneSym ![a] := rfl

@[simp, grind =] theorem realize_extDeltaOne {B : Type w} [(ExternalLang L).Structure B]
    (φ : (ExternalLang L).Term Var) (v : Var → B) :
    (extDeltaOne φ).realize v = semDeltaOne (L := L) (φ.realize v) := by
  rw [extDeltaOne_def, semDeltaOne_def, Term.realize_functions_apply₁]

@[simp, grind =] theorem realize_extDeltaZero (g : classicalPropLang →ᴸ L) {B : Type w}
    [(ExternalLang L).Structure B] (φ : (ExternalLang L).Term Var) (v : Var → B) :
    (extDeltaZero g φ).realize v =
      semDeltaOne (L := L) (semNeg (externalClassicalHom g) (φ.realize v)) := by
  rw [extDeltaZero_def, realize_extDeltaOne, realize_fragNeg]

@[simp, grind =] theorem realize_extDeltaHalf (g : classicalPropLang →ᴸ L) {B : Type w}
    [(ExternalLang L).Structure B] (φ : (ExternalLang L).Term Var) (v : Var → B) :
    (extDeltaHalf g φ).realize v =
      semNeg (externalClassicalHom g)
        (semOr (externalClassicalHom g) (semDeltaOne (L := L) (φ.realize v))
          (semDeltaOne (L := L) (semNeg (externalClassicalHom g) (φ.realize v)))) := by
  rw [extDeltaHalf_def, realize_fragNeg, realize_fragOr, realize_extDeltaOne,
    realize_extDeltaOne, realize_fragNeg]

@[simp, grind =] theorem map_semDeltaOne {B : Type w₁} {C : Type w₂}
    [(ExternalLang L).Structure B] [(ExternalLang L).Structure C] {F : Type*}
    [FunLike F B C] [HomClass (ExternalLang L) F B C] (f : F) (a : B) :
    f (semDeltaOne (L := L) a) = semDeltaOne (L := L) (f a) := by
  rw [semDeltaOne_def, semDeltaOne_def, HomClass.map_fun]
  congr 1; funext i; rw [Fin.eq_zero i]; rfl

@[simp, grind =] theorem pi_semDeltaOne {ι : Type*} {A : ι → Type*}
    [∀ i, (ExternalLang L).Structure (A i)] (x : ∀ i, A i) (i : ι) :
    semDeltaOne (L := L) x i = semDeltaOne (L := L) (x i) := by
  rw [semDeltaOne_def, semDeltaOne_def, pi_funMap_apply]
  congr 1; funext k; rw [Fin.eq_zero k]; rfl

@[simp, grind =] theorem coe_semDeltaOne {B : Type w} [(ExternalLang L).Structure B]
    (S : (ExternalLang L).Substructure B) (a : S) :
    ((semDeltaOne (L := L) a : S) : B) = semDeltaOne (L := L) (a : B) :=
  map_semDeltaOne S.subtype a

end ExternalSyntaxAndSemantics

/-! #### Explicit Expansion Carrier `WithDeltaOne` -/

/-- Explicit `(ExternalLang L)`-expansion of an `L`-structure `B` obtained by adjoining
`d : B → B` as the interpretation of `ExternalFunc.deltaOneSym`. -/
@[ext]
structure WithDeltaOne (L : Language.{u, v}) (B : Type w') (d : B → B) : Type w' where
  /-- Wraps a value `val : B` into `WithDeltaOne L B d`. -/
  ofVal ::
  /-- Underlying value in `B`. -/
  val : B

namespace WithDeltaOne

variable {L : Language.{u, v}} {B : Type w'} {d : B → B}

/-- Canonical bijection `B ≃ WithDeltaOne L B d`. -/
def equiv : B ≃ WithDeltaOne L B d where
  toFun := ofVal
  invFun := val
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem equiv_apply (b : B) : (equiv (L := L) (d := d) b) = ofVal b := rfl
@[simp] theorem equiv_symm_apply (x : WithDeltaOne L B d) :
    (equiv (L := L) (d := d)).symm x = x.val := rfl

instance instFinite [Finite B] : Finite (WithDeltaOne L B d) := Finite.of_equiv B equiv
@[simp] theorem nat_card : Nat.card (WithDeltaOne L B d) = Nat.card B :=
  Nat.card_congr equiv.symm

instance instStructure [L.Structure B] : (ExternalLang L).Structure (WithDeltaOne L B d) where
  funMap
    | .base f, xs => ofVal (Structure.funMap f (fun i ↦ (xs i).val))
    | .deltaOneSym, xs => ofVal (d (xs 0).val)
  RelMap r xs := @Structure.RelMap L B _ _ r (fun i ↦ (xs i).val)

@[simp, grind =] theorem val_funMap_base [L.Structure B] {n : ℕ} (f : L.Functions n)
    (xs : Fin n → WithDeltaOne L B d) :
    (Structure.funMap (L := ExternalLang L) (ExternalFunc.base f) xs).val =
      Structure.funMap f (fun i ↦ (xs i).val) := rfl
@[simp, grind =] theorem relMap_withDeltaOne [L.Structure B] {n : ℕ} (r : L.Relations n)
    (xs : Fin n → WithDeltaOne L B d) :
    @Structure.RelMap (ExternalLang L) (WithDeltaOne L B d) instStructure n r xs ↔
      @Structure.RelMap L B _ n r (fun i ↦ (xs i).val) := Iff.rfl
@[simp, grind =] theorem val_semDeltaOne [L.Structure B] (x : WithDeltaOne L B d) :
    (semDeltaOne (L := L) x).val = d x.val := rfl
@[simp, grind =] theorem val_semAnd [L.Structure B] (g : classicalPropLang →ᴸ L)
    (x y : WithDeltaOne L B d) :
    (semAnd (externalClassicalHom g) x y).val = semAnd g x.val y.val := by
  rw [semAnd_def, semAnd_def, externalClassicalHom_def]
  change (Structure.funMap (L := ExternalLang L)
    (ExternalFunc.base (g.onFunction .andSym)) ![x, y]).val = _
  rw [val_funMap_base]; congr 1; funext i
  refine Fin.cases rfl (fun j ↦ ?_) i; rw [Fin.eq_zero j]; rfl
@[simp, grind =] theorem val_semOr [L.Structure B] (g : classicalPropLang →ᴸ L)
    (x y : WithDeltaOne L B d) :
    (semOr (externalClassicalHom g) x y).val = semOr g x.val y.val := by
  rw [semOr_def, semOr_def, externalClassicalHom_def]
  change (Structure.funMap (L := ExternalLang L)
    (ExternalFunc.base (g.onFunction .orSym)) ![x, y]).val = _
  rw [val_funMap_base]; congr 1; funext i
  refine Fin.cases rfl (fun j ↦ ?_) i; rw [Fin.eq_zero j]; rfl
@[simp, grind =] theorem val_semNeg [L.Structure B] (g : classicalPropLang →ᴸ L)
    (x : WithDeltaOne L B d) :
    (semNeg (externalClassicalHom g) x).val = semNeg g x.val := by
  rw [semNeg_def, semNeg_def, externalClassicalHom_def]
  change (Structure.funMap (L := ExternalLang L)
    (ExternalFunc.base (g.onFunction .negSym)) ![x]).val = _
  rw [val_funMap_base]; congr 1; funext i; rw [Fin.eq_zero i]; rfl

/-- Canonical `L`-isomorphism `B ≃[L] (externalIncl L).reduct (WithDeltaOne L B d)`. -/
def baseEquiv (L : Language.{u, v}) (B : Type w') [L.Structure B] (d : B → B) :
    let _ : L.Structure (WithDeltaOne L B d) :=
      @LHom.reduct L (ExternalLang L) (externalIncl L) (WithDeltaOne L B d) instStructure
    B ≃[L] WithDeltaOne L B d :=
  let _ : L.Structure (WithDeltaOne L B d) :=
    @LHom.reduct L (ExternalLang L) (externalIncl L) (WithDeltaOne L B d) instStructure
  { toEquiv := equiv
    map_fun' := fun _ _ ↦ rfl
    map_rel' := fun _ _ ↦ Iff.rfl }

@[simp, grind =] theorem baseEquiv_apply [L.Structure B] (b : B) :
    (baseEquiv L B d : B → WithDeltaOne L B d) b = ofVal b := rfl
@[simp, grind =] theorem baseEquiv_symm_apply [L.Structure B] (x : WithDeltaOne L B d) :
    @Language.Equiv.symm L B (WithDeltaOne L B d) _
      (@LHom.reduct L (ExternalLang L) (externalIncl L) (WithDeltaOne L B d) instStructure)
      (baseEquiv L B d) x = x.val := rfl

end WithDeltaOne

/-! #### External Matrix, External Logics `Lᵉ`, `L₁ᵉ`, `L_{1/2}ᵉ`, and Expandability -/

section ExternalMatrix

variable {L : Language.{u, v}}

/-- External truth operation `Δ₁^M` on a subclassical matrix `M`, mapping `1 ↦ 1` and `_ ↦ 0`. -/
noncomputable def deltaOneOp (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M) [DecidableEq M] (a : M) : M :=
  if a = oneVal M g hM then oneVal M g hM else zeroVal M g hM
theorem deltaOneOp_def (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M) [DecidableEq M] (a : M) :
    deltaOneOp M g hM a = if a = oneVal M g hM then oneVal M g hM else zeroVal M g hM := rfl

@[simp, grind =] theorem deltaOneOp_oneVal (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) [DecidableEq M] :
    deltaOneOp M g hM (oneVal M g hM) = oneVal M g hM := by
  rw [deltaOneOp_def, ite_eq_left_iff]; intro h; exact False.elim (h rfl)
@[simp, grind =] theorem deltaOneOp_halfVal (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) [DecidableEq M] :
    deltaOneOp M g hM (halfVal M g hM) = zeroVal M g hM := by
  rw [deltaOneOp_def, ite_eq_right_iff]; intro h; exact False.elim (halfVal_ne_oneVal M g hM h)
@[simp, grind =] theorem deltaOneOp_zeroVal (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) [DecidableEq M] :
    deltaOneOp M g hM (zeroVal M g hM) = zeroVal M g hM := by
  rw [deltaOneOp_def, ite_eq_right_iff]; intro h; exact False.elim (zeroVal_ne_oneVal M g hM h)

/-- External matrix `⟨Aᵉ, F⟩` over `ExternalLang L` with carrier `M` and designated set
`M.designated`. -/
noncomputable def externalMatrix (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M) : (ExternalLang L).LogicalMatrix.{u, v, w} :=
  let _ : DecidableEq M := Classical.typeDecidableEq M
  let S : (ExternalLang L).Structure M :=
    { funMap
        | .base f, xs => M.struc.funMap f xs
        | .deltaOneSym, xs => deltaOneOp M g hM (xs 0)
      RelMap r xs := M.struc.RelMap r xs }
  @LogicalMatrix.of (ExternalLang L) M S M.designated

theorem externalMatrix_def (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M) :
    externalMatrix M g hM =
      let _ : DecidableEq M := Classical.typeDecidableEq M
      let S : (ExternalLang L).Structure M :=
        { funMap
            | .base f, xs => M.struc.funMap f xs
            | .deltaOneSym, xs => deltaOneOp M g hM (xs 0)
          RelMap r xs := M.struc.RelMap r xs }
      @LogicalMatrix.of (ExternalLang L) M S M.designated := rfl

@[simp] theorem coe_externalMatrix (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M) : (externalMatrix M g hM : Type w) = M := rfl
@[simp, grind =] theorem designated_externalMatrix (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) :
    (externalMatrix M g hM).designated = M.designated := rfl

instance instFiniteExternalMatrix (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M) : Finite (externalMatrix M g hM) := by
  change Finite M; exact IsSubclassicalMatrix.finite hM

/-- The carrier cardinality of `externalMatrix M g hM` is `3`. -/
@[grind =] theorem natCard_externalMatrix (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) :
    Nat.card (externalMatrix M g hM) = 3 := by
  change Nat.card M = 3; exact IsSubclassicalMatrix.natCard_eq hM

/-- The external version `Lᵉ` of `M.logic Var`. -/
noncomputable def externalLogic (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M) (Var : Type uV) : (ExternalLang L).VarSententialLogic Var :=
  (externalMatrix M g hM).logic Var
theorem externalLogic_def (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M) (Var : Type uV) :
    externalLogic M g hM Var = (externalMatrix M g hM).logic Var := rfl

/-- The external version `L₁ᵉ` of the strict-designate logic `L₁`. -/
noncomputable def externalLogicOne (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M) (Var : Type uV) : (ExternalLang L).VarSententialLogic Var :=
  externalLogic (matrixOne M g hM) g (isSubclassicalMatrix_matrixOne M g hM) Var
theorem externalLogicOne_def (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M) (Var : Type uV) :
    externalLogicOne M g hM Var =
      externalLogic (matrixOne M g hM) g (isSubclassicalMatrix_matrixOne M g hM) Var := rfl

/-- The external version `L_{1/2}ᵉ` of the paraconsistent logic `L_{1/2}`. -/
noncomputable def externalLogicHalf (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M) (Var : Type uV) : (ExternalLang L).VarSententialLogic Var :=
  externalLogic (matrixHalf M g hM) g (isSubclassicalMatrix_matrixHalf M g hM) Var
theorem externalLogicHalf_def (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M) (Var : Type uV) :
    externalLogicHalf M g hM Var =
      externalLogic (matrixHalf M g hM) g (isSubclassicalMatrix_matrixHalf M g hM) Var := rfl

/-- The `externalIncl L`-reduct of `externalMatrix M g hM` equals `M`. -/
@[simp] theorem reduct_externalMatrix_externalIncl (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) :
    (externalMatrix M g hM).reduct (externalIncl L) = M := by
  cases M; rfl

/-- `M` is a matrix subreduct of `externalMatrix M g hM` along `externalIncl L`. -/
theorem isMatrixSubreduct_externalIncl (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) :
    M.IsMatrixSubreduct (externalIncl L) (externalMatrix M g hM) := by
  rw [isMatrixSubreduct_iff_isSubmatrix_reduct, reduct_externalMatrix_externalIncl]

/-- **Conservative Extension Theorem**: `externalLogic M g hM Var` is a conservative extension of
`M.logic Var` along `externalIncl L`. -/
theorem externalLogic_entails_onTerm_iff (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) {Var : Type uV}
    (Γ : Set (L.Term Var)) (φ : L.Term Var) :
    (externalLogic M g hM Var).Entails ((externalIncl L).onTerm '' Γ)
        ((externalIncl L).onTerm φ) ↔ (M.logic Var).Entails Γ φ := by
  rw [externalLogic_def, logic_entails, logic_entails, ← (externalMatrix M g hM).entails_reduct_iff,
    reduct_externalMatrix_externalIncl]

/-- `externalMatrix M g hM` is a subclassical matrix along `externalClassicalHom g`. -/
theorem isSubclassicalMatrix_externalMatrix (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) :
    IsSubclassicalMatrix (externalClassicalHom g) (externalMatrix M g hM) := by
  rw [isSubclassicalMatrix_iff]
  refine ⟨inferInstance, natCard_externalMatrix M g hM, ?_, fun a ↦ ?_⟩
  · rcases isMatrixSubreduct_iff.mp (IsSubclassicalMatrix.isMatrixSubreduct hM) with ⟨emb, hF⟩
    exact isMatrixSubreduct_iff.mpr
      ⟨@Language.Embedding.mk classicalPropLang boolClassicalMatrix (externalMatrix M g hM)
        instStructureBoolClassicalPropLang ((externalClassicalHom g).reduct (externalMatrix M g hM))
        (@Language.Embedding.toEmbedding classicalPropLang boolClassicalMatrix M
          instStructureBoolClassicalPropLang (g.reduct M) emb)
        (@Language.Embedding.map_fun' classicalPropLang boolClassicalMatrix M
          instStructureBoolClassicalPropLang (g.reduct M) emb)
        (fun r _ ↦ isEmptyElim r), hF⟩
  · exact IsSubclassicalMatrix.semNeg_semNeg hM (a : M)

@[simp] theorem zeroVal_externalMatrix (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) :
    zeroVal (externalMatrix M g hM) (externalClassicalHom g)
      (isSubclassicalMatrix_externalMatrix M g hM) = zeroVal M g hM :=
  (zeroVal_eq (M := externalMatrix M g hM) (isSubclassicalMatrix_externalMatrix M g hM)
    (zeroVal_spec M g hM).1 (zeroVal_notMem_designated M g hM)).symm

@[simp] theorem halfVal_externalMatrix (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) :
    halfVal (externalMatrix M g hM) (externalClassicalHom g)
      (isSubclassicalMatrix_externalMatrix M g hM) = halfVal M g hM :=
  (halfVal_eq (M := externalMatrix M g hM) (isSubclassicalMatrix_externalMatrix M g hM)
    (halfVal_spec M g hM)).symm

@[simp] theorem oneVal_externalMatrix (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) :
    oneVal (externalMatrix M g hM) (externalClassicalHom g)
      (isSubclassicalMatrix_externalMatrix M g hM) = oneVal M g hM :=
  (oneVal_eq (M := externalMatrix M g hM) (isSubclassicalMatrix_externalMatrix M g hM)
    (oneVal_spec M g hM).1 (oneVal_mem_designated M g hM)).symm

/-! #### Exact Truth Tables of `Δ₁`, `Δ₀`, and `Δ_{1/2}` on `externalMatrix M g hM` -/

/-- On `externalMatrix M g hM`, `Δ₁(1) = 1`. -/
@[grind =] theorem semDeltaOne_oneVal_externalMatrix (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) :
    semDeltaOne (L := L) (oneVal (externalMatrix M g hM) (externalClassicalHom g)
      (isSubclassicalMatrix_externalMatrix M g hM)) =
      oneVal (externalMatrix M g hM) (externalClassicalHom g)
        (isSubclassicalMatrix_externalMatrix M g hM) := by
  let _ := Classical.typeDecidableEq M
  rw [oneVal_externalMatrix]
  change deltaOneOp M g hM (oneVal M g hM) = oneVal M g hM
  rw [deltaOneOp_oneVal]

/-- On `externalMatrix M g hM`, `Δ₁(½) = 0`. -/
@[grind =] theorem semDeltaOne_halfVal_externalMatrix (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) :
    semDeltaOne (L := L) (halfVal (externalMatrix M g hM) (externalClassicalHom g)
      (isSubclassicalMatrix_externalMatrix M g hM)) =
      zeroVal (externalMatrix M g hM) (externalClassicalHom g)
        (isSubclassicalMatrix_externalMatrix M g hM) := by
  let _ := Classical.typeDecidableEq M
  rw [halfVal_externalMatrix, zeroVal_externalMatrix]
  change deltaOneOp M g hM (halfVal M g hM) = zeroVal M g hM
  rw [deltaOneOp_halfVal]

/-- On `externalMatrix M g hM`, `Δ₁(0) = 0`. -/
@[grind =] theorem semDeltaOne_zeroVal_externalMatrix (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) :
    semDeltaOne (L := L) (zeroVal (externalMatrix M g hM) (externalClassicalHom g)
      (isSubclassicalMatrix_externalMatrix M g hM)) =
      zeroVal (externalMatrix M g hM) (externalClassicalHom g)
        (isSubclassicalMatrix_externalMatrix M g hM) := by
  let _ := Classical.typeDecidableEq M
  rw [zeroVal_externalMatrix]
  change deltaOneOp M g hM (zeroVal M g hM) = zeroVal M g hM
  rw [deltaOneOp_zeroVal]

/-- Evaluation of `Δ₁` on `externalMatrix M g hM` agrees with `ThreeVal.deltaOne` via
`threeValEquiv`. -/
@[grind =] theorem semDeltaOne_threeValEquiv_externalMatrix (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) (x : ThreeVal) :
    semDeltaOne (L := L) (threeValEquiv (externalMatrix M g hM) (externalClassicalHom g)
      (isSubclassicalMatrix_externalMatrix M g hM) x) =
      threeValEquiv (externalMatrix M g hM) (externalClassicalHom g)
        (isSubclassicalMatrix_externalMatrix M g hM) x.deltaOne := by
  cases x
  · exact semDeltaOne_zeroVal_externalMatrix M g hM
  · exact semDeltaOne_halfVal_externalMatrix M g hM
  · exact semDeltaOne_oneVal_externalMatrix M g hM

/-- Exact evaluation of `extDeltaZero g (Term.var x)` on `externalMatrix M g hM`. -/
theorem realize_extDeltaZero_var_threeValEquiv (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) {Var : Type uV}
    (v : Var → ThreeVal) (x : Var) :
    (extDeltaZero g (Term.var x)).realize
        (fun z ↦ threeValEquiv (externalMatrix M g hM) (externalClassicalHom g)
          (isSubclassicalMatrix_externalMatrix M g hM) (v z)) =
      threeValEquiv (externalMatrix M g hM) (externalClassicalHom g)
        (isSubclassicalMatrix_externalMatrix M g hM) (v x).deltaZero := by
  rw [realize_extDeltaZero, Term.realize_var, semNeg_threeValEquiv,
    semDeltaOne_threeValEquiv_externalMatrix, ThreeVal.deltaZero_eq_deltaOne_neg]

/-- Exact evaluation of `extDeltaHalf g (Term.var x)` on `externalMatrix M g hM`. -/
theorem realize_extDeltaHalf_var_threeValEquiv (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) {Var : Type uV}
    (v : Var → ThreeVal) (x : Var) :
    (extDeltaHalf g (Term.var x)).realize
        (fun z ↦ threeValEquiv (externalMatrix M g hM) (externalClassicalHom g)
          (isSubclassicalMatrix_externalMatrix M g hM) (v z)) =
      threeValEquiv (externalMatrix M g hM) (externalClassicalHom g)
        (isSubclassicalMatrix_externalMatrix M g hM) (v x).deltaHalf := by
  let Me := externalMatrix M g hM
  let ge := externalClassicalHom g
  let he := isSubclassicalMatrix_externalMatrix M g hM
  rw [realize_extDeltaHalf, Term.realize_var, semNeg_threeValEquiv,
    semDeltaOne_threeValEquiv_externalMatrix, semDeltaOne_threeValEquiv_externalMatrix]
  cases hx : v x
  · rw [ThreeVal.deltaOne_zero, ThreeVal.neg_zero, ThreeVal.deltaOne_one, ThreeVal.deltaHalf_zero,
      threeValEquiv_zero Me, threeValEquiv_one Me, semOr_zeroVal_oneVal Me ge he,
      semNeg_oneVal Me ge he]
  · rw [ThreeVal.deltaOne_half, ThreeVal.neg_half, ThreeVal.deltaOne_half, ThreeVal.deltaHalf_half,
      threeValEquiv_zero Me, threeValEquiv_one Me, semOr_zeroVal_zeroVal Me ge he,
      semNeg_zeroVal Me ge he]
  · rw [ThreeVal.deltaOne_one, ThreeVal.neg_one, ThreeVal.deltaOne_zero, ThreeVal.deltaHalf_one,
      threeValEquiv_one Me, threeValEquiv_zero Me, semOr_oneVal_zeroVal Me ge he,
      semNeg_oneVal Me ge he]

/-- Over nontrivial `Var`, `externalLogic M g hM Var` is always `3`-valued. -/
theorem isNValuedAt_three_externalLogic (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M)
    (Var : Type uV) [Nontrivial Var] :
    (externalLogic M g hM Var).IsNValuedAt.{u, v, uV, w} 3 := by
  let Me := externalMatrix M g hM
  let ge := externalClassicalHom g
  let he := isSubclassicalMatrix_externalMatrix M g hM
  rcases designated_eq_singleton_or_pair Me ge he with hdes | hdes
  · refine VarSententialLogic.isNValuedAt_iff.mpr
      ⟨⟨Me, inferInstance, Me.isCharacteristicFor_logic Var,
        isReducedModelOf_logic_of_isSubclassicalMatrix Me ge he Var,
        natCard_externalMatrix M g hM⟩, fun N hFin hChar _ ↦ ?_⟩
    by_contra hlt
    obtain ⟨t, f, htf, hNdes, hexh, hnt, hnf⟩ :=
      @two_card_structure_of_characteristic (ExternalLang L) ge Me N he Var _ hFin hChar hlt
    obtain ⟨x, y, hxy⟩ := exists_pair_ne Var
    have hMe_to_d : Me.Entails ({Term.var x} : Set ((ExternalLang L).Term Var))
        (extDeltaOne (Term.var x)) := by
      rw [entails_iff]; intro v hv
      have hvx : v x = oneVal Me ge he := by
        simpa [hdes] using hv (Term.var x) (Set.mem_singleton _)
      rw [realize_extDeltaOne, Term.realize_var, hvx, semDeltaOne_oneVal_externalMatrix M g hM,
        hdes, Set.mem_singleton_iff]
    have hdt : semDeltaOne (L := L) t = t := by
      have hmem := entails_iff.mp ((hChar _ _).mp (logic_entails Me |>.mpr hMe_to_d))
        (fun _ ↦ t) fun γ hγ ↦ by rw [Set.mem_singleton_iff.mp hγ, hNdes]; exact Set.mem_singleton _
      simpa [hNdes] using hmem
    have hMe_disj : Me.Entails ({Term.var x, extDeltaOne (fragNeg ge (Term.var x))} :
        Set ((ExternalLang L).Term Var)) (Term.var y) := by
      rw [entails_iff]; intro v hv
      have hvx : v x = oneVal Me ge he := by
        simpa [hdes] using hv (Term.var x) (Set.mem_insert _ _)
      have hvn : semDeltaOne (L := L) (semNeg ge (v x)) = oneVal Me ge he := by
        simpa [hdes] using hv (extDeltaOne (fragNeg ge (Term.var x)))
          (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      rw [hvx, semNeg_oneVal Me ge he, semDeltaOne_zeroVal_externalMatrix M g hM] at hvn
      exact False.elim (zeroVal_ne_oneVal Me ge he hvn)
    have hdf_ne_t : semDeltaOne (L := L) f ≠ t := by
      intro hdf; classical
      have hmem : (Term.var y : (ExternalLang L).Term Var).realize (fun z ↦ if z = x then t else f)
          ∈ N.designated := by
        refine entails_iff.mp ((hChar _ _).mp (logic_entails Me |>.mpr hMe_disj))
          (fun z ↦ if z = x then t else f) fun γ hγ ↦ ?_
        rcases Set.mem_insert_iff.mp hγ with rfl | hγ'
        · simp [hNdes]
        · rw [Set.mem_singleton_iff.mp hγ']; simp [hNdes, hnt, hdf]
      simp [hxy.symm, hNdes] at hmem
      exact htf hmem.symm
    have hdf : semDeltaOne (L := L) f = f := (hexh (semDeltaOne (L := L) f)).resolve_left hdf_ne_t
    have hMe_or₁ : Me.Entails ({Term.var x} : Set ((ExternalLang L).Term Var))
        (fragOr ge (extDeltaOne (Term.var x)) (extDeltaOne (fragNeg ge (Term.var x)))) := by
      rw [entails_iff]; intro v hv
      have hvx : v x = oneVal Me ge he := by
        simpa [hdes] using hv (Term.var x) (Set.mem_singleton _)
      rw [realize_fragOr, realize_extDeltaOne, realize_extDeltaOne, realize_fragNeg,
        Term.realize_var, hvx, semNeg_oneVal Me ge he, semDeltaOne_oneVal_externalMatrix M g hM,
        semDeltaOne_zeroVal_externalMatrix M g hM, semOr_oneVal_zeroVal Me ge he, hdes,
        Set.mem_singleton_iff]
    have hMe_or₂ : Me.Entails ({fragNeg ge (Term.var x)} : Set ((ExternalLang L).Term Var))
        (fragOr ge (extDeltaOne (Term.var x)) (extDeltaOne (fragNeg ge (Term.var x)))) := by
      rw [entails_iff]; intro v hv
      have hvn : semNeg ge (v x) = oneVal Me ge he := by
        simpa [hdes] using hv (fragNeg ge (Term.var x)) (Set.mem_singleton _)
      have hvx : v x = zeroVal Me ge he := by
        have := congrArg (semNeg ge) hvn
        rwa [IsSubclassicalMatrix.semNeg_semNeg he, semNeg_oneVal Me ge he] at this
      rw [realize_fragOr, realize_extDeltaOne, realize_extDeltaOne, realize_fragNeg,
        Term.realize_var, hvx, semNeg_zeroVal Me ge he, semDeltaOne_zeroVal_externalMatrix M g hM,
        semDeltaOne_oneVal_externalMatrix M g hM, semOr_zeroVal_oneVal Me ge he, hdes,
        Set.mem_singleton_iff]
    have hN_tf : semOr ge t f = t := by
      have hmem := entails_iff.mp ((hChar _ _).mp (logic_entails Me |>.mpr hMe_or₁))
        (fun _ ↦ t) fun γ hγ ↦ by rw [Set.mem_singleton_iff.mp hγ, hNdes]; exact Set.mem_singleton _
      simpa [hNdes, hnt, hdt, hdf] using hmem
    have hN_ft : semOr ge f t = t := by
      have hmem := entails_iff.mp ((hChar _ _).mp (logic_entails Me |>.mpr hMe_or₂))
        (fun _ ↦ f) fun γ hγ ↦ by rw [Set.mem_singleton_iff.mp hγ, hNdes]; simp [hnf]
      simpa [hNdes, hnf, hdt, hdf] using hmem
    have hN_half_bot : N.Entails ({extDeltaHalf g (Term.var x)} : Set ((ExternalLang L).Term Var))
        (Term.var y) := by
      rw [entails_iff]; intro u hu
      have hux : semNeg ge (semOr ge (semDeltaOne (L := L) (u x))
          (semDeltaOne (L := L) (semNeg ge (u x)))) = t := by
        simpa [hNdes] using hu (extDeltaHalf g (Term.var x)) (Set.mem_singleton _)
      exfalso
      rcases hexh (u x) with hxt | hxf
      · rw [hxt, hnt, hdt, hdf, hN_tf, hnt] at hux; exact htf hux.symm
      · rw [hxf, hnf, hdt, hdf, hN_ft, hnt] at hux; exact htf hux.symm
    have hMe_half_bot : Me.Entails {extDeltaHalf g (Term.var x)} (Term.var y) :=
      logic_entails Me |>.mp ((hChar _ _).mpr hN_half_bot)
    classical
    let v : Var → Me := fun z ↦ if z = x then halfVal Me ge he else zeroVal Me ge he
    have hy_mem : v y ∈ Me.designated := entails_iff.mp hMe_half_bot v fun γ hγ ↦ by
      rw [Set.mem_singleton_iff.mp hγ, realize_extDeltaHalf, Term.realize_var]
      simp only [v, ↓reduceIte]
      have hnh : semNeg ge (halfVal Me ge he) = halfVal Me ge he := semNeg_halfVal Me ge he
      have hdh : semDeltaOne (L := L) (halfVal Me ge he) = zeroVal Me ge he :=
        semDeltaOne_halfVal_externalMatrix M g hM
      rw [hnh, hdh, semOr_zeroVal_zeroVal Me ge he, semNeg_zeroVal Me ge he, hdes,
        Set.mem_singleton_iff]
    simp only [v, hxy.symm, ↓reduceIte, hdes, Set.mem_singleton_iff] at hy_mem
    exact zeroVal_ne_oneVal Me ge he hy_mem
  · have hmem : halfVal Me ge he ∈ Me.designated := (designated_eq_pair_iff Me ge he).mp hdes
    exact isNValuedAt_three_of_halfVal_mem Me ge he hmem Var

/-- Over nontrivial `Var`, `externalMatrix M g hM` is a subclassical defining matrix for
`externalLogic M g hM Var`. -/
theorem isSubclassicalDefiningMatrix_externalMatrix (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M)
    (Var : Type uV) [Nontrivial Var] :
    IsSubclassicalDefiningMatrix (externalClassicalHom g) (externalMatrix M g hM)
      (externalLogic M g hM Var) :=
  ⟨isNValuedAt_three_externalLogic M g hM Var,
    (externalMatrix M g hM).isCharacteristicFor_logic Var,
    isReducedModelOf_logic_of_isSubclassicalMatrix (externalMatrix M g hM)
      (externalClassicalHom g) (isSubclassicalMatrix_externalMatrix M g hM) Var,
    isSubclassicalMatrix_externalMatrix M g hM⟩

/-- Over nontrivial `Var`, `externalLogic M g hM Var` is subclassical at universe `w`. -/
theorem isSubclassicalAt_externalLogic (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M)
    (Var : Type uV) [Nontrivial Var] :
    IsSubclassicalAt.{u, v, uV, w} (externalClassicalHom g) (externalLogic M g hM Var) :=
  ⟨externalMatrix M g hM, isSubclassicalDefiningMatrix_externalMatrix M g hM Var⟩

end ExternalMatrix

section ExternalExpandability

/-- An `L`-structure `B` *admits an external structure* for `M` when it admits an
`(ExternalLang L)`-expansion along `externalIncl L` lying in
`(externalLogic M g hM Var).algClass`. -/
def AdmitsExternalStructure {L : Language.{u, v}} (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) (Var : Type uV)
    (B : Type w') [L.Structure B] : Prop :=
  ∃ S : (ExternalLang L).Structure B,
    @LHom.IsExpansionOn L (ExternalLang L) (externalIncl L) B _ S ∧
      @Bundled.mk (ExternalLang L).Structure B S ∈
        (externalLogic M g hM Var).algClass.{u, v, uV, w'}

theorem admitsExternalStructure_def {L : Language.{u, v}} (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) (Var : Type uV)
    (B : Type w') [L.Structure B] :
    AdmitsExternalStructure M g hM Var B =
      ∃ S : (ExternalLang L).Structure B,
        @LHom.IsExpansionOn L (ExternalLang L) (externalIncl L) B _ S ∧
          @Bundled.mk (ExternalLang L).Structure B S ∈
            (externalLogic M g hM Var).algClass.{u, v, uV, w'} := rfl

@[grind =] theorem admitsExternalStructure_iff {L : Language.{u, v}}
    {M : L.LogicalMatrix.{u, v, w}} {g : classicalPropLang →ᴸ L}
    {hM : IsSubclassicalMatrix g M} {Var : Type uV} {B : Type w'} [L.Structure B] :
    AdmitsExternalStructure M g hM Var B ↔
      ∃ S : (ExternalLang L).Structure B,
        @LHom.IsExpansionOn L (ExternalLang L) (externalIncl L) B _ S ∧
          @Bundled.mk (ExternalLang L).Structure B S ∈
            (externalLogic M g hM Var).algClass.{u, v, uV, w'} := Iff.rfl

/-- An `L`-structure `B` admits an external structure for `M` iff there exists `d : B → B` such
that `WithDeltaOne L B d ∈ (externalLogic M g hM Var).algClass`. -/
theorem admitsExternalStructure_iff_exists_withDeltaOne {L : Language.{u, v}}
    (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M) (Var : Type uV) (B : Type w') [L.Structure B] :
    AdmitsExternalStructure M g hM Var B ↔
      ∃ d : B → B, Bundled.of (c := (ExternalLang L).Structure) (WithDeltaOne L B d) ∈
        (externalLogic M g hM Var).algClass.{u, v, uV, w'} := by
  refine ⟨?_, ?_⟩
  · rintro ⟨S, hExp, hAlg⟩
    let d : B → B := fun b ↦ @semDeltaOne L B S b
    refine ⟨d, ?_⟩
    rw [← classI_algClass (externalLogic M g hM Var), mem_classI_iff]
    refine ⟨@Bundled.mk (ExternalLang L).Structure B S, hAlg, ⟨?_⟩⟩
    exact
      { toEquiv := (WithDeltaOne.equiv (L := L) (B := B) (d := d)).symm
        map_fun' := fun {n} f xs ↦ by
          cases f with
          | base f₀ =>
            change Structure.funMap f₀ (fun i ↦ (xs i).val) =
              @Structure.funMap (ExternalLang L) B S n (ExternalFunc.base f₀) (fun i ↦ (xs i).val)
            exact (@LHom.map_onFunction L (ExternalLang L) (externalIncl L) B _ S hExp n f₀
              (fun i ↦ (xs i).val)).symm
          | deltaOneSym =>
            change d (xs 0).val = @Structure.funMap (ExternalLang L) B S 1
              ExternalFunc.deltaOneSym (fun i ↦ (xs i).val)
            have hxs : (fun i : Fin 1 ↦ (xs i).val) = ![(xs 0).val] := by
              funext i; rw [Fin.eq_zero i]; rfl
            rw [hxs]; rfl
        map_rel' := fun {n} r xs ↦ by
          have hrel := @LHom.map_onRelation L (ExternalLang L) (externalIncl L) B _ S hExp n r
            (fun i ↦ (xs i).val)
          exact hrel.to_iff }
  · rintro ⟨d, hAlg⟩
    let S : (ExternalLang L).Structure B :=
      { funMap := fun f xs ↦ (Structure.funMap (L := ExternalLang L)
          (M := WithDeltaOne L B d) f (fun i ↦ WithDeltaOne.ofVal (xs i))).val
        RelMap := fun r xs ↦ Structure.RelMap (L := ExternalLang L)
          (M := WithDeltaOne L B d) r (fun i ↦ WithDeltaOne.ofVal (xs i)) }
    have hExp : @LHom.IsExpansionOn L (ExternalLang L) (externalIncl L) B _ S :=
      ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    refine ⟨S, hExp, ?_⟩
    rw [← classI_algClass (externalLogic M g hM Var), mem_classI_iff]
    refine ⟨Bundled.of (c := (ExternalLang L).Structure) (WithDeltaOne L B d), hAlg, ⟨?_⟩⟩
    exact
      { toEquiv := WithDeltaOne.equiv (L := L) (B := B) (d := d)
        map_fun' := fun {n} f xs ↦ by
          cases f with
          | base f₀ => rfl
          | deltaOneSym =>
            change WithDeltaOne.ofVal (d (xs 0)) =
              @Structure.funMap (ExternalLang L) (WithDeltaOne L B d) _ 1
                ExternalFunc.deltaOneSym (fun i ↦ WithDeltaOne.ofVal (xs i))
            have hxs : (fun i : Fin 1 ↦ (WithDeltaOne.ofVal (xs i) : WithDeltaOne L B d)) =
                ![WithDeltaOne.ofVal (xs 0)] := by
              funext i; rw [Fin.eq_zero i]; rfl
            rw [hxs]; rfl
        map_rel' := fun r xs ↦ by
          change @Structure.RelMap (ExternalLang L) B S _ r xs ↔
            Structure.RelMap (L := ExternalLang L) (M := WithDeltaOne L B d) r
              (fun i ↦ WithDeltaOne.ofVal (xs i))
          exact Iff.rfl }

end ExternalExpandability

end Papers.arxiv_2502_08257

