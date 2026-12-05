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

public import Papers.arxiv_2502_08257.ThreeVal

/-!
# Subclassical Three-Valued Matrices, Canonical Truth Values, and Filter Dichotomy

Subclassical three-valued matrices (`IsSubclassicalMatrix`), defining matrices
(`IsSubclassicalDefiningMatrix`), and subclassical logics (`IsSubclassicalAt`), unique existence
and truth tables of the canonical truth values `0, ½, 1` (`zeroVal`, `halfVal`, `oneVal`,
`threeValEquiv`), the designated filter dichotomy (`{1}` versus `{1, ½}`), automatic Leibniz and
Suszko reducedness (`leibnizCong_eq_bot_of_isSubclassicalMatrix`), finitarity, nontriviality, and
the unconditional quasivariety inclusion `classISP {Bundled.of M} ⊆ (M.logic Var).algClass`
following Massimiliano Carrara and Michele Pra Baldi, *The external version of a subclassical
logic* (`arXiv:2502.08257v1`).

## Main declarations

- `Papers.arxiv_2502_08257.IsSubclassicalMatrix`,
  `Papers.arxiv_2502_08257.IsSubclassicalDefiningMatrix`,
  `Papers.arxiv_2502_08257.IsSubclassicalAt`
- `Papers.arxiv_2502_08257.oneVal`, `Papers.arxiv_2502_08257.zeroVal`,
  `Papers.arxiv_2502_08257.halfVal`, `Papers.arxiv_2502_08257.threeValEquiv`
- `Papers.arxiv_2502_08257.designated_eq_singleton_or_pair`,
  `Papers.arxiv_2502_08257.designated_eq_singleton_iff`,
  `Papers.arxiv_2502_08257.designated_eq_pair_iff`
- `Papers.arxiv_2502_08257.leibnizCong_eq_bot_of_isSubclassicalMatrix`,
  `Papers.arxiv_2502_08257.isReducedModelOf_logic_of_isSubclassicalMatrix`,
  `Papers.arxiv_2502_08257.isFinitary_of_isSubclassicalDefiningMatrix`,
  `Papers.arxiv_2502_08257.isNontrivial_of_isSubclassicalDefiningMatrix`,
  `Papers.arxiv_2502_08257.classISP_subset_algClass_of_isSubclassicalMatrix`

## Source correspondence

- Paper: Massimiliano Carrara and Michele Pra Baldi, *The external version of a subclassical logic*
  (`arXiv:2502.08257`, `main.tex`).
- `\label{Sec: external version}`: canonical truth-value uniqueness (`existsUnique_oneVal`,
  `existsUnique_zeroVal`, `existsUnique_halfVal`, `threeValEquiv`), negation determination
  (`semNeg_zeroVal`, `semNeg_oneVal`, `semNeg_halfVal`), and filter dichotomy
  (`designated_eq_singleton_or_pair`).
- `\label{def: sublcassical logic}`: `IsSubclassicalMatrix`, `IsSubclassicalDefiningMatrix`,
  `IsSubclassicalAt`, `leibnizCong_eq_bot_of_isSubclassicalMatrix`,
  `isReducedModelOf_logic_of_isSubclassicalMatrix`, `isFinitary_of_isSubclassicalDefiningMatrix`,
  `isNontrivial_of_isSubclassicalDefiningMatrix`.
- `\label{Assumption: Alg}`: `classISP_subset_algClass_of_isSubclassicalMatrix`.

## Formalization Notes

None for the general theory in this file; see `Papers/arxiv_2502_08257/README.md` for the
Figure 1 disjunction table note in `S₃`.
-/

@[expose] public section

universe u v uV w

namespace Papers.arxiv_2502_08257

open FirstOrder Language LogicalMatrix
open CategoryTheory (Bundled)

private lemma bool_embedding_semAnd {L : Language.{u, v}} {g : classicalPropLang →ᴸ L}
    {B : Type w} [L.Structure B]
    (emb : @Language.Embedding classicalPropLang boolClassicalMatrix B _ (g.reduct B))
    (a b : boolClassicalMatrix) :
    semAnd g (emb a) (emb b) = emb (((a : Bool) && (b : Bool)) : Bool) := by
  have h := @Language.Embedding.map_fun classicalPropLang boolClassicalMatrix B _ (g.reduct B) emb
    2 ClassicalPropFunc.andSym ![a, b]
  have harg : (emb ∘ ![a, b]) = ![emb a, emb b] := by
    funext i; refine Fin.cases rfl (fun j ↦ ?_) i; rw [Fin.eq_zero j]; rfl
  change Structure.funMap (g.onFunction ClassicalPropFunc.andSym) ![emb a, emb b] = _
  rw [← harg]
  exact h.symm

private lemma bool_embedding_semOr {L : Language.{u, v}} {g : classicalPropLang →ᴸ L}
    {B : Type w} [L.Structure B]
    (emb : @Language.Embedding classicalPropLang boolClassicalMatrix B _ (g.reduct B))
    (a b : boolClassicalMatrix) :
    semOr g (emb a) (emb b) = emb (((a : Bool) || (b : Bool)) : Bool) := by
  have h := @Language.Embedding.map_fun classicalPropLang boolClassicalMatrix B _ (g.reduct B) emb
    2 ClassicalPropFunc.orSym ![a, b]
  have harg : (emb ∘ ![a, b]) = ![emb a, emb b] := by
    funext i; refine Fin.cases rfl (fun j ↦ ?_) i; rw [Fin.eq_zero j]; rfl
  change Structure.funMap (g.onFunction ClassicalPropFunc.orSym) ![emb a, emb b] = _
  rw [← harg]
  exact h.symm

private lemma bool_embedding_semNeg {L : Language.{u, v}} {g : classicalPropLang →ᴸ L}
    {B : Type w} [L.Structure B]
    (emb : @Language.Embedding classicalPropLang boolClassicalMatrix B _ (g.reduct B))
    (a : boolClassicalMatrix) :
    semNeg g (emb a) = emb ((!(a : Bool)) : Bool) := by
  have h := @Language.Embedding.map_fun classicalPropLang boolClassicalMatrix B _ (g.reduct B) emb
    1 ClassicalPropFunc.negSym ![a]
  have harg : (emb ∘ ![a]) = ![emb a] := by funext i; rw [Fin.eq_zero i]; rfl
  change Structure.funMap (g.onFunction ClassicalPropFunc.negSym) ![emb a] = _
  rw [← harg]
  exact h.symm

private lemma bool_subreduct_mem_designated_iff {L : Language.{u, v}} {g : classicalPropLang →ᴸ L}
    {M : L.LogicalMatrix.{u, v, w}}
    {emb : @Language.Embedding classicalPropLang boolClassicalMatrix M _ (g.reduct M)}
    (hF : boolClassicalMatrix.designated = emb ⁻¹' M.designated) (b : boolClassicalMatrix) :
    emb b ∈ M.designated ↔ (b : Bool) = true := by
  have hmem : b ∈ emb ⁻¹' M.designated ↔ emb b ∈ M.designated := Iff.rfl
  rw [← hmem, ← hF, designated_boolClassicalMatrix]
  exact Set.mem_singleton_iff

section SubclassicalMatrix

variable {L : Language.{u, v}}

/-- A logical matrix `M` over `L` is a *subclassical three-valued matrix* along
`g : classicalPropLang →ᴸ L` when `M` is finite of cardinality `3`, admits `boolClassicalMatrix`
as a matrix subreduct along `g`, and satisfies `x₀ ≈ ¬_g ¬_g x₀`. -/
def IsSubclassicalMatrix (g : classicalPropLang →ᴸ L) (M : L.LogicalMatrix.{u, v, w}) : Prop :=
  Finite M ∧ Nat.card M = 3 ∧ boolClassicalMatrix.IsMatrixSubreduct g M ∧
    EquationalEntails {Bundled.of (c := L.Structure) M}
      (∅ : Set (L.Term (Fin 1) × L.Term (Fin 1)))
      (Term.var 0, fragNeg g (fragNeg g (Term.var 0)))

/-- Definitional equality for `IsSubclassicalMatrix`. -/
theorem isSubclassicalMatrix_def (g : classicalPropLang →ᴸ L) (M : L.LogicalMatrix.{u, v, w}) :
    IsSubclassicalMatrix g M =
      (Finite M ∧ Nat.card M = 3 ∧ boolClassicalMatrix.IsMatrixSubreduct g M ∧
        EquationalEntails {Bundled.of (c := L.Structure) M}
          (∅ : Set (L.Term (Fin 1) × L.Term (Fin 1)))
          (Term.var 0, fragNeg g (fragNeg g (Term.var 0)))) := rfl

/-- Pointwise characterization of `IsSubclassicalMatrix`. -/
theorem isSubclassicalMatrix_iff {g : classicalPropLang →ᴸ L}
    {M : L.LogicalMatrix.{u, v, w}} :
    IsSubclassicalMatrix g M ↔
      Finite M ∧ Nat.card M = 3 ∧ boolClassicalMatrix.IsMatrixSubreduct g M ∧
        ∀ a : M, semNeg g (semNeg g a) = a := by
  rw [isSubclassicalMatrix_def, equationalEntails_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun h a ↦ ?_, fun h A hA v _ ↦ ?_⟩
  · have ha := h (Bundled.of (c := L.Structure) M) (Set.mem_singleton _) ![a]
      (fun _ hp ↦ False.elim hp)
    simpa using ha.symm
  · rcases Set.mem_singleton_iff.mp hA with rfl
    simpa using (h (v 0)).symm

theorem IsSubclassicalMatrix.finite {g : classicalPropLang →ᴸ L} {M : L.LogicalMatrix.{u, v, w}}
    (hM : IsSubclassicalMatrix g M) : Finite M := hM.1
theorem IsSubclassicalMatrix.natCard_eq {g : classicalPropLang →ᴸ L} {M : L.LogicalMatrix.{u, v, w}}
    (hM : IsSubclassicalMatrix g M) : Nat.card M = 3 := hM.2.1
theorem IsSubclassicalMatrix.isMatrixSubreduct {g : classicalPropLang →ᴸ L}
    {M : L.LogicalMatrix.{u, v, w}} (hM : IsSubclassicalMatrix g M) :
    boolClassicalMatrix.IsMatrixSubreduct g M := hM.2.2.1
@[grind =] theorem IsSubclassicalMatrix.semNeg_semNeg {g : classicalPropLang →ᴸ L}
    {M : L.LogicalMatrix.{u, v, w}} (hM : IsSubclassicalMatrix g M) (a : M) :
    semNeg g (semNeg g a) = a := (isSubclassicalMatrix_iff.mp hM).2.2.2 a
theorem IsSubclassicalMatrix.semNeg_involutive {g : classicalPropLang →ᴸ L}
    {M : L.LogicalMatrix.{u, v, w}} (hM : IsSubclassicalMatrix g M) :
    Function.Involutive (semNeg g : M → M) := IsSubclassicalMatrix.semNeg_semNeg hM
theorem IsSubclassicalMatrix.semNeg_injective {g : classicalPropLang →ᴸ L}
    {M : L.LogicalMatrix.{u, v, w}} (hM : IsSubclassicalMatrix g M) :
    Function.Injective (semNeg g : M → M) :=
  (IsSubclassicalMatrix.semNeg_involutive hM).injective

/-- `M` is a *subclassical defining matrix* for `Λ` over `Var` along `g` when `Λ` is `3`-valued at
universe `w`, `M` is characteristic and Suszko-reduced for `Λ`, and `IsSubclassicalMatrix g M`. -/
def IsSubclassicalDefiningMatrix (g : classicalPropLang →ᴸ L) (M : L.LogicalMatrix.{u, v, w})
    {Var : Type uV} (Λ : L.VarSententialLogic Var) : Prop :=
  Λ.IsNValuedAt.{u, v, uV, w} 3 ∧ M.IsCharacteristicFor Λ ∧ M.IsReducedModelOf Λ ∧
    IsSubclassicalMatrix g M

/-- Definitional equality for `IsSubclassicalDefiningMatrix`. -/
theorem isSubclassicalDefiningMatrix_def (g : classicalPropLang →ᴸ L)
    (M : L.LogicalMatrix.{u, v, w}) {Var : Type uV} (Λ : L.VarSententialLogic Var) :
    IsSubclassicalDefiningMatrix g M Λ =
      (Λ.IsNValuedAt.{u, v, uV, w} 3 ∧ M.IsCharacteristicFor Λ ∧ M.IsReducedModelOf Λ ∧
        IsSubclassicalMatrix g M) := rfl

@[grind =] theorem isSubclassicalDefiningMatrix_iff {g : classicalPropLang →ᴸ L}
    {M : L.LogicalMatrix.{u, v, w}} {Var : Type uV} {Λ : L.VarSententialLogic Var} :
    IsSubclassicalDefiningMatrix g M Λ ↔
      Λ.IsNValuedAt.{u, v, uV, w} 3 ∧ M.IsCharacteristicFor Λ ∧ M.IsReducedModelOf Λ ∧
        IsSubclassicalMatrix g M := Iff.rfl

theorem IsSubclassicalDefiningMatrix.isNValuedAt {g : classicalPropLang →ᴸ L}
    {M : L.LogicalMatrix.{u, v, w}} {Var : Type uV} {Λ : L.VarSententialLogic Var}
    (h : IsSubclassicalDefiningMatrix g M Λ) : Λ.IsNValuedAt.{u, v, uV, w} 3 := h.1
theorem IsSubclassicalDefiningMatrix.isCharacteristicFor {g : classicalPropLang →ᴸ L}
    {M : L.LogicalMatrix.{u, v, w}} {Var : Type uV} {Λ : L.VarSententialLogic Var}
    (h : IsSubclassicalDefiningMatrix g M Λ) : M.IsCharacteristicFor Λ := h.2.1
theorem IsSubclassicalDefiningMatrix.isReducedModelOf {g : classicalPropLang →ᴸ L}
    {M : L.LogicalMatrix.{u, v, w}} {Var : Type uV} {Λ : L.VarSententialLogic Var}
    (h : IsSubclassicalDefiningMatrix g M Λ) : M.IsReducedModelOf Λ := h.2.2.1
theorem IsSubclassicalDefiningMatrix.isSubclassicalMatrix {g : classicalPropLang →ᴸ L}
    {M : L.LogicalMatrix.{u, v, w}} {Var : Type uV} {Λ : L.VarSententialLogic Var}
    (h : IsSubclassicalDefiningMatrix g M Λ) : IsSubclassicalMatrix g M := h.2.2.2

end SubclassicalMatrix

section SubclassicalLogic

/-- A sentential logic `Λ` over `L` and `Var` is *subclassical* at carrier universe `w` along
`g : classicalPropLang →ᴸ L` when `Λ` admits a subclassical defining matrix in universe `w`. -/
def IsSubclassicalAt {L : Language.{u, v}} (g : classicalPropLang →ᴸ L) {Var : Type uV}
    (Λ : L.VarSententialLogic.{u, v, uV} Var) : Prop :=
  ∃ M : L.LogicalMatrix.{u, v, w}, IsSubclassicalDefiningMatrix g M Λ

/-- Definitional equality for `IsSubclassicalAt`. -/
theorem isSubclassicalAt_def {L : Language.{u, v}} (g : classicalPropLang →ᴸ L) {Var : Type uV}
    (Λ : L.VarSententialLogic.{u, v, uV} Var) :
    IsSubclassicalAt.{u, v, uV, w} g Λ =
      ∃ M : L.LogicalMatrix.{u, v, w}, IsSubclassicalDefiningMatrix g M Λ := rfl

@[grind =] theorem isSubclassicalAt_iff {L : Language.{u, v}} {g : classicalPropLang →ᴸ L}
    {Var : Type uV} {Λ : L.VarSententialLogic.{u, v, uV} Var} :
    IsSubclassicalAt.{u, v, uV, w} g Λ ↔
      ∃ M : L.LogicalMatrix.{u, v, w}, IsSubclassicalDefiningMatrix g M Λ := Iff.rfl

end SubclassicalLogic

section CanonicalTruthValues

variable {L : Language.{u, v}}

private lemma exists_third_and_exhaust {g : classicalPropLang →ᴸ L}
    {M : L.LogicalMatrix.{u, v, w}} (hM : IsSubclassicalMatrix g M)
    (emb : @Language.Embedding classicalPropLang boolClassicalMatrix M _ (g.reduct M)) :
    ∃ c : M, c ≠ emb (false : boolClassicalMatrix) ∧ c ≠ emb (true : boolClassicalMatrix) ∧
      (∀ x : M, x = emb (false : boolClassicalMatrix) ∨
        x = emb (true : boolClassicalMatrix) ∨ x = c) ∧
      semNeg g c = c := by
  classical
  have : Finite M := IsSubclassicalMatrix.finite hM
  let _ : Fintype M := Fintype.ofFinite M
  have hcard : Fintype.card M = 3 :=
    Nat.card_eq_fintype_card (α := M) ▸ IsSubclassicalMatrix.natCard_eq hM
  have hne01 : emb (false : boolClassicalMatrix) ≠ emb (true : boolClassicalMatrix) :=
    fun h ↦ Bool.false_ne_true
      ((@Language.Embedding.injective classicalPropLang boolClassicalMatrix M _ (g.reduct M) emb) h)
  let pair : Finset M := {emb (false : boolClassicalMatrix), emb (true : boolClassicalMatrix)}
  have hpair_card : pair.card = 2 := Finset.card_pair hne01
  have hlt : pair.card < (Finset.univ : Finset M).card := by
    rw [hpair_card, Finset.card_univ, hcard]; omega
  obtain ⟨c, _, hc_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hc0 : c ≠ emb (false : boolClassicalMatrix) := fun h ↦ hc_not (by simp [pair, h])
  have hc1 : c ≠ emb (true : boolClassicalMatrix) := fun h ↦ hc_not (by simp [pair, h])
  have htriple_univ : insert c pair = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by rw [Finset.card_univ, Finset.card_insert_of_notMem hc_not, hpair_card, hcard])
  have hexh : ∀ x : M, x = emb (false : boolClassicalMatrix) ∨
      x = emb (true : boolClassicalMatrix) ∨ x = c := fun x ↦ by
    have hx : x ∈ insert c pair := htriple_univ ▸ Finset.mem_univ x
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Or.inr (Or.inr rfl)
    · rcases Finset.mem_insert.mp hx' with rfl | hx''
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Finset.mem_singleton.mp hx''))
  have hneg_c : semNeg g c = c := by
    rcases hexh (semNeg g c) with h0 | h1 | hc_eq
    · exfalso; apply hc1; apply IsSubclassicalMatrix.semNeg_injective hM
      rw [h0, bool_embedding_semNeg (g := g) (B := M) emb (true : boolClassicalMatrix)]; rfl
    · exfalso; apply hc0; apply IsSubclassicalMatrix.semNeg_injective hM
      rw [h1, bool_embedding_semNeg (g := g) (B := M) emb (false : boolClassicalMatrix)]; rfl
    · exact hc_eq
  exact ⟨c, hc0, hc1, hexh, hneg_c⟩

/-- Unique existence of the classical designated element `1`
(`semNeg g x ≠ x ∧ x ∈ M.designated`). -/
theorem existsUnique_oneVal (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M) : ∃! x : M, semNeg g x ≠ x ∧ x ∈ M.designated := by
  rcases isMatrixSubreduct_iff.mp (IsSubclassicalMatrix.isMatrixSubreduct hM) with ⟨emb, hF⟩
  rcases exists_third_and_exhaust hM emb with ⟨c, _, _, hexh, hneg_c⟩
  have hne10 : emb (true : boolClassicalMatrix) ≠ emb (false : boolClassicalMatrix) :=
    fun h ↦ Bool.noConfusion
      ((@Language.Embedding.injective classicalPropLang boolClassicalMatrix M _ (g.reduct M) emb) h)
  have hneg1 : semNeg g (emb (true : boolClassicalMatrix)) ≠ emb (true : boolClassicalMatrix) := by
    rw [bool_embedding_semNeg (g := g) (B := M) emb (true : boolClassicalMatrix)]
    exact hne10.symm
  have hmem1 : emb (true : boolClassicalMatrix) ∈ M.designated :=
    (bool_subreduct_mem_designated_iff (g := g) (M := M) (emb := emb) hF
      (true : boolClassicalMatrix)).mpr rfl
  have hnot0 : emb (false : boolClassicalMatrix) ∉ M.designated := by
    rw [bool_subreduct_mem_designated_iff (g := g) (M := M) (emb := emb) hF
      (false : boolClassicalMatrix)]
    exact Bool.false_ne_true
  refine ⟨emb (true : boolClassicalMatrix), ⟨hneg1, hmem1⟩, fun x ⟨hx_neg, hx_mem⟩ ↦ ?_⟩
  rcases hexh x with rfl | rfl | rfl
  · exact False.elim (hnot0 hx_mem)
  · rfl
  · exact False.elim (hx_neg hneg_c)

/-- Unique existence of the classical undesignated element `0`
(`semNeg g x ≠ x ∧ x ∉ M.designated`). -/
theorem existsUnique_zeroVal (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M) : ∃! x : M, semNeg g x ≠ x ∧ x ∉ M.designated := by
  rcases isMatrixSubreduct_iff.mp (IsSubclassicalMatrix.isMatrixSubreduct hM) with ⟨emb, hF⟩
  rcases exists_third_and_exhaust hM emb with ⟨c, _, _, hexh, hneg_c⟩
  have hne01 : emb (false : boolClassicalMatrix) ≠ emb (true : boolClassicalMatrix) :=
    fun h ↦ Bool.false_ne_true
      ((@Language.Embedding.injective classicalPropLang boolClassicalMatrix M _ (g.reduct M) emb) h)
  have hneg0 :
      semNeg g (emb (false : boolClassicalMatrix)) ≠ emb (false : boolClassicalMatrix) := by
    rw [bool_embedding_semNeg (g := g) (B := M) emb (false : boolClassicalMatrix)]
    exact hne01.symm
  have hmem1 : emb (true : boolClassicalMatrix) ∈ M.designated :=
    (bool_subreduct_mem_designated_iff (g := g) (M := M) (emb := emb) hF
      (true : boolClassicalMatrix)).mpr rfl
  have hnot0 : emb (false : boolClassicalMatrix) ∉ M.designated := by
    rw [bool_subreduct_mem_designated_iff (g := g) (M := M) (emb := emb) hF
      (false : boolClassicalMatrix)]
    exact Bool.false_ne_true
  refine ⟨emb (false : boolClassicalMatrix), ⟨hneg0, hnot0⟩, fun x ⟨hx_neg, hx_not⟩ ↦ ?_⟩
  rcases hexh x with rfl | rfl | rfl
  · rfl
  · exact False.elim (hx_not hmem1)
  · exact False.elim (hx_neg hneg_c)

/-- Unique existence of the non-classical negation-fixed element `½` (`semNeg g x = x`). -/
theorem existsUnique_halfVal (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M) : ∃! x : M, semNeg g x = x := by
  rcases isMatrixSubreduct_iff.mp (IsSubclassicalMatrix.isMatrixSubreduct hM) with ⟨emb, _⟩
  rcases exists_third_and_exhaust hM emb with ⟨c, _, _, hexh, hneg_c⟩
  have hne01 : emb (false : boolClassicalMatrix) ≠ emb (true : boolClassicalMatrix) :=
    fun h ↦ Bool.false_ne_true
      ((@Language.Embedding.injective classicalPropLang boolClassicalMatrix M _ (g.reduct M) emb) h)
  refine ⟨c, hneg_c, fun x hx ↦ ?_⟩
  rcases hexh x with rfl | rfl | rfl
  · rw [bool_embedding_semNeg (g := g) (B := M) emb (false : boolClassicalMatrix)] at hx
    exact False.elim (hne01 hx.symm)
  · rw [bool_embedding_semNeg (g := g) (B := M) emb (true : boolClassicalMatrix)] at hx
    exact False.elim (hne01 hx)
  · rfl

/-- Canonical classical designated truth value `1` of a subclassical matrix `M`. -/
noncomputable def oneVal (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M) : M := (existsUnique_oneVal M g hM).choose
/-- Definitional equality for `oneVal`. -/
theorem oneVal_def (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M) : oneVal M g hM = (existsUnique_oneVal M g hM).choose := rfl
/-- Defining specification of `oneVal M g hM`. -/
theorem oneVal_spec (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M) :
    semNeg g (oneVal M g hM) ≠ oneVal M g hM ∧ oneVal M g hM ∈ M.designated :=
  (existsUnique_oneVal M g hM).choose_spec.1
@[simp, grind ←] theorem oneVal_mem_designated (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) :
    oneVal M g hM ∈ M.designated := (oneVal_spec M g hM).2
/-- Uniqueness of `oneVal M g hM`. -/
theorem oneVal_eq {M : L.LogicalMatrix.{u, v, w}} {g : classicalPropLang →ᴸ L}
    (hM : IsSubclassicalMatrix g M) {x : M} (hneg : semNeg g x ≠ x) (hmem : x ∈ M.designated) :
    x = oneVal M g hM := (existsUnique_oneVal M g hM).choose_spec.2 x ⟨hneg, hmem⟩

/-- Canonical classical undesignated truth value `0` of a subclassical matrix `M`. -/
noncomputable def zeroVal (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M) : M := (existsUnique_zeroVal M g hM).choose
/-- Definitional equality for `zeroVal`. -/
theorem zeroVal_def (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M) : zeroVal M g hM = (existsUnique_zeroVal M g hM).choose := rfl
/-- Defining specification of `zeroVal M g hM`. -/
theorem zeroVal_spec (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M) :
    semNeg g (zeroVal M g hM) ≠ zeroVal M g hM ∧ zeroVal M g hM ∉ M.designated :=
  (existsUnique_zeroVal M g hM).choose_spec.1
@[simp] theorem zeroVal_notMem_designated (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) :
    zeroVal M g hM ∉ M.designated := (zeroVal_spec M g hM).2
/-- Uniqueness of `zeroVal M g hM`. -/
theorem zeroVal_eq {M : L.LogicalMatrix.{u, v, w}} {g : classicalPropLang →ᴸ L}
    (hM : IsSubclassicalMatrix g M) {x : M} (hneg : semNeg g x ≠ x) (hnot : x ∉ M.designated) :
    x = zeroVal M g hM := (existsUnique_zeroVal M g hM).choose_spec.2 x ⟨hneg, hnot⟩

/-- Canonical non-classical truth value `½` of a subclassical matrix `M`. -/
noncomputable def halfVal (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M) : M := (existsUnique_halfVal M g hM).choose
/-- Definitional equality for `halfVal`. -/
theorem halfVal_def (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M) : halfVal M g hM = (existsUnique_halfVal M g hM).choose := rfl
/-- Defining specification of `halfVal M g hM`: `semNeg g (halfVal M g hM) = halfVal M g hM`. -/
@[simp, grind =] theorem halfVal_spec (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M) : semNeg g (halfVal M g hM) = halfVal M g hM :=
  (existsUnique_halfVal M g hM).choose_spec.1
/-- Fixed-point negation law `¬_g ½ = ½`. -/
theorem semNeg_halfVal (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M) : semNeg g (halfVal M g hM) = halfVal M g hM :=
  halfVal_spec M g hM
/-- Uniqueness of `halfVal M g hM`. -/
theorem halfVal_eq {M : L.LogicalMatrix.{u, v, w}} {g : classicalPropLang →ᴸ L}
    (hM : IsSubclassicalMatrix g M) {x : M} (hneg : semNeg g x = x) : x = halfVal M g hM :=
  (existsUnique_halfVal M g hM).choose_spec.2 x hneg

@[simp] theorem zeroVal_ne_oneVal (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M) : zeroVal M g hM ≠ oneVal M g hM :=
  fun h ↦ zeroVal_notMem_designated M g hM (h ▸ oneVal_mem_designated M g hM)
@[simp] theorem oneVal_ne_zeroVal (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M) : oneVal M g hM ≠ zeroVal M g hM :=
  (zeroVal_ne_oneVal M g hM).symm
@[simp] theorem zeroVal_ne_halfVal (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M) : zeroVal M g hM ≠ halfVal M g hM :=
  fun h ↦ (zeroVal_spec M g hM).1 (h ▸ halfVal_spec M g hM)
@[simp] theorem halfVal_ne_zeroVal (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M) : halfVal M g hM ≠ zeroVal M g hM :=
  (zeroVal_ne_halfVal M g hM).symm
@[simp] theorem halfVal_ne_oneVal (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M) : halfVal M g hM ≠ oneVal M g hM :=
  fun h ↦ (oneVal_spec M g hM).1 (h ▸ halfVal_spec M g hM)
@[simp] theorem oneVal_ne_halfVal (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M) : oneVal M g hM ≠ halfVal M g hM :=
  (halfVal_ne_oneVal M g hM).symm

/-- Exhaustiveness of `{0, ½, 1}` on any subclassical matrix `M`. -/
theorem eq_zeroVal_or_halfVal_or_oneVal (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) (x : M) :
    x = zeroVal M g hM ∨ x = halfVal M g hM ∨ x = oneVal M g hM := by
  by_cases hneg : semNeg g x = x
  · exact Or.inr (Or.inl (halfVal_eq hM hneg))
  · by_cases hmem : x ∈ M.designated
    · exact Or.inr (Or.inr (oneVal_eq hM hneg hmem))
    · exact Or.inl (zeroVal_eq hM hneg hmem)

/-- Canonical bijection `ThreeVal ≃ M` (`zero ↦ zeroVal`, `half ↦ halfVal`, `one ↦ oneVal`). -/
noncomputable def threeValEquiv (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M) : ThreeVal ≃ M where
  toFun x := match x with
    | .zero => zeroVal M g hM
    | .half => halfVal M g hM
    | .one => oneVal M g hM
  invFun y :=
    @ite ThreeVal (semNeg g y = y) (Classical.propDecidable _) .half
      (@ite ThreeVal (y ∈ M.designated) (Classical.propDecidable _) .one .zero)
  left_inv x := by
    cases x
    · simp [zeroVal_notMem_designated M g hM, (zeroVal_spec M g hM).1]
    · simp [halfVal_spec M g hM]
    · simp [oneVal_mem_designated M g hM, (oneVal_spec M g hM).1]
  right_inv y := by
    rcases eq_zeroVal_or_halfVal_or_oneVal M g hM y with rfl | rfl | rfl
    · simp [zeroVal_notMem_designated M g hM, (zeroVal_spec M g hM).1]
    · simp [halfVal_spec M g hM]
    · simp [oneVal_mem_designated M g hM, (oneVal_spec M g hM).1]

@[simp, grind =] theorem threeValEquiv_zero (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) :
    threeValEquiv M g hM .zero = zeroVal M g hM := rfl
@[simp, grind =] theorem threeValEquiv_half (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) :
    threeValEquiv M g hM .half = halfVal M g hM := rfl
@[simp, grind =] theorem threeValEquiv_one (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) :
    threeValEquiv M g hM .one = oneVal M g hM := rfl
@[simp, grind =] theorem threeValEquiv_symm_zeroVal (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) :
    (threeValEquiv M g hM).symm (zeroVal M g hM) = .zero :=
  (threeValEquiv M g hM).symm_apply_apply .zero
@[simp, grind =] theorem threeValEquiv_symm_halfVal (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) :
    (threeValEquiv M g hM).symm (halfVal M g hM) = .half :=
  (threeValEquiv M g hM).symm_apply_apply .half
@[simp, grind =] theorem threeValEquiv_symm_oneVal (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) :
    (threeValEquiv M g hM).symm (oneVal M g hM) = .one :=
  (threeValEquiv M g hM).symm_apply_apply .one

/-- Every Boolean subreduct embedding `emb : boolClassicalMatrix ↪ g.reduct M` sends `false` to
`zeroVal`. -/
theorem boolSubreduct_apply_false (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M)
    (emb : @Language.Embedding classicalPropLang boolClassicalMatrix M _ (g.reduct M))
    (hF : boolClassicalMatrix.designated = emb ⁻¹' M.designated) :
    emb (false : boolClassicalMatrix) = zeroVal M g hM := by
  have hne : emb (false : boolClassicalMatrix) ≠ emb (true : boolClassicalMatrix) :=
    fun h ↦ Bool.false_ne_true
      ((@Language.Embedding.injective classicalPropLang boolClassicalMatrix M _ (g.reduct M) emb) h)
  have hneg :
      semNeg g (emb (false : boolClassicalMatrix)) ≠ emb (false : boolClassicalMatrix) := by
    rw [bool_embedding_semNeg (g := g) (B := M) emb (false : boolClassicalMatrix)]
    exact hne.symm
  have hnot : emb (false : boolClassicalMatrix) ∉ M.designated := by
    rw [bool_subreduct_mem_designated_iff (g := g) (M := M) (emb := emb) hF
      (false : boolClassicalMatrix)]
    exact Bool.false_ne_true
  exact zeroVal_eq hM hneg hnot

/-- Every Boolean matrix-subreduct embedding `emb : Bool ↪ g.reduct M` sends `true` to `oneVal`. -/
theorem boolSubreduct_apply_true (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M)
    (emb : @Language.Embedding classicalPropLang boolClassicalMatrix M _ (g.reduct M))
    (hF : boolClassicalMatrix.designated = emb ⁻¹' M.designated) :
    emb (true : boolClassicalMatrix) = oneVal M g hM := by
  have hne : emb (true : boolClassicalMatrix) ≠ emb (false : boolClassicalMatrix) :=
    fun h ↦ Bool.noConfusion
      ((@Language.Embedding.injective classicalPropLang boolClassicalMatrix M _ (g.reduct M) emb) h)
  have hneg : semNeg g (emb (true : boolClassicalMatrix)) ≠ emb (true : boolClassicalMatrix) := by
    rw [bool_embedding_semNeg (g := g) (B := M) emb (true : boolClassicalMatrix)]
    exact hne.symm
  exact oneVal_eq hM hneg
    ((bool_subreduct_mem_designated_iff (g := g) (M := M) (emb := emb) hF
      (true : boolClassicalMatrix)).mpr rfl)

/-- Every Boolean matrix-subreduct embedding factors through `threeValEquiv M g hM ∘ ofBool`. -/
theorem boolSubreduct_apply (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M)
    (emb : @Language.Embedding classicalPropLang boolClassicalMatrix M _ (g.reduct M))
    (hF : boolClassicalMatrix.designated = emb ⁻¹' M.designated) (b : Bool) :
    emb (b : boolClassicalMatrix) = threeValEquiv M g hM (ThreeVal.ofBool b) := by
  cases b
  · exact boolSubreduct_apply_false M g hM emb hF
  · exact boolSubreduct_apply_true M g hM emb hF

@[simp, grind =] theorem semNeg_zeroVal (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M) : semNeg g (zeroVal M g hM) = oneVal M g hM := by
  rcases isMatrixSubreduct_iff.mp (IsSubclassicalMatrix.isMatrixSubreduct hM) with ⟨emb, hF⟩
  rw [← boolSubreduct_apply_false M g hM emb hF,
    bool_embedding_semNeg (g := g) (B := M) emb false]
  exact boolSubreduct_apply_true M g hM emb hF

@[simp, grind =] theorem semNeg_oneVal (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M) : semNeg g (oneVal M g hM) = zeroVal M g hM := by
  rcases isMatrixSubreduct_iff.mp (IsSubclassicalMatrix.isMatrixSubreduct hM) with ⟨emb, hF⟩
  rw [← boolSubreduct_apply_true M g hM emb hF,
    bool_embedding_semNeg (g := g) (B := M) emb true]
  exact boolSubreduct_apply_false M g hM emb hF

@[simp, grind =] theorem semNeg_threeValEquiv (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) (x : ThreeVal) :
    semNeg g (threeValEquiv M g hM x) = threeValEquiv M g hM x.neg := by cases x <;> simp

/-- Uniform Boolean conjunction law on `{zeroVal, oneVal}` via `ThreeVal.ofBool`. -/
theorem semAnd_threeValEquiv_ofBool (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M) (b₁ b₂ : Bool) :
    semAnd g (threeValEquiv M g hM (.ofBool b₁)) (threeValEquiv M g hM (.ofBool b₂)) =
      threeValEquiv M g hM (.ofBool (b₁ && b₂)) := by
  rcases isMatrixSubreduct_iff.mp (IsSubclassicalMatrix.isMatrixSubreduct hM) with ⟨emb, hF⟩
  rw [← boolSubreduct_apply M g hM emb hF b₁, ← boolSubreduct_apply M g hM emb hF b₂,
    ← boolSubreduct_apply M g hM emb hF (b₁ && b₂),
    bool_embedding_semAnd (g := g) (B := M) emb b₁ b₂]

/-- Uniform Boolean disjunction law on `{zeroVal, oneVal}` via `ThreeVal.ofBool`. -/
theorem semOr_threeValEquiv_ofBool (M : L.LogicalMatrix.{u, v, w}) (g : classicalPropLang →ᴸ L)
    (hM : IsSubclassicalMatrix g M) (b₁ b₂ : Bool) :
    semOr g (threeValEquiv M g hM (.ofBool b₁)) (threeValEquiv M g hM (.ofBool b₂)) =
      threeValEquiv M g hM (.ofBool (b₁ || b₂)) := by
  rcases isMatrixSubreduct_iff.mp (IsSubclassicalMatrix.isMatrixSubreduct hM) with ⟨emb, hF⟩
  rw [← boolSubreduct_apply M g hM emb hF b₁, ← boolSubreduct_apply M g hM emb hF b₂,
    ← boolSubreduct_apply M g hM emb hF (b₁ || b₂),
    bool_embedding_semOr (g := g) (B := M) emb b₁ b₂]

@[simp, grind =] theorem semAnd_zeroVal_zeroVal (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) :
    semAnd g (zeroVal M g hM) (zeroVal M g hM) = zeroVal M g hM :=
  semAnd_threeValEquiv_ofBool M g hM false false
@[simp, grind =] theorem semAnd_zeroVal_oneVal (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) :
    semAnd g (zeroVal M g hM) (oneVal M g hM) = zeroVal M g hM :=
  semAnd_threeValEquiv_ofBool M g hM false true
@[simp, grind =] theorem semAnd_oneVal_zeroVal (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) :
    semAnd g (oneVal M g hM) (zeroVal M g hM) = zeroVal M g hM :=
  semAnd_threeValEquiv_ofBool M g hM true false
@[simp, grind =] theorem semAnd_oneVal_oneVal (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) :
    semAnd g (oneVal M g hM) (oneVal M g hM) = oneVal M g hM :=
  semAnd_threeValEquiv_ofBool M g hM true true
@[simp, grind =] theorem semOr_zeroVal_zeroVal (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) :
    semOr g (zeroVal M g hM) (zeroVal M g hM) = zeroVal M g hM :=
  semOr_threeValEquiv_ofBool M g hM false false
@[simp, grind =] theorem semOr_zeroVal_oneVal (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) :
    semOr g (zeroVal M g hM) (oneVal M g hM) = oneVal M g hM :=
  semOr_threeValEquiv_ofBool M g hM false true
@[simp, grind =] theorem semOr_oneVal_zeroVal (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) :
    semOr g (oneVal M g hM) (zeroVal M g hM) = oneVal M g hM :=
  semOr_threeValEquiv_ofBool M g hM true false
@[simp, grind =] theorem semOr_oneVal_oneVal (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) :
    semOr g (oneVal M g hM) (oneVal M g hM) = oneVal M g hM :=
  semOr_threeValEquiv_ofBool M g hM true true

/-! #### Designated Filter Dichotomy -/

@[grind =] theorem designated_eq_singleton_iff (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) :
    M.designated = {oneVal M g hM} ↔ halfVal M g hM ∉ M.designated := by
  refine ⟨fun h hmem ↦ ?_, fun hnot ↦ Set.ext fun x ↦ ?_⟩
  · rw [h, Set.mem_singleton_iff] at hmem; exact halfVal_ne_oneVal M g hM hmem
  · refine ⟨fun hx ↦ ?_, fun hx ↦ (Set.mem_singleton_iff.mp hx) ▸ oneVal_mem_designated M g hM⟩
    rcases eq_zeroVal_or_halfVal_or_oneVal M g hM x with rfl | rfl | rfl
    · exact False.elim (zeroVal_notMem_designated M g hM hx)
    · exact False.elim (hnot hx)
    · exact Set.mem_singleton _

@[grind =] theorem designated_eq_pair_iff (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) :
    M.designated = {oneVal M g hM, halfVal M g hM} ↔ halfVal M g hM ∈ M.designated := by
  refine ⟨fun h ↦ by rw [h]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _),
    fun hmem ↦ Set.ext fun x ↦ ?_⟩
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rcases eq_zeroVal_or_halfVal_or_oneVal M g hM x with rfl | rfl | rfl
    · exact False.elim (zeroVal_notMem_designated M g hM hx)
    · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    · exact Set.mem_insert _ _
  · rcases Set.mem_insert_iff.mp hx with rfl | hx'
    · exact oneVal_mem_designated M g hM
    · rw [Set.mem_singleton_iff.mp hx']; exact hmem

/-- **Designated Filter Dichotomy**: in every subclassical matrix `M`, `M.designated` is either
`{1}` or `{1, ½}`. -/
theorem designated_eq_singleton_or_pair (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) :
    M.designated = {oneVal M g hM} ∨ M.designated = {oneVal M g hM, halfVal M g hM} := by
  by_cases h : halfVal M g hM ∈ M.designated
  · exact Or.inr ((designated_eq_pair_iff M g hM).mpr h)
  · exact Or.inl ((designated_eq_singleton_iff M g hM).mpr h)

/-! #### Automatic Reducedness, Finitarity, Nontriviality, and `classISP ⊆ algClass` -/

/-- Elements of a subclassical matrix `M` are uniquely separated by membership of `x` and
`semNeg g x` in `M.designated`. -/
theorem eq_of_mem_designated_iff_and_semNeg_mem_designated_iff {M : L.LogicalMatrix.{u, v, w}}
    {g : classicalPropLang →ᴸ L} (hM : IsSubclassicalMatrix g M) {a b : M}
    (h₁ : a ∈ M.designated ↔ b ∈ M.designated)
    (h₂ : semNeg g a ∈ M.designated ↔ semNeg g b ∈ M.designated) : a = b := by
  have h1mem := oneVal_mem_designated M g hM
  have h0not := zeroVal_notMem_designated M g hM
  rcases eq_zeroVal_or_halfVal_or_oneVal M g hM a with rfl | rfl | rfl <;>
    rcases eq_zeroVal_or_halfVal_or_oneVal M g hM b with rfl | rfl | rfl <;>
    simp only [semNeg_zeroVal, semNeg_halfVal, semNeg_oneVal] at h₂
  · rfl
  · exact False.elim (h0not (h₁.mpr (h₂.mp h1mem)))
  · exact False.elim (h0not (h₁.mpr h1mem))
  · exact False.elim (h0not (h₁.mp (h₂.mpr h1mem)))
  · rfl
  · exact False.elim (h0not (h₂.mp (h₁.mpr h1mem)))
  · exact False.elim (h0not (h₁.mp h1mem))
  · exact False.elim (h0not (h₂.mpr (h₁.mp h1mem)))
  · rfl

/-- The Leibniz congruence of any subclassical matrix `M` equals `⊥`. -/
theorem leibnizCong_eq_bot_of_isSubclassicalMatrix (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) :
    leibnizCong L M M.designated = ⊥ := by
  refine eq_bot_iff.mpr fun a b hab ↦ Congruence.bot_rel.mpr ?_
  have h₁ : a ∈ M.designated ↔ b ∈ M.designated := leibnizCong_isCompatibleWith.mem_iff hab
  have h₂ : semNeg g a ∈ M.designated ↔ semNeg g b ∈ M.designated := by
    simpa using leibnizCong_rel.mp hab 0 (fragNeg g (Term.var 0)) Fin.elim0
  exact eq_of_mem_designated_iff_and_semNeg_mem_designated_iff hM h₁ h₂

/-- Every subclassical matrix is Leibniz-reduced. -/
theorem isLeibnizReduced_of_isSubclassicalMatrix (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) : M.IsLeibnizReduced :=
  isLeibnizReduced_iff.mpr (leibnizCong_eq_bot_of_isSubclassicalMatrix M g hM)

/-- Every subclassical matrix `M` is a Suszko-reduced model of `M.logic Var`. -/
theorem isReducedModelOf_logic_of_isSubclassicalMatrix (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) (Var : Type uV) :
    M.IsReducedModelOf (M.logic Var) :=
  (M.isModelOf_logic Var).isReducedModelOf_of_isLeibnizReduced
    (isLeibnizReduced_of_isSubclassicalMatrix M g hM)

/-- Every sentential logic admitting a subclassical defining matrix is finitary. -/
theorem isFinitary_of_isSubclassicalDefiningMatrix {g : classicalPropLang →ᴸ L}
    {M : L.LogicalMatrix.{u, v, w}} {Var : Type uV} {Λ : L.VarSententialLogic Var}
    (h : IsSubclassicalDefiningMatrix g M Λ) : Λ.IsFinitary := by
  have : Finite M :=
    IsSubclassicalMatrix.finite (IsSubclassicalDefiningMatrix.isSubclassicalMatrix h)
  exact (IsSubclassicalDefiningMatrix.isCharacteristicFor h).isFinitary

/-- Over any nonempty `Var`, every logic admitting a subclassical defining matrix is nontrivial. -/
theorem isNontrivial_of_isSubclassicalDefiningMatrix {g : classicalPropLang →ᴸ L}
    {M : L.LogicalMatrix.{u, v, w}} {Var : Type uV} [Nonempty Var] {Λ : L.VarSententialLogic Var}
    (h : IsSubclassicalDefiningMatrix g M Λ) : Λ.IsNontrivial := by
  obtain ⟨x⟩ := ‹Nonempty Var›
  refine VarSententialLogic.isNontrivial_iff.mpr ⟨∅, Term.var x, fun hent ↦ ?_⟩
  have hM_ent : M.Entails ∅ (Term.var x) :=
    ((IsSubclassicalDefiningMatrix.isCharacteristicFor h) ∅ (Term.var x)).mp hent
  exact zeroVal_notMem_designated M g (IsSubclassicalDefiningMatrix.isSubclassicalMatrix h)
    ((M.entails_empty).mp hM_ent fun _ ↦
      zeroVal M g (IsSubclassicalDefiningMatrix.isSubclassicalMatrix h))

/-- **Unconditional Quasivariety Inclusion**: `classISP {Bundled.of M} ⊆ (M.logic Var).algClass`
for every subclassical matrix `M` and variable type `Var`. -/
theorem classISP_subset_algClass_of_isSubclassicalMatrix (M : L.LogicalMatrix.{u, v, w})
    (g : classicalPropLang →ᴸ L) (hM : IsSubclassicalMatrix g M) (Var : Type uV) :
    classISP {Bundled.of (c := L.Structure) M} ⊆ (M.logic Var).algClass.{u, v, uV, w} := by
  intro B hB
  rcases mem_classISP_singleton_iff_embedding.mp hB with ⟨ι, ⟨e⟩⟩
  rw [VarSententialLogic.mem_algClass_iff_iInf_leibnizCong_eq_bot]
  refine eq_bot_iff.mpr fun b₁ b₂ hb ↦ Congruence.bot_rel.mpr (e.injective (funext fun i ↦ ?_))
  let p : B →[L] M := (Hom.proj L (fun _ : ι ↦ (M : Type w)) i).comp e.toHom
  have hM_filt : (M.logic Var).IsLogicFilter M.designated :=
    (VarSententialLogic.isLogicFilter_def (M.logic Var) M.designated).symm ▸ M.isModelOf_logic Var
  have hleib : leibnizCong L B (p ⁻¹' M.designated) b₁ b₂ :=
    Congruence.iInf_rel.mp (Congruence.iInf_rel.mp hb (p ⁻¹' M.designated))
      (hM_filt.preimage_hom p)
  have h₁ : p b₁ ∈ M.designated ↔ p b₂ ∈ M.designated :=
    (leibnizCong_isCompatibleWith (L := L) (A := B) (F := p ⁻¹' M.designated)).mem_iff hleib
  have h₂ : semNeg g (p b₁) ∈ M.designated ↔ semNeg g (p b₂) ∈ M.designated := by
    have hneg := (leibnizCong_rel (L := L) (A := B) (F := p ⁻¹' M.designated)).mp hleib
      0 (fragNeg g (Term.var 0)) Fin.elim0
    simpa [Set.mem_preimage, map_semNeg g p] using hneg
  exact eq_of_mem_designated_iff_and_semNeg_mem_designated_iff hM h₁ h₂

end CanonicalTruthValues

end Papers.arxiv_2502_08257
