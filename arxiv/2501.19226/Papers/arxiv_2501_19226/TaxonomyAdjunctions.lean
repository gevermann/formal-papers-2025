module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean F. Du Plessis, Zurab Janelidze,
   Bernardus A. Wessels, "What is Connectivity?", arXiv:2501.19226,
   https://arxiv.org/abs/2501.19226, DOI: https://doi.org/10.1007/s10485-025-09840-0. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_19226.GeneralConnectivity
public import Papers.arxiv_2501_19226.TypicalConnectivity

/-!
# Taxonomy Complete Lattice and Connectivity Adjunction Characterizations

Complete-lattice taxonomy of connectivity classes, meet-to-intersection correspondence,
dual-lattice connectivity of taxonomic extensions, internal union decompositions, connectivity
adjunction characterizations of taxonomic classes, and concrete non-vacuity witnesses, formalizing
the connectivity taxonomy of *What is connectivity?* by Jean F. Du Plessis, Zurab Janelidze, and
Bernardus A. Wessels (`arXiv:2501.19226`, Figure `\label{figA}` and Section 5.1) inside
`namespace Papers.arxiv_2501_19226` under standard Lean axioms.

## Main declarations

- **Taxonomic poset and complete lattice (`TaxonomyClass`):** `TaxonomyClass`,
  `TaxonomyClass.HasseEdge`, `TaxonomyClass.covBy_iff_hasseEdge`,
  `TaxonomyClass.le_iff_reflTransGen_hasseEdge`, `TaxonomyClass.instLattice`,
  `TaxonomyClass.instBoundedOrder`, `TaxonomyClass.instCompleteLattice`,
  `instCompleteLattice_toLattice`.
- **Semantic membership, meet = intersection, dual connectivity, and union identities:**
  `TaxonomyClass.Matches`, `TaxonomyClass.Matches.mono`, `TaxonomyClass.matches_inf_iff`,
  `TaxonomyClass.matches_sInf_iff_of_nonempty`,
  `TaxonomyClass.matches_sInf_iff_of_isPreconnectivity`,
  `TaxonomyClass.preconnectivityExtension`, `TaxonomyClass.preconnectivityExtension_sInf`,
  `TaxonomyClass.isKernelConnectivity_dual_range_preconnectivityExtension`,
  `TaxonomyClass.isConnectivity_dual_range_preconnectivityExtension`,
  `TaxonomyClass.matches_connectivity_iff_wellFounded_or_notKernel`,
  `TaxonomyClass.matches_wellFounded_iff_kernel_or_wellFoundedTypical`,
  `TaxonomyClass.matches_saturated_iff_degenerate_or_serra`,
  `TaxonomyClass.matches_iff_exists_lt_of_unlabelled`.
- **Ten connectivity adjunction characterizations:**
  `connAdjRight_eq_bot_iff_connComponents_eq_empty`, `connAdjRight_bot_eq_bot_iff_not_isCl0`,
  `isKernelConnectivity_iff_connAdjRight_bot_ne_bot`,
  `not_isKernelConnectivity_iff_connAdjRight_bot_eq_bot`,
  `isWellFoundedConnectivity_iff_connAdjRight_eq_bot_imp`,
  `isSaturatedConnectivity_iff_rightInverse_connAdjRight`,
  `isWellFoundedConnectivity_and_isTypicalConnectivity_iff_connAdjRight`,
  `isWellFoundedConnectivity_and_isTypicalConnectivity_iff_connAdjRight_eq_bot_iff`,
  `isSerraConnectivity_iff_rightInverse_and_connAdjRight_bot_eq_bot`,
  `isSeparatedConnectivity_iff_leftInverse_connAdjRight`,
  `isWellFoundedConnectivity_and_isSeparatedConnectivity_iff_connAdjRight`,
  `isAbsoluteConnectivity_iff_exists_orderIso_connAdjLeft`,
  `isAbsoluteConnectivity_iff_leftInverse_and_rightInverse`,
  `isAbsoluteConnectivity_iff_bijective_connAdjLeft`,
  `isDegenerateConnectivity_iff_rightInverse_and_connAdjRight_bot_ne_bot`.
- **Singleton connectivities and concrete non-vacuity witnesses:**
  `isConnectivity_singleton`, `isSeparatedConnectivity_singleton_of_ne_bot`,
  `isTypicalConnectivity_singleton_of_ne_bot`, `isWellFoundedConnectivity_singleton_iff`,
  `isAbsoluteConnectivity_singleton_iff`, `isAbsoluteConnectivity_singleton_true_bool`,
  `absolute_matches_singleton_true_bool_and_not_exists_lt`,
  `isDegenerateConnectivity_univ_bool`, `isKernelConnectivity_singleton_false_bool`,
  `isSeparatedTypical_not_wellFounded_empty_bool`,
  `isWellFoundedSeparated_not_saturated_sixElemPreconnLattice`,
  `isSerraConnectivity_not_separated_ne_empty_set_bool`.

## Source correspondence

From `main.tex` (`arXiv:2501.19226`):
- Figure `\label{figA}` (lines 979–993): `TaxonomyClass`, `TaxonomyClass.HasseEdge`,
  `TaxonomyClass.covBy_iff_hasseEdge`, `TaxonomyClass.le_iff_reflTransGen_hasseEdge`,
  `TaxonomyClass.Matches`.
- Section 5, "Taxonomy of connectivity" (lines 1000–1007): `TaxonomyClass.instCompleteLattice`,
  `TaxonomyClass.Matches.mono`, `TaxonomyClass.matches_inf_iff`,
  `TaxonomyClass.matches_sInf_iff_of_isPreconnectivity`,
  `TaxonomyClass.isConnectivity_dual_range_preconnectivityExtension`,
  `TaxonomyClass.matches_connectivity_iff_wellFounded_or_notKernel`,
  `TaxonomyClass.matches_wellFounded_iff_kernel_or_wellFoundedTypical`,
  `TaxonomyClass.matches_saturated_iff_degenerate_or_serra`.
- Section 5, ten adjunction characterizations (lines 1011–1023):
  `isKernelConnectivity_iff_connAdjRight_bot_ne_bot` through
  `isDegenerateConnectivity_iff_rightInverse_and_connAdjRight_bot_ne_bot`.

## Formalization Notes

- **`arXiv:2501.19226`, `main.tex`, Section 5, line 1006 (typographical omission of "not"):**
  Line 1006 writes "every taxonomic group that does come with a reference to an example is the
  union of the taxonomic groups below it", whereas the caption of Figure `\label{figA}` (line 991)
  explains that example numbers mark examples falling in a given class *without* falling in any
  lower class. Indeed, on `(Bool, {true})`, `TaxonomyClass.absolute` (which carries example
  references in Figure `\label{figA}`) holds while no strictly lower taxonomic class holds
  (`absolute_matches_singleton_true_bool_and_not_exists_lt`). Conversely, the three non-empty
  internal classes in Figure `\label{figA}` that do *not* carry an example label (`connectivity`,
  `wellFounded`, and `saturated`, together with `empty`) are exact unions of the taxonomic classes
  strictly below them (`TaxonomyClass.matches_iff_exists_lt_of_unlabelled`).
-/

@[expose] public section

namespace Papers.arxiv_2501_19226

open scoped Papers.arxiv_2501_19226

/-! ### 1. Taxonomy Complete Lattice and Semantic Classes -/

/-- The fifteen taxonomic groups of preconnectivity lattices arranged in the Hasse diagram of the
connectivity taxonomy. -/
inductive TaxonomyClass : Type
  | empty | absolute | degenerate | serra | wellFoundedSeparated
  | kernel | saturated | wellFoundedTypical | separatedTypical
  | typical | separated | wellFounded | notKernel | connectivity | preconnectivity
  deriving DecidableEq

namespace TaxonomyClass

/-- Bottom-to-top linear extension of all fifteen elements of `TaxonomyClass`. -/
def allList : List TaxonomyClass :=
  [.empty, .degenerate, .absolute, .kernel, .serra, .wellFoundedSeparated, .saturated,
   .separatedTypical, .wellFoundedTypical, .typical, .separated, .wellFounded, .notKernel,
   .connectivity, .preconnectivity]

/-- Finite enumeration of `TaxonomyClass`. -/
instance instFintype : Fintype TaxonomyClass where
  elems := {.empty, .absolute, .degenerate, .serra, .wellFoundedSeparated, .kernel, .saturated,
    .wellFoundedTypical, .separatedTypical, .typical, .separated, .wellFounded, .notKernel,
    .connectivity, .preconnectivity}
  complete := by
    rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> decide

/-- `TaxonomyClass` is nontrivial. -/
instance instNontrivial : Nontrivial TaxonomyClass := ⟨⟨.empty, .preconnectivity, by decide⟩⟩

@[simp] lemma card : Fintype.card TaxonomyClass = 15 := rfl

/-- Boolean indicator of the 21 covering edges in the Hasse diagram of `TaxonomyClass`. -/
def hasseBool : TaxonomyClass → TaxonomyClass → Bool
  | .empty, .degenerate | .empty, .absolute => true
  | .degenerate, .kernel | .degenerate, .saturated => true
  | .absolute, .serra | .absolute, .wellFoundedSeparated => true
  | .serra, .saturated | .serra, .wellFoundedTypical => true
  | .wellFoundedSeparated, .wellFoundedTypical => true
  | .wellFoundedSeparated, .separatedTypical => true
  | .kernel, .wellFounded | .saturated, .wellFounded => true
  | .wellFoundedTypical, .wellFounded | .wellFoundedTypical, .typical => true
  | .separatedTypical, .typical | .separatedTypical, .separated => true
  | .typical, .notKernel | .separated, .notKernel => true
  | .wellFounded, .connectivity | .notKernel, .connectivity => true
  | .connectivity, .preconnectivity => true
  | _, _ => false

/-- Directed Hasse diagram edge relation on `TaxonomyClass`. -/
def HasseEdge (g₁ g₂ : TaxonomyClass) : Prop := hasseBool g₁ g₂ = true

lemma hasseEdge_def (g₁ g₂ : TaxonomyClass) : HasseEdge g₁ g₂ ↔ hasseBool g₁ g₂ = true := Iff.rfl

/-- Decidability of `TaxonomyClass.HasseEdge`. -/
instance instDecidableRelHasseEdge : DecidableRel HasseEdge :=
  fun g₁ g₂ ↦ inferInstanceAs (Decidable (hasseBool g₁ g₂ = true))

/-- Boolean partial-order table on `TaxonomyClass` matching upward reachability along
`HasseEdge`. -/
def leBool : TaxonomyClass → TaxonomyClass → Bool
  | .empty, _ => true
  | .absolute, .empty | .absolute, .degenerate | .absolute, .kernel => false
  | .absolute, _ => true
  | .degenerate, .degenerate | .degenerate, .kernel | .degenerate, .saturated
  | .degenerate, .wellFounded | .degenerate, .connectivity | .degenerate, .preconnectivity => true
  | .serra, .serra | .serra, .saturated | .serra, .wellFoundedTypical | .serra, .wellFounded
  | .serra, .typical | .serra, .notKernel | .serra, .connectivity | .serra, .preconnectivity =>
      true
  | .wellFoundedSeparated, .wellFoundedSeparated | .wellFoundedSeparated, .wellFoundedTypical
  | .wellFoundedSeparated, .separatedTypical | .wellFoundedSeparated, .wellFounded
  | .wellFoundedSeparated, .typical | .wellFoundedSeparated, .separated
  | .wellFoundedSeparated, .notKernel | .wellFoundedSeparated, .connectivity
  | .wellFoundedSeparated, .preconnectivity => true
  | .kernel, .kernel | .kernel, .wellFounded | .kernel, .connectivity
  | .kernel, .preconnectivity => true
  | .saturated, .saturated | .saturated, .wellFounded | .saturated, .connectivity
  | .saturated, .preconnectivity => true
  | .wellFoundedTypical, .wellFoundedTypical | .wellFoundedTypical, .wellFounded
  | .wellFoundedTypical, .typical | .wellFoundedTypical, .notKernel
  | .wellFoundedTypical, .connectivity | .wellFoundedTypical, .preconnectivity => true
  | .separatedTypical, .separatedTypical | .separatedTypical, .typical
  | .separatedTypical, .separated | .separatedTypical, .notKernel
  | .separatedTypical, .connectivity | .separatedTypical, .preconnectivity => true
  | .typical, .typical | .typical, .notKernel | .typical, .connectivity
  | .typical, .preconnectivity => true
  | .separated, .separated | .separated, .notKernel | .separated, .connectivity
  | .separated, .preconnectivity => true
  | .wellFounded, .wellFounded | .wellFounded, .connectivity | .wellFounded, .preconnectivity =>
      true
  | .notKernel, .notKernel | .notKernel, .connectivity | .notKernel, .preconnectivity => true
  | .connectivity, .connectivity | .connectivity, .preconnectivity => true
  | .preconnectivity, .preconnectivity => true
  | _, _ => false

/-- Computable binary join on `TaxonomyClass`, selecting the least common upper bound along the
bottom-to-top linear extension `allList`. -/
def supFun (g₁ g₂ : TaxonomyClass) : TaxonomyClass :=
  (allList.find? fun u ↦ leBool g₁ u && leBool g₂ u).getD .preconnectivity

/-- Computable binary meet on `TaxonomyClass`, selecting the greatest common lower bound along the
top-to-bottom reverse linear extension `allList.reverse`. -/
def infFun (g₁ g₂ : TaxonomyClass) : TaxonomyClass :=
  (allList.reverse.find? fun l ↦ leBool l g₁ && leBool l g₂).getD .empty

/-- Lattice structure on `TaxonomyClass` induced by `leBool`, `supFun`, and `infFun`. -/
instance instLattice : Lattice TaxonomyClass where
  le g₁ g₂ := leBool g₁ g₂ = true
  sup := supFun
  inf := infFun
  le_refl := by decide
  le_trans g₁ := by cases g₁ <;> decide
  le_antisymm := by decide
  le_sup_left := by decide
  le_sup_right := by decide
  sup_le g₁ := by cases g₁ <;> decide
  inf_le_left := by decide
  inf_le_right := by decide
  le_inf g₁ := by cases g₁ <;> decide

lemma le_def (g₁ g₂ : TaxonomyClass) : (g₁ ≤ g₂) ↔ leBool g₁ g₂ = true := Iff.rfl

/-- Decidable order relation `≤` on `TaxonomyClass`. -/
instance instDecidableLE : DecidableRel ((· ≤ ·) : TaxonomyClass → TaxonomyClass → Prop) :=
  fun g₁ g₂ ↦ inferInstanceAs (Decidable (leBool g₁ g₂ = true))

/-- Decidable strict order relation `<` on `TaxonomyClass`. -/
instance instDecidableLT : DecidableRel ((· < ·) : TaxonomyClass → TaxonomyClass → Prop) :=
  fun g₁ g₂ ↦ decidable_of_iff (g₁ ≤ g₂ ∧ ¬ g₂ ≤ g₁) lt_iff_le_not_ge.symm

/-- Bounded-order structure on `TaxonomyClass` with bottom `.empty` and top `.preconnectivity`. -/
instance instBoundedOrder : BoundedOrder TaxonomyClass where
  bot := .empty
  bot_le := by decide
  top := .preconnectivity
  le_top := by decide

@[simp] lemma bot_eq_empty : (⊥ : TaxonomyClass) = .empty := rfl
@[simp] lemma top_eq_preconnectivity : (⊤ : TaxonomyClass) = .preconnectivity := rfl

/-- Complete-lattice structure on `TaxonomyClass`. -/
noncomputable instance instCompleteLattice : CompleteLattice TaxonomyClass :=
  Fintype.toCompleteLattice TaxonomyClass

/-- The underlying `Lattice` of `TaxonomyClass.instCompleteLattice` coincides definitionally with
`TaxonomyClass.instLattice`. -/
theorem instCompleteLattice_toLattice : instCompleteLattice.toLattice = instLattice := rfl

/-- Covering relations in `TaxonomyClass` match the 21 edges of `HasseEdge` identically. -/
theorem covBy_iff_hasseEdge (g₁ g₂ : TaxonomyClass) : g₁ ⋖ g₂ ↔ HasseEdge g₁ g₂ := by
  rw [covBy_iff_lt_and_eq_or_eq]
  revert g₂
  cases g₁ <;> decide

/-- The partial order on `TaxonomyClass` is the exact reflexive-transitive closure of
`HasseEdge`. -/
theorem le_iff_reflTransGen_hasseEdge (g₁ g₂ : TaxonomyClass) :
    g₁ ≤ g₂ ↔ Relation.ReflTransGen HasseEdge g₁ g₂ := by
  refine ⟨fun hle ↦ ?_, fun hrt ↦ ?_⟩
  · have hwf : WellFounded ((· > ·) : TaxonomyClass → TaxonomyClass → Prop) := wellFounded_gt
    induction g₁ using hwf.induction with
    | h x ih =>
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact Relation.ReflTransGen.refl
      · obtain ⟨z, hxz, hzg₂⟩ := exists_covBy_le_of_lt hlt
        exact Relation.ReflTransGen.head ((covBy_iff_hasseEdge x z).mp hxz) (ih z hxz.lt hzg₂)
  · induction hrt with
    | refl => exact le_rfl
    | @tail b c _ hbc ih => exact ih.trans ((covBy_iff_hasseEdge b c).mpr hbc).le

/-- Semantic membership of a subset `C` of a complete lattice `L` in the taxonomic group
`g : TaxonomyClass`. -/
def Matches {L : Type*} [CompleteLattice L] (g : TaxonomyClass) (C : Set L) : Prop :=
  match g with
  | .empty => False
  | .absolute => IsAbsoluteConnectivity C
  | .degenerate => IsDegenerateConnectivity C
  | .serra => IsSerraConnectivity C
  | .wellFoundedSeparated => IsWellFoundedConnectivity C ∧ IsSeparatedConnectivity C
  | .kernel => IsKernelConnectivity C
  | .saturated => IsSaturatedConnectivity C
  | .wellFoundedTypical => IsWellFoundedConnectivity C ∧ IsTypicalConnectivity C
  | .separatedTypical => IsSeparatedConnectivity C ∧ IsTypicalConnectivity C
  | .typical => IsTypicalConnectivity C
  | .separated => IsSeparatedConnectivity C
  | .wellFounded => IsWellFoundedConnectivity C
  | .notKernel => IsConnectivity C ∧ ¬ IsKernelConnectivity C
  | .connectivity => IsConnectivity C
  | .preconnectivity => IsPreconnectivity C

section MatchesAPI
variable {L : Type*} [CompleteLattice L] {C : Set L}

@[simp, grind =] lemma matches_empty : empty.Matches C ↔ False := Iff.rfl
@[simp, grind =] lemma matches_absolute : absolute.Matches C ↔ IsAbsoluteConnectivity C := Iff.rfl
@[simp, grind =] lemma matches_degenerate :
    degenerate.Matches C ↔ IsDegenerateConnectivity C := Iff.rfl
@[simp, grind =] lemma matches_serra : serra.Matches C ↔ IsSerraConnectivity C := Iff.rfl
@[simp, grind =] lemma matches_wellFoundedSeparated :
    wellFoundedSeparated.Matches C ↔ IsWellFoundedConnectivity C ∧ IsSeparatedConnectivity C :=
  Iff.rfl
@[simp, grind =] lemma matches_kernel : kernel.Matches C ↔ IsKernelConnectivity C := Iff.rfl
@[simp, grind =] lemma matches_saturated :
    saturated.Matches C ↔ IsSaturatedConnectivity C := Iff.rfl
@[simp, grind =] lemma matches_wellFoundedTypical :
    wellFoundedTypical.Matches C ↔ IsWellFoundedConnectivity C ∧ IsTypicalConnectivity C :=
  Iff.rfl
@[simp, grind =] lemma matches_separatedTypical :
    separatedTypical.Matches C ↔ IsSeparatedConnectivity C ∧ IsTypicalConnectivity C := Iff.rfl
@[simp, grind =] lemma matches_typical : typical.Matches C ↔ IsTypicalConnectivity C := Iff.rfl
@[simp, grind =] lemma matches_separated :
    separated.Matches C ↔ IsSeparatedConnectivity C := Iff.rfl
@[simp, grind =] lemma matches_wellFounded :
    wellFounded.Matches C ↔ IsWellFoundedConnectivity C := Iff.rfl
@[simp, grind =] lemma matches_notKernel :
    notKernel.Matches C ↔ IsConnectivity C ∧ ¬ IsKernelConnectivity C := Iff.rfl
@[simp, grind =] lemma matches_connectivity : connectivity.Matches C ↔ IsConnectivity C := Iff.rfl
@[simp, grind =] lemma matches_preconnectivity :
    preconnectivity.Matches C ↔ IsPreconnectivity C := Iff.rfl

/-- Equivalent conjunction form of `typical.Matches C` bundling `IsConnectivity C`. -/
lemma matches_typical_iff_isConnectivity_and :
    typical.Matches C ↔ IsConnectivity C ∧ IsTypicalConnectivity C :=
  ⟨fun h ↦ ⟨h.isConnectivity, h⟩, And.right⟩

private def evalBool (g : TaxonomyClass) (bPre bConn b0 b1 b15 b2 b3 : Bool) : Bool :=
  match g with
  | .empty => false
  | .absolute => (bConn && b3) && ((b1 && !b0) && b2)
  | .degenerate => bConn && b0 && b2
  | .serra => (b1 && !b0) && b2
  | .wellFoundedSeparated => (bConn && b15) && (bConn && b3)
  | .kernel => bConn && b0
  | .saturated => bConn && b2
  | .wellFoundedTypical => (bConn && b15) && (b1 && !b0)
  | .separatedTypical => (bConn && b3) && (b1 && !b0)
  | .typical => b1 && !b0
  | .separated => bConn && b3
  | .wellFounded => bConn && b15
  | .notKernel => bConn && !b0
  | .connectivity => bConn
  | .preconnectivity => bPre

private def validAtoms (bPre bConn b0 b1 b15 b2 b3 : Bool) : Bool :=
  (!bConn || bPre) && (!b0 || b15) && (!b2 || b15) &&
    (!(bConn && b15) || b1) && (!b3 || !b0) && (!(b1 && !b0) || bConn)

private lemma matches_iff_evalBool (g : TaxonomyClass) (C : Set L)
    {bPre bConn b0 b1 b15 b2 b3 : Bool}
    (hPre : (bPre = true) ↔ IsPreconnectivity C) (hConn : (bConn = true) ↔ IsConnectivity C)
    (h0 : (b0 = true) ↔ IsCl0 C) (h1 : (b1 = true) ↔ IsCl1 C)
    (h15 : (b15 = true) ↔ IsCl1Half C) (h2 : (b2 = true) ↔ IsCl2 C)
    (h3 : (b3 = true) ↔ IsCl3 C) :
    g.Matches C ↔ evalBool g bPre bConn b0 b1 b15 b2 b3 = true := by
  have h0' : (b0 = false) ↔ (⊥ : L) ∉ C := by rw [Bool.eq_false_iff, ne_eq, h0, isCl0_iff]
  cases g with
  | degenerate =>
    simp [Matches, evalBool, eq_univ_iff_isConnectivity_and_isCl0_and_isCl2, hConn, h0, h2,
      and_assoc]
  | notKernel =>
    simp only [Matches, evalBool, isKernelConnectivity_iff, isCl0_iff, Bool.and_eq_true,
      Bool.not_eq_true', hConn, h0']
    tauto
  | _ =>
    simp [Matches, evalBool,
      ← isSeparatedConnectivity_and_isSerraConnectivity_iff_isAbsoluteConnectivity,
      isSerraConnectivity_iff, isTypicalConnectivity_iff, isWellFoundedConnectivity_iff,
      isSeparatedConnectivity_iff, isKernelConnectivity_iff, isSaturatedConnectivity_iff,
      hPre, hConn, h0, h0', h1, h15, h2, h3, and_assoc]

private lemma validAtoms_of_iff (C : Set L) {bPre bConn b0 b1 b15 b2 b3 : Bool}
    (hPre : (bPre = true) ↔ IsPreconnectivity C) (hConn : (bConn = true) ↔ IsConnectivity C)
    (h0 : (b0 = true) ↔ IsCl0 C) (h1 : (b1 = true) ↔ IsCl1 C)
    (h15 : (b15 = true) ↔ IsCl1Half C) (h2 : (b2 = true) ↔ IsCl2 C)
    (h3 : (b3 = true) ↔ IsCl3 C) :
    validAtoms bPre bConn b0 b1 b15 b2 b3 = true := by
  have c1 : (!bConn || bPre) = true := by
    cases bConn <;> simp only [Bool.not_false, Bool.true_or, Bool.not_true, Bool.false_or]
    exact hPre.mpr (hConn.mp rfl).isPreconnectivity
  have c2 : (!b0 || b15) = true := by
    cases b0 <;> simp only [Bool.not_false, Bool.true_or, Bool.not_true, Bool.false_or]
    exact h15.mpr (h0.mp rfl).isCl1Half
  have c3 : (!b2 || b15) = true := by
    cases b2 <;> simp only [Bool.not_false, Bool.true_or, Bool.not_true, Bool.false_or]
    exact h15.mpr (h2.mp rfl).isCl1Half
  have c4 : (!(bConn && b15) || b1) = true := by
    cases bConn <;> cases b15 <;>
      simp only [Bool.false_and, Bool.and_false, Bool.true_and, Bool.not_false, Bool.true_or,
        Bool.not_true, Bool.false_or]
    exact h1.mpr ((hConn.mp rfl).isCl1_of_isCl1Half (h15.mp rfl))
  have c5 : (!b3 || !b0) = true := by
    cases b3 <;> cases b0 <;>
      simp only [Bool.not_false, Bool.true_or, Bool.or_true, Bool.not_true]
    exact False.elim ((h3.mp rfl).not_isCl0 (h0.mp rfl))
  have c6 : (!(b1 && !b0) || bConn) = true := by
    cases b1 <;> cases b0 <;>
      simp only [Bool.false_and, Bool.not_true, Bool.and_false, Bool.not_false, Bool.true_and,
        Bool.true_or, Bool.false_or]
    exact hConn.mpr
      (isTypicalConnectivity_iff.mpr ⟨h1.mp rfl, fun hc0 ↦ by cases h0.mpr hc0⟩).isConnectivity
  rw [validAtoms, c1, c2, c3, c4, c5, c6]
  rfl

private lemma evalBool_mono_valid :
    ∀ bPre bConn b0 b1 b15 b2 b3 : Bool,
      validAtoms bPre bConn b0 b1 b15 b2 b3 = true →
      ∀ g₁ g₂ : TaxonomyClass, g₁ ≤ g₂ →
        evalBool g₁ bPre bConn b0 b1 b15 b2 b3 = true →
        evalBool g₂ bPre bConn b0 b1 b15 b2 b3 = true := by
  intro bPre bConn b0 b1 b15 b2 b3 hval
  cases bPre <;> cases bConn <;> cases b0 <;> cases b1 <;>
    cases b15 <;> cases b2 <;> cases b3 <;> first | contradiction | decide

private lemma evalBool_inf_valid :
    ∀ bPre bConn b0 b1 b15 b2 b3 : Bool,
      validAtoms bPre bConn b0 b1 b15 b2 b3 = true →
      ∀ g₁ g₂ : TaxonomyClass,
        evalBool (g₁ ⊓ g₂) bPre bConn b0 b1 b15 b2 b3 =
          (evalBool g₁ bPre bConn b0 b1 b15 b2 b3 &&
            evalBool g₂ bPre bConn b0 b1 b15 b2 b3) := by
  intro bPre bConn b0 b1 b15 b2 b3 hval
  cases bPre <;> cases bConn <;> cases b0 <;> cases b1 <;>
    cases b15 <;> cases b2 <;> cases b3 <;> first | contradiction | decide

/-- Order-faithfulness of `TaxonomyClass.Matches`: if `g₁ ≤ g₂` in `TaxonomyClass`, then
membership in `g₁` implies membership in `g₂`. -/
theorem Matches.mono {g₁ g₂ : TaxonomyClass} (hle : g₁ ≤ g₂) (h : g₁.Matches C) :
    g₂.Matches C := by
  classical
  have hval := validAtoms_of_iff C decide_eq_true_iff decide_eq_true_iff decide_eq_true_iff
    decide_eq_true_iff decide_eq_true_iff decide_eq_true_iff decide_eq_true_iff
  rw [matches_iff_evalBool _ C decide_eq_true_iff decide_eq_true_iff decide_eq_true_iff
    decide_eq_true_iff decide_eq_true_iff decide_eq_true_iff decide_eq_true_iff] at h ⊢
  exact evalBool_mono_valid _ _ _ _ _ _ _ hval g₁ g₂ hle h

/-- Binary meets in `TaxonomyClass` match semantic intersections of taxonomic groups across all
complete lattices `L` and subsets `C : Set L`. -/
@[simp, grind =] theorem matches_inf_iff (g₁ g₂ : TaxonomyClass) :
    (g₁ ⊓ g₂).Matches C ↔ g₁.Matches C ∧ g₂.Matches C := by
  classical
  have hval := validAtoms_of_iff C decide_eq_true_iff decide_eq_true_iff decide_eq_true_iff
    decide_eq_true_iff decide_eq_true_iff decide_eq_true_iff decide_eq_true_iff
  have hm := fun g ↦ matches_iff_evalBool g C decide_eq_true_iff decide_eq_true_iff
    decide_eq_true_iff decide_eq_true_iff decide_eq_true_iff decide_eq_true_iff decide_eq_true_iff
  rw [hm (g₁ ⊓ g₂), hm g₁, hm g₂, evalBool_inf_valid _ _ _ _ _ _ _ hval g₁ g₂, Bool.and_eq_true]

/-- Nonempty arbitrary meets `sInf S` in `TaxonomyClass` match semantic intersections across all
complete lattices `L` and subsets `C : Set L`. -/
theorem matches_sInf_iff_of_nonempty {S : Set TaxonomyClass} (hne : S.Nonempty) :
    (sInf S).Matches C ↔ ∀ g ∈ S, g.Matches C := by
  classical
  let F : Finset TaxonomyClass := S.toFinset
  have hFne : F.Nonempty := Set.toFinset_nonempty.mpr hne
  have hsInf : sInf S = F.inf' hFne id :=
    le_antisymm (Finset.le_inf' hFne _ fun _ hg ↦ sInf_le (Set.mem_toFinset.mp hg))
      (le_sInf fun _ hg ↦ Finset.inf'_le (f := id) (Set.mem_toFinset.mpr hg))
  rw [hsInf]
  have hfin : ∀ (G : Finset TaxonomyClass) (hG : G.Nonempty),
      (G.inf' hG id).Matches C ↔ ∀ g ∈ G, g.Matches C := by
    intro G hG
    induction hG using Finset.Nonempty.cons_induction with
    | singleton a => simp
    | cons a G ha hG ih => rw [Finset.inf'_cons hG, id_eq, matches_inf_iff, ih]; simp
  simpa [F] using hfin F hFne

/-- On preconnectivities `hC : IsPreconnectivity C`, arbitrary meets `sInf S` (including `S = ∅`)
in `TaxonomyClass` match semantic intersections. -/
theorem matches_sInf_iff_of_isPreconnectivity (hC : IsPreconnectivity C)
    (S : Set TaxonomyClass) :
    (sInf S).Matches C ↔ ∀ g ∈ S, g.Matches C := by
  classical
  by_cases hne : S.Nonempty
  · exact matches_sInf_iff_of_nonempty hne
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, sInf_empty, top_eq_preconnectivity]; simp [hC]

end MatchesAPI

section PreconnectivityExtension

/-- Extension of a taxonomic group `g : TaxonomyClass` inside the type of preconnectivities of a
complete lattice `L`. -/
def preconnectivityExtension (L : Type*) [CompleteLattice L] (g : TaxonomyClass) :
    Set {C : Set L // IsPreconnectivity C} := {C | g.Matches C.1}

lemma preconnectivityExtension_def (L : Type*) [CompleteLattice L] (g : TaxonomyClass) :
    preconnectivityExtension L g = {C | g.Matches C.1} := rfl

@[simp, grind =] lemma mem_preconnectivityExtension_iff {L : Type*} [CompleteLattice L]
    {P : {C : Set L // IsPreconnectivity C}} {g : TaxonomyClass} :
    P ∈ preconnectivityExtension L g ↔ g.Matches P.1 := Iff.rfl

/-- Arbitrary meets in `TaxonomyClass` map to arbitrary intersections of extensions inside the
lattice of classes of preconnectivities on `L`. -/
theorem preconnectivityExtension_sInf (L : Type*) [CompleteLattice L] (S : Set TaxonomyClass) :
    preconnectivityExtension L (sInf S) = ⋂ g ∈ S, preconnectivityExtension L g := by
  ext P; simp [matches_sInf_iff_of_isPreconnectivity P.2 S]

/-- In the dual complete lattice `(Set {C : Set L // IsPreconnectivity C})ᵒᵈ` of classes of
preconnectivities on `L`, the family of taxonomic extensions forms a kernel connectivity. -/
theorem isKernelConnectivity_dual_range_preconnectivityExtension
    (L : Type*) [CompleteLattice L] :
    IsKernelConnectivity
      (Set.range fun g : TaxonomyClass ↦ OrderDual.toDual (preconnectivityExtension L g)) := by
  rw [isKernelConnectivity_iff_forall_sSup_mem]
  intro T hT
  let S : Set TaxonomyClass := {g | OrderDual.toDual (preconnectivityExtension L g) ∈ T}
  refine ⟨sInf S, ?_⟩
  apply OrderDual.ofDual.injective
  rw [OrderDual.ofDual_toDual, ofDual_sSup, Set.sInf_eq_sInter, preconnectivityExtension_sInf]
  ext P
  rw [Set.mem_iInter₂, Set.mem_sInter]
  refine ⟨fun h A hA ↦ ?_, fun h g hg ↦ h (preconnectivityExtension L g) hg⟩
  obtain ⟨g, hg⟩ := hT hA
  have hA_eq : preconnectivityExtension L g = A := OrderDual.toDual.injective hg
  subst hA_eq
  exact h g hA

/-- In the dual complete lattice `(Set {C : Set L // IsPreconnectivity C})ᵒᵈ` of classes of
preconnectivities on `L`, the family of taxonomic extensions is a connectivity. -/
theorem isConnectivity_dual_range_preconnectivityExtension (L : Type*) [CompleteLattice L] :
    IsConnectivity
      (Set.range fun g : TaxonomyClass ↦ OrderDual.toDual (preconnectivityExtension L g)) :=
  (isKernelConnectivity_dual_range_preconnectivityExtension L).1

end PreconnectivityExtension

section InternalUnions
variable {L : Type*} [CompleteLattice L] {C : Set L}

/-- Every connectivity is either a well-founded connectivity or not a kernel connectivity. -/
theorem matches_connectivity_iff_wellFounded_or_notKernel :
    connectivity.Matches C ↔ wellFounded.Matches C ∨ notKernel.Matches C := by
  refine ⟨fun hC ↦ ?_, fun h ↦ h.elim (Matches.mono (by decide)) (Matches.mono (by decide))⟩
  by_cases hK : IsKernelConnectivity C
  · exact Or.inl hK.isWellFoundedConnectivity
  · exact Or.inr ⟨hC, hK⟩

/-- Every well-founded connectivity is either a kernel connectivity or a well-founded typical
connectivity. -/
theorem matches_wellFounded_iff_kernel_or_wellFoundedTypical :
    wellFounded.Matches C ↔ kernel.Matches C ∨ wellFoundedTypical.Matches C := by
  refine ⟨fun hwf ↦ ?_, fun h ↦ h.elim (Matches.mono (by decide)) (Matches.mono (by decide))⟩
  by_cases hK : IsKernelConnectivity C
  · exact Or.inl hK
  · exact Or.inr ⟨hwf, hwf.isTypicalConnectivity_iff_not_isKernelConnectivity.mpr hK⟩

/-- Equivalent three-branch union decomposition of `wellFounded` along all three of its lower
Hasse neighbors (`kernel`, `saturated`, and `wellFoundedTypical`). -/
theorem matches_wellFounded_iff_kernel_or_saturated_or_wellFoundedTypical :
    wellFounded.Matches C ↔
      kernel.Matches C ∨ saturated.Matches C ∨ wellFoundedTypical.Matches C :=
  ⟨fun h ↦ (matches_wellFounded_iff_kernel_or_wellFoundedTypical.mp h).imp id Or.inr,
   fun h ↦ h.elim (Matches.mono (by decide))
     (fun h' ↦ h'.elim (Matches.mono (by decide)) (Matches.mono (by decide)))⟩

/-- Every saturated connectivity is either the degenerate connectivity or a Serra connectivity. -/
theorem matches_saturated_iff_degenerate_or_serra :
    saturated.Matches C ↔ degenerate.Matches C ∨ serra.Matches C := by
  refine ⟨fun hsat ↦ ?_, fun h ↦ h.elim (Matches.mono (by decide)) (Matches.mono (by decide))⟩
  obtain ⟨hC, h2⟩ := isSaturatedConnectivity_iff.mp hsat
  by_cases h0 : IsCl0 C
  · exact Or.inl (hC.isDegenerateConnectivity_iff.mpr ⟨h0, h2⟩)
  · have hnotK : ¬ IsKernelConnectivity C := fun hK ↦ h0 (isKernelConnectivity_iff.mp hK).2
    exact Or.inr
      (isSerraConnectivity_iff_not_isKernelConnectivity_and_isSaturatedConnectivity.mpr
        ⟨hnotK, hsat⟩)

/-- Each unlabelled taxonomic group (`connectivity`, `wellFounded`, `saturated`, and `empty`) is
the exact union of the taxonomic groups strictly below it. -/
theorem matches_iff_exists_lt_of_unlabelled {g : TaxonomyClass}
    (hg : g = .connectivity ∨ g = .wellFounded ∨ g = .saturated ∨ g = .empty) :
    g.Matches C ↔ ∃ h < g, h.Matches C := by
  refine ⟨fun hm ↦ ?_, fun ⟨h, hlt, hm⟩ ↦ hm.mono hlt.le⟩
  rcases hg with rfl | rfl | rfl | rfl
  · exact (matches_connectivity_iff_wellFounded_or_notKernel.mp hm).elim
      (fun hw ↦ ⟨.wellFounded, by decide, hw⟩) (fun hn ↦ ⟨.notKernel, by decide, hn⟩)
  · exact (matches_wellFounded_iff_kernel_or_wellFoundedTypical.mp hm).elim
      (fun hk ↦ ⟨.kernel, by decide, hk⟩) (fun hwt ↦ ⟨.wellFoundedTypical, by decide, hwt⟩)
  · exact (matches_saturated_iff_degenerate_or_serra.mp hm).elim
      (fun hd ↦ ⟨.degenerate, by decide, hd⟩) (fun hs ↦ ⟨.serra, by decide, hs⟩)
  · exact False.elim hm

end InternalUnions
end TaxonomyClass

/-! ### 2. Ten Connectivity Adjunction Characterizations of Taxonomic Groups -/

section AdjunctionCharacterizations
variable {L : Type*} [CompleteLattice L] {C : Set L}

/-- In a connectivity lattice `(L, C)`, the right adjoint `connAdjRight hC` sends `x` to `⊥` if
and only if `x` has no `C`-components. -/
theorem connAdjRight_eq_bot_iff_connComponents_eq_empty (hC : IsConnectivity C) {x : L} :
    connAdjRight hC x = ⊥ ↔ connComponents C x = ∅ := by
  rw [← Exterior.toAmbientSet_inj, toAmbientSet_connAdjRight, Exterior.toAmbientSet_bot]

/-- In a connectivity lattice `(L, C)`, the right adjoint preserves the bottom element
(`connAdjRight hC ⊥ = ⊥`) if and only if `⊥ ∉ C` (`¬ IsCl0 C`). -/
theorem connAdjRight_bot_eq_bot_iff_not_isCl0 (hC : IsConnectivity C) :
    connAdjRight hC ⊥ = ⊥ ↔ ¬ IsCl0 C := by
  rw [connAdjRight_eq_bot_iff_connComponents_eq_empty hC, isCl0_iff]
  refine ⟨fun hemp hb ↦ ?_, connComponents_bot_of_notMem⟩
  rw [connComponents_bot_of_mem hb] at hemp
  exact Set.singleton_ne_empty ⊥ hemp

/-- **Characterization 1 (Kernel connectivity):** In a connectivity lattice `(L, C)`, `C` is a
kernel connectivity if and only if the right adjoint `connAdjRight hC` does not preserve `⊥`. -/
theorem isKernelConnectivity_iff_connAdjRight_bot_ne_bot (hC : IsConnectivity C) :
    IsKernelConnectivity C ↔ connAdjRight hC ⊥ ≠ ⊥ := by
  rw [ne_eq, connAdjRight_bot_eq_bot_iff_not_isCl0 hC, not_not, isKernelConnectivity_iff,
    and_iff_right hC]

/-- **Characterization 2 (Not kernel connectivity):** In a connectivity lattice `(L, C)`, `C` is
not a kernel connectivity if and only if the right adjoint `connAdjRight hC` preserves `⊥`. -/
theorem not_isKernelConnectivity_iff_connAdjRight_bot_eq_bot (hC : IsConnectivity C) :
    ¬ IsKernelConnectivity C ↔ connAdjRight hC ⊥ = ⊥ := by
  rw [isKernelConnectivity_iff_connAdjRight_bot_ne_bot hC, not_ne_iff]

/-- **Characterization 3 (Well-founded connectivity):** In a connectivity lattice `(L, C)`, `C` is
a well-founded connectivity if and only if the right adjoint `connAdjRight hC` reflects `⊥`. -/
theorem isWellFoundedConnectivity_iff_connAdjRight_eq_bot_imp (hC : IsConnectivity C) :
    IsWellFoundedConnectivity C ↔ ∀ x : L, connAdjRight hC x = ⊥ → x = ⊥ := by
  rw [isWellFoundedConnectivity_iff, and_iff_right hC, isCl1Half_iff]
  refine ⟨fun h15 x hxR ↦ ?_, fun hrefl a ha ↦ ?_⟩
  · by_contra hx
    obtain ⟨c, hcC, hcx⟩ := h15 hx
    obtain ⟨m, ⟨hm, -⟩, -⟩ := hC.existsUnique_connComponents hcC hcx
    have hemp := (connAdjRight_eq_bot_iff_connComponents_eq_empty hC).mp hxR
    exact Set.notMem_empty m (hemp ▸ hm)
  · have hne : connComponents C a ≠ ∅ := fun hemp ↦
      ha (hrefl a ((connAdjRight_eq_bot_iff_connComponents_eq_empty hC).mpr hemp))
    obtain ⟨m, hm⟩ := Set.nonempty_iff_ne_empty.mpr hne
    exact ⟨m, connComponents_subset C a hm, connComponents_le hm⟩

/-- **Characterization 4 (Saturated connectivity):** In a connectivity lattice `(L, C)`, `C` is a
saturated connectivity if and only if `connAdjRight hC` is a right inverse of `connAdjLeft C`. -/
theorem isSaturatedConnectivity_iff_rightInverse_connAdjRight (hC : IsConnectivity C) :
    IsSaturatedConnectivity C ↔ Function.RightInverse (connAdjRight hC) (connAdjLeft C) := by
  rw [isSaturatedConnectivity_iff, and_iff_right hC, hC.isCl2_iff_rightInverse_connAdjRight]

/-- **Characterization 5 (Well-founded typical connectivity):** In a connectivity lattice
`(L, C)`, `C` is a well-founded typical connectivity if and only if `connAdjRight hC` both
preserves and reflects `⊥`. -/
theorem isWellFoundedConnectivity_and_isTypicalConnectivity_iff_connAdjRight
    (hC : IsConnectivity C) :
    (IsWellFoundedConnectivity C ∧ IsTypicalConnectivity C) ↔
      connAdjRight hC ⊥ = ⊥ ∧ ∀ x : L, connAdjRight hC x = ⊥ → x = ⊥ := by
  refine ⟨fun ⟨hwf, htyp⟩ ↦ ?_, fun ⟨hbot, hrefl⟩ ↦ ?_⟩
  · exact ⟨(not_isKernelConnectivity_iff_connAdjRight_bot_eq_bot hC).mp
      (hwf.isTypicalConnectivity_iff_not_isKernelConnectivity.mp htyp),
      (isWellFoundedConnectivity_iff_connAdjRight_eq_bot_imp hC).mp hwf⟩
  · have hwf : IsWellFoundedConnectivity C :=
      (isWellFoundedConnectivity_iff_connAdjRight_eq_bot_imp hC).mpr hrefl
    exact ⟨hwf, hwf.isTypicalConnectivity_iff_not_isKernelConnectivity.mpr
      ((not_isKernelConnectivity_iff_connAdjRight_bot_eq_bot hC).mpr hbot)⟩

/-- Compact form of Characterization 5: `(L, C)` is a well-founded typical connectivity lattice if
and only if `connAdjRight hC x = ⊥ ↔ x = ⊥` for every `x : L`. -/
theorem isWellFoundedConnectivity_and_isTypicalConnectivity_iff_connAdjRight_eq_bot_iff
    (hC : IsConnectivity C) :
    (IsWellFoundedConnectivity C ∧ IsTypicalConnectivity C) ↔
      ∀ x : L, connAdjRight hC x = ⊥ ↔ x = ⊥ := by
  rw [isWellFoundedConnectivity_and_isTypicalConnectivity_iff_connAdjRight hC]
  exact ⟨fun ⟨hbot, hrefl⟩ x ↦ ⟨hrefl x, fun hx ↦ hx ▸ hbot⟩,
    fun h ↦ ⟨(h ⊥).mpr rfl, fun x hx ↦ (h x).mp hx⟩⟩

/-- **Characterization 6 (Serra connectivity):** In a connectivity lattice `(L, C)`, `C` is a
Serra connectivity if and only if `connAdjRight hC` is a right inverse of `connAdjLeft C` and
preserves `⊥`. -/
theorem isSerraConnectivity_iff_rightInverse_and_connAdjRight_bot_eq_bot
    (hC : IsConnectivity C) :
    IsSerraConnectivity C ↔
      Function.RightInverse (connAdjRight hC) (connAdjLeft C) ∧ connAdjRight hC ⊥ = ⊥ := by
  rw [hC.isSerraConnectivity_iff, and_comm,
    isSaturatedConnectivity_iff_rightInverse_connAdjRight hC,
    not_isKernelConnectivity_iff_connAdjRight_bot_eq_bot hC]

/-- **Characterization 7 (Separated connectivity):** In a connectivity lattice `(L, C)`, `C` is a
separated connectivity if and only if `connAdjRight hC` is a left inverse of `connAdjLeft C`. -/
theorem isSeparatedConnectivity_iff_leftInverse_connAdjRight (hC : IsConnectivity C) :
    IsSeparatedConnectivity C ↔ Function.LeftInverse (connAdjRight hC) (connAdjLeft C) := by
  rw [isSeparatedConnectivity_iff, and_iff_right hC, isCl3_iff_leftInverse_connAdjRight hC]

/-- **Characterization 8 (Well-founded separated connectivity):** In a connectivity lattice
`(L, C)`, `C` is a well-founded separated connectivity if and only if `connAdjRight hC` is a left
inverse of `connAdjLeft C` and reflects `⊥`. -/
theorem isWellFoundedConnectivity_and_isSeparatedConnectivity_iff_connAdjRight
    (hC : IsConnectivity C) :
    (IsWellFoundedConnectivity C ∧ IsSeparatedConnectivity C) ↔
      Function.LeftInverse (connAdjRight hC) (connAdjLeft C) ∧
        ∀ x : L, connAdjRight hC x = ⊥ → x = ⊥ := by
  rw [and_comm, isSeparatedConnectivity_iff_leftInverse_connAdjRight hC,
    isWellFoundedConnectivity_iff_connAdjRight_eq_bot_imp hC]

/-- **Characterization 9a (Absolute connectivity via order isomorphism):** In a connectivity
lattice `(L, C)`, `C` is an absolute connectivity if and only if `connAdjLeft C` underlies an
order isomorphism `Exterior ↥C ≃o L`. -/
theorem isAbsoluteConnectivity_iff_exists_orderIso_connAdjLeft (hC : IsConnectivity C) :
    IsAbsoluteConnectivity C ↔ ∃ e : Exterior ↥C ≃o L, ⇑e = connAdjLeft C := by
  rw [isAbsoluteConnectivity_iff, and_iff_right hC]

/-- **Characterization 9b (Absolute connectivity via two-sided inverse):** In a connectivity
lattice `(L, C)`, `C` is an absolute connectivity if and only if `connAdjRight hC` is both a left
inverse and a right inverse of `connAdjLeft C`. -/
theorem isAbsoluteConnectivity_iff_leftInverse_and_rightInverse (hC : IsConnectivity C) :
    IsAbsoluteConnectivity C ↔
      Function.LeftInverse (connAdjRight hC) (connAdjLeft C) ∧
        Function.RightInverse (connAdjRight hC) (connAdjLeft C) := by
  refine ⟨fun habs ↦ ⟨habs.leftInverse_connAdjRight, habs.rightInverse_connAdjRight⟩,
    fun ⟨hleft, hright⟩ ↦ ?_⟩
  have hsep : IsSeparatedConnectivity C :=
    (isSeparatedConnectivity_iff_leftInverse_connAdjRight hC).mpr hleft
  have hsat : IsSaturatedConnectivity C :=
    (isSaturatedConnectivity_iff_rightInverse_connAdjRight hC).mpr hright
  have hserra : IsSerraConnectivity C :=
    hC.isSerraConnectivity_iff.mpr ⟨hsep.not_isKernelConnectivity, hsat⟩
  exact isSeparatedConnectivity_and_isSerraConnectivity_iff_isAbsoluteConnectivity.mp
    ⟨hsep, hserra⟩

/-- **Characterization 9c (Absolute connectivity via bijectivity):** In a connectivity lattice
`(L, C)`, `C` is an absolute connectivity if and only if `connAdjLeft C` is bijective. -/
theorem isAbsoluteConnectivity_iff_bijective_connAdjLeft (hC : IsConnectivity C) :
    IsAbsoluteConnectivity C ↔ Function.Bijective (connAdjLeft C) := by
  rw [isAbsoluteConnectivity_iff_leftInverse_and_rightInverse hC]
  refine ⟨fun ⟨hleft, hright⟩ ↦ ⟨hleft.injective, hright.surjective⟩, fun ⟨hinj, hsurj⟩ ↦ ?_⟩
  refine ⟨fun D ↦ hinj (hC.galoisConnection.l_u_l_eq_l D), fun x ↦ ?_⟩
  obtain ⟨D, rfl⟩ := hsurj x
  exact hC.galoisConnection.l_u_l_eq_l D

/-- **Characterization 10 (Degenerate connectivity):** In a connectivity lattice `(L, C)`, `C` is
the degenerate connectivity (`C = Set.univ`) if and only if `connAdjRight hC` is a right inverse
of `connAdjLeft C` and does not preserve `⊥`. -/
theorem isDegenerateConnectivity_iff_rightInverse_and_connAdjRight_bot_ne_bot
    (hC : IsConnectivity C) :
    IsDegenerateConnectivity C ↔
      Function.RightInverse (connAdjRight hC) (connAdjLeft C) ∧ connAdjRight hC ⊥ ≠ ⊥ := by
  rw [hC.isDegenerateConnectivity_iff, and_comm, hC.isCl2_iff_rightInverse_connAdjRight,
    ← isKernelConnectivity_iff_connAdjRight_bot_ne_bot hC, isKernelConnectivity_iff,
    and_iff_right hC]

end AdjunctionCharacterizations

/-! ### 3. Singleton Connectivities and Concrete Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Every singleton `{c}` in a complete lattice `L` is a connectivity. -/
theorem isConnectivity_singleton {L : Type*} [CompleteLattice L] (c : L) :
    IsConnectivity ({c} : Set L) := by
  rw [isConnectivity_iff, isSubchainmail_iff]
  intro M hM
  obtain ⟨m₀, hm₀⟩ := hM.1
  have himg : ((↑) '' M : Set L) = {c} := by
    ext y
    simp only [Set.mem_image, Set.mem_singleton_iff]
    exact ⟨fun ⟨m, _, hmy⟩ ↦ hmy ▸ Set.mem_singleton_iff.mp m.2,
      fun hy ↦ ⟨m₀, hm₀, (Set.mem_singleton_iff.mp m₀.2).trans hy.symm⟩⟩
  exact ⟨c, Set.mem_singleton c, by rw [himg]; exact isLUB_singleton⟩

/-- Every non-bottom singleton `{c}` (`c ≠ ⊥`) in a complete lattice `L` is a separated
connectivity. -/
theorem isSeparatedConnectivity_singleton_of_ne_bot {L : Type*} [CompleteLattice L] {c : L}
    (hc : c ≠ ⊥) : IsSeparatedConnectivity ({c} : Set L) := by
  have hC : IsConnectivity ({c} : Set L) := isConnectivity_singleton c
  rw [isSeparatedConnectivity_iff_leftInverse_connAdjRight hC]
  intro D
  let c₀ : ↥({c} : Set L) := ⟨c, Set.mem_singleton c⟩
  by_cases hcD : c₀ ∈ D
  · have hD : D = Exterior.singleton c₀ := SetLike.ext fun d ↦ by
      have hd : d = c₀ := Subtype.ext (Set.mem_singleton_iff.mp d.2)
      subst hd
      simpa using hcD
    rw [hD, connAdjRight_connAdjLeft_singleton]
  · have hD : D = ⊥ := SetLike.ext fun d ↦ by
      have hd : d = c₀ := Subtype.ext (Set.mem_singleton_iff.mp d.2)
      subst hd
      simp [hcD]
    rw [hD, connAdjLeft_bot]
    exact (connAdjRight_bot_eq_bot_iff_not_isCl0 hC).mpr fun h0 ↦
      hc (Set.mem_singleton_iff.mp (isCl0_iff.mp h0)).symm

/-- Every non-bottom singleton `{c}` (`c ≠ ⊥`) in a complete lattice `L` is a typical
connectivity. -/
theorem isTypicalConnectivity_singleton_of_ne_bot {L : Type*} [CompleteLattice L] {c : L}
    (hc : c ≠ ⊥) : IsTypicalConnectivity ({c} : Set L) := by
  refine isTypicalConnectivity_iff.mpr ⟨isCl1_iff.mpr fun X hXC ⟨x₀, hx₀⟩ _ ↦ ?_, fun h0 ↦
    hc (Set.mem_singleton_iff.mp (isCl0_iff.mp h0)).symm⟩
  have hX : X = {c} := Set.Subset.antisymm hXC
    (Set.singleton_subset_iff.mpr ((Set.mem_singleton_iff.mp (hXC hx₀)) ▸ hx₀))
  rw [hX, sSup_singleton]
  exact Set.mem_singleton c

/-- A singleton `{c}` in `L` is a well-founded connectivity if and only if `c` lies below every
non-bottom element of `L`. -/
theorem isWellFoundedConnectivity_singleton_iff {L : Type*} [CompleteLattice L] {c : L} :
    IsWellFoundedConnectivity ({c} : Set L) ↔ ∀ a : L, a ≠ ⊥ → c ≤ a := by
  rw [isWellFoundedConnectivity_iff, and_iff_right (isConnectivity_singleton c), isCl1Half_iff]
  simp

/-- A non-bottom singleton `{c}` (`c ≠ ⊥`) in `L` is an absolute connectivity if and only if every
element of `L` is either `⊥` or `c`. -/
theorem isAbsoluteConnectivity_singleton_iff {L : Type*} [CompleteLattice L] {c : L}
    (hc : c ≠ ⊥) :
    IsAbsoluteConnectivity ({c} : Set L) ↔ ∀ x : L, x = ⊥ ∨ x = c := by
  have hC : IsConnectivity ({c} : Set L) := isConnectivity_singleton c
  have hsep : IsSeparatedConnectivity ({c} : Set L) :=
    isSeparatedConnectivity_singleton_of_ne_bot hc
  rw [isAbsoluteConnectivity_iff_leftInverse_and_rightInverse hC,
    and_iff_right ((isSeparatedConnectivity_iff_leftInverse_connAdjRight hC).mp hsep),
    ← hC.isCl2_iff_rightInverse_connAdjRight, isCl2_iff]
  refine ⟨fun h2 x ↦ ?_, fun hall x ↦ ?_⟩
  · obtain ⟨X, hXC, rfl⟩ := h2 x
    by_cases hne : X.Nonempty
    · obtain ⟨y, hy⟩ := hne
      have hX : X = {c} := Set.Subset.antisymm hXC
        (Set.singleton_subset_iff.mpr ((Set.mem_singleton_iff.mp (hXC hy)) ▸ hy))
      exact Or.inr (by rw [hX, sSup_singleton])
    · exact Or.inl (by rw [Set.not_nonempty_iff_eq_empty.mp hne, sSup_empty])
  · rcases hall x with hx | hx
    · exact ⟨∅, Set.empty_subset _, hx.trans sSup_empty.symm⟩
    · exact ⟨{c}, Set.Subset.rfl, hx.trans sSup_singleton.symm⟩

/-- On the nontrivial complete lattice `Bool`, `{true}` is an absolute connectivity (and hence
also a well-founded separated connectivity and a Serra connectivity). -/
theorem isAbsoluteConnectivity_singleton_true_bool :
    IsAbsoluteConnectivity ({true} : Set Bool) :=
  (isAbsoluteConnectivity_singleton_iff Bool.false_ne_true.symm).mpr fun b ↦ by cases b <;> simp

/-- Witness on `(Bool, {true})` that `TaxonomyClass.absolute` holds whereas no strictly smaller
taxonomic group in `TaxonomyClass` holds. -/
theorem absolute_matches_singleton_true_bool_and_not_exists_lt :
    TaxonomyClass.absolute.Matches ({true} : Set Bool) ∧
      ¬ ∃ h < TaxonomyClass.absolute, h.Matches ({true} : Set Bool) := by
  refine ⟨isAbsoluteConnectivity_singleton_true_bool, fun ⟨h, hlt, hm⟩ ↦ ?_⟩
  have h_emp : h = .empty := by clear hm; revert h hlt; decide
  subst h_emp
  exact hm

/-- On `Bool`, `Set.univ` is the degenerate connectivity and is not an absolute connectivity. -/
theorem isDegenerateConnectivity_univ_bool :
    IsDegenerateConnectivity (Set.univ : Set Bool) ∧
      ¬ IsAbsoluteConnectivity (Set.univ : Set Bool) := by
  refine ⟨rfl, fun habs ↦ ?_⟩
  have hm : (TaxonomyClass.degenerate ⊓ TaxonomyClass.absolute).Matches (Set.univ : Set Bool) :=
    (TaxonomyClass.matches_inf_iff .degenerate .absolute).mpr ⟨rfl, habs⟩
  exact hm

/-- On `Bool`, `{false}` is a kernel connectivity that is neither degenerate nor saturated. -/
theorem isKernelConnectivity_singleton_false_bool :
    IsKernelConnectivity ({false} : Set Bool) ∧
      ¬ IsDegenerateConnectivity ({false} : Set Bool) ∧
      ¬ IsSaturatedConnectivity ({false} : Set Bool) := by
  have hK : IsKernelConnectivity ({false} : Set Bool) :=
    isKernelConnectivity_iff.mpr ⟨isConnectivity_singleton false, isCl0_iff.mpr rfl⟩
  have hnot_deg : ¬ IsDegenerateConnectivity ({false} : Set Bool) := fun hdeg ↦ by
    have ht : true ∈ ({false} : Set Bool) := hdeg.symm ▸ Set.mem_univ true
    exact Bool.false_ne_true (Set.mem_singleton_iff.mp ht).symm
  refine ⟨hK, hnot_deg, fun hsat ↦ hnot_deg ?_⟩
  exact (TaxonomyClass.matches_inf_iff .kernel .saturated).mpr ⟨hK, hsat⟩

/-- On `Bool`, `∅` is a separated typical connectivity that is not well-founded. -/
theorem isSeparatedTypical_not_wellFounded_empty_bool :
    IsSeparatedConnectivity (∅ : Set Bool) ∧
      IsTypicalConnectivity (∅ : Set Bool) ∧
      ¬ IsWellFoundedConnectivity (∅ : Set Bool) := by
  have hC : IsConnectivity (∅ : Set Bool) := isConnectivity_iff.mpr isSubchainmail_empty
  have hsep : IsSeparatedConnectivity (∅ : Set Bool) := by
    rw [isSeparatedConnectivity_iff_leftInverse_connAdjRight hC]
    intro D
    have hD : D = ⊥ := SetLike.ext fun x ↦ False.elim x.2
    rw [hD, connAdjLeft_bot]
    exact (connAdjRight_bot_eq_bot_iff_not_isCl0 hC).mpr fun h0 ↦ isCl0_iff.mp h0
  have htyp : IsTypicalConnectivity (∅ : Set Bool) :=
    isTypicalConnectivity_iff.mpr ⟨isCl1_iff.mpr fun _ hX ⟨x, hx⟩ _ ↦ False.elim (hX hx),
      fun h0 ↦ isCl0_iff.mp h0⟩
  refine ⟨hsep, htyp, fun hwf ↦ ?_⟩
  obtain ⟨c, hc, -⟩ := isCl1Half_iff.mp (isWellFoundedConnectivity_iff.mp hwf).2
    Bool.false_ne_true.symm
  exact hc

/-- On `SixElemPreconnLattice`, `{.n2}` is a well-founded separated connectivity that is neither
saturated nor absolute. -/
theorem isWellFoundedSeparated_not_saturated_sixElemPreconnLattice :
    IsWellFoundedConnectivity ({.n2} : Set SixElemPreconnLattice) ∧
      IsSeparatedConnectivity ({.n2} : Set SixElemPreconnLattice) ∧
      ¬ IsSaturatedConnectivity ({.n2} : Set SixElemPreconnLattice) ∧
      ¬ IsAbsoluteConnectivity ({.n2} : Set SixElemPreconnLattice) := by
  have hn2 : (SixElemPreconnLattice.n2 : SixElemPreconnLattice) ≠ ⊥ := by decide
  have hwf : IsWellFoundedConnectivity ({.n2} : Set SixElemPreconnLattice) :=
    isWellFoundedConnectivity_singleton_iff.mpr fun a ha ↦ by cases a <;> revert ha <;> decide
  have hsep : IsSeparatedConnectivity ({.n2} : Set SixElemPreconnLattice) :=
    isSeparatedConnectivity_singleton_of_ne_bot hn2
  have hnot_abs : ¬ IsAbsoluteConnectivity ({.n2} : Set SixElemPreconnLattice) := fun habs ↦ by
    have h6 := (isAbsoluteConnectivity_singleton_iff hn2).mp habs .n6
    revert h6
    decide
  refine ⟨hwf, hsep, fun hsat ↦ hnot_abs ?_, hnot_abs⟩
  exact (TaxonomyClass.matches_inf_iff .saturated .separated).mpr ⟨hsat, hsep⟩

/-- On `Set Bool`, the family `{S : Set Bool | S ≠ ∅}` of nonempty subsets is a Serra connectivity
that is not a separated connectivity. -/
theorem isSerraConnectivity_not_separated_ne_empty_set_bool :
    IsSerraConnectivity {S : Set Bool | S ≠ ∅} ∧
      ¬ IsSeparatedConnectivity {S : Set Bool | S ≠ ∅} := by
  let C : Set (Set Bool) := {S : Set Bool | S ≠ ∅}
  have hC_eq : C = (Set.univ : Set (Set Bool)) \ {∅} := by ext S; simp [C]
  have hserra : IsSerraConnectivity C := by
    rw [hC_eq]
    exact (isSerraConnection_iff_bot_mem_and_isSerraConnectivity_diff_bot.mp
      isSerraConnection_univ).2
  refine ⟨hserra, fun hsep ↦ ?_⟩
  let S₀ : Set (Set Bool) := {{false}, {true}}
  have hdis : IsTotallyMailDisconnectedIn {S : Set Bool | S ≠ ⊥} S₀ := by
    rw [isTotallyMailDisconnectedIn_ne_bot_iff]
    refine ⟨?_, ?_⟩
    · rintro X (rfl | h)
      · exact Set.singleton_ne_empty false
      · exact (Set.mem_singleton_iff.mp h) ▸ Set.singleton_ne_empty true
    · intro X hX Y hY hXY
      rcases hX with rfl | hX <;> rcases hY with rfl | hY
      · exact absurd rfl hXY
      · cases Set.mem_singleton_iff.mp hY
        exact Set.disjoint_singleton.mpr Bool.false_ne_true
      · cases Set.mem_singleton_iff.mp hX
        exact Set.disjoint_singleton.mpr Bool.false_ne_true.symm
      · cases Set.mem_singleton_iff.mp hX
        cases Set.mem_singleton_iff.mp hY
        exact absurd rfl hXY
  let D : Exterior ↥C := Exterior.ofTotallyMailDisconnectedIn hdis
  have hjoin : connAdjLeft C D = Set.univ := by
    rw [connAdjLeft_def, Exterior.toAmbientSet_ofTotallyMailDisconnectedIn]
    ext b
    cases b <;> simp [S₀]
  have huniv_mem : (Set.univ : Set Bool) ∈ C := Set.univ_nonempty.ne_empty
  have hcl3 := isCl3_iff.mp (isSeparatedConnectivity_iff.mp hsep).2 D
  rw [Exterior.toAmbientSet_ofTotallyMailDisconnectedIn, hjoin,
    connComponents_of_mem huniv_mem] at hcl3
  have hf_eq : ({false} : Set Bool) = Set.univ :=
    Set.mem_singleton_iff.mp (hcl3 ▸ Or.inl rfl)
  have ht_mem : true ∈ ({false} : Set Bool) := hf_eq.symm ▸ Set.mem_univ true
  exact Bool.false_ne_true (Set.mem_singleton_iff.mp ht_mem).symm

end NonVacuityWitnesses

end Papers.arxiv_2501_19226
