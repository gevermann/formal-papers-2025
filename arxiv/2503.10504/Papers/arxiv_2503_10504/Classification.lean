module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Curtis Bright, Amadou Keita, Brett Stevens,
   "Myrvold's Results on Orthogonal Triples of 10 × 10 Latin Squares: A SAT Investigation",
   arXiv:2503.10504v2, https://arxiv.org/abs/2503.10504, DOI: https://doi.org/10.37236/13960.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_10504.Defs
public import Papers.arxiv_2503_10504.AppendixWitnessesA
public import Papers.arxiv_2503_10504.AppendixWitnessesB
public import Papers.arxiv_2503_10504.CompositionDuality
public import Papers.arxiv_2503_10504.SymmetryAndTypes
public import Papers.arxiv_2503_10504.Nonexistence
public import Papers.arxiv_2503_10504.SATEncoding

/-!
# Complete 28-Case Classification of Myrvold Coloured Transversal Representation Pairs

Unifies the eight explicit Appendix normal-form witnesses, the 20-case combinatorial nonexistence
proofs, the Section 4.5 normal-form symmetry-breaking reduction (Theorem 4.1), the Section 4 SAT
encoding soundness/completeness equivalence, and the Section 3.2 orthogonal-triple / mutual-TRP
duality into the complete classification of all `28` unordered (and `49` ordered) Myrvold pair
types for `10 × 10` Latin squares under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2503.10504».exists_normalForm_witness_of_satisfiablePairType`
- `Papers.«arxiv-2503.10504».exists_ordered_normalForm_of_satisfiablePairType`
- `Papers.«arxiv-2503.10504».myrvold_ordered_sat_classification`
- `Papers.«arxiv-2503.10504».myrvold_totalizer_sat_classification`
- `Papers.«arxiv-2503.10504».myrvold_pairType_classification`
- `Papers.«arxiv-2503.10504».myrvold_vx_omega_dichotomy`
- `Papers.«arxiv-2503.10504».not_exists_mutualTRP_triple_of_not_satisfiablePairType`
- `Papers.«arxiv-2503.10504».not_exists_orthogonal_triple_of_not_satisfiablePairType`

## Source correspondence

- `main-arxiv.tex` (`arXiv:2503.10504v2`):
  - Section 1, Section 2.2, Section 4, Section 5 (lines 1282–1340), Section 6, and Appendix:
    `exists_normalForm_witness_of_satisfiablePairType`,
    `exists_ordered_normalForm_of_satisfiablePairType`,
    `myrvold_ordered_sat_classification`, `myrvold_totalizer_sat_classification`,
    `myrvold_pairType_classification`, `myrvold_vx_omega_dichotomy`,
    `not_exists_mutualTRP_triple_of_not_satisfiablePairType`,
    `not_exists_orthogonal_triple_of_not_satisfiablePairType`.
-/

public section

namespace Papers.arxiv_2503_10504

open LatinSquare

private lemma isSubsquareConsistent_symm {P Q : LatinSquare (Fin 10)}
    (h : IsSubsquareConsistent P Q) : IsSubsquareConsistent Q P := by
  rcases isSubsquareConsistent_iff.mp h with h1 | h2
  · obtain ⟨hP, hQ⟩ := isSubsquareConsistentWith_iff.mp h1
    exact isSubsquareConsistent_iff.mpr (Or.inl (isSubsquareConsistentWith_iff.mpr ⟨hQ, hP⟩))
  · obtain ⟨hP, hQ⟩ := isSubsquareConsistentWith_iff.mp h2
    exact isSubsquareConsistent_iff.mpr (Or.inr (isSubsquareConsistentWith_iff.mpr ⟨hQ, hP⟩))

/-- Every satisfiable unordered Myrvold pair type (`(S,X), (U,U), (U,W), (U,X), (V,X), (W,W),
(W,X), (X,X)`) admits an explicit normal-form, subsquare-consistent coloured TRP `(P, Q)` together
with an orthogonal `10 × 10` Latin square mate `Z` (`Z.Orthogonal Q.sq`). -/
theorem exists_normalForm_witness_of_satisfiablePairType {p : MyrvoldPairType}
    (hp : IsSatisfiablePairType p) :
    ∃ (P Q : ColouredSquare) (Z : LatinSquare (Fin 10)),
      IsColouredTRP P Q ∧
        HasMyrvoldPairType P Q p ∧
        IsInNormalForm P Q ∧
        IsSubsquareConsistent P.sq Q.sq ∧
        Z.Orthogonal Q.sq := by
  rcases isSatisfiablePairType_iff.mp hp with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨hTRP, _, _, hp', hnf, hsub, horth⟩ := isValidWitness_appendixSX
    exact ⟨appendixSXFirst, appendixSXSecond, appendixSXMateZ, hTRP, hp', hnf, hsub, horth⟩
  · obtain ⟨hTRP, _, _, hp', hnf, hsub, horth⟩ := isValidWitness_appendixUU
    exact ⟨appendixUUFirst, appendixUUSecond, appendixUUMateZ, hTRP, hp', hnf, hsub, horth⟩
  · obtain ⟨hTRP, _, _, hp', hnf, hsub, horth⟩ := isValidWitness_appendixUW
    exact ⟨appendixUWFirst, appendixUWSecond, appendixUWMateZ, hTRP, hp', hnf, hsub, horth⟩
  · obtain ⟨hTRP, _, _, hp', hnf, hsub, horth⟩ := isValidWitness_appendixUX
    exact ⟨appendixUXFirst, appendixUXSecond, appendixUXMateZ, hTRP, hp', hnf, hsub, horth⟩
  · obtain ⟨hTRP, _, _, hp', hnf, hsub, horth⟩ := isValidWitness_appendixVX
    exact ⟨appendixVXFirst, appendixVXSecond, appendixVXMateZ, hTRP, hp', hnf, hsub, horth⟩
  · obtain ⟨hTRP, _, _, hp', hnf, hsub, horth⟩ := isValidWitness_appendixWW
    exact ⟨appendixWWFirst, appendixWWSecond, appendixWWMateZ, hTRP, hp', hnf, hsub, horth⟩
  · obtain ⟨hTRP, _, _, hp', hnf, hsub, horth⟩ := isValidWitness_appendixWX
    exact ⟨appendixWXFirst, appendixWXSecond, appendixWXMateZ, hTRP, hp', hnf, hsub, horth⟩
  · obtain ⟨hTRP, _, _, hp', hnf, hsub, horth⟩ := isValidWitness_appendixXX
    exact ⟨appendixXXFirst, appendixXXSecond, appendixXXMateZ, hTRP, hp', hnf, hsub, horth⟩

/-- For every ordered pair `(mt₁, mt₂)` whose unordered pair `s(mt₁, mt₂)` satisfies
`IsSatisfiablePairType`, there exists a normal-form, subsquare-consistent coloured TRP `(P, Q)`
with `P` of type `mt₁` and `Q` of type `mt₂`. -/
theorem exists_ordered_normalForm_of_satisfiablePairType {mt₁ mt₂ : MyrvoldType}
    (hp : IsSatisfiablePairType s(mt₁, mt₂)) :
    ∃ P Q : ColouredSquare,
      IsColouredTRP P Q ∧
        P.HasMyrvoldType mt₁ ∧
        Q.HasMyrvoldType mt₂ ∧
        IsInNormalForm P Q ∧
        IsSubsquareConsistent P.sq Q.sq := by
  obtain ⟨P, Q, -, hTRP, hpPQ, hnf, hsub, -⟩ :=
    exists_normalForm_witness_of_satisfiablePairType hp
  obtain ⟨a, b, heq, hPa, hQb⟩ := hasMyrvoldPairType_iff.mp hpPQ
  rcases Sym2.eq_iff.mp heq.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨P, Q, hTRP, hPa, hQb, hnf, hsub⟩
  · obtain ⟨P', Q', -, hTRP', hnf', hsub', hmtP', hmtQ'⟩ :=
      exists_colouredTRPEquiv_normalForm_subsquareConsistent hTRP.symm
        (isSubsquareConsistent_symm hsub)
    exact ⟨P', Q', hTRP', (hmtP' _).mpr hQb, (hmtQ' _).mpr hPa, hnf', hsub'⟩

/-- Complete ordered `49`-case Myrvold and SAT classification: for any ordered pair `(mt₁, mt₂)` of
Myrvold types, the following four statements are equivalent:
1. `IsSatisfiablePairType s(mt₁, mt₂)` holds,
2. the propositional SAT specification `MyrvoldSATSpec mt₁ mt₂` is satisfiable,
3. there exists a normal-form, subsquare-consistent coloured TRP `(P, Q)` of types `(mt₁, mt₂)`,
4. there exists an arbitrary coloured TRP `(P, Q)` of types `(mt₁, mt₂)`. -/
theorem myrvold_ordered_sat_classification (mt₁ mt₂ : MyrvoldType) :
    (IsSatisfiablePairType s(mt₁, mt₂) ↔
        ∃ σ : MyrvoldSATVar → Bool, MyrvoldSATSpec mt₁ mt₂ σ) ∧
      ((∃ σ : MyrvoldSATVar → Bool, MyrvoldSATSpec mt₁ mt₂ σ) ↔
        ∃ P Q : ColouredSquare,
          IsColouredTRP P Q ∧ P.HasMyrvoldType mt₁ ∧ Q.HasMyrvoldType mt₂ ∧
            IsInNormalForm P Q ∧ IsSubsquareConsistent P.sq Q.sq) ∧
      ((∃ P Q : ColouredSquare,
          IsColouredTRP P Q ∧ P.HasMyrvoldType mt₁ ∧ Q.HasMyrvoldType mt₂ ∧
            IsInNormalForm P Q ∧ IsSubsquareConsistent P.sq Q.sq) ↔
        ∃ P Q : ColouredSquare,
          IsColouredTRP P Q ∧ P.HasMyrvoldType mt₁ ∧ Q.HasMyrvoldType mt₂) := by
  have hsat := exists_satisfying_myrvoldSATSpec_iff mt₁ mt₂
  refine ⟨⟨fun hp ↦ hsat.mpr (exists_ordered_normalForm_of_satisfiablePairType hp), ?_⟩,
    hsat, ⟨fun ⟨P, Q, h1, h2, h3, _, _⟩ ↦ ⟨P, Q, h1, h2, h3⟩, ?_⟩⟩
  · intro hσ
    obtain ⟨P, Q, hTRP, hP, hQ, -, -⟩ := hsat.mp hσ
    exact isSatisfiablePairType_of_isColouredTRP hTRP
      (hasMyrvoldPairType_iff.mpr ⟨mt₁, mt₂, rfl, hP, hQ⟩)
  · rintro ⟨P, Q, hTRP, hP, hQ⟩
    exact exists_ordered_normalForm_of_satisfiablePairType
      (isSatisfiablePairType_of_isColouredTRP hTRP
        (hasMyrvoldPairType_iff.mpr ⟨mt₁, mt₂, rfl, hP, hQ⟩))

/-- Pure-CNF Bailleux–Boufkhad totalizer classification for ordered pair `(mt₁, mt₂)`:
`IsSatisfiablePairType s(mt₁, mt₂)` holds iff `(myrvoldTotalizerCNF mt₁ mt₂).Satisfiable`,
iff `MyrvoldSATSpec mt₁ mt₂` is satisfiable, iff there exists a normal-form subsquare-consistent
coloured TRP of types `(mt₁, mt₂)`. -/
theorem myrvold_totalizer_sat_classification (mt₁ mt₂ : MyrvoldType) :
    (IsSatisfiablePairType s(mt₁, mt₂) ↔ (myrvoldTotalizerCNF mt₁ mt₂).Satisfiable) ∧
      ((myrvoldTotalizerCNF mt₁ mt₂).Satisfiable ↔
        ∃ σ : MyrvoldSATVar → Bool, MyrvoldSATSpec mt₁ mt₂ σ) ∧
      ((myrvoldTotalizerCNF mt₁ mt₂).Satisfiable ↔
        ∃ P Q : ColouredSquare,
          IsColouredTRP P Q ∧ P.HasMyrvoldType mt₁ ∧ Q.HasMyrvoldType mt₂ ∧
            IsInNormalForm P Q ∧ IsSubsquareConsistent P.sq Q.sq) := by
  have heq := satisfiable_myrvoldTotalizerCNF_iff_exists_myrvoldSATSpec mt₁ mt₂
  have hord := myrvold_ordered_sat_classification mt₁ mt₂
  exact ⟨hord.1.trans heq.symm, heq, heq.trans hord.2.1⟩

/-- Complete unordered `28`-case Myrvold pair-type classification: for every
`p : MyrvoldPairType`, `IsSatisfiablePairType p` holds iff the corresponding SAT instance
`MyrvoldSATSpec mt₁ mt₂` (with `p = s(mt₁, mt₂)`) is satisfiable, iff there exists a normal-form
subsquare-consistent coloured TRP of pair type `p` with an orthogonal `10 × 10` mate `Z`, and iff
there exists any coloured TRP of pair type `p`. -/
theorem myrvold_pairType_classification (p : MyrvoldPairType) :
    (IsSatisfiablePairType p ↔
        ∃ mt₁ mt₂ : MyrvoldType, p = s(mt₁, mt₂) ∧
          ∃ σ : MyrvoldSATVar → Bool, MyrvoldSATSpec mt₁ mt₂ σ) ∧
      (IsSatisfiablePairType p ↔
        ∃ (P Q : ColouredSquare) (Z : LatinSquare (Fin 10)),
          IsColouredTRP P Q ∧ HasMyrvoldPairType P Q p ∧
            IsInNormalForm P Q ∧ IsSubsquareConsistent P.sq Q.sq ∧ Z.Orthogonal Q.sq) ∧
      (IsSatisfiablePairType p ↔
        ∃ P Q : ColouredSquare, IsColouredTRP P Q ∧ HasMyrvoldPairType P Q p) := by
  refine ⟨⟨fun hp ↦ ?_, ?_⟩,
    ⟨exists_normalForm_witness_of_satisfiablePairType, ?_⟩,
    ⟨fun hp ↦ ?_, fun ⟨P, Q, hTRP, hpPQ⟩ ↦ isSatisfiablePairType_of_isColouredTRP hTRP hpPQ⟩⟩
  · refine Sym2.ind (fun mt₁ mt₂ hp' ↦ ⟨mt₁, mt₂, rfl, ?_⟩) p hp
    exact (myrvold_ordered_sat_classification mt₁ mt₂).1.mp hp'
  · rintro ⟨mt₁, mt₂, rfl, hσ⟩
    exact (myrvold_ordered_sat_classification mt₁ mt₂).1.mpr hσ
  · rintro ⟨P, Q, -, hTRP, hpPQ, -, -, -⟩
    exact isSatisfiablePairType_of_isColouredTRP hTRP hpPQ
  · obtain ⟨P, Q, -, hTRP, hpPQ, -, -, -⟩ := exists_normalForm_witness_of_satisfiablePairType hp
    exact ⟨P, Q, hTRP, hpPQ⟩

/-- Subsquare-consistency dichotomy for `(V, X)` and simultaneous consistency for `(X, X)`:
1. Every pair `(P, Q)` of unordered Myrvold pair type `s(.V, .X)` fails
   `IsSubsquareConsistentWith P.sq Q.sq omega1`, any subsquare-consistent pair of type `s(.V, .X)`
   satisfies `IsSubsquareConsistentWith P.sq Q.sq omega2`, and such a normal-form `(V, X)` coloured
   TRP exists;
2. There exists a normal-form `(X, X)` coloured TRP simultaneously subsquare-consistent with both
   `omega1` and `omega2`. -/
theorem myrvold_vx_omega_dichotomy :
    ((∀ P Q : ColouredSquare,
        HasMyrvoldPairType P Q s(.V, .X) → ¬ IsSubsquareConsistentWith P.sq Q.sq omega1) ∧
      (∀ P Q : ColouredSquare,
        HasMyrvoldPairType P Q s(.V, .X) → IsSubsquareConsistent P.sq Q.sq →
          IsSubsquareConsistentWith P.sq Q.sq omega2) ∧
      ∃ P Q : ColouredSquare,
        IsColouredTRP P Q ∧ HasMyrvoldPairType P Q s(.V, .X) ∧
          IsInNormalForm P Q ∧ IsSubsquareConsistentWith P.sq Q.sq omega2) ∧
    ∃ P Q : ColouredSquare,
      IsColouredTRP P Q ∧ HasMyrvoldPairType P Q s(.X, .X) ∧
        IsInNormalForm P Q ∧
        IsSubsquareConsistentWith P.sq Q.sq omega1 ∧
        IsSubsquareConsistentWith P.sq Q.sq omega2 := by
  refine ⟨⟨fun P Q hp ↦ not_isSubsquareConsistentWith_omega1_of_hasMyrvoldPairType_VX hp,
    fun P Q hp hsub ↦ isSubsquareConsistentWith_omega2_of_hasMyrvoldPairType_VX hp hsub, ?_⟩, ?_⟩
  · obtain ⟨hTRP, _, _, hp, hnf, hsub, -⟩ := isValidWitness_appendixVX
    exact ⟨appendixVXFirst, appendixVXSecond, hTRP, hp, hnf,
      isSubsquareConsistentWith_omega2_of_hasMyrvoldPairType_VX hp hsub⟩
  · obtain ⟨hTRP, _, _, hp, hnf, -, -⟩ := isValidWitness_appendixXX
    obtain ⟨h1, h2⟩ := isSubsquareConsistent_both_appendixXX
    exact ⟨appendixXXFirst, appendixXXSecond, hTRP, hp, hnf, h1, h2⟩

/-- For any `p : MyrvoldPairType` outside `IsSatisfiablePairType`, no mutual-TRP triple `(P, Q, L)`
of `10 × 10` Latin squares with `HasOrder4Subsquare L` can induce pair type `p` on
`(inducedColouredSquare P L, inducedColouredSquare Q L)`. -/
theorem not_exists_mutualTRP_triple_of_not_satisfiablePairType {p : MyrvoldPairType}
    (hp : ¬ IsSatisfiablePairType p) :
    ¬ ∃ P Q L : LatinSquare (Fin 10),
        HasOrder4Subsquare L ∧
          P.toColLatinSquare.IsTRP Q.toColLatinSquare ∧
          P.toColLatinSquare.IsTRP L.toColLatinSquare ∧
          Q.toColLatinSquare.IsTRP L.toColLatinSquare ∧
          HasMyrvoldPairType (inducedColouredSquare P L) (inducedColouredSquare Q L) p := by
  rintro ⟨P, Q, L, hL, hPQ, hPL, hQL, hpPQ⟩
  exact hp (isSatisfiablePairType_of_isColouredTRP
    (isColouredTRP_inducedColouredSquare hL hPQ hPL hQL) hpPQ)

/-- For any `p : MyrvoldPairType` outside `IsSatisfiablePairType`, no triple
`M : Fin 3 → LatinSquare (Fin 10)` of mutually orthogonal `10 × 10` Latin squares with
`HasOrder4Subsquare (M 0)` can induce pair type `p` on its rooted TRP mates
`(P 1, P 2)` given by `molsEquivMutualTRP 3 10 ⟨M, hM⟩`. -/
theorem not_exists_orthogonal_triple_of_not_satisfiablePairType {p : MyrvoldPairType}
    (hp : ¬ IsSatisfiablePairType p) :
    ¬ ∃ (M : Fin 3 → LatinSquare (Fin 10)) (hM : LatinSquare.AreMutuallyOrthogonal M),
        HasOrder4Subsquare (M 0) ∧
          let P := (molsEquivMutualTRP 3 10 ⟨M, hM⟩).val
          HasMyrvoldPairType
            (inducedColouredSquare (P 1) (M 0)) (inducedColouredSquare (P 2) (M 0)) p := by
  rintro ⟨M, hM, hL, hpPQ⟩
  obtain ⟨hP0, -, hP_trp, -⟩ := thm1_latinSquare_duality M hM
  set P := (molsEquivMutualTRP 3 10 ⟨M, hM⟩).val
  have h12 : (P 1).toColLatinSquare.IsTRP (P 2).toColLatinSquare := hP_trp (by decide)
  have h10 : (P 1).toColLatinSquare.IsTRP (M 0).toColLatinSquare := by
    rw [← hP0]; exact hP_trp (by decide)
  have h20 : (P 2).toColLatinSquare.IsTRP (M 0).toColLatinSquare := by
    rw [← hP0]; exact hP_trp (by decide)
  exact not_exists_mutualTRP_triple_of_not_satisfiablePairType hp
    ⟨P 1, P 2, M 0, hL, h12, h10, h20, hpPQ⟩

end Papers.arxiv_2503_10504
