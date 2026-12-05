module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Curtis Bright, Amadou Keita, Brett Stevens,
   "Orthogonal Latin Squares of Order Ten with Two Relations: A SAT Investigation",
   arXiv:2509.09633, https://arxiv.org/abs/2509.09633, DOI:
   https://doi.org/10.1142/S1793830925501563. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_09633.SymmetryBreaking
public import Papers.arxiv_2509_09633.PointTypeImpossibility
public import Papers.arxiv_2509_09633.SatEncoding

import Mathlib.Tactic.FinCases

/-!
# Concrete Case 5 Minimal Orthogonal Pair and Joint Non-Vacuity Witnesses

Formalization of an explicit Case 5 minimal pair of orthogonal Latin squares of order `10`
`(witnessA, witnessB)` and joint non-vacuity certificates for `Background`, `SymmetryBreaking`,
`PointTypeImpossibility`, and `SatEncoding` from Bright, Keita, and Stevens, *Orthogonal Latin
Squares of Order Ten with Two Relations: A SAT Investigation* (`arXiv:2509.09633`).

## Main declarations

- `Papers.arxiv_2509_09633.witnessRow`, `Papers.arxiv_2509_09633.witnessAFun`,
  `Papers.arxiv_2509_09633.witnessBFun`, `Papers.arxiv_2509_09633.witnessA`,
  `Papers.arxiv_2509_09633.witnessB`,
  `Papers.arxiv_2509_09633.isLatinSquare_witnessAFun`,
  `Papers.arxiv_2509_09633.isLatinSquare_witnessBFun`,
  `Papers.arxiv_2509_09633.witness_orthogonal`,
  `Papers.arxiv_2509_09633.witness_isCaseMOLS`: explicit order-`10` orthogonal Latin square pair
  verified via finite surjectivity tables and the `rcCode = stCode` criterion in Case 5.
- `Papers.arxiv_2509_09633.witness_isMinimalCasePair`,
  `Papers.arxiv_2509_09633.exists_isMinimalCasePair_case5`: proof that `(witnessA, witnessB)` is
  minimal in its entire `CaseEquiv .case5` orbit, using class-monotonicity of column `0`, blockwise
  `c5`-class bounds, and row-`0` / `(2, 6)` pinning across `ValidCaseAction .case5`.
- `Papers.arxiv_2509_09633.witness_isNet`, `Papers.arxiv_2509_09633.witness_existsNet_four_ten`,
  `Papers.arxiv_2509_09633.witness_nontrivial_and_linearIndependent`,
  `Papers.arxiv_2509_09633.exists_four_net_ten_two_nontrivialRelations`,
  `Papers.arxiv_2509_09633.witness_symmetry_breaking_properties`,
  `Papers.arxiv_2509_09633.witness_joint_nonvacuity`,
  `Papers.arxiv_2509_09633.witness_satisfies_fullEncoding`,
  `Papers.arxiv_2509_09633.fullEncoding_case5_isCNFSatisfiable`,
  `Papers.arxiv_2509_09633.sat_encoding_summary`,
  `Papers.arxiv_2509_09633.paper_classification_summary`: concrete `4`-net(10) with two
  `ZMod 2`-linearly independent binary relations, instantiation of all eight symmetry-breaking
  necessary conditions, SAT encoding satisfiability witness for Case 5, joint non-vacuity of the
  main theorems, and combined classification and SAT summaries.

## Source correspondence

- Section 1 & Section 2 (`nets-arxiv.tex`, lines 66–209): concrete `4`-net(10) model with two
  linearly independent binary relations in Case 5.
- Section 2.1 (`nets-arxiv.tex`, lines 210–385) and Section 3.4 (`nets-arxiv.tex`, lines 541–599):
  orbit minimality of `(witnessA, witnessB)`, realization of all symmetry-breaking constraints, and
  satisfiability of `fullEncoding .case5`.
- Section 5 (`nets-arxiv.tex`, lines 674–800): non-existence of solutions in Cases 2–4 combined
  with explicit Case 5 realization under standard Lean axioms.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_09633

/-! ### Concrete Case 5 orthogonal Latin square pair -/

section ConcreteWitnessPair

/-- Pack ten `Fin 10` entries into a row lookup map `Fin 10 → Fin 10`. -/
def witnessRow (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Fin 10) (j : Fin 10) : Fin 10 :=
  match j.1 with
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4
  | 5 => a5 | 6 => a6 | 7 => a7 | 8 => a8 | _ => a9

/-- Definitional unfolding of `witnessRow`. -/
lemma witnessRow_def (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Fin 10) (j : Fin 10) :
    witnessRow a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 j =
      match j.1 with
      | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4
      | 5 => a5 | 6 => a6 | 7 => a7 | 8 => a8 | _ => a9 := rfl

/-- Underlying `10 × 10` table of the concrete Case 5 minimal Latin square `witnessA`. -/
def witnessAFun (i j : Fin 10) : Fin 10 :=
  match i.1 with
  | 0 => witnessRow 2 6 4 8 5 9 0 1 3 7 j
  | 1 => witnessRow 6 3 8 5 7 4 9 0 2 1 j
  | 2 => witnessRow 4 9 1 7 0 3 6 5 8 2 j
  | 3 => witnessRow 7 5 9 0 2 1 3 6 4 8 j
  | 4 => witnessRow 0 2 6 4 8 7 1 3 5 9 j
  | 5 => witnessRow 3 1 5 6 9 8 2 7 0 4 j
  | 6 => witnessRow 1 8 3 9 4 6 5 2 7 0 j
  | 7 => witnessRow 5 4 0 1 3 2 7 8 9 6 j
  | 8 => witnessRow 8 0 7 2 6 5 4 9 1 3 j
  | _ => witnessRow 9 7 2 3 1 0 8 4 6 5 j

/-- Definitional unfolding of `witnessAFun`. -/
lemma witnessAFun_def (i j : Fin 10) :
    witnessAFun i j = match i.1 with
      | 0 => witnessRow 2 6 4 8 5 9 0 1 3 7 j
      | 1 => witnessRow 6 3 8 5 7 4 9 0 2 1 j
      | 2 => witnessRow 4 9 1 7 0 3 6 5 8 2 j
      | 3 => witnessRow 7 5 9 0 2 1 3 6 4 8 j
      | 4 => witnessRow 0 2 6 4 8 7 1 3 5 9 j
      | 5 => witnessRow 3 1 5 6 9 8 2 7 0 4 j
      | 6 => witnessRow 1 8 3 9 4 6 5 2 7 0 j
      | 7 => witnessRow 5 4 0 1 3 2 7 8 9 6 j
      | 8 => witnessRow 8 0 7 2 6 5 4 9 1 3 j
      | _ => witnessRow 9 7 2 3 1 0 8 4 6 5 j := rfl

/-- Underlying `10 × 10` table of the concrete Case 5 minimal Latin square `witnessB`. -/
def witnessBFun (i j : Fin 10) : Fin 10 :=
  match i.1 with
  | 0 => witnessRow 2 9 8 4 0 3 7 6 5 1 j
  | 1 => witnessRow 6 3 5 8 2 1 0 9 4 7 j
  | 2 => witnessRow 7 5 0 9 8 4 3 1 2 6 j
  | 3 => witnessRow 4 7 6 1 5 8 9 2 0 3 j
  | 4 => witnessRow 5 8 1 3 9 7 2 0 6 4 j
  | 5 => witnessRow 8 4 2 0 7 6 1 5 3 9 j
  | 6 => witnessRow 9 1 7 2 6 5 4 3 8 0 j
  | 7 => witnessRow 3 2 4 5 1 0 6 7 9 8 j
  | 8 => witnessRow 0 6 3 7 4 9 5 8 1 2 j
  | _ => witnessRow 1 0 9 6 3 2 8 4 7 5 j

/-- Definitional unfolding of `witnessBFun`. -/
lemma witnessBFun_def (i j : Fin 10) :
    witnessBFun i j = match i.1 with
      | 0 => witnessRow 2 9 8 4 0 3 7 6 5 1 j
      | 1 => witnessRow 6 3 5 8 2 1 0 9 4 7 j
      | 2 => witnessRow 7 5 0 9 8 4 3 1 2 6 j
      | 3 => witnessRow 4 7 6 1 5 8 9 2 0 3 j
      | 4 => witnessRow 5 8 1 3 9 7 2 0 6 4 j
      | 5 => witnessRow 8 4 2 0 7 6 1 5 3 9 j
      | 6 => witnessRow 9 1 7 2 6 5 4 3 8 0 j
      | 7 => witnessRow 3 2 4 5 1 0 6 7 9 8 j
      | 8 => witnessRow 0 6 3 7 4 9 5 8 1 2 j
      | _ => witnessRow 1 0 9 6 3 2 8 4 7 5 j := rfl

private def witnessARowInv (i s : Fin 10) : Fin 10 :=
  match i.1 with
  | 0 => witnessRow 6 7 0 8 2 4 1 9 3 5 s
  | 1 => witnessRow 7 9 8 1 5 3 0 4 2 6 s
  | 2 => witnessRow 4 2 9 5 0 7 6 3 8 1 s
  | 3 => witnessRow 3 5 4 6 8 1 7 0 9 2 s
  | 4 => witnessRow 0 6 1 7 3 8 2 5 4 9 s
  | 5 => witnessRow 8 1 6 0 9 2 3 7 5 4 s
  | 6 => witnessRow 9 0 7 2 4 6 5 8 1 3 s
  | 7 => witnessRow 2 3 5 4 1 0 9 6 7 8 s
  | 8 => witnessRow 1 8 3 9 6 5 4 2 0 7 s
  | _ => witnessRow 5 4 2 3 7 9 8 1 6 0 s

private def witnessAColInv (j s : Fin 10) : Fin 10 :=
  match j.1 with
  | 0 => witnessRow 4 6 0 5 2 7 1 3 8 9 s
  | 1 => witnessRow 8 5 4 1 7 3 0 9 6 2 s
  | 2 => witnessRow 7 2 9 6 0 5 4 8 1 3 s
  | 3 => witnessRow 3 7 8 9 4 1 5 2 0 6 s
  | 4 => witnessRow 2 9 3 7 6 0 8 1 4 5 s
  | 5 => witnessRow 9 3 7 2 1 8 6 4 5 0 s
  | 6 => witnessRow 0 4 5 3 8 6 2 7 9 1 s
  | 7 => witnessRow 1 0 6 4 9 2 3 5 7 8 s
  | 8 => witnessRow 5 8 1 0 3 4 9 6 2 7 s
  | _ => witnessRow 6 1 2 8 5 9 7 0 3 4 s

private def witnessBRowInv (i t : Fin 10) : Fin 10 :=
  match i.1 with
  | 0 => witnessRow 4 9 0 5 3 8 7 6 2 1 t
  | 1 => witnessRow 6 5 4 1 8 2 0 9 3 7 t
  | 2 => witnessRow 2 7 8 6 5 1 9 0 4 3 t
  | 3 => witnessRow 8 3 7 9 0 4 2 1 5 6 t
  | 4 => witnessRow 7 2 6 3 9 0 8 5 1 4 t
  | 5 => witnessRow 3 6 2 8 1 7 5 4 0 9 t
  | 6 => witnessRow 9 1 3 7 6 5 4 2 8 0 t
  | 7 => witnessRow 5 4 1 0 2 3 6 7 9 8 t
  | 8 => witnessRow 0 8 9 2 4 6 1 3 7 5 t
  | _ => witnessRow 1 0 5 4 7 9 3 8 6 2 t

private def witnessBColInv (j t : Fin 10) : Fin 10 :=
  match j.1 with
  | 0 => witnessRow 8 9 0 7 3 4 1 2 5 6 t
  | 1 => witnessRow 9 6 7 1 5 2 8 3 4 0 t
  | 2 => witnessRow 2 4 5 8 7 1 3 6 0 9 t
  | 3 => witnessRow 5 3 6 4 0 7 9 8 1 2 t
  | 4 => witnessRow 0 7 1 9 8 3 6 5 2 4 t
  | 5 => witnessRow 7 1 9 0 2 6 5 4 3 8 t
  | 6 => witnessRow 1 5 4 2 6 8 7 0 9 3 t
  | 7 => witnessRow 4 2 3 6 9 5 0 7 8 1 t
  | 8 => witnessRow 3 8 2 5 1 0 4 9 6 7 t
  | _ => witnessRow 6 0 8 3 4 9 2 1 7 5 t

private def witnessPairInvFst (s t : Fin 10) : Fin 10 :=
  match s.1 with
  | 0 => witnessRow 6 3 9 5 7 4 8 0 2 1 t
  | 1 => witnessRow 2 8 4 9 5 7 0 1 3 6 t
  | 2 => witnessRow 7 5 0 6 1 3 2 8 4 9 t
  | 3 => witnessRow 4 7 8 1 2 0 9 6 5 3 t
  | 4 => witnessRow 3 1 7 4 9 8 6 2 0 5 t
  | 5 => witnessRow 0 2 5 7 6 9 4 3 1 8 t
  | 6 => witnessRow 5 4 3 2 8 6 1 9 7 0 t
  | 7 => witnessRow 9 0 1 8 3 5 7 4 6 2 t
  | 8 => witnessRow 8 6 2 3 0 1 5 7 9 4 t
  | _ => witnessRow 1 9 6 0 4 2 3 5 8 7 t

private def witnessPairInvSnd (s t : Fin 10) : Fin 10 :=
  match s.1 with
  | 0 => witnessRow 9 3 5 8 2 0 1 6 4 7 t
  | 1 => witnessRow 2 8 6 4 1 3 7 9 5 0 t
  | 2 => witnessRow 5 6 0 7 8 4 9 3 1 2 t
  | 3 => witnessRow 7 4 9 1 5 8 3 2 0 6 t
  | 4 => witnessRow 8 5 1 3 7 6 4 0 2 9 t
  | 5 => witnessRow 4 7 2 0 6 9 8 1 3 5 t
  | 6 => witnessRow 3 2 7 6 4 5 0 8 9 1 t
  | 7 => witnessRow 1 9 4 2 0 7 6 5 8 3 t
  | 8 => witnessRow 0 1 8 9 3 2 5 7 6 4 t
  | _ => witnessRow 6 0 3 5 9 1 2 4 7 8 t

private def witnessPairInv (p : Fin 10 × Fin 10) : Fin 10 × Fin 10 :=
  (witnessPairInvFst p.1 p.2, witnessPairInvSnd p.1 p.2)

private lemma witnessAFun_rowInv : ∀ i s : Fin 10, witnessAFun i (witnessARowInv i s) = s := by
  decide

private lemma witnessAFun_colInv : ∀ j s : Fin 10, witnessAFun (witnessAColInv j s) j = s := by
  decide

private lemma witnessBFun_rowInv : ∀ i t : Fin 10, witnessBFun i (witnessBRowInv i t) = t := by
  decide

private lemma witnessBFun_colInv : ∀ j t : Fin 10, witnessBFun (witnessBColInv j t) j = t := by
  decide

private lemma witness_pairInv_spec :
    ∀ p : Fin 10 × Fin 10,
      (witnessAFun (witnessPairInv p).1 (witnessPairInv p).2,
        witnessBFun (witnessPairInv p).1 (witnessPairInv p).2) = p := by
  decide

/-- The `10 × 10` table `witnessAFun` is a Latin square on `Fin 10`. -/
theorem isLatinSquare_witnessAFun : IsLatinSquare witnessAFun :=
  LatinSquare.isLatinSquare_iff_surjective.mpr
    ⟨fun i s ↦ ⟨witnessARowInv i s, witnessAFun_rowInv i s⟩,
     fun j s ↦ ⟨witnessAColInv j s, witnessAFun_colInv j s⟩⟩

/-- The `10 × 10` table `witnessBFun` is a Latin square on `Fin 10`. -/
theorem isLatinSquare_witnessBFun : IsLatinSquare witnessBFun :=
  LatinSquare.isLatinSquare_iff_surjective.mpr
    ⟨fun i t ↦ ⟨witnessBRowInv i t, witnessBFun_rowInv i t⟩,
     fun j t ↦ ⟨witnessBColInv j t, witnessBFun_colInv j t⟩⟩

/-- Bundled Case 5 minimal first Latin square of order `10`. -/
def witnessA : LatinSquare (Fin 10) where
  toFun := witnessAFun
  row_bijective := isLatinSquare_witnessAFun.1
  col_bijective := isLatinSquare_witnessAFun.2

/-- Definitional unfolding of `witnessA`. -/
lemma witnessA_def :
    witnessA = ⟨witnessAFun, isLatinSquare_witnessAFun.1, isLatinSquare_witnessAFun.2⟩ := rfl

/-- Evaluating `witnessA` at `(i, j)` returns `witnessAFun i j`. -/
@[simp, grind =] lemma witnessA_apply (i j : Fin 10) : witnessA i j = witnessAFun i j := rfl

/-- Bundled Case 5 minimal second Latin square of order `10`. -/
def witnessB : LatinSquare (Fin 10) where
  toFun := witnessBFun
  row_bijective := isLatinSquare_witnessBFun.1
  col_bijective := isLatinSquare_witnessBFun.2

/-- Definitional unfolding of `witnessB`. -/
lemma witnessB_def :
    witnessB = ⟨witnessBFun, isLatinSquare_witnessBFun.1, isLatinSquare_witnessBFun.2⟩ := rfl

/-- Evaluating `witnessB` at `(i, j)` returns `witnessBFun i j`. -/
@[simp, grind =] lemma witnessB_apply (i j : Fin 10) : witnessB i j = witnessBFun i j := rfl

/-- The concrete pair `(witnessA, witnessB)` is orthogonal. -/
theorem witness_orthogonal : witnessA.Orthogonal witnessB :=
  LatinSquare.orthogonal_iff_surjective.mpr fun p ↦
    ⟨witnessPairInv p, witness_pairInv_spec p⟩

/-- The concrete orthogonal pair `(witnessA, witnessB)` satisfies `IsCaseMOLS .case5`. -/
theorem witness_isCaseMOLS : IsCaseMOLS .case5 witnessA witnessB :=
  (isCaseMOLS_iff_rc_eq_st .case5 witness_orthogonal).mpr (by
    intro i j
    rw [witnessA_apply, witnessB_apply]
    exact (by decide :
      ∀ i j : Fin 10, rcCode .case5 i j = stCode .case5 (witnessAFun i j) (witnessBFun i j)) i j)

end ConcreteWitnessPair

/-! ### Orbit minimality of `(witnessA, witnessB)` in Case 5 -/

section OrbitMinimality

private def c5 (x : Fin 10) : Fin 4 := TwoRelCase.case5.codeOf 0 x

private lemma c5_monotone : ∀ a b : Fin 10, a ≤ b → c5 a ≤ c5 b := by decide

private lemma c5_lt_of_prefix_lt {f g : Fin 10 → Fin 10}
    (hf : Function.Injective f) (hg : Function.Bijective g)
    (hmono : ∀ i j : Fin 10, i < j → c5 (g i) = c5 (g j) → g i < g j)
    {i : Fin 10} (hpre : ∀ r : Fin 10, r < i → f r = g r) (hlt : f i < g i) :
    c5 (f i) < c5 (g i) := by
  refine lt_of_le_of_ne (c5_monotone _ _ (le_of_lt hlt)) fun heq ↦ ?_
  obtain ⟨r, hr⟩ := hg.2 (f i)
  rcases lt_trichotomy r i with hri | rfl | hir
  · exact hf.ne (ne_of_lt hri) ((hpre r hri).trans hr)
  · rw [hr] at hlt; exact lt_irrefl _ hlt
  · have hgi : g i < g r := hmono i r hir (hr.symm ▸ heq.symm)
    rw [hr] at hgi
    exact lt_asymm hlt hgi

private lemma witnessA_col0_mono :
    ∀ i j : Fin 10, i < j → c5 (witnessAFun i 0) = c5 (witnessAFun j 0) →
      witnessAFun i 0 < witnessAFun j 0 := by
  decide

private lemma witnessB_col0_mono :
    ∀ i j : Fin 10, i < j → c5 (witnessBFun i 0) = c5 (witnessBFun j 0) →
      witnessBFun i 0 < witnessBFun j 0 := by
  decide

private def pairSym4LT (a b : Fin 4 × Fin 4) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

private instance instDecidableRelPairSym4LT : DecidableRel pairSym4LT := fun a b ↦
  inferInstanceAs (Decidable (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)))

private def col0Entry1 (tr sw : Bool) (k0 i : Fin 10) : Fin 10 :=
  let M1 := if sw then witnessBFun else witnessAFun
  if tr then M1 k0 i else M1 i k0

private def col0Entry2 (tr sw : Bool) (k0 i : Fin 10) : Fin 10 :=
  let M2 := if sw then witnessAFun else witnessBFun
  if tr then M2 k0 i else M2 i k0

private def lift2 (x : Fin 2) : Fin 10 := ⟨x.1, by omega⟩

private def c5Col0 (tr sw : Bool) (k0 i : Fin 10) : Fin 4 × Fin 4 :=
  (c5 (col0Entry1 tr sw k0 i), c5 (col0Entry2 tr sw k0 i))

private lemma c5Col0_block0_not_lt :
    ∀ tr sw : Bool, ∀ k0 p : Fin 2,
      ¬ pairSym4LT (c5Col0 tr sw (lift2 k0) (lift2 p)) (c5Col0 false false 0 0) := by
  decide

private lemma c5Col0_block0_snd_not_lt :
    ∀ tr sw : Bool, ∀ k0 p0 p1 : Fin 2, p0 ≠ p1 →
      c5Col0 tr sw (lift2 k0) (lift2 p0) = c5Col0 false false 0 0 →
      ¬ pairSym4LT (c5Col0 tr sw (lift2 k0) (lift2 p1)) (c5Col0 false false 0 1) := by
  decide

private lemma c5Col0_block1_not_lt :
    ∀ tr sw : Bool, ∀ k0 : Fin 2, ∀ p : Fin 2,
      ¬ pairSym4LT (c5Col0 tr sw (lift2 k0) ⟨2 + p.1, by omega⟩)
        (c5Col0 false false 0 2) := by
  decide

private lemma c5Col0_block1_snd_not_lt :
    ∀ tr sw : Bool, ∀ k0 p0 p1 : Fin 2, p0 ≠ p1 →
      c5Col0 tr sw (lift2 k0) ⟨2 + p0.1, by omega⟩ = c5Col0 false false 0 2 →
      ¬ pairSym4LT (c5Col0 tr sw (lift2 k0) ⟨2 + p1.1, by omega⟩)
        (c5Col0 false false 0 3) := by
  decide

private lemma c5Col0_block2_not_lt :
    ∀ tr sw : Bool, ∀ k0 p : Fin 2,
      ¬ pairSym4LT (c5Col0 tr sw (lift2 k0) ⟨4 + p.1, by omega⟩)
        (c5Col0 false false 0 4) := by
  decide

private lemma c5Col0_block2_snd_not_lt :
    ∀ tr sw : Bool, ∀ k0 p0 p1 : Fin 2, p0 ≠ p1 →
      c5Col0 tr sw (lift2 k0) ⟨4 + p0.1, by omega⟩ = c5Col0 false false 0 4 →
      ¬ pairSym4LT (c5Col0 tr sw (lift2 k0) ⟨4 + p1.1, by omega⟩)
        (c5Col0 false false 0 5) := by
  decide

private lemma c5Col0_block3_vals :
    ∀ tr : Bool, ∀ k0 : Fin 2, ∀ p : Fin 4,
      c5Col0 tr tr (lift2 k0) ⟨6 + p.1, by omega⟩ = (0, 3) ∨
      c5Col0 tr tr (lift2 k0) ⟨6 + p.1, by omega⟩ = (2, 1) ∨
      c5Col0 tr tr (lift2 k0) ⟨6 + p.1, by omega⟩ = (3, 0) := by
  decide

private lemma c5Col0_block3_uniq03 :
    ∀ tr : Bool, ∀ k0 : Fin 2, ∀ p q : Fin 4, p ≠ q →
      c5Col0 tr tr (lift2 k0) ⟨6 + p.1, by omega⟩ = (0, 3) →
      c5Col0 tr tr (lift2 k0) ⟨6 + q.1, by omega⟩ ≠ (0, 3) := by
  decide

private lemma c5Col0_block3_uniq21 :
    ∀ tr : Bool, ∀ k0 : Fin 2, ∀ p q : Fin 4, p ≠ q →
      c5Col0 tr tr (lift2 k0) ⟨6 + p.1, by omega⟩ = (2, 1) →
      c5Col0 tr tr (lift2 k0) ⟨6 + q.1, by omega⟩ ≠ (2, 1) := by
  decide

private lemma c5Col0_target6789 :
    c5Col0 false false 0 6 = (0, 3) ∧ c5Col0 false false 0 7 = (2, 1) ∧
    c5Col0 false false 0 8 = (3, 0) ∧ c5Col0 false false 0 9 = (3, 0) := by
  decide

private lemma c5_eq_zero_lt {x : Fin 10} (h : c5 x = 0) : x.1 < 2 :=
  (by decide : ∀ y : Fin 10, c5 y = 0 → y.1 < 2) x h

private lemma c5_eq_one_bounds {x : Fin 10} (h : c5 x = 1) : 2 ≤ x.1 ∧ x.1 < 4 :=
  (by decide : ∀ y : Fin 10, c5 y = 1 → 2 ≤ y.1 ∧ y.1 < 4) x h

private lemma c5_eq_two_bounds {x : Fin 10} (h : c5 x = 2) : 4 ≤ x.1 ∧ x.1 < 6 :=
  (by decide : ∀ y : Fin 10, c5 y = 2 → 4 ≤ y.1 ∧ y.1 < 6) x h

private lemma c5_eq_three_ge {x : Fin 10} (h : c5 x = 3) : 6 ≤ x.1 :=
  (by decide : ∀ y : Fin 10, c5 y = 3 → 6 ≤ y.1) x h

private lemma col0_match_pins_swp :
    ∀ tr sw : Bool, ∀ k0 : Fin 2, ∀ p : Fin 2,
      c5Col0 tr sw (lift2 k0) ⟨4 + p.1, by omega⟩ = c5Col0 false false 0 4 → sw = tr := by
  decide

private lemma hsw_of_pre4 {tr sw : Bool} {k0' : Fin 2} {π : Equiv.Perm (Fin 10)}
    (hπ : PreservesClass c5 π)
    (h4 : c5Col0 tr sw (lift2 k0') (π 4) = c5Col0 false false 0 4) : sw = tr := by
  have h4b := c5_eq_two_bounds ((hπ 4).trans (by decide))
  let p4 : Fin 2 := ⟨(π 4).1 - 4, by omega⟩
  have hp4 : (⟨4 + p4.1, by omega⟩ : Fin 10) = π 4 := Fin.ext (by dsimp [p4]; omega)
  rw [← hp4] at h4
  exact col0_match_pins_swp tr sw k0' p4 h4

private lemma not_col0_c5_lt (tr sw : Bool) {k0 : Fin 10} (hk0 : k0.1 < 2)
    {π : Equiv.Perm (Fin 10)} (hπ : PreservesClass c5 π) (i₀ : Fin 10)
    (hpre : ∀ r : Fin 10, r < i₀ → c5Col0 tr sw k0 (π r) = c5Col0 false false 0 r) :
    ¬ pairSym4LT (c5Col0 tr sw k0 (π i₀)) (c5Col0 false false 0 i₀) := by
  let k0' : Fin 2 := ⟨k0.1, hk0⟩
  have hk0_eq : lift2 k0' = k0 := Fin.ext rfl
  rw [← hk0_eq]
  fin_cases i₀ <;> dsimp only
  · have h0 := c5_eq_zero_lt ((hπ 0).trans (by decide))
    let p0 : Fin 2 := ⟨(π 0).1, h0⟩
    have hp0 : lift2 p0 = π 0 := Fin.ext rfl
    change ¬ pairSym4LT (c5Col0 tr sw (lift2 k0') (π 0)) (c5Col0 false false 0 0)
    rw [← hp0]; exact c5Col0_block0_not_lt tr sw k0' p0
  · have h0 := c5_eq_zero_lt ((hπ 0).trans (by decide))
    have h1 := c5_eq_zero_lt ((hπ 1).trans (by decide))
    let p0 : Fin 2 := ⟨(π 0).1, h0⟩
    let p1 : Fin 2 := ⟨(π 1).1, h1⟩
    have hp0 : lift2 p0 = π 0 := Fin.ext rfl
    have hp1 : lift2 p1 = π 1 := Fin.ext rfl
    have hne : p0 ≠ p1 := fun h ↦ π.injective.ne (by decide : (0 : Fin 10) ≠ 1)
      (Fin.ext (by have := congrArg Fin.val hp0; have := congrArg Fin.val hp1
                   have := congrArg Fin.val h; dsimp at *; omega))
    have heq0 : c5Col0 tr sw (lift2 k0') (lift2 p0) = c5Col0 false false 0 0 := by
      rw [hp0, hk0_eq]; exact hpre 0 (by decide)
    change ¬ pairSym4LT (c5Col0 tr sw (lift2 k0') (π 1)) (c5Col0 false false 0 1)
    rw [← hp1]; exact c5Col0_block0_snd_not_lt tr sw k0' p0 p1 hne heq0
  · have h2 := c5_eq_one_bounds ((hπ 2).trans (by decide))
    let p2 : Fin 2 := ⟨(π 2).1 - 2, by omega⟩
    have hp2 : (⟨2 + p2.1, by omega⟩ : Fin 10) = π 2 := Fin.ext (by dsimp [p2]; omega)
    change ¬ pairSym4LT (c5Col0 tr sw (lift2 k0') (π 2)) (c5Col0 false false 0 2)
    rw [← hp2]; exact c5Col0_block1_not_lt tr sw k0' p2
  · have h2 := c5_eq_one_bounds ((hπ 2).trans (by decide))
    have h3 := c5_eq_one_bounds ((hπ 3).trans (by decide))
    let p2 : Fin 2 := ⟨(π 2).1 - 2, by omega⟩
    let p3 : Fin 2 := ⟨(π 3).1 - 2, by omega⟩
    have hp2 : (⟨2 + p2.1, by omega⟩ : Fin 10) = π 2 := Fin.ext (by dsimp [p2]; omega)
    have hp3 : (⟨2 + p3.1, by omega⟩ : Fin 10) = π 3 := Fin.ext (by dsimp [p3]; omega)
    have hne : p2 ≠ p3 := fun h ↦ π.injective.ne (by decide : (2 : Fin 10) ≠ 3)
      (Fin.ext (by have := congrArg Fin.val hp2; have := congrArg Fin.val hp3
                   have := congrArg Fin.val h; dsimp at *; omega))
    have heq2 : c5Col0 tr sw (lift2 k0') ⟨2 + p2.1, by omega⟩ = c5Col0 false false 0 2 := by
      rw [hp2, hk0_eq]; exact hpre 2 (by decide)
    change ¬ pairSym4LT (c5Col0 tr sw (lift2 k0') (π 3)) (c5Col0 false false 0 3)
    rw [← hp3]; exact c5Col0_block1_snd_not_lt tr sw k0' p2 p3 hne heq2
  · have h4 := c5_eq_two_bounds ((hπ 4).trans (by decide))
    let p4 : Fin 2 := ⟨(π 4).1 - 4, by omega⟩
    have hp4 : (⟨4 + p4.1, by omega⟩ : Fin 10) = π 4 := Fin.ext (by dsimp [p4]; omega)
    change ¬ pairSym4LT (c5Col0 tr sw (lift2 k0') (π 4)) (c5Col0 false false 0 4)
    rw [← hp4]; exact c5Col0_block2_not_lt tr sw k0' p4
  · have h4 := c5_eq_two_bounds ((hπ 4).trans (by decide))
    have h5 := c5_eq_two_bounds ((hπ 5).trans (by decide))
    let p4 : Fin 2 := ⟨(π 4).1 - 4, by omega⟩
    let p5 : Fin 2 := ⟨(π 5).1 - 4, by omega⟩
    have hp4 : (⟨4 + p4.1, by omega⟩ : Fin 10) = π 4 := Fin.ext (by dsimp [p4]; omega)
    have hp5 : (⟨4 + p5.1, by omega⟩ : Fin 10) = π 5 := Fin.ext (by dsimp [p5]; omega)
    have hne : p4 ≠ p5 := fun h ↦ π.injective.ne (by decide : (4 : Fin 10) ≠ 5)
      (Fin.ext (by have := congrArg Fin.val hp4; have := congrArg Fin.val hp5
                   have := congrArg Fin.val h; dsimp at *; omega))
    have heq4 : c5Col0 tr sw (lift2 k0') ⟨4 + p4.1, by omega⟩ = c5Col0 false false 0 4 := by
      rw [hp4, hk0_eq]; exact hpre 4 (by decide)
    change ¬ pairSym4LT (c5Col0 tr sw (lift2 k0') (π 5)) (c5Col0 false false 0 5)
    rw [← hp5]; exact c5Col0_block2_snd_not_lt tr sw k0' p4 p5 hne heq4
  · have hsw := hsw_of_pre4 hπ (hk0_eq ▸ hpre 4 (by decide)); subst sw
    have h6 := c5_eq_three_ge ((hπ 6).trans (by decide))
    let p6 : Fin 4 := ⟨(π 6).1 - 6, by omega⟩
    have hp6 : (⟨6 + p6.1, by omega⟩ : Fin 10) = π 6 := Fin.ext (by dsimp [p6]; omega)
    change ¬ pairSym4LT (c5Col0 tr tr (lift2 k0') (π 6)) (c5Col0 false false 0 6)
    rw [← hp6, c5Col0_target6789.1]
    rcases c5Col0_block3_vals tr k0' p6 with h | h | h <;> rw [h] <;> decide
  · have hsw := hsw_of_pre4 hπ (hk0_eq ▸ hpre 4 (by decide)); subst sw
    have h6 := c5_eq_three_ge ((hπ 6).trans (by decide))
    have h7 := c5_eq_three_ge ((hπ 7).trans (by decide))
    let p6 : Fin 4 := ⟨(π 6).1 - 6, by omega⟩
    let p7 : Fin 4 := ⟨(π 7).1 - 6, by omega⟩
    have hp6 : (⟨6 + p6.1, by omega⟩ : Fin 10) = π 6 := Fin.ext (by dsimp [p6]; omega)
    have hp7 : (⟨6 + p7.1, by omega⟩ : Fin 10) = π 7 := Fin.ext (by dsimp [p7]; omega)
    have hne : p6 ≠ p7 := fun h ↦ π.injective.ne (by decide : (6 : Fin 10) ≠ 7)
      (Fin.ext (by have := congrArg Fin.val hp6; have := congrArg Fin.val hp7
                   have := congrArg Fin.val h; dsimp at *; omega))
    have h6eq : c5Col0 tr tr (lift2 k0') ⟨6 + p6.1, by omega⟩ = (0, 3) := by
      rw [hp6, hk0_eq]; exact (hpre 6 (by decide)).trans c5Col0_target6789.1
    have h7ne := c5Col0_block3_uniq03 tr k0' p6 p7 hne h6eq
    change ¬ pairSym4LT (c5Col0 tr tr (lift2 k0') (π 7)) (c5Col0 false false 0 7)
    rw [← hp7, c5Col0_target6789.2.1]
    rcases c5Col0_block3_vals tr k0' p7 with h | h | h
    · exact absurd h h7ne
    · rw [h]; decide
    · rw [h]; decide
  · have hsw := hsw_of_pre4 hπ (hk0_eq ▸ hpre 4 (by decide)); subst sw
    have h6 := c5_eq_three_ge ((hπ 6).trans (by decide))
    have h7 := c5_eq_three_ge ((hπ 7).trans (by decide))
    have h8 := c5_eq_three_ge ((hπ 8).trans (by decide))
    let p6 : Fin 4 := ⟨(π 6).1 - 6, by omega⟩
    let p7 : Fin 4 := ⟨(π 7).1 - 6, by omega⟩
    let p8 : Fin 4 := ⟨(π 8).1 - 6, by omega⟩
    have hp6 : (⟨6 + p6.1, by omega⟩ : Fin 10) = π 6 := Fin.ext (by dsimp [p6]; omega)
    have hp7 : (⟨6 + p7.1, by omega⟩ : Fin 10) = π 7 := Fin.ext (by dsimp [p7]; omega)
    have hp8 : (⟨6 + p8.1, by omega⟩ : Fin 10) = π 8 := Fin.ext (by dsimp [p8]; omega)
    have hne68 : p6 ≠ p8 := fun h ↦ π.injective.ne (by decide : (6 : Fin 10) ≠ 8)
      (Fin.ext (by have := congrArg Fin.val hp6; have := congrArg Fin.val hp8
                   have := congrArg Fin.val h; dsimp at *; omega))
    have hne78 : p7 ≠ p8 := fun h ↦ π.injective.ne (by decide : (7 : Fin 10) ≠ 8)
      (Fin.ext (by have := congrArg Fin.val hp7; have := congrArg Fin.val hp8
                   have := congrArg Fin.val h; dsimp at *; omega))
    have h6eq : c5Col0 tr tr (lift2 k0') ⟨6 + p6.1, by omega⟩ = (0, 3) := by
      rw [hp6, hk0_eq]; exact (hpre 6 (by decide)).trans c5Col0_target6789.1
    have h7eq : c5Col0 tr tr (lift2 k0') ⟨6 + p7.1, by omega⟩ = (2, 1) := by
      rw [hp7, hk0_eq]; exact (hpre 7 (by decide)).trans c5Col0_target6789.2.1
    have h8ne03 := c5Col0_block3_uniq03 tr k0' p6 p8 hne68 h6eq
    have h8ne21 := c5Col0_block3_uniq21 tr k0' p7 p8 hne78 h7eq
    change ¬ pairSym4LT (c5Col0 tr tr (lift2 k0') (π 8)) (c5Col0 false false 0 8)
    rw [← hp8, c5Col0_target6789.2.2.1]
    rcases c5Col0_block3_vals tr k0' p8 with h | h | h
    · exact absurd h h8ne03
    · exact absurd h h8ne21
    · rw [h]; decide
  · have hsw := hsw_of_pre4 hπ (hk0_eq ▸ hpre 4 (by decide)); subst sw
    have h6 := c5_eq_three_ge ((hπ 6).trans (by decide))
    have h7 := c5_eq_three_ge ((hπ 7).trans (by decide))
    have h9 := c5_eq_three_ge ((hπ 9).trans (by decide))
    let p6 : Fin 4 := ⟨(π 6).1 - 6, by omega⟩
    let p7 : Fin 4 := ⟨(π 7).1 - 6, by omega⟩
    let p9 : Fin 4 := ⟨(π 9).1 - 6, by omega⟩
    have hp6 : (⟨6 + p6.1, by omega⟩ : Fin 10) = π 6 := Fin.ext (by dsimp [p6]; omega)
    have hp7 : (⟨6 + p7.1, by omega⟩ : Fin 10) = π 7 := Fin.ext (by dsimp [p7]; omega)
    have hp9 : (⟨6 + p9.1, by omega⟩ : Fin 10) = π 9 := Fin.ext (by dsimp [p9]; omega)
    have hne69 : p6 ≠ p9 := fun h ↦ π.injective.ne (by decide : (6 : Fin 10) ≠ 9)
      (Fin.ext (by have := congrArg Fin.val hp6; have := congrArg Fin.val hp9
                   have := congrArg Fin.val h; dsimp at *; omega))
    have hne79 : p7 ≠ p9 := fun h ↦ π.injective.ne (by decide : (7 : Fin 10) ≠ 9)
      (Fin.ext (by have := congrArg Fin.val hp7; have := congrArg Fin.val hp9
                   have := congrArg Fin.val h; dsimp at *; omega))
    have h6eq : c5Col0 tr tr (lift2 k0') ⟨6 + p6.1, by omega⟩ = (0, 3) := by
      rw [hp6, hk0_eq]; exact (hpre 6 (by decide)).trans c5Col0_target6789.1
    have h7eq : c5Col0 tr tr (lift2 k0') ⟨6 + p7.1, by omega⟩ = (2, 1) := by
      rw [hp7, hk0_eq]; exact (hpre 7 (by decide)).trans c5Col0_target6789.2.1
    have h9ne03 := c5Col0_block3_uniq03 tr k0' p6 p9 hne69 h6eq
    have h9ne21 := c5Col0_block3_uniq21 tr k0' p7 p9 hne79 h7eq
    change ¬ pairSym4LT (c5Col0 tr tr (lift2 k0') (π 9)) (c5Col0 false false 0 9)
    rw [← hp9, c5Col0_target6789.2.2.2]
    rcases c5Col0_block3_vals tr k0' p9 with h | h | h
    · exact absurd h h9ne03
    · exact absurd h h9ne21
    · rw [h]; decide

private def pinnedPi (tr : Bool) (k0 : Fin 10) (flip89 : Bool) : Fin 10 → Fin 10 :=
  match tr, k0.1, flip89 with
  | false, 0, false => witnessRow 0 1 2 3 4 5 6 7 8 9
  | false, 0, true  => witnessRow 0 1 2 3 4 5 6 7 9 8
  | false, _, false => witnessRow 1 0 3 2 5 4 8 7 6 9
  | false, _, true  => witnessRow 1 0 3 2 5 4 8 7 9 6
  | true,  0, false => witnessRow 0 1 3 2 4 5 9 8 6 7
  | true,  0, true  => witnessRow 0 1 3 2 4 5 9 8 7 6
  | true,  _, false => witnessRow 1 0 2 3 5 4 6 8 7 9
  | true,  _, true  => witnessRow 1 0 2 3 5 4 6 8 9 7

private def pinnedSym1 (tr : Bool) (k0 : Fin 10) (flip89 : Bool) : Fin 10 → Fin 10 :=
  match tr, k0.1, flip89 with
  | false, 0, false => witnessRow 0 1 2 3 4 5 6 7 8 9
  | false, 0, true  => witnessRow 0 1 2 3 4 5 6 7 9 8
  | false, _, false => witnessRow 1 0 3 2 5 4 6 9 8 7
  | false, _, true  => witnessRow 1 0 3 2 5 4 6 8 9 7
  | true,  0, false => witnessRow 0 1 2 3 4 5 9 8 7 6
  | true,  0, true  => witnessRow 0 1 2 3 4 5 8 9 7 6
  | true,  _, false => witnessRow 1 0 3 2 5 4 6 9 7 8
  | true,  _, true  => witnessRow 1 0 3 2 5 4 6 8 7 9

private def pinnedSym2 (tr : Bool) (k0 : Fin 10) (flip89 : Bool) : Fin 10 → Fin 10 :=
  match tr, k0.1, flip89 with
  | false, 0, false => witnessRow 0 1 2 3 4 5 6 7 8 9
  | false, 0, true  => witnessRow 1 0 2 3 4 5 6 7 8 9
  | false, _, false => witnessRow 1 0 3 2 5 4 9 7 8 6
  | false, _, true  => witnessRow 0 1 3 2 5 4 9 7 8 6
  | true,  0, false => witnessRow 0 1 2 3 4 5 6 9 7 8
  | true,  0, true  => witnessRow 1 0 2 3 4 5 6 9 7 8
  | true,  _, false => witnessRow 0 1 3 2 5 4 6 8 7 9
  | true,  _, true  => witnessRow 1 0 3 2 5 4 6 8 7 9

private def pinnedTau (k0 : Fin 10) : Fin 10 → Fin 10 :=
  match k0.1 with
  | 0 => witnessRow 0 1 2 3 4 5 6 7 8 9
  | _ => witnessRow 1 0 3 2 5 4 9 7 8 6

private lemma pinnedPi_lt8_uniq :
    ∀ tr : Bool, ∀ k0 : Fin 2, ∀ i p : Fin 10, i.1 < 8 →
      c5 p = c5 i → c5Col0 tr tr (lift2 k0) p = c5Col0 false false 0 i →
      p = pinnedPi tr (lift2 k0) false i := by
  decide

private lemma pinnedPi_tail_mem :
    ∀ tr : Bool, ∀ k0 : Fin 2, ∀ p : Fin 10,
      c5 p = 3 → p ≠ pinnedPi tr (lift2 k0) false 6 → p ≠ pinnedPi tr (lift2 k0) false 7 →
      p = pinnedPi tr (lift2 k0) false 8 ∨ p = pinnedPi tr (lift2 k0) false 9 := by
  decide

private lemma pinnedPi_true_swap89 :
    ∀ tr : Bool, ∀ k0 : Fin 2, ∀ i : Fin 10,
      (i.1 < 8 → pinnedPi tr (lift2 k0) true i = pinnedPi tr (lift2 k0) false i) ∧
      pinnedPi tr (lift2 k0) true 8 = pinnedPi tr (lift2 k0) false 9 ∧
      pinnedPi tr (lift2 k0) true 9 = pinnedPi tr (lift2 k0) false 8 := by
  decide

private lemma pinnedTau_zero : ∀ k0 : Fin 2, pinnedTau (lift2 k0) 0 = lift2 k0 := by
  decide

private lemma pinnedTau_one :
    ∀ k0 j1 : Fin 2, j1 ≠ k0 → pinnedTau (lift2 k0) 1 = lift2 j1 := by
  decide

private lemma pi_eq_pinnedPi (tr : Bool) {k0 : Fin 10} (hk0 : k0.1 < 2)
    {π : Equiv.Perm (Fin 10)} (hπ : PreservesClass c5 π)
    (hmatch : ∀ i : Fin 10, c5Col0 tr tr k0 (π i) = c5Col0 false false 0 i) :
    ∃ flip89 : Bool, ∀ i : Fin 10, π i = pinnedPi tr k0 flip89 i := by
  let k0' : Fin 2 := ⟨k0.1, hk0⟩
  have hk0_eq : lift2 k0' = k0 := Fin.ext rfl
  rw [← hk0_eq]
  have hlt8 : ∀ i : Fin 10, i.1 < 8 → π i = pinnedPi tr (lift2 k0') false i := fun i hi ↦
    pinnedPi_lt8_uniq tr k0' i (π i) hi (hπ i) (hk0_eq ▸ hmatch i)
  have hmem89 : ∀ i : Fin 10, i = 8 ∨ i = 9 →
      π i = pinnedPi tr (lift2 k0') false 8 ∨ π i = pinnedPi tr (lift2 k0') false 9 := by
    intro i hi
    have hc3 : c5 (π i) = 3 := by
      rw [hπ i]; rcases hi with rfl | rfl <;> decide
    have hne6 : π i ≠ pinnedPi tr (lift2 k0') false 6 := fun h ↦ by
      have hne : i ≠ 6 := by rcases hi with rfl | rfl <;> decide
      exact π.injective.ne hne (h.trans (hlt8 6 (by decide)).symm)
    have hne7 : π i ≠ pinnedPi tr (lift2 k0') false 7 := fun h ↦ by
      have hne : i ≠ 7 := by rcases hi with rfl | rfl <;> decide
      exact π.injective.ne hne (h.trans (hlt8 7 (by decide)).symm)
    exact pinnedPi_tail_mem tr k0' (π i) hc3 hne6 hne7
  by_cases h8 : π 8 = pinnedPi tr (lift2 k0') false 8
  · refine ⟨false, fun i ↦ ?_⟩
    rcases lt_or_ge i.1 8 with hi | hi
    · exact hlt8 i hi
    · have hi89 : i = 8 ∨ i = 9 := by
        rcases Nat.eq_or_lt_of_le hi with h8v | h8v
        · exact Or.inl (Fin.ext h8v.symm)
        · exact Or.inr (Fin.ext (by have := i.isLt; omega))
      rcases hi89 with rfl | rfl
      · exact h8
      · rcases hmem89 9 (Or.inr rfl) with h9 | h9
        · exact absurd (h9.trans h8.symm) (π.injective.ne (by decide))
        · exact h9
  · have h8' : π 8 = pinnedPi tr (lift2 k0') false 9 :=
      (hmem89 8 (Or.inl rfl)).resolve_left h8
    refine ⟨true, fun i ↦ ?_⟩
    rcases lt_or_ge i.1 8 with hi | hi
    · exact (hlt8 i hi).trans ((pinnedPi_true_swap89 tr k0' i).1 hi).symm
    · have hi89 : i = 8 ∨ i = 9 := by
        rcases Nat.eq_or_lt_of_le hi with h8v | h8v
        · exact Or.inl (Fin.ext h8v.symm)
        · exact Or.inr (Fin.ext (by have := i.isLt; omega))
      rcases hi89 with rfl | rfl
      · exact h8'.trans (pinnedPi_true_swap89 tr k0' 8).2.1.symm
      · have h9 : π 9 = pinnedPi tr (lift2 k0') false 8 := by
          rcases hmem89 9 (Or.inr rfl) with h9 | h9
          · exact h9
          · exact absurd (h9.trans h8'.symm) (π.injective.ne (by decide))
        exact h9.trans (pinnedPi_true_swap89 tr k0' 9).2.2.symm

private lemma pinnedSym1_spec :
    ∀ tr : Bool, ∀ k0 : Fin 2, ∀ flip89 : Bool, ∀ i : Fin 10,
      pinnedSym1 tr (lift2 k0) flip89 (col0Entry1 tr tr (lift2 k0)
        (pinnedPi tr (lift2 k0) flip89 i)) = witnessAFun i 0 := by
  decide

private lemma pinnedSym2_spec :
    ∀ tr : Bool, ∀ k0 : Fin 2, ∀ flip89 : Bool, ∀ i : Fin 10,
      pinnedSym2 tr (lift2 k0) flip89 (col0Entry2 tr tr (lift2 k0)
        (pinnedPi tr (lift2 k0) flip89 i)) = witnessBFun i 0 := by
  decide

private lemma col0Entry1_surj :
    ∀ tr : Bool, ∀ k0 : Fin 2, ∀ flip89 : Bool, ∀ x : Fin 10,
      ∃ i : Fin 10, col0Entry1 tr tr (lift2 k0) (pinnedPi tr (lift2 k0) flip89 i) = x := by
  decide

private lemma col0Entry2_surj :
    ∀ tr : Bool, ∀ k0 : Fin 2, ∀ flip89 : Bool, ∀ x : Fin 10,
      ∃ i : Fin 10, col0Entry2 tr tr (lift2 k0) (pinnedPi tr (lift2 k0) flip89 i) = x := by
  decide

private lemma not_lt_at_pos_of_lt {A' B' A B : LatinSquare (Fin 10)}
    (hlt : pairLT (A', B') (A, B)) (p₀ : Fin 10 × Fin 10)
    (hpre : ∀ p : Fin 10 × Fin 10, entryPosEquiv.symm p < entryPosEquiv.symm p₀ →
      (A' p.1 p.2, B' p.1 p.2) = (A p.1 p.2, B p.1 p.2)) :
    A' p₀.1 p₀.2 ≤ A p₀.1 p₀.2 ∧
      (A' p₀.1 p₀.2 = A p₀.1 p₀.2 → B' p₀.1 p₀.2 ≤ B p₀.1 p₀.2) := by
  obtain ⟨k, hkeq, hklt⟩ := hlt
  let k₀ := entryPosEquiv.symm p₀
  rcases lt_trichotomy k k₀ with hk_lt | rfl | hk_gt
  · exfalso
    have heq := hpre (entryPosEquiv k) (by simpa [k₀] using hk_lt)
    rw [heq] at hklt
    exact pairSymLT_irrefl hklt
  · simp only [k₀, Equiv.apply_symm_apply] at hklt
    rcases hklt with h1 | ⟨h1, h2⟩
    · exact ⟨le_of_lt h1, fun he ↦ absurd he (ne_of_lt h1)⟩
    · exact ⟨le_of_eq h1, fun _ ↦ le_of_lt h2⟩
  · have heq := hkeq k₀ hk_gt
    simp only [k₀, Equiv.apply_symm_apply] at heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    exact ⟨le_of_eq h1, fun _ ↦ le_of_eq h2⟩

private lemma row0_prefix_agree_lt {A' B' A B : LatinSquare (Fin 10)}
    (hcol0 : ∀ r : Fin 10, (A' r 0, B' r 0) = (A r 0, B r 0))
    {j : Fin 10} (hj : j ≠ 0)
    (hrow0 : ∀ c : Fin 10, c < j → (A' 0 c, B' 0 c) = (A 0 c, B 0 c)) :
    ∀ p : Fin 10 × Fin 10, entryPosEquiv.symm p < entryPosEquiv.symm (0, j) →
      (A' p.1 p.2, B' p.1 p.2) = (A p.1 p.2, B p.1 p.2) := by
  intro p hp
  rw [entryPosEquiv_symm_row0 hj] at hp
  let m := entryPosEquiv.symm p
  have hm : m.1 < 9 + j.1 := hp
  have hp_eq : p = entryPosEquiv m := (entryPosEquiv.apply_symm_apply p).symm
  rw [hp_eq]
  by_cases hm10 : m.1 < 10
  · let r : Fin 10 := ⟨m.1, hm10⟩
    rw [entryPosEquiv_col0 r]
    exact hcol0 r
  · have hjlt := j.isLt
    let c : Fin 10 := ⟨m.1 - 9, by omega⟩
    have hcne : c ≠ 0 := Fin.ne_of_val_ne (by change m.1 - 9 ≠ 0; omega)
    have hclt : c < j := Fin.mk_lt_mk.mpr (by omega)
    have hm_eq : m = ⟨9 + c.1, by omega⟩ := Fin.ext (by change m.1 = 9 + (m.1 - 9); omega)
    rw [hm_eq, entryPosEquiv_row0 hcne]
    exact hrow0 c hclt

private lemma trans_true_01_gt :
    ∀ k0 : Fin 2, ∀ flip89 : Bool, ∀ r1 : Fin 2, r1 ≠ k0 →
      witnessAFun 0 1 <
        pinnedSym1 true (lift2 k0) flip89
          (witnessBFun (lift2 r1) (pinnedPi true (lift2 k0) flip89 0)) := by
  decide

private lemma trans_false_01_eq :
    ∀ k0 : Fin 2, ∀ flip89 : Bool, ∀ j1 : Fin 2, j1 ≠ k0 →
      pinnedSym1 false (lift2 k0) flip89
        (witnessAFun (pinnedPi false (lift2 k0) flip89 0) (lift2 j1)) = witnessAFun 0 1 ∧
      pinnedSym2 false (lift2 k0) flip89
        (witnessBFun (pinnedPi false (lift2 k0) flip89 0) (lift2 j1)) = witnessBFun 0 1 := by
  decide

private lemma trans_false_02_unique :
    ∀ k0 : Fin 2, ∀ flip89 : Bool, ∀ x : Fin 10,
      c5 x = c5 2 →
      pinnedSym1 false (lift2 k0) flip89
        (witnessAFun (pinnedPi false (lift2 k0) flip89 0) x) ≤ witnessAFun 0 2 →
      x = pinnedTau (lift2 k0) 2 := by
  decide

private lemma trans_false_02_eq :
    ∀ k0 : Fin 2, ∀ flip89 : Bool,
      pinnedSym1 false (lift2 k0) flip89
        (witnessAFun (pinnedPi false (lift2 k0) flip89 0) (pinnedTau (lift2 k0) 2)) =
          witnessAFun 0 2 ∧
      pinnedSym2 false (lift2 k0) flip89
        (witnessBFun (pinnedPi false (lift2 k0) flip89 0) (pinnedTau (lift2 k0) 2)) =
          witnessBFun 0 2 := by
  decide

private lemma trans_false_03_flip89_gt :
    ∀ k0 : Fin 2, ∀ x : Fin 10,
      c5 x = c5 3 → x ≠ pinnedTau (lift2 k0) 2 →
      witnessAFun 0 3 <
        pinnedSym1 false (lift2 k0) true
          (witnessAFun (pinnedPi false (lift2 k0) true 0) x) := by
  decide

private lemma trans_false_step_unique :
    ∀ k0 : Fin 2, ∀ j x : Fin 10, 2 ≤ j.1 →
      c5 x = c5 j → (∀ c : Fin 10, c < j → x ≠ pinnedTau (lift2 k0) c) →
      pinnedSym1 false (lift2 k0) false
        (witnessAFun (pinnedPi false (lift2 k0) false 0) x) ≤ witnessAFun 0 j →
      x = pinnedTau (lift2 k0) j := by
  decide

private lemma trans_false_step_eq :
    ∀ k0 : Fin 2, ∀ j : Fin 10, 2 ≤ j.1 →
      pinnedSym1 false (lift2 k0) false
        (witnessAFun (pinnedPi false (lift2 k0) false 0) (pinnedTau (lift2 k0) j)) =
          witnessAFun 0 j ∧
      pinnedSym2 false (lift2 k0) false
        (witnessBFun (pinnedPi false (lift2 k0) false 0) (pinnedTau (lift2 k0) j)) =
          witnessBFun 0 j := by
  decide

private lemma pinned_k0_zero_id :
    ∀ i : Fin 10,
      pinnedPi false 0 false i = i ∧ pinnedTau 0 i = i ∧
      pinnedSym1 false 0 false i = i ∧ pinnedSym2 false 0 false i = i := by
  decide

private lemma pinned_k0_one_lt33 :
    ∀ m : Fin 100, m.1 < 33 →
      let p := entryPosEquiv m
      (pinnedSym1 false 1 false (witnessAFun (pinnedPi false 1 false p.1) (pinnedTau 1 p.2)),
       pinnedSym2 false 1 false (witnessBFun (pinnedPi false 1 false p.1) (pinnedTau 1 p.2))) =
      (witnessAFun p.1 p.2, witnessBFun p.1 p.2) := by
  decide

private lemma pinned_k0_one_at33 :
    entryPosEquiv.symm (2, 6) = ⟨33, by decide⟩ ∧
    witnessAFun 2 6 <
      pinnedSym1 false 1 false (witnessAFun (pinnedPi false 1 false 2) (pinnedTau 1 6)) := by
  decide

/-- The concrete Case 5 pair `(witnessA, witnessB)` is minimal in its entire `CaseEquiv .case5`
orbit. -/
theorem witness_isMinimalCasePair : IsMinimalCasePair .case5 witnessA witnessB := by
  rw [isMinimalCasePair_iff_validCaseAction]
  refine ⟨witness_isCaseMOLS, fun act hlt ↦ ?_⟩
  let A' := (act.apply (witnessA, witnessB)).1
  let B' := (act.apply (witnessA, witnessB)).2
  have hlt' : pairLT (A', B') (witnessA, witnessB) := hlt
  let rho : Equiv.Perm (Fin 10) := act.rowP.symm
  let tau : Equiv.Perm (Fin 10) := act.colP.symm
  have hrho : PreservesClass c5 rho := act.hrowP.symm
  have htau : PreservesClass c5 tau := act.hcolP.symm
  have hsA : PreservesClass c5 act.symAP := act.hsymAP
  have hsB : PreservesClass c5 act.symBP := act.hsymBP
  let sym1 : Equiv.Perm (Fin 10) := if act.swp then act.symBP else act.symAP
  let sym2 : Equiv.Perm (Fin 10) := if act.swp then act.symAP else act.symBP
  have hsym1 : PreservesClass c5 sym1 := by dsimp only [sym1]; split_ifs <;> assumption
  have hsym2 : PreservesClass c5 sym2 := by dsimp only [sym2]; split_ifs <;> assumption
  let π : Equiv.Perm (Fin 10) := if act.trans then tau else rho
  let k0 : Fin 10 := if act.trans then rho 0 else tau 0
  have hπ : PreservesClass c5 π := by dsimp only [π]; split_ifs <;> assumption
  have hk0_c5 : c5 k0 = 0 := by
    dsimp [k0]; cases act.trans
    · exact (htau 0).trans (by decide)
    · exact (hrho 0).trans (by decide)
  have hk0 : k0.1 < 2 := c5_eq_zero_lt hk0_c5
  have hA'_col0 : ∀ i : Fin 10, A' i 0 = sym1 (col0Entry1 act.trans act.swp k0 (π i)) := by
    intro i
    change (act.apply (witnessA, witnessB)).1 i 0 = _
    rw [ValidCaseAction.apply_fst_apply]
    dsimp [sym1, col0Entry1, k0, π]
    cases act.trans <;> cases act.swp <;> rfl
  have hB'_col0 : ∀ i : Fin 10, B' i 0 = sym2 (col0Entry2 act.trans act.swp k0 (π i)) := by
    intro i
    change (act.apply (witnessA, witnessB)).2 i 0 = _
    rw [ValidCaseAction.apply_snd_apply]
    dsimp [sym2, col0Entry2, k0, π]
    cases act.trans <;> cases act.swp <;> rfl
  have hc5_pair : ∀ i : Fin 10,
      (c5 (A' i 0), c5 (B' i 0)) = c5Col0 act.trans act.swp k0 (π i) := fun i ↦ by
    rw [hA'_col0 i, hB'_col0 i, c5Col0, hsym1 _, hsym2 _]
  have hcol0 : ∀ i : Fin 10, (A' i 0, B' i 0) = (witnessA i 0, witnessB i 0) := by
    rcases hlt' with ⟨k, hkeq, hklt⟩
    have hk_ge : ¬ k.1 < 10 := fun hk10 ↦ by
      let i₀ : Fin 10 := ⟨k.1, hk10⟩
      have hpre : ∀ r : Fin 10, r < i₀ → c5Col0 act.trans act.swp k0 (π r) =
          c5Col0 false false 0 r := fun r hr ↦ by
        have hm := hkeq ⟨r.1, by omega⟩ hr
        rw [entryPosEquiv_col0 r] at hm
        have hm' : (A' r 0, B' r 0) = (witnessA r 0, witnessB r 0) := hm
        have hc5r := congrArg (fun p : Fin 10 × Fin 10 ↦ (c5 p.1, c5 p.2)) hm'
        dsimp only at hc5r
        rw [← hc5_pair r, hc5r]
        rfl
      have hpre_val : ∀ r : Fin 10, r < i₀ →
          A' r 0 = witnessAFun r 0 ∧ B' r 0 = witnessBFun r 0 := fun r hr ↦ by
        have hm := hkeq ⟨r.1, by omega⟩ hr
        rw [entryPosEquiv_col0 r] at hm
        exact ⟨congrArg Prod.fst hm, congrArg Prod.snd hm⟩
      have hk_pos : entryPosEquiv k = (i₀, 0) := by
        simpa [i₀] using entryPosEquiv_col0 i₀
      rw [hk_pos] at hklt
      have hsym4 : pairSym4LT (c5Col0 act.trans act.swp k0 (π i₀)) (c5Col0 false false 0 i₀) := by
        rw [← hc5_pair i₀]
        rcases hklt with hltA | ⟨heqA, hltB⟩
        · exact Or.inl (c5_lt_of_prefix_lt (A'.col_injective 0) (witnessA.col_bijective 0)
            witnessA_col0_mono (fun r hr ↦ (hpre_val r hr).1) hltA)
        · refine Or.inr ⟨congrArg c5 heqA, c5_lt_of_prefix_lt (B'.col_injective 0)
            (witnessB.col_bijective 0) witnessB_col0_mono (fun r hr ↦ (hpre_val r hr).2) hltB⟩
      exact not_col0_c5_lt act.trans act.swp hk0 hπ i₀ hpre hsym4
    intro i
    have hi_lt : (⟨i.1, by omega⟩ : Fin 100) < k := by
      change i.1 < k.1; omega
    have hm := hkeq ⟨i.1, by omega⟩ hi_lt
    rwa [entryPosEquiv_col0 i] at hm
  have hc5_match : ∀ i : Fin 10, c5Col0 act.trans act.swp k0 (π i) = c5Col0 false false 0 i := by
    intro i
    have hc5i := congrArg (fun p : Fin 10 × Fin 10 ↦ (c5 p.1, c5 p.2)) (hcol0 i)
    dsimp only at hc5i
    rw [← hc5_pair i, hc5i]
    rfl
  let k0' : Fin 2 := ⟨k0.1, hk0⟩
  have hk0_eq : lift2 k0' = k0 := Fin.ext rfl
  have hswp : act.swp = act.trans := by
    have h4 := c5_eq_two_bounds ((hπ 4).trans (by decide))
    let p4 : Fin 2 := ⟨(π 4).1 - 4, by omega⟩
    have hp4 : (⟨4 + p4.1, by omega⟩ : Fin 10) = π 4 := Fin.ext (by dsimp [p4]; omega)
    have h4eq := hc5_match 4
    rw [← hp4, ← hk0_eq] at h4eq
    exact col0_match_pins_swp act.trans act.swp k0' p4 h4eq
  obtain ⟨flip89, hpi_eq⟩ := pi_eq_pinnedPi act.trans hk0 hπ (by simpa [hswp] using hc5_match)
  have hsym1_eq : ∀ x : Fin 10, sym1 x = pinnedSym1 act.trans k0 flip89 x := fun x ↦ by
    obtain ⟨i, hi⟩ := col0Entry1_surj act.trans k0' flip89 x
    have h1 := congrArg Prod.fst (hcol0 i)
    rw [hA'_col0 i, hswp, hpi_eq i, ← hk0_eq, hi] at h1
    dsimp only at h1
    rw [h1, ← hi]
    exact (pinnedSym1_spec act.trans k0' flip89 i).symm
  have hsym2_eq : ∀ x : Fin 10, sym2 x = pinnedSym2 act.trans k0 flip89 x := fun x ↦ by
    obtain ⟨i, hi⟩ := col0Entry2_surj act.trans k0' flip89 x
    have h2 := congrArg Prod.snd (hcol0 i)
    rw [hB'_col0 i, hswp, hpi_eq i, ← hk0_eq, hi] at h2
    dsimp only at h2
    rw [h2, ← hi]
    exact (pinnedSym2_spec act.trans k0' flip89 i).symm
  by_cases htr : act.trans = true
  · have hrho1_c5 : (rho 1).1 < 2 := c5_eq_zero_lt ((hrho 1).trans (by decide))
    let r1 : Fin 2 := ⟨(rho 1).1, hrho1_c5⟩
    have hr1_eq : lift2 r1 = rho 1 := Fin.ext rfl
    have hne : r1 ≠ k0' := fun h ↦ by
      have hk0_val : k0 = rho 0 := by simp [k0, htr]
      exact (rho.injective.ne (by decide : (1 : Fin 10) ≠ 0))
        (hr1_eq.symm.trans (by rw [h, hk0_eq, hk0_val]))
    have hA'01 : A' 0 1 = pinnedSym1 true (lift2 k0') flip89
        (witnessBFun (lift2 r1) (pinnedPi true (lift2 k0') flip89 0)) := by
      change (act.apply (witnessA, witnessB)).1 0 1 = _
      rw [ValidCaseAction.apply_fst_apply]
      have hswp' : act.swp = true := hswp.trans htr
      simp only [htr, hswp', ↓reduceIte]
      have hs1 : act.symBP = sym1 := by simp [sym1, hswp']
      rw [hs1]
      change sym1 (witnessBFun (rho 1) (tau 0)) = _
      have htau0 : tau 0 = π 0 := by simp [π, htr]
      rw [htau0, hpi_eq 0, ← hr1_eq, hsym1_eq, htr, hk0_eq]
    have hle01 := (not_lt_at_pos_of_lt hlt' (0, 1)
      (row0_prefix_agree_lt hcol0 (by decide) fun c hc ↦ by
        obtain rfl : c = 0 := Fin.ext (Nat.lt_one_iff.mp hc); exact hcol0 0)).1
    rw [hA'01] at hle01
    exact absurd (lt_of_lt_of_le (trans_true_01_gt k0' flip89 r1 hne) hle01) (lt_irrefl _)
  · have htr_f : act.trans = false := Bool.eq_false_iff.mpr htr
    have hswp_f : act.swp = false := hswp.trans htr_f
    have hk0_tau : k0 = tau 0 := by simp [k0, htr_f]
    have hrho_pi : ∀ i : Fin 10, rho i = pinnedPi false k0 flip89 i := fun i ↦ by
      have : rho i = π i := by simp [π, htr_f]
      rw [this, hpi_eq i, htr_f]
    have hA'0 : ∀ j : Fin 10, A' 0 j = pinnedSym1 false (lift2 k0') flip89
        (witnessAFun (pinnedPi false (lift2 k0') flip89 0) (tau j)) := fun j ↦ by
      change (act.apply (witnessA, witnessB)).1 0 j = _
      rw [ValidCaseAction.apply_fst_apply]
      simp only [htr_f, hswp_f, Bool.false_eq_true, ↓reduceIte]
      change act.symAP (witnessAFun (rho 0) (tau j)) = _
      have hs : act.symAP (witnessAFun (rho 0) (tau j)) = sym1 (witnessAFun (rho 0) (tau j)) := by
        simp [sym1, hswp_f]
      rw [hs, hsym1_eq, hrho_pi 0, htr_f, hk0_eq]
    have hB'0 : ∀ j : Fin 10, B' 0 j = pinnedSym2 false (lift2 k0') flip89
        (witnessBFun (pinnedPi false (lift2 k0') flip89 0) (tau j)) := fun j ↦ by
      change (act.apply (witnessA, witnessB)).2 0 j = _
      rw [ValidCaseAction.apply_snd_apply]
      simp only [htr_f, hswp_f, Bool.false_eq_true, ↓reduceIte]
      change act.symBP (witnessBFun (rho 0) (tau j)) = _
      have hs : act.symBP (witnessBFun (rho 0) (tau j)) = sym2 (witnessBFun (rho 0) (tau j)) := by
        simp [sym2, hswp_f]
      rw [hs, hsym2_eq, hrho_pi 0, htr_f, hk0_eq]
    have htau1_c5 : (tau 1).1 < 2 := c5_eq_zero_lt ((htau 1).trans (by decide))
    let j1 : Fin 2 := ⟨(tau 1).1, htau1_c5⟩
    have hj1_eq : lift2 j1 = tau 1 := Fin.ext rfl
    have hj1_ne : j1 ≠ k0' := fun h ↦
      (tau.injective.ne (by decide : (1 : Fin 10) ≠ 0))
        (hj1_eq.symm.trans (by rw [h, hk0_eq, hk0_tau]))
    have h01_eq : (A' 0 1, B' 0 1) = (witnessA 0 1, witnessB 0 1) := by
      rw [hA'0 1, hB'0 1, ← hj1_eq]
      exact Prod.ext (trans_false_01_eq k0' flip89 j1 hj1_ne).1
        (trans_false_01_eq k0' flip89 j1 hj1_ne).2
    have htau2 : tau 2 = pinnedTau (lift2 k0') 2 := by
      have hpre2 := row0_prefix_agree_lt hcol0 (by decide : (2 : Fin 10) ≠ 0) fun c hc ↦ by
        have hc2 : c.1 < 2 := hc
        interval_cases hcv : c.1
        · obtain rfl : c = 0 := Fin.ext hcv; exact hcol0 0
        · obtain rfl : c = 1 := Fin.ext hcv; exact h01_eq
      have hle02 := (not_lt_at_pos_of_lt hlt' (0, 2) hpre2).1
      rw [hA'0 2] at hle02
      exact trans_false_02_unique k0' flip89 (tau 2) ((htau 2).trans (by decide)) hle02
    have h02_eq : (A' 0 2, B' 0 2) = (witnessA 0 2, witnessB 0 2) := by
      rw [hA'0 2, hB'0 2, htau2]
      exact Prod.ext (trans_false_02_eq k0' flip89).1 (trans_false_02_eq k0' flip89).2
    have hf89 : flip89 = false := by
      by_contra htf
      have hflip : flip89 = true := Bool.eq_true_of_not_eq_false htf
      have hpre3 := row0_prefix_agree_lt hcol0 (by decide : (3 : Fin 10) ≠ 0) fun c hc ↦ by
        have hc3 : c.1 < 3 := hc
        interval_cases hcv : c.1
        · obtain rfl : c = 0 := Fin.ext hcv; exact hcol0 0
        · obtain rfl : c = 1 := Fin.ext hcv; exact h01_eq
        · obtain rfl : c = 2 := Fin.ext hcv; exact h02_eq
      have hle03 := (not_lt_at_pos_of_lt hlt' (0, 3) hpre3).1
      rw [hA'0 3, hflip] at hle03
      have hne23 : tau 3 ≠ pinnedTau (lift2 k0') 2 := by
        rw [← htau2]; exact tau.injective.ne (by decide)
      have hgt03 := trans_false_03_flip89_gt k0' (tau 3) ((htau 3).trans (by decide)) hne23
      exact absurd (lt_of_lt_of_le hgt03 hle03) (lt_irrefl _)
    have htau_ind : ∀ n : ℕ, n ≤ 10 → ∀ j : Fin 10, j.1 < n →
        tau j = pinnedTau (lift2 k0') j ∧ (A' 0 j, B' 0 j) = (witnessA 0 j, witnessB 0 j) := by
      intro n
      induction n with
      | zero => intro _ j hj; omega
      | succ n ih =>
        intro hn j hj
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjn | hjn
        · exact ih (Nat.le_of_succ_le hn) j hjn
        · by_cases hj0 : j.1 = 0
          · obtain rfl : j = 0 := Fin.ext hj0
            exact ⟨hk0_tau.symm.trans (hk0_eq.symm.trans (pinnedTau_zero k0').symm), hcol0 0⟩
          · by_cases hj1 : j.1 = 1
            · obtain rfl : j = 1 := Fin.ext hj1
              exact ⟨hj1_eq.symm.trans (pinnedTau_one k0' j1 hj1_ne).symm, h01_eq⟩
            · have hj2 : 2 ≤ j.1 := by omega
              have hjne0 : j ≠ 0 := Fin.ne_of_val_ne hj0
              have hpre_j := row0_prefix_agree_lt hcol0 hjne0 fun c hc ↦
                (ih (Nat.le_of_succ_le hn) c (lt_of_lt_of_eq hc hjn)).2
              have hle_j := (not_lt_at_pos_of_lt hlt' (0, j) hpre_j).1
              rw [hA'0 j, hf89] at hle_j
              have htau_prev : ∀ c : Fin 10, c < j → tau j ≠ pinnedTau (lift2 k0') c := by
                intro c hc hEq
                have htc := (ih (Nat.le_of_succ_le hn) c (lt_of_lt_of_eq hc hjn)).1
                exact (tau.injective.ne (ne_of_gt hc)) (hEq.trans htc.symm)
              have htau_j : tau j = pinnedTau (lift2 k0') j :=
                trans_false_step_unique k0' j (tau j) hj2 (htau j) htau_prev hle_j
              refine ⟨htau_j, ?_⟩
              rw [hA'0 j, hB'0 j, hf89, htau_j]
              exact Prod.ext (trans_false_step_eq k0' j hj2).1
                (trans_false_step_eq k0' j hj2).2
    have htau_all : ∀ j : Fin 10, tau j = pinnedTau (lift2 k0') j := fun j ↦
      (htau_ind 10 le_rfl j j.isLt).1
    have hA'_all : ∀ i j : Fin 10, A' i j = pinnedSym1 false (lift2 k0') false
        (witnessAFun (pinnedPi false (lift2 k0') false i) (pinnedTau (lift2 k0') j)) := by
      intro i j
      change (act.apply (witnessA, witnessB)).1 i j = _
      rw [ValidCaseAction.apply_fst_apply]
      simp only [htr_f, hswp_f, Bool.false_eq_true, ↓reduceIte]
      change act.symAP (witnessAFun (rho i) (tau j)) = _
      have hs : act.symAP (witnessAFun (rho i) (tau j)) = sym1 (witnessAFun (rho i) (tau j)) := by
        simp [sym1, hswp_f]
      rw [hs, hsym1_eq, hrho_pi i, htau_all j, hf89, hk0_eq, htr_f]
    have hB'_all : ∀ i j : Fin 10, B' i j = pinnedSym2 false (lift2 k0') false
        (witnessBFun (pinnedPi false (lift2 k0') false i) (pinnedTau (lift2 k0') j)) := by
      intro i j
      change (act.apply (witnessA, witnessB)).2 i j = _
      rw [ValidCaseAction.apply_snd_apply]
      simp only [htr_f, hswp_f, Bool.false_eq_true, ↓reduceIte]
      change act.symBP (witnessBFun (rho i) (tau j)) = _
      have hs : act.symBP (witnessBFun (rho i) (tau j)) = sym2 (witnessBFun (rho i) (tau j)) := by
        simp [sym2, hswp_f]
      rw [hs, hsym2_eq, hrho_pi i, htau_all j, hf89, hk0_eq, htr_f]
    by_cases hk0z : k0' = 0
    · have hl0 : lift2 k0' = 0 := by rw [hk0z]; rfl
      have hId : (A', B') = (witnessA, witnessB) := by
        refine Prod.ext (LatinSquare.ext fun i j ↦ ?_) (LatinSquare.ext fun i j ↦ ?_)
        · rw [hA'_all i j, hl0, (pinned_k0_zero_id i).1, (pinned_k0_zero_id j).2.1,
            (pinned_k0_zero_id (witnessAFun i j)).2.2.1]; rfl
        · rw [hB'_all i j, hl0, (pinned_k0_zero_id i).1, (pinned_k0_zero_id j).2.1,
            (pinned_k0_zero_id (witnessBFun i j)).2.2.2]; rfl
      exact pairLT_irrefl (hId ▸ hlt')
    · have hk0o : k0' = 1 := Fin.ext (by have := k0'.isLt; have := Fin.val_ne_of_ne hk0z; omega)
      have hl1 : lift2 k0' = 1 := by rw [hk0o]; rfl
      have hpre33 : ∀ p : Fin 10 × Fin 10, entryPosEquiv.symm p < entryPosEquiv.symm (2, 6) →
          (A' p.1 p.2, B' p.1 p.2) = (witnessA p.1 p.2, witnessB p.1 p.2) := by
        intro p hp
        rw [pinned_k0_one_at33.1] at hp
        have hp_eq : p = entryPosEquiv (entryPosEquiv.symm p) :=
          (entryPosEquiv.apply_symm_apply p).symm
        rw [hp_eq]
        have hm := pinned_k0_one_lt33 (entryPosEquiv.symm p) hp
        dsimp only at hm
        rw [hA'_all, hB'_all, hl1]
        exact hm
      have hle26 := (not_lt_at_pos_of_lt hlt' (2, 6) hpre33).1
      rw [hA'_all 2 6, hl1] at hle26
      exact absurd (lt_of_lt_of_le pinned_k0_one_at33.2 hle26) (lt_irrefl _)

/-- Existence of a minimal orthogonal Latin square pair of order `10` in Case 5. -/
theorem exists_isMinimalCasePair_case5 :
    ∃ A B : LatinSquare (Fin 10), IsMinimalCasePair .case5 A B :=
  ⟨witnessA, witnessB, witness_isMinimalCasePair⟩

end OrbitMinimality

/-! ### Joint non-vacuity and combined classification summary -/

section JointNonVacuity

/-- The standard `4`-net(10) generated by `(witnessA, witnessB)`. -/
theorem witness_isNet :
    Configuration.IsNet (Fin 10 × Fin 10)
      (Configuration.MOLSLine (molsPairToFamily witnessA witnessB)) 4 10 :=
  isNet_molsPairToFamily witness_orthogonal

/-- Existence of a `4`-net of order `10`, constructively witnessed by `(witnessA, witnessB)`. -/
theorem witness_existsNet_four_ten : Configuration.ExistsNet 4 10 :=
  existsNet_four_ten_iff_exists_orthogonal_pair.mpr ⟨witnessA, witnessB, witness_orthogonal⟩

/-- The canonical Case 5 relations `TwoRelCase.case5.molsRel1 witnessA witnessB` and
`TwoRelCase.case5.molsRel2 witnessA witnessB` form two nontrivial, `ZMod 2`-linearly independent
binary relations in the standard `4`-net(10) of `(witnessA, witnessB)`. -/
theorem witness_nontrivial_and_linearIndependent :
    let _ := isNet_molsPairToFamily witness_orthogonal
    Configuration.IsNontrivialRelation (Fin 10 × Fin 10)
      (Configuration.MOLSLine (molsPairToFamily witnessA witnessB)) 4 10
      (TwoRelCase.case5.molsRel1 witnessA witnessB) ∧
    Configuration.IsNontrivialRelation (Fin 10 × Fin 10)
      (Configuration.MOLSLine (molsPairToFamily witnessA witnessB)) 4 10
      (TwoRelCase.case5.molsRel2 witnessA witnessB) ∧
    LinearIndependent (ZMod 2)
      ![Submodule.Quotient.mk (p := Configuration.trivialRelationSubmodule
            (Fin 10 × Fin 10) (Configuration.MOLSLine (molsPairToFamily witnessA witnessB)) 4 10)
          (Configuration.lineIndicator (TwoRelCase.case5.molsRel1 witnessA witnessB)),
        Submodule.Quotient.mk (p := Configuration.trivialRelationSubmodule
            (Fin 10 × Fin 10) (Configuration.MOLSLine (molsPairToFamily witnessA witnessB)) 4 10)
          (Configuration.lineIndicator (TwoRelCase.case5.molsRel2 witnessA witnessB))] :=
  IsCaseMOLS.nontrivial_and_linearIndependent witness_isCaseMOLS

/-- Concrete non-vacuity of the hypothesis of the Case 1 / Case 5 reduction theorem: there exists
a `4`-net(10) admitting two nontrivial `ZMod 2`-linearly independent binary relations. -/
theorem exists_four_net_ten_two_nontrivialRelations :
    ∃ (P L : Type) (_ : Membership P L) (_ : Configuration.IsNet P L 4 10) (R₁ R₂ : Set L),
      Configuration.IsNontrivialRelation P L 4 10 R₁ ∧
      Configuration.IsNontrivialRelation P L 4 10 R₂ ∧
      LinearIndependent (ZMod 2)
        ![Submodule.Quotient.mk (p := Configuration.trivialRelationSubmodule P L 4 10)
            (Configuration.lineIndicator R₁),
          Submodule.Quotient.mk (p := Configuration.trivialRelationSubmodule P L 4 10)
            (Configuration.lineIndicator R₂)] := by
  let _ := witness_isNet
  obtain ⟨h1, h2, hli⟩ := witness_nontrivial_and_linearIndependent
  exact ⟨Fin 10 × Fin 10, Configuration.MOLSLine (molsPairToFamily witnessA witnessB),
    inferInstance, witness_isNet, TwoRelCase.case5.molsRel1 witnessA witnessB,
    TwoRelCase.case5.molsRel2 witnessA witnessB, h1, h2, hli⟩

/-- Explicit instantiation of all eight Delisle symmetry-breaking necessary conditions on the
concrete Case 5 minimal pair `(witnessA, witnessB)`. -/
theorem witness_symmetry_breaking_properties :
    pairSymLT (witnessA 1 0, witnessB 1 0) (witnessA 0 1, witnessB 0 1) ∧
    squareLT witnessA witnessB ∧
    (∀ i i' : Fin 10, i < i' → rowClassCode .case5 i = rowClassCode .case5 i' →
      witnessA i 0 < witnessA i' 0) ∧
    (∀ j j' : Fin 10, j < j' → colClassCode .case5 j = colClassCode .case5 j' →
      witnessA 0 j < witnessA 0 j') ∧
    (∀ i i' : Fin 10, i < i' → symAClassCode .case5 (witnessA i 0) =
        symAClassCode .case5 (witnessA i' 0) →
      witnessA i 0 < witnessA i' 0) ∧
    (∀ i i' : Fin 10, i < i' → symBClassCode .case5 (witnessB i 0) =
        symBClassCode .case5 (witnessB i' 0) →
      witnessB i 0 < witnessB i' 0) ∧
    witnessA 0 0 = witnessB 0 0 ∧
    (witnessA 0 0 = witnessB 0 0 ∧ witnessA 1 0 ≤ witnessB 1 0 ∧
      (witnessA 1 0 = witnessB 1 0 → witnessA 2 0 ≤ witnessB 2 0)) :=
  ⟨prop_min_trans (by decide) witness_isMinimalCasePair,
   prop_min_swap (by decide) witness_isMinimalCasePair,
   prop_sort_col witness_isMinimalCasePair,
   prop_sort_row witness_isMinimalCasePair,
   prop_min_a_sym witness_isMinimalCasePair,
   prop_min_b_sym witness_isMinimalCasePair,
   prop_a00b00 (by decide) witness_isMinimalCasePair,
   prop_min_swap_prefix3 (by decide) witness_isMinimalCasePair⟩

/-- Joint non-vacuity certificate across `Background`, `SymmetryBreaking`, and
`PointTypeImpossibility` evaluated on the concrete `(witnessA, witnessB)` `4`-net(10). -/
theorem witness_joint_nonvacuity :
    let _ := witness_isNet
    let _ : Fintype (Configuration.MOLSLine (molsPairToFamily witnessA witnessB)) :=
      Fintype.ofEquiv (Fin 40) (fin40EquivMOLSLine witnessA witnessB)
    (Configuration.incidenceMatrix (ZMod 2) (Fin 10 × Fin 10)
      (Configuration.MOLSLine (molsPairToFamily witnessA witnessB))).rank ≤ 37 ∧
    (∀ i j : Fin 10, (pointTypeOfCell .case5 witnessA witnessB i j).IsValid) ∧
    (∀ {p₁ p₂ : Fin 4}, p₁ ≠ p₂ → ∀ q₁ q₂ : Fin 4,
      (Finset.univ.filter fun t : PointType ↦ t.IsValid ∧ t p₁ = q₁ ∧ t p₂ = q₂).sum
          (pointTypeCount .case5 witnessA witnessB) =
        classCodeSize .case5 p₁ q₁ * classCodeSize .case5 p₂ q₂) ∧
    IsMinimalCasePair .case5 witnessA witnessB ∧
    (∃ (R₁' R₂' : Set (Configuration.MOLSLine (molsPairToFamily witnessA witnessB)))
        (c : TwoRelCase) (A' B' : LatinSquare (Fin 10))
        (e : Configuration.Iso (Fin 10 × Fin 10)
          (Configuration.MOLSLine (molsPairToFamily witnessA witnessB))
          (Fin 10 × Fin 10) (Configuration.MOLSLine (molsPairToFamily A' B'))),
      (c = .case1 ∨ c = .case5) ∧
      IsCaseMOLS c A' B' ∧
      e.lineEquiv '' R₁' = c.molsRel1 A' B' ∧
      e.lineEquiv '' R₂' = c.molsRel2 A' B') := by
  let _ := witness_isNet
  let _ : Fintype (Configuration.MOLSLine (molsPairToFamily witnessA witnessB)) :=
    Fintype.ofEquiv (Fin 40) (fin40EquivMOLSLine witnessA witnessB)
  obtain ⟨h1, h2, hli⟩ := witness_nontrivial_and_linearIndependent
  obtain ⟨R₁', R₂', c, A', B', e, hc15, _, _, hcase, he1, he2⟩ :=
    exists_caseOne_or_caseFive_iso_of_two_nontrivialRelations
      (Fin 10 × Fin 10) (Configuration.MOLSLine (molsPairToFamily witnessA witnessB))
      h1.1 h2.1 hli
  exact ⟨four_net_ten_rank_le _ _, pointTypeOfCell_isValid witness_isCaseMOLS,
    fun hp q₁ q₂ ↦ sum_pointTypeCount_two_eq .case5 witness_isCaseMOLS hp q₁ q₂,
    witness_isMinimalCasePair, R₁', R₂', c, A', B', e, hc15, hcase, he1, he2⟩

/-- Combined theoretical classification summary for `4`-nets(10) with two linearly independent
binary relations: Cases 2–4 have zero solutions, every `4`-net(10) with two independent binary
relations reduces up to trivial-relation translation and isomorphism to Case 1 or Case 5, and Case 5
is realized by the concrete minimal orthogonal pair `(witnessA, witnessB)`. -/
theorem paper_classification_summary :
    (∀ c ∈ ({TwoRelCase.case2, TwoRelCase.case3, TwoRelCase.case4} : Finset TwoRelCase),
      ∀ A B : LatinSquare (Fin 10), ¬ IsCaseMOLS c A B) ∧
    (∃ A B : LatinSquare (Fin 10), IsMinimalCasePair .case5 A B) ∧
    Configuration.ExistsNet 4 10 ∧
    (∀ (P L : Type) [Membership P L] [Configuration.IsNet P L 4 10] {R₁ R₂ : Set L},
      Configuration.IsBinaryRelation P L R₁ →
      Configuration.IsBinaryRelation P L R₂ →
      LinearIndependent (ZMod 2)
        ![Submodule.Quotient.mk (p := Configuration.trivialRelationSubmodule P L 4 10)
            (Configuration.lineIndicator R₁),
          Submodule.Quotient.mk (p := Configuration.trivialRelationSubmodule P L 4 10)
            (Configuration.lineIndicator R₂)] →
      ∃ (R₁' R₂' : Set L) (c : TwoRelCase) (A B : LatinSquare (Fin 10))
        (e : Configuration.Iso P L (Fin 10 × Fin 10)
          (Configuration.MOLSLine (molsPairToFamily A B))),
        (c = .case1 ∨ c = .case5) ∧
        Configuration.lineIndicator R₁' - Configuration.lineIndicator R₁ ∈
          Configuration.trivialRelationSubmodule P L 4 10 ∧
        Configuration.lineIndicator R₂' - Configuration.lineIndicator R₂ ∈
          Configuration.trivialRelationSubmodule P L 4 10 ∧
        IsCaseMOLS c A B ∧
        e.lineEquiv '' R₁' = c.molsRel1 A B ∧
        e.lineEquiv '' R₂' = c.molsRel2 A B) :=
  ⟨thm_pointtype, exists_isMinimalCasePair_case5, witness_existsNet_four_ten,
    fun P L _ _ _ _ h1 h2 hli ↦
      exists_caseOne_or_caseFive_iso_of_two_nontrivialRelations P L h1 h2 hli⟩

/-- The explicit assignment encoding `(witnessA, witnessB)` and `LatinSquare.composeInv
witness_orthogonal` satisfies every clause of the Case 5 SAT formula `fullEncoding .case5`. -/
theorem witness_satisfies_fullEncoding :
    PropositionalLogic.SatisfiesCNF (fullEncoding .case5)
      (encodeAssignment witnessA witnessB (LatinSquare.composeInv witness_orthogonal)) :=
  fullEncoding_complete witness_isMinimalCasePair

/-- Non-emptiness of the Case 5 SAT search space: `fullEncoding .case5` is satisfiable in
`PropositionalLogic.IsCNFSatisfiable`, constructively witnessed by `(witnessA, witnessB)`. -/
theorem fullEncoding_case5_isCNFSatisfiable :
    PropositionalLogic.IsCNFSatisfiable (fullEncoding .case5) :=
  ⟨encodeAssignment witnessA witnessB (LatinSquare.composeInv witness_orthogonal),
    witness_satisfies_fullEncoding⟩

/-- Combined SAT encoding summary: `fullEncoding c` is unsatisfiable for `c ∈ {case2, case3,
case4}` and satisfiable for `c = .case5` (witnessed by `(witnessA, witnessB)`). -/
theorem sat_encoding_summary :
    (∀ c ∈ ({TwoRelCase.case2, TwoRelCase.case3, TwoRelCase.case4} : Finset TwoRelCase),
      PropositionalLogic.IsCNFUnsatisfiable (fullEncoding c)) ∧
    PropositionalLogic.IsCNFSatisfiable (fullEncoding .case5) :=
  ⟨fun _ hc ↦ fullEncoding_unsat_cases_two_three_four hc, fullEncoding_case5_isCNFSatisfiable⟩

end JointNonVacuity

end Papers.arxiv_2509_09633

end
