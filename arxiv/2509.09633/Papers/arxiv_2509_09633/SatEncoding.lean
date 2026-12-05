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
public import PaperLib.Combinatorics.LatinSquare.Composition
public import PaperLib.Combinatorics.BooleanFunction.SequentialCounter
public import PaperLib.Logic.Propositional.DRAT

import Mathlib.Tactic.FinCases

/-!
# SAT Encoding, Symmetry-Breaking Clauses, and DRAT-T Exhaustive Enumeration

Formalization of Sections 3 and 4 from Bright, Keita, and Stevens, *Orthogonal Latin Squares of
Order Ten with Two Relations: A SAT Investigation* (`arXiv:2509.09633`).

## Main declarations

- `Papers.arxiv_2509_09633.SatVar`, `Papers.arxiv_2509_09633.satVarEquiv`,
  `Papers.arxiv_2509_09633.varIdx`, `Papers.arxiv_2509_09633.auxIdx`,
  `Papers.arxiv_2509_09633.encodeAssignment`, `Papers.arxiv_2509_09633.decodeSquare`,
  `Papers.arxiv_2509_09633.decodePair`, `Papers.arxiv_2509_09633.decodeLatinSquare`,
  `Papers.arxiv_2509_09633.decodeLatinPair`: `11,100`-variable SAT indexing, computable
  encoding/decoding assignments, and Latin square extraction.
- `Papers.arxiv_2509_09633.latinClauses`, `Papers.arxiv_2509_09633.latinClauses_length`,
  `Papers.arxiv_2509_09633.card_le_three_of_mem_latinClauses`,
  `Papers.arxiv_2509_09633.isLatinSquare_decodeSquare`,
  `Papers.arxiv_2509_09633.satisfiesCNF_latinClauses_encodeAssignment`: Sinz sequential counter
  exact-one `3`-CNF encoding (`10,800` clauses per square), soundness, and completeness.
- `Papers.arxiv_2509_09633.orthoDirectClauses`, `Papers.arxiv_2509_09633.orthoCompClauses`,
  `Papers.arxiv_2509_09633.orthoRedundantLeftClauses`,
  `Papers.arxiv_2509_09633.orthoRedundantRightClauses`,
  `Papers.arxiv_2509_09633.orthoClauses`: direct $O(n^6)$ and Mann composition-square
  orthogonality encodings with redundant propagation clauses.
- `Papers.arxiv_2509_09633.relationClauses`: contrapositive two-relation CNF clauses and
  equivalence with `IsCaseMOLS`.
- `Papers.arxiv_2509_09633.symBreakClauses`, `Papers.arxiv_2509_09633.fullEncoding`,
  `Papers.arxiv_2509_09633.fullEncoding_sound`,
  `Papers.arxiv_2509_09633.fullEncoding_complete`,
  `Papers.arxiv_2509_09633.fullEncoding_orbit_complete`,
  `Papers.arxiv_2509_09633.fullEncoding_unsat_cases_two_three_four`: symmetry-breaking clause
  families, combined CNF soundness/completeness, and unsatisfiability in Cases 2–4.
- `Papers.arxiv_2509_09633.fullBlockingClause`,
  `Papers.arxiv_2509_09633.upperLeftBlockingClause`,
  `Papers.arxiv_2509_09633.exhaustive_enumeration_drupt`,
  `Papers.arxiv_2509_09633.exhaustive_enumeration_dratt_of_initial`: `200`-literal full and
  `162`-literal `9 × 9` upper-left blocking clauses and DRUP-T / DRAT-T exhaustive enumeration
  soundness.

## Source correspondence

- Section 3 (`nets-arxiv.tex`, lines 387–599):
  - Section 3.1 (`nets-arxiv.tex`, lines 414–445): `latinClauses`.
  - Section 3.2 (`nets-arxiv.tex`, lines 446–484): `orthoDirectClauses`, `orthoCompClauses`,
    `orthoRedundantLeftClauses`, `orthoRedundantRightClauses`, `orthoClauses`.
  - Section 3.3 (`nets-arxiv.tex`, lines 485–540): `relationClauses`.
  - Section 3.4 (`nets-arxiv.tex`, lines 541–599): `symBreakClauses`, `fullEncoding`.
- Section 4 (`nets-arxiv.tex`, lines 600–673):
  - Section 4.1 (`nets-arxiv.tex`, lines 607–637): `fullBlockingClause`,
    `upperLeftBlockingClause`.
  - Section 4.2 (`nets-arxiv.tex`, lines 638–673): `exhaustive_enumeration_drupt`,
    `exhaustive_enumeration_dratt_of_initial`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_09633

open BooleanFunction (Literal evalClause evalClause_eq_true_iff evalClause_eq_false_iff
  evalClause_insert evalClause_pair evalClause_triple evalCNF evalCNF_eq_true_iff evalCNF_append
  evalCNF_flatMap evalCNF_congr IsAtMostOne IsExactOne sinzExactOneClauses
  length_sinzExactOneClauses card_le_three_of_mem_sinzExactOneClauses
  isExactOne_of_evalCNF_sinzExactOneClauses sinzCounterBit evalCNF_sinzExactOneClauses_aux_eq
  sinzExtendAssignment sinzExtendAssignment_of_notMem_range sinzExtendAssignment_vars
  sinzExtendAssignment_aux evalCNF_sinzExactOneClauses_sinzExtendAssignment)
open PropositionalLogic (SatisfiesCNF IsCNFSatisfiable IsCNFUnsatisfiable DRATTStep applyDRATT
  trustedClauses ValidDRAT ValidDRUPT ValidDRATT satisfiesCNF_append)

/-! ### SAT Variables and Assignment Bridge -/

section SatVariables

/-- The `11,100` propositional SAT variables for order-`10` orthogonal Latin square encoding:
- `varA i j k`, `varB i j k`, `varZ i j k`: entry `(i, j)` of `A`, `B`, or `Z` equals `k`;
- `varAux sq kind p q step`: `step`-th Sinz counter bit (`0..8`) for square `sq` (`0..2`),
  constraint family `kind` (`0 = cell`, `1 = row`, `2 = column`), and parameters `(p, q)`. -/
inductive SatVar
  | varA (i j k : Fin 10)
  | varB (i j k : Fin 10)
  | varZ (i j k : Fin 10)
  | varAux (sq kind : Fin 3) (p q : Fin 10) (step : Fin 9)
  deriving DecidableEq

/-- Map a `SatVar` to its canonical `Fin 11100` variable index. -/
def satVarToFin (v : SatVar) : Fin 11100 :=
  match v with
  | .varA i j k => ⟨100 * i.1 + 10 * j.1 + k.1, by omega⟩
  | .varB i j k => ⟨1000 + 100 * i.1 + 10 * j.1 + k.1, by omega⟩
  | .varZ i j k => ⟨2000 + 100 * i.1 + 10 * j.1 + k.1, by omega⟩
  | .varAux sq kind p q step =>
      ⟨3000 + 2700 * sq.1 + 900 * kind.1 + 90 * p.1 + 9 * q.1 + step.1, by omega⟩

/-- Decode a `Fin 11100` variable index back into its structured `SatVar`. -/
def finToSatVar (n : Fin 11100) : SatVar :=
  if h1 : n.1 < 1000 then
    .varA ⟨n.1 / 100, by omega⟩ ⟨(n.1 % 100) / 10, by omega⟩ ⟨n.1 % 10, by omega⟩
  else if h2 : n.1 < 2000 then
    let m := n.1 - 1000
    .varB ⟨m / 100, by omega⟩ ⟨(m % 100) / 10, by omega⟩ ⟨m % 10, by omega⟩
  else if h3 : n.1 < 3000 then
    let m := n.1 - 2000
    .varZ ⟨m / 100, by omega⟩ ⟨(m % 100) / 10, by omega⟩ ⟨m % 10, by omega⟩
  else
    let m := n.1 - 3000
    .varAux ⟨m / 2700, by omega⟩ ⟨(m % 2700) / 900, by omega⟩ ⟨(m % 900) / 90, by omega⟩
      ⟨(m % 90) / 9, by omega⟩ ⟨m % 9, by omega⟩

/-- Canonical bijection between `SatVar` and `Fin 11100`: `0..999` for `A`, `1000..1999` for `B`,
`2000..2999` for `Z`, and `3000..11099` for Sinz sequential counter auxiliary bits. -/
def satVarEquiv : SatVar ≃ Fin 11100 where
  toFun := satVarToFin
  invFun := finToSatVar
  left_inv v := by
    cases v with
    | varA i j k =>
        dsimp only [satVarToFin, finToSatVar]
        split_ifs <;> try (exfalso; omega)
        exact congr (congr (congrArg SatVar.varA (Fin.ext (by dsimp; omega)))
          (Fin.ext (by dsimp; omega))) (Fin.ext (by dsimp; omega))
    | varB i j k =>
        dsimp only [satVarToFin, finToSatVar]
        split_ifs <;> try (exfalso; omega)
        exact congr (congr (congrArg SatVar.varB (Fin.ext (by dsimp; omega)))
          (Fin.ext (by dsimp; omega))) (Fin.ext (by dsimp; omega))
    | varZ i j k =>
        dsimp only [satVarToFin, finToSatVar]
        split_ifs <;> try (exfalso; omega)
        exact congr (congr (congrArg SatVar.varZ (Fin.ext (by dsimp; omega)))
          (Fin.ext (by dsimp; omega))) (Fin.ext (by dsimp; omega))
    | varAux sq kind p q step =>
        dsimp only [satVarToFin, finToSatVar]
        split_ifs <;> try (exfalso; omega)
        exact congr (congr (congr (congr (congrArg SatVar.varAux (Fin.ext (by dsimp; omega)))
          (Fin.ext (by dsimp; omega))) (Fin.ext (by dsimp; omega))) (Fin.ext (by dsimp; omega)))
          (Fin.ext (by dsimp; omega))
  right_inv n := by
    dsimp only [finToSatVar]
    split_ifs with h1 h2 h3 <;> ext <;> dsimp [satVarToFin] <;> omega

/-- Finite enumeration instance on `SatVar`. -/
instance : Fintype SatVar := Fintype.ofEquiv (Fin 11100) satVarEquiv.symm

/-- There are `11,100` variables in `SatVar`. -/
theorem card_satVar : Fintype.card SatVar = 11100 := by
  rw [Fintype.card_congr satVarEquiv, Fintype.card_fin]

/-- Select the `SatVar` constructor corresponding to square `sq : Fin 3` (`0 = A`, `1 = B`,
`2 = Z`). -/
def varOfSq (sq : Fin 3) (i j k : Fin 10) : SatVar :=
  match sq with
  | ⟨0, _⟩ => .varA i j k
  | ⟨1, _⟩ => .varB i j k
  | ⟨2, _⟩ => .varZ i j k
  | ⟨_ + 3, h⟩ => False.elim (by omega)

/-- Primary variable index in `Fin 11100` for square `sq` (`0 = A`, `1 = B`, `2 = Z`), row `i`,
column `j`, and symbol `k`. -/
def varIdx (sq : Fin 3) (i j k : Fin 10) : Fin 11100 :=
  satVarEquiv (varOfSq sq i j k)

/-- Definitional unfolding of `varIdx`. -/
lemma varIdx_def (sq : Fin 3) (i j k : Fin 10) :
    varIdx sq i j k = satVarEquiv (varOfSq sq i j k) := rfl

/-- Auxiliary Sinz sequential-counter variable index in `Fin 11100`. -/
def auxIdx (sq kind : Fin 3) (p q : Fin 10) (step : Fin 9) : Fin 11100 :=
  satVarEquiv (.varAux sq kind p q step)

/-- Definitional unfolding of `auxIdx`. -/
lemma auxIdx_def (sq kind : Fin 3) (p q : Fin 10) (step : Fin 9) :
    auxIdx sq kind p q step = satVarEquiv (.varAux sq kind p q step) := rfl

/-- Injectivity of `varIdx` across all four coordinates `(sq, i, j, k)`. -/
theorem varIdx_inj {sq₁ sq₂ : Fin 3} {i₁ i₂ j₁ j₂ k₁ k₂ : Fin 10} :
    varIdx sq₁ i₁ j₁ k₁ = varIdx sq₂ i₂ j₂ k₂ ↔
      sq₁ = sq₂ ∧ i₁ = i₂ ∧ j₁ = j₂ ∧ k₁ = k₂ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl, rfl, rfl⟩; rfl⟩
  have hsat := satVarEquiv.injective h
  fin_cases sq₁ <;> fin_cases sq₂ <;> dsimp [varOfSq] at hsat <;> cases hsat <;>
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- Injectivity of `auxIdx` across all five parameters `(sq, kind, p, q, step)`. -/
theorem auxIdx_inj {sq₁ sq₂ kind₁ kind₂ : Fin 3} {p₁ p₂ q₁ q₂ : Fin 10}
    {s₁ s₂ : Fin 9} :
    auxIdx sq₁ kind₁ p₁ q₁ s₁ = auxIdx sq₂ kind₂ p₂ q₂ s₂ ↔
      sq₁ = sq₂ ∧ kind₁ = kind₂ ∧ p₁ = p₂ ∧ q₁ = q₂ ∧ s₁ = s₂ :=
  ⟨fun h ↦ by have hsat := satVarEquiv.injective h; simpa using hsat,
    by rintro ⟨rfl, rfl, rfl, rfl, rfl⟩; rfl⟩

/-- Every auxiliary variable index `auxIdx` is distinct from every primary variable index
`varIdx`. -/
theorem auxIdx_ne_varIdx (sq₁ kind : Fin 3) (p q : Fin 10) (step : Fin 9)
    (sq₂ : Fin 3) (i j k : Fin 10) :
    auxIdx sq₁ kind p q step ≠ varIdx sq₂ i j k := fun h ↦ by
  have hsat := satVarEquiv.injective h
  fin_cases sq₂ <;> dsimp [varOfSq] at hsat <;> cases hsat

/-- Select the `10 × 10` table among `A, B, Z` indexed by `sq : Fin 3`. -/
def sqArr (A B Z : Fin 10 → Fin 10 → Fin 10) : Fin 3 → Fin 10 → Fin 10 → Fin 10
  | ⟨0, _⟩ => A
  | ⟨1, _⟩ => B
  | ⟨2, _⟩ => Z
  | ⟨_ + 3, h⟩ => False.elim (by omega)

/-- Primary variable tuple for exact-one constraint group `(sq, kind, p, q)`. -/
def groupPrimaryVars (sq kind : Fin 3) (p q : Fin 10) : Fin 10 → Fin 11100 :=
  match kind with
  | ⟨0, _⟩ => fun k ↦ varIdx sq p q k
  | ⟨1, _⟩ => fun j ↦ varIdx sq p j q
  | ⟨2, _⟩ => fun i ↦ varIdx sq i p q
  | ⟨_ + 3, h⟩ => False.elim (by omega)

/-- Auxiliary counter variable tuple for exact-one constraint group `(sq, kind, p, q)`. -/
def groupAuxVars (sq kind : Fin 3) (p q : Fin 10) : Fin 9 → Fin 11100 :=
  fun step ↦ auxIdx sq kind p q step

/-- Boolean indicator tuple for exact-one constraint group `(sq, kind, p, q)` on tables
`A, B, Z`. -/
def groupPrimaryVec (A B Z : Fin 10 → Fin 10 → Fin 10) (sq kind : Fin 3)
    (p q : Fin 10) : Fin 10 → Bool :=
  match kind with
  | ⟨0, _⟩ => fun k ↦ decide (sqArr A B Z sq p q = k)
  | ⟨1, _⟩ => fun j ↦ decide (sqArr A B Z sq p j = q)
  | ⟨2, _⟩ => fun i ↦ decide (sqArr A B Z sq i p = q)
  | ⟨_ + 3, h⟩ => False.elim (by omega)

private lemma groupAuxVars_injective (sq kind : Fin 3) (p q : Fin 10) :
    Function.Injective (groupAuxVars sq kind p q) := fun _ _ h ↦ (auxIdx_inj.mp h).2.2.2.2

private lemma groupAuxVars_ne_groupPrimaryVars (sq kind : Fin 3) (p q : Fin 10)
    (step : Fin 9) (t : Fin 10) :
    groupAuxVars sq kind p q step ≠ groupPrimaryVars sq kind p q t := by
  fin_cases kind <;> exact auxIdx_ne_varIdx _ _ _ _ _ _ _ _ _

/-- Encode three `10 × 10` tables `A, B, Z` (and all Sinz sequential counter bits) into a complete
truth assignment `Fin 11100 → Bool`. -/
def encodeAssignment (A B Z : Fin 10 → Fin 10 → Fin 10) (v : Fin 11100) : Bool :=
  match satVarEquiv.symm v with
  | .varA i j k => decide (A i j = k)
  | .varB i j k => decide (B i j = k)
  | .varZ i j k => decide (Z i j = k)
  | .varAux sq kind p q step => sinzCounterBit (groupPrimaryVec A B Z sq kind p q) step

/-- Definitional unfolding of `encodeAssignment`. -/
lemma encodeAssignment_def (A B Z : Fin 10 → Fin 10 → Fin 10) (v : Fin 11100) :
    encodeAssignment A B Z v = match satVarEquiv.symm v with
      | .varA i j k => decide (A i j = k)
      | .varB i j k => decide (B i j = k)
      | .varZ i j k => decide (Z i j = k)
      | .varAux sq kind p q step => sinzCounterBit (groupPrimaryVec A B Z sq kind p q) step := rfl

/-- Evaluating `encodeAssignment A B Z` on primary variable `varIdx sq i j k` returns
`decide (sqArr A B Z sq i j = k)`. -/
@[simp, grind =] lemma encodeAssignment_varIdx (A B Z : Fin 10 → Fin 10 → Fin 10)
    (sq : Fin 3) (i j k : Fin 10) :
    encodeAssignment A B Z (varIdx sq i j k) = decide (sqArr A B Z sq i j = k) := by
  rw [encodeAssignment_def, varIdx_def, satVarEquiv.symm_apply_apply]; fin_cases sq <;> rfl

/-- Evaluating `encodeAssignment A B Z` on `varIdx 0 i j k` returns `decide (A i j = k)`. -/
lemma encodeAssignment_varA (A B Z : Fin 10 → Fin 10 → Fin 10) (i j k : Fin 10) :
    encodeAssignment A B Z (varIdx 0 i j k) = decide (A i j = k) := encodeAssignment_varIdx ..

/-- Evaluating `encodeAssignment A B Z` on `varIdx 1 i j k` returns `decide (B i j = k)`. -/
lemma encodeAssignment_varB (A B Z : Fin 10 → Fin 10 → Fin 10) (i j k : Fin 10) :
    encodeAssignment A B Z (varIdx 1 i j k) = decide (B i j = k) := encodeAssignment_varIdx ..

/-- Evaluating `encodeAssignment A B Z` on `varIdx 2 i j k` returns `decide (Z i j = k)`. -/
lemma encodeAssignment_varZ (A B Z : Fin 10 → Fin 10 → Fin 10) (i j k : Fin 10) :
    encodeAssignment A B Z (varIdx 2 i j k) = decide (Z i j = k) := encodeAssignment_varIdx ..

private lemma encodeAssignment_auxIdx (A B Z : Fin 10 → Fin 10 → Fin 10)
    (sq kind : Fin 3) (p q : Fin 10) (step : Fin 9) :
    encodeAssignment A B Z (auxIdx sq kind p q step) =
      sinzCounterBit (groupPrimaryVec A B Z sq kind p q) step := by
  rw [encodeAssignment_def, auxIdx_def, satVarEquiv.symm_apply_apply]

private lemma encodeAssignment_groupPrimaryVars (A B Z : Fin 10 → Fin 10 → Fin 10)
    (sq kind : Fin 3) (p q t : Fin 10) :
    encodeAssignment A B Z (groupPrimaryVars sq kind p q t) =
      groupPrimaryVec A B Z sq kind p q t := by
  fin_cases kind <;> exact encodeAssignment_varIdx A B Z sq _ _ _

/-- Computable decoder extracting the `10 × 10` entry table for square `sq` (`0 = A`, `1 = B`,
`2 = Z`) from a truth assignment `x : Fin 11100 → Bool`. -/
def decodeSquare (sq : Fin 3) (x : Fin 11100 → Bool) (i j : Fin 10) : Fin 10 :=
  match (List.finRange 10).find? (fun k ↦ x (varIdx sq i j k)) with
  | some k => k
  | none => 0

/-- Definitional unfolding of `decodeSquare`. -/
lemma decodeSquare_def (sq : Fin 3) (x : Fin 11100 → Bool) (i j : Fin 10) :
    decodeSquare sq x i j =
      match (List.finRange 10).find? (fun k ↦ x (varIdx sq i j k)) with
      | some k => k
      | none => 0 := rfl

/-- Decode the primary `(A, B)` pair of `10 × 10` tables from a truth assignment `x`. -/
def decodePair (x : Fin 11100 → Bool) : (Fin 10 → Fin 10 → Fin 10) × (Fin 10 → Fin 10 → Fin 10) :=
  (decodeSquare 0 x, decodeSquare 1 x)

/-- Definitional unfolding of `decodePair`. -/
lemma decodePair_def (x : Fin 11100 → Bool) :
    decodePair x = (decodeSquare 0 x, decodeSquare 1 x) := rfl

private lemma decodeSquare_eq_of_exactOne {sq : Fin 3} {x : Fin 11100 → Bool} {i j k₀ : Fin 10}
    (hk₀ : x (varIdx sq i j k₀) = true) (hamo : IsAtMostOne (fun k ↦ x (varIdx sq i j k))) :
    decodeSquare sq x i j = k₀ := by
  rw [decodeSquare_def]
  cases hfind : (List.finRange 10).find? (fun k ↦ x (varIdx sq i j k)) with
  | none =>
      have hf := (List.find?_eq_none.mp hfind) k₀ (List.mem_finRange k₀)
      rw [hk₀] at hf; exact absurd rfl hf
  | some k => exact hamo k k₀ (List.find?_some (p := fun k ↦ x (varIdx sq i j k)) hfind) hk₀

/-- Under exact-one satisfaction of cell `(i, j)` of square `sq`, `x (varIdx sq i j k) = true` if
and only if `decodeSquare sq x i j = k`. -/
theorem varIdx_eq_true_iff_decodeSquare_of_isExactOne {sq : Fin 3} {x : Fin 11100 → Bool}
    {i j : Fin 10} (hexo : IsExactOne (fun k ↦ x (varIdx sq i j k))) (k : Fin 10) :
    x (varIdx sq i j k) = true ↔ decodeSquare sq x i j = k := by
  obtain ⟨k₀, hk₀, huniq⟩ := hexo
  rw [decodeSquare_eq_of_exactOne hk₀ (fun a b ha hb ↦ (huniq a ha).trans (huniq b hb).symm)]
  exact ⟨fun hk ↦ (huniq k hk).symm, fun heq ↦ heq ▸ hk₀⟩

/-- Decoding `encodeAssignment A B Z` for square `0`, `1`, or `2` recovers `A`, `B`, or `Z`. -/
theorem decodeSquare_encodeAssignment (A B Z : Fin 10 → Fin 10 → Fin 10) (sq : Fin 3) :
    decodeSquare sq (encodeAssignment A B Z) = sqArr A B Z sq := by
  ext i j
  exact congrArg Fin.val (decodeSquare_eq_of_exactOne
    (by rw [encodeAssignment_varIdx, decide_eq_true_eq]) fun k₁ k₂ h₁ h₂ ↦ by
      dsimp only at h₁ h₂; rw [encodeAssignment_varIdx, decide_eq_true_eq] at h₁ h₂
      exact h₁.symm.trans h₂)

/-- Decoding `(A, B)` from `encodeAssignment A B Z` recovers `(A, B)`. -/
theorem decodePair_encodeAssignment (A B Z : Fin 10 → Fin 10 → Fin 10) :
    decodePair (encodeAssignment A B Z) = (A, B) :=
  Prod.ext (decodeSquare_encodeAssignment A B Z 0) (decodeSquare_encodeAssignment A B Z 1)

end SatVariables

/-! ### Section 3.1: Sinz Sequential Counter Latin Square Encoding -/

section LatinSquareEncoding

/-- Primary variable tuple for cell `(i, j)` exact-one constraint on square `sq`. -/
def cellExactOneVars (sq : Fin 3) (i j : Fin 10) : Fin 10 → Fin 11100 :=
  groupPrimaryVars sq 0 i j

/-- Primary variable tuple for row `i`, symbol `k` exact-one constraint on square `sq`. -/
def rowExactOneVars (sq : Fin 3) (i k : Fin 10) : Fin 10 → Fin 11100 :=
  groupPrimaryVars sq 1 i k

/-- Primary variable tuple for column `j`, symbol `k` exact-one constraint on square `sq`. -/
def colExactOneVars (sq : Fin 3) (j k : Fin 10) : Fin 10 → Fin 11100 :=
  groupPrimaryVars sq 2 j k

/-- Sinz sequential-counter exact-one clauses for all `100` groups of constraint family `kind`
(`0 = cell`, `1 = row`, `2 = col`) on square `sq`. -/
def latinGroupClauses (sq kind : Fin 3) : List (Finset (Literal 11100)) :=
  (List.finRange 10).flatMap fun p ↦
    (List.finRange 10).flatMap fun q ↦
      sinzExactOneClauses (groupPrimaryVars sq kind p q) (groupAuxVars sq kind p q)

/-- Sinz sequential-counter CNF clauses enforcing that square `sq` (`0 = A`, `1 = B`, `2 = Z`)
is a Latin square of order `10` (`10,800` clauses of width at most `3`). -/
def latinClauses (sq : Fin 3) : List (Finset (Literal 11100)) :=
  latinGroupClauses sq 0 ++ latinGroupClauses sq 1 ++ latinGroupClauses sq 2

/-- Definitional unfolding of `latinClauses`. -/
lemma latinClauses_def (sq : Fin 3) :
    latinClauses sq = latinGroupClauses sq 0 ++ latinGroupClauses sq 1 ++ latinGroupClauses sq 2 :=
  rfl

private lemma length_flatMap_finRange_const {α : Type*} (n c : ℕ) (f : Fin n → List α)
    (hf : ∀ i, (f i).length = c) : ((List.finRange n).flatMap f).length = n * c := by
  rw [List.length_flatMap, List.map_congr_left fun i _ ↦ hf i, List.map_const',
    List.length_finRange, List.sum_replicate, smul_eq_mul]

private lemma latinGroupClauses_length (sq kind : Fin 3) :
    (latinGroupClauses sq kind).length = 3600 := by
  rw [latinGroupClauses, length_flatMap_finRange_const 10 360]
  intro p
  rw [length_flatMap_finRange_const 10 36]
  intro q
  exact length_sinzExactOneClauses _ _ (by decide)

/-- Each Latin square encoding `latinClauses sq` contains exactly `10,800` clauses (`300` exact-one
groups of `36` clauses each). -/
theorem latinClauses_length (sq : Fin 3) : (latinClauses sq).length = 10800 := by
  rw [latinClauses_def, List.length_append, List.length_append, latinGroupClauses_length,
    latinGroupClauses_length, latinGroupClauses_length]

/-- Every clause in `latinClauses sq` has cardinality at most `3`. -/
theorem card_le_three_of_mem_latinClauses {sq : Fin 3} {C : Finset (Literal 11100)}
    (hC : C ∈ latinClauses sq) : C.card ≤ 3 := by
  simp only [latinClauses_def, latinGroupClauses, List.mem_append, List.mem_flatMap,
    List.mem_finRange, true_and] at hC
  rcases hC with (⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩ <;>
    exact card_le_three_of_mem_sinzExactOneClauses h

private lemma satisfiesCNF_latinGroupClauses_iff (sq kind : Fin 3) (x : Fin 11100 → Bool) :
    SatisfiesCNF (latinGroupClauses sq kind) x ↔
      ∀ p q : Fin 10,
        evalCNF (sinzExactOneClauses (groupPrimaryVars sq kind p q)
          (groupAuxVars sq kind p q)) x = true := by
  simp only [PropositionalLogic.satisfiesCNF_iff, latinGroupClauses, List.mem_flatMap,
    List.mem_finRange, true_and, evalCNF_eq_true_iff]
  exact ⟨fun h p q C hC ↦ h C ⟨p, q, hC⟩, fun h C ⟨p, q, hC⟩ ↦ h p q C hC⟩

/-- Cell-level soundness: if `x` satisfies `latinClauses sq`, then `x (varIdx sq i j k) = true`
if and only if `decodeSquare sq x i j = k`. -/
theorem varIdx_eq_true_iff_decodeSquare_eq {sq : Fin 3} {x : Fin 11100 → Bool}
    (hx : SatisfiesCNF (latinClauses sq) x) (i j k : Fin 10) :
    x (varIdx sq i j k) = true ↔ decodeSquare sq x i j = k := by
  rw [latinClauses_def, satisfiesCNF_append, satisfiesCNF_append] at hx
  have hcell := ((satisfiesCNF_latinGroupClauses_iff sq 0 x).mp hx.1.1) i j
  exact varIdx_eq_true_iff_decodeSquare_of_isExactOne
    (isExactOne_of_evalCNF_sinzExactOneClauses hcell) k

/-- Soundness of `latinClauses sq`: any satisfying assignment `x` decodes to a Latin square of
order `10`. -/
theorem isLatinSquare_decodeSquare {sq : Fin 3} {x : Fin 11100 → Bool}
    (hx : SatisfiesCNF (latinClauses sq) x) :
    IsLatinSquare (decodeSquare sq x) := by
  have hcell := fun i j k ↦ varIdx_eq_true_iff_decodeSquare_eq hx i j k
  rw [latinClauses_def, satisfiesCNF_append, satisfiesCNF_append] at hx
  have hrow := (satisfiesCNF_latinGroupClauses_iff sq 1 x).mp hx.1.2
  have hcol := (satisfiesCNF_latinGroupClauses_iff sq 2 x).mp hx.2
  refine ⟨fun i ↦ (Function.bijective_iff_existsUnique _).mpr fun k ↦ ?_,
      fun j ↦ (Function.bijective_iff_existsUnique _).mpr fun k ↦ ?_⟩
  · obtain ⟨j₀, hj₀, huniq⟩ := isExactOne_of_evalCNF_sinzExactOneClauses (hrow i k)
    exact ⟨j₀, (hcell i j₀ k).mp hj₀, fun j hj ↦ huniq j ((hcell i j k).mpr hj)⟩
  · obtain ⟨i₀, hi₀, huniq⟩ := isExactOne_of_evalCNF_sinzExactOneClauses (hcol j k)
    exact ⟨i₀, (hcell i₀ j k).mp hi₀, fun i hi ↦ huniq i ((hcell i j k).mpr hi)⟩

/-- Extract a bundled `LatinSquare (Fin 10)` from `x` satisfying `latinClauses sq`. -/
def decodeLatinSquare (sq : Fin 3) {x : Fin 11100 → Bool}
    (hx : SatisfiesCNF (latinClauses sq) x) : LatinSquare (Fin 10) where
  toFun := decodeSquare sq x
  row_bijective := (isLatinSquare_decodeSquare hx).1
  col_bijective := (isLatinSquare_decodeSquare hx).2

/-- Evaluating `decodeLatinSquare sq hx` at `(i, j)` equals `decodeSquare sq x i j`. -/
@[simp, grind =] lemma decodeLatinSquare_apply (sq : Fin 3) {x : Fin 11100 → Bool}
    (hx : SatisfiesCNF (latinClauses sq) x) (i j : Fin 10) :
    decodeLatinSquare sq hx i j = decodeSquare sq x i j := rfl

/-- Extract a bundled pair of order-`10` Latin squares from `x` satisfying
`latinClauses 0 ++ latinClauses 1`. -/
def decodeLatinPair {x : Fin 11100 → Bool}
    (hx : SatisfiesCNF (latinClauses 0 ++ latinClauses 1) x) :
    LatinSquare (Fin 10) × LatinSquare (Fin 10) :=
  (decodeLatinSquare 0 (satisfiesCNF_append _ _ _ |>.mp hx).1,
   decodeLatinSquare 1 (satisfiesCNF_append _ _ _ |>.mp hx).2)

/-- Evaluating `decodeLatinPair hx` recovers `decodePair x` on underlying tables. -/
lemma decodeLatinPair_toFun {x : Fin 11100 → Bool}
    (hx : SatisfiesCNF (latinClauses 0 ++ latinClauses 1) x) :
    ((decodeLatinPair hx).1.toFun, (decodeLatinPair hx).2.toFun) = decodePair x := rfl

private lemma isExactOne_groupPrimaryVec_of_isLatinSquare (A B Z : LatinSquare (Fin 10))
    (sq kind : Fin 3) (p q : Fin 10) :
    IsExactOne (groupPrimaryVec A B Z sq kind p q) := by
  let L : LatinSquare (Fin 10) := match sq with
    | ⟨0, _⟩ => A
    | ⟨1, _⟩ => B
    | ⟨2, _⟩ => Z
    | ⟨_ + 3, h⟩ => False.elim (by omega)
  have hsq : sqArr A B Z sq = L := by fin_cases sq <;> rfl
  fin_cases kind <;> dsimp [groupPrimaryVec] <;> rw [hsq]
  · exact ⟨L p q, by simp, fun k hk ↦ by simp only [decide_eq_true_eq] at hk; exact hk.symm⟩
  · obtain ⟨j₀, hj₀, huniq⟩ := (L.row_bijective p).existsUnique q
    exact ⟨j₀, by simpa using hj₀, fun j hj ↦ huniq j (by simpa using hj)⟩
  · obtain ⟨i₀, hi₀, huniq⟩ := (L.col_bijective p).existsUnique q
    exact ⟨i₀, by simpa using hi₀, fun i hi ↦ huniq i (by simpa using hi)⟩

/-- Completeness of `latinClauses sq`: for any three Latin squares `A, B, Z`,
`encodeAssignment A B Z` satisfies `latinClauses 0`, `latinClauses 1`, and `latinClauses 2`. -/
theorem satisfiesCNF_latinClauses_encodeAssignment (A B Z : LatinSquare (Fin 10)) (sq : Fin 3) :
    SatisfiesCNF (latinClauses sq) (encodeAssignment A B Z) := by
  rw [latinClauses_def, satisfiesCNF_append, satisfiesCNF_append]
  have hgrp : ∀ kind : Fin 3,
      SatisfiesCNF (latinGroupClauses sq kind) (encodeAssignment A B Z) := by
    intro kind
    rw [satisfiesCNF_latinGroupClauses_iff]
    intro p q
    let vars := groupPrimaryVars sq kind p q
    let aux := groupAuxVars sq kind p q
    have hexo : IsExactOne (fun t ↦ encodeAssignment A B Z (vars t)) := by
      have hfun : (fun t ↦ encodeAssignment A B Z (vars t)) = groupPrimaryVec A B Z sq kind p q :=
        funext (encodeAssignment_groupPrimaryVars A B Z sq kind p q)
      rw [hfun]
      exact isExactOne_groupPrimaryVec_of_isLatinSquare A B Z sq kind p q
    have hext := evalCNF_sinzExactOneClauses_sinzExtendAssignment
      (groupAuxVars_injective sq kind p q) (groupAuxVars_ne_groupPrimaryVars sq kind p q) hexo
    refine (evalCNF_congr fun C hC l hl ↦ ?_).trans hext
    have hmem := BooleanFunction.var_mem_of_mem_sinzExactOneClauses hC hl
    rcases hmem with ⟨t, ht⟩ | ⟨step, hstep⟩
    · rw [← ht, sinzExtendAssignment_vars (groupAuxVars_ne_groupPrimaryVars sq kind p q)]
    · rw [← hstep, sinzExtendAssignment_aux (groupAuxVars_injective sq kind p q)]
      change encodeAssignment A B Z (auxIdx sq kind p q step) = _
      rw [encodeAssignment_auxIdx]
      congr 1
      exact (funext (encodeAssignment_groupPrimaryVars A B Z sq kind p q)).symm
  exact ⟨⟨hgrp 0, hgrp 1⟩, hgrp 2⟩

end LatinSquareEncoding

/-! ### Section 3.2: Direct and Mann Composition Orthogonality Encodings -/

section OrthogonalityEncoding

/-- Direct $O(n^6)$ orthogonality clauses `¬A_{ijk} ∨ ¬A_{i'j'k} ∨ ¬B_{ijl} ∨ ¬B_{i'j'l}` for
`i ≠ i'`. -/
def orthoDirectClauses : List (Finset (Literal 11100)) :=
  (List.finRange 10).flatMap fun i ↦ (List.finRange 10).flatMap fun j ↦
    (List.finRange 10).flatMap fun i' ↦ if i ≠ i' then
      (List.finRange 10).flatMap fun j' ↦ (List.finRange 10).flatMap fun k ↦
        (List.finRange 10).map fun l ↦
          {Literal.mk (varIdx 0 i j k) false, Literal.mk (varIdx 0 i' j' k) false,
            Literal.mk (varIdx 1 i j l) false, Literal.mk (varIdx 1 i' j' l) false}
    else []

private lemma mem_orthoDirectClauses_iff {C : Finset (Literal 11100)} :
    C ∈ orthoDirectClauses ↔ ∃ i j i' j' k l : Fin 10, i ≠ i' ∧
      C = {Literal.mk (varIdx 0 i j k) false, Literal.mk (varIdx 0 i' j' k) false,
        Literal.mk (varIdx 1 i j l) false, Literal.mk (varIdx 1 i' j' l) false} := by
  simp only [orthoDirectClauses, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, j, i', hmem⟩
    split_ifs at hmem with hne
    · simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hmem
      obtain ⟨j', k, l, rfl⟩ := hmem; exact ⟨i, j, i', j', k, l, hne, rfl⟩
    · exact nomatch hmem
  · rintro ⟨i, j, i', j', k, l, hne, rfl⟩
    refine ⟨i, j, i', ?_⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hne h)]
    simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]; exact ⟨j', k, l, rfl⟩

private lemma evalClause_quad_false {u₁ u₂ u₃ u₄ : Fin 11100} {x : Fin 11100 → Bool} :
    evalClause {Literal.mk u₁ false, Literal.mk u₂ false, Literal.mk u₃ false,
      Literal.mk u₄ false} x = true ↔
      ¬ (x u₁ = true ∧ x u₂ = true ∧ x u₃ = true ∧ x u₄ = true) := by
  rw [evalClause_insert, evalClause_triple]
  simp only [Literal.eval_mk_false, Bool.or_eq_true, Bool.not_eq_true']
  cases x u₁ <;> cases x u₂ <;> cases x u₃ <;> cases x u₄ <;> decide

private lemma evalClause_imp2 {u v w : Fin 11100} {x : Fin 11100 → Bool} :
    evalClause {Literal.mk u false, Literal.mk v false, Literal.mk w true} x = true ↔
      (x u = true → x v = true → x w = true) := by
  rw [evalClause_triple, Literal.eval_mk_false, Literal.eval_mk_false, Literal.eval_mk_true]
  cases x u <;> cases x v <;> cases x w <;> decide

private lemma evalClause_imp3 {u₁ u₂ u₃ v : Fin 11100} {x : Fin 11100 → Bool} :
    evalClause {Literal.mk u₁ false, Literal.mk u₂ false, Literal.mk u₃ false,
      Literal.mk v false} x = true ↔
      (x u₁ = true → x u₂ = true → x u₃ = true → ¬ (x v = true)) := by
  rw [evalClause_quad_false]; tauto

/-- Equivalence of the direct $O(n^6)$ orthogonality encoding `orthoDirectClauses` with
`A.Orthogonal B` for any assignment `x` satisfying `latinClauses 0 ++ latinClauses 1`. -/
theorem satisfiesCNF_orthoDirectClauses_iff {x : Fin 11100 → Bool}
    (hx : SatisfiesCNF (latinClauses 0 ++ latinClauses 1) x) :
    SatisfiesCNF orthoDirectClauses x ↔
      (decodeLatinPair hx).1.Orthogonal (decodeLatinPair hx).2 := by
  have hx0 := (satisfiesCNF_append _ _ _ |>.mp hx).1
  have hx1 := (satisfiesCNF_append _ _ _ |>.mp hx).2
  have hA := fun i j k ↦ varIdx_eq_true_iff_decodeSquare_eq hx0 i j k
  have hB := fun i j k ↦ varIdx_eq_true_iff_decodeSquare_eq hx1 i j k
  let A := (decodeLatinPair hx).1; let B := (decodeLatinPair hx).2
  change SatisfiesCNF orthoDirectClauses x ↔ A.Orthogonal B
  rw [PropositionalLogic.satisfiesCNF_iff, LatinSquare.orthogonal_iff_injective]
  constructor
  · rintro h ⟨i, j⟩ ⟨i', j'⟩ hp
    obtain ⟨hpA, hpB⟩ := Prod.mk.inj hp
    by_cases hii' : i = i'
    · subst hii'; exact Prod.ext rfl (A.row_injective i hpA)
    · exfalso
      apply evalClause_quad_false.mp (h _ (mem_orthoDirectClauses_iff.mpr
        ⟨i, j, i', j', A i j, B i j, hii', rfl⟩))
      exact ⟨(hA i j _).mpr rfl, (hA i' j' _).mpr hpA.symm,
        (hB i j _).mpr rfl, (hB i' j' _).mpr hpB.symm⟩
  · intro horth C hC
    obtain ⟨i, j, i', j', k, l, hii', rfl⟩ := mem_orthoDirectClauses_iff.mp hC
    rw [evalClause_quad_false]; rintro ⟨h1, h2, h3, h4⟩
    exact hii' (congrArg Prod.fst (@horth (i, j) (i', j') (Prod.ext
      (((hA i j k).mp h1).trans ((hA i' j' k).mp h2).symm)
      (((hB i j l).mp h3).trans ((hB i' j' l).mp h4).symm))))

/-- Generic ternary clause builder `(u ∧ v) → w` over `(i, j, k, l) : Fin 10`. -/
def compTripleClauses (u v w : Fin 10 → Fin 10 → Fin 10 → Fin 10 → Fin 11100) :
    List (Finset (Literal 11100)) :=
  (List.finRange 10).flatMap fun i ↦ (List.finRange 10).flatMap fun j ↦
    (List.finRange 10).flatMap fun k ↦ (List.finRange 10).map fun l ↦
      {Literal.mk (u i j k l) false, Literal.mk (v i j k l) false, Literal.mk (w i j k l) true}

private lemma satisfiesCNF_compTripleClauses_iff {x : Fin 11100 → Bool}
    {u v w : Fin 10 → Fin 10 → Fin 10 → Fin 10 → Fin 11100}
    {Pu Pv Pw : Fin 10 → Fin 10 → Fin 10 → Fin 10 → Prop}
    (hu : ∀ i j k l, x (u i j k l) = true ↔ Pu i j k l)
    (hv : ∀ i j k l, x (v i j k l) = true ↔ Pv i j k l)
    (hw : ∀ i j k l, x (w i j k l) = true ↔ Pw i j k l) :
    SatisfiesCNF (compTripleClauses u v w) x ↔
      ∀ i j k l : Fin 10, Pu i j k l → Pv i j k l → Pw i j k l := by
  simp only [PropositionalLogic.satisfiesCNF_iff, compTripleClauses, List.mem_flatMap,
    List.mem_map, List.mem_finRange, true_and]
  constructor
  · intro h i j k l ha hb
    have hc := h {Literal.mk (u i j k l) false, Literal.mk (v i j k l) false,
      Literal.mk (w i j k l) true} ⟨i, j, k, l, rfl⟩
    rw [evalClause_imp2, hu, hv, hw] at hc; exact hc ha hb
  · rintro h C ⟨i, j, k, l, rfl⟩
    rw [evalClause_imp2, hu, hv, hw]; exact h i j k l

/-- Forward Mann composition clauses `(A_{ijk} ∧ B_{ijl}) → Z_{ilk}` (`10,000` ternary clauses).
-/
def orthoCompClauses : List (Finset (Literal 11100)) :=
  compTripleClauses (fun i j k _ ↦ varIdx 0 i j k) (fun i j _ l ↦ varIdx 1 i j l)
    (fun i _ k l ↦ varIdx 2 i l k)

/-- Redundant left-propagation clauses `(Z_{ilk} ∧ B_{ijl}) → A_{ijk}` (`10,000` ternary clauses).
-/
def orthoRedundantLeftClauses : List (Finset (Literal 11100)) :=
  compTripleClauses (fun i _ k l ↦ varIdx 2 i l k) (fun i j _ l ↦ varIdx 1 i j l)
    (fun i j k _ ↦ varIdx 0 i j k)

/-- Redundant right-propagation clauses `(Z_{ilk} ∧ A_{ijk}) → B_{ijl}` (`10,000` ternary clauses).
-/
def orthoRedundantRightClauses : List (Finset (Literal 11100)) :=
  compTripleClauses (fun i _ k l ↦ varIdx 2 i l k) (fun i j k _ ↦ varIdx 0 i j k)
    (fun i j _ l ↦ varIdx 1 i j l)

/-- Complete Mann composition orthogonality CNF (`30,000` ternary clauses). -/
def orthoClauses : List (Finset (Literal 11100)) :=
  orthoCompClauses ++ orthoRedundantLeftClauses ++ orthoRedundantRightClauses

private lemma satisfiesCNF_orthoCompClauses_iff {x : Fin 11100 → Bool}
    (hx0 : SatisfiesCNF (latinClauses 0) x) (hx1 : SatisfiesCNF (latinClauses 1) x)
    (hx2 : SatisfiesCNF (latinClauses 2) x) :
    SatisfiesCNF orthoCompClauses x ↔
      ∀ i j : Fin 10, decodeSquare 2 x i (decodeSquare 1 x i j) = decodeSquare 0 x i j := by
  let A := decodeLatinSquare 0 hx0
  let B := decodeLatinSquare 1 hx1
  let Z := decodeLatinSquare 2 hx2
  change SatisfiesCNF orthoCompClauses x ↔ ∀ i j : Fin 10, Z i (B i j) = A i j
  rw [orthoCompClauses, LatinSquare.forall_rowComp_eq_iff_imp (L₁ := A) (L₂ := B) (Z := Z)]
  exact satisfiesCNF_compTripleClauses_iff
    (fun i j k _ ↦ varIdx_eq_true_iff_decodeSquare_eq hx0 i j k)
    (fun i j _ l ↦ varIdx_eq_true_iff_decodeSquare_eq hx1 i j l)
    (fun i _ k l ↦ varIdx_eq_true_iff_decodeSquare_eq hx2 i l k)

private lemma satisfiesCNF_orthoRedundantLeft_iff {x : Fin 11100 → Bool}
    (hx0 : SatisfiesCNF (latinClauses 0) x) (hx1 : SatisfiesCNF (latinClauses 1) x)
    (hx2 : SatisfiesCNF (latinClauses 2) x) :
    SatisfiesCNF orthoRedundantLeftClauses x ↔ ∀ i j k l : Fin 10,
      decodeSquare 2 x i l = k → decodeSquare 1 x i j = l → decodeSquare 0 x i j = k := by
  rw [orthoRedundantLeftClauses]
  exact satisfiesCNF_compTripleClauses_iff
    (fun i _ k l ↦ varIdx_eq_true_iff_decodeSquare_eq hx2 i l k)
    (fun i j _ l ↦ varIdx_eq_true_iff_decodeSquare_eq hx1 i j l)
    (fun i j k _ ↦ varIdx_eq_true_iff_decodeSquare_eq hx0 i j k)

private lemma satisfiesCNF_orthoRedundantRight_iff {x : Fin 11100 → Bool}
    (hx0 : SatisfiesCNF (latinClauses 0) x) (hx1 : SatisfiesCNF (latinClauses 1) x)
    (hx2 : SatisfiesCNF (latinClauses 2) x) :
    SatisfiesCNF orthoRedundantRightClauses x ↔ ∀ i j k l : Fin 10,
      decodeSquare 2 x i l = k → decodeSquare 0 x i j = k → decodeSquare 1 x i j = l := by
  rw [orthoRedundantRightClauses]
  exact satisfiesCNF_compTripleClauses_iff
    (fun i _ k l ↦ varIdx_eq_true_iff_decodeSquare_eq hx2 i l k)
    (fun i j k _ ↦ varIdx_eq_true_iff_decodeSquare_eq hx0 i j k)
    (fun i j _ l ↦ varIdx_eq_true_iff_decodeSquare_eq hx1 i j l)

/-- Under Latin square satisfaction on `A, B, Z`, `orthoCompClauses` automatically implies both
redundant propagation clause families `orthoRedundantLeftClauses` and
`orthoRedundantRightClauses`. -/
theorem orthoCompClauses_implies_redundant {x : Fin 11100 → Bool}
    (hx0 : SatisfiesCNF (latinClauses 0) x) (hx1 : SatisfiesCNF (latinClauses 1) x)
    (hx2 : SatisfiesCNF (latinClauses 2) x) (hcomp : SatisfiesCNF orthoCompClauses x) :
    SatisfiesCNF orthoRedundantLeftClauses x ∧ SatisfiesCNF orthoRedundantRightClauses x := by
  have himp := (LatinSquare.forall_rowComp_eq_iff_imp (L₁ := decodeLatinSquare 0 hx0)
    (L₂ := decodeLatinSquare 1 hx1) (Z := decodeLatinSquare 2 hx2)).mp
    ((satisfiesCNF_orthoCompClauses_iff hx0 hx1 hx2).mp hcomp)
  exact ⟨(satisfiesCNF_orthoRedundantLeft_iff hx0 hx1 hx2).mpr
      (LatinSquare.imp_of_forall_rowComp_eq_left himp),
    (satisfiesCNF_orthoRedundantRight_iff hx0 hx1 hx2).mpr
      (LatinSquare.imp_of_forall_rowComp_eq_right himp)⟩

/-- Soundness of the composition orthogonality encoding: satisfying
`latinClauses 0 ++ latinClauses 1 ++ latinClauses 2 ++ orthoCompClauses` forces `A.Orthogonal B`
and identifies `Z` with `LatinSquare.composeInv hAB`. -/
theorem orthogonal_and_composeInv_of_orthoCompClauses {x : Fin 11100 → Bool}
    (hx0 : SatisfiesCNF (latinClauses 0) x) (hx1 : SatisfiesCNF (latinClauses 1) x)
    (hx2 : SatisfiesCNF (latinClauses 2) x) (hcomp : SatisfiesCNF orthoCompClauses x) :
    ∃ hAB : (decodeLatinSquare 0 hx0).Orthogonal (decodeLatinSquare 1 hx1),
      decodeLatinSquare 2 hx2 = LatinSquare.composeInv hAB := by
  have hrow := (satisfiesCNF_orthoCompClauses_iff hx0 hx1 hx2).mp hcomp
  have hAB : (decodeLatinSquare 0 hx0).Orthogonal (decodeLatinSquare 1 hx1) :=
    LatinSquare.orthogonal_iff_exists_latinSquare_rowComp_eq.mpr ⟨decodeLatinSquare 2 hx2, hrow⟩
  exact ⟨hAB, (LatinSquare.eq_composeInv_iff_forall_rowComp_eq hAB).mpr hrow⟩

/-- Completeness of `orthoClauses`: for any orthogonal pair `hAB : A.Orthogonal B`,
`encodeAssignment A B (LatinSquare.composeInv hAB)` satisfies `orthoClauses`. -/
theorem satisfiesCNF_orthoClauses_encodeAssignment {A B : LatinSquare (Fin 10)}
    (hAB : A.Orthogonal B) :
    SatisfiesCNF orthoClauses (encodeAssignment A B (LatinSquare.composeInv hAB)) := by
  let Z := LatinSquare.composeInv hAB; let x := encodeAssignment A B Z
  have hx0 := satisfiesCNF_latinClauses_encodeAssignment A B Z 0
  have hx1 := satisfiesCNF_latinClauses_encodeAssignment A B Z 1
  have hx2 := satisfiesCNF_latinClauses_encodeAssignment A B Z 2
  have hcomp := (satisfiesCNF_orthoCompClauses_iff hx0 hx1 hx2).mpr fun i j ↦ by
    rw [decodeSquare_encodeAssignment A B Z 0, decodeSquare_encodeAssignment A B Z 1,
      decodeSquare_encodeAssignment A B Z 2]; exact LatinSquare.composeInv_apply_right hAB i j
  have hred := orthoCompClauses_implies_redundant hx0 hx1 hx2 hcomp
  rw [orthoClauses, satisfiesCNF_append, satisfiesCNF_append]
  exact ⟨⟨hcomp, hred.1⟩, hred.2⟩

end OrthogonalityEncoding

/-! ### Section 3.3: Contrapositive Two-Relation CNF Encoding -/

section RelationEncoding

private lemma evalClause_pair_false {u v : Fin 11100} {x : Fin 11100 → Bool} :
    evalClause {Literal.mk u false, Literal.mk v false} x = true ↔
      ¬ (x u = true ∧ x v = true) := by
  rw [evalClause_pair, Literal.eval_mk_false, Literal.eval_mk_false]
  cases x u <;> cases x v <;> decide

/-- Contrapositive two-relation CNF clauses `¬A_{ijs} ∨ ¬B_{ijt}` over all `0 ≤ i, j, s, t < 10`
with `rcCode c i j ≠ stCode c s t`. -/
def relationClauses (c : TwoRelCase) : List (Finset (Literal 11100)) :=
  (List.finRange 10).flatMap fun i ↦ (List.finRange 10).flatMap fun j ↦
    (List.finRange 10).flatMap fun s ↦ (List.finRange 10).flatMap fun t ↦
      if rcCode c i j ≠ stCode c s t then
        [{Literal.mk (varIdx 0 i j s) false, Literal.mk (varIdx 1 i j t) false}]
      else []

private lemma mem_relationClauses_iff (c : TwoRelCase) {C : Finset (Literal 11100)} :
    C ∈ relationClauses c ↔ ∃ i j s t : Fin 10, rcCode c i j ≠ stCode c s t ∧
      C = {Literal.mk (varIdx 0 i j s) false, Literal.mk (varIdx 1 i j t) false} := by
  simp only [relationClauses, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, j, s, t, hmem⟩
    split_ifs at hmem with hne
    · simp only [List.mem_singleton] at hmem; exact ⟨i, j, s, t, hne, hmem⟩
    · exact nomatch hmem
  · rintro ⟨i, j, s, t, hne, rfl⟩
    refine ⟨i, j, s, t, ?_⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hne h)]; exact List.mem_singleton_self _

/-- Under Latin square satisfaction on `A` and `B`, `relationClauses c` holds if and only if
`rcCode c i j = stCode c (A i j) (B i j)` at every cell `(i, j)`. -/
theorem satisfiesCNF_relationClauses_iff {c : TwoRelCase} {x : Fin 11100 → Bool}
    (hx : SatisfiesCNF (latinClauses 0 ++ latinClauses 1) x) :
    SatisfiesCNF (relationClauses c) x ↔
      ∀ i j : Fin 10, rcCode c i j = stCode c (decodeSquare 0 x i j) (decodeSquare 1 x i j) := by
  have hx0 := (satisfiesCNF_append _ _ _ |>.mp hx).1
  have hx1 := (satisfiesCNF_append _ _ _ |>.mp hx).2
  have hA := fun i j k ↦ varIdx_eq_true_iff_decodeSquare_eq hx0 i j k
  have hB := fun i j k ↦ varIdx_eq_true_iff_decodeSquare_eq hx1 i j k
  rw [PropositionalLogic.satisfiesCNF_iff]
  refine ⟨fun h i j ↦ ?_, fun hrc C hC ↦ ?_⟩
  · by_contra hne
    exact (evalClause_pair_false.mp (h _ ((mem_relationClauses_iff c).mpr
      ⟨i, j, decodeSquare 0 x i j, decodeSquare 1 x i j, hne, rfl⟩)))
      ⟨(hA i j _).mpr rfl, (hB i j _).mpr rfl⟩
  · obtain ⟨i, j, s, t, hne, rfl⟩ := (mem_relationClauses_iff c).mp hC
    rw [evalClause_pair_false, hA, hB]; rintro ⟨rfl, rfl⟩; exact hne (hrc i j)

/-- Equivalence between `relationClauses c` and `IsCaseMOLS c` once orthogonality holds. -/
theorem satisfiesCNF_relationClauses_iff_isCaseMOLS {c : TwoRelCase} {x : Fin 11100 → Bool}
    (hx : SatisfiesCNF (latinClauses 0 ++ latinClauses 1) x)
    (hAB : (decodeLatinPair hx).1.Orthogonal (decodeLatinPair hx).2) :
    SatisfiesCNF (relationClauses c) x ↔
      IsCaseMOLS c (decodeLatinPair hx).1 (decodeLatinPair hx).2 := by
  rw [satisfiesCNF_relationClauses_iff hx, isCaseMOLS_iff_rc_eq_st c hAB]
  rfl

end RelationEncoding

/-! ### Section 3.4: Symmetry Breaking, Full Encoding, Soundness, and Completeness -/

section SymmetryBreakingAndFullEncoding

private lemma codeOf_mono (c : TwoRelCase) (p : Fin 4) {a b : Fin 10} (hab : a ≤ b) :
    c.codeOf p a ≤ c.codeOf p b := by
  change (c.codeOf p a).1 ≤ (c.codeOf p b).1
  rw [TwoRelCase.codeOf_def, TwoRelCase.codeOf_def]
  dsimp only
  split_ifs <;> omega

private lemma mono_on_same_codeOf (c : TwoRelCase) (p : Fin 4) (f : Fin 10 → Fin 10)
    (hstep : ∀ r : Fin 9, c.codeOf p r.castSucc = c.codeOf p r.succ → f r.castSucc ≤ f r.succ) :
    ∀ {a b : Fin 10}, a ≤ b → c.codeOf p a = c.codeOf p b → f a ≤ f b := by
  have hdiff : ∀ d : ℕ, ∀ a b : Fin 10, b.1 = a.1 + d → c.codeOf p a = c.codeOf p b →
      f a ≤ f b := by
    intro d
    induction d with
    | zero =>
        intro a b hba _
        obtain rfl : a = b := Fin.ext (by omega)
        exact le_rfl
    | succ d ih =>
        intro a b hba hcls
        let m : Fin 9 := ⟨a.1 + d, by omega⟩
        have hm1 : a ≤ m.castSucc := Fin.mk_le_mk.mpr (by dsimp [m]; omega)
        have hm2 : m.castSucc ≤ b := Fin.mk_le_mk.mpr (by dsimp [m]; omega)
        have hcm : c.codeOf p m.castSucc = c.codeOf p a :=
          le_antisymm (hcls ▸ codeOf_mono c p hm2) (codeOf_mono c p hm1)
        have hm_succ : m.succ = b := Fin.ext (by dsimp [m]; omega)
        have hstep' : f m.castSucc ≤ f b := by
          rw [← hm_succ]
          exact hstep m (hcm.trans (by rw [hm_succ]; exact hcls))
        exact (ih a m.castSucc rfl hcm.symm).trans hstep'
  intro a b hab hcls
  exact hdiff (b.1 - a.1) a b (by omega) hcls

private lemma rcCode_zero_zero (c : TwoRelCase) : rcCode c 0 0 = 0 := by
  cases c <;> decide

private lemma fin4_cases (u : Fin 4) : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by
  fin_cases u <;> decide

private lemma stCode_eq_zero_iff_aux (c : TwoRelCase) (s t : Fin 10) :
    stCode c s t = 0 ↔ symAClassCode c s = symBClassCode c t := by
  rw [stCode_def, symAClassCode_apply, symBClassCode_apply]
  simp only [TwoRelCase.inRel1_def, TwoRelCase.inRel2_def]
  rcases fin4_cases (c.codeOf 2 s) with h | h | h | h <;>
    rcases fin4_cases (c.codeOf 3 t) with g | g | g | g <;> simp only [h, g] <;> decide

/-- Clauses `v₁ k → ¬v₂ l` for `0 ≤ l < k < 10`, enforcing `f₁ ≤ f₂`. -/
def pairLtDisjClauses (v₁ v₂ : Fin 10 → Fin 11100) : List (Finset (Literal 11100)) :=
  (List.finRange 10).flatMap fun k ↦
    (List.finRange 10).flatMap fun l ↦
      if l < k then [{Literal.mk (v₁ k) false, Literal.mk (v₂ l) false}] else []

private lemma satisfiesCNF_pairLtDisjClauses_iff {x : Fin 11100 → Bool}
    {v₁ v₂ : Fin 10 → Fin 11100} {val₁ val₂ : Fin 10}
    (hv₁ : ∀ k, x (v₁ k) = true ↔ val₁ = k) (hv₂ : ∀ l, x (v₂ l) = true ↔ val₂ = l) :
    SatisfiesCNF (pairLtDisjClauses v₁ v₂) x ↔ val₁ ≤ val₂ := by
  simp only [PropositionalLogic.satisfiesCNF_iff, pairLtDisjClauses, List.mem_flatMap,
    List.mem_finRange, true_and]
  refine ⟨fun h ↦ by_contra fun hnot ↦ ?_, fun hle C ⟨k, l, hC⟩ ↦ ?_⟩
  · have hc := h _ ⟨val₁, val₂, by
      rw [ite_eq_left_iff.mpr (fun h' ↦ absurd (lt_of_not_ge hnot) h')]
      exact List.mem_singleton_self _⟩
    rw [evalClause_pair_false, hv₁, hv₂] at hc; exact hc ⟨rfl, rfl⟩
  · split_ifs at hC with hlk
    · rw [List.mem_singleton] at hC; subst hC; rw [evalClause_pair_false, hv₁, hv₂]
      rintro ⟨rfl, rfl⟩; exact absurd hlk (not_lt_of_ge hle)
    · exact nomatch hC

/-- Clauses `(u₁ m ∧ u₂ m ∧ v₁ k) → ¬v₂ l` for `m, k, l < 10` satisfying `rel l k`, enforcing
`a₁ = a₂ → rel'`. -/
def tieRelClauses (rel : Fin 10 → Fin 10 → Prop) [DecidableRel rel]
    (u₁ u₂ v₁ v₂ : Fin 10 → Fin 11100) : List (Finset (Literal 11100)) :=
  (List.finRange 10).flatMap fun m ↦ (List.finRange 10).flatMap fun k ↦
    (List.finRange 10).flatMap fun l ↦ if rel l k then
      [{Literal.mk (u₁ m) false, Literal.mk (u₂ m) false,
        Literal.mk (v₁ k) false, Literal.mk (v₂ l) false}] else []

private lemma satisfiesCNF_tieRelClauses_iff {x : Fin 11100 → Bool}
    {rel : Fin 10 → Fin 10 → Prop} [DecidableRel rel]
    {u₁ u₂ v₁ v₂ : Fin 10 → Fin 11100} {ua₁ ua₂ va₁ va₂ : Fin 10}
    (hu₁ : ∀ m, x (u₁ m) = true ↔ ua₁ = m) (hu₂ : ∀ m, x (u₂ m) = true ↔ ua₂ = m)
    (hv₁ : ∀ k, x (v₁ k) = true ↔ va₁ = k) (hv₂ : ∀ l, x (v₂ l) = true ↔ va₂ = l) :
    SatisfiesCNF (tieRelClauses rel u₁ u₂ v₁ v₂) x ↔ (ua₁ = ua₂ → ¬ rel va₂ va₁) := by
  simp only [PropositionalLogic.satisfiesCNF_iff, tieRelClauses, List.mem_flatMap,
    List.mem_finRange, true_and]
  refine ⟨fun h heq hrel ↦ ?_, fun himp C ⟨m, k, l, hC⟩ ↦ ?_⟩
  · have hc := h _ ⟨ua₁, va₁, va₂,
      by rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hrel h')]; exact List.mem_singleton_self _⟩
    rw [evalClause_imp3, hu₁, hu₂, hv₁, hv₂] at hc; exact hc rfl heq.symm rfl rfl
  · split_ifs at hC with hrel
    · rw [List.mem_singleton] at hC; subst hC; rw [evalClause_imp3, hu₁, hu₂, hv₁, hv₂]
      rintro rfl heq rfl h2; have hnot := himp heq.symm; rw [h2] at hnot; exact hnot hrel
    · exact nomatch hC

/-- Adjacent-index value-sorting clauses `v r k → ¬v (r + 1) l` for `l < k` when `r, r + 1` share
the same `code` class. -/
def adjValOrderClauses (code : Fin 10 → Fin 4) (v : Fin 10 → Fin 10 → Fin 11100) :
    List (Finset (Literal 11100)) :=
  (List.finRange 9).flatMap fun r ↦
    if code r.castSucc = code r.succ then pairLtDisjClauses (v r.castSucc) (v r.succ) else []

private lemma satisfiesCNF_adjValOrderClauses_iff (c : TwoRelCase) (p : Fin 4)
    {x : Fin 11100 → Bool} {v : Fin 10 → Fin 10 → Fin 11100} {f : Fin 10 → Fin 10}
    (hf_inj : Function.Injective f) (hv : ∀ r k, x (v r k) = true ↔ f r = k) :
    SatisfiesCNF (adjValOrderClauses (fun r ↦ c.codeOf p r) v) x ↔
      ∀ r r' : Fin 10, r < r' → c.codeOf p r = c.codeOf p r' → f r < f r' := by
  have hstep_iff : SatisfiesCNF (adjValOrderClauses (fun r ↦ c.codeOf p r) v) x ↔
      ∀ r : Fin 9, c.codeOf p r.castSucc = c.codeOf p r.succ → f r.castSucc ≤ f r.succ := by
    simp only [PropositionalLogic.satisfiesCNF_iff, adjValOrderClauses, List.mem_flatMap,
      List.mem_finRange, true_and]
    refine ⟨fun h r hr ↦ ?_, fun hle C ⟨r, hC⟩ ↦ ?_⟩
    · rw [← satisfiesCNF_pairLtDisjClauses_iff (hv r.castSucc) (hv r.succ),
        PropositionalLogic.satisfiesCNF_iff]
      exact fun C hC ↦ h C ⟨r, by rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hr h')]; exact hC⟩
    · split_ifs at hC with hr
      · exact (satisfiesCNF_pairLtDisjClauses_iff (hv r.castSucc) (hv r.succ)).mpr (hle r hr) C hC
      · exact nomatch hC
  rw [hstep_iff]
  exact ⟨fun hs r r' h hcls ↦ lt_of_le_of_ne (mono_on_same_codeOf c p f hs (le_of_lt h) hcls)
      (hf_inj.ne (ne_of_lt h)),
    fun hlt r hr ↦ le_of_lt (hlt r.castSucc r.succ Fin.castSucc_lt_succ hr)⟩

/-- Adjacent-symbol position-sorting clauses `v i s → ¬v i' (s + 1)` for `i' < i` when `s, s + 1`
share the same `code` class. -/
def adjSymOrderClauses (code : Fin 10 → Fin 4) (v : Fin 10 → Fin 10 → Fin 11100) :
    List (Finset (Literal 11100)) :=
  (List.finRange 9).flatMap fun s ↦ if code s.castSucc = code s.succ then
    (List.finRange 10).flatMap fun i ↦ (List.finRange 10).flatMap fun i' ↦
      if i' < i then [{Literal.mk (v i s.castSucc) false, Literal.mk (v i' s.succ) false}] else []
  else []

private lemma satisfiesCNF_adjSymOrderClauses_iff (c : TwoRelCase) (p : Fin 4)
    {x : Fin 11100 → Bool} {v : Fin 10 → Fin 10 → Fin 11100} {L : LatinSquare (Fin 10)}
    (hv : ∀ i s, x (v i s) = true ↔ L i 0 = s) :
    SatisfiesCNF (adjSymOrderClauses (fun s ↦ c.codeOf p s) v) x ↔
      ∀ i i' : Fin 10, i < i' → c.codeOf p (L i 0) = c.codeOf p (L i' 0) → L i 0 < L i' 0 := by
  have hstep_iff : SatisfiesCNF (adjSymOrderClauses (fun s ↦ c.codeOf p s) v) x ↔
      ∀ s : Fin 9, c.codeOf p s.castSucc = c.codeOf p s.succ →
        L.rdiv s.castSucc 0 ≤ L.rdiv s.succ 0 := by
    simp only [PropositionalLogic.satisfiesCNF_iff, adjSymOrderClauses, List.mem_flatMap,
      List.mem_finRange, true_and]
    refine ⟨fun h s hs ↦ ?_, fun hle C ⟨s, hC⟩ ↦ ?_⟩
    · by_contra hnot
      have hc := h _ ⟨s, by
        rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hs h')]
        simp only [List.mem_flatMap, List.mem_finRange, true_and]
        exact ⟨L.rdiv s.castSucc 0, L.rdiv s.succ 0, by
          rw [ite_eq_left_iff.mpr (fun h' ↦ absurd (lt_of_not_ge hnot) h')]
          exact List.mem_singleton_self _⟩⟩
      rw [evalClause_pair_false, hv, hv] at hc
      exact hc ⟨L.apply_rdiv s.castSucc 0, L.apply_rdiv s.succ 0⟩
    · split_ifs at hC with hs
      · simp only [List.mem_flatMap, List.mem_finRange, true_and] at hC
        obtain ⟨i, i', hC'⟩ := hC
        split_ifs at hC' with hii'
        · rw [List.mem_singleton] at hC'; subst hC'; rw [evalClause_pair_false, hv, hv]
          rintro ⟨h1, h2⟩
          have hord := hle s hs; rw [L.rdiv_eq_iff.mpr h1, L.rdiv_eq_iff.mpr h2] at hord
          exact absurd hii' (not_lt_of_ge hord)
        · exact nomatch hC'
      · exact nomatch hC
  rw [hstep_iff]
  refine ⟨fun hstep i i' hii' hcls ↦ by_contra fun hnot ↦ ?_,
      fun hlt s hs ↦ by_contra fun hnot ↦ ?_⟩
  · have hr := mono_on_same_codeOf c p (fun s ↦ L.rdiv s 0) hstep (not_lt.mp hnot) hcls.symm
    rw [L.rdiv_apply, L.rdiv_apply] at hr; exact absurd hii' (not_lt_of_ge hr)
  · have hord := hlt (L.rdiv s.succ 0) (L.rdiv s.castSucc 0) (lt_of_not_ge hnot)
      (by rw [L.apply_rdiv, L.apply_rdiv]; exact hs.symm)
    rw [L.apply_rdiv, L.apply_rdiv] at hord
    exact absurd Fin.castSucc_lt_succ (not_lt_of_gt hord)

/-- Primary transpose clauses `A_{1,0,k} → ¬A_{0,1,l}` for `0 ≤ l < k < 10`. -/
def symTransPrimaryClauses : List (Finset (Literal 11100)) :=
  pairLtDisjClauses (varIdx 0 1 0) (varIdx 0 0 1)

/-- Tie-breaking transpose clauses `(A_{1,0,m} ∧ A_{0,1,m} ∧ B_{1,0,k}) → ¬B_{0,1,l}` for
`0 ≤ l ≤ k < 10` and `0 ≤ m < 10`. -/
def symTransTieClauses : List (Finset (Literal 11100)) :=
  tieRelClauses (· ≤ ·) (varIdx 0 1 0) (varIdx 0 0 1) (varIdx 1 1 0) (varIdx 1 0 1)

/-- Transpose symmetry-breaking clauses (`symTransPrimaryClauses ++ symTransTieClauses`) used in
all cases other than `case4`. -/
def symTransClauses : List (Finset (Literal 11100)) :=
  symTransPrimaryClauses ++ symTransTieClauses

private lemma satisfiesCNF_symTransClauses_iff {x : Fin 11100 → Bool}
    (hx : SatisfiesCNF (latinClauses 0 ++ latinClauses 1) x) :
    SatisfiesCNF symTransClauses x ↔
      pairSymLT (decodeSquare 0 x 1 0, decodeSquare 1 x 1 0)
        (decodeSquare 0 x 0 1, decodeSquare 1 x 0 1) := by
  have hx0 := (satisfiesCNF_append _ _ _ |>.mp hx).1
  have hx1 := (satisfiesCNF_append _ _ _ |>.mp hx).2
  have hA := fun i j k ↦ varIdx_eq_true_iff_decodeSquare_eq hx0 i j k
  have hB := fun i j k ↦ varIdx_eq_true_iff_decodeSquare_eq hx1 i j k
  rw [symTransClauses, satisfiesCNF_append, symTransPrimaryClauses, symTransTieClauses,
    satisfiesCNF_pairLtDisjClauses_iff (hA 1 0) (hA 0 1),
    satisfiesCNF_tieRelClauses_iff (hA 1 0) (hA 0 1) (hB 1 0) (hB 0 1), pairSymLT_iff]
  dsimp only
  simp only [not_le]
  constructor
  · rintro ⟨hle, htie⟩
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, htie heq⟩
  · rintro (hlt | ⟨heq, hlt⟩)
    · exact ⟨le_of_lt hlt, fun heq ↦ absurd (heq ▸ hlt) (lt_irrefl _)⟩
    · exact ⟨le_of_eq heq, fun _ ↦ hlt⟩

/-- Column-`0` row-class sorting clauses `A_{i,0,k} → ¬A_{i+1,0,l}` for adjacent rows in the same
row equivalence class and `l < k`. -/
def symSortColClauses (c : TwoRelCase) : List (Finset (Literal 11100)) :=
  adjValOrderClauses (rowClassCode c) (fun i k ↦ varIdx 0 i 0 k)

private lemma satisfiesCNF_symSortColClauses_iff (c : TwoRelCase) {x : Fin 11100 → Bool}
    (hx0 : SatisfiesCNF (latinClauses 0) x) :
    SatisfiesCNF (symSortColClauses c) x ↔
      ∀ i i' : Fin 10, i < i' → rowClassCode c i = rowClassCode c i' →
        decodeLatinSquare 0 hx0 i 0 < decodeLatinSquare 0 hx0 i' 0 := by
  let A := decodeLatinSquare 0 hx0
  exact satisfiesCNF_adjValOrderClauses_iff c 0 (A.col_injective 0)
    (fun r k ↦ varIdx_eq_true_iff_decodeSquare_eq hx0 r 0 k)

/-- Row-`0` column-class sorting clauses `A_{0,j,k} → ¬A_{0,j+1,l}` for adjacent columns in the
same column equivalence class and `l < k`. -/
def symSortRowClauses (c : TwoRelCase) : List (Finset (Literal 11100)) :=
  adjValOrderClauses (colClassCode c) (fun j k ↦ varIdx 0 0 j k)

private lemma satisfiesCNF_symSortRowClauses_iff (c : TwoRelCase) {x : Fin 11100 → Bool}
    (hx0 : SatisfiesCNF (latinClauses 0) x) :
    SatisfiesCNF (symSortRowClauses c) x ↔
      ∀ j j' : Fin 10, j < j' → colClassCode c j = colClassCode c j' →
        decodeLatinSquare 0 hx0 0 j < decodeLatinSquare 0 hx0 0 j' := by
  let A := decodeLatinSquare 0 hx0
  exact satisfiesCNF_adjValOrderClauses_iff c 1 (A.row_injective 0)
    (fun r k ↦ varIdx_eq_true_iff_decodeSquare_eq hx0 0 r k)

/-- `A`-symbol equivalence-class sorting clauses down column `0`: `A_{i,0,s} → ¬A_{i',0,s+1}` for
`i' < i` and adjacent symbols `s, s + 1` in the same `A`-symbol class. -/
def symASymClauses (c : TwoRelCase) : List (Finset (Literal 11100)) :=
  adjSymOrderClauses (symAClassCode c) (fun i s ↦ varIdx 0 i 0 s)

private lemma satisfiesCNF_symASymClauses_iff (c : TwoRelCase) {x : Fin 11100 → Bool}
    (hx0 : SatisfiesCNF (latinClauses 0) x) :
    SatisfiesCNF (symASymClauses c) x ↔
      ∀ i i' : Fin 10, i < i' → symAClassCode c (decodeLatinSquare 0 hx0 i 0) =
        symAClassCode c (decodeLatinSquare 0 hx0 i' 0) →
        decodeLatinSquare 0 hx0 i 0 < decodeLatinSquare 0 hx0 i' 0 :=
  satisfiesCNF_adjSymOrderClauses_iff c 2 (L := decodeLatinSquare 0 hx0)
    (fun i s ↦ varIdx_eq_true_iff_decodeSquare_eq hx0 i 0 s)

/-- `B`-symbol equivalence-class sorting clauses down column `0`: `B_{i,0,t} → ¬B_{i',0,t+1}` for
`i' < i` and adjacent symbols `t, t + 1` in the same `B`-symbol class. -/
def symBSymClauses (c : TwoRelCase) : List (Finset (Literal 11100)) :=
  adjSymOrderClauses (symBClassCode c) (fun i t ↦ varIdx 1 i 0 t)

private lemma satisfiesCNF_symBSymClauses_iff (c : TwoRelCase) {x : Fin 11100 → Bool}
    (hx1 : SatisfiesCNF (latinClauses 1) x) :
    SatisfiesCNF (symBSymClauses c) x ↔
      ∀ i i' : Fin 10, i < i' → symBClassCode c (decodeLatinSquare 1 hx1 i 0) =
        symBClassCode c (decodeLatinSquare 1 hx1 i' 0) →
        decodeLatinSquare 1 hx1 i 0 < decodeLatinSquare 1 hx1 i' 0 :=
  satisfiesCNF_adjSymOrderClauses_iff c 3 (L := decodeLatinSquare 1 hx1)
    (fun i t ↦ varIdx_eq_true_iff_decodeSquare_eq hx1 i 0 t)

/-- Primary swap-prefix clauses `A_{1,0,k} → ¬B_{1,0,l}` for `0 ≤ l < k < 10`. -/
def symSwapRow1Clauses : List (Finset (Literal 11100)) :=
  pairLtDisjClauses (varIdx 0 1 0) (varIdx 1 1 0)

/-- Tie-breaking swap-prefix clauses `(A_{1,0,m} ∧ B_{1,0,m} ∧ A_{2,0,k}) → ¬B_{2,0,l}` for
`0 ≤ l < k < 10` and `0 ≤ m < 10`. -/
def symSwapRow2Clauses : List (Finset (Literal 11100)) :=
  tieRelClauses (· < ·) (varIdx 0 1 0) (varIdx 1 1 0) (varIdx 0 2 0) (varIdx 1 2 0)

/-- Square-swap column-`0` lexicographic prefix clauses (`symSwapRow1Clauses ++ symSwapRow2Clauses`)
used in all cases other than `case2`. -/
def symSwapPrefixClauses : List (Finset (Literal 11100)) :=
  symSwapRow1Clauses ++ symSwapRow2Clauses

private lemma satisfiesCNF_symSwapPrefixClauses_iff {x : Fin 11100 → Bool}
    (hx : SatisfiesCNF (latinClauses 0 ++ latinClauses 1) x) :
    SatisfiesCNF symSwapPrefixClauses x ↔
      decodeSquare 0 x 1 0 ≤ decodeSquare 1 x 1 0 ∧
        (decodeSquare 0 x 1 0 = decodeSquare 1 x 1 0 →
          decodeSquare 0 x 2 0 ≤ decodeSquare 1 x 2 0) := by
  have hx0 := (satisfiesCNF_append _ _ _ |>.mp hx).1
  have hx1 := (satisfiesCNF_append _ _ _ |>.mp hx).2
  have hA := fun i j k ↦ varIdx_eq_true_iff_decodeSquare_eq hx0 i j k
  have hB := fun i j k ↦ varIdx_eq_true_iff_decodeSquare_eq hx1 i j k
  rw [symSwapPrefixClauses, satisfiesCNF_append, symSwapRow1Clauses, symSwapRow2Clauses,
    satisfiesCNF_pairLtDisjClauses_iff (hA 1 0) (hB 1 0),
    satisfiesCNF_tieRelClauses_iff (hA 1 0) (hB 1 0) (hA 2 0) (hB 2 0)]
  simp only [not_lt]

/-- Combined symmetry-breaking clauses for case `c : TwoRelCase`. -/
def symBreakClauses (c : TwoRelCase) : List (Finset (Literal 11100)) :=
  (if c = .case4 then [] else symTransClauses) ++
    symSortColClauses c ++ symSortRowClauses c ++
    symASymClauses c ++ symBSymClauses c ++
    (if c = .case2 then [] else symSwapPrefixClauses)

/-- Complete SAT encoding CNF for `TwoRelCase` `c`: Latin square clauses for `A, B, Z`,
composition orthogonality clauses (`orthoClauses`), contrapositive two-relation clauses
(`relationClauses c`), and symmetry-breaking clauses (`symBreakClauses c`). -/
def fullEncoding (c : TwoRelCase) : List (Finset (Literal 11100)) :=
  latinClauses 0 ++ latinClauses 1 ++ latinClauses 2 ++
    orthoClauses ++ relationClauses c ++ symBreakClauses c

/-- Bundle of all six symmetry-breaking conditions for `(A, B)` in case `c`. -/
def SatisfiesSymBreak (c : TwoRelCase) (A B : LatinSquare (Fin 10)) : Prop :=
  (c ≠ .case4 → pairSymLT (A 1 0, B 1 0) (A 0 1, B 0 1)) ∧
  (∀ i i' : Fin 10, i < i' → rowClassCode c i = rowClassCode c i' → A i 0 < A i' 0) ∧
  (∀ j j' : Fin 10, j < j' → colClassCode c j = colClassCode c j' → A 0 j < A 0 j') ∧
  (∀ i i' : Fin 10, i < i' → symAClassCode c (A i 0) = symAClassCode c (A i' 0) →
    A i 0 < A i' 0) ∧
  (∀ i i' : Fin 10, i < i' → symBClassCode c (B i 0) = symBClassCode c (B i' 0) →
    B i 0 < B i' 0) ∧
  (c ≠ .case2 → A 0 0 = B 0 0 ∧ A 1 0 ≤ B 1 0 ∧ (A 1 0 = B 1 0 → A 2 0 ≤ B 2 0))

/-- Definitional unfolding of `SatisfiesSymBreak`. -/
lemma satisfiesSymBreak_def (c : TwoRelCase) (A B : LatinSquare (Fin 10)) :
    SatisfiesSymBreak c A B =
      ((c ≠ .case4 → pairSymLT (A 1 0, B 1 0) (A 0 1, B 0 1)) ∧
       (∀ i i' : Fin 10, i < i' → rowClassCode c i = rowClassCode c i' → A i 0 < A i' 0) ∧
       (∀ j j' : Fin 10, j < j' → colClassCode c j = colClassCode c j' → A 0 j < A 0 j') ∧
       (∀ i i' : Fin 10, i < i' → symAClassCode c (A i 0) = symAClassCode c (A i' 0) →
         A i 0 < A i' 0) ∧
       (∀ i i' : Fin 10, i < i' → symBClassCode c (B i 0) = symBClassCode c (B i' 0) →
         B i 0 < B i' 0) ∧
       (c ≠ .case2 → A 0 0 = B 0 0 ∧ A 1 0 ≤ B 1 0 ∧ (A 1 0 = B 1 0 → A 2 0 ≤ B 2 0))) := rfl

/-- Every minimal pair `(A, B)` in case `c` satisfies `SatisfiesSymBreak c A B`. -/
theorem IsMinimalCasePair.satisfiesSymBreak {c : TwoRelCase} {A B : LatinSquare (Fin 10)}
    (hmin : IsMinimalCasePair c A B) : SatisfiesSymBreak c A B :=
  ⟨fun hc ↦ prop_min_trans hc hmin, prop_sort_col hmin, prop_sort_row hmin,
    prop_min_a_sym hmin, prop_min_b_sym hmin, fun hc ↦ prop_min_swap_prefix3 hc hmin⟩

private lemma eq_zero_zero_of_relation_and_sym {c : TwoRelCase} {A B : LatinSquare (Fin 10)}
    (hc : c ≠ .case2)
    (hrc : ∀ i j : Fin 10, rcCode c i j = stCode c (A i j) (B i j))
    (hsymA : ∀ i i' : Fin 10, i < i' →
      symAClassCode c (A i 0) = symAClassCode c (A i' 0) → A i 0 < A i' 0)
    (hsymB : ∀ i i' : Fin 10, i < i' →
      symBClassCode c (B i 0) = symBClassCode c (B i' 0) → B i 0 < B i' 0) :
    A 0 0 = B 0 0 := by
  have hst : stCode c (A 0 0) (B 0 0) = 0 := (hrc 0 0).symm.trans (rcCode_zero_zero c)
  have hcls : symAClassCode c (A 0 0) = symBClassCode c (B 0 0) :=
    (stCode_eq_zero_iff_aux c (A 0 0) (B 0 0)).mp hst
  have hA : A 0 0 ≤ B 0 0 := by
    obtain ⟨i, hi⟩ := A.col_surjective 0 (B 0 0)
    have hi' : A i 0 = B 0 0 := hi
    by_cases hi0 : i = 0
    · rw [← hi', hi0]
    · exact le_of_lt (hi' ▸ hsymA 0 i (Fin.pos_of_ne_zero hi0)
        (by rw [hi', hcls, congrFun (symAClassCode_eq_symBClassCode_of_ne_case2 hc) _]))
  have hB : B 0 0 ≤ A 0 0 := by
    obtain ⟨i, hi⟩ := B.col_surjective 0 (A 0 0)
    have hi' : B i 0 = A 0 0 := hi
    by_cases hi0 : i = 0
    · rw [← hi', hi0]
    · exact le_of_lt (hi' ▸ hsymB 0 i (Fin.pos_of_ne_zero hi0)
        (by rw [hi', ← hcls, congrFun (symAClassCode_eq_symBClassCode_of_ne_case2 hc) _]))
  exact le_antisymm hA hB

private lemma satisfiesCNF_fullEncoding_iff_aux (c : TwoRelCase) (x : Fin 11100 → Bool) :
    SatisfiesCNF (fullEncoding c) x ↔
      SatisfiesCNF (latinClauses 0) x ∧ SatisfiesCNF (latinClauses 1) x ∧
        SatisfiesCNF (latinClauses 2) x ∧ SatisfiesCNF orthoClauses x ∧
        SatisfiesCNF (relationClauses c) x ∧ SatisfiesCNF (symBreakClauses c) x := by
  rw [fullEncoding, satisfiesCNF_append, satisfiesCNF_append, satisfiesCNF_append,
    satisfiesCNF_append, satisfiesCNF_append]
  exact ⟨fun ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, ho⟩, hr⟩, hs⟩ ↦ ⟨h0, h1, h2, ho, hr, hs⟩,
    fun ⟨h0, h1, h2, ho, hr, hs⟩ ↦ ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, ho⟩, hr⟩, hs⟩⟩

/-- **Soundness of `fullEncoding c`**: every satisfying assignment `x` decodes to Latin squares
`A, B, Z` such that `IsCaseMOLS c A B`, `Z = LatinSquare.composeInv hAB`, and `(A, B)` satisfies
all symmetry-breaking constraints `SatisfiesSymBreak c A B` (including `A 0 0 = B 0 0` when
`c ≠ .case2`). -/
theorem fullEncoding_sound {c : TwoRelCase} {x : Fin 11100 → Bool}
    (hx : SatisfiesCNF (fullEncoding c) x) :
    ∃ (hx0 : SatisfiesCNF (latinClauses 0) x) (hx1 : SatisfiesCNF (latinClauses 1) x)
      (hx2 : SatisfiesCNF (latinClauses 2) x)
      (hAB : (decodeLatinSquare 0 hx0).Orthogonal (decodeLatinSquare 1 hx1)),
      decodeLatinSquare 2 hx2 = LatinSquare.composeInv hAB ∧
      IsCaseMOLS c (decodeLatinSquare 0 hx0) (decodeLatinSquare 1 hx1) ∧
      SatisfiesSymBreak c (decodeLatinSquare 0 hx0) (decodeLatinSquare 1 hx1) := by
  obtain ⟨hx0, hx1, hx2, hortho, hrel, hsym⟩ := (satisfiesCNF_fullEncoding_iff_aux c x).mp hx
  have hx01 : SatisfiesCNF (latinClauses 0 ++ latinClauses 1) x :=
    (satisfiesCNF_append _ _ _).mpr ⟨hx0, hx1⟩
  have hcomp : SatisfiesCNF orthoCompClauses x := by
    rw [orthoClauses, satisfiesCNF_append, satisfiesCNF_append] at hortho; exact hortho.1.1
  obtain ⟨hAB, hZ⟩ := orthogonal_and_composeInv_of_orthoCompClauses hx0 hx1 hx2 hcomp
  have hmols := (satisfiesCNF_relationClauses_iff_isCaseMOLS hx01 hAB).mp hrel
  have hrc := (satisfiesCNF_relationClauses_iff hx01).mp hrel
  rw [symBreakClauses, satisfiesCNF_append, satisfiesCNF_append, satisfiesCNF_append,
    satisfiesCNF_append, satisfiesCNF_append] at hsym
  obtain ⟨⟨⟨⟨⟨htr, hsc⟩, hsr⟩, hsa⟩, hsb⟩, hsw⟩ := hsym
  have htr' : c ≠ .case4 → pairSymLT (decodeLatinSquare 0 hx0 1 0, decodeLatinSquare 1 hx1 1 0)
      (decodeLatinSquare 0 hx0 0 1, decodeLatinSquare 1 hx1 0 1) := fun hc ↦ by
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc)] at htr
    exact (satisfiesCNF_symTransClauses_iff hx01).mp htr
  have hsa' := (satisfiesCNF_symASymClauses_iff c hx0).mp hsa
  have hsb' := (satisfiesCNF_symBSymClauses_iff c hx1).mp hsb
  have hsw' : c ≠ .case2 → decodeLatinSquare 0 hx0 0 0 = decodeLatinSquare 1 hx1 0 0 ∧
      decodeLatinSquare 0 hx0 1 0 ≤ decodeLatinSquare 1 hx1 1 0 ∧
      (decodeLatinSquare 0 hx0 1 0 = decodeLatinSquare 1 hx1 1 0 →
        decodeLatinSquare 0 hx0 2 0 ≤ decodeLatinSquare 1 hx1 2 0) := fun hc ↦ by
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc)] at hsw
    exact ⟨eq_zero_zero_of_relation_and_sym hc hrc hsa' hsb',
      (satisfiesCNF_symSwapPrefixClauses_iff hx01).mp hsw⟩
  exact ⟨hx0, hx1, hx2, hAB, hZ, hmols,
    ⟨htr', (satisfiesCNF_symSortColClauses_iff c hx0).mp hsc,
      (satisfiesCNF_symSortRowClauses_iff c hx0).mp hsr, hsa', hsb', hsw'⟩⟩

/-- **Completeness of `fullEncoding c`**: every minimal pair `hmin : IsMinimalCasePair c A B`
encodes via `encodeAssignment A B (LatinSquare.composeInv hmin.1.1)` to a satisfying assignment of
`fullEncoding c`. -/
theorem fullEncoding_complete {c : TwoRelCase} {A B : LatinSquare (Fin 10)}
    (hmin : IsMinimalCasePair c A B) :
    SatisfiesCNF (fullEncoding c) (encodeAssignment A B (LatinSquare.composeInv hmin.1.1)) := by
  let Z := LatinSquare.composeInv hmin.1.1
  let x := encodeAssignment A B Z
  have hx0 := satisfiesCNF_latinClauses_encodeAssignment A B Z 0
  have hx1 := satisfiesCNF_latinClauses_encodeAssignment A B Z 1
  have hx2 := satisfiesCNF_latinClauses_encodeAssignment A B Z 2
  have hx01 : SatisfiesCNF (latinClauses 0 ++ latinClauses 1) x :=
    (satisfiesCNF_append _ _ _).mpr ⟨hx0, hx1⟩
  have hdec0 : decodeLatinSquare 0 hx0 = A :=
    LatinSquare.ext fun i j ↦ congrFun (congrFun (decodeSquare_encodeAssignment A B Z 0) i) j
  have hdec1 : decodeLatinSquare 1 hx1 = B :=
    LatinSquare.ext fun i j ↦ congrFun (congrFun (decodeSquare_encodeAssignment A B Z 1) i) j
  have hrel : SatisfiesCNF (relationClauses c) x := by
    have hAB' : (decodeLatinPair hx01).1.Orthogonal (decodeLatinPair hx01).2 := by
      change (decodeLatinSquare 0 hx0).Orthogonal (decodeLatinSquare 1 hx1)
      rw [hdec0, hdec1]; exact hmin.1.1
    rw [satisfiesCNF_relationClauses_iff_isCaseMOLS hx01 hAB']
    change IsCaseMOLS c (decodeLatinSquare 0 hx0) (decodeLatinSquare 1 hx1)
    rw [hdec0, hdec1]; exact hmin.1
  have hsb_prop := hmin.satisfiesSymBreak
  have hsym : SatisfiesCNF (symBreakClauses c) x := by
    rw [symBreakClauses, satisfiesCNF_append, satisfiesCNF_append, satisfiesCNF_append,
      satisfiesCNF_append, satisfiesCNF_append]
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · by_cases hc : c = .case4
      · simp [hc]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc), satisfiesCNF_symTransClauses_iff hx01]
        change pairSymLT (decodeLatinSquare 0 hx0 1 0, decodeLatinSquare 1 hx1 1 0)
          (decodeLatinSquare 0 hx0 0 1, decodeLatinSquare 1 hx1 0 1)
        rw [hdec0, hdec1]; exact hsb_prop.1 hc
    · rw [satisfiesCNF_symSortColClauses_iff c hx0, hdec0]; exact hsb_prop.2.1
    · rw [satisfiesCNF_symSortRowClauses_iff c hx0, hdec0]; exact hsb_prop.2.2.1
    · rw [satisfiesCNF_symASymClauses_iff c hx0, hdec0]; exact hsb_prop.2.2.2.1
    · rw [satisfiesCNF_symBSymClauses_iff c hx1, hdec1]; exact hsb_prop.2.2.2.2.1
    · by_cases hc : c = .case2
      · simp [hc]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc), satisfiesCNF_symSwapPrefixClauses_iff hx01]
        change decodeLatinSquare 0 hx0 1 0 ≤ decodeLatinSquare 1 hx1 1 0 ∧
          (decodeLatinSquare 0 hx0 1 0 = decodeLatinSquare 1 hx1 1 0 →
            decodeLatinSquare 0 hx0 2 0 ≤ decodeLatinSquare 1 hx1 2 0)
        rw [hdec0, hdec1]; exact (hsb_prop.2.2.2.2.2 hc).2
  exact (satisfiesCNF_fullEncoding_iff_aux c x).mpr
    ⟨hx0, hx1, hx2, satisfiesCNF_orthoClauses_encodeAssignment hmin.1.1, hrel, hsym⟩

/-- **Orbit completeness of `fullEncoding c`**: every `IsCaseMOLS c A B` pair is
`CaseEquiv c`-equivalent to a pair `(A', B')` decoded from a satisfying assignment `x` of
`fullEncoding c`. -/
theorem fullEncoding_orbit_complete {c : TwoRelCase} {A B : LatinSquare (Fin 10)}
    (hmols : IsCaseMOLS c A B) :
    ∃ (A' B' : LatinSquare (Fin 10)) (x : Fin 11100 → Bool),
      CaseEquiv c (A, B) (A', B') ∧ SatisfiesCNF (fullEncoding c) x ∧
        decodePair x = (A'.toFun, B'.toFun) := by
  obtain ⟨A', B', hce, hmin⟩ := exists_isMinimalCasePair_equiv hmols
  exact ⟨A', B', encodeAssignment A' B' (LatinSquare.composeInv hmin.1.1), hce,
    fullEncoding_complete hmin, decodePair_encodeAssignment A' B' _⟩

/-- **Theoretical unsatisfiability of Cases 2, 3, and 4**: for `c ∈ {.case2, .case3, .case4}`,
`fullEncoding c` is unsatisfiable. -/
theorem fullEncoding_unsat_cases_two_three_four {c : TwoRelCase}
    (hc : c ∈ ({TwoRelCase.case2, TwoRelCase.case3, TwoRelCase.case4} : Finset TwoRelCase)) :
    IsCNFUnsatisfiable (fullEncoding c) := by
  rintro ⟨x, hx⟩
  obtain ⟨hx0, hx1, _, _, _, hmols, _⟩ := fullEncoding_sound hx
  exact thm_pointtype c hc (decodeLatinSquare 0 hx0) (decodeLatinSquare 1 hx1) hmols

end SymmetryBreakingAndFullEncoding

/-! ### Section 4: Blocking Clauses and DRUP-T / DRAT-T Exhaustive Enumeration Soundness -/

section BlockingAndEnumeration

/-- Generic solution-blocking clause excluding `(S, T)` on all coordinates `(row p, col p)`. -/
def blockingOn {ι : Type*} [Fintype ι] (row col : ι → Fin 10)
    (S T : LatinSquare (Fin 10)) : Finset (Literal 11100) :=
  (Finset.univ : Finset ι).image
      (fun p ↦ Literal.mk (varIdx 0 (row p) (col p) (S (row p) (col p))) false) ∪
    (Finset.univ : Finset ι).image
      (fun p ↦ Literal.mk (varIdx 1 (row p) (col p) (T (row p) (col p))) false)

private lemma card_blockingOn {ι : Type*} [Fintype ι] {row col : ι → Fin 10}
    (hinj : Function.Injective (fun p ↦ (row p, col p))) (S T : LatinSquare (Fin 10)) :
    (blockingOn row col S T).card = 2 * Fintype.card ι := by
  rw [blockingOn, Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ fun p q h ↦ hinj <| by
        have h1 := (varIdx_inj.mp (Literal.ext_iff.mp h).1).2; exact Prod.ext h1.1 h1.2.1,
      Finset.card_image_of_injective _ fun p q h ↦ hinj <| by
        have h1 := (varIdx_inj.mp (Literal.ext_iff.mp h).1).2; exact Prod.ext h1.1 h1.2.1,
      Finset.card_univ, ← two_mul]
  · rw [Finset.disjoint_left]
    intro l h1 h2
    simp only [Finset.mem_image] at h1 h2
    obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, hq⟩ := h2
    have h01 := (varIdx_inj.mp (Literal.ext_iff.mp hq).1).1
    revert h01; decide

private lemma evalClause_blockingOn_eq_false_iff {ι : Type*} [Fintype ι]
    (row col : ι → Fin 10) (S T : LatinSquare (Fin 10)) {x : Fin 11100 → Bool}
    (hx : SatisfiesCNF (latinClauses 0 ++ latinClauses 1) x) :
    evalClause (blockingOn row col S T) x = false ↔
      ∀ p : ι, (decodeLatinPair hx).1 (row p) (col p) = S (row p) (col p) ∧
        (decodeLatinPair hx).2 (row p) (col p) = T (row p) (col p) := by
  have hx0 := (satisfiesCNF_append _ _ _ |>.mp hx).1
  have hx1 := (satisfiesCNF_append _ _ _ |>.mp hx).2
  have hA := fun i j k ↦ varIdx_eq_true_iff_decodeSquare_eq hx0 i j k
  have hB := fun i j k ↦ varIdx_eq_true_iff_decodeSquare_eq hx1 i j k
  rw [evalClause_eq_false_iff, blockingOn]
  constructor
  · intro h p; constructor
    · have hl := h (Literal.mk (varIdx 0 (row p) (col p) (S (row p) (col p))) false)
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ p)))
      rw [Literal.eval_mk_false, Bool.not_eq_false', hA] at hl; exact hl
    · have hl := h (Literal.mk (varIdx 1 (row p) (col p) (T (row p) (col p))) false)
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ p)))
      rw [Literal.eval_mk_false, Bool.not_eq_false', hB] at hl; exact hl
  · intro h l hl
    rcases Finset.mem_union.mp hl with h1 | h2
    · simp only [Finset.mem_image] at h1; obtain ⟨p, _, rfl⟩ := h1
      rw [Literal.eval_mk_false, Bool.not_eq_false', hA]; exact (h p).1
    · simp only [Finset.mem_image] at h2; obtain ⟨p, _, rfl⟩ := h2
      rw [Literal.eval_mk_false, Bool.not_eq_false', hB]; exact (h p).2

/-- The `200`-literal full solution-blocking clause `⋁_{i,j} (¬A_{i,j,S_{i,j}} ∨ ¬B_{i,j,T_{i,j}})`
excluding `(S, T)` from the SAT search space. -/
def fullBlockingClause (S T : LatinSquare (Fin 10)) : Finset (Literal 11100) :=
  blockingOn (fun p : Fin 10 × Fin 10 ↦ p.1) (fun p ↦ p.2) S T

/-- The `162`-literal reduced blocking clause over the `9 × 9` upper-left subsquare
`0 ≤ i, j ≤ 8` excluding `(S, T)` from the SAT search space. -/
def upperLeftBlockingClause (S T : LatinSquare (Fin 10)) : Finset (Literal 11100) :=
  blockingOn (fun p : Fin 9 × Fin 9 ↦ p.1.castSucc) (fun p ↦ p.2.castSucc) S T

/-- Every full blocking clause `fullBlockingClause S T` contains exactly `200` literals. -/
theorem card_fullBlockingClause (S T : LatinSquare (Fin 10)) :
    (fullBlockingClause S T).card = 200 :=
  (card_blockingOn (fun _ _ h ↦ h) S T).trans (by decide)

/-- Every upper-left `9 × 9` blocking clause `upperLeftBlockingClause S T` contains exactly `162`
literals. -/
theorem card_upperLeftBlockingClause (S T : LatinSquare (Fin 10)) :
    (upperLeftBlockingClause S T).card = 162 :=
  (card_blockingOn (fun _ _ h ↦ Prod.ext (Fin.castSucc_injective 9 (Prod.mk.inj h).1)
    (Fin.castSucc_injective 9 (Prod.mk.inj h).2)) S T).trans (by decide)

/-- A truth assignment `x` satisfying `latinClauses 0 ++ latinClauses 1` falsifies
`fullBlockingClause S T` if and only if `decodeLatinPair hx = (S, T)`. -/
theorem evalClause_fullBlockingClause_eq_false_iff {S T : LatinSquare (Fin 10)}
    {x : Fin 11100 → Bool} (hx : SatisfiesCNF (latinClauses 0 ++ latinClauses 1) x) :
    evalClause (fullBlockingClause S T) x = false ↔ decodeLatinPair hx = (S, T) := by
  rw [fullBlockingClause, evalClause_blockingOn_eq_false_iff _ _ _ _ hx]
  exact ⟨fun h ↦ Prod.ext (LatinSquare.ext fun i j ↦ (h (i, j)).1)
      (LatinSquare.ext fun i j ↦ (h (i, j)).2),
    fun heq ⟨i, j⟩ ↦ ⟨congrFun (congrFun (congrArg (fun q ↦ q.1.toFun) heq) i) j,
      congrFun (congrFun (congrArg (fun q ↦ q.2.toFun) heq) i) j⟩⟩

/-- A truth assignment `x` satisfying `latinClauses 0 ++ latinClauses 1` falsifies the `162`-literal
`upperLeftBlockingClause S T` if and only if `decodeLatinPair hx = (S, T)`. -/
theorem evalClause_upperLeftBlockingClause_eq_false_iff {S T : LatinSquare (Fin 10)}
    {x : Fin 11100 → Bool} (hx : SatisfiesCNF (latinClauses 0 ++ latinClauses 1) x) :
    evalClause (upperLeftBlockingClause S T) x = false ↔ decodeLatinPair hx = (S, T) := by
  rw [upperLeftBlockingClause, evalClause_blockingOn_eq_false_iff _ _ _ _ hx]
  exact ⟨fun h ↦ Prod.ext
      (LatinSquare.eq_of_eqOn_upperLeft fun i j hi hj ↦ (h (⟨i.1, hi⟩, ⟨j.1, hj⟩)).1)
      (LatinSquare.eq_of_eqOn_upperLeft fun i j hi hj ↦ (h (⟨i.1, hi⟩, ⟨j.1, hj⟩)).2),
    fun heq p ↦
      ⟨congrFun (congrFun (congrArg (fun q ↦ q.1.toFun) heq) p.1.castSucc) p.2.castSucc,
       congrFun (congrFun (congrArg (fun q ↦ q.2.toFun) heq) p.1.castSucc) p.2.castSucc⟩⟩

private lemma blocking_mem_decoded {c : TwoRelCase}
    {sols : Set (LatinSquare (Fin 10) × LatinSquare (Fin 10))}
    {S T : LatinSquare (Fin 10)} (hST : (S, T) ∈ sols) {x : Fin 11100 → Bool}
    (hx : SatisfiesCNF (fullEncoding c) x)
    (hfalse : evalClause (upperLeftBlockingClause S T) x = false) :
    ∃ p ∈ sols, decodePair x = (p.1.toFun, p.2.toFun) := by
  obtain ⟨hx0, hx1, _, _, _, _, _⟩ := fullEncoding_sound hx
  have hx01 := (satisfiesCNF_append _ _ _).mpr ⟨hx0, hx1⟩
  have hdec := (evalClause_upperLeftBlockingClause_eq_false_iff hx01).mp hfalse
  exact ⟨(S, T), hST, (decodeLatinPair_toFun hx01).symm.trans
    (congrArg (fun q ↦ (q.1.toFun, q.2.toFun)) hdec)⟩

private lemma enumeration_of_all_models_covered {c : TwoRelCase}
    {sols : Set (LatinSquare (Fin 10) × LatinSquare (Fin 10))}
    (hcov : ∀ x : Fin 11100 → Bool, SatisfiesCNF (fullEncoding c) x →
      ∃ p ∈ sols, decodePair x = (p.1.toFun, p.2.toFun)) :
    (∀ A B : LatinSquare (Fin 10), IsMinimalCasePair c A B → (A, B) ∈ sols) ∧
      (∀ A B : LatinSquare (Fin 10), IsCaseMOLS c A B →
        ∃ S T : LatinSquare (Fin 10), (S, T) ∈ sols ∧ CaseEquiv c (A, B) (S, T)) := by
  have hmin_cov : ∀ A B : LatinSquare (Fin 10), IsMinimalCasePair c A B → (A, B) ∈ sols := by
    intro A B hmin
    obtain ⟨p, hp, hdec⟩ := hcov _ (fullEncoding_complete hmin)
    rw [decodePair_encodeAssignment] at hdec
    have hA : A = p.1 := LatinSquare.ext fun i j ↦ congrFun (congrFun (Prod.mk.inj hdec).1 i) j
    have hB : B = p.2 := LatinSquare.ext fun i j ↦ congrFun (congrFun (Prod.mk.inj hdec).2 i) j
    rwa [hA, hB]
  refine ⟨hmin_cov, fun A B hmols ↦ ?_⟩
  obtain ⟨A', B', hce, hmin⟩ := exists_isMinimalCasePair_equiv hmols
  exact ⟨A', B', hmin_cov A' B' hmin, hce⟩

/-- **DRUP-T exhaustive enumeration soundness**: if a valid DRUP-T certificate `P` derives `∅` from
`fullEncoding c` and every trusted clause in `P` is an `upperLeftBlockingClause S T` for some
`(S, T) ∈ sols`, then every minimal pair in case `c` belongs to `sols` (and every `IsCaseMOLS c`
pair is `CaseEquiv c`-equivalent to a pair in `sols`). -/
theorem exhaustive_enumeration_drupt {c : TwoRelCase}
    {sols : Set (LatinSquare (Fin 10) × LatinSquare (Fin 10))} {P : List (DRATTStep 11100)}
    (hP : ValidDRUPT (fullEncoding c) P) (hempty : ∅ ∈ applyDRATT (fullEncoding c) P)
    (htrusted : ∀ C ∈ trustedClauses P,
      ∃ S T, (S, T) ∈ sols ∧ C = upperLeftBlockingClause S T) :
    (∀ A B : LatinSquare (Fin 10), IsMinimalCasePair c A B → (A, B) ∈ sols) ∧
      (∀ A B : LatinSquare (Fin 10), IsCaseMOLS c A B →
        ∃ S T : LatinSquare (Fin 10), (S, T) ∈ sols ∧ CaseEquiv c (A, B) (S, T)) :=
  enumeration_of_all_models_covered (hP.exhaustive_enumeration
    (S := {x | ∃ p ∈ sols, decodePair x = (p.1.toFun, p.2.toFun)}) hempty fun C hC _ hx hf ↦ by
      obtain ⟨S, T, hST, rfl⟩ := htrusted C hC; exact blocking_mem_decoded hST hx hf)

/-- **Initial-trusted DRAT-T exhaustive enumeration soundness**: if `P = T.map .trusted ++ P'`
adds blocking clauses `upperLeftBlockingClause S U` for `(S, U) ∈ sols` before a valid DRAT
refutation `P'` deriving `∅` from `fullEncoding c`, then every minimal pair in case `c` belongs
to `sols` (and every `IsCaseMOLS c` pair is `CaseEquiv c`-equivalent to a pair in `sols`). -/
theorem exhaustive_enumeration_dratt_of_initial {c : TwoRelCase}
    {sols : Set (LatinSquare (Fin 10) × LatinSquare (Fin 10))}
    {T : List (Finset (Literal 11100))} {P P' : List (DRATTStep 11100)}
    (hP : P = T.map DRATTStep.trusted ++ P')
    (hDRAT : ValidDRAT (applyDRATT (fullEncoding c) (T.map DRATTStep.trusted)) P')
    (hempty : ∅ ∈ applyDRATT (fullEncoding c) P)
    (htrusted : ∀ C ∈ T, ∃ S U, (S, U) ∈ sols ∧ C = upperLeftBlockingClause S U) :
    (∀ A B : LatinSquare (Fin 10), IsMinimalCasePair c A B → (A, B) ∈ sols) ∧
      (∀ A B : LatinSquare (Fin 10), IsCaseMOLS c A B →
        ∃ S U : LatinSquare (Fin 10), (S, U) ∈ sols ∧ CaseEquiv c (A, B) (S, U)) :=
  enumeration_of_all_models_covered (ValidDRATT.exhaustive_enumeration_of_initial
    (S := {x | ∃ p ∈ sols, decodePair x = (p.1.toFun, p.2.toFun)}) hP hDRAT hempty
    fun C hC _ hx hf ↦ by
      obtain ⟨S, U, hSU, rfl⟩ := htrusted C hC; exact blocking_mem_decoded hSU hx hf)

end BlockingAndEnumeration

end Papers.arxiv_2509_09633
end

