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

public import PaperLib.Combinatorics.Configuration.Net
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Quotient.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Background: `k`-Nets, Binary Relations, and Two-Relation Normal Forms

Formalization of Sections 1–2 and the relation encoding criterion of Section 3.3 from Bright,
Keita, and Stevens, *Orthogonal Latin Squares of Order Ten with Two Relations: A SAT
Investigation* (`arXiv:2509.09633`).

## Main declarations

- `Papers.arxiv_2509_09633.molsPairToFamily`,
  `Papers.arxiv_2509_09633.fin40EquivMOLSLine`,
  `Papers.arxiv_2509_09633.fin4ProdFin10EquivFin40`,
  `Papers.arxiv_2509_09633.netLineMembership`,
  `Papers.arxiv_2509_09633.existsNet_four_ten_iff_exists_orthogonal_pair`,
  `Papers.arxiv_2509_09633.net_gram_identity`,
  `Papers.arxiv_2509_09633.net_rank_zmodTwo_le`,
  `Papers.arxiv_2509_09633.four_net_ten_rank_le`,
  `Papers.arxiv_2509_09633.six_net_ten_rank_le`: standard `4`-net(10) line model,
  incidence Gram matrix identity, and `ZMod 2` rank upper bounds.
- `Papers.arxiv_2509_09633.relationType`,
  `Papers.arxiv_2509_09633.prop_four_net_relation`,
  `Papers.arxiv_2509_09633.nontrivial_relation_complement_type_four_ten`,
  `Papers.arxiv_2509_09633.prop_two_rel_types`: relation types, uniform-type theorem for
  `n ≡ 2 (mod 4)`, `[4, 4, 4, 4]` complementation at order `10`, and intersection bounds for two
  linearly independent nontrivial relations.
- `Papers.arxiv_2509_09633.TwoRelationForm`,
  `Papers.arxiv_2509_09633.TwoRelCase`, `Papers.arxiv_2509_09633.IsCaseMOLS`,
  `Papers.arxiv_2509_09633.rcCode`, `Papers.arxiv_2509_09633.stCode`,
  `Papers.arxiv_2509_09633.isCaseMOLS_iff_rc_eq_st`,
  `Papers.arxiv_2509_09633.IsCaseMOLS.nontrivial_and_linearIndependent`,
  `Papers.arxiv_2509_09633.exists_fiveCase_iso_of_two_nontrivialRelations`: five normal forms,
  `RC = ST` encoding equivalence, and reduction of arbitrary `4`-nets(10) with two independent
  binary relations to one of the five canonical MOLS cases.

## Source correspondence

- Section 1 (`nets-arxiv.tex`, lines 66–145): incidence Gram matrix identity, `4`-net(10)
  equivalence with orthogonal pairs of Latin squares of order `10`, and `ZMod 2` rank bounds.
- Section 2 (`nets-arxiv.tex`, lines 146–209): relation types,
  `[4, 4, 4, 4]` complementation, and Cases 1–5 normal-form reduction.
- Section 3.3 (`nets-arxiv.tex`, lines 485–540): `RC` and `ST` classification criterion.
-/

@[expose] public section

namespace Papers.arxiv_2509_09633

open scoped Matrix

/-! ### Section 1: Standard `4`-net(10) model, Gram identity, and `ZMod 2` rank bounds -/

section NetModel

/-- Pack an ordered pair `(A, B)` of order-`10` Latin squares as a `Fin 2`-indexed family
`![A, B]`. -/
def molsPairToFamily (A B : LatinSquare (Fin 10)) : Fin 2 → LatinSquare (Fin 10) := ![A, B]

/-- Definitional unfolding of `molsPairToFamily`. -/
lemma molsPairToFamily_def (A B : LatinSquare (Fin 10)) :
    molsPairToFamily A B = ![A, B] := rfl

/-- Evaluating `molsPairToFamily A B` at `0` returns `A`. -/
@[simp, grind =] lemma molsPairToFamily_zero (A B : LatinSquare (Fin 10)) :
    molsPairToFamily A B 0 = A := rfl

/-- Evaluating `molsPairToFamily A B` at `1` returns `B`. -/
@[simp, grind =] lemma molsPairToFamily_one (A B : LatinSquare (Fin 10)) :
    molsPairToFamily A B 1 = B := rfl

/-- A pair `(A, B)` is orthogonal if and only if `molsPairToFamily A B` is mutually
orthogonal. -/
theorem areMutuallyOrthogonal_molsPairToFamily_iff {A B : LatinSquare (Fin 10)} :
    LatinSquare.AreMutuallyOrthogonal (molsPairToFamily A B) ↔ A.Orthogonal B := by
  refine ⟨fun h ↦ h (by decide : (0 : Fin 2) ≠ 1), fun h i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact h
  · exact h.symm
  · exact absurd rfl hij

/-- The standard `4`-net(10) on `(Fin 10 × Fin 10, Configuration.MOLSLine (molsPairToFamily A B))`
associated to an orthogonal pair `(A, B)`. -/
theorem isNet_molsPairToFamily {A B : LatinSquare (Fin 10)} (h : A.Orthogonal B) :
    Configuration.IsNet (Fin 10 × Fin 10)
      (Configuration.MOLSLine (molsPairToFamily A B)) 4 10 := by
  have hm := Configuration.MOLSLine.isNet (areMutuallyOrthogonal_molsPairToFamily_iff.mpr h)
  simpa only [Fintype.card_fin] using hm

/-- Equivalence decomposing `Fin 4 × Fin 10` into `Fin 40` by class index and within-class
offset `10 * p + idx`. -/
def fin4ProdFin10EquivFin40 : Fin 4 × Fin 10 ≃ Fin 40 where
  toFun p := ⟨10 * p.1.1 + p.2.1, by omega⟩
  invFun k := (⟨k.1 / 10, by omega⟩, ⟨k.1 % 10, by omega⟩)
  left_inv p := by ext <;> dsimp <;> omega
  right_inv k := by ext; dsimp; exact Nat.div_add_mod k.1 10

/-- Definitional unfolding of `fin4ProdFin10EquivFin40`. -/
lemma fin4ProdFin10EquivFin40_def :
    fin4ProdFin10EquivFin40 =
      ⟨fin4ProdFin10EquivFin40.toFun, fin4ProdFin10EquivFin40.invFun,
        fin4ProdFin10EquivFin40.left_inv, fin4ProdFin10EquivFin40.right_inv⟩ := rfl

/-- Evaluating `fin4ProdFin10EquivFin40` on `(p, idx)` gives `⟨10 * p.1 + idx.1, _⟩`. -/
@[simp, grind =] lemma fin4ProdFin10EquivFin40_apply (p : Fin 4) (idx : Fin 10) :
    (fin4ProdFin10EquivFin40 (p, idx) : ℕ) = 10 * p.1 + idx.1 := rfl

/-- Evaluating `fin4ProdFin10EquivFin40.symm` on `k : Fin 40` gives `(k / 10, k % 10)`. -/
@[simp, grind =] lemma fin4ProdFin10EquivFin40_symm_apply (k : Fin 40) :
    fin4ProdFin10EquivFin40.symm k = (⟨k.1 / 10, by omega⟩, ⟨k.1 % 10, by omega⟩) := rfl

/-- Equivalence identifying `Fin 40` with `Configuration.MOLSLine (molsPairToFamily A B)`:
`0..9` = row lines `.vertical i`, `10..19` = column lines `.horizontal j`,
`20..29` = `A`-symbol lines `.symbol 0 s`, and `30..39` = `B`-symbol lines `.symbol 1 t`. -/
def fin40EquivMOLSLine (A B : LatinSquare (Fin 10)) :
    Fin 40 ≃ Configuration.MOLSLine (molsPairToFamily A B) where
  toFun k :=
    if h1 : k.1 < 10 then .vertical ⟨k.1, h1⟩
    else if h2 : k.1 < 20 then .horizontal ⟨k.1 - 10, by omega⟩
    else if h3 : k.1 < 30 then .symbol 0 ⟨k.1 - 20, by omega⟩
    else .symbol 1 ⟨k.1 - 30, by omega⟩
  invFun
    | .vertical i => ⟨i.1, by omega⟩
    | .horizontal j => ⟨10 + j.1, by omega⟩
    | .symbol ⟨0, _⟩ s => ⟨20 + s.1, by omega⟩
    | .symbol ⟨1, _⟩ t => ⟨30 + t.1, by omega⟩
    | .symbol ⟨_ + 2, hk⟩ _ => False.elim (by omega)
  left_inv k := by dsimp only; split_ifs <;> ext <;> dsimp <;> omega
  right_inv l := by
    cases l with
    | vertical i => simp
    | horizontal j => simp [show ¬ (10 + j.1 < 10) by omega, show 10 + j.1 < 20 by omega]
    | symbol k c =>
      fin_cases k
      · simp [show ¬ (20 + c.1 < 10) by omega,
          show ¬ (20 + c.1 < 20) by omega, show 20 + c.1 < 30 by omega]
      · simp [show ¬ (30 + c.1 < 10) by omega,
          show ¬ (30 + c.1 < 20) by omega, show ¬ (30 + c.1 < 30) by omega]

/-- Definitional unfolding of `fin40EquivMOLSLine`. -/
lemma fin40EquivMOLSLine_def (A B : LatinSquare (Fin 10)) :
    fin40EquivMOLSLine A B =
      ⟨(fin40EquivMOLSLine A B).toFun, (fin40EquivMOLSLine A B).invFun,
        (fin40EquivMOLSLine A B).left_inv, (fin40EquivMOLSLine A B).right_inv⟩ := rfl

/-- `fin40EquivMOLSLine` maps `⟨i.1, _⟩` (`0..9`) to `.vertical i`. -/
@[simp, grind =] lemma fin40EquivMOLSLine_row (A B : LatinSquare (Fin 10)) (i : Fin 10) :
    fin40EquivMOLSLine A B ⟨i.1, by omega⟩ = .vertical i := by
  simp [fin40EquivMOLSLine, i.isLt]

/-- `fin40EquivMOLSLine` maps `⟨10 + j.1, _⟩` (`10..19`) to `.horizontal j`. -/
@[simp, grind =] lemma fin40EquivMOLSLine_col (A B : LatinSquare (Fin 10)) (j : Fin 10) :
    fin40EquivMOLSLine A B ⟨10 + j.1, by omega⟩ = .horizontal j := by
  simp [fin40EquivMOLSLine, show ¬ (10 + j.1 < 10) by omega, show 10 + j.1 < 20 by omega]

/-- `fin40EquivMOLSLine` maps `⟨20 + s.1, _⟩` (`20..29`) to `.symbol 0 s`. -/
@[simp, grind =] lemma fin40EquivMOLSLine_symA (A B : LatinSquare (Fin 10)) (s : Fin 10) :
    fin40EquivMOLSLine A B ⟨20 + s.1, by omega⟩ = .symbol 0 s := by
  simp [fin40EquivMOLSLine, show ¬ (20 + s.1 < 10) by omega,
    show ¬ (20 + s.1 < 20) by omega, show 20 + s.1 < 30 by omega]

/-- `fin40EquivMOLSLine` maps `⟨30 + t.1, _⟩` (`30..39`) to `.symbol 1 t`. -/
@[simp, grind =] lemma fin40EquivMOLSLine_symB (A B : LatinSquare (Fin 10)) (t : Fin 10) :
    fin40EquivMOLSLine A B ⟨30 + t.1, by omega⟩ = .symbol 1 t := by
  simp [fin40EquivMOLSLine, show ¬ (30 + t.1 < 10) by omega,
    show ¬ (30 + t.1 < 20) by omega, show ¬ (30 + t.1 < 30) by omega]

/-- Inverse of `fin40EquivMOLSLine` on `.vertical i`. -/
@[simp, grind =] lemma fin40EquivMOLSLine_symm_vertical (A B : LatinSquare (Fin 10)) (i : Fin 10) :
    (fin40EquivMOLSLine A B).symm (.vertical i) = ⟨i.1, by omega⟩ := rfl

/-- Inverse of `fin40EquivMOLSLine` on `.horizontal j`. -/
@[simp, grind =] lemma fin40EquivMOLSLine_symm_horizontal (A B : LatinSquare (Fin 10))
    (j : Fin 10) : (fin40EquivMOLSLine A B).symm (.horizontal j) = ⟨10 + j.1, by omega⟩ := rfl

/-- Inverse of `fin40EquivMOLSLine` on `.symbol 0 s`. -/
@[simp, grind =] lemma fin40EquivMOLSLine_symm_symbol_zero (A B : LatinSquare (Fin 10))
    (s : Fin 10) : (fin40EquivMOLSLine A B).symm (.symbol 0 s) = ⟨20 + s.1, by omega⟩ := rfl

/-- Inverse of `fin40EquivMOLSLine` on `.symbol 1 t`. -/
@[simp, grind =] lemma fin40EquivMOLSLine_symm_symbol_one (A B : LatinSquare (Fin 10))
    (t : Fin 10) : (fin40EquivMOLSLine A B).symm (.symbol 1 t) = ⟨30 + t.1, by omega⟩ := rfl

/-- Point-line incidence on `Fin 10 × Fin 10` and `Fin 40` induced by `(A, B)`. -/
def netLineMember (A B : LatinSquare (Fin 10)) (p : Fin 10 × Fin 10) (l : Fin 40) : Prop :=
  p ∈ fin40EquivMOLSLine A B l

/-- Membership structure on `(Fin 10 × Fin 10, Fin 40)` induced by `(A, B)`. -/
@[instance_reducible]
def netLineMembership (A B : LatinSquare (Fin 10)) : Membership (Fin 10 × Fin 10) (Fin 40) :=
  ⟨fun l p ↦ netLineMember A B p l⟩

/-- Incidence isomorphism from `(Fin 10 × Fin 10, Fin 40)` (under `netLineMembership A B`) to
`(Fin 10 × Fin 10, Configuration.MOLSLine (molsPairToFamily A B))`. -/
def fin40IsoMOLSLine (A B : LatinSquare (Fin 10)) :
    @Configuration.Iso (Fin 10 × Fin 10) (Fin 40) (Fin 10 × Fin 10)
      (Configuration.MOLSLine (molsPairToFamily A B))
      (netLineMembership A B) (Configuration.instMembershipMOLSLine _) :=
  @Configuration.Iso.mk (Fin 10 × Fin 10) (Fin 40) (Fin 10 × Fin 10)
    (Configuration.MOLSLine (molsPairToFamily A B))
    (netLineMembership A B) (Configuration.instMembershipMOLSLine _)
    (Equiv.refl _) (fin40EquivMOLSLine A B) (fun {_ _} ↦ Iff.rfl)

/-- For an orthogonal pair `(A, B)` of order `10`, `(Fin 10 × Fin 10, Fin 40)` with
`netLineMembership A B` forms a `4`-net of order `10`. -/
theorem isNet_fin40_of_orthogonal {A B : LatinSquare (Fin 10)} (h : A.Orthogonal B) :
    @Configuration.IsNet (Fin 10 × Fin 10) (Fin 40) (netLineMembership A B) 4 10 := by
  let _ : Membership (Fin 10 × Fin 10) (Fin 40) := netLineMembership A B
  let _ : Configuration.IsNet (Fin 10 × Fin 10)
      (Configuration.MOLSLine (molsPairToFamily A B)) 4 10 := isNet_molsPairToFamily h
  exact (fin40IsoMOLSLine A B).symm.isNet

/-- Existence of a `4`-net of order `10` is equivalent to existence of a pair of orthogonal
Latin squares of order `10`. -/
theorem existsNet_four_ten_iff_exists_orthogonal_pair :
    Configuration.ExistsNet 4 10 ↔
      ∃ A B : LatinSquare (Fin 10), A.Orthogonal B := by
  rw [Configuration.existsNet_four_iff_existsMOLS_two, Configuration.existsMOLS_iff]
  refine ⟨fun ⟨F, hF⟩ ↦ ⟨F 0, F 1, hF (by decide : (0 : Fin 2) ≠ 1)⟩, ?_⟩
  rintro ⟨A, B, hAB⟩
  exact ⟨molsPairToFamily A B, areMutuallyOrthogonal_molsPairToFamily_iff.mpr hAB⟩

/-- **Incidence Gram matrix identity**: over `ℤ`, `(Mᵀ * M) l₁ l₂` equals `n` if `l₁ = l₂`,
`0` if `l₁ ≠ l₂` are parallel, and `1` if `l₁, l₂` are non-parallel. -/
theorem net_gram_identity (P L : Type*) [Membership P L] (k n : ℕ)
    [Configuration.IsNet P L k n] [Fintype P] [DecidableEq L]
    [DecidableRel (Configuration.Parallel P (L := L))] (l₁ l₂ : L) :
    ((Configuration.incidenceMatrix ℤ P L)ᵀ * Configuration.incidenceMatrix ℤ P L) l₁ l₂ =
      if l₁ = l₂ then (n : ℤ) else if Configuration.Parallel P l₁ l₂ then 0 else 1 :=
  Configuration.IsNet.incidenceMatrix_transpose_mul_apply (k := k) (n := n) l₁ l₂

/-- Specialization of the incidence Gram matrix identity to a `4`-net of order `10`. -/
theorem four_net_ten_gram_identity (P L : Type*) [Membership P L]
    [Configuration.IsNet P L 4 10] [Fintype P] [DecidableEq L]
    [DecidableRel (Configuration.Parallel P (L := L))] (l₁ l₂ : L) :
    ((Configuration.incidenceMatrix ℤ P L)ᵀ * Configuration.incidenceMatrix ℤ P L) l₁ l₂ =
      if l₁ = l₂ then 10 else if Configuration.Parallel P l₁ l₂ then 0 else 1 :=
  net_gram_identity P L 4 10 l₁ l₂

/-- General `ZMod 2` rank upper bound for a `k`-net of order `n` (`1 ≤ k`, `1 ≤ n`):
`rank ≤ k * n - k + 1`. -/
theorem net_rank_zmodTwo_le (P L : Type*) [Membership P L] {k n : ℕ}
    [Configuration.IsNet P L k n] [Fintype L] (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (Configuration.incidenceMatrix (ZMod 2) P L).rank ≤ k * n - k + 1 :=
  Configuration.IsNet.rank_incidenceMatrix_zmodTwo_le P L hk hn

/-- Every `4`-net of order `10` has `ZMod 2` incidence rank at most `37`. -/
theorem four_net_ten_rank_le (P L : Type*) [Membership P L]
    [Configuration.IsNet P L 4 10] [Fintype L] :
    (Configuration.incidenceMatrix (ZMod 2) P L).rank ≤ 37 := by
  simpa using net_rank_zmodTwo_le P L (k := 4) (n := 10) (by decide) (by decide)

/-- Every `6`-net of order `10` satisfies the general `ZMod 2` incidence rank upper bound
`rank ≤ 55`. -/
theorem six_net_ten_rank_le (P L : Type*) [Membership P L]
    [Configuration.IsNet P L 6 10] [Fintype L] :
    (Configuration.incidenceMatrix (ZMod 2) P L).rank ≤ 55 := by
  simpa using net_rank_zmodTwo_le P L (k := 6) (n := 10) (by decide) (by decide)

end NetModel

/-! ### Section 2: Relation types, uniform-type theorem, complementation, and intersection bounds -/

section RelationTypes

/-- The *type* of a line subset `R : Set L` in a `k`-net `(P, L)` of order `n`, recording for
each parallel class `c : Fin k` the number of lines of `R` in class `c`. -/
noncomputable def relationType (P L : Type*) [Membership P L] (k n : ℕ)
    [Configuration.IsNet P L k n] (R : Set L) : Fin k → ℕ :=
  fun c ↦ Nat.card {l : L // l ∈ R ∧ Configuration.IsNet.parallelClass P L k n l = c}

/-- Definitional unfolding of `relationType`. -/
lemma relationType_def (P L : Type*) [Membership P L] (k n : ℕ)
    [Configuration.IsNet P L k n] (R : Set L) : relationType P L k n R =
      fun c ↦ Nat.card {l : L // l ∈ R ∧ Configuration.IsNet.parallelClass P L k n l = c} := rfl

/-- Evaluating `relationType P L k n R` at class `c : Fin k`. -/
@[simp, grind =] lemma relationType_apply (P L : Type*) [Membership P L] (k n : ℕ)
    [Configuration.IsNet P L k n] (R : Set L) (c : Fin k) : relationType P L k n R c =
      Nat.card {l : L // l ∈ R ∧ Configuration.IsNet.parallelClass P L k n l = c} := rfl

/-- Each entry of `relationType P L k n R` is bounded above by the net order `n`. -/
theorem relationType_le_order (P L : Type*) [Membership P L] (k n : ℕ)
    [Configuration.IsNet P L k n] (R : Set L) (c : Fin k) :
    relationType P L k n R c ≤ n := by
  classical
  have : Finite L := Configuration.IsNet.finite_lines (P := P) (k := k) (n := n)
  cases nonempty_fintype L
  have hle : relationType P L k n R c ≤
      Nat.card {l : L // Configuration.IsNet.parallelClass P L k n l = c} := by
    rw [relationType_apply, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective
      (fun x ↦ ⟨x.1, x.2.2⟩) (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
  exact hle.trans_eq (Configuration.IsNet.card_parallelClass_eq P L k n c)

/-- Howard's uniform-type theorem: every nonempty binary relation in a `4`-net of order
`n ≡ 2 (mod 4)` with at most `n / 2` lines in at least three parallel classes has uniform type
`[m, m, m, m]` for some even `m` with `n ≤ 3 * m` and `2 * m < n`. -/
theorem prop_four_net_relation (P L : Type*) [Membership P L] {n : ℕ}
    [Configuration.IsNet P L 4 n] (hn4 : n % 4 = 2) {R : Set L}
    (hR : Configuration.IsBinaryRelation P L R) (hne : R.Nonempty)
    (hle3 : 3 ≤ (Finset.univ.filter fun a : Fin 4 ↦
      relationType P L 4 n R a ≤ n / 2).card) :
    ∃ m : ℕ, Even m ∧ n ≤ 3 * m ∧ 2 * m < n ∧
      ∀ a : Fin 4, relationType P L 4 n R a = m :=
  Configuration.IsNet.exists_eq_type_of_isBinaryRelation_four P L hn4 hR hne hle3

/-- Every nontrivial binary relation `R` in a `4`-net(10) can be translated by a trivial
relation `t ∈ trivialRelationSubmodule` to a nontrivial binary relation `R'` of uniform type
`[4, 4, 4, 4]`. -/
theorem nontrivial_relation_complement_type_four_ten (P L : Type*) [Membership P L]
    [Configuration.IsNet P L 4 10] {R : Set L}
    (hR : Configuration.IsNontrivialRelation P L 4 10 R) :
    ∃ t ∈ Configuration.trivialRelationSubmodule P L 4 10,
      let R' := Configuration.lineSupport (Configuration.lineIndicator R + t)
      Configuration.IsNontrivialRelation P L 4 10 R' ∧
        ∀ a : Fin 4, relationType P L 4 10 R' a = 4 := by
  classical
  have : Finite L := Configuration.IsNet.finite_lines (P := P) (k := 4) (n := 10)
  cases nonempty_fintype L
  obtain ⟨t, ht, hgt⟩ :=
    Configuration.IsNet.exists_add_mem_trivialRelationSubmodule_card_gt_half_le_one
      P L 4 10 (Configuration.lineIndicator R)
  let R' : Set L := Configuration.lineSupport (Configuration.lineIndicator R + t)
  have hker_R : Configuration.lineIndicator R ∈
      LinearMap.ker (Configuration.incidenceMatrix (ZMod 2) P L).mulVecLin := by
    rw [Configuration.mem_ker_incidenceMatrix_zmodTwo_iff, Configuration.lineSupport_lineIndicator]
    exact hR.1
  have hbin' : Configuration.IsBinaryRelation P L R' :=
    (Configuration.mem_ker_incidenceMatrix_zmodTwo_iff P L (Configuration.lineIndicator R + t)).mp
      (Submodule.add_mem _ hker_R (Configuration.trivialRelationSubmodule_le_ker P L 4 10 ht))
  have hnot_triv' : ¬ Configuration.IsTrivialRelation P L 4 10 R' := by
    rw [Configuration.isTrivialRelation_iff, Configuration.lineIndicator_lineSupport]
    exact fun hm ↦ hR.2
      (by simpa [Configuration.isTrivialRelation_iff] using Submodule.sub_mem _ hm ht)
  have hnontriv' : Configuration.IsNontrivialRelation P L 4 10 R' := ⟨hbin', hnot_triv'⟩
  have hle3 : 3 ≤ (Finset.univ.filter fun a : Fin 4 ↦
      relationType P L 4 10 R' a ≤ 10 / 2).card := by
    let big := Finset.univ.filter fun a : Fin 4 ↦ 10 / 2 < relationType P L 4 10 R' a
    let small := Finset.univ.filter fun a : Fin 4 ↦ relationType P L 4 10 R' a ≤ 10 / 2
    have hsum : small.card + big.card = 4 := by
      rw [← Finset.card_union_of_disjoint
          (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ Nat.not_lt.mpr h1 h2),
        show small ∪ big = Finset.univ from Finset.ext fun a ↦ by
          simp [small, big, le_or_gt],
        Finset.card_univ, Fintype.card_fin]
    have hbig : big.card ≤ 1 := by
      convert hgt using 2; ext a; simp [big, relationType_apply, R']
    change 3 ≤ small.card; omega
  obtain ⟨m, _, hm3, hm2, hm_eq⟩ :=
    prop_four_net_relation P L (by decide : 10 % 4 = 2) hbin' hnontriv'.nonempty hle3
  exact ⟨t, ht, hnontriv', fun a ↦ (hm_eq a).trans (by omega)⟩

/-- Set-level corollary: every nontrivial binary relation `R` in a `4`-net(10) is equivalent
modulo `trivialRelationSubmodule` to a nontrivial binary relation `R'` of type `[4, 4, 4, 4]`. -/
theorem exists_complement_type_four_ten (P L : Type*) [Membership P L]
    [Configuration.IsNet P L 4 10] {R : Set L}
    (hR : Configuration.IsNontrivialRelation P L 4 10 R) :
    ∃ R' : Set L,
      Configuration.IsNontrivialRelation P L 4 10 R' ∧
      Configuration.lineIndicator R' - Configuration.lineIndicator R ∈
        Configuration.trivialRelationSubmodule P L 4 10 ∧
      ∀ a : Fin 4, relationType P L 4 10 R' a = 4 := by
  obtain ⟨t, ht, hnontriv', htype⟩ := nontrivial_relation_complement_type_four_ten P L hR
  refine ⟨Configuration.lineSupport (Configuration.lineIndicator R + t), hnontriv', ?_, htype⟩
  rw [Configuration.lineIndicator_lineSupport, add_sub_cancel_left]; exact ht

private lemma zmod_two_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x; exacts [Or.inl rfl, Or.inr rfl]

/-- Indicator vector over `ZMod 2` of a symmetric difference equals the sum of indicators. -/
theorem lineIndicator_symmDiff {L : Type*} (R₁ R₂ : Set L) :
    Configuration.lineIndicator (symmDiff R₁ R₂) =
      Configuration.lineIndicator R₁ + Configuration.lineIndicator R₂ := by
  ext l; simp only [Pi.add_apply]
  by_cases h1 : l ∈ R₁ <;> by_cases h2 : l ∈ R₂
  · rw [Configuration.lineIndicator_apply_of_notMem (by simp [symmDiff, h1, h2]),
      Configuration.lineIndicator_apply_of_mem h1, Configuration.lineIndicator_apply_of_mem h2]
    decide
  · rw [Configuration.lineIndicator_apply_of_mem (Or.inl ⟨h1, h2⟩),
      Configuration.lineIndicator_apply_of_mem h1, Configuration.lineIndicator_apply_of_notMem h2]
    decide
  · rw [Configuration.lineIndicator_apply_of_mem (Or.inr ⟨h2, h1⟩),
      Configuration.lineIndicator_apply_of_notMem h1, Configuration.lineIndicator_apply_of_mem h2]
    decide
  · rw [Configuration.lineIndicator_apply_of_notMem (by simp [symmDiff, h1, h2]),
      Configuration.lineIndicator_apply_of_notMem h1,
      Configuration.lineIndicator_apply_of_notMem h2]; decide

/-- Symmetric difference of two binary relations on a finite-line configuration is a binary
relation. -/
theorem isBinaryRelation_symmDiff {P L : Type*} [Membership P L] [Finite L] {R₁ R₂ : Set L}
    (h₁ : Configuration.IsBinaryRelation P L R₁)
    (h₂ : Configuration.IsBinaryRelation P L R₂) :
    Configuration.IsBinaryRelation P L (symmDiff R₁ R₂) := by
  cases nonempty_fintype L
  rw [← Configuration.mulVec_indicator_eq_zero_iff, ← Configuration.lineIndicator_def,
    lineIndicator_symmDiff, Configuration.lineIndicator_def, Configuration.lineIndicator_def,
    Matrix.mulVec_add, (Configuration.mulVec_indicator_eq_zero_iff P L R₁).mpr h₁,
    (Configuration.mulVec_indicator_eq_zero_iff P L R₂).mpr h₂, zero_add]

/-- Two elements `v₁, v₂` of a `ZMod 2`-module have linearly independent images in `V ⧸ S` if and
only if `v₁ ∉ S`, `v₂ ∉ S`, and `v₁ + v₂ ∉ S`. -/
theorem linearIndependent_quotient_two_iff {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (S : Submodule (ZMod 2) V) (v₁ v₂ : V) :
    LinearIndependent (ZMod 2)
        ![Submodule.Quotient.mk (p := S) v₁, Submodule.Quotient.mk (p := S) v₂] ↔
      v₁ ∉ S ∧ v₂ ∉ S ∧ v₁ + v₂ ∉ S := by
  rw [Fintype.linearIndependent_iff]; constructor
  · intro hli; refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_, fun h12 ↦ ?_⟩
    · have := hli ![1, 0] (by simp [Fin.sum_univ_two, (Submodule.Quotient.mk_eq_zero S).mpr h1]) 0
      revert this; decide
    · have := hli ![0, 1] (by simp [Fin.sum_univ_two, (Submodule.Quotient.mk_eq_zero S).mpr h2]) 1
      revert this; decide
    · have hq : Submodule.Quotient.mk (p := S) v₁ + Submodule.Quotient.mk (p := S) v₂ = 0 := by
        rw [← Submodule.Quotient.mk_add, Submodule.Quotient.mk_eq_zero]; exact h12
      have := hli ![1, 1] (by simp [Fin.sum_univ_two, hq]) 0; revert this; decide
  · rintro ⟨hv₁, hv₂, hv₁₂⟩ g hg i; rw [Fin.sum_univ_two] at hg
    rcases zmod_two_cases (g 0) with h0 | h0 <;> rcases zmod_two_cases (g 1) with h1 | h1
    · fin_cases i <;> assumption
    · simp only [h0, h1, zero_smul, one_smul, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Submodule.Quotient.mk_eq_zero] at hg; exact absurd hg hv₂
    · simp only [h0, h1, zero_smul, one_smul, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Submodule.Quotient.mk_eq_zero] at hg; exact absurd hg hv₁
    · simp only [h0, h1, one_smul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, ← Submodule.Quotient.mk_add, Submodule.Quotient.mk_eq_zero] at hg
      exact absurd hg hv₁₂

private lemma linearIndependent_quotient_of_sub_mem {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (S : Submodule (ZMod 2) V) {v₁ v₂ w₁ w₂ : V}
    (hw₁ : w₁ - v₁ ∈ S) (hw₂ : w₂ - v₂ ∈ S)
    (hli : LinearIndependent (ZMod 2)
      ![Submodule.Quotient.mk (p := S) v₁, Submodule.Quotient.mk (p := S) v₂]) :
    LinearIndependent (ZMod 2)
      ![Submodule.Quotient.mk (p := S) w₁, Submodule.Quotient.mk (p := S) w₂] := by
  simpa [(Submodule.Quotient.eq S).mpr hw₁, (Submodule.Quotient.eq S).mpr hw₂] using hli

/-- If two binary relations `R₁, R₂` in a `k`-net have linearly independent images modulo
`trivialRelationSubmodule`, then their symmetric difference `symmDiff R₁ R₂` is a nontrivial
binary relation. -/
theorem isNontrivialRelation_symmDiff_of_linearIndependent (P L : Type*) [Membership P L]
    (k n : ℕ) [Configuration.IsNet P L k n] {R₁ R₂ : Set L}
    (h₁ : Configuration.IsBinaryRelation P L R₁)
    (h₂ : Configuration.IsBinaryRelation P L R₂)
    (hli : LinearIndependent (ZMod 2)
      ![Submodule.Quotient.mk (p := Configuration.trivialRelationSubmodule P L k n)
          (Configuration.lineIndicator R₁),
        Submodule.Quotient.mk (p := Configuration.trivialRelationSubmodule P L k n)
          (Configuration.lineIndicator R₂)]) :
    Configuration.IsNontrivialRelation P L k n (symmDiff R₁ R₂) := by
  have : Finite L := Configuration.IsNet.finite_lines (P := P) (k := k) (n := n)
  refine ⟨isBinaryRelation_symmDiff h₁ h₂, ?_⟩
  rw [Configuration.isTrivialRelation_iff, lineIndicator_symmDiff]
  exact ((linearIndependent_quotient_two_iff _ _ _).mp hli).2.2

private lemma card_filter_parallelClass_eq (P L : Type*) [Membership P L] (k n : ℕ)
    [Configuration.IsNet P L k n] [Fintype L] (R : Set L) (a : Fin k)
    [DecidablePred (· ∈ R)]
    [DecidablePred fun l : L ↦ Configuration.IsNet.parallelClass P L k n l = a] :
    ((Finset.univ.filter fun l : L ↦
        Configuration.IsNet.parallelClass P L k n l = a).filter (· ∈ R)).card =
      relationType P L k n R a := by
  rw [relationType_apply, Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact congrArg Finset.card (by ext l; simp [Finset.mem_filter, and_comm])

/-- Delisle's intersection theorem: if `R₁` and `R₂` are two linearly independent binary
relations of type `[4, 4, 4, 4]` in a `4`-net(10), then every parallel class `a : Fin 4` contains
either `1` or `2` lines belonging to `R₁ ∩ R₂`. -/
theorem prop_two_rel_types (P L : Type*) [Membership P L] [Configuration.IsNet P L 4 10]
    {R₁ R₂ : Set L}
    (h₁ : Configuration.IsBinaryRelation P L R₁)
    (h₂ : Configuration.IsBinaryRelation P L R₂)
    (ht₁ : ∀ a : Fin 4, relationType P L 4 10 R₁ a = 4)
    (ht₂ : ∀ a : Fin 4, relationType P L 4 10 R₂ a = 4)
    (hli : LinearIndependent (ZMod 2)
      ![Submodule.Quotient.mk (p := Configuration.trivialRelationSubmodule P L 4 10)
          (Configuration.lineIndicator R₁),
        Submodule.Quotient.mk (p := Configuration.trivialRelationSubmodule P L 4 10)
          (Configuration.lineIndicator R₂)]) :
    ∀ a : Fin 4,
      relationType P L 4 10 (R₁ ∩ R₂) a = 1 ∨ relationType P L 4 10 (R₁ ∩ R₂) a = 2 := by
  classical
  have : Finite L := Configuration.IsNet.finite_lines (P := P) (k := 4) (n := 10)
  cases nonempty_fintype L
  obtain ⟨t, ht, _, h3'_type⟩ := nontrivial_relation_complement_type_four_ten P L
    (isNontrivialRelation_symmDiff_of_linearIndependent P L 4 10 h₁ h₂ hli)
  rw [Configuration.trivialRelationSubmodule_eq_classConstantEven] at ht
  obtain ⟨u, _, hu⟩ := ht
  intro a
  let C := Finset.univ.filter fun l : L ↦ Configuration.IsNet.parallelClass P L 4 10 l = a
  let S₁ := C.filter (· ∈ R₁); let S₂ := C.filter (· ∈ R₂)
  let S₁₂ := C.filter (· ∈ R₁ ∩ R₂); let Ssym := C.filter (· ∈ symmDiff R₁ R₂)
  have hC : C.card = 10 := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Configuration.IsNet.card_parallelClass_eq P L 4 10 a
  have hS₁ : S₁.card = 4 := (card_filter_parallelClass_eq P L 4 10 R₁ a).trans (ht₁ a)
  have hS₂ : S₂.card = 4 := (card_filter_parallelClass_eq P L 4 10 R₂ a).trans (ht₂ a)
  have hS₁₂ : S₁₂.card = relationType P L 4 10 (R₁ ∩ R₂) a :=
    card_filter_parallelClass_eq P L 4 10 (R₁ ∩ R₂) a
  have hS₁₂_eq : S₁₂ = S₁ ∩ S₂ := by
    ext l; simp [S₁₂, S₁, S₂, Finset.mem_filter, Set.mem_inter_iff]; tauto
  have hSsym_eq : Ssym = (S₁ \ S₂) ∪ (S₂ \ S₁) := by
    ext l; simp [Ssym, S₁, S₂, Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff,
      Set.mem_symmDiff]; tauto
  have hS₁_inter : S₁₂.card ≤ 4 := hS₁ ▸ hS₁₂_eq ▸ Finset.card_le_card Finset.inter_subset_left
  have hsym_card : Ssym.card = 8 - 2 * relationType P L 4 10 (R₁ ∩ R₂) a := by
    rw [hSsym_eq, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 ↦
          (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1),
      Finset.card_sdiff, Finset.card_sdiff, Finset.inter_comm S₂ S₁, ← hS₁₂_eq, hS₁, hS₂, hS₁₂]
    omega
  have hR₃'_card : (C.filter fun l ↦ l ∈ Configuration.lineSupport
        (Configuration.lineIndicator (symmDiff R₁ R₂) + t)).card = 4 :=
    (card_filter_parallelClass_eq P L 4 10 _ a).trans (h3'_type a)
  rcases zmod_two_cases (u a) with hua | hua
  · have hsame : Ssym = C.filter fun l ↦ l ∈ Configuration.lineSupport
        (Configuration.lineIndicator (symmDiff R₁ R₂) + t) := by
      ext l; simp only [Ssym, Finset.mem_filter, Configuration.mem_lineSupport_iff, Pi.add_apply]
      refine and_congr_right fun hlC ↦ ?_
      rw [show t l = 0 by rw [hu l, (Finset.mem_filter.mp hlC).2, hua], add_zero]
      by_cases hs : l ∈ symmDiff R₁ R₂ <;> simp [hs]
    have h4 : Ssym.card = 4 := hsame ▸ hR₃'_card; omega
  · have hcompl : Ssym = C \ C.filter fun l ↦ l ∈ Configuration.lineSupport
        (Configuration.lineIndicator (symmDiff R₁ R₂) + t) := by
      ext l; simp only [Ssym, Finset.mem_filter, Finset.mem_sdiff,
        Configuration.mem_lineSupport_iff, Pi.add_apply]
      refine ⟨fun ⟨hlC, hs⟩ ↦ ⟨hlC, fun ⟨_, hne⟩ ↦ hne ?_⟩, fun ⟨hlC, hnot⟩ ↦ ⟨hlC, ?_⟩⟩
      · have htl : t l = 1 := by rw [hu l, (Finset.mem_filter.mp hlC).2, hua]
        rw [Configuration.lineIndicator_apply_of_mem hs, htl]; decide
      · by_contra hs; apply hnot ⟨hlC, ?_⟩
        have htl : t l = 1 := by rw [hu l, (Finset.mem_filter.mp hlC).2, hua]
        rw [Configuration.lineIndicator_apply_of_notMem hs, htl, zero_add]; decide
    have h6 : Ssym.card = 6 := by
      rw [hcompl, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ _), hC,
        hR₃'_card]
    omega

/-- Parallel-class `(x_a, y_a, z_a)` triple intersection characterization: each parallel
class has `(R₁ ∩ R₂, R₁ \ R₂, R₂ \ R₁)` cardinalities equal to `(1, 3, 3)` or `(2, 2, 2)`. -/
theorem prop_two_rel_types_triple (P L : Type*) [Membership P L] [Configuration.IsNet P L 4 10]
    {R₁ R₂ : Set L}
    (h₁ : Configuration.IsBinaryRelation P L R₁)
    (h₂ : Configuration.IsBinaryRelation P L R₂)
    (ht₁ : ∀ a : Fin 4, relationType P L 4 10 R₁ a = 4)
    (ht₂ : ∀ a : Fin 4, relationType P L 4 10 R₂ a = 4)
    (hli : LinearIndependent (ZMod 2)
      ![Submodule.Quotient.mk (p := Configuration.trivialRelationSubmodule P L 4 10)
          (Configuration.lineIndicator R₁),
        Submodule.Quotient.mk (p := Configuration.trivialRelationSubmodule P L 4 10)
          (Configuration.lineIndicator R₂)]) (a : Fin 4) :
    (relationType P L 4 10 (R₁ ∩ R₂) a,
      relationType P L 4 10 (R₁ \ R₂) a,
      relationType P L 4 10 (R₂ \ R₁) a) = (1, 3, 3) ∨
    (relationType P L 4 10 (R₁ ∩ R₂) a,
      relationType P L 4 10 (R₁ \ R₂) a,
      relationType P L 4 10 (R₂ \ R₁) a) = (2, 2, 2) := by
  classical
  have : Finite L := Configuration.IsNet.finite_lines (P := P) (k := 4) (n := 10)
  cases nonempty_fintype L
  let C := Finset.univ.filter fun l : L ↦ Configuration.IsNet.parallelClass P L 4 10 l = a
  let S₁ := C.filter (· ∈ R₁); let S₂ := C.filter (· ∈ R₂)
  have h12 : (S₁ ∩ S₂).card = relationType P L 4 10 (R₁ ∩ R₂) a := by
    rw [← card_filter_parallelClass_eq P L 4 10 (R₁ ∩ R₂) a]
    exact congrArg Finset.card (by ext l; simp [S₁, S₂, C, Finset.mem_filter]; tauto)
  have hy : relationType P L 4 10 (R₁ \ R₂) a = 4 - relationType P L 4 10 (R₁ ∩ R₂) a := by
    rw [← card_filter_parallelClass_eq P L 4 10 (R₁ \ R₂) a,
      show C.filter (· ∈ R₁ \ R₂) = S₁ \ S₂ from
        by ext l; simp [S₁, S₂, C, Finset.mem_filter]; tauto,
      Finset.card_sdiff, Finset.inter_comm, h12,
      (card_filter_parallelClass_eq P L 4 10 R₁ a).trans (ht₁ a)]
  have hz : relationType P L 4 10 (R₂ \ R₁) a = 4 - relationType P L 4 10 (R₁ ∩ R₂) a := by
    rw [← card_filter_parallelClass_eq P L 4 10 (R₂ \ R₁) a,
      show C.filter (· ∈ R₂ \ R₁) = S₂ \ S₁ from
        by ext l; simp [S₁, S₂, C, Finset.mem_filter]; tauto,
      Finset.card_sdiff, h12, (card_filter_parallelClass_eq P L 4 10 R₂ a).trans (ht₂ a)]
  rcases prop_two_rel_types P L h₁ h₂ ht₁ ht₂ hli a with hx | hx <;> [left; right] <;>
    rw [hy, hz, hx]

end RelationTypes

/-! ### Section 2 (cont.) & Section 3.3: Two-relation forms, Cases 1–5, and `RC = ST` -/

section TwoRelationCases

/-- A two-relation form `[[x₀, y₀, z₀], ..., [x₃, y₃, z₃]]` recording the sizes of
`R₁ ∩ R₂`, `R₁ \ R₂`, and `R₂ \ R₁` in each of the four parallel classes. -/
@[ext] structure TwoRelationForm where
  /-- Number of lines in `R₁ ∩ R₂` in each parallel class. -/
  x : Fin 4 → ℕ
  /-- Number of lines in `R₁ \ R₂` in each parallel class. -/
  y : Fin 4 → ℕ
  /-- Number of lines in `R₂ \ R₁` in each parallel class. -/
  z : Fin 4 → ℕ
  deriving DecidableEq

/-- The five normalized two-relation forms for a `4`-net(10) up to parallel-class ordering
(`[[1,3,3],...]` through `[[2,2,2],...]`). -/
inductive TwoRelCase
  | case1
  | case2
  | case3
  | case4
  | case5
  deriving DecidableEq, Repr

/-- Canonical bijection between `Fin 5` and `TwoRelCase`. -/
def fin5EquivTwoRelCase : Fin 5 ≃ TwoRelCase where
  toFun
    | ⟨0, _⟩ => .case1
    | ⟨1, _⟩ => .case2
    | ⟨2, _⟩ => .case3
    | ⟨3, _⟩ => .case4
    | ⟨4, _⟩ => .case5
    | ⟨_ + 5, h⟩ => False.elim (by omega)
  invFun
    | .case1 => 0
    | .case2 => 1
    | .case3 => 2
    | .case4 => 3
    | .case5 => 4
  left_inv x := by fin_cases x <;> rfl
  right_inv c := by cases c <;> rfl

/-- Finite enumeration instance on `TwoRelCase`. -/
instance : Fintype TwoRelCase := Fintype.ofEquiv (Fin 5) fin5EquivTwoRelCase

/-- Triple `(x_p, y_p, z_p)` of `R₁ ∩ R₂`, `R₁ \ R₂`, and `R₂ \ R₁` sizes in parallel class
`p : Fin 4` for a given `TwoRelCase`. -/
def TwoRelCase.classSizes (c : TwoRelCase) (p : Fin 4) : ℕ × ℕ × ℕ :=
  match c with
  | .case1 => (1, 3, 3)
  | .case2 => if p.1 < 3 then (1, 3, 3) else (2, 2, 2)
  | .case3 => if p.1 < 2 then (1, 3, 3) else (2, 2, 2)
  | .case4 => if p.1 < 1 then (1, 3, 3) else (2, 2, 2)
  | .case5 => (2, 2, 2)

/-- Definitional unfolding of `TwoRelCase.classSizes`. -/
lemma TwoRelCase.classSizes_def (c : TwoRelCase) (p : Fin 4) :
    c.classSizes p = match c with
      | .case1 => (1, 3, 3)
      | .case2 => if p.1 < 3 then (1, 3, 3) else (2, 2, 2)
      | .case3 => if p.1 < 2 then (1, 3, 3) else (2, 2, 2)
      | .case4 => if p.1 < 1 then (1, 3, 3) else (2, 2, 2)
      | .case5 => (2, 2, 2) := rfl

/-- The `TwoRelationForm` associated to `c : TwoRelCase`. -/
def TwoRelCase.toForm (c : TwoRelCase) : TwoRelationForm where
  x p := (c.classSizes p).1; y p := (c.classSizes p).2.1; z p := (c.classSizes p).2.2

/-- Every parallel class in `TwoRelCase` has `classSizes` equal to `(1, 3, 3)` or `(2, 2, 2)`. -/
lemma TwoRelCase.classSizes_cases (c : TwoRelCase) (p : Fin 4) :
    c.classSizes p = (1, 3, 3) ∨ c.classSizes p = (2, 2, 2) := by
  cases c <;> fin_cases p <;> decide

/-- Relational code `0..3` of line index `idx : Fin 10` in parallel class `p : Fin 4`:
`0` for `R₁ ∩ R₂`, `1` for `R₁ \ R₂`, `2` for `R₂ \ R₁`, and `3` for complement. -/
def TwoRelCase.codeOf (c : TwoRelCase) (p : Fin 4) (idx : Fin 10) : Fin 4 :=
  let s := c.classSizes p
  if idx.1 < s.1 then 0 else if idx.1 < s.1 + s.2.1 then 1
  else if idx.1 < s.1 + s.2.1 + s.2.2 then 2 else 3

/-- Definitional unfolding of `TwoRelCase.codeOf`. -/
lemma TwoRelCase.codeOf_def (c : TwoRelCase) (p : Fin 4) (idx : Fin 10) :
    c.codeOf p idx = let s := c.classSizes p
      if idx.1 < s.1 then 0 else if idx.1 < s.1 + s.2.1 then 1
      else if idx.1 < s.1 + s.2.1 + s.2.2 then 2 else 3 := rfl

/-- Boolean membership in the canonical first relation `R₁` for class `p` and line `idx`. -/
def TwoRelCase.inRel1 (c : TwoRelCase) (p : Fin 4) (idx : Fin 10) : Bool :=
  decide (c.codeOf p idx = 0 ∨ c.codeOf p idx = 1)

/-- Definitional unfolding of `TwoRelCase.inRel1`. -/
lemma TwoRelCase.inRel1_def (c : TwoRelCase) (p : Fin 4) (idx : Fin 10) :
    c.inRel1 p idx = decide (c.codeOf p idx = 0 ∨ c.codeOf p idx = 1) := rfl

/-- Boolean membership in the canonical second relation `R₂` for class `p` and line `idx`. -/
def TwoRelCase.inRel2 (c : TwoRelCase) (p : Fin 4) (idx : Fin 10) : Bool :=
  decide (c.codeOf p idx = 0 ∨ c.codeOf p idx = 2)

/-- Definitional unfolding of `TwoRelCase.inRel2`. -/
lemma TwoRelCase.inRel2_def (c : TwoRelCase) (p : Fin 4) (idx : Fin 10) :
    c.inRel2 p idx = decide (c.codeOf p idx = 0 ∨ c.codeOf p idx = 2) := rfl

/-- In all five cases, `c.inRel1 p idx` holds if and only if `idx.1 < 4`. -/
@[simp, grind =] lemma TwoRelCase.inRel1_eq_decide_lt_four (c : TwoRelCase) (p : Fin 4)
    (idx : Fin 10) : c.inRel1 p idx = decide (idx.1 < 4) := by
  cases c <;> fin_cases p <;> fin_cases idx <;> decide

/-- Canonical first relation `R₁` on `Fin 40` for `c : TwoRelCase`. -/
def TwoRelCase.rel1 (c : TwoRelCase) : Set (Fin 40) :=
  {l : Fin 40 | c.inRel1 ⟨l.1 / 10, by omega⟩ ⟨l.1 % 10, by omega⟩ = true}

/-- Definitional unfolding of `TwoRelCase.rel1`. -/
lemma TwoRelCase.rel1_def (c : TwoRelCase) :
    c.rel1 = {l : Fin 40 | c.inRel1 ⟨l.1 / 10, by omega⟩ ⟨l.1 % 10, by omega⟩ = true} := rfl

/-- Membership characterization for `TwoRelCase.rel1`. -/
@[simp, grind =] lemma TwoRelCase.mem_rel1_iff (c : TwoRelCase) (l : Fin 40) :
    l ∈ c.rel1 ↔ c.inRel1 ⟨l.1 / 10, by omega⟩ ⟨l.1 % 10, by omega⟩ = true := Iff.rfl

/-- Canonical second relation `R₂` on `Fin 40` for `c : TwoRelCase`. -/
def TwoRelCase.rel2 (c : TwoRelCase) : Set (Fin 40) :=
  {l : Fin 40 | c.inRel2 ⟨l.1 / 10, by omega⟩ ⟨l.1 % 10, by omega⟩ = true}

/-- Definitional unfolding of `TwoRelCase.rel2`. -/
lemma TwoRelCase.rel2_def (c : TwoRelCase) :
    c.rel2 = {l : Fin 40 | c.inRel2 ⟨l.1 / 10, by omega⟩ ⟨l.1 % 10, by omega⟩ = true} := rfl

/-- Membership characterization for `TwoRelCase.rel2`. -/
@[simp, grind =] lemma TwoRelCase.mem_rel2_iff (c : TwoRelCase) (l : Fin 40) :
    l ∈ c.rel2 ↔ c.inRel2 ⟨l.1 / 10, by omega⟩ ⟨l.1 % 10, by omega⟩ = true := Iff.rfl

/-- Canonical first relation `R₁` transported onto `Configuration.MOLSLine (molsPairToFamily A B)`.
-/
def TwoRelCase.molsRel1 (c : TwoRelCase) (A B : LatinSquare (Fin 10)) :
    Set (Configuration.MOLSLine (molsPairToFamily A B)) :=
  {l | (fin40EquivMOLSLine A B).symm l ∈ c.rel1}

/-- Definitional unfolding of `TwoRelCase.molsRel1`. -/
lemma TwoRelCase.molsRel1_def (c : TwoRelCase) (A B : LatinSquare (Fin 10)) :
    c.molsRel1 A B = {l | (fin40EquivMOLSLine A B).symm l ∈ c.rel1} := rfl

/-- Membership characterization for `TwoRelCase.molsRel1`. -/
@[simp, grind =] lemma TwoRelCase.mem_molsRel1_iff (c : TwoRelCase) (A B : LatinSquare (Fin 10))
    (l : Configuration.MOLSLine (molsPairToFamily A B)) :
    l ∈ c.molsRel1 A B ↔ (fin40EquivMOLSLine A B).symm l ∈ c.rel1 := Iff.rfl

/-- Canonical second relation `R₂` transported onto
`Configuration.MOLSLine (molsPairToFamily A B)`. -/
def TwoRelCase.molsRel2 (c : TwoRelCase) (A B : LatinSquare (Fin 10)) :
    Set (Configuration.MOLSLine (molsPairToFamily A B)) :=
  {l | (fin40EquivMOLSLine A B).symm l ∈ c.rel2}

/-- Definitional unfolding of `TwoRelCase.molsRel2`. -/
lemma TwoRelCase.molsRel2_def (c : TwoRelCase) (A B : LatinSquare (Fin 10)) :
    c.molsRel2 A B = {l | (fin40EquivMOLSLine A B).symm l ∈ c.rel2} := rfl

/-- Membership characterization for `TwoRelCase.molsRel2`. -/
@[simp, grind =] lemma TwoRelCase.mem_molsRel2_iff (c : TwoRelCase) (A B : LatinSquare (Fin 10))
    (l : Configuration.MOLSLine (molsPairToFamily A B)) :
    l ∈ c.molsRel2 A B ↔ (fin40EquivMOLSLine A B).symm l ∈ c.rel2 := Iff.rfl

@[grind =] lemma TwoRelCase.mem_molsRel1_vertical (c : TwoRelCase)
    (A B : LatinSquare (Fin 10)) (i : Fin 10) : .vertical i ∈ c.molsRel1 A B ↔
      c.inRel1 0 i = true := by simp [Nat.div_eq_of_lt i.2, Nat.mod_eq_of_lt i.2]

@[grind =] lemma TwoRelCase.mem_molsRel1_horizontal (c : TwoRelCase)
    (A B : LatinSquare (Fin 10)) (j : Fin 10) : .horizontal j ∈ c.molsRel1 A B ↔
      c.inRel1 1 j = true := by
  simp [show (10 + j.1) / 10 = 1 by omega, show (10 + j.1) % 10 = j.1 by omega]

@[grind =] lemma TwoRelCase.mem_molsRel1_symbol_zero (c : TwoRelCase)
    (A B : LatinSquare (Fin 10)) (s : Fin 10) : .symbol 0 s ∈ c.molsRel1 A B ↔
      c.inRel1 2 s = true := by
  simp [show (20 + s.1) / 10 = 2 by omega, show (20 + s.1) % 10 = s.1 by omega]

@[grind =] lemma TwoRelCase.mem_molsRel1_symbol_one (c : TwoRelCase)
    (A B : LatinSquare (Fin 10)) (t : Fin 10) : .symbol 1 t ∈ c.molsRel1 A B ↔
      c.inRel1 3 t = true := by
  simp [show (30 + t.1) / 10 = 3 by omega, show (30 + t.1) % 10 = t.1 by omega]

@[grind =] lemma TwoRelCase.mem_molsRel2_vertical (c : TwoRelCase)
    (A B : LatinSquare (Fin 10)) (i : Fin 10) : .vertical i ∈ c.molsRel2 A B ↔
      c.inRel2 0 i = true := by simp [Nat.div_eq_of_lt i.2, Nat.mod_eq_of_lt i.2]

@[grind =] lemma TwoRelCase.mem_molsRel2_horizontal (c : TwoRelCase)
    (A B : LatinSquare (Fin 10)) (j : Fin 10) : .horizontal j ∈ c.molsRel2 A B ↔
      c.inRel2 1 j = true := by
  simp [show (10 + j.1) / 10 = 1 by omega, show (10 + j.1) % 10 = j.1 by omega]

@[grind =] lemma TwoRelCase.mem_molsRel2_symbol_zero (c : TwoRelCase)
    (A B : LatinSquare (Fin 10)) (s : Fin 10) : .symbol 0 s ∈ c.molsRel2 A B ↔
      c.inRel2 2 s = true := by
  simp [show (20 + s.1) / 10 = 2 by omega, show (20 + s.1) % 10 = s.1 by omega]

@[grind =] lemma TwoRelCase.mem_molsRel2_symbol_one (c : TwoRelCase)
    (A B : LatinSquare (Fin 10)) (t : Fin 10) : .symbol 1 t ∈ c.molsRel2 A B ↔
      c.inRel2 3 t = true := by
  simp [show (30 + t.1) / 10 = 3 by omega, show (30 + t.1) % 10 = t.1 by omega]

private lemma TwoRelCase.mem_rel1_fin4Prod (c : TwoRelCase) (p : Fin 4) (idx : Fin 10) :
    fin4ProdFin10EquivFin40 (p, idx) ∈ c.rel1 ↔ c.inRel1 p idx = true := by
  have hd : (⟨(fin4ProdFin10EquivFin40 (p, idx)).1 / 10, by omega⟩ : Fin 4) = p :=
    Fin.ext <| by dsimp [fin4ProdFin10EquivFin40]; omega
  have hm : (⟨(fin4ProdFin10EquivFin40 (p, idx)).1 % 10, by omega⟩ : Fin 10) = idx :=
    Fin.ext <| by dsimp [fin4ProdFin10EquivFin40]; omega
  rw [mem_rel1_iff, hd, hm]

private lemma TwoRelCase.mem_rel2_fin4Prod (c : TwoRelCase) (p : Fin 4) (idx : Fin 10) :
    fin4ProdFin10EquivFin40 (p, idx) ∈ c.rel2 ↔ c.inRel2 p idx = true := by
  have hd : (⟨(fin4ProdFin10EquivFin40 (p, idx)).1 / 10, by omega⟩ : Fin 4) = p :=
    Fin.ext <| by dsimp [fin4ProdFin10EquivFin40]; omega
  have hm : (⟨(fin4ProdFin10EquivFin40 (p, idx)).1 % 10, by omega⟩ : Fin 10) = idx :=
    Fin.ext <| by dsimp [fin4ProdFin10EquivFin40]; omega
  rw [mem_rel2_iff, hd, hm]

/-- Predicate asserting that `(A, B)` is an orthogonal pair of Latin squares of order `10`
whose `4`-net admits the canonical two-relation normal form `c : TwoRelCase`. -/
def IsCaseMOLS (c : TwoRelCase) (A B : LatinSquare (Fin 10)) : Prop :=
  A.Orthogonal B ∧
    Configuration.IsBinaryRelation (Fin 10 × Fin 10)
      (Configuration.MOLSLine (molsPairToFamily A B)) (c.molsRel1 A B) ∧
    Configuration.IsBinaryRelation (Fin 10 × Fin 10)
      (Configuration.MOLSLine (molsPairToFamily A B)) (c.molsRel2 A B)

/-- Definitional unfolding of `IsCaseMOLS`. -/
lemma isCaseMOLS_def (c : TwoRelCase) (A B : LatinSquare (Fin 10)) :
    IsCaseMOLS c A B = (A.Orthogonal B ∧
      Configuration.IsBinaryRelation (Fin 10 × Fin 10)
        (Configuration.MOLSLine (molsPairToFamily A B)) (c.molsRel1 A B) ∧
      Configuration.IsBinaryRelation (Fin 10 × Fin 10)
        (Configuration.MOLSLine (molsPairToFamily A B)) (c.molsRel2 A B)) := rfl

/-- Equivalence characterization of `IsCaseMOLS`. -/
@[simp, grind =] lemma isCaseMOLS_iff (c : TwoRelCase) (A B : LatinSquare (Fin 10)) :
    IsCaseMOLS c A B ↔ A.Orthogonal B ∧
      Configuration.IsBinaryRelation (Fin 10 × Fin 10)
        (Configuration.MOLSLine (molsPairToFamily A B)) (c.molsRel1 A B) ∧
      Configuration.IsBinaryRelation (Fin 10 × Fin 10)
        (Configuration.MOLSLine (molsPairToFamily A B)) (c.molsRel2 A B) := Iff.rfl

private lemma pairBoolCode_eq_iff (a1 b1 a2 b2 c1 d1 c2 d2 : Bool) :
    (if a1 == b1 then (if a2 == b2 then (0 : Fin 4) else 1) else (if a2 == b2 then 2 else 3)) =
      (if c1 == d1 then (if c2 == d2 then 0 else 1) else (if c2 == d2 then 2 else 3)) ↔
      (a1 == b1) = (c1 == d1) ∧ (a2 == b2) = (c2 == d2) := by
  cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;>
    cases c1 <;> cases d1 <;> cases c2 <;> cases d2 <;> decide

/-- Delisle's `(row, column)` relational class label `RC(i, j) ∈ {0, 1, 2, 3}`. -/
def rcCode (c : TwoRelCase) (i j : Fin 10) : Fin 4 :=
  if (c.inRel1 0 i == c.inRel1 1 j) then (if (c.inRel2 0 i == c.inRel2 1 j) then 0 else 1)
  else (if (c.inRel2 0 i == c.inRel2 1 j) then 2 else 3)

/-- Definitional unfolding of `rcCode`. -/
lemma rcCode_def (c : TwoRelCase) (i j : Fin 10) : rcCode c i j =
    if (c.inRel1 0 i == c.inRel1 1 j) then (if (c.inRel2 0 i == c.inRel2 1 j) then 0 else 1)
    else (if (c.inRel2 0 i == c.inRel2 1 j) then 2 else 3) := rfl

/-- Delisle's `(s, t)` symbol-pair relational class label `ST(s, t) ∈ {0, 1, 2, 3}`. -/
def stCode (c : TwoRelCase) (s t : Fin 10) : Fin 4 :=
  if (c.inRel1 2 s == c.inRel1 3 t) then (if (c.inRel2 2 s == c.inRel2 3 t) then 0 else 1)
  else (if (c.inRel2 2 s == c.inRel2 3 t) then 2 else 3)

/-- Definitional unfolding of `stCode`. -/
lemma stCode_def (c : TwoRelCase) (s t : Fin 10) : stCode c s t =
    if (c.inRel1 2 s == c.inRel1 3 t) then (if (c.inRel2 2 s == c.inRel2 3 t) then 0 else 1)
    else (if (c.inRel2 2 s == c.inRel2 3 t) then 2 else 3) := rfl

private def lineAtPoint (A B : LatinSquare (Fin 10)) (i j : Fin 10) :
    Fin 4 → Configuration.MOLSLine (molsPairToFamily A B)
  | ⟨0, _⟩ => .vertical i | ⟨1, _⟩ => .horizontal j
  | ⟨2, _⟩ => .symbol 0 (A i j) | ⟨3, _⟩ => .symbol 1 (B i j)
  | ⟨_ + 4, hk⟩ => False.elim (by omega)

private lemma lineAtPoint_injective (A B : LatinSquare (Fin 10)) (i j : Fin 10) :
    Function.Injective (lineAtPoint A B i j) := by
  intro p q h; fin_cases p <;> fin_cases q <;> simp [lineAtPoint] at h <;> rfl

private lemma mem_molsLine_iff_exists_lineAtPoint {A B : LatinSquare (Fin 10)} {i j : Fin 10}
    {l : Configuration.MOLSLine (molsPairToFamily A B)} :
    (i, j) ∈ l ↔ ∃ p : Fin 4, l = lineAtPoint A B i j p := by
  constructor
  · intro hl; cases l with
    | vertical x => obtain rfl : i = x := hl; exact ⟨0, rfl⟩
    | horizontal y => obtain rfl : j = y := hl; exact ⟨1, rfl⟩
    | symbol k s =>
      fin_cases k
      · obtain rfl : A i j = s := hl; exact ⟨2, rfl⟩
      · obtain rfl : B i j = s := hl; exact ⟨3, rfl⟩
  · rintro ⟨p, rfl⟩; fin_cases p <;> rfl

private lemma even_card_fin4_bool_iff (b0 b1 b2 b3 : Bool) :
    Even (Nat.card {p : Fin 4 // ![b0, b1, b2, b3] p = true}) ↔
      (b0 == b1) = (b2 == b3) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

private lemma even_card_molsLine_point_iff (A B : LatinSquare (Fin 10))
    (R : Set (Configuration.MOLSLine (molsPairToFamily A B))) (i j : Fin 10)
    (b0 b1 b2 b3 : Bool)
    (h0 : lineAtPoint A B i j 0 ∈ R ↔ b0 = true) (h1 : lineAtPoint A B i j 1 ∈ R ↔ b1 = true)
    (h2 : lineAtPoint A B i j 2 ∈ R ↔ b2 = true) (h3 : lineAtPoint A B i j 3 ∈ R ↔ b3 = true) :
    Even (Nat.card {l : Configuration.MOLSLine (molsPairToFamily A B) //
      l ∈ R ∧ (i, j) ∈ l}) ↔ (b0 == b1) = (b2 == b3) := by
  let e : {p : Fin 4 // ![b0, b1, b2, b3] p = true} ≃
      {l : Configuration.MOLSLine (molsPairToFamily A B) // l ∈ R ∧ (i, j) ∈ l} :=
    { toFun := fun ⟨p, hp⟩ ↦ ⟨lineAtPoint A B i j p,
        (by fin_cases p <;> [exact h0.mpr hp; exact h1.mpr hp;
          exact h2.mpr hp; exact h3.mpr hp]),
        mem_molsLine_iff_exists_lineAtPoint.mpr ⟨p, rfl⟩⟩
      invFun := fun l ↦
        let p := Classical.choose (mem_molsLine_iff_exists_lineAtPoint.mp l.2.2)
        have hlR : lineAtPoint A B i j p ∈ R :=
          (Classical.choose_spec (mem_molsLine_iff_exists_lineAtPoint.mp l.2.2)) ▸ l.2.1
        ⟨p, match p, hlR with
          | ⟨0, _⟩, hlR => h0.mp hlR | ⟨1, _⟩, hlR => h1.mp hlR
          | ⟨2, _⟩, hlR => h2.mp hlR | ⟨3, _⟩, hlR => h3.mp hlR
          | ⟨_ + 4, hk⟩, _ => False.elim (by omega)⟩
      left_inv := fun p ↦ Subtype.ext <| lineAtPoint_injective A B i j
        (Classical.choose_spec (mem_molsLine_iff_exists_lineAtPoint.mp
          (mem_molsLine_iff_exists_lineAtPoint.mpr ⟨p.1, rfl⟩))).symm
      right_inv := fun l ↦ Subtype.ext <|
        (Classical.choose_spec (mem_molsLine_iff_exists_lineAtPoint.mp l.2.2)).symm }
  rw [← Nat.card_congr e]; exact even_card_fin4_bool_iff b0 b1 b2 b3

/-- **Relation encoding criterion**: an orthogonal pair `(A, B)` of order `10` satisfies
`IsCaseMOLS c A B` iff `rcCode c i j = stCode c (A i j) (B i j)` for all `i, j`. -/
theorem isCaseMOLS_iff_rc_eq_st (c : TwoRelCase) {A B : LatinSquare (Fin 10)}
    (hAB : A.Orthogonal B) :
    IsCaseMOLS c A B ↔ ∀ i j : Fin 10, rcCode c i j = stCode c (A i j) (B i j) := by
  rw [isCaseMOLS_iff, and_iff_right hAB, Configuration.isBinaryRelation_iff,
    Configuration.isBinaryRelation_iff]
  have hr1 : ∀ i j : Fin 10,
      Even (Nat.card {l : Configuration.MOLSLine (molsPairToFamily A B) //
        l ∈ c.molsRel1 A B ∧ (i, j) ∈ l}) ↔
      (c.inRel1 0 i == c.inRel1 1 j) = (c.inRel1 2 (A i j) == c.inRel1 3 (B i j)) := fun i j ↦
    even_card_molsLine_point_iff A B (c.molsRel1 A B) i j _ _ _ _
      (c.mem_molsRel1_vertical A B i) (c.mem_molsRel1_horizontal A B j)
      (c.mem_molsRel1_symbol_zero A B (A i j)) (c.mem_molsRel1_symbol_one A B (B i j))
  have hr2 : ∀ i j : Fin 10,
      Even (Nat.card {l : Configuration.MOLSLine (molsPairToFamily A B) //
        l ∈ c.molsRel2 A B ∧ (i, j) ∈ l}) ↔
      (c.inRel2 0 i == c.inRel2 1 j) = (c.inRel2 2 (A i j) == c.inRel2 3 (B i j)) := fun i j ↦
    even_card_molsLine_point_iff A B (c.molsRel2 A B) i j _ _ _ _
      (c.mem_molsRel2_vertical A B i) (c.mem_molsRel2_horizontal A B j)
      (c.mem_molsRel2_symbol_zero A B (A i j)) (c.mem_molsRel2_symbol_one A B (B i j))
  refine ⟨fun ⟨h1, h2⟩ i j ↦ by
      rw [rcCode_def, stCode_def, pairBoolCode_eq_iff]
      exact ⟨(hr1 i j).mp (h1 (i, j)), (hr2 i j).mp (h2 (i, j))⟩,
    fun hrc ↦ ⟨fun ⟨i, j⟩ ↦ ?_, fun ⟨i, j⟩ ↦ ?_⟩⟩
  · have h := hrc i j; rw [rcCode_def, stCode_def, pairBoolCode_eq_iff] at h
    exact (hr1 i j).mpr h.1
  · have h := hrc i j; rw [rcCode_def, stCode_def, pairBoolCode_eq_iff] at h
    exact (hr2 i j).mpr h.2

end TwoRelationCases

/-! ### Isomorphism invariance, `IsCaseMOLS` nontriviality, and Cases 1–5 reduction -/

section ClassificationWLOG

/-- Incidence isomorphisms preserve and reflect `Configuration.IsBinaryRelation`. -/
theorem iso_isBinaryRelation_iff {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁] [Membership P₂ L₂]
    (e : Configuration.Iso P₁ L₁ P₂ L₂) (R : Set L₁) :
    Configuration.IsBinaryRelation P₂ L₂ (e.lineEquiv '' R) ↔
      Configuration.IsBinaryRelation P₁ L₁ R := by
  rw [Configuration.isBinaryRelation_iff, Configuration.isBinaryRelation_iff]
  have heq : ∀ p : P₁,
      Nat.card {l : L₂ // l ∈ e.lineEquiv '' R ∧ e.pointEquiv p ∈ l} =
        Nat.card {l : L₁ // l ∈ R ∧ p ∈ l} := fun p ↦
    Nat.card_congr ⟨fun l ↦ ⟨e.lineEquiv.symm l.1,
        by rcases l.2.1 with ⟨l₀, hl₀, hl₀eq⟩; rwa [← hl₀eq, e.lineEquiv.symm_apply_apply],
        e.pointEquiv_mem_iff.mp l.2.2⟩,
      fun l ↦ ⟨e.lineEquiv l.1, Set.mem_image_of_mem _ l.2.1, e.mem_iff.mpr l.2.2⟩,
      fun l ↦ Subtype.ext (e.lineEquiv.apply_symm_apply l.1),
      fun l ↦ Subtype.ext (e.lineEquiv.symm_apply_apply l.1)⟩
  exact ⟨fun h p ↦ (heq p) ▸ h (e.pointEquiv p), fun h p₂ ↦ by
    obtain ⟨p, rfl⟩ := e.pointEquiv.surjective p₂; exact (heq p).symm ▸ h p⟩

/-- Every trivial binary relation in a `4`-net(10) contains either `0` or `10` lines in each
parallel class. -/
theorem isTrivialRelation_relationType_eq_zero_or_ten (P L : Type*) [Membership P L]
    [Configuration.IsNet P L 4 10] {R : Set L}
    (hR : Configuration.IsTrivialRelation P L 4 10 R) (a : Fin 4) :
    relationType P L 4 10 R a = 0 ∨ relationType P L 4 10 R a = 10 := by
  classical
  have : Finite L := Configuration.IsNet.finite_lines (P := P) (k := 4) (n := 10)
  cases nonempty_fintype L
  rw [Configuration.isTrivialRelation_iff,
    Configuration.trivialRelationSubmodule_eq_classConstantEven] at hR
  obtain ⟨u, _, hu⟩ := hR
  rcases zmod_two_cases (u a) with hua | hua
  · left
    rw [relationType_apply, Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨l, hlR, hla⟩ ↦ by
      have h1 := hu l
      rw [Configuration.lineIndicator_apply_of_mem hlR, hla, hua] at h1
      exact absurd h1 (by decide)⟩
  · right
    have hmem : ∀ l : L, Configuration.IsNet.parallelClass P L 4 10 l = a → l ∈ R := by
      intro l hl; have h1 := hu l; rw [hl, hua] at h1; by_contra hnot
      rw [Configuration.lineIndicator_apply_of_notMem hnot] at h1; exact absurd h1 (by decide)
    rw [relationType_apply]
    exact (Nat.card_congr ⟨fun x ↦ ⟨x.1, x.2.2⟩, fun x ↦ ⟨x.1, hmem x.1 x.2, x.2⟩,
      fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩).trans
      (Configuration.IsNet.card_parallelClass_eq P L 4 10 a)

private lemma relationType_vertical_eq {A B : LatinSquare (Fin 10)}
    [Configuration.IsNet (Fin 10 × Fin 10) (Configuration.MOLSLine (molsPairToFamily A B)) 4 10]
    (R : Set (Configuration.MOLSLine (molsPairToFamily A B))) :
    relationType (Fin 10 × Fin 10) (Configuration.MOLSLine (molsPairToFamily A B)) 4 10 R
      (Configuration.IsNet.parallelClass (Fin 10 × Fin 10)
        (Configuration.MOLSLine (molsPairToFamily A B)) 4 10 (.vertical 0)) =
      Nat.card {i : Fin 10 // .vertical i ∈ R} := by
  rw [relationType_apply]
  have hnot : ∀ l : Configuration.MOLSLine (molsPairToFamily A B),
      Configuration.IsNet.parallelClass (Fin 10 × Fin 10)
        (Configuration.MOLSLine (molsPairToFamily A B)) 4 10 l =
      Configuration.IsNet.parallelClass (Fin 10 × Fin 10)
        (Configuration.MOLSLine (molsPairToFamily A B)) 4 10 (.vertical 0) →
      ∃ i, l = .vertical i := fun l hla ↦ by
    have hpar := (Configuration.IsNet.parallelClass_eq_iff (P := Fin 10 × Fin 10)
      (L := Configuration.MOLSLine (molsPairToFamily A B)) (k := 4) (n := 10)).mp hla
    cases l with
    | vertical i => exact ⟨i, rfl⟩
    | horizontal j =>
      exfalso; rcases hpar with hne | hd
      · exact absurd hne (by simp)
      · exact hd (0, j) ⟨rfl, rfl⟩
    | symbol k s =>
      exfalso; rcases hpar with hne | hd
      · exact absurd hne (by simp)
      · exact hd (0, (molsPairToFamily A B k).ldiv 0 s)
          ⟨(molsPairToFamily A B k).apply_ldiv 0 s, rfl⟩
  let toF : {l : Configuration.MOLSLine (molsPairToFamily A B) // l ∈ R ∧
      Configuration.IsNet.parallelClass (Fin 10 × Fin 10)
        (Configuration.MOLSLine (molsPairToFamily A B)) 4 10 l =
      Configuration.IsNet.parallelClass (Fin 10 × Fin 10)
        (Configuration.MOLSLine (molsPairToFamily A B)) 4 10 (.vertical 0)} →
      {i : Fin 10 // .vertical i ∈ R}
    | ⟨.vertical i, hlR, _⟩ => ⟨i, hlR⟩
    | ⟨.horizontal j, _, hla⟩ => False.elim <| by
      obtain ⟨_, hi⟩ := hnot (.horizontal j) hla; exact absurd hi (by simp)
    | ⟨.symbol k s, _, hla⟩ => False.elim <| by
      obtain ⟨_, hi⟩ := hnot (.symbol k s) hla; exact absurd hi (by simp)
  refine Nat.card_congr ⟨toF, fun i ↦ ⟨.vertical i.1, i.2, ?_⟩, fun ⟨l, _, hla⟩ ↦ ?_,
    fun _ ↦ rfl⟩
  · rw [Configuration.IsNet.parallelClass_eq_iff (P := Fin 10 × Fin 10)
      (L := Configuration.MOLSLine (molsPairToFamily A B)) (k := 4) (n := 10)]
    by_cases hi : i.1 = (0 : Fin 10)
    · rw [hi]
    · exact Or.inr fun _ ⟨h1, h2⟩ ↦ hi (h1.symm.trans h2)
  · obtain ⟨_, rfl⟩ := hnot l hla; rfl

/-- Any orthogonal pair satisfying `IsCaseMOLS c A B` automatically yields two nontrivial,
`ZMod 2`-linearly independent binary relations `c.molsRel1 A B` and `c.molsRel2 A B`. -/
theorem IsCaseMOLS.nontrivial_and_linearIndependent {c : TwoRelCase} {A B : LatinSquare (Fin 10)}
    (h : IsCaseMOLS c A B) :
    let _ := isNet_molsPairToFamily h.1
    Configuration.IsNontrivialRelation (Fin 10 × Fin 10)
      (Configuration.MOLSLine (molsPairToFamily A B)) 4 10 (c.molsRel1 A B) ∧
    Configuration.IsNontrivialRelation (Fin 10 × Fin 10)
      (Configuration.MOLSLine (molsPairToFamily A B)) 4 10 (c.molsRel2 A B) ∧
    LinearIndependent (ZMod 2)
      ![Submodule.Quotient.mk (p := Configuration.trivialRelationSubmodule
            (Fin 10 × Fin 10) (Configuration.MOLSLine (molsPairToFamily A B)) 4 10)
          (Configuration.lineIndicator (c.molsRel1 A B)),
        Submodule.Quotient.mk (p := Configuration.trivialRelationSubmodule
            (Fin 10 × Fin 10) (Configuration.MOLSLine (molsPairToFamily A B)) 4 10)
          (Configuration.lineIndicator (c.molsRel2 A B))] := by
  classical
  let _ := isNet_molsPairToFamily h.1
  let a₀ := Configuration.IsNet.parallelClass (Fin 10 × Fin 10)
    (Configuration.MOLSLine (molsPairToFamily A B)) 4 10 (.vertical 0)
  have ht1 : relationType (Fin 10 × Fin 10)
      (Configuration.MOLSLine (molsPairToFamily A B)) 4 10 (c.molsRel1 A B) a₀ = 4 := by
    rw [relationType_vertical_eq, Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp only [TwoRelCase.mem_molsRel1_vertical]; cases c <;> decide
  have ht2 : relationType (Fin 10 × Fin 10)
      (Configuration.MOLSLine (molsPairToFamily A B)) 4 10 (c.molsRel2 A B) a₀ = 4 := by
    rw [relationType_vertical_eq, Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp only [TwoRelCase.mem_molsRel2_vertical]; cases c <;> decide
  have htsym : relationType (Fin 10 × Fin 10)
      (Configuration.MOLSLine (molsPairToFamily A B)) 4 10
      (symmDiff (c.molsRel1 A B) (c.molsRel2 A B)) a₀ = 4 ∨
      relationType (Fin 10 × Fin 10) (Configuration.MOLSLine (molsPairToFamily A B)) 4 10
        (symmDiff (c.molsRel1 A B) (c.molsRel2 A B)) a₀ = 6 := by
    rw [relationType_vertical_eq, Nat.card_eq_fintype_card, Fintype.card_subtype,
      show (Finset.univ.filter fun i : Fin 10 ↦
          .vertical i ∈ symmDiff (c.molsRel1 A B) (c.molsRel2 A B)) =
        Finset.univ.filter fun i : Fin 10 ↦ c.inRel1 0 i != c.inRel2 0 i from Finset.ext fun i ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_symmDiff,
            TwoRelCase.mem_molsRel1_vertical, TwoRelCase.mem_molsRel2_vertical]
          cases c.inRel1 0 i <;> cases c.inRel2 0 i <;> decide]
    cases c <;> decide
  have hnt1 : ¬ Configuration.IsTrivialRelation (Fin 10 × Fin 10)
      (Configuration.MOLSLine (molsPairToFamily A B)) 4 10 (c.molsRel1 A B) := fun htr ↦ by
    rcases isTrivialRelation_relationType_eq_zero_or_ten _ _ htr a₀ with _ | _ <;> omega
  have hnt2 : ¬ Configuration.IsTrivialRelation (Fin 10 × Fin 10)
      (Configuration.MOLSLine (molsPairToFamily A B)) 4 10 (c.molsRel2 A B) := fun htr ↦ by
    rcases isTrivialRelation_relationType_eq_zero_or_ten _ _ htr a₀ with _ | _ <;> omega
  have hntsym : ¬ Configuration.IsTrivialRelation (Fin 10 × Fin 10)
      (Configuration.MOLSLine (molsPairToFamily A B)) 4 10
      (symmDiff (c.molsRel1 A B) (c.molsRel2 A B)) := fun htr ↦ by
    rcases isTrivialRelation_relationType_eq_zero_or_ten _ _ htr a₀ with _ | _ <;> omega
  refine ⟨⟨h.2.1, hnt1⟩, ⟨h.2.2, hnt2⟩, ?_⟩
  rw [Configuration.isTrivialRelation_iff] at hnt1 hnt2 hntsym
  rw [lineIndicator_symmDiff] at hntsym
  rw [linearIndependent_quotient_two_iff]; exact ⟨hnt1, hnt2, hntsym⟩

private def twoRelCaseOfCount (k : ℕ) : TwoRelCase :=
  match k with | 4 => .case1 | 3 => .case2 | 2 => .case3 | 1 => .case4 | _ => .case5

private lemma classSizes_fst_of_count1 (k : ℕ) (hk : k ≤ 4) (p : Fin 4) :
    ((twoRelCaseOfCount k).classSizes p).1 = if p.1 < k then 1 else 2 := by
  interval_cases k <;> fin_cases p <;> decide

private lemma not_parallel_of_class_ne {P L : Type*} [Membership P L]
    [Configuration.IsNet P L 4 10] (l₁ l₂ : L)
    (hne : Configuration.IsNet.parallelClass P L 4 10 l₁ ≠
      Configuration.IsNet.parallelClass P L 4 10 l₂) :
    ¬ Configuration.Parallel P l₁ l₂ := fun hpar ↦
  hne ((Configuration.IsNet.parallelClass_eq_iff (P := P) (L := L)
    (k := 4) (n := 10)).mpr hpar)

private lemma gridPoint_eq_of_classes {P L : Type*} [Membership P L]
    [Configuration.IsNet P L 4 10] {p₁ p₂ : P} {c₁ c₂ : Fin 4} (hc : c₁ ≠ c₂) {l : L}
    (hl1 : p₁ ∈ l) (hl2 : p₂ ∈ l) (hlc : Configuration.IsNet.parallelClass P L 4 10 l = c₁)
    (heq : Configuration.IsNet.lineOfClass P L 4 10 p₁ c₂ =
      Configuration.IsNet.lineOfClass P L 4 10 p₂ c₂) : p₁ = p₂ :=
  (Configuration.IsNet.existsUnique_inter_of_not_parallel (k := 4) (n := 10)
    (not_parallel_of_class_ne l (Configuration.IsNet.lineOfClass P L 4 10 p₁ c₂)
      (by rw [hlc, Configuration.IsNet.parallelClass_lineOfClass]; exact hc))).unique
    ⟨hl1, Configuration.IsNet.mem_lineOfClass P L 4 10 p₁ c₂⟩
    ⟨hl2, by rw [heq]; exact Configuration.IsNet.mem_lineOfClass P L 4 10 p₂ c₂⟩

private noncomputable def gridEquivOfClassEquivs {P L : Type*} [Membership P L]
    [Configuration.IsNet P L 4 10] (σ : Equiv.Perm (Fin 4))
    (eClass : ∀ p : Fin 4, {l : L // Configuration.IsNet.parallelClass P L 4 10 l = σ p} ≃
      Fin 10) : Fin 10 × Fin 10 ≃ P where
  toFun ij :=
    let l0 := (eClass 0).symm ij.1; let l1 := (eClass 1).symm ij.2
    (Configuration.IsNet.existsUnique_inter_of_not_parallel (k := 4) (n := 10)
      (not_parallel_of_class_ne l0.1 l1.1
        (by rw [l0.2, l1.2]; exact σ.injective.ne (by decide)))).choose
  invFun p :=
    (eClass 0 ⟨Configuration.IsNet.lineOfClass P L 4 10 p (σ 0),
        Configuration.IsNet.parallelClass_lineOfClass P L 4 10 p (σ 0)⟩,
      eClass 1 ⟨Configuration.IsNet.lineOfClass P L 4 10 p (σ 1),
        Configuration.IsNet.parallelClass_lineOfClass P L 4 10 p (σ 1)⟩)
  left_inv ij := by
    dsimp only; let l0 := (eClass 0).symm ij.1; let l1 := (eClass 1).symm ij.2
    have hspec := (Configuration.IsNet.existsUnique_inter_of_not_parallel (k := 4) (n := 10)
      (not_parallel_of_class_ne l0.1 l1.1
        (by rw [l0.2, l1.2]; exact σ.injective.ne (by decide)))).choose_spec.1
    rw [show (⟨Configuration.IsNet.lineOfClass P L 4 10 _ (σ 0),
          Configuration.IsNet.parallelClass_lineOfClass P L 4 10 _ (σ 0)⟩ :
          {l : L // Configuration.IsNet.parallelClass P L 4 10 l = σ 0}) = l0 from Subtype.ext <|
        ((Configuration.IsNet.eq_lineOfClass_iff (P := P) (L := L) (k := 4) (n := 10)).mpr
          ⟨l0.2, hspec.1⟩).symm,
      show (⟨Configuration.IsNet.lineOfClass P L 4 10 _ (σ 1),
          Configuration.IsNet.parallelClass_lineOfClass P L 4 10 _ (σ 1)⟩ :
          {l : L // Configuration.IsNet.parallelClass P L 4 10 l = σ 1}) = l1 from Subtype.ext <|
        ((Configuration.IsNet.eq_lineOfClass_iff (P := P) (L := L) (k := 4) (n := 10)).mpr
          ⟨l1.2, hspec.2⟩).symm]
    exact Prod.ext ((eClass 0).apply_symm_apply ij.1) ((eClass 1).apply_symm_apply ij.2)
  right_inv p := by
    dsimp only
    set l0 := (eClass 0).symm (eClass 0 ⟨Configuration.IsNet.lineOfClass P L 4 10 p (σ 0),
      Configuration.IsNet.parallelClass_lineOfClass P L 4 10 p (σ 0)⟩)
    set l1 := (eClass 1).symm (eClass 1 ⟨Configuration.IsNet.lineOfClass P L 4 10 p (σ 1),
      Configuration.IsNet.parallelClass_lineOfClass P L 4 10 p (σ 1)⟩)
    have hm0 : p ∈ l0.1 := (show l0 = ⟨Configuration.IsNet.lineOfClass P L 4 10 p (σ 0), _⟩ from
      (eClass 0).symm_apply_apply _) ▸ Configuration.IsNet.mem_lineOfClass P L 4 10 p (σ 0)
    have hm1 : p ∈ l1.1 := (show l1 = ⟨Configuration.IsNet.lineOfClass P L 4 10 p (σ 1), _⟩ from
      (eClass 1).symm_apply_apply _) ▸ Configuration.IsNet.mem_lineOfClass P L 4 10 p (σ 1)
    exact ((Configuration.IsNet.existsUnique_inter_of_not_parallel (k := 4) (n := 10)
      (not_parallel_of_class_ne l0.1 l1.1
        (by rw [l0.2, l1.2]; exact σ.injective.ne (by decide)))).choose_spec.2
      p ⟨hm0, hm1⟩).symm

private lemma mem_gridEquiv_line_coord {P L : Type*} [Membership P L]
    [Configuration.IsNet P L 4 10] (σ : Equiv.Perm (Fin 4))
    (eClass : ∀ p : Fin 4, {l : L // Configuration.IsNet.parallelClass P L 4 10 l = σ p} ≃
      Fin 10) (i j : Fin 10) :
    gridEquivOfClassEquivs σ eClass (i, j) ∈ ((eClass 0).symm i).1 ∧
    gridEquivOfClassEquivs σ eClass (i, j) ∈ ((eClass 1).symm j).1 :=
  (Configuration.IsNet.existsUnique_inter_of_not_parallel (k := 4) (n := 10)
    (not_parallel_of_class_ne ((eClass 0).symm i).1 ((eClass 1).symm j).1
      (by rw [((eClass 0).symm i).2, ((eClass 1).symm j).2]; exact σ.injective.ne (by decide))))
    |>.choose_spec.1

private noncomputable def latinSquareOfClass {P L : Type*} [Membership P L]
    [Configuration.IsNet P L 4 10] (σ : Equiv.Perm (Fin 4))
    (eClass : ∀ p : Fin 4, {l : L // Configuration.IsNet.parallelClass P L 4 10 l = σ p} ≃
      Fin 10) (k : Fin 4) (hk0 : k ≠ 0) (hk1 : k ≠ 1) : LatinSquare (Fin 10) where
  toFun i j := eClass k ⟨Configuration.IsNet.lineOfClass P L 4 10
      (gridEquivOfClassEquivs σ eClass (i, j)) (σ k),
    Configuration.IsNet.parallelClass_lineOfClass P L 4 10 _ _⟩
  row_bijective i := Finite.injective_iff_bijective.mp fun j₁ j₂ hj ↦
    (Prod.mk.inj ((gridEquivOfClassEquivs σ eClass).injective <| gridPoint_eq_of_classes
      (σ.injective.ne hk0.symm) (mem_gridEquiv_line_coord σ eClass i j₁).1
      (mem_gridEquiv_line_coord σ eClass i j₂).1 ((eClass 0).symm i).2
      (congrArg Subtype.val ((eClass k).injective hj)))).2
  col_bijective j := Finite.injective_iff_bijective.mp fun i₁ i₂ hi ↦
    (Prod.mk.inj ((gridEquivOfClassEquivs σ eClass).injective <| gridPoint_eq_of_classes
      (σ.injective.ne hk1.symm) (mem_gridEquiv_line_coord σ eClass i₁ j).2
      (mem_gridEquiv_line_coord σ eClass i₂ j).2 ((eClass 1).symm j).2
      (congrArg Subtype.val ((eClass k).injective hi)))).1

private lemma orthogonal_latinSquareOfClass {P L : Type*} [Membership P L]
    [Configuration.IsNet P L 4 10] (σ : Equiv.Perm (Fin 4))
    (eClass : ∀ p : Fin 4, {l : L // Configuration.IsNet.parallelClass P L 4 10 l = σ p} ≃
      Fin 10) :
    (latinSquareOfClass σ eClass 2 (by decide) (by decide)).Orthogonal
      (latinSquareOfClass σ eClass 3 (by decide) (by decide)) := by
  rw [LatinSquare.orthogonal_iff_injective]; rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  obtain ⟨h2, h3⟩ := Prod.mk.inj h
  have hl2 : Configuration.IsNet.lineOfClass P L 4 10
      (gridEquivOfClassEquivs σ eClass (i₁, j₁)) (σ 2) =
      Configuration.IsNet.lineOfClass P L 4 10
      (gridEquivOfClassEquivs σ eClass (i₂, j₂)) (σ 2) :=
    congrArg Subtype.val ((eClass 2).injective h2)
  exact (gridEquivOfClassEquivs σ eClass).injective <| gridPoint_eq_of_classes
    (σ.injective.ne (by decide : (2 : Fin 4) ≠ 3))
    (Configuration.IsNet.mem_lineOfClass P L 4 10 _ _)
    (by rw [hl2]; exact Configuration.IsNet.mem_lineOfClass P L 4 10 _ _)
    (Configuration.IsNet.parallelClass_lineOfClass P L 4 10 _ _)
    (congrArg Subtype.val ((eClass 3).injective h3))

private lemma prod_eClass_eq {P L : Type*} [Membership P L] [Configuration.IsNet P L 4 10]
    (σ : Equiv.Perm (Fin 4))
    (eClass : ∀ p : Fin 4, {l : L // Configuration.IsNet.parallelClass P L 4 10 l = σ p} ≃
      Fin 10) (p p' : Fin 4) (idx : Fin 10) (hp : p' = p)
    (h' : Configuration.IsNet.parallelClass P L 4 10 ((eClass p).symm idx).1 = σ p') :
    (p', eClass p' ⟨((eClass p).symm idx).1, h'⟩) = (p, idx) := by
  rcases hp with rfl; exact Prod.ext rfl ((eClass p').apply_symm_apply idx)

private noncomputable def lineEquiv40OfClassEquivs {P L : Type*} [Membership P L]
    [Configuration.IsNet P L 4 10] (σ : Equiv.Perm (Fin 4))
    (eClass : ∀ p : Fin 4, {l : L // Configuration.IsNet.parallelClass P L 4 10 l = σ p} ≃
      Fin 10) : L ≃ Fin 40 where
  toFun l :=
    let p := σ.symm (Configuration.IsNet.parallelClass P L 4 10 l)
    fin4ProdFin10EquivFin40 (p, eClass p ⟨l, (σ.apply_symm_apply
      (Configuration.IsNet.parallelClass P L 4 10 l)).symm⟩)
  invFun k := ((eClass (fin4ProdFin10EquivFin40.symm k).1).symm
    (fin4ProdFin10EquivFin40.symm k).2).1
  left_inv l := by
    dsimp only; rw [Equiv.symm_apply_apply]
    exact congrArg Subtype.val ((eClass _).symm_apply_apply _)
  right_inv k := by
    dsimp only; set p := (fin4ProdFin10EquivFin40.symm k).1
    set idx := (fin4ProdFin10EquivFin40.symm k).2
    have hpar : σ.symm (Configuration.IsNet.parallelClass P L 4 10
        ((eClass p).symm idx).1) = p := by rw [((eClass p).symm idx).2, σ.symm_apply_apply]
    rw [prod_eClass_eq σ eClass p _ idx hpar]; exact fin4ProdFin10EquivFin40.apply_symm_apply k

private lemma lineEquiv40_eq_of_class {P L : Type*} [Membership P L]
    [Configuration.IsNet P L 4 10] (σ : Equiv.Perm (Fin 4))
    (eClass : ∀ p : Fin 4, {l : L // Configuration.IsNet.parallelClass P L 4 10 l = σ p} ≃
      Fin 10) (l : L) (p : Fin 4) (hl : Configuration.IsNet.parallelClass P L 4 10 l = σ p) :
    lineEquiv40OfClassEquivs σ eClass l = fin4ProdFin10EquivFin40 (p, eClass p ⟨l, hl⟩) := by
  obtain rfl : p = σ.symm (Configuration.IsNet.parallelClass P L 4 10 l) := by
    rw [hl, σ.symm_apply_apply]
  rfl

private lemma isoOfClassEquivs_coord_iff {P L : Type*} [Membership P L]
    [Configuration.IsNet P L 4 10] (σ : Equiv.Perm (Fin 4))
    (eClass : ∀ p : Fin 4, {l : L // Configuration.IsNet.parallelClass P L 4 10 l = σ p} ≃
      Fin 10) (k : Fin 4) (coord : Fin 10) {pt : P} {l : L}
    (hl : Configuration.IsNet.parallelClass P L 4 10 l = σ k)
    (hpt : pt ∈ ((eClass k).symm coord).1) : coord = eClass k ⟨l, hl⟩ ↔ pt ∈ l := by
  refine ⟨fun heq ↦ ?_, fun hmem ↦ (Equiv.symm_apply_eq (eClass k)).mp (Subtype.ext <|
      ((Configuration.IsNet.parallelClass_eq_iff (P := P) (L := L) (k := 4)
        (n := 10)).mp (((eClass k).symm coord).2.trans hl.symm)).eq_of_mem hpt hmem)⟩
  have hsub : ((eClass k).symm coord).1 = l :=
    congrArg Subtype.val ((Equiv.symm_apply_eq (eClass k)).mpr heq)
  exact hsub ▸ hpt

private lemma isoOfClassEquivs_sym_iff {P L : Type*} [Membership P L]
    [Configuration.IsNet P L 4 10] (σ : Equiv.Perm (Fin 4))
    (eClass : ∀ p : Fin 4, {l : L // Configuration.IsNet.parallelClass P L 4 10 l = σ p} ≃
      Fin 10) (k : Fin 4) {pt : P} {l : L}
    (hl : Configuration.IsNet.parallelClass P L 4 10 l = σ k) :
    eClass k ⟨Configuration.IsNet.lineOfClass P L 4 10 pt (σ k),
      Configuration.IsNet.parallelClass_lineOfClass P L 4 10 pt (σ k)⟩ =
      eClass k ⟨l, hl⟩ ↔ pt ∈ l := by
  rw [(eClass k).injective.eq_iff, Subtype.ext_iff]; dsimp only
  rw [eq_comm, Configuration.IsNet.eq_lineOfClass_iff (P := P) (L := L) (k := 4) (n := 10)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hl, h⟩⟩

private noncomputable def isoOfClassEquivs {P L : Type*} [Membership P L]
    [Configuration.IsNet P L 4 10] (σ : Equiv.Perm (Fin 4))
    (eClass : ∀ p : Fin 4, {l : L // Configuration.IsNet.parallelClass P L 4 10 l = σ p} ≃
      Fin 10) :
    Configuration.Iso P L (Fin 10 × Fin 10)
      (Configuration.MOLSLine (molsPairToFamily
        (latinSquareOfClass σ eClass 2 (by decide) (by decide))
        (latinSquareOfClass σ eClass 3 (by decide) (by decide)))) where
  pointEquiv := (gridEquivOfClassEquivs σ eClass).symm
  lineEquiv := (lineEquiv40OfClassEquivs σ eClass).trans (fin40EquivMOLSLine _ _)
  mem_iff' {pt l} := by
    obtain ⟨⟨i, j⟩, rfl⟩ := (gridEquivOfClassEquivs σ eClass).surjective pt
    simp only [Equiv.symm_apply_apply, Equiv.trans_apply]
    obtain ⟨p, hpar⟩ : ∃ p : Fin 4, Configuration.IsNet.parallelClass P L 4 10 l = σ p :=
      ⟨σ.symm (Configuration.IsNet.parallelClass P L 4 10 l), (σ.apply_symm_apply _).symm⟩
    rw [lineEquiv40_eq_of_class σ eClass l p hpar]
    fin_cases p <;> dsimp only at hpar ⊢
    · change (i, j) ∈ fin40EquivMOLSLine _ _ (fin4ProdFin10EquivFin40 (0, eClass 0 ⟨l, hpar⟩)) ↔ _
      rw [show fin4ProdFin10EquivFin40 (0, eClass 0 ⟨l, hpar⟩) =
          ⟨(eClass 0 ⟨l, hpar⟩).1, by omega⟩ from Fin.ext (by simp), fin40EquivMOLSLine_row]
      exact isoOfClassEquivs_coord_iff σ eClass 0 i hpar (mem_gridEquiv_line_coord σ eClass i j).1
    · change (i, j) ∈ fin40EquivMOLSLine _ _ (fin4ProdFin10EquivFin40 (1, eClass 1 ⟨l, hpar⟩)) ↔ _
      rw [show fin4ProdFin10EquivFin40 (1, eClass 1 ⟨l, hpar⟩) =
          ⟨10 + (eClass 1 ⟨l, hpar⟩).1, by omega⟩ from Fin.ext (by simp), fin40EquivMOLSLine_col]
      exact isoOfClassEquivs_coord_iff σ eClass 1 j hpar (mem_gridEquiv_line_coord σ eClass i j).2
    · change (i, j) ∈ fin40EquivMOLSLine _ _ (fin4ProdFin10EquivFin40 (2, eClass 2 ⟨l, hpar⟩)) ↔ _
      rw [show fin4ProdFin10EquivFin40 (2, eClass 2 ⟨l, hpar⟩) =
          ⟨20 + (eClass 2 ⟨l, hpar⟩).1, by omega⟩ from Fin.ext (by simp), fin40EquivMOLSLine_symA]
      exact isoOfClassEquivs_sym_iff σ eClass 2 hpar
    · change (i, j) ∈ fin40EquivMOLSLine _ _ (fin4ProdFin10EquivFin40 (3, eClass 3 ⟨l, hpar⟩)) ↔ _
      rw [show fin4ProdFin10EquivFin40 (3, eClass 3 ⟨l, hpar⟩) =
          ⟨30 + (eClass 3 ⟨l, hpar⟩).1, by omega⟩ from Fin.ext (by simp), fin40EquivMOLSLine_symB]
      exact isoOfClassEquivs_sym_iff σ eClass 3 hpar

private lemma card_lineCode_eq_relationType {P L : Type*} [Membership P L]
    [Configuration.IsNet P L 4 10] [Fintype L]
    (lineCode : L → Fin 4) (S : Set L) (q : Fin 4) (a : Fin 4)
    (hiff : ∀ l : L, lineCode l = q ↔ l ∈ S) :
    Fintype.card {l : {l : L // Configuration.IsNet.parallelClass P L 4 10 l = a} //
        lineCode l.1 = q} = relationType P L 4 10 S a := by
  rw [← Nat.card_eq_fintype_card, relationType_apply]
  exact Nat.card_congr ⟨fun l ↦ ⟨l.1.1, (hiff l.1.1).mp l.2, l.1.2⟩,
    fun l ↦ ⟨⟨l.1, l.2.2⟩, (hiff l.1).mpr l.2.1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma card_codeOf_eq (c : TwoRelCase) (p q : Fin 4) :
    Fintype.card {idx : Fin 10 // c.codeOf p idx = q} =
      match q with
      | 0 => (c.classSizes p).1 | 1 => (c.classSizes p).2.1
      | 2 => (c.classSizes p).2.2
      | 3 => 10 - ((c.classSizes p).1 + (c.classSizes p).2.1 + (c.classSizes p).2.2) := by
  cases c <;> fin_cases p <;> fin_cases q <;> decide

private lemma isoOfClassEquivs_image_eq {P L : Type*} [Membership P L]
    [Configuration.IsNet P L 4 10] (σ : Equiv.Perm (Fin 4))
    (eClass : ∀ p : Fin 4, {l : L // Configuration.IsNet.parallelClass P L 4 10 l = σ p} ≃
      Fin 10) (R : Set L) (S40 : Set (Fin 40))
    (hiff : ∀ (p : Fin 4) (idx : Fin 10) (l : L)
      (hl : Configuration.IsNet.parallelClass P L 4 10 l = σ p),
      eClass p ⟨l, hl⟩ = idx → (fin4ProdFin10EquivFin40 (p, idx) ∈ S40 ↔ l ∈ R)) :
    (isoOfClassEquivs σ eClass).lineEquiv '' R =
      {m | (fin40EquivMOLSLine _ _).symm m ∈ S40} := by
  ext m; let l := (isoOfClassEquivs σ eClass).lineEquiv.symm m
  have hl_eq : (isoOfClassEquivs σ eClass).lineEquiv l = m :=
    (isoOfClassEquivs σ eClass).lineEquiv.apply_symm_apply m
  have him : m ∈ (isoOfClassEquivs σ eClass).lineEquiv '' R ↔ l ∈ R :=
    ⟨fun ⟨l₀, hl₀, heq⟩ ↦ ((isoOfClassEquivs σ eClass).lineEquiv.injective
        (heq.trans hl_eq.symm)) ▸ hl₀, fun hl ↦ ⟨l, hl, hl_eq⟩⟩
  rw [him]; change l ∈ R ↔ (fin40EquivMOLSLine _ _).symm m ∈ S40
  have hm40 : (fin40EquivMOLSLine _ _).symm m =
      fin4ProdFin10EquivFin40 (σ.symm (Configuration.IsNet.parallelClass P L 4 10 l),
        eClass _ ⟨l, (σ.apply_symm_apply _).symm⟩) := by
    rw [← hl_eq]; exact Equiv.symm_apply_apply (fin40EquivMOLSLine _ _) _
  rw [hm40]; exact (hiff _ _ l _ rfl).symm

/-- **WLOG classification theorem** (Section 2): every `4`-net(10) admitting two
`ZMod 2`-linearly independent binary relations `R₁, R₂` modulo `trivialRelationSubmodule` is
isomorphic to the standard `4`-net(10) of an orthogonal pair `(A, B)` of order `10` in one of
the five canonical forms `c : TwoRelCase`, with complements `R₁', R₂'` of type `[4, 4, 4, 4]`
mapped onto `c.molsRel1 A B` and `c.molsRel2 A B`. -/
theorem exists_fiveCase_iso_of_two_nontrivialRelations (P L : Type*) [Membership P L]
    [Configuration.IsNet P L 4 10] {R₁ R₂ : Set L}
    (h₁ : Configuration.IsBinaryRelation P L R₁)
    (h₂ : Configuration.IsBinaryRelation P L R₂)
    (hli : LinearIndependent (ZMod 2)
      ![Submodule.Quotient.mk (p := Configuration.trivialRelationSubmodule P L 4 10)
          (Configuration.lineIndicator R₁),
        Submodule.Quotient.mk (p := Configuration.trivialRelationSubmodule P L 4 10)
          (Configuration.lineIndicator R₂)]) :
    ∃ (R₁' R₂' : Set L) (c : TwoRelCase) (A B : LatinSquare (Fin 10))
      (e : Configuration.Iso P L (Fin 10 × Fin 10)
        (Configuration.MOLSLine (molsPairToFamily A B))),
      Configuration.lineIndicator R₁' - Configuration.lineIndicator R₁ ∈
        Configuration.trivialRelationSubmodule P L 4 10 ∧
      Configuration.lineIndicator R₂' - Configuration.lineIndicator R₂ ∈
        Configuration.trivialRelationSubmodule P L 4 10 ∧
      IsCaseMOLS c A B ∧
      e.lineEquiv '' R₁' = c.molsRel1 A B ∧
      e.lineEquiv '' R₂' = c.molsRel2 A B := by
  classical
  have : Finite L := Configuration.IsNet.finite_lines (P := P) (k := 4) (n := 10)
  cases nonempty_fintype L
  have hmem := (linearIndependent_quotient_two_iff _ _ _).mp hli
  obtain ⟨R₁', hn₁', hsub₁, ht₁'⟩ := exists_complement_type_four_ten P L ⟨h₁, hmem.1⟩
  obtain ⟨R₂', hn₂', hsub₂, ht₂'⟩ := exists_complement_type_four_ten P L ⟨h₂, hmem.2.1⟩
  have hli' := linearIndependent_quotient_of_sub_mem _ hsub₁ hsub₂ hli
  have hprop2 := prop_two_rel_types P L hn₁'.1 hn₂'.1 ht₁' ht₂' hli'
  have htriple := prop_two_rel_types_triple P L hn₁'.1 hn₂'.1 ht₁' ht₂' hli'
  let x : Fin 4 → ℕ := relationType P L 4 10 (R₁' ∩ R₂')
  let S₁ : Finset (Fin 4) := Finset.univ.filter fun a ↦ x a = 1
  let k : ℕ := S₁.card
  have hk_le : k ≤ 4 := (Finset.card_le_univ S₁).trans_eq (Fintype.card_fin 4)
  let c : TwoRelCase := twoRelCaseOfCount k
  have hcard1 : Fintype.card {a : Fin 4 // x a = 1} = k := by rw [Fintype.card_subtype]
  have hcard2 : Fintype.card {a : Fin 4 // x a = 2} = 4 - k := by
    have heq : Finset.univ.filter (fun a : Fin 4 ↦ x a = 2) = S₁ᶜ := Finset.ext fun a ↦ by
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
      rcases hprop2 a with ha | ha <;> (dsimp only [x]; rw [ha]; decide)
    rw [Fintype.card_subtype, heq, Finset.card_compl, Fintype.card_fin]
  let e₁ : Fin k ≃ {a : Fin 4 // x a = 1} := (Fintype.equivFinOfCardEq hcard1).symm
  let e₂ : Fin (4 - k) ≃ {a : Fin 4 // x a = 2} := (Fintype.equivFinOfCardEq hcard2).symm
  let σ₀ : Fin 4 → Fin 4 := fun p ↦ if hp : p.1 < k then (e₁ ⟨p.1, hp⟩).1
    else (e₂ ⟨p.1 - k, Nat.sub_lt_sub_right (Nat.le_of_not_lt hp) p.isLt⟩).1
  have hσ₀_inj : Function.Injective σ₀ := fun p q hpq ↦ by
    by_cases hp : p.1 < k <;> by_cases hq : q.1 < k <;> simp only [σ₀, hp, hq, ↓reduceDIte] at hpq
    · exact Fin.ext (congrArg (@Fin.val k) (e₁.injective (Subtype.ext hpq)))
    · have h1 := (e₁ ⟨p.1, hp⟩).2; have h2 := (e₂ ⟨q.1 - k,
        Nat.sub_lt_sub_right (Nat.le_of_not_lt hq) q.isLt⟩).2; rw [hpq] at h1; omega
    · have h2 := (e₂ ⟨p.1 - k, Nat.sub_lt_sub_right (Nat.le_of_not_lt hp) p.isLt⟩).2
      have h1 := (e₁ ⟨q.1, hq⟩).2; rw [hpq] at h2; omega
    · have := congrArg (@Fin.val (4 - k)) (e₂.injective (Subtype.ext hpq))
      dsimp at this; exact Fin.ext (by have := p.isLt; have := q.isLt; omega)
  let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective σ₀ (Finite.injective_iff_bijective.mp hσ₀_inj)
  have hσ_spec : ∀ p : Fin 4, x (σ p) = (c.classSizes p).1 := fun p ↦ by
    dsimp only [c]; rw [classSizes_fst_of_count1 k hk_le p]; change x (σ₀ p) = _; dsimp only [σ₀]
    split_ifs with hp
    · exact (e₁ ⟨p.1, hp⟩).2
    · exact (e₂ ⟨p.1 - k, Nat.sub_lt_sub_right (Nat.le_of_not_lt hp) p.isLt⟩).2
  let lineCode : L → Fin 4 := fun l ↦
    if l ∈ R₁' then (if l ∈ R₂' then 0 else 1) else (if l ∈ R₂' then 2 else 3)
  have hpiece_card : ∀ (p q : Fin 4),
      Fintype.card {l : {l : L // Configuration.IsNet.parallelClass P L 4 10 l = σ p} //
        lineCode l.1 = q} = Fintype.card {idx : Fin 10 // c.codeOf p idx = q} := fun p q ↦ by
    have hsum : (∑ q' : Fin 4,
        Fintype.card {l : {l : L // Configuration.IsNet.parallelClass P L 4 10 l = σ p} //
          lineCode l.1 = q'}) = 10 := by
      rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv (fun l :
          {l : L // Configuration.IsNet.parallelClass P L 4 10 l = σ p} ↦ lineCode l.1)),
        ← Nat.card_eq_fintype_card]
      exact Configuration.IsNet.card_parallelClass_eq P L 4 10 _
    rw [Fin.sum_univ_four] at hsum; rw [card_codeOf_eq c p q]
    have h0 := card_lineCode_eq_relationType lineCode (R₁' ∩ R₂') 0 (σ p)
      (fun l ↦ by dsimp [lineCode]; split_ifs <;> simp [*])
    have h1 := card_lineCode_eq_relationType lineCode (R₁' \ R₂') 1 (σ p)
      (fun l ↦ by dsimp [lineCode]; split_ifs <;> simp [*])
    have h2 := card_lineCode_eq_relationType lineCode (R₂' \ R₁') 2 (σ p)
      (fun l ↦ by dsimp [lineCode]; split_ifs <;> simp [*])
    have hx := hσ_spec p; have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by fin_cases q <;> decide
    rcases c.classSizes_cases p with hcs | hcs <;> rcases htriple (σ p) with htr | htr <;>
      rw [Prod.mk.injEq, Prod.mk.injEq] at htr <;> obtain ⟨htr1, htr2, htr3⟩ := htr <;>
      rw [hcs] at hx <;> dsimp only [x] at hx
    · rcases hq with rfl | rfl | rfl | rfl <;> simp only [hcs] <;> omega
    · omega
    · omega
    · rcases hq with rfl | rfl | rfl | rfl <;> simp only [hcs] <;> omega
  let eClass : ∀ p : Fin 4,
      {l : L // Configuration.IsNet.parallelClass P L 4 10 l = σ p} ≃ Fin 10 := fun p ↦
    (Equiv.sigmaFiberEquiv (fun l :
        {l : L // Configuration.IsNet.parallelClass P L 4 10 l = σ p} ↦ lineCode l.1)).symm.trans
      ((Equiv.sigmaCongrRight fun q ↦ Fintype.equivOfCardEq (hpiece_card p q)).trans
        (Equiv.sigmaFiberEquiv (c.codeOf p)))
  have heClass_code : ∀ (p : Fin 4)
      (l : {l : L // Configuration.IsNet.parallelClass P L 4 10 l = σ p}),
      c.codeOf p (eClass p l) = lineCode l.1 := fun p l ↦
    (Fintype.equivOfCardEq (hpiece_card p (lineCode l.1)) ⟨l, rfl⟩).2
  let A := latinSquareOfClass σ eClass 2 (by decide) (by decide)
  let B := latinSquareOfClass σ eClass 3 (by decide) (by decide)
  let e := isoOfClassEquivs σ eClass
  have he_im1 : e.lineEquiv '' R₁' = c.molsRel1 A B :=
    isoOfClassEquivs_image_eq σ eClass R₁' c.rel1 fun p idx l hl heq ↦ by
      rw [c.mem_rel1_fin4Prod, TwoRelCase.inRel1_def, decide_eq_true_iff, ← heq, heClass_code]
      dsimp [lineCode]; split_ifs <;> simp [*]
  have he_im2 : e.lineEquiv '' R₂' = c.molsRel2 A B :=
    isoOfClassEquivs_image_eq σ eClass R₂' c.rel2 fun p idx l hl heq ↦ by
      rw [c.mem_rel2_fin4Prod, TwoRelCase.inRel2_def, decide_eq_true_iff, ← heq, heClass_code]
      dsimp [lineCode]; split_ifs <;> simp [*]
  exact ⟨R₁', R₂', c, A, B, e, hsub₁, hsub₂,
    ⟨orthogonal_latinSquareOfClass σ eClass,
      by rw [← he_im1, iso_isBinaryRelation_iff]; exact hn₁'.1,
      by rw [← he_im2, iso_isBinaryRelation_iff]; exact hn₂'.1⟩, he_im1, he_im2⟩

end ClassificationWLOG
end Papers.arxiv_2509_09633
end
