module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hitoshi Omori, Jonas R. B. Arenhart, "A
   note on Grigoriev and Zaitsev's system CNL$^2_4$", arXiv:2501.00500,
   https://arxiv.org/abs/2501.00500, DOI: https://doi.org/10.4204/EPTCS.415.20. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00500.Basic
public import PaperLib.Logic.MatrixLogic.FunctionalCompleteness

import Mathlib.Tactic.FinCases

/-!
# Four Carnapian Interpretations, Dunn Relational Semantics, and Reflections on $\mathrm{CNL}^2_4$

This module formalizes Sections 4, 5, and 6 (together with the internal classical negation formula
from Section 3.2) of Omori and Arenhart (`arXiv:2501.00500`):

1. **Belnap–Dunn truth values and Dunn relational $\{1, 0\}$ presentation**: the four-element type
   `FDEVal` (`vt`, `vb`, `vn`, `vf`), the Dunn subset map `dunnSet : FDEVal → Set (Fin 2)`, the
   truth/falsity membership predicates `FDEVal.oneMem` and `FDEVal.zeroMem`, the equivalence
   `fdeValEquivBoolProd : FDEVal ≃ Bool × Bool`, truth-lattice and information-lattice connectives
   (`fdeTruthConj`, `fdeTruthDisj`, `fdeInfoConj`, `fdeInfoDisj`), and unary negations (`ruetNeg`,
   `kamideNeg`, `fdeNeg`) with their exact Dunn truth and falsity characterizations.
2. **Four Carnapian interpretations (`O1`, `O2`, `O3`, `O4`)**: four distinct `cnlLang`-structures
   and designated sets on `FDEVal`, their explicit `cnlLang`-isomorphisms `Val4 ≃[cnlLang] FDEVal`,
   preservation of `SetFmlaRelation`, `SetSetRelation`, and functional completeness, all six Dunn
   truth/falsity conditions per option, pairwise distinctness of all four correspondence maps and
   all four connective-and-designation tuples, and the truth-preservation versus non-falsity
   preservation divergence for the second interpretation (`option2TruthMatrix_setFmlaRel_ne`).
3. **Haackian background and reflections on negation**: invariance of conjunctive and disjunctive
   truth conditions across all four options (`all_options_conj_disj_oneMem_invariant`), divergence
   between options on negation inconsistency versus negation incompleteness
   (`option2_vs_option3_negation_status`), and the internal classical negations
   `cnlClassicalNegTerm` and double cyclic negation flipping `cnlDesignated`.

## Main declarations

- `Papers.arxiv_2501_00500.FDEVal`, `Papers.arxiv_2501_00500.dunnSet`,
  `Papers.arxiv_2501_00500.FDEVal.oneMem`, `Papers.arxiv_2501_00500.FDEVal.zeroMem`,
  `Papers.arxiv_2501_00500.fdeValEquivBoolProd`.
- `Papers.arxiv_2501_00500.fdeTruthConj`, `Papers.arxiv_2501_00500.fdeTruthDisj`,
  `Papers.arxiv_2501_00500.fdeInfoConj`, `Papers.arxiv_2501_00500.fdeInfoDisj`,
  `Papers.arxiv_2501_00500.ruetNeg`, `Papers.arxiv_2501_00500.kamideNeg`,
  `Papers.arxiv_2501_00500.fdeNeg`.
- `Papers.arxiv_2501_00500.cnlStructOf`, `Papers.arxiv_2501_00500.option1Matrix`,
  `Papers.arxiv_2501_00500.option2Matrix`, `Papers.arxiv_2501_00500.option3Matrix`,
  `Papers.arxiv_2501_00500.option4Matrix`, `Papers.arxiv_2501_00500.option1Equiv`,
  `Papers.arxiv_2501_00500.option2Equiv`, `Papers.arxiv_2501_00500.option3Equiv`,
  `Papers.arxiv_2501_00500.option4Equiv`.
- `Papers.arxiv_2501_00500.option_maps_pairwise_ne`,
  `Papers.arxiv_2501_00500.option_interpretations_pairwise_distinct`,
  `Papers.arxiv_2501_00500.option2TruthMatrix_setFmlaRel_ne`.
- `Papers.arxiv_2501_00500.all_options_conj_disj_oneMem_invariant`,
  `Papers.arxiv_2501_00500.option2_vs_option3_negation_status`,
  `Papers.arxiv_2501_00500.cnlClassicalNegTerm`,
  `Papers.arxiv_2501_00500.realize_cnlClassicalNegTerm`,
  `Papers.arxiv_2501_00500.cnlClassicalNegTerm_flips_designated`,
  `Papers.arxiv_2501_00500.cnlDneg_flips_designated`.

## Source correspondence

- `final_paper19_.tex` (`arXiv:2501.00500`):
  - Section 3.2: explicit classical negation formula used in functional completeness.
  - Section 4: Options 1–4 truth tables, Dunn conditions, summary table,
    and truth-preservation note for Option 2.
  - Section 5: two-valued relational Dunn presentation and Option 1 vs 2
    comparison.
  - Section 6: invariant conjunctive/disjunctive truth conditions,
    truth/falsity conditions for negation, Option 2 vs 3 negation incompleteness/inconsistency, and
    internal classical negations.

## Formalization Notes

None.
-/

@[expose] public section

open FirstOrder FirstOrder.Language MatrixLogic

namespace Papers.arxiv_2501_00500

/-! ### Belnap–Dunn Truth Values and Dunn Relational Presentation -/

section FDEValues

/-- The four Belnap–Dunn truth values $\mathbf{t}, \mathbf{b}, \mathbf{n}, \mathbf{f}$ of
first-degree entailment $\mathbf{FDE}$. -/
inductive FDEVal
  /-- Pure truth $\mathbf{t}$, corresponding to $\{1\}$. -/
  | vt
  /-- Both true and false $\mathbf{b}$, corresponding to $\{1, 0\}$. -/
  | vb
  /-- Neither true nor false $\mathbf{n}$, corresponding to $\emptyset$. -/
  | vn
  /-- Pure falsity $\mathbf{f}$, corresponding to $\{0\}$. -/
  | vf
  deriving DecidableEq, Repr

/-- Finite enumeration instance for `FDEVal`. -/
instance instFintypeFDEVal : Fintype FDEVal where
  elems := {.vt, .vb, .vn, .vf}
  complete x := by cases x <;> simp

/-- `FDEVal` is inhabited by `FDEVal.vt`. -/
instance instNonemptyFDEVal : Nonempty FDEVal := ⟨.vt⟩

/-- The Belnap–Dunn carrier `FDEVal` has cardinality `4`. -/
@[simp]
theorem card_fdeVal : Fintype.card FDEVal = 4 := rfl

/-- Dunn relational presentation mapping each `FDEVal` to a subset of `{0, 1} : Set (Fin 2)`:
`vt ↦ {1}`, `vb ↦ {1, 0}`, `vn ↦ ∅`, and `vf ↦ {0}`. -/
def dunnSet : FDEVal → Set (Fin 2)
  | .vt => {1}
  | .vb => {1, 0}
  | .vn => ∅
  | .vf => {0}

/-- Definitional values of `dunnSet` on `FDEVal.vt`. -/
@[simp] theorem dunnSet_vt : dunnSet .vt = {1} := rfl

/-- Definitional values of `dunnSet` on `FDEVal.vb`. -/
@[simp] theorem dunnSet_vb : dunnSet .vb = {1, 0} := rfl

/-- Definitional values of `dunnSet` on `FDEVal.vn`. -/
@[simp] theorem dunnSet_vn : dunnSet .vn = ∅ := rfl

/-- Definitional values of `dunnSet` on `FDEVal.vf`. -/
@[simp] theorem dunnSet_vf : dunnSet .vf = {0} := rfl

/-- Dunn truth-membership predicate $1 \in V(A)$ for `FDEVal`. -/
def FDEVal.oneMem (v : FDEVal) : Prop := (1 : Fin 2) ∈ dunnSet v

/-- Dunn falsity-membership predicate $0 \in V(A)$ for `FDEVal`. -/
def FDEVal.zeroMem (v : FDEVal) : Prop := (0 : Fin 2) ∈ dunnSet v

/-- Definitional expansion of `FDEVal.oneMem`. -/
theorem FDEVal.oneMem_def (v : FDEVal) : v.oneMem ↔ (1 : Fin 2) ∈ dunnSet v := Iff.rfl

/-- Definitional expansion of `FDEVal.zeroMem`. -/
theorem FDEVal.zeroMem_def (v : FDEVal) : v.zeroMem ↔ (0 : Fin 2) ∈ dunnSet v := Iff.rfl

/-- `FDEVal.vt` contains `1` in its Dunn set. -/
@[simp] theorem vt_oneMem : FDEVal.vt.oneMem := by simp [FDEVal.oneMem]

/-- `FDEVal.vt` does not contain `0` in its Dunn set. -/
@[simp] theorem vt_not_zeroMem : ¬ FDEVal.vt.zeroMem := by
  simp [FDEVal.zeroMem]

/-- `FDEVal.vb` contains `1` in its Dunn set. -/
@[simp] theorem vb_oneMem : FDEVal.vb.oneMem := by simp [FDEVal.oneMem]

/-- `FDEVal.vb` contains `0` in its Dunn set. -/
@[simp] theorem vb_zeroMem : FDEVal.vb.zeroMem := by simp [FDEVal.zeroMem]

/-- `FDEVal.vn` does not contain `1` in its Dunn set. -/
@[simp] theorem vn_not_oneMem : ¬ FDEVal.vn.oneMem := by simp [FDEVal.oneMem]

/-- `FDEVal.vn` does not contain `0` in its Dunn set. -/
@[simp] theorem vn_not_zeroMem : ¬ FDEVal.vn.zeroMem := by simp [FDEVal.zeroMem]

/-- `FDEVal.vf` does not contain `1` in its Dunn set. -/
@[simp] theorem vf_not_oneMem : ¬ FDEVal.vf.oneMem := by
  simp [FDEVal.oneMem]

/-- `FDEVal.vf` contains `0` in its Dunn set. -/
@[simp] theorem vf_zeroMem : FDEVal.vf.zeroMem := by simp [FDEVal.zeroMem]

/-- Two `FDEVal` elements are equal iff they agree on both `oneMem` and `zeroMem`. -/
theorem FDEVal.ext_dunn {a b : FDEVal}
    (h1 : a.oneMem ↔ b.oneMem) (h0 : a.zeroMem ↔ b.zeroMem) : a = b := by
  cases a <;> cases b <;> simp_all

/-- Equivalence between `FDEVal` and `Bool × Bool`, encoding `(oneMem, zeroMem)`. -/
def fdeValEquivBoolProd : FDEVal ≃ Bool × Bool where
  toFun
    | .vt => (true, false)
    | .vb => (true, true)
    | .vn => (false, false)
    | .vf => (false, true)
  invFun
    | (true, false) => .vt
    | (true, true) => .vb
    | (false, false) => .vn
    | (false, true) => .vf
  left_inv a := by cases a <;> rfl
  right_inv p := by rcases p with ⟨_ | _, _ | _⟩ <;> rfl

/-- First coordinate of `fdeValEquivBoolProd v` records `v.oneMem`. -/
theorem fdeValEquivBoolProd_fst (v : FDEVal) : (fdeValEquivBoolProd v).1 = true ↔ v.oneMem := by
  cases v <;> simp [fdeValEquivBoolProd]

/-- Second coordinate of `fdeValEquivBoolProd v` records `v.zeroMem`. -/
theorem fdeValEquivBoolProd_snd (v : FDEVal) : (fdeValEquivBoolProd v).2 = true ↔ v.zeroMem := by
  cases v <;> simp [fdeValEquivBoolProd]

/-- Truth-lattice conjunction $\land$ on `FDEVal` (meet in $\mathbf{f} < \mathbf{b}, \mathbf{n} <
\mathbf{t}$). -/
def fdeTruthConj : FDEVal → FDEVal → FDEVal
  | .vt, b => b
  | .vb, .vt => .vb
  | .vb, .vb => .vb
  | .vb, .vn => .vf
  | .vb, .vf => .vf
  | .vn, .vt => .vn
  | .vn, .vb => .vf
  | .vn, .vn => .vn
  | .vn, .vf => .vf
  | .vf, _ => .vf

/-- Truth-lattice disjunction $\lor$ on `FDEVal` (join in $\mathbf{f} < \mathbf{b}, \mathbf{n} <
\mathbf{t}$). -/
def fdeTruthDisj : FDEVal → FDEVal → FDEVal
  | .vt, _ => .vt
  | .vb, .vt => .vt
  | .vb, .vb => .vb
  | .vb, .vn => .vt
  | .vb, .vf => .vb
  | .vn, .vt => .vt
  | .vn, .vb => .vt
  | .vn, .vn => .vn
  | .vn, .vf => .vn
  | .vf, b => b

/-- Dunn truth condition for `fdeTruthConj`. -/
@[simp, grind =]
theorem oneMem_fdeTruthConj_iff (a b : FDEVal) :
    (fdeTruthConj a b).oneMem ↔ a.oneMem ∧ b.oneMem := by
  cases a <;> cases b <;> simp [fdeTruthConj]

/-- Dunn falsity condition for `fdeTruthConj`. -/
@[simp, grind =]
theorem zeroMem_fdeTruthConj_iff (a b : FDEVal) :
    (fdeTruthConj a b).zeroMem ↔ a.zeroMem ∨ b.zeroMem := by
  cases a <;> cases b <;> simp [fdeTruthConj]

/-- Dunn truth condition for `fdeTruthDisj`. -/
@[simp, grind =]
theorem oneMem_fdeTruthDisj_iff (a b : FDEVal) :
    (fdeTruthDisj a b).oneMem ↔ a.oneMem ∨ b.oneMem := by
  cases a <;> cases b <;> simp [fdeTruthDisj]

/-- Dunn falsity condition for `fdeTruthDisj`. -/
@[simp, grind =]
theorem zeroMem_fdeTruthDisj_iff (a b : FDEVal) :
    (fdeTruthDisj a b).zeroMem ↔ a.zeroMem ∧ b.zeroMem := by
  cases a <;> cases b <;> simp [fdeTruthDisj]

/-- Information-lattice conjunction on `FDEVal` (meet in $\mathbf{n} < \mathbf{t}, \mathbf{f} <
\mathbf{b}$). -/
def fdeInfoConj : FDEVal → FDEVal → FDEVal
  | .vt, .vt => .vt
  | .vt, .vb => .vt
  | .vt, .vn => .vn
  | .vt, .vf => .vn
  | .vb, b => b
  | .vn, _ => .vn
  | .vf, .vt => .vn
  | .vf, .vb => .vf
  | .vf, .vn => .vn
  | .vf, .vf => .vf

/-- Information-lattice disjunction on `FDEVal` (join in $\mathbf{n} < \mathbf{t}, \mathbf{f} <
\mathbf{b}$). -/
def fdeInfoDisj : FDEVal → FDEVal → FDEVal
  | .vt, .vt => .vt
  | .vt, .vb => .vb
  | .vt, .vn => .vt
  | .vt, .vf => .vb
  | .vb, _ => .vb
  | .vn, b => b
  | .vf, .vt => .vb
  | .vf, .vb => .vb
  | .vf, .vn => .vf
  | .vf, .vf => .vf

/-- Dunn truth condition for `fdeInfoConj`. -/
@[simp, grind =]
theorem oneMem_fdeInfoConj_iff (a b : FDEVal) :
    (fdeInfoConj a b).oneMem ↔ a.oneMem ∧ b.oneMem := by
  cases a <;> cases b <;> simp [fdeInfoConj]

/-- Dunn falsity condition for `fdeInfoConj`. -/
@[simp, grind =]
theorem zeroMem_fdeInfoConj_iff (a b : FDEVal) :
    (fdeInfoConj a b).zeroMem ↔ a.zeroMem ∧ b.zeroMem := by
  cases a <;> cases b <;> simp [fdeInfoConj]

/-- Dunn truth condition for `fdeInfoDisj`. -/
@[simp, grind =]
theorem oneMem_fdeInfoDisj_iff (a b : FDEVal) :
    (fdeInfoDisj a b).oneMem ↔ a.oneMem ∨ b.oneMem := by
  cases a <;> cases b <;> simp [fdeInfoDisj]

/-- Dunn falsity condition for `fdeInfoDisj`. -/
@[simp, grind =]
theorem zeroMem_fdeInfoDisj_iff (a b : FDEVal) :
    (fdeInfoDisj a b).zeroMem ↔ a.zeroMem ∨ b.zeroMem := by
  cases a <;> cases b <;> simp [fdeInfoDisj]

/-- Ruet's cyclic unary connective on `FDEVal`: $\mathbf{t} \mapsto \mathbf{b} \mapsto \mathbf{f}
\mapsto \mathbf{n} \mapsto \mathbf{t}$. -/
def ruetNeg : FDEVal → FDEVal
  | .vt => .vb
  | .vb => .vf
  | .vn => .vt
  | .vf => .vn

/-- Kamide's cyclic unary connective on `FDEVal`: $\mathbf{t} \mapsto \mathbf{n} \mapsto
\mathbf{f} \mapsto \mathbf{b} \mapsto \mathbf{t}$. -/
def kamideNeg : FDEVal → FDEVal
  | .vt => .vn
  | .vn => .vf
  | .vb => .vt
  | .vf => .vb

/-- Belnap–Dunn De Morgan negation on `FDEVal`: $\mathbf{t} \leftrightarrow \mathbf{f}$, with
$\mathbf{b}$ and $\mathbf{n}$ fixed. -/
def fdeNeg : FDEVal → FDEVal
  | .vt => .vf
  | .vb => .vb
  | .vn => .vn
  | .vf => .vt

/-- Dunn truth condition for `ruetNeg`. -/
@[simp, grind =]
theorem oneMem_ruetNeg_iff (a : FDEVal) : (ruetNeg a).oneMem ↔ ¬ a.zeroMem := by
  cases a <;> simp [ruetNeg]

/-- Dunn falsity condition for `ruetNeg`. -/
@[simp, grind =]
theorem zeroMem_ruetNeg_iff (a : FDEVal) : (ruetNeg a).zeroMem ↔ a.oneMem := by
  cases a <;> simp [ruetNeg]

/-- Dunn truth condition for `kamideNeg`. -/
@[simp, grind =]
theorem oneMem_kamideNeg_iff (a : FDEVal) : (kamideNeg a).oneMem ↔ a.zeroMem := by
  cases a <;> simp [kamideNeg]

/-- Dunn falsity condition for `kamideNeg`. -/
@[simp, grind =]
theorem zeroMem_kamideNeg_iff (a : FDEVal) : (kamideNeg a).zeroMem ↔ ¬ a.oneMem := by
  cases a <;> simp [kamideNeg]

/-- Dunn truth condition for `fdeNeg`. -/
@[simp, grind =]
theorem oneMem_fdeNeg_iff (a : FDEVal) : (fdeNeg a).oneMem ↔ a.zeroMem := by
  cases a <;> simp [fdeNeg]

/-- Dunn falsity condition for `fdeNeg`. -/
@[simp, grind =]
theorem zeroMem_fdeNeg_iff (a : FDEVal) : (fdeNeg a).zeroMem ↔ a.oneMem := by
  cases a <;> simp [fdeNeg]

/-- Double iteration of `ruetNeg` acts as Boolean complement on `oneMem`. -/
theorem oneMem_ruetNeg_ruetNeg_iff (a : FDEVal) :
    (ruetNeg (ruetNeg a)).oneMem ↔ ¬ a.oneMem := by
  simp

/-- Double iteration of `ruetNeg` acts as Boolean complement on `zeroMem`. -/
theorem zeroMem_ruetNeg_ruetNeg_iff (a : FDEVal) :
    (ruetNeg (ruetNeg a)).zeroMem ↔ ¬ a.zeroMem := by
  simp

/-- Double iteration of `kamideNeg` acts as Boolean complement on `oneMem`. -/
theorem oneMem_kamideNeg_kamideNeg_iff (a : FDEVal) :
    (kamideNeg (kamideNeg a)).oneMem ↔ ¬ a.oneMem := by
  simp

/-- Double iteration of `kamideNeg` acts as Boolean complement on `zeroMem`. -/
theorem zeroMem_kamideNeg_kamideNeg_iff (a : FDEVal) :
    (kamideNeg (kamideNeg a)).zeroMem ↔ ¬ a.zeroMem := by
  simp

end FDEValues

/-! ### Four Carnapian Interpretations on `FDEVal` -/

section CarnapianOptions

/-- Construct a `cnlLang.Structure FDEVal` from explicit interpretations of unary negation, binary
conjunction, and binary disjunction. -/
@[instance_reducible]
def cnlStructOf (negOp : FDEVal → FDEVal) (conjOp disjOp : FDEVal → FDEVal → FDEVal) :
    cnlLang.Structure FDEVal where
  funMap {n} f x :=
    match n, f, x with
    | 0, f, _ => Empty.elim f
    | 1, (), x => negOp (x 0)
    | 2, false, x => conjOp (x 0) (x 1)
    | 2, true, x => disjOp (x 0) (x 1)
    | _ + 3, f, _ => Empty.elim f
  RelMap {_} r _ := Empty.elim r

/-- Evaluation of the unary symbol in `cnlStructOf`. -/
@[simp]
theorem funMap_cnlNeg_of (negOp : FDEVal → FDEVal) (conjOp disjOp : FDEVal → FDEVal → FDEVal)
    (x : Fin 1 → FDEVal) :
    @Structure.funMap cnlLang FDEVal (cnlStructOf negOp conjOp disjOp) 1 () x = negOp (x 0) := rfl

/-- Evaluation of the conjunction symbol in `cnlStructOf`. -/
@[simp]
theorem funMap_cnlConj_of (negOp : FDEVal → FDEVal) (conjOp disjOp : FDEVal → FDEVal → FDEVal)
    (x : Fin 2 → FDEVal) :
    @Structure.funMap cnlLang FDEVal (cnlStructOf negOp conjOp disjOp) 2 false x =
      conjOp (x 0) (x 1) := rfl

/-- Evaluation of the disjunction symbol in `cnlStructOf`. -/
@[simp]
theorem funMap_cnlDisj_of (negOp : FDEVal → FDEVal) (conjOp disjOp : FDEVal → FDEVal → FDEVal)
    (x : Fin 2 → FDEVal) :
    @Structure.funMap cnlLang FDEVal (cnlStructOf negOp conjOp disjOp) 2 true x =
      disjOp (x 0) (x 1) := rfl

/-- Realization of `cnlNeg a` in `cnlStructOf negOp conjOp disjOp`. -/
@[simp]
theorem realize_cnlNeg_of {P : Type*} (negOp : FDEVal → FDEVal)
    (conjOp disjOp : FDEVal → FDEVal → FDEVal) (a : cnlLang.Term P) (v : P → FDEVal) :
    @Term.realize cnlLang FDEVal (cnlStructOf negOp conjOp disjOp) P v (cnlNeg a) =
      negOp (@Term.realize cnlLang FDEVal (cnlStructOf negOp conjOp disjOp) P v a) := by
  rw [cnlNeg_def]
  rfl

/-- Realization of `cnlConj a b` in `cnlStructOf negOp conjOp disjOp`. -/
@[simp]
theorem realize_cnlConj_of {P : Type*} (negOp : FDEVal → FDEVal)
    (conjOp disjOp : FDEVal → FDEVal → FDEVal) (a b : cnlLang.Term P) (v : P → FDEVal) :
    @Term.realize cnlLang FDEVal (cnlStructOf negOp conjOp disjOp) P v (cnlConj a b) =
      conjOp (@Term.realize cnlLang FDEVal (cnlStructOf negOp conjOp disjOp) P v a)
        (@Term.realize cnlLang FDEVal (cnlStructOf negOp conjOp disjOp) P v b) := by
  rw [cnlConj_def]
  rfl

/-- Realization of `cnlDisj a b` in `cnlStructOf negOp conjOp disjOp`. -/
@[simp]
theorem realize_cnlDisj_of {P : Type*} (negOp : FDEVal → FDEVal)
    (conjOp disjOp : FDEVal → FDEVal → FDEVal) (a b : cnlLang.Term P) (v : P → FDEVal) :
    @Term.realize cnlLang FDEVal (cnlStructOf negOp conjOp disjOp) P v (cnlDisj a b) =
      disjOp (@Term.realize cnlLang FDEVal (cnlStructOf negOp conjOp disjOp) P v a)
        (@Term.realize cnlLang FDEVal (cnlStructOf negOp conjOp disjOp) P v b) := by
  rw [cnlDisj_def]
  rfl

/-- Helper constructing a `cnlLang`-isomorphism `Val4 ≃[cnlLang] FDEVal` into
`cnlStructOf negOp conjOp disjOp` from inverse maps commuting with the three connectives. -/
def optionEquivOf (negOp : FDEVal → FDEVal) (conjOp disjOp : FDEVal → FDEVal → FDEVal)
    (toFun : Val4 → FDEVal) (invFun : FDEVal → Val4)
    (left_inv : Function.LeftInverse invFun toFun)
    (right_inv : Function.RightInverse invFun toFun)
    (hneg : ∀ a : Val4, toFun (val4Neg a) = negOp (toFun a))
    (hconj : ∀ a b : Val4, toFun (val4Conj a b) = conjOp (toFun a) (toFun b))
    (hdisj : ∀ a b : Val4, toFun (val4Disj a b) = disjOp (toFun a) (toFun b)) :
    @Language.Equiv cnlLang Val4 FDEVal _ (cnlStructOf negOp conjOp disjOp) :=
  @Language.Equiv.mk cnlLang Val4 FDEVal _ (cnlStructOf negOp conjOp disjOp)
    ⟨toFun, invFun, left_inv, right_inv⟩
    (fun {n} f x ↦ by
      rcases n with _ | _ | _ | n
      · exact Empty.elim f
      · cases f
        rw [funMap_cnlNeg, funMap_cnlNeg_of]
        exact hneg (x 0)
      · cases f
        · rw [funMap_cnlConj, funMap_cnlConj_of]
          exact hconj (x 0) (x 1)
        · rw [funMap_cnlDisj, funMap_cnlDisj_of]
          exact hdisj (x 0) (x 1)
      · exact Empty.elim f)
    (fun {n} r _ ↦ by cases r)

/-! #### Option 1 (Ruet connectives and truth preservation) -/

/-- `cnlLang`-structure on `FDEVal` for the first Carnapian interpretation (`O1`): Ruet's unary
operator with Belnap–Dunn truth-lattice conjunction and disjunction. -/
@[instance_reducible]
def option1Struct : cnlLang.Structure FDEVal :=
  cnlStructOf ruetNeg fdeTruthConj fdeTruthDisj

/-- Definitional expansion of `option1Struct`. -/
theorem option1Struct_def : option1Struct = cnlStructOf ruetNeg fdeTruthConj fdeTruthDisj := rfl

/-- Designated set `{v | v.oneMem}` (`{vt, vb}`, truth preservation) for `O1`. -/
def option1Designated : Set FDEVal := {v : FDEVal | v.oneMem}

/-- Definitional expansion of `option1Designated`. -/
theorem option1Designated_def : option1Designated = {v : FDEVal | v.oneMem} := rfl

/-- Membership characterization for `option1Designated`. -/
@[simp]
theorem mem_option1Designated_iff (v : FDEVal) : v ∈ option1Designated ↔ v.oneMem := Iff.rfl

/-- Logical matrix for the first Carnapian interpretation (`O1`). -/
def option1Matrix : @LogicalMatrix cnlLang FDEVal option1Struct _ :=
  @LogicalMatrix.mk cnlLang FDEVal option1Struct _ option1Designated

/-- Definitional expansion of `option1Matrix`. -/
theorem option1Matrix_def :
    option1Matrix = @LogicalMatrix.mk cnlLang FDEVal option1Struct _ option1Designated := rfl

/-- Designated set of `option1Matrix`. -/
@[simp]
theorem option1Matrix_designated :
    @LogicalMatrix.designated cnlLang FDEVal option1Struct _ option1Matrix = option1Designated :=
  rfl

/-- $\textsc{Set-Fmla}$ consequence relation of `option1Matrix`. -/
def option1SetFmlaRel (P : Type*) : SetFmlaRelation cnlLang P :=
  @LogicalMatrix.setFmlaRel cnlLang FDEVal option1Struct _ option1Matrix P

/-- $\textsc{Set-Set}$ consequence relation of `option1Matrix`. -/
def option1SetSetRel (P : Type*) : SetSetRelation cnlLang P :=
  @LogicalMatrix.setSetRel cnlLang FDEVal option1Struct _ option1Matrix P

/-- Translation `Val4 → FDEVal` for the first Carnapian interpretation (`O1`): `v1 ↦ vt`,
`v0 ↦ vf`, `vi ↦ vb`, `vj ↦ vn`. -/
def option1Map : Val4 → FDEVal
  | .v1 => .vt
  | .vi => .vb
  | .vj => .vn
  | .v0 => .vf

/-- Inverse translation `FDEVal → Val4` for `O1`. -/
def option1MapInv : FDEVal → Val4
  | .vt => .v1
  | .vb => .vi
  | .vn => .vj
  | .vf => .v0

/-- `cnlLang`-algebra isomorphism `Val4 ≃[cnlLang] FDEVal` for `O1`. -/
def option1Equiv : @Language.Equiv cnlLang Val4 FDEVal _ option1Struct :=
  optionEquivOf ruetNeg fdeTruthConj fdeTruthDisj option1Map option1MapInv
    (fun a ↦ by cases a <;> rfl) (fun b ↦ by cases b <;> rfl)
    (fun a ↦ by cases a <;> rfl)
    (fun a b ↦ by cases a <;> cases b <;> rfl)
    (fun a b ↦ by cases a <;> cases b <;> rfl)

/-- Coercion action of `option1Equiv` coincides with `option1Map`. -/
@[simp]
theorem option1Equiv_apply (a : Val4) : option1Equiv a = option1Map a := rfl

/-- `option1Map` preserves and reflects designation between `cnlDesignated` and
`option1Designated`. -/
theorem option1_mem_designated_iff (a : Val4) :
    a ∈ cnlDesignated ↔ option1Map a ∈ option1Designated := by
  cases a <;> simp [option1Map]

/-- `option1Matrix` induces the exact same $\textsc{Set-Fmla}$ consequence relation as `cnlMatrix`.
-/
theorem option1Matrix_setFmlaRel_eq (P : Type*) :
    @LogicalMatrix.setFmlaRel cnlLang FDEVal option1Struct _ option1Matrix P =
      cnlMatrix.setFmlaRel P :=
  (@LogicalMatrix.setFmlaRel_eq_of_equiv cnlLang Val4 FDEVal _ option1Struct _ _
    cnlMatrix option1Matrix option1Equiv
    (fun a ↦ by simpa only [cnlMatrix_designated, option1Matrix_designated,
      option1Equiv_apply] using option1_mem_designated_iff a) P).symm

/-- `option1SetFmlaRel` coincides with `cnlSemEntails`. -/
theorem option1SetFmlaRel_eq_cnlSemEntails (P : Type*) :
    option1SetFmlaRel P = cnlSemEntails := by
  ext Γ A
  have h := congrFun (congrFun (option1Matrix_setFmlaRel_eq P) Γ) A
  rw [option1SetFmlaRel, h, cnlSemEntails_def]

/-- `option1Matrix` induces the exact same $\textsc{Set-Set}$ consequence relation as `cnlMatrix`.
-/
theorem option1Matrix_setSetRel_eq (P : Type*) :
    @LogicalMatrix.setSetRel cnlLang FDEVal option1Struct _ option1Matrix P =
      cnlMatrix.setSetRel P :=
  (@LogicalMatrix.setSetRel_eq_of_equiv cnlLang Val4 FDEVal _ option1Struct _ _
    cnlMatrix option1Matrix option1Equiv
    (fun a ↦ by simpa only [cnlMatrix_designated, option1Matrix_designated,
      option1Equiv_apply] using option1_mem_designated_iff a) P).symm

/-- `option1SetSetRel` coincides with `cnlMatrix.setSetRel P`. -/
theorem option1SetSetRel_eq_cnlMatrix (P : Type*) :
    option1SetSetRel P = cnlMatrix.setSetRel P :=
  option1Matrix_setSetRel_eq P

/-- Functional completeness transfers across `option1Equiv`. -/
theorem option1_isFunctionallyComplete_iff :
    IsFunctionallyComplete cnlLang Val4 ↔
      @IsFunctionallyComplete cnlLang FDEVal option1Struct :=
  @isFunctionallyComplete_iff_of_equiv cnlLang Val4 FDEVal _ option1Struct option1Equiv

namespace Option1

/-- Scoped `cnlLang.Structure FDEVal` instance for the first Carnapian interpretation (`O1`). -/
scoped instance instStructureFDEVal : cnlLang.Structure FDEVal := option1Struct

/-- Realization of `cnlNeg A` under `O1`. -/
theorem realize_cnlNeg {P : Type*} (A : cnlLang.Term P) (v : P → FDEVal) :
    (cnlNeg A).realize v = ruetNeg (A.realize v) :=
  realize_cnlNeg_of ruetNeg fdeTruthConj fdeTruthDisj A v

/-- Realization of `cnlConj A B` under `O1`. -/
theorem realize_cnlConj {P : Type*} (A B : cnlLang.Term P) (v : P → FDEVal) :
    (cnlConj A B).realize v = fdeTruthConj (A.realize v) (B.realize v) :=
  realize_cnlConj_of ruetNeg fdeTruthConj fdeTruthDisj A B v

/-- Realization of `cnlDisj A B` under `O1`. -/
theorem realize_cnlDisj {P : Type*} (A B : cnlLang.Term P) (v : P → FDEVal) :
    (cnlDisj A B).realize v = fdeTruthDisj (A.realize v) (B.realize v) :=
  realize_cnlDisj_of ruetNeg fdeTruthConj fdeTruthDisj A B v

/-- Dunn truth condition for `cnlNeg` under `O1`: $1 \in V(\mathord{\sim} A)$ iff
$0 \notin V(A)$. -/
theorem oneMem_realize_cnlNeg_iff {P : Type*} (A : cnlLang.Term P) (v : P → FDEVal) :
    ((cnlNeg A).realize v).oneMem ↔ ¬ (A.realize v).zeroMem := by simp

/-- Dunn falsity condition for `cnlNeg` under `O1`: $0 \in V(\mathord{\sim} A)$ iff
$1 \in V(A)$. -/
theorem zeroMem_realize_cnlNeg_iff {P : Type*} (A : cnlLang.Term P) (v : P → FDEVal) :
    ((cnlNeg A).realize v).zeroMem ↔ (A.realize v).oneMem := by simp

/-- Dunn truth condition for `cnlConj` under `O1`: $1 \in V(A \land B)$ iff $1 \in V(A)$ and
$1 \in V(B)$. -/
theorem oneMem_realize_cnlConj_iff {P : Type*} (A B : cnlLang.Term P) (v : P → FDEVal) :
    ((cnlConj A B).realize v).oneMem ↔ (A.realize v).oneMem ∧ (B.realize v).oneMem := by simp

/-- Dunn falsity condition for `cnlConj` under `O1`: $0 \in V(A \land B)$ iff $0 \in V(A)$ or
$0 \in V(B)$. -/
theorem zeroMem_realize_cnlConj_iff {P : Type*} (A B : cnlLang.Term P) (v : P → FDEVal) :
    ((cnlConj A B).realize v).zeroMem ↔ (A.realize v).zeroMem ∨ (B.realize v).zeroMem := by simp

/-- Dunn truth condition for `cnlDisj` under `O1`: $1 \in V(A \lor B)$ iff $1 \in V(A)$ or
$1 \in V(B)$. -/
theorem oneMem_realize_cnlDisj_iff {P : Type*} (A B : cnlLang.Term P) (v : P → FDEVal) :
    ((cnlDisj A B).realize v).oneMem ↔ (A.realize v).oneMem ∨ (B.realize v).oneMem := by simp

/-- Dunn falsity condition for `cnlDisj` under `O1`: $0 \in V(A \lor B)$ iff $0 \in V(A)$ and
$0 \in V(B)$. -/
theorem zeroMem_realize_cnlDisj_iff {P : Type*} (A B : cnlLang.Term P) (v : P → FDEVal) :
    ((cnlDisj A B).realize v).zeroMem ↔ (A.realize v).zeroMem ∧ (B.realize v).zeroMem := by simp

end Option1

/-! #### Option 2 (Kamide negation, truth connectives, and non-falsity preservation) -/

/-- `cnlLang`-structure on `FDEVal` for the second Carnapian interpretation (`O2`): Kamide's unary
operator with Belnap–Dunn truth-lattice conjunction and disjunction. -/
@[instance_reducible]
def option2Struct : cnlLang.Structure FDEVal :=
  cnlStructOf kamideNeg fdeTruthConj fdeTruthDisj

/-- Definitional expansion of `option2Struct`. -/
theorem option2Struct_def :
    option2Struct = cnlStructOf kamideNeg fdeTruthConj fdeTruthDisj := rfl

/-- Designated set `{v | ¬ v.zeroMem}` (`{vt, vn}`, non-falsity preservation) for `O2`. -/
def option2Designated : Set FDEVal := {v : FDEVal | ¬ v.zeroMem}

/-- Definitional expansion of `option2Designated`. -/
theorem option2Designated_def : option2Designated = {v : FDEVal | ¬ v.zeroMem} := rfl

/-- Membership characterization for `option2Designated`. -/
@[simp]
theorem mem_option2Designated_iff (v : FDEVal) : v ∈ option2Designated ↔ ¬ v.zeroMem := Iff.rfl

/-- Logical matrix for the second Carnapian interpretation (`O2`). -/
def option2Matrix : @LogicalMatrix cnlLang FDEVal option2Struct _ :=
  @LogicalMatrix.mk cnlLang FDEVal option2Struct _ option2Designated

/-- Definitional expansion of `option2Matrix`. -/
theorem option2Matrix_def :
    option2Matrix = @LogicalMatrix.mk cnlLang FDEVal option2Struct _ option2Designated := rfl

/-- Designated set of `option2Matrix`. -/
@[simp]
theorem option2Matrix_designated :
    @LogicalMatrix.designated cnlLang FDEVal option2Struct _ option2Matrix = option2Designated :=
  rfl

/-- $\textsc{Set-Fmla}$ consequence relation of `option2Matrix`. -/
def option2SetFmlaRel (P : Type*) : SetFmlaRelation cnlLang P :=
  @LogicalMatrix.setFmlaRel cnlLang FDEVal option2Struct _ option2Matrix P

/-- $\textsc{Set-Set}$ consequence relation of `option2Matrix`. -/
def option2SetSetRel (P : Type*) : SetSetRelation cnlLang P :=
  @LogicalMatrix.setSetRel cnlLang FDEVal option2Struct _ option2Matrix P

/-- Translation `Val4 → FDEVal` for the second Carnapian interpretation (`O2`): `v1 ↦ vt`,
`v0 ↦ vf`, `vi ↦ vn`, `vj ↦ vb`. -/
def option2Map : Val4 → FDEVal
  | .v1 => .vt
  | .vi => .vn
  | .vj => .vb
  | .v0 => .vf

/-- Inverse translation `FDEVal → Val4` for `O2`. -/
def option2MapInv : FDEVal → Val4
  | .vt => .v1
  | .vn => .vi
  | .vb => .vj
  | .vf => .v0

/-- `cnlLang`-algebra isomorphism `Val4 ≃[cnlLang] FDEVal` for `O2`. -/
def option2Equiv : @Language.Equiv cnlLang Val4 FDEVal _ option2Struct :=
  optionEquivOf kamideNeg fdeTruthConj fdeTruthDisj option2Map option2MapInv
    (fun a ↦ by cases a <;> rfl) (fun b ↦ by cases b <;> rfl)
    (fun a ↦ by cases a <;> rfl)
    (fun a b ↦ by cases a <;> cases b <;> rfl)
    (fun a b ↦ by cases a <;> cases b <;> rfl)

/-- Coercion action of `option2Equiv` coincides with `option2Map`. -/
@[simp]
theorem option2Equiv_apply (a : Val4) : option2Equiv a = option2Map a := rfl

/-- `option2Map` preserves and reflects designation between `cnlDesignated` and
`option2Designated`. -/
theorem option2_mem_designated_iff (a : Val4) :
    a ∈ cnlDesignated ↔ option2Map a ∈ option2Designated := by
  cases a <;> simp [option2Map]

/-- `option2Matrix` induces the exact same $\textsc{Set-Fmla}$ consequence relation as `cnlMatrix`.
-/
theorem option2Matrix_setFmlaRel_eq (P : Type*) :
    @LogicalMatrix.setFmlaRel cnlLang FDEVal option2Struct _ option2Matrix P =
      cnlMatrix.setFmlaRel P :=
  (@LogicalMatrix.setFmlaRel_eq_of_equiv cnlLang Val4 FDEVal _ option2Struct _ _
    cnlMatrix option2Matrix option2Equiv
    (fun a ↦ by simpa only [cnlMatrix_designated, option2Matrix_designated,
      option2Equiv_apply] using option2_mem_designated_iff a) P).symm

/-- `option2SetFmlaRel` coincides with `cnlSemEntails`. -/
theorem option2SetFmlaRel_eq_cnlSemEntails (P : Type*) :
    option2SetFmlaRel P = cnlSemEntails := by
  ext Γ A
  have h := congrFun (congrFun (option2Matrix_setFmlaRel_eq P) Γ) A
  rw [option2SetFmlaRel, h, cnlSemEntails_def]

/-- `option2Matrix` induces the exact same $\textsc{Set-Set}$ consequence relation as `cnlMatrix`.
-/
theorem option2Matrix_setSetRel_eq (P : Type*) :
    @LogicalMatrix.setSetRel cnlLang FDEVal option2Struct _ option2Matrix P =
      cnlMatrix.setSetRel P :=
  (@LogicalMatrix.setSetRel_eq_of_equiv cnlLang Val4 FDEVal _ option2Struct _ _
    cnlMatrix option2Matrix option2Equiv
    (fun a ↦ by simpa only [cnlMatrix_designated, option2Matrix_designated,
      option2Equiv_apply] using option2_mem_designated_iff a) P).symm

/-- `option2SetSetRel` coincides with `cnlMatrix.setSetRel P`. -/
theorem option2SetSetRel_eq_cnlMatrix (P : Type*) :
    option2SetSetRel P = cnlMatrix.setSetRel P :=
  option2Matrix_setSetRel_eq P

/-- Functional completeness transfers across `option2Equiv`. -/
theorem option2_isFunctionallyComplete_iff :
    IsFunctionallyComplete cnlLang Val4 ↔
      @IsFunctionallyComplete cnlLang FDEVal option2Struct :=
  @isFunctionallyComplete_iff_of_equiv cnlLang Val4 FDEVal _ option2Struct option2Equiv

namespace Option2

/-- Scoped `cnlLang.Structure FDEVal` instance for the second Carnapian interpretation (`O2`). -/
scoped instance instStructureFDEVal : cnlLang.Structure FDEVal := option2Struct

/-- Realization of `cnlNeg A` under `O2`. -/
theorem realize_cnlNeg {P : Type*} (A : cnlLang.Term P) (v : P → FDEVal) :
    (cnlNeg A).realize v = kamideNeg (A.realize v) :=
  realize_cnlNeg_of kamideNeg fdeTruthConj fdeTruthDisj A v

/-- Realization of `cnlConj A B` under `O2`. -/
theorem realize_cnlConj {P : Type*} (A B : cnlLang.Term P) (v : P → FDEVal) :
    (cnlConj A B).realize v = fdeTruthConj (A.realize v) (B.realize v) :=
  realize_cnlConj_of kamideNeg fdeTruthConj fdeTruthDisj A B v

/-- Realization of `cnlDisj A B` under `O2`. -/
theorem realize_cnlDisj {P : Type*} (A B : cnlLang.Term P) (v : P → FDEVal) :
    (cnlDisj A B).realize v = fdeTruthDisj (A.realize v) (B.realize v) :=
  realize_cnlDisj_of kamideNeg fdeTruthConj fdeTruthDisj A B v

/-- Dunn truth condition for `cnlNeg` under `O2`: $1 \in V(\mathord{\sim} A)$ iff
$0 \in V(A)$. -/
theorem oneMem_realize_cnlNeg_iff {P : Type*} (A : cnlLang.Term P) (v : P → FDEVal) :
    ((cnlNeg A).realize v).oneMem ↔ (A.realize v).zeroMem := by simp

/-- Dunn falsity condition for `cnlNeg` under `O2`: $0 \in V(\mathord{\sim} A)$ iff
$1 \notin V(A)$. -/
theorem zeroMem_realize_cnlNeg_iff {P : Type*} (A : cnlLang.Term P) (v : P → FDEVal) :
    ((cnlNeg A).realize v).zeroMem ↔ ¬ (A.realize v).oneMem := by simp

/-- Dunn truth condition for `cnlConj` under `O2`: $1 \in V(A \land B)$ iff $1 \in V(A)$ and
$1 \in V(B)$. -/
theorem oneMem_realize_cnlConj_iff {P : Type*} (A B : cnlLang.Term P) (v : P → FDEVal) :
    ((cnlConj A B).realize v).oneMem ↔ (A.realize v).oneMem ∧ (B.realize v).oneMem := by simp

/-- Dunn falsity condition for `cnlConj` under `O2`: $0 \in V(A \land B)$ iff $0 \in V(A)$ or
$0 \in V(B)$. -/
theorem zeroMem_realize_cnlConj_iff {P : Type*} (A B : cnlLang.Term P) (v : P → FDEVal) :
    ((cnlConj A B).realize v).zeroMem ↔ (A.realize v).zeroMem ∨ (B.realize v).zeroMem := by simp

/-- Dunn truth condition for `cnlDisj` under `O2`: $1 \in V(A \lor B)$ iff $1 \in V(A)$ or
$1 \in V(B)$. -/
theorem oneMem_realize_cnlDisj_iff {P : Type*} (A B : cnlLang.Term P) (v : P → FDEVal) :
    ((cnlDisj A B).realize v).oneMem ↔ (A.realize v).oneMem ∨ (B.realize v).oneMem := by simp

/-- Dunn falsity condition for `cnlDisj` under `O2`: $0 \in V(A \lor B)$ iff $0 \in V(A)$ and
$0 \in V(B)$. -/
theorem zeroMem_realize_cnlDisj_iff {P : Type*} (A B : cnlLang.Term P) (v : P → FDEVal) :
    ((cnlDisj A B).realize v).zeroMem ↔ (A.realize v).zeroMem ∧ (B.realize v).zeroMem := by simp

end Option2

/-! #### Option 3 (Kamide negation, information connectives, and truth preservation) -/

/-- `cnlLang`-structure on `FDEVal` for the third Carnapian interpretation (`O3`): Kamide's unary
operator with Belnap–Dunn information-lattice conjunction and disjunction. -/
@[instance_reducible]
def option3Struct : cnlLang.Structure FDEVal :=
  cnlStructOf kamideNeg fdeInfoConj fdeInfoDisj

/-- Definitional expansion of `option3Struct`. -/
theorem option3Struct_def :
    option3Struct = cnlStructOf kamideNeg fdeInfoConj fdeInfoDisj := rfl

/-- Designated set `{v | v.oneMem}` (`{vt, vb}`, truth preservation) for `O3`. -/
def option3Designated : Set FDEVal := {v : FDEVal | v.oneMem}

/-- Definitional expansion of `option3Designated`. -/
theorem option3Designated_def : option3Designated = {v : FDEVal | v.oneMem} := rfl

/-- Membership characterization for `option3Designated`. -/
@[simp]
theorem mem_option3Designated_iff (v : FDEVal) : v ∈ option3Designated ↔ v.oneMem := Iff.rfl

/-- Logical matrix for the third Carnapian interpretation (`O3`). -/
def option3Matrix : @LogicalMatrix cnlLang FDEVal option3Struct _ :=
  @LogicalMatrix.mk cnlLang FDEVal option3Struct _ option3Designated

/-- Definitional expansion of `option3Matrix`. -/
theorem option3Matrix_def :
    option3Matrix = @LogicalMatrix.mk cnlLang FDEVal option3Struct _ option3Designated := rfl

/-- Designated set of `option3Matrix`. -/
@[simp]
theorem option3Matrix_designated :
    @LogicalMatrix.designated cnlLang FDEVal option3Struct _ option3Matrix = option3Designated :=
  rfl

/-- $\textsc{Set-Fmla}$ consequence relation of `option3Matrix`. -/
def option3SetFmlaRel (P : Type*) : SetFmlaRelation cnlLang P :=
  @LogicalMatrix.setFmlaRel cnlLang FDEVal option3Struct _ option3Matrix P

/-- $\textsc{Set-Set}$ consequence relation of `option3Matrix`. -/
def option3SetSetRel (P : Type*) : SetSetRelation cnlLang P :=
  @LogicalMatrix.setSetRel cnlLang FDEVal option3Struct _ option3Matrix P

/-- Translation `Val4 → FDEVal` for the third Carnapian interpretation (`O3`): `v1 ↦ vb`, `v0 ↦ vn`,
`vi ↦ vt`, `vj ↦ vf`. -/
def option3Map : Val4 → FDEVal
  | .v1 => .vb
  | .vi => .vt
  | .vj => .vf
  | .v0 => .vn

/-- Inverse translation `FDEVal → Val4` for `O3`. -/
def option3MapInv : FDEVal → Val4
  | .vb => .v1
  | .vt => .vi
  | .vf => .vj
  | .vn => .v0

/-- `cnlLang`-algebra isomorphism `Val4 ≃[cnlLang] FDEVal` for `O3`. -/
def option3Equiv : @Language.Equiv cnlLang Val4 FDEVal _ option3Struct :=
  optionEquivOf kamideNeg fdeInfoConj fdeInfoDisj option3Map option3MapInv
    (fun a ↦ by cases a <;> rfl) (fun b ↦ by cases b <;> rfl)
    (fun a ↦ by cases a <;> rfl)
    (fun a b ↦ by cases a <;> cases b <;> rfl)
    (fun a b ↦ by cases a <;> cases b <;> rfl)

/-- Coercion action of `option3Equiv` coincides with `option3Map`. -/
@[simp]
theorem option3Equiv_apply (a : Val4) : option3Equiv a = option3Map a := rfl

/-- `option3Map` preserves and reflects designation between `cnlDesignated` and
`option3Designated`. -/
theorem option3_mem_designated_iff (a : Val4) :
    a ∈ cnlDesignated ↔ option3Map a ∈ option3Designated := by
  cases a <;> simp [option3Map]

/-- `option3Matrix` induces the exact same $\textsc{Set-Fmla}$ consequence relation as `cnlMatrix`.
-/
theorem option3Matrix_setFmlaRel_eq (P : Type*) :
    @LogicalMatrix.setFmlaRel cnlLang FDEVal option3Struct _ option3Matrix P =
      cnlMatrix.setFmlaRel P :=
  (@LogicalMatrix.setFmlaRel_eq_of_equiv cnlLang Val4 FDEVal _ option3Struct _ _
    cnlMatrix option3Matrix option3Equiv
    (fun a ↦ by simpa only [cnlMatrix_designated, option3Matrix_designated,
      option3Equiv_apply] using option3_mem_designated_iff a) P).symm

/-- `option3SetFmlaRel` coincides with `cnlSemEntails`. -/
theorem option3SetFmlaRel_eq_cnlSemEntails (P : Type*) :
    option3SetFmlaRel P = cnlSemEntails := by
  ext Γ A
  have h := congrFun (congrFun (option3Matrix_setFmlaRel_eq P) Γ) A
  rw [option3SetFmlaRel, h, cnlSemEntails_def]

/-- `option3Matrix` induces the exact same $\textsc{Set-Set}$ consequence relation as `cnlMatrix`.
-/
theorem option3Matrix_setSetRel_eq (P : Type*) :
    @LogicalMatrix.setSetRel cnlLang FDEVal option3Struct _ option3Matrix P =
      cnlMatrix.setSetRel P :=
  (@LogicalMatrix.setSetRel_eq_of_equiv cnlLang Val4 FDEVal _ option3Struct _ _
    cnlMatrix option3Matrix option3Equiv
    (fun a ↦ by simpa only [cnlMatrix_designated, option3Matrix_designated,
      option3Equiv_apply] using option3_mem_designated_iff a) P).symm

/-- `option3SetSetRel` coincides with `cnlMatrix.setSetRel P`. -/
theorem option3SetSetRel_eq_cnlMatrix (P : Type*) :
    option3SetSetRel P = cnlMatrix.setSetRel P :=
  option3Matrix_setSetRel_eq P

/-- Functional completeness transfers across `option3Equiv`. -/
theorem option3_isFunctionallyComplete_iff :
    IsFunctionallyComplete cnlLang Val4 ↔
      @IsFunctionallyComplete cnlLang FDEVal option3Struct :=
  @isFunctionallyComplete_iff_of_equiv cnlLang Val4 FDEVal _ option3Struct option3Equiv

namespace Option3

/-- Scoped `cnlLang.Structure FDEVal` instance for the third Carnapian interpretation (`O3`). -/
scoped instance instStructureFDEVal : cnlLang.Structure FDEVal := option3Struct

/-- Realization of `cnlNeg A` under `O3`. -/
theorem realize_cnlNeg {P : Type*} (A : cnlLang.Term P) (v : P → FDEVal) :
    (cnlNeg A).realize v = kamideNeg (A.realize v) :=
  realize_cnlNeg_of kamideNeg fdeInfoConj fdeInfoDisj A v

/-- Realization of `cnlConj A B` under `O3`. -/
theorem realize_cnlConj {P : Type*} (A B : cnlLang.Term P) (v : P → FDEVal) :
    (cnlConj A B).realize v = fdeInfoConj (A.realize v) (B.realize v) :=
  realize_cnlConj_of kamideNeg fdeInfoConj fdeInfoDisj A B v

/-- Realization of `cnlDisj A B` under `O3`. -/
theorem realize_cnlDisj {P : Type*} (A B : cnlLang.Term P) (v : P → FDEVal) :
    (cnlDisj A B).realize v = fdeInfoDisj (A.realize v) (B.realize v) :=
  realize_cnlDisj_of kamideNeg fdeInfoConj fdeInfoDisj A B v

/-- Dunn truth condition for `cnlNeg` under `O3`: $1 \in V(\mathord{\sim} A)$ iff
$0 \in V(A)$. -/
theorem oneMem_realize_cnlNeg_iff {P : Type*} (A : cnlLang.Term P) (v : P → FDEVal) :
    ((cnlNeg A).realize v).oneMem ↔ (A.realize v).zeroMem := by simp

/-- Dunn falsity condition for `cnlNeg` under `O3`: $0 \in V(\mathord{\sim} A)$ iff
$1 \notin V(A)$. -/
theorem zeroMem_realize_cnlNeg_iff {P : Type*} (A : cnlLang.Term P) (v : P → FDEVal) :
    ((cnlNeg A).realize v).zeroMem ↔ ¬ (A.realize v).oneMem := by simp

/-- Dunn truth condition for `cnlConj` under `O3`: $1 \in V(A \land B)$ iff $1 \in V(A)$ and
$1 \in V(B)$. -/
theorem oneMem_realize_cnlConj_iff {P : Type*} (A B : cnlLang.Term P) (v : P → FDEVal) :
    ((cnlConj A B).realize v).oneMem ↔ (A.realize v).oneMem ∧ (B.realize v).oneMem := by simp

/-- Dunn falsity condition for `cnlConj` under `O3`: $0 \in V(A \land B)$ iff $0 \in V(A)$ and
$0 \in V(B)$. -/
theorem zeroMem_realize_cnlConj_iff {P : Type*} (A B : cnlLang.Term P) (v : P → FDEVal) :
    ((cnlConj A B).realize v).zeroMem ↔ (A.realize v).zeroMem ∧ (B.realize v).zeroMem := by simp

/-- Dunn truth condition for `cnlDisj` under `O3`: $1 \in V(A \lor B)$ iff $1 \in V(A)$ or
$1 \in V(B)$. -/
theorem oneMem_realize_cnlDisj_iff {P : Type*} (A B : cnlLang.Term P) (v : P → FDEVal) :
    ((cnlDisj A B).realize v).oneMem ↔ (A.realize v).oneMem ∨ (B.realize v).oneMem := by simp

/-- Dunn falsity condition for `cnlDisj` under `O3`: $0 \in V(A \lor B)$ iff $0 \in V(A)$ or
$0 \in V(B)$. -/
theorem zeroMem_realize_cnlDisj_iff {P : Type*} (A B : cnlLang.Term P) (v : P → FDEVal) :
    ((cnlDisj A B).realize v).zeroMem ↔ (A.realize v).zeroMem ∨ (B.realize v).zeroMem := by simp

end Option3

/-! #### Option 4 (Ruet negation, information connectives, and falsity preservation) -/

/-- `cnlLang`-structure on `FDEVal` for the fourth Carnapian interpretation (`O4`): Ruet's unary
operator with Belnap–Dunn information-lattice conjunction and disjunction. -/
@[instance_reducible]
def option4Struct : cnlLang.Structure FDEVal :=
  cnlStructOf ruetNeg fdeInfoConj fdeInfoDisj

/-- Definitional expansion of `option4Struct`. -/
theorem option4Struct_def : option4Struct = cnlStructOf ruetNeg fdeInfoConj fdeInfoDisj := rfl

/-- Designated set `{v | v.zeroMem}` (`{vb, vf}`, falsity preservation) for `O4`. -/
def option4Designated : Set FDEVal := {v : FDEVal | v.zeroMem}

/-- Definitional expansion of `option4Designated`. -/
theorem option4Designated_def : option4Designated = {v : FDEVal | v.zeroMem} := rfl

/-- Membership characterization for `option4Designated`. -/
@[simp]
theorem mem_option4Designated_iff (v : FDEVal) : v ∈ option4Designated ↔ v.zeroMem := Iff.rfl

/-- Logical matrix for the fourth Carnapian interpretation (`O4`). -/
def option4Matrix : @LogicalMatrix cnlLang FDEVal option4Struct _ :=
  @LogicalMatrix.mk cnlLang FDEVal option4Struct _ option4Designated

/-- Definitional expansion of `option4Matrix`. -/
theorem option4Matrix_def :
    option4Matrix = @LogicalMatrix.mk cnlLang FDEVal option4Struct _ option4Designated := rfl

/-- Designated set of `option4Matrix`. -/
@[simp]
theorem option4Matrix_designated :
    @LogicalMatrix.designated cnlLang FDEVal option4Struct _ option4Matrix = option4Designated :=
  rfl

/-- $\textsc{Set-Fmla}$ consequence relation of `option4Matrix`. -/
def option4SetFmlaRel (P : Type*) : SetFmlaRelation cnlLang P :=
  @LogicalMatrix.setFmlaRel cnlLang FDEVal option4Struct _ option4Matrix P

/-- $\textsc{Set-Set}$ consequence relation of `option4Matrix`. -/
def option4SetSetRel (P : Type*) : SetSetRelation cnlLang P :=
  @LogicalMatrix.setSetRel cnlLang FDEVal option4Struct _ option4Matrix P

/-- Translation `Val4 → FDEVal` for the fourth Carnapian interpretation (`O4`): `v1 ↦ vb`,
`v0 ↦ vn`, `vi ↦ vf`, `vj ↦ vt`. -/
def option4Map : Val4 → FDEVal
  | .v1 => .vb
  | .vi => .vf
  | .vj => .vt
  | .v0 => .vn

/-- Inverse translation `FDEVal → Val4` for `O4`. -/
def option4MapInv : FDEVal → Val4
  | .vb => .v1
  | .vf => .vi
  | .vt => .vj
  | .vn => .v0

/-- `cnlLang`-algebra isomorphism `Val4 ≃[cnlLang] FDEVal` for `O4`. -/
def option4Equiv : @Language.Equiv cnlLang Val4 FDEVal _ option4Struct :=
  optionEquivOf ruetNeg fdeInfoConj fdeInfoDisj option4Map option4MapInv
    (fun a ↦ by cases a <;> rfl) (fun b ↦ by cases b <;> rfl)
    (fun a ↦ by cases a <;> rfl)
    (fun a b ↦ by cases a <;> cases b <;> rfl)
    (fun a b ↦ by cases a <;> cases b <;> rfl)

/-- Coercion action of `option4Equiv` coincides with `option4Map`. -/
@[simp]
theorem option4Equiv_apply (a : Val4) : option4Equiv a = option4Map a := rfl

/-- `option4Map` preserves and reflects designation between `cnlDesignated` and
`option4Designated`. -/
theorem option4_mem_designated_iff (a : Val4) :
    a ∈ cnlDesignated ↔ option4Map a ∈ option4Designated := by
  cases a <;> simp [option4Map]

/-- `option4Matrix` induces the exact same $\textsc{Set-Fmla}$ consequence relation as `cnlMatrix`.
-/
theorem option4Matrix_setFmlaRel_eq (P : Type*) :
    @LogicalMatrix.setFmlaRel cnlLang FDEVal option4Struct _ option4Matrix P =
      cnlMatrix.setFmlaRel P :=
  (@LogicalMatrix.setFmlaRel_eq_of_equiv cnlLang Val4 FDEVal _ option4Struct _ _
    cnlMatrix option4Matrix option4Equiv
    (fun a ↦ by simpa only [cnlMatrix_designated, option4Matrix_designated,
      option4Equiv_apply] using option4_mem_designated_iff a) P).symm

/-- `option4SetFmlaRel` coincides with `cnlSemEntails`. -/
theorem option4SetFmlaRel_eq_cnlSemEntails (P : Type*) :
    option4SetFmlaRel P = cnlSemEntails := by
  ext Γ A
  have h := congrFun (congrFun (option4Matrix_setFmlaRel_eq P) Γ) A
  rw [option4SetFmlaRel, h, cnlSemEntails_def]

/-- `option4Matrix` induces the exact same $\textsc{Set-Set}$ consequence relation as `cnlMatrix`.
-/
theorem option4Matrix_setSetRel_eq (P : Type*) :
    @LogicalMatrix.setSetRel cnlLang FDEVal option4Struct _ option4Matrix P =
      cnlMatrix.setSetRel P :=
  (@LogicalMatrix.setSetRel_eq_of_equiv cnlLang Val4 FDEVal _ option4Struct _ _
    cnlMatrix option4Matrix option4Equiv
    (fun a ↦ by simpa only [cnlMatrix_designated, option4Matrix_designated,
      option4Equiv_apply] using option4_mem_designated_iff a) P).symm

/-- `option4SetSetRel` coincides with `cnlMatrix.setSetRel P`. -/
theorem option4SetSetRel_eq_cnlMatrix (P : Type*) :
    option4SetSetRel P = cnlMatrix.setSetRel P :=
  option4Matrix_setSetRel_eq P

/-- Functional completeness transfers across `option4Equiv`. -/
theorem option4_isFunctionallyComplete_iff :
    IsFunctionallyComplete cnlLang Val4 ↔
      @IsFunctionallyComplete cnlLang FDEVal option4Struct :=
  @isFunctionallyComplete_iff_of_equiv cnlLang Val4 FDEVal _ option4Struct option4Equiv

namespace Option4

/-- Scoped `cnlLang.Structure FDEVal` instance for the fourth Carnapian interpretation (`O4`). -/
scoped instance instStructureFDEVal : cnlLang.Structure FDEVal := option4Struct

/-- Realization of `cnlNeg A` under `O4`. -/
theorem realize_cnlNeg {P : Type*} (A : cnlLang.Term P) (v : P → FDEVal) :
    (cnlNeg A).realize v = ruetNeg (A.realize v) :=
  realize_cnlNeg_of ruetNeg fdeInfoConj fdeInfoDisj A v

/-- Realization of `cnlConj A B` under `O4`. -/
theorem realize_cnlConj {P : Type*} (A B : cnlLang.Term P) (v : P → FDEVal) :
    (cnlConj A B).realize v = fdeInfoConj (A.realize v) (B.realize v) :=
  realize_cnlConj_of ruetNeg fdeInfoConj fdeInfoDisj A B v

/-- Realization of `cnlDisj A B` under `O4`. -/
theorem realize_cnlDisj {P : Type*} (A B : cnlLang.Term P) (v : P → FDEVal) :
    (cnlDisj A B).realize v = fdeInfoDisj (A.realize v) (B.realize v) :=
  realize_cnlDisj_of ruetNeg fdeInfoConj fdeInfoDisj A B v

/-- Dunn truth condition for `cnlNeg` under `O4`: $1 \in V(\mathord{\sim} A)$ iff
$0 \notin V(A)$. -/
theorem oneMem_realize_cnlNeg_iff {P : Type*} (A : cnlLang.Term P) (v : P → FDEVal) :
    ((cnlNeg A).realize v).oneMem ↔ ¬ (A.realize v).zeroMem := by simp

/-- Dunn falsity condition for `cnlNeg` under `O4`: $0 \in V(\mathord{\sim} A)$ iff
$1 \in V(A)$. -/
theorem zeroMem_realize_cnlNeg_iff {P : Type*} (A : cnlLang.Term P) (v : P → FDEVal) :
    ((cnlNeg A).realize v).zeroMem ↔ (A.realize v).oneMem := by simp

/-- Dunn truth condition for `cnlConj` under `O4`: $1 \in V(A \land B)$ iff $1 \in V(A)$ and
$1 \in V(B)$. -/
theorem oneMem_realize_cnlConj_iff {P : Type*} (A B : cnlLang.Term P) (v : P → FDEVal) :
    ((cnlConj A B).realize v).oneMem ↔ (A.realize v).oneMem ∧ (B.realize v).oneMem := by simp

/-- Dunn falsity condition for `cnlConj` under `O4`: $0 \in V(A \land B)$ iff $0 \in V(A)$ and
$0 \in V(B)$. -/
theorem zeroMem_realize_cnlConj_iff {P : Type*} (A B : cnlLang.Term P) (v : P → FDEVal) :
    ((cnlConj A B).realize v).zeroMem ↔ (A.realize v).zeroMem ∧ (B.realize v).zeroMem := by simp

/-- Dunn truth condition for `cnlDisj` under `O4`: $1 \in V(A \lor B)$ iff $1 \in V(A)$ or
$1 \in V(B)$. -/
theorem oneMem_realize_cnlDisj_iff {P : Type*} (A B : cnlLang.Term P) (v : P → FDEVal) :
    ((cnlDisj A B).realize v).oneMem ↔ (A.realize v).oneMem ∨ (B.realize v).oneMem := by simp

/-- Dunn falsity condition for `cnlDisj` under `O4`: $0 \in V(A \lor B)$ iff $0 \in V(A)$ or
$0 \in V(B)$. -/
theorem zeroMem_realize_cnlDisj_iff {P : Type*} (A B : cnlLang.Term P) (v : P → FDEVal) :
    ((cnlDisj A B).realize v).zeroMem ↔ (A.realize v).zeroMem ∨ (B.realize v).zeroMem := by simp

end Option4

/-! #### Pairwise Distinctness and Truth-Preservation Divergence -/

/-- All four Carnapian correspondence bijections `option1Map`, `option2Map`, `option3Map`, and
`option4Map` are pairwise distinct. -/
theorem option_maps_pairwise_ne :
    option1Map ≠ option2Map ∧ option1Map ≠ option3Map ∧ option1Map ≠ option4Map ∧
      option2Map ≠ option3Map ∧ option2Map ≠ option4Map ∧ option3Map ≠ option4Map := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have hv := congrFun h .vi; simp [option1Map, option2Map] at hv
  · intro h; have hv := congrFun h .v1; simp [option1Map, option3Map] at hv
  · intro h; have hv := congrFun h .v1; simp [option1Map, option4Map] at hv
  · intro h; have hv := congrFun h .v1; simp [option2Map, option3Map] at hv
  · intro h; have hv := congrFun h .v1; simp [option2Map, option4Map] at hv
  · intro h; have hv := congrFun h .vi; simp [option3Map, option4Map] at hv

/-- All four Carnapian interpretation tuples `(negOp, conjOp, disjOp, designated)` on `FDEVal`
are pairwise distinct. -/
theorem option_interpretations_pairwise_distinct :
    (ruetNeg, fdeTruthConj, fdeTruthDisj, option1Designated) ≠
        (kamideNeg, fdeTruthConj, fdeTruthDisj, option2Designated) ∧
      (ruetNeg, fdeTruthConj, fdeTruthDisj, option1Designated) ≠
        (kamideNeg, fdeInfoConj, fdeInfoDisj, option3Designated) ∧
      (ruetNeg, fdeTruthConj, fdeTruthDisj, option1Designated) ≠
        (ruetNeg, fdeInfoConj, fdeInfoDisj, option4Designated) ∧
      (kamideNeg, fdeTruthConj, fdeTruthDisj, option2Designated) ≠
        (kamideNeg, fdeInfoConj, fdeInfoDisj, option3Designated) ∧
      (kamideNeg, fdeTruthConj, fdeTruthDisj, option2Designated) ≠
        (ruetNeg, fdeInfoConj, fdeInfoDisj, option4Designated) ∧
      (kamideNeg, fdeInfoConj, fdeInfoDisj, option3Designated) ≠
        (ruetNeg, fdeInfoConj, fdeInfoDisj, option4Designated) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hv := congrFun (Prod.mk.inj h).1 .vt
    simp [ruetNeg, kamideNeg] at hv
  · intro h
    have hv := congrFun (Prod.mk.inj h).1 .vt
    simp [ruetNeg, kamideNeg] at hv
  · intro h
    have hv := congrFun (congrFun (Prod.mk.inj (Prod.mk.inj h).2).1 .vt) .vb
    simp [fdeTruthConj, fdeInfoConj] at hv
  · intro h
    have hv := congrFun (congrFun (Prod.mk.inj (Prod.mk.inj h).2).1 .vt) .vb
    simp [fdeTruthConj, fdeInfoConj] at hv
  · intro h
    have hv := congrFun (Prod.mk.inj h).1 .vt
    simp [kamideNeg, ruetNeg] at hv
  · intro h
    have hv := congrFun (Prod.mk.inj h).1 .vt
    simp [kamideNeg, ruetNeg] at hv

/-- Truth-preservation variant of the second interpretation (`option2Struct` with `{v | v.oneMem}`,
i.e. `{vt, vb}`). -/
def option2TruthDesignated : Set FDEVal := {v : FDEVal | v.oneMem}

/-- Membership characterization for `option2TruthDesignated`. -/
@[simp]
theorem mem_option2TruthDesignated_iff (v : FDEVal) :
    v ∈ option2TruthDesignated ↔ v.oneMem := Iff.rfl

/-- Logical matrix formed by equipping `option2Struct` with truth preservation `{v | v.oneMem}`
instead of non-falsity preservation `{v | ¬ v.zeroMem}`. -/
def option2TruthMatrix : @LogicalMatrix cnlLang FDEVal option2Struct _ :=
  @LogicalMatrix.mk cnlLang FDEVal option2Struct _ option2TruthDesignated

/-- Definitional expansion of `option2TruthMatrix`. -/
theorem option2TruthMatrix_def :
    option2TruthMatrix = @LogicalMatrix.mk cnlLang FDEVal option2Struct _ option2TruthDesignated :=
  rfl

/-- Designated set of `option2TruthMatrix`. -/
@[simp] theorem option2TruthMatrix_designated :
    @LogicalMatrix.designated cnlLang FDEVal option2Struct _ option2TruthMatrix =
      option2TruthDesignated := rfl

private theorem kamide_disj_dneg_eq_vt (a : FDEVal) :
    fdeTruthDisj a (kamideNeg (kamideNeg a)) = .vt := by cases a <;> rfl

private theorem kamide_conj_dneg_eq_vf (a : FDEVal) :
    fdeTruthConj a (kamideNeg (kamideNeg a)) = .vf := by cases a <;> rfl

/-- Under `option2Struct`, $\mathord{\sim}(A \lor \mathord{\sim}\mathord{\sim} A)$ evaluates
identically to `FDEVal.vn`. -/
theorem option2_realize_neg_disj_dneg {P : Type*} (A : cnlLang.Term P) (v : P → FDEVal) :
    @Term.realize cnlLang FDEVal option2Struct P v
      (cnlNeg (cnlDisj A (cnlNeg (cnlNeg A)))) = .vn := by
  rw [option2Struct_def, realize_cnlNeg_of, realize_cnlDisj_of, realize_cnlNeg_of,
    realize_cnlNeg_of, kamide_disj_dneg_eq_vt]
  rfl

/-- Under `option2Struct`, $\mathord{\sim}(A \land \mathord{\sim}\mathord{\sim} A)$ evaluates
identically to `FDEVal.vb`. -/
theorem option2_realize_neg_conj_dneg {P : Type*} (A : cnlLang.Term P) (v : P → FDEVal) :
    @Term.realize cnlLang FDEVal option2Struct P v
      (cnlNeg (cnlConj A (cnlNeg (cnlNeg A)))) = .vb := by
  rw [option2Struct_def, realize_cnlNeg_of, realize_cnlConj_of, realize_cnlNeg_of,
    realize_cnlNeg_of, kamide_conj_dneg_eq_vf]
  rfl

/-- $\mathord{\sim}(A \lor \mathord{\sim}\mathord{\sim} A)$ is valid in `option2Matrix` (and in
`cnlSemEntails`), whereas it fails in `option2TruthMatrix`. -/
theorem option2_vs_option2Truth_neg_disj_dneg {P : Type*} (A : cnlLang.Term P) :
    @LogicalMatrix.setFmlaRel cnlLang FDEVal option2Struct _ option2Matrix P ∅
        (cnlNeg (cnlDisj A (cnlNeg (cnlNeg A)))) ∧
      cnlSemEntails (∅ : Set (cnlLang.Term P)) (cnlNeg (cnlDisj A (cnlNeg (cnlNeg A)))) ∧
      ¬ @LogicalMatrix.setFmlaRel cnlLang FDEVal option2Struct _ option2TruthMatrix P ∅
        (cnlNeg (cnlDisj A (cnlNeg (cnlNeg A)))) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [@LogicalMatrix.setFmlaRel_iff cnlLang FDEVal option2Struct _ P option2Matrix]
    intro v _; rw [option2_realize_neg_disj_dneg]; simp
  · rw [cnlSemEntails_iff]
    intro v _; rw [realize_neg_disj_dneg_eq_vi]; exact vi_mem_cnlDesignated
  · rw [@LogicalMatrix.setFmlaRel_iff cnlLang FDEVal option2Struct _ P option2TruthMatrix]
    intro h
    have hmem := h (fun _ ↦ .vt) (fun _ hx ↦ False.elim hx)
    rw [option2_realize_neg_disj_dneg, option2TruthMatrix_designated,
      mem_option2TruthDesignated_iff] at hmem
    exact vn_not_oneMem hmem

/-- $\mathord{\sim}(A \land \mathord{\sim}\mathord{\sim} A) \models B$ holds in `option2Matrix`
(and in `cnlSemEntails`), whereas for `B = Term.var q` it fails in `option2TruthMatrix`. -/
theorem option2_vs_option2Truth_neg_conj_dneg {P : Type*} (A : cnlLang.Term P) (q : P) :
    @LogicalMatrix.setFmlaRel cnlLang FDEVal option2Struct _ option2Matrix P
        {cnlNeg (cnlConj A (cnlNeg (cnlNeg A)))} (Term.var q) ∧
      cnlSemEntails {cnlNeg (cnlConj A (cnlNeg (cnlNeg A)))} (Term.var q) ∧
      ¬ @LogicalMatrix.setFmlaRel cnlLang FDEVal option2Struct _ option2TruthMatrix P
        {cnlNeg (cnlConj A (cnlNeg (cnlNeg A)))} (Term.var q) := by
  refine ⟨?_, cnlSemEntails_neg_conj_dneg A (Term.var q), ?_⟩
  · rw [@LogicalMatrix.setFmlaRel_iff cnlLang FDEVal option2Struct _ P option2Matrix]
    intro v hv
    have hprem := hv _ (Set.mem_singleton _)
    rw [option2_realize_neg_conj_dneg, option2Matrix_designated,
      mem_option2Designated_iff] at hprem
    exact False.elim (hprem vb_zeroMem)
  · rw [@LogicalMatrix.setFmlaRel_iff cnlLang FDEVal option2Struct _ P option2TruthMatrix]
    intro h
    have hconcl := h (fun _ ↦ .vf) fun _ hmem ↦ by
      rw [Set.mem_singleton_iff.mp hmem, option2_realize_neg_conj_dneg]; simp
    simp only [Term.realize_var, option2TruthMatrix_designated,
      mem_option2TruthDesignated_iff] at hconcl
    exact vf_not_oneMem hconcl

/-- Truth preservation (`option2TruthMatrix`) and non-falsity preservation (`option2Matrix` /
`cnlSemEntails`) define strictly different $\textsc{Set-Fmla}$ consequence relations over any
nonempty variable type `P`. -/
theorem option2TruthMatrix_setFmlaRel_ne (P : Type*) [Nonempty P] :
    @LogicalMatrix.setFmlaRel cnlLang FDEVal option2Struct _ option2TruthMatrix P ≠
      @LogicalMatrix.setFmlaRel cnlLang FDEVal option2Struct _ option2Matrix P ∧
      @LogicalMatrix.setFmlaRel cnlLang FDEVal option2Struct _ option2TruthMatrix P ≠
        cnlSemEntails := by
  obtain ⟨p⟩ := ‹Nonempty P›
  let φ : cnlLang.Term P := cnlNeg (cnlDisj (Term.var p) (cnlNeg (cnlNeg (Term.var p))))
  obtain ⟨h2, hcnl, h2t⟩ := option2_vs_option2Truth_neg_disj_dneg (Term.var p)
  refine ⟨fun heq ↦ h2t (heq.symm ▸ h2), fun heq ↦ h2t ?_⟩
  exact (congrFun (congrFun heq ∅) φ).mpr hcnl

end CarnapianOptions

/-! ### Haackian Common Ground and Philosophical Reflections -/

section Reflections

/-- Across all four Carnapian structures on `FDEVal`, the Dunn truth condition for conjunction and
disjunction is invariant and coincides with the classical truth condition. -/
theorem all_options_conj_disj_oneMem_invariant (S : cnlLang.Structure FDEVal)
    (hS : S = option1Struct ∨ S = option2Struct ∨ S = option3Struct ∨ S = option4Struct)
    {P : Type*} (A B : cnlLang.Term P) (v : P → FDEVal) :
    ((@Term.realize cnlLang FDEVal S P v (cnlConj A B)).oneMem ↔
        (@Term.realize cnlLang FDEVal S P v A).oneMem ∧
          (@Term.realize cnlLang FDEVal S P v B).oneMem) ∧
      ((@Term.realize cnlLang FDEVal S P v (cnlDisj A B)).oneMem ↔
        (@Term.realize cnlLang FDEVal S P v A).oneMem ∨
          (@Term.realize cnlLang FDEVal S P v B).oneMem) := by
  rcases hS with rfl | rfl | rfl | rfl
  · exact ⟨Option1.oneMem_realize_cnlConj_iff A B v, Option1.oneMem_realize_cnlDisj_iff A B v⟩
  · exact ⟨Option2.oneMem_realize_cnlConj_iff A B v, Option2.oneMem_realize_cnlDisj_iff A B v⟩
  · exact ⟨Option3.oneMem_realize_cnlConj_iff A B v, Option3.oneMem_realize_cnlDisj_iff A B v⟩
  · exact ⟨Option4.oneMem_realize_cnlConj_iff A B v, Option4.oneMem_realize_cnlDisj_iff A B v⟩

/-- Comparing Options 1 and 2 on a proposition evaluating to pure truth `vt`: Option 1 evaluates
`~A` to `vb` (both `1` and `0`) while Option 2 evaluates `~A` to `vn` (neither `1` nor `0`), yet
both agree that `A ∨ ~~A` evaluates to `vt`. -/
theorem option1_vs_option2_negation_on_vt {P : Type*} (A : cnlLang.Term P)
    (v₁ v₂ : P → FDEVal)
    (hv1 : @Term.realize cnlLang FDEVal option1Struct P v₁ A = .vt)
    (hv2 : @Term.realize cnlLang FDEVal option2Struct P v₂ A = .vt) :
    (@Term.realize cnlLang FDEVal option1Struct P v₁ (cnlNeg A) = .vb ∧
      (@Term.realize cnlLang FDEVal option1Struct P v₁ (cnlNeg A)).oneMem ∧
      (@Term.realize cnlLang FDEVal option1Struct P v₁ (cnlNeg A)).zeroMem) ∧
    (@Term.realize cnlLang FDEVal option2Struct P v₂ (cnlNeg A) = .vn ∧
      ¬ (@Term.realize cnlLang FDEVal option2Struct P v₂ (cnlNeg A)).oneMem ∧
      ¬ (@Term.realize cnlLang FDEVal option2Struct P v₂ (cnlNeg A)).zeroMem) ∧
    (@Term.realize cnlLang FDEVal option1Struct P v₁ (cnlDisj A (cnlNeg (cnlNeg A))) = .vt ∧
      @Term.realize cnlLang FDEVal option2Struct P v₂ (cnlDisj A (cnlNeg (cnlNeg A))) = .vt) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [option1Struct_def, realize_cnlNeg_of, ← option1Struct_def, hv1]; rfl
  · rw [option1Struct_def, realize_cnlNeg_of, ← option1Struct_def, hv1]; simp [ruetNeg]
  · rw [option1Struct_def, realize_cnlNeg_of, ← option1Struct_def, hv1]; simp [ruetNeg]
  · rw [option2Struct_def, realize_cnlNeg_of, ← option2Struct_def, hv2]; rfl
  · rw [option2Struct_def, realize_cnlNeg_of, ← option2Struct_def, hv2]; simp [kamideNeg]
  · rw [option2Struct_def, realize_cnlNeg_of, ← option2Struct_def, hv2]; simp [kamideNeg]
  · rw [option1Struct_def, realize_cnlDisj_of, realize_cnlNeg_of, realize_cnlNeg_of,
      ← option1Struct_def, hv1]; rfl
  · rw [option2Struct_def, realize_cnlDisj_of, realize_cnlNeg_of, realize_cnlNeg_of,
      ← option2Struct_def, hv2]; rfl

/-- Options 1 and 4 share the classical falsity condition `0 ∈ V(~A) ↔ 1 ∈ V(A)`, whereas
Options 2 and 3 share the classical truth condition `1 ∈ V(~A) ↔ 0 ∈ V(A)`. -/
theorem options_neg_dunn_classification {P : Type*} (A : cnlLang.Term P) (v : P → FDEVal) :
    (((@Term.realize cnlLang FDEVal option1Struct P v (cnlNeg A)).zeroMem ↔
        (@Term.realize cnlLang FDEVal option1Struct P v A).oneMem) ∧
      ((@Term.realize cnlLang FDEVal option4Struct P v (cnlNeg A)).zeroMem ↔
        (@Term.realize cnlLang FDEVal option4Struct P v A).oneMem)) ∧
    (((@Term.realize cnlLang FDEVal option2Struct P v (cnlNeg A)).oneMem ↔
        (@Term.realize cnlLang FDEVal option2Struct P v A).zeroMem) ∧
      ((@Term.realize cnlLang FDEVal option3Struct P v (cnlNeg A)).oneMem ↔
        (@Term.realize cnlLang FDEVal option3Struct P v A).zeroMem)) :=
  ⟨⟨Option1.zeroMem_realize_cnlNeg_iff A v, Option4.zeroMem_realize_cnlNeg_iff A v⟩,
    ⟨Option2.oneMem_realize_cnlNeg_iff A v, Option3.oneMem_realize_cnlNeg_iff A v⟩⟩

private theorem option3_disj_dneg_eq_vb (a : FDEVal) :
    fdeInfoDisj a (kamideNeg (kamideNeg a)) = .vb := by cases a <;> rfl

/-- Divergence in negation status between Options 2 and 3 on `Y := A ∨ ~~A` and `~Y`: under both
options, both `Y` and `~Y` are designated; yet under `O3` (truth preservation) both satisfy
`oneMem` (negation inconsistency), whereas under `O2` (non-falsity preservation) `Y` evaluates to
`vt` and `~Y` evaluates to `vn` (neither `oneMem` nor `zeroMem`, yielding negation incompleteness).
-/
theorem option2_vs_option3_negation_status {P : Type*} (A : cnlLang.Term P) (v : P → FDEVal) :
    let Y := cnlDisj A (cnlNeg (cnlNeg A))
    let val2 := @Term.realize cnlLang FDEVal option2Struct P v
    let val3 := @Term.realize cnlLang FDEVal option3Struct P v
    (val2 Y = .vt ∧ val2 Y ∈ option2Designated ∧ (val2 Y).oneMem ∧
      val2 (cnlNeg Y) = .vn ∧ val2 (cnlNeg Y) ∈ option2Designated ∧
      ¬ (val2 (cnlNeg Y)).oneMem ∧ ¬ (val2 (cnlNeg Y)).zeroMem) ∧
    (val3 Y = .vb ∧ val3 Y ∈ option3Designated ∧ (val3 Y).oneMem ∧ (val3 Y).zeroMem ∧
      val3 (cnlNeg Y) = .vt ∧ val3 (cnlNeg Y) ∈ option3Designated ∧
      (val3 (cnlNeg Y)).oneMem ∧ ¬ (val3 (cnlNeg Y)).zeroMem) := by
  intro Y val2 val3
  have hy2 : val2 Y = .vt := by
    dsimp only [val2, Y]
    rw [option2Struct_def, realize_cnlDisj_of, realize_cnlNeg_of, realize_cnlNeg_of]
    exact kamide_disj_dneg_eq_vt _
  have hny2 : val2 (cnlNeg Y) = .vn := by
    have hstep : val2 (cnlNeg Y) = kamideNeg (val2 Y) := by
      dsimp only [val2]; rw [option2Struct_def, realize_cnlNeg_of, ← option2Struct_def]
    rw [hstep, hy2]; rfl
  have hy3 : val3 Y = .vb := by
    dsimp only [val3, Y]
    rw [option3Struct_def, realize_cnlDisj_of, realize_cnlNeg_of, realize_cnlNeg_of]
    exact option3_disj_dneg_eq_vb _
  have hny3 : val3 (cnlNeg Y) = .vt := by
    have hstep : val3 (cnlNeg Y) = kamideNeg (val3 Y) := by
      dsimp only [val3]; rw [option3Struct_def, realize_cnlNeg_of, ← option3Struct_def]
    rw [hstep, hy3]; rfl
  refine ⟨⟨hy2, ?_, ?_, hny2, ?_, ?_, ?_⟩, ⟨hy3, ?_, ?_, ?_, hny3, ?_, ?_, ?_⟩⟩
  · rw [hy2]; simp
  · rw [hy2]; exact vt_oneMem
  · rw [hny2]; simp
  · rw [hny2]; exact vn_not_oneMem
  · rw [hny2]; exact vn_not_zeroMem
  · rw [hy3]; simp
  · rw [hy3]; exact vb_oneMem
  · rw [hy3]; exact vb_zeroMem
  · rw [hny3]; simp
  · rw [hny3]; exact vt_oneMem
  · rw [hny3]; exact vt_not_zeroMem

/-- Explicit derived unary term defining classical negation $\neg x$ in $\mathrm{CNL}^2_4$:
$\mathord{\sim}\mathord{\sim}\mathord{\sim}(\mathord{\sim}\mathord{\sim}((x \land
\mathord{\sim}\mathord{\sim}\mathord{\sim} x) \land
\mathord{\sim}\mathord{\sim}\mathord{\sim}(x \land \mathord{\sim}\mathord{\sim}\mathord{\sim} x))
\land ((x \land \mathord{\sim}\mathord{\sim}\mathord{\sim} x) \lor
\mathord{\sim}\mathord{\sim}\mathord{\sim}(x \land
\mathord{\sim}\mathord{\sim}\mathord{\sim} x)))$. -/
def cnlClassicalNegTerm : cnlLang.Term Unit :=
  let x : cnlLang.Term Unit := Term.var ()
  let neg3x := cnlNeg (cnlNeg (cnlNeg x))
  let inner := cnlConj x neg3x
  let neg3inner := cnlNeg (cnlNeg (cnlNeg inner))
  let left := cnlNeg (cnlNeg (cnlConj inner neg3inner))
  let right := cnlDisj inner neg3inner
  cnlNeg (cnlNeg (cnlNeg (cnlConj left right)))

/-- Definitional expansion of `cnlClassicalNegTerm`. -/
theorem cnlClassicalNegTerm_def :
    cnlClassicalNegTerm =
      let x : cnlLang.Term Unit := Term.var ()
      let neg3x := cnlNeg (cnlNeg (cnlNeg x))
      let inner := cnlConj x neg3x
      let neg3inner := cnlNeg (cnlNeg (cnlNeg inner))
      let left := cnlNeg (cnlNeg (cnlConj inner neg3inner))
      let right := cnlDisj inner neg3inner
      cnlNeg (cnlNeg (cnlNeg (cnlConj left right))) := rfl

/-- Evaluation of `cnlClassicalNegTerm` on `Val4`: `v1, vi ↦ v0` and `vj, v0 ↦ v1`. -/
@[simp]
theorem realize_cnlClassicalNegTerm (a : Val4) :
    cnlClassicalNegTerm.realize (fun _ ↦ a) =
      match a with
      | .v1 => .v0
      | .vi => .v0
      | .vj => .v1
      | .v0 => .v1 := by
  rw [cnlClassicalNegTerm_def]
  dsimp only
  simp only [realize_cnlNeg, realize_cnlConj, realize_cnlDisj, Term.realize_var]
  cases a <;> rfl

/-- `cnlClassicalNegTerm` flips membership in `cnlDesignated` for every `a : Val4`. -/
theorem cnlClassicalNegTerm_flips_designated (a : Val4) :
    a ∈ cnlDesignated ↔ cnlClassicalNegTerm.realize (fun _ ↦ a) ∉ cnlDesignated := by
  rw [realize_cnlClassicalNegTerm]
  cases a <;> simp

/-- Double cyclic negation `cnlNeg (cnlNeg (Term.var ()))` also flips membership in
`cnlDesignated` for every `a : Val4`. -/
theorem cnlDneg_flips_designated (a : Val4) :
    a ∈ cnlDesignated ↔
      (cnlNeg (cnlNeg (Term.var () : cnlLang.Term Unit))).realize (fun _ ↦ a) ∉ cnlDesignated := by
  simp only [realize_cnlNeg, Term.realize_var, mem_cnlDesignated_dneg_iff]
  exact not_not.symm

/-- Instantiating `cnlClassicalNegTerm` at any formula `A` flips designation under every valuation.
-/
theorem applyUnary_cnlClassicalNegTerm_flips_designated {P : Type*} (A : cnlLang.Term P)
    (v : P → Val4) :
    A.realize v ∈ cnlDesignated ↔
      (cnlClassicalNegTerm.applyUnary A).realize v ∉ cnlDesignated := by
  rw [Term.realize_applyUnary]
  exact cnlClassicalNegTerm_flips_designated (A.realize v)

/-- Double cyclic negation `cnlNeg (cnlNeg A)` flips designation of any formula `A` under every
valuation. -/
theorem cnlNeg_cnlNeg_flips_designated {P : Type*} (A : cnlLang.Term P) (v : P → Val4) :
    A.realize v ∈ cnlDesignated ↔ (cnlNeg (cnlNeg A)).realize v ∉ cnlDesignated := by
  simp only [realize_cnlNeg, mem_cnlDesignated_dneg_iff]
  exact not_not.symm

end Reflections

end Papers.arxiv_2501_00500
