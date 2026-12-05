module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mariami Gamsakhurdia, Matthias Baaz, Anela
   Lolic, "Skolemization and Decidability of the Bernays-Schoenfinkel Class in Goedel Logics",
   arXiv:2512.05772, https://arxiv.org/abs/2512.05772. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_05772.TrakhtenbrotEncode

/-!
# Reduction Axioms and Semantic Interfaces for Non-R.E. Gödel Logics

This module defines the primitive recursive Trakhtenbrot reduction sentences `redCountable` and
`redNonIso` together with their semantic extraction and satisfaction interfaces for `NonRE.lean`.

## Main definitions and results

- `redCountable`, `redNonIso`, `primrec_redCountable`, `primrec_redNonIso`: primitive recursive
  reductions `Cslib.Logic.FO.RawFormula → GSentence stdLang` for countable infinite Gödel sets and
  for Gödel sets with non-isolated `0` having a countable neighborhood.
- `BaseModel`, `eval_transRaw_crisp`, `evalSentence_redCountable_lt_one_extract`,
  `evalSentence_redCountable_lt_one_of`, `evalSentence_redNonIso_lt_one_extract`,
  `evalSentence_redNonIso_lt_one_of`: semantic interfaces for both reduction sentences.
-/

public section

namespace Papers.arxiv_2512_05772

open FirstOrder FirstOrder.Language

/-! ### Reduction sentences and their primitive recursiveness -/

section ReductionSentences

/-- Fixed crisp base axioms: `E` equivalence, linear order `(Dom, Lt, Zero, Succ)` with minimum and
immediate successors, and binary tree `(Tree, Level, Desc, LtT)`. -/
def baseAxiomsRaw : RawGFormula :=
  rawConjList [
    rawAllPred relDom 0 (rawRel2 relEq 0 0),
    rawAllPred relDom 0 (rawAllPred relDom 1 (.imp (rawRel2 relEq 0 1) (rawRel2 relEq 1 0))),
    rawAllPred relDom 0 (rawAllPred relDom 1 (rawAllPred relDom 2
      (.imp (rawRel2 relEq 0 1) (.imp (rawRel2 relEq 1 2) (rawRel2 relEq 0 2))))),
    rawAllPred relDom 0 (.imp (rawRel2 relLt 0 0) .bot),
    rawAllPred relDom 0 (rawAllPred relDom 1 (rawAllPred relDom 2
      (.imp (rawRel2 relLt 0 1) (.imp (rawRel2 relLt 1 2) (rawRel2 relLt 0 2))))),
    rawAllPred relDom 0 (rawAllPred relDom 1
      (.or (rawRel2 relLt 0 1) (.or (rawRel2 relEq 0 1) (rawRel2 relLt 1 0)))),
    rawAllPred relDom 0 (rawAllPred relDom 1 (rawAllPred relDom 2 (rawAllPred relDom 3
      (.imp (rawRel2 relEq 0 1) (.imp (rawRel2 relEq 2 3)
        (.imp (rawRel2 relLt 0 2) (rawRel2 relLt 1 3))))))),
    rawAllPred relDom 0 (.imp (rawRel1 relZero 0)
      (rawAllPred relDom 1 (.imp (rawRel2 relLt 1 0) .bot))),
    rawAllPred relDom 0 (rawAllPred relDom 1 (.imp (rawRel2 relSucc 0 1)
      (.and (rawRel2 relLt 0 1)
        (rawAllPred relDom 2 (.imp (.and (rawRel2 relLt 0 2) (rawRel2 relLt 2 1)) .bot))))),
    rawAllPred relDom 0 (.imp (rawExPred relDom 1 (rawRel2 relLt 0 1))
      (rawExPred relDom 1 (rawRel2 relSucc 0 1))),
    rawExPred relTree 0 (rawExPred relDom 1 (.and (rawRel1 relZero 1) (rawRel2 relLevel 0 1))),
    rawAllPred relTree 0 (rawRel2 relDesc 0 0),
    rawAllPred relTree 0 (rawAllPred relTree 1 (rawAllPred relTree 2
      (.imp (rawRel2 relDesc 0 1) (.imp (rawRel2 relDesc 1 2) (rawRel2 relDesc 0 2))))),
    rawAllPred relTree 0 (.imp (rawRel2 relLtT 0 0) .bot),
    rawAllPred relTree 0 (rawAllPred relTree 1 (rawAllPred relTree 2
      (.imp (rawRel2 relLtT 0 1) (.imp (rawRel2 relLtT 1 2) (rawRel2 relLtT 0 2))))),
    rawAllPred relTree 0 (rawAllPred relDom 1 (rawAllPred relDom 2
      (.imp (rawRel2 relLevel 0 1) (.imp (rawRel2 relSucc 1 2)
        (rawExPred relTree 3 (rawExPred relTree 4
          (rawConjList [
            rawRel2 relLevel 3 2,
            rawRel2 relLevel 4 2,
            rawRel2 relDesc 0 3,
            rawRel2 relDesc 0 4,
            rawAllPred relTree 5 (.imp (rawRel2 relDesc 3 5) (rawRel2 relLtT 5 0)),
            rawAllPred relTree 5 (.imp (rawRel2 relDesc 4 5) (rawRel2 relLtT 0 5))
          ])))))))
  ]

theorem varBound_baseAxiomsRaw : baseAxiomsRaw.varBound = 0 := by
  simp only [baseAxiomsRaw, varBound_rawConjList_cons, varBound_rawConjList_nil,
    varBound_rawAllPred, varBound_rawExPred, varBound_rawRel1, varBound_rawRel2,
    RawGFormula.varBound_bot, RawGFormula.varBound_and, RawGFormula.varBound_or,
    RawGFormula.varBound_imp]
  decide

/-- Regime A order-preservation axiom: `∀ t u ∈ Tree, LtT(t, u) → ((Q₁(u) ⊃ Q₁(t)) ⊃ A)`. -/
def regimeAAxiomRaw : RawGFormula :=
  rawAllPred relTree 0 (rawAllPred relTree 1
    (.imp (rawRel2 relLtT 0 1) (rawStrictLtA (.rel relQ1 [.var 0]) (.rel relQ1 [.var 1]))))

theorem varBound_regimeAAxiomRaw : regimeAAxiomRaw.varBound = 0 := by
  simp only [regimeAAxiomRaw, varBound_rawAllPred, varBound_rawRel2, varBound_rawStrictLtA,
    RawGFormula.varBound_imp, RawGFormula.varBound_rel, List.foldr_cons, List.foldr_nil,
    RawGTerm.varBound_var]
  decide

/-- Regime B axioms forcing `inf_{z ∈ Thr} T(z) = 0`, `Q₂(z, t) < T(z)`, and `Q₂(z, ·)` strictly
`LtT`-increasing. -/
def regimeBAxiomRaw : RawGFormula :=
  rawConjList [
    .imp (rawAllPred relThr 0 (.rel relT [.var 0])) .bot,
    rawAllPred relThr 0 (rawAllPred relTree 1
      (rawStrictLtA (.rel relQ2 [.var 0, .var 1]) (.rel relT [.var 0]))),
    rawAllPred relThr 0 (rawAllPred relTree 1 (rawAllPred relTree 2
      (.imp (rawRel2 relLtT 1 2)
        (rawStrictLtA (.rel relQ2 [.var 0, .var 1]) (.rel relQ2 [.var 0, .var 2])))))
  ]

theorem varBound_regimeBAxiomRaw : regimeBAxiomRaw.varBound = 0 := by
  simp only [regimeBAxiomRaw, varBound_rawConjList_cons, varBound_rawConjList_nil,
    varBound_rawAllPred, varBound_rawRel2, varBound_rawStrictLtA, RawGFormula.varBound_bot,
    RawGFormula.varBound_imp, RawGFormula.varBound_rel, List.foldr_cons, List.foldr_nil,
    RawGTerm.varBound_var]
  decide

/-- Raw reduction sentence for Regime A (countable infinite `V`). -/
def redCountableRaw (φ : Cslib.Logic.FO.RawFormula) : RawGFormula :=
  let prem := rawConjList [
    baseAxiomsRaw,
    rawConjList (φ.atoms.map congAxiom),
    closeEx φ.varBound (transRaw φ.varBound 0 φ),
    regimeAAxiomRaw
  ]
  .imp prem (.rel relA [])

/-- Raw reduction sentence for Regime B (non-isolated `0` with countable neighborhood). -/
def redNonIsoRaw (φ : Cslib.Logic.FO.RawFormula) : RawGFormula :=
  let prem := rawConjList [
    baseAxiomsRaw,
    rawConjList (φ.atoms.map congAxiom),
    closeEx φ.varBound (transRaw φ.varBound 0 φ),
    regimeBAxiomRaw
  ]
  .imp prem (.rel relA [])

theorem varBound_redCountableRaw (φ : Cslib.Logic.FO.RawFormula) :
    (redCountableRaw φ).varBound = 0 := by
  have hc : (rawConjList (φ.atoms.map congAxiom)).varBound ≤ 0 :=
    varBound_rawConjList fun a ha ↦ by
      rcases List.mem_map.mp ha with ⟨rk, _, rfl⟩
      exact le_of_eq (varBound_congAxiom rk)
  have hcl : (closeEx φ.varBound (transRaw φ.varBound 0 φ)).varBound = 0 :=
    varBound_closeEx φ.varBound _ (by simpa using varBound_transRaw φ 0 le_rfl)
  simp only [redCountableRaw, varBound_rawConjList_cons, varBound_rawConjList_nil,
    RawGFormula.varBound_imp, RawGFormula.varBound_rel, varBound_baseAxiomsRaw,
    varBound_regimeAAxiomRaw, hcl, List.foldr_nil]
  omega

theorem varBound_redNonIsoRaw (φ : Cslib.Logic.FO.RawFormula) :
    (redNonIsoRaw φ).varBound = 0 := by
  have hc : (rawConjList (φ.atoms.map congAxiom)).varBound ≤ 0 :=
    varBound_rawConjList fun a ha ↦ by
      rcases List.mem_map.mp ha with ⟨rk, _, rfl⟩
      exact le_of_eq (varBound_congAxiom rk)
  have hcl : (closeEx φ.varBound (transRaw φ.varBound 0 φ)).varBound = 0 :=
    varBound_closeEx φ.varBound _ (by simpa using varBound_transRaw φ 0 le_rfl)
  simp only [redNonIsoRaw, varBound_rawConjList_cons, varBound_rawConjList_nil,
    RawGFormula.varBound_imp, RawGFormula.varBound_rel, varBound_baseAxiomsRaw,
    varBound_regimeBAxiomRaw, hcl, List.foldr_nil]
  omega

/-- Reduction `Cslib.Logic.FO.RawFormula → GSentence stdLang` for countable infinite `V`. -/
def redCountable (φ : Cslib.Logic.FO.RawFormula) : GSentence stdLang :=
  toGFormula (redCountableRaw φ) 0 (le_of_eq (varBound_redCountableRaw φ))

/-- Reduction `Cslib.Logic.FO.RawFormula → GSentence stdLang` for non-isolated `0` with countable
neighborhood. -/
def redNonIso (φ : Cslib.Logic.FO.RawFormula) : GSentence stdLang :=
  toGFormula (redNonIsoRaw φ) 0 (le_of_eq (varBound_redNonIsoRaw φ))

/-- `redCountable` is primitive recursive. -/
theorem primrec_redCountable : Primrec redCountable := by
  open Primrec in
  have hraw : Primrec redCountableRaw :=
    RawGFormula.primrec_imp
      (primrec_rawConjList.comp
        (list_cons.comp (const baseAxiomsRaw)
          (list_cons.comp
            (primrec_rawConjList.comp
              (list_map Cslib.Logic.FO.RawFormula.primrec_atoms (primrec_congAxiom.comp snd).to₂))
            (list_cons.comp primrec_transClosed
              (list_cons.comp (const regimeAAxiomRaw) (const []))))))
      (const (RawGFormula.rel relA []))
  exact primrec_toGSentence hraw varBound_redCountableRaw

/-- `redNonIso` is primitive recursive. -/
theorem primrec_redNonIso : Primrec redNonIso := by
  open Primrec in
  have hraw : Primrec redNonIsoRaw :=
    RawGFormula.primrec_imp
      (primrec_rawConjList.comp
        (list_cons.comp (const baseAxiomsRaw)
          (list_cons.comp
            (primrec_rawConjList.comp
              (list_map Cslib.Logic.FO.RawFormula.primrec_atoms (primrec_congAxiom.comp snd).to₂))
            (list_cons.comp primrec_transClosed
              (list_cons.comp (const regimeBAxiomRaw) (const []))))))
      (const (RawGFormula.rel relA []))
  exact primrec_toGSentence hraw varBound_redNonIsoRaw

end ReductionSentences

/-! ### Semantic extraction and satisfaction interfaces -/

section AxiomSemantics

/-- Interpreted finite-domain membership predicate `Dom(x)`. -/
abbrev DomP {V : GoedelSet} {M : Type*} (I : GInterp stdLang V M) (x : M) : Prop :=
  0 < I.relMap (n := 1) relDom ![x]
/-- Interpreted zero-element predicate `Zero(x)`. -/
abbrev ZeroP {V : GoedelSet} {M : Type*} (I : GInterp stdLang V M) (x : M) : Prop :=
  0 < I.relMap (n := 1) relZero ![x]
/-- Interpreted binary-tree node predicate `Tree(t)`. -/
abbrev TreeP {V : GoedelSet} {M : Type*} (I : GInterp stdLang V M) (t : M) : Prop :=
  0 < I.relMap (n := 1) relTree ![t]
/-- Interpreted threshold index predicate `Thr(z)`. -/
abbrev ThrP {V : GoedelSet} {M : Type*} (I : GInterp stdLang V M) (z : M) : Prop :=
  0 < I.relMap (n := 1) relThr ![z]
/-- Interpreted domain equivalence predicate `Eq(x, y)`. -/
abbrev EqP {V : GoedelSet} {M : Type*} (I : GInterp stdLang V M) (x y : M) : Prop :=
  0 < I.relMap (n := 2) relEq ![x, y]
/-- Interpreted strict domain order predicate `Lt(x, y)`. -/
abbrev LtP {V : GoedelSet} {M : Type*} (I : GInterp stdLang V M) (x y : M) : Prop :=
  0 < I.relMap (n := 2) relLt ![x, y]
/-- Interpreted immediate-successor predicate `Succ(x, y)`. -/
abbrev SuccP {V : GoedelSet} {M : Type*} (I : GInterp stdLang V M) (x y : M) : Prop :=
  0 < I.relMap (n := 2) relSucc ![x, y]
/-- Interpreted tree-level assignment predicate `Level(t, x)`. -/
abbrev LevelP {V : GoedelSet} {M : Type*} (I : GInterp stdLang V M) (t x : M) : Prop :=
  0 < I.relMap (n := 2) relLevel ![t, x]
/-- Interpreted tree-descendant predicate `Desc(t, u)`. -/
abbrev DescP {V : GoedelSet} {M : Type*} (I : GInterp stdLang V M) (t u : M) : Prop :=
  0 < I.relMap (n := 2) relDesc ![t, u]
/-- Interpreted strict inorder tree order predicate `LtT(t, u)`. -/
abbrev LtTP {V : GoedelSet} {M : Type*} (I : GInterp stdLang V M) (t u : M) : Prop :=
  0 < I.relMap (n := 2) relLtT ![t, u]

/-- Classical structural conditions encoded by `baseAxiomsRaw`. -/
structure BaseModel {V : GoedelSet} {M : Type*} (I : GInterp stdLang V M) : Prop where
  eq_refl : ∀ x, DomP I x → EqP I x x
  eq_symm : ∀ x y, DomP I x → DomP I y → EqP I x y → EqP I y x
  eq_trans : ∀ x y z, DomP I x → DomP I y → DomP I z → EqP I x y → EqP I y z → EqP I x z
  lt_irrefl : ∀ x, DomP I x → ¬LtP I x x
  lt_trans : ∀ x y z, DomP I x → DomP I y → DomP I z → LtP I x y → LtP I y z → LtP I x z
  lt_trich : ∀ x y, DomP I x → DomP I y → LtP I x y ∨ EqP I x y ∨ LtP I y x
  lt_cong : ∀ x₁ x₂ y₁ y₂, DomP I x₁ → DomP I x₂ → DomP I y₁ → DomP I y₂ →
    EqP I x₁ x₂ → EqP I y₁ y₂ → LtP I x₁ y₁ → LtP I x₂ y₂
  zero_min : ∀ z x, DomP I z → ZeroP I z → DomP I x → ¬LtP I x z
  succ_imm : ∀ x y, DomP I x → DomP I y → SuccP I x y →
    LtP I x y ∧ ∀ z, DomP I z → ¬(LtP I x z ∧ LtP I z y)
  succ_ex : ∀ x, DomP I x → (∃ y, DomP I y ∧ LtP I x y) → ∃ y, DomP I y ∧ SuccP I x y
  tree_root : ∃ t, TreeP I t ∧ ∃ z, DomP I z ∧ ZeroP I z ∧ LevelP I t z
  desc_refl : ∀ t, TreeP I t → DescP I t t
  desc_trans : ∀ t u v, TreeP I t → TreeP I u → TreeP I v →
    DescP I t u → DescP I u v → DescP I t v
  ltT_irrefl : ∀ t, TreeP I t → ¬LtTP I t t
  ltT_trans : ∀ t u v, TreeP I t → TreeP I u → TreeP I v →
    LtTP I t u → LtTP I u v → LtTP I t v
  tree_split : ∀ t x y, TreeP I t → DomP I x → DomP I y → LevelP I t x → SuccP I x y →
    ∃ l, TreeP I l ∧ ∃ r, TreeP I r ∧
      LevelP I l y ∧ LevelP I r y ∧ DescP I t l ∧ DescP I t r ∧
      (∀ u, TreeP I u → DescP I l u → LtTP I u t) ∧
      (∀ u, TreeP I u → DescP I r u → LtTP I t u)

private theorem snoc_apply_fin {M : Type*} {d : ℕ} (xs : Fin d → M) (u : M) (i : Fin (d + 1)) :
    Fin.snoc (α := fun _ ↦ M) xs u i = if h : i.1 < d then xs ⟨i.1, h⟩ else u := by
  by_cases h : i.1 < d
  · simp only [h, ↓reduceDIte]; exact Fin.snoc_castSucc (α := fun _ ↦ M) u xs ⟨i.1, h⟩
  · simp only [h, ↓reduceDIte]
    have hi : i = Fin.last d := Fin.ext (by simp [Fin.val_last]; omega)
    rw [hi]; exact Fin.snoc_last (α := fun _ ↦ M) u xs

private theorem eval_plain_rel1 {V : GoedelSet} {M : Type*} [Nonempty M]
    (I : GInterp stdLang V M) {d R i : ℕ} (xs : Fin d → M) (hi : i < d) :
    I.eval Empty.elim xs (toGFormula (.rel R [.var i]) d (by simp; omega)) =
      I.relMap (n := 1) R ![xs ⟨i, hi⟩] := by
  simp only [toGFormula_rel, GInterp.eval_rel]
  congr 1; funext j; fin_cases j
  simp [toGTerm_var, GInterp.realizeTerm_var]

private theorem eval_plain_rel2 {V : GoedelSet} {M : Type*} [Nonempty M]
    (I : GInterp stdLang V M) {d R i j : ℕ} (xs : Fin d → M) (hi : i < d) (hj : j < d) :
    I.eval Empty.elim xs (toGFormula (.rel R [.var i, .var j]) d (by simp; omega)) =
      I.relMap (n := 2) R ![xs ⟨i, hi⟩, xs ⟨j, hj⟩] := by
  simp only [toGFormula_rel, GInterp.eval_rel]
  congr 1; funext k; fin_cases k <;> simp [toGTerm_var, GInterp.realizeTerm_var]

private theorem crisp_and {a b : ℝ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    min a b = 0 ∨ min a b = 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

private theorem crisp_or {a b : ℝ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    max a b = 0 ∨ max a b = 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

private theorem crisp_imp {a b : ℝ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    goedelImp a b = 0 ∨ goedelImp a b = 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    simp [goedelImp_of_le le_rfl, goedelImp_of_le (by norm_num : (0 : ℝ) ≤ 1),
      goedelImp_of_gt (by norm_num : (0 : ℝ) < 1)]

private theorem crisp_imp_eq_one_iff {a b : ℝ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    goedelImp a b = 1 ↔ (a = 1 → b = 1) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    simp [goedelImp_of_le le_rfl, goedelImp_of_le (by norm_num : (0 : ℝ) ≤ 1),
      goedelImp_of_gt (by norm_num : (0 : ℝ) < 1)]

private theorem crisp_and_eq_one_iff {a b : ℝ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    min a b = 1 ↔ a = 1 ∧ b = 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

private theorem crisp_or_eq_one_iff {a b : ℝ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    max a b = 1 ↔ a = 1 ∨ b = 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

private theorem ite_one_zero_crisp (P : Prop) [Decidable P] :
    (if P then (1 : ℝ) else 0) = 0 ∨ (if P then (1 : ℝ) else 0) = 1 := by
  split_ifs <;> simp

private theorem ite_one_zero_eq_one_iff (P : Prop) [Decidable P] :
    (if P then (1 : ℝ) else 0) = 1 ↔ P := by
  split_ifs with h <;> simp [h]

/-- `transRaw B d ψ` is crisp (evaluates to `0` or `1`) on every assignment. -/
theorem eval_transRaw_crisp {V : GoedelSet} {M : Type*} [Nonempty M]
    (I : GInterp stdLang V M) (B : ℕ) :
    ∀ (ψ : Cslib.Logic.FO.RawFormula) (d : ℕ) (hψ : ψ.varBound ≤ B) (ys : Fin (B + d) → M),
      I.eval Empty.elim ys (toGFormula (transRaw B d ψ) (B + d) (varBound_transRaw ψ d hψ)) = 0 ∨
      I.eval Empty.elim ys (toGFormula (transRaw B d ψ) (B + d) (varBound_transRaw ψ d hψ)) = 1
  | .falsum, _, _, _ => Or.inl (by simp [transRaw_falsum, GInterp.eval_bot])
  | .equal x y, d, hψ, ys => by
    simp only [Cslib.Logic.FO.RawFormula.varBound] at hψ
    simp only [transRaw_equal]
    rw [eval_rawRel2 I ys (by omega) (by omega)]
    exact ite_one_zero_crisp _
  | .rel r args, d, _, ys => by
    simp only [transRaw_rel]
    rw [eval_rawDneg]
    exact ite_one_zero_crisp _
  | .imp a b, d, hψ, ys => by
    simp only [Cslib.Logic.FO.RawFormula.varBound, max_le_iff] at hψ
    simp only [transRaw_imp, toGFormula_imp, GInterp.eval_imp]
    exact crisp_imp (eval_transRaw_crisp I B a d hψ.1 ys) (eval_transRaw_crisp I B b d hψ.2 ys)
  | .all x a, d, hψ, ys => by
    simp only [Cslib.Logic.FO.RawFormula.varBound, max_le_iff] at hψ
    simp only [transRaw_all]
    have hsub_vb : (substVar x (B + d) (transRaw B (d + 1) a)).varBound ≤ B + d + 1 :=
      varBound_substVar (by omega) (varBound_transRaw a (d + 1) hψ.2)
    refine eval_rawAllPred_crisp I ys _ hsub_vb fun u ↦ ?_
    rw [eval_substVar I (by omega : x < B + d + 1) (by omega : B + d < B + d + 1)
      (Fin.snoc ys u) (transRaw B (d + 1) a) (varBound_transRaw a (d + 1) hψ.2) hsub_vb]
    exact eval_transRaw_crisp I B a (d + 1) hψ.2 _

-- Compact reusable evaluators for common base-axiom shapes
private theorem eval_all_rel2_refl {V : GoedelSet} {M : Type*} [Nonempty M]
    (I : GInterp stdLang V M) (P R : ℕ) :
    (I.eval Empty.elim Fin.elim0
        (toGFormula (rawAllPred P 0 (rawRel2 R 0 0)) 0 (by simp)) = 0 ∨
      I.eval Empty.elim Fin.elim0
        (toGFormula (rawAllPred P 0 (rawRel2 R 0 0)) 0 (by simp)) = 1) ∧
    (I.eval Empty.elim Fin.elim0
        (toGFormula (rawAllPred P 0 (rawRel2 R 0 0)) 0 (by simp)) = 1 ↔
      ∀ x, 0 < I.relMap (n := 1) P ![x] → 0 < I.relMap (n := 2) R ![x, x]) := by
  refine ⟨eval_rawAllPred_crisp I _ _ (by simp) fun _ ↦ by
      rw [eval_rawRel2 I _ (by omega) (by omega)]; exact ite_one_zero_crisp _, ?_⟩
  rw [eval_rawAllPred_eq_one_iff I _ _ (by simp)]
  refine forall₂_congr fun x _ ↦ ?_
  rw [eval_rawRel2 I _ (by omega) (by omega), ite_one_zero_eq_one_iff]
  simp only [snoc_apply_fin, Nat.not_lt_zero, ↓reduceDIte]

private theorem eval_all_rel2_irrefl {V : GoedelSet} {M : Type*} [Nonempty M]
    (I : GInterp stdLang V M) (P R : ℕ) :
    (I.eval Empty.elim Fin.elim0
        (toGFormula (rawAllPred P 0 (.imp (rawRel2 R 0 0) .bot)) 0 (by simp)) = 0 ∨
      I.eval Empty.elim Fin.elim0
        (toGFormula (rawAllPred P 0 (.imp (rawRel2 R 0 0) .bot)) 0 (by simp)) = 1) ∧
    (I.eval Empty.elim Fin.elim0
        (toGFormula (rawAllPred P 0 (.imp (rawRel2 R 0 0) .bot)) 0 (by simp)) = 1 ↔
      ∀ x, 0 < I.relMap (n := 1) P ![x] → ¬0 < I.relMap (n := 2) R ![x, x]) := by
  refine ⟨eval_rawAllPred_crisp I _ _ (by simp) fun _ ↦ by
      simp only [toGFormula_imp, toGFormula_bot, GInterp.eval_imp, GInterp.eval_bot]
      rw [eval_rawRel2 I _ (by omega) (by omega)]
      exact crisp_imp (ite_one_zero_crisp _) (Or.inl rfl), ?_⟩
  rw [eval_rawAllPred_eq_one_iff I _ _ (by simp)]
  refine forall₂_congr fun x _ ↦ ?_
  simp only [toGFormula_imp, toGFormula_bot, GInterp.eval_imp, GInterp.eval_bot]
  rw [eval_rawRel2 I _ (by omega) (by omega),
    crisp_imp_eq_one_iff (ite_one_zero_crisp _) (Or.inl rfl), ite_one_zero_eq_one_iff]
  simp only [snoc_apply_fin, Nat.not_lt_zero, ↓reduceDIte, zero_ne_one, imp_false]

private theorem eval_all3_rel2_trans {V : GoedelSet} {M : Type*} [Nonempty M]
    (I : GInterp stdLang V M) (P R : ℕ) :
    let φ := rawAllPred P 0 (rawAllPred P 1 (rawAllPred P 2
      (.imp (rawRel2 R 0 1) (.imp (rawRel2 R 1 2) (rawRel2 R 0 2)))))
    (I.eval Empty.elim Fin.elim0 (toGFormula φ 0 (by simp [φ])) = 0 ∨
      I.eval Empty.elim Fin.elim0 (toGFormula φ 0 (by simp [φ])) = 1) ∧
    (I.eval Empty.elim Fin.elim0 (toGFormula φ 0 (by simp [φ])) = 1 ↔
      ∀ x y z, 0 < I.relMap (n := 1) P ![x] → 0 < I.relMap (n := 1) P ![y] →
        0 < I.relMap (n := 1) P ![z] →
        0 < I.relMap (n := 2) R ![x, y] → 0 < I.relMap (n := 2) R ![y, z] →
        0 < I.relMap (n := 2) R ![x, z]) := by
  intro φ
  refine ⟨eval_rawAllPred_crisp I _ _ (by simp) fun _ ↦
      eval_rawAllPred_crisp I _ _ (by simp) fun _ ↦
      eval_rawAllPred_crisp I _ _ (by simp) fun _ ↦ by
        simp only [toGFormula_imp, GInterp.eval_imp]
        rw [eval_rawRel2 I _ (by omega) (by omega), eval_rawRel2 I _ (by omega) (by omega),
          eval_rawRel2 I _ (by omega) (by omega)]
        exact crisp_imp (ite_one_zero_crisp _)
          (crisp_imp (ite_one_zero_crisp _) (ite_one_zero_crisp _)), ?_⟩
  simp only [φ]
  rw [eval_rawAllPred_eq_one_iff I _ _ (by simp)]
  constructor
  · intro h x y z hx hy hz
    have h1 := (eval_rawAllPred_eq_one_iff I _ _ (by simp)).mp
      ((eval_rawAllPred_eq_one_iff I _ _ (by simp)).mp (h x hx) y hy) z hz
    simp only [toGFormula_imp, GInterp.eval_imp] at h1
    rw [eval_rawRel2 I _ (by omega) (by omega), eval_rawRel2 I _ (by omega) (by omega),
      eval_rawRel2 I _ (by omega) (by omega),
      crisp_imp_eq_one_iff (ite_one_zero_crisp _) (crisp_imp (ite_one_zero_crisp _)
        (ite_one_zero_crisp _)),
      crisp_imp_eq_one_iff (ite_one_zero_crisp _) (ite_one_zero_crisp _),
      ite_one_zero_eq_one_iff, ite_one_zero_eq_one_iff, ite_one_zero_eq_one_iff] at h1
    simpa [snoc_apply_fin] using h1
  · intro h x hx
    rw [eval_rawAllPred_eq_one_iff I _ _ (by simp)]; intro y hy
    rw [eval_rawAllPred_eq_one_iff I _ _ (by simp)]; intro z hz
    simp only [toGFormula_imp, GInterp.eval_imp]
    rw [eval_rawRel2 I _ (by omega) (by omega), eval_rawRel2 I _ (by omega) (by omega),
      eval_rawRel2 I _ (by omega) (by omega),
      crisp_imp_eq_one_iff (ite_one_zero_crisp _) (crisp_imp (ite_one_zero_crisp _)
        (ite_one_zero_crisp _)),
      crisp_imp_eq_one_iff (ite_one_zero_crisp _) (ite_one_zero_crisp _),
      ite_one_zero_eq_one_iff, ite_one_zero_eq_one_iff, ite_one_zero_eq_one_iff]
    simpa [snoc_apply_fin] using h x y z hx hy hz

private theorem eval_baseAxiomsRaw_crisp_and_iff {V : GoedelSet} {M : Type*} [Nonempty M]
    (I : GInterp stdLang V M) :
    (I.eval Empty.elim Fin.elim0
        (toGFormula baseAxiomsRaw 0 (le_of_eq varBound_baseAxiomsRaw)) = 0 ∨
      I.eval Empty.elim Fin.elim0
        (toGFormula baseAxiomsRaw 0 (le_of_eq varBound_baseAxiomsRaw)) = 1) ∧
    (I.eval Empty.elim Fin.elim0
        (toGFormula baseAxiomsRaw 0 (le_of_eq varBound_baseAxiomsRaw)) = 1 ↔ BaseModel I) := by
  classical
  have h1 := eval_all_rel2_refl I relDom relEq
  have h2_c : I.eval Empty.elim Fin.elim0
      (toGFormula (rawAllPred relDom 0 (rawAllPred relDom 1
        (.imp (rawRel2 relEq 0 1) (rawRel2 relEq 1 0)))) 0 (by simp)) = 0 ∨
      I.eval Empty.elim Fin.elim0
      (toGFormula (rawAllPred relDom 0 (rawAllPred relDom 1
        (.imp (rawRel2 relEq 0 1) (rawRel2 relEq 1 0)))) 0 (by simp)) = 1 :=
    eval_rawAllPred_crisp I _ _ (by simp) fun _ ↦ eval_rawAllPred_crisp I _ _ (by simp) fun _ ↦ by
      simp only [toGFormula_imp, GInterp.eval_imp]
      rw [eval_rawRel2 I _ (by omega) (by omega), eval_rawRel2 I _ (by omega) (by omega)]
      exact crisp_imp (ite_one_zero_crisp _) (ite_one_zero_crisp _)
  have h2_iff : I.eval Empty.elim Fin.elim0
      (toGFormula (rawAllPred relDom 0 (rawAllPred relDom 1
        (.imp (rawRel2 relEq 0 1) (rawRel2 relEq 1 0)))) 0 (by simp)) = 1 ↔
      ∀ x y, DomP I x → DomP I y → EqP I x y → EqP I y x := by
    rw [eval_rawAllPred_eq_one_iff I _ _ (by simp)]
    constructor
    · intro h x y hx hy
      have hxy := (eval_rawAllPred_eq_one_iff I _ _ (by simp)).mp (h x hx) y hy
      simp only [toGFormula_imp, GInterp.eval_imp] at hxy
      rw [eval_rawRel2 I _ (by omega) (by omega), eval_rawRel2 I _ (by omega) (by omega),
        crisp_imp_eq_one_iff (ite_one_zero_crisp _) (ite_one_zero_crisp _),
        ite_one_zero_eq_one_iff, ite_one_zero_eq_one_iff] at hxy
      simpa [snoc_apply_fin] using hxy
    · intro h x hx
      rw [eval_rawAllPred_eq_one_iff I _ _ (by simp)]; intro y hy
      simp only [toGFormula_imp, GInterp.eval_imp]
      rw [eval_rawRel2 I _ (by omega) (by omega), eval_rawRel2 I _ (by omega) (by omega),
        crisp_imp_eq_one_iff (ite_one_zero_crisp _) (ite_one_zero_crisp _),
        ite_one_zero_eq_one_iff, ite_one_zero_eq_one_iff]
      simpa [snoc_apply_fin] using h x y hx hy
  have h3 := eval_all3_rel2_trans I relDom relEq
  have h4 := eval_all_rel2_irrefl I relDom relLt
  have h5 := eval_all3_rel2_trans I relDom relLt
  have h6_c : I.eval Empty.elim Fin.elim0
      (toGFormula (rawAllPred relDom 0 (rawAllPred relDom 1
        (.or (rawRel2 relLt 0 1) (.or (rawRel2 relEq 0 1) (rawRel2 relLt 1 0))))) 0 (by simp)) =
      0 ∨
      I.eval Empty.elim Fin.elim0
      (toGFormula (rawAllPred relDom 0 (rawAllPred relDom 1
        (.or (rawRel2 relLt 0 1) (.or (rawRel2 relEq 0 1) (rawRel2 relLt 1 0))))) 0 (by simp)) =
      1 :=
    eval_rawAllPred_crisp I _ _ (by simp) fun _ ↦ eval_rawAllPred_crisp I _ _ (by simp) fun _ ↦ by
      simp only [toGFormula_or, GInterp.eval_or]
      rw [eval_rawRel2 I _ (by omega) (by omega), eval_rawRel2 I _ (by omega) (by omega),
        eval_rawRel2 I _ (by omega) (by omega)]
      exact crisp_or (ite_one_zero_crisp _) (crisp_or (ite_one_zero_crisp _) (ite_one_zero_crisp _))
  have h6_iff : I.eval Empty.elim Fin.elim0
      (toGFormula (rawAllPred relDom 0 (rawAllPred relDom 1
        (.or (rawRel2 relLt 0 1) (.or (rawRel2 relEq 0 1) (rawRel2 relLt 1 0))))) 0 (by simp)) = 1 ↔
      ∀ x y, DomP I x → DomP I y → LtP I x y ∨ EqP I x y ∨ LtP I y x := by
    rw [eval_rawAllPred_eq_one_iff I _ _ (by simp)]
    constructor
    · intro h x y hx hy
      have hxy := (eval_rawAllPred_eq_one_iff I _ _ (by simp)).mp (h x hx) y hy
      simp only [toGFormula_or, GInterp.eval_or] at hxy
      rw [eval_rawRel2 I _ (by omega) (by omega), eval_rawRel2 I _ (by omega) (by omega),
        eval_rawRel2 I _ (by omega) (by omega),
        crisp_or_eq_one_iff (ite_one_zero_crisp _) (crisp_or (ite_one_zero_crisp _)
          (ite_one_zero_crisp _)),
        crisp_or_eq_one_iff (ite_one_zero_crisp _) (ite_one_zero_crisp _),
        ite_one_zero_eq_one_iff, ite_one_zero_eq_one_iff, ite_one_zero_eq_one_iff] at hxy
      simpa [snoc_apply_fin] using hxy
    · intro h x hx
      rw [eval_rawAllPred_eq_one_iff I _ _ (by simp)]; intro y hy
      simp only [toGFormula_or, GInterp.eval_or]
      rw [eval_rawRel2 I _ (by omega) (by omega), eval_rawRel2 I _ (by omega) (by omega),
        eval_rawRel2 I _ (by omega) (by omega),
        crisp_or_eq_one_iff (ite_one_zero_crisp _) (crisp_or (ite_one_zero_crisp _)
          (ite_one_zero_crisp _)),
        crisp_or_eq_one_iff (ite_one_zero_crisp _) (ite_one_zero_crisp _),
        ite_one_zero_eq_one_iff, ite_one_zero_eq_one_iff, ite_one_zero_eq_one_iff]
      simpa [snoc_apply_fin] using h x y hx hy
  have h7_c : I.eval Empty.elim Fin.elim0
      (toGFormula (rawAllPred relDom 0 (rawAllPred relDom 1 (rawAllPred relDom 2
        (rawAllPred relDom 3 (.imp (rawRel2 relEq 0 1) (.imp (rawRel2 relEq 2 3)
          (.imp (rawRel2 relLt 0 2) (rawRel2 relLt 1 3)))))))) 0 (by simp)) = 0 ∨
      I.eval Empty.elim Fin.elim0
      (toGFormula (rawAllPred relDom 0 (rawAllPred relDom 1 (rawAllPred relDom 2
        (rawAllPred relDom 3 (.imp (rawRel2 relEq 0 1) (.imp (rawRel2 relEq 2 3)
          (.imp (rawRel2 relLt 0 2) (rawRel2 relLt 1 3)))))))) 0 (by simp)) = 1 :=
    eval_rawAllPred_crisp I _ _ (by simp) fun _ ↦ eval_rawAllPred_crisp I _ _ (by simp) fun _ ↦
      eval_rawAllPred_crisp I _ _ (by simp) fun _ ↦
      eval_rawAllPred_crisp I _ _ (by simp) fun _ ↦ by
        simp only [toGFormula_imp, GInterp.eval_imp]
        rw [eval_rawRel2 I _ (by omega) (by omega), eval_rawRel2 I _ (by omega) (by omega),
          eval_rawRel2 I _ (by omega) (by omega), eval_rawRel2 I _ (by omega) (by omega)]
        exact crisp_imp (ite_one_zero_crisp _) (crisp_imp (ite_one_zero_crisp _)
          (crisp_imp (ite_one_zero_crisp _) (ite_one_zero_crisp _)))
  have h7_iff : I.eval Empty.elim Fin.elim0
      (toGFormula (rawAllPred relDom 0 (rawAllPred relDom 1 (rawAllPred relDom 2
        (rawAllPred relDom 3 (.imp (rawRel2 relEq 0 1) (.imp (rawRel2 relEq 2 3)
          (.imp (rawRel2 relLt 0 2) (rawRel2 relLt 1 3)))))))) 0 (by simp)) = 1 ↔
      ∀ x₁ x₂ y₁ y₂, DomP I x₁ → DomP I x₂ → DomP I y₁ → DomP I y₂ →
        EqP I x₁ x₂ → EqP I y₁ y₂ → LtP I x₁ y₁ → LtP I x₂ y₂ := by
    rw [eval_rawAllPred_eq_one_iff I _ _ (by simp)]
    constructor
    · intro h x₁ x₂ y₁ y₂ hx₁ hx₂ hy₁ hy₂
      have hall := (eval_rawAllPred_eq_one_iff I _ _ (by simp)).mp
        ((eval_rawAllPred_eq_one_iff I _ _ (by simp)).mp
          ((eval_rawAllPred_eq_one_iff I _ _ (by simp)).mp (h x₁ hx₁) x₂ hx₂) y₁ hy₁) y₂ hy₂
      simp only [toGFormula_imp, GInterp.eval_imp] at hall
      rw [eval_rawRel2 I _ (by omega) (by omega), eval_rawRel2 I _ (by omega) (by omega),
        eval_rawRel2 I _ (by omega) (by omega), eval_rawRel2 I _ (by omega) (by omega),
        crisp_imp_eq_one_iff (ite_one_zero_crisp _) (crisp_imp (ite_one_zero_crisp _)
          (crisp_imp (ite_one_zero_crisp _) (ite_one_zero_crisp _))),
        crisp_imp_eq_one_iff (ite_one_zero_crisp _)
          (crisp_imp (ite_one_zero_crisp _) (ite_one_zero_crisp _)),
        crisp_imp_eq_one_iff (ite_one_zero_crisp _) (ite_one_zero_crisp _),
        ite_one_zero_eq_one_iff, ite_one_zero_eq_one_iff, ite_one_zero_eq_one_iff,
        ite_one_zero_eq_one_iff] at hall
      simpa [snoc_apply_fin] using hall
    · intro h x₁ hx₁
      rw [eval_rawAllPred_eq_one_iff I _ _ (by simp)]; intro x₂ hx₂
      rw [eval_rawAllPred_eq_one_iff I _ _ (by simp)]; intro y₁ hy₁
      rw [eval_rawAllPred_eq_one_iff I _ _ (by simp)]; intro y₂ hy₂
      simp only [toGFormula_imp, GInterp.eval_imp]
      rw [eval_rawRel2 I _ (by omega) (by omega), eval_rawRel2 I _ (by omega) (by omega),
        eval_rawRel2 I _ (by omega) (by omega), eval_rawRel2 I _ (by omega) (by omega),
        crisp_imp_eq_one_iff (ite_one_zero_crisp _) (crisp_imp (ite_one_zero_crisp _)
          (crisp_imp (ite_one_zero_crisp _) (ite_one_zero_crisp _))),
        crisp_imp_eq_one_iff (ite_one_zero_crisp _)
          (crisp_imp (ite_one_zero_crisp _) (ite_one_zero_crisp _)),
        crisp_imp_eq_one_iff (ite_one_zero_crisp _) (ite_one_zero_crisp _),
        ite_one_zero_eq_one_iff, ite_one_zero_eq_one_iff, ite_one_zero_eq_one_iff,
        ite_one_zero_eq_one_iff]
      simpa [snoc_apply_fin] using h x₁ x₂ y₁ y₂ hx₁ hx₂ hy₁ hy₂
  have h8_inner_c : ∀ xs : Fin 1 → M,
      I.eval Empty.elim xs
        (toGFormula (rawAllPred relDom 1 (.imp (rawRel2 relLt 1 0) .bot)) 1 (by simp)) = 0 ∨
      I.eval Empty.elim xs
        (toGFormula (rawAllPred relDom 1 (.imp (rawRel2 relLt 1 0) .bot)) 1 (by simp)) = 1 :=
    fun xs ↦ eval_rawAllPred_crisp I xs _ (by simp) fun _ ↦ by
      simp only [toGFormula_imp, toGFormula_bot, GInterp.eval_imp, GInterp.eval_bot]
      rw [eval_rawRel2 I _ (by omega) (by omega)]
      exact crisp_imp (ite_one_zero_crisp _) (Or.inl rfl)
  have h8_c : I.eval Empty.elim Fin.elim0
      (toGFormula (rawAllPred relDom 0 (.imp (rawRel1 relZero 0)
        (rawAllPred relDom 1 (.imp (rawRel2 relLt 1 0) .bot)))) 0 (by simp)) = 0 ∨
      I.eval Empty.elim Fin.elim0
      (toGFormula (rawAllPred relDom 0 (.imp (rawRel1 relZero 0)
        (rawAllPred relDom 1 (.imp (rawRel2 relLt 1 0) .bot)))) 0 (by simp)) = 1 :=
    eval_rawAllPred_crisp I _ _ (by simp) fun _ ↦ by
      simp only [toGFormula_imp, GInterp.eval_imp]
      rw [eval_rawRel1 I _ (by omega)]
      exact crisp_imp (ite_one_zero_crisp _) (h8_inner_c _)
  have h8_iff : I.eval Empty.elim Fin.elim0
      (toGFormula (rawAllPred relDom 0 (.imp (rawRel1 relZero 0)
        (rawAllPred relDom 1 (.imp (rawRel2 relLt 1 0) .bot)))) 0 (by simp)) = 1 ↔
      ∀ z x, DomP I z → ZeroP I z → DomP I x → ¬LtP I x z := by
    rw [eval_rawAllPred_eq_one_iff I _ _ (by simp)]
    constructor
    · intro h z x hz hzz hx
      have h1' := h z hz
      simp only [toGFormula_imp, GInterp.eval_imp] at h1'
      rw [eval_rawRel1 I _ (by omega), crisp_imp_eq_one_iff (ite_one_zero_crisp _) (h8_inner_c _),
        ite_one_zero_eq_one_iff, eval_rawAllPred_eq_one_iff I _ _ (by simp)] at h1'
      have h2' := h1' (by simpa [snoc_apply_fin] using hzz) x hx
      simp only [toGFormula_imp, toGFormula_bot, GInterp.eval_imp, GInterp.eval_bot] at h2'
      rw [eval_rawRel2 I _ (by omega) (by omega),
        crisp_imp_eq_one_iff (ite_one_zero_crisp _) (Or.inl rfl), ite_one_zero_eq_one_iff] at h2'
      simpa [snoc_apply_fin] using h2'
    · intro h z hz
      simp only [toGFormula_imp, GInterp.eval_imp]
      rw [eval_rawRel1 I _ (by omega), crisp_imp_eq_one_iff (ite_one_zero_crisp _) (h8_inner_c _),
        ite_one_zero_eq_one_iff, eval_rawAllPred_eq_one_iff I _ _ (by simp)]
      intro hzz x hx
      simp only [toGFormula_imp, toGFormula_bot, GInterp.eval_imp, GInterp.eval_bot]
      rw [eval_rawRel2 I _ (by omega) (by omega),
        crisp_imp_eq_one_iff (ite_one_zero_crisp _) (Or.inl rfl), ite_one_zero_eq_one_iff]
      have hzz' : ZeroP I z := by simpa [snoc_apply_fin] using hzz
      simpa [snoc_apply_fin] using h z x hz hzz' hx
  have h9_inner_c : ∀ xs : Fin 2 → M,
      I.eval Empty.elim xs (toGFormula (rawAllPred relDom 2
        (.imp (.and (rawRel2 relLt 0 2) (rawRel2 relLt 2 1)) .bot)) 2 (by simp)) = 0 ∨
      I.eval Empty.elim xs (toGFormula (rawAllPred relDom 2
        (.imp (.and (rawRel2 relLt 0 2) (rawRel2 relLt 2 1)) .bot)) 2 (by simp)) = 1 :=
    fun xs ↦ eval_rawAllPred_crisp I xs _ (by simp) fun _ ↦ by
      simp only [toGFormula_imp, toGFormula_and, toGFormula_bot, GInterp.eval_imp,
        GInterp.eval_and, GInterp.eval_bot]
      rw [eval_rawRel2 I _ (by omega) (by omega), eval_rawRel2 I _ (by omega) (by omega)]
      exact crisp_imp (crisp_and (ite_one_zero_crisp _) (ite_one_zero_crisp _)) (Or.inl rfl)
  have h9_c : I.eval Empty.elim Fin.elim0
      (toGFormula (rawAllPred relDom 0 (rawAllPred relDom 1 (.imp (rawRel2 relSucc 0 1)
        (.and (rawRel2 relLt 0 1)
          (rawAllPred relDom 2 (.imp (.and (rawRel2 relLt 0 2) (rawRel2 relLt 2 1)) .bot))))))
        0 (by simp)) = 0 ∨
      I.eval Empty.elim Fin.elim0
      (toGFormula (rawAllPred relDom 0 (rawAllPred relDom 1 (.imp (rawRel2 relSucc 0 1)
        (.and (rawRel2 relLt 0 1)
          (rawAllPred relDom 2 (.imp (.and (rawRel2 relLt 0 2) (rawRel2 relLt 2 1)) .bot))))))
        0 (by simp)) = 1 :=
    eval_rawAllPred_crisp I _ _ (by simp) fun _ ↦ eval_rawAllPred_crisp I _ _ (by simp) fun _ ↦ by
      simp only [toGFormula_imp, toGFormula_and, GInterp.eval_imp, GInterp.eval_and]
      rw [eval_rawRel2 I _ (by omega) (by omega), eval_rawRel2 I _ (by omega) (by omega)]
      exact crisp_imp (ite_one_zero_crisp _) (crisp_and (ite_one_zero_crisp _) (h9_inner_c _))
  have h9_iff : I.eval Empty.elim Fin.elim0
      (toGFormula (rawAllPred relDom 0 (rawAllPred relDom 1 (.imp (rawRel2 relSucc 0 1)
        (.and (rawRel2 relLt 0 1)
          (rawAllPred relDom 2 (.imp (.and (rawRel2 relLt 0 2) (rawRel2 relLt 2 1)) .bot))))))
        0 (by simp)) = 1 ↔
      ∀ x y, DomP I x → DomP I y → SuccP I x y →
        LtP I x y ∧ ∀ z, DomP I z → ¬(LtP I x z ∧ LtP I z y) := by
    rw [eval_rawAllPred_eq_one_iff I _ _ (by simp)]
    constructor
    · intro h x y hx hy hxy
      have h1' := (eval_rawAllPred_eq_one_iff I _ _ (by simp)).mp (h x hx) y hy
      simp only [toGFormula_imp, toGFormula_and, GInterp.eval_imp, GInterp.eval_and] at h1'
      rw [eval_rawRel2 I _ (by omega) (by omega), eval_rawRel2 I _ (by omega) (by omega),
        crisp_imp_eq_one_iff (ite_one_zero_crisp _) (crisp_and (ite_one_zero_crisp _)
          (h9_inner_c _)),
        crisp_and_eq_one_iff (ite_one_zero_crisp _) (h9_inner_c _),
        ite_one_zero_eq_one_iff, ite_one_zero_eq_one_iff,
        eval_rawAllPred_eq_one_iff I _ _ (by simp)] at h1'
      obtain ⟨hlt, hno⟩ := h1' (by simpa [snoc_apply_fin] using hxy)
      refine ⟨by simpa [snoc_apply_fin] using hlt, fun z hz ↦ ?_⟩
      have hnz := hno z hz
      simp only [toGFormula_imp, toGFormula_and, toGFormula_bot, GInterp.eval_imp, GInterp.eval_and,
        GInterp.eval_bot] at hnz
      rw [eval_rawRel2 I _ (by omega) (by omega), eval_rawRel2 I _ (by omega) (by omega),
        crisp_imp_eq_one_iff (crisp_and (ite_one_zero_crisp _) (ite_one_zero_crisp _)) (Or.inl rfl),
        crisp_and_eq_one_iff (ite_one_zero_crisp _) (ite_one_zero_crisp _),
        ite_one_zero_eq_one_iff, ite_one_zero_eq_one_iff] at hnz
      simpa [snoc_apply_fin] using hnz
    · intro h x hx
      rw [eval_rawAllPred_eq_one_iff I _ _ (by simp)]; intro y hy
      simp only [toGFormula_imp, toGFormula_and, GInterp.eval_imp, GInterp.eval_and]
      rw [eval_rawRel2 I _ (by omega) (by omega), eval_rawRel2 I _ (by omega) (by omega),
        crisp_imp_eq_one_iff (ite_one_zero_crisp _) (crisp_and (ite_one_zero_crisp _)
          (h9_inner_c _)),
        crisp_and_eq_one_iff (ite_one_zero_crisp _) (h9_inner_c _),
        ite_one_zero_eq_one_iff, ite_one_zero_eq_one_iff,
        eval_rawAllPred_eq_one_iff I _ _ (by simp)]
      intro hxy
      have hxy' : SuccP I x y := by simpa [snoc_apply_fin] using hxy
      obtain ⟨hlt, hno⟩ := h x y hx hy hxy'
      refine ⟨by simpa [snoc_apply_fin] using hlt, fun z hz ↦ ?_⟩
      simp only [toGFormula_imp, toGFormula_and, toGFormula_bot, GInterp.eval_imp, GInterp.eval_and,
        GInterp.eval_bot]
      rw [eval_rawRel2 I _ (by omega) (by omega), eval_rawRel2 I _ (by omega) (by omega),
        crisp_imp_eq_one_iff (crisp_and (ite_one_zero_crisp _) (ite_one_zero_crisp _)) (Or.inl rfl),
        crisp_and_eq_one_iff (ite_one_zero_crisp _) (ite_one_zero_crisp _),
        ite_one_zero_eq_one_iff, ite_one_zero_eq_one_iff]
      simpa [snoc_apply_fin] using hno z hz
  have h10_c : I.eval Empty.elim Fin.elim0
      (toGFormula (rawAllPred relDom 0 (.imp (rawExPred relDom 1 (rawRel2 relLt 0 1))
        (rawExPred relDom 1 (rawRel2 relSucc 0 1)))) 0 (by simp)) = 0 ∨
      I.eval Empty.elim Fin.elim0
      (toGFormula (rawAllPred relDom 0 (.imp (rawExPred relDom 1 (rawRel2 relLt 0 1))
        (rawExPred relDom 1 (rawRel2 relSucc 0 1)))) 0 (by simp)) = 1 :=
    eval_rawAllPred_crisp I _ _ (by simp) fun _ ↦ by
      simp only [toGFormula_imp, GInterp.eval_imp]
      rw [eval_rawExPred I _ _ (by simp) (fun _ ↦ by
          rw [eval_rawRel2 I _ (by omega) (by omega)]; exact ite_one_zero_crisp _),
        eval_rawExPred I _ _ (by simp) (fun _ ↦ by
          rw [eval_rawRel2 I _ (by omega) (by omega)]; exact ite_one_zero_crisp _)]
      exact crisp_imp (ite_one_zero_crisp _) (ite_one_zero_crisp _)
  have h10_iff : I.eval Empty.elim Fin.elim0
      (toGFormula (rawAllPred relDom 0 (.imp (rawExPred relDom 1 (rawRel2 relLt 0 1))
        (rawExPred relDom 1 (rawRel2 relSucc 0 1)))) 0 (by simp)) = 1 ↔
      ∀ x, DomP I x → (∃ y, DomP I y ∧ LtP I x y) → ∃ y, DomP I y ∧ SuccP I x y := by
    rw [eval_rawAllPred_eq_one_iff I _ _ (by simp)]
    refine forall₂_congr fun x _ ↦ ?_
    simp only [toGFormula_imp, GInterp.eval_imp]
    rw [eval_rawExPred I _ _ (by simp) (fun _ ↦ by
        rw [eval_rawRel2 I _ (by omega) (by omega)]; exact ite_one_zero_crisp _),
      eval_rawExPred I _ _ (by simp) (fun _ ↦ by
        rw [eval_rawRel2 I _ (by omega) (by omega)]; exact ite_one_zero_crisp _),
      crisp_imp_eq_one_iff (ite_one_zero_crisp _) (ite_one_zero_crisp _),
      ite_one_zero_eq_one_iff, ite_one_zero_eq_one_iff]
    refine imp_congr (exists_congr fun y ↦ and_congr_right fun _ ↦ ?_)
      (exists_congr fun y ↦ and_congr_right fun _ ↦ ?_)
    · rw [eval_rawRel2 I _ (by omega) (by omega), ite_one_zero_eq_one_iff]
      simp [snoc_apply_fin]
    · rw [eval_rawRel2 I _ (by omega) (by omega), ite_one_zero_eq_one_iff]
      simp [snoc_apply_fin]
  have h11_inner_c : ∀ xs : Fin 2 → M,
      I.eval Empty.elim xs (toGFormula (.and (rawRel1 relZero 1) (rawRel2 relLevel 0 1)) 2
        (by simp)) = 0 ∨
      I.eval Empty.elim xs (toGFormula (.and (rawRel1 relZero 1) (rawRel2 relLevel 0 1)) 2
        (by simp)) = 1 := fun xs ↦ by
    simp only [toGFormula_and, GInterp.eval_and]
    rw [eval_rawRel1 I _ (by omega), eval_rawRel2 I _ (by omega) (by omega)]
    exact crisp_and (ite_one_zero_crisp _) (ite_one_zero_crisp _)
  have h11_c : I.eval Empty.elim Fin.elim0
      (toGFormula (rawExPred relTree 0 (rawExPred relDom 1
        (.and (rawRel1 relZero 1) (rawRel2 relLevel 0 1)))) 0 (by simp)) = 0 ∨
      I.eval Empty.elim Fin.elim0
      (toGFormula (rawExPred relTree 0 (rawExPred relDom 1
        (.and (rawRel1 relZero 1) (rawRel2 relLevel 0 1)))) 0 (by simp)) = 1 := by
    rw [eval_rawExPred I _ _ (by simp) (fun _ ↦ by
      rw [eval_rawExPred I _ _ (by simp) (fun _ ↦ h11_inner_c _)]; exact ite_one_zero_crisp _)]
    exact ite_one_zero_crisp _
  have h11_iff : I.eval Empty.elim Fin.elim0
      (toGFormula (rawExPred relTree 0 (rawExPred relDom 1
        (.and (rawRel1 relZero 1) (rawRel2 relLevel 0 1)))) 0 (by simp)) = 1 ↔
      ∃ t, TreeP I t ∧ ∃ z, DomP I z ∧ ZeroP I z ∧ LevelP I t z := by
    rw [eval_rawExPred I _ _ (by simp) (fun _ ↦ by
      rw [eval_rawExPred I _ _ (by simp) (fun _ ↦ h11_inner_c _)]; exact ite_one_zero_crisp _),
      ite_one_zero_eq_one_iff]
    refine exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
    rw [eval_rawExPred I _ _ (by simp) (fun _ ↦ h11_inner_c _), ite_one_zero_eq_one_iff]
    refine exists_congr fun z ↦ and_congr_right fun _ ↦ ?_
    simp only [toGFormula_and, GInterp.eval_and]
    rw [eval_rawRel1 I _ (by omega), eval_rawRel2 I _ (by omega) (by omega),
      crisp_and_eq_one_iff (ite_one_zero_crisp _) (ite_one_zero_crisp _),
      ite_one_zero_eq_one_iff, ite_one_zero_eq_one_iff]
    simp [snoc_apply_fin]
  have h12 := eval_all_rel2_refl I relTree relDesc
  have h13 := eval_all3_rel2_trans I relTree relDesc
  have h14 := eval_all_rel2_irrefl I relTree relLtT
  have h15 := eval_all3_rel2_trans I relTree relLtT
  let body5 : RawGFormula := rawConjList [
    rawRel2 relLevel 3 2, rawRel2 relLevel 4 2,
    rawRel2 relDesc 0 3, rawRel2 relDesc 0 4,
    rawAllPred relTree 5 (.imp (rawRel2 relDesc 3 5) (rawRel2 relLtT 5 0)),
    rawAllPred relTree 5 (.imp (rawRel2 relDesc 4 5) (rawRel2 relLtT 0 5))
  ]
  have hcrisp5 : ∀ xs : Fin 5 → M,
      I.eval Empty.elim xs (toGFormula body5 5 (by simp [body5])) = 0 ∨
      I.eval Empty.elim xs (toGFormula body5 5 (by simp [body5])) = 1 := fun xs ↦ by
    refine eval_rawConjList_crisp I xs _ _ fun b hb _ ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [eval_rawRel2 I _ (by omega) (by omega)]; exact ite_one_zero_crisp _
    · rw [eval_rawRel2 I _ (by omega) (by omega)]; exact ite_one_zero_crisp _
    · rw [eval_rawRel2 I _ (by omega) (by omega)]; exact ite_one_zero_crisp _
    · rw [eval_rawRel2 I _ (by omega) (by omega)]; exact ite_one_zero_crisp _
    · refine eval_rawAllPred_crisp I _ _ (by simp) fun _ ↦ ?_
      simp only [toGFormula_imp, GInterp.eval_imp]
      rw [eval_rawRel2 I _ (by omega) (by omega), eval_rawRel2 I _ (by omega) (by omega)]
      exact crisp_imp (ite_one_zero_crisp _) (ite_one_zero_crisp _)
    · refine eval_rawAllPred_crisp I _ _ (by simp) fun _ ↦ ?_
      simp only [toGFormula_imp, GInterp.eval_imp]
      rw [eval_rawRel2 I _ (by omega) (by omega), eval_rawRel2 I _ (by omega) (by omega)]
      exact crisp_imp (ite_one_zero_crisp _) (ite_one_zero_crisp _)
  have h16_c : I.eval Empty.elim Fin.elim0
      (toGFormula (rawAllPred relTree 0 (rawAllPred relDom 1 (rawAllPred relDom 2
        (.imp (rawRel2 relLevel 0 1) (.imp (rawRel2 relSucc 1 2)
          (rawExPred relTree 3 (rawExPred relTree 4 body5))))))) 0 (by simp [body5])) = 0 ∨
      I.eval Empty.elim Fin.elim0
      (toGFormula (rawAllPred relTree 0 (rawAllPred relDom 1 (rawAllPred relDom 2
        (.imp (rawRel2 relLevel 0 1) (.imp (rawRel2 relSucc 1 2)
          (rawExPred relTree 3 (rawExPred relTree 4 body5))))))) 0 (by simp [body5])) = 1 :=
    eval_rawAllPred_crisp I _ _ (by simp [body5]) fun _ ↦
      eval_rawAllPred_crisp I _ _ (by simp [body5]) fun _ ↦
      eval_rawAllPred_crisp I _ _ (by simp [body5]) fun _ ↦ by
        simp only [toGFormula_imp, GInterp.eval_imp]
        rw [eval_rawRel2 I _ (by omega) (by omega), eval_rawRel2 I _ (by omega) (by omega),
          eval_rawExPred I _ _ (by simp [body5]) (fun _ ↦ by
            rw [eval_rawExPred I _ _ (by simp [body5]) (fun _ ↦ hcrisp5 _)]
            exact ite_one_zero_crisp _)]
        exact crisp_imp (ite_one_zero_crisp _)
          (crisp_imp (ite_one_zero_crisp _) (ite_one_zero_crisp _))
  have hbody5_iff : ∀ (t x y l r : M),
      I.eval Empty.elim
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 t) x) y) l) r)
        (toGFormula body5 5 (by simp [body5])) = 1 ↔
      LevelP I l y ∧ LevelP I r y ∧ DescP I t l ∧ DescP I t r ∧
      (∀ u, TreeP I u → DescP I l u → LtTP I u t) ∧
      (∀ u, TreeP I u → DescP I r u → LtTP I t u) := by
    intro t x y l r
    let xs5 : Fin 5 → M :=
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 t) x) y) l) r
    have hL : I.eval Empty.elim xs5 (toGFormula
        (rawAllPred relTree 5 (.imp (rawRel2 relDesc 3 5) (rawRel2 relLtT 5 0))) 5 (by simp)) = 1 ↔
        ∀ u, TreeP I u → DescP I l u → LtTP I u t := by
      rw [eval_rawAllPred_eq_one_iff I _ _ (by simp)]
      refine forall₂_congr fun u _ ↦ ?_
      simp only [toGFormula_imp, GInterp.eval_imp]
      rw [eval_rawRel2 I _ (by omega) (by omega), eval_rawRel2 I _ (by omega) (by omega),
        crisp_imp_eq_one_iff (ite_one_zero_crisp _) (ite_one_zero_crisp _),
        ite_one_zero_eq_one_iff, ite_one_zero_eq_one_iff]
      simp [xs5, snoc_apply_fin]
    have hR : I.eval Empty.elim xs5 (toGFormula
        (rawAllPred relTree 5 (.imp (rawRel2 relDesc 4 5) (rawRel2 relLtT 0 5))) 5 (by simp)) = 1 ↔
        ∀ u, TreeP I u → DescP I r u → LtTP I t u := by
      rw [eval_rawAllPred_eq_one_iff I _ _ (by simp)]
      refine forall₂_congr fun u _ ↦ ?_
      simp only [toGFormula_imp, GInterp.eval_imp]
      rw [eval_rawRel2 I _ (by omega) (by omega), eval_rawRel2 I _ (by omega) (by omega),
        crisp_imp_eq_one_iff (ite_one_zero_crisp _) (ite_one_zero_crisp _),
        ite_one_zero_eq_one_iff, ite_one_zero_eq_one_iff]
      simp [xs5, snoc_apply_fin]
    have hR1 : I.eval Empty.elim xs5 (toGFormula (rawRel2 relLevel 3 2) 5 (by simp)) = 1 ↔
        LevelP I l y := by
      rw [eval_rawRel2 I _ (by omega) (by omega), ite_one_zero_eq_one_iff]
      simp [xs5, snoc_apply_fin]
    have hR2 : I.eval Empty.elim xs5 (toGFormula (rawRel2 relLevel 4 2) 5 (by simp)) = 1 ↔
        LevelP I r y := by
      rw [eval_rawRel2 I _ (by omega) (by omega), ite_one_zero_eq_one_iff]
      simp [xs5, snoc_apply_fin]
    have hR3 : I.eval Empty.elim xs5 (toGFormula (rawRel2 relDesc 0 3) 5 (by simp)) = 1 ↔
        DescP I t l := by
      rw [eval_rawRel2 I _ (by omega) (by omega), ite_one_zero_eq_one_iff]
      simp [xs5, snoc_apply_fin]
    have hR4 : I.eval Empty.elim xs5 (toGFormula (rawRel2 relDesc 0 4) 5 (by simp)) = 1 ↔
        DescP I t r := by
      rw [eval_rawRel2 I _ (by omega) (by omega), ite_one_zero_eq_one_iff]
      simp [xs5, snoc_apply_fin]
    change I.eval Empty.elim xs5 (toGFormula body5 5 (by simp [body5])) = 1 ↔ _
    rw [eval_rawConjList_eq_one_iff]
    constructor
    · intro hall
      exact ⟨hR1.mp (hall _ (by simp)), hR2.mp (hall _ (by simp)), hR3.mp (hall _ (by simp)),
        hR4.mp (hall _ (by simp)), hL.mp (hall _ (by simp)), hR.mp (hall _ (by simp))⟩
    · intro ⟨p1, p2, p3, p4, p5, p6⟩ a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hR1.mpr p1
      · exact hR2.mpr p2
      · exact hR3.mpr p3
      · exact hR4.mpr p4
      · exact hL.mpr p5
      · exact hR.mpr p6
  have h16_iff : I.eval Empty.elim Fin.elim0
      (toGFormula (rawAllPred relTree 0 (rawAllPred relDom 1 (rawAllPred relDom 2
        (.imp (rawRel2 relLevel 0 1) (.imp (rawRel2 relSucc 1 2)
          (rawExPred relTree 3 (rawExPred relTree 4 body5))))))) 0 (by simp [body5])) = 1 ↔
      ∀ t x y, TreeP I t → DomP I x → DomP I y → LevelP I t x → SuccP I x y →
        ∃ l, TreeP I l ∧ ∃ r, TreeP I r ∧
          LevelP I l y ∧ LevelP I r y ∧ DescP I t l ∧ DescP I t r ∧
          (∀ u, TreeP I u → DescP I l u → LtTP I u t) ∧
          (∀ u, TreeP I u → DescP I r u → LtTP I t u) := by
    rw [eval_rawAllPred_eq_one_iff I _ _ (by simp [body5])]
    constructor
    · intro h t x y ht hx hy htx hxy
      have h1' := (eval_rawAllPred_eq_one_iff I _ _ (by simp [body5])).mp
        ((eval_rawAllPred_eq_one_iff I _ _ (by simp [body5])).mp (h t ht) x hx) y hy
      simp only [toGFormula_imp, GInterp.eval_imp] at h1'
      rw [eval_rawRel2 I _ (by omega) (by omega), eval_rawRel2 I _ (by omega) (by omega),
        eval_rawExPred I _ _ (by simp [body5]) (fun _ ↦ by
          rw [eval_rawExPred I _ _ (by simp [body5]) (fun _ ↦ hcrisp5 _)]
          exact ite_one_zero_crisp _),
        crisp_imp_eq_one_iff (ite_one_zero_crisp _) (crisp_imp (ite_one_zero_crisp _)
          (ite_one_zero_crisp _)),
        crisp_imp_eq_one_iff (ite_one_zero_crisp _) (ite_one_zero_crisp _),
        ite_one_zero_eq_one_iff, ite_one_zero_eq_one_iff, ite_one_zero_eq_one_iff] at h1'
      obtain ⟨l, hl, h2'⟩ := h1'
        (by simpa [snoc_apply_fin] using htx)
        (by simpa [snoc_apply_fin] using hxy)
      rw [eval_rawExPred I _ _ (by simp [body5]) (fun _ ↦ hcrisp5 _),
        ite_one_zero_eq_one_iff] at h2'
      obtain ⟨r, hr, h3'⟩ := h2'
      exact ⟨l, hl, r, hr, (hbody5_iff t x y l r).mp h3'⟩
    · intro h t ht
      rw [eval_rawAllPred_eq_one_iff I _ _ (by simp [body5])]; intro x hx
      rw [eval_rawAllPred_eq_one_iff I _ _ (by simp [body5])]; intro y hy
      simp only [toGFormula_imp, GInterp.eval_imp]
      rw [eval_rawRel2 I _ (by omega) (by omega), eval_rawRel2 I _ (by omega) (by omega),
        eval_rawExPred I _ _ (by simp [body5]) (fun _ ↦ by
          rw [eval_rawExPred I _ _ (by simp [body5]) (fun _ ↦ hcrisp5 _)]
          exact ite_one_zero_crisp _),
        crisp_imp_eq_one_iff (ite_one_zero_crisp _) (crisp_imp (ite_one_zero_crisp _)
          (ite_one_zero_crisp _)),
        crisp_imp_eq_one_iff (ite_one_zero_crisp _) (ite_one_zero_crisp _),
        ite_one_zero_eq_one_iff, ite_one_zero_eq_one_iff, ite_one_zero_eq_one_iff]
      intro htx hxy
      obtain ⟨l, hl, r, hr, hlr⟩ := h t x y ht hx hy
        (by simpa [snoc_apply_fin] using htx)
        (by simpa [snoc_apply_fin] using hxy)
      refine ⟨l, hl, ?_⟩
      rw [eval_rawExPred I _ _ (by simp [body5]) (fun _ ↦ hcrisp5 _), ite_one_zero_eq_one_iff]
      exact ⟨r, hr, (hbody5_iff t x y l r).mpr hlr⟩
  constructor
  · simp only [baseAxiomsRaw]
    refine eval_rawConjList_crisp I Fin.elim0 _ _ fun a ha _ ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl
    · exact h1.1
    · exact h2_c
    · exact h3.1
    · exact h4.1
    · exact h5.1
    · exact h6_c
    · exact h7_c
    · exact h8_c
    · exact h9_c
    · exact h10_c
    · exact h11_c
    · exact h12.1
    · exact h13.1
    · exact h14.1
    · exact h15.1
    · exact h16_c
  · simp only [baseAxiomsRaw]
    rw [eval_rawConjList_eq_one_iff]
    constructor
    · intro hall
      refine ⟨h1.2.mp (hall _ (by simp)), h2_iff.mp (hall _ (by simp)), h3.2.mp (hall _ (by simp)),
        h4.2.mp (hall _ (by simp)), h5.2.mp (hall _ (by simp)), h6_iff.mp (hall _ (by simp)),
        h7_iff.mp (hall _ (by simp)), h8_iff.mp (hall _ (by simp)), h9_iff.mp (hall _ (by simp)),
        h10_iff.mp (hall _ (by simp)), h11_iff.mp (hall _ (by simp)), h12.2.mp (hall _ (by simp)),
        h13.2.mp (hall _ (by simp)), h14.2.mp (hall _ (by simp)), h15.2.mp (hall _ (by simp)),
        h16_iff.mp (hall _ (by simp [body5]))⟩
    · intro hb a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl
      · exact h1.2.mpr hb.eq_refl
      · exact h2_iff.mpr hb.eq_symm
      · exact h3.2.mpr hb.eq_trans
      · exact h4.2.mpr hb.lt_irrefl
      · exact h5.2.mpr hb.lt_trans
      · exact h6_iff.mpr hb.lt_trich
      · exact h7_iff.mpr hb.lt_cong
      · exact h8_iff.mpr hb.zero_min
      · exact h9_iff.mpr hb.succ_imm
      · exact h10_iff.mpr hb.succ_ex
      · exact h11_iff.mpr hb.tree_root
      · exact h12.2.mpr hb.desc_refl
      · exact h13.2.mpr hb.desc_trans
      · exact h14.2.mpr hb.ltT_irrefl
      · exact h15.2.mpr hb.ltT_trans
      · exact h16_iff.mpr hb.tree_split

private theorem lt_q1_of_eval_regimeAAxiomRaw_gt {V : GoedelSet} {M : Type*} [Nonempty M]
    (I : GInterp stdLang V M)
    (hgt : I.relMap (n := 0) relA ![] < I.eval Empty.elim Fin.elim0
      (toGFormula regimeAAxiomRaw 0 (le_of_eq varBound_regimeAAxiomRaw)))
    {t u : M} (ht : TreeP I t) (hu : TreeP I u) (hlt : LtTP I t u) :
    I.relMap (n := 1) relQ1 ![t] < I.relMap (n := 1) relQ1 ![u] := by
  have h1 := lt_of_lt_of_le hgt (eval_rawAllPred_le I Fin.elim0 _ (by simp) ht)
  have h2 := lt_of_lt_of_le h1 (eval_rawAllPred_le I (Fin.snoc Fin.elim0 t) _ (by simp) hu)
  simp only [toGFormula_imp, GInterp.eval_imp] at h2
  rw [eval_rawRel2 I _ (by omega) (by omega),
    ite_eq_left_of_eq_true _ _ (eq_true (by simpa [snoc_apply_fin] using hlt)),
    goedelImp_one_left (I.eval_le_one _ _ _)] at h2
  have h3 := lt_of_eval_rawStrictLtA_gt I (Fin.snoc (Fin.snoc Fin.elim0 t) u)
    (.rel relQ1 [.var 0]) (.rel relQ1 [.var 1]) (by simp) (by simp) h2
  rw [eval_plain_rel1 I _ (by omega), eval_plain_rel1 I _ (by omega)] at h3
  simpa [snoc_apply_fin] using h3

private theorem eval_regimeAAxiomRaw_eq_one {V : GoedelSet} {M : Type*} [Nonempty M]
    (I : GInterp stdLang V M)
    (hmono : ∀ t u, TreeP I t → TreeP I u → LtTP I t u →
      I.relMap (n := 1) relQ1 ![t] < I.relMap (n := 1) relQ1 ![u])
    (hleA : ∀ t, TreeP I t → I.relMap (n := 1) relQ1 ![t] ≤ I.relMap (n := 0) relA ![]) :
    I.eval Empty.elim Fin.elim0
      (toGFormula regimeAAxiomRaw 0 (le_of_eq varBound_regimeAAxiomRaw)) = 1 := by
  simp only [regimeAAxiomRaw]
  rw [eval_rawAllPred_eq_one_iff I _ _ (by simp)]; intro t ht
  rw [eval_rawAllPred_eq_one_iff I _ _ (by simp)]; intro u hu
  simp only [toGFormula_imp, GInterp.eval_imp]
  rw [eval_rawRel2 I _ (by omega) (by omega)]
  by_cases hlt : LtTP I t u
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by simpa [snoc_apply_fin] using hlt)),
      goedelImp_one_left (I.eval_le_one _ _ _)]
    refine eval_rawStrictLtA_eq_one I _ (.rel relQ1 [.var 0]) (.rel relQ1 [.var 1])
      (by simp) (by simp) ?_ ?_
    · rw [eval_plain_rel1 I _ (by omega), eval_plain_rel1 I _ (by omega)]
      simpa [snoc_apply_fin] using hmono t u ht hu hlt
    · rw [eval_plain_rel1 I _ (by omega)]
      simpa [snoc_apply_fin] using hleA t ht
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa [snoc_apply_fin] using hlt)),
      goedelImp_of_le (I.eval_nonneg _ _ _)]

private theorem regimeB_extract {V : GoedelSet} {M : Type*} [Nonempty M]
    (I : GInterp stdLang V M)
    (hgt : I.relMap (n := 0) relA ![] < I.eval Empty.elim Fin.elim0
      (toGFormula regimeBAxiomRaw 0 (le_of_eq varBound_regimeBAxiomRaw)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ z₀ : M, ThrP I z₀ ∧
      (∀ t : M, TreeP I t → I.relMap (n := 2) relQ2 ![z₀, t] ≤ δ) ∧
      (∀ t u : M, TreeP I t → TreeP I u → LtTP I t u →
        I.relMap (n := 2) relQ2 ![z₀, t] < I.relMap (n := 2) relQ2 ![z₀, u]) := by
  have ha0 : 0 ≤ I.relMap (n := 0) relA ![] := V.nonneg (I.relMap_mem _ _)
  have hc1 : 0 < I.eval Empty.elim Fin.elim0
      (toGFormula (.imp (rawAllPred relThr 0 (.rel relT [.var 0])) .bot) 0 (by simp)) := by
    have hle := eval_rawConjList_le_mem I Fin.elim0 (le_of_eq varBound_regimeBAxiomRaw)
      (a := .imp (rawAllPred relThr 0 (.rel relT [.var 0])) .bot) (by simp)
      (by simp)
    exact lt_of_le_of_lt ha0 (lt_of_lt_of_le hgt hle)
  have hinf0 : I.eval Empty.elim Fin.elim0
      (toGFormula (rawAllPred relThr 0 (.rel relT [.var 0])) 0 (by simp)) = 0 := by
    simp only [toGFormula_imp, toGFormula_bot, GInterp.eval_imp, GInterp.eval_bot] at hc1
    by_contra hne
    have hpos : 0 < I.eval Empty.elim Fin.elim0
        (toGFormula (rawAllPred relThr 0 (.rel relT [.var 0])) 0 (by simp)) :=
      lt_of_le_of_ne (I.eval_nonneg _ _ _) (Ne.symm hne)
    rw [goedelImp_of_gt hpos] at hc1; exact lt_irrefl _ hc1
  have hz₀ : ∃ z₀ : M, ThrP I z₀ ∧ I.relMap (n := 1) relT ![z₀] < δ := by
    by_contra hno
    push Not at hno
    have hge : min δ 1 ≤ I.eval Empty.elim Fin.elim0
        (toGFormula (rawAllPred relThr 0 (.rel relT [.var 0])) 0 (by simp)) :=
      le_eval_rawAllPred I Fin.elim0 (.rel relT [.var 0]) (by simp) (min_le_right δ 1)
        fun z hz ↦ by
          rw [eval_plain_rel1 I _ (by omega)]
          simpa [snoc_apply_fin] using le_trans (min_le_left δ 1) (hno z hz)
    rw [hinf0] at hge
    have hpos : 0 < min δ 1 := lt_min hδ zero_lt_one
    linarith
  obtain ⟨z₀, hz₀_thr, hz₀_lt⟩ := hz₀
  refine ⟨z₀, hz₀_thr, fun t ht ↦ ?_, fun t u ht hu hlt ↦ ?_⟩
  · have hc2 := lt_of_lt_of_le hgt
      (eval_rawConjList_le_mem I Fin.elim0 (le_of_eq varBound_regimeBAxiomRaw)
        (a := rawAllPred relThr 0 (rawAllPred relTree 1
          (rawStrictLtA (.rel relQ2 [.var 0, .var 1]) (.rel relT [.var 0]))))
        (by simp) (by simp))
    have h1 := lt_of_lt_of_le hc2 (eval_rawAllPred_le I Fin.elim0 _ (by simp) hz₀_thr)
    have h2 := lt_of_lt_of_le h1 (eval_rawAllPred_le I (Fin.snoc Fin.elim0 z₀) _ (by simp) ht)
    have h3 := lt_of_eval_rawStrictLtA_gt I (Fin.snoc (Fin.snoc Fin.elim0 z₀) t)
      (.rel relQ2 [.var 0, .var 1]) (.rel relT [.var 0]) (by simp) (by simp) h2
    rw [eval_plain_rel2 I _ (by omega) (by omega), eval_plain_rel1 I _ (by omega)] at h3
    have h3' : I.relMap (n := 2) relQ2 ![z₀, t] < I.relMap (n := 1) relT ![z₀] := by
      simpa [snoc_apply_fin] using h3
    exact le_of_lt (lt_trans h3' hz₀_lt)
  · have hc3 := lt_of_lt_of_le hgt
      (eval_rawConjList_le_mem I Fin.elim0 (le_of_eq varBound_regimeBAxiomRaw)
        (a := rawAllPred relThr 0 (rawAllPred relTree 1 (rawAllPred relTree 2
          (.imp (rawRel2 relLtT 1 2)
            (rawStrictLtA (.rel relQ2 [.var 0, .var 1]) (.rel relQ2 [.var 0, .var 2]))))))
        (by simp) (by simp))
    have h1 := lt_of_lt_of_le hc3 (eval_rawAllPred_le I Fin.elim0 _ (by simp) hz₀_thr)
    have h2 := lt_of_lt_of_le h1 (eval_rawAllPred_le I (Fin.snoc Fin.elim0 z₀) _ (by simp) ht)
    have h3 := lt_of_lt_of_le h2
      (eval_rawAllPred_le I (Fin.snoc (Fin.snoc Fin.elim0 z₀) t) _ (by simp) hu)
    simp only [toGFormula_imp, GInterp.eval_imp] at h3
    rw [eval_rawRel2 I _ (by omega) (by omega),
      ite_eq_left_of_eq_true _ _ (eq_true (by simpa [snoc_apply_fin] using hlt)),
      goedelImp_one_left (I.eval_le_one _ _ _)] at h3
    have h4 := lt_of_eval_rawStrictLtA_gt I (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 z₀) t) u)
      (.rel relQ2 [.var 0, .var 1]) (.rel relQ2 [.var 0, .var 2]) (by simp) (by simp) h3
    rw [eval_plain_rel2 I _ (by omega) (by omega),
      eval_plain_rel2 I _ (by omega) (by omega)] at h4
    simpa [snoc_apply_fin] using h4

private theorem eval_regimeBAxiomRaw_eq_one {V : GoedelSet} {M : Type*} [Nonempty M]
    (I : GInterp stdLang V M)
    (hinf : ∀ ε : ℝ, 0 < ε → ∃ z : M, ThrP I z ∧ I.relMap (n := 1) relT ![z] < ε)
    (hltT : ∀ z t, ThrP I z → TreeP I t →
      I.relMap (n := 2) relQ2 ![z, t] < I.relMap (n := 1) relT ![z])
    (hmono : ∀ z t u, ThrP I z → TreeP I t → TreeP I u → LtTP I t u →
      I.relMap (n := 2) relQ2 ![z, t] < I.relMap (n := 2) relQ2 ![z, u])
    (hleA : ∀ z t, ThrP I z → TreeP I t →
      I.relMap (n := 2) relQ2 ![z, t] ≤ I.relMap (n := 0) relA ![]) :
    I.eval Empty.elim Fin.elim0
      (toGFormula regimeBAxiomRaw 0 (le_of_eq varBound_regimeBAxiomRaw)) = 1 := by
  simp only [regimeBAxiomRaw]
  rw [eval_rawConjList_eq_one_iff]
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · simp only [toGFormula_imp, toGFormula_bot, GInterp.eval_imp, GInterp.eval_bot]
    have h0 : I.eval Empty.elim Fin.elim0
        (toGFormula (rawAllPred relThr 0 (.rel relT [.var 0])) 0 (by simp)) = 0 := by
      apply le_antisymm _ (I.eval_nonneg _ _ _)
      by_contra hpos; push Not at hpos
      obtain ⟨z, hz, hlt⟩ := hinf _ hpos
      have hle := eval_rawAllPred_le I Fin.elim0 (.rel relT [.var 0]) (by simp) hz
      rw [eval_plain_rel1 I _ (by omega)] at hle
      have hle' : I.eval Empty.elim Fin.elim0
          (toGFormula (rawAllPred relThr 0 (.rel relT [.var 0])) 0 (by simp)) ≤
          I.relMap (n := 1) relT ![z] := by simpa [snoc_apply_fin] using hle
      linarith
    rw [h0, goedelImp_of_le le_rfl]
  · rw [eval_rawAllPred_eq_one_iff I _ _ (by simp)]; intro z hz
    rw [eval_rawAllPred_eq_one_iff I _ _ (by simp)]; intro t ht
    refine eval_rawStrictLtA_eq_one I _ (.rel relQ2 [.var 0, .var 1]) (.rel relT [.var 0])
      (by simp) (by simp) ?_ ?_
    · rw [eval_plain_rel2 I _ (by omega) (by omega), eval_plain_rel1 I _ (by omega)]
      simpa [snoc_apply_fin] using hltT z t hz ht
    · rw [eval_plain_rel2 I _ (by omega) (by omega)]
      simpa [snoc_apply_fin] using hleA z t hz ht
  · rw [eval_rawAllPred_eq_one_iff I _ _ (by simp)]; intro z hz
    rw [eval_rawAllPred_eq_one_iff I _ _ (by simp)]; intro t ht
    rw [eval_rawAllPred_eq_one_iff I _ _ (by simp)]; intro u hu
    simp only [toGFormula_imp, GInterp.eval_imp]
    rw [eval_rawRel2 I _ (by omega) (by omega)]
    by_cases hlt : LtTP I t u
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (by simpa [snoc_apply_fin] using hlt)),
        goedelImp_one_left (I.eval_le_one _ _ _)]
      refine eval_rawStrictLtA_eq_one I _ (.rel relQ2 [.var 0, .var 1])
        (.rel relQ2 [.var 0, .var 2]) (by simp) (by simp) ?_ ?_
      · rw [eval_plain_rel2 I _ (by omega) (by omega), eval_plain_rel2 I _ (by omega) (by omega)]
        simpa [snoc_apply_fin] using hmono z t u hz ht hu hlt
      · rw [eval_plain_rel2 I _ (by omega) (by omega)]
        simpa [snoc_apply_fin] using hleA z t hz ht
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa [snoc_apply_fin] using hlt)),
        goedelImp_of_le (I.eval_nonneg _ _ _)]

/-- Shared semantic extraction when a reduction sentence
`.imp (rawConjList [base, cong, sat, reg]) A` evaluates strictly below `1`. -/
private theorem extract_red_lt_one {V : GoedelSet} {M : Type*} [Nonempty M]
    (I : GInterp stdLang V M) (φ : Cslib.Logic.FO.RawFormula) (reg : RawGFormula)
    (hreg_vb : reg.varBound = 0)
    (hprem_vb : (rawConjList
        [baseAxiomsRaw, rawConjList (φ.atoms.map congAxiom),
          closeEx φ.varBound (transRaw φ.varBound 0 φ), reg]).varBound = 0)
    (hlt1 : I.eval Empty.elim Fin.elim0 (toGFormula (.imp (rawConjList
        [baseAxiomsRaw, rawConjList (φ.atoms.map congAxiom),
          closeEx φ.varBound (transRaw φ.varBound 0 φ), reg]) (.rel relA [])) 0 (by
      simp only [RawGFormula.varBound_imp, RawGFormula.varBound_rel, List.foldr_nil, hprem_vb]
      omega)) < 1) :
    BaseModel I ∧
    (∀ (r k : ℕ), (r, k) ∈ φ.atoms → ∀ (as bs : Fin k → M),
      (∀ i : Fin k, DomP I (as i) ∧ DomP I (bs i) ∧ EqP I (as i) (bs i)) →
      0 < I.relMap (n := k) (r + 10) as → 0 < I.relMap (n := k) (r + 10) bs) ∧
    I.eval Empty.elim Fin.elim0 (toGFormula (closeEx φ.varBound (transRaw φ.varBound 0 φ)) 0
      (le_of_eq (varBound_closeEx φ.varBound _
        (by simpa using varBound_transRaw φ 0 le_rfl)))) = 1 ∧
    I.relMap (n := 0) relA ![] < I.eval Empty.elim Fin.elim0
      (toGFormula reg 0 (le_of_eq hreg_vb)) := by
  classical
  simp only [toGFormula_imp, toGFormula_rel, GInterp.eval_imp, GInterp.eval_rel] at hlt1
  have hrelA : ∀ (v : Fin (([] : List RawGTerm).length) → M),
      I.relMap (n := ([] : List RawGTerm).length) relA v = I.relMap (n := 0) relA ![] :=
    fun _ ↦ by congr 1; funext i; exact Fin.elim0 i
  rw [hrelA] at hlt1
  have hprem_gt : I.relMap (n := 0) relA ![] < I.eval Empty.elim Fin.elim0
      (toGFormula (rawConjList [
        baseAxiomsRaw, rawConjList (φ.atoms.map congAxiom),
        closeEx φ.varBound (transRaw φ.varBound 0 φ), reg]) 0 (le_of_eq hprem_vb)) := by
    by_contra hle; rw [goedelImp_of_le (not_lt.mp hle)] at hlt1; exact lt_irrefl _ hlt1
  have ha0 : 0 ≤ I.relMap (n := 0) relA ![] := V.nonneg (I.relMap_mem _ _)
  have hbase_pos : 0 < I.eval Empty.elim Fin.elim0
      (toGFormula baseAxiomsRaw 0 (le_of_eq varBound_baseAxiomsRaw)) :=
    lt_of_le_of_lt ha0 (lt_of_lt_of_le hprem_gt (eval_rawConjList_le_mem I Fin.elim0 _ (by simp) _))
  have hb : BaseModel I := (eval_baseAxiomsRaw_crisp_and_iff I).2.mp
    ((eval_baseAxiomsRaw_crisp_and_iff I).1.resolve_left (ne_of_gt hbase_pos))
  have hcong_vb : (rawConjList (φ.atoms.map congAxiom)).varBound ≤ 0 :=
    varBound_rawConjList fun a ha ↦ by
      rcases List.mem_map.mp ha with ⟨rk, _, rfl⟩; exact le_of_eq (varBound_congAxiom rk)
  have hcong_pos : 0 < I.eval Empty.elim Fin.elim0
      (toGFormula (rawConjList (φ.atoms.map congAxiom)) 0 hcong_vb) :=
    lt_of_le_of_lt ha0 (lt_of_lt_of_le hprem_gt (eval_rawConjList_le_mem I Fin.elim0 _ (by simp) _))
  have hcong_one : I.eval Empty.elim Fin.elim0
      (toGFormula (rawConjList (φ.atoms.map congAxiom)) 0 hcong_vb) = 1 :=
    (eval_rawConjList_crisp I Fin.elim0 _ hcong_vb fun a ha _ ↦ by
      rcases List.mem_map.mp ha with ⟨rk, _, rfl⟩
      exact eval_congAxiom_crisp I rk).resolve_left (ne_of_gt hcong_pos)
  have hcong : ∀ (r k : ℕ), (r, k) ∈ φ.atoms → ∀ (as bs : Fin k → M),
      (∀ i : Fin k, DomP I (as i) ∧ DomP I (bs i) ∧ EqP I (as i) (bs i)) →
      0 < I.relMap (n := k) (r + 10) as → 0 < I.relMap (n := k) (r + 10) bs := fun r k hrk ↦
    (eval_congAxiom_eq_one_iff I r k).mp
      ((eval_rawConjList_eq_one_iff I Fin.elim0 _ hcong_vb).mp hcong_one _
        (List.mem_map.mpr ⟨(r, k), hrk, rfl⟩))
  have hsat_pos : 0 < I.eval Empty.elim Fin.elim0
      (toGFormula (closeEx φ.varBound (transRaw φ.varBound 0 φ)) 0
        (le_of_eq (varBound_closeEx φ.varBound _
          (by simpa using varBound_transRaw φ 0 le_rfl)))) :=
    lt_of_le_of_lt ha0 (lt_of_lt_of_le hprem_gt (eval_rawConjList_le_mem I Fin.elim0 _ (by simp) _))
  have hsat_one : I.eval Empty.elim Fin.elim0
      (toGFormula (closeEx φ.varBound (transRaw φ.varBound 0 φ)) 0
        (le_of_eq (varBound_closeEx φ.varBound _ (by simpa using varBound_transRaw φ 0 le_rfl)))) =
        1 := by
    have hcl := eval_closeEx I φ.varBound (transRaw φ.varBound 0 φ)
      (by simpa using varBound_transRaw φ 0 le_rfl)
      (fun xs ↦ eval_transRaw_crisp I φ.varBound φ 0 le_rfl xs)
    rw [hcl] at hsat_pos ⊢
    split_ifs at hsat_pos ⊢
    · rfl
    · exact (lt_irrefl _ hsat_pos).elim
  have hreg_gt : I.relMap (n := 0) relA ![] < I.eval Empty.elim Fin.elim0
      (toGFormula reg 0 (le_of_eq hreg_vb)) :=
    lt_of_lt_of_le hprem_gt (eval_rawConjList_le_mem I Fin.elim0 _ (by simp) _)
  exact ⟨hb, hcong, hsat_one, hreg_gt⟩

/-- Semantic extraction from a countermodel of `redCountable φ`. -/
theorem evalSentence_redCountable_lt_one_extract {V : GoedelSet} {M : Type*} [Nonempty M]
    (I : GInterp stdLang V M) (φ : Cslib.Logic.FO.RawFormula)
    (hlt1 : I.evalSentence (redCountable φ) < 1) :
    BaseModel I ∧
    (∀ (r k : ℕ), (r, k) ∈ φ.atoms → ∀ (as bs : Fin k → M),
      (∀ i : Fin k, DomP I (as i) ∧ DomP I (bs i) ∧ EqP I (as i) (bs i)) →
      0 < I.relMap (n := k) (r + 10) as → 0 < I.relMap (n := k) (r + 10) bs) ∧
    I.eval Empty.elim Fin.elim0 (toGFormula (closeEx φ.varBound (transRaw φ.varBound 0 φ)) 0
      (le_of_eq (varBound_closeEx φ.varBound _
        (by simpa using varBound_transRaw φ 0 le_rfl)))) = 1 ∧
    ∀ t u, TreeP I t → TreeP I u → LtTP I t u →
      I.relMap (n := 1) relQ1 ![t] < I.relMap (n := 1) relQ1 ![u] := by
  rw [GInterp.evalSentence_eq] at hlt1
  have hprem_vb : (rawConjList [
      baseAxiomsRaw, rawConjList (φ.atoms.map congAxiom),
      closeEx φ.varBound (transRaw φ.varBound 0 φ), regimeAAxiomRaw]).varBound = 0 := by
    have h := varBound_redCountableRaw φ
    simp only [redCountableRaw, RawGFormula.varBound_imp, RawGFormula.varBound_rel,
      List.foldr_nil, max_eq_left (Nat.zero_le _)] at h
    exact h
  obtain ⟨hb, hcong, hsat, hreg⟩ :=
    extract_red_lt_one I φ regimeAAxiomRaw varBound_regimeAAxiomRaw hprem_vb hlt1
  exact ⟨hb, hcong, hsat, fun t u ht hu hlt ↦ lt_q1_of_eval_regimeAAxiomRaw_gt I hreg ht hu hlt⟩

/-- Sufficient condition for `I` to refute `redCountable φ`. -/
theorem evalSentence_redCountable_lt_one_of {V : GoedelSet} {M : Type*} [Nonempty M]
    (I : GInterp stdLang V M) (φ : Cslib.Logic.FO.RawFormula)
    (hb : BaseModel I)
    (hcong : ∀ (r k : ℕ), (r, k) ∈ φ.atoms → ∀ (as bs : Fin k → M),
      (∀ i : Fin k, DomP I (as i) ∧ DomP I (bs i) ∧ EqP I (as i) (bs i)) →
      0 < I.relMap (n := k) (r + 10) as → 0 < I.relMap (n := k) (r + 10) bs)
    (hsat : I.eval Empty.elim Fin.elim0
      (toGFormula (closeEx φ.varBound (transRaw φ.varBound 0 φ)) 0
        (le_of_eq (varBound_closeEx φ.varBound _
          (by simpa using varBound_transRaw φ 0 le_rfl)))) = 1)
    (hmono : ∀ t u, TreeP I t → TreeP I u → LtTP I t u →
      I.relMap (n := 1) relQ1 ![t] < I.relMap (n := 1) relQ1 ![u])
    (hleA : ∀ t, TreeP I t → I.relMap (n := 1) relQ1 ![t] ≤ I.relMap (n := 0) relA ![])
    (hAlt1 : I.relMap (n := 0) relA ![] < 1) :
    I.evalSentence (redCountable φ) < 1 := by
  rw [GInterp.evalSentence_eq]
  simp only [redCountable, redCountableRaw, toGFormula_imp, toGFormula_rel, GInterp.eval_imp,
    GInterp.eval_rel]
  have hrelA : ∀ (v : Fin (([] : List RawGTerm).length) → M),
      I.relMap (n := ([] : List RawGTerm).length) relA v = I.relMap (n := 0) relA ![] :=
    fun _ ↦ by congr 1; funext i; exact Fin.elim0 i
  rw [hrelA]
  have hprem1 : I.eval Empty.elim Fin.elim0
      (toGFormula (rawConjList [
        baseAxiomsRaw, rawConjList (φ.atoms.map congAxiom),
        closeEx φ.varBound (transRaw φ.varBound 0 φ), regimeAAxiomRaw]) 0
        (by
          have h := varBound_redCountableRaw φ
          simp only [redCountableRaw, RawGFormula.varBound_imp, RawGFormula.varBound_rel,
            List.foldr_nil, max_eq_left (Nat.zero_le _)] at h
          exact le_of_eq h)) = 1 := by
    rw [eval_rawConjList_eq_one_iff]
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact (eval_baseAxiomsRaw_crisp_and_iff I).2.mpr hb
    · rw [eval_rawConjList_eq_one_iff]
      intro c hc
      rcases List.mem_map.mp hc with ⟨⟨r, k⟩, hrk, rfl⟩
      exact (eval_congAxiom_eq_one_iff I r k).mpr (hcong r k hrk)
    · exact hsat
    · exact eval_regimeAAxiomRaw_eq_one I hmono hleA
  rw [hprem1, goedelImp_one_left (V.le_one (I.relMap_mem _ _))]
  exact hAlt1

/-- Semantic extraction from a countermodel of `redNonIso φ`. -/
theorem evalSentence_redNonIso_lt_one_extract {V : GoedelSet} {M : Type*} [Nonempty M]
    (I : GInterp stdLang V M) (φ : Cslib.Logic.FO.RawFormula)
    (hlt1 : I.evalSentence (redNonIso φ) < 1) {δ : ℝ} (hδ : 0 < δ) :
    BaseModel I ∧
    (∀ (r k : ℕ), (r, k) ∈ φ.atoms → ∀ (as bs : Fin k → M),
      (∀ i : Fin k, DomP I (as i) ∧ DomP I (bs i) ∧ EqP I (as i) (bs i)) →
      0 < I.relMap (n := k) (r + 10) as → 0 < I.relMap (n := k) (r + 10) bs) ∧
    I.eval Empty.elim Fin.elim0 (toGFormula (closeEx φ.varBound (transRaw φ.varBound 0 φ)) 0
      (le_of_eq (varBound_closeEx φ.varBound _
        (by simpa using varBound_transRaw φ 0 le_rfl)))) = 1 ∧
    ∃ z₀ : M, ThrP I z₀ ∧
      (∀ t : M, TreeP I t → I.relMap (n := 2) relQ2 ![z₀, t] ≤ δ) ∧
      (∀ t u : M, TreeP I t → TreeP I u → LtTP I t u →
        I.relMap (n := 2) relQ2 ![z₀, t] < I.relMap (n := 2) relQ2 ![z₀, u]) := by
  rw [GInterp.evalSentence_eq] at hlt1
  have hprem_vb : (rawConjList [
      baseAxiomsRaw, rawConjList (φ.atoms.map congAxiom),
      closeEx φ.varBound (transRaw φ.varBound 0 φ), regimeBAxiomRaw]).varBound = 0 := by
    have h := varBound_redNonIsoRaw φ
    simp only [redNonIsoRaw, RawGFormula.varBound_imp, RawGFormula.varBound_rel,
      List.foldr_nil, max_eq_left (Nat.zero_le _)] at h
    exact h
  obtain ⟨hb, hcong, hsat, hreg⟩ :=
    extract_red_lt_one I φ regimeBAxiomRaw varBound_regimeBAxiomRaw hprem_vb hlt1
  exact ⟨hb, hcong, hsat, regimeB_extract I hreg hδ⟩

/-- Sufficient condition for `I` to refute `redNonIso φ`. -/
theorem evalSentence_redNonIso_lt_one_of {V : GoedelSet} {M : Type*} [Nonempty M]
    (I : GInterp stdLang V M) (φ : Cslib.Logic.FO.RawFormula)
    (hb : BaseModel I)
    (hcong : ∀ (r k : ℕ), (r, k) ∈ φ.atoms → ∀ (as bs : Fin k → M),
      (∀ i : Fin k, DomP I (as i) ∧ DomP I (bs i) ∧ EqP I (as i) (bs i)) →
      0 < I.relMap (n := k) (r + 10) as → 0 < I.relMap (n := k) (r + 10) bs)
    (hsat : I.eval Empty.elim Fin.elim0
      (toGFormula (closeEx φ.varBound (transRaw φ.varBound 0 φ)) 0
        (le_of_eq (varBound_closeEx φ.varBound _
          (by simpa using varBound_transRaw φ 0 le_rfl)))) = 1)
    (hinf : ∀ ε : ℝ, 0 < ε → ∃ z : M, ThrP I z ∧ I.relMap (n := 1) relT ![z] < ε)
    (hltT : ∀ z t, ThrP I z → TreeP I t →
      I.relMap (n := 2) relQ2 ![z, t] < I.relMap (n := 1) relT ![z])
    (hmono : ∀ z t u, ThrP I z → TreeP I t → TreeP I u → LtTP I t u →
      I.relMap (n := 2) relQ2 ![z, t] < I.relMap (n := 2) relQ2 ![z, u])
    (hleA : ∀ z t, ThrP I z → TreeP I t →
      I.relMap (n := 2) relQ2 ![z, t] ≤ I.relMap (n := 0) relA ![])
    (hAlt1 : I.relMap (n := 0) relA ![] < 1) :
    I.evalSentence (redNonIso φ) < 1 := by
  rw [GInterp.evalSentence_eq]
  simp only [redNonIso, redNonIsoRaw, toGFormula_imp, toGFormula_rel, GInterp.eval_imp,
    GInterp.eval_rel]
  have hrelA : ∀ (v : Fin (([] : List RawGTerm).length) → M),
      I.relMap (n := ([] : List RawGTerm).length) relA v = I.relMap (n := 0) relA ![] :=
    fun _ ↦ by congr 1; funext i; exact Fin.elim0 i
  rw [hrelA]
  have hprem1 : I.eval Empty.elim Fin.elim0
      (toGFormula (rawConjList [
        baseAxiomsRaw, rawConjList (φ.atoms.map congAxiom),
        closeEx φ.varBound (transRaw φ.varBound 0 φ), regimeBAxiomRaw]) 0
        (by
          have h := varBound_redNonIsoRaw φ
          simp only [redNonIsoRaw, RawGFormula.varBound_imp, RawGFormula.varBound_rel,
            List.foldr_nil, max_eq_left (Nat.zero_le _)] at h
          exact le_of_eq h)) = 1 := by
    rw [eval_rawConjList_eq_one_iff]
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact (eval_baseAxiomsRaw_crisp_and_iff I).2.mpr hb
    · rw [eval_rawConjList_eq_one_iff]
      intro c hc
      rcases List.mem_map.mp hc with ⟨⟨r, k⟩, hrk, rfl⟩
      exact (eval_congAxiom_eq_one_iff I r k).mpr (hcong r k hrk)
    · exact hsat
    · exact eval_regimeBAxiomRaw_eq_one I hinf hltT hmono hleA
  rw [hprem1, goedelImp_one_left (V.le_one (I.relMap_mem _ _))]
  exact hAlt1

end AxiomSemantics

end Papers.arxiv_2512_05772
