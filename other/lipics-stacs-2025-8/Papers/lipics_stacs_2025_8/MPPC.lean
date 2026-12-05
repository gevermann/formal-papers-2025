module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaroslav Alekseev, Dima Grigoriev, and Edward
   A. Hirsch, "Tropical Proof Systems: Between R(CP) and Resolution", lipics-stacs-2025-8, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2025.8. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import Papers.lipics_stacs_2025_8.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Min-Plus Polynomial Calculus (MP-PC) and Preliminary Tropical Lemmas

This module formalizes Section 4.2, Section 4.3, Section 4.4, and Section 5 of
*Tropical Proof Systems: Between R(CP) and Resolution* (`lipics-stacs-2025-8`):

* `TreeMPPC`: treelike MP-PC (and MP-PC + `(⊙RES)`) derivations carrying explicit structural
  complexity metrics (`numNodes`, `totalTerms`, `maxDeg`, `maxBitSize`, `CoeffsIn`).
* `IsMPPCProof`: line-based DAG MP-PC (and MP-PC + `(⊙RES)`) derivations, together with flattening
  `TreeMPPC.toList` and soundness over `ℚ` and `ℚ_∞`.
* `DualVar`, `bool01Axioms`, `bool0InftyAxioms`: `{0, 1}` and `{0, ∞}` dual-variable Boolean
  axioms, plus clause encodings `(D)` (`clauseToD`) and `(I)` (`clauseToI`) and their equivalence
  in `MP-PCR`.
* Notes 13, 14, 15, and 17 derived rules (`treeSubstLeft`, `treeSubstRight`, `treeWeakenLeft`,
  `treeWeakenRight`, `treeZeroLeVar`, `treeVarLeOne`), plus coefficient/degree/size bounds for
  `treeTermLeSelf`, `treeMonomialLeSelf`, `treeListTermsLeSelf`, and `treePolyLeSelf`.
-/

public section

namespace Papers.lipics_stacs_2025_8

open MvPolynomial Cslib.Logic.PL

section MPPCDefs

/-- Line-based DAG MP-PC (with optional `(⊙RES)` rule when `useRes = true`) proof from axiom set
`S` (Definition 11 & Section 4.3). Lines are listed last-line-first. -/
inductive IsMPPCProof {V : Type*} (useRes : Bool) (S : Set (TropIneq V)) :
    List (TropIneq V) → Prop
  | nil : IsMPPCProof useRes S []
  | ax {ls : List (TropIneq V)} {I : TropIneq V} (h : IsMPPCProof useRes S ls) (hI : I ∈ S) :
      IsMPPCProof useRes S (I :: ls)
  | zero_le_zero {ls : List (TropIneq V)} (h : IsMPPCProof useRes S ls) :
      IsMPPCProof useRes S ((1, 1) :: ls)
  | weak {ls : List (TropIneq V)} (h : IsMPPCProof useRes S ls) (p : TropPoly V) :
      IsMPPCProof useRes S ((p, 0) :: ls)
  | add {ls : List (TropIneq V)} {I₁ I₂ : TropIneq V} (h : IsMPPCProof useRes S ls)
      (h₁ : I₁ ∈ ls) (h₂ : I₂ ∈ ls) :
      IsMPPCProof useRes S ((I₁.1 + I₂.1, I₁.2 + I₂.2) :: ls)
  | mulTerm {ls : List (TropIneq V)} {I : TropIneq V} (h : IsMPPCProof useRes S ls)
      (t : TropTerm V) (hI : I ∈ ls) :
      IsMPPCProof useRes S ((t.toPoly * I.1, t.toPoly * I.2) :: ls)
  | trans {ls : List (TropIneq V)} {p q r : TropPoly V} (h : IsMPPCProof useRes S ls)
      (h₁ : (p, q) ∈ ls) (h₂ : (q, r) ∈ ls) :
      IsMPPCProof useRes S ((p, r) :: ls)
  | res {ls : List (TropIneq V)} (huse : useRes = true) (h : IsMPPCProof useRes S ls)
      (t₁ t₂ : TropTerm V) (p : TropPoly V)
      (h₁ : (t₁.toPoly + p, 1) ∈ ls) (h₂ : (t₂.toPoly + p, 1) ∈ ls) :
      IsMPPCProof useRes S (((t₁.mul t₂).toPoly + p, 1) :: ls)

/-- Soundness of DAG MP-PC (and MP-PC + `(⊙RES)`) over `ℚ_∞`. -/
theorem isMPPCProof_sound {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    {ls : List (TropIneq V)} (h : IsMPPCProof useRes S ls)
    {x : V → TropVal} (hx : ∀ I ∈ S, IsRoot x I) : ∀ I ∈ ls, IsRoot x I := by
  induction h with
  | nil => simp
  | ax _ hI ih =>
    intro J hJ
    rcases List.mem_cons.1 hJ with rfl | hJ
    · exact hx _ hI
    · exact ih J hJ
  | zero_le_zero _ ih =>
    intro J hJ
    rcases List.mem_cons.1 hJ with rfl | hJ
    · exact le_rfl
    · exact ih J hJ
  | weak _ p ih =>
    intro J hJ
    rcases List.mem_cons.1 hJ with rfl | hJ
    · simp [isRoot_iff, MinTropical.le_zero]
    · exact ih J hJ
  | add _ h₁ h₂ ih =>
    intro J hJ
    rcases List.mem_cons.1 hJ with rfl | hJ
    · simp only [isRoot_iff, evalTrop_add]
      exact min_le_min (ih _ h₁) (ih _ h₂)
    · exact ih J hJ
  | mulTerm _ t hI ih =>
    intro J hJ
    rcases List.mem_cons.1 hJ with rfl | hJ
    · simp only [isRoot_iff, evalTrop_mul]
      exact mul_le_mul_right (ih _ hI) _
    · exact ih J hJ
  | trans _ h₁ h₂ ih =>
    intro J hJ
    rcases List.mem_cons.1 hJ with rfl | hJ
    · exact (ih _ h₁).trans (ih _ h₂)
    · exact ih J hJ
  | res _ _ t₁ t₂ p h₁ h₂ ih =>
    intro J hJ
    rcases List.mem_cons.1 hJ with rfl | hJ
    · have ha : min (evalTrop x t₁.toPoly) (evalTrop x p) ≤ 1 := by simpa [isRoot_iff] using ih _ h₁
      have hb : min (evalTrop x t₂.toPoly) (evalTrop x p) ≤ 1 := by simpa [isRoot_iff] using ih _ h₂
      simp only [isRoot_iff, evalTrop_add, evalTrop_one, TropTerm.toPoly_mul, evalTrop_mul]
      rcases le_or_gt (evalTrop x p) 1 with hp | hp
      · exact (min_le_right _ _).trans hp
      · have hta : evalTrop x t₁.toPoly ≤ 1 := by
          rcases min_le_iff.1 ha with hta | hp1
          · exact hta
          · exact absurd hp1 (not_le_of_gt hp)
        have htb : evalTrop x t₂.toPoly ≤ 1 := by
          rcases min_le_iff.1 hb with htb | hp1
          · exact htb
          · exact absurd hp1 (not_le_of_gt hp)
        refine (min_le_left _ _).trans ?_
        simpa using mul_le_mul' hta htb
    · exact ih J hJ

/-- A DAG MP-PC refutation over `ℚ_∞` (Definition 11): derives an inequality `p ≤ q` with
`p ≻ q` and `0 ∈ q.support`. -/
@[expose] noncomputable def IsMPPCRefutation {V : Type*} (useRes : Bool) (S : Set (TropIneq V))
    (ls : List (TropIneq V)) : Prop :=
  IsMPPCProof useRes S ls ∧
    ∃ I ∈ ls, strictSucc I.1 I.2 ∧ (0 : V →₀ ℕ) ∈ I.2.support

theorem not_isRoot_of_isMPPCRefutation {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    {ls : List (TropIneq V)} (href : IsMPPCRefutation useRes S ls) (x : V → TropVal) :
    ¬ ∀ I ∈ S, IsRoot x I := by
  intro hx
  obtain ⟨I, hI, hsucc, h0⟩ := href.2
  have hroot := isMPPCProof_sound href.1 hx I hI
  exact not_lt_of_ge hroot (evalTrop_lt_of_strictSucc x hsucc h0)

/-- Treelike MP-PC (and MP-PC + `(⊙RES)` when `useRes = true`) derivations producing `concl`. -/
inductive TreeMPPC {V : Type*} (useRes : Bool) (S : Set (TropIneq V)) : TropIneq V → Type _
  | ax {I : TropIneq V} (hI : I ∈ S) : TreeMPPC useRes S I
  | zero_le_zero : TreeMPPC useRes S (1, 1)
  | weak (p : TropPoly V) : TreeMPPC useRes S (p, 0)
  | add {p₁ q₁ p₂ q₂ : TropPoly V}
      (τ₁ : TreeMPPC useRes S (p₁, q₁)) (τ₂ : TreeMPPC useRes S (p₂, q₂)) :
      TreeMPPC useRes S (p₁ + p₂, q₁ + q₂)
  | mulTerm (t : TropTerm V) {p q : TropPoly V} (τ : TreeMPPC useRes S (p, q)) :
      TreeMPPC useRes S (t.toPoly * p, t.toPoly * q)
  | trans {p q r : TropPoly V}
      (τ₁ : TreeMPPC useRes S (p, q)) (τ₂ : TreeMPPC useRes S (q, r)) :
      TreeMPPC useRes S (p, r)
  | res (huse : useRes = true) (t₁ t₂ : TropTerm V) (p : TropPoly V)
      (τ₁ : TreeMPPC useRes S (t₁.toPoly + p, 1))
      (τ₂ : TreeMPPC useRes S (t₂.toPoly + p, 1)) :
      TreeMPPC useRes S ((t₁.mul t₂).toPoly + p, 1)

namespace TreeMPPC

/-- Lift a treelike proof along a superset of axioms. -/
@[expose] noncomputable def mono {V : Type*} {useRes : Bool} {S S' : Set (TropIneq V)}
    (hSS : S ⊆ S') {I : TropIneq V} (τ : TreeMPPC useRes S I) : TreeMPPC useRes S' I :=
  match τ with
  | ax hI => ax (hSS hI)
  | zero_le_zero => zero_le_zero
  | weak p => weak p
  | add τ₁ τ₂ => add (τ₁.mono hSS) (τ₂.mono hSS)
  | mulTerm t τ₁ => mulTerm t (τ₁.mono hSS)
  | trans τ₁ τ₂ => trans (τ₁.mono hSS) (τ₂.mono hSS)
  | res huse t₁ t₂ p τ₁ τ₂ => res huse t₁ t₂ p (τ₁.mono hSS) (τ₂.mono hSS)

/-- Flatten a treelike proof into a DAG `List (TropIneq V)` (last-line-first). -/
@[expose] noncomputable def toList {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    {I : TropIneq V} (τ : TreeMPPC useRes S I) : List (TropIneq V) :=
  match τ with
  | ax _ => [I]
  | zero_le_zero => [(1, 1)]
  | weak p => [(p, 0)]
  | add τ₁ τ₂ => I :: (τ₁.toList ++ τ₂.toList)
  | mulTerm _ τ₁ => I :: τ₁.toList
  | trans τ₁ τ₂ => I :: (τ₁.toList ++ τ₂.toList)
  | res _ _ _ _ τ₁ τ₂ => I :: (τ₁.toList ++ τ₂.toList)

theorem head_mem_toList {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    {I : TropIneq V} (τ : TreeMPPC useRes S I) : I ∈ τ.toList := by
  cases τ <;> simp [toList]

theorem isMPPCProof_append {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    {l₁ l₂ : List (TropIneq V)} (h₁ : IsMPPCProof useRes S l₁) (h₂ : IsMPPCProof useRes S l₂) :
    IsMPPCProof useRes S (l₁ ++ l₂) := by
  induction h₁ with
  | nil => exact h₂
  | ax _ hI ih => exact ih.ax hI
  | zero_le_zero _ ih => exact ih.zero_le_zero
  | weak _ p ih => exact ih.weak p
  | add _ h₁ h₂ ih =>
    exact ih.add (List.mem_append_left _ h₁) (List.mem_append_left _ h₂)
  | mulTerm _ t hI ih =>
    exact ih.mulTerm t (List.mem_append_left _ hI)
  | trans _ h₁ h₂ ih =>
    exact ih.trans (List.mem_append_left _ h₁) (List.mem_append_left _ h₂)
  | res huse _ t₁ t₂ p h₁ h₂ ih =>
    exact ih.res huse t₁ t₂ p (List.mem_append_left _ h₁) (List.mem_append_left _ h₂)

theorem isMPPCProof_toList {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    {I : TropIneq V} (τ : TreeMPPC useRes S I) : IsMPPCProof useRes S τ.toList := by
  induction τ with
  | ax hI => exact IsMPPCProof.nil.ax hI
  | zero_le_zero => exact IsMPPCProof.nil.zero_le_zero
  | weak p => exact IsMPPCProof.nil.weak p
  | add τ₁ τ₂ ih₁ ih₂ =>
    refine (isMPPCProof_append ih₁ ih₂).add
      (List.mem_append_left _ (head_mem_toList τ₁))
      (List.mem_append_right _ (head_mem_toList τ₂))
  | mulTerm t τ₁ ih =>
    exact ih.mulTerm t (head_mem_toList τ₁)
  | trans τ₁ τ₂ ih₁ ih₂ =>
    refine (isMPPCProof_append ih₁ ih₂).trans
      (List.mem_append_left _ (head_mem_toList τ₁))
      (List.mem_append_right _ (head_mem_toList τ₂))
  | res huse t₁ t₂ p τ₁ τ₂ ih₁ ih₂ =>
    refine (isMPPCProof_append ih₁ ih₂).res huse t₁ t₂ p
      (List.mem_append_left _ (head_mem_toList τ₁))
      (List.mem_append_right _ (head_mem_toList τ₂))

/-- Number of tree nodes (derivational steps) in a `TreeMPPC` derivation. -/
@[expose] noncomputable def numNodes {V : Type*} {useRes : Bool} {S : Set (TropIneq V)} :
    {I : TropIneq V} → TreeMPPC useRes S I → ℕ
  | _, ax _ => 1
  | _, zero_le_zero => 1
  | _, weak _ => 1
  | _, add τ₁ τ₂ => τ₁.numNodes + τ₂.numNodes + 1
  | _, mulTerm _ τ₁ => τ₁.numNodes + 1
  | _, trans τ₁ τ₂ => τ₁.numNodes + τ₂.numNodes + 1
  | _, res _ _ _ _ τ₁ τ₂ => τ₁.numNodes + τ₂.numNodes + 1

theorem numNodes_pos {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    {I : TropIneq V} (τ : TreeMPPC useRes S I) : 0 < τ.numNodes := by
  cases τ <;> simp [numNodes]

theorem toList_length_eq_numNodes {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    {I : TropIneq V} (τ : TreeMPPC useRes S I) : τ.toList.length = τ.numNodes := by
  induction τ with
  | ax _ => rfl
  | zero_le_zero => rfl
  | weak _ => rfl
  | add _ _ ih₁ ih₂ => simp [toList, numNodes, ih₁, ih₂]
  | mulTerm _ _ ih => simp [toList, numNodes, ih]
  | trans _ _ ih₁ ih₂ => simp [toList, numNodes, ih₁, ih₂]
  | res _ _ _ _ _ _ ih₁ ih₂ => simp [toList, numNodes, ih₁, ih₂]

/-- Total number of (not necessarily distinct) tropical terms across all lines of a treelike
derivation. -/
@[expose] noncomputable def totalTerms {V : Type*} {useRes : Bool} {S : Set (TropIneq V)} :
    {I : TropIneq V} → TreeMPPC useRes S I → ℕ
  | I, ax _ => numTerms I.1 + numTerms I.2
  | _, zero_le_zero => 2
  | _, weak p => numTerms p
  | _, @add _ _ _ p₁ q₁ p₂ q₂ τ₁ τ₂ =>
      numTerms (p₁ + p₂) + numTerms (q₁ + q₂) + τ₁.totalTerms + τ₂.totalTerms
  | _, @mulTerm _ _ _ t p q τ₁ =>
      numTerms (t.toPoly * p) + numTerms (t.toPoly * q) + τ₁.totalTerms
  | _, @trans _ _ _ p _ r τ₁ τ₂ => numTerms p + numTerms r + τ₁.totalTerms + τ₂.totalTerms
  | _, @res _ _ _ _ t₁ t₂ p τ₁ τ₂ =>
      numTerms ((t₁.mul t₂).toPoly + p) + numTerms (1 : TropPoly V) +
        τ₁.totalTerms + τ₂.totalTerms

theorem totalTerms_mono {V : Type*} {useRes : Bool} {S S' : Set (TropIneq V)}
    (hSS : S ⊆ S') {I : TropIneq V} (τ : TreeMPPC useRes S I) :
    (τ.mono hSS).totalTerms = τ.totalTerms := by
  induction τ with
  | ax _ => rfl
  | zero_le_zero => rfl
  | weak _ => rfl
  | add _ _ ih₁ ih₂ => simp [mono, totalTerms, ih₁, ih₂]
  | mulTerm _ _ ih => simp [mono, totalTerms, ih]
  | trans _ _ ih₁ ih₂ => simp [mono, totalTerms, ih₁, ih₂]
  | res _ _ _ _ _ _ ih₁ ih₂ => simp [mono, totalTerms, ih₁, ih₂]

/-- Maximum tropical degree occurring in any line or multiplier of a `TreeMPPC` derivation. -/
@[expose] noncomputable def maxDeg {V : Type*} {useRes : Bool} {S : Set (TropIneq V)} :
    {I : TropIneq V} → TreeMPPC useRes S I → ℕ
  | I, ax _ => max (degTr I.1) (degTr I.2)
  | _, zero_le_zero => 0
  | _, weak p => degTr p
  | _, @add _ _ _ p₁ q₁ p₂ q₂ τ₁ τ₂ =>
      max (max (degTr (p₁ + p₂)) (degTr (q₁ + q₂))) (max τ₁.maxDeg τ₂.maxDeg)
  | _, @mulTerm _ _ _ t p q τ₁ =>
      max (max t.degTr (max (degTr (t.toPoly * p)) (degTr (t.toPoly * q)))) τ₁.maxDeg
  | _, @trans _ _ _ p _ r τ₁ τ₂ => max (max (degTr p) (degTr r)) (max τ₁.maxDeg τ₂.maxDeg)
  | _, @res _ _ _ _ t₁ t₂ p τ₁ τ₂ =>
      max (max (max t₁.degTr t₂.degTr)
        (max (degTr ((t₁.mul t₂).toPoly + p)) (degTr (1 : TropPoly V))))
        (max τ₁.maxDeg τ₂.maxDeg)

/-- Maximum coefficient bit-size appearing in any line or multiplier of a `TreeMPPC` proof. -/
@[expose] noncomputable def maxBitSize {V : Type*} {useRes : Bool} {S : Set (TropIneq V)} :
    {I : TropIneq V} → TreeMPPC useRes S I → ℕ
  | I, ax _ => max (polyMaxBitSize I.1) (polyMaxBitSize I.2)
  | _, zero_le_zero => 1
  | _, weak p => polyMaxBitSize p
  | _, @add _ _ _ p₁ q₁ p₂ q₂ τ₁ τ₂ =>
      max (max (polyMaxBitSize (p₁ + p₂)) (polyMaxBitSize (q₁ + q₂)))
        (max τ₁.maxBitSize τ₂.maxBitSize)
  | _, @mulTerm _ _ _ t p q τ₁ =>
      max (max (tropValBitSize (MinTropical.trop t.coeff))
        (max (polyMaxBitSize (t.toPoly * p)) (polyMaxBitSize (t.toPoly * q)))) τ₁.maxBitSize
  | _, @trans _ _ _ p _ r τ₁ τ₂ =>
      max (max (polyMaxBitSize p) (polyMaxBitSize r)) (max τ₁.maxBitSize τ₂.maxBitSize)
  | _, @res _ _ _ _ t₁ t₂ p τ₁ τ₂ =>
      max (max (max (tropValBitSize (MinTropical.trop t₁.coeff))
          (tropValBitSize (MinTropical.trop t₂.coeff)))
        (max (polyMaxBitSize ((t₁.mul t₂).toPoly + p)) (polyMaxBitSize (1 : TropPoly V))))
        (max τ₁.maxBitSize τ₂.maxBitSize)

/-- Predicate stating that every finite rational coefficient/constant appearing in any node
(lines and term multipliers) of `τ` lies in `[lo, hi]`. -/
@[expose] noncomputable def CoeffsIn {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    (lo hi : ℚ) : {I : TropIneq V} → TreeMPPC useRes S I → Prop
  | I, ax _ =>
      (∀ m ∈ I.1.support, ∃ q : ℚ, I.1.coeff m = ofRat q ∧ lo ≤ q ∧ q ≤ hi) ∧
      (∀ m ∈ I.2.support, ∃ q : ℚ, I.2.coeff m = ofRat q ∧ lo ≤ q ∧ q ≤ hi)
  | _, zero_le_zero => lo ≤ 0 ∧ 0 ≤ hi
  | _, weak p =>
      ∀ m ∈ p.support, ∃ q : ℚ, p.coeff m = ofRat q ∧ lo ≤ q ∧ q ≤ hi
  | _, @add _ _ _ p₁ q₁ p₂ q₂ τ₁ τ₂ =>
      (∀ m ∈ (p₁ + p₂).support, ∃ q : ℚ, (p₁ + p₂).coeff m = ofRat q ∧ lo ≤ q ∧ q ≤ hi) ∧
      (∀ m ∈ (q₁ + q₂).support, ∃ q : ℚ, (q₁ + q₂).coeff m = ofRat q ∧ lo ≤ q ∧ q ≤ hi) ∧
      τ₁.CoeffsIn lo hi ∧ τ₂.CoeffsIn lo hi
  | _, @mulTerm _ _ _ t p q τ₁ =>
      (∀ q' : ℚ, t.coeff = (q' : WithTop ℚ) → lo ≤ q' ∧ q' ≤ hi) ∧
      (∀ m ∈ (t.toPoly * p).support,
        ∃ q' : ℚ, (t.toPoly * p).coeff m = ofRat q' ∧ lo ≤ q' ∧ q' ≤ hi) ∧
      (∀ m ∈ (t.toPoly * q).support,
        ∃ q' : ℚ, (t.toPoly * q).coeff m = ofRat q' ∧ lo ≤ q' ∧ q' ≤ hi) ∧
      τ₁.CoeffsIn lo hi
  | _, @trans _ _ _ p _ r τ₁ τ₂ =>
      (∀ m ∈ p.support, ∃ q : ℚ, p.coeff m = ofRat q ∧ lo ≤ q ∧ q ≤ hi) ∧
      (∀ m ∈ r.support, ∃ q : ℚ, r.coeff m = ofRat q ∧ lo ≤ q ∧ q ≤ hi) ∧
      τ₁.CoeffsIn lo hi ∧ τ₂.CoeffsIn lo hi
  | _, @res _ _ _ _ t₁ t₂ p τ₁ τ₂ =>
      (∀ q : ℚ, t₁.coeff = (q : WithTop ℚ) → lo ≤ q ∧ q ≤ hi) ∧
      (∀ q : ℚ, t₂.coeff = (q : WithTop ℚ) → lo ≤ q ∧ q ≤ hi) ∧
      (∀ m ∈ ((t₁.mul t₂).toPoly + p).support,
        ∃ q : ℚ, ((t₁.mul t₂).toPoly + p).coeff m = ofRat q ∧ lo ≤ q ∧ q ≤ hi) ∧
      (∀ m ∈ (1 : TropPoly V).support,
        ∃ q' : ℚ, (1 : TropPoly V).coeff m = ofRat q' ∧ lo ≤ q' ∧ q' ≤ hi) ∧
      τ₁.CoeffsIn lo hi ∧ τ₂.CoeffsIn lo hi

/-- Cast a `TreeMPPC` derivation along an equality of conclusion inequalities. -/
@[expose] noncomputable def cast {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    {I J : TropIneq V} (h : I = J) (τ : TreeMPPC useRes S I) : TreeMPPC useRes S J :=
  h ▸ τ

/-- Soundness of treelike MP-PC over `ℚ_∞`. -/
theorem sound {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    {I : TropIneq V} (τ : TreeMPPC useRes S I)
    {x : V → TropVal} (hx : ∀ J ∈ S, IsRoot x J) : IsRoot x I :=
  isMPPCProof_sound τ.isMPPCProof_toList hx I τ.head_mem_toList

end TreeMPPC

/-- Build `t ≤ t` for any term `t` in 2 nodes from `0 ≤ 0`. -/
@[expose] noncomputable def treeTermLeSelf {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    (t : TropTerm V) : TreeMPPC useRes S (t.toPoly, t.toPoly) := by
  have h : (t.toPoly * 1, t.toPoly * 1) = (t.toPoly, t.toPoly) := by simp
  exact (TreeMPPC.mulTerm t TreeMPPC.zero_le_zero).cast h

/-- Build `monomial m c ≤ monomial m c` in 2 nodes. -/
@[expose] noncomputable def treeMonomialLeSelf {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    (c : TropVal) (m : V →₀ ℕ) : TreeMPPC useRes S (monomial m c, monomial m c) :=
  treeTermLeSelf ⟨c.untrop, m⟩

/-- Build `p ≤ p` for any polynomial `p` by summing `t_m ≤ t_m` over a list of monomials. -/
@[expose] noncomputable def treeListTermsLeSelf {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    (p : TropPoly V) :
    (l : List (V →₀ ℕ)) →
    TreeMPPC useRes S ((l.map fun m => monomial m (p.coeff m)).sum,
      (l.map fun m => monomial m (p.coeff m)).sum)
  | [] => TreeMPPC.weak (0 : TropPoly V)
  | m :: ms => TreeMPPC.add (treeMonomialLeSelf (p.coeff m) m) (treeListTermsLeSelf p ms)

/-- **Reflexivity** (`p ≤ p`) in `TreeMPPC`. -/
@[expose] noncomputable def treePolyLeSelf {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    (p : TropPoly V) : TreeMPPC useRes S (p, p) := by
  classical
  have hsum : (p.support.toList.map fun m => monomial m (p.coeff m)).sum = p := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    exact (MvPolynomial.as_sum p).symm
  exact (treeListTermsLeSelf p p.support.toList).cast (congrArg (fun x => (x, x)) hsum)

/-- **Note 15 (LHS weakening)**: from `p ≤ q`, derive `p + r ≤ q` by adding `r ≤ ∞`. -/
@[expose] noncomputable def treeWeakenLeft {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    {p q : TropPoly V} (τ : TreeMPPC useRes S (p, q)) (r : TropPoly V) :
    TreeMPPC useRes S (p + r, q) :=
  (TreeMPPC.add τ (TreeMPPC.weak r)).cast (by rw [add_zero q])

/-- **Note 15 (RHS dropping)**: from `p ≤ q + r`, derive `p ≤ q`. -/
@[expose] noncomputable def treeWeakenRight {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    {p q r : TropPoly V} (τ : TreeMPPC useRes S (p, q + r)) :
    TreeMPPC useRes S (p, q) :=
  have hadd : TreeMPPC useRes S (q + r, q) :=
    (TreeMPPC.add (treePolyLeSelf q) (TreeMPPC.weak r)).cast (by rw [add_zero q])
  TreeMPPC.trans τ hadd

/-- **Note 13 (substitution on the left)**: from `p + h ≤ q` and `r ≤ h`, derive `p + r ≤ q`. -/
@[expose] noncomputable def treeSubstLeft {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    {p q h r : TropPoly V}
    (τ₁ : TreeMPPC useRes S (p + h, q)) (τ₂ : TreeMPPC useRes S (r, h)) :
    TreeMPPC useRes S (p + r, q) :=
  TreeMPPC.trans (TreeMPPC.add (treePolyLeSelf p) τ₂) τ₁

/-- **Note 13 (substitution on the right)**: from `p ≤ q + h` and `h ≤ r`, derive `p ≤ q + r`. -/
@[expose] noncomputable def treeSubstRight {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    {p q h r : TropPoly V}
    (τ₁ : TreeMPPC useRes S (p, q + h)) (τ₂ : TreeMPPC useRes S (h, r)) :
    TreeMPPC useRes S (p, q + r) :=
  TreeMPPC.trans τ₁ (TreeMPPC.add (treePolyLeSelf q) τ₂)

/-- **Note 13 (symmetric left substitution)**: from `h + p ≤ q` and `r ≤ h`, derive `r + p ≤ q`. -/
@[expose] noncomputable def treeSubstLeftFirst {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    {p q h r : TropPoly V}
    (τ₁ : TreeMPPC useRes S (h + p, q)) (τ₂ : TreeMPPC useRes S (r, h)) :
    TreeMPPC useRes S (r + p, q) :=
  TreeMPPC.trans (TreeMPPC.add τ₂ (treePolyLeSelf p)) τ₁

/-- **Note 13 (symmetric right substitution)**: from `p ≤ h + q` and `h ≤ r`, derive `p ≤ r + q`. -/
@[expose] noncomputable def treeSubstRightFirst {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    {p q h r : TropPoly V}
    (τ₁ : TreeMPPC useRes S (p, h + q)) (τ₂ : TreeMPPC useRes S (h, r)) :
    TreeMPPC useRes S (p, r + q) :=
  TreeMPPC.trans τ₁ (TreeMPPC.add τ₂ (treePolyLeSelf q))

/-- **Note 14 (tropical product of term inequalities)**: from `A ≤ B` and `C ≤ D` (where
`B, C` are terms), derive `A * C ≤ B * D`. -/
@[expose] noncomputable def treeMulTerms {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    {A D : TropPoly V} {B C : TropTerm V}
    (τ₁ : TreeMPPC useRes S (A, B.toPoly)) (τ₂ : TreeMPPC useRes S (C.toPoly, D)) :
    TreeMPPC useRes S (A * C.toPoly, B.toPoly * D) :=
  have h₁ : TreeMPPC useRes S (A * C.toPoly, B.toPoly * C.toPoly) := by
    rw [mul_comm A, mul_comm B.toPoly]
    exact TreeMPPC.mulTerm C τ₁
  have h₂ : TreeMPPC useRes S (B.toPoly * C.toPoly, B.toPoly * D) :=
    TreeMPPC.mulTerm B τ₂
  TreeMPPC.trans h₁ h₂

/-- **Note 8 in MP-PC**: derive `0 ≤ c` (`(1, C (ofRat c))`) for `c ≥ 0` from `0 ≤ 0` and
`0 ≤ ∞`. -/
@[expose] noncomputable def treeNote8 {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    {c : ℚ} (hc : 0 ≤ c) : TreeMPPC useRes S (1, C (ofRat c)) := by
  have h1 : (C (ofRat c) : TropPoly V) + 0 = C (ofRat c) := add_zero _
  have h0 : (C (ofRat c) : TropPoly V) + 1 = 1 := by
    have hle : (1 : TropVal) ≤ ofRat c := by simpa [ofRat_zero] using ofRat_le_ofRat.2 hc
    change C (ofRat c) + C (1 : TropVal) = C (1 : TropVal)
    rw [← C_add]
    exact congrArg C (min_eq_right hle)
  have ht : ((TropTerm.const (c : WithTop ℚ) : TropTerm V).toPoly * 1,
      (TropTerm.const (c : WithTop ℚ) : TropTerm V).toPoly * 1) =
      (C (ofRat c), C (ofRat c)) := by
    simp [ofRat_def]
  have τ₁ : TreeMPPC useRes S (C (ofRat c), C (ofRat c)) :=
    (TreeMPPC.mulTerm (TropTerm.const (c : WithTop ℚ)) TreeMPPC.zero_le_zero).cast ht
  have τ₂ : TreeMPPC useRes S (1, 0) := TreeMPPC.weak 1
  exact (TreeMPPC.add τ₁ τ₂).cast (Prod.ext h0 h1)

end MPPCDefs

section Encodings

/-- Dual Boolean variables: `(v, true)` stands for `x_v`, `(v, false)` stands for `\bar{x}_v`. -/
abbrev DualVar (V : Type*) : Type _ := Literal V

/-- **Boolean `{0, 1}` axioms** `(01/⊙)` (`x ⊙ \bar{x} = 1`) and `(01/⊕)` (`x ⊕ \bar{x} = 0`)
for all variables `v : V` (Section 4.4). -/
@[expose] noncomputable def bool01Axioms (V : Type*) : Set (TropIneq (Literal V)) :=
  {I | ∃ v : V,
    I = (X (v, true) * X (v, false), C (ofRat 1)) ∨
    I = (C (ofRat 1), X (v, true) * X (v, false)) ∨
    I = (X (v, true) + X (v, false), 1) ∨
    I = (1, X (v, true) + X (v, false))}

/-- **Boolean `{0, ∞}` axioms** `(0∞/⊙)` (`x ⊙ \bar{x} = ∞`) and `(0∞/⊕)` (`x ⊕ \bar{x} = 0`)
for all variables `v : V` (Section 6.2). -/
@[expose] noncomputable def bool0InftyAxioms (V : Type*) : Set (TropIneq (Literal V)) :=
  {I | ∃ v : V,
    I = (X (v, true) * X (v, false), 0) ∨
    I = (0, X (v, true) * X (v, false)) ∨
    I = (X (v, true) + X (v, false), 1) ∨
    I = (1, X (v, true) + X (v, false))}

theorem mem_bool01Axioms_mul_le {V : Type*} (l : Literal V) :
    (X l * X l.negate, C (ofRat 1)) ∈ bool01Axioms V := by
  rcases l with ⟨v, b⟩
  cases b
  · exact ⟨v, Or.inl (by simp [Std.Sat.Literal.negate, mul_comm])⟩
  · exact ⟨v, Or.inl (by simp [Std.Sat.Literal.negate])⟩

theorem mem_bool01Axioms_le_mul {V : Type*} (l : Literal V) :
    (C (ofRat 1), X l * X l.negate) ∈ bool01Axioms V := by
  rcases l with ⟨v, b⟩
  cases b
  · exact ⟨v, Or.inr (Or.inl (by simp [Std.Sat.Literal.negate, mul_comm]))⟩
  · exact ⟨v, Or.inr (Or.inl (by simp [Std.Sat.Literal.negate]))⟩

theorem mem_bool01Axioms_add_le {V : Type*} (l : Literal V) :
    (X l + X l.negate, 1) ∈ bool01Axioms V := by
  rcases l with ⟨v, b⟩
  cases b
  · exact ⟨v, Or.inr (Or.inr (Or.inl (by simp [Std.Sat.Literal.negate, add_comm])))⟩
  · exact ⟨v, Or.inr (Or.inr (Or.inl (by simp [Std.Sat.Literal.negate])))⟩

theorem mem_bool01Axioms_le_add {V : Type*} (l : Literal V) :
    (1, X l + X l.negate) ∈ bool01Axioms V := by
  rcases l with ⟨v, b⟩
  cases b
  · exact ⟨v, Or.inr (Or.inr (Or.inr (by simp [Std.Sat.Literal.negate, add_comm])))⟩
  · exact ⟨v, Or.inr (Or.inr (Or.inr (by simp [Std.Sat.Literal.negate])))⟩

/-- `{0, 1}` valuation on dual variables induced by a Boolean assignment `σ : V → Bool`. -/
@[expose] noncomputable def bool01Eval {V : Type*} (σ : V → Bool) : Literal V → TropVal :=
  fun l => ofRat (if Literal.eval σ l then 1 else 0)

/-- Finite rational `{0, 1}` assignment on dual variables induced by `σ : V → Bool`. -/
@[expose] def bool01Fin {V : Type*} (σ : V → Bool) : Literal V → ℚ :=
  fun l => if Literal.eval σ l then 1 else 0

/-- `{0, ∞}` valuation on dual variables induced by `σ : V → Bool` (`∞` for true, `0` for
false). -/
@[expose] noncomputable def bool0InftyEval {V : Type*} (σ : V → Bool) : Literal V → TropVal :=
  fun l => if Literal.eval σ l then 0 else 1

theorem isRoot_bool01Axioms_iff {V : Type*} (x : Literal V → TropVal) :
    (∀ I ∈ bool01Axioms V, IsRoot x I) ↔ ∃ σ : V → Bool, x = bool01Eval σ := by
  constructor
  · intro hx
    have hv : ∀ v : V,
        (x (v, true) = ofRat 1 ∧ x (v, false) = ofRat 0) ∨
        (x (v, true) = ofRat 0 ∧ x (v, false) = ofRat 1) := by
      intro v
      have hmul1 : x (v, true) * x (v, false) ≤ ofRat 1 := by
        simpa [isRoot_iff] using hx _ ⟨v, Or.inl rfl⟩
      have hmul2 : ofRat 1 ≤ x (v, true) * x (v, false) := by
        simpa [isRoot_iff] using hx _ ⟨v, Or.inr (Or.inl rfl)⟩
      have hadd1 : min (x (v, true)) (x (v, false)) ≤ ofRat 0 := by
        simpa [isRoot_iff] using hx _ ⟨v, Or.inr (Or.inr (Or.inl rfl))⟩
      have hadd2 : ofRat 0 ≤ min (x (v, true)) (x (v, false)) := by
        simpa [isRoot_iff] using hx _ ⟨v, Or.inr (Or.inr (Or.inr rfl))⟩
      have hmul : x (v, true) * x (v, false) = ofRat 1 := le_antisymm hmul1 hmul2
      have hadd : min (x (v, true)) (x (v, false)) = ofRat 0 := le_antisymm hadd1 hadd2
      have ht_ne : x (v, true) ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hmul
        exact (ofRat_ne_zero 1).symm hmul
      have hf_ne : x (v, false) ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hmul
        exact (ofRat_ne_zero 1).symm hmul
      obtain ⟨qt, hqt⟩ := eq_ofRat_of_ne_zero ht_ne
      obtain ⟨qf, hqf⟩ := eq_ofRat_of_ne_zero hf_ne
      rw [hqt, hqf, ← ofRat_add, ofRat_inj] at hmul
      have hadd' : min qt qf = 0 := by
        rw [hqt, hqf] at hadd
        have : ofRat (min qt qf) = ofRat 0 := by rwa [ofRat_min]
        exact ofRat_inj.1 this
      rcases min_eq_iff.1 hadd' with ⟨ht0, _⟩ | ⟨hf0, _⟩
      · right; rw [hqt, hqf, ht0]; simp [show qf = 1 by linarith]
      · left; rw [hqt, hqf, hf0]; simp [show qt = 1 by linarith]
    refine ⟨fun v => decide (x (v, true) = ofRat 1), funext fun ⟨v, b⟩ => ?_⟩
    rcases hv v with ⟨ht, hf⟩ | ⟨ht, hf⟩
    · cases b <;> simp [bool01Eval, Literal.eval, ht, hf]
    · have h01 : ¬ ((1 : TropVal) = ofRat 1) := by
        change ofRat 0 ≠ ofRat 1
        intro h0; exact absurd (ofRat_inj.1 h0) (by norm_num)
      cases b <;> simp [bool01Eval, Literal.eval, ht, hf, h01]
  · rintro ⟨σ, rfl⟩ I ⟨v, hI⟩
    rcases hI with rfl | rfl | rfl | rfl
    · cases hv : σ v <;> simp [isRoot_iff, bool01Eval, Literal.eval, hv]
    · cases hv : σ v <;> simp [isRoot_iff, bool01Eval, Literal.eval, hv]
    · cases hv : σ v <;> simp only [isRoot_iff, evalTrop_add, evalTrop_X, evalTrop_one, bool01Eval,
        Literal.eval, hv, ↓reduceIte, beq_self_eq_true]
      · exact (ofRat_min 0 1).symm ▸ ofRat_le_ofRat.2 (by norm_num)
      · exact (ofRat_min 1 0).symm ▸ ofRat_le_ofRat.2 (by norm_num)
    · cases hv : σ v <;> simp only [isRoot_iff, evalTrop_add, evalTrop_X, evalTrop_one, bool01Eval,
        Literal.eval, hv, ↓reduceIte, beq_self_eq_true]
      · exact (ofRat_min 0 1).symm ▸ ofRat_le_ofRat.2 (by norm_num)
      · exact (ofRat_min 1 0).symm ▸ ofRat_le_ofRat.2 (by norm_num)

theorem isRoot_bool0InftyAxioms_iff {V : Type*} (x : Literal V → TropVal) :
    (∀ I ∈ bool0InftyAxioms V, IsRoot x I) ↔ ∃ σ : V → Bool, x = bool0InftyEval σ := by
  constructor
  · intro hx
    have hv : ∀ v : V,
        (x (v, true) = 0 ∧ x (v, false) = 1) ∨
        (x (v, true) = 1 ∧ x (v, false) = 0) := by
      intro v
      have hmul : (0 : TropVal) ≤ x (v, true) * x (v, false) := by
        simpa [isRoot_iff] using hx _ ⟨v, Or.inr (Or.inl rfl)⟩
      have hmul0 : x (v, true) * x (v, false) = 0 :=
        le_antisymm (MinTropical.le_zero _) hmul
      have hadd1 : min (x (v, true)) (x (v, false)) ≤ 1 := by
        simpa [isRoot_iff] using hx _ ⟨v, Or.inr (Or.inr (Or.inl rfl))⟩
      have hadd2 : (1 : TropVal) ≤ min (x (v, true)) (x (v, false)) := by
        simpa [isRoot_iff] using hx _ ⟨v, Or.inr (Or.inr (Or.inr rfl))⟩
      have hadd : min (x (v, true)) (x (v, false)) = 1 := le_antisymm hadd1 hadd2
      rcases mul_eq_zero.1 hmul0 with ht | hf
      · left
        refine ⟨ht, ?_⟩
        have hmin : min (0 : TropVal) (x (v, false)) = x (v, false) :=
          min_eq_right (MinTropical.le_zero _)
        rw [ht, hmin] at hadd
        exact hadd
      · right
        refine ⟨?_, hf⟩
        have hmin : min (x (v, true)) (0 : TropVal) = x (v, true) :=
          min_eq_left (MinTropical.le_zero _)
        rw [hf, hmin] at hadd
        exact hadd
    classical
    refine ⟨fun v => decide (x (v, true) = 0), funext fun ⟨v, b⟩ => ?_⟩
    rcases hv v with ⟨ht, hf⟩ | ⟨ht, hf⟩
    · cases b <;> simp [bool0InftyEval, Literal.eval, ht, hf]
    · have hne : (1 : TropVal) ≠ 0 := by
        change ofRat 0 ≠ 0; exact ofRat_ne_zero 0
      cases b <;> simp [bool0InftyEval, Literal.eval, ht, hf, hne]
  · rintro ⟨σ, rfl⟩ I ⟨v, hI⟩
    rcases hI with rfl | rfl | rfl | rfl
    · cases hv : σ v <;> simp [isRoot_iff, bool0InftyEval, Literal.eval, hv]
    · cases hv : σ v <;> simp [isRoot_iff, bool0InftyEval, Literal.eval, hv]
    · cases hv : σ v <;> simp [isRoot_iff, bool0InftyEval, Literal.eval, hv]
    · cases hv : σ v <;> simp [isRoot_iff, bool0InftyEval, Literal.eval, hv]

/-- **Encoding `(D)`** of a Boolean clause `ℓ₁ ∨ ... ∨ ℓ_k`:
`\bar{ℓ}_1 ⊕ ... ⊕ \bar{ℓ}_k ≤ 0` (Section 4.4). -/
@[expose] noncomputable def clauseToD {V : Type*} (c : Clause V) : TropIneq (Literal V) :=
  ((c.map fun l => X l.negate).sum, 1)

/-- **Encoding `(I)`** of a Boolean clause `ℓ₁ ∨ ... ∨ ℓ_k`:
`1 ≤ ℓ₁ ⊙ ... ⊙ ℓ_k` (Section 4.4). -/
@[expose] noncomputable def clauseToI {V : Type*} (c : Clause V) : TropIneq (Literal V) :=
  (C (ofRat 1), (c.map fun l => X l).prod)

/-- Set of `(D)`-encoded clauses for a CNF formula `φ`. -/
@[expose] noncomputable def cnfToD {V : Type*} (φ : CNF V) : Set (TropIneq (Literal V)) :=
  {I | ∃ c ∈ φ, I = clauseToD c}

/-- Set of `(I)`-encoded clauses for a CNF formula `φ`. -/
@[expose] noncomputable def cnfToI {V : Type*} (φ : CNF V) : Set (TropIneq (Literal V)) :=
  {I | ∃ c ∈ φ, I = clauseToI c}

theorem isRoot_clauseToD_iff {V : Type*} (σ : V → Bool) (c : Clause V) :
    IsRoot (bool01Eval σ) (clauseToD c) ↔ c.eval σ = true := by
  rw [isRoot_iff, clauseToD, evalTrop_one, evalTrop_list_sum, List.map_map, Clause.eval_eq_true_iff]
  induction c with
  | nil =>
    simp only [List.map_nil, List.sum_nil, List.not_mem_nil, false_and, exists_false, iff_false]
    exact not_le_of_gt (lt_of_le_of_ne (MinTropical.le_zero 1) (ofRat_ne_zero 0))
  | cons l t ih =>
    simp only [List.map_cons, Function.comp_apply, evalTrop_X, bool01Eval, Literal.eval_negate,
      List.sum_cons, Bool.not_eq_true', List.mem_cons, exists_eq_or_imp]
    change min _ _ ≤ ofRat 0 ↔ _
    rw [min_le_iff]
    have hl : ofRat (if Literal.eval σ l = false then 1 else 0) ≤ ofRat 0 ↔ σ l.1 = l.2 := by
      cases h : Literal.eval σ l
      · have he : ¬ σ l.1 = l.2 := by simp [← Literal.eval_eq_true_iff, h]
        have hlt : ¬ ofRat (1 : ℚ) ≤ ofRat 0 := by rw [ofRat_le_ofRat]; norm_num
        simp only [↓reduceIte, he, iff_false]
        exact hlt
      · have he : σ l.1 = l.2 := (Literal.eval_eq_true_iff σ l).1 h
        simp [he]
    exact or_congr hl ih

theorem isRoot_clauseToD_0Infty_iff {V : Type*} (σ : V → Bool) (c : Clause V) :
    IsRoot (bool0InftyEval σ) (clauseToD c) ↔ c.eval σ = true := by
  rw [isRoot_iff, clauseToD, evalTrop_one, evalTrop_list_sum, List.map_map, Clause.eval_eq_true_iff]
  induction c with
  | nil =>
    simp only [List.map_nil, List.sum_nil, List.not_mem_nil, false_and, exists_false, iff_false]
    change ¬ ((0 : TropVal) ≤ ofRat 0)
    exact not_le_of_gt (lt_of_le_of_ne (MinTropical.le_zero _) (ofRat_ne_zero 0))
  | cons l t ih =>
    simp only [List.map_cons, Function.comp_apply, evalTrop_X, bool0InftyEval, Literal.eval_negate,
      List.sum_cons, List.mem_cons, exists_eq_or_imp]
    change min _ _ ≤ 1 ↔ _
    rw [min_le_iff]
    have hl : (if (!Literal.eval σ l) = true then (0 : TropVal) else 1) ≤ 1 ↔ σ l.1 = l.2 := by
      cases h : Literal.eval σ l
      · have he : ¬ σ l.1 = l.2 := by simp [← Literal.eval_eq_true_iff, h]
        have hlt : ¬ (0 : TropVal) ≤ ofRat 0 :=
          not_le_of_gt (lt_of_le_of_ne (MinTropical.le_zero _) (ofRat_ne_zero 0))
        simpa [he, ofRat_zero] using hlt
      · have he : σ l.1 = l.2 := (Literal.eval_eq_true_iff σ l).1 h
        simp [he]
    exact or_congr hl ih

theorem isRoot_clauseToI_iff {V : Type*} (σ : V → Bool) (c : Clause V) :
    IsRoot (bool01Eval σ) (clauseToI c) ↔ c.eval σ = true := by
  rw [isRoot_iff, clauseToI, evalTrop_C, Clause.eval_eq_true_iff]
  have heval : ∀ cs : List (Literal V),
      evalTrop (bool01Eval σ) (cs.map fun l => X l).prod =
        ofRat (cs.map fun l => if Literal.eval σ l then (1 : ℚ) else 0).sum := by
    intro cs
    induction cs with
    | nil => simp [ofRat_zero]
    | cons a rest ih =>
      simp only [List.map_cons, List.prod_cons, evalTrop_mul, evalTrop_X, ih, List.sum_cons,
        bool01Eval, ← ofRat_add]
  rw [heval c, ofRat_le_ofRat]
  have hnonneg : ∀ cs : List (Literal V),
      0 ≤ (cs.map fun l => if Literal.eval σ l then (1 : ℚ) else 0).sum := by
    intro cs
    induction cs with
    | nil => simp
    | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons]
      split_ifs <;> linarith
  induction c with
  | nil => simp
  | cons l t ih =>
    simp only [List.map_cons, List.sum_cons, List.mem_cons, exists_eq_or_imp]
    cases h : Literal.eval σ l
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      have he : ¬ σ l.1 = l.2 := by simp [← Literal.eval_eq_true_iff, h]
      simp only [he, false_or]
      exact ih
    · have he : σ l.1 = l.2 := (Literal.eval_eq_true_iff σ l).1 h
      have h1 : 1 ≤ 1 + (t.map fun l => if Literal.eval σ l then (1 : ℚ) else 0).sum := by
        linarith [hnonneg t]
      simp only [↓reduceIte, he, true_or, iff_true]
      exact h1

theorem isRoot_cnfToD_iff {V : Type*} (σ : V → Bool) (φ : CNF V) :
    (∀ I ∈ cnfToD φ, IsRoot (bool01Eval σ) I) ↔ φ.eval σ = true := by
  rw [CNF.eval_eq_true_iff]
  refine ⟨fun h c hc => (isRoot_clauseToD_iff σ c).1 (h _ ⟨c, hc, rfl⟩), ?_⟩
  rintro h _ ⟨c, hc, rfl⟩
  exact (isRoot_clauseToD_iff σ c).2 (h c hc)

theorem isRoot_cnfToD_0Infty_iff {V : Type*} (σ : V → Bool) (φ : CNF V) :
    (∀ I ∈ cnfToD φ, IsRoot (bool0InftyEval σ) I) ↔ φ.eval σ = true := by
  rw [CNF.eval_eq_true_iff]
  refine ⟨fun h c hc => (isRoot_clauseToD_0Infty_iff σ c).1 (h _ ⟨c, hc, rfl⟩), ?_⟩
  rintro h _ ⟨c, hc, rfl⟩
  exact (isRoot_clauseToD_0Infty_iff σ c).2 (h c hc)

theorem isRoot_cnfToI_iff {V : Type*} (σ : V → Bool) (φ : CNF V) :
    (∀ I ∈ cnfToI φ, IsRoot (bool01Eval σ) I) ↔ φ.eval σ = true := by
  rw [CNF.eval_eq_true_iff]
  refine ⟨fun h c hc => (isRoot_clauseToI_iff σ c).1 (h _ ⟨c, hc, rfl⟩), ?_⟩
  rintro h _ ⟨c, hc, rfl⟩
  exact (isRoot_clauseToI_iff σ c).2 (h c hc)

/-- **Note 17 (lower bound)**: `0 ≤ x` (`1 ≤ X l`) from `(01/⊕)` in `MP-PCR`, using only zero
finite coefficients. -/
@[expose] noncomputable def treeZeroLeVar {V : Type*} {useRes : Bool}
    {S : Set (TropIneq (Literal V))} (hbool : bool01Axioms V ⊆ S) (l : Literal V) :
    TreeMPPC useRes S (1, X l) :=
  treeWeakenRight (TreeMPPC.ax (hbool (mem_bool01Axioms_le_add l)))

theorem treeVarLeOne_cast {V : Type*} (l : Literal V) :
    ((TropTerm.var l : TropTerm (Literal V)).toPoly * 1,
      (TropTerm.var l : TropTerm (Literal V)).toPoly * X l.negate) =
      (X l, X l * X l.negate) := by
  simp [TropTerm.toPoly_var]

/-- **Note 17 (upper bound)**: `x ≤ 1` (`X l ≤ C (ofRat 1)`) from `(01/⊕)` and `(01/⊙)` in
`MP-PCR`, with coefficients in `{0, 1}`. -/
@[expose] noncomputable def treeVarLeOne {V : Type*} {useRes : Bool}
    {S : Set (TropIneq (Literal V))} (hbool : bool01Axioms V ⊆ S) (l : Literal V) :
    TreeMPPC useRes S (X l, C (ofRat 1)) :=
  TreeMPPC.trans
    ((TreeMPPC.mulTerm (TropTerm.var l)
      (treeZeroLeVar (useRes := useRes) hbool l.negate)).cast (treeVarLeOne_cast l))
    (TreeMPPC.ax (hbool (mem_bool01Axioms_mul_le l)))

end Encodings

section BoundedCoeffs

theorem card_support_monomial_le_one {V : Type*} (m : V →₀ ℕ) (c : TropVal) :
    (monomial m c).support.card ≤ 1 := by
  classical
  exact (Finset.card_le_card MvPolynomial.support_monomial_subset).trans (by simp)

theorem coeff_one_eq_ofRat {V : Type*} (m : V →₀ ℕ) (hm : m ∈ (1 : TropPoly V).support) :
    (1 : TropPoly V).coeff m = ofRat 0 := by
  have hsub : (1 : TropPoly V).support ⊆ {0} := by
    rw [← MvPolynomial.C_1, MvPolynomial.C_apply]
    exact MvPolynomial.support_monomial_subset
  have hm0 : m = 0 := Finset.mem_singleton.1 (hsub hm)
  subst hm0
  simp [ofRat_zero]

theorem add_coeff_bounds {V : Type*} {p₁ p₂ : TropPoly V} {lo hi : ℚ}
    (h₁ : ∀ m ∈ p₁.support, ∃ q : ℚ, p₁.coeff m = ofRat q ∧ lo ≤ q ∧ q ≤ hi)
    (h₂ : ∀ m ∈ p₂.support, ∃ q : ℚ, p₂.coeff m = ofRat q ∧ lo ≤ q ∧ q ≤ hi) :
    ∀ m ∈ (p₁ + p₂).support, ∃ q : ℚ, (p₁ + p₂).coeff m = ofRat q ∧ lo ≤ q ∧ q ≤ hi := by
  intro m hm
  rw [trop_coeff_add]
  change ∃ q : ℚ, min (p₁.coeff m) (p₂.coeff m) = ofRat q ∧ lo ≤ q ∧ q ≤ hi
  rcases le_total (p₁.coeff m) (p₂.coeff m) with hle | hle
  · rw [min_eq_left hle]
    have hm1 : m ∈ p₁.support := by
      rw [MvPolynomial.mem_support_iff]; intro h0
      rw [h0] at hle
      have h2 : p₂.coeff m = 0 := le_antisymm (MinTropical.le_zero _) hle
      have := MvPolynomial.mem_support_iff.1 hm
      rw [trop_coeff_add, h0, h2, add_zero] at this
      exact this rfl
    exact h₁ m hm1
  · rw [min_eq_right hle]
    have hm2 : m ∈ p₂.support := by
      rw [MvPolynomial.mem_support_iff]; intro h0
      rw [h0] at hle
      have h1 : p₁.coeff m = 0 := le_antisymm (MinTropical.le_zero _) hle
      have := MvPolynomial.mem_support_iff.1 hm
      rw [trop_coeff_add, h1, h0, add_zero] at this
      exact this rfl
    exact h₂ m hm2

/-- Predicate certifying that every line and multiplier in a `TreeMPPC` has finite rational
coefficients inside `[lo, hi]`. -/
@[expose] noncomputable def TreeMPPC.AllCoeffsIn {V : Type*} {useRes : Bool}
    {S : Set (TropIneq V)} (lo hi : ℚ) {I : TropIneq V} (τ : TreeMPPC useRes S I) : Prop :=
  τ.CoeffsIn lo hi

theorem TreeMPPC.coeffsIn_conclusion {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    {lo hi : ℚ} {I : TropIneq V} {τ : TreeMPPC useRes S I} (h : τ.CoeffsIn lo hi) :
    (∀ m ∈ I.1.support, ∃ q : ℚ, I.1.coeff m = ofRat q ∧ lo ≤ q ∧ q ≤ hi) ∧
    (∀ m ∈ I.2.support, ∃ q : ℚ, I.2.coeff m = ofRat q ∧ lo ≤ q ∧ q ≤ hi) := by
  cases τ with
  | ax _ => exact h
  | zero_le_zero =>
    exact ⟨fun m hm => ⟨0, coeff_one_eq_ofRat m hm, h⟩,
           fun m hm => ⟨0, coeff_one_eq_ofRat m hm, h⟩⟩
  | weak _ => exact ⟨h, fun m hm => by simp at hm⟩
  | add _ _ => exact ⟨h.1, h.2.1⟩
  | mulTerm _ _ => exact ⟨h.2.1, h.2.2.1⟩
  | trans _ _ => exact ⟨h.1, h.2.1⟩
  | res _ _ _ _ _ _ => exact ⟨h.2.2.1, h.2.2.2.1⟩

theorem TreeMPPC.deg_conclusion {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    {I : TropIneq V} (τ : TreeMPPC useRes S I) :
    degTr I.1 ≤ τ.maxDeg ∧ degTr I.2 ≤ τ.maxDeg := by
  cases τ with
  | ax _ => simp [TreeMPPC.maxDeg]
  | zero_le_zero => simp [TreeMPPC.maxDeg, degTr_def]
  | weak _ => simp [TreeMPPC.maxDeg, degTr_def]
  | add _ _ =>
    simp only [TreeMPPC.maxDeg]
    exact ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _)⟩
  | mulTerm _ _ =>
    simp only [TreeMPPC.maxDeg]
    exact ⟨(le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)),
           (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  | trans _ _ =>
    simp only [TreeMPPC.maxDeg]
    exact ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _)⟩
  | res _ _ _ _ _ _ =>
    simp only [TreeMPPC.maxDeg]
    exact ⟨(le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)),
           (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))⟩

theorem poly_coeffsIn_mono {V : Type*} {p : TropPoly V} {lo lo' hi hi' : ℚ}
    (hlo : lo' ≤ lo) (hhi : hi ≤ hi')
    (hp : ∀ m ∈ p.support, ∃ q : ℚ, p.coeff m = ofRat q ∧ lo ≤ q ∧ q ≤ hi) :
    ∀ m ∈ p.support, ∃ q : ℚ, p.coeff m = ofRat q ∧ lo' ≤ q ∧ q ≤ hi' := by
  intro m hm
  obtain ⟨q, hq, h1, h2⟩ := hp m hm
  exact ⟨q, hq, hlo.trans h1, h2.trans hhi⟩

theorem TreeMPPC.coeffsIn_mono {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    {lo lo' hi hi' : ℚ} (hlo : lo' ≤ lo) (hhi : hi ≤ hi')
    {I : TropIneq V} {τ : TreeMPPC useRes S I} (h : τ.CoeffsIn lo hi) :
    τ.CoeffsIn lo' hi' := by
  induction τ with
  | ax _ => exact ⟨poly_coeffsIn_mono hlo hhi h.1, poly_coeffsIn_mono hlo hhi h.2⟩
  | zero_le_zero => exact ⟨hlo.trans h.1, h.2.trans hhi⟩
  | weak _ => exact poly_coeffsIn_mono hlo hhi h
  | add _ _ ih₁ ih₂ =>
    exact ⟨poly_coeffsIn_mono hlo hhi h.1, poly_coeffsIn_mono hlo hhi h.2.1,
      ih₁ h.2.2.1, ih₂ h.2.2.2⟩
  | mulTerm _ _ ih =>
    exact ⟨fun q hq => let ⟨h1, h2⟩ := h.1 q hq; ⟨hlo.trans h1, h2.trans hhi⟩,
      poly_coeffsIn_mono hlo hhi h.2.1, poly_coeffsIn_mono hlo hhi h.2.2.1, ih h.2.2.2⟩
  | trans _ _ ih₁ ih₂ =>
    exact ⟨poly_coeffsIn_mono hlo hhi h.1, poly_coeffsIn_mono hlo hhi h.2.1,
      ih₁ h.2.2.1, ih₂ h.2.2.2⟩
  | res _ _ _ _ _ _ ih₁ ih₂ =>
    exact ⟨fun q hq => let ⟨h1, h2⟩ := h.1 q hq; ⟨hlo.trans h1, h2.trans hhi⟩,
      fun q hq => let ⟨h1, h2⟩ := h.2.1 q hq; ⟨hlo.trans h1, h2.trans hhi⟩,
      poly_coeffsIn_mono hlo hhi h.2.2.1, poly_coeffsIn_mono hlo hhi h.2.2.2.1,
      ih₁ h.2.2.2.2.1, ih₂ h.2.2.2.2.2⟩

@[simp] theorem TreeMPPC.coeffsIn_cast {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    {I J : TropIneq V} (heq : I = J) (τ : TreeMPPC useRes S I) {lo hi : ℚ} :
    (τ.cast heq).CoeffsIn lo hi ↔ τ.CoeffsIn lo hi := by
  subst heq; rfl

@[simp] theorem TreeMPPC.numNodes_cast {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    {I J : TropIneq V} (heq : I = J) (τ : TreeMPPC useRes S I) :
    (τ.cast heq).numNodes = τ.numNodes := by
  subst heq; rfl

@[simp] theorem TreeMPPC.totalTerms_cast {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    {I J : TropIneq V} (heq : I = J) (τ : TreeMPPC useRes S I) :
    (τ.cast heq).totalTerms = τ.totalTerms := by
  subst heq; rfl

@[simp] theorem TreeMPPC.maxDeg_cast {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    {I J : TropIneq V} (heq : I = J) (τ : TreeMPPC useRes S I) :
    (τ.cast heq).maxDeg = τ.maxDeg := by
  subst heq; rfl

private theorem list_sum_monomial_numTerms {V : Type*} (p : TropPoly V) :
    ∀ l : List (V →₀ ℕ), numTerms (l.map fun m => monomial m (p.coeff m)).sum ≤ l.length
  | [] => by simp [numTerms]
  | m :: ms => by
    classical
    simp only [List.map_cons, List.sum_cons, List.length_cons, numTerms]
    refine (Finset.card_le_card MvPolynomial.support_add).trans
      ((Finset.card_union_le _ _).trans ?_)
    have hm : (monomial m (p.coeff m)).support.card ≤ 1 :=
      card_support_monomial_le_one m (p.coeff m)
    have ih := list_sum_monomial_numTerms p ms
    simp only [numTerms_def] at ih
    exact Nat.add_le_add hm ih |>.trans (by omega)

private theorem list_sum_monomial_degTr {V : Type*} (p : TropPoly V) :
    ∀ l : List (V →₀ ℕ), (∀ m ∈ l, m ∈ p.support) →
      degTr (l.map fun m => monomial m (p.coeff m)).sum ≤ degTr p
  | [], _ => by simp [degTr]
  | m :: ms, hm => by
    simp only [List.map_cons, List.sum_cons, degTr]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
      exact MvPolynomial.le_totalDegree (hm m List.mem_cons_self)
    · exact list_sum_monomial_degTr p ms fun x hx => hm x (List.mem_cons_of_mem _ hx)

private theorem list_sum_monomial_coeffsIn {V : Type*} (p : TropPoly V) {lo hi : ℚ}
    (hp : ∀ m ∈ p.support, ∃ q : ℚ, p.coeff m = ofRat q ∧ lo ≤ q ∧ q ≤ hi) :
    ∀ l : List (V →₀ ℕ), (∀ m ∈ l, m ∈ p.support) →
      ∀ k ∈ (l.map fun m => monomial m (p.coeff m)).sum.support,
        ∃ q : ℚ, (l.map fun m => monomial m (p.coeff m)).sum.coeff k = ofRat q ∧
          lo ≤ q ∧ q ≤ hi
  | [], _, k, hk => by simp at hk
  | m :: ms, hm, k, hk => by
    classical
    simp only [List.map_cons, List.sum_cons] at hk ⊢
    refine add_coeff_bounds ?_ (list_sum_monomial_coeffsIn p hp ms fun x hx =>
        hm x (List.mem_cons_of_mem _ hx)) k hk
    intro d hd
    have hdm : d = m := Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hd)
    subst hdm
    simp only [MvPolynomial.coeff_monomial, ↓reduceIte]
    exact hp d (hm d List.mem_cons_self)

theorem treeTermLeSelf_bounds {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    (t : TropTerm V) {lo hi : ℚ} (hlo0 : lo ≤ 0) (hhi0 : 0 ≤ hi)
    (ht : ∀ q : ℚ, t.coeff = (q : WithTop ℚ) → lo ≤ q ∧ q ≤ hi) :
    (treeTermLeSelf (useRes := useRes) (S := S) t).numNodes = 2 ∧
    (treeTermLeSelf (useRes := useRes) (S := S) t).totalTerms ≤ 4 ∧
    (treeTermLeSelf (useRes := useRes) (S := S) t).maxDeg ≤ t.degTr ∧
    (treeTermLeSelf (useRes := useRes) (S := S) t).CoeffsIn lo hi := by
  classical
  unfold treeTermLeSelf
  simp only [TreeMPPC.numNodes_cast, TreeMPPC.totalTerms_cast, TreeMPPC.maxDeg_cast,
    TreeMPPC.coeffsIn_cast]
  have hc1 : ∀ m ∈ (t.toPoly * 1 : TropPoly V).support,
      ∃ q : ℚ, (t.toPoly * 1).coeff m = ofRat q ∧ lo ≤ q ∧ q ≤ hi := by
    intro m hm
    rw [mul_one, TropTerm.toPoly_def] at hm ⊢
    rw [MvPolynomial.coeff_monomial]
    have hdm : m = t.monom := Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hm)
    subst hdm
    have hne : t.coeff ≠ ⊤ := by
      intro htop; rw [htop] at hm; simp at hm
    obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.1 hne
    obtain ⟨h1, h2⟩ := ht q hq.symm
    exact ⟨q, by simp [← hq, ofRat_def], h1, h2⟩
  refine ⟨by simp [TreeMPPC.numNodes], ?_, ?_, ?_⟩
  · simp only [TreeMPPC.totalTerms, numTerms_def, mul_one]
    have hnt : t.toPoly.support.card ≤ 1 := by
      rw [TropTerm.toPoly_def]; exact card_support_monomial_le_one _ _
    omega
  · simp only [TreeMPPC.maxDeg, degTr_def, mul_one]
    have hd : t.toPoly.totalDegree ≤ t.degTr := by
      rw [TropTerm.toPoly_def]; exact MvPolynomial.totalDegree_monomial_le _ _
    omega
  · exact ⟨ht, hc1, hc1, ⟨hlo0, hhi0⟩⟩

theorem treeMonomialLeSelf_bounds {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    (c : TropVal) (m : V →₀ ℕ) {lo hi : ℚ} (hlo0 : lo ≤ 0) (hhi0 : 0 ≤ hi)
    (hc : ∀ q : ℚ, c = ofRat q → lo ≤ q ∧ q ≤ hi) :
    (treeMonomialLeSelf (useRes := useRes) (S := S) c m).numNodes = 2 ∧
    (treeMonomialLeSelf (useRes := useRes) (S := S) c m).totalTerms ≤ 4 ∧
    (treeMonomialLeSelf (useRes := useRes) (S := S) c m).maxDeg ≤ m.sum (fun _ e => e) ∧
    (treeMonomialLeSelf (useRes := useRes) (S := S) c m).CoeffsIn lo hi := by
  exact treeTermLeSelf_bounds (useRes := useRes) (S := S) ⟨c.untrop, m⟩ hlo0 hhi0
    (fun q hq => hc q (by rw [ofRat_def]; exact congrArg MinTropical.trop hq))

theorem treeListTermsLeSelf_bounds {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    (p : TropPoly V) {lo hi : ℚ} (hlo0 : lo ≤ 0) (hhi0 : 0 ≤ hi)
    (hp : ∀ m ∈ p.support, ∃ q : ℚ, p.coeff m = ofRat q ∧ lo ≤ q ∧ q ≤ hi) :
    ∀ l : List (V →₀ ℕ), (∀ m ∈ l, m ∈ p.support) →
      (treeListTermsLeSelf (useRes := useRes) (S := S) p l).numNodes ≤ 3 * l.length + 1 ∧
      (treeListTermsLeSelf (useRes := useRes) (S := S) p l).totalTerms ≤
        2 * l.length * l.length + 4 * l.length ∧
      (treeListTermsLeSelf (useRes := useRes) (S := S) p l).maxDeg ≤ degTr p ∧
      (treeListTermsLeSelf (useRes := useRes) (S := S) p l).CoeffsIn lo hi
  | [], _ => by
    simp only [treeListTermsLeSelf, TreeMPPC.numNodes, TreeMPPC.totalTerms, numTerms,
      TreeMPPC.maxDeg, degTr, TreeMPPC.CoeffsIn]
    exact ⟨by simp, by simp, by simp, fun m hm => by simp at hm⟩
  | m :: ms, hm => by
    rw [treeListTermsLeSelf]
    have hm_supp : m ∈ p.support := hm m List.mem_cons_self
    have hc_m : ∀ q : ℚ, p.coeff m = ofRat q → lo ≤ q ∧ q ≤ hi := by
      intro q hq
      obtain ⟨q', hq', h1, h2⟩ := hp m hm_supp
      rw [hq] at hq'
      have : q = q' := WithTop.coe_inj.1 (by simpa [ofRat_def] using hq')
      subst this; exact ⟨h1, h2⟩
    have ht_deg : m.sum (fun _ e => e) ≤ degTr p := MvPolynomial.le_totalDegree hm_supp
    obtain ⟨hN1, hT1, hD1, hC1⟩ :=
      treeMonomialLeSelf_bounds (useRes := useRes) (S := S) (p.coeff m) m hlo0 hhi0 hc_m
    obtain ⟨hN2, hT2, hD2, hC2⟩ :=
      treeListTermsLeSelf_bounds p hlo0 hhi0 hp ms fun x hx =>
        hm x (List.mem_cons_of_mem _ hx)
    have hsum_len := list_sum_monomial_numTerms p ms
    have hsum_deg := list_sum_monomial_degTr p ms fun x hx =>
      hm x (List.mem_cons_of_mem _ hx)
    have hsum_C := list_sum_monomial_coeffsIn p hp ms fun x hx =>
      hm x (List.mem_cons_of_mem _ hx)
    have hm_C : ∀ d ∈ (monomial m (p.coeff m) : TropPoly V).support,
        ∃ q : ℚ, (monomial m (p.coeff m) : TropPoly V).coeff d = ofRat q ∧ lo ≤ q ∧ q ≤ hi := by
      intro d hd
      have hdm : d = m := Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hd)
      subst hdm
      classical
      simp only [MvPolynomial.coeff_monomial, ↓reduceIte]
      exact hp d hm_supp
    have hm_num : numTerms (monomial m (p.coeff m) : TropPoly V) ≤ 1 := by
      rw [numTerms_def]; exact card_support_monomial_le_one _ _
    have hm_deg : degTr (monomial m (p.coeff m) : TropPoly V) ≤ degTr p :=
      (MvPolynomial.totalDegree_monomial_le _ _).trans ht_deg
    have hadd_num : numTerms (monomial m (p.coeff m) +
        (ms.map fun d => monomial d (p.coeff d)).sum) ≤ 1 + ms.length := by
      classical
      refine (Finset.card_le_card MvPolynomial.support_add).trans ?_
      refine (Finset.card_union_le _ _).trans ?_
      simp only [numTerms_def] at hm_num hsum_len
      exact Nat.add_le_add hm_num hsum_len
    have hadd_deg : degTr (monomial m (p.coeff m) +
        (ms.map fun d => monomial d (p.coeff d)).sum) ≤ degTr p :=
      (MvPolynomial.totalDegree_add _ _).trans (max_le hm_deg hsum_deg)
    have hadd_C : ∀ d ∈ (monomial m (p.coeff m) +
        (ms.map fun k => monomial k (p.coeff k)).sum).support,
        ∃ q : ℚ, (monomial m (p.coeff m) +
          (ms.map fun k => monomial k (p.coeff k)).sum).coeff d = ofRat q ∧
          lo ≤ q ∧ q ≤ hi :=
      add_coeff_bounds hm_C hsum_C
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [TreeMPPC.numNodes, List.length_cons]
      have h1 := Nat.add_le_add_right (Nat.add_le_add (le_of_eq hN1) hN2) 1
      exact h1.trans_eq (by ring)
    · simp only [TreeMPPC.totalTerms, List.length_cons]
      change numTerms (monomial m (p.coeff m) +
          (ms.map fun d => monomial d (p.coeff d)).sum) +
        numTerms (monomial m (p.coeff m) +
          (ms.map fun d => monomial d (p.coeff d)).sum) +
        (treeMonomialLeSelf (p.coeff m) m).totalTerms +
        (treeListTermsLeSelf p ms).totalTerms ≤
        2 * (ms.length + 1) * (ms.length + 1) + 4 * (ms.length + 1)
      nlinarith
    · simp only [TreeMPPC.maxDeg]
      exact max_le (max_le hadd_deg hadd_deg) (max_le (hD1.trans ht_deg) hD2)
    · simp only [TreeMPPC.CoeffsIn]
      exact ⟨hadd_C, hadd_C, hC1, hC2⟩

theorem treePolyLeSelf_bounds {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    (p : TropPoly V) {lo hi : ℚ} (hlo0 : lo ≤ 0) (hhi0 : 0 ≤ hi)
    (hp : ∀ m ∈ p.support, ∃ q : ℚ, p.coeff m = ofRat q ∧ lo ≤ q ∧ q ≤ hi) :
    (treePolyLeSelf (useRes := useRes) (S := S) p).numNodes ≤ 3 * numTerms p + 1 ∧
    (treePolyLeSelf (useRes := useRes) (S := S) p).totalTerms ≤
      2 * numTerms p * numTerms p + 4 * numTerms p ∧
    (treePolyLeSelf (useRes := useRes) (S := S) p).maxDeg ≤ degTr p ∧
    (treePolyLeSelf (useRes := useRes) (S := S) p).CoeffsIn lo hi := by
  classical
  unfold treePolyLeSelf
  simp only [TreeMPPC.numNodes_cast, TreeMPPC.totalTerms_cast, TreeMPPC.maxDeg_cast,
    TreeMPPC.coeffsIn_cast]
  have h := treeListTermsLeSelf_bounds (useRes := useRes) (S := S) p hlo0 hhi0 hp p.support.toList
    fun m hm => Finset.mem_toList.1 hm
  simpa [numTerms_def, Finset.length_toList] using h

end BoundedCoeffs

section MPPCAPI

@[simp] theorem TreeMPPC.toList_ax {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    {I : TropIneq V} (h : I ∈ S) :
    (TreeMPPC.ax (useRes := useRes) h).toList = [I] := rfl

@[simp] theorem TreeMPPC.toList_zero_le_zero {V : Type*} {useRes : Bool} {S : Set (TropIneq V)} :
    (TreeMPPC.zero_le_zero (V := V) (useRes := useRes) (S := S)).toList = [(1, 1)] := rfl

@[simp] theorem TreeMPPC.toList_weak {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    (p : TropPoly V) :
    (TreeMPPC.weak (useRes := useRes) (S := S) p).toList = [(p, 0)] := rfl

@[simp] theorem TreeMPPC.toList_add {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    {p₁ q₁ p₂ q₂ : TropPoly V}
    (τ₁ : TreeMPPC useRes S (p₁, q₁)) (τ₂ : TreeMPPC useRes S (p₂, q₂)) :
    (TreeMPPC.add τ₁ τ₂).toList = (p₁ + p₂, q₁ + q₂) :: (τ₁.toList ++ τ₂.toList) := rfl

@[simp] theorem TreeMPPC.toList_mulTerm {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    (t : TropTerm V) {p q : TropPoly V} (τ₁ : TreeMPPC useRes S (p, q)) :
    (TreeMPPC.mulTerm t τ₁).toList = (t.toPoly * p, t.toPoly * q) :: τ₁.toList := rfl

@[simp] theorem TreeMPPC.toList_trans {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    {p q r : TropPoly V}
    (τ₁ : TreeMPPC useRes S (p, q)) (τ₂ : TreeMPPC useRes S (q, r)) :
    (TreeMPPC.trans τ₁ τ₂).toList = (p, r) :: (τ₁.toList ++ τ₂.toList) := rfl

@[simp] theorem TreeMPPC.toList_res {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    (huse : useRes = true) (t₁ t₂ : TropTerm V) (p : TropPoly V)
    (τ₁ : TreeMPPC useRes S (t₁.toPoly + p, 1)) (τ₂ : TreeMPPC useRes S (t₂.toPoly + p, 1)) :
    (TreeMPPC.res huse t₁ t₂ p τ₁ τ₂).toList =
      ((t₁.mul t₂).toPoly + p, 1) :: (τ₁.toList ++ τ₂.toList) := rfl

@[simp] theorem TreeMPPC.toList_cast {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    {I J : TropIneq V} (h : I = J) (τ : TreeMPPC useRes S I) :
    (τ.cast h).toList = τ.toList := by subst h; rfl

@[simp] theorem TreeMPPC.numNodes_ax {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    {I : TropIneq V} (h : I ∈ S) :
    (TreeMPPC.ax (useRes := useRes) h).numNodes = 1 := rfl

@[simp] theorem TreeMPPC.numNodes_zero_le_zero {V : Type*} {useRes : Bool}
    {S : Set (TropIneq V)} :
    (TreeMPPC.zero_le_zero (V := V) (useRes := useRes) (S := S)).numNodes = 1 := rfl

@[simp] theorem TreeMPPC.numNodes_weak {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    (p : TropPoly V) :
    (TreeMPPC.weak (useRes := useRes) (S := S) p).numNodes = 1 := rfl

@[simp] theorem TreeMPPC.numNodes_add {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    {p₁ q₁ p₂ q₂ : TropPoly V}
    (τ₁ : TreeMPPC useRes S (p₁, q₁)) (τ₂ : TreeMPPC useRes S (p₂, q₂)) :
    (TreeMPPC.add τ₁ τ₂).numNodes = τ₁.numNodes + τ₂.numNodes + 1 := rfl

@[simp] theorem TreeMPPC.numNodes_mulTerm {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    (t : TropTerm V) {p q : TropPoly V} (τ₁ : TreeMPPC useRes S (p, q)) :
    (TreeMPPC.mulTerm t τ₁).numNodes = τ₁.numNodes + 1 := rfl

@[simp] theorem TreeMPPC.numNodes_trans {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    {p q r : TropPoly V}
    (τ₁ : TreeMPPC useRes S (p, q)) (τ₂ : TreeMPPC useRes S (q, r)) :
    (TreeMPPC.trans τ₁ τ₂).numNodes = τ₁.numNodes + τ₂.numNodes + 1 := rfl

@[simp] theorem TreeMPPC.numNodes_res {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    (huse : useRes = true) (t₁ t₂ : TropTerm V) (p : TropPoly V)
    (τ₁ : TreeMPPC useRes S (t₁.toPoly + p, 1)) (τ₂ : TreeMPPC useRes S (t₂.toPoly + p, 1)) :
    (TreeMPPC.res huse t₁ t₂ p τ₁ τ₂).numNodes = τ₁.numNodes + τ₂.numNodes + 1 := rfl

@[simp] theorem TreeMPPC.totalTerms_ax {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    {I : TropIneq V} (h : I ∈ S) :
    (TreeMPPC.ax (useRes := useRes) h).totalTerms = numTerms I.1 + numTerms I.2 := rfl

@[simp] theorem TreeMPPC.totalTerms_zero_le_zero {V : Type*} {useRes : Bool}
    {S : Set (TropIneq V)} :
    (TreeMPPC.zero_le_zero (V := V) (useRes := useRes) (S := S)).totalTerms = 2 := rfl

@[simp] theorem TreeMPPC.totalTerms_weak {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    (p : TropPoly V) :
    (TreeMPPC.weak (useRes := useRes) (S := S) p).totalTerms = numTerms p := rfl

@[simp] theorem TreeMPPC.totalTerms_add {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    {p₁ q₁ p₂ q₂ : TropPoly V}
    (τ₁ : TreeMPPC useRes S (p₁, q₁)) (τ₂ : TreeMPPC useRes S (p₂, q₂)) :
    (TreeMPPC.add τ₁ τ₂).totalTerms =
      numTerms (p₁ + p₂) + numTerms (q₁ + q₂) + τ₁.totalTerms + τ₂.totalTerms := rfl

@[simp] theorem TreeMPPC.totalTerms_mulTerm {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    (t : TropTerm V) {p q : TropPoly V} (τ₁ : TreeMPPC useRes S (p, q)) :
    (TreeMPPC.mulTerm t τ₁).totalTerms =
      numTerms (t.toPoly * p) + numTerms (t.toPoly * q) + τ₁.totalTerms := rfl

@[simp] theorem TreeMPPC.totalTerms_trans {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    {p q r : TropPoly V}
    (τ₁ : TreeMPPC useRes S (p, q)) (τ₂ : TreeMPPC useRes S (q, r)) :
    (TreeMPPC.trans τ₁ τ₂).totalTerms = numTerms p + numTerms r + τ₁.totalTerms + τ₂.totalTerms :=
  rfl

@[simp] theorem TreeMPPC.totalTerms_res {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    (huse : useRes = true) (t₁ t₂ : TropTerm V) (p : TropPoly V)
    (τ₁ : TreeMPPC useRes S (t₁.toPoly + p, 1)) (τ₂ : TreeMPPC useRes S (t₂.toPoly + p, 1)) :
    (TreeMPPC.res huse t₁ t₂ p τ₁ τ₂).totalTerms =
      numTerms ((t₁.mul t₂).toPoly + p) + numTerms (1 : TropPoly V) +
        τ₁.totalTerms + τ₂.totalTerms := rfl

@[simp] theorem TreeMPPC.maxDeg_ax {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    {I : TropIneq V} (h : I ∈ S) :
    (TreeMPPC.ax (useRes := useRes) h).maxDeg = max (degTr I.1) (degTr I.2) := rfl

@[simp] theorem TreeMPPC.maxDeg_zero_le_zero {V : Type*} {useRes : Bool}
    {S : Set (TropIneq V)} :
    (TreeMPPC.zero_le_zero (V := V) (useRes := useRes) (S := S)).maxDeg = 0 := rfl

@[simp] theorem TreeMPPC.maxDeg_weak {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    (p : TropPoly V) :
    (TreeMPPC.weak (useRes := useRes) (S := S) p).maxDeg = degTr p := rfl

@[simp] theorem TreeMPPC.maxDeg_add {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    {p₁ q₁ p₂ q₂ : TropPoly V}
    (τ₁ : TreeMPPC useRes S (p₁, q₁)) (τ₂ : TreeMPPC useRes S (p₂, q₂)) :
    (TreeMPPC.add τ₁ τ₂).maxDeg =
      max (max (degTr (p₁ + p₂)) (degTr (q₁ + q₂))) (max τ₁.maxDeg τ₂.maxDeg) := rfl

@[simp] theorem TreeMPPC.maxDeg_mulTerm {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    (t : TropTerm V) {p q : TropPoly V} (τ₁ : TreeMPPC useRes S (p, q)) :
    (TreeMPPC.mulTerm t τ₁).maxDeg =
      max (max t.degTr (max (degTr (t.toPoly * p)) (degTr (t.toPoly * q)))) τ₁.maxDeg := rfl

@[simp] theorem TreeMPPC.maxDeg_trans {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    {p q r : TropPoly V}
    (τ₁ : TreeMPPC useRes S (p, q)) (τ₂ : TreeMPPC useRes S (q, r)) :
    (TreeMPPC.trans τ₁ τ₂).maxDeg =
      max (max (degTr p) (degTr r)) (max τ₁.maxDeg τ₂.maxDeg) := rfl

@[simp] theorem TreeMPPC.maxDeg_res {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    (huse : useRes = true) (t₁ t₂ : TropTerm V) (p : TropPoly V)
    (τ₁ : TreeMPPC useRes S (t₁.toPoly + p, 1)) (τ₂ : TreeMPPC useRes S (t₂.toPoly + p, 1)) :
    (TreeMPPC.res huse t₁ t₂ p τ₁ τ₂).maxDeg =
      max (max (max t₁.degTr t₂.degTr)
        (max (degTr ((t₁.mul t₂).toPoly + p)) (degTr (1 : TropPoly V))))
        (max τ₁.maxDeg τ₂.maxDeg) := rfl

@[simp] theorem TreeMPPC.coeffsIn_ax {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    (lo hi : ℚ) {I : TropIneq V} (h : I ∈ S) :
    (TreeMPPC.ax (useRes := useRes) h).CoeffsIn lo hi ↔
      (∀ m ∈ I.1.support, ∃ q : ℚ, I.1.coeff m = ofRat q ∧ lo ≤ q ∧ q ≤ hi) ∧
      (∀ m ∈ I.2.support, ∃ q : ℚ, I.2.coeff m = ofRat q ∧ lo ≤ q ∧ q ≤ hi) := Iff.rfl

@[simp] theorem TreeMPPC.coeffsIn_zero_le_zero {V : Type*} {useRes : Bool}
    {S : Set (TropIneq V)} (lo hi : ℚ) :
    (TreeMPPC.zero_le_zero (V := V) (useRes := useRes) (S := S)).CoeffsIn lo hi ↔
      (lo ≤ 0 ∧ 0 ≤ hi) := Iff.rfl

@[simp] theorem TreeMPPC.coeffsIn_weak {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    (lo hi : ℚ) (p : TropPoly V) :
    (TreeMPPC.weak (useRes := useRes) (S := S) p).CoeffsIn lo hi ↔
      (∀ m ∈ p.support, ∃ q : ℚ, p.coeff m = ofRat q ∧ lo ≤ q ∧ q ≤ hi) := Iff.rfl

@[simp] theorem TreeMPPC.coeffsIn_add {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    (lo hi : ℚ) {p₁ q₁ p₂ q₂ : TropPoly V}
    (τ₁ : TreeMPPC useRes S (p₁, q₁)) (τ₂ : TreeMPPC useRes S (p₂, q₂)) :
    (TreeMPPC.add τ₁ τ₂).CoeffsIn lo hi ↔
      (∀ m ∈ (p₁ + p₂).support, ∃ q : ℚ, (p₁ + p₂).coeff m = ofRat q ∧ lo ≤ q ∧ q ≤ hi) ∧
      (∀ m ∈ (q₁ + q₂).support, ∃ q : ℚ, (q₁ + q₂).coeff m = ofRat q ∧ lo ≤ q ∧ q ≤ hi) ∧
      τ₁.CoeffsIn lo hi ∧ τ₂.CoeffsIn lo hi := Iff.rfl

@[simp] theorem TreeMPPC.coeffsIn_mulTerm {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    (lo hi : ℚ) (t : TropTerm V) {p q : TropPoly V} (τ₁ : TreeMPPC useRes S (p, q)) :
    (TreeMPPC.mulTerm t τ₁).CoeffsIn lo hi ↔
      (∀ q' : ℚ, t.coeff = (q' : WithTop ℚ) → lo ≤ q' ∧ q' ≤ hi) ∧
      (∀ m ∈ (t.toPoly * p).support,
        ∃ q' : ℚ, (t.toPoly * p).coeff m = ofRat q' ∧ lo ≤ q' ∧ q' ≤ hi) ∧
      (∀ m ∈ (t.toPoly * q).support,
        ∃ q' : ℚ, (t.toPoly * q).coeff m = ofRat q' ∧ lo ≤ q' ∧ q' ≤ hi) ∧
      τ₁.CoeffsIn lo hi := Iff.rfl

@[simp] theorem TreeMPPC.coeffsIn_trans {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    (lo hi : ℚ) {p q r : TropPoly V}
    (τ₁ : TreeMPPC useRes S (p, q)) (τ₂ : TreeMPPC useRes S (q, r)) :
    (TreeMPPC.trans τ₁ τ₂).CoeffsIn lo hi ↔
      (∀ m ∈ p.support, ∃ q : ℚ, p.coeff m = ofRat q ∧ lo ≤ q ∧ q ≤ hi) ∧
      (∀ m ∈ r.support, ∃ q : ℚ, r.coeff m = ofRat q ∧ lo ≤ q ∧ q ≤ hi) ∧
      τ₁.CoeffsIn lo hi ∧ τ₂.CoeffsIn lo hi := Iff.rfl

@[simp] theorem TreeMPPC.coeffsIn_res {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    (lo hi : ℚ) (huse : useRes = true) (t₁ t₂ : TropTerm V) (p : TropPoly V)
    (τ₁ : TreeMPPC useRes S (t₁.toPoly + p, 1)) (τ₂ : TreeMPPC useRes S (t₂.toPoly + p, 1)) :
    (TreeMPPC.res huse t₁ t₂ p τ₁ τ₂).CoeffsIn lo hi ↔
      (∀ q : ℚ, t₁.coeff = (q : WithTop ℚ) → lo ≤ q ∧ q ≤ hi) ∧
      (∀ q : ℚ, t₂.coeff = (q : WithTop ℚ) → lo ≤ q ∧ q ≤ hi) ∧
      (∀ m ∈ ((t₁.mul t₂).toPoly + p).support,
        ∃ q : ℚ, ((t₁.mul t₂).toPoly + p).coeff m = ofRat q ∧ lo ≤ q ∧ q ≤ hi) ∧
      (∀ m ∈ (1 : TropPoly V).support,
        ∃ q' : ℚ, (1 : TropPoly V).coeff m = ofRat q' ∧ lo ≤ q' ∧ q' ≤ hi) ∧
      τ₁.CoeffsIn lo hi ∧ τ₂.CoeffsIn lo hi := Iff.rfl

theorem bool01Eval_def {V : Type*} (σ : V → Bool) (l : Literal V) :
    bool01Eval σ l = ofRat (if Literal.eval σ l then 1 else 0) := rfl

theorem clauseToD_def {V : Type*} (c : Clause V) :
    clauseToD c = ((c.map fun l => X l.negate).sum, 1) := rfl

theorem clauseToI_def {V : Type*} (c : Clause V) :
    clauseToI c = (C (ofRat 1), (c.map fun l => X l).prod) := rfl

theorem treeTermLeSelf_toList_eq {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    (t : TropTerm V) :
    (treeTermLeSelf (useRes := useRes) (S := S) t).toList =
      [(t.toPoly * 1, t.toPoly * 1), (1, 1)] := by
  dsimp only [treeTermLeSelf]
  rw [TreeMPPC.toList_cast]
  rfl

theorem treeListTermsLeSelf_nil {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    (p : TropPoly V) :
    treeListTermsLeSelf (useRes := useRes) (S := S) p [] = TreeMPPC.weak (0 : TropPoly V) := rfl

theorem treeListTermsLeSelf_cons {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    (p : TropPoly V) (m : V →₀ ℕ) (ms : List (V →₀ ℕ)) :
    treeListTermsLeSelf (useRes := useRes) (S := S) p (m :: ms) =
      TreeMPPC.add (treeMonomialLeSelf (p.coeff m) m) (treeListTermsLeSelf p ms) := rfl

theorem treePolyLeSelf_toList_eq {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    (p : TropPoly V) :
    (treePolyLeSelf (useRes := useRes) (S := S) p).toList =
      (treeListTermsLeSelf (useRes := useRes) (S := S) p p.support.toList).toList := by
  dsimp only [treePolyLeSelf]
  rw [TreeMPPC.toList_cast]

theorem treeWeakenLeft_def {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    {p q : TropPoly V} (τ : TreeMPPC useRes S (p, q)) (r : TropPoly V) :
    treeWeakenLeft τ r = (TreeMPPC.add τ (TreeMPPC.weak r)).cast (by rw [add_zero q]) := rfl

theorem treeWeakenRight_def {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    {p q r : TropPoly V} (τ : TreeMPPC useRes S (p, q + r)) :
    treeWeakenRight τ = TreeMPPC.trans τ
      ((TreeMPPC.add (treePolyLeSelf q) (TreeMPPC.weak r)).cast (by rw [add_zero q])) := rfl

theorem treeSubstLeft_def {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    {p q h r : TropPoly V}
    (τ₁ : TreeMPPC useRes S (p + h, q)) (τ₂ : TreeMPPC useRes S (r, h)) :
    treeSubstLeft τ₁ τ₂ = TreeMPPC.trans (TreeMPPC.add (treePolyLeSelf p) τ₂) τ₁ := rfl

theorem treeSubstRight_def {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    {p q h r : TropPoly V}
    (τ₁ : TreeMPPC useRes S (p, q + h)) (τ₂ : TreeMPPC useRes S (h, r)) :
    treeSubstRight τ₁ τ₂ = TreeMPPC.trans τ₁ (TreeMPPC.add (treePolyLeSelf q) τ₂) := rfl

theorem treeSubstLeftFirst_def {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    {p q h r : TropPoly V}
    (τ₁ : TreeMPPC useRes S (h + p, q)) (τ₂ : TreeMPPC useRes S (r, h)) :
    treeSubstLeftFirst τ₁ τ₂ = TreeMPPC.trans (TreeMPPC.add τ₂ (treePolyLeSelf p)) τ₁ := rfl

theorem treeZeroLeVar_def {V : Type*} {useRes : Bool}
    {S : Set (TropIneq (Literal V))} (hbool : bool01Axioms V ⊆ S) (l : Literal V) :
    treeZeroLeVar (useRes := useRes) hbool l =
      treeWeakenRight (TreeMPPC.ax (hbool (mem_bool01Axioms_le_add l))) := rfl

theorem treeVarLeOne_def {V : Type*} {useRes : Bool}
    {S : Set (TropIneq (Literal V))} (hbool : bool01Axioms V ⊆ S) (l : Literal V) :
    treeVarLeOne (useRes := useRes) hbool l =
      TreeMPPC.trans
        ((TreeMPPC.mulTerm (TropTerm.var l)
          (treeZeroLeVar (useRes := useRes) hbool l.negate)).cast (treeVarLeOne_cast l))
        (TreeMPPC.ax (hbool (mem_bool01Axioms_mul_le l))) := rfl

end MPPCAPI

end Papers.lipics_stacs_2025_8
