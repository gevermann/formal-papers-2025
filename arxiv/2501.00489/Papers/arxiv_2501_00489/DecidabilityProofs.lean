module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Karniel, Michael Kaminski,
   "Many-Valued Modal Logic", arXiv:2501.00489, https://arxiv.org/abs/2501.00489, DOI:
   https://doi.org/10.4204/EPTCS.415.13. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00489.DecidabilityHelpers
import Mathlib.Data.List.OfFn

/-!
# Many-Valued Modal Logic: Linear Proof-Trace Enumeration for Modal Logics

Linear proof traces (`BaseStep`, `ModalStep`, `StructStep`, `ProofStep`, `evalStep`, `evalTrace`)
for `LogicDerivable L`, soundness (`evalTrace_sound`) and completeness (`evalTrace_complete`) of
trace checking against `LogicDerivable L (toTheoryList Th)`, and recursive enumerability
`rePred_logicDerivable_listSequent` for finite theories `Th`, formalized in Lean with standard
axioms.

## Main declarations

- `Papers.arxiv_2501_00489.BaseStep`, `Papers.arxiv_2501_00489.ModalStep`,
  `Papers.arxiv_2501_00489.StructStep`, `Papers.arxiv_2501_00489.ProofStep`: encodable
  proof-trace step constructors.
- `Papers.arxiv_2501_00489.evalStep`, `Papers.arxiv_2501_00489.evalTraceAux`,
  `Papers.arxiv_2501_00489.evalTrace`: deterministic trace evaluator.
- `Papers.arxiv_2501_00489.evalTrace_sound`,
  `Papers.arxiv_2501_00489.evalTrace_complete`: soundness and completeness of trace checking.
- `Papers.arxiv_2501_00489.rePred_logicDerivable_listSequent`: recursive enumerability of
  `LogicDerivable L` from finite theories.

## Source correspondence

- Section 2, Section 4, and Section 5, Corollary 25: first semi-decision procedure
  (recursive enumerability of derivable sequents from finite theories).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_00489

universe uV uC uP

section ProofTrace

/-- Base-rule steps in a proof trace (theory, extension axiom, ordinary, truth table). -/
inductive BaseStep {V : Type uV} (S : PropSignature.{uC, uV} V) (P : Type uP) :
    Type (max uC uP uV)
  | memTh (idx : ℕ) : BaseStep S P
  | memAx (tag : ℕ) (φ : Formula S P) (k : V) : BaseStep S P
  | ordinary (φ : Formula S P) (k : V) : BaseStep S P
  | table (c : S.Conn) (args : List (Formula S P)) (ks : List V) : BaseStep S P

/-- Modal and shift steps in a proof trace. -/
inductive ModalStep {V : Type uV} (S : PropSignature.{uC, uV} V) (P : Type uP) :
    Type (max uC uP uV)
  | mvk1 (φ : Formula S P) (k : V) (Γ : List (LabelledFormula S P)) (i : ℕ) : ModalStep S P
  | mvk2 (φ : Formula S P) (k : V) (Γ : List (LabelledFormula S P)) (i : ℕ) : ModalStep S P
  | leftShift (φ : Formula S P) (k : V) (i : ℕ) : ModalStep S P
  | rightShift (φ : Formula S P) (k₁ k₂ : V) (i : ℕ) : ModalStep S P

/-- Structural and cut/resolution steps in a proof trace. -/
inductive StructStep {V : Type uV} (S : PropSignature.{uC, uV} V) (P : Type uP) :
    Type (max uC uP uV)
  | leftWeakening (lf : LabelledFormula S P) (i : ℕ) : StructStep S P
  | rightWeakening (lf : LabelledFormula S P) (i : ℕ) : StructStep S P
  | cut (lf : LabelledFormula S P) (i j : ℕ) : StructStep S P
  | resolution (φ : Formula S P) (k₁ k₂ : V) (i j : ℕ) : StructStep S P
  | castSeq (s : ListSequent S P) (i : ℕ) : StructStep S P

/-- A step in a linear proof trace for `LogicDerivable L`. -/
inductive ProofStep {V : Type uV} (S : PropSignature.{uC, uV} V) (P : Type uP) :
    Type (max uC uP uV)
  | base (b : BaseStep S P) : ProofStep S P
  | modal (m : ModalStep S P) : ProofStep S P
  | struct (s : StructStep S P) : ProofStep S P

/-- Equivalence coding `BaseStep S P` as a nested sum-product type. -/
def baseStepEquiv {V : Type uV} (S : PropSignature.{uC, uV} V) (P : Type uP) :
    BaseStep S P ≃
      ℕ ⊕ (ℕ × Formula S P × V) ⊕ (Formula S P × V) ⊕ (S.Conn × List (Formula S P) × List V) where
  toFun
    | .memTh idx => .inl idx
    | .memAx tag φ k => .inr (.inl (tag, φ, k))
    | .ordinary φ k => .inr (.inr (.inl (φ, k)))
    | .table c args ks => .inr (.inr (.inr (c, args, ks)))
  invFun
    | .inl idx => .memTh idx
    | .inr (.inl (tag, φ, k)) => .memAx tag φ k
    | .inr (.inr (.inl (φ, k))) => .ordinary φ k
    | .inr (.inr (.inr (c, args, ks))) => .table c args ks
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | _ | _ <;> rfl

/-- Equivalence coding `ModalStep S P` as a nested sum-product type. -/
def modalStepEquiv {V : Type uV} (S : PropSignature.{uC, uV} V) (P : Type uP) :
    ModalStep S P ≃
      (Formula S P × V × List (LabelledFormula S P) × ℕ) ⊕
      (Formula S P × V × List (LabelledFormula S P) × ℕ) ⊕
      (Formula S P × V × ℕ) ⊕ (Formula S P × V × V × ℕ) where
  toFun
    | .mvk1 φ k Γ i => .inl (φ, k, Γ, i)
    | .mvk2 φ k Γ i => .inr (.inl (φ, k, Γ, i))
    | .leftShift φ k i => .inr (.inr (.inl (φ, k, i)))
    | .rightShift φ k₁ k₂ i => .inr (.inr (.inr (φ, k₁, k₂, i)))
  invFun
    | .inl (φ, k, Γ, i) => .mvk1 φ k Γ i
    | .inr (.inl (φ, k, Γ, i)) => .mvk2 φ k Γ i
    | .inr (.inr (.inl (φ, k, i))) => .leftShift φ k i
    | .inr (.inr (.inr (φ, k₁, k₂, i))) => .rightShift φ k₁ k₂ i
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | _ | _ <;> rfl

/-- Equivalence coding `StructStep S P` as a nested sum-product type. -/
def structStepEquiv {V : Type uV} (S : PropSignature.{uC, uV} V) (P : Type uP) :
    StructStep S P ≃
      (LabelledFormula S P × ℕ) ⊕ (LabelledFormula S P × ℕ) ⊕
      (LabelledFormula S P × ℕ × ℕ) ⊕ (Formula S P × V × V × ℕ × ℕ) ⊕
      (ListSequent S P × ℕ) where
  toFun
    | .leftWeakening lf i => .inl (lf, i)
    | .rightWeakening lf i => .inr (.inl (lf, i))
    | .cut lf i j => .inr (.inr (.inl (lf, i, j)))
    | .resolution φ k₁ k₂ i j => .inr (.inr (.inr (.inl (φ, k₁, k₂, i, j))))
    | .castSeq s i => .inr (.inr (.inr (.inr (s, i))))
  invFun
    | .inl (lf, i) => .leftWeakening lf i
    | .inr (.inl (lf, i)) => .rightWeakening lf i
    | .inr (.inr (.inl (lf, i, j))) => .cut lf i j
    | .inr (.inr (.inr (.inl (φ, k₁, k₂, i, j)))) => .resolution φ k₁ k₂ i j
    | .inr (.inr (.inr (.inr (s, i)))) => .castSeq s i
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | _ | _ | _ <;> rfl

/-- Equivalence coding `ProofStep S P` as a sum of step constructors. -/
def proofStepEquiv {V : Type uV} (S : PropSignature.{uC, uV} V) (P : Type uP) :
    ProofStep S P ≃ BaseStep S P ⊕ ModalStep S P ⊕ StructStep S P where
  toFun
    | .base b => .inl b
    | .modal m => .inr (.inl m)
    | .struct s => .inr (.inr s)
  invFun
    | .inl b => .base b
    | .inr (.inl m) => .modal m
    | .inr (.inr s) => .struct s
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | _ <;> rfl

@[instance_reducible]
instance instPrimcodableBaseStep {V : Type} {S : PropSignature.{0, 0} V} {P : Type}
    [Primcodable V] [Primcodable S.Conn] [Primcodable (Formula S P)] :
    Primcodable (BaseStep S P) :=
  Primcodable.ofEquiv _ (baseStepEquiv S P)

@[instance_reducible]
instance instPrimcodableModalStep {V : Type} {S : PropSignature.{0, 0} V} {P : Type}
    [Primcodable V] [Primcodable (Formula S P)] :
    Primcodable (ModalStep S P) :=
  Primcodable.ofEquiv _ (modalStepEquiv S P)

@[instance_reducible]
instance instPrimcodableStructStep {V : Type} {S : PropSignature.{0, 0} V} {P : Type}
    [Primcodable V] [Primcodable (Formula S P)] :
    Primcodable (StructStep S P) :=
  Primcodable.ofEquiv _ (structStepEquiv S P)

@[instance_reducible]
instance instPrimcodableProofStep {V : Type} {S : PropSignature.{0, 0} V} {P : Type}
    [Primcodable V] [Primcodable S.Conn] [Primcodable (Formula S P)] :
    Primcodable (ProofStep S P) :=
  Primcodable.ofEquiv _ (proofStepEquiv S P)

section EvalTrace

variable {V : Type uV} [LinearOrder V] [BoundedOrder V]
variable {S : PropSignature.{uC, uV} V} {P : Type uP}

/-- Shift every trace index inside a `ProofStep` by `offset`. -/
def shiftStep (offset : ℕ) : ProofStep S P → ProofStep S P
  | .base b => .base b
  | .modal (.mvk1 φ k Γ i) => .modal (.mvk1 φ k Γ (i + offset))
  | .modal (.mvk2 φ k Γ i) => .modal (.mvk2 φ k Γ (i + offset))
  | .modal (.leftShift φ k i) => .modal (.leftShift φ k (i + offset))
  | .modal (.rightShift φ k₁ k₂ i) => .modal (.rightShift φ k₁ k₂ (i + offset))
  | .struct (.leftWeakening lf i) => .struct (.leftWeakening lf (i + offset))
  | .struct (.rightWeakening lf i) => .struct (.rightWeakening lf (i + offset))
  | .struct (.cut lf i j) => .struct (.cut lf (i + offset) (j + offset))
  | .struct (.resolution φ k₁ k₂ i j) => .struct (.resolution φ k₁ k₂ (i + offset) (j + offset))
  | .struct (.castSeq s i) => .struct (.castSeq s (i + offset))

/-- Evaluate a base proof step. -/
def evalBaseStep (vs : List V) (L : LogicKind) (Th : List (ListSequent S P)) :
    BaseStep S P → Option (ListSequent S P)
  | .memTh idx => Th[idx]?
  | .memAx tag φ k => listExtAxiom vs L tag φ k
  | .ordinary φ k => some ⟨[(φ, k)], [(φ, k)]⟩
  | .table c args ks =>
    if args.length = S.arity c ∧ ks.length = S.arity c then
      (formulaConnOfList S c args).bind fun φ ↦
        (evalTableList S c ks).map fun v ↦ ⟨args.zip ks, [(φ, v)]⟩
    else none

/-- Evaluate a modal or shift proof step against history `acc`. -/
def evalModalStep [DecidableEq S.Conn] [DecidableEq P]
    (vs : List V) (acc : List (ListSequent S P)) : ModalStep S P → Option (ListSequent S P)
  | .mvk1 φ k Γ i =>
    acc[i]?.bind fun pre ↦
      if k ≠ ⊤ ∧ listSeqEq pre ⟨[(φ, k)], listCrossSet vs Γ⟩ = true then
        some ⟨(.box φ, k) :: Γ, []⟩
      else none
  | .mvk2 φ k Γ i =>
    acc[i]?.bind fun pre ↦
      if k ≠ ⊥ ∧ listSeqEq pre ⟨[(φ, k)], listCrossSet vs Γ⟩ = true then
        some ⟨(.dia φ, k) :: Γ, []⟩
      else none
  | .leftShift φ k i =>
    acc[i]?.bind fun pre ↦
      if (φ, k) ∈ pre.antecedent then
        some ⟨pre.antecedent.filter (· ≠ (φ, k)),
          pre.succedent ++ listLabelSlice φ (listComplSingleton vs k)⟩
      else none
  | .rightShift φ k₁ k₂ i =>
    acc[i]?.bind fun pre ↦
      if k₁ ≠ k₂ ∧ (φ, k₁) ∈ pre.succedent then
        some ⟨(φ, k₂) :: pre.antecedent, pre.succedent.filter (· ≠ (φ, k₁))⟩
      else none

/-- Evaluate a structural proof step against history `acc`. -/
def evalStructStep [DecidableEq S.Conn] [DecidableEq P] [DecidableEq V]
    (acc : List (ListSequent S P)) : StructStep S P → Option (ListSequent S P)
  | .leftWeakening lf i => acc[i]?.map fun pre ↦ ⟨lf :: pre.antecedent, pre.succedent⟩
  | .rightWeakening lf i => acc[i]?.map fun pre ↦ ⟨pre.antecedent, lf :: pre.succedent⟩
  | .cut lf i j =>
    acc[i]?.bind fun p₁ ↦
      acc[j]?.map fun p₂ ↦
        ⟨p₁.antecedent ++ p₂.antecedent.filter (· ≠ lf),
          p₁.succedent.filter (· ≠ lf) ++ p₂.succedent⟩
  | .resolution φ k₁ k₂ i j =>
    acc[i]?.bind fun p₁ ↦
      acc[j]?.bind fun p₂ ↦
        if k₁ ≠ k₂ then
          some ⟨p₁.antecedent ++ p₂.antecedent,
            p₁.succedent.filter (· ≠ (φ, k₁)) ++ p₂.succedent.filter (· ≠ (φ, k₂))⟩
        else none
  | .castSeq s i =>
    acc[i]?.bind fun pre ↦ if listSeqEq pre s = true then some s else none

/-- Evaluate a `ProofStep S P` against history `acc`. -/
def evalStep [DecidableEq S.Conn] [DecidableEq P]
    (vs : List V) (L : LogicKind) (Th : List (ListSequent S P))
    (acc : List (ListSequent S P)) : ProofStep S P → Option (ListSequent S P)
  | .base b => evalBaseStep vs L Th b
  | .modal m => evalModalStep vs acc m
  | .struct s => evalStructStep acc s

/-- Single-step trace accumulator appending each derived `ListSequent` to the trace history. -/
def stepTrace [DecidableEq S.Conn] [DecidableEq P]
    (vs : List V) (L : LogicKind) (Th : List (ListSequent S P))
    (acc : Option (List (ListSequent S P))) (st : ProofStep S P) :
    Option (List (ListSequent S P)) :=
  acc.bind fun l ↦ (evalStep vs L Th l st).map fun s ↦ l ++ [s]

/-- Execute a proof trace starting from the empty history, returning all derived sequents. -/
def evalTraceAux [DecidableEq S.Conn] [DecidableEq P]
    (vs : List V) (L : LogicKind) (Th : List (ListSequent S P))
    (tr : List (ProofStep S P)) : Option (List (ListSequent S P)) :=
  tr.foldl (stepTrace vs L Th) (some [])

/-- Final sequent produced by a valid proof trace `tr`. -/
def evalTrace [DecidableEq S.Conn] [DecidableEq P]
    (vs : List V) (L : LogicKind) (Th : List (ListSequent S P))
    (tr : List (ProofStep S P)) : Option (ListSequent S P) :=
  (evalTraceAux vs L Th tr).bind List.getLast?

private theorem evalStep_shiftStep [DecidableEq S.Conn] [DecidableEq P]
    (vs : List V) (L : LogicKind) (Th : List (ListSequent S P))
    (l₁ l₀ : List (ListSequent S P)) (st : ProofStep S P) :
    evalStep vs L Th (l₁ ++ l₀) (shiftStep l₁.length st) = evalStep vs L Th l₀ st := by
  have hget : ∀ i : ℕ, (l₁ ++ l₀)[i + l₁.length]? = l₀[i]? := fun i ↦ by
    rw [List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel_right]
  rcases st with b | m | s
  · rfl
  · cases m <;> simp only [shiftStep, evalStep, evalModalStep, hget]
  · cases s <;> simp only [shiftStep, evalStep, evalStructStep, hget]

private theorem foldl_stepTrace_none [DecidableEq S.Conn] [DecidableEq P]
    (vs : List V) (L : LogicKind) (Th : List (ListSequent S P))
    (tr : List (ProofStep S P)) :
    tr.foldl (stepTrace vs L Th) none = none := by
  induction tr with
  | nil => rfl
  | cons _ tr ih => simp only [List.foldl_cons, stepTrace, Option.bind_none, ih]

private theorem evalTraceAux_append_shift [DecidableEq S.Conn] [DecidableEq P]
    (vs : List V) (L : LogicKind) (Th : List (ListSequent S P))
    (tr₁ tr₂ : List (ProofStep S P)) {l₁ l₂ : List (ListSequent S P)}
    (h₁ : evalTraceAux vs L Th tr₁ = some l₁)
    (h₂ : evalTraceAux vs L Th tr₂ = some l₂) :
    evalTraceAux vs L Th (tr₁ ++ tr₂.map (shiftStep l₁.length)) = some (l₁ ++ l₂) := by
  have hgen : ∀ (tr : List (ProofStep S P)) (l₀ res : List (ListSequent S P)),
      tr.foldl (stepTrace vs L Th) (some l₀) = some res →
      (tr.map (shiftStep l₁.length)).foldl (stepTrace vs L Th) (some (l₁ ++ l₀)) =
        some (l₁ ++ res) := by
    intro tr
    induction tr with
    | nil =>
      intro l₀ res h; simp only [List.foldl_nil, Option.some.injEq] at h; simp [h]
    | cons st tr ih =>
      intro l₀ res h
      simp only [List.map_cons, List.foldl_cons, stepTrace, Option.bind_some] at h ⊢
      cases hev : evalStep vs L Th l₀ st with
      | none => rw [hev] at h; simp [foldl_stepTrace_none] at h
      | some s =>
        simp only [hev, Option.map_some] at h
        simp only [evalStep_shiftStep, hev, Option.map_some, List.append_assoc]
        exact ih (l₀ ++ [s]) res h
  rw [evalTraceAux, List.foldl_append, ← evalTraceAux, h₁]
  simpa using hgen tr₂ [] l₂ (by simpa [evalTraceAux] using h₂)

end EvalTrace

section TraceSoundnessAndCompleteness

variable {V : Type uV} [LinearOrder V] [Fintype V] [BoundedOrder V]
variable {S : PropSignature.{uC, uV} V} {P : Type uP}

private theorem evalStep_sound [DecidableEq S.Conn] [DecidableEq P]
    {vs : List V} (hvs : ∀ v : V, v ∈ vs)
    {L : LogicKind} {Th : List (ListSequent S P)}
    {acc : List (ListSequent S P)}
    (hacc : ∀ s ∈ acc, LogicDerivable L (toTheoryList Th) s.toSequent)
    {st : ProofStep S P} {s : ListSequent S P}
    (hev : evalStep vs L Th acc st = some s) :
    LogicDerivable L (toTheoryList Th) s.toSequent := by
  rcases st with b | m | st'
  · cases b with
    | memTh idx => exact .mem_th ⟨s, List.mem_of_getElem? hev, rfl⟩
    | memAx tag φ k => exact .mem_ax (listExtAxiom_sound hvs hev)
    | ordinary φ k =>
      simp only [evalStep, evalBaseStep, Option.some.injEq] at hev; subst hev
      exact (Derivable.ordinary φ k).cast (by ext; simp) (by ext; simp)
    | table c args ks =>
      dsimp only [evalStep, evalBaseStep] at hev
      split_ifs at hev with hlen
      cases hconn : formulaConnOfList S c args with
      | none => rw [hconn] at hev; cases hev
      | some φ =>
        cases htab : evalTableList S c ks with
        | none => rw [hconn, htab] at hev; cases hev
        | some v =>
          rw [hconn, htab] at hev
          simp only [Option.bind_some, Option.map_some, Option.some.injEq] at hev; subst hev
          obtain ⟨ha, rfl⟩ := formulaConnOfList_eq_some_iff.mp hconn
          obtain ⟨hk, hv⟩ := evalTableList_eq_some_iff.mp htab; subst hv
          refine (Derivable.table c (fun i ↦ args[i.1]'(Nat.lt_of_lt_of_eq i.2 ha.symm))
            (fun i ↦ ks[i.1]'(Nat.lt_of_lt_of_eq i.2 hk.symm))).cast ?_ (by ext; simp)
          ext ⟨ψ, w⟩
          simp only [Set.mem_range, ListSequent.antecedent_toSequent, Set.mem_ofPred_eq,
            List.mem_iff_getElem, List.length_zip, ha, hk, min_self]
          constructor
          · rintro ⟨i, hi⟩; refine ⟨i.1, i.2, ?_⟩; rw [List.getElem_zip]; exact hi
          · rintro ⟨j, hj, hmem⟩; rw [List.getElem_zip] at hmem; exact ⟨⟨j, hj⟩, hmem⟩
  · cases m with
    | mvk1 φ k Γ i =>
      dsimp only [evalStep, evalModalStep] at hev
      cases hpre : acc[i]? with
      | none => rw [hpre] at hev; cases hev
      | some pre =>
        rw [hpre] at hev; dsimp only [Option.bind_some] at hev
        split_ifs at hev with hcond; simp only [Option.some.injEq] at hev; subst hev
        have hseq := listSeqEq_iff.mp hcond.2
        have hd' : LogicDerivable L (toTheoryList Th)
            ⟨{(φ, k)}, Set.finite_singleton _, crossSet {lf | lf ∈ Γ},
              crossSet_finite Γ.finite_toSet⟩ :=
          (hacc pre (List.mem_of_getElem? hpre)).cast (by rw [hseq]; ext x; simp)
            (by rw [hseq]; simp [setOf_listCrossSet hvs])
        exact (Derivable.mvk1 Γ.finite_toSet hcond.1 hd').cast (by ext; simp) (by ext; simp)
    | mvk2 φ k Γ i =>
      dsimp only [evalStep, evalModalStep] at hev
      cases hpre : acc[i]? with
      | none => rw [hpre] at hev; cases hev
      | some pre =>
        rw [hpre] at hev; dsimp only [Option.bind_some] at hev
        split_ifs at hev with hcond; simp only [Option.some.injEq] at hev; subst hev
        have hseq := listSeqEq_iff.mp hcond.2
        have hd' : LogicDerivable L (toTheoryList Th)
            ⟨{(φ, k)}, Set.finite_singleton _, crossSet {lf | lf ∈ Γ},
              crossSet_finite Γ.finite_toSet⟩ :=
          (hacc pre (List.mem_of_getElem? hpre)).cast (by rw [hseq]; ext x; simp)
            (by rw [hseq]; simp [setOf_listCrossSet hvs])
        exact (Derivable.mvk2 Γ.finite_toSet hcond.1 hd').cast (by ext; simp) (by ext; simp)
    | leftShift φ k i =>
      dsimp only [evalStep, evalModalStep] at hev
      cases hpre : acc[i]? with
      | none => rw [hpre] at hev; cases hev
      | some pre =>
        rw [hpre] at hev; dsimp only [Option.bind_some] at hev
        split_ifs at hev with hmem; simp only [Option.some.injEq] at hev; subst hev
        have hd := hacc pre (List.mem_of_getElem? hpre)
        have hsub : insert (φ, k) {lf | lf ∈ pre.antecedent.filter (· ≠ (φ, k))} =
            pre.toSequent.antecedent := by
          ext x
          simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, List.mem_filter,
            decide_eq_true_eq, ListSequent.antecedent_toSequent]
          constructor
          · rintro (rfl | ⟨hx, _⟩); · exact hmem
            exact hx
          · intro hx; by_cases he : x = (φ, k)
            · exact Or.inl he
            · exact Or.inr ⟨hx, he⟩
        refine (Derivable.leftShift (pre.antecedent.filter (· ≠ (φ, k))).finite_toSet
          pre.succedent.finite_toSet φ k (hd.cast hsub.symm rfl)).cast rfl ?_
        ext x
        simp only [List.mem_append, mem_listLabelSlice_iff, mem_listComplSingleton_iff, hvs,
          ListSequent.succedent_toSequent, Set.mem_ofPred_eq, Set.mem_union,
          mem_labelSlice_iff, mem_complSingleton_iff, true_and]
    | rightShift φ k₁ k₂ i =>
      dsimp only [evalStep, evalModalStep] at hev
      cases hpre : acc[i]? with
      | none => rw [hpre] at hev; cases hev
      | some pre =>
        rw [hpre] at hev; dsimp only [Option.bind_some] at hev
        split_ifs at hev with hcond; simp only [Option.some.injEq] at hev; subst hev
        have hd := hacc pre (List.mem_of_getElem? hpre)
        have hsub : insert (φ, k₁) {lf | lf ∈ pre.succedent.filter (· ≠ (φ, k₁))} =
            pre.toSequent.succedent := by
          ext x
          simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, List.mem_filter,
            decide_eq_true_eq, ListSequent.succedent_toSequent]
          constructor
          · rintro (rfl | ⟨hx, _⟩); · exact hcond.2
            exact hx
          · intro hx; by_cases he : x = (φ, k₁)
            · exact Or.inl he
            · exact Or.inr ⟨hx, he⟩
        exact (Derivable.rightShift pre.antecedent.finite_toSet
          (pre.succedent.filter (· ≠ (φ, k₁))).finite_toSet φ hcond.1
          (hd.cast rfl hsub.symm)).cast (by ext x; simp) rfl
  · cases st' with
    | leftWeakening lf i =>
      dsimp only [evalStep, evalStructStep] at hev
      cases hpre : acc[i]? with
      | none => rw [hpre] at hev; cases hev
      | some pre =>
        rw [hpre] at hev; simp only [Option.map_some, Option.some.injEq] at hev; subst hev
        exact (Derivable.leftWeakening pre.antecedent.finite_toSet pre.succedent.finite_toSet lf
          (hacc pre (List.mem_of_getElem? hpre))).cast (by ext x; simp) rfl
    | rightWeakening lf i =>
      dsimp only [evalStep, evalStructStep] at hev
      cases hpre : acc[i]? with
      | none => rw [hpre] at hev; cases hev
      | some pre =>
        rw [hpre] at hev; simp only [Option.map_some, Option.some.injEq] at hev; subst hev
        exact (Derivable.rightWeakening pre.antecedent.finite_toSet pre.succedent.finite_toSet lf
          (hacc pre (List.mem_of_getElem? hpre))).cast rfl (by ext x; simp)
    | cut lf i j =>
      dsimp only [evalStep, evalStructStep] at hev
      cases hp₁ : acc[i]? with
      | none => rw [hp₁] at hev; cases hev
      | some p₁ =>
        cases hp₂ : acc[j]? with
        | none => rw [hp₁, hp₂] at hev; cases hev
        | some p₂ =>
          rw [hp₁, hp₂] at hev
          simp only [Option.bind_some, Option.map_some, Option.some.injEq] at hev
          subst hev
          exact (Derivable.cut_seq lf (hacc p₁ (List.mem_of_getElem? hp₁))
            (hacc p₂ (List.mem_of_getElem? hp₂))).cast
            (by ext x; simp [List.mem_filter]) (by ext x; simp [List.mem_filter])
    | resolution φ k₁ k₂ i j =>
      dsimp only [evalStep, evalStructStep] at hev
      cases hp₁ : acc[i]? with
      | none => rw [hp₁] at hev; cases hev
      | some p₁ =>
        cases hp₂ : acc[j]? with
        | none => rw [hp₁, hp₂] at hev; cases hev
        | some p₂ =>
          rw [hp₁, hp₂] at hev; dsimp only [Option.bind_some] at hev
          split_ifs at hev with hk; simp only [Option.some.injEq] at hev; subst hev
          exact (Derivable.resolution_seq φ hk (hacc p₁ (List.mem_of_getElem? hp₁))
            (hacc p₂ (List.mem_of_getElem? hp₂))).cast
            (by ext x; simp) (by ext x; simp [List.mem_filter])
    | castSeq s' i =>
      dsimp only [evalStep, evalStructStep] at hev
      cases hpre : acc[i]? with
      | none => rw [hpre] at hev; cases hev
      | some pre =>
        rw [hpre] at hev; dsimp only [Option.bind_some] at hev
        split_ifs at hev with hcond; simp only [Option.some.injEq] at hev; subst hev
        exact (hacc pre (List.mem_of_getElem? hpre)).cast
          (congrArg Sequent.antecedent (listSeqEq_iff.mp hcond))
          (congrArg Sequent.succedent (listSeqEq_iff.mp hcond))

private theorem foldl_stepTrace_sound [DecidableEq S.Conn] [DecidableEq P]
    {vs : List V} (hvs : ∀ v : V, v ∈ vs)
    {L : LogicKind} {Th : List (ListSequent S P)} :
    ∀ (tr : List (ProofStep S P)) (l₀ res : List (ListSequent S P)),
      (∀ s ∈ l₀, LogicDerivable L (toTheoryList Th) s.toSequent) →
      tr.foldl (stepTrace vs L Th) (some l₀) = some res →
      ∀ s ∈ res, LogicDerivable L (toTheoryList Th) s.toSequent
  | [], _, _, hl₀, h => by simp only [List.foldl_nil, Option.some.injEq] at h; exact h ▸ hl₀
  | st :: tr, l₀, res, hl₀, h => by
    simp only [List.foldl_cons, stepTrace, Option.bind_some] at h
    cases hev : evalStep vs L Th l₀ st with
    | none => rw [hev] at h; simp [foldl_stepTrace_none] at h
    | some s =>
      simp only [hev, Option.map_some] at h
      refine foldl_stepTrace_sound hvs tr (l₀ ++ [s]) res ?_ h
      rintro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hl₀ x hx
      · simp only [List.mem_singleton] at hx; subst hx; exact evalStep_sound hvs hl₀ hev

theorem evalTrace_sound [DecidableEq S.Conn] [DecidableEq P]
    {vs : List V} (hvs : ∀ v : V, v ∈ vs)
    {L : LogicKind} {Th : List (ListSequent S P)} {tr : List (ProofStep S P)}
    {s : ListSequent S P} (h : evalTrace vs L Th tr = some s) :
    LogicDerivable L (toTheoryList Th) s.toSequent := by
  dsimp only [evalTrace] at h
  cases haux : evalTraceAux vs L Th tr with
  | none => rw [haux] at h; cases h
  | some l =>
    rw [haux] at h
    exact foldl_stepTrace_sound hvs tr [] l (fun _ hm ↦ False.elim (List.not_mem_nil hm)) haux s
      (List.mem_of_getLast? h)

omit [Fintype V] in
private theorem weakenSeq_trace [DecidableEq S.Conn] [DecidableEq P]
    {vs : List V} (L : LogicKind) (Th : List (ListSequent S P))
    {tr : List (ProofStep S P)} {l : List (ListSequent S P)} {p : ListSequent S P}
    {Γ Δ : Set (LabelledFormula S P)}
    (htr : evalTraceAux vs L Th tr = some l) (hlast : l.getLast? = some p)
    (hΓ : p.toSequent.antecedent ⊆ Γ) (hΔ : p.toSequent.succedent ⊆ Δ)
    (hΓfin : Γ.Finite) (hΔfin : Δ.Finite) :
    ∃ (tr' : List (ProofStep S P)) (l' : List (ListSequent S P)) (q : ListSequent S P),
      evalTraceAux vs L Th tr' = some l' ∧ l'.getLast? = some q ∧
        q.toSequent = ⟨Γ, hΓfin, Δ, hΔfin⟩ := by
  obtain ⟨ΓL, hΓL⟩ := exists_list_of_finite hΓfin
  obtain ⟨ΔL, hΔL⟩ := exists_list_of_finite hΔfin
  have haddL : ∀ (as : List (LabelledFormula S P)) tr₀ l₀ p₀,
      evalTraceAux vs L Th tr₀ = some l₀ → l₀.getLast? = some p₀ →
      ∃ tr₁ l₁ p₁, evalTraceAux vs L Th tr₁ = some l₁ ∧ l₁.getLast? = some p₁ ∧
        p₁.toSequent.antecedent = ({x | x ∈ as} : Set _) ∪ p₀.toSequent.antecedent ∧
        p₁.toSequent.succedent = p₀.toSequent.succedent := by
    intro as
    induction as with
    | nil => intro tr₀ l₀ p₀ h₀ hl₀; exact ⟨tr₀, l₀, p₀, h₀, hl₀, by simp, rfl⟩
    | cons a as ih =>
      intro tr₀ l₀ p₀ h₀ hl₀
      obtain ⟨tr₁, l₁, p₁, h₁, hl₁, ha₁, hs₁⟩ := ih tr₀ l₀ p₀ h₀ hl₀
      obtain ⟨init, hl_eq⟩ := List.getLast?_eq_some_iff.mp hl₁
      subst hl_eq
      refine ⟨tr₁ ++ [.struct (.leftWeakening a init.length)],
        (init ++ [p₁]) ++ [⟨a :: p₁.antecedent, p₁.succedent⟩],
        ⟨a :: p₁.antecedent, p₁.succedent⟩, ?_, by simp, ?_, hs₁⟩
      · rw [evalTraceAux, List.foldl_append, ← evalTraceAux, h₁]
        simp [stepTrace, evalStep, evalStructStep]
      · ext x
        simp only [ListSequent.antecedent_toSequent, Set.mem_ofPred_eq, List.mem_cons,
          Set.mem_union]
        have hx := congrArg (x ∈ ·) ha₁
        simp only [ListSequent.antecedent_toSequent, Set.mem_ofPred_eq, Set.mem_union] at hx
        tauto
  have haddR : ∀ (bs : List (LabelledFormula S P)) tr₀ l₀ p₀,
      evalTraceAux vs L Th tr₀ = some l₀ → l₀.getLast? = some p₀ →
      ∃ tr₁ l₁ p₁, evalTraceAux vs L Th tr₁ = some l₁ ∧ l₁.getLast? = some p₁ ∧
        p₁.toSequent.antecedent = p₀.toSequent.antecedent ∧
        p₁.toSequent.succedent = ({x | x ∈ bs} : Set _) ∪ p₀.toSequent.succedent := by
    intro bs
    induction bs with
    | nil => intro tr₀ l₀ p₀ h₀ hl₀; exact ⟨tr₀, l₀, p₀, h₀, hl₀, rfl, by simp⟩
    | cons b bs ih =>
      intro tr₀ l₀ p₀ h₀ hl₀
      obtain ⟨tr₁, l₁, p₁, h₁, hl₁, ha₁, hs₁⟩ := ih tr₀ l₀ p₀ h₀ hl₀
      obtain ⟨init, hl_eq⟩ := List.getLast?_eq_some_iff.mp hl₁
      subst hl_eq
      refine ⟨tr₁ ++ [.struct (.rightWeakening b init.length)],
        (init ++ [p₁]) ++ [⟨p₁.antecedent, b :: p₁.succedent⟩],
        ⟨p₁.antecedent, b :: p₁.succedent⟩, ?_, by simp, ha₁, ?_⟩
      · rw [evalTraceAux, List.foldl_append, ← evalTraceAux, h₁]
        simp [stepTrace, evalStep, evalStructStep]
      · ext x
        simp only [ListSequent.succedent_toSequent, Set.mem_ofPred_eq, List.mem_cons,
          Set.mem_union]
        have hx := congrArg (x ∈ ·) hs₁
        simp only [ListSequent.succedent_toSequent, Set.mem_ofPred_eq, Set.mem_union] at hx
        tauto
  obtain ⟨tr₁, l₁, p₁, h₁, hl₁, ha₁, hs₁⟩ := haddL ΓL tr l p htr hlast
  obtain ⟨tr₂, l₂, q, h₂, hl₂, ha₂, hs₂⟩ := haddR ΔL tr₁ l₁ p₁ h₁ hl₁
  refine ⟨tr₂, l₂, q, h₂, hl₂, ?_⟩
  ext x
  · rw [ha₂, ha₁, hΓL]; exact ⟨fun hx ↦ hx.elim id (fun h ↦ hΓ h), fun hx ↦ Or.inl hx⟩
  · rw [hs₂, hs₁, hΔL]; exact ⟨fun hx ↦ hx.elim id (fun h ↦ hΔ h), fun hx ↦ Or.inl hx⟩

private theorem evalTraceAux_complete_aux [DecidableEq S.Conn] [DecidableEq P]
    {vs : List V} (hvs : ∀ v : V, v ∈ vs)
    {L : LogicKind} {Th : List (ListSequent S P)} {s : Sequent S P}
    (hd : LogicDerivable L (toTheoryList Th) s) :
    ∃ (tr : List (ProofStep S P)) (l : List (ListSequent S P)) (s' : ListSequent S P),
      evalTraceAux vs L Th tr = some l ∧ l.getLast? = some s' ∧ s'.toSequent = s := by
  induction hd with
  | mem_th hs =>
    rcases hs with ⟨s', hs', rfl⟩
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hs'
    exact ⟨[.base (.memTh idx)], [s'], s',
      by simp [evalTraceAux, stepTrace, evalStep, evalBaseStep, List.getElem?_eq_getElem hidx,
        hget], rfl, rfl⟩
  | mem_ax hs =>
    obtain ⟨tag, φ, k, s', hax, hs'⟩ := listExtAxiom_complete hvs hs
    exact ⟨[.base (.memAx tag φ k)], [s'], s',
      by simp [evalTraceAux, stepTrace, evalStep, evalBaseStep, hax], rfl, hs'⟩
  | ordinary φ k =>
    exact ⟨[.base (.ordinary φ k)], [⟨[(φ, k)], [(φ, k)]⟩], ⟨[(φ, k)], [(φ, k)]⟩,
      by simp [evalTraceAux, stepTrace, evalStep, evalBaseStep], rfl, by ext <;> simp⟩
  | table c args k =>
    let argsL := List.ofFn args
    let ksL := List.ofFn k
    have hconn : formulaConnOfList S c argsL = some (.conn c args) := by
      simp [formulaConnOfList_eq_some_iff, argsL]
    refine ⟨[.base (.table c argsL ksL)], [⟨argsL.zip ksL, [(.conn c args, S.table c k)]⟩],
      ⟨argsL.zip ksL, [(.conn c args, S.table c k)]⟩,
      by simp [evalTraceAux, stepTrace, evalStep, evalBaseStep, argsL, ksL, hconn,
        evalTableList_ofFn], rfl, ?_⟩
    ext ⟨ψ, v⟩
    · simp only [ListSequent.antecedent_toSequent, Set.mem_ofPred_eq, List.mem_iff_getElem,
        List.length_zip, List.length_ofFn, min_self, Set.mem_range, argsL, ksL]
      constructor
      · rintro ⟨j, hj, hmem⟩; rw [List.getElem_zip] at hmem; simp only [List.getElem_ofFn] at hmem
        exact ⟨⟨j, hj⟩, hmem⟩
      · rintro ⟨i, hi⟩; exact ⟨i.1, i.2, by rw [List.getElem_zip]; simp [hi]⟩
    · simp
  | @mvk1 φ k Γ hΓ hk _ ih =>
    obtain ⟨ΓL, hΓL⟩ := exists_list_of_finite hΓ
    rcases ih with ⟨tr₁, l₁, p₁, htr₁, hlast₁, hp₁⟩
    obtain ⟨init, hl_eq⟩ := List.getLast?_eq_some_iff.mp hlast₁
    subst hl_eq
    have hseq : p₁.toSequent =
        ({ antecedent := [(φ, k)], succedent := listCrossSet vs ΓL } :
          ListSequent S P).toSequent := by
      rw [hp₁]; ext x <;> simp [hΓL, setOf_listCrossSet hvs]
    refine ⟨tr₁ ++ [.modal (.mvk1 φ k ΓL init.length)],
      (init ++ [p₁]) ++ [⟨(.box φ, k) :: ΓL, []⟩], ⟨(.box φ, k) :: ΓL, []⟩, ?_, by simp,
      by ext x <;> simp [← hΓL]⟩
    rw [evalTraceAux, List.foldl_append, ← evalTraceAux, htr₁]
    simp [stepTrace, evalStep, evalModalStep, hk, listSeqEq_iff.mpr hseq]
  | @mvk2 φ k Γ hΓ hk _ ih =>
    obtain ⟨ΓL, hΓL⟩ := exists_list_of_finite hΓ
    rcases ih with ⟨tr₁, l₁, p₁, htr₁, hlast₁, hp₁⟩
    obtain ⟨init, hl_eq⟩ := List.getLast?_eq_some_iff.mp hlast₁
    subst hl_eq
    have hseq : p₁.toSequent =
        ({ antecedent := [(φ, k)], succedent := listCrossSet vs ΓL } :
          ListSequent S P).toSequent := by
      rw [hp₁]; ext x <;> simp [hΓL, setOf_listCrossSet hvs]
    refine ⟨tr₁ ++ [.modal (.mvk2 φ k ΓL init.length)],
      (init ++ [p₁]) ++ [⟨(.dia φ, k) :: ΓL, []⟩], ⟨(.dia φ, k) :: ΓL, []⟩, ?_, by simp,
      by ext x <;> simp [← hΓL]⟩
    rw [evalTraceAux, List.foldl_append, ← evalTraceAux, htr₁]
    simp [stepTrace, evalStep, evalModalStep, hk, listSeqEq_iff.mpr hseq]
  | @leftShift Γ Δ hΓ hΔ φ k _ ih =>
    rcases ih with ⟨tr₁, l₁, p₁, htr₁, hlast₁, hp₁⟩
    obtain ⟨init, hl_eq⟩ := List.getLast?_eq_some_iff.mp hlast₁
    subst hl_eq
    have hmem : (φ, k) ∈ p₁.antecedent := by
      have : (φ, k) ∈ p₁.toSequent.antecedent := by rw [hp₁]; exact Set.mem_insert _ _
      simpa using this
    let s₀ : ListSequent S P := ⟨p₁.antecedent.filter (· ≠ (φ, k)),
      p₁.succedent ++ listLabelSlice φ (listComplSingleton vs k)⟩
    have haux₀ : evalTraceAux vs L Th (tr₁ ++ [.modal (.leftShift φ k init.length)]) =
        some ((init ++ [p₁]) ++ [s₀]) := by
      rw [evalTraceAux, List.foldl_append, ← evalTraceAux, htr₁]
      simp [stepTrace, evalStep, evalModalStep, hmem, s₀]
    refine weakenSeq_trace (p := s₀) L Th haux₀ (by simp) ?_ ?_ hΓ
      (hΔ.union (labelSlice_finite φ _))
    · intro x hx
      have hx' : x ∈ p₁.toSequent.antecedent ∧ x ≠ (φ, k) := by
        simpa [s₀, List.mem_filter] using hx
      rw [hp₁] at hx'
      exact (Set.mem_insert_iff.mp hx'.1).resolve_left hx'.2
    · intro x hx
      simp only [s₀, ListSequent.succedent_toSequent, Set.mem_ofPred_eq, List.mem_append,
        mem_listLabelSlice_iff, mem_listComplSingleton_iff, hvs, true_and] at hx
      have hsuc_eq : ∀ y, y ∈ p₁.succedent ↔ y ∈ Δ := fun y ↦ by
        have hy := congrArg (y ∈ ·) (congrArg Sequent.succedent hp₁)
        simpa [ListSequent.succedent_toSequent] using hy
      simp only [Set.mem_union, mem_labelSlice_iff, mem_complSingleton_iff]
      rcases hx with h | ⟨hx1, hx2⟩
      · exact Or.inl ((hsuc_eq x).mp h)
      · exact Or.inr ⟨hx1, hx2⟩
  | @rightShift Γ Δ hΓ hΔ φ k₁ k₂ hk _ ih =>
    rcases ih with ⟨tr₁, l₁, p₁, htr₁, hlast₁, hp₁⟩
    obtain ⟨init, hl_eq⟩ := List.getLast?_eq_some_iff.mp hlast₁
    subst hl_eq
    have hmem : (φ, k₁) ∈ p₁.succedent := by
      have : (φ, k₁) ∈ p₁.toSequent.succedent := by rw [hp₁]; exact Set.mem_insert _ _
      simpa using this
    let s₀ : ListSequent S P := ⟨(φ, k₂) :: p₁.antecedent, p₁.succedent.filter (· ≠ (φ, k₁))⟩
    have haux₀ : evalTraceAux vs L Th (tr₁ ++ [.modal (.rightShift φ k₁ k₂ init.length)]) =
        some ((init ++ [p₁]) ++ [s₀]) := by
      rw [evalTraceAux, List.foldl_append, ← evalTraceAux, htr₁]
      simp [stepTrace, evalStep, evalModalStep, hk, hmem, s₀]
    refine weakenSeq_trace (p := s₀) L Th haux₀ (by simp) ?_ ?_ (hΓ.insert _) hΔ
    · intro x hx; have hx' : x = (φ, k₂) ∨ x ∈ p₁.toSequent.antecedent := by simpa [s₀] using hx
      rwa [hp₁] at hx'
    · intro x hx
      have hx' : x ∈ p₁.toSequent.succedent ∧ x ≠ (φ, k₁) := by
        simpa [s₀, List.mem_filter] using hx
      rw [hp₁] at hx'
      exact (Set.mem_insert_iff.mp hx'.1).resolve_left hx'.2
  | @leftWeakening Γ Δ hΓ hΔ lf _ ih =>
    rcases ih with ⟨tr₁, l₁, p₁, htr₁, hlast₁, hp₁⟩
    obtain ⟨init, hl_eq⟩ := List.getLast?_eq_some_iff.mp hlast₁
    subst hl_eq
    refine ⟨tr₁ ++ [.struct (.leftWeakening lf init.length)],
      (init ++ [p₁]) ++ [⟨lf :: p₁.antecedent, p₁.succedent⟩],
      ⟨lf :: p₁.antecedent, p₁.succedent⟩, ?_, by simp, ?_⟩
    · rw [evalTraceAux, List.foldl_append, ← evalTraceAux, htr₁]
      simp [stepTrace, evalStep, evalStructStep]
    · ext x
      · have hx := congrArg (x ∈ ·) (congrArg Sequent.antecedent hp₁)
        simp only [ListSequent.antecedent_toSequent, Set.mem_ofPred_eq] at hx
        simp [hx]
      · have hx := congrArg (x ∈ ·) (congrArg Sequent.succedent hp₁)
        simp only [ListSequent.succedent_toSequent, Set.mem_ofPred_eq] at hx
        simp [hx]
  | @rightWeakening Γ Δ hΓ hΔ lf _ ih =>
    rcases ih with ⟨tr₁, l₁, p₁, htr₁, hlast₁, hp₁⟩
    obtain ⟨init, hl_eq⟩ := List.getLast?_eq_some_iff.mp hlast₁
    subst hl_eq
    refine ⟨tr₁ ++ [.struct (.rightWeakening lf init.length)],
      (init ++ [p₁]) ++ [⟨p₁.antecedent, lf :: p₁.succedent⟩],
      ⟨p₁.antecedent, lf :: p₁.succedent⟩, ?_, by simp, ?_⟩
    · rw [evalTraceAux, List.foldl_append, ← evalTraceAux, htr₁]
      simp [stepTrace, evalStep, evalStructStep]
    · ext x
      · have hx := congrArg (x ∈ ·) (congrArg Sequent.antecedent hp₁)
        simp only [ListSequent.antecedent_toSequent, Set.mem_ofPred_eq] at hx
        simp [hx]
      · have hx := congrArg (x ∈ ·) (congrArg Sequent.succedent hp₁)
        simp only [ListSequent.succedent_toSequent, Set.mem_ofPred_eq] at hx
        simp [hx]
  | @cut Γ₁ Γ₂ Δ₁ Δ₂ hΓ₁ hΓ₂ hΔ₁ hΔ₂ lf _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨tr₁, l₁, p₁, htr₁, hlast₁, hp₁⟩
    rcases ih₂ with ⟨tr₂, l₂, p₂, htr₂, hlast₂, hp₂⟩
    obtain ⟨init₁, hl₁⟩ := List.getLast?_eq_some_iff.mp hlast₁
    obtain ⟨init₂, hl₂⟩ := List.getLast?_eq_some_iff.mp hlast₂
    subst hl₁ hl₂
    let s₀ : ListSequent S P := ⟨p₁.antecedent ++ p₂.antecedent.filter (· ≠ lf),
      p₁.succedent.filter (· ≠ lf) ++ p₂.succedent⟩
    have hget₁ : ((init₁ ++ [p₁]) ++ (init₂ ++ [p₂]))[init₁.length]? = some p₁ := by
      rw [List.getElem?_append_left (by simp)]
      simp
    have hget₂ : ((init₁ ++ [p₁]) ++ (init₂ ++ [p₂]))[(init₁ ++ [p₁]).length + init₂.length]? =
        some p₂ := by
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      simp
    have haux₀ : evalTraceAux vs L Th
        ((tr₁ ++ tr₂.map (shiftStep (init₁ ++ [p₁]).length)) ++
          [.struct (.cut lf init₁.length ((init₁ ++ [p₁]).length + init₂.length))]) =
        some (((init₁ ++ [p₁]) ++ (init₂ ++ [p₂])) ++ [s₀]) := by
      rw [evalTraceAux, List.foldl_append, ← evalTraceAux,
        evalTraceAux_append_shift vs L Th tr₁ tr₂ htr₁ htr₂]
      simp only [List.foldl_cons, List.foldl_nil, stepTrace, Option.bind_some, evalStep,
        evalStructStep, hget₁, hget₂, Option.map_some, s₀]
    refine weakenSeq_trace (p := s₀) L Th haux₀
      (by rw [List.getLast?_append_of_ne_nil _ (by simp)]; rfl) ?_ ?_
      (hΓ₁.union hΓ₂) (hΔ₁.union hΔ₂)
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · have : x ∈ p₁.toSequent.antecedent := hx; rw [hp₁] at this; exact Set.mem_union_left _ this
      · have hx' : x ∈ p₂.toSequent.antecedent ∧ x ≠ lf := by simpa [List.mem_filter] using hx
        rw [hp₂] at hx'
        exact Set.mem_union_right _ ((Set.mem_insert_iff.mp hx'.1).resolve_left hx'.2)
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · have hx' : x ∈ p₁.toSequent.succedent ∧ x ≠ lf := by simpa [List.mem_filter] using hx
        rw [hp₁] at hx'
        exact Set.mem_union_left _ ((Set.mem_insert_iff.mp hx'.1).resolve_left hx'.2)
      · have : x ∈ p₂.toSequent.succedent := hx; rw [hp₂] at this; exact Set.mem_union_right _ this
  | @resolution Γ₁ Γ₂ Δ₁ Δ₂ hΓ₁ hΓ₂ hΔ₁ hΔ₂ φ k₁ k₂ hk _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨tr₁, l₁, p₁, htr₁, hlast₁, hp₁⟩
    rcases ih₂ with ⟨tr₂, l₂, p₂, htr₂, hlast₂, hp₂⟩
    obtain ⟨init₁, hl₁⟩ := List.getLast?_eq_some_iff.mp hlast₁
    obtain ⟨init₂, hl₂⟩ := List.getLast?_eq_some_iff.mp hlast₂
    subst hl₁ hl₂
    let s₀ : ListSequent S P := ⟨p₁.antecedent ++ p₂.antecedent,
      p₁.succedent.filter (· ≠ (φ, k₁)) ++ p₂.succedent.filter (· ≠ (φ, k₂))⟩
    have hget₁ : ((init₁ ++ [p₁]) ++ (init₂ ++ [p₂]))[init₁.length]? = some p₁ := by
      rw [List.getElem?_append_left (by simp)]
      simp
    have hget₂ : ((init₁ ++ [p₁]) ++ (init₂ ++ [p₂]))[(init₁ ++ [p₁]).length + init₂.length]? =
        some p₂ := by
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      simp
    have haux₀ : evalTraceAux vs L Th
        ((tr₁ ++ tr₂.map (shiftStep (init₁ ++ [p₁]).length)) ++
          [.struct (.resolution φ k₁ k₂ init₁.length ((init₁ ++ [p₁]).length + init₂.length))]) =
        some (((init₁ ++ [p₁]) ++ (init₂ ++ [p₂])) ++ [s₀]) := by
      rw [evalTraceAux, List.foldl_append, ← evalTraceAux,
        evalTraceAux_append_shift vs L Th tr₁ tr₂ htr₁ htr₂]
      simp only [List.foldl_cons, List.foldl_nil, stepTrace, Option.bind_some, evalStep,
        evalStructStep, hget₁, hget₂, s₀]
      split_ifs; rfl
    refine weakenSeq_trace (p := s₀) L Th haux₀
      (by rw [List.getLast?_append_of_ne_nil _ (by simp)]; rfl) ?_ ?_
      (hΓ₁.union hΓ₂) (hΔ₁.union hΔ₂)
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · have : x ∈ p₁.toSequent.antecedent := hx; rw [hp₁] at this; exact Set.mem_union_left _ this
      · have : x ∈ p₂.toSequent.antecedent := hx; rw [hp₂] at this; exact Set.mem_union_right _ this
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · have hx' : x ∈ p₁.toSequent.succedent ∧ x ≠ (φ, k₁) := by simpa [List.mem_filter] using hx
        rw [hp₁] at hx'
        exact Set.mem_union_left _ ((Set.mem_insert_iff.mp hx'.1).resolve_left hx'.2)
      · have hx' : x ∈ p₂.toSequent.succedent ∧ x ≠ (φ, k₂) := by simpa [List.mem_filter] using hx
        rw [hp₂] at hx'
        exact Set.mem_union_right _ ((Set.mem_insert_iff.mp hx'.1).resolve_left hx'.2)

theorem evalTrace_complete [DecidableEq S.Conn] [DecidableEq P]
    {vs : List V} (hvs : ∀ v : V, v ∈ vs)
    {L : LogicKind} {Th : List (ListSequent S P)} {s : ListSequent S P}
    (hd : LogicDerivable L (toTheoryList Th) s.toSequent) :
    ∃ tr : List (ProofStep S P), evalTrace vs L Th tr = some s := by
  obtain ⟨tr, l, s', haux, hlast, hseq⟩ := evalTraceAux_complete_aux hvs hd
  obtain ⟨init, hl⟩ := List.getLast?_eq_some_iff.mp hlast
  subst hl
  refine ⟨tr ++ [.struct (.castSeq s init.length)], ?_⟩
  rw [evalTrace, evalTraceAux, List.foldl_append, ← evalTraceAux, haux]
  simp [stepTrace, evalStep, evalStructStep, listSeqEq_iff.mpr hseq]

end TraceSoundnessAndCompleteness

section ProofTraceRE

private lemma primrec₂_sumCasesOn {α β γ σ : Type}
    [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable σ]
    {g : α → β → σ} {h : α → γ → σ} (hg : Primrec₂ g) (hh : Primrec₂ h) :
    Primrec₂ fun (a : α) (s : β ⊕ γ) ↦ Sum.elim (g a) (h a) s := by
  refine Primrec₂.mk ?_
  have h1 : Primrec₂ fun (p : α × (β ⊕ γ)) (b : β) ↦ g p.1 b :=
    (hg.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  have h2 : Primrec₂ fun (p : α × (β ⊕ γ)) (c : γ) ↦ h p.1 c :=
    (hh.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  exact (Primrec.sumCasesOn Primrec.snd h1 h2).of_eq fun ⟨a, s⟩ ↦ by cases s <;> rfl

private lemma primrec_evalBaseStep
    {V : Type} [LinearOrder V] [Finite V] [BoundedOrder V] [Primcodable V]
    {S : PropSignature.{0, 0} V} [Primcodable S.Conn] [Finite S.Conn]
    {P : Type} [Primcodable P]
    (vs : List V) (L : LogicKind) (Th : List (ListSequent S P)) :
    let _ := primcodableFormula (P := P) (primrec_arity_of_finite S)
    Primrec (evalBaseStep (S := S) (P := P) vs L Th) := by
  let hArity := primrec_arity_of_finite S
  let _ := primcodableFormula (P := P) hArity
  have hmk := primrec₂_listSequent_mk (V := V) (S := S) (P := P) hArity
  have hax := primrec_listExtAxiom (S := S) (P := P) hArity vs L
  have hconn := primrec₂_formulaConnOfList (S := S) (P := P) hArity
  have htab := primrec₂_evalTableList_of_finite S
  have hb : Primrec (baseStepEquiv S P) :=
    Primrec.encode_iff.mp (Primrec.encode.of_eq fun _ ↦ rfl)
  let TableT := S.Conn × List (Formula S P) × List V
  let fTh : Unit → ℕ → Option (ListSequent S P) := fun _ idx ↦ Th[idx]?
  let fAx : Unit → ℕ × Formula S P × V → Option (ListSequent S P) :=
    fun _ x ↦ listExtAxiom vs L x.1 x.2.1 x.2.2
  let fOrd : Unit → Formula S P × V → Option (ListSequent S P) :=
    fun _ x ↦ some ⟨[x], [x]⟩
  let fTable : Unit → TableT → Option (ListSequent S P) :=
    fun _ t ↦ if t.2.1.length = S.arity t.1 ∧ t.2.2.length = S.arity t.1 then
      (formulaConnOfList S t.1 t.2.1).bind fun φ ↦
        (evalTableList S t.1 t.2.2).map fun v ↦ ⟨t.2.1.zip t.2.2, [(φ, v)]⟩
    else none
  have hfTh : Primrec₂ fTh :=
    Primrec₂.mk <| Primrec.list_getElem?.comp (Primrec.const Th) Primrec.snd
  have hfAx : Primrec₂ fAx := Primrec₂.mk <| hax.comp Primrec.snd
  have hfOrd : Primrec₂ fOrd :=
    Primrec₂.mk <| Primrec.option_some.comp (hmk.comp
      (Primrec.list_cons.comp Primrec.snd (Primrec.const []))
      (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))
  have hfTable : Primrec₂ fTable := by
    have hc : Primrec fun p : Unit × TableT ↦ p.2.1 := Primrec.fst.comp Primrec.snd
    have ha : Primrec fun p : Unit × TableT ↦ p.2.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have hk : Primrec fun p : Unit × TableT ↦ p.2.2.2 :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
    exact Primrec₂.mk <| Primrec.ite
      (PrimrecPred.and (Primrec.eq.comp (Primrec.list_length.comp ha) (hArity.comp hc))
        (Primrec.eq.comp (Primrec.list_length.comp hk) (hArity.comp hc)))
      (Primrec.option_bind (hconn.comp hc ha)
        (Primrec.option_map (htab.comp (hc.comp Primrec.fst) (hk.comp Primrec.fst))
          (hmk.comp ((primrec_list_zip.comp ha hk).comp (Primrec.fst.comp Primrec.fst))
            (Primrec.list_cons.comp (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)
              (Primrec.const []))).to₂).to₂)
      (Primrec.const none)
  have hsum := primrec₂_sumCasesOn hfTh
    (primrec₂_sumCasesOn hfAx (primrec₂_sumCasesOn hfOrd hfTable))
  refine (hsum.comp (Primrec.const ()) hb).of_eq fun b ↦ ?_
  cases b <;> rfl

private lemma primrec₂_evalModalStep
    {V : Type} [LinearOrder V] [Finite V] [BoundedOrder V] [Primcodable V]
    {S : PropSignature.{0, 0} V} [Primcodable S.Conn] [Finite S.Conn]
    {P : Type} [Primcodable P] (vs : List V) :
    let _ := primcodableFormula (P := P) (primrec_arity_of_finite S)
    let _ : DecidableEq S.Conn := Encodable.decidableEqOfEncodable S.Conn
    let _ : DecidableEq P := Encodable.decidableEqOfEncodable P
    Primrec₂ (evalModalStep (S := S) (P := P) vs) := by
  let hArity := primrec_arity_of_finite S
  let _ := primcodableFormula (P := P) hArity
  let _ : DecidableEq S.Conn := Encodable.decidableEqOfEncodable S.Conn
  let _ : DecidableEq P := Encodable.decidableEqOfEncodable P
  have hmk := primrec₂_listSequent_mk (V := V) (S := S) (P := P) hArity
  have hant := primrec_listSequent_antecedent (V := V) (S := S) (P := P) hArity
  have hsuc := primrec_listSequent_succedent (V := V) (S := S) (P := P) hArity
  have hseqEq := primrec₂_listSeqEq (V := V) (S := S) (P := P) hArity
  have hslice := primrec₂_listLabelSlice (S := S) (P := P) hArity
  have hcs := primrec_listCrossSet (S := S) (P := P) hArity vs
  have hcsg := primrec_listComplSingleton (V := V) vs
  have hneV : PrimrecPred fun p : V × V ↦ p.1 ≠ p.2 := ⟨inferInstance, Primrec.dom_finite _⟩
  have hmemPred : PrimrecPred fun q : LabelledFormula S P × List (LabelledFormula S P) ↦
      q.1 ∈ q.2 :=
    ⟨inferInstance, (primrec_list_mem_bool.comp Primrec.fst Primrec.snd).of_eq fun q ↦ rfl⟩
  have hfiltLF : ∀ {α : Type} [Primcodable α]
      {f : α → List (LabelledFormula S P)} {g : α → LabelledFormula S P},
      Primrec f → Primrec g → Primrec fun a ↦ (f a).filter (· ≠ g a) := by
    intro α _ f g hf hg
    exact primrec_list_filter hf
      (Primrec.not.comp (Primrec.beq.comp Primrec.snd (hg.comp Primrec.fst))).to₂
  let MvkT := Formula S P × V × List (LabelledFormula S P) × ℕ
  let LST := Formula S P × V × ℕ
  let RST := Formula S P × V × V × ℕ
  let fMvk1 : List (ListSequent S P) → MvkT → Option (ListSequent S P) :=
    fun acc x ↦ acc[x.2.2.2]?.bind fun pre ↦
      if x.2.1 ≠ ⊤ ∧ listSeqEq pre ⟨[(x.1, x.2.1)], listCrossSet vs x.2.2.1⟩ = true then
        some ⟨(Formula.box x.1, x.2.1) :: x.2.2.1, []⟩
      else none
  let fMvk2 : List (ListSequent S P) → MvkT → Option (ListSequent S P) :=
    fun acc x ↦ acc[x.2.2.2]?.bind fun pre ↦
      if x.2.1 ≠ ⊥ ∧ listSeqEq pre ⟨[(x.1, x.2.1)], listCrossSet vs x.2.2.1⟩ = true then
        some ⟨(Formula.dia x.1, x.2.1) :: x.2.2.1, []⟩
      else none
  let fLS : List (ListSequent S P) → LST → Option (ListSequent S P) :=
    fun acc x ↦ acc[x.2.2]?.bind fun pre ↦
      if (x.1, x.2.1) ∈ pre.antecedent then
        some ⟨pre.antecedent.filter (· ≠ (x.1, x.2.1)),
          pre.succedent ++ listLabelSlice x.1 (listComplSingleton vs x.2.1)⟩
      else none
  let fRS : List (ListSequent S P) → RST → Option (ListSequent S P) :=
    fun acc x ↦ acc[x.2.2.2]?.bind fun pre ↦
      if x.2.1 ≠ x.2.2.1 ∧ (x.1, x.2.1) ∈ pre.succedent then
        some ⟨(x.1, x.2.2.1) :: pre.antecedent, pre.succedent.filter (· ≠ (x.1, x.2.1))⟩
      else none
  have hfMvk1 : Primrec₂ fMvk1 := by
    let Q := (List (ListSequent S P) × MvkT) × ListSequent S P
    have hφ : Primrec fun q : Q ↦ q.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have hk : Primrec fun q : Q ↦ q.1.2.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
    have hΓ : Primrec fun q : Q ↦ q.1.2.2.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
    have hbox : Primrec fun q : Q ↦ (Formula.box q.1.2.1, q.1.2.2.1) :=
      Primrec.pair ((primrec_formula_box hArity).comp hφ) hk
    exact Primrec₂.mk <| Primrec.option_bind
      (Primrec.list_getElem?.comp Primrec.fst
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
      (Primrec.ite (PrimrecPred.and (hneV.comp (Primrec.pair hk (Primrec.const ⊤)))
          (Primrec.eq.comp (hseqEq.comp Primrec.snd
            (hmk.comp (Primrec.list_cons.comp (Primrec.pair hφ hk) (Primrec.const []))
              (hcs.comp hΓ))) (Primrec.const true)))
        (Primrec.option_some.comp (hmk.comp (Primrec.list_cons.comp hbox hΓ) (Primrec.const [])))
        (Primrec.const none)).to₂
  have hfMvk2 : Primrec₂ fMvk2 := by
    let Q := (List (ListSequent S P) × MvkT) × ListSequent S P
    have hφ : Primrec fun q : Q ↦ q.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have hk : Primrec fun q : Q ↦ q.1.2.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
    have hΓ : Primrec fun q : Q ↦ q.1.2.2.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
    have hdia : Primrec fun q : Q ↦ (Formula.dia q.1.2.1, q.1.2.2.1) :=
      Primrec.pair ((primrec_formula_dia hArity).comp hφ) hk
    exact Primrec₂.mk <| Primrec.option_bind
      (Primrec.list_getElem?.comp Primrec.fst
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
      (Primrec.ite (PrimrecPred.and (hneV.comp (Primrec.pair hk (Primrec.const ⊥)))
          (Primrec.eq.comp (hseqEq.comp Primrec.snd
            (hmk.comp (Primrec.list_cons.comp (Primrec.pair hφ hk) (Primrec.const []))
              (hcs.comp hΓ))) (Primrec.const true)))
        (Primrec.option_some.comp (hmk.comp (Primrec.list_cons.comp hdia hΓ) (Primrec.const [])))
        (Primrec.const none)).to₂
  have hfLS : Primrec₂ fLS := by
    let Q := (List (ListSequent S P) × LST) × ListSequent S P
    have hφ : Primrec fun q : Q ↦ q.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have hk : Primrec fun q : Q ↦ q.1.2.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
    have hlf : Primrec fun q : Q ↦ (q.1.2.1, q.1.2.2.1) := Primrec.pair hφ hk
    exact Primrec₂.mk <| Primrec.option_bind
      (Primrec.list_getElem?.comp Primrec.fst (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.ite (hmemPred.comp (Primrec.pair hlf (hant.comp Primrec.snd)))
        (Primrec.option_some.comp (hmk.comp (hfiltLF (hant.comp Primrec.snd) hlf)
          (Primrec.list_append.comp (hsuc.comp Primrec.snd) (hslice.comp hφ (hcsg.comp hk)))))
        (Primrec.const none)).to₂
  have hfRS : Primrec₂ fRS := by
    let Q := (List (ListSequent S P) × RST) × ListSequent S P
    have hφ : Primrec fun q : Q ↦ q.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have hk₁ : Primrec fun q : Q ↦ q.1.2.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
    have hk₂ : Primrec fun q : Q ↦ q.1.2.2.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
    have hlf₁ : Primrec fun q : Q ↦ (q.1.2.1, q.1.2.2.1) := Primrec.pair hφ hk₁
    exact Primrec₂.mk <| Primrec.option_bind
      (Primrec.list_getElem?.comp Primrec.fst
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
      (Primrec.ite (PrimrecPred.and (hneV.comp (Primrec.pair hk₁ hk₂))
          (hmemPred.comp (Primrec.pair hlf₁ (hsuc.comp Primrec.snd))))
        (Primrec.option_some.comp (hmk.comp
          (Primrec.list_cons.comp (Primrec.pair hφ hk₂) (hant.comp Primrec.snd))
          (hfiltLF (hsuc.comp Primrec.snd) hlf₁)))
        (Primrec.const none)).to₂
  have hm : Primrec (modalStepEquiv S P) :=
    Primrec.encode_iff.mp (Primrec.encode.of_eq fun _ ↦ rfl)
  have hsum := primrec₂_sumCasesOn hfMvk1
    (primrec₂_sumCasesOn hfMvk2 (primrec₂_sumCasesOn hfLS hfRS))
  refine (hsum.comp Primrec.fst (hm.comp Primrec.snd)).to₂.of_eq fun acc m ↦ ?_
  cases m <;> rfl

private lemma primrec₂_evalStructStep
    {V : Type} [Finite V] [Primcodable V] [DecidableEq V]
    {S : PropSignature.{0, 0} V} [Primcodable S.Conn] [Finite S.Conn]
    {P : Type} [Primcodable P] :
    let _ := primcodableFormula (P := P) (primrec_arity_of_finite S)
    let _ : DecidableEq S.Conn := Encodable.decidableEqOfEncodable S.Conn
    let _ : DecidableEq P := Encodable.decidableEqOfEncodable P
    Primrec₂ (evalStructStep (S := S) (P := P)) := by
  let hArity := primrec_arity_of_finite S
  let _ := primcodableFormula (P := P) hArity
  let _ : DecidableEq S.Conn := Encodable.decidableEqOfEncodable S.Conn
  let _ : DecidableEq P := Encodable.decidableEqOfEncodable P
  have hmk := primrec₂_listSequent_mk (V := V) (S := S) (P := P) hArity
  have hant := primrec_listSequent_antecedent (V := V) (S := S) (P := P) hArity
  have hsuc := primrec_listSequent_succedent (V := V) (S := S) (P := P) hArity
  have hseqEq := primrec₂_listSeqEq (V := V) (S := S) (P := P) hArity
  have hneV : PrimrecPred fun p : V × V ↦ p.1 ≠ p.2 := ⟨inferInstance, Primrec.dom_finite _⟩
  have hfiltLF : ∀ {α : Type} [Primcodable α]
      {f : α → List (LabelledFormula S P)} {g : α → LabelledFormula S P},
      Primrec f → Primrec g → Primrec fun a ↦ (f a).filter (· ≠ g a) := by
    intro α _ f g hf hg
    exact primrec_list_filter hf
      (Primrec.not.comp (Primrec.beq.comp Primrec.snd (hg.comp Primrec.fst))).to₂
  let WT := LabelledFormula S P × ℕ
  let CutT := LabelledFormula S P × ℕ × ℕ
  let ResT := Formula S P × V × V × ℕ × ℕ
  let CastT := ListSequent S P × ℕ
  let fLW : List (ListSequent S P) → WT → Option (ListSequent S P) :=
    fun acc x ↦ acc[x.2]?.map fun pre ↦ ⟨x.1 :: pre.antecedent, pre.succedent⟩
  let fRW : List (ListSequent S P) → WT → Option (ListSequent S P) :=
    fun acc x ↦ acc[x.2]?.map fun pre ↦ ⟨pre.antecedent, x.1 :: pre.succedent⟩
  let fCut : List (ListSequent S P) → CutT → Option (ListSequent S P) :=
    fun acc x ↦ acc[x.2.1]?.bind fun p₁ ↦ acc[x.2.2]?.map fun p₂ ↦
      ⟨p₁.antecedent ++ p₂.antecedent.filter (· ≠ x.1),
        p₁.succedent.filter (· ≠ x.1) ++ p₂.succedent⟩
  let fRes : List (ListSequent S P) → ResT → Option (ListSequent S P) :=
    fun acc x ↦ acc[x.2.2.2.1]?.bind fun p₁ ↦ acc[x.2.2.2.2]?.bind fun p₂ ↦
      if x.2.1 ≠ x.2.2.1 then
        some ⟨p₁.antecedent ++ p₂.antecedent,
          p₁.succedent.filter (· ≠ (x.1, x.2.1)) ++ p₂.succedent.filter (· ≠ (x.1, x.2.2.1))⟩
      else none
  let fCast : List (ListSequent S P) → CastT → Option (ListSequent S P) :=
    fun acc x ↦ acc[x.2]?.bind fun pre ↦ if listSeqEq pre x.1 = true then some x.1 else none
  have hfLW : Primrec₂ fLW := by
    let Q := (List (ListSequent S P) × WT) × ListSequent S P
    exact Primrec₂.mk <| Primrec.option_map
      (Primrec.list_getElem?.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
      (hmk.comp (Primrec.list_cons.comp
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst : Primrec fun q : Q ↦ q.1)))
          (hant.comp Primrec.snd)) (hsuc.comp Primrec.snd)).to₂
  have hfRW : Primrec₂ fRW := by
    let Q := (List (ListSequent S P) × WT) × ListSequent S P
    exact Primrec₂.mk <| Primrec.option_map
      (Primrec.list_getElem?.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
      (hmk.comp (hant.comp Primrec.snd) (Primrec.list_cons.comp
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst : Primrec fun q : Q ↦ q.1)))
          (hsuc.comp Primrec.snd))).to₂
  have hfCut : Primrec₂ fCut := by
    let Q₁ := (List (ListSequent S P) × CutT) × ListSequent S P
    let Q := Q₁ × ListSequent S P
    have hacc₁ : Primrec fun q₁ : Q₁ ↦ q₁.1.1 := Primrec.fst.comp Primrec.fst
    have hj₁ : Primrec fun q₁ : Q₁ ↦ q₁.1.2.2.2 :=
      Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
    have hlf : Primrec fun q : Q ↦ q.1.1.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
    have hp₁ : Primrec fun q : Q ↦ q.1.2 := Primrec.snd.comp Primrec.fst
    exact Primrec₂.mk <| Primrec.option_bind
      (Primrec.list_getElem?.comp Primrec.fst (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.option_map (Primrec.list_getElem?.comp hacc₁ hj₁)
        (hmk.comp
          (Primrec.list_append.comp (hant.comp hp₁) (hfiltLF (hant.comp Primrec.snd) hlf))
          (Primrec.list_append.comp (hfiltLF (hsuc.comp hp₁) hlf)
            (hsuc.comp Primrec.snd))).to₂).to₂
  have hfRes : Primrec₂ fRes := by
    let Q₁ := (List (ListSequent S P) × ResT) × ListSequent S P
    let Q := Q₁ × ListSequent S P
    have hacc₁ : Primrec fun q₁ : Q₁ ↦ q₁.1.1 := Primrec.fst.comp Primrec.fst
    have hj₁ : Primrec fun q₁ : Q₁ ↦ q₁.1.2.2.2.2.2 :=
      Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
        (Primrec.snd.comp Primrec.fst))))
    have hφ : Primrec fun q : Q ↦ q.1.1.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
    have hk₁ : Primrec fun q : Q ↦ q.1.1.2.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
    have hk₂ : Primrec fun q : Q ↦ q.1.1.2.2.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp
        Primrec.fst))))
    have hp₁ : Primrec fun q : Q ↦ q.1.2 := Primrec.snd.comp Primrec.fst
    exact Primrec₂.mk <| Primrec.option_bind
      (Primrec.list_getElem?.comp Primrec.fst
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
      (Primrec.option_bind (Primrec.list_getElem?.comp hacc₁ hj₁)
        (Primrec.ite (hneV.comp (Primrec.pair hk₁ hk₂))
          (Primrec.option_some.comp (hmk.comp
            (Primrec.list_append.comp (hant.comp hp₁) (hant.comp Primrec.snd))
            (Primrec.list_append.comp (hfiltLF (hsuc.comp hp₁) (Primrec.pair hφ hk₁))
              (hfiltLF (hsuc.comp Primrec.snd) (Primrec.pair hφ hk₂)))))
          (Primrec.const none)).to₂).to₂
  have hfCast : Primrec₂ fCast := by
    let Q := (List (ListSequent S P) × CastT) × ListSequent S P
    have hs' : Primrec fun q : Q ↦ q.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    exact Primrec₂.mk <| Primrec.option_bind
      (Primrec.list_getElem?.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
      (Primrec.ite (Primrec.eq.comp (hseqEq.comp Primrec.snd hs') (Primrec.const true))
        (Primrec.option_some.comp hs') (Primrec.const none)).to₂
  have hs : Primrec (structStepEquiv S P) :=
    Primrec.encode_iff.mp (Primrec.encode.of_eq fun _ ↦ rfl)
  have hsum := primrec₂_sumCasesOn hfLW
    (primrec₂_sumCasesOn hfRW (primrec₂_sumCasesOn hfCut (primrec₂_sumCasesOn hfRes hfCast)))
  refine (hsum.comp Primrec.fst (hs.comp Primrec.snd)).to₂.of_eq fun acc st' ↦ ?_
  cases st' <;> rfl

/-- Recursive enumerability of `LogicDerivable L (toTheoryList Th)` for any finite theory `Th`. -/
theorem rePred_logicDerivable_listSequent
    {V : Type} [LinearOrder V] [Fintype V] [BoundedOrder V] [Primcodable V]
    {S : PropSignature.{0, 0} V} [Primcodable S.Conn] [Finite S.Conn]
    {P : Type} [Primcodable P]
    (L : LogicKind) (Th : List (ListSequent S P)) :
    let _ := primcodableFormula (P := P) (primrec_arity_of_finite S)
    REPred fun s : ListSequent S P ↦ LogicDerivable L (toTheoryList Th) s.toSequent := by
  let hArity := primrec_arity_of_finite S
  let _ := primcodableFormula (P := P) hArity
  let _ : DecidableEq S.Conn := Encodable.decidableEqOfEncodable S.Conn
  let _ : DecidableEq P := Encodable.decidableEqOfEncodable P
  obtain ⟨vs, _, hvs⟩ := Finite.exists_univ_list V
  have hbase := primrec_evalBaseStep vs L Th
  have hmod := primrec₂_evalModalStep (S := S) (P := P) vs
  have hstr := primrec₂_evalStructStep (V := V) (S := S) (P := P)
  have hevalStep : Primrec₂ (evalStep (S := S) (P := P) vs L Th) := by
    have hps : Primrec (proofStepEquiv S P) :=
      Primrec.encode_iff.mp (Primrec.encode.of_eq fun _ ↦ rfl)
    have hbase₂ : Primrec₂ fun (_ : List (ListSequent S P)) (b : BaseStep S P) ↦
        evalBaseStep vs L Th b := Primrec₂.mk <| hbase.comp Primrec.snd
    have hsum := primrec₂_sumCasesOn hbase₂ (primrec₂_sumCasesOn hmod hstr)
    refine (hsum.comp Primrec.fst (hps.comp Primrec.snd)).to₂.of_eq fun acc st ↦ ?_
    cases st <;> rfl
  have hstep : Primrec₂ (stepTrace (S := S) (P := P) vs L Th) := by
    refine Primrec₂.mk <| Primrec.option_bind Primrec.fst ?_
    exact (Primrec.option_map
      (hevalStep.comp Primrec.snd (Primrec.snd.comp Primrec.fst))
      (Primrec.list_concat.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂
  have haux : Primrec (evalTraceAux (S := S) (P := P) vs L Th) :=
    Primrec.list_foldl Primrec.id (Primrec.const (some []))
      (hstep.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  have htr : Primrec (evalTrace (S := S) (P := P) vs L Th) :=
    Primrec.option_bind haux (primrec_list_getLast?.comp Primrec.snd).to₂
  have hpred : ComputablePred fun p : ListSequent S P × List (ProofStep S P) ↦
      evalTrace vs L Th p.2 = some p.1 :=
    (Primrec.eq.comp (htr.comp Primrec.snd) (Primrec.option_some.comp Primrec.fst)).computablePred
  refine (rePred_exists_primcodable
    (q := fun s tr ↦ evalTrace vs L Th tr = some s) hpred).of_eq fun s ↦ ?_
  exact ⟨fun ⟨tr, h⟩ ↦ evalTrace_sound hvs h, fun hd ↦ evalTrace_complete hvs hd⟩

end ProofTraceRE

end ProofTrace

end Papers.arxiv_2501_00489
