module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunlei Liu, "Multiplication of polynomials
   over the binary field", arXiv:2505.03101v1, https://arxiv.org/abs/2505.03101v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Fin
public import Papers.arxiv_2505_03101.Circuit

import Mathlib.Data.Fintype.Sum

/-!
# Straight-Line Arithmetic Circuit Combinators

Composable circuit combinators (`const`, `proj`, `id`, `var`, `singleGate`, `mapInput`, `mapOutput`,
`appendSubst`, `compose`, `pair`, `concatFin`, `concatFinVec`, `sumFin`, `pointwiseAdd`,
`pointwiseSub`, `pointwiseMul`) with exact evaluation and gate-count laws.

## Main declarations

- `Papers.«arxiv-2505.03101».ArithCircuit.const`, `constWire`, `proj`, `id`, `var`, `singleGate`,
  `singleAdd`, `singleSub`, `singleMul`, `mapInput`, `mapOutput`: zero- and single-gate circuits
  and wire relabelings.
- `Papers.«arxiv-2505.03101».ArithCircuit.appendSubst`, `compose`, `pair`, `concatFin`,
  `concatFinVec`, `sumFin`, `pointwiseOp`, `pointwiseAdd`, `pointwiseSub`, `pointwiseMul`:
  sequential, parallel, summation, and coordinatewise circuit combinators.

## Source correspondence

Supports the arithmetic and bit-operation complexity accounting in
`main.tex` (Sections 2–5).
-/

@[expose] public section

namespace Papers.arxiv_2505_03101

open Finset

namespace ArithCircuit

private lemma card_filter_fin_one (p : Fin 1 → Prop) [DecidablePred p] :
    #{k : Fin 1 | p k} = if p 0 then 1 else 0 := by
  by_cases h : p 0
  · rw [ite_eq_left h, Finset.card_eq_one]; exact ⟨0, by ext k; simp [Fin.eq_zero k, h]⟩
  · rw [ite_eq_right h, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k _; rwa [Fin.eq_zero k]

private lemma card_filter_fin_add {m n : ℕ} (p : Fin (m + n) → Prop) [DecidablePred p] :
    #{k : Fin (m + n) | p k} =
      #{i : Fin m | p (Fin.castAdd n i)} + #{j : Fin n | p (Fin.natAdd m j)} := by
  let e : {i : Fin m // p (Fin.castAdd n i)} ⊕ {j : Fin n // p (Fin.natAdd m j)} ≃
      {k : Fin (m + n) // p k} :=
    { toFun | .inl ⟨i, hi⟩ => ⟨Fin.castAdd n i, hi⟩ | .inr ⟨j, hj⟩ => ⟨Fin.natAdd m j, hj⟩
      invFun k :=
        if hk : k.1.val < m then .inl ⟨⟨k.1.val, hk⟩, k.2⟩
        else .inr ⟨⟨k.1.val - m, by omega⟩, by
          have : Fin.natAdd m ⟨k.1.val - m, by omega⟩ = k.1 :=
            Fin.ext (Nat.add_sub_of_le (Nat.not_lt.mp hk))
          exact this.symm ▸ k.2⟩
      left_inv s := by
        rcases s with ⟨⟨i, hi⟩, _⟩ | ⟨⟨j, hj⟩, _⟩
        · simp [hi]
        · simp [show ¬ m + j < m by omega]
      right_inv k := by
        rcases k with ⟨⟨k, hk⟩, _⟩; by_cases h : k < m
        · simp [h]
        · simp [h, Nat.add_sub_of_le (Nat.not_lt.mp h)] }
  simp only [← Fintype.card_subtype]; rw [← Fintype.card_sum, Fintype.card_congr e]

section BasicCombinators

variable {R α β γ δ : Type*}

/-- Zero-gate circuit outputting the constant vector `f : β → R`. -/
def const (f : β → R) : ArithCircuit R α β := ⟨0, fun k ↦ Fin.elim0 k, fun b ↦ .const (f b)⟩

/-- Zero-gate circuit outputting the stage-$0$ wires `w : β → ArithWire R α 0`. -/
def constWire (w : β → ArithWire R α 0) : ArithCircuit R α β := ⟨0, fun k ↦ Fin.elim0 k, w⟩

/-- Zero-gate projection circuit routing input `f b` to output `b`. -/
def proj (f : β → α) : ArithCircuit R α β := ⟨0, fun k ↦ Fin.elim0 k, fun b ↦ .input (f b)⟩

/-- Zero-gate identity circuit on inputs of type $\alpha$. -/
def id (R α : Type*) : ArithCircuit R α α := proj _root_.id

/-- Zero-gate single-output circuit reading input coordinate `x : α`. -/
def var (x : α) : ArithCircuit R α Unit := proj (fun _ ↦ x)

/-- Single-gate circuit executing a stage-$0$ gate `g` and exposing its value. -/
def singleGate (g : ArithGate R α 0) : ArithCircuit R α Unit where
  size := 1
  gates k := g.castLE (Nat.zero_le k.val)
  outputs _ := .gate ⟨0, Nat.zero_lt_one⟩

/-- Single-gate circuit computing the sum of two stage-$0$ wires. -/
def singleAdd (w₁ w₂ : ArithWire R α 0) : ArithCircuit R α Unit := singleGate (.add w₁ w₂)

/-- Single-gate circuit computing the difference of two stage-$0$ wires. -/
def singleSub (w₁ w₂ : ArithWire R α 0) : ArithCircuit R α Unit := singleGate (.sub w₁ w₂)

/-- Single-gate circuit computing the product of two stage-$0$ wires. -/
def singleMul (w₁ w₂ : ArithWire R α 0) : ArithCircuit R α Unit := singleGate (.mul w₁ w₂)

/-- Pulls back circuit `C` along an input relabeling `f : α → γ`. -/
def mapInput (f : α → γ) (C : ArithCircuit R α β) : ArithCircuit R γ β where
  size := C.size
  gates k := (C.gates k).mapInput f
  outputs b := (C.outputs b).mapInput f

/-- Reindexes the outputs of circuit `C` along `g : δ → β`. -/
def mapOutput (g : δ → β) (C : ArithCircuit R α β) : ArithCircuit R α δ where
  size := C.size
  gates := C.gates
  outputs d := C.outputs (g d)

section BasicLemmas

/-- Definitional expansion of `const`. -/
lemma const_def (f : β → R) :
    (const f : ArithCircuit R α β) = ⟨0, fun k ↦ Fin.elim0 k, fun b ↦ .const (f b)⟩ := rfl

/-- Definitional expansion of `proj`. -/
lemma proj_def (f : β → α) :
    (proj f : ArithCircuit R α β) = ⟨0, fun k ↦ Fin.elim0 k, fun b ↦ .input (f b)⟩ := rfl

@[simp, grind =] lemma size_const (f : β → R) : (const f : ArithCircuit R α β).size = 0 := rfl

@[simp, grind =] lemma mulCount_const (f : β → R) :
    (const f : ArithCircuit R α β).mulCount = 0 := mulCount_eq_zero_of_forall (fun k ↦ Fin.elim0 k)

@[simp, grind =] lemma addCount_const (f : β → R) :
    (const f : ArithCircuit R α β).addCount = 0 := addCount_eq_zero_of_forall (fun k ↦ Fin.elim0 k)

@[simp, grind =] lemma totalCount_const (f : β → R) :
    (const f : ArithCircuit R α β).totalCount = 0 := by rw [totalCount_def]; simp

@[simp, grind =] lemma eval_const [CommRing R] (f : β → R) (v : α → R) :
    (const f : ArithCircuit R α β).eval v = f := rfl

@[simp, grind =] lemma size_constWire (w : β → ArithWire R α 0) : (constWire w).size = 0 := rfl

@[simp, grind =] lemma mulCount_constWire (w : β → ArithWire R α 0) :
    (constWire w).mulCount = 0 := mulCount_eq_zero_of_forall (fun k ↦ Fin.elim0 k)

@[simp, grind =] lemma addCount_constWire (w : β → ArithWire R α 0) :
    (constWire w).addCount = 0 := addCount_eq_zero_of_forall (fun k ↦ Fin.elim0 k)

@[simp, grind =] lemma totalCount_constWire (w : β → ArithWire R α 0) :
    (constWire w).totalCount = 0 := by rw [totalCount_def]; simp

@[simp, grind =] lemma eval_constWire [CommRing R] (w : β → ArithWire R α 0) (v : α → R) (b : β) :
    (constWire w).eval v b = (w b).evalVal v Fin.elim0 := by
  simp only [eval_def, wireVal_def, constWire]; congr 1; ext j; exact Fin.elim0 j

@[simp, grind =] lemma size_proj (f : β → α) : (proj f : ArithCircuit R α β).size = 0 := rfl

@[simp, grind =] lemma mulCount_proj (f : β → α) :
    (proj f : ArithCircuit R α β).mulCount = 0 := mulCount_eq_zero_of_forall (fun k ↦ Fin.elim0 k)

@[simp, grind =] lemma addCount_proj (f : β → α) :
    (proj f : ArithCircuit R α β).addCount = 0 := addCount_eq_zero_of_forall (fun k ↦ Fin.elim0 k)

@[simp, grind =] lemma totalCount_proj (f : β → α) :
    (proj f : ArithCircuit R α β).totalCount = 0 := by rw [totalCount_def]; simp

@[simp, grind =] lemma eval_proj [CommRing R] (f : β → α) (v : α → R) :
    (proj f : ArithCircuit R α β).eval v = v ∘ f := rfl

@[simp, grind =] lemma size_id : (ArithCircuit.id R α).size = 0 := rfl
@[simp, grind =] lemma mulCount_id : (ArithCircuit.id R α).mulCount = 0 := by simp [id]
@[simp, grind =] lemma addCount_id : (ArithCircuit.id R α).addCount = 0 := by simp [id]
@[simp, grind =] lemma totalCount_id : (ArithCircuit.id R α).totalCount = 0 := by simp [id]
@[simp, grind =] lemma eval_id [CommRing R] (v : α → R) : (ArithCircuit.id R α).eval v = v := rfl

@[simp, grind =] lemma size_var (x : α) : (var x : ArithCircuit R α Unit).size = 0 := rfl
@[simp, grind =] lemma mulCount_var (x : α) :
    (var x : ArithCircuit R α Unit).mulCount = 0 := by simp [var]
@[simp, grind =] lemma addCount_var (x : α) :
    (var x : ArithCircuit R α Unit).addCount = 0 := by simp [var]
@[simp, grind =] lemma totalCount_var (x : α) :
    (var x : ArithCircuit R α Unit).totalCount = 0 := by simp [var]
@[simp, grind =] lemma eval_var [CommRing R] (x : α) (v : α → R) :
    (var x : ArithCircuit R α Unit).eval v () = v x := rfl

@[simp, grind =] lemma size_singleGate (g : ArithGate R α 0) : (singleGate g).size = 1 := rfl

@[simp, grind =] lemma mulCount_singleGate (g : ArithGate R α 0) :
    (singleGate g).mulCount = if g.isMul then 1 else 0 := by
  rw [mulCount_def]; dsimp only [singleGate]
  simp only [ArithGate.isMul_castLE]; exact card_filter_fin_one _

@[simp, grind =] lemma addCount_singleGate (g : ArithGate R α 0) :
    (singleGate g).addCount = if g.isAdd then 1 else 0 := by
  rw [addCount_def]; dsimp only [singleGate]
  simp only [ArithGate.isAdd_castLE]; exact card_filter_fin_one _

@[simp, grind =] lemma totalCount_singleGate (g : ArithGate R α 0) :
    (singleGate g).totalCount = 1 := by rw [totalCount_eq_size, size_singleGate]

@[simp, grind =] lemma eval_singleGate [CommRing R] (g : ArithGate R α 0) (v : α → R) :
    (singleGate g).eval v () = g.evalVal v Fin.elim0 := by
  rw [eval_def, wireVal_def]; dsimp only [singleGate]
  rw [ArithWire.evalVal_gate, gateVal_eq]; simp only [ArithGate.evalVal_castLE]
  congr 1; ext j; exact Fin.elim0 j

section Single

variable {w₁ w₂ : ArithWire R α 0}

@[simp, grind =] lemma size_singleAdd : (singleAdd w₁ w₂).size = 1 := rfl
@[simp, grind =] lemma mulCount_singleAdd : (singleAdd w₁ w₂).mulCount = 0 := by simp [singleAdd]
@[simp, grind =] lemma addCount_singleAdd : (singleAdd w₁ w₂).addCount = 1 := by simp [singleAdd]
@[simp, grind =] lemma totalCount_singleAdd :
    (singleAdd w₁ w₂).totalCount = 1 := by simp [singleAdd]
@[simp, grind =] lemma eval_singleAdd [CommRing R] (v : α → R) :
    (singleAdd w₁ w₂).eval v () = w₁.evalVal v Fin.elim0 + w₂.evalVal v Fin.elim0 := by
  simp [singleAdd]

@[simp, grind =] lemma size_singleSub : (singleSub w₁ w₂).size = 1 := rfl
@[simp, grind =] lemma mulCount_singleSub : (singleSub w₁ w₂).mulCount = 0 := by simp [singleSub]
@[simp, grind =] lemma addCount_singleSub : (singleSub w₁ w₂).addCount = 1 := by simp [singleSub]
@[simp, grind =] lemma totalCount_singleSub :
    (singleSub w₁ w₂).totalCount = 1 := by simp [singleSub]
@[simp, grind =] lemma eval_singleSub [CommRing R] (v : α → R) :
    (singleSub w₁ w₂).eval v () = w₁.evalVal v Fin.elim0 - w₂.evalVal v Fin.elim0 := by
  simp [singleSub]

@[simp, grind =] lemma size_singleMul : (singleMul w₁ w₂).size = 1 := rfl
@[simp, grind =] lemma mulCount_singleMul : (singleMul w₁ w₂).mulCount = 1 := by simp [singleMul]
@[simp, grind =] lemma addCount_singleMul : (singleMul w₁ w₂).addCount = 0 := by simp [singleMul]
@[simp, grind =] lemma totalCount_singleMul :
    (singleMul w₁ w₂).totalCount = 1 := by simp [singleMul]
@[simp, grind =] lemma eval_singleMul [CommRing R] (v : α → R) :
    (singleMul w₁ w₂).eval v () = w₁.evalVal v Fin.elim0 * w₂.evalVal v Fin.elim0 := by
  simp [singleMul]

end Single

@[simp, grind =] lemma size_mapInput (f : α → γ) (C : ArithCircuit R α β) :
    (C.mapInput f).size = C.size := rfl

@[simp, grind =] lemma mulCount_mapInput (f : α → γ) (C : ArithCircuit R α β) :
    (C.mapInput f).mulCount = C.mulCount := by
  rw [mulCount_def, mulCount_def]; dsimp only [mapInput]; simp_rw [ArithGate.isMul_mapInput]; rfl

@[simp, grind =] lemma addCount_mapInput (f : α → γ) (C : ArithCircuit R α β) :
    (C.mapInput f).addCount = C.addCount := by
  rw [addCount_def, addCount_def]; dsimp only [mapInput]; simp_rw [ArithGate.isAdd_mapInput]; rfl

@[simp, grind =] lemma totalCount_mapInput (f : α → γ) (C : ArithCircuit R α β) :
    (C.mapInput f).totalCount = C.totalCount := by
  rw [totalCount_def, totalCount_def, addCount_mapInput, mulCount_mapInput]

@[simp, grind =] lemma gateVal_mapInput [CommRing R] (f : α → γ) (C : ArithCircuit R α β)
    (v : γ → R) (k : Fin (C.mapInput f).size) :
    (C.mapInput f).gateVal v k = C.gateVal (v ∘ f) (k.cast (size_mapInput f C)) := by
  induction hn : k.val using Nat.strongRecOn generalizing k with
  | ind n ih =>
    subst hn; rw [gateVal_eq, gateVal_eq]; dsimp only [mapInput, Fin.val_cast]
    rw [ArithGate.evalVal_mapInput]; congr 1; ext j
    exact ih j.val j.isLt ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ rfl

@[simp, grind =] lemma eval_mapInput [CommRing R] (f : α → γ) (C : ArithCircuit R α β)
    (v : γ → R) : (C.mapInput f).eval v = C.eval (v ∘ f) := by
  ext b; rw [eval_def, eval_def, wireVal_def, wireVal_def]; dsimp only [mapInput]
  rw [ArithWire.evalVal_mapInput]; congr 1; ext j
  exact C.gateVal_mapInput f v ⟨j.val, by simp only [size_mapInput]; exact j.isLt⟩

@[simp, grind =] lemma size_mapOutput (g : δ → β) (C : ArithCircuit R α β) :
    (C.mapOutput g).size = C.size := rfl

@[simp, grind =] lemma mulCount_mapOutput (g : δ → β) (C : ArithCircuit R α β) :
    (C.mapOutput g).mulCount = C.mulCount := rfl

@[simp, grind =] lemma addCount_mapOutput (g : δ → β) (C : ArithCircuit R α β) :
    (C.mapOutput g).addCount = C.addCount := rfl

@[simp, grind =] lemma totalCount_mapOutput (g : δ → β) (C : ArithCircuit R α β) :
    (C.mapOutput g).totalCount = C.totalCount := rfl

private lemma gateVal_mapOutput [CommRing R] (g : δ → β) (C : ArithCircuit R α β)
    (v : α → R) (k : Fin C.size) : (C.mapOutput g).gateVal v k = C.gateVal v k :=
  gateVal_congr_prefix (C₁ := C.mapOutput g) (C₂ := C) le_rfl le_rfl (fun _ _ ↦ rfl) v k.val k.isLt

@[simp, grind =] lemma eval_mapOutput [CommRing R] (g : δ → β) (C : ArithCircuit R α β)
    (v : α → R) : (C.mapOutput g).eval v = (C.eval v) ∘ g := by
  ext d; rw [eval_def, Function.comp_apply, eval_def, wireVal_def, wireVal_def]
  dsimp only [mapOutput]; congr 1; ext j; exact C.gateVal_mapOutput g v j

end BasicLemmas

end BasicCombinators

section WiringCombinators

variable {R α β γ δ β₁ β₂ : Type*}

/-- Appends $G$ after $C$ with $G$'s inputs wired to `inWires`, exposing both outputs. -/
def appendSubst (C : ArithCircuit R α β) (G : ArithCircuit R γ δ)
    (inWires : γ → ArithWire R α C.size) : ArithCircuit R α (β ⊕ δ) where
  size := C.size + G.size
  gates k :=
    if hk : k.val < C.size then C.gates ⟨k.val, hk⟩
    else
      (((G.gates ⟨k.val - C.size, by omega⟩).shiftGates C.size).substInput
        (fun y ↦ (inWires y).castLE (Nat.le_add_right C.size (k.val - C.size)))).castLE
        (Nat.add_sub_of_le (Nat.not_lt.mp hk)).le
  outputs
    | .inl b => (C.outputs b).castLE (Nat.le_add_right C.size G.size)
    | .inr d =>
      ((G.outputs d).shiftGates C.size).substInput
        (fun y ↦ (inWires y).castLE (Nat.le_add_right C.size G.size))

@[simp, grind =] lemma size_appendSubst (C : ArithCircuit R α β) (G : ArithCircuit R γ δ)
    (inWires : γ → ArithWire R α C.size) : (appendSubst C G inWires).size = C.size + G.size := rfl

private lemma gates_appendSubst_left (C : ArithCircuit R α β) (G : ArithCircuit R γ δ)
    (inWires : γ → ArithWire R α C.size) (k : Fin (appendSubst C G inWires).size)
    (hk : k.val < C.size) : (appendSubst C G inWires).gates k = C.gates ⟨k.val, hk⟩ := by
  simp only [appendSubst, hk, ↓reduceDIte]

private lemma gates_appendSubst_add (C : ArithCircuit R α β) (G : ArithCircuit R γ δ)
    (inWires : γ → ArithWire R α C.size) (m : ℕ) (hm : m < G.size) :
    (appendSubst C G inWires).gates ⟨C.size + m, by simp only [size_appendSubst]; omega⟩ =
      ((G.gates ⟨m, hm⟩).shiftGates C.size).substInput
        (fun y ↦ (inWires y).castLE (Nat.le_add_right C.size m)) := by
  have hnot : ¬ C.size + m < C.size := by omega
  simp only [appendSubst, hnot, ↓reduceDIte]; generalize_proofs hp₁ hp₂ hp₃
  revert hp₁ hp₂ hp₃; rw [Nat.add_sub_cancel_left]; intro _ _ _; exact ArithGate.castLE_rfl _

private lemma gates_appendSubst_natAdd (C : ArithCircuit R α β) (G : ArithCircuit R γ δ)
    (inWires : γ → ArithWire R α C.size) (j : Fin G.size) :
    (appendSubst C G inWires).gates (Fin.natAdd C.size j) =
      ((G.gates j).shiftGates C.size).substInput
        (fun y ↦ (inWires y).castLE (Nat.le_add_right C.size j.val)) :=
  gates_appendSubst_add C G inWires j.val j.isLt

private lemma gateVal_appendSubst_left [CommRing R] (C : ArithCircuit R α β)
    (G : ArithCircuit R γ δ) (inWires : γ → ArithWire R α C.size) (v : α → R) (i : Fin C.size) :
    (appendSubst C G inWires).gateVal v ⟨i.val, by simp only [size_appendSubst]; omega⟩ =
      C.gateVal v i :=
  gateVal_congr_prefix (by simp only [size_appendSubst]; omega :
      C.size ≤ (appendSubst C G inWires).size) le_rfl
    (fun m hm ↦ gates_appendSubst_left C G inWires ⟨m, by simp; omega⟩ hm) v i.val i.isLt

private lemma gateVal_appendSubst_right [CommRing R] (C : ArithCircuit R α β)
    (G : ArithCircuit R γ δ) (inWires : γ → ArithWire R α C.size) (v : α → R) (i : Fin G.size) :
    (appendSubst C G inWires).gateVal v ⟨C.size + i.val, by simp only [size_appendSubst]; omega⟩ =
      G.gateVal (fun y ↦ C.wireVal v le_rfl (inWires y)) i := by
  obtain ⟨n, hn⟩ := i; dsimp only
  induction n using Nat.strongRecOn with
  | ind m ih =>
    rw [gateVal_eq, gateVal_eq, gates_appendSubst_add C G inWires m hn]
    rw [ArithGate.evalVal_substInput, ArithGate.evalVal_shiftGates]
    congr 1
    · ext y; rw [ArithWire.evalVal_castLE, wireVal_def]
      congr 1; ext j; exact gateVal_appendSubst_left C G inWires v j
    · ext j; exact ih j.val j.isLt (Nat.lt_trans j.isLt hn)

@[simp, grind =] lemma eval_appendSubst [CommRing R] (C : ArithCircuit R α β)
    (G : ArithCircuit R γ δ) (inWires : γ → ArithWire R α C.size) (v : α → R) :
    (appendSubst C G inWires).eval v =
      Sum.elim (C.eval v) (G.eval (fun y ↦ C.wireVal v le_rfl (inWires y))) := by
  ext s; rcases s with b | d
  · simp only [eval_def, wireVal_def, appendSubst, ArithWire.evalVal_castLE, Sum.elim_inl]
    congr 1; ext j; exact gateVal_appendSubst_left C G inWires v j
  · simp only [eval_def, wireVal_def, appendSubst, Sum.elim_inr,
      ArithWire.evalVal_substInput, ArithWire.evalVal_shiftGates]
    congr 1
    · ext y; rw [ArithWire.evalVal_castLE]
      congr 1; ext j; exact gateVal_appendSubst_left C G inWires v j
    · ext j; exact gateVal_appendSubst_right C G inWires v j

private lemma count_appendSubst (C : ArithCircuit R α β) (G : ArithCircuit R γ δ)
    (inWires : γ → ArithWire R α C.size) (p : ∀ {k}, ArithGate R α k → Bool)
    (q : ∀ {k}, ArithGate R γ k → Bool)
    (hshift : ∀ {k} (g : ArithGate R γ k),
      p ((g.shiftGates C.size).substInput
        (fun y ↦ (inWires y).castLE (Nat.le_add_right C.size k))) = q g) :
    #{k : Fin (appendSubst C G inWires).size | p ((appendSubst C G inWires).gates k)} =
      #{i : Fin C.size | p (C.gates i)} + #{j : Fin G.size | q (G.gates j)} := by
  change #{k : Fin (C.size + G.size) | p ((appendSubst C G inWires).gates k)} = _
  rw [card_filter_fin_add]; congr 1
  · refine Finset.card_bij (fun i _ ↦ i) ?_ (fun _ _ _ _ h ↦ h) ?_
    · intro i hi; simp only [mem_filter, mem_univ, true_and] at hi ⊢
      rwa [gates_appendSubst_left C G inWires (Fin.castAdd G.size i) i.isLt] at hi
    · intro i hi; refine ⟨i, ?_, rfl⟩; simp only [mem_filter, mem_univ, true_and] at hi ⊢
      rwa [gates_appendSubst_left C G inWires (Fin.castAdd G.size i) i.isLt]
  · refine Finset.card_bij (fun j _ ↦ j) ?_ (fun _ _ _ _ h ↦ h) ?_
    · intro j hj; simp only [mem_filter, mem_univ, true_and] at hj ⊢
      rwa [gates_appendSubst_natAdd C G inWires j, hshift] at hj
    · intro j hj; refine ⟨j, ?_, rfl⟩; simp only [mem_filter, mem_univ, true_and] at hj ⊢
      rwa [gates_appendSubst_natAdd C G inWires j, hshift]

@[simp, grind =] lemma mulCount_appendSubst (C : ArithCircuit R α β) (G : ArithCircuit R γ δ)
    (inWires : γ → ArithWire R α C.size) :
    (appendSubst C G inWires).mulCount = C.mulCount + G.mulCount :=
  count_appendSubst C G inWires (fun g ↦ g.isMul) (fun g ↦ g.isMul) (fun _ ↦ by simp)

@[simp, grind =] lemma addCount_appendSubst (C : ArithCircuit R α β) (G : ArithCircuit R γ δ)
    (inWires : γ → ArithWire R α C.size) :
    (appendSubst C G inWires).addCount = C.addCount + G.addCount :=
  count_appendSubst C G inWires (fun g ↦ g.isAdd) (fun g ↦ g.isAdd) (fun _ ↦ by simp)

@[simp, grind =] lemma totalCount_appendSubst (C : ArithCircuit R α β) (G : ArithCircuit R γ δ)
    (inWires : γ → ArithWire R α C.size) :
    (appendSubst C G inWires).totalCount = C.totalCount + G.totalCount := by
  simp only [totalCount_def, addCount_appendSubst, mulCount_appendSubst]; omega

/-- Sequential composition feeding the outputs of `C₁` into the inputs of `C₂`. -/
def compose (C₁ : ArithCircuit R α γ) (C₂ : ArithCircuit R γ β) : ArithCircuit R α β :=
  (appendSubst C₁ C₂ C₁.outputs).mapOutput Sum.inr

@[simp, grind =] lemma size_compose (C₁ : ArithCircuit R α γ) (C₂ : ArithCircuit R γ β) :
    (compose C₁ C₂).size = C₁.size + C₂.size := rfl

@[simp, grind =] lemma mulCount_compose (C₁ : ArithCircuit R α γ) (C₂ : ArithCircuit R γ β) :
    (compose C₁ C₂).mulCount = C₁.mulCount + C₂.mulCount := by simp [compose]

@[simp, grind =] lemma addCount_compose (C₁ : ArithCircuit R α γ) (C₂ : ArithCircuit R γ β) :
    (compose C₁ C₂).addCount = C₁.addCount + C₂.addCount := by simp [compose]

@[simp, grind =] lemma totalCount_compose (C₁ : ArithCircuit R α γ) (C₂ : ArithCircuit R γ β) :
    (compose C₁ C₂).totalCount = C₁.totalCount + C₂.totalCount := by simp [compose]

@[simp, grind =] lemma eval_compose [CommRing R] (C₁ : ArithCircuit R α γ)
    (C₂ : ArithCircuit R γ β) (v : α → R) : (compose C₁ C₂).eval v = C₂.eval (C₁.eval v) := by
  ext b; simp only [compose, eval_mapOutput, Function.comp_apply, eval_appendSubst, Sum.elim_inr]
  rfl

/-- Parallel pairing of two circuits sharing the same input type $\alpha$. -/
def pair (C₁ : ArithCircuit R α β₁) (C₂ : ArithCircuit R α β₂) : ArithCircuit R α (β₁ ⊕ β₂) :=
  appendSubst C₁ C₂ (fun x ↦ .input x)

@[simp, grind =] lemma size_pair (C₁ : ArithCircuit R α β₁) (C₂ : ArithCircuit R α β₂) :
    (pair C₁ C₂).size = C₁.size + C₂.size := rfl

@[simp, grind =] lemma mulCount_pair (C₁ : ArithCircuit R α β₁) (C₂ : ArithCircuit R α β₂) :
    (pair C₁ C₂).mulCount = C₁.mulCount + C₂.mulCount := by simp [pair]

@[simp, grind =] lemma addCount_pair (C₁ : ArithCircuit R α β₁) (C₂ : ArithCircuit R α β₂) :
    (pair C₁ C₂).addCount = C₁.addCount + C₂.addCount := by simp [pair]

@[simp, grind =] lemma totalCount_pair (C₁ : ArithCircuit R α β₁) (C₂ : ArithCircuit R α β₂) :
    (pair C₁ C₂).totalCount = C₁.totalCount + C₂.totalCount := by simp [pair]

@[simp, grind =] lemma eval_pair [CommRing R] (C₁ : ArithCircuit R α β₁)
    (C₂ : ArithCircuit R α β₂) (v : α → R) :
    (pair C₁ C₂).eval v = Sum.elim (C₁.eval v) (C₂.eval v) := by
  ext s; rcases s with b₁ | b₂ <;> simp [pair]

/-- Parallel concatenation of a `Fin n`-indexed family of circuits sharing inputs $\alpha$. -/
def concatFin : {n : ℕ} → {β : Fin n → Type*} →
    ((i : Fin n) → ArithCircuit R α (β i)) → ArithCircuit R α ((i : Fin n) × β i)
  | 0, _, _ => ⟨0, fun k ↦ Fin.elim0 k, fun p ↦ Fin.elim0 p.1⟩
  | n + 1, β, C =>
    (pair (concatFin (fun i : Fin n ↦ C i.castSucc)) (C (Fin.last n))).mapOutput
      (fun p : (i : Fin (n + 1)) × β i ↦
        p.1.lastCases (motive := fun i ↦ β i → ((j : Fin n) × β j.castSucc) ⊕ β (Fin.last n))
          (fun b ↦ Sum.inr b) (fun j b ↦ Sum.inl ⟨j, b⟩) p.2)

@[simp, grind =] lemma size_concatFin : {n : ℕ} → {β : Fin n → Type*} →
    (C : (i : Fin n) → ArithCircuit R α (β i)) → (concatFin C).size = ∑ i : Fin n, (C i).size
  | 0, _, _ => by simp [concatFin]
  | n + 1, _, C => by
    simp only [concatFin, size_mapOutput, size_pair, Fin.sum_univ_castSucc]; rw [size_concatFin]

@[simp, grind =] lemma mulCount_concatFin : {n : ℕ} → {β : Fin n → Type*} →
    (C : (i : Fin n) → ArithCircuit R α (β i)) →
    (concatFin C).mulCount = ∑ i : Fin n, (C i).mulCount
  | 0, _, _ => mulCount_eq_zero_of_forall (fun k ↦ Fin.elim0 k)
  | n + 1, _, C => by
    simp only [concatFin, mulCount_mapOutput, mulCount_pair, Fin.sum_univ_castSucc]
    rw [mulCount_concatFin]

@[simp, grind =] lemma addCount_concatFin : {n : ℕ} → {β : Fin n → Type*} →
    (C : (i : Fin n) → ArithCircuit R α (β i)) →
    (concatFin C).addCount = ∑ i : Fin n, (C i).addCount
  | 0, _, _ => addCount_eq_zero_of_forall (fun k ↦ Fin.elim0 k)
  | n + 1, _, C => by
    simp only [concatFin, addCount_mapOutput, addCount_pair, Fin.sum_univ_castSucc]
    rw [addCount_concatFin]

@[simp, grind =] lemma totalCount_concatFin {n : ℕ} {β : Fin n → Type*}
    (C : (i : Fin n) → ArithCircuit R α (β i)) :
    (concatFin C).totalCount = ∑ i : Fin n, (C i).totalCount := by
  simp only [totalCount_def, addCount_concatFin, mulCount_concatFin, Finset.sum_add_distrib]

@[simp, grind =] lemma eval_concatFin [CommRing R] : {n : ℕ} → {β : Fin n → Type*} →
    (C : (i : Fin n) → ArithCircuit R α (β i)) → (v : α → R) → (i : Fin n) → (b : β i) →
    (concatFin C).eval v ⟨i, b⟩ = (C i).eval v b
  | 0, _, _, _, i, _ => Fin.elim0 i
  | n + 1, _, C, v, i, b => by
    induction i using Fin.lastCases with
    | last => simp [concatFin]
    | cast j =>
      simp only [concatFin, eval_mapOutput, Function.comp_apply, Fin.lastCases_castSucc,
        eval_pair, Sum.elim_inl]
      exact eval_concatFin (fun i : Fin n ↦ C i.castSucc) v j b

/-- Concatenates `n` single-output circuits into a vector-output circuit indexed by `Fin n`. -/
def concatFinVec {n : ℕ} (C : Fin n → ArithCircuit R α Unit) : ArithCircuit R α (Fin n) :=
  (concatFin C).mapOutput (fun i ↦ ⟨i, ()⟩)

@[simp, grind =] lemma size_concatFinVec {n : ℕ} (C : Fin n → ArithCircuit R α Unit) :
    (concatFinVec C).size = ∑ i : Fin n, (C i).size := by simp [concatFinVec]

@[simp, grind =] lemma mulCount_concatFinVec {n : ℕ} (C : Fin n → ArithCircuit R α Unit) :
    (concatFinVec C).mulCount = ∑ i : Fin n, (C i).mulCount := by simp [concatFinVec]

@[simp, grind =] lemma addCount_concatFinVec {n : ℕ} (C : Fin n → ArithCircuit R α Unit) :
    (concatFinVec C).addCount = ∑ i : Fin n, (C i).addCount := by simp [concatFinVec]

@[simp, grind =] lemma totalCount_concatFinVec {n : ℕ} (C : Fin n → ArithCircuit R α Unit) :
    (concatFinVec C).totalCount = ∑ i : Fin n, (C i).totalCount := by simp [concatFinVec]

@[simp, grind =] lemma eval_concatFinVec [CommRing R] {n : ℕ} (C : Fin n → ArithCircuit R α Unit)
    (v : α → R) (i : Fin n) : (concatFinVec C).eval v i = (C i).eval v () := by simp [concatFinVec]

/-- Circuit summing `n` inputs using `n - 1` addition gates and `0` multiplication gates. -/
def sumFin {R : Type*} [Zero R] : (n : ℕ) → ArithCircuit R (Fin n) Unit
  | 0 => const (fun _ ↦ (0 : R))
  | 1 => var (0 : Fin 1)
  | m + 2 =>
    compose (pair ((sumFin (m + 1)).mapInput Fin.castSucc) (var (Fin.last (m + 1))))
      (singleAdd (.input (Sum.inl ())) (.input (Sum.inr ())))

@[simp, grind =] lemma mulCount_sumFin {R : Type*} [Zero R] :
    (n : ℕ) → (sumFin (R := R) n).mulCount = 0
  | 0 => by simp [sumFin]
  | 1 => by simp [sumFin]
  | m + 2 => by simp [sumFin, mulCount_sumFin]

@[simp, grind =] lemma addCount_sumFin {R : Type*} [Zero R] :
    (n : ℕ) → (sumFin (R := R) n).addCount = n - 1
  | 0 => by simp [sumFin]
  | 1 => by simp [sumFin]
  | m + 2 => by
    simp only [sumFin, addCount_compose, addCount_pair, addCount_mapInput, addCount_var,
      addCount_singleAdd, addCount_sumFin (m + 1)]; omega

@[simp, grind =] lemma totalCount_sumFin {R : Type*} [Zero R] (n : ℕ) :
    (sumFin (R := R) n).totalCount = n - 1 := by simp [totalCount_def]

@[simp, grind =] lemma size_sumFin {R : Type*} [Zero R] (n : ℕ) :
    (sumFin (R := R) n).size = n - 1 := by rw [← totalCount_eq_size, totalCount_sumFin]

/-- Upper bound `addCount (sumFin n) ≤ n - 1`. -/
lemma addCount_sumFin_le {R : Type*} [Zero R] (n : ℕ) : (sumFin (R := R) n).addCount ≤ n - 1 := by
  simp

@[simp, grind =] lemma eval_sumFin [CommRing R] :
    (n : ℕ) → (v : Fin n → R) → (sumFin (R := R) n).eval v () = ∑ i : Fin n, v i
  | 0, _ => by simp [sumFin]
  | 1, v => by simp [sumFin]
  | m + 2, v => by
    simp only [sumFin, eval_compose, eval_pair, eval_mapInput, eval_var, eval_singleAdd,
      ArithWire.evalVal_input, Sum.elim_inl, Sum.elim_inr]
    rw [eval_sumFin (m + 1) (v ∘ Fin.castSucc)]; exact (Fin.sum_univ_castSucc v).symm

/-- Applies a binary gate constructor `op` coordinatewise across two `β`-indexed input vectors. -/
noncomputable def pointwiseOp {R : Type*} (β : Type*) [Fintype β]
    (op : ∀ {k}, ArithWire R (β ⊕ β) k → ArithWire R (β ⊕ β) k → ArithGate R (β ⊕ β) k) :
    ArithCircuit R (β ⊕ β) β :=
  let e := Fintype.equivFin β
  { size := Fintype.card β
    gates k := op (.input (.inl (e.symm k))) (.input (.inr (e.symm k)))
    outputs b := .gate (e b) }

private lemma eval_pointwiseOp [CommRing R] (β : Type*) [Fintype β]
    (op : ∀ {k}, ArithWire R (β ⊕ β) k → ArithWire R (β ⊕ β) k → ArithGate R (β ⊕ β) k)
    (f : R → R → R)
    (hop : ∀ {k} (v : β ⊕ β → R) (prev : Fin k → R) (w₁ w₂ : ArithWire R (β ⊕ β) k),
      (op w₁ w₂).evalVal v prev = f (w₁.evalVal v prev) (w₂.evalVal v prev))
    (v : β ⊕ β → R) (b : β) : (pointwiseOp β op).eval v b = f (v (.inl b)) (v (.inr b)) := by
  rw [eval_def, wireVal_def]; dsimp only [pointwiseOp]
  rw [ArithWire.evalVal_gate, gateVal_eq]; dsimp only
  rw [hop, ArithWire.evalVal_input, ArithWire.evalVal_input]
  rw [show (⟨((Fintype.equivFin β) b).val, _⟩ : Fin (Fintype.card β)) = Fintype.equivFin β b from
    Fin.ext rfl, Equiv.symm_apply_apply]

/-- Circuit computing coordinatewise addition of two `β`-indexed vectors in `Fintype.card β`
addition gates. -/
noncomputable def pointwiseAdd {R : Type*} (β : Type*) [Fintype β] :
    ArithCircuit R (β ⊕ β) β := pointwiseOp β (fun w₁ w₂ ↦ .add w₁ w₂)

/-- Circuit computing coordinatewise subtraction of two `β`-indexed vectors in `Fintype.card β`
subtraction gates. -/
noncomputable def pointwiseSub {R : Type*} (β : Type*) [Fintype β] :
    ArithCircuit R (β ⊕ β) β := pointwiseOp β (fun w₁ w₂ ↦ .sub w₁ w₂)

/-- Circuit computing coordinatewise multiplication of two `β`-indexed vectors in `Fintype.card β`
multiplication gates. -/
noncomputable def pointwiseMul {R : Type*} (β : Type*) [Fintype β] :
    ArithCircuit R (β ⊕ β) β := pointwiseOp β (fun w₁ w₂ ↦ .mul w₁ w₂)

section Pointwise

variable {R : Type*} (β : Type*) [Fintype β]

@[simp, grind =] lemma size_pointwiseAdd : (pointwiseAdd (R := R) β).size = Fintype.card β := rfl

@[simp, grind =] lemma mulCount_pointwiseAdd : (pointwiseAdd (R := R) β).mulCount = 0 :=
  mulCount_eq_zero_of_forall (fun _ ↦ rfl)

@[simp, grind =] lemma addCount_pointwiseAdd :
    (pointwiseAdd (R := R) β).addCount = Fintype.card β := addCount_eq_size_of_forall (fun _ ↦ rfl)

@[simp, grind =] lemma totalCount_pointwiseAdd :
    (pointwiseAdd (R := R) β).totalCount = Fintype.card β := by simp [totalCount_def]

@[simp, grind =] lemma eval_pointwiseAdd [CommRing R] (v : β ⊕ β → R) (b : β) :
    (pointwiseAdd (R := R) β).eval v b = v (.inl b) + v (.inr b) :=
  eval_pointwiseOp β (fun w₁ w₂ ↦ .add w₁ w₂) (· + ·) (fun _ _ _ _ ↦ rfl) v b

@[simp, grind =] lemma size_pointwiseSub : (pointwiseSub (R := R) β).size = Fintype.card β := rfl

@[simp, grind =] lemma mulCount_pointwiseSub : (pointwiseSub (R := R) β).mulCount = 0 :=
  mulCount_eq_zero_of_forall (fun _ ↦ rfl)

@[simp, grind =] lemma addCount_pointwiseSub :
    (pointwiseSub (R := R) β).addCount = Fintype.card β := addCount_eq_size_of_forall (fun _ ↦ rfl)

@[simp, grind =] lemma totalCount_pointwiseSub :
    (pointwiseSub (R := R) β).totalCount = Fintype.card β := by simp [totalCount_def]

@[simp, grind =] lemma eval_pointwiseSub [CommRing R] (v : β ⊕ β → R) (b : β) :
    (pointwiseSub (R := R) β).eval v b = v (.inl b) - v (.inr b) :=
  eval_pointwiseOp β (fun w₁ w₂ ↦ .sub w₁ w₂) (· - ·) (fun _ _ _ _ ↦ rfl) v b

@[simp, grind =] lemma size_pointwiseMul : (pointwiseMul (R := R) β).size = Fintype.card β := rfl

@[simp, grind =] lemma mulCount_pointwiseMul :
    (pointwiseMul (R := R) β).mulCount = Fintype.card β := mulCount_eq_size_of_forall (fun _ ↦ rfl)

@[simp, grind =] lemma addCount_pointwiseMul : (pointwiseMul (R := R) β).addCount = 0 :=
  addCount_eq_zero_of_forall (fun _ ↦ rfl)

@[simp, grind =] lemma totalCount_pointwiseMul :
    (pointwiseMul (R := R) β).totalCount = Fintype.card β := by simp [totalCount_def]

@[simp, grind =] lemma eval_pointwiseMul [CommRing R] (v : β ⊕ β → R) (b : β) :
    (pointwiseMul (R := R) β).eval v b = v (.inl b) * v (.inr b) :=
  eval_pointwiseOp β (fun w₁ w₂ ↦ .mul w₁ w₂) (· * ·) (fun _ _ _ _ ↦ rfl) v b

end Pointwise

end WiringCombinators

end ArithCircuit

end Papers.arxiv_2505_03101

end
