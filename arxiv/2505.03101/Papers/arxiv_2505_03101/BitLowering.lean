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

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Papers.arxiv_2505_03101.CircuitCombinators

import Mathlib.Tactic.Ring

/-!
# Bit-Level Circuit Lowering over an $\mathbb{F}_2$-Basis

Bit-level lowering of straight-line arithmetic circuits over finite-dimensional
$\mathbb{F}_2$-algebras to straight-line bit circuits over $\mathbb{F}_2 = \mathrm{ZMod}\, 2$.

## Main declarations

- `Papers.«arxiv-2505.03101».lowerToBitCircuit`: lowers an arithmetic circuit over
  `Module.Basis (Fin d) (ZMod 2) K` to a bit-level circuit with exact gate count
  `C.addCount * d + C.mulCount * mulGadget.totalCount` (`lowerToBitCircuit_eval`,
  `lowerToBitCircuit_mulCount`, `lowerToBitCircuit_addCount`, `lowerToBitCircuit_totalCount`).

## Source correspondence

Supports the bit-operation complexity accounting over $\mathrm{GF}(2^{2^L})$ in
`main.tex` (Section 5).
-/

public section

namespace Papers.arxiv_2505_03101

open Finset

private lemma card_filter_fin_succ {n : ℕ} (p : Fin (n + 1) → Prop) [DecidablePred p] :
    #{k : Fin (n + 1) | p k} =
      #{i : Fin n | p i.castSucc} + if p (Fin.last n) then 1 else 0 := by
  simp only [Finset.card_filter, Fin.sum_univ_castSucc]

/-! ### Bit-Level Lowering over an F2-Basis -/

section BitLowering

variable {K α β : Type*} {d : ℕ} [CommRing K] [Algebra (ZMod 2) K]

private noncomputable def lowerWire {m s : ℕ} (b : Module.Basis (Fin d) (ZMod 2) K)
    (gateOut : Fin m × Fin d → ArithWire (ZMod 2) (α × Fin d) s) :
    ArithWire K α m → Fin d → ArithWire (ZMod 2) (α × Fin d) s
  | .const c => fun j ↦ .const (b.repr c j)
  | .input x => fun j ↦ .input (x, j)
  | .gate i => fun j ↦ gateOut (i, j)

private lemma lowerWire_evalVal (b : Module.Basis (Fin d) (ZMod 2) K)
    {m : ℕ} {P : ArithCircuit (ZMod 2) (α × Fin d) (Fin m × Fin d)}
    (v : α → K) (prevK : Fin m → K)
    (hP : ∀ i : Fin m, ∀ j : Fin d,
      P.eval (fun p ↦ b.repr (v p.1) p.2) (i, j) = b.repr (prevK i) j)
    (w : ArithWire K α m) (j : Fin d) :
    P.wireVal (fun p ↦ b.repr (v p.1) p.2) le_rfl (lowerWire b P.outputs w j) =
      b.repr (w.evalVal v prevK) j := by
  cases w with
  | const c => simp [lowerWire]
  | input x => simp [lowerWire]
  | gate i => rw [lowerWire, ← ArithCircuit.eval_def]; exact hP i j

private noncomputable def lowerStep (b : Module.Basis (Fin d) (ZMod 2) K)
    (mulGadget : ArithCircuit (ZMod 2) (Fin d ⊕ Fin d) (Fin d))
    {m s : ℕ} (gateOut : Fin m × Fin d → ArithWire (ZMod 2) (α × Fin d) s) :
    ArithGate K α m →
      ArithCircuit (ZMod 2) (Fin d ⊕ Fin d) (Fin d) ×
        (Fin d ⊕ Fin d → ArithWire (ZMod 2) (α × Fin d) s)
  | .add w₁ w₂ =>
    (ArithCircuit.pointwiseAdd (Fin d), Sum.elim (lowerWire b gateOut w₁) (lowerWire b gateOut w₂))
  | .sub w₁ w₂ =>
    (ArithCircuit.pointwiseSub (Fin d), Sum.elim (lowerWire b gateOut w₁) (lowerWire b gateOut w₂))
  | .mul w₁ w₂ =>
    (mulGadget, Sum.elim (lowerWire b gateOut w₁) (lowerWire b gateOut w₂))

private noncomputable def lowerPrefix (b : Module.Basis (Fin d) (ZMod 2) K)
    (mulGadget : ArithCircuit (ZMod 2) (Fin d ⊕ Fin d) (Fin d)) (C : ArithCircuit K α β) :
    (m : ℕ) → m ≤ C.size → ArithCircuit (ZMod 2) (α × Fin d) (Fin m × Fin d)
  | 0, _ => ⟨0, fun k ↦ Fin.elim0 k, fun p ↦ Fin.elim0 p.1⟩
  | m + 1, hm =>
    let prev := lowerPrefix b mulGadget C m (Nat.le_of_lt hm)
    let st := lowerStep b mulGadget prev.outputs (C.gates ⟨m, hm⟩)
    (ArithCircuit.appendSubst prev st.1 st.2).mapOutput fun p : Fin (m + 1) × Fin d ↦
      p.1.lastCases (motive := fun _ ↦ (Fin m × Fin d) ⊕ Fin d)
        (Sum.inr p.2) (fun i ↦ Sum.inl (i, p.2))

private lemma lowerPrefix_eval (b : Module.Basis (Fin d) (ZMod 2) K)
    (mulGadget : ArithCircuit (ZMod 2) (Fin d ⊕ Fin d) (Fin d))
    (hmul : ∀ (x y : Fin d → ZMod 2) (j : Fin d),
      mulGadget.eval (Sum.elim x y) j = b.repr ((∑ i, x i • b i) * (∑ i, y i • b i)) j)
    (C : ArithCircuit K α β) (v : α → K) :
    ∀ (m : ℕ) (hm : m ≤ C.size) (i : Fin m) (j : Fin d),
      (lowerPrefix b mulGadget C m hm).eval (fun p ↦ b.repr (v p.1) p.2) (i, j) =
        b.repr (C.gateVal v ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩) j
  | 0, _, i, _ => Fin.elim0 i
  | m + 1, hm, i, j => by
    have ih := lowerPrefix_eval b mulGadget hmul C v m (Nat.le_of_lt hm)
    induction i using Fin.lastCases with
    | cast i₀ =>
      simp only [lowerPrefix, ArithCircuit.eval_mapOutput, Function.comp_apply,
        Fin.lastCases_castSucc, ArithCircuit.eval_appendSubst, Sum.elim_inl]
      exact ih i₀ j
    | last =>
      simp only [lowerPrefix, ArithCircuit.eval_mapOutput, Function.comp_apply,
        Fin.lastCases_last, ArithCircuit.eval_appendSubst, Sum.elim_inr]
      have hlast : (⟨↑(Fin.last m), Nat.lt_of_lt_of_le (Fin.last m).isLt hm⟩ : Fin C.size) =
          ⟨m, hm⟩ := rfl
      rw [hlast, ArithCircuit.gateVal_eq]
      let prev := lowerPrefix b mulGadget C m (Nat.le_of_lt hm)
      let prevK : Fin m → K := fun i₀ ↦ C.gateVal v ⟨i₀.val, Nat.lt_trans i₀.isLt hm⟩
      cases hcm : C.gates ⟨m, hm⟩ with
      | add w₁ w₂ =>
        simp only [lowerStep, ArithCircuit.eval_pointwiseAdd, Sum.elim_inl, Sum.elim_inr,
          ArithGate.evalVal_add, map_add, Finsupp.coe_add, Pi.add_apply]
        rw [lowerWire_evalVal b v prevK ih w₁ j, lowerWire_evalVal b v prevK ih w₂ j]
      | sub w₁ w₂ =>
        simp only [lowerStep, ArithCircuit.eval_pointwiseSub, Sum.elim_inl, Sum.elim_inr,
          ArithGate.evalVal_sub, map_sub, Finsupp.coe_sub, Pi.sub_apply]
        rw [lowerWire_evalVal b v prevK ih w₁ j, lowerWire_evalVal b v prevK ih w₂ j]
      | mul w₁ w₂ =>
        simp only [lowerStep, ArithGate.evalVal_mul]
        have hsum : (fun y ↦ prev.wireVal (fun p ↦ b.repr (v p.1) p.2) le_rfl
            (Sum.elim (lowerWire b prev.outputs w₁) (lowerWire b prev.outputs w₂) y)) =
            Sum.elim (fun r ↦ b.repr (w₁.evalVal v prevK) r)
              (fun r ↦ b.repr (w₂.evalVal v prevK) r) := by
          ext s; rcases s with r | r
          · exact lowerWire_evalVal b v prevK ih w₁ r
          · exact lowerWire_evalVal b v prevK ih w₂ r
        rw [hsum, hmul, b.sum_repr, b.sum_repr]

private lemma lowerPrefix_mulCount (b : Module.Basis (Fin d) (ZMod 2) K)
    (mulGadget : ArithCircuit (ZMod 2) (Fin d ⊕ Fin d) (Fin d)) (C : ArithCircuit K α β) :
    ∀ (m : ℕ) (hm : m ≤ C.size),
      (lowerPrefix b mulGadget C m hm).mulCount =
        #{k : Fin m | (C.gates ⟨k.val, Nat.lt_of_lt_of_le k.isLt hm⟩).isMul} * mulGadget.mulCount
  | 0, _ => by
    rw [ArithCircuit.mulCount_eq_zero_of_forall (fun k ↦ Fin.elim0 k),
      Finset.filter_eq_empty_iff.mpr (fun k _ ↦ Fin.elim0 k), Finset.card_empty, Nat.zero_mul]
  | m + 1, hm => by
    have ih := lowerPrefix_mulCount b mulGadget C m (Nat.le_of_lt hm)
    simp only [lowerPrefix, ArithCircuit.mulCount_mapOutput, ArithCircuit.mulCount_appendSubst]
    rw [ih, card_filter_fin_succ]
    cases hcm : C.gates ⟨m, hm⟩ with
    | add _ _ => simp [lowerStep, hcm]
    | sub _ _ => simp [lowerStep, hcm]
    | mul _ _ => simp [lowerStep, hcm, Nat.add_mul]

private lemma lowerPrefix_addCount (b : Module.Basis (Fin d) (ZMod 2) K)
    (mulGadget : ArithCircuit (ZMod 2) (Fin d ⊕ Fin d) (Fin d)) (C : ArithCircuit K α β) :
    ∀ (m : ℕ) (hm : m ≤ C.size),
      (lowerPrefix b mulGadget C m hm).addCount =
        #{k : Fin m | (C.gates ⟨k.val, Nat.lt_of_lt_of_le k.isLt hm⟩).isAdd} * d +
          #{k : Fin m | (C.gates ⟨k.val, Nat.lt_of_lt_of_le k.isLt hm⟩).isMul} *
            mulGadget.addCount
  | 0, _ => by
    rw [ArithCircuit.addCount_eq_zero_of_forall (fun k ↦ Fin.elim0 k),
      Finset.filter_eq_empty_iff.mpr (fun k _ ↦ Fin.elim0 k),
      Finset.filter_eq_empty_iff.mpr (fun k _ ↦ Fin.elim0 k)]; simp
  | m + 1, hm => by
    have ih := lowerPrefix_addCount b mulGadget C m (Nat.le_of_lt hm)
    simp only [lowerPrefix, ArithCircuit.addCount_mapOutput, ArithCircuit.addCount_appendSubst]
    rw [ih, card_filter_fin_succ, card_filter_fin_succ]
    cases hcm : C.gates ⟨m, hm⟩ with
    | add _ _ => simp [lowerStep, hcm]; ring
    | sub _ _ => simp [lowerStep, hcm]; ring
    | mul _ _ => simp [lowerStep, hcm]; ring

/-- Lowers an arithmetic circuit $C$ over a finite-dimensional $\mathbb{F}_2$-algebra $K$ to a
bit-level circuit over $\mathrm{ZMod}\, 2$. -/
noncomputable def lowerToBitCircuit (b : Module.Basis (Fin d) (ZMod 2) K)
    (mulGadget : ArithCircuit (ZMod 2) (Fin d ⊕ Fin d) (Fin d))
    (C : ArithCircuit K α β) : ArithCircuit (ZMod 2) (α × Fin d) (β × Fin d) :=
  let P := lowerPrefix b mulGadget C C.size le_rfl
  { size := P.size, gates := P.gates, outputs p := lowerWire b P.outputs (C.outputs p.1) p.2 }

/-- Correctness of bit-level lowering: `lowerToBitCircuit` computes the basis coordinates of
`C.eval v` whenever `mulGadget` implements multiplication in the basis `b`. -/
theorem lowerToBitCircuit_eval (b : Module.Basis (Fin d) (ZMod 2) K)
    (mulGadget : ArithCircuit (ZMod 2) (Fin d ⊕ Fin d) (Fin d))
    (hmul : ∀ (x y : Fin d → ZMod 2) (j : Fin d),
      mulGadget.eval (Sum.elim x y) j = b.repr ((∑ i, x i • b i) * (∑ i, y i • b i)) j)
    (C : ArithCircuit K α β) (v : α → K) (y : β) (j : Fin d) :
    (lowerToBitCircuit b mulGadget C).eval (fun p ↦ b.repr (v p.1) p.2) (y, j) =
      b.repr (C.eval v y) j := by
  let P := lowerPrefix b mulGadget C C.size le_rfl
  have hpref : ∀ (i : Fin C.size) (r : Fin d),
      P.eval (fun p ↦ b.repr (v p.1) p.2) (i, r) = b.repr (C.gateVal v i) r :=
    fun i r ↦ lowerPrefix_eval b mulGadget hmul C v C.size le_rfl i r
  have hwire := lowerWire_evalVal b v (fun i ↦ C.gateVal v i) hpref (C.outputs y) j
  rw [ArithCircuit.eval_def, ArithCircuit.wireVal_def]; dsimp only [lowerToBitCircuit]
  rw [ArithCircuit.eval_def]; refine Eq.trans ?_ hwire
  rw [ArithCircuit.wireVal_def]; congr 1; ext k
  exact ArithCircuit.gateVal_congr_prefix (C₁ := lowerToBitCircuit b mulGadget C) (C₂ := P)
    le_rfl le_rfl (fun _ _ ↦ rfl) _ k.val k.isLt

/-- Exact multiplicative gate count of `lowerToBitCircuit`. -/
theorem lowerToBitCircuit_mulCount (b : Module.Basis (Fin d) (ZMod 2) K)
    (mulGadget : ArithCircuit (ZMod 2) (Fin d ⊕ Fin d) (Fin d)) (C : ArithCircuit K α β) :
    (lowerToBitCircuit b mulGadget C).mulCount = C.mulCount * mulGadget.mulCount := by
  have h := lowerPrefix_mulCount b mulGadget C C.size le_rfl
  have hl : (lowerToBitCircuit b mulGadget C).mulCount =
      (lowerPrefix b mulGadget C C.size le_rfl).mulCount := by
    rw [ArithCircuit.mulCount_def, ArithCircuit.mulCount_def]; rfl
  rw [hl, h, ArithCircuit.mulCount_def]
  congr 1

/-- Exact additive gate count of `lowerToBitCircuit`. -/
theorem lowerToBitCircuit_addCount (b : Module.Basis (Fin d) (ZMod 2) K)
    (mulGadget : ArithCircuit (ZMod 2) (Fin d ⊕ Fin d) (Fin d)) (C : ArithCircuit K α β) :
    (lowerToBitCircuit b mulGadget C).addCount =
      C.addCount * d + C.mulCount * mulGadget.addCount := by
  have h := lowerPrefix_addCount b mulGadget C C.size le_rfl
  have hl : (lowerToBitCircuit b mulGadget C).addCount =
      (lowerPrefix b mulGadget C C.size le_rfl).addCount := by
    rw [ArithCircuit.addCount_def, ArithCircuit.addCount_def]; rfl
  rw [hl, h, ArithCircuit.addCount_def, ArithCircuit.mulCount_def]
  congr 1

/-- Exact total bit-gate count of `lowerToBitCircuit`. -/
theorem lowerToBitCircuit_totalCount (b : Module.Basis (Fin d) (ZMod 2) K)
    (mulGadget : ArithCircuit (ZMod 2) (Fin d ⊕ Fin d) (Fin d)) (C : ArithCircuit K α β) :
    (lowerToBitCircuit b mulGadget C).totalCount =
      C.addCount * d + C.mulCount * mulGadget.totalCount := by
  rw [ArithCircuit.totalCount_def, lowerToBitCircuit_addCount, lowerToBitCircuit_mulCount,
    ArithCircuit.totalCount_def, Nat.mul_add]; omega

end BitLowering

end Papers.arxiv_2505_03101

end
