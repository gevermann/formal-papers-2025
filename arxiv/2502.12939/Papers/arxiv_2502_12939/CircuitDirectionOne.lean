module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timon Barlag, Nicolas Fröhlich, Teemu
   Hankala, Miika Hannula, Minna Hirvonen, Vivian Holzapfel, Juha Kontinen, Arne Meier, Laura
   Strieker, "Logic and Computation through the Lens of Semirings", arXiv:2502.12939v1,
   https://arxiv.org/abs/2502.12939v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_12939.ArithmeticCircuits
public import Papers.arxiv_2502_12939.SemiringFOExt
import CslibFrontier.Computability.Circuit.FanIn
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Direction 1 of Theorem `thm:fo_aco`: `FO_K(O, Arb_K) ⊆ FAC⁰_K[O]`

This module formalizes the forward inclusion of Theorem `thm:fo_aco` (`main.tex:1746-1793`):
every `FO(O, Arb_K)` sentence translates to a polynomial-size, constant-depth, bounded-fan-in
arithmetic circuit family in `FAC⁰_K[O]` agreeing on all encoded `K`-interpretations.
-/

public section

namespace Papers.arxiv_2502_12939

universe u

open Cslib.Circuits

section DirectionOne

variable {K : Type u} [CommSemiring K] (bo : BranchOrder K)
variable {τ σ : RelVocab} {O : Set RelOp}

/-- Syntax-tree node count of an `FOExtFormula`. -/
def FOExtFormula.size : FOExtFormula τ σ O → ℕ
  | .eqVar _ _ => 1
  | .neqVar _ _ => 1
  | .relAtom _ _ => 1
  | .negRelAtom _ _ => 1
  | .builtInAtom _ _ => 1
  | .negBuiltInAtom _ _ => 1
  | .and φ ψ => 1 + φ.size + ψ.size
  | .or φ ψ => 1 + φ.size + ψ.size
  | .exists_ _ φ => 1 + φ.size
  | .forall_ _ φ => 1 + φ.size
  | .cmp _ _ φ ψ => 1 + φ.size + ψ.size

/-- Number of quantifiers in an `FOExtFormula`. -/
def FOExtFormula.quantCount : FOExtFormula τ σ O → ℕ
  | .eqVar _ _ => 0
  | .neqVar _ _ => 0
  | .relAtom _ _ => 0
  | .negRelAtom _ _ => 0
  | .builtInAtom _ _ => 0
  | .negBuiltInAtom _ _ => 0
  | .and φ ψ => φ.quantCount + ψ.quantCount
  | .or φ ψ => φ.quantCount + ψ.quantCount
  | .exists_ _ φ => 1 + φ.quantCount
  | .forall_ _ φ => 1 + φ.quantCount
  | .cmp _ _ φ ψ => φ.quantCount + ψ.quantCount

/-- Translate an `FO(O, Arb_K)` formula `ψ` at domain size `m > 0` and partial assignment `s` into
a `Cslib.Circuits.Formula` over `semiringArithSignature K O` with `encLength τ m` inputs
(`main.tex:1768-1789`). -/
noncomputable def formulaToArithFormula (ρ : BuiltInInterp σ K) {m : ℕ} (hm : 0 < m)
    (s : ℕ → Option (Fin m)) :
    FOExtFormula τ σ O → Formula (semiringArithSignature K O) (encLength τ m)
  | .eqVar x y =>
    let c : K := match s x, s y with
      | some a, some b => if a = b then 1 else 0
      | _, _ => 0
    .gate (.const c) Fin.elim0
  | .neqVar x y =>
    let c : K := match s x, s y with
      | some a, some b => if a ≠ b then 1 else 0
      | _, _ => 0
    .gate (.const c) Fin.elim0
  | .relAtom R vs =>
    if h : ∀ i, (s (vs i)).isSome then
      .input ⟨literalIndex τ m ⟨R, true, fun i => (s (vs i)).get (h i)⟩,
        literalIndex_lt_encLength τ hm _⟩
    else .gate (.const 0) Fin.elim0
  | .negRelAtom R vs =>
    if h : ∀ i, (s (vs i)).isSome then
      .input ⟨literalIndex τ m ⟨R, false, fun i => (s (vs i)).get (h i)⟩,
        literalIndex_lt_encLength τ hm _⟩
    else .gate (.const 0) Fin.elim0
  | .builtInAtom P vs =>
    let c : K :=
      if h : ∀ i, (s (vs i)).isSome then ρ m ⟨P, true, fun i => (s (vs i)).get (h i)⟩ else 0
    .gate (.const c) Fin.elim0
  | .negBuiltInAtom P vs =>
    let c : K :=
      if h : ∀ i, (s (vs i)).isSome then ρ m ⟨P, false, fun i => (s (vs i)).get (h i)⟩ else 0
    .gate (.const c) Fin.elim0
  | .and φ ψ =>
    .gate (.mul 2) ![formulaToArithFormula ρ hm s φ, formulaToArithFormula ρ hm s ψ]
  | .or φ ψ =>
    .gate (.add 2) ![formulaToArithFormula ρ hm s φ, formulaToArithFormula ρ hm s ψ]
  | .exists_ x φ =>
    .gate (.add m) fun a => formulaToArithFormula ρ hm (Function.update s x (some a)) φ
  | .forall_ x φ =>
    .gate (.mul m) fun a => formulaToArithFormula ρ hm (Function.update s x (some a)) φ
  | .cmp op hop φ ψ =>
    .gate (.rel op hop) ![formulaToArithFormula ρ hm s φ, formulaToArithFormula ρ hm s ψ]

theorem eval_formulaToArithFormula (ρ : BuiltInInterp σ K) {m : ℕ} (hm : 0 < m)
    (π : KInterp τ (Fin m) K) (s : ℕ → Option (Fin m)) (ψ : FOExtFormula τ σ O) :
    (formulaToArithFormula ρ hm s ψ).eval (semiringArithInterpretation K bo O)
      (fun i => (encodeInterpFin τ π)[i.1]'(by rw [encodeInterpFin_length]; exact i.isLt)) =
      ψ.evalOpt bo π ρ s := by
  induction ψ generalizing s with
  | eqVar x y =>
    simp only [formulaToArithFormula, Formula.eval_gate, semiringArithInterpretation_const,
      FOExtFormula.evalOpt_eqVar]
    cases s x <;> cases s y <;> rfl
  | neqVar x y =>
    simp only [formulaToArithFormula, Formula.eval_gate, semiringArithInterpretation_const,
      FOExtFormula.evalOpt_neqVar]
    cases s x <;> cases s y <;> rfl
  | relAtom R vs =>
    simp only [formulaToArithFormula, FOExtFormula.evalOpt_relAtom]
    split_ifs with h
    · simpa only [Formula.eval_input] using
        getElem_encodeInterpFin_literalIndex τ hm π ⟨R, true, fun i => (s (vs i)).get (h i)⟩
    · simp [Formula.eval_gate]
  | negRelAtom R vs =>
    simp only [formulaToArithFormula, FOExtFormula.evalOpt_negRelAtom]
    split_ifs with h
    · simpa only [Formula.eval_input] using
        getElem_encodeInterpFin_literalIndex τ hm π ⟨R, false, fun i => (s (vs i)).get (h i)⟩
    · simp [Formula.eval_gate]
  | builtInAtom P vs => simp [formulaToArithFormula, Formula.eval_gate]
  | negBuiltInAtom P vs => simp [formulaToArithFormula, Formula.eval_gate]
  | and φ ψ ih1 ih2 =>
    simp only [formulaToArithFormula, FOExtFormula.evalOpt_and, Formula.eval_gate,
      semiringArithInterpretation_mul, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      ih1 s, ih2 s]
  | or φ ψ ih1 ih2 =>
    simp only [formulaToArithFormula, FOExtFormula.evalOpt_or, Formula.eval_gate,
      semiringArithInterpretation_add, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      ih1 s, ih2 s]
  | exists_ x φ ih =>
    simp only [formulaToArithFormula, FOExtFormula.evalOpt_exists_, Formula.eval_gate,
      semiringArithInterpretation_add]
    exact Finset.sum_congr rfl fun a _ => ih (Function.update s x (some a))
  | forall_ x φ ih =>
    simp only [formulaToArithFormula, FOExtFormula.evalOpt_forall_, Formula.eval_gate,
      semiringArithInterpretation_mul]
    exact Finset.prod_congr rfl fun a _ => ih (Function.update s x (some a))
  | cmp op hop φ ψ ih1 ih2 =>
    simp only [formulaToArithFormula, FOExtFormula.evalOpt_cmp, Formula.eval_gate,
      semiringArithInterpretation_rel, Matrix.cons_val_zero, Matrix.cons_val_one, ih1 s, ih2 s]

theorem depth_formulaToArithFormula_le (ρ : BuiltInInterp σ K) {m : ℕ} (hm : 0 < m)
    (s : ℕ → Option (Fin m)) (ψ : FOExtFormula τ σ O) :
    (formulaToArithFormula ρ hm s ψ).depth ≤ ψ.size := by
  induction ψ generalizing s with
  | eqVar _ _ => simp [formulaToArithFormula, FOExtFormula.size]
  | neqVar _ _ => simp [formulaToArithFormula, FOExtFormula.size]
  | relAtom _ _ =>
    simp only [formulaToArithFormula, FOExtFormula.size]
    split_ifs <;> simp
  | negRelAtom _ _ =>
    simp only [formulaToArithFormula, FOExtFormula.size]
    split_ifs <;> simp
  | builtInAtom _ _ => simp [formulaToArithFormula, FOExtFormula.size]
  | negBuiltInAtom _ _ => simp [formulaToArithFormula, FOExtFormula.size]
  | and φ ψ ih1 ih2 =>
    simp only [formulaToArithFormula, Formula.depth, FOExtFormula.size]
    have hsup : Finset.univ.sup (fun j : Fin 2 =>
        (![formulaToArithFormula ρ hm s φ, formulaToArithFormula ρ hm s ψ] j).depth) ≤
        φ.size + ψ.size := by
      refine Finset.sup_le fun j _ => ?_
      fin_cases j
      · exact (ih1 s).trans (Nat.le_add_right _ _)
      · exact (ih2 s).trans (Nat.le_add_left _ _)
    exact (Nat.add_le_add_right hsup 1).trans (by omega)
  | or φ ψ ih1 ih2 =>
    simp only [formulaToArithFormula, Formula.depth, FOExtFormula.size]
    have hsup : Finset.univ.sup (fun j : Fin 2 =>
        (![formulaToArithFormula ρ hm s φ, formulaToArithFormula ρ hm s ψ] j).depth) ≤
        φ.size + ψ.size := by
      refine Finset.sup_le fun j _ => ?_
      fin_cases j
      · exact (ih1 s).trans (Nat.le_add_right _ _)
      · exact (ih2 s).trans (Nat.le_add_left _ _)
    exact (Nat.add_le_add_right hsup 1).trans (by omega)
  | exists_ x φ ih =>
    simp only [formulaToArithFormula, Formula.depth, FOExtFormula.size]
    have hsup : Finset.univ.sup (fun a : Fin m =>
        (formulaToArithFormula ρ hm (Function.update s x (some a)) φ).depth) ≤ φ.size :=
      Finset.sup_le fun a _ => ih _
    exact (Nat.add_le_add_right hsup 1).trans (by omega)
  | forall_ x φ ih =>
    simp only [formulaToArithFormula, Formula.depth, FOExtFormula.size]
    have hsup : Finset.univ.sup (fun a : Fin m =>
        (formulaToArithFormula ρ hm (Function.update s x (some a)) φ).depth) ≤ φ.size :=
      Finset.sup_le fun a _ => ih _
    exact (Nat.add_le_add_right hsup 1).trans (by omega)
  | cmp op hop φ ψ ih1 ih2 =>
    simp only [formulaToArithFormula, Formula.depth, FOExtFormula.size]
    have hsup : Finset.univ.sup (fun j : Fin 2 =>
        (![formulaToArithFormula ρ hm s φ, formulaToArithFormula ρ hm s ψ] j).depth) ≤
        φ.size + ψ.size := by
      refine Finset.sup_le fun j _ => ?_
      fin_cases j
      · exact (ih1 s).trans (Nat.le_add_right _ _)
      · exact (ih2 s).trans (Nat.le_add_left _ _)
    exact (Nat.add_le_add_right hsup 1).trans (by omega)

theorem size_formulaToArithFormula_le (ρ : BuiltInInterp σ K) {m : ℕ} (hm : 0 < m)
    (s : ℕ → Option (Fin m)) (ψ : FOExtFormula τ σ O) :
    (formulaToArithFormula ρ hm s ψ).size ≤ ψ.size * (m + 1) ^ ψ.quantCount := by
  induction ψ generalizing s with
  | eqVar _ _ => simp [formulaToArithFormula, FOExtFormula.size, FOExtFormula.quantCount]
  | neqVar _ _ => simp [formulaToArithFormula, FOExtFormula.size, FOExtFormula.quantCount]
  | relAtom _ _ =>
    simp only [formulaToArithFormula, FOExtFormula.size, FOExtFormula.quantCount]
    split_ifs <;> simp
  | negRelAtom _ _ =>
    simp only [formulaToArithFormula, FOExtFormula.size, FOExtFormula.quantCount]
    split_ifs <;> simp
  | builtInAtom _ _ =>
    simp [formulaToArithFormula, FOExtFormula.size, FOExtFormula.quantCount]
  | negBuiltInAtom _ _ =>
    simp [formulaToArithFormula, FOExtFormula.size, FOExtFormula.quantCount]
  | and φ ψ ih1 ih2 =>
    simp only [formulaToArithFormula, Formula.size, FOExtFormula.size, FOExtFormula.quantCount,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 := (ih1 s).trans (Nat.mul_le_mul_left φ.size
      (Nat.pow_le_pow_right (by omega) (Nat.le_add_right φ.quantCount ψ.quantCount)))
    have h2 := (ih2 s).trans (Nat.mul_le_mul_left ψ.size
      (Nat.pow_le_pow_right (by omega) (Nat.le_add_left ψ.quantCount φ.quantCount)))
    have hp : 1 ≤ (m + 1) ^ (φ.quantCount + ψ.quantCount) := Nat.one_le_pow _ _ (by omega)
    nlinarith
  | or φ ψ ih1 ih2 =>
    simp only [formulaToArithFormula, Formula.size, FOExtFormula.size, FOExtFormula.quantCount,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 := (ih1 s).trans (Nat.mul_le_mul_left φ.size
      (Nat.pow_le_pow_right (by omega) (Nat.le_add_right φ.quantCount ψ.quantCount)))
    have h2 := (ih2 s).trans (Nat.mul_le_mul_left ψ.size
      (Nat.pow_le_pow_right (by omega) (Nat.le_add_left ψ.quantCount φ.quantCount)))
    have hp : 1 ≤ (m + 1) ^ (φ.quantCount + ψ.quantCount) := Nat.one_le_pow _ _ (by omega)
    nlinarith
  | exists_ x φ ih =>
    simp only [formulaToArithFormula, Formula.size, FOExtFormula.size, FOExtFormula.quantCount]
    have hsum : ∑ a : Fin m, (formulaToArithFormula ρ hm (Function.update s x (some a)) φ).size ≤
        m * (φ.size * (m + 1) ^ φ.quantCount) := by
      calc
        ∑ a : Fin m, (formulaToArithFormula ρ hm (Function.update s x (some a)) φ).size
          ≤ ∑ _a : Fin m, (φ.size * (m + 1) ^ φ.quantCount) :=
            Finset.sum_le_sum fun a _ => ih _
        _ = m * (φ.size * (m + 1) ^ φ.quantCount) := by simp
    have hpow : (m + 1) ^ (1 + φ.quantCount) = (m + 1) * (m + 1) ^ φ.quantCount := by
      rw [Nat.add_comm 1 φ.quantCount, pow_succ']
    have hp : 1 ≤ (m + 1) ^ φ.quantCount := Nat.one_le_pow _ _ (by omega)
    rw [hpow]
    nlinarith
  | forall_ x φ ih =>
    simp only [formulaToArithFormula, Formula.size, FOExtFormula.size, FOExtFormula.quantCount]
    have hsum : ∑ a : Fin m, (formulaToArithFormula ρ hm (Function.update s x (some a)) φ).size ≤
        m * (φ.size * (m + 1) ^ φ.quantCount) := by
      calc
        ∑ a : Fin m, (formulaToArithFormula ρ hm (Function.update s x (some a)) φ).size
          ≤ ∑ _a : Fin m, (φ.size * (m + 1) ^ φ.quantCount) :=
            Finset.sum_le_sum fun a _ => ih _
        _ = m * (φ.size * (m + 1) ^ φ.quantCount) := by simp
    have hpow : (m + 1) ^ (1 + φ.quantCount) = (m + 1) * (m + 1) ^ φ.quantCount := by
      rw [Nat.add_comm 1 φ.quantCount, pow_succ']
    have hp : 1 ≤ (m + 1) ^ φ.quantCount := Nat.one_le_pow _ _ (by omega)
    rw [hpow]
    nlinarith
  | cmp op hop φ ψ ih1 ih2 =>
    simp only [formulaToArithFormula, Formula.size, FOExtFormula.size, FOExtFormula.quantCount,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 := (ih1 s).trans (Nat.mul_le_mul_left φ.size
      (Nat.pow_le_pow_right (by omega) (Nat.le_add_right φ.quantCount ψ.quantCount)))
    have h2 := (ih2 s).trans (Nat.mul_le_mul_left ψ.size
      (Nat.pow_le_pow_right (by omega) (Nat.le_add_left ψ.quantCount φ.quantCount)))
    have hp : 1 ≤ (m + 1) ^ (φ.quantCount + ψ.quantCount) := Nat.one_le_pow _ _ (by omega)
    nlinarith

theorem fanInAtMost_formulaToArithFormula (ρ : BuiltInInterp σ K) {m : ℕ} (hm : 0 < m)
    (s : ℕ → Option (Fin m)) (ψ : FOExtFormula τ σ O) :
    (formulaToArithFormula ρ hm s ψ).FanInAtMost (max 2 m) := by
  induction ψ generalizing s with
  | eqVar _ _ => simp [formulaToArithFormula, Formula.FanInAtMost]
  | neqVar _ _ => simp [formulaToArithFormula, Formula.FanInAtMost]
  | relAtom _ _ =>
    simp only [formulaToArithFormula]
    split_ifs <;> simp [Formula.FanInAtMost]
  | negRelAtom _ _ =>
    simp only [formulaToArithFormula]
    split_ifs <;> simp [Formula.FanInAtMost]
  | builtInAtom _ _ => simp [formulaToArithFormula, Formula.FanInAtMost]
  | negBuiltInAtom _ _ => simp [formulaToArithFormula, Formula.FanInAtMost]
  | and φ ψ ih1 ih2 =>
    refine ⟨le_max_left 2 m, fun j => ?_⟩
    fin_cases j
    · exact ih1 s
    · exact ih2 s
  | or φ ψ ih1 ih2 =>
    refine ⟨le_max_left 2 m, fun j => ?_⟩
    fin_cases j
    · exact ih1 s
    · exact ih2 s
  | exists_ x φ ih =>
    exact ⟨le_max_right 2 m, fun a => ih _⟩
  | forall_ x φ ih =>
    exact ⟨le_max_right 2 m, fun a => ih _⟩
  | cmp op hop φ ψ ih1 ih2 =>
    refine ⟨le_max_left 2 m, fun j => ?_⟩
    fin_cases j
    · exact ih1 s
    · exact ih2 s

private theorem fanInAtMost_toCircuit {σ : Signature} {n r : ℕ} {F : Formula σ n}
    (hF : F.FanInAtMost r) : F.toCircuit.FanInAtMost r := by
  induction F with
  | input _ => exact Circuit.fanInAtMost_wiring _ r
  | gate op args ih =>
    rw [Formula.toCircuit]
    exact Circuit.FanInAtMost.comp
      ((Circuit.fanInAtMost_oneGate op id r).mpr hF.1)
      (Circuit.fanInAtMost_pi fun a => ih a (hF.2 a))

/-- **Direction 1 of Theorem `thm:fo_aco` (`main.tex:1746-1793`)**: every `FO(O, Arb_K)` sentence
is computed on all encoded `K`-interpretations by an `FAC⁰_K[O]` circuit family. -/
theorem fo_arb_subset_fac0 {τ : RelVocab} (hne : 0 < τ.numRels) {O : Set RelOp}
    {σ : RelVocab} (ρ : BuiltInInterp σ K) (φ : FOExtFormula τ σ O) :
    ∃ g : List K → K, InFAC0With K bo O g ∧
      (∀ (m : ℕ) (_hm : 0 < m) (π : KInterp τ (Fin m) K),
        g (encodeInterpFin τ π) = φ.evalSentence bo π ρ) ∧
      g [] = φ.evalSentence bo (fun _ : Literal τ (Fin 0) => (0 : K)) ρ ∧
      ((∀ R, 0 < τ.arity R) → ∀ (π : KInterp τ (Fin 0) K),
        g (encodeInterpFin τ π) = φ.evalSentence bo π ρ) := by
  classical
  let emptyCircuit (n : ℕ) (c : K) : SemiringCircuit K O n 1 :=
    (Formula.gate (σ := semiringArithSignature K O) (SemiringArithOp.const c) Fin.elim0).toCircuit
  let c0 : K := φ.evalSentence bo (fun _ : Literal τ (Fin 0) => (0 : K)) ρ
  let circuitOfLen (n : ℕ) : SemiringCircuit K O n 1 :=
    if h : ∃ m : ℕ, 0 < m ∧ encLength τ m = n then
      let m := h.choose
      have hm : 0 < m := h.choose_spec.1
      have hlen : encLength τ m = n := h.choose_spec.2
      hlen ▸ (formulaToArithFormula ρ hm (fun _ => none) φ).toCircuit
    else
      if n = 0 then emptyCircuit n c0 else emptyCircuit n 0
  let fam : SemiringCircuitFamily K O := ⟨circuitOfLen⟩
  refine ⟨fam.eval bo, ⟨fam, ?_, ?_, ?_, fun _ => rfl⟩, ?_, ?_, ?_⟩
  · -- Polynomial size
    have hbound : ∀ n, (fam.circuit n).size ≤ φ.size * (n + 1) ^ φ.quantCount + 1 := by
      intro n
      dsimp only [fam, circuitOfLen]
      split_ifs with h hn
      · set m := h.choose
        have hm : 0 < m := h.choose_spec.1
        have hlen : encLength τ m = n := h.choose_spec.2
        have hcast : (hlen ▸ (formulaToArithFormula ρ hm (fun _ => none) φ).toCircuit).size =
            (formulaToArithFormula ρ hm (fun _ => none) φ).toCircuit.size := by
          have hsz : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (C : SemiringCircuit K O n₁ 1),
              (h ▸ C).size = C.size := by rintro _ _ rfl _; rfl
          exact hsz hlen _
        rw [hcast, Formula.size_toCircuit]
        have hmn : m ≤ n := by
          have := two_mul_le_encLength hne m
          omega
        calc
          (formulaToArithFormula ρ hm (fun _ => none) φ).size
            ≤ φ.size * (m + 1) ^ φ.quantCount :=
              size_formulaToArithFormula_le ρ hm (fun _ => none) φ
          _ ≤ φ.size * (n + 1) ^ φ.quantCount := by gcongr
          _ ≤ φ.size * (n + 1) ^ φ.quantCount + 1 := Nat.le_succ _
      · simp [emptyCircuit, Formula.size_toCircuit, Formula.size]
      · simp [emptyCircuit, Formula.size_toCircuit, Formula.size]
    have hpb : Cslib.PolynomiallyBounded (fun n => φ.size * (n + 1) ^ φ.quantCount + 1) := by
      fun_prop
    exact hpb.mono_of_le hbound
  · -- Bounded fan-in
    intro n
    dsimp only [fam, circuitOfLen]
    split_ifs with h hn
    · set m := h.choose
      have hm : 0 < m := h.choose_spec.1
      have hlen : encLength τ m = n := h.choose_spec.2
      have hfanF : (formulaToArithFormula ρ hm (fun _ => none) φ).FanInAtMost (max 2 m) :=
        fanInAtMost_formulaToArithFormula ρ hm (fun _ => none) φ
      have h2m : max 2 m ≤ encLength τ m := by
        have := two_mul_le_encLength hne m
        omega
      have hfanC : (formulaToArithFormula ρ hm (fun _ => none) φ).toCircuit.FanInAtMost
          ((formulaToArithFormula ρ hm (fun _ => none) φ).toCircuit.size + encLength τ m + 1) :=
        Circuit.FanInAtMost.mono (fanInAtMost_toCircuit hfanF) (by omega)
      have hfanCast : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (C : SemiringCircuit K O n₁ 1),
          C.FanInAtMost (C.size + n₁ + 1) → (h ▸ C).FanInAtMost ((h ▸ C).size + n₂ + 1) := by
        rintro _ _ rfl _ hC; exact hC
      exact hfanCast hlen _ hfanC
    · refine Circuit.FanInAtMost.mono (fanInAtMost_toCircuit (r := 0) ?_) (by omega)
      simp [Formula.FanInAtMost]
    · refine Circuit.FanInAtMost.mono (fanInAtMost_toCircuit (r := 0) ?_) (by omega)
      simp [Formula.FanInAtMost]
  · -- Constant depth
    refine ⟨max φ.size 1, fun n => ?_⟩
    dsimp only [fam, circuitOfLen]
    split_ifs with h hn
    · set m := h.choose
      have hm : 0 < m := h.choose_spec.1
      have hlen : encLength τ m = n := h.choose_spec.2
      have hcast : (hlen ▸ (formulaToArithFormula ρ hm (fun _ => none) φ).toCircuit).depth =
          (formulaToArithFormula ρ hm (fun _ => none) φ).toCircuit.depth := by
        have hdp : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (C : SemiringCircuit K O n₁ 1),
            (h ▸ C).depth = C.depth := by rintro _ _ rfl _; rfl
        exact hdp hlen _
      rw [hcast]
      exact (Formula.depth_toCircuit_le _).trans
        ((depth_formulaToArithFormula_le ρ hm (fun _ => none) φ).trans (le_max_left _ _))
    · exact (Formula.depth_toCircuit_le _).trans (by simp [Formula.depth])
    · exact (Formula.depth_toCircuit_le _).trans (by simp [Formula.depth])
  · -- Agreement on all `m > 0`
    intro m hm π
    rw [SemiringCircuitFamily.eval_eq]
    have hlen_pi : (encodeInterpFin τ π).length = encLength τ m := encodeInterpFin_length τ π
    have hex : ∃ m' : ℕ, 0 < m' ∧ encLength τ m' = (encodeInterpFin τ π).length :=
      ⟨m, hm, hlen_pi.symm⟩
    have hm_eq : hex.choose = m :=
      encLength_injective hne (hex.choose_spec.2.trans hlen_pi)
    dsimp only [fam, circuitOfLen]
    simp only [hex, ↓reduceDIte]
    have hcast_eval : ∀ (n : ℕ) (h : encLength τ hex.choose = n)
        (C : SemiringCircuit K O (encLength τ hex.choose) 1) (x : Fin n → K),
        (h ▸ C).eval (semiringArithInterpretation K bo O) x 0 =
          C.eval (semiringArithInterpretation K bo O) (fun i => x (Fin.cast h i)) 0 := by
      intro n h C x; cases h; rfl
    rw [hcast_eval]
    have hsub : ∀ (m' : ℕ) (hm' : 0 < m') (heq : m' = m)
        (hlen' : encLength τ m' = (encodeInterpFin τ π).length),
        (formulaToArithFormula ρ hm' (fun _ => none) φ).toCircuit.eval
          (semiringArithInterpretation K bo O)
          (fun i => (encodeInterpFin τ π)[(Fin.cast hlen' i).1]) 0 =
        φ.evalSentence bo π ρ := by
      intro m' hm' heq hlen'
      subst heq
      rw [Formula.eval_toCircuit, FOExtFormula.evalSentence_eq]
      exact eval_formulaToArithFormula bo ρ hm' π (fun _ => none) φ
    exact hsub hex.choose hex.choose_spec.1 hm_eq hex.choose_spec.2
  · -- Evaluation on `[]`
    rw [SemiringCircuitFamily.eval_eq]
    have hnot : ¬ ∃ m : ℕ, 0 < m ∧ encLength τ m = 0 := by
      rintro ⟨m, hm, hlen⟩
      have := two_mul_le_encLength hne m
      omega
    simp only [fam, circuitOfLen, List.length_nil, hnot, ↓reduceDIte, ↓reduceIte, emptyCircuit,
      Formula.eval_toCircuit, Formula.eval_gate, semiringArithInterpretation_const, c0]
  · -- Agreement on `m = 0` when `τ` has no 0-ary relations
    intro hpos π
    have hpi_eq : π = fun _ => 0 := by
      funext l
      exact Fin.elim0 (l.args ⟨0, hpos l.rel⟩)
    subst hpi_eq
    have hlen0 : (encodeInterpFin τ (fun _ : Literal τ (Fin 0) => (0 : K))).length = 0 := by
      rw [encodeInterpFin_length, encLength_eq_sum]
      exact Finset.sum_eq_zero fun R _ => by
        have : max (τ.arity R) 1 ≠ 0 := by omega
        simp [Nat.zero_pow (Nat.pos_of_ne_zero this)]
    have hnil : encodeInterpFin τ (fun _ : Literal τ (Fin 0) => (0 : K)) = [] :=
      List.eq_nil_of_length_eq_zero hlen0
    rw [hnil, SemiringCircuitFamily.eval_eq]
    have hnot : ¬ ∃ m : ℕ, 0 < m ∧ encLength τ m = 0 := by
      rintro ⟨m, hm, hlen⟩
      have := two_mul_le_encLength hne m
      omega
    simp only [fam, circuitOfLen, List.length_nil, hnot, ↓reduceDIte, ↓reduceIte, emptyCircuit,
      Formula.eval_toCircuit, Formula.eval_gate, semiringArithInterpretation_const, c0]

end DirectionOne

end Papers.arxiv_2502_12939
