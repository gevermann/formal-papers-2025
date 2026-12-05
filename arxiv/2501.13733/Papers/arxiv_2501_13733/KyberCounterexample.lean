module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marija Mikic, Mihajlo Srbakoski, Strahinja
   Praska, "Post-Quantum Stealth Address Protocols", arXiv:2501.13733,
   https://arxiv.org/abs/2501.13733. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_13733.Kyber

import CslibFrontier.Languages.Probabilistic.Expect
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexample to Literal Theorem 2 on Actual `Kyber.CPA`

This module provides a concrete, kernel-checked counterexample under standard Lean axioms showing
that Theorem 2 (`main.tex:406-416`) does not hold literally for actual `Kyber.CPA` (Algorithms
1–3) when the compression errors `c_t, c_u, c_v` are modeled by independent uniform rounding draws
`ψ_{d_t}^k, ψ_{d_u}^k, ψ_{d_v}` rather than the coupled compression errors produced by
Algorithms 1–2.

At `kyberCounterexampleParams = { n := 1, q := 8, k := 1, η := 1, dt := 2, du := 2, dv := 2 }`:
* Every stated parameter hypothesis of Theorem 2 holds (`0 < k, d_t, d_u, d_v`, `n = 2^0`,
  `2^{d_t}, 2^{d_u}, 2^{d_v} < q`, i.e., `d_t, d_u, d_v < ⌈log₂ q⌉ = 3`).
* The idealized independent-`ψ_d` noise probability of `main.tex:413-415` equals `1117 / 4096`.
* Actual `Kyber.CPA` has expected worst-message (and per-message) decryption failure probability
  `159 / 512 = 1272 / 4096 > 1117 / 4096`, refuting `(1 - kyberIdealDelta)`-correctness.

## Main definitions

* `kyberCounterexampleParams`: concrete parameter set `(n=1, q=8, k=1, η=1, d_t=d_u=d_v=2)`.

## Main results

* `kyberIdealDelta_counterexample`: `kyberIdealDelta kyberCounterexampleParams = 1117 / 4096`.
* `kyberRealFailProb_counterexample`: actual expected worst-message failure probability is
  `159 / 512`.
* `theorem_2_literal_counterexample`: actual `Kyber.CPA` fails `(1 - kyberIdealDelta)`-correctness
  at `kyberCounterexampleParams`.
-/

public section

namespace Papers.arxiv_2501_13733

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Probability
open scoped ENNReal NNReal

/-- Counterexample parameters satisfying every stated hypothesis of Theorem 2 (`main.tex:406-416`):
`n = 1 = 2^0`, `q = 8`, `k = 1`, `η = 1`, `d_t = d_u = d_v = 2 < ⌈log₂ 8⌉ = 3`. -/
abbrev kyberCounterexampleParams : KyberParams :=
  { n := 1, q := 8, k := 1, η := 1, dt := 2, du := 2, dv := 2 }

private def cbd1Val (i : Fin 3) : ZMod 8 :=
  match i with
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 7

private def cbd1W (i : Fin 3) : ℕ :=
  match i with
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1

private def cbd1Weight (x : ZMod 8) : ℕ :=
  if x = 0 then 2 else if x = 1 ∨ x = 7 then 1 else 0

private def psi82Val (b : Bool) : ZMod 8 :=
  if b then 7 else 0

private def psi82Weight (x : ZMod 8) : ℕ :=
  if x = 0 ∨ x = 7 then 1 else 0

private def infNorm8 (x : ZMod 8) : ℕ :=
  x.valMinAbs.natAbs

private lemma zmodInfNorm_eq_infNorm8 (x : ZMod 8) : zmodInfNorm x = infNorm8 x :=
  zmodInfNorm_eq_natAbs_valMinAbs x

private lemma eval_cbd1_eq (z : ℤ) :
    ProbComp.eval (centeredBinomial 1) z =
      if z = 0 then (1 / 2 : ℝ≥0∞)
      else if z = 1 ∨ z = -1 then (1 / 4 : ℝ≥0∞)
      else 0 := by
  have hunif1 : BitString.uniformList 1 = (PMF.uniformOfFintype Bool).map (fun b => [b]) := by
    simp [BitString.uniformList_succ, BitString.uniformList_zero, PMF.map, Function.comp_def]
  simp only [ProbComp.eval_sampleCenteredBinomial, hunif1]
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_map, PMF.bind_apply,
    PMF.pure_apply, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
    Function.comp_def, tsum_bool]
  simp only [List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte,
    show (false == true) = false by rfl, Bool.false_eq_true, Nat.zero_add, Nat.cast_one,
    Nat.cast_zero, sub_self, sub_zero, zero_sub]
  by_cases hz0 : z = 0
  · subst hz0
    simp only [↓reduceIte, show (0 : ℤ) ≠ -1 by decide, show (0 : ℤ) ≠ 1 by decide,
      mul_zero, add_zero, zero_add, mul_one]
    rw [← mul_add, ← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one, one_div]
  · by_cases hz1 : z = 1
    · subst hz1
      simp only [show (1 : ℤ) ≠ 0 by decide, show (1 : ℤ) ≠ -1 by decide, ↓reduceIte, true_or,
        mul_zero, add_zero, zero_add, mul_one]
      rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), one_div]
      norm_num
    · by_cases hzm1 : z = -1
      · subst hzm1
        simp only [show (-1 : ℤ) ≠ 0 by decide, show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte, or_true,
          mul_zero, add_zero, zero_add, mul_one]
        rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), one_div]
        norm_num
      · simp [hz0, hz1, hzm1]

private lemma eval_replicateFin_one {α : Type} (p : ProbComp α) (f : Fin 1 → α) :
    ProbComp.eval (OracleComp.replicateFin 1 p) f = ProbComp.eval p (f 0) := by
  have hmp : ∀ {β γ : Type} (g : β → γ) (b : β),
      (PMF.pure b).map g = PMF.pure (g b) := by
    intro β γ g b
    ext x
    simp [PMF.pure_apply]
  simp only [OracleComp.replicateFin_succ, OracleComp.replicateFin_zero, ProbComp.eval_bind,
    ProbComp.eval_map, ProbComp.eval_pure, hmp, PMF.bind_apply, PMF.pure_apply]
  rw [tsum_eq_single (f 0)]
  · have hcons : f = Fin.cons (f 0) Fin.elim0 := funext fun i => by fin_cases i; rfl
    rw [ite_eq_left hcons, mul_one]
  · intro a ha
    have hne : f ≠ Fin.cons a Fin.elim0 := fun heq => ha (congrFun heq 0).symm
    rw [ite_eq_right hne, mul_zero]

private lemma eval_cbdPoly_1_8_1 (f : Fin 1 → ZMod 8) :
    ProbComp.eval (centeredBinomialPoly 1 8 1) f = (cbd1Weight (f 0) : ℝ≥0∞) / 4 := by
  have h1 :
      ProbComp.eval (centeredBinomialPoly 1 8 1) f =
        ∑' z : ℤ, ProbComp.eval (centeredBinomial 1) z *
          if (z : ZMod 8) = f 0 then 1 else 0 := by
    simp only [MLKEM.samplePolyCBD, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_apply, PMF.pure_apply, eval_replicateFin_one]
    let eInt : ℤ ≃ (Fin 1 → ℤ) :=
      { toFun := fun z _ => z, invFun := fun g => g 0,
        left_inv := fun _ => rfl,
        right_inv := fun g => funext fun i => by fin_cases i; rfl }
    rw [← eInt.tsum_eq]
    refine tsum_congr fun z => ?_
    have hfun : (f = fun i : Fin 1 => ((eInt z i : ℤ) : ZMod 8)) ↔ (z : ZMod 8) = f 0 := by
      constructor
      · intro h; exact (congrFun h 0).symm
      · intro h; funext i; fin_cases i; exact h.symm
    by_cases hz : (z : ZMod 8) = f 0
    · rw [ite_eq_left (hfun.2 hz), ite_eq_left hz]
      rfl
    · rw [ite_eq_right (mt hfun.1 hz), ite_eq_right hz]
      rfl
  rw [h1, tsum_eq_sum (s := ({-1, 0, 1} : Finset ℤ)) (by
    intro z hz
    have hne : z ≠ -1 ∧ z ≠ 0 ∧ z ≠ 1 := by simpa using hz
    rw [eval_cbd1_eq]
    simp [hne.1, hne.2.1, hne.2.2])]
  simp only [Finset.sum_insert (show (-1 : ℤ) ∉ ({0, 1} : Finset ℤ) by decide),
    Finset.sum_pair (show (0 : ℤ) ≠ 1 by decide), eval_cbd1_eq]
  simp only [show (-1 : ℤ) ≠ 0 by decide, show (-1 : ℤ) ≠ 1 by decide,
    show (1 : ℤ) ≠ 0 by decide, ↓reduceIte, or_true, true_or, Int.cast_neg, Int.cast_one,
    Int.cast_zero]
  have hhalf : (1 / 2 : ℝ≥0∞) = (2 : ℝ≥0∞) / 4 := by
    have h4 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
    rw [div_eq_mul_inv, div_eq_mul_inv, one_mul, h4,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have hcast : (-1 : ZMod 8) = 7 := by decide
  rw [hhalf, hcast]
  clear h1
  generalize f 0 = x
  have hlhs :
      ((1 / 4 : ℝ≥0∞) * if (7 : ZMod 8) = x then 1 else 0) +
        (((2 : ℝ≥0∞) / 4 * if (0 : ZMod 8) = x then 1 else 0) +
          ((1 / 4 : ℝ≥0∞) * if (1 : ZMod 8) = x then 1 else 0)) =
      (((if (7 : ZMod 8) = x then (1 : ℕ) else 0) +
        (if (0 : ZMod 8) = x then 2 else 0) +
        (if (1 : ZMod 8) = x then 1 else 0) : ℕ) : ℝ≥0∞) / 4 := by
    simp only [div_eq_mul_inv, Nat.cast_add, Nat.cast_ite, Nat.cast_ofNat, Nat.cast_one,
      Nat.cast_zero]
    split_ifs <;> ring
  rw [hlhs]
  congr 1
  norm_cast
  fin_cases x <;> decide

private lemma eval_cbdVec_1_1_8_1 (v : Fin 1 → Fin 1 → ZMod 8) :
    ProbComp.eval (centeredBinomialVec 1 1 8 1) v = (cbd1Weight (v 0 0) : ℝ≥0∞) / 4 := by
  simp only [MLKEM.sampleVecCBD, eval_replicateFin_one]
  exact eval_cbdPoly_1_8_1 (v 0)

private lemma eval_psiScalar_8_2 (x : ZMod 8) :
    ProbComp.eval (psiScalarDist 8 2) x = (psi82Weight x : ℝ≥0∞) / 2 := by
  rw [psiScalarDist_eq]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
    PMF.bind_apply, PMF.uniformOfFintype_apply, PMF.pure_apply, ZMod.card, Nat.cast_ofNat]
  rw [tsum_fintype]
  have hvals : ∀ y : ZMod 8,
      y - decompress 8 2 (compress 8 2 y) = if y.val % 2 = 0 then 0 else 7 := by
    intro y; fin_cases y <;> decide
  simp only [hvals]
  have hsum :
      (∑ y : ZMod 8, (8 : ℝ≥0∞)⁻¹ * if x = (if y.val % 2 = 0 then 0 else 7) then 1 else 0) =
      ((∑ y : ZMod 8, if x = (if y.val % 2 = 0 then 0 else 7) then (1 : ℕ) else 0 : ℕ) : ℝ≥0∞) *
        (8 : ℝ≥0∞)⁻¹ := by
    rw [Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> simp
  rw [hsum]
  have hcnt :
      (∑ y : ZMod 8, if x = (if y.val % 2 = 0 then 0 else 7) then (1 : ℕ) else 0) =
        4 * psi82Weight x := by
    fin_cases x <;> decide
  rw [hcnt, Nat.cast_mul, Nat.cast_ofNat, mul_comm (4 : ℝ≥0∞), mul_assoc, div_eq_mul_inv]
  congr 1
  have h8 : (8 : ℝ≥0∞) = 4 * 2 := by norm_num
  rw [h8, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

private lemma eval_psiPoly_1_8_2 (f : Fin 1 → ZMod 8) :
    ProbComp.eval (psiPolyDist 1 8 2) f = (psi82Weight (f 0) : ℝ≥0∞) / 2 := by
  rw [psiPolyDist_eq, eval_replicateFin_one]
  exact eval_psiScalar_8_2 (f 0)

private lemma eval_psiVec_1_1_8_2 (v : Fin 1 → Fin 1 → ZMod 8) :
    ProbComp.eval (psiVecDist 1 1 8 2) v = (psi82Weight (v 0 0) : ℝ≥0∞) / 2 := by
  rw [psiVecDist_eq, eval_replicateFin_one]
  exact eval_psiPoly_1_8_2 (v 0)

private lemma sum_zmod8_eq {M : Type*} [AddCommMonoid M] (f : ZMod 8 → M) :
    (∑ x : ZMod 8, f x) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  let e8 : Fin 8 ≃ ZMod 8 :=
    { toFun := fun i => (i.val : ZMod 8)
      invFun := fun x => ⟨x.val, x.val_lt⟩
      left_inv := fun i => by ext; simp [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]
      right_inv := fun x => by simp }
  rw [← e8.sum_comp, Fin.sum_univ_eight]
  have h0 : e8 0 = 0 := by decide
  have h1 : e8 1 = 1 := by decide
  have h2 : e8 2 = 2 := by decide
  have h3 : e8 3 = 3 := by decide
  have h4 : e8 4 = 4 := by decide
  have h5 : e8 5 = 5 := by decide
  have h6 : e8 6 = 6 := by decide
  have h7 : e8 7 = 7 := by decide
  simp only [h0, h1, h2, h3, h4, h5, h6, h7]

private lemma sum_cbd1_eq {M : Type*} [AddCommMonoid M] (f : ZMod 8 → M)
    (h0 : ∀ x, cbd1Weight x = 0 → f x = 0) :
    (∑ x : ZMod 8, f x) = f 0 + f 1 + f 7 := by
  rw [sum_zmod8_eq]
  have h2 : f 2 = 0 := h0 2 (by decide)
  have h3 : f 3 = 0 := h0 3 (by decide)
  have h4 : f 4 = 0 := h0 4 (by decide)
  have h5 : f 5 = 0 := h0 5 (by decide)
  have h6 : f 6 = 0 := h0 6 (by decide)
  simp [h2, h3, h4, h5, h6]

private lemma sum_cbd1_nat (g : ZMod 8 → ℕ) :
    (∑ x : ZMod 8, cbd1Weight x * g x) = ∑ i : Fin 3, cbd1W i * g (cbd1Val i) := by
  rw [sum_cbd1_eq (fun x => cbd1Weight x * g x) (fun x hx => by simp [hx])]
  rw [Fin.sum_univ_three]
  rfl

private lemma sum_psi82_eq {M : Type*} [AddCommMonoid M] (f : ZMod 8 → M)
    (h0 : ∀ x, psi82Weight x = 0 → f x = 0) :
    (∑ x : ZMod 8, f x) = f 0 + f 7 := by
  rw [sum_zmod8_eq]
  have h1 : f 1 = 0 := h0 1 (by decide)
  have h2 : f 2 = 0 := h0 2 (by decide)
  have h3 : f 3 = 0 := h0 3 (by decide)
  have h4 : f 4 = 0 := h0 4 (by decide)
  have h5 : f 5 = 0 := h0 5 (by decide)
  have h6 : f 6 = 0 := h0 6 (by decide)
  simp [h1, h2, h3, h4, h5, h6]

private lemma sum_psi82_nat (g : ZMod 8 → ℕ) :
    (∑ x : ZMod 8, psi82Weight x * g x) = ∑ b : Bool, g (psi82Val b) := by
  rw [sum_psi82_eq (fun x => psi82Weight x * g x) (fun x hx => by simp [hx])]
  rw [Fintype.sum_bool]
  simp [psi82Weight, psi82Val, add_comm]

private lemma sum_div_ite {α : Type} [Fintype α] (w : α → ℕ) (c : ℝ≥0∞) (p : α → Prop)
    [DecidablePred p] :
    (∑ x : α, (w x : ℝ≥0∞) / c * if p x then 1 else 0) =
      ((∑ x : α, w x * if p x then 1 else 0 : ℕ) : ℝ≥0∞) / c := by
  simp only [div_eq_mul_inv, Nat.cast_sum, Nat.cast_mul, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

private lemma sum_div_mul {α : Type} [Fintype α] (w : α → ℕ) (c d : ℝ≥0∞)
    (hc0 : c ≠ 0) (hcT : c ≠ ⊤) (f : α → ℕ) :
    (∑ x : α, (w x : ℝ≥0∞) / c * ((f x : ℝ≥0∞) / d)) =
      ((∑ x : α, w x * f x : ℕ) : ℝ≥0∞) / (c * d) := by
  simp only [div_eq_mul_inv, ENNReal.mul_inv (Or.inl hc0) (Or.inl hcT), Nat.cast_sum,
    Nat.cast_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

private lemma sum_inv_mul {α : Type} [Fintype α] (c d : ℝ≥0∞)
    (hc0 : c ≠ 0) (hcT : c ≠ ⊤) (f : α → ℕ) :
    (∑ x : α, c⁻¹ * ((f x : ℝ≥0∞) / d)) =
      ((∑ x : α, f x : ℕ) : ℝ≥0∞) / (c * d) := by
  simp only [div_eq_mul_inv, ENNReal.mul_inv (Or.inl hc0) (Or.inl hcT), Nat.cast_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

private lemma sum_weight_swap {α β : Type} [Fintype α] [Fintype β]
    (w₁ : α → ℕ) (w₂ : β → ℕ) (f : α → β → ℕ) :
    (∑ a : α, w₁ a * ∑ b : β, w₂ b * f a b) = ∑ b : β, w₂ b * ∑ a : α, w₁ a * f a b := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  ring

private lemma sum_weight_swap_right {α β : Type} [Fintype α] [Fintype β]
    (w : α → ℕ) (f : α → β → ℕ) :
    (∑ a : α, w a * ∑ b : β, f a b) = ∑ b : β, ∑ a : α, w a * f a b := by
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

private lemma negacyclicMul_one_zmod8 (a b : Fin 1 → ZMod 8) :
    negacyclicMul a b 0 = a 0 * b 0 := by
  simp [negacyclicMul, rotMatrix, Matrix.mulVec, dotProduct]

private lemma innerPoly_one_one_zmod8 (a b : Fin 1 → Fin 1 → ZMod 8) :
    innerPoly a b 0 = a 0 0 * b 0 0 := by
  simp [innerPoly, negacyclicMul_one_zmod8]

private lemma moduleSISMap_one_one_zmod8
    (A : Matrix (Fin 1) (Fin 1) (Fin 1 → ZMod 8)) (s : Fin 1 → Fin 1 → ZMod 8) :
    moduleSISMap A s 0 0 = A 0 0 0 * s 0 0 := by
  simp [moduleSISMap, negacyclicMul_one_zmod8]

private def convTail (z : ZMod 8) : ℕ :=
  ∑ i : Fin 3, cbd1W i * ∑ b : Bool, if 2 ≤ infNorm8 (z + cbd1Val i + psi82Val b) then 1 else 0

private def idealSRFast (s r : ZMod 8) : ℕ :=
  ∑ ie : Fin 3, cbd1W ie *
    ∑ ie₁ : Fin 3, cbd1W ie₁ *
      ∑ bct : Bool, ∑ bcu : Bool,
        convTail (cbd1Val ie * r - s * cbd1Val ie₁ + psi82Val bct * r - s * psi82Val bcu)

private def idealCountFast : ℕ :=
  ∑ is : Fin 3, cbd1W is * ∑ ir : Fin 3, cbd1W ir * idealSRFast (cbd1Val is) (cbd1Val ir)

private lemma idealCountFast_eq : idealCountFast = 2234 := by
  have hconv : ∀ z : ZMod 8, convTail z =
      match z.val with
      | 0 => 1
      | 1 => 1
      | 2 => 4
      | 3 => 7
      | 4 => 8
      | 5 => 8
      | 6 => 7
      | _ => 4 := by
    intro z; fin_cases z <;> decide
  have hsr : ∀ is ir : Fin 3,
      cbd1W is * (cbd1W ir * idealSRFast (cbd1Val is) (cbd1Val ir)) =
        match is.val, ir.val with
        | 0, 0 => 256
        | 0, 1 => 368
        | 0, 2 => 224
        | 1, 0 => 224
        | 1, 1 => 176
        | 1, 2 => 176
        | 2, 0 => 368
        | 2, 1 => 266
        | _, _ => 176 := by
    intro is ir
    fin_cases is <;> fin_cases ir <;>
      (simp only [idealSRFast, hconv]; decide)
  have htot : idealCountFast =
      ∑ is : Fin 3, ∑ ir : Fin 3,
        cbd1W is * (cbd1W ir * idealSRFast (cbd1Val is) (cbd1Val ir)) := by
    simp only [idealCountFast, Finset.mul_sum]
  rw [htot]
  simp only [hsr]
  decide

private def realFailFast (A s e : ZMod 8) (m : Bool) : ℕ :=
  let t' := decompress 8 2 (compress 8 2 (A * s + e))
  ∑ ir : Fin 3, cbd1W ir *
    ∑ ie₁ : Fin 3, cbd1W ie₁ *
      ∑ ie₂ : Fin 3, cbd1W ie₂ *
        let r := cbd1Val ir
        let e₁ := cbd1Val ie₁
        let e₂ := cbd1Val ie₂
        let u' := decompress 8 2 (compress 8 2 (A * r + e₁))
        let v' := decompress 8 2 (compress 8 2 (t' * r + e₂ + if m then 4 else 0))
        if decide (compress 8 1 (v' - u' * s) = 1) ≠ m then 1 else 0

private lemma realFailFast_symm (A s e : ZMod 8) :
    realFailFast A s e true = realFailFast A s e false := by
  have h4 : ∀ x : ZMod 8, decompress 8 2 (compress 8 2 (x + 4)) =
      decompress 8 2 (compress 8 2 x) + 4 := by
    intro x; fin_cases x <;> decide
  have hc1 : ∀ x : ZMod 8, compress 8 1 (x + 4) = compress 8 1 x + 1 := by
    intro x; fin_cases x <;> decide
  have hbit : ∀ b : ZMod (2 ^ 1),
      (if decide (b + 1 = 1) ≠ true then (1 : ℕ) else 0) =
        if decide (b = 1) ≠ false then 1 else 0 := by
    intro b; fin_cases b <;> decide
  simp only [realFailFast, ↓reduceIte, Bool.false_eq_true, add_zero, h4]
  refine Finset.sum_congr rfl fun ir _ => congrArg (cbd1W ir * ·) <|
    Finset.sum_congr rfl fun ie₁ _ => congrArg (cbd1W ie₁ * ·) <|
      Finset.sum_congr rfl fun ie₂ _ => congrArg (cbd1W ie₂ * ·) ?_
  have hsub :
      decompress 8 2 (compress 8 2
        (decompress 8 2 (compress 8 2 (A * s + e)) * cbd1Val ir + cbd1Val ie₂)) + 4 -
        decompress 8 2 (compress 8 2 (A * cbd1Val ir + cbd1Val ie₁)) * s =
      (decompress 8 2 (compress 8 2
        (decompress 8 2 (compress 8 2 (A * s + e)) * cbd1Val ir + cbd1Val ie₂)) -
        decompress 8 2 (compress 8 2 (A * cbd1Val ir + cbd1Val ie₁)) * s) + 4 := by ring
  rw [hsub, hc1, hbit]

private def realTotalFast : ℕ :=
  ∑ A : ZMod 8, ∑ is : Fin 3, cbd1W is *
    ∑ ie : Fin 3, cbd1W ie *
      max (realFailFast A (cbd1Val is) (cbd1Val ie) false)
          (realFailFast A (cbd1Val is) (cbd1Val ie) true)

private lemma realTotalFast_eq : realTotalFast = 2544 := by
  have hmax : ∀ A s e : ZMod 8,
      max (realFailFast A s e false) (realFailFast A s e true) = realFailFast A s e false := by
    intro A s e
    rw [realFailFast_symm, max_self]
  have hrow : ∀ A : ZMod 8,
      (∑ is : Fin 3, cbd1W is * ∑ ie : Fin 3, cbd1W ie *
        realFailFast A (cbd1Val is) (cbd1Val ie) false) =
      if A.val % 2 = 0 then 316 else 320 := by
    intro A
    fin_cases A <;> decide
  simp only [realTotalFast, hmax, hrow]
  decide

/-- The idealized independent-`ψ_d` bound `δ` of Theorem 2 equals `1117 / 4096` at
`kyberCounterexampleParams`. -/
theorem kyberIdealDelta_counterexample :
    kyberIdealDelta kyberCounterexampleParams = 1117 / 4096 := by
  rw [kyberIdealDelta_eq]
  have hmeas :
      (ProbComp.eval (kyberIdealNoiseSample kyberCounterexampleParams)).toOuterMeasure
        {w | kyberCounterexampleParams.q / 4 ≤ polyInfNorm w} =
      (idealCountFast : ℝ≥0∞) / 8192 := by
    have hbind : ∀ {α β : Type} [Fintype α] (p : PMF α) (f : α → PMF β) (E : Set β),
        (p.bind f).toOuterMeasure E = ∑ a : α, p a * (f a).toOuterMeasure E := by
      intro α β _ p f E
      rw [PMF.toOuterMeasure_bind_apply, tsum_fintype]
    have hpure : ∀ {α : Type} (a : α) (E : Set α) [Decidable (a ∈ E)],
        (PMF.pure a).toOuterMeasure E = if a ∈ E then 1 else 0 := by
      intro α a E _
      rw [PMF.toOuterMeasure_eq_tsum_mul_indicator, tsum_eq_single a]
      · by_cases h : a ∈ E <;> simp [h]
      · intro b hb; simp [PMF.pure_apply, hb]
    let e1 : ZMod 8 ≃ (Fin 1 → ZMod 8) :=
      { toFun := fun x _ => x, invFun := fun f => f 0,
        left_inv := fun _ => rfl, right_inv := fun f => funext fun i => by fin_cases i; rfl }
    let e11 : ZMod 8 ≃ (Fin 1 → Fin 1 → ZMod 8) :=
      { toFun := fun x _ _ => x, invFun := fun v => v 0 0,
        left_inv := fun _ => rfl,
        right_inv := fun v => funext fun i => funext fun j => by fin_cases i; fin_cases j; rfl }
    have hnorm : ∀ w : Fin 1 → ZMod 8,
        (kyberCounterexampleParams.q / 4 ≤ polyInfNorm w) ↔ 2 ≤ infNorm8 (w 0) := by
      intro w
      have hpeq : polyInfNorm w = zmodInfNorm (w 0) :=
        le_antisymm ((polyInfNorm_le_iff w).2 fun i => by fin_cases i; exact le_rfl)
          ((polyInfNorm_le_iff w).1 le_rfl 0)
      rw [hpeq, zmodInfNorm_eq_infNorm8]
      rfl
    rw [kyberIdealNoiseSample_eq]
    simp only [kyberCounterexampleParams, ProbComp.eval_bind, ProbComp.eval_pure, hbind, hpure,
      eval_cbdVec_1_1_8_1, eval_cbdPoly_1_8_1, eval_psiVec_1_1_8_2, eval_psiPoly_1_8_2]
    rw [← e11.sum_comp]
    conv_lhs =>
      arg 2; ext s; arg 2
      rw [← e11.sum_comp]
      arg 2; ext e; arg 2
      rw [← e11.sum_comp]
      arg 2; ext r; arg 2
      rw [← e11.sum_comp]
      arg 2; ext e₁; arg 2
      rw [← e1.sum_comp]
      arg 2; ext e₂; arg 2
      rw [← e11.sum_comp]
      arg 2; ext ct; arg 2
      rw [← e11.sum_comp]
      arg 2; ext cu; arg 2
      rw [← e1.sum_comp]
    simp only [e1, e11, Equiv.coe_fn_mk, Set.mem_ofPred_eq, hnorm, Pi.sub_apply, Pi.add_apply,
      innerPoly_one_one_zmod8]
    simp_rw [sum_div_ite,
      sum_div_mul _ 2 _ (by norm_num) (by norm_num),
      sum_div_mul _ 4 _ (by norm_num) (by norm_num)]
    have h8192 : (4 : ℝ≥0∞) * (4 * (4 * (4 * (4 * (2 * (2 * 2)))))) = 8192 := by norm_num
    rw [h8192]
    refine congrArg (fun n : ℕ => (n : ℝ≥0∞) / 8192) ?_
    simp only [sum_cbd1_nat, sum_psi82_nat]
    rw [idealCountFast]
    refine Finset.sum_congr rfl fun is _ => congrArg (cbd1W is * ·) ?_
    rw [sum_weight_swap]
    refine Finset.sum_congr rfl fun ir _ => congrArg (cbd1W ir * ·) ?_
    rw [idealSRFast]
    refine Finset.sum_congr rfl fun ie _ => congrArg (cbd1W ie * ·) ?_
    refine Finset.sum_congr rfl fun ie₁ _ => congrArg (cbd1W ie₁ * ·) ?_
    rw [sum_weight_swap_right]
    refine Finset.sum_congr rfl fun bct _ => ?_
    rw [sum_weight_swap_right]
    refine Finset.sum_congr rfl fun bcu _ => ?_
    rw [convTail]
    refine Finset.sum_congr rfl fun ie₂ _ => congrArg (cbd1W ie₂ * ·) ?_
    refine Finset.sum_congr rfl fun bcv _ => ?_
    have heq :
        cbd1Val ie * cbd1Val ir + cbd1Val ie₂ + psi82Val bcv - cbd1Val is * cbd1Val ie₁ +
          psi82Val bct * cbd1Val ir - cbd1Val is * psi82Val bcu =
        (cbd1Val ie * cbd1Val ir - cbd1Val is * cbd1Val ie₁ + psi82Val bct * cbd1Val ir -
          cbd1Val is * psi82Val bcu) + cbd1Val ie₂ + psi82Val bcv := by ring
    rw [heq]
  rw [hmeas, idealCountFast_eq, ENNReal.toReal_div]
  norm_num

/-- Actual expected worst-message decryption failure probability of `Kyber.CPA` at
`kyberCounterexampleParams` equals `159 / 512`. -/
theorem kyberRealFailProb_counterexample :
    ((kyberCPAPKE kyberCounterexampleParams).keyGen.expect fun p =>
      ENNReal.ofReal ((kyberCPAPKE kyberCounterexampleParams).keyPairMaxFailProb p.1 p.2)).toReal =
    159 / 512 := by
  let P := kyberCounterexampleParams
  let e1 : ZMod 8 ≃ (Fin 1 → ZMod 8) :=
    { toFun := fun x _ => x, invFun := fun f => f 0,
      left_inv := fun _ => rfl, right_inv := fun f => funext fun i => by fin_cases i; rfl }
  let e11 : ZMod 8 ≃ (Fin 1 → Fin 1 → ZMod 8) :=
    { toFun := fun x _ _ => x, invFun := fun v => v 0 0,
      left_inv := fun _ => rfl,
      right_inv := fun v => funext fun i => funext fun j => by fin_cases i; fin_cases j; rfl }
  let eMat : ZMod 8 ≃ Matrix (Fin 1) (Fin 1) (Fin 1 → ZMod 8) :=
    { toFun := fun x => Matrix.of fun _ _ _ => x, invFun := fun A => A 0 0 0,
      left_inv := fun _ => rfl,
      right_inv := fun A => by
        ext i j k; fin_cases i; fin_cases j; fin_cases k; rfl }
  have hmsg : ∀ (A s e : ZMod 8) (m : KyberCPAMsg P),
      (kyberCPAPKE P).msgFailProb (kyberCPAKeyGenDet P (eMat A) (e11 s) (e11 e)).1 (e11 s) m =
        (realFailFast A s e (m 0) : ℝ) / 64 := by
    intro A s e m
    rw [ExplicitCoinPKE.msgFailProb]
    have hbind : ∀ {α β : Type} [Fintype α] (p : PMF α) (f : α → PMF β) (E : Set β),
        (p.bind f).toOuterMeasure E = ∑ a : α, p a * (f a).toOuterMeasure E := by
      intro α β _ p f E
      rw [PMF.toOuterMeasure_bind_apply, tsum_fintype]
    have hpure : ∀ {α : Type} (a : α) (E : Set α) [Decidable (a ∈ E)],
        (PMF.pure a).toOuterMeasure E = if a ∈ E then 1 else 0 := by
      intro α a E _
      rw [PMF.toOuterMeasure_eq_tsum_mul_indicator, tsum_eq_single a]
      · by_cases h : a ∈ E <;> simp [h]
      · intro b hb; simp [PMF.pure_apply, hb]
    have hmeas :
        (ProbComp.eval (kyberCPAPKE P).sampleCoins).toOuterMeasure
          {c | (kyberCPAPKE P).dec (e11 s) ((kyberCPAPKE P).encDet
            (kyberCPAKeyGenDet P (eMat A) (e11 s) (e11 e)).1 m c) ≠ some m} =
        (realFailFast A s e (m 0) : ℝ≥0∞) / 64 := by
      rw [kyberCPAPKE_sampleCoins, kyberCPASampleCoins_eq]
      simp only [kyberCPAPKE_dec, kyberCPAPKE_encDet, P, ProbComp.eval_bind, ProbComp.eval_pure,
        hbind, hpure, eval_cbdVec_1_1_8_1, eval_cbdPoly_1_8_1]
      rw [← e11.sum_comp]
      conv_lhs =>
        arg 2; ext r; arg 2
        rw [← e11.sum_comp]
        arg 2; ext e₁; arg 2
        rw [← e1.sum_comp]
      simp only [Set.mem_ofPred_eq]
      have heMat : ∀ x : ZMod 8, (eMat x) 0 0 0 = x := fun _ => rfl
      have heMatT : ∀ x : ZMod 8, (eMat x).transpose 0 0 0 = x := fun _ => rfl
      have he11 : ∀ x : ZMod 8, e11 x 0 0 = x := fun _ => rfl
      have he1 : ∀ x : ZMod 8, e1 x 0 = x := fun _ => rfl
      have hcond : ∀ r e₁ e₂ : ZMod 8,
          (some (kyberCPADec kyberCounterexampleParams (e11 s)
            (kyberCPAEncDet kyberCounterexampleParams
              (kyberCPAKeyGenDet kyberCounterexampleParams (eMat A) (e11 s) (e11 e)).1 m
              (e11 r, e11 e₁, e1 e₂))) ≠ some m) ↔
          (decide (compress 8 1
            (decompress 8 2 (compress 8 2
              (decompress 8 2 (compress 8 2 (A * s + e)) * r + e₂ + if m 0 then 4 else 0)) -
             decompress 8 2 (compress 8 2 (A * r + e₁)) * s) = 1) ≠ m 0) := by
        intro r e₁ e₂
        simp only [ne_eq, Option.some.injEq]
        refine not_congr ?_
        have hdec_pt :
            kyberCPADec kyberCounterexampleParams (e11 s)
              (kyberCPAEncDet kyberCounterexampleParams
                (kyberCPAKeyGenDet kyberCounterexampleParams (eMat A) (e11 s) (e11 e)).1 m
                (e11 r, e11 e₁, e1 e₂)) 0 =
            decide (compress 8 1
              (decompress 8 2 (compress 8 2
                (decompress 8 2 (compress 8 2 (A * s + e)) * r + e₂ + if m 0 then 4 else 0)) -
               decompress 8 2 (compress 8 2 (A * r + e₁)) * s) = 1) := by
          rw [kyberCPADec_apply, kyberCPAEncDet_eq, kyberCPAKeyGenDet_eq]
          simp only [Pi.sub_apply, Pi.add_apply, decompressVec_apply, compressVec_apply,
            MLKEM.decompressPoly_apply, MLKEM.compressPoly_apply,
            moduleSISMap_one_one_zmod8, innerPoly_one_one_zmod8, kyberMessagePoly_apply,
            heMat, heMatT, he11, he1]
          have hhalf : ((roundNearest (((8 : ℕ) : ℚ) / 2) : ℤ) : ZMod 8) = 4 := by
            rw [roundNearest_half_eq 8]
            decide
          rw [hhalf]
        constructor
        · intro h
          rw [← hdec_pt, h]
        · intro h
          funext i
          fin_cases i
          exact hdec_pt.trans h
      simp only [hcond, he11, he1]
      simp_rw [sum_div_ite, sum_div_mul _ 4 _ (by norm_num) (by norm_num)]
      have h64 : (4 : ℝ≥0∞) * (4 * 4) = 64 := by norm_num
      rw [h64]
      refine congrArg (fun n : ℕ => (n : ℝ≥0∞) / 64) ?_
      simp only [sum_cbd1_nat, realFailFast]
    rw [hmeas, ENNReal.toReal_div]
    norm_num
  have hmax : ∀ A s e : ZMod 8,
      (kyberCPAPKE P).keyPairMaxFailProb (kyberCPAKeyGenDet P (eMat A) (e11 s) (e11 e)).1
        (e11 s) =
      ((max (realFailFast A s e false) (realFailFast A s e true) : ℕ) : ℝ) / 64 := by
    intro A s e
    rw [ExplicitCoinPKE.keyPairMaxFailProb]
    have hsup :
        Finset.univ.sup' Finset.univ_nonempty
          (fun m : KyberCPAMsg P =>
            (kyberCPAPKE P).msgFailProb
              (kyberCPAKeyGenDet P (eMat A) (e11 s) (e11 e)).1 (e11 s) m) =
        max ((realFailFast A s e false : ℝ) / 64) ((realFailFast A s e true : ℝ) / 64) := by
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun m _ => ?_
        rw [hmsg]
        cases m 0
        · exact le_max_left _ _
        · exact le_max_right _ _
      · refine max_le ?_ ?_
        · rw [← hmsg A s e (fun _ => false)]
          exact Finset.le_sup' (f := fun m : KyberCPAMsg P =>
            (kyberCPAPKE P).msgFailProb
              (kyberCPAKeyGenDet P (eMat A) (e11 s) (e11 e)).1 (e11 s) m)
            (Finset.mem_univ (fun _ : Fin 1 => false))
        · rw [← hmsg A s e (fun _ => true)]
          exact Finset.le_sup' (f := fun m : KyberCPAMsg P =>
            (kyberCPAPKE P).msgFailProb
              (kyberCPAKeyGenDet P (eMat A) (e11 s) (e11 e)).1 (e11 s) m)
            (Finset.mem_univ (fun _ : Fin 1 => true))
    rw [hsup, Nat.cast_max, max_div_div_right (by norm_num : (0 : ℝ) ≤ 64)]
  have hexp :
      ((kyberCPAPKE P).keyGen.expect fun p =>
        ENNReal.ofReal ((kyberCPAPKE P).keyPairMaxFailProb p.1 p.2)) =
      (realTotalFast : ℝ≥0∞) / 8192 := by
    have hcardMat : Fintype.card (Matrix (Fin 1) (Fin 1) (Fin 1 → ZMod 8)) = 8 := by
      rw [← Fintype.card_congr eMat]
      decide
    have hsnd : ∀ A s e, (kyberCPAKeyGenDet P A s e).2 = s := fun A s e => by
      rw [kyberCPAKeyGenDet_eq]
    rw [kyberCPAPKE_keyGen, kyberCPAKeyGenProb_eq]
    simp only [ProbComp.expect_bind, ProbComp.expect_pure]
    simp only [ProbComp.expect, ProbComp.eval_uniform, PMF.uniformOfFintype_apply, tsum_fintype]
    rw [← eMat.sum_comp]
    conv_lhs =>
      arg 2; ext A; arg 2
      rw [← e11.sum_comp]
      arg 2; ext s; arg 2
      rw [← e11.sum_comp]
    simp only [hsnd, hmax]
    simp only [P, eval_cbdVec_1_1_8_1, hcardMat, Nat.cast_ofNat, e11, Equiv.coe_fn_mk]
    simp only [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 64), ENNReal.ofReal_natCast,
      ENNReal.ofReal_ofNat]
    simp_rw [sum_div_mul _ 4 _ (by norm_num) (by norm_num),
      sum_inv_mul 8 _ (by norm_num) (by norm_num)]
    have h8192 : (8 : ℝ≥0∞) * (4 * (4 * 64)) = 8192 := by norm_num
    rw [h8192]
    refine congrArg (fun n : ℕ => (n : ℝ≥0∞) / 8192) ?_
    simp only [sum_cbd1_nat, realTotalFast]
  rw [hexp, realTotalFast_eq, ENNReal.toReal_div]
  norm_num

/-- **Compiling counterexample to literal Theorem 2** (`main.tex:406-416`): for
`kyberCounterexampleParams` (`n = 1 = 2^0`, `q = 8`, `k = 1`, `η = 1`,
`d_t = d_u = d_v = 2 < ⌈log₂ 8⌉ = 3`), the idealized independent-`ψ_d` bound is `1117 / 4096`
while actual `Kyber.CPA` has expected worst-message decryption failure probability `159 / 512`
(`= 1272 / 4096 > 1117 / 4096`), so actual `Kyber.CPA` is not `(1 - kyberIdealDelta)`-correct. -/
theorem theorem_2_literal_counterexample :
    0 < kyberCounterexampleParams.k ∧
    0 < kyberCounterexampleParams.dt ∧
    0 < kyberCounterexampleParams.du ∧
    0 < kyberCounterexampleParams.dv ∧
    2 ^ kyberCounterexampleParams.dt < kyberCounterexampleParams.q ∧
    2 ^ kyberCounterexampleParams.du < kyberCounterexampleParams.q ∧
    2 ^ kyberCounterexampleParams.dv < kyberCounterexampleParams.q ∧
    kyberIdealDelta kyberCounterexampleParams = 1117 / 4096 ∧
    ¬ (kyberCPAPKE kyberCounterexampleParams).DeltaCorrect
        (kyberIdealDelta kyberCounterexampleParams) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    kyberIdealDelta_counterexample, ?_⟩
  rw [ExplicitCoinPKE.DeltaCorrect, kyberRealFailProb_counterexample,
    kyberIdealDelta_counterexample]
  norm_num

end Papers.arxiv_2501_13733
