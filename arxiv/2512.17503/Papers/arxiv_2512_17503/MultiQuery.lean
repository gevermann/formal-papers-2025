module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Bohac, "Bias-Class Discrimination
   of Universal QRAM Boolean Memories", arXiv:2512.17503, https://arxiv.org/abs/2512.17503.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.KroneckerRank
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.POVM
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2512_17503.Discrimination
public import Papers.arxiv_2512_17503.Ensemble
public import Papers.arxiv_2512_17503.Model
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Multi-Query Separable Strategy Under Persistent Memory

Formalization of Section 5 of *Bias-Class Discrimination of Universal QRAM Boolean Memories*
(`arXiv:2512.17503` by Leonardo Bohac).

## Main definitions

* `Papers.arxiv_2512_17503.multiQueryEnsembleState`: `t`-copy persistent-memory induced state
  `ρ_p^{(t)} = E_{f ∼ ℱ(m)}[(|ψ_f⟩⟨ψ_f|)^{⊗ t}]` (Eq. in Section 5).
* `Papers.arxiv_2512_17503.separablePlusPerpPOVM`: independent `t`-fold product of
  `{|+⟩⟨+|, Π_⊥}` across `t` address registers.
* `Papers.arxiv_2512_17503.plusCount`: count `k ∈ Fin (t + 1)` of `|+⟩` outcomes across `t`
  independent measurements.
* `Papers.arxiv_2512_17503.binomialProb`, `Papers.arxiv_2512_17503.lrtDecide`,
  `Papers.arxiv_2512_17503.countDecisionError`: exact binomial mass, equal-prior likelihood-ratio
  test on the `|+⟩`-count, and its error probability.
* `Papers.arxiv_2512_17503.chernoffAffinity`, `Papers.arxiv_2512_17503.chernoffMin`,
  `Papers.arxiv_2512_17503.chernoffInfo`: continuous-extension Chernoff affinity and classical
  Chernoff information `ξ_cl` for `Bernoulli(μ₀²)` vs. `Bernoulli(μ₁²)`.
* `Papers.arxiv_2512_17503.posCountDecide` and
  `Papers.arxiv_2512_17503.minQueriesForError`: threshold rule `k ≥ 1` and exact minimum query
  count for target error `δ`.

## Main results

* `Papers.arxiv_2512_17503.multiQueryEnsembleState_not_factor_witness`: concrete verification
  that `ρ_p^{(t)} ≠ ρ_p^{⊗ t}` in general (`N = 4, m = 1, t = 2`).
* `Papers.arxiv_2512_17503.singleShot_plus_prob_const`: `⟨+|ψ_f⟩ = μ` and
  `Pr(+ | f) = μ²` across `ℱ(m)` (Theorem `thm:multi-query`(a)).
* `Papers.arxiv_2512_17503.multiQuery_plusCount_law`: the induced `|+⟩`-count distribution
  under `ρ_p^{(t)}` is exactly `Binomial(t, μ²)` (Theorem `thm:multi-query`(b)).
* `Papers.arxiv_2512_17503.countDecisionError_lrtDecide_le_chernoffMin_pow`,
  `Papers.arxiv_2512_17503.countDecisionError_lrtDecide_le_exp_chernoffInfo`, and
  `Papers.arxiv_2512_17503.multiQuery_separable_strategy`: Chernoff upper bound
  `P_err(t) ≤ (1 / 2) exp(-t ξ_cl)` (Theorem `thm:multi-query`(c)).
* `Papers.arxiv_2512_17503.smallGap_lrt_and_error`,
  `Papers.arxiv_2512_17503.smallGap_query_bounds`, and
  `Papers.arxiv_2512_17503.smallGap_minQueries_isTheta`: reduction of the LRT to `k ≥ 1`, exact
  error `P_err(t) = (1 / 2) (1 - μ₁²)^t`, and `t = Θ(1 / ε²)` query scaling (Corollary in
  Section 5).
-/

public section

namespace Papers.arxiv_2512_17503

open Matrix Cslib.Quantum Filter
open scoped ComplexOrder Topology

section MultiQueryState

variable {α : Type*}

/-- The `t`-copy persistent-memory induced ensemble state
`ρ_p^{(t)} = E_{f ∼ ℱ(m)}[(|ψ_f⟩⟨ψ_f|)^{⊗ t}]` (Section 5). -/
noncomputable def multiQueryEnsembleState (α : Type*) [Fintype α] [DecidableEq α] (t m : ℕ) :
    Matrix (Fin t → α) (Fin t → α) ℂ :=
  (((exactWeightClass α m).card : ℝ) : ℂ)⁻¹ •
    ∑ f ∈ exactWeightClass α m, Matrix.kroneckerPow (pureState (addressState f)) t

/-- `ρ_p^{(t)}` is a density matrix whenever `α` is nonempty and `m ≤ |α|`. -/
theorem isDensityMatrix_multiQueryEnsembleState [Fintype α] [DecidableEq α] [Nonempty α]
    (t : ℕ) {m : ℕ} (hm : m ≤ Fintype.card α) :
    IsDensityMatrix (multiQueryEnsembleState α t m) := by
  have hpos : (0 : ℝ) < ((exactWeightClass α m).card : ℝ) := by
    rw [card_exactWeightClass]
    exact Nat.cast_pos.mpr (Nat.choose_pos hm)
  refine ⟨?_, ?_⟩
  · unfold multiQueryEnsembleState
    have hsum :
        (∑ f ∈ exactWeightClass α m,
          Matrix.kroneckerPow (pureState (addressState f)) t).PosSemidef := by
      induction (exactWeightClass α m) using Finset.cons_induction with
      | empty => simpa using Matrix.PosSemidef.zero
      | cons f s hfs ih =>
        rw [Finset.sum_cons, ← pureState_tensorPowState]
        exact (posSemidef_pureState _).add ih
    have hsmul :
        (((exactWeightClass α m).card : ℝ) : ℂ)⁻¹ •
          (∑ f ∈ exactWeightClass α m, Matrix.kroneckerPow (pureState (addressState f)) t) =
        ((exactWeightClass α m).card : ℝ)⁻¹ •
          (∑ f ∈ exactWeightClass α m, Matrix.kroneckerPow (pureState (addressState f)) t) := by
      ext x y
      simp [Complex.real_smul]
    rw [hsmul]
    exact hsum.smul (inv_nonneg.mpr hpos.le)
  · unfold multiQueryEnsembleState
    rw [trace_smul, trace_sum]
    have htr : ∀ f ∈ exactWeightClass α m,
        (Matrix.kroneckerPow (pureState (addressState f)) t).trace = 1 := fun f _ ↦ by
      rw [Matrix.trace_kroneckerPow, trace_pureState, norm_addressState, one_pow,
        Complex.ofReal_one, one_pow]
    rw [Finset.sum_congr rfl htr, Finset.sum_const, nsmul_eq_mul, mul_one, smul_eq_mul]
    have hc : (((exactWeightClass α m).card : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    exact inv_mul_cancel₀ hc

/-- Complement symmetry extends to all `t ≥ 0` copies: `ρ_{1-p}^{(t)} = ρ_p^{(t)}`. -/
theorem multiQueryEnsembleState_compl_weight [Fintype α] [DecidableEq α] (t : ℕ) {m : ℕ}
    (hm : m ≤ Fintype.card α) :
    multiQueryEnsembleState α t (Fintype.card α - m) = multiQueryEnsembleState α t m := by
  unfold multiQueryEnsembleState
  have hcard : (exactWeightClass α (Fintype.card α - m)).card = (exactWeightClass α m).card := by
    rw [card_exactWeightClass, card_exactWeightClass, Nat.choose_symm hm]
  rw [hcard]
  congr 1
  refine Finset.sum_bij (fun f _ ↦ fun a ↦ !f a) ?_ ?_ ?_ ?_
  · intro f hf
    rw [mem_exactWeightClass] at hf ⊢
    have hcompl : (Finset.univ.filter fun a : α ↦ (!f a) = true) =
        (Finset.univ.filter fun a : α ↦ ¬f a = true) := by
      ext a; cases f a <;> simp
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α))
      (fun a : α ↦ f a = true)
    rw [hcompl]
    simp only [Finset.card_univ] at hsum
    omega
  · intro f₁ _ f₂ _ hEq
    funext a
    have ha := congrFun hEq a
    cases h1 : f₁ a <;> cases h2 : f₂ a <;> simp_all
  · intro g hg
    refine ⟨fun a ↦ !g a, ?_, ?_⟩
    · rw [mem_exactWeightClass] at hg ⊢
      have hcompl : (Finset.univ.filter fun a : α ↦ (!g a) = true) =
          (Finset.univ.filter fun a : α ↦ ¬g a = true) := by
        ext a; cases g a <;> simp
      have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α))
        (fun a : α ↦ g a = true)
      rw [hcompl]
      simp only [Finset.card_univ] at hsum
      omega
    · funext a; simp
  · intro f _
    rw [addressState_compl, pureState_neg]

/-- Concrete witness that `ρ_p^{(t)}` need not factor as `ρ_p^{⊗ t}` (Section 5, lines 400 and
455): at `N = 4, m = 1, t = 2`, the `((0, 0), (1, 1))` entry of `ρ_{1/4}^{(2)}` is `1 / 16`
while that of `ρ_{1/4}^{⊗ 2}` is `0`. -/
theorem multiQueryEnsembleState_not_factor_witness :
    multiQueryEnsembleState (Fin 4) 2 1 ≠ Matrix.kroneckerPow (ensembleState (Fin 4) 1) 2 := by
  intro hEq
  let x : Fin 2 → Fin 4 := fun _ ↦ 0
  let y : Fin 2 → Fin 4 := fun _ ↦ 1
  have hentry := congrFun (congrFun hEq x) y
  have hrhs : Matrix.kroneckerPow (ensembleState (Fin 4) 1) 2 x y = 0 := by
    rw [ensembleState_four_one_eq_maxMixed.2.2, Matrix.kroneckerPow_apply, Fin.prod_univ_two]
    simp [x, y]
  have hlhs : multiQueryEnsembleState (Fin 4) 2 1 x y = (16 : ℂ)⁻¹ := by
    unfold multiQueryEnsembleState
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    have hterm : ∀ f ∈ exactWeightClass (Fin 4) 1,
        Matrix.kroneckerPow (pureState (addressState f)) 2 x y = (16 : ℂ)⁻¹ := fun f _ ↦ by
      rw [Matrix.kroneckerPow_apply, Fin.prod_univ_two]
      simp only [x, y, pureState_apply, addressState_apply, Fintype.card_fin, star_mul',
        star_boolSign, Complex.star_def, Complex.conj_inv, Complex.conj_ofReal]
      have hsqrt : ((Real.sqrt (4 : ℕ) : ℝ) : ℂ) = 2 := by
        rw [Nat.cast_ofNat, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        norm_num
      have hsq : boolSign (f 0) * boolSign (f 1) * (boolSign (f 0) * boolSign (f 1)) = 1 := by
        calc
          boolSign (f 0) * boolSign (f 1) * (boolSign (f 0) * boolSign (f 1))
            = (boolSign (f 0) * boolSign (f 0)) * (boolSign (f 1) * boolSign (f 1)) := by ring
          _ = 1 := by rw [boolSign_mul_self, boolSign_mul_self, mul_one]
      rw [hsqrt]
      calc
        ((2 : ℂ)⁻¹ * boolSign (f 0) * ((2 : ℂ)⁻¹ * boolSign (f 1))) *
            ((2 : ℂ)⁻¹ * boolSign (f 0) * ((2 : ℂ)⁻¹ * boolSign (f 1)))
          = ((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹) *
              (boolSign (f 0) * boolSign (f 1) * (boolSign (f 0) * boolSign (f 1))) := by ring
        _ = (16 : ℂ)⁻¹ := by rw [hsq, mul_one]; norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hcard : (exactWeightClass (Fin 4) 1).card = 4 := by
      rw [card_exactWeightClass, Fintype.card_fin]
      decide
    rw [hcard]
    norm_num
  rw [hlhs, hrhs] at hentry
  norm_num at hentry

end MultiQueryState

section SeparablePOVM

variable {α : Type*}

private theorem posSemidef_piKronecker_aux {ι : Type*} :
    ∀ (t : ℕ) (M : Fin t → Matrix ι ι ℂ), (∀ j, (M j).PosSemidef) →
      (Matrix.of fun (x y : Fin t → ι) ↦ ∏ j : Fin t, M j (x j) (y j)).PosSemidef
  | 0, _, _ => by
    classical
    have h1 : (Matrix.of fun (_ _ : Fin 0 → ι) ↦ (1 : ℂ)) =
        (1 : Matrix (Fin 0 → ι) (Fin 0 → ι) ℂ) := by
      ext x y
      have hxy : x = y := Subsingleton.elim x y
      subst hxy
      simp
    simpa [h1] using (Matrix.PosSemidef.one (n := Fin 0 → ι) (R := ℂ))
  | t + 1, M, hM => by
    have ih := posSemidef_piKronecker_aux t (fun j ↦ M j.succ) (fun j ↦ hM j.succ)
    have hprod := (hM 0).kronecker ih
    have hsub := hprod.submatrix (Fin.consEquiv fun _ : Fin (t + 1) ↦ ι).symm
    convert hsub using 1
    ext x y
    simp only [Matrix.of_apply, Matrix.submatrix_apply, Fin.prod_univ_succ]
    rfl

/-- Independent `t`-fold separable POVM applying `{|+⟩⟨+|, Π_⊥}` to each of the `t` address
registers (Theorem `thm:multi-query`). -/
noncomputable def separablePlusPerpPOVM (α : Type*) [Fintype α] [DecidableEq α]
    (t : ℕ) : POVM (Fin t → Bool) (Fin t → α) where
  effect b := Matrix.of fun x y ↦ ∏ j : Fin t, (plusPerpPOVM α).effect (b j) (x j) (y j)
  posSemidef b :=
    posSemidef_piKronecker_aux t (fun j ↦ (plusPerpPOVM α).effect (b j))
      (fun j ↦ (plusPerpPOVM α).posSemidef (b j))
  sum_effect := by
    ext x y
    simp only [Matrix.sum_apply, Matrix.of_apply]
    rw [← Fintype.prod_sum (fun (j : Fin t) (c : Bool) ↦ (plusPerpPOVM α).effect c (x j) (y j))]
    have hsum : ∀ j : Fin t,
        (∑ c : Bool, (plusPerpPOVM α).effect c (x j) (y j)) =
          (1 : Matrix α α ℂ) (x j) (y j) := fun j ↦ by
      have h := congrFun (congrFun (plusPerpPOVM α).sum_effect (x j)) (y j)
      simpa [Matrix.sum_apply] using h
    simp_rw [hsum, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy
      simp
    · simp only [hxy, ↓reduceIte]
      have hex : ∃ j : Fin t, x j ≠ y j := by
        by_contra hall
        push Not at hall
        exact hxy (funext hall)
      obtain ⟨j, hj⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-- Count `k ∈ Fin (t + 1)` of `|+⟩` (`true`) outcomes among `t` binary measurement outcomes. -/
def plusCount (t : ℕ) (b : Fin t → Bool) : Fin (t + 1) :=
  ⟨(Finset.univ.filter fun j : Fin t ↦ b j = true).card,
    Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin t))⟩

/-- Trace of the product of a separable POVM effect with a `t`-fold Kronecker power factors as a
product of single-register traces. -/
theorem trace_separablePlusPerpPOVM_mul_kroneckerPow [Fintype α] [DecidableEq α]
    (t : ℕ) (A : Matrix α α ℂ) (b : Fin t → Bool) :
    ((separablePlusPerpPOVM α t).effect b * Matrix.kroneckerPow A t).trace =
      ∏ j : Fin t, ((plusPerpPOVM α).effect (b j) * A).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, separablePlusPerpPOVM, Matrix.of_apply,
    Matrix.kroneckerPow_apply]
  have h1 : ∀ x : Fin t → α,
      ∑ y : Fin t → α, (∏ j : Fin t, (plusPerpPOVM α).effect (b j) (x j) (y j)) *
          (∏ j : Fin t, A (y j) (x j)) =
        ∏ j : Fin t, ∑ y : α, (plusPerpPOVM α).effect (b j) (x j) y * A y (x j) := fun x ↦ by
    simp_rw [← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum
      (fun (j : Fin t) (y : α) ↦ (plusPerpPOVM α).effect (b j) (x j) y * A y (x j))).symm
  simp_rw [h1]
  exact (Fintype.prod_sum
    (fun (j : Fin t) (x : α) ↦ ∑ y : α, (plusPerpPOVM α).effect (b j) x y * A y x)).symm

/-- **Theorem 5.1(a) (`thm:multi-query`)**: for every `f ∈ ℱ(m)`, `⟨+|ψ_f⟩ = μ` and the single-shot
outcome probability `Pr(+ | f) = |⟨+|ψ_f⟩|² = μ²` is constant across the class. -/
theorem singleShot_plus_prob_const [Fintype α] [DecidableEq α] [Nonempty α] {m : ℕ} {f : α → Bool}
    (hf : f ∈ exactWeightClass α m) :
    inner ℂ (plusState α) (addressState f) = ((classPhaseBias (Fintype.card α) m : ℝ) : ℂ) ∧
      (plusPerpPOVM α).prob (addressState f) true = lambdaPlus (Fintype.card α) m := by
  refine ⟨?_, ?_⟩
  · rw [inner_plusState_addressState, phaseBias_of_mem_exactWeightClass hf]
  · rw [plusPerpPOVM_prob_addressState_true, phaseBias_of_mem_exactWeightClass hf,
      ← lambdaPlus_eq_sq]

/-- Exact joint outcome probability of `b : Fin t → Bool` when measuring `ρ_p^{(t)}` with the
separable POVM `separablePlusPerpPOVM α t`. -/
theorem separablePlusPerpPOVM_densityProb_multiQuery [Fintype α] [DecidableEq α] [Nonempty α]
    (t : ℕ) {m : ℕ} (hm : m ≤ Fintype.card α) (b : Fin t → Bool) :
    (separablePlusPerpPOVM α t).densityProb (multiQueryEnsembleState α t m) b =
      (lambdaPlus (Fintype.card α) m) ^ (plusCount t b : ℕ) *
        (1 - lambdaPlus (Fintype.card α) m) ^ (t - (plusCount t b : ℕ)) := by
  let q : ℝ := lambdaPlus (Fintype.card α) m
  have hpos : (0 : ℝ) < ((exactWeightClass α m).card : ℝ) := by
    rw [card_exactWeightClass]
    exact Nat.cast_pos.mpr (Nat.choose_pos hm)
  have hterm_single : ∀ (f : α → Bool), f ∈ exactWeightClass α m →
      ∀ c : Bool, ((plusPerpPOVM α).effect c * pureState (addressState f)).trace =
        ((if c then q else 1 - q : ℝ) : ℂ) := by
    intro f hf c
    have hprob : ((plusPerpPOVM α).effect c * pureState (addressState f)).trace =
        (((plusPerpPOVM α).prob (addressState f) c : ℝ) : ℂ) := by
      have htr : ((plusPerpPOVM α).effect c * pureState (addressState f)).trace =
          star (addressState f).ofLp ⬝ᵥ ((plusPerpPOVM α).effect c *ᵥ (addressState f).ofLp) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureState_apply, dotProduct,
          mulVec, Pi.star_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        ring
      rw [htr, ← (plusPerpPOVM α).ofReal_prob (addressState f) c]
    rw [hprob]
    cases c
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [plusPerpPOVM_prob_addressState_false, phaseBias_of_mem_exactWeightClass hf,
        ← lambdaPlus_eq_sq]
    · simp only [↓reduceIte]
      rw [(singleShot_plus_prob_const hf).2]
  have hprod_eq :
      (∏ j : Fin t, if b j then q else 1 - q) =
        q ^ (plusCount t b : ℕ) * (1 - q) ^ (t - (plusCount t b : ℕ)) := by
    have hsplit := Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin t))
      (fun j : Fin t ↦ b j = true) (fun j : Fin t ↦ if b j then q else 1 - q)
    rw [← hsplit]
    have hp1 :
        (∏ j ∈ Finset.univ.filter (fun j : Fin t ↦ b j = true),
          if b j then q else 1 - q) = q ^ (plusCount t b : ℕ) := by
      calc
        _ = ∏ _j ∈ Finset.univ.filter (fun j : Fin t ↦ b j = true), q := by
            refine Finset.prod_congr rfl fun j hj ↦ ?_
            simp [(Finset.mem_filter.mp hj).2]
        _ = q ^ (plusCount t b : ℕ) := by simp [plusCount]
    have hp2 :
        (∏ j ∈ Finset.univ.filter (fun j : Fin t ↦ ¬b j = true),
          if b j then q else 1 - q) = (1 - q) ^ (t - (plusCount t b : ℕ)) := by
      have hcard := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin t))) (fun j : Fin t ↦ b j = true)
      have hnegcard : (Finset.univ.filter (fun j : Fin t ↦ ¬b j = true)).card =
          t - (plusCount t b : ℕ) := by
        simp only [Finset.card_univ, Fintype.card_fin] at hcard
        simp only [plusCount]
        omega
      calc
        _ = ∏ _j ∈ Finset.univ.filter (fun j : Fin t ↦ ¬b j = true), (1 - q) := by
            refine Finset.prod_congr rfl fun j hj ↦ ?_
            simp [(Finset.mem_filter.mp hj).2]
        _ = (1 - q) ^ (t - (plusCount t b : ℕ)) := by rw [Finset.prod_const, hnegcard]
    rw [hp1, hp2]
  unfold POVM.densityProb multiQueryEnsembleState
  rw [Matrix.mul_smul, trace_smul, Matrix.mul_sum, trace_sum]
  have hsum_eq :
      ∑ f ∈ exactWeightClass α m,
        ((separablePlusPerpPOVM α t).effect b *
          Matrix.kroneckerPow (pureState (addressState f)) t).trace =
      ((exactWeightClass α m).card : ℂ) *
        ((q ^ (plusCount t b : ℕ) * (1 - q) ^ (t - (plusCount t b : ℕ)) : ℝ) : ℂ) := by
    have hinner : ∀ f ∈ exactWeightClass α m,
        ((separablePlusPerpPOVM α t).effect b *
          Matrix.kroneckerPow (pureState (addressState f)) t).trace =
          ((q ^ (plusCount t b : ℕ) * (1 - q) ^ (t - (plusCount t b : ℕ)) : ℝ) : ℂ) := by
      intro f hf
      rw [trace_separablePlusPerpPOVM_mul_kroneckerPow]
      simp_rw [hterm_single f hf]
      rw [← Complex.ofReal_prod, hprod_eq]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_eq, smul_eq_mul]
  have hcancel :
      (((exactWeightClass α m).card : ℝ) : ℂ)⁻¹ *
        (((exactWeightClass α m).card : ℂ) *
          ((q ^ (plusCount t b : ℕ) * (1 - q) ^ (t - (plusCount t b : ℕ)) : ℝ) : ℂ)) =
        ((q ^ (plusCount t b : ℕ) * (1 - q) ^ (t - (plusCount t b : ℕ)) : ℝ) : ℂ) := by
    have hc : (((exactWeightClass α m).card : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    have hcast : ((exactWeightClass α m).card : ℂ) = (((exactWeightClass α m).card : ℝ) : ℂ) := by
      simp
    rw [hcast, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  rw [hcancel, Complex.ofReal_re]

/-- **Theorem 5.1(b) (`thm:multi-query`)**: under hypothesis `H_m` (measuring `ρ_p^{(t)}` with
`separablePlusPerpPOVM α t`), the distribution of the `|+⟩`-count `k` is exactly
`Binomial(t, μ²)`. -/
theorem multiQuery_plusCount_law [Fintype α] [DecidableEq α] [Nonempty α]
    (t : ℕ) {m : ℕ} (hm : m ≤ Fintype.card α) :
    (((separablePlusPerpPOVM α t).measureDensity (multiQueryEnsembleState α t m)
        (isDensityMatrix_multiQueryEnsembleState t hm)).map
        (fun b ↦ (plusCount t b : ℕ))).toMeasure =
      ProbabilityTheory.binomial t
        ⟨lambdaPlus (Fintype.card α) m, lambdaPlus_nonneg _ _,
          lambdaPlus_le_one Fintype.card_pos hm⟩ := by
  refine MeasureTheory.Measure.ext_of_singleton fun k ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton k), PMF.map_apply, tsum_fintype,
    ProbabilityTheory.binomial_singleton]
  trans ∑ b : Fin t → Bool,
      if b ∈ exactWeightClass (Fin t) k then
        ENNReal.ofReal
          ((lambdaPlus (Fintype.card α) m) ^ k *
            (1 - lambdaPlus (Fintype.card α) m) ^ (t - k))
      else 0
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hiff : k = (plusCount t b : ℕ) ↔ b ∈ exactWeightClass (Fin t) k := by
      rw [mem_exactWeightClass, plusCount]
      exact eq_comm
    by_cases h : k = (plusCount t b : ℕ)
    · have hmem : b ∈ exactWeightClass (Fin t) k := hiff.mp h
      simp only [hmem, ↓reduceIte]
      simp only [h, ↓reduceIte, POVM.measureDensity_apply,
        separablePlusPerpPOVM_densityProb_multiQuery t hm b]
    · have hnmem : b ∉ exactWeightClass (Fin t) k := mt hiff.mpr h
      simp only [h, hnmem, ↓reduceIte]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, card_exactWeightClass,
    Fintype.card_fin, nsmul_eq_mul]
  have hq0 : 0 ≤ lambdaPlus (Fintype.card α) m := lambdaPlus_nonneg _ _
  have hq1 : lambdaPlus (Fintype.card α) m ≤ 1 := lambdaPlus_le_one Fintype.card_pos hm
  have hprod_nn : 0 ≤ (lambdaPlus (Fintype.card α) m) ^ k *
      (1 - lambdaPlus (Fintype.card α) m) ^ (t - k) :=
    mul_nonneg (pow_nonneg hq0 k) (pow_nonneg (sub_nonneg.mpr hq1) (t - k))
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  ring

end SeparablePOVM

section ChernoffAndLRT

/-- Exact binomial probability mass `P_{t, q}(k) = C(t, k) q^k (1 - q)^{t - k}` for
`k ∈ Fin (t + 1)`. -/
def binomialProb (t : ℕ) (q : ℝ) (k : Fin (t + 1)) : ℝ :=
  (t.choose (k : ℕ) : ℝ) * q ^ (k : ℕ) * (1 - q) ^ (t - (k : ℕ))

theorem binomialProb_nonneg {t : ℕ} {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (k : Fin (t + 1)) :
    0 ≤ binomialProb t q k := by
  unfold binomialProb
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq.1 _))
    (pow_nonneg (sub_nonneg.mpr hq.2) _)

theorem binomialProb_eq_binomial_real_singleton {t : ℕ} {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (k : Fin (t + 1)) :
    binomialProb t q k =
      (ProbabilityTheory.binomial t ⟨q, hq.1, hq.2⟩).real {(k : ℕ)} := by
  rw [ProbabilityTheory.binomial_real_singleton]
  rfl

theorem sum_binomialProb (t : ℕ) (q : ℝ) :
    ∑ k : Fin (t + 1), binomialProb t q k = 1 := by
  unfold binomialProb
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (t.choose k : ℝ) * q ^ k * (1 - q) ^ (t - k))]
  have h := add_pow q (1 - q) t
  rw [add_sub_cancel, one_pow] at h
  refine Eq.trans ?_ h.symm
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Equal-prior likelihood-ratio decision rule on the `|+⟩`-count `k`: decides `H₁` (`true`) iff
`P_{t, q₀}(k) < P_{t, q₁}(k)` and `H₀` (`false`) otherwise (Theorem `thm:multi-query`(c)). -/
noncomputable def lrtDecide (t : ℕ) (q₀ q₁ : ℝ) (k : Fin (t + 1)) : Bool :=
  decide (binomialProb t q₀ k < binomialProb t q₁ k)

/-- Equal-prior error probability of a deterministic decision rule `d : Fin (t + 1) → Bool`
(`false ↦ H₀`, `true ↦ H₁`) distinguishing `Binomial(t, q₀)` from `Binomial(t, q₁)`. -/
noncomputable def countDecisionError (t : ℕ) (q₀ q₁ : ℝ) (d : Fin (t + 1) → Bool) : ℝ :=
  (1 / 2 : ℝ) *
    ((∑ k : Fin (t + 1), if d k = true then binomialProb t q₀ k else 0) +
      (∑ k : Fin (t + 1), if d k = false then binomialProb t q₁ k else 0))

/-- Closed-form equal-prior error probability of the likelihood-ratio test:
`P_err(t) = (1 / 2) ∑_k min(P₀(k), P₁(k))`. -/
theorem countDecisionError_lrtDecide (t : ℕ) (q₀ q₁ : ℝ) :
    countDecisionError t q₀ q₁ (lrtDecide t q₀ q₁) =
      (1 / 2 : ℝ) * ∑ k : Fin (t + 1), min (binomialProb t q₀ k) (binomialProb t q₁ k) := by
  unfold countDecisionError lrtDecide
  rw [← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hlt : binomialProb t q₀ k < binomialProb t q₁ k
  · simp [hlt, min_eq_left hlt.le]
  · simp [hlt, min_eq_right (le_of_not_gt hlt)]

/-- The likelihood-ratio test minimizes equal-prior error probability over all deterministic
decision rules on the count `k`. -/
theorem countDecisionError_lrtDecide_le (t : ℕ) (q₀ q₁ : ℝ) (d : Fin (t + 1) → Bool) :
    countDecisionError t q₀ q₁ (lrtDecide t q₀ q₁) ≤ countDecisionError t q₀ q₁ d := by
  rw [countDecisionError_lrtDecide]
  unfold countDecisionError
  rw [← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by norm_num)
  cases d k <;> simp

private theorem sum_separablePOVM_densityProb_filter {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] (t : ℕ) {m : ℕ} (hm : m ≤ Fintype.card α) (d : Fin (t + 1) → Bool) (c : Bool) :
    (∑ b : Fin t → Bool,
      if d (plusCount t b) = c then
        (separablePlusPerpPOVM α t).densityProb (multiQueryEnsembleState α t m) b
      else 0) =
    ∑ k : Fin (t + 1), if d k = c then binomialProb t (lambdaPlus (Fintype.card α) m) k else 0 := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin (t + 1))))
    (g := plusCount t) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hflt : Finset.univ.filter (fun b : Fin t → Bool ↦ plusCount t b = k) =
      exactWeightClass (Fin t) (k : ℕ) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_exactWeightClass, Fin.ext_iff,
      plusCount]
  rw [hflt]
  have hterm : ∀ b ∈ exactWeightClass (Fin t) (k : ℕ),
      (if d (plusCount t b) = c then
        (separablePlusPerpPOVM α t).densityProb (multiQueryEnsembleState α t m) b
      else 0) =
      if d k = c then
        (lambdaPlus (Fintype.card α) m) ^ (k : ℕ) *
          (1 - lambdaPlus (Fintype.card α) m) ^ (t - (k : ℕ))
      else 0 := fun b hb ↦ by
    have hk : plusCount t b = k := by
      ext
      exact mem_exactWeightClass.mp hb
    rw [hk, separablePlusPerpPOVM_densityProb_multiQuery t hm b, hk]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_exactWeightClass, Fintype.card_fin,
    nsmul_eq_mul]
  by_cases hdc : d k = c
  · simp only [hdc, ↓reduceIte, binomialProb]
    ring
  · simp only [hdc, ↓reduceIte, mul_zero]

/-- Exact equality between the Born-rule equal-prior error probability of measuring
`multiQueryEnsembleState α t mᵢ` with `separablePlusPerpPOVM α t` followed by classical
post-processing `d ∘ plusCount t` and `countDecisionError`. -/
theorem separablePOVM_decisionError_eq_countDecisionError {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] (t : ℕ) {m₀ m₁ : ℕ} (hm₀ : m₀ ≤ Fintype.card α) (hm₁ : m₁ ≤ Fintype.card α)
    (d : Fin (t + 1) → Bool) :
    (1 / 2 : ℝ) *
      ((∑ b : Fin t → Bool,
          if d (plusCount t b) = true then
            (separablePlusPerpPOVM α t).densityProb (multiQueryEnsembleState α t m₀) b
          else 0) +
        (∑ b : Fin t → Bool,
          if d (plusCount t b) = false then
            (separablePlusPerpPOVM α t).densityProb (multiQueryEnsembleState α t m₁) b
          else 0)) =
      countDecisionError t (lambdaPlus (Fintype.card α) m₀) (lambdaPlus (Fintype.card α) m₁) d := by
  unfold countDecisionError
  rw [sum_separablePOVM_densityProb_filter t hm₀ d true,
    sum_separablePOVM_densityProb_filter t hm₁ d false]

/-- Continuous extension of `a^s b^{1 - s}` from `s ∈ (0, 1)` to `s ∈ [0, 1]` when `a = 0` or
`b = 0` (Theorem `thm:multi-query`(c), line 428). -/
noncomputable def chernoffTerm (a b s : ℝ) : ℝ :=
  if a = 0 ∨ b = 0 then 0 else a ^ s * b ^ (1 - s)

/-- Continuous-extension Chernoff affinity
`φ(s) = q₀^s q₁^{1 - s} + (1 - q₀)^s (1 - q₁)^{1 - s}` on `s ∈ [0, 1]`. -/
noncomputable def chernoffAffinity (q₀ q₁ s : ℝ) : ℝ :=
  chernoffTerm q₀ q₁ s + chernoffTerm (1 - q₀) (1 - q₁) s

/-- Minimum Chernoff affinity `M(q₀, q₁) = inf_{s ∈ [0, 1]} φ(s)`. -/
noncomputable def chernoffMin (q₀ q₁ : ℝ) : ℝ :=
  sInf (chernoffAffinity q₀ q₁ '' Set.Icc (0 : ℝ) 1)

/-- Classical Chernoff information `ξ_cl = -log min_{s ∈ [0, 1]} φ(s)`
(Theorem `thm:multi-query`(c)). -/
noncomputable def chernoffInfo (q₀ q₁ : ℝ) : ℝ :=
  -Real.log (chernoffMin q₀ q₁)

theorem chernoffTerm_eq_rpow_of_mem_Ioo {a b s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    chernoffTerm a b s = a ^ s * b ^ (1 - s) := by
  unfold chernoffTerm
  split_ifs with h
  · rcases h with rfl | rfl
    · rw [Real.zero_rpow hs.1.ne', zero_mul]
    · rw [Real.zero_rpow (sub_pos.mpr hs.2).ne', mul_zero]
  · rfl

/-- On the interior `(0, 1)`, `chernoffAffinity` literally equals
`q₀^s q₁^{1 - s} + (1 - q₀)^s (1 - q₁)^{1 - s}`. -/
theorem chernoffAffinity_eq_rpow_of_mem_Ioo (q₀ q₁ : ℝ) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    chernoffAffinity q₀ q₁ s =
      q₀ ^ s * q₁ ^ (1 - s) + (1 - q₀) ^ s * (1 - q₁) ^ (1 - s) := by
  unfold chernoffAffinity
  rw [chernoffTerm_eq_rpow_of_mem_Ioo hs, chernoffTerm_eq_rpow_of_mem_Ioo hs]

theorem chernoffTerm_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (s : ℝ) :
    0 ≤ chernoffTerm a b s := by
  unfold chernoffTerm
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (Real.rpow_nonneg ha s) (Real.rpow_nonneg hb (1 - s))

theorem chernoffAffinity_nonneg {q₀ q₁ : ℝ}
    (hq₀ : q₀ ∈ Set.Icc (0 : ℝ) 1) (hq₁ : q₁ ∈ Set.Icc (0 : ℝ) 1) (s : ℝ) :
    0 ≤ chernoffAffinity q₀ q₁ s :=
  add_nonneg (chernoffTerm_nonneg hq₀.1 hq₁.1 s)
    (chernoffTerm_nonneg (sub_nonneg.mpr hq₀.2) (sub_nonneg.mpr hq₁.2) s)

private theorem continuous_chernoffTerm (a b : ℝ) :
    Continuous (fun s : ℝ ↦ chernoffTerm a b s) := by
  unfold chernoffTerm
  by_cases h : a = 0 ∨ b = 0
  · simp only [h, ↓reduceIte]
    exact continuous_const
  · simp only [h, ↓reduceIte]
    push Not at h
    exact (continuous_const.rpow continuous_id fun _ ↦ Or.inl h.1).mul
      (continuous_const.rpow (continuous_const.sub continuous_id) fun _ ↦ Or.inl h.2)

/-- `chernoffAffinity q₀ q₁` is continuous on `ℝ` (hence on `[0, 1]`). -/
theorem continuous_chernoffAffinity (q₀ q₁ : ℝ) :
    Continuous (chernoffAffinity q₀ q₁) :=
  (continuous_chernoffTerm q₀ q₁).add (continuous_chernoffTerm (1 - q₀) (1 - q₁))

/-- The minimum in `chernoffMin` is attained at some `s* ∈ [0, 1]`. -/
theorem exists_isMinOn_chernoffAffinity (q₀ q₁ : ℝ) :
    ∃ s ∈ Set.Icc (0 : ℝ) 1,
      chernoffAffinity q₀ q₁ s = chernoffMin q₀ q₁ ∧
      ∀ u ∈ Set.Icc (0 : ℝ) 1, chernoffMin q₀ q₁ ≤ chernoffAffinity q₀ q₁ u := by
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  obtain ⟨s, hs, hmin⟩ :=
    isCompact_Icc.exists_isMinOn hne (continuous_chernoffAffinity q₀ q₁).continuousOn
  have hbdd : BddBelow (chernoffAffinity q₀ q₁ '' Set.Icc (0 : ℝ) 1) := by
    refine ⟨chernoffAffinity q₀ q₁ s, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact hmin hu
  have heq : chernoffAffinity q₀ q₁ s = chernoffMin q₀ q₁ := by
    unfold chernoffMin
    refine le_antisymm ?_ (csInf_le hbdd ⟨s, hs, rfl⟩)
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    exact hmin hu
  refine ⟨s, hs, heq, fun u hu ↦ heq ▸ hmin hu⟩

theorem chernoffMin_nonneg {q₀ q₁ : ℝ}
    (hq₀ : q₀ ∈ Set.Icc (0 : ℝ) 1) (hq₁ : q₁ ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ chernoffMin q₀ q₁ := by
  obtain ⟨s, _, hs, _⟩ := exists_isMinOn_chernoffAffinity q₀ q₁
  rw [← hs]
  exact chernoffAffinity_nonneg hq₀ hq₁ s

/-- `chernoffMin q₀ q₁ > 0` iff `Bernoulli(q₀)` and `Bernoulli(q₁)` have overlapping supports. -/
theorem chernoffMin_pos_iff {q₀ q₁ : ℝ}
    (hq₀ : q₀ ∈ Set.Icc (0 : ℝ) 1) (hq₁ : q₁ ∈ Set.Icc (0 : ℝ) 1) :
    0 < chernoffMin q₀ q₁ ↔ ¬((q₀ = 0 ∧ q₁ = 1) ∨ (q₀ = 1 ∧ q₁ = 0)) := by
  obtain ⟨s, _, hs, hle⟩ := exists_isMinOn_chernoffAffinity q₀ q₁
  constructor
  · intro hpos hdisj
    have h0 : chernoffAffinity q₀ q₁ (1 / 2) = 0 := by
      rcases hdisj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [chernoffAffinity, chernoffTerm]
    have hle0 := hle (1 / 2) (by norm_num)
    linarith
  · intro hndisj
    rw [← hs]
    unfold chernoffAffinity chernoffTerm
    by_cases h1 : q₀ = 0 ∨ q₁ = 0
    · have h2 : ¬(1 - q₀ = 0 ∨ 1 - q₁ = 0) := by
        rintro (h10 | h11)
        · have hq01 : q₀ = 1 := by linarith
          rcases h1 with hq00 | hq10
          · linarith
          · exact hndisj (Or.inr ⟨hq01, hq10⟩)
        · have hq11 : q₁ = 1 := by linarith
          rcases h1 with hq00 | hq10
          · exact hndisj (Or.inl ⟨hq00, hq11⟩)
          · linarith
      simp only [h1, h2, ↓reduceIte, zero_add]
      push Not at h2
      have ha : 0 < 1 - q₀ := lt_of_le_of_ne (sub_nonneg.mpr hq₀.2) (Ne.symm h2.1)
      have hb : 0 < 1 - q₁ := lt_of_le_of_ne (sub_nonneg.mpr hq₁.2) (Ne.symm h2.2)
      exact mul_pos (Real.rpow_pos_of_pos ha s) (Real.rpow_pos_of_pos hb (1 - s))
    · simp only [h1, ↓reduceIte]
      push Not at h1
      have ha : 0 < q₀ := lt_of_le_of_ne hq₀.1 (Ne.symm h1.1)
      have hb : 0 < q₁ := lt_of_le_of_ne hq₁.1 (Ne.symm h1.2)
      have hp1 : 0 < q₀ ^ s * q₁ ^ (1 - s) :=
        mul_pos (Real.rpow_pos_of_pos ha s) (Real.rpow_pos_of_pos hb (1 - s))
      have hp2 : 0 ≤ chernoffTerm (1 - q₀) (1 - q₁) s :=
        chernoffTerm_nonneg (sub_nonneg.mpr hq₀.2) (sub_nonneg.mpr hq₁.2) s
      unfold chernoffTerm at hp2
      linarith

private theorem min_le_rpow_mul_rpow {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    min a b ≤ a ^ s * b ^ (1 - s) := by
  by_cases h0 : min a b = 0
  · rw [h0]
    exact mul_nonneg (Real.rpow_nonneg ha s) (Real.rpow_nonneg hb (1 - s))
  · have hpos : 0 < min a b := lt_of_le_of_ne (le_min ha hb) (Ne.symm h0)
    have h1 : (min a b) ^ s ≤ a ^ s :=
      Real.rpow_le_rpow hpos.le (min_le_left a b) hs.1.le
    have h2 : (min a b) ^ (1 - s) ≤ b ^ (1 - s) :=
      Real.rpow_le_rpow hpos.le (min_le_right a b) (sub_nonneg.mpr hs.2.le)
    calc
      min a b = (min a b) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ = (min a b) ^ (s + (1 - s)) := by ring_nf
      _ = (min a b) ^ s * (min a b) ^ (1 - s) := Real.rpow_add hpos s (1 - s)
      _ ≤ a ^ s * b ^ (1 - s) :=
        mul_le_mul h1 h2 (Real.rpow_nonneg hpos.le _) (Real.rpow_nonneg ha _)

private theorem binomialProb_rpow_mul {t : ℕ} {q₀ q₁ s : ℝ}
    (hq₀ : q₀ ∈ Set.Icc (0 : ℝ) 1) (hq₁ : q₁ ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (k : Fin (t + 1)) :
    (binomialProb t q₀ k) ^ s * (binomialProb t q₁ k) ^ (1 - s) =
      (t.choose (k : ℕ) : ℝ) * (chernoffTerm q₀ q₁ s) ^ (k : ℕ) *
        (chernoffTerm (1 - q₀) (1 - q₁) s) ^ (t - (k : ℕ)) := by
  have hC : (0 : ℝ) ≤ (t.choose (k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hq0k : 0 ≤ q₀ ^ (k : ℕ) := pow_nonneg hq₀.1 _
  have hq1k : 0 ≤ q₁ ^ (k : ℕ) := pow_nonneg hq₁.1 _
  have h1q0 : 0 ≤ (1 - q₀) ^ (t - (k : ℕ)) := pow_nonneg (sub_nonneg.mpr hq₀.2) _
  have h1q1 : 0 ≤ (1 - q₁) ^ (t - (k : ℕ)) := pow_nonneg (sub_nonneg.mpr hq₁.2) _
  unfold binomialProb
  rw [Real.mul_rpow (mul_nonneg hC hq0k) h1q0, Real.mul_rpow hC hq0k,
    Real.mul_rpow (mul_nonneg hC hq1k) h1q1, Real.mul_rpow hC hq1k]
  have hCprod : (t.choose (k : ℕ) : ℝ) ^ s * (t.choose (k : ℕ) : ℝ) ^ (1 - s) =
      (t.choose (k : ℕ) : ℝ) := by
    by_cases hC0 : (t.choose (k : ℕ) : ℝ) = 0
    · rw [hC0, Real.zero_rpow hs.1.ne', zero_mul]
    · have hCpos : 0 < (t.choose (k : ℕ) : ℝ) := lt_of_le_of_ne hC (Ne.symm hC0)
      rw [← Real.rpow_add hCpos, add_sub_cancel, Real.rpow_one]
  have hpow_rpow : ∀ (a b : ℝ) (n : ℕ), 0 ≤ a → 0 ≤ b →
      (a ^ n) ^ s * (b ^ n) ^ (1 - s) = (chernoffTerm a b s) ^ n := by
    intro a b n ha hb
    rw [chernoffTerm_eq_rpow_of_mem_Ioo hs, mul_pow,
      ← Real.rpow_natCast a n, ← Real.rpow_mul ha, mul_comm (n : ℝ) s, Real.rpow_mul ha,
      Real.rpow_natCast,
      ← Real.rpow_natCast b n, ← Real.rpow_mul hb, mul_comm (n : ℝ) (1 - s), Real.rpow_mul hb,
      Real.rpow_natCast]
  calc
    (t.choose (k : ℕ) : ℝ) ^ s * (q₀ ^ (k : ℕ)) ^ s * ((1 - q₀) ^ (t - (k : ℕ))) ^ s *
        ((t.choose (k : ℕ) : ℝ) ^ (1 - s) * (q₁ ^ (k : ℕ)) ^ (1 - s) *
          ((1 - q₁) ^ (t - (k : ℕ))) ^ (1 - s))
      = ((t.choose (k : ℕ) : ℝ) ^ s * (t.choose (k : ℕ) : ℝ) ^ (1 - s)) *
          ((q₀ ^ (k : ℕ)) ^ s * (q₁ ^ (k : ℕ)) ^ (1 - s)) *
          (((1 - q₀) ^ (t - (k : ℕ))) ^ s * ((1 - q₁) ^ (t - (k : ℕ))) ^ (1 - s)) := by ring
    _ = (t.choose (k : ℕ) : ℝ) * (chernoffTerm q₀ q₁ s) ^ (k : ℕ) *
          (chernoffTerm (1 - q₀) (1 - q₁) s) ^ (t - (k : ℕ)) := by
        rw [hCprod, hpow_rpow q₀ q₁ k hq₀.1 hq₁.1,
          hpow_rpow (1 - q₀) (1 - q₁) (t - k) (sub_nonneg.mpr hq₀.2) (sub_nonneg.mpr hq₁.2)]

/-- Unconditional Chernoff upper bound on `P_err(t)` in terms of `chernoffMin` (valid for all
`q₀, q₁ ∈ [0, 1]`, including disjoint supports where `chernoffMin = 0`). -/
theorem countDecisionError_lrtDecide_le_chernoffMin_pow (t : ℕ) {q₀ q₁ : ℝ}
    (hq₀ : q₀ ∈ Set.Icc (0 : ℝ) 1) (hq₁ : q₁ ∈ Set.Icc (0 : ℝ) 1) :
    countDecisionError t q₀ q₁ (lrtDecide t q₀ q₁) ≤
      (1 / 2 : ℝ) * (chernoffMin q₀ q₁) ^ t := by
  have hIoo : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      countDecisionError t q₀ q₁ (lrtDecide t q₀ q₁) ≤
        (1 / 2 : ℝ) * (chernoffAffinity q₀ q₁ s) ^ t := by
    intro s hs
    rw [countDecisionError_lrtDecide]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc
      ∑ k : Fin (t + 1), min (binomialProb t q₀ k) (binomialProb t q₁ k)
        ≤ ∑ k : Fin (t + 1), (binomialProb t q₀ k) ^ s * (binomialProb t q₁ k) ^ (1 - s) :=
          Finset.sum_le_sum fun k _ ↦
            min_le_rpow_mul_rpow (binomialProb_nonneg hq₀ k) (binomialProb_nonneg hq₁ k) hs
      _ = ∑ k : Fin (t + 1), (t.choose (k : ℕ) : ℝ) * (chernoffTerm q₀ q₁ s) ^ (k : ℕ) *
            (chernoffTerm (1 - q₀) (1 - q₁) s) ^ (t - (k : ℕ)) := by
          refine Finset.sum_congr rfl fun k _ ↦ binomialProb_rpow_mul hq₀ hq₁ hs k
      _ = (chernoffAffinity q₀ q₁ s) ^ t := by
          rw [Fin.sum_univ_eq_sum_range
            (fun k ↦ (t.choose k : ℝ) * (chernoffTerm q₀ q₁ s) ^ k *
              (chernoffTerm (1 - q₀) (1 - q₁) s) ^ (t - k)),
            chernoffAffinity, add_pow]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
  have hIcc : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      countDecisionError t q₀ q₁ (lrtDecide t q₀ q₁) ≤
        (1 / 2 : ℝ) * (chernoffAffinity q₀ q₁ s) ^ t := by
    intro s hs
    have hmem : s ∈ closure (Set.Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)]
      exact hs
    have hcont : Continuous (fun u : ℝ ↦ (1 / 2 : ℝ) * (chernoffAffinity q₀ q₁ u) ^ t) :=
      continuous_const.mul ((continuous_chernoffAffinity q₀ q₁).pow t)
    have hclosed : IsClosed {u : ℝ |
        countDecisionError t q₀ q₁ (lrtDecide t q₀ q₁) ≤
          (1 / 2 : ℝ) * (chernoffAffinity q₀ q₁ u) ^ t} :=
      isClosed_le continuous_const hcont
    exact hclosed.closure_subset_iff.mpr hIoo hmem
  obtain ⟨s, hs, hmin, _⟩ := exists_isMinOn_chernoffAffinity q₀ q₁
  rw [← hmin]
  exact hIcc s hs

/-- Exponential Chernoff bound `P_err(t) ≤ (1 / 2) exp(-t ξ_cl)` whenever `Bernoulli(q₀)` and
`Bernoulli(q₁)` do not have disjoint supports (so `chernoffMin > 0` and `ξ_cl` is finite). -/
theorem countDecisionError_lrtDecide_le_exp_chernoffInfo (t : ℕ) {q₀ q₁ : ℝ}
    (hq₀ : q₀ ∈ Set.Icc (0 : ℝ) 1) (hq₁ : q₁ ∈ Set.Icc (0 : ℝ) 1)
    (hndisj : ¬((q₀ = 0 ∧ q₁ = 1) ∨ (q₀ = 1 ∧ q₁ = 0))) :
    countDecisionError t q₀ q₁ (lrtDecide t q₀ q₁) ≤
      (1 / 2 : ℝ) * Real.exp (-(t : ℝ) * chernoffInfo q₀ q₁) := by
  have hpos : 0 < chernoffMin q₀ q₁ := (chernoffMin_pos_iff hq₀ hq₁).mpr hndisj
  have hexp : Real.exp (-(t : ℝ) * chernoffInfo q₀ q₁) = (chernoffMin q₀ q₁) ^ t := by
    unfold chernoffInfo
    rw [mul_neg, neg_mul, neg_neg, mul_comm, ← Real.rpow_def_of_pos hpos, Real.rpow_natCast]
  rw [hexp]
  exact countDecisionError_lrtDecide_le_chernoffMin_pow t hq₀ hq₁

/-- Disjoint-support case (`{q₀, q₁} = {0, 1}`, corresponding to `ξ_cl = +∞`): for `t ≥ 1`,
`P_err(t) = 0`. -/
theorem countDecisionError_lrtDecide_eq_zero_of_disjoint {t : ℕ} (ht : 1 ≤ t) {q₀ q₁ : ℝ}
    (hq₀ : q₀ ∈ Set.Icc (0 : ℝ) 1) (hq₁ : q₁ ∈ Set.Icc (0 : ℝ) 1)
    (hdisj : (q₀ = 0 ∧ q₁ = 1) ∨ (q₀ = 1 ∧ q₁ = 0)) :
    countDecisionError t q₀ q₁ (lrtDecide t q₀ q₁) = 0 := by
  have hmin0 : chernoffMin q₀ q₁ = 0 := by
    have hnn := chernoffMin_nonneg hq₀ hq₁
    have hnp : ¬0 < chernoffMin q₀ q₁ := by
      rw [chernoffMin_pos_iff hq₀ hq₁]
      exact not_not.mpr hdisj
    linarith
  have hle := countDecisionError_lrtDecide_le_chernoffMin_pow t hq₀ hq₁
  rw [hmin0, zero_pow (by omega), mul_zero] at hle
  have hge : 0 ≤ countDecisionError t q₀ q₁ (lrtDecide t q₀ q₁) := by
    rw [countDecisionError_lrtDecide]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦ ?_)
    exact le_min (binomialProb_nonneg hq₀ k) (binomialProb_nonneg hq₁ k)
  linarith

/-- **Theorem 5.1 (Achievable separable multi-query strategy, `thm:multi-query`)**:
packages (a) constant single-shot probability `μ²`, (b) exact `Binomial(t, μ²)` law of the
`|+⟩`-count under `ρ_p^{(t)}`, and (c) equal-prior likelihood-ratio error bound in terms of the
classical Chernoff information `ξ_cl` (including zero error on disjoint supports for `t ≥ 1`). -/
theorem multiQuery_separable_strategy {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {t m₀ m₁ : ℕ} (ht : 1 ≤ t) (hm₀ : m₀ ≤ Fintype.card α) (hm₁ : m₁ ≤ Fintype.card α) :
    (∀ f ∈ exactWeightClass α m₀,
      inner ℂ (plusState α) (addressState f) = ((classPhaseBias (Fintype.card α) m₀ : ℝ) : ℂ) ∧
        (plusPerpPOVM α).prob (addressState f) true = lambdaPlus (Fintype.card α) m₀) ∧
    ((((separablePlusPerpPOVM α t).measureDensity (multiQueryEnsembleState α t m₀)
        (isDensityMatrix_multiQueryEnsembleState t hm₀)).map
          (fun b ↦ (plusCount t b : ℕ))).toMeasure =
      ProbabilityTheory.binomial t
        ⟨lambdaPlus (Fintype.card α) m₀, lambdaPlus_nonneg _ _,
          lambdaPlus_le_one Fintype.card_pos hm₀⟩) ∧
    ((((separablePlusPerpPOVM α t).measureDensity (multiQueryEnsembleState α t m₁)
        (isDensityMatrix_multiQueryEnsembleState t hm₁)).map
          (fun b ↦ (plusCount t b : ℕ))).toMeasure =
      ProbabilityTheory.binomial t
        ⟨lambdaPlus (Fintype.card α) m₁, lambdaPlus_nonneg _ _,
          lambdaPlus_le_one Fintype.card_pos hm₁⟩) ∧
    countDecisionError t (lambdaPlus (Fintype.card α) m₀) (lambdaPlus (Fintype.card α) m₁)
        (lrtDecide t (lambdaPlus (Fintype.card α) m₀) (lambdaPlus (Fintype.card α) m₁)) ≤
      (1 / 2 : ℝ) *
        (chernoffMin (lambdaPlus (Fintype.card α) m₀) (lambdaPlus (Fintype.card α) m₁)) ^ t ∧
    (0 < chernoffMin (lambdaPlus (Fintype.card α) m₀) (lambdaPlus (Fintype.card α) m₁) →
      countDecisionError t (lambdaPlus (Fintype.card α) m₀) (lambdaPlus (Fintype.card α) m₁)
          (lrtDecide t (lambdaPlus (Fintype.card α) m₀) (lambdaPlus (Fintype.card α) m₁)) ≤
        (1 / 2 : ℝ) * Real.exp (-(t : ℝ) *
          chernoffInfo (lambdaPlus (Fintype.card α) m₀) (lambdaPlus (Fintype.card α) m₁))) ∧
    (chernoffMin (lambdaPlus (Fintype.card α) m₀) (lambdaPlus (Fintype.card α) m₁) = 0 →
      countDecisionError t (lambdaPlus (Fintype.card α) m₀) (lambdaPlus (Fintype.card α) m₁)
          (lrtDecide t (lambdaPlus (Fintype.card α) m₀) (lambdaPlus (Fintype.card α) m₁)) = 0) := by
  have hq₀ : lambdaPlus (Fintype.card α) m₀ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨lambdaPlus_nonneg _ _, lambdaPlus_le_one Fintype.card_pos hm₀⟩
  have hq₁ : lambdaPlus (Fintype.card α) m₁ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨lambdaPlus_nonneg _ _, lambdaPlus_le_one Fintype.card_pos hm₁⟩
  refine ⟨fun f hf ↦ singleShot_plus_prob_const hf,
    multiQuery_plusCount_law t hm₀,
    multiQuery_plusCount_law t hm₁,
    countDecisionError_lrtDecide_le_chernoffMin_pow t hq₀ hq₁,
    fun hpos ↦ countDecisionError_lrtDecide_le_exp_chernoffInfo t hq₀ hq₁
      ((chernoffMin_pos_iff hq₀ hq₁).mp hpos),
    fun h0 ↦ ?_⟩
  have hdisj : (lambdaPlus (Fintype.card α) m₀ = 0 ∧ lambdaPlus (Fintype.card α) m₁ = 1) ∨
      (lambdaPlus (Fintype.card α) m₀ = 1 ∧ lambdaPlus (Fintype.card α) m₁ = 0) := by
    by_contra hndisj
    have hpos := (chernoffMin_pos_iff hq₀ hq₁).mpr hndisj
    linarith
  exact countDecisionError_lrtDecide_eq_zero_of_disjoint ht hq₀ hq₁ hdisj

end ChernoffAndLRT

section SmallGapScaling

/-- Threshold decision rule "decide `p₁` (`true`) iff `k ≥ 1`" (Corollary in Section 5). -/
def posCountDecide (t : ℕ) (k : Fin (t + 1)) : Bool :=
  decide (1 ≤ (k : ℕ))

/-- For `q₀ = 0` (`p₀ = 1/2`), the binomial mass is concentrated at `k = 0`. -/
theorem binomialProb_zero (t : ℕ) (k : Fin (t + 1)) :
    binomialProb t 0 k = if (k : ℕ) = 0 then 1 else 0 := by
  unfold binomialProb
  by_cases hk : (k : ℕ) = 0
  · simp [hk]
  · simp [hk, zero_pow hk]

/-- Exact error probability of the `k ≥ 1` threshold rule when `q₀ = 0` (`p₀ = 1/2`):
`P_err(t) = (1 / 2) (1 - q₁)^t` (Corollary in Section 5). -/
theorem countDecisionError_posCountDecide_zero {t : ℕ} (q₁ : ℝ) :
    countDecisionError t 0 q₁ (posCountDecide t) = (1 / 2 : ℝ) * (1 - q₁) ^ t := by
  unfold countDecisionError posCountDecide
  have h0 : (∑ k : Fin (t + 1), if decide (1 ≤ (k : ℕ)) = true then binomialProb t 0 k else 0) =
      0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [binomialProb_zero]
    by_cases hk : 1 ≤ (k : ℕ)
    · have hk0 : (k : ℕ) ≠ 0 := by omega
      simp [hk, hk0]
    · simp [hk]
  have h2 : (∑ k : Fin (t + 1), if decide (1 ≤ (k : ℕ)) = false then binomialProb t q₁ k else 0) =
      (1 - q₁) ^ t := by
    have hite : ∀ k : Fin (t + 1),
        (if decide (1 ≤ (k : ℕ)) = false then binomialProb t q₁ k else 0) =
          if k = 0 then (1 - q₁) ^ t else 0 := fun k ↦ by
      by_cases hk : k = 0
      · subst hk
        simp [binomialProb]
      · have hpos : 1 ≤ (k : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hk)
        simp [hk, hpos]
    simp_rw [hite]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [h0, h2, zero_add]

/-- **Corollary 5.2 (part 1, LRT reduction and exact error)**: for `q₀ = 0` (`p₀ = 1/2`),
`q₁ ∈ [0, 1]`, and any `t : ℕ`, the likelihood-ratio test has exact error probability
`P_err(t) = (1 / 2) (1 - q₁)^t`, matching `posCountDecide t` (and coinciding pointwise with
`posCountDecide t` whenever `0 < q₁ < 1`). -/
theorem smallGap_lrt_and_error (t : ℕ) {q₁ : ℝ} (hq₁ : q₁ ∈ Set.Icc (0 : ℝ) 1) :
    countDecisionError t 0 q₁ (lrtDecide t 0 q₁) = (1 / 2 : ℝ) * (1 - q₁) ^ t ∧
      countDecisionError t 0 q₁ (posCountDecide t) = (1 / 2 : ℝ) * (1 - q₁) ^ t ∧
      (0 < q₁ → q₁ < 1 → lrtDecide t 0 q₁ = posCountDecide t) := by
  have herr_pos : countDecisionError t 0 q₁ (posCountDecide t) = (1 / 2 : ℝ) * (1 - q₁) ^ t :=
    countDecisionError_posCountDecide_zero q₁
  have herr_lrt : countDecisionError t 0 q₁ (lrtDecide t 0 q₁) = (1 / 2 : ℝ) * (1 - q₁) ^ t := by
    rw [countDecisionError_lrtDecide]
    congr 1
    have hterm : ∀ k : Fin (t + 1),
        min (binomialProb t 0 k) (binomialProb t q₁ k) = if k = 0 then (1 - q₁) ^ t else 0 := by
      intro k
      rw [binomialProb_zero]
      by_cases hk : k = 0
      · subst hk
        simp only [Fin.val_zero, ↓reduceIte, binomialProb, Nat.choose_zero_right, Nat.cast_one,
          pow_zero, mul_one, Nat.sub_zero, one_mul]
        have hle1 : (1 - q₁) ^ t ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hq₁.2) (by linarith [hq₁.1])
        exact min_eq_right hle1
      · have hk0 : (k : ℕ) ≠ 0 := Fin.val_ne_of_ne hk
        simp only [hk, hk0, ↓reduceIte]
        exact min_eq_left (binomialProb_nonneg hq₁ k)
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine ⟨herr_lrt, herr_pos, fun hq1pos hq1lt1 ↦ ?_⟩
  funext k
  unfold lrtDecide posCountDecide
  rw [binomialProb_zero]
  by_cases hk : k = 0
  · subst hk
    have hle1 : (1 - q₁) ^ t ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hq₁.2) (by linarith [hq₁.1])
    simp only [Fin.val_zero, ↓reduceIte, binomialProb, Nat.choose_zero_right, Nat.cast_one,
      pow_zero, mul_one, Nat.sub_zero, one_mul]
    rw [decide_eq_false (not_lt.mpr hle1)]
    rfl
  · have hpos : 1 ≤ (k : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hk)
    have hk0 : (k : ℕ) ≠ 0 := by omega
    simp only [hk0, ↓reduceIte, hpos, decide_true, decide_eq_true_eq]
    unfold binomialProb
    have hch : (0 : ℝ) < (t.choose (k : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp k.isLt))
    have hp1 : 0 < q₁ ^ (k : ℕ) := pow_pos hq1pos _
    have hp2 : 0 < (1 - q₁) ^ (t - (k : ℕ)) := pow_pos (sub_pos.mpr hq1lt1) _
    positivity

/-- **Corollary 5.2 (part 2, explicit non-asymptotic `Θ(1 / ε²)` bounds)**:
for `p₀ = 1/2` (`μ₀² = 0`), `p₁ = 1/2 + ε` (`μ₁² = 4 ε²`, `0 < |ε| ≤ 1/2`), and any target error
`δ ∈ (0, 1/2)`:
1. Sufficiency: `t ≥ log(1 / (2δ)) / (4 ε²)` implies `P_err(t) ≤ δ` (success probability `≥ 1 - δ`).
2. Necessity: `P_err(t) ≤ δ` implies `t ≥ (1 - 2δ) / (4 ε²)`. -/
theorem smallGap_query_bounds {ε δ : ℝ} {t : ℕ}
    (hε0 : 0 < |ε|) (hε1 : |ε| ≤ 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    (Real.log (1 / (2 * δ)) / (4 * ε ^ 2) ≤ (t : ℝ) →
      (1 / 2 : ℝ) * (1 - 4 * ε ^ 2) ^ t ≤ δ) ∧
    ((1 / 2 : ℝ) * (1 - 4 * ε ^ 2) ^ t ≤ δ →
      (1 - 2 * δ) / (4 * ε ^ 2) ≤ (t : ℝ)) := by
  have hεsq_pos : 0 < 4 * ε ^ 2 := by
    have : 0 < ε ^ 2 := sq_pos_of_ne_zero (abs_pos.mp hε0)
    linarith
  have hεsq_le : 4 * ε ^ 2 ≤ 1 := by
    have hsq : ε ^ 2 ≤ (1 / 2) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg ε) hε1 2
    linarith
  constructor
  · intro ht
    have hmul : Real.log (1 / (2 * δ)) ≤ (t : ℝ) * (4 * ε ^ 2) :=
      (div_le_iff₀ hεsq_pos).mp ht
    have hbase : 1 - 4 * ε ^ 2 ≤ Real.exp (-(4 * ε ^ 2)) := by
      linarith [Real.add_one_le_exp (-(4 * ε ^ 2))]
    have hpow : (1 - 4 * ε ^ 2) ^ t ≤ Real.exp (-((t : ℝ) * (4 * ε ^ 2))) := by
      calc
        (1 - 4 * ε ^ 2) ^ t ≤ (Real.exp (-(4 * ε ^ 2))) ^ t :=
          pow_le_pow_left₀ (by linarith) hbase t
        _ = Real.exp ((t : ℝ) * (-(4 * ε ^ 2))) := (Real.exp_nat_mul _ t).symm
        _ = Real.exp (-((t : ℝ) * (4 * ε ^ 2))) := by ring_nf
    have hexp_le : Real.exp (-((t : ℝ) * (4 * ε ^ 2))) ≤ 2 * δ := by
      have hneg : -((t : ℝ) * (4 * ε ^ 2)) ≤ Real.log (2 * δ) := by
        have hlog : Real.log (1 / (2 * δ)) = -Real.log (2 * δ) := by
          rw [one_div, Real.log_inv]
        linarith
      calc
        Real.exp (-((t : ℝ) * (4 * ε ^ 2))) ≤ Real.exp (Real.log (2 * δ)) :=
          Real.exp_le_exp.mpr hneg
        _ = 2 * δ := Real.exp_log (by linarith)
    linarith
  · intro herr
    have hbern : 1 - (t : ℝ) * (4 * ε ^ 2) ≤ (1 - 4 * ε ^ 2) ^ t := by
      have h := one_add_mul_le_pow (a := -(4 * ε ^ 2)) (by linarith : (-2 : ℝ) ≤ -(4 * ε ^ 2)) t
      rw [← sub_eq_add_neg] at h
      linarith
    have hmul : 1 - 2 * δ ≤ (t : ℝ) * (4 * ε ^ 2) := by linarith
    exact (div_le_iff₀ hεsq_pos).mpr hmul

/-- Exact-weight specialization of Corollary 5.2 for `m₀ = N / 2` (`Even N`) and `m₁ ≤ N` with
`ε = m₁ / N - 1 / 2 ≠ 0`. -/
theorem smallGap_exactWeight_scaling {N m₁ t : ℕ} {δ : ℝ}
    (hN : 2 ≤ N) (heven : Even N) (hm₁ : m₁ ≤ N)
    (hε : classBias N m₁ - 1 / 2 ≠ 0) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let ε : ℝ := classBias N m₁ - 1 / 2
    lambdaPlus N (N / 2) = 0 ∧
      lambdaPlus N m₁ = 4 * ε ^ 2 ∧
      countDecisionError t (lambdaPlus N (N / 2)) (lambdaPlus N m₁)
          (lrtDecide t (lambdaPlus N (N / 2)) (lambdaPlus N m₁)) =
        (1 / 2 : ℝ) * (1 - 4 * ε ^ 2) ^ t ∧
      (Real.log (1 / (2 * δ)) / (4 * ε ^ 2) ≤ (t : ℝ) →
        countDecisionError t (lambdaPlus N (N / 2)) (lambdaPlus N m₁)
          (lrtDecide t (lambdaPlus N (N / 2)) (lambdaPlus N m₁)) ≤ δ) ∧
      (countDecisionError t (lambdaPlus N (N / 2)) (lambdaPlus N m₁)
          (lrtDecide t (lambdaPlus N (N / 2)) (lambdaPlus N m₁)) ≤ δ →
        (1 - 2 * δ) / (4 * ε ^ 2) ≤ (t : ℝ)) := by
  intro ε
  have hμ0 : lambdaPlus N (N / 2) = 0 := lambdaPlus_half_of_even hN heven
  have hμ1 : lambdaPlus N m₁ = 4 * ε ^ 2 := by
    rw [lambdaPlus_eq_sq, classPhaseBias_eq]
    dsimp [ε]
    ring
  have hq₁ : lambdaPlus N m₁ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨lambdaPlus_nonneg N m₁, lambdaPlus_le_one (by omega) hm₁⟩
  have hε0 : 0 < |ε| := abs_pos.mpr hε
  have hε1 : |ε| ≤ 1 / 2 := by
    have hsq : 4 * ε ^ 2 ≤ 1 := by linarith [hq₁.2, hμ1]
    have habs : |ε| ^ 2 ≤ (1 / 2) ^ 2 := by rw [sq_abs]; linarith
    nlinarith [abs_nonneg ε]
  have herr :
      countDecisionError t (lambdaPlus N (N / 2)) (lambdaPlus N m₁)
        (lrtDecide t (lambdaPlus N (N / 2)) (lambdaPlus N m₁)) =
      (1 / 2 : ℝ) * (1 - 4 * ε ^ 2) ^ t := by
    rw [hμ0, (smallGap_lrt_and_error t hq₁).1, hμ1]
  have hb := smallGap_query_bounds (t := t) hε0 hε1 hδ0 hδ1
  refine ⟨hμ0, hμ1, herr, ?_, ?_⟩
  · intro hle
    rw [herr]
    exact hb.1 hle
  · intro hle
    rw [herr] at hle
    exact hb.2 hle

/-- Exact minimum number of separable queries needed to achieve error at most `δ` between
`p₀ = 1/2` and `p₁ = 1/2 + ε` (returns `0` outside `0 < |ε| ≤ 1/2, 0 < δ < 1/2`). -/
noncomputable def minQueriesForError (δ ε : ℝ) : ℕ :=
  sInf {t : ℕ | 1 ≤ t ∧ (1 / 2 : ℝ) * (1 - 4 * ε ^ 2) ^ t ≤ δ}

/-- **Corollary 5.2 (part 3, asymptotic `Θ(1 / ε²)` scaling)**:
for every fixed target error `δ ∈ (0, 1/2)` (equivalently constant success probability
`1 - δ ∈ (1/2, 1)`), the exact minimum number of separable queries satisfies
`minQueriesForError δ ε = Θ(1 / ε²)` as `ε → 0⁺`. -/
theorem smallGap_minQueries_isTheta {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    (fun ε : ℝ ↦ (minQueriesForError δ ε : ℝ)) =Θ[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ 1 / ε ^ 2) := by
  have hlog_pos : 0 < Real.log (1 / (2 * δ)) := by
    refine Real.log_pos ?_
    rw [one_lt_div (by linarith)]
    linarith
  have h12δ_pos : 0 < 1 - 2 * δ := by linarith
  have hbound : ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2),
      (1 - 2 * δ) / 4 * (1 / ε ^ 2) ≤ (minQueriesForError δ ε : ℝ) ∧
        (minQueriesForError δ ε : ℝ) ≤ (Real.log (1 / (2 * δ)) / 4 + 1) * (1 / ε ^ 2) := by
    intro ε hε
    have hε0 : 0 < |ε| := by rw [abs_of_pos hε.1]; exact hε.1
    have hε1 : |ε| ≤ 1 / 2 := by rw [abs_of_pos hε.1]; exact hε.2.le
    let S : Set ℕ := {t : ℕ | 1 ≤ t ∧ (1 / 2 : ℝ) * (1 - 4 * ε ^ 2) ^ t ≤ δ}
    let t₀ : ℕ := Nat.ceil (Real.log (1 / (2 * δ)) / (4 * ε ^ 2)) + 1
    have ht₀_ge : Real.log (1 / (2 * δ)) / (4 * ε ^ 2) ≤ (t₀ : ℝ) := by
      have hceil := Nat.le_ceil (Real.log (1 / (2 * δ)) / (4 * ε ^ 2))
      have hcast : (Nat.ceil (Real.log (1 / (2 * δ)) / (4 * ε ^ 2)) : ℝ) ≤ (t₀ : ℝ) := by
        dsimp [t₀]; push_cast; linarith
      exact hceil.trans hcast
    have ht₀_mem : t₀ ∈ S :=
      ⟨by omega, (smallGap_query_bounds (t := t₀) hε0 hε1 hδ0 hδ1).1 ht₀_ge⟩
    have hmem : minQueriesForError δ ε ∈ S := Nat.sInf_mem ⟨t₀, ht₀_mem⟩
    have hle_t₀ : minQueriesForError δ ε ≤ t₀ := Nat.sInf_le ht₀_mem
    have hlow : (1 - 2 * δ) / (4 * ε ^ 2) ≤ (minQueriesForError δ ε : ℝ) :=
      (smallGap_query_bounds hε0 hε1 hδ0 hδ1).2 hmem.2
    have hεsq_pos : 0 < ε ^ 2 := sq_pos_of_pos hε.1
    have hεsq_le : 4 * ε ^ 2 ≤ 1 := by nlinarith [hε.1, hε.2]
    have h1_le_inv : 1 ≤ 1 / (4 * ε ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hceil_lt : (Nat.ceil (Real.log (1 / (2 * δ)) / (4 * ε ^ 2)) : ℝ) <
        Real.log (1 / (2 * δ)) / (4 * ε ^ 2) + 1 :=
      Nat.ceil_lt_add_one (div_nonneg hlog_pos.le (by positivity))
    have ht₀_le : (t₀ : ℝ) ≤ Real.log (1 / (2 * δ)) / (4 * ε ^ 2) + 2 := by
      dsimp [t₀]; push_cast; linarith
    have h2_le : (2 : ℝ) ≤ 1 / ε ^ 2 := by
      rw [le_div_iff₀ hεsq_pos]
      nlinarith [hε.1, hε.2]
    constructor
    · calc
        (1 - 2 * δ) / 4 * (1 / ε ^ 2) = (1 - 2 * δ) / (4 * ε ^ 2) := by ring
        _ ≤ (minQueriesForError δ ε : ℝ) := hlow
    · calc
        (minQueriesForError δ ε : ℝ) ≤ (t₀ : ℝ) := by exact_mod_cast hle_t₀
        _ ≤ Real.log (1 / (2 * δ)) / (4 * ε ^ 2) + 2 := ht₀_le
        _ ≤ Real.log (1 / (2 * δ)) / (4 * ε ^ 2) + 1 / ε ^ 2 := by linarith
        _ = (Real.log (1 / (2 * δ)) / 4 + 1) * (1 / ε ^ 2) := by ring
  have hmem_nhds : Set.Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨1 / 2, by norm_num, Set.Subset.rfl⟩
  refine ⟨?_, ?_⟩
  · rw [Asymptotics.isBigO_iff]
    refine ⟨Real.log (1 / (2 * δ)) / 4 + 1, Filter.mem_of_superset hmem_nhds fun ε hε ↦ ?_⟩
    change ‖(minQueriesForError δ ε : ℝ)‖ ≤ (Real.log (1 / (2 * δ)) / 4 + 1) * ‖1 / ε ^ 2‖
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (by positivity : 0 ≤ 1 / ε ^ 2)]
    exact (hbound ε hε).2
  · rw [Asymptotics.isBigO_iff]
    refine ⟨4 / (1 - 2 * δ), Filter.mem_of_superset hmem_nhds fun ε hε ↦ ?_⟩
    change ‖1 / ε ^ 2‖ ≤ 4 / (1 - 2 * δ) * ‖(minQueriesForError δ ε : ℝ)‖
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ 1 / ε ^ 2),
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hlow := (hbound ε hε).1
    have hmul : (4 / (1 - 2 * δ)) * ((1 - 2 * δ) / 4 * (1 / ε ^ 2)) = 1 / ε ^ 2 := by
      field_simp [h12δ_pos.ne']
    calc
      1 / ε ^ 2 = (4 / (1 - 2 * δ)) * ((1 - 2 * δ) / 4 * (1 / ε ^ 2)) := hmul.symm
      _ ≤ (4 / (1 - 2 * δ)) * (minQueriesForError δ ε : ℝ) :=
        mul_le_mul_of_nonneg_left hlow (by positivity)

end SmallGapScaling

end Papers.arxiv_2512_17503
