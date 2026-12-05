/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaithra P, Shushma Rani, R. Venkatesh,
   "Marked multi-colorings and marked chromatic polynomials of hypergraphs and subspace
   arrangements", arXiv:2507.20847 (v2), https://arxiv.org/abs/2507.20847. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2507_20847.DefsHypergraph
public import Papers.arxiv_2507_20847.DefsSeries

import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Trace

/-!
# Read's Cycle Multi-Coloring Formula and Counterexamples for `arXiv:2507.20847v2`

Formalization of Read's unmarked multi-coloring chromatic polynomial formula for the cycle graph
`C_n` (`n ≥ 3`) via the Johnson-scheme trace method, together with formal cycle-formula
counterexamples.

## Main declarations

- `readCycleVPoly`, `readCycleFactor`: difference-of-binomials polynomials
  `v_0(q) = 1`, `v_{k+1}(q) = C(q, k + 1) - C(q, k)`.
- `readCyclePoly`: Read's cycle chromatic polynomial `{}_{m}Π_{C_n}(q)` in `ℚ[X]`, and
  `eval_readCyclePoly_eq_readFormula` showing equality with the falling-factorial rational formula.
- `markedChromaticCount_cycleGraph_eq_eval_readCyclePoly`: proof that for all `n ≥ 3`,
  `m : Fin n → ℕ`, and `q : ℕ` with `∀ r, m r + m (r + 1) ≤ q`,
  `(markedChromaticCount ∅ (hypergraphOfGraph (SimpleGraph.cycleGraph n)) m q : ℚ)` equals
  `(readCyclePoly hn m).eval (q : ℚ)`.
- `readCycleLiteral`, `readCycleNoFact`, and counterexamples
  `markedChromaticCount_cycleGraph_three_ones`, `readCycleLiteral_cycleGraph_three_ones_ne`,
  `markedChromaticCount_cycleGraph_three_211`, `readCycleNoFact_cycleGraph_three_211_ne`.

## Source correspondence

- `main-myversionupdatedoct26.tex` (`arXiv:2507.20847v2`):
  Section 4, Figure `C_n` (lines 994–1013) and Example 2 (lines 1031–1042).

## Formalization notes

- **Cycle-formula counterexamples (`main-myversionupdatedoct26.tex`, lines 1033–1034)**: The
  printed cycle formula omits `1 / ∏ i, (m i)!`, writes ordinary powers `(m_i)^k` and
  `(q)^{m_i + k}` instead of falling factorials `(m_i)_k` and `(q)_{m_i + k}`, and sums `k` from
  `0` to `n` instead of `min_i m_i`. Both the literal expression (`readCycleLiteral`) and the
  falling-factorial expression missing `1 / ∏ i, (m i)!` (`readCycleNoFact`) are refuted on
  explicit `C_3` instances.
-/

public section

namespace Papers.arxiv_2507_20847

open scoped Finset Polynomial

/-! ### 1. Read's Cycle Polynomial and Rational Formula -/

section ReadPolynomial

/-- Difference-of-binomials polynomial `v_k(q) = C(q, k) - C(q, k - 1)` in `ℚ[X]`,
with `v_0(q) = 1`. -/
noncomputable def readCycleVPoly : ℕ → Polynomial ℚ
  | 0 => 1
  | k + 1 => binomPoly 0 (k + 1) - binomPoly 0 k

lemma readCycleVPoly_zero : readCycleVPoly 0 = 1 := by rfl

lemma readCycleVPoly_succ (k : ℕ) :
    readCycleVPoly (k + 1) = binomPoly 0 (k + 1) - binomPoly 0 k := by rfl

@[simp] theorem eval_readCycleVPoly_zero (q : ℚ) :
    (readCycleVPoly 0).eval q = 1 := by
  rw [readCycleVPoly_zero, Polynomial.eval_one]

@[simp] theorem eval_readCycleVPoly_succ (k : ℕ) (q : ℚ) :
    (readCycleVPoly (k + 1)).eval q = Ring.choose q (k + 1) - Ring.choose q k := by
  rw [readCycleVPoly_succ, Polynomial.eval_sub, eval_binomPoly, eval_binomPoly, sub_zero]

theorem eval_readCycleVPoly_natCast_succ (k q : ℕ) :
    (readCycleVPoly (k + 1)).eval (q : ℚ) = (q.choose (k + 1) : ℚ) - (q.choose k : ℚ) := by
  rw [readCycleVPoly_succ, Polynomial.eval_sub, eval_binomPoly_natCast, eval_binomPoly_natCast]

/-- Evaluated factor `v_k(q)` in `ℚ`. -/
noncomputable def readCycleFactor (q : ℚ) (k : ℕ) : ℚ :=
  (readCycleVPoly k).eval q

lemma readCycleFactor_def (q : ℚ) (k : ℕ) :
    readCycleFactor q k = (readCycleVPoly k).eval q := by rfl

@[simp] theorem readCycleFactor_zero (q : ℚ) : readCycleFactor q 0 = 1 := by
  rw [readCycleFactor_def, eval_readCycleVPoly_zero]

@[simp] theorem readCycleFactor_succ (q : ℚ) (k : ℕ) :
    readCycleFactor q (k + 1) = Ring.choose q (k + 1) - Ring.choose q k := by
  rw [readCycleFactor_def, eval_readCycleVPoly_succ]

theorem readCycleFactor_natCast_succ (q k : ℕ) :
    readCycleFactor (q : ℚ) (k + 1) = (q.choose (k + 1) : ℚ) - (q.choose k : ℚ) := by
  rw [readCycleFactor_def, eval_readCycleVPoly_natCast_succ]

private def cycNext {n : ℕ} (hn : 3 ≤ n) (r : Fin n) : Fin n :=
  ⟨(r.1 + 1) % n, Nat.mod_lt _ (by omega)⟩

private def cycNextEquiv {n : ℕ} (hn : 3 ≤ n) : Fin n ≃ Fin n where
  toFun := cycNext hn
  invFun r := ⟨(r.1 + n - 1) % n, Nat.mod_lt _ (by omega)⟩
  left_inv r := by
    ext; dsimp [cycNext]
    rw [show (r.1 + 1) % n + n - 1 = (r.1 + 1) % n + (n - 1) by omega, Nat.mod_add_mod,
      show r.1 + 1 + (n - 1) = r.1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
  right_inv r := by
    ext; dsimp [cycNext]
    rw [Nat.mod_add_mod, show r.1 + n - 1 + 1 = r.1 + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt r.isLt]

/-- Read's cycle multi-coloring polynomial `{}_{m}Π_{C_n}(q)` in `ℚ[X]` for `3 ≤ n`. -/
noncomputable def readCyclePoly {n : ℕ} (hn : 3 ≤ n) (m : Fin n → ℕ) : Polynomial ℚ :=
  let minM : ℕ := Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ m
  ∑ k ∈ Finset.range (minM + 1),
    ((-1 : ℚ) ^ (k * n)) • readCycleVPoly k *
      ∏ r : Fin n, (((m r - k).factorial : ℚ)⁻¹ •
        (descPochhammer ℚ (m ⟨(r.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ - k)).comp
          (Polynomial.X - Polynomial.C ((m r + k : ℕ) : ℚ)))

lemma readCyclePoly_def {n : ℕ} (hn : 3 ≤ n) (m : Fin n → ℕ) :
    readCyclePoly hn m =
      ∑ k ∈ Finset.range (Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ m + 1),
        ((-1 : ℚ) ^ (k * n)) • readCycleVPoly k *
          ∏ r : Fin n, (((m r - k).factorial : ℚ)⁻¹ •
            (descPochhammer ℚ (m ⟨(r.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ - k)).comp
              (Polynomial.X - Polynomial.C ((m r + k : ℕ) : ℚ))) := by
  rfl

@[simp] theorem eval_readCyclePoly {n : ℕ} (hn : 3 ≤ n) (m : Fin n → ℕ) (q : ℚ) :
    (readCyclePoly hn m).eval q =
      ∑ k ∈ Finset.range (Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ m + 1),
        (-1 : ℚ) ^ (k * n) * (readCycleVPoly k).eval q *
          ∏ r : Fin n, ((m r - k).factorial : ℚ)⁻¹ *
            (descPochhammer ℚ (m ⟨(r.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ - k)).eval
              (q - ((m r + k : ℕ) : ℚ)) := by
  rw [readCyclePoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_smul, smul_eq_mul]
  congr 1
  rw [← Polynomial.coe_evalRingHom, map_prod]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_smul, smul_eq_mul,
    Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

private lemma descPochhammer_div_factorial_eq_inv_factorial {m k : ℕ} (hk : k ≤ m) :
    (descPochhammer ℚ k).eval (m : ℚ) / (m.factorial : ℚ) = ((m - k).factorial : ℚ)⁻¹ := by
  rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
  have hfac : (m.choose k * k.factorial * (m - k).factorial : ℚ) = (m.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hc0 : (m.choose k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hk))
  have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hmk0 : ((m - k).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
  rw [← hfac]
  push_cast
  field_simp [hc0, hk0, hmk0]

theorem eval_readCyclePoly_eq_readFormula {n : ℕ} (hn : 3 ≤ n) (m : Fin n → ℕ) (q : ℚ)
    (hq : ∀ r : Fin n,
      ∀ k ≤ Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ m,
      (descPochhammer ℚ (m r + k)).eval q ≠ 0) :
    (readCyclePoly hn m).eval q =
      (∏ r : Fin n,
          (descPochhammer ℚ (m r + m ⟨(r.1 + 1) % n, Nat.mod_lt _ (by omega)⟩)).eval q) *
        ∑ k ∈ Finset.range (Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ m + 1),
          (-1 : ℚ) ^ (k * n) * (readCycleVPoly k).eval q *
            ∏ i : Fin n, ((descPochhammer ℚ k).eval (m i : ℚ)) /
              (((m i).factorial : ℚ) * (descPochhammer ℚ (m i + k)).eval q) := by
  rw [eval_readCyclePoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_min : k ≤ Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ m :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hk_le : ∀ r : Fin n, k ≤ m r := fun r ↦
    hk_min.trans (Finset.inf'_le m (Finset.mem_univ r))
  rw [mul_left_comm (∏ r : Fin n, _)]
  congr 1
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  have hr_next := hk_le ⟨(r.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
  have hsum_eq : m r + m ⟨(r.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ =
      (m r + k) + (m ⟨(r.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ - k) := by omega
  have hmul : (descPochhammer ℚ (m r + m ⟨(r.1 + 1) % n, Nat.mod_lt _ (by omega)⟩)).eval q =
      (descPochhammer ℚ (m r + k)).eval q *
        (descPochhammer ℚ (m ⟨(r.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ - k)).eval
          (q - ((m r + k : ℕ) : ℚ)) := by
    rw [hsum_eq, ← descPochhammer_mul, Polynomial.eval_mul, Polynomial.eval_comp,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast]
  have hnz := hq r k hk_min
  rw [hmul, ← descPochhammer_div_factorial_eq_inv_factorial (hk_le r)]
  field_simp [hnz]

theorem eval_readCyclePoly_natCast_eq_readFormula {n : ℕ} (hn : 3 ≤ n) (m : Fin n → ℕ) (q : ℕ)
    (hq : ∀ r : Fin n,
      m r + Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ m ≤ q) :
    (readCyclePoly hn m).eval (q : ℚ) =
      (∏ r : Fin n,
          (descPochhammer ℚ (m r + m ⟨(r.1 + 1) % n, Nat.mod_lt _ (by omega)⟩)).eval (q : ℚ)) *
        ∑ k ∈ Finset.range (Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ m + 1),
          (-1 : ℚ) ^ (k * n) * (readCycleVPoly k).eval (q : ℚ) *
            ∏ i : Fin n, ((descPochhammer ℚ k).eval (m i : ℚ)) /
              (((m i).factorial : ℚ) * (descPochhammer ℚ (m i + k)).eval (q : ℚ)) := by
  refine eval_readCyclePoly_eq_readFormula hn m (q : ℚ) fun r k hk ↦ ?_
  rw [descPochhammer_eval_eq_descFactorial, Nat.cast_ne_zero]
  exact Nat.ne_of_gt (Nat.descFactorial_pos.mpr (by have := hq r; omega))

end ReadPolynomial

/-! ### 2. Johnson-Scheme Trace Proof for Cycle Graphs -/

section JohnsonScheme

private abbrev KSet (q a : ℕ) := {A : Finset (Fin q) // A.card = a}

private abbrev JSpace (q a : ℕ) := KSet q a → ℚ

private lemma card_kset (q a : ℕ) : Fintype.card (KSet q a) = q.choose a := by
  have he : KSet q a ≃ ((Finset.univ : Finset (Fin q)).powersetCard a) :=
    { toFun := fun A ↦ ⟨A.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, A.2⟩⟩
      invFun := fun A ↦ ⟨A.1, (Finset.mem_powersetCard.mp A.2).2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  rw [Fintype.card_congr he, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

private lemma finrank_jSpace (q a : ℕ) : Module.finrank ℚ (JSpace q a) = q.choose a := by
  rw [Module.finrank_fintype_fun_eq_card, card_kset]

private def jDot (q a : ℕ) (f g : JSpace q a) : ℚ :=
  ∑ A : KSet q a, f A * g A

private lemma jDot_comm (q a : ℕ) (f g : JSpace q a) : jDot q a f g = jDot q a g f := by
  simp only [jDot, mul_comm]

private lemma jDot_add_right (q a : ℕ) (f g₁ g₂ : JSpace q a) :
    jDot q a f (g₁ + g₂) = jDot q a f g₁ + jDot q a f g₂ := by
  simp only [jDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma jDot_zero_right (q a : ℕ) (f : JSpace q a) : jDot q a f 0 = 0 := by
  simp [jDot]

private lemma jDot_self_nonneg (q a : ℕ) (f : JSpace q a) : 0 ≤ jDot q a f f :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma jDot_self_eq_zero_iff (q a : ℕ) (f : JSpace q a) :
    jDot q a f f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp [jDot]⟩
  rw [jDot, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ mul_self_nonneg _] at h
  ext A
  exact mul_self_eq_zero.mp (h A (Finset.mem_univ A))

private lemma jDot_sum_self_of_orthog {q a n : ℕ} (u : Fin n → JSpace q a)
    (h : ∀ i j : Fin n, i ≠ j → jDot q a (u i) (u j) = 0) :
    jDot q a (∑ i : Fin n, u i) (∑ i : Fin n, u i) = ∑ i : Fin n, jDot q a (u i) (u i) := by
  simp only [jDot, Finset.sum_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_single i (fun j _ hj ↦ ?_) (fun hi ↦ (hi (Finset.mem_univ _)).elim)
  simpa [jDot, mul_comm] using h i j hj.symm

private def jUp (q k a : ℕ) : JSpace q k →ₗ[ℚ] JSpace q a where
  toFun f A := ∑ K : KSet q k, if K.1 ⊆ A.1 then f K else 0
  map_add' f g := by
    ext A; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun K _ ↦ by split_ifs <;> simp
  map_smul' c f := by
    ext A; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun K _ ↦ by split_ifs <;> simp

private def jDown (q a k : ℕ) : JSpace q a →ₗ[ℚ] JSpace q k where
  toFun g K := ∑ A : KSet q a, if K.1 ⊆ A.1 then g A else 0
  map_add' f g := by
    ext K; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun A _ ↦ by split_ifs <;> simp
  map_smul' c f := by
    ext K; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun A _ ↦ by split_ifs <;> simp

private def jDisj (q a b : ℕ) : JSpace q b →ₗ[ℚ] JSpace q a where
  toFun g A := ∑ B : KSet q b, if Disjoint A.1 B.1 then g B else 0
  map_add' f g := by
    ext A; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun B _ ↦ by split_ifs <;> simp
  map_smul' c f := by
    ext A; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun B _ ↦ by split_ifs <;> simp

private lemma jDot_jUp_eq_jDown (q k a : ℕ) (f : JSpace q k) (g : JSpace q a) :
    jDot q a (jUp q k a f) g = jDot q k f (jDown q a k g) := by
  simp only [jDot, jUp, jDown, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun K _ ↦ Finset.sum_congr rfl fun A _ ↦ ?_
  split_ifs <;> ring

private lemma jUp_self (q k : ℕ) : jUp q k k = LinearMap.id := by
  refine LinearMap.ext fun f ↦ funext fun A ↦ ?_
  change (∑ K : KSet q k, if K.1 ⊆ A.1 then f K else 0) = f A
  rw [Finset.sum_eq_single A (fun K _ hKA ↦ ?_) (fun hA ↦ (hA (Finset.mem_univ _)).elim)]
  · simp
  · have hnot : ¬ K.1 ⊆ A.1 := fun hsub ↦
      hKA (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [K.2, A.2])))
    simp [hnot]

private lemma jDown_self (q k : ℕ) : jDown q k k = LinearMap.id := by
  refine LinearMap.ext fun g ↦ funext fun K ↦ ?_
  change (∑ A : KSet q k, if K.1 ⊆ A.1 then g A else 0) = g K
  rw [Finset.sum_eq_single K (fun A _ hAK ↦ ?_) (fun hK ↦ (hK (Finset.mem_univ _)).elim)]
  · simp
  · have hnot : ¬ K.1 ⊆ A.1 := fun hsub ↦
      hAK (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [K.2, A.2])).symm)
    simp [hnot]

private def jHarm (q : ℕ) : (k : ℕ) → Submodule ℚ (JSpace q k)
  | 0 => ⊤
  | k + 1 => LinearMap.ker (jDown q (k + 1) k)

private lemma sum_ite_kset_interval {q b : ℕ} {L U : Finset (Fin q)}
    (hLU : L ⊆ U) (hb : L.card ≤ b) :
    (∑ B : KSet q b, if L ⊆ B.1 ∧ B.1 ⊆ U then (1 : ℚ) else 0) =
      ((U.card - L.card).choose (b - L.card) : ℚ) := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Finset.card_sdiff_of_subset hLU, ← Finset.card_powersetCard (b - L.card) (U \ L)]
  congr 1
  refine Finset.card_bij (fun B _ ↦ B.1 \ L) (fun B hB ↦ ?_) (fun B₁ h₁ B₂ h₂ heq ↦ ?_)
    (fun C hC ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
    exact Finset.mem_powersetCard.mpr
      ⟨Finset.sdiff_subset_sdiff hB.2 (Finset.Subset.refl _),
        by rw [Finset.card_sdiff_of_subset hB.1, B.2]⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    ext x
    by_cases hx : x ∈ L
    · simp [h₁.1 hx, h₂.1 hx]
    · simpa [hx] using Finset.ext_iff.mp heq x
  · rcases Finset.mem_powersetCard.mp hC with ⟨hCU, hcard⟩
    have hdisj : Disjoint L C := disjoint_sdiff_self_right.mono_right hCU
    refine ⟨⟨L ∪ C, by rw [Finset.card_union_of_disjoint hdisj, hcard]; omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Finset.subset_union_left, Finset.union_subset hLU (hCU.trans Finset.sdiff_subset)⟩
    · exact Finset.union_sdiff_cancel_left hdisj

private lemma sum_ite_kset_superset {q : ℕ} (S : Finset (Fin q)) {a : ℕ} (ha : a ≤ q) :
    (∑ A : KSet q a, if S ⊆ A.1 then (1 : ℚ) else 0) = ((q - S.card).choose (q - a) : ℚ) := by
  have hSq : S.card ≤ q := by simpa using Finset.card_le_univ S
  rcases lt_or_ge a S.card with hlt | hle
  · have h0 : ∀ A : KSet q a, ¬ S ⊆ A.1 := fun A hSA ↦ by
      have := Finset.card_le_card hSA; rw [A.2] at this; omega
    simp [h0, Nat.choose_eq_zero_of_lt (by omega : q - S.card < q - a)]
  · have h := sum_ite_kset_interval (q := q) (b := a) (Finset.subset_univ S) hle
    have h' : (∑ A : KSet q a, if S ⊆ A.1 then (1 : ℚ) else 0) =
        ∑ A : KSet q a, if S ⊆ A.1 ∧ A.1 ⊆ Finset.univ then (1 : ℚ) else 0 := by
      simp [Finset.subset_univ]
    rw [h', h, Finset.card_univ, Fintype.card_fin,
      show a - S.card = (q - S.card) - (q - a) by omega, Nat.choose_symm (by omega)]

private lemma ite_sum_zero {ι : Type*} [Fintype ι] (P : Prop) [Decidable P] (g : ι → ℚ) :
    (if P then ∑ i : ι, g i else 0) = ∑ i : ι, if P then g i else 0 := by
  split_ifs <;> simp

private lemma jDown_comp_jDown_succ (q k i : ℕ) (hik : i ≤ k) :
    jDown q k i ∘ₗ jDown q (k + 1) k = ((k + 1 - i : ℕ) : ℚ) • jDown q (k + 1) i := by
  refine LinearMap.ext fun g ↦ funext fun I ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, jDown,
    LinearMap.coe_mk, AddHom.coe_mk, ite_sum_zero]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  by_cases hIA : I.1 ⊆ A.1
  · simp only [hIA, ite_true]
    have hcnt := sum_ite_kset_interval (q := q) (b := k) hIA (by rw [I.2]; exact hik)
    rw [I.2, A.2, show k - i = (k + 1 - i) - 1 by omega, Nat.choose_symm (by omega),
      Nat.choose_one_right] at hcnt
    calc
      ∑ L : KSet q k, (if I.1 ⊆ L.1 then if L.1 ⊆ A.1 then g A else 0 else 0)
          = g A * ∑ L : KSet q k, if I.1 ⊆ L.1 ∧ L.1 ⊆ A.1 then (1 : ℚ) else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun L _ ↦ ?_
            by_cases hIL : I.1 ⊆ L.1 <;> by_cases hLA : L.1 ⊆ A.1 <;> simp [hIL, hLA]
      _ = ((k + 1 - i : ℕ) : ℚ) * g A := by rw [hcnt, mul_comm]
  · simp only [hIA, ite_false, mul_zero]
    refine Finset.sum_eq_zero fun L _ ↦ ?_
    split_ifs with hIL hLA
    · exact (hIA (hIL.trans hLA)).elim
    · rfl
    · rfl

private lemma mem_jHarm_iff (q k : ℕ) (f : JSpace q k) :
    f ∈ jHarm q k ↔ ∀ j < k, jDown q k j f = 0 := by
  cases k with
  | zero => simp [jHarm]
  | succ k =>
    refine ⟨fun hf j hj ↦ ?_, fun h ↦ h k (Nat.lt_succ_self k)⟩
    have hcomp := congrArg (fun φ : JSpace q (k + 1) →ₗ[ℚ] JSpace q j ↦ φ f)
      (jDown_comp_jDown_succ q k j (Nat.lt_succ_iff.mp hj))
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hcomp
    have hker : jDown q (k + 1) k f = 0 := hf
    rw [hker, map_zero] at hcomp
    exact (smul_eq_zero.mp hcomp.symm).resolve_left (Nat.cast_ne_zero.mpr (by omega))

private lemma jDown_comp_jUp_apply {q k a j : ℕ} (_hjk : j ≤ k) (hjkq : j + k ≤ q)
    (haq : a ≤ q) (f : JSpace q k) (J : KSet q j) :
    (jDown q a j (jUp q k a f)) J =
      ∑ i ∈ Finset.range (min j (q - a) + 1),
        ((q - j - k).choose (q - a - i) : ℚ) * (jUp q i j (jDown q k i f)) J := by
  simp only [jDown, jUp, LinearMap.coe_mk, AddHom.coe_mk]
  calc
    ∑ A : KSet q a, (if J.1 ⊆ A.1 then ∑ K : KSet q k, if K.1 ⊆ A.1 then f K else 0 else 0)
        = ∑ K : KSet q k, f K * ∑ A : KSet q a, if J.1 ∪ K.1 ⊆ A.1 then (1 : ℚ) else 0 := by
          simp_rw [ite_sum_zero]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun K _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun A _ ↦ by
            by_cases hJA : J.1 ⊆ A.1 <;> by_cases hKA : K.1 ⊆ A.1 <;>
              simp [Finset.union_subset_iff, hJA, hKA]
    _ = ∑ K : KSet q k, f K *
          ∑ i ∈ Finset.range (min j (q - a) + 1),
            ((q - j - k).choose (q - a - i) : ℚ) * ((J.1 ∩ K.1).card.choose i : ℚ) := by
          refine Finset.sum_congr rfl fun K _ ↦ ?_
          congr 1
          rw [sum_ite_kset_superset (J.1 ∪ K.1) haq]
          have hcard_u : (J.1 ∪ K.1).card + (J.1 ∩ K.1).card = j + k := by
            rw [Finset.card_union_add_card_inter, J.2, K.2]
          have hle_q : (J.1 ∪ K.1).card ≤ q := by simpa using Finset.card_le_univ (J.1 ∪ K.1)
          rw [show q - (J.1 ∪ K.1).card = (J.1 ∩ K.1).card + (q - j - k) by omega,
            Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun x y ↦ (J.1 ∩ K.1).card.choose x * (q - j - k).choose y)]
          push_cast; symm
          refine Finset.sum_subset_zero_on_sdiff (fun i hi ↦ ?_) (fun i hi ↦ ?_)
            (fun _ _ ↦ mul_comm _ _)
          · simp only [Finset.mem_range] at hi ⊢; omega
          · simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at hi
            have hinter : (J.1 ∩ K.1).card ≤ j :=
              (Finset.card_le_card Finset.inter_subset_left).trans_eq J.2
            simp [Nat.choose_eq_zero_of_lt (by omega : (J.1 ∩ K.1).card < i)]
    _ = ∑ i ∈ Finset.range (min j (q - a) + 1),
          ((q - j - k).choose (q - a - i) : ℚ) * (jUp q i j (jDown q k i f)) J := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hrhs : (jUp q i j (jDown q k i f)) J =
              ∑ K : KSet q k, f K * ((J.1 ∩ K.1).card.choose i : ℚ) := by
            simp only [jUp, jDown, LinearMap.coe_mk, AddHom.coe_mk, ite_sum_zero]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun K _ ↦ ?_
            have hcnt := sum_ite_kset_interval (q := q) (b := i)
              (Finset.empty_subset (J.1 ∩ K.1)) (Nat.zero_le i)
            simp only [Finset.card_empty, tsub_zero, Finset.empty_subset, true_and] at hcnt
            rw [← hcnt, Finset.mul_sum]
            refine Finset.sum_congr rfl fun I _ ↦ ?_
            simp only [Finset.subset_inter_iff]
            by_cases hIJ : I.1 ⊆ J.1 <;> by_cases hIK : I.1 ⊆ K.1 <;> simp [hIJ, hIK]
          rw [hrhs, Finset.mul_sum]
          refine Finset.sum_congr rfl fun K _ ↦ by ring

private lemma jDown_jUp_eq_zero_of_lt {q k a j : ℕ} (hjk : j < k) (hkq : 2 * k ≤ q)
    (haq : a ≤ q) {f : JSpace q k} (hf : f ∈ jHarm q k) :
    jDown q a j (jUp q k a f) = 0 := by
  ext J
  rw [jDown_comp_jUp_apply (le_of_lt hjk) (by omega) haq, Pi.zero_apply]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hij : i ≤ j := by have := Finset.mem_range.mp hi; omega
  rw [(mem_jHarm_iff q k f).mp hf i (lt_of_le_of_lt hij hjk), map_zero, Pi.zero_apply, mul_zero]

private lemma jDown_jUp_eq_smul {q k a : ℕ} (hka : k ≤ a) (hkq : 2 * k ≤ q)
    (haq : a ≤ q) {f : JSpace q k} (hf : f ∈ jHarm q k) :
    jDown q a k (jUp q k a f) = ((q - 2 * k).choose (a - k) : ℚ) • f := by
  ext K
  rw [jDown_comp_jUp_apply le_rfl (by omega) haq, Pi.smul_apply, smul_eq_mul]
  by_cases hka' : k ≤ q - a
  · rw [min_eq_left hka', Finset.sum_range_succ, Finset.sum_eq_zero (fun i hi ↦ ?_), zero_add]
    · simp only [jDown_self, jUp_self, LinearMap.id_apply]
      rw [show a - k = (q - 2 * k) - (q - a - k) by omega, Nat.choose_symm (by omega),
        show q - 2 * k = q - k - k by omega]
    · rw [(mem_jHarm_iff q k f).mp hf i (Finset.mem_range.mp hi), map_zero, Pi.zero_apply,
        mul_zero]
  · have hlt : q - a < k := lt_of_not_ge hka'
    rw [min_eq_right (le_of_lt hlt), Finset.sum_eq_zero (fun i hi ↦ ?_),
      Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
    have hik : i < k := by have := Finset.mem_range.mp hi; omega
    rw [(mem_jHarm_iff q k f).mp hf i hik, map_zero, Pi.zero_apply, mul_zero]

private lemma jUp_comp_jUp {q k b a : ℕ} (hkb : k ≤ b) (_hba : b ≤ a) :
    jUp q b a ∘ₗ jUp q k b = ((a - k).choose (b - k) : ℚ) • jUp q k a := by
  refine LinearMap.ext fun f ↦ funext fun A ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, jUp,
    LinearMap.coe_mk, AddHom.coe_mk, ite_sum_zero]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  by_cases hKA : K.1 ⊆ A.1
  · simp only [hKA, ite_true]
    have hcnt := sum_ite_kset_interval (q := q) (b := b) hKA (by rw [K.2]; exact hkb)
    rw [K.2, A.2] at hcnt
    calc
      ∑ B : KSet q b, (if B.1 ⊆ A.1 then if K.1 ⊆ B.1 then f K else 0 else 0)
          = f K * ∑ B : KSet q b, if K.1 ⊆ B.1 ∧ B.1 ⊆ A.1 then (1 : ℚ) else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun B _ ↦ ?_
            by_cases h1 : B.1 ⊆ A.1 <;> by_cases h2 : K.1 ⊆ B.1 <;> simp [h1, h2]
      _ = ((a - k).choose (b - k) : ℚ) * f K := by rw [hcnt, mul_comm]
  · simp only [hKA, ite_false, mul_zero]
    refine Finset.sum_eq_zero fun B _ ↦ ?_
    split_ifs with hBA hKB
    · exact (hKA (hKB.trans hBA)).elim
    · rfl
    · rfl

private def jEig (q a k : ℕ) : Submodule ℚ (JSpace q a) :=
  Submodule.map (jUp q k a) (jHarm q k)

private lemma jEig_orthog {q a k₁ k₂ : ℕ} (hk₁ : k₁ ≤ a) (hk₂ : k₂ ≤ a) (h2a : 2 * a ≤ q)
    (hne : k₁ ≠ k₂) {x y : JSpace q a} (hx : x ∈ jEig q a k₁) (hy : y ∈ jEig q a k₂) :
    jDot q a x y = 0 := by
  rcases hx with ⟨f₁, hf₁, rfl⟩; rcases hy with ⟨f₂, hf₂, rfl⟩
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · rw [jDot_jUp_eq_jDown, jDown_jUp_eq_zero_of_lt hlt (by omega) (by omega) hf₂, jDot_zero_right]
  · rw [jDot_comm, jDot_jUp_eq_jDown, jDown_jUp_eq_zero_of_lt hlt (by omega) (by omega) hf₁,
      jDot_zero_right]

private lemma jUp_injOn_jHarm {q k a : ℕ} (hka : k ≤ a) (hkq : k + a ≤ q)
    {f : JSpace q k} (hf : f ∈ jHarm q k) (h0 : jUp q k a f = 0) : f = 0 := by
  have h := congrArg (jDown q a k) h0
  rw [map_zero, jDown_jUp_eq_smul hka (by omega) (by omega) hf] at h
  have hpos : ((q - 2 * k).choose (a - k) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
  exact (smul_eq_zero.mp h).resolve_left hpos

private lemma finrank_jEig_eq_finrank_jHarm {q k a : ℕ} (hka : k ≤ a) (hkq : k + a ≤ q) :
    Module.finrank ℚ (jEig q a k) = Module.finrank ℚ (jHarm q k) := by
  have hinj : Function.Injective ((jUp q k a).domRestrict (jHarm q k)) := by
    intro f g hfg
    exact Subtype.ext (sub_eq_zero.mp (jUp_injOn_jHarm hka hkq (Submodule.sub_mem _ f.2 g.2)
      (by rw [map_sub, sub_eq_zero]; exact hfg)))
  have hrange : LinearMap.range ((jUp q k a).domRestrict (jHarm q k)) = jEig q a k := by
    ext x; simp [jEig]
  rw [← hrange]
  exact LinearMap.finrank_range_of_inj hinj

private lemma jEig_disjoint_iSup {q a : ℕ} {s : Finset ℕ} {k : ℕ} (hka : k ≤ a)
    (hs : ∀ j ∈ s, j ≤ a) (h2a : 2 * a ≤ q) (hk : k ∉ s) :
    Disjoint (jEig q a k) (⨆ j ∈ s, jEig q a j) := by
  rw [Submodule.disjoint_def]
  intro x hxk hxs
  suffices ∀ y ∈ ⨆ j ∈ s, jEig q a j, jDot q a x y = 0 from
    (jDot_self_eq_zero_iff q a x).mp (this x hxs)
  intro y hy
  induction hy using Submodule.iSup_induction' with
  | mem j z hz =>
    by_cases hj : j ∈ s
    · simp only [hj, iSup_pos] at hz
      exact jEig_orthog hka (hs j hj) h2a (fun h ↦ hk (h ▸ hj)) hxk hz
    · have hbot : (⨆ (_ : j ∈ s), jEig q a j) = ⊥ := by simp [hj]
      rw [hbot, Submodule.mem_bot] at hz
      subst hz
      exact jDot_zero_right q a x
  | zero => exact jDot_zero_right q a x
  | add z₁ z₂ _ _ ih₁ ih₂ => rw [jDot_add_right, ih₁, ih₂, add_zero]

private lemma finrank_iSup_jEig {q a : ℕ} (h2a : 2 * a ≤ q) (s : Finset ℕ)
    (hs : ∀ j ∈ s, j ≤ a) :
    Module.finrank ℚ ↥(⨆ j ∈ s, jEig q a j) = ∑ j ∈ s, Module.finrank ℚ (jEig q a j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hks ih =>
    have hks_le : k ≤ a := hs k (Finset.mem_insert_self k s)
    have hs_le : ∀ j ∈ s, j ≤ a := fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)
    rw [Finset.iSup_insert, Finset.sum_insert hks]
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (jEig q a k) (⨆ j ∈ s, jEig q a j)
    rw [(jEig_disjoint_iSup hks_le hs_le h2a hks).eq_bot, finrank_bot, add_zero] at hsup
    rw [hsup, ih hs_le]

private lemma decomposition_of_mem_iSup_jEig {q a b : ℕ} (v : JSpace q a)
    (hv : v ∈ ⨆ k ∈ Finset.range (b + 1), jEig q a k) :
    ∃ x : Fin (b + 1) → JSpace q a, (∀ k : Fin (b + 1), x k ∈ jEig q a k.1) ∧
      v = ∑ k : Fin (b + 1), x k := by
  induction hv using Submodule.iSup_induction' with
  | mem k z hz =>
    by_cases hk : k ∈ Finset.range (b + 1)
    · simp only [hk, iSup_pos] at hz
      let k0 : Fin (b + 1) := ⟨k, Finset.mem_range.mp hk⟩
      refine ⟨fun i ↦ if i = k0 then z else 0, fun i ↦ ?_, ?_⟩
      · dsimp only; split_ifs with hi
        · subst hi; exact hz
        · exact Submodule.zero_mem _
      · rw [Finset.sum_eq_single k0 (fun i _ hi ↦ by simp [hi])
          (fun h ↦ (h (Finset.mem_univ _)).elim)]
        simp
    · have hbot : (⨆ (_ : k ∈ Finset.range (b + 1)), jEig q a k) = ⊥ := by simp [hk]
      rw [hbot, Submodule.mem_bot] at hz
      subst hz
      exact ⟨fun _ ↦ 0, fun _ ↦ Submodule.zero_mem _, by simp⟩
  | zero => exact ⟨fun _ ↦ 0, fun _ ↦ Submodule.zero_mem _, by simp⟩
  | add z₁ z₂ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨x₁, hx₁, rfl⟩; rcases ih₂ with ⟨x₂, hx₂, rfl⟩
    exact ⟨fun i ↦ x₁ i + x₂ i, fun i ↦ Submodule.add_mem _ (hx₁ i) (hx₂ i),
      Finset.sum_add_distrib.symm⟩

private lemma johnson_spectral_induction {q : ℕ} :
    ∀ b : ℕ, 2 * b ≤ q →
      (⨆ k ∈ Finset.range (b + 1), jEig q b k) = ⊤ ∧
      (0 < b → q.choose (b - 1) ≤ q.choose b ∧
        Module.finrank ℚ (jHarm q b) = q.choose b - q.choose (b - 1)) ∧
      (∑ k ∈ Finset.range (b + 1), Module.finrank ℚ (jHarm q k) = q.choose b) := by
  intro b
  induction b with
  | zero =>
    intro _
    refine ⟨?_, fun h ↦ (Nat.not_lt_zero 0 h).elim, ?_⟩
    · simp [jEig, jHarm, jUp_self]
    · simp only [zero_add, Finset.range_one, Finset.sum_singleton]
      rw [jHarm, finrank_top, finrank_jSpace]
  | succ b ih =>
    intro h2b1
    obtain ⟨ihTop, _, ihSum⟩ := ih (by omega)
    have hinjUp : Function.Injective (jUp q b (b + 1)) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      obtain ⟨x, hx, rfl⟩ := decomposition_of_mem_iSup_jEig v (ihTop.symm ▸ Submodule.mem_top)
      choose f hf using fun k : Fin (b + 1) ↦ Submodule.mem_map.mp (hx k)
      have hUp : jUp q b (b + 1) (∑ k : Fin (b + 1), x k) =
          ∑ k : Fin (b + 1), ((b + 1 - k.1 : ℕ) : ℚ) • jUp q k.1 (b + 1) (f k) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← (hf k).2]
        have hcomp := congrArg (fun φ : JSpace q k.1 →ₗ[ℚ] JSpace q (b + 1) ↦ φ (f k))
          (jUp_comp_jUp (q := q) (Nat.lt_succ_iff.mp k.isLt) (Nat.le_succ b))
        have hklt := k.isLt
        simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hcomp
        rw [hcomp, show b - k.1 = (b + 1 - k.1) - 1 by omega, Nat.choose_symm (by omega),
          Nat.choose_one_right]
      rw [hUp] at hv
      have hdot0 : jDot q (b + 1)
          (∑ k : Fin (b + 1), ((b + 1 - k.1 : ℕ) : ℚ) • jUp q k.1 (b + 1) (f k))
          (∑ k : Fin (b + 1), ((b + 1 - k.1 : ℕ) : ℚ) • jUp q k.1 (b + 1) (f k)) = 0 := by
        rw [hv, jDot_zero_right]
      rw [jDot_sum_self_of_orthog _ fun i j hij ↦ ?_] at hdot0
      · rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ jDot_self_nonneg _ _ _] at hdot0
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hk0 := (jDot_self_eq_zero_iff q (b + 1) _).mp (hdot0 k (Finset.mem_univ k))
        have hUk : jUp q k.1 (b + 1) (f k) = 0 :=
          (smul_eq_zero.mp hk0).resolve_left (Nat.cast_ne_zero.mpr (by have := k.isLt; omega))
        have hfk := jUp_injOn_jHarm (le_trans (Nat.lt_succ_iff.mp k.isLt) (Nat.le_succ b))
          (by have := k.isLt; omega) (hf k).1 hUk
        rw [← (hf k).2, hfk, map_zero]
      · exact jEig_orthog (by have := i.isLt; omega) (by have := j.isLt; omega) h2b1
          (fun h ↦ hij (Fin.ext h))
          (Submodule.smul_mem _ _ (Submodule.mem_map_of_mem (hf i).1))
          (Submodule.smul_mem _ _ (Submodule.mem_map_of_mem (hf j).1))
    have hinjComp : Function.Injective (jDown q (b + 1) b ∘ₗ jUp q b (b + 1)) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hdot : jDot q (b + 1) (jUp q b (b + 1) v) (jUp q b (b + 1) v) = 0 := by
        rw [jDot_jUp_eq_jDown]
        change jDot q b v ((jDown q (b + 1) b ∘ₗ jUp q b (b + 1)) v) = 0
        rw [hv, jDot_zero_right]
      exact hinjUp ((jDot_self_eq_zero_iff q (b + 1) _).mp hdot |>.trans (map_zero _).symm)
    have hsurjDown : Function.Surjective (jDown q (b + 1) b) :=
      Function.Surjective.of_comp (g := jUp q b (b + 1))
        (LinearEquiv.ofInjectiveOfFinrankEq _ hinjComp rfl).surjective
    have hrk := LinearMap.finrank_range_add_finrank_ker (jDown q (b + 1) b)
    rw [LinearMap.range_eq_top.mpr hsurjDown, finrank_top, finrank_jSpace, finrank_jSpace] at hrk
    change q.choose b + Module.finrank ℚ (jHarm q (b + 1)) = q.choose (b + 1) at hrk
    have hle : q.choose b ≤ q.choose (b + 1) := by omega
    have hharm : Module.finrank ℚ (jHarm q (b + 1)) = q.choose (b + 1) - q.choose b := by omega
    have hsum : ∑ k ∈ Finset.range (b + 2), Module.finrank ℚ (jHarm q k) = q.choose (b + 1) := by
      rw [Finset.sum_range_succ, ihSum, hharm]; omega
    refine ⟨?_, fun _ ↦ ⟨hle, hharm⟩, hsum⟩
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_iSup_jEig h2b1 _ (fun j hj ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)),
      finrank_jSpace, ← hsum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkb : k ≤ b + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact finrank_jEig_eq_finrank_jHarm hkb (by omega)

private lemma finrank_jHarm_eq_eval {q k : ℕ} (h2k : 2 * k ≤ q) :
    (Module.finrank ℚ (jHarm q k) : ℚ) = (readCycleVPoly k).eval (q : ℚ) := by
  have hspec := johnson_spectral_induction (q := q) k h2k
  cases k with
  | zero =>
    rw [eval_readCycleVPoly_zero, jHarm, finrank_top, finrank_jSpace, Nat.choose_zero_right,
      Nat.cast_one]
  | succ k =>
    obtain ⟨hle, hharm⟩ := hspec.2.1 (Nat.succ_pos k)
    rw [Nat.add_sub_cancel] at hle hharm
    rw [hharm, Nat.cast_sub hle, eval_readCycleVPoly_natCast_succ]

private lemma sum_powerset_neg_one_pow_card {α : Type*} [DecidableEq α] (S : Finset α) :
    ∑ J ∈ S.powerset, (-1 : ℚ) ^ J.card = if S = ∅ then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union, ih]
    · have himg : ∑ J ∈ S.powerset.image (insert a), (-1 : ℚ) ^ J.card =
          - ∑ J ∈ S.powerset, (-1 : ℚ) ^ J.card := by
        rw [Finset.sum_image, ← Finset.sum_neg_distrib]
        · refine Finset.sum_congr rfl fun J hJ ↦ ?_
          rw [Finset.card_insert_of_notMem fun h ↦ ha (Finset.mem_powerset.mp hJ h), pow_succ,
            mul_neg_one]
        · intro J₁ hJ₁ J₂ hJ₂ hEq
          have ha1 : a ∉ J₁ := fun h ↦ ha (Finset.mem_powerset.mp hJ₁ h)
          have ha2 : a ∉ J₂ := fun h ↦ ha (Finset.mem_powerset.mp hJ₂ h)
          rw [← Finset.erase_insert ha1, hEq, Finset.erase_insert ha2]
      rw [himg, ih]
      simp [Finset.insert_ne_empty]
    · rw [Finset.disjoint_left]
      intro J hJ hJimg
      rcases Finset.mem_image.mp hJimg with ⟨J', _, rfl⟩
      exact ha (Finset.mem_powerset.mp hJ (Finset.mem_insert_self a J'))

private lemma jDisj_jUp_eq {q k a b : ℕ} (hkb : k ≤ b) (_hab : a + b ≤ q)
    {f : JSpace q k} (hf : f ∈ jHarm q k) :
    jDisj q a b (jUp q k b f) =
      ((-1 : ℚ) ^ k * ((q - a - k).choose (b - k) : ℚ)) • jUp q k a f := by
  ext A
  simp only [jDisj, jUp, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
  have h1 : (∑ B : KSet q b, if Disjoint A.1 B.1 then ∑ K : KSet q k,
        if K.1 ⊆ B.1 then f K else 0 else 0) =
      ((q - a - k).choose (b - k) : ℚ) * ∑ K : KSet q k, if Disjoint A.1 K.1 then f K else 0 := by
    simp_rw [ite_sum_zero]; rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    by_cases hAK : Disjoint A.1 K.1
    · simp only [hAK, ite_true]
      have hKU : K.1 ⊆ Finset.univ \ A.1 :=
        Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, hAK.symm⟩
      have hcnt := sum_ite_kset_interval (q := q) (b := b) hKU (by rw [K.2]; exact hkb)
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, A.2, K.2] at hcnt
      calc
        ∑ B : KSet q b, (if Disjoint A.1 B.1 then if K.1 ⊆ B.1 then f K else 0 else 0)
            = f K * ∑ B : KSet q b,
                if K.1 ⊆ B.1 ∧ B.1 ⊆ Finset.univ \ A.1 then (1 : ℚ) else 0 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun B _ ↦ ?_
              have hiff : Disjoint A.1 B.1 ↔ B.1 ⊆ Finset.univ \ A.1 := by
                rw [Finset.subset_sdiff, disjoint_comm]
                simp [Finset.subset_univ]
              by_cases hKB : K.1 ⊆ B.1 <;> by_cases hBA : B.1 ⊆ Finset.univ \ A.1 <;>
                simp [hiff, hKB, hBA]
        _ = ((q - a - k).choose (b - k) : ℚ) * f K := by rw [hcnt, mul_comm]
    · simp only [hAK, ite_false, mul_zero]
      refine Finset.sum_eq_zero fun B _ ↦ ?_
      split_ifs with hAB hKB
      · exact (hAK (hAB.mono_right hKB)).elim
      · rfl
      · rfl
  have h2 : (∑ K : KSet q k, if Disjoint A.1 K.1 then f K else 0) =
      (-1 : ℚ) ^ k * ∑ K : KSet q k, if K.1 ⊆ A.1 then f K else 0 := by
    calc
      ∑ K : KSet q k, (if Disjoint A.1 K.1 then f K else 0)
          = ∑ K : KSet q k, f K *
              ∑ J ∈ A.1.powerset, if J ⊆ K.1 then (-1 : ℚ) ^ J.card else 0 := by
            refine Finset.sum_congr rfl fun K _ ↦ ?_
            have hinter : (∑ J ∈ A.1.powerset, if J ⊆ K.1 then (-1 : ℚ) ^ J.card else 0) =
                ∑ J ∈ (A.1 ∩ K.1).powerset, (-1 : ℚ) ^ J.card := by
              rw [← Finset.sum_filter]
              refine Finset.sum_congr (by ext J; simp [Finset.mem_powerset,
                Finset.subset_inter_iff]) (fun _ _ ↦ rfl)
            rw [hinter, sum_powerset_neg_one_pow_card]
            by_cases hAK : Disjoint A.1 K.1
            · simp [hAK, Finset.disjoint_iff_inter_eq_empty.mp hAK]
            · simp [hAK, mt Finset.disjoint_iff_inter_eq_empty.mpr hAK]
      _ = ∑ J ∈ A.1.powerset, (-1 : ℚ) ^ J.card *
            ∑ K : KSet q k, if J ⊆ K.1 then f K else 0 := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun J _ ↦ Finset.sum_congr rfl fun K _ ↦ by
            split_ifs <;> ring
      _ = ∑ J ∈ A.1.powerset,
            ∑ K : KSet q k, if J = K.1 then (-1 : ℚ) ^ k * f K else 0 := by
          refine Finset.sum_congr rfl fun J _ ↦ ?_
          rcases lt_trichotomy J.card k with hlt | heq | hgt
          · have h0 : (∑ K : KSet q k, if J ⊆ K.1 then f K else 0) =
                (jDown q k J.card f) ⟨J, rfl⟩ := rfl
            rw [h0, (mem_jHarm_iff q k f).mp hf J.card hlt, Pi.zero_apply, mul_zero]
            symm
            refine Finset.sum_eq_zero fun K _ ↦ ?_
            rw [ite_eq_right_iff]
            intro hJK; have hK := K.2; rw [← hJK] at hK; omega
          · have hL : (∑ K : KSet q k, if J ⊆ K.1 then f K else 0) = f ⟨J, heq⟩ := by
              rw [Finset.sum_eq_single ⟨J, heq⟩ (fun K _ hKJ ↦ by
                have hnot : ¬ J ⊆ K.1 := fun hsub ↦
                  hKJ (Subtype.ext (Finset.eq_of_subset_of_card_le hsub
                    (by rw [heq, K.2])).symm)
                simp [hnot]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
              simp
            have hR : (∑ K : KSet q k, if J = K.1 then (-1 : ℚ) ^ k * f K else 0) =
                (-1 : ℚ) ^ k * f ⟨J, heq⟩ := by
              rw [Finset.sum_eq_single ⟨J, heq⟩ (fun K _ hKJ ↦ by
                have hne : J ≠ K.1 := fun h ↦ hKJ (Subtype.ext h.symm)
                simp [hne]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
              simp
            rw [hL, hR, heq]
          · have h0 : ∑ K : KSet q k, (if J ⊆ K.1 then f K else 0) = 0 := by
              refine Finset.sum_eq_zero fun K _ ↦ ?_
              rw [ite_eq_right_iff]
              intro hsub; have := Finset.card_le_card hsub; rw [K.2] at this; omega
            rw [h0, mul_zero]
            symm
            refine Finset.sum_eq_zero fun K _ ↦ ?_
            rw [ite_eq_right_iff]
            intro hJK; have hK := K.2; rw [← hJK] at hK; omega
      _ = (-1 : ℚ) ^ k * ∑ K : KSet q k, if K.1 ⊆ A.1 then f K else 0 := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun K _ ↦ ?_
          simp only [Finset.sum_ite_eq', Finset.mem_powerset]
          split_ifs <;> ring
  rw [h1, h2]
  ring

private lemma trace_eq_sum_of_eigenspaces :
    ∀ (m : ℕ) {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
      (W : Fin m → Submodule ℚ V) (μ : Fin m → ℚ) (M : V →ₗ[ℚ] V),
      (∀ (i : Fin m) (s : Finset (Fin m)), i ∉ s → Disjoint (W i) (⨆ j ∈ s, W j)) →
      (⨆ i : Fin m, W i) = ⊤ →
      (∀ i : Fin m, ∀ x ∈ W i, M x = μ i • x) →
      LinearMap.trace ℚ V M = ∑ i : Fin m, μ i * (Module.finrank ℚ (W i) : ℚ) := by
  intro m
  induction m with
  | zero =>
    intro V _ _ _ W μ M _ hTop _
    have hbot : (⊤ : Submodule ℚ V) = ⊥ := by simpa using hTop.symm
    have hsubTop : Subsingleton ↥(⊤ : Submodule ℚ V) := Submodule.subsingleton_iff_eq_bot.mpr hbot
    have _hsubV : Subsingleton V := ⟨fun x y ↦ congrArg Subtype.val
      (@Subsingleton.elim _ hsubTop ⟨x, trivial⟩ ⟨y, trivial⟩)⟩
    have hM : M = 0 := Subsingleton.elim _ _
    simp [hM]
  | succ m ih =>
    intro V _ _ _ W μ M hDisj hTop hEig
    let p : Submodule ℚ V := ⨆ i : Fin m, W i.castSucc
    let q : Submodule ℚ V := W (Fin.last m)
    have hpq_disj : Disjoint p q := by
      rw [disjoint_comm]
      have hp_eq : p = ⨆ j ∈ (Finset.univ.image Fin.castSucc), W j := by
        apply le_antisymm
        · exact iSup_le fun i ↦ le_biSup W (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        · exact iSup₂_le fun j hj ↦ by
            rcases Finset.mem_image.mp hj with ⟨i, _, rfl⟩
            exact le_iSup (fun t : Fin m ↦ W t.castSucc) i
      rw [hp_eq]
      refine hDisj (Fin.last m) _ fun hmem ↦ ?_
      rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
      have hlt : i.castSucc.1 < m := i.isLt
      rw [hi] at hlt
      exact lt_irrefl m hlt
    have hpq_sup : p ⊔ q = ⊤ := by
      rw [← hTop]
      apply le_antisymm
      · exact sup_le (iSup_le fun i ↦ le_iSup W i.castSucc) (le_iSup W (Fin.last m))
      · refine iSup_le fun i ↦ ?_
        rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
        · exact le_trans (le_iSup (fun t : Fin m ↦ W t.castSucc) j) le_sup_left
        · exact le_sup_right
    have hp_inv : ∀ x ∈ p, M x ∈ p := by
      intro x hx
      induction hx using Submodule.iSup_induction' with
      | mem i z hz =>
        rw [hEig i.castSucc z hz]
        exact Submodule.smul_mem p _ (Submodule.mem_iSup_of_mem i hz)
      | zero => simp
      | add z₁ z₂ _ _ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem p ih₁ ih₂
    let e : (p × q) ≃ₗ[ℚ] V :=
      Submodule.prodEquivOfIsCompl p q ⟨hpq_disj, codisjoint_iff.mpr hpq_sup⟩
    let Mp : p →ₗ[ℚ] p := M.restrict hp_inv
    let Mq : q →ₗ[ℚ] q := μ (Fin.last m) • LinearMap.id
    have hconj : e.conj (LinearMap.prodMap Mp Mq) = M := by
      ext v
      have hsymm : e.symm v = ((e.symm v).1, (e.symm v).2) := rfl
      have hv : ((e.symm v).1 : V) + ((e.symm v).2 : V) = v := by
        simpa [e] using e.apply_symm_apply v
      rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearMap.comp_apply, LinearEquiv.coe_coe, hsymm, LinearMap.prodMap_apply]
      dsimp only [e, Mp, Mq]
      simp only [Submodule.coe_prodEquivOfIsCompl', LinearMap.restrict_apply, LinearMap.smul_apply,
        LinearMap.id_apply, SetLike.val_smul]
      rw [← hEig (Fin.last m) _ (e.symm v).2.2, ← map_add, hv]
    have htr : LinearMap.trace ℚ V M =
        LinearMap.trace ℚ p Mp + μ (Fin.last m) * (Module.finrank ℚ q : ℚ) := by
      rw [← hconj, LinearMap.trace_conj', LinearMap.trace_prodMap', map_smul,
        LinearMap.trace_id, smul_eq_mul]
    let W' : Fin m → Submodule ℚ p := fun i ↦ (W i.castSucc).comap p.subtype
    have hDisj' : ∀ (i : Fin m) (s : Finset (Fin m)),
        i ∉ s → Disjoint (W' i) (⨆ j ∈ s, W' j) := by
      intro i s his
      rw [Submodule.disjoint_def]
      intro x hxi hxs
      apply Subtype.ext; change (x : V) = 0
      have hdisjV := hDisj i.castSucc (s.image Fin.castSucc) fun hmem ↦ by
        rcases Finset.mem_image.mp hmem with ⟨j, hj, hij⟩
        exact his (Fin.castSucc_injective m hij ▸ hj)
      rw [Submodule.disjoint_def] at hdisjV
      refine hdisjV x.1 hxi ?_
      have hsub : Submodule.map p.subtype (⨆ j ∈ s, W' j) ≤
          ⨆ k ∈ s.image Fin.castSucc, W k := by
        rw [Submodule.map_iSup]
        refine iSup_le fun j ↦ ?_
        rw [Submodule.map_iSup]
        exact iSup_le fun hj ↦ le_trans (Submodule.map_comap_le p.subtype (W j.castSucc))
          (le_biSup W (Finset.mem_image_of_mem _ hj))
      exact hsub (Submodule.mem_map_of_mem hxs)
    have hTop' : (⨆ i : Fin m, W' i) = ⊤ := by
      apply Submodule.map_injective_of_injective p.injective_subtype
      rw [Submodule.map_iSup, Submodule.map_top, Submodule.range_subtype]
      refine le_antisymm (iSup_le fun i ↦ le_trans (Submodule.map_comap_le p.subtype (W i.castSucc))
        (le_iSup (fun t : Fin m ↦ W t.castSucc) i)) (iSup_le fun i ↦ ?_)
      have hle : W i.castSucc ≤ LinearMap.range p.subtype := by
        rw [Submodule.range_subtype]; exact le_iSup (fun t : Fin m ↦ W t.castSucc) i
      rw [← Submodule.map_comap_eq_of_le hle]
      exact le_iSup (fun t : Fin m ↦ Submodule.map p.subtype (W' t)) i
    have hih := ih W' (fun i ↦ μ i.castSucc) Mp hDisj' hTop'
      (fun i x hx ↦ Subtype.ext (hEig i.castSucc x.1 hx))
    rw [htr, hih, Fin.sum_univ_castSucc]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    have hle : W i.castSucc ≤ LinearMap.range p.subtype := by
      rw [Submodule.range_subtype]; exact le_iSup (fun t : Fin m ↦ W t.castSucc) i
    have hrank := LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective p.subtype p.injective_subtype (W' i))
    rw [Submodule.map_comap_eq_of_le hle] at hrank
    rw [hrank]

private def cycShift {n : ℕ} (hn : 3 ≤ n) (r₀ : Fin n) (L : ℕ) : Fin n :=
  ⟨(r₀.1 + L) % n, Nat.mod_lt _ (by omega)⟩

private lemma cycShift_zero {n : ℕ} (hn : 3 ≤ n) (r₀ : Fin n) : cycShift hn r₀ 0 = r₀ := by
  ext; simp [cycShift, Nat.mod_eq_of_lt r₀.isLt]

private lemma cycShift_succ {n : ℕ} (hn : 3 ≤ n) (r₀ : Fin n) (L : ℕ) :
    cycShift hn r₀ (L + 1) = cycNext hn (cycShift hn r₀ L) := by
  ext; simp [cycShift, cycNext, Nat.add_assoc, Nat.mod_add_mod]

private lemma cycShift_self {n : ℕ} (hn : 3 ≤ n) (r₀ : Fin n) : cycShift hn r₀ n = r₀ := by
  ext; simp [cycShift, Nat.add_mod_right, Nat.mod_eq_of_lt r₀.isLt]

private def cycShiftEquiv {n : ℕ} (hn : 3 ≤ n) (r₀ : Fin n) : Fin n ≃ Fin n where
  toFun j := cycShift hn r₀ j.1
  invFun r := ⟨(r.1 + (n - r₀.1)) % n, Nat.mod_lt _ (by omega)⟩
  left_inv j := by
    ext; dsimp [cycShift]
    rw [Nat.mod_add_mod, show r₀.1 + j.1 + (n - r₀.1) = j.1 + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  right_inv r := by
    ext; dsimp [cycShift]
    rw [Nat.add_mod_mod, show r₀.1 + (r.1 + (n - r₀.1)) = r.1 + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]

private def chainOp {n : ℕ} (hn : 3 ≤ n) (q : ℕ) (m : Fin n → ℕ) (r₀ : Fin n) :
    (L : ℕ) → JSpace q (m (cycShift hn r₀ L)) →ₗ[ℚ] JSpace q (m r₀)
  | 0 =>
    { toFun := fun f A ↦ f ⟨A.1, by rw [cycShift_zero]; exact A.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  | L + 1 =>
    (chainOp hn q m r₀ L) ∘ₗ jDisj q (m (cycShift hn r₀ L)) (m (cycShift hn r₀ (L + 1)))

private def cycleEndo {n : ℕ} (hn : 3 ≤ n) (q : ℕ) (m : Fin n → ℕ) (r₀ : Fin n) :
    JSpace q (m r₀) →ₗ[ℚ] JSpace q (m r₀) :=
  (chainOp hn q m r₀ (n - 1)) ∘ₗ jDisj q (m (cycShift hn r₀ (n - 1))) (m r₀)

private lemma chainOp_jUp {n : ℕ} (hn : 3 ≤ n) (q : ℕ) (m : Fin n → ℕ) (r₀ : Fin n)
    (k : ℕ) (hk : ∀ r : Fin n, k ≤ m r) (hq : ∀ r : Fin n, m r + m (cycNext hn r) ≤ q) :
    ∀ L : ℕ, ∀ f ∈ jHarm q k,
      chainOp hn q m r₀ L (jUp q k (m (cycShift hn r₀ L)) f) =
        (∏ j : Fin L, (-1 : ℚ) ^ k *
          ((q - m (cycShift hn r₀ j.1) - k).choose
            (m (cycShift hn r₀ (j.1 + 1)) - k) : ℚ)) • jUp q k (m r₀) f := by
  intro L
  induction L with
  | zero =>
    intro f _; ext A
    simp [chainOp, jUp]
  | succ L ih =>
    intro f hf
    change chainOp hn q m r₀ L (jDisj q (m (cycShift hn r₀ L)) (m (cycShift hn r₀ (L + 1)))
      (jUp q k (m (cycShift hn r₀ (L + 1))) f)) = _
    have hstep := jDisj_jUp_eq (q := q) (k := k) (a := m (cycShift hn r₀ L))
      (b := m (cycShift hn r₀ (L + 1))) (hk _)
      (by rw [cycShift_succ]; exact hq (cycShift hn r₀ L)) hf
    rw [hstep, map_smul, ih f hf, smul_smul, Fin.prod_univ_castSucc]
    congr 1; simp [mul_comm]

private lemma cycleEndo_jUp {n : ℕ} (hn : 3 ≤ n) (q : ℕ) (m : Fin n → ℕ) (r₀ : Fin n)
    (k : ℕ) (hk : ∀ r : Fin n, k ≤ m r) (hq : ∀ r : Fin n, m r + m (cycNext hn r) ≤ q)
    {f : JSpace q k} (hf : f ∈ jHarm q k) :
    cycleEndo hn q m r₀ (jUp q k (m r₀) f) =
      ((-1 : ℚ) ^ (k * n) *
        ∏ r : Fin n, ((q - m r - k).choose (m (cycNext hn r) - k) : ℚ)) •
        jUp q k (m r₀) f := by
  change (chainOp hn q m r₀ (n - 1)) (jDisj q (m (cycShift hn r₀ (n - 1))) (m r₀)
    (jUp q k (m r₀) f)) = _
  have hlast_shift : cycNext hn (cycShift hn r₀ (n - 1)) = r₀ := by
    rw [← cycShift_succ, show n - 1 + 1 = n by omega, cycShift_self]
  have hlast := jDisj_jUp_eq (q := q) (k := k) (a := m (cycShift hn r₀ (n - 1))) (b := m r₀)
    (hk r₀) (by have := hq (cycShift hn r₀ (n - 1)); rwa [hlast_shift] at this) hf
  rw [hlast, map_smul, chainOp_jUp hn q m r₀ k hk hq (n - 1) f hf, smul_smul]
  congr 1
  have hprod : ((-1 : ℚ) ^ k * ((q - m (cycShift hn r₀ (n - 1)) - k).choose (m r₀ - k) : ℚ)) *
      (∏ j : Fin (n - 1), (-1 : ℚ) ^ k *
        ((q - m (cycShift hn r₀ j.1) - k).choose (m (cycShift hn r₀ (j.1 + 1)) - k) : ℚ)) =
      ∏ j : Fin n, (-1 : ℚ) ^ k *
        ((q - m (cycShift hn r₀ j.1) - k).choose
          (m (cycNext hn (cycShift hn r₀ j.1)) - k) : ℚ) := by
    let e : Fin ((n - 1) + 1) ≃ Fin n := finCongr (by omega)
    rw [← e.prod_comp, Fin.prod_univ_castSucc, mul_comm]
    congr 1
    · exact Finset.prod_congr rfl fun j _ ↦ by simp [e, cycShift_succ]
    · simp [e, Fin.last, hlast_shift]
  rw [hprod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← pow_mul]
  congr 1
  exact Fintype.prod_equiv (cycShiftEquiv hn r₀) _ _ (fun _ ↦ rfl)

private lemma kset_val_congr {q n : ℕ} {f : Fin n → ℕ} (A : ∀ j : Fin n, KSet q (f j))
    {i j : Fin n} (h : i = j) : (A i).1 = (A j).1 := by
  subst h; rfl

private lemma chainOp_apply_eq_sum {n : ℕ} (hn : 3 ≤ n) (q : ℕ) (m : Fin n → ℕ) (r₀ : Fin n) :
    ∀ (L : ℕ) (f : JSpace q (m (cycShift hn r₀ L))) (A₀ : KSet q (m r₀)),
      (chainOp hn q m r₀ L f) A₀ =
        ∑ A : (j : Fin (L + 1)) → KSet q (m (cycShift hn r₀ j.1)),
          if (A 0).1 = A₀.1 ∧ ∀ j : Fin L, Disjoint (A j.castSucc).1 (A j.succ).1
          then f (A (Fin.last L)) else 0 := by
  intro L
  induction L with
  | zero =>
    intro f A₀
    let e0 : ((j : Fin 1) → KSet q (m (cycShift hn r₀ j.1))) ≃ KSet q (m r₀) :=
      { toFun := fun A ↦ ⟨(A 0).1, (A 0).2.trans (congrArg m (cycShift_zero hn r₀))⟩
        invFun := fun B j ↦ ⟨B.1, by
          have h0 : cycShift hn r₀ j.1 = r₀ := by
            rw [Fin.eq_zero j]; exact cycShift_zero hn r₀
          exact B.2.trans (congrArg m h0.symm)⟩
        left_inv := fun A ↦ funext fun j ↦ Subtype.ext (kset_val_congr A (Fin.eq_zero j).symm)
        right_inv := fun _ ↦ Subtype.ext rfl }
    rw [Fintype.sum_equiv e0 _ (fun B ↦ if B = A₀ then f ⟨B.1, by rw [cycShift_zero]; exact B.2⟩
      else 0) (fun A ↦ ?_)]
    · simp [chainOp, Finset.sum_ite_eq']
    · have hiff : ((A 0).1 = A₀.1 ∧ ∀ j : Fin 0, Disjoint (A j.castSucc).1 (A j.succ).1) ↔
          e0 A = A₀ :=
        ⟨fun h ↦ Subtype.ext h.1, fun h ↦ ⟨congrArg Subtype.val h, fun j ↦ j.elim0⟩⟩
      simp only [hiff]
      split_ifs with h
      · exact congrArg f (Subtype.ext rfl)
      · rfl
  | succ L ih =>
    intro f A₀
    change (chainOp hn q m r₀ L (jDisj q (m (cycShift hn r₀ L))
      (m (cycShift hn r₀ (L + 1))) f)) A₀ = _
    rw [ih _ A₀]
    simp only [jDisj, LinearMap.coe_mk, AddHom.coe_mk]
    let α : Fin (L + 2) → Type := fun j ↦ KSet q (m (cycShift hn r₀ j.1))
    let eSnoc := Fin.snocEquiv α
    rw [← eSnoc.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    have hsplit : ∀ B : KSet q (m (cycShift hn r₀ (L + 1))),
        (eSnoc (B, A) 0).1 = A₀.1 ∧
          (∀ j : Fin (L + 1), Disjoint (eSnoc (B, A) j.castSucc).1 (eSnoc (B, A) j.succ).1) ↔
        ((A 0).1 = A₀.1 ∧ ∀ j : Fin L, Disjoint (A j.castSucc).1 (A j.succ).1) ∧
          Disjoint (A (Fin.last L)).1 B.1 := by
      intro B
      have h0 : eSnoc (B, A) 0 = A 0 := by
        change Fin.snoc (α := α) A B (0 : Fin (L + 1)).castSucc = A 0
        exact Fin.snoc_castSucc (α := α) B A 0
      rw [h0, Fin.forall_fin_succ']
      have hlast : eSnoc (B, A) (Fin.last L).castSucc = A (Fin.last L) :=
        Fin.snoc_castSucc (α := α) B A (Fin.last L)
      have hlast' : eSnoc (B, A) (Fin.last L).succ = B := by
        change Fin.snoc (α := α) A B (Fin.last (L + 1)) = B
        exact Fin.snoc_last (α := α) B A
      have hmid : ∀ j : Fin L, eSnoc (B, A) j.castSucc.castSucc = A j.castSucc ∧
          eSnoc (B, A) j.castSucc.succ = A j.succ := fun j ↦
        ⟨Fin.snoc_castSucc (α := α) B A j.castSucc, by
          change Fin.snoc (α := α) A B j.succ.castSucc = A j.succ
          exact Fin.snoc_castSucc (α := α) B A j.succ⟩
      simp only [hlast, hlast']
      constructor
      · rintro ⟨hA0, hmid', hB⟩
        exact ⟨⟨hA0, fun j ↦ by simpa [(hmid j).1, (hmid j).2] using hmid' j⟩, hB⟩
      · rintro ⟨⟨hA0, hA⟩, hB⟩
        exact ⟨hA0, fun j ↦ by simpa [(hmid j).1, (hmid j).2] using hA j, hB⟩
    have hval : ∀ B : KSet q (m (cycShift hn r₀ (L + 1))),
        eSnoc (B, A) (Fin.last (L + 1)) = B := fun B ↦ Fin.snoc_last (α := α) B A
    by_cases hA : (A 0).1 = A₀.1 ∧ ∀ j : Fin L, Disjoint (A j.castSucc).1 (A j.succ).1
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hA).elim)]
      refine Finset.sum_congr rfl fun B _ ↦ ?_
      rw [hval B]
      have htrue : (∀ _ : Fin L, True) ↔ True := ⟨fun _ ↦ trivial, fun _ _ ↦ trivial⟩
      simp only [hsplit B, hA, htrue, true_and]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hA h).elim)]
      symm
      refine Finset.sum_eq_zero fun B _ ↦ ?_
      simp only [hsplit B, hA, false_and, ite_false]

private lemma cycleGraph_adj_iff_cycNext {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) :
    (SimpleGraph.cycleGraph n).Adj u v ↔ v = cycNext hn u ∨ u = cycNext hn v := by
  rw [SimpleGraph.cycleGraph_adj']
  have hsub : ∀ a b : Fin n, (b - a).val = 1 ↔ b = cycNext hn a := by
    intro a b
    constructor
    · intro h
      ext; dsimp [cycNext]
      rw [Fin.val_sub] at h
      have h1 : (a.1 + ((n - a.1 + b.1) % n)) % n = (a.1 + 1) % n := by rw [h]
      rw [Nat.add_mod_mod, show a.1 + (n - a.1 + b.1) = b.1 + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt] at h1
      exact h1
    · intro h
      subst h; dsimp [cycNext]
      rw [Fin.val_sub, Nat.add_mod_mod, show n - a.1 + (a.1 + 1) = 1 + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hsub v u, hsub u v, or_comm]

private lemma markedChromaticCount_cycleGraph_eq_trace {n : ℕ} (hn : 3 ≤ n) (m : Fin n → ℕ)
    (q : ℕ) (r₀ : Fin n) :
    (markedChromaticCount ∅ (hypergraphOfGraph (SimpleGraph.cycleGraph n)) m q : ℚ) =
      LinearMap.trace ℚ (JSpace q (m r₀)) (cycleEndo hn q m r₀) := by
  have htr : LinearMap.trace ℚ (JSpace q (m r₀)) (cycleEndo hn q m r₀) =
      ∑ A₀ : KSet q (m r₀),
        ∑ A : (j : Fin ((n - 1) + 1)) → KSet q (m (cycShift hn r₀ j.1)),
          if (A 0).1 = A₀.1 ∧
            (∀ j : Fin (n - 1), Disjoint (A j.castSucc).1 (A j.succ).1) ∧
            Disjoint (A (Fin.last (n - 1))).1 A₀.1
          then (1 : ℚ) else 0 := by
    rw [← Matrix.toLin'_toMatrix' (cycleEndo hn q m r₀), Matrix.trace_toLin'_eq, Matrix.trace]
    refine Finset.sum_congr rfl fun A₀ _ ↦ ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix'_apply]
    change (chainOp hn q m r₀ (n - 1)
      (jDisj q (m (cycShift hn r₀ (n - 1))) (m r₀) (Pi.single A₀ (1 : ℚ)))) A₀ = _
    rw [chainOp_apply_eq_sum]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    simp only [jDisj, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single A₀ (fun B _ hBA ↦ by simp [hBA])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp only [Pi.single_eq_same]
    by_cases h01 : (A 0).1 = A₀.1 <;>
      by_cases h02 : (∀ j : Fin (n - 1), Disjoint (A j.castSucc).1 (A j.succ).1) <;>
      by_cases h03 : Disjoint (A (Fin.last (n - 1))).1 A₀.1 <;>
      simp [h01, h02, h03]
  rw [htr, Finset.sum_comm]
  have hcollapse : (∑ A : (j : Fin ((n - 1) + 1)) → KSet q (m (cycShift hn r₀ j.1)),
      ∑ A₀ : KSet q (m r₀), if (A 0).1 = A₀.1 ∧
        (∀ j : Fin (n - 1), Disjoint (A j.castSucc).1 (A j.succ).1) ∧
        Disjoint (A (Fin.last (n - 1))).1 A₀.1 then (1 : ℚ) else 0) =
      ∑ A : (j : Fin ((n - 1) + 1)) → KSet q (m (cycShift hn r₀ j.1)),
        if (∀ j : Fin (n - 1), Disjoint (A j.castSucc).1 (A j.succ).1) ∧
          Disjoint (A (Fin.last (n - 1))).1 (A 0).1 then (1 : ℚ) else 0 := by
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    let A0 : KSet q (m r₀) := ⟨(A 0).1, (A 0).2.trans (congrArg m (cycShift_zero hn r₀))⟩
    rw [Finset.sum_eq_single A0 (fun A₀ _ hne ↦ ite_eq_right_iff.mpr fun h ↦
      absurd (Subtype.ext h.1.symm) hne) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp [A0]
  rw [hcollapse]
  let eFin : Fin ((n - 1) + 1) ≃ Fin n := finCongr (by omega)
  let eRot : ((j : Fin ((n - 1) + 1)) → KSet q (m (cycShift hn r₀ j.1))) ≃
      ((r : Fin n) → KSet q (m r)) :=
    { toFun := fun A r ↦ ⟨(A (eFin.symm ((cycShiftEquiv hn r₀).symm r))).1,
        (A (eFin.symm ((cycShiftEquiv hn r₀).symm r))).2.trans
          (congrArg m ((cycShiftEquiv hn r₀).apply_symm_apply r))⟩
      invFun := fun C j ↦ ⟨(C (cycShift hn r₀ j.1)).1, (C (cycShift hn r₀ j.1)).2⟩
      left_inv := fun A ↦ funext fun j ↦ Subtype.ext <| by
        dsimp
        refine kset_val_congr A ?_
        have h1 : cycShift hn r₀ j.1 = cycShiftEquiv hn r₀ (eFin j) := rfl
        rw [h1, (cycShiftEquiv hn r₀).symm_apply_apply, eFin.symm_apply_apply]
      right_inv := fun C ↦ funext fun r ↦ Subtype.ext <| by
        dsimp
        exact kset_val_congr C ((cycShiftEquiv hn r₀).apply_symm_apply r) }
  have hrot : (∑ A : (j : Fin ((n - 1) + 1)) → KSet q (m (cycShift hn r₀ j.1)),
      if (∀ j : Fin (n - 1), Disjoint (A j.castSucc).1 (A j.succ).1) ∧
        Disjoint (A (Fin.last (n - 1))).1 (A 0).1 then (1 : ℚ) else 0) =
      ∑ C : (r : Fin n) → KSet q (m r),
        if ∀ r : Fin n, Disjoint (C r).1 (C (cycNext hn r)).1 then (1 : ℚ) else 0 := by
    refine Fintype.sum_equiv eRot _ _ fun A ↦ ?_
    have hiff : ((∀ j : Fin (n - 1), Disjoint (A j.castSucc).1 (A j.succ).1) ∧
          Disjoint (A (Fin.last (n - 1))).1 (A 0).1) ↔
        ∀ r : Fin n, Disjoint (eRot A r).1 (eRot A (cycNext hn r)).1 := by
      have : NeZero n := ⟨by omega⟩
      constructor
      · intro ⟨h1, h2⟩ r
        dsimp [eRot]
        set j := (cycShiftEquiv hn r₀).symm r
        have hj_eq : r = cycShift hn r₀ j.1 := ((cycShiftEquiv hn r₀).apply_symm_apply r).symm
        by_cases hj : j.1 + 1 < n
        · have hnxt : cycNext hn r = cycShift hn r₀ (j.1 + 1) := by
            rw [hj_eq, cycShift_succ]
          have hj1 : eFin.symm j = (⟨j.1, by omega⟩ : Fin (n - 1)).castSucc :=
            eFin.injective (Fin.ext rfl)
          have hj2 : eFin.symm ((cycShiftEquiv hn r₀).symm (cycNext hn r)) =
              (⟨j.1, by omega⟩ : Fin (n - 1)).succ := by
            apply eFin.injective; ext
            have heq : cycNext hn r = cycShiftEquiv hn r₀ ⟨j.1 + 1, hj⟩ := by
              rw [hnxt]; rfl
            rw [heq, (cycShiftEquiv hn r₀).symm_apply_apply]; rfl
          rw [kset_val_congr A hj1, kset_val_congr A hj2]
          exact h1 ⟨j.1, by omega⟩
        · have hj_last : j.1 = n - 1 := by omega
          have hnxt : cycNext hn r = r₀ := by
            rw [hj_eq, hj_last, ← cycShift_succ, show n - 1 + 1 = n by omega, cycShift_self]
          have hj1 : eFin.symm j = Fin.last (n - 1) := by
            apply eFin.injective; ext; exact hj_last
          have hj2 : eFin.symm ((cycShiftEquiv hn r₀).symm (cycNext hn r)) = 0 := by
            apply eFin.injective; ext
            have hr0 : cycNext hn r = cycShiftEquiv hn r₀ ⟨0, by omega⟩ := by
              rw [hnxt]; exact (cycShift_zero hn r₀).symm
            rw [hr0, (cycShiftEquiv hn r₀).symm_apply_apply]; rfl
          rw [kset_val_congr A hj1, kset_val_congr A hj2]
          exact h2
      · intro hC
        refine ⟨fun j ↦ ?_, ?_⟩
        · have h := hC (cycShift hn r₀ j.1)
          have h1 : (eRot A (cycShift hn r₀ j.1)).1 = (A j.castSucc).1 := by
            dsimp [eRot]; refine kset_val_congr A ?_
            have heq : cycShift hn r₀ j.1 = cycShiftEquiv hn r₀ (eFin j.castSucc) := rfl
            rw [heq, (cycShiftEquiv hn r₀).symm_apply_apply, eFin.symm_apply_apply]
          have h2 : (eRot A (cycNext hn (cycShift hn r₀ j.1))).1 = (A j.succ).1 := by
            dsimp [eRot]; refine kset_val_congr A ?_
            have heq : cycNext hn (cycShift hn r₀ j.1) = cycShiftEquiv hn r₀ (eFin j.succ) := by
              rw [← cycShift_succ]; rfl
            rw [heq, (cycShiftEquiv hn r₀).symm_apply_apply, eFin.symm_apply_apply]
          rwa [h1, h2] at h
        · have h := hC (cycShift hn r₀ (n - 1))
          have h1 : (eRot A (cycShift hn r₀ (n - 1))).1 = (A (Fin.last (n - 1))).1 := by
            dsimp [eRot]; refine kset_val_congr A ?_
            have heq : cycShift hn r₀ (n - 1) =
                cycShiftEquiv hn r₀ (eFin (Fin.last (n - 1))) := rfl
            rw [heq, (cycShiftEquiv hn r₀).symm_apply_apply, eFin.symm_apply_apply]
          have h2 : (eRot A (cycNext hn (cycShift hn r₀ (n - 1)))).1 = (A 0).1 := by
            dsimp [eRot]; refine kset_val_congr A ?_
            have hcyc : cycNext hn (cycShift hn r₀ (n - 1)) = cycShift hn r₀ n := by
              rw [← cycShift_succ, show n - 1 + 1 = n by omega]
            have heq : cycNext hn (cycShift hn r₀ (n - 1)) =
                cycShiftEquiv hn r₀ (eFin 0) := by
              rw [hcyc, cycShift_self]
              exact (cycShift_zero hn r₀).symm
            rw [heq, (cycShiftEquiv hn r₀).symm_apply_apply, eFin.symm_apply_apply]
          rwa [h1, h2] at h
    by_cases hL : (∀ j : Fin (n - 1), Disjoint (A j.castSucc).1 (A j.succ).1) ∧
        Disjoint (A (Fin.last (n - 1))).1 (A 0).1
    · simp [hL, hiff.mp hL]
    · simp [hL, mt hiff.mpr hL]
  rw [hrot, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, markedChromaticCount_def]
  congr 1
  refine Nat.card_congr ?_
  exact
    { toFun := fun f ↦
        ⟨fun r ↦ ⟨(f.1 r).toFinset, by
            have hf := (isMarkedColoring_iff.mp f.2)
            rw [Multiset.toFinset_card_of_nodup (hf.1 r (Finset.notMem_empty _)), hf.2.1 r]⟩,
          fun r ↦ by
            rw [Finset.disjoint_left]
            intro c hc1 hc2
            have hadj : (SimpleGraph.cycleGraph n).Adj r (cycNext hn r) :=
              (cycleGraph_adj_iff_cycNext hn r (cycNext hn r)).mpr (Or.inl rfl)
            apply (isMarkedColoring_iff.mp f.2).2.2 {r, cycNext hn r}
              (mem_edgeSet_hypergraphOfGraph_iff.mpr ⟨r, cycNext hn r, hadj, rfl⟩)
            refine ⟨c, fun v hv ↦ ?_⟩
            rcases Set.mem_insert_iff.mp hv with rfl | hv'
            · exact Multiset.mem_toFinset.mp hc1
            · rw [Set.mem_singleton_iff.mp hv']; exact Multiset.mem_toFinset.mp hc2⟩
      invFun := fun A ↦
        ⟨fun r ↦ (A.1 r).1.val, isMarkedColoring_iff.mpr
          ⟨fun r _ ↦ (A.1 r).1.nodup, fun r ↦ by simpa using (A.1 r).2,
            fun e he ↦ by
              rcases mem_edgeSet_hypergraphOfGraph_iff.mp he with ⟨u, v, hadj, rfl⟩
              rintro ⟨c, hc⟩
              have hcu : c ∈ (A.1 u).1 := by simpa using hc u (by simp)
              have hcv : c ∈ (A.1 v).1 := by simpa using hc v (by simp)
              rcases (cycleGraph_adj_iff_cycNext hn u v).mp hadj with rfl | rfl
              · exact Finset.disjoint_left.mp (A.2 u) hcu hcv
              · exact Finset.disjoint_left.mp (A.2 v) hcv hcu⟩⟩
      left_inv := fun f ↦ Subtype.ext <| funext fun r ↦
        (Multiset.toFinset_val (f.1 r)).trans
          (Multiset.dedup_eq_self.mpr ((isMarkedColoring_iff.mp f.2).1 r (Finset.notMem_empty _)))
      right_inv := fun A ↦ Subtype.ext <| funext fun r ↦ Subtype.ext (by simp) }

/-- **Read's Cycle Formula** (`arXiv:2507.20847v2`, Section 4, Example 2, lines 1031–1042):
for any `n ≥ 3`, `m : Fin n → ℕ`, and `q : ℕ` with `∀ r, m r + m (r + 1) ≤ q`,
the unmarked `q`-multi-coloring count of `C_n` equals `(readCyclePoly hn m).eval q`. -/
theorem markedChromaticCount_cycleGraph_eq_eval_readCyclePoly {n : ℕ} (hn : 3 ≤ n)
    (m : Fin n → ℕ) (q : ℕ)
    (hq : ∀ r : Fin n, m r + m ⟨(r.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ ≤ q) :
    (markedChromaticCount ∅ (hypergraphOfGraph (SimpleGraph.cycleGraph n)) m q : ℚ) =
      (readCyclePoly hn m).eval (q : ℚ) := by
  have huniv : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨r₀, _, hr₀⟩ := Finset.exists_mem_eq_inf' huniv m
  set minM := Finset.univ.inf' huniv m
  have hmin_eq : m r₀ = minM := hr₀.symm
  have hk_le : ∀ k ≤ minM, ∀ r : Fin n, k ≤ m r := fun k hk r ↦
    hk.trans (Finset.inf'_le m (Finset.mem_univ r))
  have h2min : 2 * minM ≤ q := by
    have hle_next : minM ≤ m (cycNext hn r₀) := Finset.inf'_le m (Finset.mem_univ _)
    have hq0 := hq r₀
    change m r₀ + m (cycNext hn r₀) ≤ q at hq0
    omega
  have h2r0 : 2 * m r₀ ≤ q := by rw [hmin_eq]; exact h2min
  rw [markedChromaticCount_cycleGraph_eq_trace hn m q r₀]
  obtain ⟨hTop, _, _⟩ := johnson_spectral_induction (q := q) (m r₀) h2r0
  let W : Fin (m r₀ + 1) → Submodule ℚ (JSpace q (m r₀)) := fun k ↦ jEig q (m r₀) k.1
  let μ : Fin (m r₀ + 1) → ℚ := fun k ↦
    (-1 : ℚ) ^ (k.1 * n) *
      ∏ r : Fin n, ((q - m r - k.1).choose (m (cycNext hn r) - k.1) : ℚ)
  have hDisjW : ∀ (i : Fin (m r₀ + 1)) (s : Finset (Fin (m r₀ + 1))),
      i ∉ s → Disjoint (W i) (⨆ j ∈ s, W j) := by
    intro i s his
    have hsub : (⨆ j ∈ s, W j) = ⨆ k ∈ s.image Fin.val, jEig q (m r₀) k := by
      refine le_antisymm (iSup₂_le fun j hj ↦ le_biSup (jEig q (m r₀))
        (Finset.mem_image_of_mem _ hj)) (iSup₂_le fun k hk ↦ by
          rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩; exact le_biSup W hj)
    rw [hsub]
    refine jEig_disjoint_iSup (Nat.lt_succ_iff.mp i.isLt)
      (fun k hk ↦ by
        rcases Finset.mem_image.mp hk with ⟨j, _, rfl⟩
        exact Nat.lt_succ_iff.mp j.isLt)
      h2r0 fun hmem ↦ ?_
    rcases Finset.mem_image.mp hmem with ⟨j, hj, hij⟩
    exact his (Fin.ext hij.symm ▸ hj)
  have hTopW : (⨆ i : Fin (m r₀ + 1), W i) = ⊤ := by
    rw [← hTop]
    exact le_antisymm (iSup_le fun i ↦ le_biSup (jEig q (m r₀)) (Finset.mem_range.mpr i.isLt))
      (iSup₂_le fun k hk ↦ le_iSup W ⟨k, Finset.mem_range.mp hk⟩)
  have hEigW : ∀ i : Fin (m r₀ + 1), ∀ x ∈ W i, cycleEndo hn q m r₀ x = μ i • x := by
    rintro i x ⟨f, hf, rfl⟩
    exact cycleEndo_jUp hn q m r₀ i.1
      (hk_le i.1 (by rw [← hmin_eq]; exact Nat.lt_succ_iff.mp i.isLt)) hq hf
  rw [trace_eq_sum_of_eigenspaces (m r₀ + 1) W μ (cycleEndo hn q m r₀) hDisjW hTopW hEigW]
  dsimp only [W, μ]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦
    ((-1 : ℚ) ^ (k * n) * ∏ r : Fin n, ((q - m r - k).choose (m (cycNext hn r) - k) : ℚ)) *
      (Module.finrank ℚ (jEig q (m r₀) k) : ℚ)) (m r₀ + 1), hmin_eq, eval_readCyclePoly]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_min : k ≤ minM := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [finrank_jEig_eq_finrank_jHarm hk_min (by omega), finrank_jHarm_eq_eval (by omega),
    mul_right_comm]
  congr 1
  have hfac_eq :
      ∏ r : Fin n, ((m r - k).factorial : ℚ)⁻¹ =
        ∏ r : Fin n, ((m (cycNext hn r) - k).factorial : ℚ)⁻¹ :=
    (Fintype.prod_equiv (cycNextEquiv hn) _ _ (fun _ ↦ rfl)).symm
  have h1 : ∏ r : Fin n, ((q - m r - k).choose (m (cycNext hn r) - k) : ℚ) =
      ∏ r : Fin n, ((m (cycNext hn r) - k).factorial : ℚ)⁻¹ *
        (descPochhammer ℚ (m (cycNext hn r) - k)).eval ((q : ℚ) - ((m r + k : ℕ) : ℚ)) := by
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [Nat.cast_choose_eq_descPochhammer_div, mul_comm, ← div_eq_mul_inv]
    congr 1
    have hr_le : m r + k ≤ q := by
      have hk_next : k ≤ m (cycNext hn r) := hk_le k hk_min (cycNext hn r)
      have hqr := hq r
      change m r + m (cycNext hn r) ≤ q at hqr
      omega
    rw [Nat.sub_sub, Nat.cast_sub hr_le]
  rw [h1, Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← hfac_eq]
  rfl

end JohnsonScheme

/-! ### 3. Cycle-Formula Counterexamples -/

section CycleCounterexamples

/-- Literal cycle formula printed in `arXiv:2507.20847v2` (Section 4, lines 1033–1034),
which writes ordinary powers `(m_i)^k` and `(q)^{m_i + k}` in place of falling factorials,
omits `1 / ∏ i, (m_i)!`, and sums `k` from `0` to `n`. -/
noncomputable def readCycleLiteral {n : ℕ} (m : Fin n → ℕ) (q : ℕ) : ℚ :=
  (∏ r : Fin n,
      (descPochhammer ℚ (m r + m ⟨(r.1 + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)⟩)).eval
        (q : ℚ)) *
    ∑ k ∈ Finset.range (n + 1),
      (-1 : ℚ) ^ (k * n) * (readCycleVPoly k).eval (q : ℚ) *
        ∏ i : Fin n, ((m i : ℚ) ^ k) / ((q : ℚ) ^ (m i + k))

lemma readCycleLiteral_def {n : ℕ} (m : Fin n → ℕ) (q : ℕ) :
    readCycleLiteral m q =
      (∏ r : Fin n,
          (descPochhammer ℚ (m r +
            m ⟨(r.1 + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)⟩)).eval (q : ℚ)) *
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℚ) ^ (k * n) * (readCycleVPoly k).eval (q : ℚ) *
            ∏ i : Fin n, ((m i : ℚ) ^ k) / ((q : ℚ) ^ (m i + k)) := by
  rfl

/-- Falling-factorial cycle expression missing the factor `1 / ∏ i, (m_i)!`. -/
noncomputable def readCycleNoFact {n : ℕ} (hn : 3 ≤ n) (m : Fin n → ℕ) (q : ℕ) : ℚ :=
  (∏ r : Fin n,
      (descPochhammer ℚ (m r + m ⟨(r.1 + 1) % n, Nat.mod_lt _ (by omega)⟩)).eval (q : ℚ)) *
    ∑ k ∈ Finset.range (Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ m + 1),
      (-1 : ℚ) ^ (k * n) * (readCycleVPoly k).eval (q : ℚ) *
        ∏ i : Fin n, ((descPochhammer ℚ k).eval (m i : ℚ)) /
          (descPochhammer ℚ (m i + k)).eval (q : ℚ)

lemma readCycleNoFact_def {n : ℕ} (hn : 3 ≤ n) (m : Fin n → ℕ) (q : ℕ) :
    readCycleNoFact hn m q =
      (∏ r : Fin n,
          (descPochhammer ℚ (m r + m ⟨(r.1 + 1) % n, Nat.mod_lt _ (by omega)⟩)).eval (q : ℚ)) *
        ∑ k ∈ Finset.range (Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ m + 1),
          (-1 : ℚ) ^ (k * n) * (readCycleVPoly k).eval (q : ℚ) *
            ∏ i : Fin n, ((descPochhammer ℚ k).eval (m i : ℚ)) /
              (descPochhammer ℚ (m i + k)).eval (q : ℚ) := by
  rfl

private lemma inf'_vec_three_ones :
    Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (![1, 1, 1] : Fin 3 → ℕ) = 1 := by
  refine le_antisymm (Finset.inf'_le _ (Finset.mem_univ 0)) (Finset.le_inf' _ _ fun i _ ↦ ?_)
  fin_cases i <;> decide

private lemma inf'_vec_three_211 :
    Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (![2, 1, 1] : Fin 3 → ℕ) = 1 := by
  refine le_antisymm (Finset.inf'_le _ (Finset.mem_univ 1)) (Finset.le_inf' _ _ fun i _ ↦ ?_)
  fin_cases i <;> decide

private lemma eval_descPochhammer_one (x : ℚ) : (descPochhammer ℚ 1).eval x = x := by
  simp [descPochhammer_succ_right, descPochhammer_zero]

private lemma eval_descPochhammer_two (x : ℚ) :
    (descPochhammer ℚ 2).eval x = x * (x - 1) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, descPochhammer_succ_right, Polynomial.eval_mul,
    eval_descPochhammer_one]
  simp

private lemma eval_descPochhammer_three (x : ℚ) :
    (descPochhammer ℚ 3).eval x = x * (x - 1) * (x - 2) := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, descPochhammer_succ_right]
  simp [eval_descPochhammer_two]

theorem markedChromaticCount_cycleGraph_three_ones :
    markedChromaticCount ∅ (hypergraphOfGraph (SimpleGraph.cycleGraph 3)) ![1, 1, 1] 3 = 6 := by
  have hq : (markedChromaticCount ∅ (hypergraphOfGraph (SimpleGraph.cycleGraph 3))
      ![1, 1, 1] 3 : ℚ) = 6 := by
    rw [markedChromaticCount_cycleGraph_eq_eval_readCyclePoly (by omega) ![1, 1, 1] 3
      (fun r ↦ by fin_cases r <;> decide), eval_readCyclePoly, inf'_vec_three_ones]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Fin.prod_univ_three, eval_readCycleVPoly_zero, eval_readCycleVPoly_natCast_succ]
    norm_num [descPochhammer_zero, eval_descPochhammer_one, Nat.choose]
  exact_mod_cast hq

theorem readCycleLiteral_cycleGraph_three_ones_ne :
    readCycleLiteral ![1, 1, 1] 3 ≠ 6 := by
  rw [readCycleLiteral_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Fin.prod_univ_three, eval_readCycleVPoly_zero, eval_readCycleVPoly_natCast_succ]
  norm_num [eval_descPochhammer_two, Nat.choose]

theorem markedChromaticCount_cycleGraph_three_211 :
    markedChromaticCount ∅ (hypergraphOfGraph (SimpleGraph.cycleGraph 3)) ![2, 1, 1] 4 = 12 := by
  have hq : (markedChromaticCount ∅ (hypergraphOfGraph (SimpleGraph.cycleGraph 3))
      ![2, 1, 1] 4 : ℚ) = 12 := by
    rw [markedChromaticCount_cycleGraph_eq_eval_readCyclePoly (by omega) ![2, 1, 1] 4
      (fun r ↦ by fin_cases r <;> decide), eval_readCyclePoly, inf'_vec_three_211]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Fin.prod_univ_three, eval_readCycleVPoly_zero, eval_readCycleVPoly_natCast_succ]
    norm_num [descPochhammer_zero, eval_descPochhammer_one, eval_descPochhammer_two, Nat.choose]
  exact_mod_cast hq

theorem readCycleNoFact_cycleGraph_three_211_ne :
    readCycleNoFact (by omega) ![2, 1, 1] 4 ≠ 12 := by
  rw [readCycleNoFact_def, inf'_vec_three_211]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Fin.prod_univ_three, eval_readCycleVPoly_zero, eval_readCycleVPoly_natCast_succ]
  norm_num [descPochhammer_zero, eval_descPochhammer_one, eval_descPochhammer_two,
    eval_descPochhammer_three, Nat.choose]

end CycleCounterexamples

end Papers.arxiv_2507_20847
