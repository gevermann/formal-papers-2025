module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Umans, Siki Wang, "A number-theoretic
   conjecture implying faster algorithms for polynomial factorization and integer
   factorization", arXiv:2511.10851, https://arxiv.org/abs/2511.10851. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10851.BalancedGrouping
public import Papers.arxiv_2511_10851.SmoothRecurrence

import Mathlib.NumberTheory.Chebyshev

/-!
# Algorithm 1 Algebraic Core and Small-`|R|` Primitives (Section 4.2)

This module formalizes the first part of Section 4.2 of Chris Umans and Siki Wang,
`arXiv:2511.10851`, proved under standard Lean axioms:

1. **Algorithm 1**: the `|R| = 1` base-case counterexample
   `euclid_base_case_card_one_counterexample` (`w = X * (X ^ 2 + X + 1)` over `ZMod 2` with
   `R = [2]`), together with the exact algebraic characterization `alg1W1_eq_distinctDegreeFactor`
   and pigeonhole splitting theorem `alg1_pigeonhole_split`.
2. **Balanced integer product & small-`|R|` worklist primitives**: `balancedNatProdProg`,
   `smallRPushNodeExpr`, `smallRInnerStepExpr`, and `smallRInner_spec` supporting Lemma 4.6
   (`SmallRDDF.lean`) and Theorem 4.8 (`RandomizedDDF.lean`).
-/

noncomputable section

public section

namespace Papers.arxiv_2511_10851

universe u v

open Polynomial
open scoped BigOperators

/-! ### Helper lemmas for structured algebraic expressions and arithmetic bounds -/

section AlgSimp

variable {R : Type u} [Field R] (mc : ℕ → ℕ → ℕ)
local notation "Sem" => Computability.ValTy.Sem R

private lemma aux_evalExpr_boolNot (b : ULift.{u} Bool) :
    Computability.evalExpr R (.boolNot b) = ULift.up (!b.down) := by rfl
private lemma aux_evalExpr_listAppend {a} (xs ys : List (Sem a)) :
    Computability.evalExpr R (.listAppend xs ys) = xs ++ ys := by rfl
private lemma aux_evalExpr_listEraseIdx {a} (xs : List (Sem a)) (i : ULift.{u} ℕ) :
    Computability.evalExpr R (.listEraseIdx xs i) = xs.eraseIdx i.down := by rfl
private lemma aux_evalExpr_natGcd (a b : ULift.{u} ℕ) :
    Computability.evalExpr R (.natGcd a b) = ULift.up (Nat.gcd a.down b.down) := by rfl
private lemma aux_evalExpr_polyZero : Computability.evalExpr R .polyZero = (0 : R[X]) := by rfl
private lemma aux_evalExpr_polyAdd (p q : R[X]) :
    Computability.evalExpr R (.polyAdd p q) = p + q := by rfl
private lemma aux_bitCostExpr_boolNot (b : ULift.{u} Bool) :
    Computability.bitCostExpr R mc (.boolNot b) = 1 := by rfl
private lemma aux_bitCostExpr_listAppend {a} (xs ys : List (Sem a)) :
    Computability.bitCostExpr R mc (.listAppend xs ys) = xs.length + ys.length + 1 := by rfl
private lemma aux_bitCostExpr_listEraseIdx {a} (xs : List (Sem a)) (i : ULift.{u} ℕ) :
    Computability.bitCostExpr R mc (.listEraseIdx xs i) = xs.length + 1 := by rfl
private lemma aux_bitCostExpr_natGcd (a b : ULift.{u} ℕ) :
    Computability.bitCostExpr R mc (.natGcd a b) =
      Computability.fastIntOpCost a.down b.down := by rfl
private lemma aux_bitCostExpr_polyZero :
    Computability.bitCostExpr R mc .polyZero = Computability.bitLen (Nat.card R) := by rfl
private lemma aux_bitCostExpr_polyAdd (p q : R[X]) :
    Computability.bitCostExpr R mc (.polyAdd p q) =
      max (Computability.degSize p) (Computability.degSize q) *
        Computability.bitLen (Nat.card R) := by rfl

end AlgSimp

section ArithHelpers

private lemma natIterVal_succ_eq {α : Type*} (n : ℕ) (init : α) (f : ℕ → α → α) :
    Computability.natIterVal (n + 1) init f = f n (Computability.natIterVal n init f) := by rfl

private lemma natIterVal_step_comm {α : Type*} (f : α → α) :
    ∀ (n : ℕ) (init : α),
      Computability.natIterVal (n + 1) init (fun _ ↦ f) =
        Computability.natIterVal n (f init) (fun _ ↦ f)
  | 0, _ => rfl
  | n + 1, init => by rw [natIterVal_succ_eq, natIterVal_step_comm f n init]; rfl

lemma natIter_invariant_sum_cost {R : Type u} [Field R] (mc : ℕ → ℕ → ℕ)
    {s : Computability.ValTy} (n : ℕ) (stepC : ℕ → ℕ) (init : Computability.ValTy.Sem R s)
    (step : ULift.{u} ℕ → Computability.ValTy.Sem R s →
      Computability.AlgExpr (Computability.ValTy.Sem R) s)
    (P : ℕ → Computability.ValTy.Sem R s → Prop) (hinit : P 0 init)
    (hstep : ∀ k < n, ∀ acc, P k acc →
      P (k + 1) (Computability.evalExpr R (step (ULift.up k) acc)) ∧
        Computability.bitCostExpr R mc (step (ULift.up k) acc) ≤ stepC k) :
    P n (Computability.evalExpr R (.natIter (ULift.up n) init step)) ∧
      Computability.bitCostExpr R mc (.natIter (ULift.up n) init step) ≤
        1 + ∑ k ∈ Finset.range n, (1 + stepC k) := by
  induction n with
  | zero => rw [evalExpr_natIter, bitCostExpr_natIter, natIterCost_zero]; simpa using hinit
  | succ n ih =>
    obtain ⟨hp, hc⟩ := ih fun k hk ↦ hstep k (Nat.lt_succ_of_lt hk)
    rw [evalExpr_natIter] at hp ⊢
    change P n (Computability.natIterVal n init _) at hp
    change P (n + 1) (Computability.natIterVal (n + 1) init _) ∧ _
    rw [natIterVal_succ_eq]
    rw [bitCostExpr_natIter] at hc ⊢
    change Computability.natIterCost n init _ _ ≤ _ at hc
    change _ ∧ Computability.natIterCost (n + 1) init _ _ ≤ _
    rw [natIterCost_succ, Finset.sum_range_succ]
    obtain ⟨hp', hc'⟩ := hstep n (Nat.lt_succ_self n) _ hp
    exact ⟨hp', by omega⟩

lemma listFoldl_invariant_sum_cost {R : Type u} [Field R] (mc : ℕ → ℕ → ℕ)
    {a s : Computability.ValTy} (xs : List (Computability.ValTy.Sem R a))
    (stepC : Computability.ValTy.Sem R a → ℕ) (init : Computability.ValTy.Sem R s)
    (step : Computability.ValTy.Sem R s → Computability.ValTy.Sem R a →
      Computability.AlgExpr (Computability.ValTy.Sem R) s)
    (P : Computability.ValTy.Sem R s → Prop) (hinit : P init)
    (hstep : ∀ x ∈ xs, ∀ acc, P acc →
      P (Computability.evalExpr R (step acc x)) ∧
        Computability.bitCostExpr R mc (step acc x) ≤ stepC x) :
    P (Computability.evalExpr R (.listFoldl xs init step)) ∧
      Computability.bitCostExpr R mc (.listFoldl xs init step) ≤
        1 + (xs.map fun x ↦ 1 + stepC x).sum := by
  induction xs generalizing init with
  | nil => rw [evalExpr_listFoldl, bitCostExpr_listFoldl, listFoldlCost_nil]; simpa using hinit
  | cons x tl ih =>
    obtain ⟨hp, hc⟩ := hstep x List.mem_cons_self init hinit
    obtain ⟨hp', hc'⟩ := ih _ hp fun y hy ↦ hstep y (List.mem_cons_of_mem x hy)
    rw [evalExpr_listFoldl] at hp'
    rw [evalExpr_listFoldl, List.foldl_cons]
    rw [bitCostExpr_listFoldl, listFoldlCost_cons, List.map_cons, List.sum_cons]
    rw [bitCostExpr_listFoldl] at hc'
    exact ⟨hp', by omega⟩

lemma bitLen_add_le (a b : ℕ) :
    Computability.bitLen (a + b) ≤ Computability.bitLen a + Computability.bitLen b := by
  refine bitLen_le_of_lt_two_pow (by have := Computability.bitLen_pos a; omega) ?_
  have ha := bitLen_lt_two_pow a; have hb := bitLen_lt_two_pow b
  have : 1 ≤ 2 ^ Computability.bitLen a := Nat.one_le_two_pow
  have : 1 ≤ 2 ^ Computability.bitLen b := Nat.one_le_two_pow
  rw [pow_add]; nlinarith

lemma bitLen_mul_le (a b : ℕ) :
    Computability.bitLen (a * b) ≤ Computability.bitLen a + Computability.bitLen b := by
  refine bitLen_le_of_lt_two_pow (by have := Computability.bitLen_pos a; omega) ?_
  have ha := bitLen_lt_two_pow a; have hb := bitLen_lt_two_pow b
  rw [pow_add]; nlinarith [Nat.zero_le a, Nat.zero_le b]

lemma bitLen_pow_le (a k : ℕ) :
    Computability.bitLen (a ^ k) ≤ k * Computability.bitLen a + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    have := bitLen_mul_le a (a ^ k)
    linarith [show (k + 1) * Computability.bitLen a + 1 =
      Computability.bitLen a + (k * Computability.bitLen a + 1) from by ring]

lemma fastIntOpCost_le_of_le {a b A B : ℕ} (ha : a ≤ A) (hb : b ≤ B) :
    Computability.fastIntOpCost a b ≤ Computability.fastIntOpCost A B := by
  simp only [Computability.fastIntOpCost_def]
  have hm := max_le_max (Computability.bitLen_mono ha) (Computability.bitLen_mono hb)
  exact Nat.mul_le_mul hm (Nat.pow_le_pow_left (Computability.bitLen_mono hm) 2)

private lemma fastIntOpCost_self_le {a A : ℕ} (ha : a ≤ A) :
    Computability.fastIntOpCost a a ≤ Computability.fastIntOpCost A A :=
  fastIntOpCost_le_of_le ha ha

private lemma fastIntOpCost_eq_bitLen {A : ℕ} :
    Computability.fastIntOpCost A A =
      Computability.bitLen A * (Computability.bitLen (Computability.bitLen A)) ^ 2 := by
  simp [Computability.fastIntOpCost_def]

lemma fastPolyOpCost_le_of_le {D D' q q' : ℕ} (hD : D ≤ D') (hq : q ≤ q') :
    Computability.fastPolyOpCost D q ≤ Computability.fastPolyOpCost D' q' := by
  simp only [Computability.fastPolyOpCost_def]
  exact Nat.mul_le_mul (Nat.mul_le_mul hD (Nat.pow_le_pow_left (Computability.bitLen_mono hD) 2))
    (Nat.pow_le_pow_left hq 2)

private lemma sum_nat_bitLen_le_of_pos {xs : List ℕ} (hpos : ∀ x ∈ xs, 1 ≤ x) :
    (xs.map Computability.bitLen).sum ≤ xs.length + Nat.log 2 xs.prod := by
  induction xs with
  | nil => simp
  | cons x tl ih =>
    have hx1 := hpos x List.mem_cons_self
    have htl1 : ∀ y ∈ tl, 1 ≤ y := fun y hy ↦ hpos y (List.mem_cons_of_mem x hy)
    have htlp := List.one_le_prod_of_one_le htl1
    have hlog : Nat.log 2 x + Nat.log 2 tl.prod ≤ Nat.log 2 (x * tl.prod) := by
      refine Nat.le_log_of_pow_le (by decide) ?_
      rw [pow_add]
      exact Nat.mul_le_mul (Nat.pow_log_le_self 2 (by omega)) (Nat.pow_log_le_self 2 (by omega))
    have ihtl := ih htl1
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.prod_cons,
      Computability.bitLen_def] at ihtl ⊢
    omega

private lemma two_pow_length_le_prod {xs : List ℕ} (h2 : ∀ x ∈ xs, 2 ≤ x) :
    2 ^ xs.length ≤ xs.prod := by
  induction xs with
  | nil => simp
  | cons x tl ih =>
    simp only [List.length_cons, List.prod_cons, pow_succ']
    exact Nat.mul_le_mul (h2 x List.mem_cons_self)
      (ih (fun y hy ↦ h2 y (List.mem_cons_of_mem x hy)))

private lemma rpow_add_le_of_one_le {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 1 ≤ p) :
    x ^ p + y ^ p ≤ (x + y) ^ p := by
  rcases eq_or_lt_of_le (add_nonneg hx hy) with h0 | hpos
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    simp [hx0, hy0, show p ≠ 0 by linarith]
  · have hxp := Real.rpow_le_self_of_le_one (div_nonneg hx hpos.le)
      ((div_le_one hpos).mpr (by linarith)) hp
    have hyp := Real.rpow_le_self_of_le_one (div_nonneg hy hpos.le)
      ((div_le_one hpos).mpr (by linarith)) hp
    rw [Real.div_rpow hx hpos.le] at hxp; rw [Real.div_rpow hy hpos.le] at hyp
    have : (x ^ p + y ^ p) / (x + y) ^ p ≤ 1 := by
      have : x / (x + y) + y / (x + y) = 1 := by rw [← add_div, div_self hpos.ne']
      rw [add_div]; linarith
    exact (div_le_one (Real.rpow_pos_of_pos hpos p)).mp this

private lemma list_sum_rpow_le {xs : List ℕ} {p : ℝ} (hp : 1 ≤ p) :
    (xs.map fun x ↦ (x : ℝ) ^ p).sum ≤ ((xs.sum : ℕ) : ℝ) ^ p := by
  induction xs with
  | nil => simp [show p ≠ 0 by linarith]
  | cons x tl ih =>
    simp only [List.sum_cons, Nat.cast_add]
    exact (add_le_add le_rfl ih).trans
      (rpow_add_le_of_one_le (Nat.cast_nonneg x) (Nat.cast_nonneg _) hp)

lemma harmonic_div_sum_le (d : ℕ) :
    ∑ p ∈ Finset.range (d + 1), (if 1 ≤ p then d / p else 0) ≤ d * Computability.bitLen d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have hdisj : ∀ k ∈ Finset.range (Computability.bitLen d),
        ∀ j ∈ Finset.range (Computability.bitLen d), k ≠ j →
          Disjoint (Finset.Ico (2 ^ k) (2 ^ (k + 1))) (Finset.Ico (2 ^ j) (2 ^ (j + 1))) := by
      intro k _ j _ hkj; rw [Finset.disjoint_left]; intro x hxk hxj
      simp only [Finset.mem_Ico] at hxk hxj
      rcases lt_or_gt_of_ne hkj with h | h
      · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) h; omega
      · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) h; omega
    calc
      ∑ p ∈ Finset.range (d + 1), (if 1 ≤ p then d / p else 0)
          = ∑ p ∈ (Finset.range (d + 1)).filter (1 ≤ ·), d / p := by rw [Finset.sum_filter]
      _ ≤ ∑ p ∈ (Finset.range (Computability.bitLen d)).biUnion
            (fun k ↦ Finset.Ico (2 ^ k) (2 ^ (k + 1))), d / p := by
          refine Finset.sum_le_sum_of_subset fun p hp ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion,
            Finset.mem_Ico] at hp ⊢
          refine ⟨Nat.log 2 p, ?_, Nat.pow_log_le_self 2 (by omega),
            Nat.lt_pow_succ_log_self (by decide) p⟩
          rw [Computability.bitLen_def]; exact Nat.lt_succ_of_le (Nat.log_mono_right (by omega))
      _ = ∑ k ∈ Finset.range (Computability.bitLen d),
            ∑ p ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), d / p := Finset.sum_biUnion hdisj
      _ ≤ ∑ k ∈ Finset.range (Computability.bitLen d),
            ∑ _p ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), d / 2 ^ k :=
          Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun p hp ↦
            Nat.div_le_div_left (Finset.mem_Ico.mp hp).1 (Nat.pos_of_ne_zero (by positivity))
      _ = ∑ k ∈ Finset.range (Computability.bitLen d), 2 ^ k * (d / 2 ^ k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul, pow_succ']; congr 1; omega
      _ ≤ ∑ _k ∈ Finset.range (Computability.bitLen d), d :=
          Finset.sum_le_sum fun k _ ↦ by rw [mul_comm]; exact Nat.div_mul_le_self d (2 ^ k)
      _ = d * Computability.bitLen d := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]

end ArithHelpers

/-! ### Part 1: Algorithm 1 Counterexample & Algebraic Core -/

section Algorithm1

private lemma irreducible_X_sq_add_X_add_one_zmod2 :
    Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X]) := by
  set p : (ZMod 2)[X] := X ^ 2 + X + 1
  have hm : p.Monic := by dsimp [p]; monicity!
  have hd : p.natDegree = 2 := by dsimp [p]; compute_degree!
  have hnoroot : ∀ x : ZMod 2, p.eval x ≠ 0 := by
    intro x
    dsimp [p]
    rw [Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one]
    fin_cases x <;> decide
  refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
  intro a b hab
  have ha0 : a ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hab; exact hm.ne_zero hab
  have hb0 : b ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hab; exact hm.ne_zero hab
  have hsum : a.natDegree + b.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hd]
  by_cases ha_deg : a.natDegree = 0
  · exact Or.inl (Polynomial.isUnit_iff_degree_eq_zero.mpr
      (by rw [Polynomial.degree_eq_natDegree ha0, ha_deg]; rfl))
  · by_cases hb_deg : b.natDegree = 0
    · exact Or.inr (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hb0, hb_deg]; rfl))
    · exfalso
      have ha1 : a.degree = 1 :=
        Polynomial.degree_eq_iff_natDegree_eq_of_pos zero_lt_one |>.mpr (by omega)
      obtain ⟨x, hx⟩ := Polynomial.exists_root_of_degree_eq_one ha1
      have hp0 : p.eval x = 0 := by rw [hab, Polynomial.eval_mul, hx, zero_mul]
      exact hnoroot x hp0

/-- Explicit `|R| = 1` counterexample to the Algorithm 1 base case (`\label{euclid}`, lines 3–4 /
L322 of `distinct_degree_factor.tex`): over `ZMod 2`, `w = X * (X ^ 2 + X + 1)` has all
irreducible factor degrees (`1` and `2`) dividing `P = R.prod = 2` with `R = [2]` (`R.length = 1`),
yet `w` is not a product of irreducibles of a single degree
(`distinctDegreeFactors w = [X, X ^ 2 + X + 1, 1]`). -/
theorem euclid_base_case_card_one_counterexample :
    let w : (ZMod 2)[X] := X * (X ^ 2 + X + 1)
    let P : ℕ := 2
    let R : List ℕ := [2]
    w.Monic ∧ Squarefree w ∧ w.natDegree = 3 ∧
      (∀ r ∈ R, r.Prime) ∧ R.prod = P ∧ R.length = 1 ∧
      (∀ u : (ZMod 2)[X], Irreducible u → u ∣ w → u.natDegree ∣ R.prod) ∧
      distinctDegreeFactors w = [X, X ^ 2 + X + 1, 1] ∧
      (¬ ∀ u₁ u₂ : (ZMod 2)[X], Irreducible u₁ → Irreducible u₂ → u₁ ∣ w → u₂ ∣ w →
        u₁.natDegree = u₂.natDegree) ∧
      (¬ ∃ i : Fin 3, IsDistinctDegreeFactorization w
        ((List.replicate 3 (1 : (ZMod 2)[X])).set i w)) := by
  intro w P R
  have hX_mon : (X : (ZMod 2)[X]).Monic := Polynomial.monic_X
  have hX_irr : Irreducible (X : (ZMod 2)[X]) := Polynomial.irreducible_X
  have hX_deg : (X : (ZMod 2)[X]).natDegree = 1 := Polynomial.natDegree_X
  have hq_mon : (X ^ 2 + X + 1 : (ZMod 2)[X]).Monic := by monicity!
  have hq_irr := irreducible_X_sq_add_X_add_one_zmod2
  have hq_deg : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
  have hcop : IsCoprime (X : (ZMod 2)[X]) (X ^ 2 + X + 1) := ⟨-(X + 1), 1, by ring⟩
  have hw_mon : w.Monic := hX_mon.mul hq_mon
  have hw_sq : Squarefree w :=
    squarefree_mul_iff.mpr ⟨hcop.isRelPrime, hX_irr.squarefree, hq_irr.squarefree⟩
  have hw_deg : w.natDegree = 3 := by dsimp [w]; rw [hX_mon.natDegree_mul hq_mon, hX_deg, hq_deg]
  have hR_prime : ∀ r ∈ R, r.Prime := fun r hr ↦ by
    simp only [R, List.mem_singleton] at hr; rw [hr]; decide
  have hdeg_of_ass : ∀ {u v : (ZMod 2)[X]}, Associated u v → u ≠ 0 → v ≠ 0 →
      u.natDegree = v.natDegree := fun ha hu hv ↦
    le_antisymm (Polynomial.natDegree_le_of_dvd ha.dvd hv)
      (Polynomial.natDegree_le_of_dvd ha.symm.dvd hu)
  have h_dvd_R : ∀ u : (ZMod 2)[X], Irreducible u → u ∣ w → u.natDegree ∣ R.prod := by
    intro u hu hdvd
    rcases hu.prime.dvd_mul.mp hdvd with h1 | h2
    · rw [hdeg_of_ass (hu.associated_of_dvd hX_irr h1) hu.ne_zero hX_irr.ne_zero, hX_deg]
      exact one_dvd _
    · rw [hdeg_of_ass (hu.associated_of_dvd hq_irr h2) hu.ne_zero hq_irr.ne_zero, hq_deg]
      simp [R]
  have his_ddf : IsDistinctDegreeFactorization w [X, X ^ 2 + X + 1, 1] := by
    rw [isDistinctDegreeFactorization_iff]
    refine ⟨by simp [hw_deg], fun i hi ↦ ?_, by simp [w]⟩
    simp only [List.length_cons, List.length_nil] at hi
    rcases i with _ | _ | _ | i
    · exact ⟨hX_mon, fun p hp hd ↦
        (hdeg_of_ass (hp.associated_of_dvd hX_irr hd) hp.ne_zero hX_irr.ne_zero).trans hX_deg⟩
    · exact ⟨hq_mon, fun p hp hd ↦
        (hdeg_of_ass (hp.associated_of_dvd hq_irr hd) hp.ne_zero hq_irr.ne_zero).trans hq_deg⟩
    · exact ⟨Polynomial.monic_one, fun p hp hd ↦ absurd hd hp.not_dvd_one⟩
    · omega
  have hnot_single_deg : ¬ ∀ u₁ u₂ : (ZMod 2)[X], Irreducible u₁ → Irreducible u₂ →
      u₁ ∣ w → u₂ ∣ w → u₁.natDegree = u₂.natDegree := fun hall ↦ by
    have := hall X (X ^ 2 + X + 1) hX_irr hq_irr ⟨X ^ 2 + X + 1, rfl⟩ ⟨X, mul_comm _ _⟩
    rw [hX_deg, hq_deg] at this; omega
  have hnot_single_list : ¬ ∃ i : Fin 3, IsDistinctDegreeFactorization w
      ((List.replicate 3 (1 : (ZMod 2)[X])).set i w) := by
    rintro ⟨i, hi_ddf⟩
    rw [isDistinctDegreeFactorization_iff] at hi_ddf
    have hi : i.val < ((List.replicate 3 (1 : (ZMod 2)[X])).set i w).length := by simp
    have hset : ((List.replicate 3 (1 : (ZMod 2)[X])).set i w)[i.val] = w := by simp
    have h1 := (hi_ddf.2.1 i.val hi).2 X hX_irr (by rw [hset]; exact ⟨X ^ 2 + X + 1, rfl⟩)
    have h2 := (hi_ddf.2.1 i.val hi).2 (X ^ 2 + X + 1) hq_irr
      (by rw [hset]; exact ⟨X, mul_comm _ _⟩)
    rw [hX_deg] at h1; rw [hq_deg] at h2; omega
  exact ⟨hw_mon, hw_sq, hw_deg, hR_prime, by simp [R, P], by simp [R], h_dvd_R,
    (eq_distinctDegreeFactors_of_isDistinctDegreeFactorization hw_mon hw_sq his_ddf).symm,
    hnot_single_deg, hnot_single_list⟩

/-- Algorithm 1 candidate factor `w_r(X) = monicGcd (X ^ (q ^ (P / r)) - X) w`. -/
@[expose] noncomputable def alg1Wr {F : Type u} [Field F] [Fintype F] (w : F[X]) (P r : ℕ) : F[X] :=
  Computability.monicGcd (X ^ (Fintype.card F ^ (P / r)) - X) w

theorem alg1Wr_eq {F : Type u} [Field F] [Fintype F] (w : F[X]) (P r : ℕ) :
    alg1Wr w P r = Computability.monicGcd (X ^ (Fintype.card F ^ (P / r)) - X) w := rfl

/-- Algorithm 1 top-degree factor `w₁` obtained by dividing out all proper-divisor factors
`w_r` (`r ∈ R`) from `w`. -/
@[expose] noncomputable def alg1W1 {F : Type u} [Field F] [Fintype F] (w : F[X])
    (R : List ℕ) : F[X] :=
  R.foldl (fun acc r ↦ acc /ₘ Computability.monicGcd acc (alg1Wr w R.prod r)) w

private lemma nat_dvd_list_prod_eq_or_dvd_div {R : List ℕ} (hR : ∀ r ∈ R, r.Prime)
    {m : ℕ} (_hm1 : 1 ≤ m) (hdvd : m ∣ R.prod) :
    m = R.prod ∨ ∃ r ∈ R, m ∣ R.prod / r := by
  have hprod_pos := List.one_le_prod_of_one_le fun r hr ↦ (hR r hr).one_le
  obtain ⟨k, hk⟩ := hdvd
  have hk_pos : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [mul_zero] at hk; rw [hk] at hprod_pos; exact absurd hprod_pos (by decide)
    · exact hk0
  rcases eq_or_lt_of_le hk_pos with hk1 | hk_gt
  · left; rw [hk, ← hk1, mul_one]
  · right
    obtain ⟨r, hr_prime, hr_dvd⟩ := Nat.exists_prime_and_dvd hk_gt.ne'
    have hr_prod : r ∣ R.prod := hr_dvd.trans ⟨m, by rw [hk, mul_comm]⟩
    have hr_mem : r ∈ R := by
      clear hk hk_pos hk_gt hr_dvd _hm1 hprod_pos
      induction R with
      | nil => rw [List.prod_nil] at hr_prod; exact absurd (Nat.dvd_one.mp hr_prod) hr_prime.ne_one
      | cons a tl ih =>
        rw [List.prod_cons] at hr_prod
        rcases hr_prime.dvd_mul.mp hr_prod with ha | htl
        · rw [(Nat.prime_dvd_prime_iff_eq hr_prime (hR a List.mem_cons_self)).mp ha]
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem a (ih (fun x hx ↦ hR x (List.mem_cons_of_mem a hx)) htl)
    obtain ⟨t, ht⟩ := hr_dvd
    have hmul : R.prod = r * (m * t) := by rw [hk, ht]; ring
    exact ⟨r, hr_mem, ⟨t, by rw [hmul, Nat.mul_div_right _ hr_prime.pos]⟩⟩

private lemma squarefree_divByMonic_gcd_props {F : Type u} [Field F] {acc g : F[X]}
    (hacc_mon : acc.Monic) (hacc_sq : Squarefree acc) :
    let d := Computability.monicGcd acc g
    let q := acc /ₘ d
    d.Monic ∧ q.Monic ∧ Squarefree q ∧ q ∣ acc ∧ d * q = acc ∧
      (∀ p : F[X], Irreducible p → (p ∣ q ↔ p ∣ acc ∧ ¬ (p ∣ g))) := by
  intro d q
  have hd_mon : d.Monic := Computability.monic_monicGcd (Or.inl hacc_mon.ne_zero)
  have hd_dvd : d ∣ acc := Computability.monicGcd_dvd_left acc g
  have hmul : d * q = acc := by
    have := Polynomial.modByMonic_add_div acc d
    rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hd_mon).mpr hd_dvd, zero_add] at this
  have hq_mon : q.Monic := by
    have hlc := congrArg Polynomial.leadingCoeff hmul
    rwa [Polynomial.leadingCoeff_mul, hd_mon.leadingCoeff, one_mul, hacc_mon.leadingCoeff] at hlc
  have hq_sq : Squarefree q := fun x hx ↦ hacc_sq x (hx.trans ⟨d, by rw [← hmul, mul_comm]⟩)
  have hq_dvd : q ∣ acc := ⟨d, by rw [← hmul, mul_comm]⟩
  refine ⟨hd_mon, hq_mon, hq_sq, hq_dvd, hmul, fun p hp ↦ ⟨fun hp_q ↦ ?_, fun ⟨hp_acc, hnp⟩ ↦ ?_⟩⟩
  · refine ⟨hp_q.trans hq_dvd, fun hp_g ↦ hp.not_isUnit (hacc_sq p ?_)⟩
    exact hmul ▸ mul_dvd_mul (Computability.dvd_monicGcd (hp_q.trans hq_dvd) hp_g) hp_q
  · rcases hp.prime.dvd_mul.mp (hmul.symm ▸ hp_acc) with hp_d | hp_q
    · exact absurd (hp_d.trans (Computability.monicGcd_dvd_right acc g)) hnp
    · exact hp_q

lemma alg1W1_fold_props {F : Type u} [Field F] [Fintype F] {w : F[X]}
    (hw_mon : w.Monic) (hw_sq : Squarefree w) (P : ℕ) :
    ∀ S : List ℕ,
      let res := S.foldl (fun acc r ↦ acc /ₘ Computability.monicGcd acc (alg1Wr w P r)) w
      res.Monic ∧ Squarefree res ∧ res ∣ w ∧
        (∀ p : F[X], Irreducible p →
          (p ∣ res ↔ p ∣ w ∧ ∀ r ∈ S, ¬ (p.natDegree ∣ P / r))) := by
  have hinv : ∀ (S : List ℕ) (acc : F[X]), acc.Monic → Squarefree acc → acc ∣ w →
      let res := S.foldl (fun a r ↦ a /ₘ Computability.monicGcd a (alg1Wr w P r)) acc
      res.Monic ∧ Squarefree res ∧ res ∣ w ∧
        (∀ p : F[X], Irreducible p →
          (p ∣ res ↔ p ∣ acc ∧ ∀ r ∈ S, ¬ (p.natDegree ∣ P / r))) := by
    intro S; induction S with
    | nil =>
      intro acc hm hsq hdvd
      exact ⟨hm, hsq, hdvd, fun _ _ ↦ ⟨fun hp ↦ ⟨hp, fun _ hr ↦ nomatch hr⟩, fun ⟨hp, _⟩ ↦ hp⟩⟩
    | cons r tl ih =>
      intro acc hm hsq hdvd
      simp only [List.foldl_cons]
      obtain ⟨_, hq_mon, hq_sq, hq_dvd, _, hq_irr⟩ :=
        squarefree_divByMonic_gcd_props (g := alg1Wr w P r) hm hsq
      obtain ⟨rm, rsq, rdvd, rirr⟩ := ih _ hq_mon hq_sq (hq_dvd.trans hdvd)
      refine ⟨rm, rsq, rdvd, fun p hp ↦ ?_⟩
      rw [rirr p hp, hq_irr p hp]
      have hwr_iff : p ∣ alg1Wr w P r ↔ p ∣ w ∧ p.natDegree ∣ P / r := by
        dsimp only [alg1Wr]
        rw [monicGcd_X_pow_card_pow_sub_X hw_mon hw_sq (P / r),
          irreducible_dvd_dvdDegFactor_iff hw_mon.ne_zero hp]
      constructor
      · rintro ⟨⟨hp_acc, hnp⟩, htl⟩
        refine ⟨hp_acc, fun x hx ↦ ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxt
        · exact fun hd ↦ hnp (hwr_iff.mpr ⟨hp_acc.trans hdvd, hd⟩)
        · exact htl x hxt
      · rintro ⟨hp_acc, hall⟩
        exact ⟨⟨hp_acc, fun hp_wr ↦ hall r List.mem_cons_self (hwr_iff.mp hp_wr).2⟩,
          fun x hx ↦ hall x (List.mem_cons_of_mem r hx)⟩
  exact fun S ↦ hinv S w hw_mon hw_sq dvd_rfl

/-- Algorithm 1 (`\label{euclid}`, lines 7–11) computes `w₁ = distinctDegreeFactor w R.prod`. -/
theorem alg1W1_eq_distinctDegreeFactor {F : Type u} [Field F] [Fintype F] {w : F[X]}
    (hw_mon : w.Monic) (hw_sq : Squarefree w) {R : List ℕ} (hR : ∀ r ∈ R, r.Prime)
    (hw_dvd : ∀ u : F[X], Irreducible u → u ∣ w → u.natDegree ∣ R.prod) :
    alg1W1 w R = distinctDegreeFactor w R.prod := by
  obtain ⟨h1_mon, h1_sq, _, h1_irr⟩ := alg1W1_fold_props hw_mon hw_sq R.prod R
  refine eq_of_monic_of_squarefree_of_irreducible_dvd_iff h1_mon
    (monic_distinctDegreeFactor w R.prod) h1_sq (squarefree_distinctDegreeFactor w R.prod)
    fun p _ hp ↦ ?_
  dsimp only [alg1W1]
  rw [h1_irr p hp, irreducible_dvd_distinctDegreeFactor_iff hw_mon.ne_zero hp]
  constructor
  · rintro ⟨hp_w, hnot⟩
    refine ⟨hp_w, ?_⟩
    rcases nat_dvd_list_prod_eq_or_dvd_div hR hp.natDegree_pos (hw_dvd p hp hp_w) with
      heq | ⟨r, hr, hd⟩
    · exact heq
    · exact absurd hd (hnot r hr)
  · rintro ⟨hp_w, hdeg⟩
    refine ⟨hp_w, fun r hr hd ↦ ?_⟩
    rw [hdeg] at hd
    have hprod_pos := List.one_le_prod_of_one_le fun x hx ↦ (hR x hx).one_le
    have hr2 := (hR r hr).two_le
    have hlt := Nat.div_lt_self hprod_pos hr2
    have hle := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hprod_pos ⟨R.prod / r,
      (Nat.mul_div_cancel' (List.dvd_prod hr)).symm⟩) (by omega)) hd
    omega

private lemma exists_max_natDegree {F : Type u} [Semiring F] (cands : List F[X]) (hc : cands ≠ []) :
    ∃ w' ∈ cands, ∀ u ∈ cands, u.natDegree ≤ w'.natDegree := by
  induction cands with
  | nil => contradiction
  | cons a tl ih =>
    cases tl with
    | nil => exact ⟨a, List.mem_cons_self, fun u hu ↦ by rw [List.mem_singleton.mp hu]⟩
    | cons b tl2 =>
      obtain ⟨m, hm, hm_max⟩ := ih (List.cons_ne_nil b tl2)
      by_cases hma : m.natDegree ≤ a.natDegree
      · exact ⟨a, List.mem_cons_self, fun u hu ↦ by
          rcases List.mem_cons.mp hu with rfl | hu; exacts [le_rfl, (hm_max u hu).trans hma]⟩
      · exact ⟨m, List.mem_cons_of_mem a hm, fun u hu ↦ by
          rcases List.mem_cons.mp hu with rfl | hu; exacts [by omega, hm_max u hu]⟩

private lemma sum_natDegree_le_mul_max {F : Type u} [Semiring F] (cands : List F[X]) (w' : F[X])
    (h : ∀ u ∈ cands, u.natDegree ≤ w'.natDegree) :
    (cands.map Polynomial.natDegree).sum ≤ cands.length * w'.natDegree := by
  induction cands with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := h a List.mem_cons_self
    have := ih (fun u hu ↦ h u (List.mem_cons_of_mem a hu))
    nlinarith

/-- Algorithm 1 pigeonhole degree bound (`\label{euclid}`, L326–327): `w` divides
`w₁ * ∏_{r ∈ R} w_r`, so the maximum-degree candidate among `w₁ :: R.map (alg1Wr w R.prod)` has
degree at least `w.natDegree / (R.length + 1)`. -/
theorem alg1_pigeonhole_split {F : Type u} [Field F] [Fintype F] {w : F[X]}
    (hw_mon : w.Monic) (hw_sq : Squarefree w) (hw_deg : 1 ≤ w.natDegree)
    {R : List ℕ} (hR : ∀ r ∈ R, r.Prime)
    (hw_dvd : ∀ u : F[X], Irreducible u → u ∣ w → u.natDegree ∣ R.prod) :
    w ∣ alg1W1 w R * (R.map (alg1Wr w R.prod)).prod ∧
      w.natDegree ≤ (alg1W1 w R).natDegree +
        (R.map (fun r ↦ (alg1Wr w R.prod r).natDegree)).sum ∧
      (∀ w' ∈ alg1W1 w R :: R.map (alg1Wr w R.prod), w'.Monic ∧ Squarefree w' ∧ w' ∣ w) ∧
      ∃ w' ∈ alg1W1 w R :: R.map (alg1Wr w R.prod),
        1 ≤ w'.natDegree ∧ w.natDegree ≤ (R.length + 1) * w'.natDegree := by
  have h1_eq := alg1W1_eq_distinctDegreeFactor hw_mon hw_sq hR hw_dvd
  have hcand_props : ∀ w' ∈ alg1W1 w R :: R.map (alg1Wr w R.prod),
      w'.Monic ∧ Squarefree w' ∧ w' ∣ w := by
    intro w' hw'
    rcases List.mem_cons.mp hw' with rfl | hmem
    · exact ⟨h1_eq ▸ monic_distinctDegreeFactor w R.prod,
        h1_eq ▸ squarefree_distinctDegreeFactor w R.prod,
        h1_eq ▸ dvd_of_distinctDegreeFactor w R.prod⟩
    · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hmem
      dsimp only [alg1Wr]
      rw [monicGcd_X_pow_card_pow_sub_X hw_mon hw_sq (R.prod / r)]
      exact ⟨monic_dvdDegFactor w _, squarefree_dvdDegFactor w _, dvdDegFactor_dvd w _⟩
  have hdvd_prod : w ∣ alg1W1 w R * (R.map (alg1Wr w R.prod)).prod := by
    conv_lhs => rw [← prod_monicIrreducibleDivisors hw_mon hw_sq]
    refine Finset.prod_dvd_of_coprime ?_ fun p hp ↦ ?_
    · intro p hp q hq hpq
      have hpm := mem_monicIrreducibleDivisors_iff.mp hp
      have hqm := mem_monicIrreducibleDivisors_iff.mp hq
      exact hpm.2.1.coprime_iff_not_dvd.mpr fun hd ↦ hpq
        (Polynomial.eq_of_monic_of_associated hpm.2.2.1 hqm.2.2.1
          (hpm.2.1.associated_of_dvd hqm.2.1 hd))
    · obtain ⟨_, hp_irr, _, hp_dvd⟩ := mem_monicIrreducibleDivisors_iff.mp hp
      rcases nat_dvd_list_prod_eq_or_dvd_div hR hp_irr.natDegree_pos (hw_dvd p hp_irr hp_dvd) with
        heq | ⟨r, hr, hd⟩
      · refine dvd_mul_of_dvd_left ?_ _
        rw [h1_eq, irreducible_dvd_distinctDegreeFactor_iff hw_mon.ne_zero hp_irr]
        exact ⟨hp_dvd, heq⟩
      · refine dvd_mul_of_dvd_right ?_ _
        refine dvd_trans ?_ (List.dvd_prod (List.mem_map_of_mem hr))
        dsimp only [alg1Wr]
        rw [monicGcd_X_pow_card_pow_sub_X hw_mon hw_sq (R.prod / r),
          irreducible_dvd_dvdDegFactor_iff hw_mon.ne_zero hp_irr]
        exact ⟨hp_dvd, hd⟩
  have hprod_mon : (alg1W1 w R * (R.map (alg1Wr w R.prod)).prod).Monic :=
    (hcand_props _ List.mem_cons_self).1.mul
      (natDegree_list_prod_of_monic fun p hp ↦ (hcand_props p (List.mem_cons_of_mem _ hp)).1).1
  have hdeg_sum : w.natDegree ≤ (alg1W1 w R).natDegree +
      (R.map (fun r ↦ (alg1Wr w R.prod r).natDegree)).sum := by
    have hle := Polynomial.natDegree_le_of_dvd hdvd_prod hprod_mon.ne_zero
    have hrm := natDegree_list_prod_of_monic
      fun p hp ↦ (hcand_props p (List.mem_cons_of_mem _ hp)).1
    rwa [(hcand_props _ List.mem_cons_self).1.natDegree_mul hrm.1, hrm.2, List.map_map] at hle
  set cands := alg1W1 w R :: R.map (alg1Wr w R.prod)
  obtain ⟨w', hw'_mem, hw'_max⟩ := exists_max_natDegree cands (List.cons_ne_nil _ _)
  have hsum_le : (alg1W1 w R).natDegree +
      (R.map (fun r ↦ (alg1Wr w R.prod r).natDegree)).sum ≤ (R.length + 1) * w'.natDegree := by
    have := sum_natDegree_le_mul_max cands w' hw'_max
    simpa [cands, Function.comp_def] using this
  have hw'_deg_le := hdeg_sum.trans hsum_le
  have hw'_pos : 1 ≤ w'.natDegree := by
    by_contra h0; have hz : w'.natDegree = 0 := by omega
    rw [hz, mul_zero] at hw'_deg_le; omega
  exact ⟨hdvd_prod, hdeg_sum, hcand_props, w', hw'_mem, hw'_pos, hw'_deg_le⟩

end Algorithm1

/-! ### Part 2: `ddfSmallRProg` and Lemma 4.6 -/

section SmallRDDF

private lemma list_take_add_two (ys : List ℕ) (n : ℕ) :
    (ys.take (n + 2)).prod = (ys.take n).prod * ys.getD n 1 * ys.getD (n + 1) 1 := by
  induction n generalizing ys with
  | zero => cases ys with | nil => simp | cons a tl => cases tl <;> simp
  | succ n ih =>
    cases ys with
    | nil => simp
    | cons a tl =>
      simp only [List.take_succ_cons, List.prod_cons, List.getD_eq_getElem?_getD,
        List.getElem?_cons_succ]
      rw [ih tl]; simp only [List.getD_eq_getElem?_getD]; ring

private lemma sum_range_pair_bitLen (ys : List ℕ) :
    ∑ i ∈ Finset.range ((ys.length + 1) / 2),
      (Computability.bitLen (ys.getD (2 * i) 1) +
        Computability.bitLen (ys.getD (2 * i + 1) 1)) ≤
      (ys.map Computability.bitLen).sum + 1 := by
  induction ys using List.twoStepInduction with
  | nil => simp
  | singleton a => simp [show Computability.bitLen 1 = 1 by decide]
  | cons_cons a b tl ih =>
    have hlen : ((a :: b :: tl).length + 1) / 2 = (tl.length + 1) / 2 + 1 := by
      simp only [List.length_cons]; omega
    rw [hlen, Finset.sum_range_succ']
    have h0 : (a :: b :: tl).getD 0 1 = a ∧ (a :: b :: tl).getD 1 1 = b := by simp
    have hsh : ∀ i, (a :: b :: tl).getD (2 * (i + 1)) 1 = tl.getD (2 * i) 1 ∧
        (a :: b :: tl).getD (2 * (i + 1) + 1) 1 = tl.getD (2 * i + 1) 1 := fun i ↦ by
      simp [List.getD_eq_getElem?_getD, show 2 * (i + 1) = 2 * i + 2 from by ring,
        show 2 * i + 2 + 1 = (2 * i + 1) + 2 from by ring]
    simp only [mul_zero, zero_add, h0.1, h0.2, hsh, List.map_cons, List.sum_cons]
    omega

private def pairMulStep (ys : List ℕ) (i : ℕ) (acc : List ℕ) : List ℕ :=
  (ys.getD (2 * i) 1 * ys.getD (2 * i + 1) 1) :: acc

private def pairMulNatStep (ys : List ℕ) : List ℕ :=
  Computability.natIterVal ((ys.length + 1) / 2) [] (pairMulStep ys)

private lemma pairMulNatStep_props (ys : List ℕ) (hpos : ∀ y ∈ ys, 1 ≤ y) :
    (pairMulNatStep ys).prod = ys.prod ∧ (pairMulNatStep ys).length = (ys.length + 1) / 2 ∧
      (∀ z ∈ pairMulNatStep ys, 1 ≤ z) := by
  have hget : ∀ m, 1 ≤ ys.getD m 1 := fun m ↦ by
    rw [List.getD_eq_getElem?_getD]
    rcases lt_or_ge m ys.length with hm | hm
    · rw [List.getElem?_eq_getElem hm]; exact hpos _ (List.getElem_mem hm)
    · rw [List.getElem?_eq_none hm]; decide
  have hinv : ∀ k, (Computability.natIterVal k [] (pairMulStep ys)).prod = (ys.take (2 * k)).prod ∧
      (Computability.natIterVal k [] (pairMulStep ys)).length = k ∧
      (∀ z ∈ Computability.natIterVal k [] (pairMulStep ys), 1 ≤ z) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨hp, hl, hz⟩ := ih
      rw [natIterVal_succ_eq]; dsimp only [pairMulStep]
      refine ⟨?_, by simp [hl], fun z hzm ↦ (List.mem_cons.mp hzm).elim
        (fun h ↦ h ▸ Nat.mul_pos (hget _) (hget _)) (hz z)⟩
      rw [List.prod_cons, mul_comm, hp, show 2 * (k + 1) = 2 * k + 2 from by ring,
        list_take_add_two]
      ring
  obtain ⟨hp, hl, hz⟩ := hinv ((ys.length + 1) / 2)
  exact ⟨hp.trans (by rw [List.take_of_length_le (by omega)]), hl, hz⟩

private def pairMulNatStepProg : Computability.AlgProg.{u} (.list .nat) (.list .nat) where
  expr ys :=
    .letBind (.listLength ys) fun len ↦ .letBind (.natLit 1) fun one ↦
    .letBind (.natAdd len one) fun len1 ↦ .letBind (.natLit 2) fun two ↦
    .letBind (.natDiv len1 two) fun m ↦ .letBind .nil fun emptyL ↦
    .natIter m emptyL fun i acc ↦
      .letBind (.natMul two i) fun j0 ↦ .letBind (.natAdd j0 one) fun j1 ↦
      .letBind (.listGetD ys j0 one) fun a ↦ .letBind (.listGetD ys j1 one) fun b ↦
      .letBind (.natMul a b) fun ab ↦ .cons ab acc

/-- Balanced binary product tree for a list of natural numbers (`Õ(xs.length + bitLen xs.prod)`). -/
def balancedNatProdProg : Computability.AlgProg.{u} (.list .nat) .nat where
  expr xs :=
    .letBind (.listLength xs) fun len ↦ .letBind (.natClog2 len) fun rounds ↦
    .letBind (.natIter rounds xs fun _ cur ↦ pairMulNatStepProg.expr cur) fun finalL ↦
    .letBind (.natLit 0) fun zero ↦ .letBind (.natLit 1) fun one ↦ .listGetD finalL zero one

private lemma pairMulNatStepProg_spec {F : Type u} [Field F] (mc : ℕ → ℕ → ℕ)
    (ys : List ℕ) (hpos : ∀ y ∈ ys, 1 ≤ y) {P : ℕ} (hP : ys.prod ≤ P) :
    pairMulNatStepProg.eval F ys = pairMulNatStep ys ∧
      pairMulNatStepProg.bitCost F mc ys ≤
        40 * (ys.length + Computability.bitLen (P + 2) + 1) *
          (Computability.bitLen (ys.length + 2)) ^ 2 *
          (Computability.bitLen (Computability.bitLen (P + 2))) ^ 2 := by
  set L := Computability.bitLen (ys.length + 2)
  set B := Computability.bitLen (Computability.bitLen (P + 2))
  set m := (ys.length + 1) / 2
  have hto : Computability.AlgType.toSem (R := F) (t := .list .nat) ys = ys.map ULift.up := by rfl
  have hlen_ys : (ys.map (ULift.up : ℕ → ULift.{u} ℕ)).length = ys.length := List.length_map _
  have hsymm : ∀ xs : List ℕ,
      (Computability.AlgType.toSem (R := F) (t := .list .nat)).symm (xs.map ULift.up) = xs := by
    intro xs; rw [Computability.AlgType.toSem_list, Computability.listMapEquiv_symm_apply]
    simp [Function.comp_def]
  have hget : ∀ idx, ((ys.map (ULift.up : ℕ → ULift.{u} ℕ)).getD idx (ULift.up 1)).down =
      ys.getD idx 1 := fun idx ↦ by simp [List.getD_eq_getElem?_getD, List.getElem?_map]
  have hget_le : ∀ idx, ys.getD idx 1 ≤ P := fun idx ↦ by
    rw [List.getD_eq_getElem?_getD]
    rcases lt_or_ge idx ys.length with h | h
    · rw [List.getElem?_eq_getElem h]
      exact (Nat.le_of_dvd (List.one_le_prod_of_one_le hpos)
        (List.dvd_prod (List.getElem_mem h))).trans hP
    · rw [List.getElem?_eq_none h]; exact (List.one_le_prod_of_one_le hpos).trans hP
  let hstepC : ℕ → ℕ := fun i ↦
    8 + 5 * L ^ 2 + (Computability.bitLen (ys.getD (2 * i) 1) +
      Computability.bitLen (ys.getD (2 * i + 1) 1)) * B ^ 2
  have hit := natIter_invariant_sum_cost (R := F) mc m hstepC ([] : List (ULift.{u} ℕ))
    (fun i acc ↦ .letBind (.natMul (ULift.up 2) i) fun j0 ↦
      .letBind (.natAdd j0 (ULift.up 1)) fun j1 ↦
      .letBind (.listGetD (ys.map ULift.up) j0 (ULift.up 1)) fun a ↦
      .letBind (.listGetD (ys.map ULift.up) j1 (ULift.up 1)) fun b ↦
      .letBind (.natMul a b) fun ab ↦ .cons ab acc)
    (fun k acc ↦ acc = (Computability.natIterVal k [] (pairMulStep ys)).map ULift.up) rfl
    (fun k hk acc hacc ↦ by
      subst hacc
      have hev : Computability.evalExpr F (.letBind (.natMul (ULift.up 2) (ULift.up k)) fun j0 ↦
          .letBind (.natAdd j0 (ULift.up 1)) fun j1 ↦
          .letBind (.listGetD (ys.map ULift.up) j0 (ULift.up 1)) fun a ↦
          .letBind (.listGetD (ys.map ULift.up) j1 (ULift.up 1)) fun b ↦
          .letBind (.natMul a b) fun ab ↦
            .cons ab ((Computability.natIterVal k [] (pairMulStep ys)).map ULift.up)) =
          (Computability.natIterVal (k + 1) [] (pairMulStep ys)).map ULift.up := by
        simp only [evalExpr_letBind, evalExpr_natMul, evalExpr_natAdd, evalExpr_listGetD,
          evalExpr_cons, hget, natIterVal_succ_eq, pairMulStep, List.map_cons]
      refine ⟨hev, ?_⟩
      simp only [bitCostExpr_letBind, bitCostExpr_natMul, bitCostExpr_natAdd, bitCostExpr_listGetD,
        bitCostExpr_cons, evalExpr_natMul, evalExpr_natAdd, evalExpr_listGetD, hget]
      have hfi1 : Computability.fastIntOpCost 2 k ≤ 4 * L ^ 2 := by
        rw [Computability.fastIntOpCost_def]
        have hm : max (Computability.bitLen 2) (Computability.bitLen k) ≤ L :=
          max_le (Computability.bitLen_mono (by omega)) (Computability.bitLen_mono (by omega))
        calc max (Computability.bitLen 2) (Computability.bitLen k) *
              (Computability.bitLen (max (Computability.bitLen 2) (Computability.bitLen k))) ^ 2
            ≤ L * (Computability.bitLen L) ^ 2 :=
              Nat.mul_le_mul hm (Nat.pow_le_pow_left (Computability.bitLen_mono hm) 2)
          _ ≤ L * (4 * L) :=
              Nat.mul_le_mul_left L (sq_bitLen_le_four_mul (Computability.bitLen_pos _))
          _ = 4 * L ^ 2 := by ring
      have hbl2 : Computability.bitLen (2 * k) ≤ L := Computability.bitLen_mono (by omega)
      have hbl1 : Computability.bitLen 1 = 1 := by decide
      have hL1 : 1 ≤ L := Computability.bitLen_pos _
      have hL_sq : L ≤ L ^ 2 := Nat.le_self_pow (by decide) L
      have hfi2 : Computability.fastIntOpCost (ys.getD (2 * k) 1) (ys.getD (2 * k + 1) 1) ≤
          (Computability.bitLen (ys.getD (2 * k) 1) +
            Computability.bitLen (ys.getD (2 * k + 1) 1)) * B ^ 2 := by
        rw [Computability.fastIntOpCost_def]
        have hm : max (Computability.bitLen (ys.getD (2 * k) 1))
            (Computability.bitLen (ys.getD (2 * k + 1) 1)) ≤ Computability.bitLen (P + 2) :=
          max_le (Computability.bitLen_mono ((hget_le _).trans (by omega)))
            (Computability.bitLen_mono ((hget_le _).trans (by omega)))
        exact Nat.mul_le_mul (max_le (by omega) (by omega))
          (Nat.pow_le_pow_left (Computability.bitLen_mono hm) 2)
      have hmax : max (Computability.bitLen (2 * k)) (Computability.bitLen 1) ≤ L ^ 2 :=
        (max_le hbl2 (by omega)).trans hL_sq
      dsimp only [hstepC]; linarith only [hfi1, hfi2, hmax])
  refine ⟨?_, ?_⟩
  · rw [algProg_eval_eq, hto]; dsimp only [pairMulNatStepProg]
    simp only [evalExpr_letBind, evalExpr_listLength, hlen_ys, evalExpr_natLit, evalExpr_natAdd,
      evalExpr_natDiv, evalExpr_nil]
    dsimp only [m] at hit; dsimp only [pairMulNatStep]
    rw [← hsymm (Computability.natIterVal ((ys.length + 1) / 2) [] (pairMulStep ys))]
    congr 1; exact hit.1
  rw [algProg_bitCost_eq, hto]; dsimp only [pairMulNatStepProg]
  simp only [bitCostExpr_letBind, bitCostExpr_listLength, evalExpr_listLength, hlen_ys,
    bitCostExpr_natLit, evalExpr_natLit, bitCostExpr_natAdd, evalExpr_natAdd, bitCostExpr_natDiv,
    evalExpr_natDiv, bitCostExpr_nil, evalExpr_nil]
  have hsum := (sum_range_pair_bitLen ys).trans
    (Nat.add_le_add_right (sum_nat_bitLen_le_of_pos hpos) 1)
  have hlogP : Nat.log 2 ys.prod ≤ Computability.bitLen (P + 2) := by
    rw [Computability.bitLen_def]; exact (Nat.log_mono_right (by omega)).trans (Nat.le_succ _)
  set PB := Computability.bitLen (P + 2)
  have hit_c : ∑ k ∈ Finset.range m, (1 + hstepC k) ≤
      m * (9 + 5 * L ^ 2) + (ys.length + PB + 1) * B ^ 2 := by
    rw [show ∑ k ∈ Finset.range m, (1 + hstepC k) = m * (9 + 5 * L ^ 2) +
        (∑ x ∈ Finset.range m, (Computability.bitLen (ys.getD (2 * x) 1) +
          Computability.bitLen (ys.getD (2 * x + 1) 1))) * B ^ 2 by
      simp only [hstepC, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        smul_eq_mul, ← Finset.sum_mul]; ring]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by dsimp only [m]; omega)) _
  have hfi1 : Computability.fastIntOpCost ys.length ys.length ≤ 16 * (2 * ys.length + 1) :=
    (fastIntOpCost_le_linear _ _).trans_eq (by ring)
  have hfi2 : Computability.fastIntOpCost (ys.length + 1) 2 ≤ 16 * (ys.length + 4) :=
    fastIntOpCost_le_linear _ _
  have hm_le : m ≤ ys.length + 1 := by dsimp only [m]; omega
  have hL2 : 2 ≤ L :=
    (by decide : Computability.bitLen 2 = 2) ▸ Computability.bitLen_mono (by omega)
  have hL2_sq : 4 ≤ L ^ 2 := Nat.pow_le_pow_left hL2 2
  have hB1 : 1 ≤ B ^ 2 := Nat.one_le_pow 2 B (Computability.bitLen_pos _)
  have hbl0 : Computability.bitLen 1 = 1 ∧ Computability.bitLen 2 = 2 := by decide
  have hlen_bl : Computability.bitLen ys.length ≤ L := Computability.bitLen_mono (by omega)
  set Z := (ys.length + PB + 1) * L ^ 2 * B ^ 2
  have hZ_eq : 40 * (ys.length + PB + 1) * L ^ 2 * B ^ 2 = 40 * Z := by dsimp only [Z]; ring
  have hZ1 : 4 ≤ Z := by
    have : 1 ≤ ys.length + PB + 1 := by omega
    calc 4 = 1 * 4 * 1 := by norm_num
      _ ≤ (ys.length + PB + 1) * L ^ 2 * B ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul this hL2_sq) hB1
  have h1 : m * (9 + 5 * L ^ 2) ≤ 8 * Z := by
    have h74 : 9 + 5 * L ^ 2 ≤ 8 * L ^ 2 := by omega
    have hmy : m ≤ (ys.length + PB + 1) * B ^ 2 :=
      hm_le.trans (Nat.le_mul_of_pos_right _ hB1 |>.trans' (by omega))
    calc m * (9 + 5 * L ^ 2) ≤ ((ys.length + PB + 1) * B ^ 2) * (8 * L ^ 2) :=
          Nat.mul_le_mul hmy h74
      _ = 8 * Z := by dsimp only [Z]; ring
  have h2 : (ys.length + PB + 1) * B ^ 2 ≤ Z := by
    calc (ys.length + PB + 1) * B ^ 2 = (ys.length + PB + 1) * 1 * B ^ 2 := by ring
      _ ≤ Z := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have h3 : Computability.fastIntOpCost ys.length ys.length +
      Computability.fastIntOpCost (ys.length + 1) 2 ≤ 20 * Z := by
    have hU : ys.length + 1 ≤ ys.length + PB + 1 := by omega
    have hsum_fi : 16 * (2 * ys.length + 1) + 16 * (ys.length + 4) ≤ 80 * (ys.length + 1) := by
      omega
    calc _ ≤ 80 * (ys.length + 1) := by omega
      _ ≤ 20 * (4 * (ys.length + PB + 1) * 1) := by omega
      _ ≤ 20 * (L ^ 2 * (ys.length + PB + 1) * B ^ 2) :=
        Nat.mul_le_mul_left 20 (Nat.mul_le_mul (Nat.mul_le_mul hL2_sq le_rfl) hB1)
      _ = 20 * Z := by dsimp only [Z]; ring
  have hhit : Computability.bitCostExpr F mc (.natIter (ULift.up m) ([] : List (ULift.{u} ℕ))
      fun i acc ↦ .letBind (.natMul (ULift.up 2) i) fun j0 ↦
      .letBind (.natAdd j0 (ULift.up 1)) fun j1 ↦
      .letBind (.listGetD (ys.map ULift.up) j0 (ULift.up 1)) fun a ↦
      .letBind (.listGetD (ys.map ULift.up) j1 (ULift.up 1)) fun b ↦
      .letBind (.natMul a b) fun ab ↦ .cons ab acc) ≤ 1 + (8 * Z + Z) :=
    hit.2.trans (Nat.add_le_add_left (hit_c.trans (Nat.add_le_add h1 h2)) 1)
  have hlenZ : Computability.bitLen ys.length ≤ Z := by
    have hbl_ys : Computability.bitLen ys.length ≤ ys.length + 1 := by
      rcases Nat.eq_zero_or_pos ys.length with h0 | hp
      · simp [h0]
      · exact (bitLen_le_self hp).trans (by omega)
    calc Computability.bitLen ys.length ≤ ys.length + 1 := hbl_ys
      _ ≤ (ys.length + PB + 1) * B ^ 2 :=
        (by omega : ys.length + 1 ≤ ys.length + PB + 1).trans (Nat.le_mul_of_pos_right _ hB1)
      _ ≤ Z := h2
  have hmax : max (Computability.bitLen ys.length) 1 ≤ Z := max_le hlenZ (by omega)
  dsimp only [m] at hhit
  rw [hZ_eq, hbl0.1, hbl0.2]
  linarith only [hhit, h3, hZ1, hmax, Nat.zero_le (Computability.fastIntOpCost ys.length ys.length)]

lemma balancedNatProdProg_spec {F : Type u} [Field F] (mc : ℕ → ℕ → ℕ)
    (xs : List ℕ) (hpos : ∀ x ∈ xs, 1 ≤ x) :
    balancedNatProdProg.eval F xs = xs.prod ∧
      balancedNatProdProg.bitCost F mc xs ≤
        48 * (xs.length + Computability.bitLen (xs.prod + 2) + 1) *
          (Computability.bitLen (xs.length + 2)) ^ 3 *
          (Computability.bitLen (Computability.bitLen (xs.prod + 2))) ^ 2 := by
  set P := xs.prod; set B := Computability.bitLen (Computability.bitLen (P + 2))
  set L := Computability.bitLen (xs.length + 2); set PB := Computability.bitLen (P + 2)
  have hto_xs : Computability.AlgType.toSem (R := F) (t := .list .nat) xs = xs.map ULift.up := by
    rfl
  have hlen_xs : (xs.map (ULift.up : ℕ → ULift.{u} ℕ)).length = xs.length := List.length_map _
  have hinv : ∀ k (ys : List ℕ), (∀ y ∈ ys, 1 ≤ y) →
      (Computability.natIterVal k ys (fun _ ↦ pairMulNatStep)).prod = ys.prod ∧
        (ys.length ≤ 2 ^ k →
          (Computability.natIterVal k ys (fun _ ↦ pairMulNatStep)).length ≤ 1) ∧
        (∀ y ∈ Computability.natIterVal k ys (fun _ ↦ pairMulNatStep), 1 ≤ y) := by
    intro k; induction k with
    | zero => intro ys hy; exact ⟨rfl, fun h ↦ by simpa using h, hy⟩
    | succ k ih =>
      intro ys hy; obtain ⟨sp, sl, spos⟩ := pairMulNatStep_props ys hy
      rw [natIterVal_step_comm]; obtain ⟨ihp, ihl, ihpos⟩ := ih (pairMulNatStep ys) spos
      exact ⟨ihp.trans sp, fun hlen ↦ ihl (by rw [sl]; rw [pow_succ'] at hlen; omega), ihpos⟩
  set stepB : ℕ := 40 * (xs.length + PB + 1) * L ^ 2 * B ^ 2
  set r := Nat.clog 2 xs.length
  have hiter := Computability.natIter_invariant_and_bitCost_le F mc r stepB (xs.map ULift.up)
    (fun _ cur ↦ pairMulNatStepProg.expr cur)
    (fun k cur ↦ cur = (Computability.natIterVal k xs (fun _ ↦ pairMulNatStep)).map ULift.up ∧
      (Computability.natIterVal k xs (fun _ ↦ pairMulNatStep)).length ≤ xs.length)
    ⟨rfl, le_rfl⟩
    (fun k _ cur ⟨hcur, hlen_k⟩ ↦ by
      subst hcur; set curL := Computability.natIterVal k xs (fun _ ↦ pairMulNatStep)
      have h1 := evalExpr_prog pairMulNatStepProg (R := F) (β := List ℕ) curL
      have hp_eq : curL.prod = P := (hinv k xs hpos).1
      have hsp := pairMulNatStepProg_spec (F := F) mc curL (hinv k xs hpos).2.2 (le_of_eq hp_eq)
      change Computability.evalExpr F (pairMulNatStepProg.expr (curL.map ULift.up)) =
        (pairMulNatStepProg.eval F curL).map ULift.up at h1
      rw [hsp.1] at h1
      have hk_len : (Computability.natIterVal (k + 1) xs (fun _ ↦ pairMulNatStep)).length ≤
          xs.length := by
        rw [natIterVal_succ_eq, (pairMulNatStep_props _ (hinv k xs hpos).2.2).2.1]
        change (curL.length + 1) / 2 ≤ xs.length; change curL.length ≤ xs.length at hlen_k; omega
      refine ⟨⟨by rw [h1, natIterVal_succ_eq], hk_len⟩, ?_⟩
      have hbc := bitCostExpr_prog mc pairMulNatStepProg (R := F) curL
      change Computability.bitCostExpr F mc (pairMulNatStepProg.expr (curL.map ULift.up)) =
        pairMulNatStepProg.bitCost F mc curL at hbc
      rw [hbc]; change curL.length ≤ xs.length at hlen_k
      exact hsp.2.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul_left 40 (by omega))
        (Nat.pow_le_pow_left (Computability.bitLen_mono (by omega)) 2))))
  obtain ⟨⟨hfin_ev, _⟩, hfin_c⟩ := hiter
  obtain ⟨hprod_fin, hlen_fin, _⟩ := hinv r xs hpos
  have hlen1 := hlen_fin ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl)
  set finL := Computability.natIterVal r xs (fun _ ↦ pairMulNatStep)
  have hget0 : finL.getD 0 1 = finL.prod := by
    cases hfl : finL with
    | nil => simp
    | cons a tl =>
      have hlen_t : (a :: tl).length ≤ 1 := hfl ▸ hlen1; simp only [List.length_cons] at hlen_t
      simp [List.length_eq_zero_iff.mp (by omega : tl.length = 0)]
  refine ⟨?_, ?_⟩
  · rw [algProg_eval_eq, hto_xs]; dsimp only [balancedNatProdProg]
    rw [evalExpr_letBind, evalExpr_listLength, evalExpr_letBind, evalExpr_natClog2, hlen_xs,
      evalExpr_letBind, show Computability.evalExpr F (.natIter (ULift.up r) (xs.map ULift.up)
        fun _ cur ↦ pairMulNatStepProg.expr cur) = finL.map ULift.up from hfin_ev,
      evalExpr_letBind, evalExpr_natLit, evalExpr_letBind, evalExpr_natLit, evalExpr_listGetD]
    have : ((finL.map ULift.up).getD 0 (ULift.up 1)).down = finL.getD 0 1 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_map]
    exact this.trans (hget0.trans hprod_fin)
  rw [algProg_bitCost_eq, hto_xs]; dsimp only [balancedNatProdProg]
  rw [bitCostExpr_letBind, bitCostExpr_listLength, evalExpr_listLength, bitCostExpr_letBind,
    bitCostExpr_natClog2, evalExpr_natClog2, hlen_xs, bitCostExpr_letBind,
    show Computability.evalExpr F (.natIter (ULift.up r) (xs.map ULift.up)
      fun _ cur ↦ pairMulNatStepProg.expr cur) = finL.map ULift.up from hfin_ev,
    bitCostExpr_letBind, bitCostExpr_natLit, evalExpr_natLit, bitCostExpr_letBind,
    bitCostExpr_natLit, evalExpr_natLit, bitCostExpr_listGetD]
  have hr_le : r ≤ L := (clog_two_le_bitLen xs.length).trans (Computability.bitLen_mono (by omega))
  have hfi : Computability.fastIntOpCost xs.length xs.length ≤ 16 * (2 * xs.length + 1) :=
    (fastIntOpCost_le_linear xs.length xs.length).trans_eq (by ring)
  have hL2 : 2 ≤ L :=
    (by decide : Computability.bitLen 2 = 2) ▸ Computability.bitLen_mono (by omega)
  have hB1 : 1 ≤ B ^ 2 := Nat.one_le_pow 2 B (Computability.bitLen_pos _)
  set U := (xs.length + PB + 1) * B ^ 2
  have hU1 : 1 ≤ U := Nat.mul_pos (Nat.succ_pos _) hB1
  have hL3 : 8 ≤ L ^ 3 := Nat.pow_le_pow_left hL2 3
  have hUL3 : 8 ≤ U * L ^ 3 := by nlinarith
  have hL_le : L ≤ U * L ^ 3 := by
    calc L = 1 * L * 1 := by ring
      _ ≤ U * L * L ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul_right L hU1) (by nlinarith)
      _ = U * L ^ 3 := by ring
  have hfin_c' : Computability.bitCostExpr F mc (.natIter (ULift.up r) (xs.map ULift.up)
      fun _ cur ↦ pairMulNatStepProg.expr cur) ≤ 1 + L + 40 * (U * L ^ 3) := by
    have hsb : stepB = 40 * (U * L ^ 2) := by dsimp only [stepB, U]; ring
    rw [hsb] at hfin_c
    calc _ ≤ 1 + r * (1 + 40 * (U * L ^ 2)) := hfin_c
      _ ≤ 1 + L * (1 + 40 * (U * L ^ 2)) :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ hr_le) 1
      _ = 1 + L + 40 * (U * L ^ 3) := by ring
  have hfi' : Computability.fastIntOpCost xs.length xs.length ≤ 4 * (U * L ^ 3) := by
    have hU2 : 2 * xs.length + 1 ≤ 2 * U := by
      have : xs.length + 1 ≤ U := (by omega : xs.length + 1 ≤ xs.length + PB + 1).trans
        (Nat.le_mul_of_pos_right _ hB1)
      omega
    calc _ ≤ 16 * (2 * xs.length + 1) := hfi
      _ ≤ 16 * (2 * U) := Nat.mul_le_mul_left 16 hU2
      _ = 4 * (U * 8) := by ring
      _ ≤ 4 * (U * L ^ 3) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left U hL3)
  have heq : 48 * (xs.length + PB + 1) * L ^ 3 * B ^ 2 = 48 * (U * L ^ 3) := by
    dsimp only [U]; ring
  have hbl0 : Computability.bitLen 0 = 1 := by decide
  have hbl1 : Computability.bitLen 1 = 1 := by decide
  rw [hbl0, hbl1, heq]
  linarith only [hfin_c', hfi', hUL3, hL_le]

lemma monicGcd_modByMonic_sub_X {F : Type u} [Field F] {u a : F[X]} (hu : u.Monic) :
    Computability.monicGcd (a %ₘ u - X) u = Computability.monicGcd (a - X) u := by
  have hmod : a %ₘ u - X = (a - X) - u * (a /ₘ u) := by
    have := Polynomial.modByMonic_add_div a u; linear_combination this
  refine Polynomial.eq_of_monic_of_associated
    (Computability.monic_monicGcd (Or.inr hu.ne_zero))
    (Computability.monic_monicGcd (Or.inr hu.ne_zero)) (associated_of_dvd_dvd ?_ ?_)
  · refine Computability.dvd_monicGcd ?_ (Computability.monicGcd_dvd_right _ _)
    rw [show a - X = (a %ₘ u - X) + u * (a /ₘ u) by linear_combination -hmod]
    exact dvd_add (Computability.monicGcd_dvd_left _ _)
      ((Computability.monicGcd_dvd_right _ _).mul_right _)
  · refine Computability.dvd_monicGcd ?_ (Computability.monicGcd_dvd_right _ _)
    rw [hmod]
    exact dvd_sub (Computability.monicGcd_dvd_left _ _)
      ((Computability.monicGcd_dvd_right _ _).mul_right _)

lemma list_prod_eraseIdx (S : List ℕ) {i : ℕ} (hi : i < S.length) :
    S.prod = S[i] * (S.eraseIdx i).prod := by
  induction S generalizing i with
  | nil => simp at hi
  | cons x tl ih =>
    cases i with
    | zero => simp
    | succ i =>
      rw [List.prod_cons, List.getElem_cons_succ, List.eraseIdx_cons_succ, List.prod_cons,
        ih (Nat.lt_of_succ_lt_succ hi), mul_left_comm]

lemma leafPair_eq_distinctDegreeFactors {F : Type u} [Field F] {g : F[X]} {deg : ℕ}
    (hg_mon : g.Monic) (hg_sq : Squarefree g) (hdeg1 : 1 ≤ deg) (hdeg_le : deg ≤ g.natDegree)
    (hirr : ∀ p : F[X], Irreducible p → p ∣ g → p.natDegree = deg) :
    distinctDegreeFactors g = (List.replicate g.natDegree (1 : F[X])).set (deg - 1) g := by
  refine (eq_distinctDegreeFactors_of_isDistinctDegreeFactorization hg_mon hg_sq ?_).symm
  rw [isDistinctDegreeFactorization_iff]
  refine ⟨by simp, fun i hi ↦ ?_, ?_⟩
  · simp only [List.length_set, List.length_replicate] at hi
    by_cases h : i = deg - 1
    · subst h; rw [List.getElem_set_self (by simp; omega)]
      exact ⟨hg_mon, fun p hp hd ↦ (hirr p hp hd).trans (by omega)⟩
    · rw [List.getElem_set_ne (Ne.symm h) (by simp; omega), List.getElem_replicate]
      exact ⟨Polynomial.monic_one, fun p hp hd ↦ absurd hd hp.not_dvd_one⟩
  · have hlt : deg - 1 < (List.replicate g.natDegree (1 : F[X])).length := by simp; omega
    have hset := List.prod_set (List.replicate g.natDegree (1 : F[X])) (deg - 1) g
    simp only [hlt, ↓reduceIte, List.take_replicate, List.drop_replicate,
      List.prod_replicate, one_pow, one_mul, mul_one] at hset
    exact hset

/-- Active node value type `(u, S)` for `ddfSmallRProg`. -/
abbrev SmallRNodeTy : Computability.ValTy := .prod .poly (.list .nat)

/-- Resolved single-degree leaf value type `(g, deg)` for `ddfSmallRProg`. -/
abbrev SmallRLeafTy : Computability.ValTy := .prod .poly .nat

/-- Worklist state value type `(activeNodes, resolvedLeaves)` for `ddfSmallRProg`. -/
abbrev SmallRStateTy : Computability.ValTy :=
  .prod (.list SmallRNodeTy) (.list SmallRLeafTy)

/-- Semantic helper routing `(u, S)` into either `resolvedLeaves` (if `deg u ≤ 1` or `S = []`) or
`activeNodes`. -/
@[expose] def smallRPushNodeSem {F : Type u} [Field F] (u : F[X]) (S : List (ULift.{u} ℕ))
    (st : List (F[X] × List (ULift.{u} ℕ)) × List (F[X] × ULift.{u} ℕ)) :
    List (F[X] × List (ULift.{u} ℕ)) × List (F[X] × ULift.{u} ℕ) :=
  if u.natDegree = 0 then st
  else if u.natDegree = 1 then (st.1, (u, ULift.up 1) :: st.2)
  else if S.length = 0 then (st.1, (u, ULift.up 1) :: st.2)
  else ((u, S) :: st.1, st.2)

/-- Structured expression implementing `smallRPushNodeSem`. -/
def smallRPushNodeExpr {V : Computability.ValTy → Type u}
    (u : V .poly) (S : V (.list .nat)) (st : V SmallRStateTy) :
    Computability.AlgExpr V SmallRStateTy :=
  .letBind (.fst st) fun act ↦ .letBind (.snd st) fun lvs ↦
  .letBind (.polyDeg u) fun du ↦ .letBind (.natLit 0) fun z ↦
  .letBind (.natEq du z) fun h0 ↦
  .ite h0 (.var st)
    (.letBind (.natLit 1) fun one ↦ .letBind (.natEq du one) fun h1 ↦
     .ite h1 (.letBind (.pair u one) fun lf ↦ .letBind (.cons lf lvs) fun lvs' ↦ .pair act lvs')
       (.letBind (.listLength S) fun slen ↦ .letBind (.natEq slen z) fun hs0 ↦
        .ite hs0
          (.letBind (.pair u one) fun lf ↦ .letBind (.cons lf lvs) fun lvs' ↦ .pair act lvs')
          (.letBind (.pair u S) fun nd ↦ .letBind (.cons nd act) fun act' ↦ .pair act' lvs)))

lemma smallRPushNodeExpr_spec {F : Type u} [Field F] (mc : ℕ → ℕ → ℕ)
    (u : F[X]) (S : List (ULift.{u} ℕ))
    (st : List (F[X] × List (ULift.{u} ℕ)) × List (F[X] × ULift.{u} ℕ)) :
    Computability.evalExpr F (smallRPushNodeExpr u S st) = smallRPushNodeSem u S st ∧
      Computability.bitCostExpr F mc (smallRPushNodeExpr u S st) ≤
        (u.natDegree + 1) * Computability.bitLen (Nat.card F) +
          3 * Computability.bitLen (u.natDegree + S.length + 2) + 20 := by
  dsimp only [smallRPushNodeExpr, smallRPushNodeSem]
  refine ⟨?_, ?_⟩
  · simp only [evalExpr_letBind, evalExpr_fst, evalExpr_snd, evalExpr_polyDeg, evalExpr_natLit,
      evalExpr_natEq, evalExpr_ite, evalExpr_var, evalExpr_pair, evalExpr_cons,
      evalExpr_listLength, decide_eq_true_eq]
  · simp only [bitCostExpr_letBind, bitCostExpr_fst, bitCostExpr_snd, bitCostExpr_polyDeg,
      bitCostExpr_natLit, bitCostExpr_natEq, bitCostExpr_ite, bitCostExpr_var, bitCostExpr_pair,
      bitCostExpr_cons, bitCostExpr_listLength, evalExpr_fst, evalExpr_snd, evalExpr_polyDeg,
      evalExpr_natLit, evalExpr_natEq, evalExpr_listLength, evalExpr_pair, evalExpr_cons,
      Computability.degSize_def]
    have hbl0 : Computability.bitLen 0 = 1 := by decide
    have hbl1 : Computability.bitLen 1 = 1 := by decide
    have hm1 : Computability.bitLen u.natDegree ≤
        Computability.bitLen (u.natDegree + S.length + 2) := Computability.bitLen_mono (by omega)
    have hm2 : Computability.bitLen S.length ≤
        Computability.bitLen (u.natDegree + S.length + 2) := Computability.bitLen_mono (by omega)
    have hpos : 1 ≤ Computability.bitLen (u.natDegree + S.length + 2) := Computability.bitLen_pos _
    rw [hbl0, hbl1]; split_ifs <;> omega

/-- Semantic inner-loop step testing divisor `S[j]` of `P_S` in Algorithm 1. -/
def smallRInnerStepSem {F : Type u} [Field F] [Fintype F] (u : F[X]) (S : List ℕ)
    (P_S j : ℕ) (st : F[X] × ULift.{u} ℕ × F[X]) : F[X] × ULift.{u} ℕ × F[X] :=
  let wr := Computability.monicGcd (X ^ (Fintype.card F ^ (P_S / S.getD j 1)) %ₘ u - X) u
  let w1' := st.1 /ₘ Computability.monicGcd st.1 wr
  if st.2.2.natDegree < wr.natDegree then (w1', ULift.up j, wr) else (w1', st.2)

/-- Structured expression implementing `smallRInnerStepSem`. -/
def smallRInnerStepExpr {V : Computability.ValTy → Type u}
    (u : V .poly) (S : V (.list .nat)) (P_S j : V .nat)
    (st : V (.prod .poly (.prod .nat .poly))) :
    Computability.AlgExpr V (.prod .poly (.prod .nat .poly)) :=
  .letBind (.fst st) fun w1 ↦ .letBind (.snd st) fun bp ↦
  .letBind (.natLit 1) fun one ↦ .letBind (.listGetD S j one) fun r ↦
  .letBind (.natDiv P_S r) fun e ↦
  .letBind (.pair u e) fun ue ↦ .letBind (highQPowerProg.expr ue) fun h ↦
  .letBind .polyX fun xPoly ↦ .letBind (.polySub h xPoly) fun hx ↦
  .letBind (.polyMonicGcd hx u) fun wr ↦
  .letBind (.polyMonicGcd w1 wr) fun g ↦ .letBind (.polyDivByMonic w1 g) fun w1' ↦
  .letBind (.polyDeg wr) fun dwr ↦ .letBind (.snd bp) fun bpoly ↦
  .letBind (.polyDeg bpoly) fun db ↦ .letBind (.natLt db dwr) fun hlt ↦
  .ite hlt (.letBind (.pair j wr) fun bp' ↦ .pair w1' bp') (.pair w1' bp)

lemma smallRInnerStepExpr_spec {F : Type u} [Field F] [Fintype F] (mc : ℕ → ℕ → ℕ)
    {u : F[X]} (hu : u.Monic) (hdu : 1 ≤ u.natDegree) {S : List ℕ} {P_S j : ℕ}
    {P : ℕ} (hPS : P_S ≤ P) (hrP : S.getD j 1 ≤ P) {st : F[X] × ULift.{u} ℕ × F[X]}
    (hw1_deg : st.1.natDegree ≤ u.natDegree) (hbp_deg : st.2.2.natDegree ≤ u.natDegree) :
    Computability.evalExpr F (smallRInnerStepExpr u (S.map ULift.up)
        (ULift.up P_S) (ULift.up j) st) = smallRInnerStepSem u S P_S j st ∧
      Computability.bitCostExpr F mc (smallRInnerStepExpr u (S.map ULift.up)
        (ULift.up P_S) (ULift.up j) st) ≤
        highQPowerProg.bitCost F mc (u, P_S / S.getD j 1) +
          3 * Computability.fastPolyOpCost (u.natDegree + 1)
            (Computability.bitLen (Fintype.card F)) +
          Computability.fastIntOpCost (P + 2) (P + 2) +
          5 * (u.natDegree + 1) * Computability.bitLen (Fintype.card F) + 28 := by
  set r := S.getD j 1
  have hr_eq : ((S.map ULift.up.{u}).getD (ULift.up.{u} j).down (ULift.up.{u} 1)).down = r := by
    simp [r, List.getD_eq_getElem?_getD, List.getElem?_map]
  have he_ev : Computability.evalExpr F (highQPowerProg.expr (u, { down := P_S / r })) =
      X ^ (Fintype.card F ^ (P_S / r)) %ₘ u := by
    have h := evalExpr_prog highQPowerProg (R := F) (u, P_S / r)
    change Computability.evalExpr F (highQPowerProg.expr (u, { down := P_S / r })) =
      highQPowerProg.eval F (u, P_S / r) at h
    exact h.trans (highQPowerProg_eval hu _)
  have he_c : Computability.bitCostExpr F mc (highQPowerProg.expr (u, { down := P_S / r })) =
      highQPowerProg.bitCost F mc (u, P_S / r) :=
    bitCostExpr_prog mc highQPowerProg (R := F) (u, P_S / r)
  dsimp only [smallRInnerStepExpr, smallRInnerStepSem]
  refine ⟨?_, ?_⟩
  · simp only [evalExpr_letBind, evalExpr_fst, evalExpr_snd, evalExpr_natLit, evalExpr_listGetD,
      evalExpr_natDiv, evalExpr_pair, evalExpr_polyX, evalExpr_polySub, evalExpr_polyMonicGcd,
      evalExpr_polyDivByMonic, evalExpr_polyDeg, evalExpr_natLt, evalExpr_ite,
      decide_eq_true_eq]
    rw [hr_eq, he_ev]
  · simp only [bitCostExpr_letBind, bitCostExpr_fst, bitCostExpr_snd, bitCostExpr_natLit,
      bitCostExpr_listGetD, bitCostExpr_natDiv, bitCostExpr_pair, bitCostExpr_polyX,
      bitCostExpr_polySub, bitCostExpr_polyMonicGcd, bitCostExpr_polyDivByMonic,
      bitCostExpr_polyDeg, bitCostExpr_natLt, bitCostExpr_ite, evalExpr_fst, evalExpr_snd,
      evalExpr_natLit, evalExpr_listGetD, evalExpr_natDiv, evalExpr_pair, evalExpr_polyX,
      evalExpr_polySub, evalExpr_polyMonicGcd, evalExpr_polyDivByMonic, evalExpr_polyDeg,
      evalExpr_natLt]
    rw [hr_eq, he_ev, he_c]
    set h := X ^ (Fintype.card F ^ (P_S / r)) %ₘ u
    set wr := Computability.monicGcd (h - X) u
    set g := Computability.monicGcd st.1 wr
    have hdh : Computability.degSize h ≤ u.natDegree + 1 := by
      rw [Computability.degSize_def]
      by_cases hh0 : h = 0
      · simp [hh0]
      · have hlt := Polynomial.natDegree_lt_natDegree hh0
          (Polynomial.degree_modByMonic_lt (X ^ (Fintype.card F ^ (P_S / r))) hu)
        omega
    have hdX : Computability.degSize (X : F[X]) ≤ u.natDegree + 1 := by
      rw [Computability.degSize_def, Polynomial.natDegree_X]; omega
    have hdhx : Computability.degSize (h - X) ≤ u.natDegree + 1 := by
      rw [Computability.degSize_def]
      exact Nat.succ_le_succ ((Polynomial.natDegree_sub_le _ _).trans (max_le
        (by rw [Computability.degSize_def] at hdh; omega) (by rw [Polynomial.natDegree_X]; omega)))
    have hdwr : Computability.degSize wr ≤ u.natDegree + 1 := by
      rw [Computability.degSize_def]
      exact Nat.succ_le_succ (Polynomial.natDegree_le_of_dvd
        (Computability.monicGcd_dvd_right _ _) hu.ne_zero)
    have hdg : Computability.degSize g ≤ u.natDegree + 1 := by
      rw [Computability.degSize_def]
      have hwm : wr ≠ 0 :=
        (Computability.monic_monicGcd (p := h - X) (q := u) (Or.inr hu.ne_zero)).ne_zero
      exact Nat.succ_le_succ ((Polynomial.natDegree_le_of_dvd
        (Computability.monicGcd_dvd_right _ _) hwm).trans
        (by rw [Computability.degSize_def] at hdwr; omega))
    have hdu' : Computability.degSize u ≤ u.natDegree + 1 := by rw [Computability.degSize_def]
    have hdw1 : Computability.degSize st.1 ≤ u.natDegree + 1 := by
      rw [Computability.degSize_def]; omega
    have hdbp : Computability.degSize st.2.2 ≤ u.natDegree + 1 := by
      rw [Computability.degSize_def]; omega
    set qB := Computability.bitLen (Fintype.card F)
    have hqB1 : 1 ≤ qB := Computability.bitLen_pos _
    have hcard : Computability.bitLen (Nat.card F) = qB := by rw [Nat.card_eq_fintype_card]
    have h1 := fastPolyOpCost_le_of_le (q := qB) (q' := qB) (max_le hdhx hdu') le_rfl
    have h2 := fastPolyOpCost_le_of_le (q := qB) (q' := qB) (max_le hdw1 hdwr) le_rfl
    have h3 := fastPolyOpCost_le_of_le (q := qB) (q' := qB) (max_le hdw1 hdg) le_rfl
    have hfi : Computability.fastIntOpCost P_S r ≤ Computability.fastIntOpCost (P + 2) (P + 2) :=
      fastIntOpCost_le_of_le (hPS.trans (by omega)) (hrP.trans (by omega))
    have hlt_le : max (Computability.bitLen st.2.2.natDegree) (Computability.bitLen wr.natDegree) ≤
        (u.natDegree + 1) * qB := by
      rw [Computability.degSize_def] at hdwr
      have hb1 : Computability.bitLen st.2.2.natDegree ≤ u.natDegree + 1 := by
        rcases Nat.eq_zero_or_pos st.2.2.natDegree with h0 | hp
        · rw [h0, Computability.bitLen_zero]; omega
        · exact (bitLen_le_self hp).trans (by omega)
      have hb2 : Computability.bitLen wr.natDegree ≤ u.natDegree + 1 := by
        rcases Nat.eq_zero_or_pos wr.natDegree with h0 | hp
        · rw [h0, Computability.bitLen_zero]; omega
        · exact (bitLen_le_self hp).trans (by omega)
      exact (max_le hb1 hb2).trans (Nat.le_mul_of_pos_right _ hqB1)
    have hsub_le : max (Computability.degSize h) (Computability.degSize (X : F[X])) * qB ≤
        (u.natDegree + 1) * qB := Nat.mul_le_mul_right qB (max_le hdh hdX)
    have hd1 : Computability.degSize wr * qB ≤ (u.natDegree + 1) * qB :=
      Nat.mul_le_mul_right qB hdwr
    have hd2 : Computability.degSize st.2.2 * qB ≤ (u.natDegree + 1) * qB :=
      Nat.mul_le_mul_right qB hdbp
    have hite_v : (if decide (st.2.2.natDegree < wr.natDegree) = true then 1 + 1 else 1) ≤ 2 := by
      split_ifs <;> omega
    have hbl1 : Computability.bitLen 1 = 1 := by decide
    have hqB_le : qB ≤ (u.natDegree + 1) * qB := Nat.le_mul_of_pos_left _ (by omega)
    rw [hcard, hbl1] at *
    dsimp only [r] at *
    linarith only [h1, h2, h3, hfi, hlt_le, hsub_le, hd1, hd2, hite_v, hqB_le]

/-- Potential function `∑_{(u, S)} deg(u) * (|S| + 1)` governing `ddfSmallRProg` termination. -/
@[expose] def smallRPhi {F : Type u} [Field F]
    (act : List (F[X] × List (ULift.{u} ℕ))) : ℕ :=
  (act.map fun ns ↦ ns.1.natDegree * (ns.2.length + 1)).sum

@[simp] theorem smallRPhi_nil {F : Type u} [Field F] :
    smallRPhi ([] : List (F[X] × List (ULift.{u} ℕ))) = 0 := rfl

@[simp] theorem smallRPhi_cons {F : Type u} [Field F]
    (ns : F[X] × List (ULift.{u} ℕ)) (tl : List (F[X] × List (ULift.{u} ℕ))) :
    smallRPhi (ns :: tl) = ns.1.natDegree * (ns.2.length + 1) + smallRPhi tl := by
  simp [smallRPhi]

/-- Invariant on an active worklist node `(u, S)` in `ddfSmallRProg`. -/
@[expose] def SmallRNodeValid {F : Type u} [Field F] (R : List ℕ)
    (ns : F[X] × List (ULift.{u} ℕ)) : Prop :=
  ns.1.Monic ∧ Squarefree ns.1 ∧ 2 ≤ ns.1.natDegree ∧ 1 ≤ ns.2.length ∧
    (ns.2.map ULift.down).Subperm R ∧
    ∀ p : F[X], Irreducible p → p ∣ ns.1 → p.natDegree ∣ (ns.2.map ULift.down).prod

/-- Invariant on a resolved single-degree leaf `(g, deg)` in `ddfSmallRProg`. -/
@[expose] def SmallRLeafValid {F : Type u} [Field F]
    (lf : F[X] × ULift.{u} ℕ) : Prop :=
  lf.1.Monic ∧ Squarefree lf.1 ∧ 1 ≤ lf.1.natDegree ∧
    1 ≤ lf.2.down ∧ lf.2.down ≤ lf.1.natDegree ∧
    ∀ p : F[X], Irreducible p → p ∣ lf.1 → p.natDegree = lf.2.down

/-- Global worklist invariant for `ddfSmallRProg`. -/
@[expose] def SmallRStateValid {F : Type u} [Field F] (w : F[X]) (R : List ℕ)
    (st : List (F[X] × List (ULift.{u} ℕ)) × List (F[X] × ULift.{u} ℕ)) : Prop :=
  (∀ ns ∈ st.1, SmallRNodeValid R ns) ∧
    (∀ lf ∈ st.2, SmallRLeafValid lf) ∧
    (st.1.map Prod.fst).prod * (st.2.map Prod.fst).prod = w

lemma stateValid_deg_bounds {F : Type u} [Field F] {w : F[X]} {R : List ℕ}
    {st : List (F[X] × List (ULift.{u} ℕ)) × List (F[X] × ULift.{u} ℕ)}
    (hst : SmallRStateValid w R st) :
    ((st.1.map Prod.fst).map Polynomial.natDegree).sum +
        ((st.2.map Prod.fst).map Polynomial.natDegree).sum = w.natDegree ∧
      ∀ ns ∈ st.1, ns.1.natDegree ≤ w.natDegree := by
  have hm1 : ∀ p ∈ st.1.map Prod.fst, p.Monic := by
    intro p hp; rcases List.mem_map.mp hp with ⟨ns, hns, rfl⟩; exact (hst.1 ns hns).1
  have hm2 : ∀ p ∈ st.2.map Prod.fst, p.Monic := by
    intro p hp; rcases List.mem_map.mp hp with ⟨lf, hlf, rfl⟩; exact (hst.2.1 lf hlf).1
  obtain ⟨hpm1, hdeg1⟩ := natDegree_list_prod_of_monic hm1
  obtain ⟨hpm2, hdeg2⟩ := natDegree_list_prod_of_monic hm2
  have hdeg_tot : ((st.1.map Prod.fst).map Polynomial.natDegree).sum +
      ((st.2.map Prod.fst).map Polynomial.natDegree).sum = w.natDegree := by
    rw [← hdeg1, ← hdeg2, ← hpm1.natDegree_mul hpm2, hst.2.2]
  refine ⟨hdeg_tot, fun ns hns ↦ ?_⟩
  have hle : ns.1.natDegree ≤ ((st.1.map Prod.fst).map Polynomial.natDegree).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem (List.mem_map_of_mem hns))
  omega

lemma pushNodeSem_preserves {F : Type u} [Field F] {R : List ℕ}
    {u : F[X]} (hu_mon : u.Monic) (hu_sq : Squarefree u)
    {S : List (ULift.{u} ℕ)} (hS_sub : (S.map ULift.down).Subperm R)
    (hu_dvd : ∀ p : F[X], Irreducible p → p ∣ u → p.natDegree ∣ (S.map ULift.down).prod)
    {st : List (F[X] × List (ULift.{u} ℕ)) × List (F[X] × ULift.{u} ℕ)}
    (hact : ∀ ns ∈ st.1, SmallRNodeValid R ns)
    (hlvs : ∀ lf ∈ st.2, SmallRLeafValid lf) :
    let st' := smallRPushNodeSem u S st
    (∀ ns ∈ st'.1, SmallRNodeValid R ns) ∧
      (∀ lf ∈ st'.2, SmallRLeafValid lf) ∧
      (st'.1.map Prod.fst).prod * (st'.2.map Prod.fst).prod =
        u * ((st.1.map Prod.fst).prod * (st.2.map Prod.fst).prod) ∧
      smallRPhi st'.1 ≤ u.natDegree * (S.length + 1) + smallRPhi st.1 := by
  dsimp only [smallRPushNodeSem]
  by_cases hd0 : u.natDegree = 0
  · simp only [hd0, ↓reduceIte]
    have hu1 : u = 1 := Polynomial.eq_one_of_monic_natDegree_zero hu_mon hd0
    exact ⟨hact, hlvs, by simp [hu1], by simp⟩
  · simp only [hd0, ↓reduceIte]
    by_cases hd1 : u.natDegree = 1
    · simp only [hd1, ↓reduceIte]
      have hlf : SmallRLeafValid (u, ULift.up 1) := by
        dsimp only [SmallRLeafValid]
        refine ⟨hu_mon, hu_sq, by omega, le_rfl, by omega, fun p hp hp_u ↦ ?_⟩
        have hpos := hp.natDegree_pos
        have hle := Polynomial.natDegree_le_of_dvd hp_u hu_mon.ne_zero
        omega
      refine ⟨hact, fun lf hmem ↦ (List.mem_cons.mp hmem).elim (fun h ↦ h ▸ hlf) (hlvs lf),
        ?_, by omega⟩
      simp only [List.map_cons, List.prod_cons]; ring
    · simp only [hd1, ↓reduceIte]
      by_cases hs0 : S.length = 0
      · simp only [hs0, ↓reduceIte]
        have hS_nil : S.map ULift.down = [] :=
          List.length_eq_zero_iff.mp (by simp [hs0])
        have hlf : SmallRLeafValid (u, ULift.up 1) := by
          dsimp only [SmallRLeafValid]
          refine ⟨hu_mon, hu_sq, by omega, le_rfl, by omega, fun p hp hp_u ↦ ?_⟩
          have hdvd1 := hu_dvd p hp hp_u
          rw [hS_nil, List.prod_nil] at hdvd1
          exact Nat.dvd_one.mp hdvd1
        refine ⟨hact, fun lf hmem ↦ (List.mem_cons.mp hmem).elim (fun h ↦ h ▸ hlf) (hlvs lf),
          ?_, by omega⟩
        simp only [List.map_cons, List.prod_cons]; ring
      · simp only [hs0, ↓reduceIte]
        have hnd : SmallRNodeValid R (u, S) := by
          dsimp only [SmallRNodeValid]
          exact ⟨hu_mon, hu_sq, by omega, by omega, hS_sub, hu_dvd⟩
        refine ⟨fun ns hmem ↦ (List.mem_cons.mp hmem).elim (fun h ↦ h ▸ hnd) (hact ns),
          hlvs, ?_, ?_⟩
        · simp only [List.map_cons, List.prod_cons]; ring
        · simp [smallRPhi]

lemma monic_divByMonic_of_dvd {F : Type u} [Field F] {u w' : F[X]}
    (hu_mon : u.Monic) (hu_sq : Squarefree u) (hw'_mon : w'.Monic) (hw'_dvd : w' ∣ u) :
    let q := u /ₘ w'
    w' * q = u ∧ q.Monic ∧ Squarefree q ∧ q ∣ u ∧
      q.natDegree = u.natDegree - w'.natDegree := by
  intro q
  have hmul : w' * q = u := by
    have := Polynomial.modByMonic_add_div u w'
    rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hw'_mon).mpr hw'_dvd, zero_add] at this
  have hq_mon : q.Monic := by
    have hlc := congrArg Polynomial.leadingCoeff hmul
    rwa [Polynomial.leadingCoeff_mul, hw'_mon.leadingCoeff, one_mul, hu_mon.leadingCoeff] at hlc
  have hq_sq : Squarefree q := fun x hx ↦ hu_sq x (hx.trans ⟨w', by rw [← hmul, mul_comm]⟩)
  have hq_dvd : q ∣ u := ⟨w', by rw [← hmul, mul_comm]⟩
  have hdeg : u.natDegree = w'.natDegree + q.natDegree := by
    rw [← hmul, hw'_mon.natDegree_mul hq_mon]
  exact ⟨hmul, hq_mon, hq_sq, hq_dvd, by omega⟩

lemma smallRInner_spec {F : Type u} [Field F] [Fintype F] (mc : ℕ → ℕ → ℕ)
    {u : F[X]} (hu_mon : u.Monic) (hdu : 2 ≤ u.natDegree)
    {S : List ℕ} (hS_prime : ∀ r ∈ S, r.Prime)
    {P H_deg : ℕ} (hPS : S.prod ≤ P)
    (hHQ : ∀ e ≤ P, highQPowerProg.bitCost F mc (u, e) ≤ u.natDegree * H_deg) :
    let finIn := Computability.evalExpr F
      (.natIter (ULift.up S.length) (u, (ULift.up 0, (1 : F[X])))
        fun j cur ↦ smallRInnerStepExpr u (S.map ULift.up) (ULift.up S.prod) j cur)
    finIn.1 = alg1W1 u S ∧
      (∀ r ∈ S, (alg1Wr u S.prod r).natDegree ≤ finIn.2.2.natDegree) ∧
      (finIn.2.2 = 1 ∨
        (∃ hj : finIn.2.1.down < S.length,
          finIn.2.2 = alg1Wr u S.prod (S[finIn.2.1.down]'hj))) ∧
      Computability.bitCostExpr F mc
        (.natIter (ULift.up S.length) (u, (ULift.up 0, (1 : F[X])))
          fun j cur ↦ smallRInnerStepExpr u (S.map ULift.up) (ULift.up S.prod) j cur) ≤
        1 + S.length *
          (1 + u.natDegree * H_deg +
            3 * Computability.fastPolyOpCost (u.natDegree + 1)
              (Computability.bitLen (Fintype.card F)) +
            Computability.fastIntOpCost (P + 2) (P + 2) +
            5 * (u.natDegree + 1) * Computability.bitLen (Fintype.card F) + 28) := by
  have hS_pos : ∀ r ∈ S, 1 ≤ r := fun r hr ↦ (hS_prime r hr).one_le
  have hr_le_P : ∀ j, S.getD j 1 ≤ P := fun j ↦ by
    rw [List.getD_eq_getElem?_getD]
    rcases lt_or_ge j S.length with hj | hj
    · rw [List.getElem?_eq_getElem hj]
      exact (Nat.le_of_dvd (List.one_le_prod_of_one_le hS_pos)
        (List.dvd_prod (List.getElem_mem hj))).trans hPS
    · rw [List.getElem?_eq_none hj]
      exact (List.one_le_prod_of_one_le hS_pos).trans hPS
  set B_in := u.natDegree * H_deg +
    3 * Computability.fastPolyOpCost (u.natDegree + 1)
      (Computability.bitLen (Fintype.card F)) +
    Computability.fastIntOpCost (P + 2) (P + 2) +
    5 * (u.natDegree + 1) * Computability.bitLen (Fintype.card F) + 28
  let Inv : ℕ → F[X] × ULift.{u} ℕ × F[X] → Prop := fun k st ↦
    st.1 = (S.take k).foldl (fun acc r ↦ acc /ₘ Computability.monicGcd acc (alg1Wr u S.prod r)) u ∧
      st.1.Monic ∧ st.1.natDegree ≤ u.natDegree ∧ st.2.2.natDegree ≤ u.natDegree ∧
      (∀ j (hj : j < k) (hjS : j < S.length),
        (alg1Wr u S.prod (S[j]'hjS)).natDegree ≤ st.2.2.natDegree) ∧
      (st.2.2 = 1 ∨ ∃ (hj : st.2.1.down < S.length), st.2.1.down < k ∧
        st.2.2 = alg1Wr u S.prod (S[st.2.1.down]'hj))
  have h0 : Inv 0 (u, (ULift.up 0, 1)) :=
    ⟨by simp, hu_mon, le_rfl, by simp, fun _ hj _ ↦ absurd hj (Nat.not_lt_zero _), Or.inl rfl⟩
  have hiter := Computability.natIter_invariant_and_bitCost_le F mc S.length B_in
    (u, (ULift.up 0, (1 : F[X])))
    (fun j cur ↦ smallRInnerStepExpr u (S.map ULift.up) (ULift.up S.prod) j cur)
    Inv h0
    (fun k hk cur ⟨hw1_eq, hw1_mon, hw1_deg, hbp_deg, hmax, hbp_case⟩ ↦ by
      have hsp := smallRInnerStepExpr_spec mc hu_mon (by omega) hPS (hr_le_P k)
        (st := cur) hw1_deg hbp_deg
      refine ⟨?_, ?_⟩
      · rw [hsp.1]; dsimp only [smallRInnerStepSem]
        have hget : S.getD k 1 = S[k] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
        have hwr_eq : Computability.monicGcd
            (X ^ (Fintype.card F ^ (S.prod / S.getD k 1)) %ₘ u - X) u =
            alg1Wr u S.prod S[k] := by
          rw [hget, monicGcd_modByMonic_sub_X hu_mon]; rfl
        rw [hwr_eq]
        set wr := alg1Wr u S.prod S[k]
        have hwr_deg : wr.natDegree ≤ u.natDegree :=
          Polynomial.natDegree_le_of_dvd (Computability.monicGcd_dvd_right _ _) hu_mon.ne_zero
        have htake : S.take (k + 1) = S.take k ++ [S[k]] := List.take_succ_eq_append_getElem hk
        have hw1'_eq : cur.1 /ₘ Computability.monicGcd cur.1 wr =
            (S.take (k + 1)).foldl
              (fun acc r ↦ acc /ₘ Computability.monicGcd acc (alg1Wr u S.prod r)) u := by
          rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, ← hw1_eq]
        have hgd_mon : (Computability.monicGcd cur.1 wr).Monic :=
          Computability.monic_monicGcd (Or.inl hw1_mon.ne_zero)
        have hgd_dvd : Computability.monicGcd cur.1 wr ∣ cur.1 :=
          Computability.monicGcd_dvd_left _ _
        have hmul_c : Computability.monicGcd cur.1 wr *
            (cur.1 /ₘ Computability.monicGcd cur.1 wr) = cur.1 := by
          have := Polynomial.modByMonic_add_div cur.1 (Computability.monicGcd cur.1 wr)
          rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hgd_mon).mpr hgd_dvd, zero_add] at this
        have hw1'_mon : (cur.1 /ₘ Computability.monicGcd cur.1 wr).Monic := by
          have hlc := congrArg Polynomial.leadingCoeff hmul_c
          rwa [Polynomial.leadingCoeff_mul, hgd_mon.leadingCoeff, one_mul,
            hw1_mon.leadingCoeff] at hlc
        have hw1'_deg : (cur.1 /ₘ Computability.monicGcd cur.1 wr).natDegree ≤ u.natDegree :=
          (Polynomial.natDegree_le_of_dvd
            ⟨Computability.monicGcd cur.1 wr, hmul_c.symm.trans (mul_comm _ _)⟩
            hw1_mon.ne_zero).trans hw1_deg
        split_ifs with hlt
        · refine ⟨hw1'_eq, hw1'_mon, hw1'_deg, hwr_deg, fun j hj hjS ↦ ?_,
            Or.inr ⟨hk, Nat.lt_succ_self k, rfl⟩⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | rfl
          · exact (hmax j hjk hjS).trans hlt.le
          · exact le_rfl
        · refine ⟨hw1'_eq, hw1'_mon, hw1'_deg, hbp_deg, fun j hj hjS ↦ ?_, ?_⟩
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | rfl
            · exact hmax j hjk hjS
            · dsimp only [wr] at hlt ⊢; omega
          · rcases hbp_case with h1 | ⟨hj, hjk, heq⟩
            · exact Or.inl h1
            · exact Or.inr ⟨hj, Nat.lt_succ_of_lt hjk, heq⟩
      · have hq := hHQ (S.prod / S.getD k 1) ((Nat.div_le_self _ _).trans hPS)
        dsimp only [B_in]
        have := hsp.2; omega)
  obtain ⟨⟨hfin_w1, _, _, _, hfin_max, hfin_case⟩, hfin_c⟩ := hiter
  rw [List.take_length] at hfin_w1
  refine ⟨hfin_w1, fun r hr ↦ ?_, ?_, ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
    exact hfin_max j hj hj
  · rcases hfin_case with h1 | ⟨hj, _, heq⟩
    · exact Or.inl h1
    · exact Or.inr ⟨hj, heq⟩
  · exact hfin_c.trans_eq (by dsimp only [B_in]; ring)

end SmallRDDF

end Papers.arxiv_2511_10851

