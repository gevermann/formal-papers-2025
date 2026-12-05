module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yumou Fei, Dor Minzer, Shuo Wang,
   "Multi-Pass Streaming Lower Bounds for Approximating Max-Cut", arXiv:2503.23404,
   https://arxiv.org/abs/2503.23404. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23404.SparseRademacher
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Derivative-Based Hypercontractivity and Projected Level-`d` Inequality

This module formalizes Lemma 4.11 (`lem:derivative-based-inequality`,
`global_hypercontractivity.tex:290-350`) and Theorem 4.12 (`thm:level-d-inequality`,
`global_hypercontractivity.tex:357-401`) from *Multi-Pass Streaming Lower Bounds for Approximating
Max-Cut* (`arXiv:2503.23404`), unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2503_23404

open Finset
open scoped BigOperators

/-! ### Derivative-Based Hypercontractivity on `Ω^{U, m}` -/

section DerivativeHypercontractivity

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The noise parameter `ρ = (4√2)⁻¹ min(q^{-1/2}, q^{-1} r^{-(q-1)/q})` from Equation (4.2)
(`global_hypercontractivity.tex:296-298`, `eq:rho-formula`). -/
noncomputable def derivRho (r : ℝ) (q : ℕ) : ℝ :=
  (1 / (4 * Real.sqrt 2)) *
    min ((q : ℝ) ^ (-(1 / 2 : ℝ))) ((q : ℝ)⁻¹ * r ^ (-(((q : ℝ) - 1) / (q : ℝ))))

private theorem psi_lt_one_of_pos {n m d : ℕ} (hd : 1 ≤ d) (hdm : d ≤ m) (hnm : 10 * m ≤ n) :
    psi n m d < 1 := by
  have hm1 : 1 ≤ m := hd.trans hdm
  have hn : 10 ≤ n := by omega
  induction d generalizing n m with
  | zero => omega
  | succ d ih =>
    rw [psi_succ]
    have hstep : (m : ℝ) / ((n.choose 2 : ℕ) : ℝ) < 1 := by
      have hc2 : m < n.choose 2 := by
        rw [Nat.choose_two_right]
        have : n * (n - 1) ≥ 9 * n := by
          rw [mul_comm]; exact Nat.mul_le_mul_right n (by omega)
        omega
      have hc2_pos : (0 : ℝ) < (n.choose 2 : ℕ) := by exact_mod_cast (show 0 < n.choose 2 by omega)
      rw [div_lt_one hc2_pos]
      exact_mod_cast hc2
    cases d with
    | zero => simpa only [psi_zero, mul_one] using hstep
    | succ d' =>
      have hle : psi (n - 2) (m - 1) (d' + 1) < 1 :=
        ih (by omega) (by omega) (by omega) (by omega) (by omega)
      have hpos : 0 ≤ (m : ℝ) / ((n.choose 2 : ℕ) : ℝ) := by positivity
      have hpos2 : 0 ≤ psi (n - 2) (m - 1) (d' + 1) := (psi_pos (by omega) (by omega)).le
      nlinarith

private theorem expect_prod_monomialEval {m k : ℕ} (hmn : 2 * m ≤ Fintype.card U)
    (t : Fin k → Finset (Edge U)) :
    let E := univ.biUnion t
    𝔼 y : LabeledMatching U m, (∏ j : Fin k, monomialEval (t j) y) =
      if (∀ e ∈ E, Even (univ.filter fun j : Fin k => e ∈ t j).card) ∧
          IsMatching E ∧ E.card ≤ m then
        psi (Fintype.card U) m E.card
      else 0 := by
  intro E
  have : Nonempty (LabeledMatching U m) := nonempty_labeledMatching_of_le U hmn
  by_cases heven : ∀ e ∈ E, Even (univ.filter fun j : Fin k => e ∈ t j).card
  · -- Rewrite `∏ j, monomialEval (t j) y = if E ⊆ supp y.toFun then 1 else 0`
    have hprod_eq (y : LabeledMatching U m) :
        ∏ j : Fin k, monomialEval (t j) y = if E ⊆ supp y.toFun then (1 : ℝ) else 0 := by
      have hswap : ∏ j : Fin k, monomialEval (t j) y =
          ∏ e ∈ E, ((y.toFun e).toReal) ^ (univ.filter fun j : Fin k => e ∈ t j).card := by
        simp only [monomialEval_apply]
        have hext (j : Fin k) : ∏ e ∈ t j, (y.toFun e).toReal =
            ∏ e ∈ E, if e ∈ t j then (y.toFun e).toReal else 1 := by
          rw [← Finset.prod_filter_mul_prod_filter_not E (fun e => e ∈ t j)]
          have hflt : E.filter (fun e => e ∈ t j) = t j := by
            ext e; simp only [mem_filter, E, mem_biUnion, mem_univ, true_and]
            exact ⟨fun h => h.2, fun h => ⟨⟨j, h⟩, h⟩⟩
          have h1 :
              ∏ e ∈ E.filter (fun e => e ∈ t j), (if e ∈ t j then (y.toFun e).toReal else 1) =
                ∏ e ∈ t j, (y.toFun e).toReal := by
            rw [hflt]; refine prod_congr rfl fun e he => by simp [he]
          have h2 :
              ∏ e ∈ E.filter (fun e => e ∉ t j), (if e ∈ t j then (y.toFun e).toReal else 1) = 1 :=
            prod_eq_one fun e he => by simp [(mem_filter.mp he).2]
          rw [h1, h2, mul_one]
        simp_rw [hext]
        rw [Finset.prod_comm]
        refine prod_congr rfl fun e _ => ?_
        rw [← Finset.prod_filter_mul_prod_filter_not univ (fun j => e ∈ t j)]
        have h1 : ∏ j ∈ univ.filter (fun j => e ∈ t j),
            (if e ∈ t j then (y.toFun e).toReal else 1) =
            (y.toFun e).toReal ^ (univ.filter fun j => e ∈ t j).card := by
          rw [← prod_const]
          exact prod_congr rfl fun j hj => by simp [(mem_filter.mp hj).2]
        have h2 : ∏ j ∈ univ.filter (fun j => e ∉ t j),
            (if e ∈ t j then (y.toFun e).toReal else 1) = 1 :=
          prod_eq_one fun j hj => by simp [(mem_filter.mp hj).2]
        rw [h1, h2, mul_one]
      rw [hswap]
      by_cases hsub : E ⊆ supp y.toFun
      · simp only [hsub, ↓reduceIte]
        refine prod_eq_one fun e he => ?_
        have hne : y.toFun e ≠ .zero := mem_supp.mp (hsub he)
        have hev := heven e he
        cases hy : y.toFun e
        · simp [EdgeLabel.toReal_neg, hev.neg_one_pow]
        · exact absurd hy hne
        · simp [EdgeLabel.toReal_pos]
      · simp only [hsub, ↓reduceIte]
        rw [Finset.not_subset] at hsub
        obtain ⟨e, heE, hen⟩ := hsub
        have hz : y.toFun e = .zero := by by_contra hne; exact hen (mem_supp.mpr hne)
        have hpos : 0 < (univ.filter fun j : Fin k => e ∈ t j).card := by
          rcases mem_biUnion.mp heE with ⟨j, _, hj⟩
          exact card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
        exact prod_eq_zero heE (by simp [hz, zero_pow hpos.ne'])
    simp_rw [hprod_eq]
    by_cases hEm : IsMatching E ∧ E.card ≤ m
    · rw [ite_eq_left_iff.mpr fun h => absurd ⟨heven, hEm⟩ h]
      rw [Fintype.expect_eq_sum_div_card, Finset.sum_boole,
        card_filter_supset_labeledMatching_div hEm.1 hEm.2 hmn]
    · rw [ite_eq_right_iff.mpr fun h => absurd h.2 hEm]
      have hzero (y : LabeledMatching U m) : ¬(E ⊆ supp y.toFun) := by
        intro hsub
        apply hEm
        exact ⟨y.isMatching_supp.subset hsub, (card_le_card hsub).trans y.card_supp.le⟩
      simp [hzero]
  · rw [ite_eq_right_iff.mpr fun h => absurd h.1 heven]
    push Not at heven
    obtain ⟨e₀, _, ho⟩ := heven
    -- Flip sign of `e₀` on `y`
    let flip : LabeledMatching U m ≃ LabeledMatching U m :=
      Equiv.ofBijective
        (fun y =>
          { toFun := fun e => if e = e₀ then
                match y.toFun e with | .neg => .pos | .zero => .zero | .pos => .neg
              else y.toFun e
            isMatching_supp := by
              have hs : supp (fun e => if e = e₀ then
                  match y.toFun e with | .neg => .pos | .zero => .zero | .pos => .neg
                else y.toFun e) = supp y.toFun := by
                ext e; simp only [mem_supp]; split_ifs
                · cases y.toFun e <;> decide
                · rfl
              rw [hs]; exact y.isMatching_supp
            card_supp := by
              have hs : supp (fun e => if e = e₀ then
                  match y.toFun e with | .neg => .pos | .zero => .zero | .pos => .neg
                else y.toFun e) = supp y.toFun := by
                ext e; simp only [mem_supp]; split_ifs
                · cases y.toFun e <;> decide
                · rfl
              rw [hs]; exact y.card_supp })
        (Function.Involutive.bijective fun y => by
          ext e; simp only; split_ifs
          · cases y.toFun e <;> rfl
          · rfl)
    have hneg (y : LabeledMatching U m) :
        ∏ j : Fin k, monomialEval (t j) (flip y) = -(∏ j : Fin k, monomialEval (t j) y) := by
      have hmul (j : Fin k) :
          monomialEval (t j) (flip y) =
            (if e₀ ∈ t j then (-1 : ℝ) else 1) * monomialEval (t j) y := by
        simp only [monomialEval_apply]
        by_cases hmem : e₀ ∈ t j
        · simp only [hmem, ↓reduceIte]
          rw [← mul_prod_erase (t j) _ hmem,
            ← mul_prod_erase (t j) (fun e => (y.toFun e).toReal) hmem]
          have h0 : ((flip y).toFun e₀).toReal = -(y.toFun e₀).toReal := by
            dsimp only [flip, Equiv.ofBijective_apply]
            simp only [↓reduceIte]
            cases y.toFun e₀ <;> norm_num
          have hrest : ∏ e ∈ (t j).erase e₀, ((flip y).toFun e).toReal =
              ∏ e ∈ (t j).erase e₀, (y.toFun e).toReal := by
            refine prod_congr rfl fun e he => ?_
            dsimp only [flip, Equiv.ofBijective_apply]
            simp [ne_of_mem_erase he]
          rw [h0, hrest]; ring
        · simp only [hmem, ↓reduceIte, one_mul]
          refine prod_congr rfl fun e he => ?_
          dsimp only [flip, Equiv.ofBijective_apply]
          have hne : e ≠ e₀ := fun heq => hmem (heq ▸ he)
          simp [hne]
      simp_rw [hmul, prod_mul_distrib]
      have hsign : ∏ j : Fin k, (if e₀ ∈ t j then (-1 : ℝ) else 1) =
          (-1 : ℝ) ^ (univ.filter fun j : Fin k => e₀ ∈ t j).card := by
        rw [← Finset.prod_filter_mul_prod_filter_not univ (fun j => e₀ ∈ t j)]
        have h1 : ∏ j ∈ univ.filter (fun j => e₀ ∈ t j), (if e₀ ∈ t j then (-1 : ℝ) else 1) =
            (-1 : ℝ) ^ (univ.filter fun j => e₀ ∈ t j).card := by
          rw [← prod_const]; exact prod_congr rfl fun j hj => by simp [(mem_filter.mp hj).2]
        have h2 : ∏ j ∈ univ.filter (fun j => e₀ ∉ t j), (if e₀ ∈ t j then (-1 : ℝ) else 1) = 1 :=
          prod_eq_one fun j hj => by simp [(mem_filter.mp hj).2]
        rw [h1, h2, mul_one]
      rw [hsign, ho.neg_one_pow]; ring
    have hsum : 𝔼 y : LabeledMatching U m, (∏ j : Fin k, monomialEval (t j) y) =
        𝔼 y : LabeledMatching U m, -(∏ j : Fin k, monomialEval (t j) y) := by
      calc 𝔼 y : LabeledMatching U m, (∏ j : Fin k, monomialEval (t j) y)
          = 𝔼 y : LabeledMatching U m, (∏ j : Fin k, monomialEval (t j) (flip y)) :=
            (Fintype.expect_equiv flip _ _ fun _ => rfl).symm
        _ = 𝔼 y : LabeledMatching U m, -(∏ j : Fin k, monomialEval (t j) y) :=
            expect_congr rfl fun y _ => hneg y
    rw [expect_neg_distrib] at hsum
    linarith

private theorem sparseExpect_prod_monomial {k : ℕ} (p : ℝ) (t : Fin k → Finset (Edge U)) :
    let E := univ.biUnion t
    sparseExpect p (fun z => ∏ j : Fin k, ∏ e ∈ t j, (z e).toReal) =
      if ∀ e ∈ E, Even (univ.filter fun j : Fin k => e ∈ t j).card then
        p ^ E.card
      else 0 := by
  intro E
  have hfun (z : Edge U → EdgeLabel) :
      ∏ j : Fin k, ∏ e ∈ t j, (z e).toReal =
        ∏ e : Edge U, (z e).toReal ^ (univ.filter fun j : Fin k => e ∈ t j).card := by
    have hext (j : Fin k) : ∏ e ∈ t j, (z e).toReal =
        ∏ e : Edge U, if e ∈ t j then (z e).toReal else 1 := by
      rw [← Finset.prod_filter_mul_prod_filter_not univ (fun e => e ∈ t j)]
      have hflt : univ.filter (fun e => e ∈ t j) = t j := by ext; simp
      have h1 : ∏ e ∈ univ.filter (fun e => e ∈ t j), (if e ∈ t j then (z e).toReal else 1) =
          ∏ e ∈ t j, (z e).toReal := by
        rw [hflt]; refine prod_congr rfl fun e he => by simp [he]
      have h2 : ∏ e ∈ univ.filter (fun e => e ∉ t j), (if e ∈ t j then (z e).toReal else 1) = 1 :=
        prod_eq_one fun e he => by simp [(mem_filter.mp he).2]
      rw [h1, h2, mul_one]
    simp_rw [hext]
    rw [Finset.prod_comm]
    refine prod_congr rfl fun e _ => ?_
    rw [← Finset.prod_filter_mul_prod_filter_not univ (fun j => e ∈ t j)]
    have h1 : ∏ j ∈ univ.filter (fun j => e ∈ t j), (if e ∈ t j then (z e).toReal else 1) =
        (z e).toReal ^ (univ.filter fun j => e ∈ t j).card := by
      rw [← prod_const]; exact prod_congr rfl fun j hj => by simp [(mem_filter.mp hj).2]
    have h2 : ∏ j ∈ univ.filter (fun j => e ∉ t j), (if e ∈ t j then (z e).toReal else 1) = 1 :=
      prod_eq_one fun j hj => by simp [(mem_filter.mp hj).2]
    rw [h1, h2, mul_one]
  simp_rw [hfun]
  rw [sparseExpect_prod_pow]
  by_cases heven : ∀ e ∈ E, Even (univ.filter fun j : Fin k => e ∈ t j).card
  · rw [ite_eq_left_iff.mpr fun h => absurd heven h]
    rw [← Finset.prod_filter_mul_prod_filter_not univ (fun e => e ∈ E)]
    have hflt : univ.filter (fun e => e ∈ E) = E := by ext; simp
    have h1 : ∏ e ∈ univ.filter (fun e => e ∈ E),
        (if (univ.filter fun j : Fin k => e ∈ t j).card = 0 then (1 : ℝ)
         else if Even (univ.filter fun j : Fin k => e ∈ t j).card then p else 0) = p ^ E.card := by
      rw [hflt, ← prod_const]
      refine prod_congr rfl fun e he => ?_
      have hpos : (univ.filter fun j : Fin k => e ∈ t j).card ≠ 0 := by
        rcases mem_biUnion.mp he with ⟨j, _, hj⟩
        exact (card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩).ne'
      simp [hpos, heven e he]
    have h2 : ∏ e ∈ univ.filter (fun e => e ∉ E),
        (if (univ.filter fun j : Fin k => e ∈ t j).card = 0 then (1 : ℝ)
         else if Even (univ.filter fun j : Fin k => e ∈ t j).card then p else 0) = 1 := by
      refine prod_eq_one fun e he => ?_
      have h0 : (univ.filter fun j : Fin k => e ∈ t j).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro j _ hj
        exact (mem_filter.mp he).2 (mem_biUnion.mpr ⟨j, mem_univ _, hj⟩)
      simp [h0]
    rw [h1, h2, mul_one]
  · rw [ite_eq_right_iff.mpr fun h => absurd h heven]
    push Not at heven
    obtain ⟨e₀, he₀, hodd⟩ := heven
    have hpos : (univ.filter fun j : Fin k => e₀ ∈ t j).card ≠ 0 := by
      rcases mem_biUnion.mp he₀ with ⟨j, _, hj⟩
      exact (card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩).ne'
    refine prod_eq_zero (mem_univ e₀) ?_
    simp [hpos, Nat.not_even_iff_odd.mpr hodd]

/-- **Lemma 4.11** (`global_hypercontractivity.tex:290-350`, `lem:derivative-based-inequality`,
Derivative-based hypercontractivity): for `|U| ≥ 10 m`, `m ≥ 10 (d + 1)`, `r > 0`, integer `q ≥ 1`,
and `f ∈ 𝒞^{U, m, d}`, if every `S ∈ ℳ_{U, ≤ d}` satisfies `r^{-|S|} ‖D_S f‖₂ ≤ B`, then
`‖f‖_{2q}^{2q} ≤ 2^d ρ^{-2dq} ‖f‖₂² B^{2q-2}` with `ρ = derivRho r q`. -/
theorem derivative_based_hypercontractivity {m d q : ℕ} {r B : ℝ}
    (hnm : 10 * m ≤ Fintype.card U) (hmd : 10 * (d + 1) ≤ m)
    (hr : 0 < r) (hq : 1 ≤ q) (hB0 : 0 ≤ B)
    {f : LabeledMatching U m → ℝ} (hf : f ∈ levelSubspace U m d)
    (hB : ∀ (S : Finset (Edge U)) (hS : IsMatching S) (_ : S.card ≤ d) (hSm : S.card ≤ m),
      r ^ (-(S.card : ℝ)) * Cslib.lpNorm 2 (discreteDeriv hS hSm f) ≤ B) :
    Cslib.lpNorm (2 * (q : ℝ)) f ^ (2 * q) ≤
      (2 : ℝ) ^ d * (derivRho r q) ^ (-(2 * (d : ℝ) * (q : ℝ))) *
        Cslib.lpNorm 2 f ^ 2 * B ^ (2 * q - 2) := by
  have hdm : d ≤ m := by omega
  have hmn : 2 * m ≤ Fintype.card U := by omega
  have : Nonempty (LabeledMatching U m) := nonempty_labeledMatching_of_le U hmn
  have h2q_pos : (0 : ℝ) < 2 * (q : ℝ) := by positivity
  have hlhs_pow : Cslib.lpNorm (2 * (q : ℝ)) f ^ (2 * q) =
      𝔼 y : LabeledMatching U m, f y ^ (2 * q) := by
    rw [← Real.rpow_natCast (Cslib.lpNorm (2 * (q : ℝ)) f) (2 * q)]
    push_cast
    rw [Cslib.lpNorm_rpow h2q_pos.ne']
    refine expect_congr rfl fun y _ => ?_
    rw [show (2 : ℝ) * (q : ℝ) = ((2 * q : ℕ) : ℝ) by push_cast; rfl,
      Real.rpow_natCast, (even_two_mul q).pow_abs]
  rw [hlhs_pow, Cslib.lpNorm_two_sq]
  -- Base case `d = 0`: `f` is constant
  by_cases hd0 : d = 0
  · subst hd0
    have hf0 : ∀ y, f y = innerProd f (matchingChar ∅) := by
      intro y
      have hproj := congrFun (levelProj_eq_self_of_mem hdm hmn hf) y
      rw [← hproj, levelProj_apply]
      have hm0 : matchings U 0 = {∅} := by
        ext M
        simp only [mem_matchings, mem_singleton, card_eq_zero]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ isMatching_empty, h⟩⟩
      rw [hm0, sum_singleton]
      simp [matchingChar_apply, monomialEval_apply]
    set c₀ := innerProd f (matchingChar (m := m) ∅)
    have h0m : (∅ : Finset (Edge U)).card ≤ m := by simp
    have hD0 : Cslib.lpNorm 2 (discreteDeriv (m := m) isMatching_empty h0m f) = |c₀| := by
      rw [Cslib.lpNorm_two]
      have hval (y : RestrictedMatching U m ∅) :
          discreteDeriv isMatching_empty h0m f y = c₀ := by
        rw [discreteDeriv_apply]
        have : ∀ z : (∅ : Finset (Edge U)) → Bool,
            signProd ∅ z * f (embedMatching isMatching_empty h0m y z) = c₀ := fun z => by
          rw [hf0, signProd_apply, Fintype.prod_empty, one_mul]
        simp_rw [this]
        exact Fintype.expect_const c₀
      have : Nonempty (RestrictedMatching U m ∅) :=
        nonempty_labeledMatching_of_le _ (by
          rw [card_compl_incidentVertices isMatching_empty]; simpa using hmn)
      simp_rw [hval]
      rw [Fintype.expect_const]
      exact Real.sqrt_sq_eq_abs c₀
    have hcB : |c₀| ≤ B := by
      have h0 := hB ∅ isMatching_empty (by simp) h0m
      simpa only [card_empty, Nat.cast_zero, neg_zero, Real.rpow_zero, one_mul, hD0] using h0
    simp only [hf0, Fintype.expect_const, pow_zero, Nat.cast_zero, mul_zero, zero_mul, neg_zero,
      Real.rpow_zero, one_mul]
    have hsplit : c₀ ^ (2 * q) = c₀ ^ 2 * |c₀| ^ (2 * q - 2) := by
      rw [← (even_two_mul q).pow_abs, ← sq_abs, ← pow_add]
      congr 1; omega
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hcB _) (sq_nonneg _)
  -- Main case `d ≥ 1`
  have hd1 : 1 ≤ d := by omega
  set p : ℝ := (psi (Fintype.card U) m d) ^ ((d : ℝ)⁻¹) with hp_def
  have hpsi_pos : 0 < psi (Fintype.card U) m d := psi_pos hdm hmn
  have hpsi_lt1 : psi (Fintype.card U) m d < 1 := psi_lt_one_of_pos hd1 hdm hnm
  have hp0 : 0 < p := Real.rpow_pos_of_pos hpsi_pos _
  have hp1 : p < 1 := Real.rpow_lt_one hpsi_pos.le hpsi_lt1 (by positivity)
  have hp_pow_d : p ^ d = psi (Fintype.card U) m d := by
    rw [hp_def, ← Real.rpow_natCast, ← Real.rpow_mul hpsi_pos.le,
      inv_mul_cancel₀ (by positivity : (d : ℝ) ≠ 0), Real.rpow_one]
  set ρ := derivRho r q
  have hρ0 : 0 < ρ := by
    simp only [ρ, derivRho]
    refine mul_pos (by positivity) (lt_min (by positivity) (by positivity))
  have hρ_le1 : ρ ≤ (1 / (4 * Real.sqrt 2)) * (q : ℝ) ^ (-(1 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
  have hρ_le2 : ρ ≤ (1 / (4 * Real.sqrt 2)) * ((q : ℝ)⁻¹ * r ^ (-(((q : ℝ) - 1) / (q : ℝ)))) :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
  have hρ_hi : ρ < 1 / (3 * Real.sqrt (2 * (q : ℝ))) := by
    have h1 : (1 / (4 * Real.sqrt 2)) * (q : ℝ) ^ (-(1 / 2 : ℝ)) =
        1 / (4 * Real.sqrt (2 * (q : ℝ))) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by positivity),
        ← Real.sqrt_eq_rpow]
      field_simp
    have h2 : 1 / (4 * Real.sqrt (2 * (q : ℝ))) < 1 / (3 * Real.sqrt (2 * (q : ℝ))) := by
      rw [one_div_lt_one_div (by positivity) (by positivity)]
      linarith [Real.sqrt_pos.mpr h2q_pos]
    exact hρ_le1.trans_lt (h1 ▸ h2)
  -- Coefficients `a_M` and nonneg-coefficient twin `g`
  let a : Finset (Edge U) → ℝ := fun M =>
    innerProd f (matchingChar M) * (psi (Fintype.card U) m d) ^ (-(1 / 2 : ℝ))
  let g : LabeledMatching U m → ℝ := fun y =>
    ∑ M ∈ matchings U d, |a M| * monomialEval M y
  have hg_coeff (M : Finset (Edge U)) (hM : M ∈ matchings U d) :
      innerProd g (matchingChar M) * (psi (Fintype.card U) m d) ^ (-(1 / 2 : ℝ)) = |a M| := by
    have hMLe : M ∈ matchingsLe U m :=
      mem_matchingsLe.mpr ⟨(mem_matchings.mp hM).1, (mem_matchings.mp hM).2.le.trans hdm⟩
    have hg_in : innerProd g (matchingChar M) =
      |a M| * (psi (Fintype.card U) m d) ^ (1 / 2 : ℝ) := by
      rw [innerProd_eq]
      simp only [g, Finset.sum_mul]
      rw [Finset.expect_sum_comm]
      have hterm (M' : Finset (Edge U)) (hM' : M' ∈ matchings U d) :
          𝔼 y : LabeledMatching U m, |a M'| * monomialEval M' y * matchingChar M y =
            |a M'| * (psi (Fintype.card U) m d) ^ (1 / 2 : ℝ) * (if M' = M then 1 else 0) := by
        have hM'Le : M' ∈ matchingsLe U m :=
          mem_matchingsLe.mpr ⟨(mem_matchings.mp hM').1, (mem_matchings.mp hM').2.le.trans hdm⟩
        have h1 : 𝔼 y : LabeledMatching U m, |a M'| * monomialEval M' y * matchingChar M y =
            |a M'| * (psi (Fintype.card U) m d) ^ (-(1 / 2 : ℝ)) *
              𝔼 y : LabeledMatching U m, monomialEval M' y * monomialEval M y := by
          simp only [matchingChar_apply, (mem_matchings.mp hM).2, Finset.mul_expect]
          refine expect_congr rfl fun y _ => by ring
        rw [h1, expect_monomialEval_mul hM'Le hmn]
        split_ifs with heq
        · rw [(mem_matchings.mp hM').2, mul_one, mul_assoc]
          congr 1
          conv_lhs => arg 2; rw [← Real.rpow_one (psi (Fintype.card U) m d)]
          rw [← Real.rpow_add hpsi_pos]; norm_num
        · simp
      rw [sum_congr rfl hterm]
      simp [hM]
    rw [hg_in, mul_assoc, ← Real.rpow_add hpsi_pos, show (1 / 2 : ℝ) + -(1 / 2 : ℝ) = 0 by norm_num,
      Real.rpow_zero, mul_one]
  -- Step 1 (Eq. 4.1): `𝔼_y[f(y)^{2q}] ≤ 𝔼_z[g̃(z)^{2q}]`
  have hstep1 : 𝔼 y : LabeledMatching U m, f y ^ (2 * q) ≤
      sparseExpect p fun z => (MvPolynomial.eval (fun e => (z e).toReal) (formalPoly d g)) ^ (2 * q)
        := by
    have hf_exp (y : LabeledMatching U m) :
        f y = ∑ M ∈ matchings U d, a M * monomialEval M y := by
      have hproj := congrFun (levelProj_eq_self_of_mem hdm hmn hf) y
      rw [← hproj, levelProj_apply]
      refine sum_congr rfl fun M hM => ?_
      simp only [a, matchingChar_apply, (mem_matchings.mp hM).2]; ring
    have hg_poly (z : Edge U → EdgeLabel) :
        MvPolynomial.eval (fun e => (z e).toReal) (formalPoly d g) =
          ∑ M ∈ matchings U d, |a M| * ∏ e ∈ M, (z e).toReal := by
      simp only [formalPoly_eq, map_sum, map_mul, MvPolynomial.eval_C, map_prod,
        MvPolynomial.eval_X]
      exact sum_congr rfl fun M hM => by rw [hg_coeff M hM]
    simp_rw [hf_exp, hg_poly, Finset.sum_pow', Finset.prod_mul_distrib]
    rw [Finset.expect_sum_comm, sparseExpect_sum]
    refine sum_le_sum fun t ht => ?_
    have hL : 𝔼 y : LabeledMatching U m,
        (∏ j : Fin (2 * q), a (t j)) * (∏ j : Fin (2 * q), monomialEval (t j) y) =
        (∏ j : Fin (2 * q), a (t j)) *
          𝔼 y : LabeledMatching U m, ∏ j : Fin (2 * q), monomialEval (t j) y :=
      (Finset.mul_expect _ _ _).symm
    have hR : sparseExpect p (fun z =>
        (∏ j : Fin (2 * q), |a (t j)|) * (∏ j : Fin (2 * q), ∏ e ∈ t j, (z e).toReal)) =
        (∏ j : Fin (2 * q), |a (t j)|) *
          sparseExpect p (fun z => ∏ j : Fin (2 * q), ∏ e ∈ t j, (z e).toReal) :=
      sparseExpect_mul_left p _ _
    rw [hL, hR, expect_prod_monomialEval hmn, sparseExpect_prod_monomial]
    have habs_le : ∏ j : Fin (2 * q), a (t j) ≤ ∏ j : Fin (2 * q), |a (t j)| := by
      rw [← Finset.abs_prod]
      exact le_abs_self _
    have hprod_nonneg : 0 ≤ ∏ j : Fin (2 * q), |a (t j)| := prod_nonneg fun _ _ => abs_nonneg _
    set E := univ.biUnion t
    split_ifs with h1 h2 h2
    · have hdE : d ≤ E.card := by
        have h0 : t ⟨0, by omega⟩ ∈ matchings U d := Fintype.mem_piFinset.mp ht _
        have hsub : t ⟨0, by omega⟩ ⊆ E := subset_biUnion_of_mem t (mem_univ _)
        rw [← (mem_matchings.mp h0).2]
        exact card_le_card hsub
      have hpsi_le : psi (Fintype.card U) m E.card ≤ p ^ E.card :=
        (approximate_product hnm hmd hd1).2 E.card hdE h1.2.2
      exact mul_le_mul habs_le hpsi_le (psi_pos h1.2.2 hmn).le hprod_nonneg
    · exact absurd h1.1 h2
    · rw [mul_zero]; exact mul_nonneg hprod_nonneg (pow_nonneg hp0.le _)
    · rw [mul_zero, mul_zero]
  -- Step 2 (Eq. 4.2): for every `S ∈ matchingsLe U d`, compute `‖D_S f‖₂²` and compare with
  -- `𝔼_z[(D̃_S g̃(z))²]`
  have hderiv_sq (S : Finset (Edge U)) (hS : S ∈ matchingsLe U d) :
      let hSm : S.card ≤ m := (mem_matchingsLe.mp hS).2.trans hdm
      Cslib.lpNorm 2 (discreteDeriv (mem_matchingsLe.mp hS).1 hSm f) ^ 2 =
        psi (Fintype.card U) m d * (psi (Fintype.card U) m S.card)⁻¹ *
          ∑ M ∈ (matchings U d).filter (S ⊆ ·), a M ^ 2 := by
    intro hSm
    have hSm_m := (mem_matchingsLe.mp hS).1
    have hSd := (mem_matchingsLe.mp hS).2
    have hrem : 2 * (m - S.card) ≤ Fintype.card {u : U // u ∉ incidentVertices S} := by
      rw [card_compl_incidentVertices hSm_m]; omega
    have hD_proj : discreteDeriv hSm_m hSm f =
        levelProj (d - S.card) (discreteDeriv hSm_m hSm f) := by
      conv_lhs => rw [← levelProj_eq_self_of_mem hdm hmn hf]
      exact derivative_projection_commute hSm_m hSd hdm hmn f
    rw [Cslib.lpNorm_two_sq, hD_proj, expect_sq_levelProj (by omega) hrem, Finset.mul_sum]
    refine Finset.sum_bij (fun T _ => S ∪ T.map (liftEdgeEmb fun u => u ∉ incidentVertices S))
      ?_ ?_ ?_ ?_
    · intro T hT
      have hdisj : Disjoint S (T.map (liftEdgeEmb fun u => u ∉ incidentVertices S)) := by
        rw [Finset.disjoint_left]; intro e heS heT
        rcases mem_map.mp heT with ⟨e', _, rfl⟩
        rw [liftEdgeEmb_apply] at heS
        rcases e' with ⟨x', hx'⟩
        induction x' using Sym2.ind with
        | _ u v =>
          have hu : u.1 ∈ (liftEdge ⟨s(u, v), hx'⟩).1 := by rw [liftEdge_mk]; simp
          exact u.2 (mem_incidentVertices.mpr ⟨_, heS, hu⟩)
      refine mem_filter.mpr ⟨mem_matchings.mpr ⟨?_, ?_⟩, subset_union_left⟩
      · intro e₁ h₁ e₂ h₂ hne u hu₁ hu₂
        rcases mem_union.mp h₁ with h₁S | h₁T <;> rcases mem_union.mp h₂ with h₂S | h₂T
        · exact hSm_m e₁ h₁S e₂ h₂S hne u hu₁ hu₂
        · rcases mem_map.mp h₂T with ⟨e₂', _, rfl⟩
          rw [liftEdgeEmb_apply] at hu₂
          exact ((mem_liftEdge_iff e₂' u).mp hu₂).1 (mem_incidentVertices.mpr ⟨e₁, h₁S, hu₁⟩)
        · rcases mem_map.mp h₁T with ⟨e₁', _, rfl⟩
          rw [liftEdgeEmb_apply] at hu₁
          exact ((mem_liftEdge_iff e₁' u).mp hu₁).1 (mem_incidentVertices.mpr ⟨e₂, h₂S, hu₂⟩)
        · rcases mem_map.mp h₁T with ⟨e₁', he₁', rfl⟩
          rcases mem_map.mp h₂T with ⟨e₂', he₂', rfl⟩
          rw [liftEdgeEmb_apply] at hu₁ hu₂
          obtain ⟨hu, hu₁'⟩ := (mem_liftEdge_iff e₁' u).mp hu₁
          obtain ⟨_, hu₂'⟩ := (mem_liftEdge_iff e₂' u).mp hu₂
          exact (mem_matchings.mp hT).1 e₁' he₁' e₂' he₂' (fun h => hne (by rw [h])) ⟨u,
            hu⟩ hu₁' hu₂'
      · rw [card_union_of_disjoint hdisj, card_map, (mem_matchings.mp hT).2, Nat.add_sub_of_le hSd]
    · intro T₁ _ T₂ _ h
      ext e'
      have hnotS : liftEdge e' ∉ S := by
        intro hm; rcases e' with ⟨x', hx'⟩
        induction x' using Sym2.ind with
        | _ u v => exact u.2 (mem_incidentVertices.mpr ⟨_, hm, by rw [liftEdge_mk]; simp⟩)
      have hmem := Finset.ext_iff.mp h (liftEdge e')
      simp only [mem_union, mem_map, liftEdgeEmb_apply, hnotS, false_or] at hmem
      constructor
      · intro he'
        rcases hmem.mp ⟨e', he', rfl⟩ with ⟨e'', he'', heq⟩
        exact liftEdge_injective heq ▸ he''
      · intro he'
        rcases hmem.mpr ⟨e', he', rfl⟩ with ⟨e'', he'', heq⟩
        exact liftEdge_injective heq ▸ he''
    · intro M hM
      rcases mem_filter.mp hM with ⟨hMd, hSM⟩
      refine ⟨pullBackDiff S M, ?_, ?_⟩
      · rw [mem_matchings]
        exact ⟨isMatching_pullBackDiff (mem_matchings.mp hMd).1, by
          rw [card_pullBackDiff (mem_matchings.mp hMd).1 hSM, (mem_matchings.mp hMd).2]⟩
      · rw [map_pullBackDiff (mem_matchings.mp hMd).1 hSM, Finset.union_sdiff_of_subset hSM]
    · intro T hT
      rw [innerProd_discreteDeriv_matchingChar hSm_m hSd hdm hmn f hT]
      simp only [a, mul_pow]
      have hpsiS_pos : 0 < psi (Fintype.card U) m S.card := psi_pos hSm hmn
      have hsq1 : ((psi (Fintype.card U) m S.card) ^ (-(1 / 2 : ℝ))) ^ 2 =
          (psi (Fintype.card U) m S.card)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hpsiS_pos.le]
        norm_num; exact Real.rpow_neg_one _
      have hsq2 : ((psi (Fintype.card U) m d) ^ (-(1 / 2 : ℝ))) ^ 2 =
          (psi (Fintype.card U) m d)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hpsi_pos.le]
        norm_num; exact Real.rpow_neg_one _
      rw [hsq1, hsq2]
      field_simp
  have hstep2 (S : Finset (Edge U)) (hS : S ∈ matchingsLe U d) :
      sparseExpect p (fun z =>
          (MvPolynomial.eval (fun e => (z e).toReal) (formalDeriv d S f)) ^ 2) =
        sparseExpect p (fun z =>
          (MvPolynomial.eval (fun e => (z e).toReal) (formalDeriv d S g)) ^ 2) := by
    rw [sparseExpect_formalDeriv_sq, sparseExpect_formalDeriv_sq]
    refine sum_congr rfl fun M hM => ?_
    rw [hg_coeff M (mem_filter.mp hM).1, sq_abs]
  have hstep2_le (S : Finset (Edge U)) (hS : S ∈ matchingsLe U d) :
      sparseExpect p (fun z =>
          (MvPolynomial.eval (fun e => (z e).toReal) (formalDeriv d S g)) ^ 2) ≤
        (2 : ℝ) ^ S.card *
          Cslib.lpNorm 2
            (discreteDeriv (mem_matchingsLe.mp hS).1
              ((mem_matchingsLe.mp hS).2.trans hdm) f) ^ 2 := by
    rw [← hstep2 S hS, sparseExpect_formalDeriv_sq, hderiv_sq S hS]
    have hSd := (mem_matchingsLe.mp hS).2
    have hpsiS_pos : 0 < psi (Fintype.card U) m S.card := psi_pos (hSd.trans hdm) hmn
    have hpsiS_le : psi (Fintype.card U) m S.card ≤ (2 * p) ^ S.card :=
      ((approximate_product hnm hmd hd1).1 S.card hSd).2
    have hsum_eq : ∑ M ∈ (matchings U d).filter (S ⊆ ·),
        (innerProd f (matchingChar M) * (psi (Fintype.card U) m d) ^ (-(1 / 2 : ℝ))) ^ 2 *
          p ^ (M.card - S.card) =
        p ^ (d - S.card) * ∑ M ∈ (matchings U d).filter (S ⊆ ·), a M ^ 2 := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun M hM => ?_
      rw [(mem_matchings.mp (mem_filter.mp hM).1).2]; simp only [a]; ring
    rw [hsum_eq, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _)
    rw [← hp_pow_d]
    have hpow : p ^ d = p ^ (d - S.card) * p ^ S.card := by
      rw [← pow_add, Nat.sub_add_cancel hSd]
    rw [hpow, ← div_eq_mul_inv, ← mul_div_assoc, le_div_iff₀ hpsiS_pos]
    calc p ^ (d - S.card) * psi (Fintype.card U) m S.card
        ≤ p ^ (d - S.card) * (2 * p) ^ S.card :=
          mul_le_mul_of_nonneg_left hpsiS_le (pow_nonneg hp0.le _)
      _ = 2 ^ S.card * (p ^ (d - S.card) * p ^ S.card) := by rw [mul_pow]; ring
  -- Step 3: apply Lemma 4.10 (`klm_hypercontractivity`) to `g` and simplify `β^{2q} q^{-q} r^{2q-2}
  -- ≤ 1`
  have hklm := klm_hypercontractivity (d := d) hp0 hp1 hq hρ0 hρ_hi g
  set β : ℝ := ρ * Real.sqrt (2 * (q : ℝ)) *
    (1 + 4 * ((q : ℝ) - 1) / Real.log (ρ⁻¹ * (2 * (q : ℝ)) ^ (-(1 / 2 : ℝ))))
  have hβ_nonneg : 0 ≤ β := by
    have hinv_ge4 : 4 ≤ ρ⁻¹ * (2 * (q : ℝ)) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg h2q_pos.le, ← Real.sqrt_eq_rpow, ← mul_inv,
        le_inv_comm₀ (by norm_num) (by positivity)]
      calc ρ * Real.sqrt (2 * (q : ℝ))
          ≤ (1 / (4 * Real.sqrt 2)) * (q : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt (2 * (q : ℝ)) :=
            mul_le_mul_of_nonneg_right hρ_le1 (Real.sqrt_nonneg _)
        _ = (4 : ℝ)⁻¹ := by
            rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by positivity),
              ← Real.sqrt_eq_rpow]; field_simp
    have hlog_ge1 : 1 ≤ Real.log (ρ⁻¹ * (2 * (q : ℝ)) ^ (-(1 / 2 : ℝ))) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hq1 : (0 : ℝ) ≤ (q : ℝ) - 1 := by linarith
    have : 0 ≤ 1 + 4 * ((q : ℝ) - 1) / Real.log (ρ⁻¹ * (2 * (q : ℝ)) ^ (-(1 / 2 : ℝ))) := by
      positivity
    exact mul_nonneg (by positivity) this
  have hβ_bound : β ^ (2 * q) * (q : ℝ) ^ (-(q : ℝ)) * r ^ (2 * q - 2) ≤ 1 := by
    have hinv_ge4 : 4 ≤ ρ⁻¹ * (2 * (q : ℝ)) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg h2q_pos.le, ← Real.sqrt_eq_rpow, ← mul_inv,
        le_inv_comm₀ (by norm_num) (by positivity)]
      calc ρ * Real.sqrt (2 * (q : ℝ))
          ≤ (1 / (4 * Real.sqrt 2)) * (q : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt (2 * (q : ℝ)) :=
            mul_le_mul_of_nonneg_right hρ_le1 (Real.sqrt_nonneg _)
        _ = (4 : ℝ)⁻¹ := by
            rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by positivity),
              ← Real.sqrt_eq_rpow]; field_simp
    have hlog_ge1 : 1 ≤ Real.log (ρ⁻¹ * (2 * (q : ℝ)) ^ (-(1 / 2 : ℝ))) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hq1 : (0 : ℝ) ≤ (q : ℝ) - 1 := by linarith
    have hc_le : 1 + 4 * ((q : ℝ) - 1) / Real.log (ρ⁻¹ * (2 * (q : ℝ)) ^ (-(1 / 2 : ℝ))) ≤
        4 * (q : ℝ) := by
      have hdiv : 4 * ((q : ℝ) - 1) / Real.log (ρ⁻¹ * (2 * (q : ℝ)) ^ (-(1 / 2 : ℝ))) ≤
          4 * ((q : ℝ) - 1) := div_le_self (by positivity) hlog_ge1
      linarith
    have hβ_le : β ≤ ρ * Real.sqrt (2 * (q : ℝ)) * (4 * (q : ℝ)) :=
      mul_le_mul_of_nonneg_left hc_le (by positivity)
    have hbase : β * (Real.sqrt (q : ℝ))⁻¹ * r ^ (((q : ℝ) - 1) / (q : ℝ)) ≤ 1 := by
      have h1 : β * (Real.sqrt (q : ℝ))⁻¹ ≤ 4 * Real.sqrt 2 * (q : ℝ) * ρ := by
        calc β * (Real.sqrt (q : ℝ))⁻¹
            ≤ ρ * Real.sqrt (2 * (q : ℝ)) * (4 * (q : ℝ)) * (Real.sqrt (q : ℝ))⁻¹ :=
              mul_le_mul_of_nonneg_right hβ_le (by positivity)
          _ = 4 * Real.sqrt 2 * (q : ℝ) * ρ := by
              rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; field_simp
      calc β * (Real.sqrt (q : ℝ))⁻¹ * r ^ (((q : ℝ) - 1) / (q : ℝ))
          ≤ (4 * Real.sqrt 2 * (q : ℝ) * ρ) * r ^ (((q : ℝ) - 1) / (q : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ (4 * Real.sqrt 2 * (q : ℝ) *
              ((1 / (4 * Real.sqrt 2)) * ((q : ℝ)⁻¹ * r ^ (-(((q : ℝ) - 1) / (q : ℝ)))))) *
              r ^ (((q : ℝ) - 1) / (q : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left hρ_le2 (by positivity)
        _ = 1 := by
            have hrc : r ^ (-(((q : ℝ) - 1) / (q : ℝ))) * r ^ (((q : ℝ) - 1) / (q : ℝ)) = 1 := by
              rw [← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero]
            calc (4 * Real.sqrt 2 * (q : ℝ) *
                  ((1 / (4 * Real.sqrt 2)) * ((q : ℝ)⁻¹ * r ^ (-(((q : ℝ) - 1) / (q : ℝ)))))) *
                  r ^ (((q : ℝ) - 1) / (q : ℝ))
                = (4 * Real.sqrt 2 * (q : ℝ) * (1 / (4 * Real.sqrt 2)) * (q : ℝ)⁻¹) *
                    (r ^ (-(((q : ℝ) - 1) / (q : ℝ))) * r ^ (((q : ℝ) - 1) / (q : ℝ))) := by ring
              _ = 4 * Real.sqrt 2 * (q : ℝ) * (1 / (4 * Real.sqrt 2)) * (q : ℝ)⁻¹ := by
                    rw [hrc, mul_one]
              _ = 1 := by field_simp
    have hpow2q : (β * (Real.sqrt (q : ℝ))⁻¹ * r ^ (((q : ℝ) - 1) / (q : ℝ))) ^ (2 * q) ≤ 1 := by
      calc _ ≤ (1 : ℝ) ^ (2 * q) := pow_le_pow_left₀ (by positivity) hbase _
        _ = 1 := one_pow _
    have heq : (β * (Real.sqrt (q : ℝ))⁻¹ * r ^ (((q : ℝ) - 1) / (q : ℝ))) ^ (2 * q) =
        β ^ (2 * q) * (q : ℝ) ^ (-(q : ℝ)) * r ^ (2 * q - 2) := by
      rw [mul_pow, mul_pow]
      have hq_term : ((Real.sqrt (q : ℝ))⁻¹) ^ (2 * q) = (q : ℝ) ^ (-(q : ℝ)) := by
        rw [inv_pow, pow_mul, Real.sq_sqrt (by positivity), Real.rpow_neg (by positivity),
          Real.rpow_natCast]
      have hr_term : (r ^ (((q : ℝ) - 1) / (q : ℝ))) ^ (2 * q) = r ^ (2 * q - 2) := by
        rw [← Real.rpow_natCast (r ^ _) (2 * q), ← Real.rpow_mul hr.le]
        have hexp : (((q : ℝ) - 1) / (q : ℝ)) * ((2 * q : ℕ) : ℝ) = ((2 * q - 2 : ℕ) : ℝ) := by
          have hsub : ((2 * q - 2 : ℕ) : ℝ) + 2 = 2 * (q : ℝ) := by
            exact_mod_cast (show 2 * q - 2 + 2 = 2 * q by omega)
          push_cast; field_simp; linarith
        rw [hexp, Real.rpow_natCast]
      rw [hq_term, hr_term]
    rwa [heq] at hpow2q
  -- Step 4: combine everything and double-count `∑_S Ψ(|U|, m, |S|) ‖D_S f‖₂² = 2^d ‖f‖₂²`
  have hsum_bound :
      ∑ S ∈ matchingsLe U d,
          β ^ (2 * q * S.card) * ((2 * (q : ℝ)) ^ (-(q : ℝ) * (S.card : ℝ))) *
            p ^ S.card *
            (sparseExpect p fun z =>
              (MvPolynomial.eval (fun e => (z e).toReal) (formalDeriv d S g)) ^ 2) ^ q ≤
        (2 : ℝ) ^ d * (𝔼 y : LabeledMatching U m, f y ^ 2) * B ^ (2 * q - 2) := by
    have hterm_le (S : Finset (Edge U)) (hS : S ∈ matchingsLe U d) :
        β ^ (2 * q * S.card) * ((2 * (q : ℝ)) ^ (-(q : ℝ) * (S.card : ℝ))) *
          p ^ S.card *
          (sparseExpect p fun z =>
            (MvPolynomial.eval (fun e => (z e).toReal) (formalDeriv d S g)) ^ 2) ^ q ≤
          (p ^ S.card * Cslib.lpNorm 2
            (discreteDeriv (mem_matchingsLe.mp hS).1 ((mem_matchingsLe.mp hS).2.trans hdm) f) ^ 2) *
            B ^ (2 * q - 2) := by
      set normD := Cslib.lpNorm 2
        (discreteDeriv (mem_matchingsLe.mp hS).1 ((mem_matchingsLe.mp hS).2.trans hdm) f)
      have hnormD0 : 0 ≤ normD := Cslib.lpNorm_nonneg _ _
      have hstep_pow := pow_le_pow_left₀
        (sparseExpect_nonneg hp0.le hp1.le fun _ => sq_nonneg _) (hstep2_le S hS) q
      have h2_cancel : ((2 * (q : ℝ)) ^ (-(q : ℝ) * (S.card : ℝ))) * ((2 : ℝ) ^ S.card) ^ q =
          ((q : ℝ) ^ (-(q : ℝ))) ^ S.card := by
        rw [← pow_mul, mul_comm S.card q, Real.mul_rpow (by norm_num) (by positivity),
          mul_right_comm, ← Real.rpow_natCast (2 : ℝ) (q * S.card), ← Real.rpow_add (by norm_num)]
        push_cast
        have hz : -(q : ℝ) * (S.card : ℝ) + (q : ℝ) * (S.card : ℝ) = 0 := by ring
        rw [hz, Real.rpow_zero, one_mul, ← Real.rpow_natCast ((q : ℝ) ^ (-(q : ℝ))) S.card,
          ← Real.rpow_mul (by positivity)]
      have hβS : β ^ (2 * q * S.card) * ((q : ℝ) ^ (-(q : ℝ))) ^ S.card *
          (r ^ (2 * q - 2)) ^ S.card ≤ 1 := by
        rw [pow_mul, ← mul_pow, ← mul_pow]
        calc _ ≤ (1 : ℝ) ^ S.card := pow_le_pow_left₀ (by positivity) hβ_bound _
          _ = 1 := one_pow _
      have hBD : (r ^ (-(S.card : ℝ)) * normD) ^ (2 * q - 2) ≤ B ^ (2 * q - 2) :=
        pow_le_pow_left₀ (by positivity)
          (hB S (mem_matchingsLe.mp hS).1 (mem_matchingsLe.mp hS).2
            ((mem_matchingsLe.mp hS).2.trans hdm)) _
      have hnorm_split : (normD ^ 2) ^ q =
          normD ^ 2 * (r ^ (2 * q - 2)) ^ S.card * (r ^ (-(S.card : ℝ)) * normD) ^ (2 * q - 2) := by
        rw [← pow_mul, mul_pow, ← pow_mul,
          ← Real.rpow_natCast (r ^ (-(S.card : ℝ))) (2 * q - 2), ← Real.rpow_mul hr.le,
          ← Real.rpow_natCast r ((2 * q - 2) * S.card)]
        have hrc : r ^ (((2 * q - 2) * S.card : ℕ) : ℝ) *
            r ^ (-(S.card : ℝ) * ((2 * q - 2 : ℕ) : ℝ)) = 1 := by
          rw [← Real.rpow_add hr]
          have hz : (((2 * q - 2) * S.card : ℕ) : ℝ) +
              -(S.card : ℝ) * ((2 * q - 2 : ℕ) : ℝ) = 0 := by push_cast; ring
          rw [hz, Real.rpow_zero]
        calc normD ^ (2 * q)
            = normD ^ 2 * normD ^ (2 * q - 2) := by rw [← pow_add]; congr 1; omega
          _ = normD ^ 2 * 1 * normD ^ (2 * q - 2) := by ring
          _ = normD ^ 2 * (r ^ (((2 * q - 2) * S.card : ℕ) : ℝ) *
                r ^ (-(S.card : ℝ) * ((2 * q - 2 : ℕ) : ℝ))) * normD ^ (2 * q - 2) := by rw [hrc]
          _ = _ := by ring
      calc β ^ (2 * q * S.card) * ((2 * (q : ℝ)) ^ (-(q : ℝ) * (S.card : ℝ))) * p ^ S.card *
              (sparseExpect p fun z =>
                (MvPolynomial.eval (fun e => (z e).toReal) (formalDeriv d S g)) ^ 2) ^ q
          ≤ β ^ (2 * q * S.card) * ((2 * (q : ℝ)) ^ (-(q : ℝ) * (S.card : ℝ))) * p ^ S.card *
              ((2 : ℝ) ^ S.card * normD ^ 2) ^ q :=
            mul_le_mul_of_nonneg_left hstep_pow (by positivity)
        _ = (β ^ (2 * q * S.card) * ((q : ℝ) ^ (-(q : ℝ))) ^ S.card *
              (r ^ (2 * q - 2)) ^ S.card) *
              (p ^ S.card * normD ^ 2) * (r ^ (-(S.card : ℝ)) * normD) ^ (2 * q - 2) := by
            rw [mul_pow ((2 : ℝ) ^ S.card) (normD ^ 2) q, hnorm_split]
            calc β ^ (2 * q * S.card) * ((2 * (q : ℝ)) ^ (-(q : ℝ) * (S.card : ℝ))) * p ^ S.card *
                  (((2 : ℝ) ^ S.card) ^ q *
                    (normD ^ 2 * (r ^ (2 * q - 2)) ^ S.card *
                      (r ^ (-(S.card : ℝ)) * normD) ^ (2 * q - 2)))
                = β ^ (2 * q * S.card) *
                    (((2 * (q : ℝ)) ^ (-(q : ℝ) * (S.card : ℝ))) * ((2 : ℝ) ^ S.card) ^ q) *
                    (r ^ (2 * q - 2)) ^ S.card * (p ^ S.card * normD ^ 2) *
                    (r ^ (-(S.card : ℝ)) * normD) ^ (2 * q - 2) := by ring
              _ = _ := by rw [h2_cancel]
        _ ≤ 1 * (p ^ S.card * normD ^ 2) * B ^ (2 * q - 2) := by
            have h1 : β ^ (2 * q * S.card) * ((q : ℝ) ^ (-(q : ℝ))) ^ S.card *
                (r ^ (2 * q - 2)) ^ S.card * (p ^ S.card * normD ^ 2) ≤
                  1 * (p ^ S.card * normD ^ 2) :=
              mul_le_mul_of_nonneg_right hβS (by positivity)
            exact mul_le_mul h1 hBD (by positivity) (by positivity)
        _ = (p ^ S.card * normD ^ 2) * B ^ (2 * q - 2) := by ring
    have hdouble :
        ∑ S ∈ matchingsLe U d,
          p ^ S.card *
            (if hS : S ∈ matchingsLe U d then
              Cslib.lpNorm 2 (discreteDeriv (mem_matchingsLe.mp hS).1
                ((mem_matchingsLe.mp hS).2.trans hdm) f) ^ 2
            else 0) ≤
          (2 : ℝ) ^ d * 𝔼 y : LabeledMatching U m, f y ^ 2 := by
      have h1 : ∑ S ∈ matchingsLe U d,
          p ^ S.card *
            (if hS : S ∈ matchingsLe U d then
              Cslib.lpNorm 2 (discreteDeriv (mem_matchingsLe.mp hS).1
                ((mem_matchingsLe.mp hS).2.trans hdm) f) ^ 2
            else 0) ≤
          ∑ S ∈ matchingsLe U d,
            ∑ M ∈ (matchings U d).filter (S ⊆ ·), psi (Fintype.card U) m d * a M ^ 2 := by
        refine sum_le_sum fun S hS => ?_
        simp only [dite_eq_left hS]
        have hpS : p ^ S.card ≤ psi (Fintype.card U) m S.card :=
          ((approximate_product hnm hmd hd1).1 S.card (mem_matchingsLe.mp hS).2).1
        have hpsiS_pos : 0 < psi (Fintype.card U) m S.card :=
          psi_pos ((mem_matchingsLe.mp hS).2.trans hdm) hmn
        calc p ^ S.card * Cslib.lpNorm 2 (discreteDeriv (mem_matchingsLe.mp hS).1
                ((mem_matchingsLe.mp hS).2.trans hdm) f) ^ 2
            ≤ psi (Fintype.card U) m S.card *
                Cslib.lpNorm 2 (discreteDeriv (mem_matchingsLe.mp hS).1
                  ((mem_matchingsLe.mp hS).2.trans hdm) f) ^ 2 :=
              mul_le_mul_of_nonneg_right hpS (sq_nonneg _)
          _ = ∑ M ∈ (matchings U d).filter (S ⊆ ·), psi (Fintype.card U) m d * a M ^ 2 := by
              rw [hderiv_sq S hS, ← mul_assoc, Finset.mul_sum]
              refine sum_congr rfl fun M _ => ?_
              rw [← mul_assoc]
              congr 1
              field_simp
      refine h1.trans (le_of_eq ?_)
      have hswap : ∑ S ∈ matchingsLe U d,
            ∑ M ∈ (matchings U d).filter (S ⊆ ·), psi (Fintype.card U) m d * a M ^ 2 =
          ∑ M ∈ matchings U d, (2 : ℝ) ^ d * (psi (Fintype.card U) m d * a M ^ 2) := by
        have hflt (S : Finset (Edge U)) :
            ∑ M ∈ (matchings U d).filter (S ⊆ ·), psi (Fintype.card U) m d * a M ^ 2 =
              ∑ M ∈ matchings U d, if S ⊆ M then psi (Fintype.card U) m d * a M ^ 2 else 0 :=
          Finset.sum_filter _ _
        simp_rw [hflt]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun M hM => ?_
        rw [← Finset.sum_filter]
        have hpow_eq : (matchingsLe U d).filter (· ⊆ M) = M.powerset := by
          ext S
          simp only [mem_filter, mem_matchingsLe, mem_powerset]
          exact ⟨fun h => h.2, fun h => ⟨⟨(mem_matchings.mp hM).1.subset h,
            (card_le_card h).trans (mem_matchings.mp hM).2.le⟩, h⟩⟩
        rw [hpow_eq, sum_const, card_powerset, (mem_matchings.mp hM).2, nsmul_eq_mul, Nat.cast_pow,
          Nat.cast_ofNat]
      rw [hswap, ← Finset.mul_sum]
      congr 1
      have hproj := levelProj_eq_self_of_mem hdm hmn hf
      rw [← hproj, expect_sq_levelProj hdm hmn]
      refine sum_congr rfl fun M _ => ?_
      simp only [a, mul_pow]
      have hsq : ((psi (Fintype.card U) m d) ^ (-(1 / 2 : ℝ))) ^ 2 =
          (psi (Fintype.card U) m d)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hpsi_pos.le]; norm_num; exact Real.rpow_neg_one _
      rw [hsq]; field_simp
    calc ∑ S ∈ matchingsLe U d,
            β ^ (2 * q * S.card) * ((2 * (q : ℝ)) ^ (-(q : ℝ) * (S.card : ℝ))) * p ^ S.card *
              (sparseExpect p fun z =>
                (MvPolynomial.eval (fun e => (z e).toReal) (formalDeriv d S g)) ^ 2) ^ q
        ≤ ∑ S ∈ matchingsLe U d,
            (p ^ S.card *
              (if hS : S ∈ matchingsLe U d then
                Cslib.lpNorm 2 (discreteDeriv (mem_matchingsLe.mp hS).1
                  ((mem_matchingsLe.mp hS).2.trans hdm) f) ^ 2
              else 0)) * B ^ (2 * q - 2) := by
          refine sum_le_sum fun S hS => ?_
          simpa only [dite_eq_left hS] using hterm_le S hS
      _ = (∑ S ∈ matchingsLe U d,
            p ^ S.card *
              (if hS : S ∈ matchingsLe U d then
                Cslib.lpNorm 2 (discreteDeriv (mem_matchingsLe.mp hS).1
                  ((mem_matchingsLe.mp hS).2.trans hdm) f) ^ 2
              else 0)) * B ^ (2 * q - 2) := (Finset.sum_mul _ _ _).symm
      _ ≤ (2 : ℝ) ^ d * (𝔼 y : LabeledMatching U m, f y ^ 2) * B ^ (2 * q - 2) :=
          mul_le_mul_of_nonneg_right hdouble (pow_nonneg hB0 _)
  calc 𝔼 y : LabeledMatching U m, f y ^ (2 * q)
      ≤ sparseExpect p fun z =>
          (MvPolynomial.eval (fun e => (z e).toReal) (formalPoly d g)) ^ (2 * q) := hstep1
    _ ≤ ρ ^ (-(2 * (d : ℝ) * (q : ℝ))) *
          ∑ S ∈ matchingsLe U d,
            β ^ (2 * q * S.card) * ((2 * (q : ℝ)) ^ (-(q : ℝ) * (S.card : ℝ))) * p ^ S.card *
              (sparseExpect p fun z =>
                (MvPolynomial.eval (fun e => (z e).toReal) (formalDeriv d S g)) ^ 2) ^ q := hklm
    _ ≤ ρ ^ (-(2 * (d : ℝ) * (q : ℝ))) *
          ((2 : ℝ) ^ d * (𝔼 y : LabeledMatching U m, f y ^ 2) * B ^ (2 * q - 2)) :=
        mul_le_mul_of_nonneg_left hsum_bound (Real.rpow_nonneg hρ0.le _)
    _ = (2 : ℝ) ^ d * ρ ^ (-(2 * (d : ℝ) * (q : ℝ))) *
          (𝔼 y : LabeledMatching U m, f y ^ 2) * B ^ (2 * q - 2) := by ring

end DerivativeHypercontractivity

/-! ### Projected Level-`d` Inequality -/

section ProjectedLevelD

private theorem holder_expect {α : Type*} [Fintype α] [Nonempty α]
    {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hpq : p⁻¹ + q⁻¹ = 1) (f g : α → ℝ) :
    𝔼 x : α, |f x * g x| ≤ Cslib.lpNorm p f * Cslib.lpNorm q g := by
  have hconj : Real.HolderConjugate p q := Real.holderConjugate_iff.mpr ⟨hp, hpq⟩
  have hcard_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hsum := Real.inner_le_Lp_mul_Lq univ (fun x => |f x|) (fun x => |g x|) hconj
  simp only [abs_abs, one_div] at hsum
  have hlhs : 𝔼 x : α, |f x * g x| = (Fintype.card α : ℝ)⁻¹ * ∑ x : α, |f x| * |g x| := by
    rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
    congr 1; exact sum_congr rfl fun x _ => abs_mul (f x) (g x)
  have hnorm (r : ℝ) (hr : 0 < r) (h : α → ℝ) :
      Cslib.lpNorm r h = (Fintype.card α : ℝ) ^ (-r⁻¹) * (∑ x : α, |h x| ^ r) ^ r⁻¹ := by
    rw [Cslib.lpNorm, Fintype.expect_eq_sum_div_card, div_eq_inv_mul,
      Real.mul_rpow (by positivity) (sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_neg_one, ← Real.rpow_mul hcard_pos.le, neg_one_mul]
  rw [hlhs, hnorm p (by linarith), hnorm q (by linarith)]
  have hcard_comb : (Fintype.card α : ℝ) ^ (-p⁻¹) * (Fintype.card α : ℝ) ^ (-q⁻¹) =
      (Fintype.card α : ℝ)⁻¹ := by
    rw [← Real.rpow_add hcard_pos, show -p⁻¹ + -q⁻¹ = -(p⁻¹ + q⁻¹) by ring, hpq, Real.rpow_neg_one]
  calc (Fintype.card α : ℝ)⁻¹ * ∑ x : α, |f x| * |g x|
      ≤ (Fintype.card α : ℝ)⁻¹ * ((∑ x : α, |f x| ^ p) ^ p⁻¹ * (∑ x : α, |g x| ^ q) ^ q⁻¹) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ((Fintype.card α : ℝ) ^ (-p⁻¹) * (Fintype.card α : ℝ) ^ (-q⁻¹)) *
          ((∑ x : α, |f x| ^ p) ^ p⁻¹ * (∑ x : α, |g x| ^ q) ^ q⁻¹) := by rw [hcard_comb]
    _ = ((Fintype.card α : ℝ) ^ (-p⁻¹) * (∑ x : α, |f x| ^ p) ^ p⁻¹) *
          ((Fintype.card α : ℝ) ^ (-q⁻¹) * (∑ x : α, |g x| ^ q) ^ q⁻¹) := by ring

private theorem expect_mul_pow_le_lpNorm_mul {α : Type*} [Fintype α] [Nonempty α]
    {q : ℕ} (hq : 2 ≤ q) (f g : α → ℝ) :
    (𝔼 x : α, f x * g x) ^ (2 * q) ≤
      Cslib.lpNorm (2 * (q : ℝ)) g ^ (2 * q) *
        Cslib.lpNorm 1 f ^ (2 * q - 2) * Cslib.lpNorm 2 f ^ 2 := by
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hp1 : (1 : ℝ) < 2 * (q : ℝ) := by linarith
  have hq'1 : (1 : ℝ) < (2 * (q : ℝ)) / (2 * (q : ℝ) - 1) := by
    rw [one_lt_div (by linarith)]; linarith
  have hconj1 : (2 * (q : ℝ))⁻¹ + ((2 * (q : ℝ)) / (2 * (q : ℝ) - 1))⁻¹ = 1 := by
    field_simp; ring
  have h1 : |𝔼 x : α, f x * g x| ≤
      Cslib.lpNorm (2 * (q : ℝ)) g * Cslib.lpNorm ((2 * (q : ℝ)) / (2 * (q : ℝ) - 1)) f := by
    calc |𝔼 x : α, f x * g x|
        ≤ 𝔼 x : α, |f x * g x| := Finset.abs_expect_le _ _
      _ = 𝔼 x : α, |g x * f x| := expect_congr rfl fun x _ => by rw [mul_comm]
      _ ≤ Cslib.lpNorm (2 * (q : ℝ)) g * Cslib.lpNorm ((2 * (q : ℝ)) / (2 * (q : ℝ) - 1)) f :=
          holder_expect hp1 hq'1 hconj1 g f
  have h1_pow : (𝔼 x : α, f x * g x) ^ (2 * q) ≤
      Cslib.lpNorm (2 * (q : ℝ)) g ^ (2 * q) *
        Cslib.lpNorm ((2 * (q : ℝ)) / (2 * (q : ℝ) - 1)) f ^ (2 * q) := by
    rw [← (even_two_mul q).pow_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 _
  -- Bound `‖f‖_{2q/(2q-1)}^{2q} ≤ ‖f‖_1^{2q-2} ‖f‖_2^2` by second Hölder
  have h2 : Cslib.lpNorm ((2 * (q : ℝ)) / (2 * (q : ℝ) - 1)) f ^ (2 * q) ≤
      Cslib.lpNorm 1 f ^ (2 * q - 2) * Cslib.lpNorm 2 f ^ 2 := by
    set s : ℝ := (2 * (q : ℝ)) / (2 * (q : ℝ) - 1)
    have hs_pos : 0 < s := by positivity
    have hpow_eq : Cslib.lpNorm s f ^ (2 * q) = (𝔼 x : α, |f x| ^ s) ^ (2 * q - 1) := by
      rw [Cslib.lpNorm, ← Real.rpow_natCast _ (2 * q),
        ← Real.rpow_mul (Cslib.expect_abs_rpow_nonneg s f),
        ← Real.rpow_natCast _ (2 * q - 1)]
      congr 1
      have hcast : ((2 * q - 1 : ℕ) : ℝ) + 1 = 2 * (q : ℝ) := by
        exact_mod_cast (show 2 * q - 1 + 1 = 2 * q by omega)
      simp only [s]; push_cast; field_simp; linarith
    rw [hpow_eq]
    -- Apply Hölder with exponents `a = (2q-1)/(2q-2)` and `b = 2q-1`
    set a : ℝ := (2 * (q : ℝ) - 1) / (2 * (q : ℝ) - 2)
    set b : ℝ := 2 * (q : ℝ) - 1
    have ha1 : 1 < a := by rw [one_lt_div (by linarith)]; linarith
    have hb1 : 1 < b := by linarith
    have hab : a⁻¹ + b⁻¹ = 1 := by simp only [a, b]; field_simp; ring
    have hsplit (x : α) : |f x| ^ s = abs (|f x| ^ a⁻¹ * |f x| ^ (2 * b⁻¹)) := by
      rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
          (Real.rpow_nonneg (abs_nonneg _) _)),
        ← Real.rpow_add' (abs_nonneg _) (by positivity)]
      congr 1
      simp only [s, a, b]; field_simp; ring
    have hhold : 𝔼 x : α, |f x| ^ s ≤
        Cslib.lpNorm a (fun x => |f x| ^ a⁻¹) * Cslib.lpNorm b (fun x => |f x| ^ (2 * b⁻¹)) := by
      simp_rw [hsplit]
      exact holder_expect ha1 hb1 hab _ _
    have hA : Cslib.lpNorm a (fun x => |f x| ^ a⁻¹) = (Cslib.lpNorm 1 f) ^ a⁻¹ := by
      rw [Cslib.lpNorm, Cslib.lpNorm_one]
      congr 1
      refine expect_congr rfl fun x _ => ?_
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_mul (abs_nonneg _), inv_mul_cancel₀ (by linarith), Real.rpow_one]
    have hB : Cslib.lpNorm b (fun x => |f x| ^ (2 * b⁻¹)) = (Cslib.lpNorm 2 f ^ 2) ^ b⁻¹ := by
      rw [Cslib.lpNorm, Cslib.lpNorm_two_sq]
      congr 1
      refine expect_congr rfl fun x _ => ?_
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_mul (abs_nonneg _), mul_assoc, inv_mul_cancel₀ (by linarith), mul_one,
        Real.rpow_two, sq_abs]
    rw [hA, hB] at hhold
    have hpow := pow_le_pow_left₀ (Cslib.expect_abs_rpow_nonneg s f) hhold (2 * q - 1)
    refine hpow.trans (le_of_eq ?_)
    rw [mul_pow, ← Real.rpow_natCast _ (2 * q - 1), ← Real.rpow_natCast _ (2 * q - 1),
      ← Real.rpow_mul (Cslib.lpNorm_nonneg _ _), ← Real.rpow_mul (sq_nonneg _)]
    have hb_cast : ((2 * q - 1 : ℕ) : ℝ) = b := by
      have : ((2 * q - 1 : ℕ) : ℝ) + 1 = 2 * (q : ℝ) := by
        exact_mod_cast (show 2 * q - 1 + 1 = 2 * q by omega)
      linarith
    have ha_exp : a⁻¹ * ((2 * q - 1 : ℕ) : ℝ) = ((2 * q - 2 : ℕ) : ℝ) := by
      have h2m2 : ((2 * q - 2 : ℕ) : ℝ) + 2 = 2 * (q : ℝ) := by
        exact_mod_cast (show 2 * q - 2 + 2 = 2 * q by omega)
      rw [hb_cast]; simp only [a, b]; field_simp; linarith
    have hb_exp : b⁻¹ * ((2 * q - 1 : ℕ) : ℝ) = 1 := by
      rw [hb_cast, inv_mul_cancel₀ (by linarith)]
    rw [ha_exp, hb_exp, Real.rpow_natCast, Real.rpow_one]
  calc (𝔼 x : α, f x * g x) ^ (2 * q)
      ≤ Cslib.lpNorm (2 * (q : ℝ)) g ^ (2 * q) *
          Cslib.lpNorm ((2 * (q : ℝ)) / (2 * (q : ℝ) - 1)) f ^ (2 * q) := h1_pow
    _ ≤ Cslib.lpNorm (2 * (q : ℝ)) g ^ (2 * q) *
          (Cslib.lpNorm 1 f ^ (2 * q - 2) * Cslib.lpNorm 2 f ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (pow_nonneg (Cslib.lpNorm_nonneg _ _) _)
    _ = Cslib.lpNorm (2 * (q : ℝ)) g ^ (2 * q) *
          Cslib.lpNorm 1 f ^ (2 * q - 2) * Cslib.lpNorm 2 f ^ 2 := by ring

/-- **Theorem 4.12** (`global_hypercontractivity.tex:357-401`, `thm:level-d-inequality`,
Projected level-`d` inequality): if `|U| ≥ 10 m`, `m ≥ 10 (d + 1)`, `r ≥ 1`,
`d ≤ log₂(λ₂ / λ₁)`, and `f` is both `(r, λ₁, d)`-`L¹`-global and `(r, λ₂, d)`-`L²`-global, then
`‖P_𝒞^{=d} f‖₂² ≤ λ₁² (10⁵ r² log₂(λ₂ / λ₁) / d)^d`. -/
theorem projected_level_d_inequality (d : ℕ) :
    ∀ {U : Type*} [Fintype U] [DecidableEq U] {m : ℕ} {r lam1 lam2 : ℝ}
      {f : LabeledMatching U m → ℝ},
      10 * m ≤ Fintype.card U → 10 * (d + 1) ≤ m →
      0 < lam1 → 0 < lam2 → (d : ℝ) ≤ Real.logb 2 (lam2 / lam1) → 1 ≤ r →
      IsDerivGlobal r lam1 d 1 f → IsDerivGlobal r lam2 d 2 f →
      Cslib.lpNorm 2 (levelProj d f) ^ 2 ≤
        lam1 ^ 2 * ((10 ^ 5 * r ^ 2 * Real.logb 2 (lam2 / lam1)) / (d : ℝ)) ^ d := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro U _ _ m r lam1 lam2 f hnm hmd hlam1 hlam2 hlog hr hglob1 hglob2
    have hdm : d ≤ m := by omega
    have hmn : 2 * m ≤ Fintype.card U := by omega
    have : Nonempty (LabeledMatching U m) := nonempty_labeledMatching_of_le U hmn
    -- Base case `d = 0`
    by_cases hd0 : d = 0
    · subst hd0
      simp only [pow_zero, mul_one, Cslib.lpNorm_two_sq]
      rw [expect_sq_levelProj hdm hmn]
      have hm0 : matchings U 0 = {∅} := by
        ext M
        simp only [mem_matchings, mem_singleton, card_eq_zero]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ isMatching_empty, h⟩⟩
      rw [hm0, sum_singleton]
      have h0 : innerProd f (matchingChar (m := m) ∅) = 𝔼 y : LabeledMatching U m, f y := by
        simp [innerProd_eq, matchingChar_apply, monomialEval_apply]
      rw [h0]
      have h0m : (∅ : Finset (Edge U)).card ≤ m := by simp
      have h1 := isDerivGlobal_iff.mp hglob1 ∅ isMatching_empty (by simp) h0m
      have hD0 : Cslib.lpNorm 1 (discreteDeriv (m := m) isMatching_empty h0m f) =
          Cslib.lpNorm 1 f := by
        let eqv : RestrictedMatching U m ∅ ≃ LabeledMatching U m :=
          (Equiv.prodUnique (RestrictedMatching U m ∅) ((∅ : Finset (Edge U)) → Bool)).symm.trans <|
          (embedMatchingEquiv isMatching_empty h0m).trans <|
          Equiv.subtypeUnivEquiv (fun _ => Finset.empty_subset _)
        have hcomp : discreteDeriv (m := m) isMatching_empty h0m f = f ∘ eqv := by
          funext y
          simp only [discreteDeriv_apply, Function.comp_apply, eqv, Equiv.trans_apply,
            Equiv.prodUnique_symm_apply, Equiv.subtypeUnivEquiv_apply, embedMatchingEquiv_apply]
          rw [Fintype.expect_unique, signProd_apply, Fintype.prod_empty, one_mul]
        rw [hcomp, Cslib.lpNorm_equiv]
      rw [hD0, card_empty, pow_zero, one_mul, Cslib.lpNorm_one] at h1
      calc (𝔼 y : LabeledMatching U m, f y) ^ 2
          = |𝔼 y : LabeledMatching U m, f y| ^ 2 := (sq_abs _).symm
        _ ≤ (𝔼 y : LabeledMatching U m, |f y|) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_expect_le _ _) 2
        _ ≤ lam1 ^ 2 := pow_le_pow_left₀ (expect_nonneg fun _ _ => abs_nonneg _) h1 2
    -- Inductive step `d ≥ 1`
    have hd1 : 1 ≤ d := by omega
    have hdR : (0 : ℝ) < (d : ℝ) := by positivity
    set L : ℝ := Real.logb 2 (lam2 / lam1)
    have hL_ge : (d : ℝ) ≤ L := hlog
    have hL_pos : 0 < L := hdR.trans_le hL_ge
    set lam' : ℝ := lam1 * ((10 ^ 5 * r ^ 2 * L) / (d : ℝ)) ^ ((d : ℝ) / 2)
    set r' : ℝ := Real.sqrt (d : ℝ) / Real.sqrt L
    have hlam'_pos : 0 < lam' := by positivity
    have hr'_pos : 0 < r' := by positivity
    have hlam'_sq : lam' ^ 2 = lam1 ^ 2 * ((10 ^ 5 * r ^ 2 * L) / (d : ℝ)) ^ d := by
      simp only [lam', mul_pow]
      congr 1
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
      have : (d : ℝ) / 2 * ((2 : ℕ) : ℝ) = (d : ℝ) := by push_cast; ring
      rw [this, Real.rpow_natCast]
    -- Bound derivatives `‖D_S P_𝒞^{=d} f‖₂ ≤ (r')^{|S|} lam'` for all nonempty `S ∈ ℳ_{U, ≤ d}`
    have hderiv_bd (S : Finset (Edge U)) (hS : IsMatching S) (hSd : S.card ≤ d)
        (hSm : S.card ≤ m) (hSne : S ≠ ∅) :
        (r' ^ (-(S.card : ℝ))) * Cslib.lpNorm 2 (discreteDeriv hS hSm (levelProj d f)) ≤ lam' := by
      have hSpos : 1 ≤ S.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hSne)
      have hlt : d - S.card < d := by omega
      have hnm' : 10 * (m - S.card) ≤ Fintype.card {u : U // u ∉ incidentVertices S} := by
        rw [card_compl_incidentVertices hS]; omega
      have hmd' : 10 * (d - S.card + 1) ≤ m - S.card := by omega
      have hlog' : ((d - S.card : ℕ) : ℝ) ≤
          Real.logb 2 ((r ^ S.card * lam2) / (r ^ S.card * lam1)) := by
        rw [mul_div_mul_left _ _ (pow_pos (by linarith) _).ne']
        exact (Nat.cast_le.mpr (Nat.sub_le d S.card)).trans hlog
      have hih := ih (d - S.card) hlt hnm' hmd'
        (mul_pos (pow_pos (by linarith) _) hlam1)
        (mul_pos (pow_pos (by linarith) _) hlam2)
        hlog' hr
        (globalness_of_derivative hglob1 hS hSd hSm)
        (globalness_of_derivative hglob2 hS hSd hSm)
      rw [mul_div_mul_left _ _ (pow_pos (by linarith) _).ne'] at hih
      rw [derivative_projection_commute hS hSd hdm hmn f]
      -- It suffices to compare squares
      rw [← mul_le_mul_iff_left₀ (show 0 < r' ^ (S.card : ℝ) by positivity)]
      have hcancel : (r' ^ (-(S.card : ℝ)) *
          Cslib.lpNorm 2 (levelProj (d - S.card) (discreteDeriv hS hSm f))) * r' ^ (S.card : ℝ) =
          Cslib.lpNorm 2 (levelProj (d - S.card) (discreteDeriv hS hSm f)) := by
        rw [mul_right_comm, ← Real.rpow_add hr'_pos, neg_add_cancel, Real.rpow_zero, one_mul]
      rw [hcancel, mul_comm lam']
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, hlam'_sq]
      have hr'_sq : (r' ^ (S.card : ℝ)) ^ 2 = ((d : ℝ) / L) ^ S.card := by
        rw [Real.rpow_natCast, ← pow_mul, mul_comm, pow_mul]
        congr 1
        simp only [r', div_pow, Real.sq_sqrt hdR.le, Real.sq_sqrt hL_pos.le]
      rw [hr'_sq]
      refine hih.trans ?_
      by_cases hSd_eq : S.card = d
      · rw [hSd_eq, Nat.sub_self, pow_zero, mul_one, mul_pow]
        have hsimpl : ((d : ℝ) / L) ^ d * (lam1 ^ 2 * ((10 ^ 5 * r ^ 2 * L) / (d : ℝ)) ^ d) =
            ((10 ^ 5 : ℝ) ^ d) * ((r ^ d) ^ 2 * lam1 ^ 2) := by
          rw [mul_left_comm (((d : ℝ) / L) ^ d), ← mul_pow]
          have : (d : ℝ) / L * (10 ^ 5 * r ^ 2 * L / (d : ℝ)) = 10 ^ 5 * r ^ 2 := by
            field_simp
          rw [this, mul_pow, ← pow_mul r 2 d, mul_comm 2 d, pow_mul]; ring
        rw [hsimpl]
        have h10 : (1 : ℝ) ≤ (10 ^ 5 : ℝ) ^ d := one_le_pow₀ (by norm_num)
        nlinarith [mul_nonneg (sq_nonneg (r ^ d)) (sq_nonneg lam1)]
      · have hdS_pos : 1 ≤ d - S.card := by omega
        have hdS_R : (0 : ℝ) < ((d - S.card : ℕ) : ℝ) := by positivity
        have hdS_cast : ((d - S.card : ℕ) : ℝ) = (d : ℝ) - (S.card : ℝ) :=
          Nat.cast_sub hSd
        -- Use `(d / (d - |S|))^{d - |S|} = (1 + |S|/(d - |S|))^{d - |S|} ≤ exp(|S|) ≤ 10^{5|S|}`
        have hratio_le : ((d : ℝ) / ((d - S.card : ℕ) : ℝ)) ^ (d - S.card) ≤
            ((10 ^ 5 : ℝ)) ^ S.card := by
          have h1 : (d : ℝ) / ((d - S.card : ℕ) : ℝ) =
              1 + (S.card : ℝ) / ((d - S.card : ℕ) : ℝ) := by
            have hne : (d : ℝ) - (S.card : ℝ) ≠ 0 := by linarith
            rw [hdS_cast]; field_simp; ring
          rw [h1]
          calc (1 + (S.card : ℝ) / ((d - S.card : ℕ) : ℝ)) ^ (d - S.card)
              ≤ (Real.exp ((S.card : ℝ) / ((d - S.card : ℕ) : ℝ))) ^ (d - S.card) :=
                pow_le_pow_left₀ (by positivity)
                  (by linarith [Real.add_one_le_exp ((S.card : ℝ) / ((d - S.card : ℕ) : ℝ))]) _
            _ = Real.exp (S.card : ℝ) := by
                rw [← Real.exp_nat_mul]; congr 1; field_simp
            _ = (Real.exp 1) ^ S.card := by rw [← Real.exp_nat_mul, mul_one]
            _ ≤ ((10 ^ 5 : ℝ)) ^ S.card :=
                pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) _
        -- Factor both sides algebraically
        have hfact : (r ^ S.card * lam1) ^ 2 *
              ((10 ^ 5 * r ^ 2 * L) / ((d - S.card : ℕ) : ℝ)) ^ (d - S.card) =
            (r ^ S.card * lam1) ^ 2 *
              ((10 ^ 5 * r ^ 2 * L) / (d : ℝ)) ^ (d - S.card) *
              ((d : ℝ) / ((d - S.card : ℕ) : ℝ)) ^ (d - S.card) := by
          rw [mul_assoc ((r ^ S.card * lam1) ^ 2), ← mul_pow]; congr 2; field_simp
        rw [hfact]
        calc (r ^ S.card * lam1) ^ 2 *
              ((10 ^ 5 * r ^ 2 * L) / (d : ℝ)) ^ (d - S.card) *
              ((d : ℝ) / ((d - S.card : ℕ) : ℝ)) ^ (d - S.card)
            ≤ (r ^ S.card * lam1) ^ 2 *
                ((10 ^ 5 * r ^ 2 * L) / (d : ℝ)) ^ (d - S.card) *
                ((10 ^ 5 : ℝ)) ^ S.card :=
              mul_le_mul_of_nonneg_left hratio_le (by positivity)
          _ = ((d : ℝ) / L) ^ S.card * (lam1 ^ 2 * ((10 ^ 5 * r ^ 2 * L) / (d : ℝ)) ^ d) := by
              have hpow_d : ((10 ^ 5 * r ^ 2 * L) / (d : ℝ)) ^ d =
                  ((10 ^ 5 * r ^ 2 * L) / (d : ℝ)) ^ (d - S.card) *
                    ((10 ^ 5 * r ^ 2 * L) / (d : ℝ)) ^ S.card := by
                rw [← pow_add, Nat.sub_add_cancel hSd]
              rw [hpow_d]
              have hr2 : (r ^ S.card) ^ 2 = (r ^ 2) ^ S.card := by rw [← pow_mul, mul_comm, pow_mul]
              rw [mul_pow, hr2]
              have hcomb : ((d : ℝ) / L) ^ S.card * ((10 ^ 5 * r ^ 2 * L) / (d : ℝ)) ^ S.card =
                  (10 ^ 5 : ℝ) ^ S.card * (r ^ 2) ^ S.card := by
                rw [← mul_pow, ← mul_pow]; congr 1; field_simp
              calc (r ^ 2) ^ S.card * lam1 ^ 2 *
                    ((10 ^ 5 * r ^ 2 * L) / (d : ℝ)) ^ (d - S.card) * (10 ^ 5 : ℝ) ^ S.card
                  = ((10 ^ 5 : ℝ) ^ S.card * (r ^ 2) ^ S.card) *
                      (lam1 ^ 2 * ((10 ^ 5 * r ^ 2 * L) / (d : ℝ)) ^ (d - S.card)) := by ring
                _ = (((d : ℝ) / L) ^ S.card * ((10 ^ 5 * r ^ 2 * L) / (d : ℝ)) ^ S.card) *
                      (lam1 ^ 2 * ((10 ^ 5 * r ^ 2 * L) / (d : ℝ)) ^ (d - S.card)) := by
                        rw [← hcomb]
                _ = _ := by ring
    -- Pick `q = ⌊4 L / d⌋ ≥ 4` and verify the parameter bound (eq:parameter-mess-to-lambda)
    set q : ℕ := Nat.floor (4 * L / (d : ℝ))
    have h4Ld : 4 ≤ 4 * L / (d : ℝ) := by
      rw [le_div_iff₀ hdR]; linarith
    have hq4 : 4 ≤ q := Nat.le_floor h4Ld
    have hq2 : 2 ≤ q := by omega
    have hq1 : 1 ≤ q := by omega
    have hq_le : (q : ℝ) ≤ 4 * L / (d : ℝ) := Nat.floor_le (by positivity)
    have hq_gt : 4 * L / (d : ℝ) < (q : ℝ) + 1 := Nat.lt_floor_add_one _
    set ρ := derivRho r' q
    have hρ0 : 0 < ρ := by
      simp only [ρ,
        derivRho]; exact mul_pos (by positivity) (lt_min (by positivity) (by positivity))
    -- Prove `ρ^{-2} ≤ 10^3 * q`
    have hρ_lb : (1 / (16 * Real.sqrt 2)) * (q : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ρ := by
      simp only [ρ, derivRho]
      have hqR : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq4
      have hmin1 : (1 / 4) * (q : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
        have : 0 ≤ (q : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
        linarith
      have hmin2 : (1 / 4) * (q : ℝ) ^ (-(1 / 2 : ℝ)) ≤
          (q : ℝ)⁻¹ * r' ^ (-(((q : ℝ) - 1) / (q : ℝ))) := by
        have hr'inv : Real.sqrt (q : ℝ) / 2 ≤ r'⁻¹ := by
          simp only [r', inv_div]
          rw [div_le_div_iff₀ (by norm_num) (Real.sqrt_pos.mpr hdR),
            ← Real.sqrt_mul (by positivity),
            show Real.sqrt L * 2 = Real.sqrt (4 * L) by
              rw [mul_comm, Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
                rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num]]
          refine Real.sqrt_le_sqrt ?_
          have := (le_div_iff₀ hdR).mp hq_le
          linarith
        have hq_root : (q : ℝ) ^ (1 / (2 * (q : ℝ))) ≤ 2 := by
          have hq_le4 : (q : ℝ) ≤ (4 : ℝ) ^ q := by
            exact_mod_cast (show q ≤ 4 ^ q by
              induction q with
              | zero => simp
              | succ n ihn =>
                have h1 : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by omega)
                rw [pow_succ]
                omega)
          have h4 : ((4 : ℝ) ^ q) ^ (1 / (2 * (q : ℝ))) = 2 := by
            rw [← Real.rpow_natCast (4 : ℝ) q, ← Real.rpow_mul (by norm_num),
              show (q : ℝ) * (1 / (2 * (q : ℝ))) = 1 / 2 by field_simp,
              ← Real.sqrt_eq_rpow]
            rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
          calc (q : ℝ) ^ (1 / (2 * (q : ℝ)))
              ≤ ((4 : ℝ) ^ q) ^ (1 / (2 * (q : ℝ))) :=
                Real.rpow_le_rpow (by positivity) hq_le4 (by positivity)
            _ = 2 := h4
        have hhalf : (1 / 2 : ℝ) ^ (((q : ℝ) - 1) / (q : ℝ)) ≥ 1 / 2 := by
          have hexp : (((q : ℝ) - 1) / (q : ℝ)) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          calc (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (1 / 2 : ℝ) ^ (((q : ℝ) - 1) / (q : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hexp
        have hr'pow : (1 / 4) * Real.sqrt (q : ℝ) ≤ r' ^ (-(((q : ℝ) - 1) / (q : ℝ))) := by
          rw [Real.rpow_neg hr'_pos.le, ← Real.inv_rpow hr'_pos.le]
          calc (1 / 4) * Real.sqrt (q : ℝ)
              = (1 / 2) * (Real.sqrt (q : ℝ) * (2 : ℝ)⁻¹) := by ring
            _ ≤ (1 / 2 : ℝ) ^ (((q : ℝ) - 1) / (q : ℝ)) *
                  (Real.sqrt (q : ℝ) * ((q : ℝ) ^ (1 / (2 * (q : ℝ))))⁻¹) := by
                refine mul_le_mul hhalf ?_ (by positivity) (by positivity)
                exact mul_le_mul_of_nonneg_left
                  (inv_anti₀ (by positivity) hq_root) (Real.sqrt_nonneg _)
            _ = (Real.sqrt (q : ℝ) / 2) ^ (((q : ℝ) - 1) / (q : ℝ)) := by
                conv_rhs => rw [div_eq_mul_inv, Real.mul_rpow (Real.sqrt_nonneg _) (by positivity)]
                rw [one_div, mul_comm]
                congr 1
                rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
                  ← Real.rpow_neg (by positivity), ← Real.rpow_add (by positivity)]
                congr 1; field_simp; ring
            _ ≤ (r'⁻¹) ^ (((q : ℝ) - 1) / (q : ℝ)) :=
                Real.rpow_le_rpow (by positivity) hr'inv (div_nonneg (by linarith) (by positivity))
        calc (1 / 4) * (q : ℝ) ^ (-(1 / 2 : ℝ))
            = (q : ℝ)⁻¹ * ((1 / 4) * Real.sqrt (q : ℝ)) := by
              rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
              have hsq : Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) = (q : ℝ) :=
                Real.mul_self_sqrt (by positivity)
              field_simp; linarith
          _ ≤ (q : ℝ)⁻¹ * r' ^ (-(((q : ℝ) - 1) / (q : ℝ))) :=
              mul_le_mul_of_nonneg_left hr'pow (by positivity)
      calc (1 / (16 * Real.sqrt 2)) * (q : ℝ) ^ (-(1 / 2 : ℝ))
          = (1 / (4 * Real.sqrt 2)) * ((1 / 4) * (q : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
        _ ≤ (1 / (4 * Real.sqrt 2)) *
              min ((q : ℝ) ^ (-(1 / 2 : ℝ))) ((q : ℝ)⁻¹ * r' ^ (-(((q : ℝ) - 1) / (q : ℝ)))) :=
            mul_le_mul_of_nonneg_left (le_min hmin1 hmin2) (by positivity)
    have hρ_inv_sq : ρ ^ (-(2 : ℝ)) ≤ 10 ^ 3 * (q : ℝ) := by
      have h1 : ρ ^ (-(2 : ℝ)) ≤
        ((1 / (16 * Real.sqrt 2)) * (q : ℝ) ^ (-(1 / 2 : ℝ))) ^ (-(2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hρ_lb (by norm_num)
      have h2 : ((1 / (16 * Real.sqrt 2)) * (q : ℝ) ^ (-(1 / 2 : ℝ))) ^ (-(2 : ℝ)) =
        512 * (q : ℝ) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (by positivity), show -(1 / 2 : ℝ) * -(2 : ℝ) = 1 by norm_num,
          Real.rpow_one, Real.rpow_neg (by positivity),
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow, one_pow,
          mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      linarith
    -- Parameter inequality (eq:parameter-mess-to-lambda): `2^d ρ^{-2dq} lam1^{2q-2} lam2^2 ≤
    -- lam'^{2q}`
    have hparam : (2 : ℝ) ^ d * ρ ^ (-(2 * (d : ℝ) * (q : ℝ))) * lam1 ^ (2 * q - 2) * lam2 ^ 2 ≤
        lam' ^ (2 * q) := by
      have hlam_ratio : lam1 ^ (2 * q - 2) * lam2 ^ 2 = lam1 ^ (2 * q) * (lam2 / lam1) ^ 2 := by
        have hsplit : 2 * q = (2 * q - 2) + 2 := by omega
        conv_rhs => rw [hsplit, pow_add]
        field_simp
      rw [mul_assoc _ (lam1 ^ (2 * q - 2)), hlam_ratio, mul_comm (lam1 ^ (2 * q)), ← mul_assoc]
      have hratio_le : (lam2 / lam1) ^ 2 ≤ (2 : ℝ) ^ (d * q) := by
        have h2L : lam2 / lam1 = (2 : ℝ) ^ L := (Real.rpow_logb (by norm_num) (by norm_num)
          (div_pos hlam2 hlam1)).symm
        rw [h2L, ← Real.rpow_natCast ((2 : ℝ) ^ L) 2, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast (2 : ℝ) (d * q)]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hqR : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq4
        have h4L : 4 * L < ((q : ℝ) + 1) * (d : ℝ) := (div_lt_iff₀ hdR).mp hq_gt
        push_cast; nlinarith
      have hρ_pow : ρ ^ (-(2 * (d : ℝ) * (q : ℝ))) = (ρ ^ (-(2 : ℝ))) ^ (d * q) := by
        rw [← Real.rpow_natCast (ρ ^ (-(2 : ℝ))) (d * q), ← Real.rpow_mul hρ0.le]
        congr 1; push_cast; ring
      have h2d : (2 : ℝ) ^ d ≤ (2 : ℝ) ^ (d * q) :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right d hq1)
      have hlam'_2q : lam' ^ (2 * q) =
        lam1 ^ (2 * q) * ((10 ^ 5 * r ^ 2 * L) / (d : ℝ)) ^ (d * q) := by
        rw [pow_mul, hlam'_sq, mul_pow, ← pow_mul, ← pow_mul]
      rw [hρ_pow, hlam'_2q]
      calc (2 : ℝ) ^ d * (ρ ^ (-(2 : ℝ))) ^ (d * q) * (lam2 / lam1) ^ 2 * lam1 ^ (2 * q)
          ≤ (2 : ℝ) ^ (d * q) * (10 ^ 3 * (q : ℝ)) ^ (d * q) * (2 : ℝ) ^ (d * q) * lam1 ^ (2 * q)
            := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hlam1.le _)
            refine mul_le_mul ?_ hratio_le (sq_nonneg _) (by positivity)
            exact mul_le_mul h2d (pow_le_pow_left₀ (Real.rpow_nonneg hρ0.le _) hρ_inv_sq _)
              (by positivity) (by positivity)
        _ = lam1 ^ (2 * q) * (4 * 10 ^ 3 * (q : ℝ)) ^ (d * q) := by
            rw [mul_comm _ (lam1 ^ (2 * q))]; congr 1
            rw [← mul_pow, ← mul_pow]; congr 1; ring
        _ ≤ lam1 ^ (2 * q) * ((10 ^ 5 * r ^ 2 * L) / (d : ℝ)) ^ (d * q) := by
            refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _)
              (pow_nonneg hlam1.le _)
            have hr2 : (1 : ℝ) ≤ r ^ 2 := by nlinarith
            have h4q : 4 * 10 ^ 3 * (q : ℝ) ≤ 16 * 10 ^ 3 * L / (d : ℝ) := by
              calc 4 * 10 ^ 3 * (q : ℝ)
                  ≤ 4 * 10 ^ 3 * (4 * L / (d : ℝ)) :=
                    mul_le_mul_of_nonneg_left hq_le (by norm_num)
                _ = 16 * 10 ^ 3 * L / (d : ℝ) := by ring
            have hbig : 16 * 10 ^ 3 * L / (d : ℝ) ≤ 10 ^ 5 * r ^ 2 * L / (d : ℝ) := by
              rw [div_le_div_iff_of_pos_right hdR]; nlinarith
            exact h4q.trans hbig
    -- Final Hölder + derivative-based hypercontractivity chain (lines 392–400)
    set Pnorm := Cslib.lpNorm 2 (levelProj d f)
    have hPnorm0 : 0 ≤ Pnorm := Cslib.lpNorm_nonneg _ _
    set B := max Pnorm lam'
    have hB_ge : ∀ (S : Finset (Edge U)) (hS : IsMatching S) (_ : S.card ≤ d) (hSm : S.card ≤ m),
        r' ^ (-(S.card : ℝ)) * Cslib.lpNorm 2 (discreteDeriv hS hSm (levelProj d f)) ≤ B := by
      intro S hS hSd hSm
      by_cases hSe : S = ∅
      · subst hSe
        simp only [card_empty, Nat.cast_zero, neg_zero, Real.rpow_zero, one_mul]
        have hD0 : Cslib.lpNorm 2 (discreteDeriv hS hSm (levelProj d f)) = Pnorm := by
          let eqv : RestrictedMatching U m ∅ ≃ LabeledMatching U m :=
            (Equiv.prodUnique (RestrictedMatching U m ∅)
              ((∅ : Finset (Edge U)) → Bool)).symm.trans <|
            (embedMatchingEquiv hS hSm).trans <|
            Equiv.subtypeUnivEquiv (fun _ => Finset.empty_subset _)
          have hcomp : discreteDeriv hS hSm (levelProj d f) = levelProj d f ∘ eqv := by
            funext y
            simp only [discreteDeriv_apply, Function.comp_apply, eqv, Equiv.trans_apply,
              Equiv.prodUnique_symm_apply, Equiv.subtypeUnivEquiv_apply, embedMatchingEquiv_apply]
            rw [Fintype.expect_unique, signProd_apply, Fintype.prod_empty, one_mul]
          rw [hcomp, Cslib.lpNorm_equiv]
        rw [hD0]; exact le_max_left _ _
      · exact (hderiv_bd S hS hSd hSm hSe).trans (le_max_right _ _)
    have hhyp := derivative_based_hypercontractivity hnm hmd hr'_pos hq1
      (le_max_of_le_right hlam'_pos.le) (levelProj_mem d f) hB_ge
    have h0m : (∅ : Finset (Edge U)).card ≤ m := by simp
    have hnorm1 : Cslib.lpNorm 1 f ≤ lam1 := by
      have h0 := isDerivGlobal_iff.mp hglob1 ∅ isMatching_empty (by simp) h0m
      have hD0 : Cslib.lpNorm 1 (discreteDeriv (m := m) isMatching_empty h0m f) =
          Cslib.lpNorm 1 f := by
        let eqv : RestrictedMatching U m ∅ ≃ LabeledMatching U m :=
          (Equiv.prodUnique (RestrictedMatching U m ∅) ((∅ : Finset (Edge U)) → Bool)).symm.trans <|
          (embedMatchingEquiv isMatching_empty h0m).trans <|
          Equiv.subtypeUnivEquiv (fun _ => Finset.empty_subset _)
        have hcomp : discreteDeriv (m := m) isMatching_empty h0m f = f ∘ eqv := by
          funext y
          simp only [discreteDeriv_apply, Function.comp_apply, eqv, Equiv.trans_apply,
            Equiv.prodUnique_symm_apply, Equiv.subtypeUnivEquiv_apply, embedMatchingEquiv_apply]
          rw [Fintype.expect_unique, signProd_apply, Fintype.prod_empty, one_mul]
        rw [hcomp, Cslib.lpNorm_equiv]
      simpa only [hD0, card_empty, pow_zero, one_mul] using h0
    have hnorm2 : Cslib.lpNorm 2 f ≤ lam2 := by
      have h0 := isDerivGlobal_iff.mp hglob2 ∅ isMatching_empty (by simp) h0m
      have hD0 : Cslib.lpNorm 2 (discreteDeriv (m := m) isMatching_empty h0m f) =
          Cslib.lpNorm 2 f := by
        let eqv : RestrictedMatching U m ∅ ≃ LabeledMatching U m :=
          (Equiv.prodUnique (RestrictedMatching U m ∅) ((∅ : Finset (Edge U)) → Bool)).symm.trans <|
          (embedMatchingEquiv isMatching_empty h0m).trans <|
          Equiv.subtypeUnivEquiv (fun _ => Finset.empty_subset _)
        have hcomp : discreteDeriv (m := m) isMatching_empty h0m f = f ∘ eqv := by
          funext y
          simp only [discreteDeriv_apply, Function.comp_apply, eqv, Equiv.trans_apply,
            Equiv.prodUnique_symm_apply, Equiv.subtypeUnivEquiv_apply, embedMatchingEquiv_apply]
          rw [Fintype.expect_unique, signProd_apply, Fintype.prod_empty, one_mul]
        rw [hcomp, Cslib.lpNorm_equiv]
      simpa only [hD0, card_empty, pow_zero, one_mul] using h0
    have hB0 : 0 ≤ B := le_max_of_le_right hlam'_pos.le
    have hchain : Pnorm ^ (4 * q) ≤ lam' ^ (2 * q) * Pnorm ^ 2 * B ^ (2 * q - 2) := by
      calc Pnorm ^ (4 * q)
          = (Pnorm ^ 2) ^ (2 * q) := by rw [← pow_mul]; congr 1; ring
        _ = (𝔼 y : LabeledMatching U m, f y * levelProj d f y) ^ (2 * q) := by
            rw [Cslib.lpNorm_two_sq, ← innerProd_levelProj_eq_expect_sq hdm hmn, innerProd_eq]
        _ ≤ Cslib.lpNorm (2 * (q : ℝ)) (levelProj d f) ^ (2 * q) *
              Cslib.lpNorm 1 f ^ (2 * q - 2) * Cslib.lpNorm 2 f ^ 2 :=
            expect_mul_pow_le_lpNorm_mul hq2 f (levelProj d f)
        _ ≤ ((2 : ℝ) ^ d * ρ ^ (-(2 * (d : ℝ) * (q : ℝ))) * Pnorm ^ 2 * B ^ (2 * q - 2)) *
              lam1 ^ (2 * q - 2) * lam2 ^ 2 := by
            refine mul_le_mul ?_ (pow_le_pow_left₀ (Cslib.lpNorm_nonneg _ _) hnorm2 2)
              (sq_nonneg _) (by positivity)
            exact mul_le_mul hhyp (pow_le_pow_left₀ (Cslib.lpNorm_nonneg _ _) hnorm1 _)
              (pow_nonneg (Cslib.lpNorm_nonneg _ _) _) (by positivity)
        _ = ((2 : ℝ) ^ d * ρ ^ (-(2 * (d : ℝ) * (q : ℝ))) * lam1 ^ (2 * q - 2) * lam2 ^ 2) *
              (Pnorm ^ 2 * B ^ (2 * q - 2)) := by ring
        _ ≤ lam' ^ (2 * q) * (Pnorm ^ 2 * B ^ (2 * q - 2)) :=
            mul_le_mul_of_nonneg_right hparam (by positivity)
        _ = lam' ^ (2 * q) * Pnorm ^ 2 * B ^ (2 * q - 2) := by ring
    -- Conclude `Pnorm ≤ lam'`
    have hPnorm_le : Pnorm ≤ lam' := by
      by_contra hgt
      push Not at hgt
      have hB_eq : B = Pnorm := max_eq_left hgt.le
      rw [hB_eq] at hchain
      have hPpos : 0 < Pnorm := hlam'_pos.trans hgt
      have hrew : Pnorm ^ (4 * q) = Pnorm ^ (2 * q) * (Pnorm ^ 2 * Pnorm ^ (2 * q - 2)) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [hrew, mul_assoc (lam' ^ (2 * q))] at hchain
      have hcancel : Pnorm ^ (2 * q) ≤ lam' ^ (2 * q) :=
        le_of_mul_le_mul_right hchain (mul_pos (pow_pos hPpos 2) (pow_pos hPpos (2 * q - 2)))
      have hlt_pow : lam' ^ (2 * q) < Pnorm ^ (2 * q) :=
        pow_lt_pow_left₀ hgt hlam'_pos.le (by omega)
      linarith
    rw [← hlam'_sq]
    exact pow_le_pow_left₀ hPnorm0 hPnorm_le 2

end ProjectedLevelD

end Papers.arxiv_2503_23404
