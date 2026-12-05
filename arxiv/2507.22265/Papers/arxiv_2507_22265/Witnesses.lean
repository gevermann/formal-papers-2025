module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkatesan Guruswami, Xin Lyu, Weiqiang
   Yuan, "Cell-Probe Lower Bounds via Semi-Random CSP Refutation: Simplified and the
   Odd-Locality Case", arXiv:2507.22265, https://arxiv.org/abs/2507.22265. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_22265.AdaptiveBitProbe
public import Papers.arxiv_2507_22265.MainAndDataStructure
public import Papers.arxiv_2507_22265.RangeAvoidance

import CslibFrontier.Probability.KWiseIndependent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Intended-Domain Non-Vacuity Witnesses

Provides unconditional, non-degenerate (`n ≥ 2`, non-constant circuits/data structures, nontrivial
`k`-uniform hypergraphs, and uniform `0`-biased / `k`-wise independent distributions) joint
hypothesis witnesses confirming that every custom structure and headline theorem in
`Papers.«arxiv-2507.22265»` is jointly satisfiable on genuine intended-domain mathematical objects.
-/

public section

namespace Papers.arxiv_2507_22265

open Finset Cslib Cslib.BitString Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators

/-- The uniform distribution on `Fin m → Bool` is `0`-biased (`IsSmallBias 0`). -/
theorem isSmallBias_zero_uniformOfFintype (m : ℕ) :
    IsSmallBias 0 (uniformOfFintype (Fin m → Bool)) := by
  have hid : IsKWiseIndependentHash m (id : (Fin m → Bool) → Fin m → Bool) :=
    isKWiseIndependentHash_id m
  have hkw : IsKWiseIndependent m ((uniformOfFintype (Fin m → Bool)).map id) :=
    isKWiseIndependent_uniformOfFintype_map hid
  have hmap : (uniformOfFintype (Fin m → Bool)).map id = uniformOfFintype (Fin m → Bool) := by
    ext x; simp
  rw [hmap] at hkw
  intro S hSne
  exact hkw S hSne ((card_le_univ S).trans_eq (by simp))

/-- The uniform distribution on `Fin m → Bool` is `k`-wise `0`-biased for every `k`. -/
theorem isKWiseSmallBias_zero_uniformOfFintype (k m : ℕ) :
    IsKWiseSmallBias k 0 (uniformOfFintype (Fin m → Bool)) :=
  fun S hSne _ ↦ isSmallBias_zero_uniformOfFintype m S hSne

/-- Non-degenerate intended-domain witness for `StaticCellProbeDS`,
`StaticNonAdaptiveBitProbeDS`, and `StaticAdaptiveBitProbeDS` on the identity-bit problem
`f : Fin 4 → Fin 2 → Bool` (`N = 4`, `m = 2`, `S = 2`, `t = 3`, `w = 1`). -/
theorem witness_data_structures_nondegenerate :
    let f : Fin 4 → Fin 2 → Bool := fun i j ↦ i.val.testBit j.val
    Nonempty (StaticCellProbeDS f 2 2 1) ∧
    Nonempty (StaticNonAdaptiveBitProbeDS f 2 3) ∧
    Nonempty (StaticAdaptiveBitProbeDS f 2 3) ∧
    f 0 ≠ f 3 := by
  intro f
  refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩, ?_⟩
  · exact
      { init := fun i j ↦ ⟨(f i j).toNat, by cases f i j <;> decide⟩
        query :=
          { tree := fun j ↦ .node j (fun a ↦ .leaf (a.val == 1))
            depth_le := fun j ↦ (WordDecisionTree.hasDepthLe_node_succ 1 j _).mpr
              (fun a ↦ WordDecisionTree.hasDepthLe_leaf 1 _) }
        correct := fun i j ↦ by
          rw [AdaptiveDTCircuit.eval_apply, WordDecisionTree.eval_node, WordDecisionTree.eval_leaf]
          cases f i j <;> decide }
  · exact
      { init := fun i j ↦ f i j
        query :=
          { vars := fun j _ ↦ j
            pred := fun _ z ↦ z 0 }
        correct := fun i j ↦ by rw [NC0Circuit.eval_apply] }
  · exact
      { init := fun i j ↦ f i j
        query :=
          { tree := fun j ↦ .node j (fun b ↦ .leaf b)
            depth_le := fun j ↦ (WordDecisionTree.hasDepthLe_node_succ 2 j _).mpr
              (fun b ↦ WordDecisionTree.hasDepthLe_leaf 2 b) }
        correct := fun i j ↦ by
          rw [AdaptiveDTCircuit.eval_apply, WordDecisionTree.eval_node,
            WordDecisionTree.eval_leaf] }
  · intro heq
    have h0 := congrFun heq 0
    simp [f] at h0

/-- Joint intended-domain witness for **Theorem 1 (`thm_main_odd_arity`)** on `n = 2`, `t = 2`,
`w = 1`, `ε = 1 / 4`, `η = 0`, with a non-constant `2`-query parity circuit reading both inputs. -/
theorem witness_thm_main_odd_arity :
    let n : ℕ := 2
    let t : ℕ := 2
    let w : ℕ := 1
    let k : ℕ := ⌈4 * (t : ℝ) * Real.log (8 * (n : ℝ) * (2 : ℝ) ^ w)⌉₊
    let m : ℕ := ⌈cRemote ^ (t * w) * (n : ℝ) * Real.log n *
      (max 1 ((n : ℝ) * Real.log n / k)) ^ ((t : ℝ) / 2 - 1) / (1 / 4 : ℝ) ^ 4⌉₊ + 1
    ∃ (C : AdaptiveDTCircuit t n m Bool) (cert : (Fin m → Bool) → Prop),
      C.eval (fun _ ↦ false) ≠ C.eval (fun i ↦ decide (i = 0)) ∧
      (∀ b, cert b → ∀ x : Fin n → Bool, 1 / 2 - (1 / 4 : ℝ) ≤ relHammingDist (C.eval x) b) ∧
      1 - 1 / (n : ℝ) ^ 50 ≤ ((uniformOfFintype (Fin m →
        Bool)).toOuterMeasure {b | cert b}).toReal := by
  intro n t w k m
  let C : AdaptiveDTCircuit t n m Bool :=
    { tree := fun _ ↦ .node 0 (fun b0 ↦ .node 1 (fun b1 ↦ .leaf (b0 ^^ b1)))
      depth_le := fun _ ↦
        (WordDecisionTree.hasDepthLe_node_succ 1 0 _).mpr fun b0 ↦
          (WordDecisionTree.hasDepthLe_node_succ 0 1 _).mpr fun b1 ↦
            WordDecisionTree.hasDepthLe_leaf 0 (b0 ^^ b1) }
  have hm_pos : 0 < m := by dsimp only [m]; omega
  have hm_ge : cRemote ^ (t * w) * (n : ℝ) * Real.log n *
      (max 1 ((n : ℝ) * Real.log n / k)) ^ ((t : ℝ) / 2 - 1) / (1 / 4 : ℝ) ^ 4 ≤ m := by
    have h1 := Nat.le_ceil (cRemote ^ (t * w) * (n : ℝ) * Real.log n *
      (max 1 ((n : ℝ) * Real.log n / k)) ^ ((t : ℝ) / 2 - 1) / (1 / 4 : ℝ) ^ 4)
    dsimp only [m]; push_cast; linarith only [h1]
  have hk_lo : 4 * (t : ℝ) * Real.log (8 * (n : ℝ) * (2 : ℝ) ^ w) ≤ k := Nat.le_ceil _
  have hη_le : (0 : ℝ) ≤ (cMainBias * (2 : ℝ) ^ (-(2 * ((t * w : ℕ) : ℤ))) * (1 / 4 : ℝ)) ^ k := by
    rw [cMainBias_eq]; positivity
  obtain ⟨cert, hsound, hprob⟩ := thm_main_odd_arity (by omega) (by omega) (by omega) hm_pos
    (by decide) hk_lo (ε := 1 / 4) (by norm_num) (by norm_num) le_rfl hη_le
    (isKWiseSmallBias_zero_uniformOfFintype k m) C hm_ge
  refine ⟨C, cert, ?_, hsound, hprob⟩
  intro heq
  have h0 := congrFun heq ⟨0, hm_pos⟩
  rw [AdaptiveDTCircuit.eval_apply, AdaptiveDTCircuit.eval_apply] at h0
  dsimp only [C] at h0
  rw [WordDecisionTree.eval_node, WordDecisionTree.eval_node, WordDecisionTree.eval_leaf,
    WordDecisionTree.eval_node, WordDecisionTree.eval_node, WordDecisionTree.eval_leaf] at h0
  simp at h0

/-- Joint intended-domain witness for **Theorems 7 and 12 (`thm_refute_semi_random_xor`,
`thm_weak_refutation`)** on a non-degenerate `2`-uniform hypergraph with `n = 16`, `r = 2`. -/
theorem witness_thm_weak_and_strong_refutation :
    let n : ℕ := 16
    let r : ℕ := 2
    let m : ℕ := ⌈cWeak 2 * (n : ℝ) * ((n : ℝ) / r) ^ ((2 : ℝ) / 2 - 1) * Real.log n⌉₊ + 1
    ∃ H : UniformMultiHypergraph 2 n m,
      1 - 2 * (0 : ℝ) - 4 * ((4 * ⌈(r : ℝ) * Real.log n⌉₊ : ℕ) : ℝ) / m ≤
        ((uniformOfFintype (Fin m → Bool)).toOuterMeasure
          {b | H.xorVal b ≤ 1 - 1 / (8 * ((4 * ⌈(r : ℝ) * Real.log n⌉₊ : ℕ) : ℝ))}).toReal := by
  intro n r m
  let H : UniformMultiHypergraph 2 n m :=
    { edges := fun c ↦
        ({⟨c.val % n, Nat.mod_lt c.val (Nat.zero_lt_succ 15)⟩,
          ⟨(c.val + 1) % n, Nat.mod_lt (c.val + 1) (Nat.zero_lt_succ 15)⟩} : Finset (Fin n))
      card_eq := fun c ↦ by
        apply card_pair
        intro h
        have hv : c.val % 16 = (c.val + 1) % 16 := congrArg Fin.val h
        omega }
  have hm_ge : cWeak 2 * (n : ℝ) * ((n : ℝ) / r) ^ ((2 : ℝ) / 2 - 1) * Real.log n ≤ m := by
    have h1 := Nat.le_ceil (cWeak 2 * (n : ℝ) * ((n : ℝ) / r) ^ ((2 : ℝ) / 2 - 1) * Real.log n)
    dsimp only [m]; push_cast; linarith only [h1]
  exact ⟨H, thm_weak_refutation (by omega) le_rfl le_rfl (by omega) le_rfl
    (isSmallBias_zero_uniformOfFintype m) H hm_ge⟩

/-- Joint intended-domain witness for **Theorem 10 (`thm_nonadaptive_bit_probe_t3`)** and
**Theorem 5 (`thm_poly_algo_for_Avoid_t3`)** on a non-constant `NC^0_3` circuit (`n = 2`). -/
theorem witness_thm_nonadaptive_and_poly_avoid :
    let n : ℕ := 2
    let m : ℕ := ⌈cNonAdaptive ^ 3 * (n : ℝ) * Real.log n⌉₊ + 1
    ∃ C : NC0Circuit 3 n m,
      C.eval (fun _ ↦ false) ≠ C.eval (fun _ ↦ true) ∧
      ((uniformOfFintype (Fin m → Bool)).toOuterMeasure {b | b ∈ Set.range C.eval}).toReal ≤ 2 / 3 ∧
      ∃ i : Fin (poweringMasks m (avoidBiasRecip 3 n)).length,
        ofList m ((poweringMasks m (avoidBiasRecip 3 n)).getD i []) ∉ Set.range C.eval := by
  intro n m
  let C : NC0Circuit 3 n m :=
    { vars := fun _ j ↦ ⟨j.val % 2, Nat.mod_lt j.val (Nat.zero_lt_succ 1)⟩
      pred := fun _ z ↦ z 0 || (z 1 && z 2) }
  have hm_pos : 0 < m := by dsimp only [m]; omega
  have hm_ge : cNonAdaptive ^ 3 * (n : ℝ) * Real.log n ≤ m := by
    have h1 := Nat.le_ceil (cNonAdaptive ^ 3 * (n : ℝ) * Real.log n)
    dsimp only [m]; push_cast; linarith only [h1]
  have hη_le : (0 : ℝ) ≤ (cBias * (n : ℝ)) ^ (-3 : ℤ) := by rw [cBias_eq]; positivity
  have hprob := thm_nonadaptive_bit_probe_t3 (by omega) hm_pos le_rfl hη_le
    (isSmallBias_zero_uniformOfFintype m) C hm_ge
  have hm_av : cAvoid ^ 3 * (n : ℝ) * Real.log n ≤ m := by simpa only [cAvoid_eq] using hm_ge
  obtain ⟨_, _, i, hout⟩ := thm_poly_algo_for_Avoid_t3 (by omega) hm_pos C hm_av
  refine ⟨C, ?_, hprob, i, hout⟩
  intro heq
  have h0 := congrFun heq ⟨0, hm_pos⟩
  rw [NC0Circuit.eval_apply, NC0Circuit.eval_apply] at h0
  simp [C] at h0

/-- Joint intended-domain witness for **Theorem 11 (`thm_adaptive_bit_probe`)** on `t = 3`, `n = 2`
with a non-constant adaptive circuit. -/
theorem witness_thm_adaptive_bit_probe :
    let t : ℕ := 3
    let n : ℕ := 2
    let m : ℕ := ⌈cAdaptive t * (n : ℝ) ^ (adaptiveStretchExp t) * (Real.log n) ^ 5⌉₊ + 1
    ∃ C : AdaptiveDTCircuit t n m Bool,
      C.eval (fun _ ↦ false) ≠ C.eval (fun _ ↦ true) ∧
      ((uniformOfFintype (Fin m → Bool)).toOuterMeasure {b | b ∈ Set.range C.eval}).toReal ≤
        1 / (n : ℝ) := by
  intro t n m
  let C : AdaptiveDTCircuit t n m Bool :=
    { tree := fun _ ↦ .node 0 (fun b0 ↦ .node 1 (fun b1 ↦ .leaf (b0 || b1)))
      depth_le := fun _ ↦
        (WordDecisionTree.hasDepthLe_node_succ 2 0 _).mpr fun b0 ↦
          (WordDecisionTree.hasDepthLe_node_succ 1 1 _).mpr fun b1 ↦
            WordDecisionTree.hasDepthLe_leaf 1 (b0 || b1) }
  have hm_pos : 0 < m := by dsimp only [m]; omega
  have hm_ge : cAdaptive t * (n : ℝ) ^ (adaptiveStretchExp t) * (Real.log n) ^ 5 ≤ m := by
    have h1 := Nat.le_ceil (cAdaptive t * (n : ℝ) ^ (adaptiveStretchExp t) * (Real.log n) ^ 5)
    dsimp only [m]; push_cast; linarith only [h1]
  have hη_le : (0 : ℝ) ≤ adaptiveBias t n := by
    rw [adaptiveBias_eq, cBias_eq, cAlmost_eq]
    refine le_min (by positivity) ?_
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hr : 0 < adaptiveLevelR t n := by
      rw [adaptiveLevelR_eq]; exact lt_of_lt_of_le (by omega) (le_max_left _ _)
    have hL : 0 < 4 * ⌈(adaptiveLevelR t n : ℝ) * Real.log n⌉₊ := by
      have : 0 < ⌈(adaptiveLevelR t n : ℝ) * Real.log n⌉₊ :=
        Nat.ceil_pos.mpr (mul_pos (by exact_mod_cast hr) (by simpa [n] using hlog2))
      omega
    positivity
  refine ⟨C, ?_, thm_adaptive_bit_probe le_rfl le_rfl le_rfl hη_le
    (isSmallBias_zero_uniformOfFintype m) C hm_ge⟩
  intro heq
  have h0 := congrFun heq ⟨0, hm_pos⟩
  rw [AdaptiveDTCircuit.eval_apply, AdaptiveDTCircuit.eval_apply] at h0
  dsimp only [C] at h0
  rw [WordDecisionTree.eval_node, WordDecisionTree.eval_node, WordDecisionTree.eval_leaf,
    WordDecisionTree.eval_node, WordDecisionTree.eval_node, WordDecisionTree.eval_leaf] at h0
  simp at h0

/-- Joint intended-domain witness for **Theorem 6 (`thm_subexp_algo_for_Avoid`)** on `t = 4`,
`n = 2`, `ε = 1 / 4`, `m = 4`, with a non-constant `NC^0_4` circuit. -/
theorem witness_thm_subexp_avoid :
    let C : NC0Circuit 4 2 4 :=
      { vars := fun _ j ↦ ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩
        pred := fun _ z ↦ z 0 && z 1 }
    C.eval (fun _ ↦ false) ≠ C.eval (fun _ ↦ true) ∧
    ∃ y : Fin 4 → Bool, y ∉ Set.range C.eval := by
  intro C
  have hm_ge : ((2 : ℕ) : ℝ) ^ (1 + (1 / 4 : ℝ)) ≤ (4 : ℕ) := by
    calc ((2 : ℕ) : ℝ) ^ (1 + (1 / 4 : ℝ))
        ≤ ((2 : ℕ) : ℝ) ^ ((2 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = (4 : ℕ) := by rw [Real.rpow_natCast]; norm_num
  have h := thm_subexp_algo_for_Avoid (t := 4) (n := 2) (m := 4) (ε := 1 / 4) le_rfl le_rfl
    (by norm_num) C hm_ge
  refine ⟨?_, ?_⟩
  · intro heq
    have h0 := congrFun heq 0
    rw [NC0Circuit.eval_apply, NC0Circuit.eval_apply] at h0
    simp [C] at h0
  · rcases h.2.2 with ⟨_, _, y, _, _, _, hout⟩ | ⟨seed, hout⟩
    · exact ⟨y, hout⟩
    · exact ⟨polyBoolHash 4 (subexpIndep 4 2 (1 / 4)) seed, hout⟩

end Papers.arxiv_2507_22265
