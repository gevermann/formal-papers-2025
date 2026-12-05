module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jona Dirks, Nicole Schirrmacher, Sebastian
   Siebertz, Alexandre Vigny, "Weighted Treedepth is NP-complete on Graphs of Bounded Degree",
   arXiv:2510.18584, https://arxiv.org/abs/2510.18584. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2510_18584.BoundedDegreeReduction
public import Papers.arxiv_2510_18584.CubicVertexCover

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.IntervalCases

/-!
# Section 3 Degree-10 Reduction Encoding and Vertex Indexing

This module defines the binary-heap numbering `binHeapIdx` of `BinNode h`, the explicit vertex
numbering `degGadgetIdx` of `DegGadgetVertex d`, the executable Section 3 reduction graph builder
`buildDegGadget`, the executable reduction `vc3ToWtd10` from `VertexCoverMaxDeg 3` to
`WeightedTreedepthMaxDeg 10`, and the padded simple graph `paddedGraph`.

## Main definitions

* `Papers.arxiv_2510_18584.binHeapIdx`: standard binary-heap numbering `1 ..< 2 ^ (h + 1)`.
* `Papers.arxiv_2510_18584.degGadgetIdx`: vertex numbering of `DegGadgetVertex d` into
  `0 ..< 11 * 2 ^ d - 3`.
* `Papers.arxiv_2510_18584.buildDegGadget`, `Papers.arxiv_2510_18584.vc3ToWtd10`:
  executable Section 3 reduction (`thm:td-degree`, `main.tex:718-741`).

## Main results

* `Papers.arxiv_2510_18584.binHeapIdx_adj_iff`,
  `Papers.arxiv_2510_18584.degGadgetIdx_injective`,
  `Papers.arxiv_2510_18584.nextPow2_spec`,
  `Papers.arxiv_2510_18584.paddedGraph_maxDegree_le`,
  `Papers.arxiv_2510_18584.paddedGraph_vc_iff`.

## References

* J. Dirks, N. Schirrmacher, S. Siebertz, A. Vigny, *Weighted Treedepth is NP-complete on Graphs of
  Bounded Degree*, arXiv:2510.18584 (2025).
-/

public section

namespace Papers.arxiv_2510_18584

open SimpleGraph
open Cslib.Complexity

/-! ### Binary-heap indexing of `BinNode h` and vertex indexing of `DegGadgetVertex d` -/

/-- Standard binary-heap index `1 ..< 2 ^ (h + 1)` of a node in `BinNode h`. -/
@[expose] def binHeapIdx : {h : ℕ} → BinNode h → ℕ
  | _, .root => 1
  | _, .left u => binHeapIdx u + 2 ^ binDepth u
  | _, .right u => binHeapIdx u + 2 * 2 ^ binDepth u

theorem binHeapIdx_bounds {h : ℕ} (u : BinNode h) :
    2 ^ binDepth u ≤ binHeapIdx u ∧ binHeapIdx u < 2 ^ (binDepth u + 1) := by
  induction u with
  | root => simp [binHeapIdx, binDepth_root]
  | left u ih =>
    simp only [binHeapIdx, binDepth_left, Nat.pow_succ] at ih ⊢; omega
  | right u ih =>
    simp only [binHeapIdx, binDepth_right, Nat.pow_succ] at ih ⊢; omega

theorem binHeapIdx_left_range {h : ℕ} (u : BinNode h) :
    2 ^ (binDepth u + 1) ≤ binHeapIdx (.left u) ∧ binHeapIdx (.left u) < 3 * 2 ^ binDepth u := by
  have hb := binHeapIdx_bounds u
  simp only [binHeapIdx, Nat.pow_succ] at hb ⊢; omega

theorem binHeapIdx_right_range {h : ℕ} (u : BinNode h) :
    3 * 2 ^ binDepth u ≤ binHeapIdx (.right u) ∧
      binHeapIdx (.right u) < 2 ^ (binDepth u + 2) := by
  have hb := binHeapIdx_bounds u
  simp only [binHeapIdx, Nat.pow_succ] at hb ⊢; omega

private theorem eq_of_pow_two_bounds {a b p : ℕ}
    (ha1 : 2 ^ a ≤ p) (ha2 : p < 2 ^ (a + 1)) (hb1 : 2 ^ b ≤ p) (hb2 : p < 2 ^ (b + 1)) :
    a = b := by
  rcases lt_trichotomy a b with h | h | h
  · have : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · exact h
  · have : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) (by omega)
    omega

theorem binHeapIdx_lt {h : ℕ} (u : BinNode h) :
    1 ≤ binHeapIdx u ∧ binHeapIdx u < 2 ^ (h + 1) := by
  have hb := binHeapIdx_bounds u
  have h1 : 1 ≤ 2 ^ binDepth u := Nat.one_le_two_pow
  have h2 : 2 ^ (binDepth u + 1) ≤ 2 ^ (h + 1) :=
    Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (binDepth_le u))
  omega

theorem binHeapIdx_injective {h : ℕ} : Function.Injective (binHeapIdx (h := h)) := by
  induction h with
  | zero => intro u v _; cases u; cases v; rfl
  | succ h ih =>
    intro u v heq
    have hdep : binDepth u = binDepth v :=
      eq_of_pow_two_bounds (binHeapIdx_bounds u).1 (binHeapIdx_bounds u).2
        (heq ▸ (binHeapIdx_bounds v).1) (heq ▸ (binHeapIdx_bounds v).2)
    cases u with
    | root =>
      cases v with
      | root => rfl
      | left _ => rw [binDepth_root, binDepth_left] at hdep; omega
      | right _ => rw [binDepth_root, binDepth_right] at hdep; omega
    | left u' =>
      cases v with
      | root => rw [binDepth_left, binDepth_root] at hdep; omega
      | left v' =>
        have hduv : binDepth u' = binDepth v' := by rw [binDepth_left, binDepth_left] at hdep; omega
        simp only [binHeapIdx, hduv] at heq
        exact congrArg BinNode.left (ih (by omega))
      | right v' =>
        have hduv : binDepth u' = binDepth v' := by
          rw [binDepth_left, binDepth_right] at hdep; omega
        have hl := binHeapIdx_left_range u'
        have hr := binHeapIdx_right_range v'
        rw [hduv] at hl; omega
    | right u' =>
      cases v with
      | root => rw [binDepth_right, binDepth_root] at hdep; omega
      | left v' =>
        have hduv : binDepth u' = binDepth v' := by
          rw [binDepth_right, binDepth_left] at hdep; omega
        have hr := binHeapIdx_right_range u'
        have hl := binHeapIdx_left_range v'
        rw [hduv] at hr; omega
      | right v' =>
        have hduv : binDepth u' = binDepth v' := by
          rw [binDepth_right, binDepth_right] at hdep; omega
        simp only [binHeapIdx, hduv] at heq
        exact congrArg BinNode.right (ih (by omega))

theorem binHeapIdx_binLeaf {h : ℕ} (v : Fin (2 ^ h)) :
    binHeapIdx (binLeaf v) = 2 ^ h + v.1 := by
  induction h with
  | zero =>
    have hv0 : v.1 = 0 := by have := v.2; omega
    rw [binLeaf_zero]
    simp only [binHeapIdx, Nat.pow_zero, hv0, Nat.add_zero]
  | succ h ih =>
    by_cases hv : v.1 < 2 ^ h
    · rw [binLeaf_succ_of_lt hv]; dsimp only [binHeapIdx]
      have hpow : 2 ^ (h + 1) = 2 ^ h * 2 := Nat.pow_succ 2 h
      rw [binDepth_binLeaf, ih ⟨v.1, hv⟩]; dsimp only; omega
    · have hv' : v.1 - 2 ^ h < 2 ^ h := by
        have h2 : v.1 < 2 ^ h * 2 := by simpa [Nat.pow_succ] using v.2
        omega
      rw [binLeaf_succ_of_not_lt hv]; dsimp only [binHeapIdx]
      have hpow : 2 ^ (h + 1) = 2 ^ h * 2 := Nat.pow_succ 2 h
      rw [binDepth_binLeaf, ih ⟨v.1 - 2 ^ h, hv'⟩]; dsimp only; omega

private theorem binHeapIdx_child_depth {h : ℕ} {u v : BinNode h}
    (hch : binHeapIdx v = 2 * binHeapIdx u ∨ binHeapIdx v = 2 * binHeapIdx u + 1) :
    binDepth v = binDepth u + 1 := by
  have hu := binHeapIdx_bounds u
  have hv := binHeapIdx_bounds v
  have h1 : 2 ^ (binDepth u + 1) ≤ binHeapIdx v := by
    rw [Nat.pow_succ]; rcases hch with h | h <;> omega
  have h2 : binHeapIdx v < 2 ^ (binDepth u + 2) := by
    rw [Nat.pow_succ] at hu; rw [Nat.pow_succ, Nat.pow_succ]; rcases hch with h | h <;> omega
  exact eq_of_pow_two_bounds hv.1 hv.2 h1 h2

theorem binHeapIdx_adj_iff {h : ℕ} {u v : BinNode h} :
    (binTreeGraph h).Adj u v ↔
      binHeapIdx v = 2 * binHeapIdx u ∨ binHeapIdx v = 2 * binHeapIdx u + 1 ∨
      binHeapIdx u = 2 * binHeapIdx v ∨ binHeapIdx u = 2 * binHeapIdx v + 1 := by
  induction h with
  | zero =>
    cases u; cases v
    simp [binHeapIdx]
  | succ h ih =>
    cases u with
    | root =>
      cases v with
      | root => simp [binHeapIdx]
      | left v' =>
        constructor
        · intro h1; change v' = .root at h1; subst h1
          left; simp [binHeapIdx, binDepth_root]
        · intro h1
          have hbv := binHeapIdx_left_range v'
          have hdv : binDepth v' = 0 := by
            have hd := binHeapIdx_child_depth (u := (.root : BinNode (h + 1))) (v := .left v')
              (by rcases h1 with h | h | h | h
                  · exact Or.inl h
                  · exact Or.inr h
                  · simp [binHeapIdx] at h; omega
                  · simp [binHeapIdx] at h)
            rw [binDepth_left, binDepth_root] at hd; omega
          cases v' with
          | root => rfl
          | left _ => rw [binDepth_left] at hdv; omega
          | right _ => rw [binDepth_right] at hdv; omega
      | right v' =>
        constructor
        · intro h1; change v' = .root at h1; subst h1
          right; left; simp [binHeapIdx, binDepth_root]
        · intro h1
          have hdv : binDepth v' = 0 := by
            have hd := binHeapIdx_child_depth (u := (.root : BinNode (h + 1))) (v := .right v')
              (by rcases h1 with h | h | h | h
                  · exact Or.inl h
                  · exact Or.inr h
                  · simp [binHeapIdx] at h; omega
                  · simp [binHeapIdx] at h)
            rw [binDepth_right, binDepth_root] at hd; omega
          cases v' with
          | root => rfl
          | left _ => rw [binDepth_left] at hdv; omega
          | right _ => rw [binDepth_right] at hdv; omega
    | left u' =>
      cases v with
      | root =>
        constructor
        · intro h1; change u' = .root at h1; subst h1
          right; right; left; simp [binHeapIdx, binDepth_root]
        · intro h1
          have hdu : binDepth u' = 0 := by
            have hd := binHeapIdx_child_depth (u := (.root : BinNode (h + 1))) (v := .left u')
              (by rcases h1 with h | h | h | h
                  · simp [binHeapIdx] at h; have := (binHeapIdx_left_range u').1; omega
                  · simp [binHeapIdx] at h
                  · exact Or.inl h
                  · exact Or.inr h)
            rw [binDepth_left, binDepth_root] at hd; omega
          cases u' with
          | root => rfl
          | left _ => rw [binDepth_left] at hdu; omega
          | right _ => rw [binDepth_right] at hdu; omega
      | left v' =>
        change (binTreeGraph h).Adj u' v' ↔ _
        rw [ih]
        constructor
        · intro h1
          rcases h1 with h | h | h | h
          · have hd := binHeapIdx_child_depth (Or.inl h)
            left; simp only [binHeapIdx, hd, Nat.pow_succ]; omega
          · have hd := binHeapIdx_child_depth (Or.inr h)
            right; left; simp only [binHeapIdx, hd, Nat.pow_succ]; omega
          · have hd := binHeapIdx_child_depth (Or.inl h)
            right; right; left; simp only [binHeapIdx, hd, Nat.pow_succ]; omega
          · have hd := binHeapIdx_child_depth (Or.inr h)
            right; right; right; simp only [binHeapIdx, hd, Nat.pow_succ]; omega
        · intro h1
          rcases h1 with h | h | h | h
          · have hd : binDepth v' = binDepth u' + 1 := by
              have := binHeapIdx_child_depth (u := .left u') (v := .left v') (Or.inl h)
              rw [binDepth_left, binDepth_left] at this; omega
            left; simp only [binHeapIdx, hd, Nat.pow_succ] at h; omega
          · have hd : binDepth v' = binDepth u' + 1 := by
              have := binHeapIdx_child_depth (u := .left u') (v := .left v') (Or.inr h)
              rw [binDepth_left, binDepth_left] at this; omega
            right; left; simp only [binHeapIdx, hd, Nat.pow_succ] at h; omega
          · have hd : binDepth u' = binDepth v' + 1 := by
              have := binHeapIdx_child_depth (u := .left v') (v := .left u') (Or.inl h)
              rw [binDepth_left, binDepth_left] at this; omega
            right; right; left; simp only [binHeapIdx, hd, Nat.pow_succ] at h; omega
          · have hd : binDepth u' = binDepth v' + 1 := by
              have := binHeapIdx_child_depth (u := .left v') (v := .left u') (Or.inr h)
              rw [binDepth_left, binDepth_left] at this; omega
            right; right; right; simp only [binHeapIdx, hd, Nat.pow_succ] at h; omega
      | right v' =>
        simp only [binTreeGraph_adj_iff, binTreeAdj_left_right, false_iff, not_or]
        have hl := binHeapIdx_left_range u'
        have hr := binHeapIdx_right_range v'
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
        · have hd : binDepth v' = binDepth u' + 1 := by
            have := binHeapIdx_child_depth (u := .left u') (v := .right v') (Or.inl h)
            rw [binDepth_right, binDepth_left] at this; omega
          rw [hd, Nat.pow_succ] at hr; omega
        · have hd : binDepth v' = binDepth u' + 1 := by
            have := binHeapIdx_child_depth (u := .left u') (v := .right v') (Or.inr h)
            rw [binDepth_right, binDepth_left] at this; omega
          rw [hd, Nat.pow_succ] at hr; omega
        · have hd : binDepth u' = binDepth v' + 1 := by
            have := binHeapIdx_child_depth (u := .right v') (v := .left u') (Or.inl h)
            rw [binDepth_left, binDepth_right] at this; omega
          rw [hd, Nat.pow_succ] at hl; omega
        · have hd : binDepth u' = binDepth v' + 1 := by
            have := binHeapIdx_child_depth (u := .right v') (v := .left u') (Or.inr h)
            rw [binDepth_left, binDepth_right] at this; omega
          rw [hd, Nat.pow_succ] at hl; omega
    | right u' =>
      cases v with
      | root =>
        constructor
        · intro h1; change u' = .root at h1; subst h1
          right; right; right; simp [binHeapIdx, binDepth_root]
        · intro h1
          have hdu : binDepth u' = 0 := by
            have hd := binHeapIdx_child_depth (u := (.root : BinNode (h + 1))) (v := .right u')
              (by rcases h1 with h | h | h | h
                  · simp [binHeapIdx] at h; have := (binHeapIdx_right_range u').1; omega
                  · simp [binHeapIdx] at h
                  · exact Or.inl h
                  · exact Or.inr h)
            rw [binDepth_right, binDepth_root] at hd; omega
          cases u' with
          | root => rfl
          | left _ => rw [binDepth_left] at hdu; omega
          | right _ => rw [binDepth_right] at hdu; omega
      | left v' =>
        simp only [binTreeGraph_adj_iff, binTreeAdj_right_left, false_iff, not_or]
        have hr := binHeapIdx_right_range u'
        have hl := binHeapIdx_left_range v'
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
        · have hd : binDepth v' = binDepth u' + 1 := by
            have := binHeapIdx_child_depth (u := .right u') (v := .left v') (Or.inl h)
            rw [binDepth_left, binDepth_right] at this; omega
          rw [hd, Nat.pow_succ] at hl; omega
        · have hd : binDepth v' = binDepth u' + 1 := by
            have := binHeapIdx_child_depth (u := .right u') (v := .left v') (Or.inr h)
            rw [binDepth_left, binDepth_right] at this; omega
          rw [hd, Nat.pow_succ] at hl; omega
        · have hd : binDepth u' = binDepth v' + 1 := by
            have := binHeapIdx_child_depth (u := .left v') (v := .right u') (Or.inl h)
            rw [binDepth_right, binDepth_left] at this; omega
          rw [hd, Nat.pow_succ] at hr; omega
        · have hd : binDepth u' = binDepth v' + 1 := by
            have := binHeapIdx_child_depth (u := .left v') (v := .right u') (Or.inr h)
            rw [binDepth_right, binDepth_left] at this; omega
          rw [hd, Nat.pow_succ] at hr; omega
      | right v' =>
        change (binTreeGraph h).Adj u' v' ↔ _
        rw [ih]
        constructor
        · intro h1
          rcases h1 with h | h | h | h
          · have hd := binHeapIdx_child_depth (Or.inl h)
            left; simp only [binHeapIdx, hd, Nat.pow_succ]; omega
          · have hd := binHeapIdx_child_depth (Or.inr h)
            right; left; simp only [binHeapIdx, hd, Nat.pow_succ]; omega
          · have hd := binHeapIdx_child_depth (Or.inl h)
            right; right; left; simp only [binHeapIdx, hd, Nat.pow_succ]; omega
          · have hd := binHeapIdx_child_depth (Or.inr h)
            right; right; right; simp only [binHeapIdx, hd, Nat.pow_succ]; omega
        · intro h1
          rcases h1 with h | h | h | h
          · have hd : binDepth v' = binDepth u' + 1 := by
              have := binHeapIdx_child_depth (u := .right u') (v := .right v') (Or.inl h)
              rw [binDepth_right, binDepth_right] at this; omega
            left; simp only [binHeapIdx, hd, Nat.pow_succ] at h; omega
          · have hd : binDepth v' = binDepth u' + 1 := by
              have := binHeapIdx_child_depth (u := .right u') (v := .right v') (Or.inr h)
              rw [binDepth_right, binDepth_right] at this; omega
            right; left; simp only [binHeapIdx, hd, Nat.pow_succ] at h; omega
          · have hd : binDepth u' = binDepth v' + 1 := by
              have := binHeapIdx_child_depth (u := .right v') (v := .right u') (Or.inl h)
              rw [binDepth_right, binDepth_right] at this; omega
            right; right; left; simp only [binHeapIdx, hd, Nat.pow_succ] at h; omega
          · have hd : binDepth u' = binDepth v' + 1 := by
              have := binHeapIdx_child_depth (u := .right v') (v := .right u') (Or.inr h)
              rw [binDepth_right, binDepth_right] at this; omega
            right; right; right; simp only [binHeapIdx, hd, Nat.pow_succ] at h; omega

/-- Explicit vertex index of `DegGadgetVertex d` in `0 ..< 11 * 2 ^ d - 3`. -/
@[expose] def degGadgetIdx {d : ℕ} : DegGadgetVertex d → ℕ
  | .copy1 v => v.1
  | .copy2 v => 2 ^ d + v.1
  | .mid j v => (2 + j.1) * 2 ^ d + v.1
  | .tree j u => 5 * 2 ^ d + j.1 * (2 * 2 ^ d - 1) + (binHeapIdx u - 1)

theorem degGadgetIdx_copy1 {d : ℕ} (v : Fin (2 ^ d)) :
    degGadgetIdx (.copy1 v) = v.1 := rfl

theorem degGadgetIdx_copy2 {d : ℕ} (v : Fin (2 ^ d)) :
    degGadgetIdx (.copy2 v) = 2 ^ d + v.1 := rfl

theorem degGadgetIdx_mid {d : ℕ} (j : Fin 3) (v : Fin (2 ^ d)) :
    degGadgetIdx (.mid j v) = (2 + j.1) * 2 ^ d + v.1 := rfl

theorem degGadgetIdx_tree {d : ℕ} (j : Fin 3) (u : BinNode d) :
    degGadgetIdx (.tree j u) = 5 * 2 ^ d + j.1 * (2 * 2 ^ d - 1) + (binHeapIdx u - 1) := rfl

theorem degGadgetIdx_lt {d : ℕ} (x : DegGadgetVertex d) :
    degGadgetIdx x < 11 * 2 ^ d - 3 := by
  have hN : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  cases x with
  | copy1 v => dsimp only [degGadgetIdx]; omega
  | copy2 v => dsimp only [degGadgetIdx]; omega
  | mid j v =>
    dsimp only [degGadgetIdx]; have := j.2; have := v.2
    have hmul : (2 + j.1) * 2 ^ d ≤ 4 * 2 ^ d := Nat.mul_le_mul_right (2 ^ d) (by omega)
    omega
  | tree j u =>
    dsimp only [degGadgetIdx]
    have hu := binHeapIdx_lt u
    rw [Nat.pow_succ] at hu
    have hj := j.2
    have hmul : j.1 * (2 * 2 ^ d - 1) ≤ 2 * (2 * 2 ^ d - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega

theorem degGadgetIdx_injective {d : ℕ} : Function.Injective (degGadgetIdx (d := d)) := by
  have hN : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have htree_lo : ∀ (j : Fin 3) (u : BinNode d), 5 * 2 ^ d ≤ degGadgetIdx (.tree j u) := by
    intro j u; dsimp only [degGadgetIdx]; omega
  have hmid_rng : ∀ (j : Fin 3) (v : Fin (2 ^ d)),
      2 * 2 ^ d ≤ degGadgetIdx (.mid j v) ∧ degGadgetIdx (.mid j v) < 5 * 2 ^ d := by
    intro j v; dsimp only [degGadgetIdx]; have := j.2; have := v.2
    have h1 : 2 * 2 ^ d ≤ (2 + j.1) * 2 ^ d := Nat.mul_le_mul_right _ (by omega)
    have h2 : (2 + j.1) * 2 ^ d ≤ 4 * 2 ^ d := Nat.mul_le_mul_right _ (by omega)
    omega
  intro x y heq
  cases x with
  | copy1 u =>
    cases y with
    | copy1 v => exact congrArg DegGadgetVertex.copy1 (Fin.ext heq)
    | copy2 v => dsimp only [degGadgetIdx] at heq; omega
    | mid j v => have hm := hmid_rng j v; dsimp only [degGadgetIdx] at heq hm; omega
    | tree j u' => have ht := htree_lo j u'; dsimp only [degGadgetIdx] at heq ht; omega
  | copy2 u =>
    cases y with
    | copy1 v => dsimp only [degGadgetIdx] at heq; omega
    | copy2 v =>
      exact congrArg DegGadgetVertex.copy2 (Fin.ext (by dsimp [degGadgetIdx] at heq; omega))
    | mid j v => have hm := hmid_rng j v; dsimp only [degGadgetIdx] at heq hm; omega
    | tree j u' => have ht := htree_lo j u'; dsimp only [degGadgetIdx] at heq ht; omega
  | mid j₁ u =>
    cases y with
    | copy1 v => have hm := hmid_rng j₁ u; dsimp only [degGadgetIdx] at heq hm; omega
    | copy2 v => have hm := hmid_rng j₁ u; dsimp only [degGadgetIdx] at heq hm; omega
    | mid j₂ v =>
      dsimp only [degGadgetIdx] at heq
      have hj : j₁ = j₂ := by
        apply Fin.ext
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (2 + j₁.1 + 1) * 2 ^ d ≤ (2 + j₂.1) * 2 ^ d :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.succ_mul] at this; omega
        · have : (2 + j₂.1 + 1) * 2 ^ d ≤ (2 + j₁.1) * 2 ^ d :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.succ_mul] at this; omega
      subst hj
      exact congrArg (DegGadgetVertex.mid j₁) (Fin.ext (by omega))
    | tree j₂ u' =>
      have := hmid_rng j₁ u; have := htree_lo j₂ u'; omega
  | tree j₁ u₁ =>
    cases y with
    | copy1 v => have := htree_lo j₁ u₁; dsimp only [degGadgetIdx] at heq ⊢; omega
    | copy2 v => have := htree_lo j₁ u₁; dsimp only [degGadgetIdx] at heq ⊢; omega
    | mid j₂ v => have := htree_lo j₁ u₁; have := hmid_rng j₂ v; omega
    | tree j₂ u₂ =>
      dsimp only [degGadgetIdx] at heq
      have hu1 := binHeapIdx_lt u₁; rw [Nat.pow_succ] at hu1
      have hu2 := binHeapIdx_lt u₂; rw [Nat.pow_succ] at hu2
      have hj : j₁ = j₂ := by
        apply Fin.ext
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (j₁.1 + 1) * (2 * 2 ^ d - 1) ≤ j₂.1 * (2 * 2 ^ d - 1) :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.succ_mul] at this; omega
        · have : (j₂.1 + 1) * (2 * 2 ^ d - 1) ≤ j₁.1 * (2 * 2 ^ d - 1) :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.succ_mul] at this; omega
      subst hj
      exact congrArg (DegGadgetVertex.tree j₁) (binHeapIdx_injective (by omega))

/-- Bijection between `DegGadgetVertex d` and `{v : ℕ // v ∈ List.range (11 * 2 ^ d - 3)}`. -/
@[expose] noncomputable def degGadgetRangeEquiv (d : ℕ) :
    DegGadgetVertex d ≃ {v : ℕ // v ∈ List.range (11 * 2 ^ d - 3)} :=
  let f : DegGadgetVertex d → Fin (11 * 2 ^ d - 3) := fun x => ⟨degGadgetIdx x, degGadgetIdx_lt x⟩
  have hinj : Function.Injective f :=
    fun _ _ h => degGadgetIdx_injective (congrArg Fin.val h)
  have hcard : Fintype.card (DegGadgetVertex d) = Fintype.card (Fin (11 * 2 ^ d - 3)) := by
    rw [card_degGadgetVertex, Fintype.card_fin]
  (Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩)).trans
    { toFun := fun i => ⟨i.1, List.mem_range.mpr i.2⟩
      invFun := fun v => ⟨v.1, List.mem_range.mp v.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-! ### Executable unary power-of-2 helpers and `vc3ToWtd10` -/

/-- Smallest `(d, 2 ^ d)` with `n ≤ 2 ^ d`, computed by an `n`-step unary fold. -/
@[expose] def nextPow2 (n : ℕ) : ℕ × ℕ :=
  (List.range n).foldl (fun acc _ => if acc.2 < n then (acc.1 + 1, acc.2 + acc.2) else acc) (0, 1)

theorem nextPow2_spec {n : ℕ} (hn : 1 ≤ n) :
    (nextPow2 n).2 = 2 ^ (nextPow2 n).1 ∧ n ≤ (nextPow2 n).2 ∧
    (nextPow2 n).2 < 2 * n ∧ (nextPow2 n).1 ≤ n := by
  have hinv : ∀ m ≤ n,
      let acc := (List.range m).foldl
        (fun acc _ => if acc.2 < n then (acc.1 + 1, acc.2 + acc.2) else acc) (0, 1)
      acc.2 = 2 ^ acc.1 ∧ acc.2 < 2 * n ∧ acc.1 ≤ m ∧ (acc.2 < n → acc.1 = m) := by
    intro m hm
    induction m with
    | zero => simp; omega
    | succ m ih =>
      have hm' := ih (by omega)
      dsimp only at hm' ⊢
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set acc := (List.range m).foldl
        (fun acc _ => if acc.2 < n then (acc.1 + 1, acc.2 + acc.2) else acc) (0, 1)
      split_ifs with hlt
      · refine ⟨by rw [Nat.pow_succ]; omega, by omega, by omega,
          fun _ => by have := hm'.2.2.2 hlt; omega⟩
      · refine ⟨hm'.1, hm'.2.1, by omega, fun h => False.elim (hlt h)⟩
  have h := hinv n le_rfl
  dsimp only at h
  have hge : n ≤ (nextPow2 n).2 := by
    by_contra hlt
    push Not at hlt
    dsimp only [nextPow2] at hlt
    have hd := h.2.2.2 hlt
    have hpow : n < 2 ^ n := Nat.lt_two_pow_self
    rw [h.1, hd] at hlt
    omega
  exact ⟨h.1, hge, h.2.1, h.2.2.1⟩

/-- Capped power of 2: equals `2 ^ l` whenever `2 ^ l ≤ N`, and stays `≤ N` always. -/
@[expose] def pow2Cap (N l : ℕ) : ℕ :=
  (List.range l).foldl (fun p _ => if p + p ≤ N then p + p else N) 1

theorem pow2Cap_eq {d l : ℕ} (hl : l ≤ d) : pow2Cap (2 ^ d) l = 2 ^ l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    unfold pow2Cap
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hprev : pow2Cap (2 ^ d) l = 2 ^ l := ih (by omega)
    dsimp only [pow2Cap] at hprev
    rw [hprev]
    have hle : 2 ^ l + 2 ^ l ≤ 2 ^ d := by
      have : 2 ^ (l + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hl
      rw [Nat.pow_succ] at this; omega
    simp only [hle, ↓reduceIte, Nat.pow_succ]; omega

/-- Level-weight list of a single complete binary tree `T_j` of height `d` (`N = 2 ^ d`). -/
@[expose] def degTreeWeights (d N β : ℕ) : List ℕ :=
  ((List.range (d + 1)).map fun l => List.replicate (pow2Cap N l) (β + 3 * l)).flatten

theorem degTreeWeights_spec (m d β : ℕ) (hm : m ≤ d + 1) :
    let tw := ((List.range m).map fun l => List.replicate (pow2Cap (2 ^ d) l) (β + 3 * l)).flatten
    tw.length = 2 ^ m - 1 ∧
      ∀ idx l, 2 ^ l ≤ idx + 1 → idx + 1 < 2 ^ (l + 1) → l < m → tw.getD idx 0 = β + 3 * l := by
  induction m with
  | zero =>
    dsimp only
    exact ⟨rfl, fun _ _ _ _ h => by omega⟩
  | succ m ih =>
    have hih := ih (by omega)
    dsimp only at hih ⊢
    rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton, pow2Cap_eq (by omega)]
    set pref := ((List.range m).map fun l => List.replicate (pow2Cap (2 ^ d) l) (β + 3 * l)).flatten
    have hlen : (pref ++ List.replicate (2 ^ m) (β + 3 * m)).length = 2 ^ (m + 1) - 1 := by
      rw [List.length_append, hih.1, List.length_replicate, Nat.pow_succ]
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega
    refine ⟨hlen, fun idx l hlo hhi hlm => ?_⟩
    by_cases hlt : l < m
    · have hidx_lt : idx < pref.length := by
        rw [hih.1]
        have : 2 ^ (l + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hidx_lt,
        ← List.getD_eq_getElem?_getD]
      exact hih.2 idx l hlo hhi hlt
    · have hl_eq : l = m := by omega
      subst hl_eq
      have hidx_ge : pref.length ≤ idx := by rw [hih.1]; omega
      have hsub_lt : idx - pref.length < (List.replicate (2 ^ l) (β + 3 * l)).length := by
        rw [List.length_replicate, hih.1, Nat.pow_succ] at *; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hidx_ge,
        List.getElem?_eq_getElem hsub_lt, Option.getD_some, List.getElem_replicate]

theorem degTreeWeights_length (d β : ℕ) :
    (degTreeWeights d (2 ^ d) β).length = 2 * 2 ^ d - 1 := by
  have h1 := (degTreeWeights_spec (d + 1) d β le_rfl).1
  rw [Nat.pow_succ] at h1
  dsimp only [degTreeWeights]
  omega

/-- Copy edges `(u_1,v_1), (u_2,v_2), (u_1,v_2), (u_2,v_1)` for all edges of `G`. -/
@[expose] def degCopyEdges (G : Graph) (N : ℕ) : List (ℕ × ℕ) :=
  let V := G.distinctVertices
  let n := V.length
  ((List.range n).map fun u =>
    (((List.range n).filter fun v => decide (u < v) && G.adjBool (V.getD u 0) (V.getD v 0)).map
      fun v =>
        ([(0, 0), (1, 1), (0, 1), (1, 0)] : List (ℕ × ℕ)).map fun p =>
          (p.1 * N + u, p.2 * N + v)).flatten).flatten

/-- Middle-to-copy edges `(v_1, v_{g_j})` and `(v_2, v_{g_j})` for `j ∈ {0, 1, 2}`. -/
@[expose] def degMidCopyEdges (N : ℕ) : List (ℕ × ℕ) :=
  ((List.range N).map fun v =>
    ([(0, 2), (1, 2), (0, 3), (1, 3), (0, 4), (1, 4)] : List (ℕ × ℕ)).map fun p =>
      (p.1 * N + v, p.2 * N + v)).flatten

/-- Leaf attachment edges between `{v_1, v_2, v_{g_j}}` and the leaves of `T_0, T_1, T_2`. -/
@[expose] def degLeafAttachEdges (N : ℕ) : List (ℕ × ℕ) :=
  ((List.range N).map fun v =>
    ([(0, (6, 1)), (1, (8, 2)), (2, (6, 1)), (3, (8, 2)), (4, (10, 3))] :
      List (ℕ × (ℕ × ℕ))).map fun p =>
        (p.1 * N + v, p.2.1 * N - p.2.2 + v)).flatten

/-- Internal binary-tree edges of `T_j` (`j ∈ {0, 1, 2}`) with base vertex `5*N + j*(2*N - 1)`. -/
@[expose] def degTreeEdges (j N : ℕ) : List (ℕ × ℕ) :=
  let B := 5 * N + j * (2 * N - 1)
  ((List.range (N - 1)).map fun i => (B + i, B + 2 * i + 1)) ++
  ((List.range (N - 1)).map fun i => (B + i, B + 2 * i + 2))

/-- Executable construction of the Section 3 reduced weighted graph `(G', w, k')`
(`main.tex:729-741`). -/
@[expose] def buildDegGadget (G : Graph) (k d N : ℕ) : WeightedGraphInstance :=
  let β := 3 * N + k + 3
  let α := ((List.range (d + 1)).map fun l => β + 3 * l).sum
  let k' := 3 * N + k + α + 2
  let tw := degTreeWeights d N β
  ⟨⟨List.range (11 * N - 3),
    degCopyEdges G N ++ degMidCopyEdges N ++ degLeafAttachEdges N ++
      degTreeEdges 0 N ++ degTreeEdges 1 N ++ degTreeEdges 2 N⟩,
   List.replicate (2 * N) 2 ++ List.replicate (3 * N) 1 ++ tw ++ tw ++ tw,
   k'⟩

theorem buildDegGadget_vertices (G : Graph) (k d N : ℕ) :
    (buildDegGadget G k d N).graph.vertices = List.range (11 * N - 3) := rfl

theorem buildDegGadget_edges (G : Graph) (k d N : ℕ) :
    (buildDegGadget G k d N).graph.edges =
      degCopyEdges G N ++ degMidCopyEdges N ++ degLeafAttachEdges N ++
        degTreeEdges 0 N ++ degTreeEdges 1 N ++ degTreeEdges 2 N := rfl

theorem buildDegGadget_weights (G : Graph) (k d N : ℕ) :
    (buildDegGadget G k d N).weights =
      let tw := degTreeWeights d N (3 * N + k + 3)
      List.replicate (2 * N) 2 ++ List.replicate (3 * N) 1 ++ tw ++ tw ++ tw := rfl

theorem buildDegGadget_k (G : Graph) (k d N : ℕ) :
    (buildDegGadget G k d N).k =
      3 * N + k + ((List.range (d + 1)).map fun l => (3 * N + k + 3) + 3 * l).sum + 2 := rfl

/-- Fixed YES-instance of `WeightedTreedepthMaxDegPolyBounded 10 c` (for all `c`): `K_1`, `w = 1`,
`k = 1`. -/
@[expose] def degYesInst : WeightedGraphInstance :=
  ⟨⟨[0], []⟩, [1], 1⟩

theorem degYesInst_vertices : degYesInst.graph.vertices = [0] := rfl

theorem degYesInst_colorOf_zero : colorOf degYesInst.graph degYesInst.weights 0 = 1 := by decide

/-- Fixed NO-instance of `WeightedTreedepthMaxDegPolyBounded 10 c` (for all `c`): `K_2`,
`w = [1, 1]`, `k = 1`. -/
@[expose] def degNoInst : WeightedGraphInstance :=
  ⟨⟨[0, 1], [(0, 1)]⟩, [1, 1], 1⟩

theorem degNoInst_vertices : degNoInst.graph.vertices = [0, 1] := rfl

theorem degNoInst_edges : degNoInst.graph.edges = [(0, 1)] := rfl

theorem degNoInst_k : degNoInst.k = 1 := rfl

/-- Executable check for `G` having a vertex cover of size `0` (no edges). -/
@[expose] def hasZeroVCBool (G : Graph) : Bool :=
  G.distinctVertices.all fun u => G.distinctVertices.all fun v => !G.adjBool u v

theorem hasZeroVCBool_eq_true_iff (G : Graph) :
    hasZeroVCBool G = true ↔
      ∀ u ∈ G.vertices, ∀ v ∈ G.vertices, ¬ G.toSimpleGraph.Adj u v := by
  simp only [hasZeroVCBool, List.all_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
    ne_eq, Graph.mem_distinctVertices, Graph.adjBool_eq_true_iff]

/-- Executable check for `G` having a vertex cover of size `1` (star / all edges hit one vertex).
-/
@[expose] def hasOneVCBool (G : Graph) : Bool :=
  G.distinctVertices.any fun c =>
    G.distinctVertices.all fun u =>
      G.distinctVertices.all fun v => !G.adjBool u v || (u == c) || (v == c)

theorem hasOneVCBool_eq_true_iff (G : Graph) :
    hasOneVCBool G = true ↔
      ∃ c ∈ G.vertices, ∀ u ∈ G.vertices, ∀ v ∈ G.vertices,
        (¬ G.toSimpleGraph.Adj u v ∨ u = c) ∨ v = c := by
  simp only [hasOneVCBool, List.any_eq_true, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff, ne_eq, beq_iff_eq, Graph.mem_distinctVertices,
    Graph.adjBool_eq_true_iff]

/-- Executable polynomial-time reduction `vc3ToWtd10` from `VertexCoverMaxDeg 3` to
`WeightedTreedepthMaxDeg 10` (`thm:td-degree`, `main.tex:718-741`). -/
@[expose] def vc3ToWtd10 (x : VertexCoverInstance) : WeightedGraphInstance :=
  if !maxDegreeLeBool 3 x.graph then
    degNoInst
  else
    let n := x.graph.distinctVertices.length
    if x.k == 0 then
      if hasZeroVCBool x.graph then degYesInst else degNoInst
    else if x.k == 1 then
      if hasOneVCBool x.graph then degYesInst else degNoInst
    else if decide (n ≤ x.k + 1) then
      if decide (x.k ≤ n) then degYesInst else degNoInst
    else
      let p := nextPow2 n
      buildDegGadget x.graph x.k p.1 p.2

theorem vc3ToWtd10_of_not_deg3 {x : VertexCoverInstance}
    (hdeg : maxDegreeLeBool 3 x.graph = false) :
    vc3ToWtd10 x = degNoInst := by
  simp [vc3ToWtd10, hdeg]

theorem vc3ToWtd10_of_k_zero {x : VertexCoverInstance}
    (hdeg : maxDegreeLeBool 3 x.graph = true) (hk : x.k = 0) :
    vc3ToWtd10 x = if hasZeroVCBool x.graph then degYesInst else degNoInst := by
  simp [vc3ToWtd10, hdeg, hk]

theorem vc3ToWtd10_of_k_one {x : VertexCoverInstance}
    (hdeg : maxDegreeLeBool 3 x.graph = true) (hk : x.k = 1) :
    vc3ToWtd10 x = if hasOneVCBool x.graph then degYesInst else degNoInst := by
  simp [vc3ToWtd10, hdeg, hk]

theorem vc3ToWtd10_of_small_n {x : VertexCoverInstance}
    (hdeg : maxDegreeLeBool 3 x.graph = true) (hk : 2 ≤ x.k)
    (hbig : x.graph.distinctVertices.length ≤ x.k + 1) :
    vc3ToWtd10 x = if x.k ≤ x.graph.distinctVertices.length then degYesInst else degNoInst := by
  have hk0 : (x.k == 0) = false := beq_false_of_ne (by omega)
  have hk1 : (x.k == 1) = false := beq_false_of_ne (by omega)
  simp [vc3ToWtd10, hdeg, hk0, hk1, hbig]

theorem vc3ToWtd10_of_general {x : VertexCoverInstance}
    (hdeg : maxDegreeLeBool 3 x.graph = true) (hk : 2 ≤ x.k)
    (hbig : ¬ x.graph.distinctVertices.length ≤ x.k + 1) :
    vc3ToWtd10 x =
      let p := nextPow2 x.graph.distinctVertices.length
      buildDegGadget x.graph x.k p.1 p.2 := by
  have hk0 : (x.k == 0) = false := beq_false_of_ne (by omega)
  have hk1 : (x.k == 1) = false := beq_false_of_ne (by omega)
  simp [vc3ToWtd10, hdeg, hk0, hk1, hbig]

/-! ### Correctness, degree bound, and polynomial weight bound of `vc3ToWtd10` -/

/-- Padded simple graph on `Fin (2 ^ d)` obtained from `G : Graph` by embedding `G.distinctVertices`
into `0 ..< n` and adding `2 ^ d - n` isolated vertices (`main.tex:727`). -/
@[expose] def paddedGraph (G : Graph) (d : ℕ) : SimpleGraph (Fin (2 ^ d)) where
  Adj u v :=
    u.1 < G.distinctVertices.length ∧ v.1 < G.distinctVertices.length ∧
    G.adjBool (G.distinctVertices.getD u.1 0) (G.distinctVertices.getD v.1 0) = true
  symm := ⟨fun u v ⟨hu, hv, hadj⟩ => by
    refine ⟨hv, hu, ?_⟩
    rw [Graph.adjBool_eq_true_iff] at hadj ⊢
    exact SimpleGraph.Adj.symm hadj⟩
  loopless := ⟨fun u ⟨_, _, hadj⟩ => by
    rw [Graph.adjBool_eq_true_iff] at hadj
    exact G.toSimpleGraph.ne_of_adj hadj rfl⟩

theorem paddedGraph_maxDegree_le (G : Graph) (d : ℕ) [DecidableRel (paddedGraph G d).Adj] :
    (paddedGraph G d).maxDegree ≤ G.induced.maxDegree := by
  classical
  refine (paddedGraph G d).maxDegree_le_of_forall_degree_le _ fun u => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hu : u.1 < G.distinctVertices.length
  · let uG : {v // v ∈ G.vertices} :=
      ⟨G.distinctVertices[u.1], G.mem_distinctVertices.mp (List.getElem_mem hu)⟩
    have hcard_le : ((paddedGraph G d).neighborFinset u).card ≤
        (G.induced.neighborFinset uG).card := by
      refine Finset.card_le_card_of_injOn
        (fun v => if hv : v.1 < G.distinctVertices.length then
          ⟨G.distinctVertices[v.1], G.mem_distinctVertices.mp (List.getElem_mem hv)⟩
        else uG) ?_ ?_
      · intro v hv
        rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hv
        rcases hv with ⟨_, hv_lt, hadj⟩
        simp only [hv_lt, ↓reduceDIte, Finset.mem_coe, SimpleGraph.mem_neighborFinset,
          Graph.induced_adj]
        have hgetu : G.distinctVertices.getD u.1 0 = G.distinctVertices[u.1] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some]
        have hgetv : G.distinctVertices.getD v.1 0 = G.distinctVertices[v.1] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv_lt, Option.getD_some]
        rw [Graph.adjBool_eq_true_iff, hgetu, hgetv] at hadj
        exact hadj
      · intro v₁ hv₁ v₂ hv₂ heq
        rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hv₁ hv₂
        have hv1 := hv₁.2.1; have hv2 := hv₂.2.1
        simp only [hv1, hv2, ↓reduceDIte] at heq
        have hval := congrArg Subtype.val heq
        exact Fin.ext ((List.Nodup.getElem_inj_iff G.nodup_distinctVertices).mp hval)
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hcard_le
    exact hcard_le.trans (G.induced.degree_le_maxDegree uG)
  · have hemp : (paddedGraph G d).neighborFinset u = ∅ := by
      ext v
      simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
      intro hadj; exact hu hadj.1
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _

theorem paddedGraph_vc_iff (G : Graph) (d k : ℕ)
    (hn : G.distinctVertices.length ≤ 2 ^ d) (hk : k ≤ G.distinctVertices.length) :
    (∃ S : Finset (Fin (2 ^ d)),
      (∀ u v, (paddedGraph G d).Adj u v → u ∈ S ∨ v ∈ S) ∧ S.card ≤ k) ↔
    (⟨G, k⟩ : VertexCoverInstance) ∈ VertexCover := by
  classical
  rw [mem_VertexCover_iff]
  set V := G.distinctVertices
  constructor
  · rintro ⟨S, hcov, hcard⟩
    let S' : Finset ℕ := (S.filter fun u => u.1 < V.length).image fun u => V.getD u.1 0
    have hS'_sub : ∀ v ∈ S', v ∈ G.vertices := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
      have hult : u.1 < V.length := (Finset.mem_filter.mp hu).2
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hult, Option.getD_some]
      exact G.mem_distinctVertices.mp (List.getElem_mem hult)
    have hS'_cov : ∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v →
        u ∈ S' ∨ v ∈ S' := by
      intro u hu v hv hadj
      obtain ⟨iu, hiu, rfl⟩ := List.mem_iff_getElem.mp (G.mem_distinctVertices.mpr hu)
      obtain ⟨iv, hiv, rfl⟩ := List.mem_iff_getElem.mp (G.mem_distinctVertices.mpr hv)
      have hadjP : (paddedGraph G d).Adj ⟨iu, lt_of_lt_of_le hiu hn⟩
          ⟨iv, lt_of_lt_of_le hiv hn⟩ := by
        refine ⟨hiu, hiv, ?_⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiu, Option.getD_some,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiv, Option.getD_some]
        exact (Graph.adjBool_eq_true_iff G _ _).mpr hadj
      rcases hcov _ _ hadjP with h1 | h2
      · left; refine Finset.mem_image.mpr ⟨⟨iu, lt_of_lt_of_le hiu hn⟩,
          Finset.mem_filter.mpr ⟨h1, hiu⟩, ?_⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiu, Option.getD_some]
      · right; refine Finset.mem_image.mpr ⟨⟨iv, lt_of_lt_of_le hiv hn⟩,
          Finset.mem_filter.mpr ⟨h2, hiv⟩, ?_⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiv, Option.getD_some]
    have hS'_card : S'.card ≤ k :=
      (Finset.card_image_le).trans ((Finset.card_filter_le _ _).trans hcard)
    -- Pad `S'` to exact cardinality `k` inside `V.toFinset`
    have hS'_sub_V : S' ⊆ V.toFinset := fun v hv =>
      List.mem_toFinset.mpr (G.mem_distinctVertices.mpr (hS'_sub v hv))
    have hVcard : V.toFinset.card = V.length := List.toFinset_card_of_nodup G.nodup_distinctVertices
    have hpad_le : k - S'.card ≤ (V.toFinset \ S').card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS'_sub_V, hVcard]; omega
    obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hpad_le
    have hdisj : Disjoint S' E := Finset.disjoint_of_subset_right hEsub disjoint_sdiff_self_right
    refine ⟨S' ∪ E, fun v hv => ?_, fun u hu v hv hadj => ?_, ?_⟩
    · rcases Finset.mem_union.mp hv with h1 | h2
      · exact hS'_sub v h1
      · exact G.mem_distinctVertices.mp (List.mem_toFinset.mp (Finset.mem_sdiff.mp (hEsub h2)).1)
    · rcases hS'_cov u hu v hv hadj with h1 | h2
      · exact Or.inl (Finset.mem_union_left E h1)
      · exact Or.inr (Finset.mem_union_left E h2)
    · change (S' ∪ E).card = k; rw [Finset.card_union_of_disjoint hdisj, hEcard]; omega
  · rintro ⟨S, hSV, hScov, hScard⟩
    let S' : Finset (Fin (2 ^ d)) :=
      Finset.univ.filter fun u => u.1 < V.length ∧ V.getD u.1 0 ∈ S
    refine ⟨S', fun u v ⟨hu, hv, hadj⟩ => ?_, ?_⟩
    · rw [Graph.adjBool_eq_true_iff] at hadj
      have huV : V.getD u.1 0 ∈ G.vertices := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some]
        exact G.mem_distinctVertices.mp (List.getElem_mem hu)
      have hvV : V.getD v.1 0 ∈ G.vertices := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv, Option.getD_some]
        exact G.mem_distinctVertices.mp (List.getElem_mem hv)
      rcases hScov _ huV _ hvV hadj with h1 | h2
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu, h1⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv, h2⟩)
    · have hle : S'.card ≤ S.card := by
        refine Finset.card_le_card_of_injOn (fun u => V.getD u.1 0) ?_ ?_
        · intro u hu; exact (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2.2
        · intro u₁ hu₁ u₂ hu₂ heq
          have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hu₁)).2.1
          have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hu₂)).2.1
          dsimp only at heq
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some] at heq
          exact Fin.ext ((List.Nodup.getElem_inj_iff G.nodup_distinctVertices).mp heq)
      dsimp only at hScard; omega

theorem mem_degCopyEdges_iff {G : Graph} {N a b : ℕ} :
    (a, b) ∈ degCopyEdges G N ↔
      ∃ u < G.distinctVertices.length, ∃ v < G.distinctVertices.length,
        u < v ∧ G.adjBool (G.distinctVertices.getD u 0) (G.distinctVertices.getD v 0) = true ∧
        ((a = u ∧ b = v) ∨ (a = N + u ∧ b = N + v) ∨
         (a = u ∧ b = N + v) ∨ (a = N + u ∧ b = v)) := by
  simp only [degCopyEdges, List.mem_flatten, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, h1⟩
    simp only [List.mem_flatten, List.mem_map, List.mem_filter, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq] at h1
    rcases h1 with ⟨_, ⟨v, ⟨hv, huv, hadj⟩, rfl⟩, h2⟩
    simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h2
    rcases h2 with ⟨p, rfl | rfl | rfl | rfl, ha, hb⟩
    · exact ⟨u, hu, v, hv, huv, hadj, Or.inl ⟨by omega, by omega⟩⟩
    · exact ⟨u, hu, v, hv, huv, hadj, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩
    · exact ⟨u, hu, v, hv, huv, hadj, Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))⟩
    · exact ⟨u, hu, v, hv, huv, hadj, Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))⟩
  · rintro ⟨u, hu, v, hv, huv, hadj, hcase⟩
    refine ⟨_, ⟨u, hu, rfl⟩, ?_⟩
    simp only [List.mem_flatten, List.mem_map, List.mem_filter, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq]
    refine ⟨_, ⟨v, ⟨hv, huv, hadj⟩, rfl⟩, ?_⟩
    simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨(0, 0), Or.inl rfl, by omega, by omega⟩
    · exact ⟨(1, 1), Or.inr (Or.inl rfl), by omega, by omega⟩
    · exact ⟨(0, 1), Or.inr (Or.inr (Or.inl rfl)), by omega, by omega⟩
    · exact ⟨(1, 0), Or.inr (Or.inr (Or.inr rfl)), by omega, by omega⟩

theorem mem_degMidCopyEdges_iff {N a b : ℕ} :
    (a, b) ∈ degMidCopyEdges N ↔
      ∃ v < N, ∃ j < 3, (a = v ∨ a = N + v) ∧ b = (2 + j) * N + v := by
  simp only [degMidCopyEdges, List.mem_flatten, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, h⟩
    simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨p, rfl | rfl | rfl | rfl | rfl | rfl, ha, hb⟩
    · exact ⟨v, hv, 0, by decide, Or.inl (by omega), by omega⟩
    · exact ⟨v, hv, 0, by decide, Or.inr (by omega), by omega⟩
    · exact ⟨v, hv, 1, by decide, Or.inl (by omega), by omega⟩
    · exact ⟨v, hv, 1, by decide, Or.inr (by omega), by omega⟩
    · exact ⟨v, hv, 2, by decide, Or.inl (by omega), by omega⟩
    · exact ⟨v, hv, 2, by decide, Or.inr (by omega), by omega⟩
  · rintro ⟨v, hv, j, hj, ha, hb⟩
    refine ⟨_, ⟨v, hv, rfl⟩, ?_⟩
    simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    interval_cases j <;> rcases ha with rfl | rfl
    · exact ⟨(0, 2), Or.inl rfl, by omega, by omega⟩
    · exact ⟨(1, 2), Or.inr (Or.inl rfl), by omega, by omega⟩
    · exact ⟨(0, 3), Or.inr (Or.inr (Or.inl rfl)), by omega, by omega⟩
    · exact ⟨(1, 3), Or.inr (Or.inr (Or.inr (Or.inl rfl))), by omega, by omega⟩
    · exact ⟨(0, 4), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by omega, by omega⟩
    · exact ⟨(1, 4), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), by omega, by omega⟩

theorem mem_degLeafAttachEdges_iff {N a b : ℕ} :
    (a, b) ∈ degLeafAttachEdges N ↔
      ∃ v < N,
        (a = v ∧ b = 6 * N - 1 + v) ∨
        (a = N + v ∧ b = 8 * N - 2 + v) ∨
        (a = 2 * N + v ∧ b = 6 * N - 1 + v) ∨
        (a = 3 * N + v ∧ b = 8 * N - 2 + v) ∨
        (a = 4 * N + v ∧ b = 10 * N - 3 + v) := by
  simp only [degLeafAttachEdges, List.mem_flatten, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, h⟩
    rw [List.mem_map] at h
    rcases h with ⟨p, hp, hpeq⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Prod.mk.injEq, Nat.zero_mul, Nat.zero_add, Nat.one_mul] at hpeq
    · exact ⟨v, hv, Or.inl ⟨hpeq.1.symm, hpeq.2.symm⟩⟩
    · exact ⟨v, hv, Or.inr (Or.inl ⟨hpeq.1.symm, hpeq.2.symm⟩)⟩
    · exact ⟨v, hv, Or.inr (Or.inr (Or.inl ⟨hpeq.1.symm, hpeq.2.symm⟩))⟩
    · exact ⟨v, hv, Or.inr (Or.inr (Or.inr (Or.inl ⟨hpeq.1.symm, hpeq.2.symm⟩)))⟩
    · exact ⟨v, hv, Or.inr (Or.inr (Or.inr (Or.inr ⟨hpeq.1.symm, hpeq.2.symm⟩)))⟩
  · rintro ⟨v, hv, h⟩
    refine ⟨_, ⟨v, hv, rfl⟩, ?_⟩
    simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨(0, (6, 1)), Or.inl rfl, by omega, rfl⟩
    · exact ⟨(1, (8, 2)), Or.inr (Or.inl rfl), by omega, rfl⟩
    · exact ⟨(2, (6, 1)), Or.inr (Or.inr (Or.inl rfl)), rfl, rfl⟩
    · exact ⟨(3, (8, 2)), Or.inr (Or.inr (Or.inr (Or.inl rfl))), rfl, rfl⟩
    · exact ⟨(4, (10, 3)), Or.inr (Or.inr (Or.inr (Or.inr rfl))), rfl, rfl⟩

theorem mem_degTreeEdges_iff {j N a b : ℕ} :
    (a, b) ∈ degTreeEdges j N ↔
      ∃ i < N - 1,
        let B := 5 * N + j * (2 * N - 1)
        a = B + i ∧ (b = B + 2 * i + 1 ∨ b = B + 2 * i + 2) := by
  simp only [degTreeEdges, List.mem_append, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro (⟨i, hi, ha, hb⟩ | ⟨i, hi, ha, hb⟩)
    · exact ⟨i, hi, ha.symm, Or.inl hb.symm⟩
    · exact ⟨i, hi, ha.symm, Or.inr hb.symm⟩
  · rintro ⟨i, hi, rfl, rfl | rfl⟩
    · exact Or.inl ⟨i, hi, rfl, rfl⟩
    · exact Or.inr ⟨i, hi, rfl, rfl⟩


end Papers.arxiv_2510_18584
