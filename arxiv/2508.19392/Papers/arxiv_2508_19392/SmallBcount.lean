module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Antonelli, Arnaud Durand, Juha
   Kontinen, "Towards New Characterizations of Small Circuit Classes via Discrete Ordinary
   Differential Equations", arXiv:2508.19392, https://arxiv.org/abs/2508.19392, DOI:
   https://doi.org/10.1016/j.tcs.2025.115655. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19392.Algebras
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Logarithmic-Length Exact Popcount in `ACDL` via Balanced Binary Addition Trees

Proves that any `HasACDLCore` function algebra (in particular `ACDL`) computes exact binary
sums `∑ k ∈ range (L x), b (Fin.cons k x)` whenever `L x ≤ 2 ^ (m x)` and
`2 ^ (4 * 2 ^ (m x)) ≤ ell (M x)` for an algebra clock `M` (so `L x = O(log n)` when `n = ℓ(x)`).

A single integer witness `A < 2 ^ (4 * 2 ^ m)` stores the complete balanced binary addition tree
of height `m`: level `j` (`0 ≤ j ≤ m`) consists of `2 ^ (m - j)` disjoint `(j + 1)`-bit fields
starting at bit offset `treeLevelOffset m j = 4 * 2 ^ m - (j + 2) * 2 ^ (m + 1 - j)`. Checking
leaf agreement and local binary-addition transitions across all `(j, q)` uses only bounded
quantifiers in `HasACDLCore`, and the root field uniquely determines the exact sum.
-/

public section

namespace Papers.arxiv_2508_19392

open Finset

/-- Starting bit offset of level `j` (`0 ≤ j ≤ m + 1`) in a height-`m` balanced binary addition
tree packed into `< 4 * 2 ^ m` bits: `treeLevelOffset m j = 4 * 2 ^ m - (j + 2) * 2 ^ (m + 1 - j)`.
-/
@[expose] def treeLevelOffset (m j : ℕ) : ℕ :=
  4 * 2 ^ m - (j + 2) * 2 ^ (m + 1 - j)

/-- Starting bit position of node `(j, q)` in a height-`m` addition tree. -/
@[expose] def treeNodePos (m j q : ℕ) : ℕ :=
  treeLevelOffset m j + q * (j + 1)

/-- Extract the `w`-bit unsigned integer slice starting at bit position `pos` of `A`. -/
@[expose] def sliceBits (A pos w : ℕ) : ℕ :=
  (A / 2 ^ pos) % 2 ^ w

theorem treeLevelOffset_zero (m : ℕ) : treeLevelOffset m 0 = 0 := by
  unfold treeLevelOffset
  rw [Nat.sub_zero, pow_succ']
  omega

private theorem level_term_le (m j : ℕ) (hj : j ≤ m + 1) :
    (j + 2) * 2 ^ (m + 1 - j) ≤ 4 * 2 ^ m := by
  induction j with
  | zero => rw [Nat.sub_zero, pow_succ']; omega
  | succ j ih =>
    have hprev := ih (by omega)
    have hpow : 2 ^ (m + 1 - j) = 2 * 2 ^ (m + 1 - (j + 1)) := by
      rw [show m + 1 - j = (m + 1 - (j + 1)) + 1 by omega, pow_succ']
    rw [hpow] at hprev
    nlinarith [Nat.two_pow_pos (m + 1 - (j + 1))]

theorem treeLevelOffset_succ (m j : ℕ) (hj : j ≤ m) :
    treeLevelOffset m (j + 1) = treeLevelOffset m j + (j + 1) * 2 ^ (m - j) := by
  unfold treeLevelOffset
  have h1 := level_term_le m j (by omega)
  have h2 := level_term_le m (j + 1) (by omega)
  have hpow : 2 ^ (m + 1 - j) = 2 * 2 ^ (m - j) := by
    rw [show m + 1 - j = (m - j) + 1 by omega, pow_succ']
  have hsub : m + 1 - (j + 1) = m - j := by omega
  rw [hpow] at h1 ⊢
  rw [hsub] at h2 ⊢
  have hmul : (j + 2) * (2 * 2 ^ (m - j)) =
      (j + 1 + 2) * 2 ^ (m - j) + (j + 1) * 2 ^ (m - j) := by ring
  omega

theorem treeLevelOffset_mono (m : ℕ) {j₁ j₂ : ℕ} (h12 : j₁ ≤ j₂) (h2 : j₂ ≤ m + 1) :
    treeLevelOffset m j₁ ≤ treeLevelOffset m j₂ := by
  induction j₂ with
  | zero =>
    have h0 : j₁ = 0 := by omega
    rw [h0]
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le h12 with rfl | hlt
    · exact le_rfl
    · exact (ih (by omega) (by omega)).trans
        (by rw [treeLevelOffset_succ m j (by omega)]; omega)

theorem treeLevelOffset_lt (m j : ℕ) (hj : j ≤ m + 1) :
    treeLevelOffset m j < 4 * 2 ^ m := by
  unfold treeLevelOffset
  have hpos : 0 < (j + 2) * 2 ^ (m + 1 - j) :=
    Nat.mul_pos (by omega) (Nat.two_pow_pos _)
  have hle := level_term_le m j hj
  have h4 : 0 < 4 * 2 ^ m := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  omega

theorem treeNodeEnd_le_next (m j q : ℕ) (hj : j ≤ m) (hq : q < 2 ^ (m - j)) :
    treeNodePos m j q + (j + 1) ≤ treeLevelOffset m (j + 1) := by
  unfold treeNodePos
  rw [treeLevelOffset_succ m j hj]
  have : (q + 1) * (j + 1) ≤ 2 ^ (m - j) * (j + 1) := Nat.mul_le_mul_right _ hq
  nlinarith

theorem treeNodeEnd_lt (m j q : ℕ) (hj : j ≤ m) (hq : q < 2 ^ (m - j)) :
    treeNodePos m j q + (j + 1) < 4 * 2 ^ m :=
  (treeNodeEnd_le_next m j q hj hq).trans_lt (treeLevelOffset_lt m (j + 1) (by omega))

/-- Extract bit `r` of a slice of `A` from a sum of disjoint blocks. -/
private theorem sliceBits_of_block_decomp (A lo hi pos w val : ℕ)
    (hA : A = lo + val * 2 ^ pos + 2 ^ (pos + w) * hi)
    (hlo : lo < 2 ^ pos) (hval : val < 2 ^ w) :
    sliceBits A pos w = val := by
  unfold sliceBits
  have hrew : A = lo + 2 ^ pos * (val + 2 ^ w * hi) := by
    rw [hA, pow_add]; ring
  rw [hrew, Nat.add_mul_div_left _ _ (Nat.two_pow_pos pos), Nat.div_eq_of_lt hlo, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hval]

/-- Node value at level `j`, index `q` for leaf bits `f : ℕ → ℕ`. -/
private def treeNodeSum (f : ℕ → ℕ) (j q : ℕ) : ℕ :=
  ∑ r ∈ range (2 ^ j), f (q * 2 ^ j + r)

private theorem treeNodeSum_zero (f : ℕ → ℕ) (q : ℕ) :
    treeNodeSum f 0 q = f q := by
  simp [treeNodeSum]

private theorem treeNodeSum_succ (f : ℕ → ℕ) (j q : ℕ) :
    treeNodeSum f (j + 1) q = treeNodeSum f j (2 * q) + treeNodeSum f j (2 * q + 1) := by
  unfold treeNodeSum
  rw [pow_succ', two_mul, Finset.sum_range_add]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun r _ => ?_)
    (Finset.sum_congr rfl fun r _ => ?_)
  · congr 1; ring
  · congr 1; ring

private theorem treeNodeSum_le (f : ℕ → ℕ) (hf01 : ∀ k, f k ≤ 1) (j q : ℕ) :
    treeNodeSum f j q ≤ 2 ^ j := by
  calc treeNodeSum f j q ≤ ∑ _r ∈ range (2 ^ j), 1 :=
        Finset.sum_le_sum fun r _ => hf01 _
    _ = 2 ^ j := by simp

/-- Canonical packed addition tree integer for height `m` and leaf bits `f`. -/
private def canonicalTree (m : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ j ∈ range (m + 1), ∑ q ∈ range (2 ^ (m - j)),
    treeNodeSum f j q * 2 ^ treeNodePos m j q

private theorem canonicalTree_level_lt (m : ℕ) (f : ℕ → ℕ) (hf01 : ∀ k, f k ≤ 1)
    (j : ℕ) (hj : j ≤ m) :
    ∑ q ∈ range (2 ^ (m - j)), treeNodeSum f j q * 2 ^ treeNodePos m j q <
      2 ^ treeLevelOffset m (j + 1) := by
  -- Prove for every prefix `Q ≤ 2 ^ (m - j)` that the prefix sum is `< 2 ^ (off + Q * (j + 1))`.
  have hpref : ∀ Q ≤ 2 ^ (m - j),
      ∑ q ∈ range Q, treeNodeSum f j q * 2 ^ treeNodePos m j q <
        2 ^ (treeLevelOffset m j + Q * (j + 1)) := by
    intro Q _
    induction Q with
    | zero => simp
    | succ Q ih =>
      rw [Finset.sum_range_succ]
      have hval : treeNodeSum f j Q < 2 ^ (j + 1) := by
        have := treeNodeSum_le f hf01 j Q
        have hlt : 2 ^ j < 2 ^ (j + 1) := by rw [pow_succ']; have := Nat.two_pow_pos j; omega
        omega
      have hpos : treeNodePos m j Q = treeLevelOffset m j + Q * (j + 1) := rfl
      have hstep : treeLevelOffset m j + (Q + 1) * (j + 1) =
          treeNodePos m j Q + (j + 1) := by rw [hpos]; ring
      rw [hstep, pow_add]
      have hih := ih (by omega)
      rw [← hpos] at hih
      have hmul : (treeNodeSum f j Q + 1) * 2 ^ treeNodePos m j Q ≤
          2 ^ (j + 1) * 2 ^ treeNodePos m j Q := Nat.mul_le_mul_right _ hval
      rw [mul_comm (2 ^ treeNodePos m j Q)]
      linarith
  have hfull := hpref (2 ^ (m - j)) le_rfl
  rw [treeLevelOffset_succ m j hj, mul_comm (j + 1)]
  exact hfull

private theorem canonicalTree_lt (m : ℕ) (f : ℕ → ℕ) (hf01 : ∀ k, f k ≤ 1) :
    canonicalTree m f < 2 ^ (4 * 2 ^ m) := by
  have hpref : ∀ J ≤ m + 1,
      ∑ j ∈ range J, ∑ q ∈ range (2 ^ (m - j)), treeNodeSum f j q * 2 ^ treeNodePos m j q <
        2 ^ treeLevelOffset m J := by
    intro J hJ
    induction J with
    | zero => simp
    | succ J ih =>
      rw [Finset.sum_range_succ]
      have h1 := ih (by omega)
      -- Every term in level `J` is a multiple of `2 ^ off(J)` with quotient `< 2 ^ width`.
      have hdiv_level : ∃ L,
          (∑ q ∈ range (2 ^ (m - J)), treeNodeSum f J q * 2 ^ treeNodePos m J q) =
            2 ^ treeLevelOffset m J * L ∧
          L < 2 ^ ((J + 1) * 2 ^ (m - J)) := by
        refine ⟨∑ q ∈ range (2 ^ (m - J)), treeNodeSum f J q * 2 ^ (q * (J + 1)), ?_, ?_⟩
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          unfold treeNodePos; rw [pow_add]; ring
        · have hsub : ∀ Q, ∑ q ∈ range Q, treeNodeSum f J q * 2 ^ (q * (J + 1)) <
              2 ^ (Q * (J + 1)) := by
            intro Q
            induction Q with
            | zero => simp
            | succ Q ihQ =>
              rw [Finset.sum_range_succ]
              have hval : treeNodeSum f J Q < 2 ^ (J + 1) := by
                have := treeNodeSum_le f hf01 J Q
                have : 2 ^ J < 2 ^ (J + 1) := by rw [pow_succ']; have := Nat.two_pow_pos J; omega
                omega
              rw [show (Q + 1) * (J + 1) = Q * (J + 1) + (J + 1) by ring, pow_add]
              have hmul : (treeNodeSum f J Q + 1) * 2 ^ (Q * (J + 1)) ≤
                  2 ^ (J + 1) * 2 ^ (Q * (J + 1)) := Nat.mul_le_mul_right _ hval
              rw [mul_comm (2 ^ (Q * (J + 1)))]
              linarith
          rw [mul_comm (J + 1)]
          exact hsub (2 ^ (m - J))
      rcases hdiv_level with ⟨L, hL_eq, hL_lt⟩
      rw [hL_eq, treeLevelOffset_succ m J (by omega), pow_add]
      have hmul : 2 ^ treeLevelOffset m J * (L + 1) ≤
          2 ^ treeLevelOffset m J * 2 ^ ((J + 1) * 2 ^ (m - J)) :=
        Nat.mul_le_mul_left _ hL_lt
      linarith
  exact (hpref (m + 1) le_rfl).trans
    (Nat.pow_lt_pow_right (by decide) (treeLevelOffset_lt m (m + 1) le_rfl))

private theorem sliceBits_canonicalTree (m : ℕ) (f : ℕ → ℕ) (hf01 : ∀ k, f k ≤ 1)
    (j q : ℕ) (hj : j ≤ m) (hq : q < 2 ^ (m - j)) :
    sliceBits (canonicalTree m f) (treeNodePos m j q) (j + 1) = treeNodeSum f j q := by
  -- Split `canonicalTree m f` at level `j` and node `q`.
  let levelSum : ℕ → ℕ := fun i =>
    ∑ r ∈ range (2 ^ (m - i)), treeNodeSum f i r * 2 ^ treeNodePos m i r
  have hsplit_j : canonicalTree m f =
      (∑ i ∈ range j, levelSum i) + levelSum j +
      ∑ i ∈ range (m - j), levelSum (j + 1 + i) := by
    unfold canonicalTree
    have h1 : m + 1 = j + 1 + (m - j) := by omega
    conv_lhs => rw [h1, Finset.sum_range_add, Finset.sum_range_succ]
  have hsplit_q : levelSum j =
      (∑ r ∈ range q, treeNodeSum f j r * 2 ^ treeNodePos m j r) +
      treeNodeSum f j q * 2 ^ treeNodePos m j q +
      ∑ r ∈ range (2 ^ (m - j) - q - 1),
        treeNodeSum f j (q + 1 + r) * 2 ^ treeNodePos m j (q + 1 + r) := by
    dsimp only [levelSum]
    have h1 : 2 ^ (m - j) = q + 1 + (2 ^ (m - j) - q - 1) := by omega
    conv_lhs => rw [h1, Finset.sum_range_add, Finset.sum_range_succ]
  -- Bound the low part `< 2 ^ treeNodePos m j q`.
  have hlo_lt : (∑ i ∈ range j, levelSum i) +
      (∑ r ∈ range q, treeNodeSum f j r * 2 ^ treeNodePos m j r) < 2 ^ treeNodePos m j q := by
    have hprev_j : ∑ i ∈ range j, levelSum i < 2 ^ treeLevelOffset m j := by
      clear hsplit_j hsplit_q hq
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Finset.sum_range_succ]
        have h1 := ih (by omega)
        have hdiv_level : ∃ L, levelSum j = 2 ^ treeLevelOffset m j * L ∧
            L < 2 ^ ((j + 1) * 2 ^ (m - j)) := by
          refine ⟨∑ r ∈ range (2 ^ (m - j)), treeNodeSum f j r * 2 ^ (r * (j + 1)), ?_, ?_⟩
          · dsimp only [levelSum]; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            unfold treeNodePos; rw [pow_add]; ring
          · have hsub : ∀ Q, ∑ r ∈ range Q, treeNodeSum f j r * 2 ^ (r * (j + 1)) <
                2 ^ (Q * (j + 1)) := by
              intro Q; induction Q with
              | zero => simp
              | succ Q ihQ =>
                rw [Finset.sum_range_succ]
                have hval : treeNodeSum f j Q < 2 ^ (j + 1) := by
                  have := treeNodeSum_le f hf01 j Q
                  have : 2 ^ j < 2 ^ (j + 1) := by rw [pow_succ']; have := Nat.two_pow_pos j; omega
                  omega
                rw [show (Q + 1) * (j + 1) = Q * (j + 1) + (j + 1) by ring, pow_add]
                have hmul : (treeNodeSum f j Q + 1) * 2 ^ (Q * (j + 1)) ≤
                    2 ^ (j + 1) * 2 ^ (Q * (j + 1)) := Nat.mul_le_mul_right _ hval
                rw [mul_comm (2 ^ (Q * (j + 1)))]; linarith
            rw [mul_comm (j + 1)]; exact hsub _
        rcases hdiv_level with ⟨L, hL_eq, hL_lt⟩
        rw [hL_eq, treeLevelOffset_succ m j (by omega), pow_add]
        have hmul : 2 ^ treeLevelOffset m j * (L + 1) ≤
            2 ^ treeLevelOffset m j * 2 ^ ((j + 1) * 2 ^ (m - j)) :=
          Nat.mul_le_mul_left _ hL_lt
        linarith
    have hq_sum : ∃ L,
        (∑ r ∈ range q, treeNodeSum f j r * 2 ^ treeNodePos m j r) =
          2 ^ treeLevelOffset m j * L ∧ L < 2 ^ (q * (j + 1)) := by
      refine ⟨∑ r ∈ range q, treeNodeSum f j r * 2 ^ (r * (j + 1)), ?_, ?_⟩
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        unfold treeNodePos; rw [pow_add]; ring
      · clear hsplit_q hq
        induction q with
        | zero => simp
        | succ q ihq =>
          rw [Finset.sum_range_succ]
          have hval : treeNodeSum f j q < 2 ^ (j + 1) := by
            have := treeNodeSum_le f hf01 j q
            have : 2 ^ j < 2 ^ (j + 1) := by rw [pow_succ']; have := Nat.two_pow_pos j; omega
            omega
          rw [show (q + 1) * (j + 1) = q * (j + 1) + (j + 1) by ring, pow_add]
          have hmul : (treeNodeSum f j q + 1) * 2 ^ (q * (j + 1)) ≤
              2 ^ (j + 1) * 2 ^ (q * (j + 1)) := Nat.mul_le_mul_right _ hval
          rw [mul_comm (2 ^ (q * (j + 1)))]; linarith
    rcases hq_sum with ⟨L, hL_eq, hL_lt⟩
    rw [hL_eq, treeNodePos, pow_add]
    have hmul : 2 ^ treeLevelOffset m j * (L + 1) ≤
        2 ^ treeLevelOffset m j * 2 ^ (q * (j + 1)) := Nat.mul_le_mul_left _ hL_lt
    linarith
  -- Factor `2 ^ (treeNodePos m j q + (j + 1))` out of the high part.
  set P := treeNodePos m j q + (j + 1)
  have hhi_div : 2 ^ P ∣
      ((∑ r ∈ range (2 ^ (m - j) - q - 1),
          treeNodeSum f j (q + 1 + r) * 2 ^ treeNodePos m j (q + 1 + r)) +
       ∑ i ∈ range (m - j), levelSum (j + 1 + i)) := by
    refine dvd_add ?_ ?_
    · refine Finset.dvd_sum fun r _ => dvd_mul_of_dvd_right ?_ _
      refine Nat.pow_dvd_pow 2 ?_
      dsimp only [P, treeNodePos]
      have : (q + 1 + r) * (j + 1) = q * (j + 1) + (j + 1) + r * (j + 1) := by ring
      omega
    · refine Finset.dvd_sum fun i hi => Finset.dvd_sum fun r _ => dvd_mul_of_dvd_right ?_ _
      refine Nat.pow_dvd_pow 2 ?_
      have hilt : i < m - j := Finset.mem_range.mp hi
      have h1 : P ≤ treeLevelOffset m (j + 1) := treeNodeEnd_le_next m j q hj hq
      have h2 : treeLevelOffset m (j + 1) ≤ treeLevelOffset m (j + 1 + i) :=
        treeLevelOffset_mono m (by omega) (by omega)
      have h3 : treeLevelOffset m (j + 1 + i) ≤ treeNodePos m (j + 1 + i) r :=
        Nat.le_add_right _ _
      omega
  rcases hhi_div with ⟨hi, hhi_eq⟩
  have hval_lt : treeNodeSum f j q < 2 ^ (j + 1) := by
    have := treeNodeSum_le f hf01 j q
    have : 2 ^ j < 2 ^ (j + 1) := by rw [pow_succ']; have := Nat.two_pow_pos j; omega
    omega
  refine sliceBits_of_block_decomp (canonicalTree m f)
    ((∑ i ∈ range j, levelSum i) +
      ∑ r ∈ range q, treeNodeSum f j r * 2 ^ treeNodePos m j r)
    hi (treeNodePos m j q) (j + 1) (treeNodeSum f j q) ?_ hlo_lt hval_lt
  rw [hsplit_j, hsplit_q]
  have : ((∑ i ∈ range j, levelSum i) +
      ((∑ r ∈ range q, treeNodeSum f j r * 2 ^ treeNodePos m j r) +
        treeNodeSum f j q * 2 ^ treeNodePos m j q +
        ∑ r ∈ range (2 ^ (m - j) - q - 1),
          treeNodeSum f j (q + 1 + r) * 2 ^ treeNodePos m j (q + 1 + r)) +
      ∑ i ∈ range (m - j), levelSum (j + 1 + i)) =
      ((∑ i ∈ range j, levelSum i) +
        ∑ r ∈ range q, treeNodeSum f j r * 2 ^ treeNodePos m j r) +
      treeNodeSum f j q * 2 ^ treeNodePos m j q +
      ((∑ r ∈ range (2 ^ (m - j) - q - 1),
          treeNodeSum f j (q + 1 + r) * 2 ^ treeNodePos m j (q + 1 + r)) +
       ∑ i ∈ range (m - j), levelSum (j + 1 + i)) := by ring
  rw [this, hhi_eq]

/-- Helper: `sliceBits A pos w` is generated in any `HasACDLCore` algebra whenever `pos, w ≤ ell M`.
-/
theorem sliceBits_gen {base : FuncClass} {S : SchemaFlags} (H : HasACDLCore base S)
    {p : ℕ} {M A pos w : (Fin p → ℕ) → ℕ}
    (hM : Generated base S M) (hA : Generated base S A)
    (hpos : Generated base S pos) (hw : Generated base S w)
    (hposM : ∀ x, pos x ≤ ell (M x)) (hwM : ∀ x, w x ≤ ell (M x)) :
    Generated base S (fun x => sliceBits (A x) (pos x) (w x)) := by
  have h2pos := H.sub (H.bexp_gen hM hpos) (H.one p)
  have h2w := H.sub (H.bexp_gen hM hw) (H.one p)
  have hdiv : Generated base S (fun x => A x / 2 ^ pos x) :=
    (H.msp h2pos hA).of_eq fun x => by
      rw [msp, bexp_eq_of_le (hposM x), show 2 ^ pos x - 1 = alpha (pos x) from rfl, ell_alpha]
  have hdiv2 : Generated base S (fun x => (A x / 2 ^ pos x) / 2 ^ w x) :=
    (H.msp h2w hdiv).of_eq fun x => by
      rw [msp, bexp_eq_of_le (hwM x), show 2 ^ w x - 1 = alpha (w x) from rfl, ell_alpha]
  refine (H.sub hdiv (H.twoPowEllMul h2w hdiv2)).of_eq fun x => ?_
  rw [bexp_eq_of_le (hwM x), show 2 ^ w x - 1 = alpha (w x) from rfl, ell_alpha]
  exact (Nat.mod_def _ _).symm

/-- **Exact logarithmic-length popcount in `HasACDLCore`**: if `2 ^ (4 * 2 ^ (m x)) ≤ ell (M x)`
and `L x ≤ 2 ^ (m x)`, then `∑ k ∈ range (L x), b (Fin.cons k x)` belongs to the algebra. -/
theorem smallBcount_gen {base : FuncClass} {S : SchemaFlags} (H : HasACDLCore base S)
    {p : ℕ} {M m L : (Fin p → ℕ) → ℕ} {b : (Fin (p + 1) → ℕ) → ℕ}
    (hM : Generated base S M) (hm : Generated base S m) (hL : Generated base S L)
    (hb : Generated base S b)
    (hb01 : ∀ k x, b (Fin.cons k x) ≤ 1)
    (hLm : ∀ x, L x ≤ 2 ^ m x)
    (hMbound : ∀ x, 2 ^ (4 * 2 ^ m x) ≤ ell (M x)) :
    Generated base S (fun x => ∑ k ∈ range (L x), b (Fin.cons k x)) := by
  -- Mask `b` at `L x`: `bMask(k, x) = if k < L x then b(k, x) else 0`.
  let bMask : (Fin (p + 1) → ℕ) → ℕ := fun v =>
    if v 0 < L (Fin.tail v) then b v else 0
  have hbMask : Generated base S bMask :=
    (H.ifNat (H.ltInd (.proj 0) (Generated.reindex hL Fin.succ)) (H.zero (p + 1)) hb).of_eq
      fun v => by
        dsimp only [bMask, ifNat]
        have htail : (fun j : Fin p => v j.succ) = Fin.tail v := rfl
        rw [htail]
        by_cases hlt : v 0 < L (Fin.tail v) <;> simp [hlt]
  have hbMask01 : ∀ k x, bMask (Fin.cons k x) ≤ 1 := fun k x => by
    dsimp only [bMask]; split_ifs
    · exact hb01 k x
    · omega
  -- Helper bounds from `2 ^ (4 * 2 ^ m x) ≤ ell (M x)`.
  have h4pow_le : ∀ x, 4 * 2 ^ m x ≤ ell (M x) := fun x =>
    Nat.lt_two_pow_self.le.trans (hMbound x)
  have h2pow_le : ∀ x, 2 ^ m x ≤ ell (M x) := fun x =>
    (by omega : 2 ^ m x ≤ 4 * 2 ^ m x).trans (h4pow_le x)
  have hm_le : ∀ x, m x + 1 ≤ ell (M x) := fun x => by
    have : m x + 1 ≤ 2 ^ (m x + 1) := Nat.lt_two_pow_self.le
    have : 2 ^ (m x + 1) = 2 * 2 ^ m x := pow_succ' 2 (m x)
    have := h4pow_le x; omega
  -- Build `treeNodePos(m x, j, q)` in the algebra for `j ≤ m x + 1`, `q ≤ 2^m x`.
  let clampedPos : (Fin (p + 3) → ℕ) → ℕ := fun w =>
    let q := min (w 0) (2 ^ m (fun i => w i.succ.succ.succ))
    let j := min (w 1) (m (fun i => w i.succ.succ.succ) + 1)
    let x := fun i => w i.succ.succ.succ
    treeNodePos (m x) j q
  have hClampedPos : Generated base S clampedPos := by
    have hM3 := Generated.reindex hM (fun i : Fin p => i.succ.succ.succ)
    have hm3 := Generated.reindex hm (fun i : Fin p => i.succ.succ.succ)
    have h2m3 : Generated base S (fun w : Fin (p + 3) → ℕ =>
        2 ^ m (fun i => w i.succ.succ.succ)) :=
      (H.bexp_gen hM3 hm3).of_eq fun w =>
        bexp_eq_of_le (by have := hm_le (fun i => w i.succ.succ.succ); omega)
    have hqC : Generated base S (fun w : Fin (p + 3) → ℕ =>
        min (w 0) (2 ^ m (fun i => w i.succ.succ.succ))) :=
      (H.ifNat (H.leInd (.proj 0) h2m3) h2m3 (.proj 0)).of_eq fun w => by
        dsimp only [ifNat]; by_cases h : w 0 ≤ 2 ^ m (fun i => w i.succ.succ.succ)
        · simp [h]
        · simp [h, min_eq_right (by omega : 2 ^ m (fun i => w i.succ.succ.succ) ≤ w 0)]
    have hm1 := H.add hm3 (H.one (p + 3))
    have hjC : Generated base S (fun w : Fin (p + 3) → ℕ =>
        min (w 1) (m (fun i => w i.succ.succ.succ) + 1)) :=
      (H.ifNat (H.leInd (.proj 1) hm1) hm1 (.proj 1)).of_eq fun w => by
        dsimp only [ifNat]; by_cases h : w 1 ≤ m (fun i => w i.succ.succ.succ) + 1
        · simp [h]
        · simp [h, min_eq_right (by omega : m (fun i => w i.succ.succ.succ) + 1 ≤ w 1)]
    have hExp := H.sub hm1 hjC
    have h2Exp : Generated base S (fun w : Fin (p + 3) → ℕ =>
        2 ^ (m (fun i => w i.succ.succ.succ) + 1 -
          min (w 1) (m (fun i => w i.succ.succ.succ) + 1))) :=
      (H.bexp_gen hM3 hExp).of_eq fun w => bexp_eq_of_le (by
        have := hm_le (fun i => w i.succ.succ.succ); omega)
    have hTerm := H.smallMul hM3 (H.add hjC (H.const (p + 3) 2)) h2Exp
      (fun w => by
        have h1 := hm_le (fun i => w i.succ.succ.succ)
        have h2 := h4pow_le (fun i => w i.succ.succ.succ)
        have h3 : m (fun i => w i.succ.succ.succ) + 3 ≤
            4 * 2 ^ m (fun i => w i.succ.succ.succ) := by
          have := Nat.lt_two_pow_self (n := m (fun i => w i.succ.succ.succ))
          have := Nat.two_pow_pos (m (fun i => w i.succ.succ.succ))
          omega
        omega)
      (fun w => by
        have h1 := h4pow_le (fun i => w i.succ.succ.succ)
        have hle : 2 ^ (m (fun i => w i.succ.succ.succ) + 1 -
            min (w 1) (m (fun i => w i.succ.succ.succ) + 1)) ≤
            2 ^ (m (fun i => w i.succ.succ.succ) + 1) :=
          Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
        rw [pow_succ'] at hle; omega)
    have hOff := H.sub (H.twoMul (H.twoMul h2m3)) hTerm
    have hQmul := H.smallMul hM3 hqC (H.add hjC (H.one (p + 3)))
      (fun w => (min_le_right _ _).trans (h2pow_le _))
      (fun w => by
        have h1 := h4pow_le (fun i => w i.succ.succ.succ)
        have : m (fun i => w i.succ.succ.succ) + 2 ≤ 4 * 2 ^ m (fun i => w i.succ.succ.succ) := by
          have := Nat.lt_two_pow_self (n := m (fun i => w i.succ.succ.succ))
          have := Nat.two_pow_pos (m (fun i => w i.succ.succ.succ))
          omega
        omega)
    exact (H.add hOff hQmul).of_eq fun w => by
      dsimp only [clampedPos, treeNodePos, treeLevelOffset]; ring_nf
  -- Helper: `nodeVal(q, j, A, x)` reads the `(j+1)`-bit slice at the clamped tree node position.
  let nodeVal : (Fin (p + 3) → ℕ) → ℕ := fun w =>
    let x := fun i => w i.succ.succ.succ
    sliceBits (w 2) (min (clampedPos w) (ell (M x)))
      (min (min (w 1) (m x + 1) + 1) (m x + 1))
  have hNodeVal : Generated base S nodeVal := by
    have hM3 := Generated.reindex hM (fun i : Fin p => i.succ.succ.succ)
    have hm3 := Generated.reindex hm (fun i : Fin p => i.succ.succ.succ)
    have hm1 := H.add hm3 (H.one (p + 3))
    have hjC : Generated base S (fun w : Fin (p + 3) → ℕ =>
        min (w 1) (m (fun i => w i.succ.succ.succ) + 1)) :=
      (H.ifNat (H.leInd (.proj 1) hm1) hm1 (.proj 1)).of_eq fun w => by
        dsimp only [ifNat]; by_cases h : w 1 ≤ m (fun i => w i.succ.succ.succ) + 1
        · simp [h]
        · simp [h, min_eq_right (by omega : m (fun i => w i.succ.succ.succ) + 1 ≤ w 1)]
    have hwC : Generated base S (fun w : Fin (p + 3) → ℕ =>
        min (min (w 1) (m (fun i => w i.succ.succ.succ) + 1) + 1)
          (m (fun i => w i.succ.succ.succ) + 1)) :=
      (H.ifNat (H.leInd (H.add hjC (H.one (p + 3))) hm1) hm1 (H.add hjC (H.one (p + 3)))).of_eq
        fun w => by
          dsimp only [ifNat]
          by_cases h : min (w 1) (m (fun i => w i.succ.succ.succ) + 1) + 1 ≤
              m (fun i => w i.succ.succ.succ) + 1
          · simp [h]
          · have hge : m (fun i => w i.succ.succ.succ) + 1 ≤
                min (w 1) (m (fun i => w i.succ.succ.succ) + 1) + 1 := by omega
            rw [ite_eq_right h, ite_eq_left rfl, min_eq_right hge]
    have hPosClamp : Generated base S (fun w : Fin (p + 3) → ℕ =>
        min (clampedPos w) (ell (M (fun i => w i.succ.succ.succ)))) :=
      (H.ifNat (H.leInd hClampedPos (H.ell hM3)) (H.ell hM3) hClampedPos).of_eq fun w => by
        dsimp only [ifNat]
        by_cases h : clampedPos w ≤ ell (M (fun i => w i.succ.succ.succ))
        · simp [h]
        · simp [h, min_eq_right (by omega : ell (M (fun i => w i.succ.succ.succ)) ≤ clampedPos w)]
    exact sliceBits_gen H hM3 (.proj 2) hPosClamp hwC (fun _ => min_le_right _ _)
      (fun w => (min_le_right _ _).trans (hm_le _))
  have hNodeVal_eq : ∀ q j A x, j ≤ m x → q < 2 ^ (m x - j) →
      nodeVal (Fin.cons q (Fin.cons j (Fin.cons A x))) =
        sliceBits A (treeNodePos (m x) j q) (j + 1) := by
    intro q j A x hj hq
    let w : Fin (p + 3) → ℕ := Fin.cons q (Fin.cons j (Fin.cons A x))
    have h0 : w 0 = q := rfl
    have h1 : w 1 = j := rfl
    have h2 : w 2 = A := rfl
    have htail : (fun i : Fin p => w i.succ.succ.succ) = x := rfl
    have hq_le : q ≤ 2 ^ m x :=
      hq.le.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
    have hj_le : j ≤ m x + 1 := by omega
    have hpos_eq : clampedPos w = treeNodePos (m x) j q := by
      change treeNodePos (m (fun i => w i.succ.succ.succ))
        (min (w 1) (m (fun i => w i.succ.succ.succ) + 1))
        (min (w 0) (2 ^ m (fun i => w i.succ.succ.succ))) = _
      rw [h0, h1, htail, min_eq_left hq_le, min_eq_left hj_le]
    have hpos_le : treeNodePos (m x) j q ≤ ell (M x) := by
      have ha := treeNodeEnd_lt (m x) j q hj hq
      have hb := h4pow_le x
      omega
    change sliceBits (w 2) (min (clampedPos w) (ell (M (fun i => w i.succ.succ.succ))))
      (min (min (w 1) (m (fun i => w i.succ.succ.succ) + 1) + 1)
        (m (fun i => w i.succ.succ.succ) + 1)) = _
    rw [h1, h2, htail, hpos_eq, min_eq_left hpos_le, min_eq_left hj_le,
      min_eq_left (by omega : j + 1 ≤ m x + 1)]
  -- Helper for composing `nodeVal` with `(q, j, A, x)` terms in arity `r`.
  have hCompNodeVal : ∀ {r : ℕ} {fq fj fA : (Fin r → ℕ) → ℕ} {fx : Fin p → (Fin r → ℕ) → ℕ},
      Generated base S fq → Generated base S fj → Generated base S fA →
      (∀ i, Generated base S (fx i)) →
      Generated base S (fun v : Fin r → ℕ =>
        nodeVal (Fin.cons (fq v) (Fin.cons (fj v) (Fin.cons (fA v) (fun i => fx i v))))) := by
    intro r fq fj fA fx hfq hfj hfA hfx
    refine (Generated.comp hNodeVal
      (gs := Fin.cons fq (Fin.cons fj (Fin.cons fA fx))) ?_).of_eq fun v => rfl
    intro idx
    exact Fin.cases hfq (fun idx => Fin.cases hfj (fun idx => Fin.cases hfA hfx idx) idx) idx
  -- Leaf agreement `leafPred(q, A, x)`: `q < 2^(m x) → nodeVal(q, 0, A, x) = bMask(q, x)`.
  let leafPred : (Fin (p + 2) → ℕ) → ℕ := fun v =>
    let q := v 0
    let A := v 1
    let x := fun i => v i.succ.succ
    if q < 2 ^ m x → nodeVal (Fin.cons q (Fin.cons 0 (Fin.cons A x))) = bMask (Fin.cons q x)
    then 1 else 0
  have hLeafPred : Generated base S leafPred := by
    have hM2 := Generated.reindex hM (fun i : Fin p => i.succ.succ)
    have hm2 := Generated.reindex hm (fun i : Fin p => i.succ.succ)
    have h2m2 : Generated base S (fun v : Fin (p + 2) → ℕ =>
        2 ^ m (fun i => v i.succ.succ)) :=
      (H.bexp_gen hM2 hm2).of_eq fun v =>
        bexp_eq_of_le (by have := hm_le (fun i => v i.succ.succ); omega)
    have hLt := H.ltInd (.proj 0) h2m2
    have hNV0 := hCompNodeVal (.proj (p := p + 2) 0) (H.zero (p + 2)) (.proj 1)
      (fun i => .proj i.succ.succ)
    have hBM2 := Generated.apply_cons hbMask (.proj (p := p + 2) 0) (fun i => .proj i.succ.succ)
    exact (H.ifNat hLt (H.one (p + 2)) (H.eqInd hNV0 hBM2)).of_eq fun v => by
      dsimp only [leafPred, ifNat]
      by_cases hlt : v 0 < 2 ^ m (fun i => v i.succ.succ)
      · by_cases heq : nodeVal (Fin.cons (v 0) (Fin.cons 0 (Fin.cons (v 1)
            (fun i => v i.succ.succ)))) = bMask (Fin.cons (v 0) (fun i => v i.succ.succ))
        · simp [hlt, heq]
        · simp [hlt, heq]
      · simp [hlt]
  let leafOK : (Fin (p + 1) → ℕ) → ℕ := fun v => by
    classical
    exact if ∀ q ≤ ell (M (Fin.tail v)), leafPred (Fin.cons q v) = 1 then 1 else 0
  have hLeafOK : Generated base S leafOK :=
    H.boundedForall (Generated.reindex hM Fin.succ) hLeafPred
      (fun q v => by dsimp only [leafPred]; split_ifs <;> omega)
  -- Internal-node addition check `stepPred(q, j, A, x)`.
  let stepPred : (Fin (p + 3) → ℕ) → ℕ := fun w =>
    let q := w 0
    let j := w 1
    let A := w 2
    let x := fun i => w i.succ.succ.succ
    if (j < m x ∧ q < 2 ^ (m x - (j + 1))) →
        nodeVal (Fin.cons q (Fin.cons (j + 1) (Fin.cons A x))) =
        nodeVal (Fin.cons (2 * q) (Fin.cons j (Fin.cons A x))) +
        nodeVal (Fin.cons (2 * q + 1) (Fin.cons j (Fin.cons A x)))
    then 1 else 0
  have hStepPred : Generated base S stepPred := by
    have hM3 := Generated.reindex hM (fun i : Fin p => i.succ.succ.succ)
    have hm3 := Generated.reindex hm (fun i : Fin p => i.succ.succ.succ)
    have hJlt := H.ltInd (.proj (p := p + 3) 1) hm3
    have h2Sub : Generated base S (fun w : Fin (p + 3) → ℕ =>
        2 ^ (m (fun i => w i.succ.succ.succ) - (w 1 + 1))) :=
      (H.bexp_gen hM3 (H.sub hm3 (H.add (.proj 1) (H.one (p + 3))))).of_eq fun w =>
        bexp_eq_of_le (by have := hm_le (fun i => w i.succ.succ.succ); omega)
    have hQlt := H.ltInd (.proj (p := p + 3) 0) h2Sub
    have hCond : Generated base S (fun w : Fin (p + 3) → ℕ =>
        if w 1 < m (fun i => w i.succ.succ.succ) ∧
           w 0 < 2 ^ (m (fun i => w i.succ.succ.succ) - (w 1 + 1)) then 1 else 0) :=
      (H.ifNat hJlt (H.zero (p + 3)) hQlt).of_eq fun w => by
        dsimp only [ifNat]
        by_cases h1 : w 1 < m (fun i => w i.succ.succ.succ) <;>
        by_cases h2 : w 0 < 2 ^ (m (fun i => w i.succ.succ.succ) - (w 1 + 1)) <;>
        simp [h1, h2]
    have hLhs := hCompNodeVal (.proj (p := p + 3) 0) (H.add (.proj 1) (H.one (p + 3))) (.proj 2)
      (fun i => .proj i.succ.succ.succ)
    have hRhsL := hCompNodeVal (H.twoMul (.proj (p := p + 3) 0)) (.proj 1) (.proj 2)
      (fun i => .proj i.succ.succ.succ)
    have hRhsR := hCompNodeVal (H.add (H.twoMul (.proj (p := p + 3) 0)) (H.one (p + 3)))
      (.proj 1) (.proj 2) (fun i => .proj i.succ.succ.succ)
    exact (H.ifNat hCond (H.one (p + 3)) (H.eqInd hLhs (H.add hRhsL hRhsR))).of_eq fun w => by
      dsimp only [stepPred, ifNat]
      by_cases hc : w 1 < m (fun i => w i.succ.succ.succ) ∧
          w 0 < 2 ^ (m (fun i => w i.succ.succ.succ) - (w 1 + 1))
      · rw [ite_eq_left hc, ite_eq_right Nat.one_ne_zero]
        by_cases heq : nodeVal (Fin.cons (w 0) (Fin.cons (w 1 + 1) (Fin.cons (w 2)
            (fun i => w i.succ.succ.succ)))) =
            nodeVal (Fin.cons (2 * w 0) (Fin.cons (w 1) (Fin.cons (w 2)
            (fun i => w i.succ.succ.succ)))) +
            nodeVal (Fin.cons (2 * w 0 + 1) (Fin.cons (w 1) (Fin.cons (w 2)
            (fun i => w i.succ.succ.succ))))
        · rw [ite_eq_left heq, ite_eq_left (fun _ => heq)]
        · rw [ite_eq_right heq, ite_eq_right (fun h => heq (h hc))]
      · rw [ite_eq_right hc, ite_eq_left rfl, ite_eq_left (fun h => absurd h hc)]
  let stepForJ : (Fin (p + 2) → ℕ) → ℕ := fun v => by
    classical
    exact if ∀ q ≤ ell (M (fun i => v i.succ.succ)), stepPred (Fin.cons q v) = 1 then 1 else 0
  have hStepForJ : Generated base S stepForJ :=
    H.boundedForall (Generated.reindex hM (fun i : Fin p => i.succ.succ)) hStepPred
      (fun q v => by dsimp only [stepPred]; split_ifs <;> omega)
  let stepOK : (Fin (p + 1) → ℕ) → ℕ := fun v => by
    classical
    exact if ∀ j ≤ ell (M (Fin.tail v)), stepForJ (Fin.cons j v) = 1 then 1 else 0
  have hStepOK : Generated base S stepOK :=
    H.boundedForall (Generated.reindex hM Fin.succ) hStepForJ
      (fun j v => by classical dsimp only [stepForJ]; split_ifs <;> omega)
  let validTree : (Fin (p + 1) → ℕ) → ℕ := fun v =>
    if leafOK v = 1 ∧ stepOK v = 1 then 1 else 0
  have hValidTree : Generated base S validTree :=
    (H.ifNat hLeafOK (H.zero (p + 1)) hStepOK).of_eq fun v => by
      classical
      dsimp only [validTree, ifNat]
      have hl01 : leafOK v ≤ 1 := by dsimp only [leafOK]; split_ifs <;> omega
      have hs01 : stepOK v ≤ 1 := by dsimp only [stepOK]; split_ifs <;> omega
      by_cases hl : leafOK v = 1
      · rw [hl, ite_eq_right Nat.one_ne_zero]
        by_cases hs : stepOK v = 1
        · rw [hs, ite_eq_left ⟨rfl, rfl⟩]
        · have hs0 : stepOK v = 0 := by omega
          rw [hs0, ite_eq_right (by omega)]
      · have hl0 : leafOK v = 0 := by omega
        rw [hl0, ite_eq_left rfl, ite_eq_right (by omega)]
  -- Root value `rootVal(A, x) = nodeVal(0, m x, A, x)`.
  let rootVal : (Fin (p + 1) → ℕ) → ℕ := fun v =>
    nodeVal (Fin.cons 0 (Fin.cons (m (Fin.tail v)) (Fin.cons (v 0) (Fin.tail v))))
  have hRootVal : Generated base S rootVal :=
    hCompNodeVal (H.zero (p + 1)) (Generated.reindex hm Fin.succ) (.proj 0)
      (fun i => .proj i.succ)
  -- Extract the unique valid root value via `H.boundedMin_gen`.
  have hMin : Generated base S (fun x : Fin p → ℕ =>
      boundedMinVal (ell (M x)) (fun A => rootVal (Fin.cons A x))
        (fun A => validTree (Fin.cons A x)) 0) :=
    H.boundedMin_gen hM hM (H.ell hM) (H.zero p) hRootVal hValidTree (fun _ => le_rfl)
      (fun A x _ _ => by
        have hlt : rootVal (Fin.cons A x) < 2 ^ (m x + 1) := by
          have h1 := hNodeVal_eq 0 (m x) A x le_rfl (by simp)
          dsimp only [rootVal]
          simp only [Fin.cons_zero, Fin.tail_cons]
          rw [h1]
          exact Nat.mod_lt _ (Nat.two_pow_pos _)
        exact hlt.trans_le (Nat.pow_le_pow_right (by decide) (hm_le x)))
  refine hMin.of_eq fun x => ?_
  classical
  let f : ℕ → ℕ := fun k => bMask (Fin.cons k x)
  have hf01 : ∀ k, f k ≤ 1 := fun k => hbMask01 k x
  have hRootSum : treeNodeSum f (m x) 0 = ∑ k ∈ range (L x), b (Fin.cons k x) := by
    simp only [treeNodeSum, zero_mul, zero_add]
    rw [← Finset.sum_subset (Finset.range_mono (hLm x))]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hlt : k < L x := Finset.mem_range.mp hk
      dsimp only [f, bMask]
      simp [hlt]
    · intro k _ hk
      have hnot : ¬(k < L x) := fun h => hk (Finset.mem_range.mpr h)
      dsimp only [f, bMask]
      simp [hnot]
  -- Uniqueness: any valid tree witness `A` computes `treeNodeSum f j q` at every node `(j, q)`.
  have hUniq : ∀ A, validTree (Fin.cons A x) = 1 →
      ∀ j ≤ m x, ∀ q < 2 ^ (m x - j),
        sliceBits A (treeNodePos (m x) j q) (j + 1) = treeNodeSum f j q := by
    intro A hV j hj
    have hV' : leafOK (Fin.cons A x) = 1 ∧ stepOK (Fin.cons A x) = 1 := by
      dsimp only [validTree] at hV
      by_cases h : leafOK (Fin.cons A x) = 1 ∧ stepOK (Fin.cons A x) = 1
      · exact h
      · rw [ite_eq_right h] at hV; omega
    have hLeafAll : ∀ q ≤ ell (M x), leafPred (Fin.cons q (Fin.cons A x)) = 1 := by
      have hL := hV'.1
      dsimp only [leafOK] at hL; simp only [Fin.tail_cons] at hL
      by_cases h : ∀ q ≤ ell (M x), leafPred (Fin.cons q (Fin.cons A x)) = 1
      · exact h
      · rw [ite_eq_right h] at hL; omega
    have hStepAll : ∀ j ≤ ell (M x), ∀ q ≤ ell (M x),
        stepPred (Fin.cons q (Fin.cons j (Fin.cons A x))) = 1 := by
      intro j' hj' q' hq'
      have hS := hV'.2
      dsimp only [stepOK] at hS; simp only [Fin.tail_cons] at hS
      have hJ : stepForJ (Fin.cons j' (Fin.cons A x)) = 1 := by
        by_cases h : ∀ j' ≤ ell (M x), stepForJ (Fin.cons j' (Fin.cons A x)) = 1
        · exact h j' hj'
        · rw [ite_eq_right h] at hS; omega
      dsimp only [stepForJ] at hJ
      have htail2 : (fun i : Fin p => (Fin.cons j' (Fin.cons A x) : Fin (p + 2) → ℕ) i.succ.succ) =
          x := rfl
      rw [htail2] at hJ
      by_cases h : ∀ q' ≤ ell (M x), stepPred (Fin.cons q' (Fin.cons j' (Fin.cons A x))) = 1
      · exact h q' hq'
      · rw [ite_eq_right h] at hJ; omega
    induction j with
    | zero =>
      intro q hq
      rw [Nat.sub_zero] at hq
      have hq_le : q ≤ ell (M x) := hq.le.trans (h2pow_le x)
      have hp := hLeafAll q hq_le
      change (if q < 2 ^ m x → nodeVal (Fin.cons q (Fin.cons 0 (Fin.cons A x))) =
          bMask (Fin.cons q x) then 1 else 0) = 1 at hp
      have heq : nodeVal (Fin.cons q (Fin.cons 0 (Fin.cons A x))) = bMask (Fin.cons q x) := by
        by_cases h : q < 2 ^ m x → nodeVal (Fin.cons q (Fin.cons 0 (Fin.cons A x))) =
            bMask (Fin.cons q x)
        · exact h hq
        · rw [ite_eq_right h] at hp; omega
      rw [hNodeVal_eq q 0 A x (Nat.zero_le _) (by simpa using hq)] at heq
      rw [heq, treeNodeSum_zero]
    | succ j ih =>
      intro q hq
      have hj_lt : j < m x := by omega
      have h2q : 2 * q < 2 ^ (m x - j) := by
        rw [show m x - j = (m x - (j + 1)) + 1 by omega, pow_succ']; omega
      have h2q1 : 2 * q + 1 < 2 ^ (m x - j) := by
        rw [show m x - j = (m x - (j + 1)) + 1 by omega, pow_succ']; omega
      have hq_le : q ≤ ell (M x) :=
        (hq.le.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))).trans (h2pow_le x)
      have hj_le : j ≤ ell (M x) := by have := hm_le x; omega
      have hp := hStepAll j hj_le q hq_le
      change (if (j < m x ∧ q < 2 ^ (m x - (j + 1))) →
          nodeVal (Fin.cons q (Fin.cons (j + 1) (Fin.cons A x))) =
          nodeVal (Fin.cons (2 * q) (Fin.cons j (Fin.cons A x))) +
          nodeVal (Fin.cons (2 * q + 1) (Fin.cons j (Fin.cons A x))) then 1 else 0) = 1 at hp
      have heq : nodeVal (Fin.cons q (Fin.cons (j + 1) (Fin.cons A x))) =
          nodeVal (Fin.cons (2 * q) (Fin.cons j (Fin.cons A x))) +
          nodeVal (Fin.cons (2 * q + 1) (Fin.cons j (Fin.cons A x))) := by
        by_cases h : (j < m x ∧ q < 2 ^ (m x - (j + 1))) →
            nodeVal (Fin.cons q (Fin.cons (j + 1) (Fin.cons A x))) =
            nodeVal (Fin.cons (2 * q) (Fin.cons j (Fin.cons A x))) +
            nodeVal (Fin.cons (2 * q + 1) (Fin.cons j (Fin.cons A x)))
        · exact h ⟨hj_lt, hq⟩
        · rw [ite_eq_right h] at hp; omega
      rw [hNodeVal_eq q (j + 1) A x hj hq,
        hNodeVal_eq (2 * q) j A x (by omega) h2q,
        hNodeVal_eq (2 * q + 1) j A x (by omega) h2q1] at heq
      rw [heq, ih (by omega) (2 * q) h2q, ih (by omega) (2 * q + 1) h2q1, treeNodeSum_succ]
  -- Existence witness: `A₀ = canonicalTree (m x) f ≤ ell (M x)` satisfies `validTree`.
  let A₀ := canonicalTree (m x) f
  have hA₀_le : A₀ ≤ ell (M x) := (canonicalTree_lt (m x) f hf01).le.trans (hMbound x)
  have hA₀_valid : validTree (Fin.cons A₀ x) = 1 := by
    have hLeaf : leafOK (Fin.cons A₀ x) = 1 := by
      dsimp only [leafOK]; simp only [Fin.tail_cons]
      refine ite_eq_left fun q _ => ?_
      change (if q < 2 ^ m x → nodeVal (Fin.cons q (Fin.cons 0 (Fin.cons A₀ x))) =
          bMask (Fin.cons q x) then 1 else 0) = 1
      refine ite_eq_left fun hq => ?_
      rw [hNodeVal_eq q 0 A₀ x (Nat.zero_le _) (by simpa using hq),
        sliceBits_canonicalTree (m x) f hf01 0 q (Nat.zero_le _) (by simpa using hq),
        treeNodeSum_zero]
    have hStep : stepOK (Fin.cons A₀ x) = 1 := by
      dsimp only [stepOK]; simp only [Fin.tail_cons]
      refine ite_eq_left fun j _ => ?_
      dsimp only [stepForJ]
      have htail2 : (fun i : Fin p =>
          (Fin.cons j (Fin.cons A₀ x) : Fin (p + 2) → ℕ) i.succ.succ) = x := rfl
      rw [htail2]
      refine ite_eq_left fun q _ => ?_
      change (if (j < m x ∧ q < 2 ^ (m x - (j + 1))) →
          nodeVal (Fin.cons q (Fin.cons (j + 1) (Fin.cons A₀ x))) =
          nodeVal (Fin.cons (2 * q) (Fin.cons j (Fin.cons A₀ x))) +
          nodeVal (Fin.cons (2 * q + 1) (Fin.cons j (Fin.cons A₀ x))) then 1 else 0) = 1
      refine ite_eq_left fun ⟨hj, hq⟩ => ?_
      have h2q : 2 * q < 2 ^ (m x - j) := by
        rw [show m x - j = (m x - (j + 1)) + 1 by omega, pow_succ']; omega
      have h2q1 : 2 * q + 1 < 2 ^ (m x - j) := by
        rw [show m x - j = (m x - (j + 1)) + 1 by omega, pow_succ']; omega
      rw [hNodeVal_eq q (j + 1) A₀ x (by omega) hq,
        hNodeVal_eq (2 * q) j A₀ x (by omega) h2q,
        hNodeVal_eq (2 * q + 1) j A₀ x (by omega) h2q1,
        sliceBits_canonicalTree (m x) f hf01 (j + 1) q (by omega) hq,
        sliceBits_canonicalTree (m x) f hf01 j (2 * q) (by omega) h2q,
        sliceBits_canonicalTree (m x) f hf01 j (2 * q + 1) (by omega) h2q1,
        treeNodeSum_succ]
    dsimp only [validTree]
    exact ite_eq_left ⟨hLeaf, hStep⟩
  obtain ⟨⟨Astar, _, hVstar, hRstar⟩, _⟩ :=
    boundedMinVal_spec (B := ell (M x)) (g := fun A => rootVal (Fin.cons A x))
      (P := fun A => validTree (Fin.cons A x)) (d := 0) ⟨A₀, hA₀_le, hA₀_valid⟩
  rw [← hRstar]
  dsimp only [rootVal]
  simp only [Fin.cons_zero, Fin.tail_cons]
  rw [hNodeVal_eq 0 (m x) Astar x le_rfl (by simp),
    hUniq Astar hVstar (m x) le_rfl 0 (by simp), hRootSum]

/-- Explicit division-modulo characterization of `sliceBits`. -/
theorem sliceBits_eq_div_mod (A pos w : ℕ) : sliceBits A pos w = (A / 2 ^ pos) % 2 ^ w := rfl

end Papers.arxiv_2508_19392
