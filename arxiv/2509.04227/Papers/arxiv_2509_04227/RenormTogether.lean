module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Lu, Wolfgang Steiner, Yuru Zou,
   "Hausdorff dimension of double‐base expansions and binary shifts with a hole",
   arXiv:2509.04227, https://arxiv.org/abs/2509.04227, DOI: https://doi.org/10.1112/blms.70344.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_04227.Renormalization

/-!
# Overlapping Shift Regime and Periodic-Pair Combinatorics for Binary Hole Subshifts

This module establishes the purely symbolic combinatorics of binary open-hole subshifts needed for
the overlapping shift renormalization regime and for the equal-dimension
theorem on periodic hole endpoints, corresponding to
Section 3 of Lu, Steiner, and Zou, *Hausdorff dimension of double base expansions and binary shifts
with a hole*:

1. **Overlapping shift regime**:
   - Mutual shift case (`shift i a = b` and `shift m b = a` for `i ≥ 1, m ≥ 1`): explicit binary
     substitution `φ` (`φ(0) = a_0 … a_{i-1}`, `φ(1) = b_0 … b_{m-1}`) realizing `a = φ((01)^∞)`
     and `b = φ((10)^∞)` with `a ≺ φ(0110^∞)` and `φ(1001^∞) ≺ b`.
   - One-sided shift case (`shift m b = a` with minimal `m ≥ 1`, `shift i a ≠ b` for all `i ≥ 1`):
     substitutions `togetherSubst a b m k` (`φ'_k(0) = a_0 … a_{n_k - 1}`,
     `φ'_k(1) = b_0 … b_{m - 1}`) satisfying `(φ'_k(01^∞), φ'_k(1^∞)) ∈ admissiblePairs`,
     monotonicity `φ'_k(01^∞) ≼ a`, convergence `φ'_k(01^∞) → a`, the
     one-point tail decomposition `holeShift a b \ holeShift a (φ'_k(1^∞)) ⊆ ⋃ w, {w b}`, and the
     right-extremum dichotomy for `(a', b')` near `(a, b)`.

## Main declarations

* `exists_binSubst_of_mutual_shift`: mutual positive-shift representation
  `a = φ((01)^∞)` and `b = φ((10)^∞)`.
* `togetherSubst`, `togetherSubst_mem_admissiblePairs`,
  `toLex_togetherSubst_le`, `tendsto_togetherSubst`,
  `holeShift_sdiff_togetherSubst_subset`,
  `exists_togetherSubst_rightExt_dichotomy`,
  `together_renorm_dichotomy`: symbolic renormalization family `φ'_k` and
  complete dichotomy for .

## Source correspondence

* `uniquehd.tex`:
  - , , , , :
    `exists_binSubst_of_mutual_shift`, `togetherSubst`, `togetherSubst_mem_admissiblePairs`,
    `exists_togetherSubst_rightExt_dichotomy`, `together_renorm_dichotomy`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function PiNat Set SymbolicDynamics.FullShift
open scoped Topology

namespace Papers.arxiv_2509_04227

private theorem fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
private theorem fin2_le_one (i : Fin 2) : i ≤ 1 := by fin_cases i <;> decide
private theorem fin2_zero_le (i : Fin 2) : 0 ≤ i := by fin_cases i <;> decide
private theorem fin2_lt_iff {i j : Fin 2} : i < j ↔ i = 0 ∧ j = 1 := by
  fin_cases i <;> fin_cases j <;> decide

/-! ### 1. Mutual positive-shift regime (`shift i a = b` and `shift m b = a`) -/

/-- If `a 0 = 0`, `b 0 = 1`, `shift i a = b` (`i ≥ 1`), and `shift m b = a` (`m ≥ 1`), then there
exists a binary order-preserving substitution `φ` with `a = φ((01)^∞)`, `b = φ((10)^∞)`,
`a ≺ φ(0110^∞)`, and `φ(1001^∞) ≺ b`. -/
theorem exists_binSubst_of_mutual_shift {a b : ℕ → Fin 2} (ha0 : a 0 = 0) (hb0 : b 0 = 1)
    {i m : ℕ} (hi : 1 ≤ i) (hm : 1 ≤ m) (hsha : shift i a = b) (hshb : shift m b = a) :
    ∃ φ : BinSubst,
      a = φ.evalSeq (periodicWord [0, 1]) ∧
      b = φ.evalSeq (periodicWord [1, 0]) ∧
      toLex a < toLex (φ.evalSeq (prependWord [0, 1, 1] zeroSeq)) ∧
      toLex (φ.evalSeq (prependWord [1, 0, 0] oneSeq)) < toLex b := by
  let φ : BinSubst :=
    { w0 := prefixList a i
      w1 := prefixList b m
      hw0 := ha0 ▸ prefixList_exists_cons hi
      hw1 := hb0 ▸ prefixList_exists_cons hm }
  have ha_step : a = prependWord φ.w0 b := by
    rw [← hsha]; exact (prependWord_prefixList_shift a i).symm
  have hb_step : b = prependWord φ.w1 a := by
    rw [← hshb]; exact (prependWord_prefixList_shift b m).symm
  have ha_per : a = periodicWord (φ.w0 ++ φ.w1) := by
    have hne : φ.w0 ++ φ.w1 ≠ [] := List.ne_nil_of_length_pos (by simp [φ]; omega)
    exact ((periodicWord_eq_iff_prependWord_eq hne).mpr (by
      rw [prependWord_append, ← hb_step, ← ha_step])).symm
  have hb_per : b = periodicWord (φ.w1 ++ φ.w0) := by
    have hne : φ.w1 ++ φ.w0 ≠ [] := List.ne_nil_of_length_pos (by simp [φ]; omega)
    exact ((periodicWord_eq_iff_prependWord_eq hne).mpr (by
      rw [prependWord_append, ← ha_step, ← hb_step])).symm
  have hev01 : φ.evalSeq (periodicWord [0, 1]) = a := by
    rw [φ.evalSeq_periodicWord (by simp), BinSubst.evalWord_cons, BinSubst.evalWord_cons,
      BinSubst.evalWord_nil, List.append_nil, BinSubst.word_zero, BinSubst.word_one, ha_per]
  have hev10 : φ.evalSeq (periodicWord [1, 0]) = b := by
    rw [φ.evalSeq_periodicWord (by simp), BinSubst.evalWord_cons, BinSubst.evalWord_cons,
      BinSubst.evalWord_nil, List.append_nil, BinSubst.word_one, BinSubst.word_zero, hb_per]
  refine ⟨φ, hev01.symm, hev10.symm, ?_, ?_⟩
  · rw [← hev01, φ.toLex_evalSeq_lt_iff]
    refine toLex_lt_of_prefix_eq (k := 2) (fun j hj ↦ ?_) ?_
    · rcases j with _ | _ | j
      · rw [periodicWord_apply_of_lt (by simp), prependWord_apply_of_lt (by simp)]; rfl
      · rw [periodicWord_apply_of_lt (by simp), prependWord_apply_of_lt (by simp)]; rfl
      · omega
    · rw [periodicWord_apply_of_ne_nil (by simp), prependWord_apply_of_lt (by simp)]
      decide
  · rw [← hev10, φ.toLex_evalSeq_lt_iff]
    refine toLex_lt_of_prefix_eq (k := 2) (fun j hj ↦ ?_) ?_
    · rcases j with _ | _ | j
      · rw [prependWord_apply_of_lt (by simp), periodicWord_apply_of_lt (by simp)]; rfl
      · rw [prependWord_apply_of_lt (by simp), periodicWord_apply_of_lt (by simp)]; rfl
      · omega
    · rw [prependWord_apply_of_lt (by simp), periodicWord_apply_of_ne_nil (by simp)]
      decide

/-! ### 2. One-sided overlapping shift regime (`shift m b = a`, `m` minimal, `shift i a ≠ b`) -/

/-- Approximating binary substitution $\varphi'_k$ in the overlapping shift regime:
$\varphi'_k(0) = a_0 \cdots a_{n_k - 1}$ and $\varphi'_k(1) = b_0 \cdots b_{m - 1}$
(defaulting to `BinSubst.id` when `a 0 = 0 ∧ b 0 = 1 ∧ 1 ≤ m` does not hold). -/
def togetherSubst (a b : ℕ → Fin 2) (m k : ℕ) : BinSubst := by
  classical
  exact if h : a 0 = 0 ∧ b 0 = 1 ∧ 1 ≤ m ∧ 1 ≤ renormIdx a b k then
    { w0 := prefixList a (renormIdx a b k)
      w1 := prefixList b m
      hw0 := h.1 ▸ prefixList_exists_cons h.2.2.2
      hw1 := h.2.1 ▸ prefixList_exists_cons h.2.2.1 }
  else BinSubst.id

/-- Definitional expansion of `togetherSubst`. -/
theorem togetherSubst_def (a b : ℕ → Fin 2) (m k : ℕ) :
    togetherSubst a b m k = by
      classical
      exact if h : a 0 = 0 ∧ b 0 = 1 ∧ 1 ≤ m ∧ 1 ≤ renormIdx a b k then
        ⟨prefixList a (renormIdx a b k), prefixList b m,
          h.1 ▸ prefixList_exists_cons h.2.2.2, h.2.1 ▸ prefixList_exists_cons h.2.2.1⟩
      else BinSubst.id := rfl

/-- Image of `0` under `togetherSubst a b m k` in the non-degenerate one-sided shift regime. -/
theorem togetherSubst_w0 {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs) (ha1 : a 1 = 1)
    (hsh_a : ∀ i ≥ 1, shift i a ≠ b) {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (togetherSubst a b m k).w0 = prefixList a (renormIdx a b k) := by
  classical
  obtain ⟨ha0, hb0, _, _⟩ := mem_admissiblePairs_iff.mp hW
  have hnk : 1 ≤ renormIdx a b k := by have := add_one_le_renormIdx hW ha1 hsh_a k; omega
  rw [togetherSubst_def]; split_ifs <;> [rfl; (exfalso; tauto)]

/-- Image of `1` under `togetherSubst a b m k` in the non-degenerate one-sided shift regime. -/
theorem togetherSubst_w1 {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs) (ha1 : a 1 = 1)
    (hsh_a : ∀ i ≥ 1, shift i a ≠ b) {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (togetherSubst a b m k).w1 = prefixList b m := by
  classical
  obtain ⟨ha0, hb0, _, _⟩ := mem_admissiblePairs_iff.mp hW
  have hnk : 1 ≤ renormIdx a b k := by have := add_one_le_renormIdx hW ha1 hsh_a k; omega
  rw [togetherSubst_def]; split_ifs <;> [rfl; (exfalso; tauto)]

/-- When `shift m b = a` (`m ≥ 1`), every sequence in
`holeShift a b \ holeShift a (periodicWord (prefixList b m))` is of the form `prependWord w b` for
some finite prefix `w`. -/
theorem holeShift_sdiff_periodicWord_prefixList_subset {a b : ℕ → Fin 2}
    (hW : (a, b) ∈ admissiblePairs) {m : ℕ} (hm : 1 ≤ m) (hshb : shift m b = a) :
    holeShift a b \ holeShift a (periodicWord (prefixList b m)) ⊆
      ⋃ w : List (Fin 2), {prependWord w b} := by
  obtain ⟨ha0, hb0, _, _⟩ := mem_admissiblePairs_iff.mp hW
  have hb_eq : b = prependWord (prefixList b m) a := by
    rw [← hshb]; exact (prependWord_prefixList_shift b m).symm
  have hv1 : ∃ t, prefixList b m = 1 :: t := hb0 ▸ prefixList_exists_cons hm
  have hsub := holeShift_prependWord_sdiff_periodicWord_subset_right ha0 hv1
  rwa [← hb_eq] at hsub

private theorem mem_holeShift_periodicWord_prefixList_of_no_shift {a b : ℕ → Fin 2}
    (hW : (a, b) ∈ admissiblePairs) (hsh_a : ∀ i ≥ 1, shift i a ≠ b) {m : ℕ} (hm : 1 ≤ m)
    (hshb : shift m b = a) :
    a ∈ holeShift a (periodicWord (prefixList b m)) := by
  by_contra hnot
  obtain ⟨_, hb0, ha_mem, _⟩ := mem_admissiblePairs_iff.mp hW
  have hmem := holeShift_sdiff_periodicWord_prefixList_subset hW hm hshb ⟨ha_mem, hnot⟩
  rw [mem_iUnion] at hmem
  rcases hmem with ⟨w, hw⟩
  rw [mem_singleton_iff] at hw
  have hw_pos : 1 ≤ w.length := by
    rcases w with _ | ⟨c, w⟩
    · rw [prependWord_nil] at hw
      have ha0 : a 0 = 0 := (mem_admissiblePairs_iff.mp hW).1
      rw [hw, hb0] at ha0; exact (one_ne_zero ha0).elim
    · simp
  have hsh : shift w.length a = b := by
    conv_lhs => rw [hw, shift_length_prependWord]
  exact hsh_a w.length hw_pos hsh

private theorem prependWord_periodicWord_le_self {a b : ℕ → Fin 2}
    (hW : (a, b) ∈ admissiblePairs) (hsh_a : ∀ i ≥ 1, shift i a ≠ b) {m : ℕ} (hm : 1 ≤ m)
    (hshb : shift m b = a) {i : ℕ} (hai : a i = 1) :
    toLex (prependWord (prefixList a i) (periodicWord (prefixList b m))) ≤ toLex a := by
  have ha_mem' := mem_holeShift_periodicWord_prefixList_of_no_shift hW hsh_a hm hshb
  obtain ⟨ha0, hb0, _, _⟩ := mem_admissiblePairs_iff.mp hW
  have hp0 : periodicWord (prefixList b m) 0 = 1 := by
    rw [periodicWord_apply_of_lt (by simp; omega), getElem_prefixList]; exact hb0
  have hle : toLex (periodicWord (prefixList b m)) ≤ toLex (shift i a) :=
    ((mem_holeShift_iff_of_zero_one ha0 hp0).mp ha_mem').2 i hai
  conv_rhs => rw [← prependWord_prefixList_shift a i]
  exact (toLex_prependWord_le_iff _).mpr hle

/-- In the one-sided overlapping shift regime (`shift m b = a`, `shift i a ≠ b`), every cut-point
step satisfies `renormIdx a b (k + 1) - renormIdx a b k ≤ m`. -/
theorem renormIdx_sub_le_of_shift_eq {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs)
    (ha1 : a 1 = 1) (hsh_a : ∀ i ≥ 1, shift i a ≠ b) {m : ℕ} (hm : 1 ≤ m)
    (hshb : shift m b = a) (k : ℕ) :
    renormIdx a b (k + 1) - renormIdx a b k ≤ m := by
  have hstep := renormIdx_lt_succ hW ha1 hsh_a k
  set nk := renormIdx a b k
  have hnk1 : 1 ≤ nk := by have := add_one_le_renormIdx hW ha1 hsh_a k; omega
  have hle := prependWord_periodicWord_le_self hW hsh_a hm hshb hstep.2.1
  conv_rhs at hle => rw [← prependWord_prefixList_shift a nk]
  have hper_le : toLex (periodicWord (prefixList b m)) ≤ toLex (shift nk a) :=
    (toLex_prependWord_le_iff _).mp hle
  by_contra! hgt
  have hbm : periodicWord (prefixList b m) m = 1 := by
    have hne : prefixList b m ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
    rw [periodicWord_apply_of_ne_nil hne]
    have hmod : m % (prefixList b m).length = 0 := by rw [length_prefixList, Nat.mod_self]
    have h0 : (prefixList b m)[0]'(by simp; omega) = 1 := by
      rw [getElem_prefixList]; exact (mem_admissiblePairs_iff.mp hW).2.1
    simpa [hmod] using h0
  have ham0 : shift nk a m = 0 := by
    rw [shift_apply, hstep.2.2.2 (nk + m) (by omega) (by omega), Nat.add_sub_cancel_left]
    have hbm0 : b m = a 0 := by rw [← hshb, shift_apply, add_zero]
    exact hbm0.trans (mem_admissiblePairs_iff.mp hW).1
  have hpre : ∀ s < m, periodicWord (prefixList b m) s = shift nk a s := fun s hs ↦ by
    rw [periodicWord_apply_of_lt (by simp; omega), getElem_prefixList, shift_apply,
      hstep.2.2.2 (nk + s) (by omega) (by omega), Nat.add_sub_cancel_left]
  have h1 := Pi.apply_le_of_toLex hper_le hpre
  rw [hbm, ham0] at h1
  exact absurd h1 (by decide)

/-- Monotonicity $\varphi'_k(01^\infty) \preceq \mathbf{a}$ for all $k \ge 0$. -/
theorem toLex_togetherSubst_le {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs) (ha1 : a 1 = 1)
    (hsh_a : ∀ i ≥ 1, shift i a ≠ b) {m : ℕ} (hm : 1 ≤ m) (hshb : shift m b = a) (k : ℕ) :
    toLex ((togetherSubst a b m k).evalSeq (prependWord [0] oneSeq)) ≤ toLex a := by
  rw [(togetherSubst a b m k).evalSeq_prependWord, BinSubst.evalWord_singleton,
    BinSubst.word_zero, (togetherSubst a b m k).evalSeq_oneSeq,
    togetherSubst_w0 hW ha1 hsh_a hm k, togetherSubst_w1 hW ha1 hsh_a hm k]
  exact prependWord_periodicWord_le_self hW hsh_a hm hshb (apply_renormIdx_eq_one hW ha1 hsh_a k)

/-- Convergence $\varphi'_k(01^\infty) \to \mathbf{a}$ as $k \to \infty$ in the product topology. -/
theorem tendsto_togetherSubst {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs) (ha1 : a 1 = 1)
    (hsh_a : ∀ i ≥ 1, shift i a ≠ b) {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun k ↦ (togetherSubst a b m k).evalSeq (prependWord [0] oneSeq)) atTop (𝓝 a) := by
  rw [tendsto_pi_nhds]; intro r
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (r + 1)] with k hk
  have hr_lt : r < renormIdx a b k := by have := add_one_le_renormIdx hW ha1 hsh_a k; omega
  rw [(togetherSubst a b m k).evalSeq_prependWord, BinSubst.evalWord_singleton,
    BinSubst.word_zero, togetherSubst_w0 hW ha1 hsh_a hm k,
    prependWord_apply_of_lt (by simpa using hr_lt), getElem_prefixList]

/-- Tail decomposition $\Omega_{\mathbf{a}, \mathbf{b}} \setminus
\Omega_{\mathbf{a}, \varphi'_k(1^\infty)} \subseteq \bigcup_w \{w \mathbf{b}\}$. -/
theorem holeShift_sdiff_togetherSubst_subset {a b : ℕ → Fin 2}
    (hW : (a, b) ∈ admissiblePairs) (ha1 : a 1 = 1) (hsh_a : ∀ i ≥ 1, shift i a ≠ b)
    {m : ℕ} (hm : 1 ≤ m) (hshb : shift m b = a) (k : ℕ) :
    holeShift a b \ holeShift a ((togetherSubst a b m k).evalSeq oneSeq) ⊆
      ⋃ w : List (Fin 2), {prependWord w b} := by
  rw [(togetherSubst a b m k).evalSeq_oneSeq, togetherSubst_w1 hW ha1 hsh_a hm k]
  exact holeShift_sdiff_periodicWord_prefixList_subset hW hm hshb

private theorem exists_lt_le_renormIdx_sub_together {a b : ℕ → Fin 2}
    (hW : (a, b) ∈ admissiblePairs) (ha1 : a 1 = 1) (hsh_a : ∀ i ≥ 1, shift i a ≠ b) {j i : ℕ}
    (hji : renormIdx a b j ≤ i) (hilt : i < renormIdx a b (j + 1)) (hai : a i = 1) :
    ∃ t ≤ renormIdx a b (j + 1) - i, (∀ s < t, b s = a (i + s)) ∧ b t < a (i + t) := by
  have hstep := renormIdx_lt_succ hW ha1 hsh_a j
  obtain ⟨ha0, hb0, _, hb_mem⟩ := mem_admissiblePairs_iff.mp hW
  let d := renormIdx a b (j + 1) - i
  have hbi1 : b (i - renormIdx a b j) = 1 := (hstep.2.2.2 i hji hilt).symm.trans hai
  have hb_le_sh : toLex b ≤ toLex (shift (i - renormIdx a b j) b) :=
    ((mem_holeShift_iff_of_zero_one ha0 hb0).mp hb_mem).2 _ hbi1
  have hsh_lt_z : toLex (shift (i - renormIdx a b j) b) <
      toLex (prependWord (prefixList (shift i a) (d + 1)) zeroSeq) := by
    refine toLex_lt_of_prefix_eq (k := d) (fun s hs ↦ ?_) ?_
    · rw [prependWord_apply_of_lt (by simp; omega), getElem_prefixList, shift_apply, shift_apply,
        show i - renormIdx a b j + s = i + s - renormIdx a b j by omega,
        hstep.2.2.2 (i + s) (by omega) (by omega)]
    · rw [prependWord_apply_of_lt (by simp), getElem_prefixList, shift_apply, shift_apply,
        show i - renormIdx a b j + d = renormIdx a b (j + 1) - renormIdx a b j by omega,
        hstep.2.2.1, show i + d = renormIdx a b (j + 1) by omega,
        apply_renormIdx_eq_one hW ha1 hsh_a (j + 1)]; decide
  obtain ⟨t, ht_pre, ht_lt⟩ : ∃ t, (∀ s < t, b s =
      prependWord (prefixList (shift i a) (d + 1)) zeroSeq s) ∧
      b t < prependWord (prefixList (shift i a) (d + 1)) zeroSeq t := hb_le_sh.trans_lt hsh_lt_z
  have ht_le : t ≤ d := by
    by_contra! hgt
    rw [prependWord_apply_of_le (by simp; omega), zeroSeq_apply] at ht_lt
    exact (not_lt_of_ge (fin2_zero_le _) ht_lt).elim
  exact ⟨t, ht_le, fun s hs ↦ by
    simpa [prependWord_apply_of_lt (show s < (prefixList (shift i a) (d + 1)).length by
      simp; omega)] using ht_pre s hs, by
    simpa [prependWord_apply_of_lt (show t < (prefixList (shift i a) (d + 1)).length by
      simp; omega)] using ht_lt⟩

private theorem togetherSubst_ai3 {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs)
    (ha1 : a 1 = 1) (hsh_a : ∀ i ≥ 1, shift i a ≠ b) {m : ℕ} (hm : 1 ≤ m)
    (hshb : shift m b = a) {k i : ℕ} (hi1 : 1 ≤ i) (hi_lt : i < renormIdx a b k)
    (hai : a i = 1) :
    toLex (periodicWord (prefixList b m)) ≤
      toLex (prependWord (prefixList (shift i a) (renormIdx a b k - i))
        (periodicWord (prefixList b m))) := by
  have hsingle : ∀ j r, renormIdx a b j ≤ r → r < renormIdx a b (j + 1) → a r = 1 →
      toLex (periodicWord (prefixList b m)) ≤
        toLex (prependWord (prefixList (shift r a) (renormIdx a b (j + 1) - r))
          (periodicWord (prefixList b m))) := by
    intro j r hr1 hr2 har1
    obtain ⟨t, ht_le, ht_pre, ht_lt⟩ :=
      exists_lt_le_renormIdx_sub_together hW ha1 hsh_a hr1 hr2 har1
    have hstep_le : renormIdx a b (j + 1) - renormIdx a b j ≤ m :=
      renormIdx_sub_le_of_shift_eq hW ha1 hsh_a hm hshb j
    rcases lt_or_eq_of_le (by omega : t ≤ m) with ht_lt_m | rfl
    · refine (toLex_lt_of_prefix_eq (k := t) (fun s hs ↦ ?_) ?_).le
      · rw [periodicWord_apply_of_lt (by simp; omega), getElem_prefixList, ht_pre s hs]
        rcases lt_or_ge s (renormIdx a b (j + 1) - r) with hs_lt | hs_ge
        · rw [prependWord_apply_of_lt (by simp; omega), getElem_prefixList, shift_apply]
        · omega
      · rw [periodicWord_apply_of_lt (by simp; omega), getElem_prefixList]
        rcases lt_or_eq_of_le ht_le with ht_lt_d | ht_eq_d
        · rw [prependWord_apply_of_lt (by simp; omega), getElem_prefixList, shift_apply]
          exact ht_lt
        · rw [prependWord_apply_of_le (by simp; omega),
            show t - (prefixList (shift r a) (renormIdx a b (j + 1) - r)).length = 0 by
              simp; omega,
            periodicWord_apply_of_lt (by simp; omega), getElem_prefixList,
            (mem_admissiblePairs_iff.mp hW).2.1, (fin2_lt_iff.mp ht_lt).1]
          decide
    · have hd_eq : renormIdx a b (j + 1) - r = t := by omega
      have hpref_eq : prefixList (shift r a) t = prefixList b t :=
        List.ext_getElem (by simp) fun s _ hs2 ↦ by
          rw [getElem_prefixList, getElem_prefixList, shift_apply,
            (ht_pre s (by simpa using hs2)).symm]
      rw [hd_eq, hpref_eq, prependWord_periodicWord]
  induction k with
  | zero => simp at hi_lt; omega
  | succ k ih =>
    rcases lt_or_ge i (renormIdx a b k) with hi_lt_k | hi_ge_k
    · have hank1 : a (renormIdx a b k) = 1 := apply_renormIdx_eq_one hW ha1 hsh_a k
      have h1 := hsingle k (renormIdx a b k) le_rfl (renormIdx_lt_succ hW ha1 hsh_a k).1 hank1
      have h2 := ih hi_lt_k
      have hsplit : prefixList (shift i a) (renormIdx a b (k + 1) - i) =
          prefixList (shift i a) (renormIdx a b k - i) ++
            prefixList (shift (renormIdx a b k) a) (renormIdx a b (k + 1) - renormIdx a b k) := by
        have := prefixList_add (shift i a) (renormIdx a b k - i)
          (renormIdx a b (k + 1) - renormIdx a b k)
        have hlt := (renormIdx_lt_succ hW ha1 hsh_a k).1
        rwa [show renormIdx a b k - i + (renormIdx a b (k + 1) - renormIdx a b k) =
            renormIdx a b (k + 1) - i by omega,
          ← shift_add, show i + (renormIdx a b k - i) = renormIdx a b k by omega] at this
      rw [hsplit, prependWord_append]
      exact h2.trans ((toLex_prependWord_le_iff _).mpr h1)
    · exact hsingle k i hi_ge_k hi_lt hai

private theorem togetherSubst_ai2 {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs)
    (ha1 : a 1 = 1) (hsh_a : ∀ i ≥ 1, shift i a ≠ b) {m : ℕ} (hm : 1 ≤ m)
    (hshb : shift m b = a) {k i : ℕ} (hi1 : 1 ≤ i) (hi_le : i ≤ renormIdx a b k)
    (hai : a i = 1) :
    toLex (prependWord (prefixList a i) (periodicWord (prefixList b m))) ≤
      toLex (prependWord (prefixList a (renormIdx a b k)) (periodicWord (prefixList b m))) := by
  rcases eq_or_lt_of_le hi_le with rfl | hi_lt
  · exact le_rfl
  · have hsplit : prefixList a (renormIdx a b k) =
        prefixList a i ++ prefixList (shift i a) (renormIdx a b k - i) := by
      simpa [Nat.add_sub_of_le hi_lt.le] using prefixList_add a i (renormIdx a b k - i)
    rw [hsplit, prependWord_append, toLex_prependWord_le_iff]
    exact togetherSubst_ai3 hW ha1 hsh_a hm hshb hi1 hi_lt hai

private theorem togetherSubst_b_shift_zero {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs)
    (ha1 : a 1 = 1) (hsh_a : ∀ i ≥ 1, shift i a ≠ b) {m : ℕ} (hm : 1 ≤ m)
    (hshb : shift m b = a) (hmin : ∀ j, 1 ≤ j → j < m → shift j b ≠ a)
    {k i : ℕ} (hk : m < renormIdx a b k) (hi1 : 1 ≤ i) (hi_lt : i < m) (hbi0 : b i = 0) :
    toLex (prependWord (prefixList (shift i b) (m - i)) (periodicWord (prefixList b m))) ≤
      toLex (prependWord (prefixList a (renormIdx a b k)) (periodicWord (prefixList b m))) := by
  obtain ⟨ha0, hb0, _, hb_mem⟩ := mem_admissiblePairs_iff.mp hW
  have hsh_le : toLex (shift i b) ≤ toLex a :=
    ((mem_holeShift_iff_of_zero_one ha0 hb0).mp hb_mem).1 i hbi0
  by_cases hpre_eq : ∀ s < m - i, shift i b s = a s
  · have hpref_eq : prefixList (shift i b) (m - i) = prefixList a (m - i) :=
      List.ext_getElem (by simp) fun s _ hs2 ↦ by
        rw [getElem_prefixList, getElem_prefixList, hpre_eq s (by simpa using hs2)]
    have ha_mi1 : a (m - i) = 1 := by
      rcases fin2_eq_zero_or_one (a (m - i)) with h0 | h1
      · exfalso
        have ha_mem : a ∈ holeShift a b := (mem_admissiblePairs_iff.mp hW).2.2.1
        have hsha_le : toLex (shift (m - i) a) ≤ toLex a :=
          ((mem_holeShift_iff_of_zero_one ha0 hb0).mp ha_mem).1 (m - i) h0
        have hsh_ib : shift i b = prependWord (prefixList a (m - i)) a := by
          conv_lhs => rw [← prependWord_prefixList_shift (shift i b) (m - i)]
          rw [hpref_eq, ← shift_add, show i + (m - i) = m by omega, hshb]
        have ha_le_shib : toLex a ≤ toLex (shift i b) := by
          conv_lhs => rw [← prependWord_prefixList_shift a (m - i)]
          rw [hsh_ib, toLex_prependWord_le_iff]
          exact hsha_le
        exact hmin i hi1 hi_lt (toLex_inj.mp (le_antisymm hsh_le ha_le_shib))
      · exact h1
    rw [hpref_eq]
    exact togetherSubst_ai2 hW ha1 hsh_a hm hshb (by omega) (by omega) ha_mi1
  · push Not at hpre_eq
    classical
    let s₀ := Nat.find hpre_eq
    obtain ⟨hs₀_lt_mi, hs₀_ne⟩ := Nat.find_spec hpre_eq
    have hs₀_pre : ∀ s < s₀, shift i b s = a s := fun s hs ↦ by
      by_contra hne; exact Nat.find_min hpre_eq hs ⟨hs.trans hs₀_lt_mi, hne⟩
    have hs₀_lt_a : shift i b s₀ < a s₀ :=
      lt_of_le_of_ne (Pi.apply_le_of_toLex hsh_le hs₀_pre) hs₀_ne
    refine (toLex_lt_of_prefix_eq (k := s₀) (fun s hs ↦ ?_) ?_).le
    · rw [prependWord_apply_of_lt (by simp; omega), prependWord_apply_of_lt (by simp; omega),
        getElem_prefixList, getElem_prefixList]
      exact hs₀_pre s hs
    · rw [prependWord_apply_of_lt (by simp; omega), prependWord_apply_of_lt (by simp; omega),
        getElem_prefixList, getElem_prefixList]
      exact hs₀_lt_a

private theorem togetherSubst_b_shift_one {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs)
    {m : ℕ} (hm : 1 ≤ m) (hshb : shift m b = a) {i : ℕ} (hi1 : 1 ≤ i) (hi_lt : i < m)
    (hbi1 : b i = 1) :
    toLex (periodicWord (prefixList b m)) <
      toLex (prependWord (prefixList (shift i b) (m - i)) (periodicWord (prefixList b m))) := by
  obtain ⟨ha0, hb0, _, hb_mem⟩ := mem_admissiblePairs_iff.mp hW
  have hb_le_sh : toLex b ≤ toLex (shift i b) :=
    ((mem_holeShift_iff_of_zero_one ha0 hb0).mp hb_mem).2 i hbi1
  have hsh_lt : toLex (shift i b) <
      toLex (prependWord (prefixList (shift i b) (m - i)) (periodicWord (prefixList b m))) := by
    conv_lhs => rw [← prependWord_prefixList_shift (shift i b) (m - i)]
    rw [toLex_prependWord_lt_iff, ← shift_add, show i + (m - i) = m by omega, hshb]
    refine toLex_lt_of_zero_one ha0 ?_
    rw [periodicWord_apply_of_lt (by simp; omega), getElem_prefixList]; exact hb0
  have hb_lt := hb_le_sh.trans_lt hsh_lt
  obtain ⟨t, ht_pre, ht_lt⟩ : ∃ t, (∀ s < t, b s =
      prependWord (prefixList (shift i b) (m - i)) (periodicWord (prefixList b m)) s) ∧
      b t < prependWord (prefixList (shift i b) (m - i)) (periodicWord (prefixList b m)) t := hb_lt
  have ht_le : t ≤ m - i := by
    by_contra! hgt
    have hs_eq : ∀ s ≤ m - i, b s =
        prependWord (prefixList (shift i b) (m - i)) (periodicWord (prefixList b m)) s :=
      fun s hs ↦ ht_pre s (by omega)
    have hmi := hs_eq (m - i) le_rfl
    rw [prependWord_apply_of_le (by simp), length_prefixList, Nat.sub_self,
      periodicWord_apply_of_lt (by simp; omega), getElem_prefixList, hb0] at hmi
    have hpre_b : ∀ s < m - i, b s = shift i b s := fun s hs ↦ by
      have h1 := ht_pre s (by omega)
      rwa [prependWord_apply_of_lt (by simp; omega), getElem_prefixList] at h1
    have hle_mi : b (m - i) ≤ shift i b (m - i) := Pi.apply_le_of_toLex hb_le_sh hpre_b
    have hbmi0 : shift i b (m - i) = 0 := by
      rw [shift_apply, show i + (m - i) = m by omega]
      exact (show b m = a 0 by rw [← hshb, shift_apply, add_zero]).trans ha0
    rw [hbmi0, hmi] at hle_mi
    exact absurd hle_mi (by decide)
  refine toLex_lt_of_prefix_eq (k := t) (fun s hs ↦ ?_) ?_
  · rw [periodicWord_apply_of_lt (by simp; omega), getElem_prefixList]
    exact ht_pre s hs
  · rw [periodicWord_apply_of_lt (by simp; omega), getElem_prefixList]
    exact ht_lt

/-- **Admissibility of $(\varphi'_k(01^\infty), \varphi'_k(1^\infty))$**:
in the one-sided overlapping shift regime where `m ≥ 1` is minimal with `shift m b = a`,
`shift i a ≠ b` for all `i ≥ 1`, and `m < renormIdx a b k`, the pair
`((togetherSubst a b m k).evalSeq (prependWord [0] oneSeq), (togetherSubst a b m k).evalSeq oneSeq)`
belongs to `admissiblePairs`. -/
theorem togetherSubst_mem_admissiblePairs {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs)
    (ha1 : a 1 = 1) (hsh_a : ∀ i ≥ 1, shift i a ≠ b) {m : ℕ} (hm : 1 ≤ m)
    (hshb : shift m b = a) (hmin : ∀ j, 1 ≤ j → j < m → shift j b ≠ a)
    {k : ℕ} (hk : m < renormIdx a b k) :
    ((togetherSubst a b m k).evalSeq (prependWord [0] oneSeq),
      (togetherSubst a b m k).evalSeq oneSeq) ∈ admissiblePairs := by
  obtain ⟨ha0, hb0, ha_mem, _⟩ := mem_admissiblePairs_iff.mp hW
  set nk := renormIdx a b k
  set P := periodicWord (prefixList b m)
  set A := prependWord (prefixList a nk) P
  have hA_eq : (togetherSubst a b m k).evalSeq (prependWord [0] oneSeq) = A := by
    rw [(togetherSubst a b m k).evalSeq_prependWord, BinSubst.evalWord_singleton,
      BinSubst.word_zero, (togetherSubst a b m k).evalSeq_oneSeq,
      togetherSubst_w0 hW ha1 hsh_a hm k, togetherSubst_w1 hW ha1 hsh_a hm k]
  have hB_eq : (togetherSubst a b m k).evalSeq oneSeq = P := by
    rw [(togetherSubst a b m k).evalSeq_oneSeq, togetherSubst_w1 hW ha1 hsh_a hm k]
  rw [hA_eq, hB_eq]
  have hA0 : A 0 = 0 := by
    rw [show A = prependWord (prefixList a nk) P from rfl,
      prependWord_apply_of_lt (by simp; omega), getElem_prefixList]
    exact ha0
  have hP0 : P 0 = 1 := by
    rw [show P = periodicWord (prefixList b m) from rfl,
      periodicWord_apply_of_lt (by simp; omega), getElem_prefixList]
    exact hb0
  have hP_mem : P ∈ holeShift A P := by
    rw [mem_holeShift_iff_le_or_le]
    intro r
    let i := r % m
    have hi_lt : i < m := Nat.mod_lt r (by omega)
    have hsh_P : shift r P = prependWord (prefixList (shift i b) (m - i)) P := by
      have hmul : shift (r / m * m) P = P := by
        simpa [P, length_prefixList b m] using
          shift_mul_length_periodicWord (prefixList b m) (r / m)
      have h1 : shift r P = shift i P := by
        conv_lhs => rw [← Nat.div_add_mod' r m, shift_add, hmul]
      rw [h1]
      conv_lhs => rw [show P = prependWord (prefixList b m) P from
        (prependWord_periodicWord (prefixList b m)).symm]
      rw [shift_prependWord_of_lt (by simpa using hi_lt)]
      congr 1
      have hsplit := prefixList_add b i (m - i)
      rw [Nat.add_sub_of_le hi_lt.le] at hsplit
      simp [hsplit]
    rw [hsh_P]
    rcases eq_or_ne i 0 with hi0 | hi0
    · right
      rw [hi0, shift_zero, Nat.sub_zero, prependWord_periodicWord]
    · rcases fin2_eq_zero_or_one (b i) with hbi0 | hbi1
      · exact .inl (togetherSubst_b_shift_zero hW ha1 hsh_a hm hshb hmin hk (by omega) hi_lt hbi0)
      · exact .inr (togetherSubst_b_shift_one hW hm hshb (by omega) hi_lt hbi1).le
  have hA_mem : A ∈ holeShift A P := by
    rw [mem_holeShift_iff_le_or_le]
    intro i
    rcases lt_or_ge i nk with hi_lt | hi_ge
    · rcases eq_or_ne i 0 with rfl | hi0
      · left; rw [shift_zero]
      · have hsh_A : shift i A = prependWord (prefixList (shift i a) (nk - i)) P := by
          rw [show A = prependWord (prefixList a nk) P from rfl,
            shift_prependWord_of_lt (by simpa using hi_lt)]
          congr 1
          have hsplit := prefixList_add a i (nk - i)
          rw [Nat.add_sub_of_le hi_lt.le] at hsplit
          simp [hsplit]
        rw [hsh_A]
        rcases fin2_eq_zero_or_one (a i) with hai0 | hai1
        · left
          have hsha_le : toLex (shift i a) ≤ toLex a :=
            ((mem_holeShift_iff_of_zero_one ha0 hb0).mp ha_mem).1 i hai0
          by_cases hpre_eq : ∀ s < nk - i, shift i a s = a s
          · have hpref_eq : prefixList (shift i a) (nk - i) = prefixList a (nk - i) :=
              List.ext_getElem (by simp) fun s _ hs2 ↦ by
                rw [getElem_prefixList, getElem_prefixList, hpre_eq s (by simpa using hs2)]
            have ha_nki1 : a (nk - i) = 1 := by
              have hle := Pi.apply_le_of_toLex hsha_le hpre_eq
              rw [shift_apply, Nat.add_sub_of_le hi_lt.le, apply_renormIdx_eq_one hW ha1 hsh_a k]
                at hle
              exact le_antisymm (fin2_le_one _) hle
            rw [hpref_eq]
            exact togetherSubst_ai2 hW ha1 hsh_a hm hshb (by omega) (by omega) ha_nki1
          · push Not at hpre_eq
            classical
            let s₀ := Nat.find hpre_eq
            obtain ⟨hs₀_lt, hs₀_ne⟩ := Nat.find_spec hpre_eq
            have hs₀_pre : ∀ s < s₀, shift i a s = a s := fun s hs ↦ by
              by_contra hne; exact Nat.find_min hpre_eq hs ⟨hs.trans hs₀_lt, hne⟩
            have hs₀_lt_a : shift i a s₀ < a s₀ :=
              lt_of_le_of_ne (Pi.apply_le_of_toLex hsha_le hs₀_pre) hs₀_ne
            refine (toLex_lt_of_prefix_eq (k := s₀) (fun s hs ↦ ?_) ?_).le
            · rw [show A = prependWord (prefixList a nk) P from rfl,
                prependWord_apply_of_lt (by simp; omega),
                prependWord_apply_of_lt (by simp; omega), getElem_prefixList, getElem_prefixList]
              exact hs₀_pre s hs
            · rw [show A = prependWord (prefixList a nk) P from rfl,
                prependWord_apply_of_lt (by simp; omega),
                prependWord_apply_of_lt (by simp; omega), getElem_prefixList, getElem_prefixList]
              exact hs₀_lt_a
        · exact .inr (togetherSubst_ai3 hW ha1 hsh_a hm hshb (by omega) hi_lt hai1)
    · have hsh_A : shift i A = shift (i - nk) P := by
        rw [show A = prependWord (prefixList a nk) P from rfl,
          shift_prependWord_of_le (by simpa using hi_ge), length_prefixList]
      rw [hsh_A]
      exact mem_holeShift_iff_le_or_le.mp hP_mem (i - nk)
  exact mem_admissiblePairs_iff.mpr ⟨hA0, hP0, hA_mem, hP_mem⟩

/-- **Right-extremum dichotomy near $(\mathbf{a}, \mathbf{b})$ in the one-sided shift regime**:
in the one-sided overlapping shift regime (`shift m b = a` with minimal `m ≥ 1`, `shift i a ≠ b`
for all `i ≥ 1`), there exists `K` such that for all `k ≥ K`, `m < renormIdx a b k` and in a
neighborhood of `(a, b)`, every `(a', b')` satisfying `φ'_k(01^∞) ≼ a'` and `b' ≼ φ'_k(1^∞)`
satisfies:
- `φ'_k(01^∞) ≼ leftExt a' b' ≼ a'`, and
- either `b' ≼ rightExt a' b' ≼ prependWord (prefixList b m) (leftExt a' b')`, or
  `prependWord (prefixList b m) (leftExt a' b') ≺ b'` and
  `rightExt a' b' = (togetherSubst a b m k).evalSeq oneSeq`. -/
theorem exists_togetherSubst_rightExt_dichotomy {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs)
    (ha1 : a 1 = 1) (hsh_a : ∀ i ≥ 1, shift i a ≠ b) {m : ℕ} (hm : 1 ≤ m)
    (hshb : shift m b = a) (hmin : ∀ j, 1 ≤ j → j < m → shift j b ≠ a) :
    ∃ K : ℕ, ∀ k ≥ K, m < renormIdx a b k ∧
      ∀ᶠ p : (ℕ → Fin 2) × (ℕ → Fin 2) in 𝓝 (a, b),
        toLex ((togetherSubst a b m k).evalSeq (prependWord [0] oneSeq)) ≤ toLex p.1 →
        toLex p.2 ≤ toLex ((togetherSubst a b m k).evalSeq oneSeq) →
        (toLex ((togetherSubst a b m k).evalSeq (prependWord [0] oneSeq)) ≤
            toLex (leftExt p.1 p.2) ∧
          toLex (leftExt p.1 p.2) ≤ toLex p.1) ∧
        ((toLex p.2 ≤ toLex (rightExt p.1 p.2) ∧
            toLex (rightExt p.1 p.2) ≤
              toLex (prependWord (prefixList b m) (leftExt p.1 p.2))) ∨
          (toLex (prependWord (prefixList b m) (leftExt p.1 p.2)) < toLex p.2 ∧
            rightExt p.1 p.2 = (togetherSubst a b m k).evalSeq oneSeq)) := by
  obtain ⟨ha0, hb0, _, hb_mem⟩ := mem_admissiblePairs_iff.mp hW
  have hstrict_i : ∀ i ∈ Finset.Ico 1 m, b i = 1 →
      toLex b < toLex (prependWord (prefixList (shift i b) (m - i)) a) := by
    intro i hi hbi1
    rw [Finset.mem_Ico] at hi
    have h1 : shift i b = prependWord (prefixList (shift i b) (m - i)) a := by
      conv_lhs => rw [← prependWord_prefixList_shift (shift i b) (m - i)]
      rw [← shift_add, show i + (m - i) = m by omega, hshb]
    rw [← h1]
    have hne_bi : toLex b ≠ toLex (shift i b) := by
      intro heq
      have hbi_eq : b = shift i b := toLex_inj.mp heq
      -- Wait: why is `b ≠ shift i b` for `1 ≤ i < m`?
      -- Look! If `shift i b = b`, then `shift m b = a` implies
      -- `shift (m - i) b = shift (m - i) (shift i b) = shift m b = a`!!
      -- Since `1 ≤ i < m`, `1 ≤ m - i < m`, contradicting minimality of `m` (`hmin (m - i)`)!!
      have hsh_mi : shift (m - i) b = a := by
        calc
          shift (m - i) b = shift (m - i) (shift i b) := by rw [← hbi_eq]
          _ = shift m b := by rw [← shift_add, show i + (m - i) = m by omega]
          _ = a := hshb
      exact hmin (m - i) (by omega) (by omega) hsh_mi
    exact lt_of_le_of_ne (((mem_holeShift_iff_of_zero_one ha0 hb0).mp hb_mem).2 i hbi1) hne_bi
  have hex_N : ∀ i ∈ (Finset.Ico 1 m).filter (fun i ↦ b i = 1),
      ∃ N_i : ℕ, ∀ z b' : ℕ → Fin 2, (∀ t < N_i, z t = a t) → (∀ t < N_i, b' t = b t) →
        toLex b' < toLex (prependWord (prefixList (shift i b) (m - i)) z) := by
    intro i hi
    rw [Finset.mem_filter] at hi
    obtain ⟨d, hd_pre, hd_lt⟩ : ∃ d, (∀ s < d, b s =
        prependWord (prefixList (shift i b) (m - i)) a s) ∧
        b d < prependWord (prefixList (shift i b) (m - i)) a d := hstrict_i i hi.1 hi.2
    refine ⟨d + 1, fun z b' hza hb'b ↦ toLex_lt_of_prefix_eq (k := d) (fun s hs ↦ ?_) ?_⟩
    · rw [hb'b s (by omega), hd_pre s hs]
      rcases lt_or_ge s (m - i) with hs1 | hs1
      · rw [prependWord_apply_of_lt (by simp; omega), prependWord_apply_of_lt (by simp; omega)]
      · rw [prependWord_apply_of_le (by simp; omega), prependWord_apply_of_le (by simp; omega),
          hza _ (by simp; omega)]
    · have heq_d : prependWord (prefixList (shift i b) (m - i)) z d =
          prependWord (prefixList (shift i b) (m - i)) a d := by
        rcases lt_or_ge d (m - i) with hd1 | hd1
        · rw [prependWord_apply_of_lt (by simp; omega), prependWord_apply_of_lt (by simp; omega)]
        · rw [prependWord_apply_of_le (by simp; omega), prependWord_apply_of_le (by simp; omega)]
          exact hza _ (by rw [length_prefixList]; omega)
      rw [hb'b d (by omega), heq_d]
      exact hd_lt
  classical
  choose fN hfN using hex_N
  let S_ones := (Finset.Ico 1 m).filter (fun i ↦ b i = 1)
  let N := max (m + 1) (S_ones.attach.sup fun x ↦ fN x.1 x.2)
  refine ⟨N, fun k hk ↦ ?_⟩
  have hnk_ge : N ≤ renormIdx a b k := by
    have := add_one_le_renormIdx hW ha1 hsh_a k; omega
  have hmk : m < renormIdx a b k := by omega
  refine ⟨hmk, ?_⟩
  set φ := togetherSubst a b m k
  set A₀ := φ.evalSeq (prependWord [0] oneSeq)
  set P := φ.evalSeq oneSeq
  have hP_eq : P = periodicWord (prefixList b m) := by
    rw [show P = φ.evalSeq oneSeq from rfl, φ.evalSeq_oneSeq, togetherSubst_w1 hW ha1 hsh_a hm k]
  have hA₀_eq :
      A₀ = prependWord (prefixList a (renormIdx a b k)) (periodicWord (prefixList b m)) := by
    rw [show A₀ = φ.evalSeq (prependWord [0] oneSeq) from rfl, φ.evalSeq_prependWord,
      BinSubst.evalWord_singleton, BinSubst.word_zero, φ.evalSeq_oneSeq,
      togetherSubst_w0 hW ha1 hsh_a hm k, togetherSubst_w1 hW ha1 hsh_a hm k]
  have hW_k : (A₀, P) ∈ admissiblePairs :=
    togetherSubst_mem_admissiblePairs hW ha1 hsh_a hm hshb hmin hmk
  obtain ⟨_, _, hA₀_mem, hP_mem⟩ := mem_admissiblePairs_iff.mp hW_k
  have hUa : ∀ᶠ p : (ℕ → Fin 2) × (ℕ → Fin 2) in 𝓝 (a, b),
      p.1 ∈ wordCylinder (prefixList a N) :=
    ((isOpen_wordCylinder (prefixList a N)).preimage continuous_fst).mem_nhds
      (mem_wordCylinder_iff.mpr fun t ht ↦ (getElem_prefixList a N t ht).symm)
  have hUb : ∀ᶠ p : (ℕ → Fin 2) × (ℕ → Fin 2) in 𝓝 (a, b),
      p.2 ∈ wordCylinder (prefixList b N) :=
    ((isOpen_wordCylinder (prefixList b N)).preimage continuous_snd).mem_nhds
      (mem_wordCylinder_iff.mpr fun t ht ↦ (getElem_prefixList b N t ht).symm)
  filter_upwards [hUa, hUb] with p hpa hpb hA₀_le_p1 hp2_le_P
  have hp1_pre : ∀ t < N, p.1 t = a t := fun t ht ↦
    (mem_wordCylinder_iff.mp hpa t (by simpa using ht)).trans (getElem_prefixList a N t _)
  have hp2_pre : ∀ t < N, p.2 t = b t := fun t ht ↦
    (mem_wordCylinder_iff.mp hpb t (by simpa using ht)).trans (getElem_prefixList b N t _)
  have hsub_shift : holeShift A₀ P ⊆ holeShift p.1 p.2 := holeShift_mono hA₀_le_p1 hp2_le_P
  have hA₀_le_l : toLex A₀ ≤ toLex (leftExt p.1 p.2) :=
    le_toLex_leftExt (hsub_shift hA₀_mem) hA₀_le_p1
  have hl_le_p1 : toLex (leftExt p.1 p.2) ≤ toLex p.1 := toLex_leftExt_le p.1 p.2
  have hp2_le_r : toLex p.2 ≤ toLex (rightExt p.1 p.2) := toLex_le_rightExt p.1 p.2
  have hr_le_P : toLex (rightExt p.1 p.2) ≤ toLex P :=
    toLex_rightExt_le (hsub_shift hP_mem) hp2_le_P
  refine ⟨⟨hA₀_le_l, hl_le_p1⟩, ?_⟩
  set L := leftExt p.1 p.2
  have hL_pre : ∀ t < N, L t = a t := fun t ht ↦ by
    have h1 := prefix_eq_of_toLex_le_of_prefix_eq (n := N) hA₀_le_l hl_le_p1 fun s hs ↦ by
      rw [hA₀_eq, prependWord_apply_of_lt (by simp; omega), getElem_prefixList, hp1_pre s hs]
    exact (h1 t ht).trans
      (by rw [hA₀_eq, prependWord_apply_of_lt (by simp; omega), getElem_prefixList])
  have hL_le_P : toLex L ≤ toLex P := by
    have hL0 : L 0 = 0 := (hL_pre 0 (by omega)).trans ha0
    have hP0 : P 0 = 1 := (mem_admissiblePairs_iff.mp hW_k).2.1
    exact (toLex_lt_of_zero_one hL0 hP0).le
  have hmid_outside : ∀ i, 1 ≤ i → i < m →
      toLex (prependWord (prefixList (shift i b) (m - i)) L) ≤ toLex p.1 ∨
        toLex p.2 ≤ toLex (prependWord (prefixList (shift i b) (m - i)) L) := by
    intro i hi1 hi_lt
    rcases fin2_eq_zero_or_one (b i) with hbi0 | hbi1
    · left
      have h1 : toLex (prependWord (prefixList (shift i b) (m - i)) L) ≤
          toLex (prependWord (prefixList (shift i b) (m - i)) P) :=
        (toLex_prependWord_le_iff _).mpr hL_le_P
      have h2 : toLex (prependWord (prefixList (shift i b) (m - i)) P) ≤ toLex A₀ := by
        rw [hP_eq, hA₀_eq]
        exact togetherSubst_b_shift_zero hW ha1 hsh_a hm hshb hmin hmk hi1 hi_lt hbi0
      exact (h1.trans h2).trans hA₀_le_p1
    · right
      have hmem_S : i ∈ S_ones :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hi1, hi_lt⟩, hbi1⟩
      have hfN_le : fN i hmem_S ≤ N :=
        (Finset.le_sup (f := fun x : {x // x ∈ S_ones} ↦ fN x.1 x.2)
          (Finset.mem_attach S_ones ⟨i, hmem_S⟩)).trans (le_max_right _ _)
      exact (hfN i hmem_S L p.2 (fun t ht ↦ hL_pre t (ht.trans_le hfN_le))
        (fun t ht ↦ hp2_pre t (ht.trans_le hfN_le))).le
  rcases le_or_gt (toLex p.2) (toLex (prependWord (prefixList b m) L)) with hle_cand | hgt_cand
  · left
    refine ⟨hp2_le_r, toLex_rightExt_le ?_ hle_cand⟩
    rw [mem_holeShift_iff_le_or_le]
    intro r
    rcases lt_or_ge r m with hr_lt | hr_ge
    · rcases eq_or_ne r 0 with rfl | hr0
      · rw [shift_zero]; exact .inr hle_cand
      · have hsh : shift r (prependWord (prefixList b m) L) =
            prependWord (prefixList (shift r b) (m - r)) L := by
          rw [shift_prependWord_of_lt (by simpa using hr_lt)]
          congr 1
          have hsplit := prefixList_add b r (m - r)
          rw [Nat.add_sub_of_le hr_lt.le] at hsplit
          simp [hsplit]
        rw [hsh]
        exact hmid_outside r (by omega) hr_lt
    · have hsh : shift r (prependWord (prefixList b m) L) = shift (r - m) L := by
        rw [shift_prependWord_of_le (by simpa using hr_ge), length_prefixList]
      rw [hsh]
      simpa only [shift_zero] using mem_holeShift_iff_le_or_le.mp
        (mapsTo_shift_holeShift p.1 p.2 (r - m) (leftExt_mem_holeShift p.1 p.2)) 0
  · right
    refine ⟨hgt_cand, ?_⟩
    rcases eq_or_lt_of_le hp2_le_P with hp2_eq_P | hp2_lt_P
    · exact toLex_inj.mp (le_antisymm hr_le_P (hp2_eq_P ▸ hp2_le_r))
    · have hm_lt_N : m < N := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_left _ _)
      have hpref_p2 : prefixList p.2 m = prefixList b m :=
        List.ext_getElem (by simp) fun s _ hs2 ↦ by
          have hs_lt_m : s < m := by simpa using hs2
          rw [getElem_prefixList, getElem_prefixList, hp2_pre s (hs_lt_m.trans hm_lt_N)]
      have hL_lt_sh : toLex L < toLex (shift m p.2) := by
        conv_rhs at hgt_cand => rw [← prependWord_prefixList_shift p.2 m, hpref_p2]
        exact (toLex_prependWord_lt_iff _).mp hgt_cand
      have hsh_lt_p2 : toLex (shift m p.2) < toLex p.2 := by
        by_contra hp2_not_gt
        have hp2_le_sh : toLex p.2 ≤ toLex (shift m p.2) := le_of_not_gt hp2_not_gt
        have hne : prefixList p.2 m ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
        have hper_le : toLex (periodicWord (prefixList p.2 m)) ≤ toLex p.2 := by
          rw [toLex_periodicWord_le_iff hne]
          conv_rhs => rw [← prependWord_prefixList_shift p.2 m]
          exact (toLex_prependWord_le_iff _).mpr hp2_le_sh
        rw [hpref_p2, ← hP_eq] at hper_le
        exact hp2_lt_P.not_ge hper_le
      have heq1 : holeShift p.1 p.2 = holeShift L p.2 := by
        refine Subset.antisymm (fun x hx ↦ ?_) (holeShift_mono hl_le_p1 le_rfl)
        rw [mem_holeShift_iff_le_or_le]
        intro n
        rcases mem_holeShift_iff_le_or_le.mp hx n with hle | hge
        · exact .inl (le_toLex_leftExt (mapsTo_shift_holeShift _ _ n hx) hle)
        · exact .inr hge
      have heq2 : holeShift L p.2 = holeShift L P := by
        rw [holeShift_eq_periodicWord_right hm hL_lt_sh hsh_lt_p2, hpref_p2, hP_eq]
      have hP_in_p : P ∈ holeShift p.1 p.2 := hsub_shift hP_mem
      exact toLex_inj.mp (le_antisymm (toLex_rightExt_le hP_in_p hp2_le_P) (by
        have hr_in_LP : rightExt p.1 p.2 ∈ holeShift L P :=
          heq2 ▸ heq1 ▸ rightExt_mem_holeShift p.1 p.2
        have hP0 : P 0 = 1 := (mem_admissiblePairs_iff.mp hW_k).2.1
        have hL0 : L 0 = 0 := (hL_pre 0 (by omega)).trans ha0
        have hr0 : rightExt p.1 p.2 0 = 1 :=
          rightExt_zero_of_one ((hp2_pre 0 (by omega)).trans hb0)
        simpa using ((mem_holeShift_iff_of_zero_one hL0 hP0).mp hr_in_LP).2 0 hr0))

/-! ### 3. Overlapping renormalization dichotomy -/

/-- **Overlapping symbolic renormalization dichotomy**:
for any `(a, b) ∈ admissiblePairs` such that `shift m a = b` for some `m ≥ 1` or `shift m b = a`
for some `m ≥ 1`, at least one of the following holds:
1. $a_1 = 0$ (degenerate left endpoint);
2. $b_1 = 1$ (degenerate right endpoint);
3. there exists a binary order-preserving substitution $\varphi$ with
   $\mathbf{a} = \varphi((01)^\infty)$, $\mathbf{b} = \varphi((10)^\infty)$,
   $\mathbf{a} \prec \varphi(0110^\infty)$, and $\varphi(1001^\infty) \prec \mathbf{b}$;
4. $\mathbf{b}$ has a minimal positive shift $m \ge 1$ with `shift m b = a`, no positive shift of
   $\mathbf{a}$ equals $\mathbf{b}$, $a_1 = 1$, and `exists_togetherSubst_rightExt_dichotomy`
   applies to `(a, b, m)`;
5. symmetrically, `flipSeq a` has a minimal positive shift $m \ge 1$ with
   `shift m (flipSeq a) = flipSeq b`, no positive shift of `flipSeq b` equals `flipSeq a`,
   `(flipSeq b) 1 = 1`, and `exists_togetherSubst_rightExt_dichotomy` applies to
   `(flipSeq b, flipSeq a, m)`. -/
theorem together_renorm_dichotomy {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs)
    (hover : (∃ m ≥ 1, shift m a = b) ∨ (∃ m ≥ 1, shift m b = a)) :
    a 1 = 0 ∨ b 1 = 1 ∨
      (∃ φ : BinSubst, a = φ.evalSeq (periodicWord [0, 1]) ∧
        b = φ.evalSeq (periodicWord [1, 0]) ∧
        toLex a < toLex (φ.evalSeq (prependWord [0, 1, 1] zeroSeq)) ∧
        toLex (φ.evalSeq (prependWord [1, 0, 0] oneSeq)) < toLex b) ∨
      (a 1 = 1 ∧ (∀ i ≥ 1, shift i a ≠ b) ∧ ∃ m ≥ 1, shift m b = a ∧
        (∀ j, 1 ≤ j → j < m → shift j b ≠ a)) ∨
      (flipSeq b 1 = 1 ∧ (∀ i ≥ 1, shift i (flipSeq b) ≠ flipSeq a) ∧
        ∃ m ≥ 1, shift m (flipSeq a) = flipSeq b ∧
          (∀ j, 1 ≤ j → j < m → shift j (flipSeq a) ≠ flipSeq b)) := by
  rcases fin2_eq_zero_or_one (a 1) with ha1 | ha1
  · exact .inl ha1
  · rcases fin2_eq_zero_or_one (b 1) with hb1 | hb1
    · right; right
      obtain ⟨ha0, hb0, _, _⟩ := mem_admissiblePairs_iff.mp hW
      by_cases hex_a : ∃ i ≥ 1, shift i a = b
      · by_cases hex_b : ∃ m ≥ 1, shift m b = a
        · rcases hex_a with ⟨i, hi, hsha⟩
          rcases hex_b with ⟨m, hm, hshb⟩
          exact .inl (exists_binSubst_of_mutual_shift ha0 hb0 hi hm hsha hshb)
        · right; right
          push Not at hex_b
          classical
          let m := Nat.find hex_a
          obtain ⟨hm1, hshm⟩ := Nat.find_spec hex_a
          refine ⟨by simp [hb1], fun i hi h ↦ hex_b i hi (flipSeq_injective (by simpa using h)),
            m, hm1, by rw [shift_flipSeq, hshm], fun j hj1 hj_lt h ↦ ?_⟩
          exact Nat.find_min hex_a hj_lt ⟨hj1, flipSeq_injective (by simpa using h)⟩
      · push Not at hex_a
        have hex_b : ∃ m ≥ 1, shift m b = a := hover.resolve_left (by push Not; exact hex_a)
        right; left
        classical
        let m := Nat.find hex_b
        obtain ⟨hm1, hshm⟩ := Nat.find_spec hex_b
        exact ⟨ha1, hex_a, m, hm1, hshm, fun j hj1 hj_lt h ↦ Nat.find_min hex_b hj_lt ⟨hj1, h⟩⟩
    · exact .inr (.inl hb1)

end Papers.arxiv_2509_04227
