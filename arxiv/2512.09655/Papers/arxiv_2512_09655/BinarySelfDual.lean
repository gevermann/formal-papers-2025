module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuvi Etzion, "Binary and Non-Binary
   Self-Dual Sequences and Maximum Period Single-Track Gray Codes", arXiv:2512.09655 (v3),
   https://arxiv.org/abs/2512.09655. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09655.Preliminaries

/-!
# Binary Self-Dual Sequences: Block Difference $\mathbf{\Delta}_m$, Recurrence, and Enumeration

This module formalizes Section III (and the Section II prime-times-power-of-two enumeration
corollaries) of Tuvi Etzion, *"Binary and Non-Binary Self-Dual Sequences and Maximum Period
Single-Track Gray Codes"* (`arXiv:2512.09655v3`, `ISIT_SD_Arxiv.tex`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_09655.blockDelta`, `Papers.arxiv_2512_09655.getBlock`,
  `Papers.arxiv_2512_09655.blockSum`, `Papers.arxiv_2512_09655.invBlockDeltaZero`,
  `Papers.arxiv_2512_09655.invBlockDeltaNonzero`: the block difference operator
  $\mathbf{\Delta}_m S = S + \mathbf{E}^m S$ and its zero-sum and nonzero-sum preimage operators.
- `Papers.arxiv_2512_09655.invBlockDeltaCcr`, `Papers.arxiv_2512_09655.ccrBlockDelta`,
  `Papers.arxiv_2512_09655.invBlockDeltaCcr_eq_invBlockDeltaNonzero`,
  `Papers.arxiv_2512_09655.invBlockDeltaCcrEquiv`,
  `Papers.arxiv_2512_09655.necklaceCcrBlockDelta`,
  `Papers.arxiv_2512_09655.necklaceCcrBlockDelta_surjective`: the
  $\mathrm{CCR}_n \leftrightarrow \mathrm{CCR}_{2n}$ recursive generation theorem on words and
  cyclic sequences via $\mathbf{\Delta}_n^{-1} [X, \bar{X}] = [Y, X + Y, \bar{Y}, X + \bar{Y}]$.
- `Papers.arxiv_2512_09655.binarySdsCount_pow_two_succ`,
  `Papers.arxiv_2512_09655.binarySdsCount_pow_two_mul_odd_prime_mul_eq`,
  `Papers.arxiv_2512_09655.periodPowTwoLiftSdsCount`,
  `Papers.arxiv_2512_09655.fullPeriodLiftSdsCount`,
  `Papers.arxiv_2512_09655.periodPowTwoLiftSdsCount_eq_nat`,
  `Papers.arxiv_2512_09655.fullPeriodLiftSdsCount_eq_nat`,
  `Papers.arxiv_2512_09655.card_seeds_invBlockDeltaCcr_eq_odd_prime`,
  `Papers.arxiv_2512_09655.example1_p3_explicit_lifts`: enumeration of primitive binary self-dual
  sequences of periods $2^{i+1}$ and $2^{i+1} p$, lift-period counts, $p$-fold seed multiplicity,
  and explicit $p = 3$ lifts.

## Source correspondence

- Section III of `ISIT_SD_Arxiv.tex` ($\mathbf{\Delta}_m$ and $\mathbf{\Delta}_m^{-1}$):
  `blockDelta`, `getBlock_blockDelta`, `blockSum`, `blockSum_of_isCcrWord`, `invBlockDeltaZero`,
  `blockDelta_invBlockDeltaZero`, `invBlockDeltaZero_blockDelta`, `invBlockDeltaNonzero`,
  `getBlock_blockDelta_invBlockDeltaNonzero`, `invBlockDeltaCcr_eq_invBlockDeltaNonzero`.
- Theorem 5 (Section III of `ISIT_SD_Arxiv.tex`, recursive generation of $\mathrm{CCR}_{2n}$ from
  $\mathrm{CCR}_n$): `invBlockDeltaCcr`, `ccrBlockDelta`, `invBlockDeltaCcrEquiv`,
  `isCcrWord_double_iff_exists_invBlockDeltaCcr`,
  `isCcrWord_pow_two_succ_mul_iff_exists_invBlockDeltaCcr`, `ccrBlockDelta_shiftE`,
  `necklaceCcrBlockDelta`, `necklaceCcrBlockDelta_surjective`,
  `exists_invBlockDeltaCcr_of_ccrSequence`.
- Example 1 (Section III of `ISIT_SD_Arxiv.tex`, $p = 3$): `ccrSeqCount_three`,
  `binarySdsCount_two`, `binarySdsCount_six`, `ccrSeqCount_six`, `binarySdsCount_four`,
  `binarySdsCount_twelve`, `ccrSeqCount_twelve`, `binarySdsCount_eight`,
  `binarySdsCount_twentyFour`, `example1_p3_explicit_lifts`.
- Theorem 6 (Section III of `ISIT_SD_Arxiv.tex`, $n = 2^i p$ enumeration) and Section II/III lift
  enumeration: `binarySdsCount_pow_two_succ`,
  `binarySdsCount_pow_two_mul_odd_prime_eq_nat`, `binarySdsCount_pow_two_mul_odd_prime_eq_rat`,
  `binarySdsCount_four_mul_odd_prime`, `binarySdsCount_eight_mul_odd_prime`,
  `binarySdsCount_sixteen_mul_odd_prime`, `periodPowTwoLiftSdsCount`, `fullPeriodLiftSdsCount`,
  `periodPowTwoLiftSdsCount_mul_eq`, `periodPowTwoLiftSdsCount_eq_nat`,
  `fullPeriodLiftSdsCount_mul_eq`, `fullPeriodLiftSdsCount_eq_nat`,
  `periodPowTwoLiftSdsCount_add_fullPeriodLiftSdsCount`, `periodPowTwoLiftSdsCount_one_three`,
  `card_seeds_invBlockDeltaCcr_eq_odd_prime`.
-/

@[expose] public section

namespace Papers.arxiv_2512_09655

open Finset

/-! ### 1. Block difference operator $\mathbf{\Delta}_m$ and inverse $\mathbf{\Delta}_m^{-1}$ -/

section BlockDelta

/-- The length-`m` block difference operator $\mathbf{\Delta}_m S = S + \mathbf{E}^m S$ on binary
sequences `s : Fin k → ZMod 2`. -/
def blockDelta (m : ℕ) {k : ℕ} (s : Fin k → ZMod 2) : Fin k → ZMod 2 :=
  s + (shiftE^[m]) s

/-- Defining equation for `blockDelta`. -/
theorem blockDelta_def (m : ℕ) {k : ℕ} (s : Fin k → ZMod 2) :
    blockDelta m s = s + (shiftE^[m]) s :=
  rfl

/-- Coordinate evaluation of `blockDelta`. -/
@[simp, grind =]
theorem blockDelta_apply (m : ℕ) {k : ℕ} (s : Fin k → ZMod 2) (i : Fin k) :
    blockDelta m s i = s i + (shiftE^[m]) s i :=
  rfl

/-- When $m = 2^n$, the block difference operator $\mathbf{\Delta}_{2^n}$ coincides with the
iterated cyclic difference operator $\mathbf{D}^{2^n} = (\mathbf{E} + \mathbf{1})^{2^n}$. -/
theorem blockDelta_pow_two_eq_diffD_iterate (n : ℕ) {k : ℕ} (s : Fin k → ZMod 2) :
    blockDelta (2 ^ n) s = (diffD^[2 ^ n]) s := by
  rw [blockDelta_def, diffD_iterate_pow_two, add_comm]

/-- `blockDelta m` is additive. -/
theorem blockDelta_add (m : ℕ) {k : ℕ} (s t : Fin k → ZMod 2) :
    blockDelta m (s + t) = blockDelta m s + blockDelta m t := by
  ext i
  simp only [blockDelta_apply, Pi.add_apply, shiftE_iterate_add]
  abel

/-- `blockDelta m` maps `0` to `0`. -/
@[simp]
theorem blockDelta_zero (m : ℕ) {k : ℕ} : blockDelta m (0 : Fin k → ZMod 2) = 0 := by
  ext i
  simp [blockDelta_apply, shiftE_iterate_apply]

/-- `blockDelta m` vanishes on constant words. -/
@[simp]
theorem blockDelta_constWord (m k : ℕ) (c : ZMod 2) :
    blockDelta m (constWord k c) = 0 := by
  rw [blockDelta_def, shiftE_iterate_constWord, pi_zmod_two_add_self]

/-- `blockDelta m` is invariant under bitwise complement `wordCompl`. -/
@[simp]
theorem blockDelta_wordCompl (m : ℕ) {k : ℕ} (s : Fin k → ZMod 2) :
    blockDelta m (wordCompl s) = blockDelta m s := by
  rw [wordCompl_def, blockDelta_add, blockDelta_constWord, add_zero]

/-- `blockDelta m` commutes with `shiftE`. -/
theorem blockDelta_shiftE (m : ℕ) {k : ℕ} (s : Fin k → ZMod 2) :
    blockDelta m (shiftE s) = shiftE (blockDelta m s) := by
  rw [blockDelta_def, blockDelta_def, shiftE_iterate_shiftE]
  rfl

/-- `blockDelta m` commutes with `shiftE^[r]`. -/
theorem blockDelta_shiftE_iterate (m r : ℕ) {k : ℕ} (s : Fin k → ZMod 2) :
    blockDelta m ((shiftE^[r]) s) = (shiftE^[r]) (blockDelta m s) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', blockDelta_shiftE, ih, Function.iterate_succ_apply']

/-- Action of `blockDelta m` on a four-block concatenation `fourBlockWord w₀ w₁ w₂ w₃`:
$\mathbf{\Delta}_m [w_0, w_1, w_2, w_3] = [w_0 + w_1, w_1 + w_2, w_2 + w_3, w_3 + w_0]$. -/
theorem blockDelta_fourBlockWord {m : ℕ} (w₀ w₁ w₂ w₃ : Fin m → ZMod 2) :
    blockDelta m (fourBlockWord w₀ w₁ w₂ w₃) =
      fourBlockWord (w₀ + w₁) (w₁ + w₂) (w₂ + w₃) (w₃ + w₀) := by
  rw [blockDelta_def, shiftE_iterate_fourBlockWord, fourBlockWord_add]

/-- Extract the `j`-th block of length `m` from a word `s : Fin (r * m) → α` of length `r * m`. -/
def getBlock {α : Type*} {r m : ℕ} (s : Fin (r * m) → α) (j : Fin r) : Fin m → α :=
  fun u ↦ s ⟨j.1 * m + u.1, by nlinarith [j.2, u.2]⟩

/-- Defining equation for `getBlock`. -/
theorem getBlock_def {α : Type*} {r m : ℕ} (s : Fin (r * m) → α) (j : Fin r) :
    getBlock s j = fun u ↦ s ⟨j.1 * m + u.1, by nlinarith [j.2, u.2]⟩ := rfl

/-- Coordinate evaluation of `getBlock`. -/
@[simp, grind =]
theorem getBlock_apply {α : Type*} {r m : ℕ} (s : Fin (r * m) → α) (j : Fin r) (u : Fin m) :
    getBlock s j u = s ⟨j.1 * m + u.1, by nlinarith [j.2, u.2]⟩ := rfl

/-- Assemble `r` blocks `B : Fin r → Fin m → α` of length `m` into a word of length `r * m`. -/
def assembleBlocks {α : Type*} {r m : ℕ} (B : Fin r → Fin m → α) : Fin (r * m) → α :=
  fun i ↦ B ⟨i.1 / m, Nat.div_lt_of_lt_mul (by linarith [i.2])⟩
    ⟨i.1 % m, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 ↦ by have hi := i.2; simp [h0] at hi)⟩

/-- Extracting the `j`-th block of `assembleBlocks B` returns `B j`. -/
@[simp]
theorem getBlock_assembleBlocks {α : Type*} {r m : ℕ} (B : Fin r → Fin m → α) (j : Fin r) :
    getBlock (assembleBlocks B) j = B j := by
  ext u
  have hm : 0 < m := by have := u.2; omega
  dsimp only [getBlock, assembleBlocks]
  have hdiv : (⟨(j.1 * m + u.1) / m,
      Nat.div_lt_of_lt_mul (by nlinarith [j.2, u.2])⟩ : Fin r) = j :=
    Fin.ext (by dsimp; rw [mul_comm, Nat.mul_add_div hm, (Nat.div_eq_zero_iff).mpr (Or.inr u.2),
      add_zero])
  have hmod : (⟨(j.1 * m + u.1) % m, Nat.mod_lt _ hm⟩ : Fin m) = u :=
    Fin.ext (by dsimp; rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt u.2])
  rw [hdiv, hmod]

/-- Two words of length `r * m` are equal if and only if all of their length-`m` blocks agree. -/
theorem ext_getBlock {α : Type*} {r m : ℕ} {s t : Fin (r * m) → α}
    (h : ∀ j : Fin r, getBlock s j = getBlock t j) : s = t := by
  ext i
  have hm : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by have hi := i.2; simp [h0] at hi
  let j : Fin r := ⟨i.1 / m, Nat.div_lt_of_lt_mul (by linarith [i.2])⟩
  let u : Fin m := ⟨i.1 % m, Nat.mod_lt _ hm⟩
  have hidx : (⟨j.1 * m + u.1, by nlinarith [j.2, u.2]⟩ : Fin (r * m)) = i :=
    Fin.ext (Nat.div_add_mod' i.1 m)
  simpa only [getBlock_apply, hidx] using congrFun (h j) u

/-- Reassembling the blocks of `s` recovers `s`. -/
@[simp]
theorem assembleBlocks_getBlock {α : Type*} {r m : ℕ} (s : Fin (r * m) → α) :
    assembleBlocks (getBlock s) = s := ext_getBlock (getBlock_assembleBlocks (getBlock s))

/-- `getBlock` is additive. -/
theorem getBlock_add {R : Type*} [Add R] {r m : ℕ} (s t : Fin (r * m) → R) (j : Fin r) :
    getBlock (s + t) j = getBlock s j + getBlock t j := rfl

/-- Shifting a length-`r * m` word by `m` steps cyclically shifts its length-`m` blocks by
`TauCeti.cyclicShiftPerm r`. -/
theorem getBlock_shiftE_iterate_self {α : Type*} {r m : ℕ} (s : Fin (r * m) → α) (j : Fin r) :
    getBlock ((shiftE^[m]) s) j = getBlock s (TauCeti.cyclicShiftPerm r j) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · ext u; exact Fin.elim0 u
  · have hr : 0 < r := by have := j.2; omega
    have : NeZero r := ⟨hr.ne'⟩
    have : NeZero (r * m) := ⟨(Nat.mul_pos hr hm).ne'⟩
    ext u
    rw [getBlock_apply, getBlock_apply, shiftE_iterate_apply_val]
    congr 1; ext; dsimp
    rw [TauCeti.cyclicShiftPerm_apply_val]
    by_cases hj1 : j.1 + 1 < r
    · rw [Nat.mod_eq_of_lt hj1, Nat.mod_eq_of_lt (by nlinarith [u.2])]; ring
    · have hjeq : j.1 + 1 = r := by omega
      rw [hjeq, Nat.mod_self, zero_mul, zero_add,
        show j.1 * m + u.1 + m = u.1 + r * m by nlinarith, Nat.add_mod_right,
        Nat.mod_eq_of_lt (lt_of_lt_of_le u.2 (Nat.le_mul_of_pos_left m hr))]

/-- Block formula for $\mathbf{\Delta}_m$: on $S = [X_1, X_2, \ldots, X_r]$, the $j$-th block of
$\mathbf{\Delta}_m S$ is $X_j + X_{(j+1) \bmod r}$, i.e.,
$\mathbf{\Delta}_m [X_1, \ldots, X_r] = [X_1 + X_2, X_2 + X_3, \ldots, X_r + X_1]$. -/
theorem getBlock_blockDelta {r m : ℕ} (s : Fin (r * m) → ZMod 2) (j : Fin r) :
    getBlock (blockDelta m s) j =
      getBlock s j + getBlock s (TauCeti.cyclicShiftPerm r j) := by
  rw [blockDelta_def, getBlock_add, getBlock_shiftE_iterate_self]

/-- The sum $\sum_{i=1}^r X_i$ of all `r` length-`m` blocks of `s : Fin (r * m) → ZMod 2`. -/
def blockSum {r m : ℕ} (s : Fin (r * m) → ZMod 2) : Fin m → ZMod 2 :=
  ∑ j : Fin r, getBlock s j

/-- Defining equation for `blockSum`. -/
theorem blockSum_def {r m : ℕ} (s : Fin (r * m) → ZMod 2) :
    blockSum s = ∑ j : Fin r, getBlock s j :=
  rfl

/-- For every word `s : Fin (r * m) → ZMod 2`, the block sum of `blockDelta m s` vanishes. -/
@[simp]
theorem blockSum_blockDelta {r m : ℕ} (s : Fin (r * m) → ZMod 2) :
    blockSum (blockDelta m s) = 0 := by
  simp only [blockSum_def, getBlock_blockDelta, Finset.sum_add_distrib]
  have hperm :
      (∑ x : Fin r, getBlock s (TauCeti.cyclicShiftPerm r x)) =
        ∑ x : Fin r, getBlock s x :=
    Equiv.sum_comp (TauCeti.cyclicShiftPerm r) (getBlock s)
  rw [hperm, pi_zmod_two_add_self]

/-- The zero-sum block difference inverse operator $\mathbf{\Delta}_m^{-1}$ with seed block
`y : Fin m → ZMod 2`, sending $S = [X_1, \ldots, X_r]$ to
$[Y, Y + X_1, Y + X_1 + X_2, \ldots, Y + \sum_{i=1}^{r-1} X_i]$. -/
def invBlockDeltaZero {r m : ℕ} (y : Fin m → ZMod 2) (s : Fin (r * m) → ZMod 2) :
    Fin (r * m) → ZMod 2 :=
  assembleBlocks fun j : Fin r ↦ y + ∑ i ∈ Finset.univ.filter (· < j), getBlock s i

/-- The `j`-th block of `invBlockDeltaZero y s` is $Y + \sum_{i < j} X_i$. -/
@[simp]
theorem getBlock_invBlockDeltaZero {r m : ℕ} (y : Fin m → ZMod 2)
    (s : Fin (r * m) → ZMod 2) (j : Fin r) :
    getBlock (invBlockDeltaZero y s) j =
      y + ∑ i ∈ Finset.univ.filter (· < j), getBlock s i :=
  getBlock_assembleBlocks _ j

private lemma filter_lt_zero_fin {r : ℕ} (hr : 0 < r) :
    Finset.univ.filter (fun i : Fin r ↦ i < ⟨0, hr⟩) = ∅ := by
  ext i
  simp [Fin.lt_def]

private lemma filter_lt_succ_fin {r : ℕ} (j : Fin r) (hj : j.1 + 1 < r) :
    Finset.univ.filter (fun i : Fin r ↦ i < ⟨j.1 + 1, hj⟩) =
      insert j (Finset.univ.filter (· < j)) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
    Fin.ext_iff]
  omega

private lemma sum_univ_eq_add_sum_filter_lt_last_fin {β : Type*} [AddCommMonoid β] {r : ℕ}
    (f : Fin r → β) (j : Fin r) (hj : j.1 + 1 = r) :
    (∑ i : Fin r, f i) = f j + ∑ i ∈ Finset.univ.filter (· < j), f i := by
  have hnot_mem : j ∉ Finset.univ.filter (· < j) := by simp
  have huniv : (Finset.univ : Finset (Fin r)) = insert j (Finset.univ.filter (· < j)) := by
    ext ⟨i_val, hi⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
      Fin.lt_def, Fin.ext_iff]
    omega
  conv_lhs => rw [huniv, Finset.sum_insert hnot_mem]

private lemma pi_zmod_two_add_cancel_left {ι : Type*} (a b : ι → ZMod 2) :
    a + (a + b) = b := by
  rw [← add_assoc, pi_zmod_two_add_self, zero_add]

private lemma pi_zmod_two_add_cancel_right {ι : Type*} (a b : ι → ZMod 2) :
    a + (b + a) = b := by
  rw [add_comm b a, pi_zmod_two_add_cancel_left]

private lemma pi_zmod_two_add_add_add_cancel {ι : Type*} (y a b : ι → ZMod 2) :
    (y + a) + (y + b) = a + b := by
  calc
    (y + a) + (y + b) = y + (y + (a + b)) := by abel
    _ = a + b := pi_zmod_two_add_cancel_left y (a + b)

/-- Right-inverse property of $\mathbf{\Delta}_m^{-1}$ on zero-sum block sequences: when
`blockSum s = 0`, $\mathbf{\Delta}_m (\mathbf{\Delta}_m^{-1} S) = S$ for any seed block `y`. -/
theorem blockDelta_invBlockDeltaZero {r m : ℕ} (y : Fin m → ZMod 2)
    {s : Fin (r * m) → ZMod 2} (hsum : blockSum s = 0) :
    blockDelta m (invBlockDeltaZero y s) = s := by
  apply ext_getBlock; intro j
  have hr : 0 < r := by have := j.2; omega
  have : NeZero r := ⟨hr.ne'⟩
  rw [getBlock_blockDelta, getBlock_invBlockDeltaZero, getBlock_invBlockDeltaZero,
    pi_zmod_two_add_add_add_cancel]
  by_cases hj1 : j.1 + 1 < r
  · have hshift : TauCeti.cyclicShiftPerm r j = ⟨j.1 + 1, hj1⟩ :=
      Fin.ext (by rw [TauCeti.cyclicShiftPerm_apply_val, Nat.mod_eq_of_lt hj1])
    rw [hshift, filter_lt_succ_fin j hj1, Finset.sum_insert (by simp), pi_zmod_two_add_cancel_right]
  · have hjeq : j.1 + 1 = r := by omega
    have hshift : TauCeti.cyclicShiftPerm r j = ⟨0, hr⟩ :=
      Fin.ext (by rw [TauCeti.cyclicShiftPerm_apply_val, hjeq, Nat.mod_self])
    rw [hshift, filter_lt_zero_fin hr, Finset.sum_empty, add_zero]
    have huniv : getBlock s j + ∑ i ∈ Finset.univ.filter (· < j), getBlock s i = 0 := by
      rw [← sum_univ_eq_add_sum_filter_lt_last_fin (getBlock s) j hjeq, ← blockSum_def, hsum]
    rw [← pi_zmod_two_add_cancel_left (getBlock s j)
      (∑ i ∈ Finset.univ.filter (· < j), getBlock s i), huniv, add_zero]

/-- Left-inverse property of $\mathbf{\Delta}_m^{-1}$: choosing seed block $Y = X_1$
(`getBlock s ⟨0, hr⟩`), $\mathbf{\Delta}_m^{-1} (\mathbf{\Delta}_m S) = S$. -/
theorem invBlockDeltaZero_blockDelta {r m : ℕ} (hr : 0 < r) (s : Fin (r * m) → ZMod 2) :
    invBlockDeltaZero (getBlock s ⟨0, hr⟩) (blockDelta m s) = s := by
  apply ext_getBlock; intro ⟨k, hk⟩
  rw [getBlock_invBlockDeltaZero]
  induction k with
  | zero => rw [filter_lt_zero_fin hr, Finset.sum_empty, add_zero]
  | succ k ih =>
    have hk_lt : k < r := Nat.lt_of_succ_lt hk
    let jk : Fin r := ⟨k, hk_lt⟩
    have : NeZero r := ⟨hr.ne'⟩
    have hshift : TauCeti.cyclicShiftPerm r jk = ⟨k + 1, hk⟩ :=
      Fin.ext (by rw [TauCeti.cyclicShiftPerm_apply_val, Nat.mod_eq_of_lt hk])
    rw [filter_lt_succ_fin jk hk, Finset.sum_insert (by simp), ← add_assoc,
      add_comm (getBlock s ⟨0, hr⟩) (getBlock (blockDelta m s) jk), add_assoc, ih hk_lt,
      getBlock_blockDelta, hshift]
    dsimp [jk]; rw [add_assoc, pi_zmod_two_add_cancel_right]

/-- The nonzero-sum doubled block difference inverse operator $\mathbf{\Delta}_m^{-1}$, mapping a
length-`r * m` word $S = [X_1, \ldots, X_r]$ with $Z = \sum_{i=1}^r X_i$ and a seed block
`y : Fin m → ZMod 2` to the length-`(2 * r) * m` word
$[Y, Y + X_1, \ldots, Y + \sum_{i=1}^{r-1} X_i,
  Y + Z, Y + Z + X_1, \ldots, Y + Z + \sum_{i=1}^{r-1} X_i]$. -/
def invBlockDeltaNonzero {r m : ℕ} (y : Fin m → ZMod 2) (s : Fin (r * m) → ZMod 2) :
    Fin ((2 * r) * m) → ZMod 2 :=
  assembleBlocks fun j : Fin (2 * r) ↦
    if h : j.1 < r then getBlock (invBlockDeltaZero y s) ⟨j.1, h⟩
    else getBlock (invBlockDeltaZero (y + blockSum s) s) ⟨j.1 - r, by omega⟩

/-- Applying `blockDelta m` to `invBlockDeltaNonzero y s` yields the two-fold block repetition
$[X_1, \ldots, X_r, X_1, \ldots, X_r]$ of `s`. -/
theorem getBlock_blockDelta_invBlockDeltaNonzero {r m : ℕ} (y : Fin m → ZMod 2)
    (s : Fin (r * m) → ZMod 2) (j : Fin (2 * r)) :
    getBlock (blockDelta m (invBlockDeltaNonzero y s)) j =
      getBlock s ⟨j.1 % r, Nat.mod_lt _ (by have := j.2; omega)⟩ := by
  have hr : 0 < r := by have := j.2; omega
  have : NeZero (2 * r) := ⟨by omega⟩
  rw [getBlock_blockDelta]; dsimp only [invBlockDeltaNonzero]
  rw [getBlock_assembleBlocks, getBlock_assembleBlocks]
  have hstep : ∀ (w : Fin m → ZMod 2) (jr : Fin r) (h : jr.1 + 1 < r),
      getBlock (invBlockDeltaZero w s) jr + getBlock (invBlockDeltaZero w s) ⟨jr.1 + 1, h⟩ =
        getBlock s jr := fun w jr h ↦ by
    rw [getBlock_invBlockDeltaZero, getBlock_invBlockDeltaZero, pi_zmod_two_add_add_add_cancel,
      filter_lt_succ_fin jr h, Finset.sum_insert (by simp), pi_zmod_two_add_cancel_right]
  by_cases hj : j.1 < r
  · let jr : Fin r := ⟨j.1, hj⟩
    have hmod : (⟨j.1 % r, Nat.mod_lt _ hr⟩ : Fin r) = jr := Fin.ext (Nat.mod_eq_of_lt hj)
    simp only [hj, ↓reduceDIte, hmod]
    have hsh : (TauCeti.cyclicShiftPerm (2 * r) j).1 = j.1 + 1 := by
      rw [TauCeti.cyclicShiftPerm_apply_val, Nat.mod_eq_of_lt (by omega)]
    by_cases hj1 : j.1 + 1 < r
    · have hlt2 : (TauCeti.cyclicShiftPerm (2 * r) j).1 < r := by omega
      simp only [hlt2, ↓reduceDIte]
      have hfin : (⟨(TauCeti.cyclicShiftPerm (2 * r) j).1, hlt2⟩ : Fin r) = ⟨jr.1 + 1, hj1⟩ :=
        Fin.ext hsh
      rw [hfin]; exact hstep y jr hj1
    · have hjeq : j.1 + 1 = r := by omega
      have hlt2 : ¬ (TauCeti.cyclicShiftPerm (2 * r) j).1 < r := by omega
      simp only [hlt2, ↓reduceDIte, getBlock_invBlockDeltaZero]
      have hfin : (⟨(TauCeti.cyclicShiftPerm (2 * r) j).1 - r, by omega⟩ : Fin r) = ⟨0, hr⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hfin, filter_lt_zero_fin hr, Finset.sum_empty, add_zero, pi_zmod_two_add_add_add_cancel,
        blockSum_def, sum_univ_eq_add_sum_filter_lt_last_fin (getBlock s) jr hjeq]
      exact pi_zmod_two_add_cancel_right _ _
  · have hlt_sub : j.1 - r < r := by have := j.2; omega
    let jr : Fin r := ⟨j.1 - r, hlt_sub⟩
    have hmod : (⟨j.1 % r, Nat.mod_lt _ hr⟩ : Fin r) = jr := Fin.ext (by
      dsimp; conv_lhs => rw [show j.1 = (j.1 - r) + r by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt_sub])
    simp only [hj, ↓reduceDIte, hmod]
    by_cases hj1 : j.1 + 1 < 2 * r
    · have hsh : (TauCeti.cyclicShiftPerm (2 * r) j).1 = j.1 + 1 := by
        rw [TauCeti.cyclicShiftPerm_apply_val, Nat.mod_eq_of_lt hj1]
      have hlt2 : ¬ (TauCeti.cyclicShiftPerm (2 * r) j).1 < r := by omega
      have hsub_lt : jr.1 + 1 < r := by dsimp [jr]; omega
      simp only [hlt2, ↓reduceDIte]
      have hfin : (⟨(TauCeti.cyclicShiftPerm (2 * r) j).1 - r, by omega⟩ : Fin r) =
          ⟨jr.1 + 1, hsub_lt⟩ := Fin.ext (by dsimp [jr]; omega)
      rw [hfin]; exact hstep (y + blockSum s) jr hsub_lt
    · have hjeq : j.1 + 1 = 2 * r := by have := j.2; omega
      have hsh : (TauCeti.cyclicShiftPerm (2 * r) j).1 = 0 := by
        rw [TauCeti.cyclicShiftPerm_apply_val, hjeq, Nat.mod_self]
      have hlt2 : (TauCeti.cyclicShiftPerm (2 * r) j).1 < r := by omega
      simp only [hlt2, ↓reduceDIte, getBlock_invBlockDeltaZero]
      have hfin : (⟨(TauCeti.cyclicShiftPerm (2 * r) j).1, hlt2⟩ : Fin r) = ⟨0, hr⟩ := Fin.ext hsh
      rw [hfin, filter_lt_zero_fin hr, Finset.sum_empty, add_zero, add_assoc y, add_comm _ y,
        pi_zmod_two_add_cancel_left, blockSum_def,
        sum_univ_eq_add_sum_filter_lt_last_fin (getBlock s) jr (by dsimp [jr]; omega),
        add_assoc, pi_zmod_two_add_self, add_zero]

end BlockDelta

/-! ### 2. Recursive generation of $\mathrm{CCR}_{2n}$ from $\mathrm{CCR}_n$ -/

section CcrRecurrence

/-- First length-`n` half of a word of length `2 * n`. -/
def firstHalf {α : Type*} {n : ℕ} (s : Fin (2 * n) → α) : Fin n → α :=
  fun i ↦ s ⟨i.1, by omega⟩

@[simp, grind =]
theorem firstHalf_apply {α : Type*} {n : ℕ} (s : Fin (2 * n) → α) (i : Fin n) :
    firstHalf s i = s ⟨i.1, by omega⟩ :=
  rfl

@[simp]
theorem firstHalf_ccrExtend {n : ℕ} (x : Fin n → ZMod 2) :
    firstHalf (ccrExtend x) = x := by
  ext i
  simp [firstHalf_apply, ccrExtend_apply, i.2]

theorem IsCcrWord.ccrExtend_firstHalf {n : ℕ} {s : Fin (2 * n) → ZMod 2} (hs : IsCcrWord s) :
    ccrExtend (firstHalf s) = s :=
  congrArg Subtype.val ((ccrExtendEquiv n).apply_symm_apply ⟨s, hs⟩)

/-- Reindexing cast from `Fin (4 * n) → α` to `Fin (2 * (2 * n)) → α`. -/
def castFourMul {α : Type*} {n : ℕ} (w : Fin (4 * n) → α) : Fin (2 * (2 * n)) → α :=
  fun i ↦ w ⟨i.1, by omega⟩

@[simp, grind =]
theorem castFourMul_apply {α : Type*} {n : ℕ} (w : Fin (4 * n) → α) (i : Fin (2 * (2 * n))) :
    castFourMul w i = w ⟨i.1, by omega⟩ :=
  rfl

theorem castFourMul_injective {α : Type*} {n : ℕ} :
    Function.Injective (castFourMul (α := α) (n := n)) := by
  intro u v huv
  ext j
  exact congrFun huv ⟨j.1, by omega⟩

theorem castFourMul_add {R : Type*} [Add R] {n : ℕ} (u v : Fin (4 * n) → R) :
    castFourMul (u + v) = castFourMul u + castFourMul v :=
  rfl

theorem wordCompl_castFourMul {n : ℕ} (w : Fin (4 * n) → ZMod 2) :
    wordCompl (castFourMul w) = castFourMul (wordCompl w) :=
  rfl

theorem shiftE_iterate_castFourMul {α : Type*} {n : ℕ} (r : ℕ) (w : Fin (4 * n) → α) :
    (shiftE^[r]) (castFourMul w) = castFourMul ((shiftE^[r]) w) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext i; exact Fin.elim0 i
  · have : NeZero (2 * (2 * n)) := ⟨by omega⟩
    have : NeZero (4 * n) := ⟨by omega⟩
    ext i
    rw [shiftE_iterate_apply_val, castFourMul_apply, castFourMul_apply, shiftE_iterate_apply_val]
    congr 1; ext; dsimp
    have hlen : 2 * (2 * n) = 4 * n := by ring
    exact congrArg ((i.1 + r) % ·) hlen

theorem blockDelta_castFourMul {n : ℕ} (m : ℕ) (w : Fin (4 * n) → ZMod 2) :
    blockDelta m (castFourMul w) = castFourMul (blockDelta m w) := by
  rw [blockDelta_def, blockDelta_def, shiftE_iterate_castFourMul, castFourMul_add]

/-- Every word `t : Fin (2 * (2 * n)) → ZMod 2` generated by $\mathrm{CCR}_{2n}$ decomposes into
four length-`n` blocks as $[X, Y, \bar{X}, \bar{Y}]$. -/
theorem IsCcrWord.eq_castFourMul_fourBlockWord {n : ℕ} {t : Fin (2 * (2 * n)) → ZMod 2}
    (ht : IsCcrWord t) :
    t = castFourMul (fourBlockWord
      (fun i : Fin n ↦ t ⟨i.1, by omega⟩)
      (fun i : Fin n ↦ t ⟨n + i.1, by omega⟩)
      (Papers.arxiv_2512_09655.wordCompl (fun i : Fin n ↦ t ⟨i.1, by omega⟩))
      (Papers.arxiv_2512_09655.wordCompl (fun i : Fin n ↦ t ⟨n + i.1, by omega⟩))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext i; exact Fin.elim0 i
  · have : NeZero (2 * (2 * n)) := ⟨by omega⟩
    ext i
    simp only [castFourMul_apply, fourBlockWord_apply]
    split_ifs with h₀ h₁ h₂
    · rfl
    · congr 1; exact Fin.ext (by dsimp; omega)
    · have hccr := congrFun ht ⟨i.1 - 2 * n, by omega⟩
      rw [shiftE_iterate_apply_val, wordCompl_apply] at hccr
      rw [wordCompl_apply]; dsimp only; rw [← hccr]; congr 1
      exact Fin.ext (by dsimp; rw [show i.1 - 2 * n + 2 * n = i.1 by omega, Nat.mod_eq_of_lt i.2])
    · have hccr := congrFun ht ⟨i.1 - 2 * n, by omega⟩
      rw [shiftE_iterate_apply_val, wordCompl_apply] at hccr
      rw [wordCompl_apply]; dsimp only
      rw [show (⟨n + (i.1 - 3 * n), by omega⟩ : Fin (2 * (2 * n))) =
        ⟨i.1 - 2 * n, by omega⟩ from Fin.ext (by dsimp; omega), ← hccr]; congr 1
      exact Fin.ext (by dsimp; rw [show i.1 - 2 * n + 2 * n = i.1 by omega, Nat.mod_eq_of_lt i.2])

/-- The $\mathrm{CCR}_n \to \mathrm{CCR}_{2n}$ block difference preimage operator
$\mathbf{\Delta}_n^{-1} [X, \bar{X}] = [Y, X + Y, \bar{Y}, X + \bar{Y}]$ of length $4n$. -/
def invBlockDeltaCcr {n : ℕ} (y : Fin n → ZMod 2) (s : Fin (2 * n) → ZMod 2) :
    Fin (2 * (2 * n)) → ZMod 2 :=
  castFourMul (fourBlockWord y (firstHalf s + y) (wordCompl y) (firstHalf s + wordCompl y))

/-- Defining equation for `invBlockDeltaCcr`. -/
theorem invBlockDeltaCcr_def {n : ℕ} (y : Fin n → ZMod 2) (s : Fin (2 * n) → ZMod 2) :
    invBlockDeltaCcr y s =
      castFourMul (fourBlockWord y (firstHalf s + y) (wordCompl y) (firstHalf s + wordCompl y)) :=
  rfl

/-- Every word `s` generated by $\mathrm{CCR}_n$ has length-`n` block sum equal to the all-ones
word $\mathbf{1} = X + \bar{X}$. -/
theorem blockSum_of_isCcrWord {n : ℕ} {s : Fin (2 * n) → ZMod 2} (hs : IsCcrWord s) :
    blockSum (r := 2) s = constWord n 1 := by
  rw [← hs.ccrExtend_firstHalf]; ext u
  have hnot : ¬ n + u.1 < n := by omega
  simp only [blockSum_def, Fin.sum_univ_two, Pi.add_apply, getBlock_apply, ccrExtend_apply,
    constWord_apply, Fin.val_zero, zero_mul, zero_add, Fin.val_one, one_mul, u.2, hnot, ↓reduceDIte]
  rw [show (⟨n + u.1 - n, by omega⟩ : Fin n) = u from Fin.ext (by dsimp; omega), ← add_assoc,
    zmod_two_add_self, zero_add]

/-- On any word `s` generated by $\mathrm{CCR}_n$, the specialized preimage `invBlockDeltaCcr y s`
coincides with the general nonzero-sum block difference inverse `invBlockDeltaNonzero (r := 2) y s`
up to the index reindexing `castFourMul`. -/
theorem invBlockDeltaCcr_eq_invBlockDeltaNonzero {n : ℕ} (y : Fin n → ZMod 2)
    {s : Fin (2 * n) → ZMod 2} (hs : IsCcrWord s) :
    invBlockDeltaCcr y s = castFourMul (invBlockDeltaNonzero (r := 2) y s) := by
  rw [invBlockDeltaCcr_def]; congr 1
  apply ext_getBlock (r := 4) (m := n); intro j
  have hget0 : getBlock (r := 2) s 0 = firstHalf s := by ext u; simp [getBlock_apply]
  have hlt0 : Finset.univ.filter (fun i : Fin 2 ↦ i < 0) = ∅ := by ext i; fin_cases i <;> simp
  have hlt1 : Finset.univ.filter (fun i : Fin 2 ↦ i < 1) = {0} := by ext i; fin_cases i <;> simp
  dsimp only [invBlockDeltaNonzero]; rw [getBlock_assembleBlocks]
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, show (0 : ℕ) < 2 by decide, ↓reduceDIte,
      getBlock_invBlockDeltaZero, hlt0, Finset.sum_empty, add_zero]
    ext u; simp [getBlock_apply, fourBlockWord_apply, u.2]
  · simp only [Fin.mk_one, Fin.isValue, show (1 : ℕ) < 2 by decide, ↓reduceDIte,
      getBlock_invBlockDeltaZero, hlt1, Finset.sum_singleton, hget0]
    ext u
    simp only [getBlock_apply, Fin.val_one, one_mul, fourBlockWord_apply,
      show ¬ n + u.1 < n by omega, show n + u.1 < 2 * n by omega, ↓reduceDIte,
      Nat.add_sub_cancel_left, Pi.add_apply]; ring
  · simp only [Fin.reduceFinMk, Fin.isValue, show ¬ (2 : ℕ) < 2 by decide, ↓reduceDIte,
      Nat.sub_self, getBlock_invBlockDeltaZero, hlt0, Finset.sum_empty, add_zero,
      blockSum_of_isCcrWord hs]
    ext u; simp only [getBlock_apply, Fin.val_two, fourBlockWord_apply, Pi.add_apply,
      constWord_apply, show ¬ 2 * n + u.1 < n by omega, show ¬ 2 * n + u.1 < 2 * n by omega,
      show 2 * n + u.1 < 3 * n by omega, ↓reduceDIte, Nat.add_sub_cancel_left, wordCompl_apply]
  · simp only [Fin.reduceFinMk, Fin.isValue, show ¬ (3 : ℕ) < 2 by decide, ↓reduceDIte,
      show (3 : ℕ) - 2 = 1 by decide, getBlock_invBlockDeltaZero, hlt1, Finset.sum_singleton,
      hget0, blockSum_of_isCcrWord hs]
    ext u; simp only [getBlock_apply, show (3 : Fin 4).1 = 3 by decide, fourBlockWord_apply,
      Pi.add_apply, constWord_apply, show ¬ 3 * n + u.1 < n by omega,
      show ¬ 3 * n + u.1 < 2 * n by omega, show ¬ 3 * n + u.1 < 3 * n by omega, ↓reduceDIte,
      Nat.add_sub_cancel_left, wordCompl_apply]; ring

/-- For every seed `y : Fin n → ZMod 2` and word `s : Fin (2 * n) → ZMod 2`,
`invBlockDeltaCcr y s` is generated by $\mathrm{CCR}_{2n}$ (`IsCcrWord (invBlockDeltaCcr y s)`). -/
theorem isCcrWord_invBlockDeltaCcr {n : ℕ} (y : Fin n → ZMod 2) (s : Fin (2 * n) → ZMod 2) :
    IsCcrWord (invBlockDeltaCcr y s) := by
  rw [isCcrWord_iff, invBlockDeltaCcr_def, shiftE_iterate_castFourMul,
    shiftE_iterate_two_mul_fourBlockWord, wordCompl_castFourMul, wordCompl_fourBlockWord,
    wordCompl_wordCompl]
  have hcompl_add : ∀ a b : Fin n → ZMod 2, wordCompl (a + b) = a + wordCompl b := fun a b ↦ by
    ext i; simp only [wordCompl_apply, Pi.add_apply]; ring
  rw [hcompl_add, hcompl_add, wordCompl_wordCompl]

/-- Applying $\mathbf{\Delta}_n$ to `invBlockDeltaCcr y s` yields the four-block repetition
$[X, \bar{X}, X, \bar{X}]$ where $X$ is `firstHalf s`. -/
theorem blockDelta_invBlockDeltaCcr {n : ℕ} (y : Fin n → ZMod 2) (s : Fin (2 * n) → ZMod 2) :
    blockDelta n (invBlockDeltaCcr y s) =
      castFourMul (fourBlockWord (firstHalf s) (wordCompl (firstHalf s))
        (firstHalf s) (wordCompl (firstHalf s))) := by
  rw [invBlockDeltaCcr_def, blockDelta_castFourMul, blockDelta_fourBlockWord]
  congr 1
  refine fourBlockWord_congr ?_ ?_ ?_ ?_ <;>
    (ext i; simp only [Pi.add_apply, wordCompl_apply]; generalize firstHalf s i = a;
      generalize y i = b; revert a b; decide)

/-- The $\mathrm{CCR}_{2n} \to \mathrm{CCR}_n$ halved block difference operator restricting
$\mathbf{\Delta}_n T = [X + Y, Y + \bar{X}, \bar{X} + \bar{Y}, \bar{Y} + X]$ to its first $2n$
coordinates $[X + Y, Y + \bar{X}]$. -/
def ccrBlockDelta {n : ℕ} (t : Fin (2 * (2 * n)) → ZMod 2) : Fin (2 * n) → ZMod 2 :=
  firstHalf (blockDelta n t)

/-- Defining equation for `ccrBlockDelta`. -/
theorem ccrBlockDelta_def {n : ℕ} (t : Fin (2 * (2 * n)) → ZMod 2) :
    ccrBlockDelta t = firstHalf (blockDelta n t) :=
  rfl

@[simp, grind =]
theorem ccrBlockDelta_apply {n : ℕ} (t : Fin (2 * (2 * n)) → ZMod 2) (i : Fin (2 * n)) :
    ccrBlockDelta t i = blockDelta n t ⟨i.1, by omega⟩ :=
  rfl

/-- For any `t` generated by $\mathrm{CCR}_{2n}$ with initial blocks $X$ and $Y$,
`ccrBlockDelta t = ccrExtend (X + Y) = [X + Y, Y + \bar{X}]`. -/
theorem IsCcrWord.ccrBlockDelta_eq_ccrExtend {n : ℕ} {t : Fin (2 * (2 * n)) → ZMod 2}
    (ht : IsCcrWord t) :
    ccrBlockDelta t =
      ccrExtend ((fun i : Fin n ↦ t ⟨i.1, by omega⟩) +
        (fun i : Fin n ↦ t ⟨n + i.1, by omega⟩)) := by
  let x : Fin n → ZMod 2 := fun i ↦ t ⟨i.1, by omega⟩
  let y : Fin n → ZMod 2 := fun i ↦ t ⟨n + i.1, by omega⟩
  have hbd :
      blockDelta n t =
        castFourMul (fourBlockWord
          (x + y)
          (y + Papers.arxiv_2512_09655.wordCompl x)
          (Papers.arxiv_2512_09655.wordCompl x + Papers.arxiv_2512_09655.wordCompl y)
          (Papers.arxiv_2512_09655.wordCompl y + x)) := by
    conv_lhs => rw [ht.eq_castFourMul_fourBlockWord]
    rw [blockDelta_castFourMul, blockDelta_fourBlockWord]
  ext i
  rw [ccrBlockDelta_apply, hbd, castFourMul_apply, fourBlockWord_apply, ccrExtend_apply]
  dsimp only [Pi.add_apply]
  by_cases hi : i.1 < n
  · simp [hi, x, y]
  · simp only [hi, i.2, ↓reduceDIte, wordCompl_apply]
    ring

/-- If `t` is generated by $\mathrm{CCR}_{2n}$, then `ccrBlockDelta t` is generated by
$\mathrm{CCR}_n$. -/
theorem IsCcrWord.ccrBlockDelta {n : ℕ} {t : Fin (2 * (2 * n)) → ZMod 2} (ht : IsCcrWord t) :
    IsCcrWord (Papers.arxiv_2512_09655.ccrBlockDelta t) := by
  rw [ht.ccrBlockDelta_eq_ccrExtend]
  exact isCcrWord_ccrExtend _

/-- Right-inverse identity $\mathbf{\Delta}_n (\mathbf{\Delta}_n^{-1} S) = S$ on $\mathrm{CCR}_n$:
for every `s` satisfying `IsCcrWord s` and every seed `y`,
`ccrBlockDelta (invBlockDeltaCcr y s) = s`. -/
theorem ccrBlockDelta_invBlockDeltaCcr {n : ℕ} (y : Fin n → ZMod 2)
    {s : Fin (2 * n) → ZMod 2} (hs : IsCcrWord s) :
    ccrBlockDelta (invBlockDeltaCcr y s) = s := by
  conv_rhs => rw [← hs.ccrExtend_firstHalf]
  ext i
  rw [ccrBlockDelta_apply, blockDelta_invBlockDeltaCcr, castFourMul_apply, fourBlockWord_apply,
    ccrExtend_apply]
  by_cases hi : i.1 < n
  · simp [hi]
  · simp [hi, i.2, wordCompl_apply]

/-- Extracting the first length-`n` block of `invBlockDeltaCcr y s` recovers the seed `y`. -/
@[simp]
theorem firstHalf_firstHalf_invBlockDeltaCcr {n : ℕ} (y : Fin n → ZMod 2)
    (s : Fin (2 * n) → ZMod 2) :
    firstHalf (firstHalf (invBlockDeltaCcr y s)) = y := by
  ext i
  simp only [firstHalf_apply, invBlockDeltaCcr_def, castFourMul_apply, fourBlockWord_apply, i.2,
    ↓reduceDIte]

/-- Left-inverse identity $\mathbf{\Delta}_n^{-1} (\mathbf{\Delta}_n T) = T$ on $\mathrm{CCR}_{2n}$:
for every `t` satisfying `IsCcrWord t`, applying `invBlockDeltaCcr` with seed $X$ (the first $n$
coordinates of `t`) to `ccrBlockDelta t` recovers `t`. -/
theorem invBlockDeltaCcr_ccrBlockDelta {n : ℕ} {t : Fin (2 * (2 * n)) → ZMod 2}
    (ht : IsCcrWord t) :
    invBlockDeltaCcr (firstHalf (firstHalf t)) (ccrBlockDelta t) = t := by
  let x : Fin n → ZMod 2 := firstHalf (firstHalf t)
  let y : Fin n → ZMod 2 := fun i ↦ t ⟨n + i.1, by omega⟩
  have hfirst : firstHalf (ccrBlockDelta t) = x + y := by
    rw [ht.ccrBlockDelta_eq_ccrExtend, firstHalf_ccrExtend]
    rfl
  rw [invBlockDeltaCcr_def, hfirst]
  conv_rhs => rw [ht.eq_castFourMul_fourBlockWord]
  congr 1
  have h₁ : ∀ a b : ZMod 2, (a + b) + a = b := by decide
  have h₃ : ∀ a b : ZMod 2, (a + b) + (a + 1) = b + 1 := by decide
  refine fourBlockWord_congr rfl ?_ rfl ?_
  · ext i; exact h₁ (x i) (y i)
  · ext i; exact h₃ (x i) (y i)

/-- Explicit bijection between pairs `(s, y)` of a $\mathrm{CCR}_n$ word `s` and a length-`n` seed
word `y` and $\mathrm{CCR}_{2n}$ words `t`, given by `(s, y) ↦ invBlockDeltaCcr y s` with inverse
`t ↦ (ccrBlockDelta t, firstHalf (firstHalf t))`. -/
def invBlockDeltaCcrEquiv (n : ℕ) :
    ({s : Fin (2 * n) → ZMod 2 // IsCcrWord s} × (Fin n → ZMod 2)) ≃
      {t : Fin (2 * (2 * n)) → ZMod 2 // IsCcrWord t} where
  toFun p := ⟨invBlockDeltaCcr p.2 p.1.1, isCcrWord_invBlockDeltaCcr p.2 p.1.1⟩
  invFun t := (⟨ccrBlockDelta t.1, t.2.ccrBlockDelta⟩, firstHalf (firstHalf t.1))
  left_inv := fun ⟨⟨s, hs⟩, y⟩ ↦
    Prod.ext (Subtype.ext (ccrBlockDelta_invBlockDeltaCcr y hs))
      (firstHalf_firstHalf_invBlockDeltaCcr y s)
  right_inv := fun ⟨_, ht⟩ ↦ Subtype.ext (invBlockDeltaCcr_ccrBlockDelta ht)

/-- Recursive generation of $\mathrm{CCR}_{2n}$ from $\mathrm{CCR}_n$: a word
`t : Fin (2 * (2 * n)) → ZMod 2` is generated by $\mathrm{CCR}_{2n}$ if and only if it is of the
form `invBlockDeltaCcr y s` for some word `s` generated by $\mathrm{CCR}_n$ and some seed
`y : Fin n → ZMod 2`. -/
theorem isCcrWord_double_iff_exists_invBlockDeltaCcr {n : ℕ}
    (t : Fin (2 * (2 * n)) → ZMod 2) :
    IsCcrWord t ↔
      ∃ s : Fin (2 * n) → ZMod 2, IsCcrWord s ∧
        ∃ y : Fin n → ZMod 2, invBlockDeltaCcr y s = t :=
  ⟨fun ht ↦
    ⟨ccrBlockDelta t, ht.ccrBlockDelta, firstHalf (firstHalf t),
      invBlockDeltaCcr_ccrBlockDelta ht⟩,
   fun ⟨s, _, y, hy⟩ ↦ hy ▸ isCcrWord_invBlockDeltaCcr y s⟩

/-- Set-union formulation of the $\mathrm{CCR}_n \to \mathrm{CCR}_{2n}$ recurrence for
$n = 2^i p$: the set of sequences generated by $\mathrm{CCR}_{2^{i+1} p}$ equals the union of
$\mathbf{\Delta}_{2^i p}^{-1} S$ over all sequences $S$ generated by $\mathrm{CCR}_{2^i p}$. -/
theorem isCcrWord_pow_two_succ_mul_iff_exists_invBlockDeltaCcr (i p : ℕ)
    (t : Fin (2 * (2 * (2 ^ i * p))) → ZMod 2) :
    IsCcrWord t ↔
      ∃ s : Fin (2 * (2 ^ i * p)) → ZMod 2, IsCcrWord s ∧
        ∃ y : Fin (2 ^ i * p) → ZMod 2, invBlockDeltaCcr y s = t :=
  isCcrWord_double_iff_exists_invBlockDeltaCcr t

/-- The forward operator `ccrBlockDelta` ($\mathbf{\Delta}_n$) maps the set of $\mathrm{CCR}_{2n}$
words onto the set of $\mathrm{CCR}_n$ words. -/
theorem image_ccrBlockDelta_isCcrWord (n : ℕ) :
    ccrBlockDelta '' {t : Fin (2 * (2 * n)) → ZMod 2 | IsCcrWord t} =
      {s : Fin (2 * n) → ZMod 2 | IsCcrWord s} := by
  ext s
  simp only [Set.mem_image]
  exact ⟨fun ⟨_, ht, hts⟩ ↦ hts ▸ ht.ccrBlockDelta,
    fun hs ↦ ⟨invBlockDeltaCcr 0 s, isCcrWord_invBlockDeltaCcr 0 s,
      ccrBlockDelta_invBlockDeltaCcr 0 hs⟩⟩

/-- For `0 < n` and any `t` generated by $\mathrm{CCR}_{2n}$, `blockDelta n t` is the two-fold
periodic repetition of `ccrBlockDelta t`. -/
theorem blockDelta_eq_periodicRepeat_ccrBlockDelta {n : ℕ} [NeZero (2 * n)]
    {t : Fin (2 * (2 * n)) → ZMod 2} (ht : IsCcrWord t) :
    blockDelta n t = periodicRepeat (2 * (2 * n)) (ccrBlockDelta t) := by
  have h2n : 0 < 2 * n := NeZero.pos (2 * n)
  have : NeZero (2 * (2 * n)) := ⟨by omega⟩
  have hper : (shiftE^[2 * n]) (blockDelta n t) = blockDelta n t := by
    rw [← blockDelta_shiftE_iterate, ht, blockDelta_wordCompl]
  ext i
  rw [periodicRepeat_apply, ccrBlockDelta_apply]
  by_cases hi : i.1 < 2 * n
  · congr 1; exact Fin.ext (Nat.mod_eq_of_lt hi).symm
  · have hmod : i.1 % (2 * n) = i.1 - 2 * n := by
      conv_lhs => rw [show i.1 = (i.1 - 2 * n) + 2 * n by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hval := congrFun hper ⟨i.1 - 2 * n, by omega⟩
    rw [shiftE_iterate_apply_val] at hval
    have hidx : (⟨(i.1 - 2 * n + 2 * n) % (2 * (2 * n)), Nat.mod_lt _ (by omega)⟩ :
        Fin (2 * (2 * n))) = i :=
      Fin.ext (by dsimp; rw [show i.1 - 2 * n + 2 * n = i.1 by omega, Nat.mod_eq_of_lt i.2])
    rw [hidx] at hval; rw [hval]; congr 1; exact Fin.ext hmod.symm

/-- On $\mathrm{CCR}_{2n}$ words, `ccrBlockDelta` commutes with `shiftE^[r]`. -/
theorem ccrBlockDelta_shiftE_iterate {n : ℕ} (r : ℕ) {t : Fin (2 * (2 * n)) → ZMod 2}
    (ht : IsCcrWord t) :
    ccrBlockDelta ((shiftE^[r]) t) = (shiftE^[r]) (ccrBlockDelta t) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext i; exact Fin.elim0 i
  · have : NeZero (2 * n) := ⟨by omega⟩
    have h4n : 0 < 2 * (2 * n) := by omega
    have hdvd : 2 * n ∣ 2 * (2 * n) := dvd_mul_left (2 * n) 2
    apply periodicRepeat_injective h4n hdvd
    rw [← blockDelta_eq_periodicRepeat_ccrBlockDelta (ht.shiftE_iterate r),
      blockDelta_shiftE_iterate, blockDelta_eq_periodicRepeat_ccrBlockDelta ht,
      shiftE_iterate_periodicRepeat h4n hdvd]

/-- On $\mathrm{CCR}_{2n}$ words, `ccrBlockDelta` commutes with `shiftE`. -/
theorem ccrBlockDelta_shiftE {n : ℕ} {t : Fin (2 * (2 * n)) → ZMod 2} (ht : IsCcrWord t) :
    ccrBlockDelta (shiftE t) = shiftE (ccrBlockDelta t) := ccrBlockDelta_shiftE_iterate 1 ht

/-- On $\mathrm{CCR}_{2n}$ words, `ccrBlockDelta` commutes with `wordRotate`. -/
theorem ccrBlockDelta_wordRotate {n : ℕ} (r : ℕ) {t : Fin (2 * (2 * n)) → ZMod 2}
    (ht : IsCcrWord t) :
    ccrBlockDelta (wordRotate (2 * (2 * n)) r t) = wordRotate (2 * n) r (ccrBlockDelta t) := by
  apply (shiftE_iterate_bijective r).injective
  rw [← ccrBlockDelta_shiftE_iterate r (ht.wordRotate r), shiftE_iterate_wordRotate,
    shiftE_iterate_wordRotate]

/-- For `0 < n` and any `t` generated by $\mathrm{CCR}_{2n}$, `seqPeriod (ccrBlockDelta t)` divides
`seqPeriod t`. -/
theorem seqPeriod_ccrBlockDelta_dvd {n : ℕ} (hn : 0 < n) {t : Fin (2 * (2 * n)) → ZMod 2}
    (ht : IsCcrWord t) : seqPeriod (ccrBlockDelta t) ∣ seqPeriod t := by
  rw [seqPeriod_dvd_iff (by omega), ← ccrBlockDelta_shiftE_iterate _ ht, shiftE_iterate_seqPeriod]

/-- The block difference operator $\mathbf{\Delta}_n$ descended to cyclic sequences
`CcrSequence (2 * n) → CcrSequence n`. -/
def necklaceCcrBlockDelta {n : ℕ} (q : CcrSequence (2 * n)) : CcrSequence n :=
  ⟨Quotient.liftOn q.1
    (fun t ↦ if IsCcrWord t then Necklace.mk (ccrBlockDelta t) else Necklace.mk 0)
    fun u v ⟨r, hr⟩ ↦ by
      have hiff : IsCcrWord u ↔ IsCcrWord v :=
        iff_of_eq (congrArg NecklaceIsCcr (Quotient.sound ⟨r, hr⟩))
      by_cases hu : IsCcrWord u
      · simp only [hu, hiff.mp hu, ↓reduceIte]
        rw [← hr, ccrBlockDelta_wordRotate r hu, Necklace.mk_wordRotate]
      · simp only [hu, mt hiff.mpr hu, ↓reduceIte],
    by
      rcases q with ⟨q, hq⟩; obtain ⟨t, rfl⟩ := necklace_mk_surjective q
      have ht : IsCcrWord t := hq
      change NecklaceIsCcr (if IsCcrWord t then Necklace.mk (ccrBlockDelta t) else Necklace.mk 0)
      simp only [ht, ↓reduceIte, necklaceIsCcr_mk]; exact ht.ccrBlockDelta⟩

/-- Evaluation of `necklaceCcrBlockDelta` on a `Necklace.mk` representative. -/
@[simp]
theorem necklaceCcrBlockDelta_mk {n : ℕ} {t : Fin (2 * (2 * n)) → ZMod 2} (ht : IsCcrWord t) :
    necklaceCcrBlockDelta ⟨Necklace.mk t, ht⟩ =
      ⟨Necklace.mk (ccrBlockDelta t), ht.ccrBlockDelta⟩ := by
  apply Subtype.ext
  change (if IsCcrWord t then Necklace.mk (ccrBlockDelta t) else Necklace.mk 0) = _
  simp only [ht, ↓reduceIte]

/-- Cyclic-sequence surjectivity of $\mathbf{\Delta}_n : \mathrm{CCR}_{2n} \to \mathrm{CCR}_n$. -/
theorem necklaceCcrBlockDelta_surjective {n : ℕ} :
    Function.Surjective (necklaceCcrBlockDelta (n := n)) := by
  rintro ⟨q, hq⟩; obtain ⟨s, rfl⟩ := necklace_mk_surjective q
  refine ⟨⟨Necklace.mk (invBlockDeltaCcr 0 s), isCcrWord_invBlockDeltaCcr 0 s⟩, ?_⟩
  rw [necklaceCcrBlockDelta_mk]; apply Subtype.ext
  exact congrArg Necklace.mk (ccrBlockDelta_invBlockDeltaCcr 0 hq)

/-- Cyclic-sequence form of the $\mathrm{CCR}_n \to \mathrm{CCR}_{2n}$ recurrence: every cyclic
sequence `q : CcrSequence (2 * n)` is represented by `invBlockDeltaCcr y s` for some
$\mathrm{CCR}_n$ word `s` and seed `y : Fin n → ZMod 2`. -/
theorem exists_invBlockDeltaCcr_of_ccrSequence {n : ℕ} (q : CcrSequence (2 * n)) :
    ∃ (s : Fin (2 * n) → ZMod 2) (_ : IsCcrWord s) (y : Fin n → ZMod 2),
      q = ⟨Necklace.mk (invBlockDeltaCcr y s), isCcrWord_invBlockDeltaCcr y s⟩ := by
  rcases q with ⟨q, hq⟩; obtain ⟨t, rfl⟩ := necklace_mk_surjective q
  refine ⟨ccrBlockDelta t, hq.ccrBlockDelta, firstHalf (firstHalf t), ?_⟩
  apply Subtype.ext; exact congrArg Necklace.mk (invBlockDeltaCcr_ccrBlockDelta hq).symm

end CcrRecurrence

/-! ### 3. Enumeration of primitive binary self-dual sequences of period $2^{i+1}$ and $2^{i+1} p$
-/

section Enumeration

/-- For every `i : ℕ`, the only odd divisor of $2^i$ is $1$. -/
theorem filter_odd_divisors_pow_two (i : ℕ) : (2 ^ i).divisors.filter Odd = {1} := by
  ext d; rw [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
  exact ⟨fun ⟨⟨hd, _⟩, hodd⟩ ↦
      (Nat.Coprime.pow_right i (Nat.coprime_two_right.mpr hodd)).eq_one_of_dvd hd,
    fun hd ↦ hd ▸ ⟨⟨one_dvd _, by positivity⟩, odd_one⟩⟩

/-- For every `i : ℕ`, $Z^*(2^i) \cdot (2 \cdot 2^i) = 2^{2^i}$. -/
theorem ccrSeqCount_pow_two_mul_eq (i : ℕ) : ccrSeqCount (2 ^ i) * (2 * 2 ^ i) = 2 ^ (2 ^ i) := by
  rw [ccrSeqCount_mul_eq (by positivity), filter_odd_divisors_pow_two, Finset.sum_singleton,
    Nat.totient_one, one_mul, Nat.div_one]

/-- For every `i : ℕ`, $\mathrm{SD}(2 \cdot 2^i) \cdot (2 \cdot 2^i) = 2^{2^i}$. -/
theorem binarySdsCount_pow_two_succ_mul_eq (i : ℕ) :
    binarySdsCount (2 * 2 ^ i) * (2 * 2 ^ i) = 2 ^ (2 ^ i) := by
  rw [← ccrSeqCount_pow_two_eq_binarySdsCount, ccrSeqCount_pow_two_mul_eq]

/-- The number of primitive binary self-dual sequences of period $2^{i+1} = 2 \cdot 2^i$ generated
by $\mathrm{CCR}_{2^i}$ (and by $\mathrm{CCR}_{2^i p}$) is $2^{2^i - i - 1}$. -/
theorem binarySdsCount_pow_two_succ (i : ℕ) :
    binarySdsCount (2 * 2 ^ i) = 2 ^ (2 ^ i - i - 1) := by
  have hle : i + 1 ≤ 2 ^ i := Nat.succ_le_of_lt Nat.lt_two_pow_self
  apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 * 2 ^ i)
  rw [binarySdsCount_pow_two_succ_mul_eq, show 2 * 2 ^ i = 2 ^ (i + 1) by rw [pow_succ'],
    ← pow_add, show 2 ^ i - i - 1 + (i + 1) = 2 ^ i by omega]

/-- For an odd prime `p` (`p.Prime`, `p ≠ 2`), the odd divisors of $2^i p$ are $\{1, p\}$. -/
theorem filter_odd_divisors_pow_two_mul_odd_prime (i : ℕ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (2 ^ i * p).divisors.filter Odd = {1, p} := by
  ext d; rw [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨⟨hd, _⟩, hodd⟩ ↦ (Nat.dvd_prime hp).mp
      ((Nat.Coprime.pow_right i (Nat.coprime_two_right.mpr hodd)).dvd_of_dvd_mul_left hd), ?_⟩
  rintro (rfl | rfl)
  · exact ⟨⟨one_dvd _, mul_ne_zero (by positivity) hp.ne_zero⟩, odd_one⟩
  · exact ⟨⟨dvd_mul_left _ (2 ^ i), mul_ne_zero (by positivity) hp.ne_zero⟩, hp.odd_of_ne_two hp2⟩

/-- Golomb enumeration formula specialized to $n = 2^i p$ for an odd prime $p$:
$Z^*(2^i p) \cdot (2 \cdot (2^i p)) = 2^{2^i p} + (p - 1) \cdot 2^{2^i}$. -/
theorem ccrSeqCount_pow_two_mul_odd_prime_mul_eq (i : ℕ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ccrSeqCount (2 ^ i * p) * (2 * (2 ^ i * p)) =
      2 ^ (2 ^ i * p) + (p - 1) * 2 ^ (2 ^ i) := by
  rw [ccrSeqCount_mul_eq (Nat.mul_pos (by positivity) hp.pos),
    filter_odd_divisors_pow_two_mul_odd_prime i hp hp2, Finset.sum_pair hp.ne_one.symm,
    Nat.totient_one, one_mul, Nat.div_one, Nat.totient_prime hp, Nat.mul_div_cancel _ hp.pos]

/-- For an odd prime `p` (`p.Prime`, `p ≠ 2`), the divisors of $2 \cdot (2^i p)$ that do not
divide $2^i p$ are $\{2 \cdot 2^i,\; 2 \cdot (2^i p)\}$. -/
theorem filter_not_dvd_divisors_two_mul_pow_two_mul_odd_prime (i : ℕ) {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) :
    (2 * (2 ^ i * p)).divisors.filter (fun d ↦ ¬ d ∣ 2 ^ i * p) =
      {2 * 2 ^ i, 2 * (2 ^ i * p)} := by
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hn_pos : 0 < 2 ^ i * p := Nat.mul_pos (by positivity) hp.pos
  ext d; rw [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨⟨⟨q, hq⟩, _⟩, hndvd⟩ ↦ ?_, fun hd ↦ ?_⟩
  · have hq_odd : Odd q := by
      rw [Nat.odd_iff]; by_contra hq_even
      obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero (by omega : q % 2 = 0)
      have h2n : 2 * (2 ^ i * p) = 2 * (d * k) := by rw [hq]; ring
      exact hndvd ⟨k, by omega⟩
    have hq_dvd : q ∣ (2 * 2 ^ i) * p := ⟨d, by rw [mul_assoc, hq, mul_comm]⟩
    have hq_cop : Nat.Coprime q (2 * 2 ^ i) := by
      rw [← pow_succ']; exact Nat.Coprime.pow_right (i + 1) (Nat.coprime_two_right.mpr hq_odd)
    rcases (Nat.dvd_prime hp).mp (hq_cop.dvd_of_dvd_mul_left hq_dvd) with hq1 | hqp
    · right; rw [hq1, mul_one] at hq; exact hq.symm
    · left; rw [hqp] at hq; exact Nat.eq_of_mul_eq_mul_right hp.pos (by linarith)
  · rcases hd with hd | hd <;> rw [hd]
    · refine ⟨⟨⟨p, by ring⟩, by omega⟩, fun ⟨k, hk⟩ ↦ ?_⟩
      have h2p : p = 2 * k := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ i)
        (by rw [hk]; ring)
      obtain ⟨m, hm⟩ := hp_odd; omega
    · exact ⟨⟨dvd_refl _, by omega⟩, fun hdvd ↦ by have := Nat.le_of_dvd hn_pos hdvd; omega⟩

/-- Period decomposition of $Z^*(2^i p)$ for an odd prime $p$:
$Z^*(2^i p) = \mathrm{SD}(2 \cdot 2^i) + \mathrm{SD}(2 \cdot (2^i p))$. -/
theorem ccrSeqCount_pow_two_mul_odd_prime_eq_add (i : ℕ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ccrSeqCount (2 ^ i * p) =
      binarySdsCount (2 * 2 ^ i) + binarySdsCount (2 * (2 ^ i * p)) := by
  have hn : 0 < 2 ^ i * p := Nat.mul_pos (by positivity) hp.pos
  have hne : 2 * 2 ^ i ≠ 2 * (2 ^ i * p) := by
    have : 2 ^ i * 1 < 2 ^ i * p := Nat.mul_lt_mul_of_pos_left hp.one_lt (by positivity); omega
  rw [ccrSeqCount_eq_sum_binarySdsCount hn,
    filter_not_dvd_divisors_two_mul_pow_two_mul_odd_prime i hp hp2, Finset.sum_pair hne]

/-- Multiplicative form of the enumeration of primitive binary self-dual sequences of period
$2^{i+1} p = 2 \cdot (2^i p)$ for an odd prime $p$:
$\mathrm{SD}(2 \cdot (2^i p)) \cdot (2 \cdot (2^i p)) = 2^{2^i p} - 2^{2^i}$. -/
theorem binarySdsCount_pow_two_mul_odd_prime_mul_eq (i : ℕ) {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) :
    binarySdsCount (2 * (2 ^ i * p)) * (2 * (2 ^ i * p)) =
      2 ^ (2 ^ i * p) - 2 ^ (2 ^ i) := by
  have htot := ccrSeqCount_pow_two_mul_odd_prime_mul_eq i hp hp2
  rw [ccrSeqCount_pow_two_mul_odd_prime_eq_add i hp hp2, add_mul,
    show binarySdsCount (2 * 2 ^ i) * (2 * (2 ^ i * p)) =
      (binarySdsCount (2 * 2 ^ i) * (2 * 2 ^ i)) * p by ring,
    binarySdsCount_pow_two_succ_mul_eq] at htot
  have hp_split : 2 ^ (2 ^ i) * p = 2 ^ (2 ^ i) + (p - 1) * 2 ^ (2 ^ i) := by
    conv_lhs => rw [← Nat.add_sub_of_le hp.pos]
    ring
  omega

/-- Exact natural-number division formula for the number of primitive binary self-dual sequences of
period $2^{i+1} p = 2 \cdot (2^i p)$ generated by $\mathrm{CCR}_{2^i p}$:
$$\mathrm{SD}(2 \cdot (2^i p)) = \frac{2^{2^i p} - 2^{2^i}}{2 \cdot (2^i p)}.$$ -/
theorem binarySdsCount_pow_two_mul_odd_prime_eq_nat (i : ℕ) {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) :
    binarySdsCount (2 * (2 ^ i * p)) =
      (2 ^ (2 ^ i * p) - 2 ^ (2 ^ i)) / (2 * (2 ^ i * p)) := by
  have hpos : 0 < 2 * (2 ^ i * p) := by have := hp.pos; positivity
  rw [← binarySdsCount_pow_two_mul_odd_prime_mul_eq i hp hp2, Nat.mul_div_cancel _ hpos]

/-- Rational division formula for the number of primitive binary self-dual sequences of period
$2^{i+1} p = 2 \cdot (2^i p)$ generated by $\mathrm{CCR}_{2^i p}$:
$$\mathrm{SD}(2 \cdot (2^i p)) = \frac{2^{2^i p} - 2^{2^i}}{2 \cdot (2^i p)}.$$ -/
theorem binarySdsCount_pow_two_mul_odd_prime_eq_rat (i : ℕ) {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) :
    (binarySdsCount (2 * (2 ^ i * p)) : ℚ) =
      ((2 : ℚ) ^ (2 ^ i * p) - (2 : ℚ) ^ (2 ^ i)) / (2 * (2 ^ i * p : ℚ)) := by
  have hle : 2 ^ (2 ^ i) ≤ 2 ^ (2 ^ i * p) :=
    Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ hp.pos)
  have h := congrArg (Nat.cast (R := ℚ)) (binarySdsCount_pow_two_mul_odd_prime_mul_eq i hp hp2)
  rw [Nat.cast_mul, Nat.cast_sub hle] at h; push_cast at h
  exact eq_div_of_mul_eq (by have : (0 : ℚ) < p := Nat.cast_pos.mpr hp.pos; positivity) h

/-! ### 4. Special cases ($i = 1, 2, 3$), $p = 3$ instances, and lift decomposition -/

/-- $\mathrm{SD}(2) = 1$. -/
theorem binarySdsCount_two : binarySdsCount 2 = 1 := binarySdsCount_pow_two_succ 0

/-- $\mathrm{SD}(4) = 1$. -/
theorem binarySdsCount_four : binarySdsCount 4 = 1 := binarySdsCount_pow_two_succ 1

/-- $\mathrm{SD}(8) = 2$. -/
theorem binarySdsCount_eight : binarySdsCount 8 = 2 := binarySdsCount_pow_two_succ 2

/-- $\mathrm{SD}(16) = 16$. -/
theorem binarySdsCount_sixteen : binarySdsCount 16 = 16 := binarySdsCount_pow_two_succ 3

/-- For $n = 2p$ ($i = 1$, $p$ an odd prime), $\mathrm{CCR}_{2p}$ generates
$\mathrm{SD}(4p) = (2^{2p} - 4) / (4p)$ primitive binary self-dual sequences of period $4p$. -/
theorem binarySdsCount_four_mul_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    binarySdsCount (4 * p) = (2 ^ (2 * p) - 4) / (4 * p) := by
  have h := binarySdsCount_pow_two_mul_odd_prime_eq_nat 1 hp hp2
  rw [show 2 * (2 ^ 1 * p) = 4 * p by ring, show 2 ^ 1 * p = 2 * p by ring] at h; exact h

/-- For $n = 4p$ ($i = 2$, $p$ an odd prime), $\mathrm{CCR}_{4p}$ generates
$\mathrm{SD}(8p) = (2^{4p} - 16) / (8p)$ primitive binary self-dual sequences of period $8p$. -/
theorem binarySdsCount_eight_mul_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    binarySdsCount (8 * p) = (2 ^ (4 * p) - 16) / (8 * p) := by
  have h := binarySdsCount_pow_two_mul_odd_prime_eq_nat 2 hp hp2
  rw [show 2 * (2 ^ 2 * p) = 8 * p by ring, show 2 ^ 2 * p = 4 * p by ring] at h; exact h

/-- For $n = 8p$ ($i = 3$, $p$ an odd prime), $\mathrm{CCR}_{8p}$ generates
$\mathrm{SD}(16p) = (2^{8p} - 256) / (16p)$ primitive binary self-dual sequences of period
$16p$. -/
theorem binarySdsCount_sixteen_mul_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    binarySdsCount (16 * p) = (2 ^ (8 * p) - 256) / (16 * p) := by
  have h := binarySdsCount_pow_two_mul_odd_prime_eq_nat 3 hp hp2
  rw [show 2 * (2 ^ 3 * p) = 16 * p by ring, show 2 ^ 3 * p = 8 * p by ring] at h; exact h

/-- For $p = 3$ ($i = 0$, $n = 3$): $\mathrm{SD}(6) = 1$. -/
theorem binarySdsCount_six : binarySdsCount 6 = 1 := by
  simpa using binarySdsCount_pow_two_mul_odd_prime_eq_nat 0 Nat.prime_three (by decide)

/-- For $p = 3$ ($i = 0$, $n = 3$): $Z^*(3) = 2$ sequences generated by $\mathrm{CCR}_3$
(one of period $2$ and one of period $6$). -/
theorem ccrSeqCount_three : ccrSeqCount 3 = 2 := by
  simpa [binarySdsCount_two, binarySdsCount_six] using
    ccrSeqCount_pow_two_mul_odd_prime_eq_add 0 Nat.prime_three (by decide)

/-- For $p = 3$ ($i = 1$, $n = 6$): $\mathrm{SD}(12) = 5$. -/
theorem binarySdsCount_twelve : binarySdsCount 12 = 5 := by
  simpa using binarySdsCount_four_mul_odd_prime Nat.prime_three (by decide)

/-- For $p = 3$ ($i = 1$, $n = 6$): $Z^*(6) = 6$ sequences generated by $\mathrm{CCR}_6$
(one of period $4$ and five of period $12$). -/
theorem ccrSeqCount_six : ccrSeqCount 6 = 6 := by
  simpa [binarySdsCount_four, binarySdsCount_twelve] using
    ccrSeqCount_pow_two_mul_odd_prime_eq_add 1 Nat.prime_three (by decide)

/-- For $p = 3$ ($i = 2$, $n = 12$): $\mathrm{SD}(24) = 170$. -/
theorem binarySdsCount_twentyFour : binarySdsCount 24 = 170 := by
  simpa using binarySdsCount_eight_mul_odd_prime Nat.prime_three (by decide)

/-- For $p = 3$ ($i = 2$, $n = 12$): $Z^*(12) = 172$ sequences generated by $\mathrm{CCR}_{12}$
(two of period $8$ and $170$ of period $24$). -/
theorem ccrSeqCount_twelve : ccrSeqCount 12 = 172 := by
  simpa [binarySdsCount_eight, binarySdsCount_twentyFour] using
    ccrSeqCount_pow_two_mul_odd_prime_eq_add 2 Nat.prime_three (by decide)

end Enumeration

section LiftEnumeration

/-- The number of primitive binary self-dual cyclic sequences of period $2^{i+2} p$ in
$\mathrm{CCR}_{2^{i+1} p}$ whose block difference $\mathbf{\Delta}_{2^i p}$ has period
$2^{i+1}$. -/
noncomputable def periodPowTwoLiftSdsCount (i p : ℕ) : ℕ := by
  classical
  exact Fintype.card
    {q : CcrSequence (2 * (2 ^ i * p)) //
      necklaceSeqPeriod q.1 = 2 * (2 * (2 ^ i * p)) ∧
        necklaceSeqPeriod (necklaceCcrBlockDelta q).1 = 2 * 2 ^ i}

/-- The number of primitive binary self-dual cyclic sequences of period $2^{i+2} p$ in
$\mathrm{CCR}_{2^{i+1} p}$ whose block difference $\mathbf{\Delta}_{2^i p}$ has full period
$2^{i+1} p$. -/
noncomputable def fullPeriodLiftSdsCount (i p : ℕ) : ℕ := by
  classical
  exact Fintype.card
    {q : CcrSequence (2 * (2 ^ i * p)) //
      necklaceSeqPeriod q.1 = 2 * (2 * (2 ^ i * p)) ∧
        necklaceSeqPeriod (necklaceCcrBlockDelta q).1 = 2 * (2 ^ i * p)}

private lemma seqPeriod_eq_or_of_isCcrWord_pow_two_mul_odd_prime {n j p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hn : n = 2 ^ j * p) {s : Fin (2 * n) → ZMod 2}
    (hs : IsCcrWord s) : seqPeriod s = 2 * 2 ^ j ∨ seqPeriod s = 2 * n := by
  subst hn
  have hmem := hs.seqPeriod_mem_divisors_filter_not_dvd (Nat.mul_pos (by positivity) hp.pos)
  rwa [filter_not_dvd_divisors_two_mul_pow_two_mul_odd_prime j hp hp2, Finset.mem_insert,
    Finset.mem_singleton] at hmem

private lemma seqPeriod_ccrBlockDelta_of_seqPeriod_pow_two (i : ℕ) {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) {t : Fin (2 * (2 * (2 ^ i * p))) → ZMod 2}
    (ht : IsCcrWord t) (hper : seqPeriod t = 2 * 2 ^ (i + 1)) :
    seqPeriod (ccrBlockDelta t) = 2 * 2 ^ i := by
  rcases seqPeriod_eq_or_of_isCcrWord_pow_two_mul_odd_prime hp hp2 rfl ht.ccrBlockDelta with h | h
  · exact h
  · exfalso
    have hdvd := seqPeriod_ccrBlockDelta_dvd (Nat.mul_pos (by positivity) hp.pos) ht
    rw [h, hper, show 2 * 2 ^ (i + 1) = 2 ^ (i + 2) by rw [pow_succ' 2 (i + 1)]] at hdvd
    rcases (Nat.dvd_prime Nat.prime_two).mp
        (hp.dvd_of_dvd_pow (dvd_trans ⟨2 * 2 ^ i, by ring⟩ hdvd)) with h1 | h2
    · exact hp.ne_one h1
    · exact hp2 h2

private lemma card_ccrWord_seqPeriod_pow_two {n j p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hn : n = 2 ^ j * p) :
    Nat.card {s : Fin (2 * n) → ZMod 2 // IsCcrWord s ∧ seqPeriod s = 2 * 2 ^ j} =
      2 ^ (2 ^ j) := by
  classical
  subst hn
  have h2n : 0 < 2 * (2 ^ j * p) := Nat.mul_pos (by decide) (Nat.mul_pos (by positivity) hp.pos)
  have hd_pos : 0 < 2 * 2 ^ j := by positivity
  have : NeZero (2 * 2 ^ j) := ⟨hd_pos.ne'⟩
  have : NeZero (2 * (2 ^ j * p)) := ⟨h2n.ne'⟩
  have hd_dvd : 2 * 2 ^ j ∣ 2 * (2 ^ j * p) := ⟨p, by ring⟩
  have hmem : 2 * 2 ^ j ∈ (2 * (2 ^ j * p)).divisors.filter (fun d ↦ ¬ d ∣ 2 ^ j * p) := by
    rw [filter_not_dvd_divisors_two_mul_pow_two_mul_odd_prime j hp hp2]
    exact Finset.mem_insert_self _ _
  have hd_ndvd : ¬ (2 * 2 ^ j ∣ 2 ^ j * p) := (Finset.mem_filter.mp hmem).2
  have hmod : (2 ^ j * p) % (2 * 2 ^ j) = 2 ^ j := by
    simpa using (even_and_mod_eq_half_of_dvd_two_mul_of_not_dvd hd_dvd hd_ndvd).2.2
  have hccr_iff : ∀ u : Fin (2 * 2 ^ j) → ZMod 2,
      IsCcrWord (periodicRepeat (2 * (2 ^ j * p)) u) ↔ IsCcrWord u := fun u ↦ by
    rw [isCcrWord_iff, isCcrWord_iff, shiftE_iterate_periodicRepeat h2n hd_dvd,
      wordCompl_periodicRepeat, (periodicRepeat_injective h2n hd_dvd).eq_iff,
      ← shiftE_iterate_mod (2 ^ j * p) u, hmod]
  let e : {u : Fin (2 * 2 ^ j) → ZMod 2 // IsCcrWord u} ≃
      {s : Fin (2 * (2 ^ j * p)) → ZMod 2 // IsCcrWord s ∧ seqPeriod s = 2 * 2 ^ j} :=
    Equiv.ofBijective
      (fun u ↦ ⟨periodicRepeat (2 * (2 ^ j * p)) u.1, (hccr_iff u.1).mpr u.2, by
        rw [seqPeriod_periodicRepeat h2n hd_dvd]; exact hasFullPeriod_of_isCcrWord_pow_two j u.2⟩)
      ⟨fun _ _ h ↦ Subtype.ext (periodicRepeat_injective h2n hd_dvd (congrArg Subtype.val h)),
       fun ⟨s, hs, hper⟩ ↦ by
         let u : Fin (2 * 2 ^ j) → ZMod 2 :=
           fun k ↦ s ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.le_of_dvd h2n hd_dvd)⟩
         have hrep : periodicRepeat (2 * (2 ^ j * p)) u = s := by
           have hfix : (shiftE^[2 * 2 ^ j]) s = s := by
             rw [← hper]; exact shiftE_iterate_seqPeriod s
           have hmod_s := (shiftE_iterate_eq_self_iff_mod_gcd (2 * 2 ^ j) s).mp hfix
           ext k; rw [periodicRepeat_apply, hmod_s k]; dsimp only [u]
           congr 1; exact Fin.ext (by dsimp; rw [Nat.gcd_eq_right hd_dvd])
         exact ⟨⟨u, (hccr_iff u).mp (hrep.symm ▸ hs)⟩, Subtype.ext hrep⟩⟩
  rw [Nat.card_eq_fintype_card, ← Fintype.card_congr ((ccrExtendEquiv (2 ^ j)).trans e),
    Fintype.card_fun, ZMod.card 2, Fintype.card_fin]

private lemma card_necklace_mk_fiber_of_full_period {N : ℕ} (hN : 0 < N)
    {t : Fin N → ZMod 2} (hper : seqPeriod t = N) :
    Nat.card {u : Fin N → ZMod 2 // Necklace.mk u = Necklace.mk t} = N := by
  classical
  let e : Fin N ≃ {u : Fin N → ZMod 2 // Necklace.mk u = Necklace.mk t} :=
    Equiv.ofBijective
      (fun k ↦ ⟨(shiftE^[k.1]) t, necklace_mk_shiftE_iterate k.1 t⟩)
      ⟨fun a b h ↦ by
         have hmod := (shiftE_iterate_eq_iff_modEq_seqPeriod hN t).mp (congrArg Subtype.val h)
         rw [hper, Nat.ModEq, Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at hmod
         exact Fin.ext hmod,
       fun ⟨u, hu⟩ ↦ by
         obtain ⟨r, hr⟩ := necklace_mk_eq_mk_iff_exists_shiftE.mp hu.symm
         exact ⟨⟨r % N, Nat.mod_lt r hN⟩, Subtype.ext (by dsimp only; rw [shiftE_iterate_mod, hr])⟩⟩
  rw [Nat.card_eq_fintype_card, ← Fintype.card_congr e, Fintype.card_fin]

/-- Multiplicative form of the enumeration of primitive binary self-dual sequences of period
$2^{i+2} p$ lifted from period-$2^{i+1}$ sequences of $\mathrm{CCR}_{2^i p}$:
$$\mathrm{periodPowTwoLiftSdsCount}(i, p) \cdot (2^{i+2} p) = 2^{2^i (p + 1)} - 2^{2^{i+1}}.$$ -/
theorem periodPowTwoLiftSdsCount_mul_eq (i : ℕ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    periodPowTwoLiftSdsCount i p * (2 ^ (i + 2) * p) =
      2 ^ (2 ^ i * (p + 1)) - 2 ^ (2 ^ (i + 1)) := by
  classical
  set n := 2 ^ i * p
  have hn_pos : 0 < n := Nat.mul_pos (by positivity) hp.pos
  have h4n_eq : 2 * (2 * n) = 2 ^ (i + 2) * p := by
    dsimp only [n]; rw [pow_succ' 2 (i + 1), pow_succ' 2 i]; ring
  have h2n_eq : 2 * n = 2 ^ (i + 1) * p := by dsimp only [n]; rw [pow_succ' 2 i]; ring
  let A := {t : Fin (2 * (2 * n)) → ZMod 2 // IsCcrWord t ∧ seqPeriod (ccrBlockDelta t) = 2 * 2 ^ i}
  let A₁ := {t : Fin (2 * (2 * n)) → ZMod 2 //
    IsCcrWord t ∧ seqPeriod t = 2 * (2 * n) ∧ seqPeriod (ccrBlockDelta t) = 2 * 2 ^ i}
  let A₂ := {t : Fin (2 * (2 * n)) → ZMod 2 // IsCcrWord t ∧ seqPeriod t = 2 * 2 ^ (i + 1)}
  have hcardA : Fintype.card A = 2 ^ (2 ^ i * (p + 1)) := by
    let eA : ({s : Fin (2 * n) → ZMod 2 // IsCcrWord s ∧ seqPeriod s = 2 * 2 ^ i} ×
        (Fin n → ZMod 2)) ≃ A :=
      { toFun := fun ⟨⟨s, hs, hper⟩, y⟩ ↦
          ⟨invBlockDeltaCcr y s, isCcrWord_invBlockDeltaCcr y s, by
            rw [ccrBlockDelta_invBlockDeltaCcr y hs]; exact hper⟩
        invFun := fun ⟨t, ht, hper⟩ ↦
          (⟨ccrBlockDelta t, ht.ccrBlockDelta, hper⟩, firstHalf (firstHalf t))
        left_inv := fun ⟨⟨s, hs, _⟩, y⟩ ↦
          Prod.ext (Subtype.ext (ccrBlockDelta_invBlockDeltaCcr y hs))
            (firstHalf_firstHalf_invBlockDeltaCcr y s)
        right_inv := fun ⟨_, ht, _⟩ ↦ Subtype.ext (invBlockDeltaCcr_ccrBlockDelta ht) }
    rw [← Fintype.card_congr eA, Fintype.card_prod, ← Nat.card_eq_fintype_card,
      card_ccrWord_seqPeriod_pow_two hp hp2 rfl, Fintype.card_fun, ZMod.card 2,
      Fintype.card_fin, ← pow_add]
    congr 1; dsimp only [n]; ring
  have hne_per : 2 * 2 ^ (i + 1) ≠ 2 * (2 * n) := by
    have : 2 ^ (i + 1) * 1 < 2 ^ (i + 1) * p := Nat.mul_lt_mul_of_pos_left hp.one_lt (by positivity)
    omega
  have hcardA_split : Fintype.card A₁ + Fintype.card A₂ = Fintype.card A := by
    let ePart : A₁ ⊕ A₂ ≃ A :=
      { toFun := Sum.elim (fun x ↦ ⟨x.1, x.2.1, x.2.2.2⟩)
          (fun x ↦ ⟨x.1, x.2.1, seqPeriod_ccrBlockDelta_of_seqPeriod_pow_two i hp hp2 x.2.1 x.2.2⟩)
        invFun := fun ⟨t, ht, hper⟩ ↦
          if h : seqPeriod t = 2 * (2 * n) then Sum.inl ⟨t, ht, h, hper⟩
          else Sum.inr ⟨t, ht,
            (seqPeriod_eq_or_of_isCcrWord_pow_two_mul_odd_prime hp hp2 h2n_eq ht).resolve_right h⟩
        left_inv := fun x ↦ by
          rcases x with ⟨t, _, h1, _⟩ | ⟨t, _, h1⟩
          · simp [h1]
          · simp [show seqPeriod t ≠ 2 * (2 * n) by rw [h1]; exact hne_per]
        right_inv := fun ⟨t, _, _⟩ ↦ by by_cases h : seqPeriod t = 2 * (2 * n) <;> simp [h] }
    rw [← Fintype.card_sum, Fintype.card_congr ePart]
  have hcardA₁ : Fintype.card A₁ = 2 ^ (2 ^ i * (p + 1)) - 2 ^ (2 ^ (i + 1)) := by
    have hcardA₂ : Fintype.card A₂ = 2 ^ (2 ^ (i + 1)) := by
      rw [← Nat.card_eq_fintype_card]; exact card_ccrWord_seqPeriod_pow_two hp hp2 h2n_eq
    omega
  let Q₁ := {q : CcrSequence (2 * n) //
    necklaceSeqPeriod q.1 = 2 * (2 * n) ∧ necklaceSeqPeriod (necklaceCcrBlockDelta q).1 = 2 * 2 ^ i}
  let π : A₁ → Q₁ := fun ⟨t, ht, h1, h2⟩ ↦
    ⟨⟨Necklace.mk t, ht⟩, h1, by rw [necklaceCcrBlockDelta_mk ht]; exact h2⟩
  have hfib_sum : Fintype.card A₁ = ∑ q : Q₁, (Finset.univ.filter fun t : A₁ ↦ π t = q).card := by
    rw [← Finset.card_univ,
      Finset.card_eq_sum_card_fiberwise (f := π) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  have hfib_card : ∀ q : Q₁, (Finset.univ.filter fun t : A₁ ↦ π t = q).card = 2 * (2 * n) := by
    rintro ⟨⟨q, hq⟩, h1, h2⟩
    obtain ⟨t₀, rfl⟩ := necklace_mk_surjective q
    have ht₀ : IsCcrWord t₀ := hq
    have hper₀ : seqPeriod t₀ = 2 * (2 * n) := h1
    have hfib_eq :
        Fintype.card {t : A₁ // π t = ⟨⟨Necklace.mk t₀, ht₀⟩, h1, h2⟩} =
          Fintype.card {u : Fin (2 * (2 * n)) → ZMod 2 // Necklace.mk u = Necklace.mk t₀} := by
      refine Fintype.card_congr
        { toFun := fun ⟨⟨u, _, _, _⟩, hu⟩ ↦ ⟨u, congrArg (fun x : Q₁ ↦ x.1.1) hu⟩
          invFun := fun ⟨u, hu⟩ ↦
            have hccr_u : IsCcrWord u := by rw [← necklaceIsCcr_mk, hu]; exact ht₀
            have hper_u : seqPeriod u = 2 * (2 * n) := by
              rw [← necklaceSeqPeriod_mk, hu]; exact hper₀
            have hbd_u : seqPeriod (ccrBlockDelta u) = 2 * 2 ^ i := by
              have hceq := congrArg (fun x : CcrSequence (2 * n) ↦
                necklaceSeqPeriod (necklaceCcrBlockDelta x).1)
                (Subtype.ext hu :
                  (⟨Necklace.mk u, hccr_u⟩ : CcrSequence (2 * n)) = ⟨Necklace.mk t₀, ht₀⟩)
              rw [necklaceCcrBlockDelta_mk hccr_u, necklaceSeqPeriod_mk] at hceq
              exact hceq.trans h2
            ⟨⟨u, hccr_u, hper_u, hbd_u⟩, Subtype.ext (Subtype.ext hu)⟩
          left_inv := fun ⟨⟨_, _, _, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [← Fintype.card_subtype, hfib_eq, ← Nat.card_eq_fintype_card,
      card_necklace_mk_fiber_of_full_period (by omega) hper₀]
  rw [Finset.sum_congr rfl fun q _ ↦ hfib_card q, Finset.sum_const, Finset.card_univ,
    smul_eq_mul] at hfib_sum
  have hQ₁ : periodPowTwoLiftSdsCount i p = Fintype.card Q₁ := by
    unfold periodPowTwoLiftSdsCount; exact Fintype.card_congr (Equiv.refl _)
  rw [hQ₁, ← h4n_eq]
  exact hfib_sum.symm.trans hcardA₁

/-- Exact natural-number division formula for the number of period-$2^{i+2} p$ binary self-dual
sequences lifted from period-$2^{i+1}$ sequences of $\mathrm{CCR}_{2^i p}$:
$$\mathrm{periodPowTwoLiftSdsCount}(i, p) = \frac{2^{2^i (p + 1)} - 2^{2^{i+1}}}{2^{i+2} p}.$$ -/
theorem periodPowTwoLiftSdsCount_eq_nat (i : ℕ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    periodPowTwoLiftSdsCount i p =
      (2 ^ (2 ^ i * (p + 1)) - 2 ^ (2 ^ (i + 1))) / (2 ^ (i + 2) * p) := by
  have hpos : 0 < 2 ^ (i + 2) * p := Nat.mul_pos (by positivity) hp.pos
  rw [← periodPowTwoLiftSdsCount_mul_eq i hp hp2, Nat.mul_div_cancel _ hpos]

/-- For every `i : ℕ` and odd prime `p`, the total number $\mathrm{SD}(2^{i+2} p)$ of primitive
binary self-dual sequences of period $2^{i+2} p$ partitions into those lifted from period-$2^{i+1}$
sequences (`periodPowTwoLiftSdsCount i p`) and those lifted from period-$2^{i+1} p$ sequences
(`fullPeriodLiftSdsCount i p`). -/
theorem periodPowTwoLiftSdsCount_add_fullPeriodLiftSdsCount (i : ℕ) {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) :
    periodPowTwoLiftSdsCount i p + fullPeriodLiftSdsCount i p =
      binarySdsCount (2 * (2 ^ (i + 1) * p)) := by
  classical
  set n := 2 ^ i * p
  have hn_pos : 0 < n := Nat.mul_pos (by positivity) hp.pos
  have h2n_eq : 2 * n = 2 ^ (i + 1) * p := by dsimp only [n]; rw [pow_succ' 2 i]; ring
  have hne : 2 * 2 ^ i ≠ 2 * n := by
    have : 2 ^ i * 1 < 2 ^ i * p := Nat.mul_lt_mul_of_pos_left hp.one_lt (by positivity); omega
  have hper_or : ∀ q : CcrSequence (2 * n),
      necklaceSeqPeriod (necklaceCcrBlockDelta q).1 = 2 * 2 ^ i ∨
        necklaceSeqPeriod (necklaceCcrBlockDelta q).1 = 2 * n := fun q ↦ by
    rcases necklaceCcrBlockDelta q with ⟨r, hr⟩
    obtain ⟨s, rfl⟩ := necklace_mk_surjective r
    exact seqPeriod_eq_or_of_isCcrWord_pow_two_mul_odd_prime hp hp2 rfl hr
  let Q₁ := {q : CcrSequence (2 * n) //
    necklaceSeqPeriod q.1 = 2 * (2 * n) ∧ necklaceSeqPeriod (necklaceCcrBlockDelta q).1 = 2 * 2 ^ i}
  let Q₂ := {q : CcrSequence (2 * n) //
    necklaceSeqPeriod q.1 = 2 * (2 * n) ∧ necklaceSeqPeriod (necklaceCcrBlockDelta q).1 = 2 * n}
  let e : Q₁ ⊕ Q₂ ≃ {q : CcrSequence (2 * n) // necklaceSeqPeriod q.1 = 2 * (2 * n)} :=
    { toFun := Sum.elim (fun x ↦ ⟨x.1, x.2.1⟩) (fun x ↦ ⟨x.1, x.2.1⟩)
      invFun := fun ⟨q, hq⟩ ↦
        if h : necklaceSeqPeriod (necklaceCcrBlockDelta q).1 = 2 * 2 ^ i then Sum.inl ⟨q, hq, h⟩
        else Sum.inr ⟨q, hq, (hper_or q).resolve_left h⟩
      left_inv := fun x ↦ by
        rcases x with ⟨q, _, h2⟩ | ⟨q, _, h2⟩
        · simp [h2]
        · simp [show necklaceSeqPeriod (necklaceCcrBlockDelta q).1 ≠ 2 * 2 ^ i by
            rw [h2]; exact hne.symm]
      right_inv := fun ⟨q, _⟩ ↦ by
        by_cases h : necklaceSeqPeriod (necklaceCcrBlockDelta q).1 = 2 * 2 ^ i <;> simp [h] }
  have hndvd : ¬ (2 * (2 * n) ∣ 2 * n) := fun h ↦ by have := Nat.le_of_dvd (by omega) h; omega
  have hfib := Fintype.card_congr
    (primitiveBinarySdsNecklaceEquivCcrFiber (n := 2 * n) (d := 2 * (2 * n))
      (by omega) (dvd_refl _) hndvd)
  have hQ₁ : periodPowTwoLiftSdsCount i p = Fintype.card Q₁ := by
    unfold periodPowTwoLiftSdsCount; exact Fintype.card_congr (Equiv.refl _)
  have hQ₂ : fullPeriodLiftSdsCount i p = Fintype.card Q₂ := by
    unfold fullPeriodLiftSdsCount; exact Fintype.card_congr (Equiv.refl _)
  rw [← binarySdsCount_def] at hfib
  rw [hQ₁, hQ₂, ← h2n_eq, hfib, ← Fintype.card_congr e, Fintype.card_sum]

/-- Multiplicative form of the enumeration of primitive binary self-dual sequences of period
$2^{i+2} p$ lifted from period-$2^{i+1} p$ sequences of $\mathrm{CCR}_{2^i p}$:
$$\mathrm{fullPeriodLiftSdsCount}(i, p) \cdot (2^{i+2} p) = 2^{2^{i+1} p} - 2^{2^i (p + 1)}.$$ -/
theorem fullPeriodLiftSdsCount_mul_eq (i : ℕ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    fullPeriodLiftSdsCount i p * (2 ^ (i + 2) * p) =
      2 ^ (2 ^ (i + 1) * p) - 2 ^ (2 ^ i * (p + 1)) := by
  have hp_ge3 : 3 ≤ p := by have := hp.two_le; omega
  have hpow1 : 2 ^ (2 ^ (i + 1)) ≤ 2 ^ (2 ^ i * (p + 1)) :=
    Nat.pow_le_pow_right (by decide) (by rw [pow_succ]; exact Nat.mul_le_mul_left _ (by omega))
  have hpow2 : 2 ^ (2 ^ i * (p + 1)) ≤ 2 ^ (2 ^ (i + 1) * p) :=
    Nat.pow_le_pow_right (by decide)
      (by rw [pow_succ, mul_assoc]; exact Nat.mul_le_mul_left _ (by omega))
  have htot := binarySdsCount_pow_two_mul_odd_prime_mul_eq (i + 1) hp hp2
  rw [← periodPowTwoLiftSdsCount_add_fullPeriodLiftSdsCount i hp hp2,
    show 2 * (2 ^ (i + 1) * p) = 2 ^ (i + 2) * p by rw [pow_succ' 2 (i + 1), mul_assoc],
    add_mul, periodPowTwoLiftSdsCount_mul_eq i hp hp2] at htot
  omega

/-- Exact natural-number division formula for the number of period-$2^{i+2} p$ binary self-dual
sequences lifted from period-$2^{i+1} p$ sequences of $\mathrm{CCR}_{2^i p}$:
$$\mathrm{fullPeriodLiftSdsCount}(i, p) = \frac{2^{2^{i+1} p} - 2^{2^i (p + 1)}}{2^{i+2} p}.$$ -/
theorem fullPeriodLiftSdsCount_eq_nat (i : ℕ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    fullPeriodLiftSdsCount i p =
      (2 ^ (2 ^ (i + 1) * p) - 2 ^ (2 ^ i * (p + 1))) / (2 ^ (i + 2) * p) := by
  have hpos : 0 < 2 ^ (i + 2) * p := Nat.mul_pos (by positivity) hp.pos
  rw [← fullPeriodLiftSdsCount_mul_eq i hp hp2, Nat.mul_div_cancel _ hpos]

/-- For $i = 1, p = 3$ ($\mathrm{CCR}_6 \to \mathrm{CCR}_{12}$), applying $\mathbf{\Delta}_6^{-1}$
to the single period-$4$ sequence $[0011]$ yields $10$ primitive binary self-dual sequences of
period $24$ (in addition to the $2$ sequences of period $8$), while applying
$\mathbf{\Delta}_6^{-1}$ to the $5$ period-$12$ sequences yields $160$ sequences of period $24$. -/
theorem periodPowTwoLiftSdsCount_one_three :
    periodPowTwoLiftSdsCount 1 3 = 10 ∧ fullPeriodLiftSdsCount 1 3 = 160 := by
  rw [periodPowTwoLiftSdsCount_eq_nat 1 Nat.prime_three (by decide),
    fullPeriodLiftSdsCount_eq_nat 1 Nat.prime_three (by decide)]
  norm_num

/-- Multiplicity $p$ of seed generation: for any odd prime $p$, any $\mathrm{CCR}_{2^i p}$ word
`s` of period $2^{i+1}$, and any full-period $\mathrm{CCR}_{2^{i+1} p}$ lift `t` with
`ccrBlockDelta t = s`, there are exactly `p` seeds `y : Fin (2 ^ i * p) → ZMod 2` with initial bit
`0` (corresponding to words of length $2^i p - 1$) such that
`Necklace.mk (invBlockDeltaCcr y s) = Necklace.mk t`. -/
theorem card_seeds_invBlockDeltaCcr_eq_odd_prime (i : ℕ) {p : ℕ} (hp : p.Prime) (_hp2 : p ≠ 2)
    {s : Fin (2 * (2 ^ i * p)) → ZMod 2} (hs : IsCcrWord s) (hs_per : seqPeriod s = 2 * 2 ^ i)
    {t : Fin (2 * (2 * (2 ^ i * p))) → ZMod 2} (ht : IsCcrWord t)
    (ht_per : seqPeriod t = 2 * (2 * (2 ^ i * p))) (hdt : ccrBlockDelta t = s) :
    Nat.card
      {y : Fin (2 ^ i * p) → ZMod 2 //
        y ⟨0, Nat.mul_pos (by positivity) hp.pos⟩ = 0 ∧
          Necklace.mk (invBlockDeltaCcr y s) = Necklace.mk t} = p := by
  classical
  let n := 2 ^ i * p
  have hn_pos : 0 < n := Nat.mul_pos (by positivity) hp.pos
  have hd_pos : 0 < 2 * 2 ^ i := by positivity
  have h2n_pos : 0 < 2 * n := by omega
  have h4n_pos : 0 < 2 * (2 * n) := by omega
  have h4n_mul : 2 * (2 * n) = (2 * p) * (2 * 2 ^ i) := by dsimp only [n]; ring
  have h2n_mul : 2 * n = p * (2 * 2 ^ i) := by dsimp only [n]; ring
  let f : Fin (2 * p) → (Fin n → ZMod 2) :=
    fun j ↦ firstHalf (firstHalf ((shiftE^[j.1 * (2 * 2 ^ i)]) t))
  have hf_inv : ∀ j : Fin (2 * p), invBlockDeltaCcr (f j) s = (shiftE^[j.1 * (2 * 2 ^ i)]) t := by
    intro j
    have hs_fix : (shiftE^[j.1 * (2 * 2 ^ i)]) s = s := by
      rw [← seqPeriod_dvd_iff h2n_pos s, hs_per]; exact dvd_mul_left _ _
    have hbd : ccrBlockDelta ((shiftE^[j.1 * (2 * 2 ^ i)]) t) = s := by
      rw [ccrBlockDelta_shiftE_iterate _ ht, hdt, hs_fix]
    rw [← hbd]; exact invBlockDeltaCcr_ccrBlockDelta (ht.shiftE_iterate _)
  have hf_inj : Function.Injective f := fun j₁ j₂ h ↦ by
    have heq : (shiftE^[j₁.1 * (2 * 2 ^ i)]) t = (shiftE^[j₂.1 * (2 * 2 ^ i)]) t := by
      rw [← hf_inv j₁, ← hf_inv j₂, h]
    have hmod := (shiftE_iterate_eq_iff_modEq_seqPeriod h4n_pos t).mp heq
    rw [ht_per, Nat.ModEq,
      Nat.mod_eq_of_lt (by rw [h4n_mul]; exact Nat.mul_lt_mul_of_pos_right j₁.2 hd_pos),
      Nat.mod_eq_of_lt (by rw [h4n_mul]; exact Nat.mul_lt_mul_of_pos_right j₂.2 hd_pos)] at hmod
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hd_pos hmod)
  have hf_compl : ∀ j : Fin p,
      f ⟨j.1 + p, by omega⟩ ⟨0, hn_pos⟩ = f ⟨j.1, by omega⟩ ⟨0, hn_pos⟩ + 1 := fun j ↦ by
    have hshift : (shiftE^[(j.1 + p) * (2 * 2 ^ i)]) t =
        wordCompl ((shiftE^[j.1 * (2 * 2 ^ i)]) t) := by
      rw [add_mul, ← h2n_mul, Function.iterate_add_apply, ht, shiftE_iterate_wordCompl]
    dsimp only [f]
    rw [hshift, firstHalf_apply, firstHalf_apply, firstHalf_apply, firstHalf_apply, wordCompl_apply]
  have hf_surj : ∀ y : Fin n → ZMod 2,
      Necklace.mk (invBlockDeltaCcr y s) = Necklace.mk t → ∃ j : Fin (2 * p), f j = y := by
    intro y hy
    obtain ⟨k, hk⟩ := necklace_mk_eq_mk_iff_exists_shiftE.mp hy.symm
    have hsdvd : 2 * 2 ^ i ∣ k := by
      rw [← hs_per, seqPeriod_dvd_iff h2n_pos s, ← hdt, ← ccrBlockDelta_shiftE_iterate k ht, hk,
        ccrBlockDelta_invBlockDeltaCcr y hs, hdt]
    have hmod_dvd : 2 * 2 ^ i ∣ k % (2 * (2 * n)) :=
      (Nat.dvd_mod_iff (by rw [h4n_mul]; exact dvd_mul_left _ _)).mpr hsdvd
    obtain ⟨q, hq⟩ := hmod_dvd
    have hq_lt : q < 2 * p := by
      have hlt := Nat.mod_lt k h4n_pos
      rw [hq, h4n_mul, mul_comm (2 * 2 ^ i) q] at hlt; exact Nat.lt_of_mul_lt_mul_right hlt
    refine ⟨⟨q, hq_lt⟩, ?_⟩
    dsimp only [f]
    rw [mul_comm q, ← hq, shiftE_iterate_mod, hk, firstHalf_firstHalf_invBlockDeltaCcr]
  have hzmod : ∀ b : ZMod 2, b ≠ 0 → b + 1 = 0 := fun b hb ↦ by
    fin_cases b <;> first | exact (hb rfl).elim | rfl
  let g : Fin p → {y : Fin n → ZMod 2 //
      y ⟨0, hn_pos⟩ = 0 ∧ Necklace.mk (invBlockDeltaCcr y s) = Necklace.mk t} := fun j ↦
    if h0 : f ⟨j.1, by omega⟩ ⟨0, hn_pos⟩ = 0 then
      ⟨f ⟨j.1, by omega⟩, h0, by rw [hf_inv]; exact necklace_mk_shiftE_iterate _ t⟩
    else
      ⟨f ⟨j.1 + p, by omega⟩, by rw [hf_compl j]; exact hzmod _ h0,
       by rw [hf_inv]; exact necklace_mk_shiftE_iterate _ t⟩
  have hg_bij : Function.Bijective g := by
    refine ⟨fun j₁ j₂ h ↦ ?_, fun ⟨y, hy0, hymk⟩ ↦ ?_⟩
    · have hval := congrArg Subtype.val h; dsimp only [g] at hval
      split_ifs at hval with h₁ h₂ h₂ <;>
        (have hv := congrArg Fin.val (hf_inj hval); dsimp at hv; exact Fin.ext (by omega))
    · obtain ⟨r, rfl⟩ := hf_surj y hymk
      by_cases hr : r.1 < p
      · have hr_eq : (⟨r.1, by omega⟩ : Fin (2 * p)) = r := Fin.ext rfl
        have h0 : f ⟨r.1, by omega⟩ ⟨0, hn_pos⟩ = 0 := by rwa [hr_eq]
        exact ⟨⟨r.1, hr⟩, Subtype.ext (by dsimp only [g]; simp only [h0, ↓reduceDIte, hr_eq])⟩
      · let j : Fin p := ⟨r.1 - p, by omega⟩
        have hjp : (⟨j.1 + p, by omega⟩ : Fin (2 * p)) = r := Fin.ext (by dsimp [j]; omega)
        have hne0 : f ⟨j.1, by omega⟩ ⟨0, hn_pos⟩ ≠ 0 := fun h0 ↦ by
          have hc := hf_compl j; rw [hjp, hy0, h0, zero_add] at hc; exact zero_ne_one hc
        exact ⟨j, Subtype.ext (by dsimp only [g]; simp only [hne0, ↓reduceDIte, hjp])⟩
  rw [Nat.card_eq_fintype_card, ← Fintype.card_congr (Equiv.ofBijective g hg_bij), Fintype.card_fin]

end LiftEnumeration

section ExampleOne

private lemma seqPeriod_eq_of_isPeriodicWith {k d : ℕ} (hk : 0 < k) {s : Fin k → ZMod 2}
    (hd : IsPeriodicWith s d) (hmin : ∀ m ∈ Finset.Ico 1 d, ¬ IsPeriodicWith s m) :
    seqPeriod s = d := by
  have hle := seqPeriod_min s hd
  by_contra hne
  exact hmin (seqPeriod s) (Finset.mem_Ico.mpr ⟨seqPeriod_pos hk s, by omega⟩)
    (isPeriodicWith_seqPeriod hk s)

private lemma necklace_mk_ne_of_forall_fin {k : ℕ} (hk : 0 < k) {u v : Fin k → ZMod 2}
    (h : ∀ r : Fin k, (shiftE^[r.1]) u ≠ v) : Necklace.mk u ≠ Necklace.mk v := by
  intro hmk
  obtain ⟨r, hr⟩ := necklace_mk_eq_mk_iff_exists_shiftE.mp hmk
  exact h ⟨r % k, Nat.mod_lt r hk⟩ (by rw [shiftE_iterate_mod, hr])

/-- Explicit sequences for $p = 3$ ($\mathrm{CCR}_3 \to \mathrm{CCR}_6 \to \mathrm{CCR}_{12}$):
1. `s₁ = [000111]` (period $6$) and `s₂ = [010101]` (period $2$) are two necklace-distinct
   $\mathrm{CCR}_3$ words.
2. Applying $\mathbf{\Delta}_3^{-1}$ to `s₁` with seeds `000, 001, 010, 011` yields the four
   pairwise necklace-distinct period-$12$ $\mathrm{CCR}_6$ sequences `[000 000 111 111]`,
   `[001 001 110 110]`, `[010 010 101 101]`, `[011 011 100 100]`.
3. Applying $\mathbf{\Delta}_3^{-1}$ to `s₂` yields the period-$12$ sequence `[000 010 111 101]`
   (seed `000`, necklace-distinct from the four lifts of `s₁`) and the period-$4$ sequence `[0011]`
   (as the length-$12$ word `[001100110011]`, from seed `011`).
4. Applying $\mathbf{\Delta}_6^{-1}$ to `[001100110011]` yields the two necklace-distinct
   period-$8$ $\mathrm{CCR}_{12}$ sequences `[00001111]` and `[00101101]` (repeated to length
   $24$). -/
theorem example1_p3_explicit_lifts :
    let s₁ : Fin 6 → ZMod 2 := ![0, 0, 0, 1, 1, 1]
    let s₂ : Fin 6 → ZMod 2 := ![0, 1, 0, 1, 0, 1]
    let w₀ : Fin 12 → ZMod 2 := ![0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1]
    let w₁ : Fin 12 → ZMod 2 := ![0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 0]
    let w₂ : Fin 12 → ZMod 2 := ![0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1]
    let w₃ : Fin 12 → ZMod 2 := ![0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 0, 0]
    let w₄ : Fin 12 → ZMod 2 := ![0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 0, 1]
    let w₅ : Fin 12 → ZMod 2 := ![0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1]
    let u₁ : Fin 24 → ZMod 2 := periodicRepeat 24 (![0, 0, 0, 0, 1, 1, 1, 1] : Fin 8 → ZMod 2)
    let u₂ : Fin 24 → ZMod 2 := periodicRepeat 24 (![0, 0, 1, 0, 1, 1, 0, 1] : Fin 8 → ZMod 2)
    (IsCcrWord (n := 3) s₁ ∧ seqPeriod s₁ = 6 ∧
      IsCcrWord (n := 3) s₂ ∧ seqPeriod s₂ = 2 ∧ Necklace.mk s₁ ≠ Necklace.mk s₂) ∧
    (invBlockDeltaCcr (n := 3) ![0, 0, 0] s₁ = w₀ ∧
      invBlockDeltaCcr (n := 3) ![0, 0, 1] s₁ = w₁ ∧
      invBlockDeltaCcr (n := 3) ![0, 1, 0] s₁ = w₂ ∧
      invBlockDeltaCcr (n := 3) ![0, 1, 1] s₁ = w₃ ∧
      seqPeriod w₀ = 12 ∧ seqPeriod w₁ = 12 ∧ seqPeriod w₂ = 12 ∧ seqPeriod w₃ = 12 ∧
      Necklace.mk w₀ ≠ Necklace.mk w₁ ∧ Necklace.mk w₀ ≠ Necklace.mk w₂ ∧
      Necklace.mk w₀ ≠ Necklace.mk w₃ ∧ Necklace.mk w₁ ≠ Necklace.mk w₂ ∧
      Necklace.mk w₁ ≠ Necklace.mk w₃ ∧ Necklace.mk w₂ ≠ Necklace.mk w₃) ∧
    (invBlockDeltaCcr (n := 3) ![0, 0, 0] s₂ = w₄ ∧ seqPeriod w₄ = 12 ∧
      Necklace.mk w₄ ≠ Necklace.mk w₀ ∧ Necklace.mk w₄ ≠ Necklace.mk w₁ ∧
      Necklace.mk w₄ ≠ Necklace.mk w₂ ∧ Necklace.mk w₄ ≠ Necklace.mk w₃ ∧
      Necklace.mk (invBlockDeltaCcr (n := 3) ![0, 1, 1] s₂) = Necklace.mk w₅ ∧
      seqPeriod w₅ = 4) ∧
    (Necklace.mk (invBlockDeltaCcr (n := 6) ![0, 0, 1, 1, 1, 1] w₅) = Necklace.mk u₁ ∧
      Necklace.mk (invBlockDeltaCcr (n := 6) ![0, 1, 1, 0, 1, 0] w₅) = Necklace.mk u₂ ∧
      seqPeriod u₁ = 8 ∧ seqPeriod u₂ = 8 ∧ Necklace.mk u₁ ≠ Necklace.mk u₂) := by
  dsimp only
  repeat' constructor
  all_goals first
    | exact seqPeriod_eq_of_isPeriodicWith (by decide) (by decide) (by decide)
    | exact necklace_mk_ne_of_forall_fin (by decide) (by decide)
    | exact necklace_mk_eq_mk_iff_exists_shiftE.mpr ⟨3, by decide⟩
    | exact necklace_mk_eq_mk_iff_exists_shiftE.mpr ⟨6, by decide⟩
    | exact necklace_mk_eq_mk_iff_exists_shiftE.mpr ⟨5, by decide⟩
    | decide

end ExampleOne

end Papers.arxiv_2512_09655
