module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gyanendra K. Verma, Nupur Patanker, Abhay
   Kumar Singh, "Code size constraints in b-symbol read channels: A bound analysis",
   arXiv:2504.10088, https://arxiv.org/abs/2504.10088. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_10088.Preliminaries

import PaperLib.InformationTheory.Coding.BSymbolBounds

/-!
# Recurrence Relation for $b$-Symbol Code Size (`arXiv:2504.10088`, §3)

Formalization of Section 3 (`\label{boundoncode}`, lines 349–541) of Verma, Patanker, and Singh,
*Code Size Constraints in $b$-symbol Read Channels: A Bound Analysis* (`arXiv:2504.10088`), built on
`Papers.«arxiv-2504.10088».Preliminaries` and `PaperLib.InformationTheory.Coding.BSymbolBounds`:

1. **Three-block boundary inequality (`\label{3b-1}`)**: the exact `(b - 1)`-tuple cyclic boundary
   blocks `threeBlockB₁`, `threeBlockB₂`, `threeBlockB₃` on `z : Fin n → F` and the inequality
   `hammingNorm B₁ + hammingNorm B₂ ≤ hammingNorm B₃ + (b - 1)` (in both `ℕ` and `ℤ` forms) when
   `z` vanishes on the prefix `{i : Fin n | i.1 < l}`, derived via
   `TauCeti.bSymbol_threeBlock_ineq`.
2. **Four-block boundary inequality (`\label{lemmab-1}`)**: the exact `(b - 1)`-tuple cyclic
   boundary blocks `fourBlockA₁`, `fourBlockA₂`, `fourBlockA₃`, `fourBlockA₄` on `z : Fin n → F`
   and the general inequality
   `hammingNorm A₁ + hammingNorm A₂ ≤ hammingNorm A₃ + hammingNorm A₄ + (b - 1)` (in both `ℕ`
   and `ℤ` forms), derived via `TauCeti.bSymbol_fourBlock_ineq`.
3. **Recurrence relation (`\label{abnqd}`) and `b = 2` Chen–Liu specialization**: `thm_abnqd` and
   its division-free form `thm_abnqd_mul`, together with `cor_abnqd_two` at `b = 2`, derived from
   `TauCeti.maxBSymbolCodeCard_recurrence_le` and `TauCeti.maxBSymbolCodeCard_recurrence_mul_le`.
4. **Worked example and Erratum 6 disproofs**: `example_recurrence_three_two_eleven_ten`
   verifying `A_3(11, 10, 2) ≤ 2 * A_3(10, 8, 2)`, `B_3(11, 4) = 23`, and the sphere-packing
   bound `A_3(11, 10, 2) ≤ 2^11 / 23 ≤ 89`; and explicit binary linear code counterexamples
   `erratum_ex35_A_3_10_8_2_ge_32` (`[10, 5]_2` code with `d_3 ≥ 8`, showing `A_3(10, 8, 2) ≥ 32 ≠
   23`) and `erratum_ex35_A_3_11_10_2_ge_16` (`[11, 4]_2` code with `d_3 ≥ 10`, showing
   `A_3(11, 10, 2) ≥ 16 ≠ 12`).

## Main declarations

* `Papers.arxiv_2504_10088.threeBlockB₁`, `threeBlockB₁_def`, `threeBlockB₁_apply`,
  `Papers.arxiv_2504_10088.threeBlockB₂`, `threeBlockB₂_def`, `threeBlockB₂_apply`,
  `Papers.arxiv_2504_10088.threeBlockB₃`, `threeBlockB₃_def`, `threeBlockB₃_apply`,
  `Papers.arxiv_2504_10088.lemma_three_block_ineq_nat`,
  `Papers.arxiv_2504_10088.lemma_three_block_ineq`.
* `Papers.arxiv_2504_10088.fourBlockA₁`, `fourBlockA₁_def`, `fourBlockA₁_apply`,
  `Papers.arxiv_2504_10088.fourBlockA₂`, `fourBlockA₂_def`, `fourBlockA₂_apply`,
  `Papers.arxiv_2504_10088.fourBlockA₃`, `fourBlockA₃_def`, `fourBlockA₃_apply`,
  `Papers.arxiv_2504_10088.fourBlockA₄`, `fourBlockA₄_def`, `fourBlockA₄_apply`,
  `Papers.arxiv_2504_10088.fourBlockA₁_eq_threeBlockB₁`,
  `Papers.arxiv_2504_10088.fourBlockA₂_eq_threeBlockB₂`,
  `Papers.arxiv_2504_10088.fourBlockA₄_eq_threeBlockB₃`,
  `Papers.arxiv_2504_10088.lemma_four_block_ineq_nat`,
  `Papers.arxiv_2504_10088.lemma_four_block_ineq`.
* `Papers.arxiv_2504_10088.thm_abnqd_mul`, `Papers.arxiv_2504_10088.thm_abnqd`,
  `Papers.arxiv_2504_10088.cor_abnqd_two`.
* `Papers.arxiv_2504_10088.example_recurrence_three_two_eleven_ten`,
  `Papers.arxiv_2504_10088.erratum_ex35_linearCode_ten_five`,
  `Papers.arxiv_2504_10088.erratum_ex35_A_3_10_8_2_ge_32`,
  `Papers.arxiv_2504_10088.erratum_ex35_linearCode_eleven_four`,
  `Papers.arxiv_2504_10088.erratum_ex35_A_3_11_10_2_ge_16`.

## Source correspondence

`Nupur_trial.tex` (Section 3, `\label{boundoncode}`, lines 349–541):
* Lines 351–367 (Lemma `\label{3b-1}`): `threeBlockB₁`, `threeBlockB₂`, `threeBlockB₃`,
  `lemma_three_block_ineq_nat`, `lemma_three_block_ineq`.
* Lines 369–419 (Lemma `\label{lemmab-1}`): `fourBlockA₁`, `fourBlockA₂`, `fourBlockA₃`,
  `fourBlockA₄`, `lemma_four_block_ineq_nat`, `lemma_four_block_ineq`.
* Lines 425–527 (Theorem `\label{abnqd}`): `thm_abnqd_mul`, `thm_abnqd` (strictly generalizing
  `\label{abnqd}` by omitting the redundant `2 ≤ d` implied by `2 ≤ b ≤ d - 2 * r` and the unused
  `d ≤ n`, `r ≤ m` hypotheses).
* Lines 529–534 (Corollary at `b = 2`): `cor_abnqd_two` (likewise omitting redundant/unused
  `2 ≤ d`, `d ≤ n`, `r ≤ m`).
* Lines 535–541 (Example): `example_recurrence_three_two_eleven_ten`,
  `erratum_ex35_linearCode_ten_five`, `erratum_ex35_A_3_10_8_2_ge_32`,
  `erratum_ex35_linearCode_eleven_four`, `erratum_ex35_A_3_11_10_2_ge_16`.

-/

@[expose] public section

namespace Papers.arxiv_2504_10088

open TauCeti

/-! ### 1. Boundary block definitions and three-block / four-block inequalities -/

section BoundaryBlocks

/-- First `(b - 1)`-tuple cyclic boundary block `B₁` on `z : Fin n → F`: for `t : Fin (b - 1)` and
`s : Fin b`, `B₁ t s = z ((l - b + 1 + t + s) mod n)`. -/
def threeBlockB₁ {F : Type*} (b : ℕ) {n : ℕ} (hn : 0 < n) (l : ℕ) (z : Fin n → F) :
    Fin (b - 1) → Fin b → F :=
  fun t s ↦ z ⟨(l - b + 1 + t.1 + s.1) % n, Nat.mod_lt _ hn⟩

/-- Definitional expansion of `threeBlockB₁`. -/
theorem threeBlockB₁_def {F : Type*} (b : ℕ) {n : ℕ} (hn : 0 < n) (l : ℕ) (z : Fin n → F) :
    threeBlockB₁ b hn l z = fun t s ↦ z ⟨(l - b + 1 + t.1 + s.1) % n, Nat.mod_lt _ hn⟩ := rfl

/-- Coordinate evaluation of `threeBlockB₁`. -/
@[simp, grind =]
theorem threeBlockB₁_apply {F : Type*} (b : ℕ) {n : ℕ} (hn : 0 < n) (l : ℕ) (z : Fin n → F)
    (t : Fin (b - 1)) (s : Fin b) :
    threeBlockB₁ b hn l z t s = z ⟨(l - b + 1 + t.1 + s.1) % n, Nat.mod_lt _ hn⟩ := rfl

/-- Second `(b - 1)`-tuple cyclic boundary block `B₂` on `z : Fin n → F`: for `t : Fin (b - 1)`
and `s : Fin b`, `B₂ t s = z ((n - b + 1 + t + s) mod n)`. -/
def threeBlockB₂ {F : Type*} (b : ℕ) {n : ℕ} (hn : 0 < n) (z : Fin n → F) :
    Fin (b - 1) → Fin b → F :=
  fun t s ↦ z ⟨(n - b + 1 + t.1 + s.1) % n, Nat.mod_lt _ hn⟩

/-- Definitional expansion of `threeBlockB₂`. -/
theorem threeBlockB₂_def {F : Type*} (b : ℕ) {n : ℕ} (hn : 0 < n) (z : Fin n → F) :
    threeBlockB₂ b hn z = fun t s ↦ z ⟨(n - b + 1 + t.1 + s.1) % n, Nat.mod_lt _ hn⟩ := rfl

/-- Coordinate evaluation of `threeBlockB₂`. -/
@[simp, grind =]
theorem threeBlockB₂_apply {F : Type*} (b : ℕ) {n : ℕ} (hn : 0 < n) (z : Fin n → F)
    (t : Fin (b - 1)) (s : Fin b) :
    threeBlockB₂ b hn z t s = z ⟨(n - b + 1 + t.1 + s.1) % n, Nat.mod_lt _ hn⟩ := rfl

/-- Third `(b - 1)`-tuple cyclic boundary block `B₃` on `z : Fin n → F`, joining the `b - 1 - t`
entries `(z_{n-b+1+t}, ..., z_{n-1})` with the `t + 1` entries `(z_l, ..., z_{l+t})` mod `n`. -/
def threeBlockB₃ {F : Type*} (b : ℕ) {n : ℕ} (hn : 0 < n) (l : ℕ) (z : Fin n → F) :
    Fin (b - 1) → Fin b → F :=
  fun t s ↦
    if t.1 + s.1 < b - 1 then
      z ⟨(n - b + 1 + t.1 + s.1) % n, Nat.mod_lt _ hn⟩
    else
      z ⟨(l + (t.1 + s.1 - (b - 1))) % n, Nat.mod_lt _ hn⟩

/-- Definitional expansion of `threeBlockB₃`. -/
theorem threeBlockB₃_def {F : Type*} (b : ℕ) {n : ℕ} (hn : 0 < n) (l : ℕ) (z : Fin n → F) :
    threeBlockB₃ b hn l z = fun t s ↦
      if t.1 + s.1 < b - 1 then
        z ⟨(n - b + 1 + t.1 + s.1) % n, Nat.mod_lt _ hn⟩
      else
        z ⟨(l + (t.1 + s.1 - (b - 1))) % n, Nat.mod_lt _ hn⟩ := rfl

/-- Coordinate evaluation of `threeBlockB₃`. -/
@[simp, grind =]
theorem threeBlockB₃_apply {F : Type*} (b : ℕ) {n : ℕ} (hn : 0 < n) (l : ℕ) (z : Fin n → F)
    (t : Fin (b - 1)) (s : Fin b) :
    threeBlockB₃ b hn l z t s =
      if t.1 + s.1 < b - 1 then
        z ⟨(n - b + 1 + t.1 + s.1) % n, Nat.mod_lt _ hn⟩
      else
        z ⟨(l + (t.1 + s.1 - (b - 1))) % n, Nat.mod_lt _ hn⟩ := rfl

/-- First `(b - 1)`-tuple boundary block `A₁` for the four-block inequality (`A₁ = B₁`). -/
def fourBlockA₁ {F : Type*} (b : ℕ) {n : ℕ} (hn : 0 < n) (l : ℕ) (z : Fin n → F) :
    Fin (b - 1) → Fin b → F :=
  fun t s ↦ z ⟨(l - b + 1 + t.1 + s.1) % n, Nat.mod_lt _ hn⟩

/-- Definitional expansion of `fourBlockA₁`. -/
theorem fourBlockA₁_def {F : Type*} (b : ℕ) {n : ℕ} (hn : 0 < n) (l : ℕ) (z : Fin n → F) :
    fourBlockA₁ b hn l z = fun t s ↦ z ⟨(l - b + 1 + t.1 + s.1) % n, Nat.mod_lt _ hn⟩ := rfl

/-- Coordinate evaluation of `fourBlockA₁`. -/
@[simp, grind =]
theorem fourBlockA₁_apply {F : Type*} (b : ℕ) {n : ℕ} (hn : 0 < n) (l : ℕ) (z : Fin n → F)
    (t : Fin (b - 1)) (s : Fin b) :
    fourBlockA₁ b hn l z t s = z ⟨(l - b + 1 + t.1 + s.1) % n, Nat.mod_lt _ hn⟩ := rfl

/-- Second `(b - 1)`-tuple boundary block `A₂` for the four-block inequality (`A₂ = B₂`). -/
def fourBlockA₂ {F : Type*} (b : ℕ) {n : ℕ} (hn : 0 < n) (z : Fin n → F) :
    Fin (b - 1) → Fin b → F :=
  fun t s ↦ z ⟨(n - b + 1 + t.1 + s.1) % n, Nat.mod_lt _ hn⟩

/-- Definitional expansion of `fourBlockA₂`. -/
theorem fourBlockA₂_def {F : Type*} (b : ℕ) {n : ℕ} (hn : 0 < n) (z : Fin n → F) :
    fourBlockA₂ b hn z = fun t s ↦ z ⟨(n - b + 1 + t.1 + s.1) % n, Nat.mod_lt _ hn⟩ := rfl

/-- Coordinate evaluation of `fourBlockA₂`. -/
@[simp, grind =]
theorem fourBlockA₂_apply {F : Type*} (b : ℕ) {n : ℕ} (hn : 0 < n) (z : Fin n → F)
    (t : Fin (b - 1)) (s : Fin b) :
    fourBlockA₂ b hn z t s = z ⟨(n - b + 1 + t.1 + s.1) % n, Nat.mod_lt _ hn⟩ := rfl

/-- Third `(b - 1)`-tuple boundary block `A₃` for the four-block inequality, joining the
`b - 1 - t` entries `(z_{l-b+1+t}, ..., z_{l-1})` with the `t + 1` entries `(z_0, ..., z_t)` mod
`n`. -/
def fourBlockA₃ {F : Type*} (b : ℕ) {n : ℕ} (hn : 0 < n) (l : ℕ) (z : Fin n → F) :
    Fin (b - 1) → Fin b → F :=
  fun t s ↦
    if t.1 + s.1 < b - 1 then
      z ⟨(l - b + 1 + t.1 + s.1) % n, Nat.mod_lt _ hn⟩
    else
      z ⟨(t.1 + s.1 - (b - 1)) % n, Nat.mod_lt _ hn⟩

/-- Definitional expansion of `fourBlockA₃`. -/
theorem fourBlockA₃_def {F : Type*} (b : ℕ) {n : ℕ} (hn : 0 < n) (l : ℕ) (z : Fin n → F) :
    fourBlockA₃ b hn l z = fun t s ↦
      if t.1 + s.1 < b - 1 then
        z ⟨(l - b + 1 + t.1 + s.1) % n, Nat.mod_lt _ hn⟩
      else
        z ⟨(t.1 + s.1 - (b - 1)) % n, Nat.mod_lt _ hn⟩ := rfl

/-- Coordinate evaluation of `fourBlockA₃`. -/
@[simp, grind =]
theorem fourBlockA₃_apply {F : Type*} (b : ℕ) {n : ℕ} (hn : 0 < n) (l : ℕ) (z : Fin n → F)
    (t : Fin (b - 1)) (s : Fin b) :
    fourBlockA₃ b hn l z t s =
      if t.1 + s.1 < b - 1 then
        z ⟨(l - b + 1 + t.1 + s.1) % n, Nat.mod_lt _ hn⟩
      else
        z ⟨(t.1 + s.1 - (b - 1)) % n, Nat.mod_lt _ hn⟩ := rfl

/-- Fourth `(b - 1)`-tuple boundary block `A₄` for the four-block inequality (`A₄ = B₃`). -/
def fourBlockA₄ {F : Type*} (b : ℕ) {n : ℕ} (hn : 0 < n) (l : ℕ) (z : Fin n → F) :
    Fin (b - 1) → Fin b → F :=
  fun t s ↦
    if t.1 + s.1 < b - 1 then
      z ⟨(n - b + 1 + t.1 + s.1) % n, Nat.mod_lt _ hn⟩
    else
      z ⟨(l + (t.1 + s.1 - (b - 1))) % n, Nat.mod_lt _ hn⟩

/-- Definitional expansion of `fourBlockA₄`. -/
theorem fourBlockA₄_def {F : Type*} (b : ℕ) {n : ℕ} (hn : 0 < n) (l : ℕ) (z : Fin n → F) :
    fourBlockA₄ b hn l z = fun t s ↦
      if t.1 + s.1 < b - 1 then
        z ⟨(n - b + 1 + t.1 + s.1) % n, Nat.mod_lt _ hn⟩
      else
        z ⟨(l + (t.1 + s.1 - (b - 1))) % n, Nat.mod_lt _ hn⟩ := rfl

/-- Coordinate evaluation of `fourBlockA₄`. -/
@[simp, grind =]
theorem fourBlockA₄_apply {F : Type*} (b : ℕ) {n : ℕ} (hn : 0 < n) (l : ℕ) (z : Fin n → F)
    (t : Fin (b - 1)) (s : Fin b) :
    fourBlockA₄ b hn l z t s =
      if t.1 + s.1 < b - 1 then
        z ⟨(n - b + 1 + t.1 + s.1) % n, Nat.mod_lt _ hn⟩
      else
        z ⟨(l + (t.1 + s.1 - (b - 1))) % n, Nat.mod_lt _ hn⟩ := rfl

/-- Identification `fourBlockA₁ = threeBlockB₁`. -/
theorem fourBlockA₁_eq_threeBlockB₁ {F : Type*} (b : ℕ) {n : ℕ} (hn : 0 < n) (l : ℕ)
    (z : Fin n → F) :
    fourBlockA₁ b hn l z = threeBlockB₁ b hn l z := rfl

/-- Identification `fourBlockA₂ = threeBlockB₂`. -/
theorem fourBlockA₂_eq_threeBlockB₂ {F : Type*} (b : ℕ) {n : ℕ} (hn : 0 < n) (z : Fin n → F) :
    fourBlockA₂ b hn z = threeBlockB₂ b hn z := rfl

/-- Identification `fourBlockA₄ = threeBlockB₃`. -/
theorem fourBlockA₄_eq_threeBlockB₃ {F : Type*} (b : ℕ) {n : ℕ} (hn : 0 < n) (l : ℕ)
    (z : Fin n → F) :
    fourBlockA₄ b hn l z = threeBlockB₃ b hn l z := rfl

private def joinCrossTuples {F : Type*} (b : ℕ) (u v : Fin (b - 1) → F) :
    Fin (b - 1) → Fin b → F :=
  fun t s ↦
    if h : t.1 + s.1 < b - 1 then
      u ⟨t.1 + s.1, h⟩
    else
      v ⟨t.1 + s.1 - (b - 1), by have := t.2; have := s.2; omega⟩

private lemma hammingNorm_joinCrossTuples {F : Type*} [Zero F] [DecidableEq F]
    {b : ℕ} (u v : Fin (b - 1) → F) :
    hammingNorm (joinCrossTuples b u v) = bSymbolCrossWindowWeight u v := by
  rw [bSymbolCrossWindowWeight_def, hammingNorm]
  congr 1
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  constructor
  · intro hne
    obtain ⟨s, hs⟩ := Function.ne_iff.mp hne
    dsimp only [joinCrossTuples, Pi.zero_apply] at hs
    split_ifs at hs with hlt
    · exact Or.inl ⟨⟨t.1 + s.1, hlt⟩, Nat.le_add_right _ _, hs⟩
    · have := s.2
      exact Or.inr ⟨⟨t.1 + s.1 - (b - 1), by have := t.2; omega⟩, by dsimp; omega, hs⟩
  · rintro (⟨i, hti, hui⟩ | ⟨j, hjt, hvj⟩) hzero
    · have hs := congrFun hzero ⟨i.1 - t.1, by have := i.2; omega⟩
      dsimp only [joinCrossTuples, Pi.zero_apply] at hs
      split_ifs at hs with hlt
      · have hidx : (⟨t.1 + (i.1 - t.1), hlt⟩ : Fin (b - 1)) = i :=
          Fin.ext (by dsimp; omega)
        rw [hidx] at hs
        exact hui hs
      · have := i.2
        omega
    · have hs := congrFun hzero ⟨(b - 1) - t.1 + j.1, by have := t.2; omega⟩
      dsimp only [joinCrossTuples, Pi.zero_apply] at hs
      split_ifs at hs with hlt
      · have := t.2
        omega
      · have hidx : (⟨t.1 + ((b - 1) - t.1 + j.1) - (b - 1),
            by have := t.2; have := j.2; omega⟩ : Fin (b - 1)) = j :=
          Fin.ext (by dsimp; have := t.2; omega)
        rw [hidx] at hs
        exact hvj hs

private lemma threeBlockB₁_eq_joinCrossTuples {F : Type*} {b n l : ℕ} (hb : 2 ≤ b)
    (hbl : b ≤ l) (hln : l ≤ n) (hn : 0 < n) (z : Fin n → F) :
    let uL : Fin (b - 1) → F := fun i ↦ z ⟨l - (b - 1) + i.1, by have := i.2; omega⟩
    let uR : Fin (b - 1) → F := fun j ↦ z ⟨(l + j.1) % n, Nat.mod_lt _ hn⟩
    threeBlockB₁ b hn l z = joinCrossTuples b uL uR := by
  intro uL uR
  ext t s
  rw [threeBlockB₁_apply]
  dsimp only [joinCrossTuples]
  split_ifs with hlt
  · refine congrArg z (Fin.ext ?_)
    dsimp only
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · refine congrArg z (Fin.ext ?_)
    dsimp only
    rw [show l - b + 1 + t.1 + s.1 = l + (t.1 + s.1 - (b - 1)) by omega]

private lemma threeBlockB₂_eq_joinCrossTuples {F : Type*} {b n : ℕ} (hb : 2 ≤ b)
    (hbn : b ≤ n) (hn : 0 < n) (z : Fin n → F) :
    let vL : Fin (b - 1) → F := fun i ↦ z ⟨n - (b - 1) + i.1, by have := i.2; omega⟩
    let vR : Fin (b - 1) → F := fun j ↦ z ⟨j.1, by have := j.2; omega⟩
    threeBlockB₂ b hn z = joinCrossTuples b vL vR := by
  intro vL vR
  ext t s
  rw [threeBlockB₂_apply]
  dsimp only [joinCrossTuples]
  split_ifs with hlt
  · refine congrArg z (Fin.ext ?_)
    dsimp only
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · refine congrArg z (Fin.ext ?_)
    dsimp only
    have hlt_n : t.1 + s.1 - (b - 1) < n := by have := t.2; have := s.2; omega
    rw [show n - b + 1 + t.1 + s.1 = n + (t.1 + s.1 - (b - 1)) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt hlt_n]

private lemma threeBlockB₃_eq_joinCrossTuples {F : Type*} {b n l : ℕ} (hb : 2 ≤ b)
    (hbn : b ≤ n) (hn : 0 < n) (z : Fin n → F) :
    let vL : Fin (b - 1) → F := fun i ↦ z ⟨n - (b - 1) + i.1, by have := i.2; omega⟩
    let uR : Fin (b - 1) → F := fun j ↦ z ⟨(l + j.1) % n, Nat.mod_lt _ hn⟩
    threeBlockB₃ b hn l z = joinCrossTuples b vL uR := by
  intro vL uR
  ext t s
  rw [threeBlockB₃_apply]
  dsimp only [joinCrossTuples]
  split_ifs with hlt
  · refine congrArg z (Fin.ext ?_)
    dsimp only
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rfl

private lemma fourBlockA₃_eq_joinCrossTuples {F : Type*} {b n l : ℕ} (hb : 2 ≤ b)
    (hbn : b ≤ n) (hbl : b ≤ l) (hln : l ≤ n) (hn : 0 < n) (z : Fin n → F) :
    let uL : Fin (b - 1) → F := fun i ↦ z ⟨l - (b - 1) + i.1, by have := i.2; omega⟩
    let vR : Fin (b - 1) → F := fun j ↦ z ⟨j.1, by have := j.2; omega⟩
    fourBlockA₃ b hn l z = joinCrossTuples b uL vR := by
  intro uL vR
  ext t s
  rw [fourBlockA₃_apply]
  dsimp only [joinCrossTuples]
  split_ifs with hlt
  · refine congrArg z (Fin.ext ?_)
    dsimp only
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · refine congrArg z (Fin.ext ?_)
    dsimp only
    rw [Nat.mod_eq_of_lt (by have := t.2; have := s.2; omega)]

/-- **Three-block boundary inequality** (`ℕ` form): for `2 ≤ b ≤ n`, `b ≤ l ≤ n`, and any word
`z : Fin n → F` vanishing at all indices `< l`,
`hammingNorm B₁ + hammingNorm B₂ ≤ hammingNorm B₃ + (b - 1)`. -/
theorem lemma_three_block_ineq_nat {b n l : ℕ} {F : Type*} [Zero F] [DecidableEq F]
    (hb : 2 ≤ b) (hbn : b ≤ n) (hbl : b ≤ l) (hln : l ≤ n) (z : Fin n → F)
    (hz : ∀ i : Fin n, i.1 < l → z i = 0) :
    hammingNorm (threeBlockB₁ b (Nat.lt_of_lt_of_le Nat.zero_lt_two (hb.trans hbn)) l z) +
        hammingNorm (threeBlockB₂ b (Nat.lt_of_lt_of_le Nat.zero_lt_two (hb.trans hbn)) z) ≤
      hammingNorm (threeBlockB₃ b (Nat.lt_of_lt_of_le Nat.zero_lt_two (hb.trans hbn)) l z) +
        (b - 1) := by
  let hn : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_two (hb.trans hbn)
  let uL : Fin (b - 1) → F := fun i ↦ z ⟨l - (b - 1) + i.1, by have := i.2; omega⟩
  let uR : Fin (b - 1) → F := fun j ↦ z ⟨(l + j.1) % n, Nat.mod_lt _ hn⟩
  let vL : Fin (b - 1) → F := fun i ↦ z ⟨n - (b - 1) + i.1, by have := i.2; omega⟩
  let vR : Fin (b - 1) → F := fun j ↦ z ⟨j.1, by have := j.2; omega⟩
  have huL : uL = 0 := funext fun i ↦ hz _ (by dsimp; have := i.2; omega)
  have hvR : vR = 0 := funext fun j ↦ hz _ (by dsimp; have := j.2; omega)
  have hB₁ : threeBlockB₁ b hn l z = joinCrossTuples b 0 uR := by
    rw [← huL]
    exact threeBlockB₁_eq_joinCrossTuples hb hbl hln hn z
  have hB₂ : threeBlockB₂ b hn z = joinCrossTuples b vL 0 := by
    rw [← hvR]
    exact threeBlockB₂_eq_joinCrossTuples hb hbn hn z
  have hB₃ : threeBlockB₃ b hn l z = joinCrossTuples b vL uR :=
    threeBlockB₃_eq_joinCrossTuples hb hbn hn z
  rw [hB₁, hB₂, hB₃, hammingNorm_joinCrossTuples, hammingNorm_joinCrossTuples,
    hammingNorm_joinCrossTuples]
  exact bSymbol_threeBlock_ineq uR vL

/-- **Three-block boundary inequality** (`ℤ` form): for `2 ≤ b ≤ n`, `b ≤ l ≤ n`, and any word
`z : Fin n → F` vanishing at all indices `< l`,
`(hammingNorm B₁ : ℤ) + hammingNorm B₂ - hammingNorm B₃ ≤ b - 1`. -/
theorem lemma_three_block_ineq {b n l : ℕ} {F : Type*} [Zero F] [DecidableEq F]
    (hb : 2 ≤ b) (hbn : b ≤ n) (hbl : b ≤ l) (hln : l ≤ n) (z : Fin n → F)
    (hz : ∀ i : Fin n, i.1 < l → z i = 0) :
    (hammingNorm (threeBlockB₁ b (Nat.lt_of_lt_of_le Nat.zero_lt_two (hb.trans hbn)) l z) : ℤ) +
        hammingNorm (threeBlockB₂ b (Nat.lt_of_lt_of_le Nat.zero_lt_two (hb.trans hbn)) z) -
        hammingNorm (threeBlockB₃ b (Nat.lt_of_lt_of_le Nat.zero_lt_two (hb.trans hbn)) l z) ≤
      (b : ℤ) - 1 := by
  have hnat := lemma_three_block_ineq_nat hb hbn hbl hln z hz
  omega

/-- **Four-block boundary inequality** (`ℕ` form): for `2 ≤ b ≤ n`, `b ≤ l ≤ n`, and any
`z : Fin n → F`,
`hammingNorm A₁ + hammingNorm A₂ ≤ hammingNorm A₃ + hammingNorm A₄ + (b - 1)`. -/
theorem lemma_four_block_ineq_nat {b n l : ℕ} {F : Type*} [Zero F] [DecidableEq F]
    (hb : 2 ≤ b) (hbn : b ≤ n) (hbl : b ≤ l) (hln : l ≤ n) (z : Fin n → F) :
    hammingNorm (fourBlockA₁ b (Nat.lt_of_lt_of_le Nat.zero_lt_two (hb.trans hbn)) l z) +
        hammingNorm (fourBlockA₂ b (Nat.lt_of_lt_of_le Nat.zero_lt_two (hb.trans hbn)) z) ≤
      hammingNorm (fourBlockA₃ b (Nat.lt_of_lt_of_le Nat.zero_lt_two (hb.trans hbn)) l z) +
        hammingNorm (fourBlockA₄ b (Nat.lt_of_lt_of_le Nat.zero_lt_two (hb.trans hbn)) l z) +
        (b - 1) := by
  let hn : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_two (hb.trans hbn)
  let uL : Fin (b - 1) → F := fun i ↦ z ⟨l - (b - 1) + i.1, by have := i.2; omega⟩
  let uR : Fin (b - 1) → F := fun j ↦ z ⟨(l + j.1) % n, Nat.mod_lt _ hn⟩
  let vL : Fin (b - 1) → F := fun i ↦ z ⟨n - (b - 1) + i.1, by have := i.2; omega⟩
  let vR : Fin (b - 1) → F := fun j ↦ z ⟨j.1, by have := j.2; omega⟩
  have hA₁ : fourBlockA₁ b hn l z = joinCrossTuples b uL uR :=
    (fourBlockA₁_eq_threeBlockB₁ b hn l z).trans
      (threeBlockB₁_eq_joinCrossTuples hb hbl hln hn z)
  have hA₂ : fourBlockA₂ b hn z = joinCrossTuples b vL vR :=
    (fourBlockA₂_eq_threeBlockB₂ b hn z).trans
      (threeBlockB₂_eq_joinCrossTuples hb hbn hn z)
  have hA₃ : fourBlockA₃ b hn l z = joinCrossTuples b uL vR :=
    fourBlockA₃_eq_joinCrossTuples hb hbn hbl hln hn z
  have hA₄ : fourBlockA₄ b hn l z = joinCrossTuples b vL uR :=
    (fourBlockA₄_eq_threeBlockB₃ b hn l z).trans
      (threeBlockB₃_eq_joinCrossTuples hb hbn hn z)
  rw [hA₁, hA₂, hA₃, hA₄, hammingNorm_joinCrossTuples, hammingNorm_joinCrossTuples,
    hammingNorm_joinCrossTuples, hammingNorm_joinCrossTuples]
  exact bSymbol_fourBlock_ineq uL uR vL vR

/-- **Four-block boundary inequality** (`ℤ` form): for `2 ≤ b ≤ n`, `b ≤ l ≤ n`, and any
`z : Fin n → F`,
`(hammingNorm A₁ : ℤ) + hammingNorm A₂ - hammingNorm A₃ - hammingNorm A₄ ≤ b - 1`. -/
theorem lemma_four_block_ineq {b n l : ℕ} {F : Type*} [Zero F] [DecidableEq F]
    (hb : 2 ≤ b) (hbn : b ≤ n) (hbl : b ≤ l) (hln : l ≤ n) (z : Fin n → F) :
    (hammingNorm (fourBlockA₁ b (Nat.lt_of_lt_of_le Nat.zero_lt_two (hb.trans hbn)) l z) : ℤ) +
        hammingNorm (fourBlockA₂ b (Nat.lt_of_lt_of_le Nat.zero_lt_two (hb.trans hbn)) z) -
        hammingNorm (fourBlockA₃ b (Nat.lt_of_lt_of_le Nat.zero_lt_two (hb.trans hbn)) l z) -
        hammingNorm (fourBlockA₄ b (Nat.lt_of_lt_of_le Nat.zero_lt_two (hb.trans hbn)) l z) ≤
      (b : ℤ) - 1 := by
  have hnat := lemma_four_block_ineq_nat hb hbn hbl hln z
  omega

end BoundaryBlocks

/-! ### 2. Recurrence bound and `b = 2` Chen–Liu specialization -/

section Recurrence

/-- **Division-free $b$-symbol code-size recurrence** over a finite field `F`
(`q := Fintype.card F`): whenever `2 ≤ b`, `b ≤ d - 2 * r`, and `d - 2 * r ≤ n - m`,
`A_b(n, d, q) * B_b(m, r) ≤ q^m * A_b(n - m, d - 2 * r - b + 1, q)`. -/
theorem thm_abnqd_mul {b n d r m : ℕ} (F : Type*) [Field F] [Fintype F]
    (hb : 2 ≤ b) (hbr : b ≤ d - 2 * r) (hrn : d - 2 * r ≤ n - m) :
    maxBSymbolCodeCard b (Fintype.card F) n d * bSymbolBallVolume b (Fintype.card F) m r ≤
      Fintype.card F ^ m *
        maxBSymbolCodeCard b (Fintype.card F) (n - m) (d - 2 * r - b + 1) :=
  maxBSymbolCodeCard_recurrence_mul_le hb hbr hrn Fintype.card_pos

/-- **Real-valued $b$-symbol code-size recurrence** over a finite field `F` (`q := Fintype.card F`):
whenever `2 ≤ b`, `b ≤ d - 2 * r`, and `d - 2 * r ≤ n - m`,
`A_b(n, d, q) ≤ q^m / B_b(m, r) * A_b(n - m, d - 2 * r - b + 1, q)`. -/
theorem thm_abnqd {b n d r m : ℕ} (F : Type*) [Field F] [Fintype F]
    (hb : 2 ≤ b) (hbr : b ≤ d - 2 * r) (hrn : d - 2 * r ≤ n - m) :
    (maxBSymbolCodeCard b (Fintype.card F) n d : ℝ) ≤
      (Fintype.card F : ℝ) ^ m / (bSymbolBallVolume b (Fintype.card F) m r : ℝ) *
        (maxBSymbolCodeCard b (Fintype.card F) (n - m) (d - 2 * r - b + 1) : ℝ) :=
  maxBSymbolCodeCard_recurrence_le hb hbr hrn Fintype.card_pos

/-- **Chen–Liu symbol-pair (`b = 2`) recurrence specialization** over a finite field `F`: whenever
`2 ≤ d - 2 * r` and `d - 2 * r ≤ n - m`,
`A_2(n, d, q) ≤ q^m / B_2(m, r) * A_2(n - m, d - 2 * r - 1, q)`. -/
theorem cor_abnqd_two {n d r m : ℕ} (F : Type*) [Field F] [Fintype F]
    (hbr : 2 ≤ d - 2 * r) (hrn : d - 2 * r ≤ n - m) :
    (maxBSymbolCodeCard 2 (Fintype.card F) n d : ℝ) ≤
      (Fintype.card F : ℝ) ^ m / (bSymbolBallVolume 2 (Fintype.card F) m r : ℝ) *
        (maxBSymbolCodeCard 2 (Fintype.card F) (n - m) (d - 2 * r - 1) : ℝ) := by
  rw [show d - 2 * r - 1 = d - 2 * r - 2 + 1 by omega]
  exact thm_abnqd F le_rfl hbr hrn

end Recurrence

/-! ### 3. Worked example (`b = 3, q = 2, n = 11, d = 10`) and Erratum 6 disproofs -/

section ExampleAndErrata

private lemma bSymbol_spherePacking_ball_mul_le {b q n d : ℕ} (hq : 1 ≤ q) (hd : 1 ≤ d) :
    maxBSymbolCodeCard b q n d * bSymbolBallVolume b q n ((d - 1) / 2) ≤ q ^ n := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨C, -, hsep, hcard⟩ := exists_bSymbolCode_card_eq_maxBSymbolCodeCard b hq n d
  have hdisj : (C : Set (Fin n → Fin q)).PairwiseDisjoint
      fun c ↦ bSymbolBall b c ((d - 1) / 2) := by
    intro c₁ hc₁ c₂ hc₂ hne
    refine Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_
    have h1 := mem_bSymbolBall.mp hy₁
    have h2 := mem_bSymbolBall.mp hy₂
    have h12 := hsep c₁ hc₁ c₂ hc₂ hne
    have htri := bSymbolDist_triangle b c₁ y c₂
    rw [bSymbolDist_comm b y c₂] at htri
    omega
  have hU : (C.biUnion fun c ↦ bSymbolBall b c ((d - 1) / 2)).card =
      C.card * bSymbolBallVolume b q n ((d - 1) / 2) := by
    rw [Finset.card_biUnion hdisj]
    simp [Fintype.card_fin]
  rw [← hcard, ← hU]
  exact (Finset.card_le_univ _).trans_eq (by simp [Fintype.card_pi])

/-- **Worked recurrence and sphere-packing comparison** at `b = 3, q = 2, n = 11, d = 10`:
`A_3(11, 10, 2) ≤ 2 * A_3(10, 8, 2)`, `B_3(11, 4) = 23`, and the sphere-packing bound gives
`A_3(11, 10, 2) ≤ 2^11 / 23 ∈ (89, 90)`, hence `A_3(11, 10, 2) ≤ 89`. -/
theorem example_recurrence_three_two_eleven_ten :
    maxBSymbolCodeCard 3 2 11 10 ≤ 2 * maxBSymbolCodeCard 3 2 10 8 ∧
      bSymbolBallVolume 3 2 11 4 = 23 ∧
      (maxBSymbolCodeCard 3 2 11 10 : ℝ) ≤ (2 : ℝ) ^ 11 / 23 ∧
      ((89 : ℝ) < (2 : ℝ) ^ 11 / 23 ∧ (2 : ℝ) ^ 11 / 23 < 90) ∧
      maxBSymbolCodeCard 3 2 11 10 ≤ 89 := by
  have hrec_real := thm_abnqd (b := 3) (n := 11) (d := 10) (r := 0) (m := 1) (ZMod 2)
    (by omega) (by omega) (by omega)
  rw [ZMod.card 2, bSymbolBallVolume_zero_right (by omega : 1 ≤ 3) (by omega : 1 ≤ 2) 1]
    at hrec_real
  have hrec_nat : maxBSymbolCodeCard 3 2 11 10 ≤ 2 * maxBSymbolCodeCard 3 2 10 8 := by
    have hrec_real' : (maxBSymbolCodeCard 3 2 11 10 : ℝ) ≤
        (2 : ℝ) * (maxBSymbolCodeCard 3 2 10 8 : ℝ) := by
      linarith
    exact_mod_cast hrec_real'
  have hvol : bSymbolBallVolume 3 2 11 4 = 23 := bSymbolBallVolume_three_two_eleven_four
  have hsp_mul := bSymbol_spherePacking_ball_mul_le (b := 3) (q := 2) (n := 11) (d := 10)
    (by omega) (by omega)
  rw [show (10 - 1) / 2 = 4 from rfl, hvol] at hsp_mul
  have hsp_real : (maxBSymbolCodeCard 3 2 11 10 : ℝ) ≤ (2 : ℝ) ^ 11 / 23 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 23)]
    exact_mod_cast hsp_mul
  have hbounds : (89 : ℝ) < (2 : ℝ) ^ 11 / 23 ∧ (2 : ℝ) ^ 11 / 23 < 90 := by norm_num
  have hlt90 : maxBSymbolCodeCard 3 2 11 10 < 90 := by
    exact_mod_cast (hsp_real.trans_lt hbounds.2)
  exact ⟨hrec_nat, hvol, hsp_real, hbounds, by omega⟩

private def binaryGenEncode {k n : ℕ} (G : Fin k → Fin n → ZMod 2) :
    (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun c := ∑ i : Fin k, c i • G i
  map_add' c₁ c₂ := by
    ext j
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' a c := by
    ext j
    simp [Finset.mul_sum, mul_assoc]

private lemma linearCode_params_and_lower_bound {b k n d : ℕ} (hk : 1 ≤ k)
    (G : Fin k → Fin n → ZMod 2)
    (hinj : Function.Injective (binaryGenEncode G))
    (hwt : ∀ c : Fin k → ZMod 2, c ≠ 0 → d ≤ bSymbolWeight b (binaryGenEncode G c)) :
    let C : LinearCode (ZMod 2) (Fin n) := LinearMap.range (binaryGenEncode G)
    C ≠ ⊥ ∧ Module.finrank (ZMod 2) C = k ∧
      d ≤ bSymbolMinDist b (C : Set (Fin n → ZMod 2)) ∧
      2 ^ k ≤ maxBSymbolCodeCard b 2 n d := by
  intro C
  have hfinrank : Module.finrank (ZMod 2) C = k := by
    let e : (Fin k → ZMod 2) ≃ₗ[ZMod 2] C := LinearEquiv.ofInjective (binaryGenEncode G) hinj
    rw [← e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hC_ne : C ≠ ⊥ := by
    let c₀ : Fin k → ZMod 2 := fun _ ↦ 1
    have hc₀ : c₀ ≠ 0 := fun h ↦ one_ne_zero (congrFun h ⟨0, hk⟩)
    have he₀ : binaryGenEncode G c₀ ≠ 0 := fun h ↦ hc₀ (hinj (h.trans (map_zero _).symm))
    intro hbot
    have hmem : binaryGenEncode G c₀ ∈ C := LinearMap.mem_range_self (binaryGenEncode G) c₀
    rw [hbot, Submodule.mem_bot] at hmem
    exact he₀ hmem
  have hminDist : d ≤ bSymbolMinDist b (C : Set (Fin n → ZMod 2)) := by
    rw [le_bSymbolMinDist_iff_bSymbolWeight b hC_ne]
    rintro x ⟨c, rfl⟩ hx0
    exact hwt c fun hc0 ↦ hx0 (by rw [hc0, map_zero])
  let Cfin : Finset (Fin n → ZMod 2) := Finset.univ.image (binaryGenEncode G)
  have hCfin_card : Cfin.card = 2 ^ k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, ZMod.card 2]
  have hCfin_dist : ∀ x ∈ Cfin, ∀ y ∈ Cfin, x ≠ y → d ≤ bSymbolDist b x y := by
    intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨u, -, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨v, -, rfl⟩
    rw [bSymbolDist_eq_bSymbolWeight_sub, ← map_sub]
    exact hwt (u - v) (sub_ne_zero.mpr fun h ↦ hxy (congrArg (binaryGenEncode G) h))
  have hcard_le := card_le_maxBSymbolCodeCard_over_field (F := ZMod 2) hCfin_dist
  rw [ZMod.card 2, hCfin_card] at hcard_le
  exact ⟨hC_ne, hfinrank, hminDist, hcard_le⟩

private def makeBitRow {n : ℕ} (bits : List (ZMod 2)) : Fin n → ZMod 2 :=
  fun j ↦ bits.getD j.1 0

private def erratumGen10 : Fin 5 → Fin 10 → ZMod 2 :=
  fun i ↦ match i with
    | 0 => makeBitRow [0, 0, 0, 0, 1, 0, 0, 1, 0, 1]
    | 1 => makeBitRow [0, 0, 0, 1, 0, 0, 1, 0, 1, 0]
    | 2 => makeBitRow [0, 0, 1, 0, 0, 0, 1, 0, 0, 1]
    | 3 => makeBitRow [0, 1, 0, 0, 0, 0, 1, 1, 1, 0]
    | 4 => makeBitRow [1, 0, 0, 0, 0, 1, 0, 0, 1, 0]

private def erratumGen11 : Fin 4 → Fin 11 → ZMod 2 :=
  fun i ↦ match i with
    | 0 => makeBitRow [0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1]
    | 1 => makeBitRow [0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1]
    | 2 => makeBitRow [0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1]
    | 3 => makeBitRow [1, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0]

private lemma erratumGen10_inj : Function.Injective (binaryGenEncode erratumGen10) := by
  decide

private lemma erratumGen10_weight :
    ∀ c : Fin 5 → ZMod 2, c ≠ 0 → 8 ≤ bSymbolWeight 3 (binaryGenEncode erratumGen10 c) := by
  decide

private lemma erratumGen11_inj : Function.Injective (binaryGenEncode erratumGen11) := by
  decide

private lemma erratumGen11_weight :
    ∀ c : Fin 4 → ZMod 2, c ≠ 0 → 10 ≤ bSymbolWeight 3 (binaryGenEncode erratumGen11 c) := by
  decide

/-- **Erratum 6 linear-code witness for `(n, d, q) = (10, 8, 2)`**: the `[10, 5]_2` binary linear
code spanned by the five generator vectors in `Fin 10 → ZMod 2` has dimension `5` and 3-symbol
minimum distance `≥ 8`. -/
theorem erratum_ex35_linearCode_ten_five :
    let g₁ : Fin 10 → ZMod 2 := ![0, 0, 0, 0, 1, 0, 0, 1, 0, 1]
    let g₂ : Fin 10 → ZMod 2 := ![0, 0, 0, 1, 0, 0, 1, 0, 1, 0]
    let g₃ : Fin 10 → ZMod 2 := ![0, 0, 1, 0, 0, 0, 1, 0, 0, 1]
    let g₄ : Fin 10 → ZMod 2 := ![0, 1, 0, 0, 0, 0, 1, 1, 1, 0]
    let g₅ : Fin 10 → ZMod 2 := ![1, 0, 0, 0, 0, 1, 0, 0, 1, 0]
    let C : LinearCode (ZMod 2) (Fin 10) := Submodule.span (ZMod 2) {g₁, g₂, g₃, g₄, g₅}
    C ≠ ⊥ ∧ Module.finrank (ZMod 2) C = 5 ∧
      8 ≤ bSymbolMinDist 3 (C : Set (Fin 10 → ZMod 2)) := by
  intro g₁ g₂ g₃ g₄ g₅ C
  have hset : ({g₁, g₂, g₃, g₄, g₅} : Set (Fin 10 → ZMod 2)) = Set.range erratumGen10 := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨2, by decide⟩
      · exact ⟨3, by decide⟩
      · exact ⟨4, by decide⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl (by decide)
      · exact Or.inr (Or.inl (by decide))
      · exact Or.inr (Or.inr (Or.inl (by decide)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by decide))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (by decide))))
  have hrange : C = LinearMap.range (binaryGenEncode erratumGen10) := by
    change Submodule.span (ZMod 2) {g₁, g₂, g₃, g₄, g₅} =
      LinearMap.range (binaryGenEncode erratumGen10)
    rw [hset]
    ext x
    simp only [Submodule.mem_span_range_iff_exists_fun, LinearMap.mem_range, binaryGenEncode,
      LinearMap.coe_mk, AddHom.coe_mk]
  obtain ⟨hC, hdim, hdist, _⟩ :=
    linearCode_params_and_lower_bound (by omega) erratumGen10 erratumGen10_inj erratumGen10_weight
  rw [← hrange] at hC hdim hdist
  exact ⟨hC, hdim, hdist⟩

/-- **Erratum 6 disproof of `A_3(10, 8, 2) = 23`**: the explicit `[10, 5]_2` binary linear code of
3-symbol minimum distance `≥ 8` witnesses `32 ≤ maxBSymbolCodeCard 3 2 10 8` and hence
`maxBSymbolCodeCard 3 2 10 8 ≠ 23`. -/
theorem erratum_ex35_A_3_10_8_2_ge_32 :
    32 ≤ maxBSymbolCodeCard 3 2 10 8 ∧ maxBSymbolCodeCard 3 2 10 8 ≠ 23 := by
  obtain ⟨-, -, -, h32⟩ :=
    linearCode_params_and_lower_bound (by omega) erratumGen10 erratumGen10_inj erratumGen10_weight
  have hle : 32 ≤ maxBSymbolCodeCard 3 2 10 8 := by simpa using h32
  exact ⟨hle, by omega⟩

/-- **Erratum 6 linear-code witness for `(n, d, q) = (11, 10, 2)`**: the `[11, 4]_2` binary linear
code spanned by the four generator vectors in `Fin 11 → ZMod 2` has dimension `4` and 3-symbol
minimum distance `≥ 10`. -/
theorem erratum_ex35_linearCode_eleven_four :
    let g₁ : Fin 11 → ZMod 2 := ![0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1]
    let g₂ : Fin 11 → ZMod 2 := ![0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1]
    let g₃ : Fin 11 → ZMod 2 := ![0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1]
    let g₄ : Fin 11 → ZMod 2 := ![1, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0]
    let C : LinearCode (ZMod 2) (Fin 11) := Submodule.span (ZMod 2) {g₁, g₂, g₃, g₄}
    C ≠ ⊥ ∧ Module.finrank (ZMod 2) C = 4 ∧
      10 ≤ bSymbolMinDist 3 (C : Set (Fin 11 → ZMod 2)) := by
  intro g₁ g₂ g₃ g₄ C
  have hset : ({g₁, g₂, g₃, g₄} : Set (Fin 11 → ZMod 2)) = Set.range erratumGen11 := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨2, by decide⟩
      · exact ⟨3, by decide⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl (by decide)
      · exact Or.inr (Or.inl (by decide))
      · exact Or.inr (Or.inr (Or.inl (by decide)))
      · exact Or.inr (Or.inr (Or.inr (by decide)))
  have hrange : C = LinearMap.range (binaryGenEncode erratumGen11) := by
    change Submodule.span (ZMod 2) {g₁, g₂, g₃, g₄} =
      LinearMap.range (binaryGenEncode erratumGen11)
    rw [hset]
    ext x
    simp only [Submodule.mem_span_range_iff_exists_fun, LinearMap.mem_range, binaryGenEncode,
      LinearMap.coe_mk, AddHom.coe_mk]
  obtain ⟨hC, hdim, hdist, _⟩ :=
    linearCode_params_and_lower_bound (by omega) erratumGen11 erratumGen11_inj erratumGen11_weight
  rw [← hrange] at hC hdim hdist
  exact ⟨hC, hdim, hdist⟩

/-- **Erratum 6 disproof of `A_3(11, 10, 2) = 12`**: the explicit `[11, 4]_2` binary linear code of
3-symbol minimum distance `≥ 10` witnesses `16 ≤ maxBSymbolCodeCard 3 2 11 10` and hence
`maxBSymbolCodeCard 3 2 11 10 ≠ 12`. -/
theorem erratum_ex35_A_3_11_10_2_ge_16 :
    16 ≤ maxBSymbolCodeCard 3 2 11 10 ∧ maxBSymbolCodeCard 3 2 11 10 ≠ 12 := by
  obtain ⟨-, -, -, h16⟩ :=
    linearCode_params_and_lower_bound (by omega) erratumGen11 erratumGen11_inj erratumGen11_weight
  have hle : 16 ≤ maxBSymbolCodeCard 3 2 11 10 := by simpa using h16
  exact ⟨hle, by omega⟩

end ExampleAndErrata

end Papers.arxiv_2504_10088
