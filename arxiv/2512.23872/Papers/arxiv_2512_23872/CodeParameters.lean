module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily McMillon, Kathryn Haymaker,
   "Hierarchical Quasi-cyclic Codes from Reed-Solomon and Polynomial Evaluation Codes",
   arXiv:2512.23872 (v1), https://arxiv.org/abs/2512.23872v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ReedMuller.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2512_23872.DisjunctConstruction
public import TauCeti.InformationTheory.Coding.Hexacode.Basic
public import TauCeti.InformationTheory.Coding.Reindex

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import TauCeti.FieldTheory.Finite.Four

/-!
# Dimension Bounds, Minimum Distance Bounds, and Exact Parameters for Construction I

This module formalizes the minimum-distance bound for row-column constrained block-permutation
LDPC parity-check matrices and the dimension and minimum-distance theory of the binary codes
checked by `H_C` across trivial codes, general `q`-ary linear codes, Reed–Muller codes, and
even-characteristic Reed–Solomon codes (`arXiv:2512.23872v1`).

## Main declarations

* `Papers.arxiv_2512_23872.hammingMinDist_checkedBy_ge_of_block_weight_one_rc`,
  `Papers.arxiv_2512_23872.permBlockMatrix`,
  `Papers.arxiv_2512_23872.hammingMinDist_checkedBy_permBlockMatrix_ge`,
  `Papers.arxiv_2512_23872.idPermBlockTwo`,
  `Papers.arxiv_2512_23872.hammingMinDist_checkedBy_idPermBlockTwo`: minimum-distance lower bound
  `γ + 2` for even-`γ` block-permutation matrices without 4-cycles and a 4-cycle sharpness witness.
* `Papers.arxiv_2512_23872.finrank_checkedBy_mhParityCheckMatrix_top_fin_two`,
  `Papers.arxiv_2512_23872.hammingMinDist_checkedBy_mhParityCheckMatrix_top_fin_two`,
  `Papers.arxiv_2512_23872.checkedBy_mhParityCheckMatrix_fin_two_of_hammingMinDist_eq_two`:
  exact `[q^2, q^2 - 2q + 1, 4]_2` parameters for `[2, 2, 1]_q` and triviality for `[2, 1, 2]_q`.
* `Papers.arxiv_2512_23872.rank_mhParityCheckMatrix_le`,
  `Papers.arxiv_2512_23872.le_finrank_checkedBy_mhParityCheckMatrix_add`,
  `Papers.arxiv_2512_23872.finrank_checkedBy_mhParityCheckMatrix_ge`: general rank upper bound
  `n q - (n - 1)` and binary code dimension lower bound `q^k - (n q - (n - 1))`.
* `Papers.arxiv_2512_23872.hammingMinDist_checkedBy_mhParityCheckMatrix_ge_div`,
  `Papers.arxiv_2512_23872.hammingMinDist_checkedBy_mhParityCheckMatrix_ge_add_two_of_even`,
  `Papers.arxiv_2512_23872.finrank_reedMullerCode_four_two_two`,
  `Papers.arxiv_2512_23872.finrank_and_hammingMinDist_checkedBy_rm_four_two_two`: general
  disjunct and even-`n` minimum-distance bounds for `H_C`, together with `4047 ≤ dim` and exact
  `hammingMinDist = 4` for `RM(4, 2, 2)`.
* `Papers.arxiv_2512_23872.exists_mem_checkedBy_mhParityCheckMatrix_reedSolomon_two_pow`,
  `Papers.arxiv_2512_23872.hammingMinDist_checkedBy_mhParityCheckMatrix_reedSolomon_le`,
  `Papers.arxiv_2512_23872.finrank_and_hammingMinDist_mhParityCheckMatrix_rs_two_pow_sub_one`,
  `Papers.arxiv_2512_23872.finrank_and_hammingMinDist_mhParityCheckMatrix_reedSolomon_four`,
  `Papers.arxiv_2512_23872.concrete_gf4_reedSolomon_and_reedMuller_parameters`: weight-`2^r`
  nullspace codewords for `[n, 2, n - 1]_{2^r}` Reed–Solomon codes, exact distance `2^r` for
  `n = 2^r - 1`, exact `[16, 8, 4]_2` parameters for `[3, 2, 2]_4` Reed–Solomon codes, and
  unconditional instantiation over `GaloisField 2 2`.

## Source correspondence

* `arxiv-journal-version.tex`:
  `\label{ex:construction}` (lines 440–479), `\label{prop:dmin-LDPC}` (lines 496–497),
  `\label{ex:RM422}` (lines 658–660), unlabelled `[2, 2, 1]_q` / `[2, 1, 2]_q` proposition
  (lines 666–700), `\label{prop:dim-lower-bd}` (lines 705–711), `\label{cor:min-dist}` and
  following `RM(4, 2, 2)` example (lines 715–724), `\label{thm:even}` (lines 729–744), and
  `\label{cor:even}` and following `[3, 2, 2]_4` example (lines 746–757).

## Formalization Notes

* In `\label{prop:dmin-LDPC}` (lines 496–497), the cited Xu et al. bound `d ≥ γ + 2` for even
  `γ ≥ 2` additionally requires the row-column (no 4-cycle) constraint and `H.checkedBy ≠ ⊥`, as
  witnessed by `idPermBlockTwo` (`d = 2 < 4`).
* In `\label{cor:min-dist}` (lines 715–720) and the `RM(4, 2, 2)` example (lines 722–724), each
  column of `H_C` has total weight `n` (one `1` per `q × q` coordinate block rather than one `1` in
  each of the `p^{r - 1} n` sub-blocks of size `p × p`), so the even-block-row bound applies at the
  top-level `q × q` blocks when `Even n` and `d ≥ n - 1` (`d_min ≥ n + 2`); for `[3, 2, 2]_4` RS
  and `RM(4, 2, 2)`, the binary codes have exact minimum distance `4` (`4 < 8` and `4 < 34`). See
  `README.md#formalization-notes`.
-/

public section

open Matrix Finset
open scoped BigOperators Polynomial

namespace Papers.arxiv_2512_23872

/-! ### 1. Minimum Distance Bound for Block-Permutation LDPC Codes -/

section BlockPermutationLDPC

private lemma zmod2_ne_zero_iff_eq_one {u : ZMod 2} : u ≠ 0 ↔ u = 1 := by
  revert u; decide

/-- Sharp minimum-distance bound for row-block parity-check matrices: if `H` has `γ` row-blocks
(`1 ≤ γ`, `Even γ`) in each of which every column has weight `1`, satisfies the row-column (no
4-cycle) constraint, and checks a nonzero binary code, then `γ + 2 ≤ hammingMinDist`. -/
theorem hammingMinDist_checkedBy_ge_of_block_weight_one_rc
    {α ι : Type*} [Fintype α] [Fintype ι] {γ : ℕ}
    (H : Matrix (Fin γ × α) ι (ZMod 2)) (hγ1 : 1 ≤ γ) (heven : Even γ)
    (hblock : ∀ (b : Fin γ) (j : ι), ∃! a : α, H (b, a) j = 1)
    (hrc : ∀ j₁ j₂ : ι, j₁ ≠ j₂ →
      #(Finset.univ.filter fun r : Fin γ × α ↦ H r j₁ = 1 ∧ H r j₂ = 1) ≤ 1)
    (hne : H.checkedBy ≠ ⊥) :
    γ + 2 ≤ (H.checkedBy : Set (ι → ZMod 2)).hammingMinDist := by
  classical
  have hne_add : H.checkedBy.toAddSubgroup ≠ ⊥ :=
    fun h ↦ hne (Submodule.toAddSubgroup_injective h)
  obtain ⟨x, hx_mem, hx0, hwt⟩ := Set.exists_hammingNorm_eq_hammingMinDist hne_add
  rw [Submodule.mem_toAddSubgroup, Matrix.mem_checkedBy_iff] at hx_mem
  rw [Submodule.coe_toAddSubgroup] at hwt
  let S : Finset ι := Finset.univ.filter fun j ↦ x j ≠ 0
  have hScard : #S = hammingNorm x := rfl
  obtain ⟨j₀, hj₀_ne⟩ := Function.ne_iff.mp hx0
  have hj₀S : j₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀_ne⟩
  have hcol_sum : ∀ (b : Fin γ) (j : ι), ∑ a : α, H (b, a) j = 1 := by
    intro b j
    obtain ⟨a₀, ha₀, huniq⟩ := hblock b j
    rw [Finset.sum_eq_single a₀]
    · exact ha₀
    · intro a _ ha_ne
      by_contra hnz
      exact ha_ne (huniq a (zmod2_ne_zero_iff_eq_one.mp hnz))
    · exact fun hm ↦ False.elim (hm (Finset.mem_univ _))
  have hS_even : Even #S := by
    let b₀ : Fin γ := ⟨0, hγ1⟩
    have hsum0 : (∑ a : α, (H *ᵥ x) (b₀, a)) = 0 := by simp [hx_mem]
    have hswap : (∑ a : α, (H *ᵥ x) (b₀, a)) = ∑ j : ι, x j := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_mul, hcol_sum b₀ j, one_mul]
    have hcard_cast : ((#S : ℕ) : ZMod 2) = ∑ j : ι, x j := by
      symm
      calc
        ∑ j : ι, x j = ∑ j ∈ S, x j := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : x j = 0 <;> simp [hj]
        _ = ∑ _j ∈ S, (1 : ZMod 2) :=
          Finset.sum_congr rfl fun j hj ↦ zmod2_ne_zero_iff_eq_one.mp (Finset.mem_filter.mp hj).2
        _ = ((#S : ℕ) : ZMod 2) := by simp
    rw [hswap, ← hcard_cast] at hsum0
    exact (ZMod.natCast_eq_zero_iff_even).mp hsum0
  have hhit : ∀ b : Fin γ, ∃ j ∈ S.erase j₀, ∃ a : α, H (b, a) j₀ = 1 ∧ H (b, a) j = 1 := by
    intro b
    obtain ⟨a, ha, -⟩ := hblock b j₀
    have hrow : (H *ᵥ x) (b, a) = 0 := congrFun hx_mem (b, a)
    have hrow_S : (H *ᵥ x) (b, a) = ∑ j ∈ S, H (b, a) j := by
      simp only [Matrix.mulVec, dotProduct]
      calc
        ∑ j : ι, H (b, a) j * x j = ∑ j ∈ S, H (b, a) j * x j := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : x j = 0 <;> simp [hj]
        _ = ∑ j ∈ S, H (b, a) j := Finset.sum_congr rfl fun j hj ↦ by
          rw [zmod2_ne_zero_iff_eq_one.mp (Finset.mem_filter.mp hj).2, mul_one]
    rw [hrow_S, ← Finset.insert_erase hj₀S,
      Finset.sum_insert (Finset.notMem_erase j₀ S), ha] at hrow
    by_contra hno
    push Not at hno
    have hzero_rest : ∑ j ∈ S.erase j₀, H (b, a) j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        by_contra hnz
        exact hno j hj a ha (zmod2_ne_zero_iff_eq_one.mp hnz)
    rw [hzero_rest, add_zero] at hrow
    exact one_ne_zero hrow
  choose f hf_mem a_wit ha_j₀ ha_fj using hhit
  have hfinj : Function.Injective (fun b : Fin γ ↦ (⟨f b, hf_mem b⟩ : S.erase j₀)) := by
    intro b₁ b₂ heq
    by_contra hb_ne
    have hfeq : f b₁ = f b₂ := congrArg Subtype.val heq
    have hj_ne : j₀ ≠ f b₁ := (Finset.mem_erase.mp (hf_mem b₁)).1.symm
    let r₁ : Fin γ × α := (b₁, a_wit b₁)
    let r₂ : Fin γ × α := (b₂, a_wit b₂)
    have hr_ne : r₁ ≠ r₂ := fun h ↦ hb_ne (congrArg Prod.fst h)
    have hsub : ({r₁, r₂} : Finset (Fin γ × α)) ⊆
        Finset.univ.filter (fun r ↦ H r j₀ = 1 ∧ H r (f b₁) = 1) := by
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr2
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_j₀ b₁, ha_fj b₁⟩
      · rw [Finset.mem_singleton.mp hr2]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_j₀ b₂, hfeq ▸ ha_fj b₂⟩
    have h2 : 2 ≤ #(Finset.univ.filter fun r : Fin γ × α ↦ H r j₀ = 1 ∧ H r (f b₁) = 1) := by
      simpa [Finset.card_pair hr_ne] using Finset.card_le_card hsub
    have h1 := hrc j₀ (f b₁) hj_ne
    omega
  have hcard_le : γ ≤ Fintype.card (S.erase j₀) := by
    rw [← Fintype.card_fin γ]
    exact Fintype.card_le_of_injective _ hfinj
  rw [Fintype.card_coe, Finset.card_erase_of_mem hj₀S] at hcard_le
  obtain ⟨m₁, hm₁⟩ := heven
  obtain ⟨m₂, hm₂⟩ := hS_even
  rw [← hwt, ← hScard]
  omega

/-- Binary `γ × ρ` block matrix of `α × α` permutation matrices specified by permutations
`σ : Fin γ → Fin ρ → Equiv.Perm α`. -/
def permBlockMatrix {α : Type*} [DecidableEq α] {γ ρ : ℕ}
    (σ : Fin γ → Fin ρ → Equiv.Perm α) :
    Matrix (Fin γ × α) (Fin ρ × α) (ZMod 2) :=
  Matrix.of fun ⟨b, a⟩ ⟨l, c⟩ ↦ if σ b l c = a then 1 else 0

/-- Definitional formula for `permBlockMatrix`. -/
theorem permBlockMatrix_def {α : Type*} [DecidableEq α] {γ ρ : ℕ}
    (σ : Fin γ → Fin ρ → Equiv.Perm α) :
    permBlockMatrix σ = Matrix.of fun ⟨b, a⟩ ⟨l, c⟩ ↦ if σ b l c = a then 1 else 0 := (rfl)

@[simp, grind =]
theorem permBlockMatrix_apply {α : Type*} [DecidableEq α] {γ ρ : ℕ}
    (σ : Fin γ → Fin ρ → Equiv.Perm α) (b : Fin γ) (a : α) (l : Fin ρ) (c : α) :
    permBlockMatrix σ (b, a) (l, c) = if σ b l c = a then 1 else 0 := (rfl)

/-- Specialization of `hammingMinDist_checkedBy_ge_of_block_weight_one_rc` to a `γ × ρ` block
matrix of `α × α` permutation matrices without 4-cycles. -/
theorem hammingMinDist_checkedBy_permBlockMatrix_ge
    {α : Type*} [Fintype α] [DecidableEq α] {γ ρ : ℕ}
    (σ : Fin γ → Fin ρ → Equiv.Perm α) (hγ1 : 1 ≤ γ) (heven : Even γ)
    (hrc : ∀ j₁ j₂ : Fin ρ × α, j₁ ≠ j₂ →
      #(Finset.univ.filter fun r : Fin γ × α ↦
        permBlockMatrix σ r j₁ = 1 ∧ permBlockMatrix σ r j₂ = 1) ≤ 1)
    (hne : (permBlockMatrix σ).checkedBy ≠ ⊥) :
    γ + 2 ≤ ((permBlockMatrix σ).checkedBy : Set (Fin ρ × α → ZMod 2)).hammingMinDist := by
  refine hammingMinDist_checkedBy_ge_of_block_weight_one_rc (permBlockMatrix σ) hγ1 heven
    (fun b ⟨l, c⟩ ↦ ⟨σ b l c, by simp, fun a ha ↦ ?_⟩) hrc hne
  simp only [permBlockMatrix_apply, ite_eq_left_iff, zero_ne_one, imp_false, not_not] at ha
  exact ha.symm

/-- Explicit `2 × 2` block matrix of `2 × 2` identity permutation matrices (`γ = 2` even,
containing 4-cycles). -/
def idPermBlockTwo : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (ZMod 2) :=
  permBlockMatrix fun _ _ ↦ Equiv.refl (Fin 2)

/-- Defining equation for `idPermBlockTwo`. -/
theorem idPermBlockTwo_def :
    idPermBlockTwo = permBlockMatrix fun _ _ ↦ Equiv.refl (Fin 2) := (rfl)

/-- Sharpness counterexample for the 4-cycle hypothesis in the block-permutation minimum-distance
bound: `idPermBlockTwo` is a `2 × 2` block matrix of `2 × 2` permutation matrices with `γ = 2`
even and `idPermBlockTwo.checkedBy ≠ ⊥`, yet `hammingMinDist = 2 < 4 = 2 + 2`. -/
theorem hammingMinDist_checkedBy_idPermBlockTwo :
    Even 2 ∧ idPermBlockTwo.checkedBy ≠ ⊥ ∧
      (idPermBlockTwo.checkedBy : Set (Fin 2 × Fin 2 → ZMod 2)).hammingMinDist = 2 := by
  let v : Fin 2 × Fin 2 → ZMod 2 := fun p ↦ if p.2 = 0 then 1 else 0
  have hv_mem : v ∈ idPermBlockTwo.checkedBy := by
    rw [Matrix.mem_checkedBy_iff]
    decide
  have hv_ne : v ≠ 0 := by
    intro h
    have : v (0, 0) = 0 := congrFun h (0, 0)
    exact one_ne_zero this
  have hne : idPermBlockTwo.checkedBy ≠ ⊥ := fun h ↦ hv_ne (by
    have hm : v ∈ (⊥ : TauCeti.LinearCode (ZMod 2) (Fin 2 × Fin 2)) := h ▸ hv_mem
    exact (Submodule.mem_bot (R := ZMod 2)).mp hm)
  have hub : (idPermBlockTwo.checkedBy : Set (Fin 2 × Fin 2 → ZMod 2)).hammingMinDist ≤ 2 := by
    have hwt : hammingNorm v = 2 := by decide
    exact (Set.hammingMinDist_le_hammingNorm idPermBlockTwo.checkedBy.zero_mem hv_mem
      hv_ne).trans_eq hwt
  have hlb : 2 ≤ (idPermBlockTwo.checkedBy : Set (Fin 2 × Fin 2 → ZMod 2)).hammingMinDist := by
    rw [TauCeti.LinearCode.two_le_hammingMinDist_iff_col_ne_zero hne
      idPermBlockTwo.isParityCheckMatrix_checkedBy]
    rintro ⟨l, c⟩ hj
    have h1 : idPermBlockTwo.col (l, c) (0, c) = 1 := by simp [idPermBlockTwo]
    rw [hj, Pi.zero_apply] at h1
    exact zero_ne_one h1
  exact ⟨⟨1, rfl⟩, hne, le_antisymm hub hlb⟩

end BlockPermutationLDPC

/-! ### 2. Exact Parameters for `[2, 2, 1]_q` and `[2, 1, 2]_q` Codes -/

section LengthTwoCodes

/-- For the trivial `[2, 2, 1]_q` code `C = ⊤ : LinearCode F (Fin 2)` (`q = p ^ r`), the binary
code checked by `mhParityCheckMatrix` has exact dimension `(p ^ r) ^ 2 - 2 * p ^ r + 1`. -/
theorem finrank_checkedBy_mhParityCheckMatrix_top_fin_two
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p r : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤)
    (eC : (⊤ : TauCeti.LinearCode F (Fin 2)) ≃ Fin ((p ^ r) ^ 2)) :
    Module.finrank (ZMod 2)
      (mhParityCheckMatrix hcard hα (⊤ : TauCeti.LinearCode F (Fin 2)) eC).checkedBy =
      (p ^ r) ^ 2 - 2 * p ^ r + 1 := by
  let C := (⊤ : TauCeti.LinearCode F (Fin 2))
  let _ : Fintype C := Fintype.ofEquiv _ eC.symm
  have hperm := isPermutationEquivalent_checkedBy_mhParityCheckMatrix_ksMatrix hcard hα C eC
  rw [← hperm.finrank_eq, Matrix.finrank_checkedBy]
  have hcardC : Fintype.card C = (p ^ r) ^ 2 := Fintype.card_congr eC |>.trans (Fintype.card_fin _)
  have hq2 : 2 ≤ p ^ r := hcard ▸ Fintype.one_lt_card
  have hker : LinearMap.ker (ksMatrix C).vecMulLinear =
      Submodule.span (ZMod 2) {fun _ : Fin 2 × F ↦ (1 : ZMod 2)} := by
    ext lam
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro hlam
      have hpair : ∀ x y : F, lam (0, x) + lam (1, y) = 0 := by
        intro x y
        let c : C := ⟨![x, y], trivial⟩
        have hc : ((ksMatrix C).vecMulLinear lam) c = 0 := congrFun hlam c
        change ∑ row : Fin 2 × F, lam row * ksMatrix C row c = 0 at hc
        rw [Fintype.sum_prod_type] at hc
        simp only [Fin.sum_univ_two, ksMatrix_apply] at hc
        have h0 : (∑ b : F, lam (0, b) * if c.1 0 = b then 1 else 0) = lam (0, x) := by
          rw [Finset.sum_eq_single x]
          · simp [c]
          · intro b _ hb; simp [c, Ne.symm hb]
          · exact fun hm ↦ False.elim (hm (Finset.mem_univ _))
        have h1 : (∑ b : F, lam (1, b) * if c.1 1 = b then 1 else 0) = lam (1, y) := by
          rw [Finset.sum_eq_single y]
          · simp [c]
          · intro b _ hb; simp [c, Ne.symm hb]
          · exact fun hm ↦ False.elim (hm (Finset.mem_univ _))
        rwa [h0, h1] at hc
      have heq_all : ∀ row : Fin 2 × F, lam row = lam (1, 0) := by
        rintro ⟨i, z⟩
        fin_cases i
        · exact CharTwo.add_eq_zero.mp (hpair z 0)
        · exact (CharTwo.add_eq_zero.mp (hpair 0 z)).symm.trans
            (CharTwo.add_eq_zero.mp (hpair 0 0))
      refine ⟨lam (1, 0), ?_⟩
      ext row
      simp [heq_all row]
    · rintro ⟨a, rfl⟩
      ext c
      change ∑ row : Fin 2 × F, (a • fun _ : Fin 2 × F ↦ (1 : ZMod 2)) row * ksMatrix C row c = 0
      rw [Fintype.sum_prod_type, Fin.sum_univ_two]
      simp [ksMatrix_apply, CharTwo.add_self_eq_zero]
  have h1_ne : (fun _ : Fin 2 × F ↦ (1 : ZMod 2)) ≠ 0 :=
    fun h ↦ one_ne_zero (congrFun h (0, 0))
  have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker (ksMatrix C).vecMulLinear) = 1 := by
    rw [hker, finrank_span_singleton h1_ne]
  have hrn := LinearMap.finrank_range_add_finrank_ker (ksMatrix C).vecMulLinear
  rw [← Matrix.generatedBy_def, Matrix.finrank_generatedBy, hker_dim,
    Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, hcard] at hrn
  have hrk : (ksMatrix C).rank = 2 * p ^ r - 1 := by omega
  have hsq : 2 * p ^ r ≤ (p ^ r) ^ 2 := by nlinarith
  rw [hcardC, hrk]
  omega

/-- For the trivial `[2, 2, 1]_q` code `C = ⊤ : LinearCode F (Fin 2)`, the binary code checked by
`mhParityCheckMatrix` has exact minimum Hamming distance `4`. -/
theorem hammingMinDist_checkedBy_mhParityCheckMatrix_top_fin_two
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p r : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤)
    (eC : (⊤ : TauCeti.LinearCode F (Fin 2)) ≃ Fin ((p ^ r) ^ 2)) :
    ((mhParityCheckMatrix hcard hα (⊤ : TauCeti.LinearCode F (Fin 2)) eC).checkedBy :
      Set (Fin ((p ^ r) ^ 2) → ZMod 2)).hammingMinDist = 4 := by
  classical
  let C := (⊤ : TauCeti.LinearCode F (Fin 2))
  let _ : Fintype C := Fintype.ofEquiv _ eC.symm
  have hperm := isPermutationEquivalent_checkedBy_mhParityCheckMatrix_ksMatrix hcard hα C eC
  rw [← hperm.hammingMinDist_eq]
  have hq2 : 2 ≤ p ^ r := hcard ▸ Fintype.one_lt_card
  have hne : (ksMatrix C).checkedBy ≠ ⊥ := by
    intro hbot
    have hdim := finrank_checkedBy_mhParityCheckMatrix_top_fin_two hcard hα eC
    rw [← hperm.finrank_eq, hbot, finrank_bot] at hdim
    have hsq : 2 * p ^ r < (p ^ r) ^ 2 + 1 := by nlinarith
    omega
  have hlb : 4 ≤ ((ksMatrix C).checkedBy : Set (C → ZMod 2)).hammingMinDist := by
    refine hammingMinDist_checkedBy_ge_of_block_weight_one_rc (ksMatrix C) (by omega) ⟨1, rfl⟩
      (fun b c ↦ ⟨c.1 b, by simp, fun a ha ↦ ?_⟩) (fun c₁ c₂ hc_ne ↦ ?_) hne
    · simp only [ksMatrix_apply, ite_eq_left_iff, zero_ne_one, imp_false, not_not] at ha
      exact ha.symm
    · rw [Finset.card_le_one_iff]
      intro r₁ r₂ hr₁ hr₂
      rcases r₁ with ⟨i₁, a₁⟩; rcases r₂ with ⟨i₂, a₂⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ksMatrix_apply, ite_eq_left_iff,
        zero_ne_one, imp_false, not_not] at hr₁ hr₂
      by_cases hi : i₁ = i₂
      · subst hi
        exact Prod.ext rfl (hr₁.1.symm.trans hr₂.1)
      · exfalso
        apply hc_ne
        ext j
        fin_cases j <;> fin_cases i₁ <;> fin_cases i₂ <;>
          first | exact False.elim (hi rfl)
                | exact hr₁.1.trans hr₁.2.symm
                | exact hr₂.1.trans hr₂.2.symm
  let w₀₀ : C := ⟨![0, 0], trivial⟩
  let w₁₁ : C := ⟨![1, 1], trivial⟩
  let w₀₁ : C := ⟨![0, 1], trivial⟩
  let w₁₀ : C := ⟨![1, 0], trivial⟩
  have h00_11 : w₀₀ ≠ w₁₁ := fun h ↦ zero_ne_one (congrFun (congrArg Subtype.val h) 0)
  have h00_01 : w₀₀ ≠ w₀₁ := fun h ↦ zero_ne_one (congrFun (congrArg Subtype.val h) 1)
  have h00_10 : w₀₀ ≠ w₁₀ := fun h ↦ zero_ne_one (congrFun (congrArg Subtype.val h) 0)
  have h11_01 : w₁₁ ≠ w₀₁ := fun h ↦ one_ne_zero (congrFun (congrArg Subtype.val h) 0)
  have h11_10 : w₁₁ ≠ w₁₀ := fun h ↦ one_ne_zero (congrFun (congrArg Subtype.val h) 1)
  have h01_10 : w₀₁ ≠ w₁₀ := fun h ↦ zero_ne_one (congrFun (congrArg Subtype.val h) 0)
  let S : Finset C := {w₀₀, w₁₁, w₀₁, w₁₀}
  let v : C → ZMod 2 := fun c ↦ if c ∈ S then 1 else 0
  have hScard : #S = 4 := by
    simp [S, h00_11, h00_01, h00_10, h11_01, h11_10, h01_10]
  have hv_wt : hammingNorm v = 4 := by
    have hflt : (Finset.univ.filter fun c : C ↦ v c ≠ 0) = S := by
      ext c; simp [v]
    change #(Finset.univ.filter fun c : C ↦ v c ≠ 0) = 4
    rw [hflt, hScard]
  have hv_ne : v ≠ 0 := fun h ↦ by simp [h] at hv_wt
  have hv_mem : v ∈ (ksMatrix C).checkedBy := by
    rw [Matrix.mem_checkedBy_iff]
    ext ⟨i, β⟩
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, v, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_mem, Finset.univ_inter]
    rw [Finset.sum_insert (by simp [h00_11, h00_01, h00_10]),
      Finset.sum_insert (by simp [h11_01, h11_10]),
      Finset.sum_insert (by simp [h01_10]), Finset.sum_singleton]
    fin_cases i <;>
      (by_cases hβ0 : β = 0; · subst hβ0; simp [ksMatrix_apply, w₀₀, w₁₁, w₀₁, w₁₀,
        CharTwo.add_self_eq_zero]
       by_cases hβ1 : β = 1; · subst hβ1; simp [ksMatrix_apply, w₀₀, w₁₁, w₀₁, w₁₀,
        CharTwo.add_self_eq_zero]
       simp [ksMatrix_apply, w₀₀, w₁₁, w₀₁, w₁₀, Ne.symm hβ0, Ne.symm hβ1])
  have hub : ((ksMatrix C).checkedBy : Set (C → ZMod 2)).hammingMinDist ≤ 4 :=
    (Set.hammingMinDist_le_hammingNorm (ksMatrix C).checkedBy.zero_mem hv_mem hv_ne).trans_eq hv_wt
  exact le_antisymm hub hlb

/-- For any `[2, 1, 2]_q` linear code `C : LinearCode F (Fin 2)`, `mhParityCheckMatrix` has full
column rank `p ^ r` and checks the zero binary code `⊥`. -/
theorem checkedBy_mhParityCheckMatrix_fin_two_of_hammingMinDist_eq_two
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p r : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (C : TauCeti.LinearCode F (Fin 2))
    (eC : C ≃ Fin ((p ^ r) ^ 1))
    (hd : (C : Set (Fin 2 → F)).hammingMinDist = 2) :
    (mhParityCheckMatrix hcard hα C eC).checkedBy = ⊥ ∧
      (mhParityCheckMatrix hcard hα C eC).rank = p ^ r := by
  let _ : Fintype C := Fintype.ofEquiv _ eC.symm
  have hks_bot : (ksMatrix C).checkedBy = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_
    ext c
    have hrow : (ksMatrix C *ᵥ x) (0, c.1 0) = 0 :=
      congrFun (Matrix.mem_checkedBy_iff.mp hx) (0, c.1 0)
    simp only [Matrix.mulVec, dotProduct, ksMatrix_apply] at hrow
    rw [Finset.sum_eq_single c] at hrow
    · simpa using hrow
    · intro c' _ hc'
      have hc'_val : c'.1 ≠ c.1 := fun h ↦ hc' (Subtype.ext h)
      have hdist : 2 ≤ hammingDist c'.1 c.1 :=
        hd.symm.trans_le (Set.hammingMinDist_le c'.2 c.2 hc'_val)
      have h0_ne : c'.1 0 ≠ c.1 0 := by
        intro heq0
        have hle1 : hammingDist c'.1 c.1 ≤ 1 := by
          rw [hammingDist]
          have hsub : (Finset.univ.filter fun j : Fin 2 ↦ c'.1 j ≠ c.1 j) ⊆ {1} := by
            intro j hj
            fin_cases j
            · exact False.elim ((Finset.mem_filter.mp hj).2 heq0)
            · simp
          exact (Finset.card_le_card hsub).trans (by simp)
        omega
      simp [h0_ne]
    · exact fun hm ↦ False.elim (hm (Finset.mem_univ _))
  have hmh_bot : (mhParityCheckMatrix hcard hα C eC).checkedBy = ⊥ := by
    rw [mhParityCheckMatrix_eq_reindex_ksMatrix, checkedBy_reindex, hks_bot, Submodule.map_bot]
  refine ⟨hmh_bot, ?_⟩
  let H := mhParityCheckMatrix hcard hα C eC
  have hchk := Matrix.finrank_checkedBy H
  rw [show H.checkedBy = ⊥ from hmh_bot, finrank_bot, Fintype.card_fin] at hchk
  have hpow : (p ^ r) ^ 1 = p ^ r := pow_one _
  have hle : H.rank ≤ (p ^ r) ^ 1 := by
    rw [← Matrix.finrank_generatedBy]
    simpa using Submodule.finrank_le H.generatedBy
  dsimp only [H] at hchk hle
  omega

end LengthTwoCodes

/-! ### 3. General Rank Upper Bound and Dimension Lower Bound -/

section DimensionLowerBound

/-- For `1 ≤ n`, the binary parity-check matrix `mhParityCheckMatrix` has rank over `ZMod 2` at
most `n * p ^ r - (n - 1)`. -/
theorem rank_mhParityCheckMatrix_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p r n k : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (C : TauCeti.LinearCode F (Fin n))
    (eC : C ≃ Fin ((p ^ r) ^ k)) (hn : 1 ≤ n) :
    (mhParityCheckMatrix hcard hα C eC).rank ≤ n * p ^ r - (n - 1) := by
  let H := mhParityCheckMatrix hcard hα C eC
  let blockInd : Fin n → (Fin n × Fin (p ^ r) → ZMod 2) :=
    fun i row ↦ if row.1 = i then 1 else 0
  have hblock_sum : ∀ (i : Fin n) (col : Fin ((p ^ r) ^ k)),
      (H.vecMulLinear (blockInd i)) col = 1 := by
    intro i col
    change ∑ row : Fin n × Fin (p ^ r), blockInd i row * H row col = 1
    rw [Fintype.sum_prod_type]
    have h1 : (∑ j : Fin n, ∑ b : Fin (p ^ r), blockInd i (j, b) * H (j, b) col) =
        ∑ b : Fin (p ^ r), H (i, b) col := by
      rw [Finset.sum_eq_single i]
      · simp [blockInd]
      · intro j _ hji; simp [blockInd, hji]
      · exact fun hm ↦ False.elim (hm (Finset.mem_univ _))
    rw [h1, Finset.sum_eq_single (pAryIndexEquiv hcard hα ((eC.symm col).1 i))]
    · simp [H, mhParityCheckMatrix_apply]
    · intro b _ hb
      have hne : (eC.symm col).1 i ≠ (pAryIndexEquiv hcard hα).symm b := fun h ↦
        hb (by rw [h, Equiv.apply_symm_apply])
      simp [H, mhParityCheckMatrix_apply, hne]
    · exact fun hm ↦ False.elim (hm (Finset.mem_univ _))
  let i₀ : Fin n := ⟨0, hn⟩
  let iSucc : Fin (n - 1) → Fin n := fun j ↦ ⟨j.1 + 1, by omega⟩
  let w : Fin (n - 1) → LinearMap.ker H.vecMulLinear := fun j ↦
    ⟨blockInd i₀ + blockInd (iSucc j), LinearMap.mem_ker.mpr <| by
      ext col
      rw [map_add, Pi.add_apply, hblock_sum i₀ col, hblock_sum (iSucc j) col,
        CharTwo.add_self_eq_zero, Pi.zero_apply]⟩
  have hli : LinearIndependent (ZMod 2) w := by
    rw [Fintype.linearIndependent_iff]
    intro g hsum j₀
    let b₀ : Fin (p ^ r) := ⟨0, pow_pos (Fact.out : Nat.Prime p).pos r⟩
    have heval := congrFun (congrArg Subtype.val hsum) (iSucc j₀, b₀)
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
      w, Pi.add_apply, smul_eq_mul, Submodule.coe_zero, Pi.zero_apply] at heval
    rw [Finset.sum_eq_single j₀] at heval
    · have hi0 : (iSucc j₀).1 ≠ 0 := by dsimp [iSucc]; omega
      have h0 : blockInd i₀ (iSucc j₀, b₀) = 0 := by simp [blockInd, i₀, Fin.ext_iff, hi0]
      have h1 : blockInd (iSucc j₀) (iSucc j₀, b₀) = 1 := by simp [blockInd]
      simpa [h0, h1] using heval
    · intro j _ hjj₀
      have hi0 : (iSucc j₀).1 ≠ 0 := by dsimp [iSucc]; omega
      have hij : iSucc j₀ ≠ iSucc j := fun h ↦
        hjj₀ (Fin.ext (by simpa [iSucc] using (congrArg Fin.val h).symm))
      have h0 : blockInd i₀ (iSucc j₀, b₀) = 0 := by simp [blockInd, i₀, Fin.ext_iff, hi0]
      have h1 : blockInd (iSucc j) (iSucc j₀, b₀) = 0 := by simp [blockInd, hij]
      simp [h0, h1]
    · exact fun hm ↦ False.elim (hm (Finset.mem_univ _))
  have hker_ge : n - 1 ≤ Module.finrank (ZMod 2) (LinearMap.ker H.vecMulLinear) := by
    simpa [Fintype.card_fin] using hli.fintype_card_le_finrank
  have hrn := LinearMap.finrank_range_add_finrank_ker H.vecMulLinear
  rw [← Matrix.generatedBy_def, Matrix.finrank_generatedBy, Module.finrank_fintype_fun_eq_card,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hrn
  change H.rank ≤ n * p ^ r - (n - 1)
  omega

/-- Additive form of the dimension lower bound for `1 ≤ n`:
`(p ^ r) ^ k ≤ Module.finrank (ZMod 2) H.checkedBy + (n * p ^ r - (n - 1))`. -/
theorem le_finrank_checkedBy_mhParityCheckMatrix_add
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p r n k : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (C : TauCeti.LinearCode F (Fin n))
    (eC : C ≃ Fin ((p ^ r) ^ k)) (hn : 1 ≤ n) :
    (p ^ r) ^ k ≤
      Module.finrank (ZMod 2) (mhParityCheckMatrix hcard hα C eC).checkedBy +
        (n * p ^ r - (n - 1)) := by
  let H := mhParityCheckMatrix hcard hα C eC
  have hrk := rank_mhParityCheckMatrix_le hcard hα C eC hn
  have hchk := Matrix.finrank_checkedBy H
  rw [Fintype.card_fin] at hchk
  have hle : H.rank ≤ (p ^ r) ^ k := by
    rw [← Matrix.finrank_generatedBy]
    simpa using Submodule.finrank_le H.generatedBy
  dsimp only [H] at hchk hle
  omega

/-- Dimension lower bound for `(mhParityCheckMatrix hcard hα C eC).checkedBy` when `1 ≤ n`. -/
theorem finrank_checkedBy_mhParityCheckMatrix_ge
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p r n k : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (C : TauCeti.LinearCode F (Fin n))
    (eC : C ≃ Fin ((p ^ r) ^ k)) (hn : 1 ≤ n) :
    (p ^ r) ^ k - (n * p ^ r - (n - 1)) ≤
      Module.finrank (ZMod 2) (mhParityCheckMatrix hcard hα C eC).checkedBy := by
  have h := le_finrank_checkedBy_mhParityCheckMatrix_add hcard hα C eC hn
  omega

end DimensionLowerBound

/-! ### 4. Minimum Distance Corollaries and `RM(4, 2, 2)` Analysis -/

section MinDistAndReedMuller

private lemma four_le_hammingMinDist_checkedBy_ksMatrix
    {F ι : Type*} [Field F] [Finite F] [DecidableEq F] [Finite ι] [Nonempty ι]
    (C : TauCeti.LinearCode F ι) [Fintype C] (hne : (ksMatrix C).checkedBy ≠ ⊥) :
    4 ≤ ((ksMatrix C).checkedBy : Set (C → ZMod 2)).hammingMinDist := by
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Fintype ι := Fintype.ofFinite ι
  have hdisj : IsDisjunct 1 (ksMatrix C) := by
    apply isDisjunct_ksMatrix
    intro S c₀ hS hc₀
    by_cases hemp : S = ∅
    · subst hemp
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      exact ⟨i₀, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
    · have hcard1 : #S = 1 := by
        have hpos : 0 < #S := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hemp)
        omega
      obtain ⟨c₁, rfl⟩ := Finset.card_eq_one.mp hcard1
      have hne_c : c₁.1 ≠ c₀.1 := fun h ↦ hc₀ (Finset.mem_singleton.mpr (Subtype.ext h).symm)
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hne_c
      exact ⟨i, fun c hc ↦ (Finset.mem_singleton.mp hc) ▸ hi⟩
  have h3 : 3 ≤ ((ksMatrix C).checkedBy : Set (C → ZMod 2)).hammingMinDist :=
    hammingMinDist_checkedBy_ge_of_isDisjunct hdisj hne
  have hne_add : (ksMatrix C).checkedBy.toAddSubgroup ≠ ⊥ :=
    fun h ↦ hne (Submodule.toAddSubgroup_injective h)
  obtain ⟨x, hx_mem, -, hwt⟩ := Set.exists_hammingNorm_eq_hammingMinDist hne_add
  rw [Submodule.mem_toAddSubgroup] at hx_mem
  rw [Submodule.coe_toAddSubgroup] at hwt
  obtain ⟨m, hm⟩ := even_hammingNorm_of_mem_checkedBy_ksMatrix hx_mem
  omega

private lemma isPermutationEquivalent_checkedBy_ksMatrix_reindex
    {F ι κ : Type*} [Field F] [DecidableEq F]
    (C : TauCeti.LinearCode F ι) [Fintype C] (e : κ ≃ ι) :
    let _ : Fintype (TauCeti.reindex C e) :=
      Fintype.ofEquiv C
        (TauCeti.permutationCodeEquiv e.symm (TauCeti.reindex_def C e).symm).toEquiv
    TauCeti.IsPermutationEquivalent (ksMatrix C).checkedBy
      (ksMatrix (TauCeti.reindex C e)).checkedBy := by
  let eCode : C ≃ₗ[F] TauCeti.reindex C e :=
    TauCeti.permutationCodeEquiv e.symm (TauCeti.reindex_def C e).symm
  let _ : Fintype (TauCeti.reindex C e) := Fintype.ofEquiv C eCode.toEquiv
  rw [TauCeti.isPermutationEquivalent_iff]
  refine ⟨eCode.toEquiv, ?_⟩
  have hmat : ksMatrix (TauCeti.reindex C e) =
      Matrix.reindex (Equiv.prodCongr e.symm (Equiv.refl F)) eCode.toEquiv (ksMatrix C) := by
    ext ⟨j, β⟩ y
    have hy : (eCode.symm y).1 (e j) = y.1 j := by
      have hcoe := congrFun (TauCeti.coe_permutationCodeEquiv_symm_apply e.symm
        (TauCeti.reindex_def C e).symm y) (e j)
      simpa only [LinearMap.funLeft_apply, Equiv.symm_apply_apply] using hcoe
    simp [ksMatrix_apply, hy]
  rw [hmat, checkedBy_reindex]

/-- General disjunct minimum-distance bound for `mhParityCheckMatrix`: when `d ≤ hammingMinDist`,
`d < n`, and `checkedBy ≠ ⊥`, the binary code has minimum distance at least
`(n - 1) / (n - d) + 2`. -/
theorem hammingMinDist_checkedBy_mhParityCheckMatrix_ge_div
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p r n k d : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (C : TauCeti.LinearCode F (Fin n))
    (eC : C ≃ Fin ((p ^ r) ^ k))
    (hd : d ≤ (C : Set (Fin n → F)).hammingMinDist) (hd_lt : d < n)
    (hne : (mhParityCheckMatrix hcard hα C eC).checkedBy ≠ ⊥) :
    (n - 1) / (n - d) + 2 ≤
      ((mhParityCheckMatrix hcard hα C eC).checkedBy :
        Set (Fin ((p ^ r) ^ k) → ZMod 2)).hammingMinDist :=
  hammingMinDist_checkedBy_ge_of_isDisjunct
    (isDisjunct_mhParityCheckMatrix hcard hα C eC hd hd_lt) hne

/-- Sharp even-`n` minimum-distance bound for `mhParityCheckMatrix`: when `1 ≤ n`, `Even n`,
`n - 1 ≤ (C : Set (Fin n → F)).hammingMinDist`, and `checkedBy ≠ ⊥`, the binary code has minimum
distance at least `n + 2`. -/
theorem hammingMinDist_checkedBy_mhParityCheckMatrix_ge_add_two_of_even
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p r n k : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (C : TauCeti.LinearCode F (Fin n))
    (eC : C ≃ Fin ((p ^ r) ^ k)) (hn : 1 ≤ n) (heven : Even n)
    (hd : n - 1 ≤ (C : Set (Fin n → F)).hammingMinDist)
    (hne : (mhParityCheckMatrix hcard hα C eC).checkedBy ≠ ⊥) :
    n + 2 ≤
      ((mhParityCheckMatrix hcard hα C eC).checkedBy :
        Set (Fin ((p ^ r) ^ k) → ZMod 2)).hammingMinDist := by
  let H := mhParityCheckMatrix hcard hα C eC
  refine hammingMinDist_checkedBy_ge_of_block_weight_one_rc H hn heven
    (fun i col ↦ ⟨pAryIndexEquiv hcard hα ((eC.symm col).1 i), by simp [H], fun b hb ↦ ?_⟩)
    (fun col₁ col₂ hcol_ne ↦ ?_) hne
  · simp only [H, mhParityCheckMatrix_apply, ite_eq_left_iff, zero_ne_one, imp_false,
      not_not] at hb
    rw [hb, Equiv.apply_symm_apply]
  · rw [Finset.card_le_one_iff]
    intro r₁ r₂ hr₁ hr₂
    rcases r₁ with ⟨i₁, b₁⟩; rcases r₂ with ⟨i₂, b₂⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, H, mhParityCheckMatrix_apply,
      ite_eq_left_iff, zero_ne_one, imp_false, not_not] at hr₁ hr₂
    by_cases hi : i₁ = i₂
    · subst hi
      exact Prod.ext rfl ((pAryIndexEquiv hcard hα).symm.injective (hr₁.1.symm.trans hr₂.1))
    · exfalso
      have hc_ne : (eC.symm col₁).1 ≠ (eC.symm col₂).1 := fun h ↦
        hcol_ne (eC.symm.injective (Subtype.ext h))
      have hdist_ge : n - 1 ≤ hammingDist (eC.symm col₁).1 (eC.symm col₂).1 :=
        hd.trans (Set.hammingMinDist_le (eC.symm col₁).2 (eC.symm col₂).2 hc_ne)
      have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (fun i ↦ (eC.symm col₁).1 i = (eC.symm col₂).1 i)
      rw [Finset.card_univ, Fintype.card_fin] at hpart
      have hsub : ({i₁, i₂} : Finset (Fin n)) ⊆
          Finset.univ.filter (fun i ↦ (eC.symm col₁).1 i = (eC.symm col₂).1 i) := by
        intro i hi_mem
        rcases Finset.mem_insert.mp hi_mem with rfl | hi2
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₁.1.trans hr₁.2.symm⟩
        · rw [Finset.mem_singleton.mp hi2]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₂.1.trans hr₂.2.symm⟩
      have h2 : 2 ≤ #(Finset.univ.filter fun i : Fin n ↦
          (eC.symm col₁).1 i = (eC.symm col₂).1 i) := by
        simpa [Finset.card_pair hi] using Finset.card_le_card hsub
      change #(Finset.univ.filter fun i : Fin n ↦
          (eC.symm col₁).1 i = (eC.symm col₂).1 i) +
        hammingDist (eC.symm col₁).1 (eC.symm col₂).1 = n at hpart
      omega

/-- Over any 4-element field `F`, the generalized Reed–Muller code `RM(4, 2, 2)`
(`TauCeti.reedMullerCode F 2 2`) has exact `F`-dimension `6`. -/
theorem finrank_reedMullerCode_four_two_two {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 2 ^ 2) :
    Module.finrank F (TauCeti.reedMullerCode F 2 2) = 6 := by
  rw [TauCeti.finrank_reedMullerCode, hcard, TauCeti.reducedExponents_def]
  decide

/-- Parameters and sharpness analysis for `RM(4, 2, 2)` (`p = 2, r = 2, n = 16, k = 6`): the binary
code checked by `mhParityCheckMatrix` has dimension at least `4047` and exact minimum Hamming
distance `4` (strictly less than `2 ^ (2 - 1) * 16 + 2 = 34`). -/
theorem finrank_and_hammingMinDist_checkedBy_rm_four_two_two
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (hcard : Fintype.card F = 2 ^ 2) {α : Fˣ} (hα : Subgroup.zpowers α = ⊤)
    (ePts : Fin 16 ≃ (Fin 2 → F))
    (eC : TauCeti.reindex (TauCeti.reedMullerCode F 2 2) ePts ≃ Fin ((2 ^ 2) ^ 6)) :
    let H := mhParityCheckMatrix hcard hα
      (TauCeti.reindex (TauCeti.reedMullerCode F 2 2) ePts) eC
    4047 ≤ Module.finrank (ZMod 2) H.checkedBy ∧
      (H.checkedBy : Set (Fin ((2 ^ 2) ^ 6) → ZMod 2)).hammingMinDist = 4 ∧
      (H.checkedBy : Set (Fin ((2 ^ 2) ^ 6) → ZMod 2)).hammingMinDist <
        2 ^ (2 - 1) * 16 + 2 := by
  classical
  let RM := TauCeti.reedMullerCode F 2 2
  let RM' := TauCeti.reindex RM ePts
  let H := mhParityCheckMatrix hcard hα RM' eC
  have hdim_ge : 4047 ≤ Module.finrank (ZMod 2) H.checkedBy := by
    have h := finrank_checkedBy_mhParityCheckMatrix_ge hcard hα RM' eC (by omega)
    have hnum : (2 ^ 2) ^ 6 - (16 * 2 ^ 2 - (16 - 1)) = 4047 := by decide
    rwa [hnum] at h
  let _ : Fintype RM := Fintype.ofFinite RM
  let eCode : RM ≃ₗ[F] RM' :=
    TauCeti.permutationCodeEquiv ePts.symm (TauCeti.reindex_def RM ePts).symm
  let _ : Fintype RM' := Fintype.ofEquiv RM eCode.toEquiv
  have hperm : TauCeti.IsPermutationEquivalent (ksMatrix RM).checkedBy H.checkedBy :=
    (isPermutationEquivalent_checkedBy_ksMatrix_reindex RM ePts).trans
      (isPermutationEquivalent_checkedBy_mhParityCheckMatrix_ksMatrix hcard hα RM' eC)
  have hne : (ksMatrix RM).checkedBy ≠ ⊥ := by
    intro hbot
    have hfin := hperm.finrank_eq
    rw [hbot, finrank_bot] at hfin
    omega
  have hlb : 4 ≤ ((ksMatrix RM).checkedBy : Set (RM → ZMod 2)).hammingMinDist :=
    four_le_hammingMinDist_checkedBy_ksMatrix RM hne
  have hF4 : Nat.card F = 4 := by rw [Nat.card_eq_fintype_card, hcard]; norm_num
  obtain ⟨ω, hω⟩ := TauCeti.exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four hF4
  have hω_tr : ω ^ 2 + ω = 1 :=
    CharTwo.add_eq_zero.mp (by simpa [add_assoc] using hω)
  have htr01 : ∀ z : F, z ^ 2 + z = 0 ∨ z ^ 2 + z = 1 := by
    intro z
    have hmem : z ∈ ({0, 1, ω, ω ^ 2} : Finset F) := by
      rw [← TauCeti.univ_eq_zero_one_root_sq hF4 hω]
      exact Finset.mem_univ z
    rcases Finset.mem_insert.mp hmem with rfl | hmem
    · left; simp
    rcases Finset.mem_insert.mp hmem with rfl | hmem
    · left; simp [CharTwo.add_self_eq_zero]
    rcases Finset.mem_insert.mp hmem with rfl | hmem
    · right; exact hω_tr
    · rw [Finset.mem_singleton.mp hmem]
      right
      exact CharTwo.add_eq_zero.mp (TauCeti.sq_sq_add_sq_add_one_eq_zero hω)
  have hm00 : TauCeti.monomialFun F (![0, 0] : Fin 2 → ℕ) ∈ RM :=
    TauCeti.monomialFun_mem_reedMullerCode_of_sum_le F (r := 2) (by decide)
  have hm10 : TauCeti.monomialFun F (![1, 0] : Fin 2 → ℕ) ∈ RM :=
    TauCeti.monomialFun_mem_reedMullerCode_of_sum_le F (r := 2) (by decide)
  have hm20 : TauCeti.monomialFun F (![2, 0] : Fin 2 → ℕ) ∈ RM :=
    TauCeti.monomialFun_mem_reedMullerCode_of_sum_le F (r := 2) (by decide)
  let c₀ : RM := 0
  let c₁ : RM := ⟨TauCeti.monomialFun F ![0, 0], hm00⟩
  let c₂ : RM := ⟨TauCeti.monomialFun F ![2, 0] + TauCeti.monomialFun F ![1, 0],
    Submodule.add_mem _ hm20 hm10⟩
  let c₃ : RM := c₂ + c₁
  have hc₁_apply : ∀ x : Fin 2 → F, c₁.1 x = 1 := fun x ↦ by
    simp [c₁, TauCeti.monomialFun_apply, Fin.prod_univ_two]
  have hc₂_apply : ∀ x : Fin 2 → F, c₂.1 x = x 0 ^ 2 + x 0 := fun x ↦ by
    simp [c₂, TauCeti.monomialFun_apply, Fin.prod_univ_two]
  have hc₃_apply : ∀ x : Fin 2 → F, c₃.1 x = x 0 ^ 2 + x 0 + 1 := fun x ↦ by
    change c₂.1 x + c₁.1 x = _
    rw [hc₂_apply, hc₁_apply]
  have h01 : c₀ ≠ c₁ := fun h ↦ by
    have := congrFun (congrArg Subtype.val h) 0; simp [c₀, hc₁_apply] at this
  have h02 : c₀ ≠ c₂ := fun h ↦ by
    have := congrFun (congrArg Subtype.val h) ![ω, 0]; simp [c₀, hc₂_apply, hω_tr] at this
  have h03 : c₀ ≠ c₃ := fun h ↦ by
    have := congrFun (congrArg Subtype.val h) 0; simp [c₀, hc₃_apply] at this
  have h12 : c₁ ≠ c₂ := fun h ↦ by
    have := congrFun (congrArg Subtype.val h) 0; simp [hc₁_apply, hc₂_apply] at this
  have h13 : c₁ ≠ c₃ := fun h ↦ by
    have := congrFun (congrArg Subtype.val h) ![ω, 0]
    simp [hc₁_apply, hc₃_apply, hω_tr, CharTwo.add_self_eq_zero] at this
  have h23 : c₂ ≠ c₃ := fun h ↦ by
    have := congrFun (congrArg Subtype.val h) 0; simp [hc₂_apply, hc₃_apply] at this
  let S : Finset RM := {c₀, c₁, c₂, c₃}
  let v : RM → ZMod 2 := fun c ↦ if c ∈ S then 1 else 0
  have hv_wt : hammingNorm v = 4 := by
    have hflt : (Finset.univ.filter fun c : RM ↦ v c ≠ 0) = S := by ext c; simp [v]
    change #(Finset.univ.filter fun c : RM ↦ v c ≠ 0) = 4
    rw [hflt]
    simp [S, h01, h02, h03, h12, h13, h23]
  have hv_ne : v ≠ 0 := fun h ↦ by simp [h] at hv_wt
  have hv_mem : v ∈ (ksMatrix RM).checkedBy := by
    rw [Matrix.mem_checkedBy_iff]
    ext ⟨x, β⟩
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, v, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_mem, Finset.univ_inter]
    rw [Finset.sum_insert (by simp [h01, h02, h03]),
      Finset.sum_insert (by simp [h12, h13]),
      Finset.sum_insert (by simp [h23]), Finset.sum_singleton]
    rcases htr01 (x 0) with hx0 | hx1
    · by_cases hβ0 : β = 0
      · subst hβ0
        simp [ksMatrix_apply, c₀, hc₁_apply, hc₂_apply, hc₃_apply, hx0, CharTwo.add_self_eq_zero]
      · by_cases hβ1 : β = 1
        · subst hβ1
          simp [ksMatrix_apply, c₀, hc₁_apply, hc₂_apply, hc₃_apply, hx0, CharTwo.add_self_eq_zero]
        · simp [ksMatrix_apply, c₀, hc₁_apply, hc₂_apply, hc₃_apply, hx0, Ne.symm hβ0, Ne.symm hβ1]
    · by_cases hβ0 : β = 0
      · subst hβ0
        simp [ksMatrix_apply, c₀, hc₁_apply, hc₂_apply, hc₃_apply, hx1, CharTwo.add_self_eq_zero]
      · by_cases hβ1 : β = 1
        · subst hβ1
          simp [ksMatrix_apply, c₀, hc₁_apply, hc₂_apply, hc₃_apply, hx1, CharTwo.add_self_eq_zero]
        · simp [ksMatrix_apply, c₀, hc₁_apply, hc₂_apply, hc₃_apply, hx1,
            CharTwo.add_self_eq_zero, Ne.symm hβ0, Ne.symm hβ1]
  have hub : ((ksMatrix RM).checkedBy : Set (RM → ZMod 2)).hammingMinDist ≤ 4 :=
    (Set.hammingMinDist_le_hammingNorm (ksMatrix RM).checkedBy.zero_mem hv_mem hv_ne).trans_eq hv_wt
  have hd_eq : (H.checkedBy : Set (Fin ((2 ^ 2) ^ 6) → ZMod 2)).hammingMinDist = 4 := by
    rw [← hperm.hammingMinDist_eq]
    exact le_antisymm hub hlb
  exact ⟨hdim_ge, hd_eq, by rw [hd_eq]; decide⟩

end MinDistAndReedMuller

/-! ### 5. Even-Characteristic Reed–Solomon Codes and Exact `𝔽_4` Parameters -/

section EvenCharReedSolomon

/-- Over a binary extension field `F` of size `2 ^ r` (`CharP F 2`), for any `[n, 2, n - 1]_{2^r}`
Reed–Solomon code with `2 < n` and nonzero evaluation points `β : Fin n → F`, the binary code
checked by `mhParityCheckMatrix` contains a nonzero codeword of Hamming weight `2 ^ r`. -/
theorem exists_mem_checkedBy_mhParityCheckMatrix_reedSolomon_two_pow
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    {r n : ℕ} (hcard : Fintype.card F = 2 ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤)
    {β : Fin n → F} (hβ : Function.Injective β) (hβ0 : ∀ i, β i ≠ 0) (hn2 : 2 < n)
    (eC : TauCeti.reedSolomonCode β 2 ≃ Fin ((2 ^ r) ^ 2)) :
    ∃ v ∈ (mhParityCheckMatrix hcard hα (TauCeti.reedSolomonCode β 2) eC).checkedBy,
      v ≠ 0 ∧ hammingNorm v = 2 ^ r := by
  classical
  let C := TauCeti.reedSolomonCode β 2
  let _ : Fintype C := Fintype.ofEquiv _ eC.symm
  have hp_mem : ∀ b : F,
      Polynomial.C b * Polynomial.X - Polynomial.C (b ^ 2) ∈ Polynomial.degreeLT F 2 := by
    intro b
    have hX : (Polynomial.X : F[X]) ∈ Polynomial.degreeLT F 2 := by
      rw [Polynomial.mem_degreeLT, Polynomial.degree_X]
      norm_num
    have h1 : (1 : F[X]) ∈ Polynomial.degreeLT F 2 := by
      rw [Polynomial.mem_degreeLT, Polynomial.degree_one]
      norm_num
    have hbX : Polynomial.C b * Polynomial.X ∈ Polynomial.degreeLT F 2 := by
      simpa [Polynomial.smul_eq_C_mul] using Submodule.smul_mem _ b hX
    have hb2 : Polynomial.C (b ^ 2) ∈ Polynomial.degreeLT F 2 := by
      rw [← mul_one (Polynomial.C (b ^ 2)), ← Polynomial.smul_eq_C_mul]
      exact Submodule.smul_mem _ (b ^ 2) h1
    exact Submodule.sub_mem _ hbX hb2
  let cw : F → C := fun b ↦
    ⟨fun i ↦ b * β i - b ^ 2,
      TauCeti.mem_reedSolomonCode.mpr ⟨Polynomial.C b * Polynomial.X - Polynomial.C (b ^ 2),
        hp_mem b, fun i ↦ by simp⟩⟩
  have hcw_inj : Function.Injective cw := by
    intro b₁ b₂ heq
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    have hi01 : β i₀ ≠ β i₁ := fun h ↦ by
      have := hβ h
      simpa [i₀, i₁] using congrArg Fin.val this
    have he0 : b₁ * β i₀ - b₁ ^ 2 = b₂ * β i₀ - b₂ ^ 2 :=
      congrFun (congrArg Subtype.val heq) i₀
    have he1 : b₁ * β i₁ - b₁ ^ 2 = b₂ * β i₁ - b₂ ^ 2 :=
      congrFun (congrArg Subtype.val heq) i₁
    have hmul : (b₁ - b₂) * (β i₀ - β i₁) = 0 := by
      calc (b₁ - b₂) * (β i₀ - β i₁)
          = (b₁ * β i₀ - b₁ ^ 2 - (b₂ * β i₀ - b₂ ^ 2)) -
              (b₁ * β i₁ - b₁ ^ 2 - (b₂ * β i₁ - b₂ ^ 2)) := by ring
        _ = 0 := by rw [he0, he1, sub_self, sub_self, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hi01))
  let S : Finset C := Finset.univ.image cw
  let vKS : C → ZMod 2 := fun c ↦ if c ∈ S then 1 else 0
  have hvKS_wt : hammingNorm vKS = 2 ^ r := by
    have hflt : (Finset.univ.filter fun c : C ↦ vKS c ≠ 0) = S := by ext c; simp [vKS]
    change #(Finset.univ.filter fun c : C ↦ vKS c ≠ 0) = 2 ^ r
    rw [hflt, Finset.card_image_of_injective _ hcw_inj, Finset.card_univ, hcard]
  have hvKS_mem : vKS ∈ (ksMatrix C).checkedBy := by
    rw [Matrix.mem_checkedBy_iff]
    ext ⟨i, y⟩
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, vKS, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_mem, Finset.univ_inter, S]
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hcw_inj h)]
    let T : Finset F := Finset.univ.filter fun b : F ↦ b * β i - b ^ 2 = y
    have hsum_T : (∑ b : F, ksMatrix C (i, y) (cw b)) = ((#T : ℕ) : ZMod 2) := by
      simp only [ksMatrix_apply, cw, T, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        mul_one]
    rw [hsum_T]
    by_cases hT : T.Nonempty
    · obtain ⟨b₀, hb₀⟩ := hT
      have hb₀_eq : b₀ * β i - b₀ ^ 2 = y := (Finset.mem_filter.mp hb₀).2
      have hT_pair : T = {b₀, b₀ + β i} := by
        ext b
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        rw [← hb₀_eq]
        constructor
        · intro h
          have hadd : (b * β i - b ^ 2) + (b₀ * β i - b₀ ^ 2) = 0 := by
            rw [h, CharTwo.add_self_eq_zero]
          have hfac : (b + b₀) * (b + b₀ + β i) = 0 := by
            have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
            calc (b + b₀) * (b + b₀ + β i)
                = (b * β i + b ^ 2) + (b₀ * β i + b₀ ^ 2) + 2 * b * b₀ := by ring
              _ = (b * β i - b ^ 2) + (b₀ * β i - b₀ ^ 2) := by
                  simp [h2, CharTwo.sub_eq_add]
              _ = 0 := hadd
          rcases mul_eq_zero.mp hfac with h1 | h2
          · exact Or.inl (CharTwo.add_eq_zero.mp h1)
          · rw [add_assoc] at h2
            exact Or.inr (CharTwo.add_eq_zero.mp h2)
        · rintro (rfl | rfl)
          · rfl
          · have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
            calc (b₀ + β i) * β i - (b₀ + β i) ^ 2
                = (b₀ * β i + b₀ ^ 2) + (β i ^ 2 + β i ^ 2) + (2 : F) * (b₀ * β i) := by
                  simp only [CharTwo.sub_eq_add]; ring
              _ = b₀ * β i - b₀ ^ 2 := by
                  rw [CharTwo.add_self_eq_zero, h2, zero_mul, add_zero, add_zero,
                    ← CharTwo.sub_eq_add]
      have hpair_ne : b₀ ≠ b₀ + β i := fun h ↦
        hβ0 i (by simpa using congrArg (· + b₀) h.symm)
      rw [hT_pair, Finset.card_pair hpair_ne]
      decide
    · rw [Finset.not_nonempty_iff_eq_empty.mp hT]
      simp
  let v : Fin ((2 ^ r) ^ 2) → ZMod 2 := fun col ↦ vKS (eC.symm col)
  have hv_mem : v ∈ (mhParityCheckMatrix hcard hα C eC).checkedBy := by
    rw [mhParityCheckMatrix_eq_reindex_ksMatrix, checkedBy_reindex, Submodule.mem_map]
    exact ⟨vKS, hvKS_mem, rfl⟩
  have hv_wt : hammingNorm v = 2 ^ r := by
    have hbij : #(Finset.univ.filter fun col : Fin ((2 ^ r) ^ 2) ↦ v col ≠ 0) =
        #(Finset.univ.filter fun c : C ↦ vKS c ≠ 0) :=
      Finset.card_bij (fun col _ ↦ eC.symm col)
        (fun col hcol ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hcol).2⟩)
        (fun _ _ _ _ h ↦ eC.symm.injective h)
        (fun c hc ↦ ⟨eC c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [v] using (Finset.mem_filter.mp hc).2⟩, eC.symm_apply_apply c⟩)
    exact hbij.trans hvKS_wt
  have hv_ne : v ≠ 0 := by
    intro h0
    have hp : 0 < 2 ^ r := pow_pos (by omega) r
    simp [h0] at hv_wt
    omega
  exact ⟨v, hv_mem, hv_ne, hv_wt⟩

/-- Upper bound `hammingMinDist ≤ 2 ^ r` (and non-triviality `checkedBy ≠ ⊥`) for `[n, 2, n - 1]`
Reed–Solomon codes over `𝔽_{2^r}` with `2 < n` and nonzero evaluation points. -/
theorem hammingMinDist_checkedBy_mhParityCheckMatrix_reedSolomon_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    {r n : ℕ} (hcard : Fintype.card F = 2 ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤)
    {β : Fin n → F} (hβ : Function.Injective β) (hβ0 : ∀ i, β i ≠ 0) (hn2 : 2 < n)
    (eC : TauCeti.reedSolomonCode β 2 ≃ Fin ((2 ^ r) ^ 2)) :
    (mhParityCheckMatrix hcard hα (TauCeti.reedSolomonCode β 2) eC).checkedBy ≠ ⊥ ∧
      ((mhParityCheckMatrix hcard hα (TauCeti.reedSolomonCode β 2) eC).checkedBy :
        Set (Fin ((2 ^ r) ^ 2) → ZMod 2)).hammingMinDist ≤ 2 ^ r := by
  obtain ⟨v, hv_mem, hv_ne, hv_wt⟩ :=
    exists_mem_checkedBy_mhParityCheckMatrix_reedSolomon_two_pow hcard hα hβ hβ0 hn2 eC
  have hne : (mhParityCheckMatrix hcard hα (TauCeti.reedSolomonCode β 2) eC).checkedBy ≠ ⊥ :=
    fun hbot ↦ hv_ne ((Submodule.mem_bot (R := ZMod 2)).mp (hbot ▸ hv_mem))
  exact ⟨hne, (Set.hammingMinDist_le_hammingNorm
    (mhParityCheckMatrix hcard hα (TauCeti.reedSolomonCode β 2) eC).checkedBy.zero_mem
    hv_mem hv_ne).trans_eq hv_wt⟩

/-- Exact minimum distance `2 ^ r` and dimension lower bound `2 * 2 ^ r - 2` for
`[2 ^ r - 1, 2, 2 ^ r - 2]_{2^r}` Reed–Solomon codes (`2 ≤ r`) with nonzero evaluation points. -/
theorem finrank_and_hammingMinDist_mhParityCheckMatrix_rs_two_pow_sub_one
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    {r : ℕ} (hr : 2 ≤ r) (hcard : Fintype.card F = 2 ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤)
    {β : Fin (2 ^ r - 1) → F} (hβ : Function.Injective β) (hβ0 : ∀ i, β i ≠ 0)
    (eC : TauCeti.reedSolomonCode β 2 ≃ Fin ((2 ^ r) ^ 2)) :
    let H := mhParityCheckMatrix hcard hα (TauCeti.reedSolomonCode β 2) eC
    2 * 2 ^ r - 2 ≤ Module.finrank (ZMod 2) H.checkedBy ∧
      (H.checkedBy : Set (Fin ((2 ^ r) ^ 2) → ZMod 2)).hammingMinDist = 2 ^ r := by
  have hq4 : 4 ≤ 2 ^ r :=
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr
  have hn2 : 2 < 2 ^ r - 1 := by omega
  obtain ⟨hne, hub⟩ :=
    hammingMinDist_checkedBy_mhParityCheckMatrix_reedSolomon_le hcard hα hβ hβ0 hn2 eC
  have hdim_raw := finrank_checkedBy_mhParityCheckMatrix_ge hcard hα
    (TauCeti.reedSolomonCode β 2) eC (by omega)
  have hdim : 2 * 2 ^ r - 2 ≤ Module.finrank (ZMod 2)
      (mhParityCheckMatrix hcard hα (TauCeti.reedSolomonCode β 2) eC).checkedBy := by
    have halg : (2 ^ r) ^ 2 - ((2 ^ r - 1) * 2 ^ r - (2 ^ r - 1 - 1)) = 2 * 2 ^ r - 2 := by
      have hsq : 2 * 2 ^ r ≤ (2 ^ r) ^ 2 := by nlinarith
      have hmul : (2 ^ r - 1) * 2 ^ r = (2 ^ r) ^ 2 - 2 ^ r := by
        zify [show 1 ≤ 2 ^ r by omega, show 2 ^ r ≤ (2 ^ r) ^ 2 by omega]
        ring
      rw [hmul]
      omega
    rwa [halg] at hdim_raw
  have hd_rs :
      (TauCeti.reedSolomonCode β 2 : Set (Fin (2 ^ r - 1) → F)).hammingMinDist = 2 ^ r - 2 := by
    rw [TauCeti.hammingMinDist_reedSolomonCode hβ (by omega) (by simp; omega), Fintype.card_fin]
    omega
  have hlb_raw := hammingMinDist_checkedBy_mhParityCheckMatrix_ge_div hcard hα
    (TauCeti.reedSolomonCode β 2) eC (d := 2 ^ r - 2) (hd_rs.symm.le) (by omega) hne
  have hdiv : (2 ^ r - 1 - 1) / (2 ^ r - 1 - (2 ^ r - 2)) + 2 = 2 ^ r := by
    have h1 : 2 ^ r - 1 - (2 ^ r - 2) = 1 := by omega
    rw [h1, Nat.div_one]
    omega
  rw [hdiv] at hlb_raw
  exact ⟨hdim, le_antisymm hub hlb_raw⟩

private lemma linear_mem_degreeLT_two {F : Type*} [Field F] (a b : F) :
    Polynomial.C a + Polynomial.C b * Polynomial.X ∈ Polynomial.degreeLT F 2 := by
  have hX : (Polynomial.X : F[X]) ∈ Polynomial.degreeLT F 2 := by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_X]; norm_num
  have h1 : (1 : F[X]) ∈ Polynomial.degreeLT F 2 := by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_one]; norm_num
  have ha : Polynomial.C a ∈ Polynomial.degreeLT F 2 := by
    simpa [Polynomial.smul_eq_C_mul] using Submodule.smul_mem _ a h1
  have hb : Polynomial.C b * Polynomial.X ∈ Polynomial.degreeLT F 2 := by
    simpa [Polynomial.smul_eq_C_mul] using Submodule.smul_mem _ b hX
  exact Submodule.add_mem _ ha hb

private lemma reedSolomonCode_two_affine_eq {F : Type*} [Field F] {n : ℕ}
    (β : Fin n → F) {u : F} (hu : u ≠ 0) (v : F) :
    TauCeti.reedSolomonCode β 2 = TauCeti.reedSolomonCode (fun i ↦ v + u * β i) 2 := by
  ext x
  simp only [TauCeti.mem_reedSolomonCode]
  constructor
  · rintro ⟨f, hf, hfx⟩
    let a := Polynomial.degreeLTEquiv F 2 ⟨f, hf⟩ 0
    let b := Polynomial.degreeLTEquiv F 2 ⟨f, hf⟩ 1
    refine ⟨Polynomial.C (a - b * u⁻¹ * v) + Polynomial.C (b * u⁻¹) * Polynomial.X,
      linear_mem_degreeLT_two _ _, fun i ↦ ?_⟩
    rw [← hfx i, Polynomial.eval_eq_sum_degreeLTEquiv hf]
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    change a - b * u⁻¹ * v + b * u⁻¹ * (v + u * β i) = a + b * β i
    calc a - b * u⁻¹ * v + b * u⁻¹ * (v + u * β i)
        = a + b * (u⁻¹ * u) * β i := by ring
      _ = a + b * β i := by rw [inv_mul_cancel₀ hu, mul_one]
  · rintro ⟨g, hg, hgx⟩
    let a := Polynomial.degreeLTEquiv F 2 ⟨g, hg⟩ 0
    let b := Polynomial.degreeLTEquiv F 2 ⟨g, hg⟩ 1
    refine ⟨Polynomial.C (a + b * v) + Polynomial.C (b * u) * Polynomial.X,
      linear_mem_degreeLT_two _ _, fun i ↦ ?_⟩
    rw [← hgx i, Polynomial.eval_eq_sum_degreeLTEquiv hg]
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    change a + b * v + b * u * β i = a + b * (v + u * β i)
    ring

private lemma finrank_ker_ksMatrix_reedSolomon_std_four
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (hF4 : Nat.card F = 4) {ω : F} (hω_sq : ω ^ 2 + ω + 1 = 0) :
    Module.finrank (ZMod 2)
      (LinearMap.ker
        (ksMatrix (TauCeti.reedSolomonCode (![0, 1, ω] : Fin 3 → F) 2)).vecMulLinear) = 4 := by
  let C₀ := TauCeti.reedSolomonCode (![0, 1, ω] : Fin 3 → F) 2
  have hω2_eq : ω ^ 2 = ω + 1 :=
    CharTwo.add_eq_zero.mp (by simpa [add_assoc] using hω_sq)
  have hcw_mem : ∀ a b : F, (![a, a + b, a + b * ω] : Fin 3 → F) ∈ C₀ := fun a b ↦
    TauCeti.mem_reedSolomonCode.mpr ⟨Polynomial.C a + Polynomial.C b * Polynomial.X,
      linear_mem_degreeLT_two a b, fun i ↦ by fin_cases i <;> simp⟩
  have hvec_apply : ∀ (lam : Fin 3 × F → ZMod 2) (c : C₀),
      ((ksMatrix C₀).vecMulLinear lam) c =
        lam (0, c.1 0) + lam (1, c.1 1) + lam (2, c.1 2) := by
    intro lam c
    change ∑ row : Fin 3 × F, lam row * ksMatrix C₀ row c = _
    rw [Fintype.sum_prod_type, Fin.sum_univ_three]
    have hsingle : ∀ j : Fin 3,
        (∑ y : F, lam (j, y) * ksMatrix C₀ (j, y) c) = lam (j, c.1 j) := fun j ↦ by
      rw [Finset.sum_eq_single (c.1 j)]
      · simp [ksMatrix_apply]
      · intro y _ hy; simp [ksMatrix_apply, Ne.symm hy]
      · exact fun hm ↦ False.elim (hm (Finset.mem_univ _))
    rw [hsingle 0, hsingle 1, hsingle 2, add_assoc]
  have hmem_ker_iff : ∀ lam : Fin 3 × F → ZMod 2,
      lam ∈ LinearMap.ker (ksMatrix C₀).vecMulLinear ↔
        ∀ a b : F, lam (0, a) + lam (1, a + b) + lam (2, a + b * ω) = 0 := by
    intro lam
    rw [LinearMap.mem_ker]
    constructor
    · intro hlam a b
      have hc := congrFun hlam ⟨![a, a + b, a + b * ω], hcw_mem a b⟩
      rw [hvec_apply] at hc
      simpa [add_assoc] using hc
    · intro hcond
      ext c
      rw [hvec_apply, Pi.zero_apply]
      obtain ⟨f, hf, hfc⟩ := TauCeti.mem_reedSolomonCode.mp c.2
      let a := Polynomial.degreeLTEquiv F 2 ⟨f, hf⟩ 0
      let b := Polynomial.degreeLTEquiv F 2 ⟨f, hf⟩ 1
      have hc_eq : ∀ i : Fin 3, c.1 i = a + b * (![0, 1, ω] i) := fun i ↦ by
        rw [← hfc i, Polynomial.eval_eq_sum_degreeLTEquiv hf]
        simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one]
        rfl
      have h0 : c.1 0 = a := by simpa using hc_eq 0
      have h1 : c.1 1 = a + b := by simpa using hc_eq 1
      have h2 : c.1 2 = a + b * ω := by simpa using hc_eq 2
      rw [h0, h1, h2]
      exact hcond a b
  let proj : LinearMap.ker (ksMatrix C₀).vecMulLinear →ₗ[ZMod 2] (Fin 4 → ZMod 2) :=
    { toFun := fun lam ↦ ![lam.1 (1, 0), lam.1 (2, 0), lam.1 (2, 1), lam.1 (2, ω)]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> rfl }
  have hproj_inj : Function.Injective proj := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro lam hlam
    rw [LinearMap.mem_ker] at hlam
    have hs0 : lam.1 (1, 0) = 0 := congrFun hlam 0
    have hs1 : lam.1 (2, 0) = 0 := congrFun hlam 1
    have hs2 : lam.1 (2, 1) = 0 := congrFun hlam 2
    have hs3 : lam.1 (2, ω) = 0 := congrFun hlam 3
    have hcond := (hmem_ker_iff lam.1).mp lam.2
    have h0_eq : ∀ a : F, lam.1 (0, a) = lam.1 (1, a) + lam.1 (2, a) := fun a ↦ by
      have h := hcond a 0
      simp only [add_zero, zero_mul] at h
      exact CharTwo.add_eq_zero.mp (by rwa [← add_assoc])
    have h12_eq : ∀ a b : F,
        lam.1 (1, a + b) + lam.1 (1, a) = lam.1 (2, a + b * ω) + lam.1 (2, a) := fun a b ↦ by
      have h := hcond a b
      rw [h0_eq a] at h
      exact CharTwo.add_eq_zero.mp (by linear_combination h)
    have h1_ω : lam.1 (1, 1) = 0 := by
      have h := h12_eq 0 1
      simp only [zero_add, one_mul, hs0, hs1, hs3, add_zero] at h
      exact h
    have hs4 : lam.1 (2, ω ^ 2) = 0 := by
      have h := h12_eq 1 1
      have h1w : (1 : F) + 1 * ω = ω ^ 2 := by rw [one_mul, add_comm, hω2_eq]
      rw [CharTwo.add_self_eq_zero, h1w, hs0, h1_ω, hs2, add_zero, add_zero] at h
      exact h.symm
    have h2_all : ∀ z : F, lam.1 (2, z) = 0 := fun z ↦ by
      have hz : z ∈ ({0, 1, ω, ω ^ 2} : Finset F) := by
        rw [← TauCeti.univ_eq_zero_one_root_sq hF4 hω_sq]; exact Finset.mem_univ z
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hs1
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hs2
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hs3
      · rw [Finset.mem_singleton.mp hz]; exact hs4
    have h1_all : ∀ b : F, lam.1 (1, b) = 0 := fun b ↦ by
      have h := h12_eq 0 b
      simpa [hs0, h2_all] using h
    ext ⟨j, z⟩
    fin_cases j
    · simp [h0_eq z, h1_all z, h2_all z]
    · exact h1_all z
    · exact h2_all z
  let ψ := (TauCeti.zmodTwoProdAddEquiv hF4 hω_sq).symm
  let φ₁ : F →+ ZMod 2 := (AddMonoidHom.fst (ZMod 2) (ZMod 2)).comp ψ.toAddMonoidHom
  let φ₂ : F →+ ZMod 2 := (AddMonoidHom.snd (ZMod 2) (ZMod 2)).comp ψ.toAddMonoidHom
  let kerOfAdd : (F →+ ZMod 2) → LinearMap.ker (ksMatrix C₀).vecMulLinear := fun φ ↦
    ⟨fun row ↦ match row.1 with
      | 0 => φ (row.2 * ω) + φ row.2
      | 1 => φ (row.2 * ω)
      | 2 => φ row.2,
     (hmem_ker_iff _).mpr fun a b ↦ by
      change (φ (a * ω) + φ a) + φ ((a + b) * ω) + φ (a + b * ω) = 0
      rw [add_mul, map_add, map_add]
      calc (φ (a * ω) + φ a) + (φ (a * ω) + φ (b * ω)) + (φ a + φ (b * ω))
          = (φ (a * ω) + φ (a * ω)) + (φ a + φ a) + (φ (b * ω) + φ (b * ω)) := by ring
        _ = 0 := by simp [CharTwo.add_self_eq_zero]⟩
  let b₁ : LinearMap.ker (ksMatrix C₀).vecMulLinear :=
    ⟨fun row ↦ if row.1 = 2 then 0 else 1,
     (hmem_ker_iff _).mpr fun _ _ ↦ by dsimp; decide⟩
  let b₂ : LinearMap.ker (ksMatrix C₀).vecMulLinear :=
    ⟨fun row ↦ if row.1 = 1 then 0 else 1,
     (hmem_ker_iff _).mpr fun _ _ ↦ by dsimp; decide⟩
  have hφ₁0 : φ₁ 0 = 0 := map_zero φ₁
  have hφ₂0 : φ₂ 0 = 0 := map_zero φ₂
  have hφ₁1 : φ₁ 1 = 1 := congrArg Prod.fst (TauCeti.zmodTwoProdAddEquiv_symm_one hF4 hω_sq)
  have hφ₂1 : φ₂ 1 = 0 := congrArg Prod.snd (TauCeti.zmodTwoProdAddEquiv_symm_one hF4 hω_sq)
  have hφ₁ω : φ₁ ω = 0 := congrArg Prod.fst (TauCeti.zmodTwoProdAddEquiv_symm_root hF4 hω_sq)
  have hφ₂ω : φ₂ ω = 1 := congrArg Prod.snd (TauCeti.zmodTwoProdAddEquiv_symm_root hF4 hω_sq)
  have hb₁ : proj b₁ = ![1, 0, 0, 0] := by ext i; fin_cases i <;> simp [proj, b₁]
  have hb₂ : proj b₂ = ![0, 1, 1, 1] := by ext i; fin_cases i <;> simp [proj, b₂]
  have hk₁ : proj (kerOfAdd φ₁) = ![0, 0, 1, 0] := by
    ext i; fin_cases i <;> simp [proj, kerOfAdd, hφ₁0, hφ₁1, hφ₁ω]
  have hk₂ : proj (kerOfAdd φ₂) = ![0, 0, 0, 1] := by
    ext i; fin_cases i <;> simp [proj, kerOfAdd, hφ₂0, hφ₂1, hφ₂ω]
  have hproj_surj : Function.Surjective proj := by
    intro s
    refine ⟨s 0 • b₁ + s 1 • b₂ + (s 1 + s 2) • kerOfAdd φ₁ + (s 1 + s 3) • kerOfAdd φ₂, ?_⟩
    simp only [map_add, map_smul, hb₁, hb₂, hk₁, hk₂]
    ext i
    fin_cases i
    · simp
    · simp
    · suffices s 1 + (s 1 + s 2) = s 2 by simpa using this
      rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    · suffices s 1 + (s 1 + s 3) = s 3 by simpa using this
      rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  have hequiv := LinearEquiv.ofBijective proj ⟨hproj_inj, hproj_surj⟩
  rw [hequiv.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- For any 4-element field `F` (`Fintype.card F = 2 ^ 2`) and any injective evaluation locus
`β : Fin 3 → F` (covering both `{0, 1, α}` and `{1, α, α + 1}`), the binary code checked by
`mhParityCheckMatrix` for the `[3, 2, 2]_4` Reed–Solomon code has exact dimension `8` (strictly
exceeding `2 * 4 - 2 = 6`) and exact minimum distance `4` (strictly less than
`2 ^ (2 - 1) * 3 + 2 = 8`). -/
theorem finrank_and_hammingMinDist_mhParityCheckMatrix_reedSolomon_four
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (hcard : Fintype.card F = 2 ^ 2) {α : Fˣ} (hα : Subgroup.zpowers α = ⊤)
    {β : Fin 3 → F} (hβ : Function.Injective β)
    (eC : TauCeti.reedSolomonCode β 2 ≃ Fin ((2 ^ 2) ^ 2)) :
    let H := mhParityCheckMatrix hcard hα (TauCeti.reedSolomonCode β 2) eC
    Module.finrank (ZMod 2) H.checkedBy = 8 ∧
      2 * 2 ^ 2 - 2 < Module.finrank (ZMod 2) H.checkedBy ∧
      (H.checkedBy : Set (Fin ((2 ^ 2) ^ 2) → ZMod 2)).hammingMinDist = 4 ∧
      (H.checkedBy : Set (Fin ((2 ^ 2) ^ 2) → ZMod 2)).hammingMinDist <
        2 ^ (2 - 1) * 3 + 2 := by
  have hF4 : Nat.card F = 4 := by rw [Nat.card_eq_fintype_card, hcard]; norm_num
  let u : F := β 1 - β 0
  have hu : u ≠ 0 := sub_ne_zero.mpr fun h ↦ absurd (hβ h) (by decide)
  let ω : F := u⁻¹ * (β 2 - β 0)
  have hω0 : ω ≠ 0 := mul_ne_zero (inv_ne_zero hu)
    (sub_ne_zero.mpr fun h ↦ absurd (hβ h) (by decide))
  have hω1 : ω ≠ 1 := fun h1 ↦ by
    have hb21 : β 2 - β 0 = β 1 - β 0 := by
      calc β 2 - β 0 = u * ω := by simp [ω, mul_inv_cancel_left₀ hu]
        _ = u := by rw [h1, mul_one]
    exact absurd (hβ (sub_left_inj.mp hb21)) (by decide)
  have hω_sq : ω ^ 2 + ω + 1 = 0 :=
    (TauCeti.sq_add_self_add_one_eq_zero_iff_of_natCard_eq_four hF4).mpr ⟨hω0, hω1⟩
  have hβ_eq : β = fun i ↦ β 0 + u * (![0, 1, ω] i) := by
    ext i
    fin_cases i
    · simp
    · simp [u]
    · simp [ω, mul_inv_cancel_left₀ hu]
  let C₀ : TauCeti.LinearCode F (Fin 3) := TauCeti.reedSolomonCode (![0, 1, ω] : Fin 3 → F) 2
  have hcode_std : TauCeti.reedSolomonCode β 2 = C₀ := by
    conv_lhs => rw [hβ_eq]
    exact (reedSolomonCode_two_affine_eq ![0, 1, ω] hu (β 0)).symm
  let β' : Fin (2 ^ 2 - 1) → F := ![ω ^ 2, ω, 1]
  have hω2_1 : ω ^ 2 + 1 = ω :=
    CharTwo.add_eq_zero.mp (by linear_combination hω_sq)
  have hω2_ω : ω ^ 2 + ω = 1 :=
    CharTwo.add_eq_zero.mp (by simpa [add_assoc] using hω_sq)
  have hshift : (fun i : Fin 3 ↦ ω ^ 2 + (1 : F) * (![0, 1, ω] i)) = β' := by
    ext i
    fin_cases i
    · simp [β']
    · simp [β', hω2_1]
    · simp [β', hω2_ω]
  have hcode_nz : C₀ = TauCeti.reedSolomonCode β' 2 := by
    rw [← hshift]
    exact reedSolomonCode_two_affine_eq ![0, 1, ω] one_ne_zero (ω ^ 2)
  have hcode_eq' : TauCeti.reedSolomonCode β 2 = TauCeti.reedSolomonCode β' 2 :=
    hcode_std.trans hcode_nz
  let eSub₀ : C₀ ≃ TauCeti.reedSolomonCode β 2 :=
    Equiv.subtypeEquivRight fun x ↦ by rw [hcode_std]
  let eC₀ : C₀ ≃ Fin ((2 ^ 2) ^ 2) := eSub₀.trans eC
  let eSub' : TauCeti.reedSolomonCode β' 2 ≃ TauCeti.reedSolomonCode β 2 :=
    Equiv.subtypeEquivRight fun x ↦ by rw [hcode_eq']
  let eC' : TauCeti.reedSolomonCode β' 2 ≃ Fin ((2 ^ 2) ^ 2) := eSub'.trans eC
  let H := mhParityCheckMatrix hcard hα (TauCeti.reedSolomonCode β 2) eC
  have hH₀ : H = mhParityCheckMatrix hcard hα C₀ eC₀ := by
    ext ⟨i, b⟩ col
    dsimp only [H]
    rw [mhParityCheckMatrix_apply, mhParityCheckMatrix_apply]
    rfl
  have hH' : H = mhParityCheckMatrix hcard hα (TauCeti.reedSolomonCode β' 2) eC' := by
    ext ⟨i, b⟩ col
    dsimp only [H]
    rw [mhParityCheckMatrix_apply, mhParityCheckMatrix_apply]
    rfl
  have hβ'_nz : ∀ i : Fin (2 ^ 2 - 1), β' i ≠ 0 := by
    intro i
    fin_cases i
    · exact pow_ne_zero 2 hω0
    · exact hω0
    · exact one_ne_zero
  have hω2_ne_ω : ω ^ 2 ≠ ω := fun h ↦ by
    have : (1 : F) = 0 := by
      calc (1 : F) = ω ^ 2 + ω := hω2_ω.symm
        _ = ω + ω := by rw [h]
        _ = 0 := CharTwo.add_self_eq_zero ω
    exact one_ne_zero this
  have hω2_ne_1 : ω ^ 2 ≠ 1 := fun h ↦ by
    have : ω = 0 := by
      calc ω = ω ^ 2 + 1 := hω2_1.symm
        _ = 1 + 1 := by rw [h]
        _ = 0 := CharTwo.add_self_eq_zero 1
    exact hω0 this
  have hβ'_inj : Function.Injective β' := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd (by simpa [β'] using hij) hω2_ne_ω
    · exact absurd (by simpa [β'] using hij) hω2_ne_1
    · exact absurd (by simpa [β'] using hij.symm) hω2_ne_ω
    · rfl
    · exact absurd (by simpa [β'] using hij) hω1
    · exact absurd (by simpa [β'] using hij.symm) hω2_ne_1
    · exact absurd (by simpa [β'] using hij.symm) hω1
    · rfl
  have hd_eq : (H.checkedBy : Set (Fin ((2 ^ 2) ^ 2) → ZMod 2)).hammingMinDist = 4 := by
    rw [hH']
    exact (finrank_and_hammingMinDist_mhParityCheckMatrix_rs_two_pow_sub_one
      (r := 2) (by omega) hcard hα hβ'_inj hβ'_nz eC').2
  let _ : Fintype C₀ := Fintype.ofEquiv _ eC₀.symm
  have hperm := isPermutationEquivalent_checkedBy_mhParityCheckMatrix_ksMatrix hcard hα C₀ eC₀
  have hker4 : Module.finrank (ZMod 2) (LinearMap.ker (ksMatrix C₀).vecMulLinear) = 4 :=
    finrank_ker_ksMatrix_reedSolomon_std_four hF4 hω_sq
  have hrn := LinearMap.finrank_range_add_finrank_ker (ksMatrix C₀).vecMulLinear
  rw [← Matrix.generatedBy_def, Matrix.finrank_generatedBy, hker4,
    Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, hcard] at hrn
  have hrk : (ksMatrix C₀).rank = 8 := by omega
  have hcardC₀ : Fintype.card C₀ = 16 :=
    (Fintype.card_congr eC₀).trans (by rw [Fintype.card_fin]; decide)
  have hdim_eq : Module.finrank (ZMod 2) H.checkedBy = 8 := by
    rw [hH₀, ← hperm.finrank_eq, Matrix.finrank_checkedBy, hcardC₀, hrk]
  exact ⟨hdim_eq, by rw [hdim_eq]; decide, hd_eq, by rw [hd_eq]; decide⟩

/-- Unconditional concrete realization over `GaloisField 2 2` (`𝔽_4`) with primitive element
`ω = TauCeti.Hexacode.omega`: exhibits finite/decidable instances, cyclic-unit data, and codeword
indexing equivalences realizing the exact `[16, 8, 4]_2` parameters for `[3, 2, 2]_4` Reed–Solomon
codes on both `![0, 1, ω]` and `![1, ω, ω + 1]`, together with `4047 ≤ dim` and exact
`hammingMinDist = 4` for `RM(4, 2, 2)`. -/
theorem concrete_gf4_reedSolomon_and_reedMuller_parameters :
    ∃ (instFin : Fintype (GaloisField 2 2)) (instDec : DecidableEq (GaloisField 2 2))
      (hcard : @Fintype.card (GaloisField 2 2) instFin = 2 ^ 2)
      (α : (GaloisField 2 2)ˣ) (hα : Subgroup.zpowers α = ⊤)
      (eRS₀ : TauCeti.reedSolomonCode (![0, 1, TauCeti.Hexacode.omega] :
          Fin 3 → GaloisField 2 2) 2 ≃ Fin ((2 ^ 2) ^ 2))
      (eRS₁ : TauCeti.reedSolomonCode
          (![1, TauCeti.Hexacode.omega, TauCeti.Hexacode.omega + 1] :
          Fin 3 → GaloisField 2 2) 2 ≃ Fin ((2 ^ 2) ^ 2))
      (ePts : Fin 16 ≃ (Fin 2 → GaloisField 2 2))
      (eRM : TauCeti.reindex (@TauCeti.reedMullerCode (GaloisField 2 2) _ instFin 2 2) ePts ≃
        Fin ((2 ^ 2) ^ 6)),
      let _ := instFin
      let _ := instDec
      let H₀ := mhParityCheckMatrix hcard hα _ eRS₀
      let H₁ := mhParityCheckMatrix hcard hα _ eRS₁
      let HRM := mhParityCheckMatrix hcard hα _ eRM
      Module.finrank (ZMod 2) H₀.checkedBy = 8 ∧
        (H₀.checkedBy : Set (Fin ((2 ^ 2) ^ 2) → ZMod 2)).hammingMinDist = 4 ∧
        Module.finrank (ZMod 2) H₁.checkedBy = 8 ∧
        (H₁.checkedBy : Set (Fin ((2 ^ 2) ^ 2) → ZMod 2)).hammingMinDist = 4 ∧
        4047 ≤ Module.finrank (ZMod 2) HRM.checkedBy ∧
        (HRM.checkedBy : Set (Fin ((2 ^ 2) ^ 6) → ZMod 2)).hammingMinDist = 4 := by
  classical
  let F₄ := GaloisField 2 2
  let instFin : Fintype F₄ := Fintype.ofFinite F₄
  let instDec : DecidableEq F₄ := inferInstance
  let ω : F₄ := TauCeti.Hexacode.omega
  have hF4 : Nat.card F₄ = 2 ^ 2 := GaloisField.card 2 2 (by omega)
  have hcard : Fintype.card F₄ = 2 ^ 2 := by rwa [← Nat.card_eq_fintype_card]
  have hF4' : Nat.card F₄ = 4 := by rw [hF4]; norm_num
  obtain ⟨α, hα⟩ := (isCyclic_iff_exists_zpowers_eq_top (α := F₄ˣ)).mp inferInstance
  obtain ⟨hω0, hω1⟩ :=
    (TauCeti.sq_add_self_add_one_eq_zero_iff_of_natCard_eq_four hF4').mp
      TauCeti.Hexacode.omega_sq_add_omega_add_one
  have hinj₀ : Function.Injective (![0, 1, ω] : Fin 3 → F₄) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · simp at hij
    · exact absurd (by simpa using hij.symm) hω0
    · simp at hij
    · rfl
    · exact absurd (by simpa using hij.symm) hω1
    · exact absurd (by simpa using hij) hω0
    · exact absurd (by simpa using hij) hω1
    · rfl
  have hinj₁ : Function.Injective (![1, ω, ω + 1] : Fin 3 → F₄) := by
    have h1_w1 : (1 : F₄) ≠ ω + 1 := fun h ↦ hω0 <| by
      calc ω = (ω + 1) + 1 := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
        _ = 1 + 1 := by rw [← h]
        _ = 0 := CharTwo.add_self_eq_zero 1
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd (by simpa using hij.symm) hω1
    · exact absurd (by simpa using hij) h1_w1
    · exact absurd (by simpa using hij) hω1
    · rfl
    · simp at hij
    · exact absurd (by simpa using hij.symm) h1_w1
    · simp at hij
    · rfl
  let CRS₀ : TauCeti.LinearCode F₄ (Fin 3) := TauCeti.reedSolomonCode (![0, 1, ω] : Fin 3 → F₄) 2
  let CRS₁ : TauCeti.LinearCode F₄ (Fin 3) :=
    TauCeti.reedSolomonCode (![1, ω, ω + 1] : Fin 3 → F₄) 2
  let _ : Fintype CRS₀ := Fintype.ofFinite CRS₀
  let _ : Fintype CRS₁ := Fintype.ofFinite CRS₁
  let eRS₀ : CRS₀ ≃ Fin ((2 ^ 2) ^ 2) := Fintype.equivFinOfCardEq <| by
    rw [Module.card_eq_pow_finrank (K := F₄), hcard,
      TauCeti.finrank_reedSolomonCode hinj₀ (by simp)]
  let eRS₁ : CRS₁ ≃ Fin ((2 ^ 2) ^ 2) := Fintype.equivFinOfCardEq <| by
    rw [Module.card_eq_pow_finrank (K := F₄), hcard,
      TauCeti.finrank_reedSolomonCode hinj₁ (by simp)]
  let ePts : Fin 16 ≃ (Fin 2 → F₄) := (Fintype.equivFinOfCardEq <| by
    rw [Fintype.card_fun, Fintype.card_fin, hcard]; norm_num).symm
  let CRM : TauCeti.LinearCode F₄ (Fin 16) := TauCeti.reindex (TauCeti.reedMullerCode F₄ 2 2) ePts
  let _ : Fintype CRM := Fintype.ofFinite CRM
  let eRM : CRM ≃ Fin ((2 ^ 2) ^ 6) := Fintype.equivFinOfCardEq <| by
    rw [Module.card_eq_pow_finrank (K := F₄), hcard, TauCeti.finrank_reindex,
      finrank_reedMullerCode_four_two_two hcard]
  obtain ⟨hdim₀, -, hd₀, -⟩ :=
    finrank_and_hammingMinDist_mhParityCheckMatrix_reedSolomon_four hcard hα hinj₀ eRS₀
  obtain ⟨hdim₁, -, hd₁, -⟩ :=
    finrank_and_hammingMinDist_mhParityCheckMatrix_reedSolomon_four hcard hα hinj₁ eRS₁
  obtain ⟨hdimRM, hdRM, -⟩ :=
    finrank_and_hammingMinDist_checkedBy_rm_four_two_two hcard hα ePts eRM
  exact ⟨instFin, instDec, hcard, α, hα, eRS₀, eRS₁, ePts, eRM,
    hdim₀, hd₀, hdim₁, hd₁, hdimRM, hdRM⟩

end EvenCharReedSolomon

end Papers.arxiv_2512_23872
