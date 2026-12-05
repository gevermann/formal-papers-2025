module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lisa Sauermann, Zixuan Xu, "Improved lower
   bound for hypercube edge slicing", arXiv:2510.16592, https://arxiv.org/abs/2510.16592.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matrix Decomposition for Hypercube Edge Slicing

This module formalizes the row-rescaling matrix decomposition from Sauermann and Xu
("Improved lower bound for hypercube edge slicing", `arXiv:2510.16592`) and its greedy
renormalization proof under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_16592.IsRowRescaling`: equivalence relation of matrices differing by
  nonzero row-wise scalar multipliers.
* `Papers.arxiv_2510_16592.zero_lt_scaleCount`: positivity of the scale count
  `⌈250 * Real.log n⌉₊` for `2 ≤ n`.
* `Papers.arxiv_2510_16592.exists_matrix_decomposition_with_scales`: for `2 ≤ n` and any real
  `k × n` matrix `A` with all entries nonzero, constructs partitions `[k] = K₁ ⊔ K₂` and
  `[n] = N₁ ⊔ N₂` with `|N₂| ≤ n / 2` and a row rescaling `A'` of `A` satisfying unit row
  `ℓ₂`-norm on `N₁`, bounded column `ℓ₂`-norm on `K₁ × N₁`, and explicit disjoint scale families
  of size at least `100` in `a'ᵢ|_{N₂}` for every `i ∈ K₂`.
* `Papers.arxiv_2510_16592.not_matrix_decomp_fin_one`: counterexample witness showing that the
  decomposition fails at `n = 1, k = 1, A = [[1]]`.

## Source correspondence

* Row rescaling (`main.tex`): `IsRowRescaling`.
* Matrix Decomposition (`main.tex` and `appendix.tex`):
  `exists_matrix_decomposition_with_scales`.
* Boundary case `n = 1` (`main.tex`): `not_matrix_decomp_fin_one`.

## Formalization Notes

The matrix decomposition proposition in the source omits the hypothesis `2 ≤ n`; at `n = 1`,
`Real.log 1 = 0`, so `|N₂| ≤ 1 / 2` forces `N₂ = ∅`, while `K₁` cannot contain row `0` and
`K₂` cannot possess a scale of size at least `100` supported in `N₂ = ∅`. See
`not_matrix_decomp_fin_one`.
-/

public section

namespace Papers.arxiv_2510_16592

/-! ### Row Rescaling -/

/-- Two `κ × ι` real matrices `A` and `A'` are related by row rescaling if each row of `A'` is
a nonzero scalar multiple of the corresponding row of `A`. -/
def IsRowRescaling {κ ι : Type*} (A A' : Matrix κ ι ℝ) : Prop :=
  ∃ φ : κ → ℝ, (∀ i, φ i ≠ 0) ∧ ∀ i j, A' i j = φ i * A i j

/-- Unfolding characterization of `IsRowRescaling`. -/
theorem isRowRescaling_def {κ ι : Type*} {A A' : Matrix κ ι ℝ} :
    IsRowRescaling A A' ↔ ∃ φ : κ → ℝ, (∀ i, φ i ≠ 0) ∧ ∀ i j, A' i j = φ i * A i j :=
  Iff.rfl

/-- Simp characterization of `IsRowRescaling`. -/
@[simp]
theorem isRowRescaling_iff {κ ι : Type*} {A A' : Matrix κ ι ℝ} :
    IsRowRescaling A A' ↔ ∃ φ : κ → ℝ, (∀ i, φ i ≠ 0) ∧ ∀ i j, A' i j = φ i * A i j :=
  Iff.rfl

/-- `IsRowRescaling` is reflexive. -/
theorem IsRowRescaling.refl {κ ι : Type*} (A : Matrix κ ι ℝ) : IsRowRescaling A A :=
  ⟨fun _ ↦ 1, fun _ ↦ one_ne_zero, fun _ _ ↦ (one_mul _).symm⟩

/-- `IsRowRescaling` is symmetric. -/
theorem IsRowRescaling.symm {κ ι : Type*} {A A' : Matrix κ ι ℝ}
    (h : IsRowRescaling A A') : IsRowRescaling A' A := by
  rcases h with ⟨φ, hφ, hmul⟩
  refine ⟨fun i ↦ (φ i)⁻¹, fun i ↦ inv_ne_zero (hφ i), fun i j ↦ ?_⟩
  rw [hmul i j, inv_mul_cancel_left₀ (hφ i)]

/-- `IsRowRescaling` is transitive. -/
theorem IsRowRescaling.trans {κ ι : Type*} {A B C : Matrix κ ι ℝ}
    (hAB : IsRowRescaling A B) (hBC : IsRowRescaling B C) : IsRowRescaling A C := by
  rcases hAB with ⟨φ, hφ, hmul₁⟩
  rcases hBC with ⟨ψ, hψ, hmul₂⟩
  refine ⟨fun i ↦ ψ i * φ i, fun i ↦ mul_ne_zero (hψ i) (hφ i), fun i j ↦ ?_⟩
  rw [hmul₂ i j, hmul₁ i j, mul_assoc]

/-- Row rescaling preserves entrywise nonvanishing. -/
theorem IsRowRescaling.ne_zero {κ ι : Type*} {A A' : Matrix κ ι ℝ}
    (h : IsRowRescaling A A') (hA : ∀ i j, A i j ≠ 0) : ∀ i j, A' i j ≠ 0 := by
  rcases h with ⟨φ, hφ, hmul⟩
  intro i j
  rw [hmul i j]
  exact mul_ne_zero (hφ i) (hA i j)

/-! ### Scale Count and Potential Bounds -/

/-- For `2 ≤ n`, the required scale count `⌈250 * Real.log n⌉₊` is strictly positive. -/
theorem zero_lt_scaleCount {n : ℕ} (hn : 2 ≤ n) : 0 < ⌈250 * Real.log (n : ℝ)⌉₊ := by
  have hn_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog : (0.6931471803 : ℝ) < Real.log (n : ℝ) :=
    lt_of_lt_of_le Real.log_two_gt_d9 (Real.log_le_log (by norm_num) hn_ge)
  have hprod : (0 : ℝ) < 250 * Real.log (n : ℝ) := by linarith
  exact Nat.ceil_pos.mpr hprod

private lemma scaleCount_lt {n : ℕ} (hn : 2 ≤ n) :
    (⌈250 * Real.log (n : ℝ)⌉₊ : ℝ) < 250 * Real.log (n : ℝ) + 1 := by
  have hn_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog : (0 : ℝ) ≤ Real.log (n : ℝ) := by
    have hlog2 : (0.6931471803 : ℝ) < Real.log (n : ℝ) :=
      lt_of_lt_of_le Real.log_two_gt_d9 (Real.log_le_log (by norm_num) hn_ge)
    linarith
  exact Nat.ceil_lt_add_one (by positivity)

private lemma potential_lt_half_n {k n : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    (k : ℝ) * ((⌈250 * Real.log (n : ℝ)⌉₊ : ℝ) + 1) <
      ((n : ℝ) / 2) *
        ((1 / 10001 : ℝ) *
          ((10 : ℝ) ^ 4 * Real.sqrt ((k : ℝ) * Real.log (n : ℝ) / (n : ℝ))) ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hn_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_gt : (0.6931471803 : ℝ) < Real.log (n : ℝ) :=
    lt_of_lt_of_le Real.log_two_gt_d9 (Real.log_le_log (by norm_num) hn_ge)
  have hlog_nonneg : (0 : ℝ) ≤ Real.log (n : ℝ) := by linarith
  have hS : (⌈250 * Real.log (n : ℝ)⌉₊ : ℝ) < 250 * Real.log (n : ℝ) + 1 := scaleCount_lt hn
  have hW_sq :
      ((10 : ℝ) ^ 4 * Real.sqrt ((k : ℝ) * Real.log (n : ℝ) / (n : ℝ))) ^ 2 =
        (10 : ℝ) ^ 8 * ((k : ℝ) * Real.log (n : ℝ) / (n : ℝ)) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    norm_num
  rw [hW_sq]
  have hrhs :
      ((n : ℝ) / 2) *
          ((1 / 10001 : ℝ) * ((10 : ℝ) ^ 8 * ((k : ℝ) * Real.log (n : ℝ) / (n : ℝ)))) =
        (k : ℝ) * (((10 : ℝ) ^ 8 / 20002) * Real.log (n : ℝ)) := by
    field_simp
    ring
  rw [hrhs]
  refine mul_lt_mul_of_pos_left ?_ hk_pos
  linarith

/-! ### Greedy Renormalization Algorithm -/

private lemma sum_sq_pos_of_nonempty {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {v : ι → ℝ} (hv : ∀ j, v j ≠ 0) :
    0 < ∑ j ∈ s, (v j) ^ 2 := by
  rcases hs with ⟨j₀, hj₀⟩
  have hterm : 0 < (v j₀) ^ 2 := sq_pos_of_ne_zero (hv j₀)
  have hle : (v j₀) ^ 2 ≤ ∑ j ∈ s, (v j) ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) hj₀
  linarith

private structure DecompState (k n S : ℕ) (τ W : ℝ) (A : Matrix (Fin k) (Fin n) ℝ) where
  K₁ : Finset (Fin k)
  K₂ : Finset (Fin k)
  N₁ : Finset (Fin n)
  N₂ : Finset (Fin n)
  φ : Fin k → ℝ
  cnt : Fin k → ℕ
  hist : Fin k → ℕ → Finset (Fin n)
  hK_disj : Disjoint K₁ K₂
  hK_union : K₁ ∪ K₂ = Finset.univ
  hN_disj : Disjoint N₁ N₂
  hN_union : N₁ ∪ N₂ = Finset.univ
  hφ_ne : ∀ i, φ i ≠ 0
  hcnt_le : ∀ i, cnt i ≤ S
  hcnt_K₁ : ∀ i ∈ K₁, cnt i < S
  hcnt_K₂ : ∀ i ∈ K₂, cnt i = S
  hK₁_norm : ∀ i ∈ K₁, τ < ∑ j ∈ N₁, (φ i * A i j) ^ 2
  hK₁_hist_eq : ∀ i ∈ K₁, ∑ j ∈ hist i (cnt i), (φ i * A i j) ^ 2 = 1
  hhist_sub : ∀ i, ∀ h < cnt i, hist i (h + 1) ⊆ hist i h
  hhist_cur_sub : ∀ i, N₁ ⊆ hist i (cnt i)
  hhist_ratio : ∀ i, ∀ h < cnt i,
    ∑ j ∈ hist i (h + 1), (A i j) ^ 2 ≤ τ * ∑ j ∈ hist i h, (A i j) ^ 2
  hpot : (∑ i ∈ K₁, ∑ j ∈ N₁, (φ i * A i j) ^ 2) + (N₂.card : ℝ) * (τ * W ^ 2) ≤
    (k : ℝ) + ∑ i : Fin k, (cnt i : ℝ)

private lemma state_N₂_card_lt {k n : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (A : Matrix (Fin k) (Fin n) ℝ)
    (st : DecompState k n ⌈250 * Real.log (n : ℝ)⌉₊ (1 / 10001)
      (10 ^ 4 * Real.sqrt ((k : ℝ) * Real.log (n : ℝ) / (n : ℝ))) A) :
    (st.N₂.card : ℝ) < (n : ℝ) / 2 := by
  let S : ℕ := ⌈250 * Real.log (n : ℝ)⌉₊
  let τ : ℝ := 1 / 10001
  let W : ℝ := 10 ^ 4 * Real.sqrt ((k : ℝ) * Real.log (n : ℝ) / (n : ℝ))
  have hsum_nonneg : 0 ≤ ∑ i ∈ st.K₁, ∑ j ∈ st.N₁, (st.φ i * A i j) ^ 2 :=
    Finset.sum_nonneg (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))
  have hcnt_sum :
      (k : ℝ) + ∑ i : Fin k, (st.cnt i : ℝ) ≤ (k : ℝ) * ((S : ℝ) + 1) := by
    have hle : ∑ i : Fin k, (st.cnt i : ℝ) ≤ ∑ _i : Fin k, (S : ℝ) :=
      Finset.sum_le_sum (fun i _ ↦ by exact_mod_cast st.hcnt_le i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
    linarith
  have hN₂_mul : (st.N₂.card : ℝ) * (τ * W ^ 2) < ((n : ℝ) / 2) * (τ * W ^ 2) :=
    lt_of_le_of_lt (by linarith [st.hpot]) (potential_lt_half_n hn hk)
  have hW_pos : 0 < τ * W ^ 2 := by
    have hn_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog_pos : 0 < Real.log (n : ℝ) :=
      lt_of_lt_of_le (by linarith [Real.log_two_gt_d9]) (Real.log_le_log (by norm_num) hn_ge)
    have harg_pos : 0 < (k : ℝ) * Real.log (n : ℝ) / (n : ℝ) := by positivity
    have hW_pos' : 0 < W := by
      dsimp [W]
      positivity
    dsimp [τ]
    positivity
  exact lt_of_mul_lt_mul_right hN₂_mul (le_of_lt hW_pos)

private lemma state_N₁_nonempty {k n : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (A : Matrix (Fin k) (Fin n) ℝ)
    (st : DecompState k n ⌈250 * Real.log (n : ℝ)⌉₊ (1 / 10001)
      (10 ^ 4 * Real.sqrt ((k : ℝ) * Real.log (n : ℝ) / (n : ℝ))) A) :
    st.N₁.Nonempty := by
  have hlt : (st.N₂.card : ℝ) < (n : ℝ) / 2 := state_N₂_card_lt hn hk A st
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hcard_lt : (st.N₂.card : ℝ) < (n : ℝ) := by linarith
  have hcard_nat : st.N₂.card < n := by exact_mod_cast hcard_lt
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have huniv : st.N₂ = Finset.univ := by
    have hu := st.hN_union
    rw [hne, Finset.empty_union] at hu
    exact hu
  rw [huniv, Finset.card_univ, Fintype.card_fin] at hcard_nat
  exact Nat.lt_irrefl n hcard_nat

private noncomputable def init_state {k n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin k) (Fin n) ℝ) (hA : ∀ i j, A i j ≠ 0) :
    DecompState k n ⌈250 * Real.log (n : ℝ)⌉₊ (1 / 10001)
      (10 ^ 4 * Real.sqrt ((k : ℝ) * Real.log (n : ℝ) / (n : ℝ))) A :=
  let huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let normSq : Fin k → ℝ := fun i ↦ ∑ j : Fin n, (A i j) ^ 2
  have hnormSq_pos : ∀ i, 0 < normSq i :=
    fun i ↦ sum_sq_pos_of_nonempty huniv_ne (hA i)
  let φ : Fin k → ℝ := fun i ↦ 1 / Real.sqrt (normSq i)
  have hφ_ne : ∀ i, φ i ≠ 0 := by
    intro i
    exact div_ne_zero one_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (hnormSq_pos i)))
  have hrow_one : ∀ i, ∑ j : Fin n, (φ i * A i j) ^ 2 = 1 := by
    intro i
    calc
      ∑ j : Fin n, (φ i * A i j) ^ 2
          = ∑ j : Fin n, (φ i) ^ 2 * (A i j) ^ 2 := by
            refine Finset.sum_congr rfl (fun j _ ↦ ?_)
            ring
      _ = (φ i) ^ 2 * ∑ j : Fin n, (A i j) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = (1 / Real.sqrt (normSq i)) ^ 2 * normSq i := rfl
      _ = (1 / normSq i) * normSq i := by
            rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt (hnormSq_pos i))]
      _ = 1 := div_mul_cancel₀ 1 (ne_of_gt (hnormSq_pos i))
  { K₁ := Finset.univ
    K₂ := ∅
    N₁ := Finset.univ
    N₂ := ∅
    φ := φ
    cnt := fun _ ↦ 0
    hist := fun _ _ ↦ Finset.univ
    hK_disj := Finset.disjoint_empty_right _
    hK_union := Finset.union_empty _
    hN_disj := Finset.disjoint_empty_right _
    hN_union := Finset.union_empty _
    hφ_ne := hφ_ne
    hcnt_le := fun _ ↦ Nat.zero_le _
    hcnt_K₁ := fun _ _ ↦ zero_lt_scaleCount hn
    hcnt_K₂ := fun _ h ↦ absurd h (Finset.notMem_empty _)
    hK₁_norm := fun i _ ↦ by
      rw [hrow_one i]
      norm_num
    hK₁_hist_eq := fun i _ ↦ hrow_one i
    hhist_sub := fun _ _ hh ↦ absurd hh (Nat.not_lt_zero _)
    hhist_cur_sub := fun _ ↦ Finset.Subset.refl _
    hhist_ratio := fun _ _ hh ↦ absurd hh (Nat.not_lt_zero _)
    hpot := by
      simp only [Finset.card_empty, CharP.cast_eq_zero, zero_mul, add_zero, Finset.sum_const_zero]
      have hsum : ∑ i ∈ (Finset.univ : Finset (Fin k)), ∑ j ∈ (Finset.univ : Finset (Fin n)),
          (φ i * A i j) ^ 2 = (k : ℝ) := by
        simp [hrow_one]
      linarith }

private lemma step_state {k n : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (A : Matrix (Fin k) (Fin n) ℝ) (hA : ∀ i j, A i j ≠ 0)
    (st : DecompState k n ⌈250 * Real.log (n : ℝ)⌉₊ (1 / 10001)
      (10 ^ 4 * Real.sqrt ((k : ℝ) * Real.log (n : ℝ) / (n : ℝ))) A)
    {j₀ : Fin n} (hj₀ : j₀ ∈ st.N₁)
    (hcol : (1 / 10001 : ℝ) *
      ((10 : ℝ) ^ 4 * Real.sqrt ((k : ℝ) * Real.log (n : ℝ) / (n : ℝ))) ^ 2 ≤
      ∑ i ∈ st.K₁, (st.φ i * A i j₀) ^ 2) :
    ∃ st' : DecompState k n ⌈250 * Real.log (n : ℝ)⌉₊ (1 / 10001)
      (10 ^ 4 * Real.sqrt ((k : ℝ) * Real.log (n : ℝ) / (n : ℝ))) A,
      st'.N₁.card < st.N₁.card := by
  classical
  let S : ℕ := ⌈250 * Real.log (n : ℝ)⌉₊
  let τ : ℝ := 1 / 10001
  let W : ℝ := 10 ^ 4 * Real.sqrt ((k : ℝ) * Real.log (n : ℝ) / (n : ℝ))
  let N₁' : Finset (Fin n) := st.N₁.erase j₀
  let N₂' : Finset (Fin n) := insert j₀ st.N₂
  have hj₀_not_N₂ : j₀ ∉ st.N₂ := Finset.disjoint_left.mp st.hN_disj hj₀
  have hN'_disj : Disjoint N₁' N₂' := by
    rw [Finset.disjoint_insert_right]
    refine ⟨Finset.notMem_erase _ _, ?_⟩
    exact Finset.disjoint_of_subset_left (Finset.erase_subset _ _) st.hN_disj
  have hN'_union : N₁' ∪ N₂' = Finset.univ := by
    ext j
    simp only [N₁', N₂', Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_univ,
      iff_true]
    by_cases hj : j = j₀
    · right; left; exact hj
    · have hu := Finset.ext_iff.mp st.hN_union j
      simp only [Finset.mem_union, Finset.mem_univ, iff_true] at hu
      rcases hu with h1 | h2
      · left; exact ⟨hj, h1⟩
      · right; right; exact h2
  have hN₂'_card : N₂'.card = st.N₂.card + 1 := Finset.card_insert_of_notMem hj₀_not_N₂
  have hpot_after_2a :
      (∑ i ∈ st.K₁, ∑ j ∈ N₁', (st.φ i * A i j) ^ 2) + (N₂'.card : ℝ) * (τ * W ^ 2) ≤
        (k : ℝ) + ∑ i : Fin k, (st.cnt i : ℝ) := by
    have hsplit : ∀ i ∈ st.K₁,
        (∑ j ∈ N₁', (st.φ i * A i j) ^ 2) + (st.φ i * A i j₀) ^ 2 =
          ∑ j ∈ st.N₁, (st.φ i * A i j) ^ 2 := by
      intro i _
      rw [← Finset.add_sum_erase st.N₁ (fun j ↦ (st.φ i * A i j) ^ 2) hj₀]
      ring
    have hsum_split :
        (∑ i ∈ st.K₁, ∑ j ∈ N₁', (st.φ i * A i j) ^ 2) + ∑ i ∈ st.K₁, (st.φ i * A i j₀) ^ 2 =
          ∑ i ∈ st.K₁, ∑ j ∈ st.N₁, (st.φ i * A i j) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl hsplit
    rw [hN₂'_card, Nat.cast_add, Nat.cast_one]
    linarith [st.hpot, hcol]
  have hN₂'_lt : (N₂'.card : ℝ) < (n : ℝ) / 2 := by
    have hsum_nonneg : 0 ≤ ∑ i ∈ st.K₁, ∑ j ∈ N₁', (st.φ i * A i j) ^ 2 :=
      Finset.sum_nonneg (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))
    have hcnt_sum :
        (k : ℝ) + ∑ i : Fin k, (st.cnt i : ℝ) ≤ (k : ℝ) * ((S : ℝ) + 1) := by
      have hle : ∑ i : Fin k, (st.cnt i : ℝ) ≤ ∑ _i : Fin k, (S : ℝ) :=
        Finset.sum_le_sum (fun i _ ↦ by exact_mod_cast st.hcnt_le i)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
      linarith
    have hN₂_mul : (N₂'.card : ℝ) * (τ * W ^ 2) < ((n : ℝ) / 2) * (τ * W ^ 2) := by
      have hle_S : (N₂'.card : ℝ) * (τ * W ^ 2) ≤ (k : ℝ) * ((S : ℝ) + 1) :=
        le_trans (le_add_of_nonneg_left hsum_nonneg) (hpot_after_2a.trans hcnt_sum)
      exact lt_of_le_of_lt hle_S (potential_lt_half_n hn hk)
    have hW_pos : 0 < τ * W ^ 2 := by
      have hn_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hlog_pos : 0 < Real.log (n : ℝ) :=
        lt_of_lt_of_le (by linarith [Real.log_two_gt_d9]) (Real.log_le_log (by norm_num) hn_ge)
      have harg_pos : 0 < (k : ℝ) * Real.log (n : ℝ) / (n : ℝ) := by positivity
      have hW_pos' : 0 < W := by
        dsimp [W]
        positivity
      dsimp [τ]
      positivity
    exact lt_of_mul_lt_mul_right hN₂_mul (le_of_lt hW_pos)
  have hN₁'_nonempty : N₁'.Nonempty := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hcard_lt : (N₂'.card : ℝ) < (n : ℝ) := by linarith
    have hcard_nat : N₂'.card < n := by exact_mod_cast hcard_lt
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have huniv : N₂' = Finset.univ := by
      have hu := hN'_union
      rw [hne, Finset.empty_union] at hu
      exact hu
    rw [huniv, Finset.card_univ, Fintype.card_fin] at hcard_nat
    exact Nat.lt_irrefl n hcard_nat
  let needsRenorm : Fin k → Prop :=
    fun i ↦ i ∈ st.K₁ ∧ ∑ j ∈ N₁', (st.φ i * A i j) ^ 2 ≤ τ
  have hrow_pos : ∀ i, 0 < ∑ j ∈ N₁', (st.φ i * A i j) ^ 2 := fun i ↦
    sum_sq_pos_of_nonempty hN₁'_nonempty (fun j ↦ mul_ne_zero (st.hφ_ne i) (hA i j))
  let φ' : Fin k → ℝ := fun i ↦
    if needsRenorm i then st.φ i / Real.sqrt (∑ j ∈ N₁', (st.φ i * A i j) ^ 2) else st.φ i
  let cnt' : Fin k → ℕ := fun i ↦ if needsRenorm i then st.cnt i + 1 else st.cnt i
  let hist' : Fin k → ℕ → Finset (Fin n) := fun i h ↦
    if needsRenorm i ∧ h = st.cnt i + 1 then N₁' else st.hist i h
  let K₁' : Finset (Fin k) := st.K₁.filter (fun i ↦ cnt' i < S)
  let K₂' : Finset (Fin k) := st.K₂ ∪ st.K₁.filter (fun i ↦ cnt' i = S)
  have hφ'_ne : ∀ i, φ' i ≠ 0 := by
    intro i
    dsimp [φ']
    split_ifs with h
    · exact div_ne_zero (st.hφ_ne i) (ne_of_gt (Real.sqrt_pos.mpr (hrow_pos i)))
    · exact st.hφ_ne i
  have hφ'_norm_renorm : ∀ i, needsRenorm i → ∑ j ∈ N₁', (φ' i * A i j) ^ 2 = 1 := by
    intro i hi
    have hpos := hrow_pos i
    have hmul : ∀ j,
        φ' i * A i j = (st.φ i * A i j) / Real.sqrt (∑ j ∈ N₁', (st.φ i * A i j) ^ 2) := by
      intro j
      dsimp [φ']
      rw [ite_eq_left hi]
      ring
    calc
      ∑ j ∈ N₁', (φ' i * A i j) ^ 2
          = ∑ j ∈ N₁', ((st.φ i * A i j) ^ 2 / (∑ l ∈ N₁', (st.φ i * A i l) ^ 2)) := by
            refine Finset.sum_congr rfl (fun j _ ↦ ?_)
            rw [hmul j, div_pow, Real.sq_sqrt (le_of_lt hpos)]
      _ = (∑ j ∈ N₁', (st.φ i * A i j) ^ 2) / (∑ l ∈ N₁', (st.φ i * A i l) ^ 2) :=
            (Finset.sum_div _ _ _).symm
      _ = 1 := div_self (ne_of_gt hpos)
  have hcnt'_le : ∀ i, cnt' i ≤ S := by
    intro i
    dsimp [cnt']
    split_ifs with hi
    · exact Nat.succ_le_of_lt (st.hcnt_K₁ i hi.1)
    · exact st.hcnt_le i
  have hK'_disj : Disjoint K₁' K₂' := by
    rw [Finset.disjoint_union_right]
    refine ⟨?_, ?_⟩
    · exact Finset.disjoint_of_subset_left (Finset.filter_subset _ _) st.hK_disj
    · rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [K₁', Finset.mem_filter] at hi1 hi2
      omega
  have hK'_union : K₁' ∪ K₂' = Finset.univ := by
    ext i
    simp only [K₁', K₂', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, iff_true]
    have hu := Finset.ext_iff.mp st.hK_union i
    simp only [Finset.mem_union, Finset.mem_univ, iff_true] at hu
    rcases hu with h1 | h2
    · have hle := hcnt'_le i
      rcases lt_or_eq_of_le hle with hlt | heq
      · left; exact ⟨h1, hlt⟩
      · right; right; exact ⟨h1, heq⟩
    · right; left; exact h2
  have hcnt'_K₁ : ∀ i ∈ K₁', cnt' i < S := fun i hi ↦ (Finset.mem_filter.mp hi).2
  have hcnt'_K₂ : ∀ i ∈ K₂', cnt' i = S := by
    intro i hi
    simp only [K₂', Finset.mem_union, Finset.mem_filter] at hi
    rcases hi with h2 | ⟨h1, heq⟩
    · have hnot1 : i ∉ st.K₁ := Finset.disjoint_right.mp st.hK_disj h2
      have hnotnr : ¬ needsRenorm i := fun hn' ↦ hnot1 hn'.1
      dsimp [cnt']
      rw [ite_eq_right hnotnr]
      exact st.hcnt_K₂ i h2
    · exact heq
  have hK₁'_norm : ∀ i ∈ K₁', τ < ∑ j ∈ N₁', (φ' i * A i j) ^ 2 := by
    intro i hi
    have hiK₁ : i ∈ st.K₁ := (Finset.mem_filter.mp hi).1
    by_cases hnr : needsRenorm i
    · rw [hφ'_norm_renorm i hnr]
      norm_num [τ]
    · dsimp [φ']
      rw [ite_eq_right hnr]
      exact lt_of_not_ge (fun hle ↦ hnr ⟨hiK₁, hle⟩)
  have hK₁'_hist_eq : ∀ i ∈ K₁', ∑ j ∈ hist' i (cnt' i), (φ' i * A i j) ^ 2 = 1 := by
    intro i hi
    have hiK₁ : i ∈ st.K₁ := (Finset.mem_filter.mp hi).1
    by_cases hnr : needsRenorm i
    · have hcnt_eq : cnt' i = st.cnt i + 1 := by
        dsimp [cnt']
        exact ite_eq_left hnr
      have hhist_eq : hist' i (cnt' i) = N₁' := by
        dsimp [hist']
        rw [hcnt_eq]
        exact ite_eq_left ⟨hnr, rfl⟩
      rw [hhist_eq]
      exact hφ'_norm_renorm i hnr
    · have hcnt_eq : cnt' i = st.cnt i := by
        dsimp [cnt']
        exact ite_eq_right hnr
      have hhist_eq : hist' i (cnt' i) = st.hist i (st.cnt i) := by
        dsimp [hist']
        rw [hcnt_eq]
        exact ite_eq_right (fun hx ↦ hnr hx.1)
      have hφ_eq : φ' i = st.φ i := by
        dsimp [φ']
        exact ite_eq_right hnr
      rw [hhist_eq, hφ_eq]
      exact st.hK₁_hist_eq i hiK₁
  have hhist'_sub : ∀ i, ∀ h < cnt' i, hist' i (h + 1) ⊆ hist' i h := by
    intro i h hh
    by_cases hnr : needsRenorm i
    · have hcnt_eq : cnt' i = st.cnt i + 1 := by
        dsimp [cnt']
        exact ite_eq_left hnr
      rw [hcnt_eq] at hh
      have hhist_base : hist' i h = st.hist i h := by
        dsimp [hist']
        exact ite_eq_right (fun ⟨_, heq⟩ ↦ by omega)
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hh) with hlt | heq
      · have hhist_succ : hist' i (h + 1) = st.hist i (h + 1) := by
          dsimp [hist']
          exact ite_eq_right (fun ⟨_, heq'⟩ ↦ by omega)
        rw [hhist_succ, hhist_base]
        exact st.hhist_sub i h hlt
      · have hhist_succ : hist' i (h + 1) = N₁' := by
          dsimp [hist']
          exact ite_eq_left ⟨hnr, by omega⟩
        rw [hhist_succ, hhist_base, heq]
        exact Finset.Subset.trans (Finset.erase_subset _ _) (st.hhist_cur_sub i)
    · have hcnt_eq : cnt' i = st.cnt i := by
        dsimp [cnt']
        exact ite_eq_right hnr
      rw [hcnt_eq] at hh
      have h1 : hist' i (h + 1) = st.hist i (h + 1) := by
        dsimp [hist']
        exact ite_eq_right (fun hx ↦ hnr hx.1)
      have h2 : hist' i h = st.hist i h := by
        dsimp [hist']
        exact ite_eq_right (fun hx ↦ hnr hx.1)
      rw [h1, h2]
      exact st.hhist_sub i h hh
  have hhist'_cur_sub : ∀ i, N₁' ⊆ hist' i (cnt' i) := by
    intro i
    by_cases hnr : needsRenorm i
    · have hcnt_eq : cnt' i = st.cnt i + 1 := by
        dsimp [cnt']
        exact ite_eq_left hnr
      have hhist_eq : hist' i (cnt' i) = N₁' := by
        dsimp [hist']
        rw [hcnt_eq]
        exact ite_eq_left ⟨hnr, rfl⟩
      rw [hhist_eq]
    · have hcnt_eq : cnt' i = st.cnt i := by
        dsimp [cnt']
        exact ite_eq_right hnr
      have hhist_eq : hist' i (cnt' i) = st.hist i (st.cnt i) := by
        dsimp [hist']
        rw [hcnt_eq]
        exact ite_eq_right (fun hx ↦ hnr hx.1)
      rw [hhist_eq]
      exact Finset.Subset.trans (Finset.erase_subset _ _) (st.hhist_cur_sub i)
  have hhist'_ratio : ∀ i, ∀ h < cnt' i,
      ∑ j ∈ hist' i (h + 1), (A i j) ^ 2 ≤ τ * ∑ j ∈ hist' i h, (A i j) ^ 2 := by
    intro i h hh
    by_cases hnr : needsRenorm i
    · have hcnt_eq : cnt' i = st.cnt i + 1 := by
        dsimp [cnt']
        exact ite_eq_left hnr
      rw [hcnt_eq] at hh
      have hhist_base : hist' i h = st.hist i h := by
        dsimp [hist']
        exact ite_eq_right (fun ⟨_, heq⟩ ↦ by omega)
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hh) with hlt | heq
      · have hhist_succ : hist' i (h + 1) = st.hist i (h + 1) := by
          dsimp [hist']
          exact ite_eq_right (fun ⟨_, heq'⟩ ↦ by omega)
        rw [hhist_succ, hhist_base]
        exact st.hhist_ratio i h hlt
      · have hhist_succ : hist' i (h + 1) = N₁' := by
          dsimp [hist']
          exact ite_eq_left ⟨hnr, by omega⟩
        rw [hhist_succ, hhist_base, heq]
        have hφ2_pos : 0 < (st.φ i) ^ 2 := sq_pos_of_ne_zero (st.hφ_ne i)
        have h1 : (st.φ i) ^ 2 * ∑ j ∈ N₁', (A i j) ^ 2 = ∑ j ∈ N₁', (st.φ i * A i j) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ ↦ ?_)
          ring
        have h2 :
            (st.φ i) ^ 2 * ∑ j ∈ st.hist i (st.cnt i), (A i j) ^ 2 =
              ∑ j ∈ st.hist i (st.cnt i), (st.φ i * A i j) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ ↦ ?_)
          ring
        have hprev : ∑ j ∈ st.hist i (st.cnt i), (st.φ i * A i j) ^ 2 = 1 :=
          st.hK₁_hist_eq i hnr.1
        have hcur : ∑ j ∈ N₁', (st.φ i * A i j) ^ 2 ≤ τ := hnr.2
        have hscaled :
            (st.φ i) ^ 2 * ∑ j ∈ N₁', (A i j) ^ 2 ≤
              (st.φ i) ^ 2 * (τ * ∑ j ∈ st.hist i (st.cnt i), (A i j) ^ 2) := by
          calc
            (st.φ i) ^ 2 * ∑ j ∈ N₁', (A i j) ^ 2
                = ∑ j ∈ N₁', (st.φ i * A i j) ^ 2 := h1
            _ ≤ τ * 1 := by linarith
            _ = τ * ∑ j ∈ st.hist i (st.cnt i), (st.φ i * A i j) ^ 2 := by rw [hprev]
            _ = τ * ((st.φ i) ^ 2 * ∑ j ∈ st.hist i (st.cnt i), (A i j) ^ 2) := by rw [h2]
            _ = (st.φ i) ^ 2 * (τ * ∑ j ∈ st.hist i (st.cnt i), (A i j) ^ 2) := by ring
        exact le_of_mul_le_mul_left hscaled hφ2_pos
    · have hcnt_eq : cnt' i = st.cnt i := by
        dsimp [cnt']
        exact ite_eq_right hnr
      rw [hcnt_eq] at hh
      have h1 : hist' i (h + 1) = st.hist i (h + 1) := by
        dsimp [hist']
        exact ite_eq_right (fun hx ↦ hnr hx.1)
      have h2 : hist' i h = st.hist i h := by
        dsimp [hist']
        exact ite_eq_right (fun hx ↦ hnr hx.1)
      rw [h1, h2]
      exact st.hhist_ratio i h hh
  have hpot' :
      (∑ i ∈ K₁', ∑ j ∈ N₁', (φ' i * A i j) ^ 2) + (N₂'.card : ℝ) * (τ * W ^ 2) ≤
        (k : ℝ) + ∑ i : Fin k, (cnt' i : ℝ) := by
    have hshrink :
        ∑ i ∈ K₁', ∑ j ∈ N₁', (φ' i * A i j) ^ 2 ≤ ∑ i ∈ st.K₁, ∑ j ∈ N₁', (φ' i * A i j) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))
    have hstep_sum :
        (∑ i ∈ st.K₁, ∑ j ∈ N₁', (φ' i * A i j) ^ 2) -
            ∑ i ∈ st.K₁, ∑ j ∈ N₁', (st.φ i * A i j) ^ 2 ≤
          ∑ i : Fin k, ((cnt' i : ℝ) - (st.cnt i : ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      have hle_K₁ :
          ∑ i ∈ st.K₁, ((∑ j ∈ N₁', (φ' i * A i j) ^ 2) - ∑ j ∈ N₁', (st.φ i * A i j) ^ 2) ≤
            ∑ i ∈ st.K₁, ((cnt' i : ℝ) - (st.cnt i : ℝ)) := by
        refine Finset.sum_le_sum (fun i hi ↦ ?_)
        by_cases hnr : needsRenorm i
        · have h1 : ∑ j ∈ N₁', (φ' i * A i j) ^ 2 = 1 := hφ'_norm_renorm i hnr
          have h2 : 0 ≤ ∑ j ∈ N₁', (st.φ i * A i j) ^ 2 :=
            Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
          have h3 : (cnt' i : ℝ) - (st.cnt i : ℝ) = 1 := by
            have hcnt_eq : cnt' i = st.cnt i + 1 := by
              dsimp [cnt']
              exact ite_eq_left hnr
            rw [hcnt_eq]
            push_cast
            ring
          linarith
        · have h1 : φ' i = st.φ i := by
            dsimp [φ']
            exact ite_eq_right hnr
          have h2 : cnt' i = st.cnt i := by
            dsimp [cnt']
            exact ite_eq_right hnr
          rw [h1, h2]
          ring_nf
          exact le_rfl
      have hle_univ :
          ∑ i ∈ st.K₁, ((cnt' i : ℝ) - (st.cnt i : ℝ)) ≤
            ∑ i : Fin k, ((cnt' i : ℝ) - (st.cnt i : ℝ)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ ↦ ?_)
        dsimp [cnt']
        split_ifs <;> norm_num
      exact le_trans hle_K₁ hle_univ
    have hstep_sum' :
        (∑ i ∈ st.K₁, ∑ j ∈ N₁', (φ' i * A i j) ^ 2) -
            ∑ i ∈ st.K₁, ∑ j ∈ N₁', (st.φ i * A i j) ^ 2 ≤
          (∑ i : Fin k, (cnt' i : ℝ)) - ∑ i : Fin k, (st.cnt i : ℝ) := by
      rwa [Finset.sum_sub_distrib] at hstep_sum
    calc
      (∑ i ∈ K₁', ∑ j ∈ N₁', (φ' i * A i j) ^ 2) + (N₂'.card : ℝ) * (τ * W ^ 2)
          ≤ (∑ i ∈ st.K₁, ∑ j ∈ N₁', (φ' i * A i j) ^ 2) + (N₂'.card : ℝ) * (τ * W ^ 2) :=
            add_le_add hshrink le_rfl
      _ ≤ (∑ i ∈ st.K₁, ∑ j ∈ N₁', (st.φ i * A i j) ^ 2) +
            ((∑ i : Fin k, (cnt' i : ℝ)) - ∑ i : Fin k, (st.cnt i : ℝ)) +
            (N₂'.card : ℝ) * (τ * W ^ 2) := by linarith only [hstep_sum']
      _ ≤ (k : ℝ) + ∑ i : Fin k, (cnt' i : ℝ) := by linarith only [hpot_after_2a]
  refine
    ⟨{ K₁ := K₁'
       K₂ := K₂'
       N₁ := N₁'
       N₂ := N₂'
       φ := φ'
       cnt := cnt'
       hist := hist'
       hK_disj := hK'_disj
       hK_union := hK'_union
       hN_disj := hN'_disj
       hN_union := hN'_union
       hφ_ne := hφ'_ne
       hcnt_le := hcnt'_le
       hcnt_K₁ := hcnt'_K₁
       hcnt_K₂ := hcnt'_K₂
       hK₁_norm := hK₁'_norm
       hK₁_hist_eq := hK₁'_hist_eq
       hhist_sub := hhist'_sub
       hhist_cur_sub := hhist'_cur_sub
       hhist_ratio := hhist'_ratio
       hpot := hpot' }, ?_⟩
  exact Finset.card_erase_lt_of_mem hj₀

private lemma greedy_loop {k n : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (A : Matrix (Fin k) (Fin n) ℝ) (hA : ∀ i j, A i j ≠ 0) :
    ∀ fuel : ℕ,
      ∀ st : DecompState k n ⌈250 * Real.log (n : ℝ)⌉₊ (1 / 10001)
        (10 ^ 4 * Real.sqrt ((k : ℝ) * Real.log (n : ℝ) / (n : ℝ))) A,
      st.N₁.card ≤ fuel →
      ∃ st' : DecompState k n ⌈250 * Real.log (n : ℝ)⌉₊ (1 / 10001)
        (10 ^ 4 * Real.sqrt ((k : ℝ) * Real.log (n : ℝ) / (n : ℝ))) A,
        ∀ j ∈ st'.N₁,
          ∑ i ∈ st'.K₁, (st'.φ i * A i j) ^ 2 <
            (1 / 10001 : ℝ) *
              ((10 : ℝ) ^ 4 * Real.sqrt ((k : ℝ) * Real.log (n : ℝ) / (n : ℝ))) ^ 2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro st hcard
    have hne := state_N₁_nonempty hn hk A st
    have hpos := hne.card_pos
    omega
  | succ fuel ih =>
    intro st hcard
    classical
    by_cases hex : ∃ j ∈ st.N₁,
        (1 / 10001 : ℝ) *
          ((10 : ℝ) ^ 4 * Real.sqrt ((k : ℝ) * Real.log (n : ℝ) / (n : ℝ))) ^ 2 ≤
          ∑ i ∈ st.K₁, (st.φ i * A i j) ^ 2
    · rcases hex with ⟨j₀, hj₀, hcol⟩
      rcases step_state hn hk A hA st hj₀ hcol with ⟨st₁, hlt⟩
      have hle : st₁.N₁.card ≤ fuel := Nat.le_of_lt_succ (lt_of_lt_of_le hlt hcard)
      exact ih st₁ hle
    · push Not at hex
      exact ⟨st, hex⟩

private lemma hist_antitone {α : Type*} (hist : ℕ → Finset α) {S : ℕ}
    (hsub : ∀ h < S, hist (h + 1) ⊆ hist h) :
    ∀ a b, a ≤ b → b ≤ S → hist b ⊆ hist a := by
  intro a b hab hbS
  induction b with
  | zero =>
    have ha : a = 0 := Nat.le_zero.mp hab
    subst ha
    exact Finset.Subset.refl _
  | succ b ih =>
    rcases lt_or_eq_of_le hab with hlt | heq
    · have hab' : a ≤ b := Nat.lt_succ_iff.mp hlt
      exact Finset.Subset.trans (hsub b (Nat.lt_of_succ_le hbS)) (ih hab' (Nat.le_of_succ_le hbS))
    · subst heq
      exact Finset.Subset.refl _

/-! ### Main Matrix Decomposition Theorem -/

/-- For `2 ≤ n` and any real `k × n` matrix `A` with all entries nonzero, there exist
partitions `[k] = K₁ ⊔ K₂` and `[n] = N₁ ⊔ N₂` with `|N₂| ≤ n / 2` and a row rescaling `A'`
of `A` such that:
1. every row of `A'` has unit `ℓ₂`-norm on `N₁`,
2. every column `j ∈ N₁` of `A'|_{K₁}` has `ℓ₂`-norm at most `10⁴ √(k log n / n)`, and
3. for every `i ∈ K₂`, the row `a'ᵢ|_{N₂}` admits `⌈250 log n⌉₊` pairwise disjoint subsets
   `I h ⊆ N₂` forming scales of size at least `100`. -/
theorem exists_matrix_decomposition_with_scales {k n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin k) (Fin n) ℝ) (hA : ∀ i j, A i j ≠ 0) :
    ∃ (K₁ K₂ : Finset (Fin k)) (N₁ N₂ : Finset (Fin n)) (A' : Matrix (Fin k) (Fin n) ℝ),
      Disjoint K₁ K₂ ∧ K₁ ∪ K₂ = Finset.univ ∧
      Disjoint N₁ N₂ ∧ N₁ ∪ N₂ = Finset.univ ∧
      (N₂.card : ℝ) ≤ (n : ℝ) / 2 ∧
      IsRowRescaling A A' ∧
      (∀ i : Fin k, Real.sqrt (∑ j ∈ N₁, (A' i j) ^ 2) = 1) ∧
      (∀ j ∈ N₁, Real.sqrt (∑ i ∈ K₁, (A' i j) ^ 2) ≤
        (10 : ℝ) ^ 4 * Real.sqrt ((k : ℝ) * Real.log (n : ℝ) / (n : ℝ))) ∧
      (∀ i ∈ K₂, ∃ I : Fin ⌈250 * Real.log (n : ℝ)⌉₊ → Finset (Fin n),
        (∀ h, I h ⊆ N₂) ∧
        (∀ h₁ h₂, h₁ ≠ h₂ → Disjoint (I h₁) (I h₂)) ∧
        100 ≤ Real.sqrt (∑ j ∈ I ⟨⌈250 * Real.log (n : ℝ)⌉₊ - 1,
          Nat.sub_lt (zero_lt_scaleCount hn) zero_lt_one⟩, (A' i j) ^ 2) ∧
        ∀ (h : ℕ) (hh : h + 1 < ⌈250 * Real.log (n : ℝ)⌉₊),
          100 * Real.sqrt (∑ j ∈ I ⟨h + 1, hh⟩, (A' i j) ^ 2) ≤
            Real.sqrt (∑ j ∈ I ⟨h, Nat.lt_of_succ_lt hh⟩, (A' i j) ^ 2)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨∅, ∅, Finset.univ, ∅, A, Finset.disjoint_empty_left _, by ext i; exact Fin.elim0 i,
      Finset.disjoint_empty_right _, Finset.union_empty _, ?_, IsRowRescaling.refl A,
      fun i ↦ Fin.elim0 i, ?_, fun i ↦ Fin.elim0 i⟩
    · simp only [Finset.card_empty, CharP.cast_eq_zero]
      positivity
    · intro j _
      simp only [Finset.sum_empty, Real.sqrt_zero]
      positivity
  · let S : ℕ := ⌈250 * Real.log (n : ℝ)⌉₊
    let τ : ℝ := 1 / 10001
    let W : ℝ := 10 ^ 4 * Real.sqrt ((k : ℝ) * Real.log (n : ℝ) / (n : ℝ))
    have hS_pos : 0 < S := zero_lt_scaleCount hn
    have hτ_pos : 0 < τ := by norm_num [τ]
    have hW_nonneg : 0 ≤ W := by positivity
    let st0 := init_state hn A hA
    rcases greedy_loop hn hk A hA st0.N₁.card st0 le_rfl with ⟨st, hterm⟩
    have hN₁_ne : st.N₁.Nonempty := state_N₁_nonempty hn hk A st
    have hN₂_lt : (st.N₂.card : ℝ) < (n : ℝ) / 2 := state_N₂_card_lt hn hk A st
    have hrow_pos : ∀ i : Fin k, 0 < ∑ j ∈ st.N₁, (st.φ i * A i j) ^ 2 := fun i ↦
      sum_sq_pos_of_nonempty hN₁_ne (fun j ↦ mul_ne_zero (st.hφ_ne i) (hA i j))
    let sNorm : Fin k → ℝ := fun i ↦ ∑ j ∈ st.N₁, (st.φ i * A i j) ^ 2
    let φ_final : Fin k → ℝ := fun i ↦ st.φ i / Real.sqrt (sNorm i)
    have hφ_final_ne : ∀ i, φ_final i ≠ 0 := fun i ↦
      div_ne_zero (st.hφ_ne i) (ne_of_gt (Real.sqrt_pos.mpr (hrow_pos i)))
    let A' : Matrix (Fin k) (Fin n) ℝ := Matrix.of (fun i j ↦ φ_final i * A i j)
    refine ⟨st.K₁, st.K₂, st.N₁, st.N₂, A', st.hK_disj, st.hK_union, st.hN_disj, st.hN_union,
      le_of_lt hN₂_lt, ⟨φ_final, hφ_final_ne, fun _ _ ↦ rfl⟩, ?_, ?_, ?_⟩
    · intro i
      have hsq : ∑ j ∈ st.N₁, (A' i j) ^ 2 = 1 := by
        calc
          ∑ j ∈ st.N₁, (A' i j) ^ 2
              = ∑ j ∈ st.N₁, ((st.φ i * A i j) ^ 2 / sNorm i) := by
                refine Finset.sum_congr rfl (fun j _ ↦ ?_)
                have hA' : A' i j = (st.φ i * A i j) / Real.sqrt (sNorm i) := by
                  dsimp [A', φ_final]
                  ring
                rw [hA', div_pow, Real.sq_sqrt (le_of_lt (hrow_pos i))]
          _ = (∑ j ∈ st.N₁, (st.φ i * A i j) ^ 2) / sNorm i := (Finset.sum_div _ _ _).symm
          _ = 1 := div_self (ne_of_gt (hrow_pos i))
      rw [hsq, Real.sqrt_one]
    · intro j hj
      have hcol_sq : ∑ i ∈ st.K₁, (A' i j) ^ 2 ≤ W ^ 2 := by
        have hle_each : ∀ i ∈ st.K₁, (A' i j) ^ 2 ≤ (st.φ i * A i j) ^ 2 / τ := by
          intro i hi
          have hnorm : τ < sNorm i := st.hK₁_norm i hi
          have hA' : (A' i j) ^ 2 = (st.φ i * A i j) ^ 2 / sNorm i := by
            have hA'eq : A' i j = (st.φ i * A i j) / Real.sqrt (sNorm i) := by
              dsimp [A', φ_final]
              ring
            rw [hA'eq, div_pow, Real.sq_sqrt (le_of_lt (hrow_pos i))]
          rw [hA']
          exact div_le_div_of_nonneg_left (sq_nonneg _) hτ_pos (le_of_lt hnorm)
        calc
          ∑ i ∈ st.K₁, (A' i j) ^ 2
              ≤ ∑ i ∈ st.K₁, (st.φ i * A i j) ^ 2 / τ := Finset.sum_le_sum hle_each
          _ = (∑ i ∈ st.K₁, (st.φ i * A i j) ^ 2) / τ := (Finset.sum_div _ _ _).symm
          _ ≤ (τ * W ^ 2) / τ :=
                div_le_div_of_nonneg_right (le_of_lt (hterm j hj)) (le_of_lt hτ_pos)
          _ = W ^ 2 := mul_div_cancel_left₀ (W ^ 2) (ne_of_gt hτ_pos)
      exact Real.sqrt_le_iff.mpr ⟨hW_nonneg, hcol_sq⟩
    · intro i hi
      have hcnt_S : st.cnt i = S := st.hcnt_K₂ i hi
      have hsub_S : ∀ h < S, st.hist i (h + 1) ⊆ st.hist i h := fun h hh ↦
        st.hhist_sub i h (hcnt_S.symm ▸ hh)
      have hcur_S : st.N₁ ⊆ st.hist i S := hcnt_S ▸ st.hhist_cur_sub i
      have hanti := hist_antitone (st.hist i) hsub_S
      let I : Fin S → Finset (Fin n) := fun h ↦ st.hist i h.1 \ st.hist i (h.1 + 1)
      have hratio_A' : ∀ h < S,
          ∑ j ∈ st.hist i (h + 1), (A' i j) ^ 2 ≤ τ * ∑ j ∈ st.hist i h, (A' i j) ^ 2 := by
        intro h hh
        have hraw := st.hhist_ratio i h (hcnt_S.symm ▸ hh)
        have hmul := mul_le_mul_of_nonneg_left hraw (sq_nonneg (φ_final i))
        have hleft :
            (φ_final i) ^ 2 * ∑ j ∈ st.hist i (h + 1), (A i j) ^ 2 =
              ∑ j ∈ st.hist i (h + 1), (A' i j) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ ↦ ?_)
          dsimp [A']
          ring
        have hright :
            (φ_final i) ^ 2 * (τ * ∑ j ∈ st.hist i h, (A i j) ^ 2) =
              τ * ∑ j ∈ st.hist i h, (A' i j) ^ 2 := by
          rw [← mul_assoc, mul_comm ((φ_final i) ^ 2) τ, mul_assoc, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl (fun j _ ↦ ?_)
          dsimp [A']
          ring
        linarith
      have hstep_sq : ∀ (h : ℕ) (hh : h < S),
          100 ^ 2 * ∑ j ∈ st.hist i (h + 1), (A' i j) ^ 2 ≤
            ∑ j ∈ I ⟨h, hh⟩, (A' i j) ^ 2 := by
        intro h hh
        have hsplit :
            ∑ j ∈ I ⟨h, hh⟩, (A' i j) ^ 2 + ∑ j ∈ st.hist i (h + 1), (A' i j) ^ 2 =
              ∑ j ∈ st.hist i h, (A' i j) ^ 2 :=
          Finset.sum_sdiff (hsub_S h hh)
        have hr := hratio_A' h hh
        linarith [hr, hsplit]
      have hI_sub : ∀ h : Fin S, I h ⊆ st.N₂ := by
        intro h j hj
        have hj_not : j ∉ st.hist i (h.1 + 1) := (Finset.mem_sdiff.mp hj).2
        have hN₁_sub : st.N₁ ⊆ st.hist i (h.1 + 1) :=
          Finset.Subset.trans hcur_S (hanti (h.1 + 1) S h.2 le_rfl)
        have hj_not_N₁ : j ∉ st.N₁ := fun hmem ↦ hj_not (hN₁_sub hmem)
        have hu := Finset.ext_iff.mp st.hN_union j
        simp only [Finset.mem_union, Finset.mem_univ, iff_true] at hu
        exact hu.resolve_left hj_not_N₁
      have hI_disj : ∀ h₁ h₂ : Fin S, h₁ ≠ h₂ → Disjoint (I h₁) (I h₂) := by
        intro h₁ h₂ hne
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
        · have hsub12 : st.hist i h₂.1 ⊆ st.hist i (h₁.1 + 1) :=
            hanti (h₁.1 + 1) h₂.1 hlt (Nat.le_of_lt h₂.2)
          exact (Finset.mem_sdiff.mp hj1).2 (hsub12 (Finset.mem_sdiff.mp hj2).1)
        · have hsub21 : st.hist i h₁.1 ⊆ st.hist i (h₂.1 + 1) :=
            hanti (h₂.1 + 1) h₁.1 hlt (Nat.le_of_lt h₁.2)
          exact (Finset.mem_sdiff.mp hj2).2 (hsub21 (Finset.mem_sdiff.mp hj1).1)
      refine ⟨I, hI_sub, hI_disj, ?_, ?_⟩
      · have hS1_lt : S - 1 < S := Nat.sub_lt hS_pos zero_lt_one
        have hstep_last := hstep_sq (S - 1) hS1_lt
        have hsucc_last : S - 1 + 1 = S := Nat.sub_add_cancel hS_pos
        rw [hsucc_last] at hstep_last
        have hN₁_sq : ∑ j ∈ st.N₁, (A' i j) ^ 2 = 1 := by
          calc
            ∑ j ∈ st.N₁, (A' i j) ^ 2
                = ∑ j ∈ st.N₁, ((st.φ i * A i j) ^ 2 / sNorm i) := by
                  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
                  have hA'eq : A' i j = (st.φ i * A i j) / Real.sqrt (sNorm i) := by
                    dsimp [A', φ_final]
                    ring
                  rw [hA'eq, div_pow, Real.sq_sqrt (le_of_lt (hrow_pos i))]
            _ = (∑ j ∈ st.N₁, (st.φ i * A i j) ^ 2) / sNorm i := (Finset.sum_div _ _ _).symm
            _ = 1 := div_self (ne_of_gt (hrow_pos i))
        have h1_le : 1 ≤ ∑ j ∈ st.hist i S, (A' i j) ^ 2 := by
          calc
            (1 : ℝ) = ∑ j ∈ st.N₁, (A' i j) ^ 2 := hN₁_sq.symm
            _ ≤ ∑ j ∈ st.hist i S, (A' i j) ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg hcur_S (fun _ _ _ ↦ sq_nonneg _)
        have h100_sq : (100 : ℝ) ^ 2 ≤ ∑ j ∈ I ⟨S - 1, hS1_lt⟩, (A' i j) ^ 2 := by
          linarith
        exact (Real.le_sqrt (by norm_num) (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))).mpr h100_sq
      · intro h hh
        have hltS : h < S := Nat.lt_of_succ_lt hh
        have hstep_h := hstep_sq h hltS
        have hI_le :
            ∑ j ∈ I ⟨h + 1, hh⟩, (A' i j) ^ 2 ≤ ∑ j ∈ st.hist i (h + 1), (A' i j) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ ↦ sq_nonneg _)
        have hsq_le :
            100 ^ 2 * ∑ j ∈ I ⟨h + 1, hh⟩, (A' i j) ^ 2 ≤ ∑ j ∈ I ⟨h, hltS⟩, (A' i j) ^ 2 :=
          le_trans (mul_le_mul_of_nonneg_left hI_le (by norm_num)) hstep_h
        have hsqrt_le := Real.sqrt_le_sqrt hsq_le
        have hnonneg_next : 0 ≤ ∑ j ∈ I ⟨h + 1, hh⟩, (A' i j) ^ 2 :=
          Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
        rwa [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)] at hsqrt_le

/-! ### Boundary Witness at `n = 1` -/

/-- Counterexample witness at `n = 1, k = 1, A = [[1]]` showing that the matrix decomposition
conclusion fails without the hypothesis `2 ≤ n` (as `Real.log 1 = 0` forces `N₂ = ∅`,
excluding row `0` from `K₁` and preventing any scale of size at least `100` in `K₂`). -/
theorem not_matrix_decomp_fin_one :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of (fun _ _ ↦ (1 : ℝ))
    (∀ i j, A i j ≠ 0) ∧
    ¬ ∃ (K₁ K₂ : Finset (Fin 1)) (N₁ N₂ : Finset (Fin 1)) (A' : Matrix (Fin 1) (Fin 1) ℝ),
      Disjoint K₁ K₂ ∧ K₁ ∪ K₂ = Finset.univ ∧
      Disjoint N₁ N₂ ∧ N₁ ∪ N₂ = Finset.univ ∧
      (N₂.card : ℝ) ≤ (1 : ℝ) / 2 ∧
      IsRowRescaling A A' ∧
      (∀ i, Real.sqrt (∑ j ∈ N₁, (A' i j) ^ 2) = 1) ∧
      (∀ j ∈ N₁, Real.sqrt (∑ i ∈ K₁, (A' i j) ^ 2) ≤
        (10 : ℝ) ^ 4 * Real.sqrt (1 * Real.log 1 / 1)) ∧
      (∀ i ∈ K₂, ∃ s : ℕ, ∃ hs : 0 < s, ⌈250 * Real.log (1 : ℝ)⌉₊ ≤ s ∧
        ∃ I : Fin s → Finset (Fin 1),
          (∀ h, I h ⊆ N₂) ∧
          100 ≤ Real.sqrt (∑ j ∈ I ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩, (A' i j) ^ 2)) := by
  intro A
  refine ⟨fun _ _ ↦ one_ne_zero, ?_⟩
  rintro ⟨K₁, K₂, N₁, N₂, A', hK_disj, hK_union, hN_disj, hN_union, hN₂_card, _, hrow, hcol, hK₂⟩
  have hN₂_eq0 : N₂.card = 0 := by
    have hlt : (N₂.card : ℝ) < 1 := by linarith
    exact Nat.lt_one_iff.mp (by exact_mod_cast hlt)
  have hN₂_empty : N₂ = ∅ := Finset.card_eq_zero.mp hN₂_eq0
  have hN₁_univ : N₁ = Finset.univ := by
    have hu := hN_union
    rw [hN₂_empty, Finset.union_empty] at hu
    exact hu
  have h0_N₁ : (0 : Fin 1) ∈ N₁ := by
    rw [hN₁_univ]
    exact Finset.mem_univ _
  have hcol0 := hcol 0 h0_N₁
  simp only [Real.log_one, mul_zero, zero_div, Real.sqrt_zero] at hcol0
  have hsum_zero : ∑ i ∈ K₁, (A' i 0) ^ 2 = 0 := by
    have hsq : ∑ i ∈ K₁, (A' i 0) ^ 2 ≤ 0 := by
      simpa using (Real.sqrt_le_iff.mp hcol0).2
    exact le_antisymm hsq (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))
  have hrow0 := hrow 0
  rw [hN₁_univ, Finset.univ_unique, Finset.sum_singleton] at hrow0
  have hA00_sq : (A' 0 0) ^ 2 = 1 := by
    have hsq := congrArg (· ^ 2) hrow0
    rw [Real.sq_sqrt (sq_nonneg _), one_pow] at hsq
    exact hsq
  have h0_not_K₁ : (0 : Fin 1) ∉ K₁ := by
    intro hmem
    have hle : (A' 0 0) ^ 2 ≤ ∑ i ∈ K₁, (A' i 0) ^ 2 :=
      Finset.single_le_sum (f := fun i ↦ (A' i 0) ^ 2) (fun _ _ ↦ sq_nonneg _) hmem
    linarith
  have h0_K₂ : (0 : Fin 1) ∈ K₂ := by
    have hu := Finset.ext_iff.mp hK_union 0
    simp only [Finset.mem_union, Finset.mem_univ, iff_true] at hu
    exact hu.resolve_left h0_not_K₁
  rcases hK₂ 0 h0_K₂ with ⟨s, hs_pos, _, I, hI_sub, hI_size⟩
  have hI_empty : I ⟨s - 1, Nat.sub_lt hs_pos zero_lt_one⟩ = ∅ :=
    Finset.subset_empty.mp (hN₂_empty ▸ hI_sub _)
  rw [hI_empty, Finset.sum_empty, Real.sqrt_zero] at hI_size
  linarith

end Papers.arxiv_2510_16592

end
