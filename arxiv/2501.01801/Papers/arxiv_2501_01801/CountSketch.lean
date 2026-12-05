module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David P. Woodruff, Taisuke Yasuda, "John
   Ellipsoids via Lazy Updates", arXiv:2501.01801, https://arxiv.org/abs/2501.01801. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01801.LeverageSampling
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Module
import Mathlib.MeasureTheory.Measure.Sum

/-!
# CountSketch Subspace Embedding and Pairwise PSD Median Boosting

This module formalizes:
1. Input sparsity `nnz A` and the Clarkson–Woodruff (2013) CountSketch subspace embedding
   (`countSketchMatrix`, `countSketchMeasure`), proving the Frobenius second-moment bound
   `E[‖(S U)ᵀ (S U) - I‖_F²] ≤ 2 r² / s` and constant-probability `(1 ± ε₀)` subspace embedding.
2. High-probability boosting (`countSketchMultiMeasure`, `psdMedianIdx`) via `L = O(log(1 / δ))`
   independent CountSketch trials and deterministic pairwise PSD median selection.

## Main results

* `Papers.arxiv_2501_01801.nnz`: number of nonzero entries of a real matrix.
* `Papers.arxiv_2501_01801.countSketch_subspace_embedding`: constant-probability `(1 ± ε₀)`
  CountSketch subspace embedding (`s = max 1 ⌈8 d² / ε₀²⌉₊`, probability `≥ 3 / 4`).
* `Papers.arxiv_2501_01801.countSketch_boosted_embedding`: boosted `L`-trial CountSketch with
  pairwise PSD median selection (probability `≥ 1 - δ / 2`).
-/

public section

namespace Papers.arxiv_2501_01801

open MeasureTheory
open scoped Matrix MatrixOrder

/-! ### Section 1: Input sparsity and CountSketch subspace embedding (Clarkson–Woodruff 2013) -/

/-- Number of nonzero entries `nnz(A)` of a matrix `A : Matrix (Fin n) (Fin d) ℝ`. -/
noncomputable def nnz {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) : ℕ :=
  by classical exact (Finset.univ.filter fun p : Fin n × Fin d ↦ A p.1 p.2 ≠ 0).card

theorem nnz_le_mul {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) : nnz A ≤ n * d := by
  classical
  unfold nnz
  have h := Finset.card_filter_le (Finset.univ : Finset (Fin n × Fin d))
    (fun p ↦ A p.1 p.2 ≠ 0)
  simpa [Fintype.card_prod, Fintype.card_fin] using h

/-- Rademacher sign `±1` encoded by a Boolean. -/
def countSketchSign (b : Bool) : ℝ := if b then 1 else -1

/-- CountSketch matrix `S(h, b) ∈ ℝ^{s × n}` mapping row `i` to bucket `h i` with sign `±1`. -/
def countSketchMatrix {n s : ℕ} (h : Fin n → Fin s) (b : Fin n → Bool) :
    Matrix (Fin s) (Fin n) ℝ :=
  fun r i ↦ if h i = r then countSketchSign (b i) else 0

/-- Uniform probability weight of a single CountSketch outcome `(h, b)`. -/
noncomputable def countSketchWeight (n s : ℕ) : ℝ :=
  ((s : ℝ) ^ n * (2 : ℝ) ^ n)⁻¹

/-- Uniform probability measure on CountSketch outcomes `(Fin n → Fin s) × (Fin n → Bool)`. -/
noncomputable def countSketchMeasure (n s : ℕ) :
    Measure ((Fin n → Fin s) × (Fin n → Bool)) :=
  Measure.sum fun ω ↦ ENNReal.ofReal (countSketchWeight n s) • Measure.dirac ω

theorem isProbabilityMeasure_countSketchMeasure {n s : ℕ} (hs : 1 ≤ s) :
    IsProbabilityMeasure (countSketchMeasure n s) := by
  refine ⟨?_⟩
  rw [countSketchMeasure, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  have hterm : ∀ ω : (Fin n → Fin s) × (Fin n → Bool),
      (ENNReal.ofReal (countSketchWeight n s) • Measure.dirac ω) Set.univ =
        ENNReal.ofReal (countSketchWeight n s) := by
    intro ω
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ]
    simp
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hden : (0 : ℝ) < (s : ℝ) ^ n * (2 : ℝ) ^ n := by positivity
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hprod : ((s ^ n * 2 ^ n : ℕ) : ℝ) * countSketchWeight n s = 1 := by
    unfold countSketchWeight
    push_cast
    exact mul_inv_cancel₀ hden.ne'
  rw [hprod, ENNReal.ofReal_one]

private theorem countSketch_apply_quad {n r s : ℕ} (h : Fin n → Fin s) (b : Fin n → Bool)
    (U : Matrix (Fin n) (Fin r) ℝ) (p q : Fin r) :
    ((countSketchMatrix h b * U)ᵀ * (countSketchMatrix h b * U)) p q =
      ∑ i : Fin n, ∑ j : Fin n,
        if h i = h j then countSketchSign (b i) * countSketchSign (b j) * U i p * U j q else 0 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, countSketchMatrix]
  have hcol : ∀ (t : Fin s) (c : Fin r),
      (∑ i : Fin n, (if h i = t then countSketchSign (b i) else 0) * U i c) =
        ∑ i : Fin n, if h i = t then countSketchSign (b i) * U i c else 0 := by
    intro t c
    refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
  simp_rw [hcol, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single (h i)]
  · by_cases hij : h i = h j
    · simp only [hij, ↓reduceIte]; ring
    · have hji : h j ≠ h i := Ne.symm hij
      simp [hij, hji]
  · intro t _ hti
    simp [Ne.symm hti]
  · intro hm; exact absurd (Finset.mem_univ (h i)) hm

private theorem countSketch_err_apply {n r s : ℕ} (h : Fin n → Fin s) (b : Fin n → Bool)
    {U : Matrix (Fin n) (Fin r) ℝ} (hU : Uᵀ * U = 1) (p q : Fin r) :
    ((countSketchMatrix h b * U)ᵀ * (countSketchMatrix h b * U) -
      (1 : Matrix (Fin r) (Fin r) ℝ)) p q =
      ∑ i : Fin n, ∑ j : Fin n,
        if i ≠ j ∧ h i = h j
        then countSketchSign (b i) * countSketchSign (b j) * U i p * U j q else 0 := by
  rw [Matrix.sub_apply, countSketch_apply_quad]
  have hdiag : (1 : Matrix (Fin r) (Fin r) ℝ) p q =
      ∑ i : Fin n, U i p * U i q := by
    rw [← hU, Matrix.mul_apply]
    simp [Matrix.transpose_apply]
  rw [hdiag, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hsq : countSketchSign (b i) * countSketchSign (b i) = 1 := by
    unfold countSketchSign; cases b i <;> norm_num
  have hself : (if h i = h i then countSketchSign (b i) * countSketchSign (b i) * U i p * U i q
      else 0) - U i p * U i q = 0 := by
    simp [hsq]
  rw [add_sub_right_comm, hself, zero_add]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : i ≠ j := Ne.symm (Finset.mem_erase.mp hj).1
  simp [hji]

private theorem sum_rademacher_four {n : ℕ} (i j i' j' : Fin n)
    (hij : i ≠ j) (hij' : i' ≠ j') :
    (∑ b : Fin n → Bool,
        countSketchSign (b i) * countSketchSign (b j) *
          countSketchSign (b i') * countSketchSign (b j')) =
      if (i' = i ∧ j' = j) ∨ (i' = j ∧ j' = i) then (2 : ℝ) ^ n else 0 := by
  have hsq : ∀ c : Bool, countSketchSign c * countSketchSign c = 1 := fun c ↦ by
    unfold countSketchSign; cases c <;> norm_num
  have hflip_zero : ∀ k : Fin n,
      (∀ b : Fin n → Bool,
        countSketchSign (Function.update b k (!b k) i) *
        countSketchSign (Function.update b k (!b k) j) *
        countSketchSign (Function.update b k (!b k) i') *
        countSketchSign (Function.update b k (!b k) j') =
        -(countSketchSign (b i) * countSketchSign (b j) *
          countSketchSign (b i') * countSketchSign (b j'))) →
      (∑ b : Fin n → Bool,
        countSketchSign (b i) * countSketchSign (b j) *
          countSketchSign (b i') * countSketchSign (b j')) = 0 := by
    intro k hneg
    let φ : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun b ↦ Function.update b k (!b k)
        invFun := fun b ↦ Function.update b k (!b k)
        left_inv := fun b ↦ by
          ext r; by_cases hr : r = k
          · subst hr; simp
          · simp [Function.update, hr]
        right_inv := fun b ↦ by
          ext r; by_cases hr : r = k
          · subst hr; simp
          · simp [Function.update, hr] }
    have hsum : (∑ b : Fin n → Bool,
        countSketchSign (b i) * countSketchSign (b j) *
          countSketchSign (b i') * countSketchSign (b j')) =
        -(∑ b : Fin n → Bool,
          countSketchSign (b i) * countSketchSign (b j) *
            countSketchSign (b i') * countSketchSign (b j')) := by
      conv_lhs => rw [← Equiv.sum_comp φ]
      simp_rw [φ, Equiv.coe_fn_mk, hneg, Finset.sum_neg_distrib]
    linarith
  have hsign_not : ∀ c : Bool, countSketchSign (!c) = -countSketchSign c := fun c ↦ by
    unfold countSketchSign; cases c <;> norm_num
  by_cases hmatch : (i' = i ∧ j' = j) ∨ (i' = j ∧ j' = i)
  · simp only [hmatch, ↓reduceIte]
    have h1 : ∀ b : Fin n → Bool,
        countSketchSign (b i) * countSketchSign (b j) *
          countSketchSign (b i') * countSketchSign (b j') = 1 := by
      intro b
      rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · calc countSketchSign (b i') * countSketchSign (b j') *
              countSketchSign (b i') * countSketchSign (b j')
            = (countSketchSign (b i') * countSketchSign (b i')) *
              (countSketchSign (b j') * countSketchSign (b j')) := by ring
          _ = 1 := by rw [hsq, hsq, one_mul]
      · calc countSketchSign (b j') * countSketchSign (b i') *
              countSketchSign (b i') * countSketchSign (b j')
            = (countSketchSign (b j') * countSketchSign (b j')) *
              (countSketchSign (b i') * countSketchSign (b i')) := by ring
          _ = 1 := by rw [hsq, hsq, one_mul]
    simp_rw [h1]
    simp [Fintype.card_bool, Fintype.card_fin]
  · simp only [hmatch, ↓reduceIte]
    by_cases hi'i : i' = i
    · have hj'j : j' ≠ j := fun h ↦ hmatch (Or.inl ⟨hi'i, h⟩)
      have hj'i : j' ≠ i := by rw [← hi'i]; exact Ne.symm hij'
      refine hflip_zero j' fun b ↦ ?_
      simp [Function.update, hj'i.symm, hj'j.symm, hij', hsign_not]
    · by_cases hi'j : i' = j
      · have hj'i : j' ≠ i := fun h ↦ hmatch (Or.inr ⟨hi'j, h⟩)
        have hj'j : j' ≠ j := by rw [← hi'j]; exact Ne.symm hij'
        refine hflip_zero j' fun b ↦ ?_
        simp [Function.update, hj'i.symm, hj'j.symm, hij', hsign_not]
      · refine hflip_zero i' fun b ↦ ?_
        simp [Function.update, Ne.symm hi'i, Ne.symm hi'j, Ne.symm hij', hsign_not]

private theorem sum_hash_eq {n s : ℕ} (_hs : 1 ≤ s) {i j : Fin n} (hij : i ≠ j) :
    (∑ h : Fin n → Fin s, if h i = h j then (1 : ℝ) else 0) = (s : ℝ) ^ (n - 1) := by
  let split : (Fin n → Fin s) ≃ Fin s × ({k : Fin n // k ≠ i} → Fin s) :=
    { toFun := fun h ↦ (h i, fun k ↦ h k.1)
      invFun := fun p k ↦ if hk : k = i then p.1 else p.2 ⟨k, hk⟩
      left_inv := fun h ↦ by
        ext k; by_cases hk : k = i
        · subst hk; simp
        · simp [hk]
      right_inv := fun ⟨a, f⟩ ↦ by
        ext
        · simp
        · rename_i k; simp [k.2] }
  rw [← Equiv.sum_comp split.symm, Fintype.sum_prod_type, Finset.sum_comm]
  have hinner : ∀ f : {k : Fin n // k ≠ i} → Fin s,
      (∑ a : Fin s, if split.symm (a, f) i = split.symm (a, f) j then (1 : ℝ) else 0) = 1 := by
    intro f
    have hi : ∀ a : Fin s, split.symm (a, f) i = a := fun a ↦ by simp [split]
    have hj : ∀ a : Fin s, split.symm (a, f) j = f ⟨j, Ne.symm hij⟩ := fun a ↦ by
      simp [split, Ne.symm hij]
    simp_rw [hi, hj]
    rw [Finset.sum_eq_single (f ⟨j, Ne.symm hij⟩)]
    · simp
    · intro a _ hne; simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [hinner]
  have hcard : Fintype.card {k : Fin n // k ≠ i} = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    simp
  simp [hcard, Fintype.card_fin]

/-- **Clarkson–Woodruff (2013) Frobenius second-moment bound**: for any column-orthonormal
`U : Matrix (Fin n) (Fin r) ℝ` (`Uᵀ * U = 1`) and `s ≥ 1`,
`E[‖(S U)ᵀ (S U) - I‖_F²] ≤ 2 r² / s`. -/
theorem countSketch_frob_second_moment {n r s : ℕ} (hs : 1 ≤ s)
    {U : Matrix (Fin n) (Fin r) ℝ} (hU : Uᵀ * U = 1) :
    ∑ ω : (Fin n → Fin s) × (Fin n → Bool),
      countSketchWeight n s *
        ∑ p : Fin r, ∑ q : Fin r,
          (((countSketchMatrix ω.1 ω.2 * U)ᵀ * (countSketchMatrix ω.1 ω.2 * U) -
            (1 : Matrix (Fin r) (Fin r) ℝ)) p q) ^ 2 ≤
      2 * (r : ℝ) ^ 2 / (s : ℝ) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hpair : ∀ p q : Fin r,
      ∑ ω : (Fin n → Fin s) × (Fin n → Bool),
        countSketchWeight n s *
          (((countSketchMatrix ω.1 ω.2 * U)ᵀ * (countSketchMatrix ω.1 ω.2 * U) -
            (1 : Matrix (Fin r) (Fin r) ℝ)) p q) ^ 2 =
      (s : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin n,
        if i ≠ j then U i p ^ 2 * U j q ^ 2 + U i p * U j q * (U j p * U i q) else 0 := by
    intro p q
    simp_rw [countSketch_err_apply _ _ hU p q, sq]
    rw [← Finset.mul_sum, Fintype.sum_prod_type]
    have hexpand : ∀ (h : Fin n → Fin s) (b : Fin n → Bool),
        (∑ i : Fin n, ∑ j : Fin n,
          if i ≠ j ∧ h i = h j then countSketchSign (b i) * countSketchSign (b j) * U i p * U j q
          else 0) *
        (∑ i' : Fin n, ∑ j' : Fin n,
          if i' ≠ j' ∧ h i' = h j'
          then countSketchSign (b i') * countSketchSign (b j') * U i' p * U j' q else 0) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ i' : Fin n, ∑ j' : Fin n,
          if i ≠ j ∧ h i = h j ∧ i' ≠ j' ∧ h i' = h j' then
            (countSketchSign (b i) * countSketchSign (b j) *
              countSketchSign (b i') * countSketchSign (b j')) *
            (U i p * U j q * U i' p * U j' q)
          else 0 := by
      intro h b
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
      by_cases h1 : i ≠ j ∧ h i = h j
      · by_cases h2 : i' ≠ j' ∧ h i' = h j'
        · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1.1, h1.2, h2.1, h2.2⟩]
          ring
        · have hnot : ¬ (i ≠ j ∧ h i = h j ∧ i' ≠ j' ∧ h i' = h j') := fun hc ↦
            h2 ⟨hc.2.2.1, hc.2.2.2⟩
          rw [ite_eq_right h2, ite_eq_right hnot, mul_zero]
      · have hnot : ¬ (i ≠ j ∧ h i = h j ∧ i' ≠ j' ∧ h i' = h j') := fun hc ↦
          h1 ⟨hc.1, hc.2.1⟩
        rw [ite_eq_right h1, ite_eq_right hnot, zero_mul]
    simp_rw [hexpand]
    -- Swap sum over `b` inside the 4-fold sum over `(i, j, i', j')`.
    have hswap_b : ∀ h : Fin n → Fin s,
        (∑ b : Fin n → Bool, ∑ i : Fin n, ∑ j : Fin n, ∑ i' : Fin n, ∑ j' : Fin n,
          if i ≠ j ∧ h i = h j ∧ i' ≠ j' ∧ h i' = h j' then
            (countSketchSign (b i) * countSketchSign (b j) *
              countSketchSign (b i') * countSketchSign (b j')) *
            (U i p * U j q * U i' p * U j' q)
          else 0) =
        (2 : ℝ) ^ n * ∑ i : Fin n, ∑ j : Fin n,
          if i ≠ j ∧ h i = h j then U i p ^ 2 * U j q ^ 2 + U i p * U j q * (U j p * U i q)
          else 0 := by
      intro h
      rw [Finset.sum_comm]
      have h1 : ∀ i : Fin n,
          (∑ b : Fin n → Bool, ∑ j : Fin n, ∑ i' : Fin n, ∑ j' : Fin n,
            if i ≠ j ∧ h i = h j ∧ i' ≠ j' ∧ h i' = h j' then
              (countSketchSign (b i) * countSketchSign (b j) *
                countSketchSign (b i') * countSketchSign (b j')) *
              (U i p * U j q * U i' p * U j' q)
            else 0) =
          (2 : ℝ) ^ n * ∑ j : Fin n,
            if i ≠ j ∧ h i = h j then U i p ^ 2 * U j q ^ 2 + U i p * U j q * (U j p * U i q)
            else 0 := by
        intro i
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hij_h : i ≠ j ∧ h i = h j
        · rw [ite_eq_left hij_h]
          have hcond : ∀ (b : Fin n → Bool) (i' j' : Fin n),
              (if i ≠ j ∧ h i = h j ∧ i' ≠ j' ∧ h i' = h j' then
                (countSketchSign (b i) * countSketchSign (b j) *
                  countSketchSign (b i') * countSketchSign (b j')) *
                (U i p * U j q * U i' p * U j' q)
              else 0) =
              if i' ≠ j' ∧ h i' = h j' then
                (countSketchSign (b i) * countSketchSign (b j) *
                  countSketchSign (b i') * countSketchSign (b j')) *
                (U i p * U j q * U i' p * U j' q)
              else 0 := fun b i' j' ↦ by
            by_cases h' : i' ≠ j' ∧ h i' = h j'
            · rw [ite_eq_left ⟨hij_h.1, hij_h.2, h'.1, h'.2⟩, ite_eq_left h']
            · have hn : ¬ (i ≠ j ∧ h i = h j ∧ i' ≠ j' ∧ h i' = h j') := fun hc ↦
                h' ⟨hc.2.2.1, hc.2.2.2⟩
              rw [ite_eq_right hn, ite_eq_right h']
          simp_rw [hcond]
          rw [Finset.sum_comm]
          have h2 : ∀ i' : Fin n,
              (∑ b : Fin n → Bool, ∑ j' : Fin n,
                if i' ≠ j' ∧ h i' = h j' then
                  (countSketchSign (b i) * countSketchSign (b j) *
                    countSketchSign (b i') * countSketchSign (b j')) *
                  (U i p * U j q * U i' p * U j' q)
                else 0) =
              ∑ j' : Fin n,
                if i' ≠ j' ∧ h i' = h j' then
                  (if (i' = i ∧ j' = j) ∨ (i' = j ∧ j' = i) then (2 : ℝ) ^ n else 0) *
                  (U i p * U j q * U i' p * U j' q)
                else 0 := by
            intro i'
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j' _ ↦ ?_
            by_cases hij' : i' ≠ j' ∧ h i' = h j'
            · simp_rw [ite_eq_left hij']
              rw [← Finset.sum_mul, sum_rademacher_four i j i' j' hij_h.1 hij'.1]
            · simp_rw [ite_eq_right hij']
              simp
          simp_rw [h2]
          -- Only `(i', j') = (i, j)` and `(i', j') = (j, i)` survive.
          have hcollapse :
              (∑ i' : Fin n, ∑ j' : Fin n,
                if i' ≠ j' ∧ h i' = h j' then
                  (if (i' = i ∧ j' = j) ∨ (i' = j ∧ j' = i) then (2 : ℝ) ^ n else 0) *
                  (U i p * U j q * U i' p * U j' q)
                else 0) =
              (2 : ℝ) ^ n * (U i p ^ 2 * U j q ^ 2 + U i p * U j q * (U j p * U i q)) := by
            have hterm' : ∀ i' j' : Fin n,
                (if i' ≠ j' ∧ h i' = h j' then
                  (if (i' = i ∧ j' = j) ∨ (i' = j ∧ j' = i) then (2 : ℝ) ^ n else 0) *
                  (U i p * U j q * U i' p * U j' q)
                else 0) =
                (if i' = i ∧ j' = j then (2 : ℝ) ^ n * (U i p ^ 2 * U j q ^ 2) else 0) +
                (if i' = j ∧ j' = i
                  then (2 : ℝ) ^ n * (U i p * U j q * (U j p * U i q)) else 0) := by
              intro i' j'
              by_cases h11 : i' = i ∧ j' = j
              · rcases h11 with ⟨rfl, rfl⟩
                have hne : ¬ (i' = j' ∧ j' = i') := fun hc ↦ hij_h.1 hc.1
                rw [ite_eq_left hij_h, ite_eq_left (Or.inl ⟨rfl, rfl⟩),
                  ite_eq_left ⟨rfl, rfl⟩, ite_eq_right hne, add_zero]
                ring
              · by_cases h22 : i' = j ∧ j' = i
                · rcases h22 with ⟨rfl, rfl⟩
                  have hne1 : i' ≠ j' := Ne.symm hij_h.1
                  have hheq : h i' = h j' := hij_h.2.symm
                  rw [ite_eq_left ⟨hne1, hheq⟩, ite_eq_left (Or.inr ⟨rfl, rfl⟩),
                    ite_eq_right h11, ite_eq_left ⟨rfl, rfl⟩, zero_add]
                  ring
                · simp [h11, h22]
            simp_rw [hterm', Finset.sum_add_distrib]
            have hA : (∑ i' : Fin n, ∑ j' : Fin n,
                if i' = i ∧ j' = j then (2 : ℝ) ^ n * (U i p ^ 2 * U j q ^ 2) else 0) =
                (2 : ℝ) ^ n * (U i p ^ 2 * U j q ^ 2) := by
              rw [Finset.sum_eq_single i]
              · rw [Finset.sum_eq_single j]
                · simp
                · intro j' _ hne; simp [hne]
                · intro hm; exact absurd (Finset.mem_univ j) hm
              · intro i' _ hne
                refine Finset.sum_eq_zero fun j' _ ↦ by simp [hne]
              · intro hm; exact absurd (Finset.mem_univ i) hm
            have hB : (∑ i' : Fin n, ∑ j' : Fin n,
                if i' = j ∧ j' = i then (2 : ℝ) ^ n * (U i p * U j q * (U j p * U i q)) else 0) =
                (2 : ℝ) ^ n * (U i p * U j q * (U j p * U i q)) := by
              rw [Finset.sum_eq_single j]
              · rw [Finset.sum_eq_single i]
                · simp
                · intro j' _ hne; simp [hne]
                · intro hm; exact absurd (Finset.mem_univ i) hm
              · intro i' _ hne
                refine Finset.sum_eq_zero fun j' _ ↦ by simp [hne]
              · intro hm; exact absurd (Finset.mem_univ j) hm
            rw [hA, hB]; ring
          exact hcollapse
        · simp only [hij_h, ↓reduceIte, mul_zero]
          refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun i' _ ↦
            Finset.sum_eq_zero fun j' _ ↦ ?_
          have hnot : ¬ (i ≠ j ∧ h i = h j ∧ i' ≠ j' ∧ h i' = h j') := fun hc ↦
            hij_h ⟨hc.1, hc.2.1⟩
          simp [hnot]
      simp_rw [h1]
      rw [← Finset.mul_sum]
    simp_rw [hswap_b, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap_h :
        (∑ i : Fin n, ∑ h : Fin n → Fin s, ∑ j : Fin n,
          if i ≠ j ∧ h i = h j then U i p ^ 2 * U j q ^ 2 + U i p * U j q * (U j p * U i q)
          else 0) =
        (s : ℝ) ^ (n - 1) * ∑ i : Fin n, ∑ j : Fin n,
          if i ≠ j then U i p ^ 2 * U j q ^ 2 + U i p * U j q * (U j p * U i q) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i ≠ j
      · rw [ite_eq_left hij]
        have hfac : ∀ h : Fin n → Fin s,
            (if i ≠ j ∧ h i = h j
              then U i p ^ 2 * U j q ^ 2 + U i p * U j q * (U j p * U i q) else 0) =
            (if h i = h j then (1 : ℝ) else 0) *
              (U i p ^ 2 * U j q ^ 2 + U i p * U j q * (U j p * U i q)) := fun h ↦ by
          by_cases hh : h i = h j
          · rw [ite_eq_left ⟨hij, hh⟩, ite_eq_left hh, one_mul]
          · have hn : ¬ (i ≠ j ∧ h i = h j) := fun hc ↦ hh hc.2
            rw [ite_eq_right hn, ite_eq_right hh, zero_mul]
        simp_rw [hfac, ← Finset.sum_mul, sum_hash_eq hs hij]
      · have hnot : ∀ h : Fin n → Fin s, ¬ (i ≠ j ∧ h i = h j) := fun _ hc ↦ hij hc.1
        simp_rw [ite_eq_right (hnot _), ite_eq_right hij]
        simp
    rw [hswap_h]
    by_cases hn0 : n = 0
    · subst hn0
      simp
    · have hpow : (s : ℝ) ^ n = (s : ℝ) * (s : ℝ) ^ (n - 1) := by
        cases n with
        | zero => exact absurd rfl hn0
        | succ m => simp [pow_succ']
      unfold countSketchWeight
      rw [hpow]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hs1pos : (0 : ℝ) < (s : ℝ) ^ (n - 1) := by positivity
      field_simp [hs_pos.ne', h2pos.ne', hs1pos.ne']
  -- Sum `hpair` over all `(p, q) : Fin r × Fin r`.
  have htotal :
      (∑ ω : (Fin n → Fin s) × (Fin n → Bool),
        countSketchWeight n s *
          ∑ p : Fin r, ∑ q : Fin r,
            (((countSketchMatrix ω.1 ω.2 * U)ᵀ * (countSketchMatrix ω.1 ω.2 * U) -
            (1 : Matrix (Fin r) (Fin r) ℝ)) p q) ^ 2) =
      (s : ℝ)⁻¹ * ∑ p : Fin r, ∑ q : Fin r, ∑ i : Fin n, ∑ j : Fin n,
        if i ≠ j then U i p ^ 2 * U j q ^ 2 + U i p * U j q * (U j p * U i q) else 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 : ∀ p : Fin r,
        (∑ ω : (Fin n → Fin s) × (Fin n → Bool), ∑ q : Fin r,
          countSketchWeight n s *
            (((countSketchMatrix ω.1 ω.2 * U)ᵀ * (countSketchMatrix ω.1 ω.2 * U) -
            (1 : Matrix (Fin r) (Fin r) ℝ)) p q) ^ 2) =
        ∑ q : Fin r, (s : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin n,
          if i ≠ j then U i p ^ 2 * U j q ^ 2 + U i p * U j q * (U j p * U i q) else 0 := by
      intro p
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun q _ ↦ hpair p q
    simp_rw [h1, ← Finset.mul_sum]
  rw [htotal]
  have hcol_norm : ∀ p : Fin r, ∑ i : Fin n, U i p ^ 2 = 1 := by
    intro p
    have h := congrFun (congrFun hU p) p
    simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using h
  have hcol_inner : ∀ p q : Fin r, ∑ i : Fin n, U i p * U i q = if p = q then 1 else 0 := by
    intro p q
    have h := congrFun (congrFun hU p) q
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
  have hsum_bound :
      (∑ p : Fin r, ∑ q : Fin r, ∑ i : Fin n, ∑ j : Fin n,
        if i ≠ j then U i p ^ 2 * U j q ^ 2 + U i p * U j q * (U j p * U i q) else 0) ≤
      (r : ℝ) ^ 2 + (r : ℝ) := by
    have hsplit : ∀ p q : Fin r,
        (∑ i : Fin n, ∑ j : Fin n,
          if i ≠ j then U i p ^ 2 * U j q ^ 2 + U i p * U j q * (U j p * U i q) else 0) ≤
        (∑ i : Fin n, U i p ^ 2) * (∑ j : Fin n, U j q ^ 2) +
          (∑ i : Fin n, U i p * U i q) ^ 2 := by
      intro p q
      have h1 : (∑ i : Fin n, ∑ j : Fin n,
          if i ≠ j then U i p ^ 2 * U j q ^ 2 + U i p * U j q * (U j p * U i q) else 0) =
          (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then U i p ^ 2 * U j q ^ 2 else 0) +
          (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then (U i p * U i q) * (U j p * U j q) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> ring
      have hA : (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then U i p ^ 2 * U j q ^ 2 else 0) ≤
          (∑ i : Fin n, U i p ^ 2) * (∑ j : Fin n, U j q ^ 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        split_ifs
        · exact le_refl _
        · positivity
      have hB : (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then (U i p * U i q) * (U j p * U j q) else 0) ≤
          (∑ i : Fin n, U i p * U i q) ^ 2 := by
        have hdiag_nn : 0 ≤ ∑ i : Fin n, (U i p * U i q) ^ 2 :=
          Finset.sum_nonneg fun i _ ↦ sq_nonneg _
        have hfull : (∑ i : Fin n, U i p * U i q) ^ 2 =
            (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then (U i p * U i q) * (U j p * U j q) else 0) +
            ∑ i : Fin n, (U i p * U i q) ^ 2 := by
          rw [sq, Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add, sq]
          rw [add_comm]
          congr 1
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hne : i ≠ j := Ne.symm (Finset.mem_erase.mp hj).1
          simp [hne]
        linarith
      linarith
    calc _ ≤ ∑ p : Fin r, ∑ q : Fin r,
          ((∑ i : Fin n, U i p ^ 2) * (∑ j : Fin n, U j q ^ 2) +
            (∑ i : Fin n, U i p * U i q) ^ 2) :=
          Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ hsplit p q
      _ = ∑ p : Fin r, ∑ q : Fin r, ((1 : ℝ) + (if p = q then 1 else 0) ^ 2) := by
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
          rw [hcol_norm p, hcol_norm q, hcol_inner p q, one_mul]
      _ = (r : ℝ) ^ 2 + (r : ℝ) := by
          have hsq_ite : ∀ p q : Fin r, (if p = q then (1 : ℝ) else 0) ^ 2 =
              if p = q then 1 else 0 := fun p q ↦ by split_ifs <;> norm_num
          simp_rw [hsq_ite, Finset.sum_add_distrib]
          have h1 : ∑ _p : Fin r, ∑ _q : Fin r, (1 : ℝ) = (r : ℝ) ^ 2 := by
            simp [sq]
          have h2 : ∑ p : Fin r, ∑ q : Fin r, (if p = q then (1 : ℝ) else 0) = (r : ℝ) := by
            have hi : ∀ p : Fin r, ∑ q : Fin r, (if p = q then (1 : ℝ) else 0) = 1 := fun p ↦ by
              rw [Finset.sum_eq_single p]
              · simp
              · intro q _ hne; simp [Ne.symm hne]
              · intro hm; exact absurd (Finset.mem_univ p) hm
            simp_rw [hi]; simp
          rw [h1, h2]
  have hr_le : (r : ℝ) ≤ (r : ℝ) ^ 2 := by
    cases r with
    | zero => simp
    | succ k =>
      have : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
      nlinarith
  rw [div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hs_pos.le)

private theorem frob_sq_le_imp_isApproxLoewner {r : ℕ} {M : Matrix (Fin r) (Fin r) ℝ}
    (hM : M.IsHermitian) {ε : ℝ} (hε : 0 ≤ ε)
    (hfrob : ∑ p : Fin r, ∑ q : Fin r, (M - 1) p q ^ 2 ≤ ε ^ 2) :
    IsApproxLoewner ε M 1 := by
  have hE_bound : ∀ y : Fin r → ℝ, |y ⬝ᵥ ((M - 1) *ᵥ y)| ≤ ε * (y ⬝ᵥ y) := by
    intro y
    have hy_nn : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (y i)
    -- Apply Cauchy–Schwarz on `Fin r × Fin r` to bound `|yᵀ (M - 1) y| ≤ ‖M - 1‖_F * ‖y‖²`.
    have hcs : (y ⬝ᵥ ((M - 1) *ᵥ y)) ^ 2 ≤
        (∑ p : Fin r, ∑ q : Fin r, (M - 1) p q ^ 2) * (y ⬝ᵥ y) ^ 2 := by
      have hrew : y ⬝ᵥ ((M - 1) *ᵥ y) =
          ∑ x : Fin r × Fin r, (M - 1) x.1 x.2 * (y x.1 * y x.2) := by
        rw [Fintype.sum_prod_type]
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
      have hsq1 : ∑ x : Fin r × Fin r, (M - 1) x.1 x.2 ^ 2 =
          ∑ p : Fin r, ∑ q : Fin r, (M - 1) p q ^ 2 := Fintype.sum_prod_type _
      have hsq2 : ∑ x : Fin r × Fin r, (y x.1 * y x.2) ^ 2 = (y ⬝ᵥ y) ^ 2 := by
        rw [Fintype.sum_prod_type]
        simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
        simp [dotProduct, sq]
      rw [hrew, ← hsq1, ← hsq2]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun x : Fin r × Fin r ↦ (M - 1) x.1 x.2) (fun x : Fin r × Fin r ↦ y x.1 * y x.2)
    have hsq_le : (y ⬝ᵥ ((M - 1) *ᵥ y)) ^ 2 ≤ (ε * (y ⬝ᵥ y)) ^ 2 := by
      rw [mul_pow]
      exact le_trans hcs (mul_le_mul_of_nonneg_right hfrob (sq_nonneg _))
    exact abs_le_of_sq_le_sq hsq_le (mul_nonneg hε hy_nn)
  rw [isApproxLoewner_iff]
  constructor
  · rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hM.sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all (1 - ε))), fun y ↦ ?_⟩
    have hb := (abs_le.mp (hE_bound y)).1
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul] at hb ⊢
    linarith
  · rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨(Matrix.isHermitian_one.smul (IsSelfAdjoint.all (1 + ε))).sub hM, fun y ↦ ?_⟩
    have hb := (abs_le.mp (hE_bound y)).2
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul] at hb ⊢
    linarith

theorem countSketchMeasure_apply_toReal {n s : ℕ}
    (E : Set ((Fin n → Fin s) × (Fin n → Bool))) :
    (countSketchMeasure n s E).toReal =
      ∑ ω : (Fin n → Fin s) × (Fin n → Bool),
        by classical exact if ω ∈ E then countSketchWeight n s else 0 := by
  classical
  have hms : MeasurableSet E := MeasurableSet.of_discrete
  rw [countSketchMeasure, Measure.sum_apply _ hms, tsum_fintype]
  have hterm : ∀ ω : (Fin n → Fin s) × (Fin n → Bool),
      (ENNReal.ofReal (countSketchWeight n s) • Measure.dirac ω) E =
        ENNReal.ofReal (if ω ∈ E then countSketchWeight n s else 0) := by
    intro ω
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hms]
    by_cases hω : ω ∈ E <;> simp [hω]
  simp_rw [hterm]
  have hnn : ∀ ω : (Fin n → Fin s) × (Fin n → Bool),
      0 ≤ if ω ∈ E then countSketchWeight n s else 0 := fun ω ↦ by
    split_ifs
    · unfold countSketchWeight; positivity
    · exact le_refl 0
  rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ ↦ hnn ω),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun ω _ ↦ hnn ω)]

/-- **Constant-probability CountSketch subspace embedding**: with `s = max 1 ⌈8 d² / ε₀²⌉₊`,
`IsApproxLoewner ε₀ ((S A)ᵀ * (S A)) (Aᵀ * A)` holds with probability at least `3 / 4`. -/
theorem countSketch_subspace_embedding {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    let s : ℕ := max 1 ⌈8 * (d : ℝ) ^ 2 / ε₀ ^ 2⌉₊
    1 ≤ s ∧
    (3 / 4 : ℝ) ≤
      (countSketchMeasure n s {ω | IsApproxLoewner ε₀
        ((countSketchMatrix ω.1 ω.2 * A)ᵀ * (countSketchMatrix ω.1 ω.2 * A)) (Aᵀ * A)}).toReal := by
  classical
  intro s
  rw [countSketchMeasure_apply_toReal]
  have hs1 : 1 ≤ s := le_max_left 1 _
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hs_ge : 8 * (d : ℝ) ^ 2 / ε₀ ^ 2 ≤ (s : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right 1 _))
  refine ⟨hs1, ?_⟩
  rcases exists_orthonormal_colSpace_basis A with ⟨r, hr, U, hUTU, _, hA_to_U, _, _⟩
  have hmom := countSketch_frob_second_moment hs1 hUTU
  have hr_le : (r : ℝ) ≤ (d : ℝ) := by exact_mod_cast hr
  have hmom_d :
      (∑ ω : (Fin n → Fin s) × (Fin n → Bool),
        countSketchWeight n s *
          ∑ p : Fin r, ∑ q : Fin r,
            (((countSketchMatrix ω.1 ω.2 * U)ᵀ * (countSketchMatrix ω.1 ω.2 * U) -
            (1 : Matrix (Fin r) (Fin r) ℝ)) p q) ^ 2) ≤
      ε₀ ^ 2 / 4 := by
    refine le_trans hmom ?_
    have h1 : 2 * (r : ℝ) ^ 2 / (s : ℝ) ≤ 2 * (d : ℝ) ^ 2 / (s : ℝ) := by gcongr
    refine le_trans h1 ?_
    rw [div_le_div_iff₀ hs_pos (by norm_num : (0 : ℝ) < 4)]
    have h2 : 8 * (d : ℝ) ^ 2 ≤ (s : ℝ) * ε₀ ^ 2 := (div_le_iff₀ (sq_pos_of_pos hε₀)).mp hs_ge
    linarith
  have hw_nn : 0 ≤ countSketchWeight n s := by unfold countSketchWeight; positivity
  have hmarkov :
      ∑ ω : (Fin n → Fin s) × (Fin n → Bool),
        (if ε₀ ^ 2 < ∑ p : Fin r, ∑ q : Fin r,
            (((countSketchMatrix ω.1 ω.2 * U)ᵀ * (countSketchMatrix ω.1 ω.2 * U) -
            (1 : Matrix (Fin r) (Fin r) ℝ)) p q) ^ 2
          then countSketchWeight n s else 0) ≤ 1 / 4 := by
    have hstep :
        ε₀ ^ 2 * ∑ ω : (Fin n → Fin s) × (Fin n → Bool),
          (if ε₀ ^ 2 < ∑ p : Fin r, ∑ q : Fin r,
              (((countSketchMatrix ω.1 ω.2 * U)ᵀ * (countSketchMatrix ω.1 ω.2 * U) -
            (1 : Matrix (Fin r) (Fin r) ℝ)) p q) ^ 2
            then countSketchWeight n s else 0) ≤ ε₀ ^ 2 / 4 := by
      refine le_trans ?_ hmom_d
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ω _ ↦ ?_
      split_ifs with hgt
      · rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hgt.le hw_nn
      · rw [mul_zero]
        exact mul_nonneg hw_nn
          (Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦ sq_nonneg _)
    have hε2 : 0 < ε₀ ^ 2 := sq_pos_of_pos hε₀
    nlinarith
  have hsum_w : ∑ _ω : (Fin n → Fin s) × (Fin n → Bool), countSketchWeight n s = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
    unfold countSketchWeight
    push_cast
    have hden : (0 : ℝ) < (s : ℝ) ^ n * (2 : ℝ) ^ n := by positivity
    exact mul_inv_cancel₀ hden.ne'
  have hgood_ge :
      (3 / 4 : ℝ) ≤
        ∑ ω : (Fin n → Fin s) × (Fin n → Bool),
          if ∑ p : Fin r, ∑ q : Fin r,
              (((countSketchMatrix ω.1 ω.2 * U)ᵀ * (countSketchMatrix ω.1 ω.2 * U) -
            (1 : Matrix (Fin r) (Fin r) ℝ)) p q) ^ 2 ≤
              ε₀ ^ 2
          then countSketchWeight n s else 0 := by
    have hpart :
        (∑ ω : (Fin n → Fin s) × (Fin n → Bool),
          if ∑ p : Fin r, ∑ q : Fin r,
              (((countSketchMatrix ω.1 ω.2 * U)ᵀ * (countSketchMatrix ω.1 ω.2 * U) -
            (1 : Matrix (Fin r) (Fin r) ℝ)) p q) ^ 2 ≤
              ε₀ ^ 2
          then countSketchWeight n s else 0) +
        (∑ ω : (Fin n → Fin s) × (Fin n → Bool),
          if ε₀ ^ 2 < ∑ p : Fin r, ∑ q : Fin r,
              (((countSketchMatrix ω.1 ω.2 * U)ᵀ * (countSketchMatrix ω.1 ω.2 * U) -
            (1 : Matrix (Fin r) (Fin r) ℝ)) p q) ^ 2
          then countSketchWeight n s else 0) = 1 := by
      rw [← Finset.sum_add_distrib, ← hsum_w]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases hle :
          ∑ p : Fin r, ∑ q : Fin r,
            (((countSketchMatrix ω.1 ω.2 * U)ᵀ * (countSketchMatrix ω.1 ω.2 * U) -
            (1 : Matrix (Fin r) (Fin r) ℝ)) p q) ^ 2 ≤
            ε₀ ^ 2
      · have hnot : ¬ ε₀ ^ 2 < ∑ p : Fin r, ∑ q : Fin r,
            (((countSketchMatrix ω.1 ω.2 * U)ᵀ * (countSketchMatrix ω.1 ω.2 * U) -
            (1 : Matrix (Fin r) (Fin r) ℝ)) p q) ^ 2 :=
          not_lt.mpr hle
        rw [ite_eq_left hle, ite_eq_right hnot, add_zero]
      · have hgt : ε₀ ^ 2 < ∑ p : Fin r, ∑ q : Fin r,
            (((countSketchMatrix ω.1 ω.2 * U)ᵀ * (countSketchMatrix ω.1 ω.2 * U) -
            (1 : Matrix (Fin r) (Fin r) ℝ)) p q) ^ 2 :=
          lt_of_not_ge hle
        rw [ite_eq_right hle, ite_eq_left hgt, zero_add]
    linarith
  refine le_trans hgood_ge (Finset.sum_le_sum fun ω _ ↦ ?_)
  by_cases hle :
      ∑ p : Fin r, ∑ q : Fin r,
        (((countSketchMatrix ω.1 ω.2 * U)ᵀ * (countSketchMatrix ω.1 ω.2 * U) -
            (1 : Matrix (Fin r) (Fin r) ℝ)) p q) ^ 2 ≤
        ε₀ ^ 2
  · have hM_herm :
        ((countSketchMatrix ω.1 ω.2 * U)ᵀ * (countSketchMatrix ω.1 ω.2 * U)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        Matrix.transpose_transpose]
    have hUlo := frob_sq_le_imp_isApproxLoewner hM_herm hε₀.le hle
    have hAlo : IsApproxLoewner ε₀
        ((countSketchMatrix ω.1 ω.2 * A)ᵀ * (countSketchMatrix ω.1 ω.2 * A)) (Aᵀ * A) := by
      rw [isApproxLoewner_iff] at hUlo ⊢
      have hsymm1 :
          ((countSketchMatrix ω.1 ω.2 * A)ᵀ * (countSketchMatrix ω.1 ω.2 * A)).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
          Matrix.transpose_transpose]
      have hsymm2 : (Aᵀ * A).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
          Matrix.transpose_transpose]
      have hquad : ∀ x : Fin d → ℝ,
          (1 - ε₀) * (x ⬝ᵥ ((Aᵀ * A) *ᵥ x)) ≤
            x ⬝ᵥ (((countSketchMatrix ω.1 ω.2 * A)ᵀ * (countSketchMatrix ω.1 ω.2 * A)) *ᵥ x) ∧
          x ⬝ᵥ (((countSketchMatrix ω.1 ω.2 * A)ᵀ * (countSketchMatrix ω.1 ω.2 * A)) *ᵥ x) ≤
            (1 + ε₀) * (x ⬝ᵥ ((Aᵀ * A) *ᵥ x)) := by
        intro x
        rcases hA_to_U x with ⟨y, hy⟩
        have hlhs :
            x ⬝ᵥ (((countSketchMatrix ω.1 ω.2 * A)ᵀ * (countSketchMatrix ω.1 ω.2 * A)) *ᵥ x) =
            y ⬝ᵥ (((countSketchMatrix ω.1 ω.2 * U)ᵀ * (countSketchMatrix ω.1 ω.2 * U)) *ᵥ y) := by
          have h1 : ∀ {m : ℕ} (M : Matrix (Fin s) (Fin m) ℝ) (v : Fin m → ℝ),
              v ⬝ᵥ ((Mᵀ * M) *ᵥ v) = (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := fun M v ↦ by
            rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
          rw [h1, h1, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hy]
        have hrhs : x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = y ⬝ᵥ y := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hy,
            Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hUTU,
            Matrix.one_mulVec, dotProduct_comm]
        rw [hlhs, hrhs]
        have hlo := (Matrix.le_iff.mp hUlo.1).dotProduct_mulVec_nonneg y
        have hhi := (Matrix.le_iff.mp hUlo.2).dotProduct_mulVec_nonneg y
        simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_sub, dotProduct_smul, smul_eq_mul] at hlo hhi
        exact ⟨by linarith, by linarith⟩
      constructor
      · rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨hsymm1.sub (hsymm2.smul (IsSelfAdjoint.all (1 - ε₀))), fun x ↦ ?_⟩
        simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
          dotProduct_smul, smul_eq_mul]
        linarith [(hquad x).1]
      · rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨(hsymm2.smul (IsSelfAdjoint.all (1 + ε₀))).sub hsymm1, fun x ↦ ?_⟩
        simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
          dotProduct_smul, smul_eq_mul]
        linarith [(hquad x).2]
    rw [ite_eq_left hle]
    have hmem : ω ∈ {ω | IsApproxLoewner ε₀
        ((countSketchMatrix ω.1 ω.2 * A)ᵀ * (countSketchMatrix ω.1 ω.2 * A)) (Aᵀ * A)} := hAlo
    rw [ite_eq_left hmem]
  · rw [ite_eq_right hle]
    split_ifs
    · exact hw_nn
    · exact le_refl 0

/-! ### Section 2: Pairwise PSD median boosting of CountSketch -/

/-- Uniform probability measure on `L` independent CountSketch trials. -/
noncomputable def countSketchMultiWeight (n s L : ℕ) : ℝ :=
  (countSketchWeight n s) ^ L

/-- Product uniform measure on `Fin L → (Fin n → Fin s) × (Fin n → Bool)`. -/
noncomputable def countSketchMultiMeasure (n s L : ℕ) :
    Measure (Fin L → (Fin n → Fin s) × (Fin n → Bool)) :=
  Measure.sum fun ω ↦ ENNReal.ofReal (countSketchMultiWeight n s L) • Measure.dirac ω

theorem isProbabilityMeasure_countSketchMultiMeasure {n s L : ℕ} (hs : 1 ≤ s) :
    IsProbabilityMeasure (countSketchMultiMeasure n s L) := by
  refine ⟨?_⟩
  rw [countSketchMultiMeasure, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  have hterm : ∀ ω : Fin L → (Fin n → Fin s) × (Fin n → Bool),
      (ENNReal.ofReal (countSketchMultiWeight n s L) • Measure.dirac ω) Set.univ =
        ENNReal.ofReal (countSketchMultiWeight n s L) := by
    intro ω
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ]
    simp
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_bool,
    nsmul_eq_mul]
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hden : (0 : ℝ) < ((s : ℝ) ^ n * (2 : ℝ) ^ n) ^ L := by positivity
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hprod : (((s ^ n * 2 ^ n) ^ L : ℕ) : ℝ) * countSketchMultiWeight n s L = 1 := by
    unfold countSketchMultiWeight countSketchWeight
    push_cast
    have hden0 : (0 : ℝ) < (s : ℝ) ^ n * (2 : ℝ) ^ n := by positivity
    rw [← mul_pow, mul_inv_cancel₀ hden0.ne', one_pow]
  rw [hprod, ENNReal.ofReal_one]

/-- Deterministic pairwise PSD median index among `L ≥ 1` candidate `d × d` matrices `G`:
selects an index `ℓ` spectrally within `((1 - ε₀) / (1 + ε₀), (1 + ε₀) / (1 - ε₀))` of strictly
more than `L / 2` candidates if one exists, and `0` otherwise. -/
noncomputable def psdMedianIdx {d L : ℕ} (hL : 1 ≤ L)
    (G : Fin L → Matrix (Fin d) (Fin d) ℝ) (ε₀ : ℝ) : Fin L := by
  classical
  exact if h : ∃ ℓ : Fin L,
      L / 2 < (Finset.univ.filter fun k : Fin L ↦
        ((1 - ε₀) / (1 + ε₀)) • G k ≤ G ℓ ∧ G ℓ ≤ ((1 + ε₀) / (1 - ε₀)) • G k).card
    then Classical.choose h
    else ⟨0, by omega⟩

private theorem psdMedianIdx_spec {d L : ℕ} (hL : 1 ≤ L)
    {G : Fin L → Matrix (Fin d) (Fin d) ℝ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosSemidef) {ε₀ : ℝ} (hε₀0 : 0 < ε₀) (hε₀5 : ε₀ ≤ 1 / 5)
    (hmaj : ∃ S : Finset (Fin L), L / 2 < S.card ∧ ∀ k ∈ S, IsApproxLoewner ε₀ (G k) Q) :
    IsApproxLoewner (4 * ε₀) (G (psdMedianIdx hL G ε₀)) Q := by
  classical
  rcases hmaj with ⟨S₁, hS₁_card, hS₁_good⟩
  have h1m : 0 < 1 - ε₀ := by linarith
  have h1p : 0 < 1 + ε₀ := by linarith
  have hratio_lo : (0 : ℝ) < (1 - ε₀) / (1 + ε₀) := div_pos h1m h1p
  have hratio_hi : (0 : ℝ) < (1 + ε₀) / (1 - ε₀) := div_pos h1p h1m
  have hpair_good : ∀ {k₁ k₂ : Fin L},
      IsApproxLoewner ε₀ (G k₁) Q → IsApproxLoewner ε₀ (G k₂) Q →
      ((1 - ε₀) / (1 + ε₀)) • G k₂ ≤ G k₁ ∧ G k₁ ≤ ((1 + ε₀) / (1 - ε₀)) • G k₂ := by
    intro k₁ k₂ hk₁ hk₂
    rw [isApproxLoewner_iff] at hk₁ hk₂
    constructor
    · have h1 := smul_le_smul_of_nonneg_left hk₂.2 hratio_lo.le
      rw [smul_smul, div_mul_cancel₀ _ h1p.ne'] at h1
      exact le_trans h1 hk₁.1
    · have h2 := smul_le_smul_of_nonneg_left hk₂.1 hratio_hi.le
      rw [smul_smul, div_mul_cancel₀ _ h1m.ne'] at h2
      exact le_trans hk₁.2 h2
  have hex : ∃ ℓ : Fin L,
      L / 2 < (Finset.univ.filter fun k : Fin L ↦
        ((1 - ε₀) / (1 + ε₀)) • G k ≤ G ℓ ∧ G ℓ ≤ ((1 + ε₀) / (1 - ε₀)) • G k).card := by
    have hne : S₁.Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨ℓ₀, hℓ₀⟩
    have hℓ₀_good : IsApproxLoewner ε₀ (G ℓ₀) Q := hS₁_good ℓ₀ hℓ₀
    refine ⟨ℓ₀, lt_of_lt_of_le hS₁_card (Finset.card_le_card ?_)⟩
    intro k hk
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ k, hpair_good hℓ₀_good (hS₁_good k hk)⟩
  set ℓstar : Fin L := psdMedianIdx hL G ε₀
  have hℓstar_eq : ℓstar = Classical.choose hex := by
    dsimp only [ℓstar, psdMedianIdx]
    exact dite_eq_left hex
  have hℓstar_maj :
      L / 2 < (Finset.univ.filter fun k : Fin L ↦
        ((1 - ε₀) / (1 + ε₀)) • G k ≤ G ℓstar ∧ G ℓstar ≤ ((1 + ε₀) / (1 - ε₀)) • G k).card := by
    rw [hℓstar_eq]
    exact Classical.choose_spec hex
  -- Pigeonhole: two subsets of `Fin L` of size `> L / 2` intersect.
  set S₂ := Finset.univ.filter fun k : Fin L ↦
    ((1 - ε₀) / (1 + ε₀)) • G k ≤ G ℓstar ∧ G ℓstar ≤ ((1 + ε₀) / (1 - ε₀)) • G k
  have hinter : (S₁ ∩ S₂).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_iff_inter_eq_empty.mpr hemp
    have hcard_u : (S₁ ∪ S₂).card ≤ L := by
      have := Finset.card_le_univ (S₁ ∪ S₂)
      simpa [Fintype.card_fin] using this
    rw [Finset.card_union_of_disjoint hdisj] at hcard_u
    omega
  rcases hinter with ⟨k, hk⟩
  rw [Finset.mem_inter, Finset.mem_filter] at hk
  have hk_good : IsApproxLoewner ε₀ (G k) Q := hS₁_good k hk.1
  have hk_near := hk.2.2
  rw [isApproxLoewner_iff] at hk_good ⊢
  have hQ_nn : (0 : Matrix (Fin d) (Fin d) ℝ) ≤ Q := Matrix.nonneg_iff_posSemidef.mpr hQ
  constructor
  · have hstep1 := smul_le_smul_of_nonneg_left hk_good.1 hratio_lo.le
    rw [smul_smul] at hstep1
    have hcoef : 1 - 4 * ε₀ ≤ (1 - ε₀) / (1 + ε₀) * (1 - ε₀) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h1p]
      nlinarith
    have hstep0 : (1 - 4 * ε₀) • Q ≤ ((1 - ε₀) / (1 + ε₀) * (1 - ε₀)) • Q := by
      rw [Matrix.le_iff, ← sub_smul]
      exact hQ.smul (sub_nonneg.mpr hcoef)
    exact le_trans hstep0 (le_trans hstep1 hk_near.1)
  · have hstep1 := smul_le_smul_of_nonneg_left hk_good.2 hratio_hi.le
    rw [smul_smul] at hstep1
    have hcoef : (1 + ε₀) / (1 - ε₀) * (1 + ε₀) ≤ 1 + 4 * ε₀ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ h1m]
      nlinarith
    have hstep2 : ((1 + ε₀) / (1 - ε₀) * (1 + ε₀)) • Q ≤ (1 + 4 * ε₀) • Q := by
      rw [Matrix.le_iff, ← sub_smul]
      exact hQ.smul (sub_nonneg.mpr hcoef)
    exact le_trans hk_near.2 (le_trans hstep1 hstep2)

private theorem majority_iid_prob_ge {α : Type*} [Fintype α]
    (w : α → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a : α, w a = 1)
    (P : α → Prop) [DecidablePred P] (hP : (3 / 4 : ℝ) ≤ ∑ a : α, if P a then w a else 0)
    (L : ℕ) :
    1 - Real.exp (-(L : ℝ) / 16) ≤
      ∑ ω : Fin L → α,
        if L / 2 < (Finset.univ.filter fun ℓ : Fin L ↦ P (ω ℓ)).card
        then ∏ ℓ : Fin L, w (ω ℓ) else 0 := by
  have hbad_p : (∑ a : α, if ¬ P a then w a else 0) ≤ 1 / 4 := by
    have hsum : (∑ a : α, if P a then w a else 0) + (∑ a : α, if ¬ P a then w a else 0) = 1 := by
      rw [← Finset.sum_add_distrib, ← hw1]
      refine Finset.sum_congr rfl fun a _ ↦ by by_cases ha : P a <;> simp [ha]
    linarith
  have hmgf :
      (∑ ω : Fin L → α,
        (∏ ℓ : Fin L, w (ω ℓ)) *
          (2 : ℝ) ^ (Finset.univ.filter fun ℓ : Fin L ↦ ¬ P (ω ℓ)).card) =
      (∑ a : α, w a * (if ¬ P a then (2 : ℝ) else 1)) ^ L := by
    have hpow : ∀ ω : Fin L → α,
        (2 : ℝ) ^ (Finset.univ.filter fun ℓ : Fin L ↦ ¬ P (ω ℓ)).card =
          ∏ ℓ : Fin L, if ¬ P (ω ℓ) then (2 : ℝ) else 1 := by
      intro ω
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    simp_rw [hpow, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (_ : Fin L) a ↦ w a * if ¬ P a then (2 : ℝ) else 1)]
    simp [Finset.prod_const]
  have hbase : (∑ a : α, w a * (if ¬ P a then (2 : ℝ) else 1)) ≤ 5 / 4 := by
    have hrew : (∑ a : α, w a * (if ¬ P a then (2 : ℝ) else 1)) =
        (∑ a : α, w a) + (∑ a : α, if ¬ P a then w a else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> ring
    rw [hrew, hw1]; linarith
  have hbase_nn : 0 ≤ ∑ a : α, w a * (if ¬ P a then (2 : ℝ) else 1) :=
    Finset.sum_nonneg fun a _ ↦ mul_nonneg (hw0 a) (by split_ifs <;> norm_num)
  have hfail :
      (∑ ω : Fin L → α,
        if ¬ (L / 2 < (Finset.univ.filter fun ℓ : Fin L ↦ P (ω ℓ)).card)
        then ∏ ℓ : Fin L, w (ω ℓ) else 0) ≤ Real.exp (-(L : ℝ) / 16) := by
    have hmarkov :
        (2 : ℝ) ^ ((L : ℝ) / 2) *
          (∑ ω : Fin L → α,
            if ¬ (L / 2 < (Finset.univ.filter fun ℓ : Fin L ↦ P (ω ℓ)).card)
            then ∏ ℓ : Fin L, w (ω ℓ) else 0) ≤
        (5 / 4 : ℝ) ^ L := by
      refine le_trans ?_ (pow_le_pow_left₀ hbase_nn hbase L)
      rw [← hmgf]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ω _ ↦ ?_
      have hprod_nn : 0 ≤ ∏ ℓ : Fin L, w (ω ℓ) := Finset.prod_nonneg fun ℓ _ ↦ hw0 (ω ℓ)
      by_cases hbad : ¬ (L / 2 < (Finset.univ.filter fun ℓ : Fin L ↦ P (ω ℓ)).card)
      · rw [ite_eq_left hbad, mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ hprod_nn
        have hcomp : (Finset.univ.filter fun ℓ : Fin L ↦ P (ω ℓ)).card +
            (Finset.univ.filter fun ℓ : Fin L ↦ ¬ P (ω ℓ)).card = L := by
          rw [← Finset.card_union_of_disjoint
            (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
          have hu : (Finset.univ.filter fun ℓ : Fin L ↦ P (ω ℓ)) ∪
              (Finset.univ.filter fun ℓ : Fin L ↦ ¬ P (ω ℓ)) = Finset.univ := by
            ext ℓ; simp [em]
          rw [hu, Finset.card_univ, Fintype.card_fin]
        have hge : (L : ℝ) / 2 ≤
            ((Finset.univ.filter fun ℓ : Fin L ↦ ¬ P (ω ℓ)).card : ℝ) := by
          have hnat : L ≤ 2 * (Finset.univ.filter fun ℓ : Fin L ↦ ¬ P (ω ℓ)).card := by omega
          have hr : (L : ℝ) ≤ 2 * ((Finset.univ.filter fun ℓ : Fin L ↦ ¬ P (ω ℓ)).card : ℝ) := by
            exact_mod_cast hnat
          linarith
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hge
      · rw [ite_eq_right hbad, mul_zero]
        exact mul_nonneg hprod_nn (by positivity)
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ ((L : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
    have hdiv := (le_div_iff₀' h2pos).mpr hmarkov
    refine le_trans hdiv ?_
    have hsq_bound : ((5 / 4 : ℝ) ^ L / (2 : ℝ) ^ ((L : ℝ) / 2)) ^ 2 ≤
        (Real.exp (-(L : ℝ) / 16)) ^ 2 := by
      rw [div_pow]
      have hnum : ((5 / 4 : ℝ) ^ L) ^ 2 = (25 / 16 : ℝ) ^ L := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hden : ((2 : ℝ) ^ ((L : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ L := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ ((L : ℝ) / 2)) 2, ← Real.rpow_mul (by norm_num)]
        have : (L : ℝ) / 2 * (2 : ℕ) = (L : ℝ) := by norm_num
        rw [this, Real.rpow_natCast]
      have hlhs_eq : ((5 / 4 : ℝ) ^ L) ^ 2 / ((2 : ℝ) ^ ((L : ℝ) / 2)) ^ 2 = (25 / 32 : ℝ) ^ L := by
        rw [hnum, hden, ← div_pow]; norm_num
      have hrhs_eq : (Real.exp (-(L : ℝ) / 16)) ^ 2 = (Real.exp (-(1 / 8 : ℝ))) ^ L := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        congr 1; ring
      calc ((5 / 4 : ℝ) ^ L) ^ 2 / ((2 : ℝ) ^ ((L : ℝ) / 2)) ^ 2
          = (25 / 32 : ℝ) ^ L := hlhs_eq
        _ ≤ (Real.exp (-(1 / 8 : ℝ))) ^ L := by
          refine pow_le_pow_left₀ (by norm_num) ?_ L
          linarith [Real.add_one_le_exp (-(1 / 8 : ℝ))]
        _ = (Real.exp (-(L : ℝ) / 16)) ^ 2 := hrhs_eq.symm
    have hnn_l : 0 ≤ (5 / 4 : ℝ) ^ L / (2 : ℝ) ^ ((L : ℝ) / 2) := by positivity
    have hnn_r : 0 ≤ Real.exp (-(L : ℝ) / 16) := (Real.exp_pos _).le
    nlinarith [hsq_bound, hnn_l, hnn_r]
  have hsum_prod : ∑ ω : Fin L → α, ∏ ℓ : Fin L, w (ω ℓ) = 1 := by
    rw [← Fintype.prod_sum]
    simp [hw1]
  have hpart :
      (∑ ω : Fin L → α,
        if L / 2 < (Finset.univ.filter fun ℓ : Fin L ↦ P (ω ℓ)).card
        then ∏ ℓ : Fin L, w (ω ℓ) else 0) +
      (∑ ω : Fin L → α,
        if ¬ (L / 2 < (Finset.univ.filter fun ℓ : Fin L ↦ P (ω ℓ)).card)
        then ∏ ℓ : Fin L, w (ω ℓ) else 0) = 1 := by
    rw [← Finset.sum_add_distrib, ← hsum_prod]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases h : L / 2 < (Finset.univ.filter fun ℓ : Fin L ↦ P (ω ℓ)).card <;> simp [h]
  linarith

/-- **Boosted CountSketch subspace embedding**: using `L = max 1 ⌈16 log(2 / δ)⌉₊` independent
CountSketch trials of width `s = max 1 ⌈8 d² / (ε / 16)²⌉₊` and pairwise PSD median selection,
the selected Gram matrix `Q̃(ω)` satisfies `IsApproxLoewner (ε / 4) (Q̃ ω) (Aᵀ * A)` with
probability at least `1 - δ / 2`. -/
theorem countSketch_boosted_embedding {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) :
    let ε₀ : ℝ := ε / 16
    let s : ℕ := max 1 ⌈8 * (d : ℝ) ^ 2 / ε₀ ^ 2⌉₊
    let L : ℕ := max 1 ⌈16 * Real.log (2 / δ)⌉₊
    let hL : 1 ≤ L := le_max_left 1 _
    let G : (Fin L → (Fin n → Fin s) × (Fin n → Bool)) → Fin L → Matrix (Fin d) (Fin d) ℝ :=
      fun ω ℓ ↦ (countSketchMatrix (ω ℓ).1 (ω ℓ).2 * A)ᵀ * (countSketchMatrix (ω ℓ).1 (ω ℓ).2 * A)
    let Qtilde : (Fin L → (Fin n → Fin s) × (Fin n → Bool)) → Matrix (Fin d) (Fin d) ℝ :=
      fun ω ↦ G ω (psdMedianIdx hL (G ω) ε₀)
    1 ≤ s ∧ 1 ≤ L ∧
    IsProbabilityMeasure (countSketchMultiMeasure n s L) ∧
    1 - δ / 2 ≤
      (countSketchMultiMeasure n s L {ω | IsApproxLoewner (ε / 4) (Qtilde ω) (Aᵀ * A)}).toReal := by
  classical
  intro ε₀ s L hL G Qtilde
  have hε₀0 : 0 < ε₀ := by dsimp only [ε₀]; linarith
  have hε₀5 : ε₀ ≤ 1 / 5 := by dsimp only [ε₀]; linarith
  have hcs := countSketch_subspace_embedding A hε₀0
  have hs1 : 1 ≤ s := hcs.1
  have hprob := isProbabilityMeasure_countSketchMultiMeasure (n := n) (L := L) hs1
  refine ⟨hs1, hL, hprob, ?_⟩
  have hw0 : ∀ _a : (Fin n → Fin s) × (Fin n → Bool), 0 ≤ countSketchWeight n s := fun _ ↦ by
    unfold countSketchWeight; positivity
  have hw1 : ∑ _a : (Fin n → Fin s) × (Fin n → Bool), countSketchWeight n s = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
    unfold countSketchWeight
    push_cast
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    have hden : (0 : ℝ) < (s : ℝ) ^ n * (2 : ℝ) ^ n := by positivity
    exact mul_inv_cancel₀ hden.ne'
  have hcs_sum :
      (3 / 4 : ℝ) ≤
        ∑ a : (Fin n → Fin s) × (Fin n → Bool),
          if IsApproxLoewner ε₀
              ((countSketchMatrix a.1 a.2 * A)ᵀ * (countSketchMatrix a.1 a.2 * A)) (Aᵀ * A)
          then countSketchWeight n s else 0 := by
    have h1 := hcs.2
    rw [countSketchMeasure_apply_toReal] at h1
    refine le_trans h1 (le_of_eq ?_)
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Set.mem_ofPred_eq]
    split_ifs <;> rfl
  have hmaj_prob := majority_iid_prob_ge (fun _ ↦ countSketchWeight n s) hw0 hw1
    (fun a ↦ IsApproxLoewner ε₀
      ((countSketchMatrix a.1 a.2 * A)ᵀ * (countSketchMatrix a.1 a.2 * A)) (Aᵀ * A))
    hcs_sum L
  have hL_ge : 16 * Real.log (2 / δ) ≤ (L : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 _)
  have hexp_le : Real.exp (-(L : ℝ) / 16) ≤ δ / 2 := by
    have hneg : -(L : ℝ) / 16 ≤ -Real.log (2 / δ) := by linarith
    refine le_trans (Real.exp_le_exp.mpr hneg) ?_
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hmeas_eq :
      (countSketchMultiMeasure n s L {ω | IsApproxLoewner (ε / 4) (Qtilde ω) (Aᵀ * A)}).toReal =
      ∑ ω : Fin L → (Fin n → Fin s) × (Fin n → Bool),
        if IsApproxLoewner (ε / 4) (Qtilde ω) (Aᵀ * A)
        then countSketchMultiWeight n s L else 0 := by
    have hms : MeasurableSet {ω | IsApproxLoewner (ε / 4) (Qtilde ω) (Aᵀ * A)} :=
      MeasurableSet.of_discrete
    rw [countSketchMultiMeasure, Measure.sum_apply _ hms, tsum_fintype]
    have hterm : ∀ ω : Fin L → (Fin n → Fin s) × (Fin n → Bool),
        (ENNReal.ofReal (countSketchMultiWeight n s L) • Measure.dirac ω)
          {ω | IsApproxLoewner (ε / 4) (Qtilde ω) (Aᵀ * A)} =
          ENNReal.ofReal (if IsApproxLoewner (ε / 4) (Qtilde ω) (Aᵀ * A)
            then countSketchMultiWeight n s L else 0) := by
      intro ω
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hms]
      by_cases hω : IsApproxLoewner (ε / 4) (Qtilde ω) (Aᵀ * A) <;> simp [hω]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg, ENNReal.toReal_ofReal]
    · refine Finset.sum_nonneg fun ω _ ↦ ?_
      split_ifs
      · unfold countSketchMultiWeight countSketchWeight; positivity
      · exact le_refl 0
    · intro ω _
      split_ifs
      · unfold countSketchMultiWeight countSketchWeight; positivity
      · exact le_refl 0
  rw [hmeas_eq]
  have hQ_psd : (Aᵀ * A).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self A
  have hsub :
      (∑ ω : Fin L → (Fin n → Fin s) × (Fin n → Bool),
        if L / 2 < (Finset.univ.filter fun ℓ : Fin L ↦
          IsApproxLoewner ε₀ (G ω ℓ) (Aᵀ * A)).card
        then ∏ _ℓ : Fin L, countSketchWeight n s else 0) ≤
      ∑ ω : Fin L → (Fin n → Fin s) × (Fin n → Bool),
        if IsApproxLoewner (ε / 4) (Qtilde ω) (Aᵀ * A)
        then countSketchMultiWeight n s L else 0 := by
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    have hprod_eq : (∏ _ℓ : Fin L, countSketchWeight n s) = countSketchMultiWeight n s L := by
      simp [countSketchMultiWeight]
    rw [hprod_eq]
    by_cases hm : L / 2 < (Finset.univ.filter fun ℓ : Fin L ↦
        IsApproxLoewner ε₀ (G ω ℓ) (Aᵀ * A)).card
    · have hmed := psdMedianIdx_spec hL hQ_psd hε₀0 hε₀5
        ⟨Finset.univ.filter fun ℓ : Fin L ↦ IsApproxLoewner ε₀ (G ω ℓ) (Aᵀ * A), hm,
          fun k hk ↦ (Finset.mem_filter.mp hk).2⟩
      have h4 : 4 * ε₀ = ε / 4 := by dsimp only [ε₀]; ring
      rw [h4] at hmed
      simp only [hm, ↓reduceIte]
      rw [ite_eq_left hmed]
    · simp only [hm, ↓reduceIte]
      split_ifs
      · unfold countSketchMultiWeight countSketchWeight; positivity
      · exact le_refl 0
  linarith [hmaj_prob, hexp_le, hsub]


end Papers.arxiv_2501_01801

end
