module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Selin Ahipasaoglu, Stefano Cipolla, Jacek
   Gondzio, "A column generation approach to exact experimental design", arXiv:2507.03210,
   https://arxiv.org/abs/2507.03210. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_03210.LocalSearchSupport

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Mathlib.Topology.Algebra.Order.Field

/-!
# Leverage Scores and Worst-Case Local Search Approximation Guarantees

This module extends `Papers.arxiv_2507_03210.LocalSearchSupport` (support restriction,
multi-subset Gram matrices, `localSearch`, and `bestLocalSearch`) and formalizes, under standard
Lean axioms, Section 4.1 (Definition 3, Lemmas 2–3, Remark 5, Corollary 1) of
`Exact_D_Optimal_Revision.tex`:

1. **Leverage scores and rank-two Sylvester determinant update**:
   `leverageDiag_nonneg`, `leverageCross_self`, `leverageCross_symm`, and the exact rank-two
   determinant formula `det_sub_add_elemInfoMatrix` (Definition 3, lines 689–692; Lemma 2, lines
   698–704).
2. **Stationary exchange inequality and leverage upper bound**:
   `leverage_exchange_le` (with specializations `leverage_exchange_le_localSearch` and
   `leverage_exchange_le_bestLocalSearch`) and `leverageDiag_le_of_stationary` (Lemma 3, lines
   711–736).
3. **Worst-case approximation guarantees and asymptotics**:
   `localSearchLoss_nonneg`, `tendsto_localSearchRatio_one`, `tendsto_localSearchLoss_zero`, the
   logarithmic bound `log_det_inv_smul_ge_sub_localSearchLoss` (Remark 5,
   lines 738–742), and the multiplicative determinant bound `det_ge_pow_mul_det_exactOptimal`
   (Corollary 1, lines 746–751), with specializations to
   `localSearch`, `bestLocalSearch`, `primalSupport u_star`, and `Finset.univ`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2507_03210

section LeverageAndBounds

theorem leverageDiag_nonneg {n : ℕ} {κ : Type*} (X : Matrix (Fin n) κ ℝ)
    {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) (i : κ) :
    0 ≤ leverageDiag X G i := by
  rw [leverageDiag_def]
  simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hG.inv.posSemidef).2 _

@[simp]
theorem leverageCross_self {n : ℕ} {κ : Type*} (X : Matrix (Fin n) κ ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (i : κ) :
    leverageCross X G i i = leverageDiag X G i := by
  rw [leverageCross_def, leverageDiag_def]

theorem leverageCross_symm {n : ℕ} {κ : Type*} (X : Matrix (Fin n) κ ℝ)
    {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.IsHermitian) (i j : κ) :
    leverageCross X G i j = leverageCross X G j i := by
  have hinv_t : (G⁻¹)ᵀ = G⁻¹ := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hG.inv
  rw [leverageCross_def, leverageCross_def, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    hinv_t, dotProduct_comm]

private lemma det_one_add_mul_comm_fin2 {n : ℕ} (A : Matrix (Fin n) (Fin 2) ℝ)
    (B : Matrix (Fin 2) (Fin n) ℝ) : (1 + A * B).det = (1 + B * A).det := by
  let M : Matrix (Fin n ⊕ Fin 2) (Fin n ⊕ Fin 2) ℝ :=
    Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) (-A) B (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let L₁ : Matrix (Fin n ⊕ Fin 2) (Fin n ⊕ Fin 2) ℝ :=
    Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 (-B) (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let U₁ : Matrix (Fin n ⊕ Fin 2) (Fin n ⊕ Fin 2) ℝ :=
    Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) A 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have h1 : (L₁ * M).det = (1 + B * A).det := by
    have hmat : L₁ * M = Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) (-A) 0 (1 + B * A) := by
      rw [Matrix.fromBlocks_multiply]
      simp [add_comm]
    rw [hmat, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  have h2 : (U₁ * M).det = (1 + A * B).det := by
    have hmat : U₁ * M = Matrix.fromBlocks (1 + A * B) 0 B (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [Matrix.fromBlocks_multiply]
      simp [add_comm]
    rw [hmat, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
  have hL₁ : L₁.det = 1 := by
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, one_mul]
  have hU₁ : U₁.det = 1 := by
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, one_mul]
  rw [← h2, Matrix.det_mul, hU₁, one_mul, ← h1, Matrix.det_mul, hL₁, one_mul]

/-- **Exact Rank-Two Sylvester Determinant Identity**:
for any invertible `G : Matrix (Fin n) (Fin n) ℝ` and any `i, j : κ`,
`det(G - x_i x_iᵀ + x_j x_jᵀ) = det(G) * (1 - τ_i + τ_j - τ_i τ_j + τ_{ij} τ_{ji})`. -/
theorem det_sub_add_elemInfoMatrix {n : ℕ} {κ : Type*} (X : Matrix (Fin n) κ ℝ)
    {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.det ≠ 0) (i j : κ) :
    (G - ProbabilityTheory.elemInfoMatrix (col X i) +
        ProbabilityTheory.elemInfoMatrix (col X j)).det =
      G.det * (1 - leverageDiag X G i + leverageDiag X G j -
        leverageDiag X G i * leverageDiag X G j +
        leverageCross X G i j * leverageCross X G j i) := by
  let A : Matrix (Fin n) (Fin 2) ℝ :=
    Matrix.of fun r c ↦ if c = 0 then -(G⁻¹ *ᵥ col X i) r else (G⁻¹ *ᵥ col X j) r
  let B : Matrix (Fin 2) (Fin n) ℝ :=
    Matrix.of fun r c ↦ if r = 0 then col X i c else col X j c
  have hGGinv : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hG)
  have hmul :
      G * (1 + A * B) =
        G - ProbabilityTheory.elemInfoMatrix (col X i) +
          ProbabilityTheory.elemInfoMatrix (col X j) := by
    rw [Matrix.mul_add, Matrix.mul_one]
    ext r s
    have hAB : ∀ t : Fin n, (A * B) t s =
        -(G⁻¹ *ᵥ col X i) t * col X i s + (G⁻¹ *ᵥ col X j) t * col X j s := fun t ↦ by
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp [A, B]
    have hGAB : (G * (A * B)) r s =
        -(ProbabilityTheory.elemInfoMatrix (col X i) r s) +
          ProbabilityTheory.elemInfoMatrix (col X j) r s := by
      calc (G * (A * B)) r s
          = ∑ t : Fin n, G r t * ((A * B) t s) := by rw [Matrix.mul_apply]
        _ = ∑ t : Fin n, G r t *
              (-(G⁻¹ *ᵥ col X i) t * col X i s + (G⁻¹ *ᵥ col X j) t * col X j s) :=
              Finset.sum_congr rfl fun t _ ↦ by rw [hAB t]
        _ = -(∑ t : Fin n, G r t * (G⁻¹ *ᵥ col X i) t) * col X i s +
              (∑ t : Fin n, G r t * (G⁻¹ *ᵥ col X j) t) * col X j s := by
              simp only [mul_add, Finset.sum_add_distrib, mul_neg, Finset.sum_neg_distrib,
                ← mul_assoc, ← Finset.sum_mul]
        _ = -(G *ᵥ (G⁻¹ *ᵥ col X i)) r * col X i s +
              (G *ᵥ (G⁻¹ *ᵥ col X j)) r * col X j s := by
              simp [Matrix.mulVec, dotProduct]
        _ = -(col X i r * col X i s) + col X j r * col X j s := by
              rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hGGinv, Matrix.one_mulVec,
                Matrix.one_mulVec, neg_mul]
        _ = -(ProbabilityTheory.elemInfoMatrix (col X i) r s) +
              ProbabilityTheory.elemInfoMatrix (col X j) r s := by
              simp [ProbabilityTheory.elemInfoMatrix_apply]
    simp [Matrix.add_apply, Matrix.sub_apply, hGAB]
    ring
  have hBA00 : ((1 + B * A) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 - leverageDiag X G i := by
    rw [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, leverageDiag_def, dotProduct]
    have hsum : (∑ k : Fin n, B 0 k * A k 0) = -∑ k : Fin n, col X i k * (G⁻¹ *ᵥ col X i) k := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [A, B, mul_neg]
    rw [hsum, sub_eq_add_neg]
  have hBA01 : ((1 + B * A) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = leverageCross X G i j := by
    rw [Matrix.add_apply, Matrix.one_apply_ne (by decide), zero_add, Matrix.mul_apply,
      leverageCross_def, dotProduct]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [A, B]
  have hBA10 : ((1 + B * A) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = -leverageCross X G j i := by
    rw [Matrix.add_apply, Matrix.one_apply_ne (by decide), zero_add, Matrix.mul_apply,
      leverageCross_def, dotProduct, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [A, B, mul_neg]
  have hBA11 : ((1 + B * A) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1 + leverageDiag X G j := by
    rw [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, leverageDiag_def, dotProduct]
    congr 1
  have hdetBA :
      (1 + B * A).det =
        1 - leverageDiag X G i + leverageDiag X G j -
          leverageDiag X G i * leverageDiag X G j +
          leverageCross X G i j * leverageCross X G j i := by
    rw [Matrix.det_fin_two, hBA00, hBA01, hBA10, hBA11]
    ring
  rw [← hmul, Matrix.det_mul, det_one_add_mul_comm_fin2 A B, hdetBA]

/-- **Exchange inequality at stationary points**: if `G = gramMultiset X I` is positive
definite and `IsLocalSearchStationary X S I`, then for all `i ∈ I` and `j ∈ S`,
`τ_j - τ_i τ_j + τ_{ij} τ_{ji} ≤ τ_i`. -/
theorem leverage_exchange_le {n : ℕ} {κ : Type*} (X : Matrix (Fin n) κ ℝ)
    {S : Finset κ} {I : Multiset κ} (hG : (gramMultiset X I).PosDef)
    (hstat : IsLocalSearchStationary X S I) {i : κ} (hi : i ∈ I) {j : κ} (hj : j ∈ S) :
    leverageDiag X (gramMultiset X I) j -
        leverageDiag X (gramMultiset X I) i * leverageDiag X (gramMultiset X I) j +
        leverageCross X (gramMultiset X I) i j * leverageCross X (gramMultiset X I) j i ≤
      leverageDiag X (gramMultiset X I) i := by
  set G := gramMultiset X I
  have hdet_pos : 0 < G.det := hG.det_pos
  have hle := (isLocalSearchStationary_iff X S I).mp hstat i hi j hj
  rw [det_sub_add_elemInfoMatrix X hdet_pos.ne' i j] at hle
  have hmul : G.det * (1 - leverageDiag X G i + leverageDiag X G j -
      leverageDiag X G i * leverageDiag X G j +
      leverageCross X G i j * leverageCross X G j i) ≤ G.det * 1 := by
    simpa only [mul_one] using hle
  linarith [le_of_mul_le_mul_left hmul hdet_pos]

/-- Specialization of `leverage_exchange_le` to the output `(G, I)` of `localSearch X S I₀`. -/
theorem leverage_exchange_le_localSearch {n : ℕ} {κ : Type*} [DecidableEq κ]
    {X : Matrix (Fin n) κ ℝ} {S : Finset κ} {N : ℕ} {I₀ : Multiset κ}
    (hvalid : IsLocalSearchValidInput X S N I₀) :
    let (G, I) := localSearch X S I₀
    ∀ i ∈ I, ∀ j ∈ S,
      leverageDiag X G j - leverageDiag X G i * leverageDiag X G j +
        leverageCross X G i j * leverageCross X G j i ≤ leverageDiag X G i := by
  obtain ⟨hG, _, hpd, _, hstat⟩ := localSearch_spec hvalid
  dsimp only
  rw [hG]
  have hpd' : (gramMultiset X (localSearch X S I₀).2).PosDef := hG ▸ hpd
  exact fun i hi j hj ↦ leverage_exchange_le X hpd' hstat hi hj

/-- Specialization of `leverage_exchange_le` to the output `(G, I)` of `bestLocalSearch X S I₀`. -/
theorem leverage_exchange_le_bestLocalSearch {n : ℕ} {κ : Type*} [DecidableEq κ]
    {X : Matrix (Fin n) κ ℝ} {S : Finset κ} {N : ℕ} {I₀ : Multiset κ}
    (hvalid : IsLocalSearchValidInput X S N I₀) :
    let (G, I) := bestLocalSearch X S I₀
    ∀ i ∈ I, ∀ j ∈ S,
      leverageDiag X G j - leverageDiag X G i * leverageDiag X G j +
        leverageCross X G i j * leverageCross X G j i ≤ leverageDiag X G i := by
  obtain ⟨hG, _, hpd, _, hstat⟩ := bestLocalSearch_spec hvalid
  dsimp only
  rw [hG]
  have hpd' : (gramMultiset X (bestLocalSearch X S I₀).2).PosDef := hG ▸ hpd
  exact fun i hi j hj ↦ leverage_exchange_le X hpd' hstat hi hj

private lemma sum_leverageDiag_multiset {n : ℕ} {κ : Type*} (X : Matrix (Fin n) κ ℝ)
    {I : Multiset κ} (hdet : (gramMultiset X I).det ≠ 0) :
    (I.map fun i ↦ leverageDiag X (gramMultiset X I) i).sum = (n : ℝ) := by
  set G := gramMultiset X I
  have htr := trace_mul_gramMultiset G⁻¹ X I
  rw [Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hdet), Matrix.trace_one,
    Fintype.card_fin] at htr
  simpa [leverageDiag_def] using htr.symm

private lemma sum_leverageCross_sq_multiset {n : ℕ} {κ : Type*} (X : Matrix (Fin n) κ ℝ)
    {I : Multiset κ} (hdet : (gramMultiset X I).det ≠ 0) (j : κ) :
    (I.map fun i ↦ leverageCross X (gramMultiset X I) i j *
        leverageCross X (gramMultiset X I) j i).sum =
      leverageDiag X (gramMultiset X I) j := by
  set G := gramMultiset X I
  have hG_sym : G.IsHermitian := gramMultiset_isHermitian X I
  have helem : ∀ i : κ,
      leverageCross X G i j * leverageCross X G j i =
        col X i ⬝ᵥ ((G⁻¹ * ProbabilityTheory.elemInfoMatrix (col X j) * G⁻¹) *ᵥ col X i) := by
    intro i
    have hsym := leverageCross_symm X hG_sym i j
    have hmulVec :
        (G⁻¹ * ProbabilityTheory.elemInfoMatrix (col X j) * G⁻¹) *ᵥ col X i =
          (col X j ⬝ᵥ (G⁻¹ *ᵥ col X i)) • (G⁻¹ *ᵥ col X j) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        ProbabilityTheory.elemInfoMatrix_mulVec, Matrix.mulVec_smul]
    rw [hmulVec, dotProduct_smul, smul_eq_mul, ← leverageCross_def, ← leverageCross_def, hsym]
  have hmap :
      (I.map fun i ↦ leverageCross X G i j * leverageCross X G j i) =
        I.map fun i ↦
          col X i ⬝ᵥ ((G⁻¹ * ProbabilityTheory.elemInfoMatrix (col X j) * G⁻¹) *ᵥ col X i) :=
    Multiset.map_congr rfl fun i _ ↦ helem i
  rw [hmap, ← trace_mul_gramMultiset (G⁻¹ * ProbabilityTheory.elemInfoMatrix (col X j) * G⁻¹) X I]
  have htr_id :
      ((G⁻¹ * ProbabilityTheory.elemInfoMatrix (col X j) * G⁻¹) * G).trace =
        (G⁻¹ * ProbabilityTheory.elemInfoMatrix (col X j)).trace := by
    rw [Matrix.mul_assoc _ G⁻¹ G, Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hdet),
      Matrix.mul_one]
  rw [htr_id, ProbabilityTheory.trace_mul_elemInfoMatrix, leverageDiag_def]

private lemma multiset_sum_le_sum {α : Type*} (s : Multiset α) (f g : α → ℝ)
    (h : ∀ x ∈ s, f x ≤ g x) : (s.map f).sum ≤ (s.map g).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact add_le_add (h a (Multiset.mem_cons_self a t))
      (ih fun x hx ↦ h x (Multiset.mem_cons_of_mem hx))

/-- **Stationary Leverage Upper Bound**:
if `IsLocalSearchValidInput X S N I` and `IsLocalSearchStationary X S I` with
`G = gramMultiset X I`, then `x_jᵀ G⁻¹ x_j ≤ n / (N - n + 1)` for every `j ∈ S`. -/
theorem leverageDiag_le_of_stationary {n : ℕ} {κ : Type*}
    {X : Matrix (Fin n) κ ℝ} {S : Finset κ} {N : ℕ} {I : Multiset κ}
    (hvalid : IsLocalSearchValidInput X S N I) (hstat : IsLocalSearchStationary X S I)
    {j : κ} (hj : j ∈ S) :
    leverageDiag X (gramMultiset X I) j ≤ (n : ℝ) / ((N : ℝ) - (n : ℝ) + 1) := by
  set G := gramMultiset X I
  have hdenom_pos : (0 : ℝ) < (N : ℝ) - (n : ℝ) + 1 := by
    have : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hvalid.le_N
    linarith
  have hsum_le := multiset_sum_le_sum I
    (fun i ↦ leverageDiag X G j - leverageDiag X G i * leverageDiag X G j +
      leverageCross X G i j * leverageCross X G j i)
    (fun i ↦ leverageDiag X G i)
    (fun i hi ↦ leverage_exchange_le X hvalid.posDef hstat hi hj)
  have hmap1 :
      (I.map fun i ↦
          leverageDiag X G j - leverageDiag X G i * leverageDiag X G j +
            leverageCross X G i j * leverageCross X G j i).sum =
        (I.map fun _ ↦ leverageDiag X G j).sum -
          (I.map fun i ↦ leverageDiag X G i * leverageDiag X G j).sum +
          (I.map fun i ↦ leverageCross X G i j * leverageCross X G j i).sum := by
    refine Multiset.induction_on I (by simp) fun a K ih ↦ ?_
    simp only [Multiset.map_cons, Multiset.sum_cons] at ih ⊢; linarith
  have hconst : (I.map fun _ ↦ leverageDiag X G j).sum = (N : ℝ) * leverageDiag X G j := by
    rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, hvalid.card_eq]
  have hmul :
      (I.map fun i ↦ leverageDiag X G i * leverageDiag X G j).sum =
        (I.map fun i ↦ leverageDiag X G i).sum * leverageDiag X G j := by
    refine Multiset.induction_on I (by simp) fun a K ih ↦ ?_
    simp only [Multiset.map_cons, Multiset.sum_cons] at ih ⊢; linarith
  have hdiag := sum_leverageDiag_multiset X hvalid.det_ne_zero
  have hcross := sum_leverageCross_sq_multiset X hvalid.det_ne_zero j
  change _ ≤ (I.map fun i ↦ leverageDiag X (gramMultiset X I) i).sum at hsum_le
  rw [hmap1, hconst, hmul] at hsum_le
  change (N : ℝ) * leverageDiag X (gramMultiset X I) j -
      (I.map fun i ↦ leverageDiag X (gramMultiset X I) i).sum *
        leverageDiag X (gramMultiset X I) j +
      (I.map fun i ↦ leverageCross X (gramMultiset X I) i j *
        leverageCross X (gramMultiset X I) j i).sum ≤
      (I.map fun i ↦ leverageDiag X (gramMultiset X I) i).sum at hsum_le
  rw [hdiag, hcross] at hsum_le
  exact (le_div_iff₀ hdenom_pos).mpr (by linarith)

/-- When `1 ≤ n` and `n ≤ N`, `localSearchLoss n N ≥ 0` because `N / (N - n + 1) ≥ 1`. -/
theorem localSearchLoss_nonneg {n N : ℕ} (hn : 1 ≤ n) (hN : n ≤ N) :
    0 ≤ localSearchLoss n N := by
  rw [localSearchLoss_def]
  have hden_pos : (0 : ℝ) < (N : ℝ) - (n : ℝ) + 1 := by
    have : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN; linarith
  have hratio_ge : 1 ≤ (N : ℝ) / ((N : ℝ) - (n : ℝ) + 1) := by
    rw [one_le_div hden_pos]
    have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn; linarith
  exact mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg hratio_ge)

private lemma log_det_inv_smul_ge_sub_localSearchLoss_core {n : ℕ} {κ : Type*} [NeZero n]
    [Fintype κ] [DecidableEq κ] {X : Matrix (Fin n) κ ℝ} {u_star : κ → ℝ}
    {S : Finset κ} {N : ℕ} {I : Multiset κ}
    (hopt : IsPrimalOptimal X u_star) (hS : primalSupport u_star ⊆ S)
    (hvalid : IsLocalSearchValidInput X S N I) (hstat : IsLocalSearchStationary X S I) :
    -localSearchLoss n N + primalObj X u_star ≤
      Real.log (((1 / (N : ℝ)) • gramMultiset X I).det) := by
  set G := gramMultiset X I
  have hN_pos : 0 < N := lt_of_lt_of_le (NeZero.pos n) hvalid.le_N
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hden_pos : (0 : ℝ) < (N : ℝ) - (n : ℝ) + 1 := by
    have : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hvalid.le_N; linarith
  set c : ℝ := (N : ℝ) - (n : ℝ) + 1
  set H_cand : Matrix (Fin n) (Fin n) ℝ := c • G⁻¹
  have hG_pd : G.PosDef := hvalid.posDef
  have hH_feas : IsDualFeasible (X.submatrix id ((↑) : S → κ)) H_cand := by
    rw [isDualFeasible_iff]
    refine ⟨hG_pd.inv.smul hden_pos, fun j ↦ ?_⟩
    rw [col_submatrix_subtype, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      ← leverageDiag_def]
    calc c * leverageDiag X G j.1
        ≤ c * ((n : ℝ) / c) :=
          mul_le_mul_of_nonneg_left (leverageDiag_le_of_stationary hvalid hstat j.2) hden_pos.le
      _ = (n : ℝ) := mul_div_cancel₀ _ hden_pos.ne'
  have hweak : primalObj X u_star ≤ dualObj H_cand :=
    primalObj_le_dualObj_of_support_subset hopt.isPrimalFeasible hopt.posDef hS hH_feas
  have hG_det_pos : 0 < G.det := hG_pd.det_pos
  have hdual_eq : dualObj H_cand =
      localSearchLoss n N + Real.log (((1 / (N : ℝ)) • G).det) := by
    rw [dualObj_eq_neg_log_det]
    have hH_det : H_cand.det = c ^ n * (G⁻¹).det := by
      simp only [H_cand, Matrix.det_smul, Fintype.card_fin]
    have hG_inv_det : (G⁻¹).det = G.det⁻¹ := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    have hsmul_det : ((1 / (N : ℝ)) • G).det = (N : ℝ)⁻¹ ^ n * G.det := by
      simp only [Matrix.det_smul, Fintype.card_fin, one_div]
    rw [hH_det, hG_inv_det, Real.log_mul (pow_pos hden_pos n).ne' (inv_pos.mpr hG_det_pos).ne',
      Real.log_inv, Real.log_pow, hsmul_det,
      Real.log_mul (pow_pos (inv_pos.mpr hN_real_pos) n).ne' hG_det_pos.ne',
      Real.log_pow, Real.log_inv, localSearchLoss_def,
      Real.log_div hN_real_pos.ne' hden_pos.ne']
    ring
  linarith

/-- **Worst-Case Logarithmic Approximation Bound**:
for `n ≥ 1`, continuous-relaxation optimum `u_star`, subset `S ⊇ primalSupport u_star`,
exact $D$-optimal design `u_E_star`, and any valid stationary local-search output `(G, I)` on `S`:
1. `Real.log (((1 / N) • G).det) ≥ -localSearchLoss n N + primalObj X u_star`, and
2. `-localSearchLoss n N + primalObj X u_star ≥ -localSearchLoss n N + primalObj X u_E_star`. -/
theorem log_det_inv_smul_ge_sub_localSearchLoss {n : ℕ} {κ : Type*} [NeZero n]
    [Fintype κ] [DecidableEq κ] {X : Matrix (Fin n) κ ℝ} {u_star u_E_star : κ → ℝ}
    {S : Finset κ} {N : ℕ} {I : Multiset κ}
    (hopt : IsPrimalOptimal X u_star) (hS : primalSupport u_star ⊆ S)
    (hE : IsExactDOptimal X N u_E_star)
    (hvalid : IsLocalSearchValidInput X S N I) (hstat : IsLocalSearchStationary X S I) :
    Real.log (((1 / (N : ℝ)) • gramMultiset X I).det) ≥
        -localSearchLoss n N + primalObj X u_star ∧
      -localSearchLoss n N + primalObj X u_star ≥
        -localSearchLoss n N + primalObj X u_E_star :=
  ⟨log_det_inv_smul_ge_sub_localSearchLoss_core hopt hS hvalid hstat,
    by linarith [primalObj_exact_le_primalObj_rel hE.isExactFeasible hE.posDef hopt]⟩

/-- Specialization of `log_det_inv_smul_ge_sub_localSearchLoss` to `localSearch`. -/
theorem log_det_inv_smul_ge_sub_localSearchLoss_localSearch {n : ℕ} {κ : Type*} [NeZero n]
    [Fintype κ] [DecidableEq κ] {X : Matrix (Fin n) κ ℝ} {u_star u_E_star : κ → ℝ}
    {S : Finset κ} {N : ℕ} {I₀ : Multiset κ}
    (hopt : IsPrimalOptimal X u_star) (hS : primalSupport u_star ⊆ S)
    (hE : IsExactDOptimal X N u_E_star) (hvalid : IsLocalSearchValidInput X S N I₀) :
    let G := (localSearch X S I₀).1
    Real.log (((1 / (N : ℝ)) • G).det) ≥ -localSearchLoss n N + primalObj X u_star ∧
      -localSearchLoss n N + primalObj X u_star ≥ -localSearchLoss n N + primalObj X u_E_star := by
  obtain ⟨hG, hval, _, _, hstat⟩ := localSearch_spec hvalid
  dsimp only; rw [hG]
  exact log_det_inv_smul_ge_sub_localSearchLoss hopt hS hE hval hstat

/-- Specialization of `log_det_inv_smul_ge_sub_localSearchLoss` to `bestLocalSearch`. -/
theorem log_det_inv_smul_ge_sub_localSearchLoss_bestLocalSearch {n : ℕ} {κ : Type*} [NeZero n]
    [Fintype κ] [DecidableEq κ] {X : Matrix (Fin n) κ ℝ} {u_star u_E_star : κ → ℝ}
    {S : Finset κ} {N : ℕ} {I₀ : Multiset κ}
    (hopt : IsPrimalOptimal X u_star) (hS : primalSupport u_star ⊆ S)
    (hE : IsExactDOptimal X N u_E_star) (hvalid : IsLocalSearchValidInput X S N I₀) :
    let G := (bestLocalSearch X S I₀).1
    Real.log (((1 / (N : ℝ)) • G).det) ≥ -localSearchLoss n N + primalObj X u_star ∧
      -localSearchLoss n N + primalObj X u_star ≥ -localSearchLoss n N + primalObj X u_E_star := by
  obtain ⟨hG, hval, _, _, hstat⟩ := bestLocalSearch_spec hvalid
  dsimp only; rw [hG]
  exact log_det_inv_smul_ge_sub_localSearchLoss hopt hS hE hval hstat

/-- Specialization of `log_det_inv_smul_ge_sub_localSearchLoss` to `S = primalSupport u_star`. -/
theorem log_det_inv_smul_ge_sub_localSearchLoss_support {n : ℕ} {κ : Type*} [NeZero n]
    [Fintype κ] [DecidableEq κ] {X : Matrix (Fin n) κ ℝ} {u_star u_E_star : κ → ℝ}
    {N : ℕ} {I₀ : Multiset κ} (hopt : IsPrimalOptimal X u_star) (hE : IsExactDOptimal X N u_E_star)
    (hvalid : IsLocalSearchValidInput X (primalSupport u_star) N I₀) :
    let G := (localSearch X (primalSupport u_star) I₀).1
    Real.log (((1 / (N : ℝ)) • G).det) ≥ -localSearchLoss n N + primalObj X u_star ∧
      -localSearchLoss n N + primalObj X u_star ≥ -localSearchLoss n N + primalObj X u_E_star :=
  log_det_inv_smul_ge_sub_localSearchLoss_localSearch hopt Finset.Subset.rfl hE hvalid

/-- Specialization of `log_det_inv_smul_ge_sub_localSearchLoss` to `S = Finset.univ`. -/
theorem log_det_inv_smul_ge_sub_localSearchLoss_univ {n : ℕ} {κ : Type*} [NeZero n]
    [Fintype κ] [DecidableEq κ] {X : Matrix (Fin n) κ ℝ} {u_star u_E_star : κ → ℝ}
    {N : ℕ} {I₀ : Multiset κ} (hopt : IsPrimalOptimal X u_star) (hE : IsExactDOptimal X N u_E_star)
    (hvalid : IsLocalSearchValidInput X Finset.univ N I₀) :
    let G := (localSearch X Finset.univ I₀).1
    Real.log (((1 / (N : ℝ)) • G).det) ≥ -localSearchLoss n N + primalObj X u_star ∧
      -localSearchLoss n N + primalObj X u_star ≥ -localSearchLoss n N + primalObj X u_E_star :=
  log_det_inv_smul_ge_sub_localSearchLoss_localSearch hopt (Finset.subset_univ _) hE hvalid

/-- Asymptotic regime `N ≫ n`: `N / (N - n + 1) → 1` as `N → ∞`. -/
theorem tendsto_localSearchRatio_one (n : ℕ) :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) / ((N : ℝ) - (n : ℝ) + 1)) Filter.atTop (nhds 1) := by
  have h0 : Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hn0 : Filter.Tendsto (fun N : ℕ ↦ (n : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) := by
    have hmul : Filter.Tendsto (fun N : ℕ ↦ (n : ℝ) * (1 / (N : ℝ)))
        Filter.atTop (nhds ((n : ℝ) * 0)) := tendsto_const_nhds.mul h0
    rw [mul_zero] at hmul
    exact hmul.congr fun N ↦ by rw [mul_one_div]
  have hsub : Filter.Tendsto (fun N : ℕ ↦ (1 - (n : ℝ) / (N : ℝ) + 1 / (N : ℝ)))
      Filter.atTop (nhds 1) := by
    simpa only [sub_zero, add_zero] using (tendsto_const_nhds.sub hn0).add h0
  have hinv := (hsub.inv₀ one_ne_zero).congr' <| by
    filter_upwards [Filter.eventually_ge_atTop (n + 1)] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hden_pos : (0 : ℝ) < (N : ℝ) - (n : ℝ) + 1 := by
      have : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (by omega); linarith
    have hEq : (1 - (n : ℝ) / (N : ℝ) + 1 / (N : ℝ))⁻¹ = (N : ℝ) / ((N : ℝ) - (n : ℝ) + 1) := by
      field_simp [hN_pos.ne', hden_pos.ne']
    exact hEq
  simpa only [inv_one] using hinv

/-- Asymptotic vanishing of the worst-case local-search loss: `localSearchLoss n N → 0` as
`N → ∞`. -/
theorem tendsto_localSearchLoss_zero (n : ℕ) :
    Filter.Tendsto (fun N : ℕ ↦ localSearchLoss n N) Filter.atTop (nhds 0) := by
  have hlog :
      Filter.Tendsto (fun N : ℕ ↦ Real.log ((N : ℝ) / ((N : ℝ) - (n : ℝ) + 1)))
        Filter.atTop (nhds (Real.log 1)) :=
    (Real.continuousAt_log one_ne_zero).tendsto.comp (tendsto_localSearchRatio_one n)
  rw [Real.log_one] at hlog
  simp_rw [localSearchLoss_def]
  simpa only [mul_zero] using tendsto_const_nhds.mul hlog

/-- **Multiplicative Worst-Case Determinant Bound**:
for `n ≥ 1`, primal-optimal `u_star`, `S ⊇ primalSupport u_star`, exact $D$-optimal `u_E_star`,
and any valid stationary local-search output `(G, I)` on `S`,
`det(G) ≥ ((N - n + 1) / N) ^ n * det(X * (N • diagonal u_E_star) * Xᵀ)`. -/
theorem det_ge_pow_mul_det_exactOptimal {n : ℕ} {κ : Type*} [NeZero n]
    [Fintype κ] [DecidableEq κ] {X : Matrix (Fin n) κ ℝ} {u_star u_E_star : κ → ℝ}
    {S : Finset κ} {N : ℕ} {I : Multiset κ}
    (hopt : IsPrimalOptimal X u_star) (hS : primalSupport u_star ⊆ S)
    (hE : IsExactDOptimal X N u_E_star)
    (hvalid : IsLocalSearchValidInput X S N I) (hstat : IsLocalSearchStationary X S I) :
    (gramMultiset X I).det ≥
      (((N : ℝ) - (n : ℝ) + 1) / (N : ℝ)) ^ n *
        (X * ((N : ℝ) • Matrix.diagonal u_E_star) * Xᵀ).det := by
  set G := gramMultiset X I
  have hN_pos : 0 < N := lt_of_lt_of_le (NeZero.pos n) hvalid.le_N
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hden_pos : (0 : ℝ) < (N : ℝ) - (n : ℝ) + 1 := by
    have : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hvalid.le_N; linarith
  obtain ⟨h1, h2⟩ := log_det_inv_smul_ge_sub_localSearchLoss hopt hS hE hvalid hstat
  have hlog_ge : -localSearchLoss n N + primalObj X u_E_star ≤
      Real.log (((1 / (N : ℝ)) • G).det) := le_trans h2 h1
  have hE_det_pos : 0 < (fisherMatrix X u_E_star).det := hE.posDef.det_pos
  have hlhs_exp :
      -localSearchLoss n N + primalObj X u_E_star =
        Real.log ((((N : ℝ) - (n : ℝ) + 1) / (N : ℝ)) ^ n * (fisherMatrix X u_E_star).det) := by
    have hpow_pos : 0 < (((N : ℝ) - (n : ℝ) + 1) / (N : ℝ)) ^ n :=
      pow_pos (div_pos hden_pos hN_real_pos) n
    rw [primalObj_def, localSearchLoss_def, Real.log_mul hpow_pos.ne' hE_det_pos.ne',
      Real.log_pow, Real.log_div hden_pos.ne' hN_real_pos.ne',
      Real.log_div hN_real_pos.ne' hden_pos.ne']
    ring
  have hrhs_pos : 0 < ((1 / (N : ℝ)) • G).det := by
    rw [Matrix.det_smul, Fintype.card_fin]
    exact mul_pos (pow_pos (one_div_pos.mpr hN_real_pos) n) hvalid.posDef.det_pos
  have hdet_rel :
      (((N : ℝ) - (n : ℝ) + 1) / (N : ℝ)) ^ n * (fisherMatrix X u_E_star).det ≤
        ((1 / (N : ℝ)) • G).det :=
    (Real.log_le_log_iff (mul_pos (pow_pos (div_pos hden_pos hN_real_pos) n) hE_det_pos)
      hrhs_pos).mp (hlhs_exp ▸ hlog_ge)
  have hdet_mul : (N : ℝ) ^ n * (((1 / (N : ℝ)) • G).det) = G.det := by
    rw [Matrix.det_smul, Fintype.card_fin]
    change (N : ℝ) ^ n * ((1 / (N : ℝ)) ^ n * G.det) = G.det
    rw [one_div, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hN_real_pos.ne', one_pow, one_mul]
  have hE_scale :
      (X * ((N : ℝ) • Matrix.diagonal u_E_star) * Xᵀ).det =
        (N : ℝ) ^ n * (fisherMatrix X u_E_star).det := by
    rw [Matrix.mul_smul, Matrix.smul_mul, ← fisherMatrix_def, Matrix.det_smul, Fintype.card_fin]
  calc (((N : ℝ) - (n : ℝ) + 1) / (N : ℝ)) ^ n *
        (X * ((N : ℝ) • Matrix.diagonal u_E_star) * Xᵀ).det
      = (N : ℝ) ^ n * ((((N : ℝ) - (n : ℝ) + 1) / (N : ℝ)) ^ n *
          (fisherMatrix X u_E_star).det) := by rw [hE_scale]; ring
    _ ≤ (N : ℝ) ^ n * ((1 / (N : ℝ)) • G).det :=
        mul_le_mul_of_nonneg_left hdet_rel (pow_pos hN_real_pos n).le
    _ = G.det := hdet_mul

/-- Specialization of `det_ge_pow_mul_det_exactOptimal` to `localSearch X S I₀`. -/
theorem det_ge_pow_mul_det_exactOptimal_localSearch {n : ℕ} {κ : Type*} [NeZero n]
    [Fintype κ] [DecidableEq κ] {X : Matrix (Fin n) κ ℝ} {u_star u_E_star : κ → ℝ}
    {S : Finset κ} {N : ℕ} {I₀ : Multiset κ}
    (hopt : IsPrimalOptimal X u_star) (hS : primalSupport u_star ⊆ S)
    (hE : IsExactDOptimal X N u_E_star) (hvalid : IsLocalSearchValidInput X S N I₀) :
    (localSearch X S I₀).1.det ≥
      (((N : ℝ) - (n : ℝ) + 1) / (N : ℝ)) ^ n *
        (X * ((N : ℝ) • Matrix.diagonal u_E_star) * Xᵀ).det := by
  obtain ⟨hG, hval, _, _, hstat⟩ := localSearch_spec hvalid
  rw [hG]
  exact det_ge_pow_mul_det_exactOptimal hopt hS hE hval hstat

/-- Specialization of `det_ge_pow_mul_det_exactOptimal` to `bestLocalSearch X S I₀`. -/
theorem det_ge_pow_mul_det_exactOptimal_bestLocalSearch {n : ℕ} {κ : Type*} [NeZero n]
    [Fintype κ] [DecidableEq κ] {X : Matrix (Fin n) κ ℝ} {u_star u_E_star : κ → ℝ}
    {S : Finset κ} {N : ℕ} {I₀ : Multiset κ}
    (hopt : IsPrimalOptimal X u_star) (hS : primalSupport u_star ⊆ S)
    (hE : IsExactDOptimal X N u_E_star) (hvalid : IsLocalSearchValidInput X S N I₀) :
    (bestLocalSearch X S I₀).1.det ≥
      (((N : ℝ) - (n : ℝ) + 1) / (N : ℝ)) ^ n *
        (X * ((N : ℝ) • Matrix.diagonal u_E_star) * Xᵀ).det := by
  obtain ⟨hG, hval, _, _, hstat⟩ := bestLocalSearch_spec hvalid
  rw [hG]
  exact det_ge_pow_mul_det_exactOptimal hopt hS hE hval hstat

/-- Specialization of `det_ge_pow_mul_det_exactOptimal` to `S = primalSupport u_star`. -/
theorem det_ge_pow_mul_det_exactOptimal_support {n : ℕ} {κ : Type*} [NeZero n]
    [Fintype κ] [DecidableEq κ] {X : Matrix (Fin n) κ ℝ} {u_star u_E_star : κ → ℝ}
    {N : ℕ} {I₀ : Multiset κ} (hopt : IsPrimalOptimal X u_star) (hE : IsExactDOptimal X N u_E_star)
    (hvalid : IsLocalSearchValidInput X (primalSupport u_star) N I₀) :
    (localSearch X (primalSupport u_star) I₀).1.det ≥
      (((N : ℝ) - (n : ℝ) + 1) / (N : ℝ)) ^ n *
        (X * ((N : ℝ) • Matrix.diagonal u_E_star) * Xᵀ).det :=
  det_ge_pow_mul_det_exactOptimal_localSearch hopt Finset.Subset.rfl hE hvalid

end LeverageAndBounds

end Papers.arxiv_2507_03210
