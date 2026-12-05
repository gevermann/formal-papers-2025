module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Bruno Clerckx, "MIMO Systems
   Aided by Microwave Linear Analog Computers: Capacity-Achieving Architectures with Reduced
   Circuit Complexity", arXiv:2506.15052 (v2), https://arxiv.org/abs/2506.15052. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SymmetricEquation
public import Papers.arxiv_2506_15052.GraphModel

import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic

/-!
# Eigenvalue Links, Block-Submatrix Equivalences, and Symmetric-Equation Recalls

This module provides direct links and 1-to-1 theorem recalls for Nerini and Clerckx, *"MIMO
Systems Aided by Microwave Linear Analog Computers: Capacity-Achieving Architectures with Reduced
Circuit Complexity"* (`arXiv:2506.15052v2`), proved under standard Lean axioms.

## Main declarations

* `channel_mul_conjTranspose_mulVec_unitary_col`: Certifies that the squared singular values
  `σ s ^ 2` appearing in `mimoCapacity` are eigenvalues of `H * Hᴴ` with eigenvectors given by the
  first `N_S` columns of `U`.
* `scatteringOfSusceptance_tx_eq_iff_submatrix_inr_inl` and
  `scatteringOfSusceptance_rx_eq_iff_submatrix_inr_inl`: Equivalence between the Section IV-A
  off-diagonal scattering submatrix requirements and the full column-block equations for unitary
  reciprocal scattering matrices.
* `not_exists_submatrix_tx_realSemiUnitary` and `not_exists_submatrix_rx_realSemiUnitary`:
  Submatrix-level counterexamples showing that universal realization without imaginary-part
  non-degeneracy fails for every graph `G`.
* `proposition_symm_eq_exists_blockSVD`, `proposition_symm_eq_exists_iff`,
  `proposition_symm_eq_all_solutions`: 1-to-1 recalls of Proposition 3.
* `corollary_symm_eq_exists_iff`, `corollary_symm_eq_unique`, `corollary_symm_eq_formula`,
  `corollary_symm_eq_exists_svd_formula`: 1-to-1 recalls of Corollary 1.

## Source correspondence

* Section II: `channel_mul_conjTranspose_mulVec_unitary_col`.
* Section IV-A:
  `scatteringOfSusceptance_tx_eq_iff_submatrix_inr_inl`,
  `scatteringOfSusceptance_rx_eq_iff_submatrix_inr_inl`,
  `not_exists_submatrix_tx_realSemiUnitary`, `not_exists_submatrix_rx_realSemiUnitary`.
* Section V:
  `proposition_symm_eq_exists_blockSVD`, `proposition_symm_eq_exists_iff`,
  `proposition_symm_eq_all_solutions`.
* Section V:
  `corollary_symm_eq_exists_iff`, `corollary_symm_eq_unique`, `corollary_symm_eq_formula`,
  `corollary_symm_eq_exists_svd_formula`.

## Source notes

See `Papers/arxiv_2506_15052/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2506_15052

open Matrix

/-! ### 1. Eigenvalue Link for the Channel SVD -/

section EigenvalueLink

/-- For a channel matrix `H = U * Σ * Vᴴ` with `N_S ≤ min N_T N_R`, the `s`-th column `u_s` of `U`
is an eigenvector of `H * Hᴴ` with eigenvalue `(σ s) ^ 2`. -/
theorem channel_mul_conjTranspose_mulVec_unitary_col
    {N_S N_T N_R : ℕ} (hST : N_S ≤ N_T) (hSR : N_S ≤ N_R)
    (H : Matrix (Fin N_R) (Fin N_T) ℂ)
    (U : Matrix.unitaryGroup (Fin N_R) ℂ) (V : Matrix.unitaryGroup (Fin N_T) ℂ)
    (σ : ℕ → ℝ)
    (hH : H = (U : Matrix (Fin N_R) (Fin N_R) ℂ) *
      Matrix.of (fun (i : Fin N_R) (j : Fin N_T) ↦
        if (i : ℕ) = (j : ℕ) then (σ i : ℂ) else 0) *
      (V : Matrix (Fin N_T) (Fin N_T) ℂ)ᴴ)
    (s : Fin N_S) :
    let u_s : Fin N_R → ℂ := fun r ↦ (U : Matrix (Fin N_R) (Fin N_R) ℂ) r (Fin.castLE hSR s)
    (H * Hᴴ) *ᵥ u_s = ((σ s ^ 2 : ℝ) : ℂ) • u_s := by
  intro u_s
  let Um : Matrix (Fin N_R) (Fin N_R) ℂ := U
  let Vm : Matrix (Fin N_T) (Fin N_T) ℂ := V
  let S : Matrix (Fin N_R) (Fin N_T) ℂ :=
    Matrix.of (fun (i : Fin N_R) (j : Fin N_T) ↦ if (i : ℕ) = (j : ℕ) then (σ i : ℂ) else 0)
  have hUunit : Umᴴ * Um = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  have hVunit : Vmᴴ * Vm = 1 := Matrix.mem_unitaryGroup_iff'.mp V.2
  have hHH : H * Hᴴ = Um * (S * Sᴴ) * Umᴴ := by
    rw [hH]
    calc (Um * S * Vmᴴ) * (Um * S * Vmᴴ)ᴴ
        = Um * S * (Vmᴴ * Vm) * Sᴴ * Umᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc]
      _ = Um * (S * Sᴴ) * Umᴴ := by
            rw [hVunit, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
  have hUu : Umᴴ *ᵥ u_s = fun i ↦ if i = Fin.castLE hSR s then 1 else 0 := by
    ext i
    have hi := congrFun (congrFun hUunit i) (Fin.castLE hSR s)
    simpa [u_s, Um, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply] using hi
  have hSS : (S * Sᴴ) *ᵥ (Umᴴ *ᵥ u_s) =
      fun i ↦ if i = Fin.castLE hSR s then ((σ s ^ 2 : ℝ) : ℂ) else 0 := by
    ext i
    rw [hUu, Matrix.mulVec, dotProduct]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE hST s)]
    · by_cases hi : i = Fin.castLE hSR s
      · subst hi
        simp only [S, Matrix.of_apply, Matrix.conjTranspose_apply, Fin.val_castLE, ↓reduceIte,
          Complex.star_def, Complex.conj_ofReal, sq, Complex.ofReal_mul]
      · have hne : (i : ℕ) ≠ (s : ℕ) := fun h ↦ hi (Fin.ext (by simpa using h))
        simp [S, hi, hne]
    · intro j _ hj
      have hne : (s : ℕ) ≠ (j : ℕ) := fun h ↦ hj (Fin.ext (by simpa using h.symm))
      simp [S, hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [hHH, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hSS]
  ext r
  simp only [Matrix.mulVec, dotProduct, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Pi.smul_apply, smul_eq_mul, u_s, Um]
  ring

end EigenvalueLink

/-! ### 2. Submatrix vs. Column-Block Equivalence and Counterexamples -/

section SubmatrixEquivalence

private lemma sum_norm_sq_col_of_conjTranspose_mul_self_eq_one
    {α β : Type*} [Fintype α] [DecidableEq β]
    {M : Matrix α β ℂ} (hM : Mᴴ * M = 1) (s : β) :
    ∑ i : α, ‖M i s‖ ^ 2 = 1 := by
  have hss := congrFun (congrFun hM s) s
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at hss
  have hre := congrArg Complex.re hss
  rw [Complex.re_sum, Complex.one_re] at hre
  rw [← hre]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
    Complex.ofReal_re]

/-- For a symmetric real susceptance matrix `B`, nonzero reference admittance `Y₀`, and
column-orthonormal target precoder `V_bar` (`V_barᴴ * V_bar = 1`), the full column-block equation
`Θ * [I; 0] = [0; V_bar]` is equivalent to the off-diagonal submatrix equality
`Θ.submatrix Sum.inr Sum.inl = V_bar`. -/
theorem scatteringOfSusceptance_tx_eq_iff_submatrix_inr_inl
    {N_S N_T : ℕ} {Y₀ : ℝ} (hY₀ : Y₀ ≠ 0)
    {B : Matrix (Fin N_S ⊕ Fin N_T) (Fin N_S ⊕ Fin N_T) ℝ} (hB : B.IsSymm)
    {V_bar : Matrix (Fin N_T) (Fin N_S) ℂ} (hV : V_barᴴ * V_bar = 1) :
    scatteringOfSusceptance Y₀ B *
        Matrix.fromRows (1 : Matrix (Fin N_S) (Fin N_S) ℂ) 0 =
      Matrix.fromRows 0 V_bar ↔
      (scatteringOfSusceptance Y₀ B).submatrix Sum.inr Sum.inl = V_bar := by
  constructor
  · exact scatteringOfSusceptance_submatrix_inr_inl_eq_of_tx Y₀ B V_bar
  · intro hsub
    let Θ := scatteringOfSusceptance Y₀ B
    have hunit : Θᴴ * Θ = 1 := scatteringOfSusceptance_conjTranspose_mul_self hY₀ hB
    have hzero : ∀ i s : Fin N_S, Θ (Sum.inl i) (Sum.inl s) = 0 := by
      intro i s
      have htot := sum_norm_sq_col_of_conjTranspose_mul_self_eq_one hunit (Sum.inl s)
      rw [Fintype.sum_sum_type] at htot
      have hbot : ∑ j : Fin N_T, ‖Θ (Sum.inr j) (Sum.inl s)‖ ^ 2 = 1 := by
        have hv := sum_norm_sq_col_of_conjTranspose_mul_self_eq_one hV s
        rw [← hv]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hjs : Θ (Sum.inr j) (Sum.inl s) = V_bar j s := congrFun (congrFun hsub j) s
        rw [hjs]
      have htop : ∑ k : Fin N_S, ‖Θ (Sum.inl k) (Sum.inl s)‖ ^ 2 = 0 := by linarith
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg _)] at htop
      simpa [sq_eq_zero_iff, norm_eq_zero] using htop i (Finset.mem_univ i)
    ext (i | j) s
    · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromRows_apply_inl,
        Matrix.fromRows_apply_inr, Matrix.one_apply, Matrix.zero_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero,
        add_zero]
      exact hzero i s
    · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromRows_apply_inl,
        Matrix.fromRows_apply_inr, Matrix.one_apply, Matrix.zero_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero,
        add_zero]
      exact congrFun (congrFun hsub j) s

/-- For a symmetric real susceptance matrix `B`, nonzero reference admittance `Y₀`, and
column-orthonormal target combiner `U_bar` (`U_barᴴ * U_bar = 1`), the full column-block equation
`Θ * [0; I] = [U_bar*; 0]` is equivalent to the off-diagonal submatrix equality
`Θ.submatrix Sum.inr Sum.inl = U_barᴴ`. -/
theorem scatteringOfSusceptance_rx_eq_iff_submatrix_inr_inl
    {N_R N_S : ℕ} {Y₀ : ℝ} (hY₀ : Y₀ ≠ 0)
    {B : Matrix (Fin N_R ⊕ Fin N_S) (Fin N_R ⊕ Fin N_S) ℝ} (hB : B.IsSymm)
    {U_bar : Matrix (Fin N_R) (Fin N_S) ℂ} (hU : U_barᴴ * U_bar = 1) :
    scatteringOfSusceptance Y₀ B *
        Matrix.fromRows (0 : Matrix (Fin N_R) (Fin N_S) ℂ) 1 =
      Matrix.fromRows (U_bar.map star) 0 ↔
      (scatteringOfSusceptance Y₀ B).submatrix Sum.inr Sum.inl = U_barᴴ := by
  constructor
  · exact scatteringOfSusceptance_submatrix_inr_inl_eq_of_rx hY₀ hB U_bar
  · intro hsub
    let Θ := scatteringOfSusceptance Y₀ B
    have hunit : Θᴴ * Θ = 1 := scatteringOfSusceptance_conjTranspose_mul_self hY₀ hB
    have hsymm : Θ.IsSymm := scatteringOfSusceptance_isSymm hY₀ hB
    have htop : ∀ (i : Fin N_R) (s : Fin N_S), Θ (Sum.inl i) (Sum.inr s) = star (U_bar i s) := by
      intro i s
      have hsi : Θ (Sum.inr s) (Sum.inl i) = star (U_bar i s) := by
        simpa [Θ, Matrix.submatrix_apply, Matrix.conjTranspose_apply] using
          congrFun (congrFun hsub s) i
      exact (hsymm.apply (Sum.inr s) (Sum.inl i)).trans hsi
    have hzero : ∀ t s : Fin N_S, Θ (Sum.inr t) (Sum.inr s) = 0 := by
      intro t s
      have htot := sum_norm_sq_col_of_conjTranspose_mul_self_eq_one hunit (Sum.inr s)
      rw [Fintype.sum_sum_type] at htot
      have htop_sum : ∑ i : Fin N_R, ‖Θ (Sum.inl i) (Sum.inr s)‖ ^ 2 = 1 := by
        have hu := sum_norm_sq_col_of_conjTranspose_mul_self_eq_one hU s
        rw [← hu]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [htop i s, norm_star]
      have hbot : ∑ k : Fin N_S, ‖Θ (Sum.inr k) (Sum.inr s)‖ ^ 2 = 0 := by linarith
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg _)] at hbot
      simpa [sq_eq_zero_iff, norm_eq_zero] using hbot t (Finset.mem_univ t)
    ext (i | t) s
    · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromRows_apply_inl,
        Matrix.fromRows_apply_inr, Matrix.one_apply, Matrix.zero_apply, Matrix.map_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.sum_const_zero, zero_add]
      exact htop i s
    · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromRows_apply_inl,
        Matrix.fromRows_apply_inr, Matrix.one_apply, Matrix.zero_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero,
        zero_add]
      exact hzero t s

private lemma realSemiUnitary_conjTranspose_mul_self {a b : ℕ} (hab : a ≤ b) :
    let M : Matrix (Fin b) (Fin a) ℂ := Matrix.of fun i s ↦ if (i : ℕ) = (s : ℕ) then 1 else 0
    Mᴴ * M = 1 := by
  intro M
  ext s t
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE hab s)]
  · by_cases hst : s = t
    · subst hst; simp [M]
    · have hne : (s : ℕ) ≠ (t : ℕ) := fun h ↦ hst (Fin.ext h)
      simp [M, hst, hne]
  · intro j _ hj
    have hne : (j : ℕ) ≠ (s : ℕ) := fun h ↦ hj (Fin.ext h)
    simp [M, hne]
  · intro hs
    exact absurd (Finset.mem_univ _) hs

/-- Strengthened transmitter-side counterexample stated directly on the off-diagonal scattering
submatrix: for any `1 ≤ N_S ≤ N_T`, nonzero `Y₀`, and any graph `G`, not every semi-unitary matrix
`V_bar` (`V_barᴴ * V_bar = 1`) is realized as `(scatteringOfSusceptance Y₀ B).submatrix Sum.inr
Sum.inl` by a `G`-compatible lossless reciprocal susceptance matrix `B`. -/
theorem not_exists_submatrix_tx_realSemiUnitary
    {N_S N_T : ℕ} (hNS : 1 ≤ N_S) (hST : N_S ≤ N_T)
    {Y₀ : ℝ} (hY₀ : Y₀ ≠ 0) (G : SimpleGraph (Fin N_S ⊕ Fin N_T)) :
    ¬ ∀ V_bar : Matrix (Fin N_T) (Fin N_S) ℂ, V_barᴴ * V_bar = 1 →
      ∃ B, IsLosslessReciprocalSusceptance G B ∧
        (scatteringOfSusceptance Y₀ B).submatrix Sum.inr Sum.inl = V_bar := by
  intro h
  let V₀ : Matrix (Fin N_T) (Fin N_S) ℂ :=
    Matrix.of fun j s ↦ if (j : ℕ) = (s : ℕ) then 1 else 0
  have hV₀ : V₀ᴴ * V₀ = 1 := realSemiUnitary_conjTranspose_mul_self hST
  obtain ⟨B, hB, hsub⟩ := h V₀ hV₀
  have hΘ := (scatteringOfSusceptance_tx_eq_iff_submatrix_inr_inl hY₀ hB.1 hV₀).mpr hsub
  rw [scatteringOfSusceptance_tx_eq_iff hY₀ hB.1 V₀] at hΘ
  let s₀ : Fin N_S := ⟨0, hNS⟩
  have h00 := congrArg Complex.re (congrFun (congrFun hΘ (Sum.inl s₀)) s₀)
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply, Matrix.fromRows_apply_inl,
    Matrix.fromRows_apply_inr, Matrix.zero_apply, smul_eq_mul, mul_zero, Finset.sum_const_zero,
    add_zero, zero_add] at h00
  rw [Finset.sum_eq_single s₀, Finset.sum_eq_single (Fin.castLE hST s₀)] at h00
  · simp only [V₀, s₀, Matrix.of_apply, Fin.val_castLE, ↓reduceIte, Complex.sub_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, zero_mul, sub_zero, zero_add, reduceCtorEq] at h00
    exact hY₀ h00
  · intro j _ hj
    have hne : (j : ℕ) ≠ (s₀ : ℕ) := fun h ↦ hj (Fin.ext h)
    simp [V₀, hne]
  · intro hs
    exact absurd (Finset.mem_univ _) hs
  · intro i _ hi
    simp [hi]
  · intro hs
    exact absurd (Finset.mem_univ _) hs

/-- Strengthened receiver-side counterexample stated directly on the off-diagonal scattering
submatrix: for any `1 ≤ N_S ≤ N_R`, nonzero `Y₀`, and any graph `G`, not every semi-unitary matrix
`U_bar` (`U_barᴴ * U_bar = 1`) has `U_barᴴ` realized as
`(scatteringOfSusceptance Y₀ B).submatrix Sum.inr Sum.inl` by a `G`-compatible lossless reciprocal
susceptance matrix `B`. -/
theorem not_exists_submatrix_rx_realSemiUnitary
    {N_R N_S : ℕ} (hNS : 1 ≤ N_S) (hSR : N_S ≤ N_R)
    {Y₀ : ℝ} (hY₀ : Y₀ ≠ 0) (G : SimpleGraph (Fin N_R ⊕ Fin N_S)) :
    ¬ ∀ U_bar : Matrix (Fin N_R) (Fin N_S) ℂ, U_barᴴ * U_bar = 1 →
      ∃ B, IsLosslessReciprocalSusceptance G B ∧
        (scatteringOfSusceptance Y₀ B).submatrix Sum.inr Sum.inl = U_barᴴ := by
  intro h
  let U₀ : Matrix (Fin N_R) (Fin N_S) ℂ :=
    Matrix.of fun i s ↦ if (i : ℕ) = (s : ℕ) then 1 else 0
  have hU₀ : U₀ᴴ * U₀ = 1 := realSemiUnitary_conjTranspose_mul_self hSR
  obtain ⟨B, hB, hsub⟩ := h U₀ hU₀
  have hΘ := (scatteringOfSusceptance_rx_eq_iff_submatrix_inr_inl hY₀ hB.1 hU₀).mpr hsub
  rw [scatteringOfSusceptance_rx_eq_iff hY₀ hB.1 U₀] at hΘ
  let s₀ : Fin N_S := ⟨0, hNS⟩
  have h00 := congrArg Complex.re (congrFun (congrFun hΘ (Sum.inr s₀)) s₀)
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply, Matrix.fromRows_apply_inl,
    Matrix.fromRows_apply_inr, Matrix.zero_apply, smul_eq_mul, mul_zero, Finset.sum_const_zero,
    add_zero, zero_add] at h00
  rw [Finset.sum_eq_single s₀, Finset.sum_eq_single (Fin.castLE hSR s₀)] at h00
  · simp only [U₀, s₀, Matrix.of_apply, Fin.val_castLE, ↓reduceIte, star_one, Complex.sub_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, zero_mul, sub_zero, zero_add, reduceCtorEq] at h00
    exact hY₀ h00
  · intro i _ hi
    have hne : (i : ℕ) ≠ (s₀ : ℕ) := fun h ↦ hi (Fin.ext h)
    simp [U₀, hne]
  · intro hs
    exact absurd (Finset.mem_univ _) hs
  · intro t _ ht
    simp [ht]
  · intro hs
    exact absurd (Finset.mem_univ _) hs

end SubmatrixEquivalence

/-! ### 3. Recalls of Hua's Symmetric Linear Matrix Equation and Full-Column-Rank Corollary -/

section SymmetricEquationRecalls

/-- Existence of a rank-partitioned real singular value decomposition for any
`A : Matrix (Fin M) (Fin N) ℝ`. -/
theorem proposition_symm_eq_exists_blockSVD {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) :
    ∃ (eRow : Fin A.rank ⊕ Fin (M - A.rank) ≃ Fin M)
      (eCol : Fin A.rank ⊕ Fin (N - A.rank) ≃ Fin N)
      (U : Matrix (Fin M) (Fin M) ℝ) (d : Fin A.rank → ℝ) (V : Matrix (Fin N) (Fin N) ℝ),
      Matrix.IsBlockSVD eRow eCol A U d V := by
  obtain ⟨eRow, eCol, U, d, V, hSVD⟩ := Matrix.exists_isBlockSVD A
  revert eRow eCol hSVD
  rw [Fintype.card_fin, Fintype.card_fin]
  intro eRow eCol hSVD
  exact ⟨eRow, eCol, U, d, V, hSVD⟩

/-- Solvability criterion for the real symmetric linear matrix equation `A * X = C`: given a block
SVD of `A`, a symmetric solution `X` exists if and only if `A * Cᵀ = C * Aᵀ` and
`(colBlockRight eRow U)ᵀ * C = 0`. -/
theorem proposition_symm_eq_exists_iff {M N R : ℕ}
    {eRow : Fin R ⊕ Fin (M - R) ≃ Fin M} {eCol : Fin R ⊕ Fin (N - R) ≃ Fin N}
    {A C : Matrix (Fin M) (Fin N) ℝ} {U : Matrix (Fin M) (Fin M) ℝ} {d : Fin R → ℝ}
    {V : Matrix (Fin N) (Fin N) ℝ} (hSVD : Matrix.IsBlockSVD eRow eCol A U d V) :
    (∃ X : Matrix (Fin N) (Fin N) ℝ, X.IsSymm ∧ A * X = C) ↔
      A * Cᵀ = C * Aᵀ ∧ (Matrix.colBlockRight eRow U)ᵀ * C = 0 :=
  hSVD.exists_isSymm_mul_eq_iff C

/-- Complete parametrization of all symmetric solutions `X` to `A * X = C` under the compatibility
conditions `A * Cᵀ = C * Aᵀ` and `(colBlockRight eRow U)ᵀ * C = 0`, parameterized by an arbitrary
symmetric matrix `G : Matrix (Fin (N - R)) (Fin (N - R)) ℝ`. -/
theorem proposition_symm_eq_all_solutions {M N R : ℕ}
    {eRow : Fin R ⊕ Fin (M - R) ≃ Fin M} {eCol : Fin R ⊕ Fin (N - R) ≃ Fin N}
    {A C : Matrix (Fin M) (Fin N) ℝ} {U : Matrix (Fin M) (Fin M) ℝ} {d : Fin R → ℝ}
    {V : Matrix (Fin N) (Fin N) ℝ} (hSVD : Matrix.IsBlockSVD eRow eCol A U d V)
    (hAC : A * Cᵀ = C * Aᵀ) (hU₂ : (Matrix.colBlockRight eRow U)ᵀ * C = 0)
    (X : Matrix (Fin N) (Fin N) ℝ) :
    (X.IsSymm ∧ A * X = C) ↔
      ∃ G : Matrix (Fin (N - R)) (Fin (N - R)) ℝ, G.IsSymm ∧
        X = Matrix.colBlockLeft eCol V * Matrix.diagonal d⁻¹ * (Matrix.colBlockLeft eRow U)ᵀ * C +
          Matrix.colBlockRight eCol V * (Matrix.colBlockRight eCol V)ᵀ * Cᵀ *
            Matrix.colBlockLeft eRow U * Matrix.diagonal d⁻¹ * (Matrix.colBlockLeft eCol V)ᵀ +
          Matrix.colBlockRight eCol V * G * (Matrix.colBlockRight eCol V)ᵀ := by
  simpa only [Matrix.symmSolParam_def] using
    hSVD.isSymm_mul_eq_iff_exists_symmSolParam hAC hU₂ X

/-- Full-column-rank solvability criterion for `(N + 1) × N` real matrices: when `A.rank = N`,
`A * X = C` has a symmetric solution `X` if and only if `A * Cᵀ = C * Aᵀ`. -/
theorem corollary_symm_eq_exists_iff {N : ℕ}
    {A C : Matrix (Fin (N + 1)) (Fin N) ℝ} (hr : A.rank = N) :
    (∃ X : Matrix (Fin N) (Fin N) ℝ, X.IsSymm ∧ A * X = C) ↔ A * Cᵀ = C * Aᵀ :=
  Matrix.exists_isSymm_mul_eq_iff_of_rank_eq hr

/-- Full-column-rank uniqueness for `(N + 1) × N` real matrices: when `A.rank = N` and
`A * Cᵀ = C * Aᵀ`, there exists a unique symmetric matrix `X` solving `A * X = C`. -/
theorem corollary_symm_eq_unique {N : ℕ}
    {A C : Matrix (Fin (N + 1)) (Fin N) ℝ} (hr : A.rank = N) (hAC : A * Cᵀ = C * Aᵀ) :
    ∃! X : Matrix (Fin N) (Fin N) ℝ, X.IsSymm ∧ A * X = C :=
  Matrix.existsUnique_isSymm_mul_eq_of_rank_eq hr hAC

/-- Closed-form SVD formula for the symmetric solution of `A * X = C` when `A` is `(N + 1) × N`
of full column rank with column partition `Equiv.sumEmpty (Fin N) (Fin 0)`:
`X = V * diagonal d⁻¹ * (colBlockLeft eRow U)ᵀ * C`. -/
theorem corollary_symm_eq_formula {N : ℕ}
    {A C : Matrix (Fin (N + 1)) (Fin N) ℝ}
    {eRow : Fin N ⊕ Fin 1 ≃ Fin (N + 1)}
    {U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {d : Fin N → ℝ}
    {V : Matrix (Fin N) (Fin N) ℝ}
    (hSVD : Matrix.IsBlockSVD eRow (Equiv.sumEmpty (Fin N) (Fin 0)) A U d V)
    {X : Matrix (Fin N) (Fin N) ℝ} (hX : X.IsSymm) (hAX : A * X = C) :
    X = V * Matrix.diagonal d⁻¹ * (Matrix.colBlockLeft eRow U)ᵀ * C := by
  have hV₁ : Matrix.colBlockLeft (Equiv.sumEmpty (Fin N) (Fin 0)) V = V := by
    ext i j
    simp [Matrix.colBlockLeft_apply]
  rw [← hV₁]
  exact hSVD.eq_of_isSymm_mul_eq_of_isEmpty hX hAX

/-- Existence of a full-column-rank block SVD with trivial column partition
`Equiv.sumEmpty (Fin N) (Fin 0)` together with the closed-form unique symmetric solution
`V * diagonal d⁻¹ * (colBlockLeft eRow U)ᵀ * C` of `A * X = C` whenever `A.rank = N` and
`A * Cᵀ = C * Aᵀ`. -/
theorem corollary_symm_eq_exists_svd_formula {N : ℕ}
    {A C : Matrix (Fin (N + 1)) (Fin N) ℝ} (hr : A.rank = N) (hAC : A * Cᵀ = C * Aᵀ) :
    ∃ (eRow : Fin N ⊕ Fin 1 ≃ Fin (N + 1))
      (U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (d : Fin N → ℝ)
      (V : Matrix (Fin N) (Fin N) ℝ),
      Matrix.IsBlockSVD eRow (Equiv.sumEmpty (Fin N) (Fin 0)) A U d V ∧
      let X₀ : Matrix (Fin N) (Fin N) ℝ :=
        V * Matrix.diagonal d⁻¹ * (Matrix.colBlockLeft eRow U)ᵀ * C
      X₀.IsSymm ∧ A * X₀ = C ∧
        ∀ X : Matrix (Fin N) (Fin N) ℝ, X.IsSymm → A * X = C → X = X₀ := by
  obtain ⟨eRow₀, eCol₀, U, d₀, V₀, hSVD₀⟩ := Matrix.exists_isBlockSVD A
  have hM : Fintype.card (Fin (N + 1)) - A.rank = 1 := by simp [hr]
  have hN : Fintype.card (Fin N) - A.rank = 0 := by simp [hr]
  let eR : Fin N ≃ Fin A.rank := finCongr hr.symm
  let eRow : Fin N ⊕ Fin 1 ≃ Fin (N + 1) :=
    (Equiv.sumCongr eR (finCongr hM.symm)).trans eRow₀
  let eCol₁ : Fin N ⊕ Fin 0 ≃ Fin N :=
    (Equiv.sumCongr eR (finCongr hN.symm)).trans eCol₀
  let p : Fin N ≃ Fin N := (Equiv.sumEmpty (Fin N) (Fin 0)).symm.trans eCol₁
  let d : Fin N → ℝ := d₀ ∘ eR
  let V : Matrix (Fin N) (Fin N) ℝ := V₀.submatrix id p
  have hV_orth : V ∈ Matrix.orthogonalGroup (Fin N) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i k
    have hik := congrFun (congrFun hSVD₀.mul_transpose_right i) k
    simp only [V, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq] at hik ⊢
    rw [Equiv.sum_comp p (fun j ↦ V₀ i j * V₀ k j)]
    exact hik
  have hSVD : Matrix.IsBlockSVD eRow (Equiv.sumEmpty (Fin N) (Fin 0)) A U d V := by
    refine ⟨hSVD₀.mem_orthogonalGroup_left, hV_orth, fun i ↦ hSVD₀.pos (eR i), ?_⟩
    rw [hSVD₀.eq_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    congr 1
    ext i k
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.transpose_apply, V, id_eq]
    rw [← Equiv.sum_comp p
      (fun j ↦ Matrix.fromBlocks (Matrix.diagonal d₀) 0 0 0 (eRow₀.symm i) (eCol₀.symm j) *
        V₀ k j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hp : eCol₀.symm (p j) = Sum.inl (eR j) := by
      simp [p, eCol₁]
    rw [hp]
    have hrow : eRow.symm i = (Equiv.sumCongr eR.symm (finCongr hM)) (eRow₀.symm i) := by
      simp [eRow]
    rw [hrow]
    rcases eRow₀.symm i with a | b
    · simp only [Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumEmpty_symm_apply,
        Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply, d, Function.comp_apply]
      have hiff : eR.symm a = j ↔ a = eR j := eR.symm_apply_eq
      by_cases h : a = eR j
      · simp [h]
      · simp [h, mt hiff.mp h]
    · simp
  obtain ⟨X₁, ⟨hX₁, hAX₁⟩, _⟩ := hSVD.existsUnique_isSymm_mul_eq_of_isEmpty hAC
  have hX₁_eq : X₁ = V * Matrix.diagonal d⁻¹ * (Matrix.colBlockLeft eRow U)ᵀ * C :=
    corollary_symm_eq_formula hSVD hX₁ hAX₁
  refine ⟨eRow, U, d, V, hSVD, ?_, ?_, fun X hX hAX ↦ corollary_symm_eq_formula hSVD hX hAX⟩
  · simpa only [← hX₁_eq] using hX₁
  · simpa only [← hX₁_eq] using hAX₁

end SymmetricEquationRecalls

end Papers.arxiv_2506_15052

end
