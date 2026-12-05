module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Deplano, Sergio Grammatico, Mauro
   Franceschelli, "Non-Euclidean Enriched Contraction Theory for Monotone Operators and Monotone
   Dynamical Systems", arXiv:2506.17990 (v1), https://arxiv.org/abs/2506.17990v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Sequences

/-!
# Symmetric Positive Definite Square Roots and Spectral Subspace Decay

This module provides positive definite matrix square roots and exponential decay bounds on the
strictly contractive generalized eigenspaces of complexified real matrices, supporting the
discrete-time Lyapunov/Gram construction for Section 3.B of Deplano,
Grammatico, and Franceschelli, *Non-Euclidean Enriched Contraction Theory for Monotone Operators and
Monotone Dynamical Systems* (`arXiv:2506.17990v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `exists_posDef_sq_eq`: positive definite square root $P \succ 0$ with $P^2 = G$ for any real
  symmetric positive definite matrix $G \succ 0$.
- `end_mem_maxGenEigenspace_apply`, `end_mem_biSup_maxGenEigenspace_apply`: invariance of
  generalized eigenspaces and finite suprema thereof under a linear endomorphism.
- `end_sub_smul_pow_eq_matrix`: evaluation of $(f - \mu I)^k$ for `Matrix.mulVecLin B_ℂ`.
- `genEigenvector_decay_of_norm_lt_one`, `subspace_strict_decay`: uniform exponential decay
  $\|B_{\mathbb{C}}^k \boldsymbol{u}\| \le C r^k \|\boldsymbol{u}\|$ ($r < 1$) on the sum of
  generalized eigenspaces with $|\mu| < 1$.

## Source correspondence

- Section 3.B: `exists_posDef_sq_eq`,
  `genEigenvector_decay_of_norm_lt_one`, `subspace_strict_decay`
-/

public section

noncomputable section

open Filter Matrix Metric Set
open scoped Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2506_17990

/-- Positive square root of a symmetric positive definite real matrix $G \succ 0$ via its
spectral decomposition. -/
theorem exists_posDef_sq_eq {n : Type*} [Fintype n] [DecidableEq n]
    {G : Matrix n n ℝ} (hG : G.PosDef) :
    ∃ P : Matrix n n ℝ, P.PosDef ∧ P ^ 2 = G := by
  let U : Matrix n n ℝ := (hG.1.eigenvectorUnitary : Matrix n n ℝ)
  let d : n → ℝ := fun i ↦ Real.sqrt (hG.1.eigenvalues i)
  let P : Matrix n n ℝ := U * Matrix.diagonal d * star U
  have hd_pos : ∀ i, 0 < d i := fun i ↦ Real.sqrt_pos.mpr (hG.eigenvalues_pos i)
  have hUU_left : star U * U = 1 := Unitary.coe_star_mul_self hG.1.eigenvectorUnitary
  have hUU_right : U * star U = 1 := Unitary.coe_mul_star_self hG.1.eigenvectorUnitary
  have hP_herm : P.IsHermitian := by
    ext i j
    simp [P, Matrix.mul_apply, Matrix.diagonal_apply, mul_comm, mul_left_comm, mul_assoc]
  have hP_posDef : P.PosDef := by
    refine ⟨hP_herm, fun x hx ↦ ?_⟩
    have hx_fn : (x : n → ℝ) ≠ 0 := fun h0 ↦ hx (Finsupp.ext fun i ↦ congr_fun h0 i)
    let y : n → ℝ := star U *ᵥ (x : n → ℝ)
    have hy_ne : y ≠ 0 := by
      intro hy0
      apply hx_fn
      calc
        (x : n → ℝ) = (1 : Matrix n n ℝ) *ᵥ (x : n → ℝ) := (Matrix.one_mulVec _).symm
        _ = (U * star U) *ᵥ (x : n → ℝ) := by rw [hUU_right]
        _ = U *ᵥ y := by rw [← Matrix.mulVec_mulVec]
        _ = 0 := by rw [hy0, Matrix.mulVec_zero]
    have h_sum1 : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * P i j * xj) =
        (x : n → ℝ) ⬝ᵥ (P *ᵥ (x : n → ℝ)) := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h_sum1]
    have h_quad : (x : n → ℝ) ⬝ᵥ (P *ᵥ (x : n → ℝ)) = ∑ i : n, d i * y i ^ 2 := by
      have h_vec : (x : n → ℝ) ᵥ* U = y := by
        ext j
        simp [y, Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
      have h_step : (x : n → ℝ) ⬝ᵥ (P *ᵥ (x : n → ℝ)) =
          y ⬝ᵥ (Matrix.diagonal d *ᵥ y) := by
        dsimp [P, y]
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, h_vec]
      rw [h_step, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Matrix.mulVec, Matrix.diagonal_apply, dotProduct, sq]
      ring
    rw [h_quad]
    obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hy_ne
    exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hd_pos i).le (sq_nonneg _))
      ⟨i0, Finset.mem_univ i0, mul_pos (hd_pos i0) (sq_pos_of_ne_zero hi0)⟩
  have hP_sq : P ^ 2 = G := by
    have hdiag : Matrix.diagonal d * Matrix.diagonal d =
        Matrix.diagonal (RCLike.ofReal ∘ hG.1.eigenvalues) := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [d, Real.mul_self_sqrt (hG.eigenvalues_pos i).le]
      · simp [hij]
    calc
      P ^ 2 = P * P := sq P
      _ = (U * Matrix.diagonal d) * (star U * U) * Matrix.diagonal d * star U := by
        dsimp [P]; simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal d * Matrix.diagonal d) * star U := by
        rw [hUU_left, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = G := by
        rw [hdiag]; exact hG.1.spectral_theorem.symm
  exact ⟨P, hP_posDef, hP_sq⟩

/-- Every generalized eigenspace `f.maxGenEigenspace μ` is `f`-invariant. -/
theorem end_mem_maxGenEigenspace_apply {𝕜 E : Type*} [Field 𝕜] [AddCommGroup E]
    [Module 𝕜 E] (f : Module.End 𝕜 E) {μ : 𝕜} {w : E}
    (hw : w ∈ f.maxGenEigenspace μ) : f w ∈ f.maxGenEigenspace μ := by
  rw [Module.End.mem_maxGenEigenspace] at hw ⊢
  obtain ⟨m, hm⟩ := hw
  refine ⟨m, ?_⟩
  have hcomm : Commute f ((f - μ • 1) ^ m) :=
    ((Commute.refl f).sub_right ((Commute.one_right f).smul_right μ)).pow_right m
  rw [← mul_apply_eq_comp, hcomm.symm.eq, mul_apply_eq_comp, hm, map_zero]

/-- Any finite supremum of generalized eigenspaces is `f`-invariant. -/
theorem end_mem_biSup_maxGenEigenspace_apply {𝕜 E : Type*} [Field 𝕜]
    [AddCommGroup E] [Module 𝕜 E] (f : Module.End 𝕜 E) (s : Finset 𝕜) {w : E}
    (hw : w ∈ ⨆ μ ∈ (s : Set 𝕜), f.maxGenEigenspace μ) :
    f w ∈ ⨆ μ ∈ (s : Set 𝕜), f.maxGenEigenspace μ := by
  classical
  have hsup_eq : (⨆ μ ∈ (s : Set 𝕜), f.maxGenEigenspace μ) = s.sup f.maxGenEigenspace :=
    (Finset.sup_eq_iSup s f.maxGenEigenspace).symm
  rw [hsup_eq] at hw ⊢
  clear hsup_eq
  induction s using Finset.induction_on generalizing w with
  | empty => simp at hw; simp [hw]
  | insert μ s _ ih =>
    rw [Finset.sup_insert, Submodule.mem_sup] at hw ⊢
    obtain ⟨y, hy, z, hz, rfl⟩ := hw
    exact ⟨f y, end_mem_maxGenEigenspace_apply f hy, f z, ih hz, (map_add f y z).symm⟩

/-- Power evaluation `(Matrix.mulVecLin B_ℂ - μ • 1) ^ k` equals matrix multiplication by
`(B_ℂ - μ • 1) ^ k`. -/
theorem end_sub_smul_pow_eq_matrix {n : ℕ} (B_ℂ : Matrix (Fin n) (Fin n) ℂ)
    (μ : ℂ) (k : ℕ) (w : Fin n → ℂ) :
    ((Matrix.mulVecLin B_ℂ - μ • 1) ^ k) w =
      ((B_ℂ - μ • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ k) *ᵥ w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec]
    change (B_ℂ * (B_ℂ - μ • 1) ^ k) *ᵥ w - μ • ((B_ℂ - μ • 1) ^ k *ᵥ w) =
      ((B_ℂ - μ • 1) ^ (k + 1)) *ᵥ w
    rw [pow_succ', ← Matrix.smul_mulVec, ← Matrix.sub_mulVec, sub_mul, smul_mul, one_mul]

/-- A generalized eigenvector for an eigenvalue $\mu$ with $|\mu| < 1$ decays exponentially at some
rate $r \in [0, 1)$. -/
theorem genEigenvector_decay_of_norm_lt_one {n : ℕ} (B_ℂ : Matrix (Fin n) (Fin n) ℂ)
    {μ : ℂ} (hμ_lt : ‖μ‖ < 1) {w : Fin n → ℂ}
    (hw : w ∈ Module.End.maxGenEigenspace (Matrix.mulVecLin B_ℂ) μ) :
    ∃ C_w > 0, ∃ r ∈ Set.Ico (0 : ℝ) 1, ∀ k : ℕ, ‖(B_ℂ ^ k) *ᵥ w‖ ≤ C_w * r ^ k := by
  by_cases hw0 : w = 0
  · subst hw0; refine ⟨1, zero_lt_one, 0, ⟨le_refl 0, zero_lt_one⟩, fun k ↦ by simp⟩
  · rw [Module.End.mem_maxGenEigenspace] at hw
    obtain ⟨m, hm⟩ := hw
    set r : ℝ := (‖μ‖ + 1) / 2
    have hr_pos : 0 < r := by dsimp [r]; linarith [norm_nonneg μ]
    have hr_lt : r < 1 := by dsimp [r]; linarith
    have hμr_lt : ‖μ‖ / r < 1 := (div_lt_one hr_pos).mpr (by dsimp [r]; linarith)
    let N : Matrix (Fin n) (Fin n) ℂ := B_ℂ - μ • (1 : Matrix (Fin n) (Fin n) ℂ)
    have hNm : (N ^ m) *ᵥ w = 0 := by
      simpa [N, end_sub_smul_pow_eq_matrix B_ℂ μ m w] using hm
    have hN_ge : ∀ j ≥ m, (N ^ j) *ᵥ w = 0 := by
      intro j hj
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
      rw [add_comm, pow_add, ← Matrix.mulVec_mulVec, hNm, Matrix.mulVec_zero]
    have hcomm : Commute N (μ • (1 : Matrix (Fin n) (Fin n) ℂ)) :=
      (Commute.one_right N).smul_right μ
    have h_binom : ∀ k : ℕ, (B_ℂ ^ k) *ᵥ w =
        ∑ j ∈ Finset.range m, ((k.choose j : ℂ) * μ ^ (k - j)) • ((N ^ j) *ᵥ w) := by
      intro k
      have hB_eq : B_ℂ = N + μ • (1 : Matrix (Fin n) (Fin n) ℂ) := by dsimp [N]; abel
      rw [hB_eq, hcomm.add_pow, Matrix.sum_mulVec]
      have hsplit : ∀ j ∈ Finset.range (k + 1),
          ((N ^ j * (μ • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ (k - j)) *
            (k.choose j : Matrix (Fin n) (Fin n) ℂ)) *ᵥ w =
            ((k.choose j : ℂ) * μ ^ (k - j)) • ((N ^ j) *ᵥ w) := by
        intro j _
        have hnat : (k.choose j : Matrix (Fin n) (Fin n) ℂ) *ᵥ w = (k.choose j : ℂ) • w := by
          ext i; simp [Matrix.mulVec, dotProduct, Matrix.natCast_apply]
        calc
          ((N ^ j * (μ • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ (k - j)) *
              (k.choose j : Matrix (Fin n) (Fin n) ℂ)) *ᵥ w
            = ((μ ^ (k - j) • N ^ j) * (k.choose j : Matrix (Fin n) (Fin n) ℂ)) *ᵥ w := by
                rw [smul_pow, one_pow, Matrix.mul_smul, Matrix.mul_one]
          _ = (μ ^ (k - j) • (N ^ j * (k.choose j : Matrix (Fin n) (Fin n) ℂ))) *ᵥ w := by
                rw [Matrix.smul_mul]
          _ = μ ^ (k - j) • ((N ^ j) *ᵥ ((k.choose j : Matrix (Fin n) (Fin n) ℂ) *ᵥ w)) := by
                rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
          _ = ((k.choose j : ℂ) * μ ^ (k - j)) • ((N ^ j) *ᵥ w) := by
                rw [hnat, Matrix.mulVec_smul, smul_smul, mul_comm]
      rw [Finset.sum_congr rfl hsplit]
      by_cases hkm : k + 1 ≤ m
      · refine Finset.sum_subset (Finset.range_mono hkm) fun j _ hj_not ↦ ?_
        have hk_lt : k < j := by rw [Finset.mem_range, not_lt] at hj_not; omega
        simp [Nat.choose_eq_zero_of_lt hk_lt]
      · push Not at hkm
        symm
        refine Finset.sum_subset (Finset.range_mono hkm.le) fun j _ hj_not ↦ ?_
        rw [Finset.mem_range, not_lt] at hj_not
        rw [hN_ge j hj_not, smul_zero]
    have h_each_j : ∀ j ∈ Finset.range m, ∃ M_j > 0, ∀ k : ℕ,
        (k.choose j : ℝ) * ‖μ‖ ^ (k - j) * ‖(N ^ j) *ᵥ w‖ ≤ M_j * r ^ k := by
      intro j _
      have h_shift : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ j * (‖μ‖ / r) ^ (k - j)) atTop (nhds 0) := by
        rw [← tendsto_add_atTop_iff_nat j]
        have h_expand : ∀ d : ℕ, (((d + j : ℕ) : ℝ) ^ j * (‖μ‖ / r) ^ (d + j - j)) =
            ∑ i ∈ Finset.range (j + 1),
              ((j.choose i : ℝ) * (j : ℝ) ^ (j - i)) * ((d : ℝ) ^ i * (‖μ‖ / r) ^ d) := by
          intro d
          rw [Nat.add_sub_cancel, Nat.cast_add, add_pow, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        simp_rw [h_expand]
        have h_sum_zero : ∀ s : Finset ℕ,
            Tendsto (fun d : ℕ ↦ ∑ i ∈ s,
              ((j.choose i : ℝ) * (j : ℝ) ^ (j - i)) * ((d : ℝ) ^ i * (‖μ‖ / r) ^ d))
              atTop (nhds 0) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert i s hi ih =>
            simp_rw [Finset.sum_insert hi]
            rw [← zero_add (0 : ℝ)]
            refine Tendsto.add ?_ ih
            have h_i := tendsto_pow_const_mul_const_pow_of_lt_one i
              (div_nonneg (norm_nonneg μ) hr_pos.le) hμr_lt
            simpa using h_i.const_mul ((j.choose i : ℝ) * (j : ℝ) ^ (j - i))
        exact h_sum_zero (Finset.range (j + 1))
      have h2 : Tendsto (fun k : ℕ ↦ (k.choose j : ℝ) * (‖μ‖ / r) ^ (k - j)) atTop (nhds 0) := by
        refine squeeze_zero (fun k ↦ by positivity) (fun k ↦ ?_) h_shift
        by_cases hjk : j ≤ k
        · have h_choose : (k.choose j : ℝ) ≤ (k : ℝ) ^ j := by
            exact_mod_cast Nat.choose_le_pow k j
          exact mul_le_mul_of_nonneg_right h_choose (by positivity)
        · have hk_lt : k < j := by omega
          simp only [Nat.choose_eq_zero_of_lt hk_lt, Nat.cast_zero, zero_mul]
          positivity
      obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp h2) 1 zero_lt_one
      let B0 : ℝ := (Finset.range (K + 1)).sup' Finset.nonempty_range_add_one
        fun k ↦ (k.choose j : ℝ) * (‖μ‖ / r) ^ (k - j)
      let M0 : ℝ := max B0 1
      refine ⟨M0 * r⁻¹ ^ j * ‖(N ^ j) *ᵥ w‖ + 1, by positivity, fun k ↦ ?_⟩
      by_cases hjk : j ≤ k
      · have hratio : (k.choose j : ℝ) * (‖μ‖ / r) ^ (k - j) ≤ M0 := by
          by_cases hkK : k ≤ K
          · exact (Finset.le_sup' (fun k ↦ (k.choose j : ℝ) * (‖μ‖ / r) ^ (k - j))
              (Finset.mem_range.mpr (by omega))).trans (le_max_left B0 1)
          · have hlt := hK k (by omega)
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
            exact hlt.le.trans (le_max_right B0 1)
        have h_alg : (k.choose j : ℝ) * ‖μ‖ ^ (k - j) * ‖(N ^ j) *ᵥ w‖ =
            ((k.choose j : ℝ) * (‖μ‖ / r) ^ (k - j)) * r⁻¹ ^ j * ‖(N ^ j) *ᵥ w‖ * r ^ k := by
          have hexp : k - j + j = k := Nat.sub_add_cancel hjk
          have hr_cancel : (‖μ‖ / r) ^ (k - j) * r⁻¹ ^ j * r ^ k = ‖μ‖ ^ (k - j) := by
            calc
              (‖μ‖ / r) ^ (k - j) * r⁻¹ ^ j * r ^ k
                = (‖μ‖ / r) ^ (k - j) * r⁻¹ ^ j * (r ^ (k - j) * r ^ j) := by
                    rw [← pow_add, hexp]
              _ = ((‖μ‖ / r) * r) ^ (k - j) * (r⁻¹ * r) ^ j := by
                    rw [mul_pow, mul_pow]; ring
              _ = ‖μ‖ ^ (k - j) := by
                    rw [div_mul_cancel₀ _ hr_pos.ne', inv_mul_cancel₀ hr_pos.ne', one_pow, mul_one]
          calc
            (k.choose j : ℝ) * ‖μ‖ ^ (k - j) * ‖(N ^ j) *ᵥ w‖
              = (k.choose j : ℝ) * ((‖μ‖ / r) ^ (k - j) * r⁻¹ ^ j * r ^ k) * ‖(N ^ j) *ᵥ w‖ := by
                  rw [hr_cancel]
            _ = ((k.choose j : ℝ) * (‖μ‖ / r) ^ (k - j)) * r⁻¹ ^ j * ‖(N ^ j) *ᵥ w‖ * r ^ k := by
                  ring
        rw [h_alg]
        have hle1 : ((k.choose j : ℝ) * (‖μ‖ / r) ^ (k - j)) * r⁻¹ ^ j * ‖(N ^ j) *ᵥ w‖ ≤
            M0 * r⁻¹ ^ j * ‖(N ^ j) *ᵥ w‖ + 1 := by
          have := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hratio (pow_nonneg (inv_nonneg.mpr hr_pos.le) j))
            (norm_nonneg ((N ^ j) *ᵥ w))
          linarith
        exact mul_le_mul_of_nonneg_right hle1 (pow_nonneg hr_pos.le k)
      · have hk_lt : k < j := by omega
        simp only [Nat.choose_eq_zero_of_lt hk_lt, Nat.cast_zero, zero_mul]
        positivity
    choose M_j hM_j_pos hM_j_le using h_each_j
    refine ⟨(∑ x ∈ (Finset.range m).attach, M_j x.1 x.2) + 1, by
      have : 0 ≤ ∑ x ∈ (Finset.range m).attach, M_j x.1 x.2 :=
        Finset.sum_nonneg fun x _ ↦ (hM_j_pos x.1 x.2).le
      linarith, r, ⟨hr_pos.le, hr_lt⟩, fun k ↦ ?_⟩
    rw [h_binom k]
    calc
      ‖∑ j ∈ Finset.range m, ((k.choose j : ℂ) * μ ^ (k - j)) • ((N ^ j) *ᵥ w)‖
        ≤ ∑ j ∈ Finset.range m,
            ‖((k.choose j : ℂ) * μ ^ (k - j)) • ((N ^ j) *ᵥ w)‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.range m, (k.choose j : ℝ) * ‖μ‖ ^ (k - j) * ‖(N ^ j) *ᵥ w‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_smul, norm_mul, RCLike.norm_natCast, norm_pow, mul_assoc]
      _ = ∑ x ∈ (Finset.range m).attach,
            (k.choose x.1 : ℝ) * ‖μ‖ ^ (k - x.1) * ‖(N ^ x.1) *ᵥ w‖ :=
          (Finset.sum_attach (Finset.range m) _).symm
      _ ≤ ∑ x ∈ (Finset.range m).attach, M_j x.1 x.2 * r ^ k :=
          Finset.sum_le_sum fun x _ ↦ hM_j_le x.1 x.2 k
      _ = (∑ x ∈ (Finset.range m).attach, M_j x.1 x.2) * r ^ k := by rw [← Finset.sum_mul]
      _ ≤ ((∑ x ∈ (Finset.range m).attach, M_j x.1 x.2) + 1) * r ^ k :=
          mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hr_pos.le k)

/-- Uniform exponential decay on the supremum of generalized eigenspaces corresponding to a finite
set of eigenvalues strictly inside the unit disk. -/
theorem subspace_strict_decay {n : ℕ} (B_ℂ : Matrix (Fin n) (Fin n) ℂ)
    (s_strict : Finset ℂ) (hs_lt : ∀ μ ∈ s_strict, ‖μ‖ < 1) :
    let U_strict : Submodule ℂ (Fin n → ℂ) :=
      ⨆ μ ∈ (s_strict : Set ℂ), Module.End.maxGenEigenspace (Matrix.mulVecLin B_ℂ) μ
    ∃ C_s > 0, ∃ r ∈ Set.Ico (0 : ℝ) 1,
      ∀ (u : U_strict) (k : ℕ),
        ‖(B_ℂ ^ k) *ᵥ (u : Fin n → ℂ)‖ ≤ C_s * r ^ k * ‖(u : Fin n → ℂ)‖ := by
  intro U_strict
  let f : Module.End ℂ (Fin n → ℂ) := Matrix.mulVecLin B_ℂ
  let b_s := Module.finBasis ℂ U_strict
  have h_basis_decay : ∀ idx : Fin (Module.finrank ℂ U_strict),
      ∃ C_b > 0, ∃ r_b ∈ Set.Ico (0 : ℝ) 1,
        ∀ k : ℕ, ‖(B_ℂ ^ k) *ᵥ (b_s idx : Fin n → ℂ)‖ ≤ C_b * r_b ^ k := by
    intro idx
    have hmem : (b_s idx : Fin n → ℂ) ∈ U_strict := (b_s idx).2
    dsimp only [U_strict] at hmem
    rw [Submodule.mem_iSup_iff_exists_finset] at hmem
    obtain ⟨s', hs'⟩ := hmem
    rw [Submodule.mem_iSup_iff_exists_dfinsupp'] at hs'
    obtain ⟨g, hg_sum⟩ := hs'
    have h_each : ∀ μ ∈ s', ∃ C_μ > 0, ∃ r_μ ∈ Set.Ico (0 : ℝ) 1,
        ∀ k : ℕ, ‖(B_ℂ ^ k) *ᵥ (g μ : Fin n → ℂ)‖ ≤ C_μ * r_μ ^ k := by
      intro μ hμ_s'
      have hmem2 : (g μ : Fin n → ℂ) ∈
          ⨆ (_ : μ ∈ (s_strict : Set ℂ)),
            Module.End.maxGenEigenspace (Matrix.mulVecLin B_ℂ) μ := by
        simpa [hμ_s'] using (g μ).2
      by_cases hμ_strict : μ ∈ (s_strict : Set ℂ)
      · have hmem3 : (g μ : Fin n → ℂ) ∈
            Module.End.maxGenEigenspace (Matrix.mulVecLin B_ℂ) μ := by
          simpa [hμ_strict] using hmem2
        exact genEigenvector_decay_of_norm_lt_one B_ℂ (hs_lt μ hμ_strict) hmem3
      · have hmem3 : (g μ : Fin n → ℂ) = 0 := by
          simpa [hμ_strict] using hmem2
        refine ⟨1, zero_lt_one, 0, ⟨le_refl 0, zero_lt_one⟩, fun k ↦ ?_⟩
        simp [hmem3]
    choose C_μ hC_μ_pos r_μ hr_μ_mem hC_μ_le using h_each
    have h_comb_s : ∃ C_s > 0, ∃ r_s ∈ Set.Ico (0 : ℝ) 1,
        ∀ k : ℕ, ∑ x ∈ s'.attach, C_μ x.1 x.2 * r_μ x.1 x.2 ^ k ≤ C_s * r_s ^ k := by
      by_cases hne : s'.attach.Nonempty
      · let r_s : ℝ := s'.attach.sup' hne (fun x ↦ r_μ x.1 x.2)
        have hr_s_nonneg : 0 ≤ r_s := by
          obtain ⟨x, hx⟩ := hne
          exact (hr_μ_mem x.1 x.2).1.trans (Finset.le_sup' (fun x ↦ r_μ x.1 x.2) hx)
        have hr_s_lt : r_s < 1 :=
          (Finset.sup'_lt_iff hne).mpr fun x _ ↦ (hr_μ_mem x.1 x.2).2
        refine ⟨(∑ x ∈ s'.attach, C_μ x.1 x.2) + 1, by
          have : 0 ≤ ∑ x ∈ s'.attach, C_μ x.1 x.2 :=
            Finset.sum_nonneg fun x _ ↦ (hC_μ_pos x.1 x.2).le
          linarith, r_s, ⟨hr_s_nonneg, hr_s_lt⟩, fun k ↦ ?_⟩
        calc
          ∑ x ∈ s'.attach, C_μ x.1 x.2 * r_μ x.1 x.2 ^ k
            ≤ ∑ x ∈ s'.attach, C_μ x.1 x.2 * r_s ^ k := by
                refine Finset.sum_le_sum fun x hx ↦ ?_
                exact mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (hr_μ_mem x.1 x.2).1
                    (Finset.le_sup' (fun x ↦ r_μ x.1 x.2) hx) k)
                  (hC_μ_pos x.1 x.2).le
          _ = (∑ x ∈ s'.attach, C_μ x.1 x.2) * r_s ^ k := by rw [← Finset.sum_mul]
          _ ≤ ((∑ x ∈ s'.attach, C_μ x.1 x.2) + 1) * r_s ^ k :=
                mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hr_s_nonneg k)
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        refine ⟨1, zero_lt_one, 0, ⟨le_refl 0, zero_lt_one⟩, fun k ↦ ?_⟩
        simp only [hne, Finset.sum_empty, one_mul]; positivity
    obtain ⟨C_s, hC_s_pos, r_s, hr_s_mem, hC_s_le⟩ := h_comb_s
    refine ⟨C_s, hC_s_pos, r_s, hr_s_mem, fun k ↦ ?_⟩
    rw [← hg_sum, DFinsupp.sum, Matrix.mulVec_sum]
    calc
      ‖∑ x ∈ g.support, (B_ℂ ^ k) *ᵥ (g x : Fin n → ℂ)‖
        ≤ ∑ x ∈ g.support, ‖(B_ℂ ^ k) *ᵥ (g x : Fin n → ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ x ∈ s', ‖(B_ℂ ^ k) *ᵥ (g x : Fin n → ℂ)‖ := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ ?_)
              fun _ _ _ ↦ norm_nonneg _
            by_contra hnot
            have hzero : g x = 0 := by
              have hm := (g x).2
              simp only [hnot, iSup_of_empty, Submodule.mem_bot] at hm
              exact Subtype.ext hm
            exact DFinsupp.mem_support_iff.mp hx hzero
      _ = ∑ x ∈ s'.attach, ‖(B_ℂ ^ k) *ᵥ (g x.1 : Fin n → ℂ)‖ :=
          (Finset.sum_attach s' _).symm
      _ ≤ ∑ x ∈ s'.attach, C_μ x.1 x.2 * r_μ x.1 x.2 ^ k :=
          Finset.sum_le_sum fun x _ ↦ hC_μ_le x.1 x.2 k
      _ ≤ C_s * r_s ^ k := hC_s_le k
  choose C_b hC_b_pos r_b hr_b_mem hC_b_le using h_basis_decay
  have h_comb_all : ∃ C_all > 0, ∃ r_all ∈ Set.Ico (0 : ℝ) 1,
      ∀ k : ℕ, ∑ idx : Fin (Module.finrank ℂ U_strict), C_b idx * r_b idx ^ k ≤
        C_all * r_all ^ k := by
    by_cases hne : (Finset.univ : Finset (Fin (Module.finrank ℂ U_strict))).Nonempty
    · let r_all : ℝ := Finset.univ.sup' hne r_b
      have hr_all_nonneg : 0 ≤ r_all := by
        obtain ⟨idx, hx⟩ := hne
        exact (hr_b_mem idx).1.trans (Finset.le_sup' r_b hx)
      have hr_all_lt : r_all < 1 :=
        (Finset.sup'_lt_iff hne).mpr fun idx _ ↦ (hr_b_mem idx).2
      refine ⟨(∑ idx, C_b idx) + 1, by
        have : 0 ≤ ∑ idx, C_b idx := Finset.sum_nonneg fun idx _ ↦ (hC_b_pos idx).le
        linarith, r_all, ⟨hr_all_nonneg, hr_all_lt⟩, fun k ↦ ?_⟩
      calc
        ∑ idx, C_b idx * r_b idx ^ k
          ≤ ∑ idx, C_b idx * r_all ^ k := by
              refine Finset.sum_le_sum fun idx _ ↦ ?_
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (hr_b_mem idx).1
                  (Finset.le_sup' r_b (Finset.mem_univ idx)) k)
                (hC_b_pos idx).le
        _ = (∑ idx, C_b idx) * r_all ^ k := by rw [← Finset.sum_mul]
        _ ≤ ((∑ idx, C_b idx) + 1) * r_all ^ k :=
              mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hr_all_nonneg k)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, zero_lt_one, 0, ⟨le_refl 0, zero_lt_one⟩, fun k ↦ ?_⟩
      simp only [hne, Finset.sum_empty, one_mul]; positivity
  obtain ⟨C_all, hC_all_pos, r_all, hr_all_mem, hC_all_le⟩ := h_comb_all
  let reprCLM : U_strict →L[ℂ] (Fin (Module.finrank ℂ U_strict) → ℂ) :=
    b_s.equivFun.toLinearMap.toContinuousLinearMap
  refine ⟨(‖reprCLM‖ + 1) * C_all, by positivity, r_all, hr_all_mem, fun u k ↦ ?_⟩
  have hu_exp : (u : Fin n → ℂ) = ∑ idx, (b_s.repr u idx) • (b_s idx : Fin n → ℂ) := by
    have h1 := congr_arg Subtype.val (b_s.sum_repr u)
    rw [Submodule.coe_sum] at h1
    exact h1.symm
  calc
    ‖(B_ℂ ^ k) *ᵥ (u : Fin n → ℂ)‖
      = ‖∑ idx, (b_s.repr u idx) • ((B_ℂ ^ k) *ᵥ (b_s idx : Fin n → ℂ))‖ := by
          conv_lhs => rw [hu_exp, Matrix.mulVec_sum]
          simp_rw [Matrix.mulVec_smul]
    _ ≤ ∑ idx, ‖(b_s.repr u idx) • ((B_ℂ ^ k) *ᵥ (b_s idx : Fin n → ℂ))‖ := norm_sum_le _ _
    _ = ∑ idx, ‖b_s.repr u idx‖ * ‖(B_ℂ ^ k) *ᵥ (b_s idx : Fin n → ℂ)‖ := by
          simp only [norm_smul]
    _ ≤ ∑ idx, (‖reprCLM‖ * ‖u‖) * (C_b idx * r_b idx ^ k) := by
          refine Finset.sum_le_sum fun idx _ ↦ ?_
          have h1 : ‖b_s.repr u idx‖ ≤ ‖reprCLM‖ * ‖u‖ := by
            rw [← b_s.equivFun_apply]
            exact (norm_le_pi_norm (reprCLM u) idx).trans (reprCLM.le_opNorm u)
          exact mul_le_mul h1 (hC_b_le idx k) (norm_nonneg _) (by positivity)
    _ = (‖reprCLM‖ * ‖u‖) * ∑ idx, C_b idx * r_b idx ^ k := by rw [← Finset.mul_sum]
    _ ≤ (‖reprCLM‖ * ‖u‖) * (C_all * r_all ^ k) :=
          mul_le_mul_of_nonneg_left (hC_all_le k) (by positivity)
    _ ≤ ((‖reprCLM‖ + 1) * C_all) * r_all ^ k * ‖(u : Fin n → ℂ)‖ := by
          have hr_nn : 0 ≤ r_all := hr_all_mem.1
          have h1 : ‖reprCLM‖ * C_all ≤ (‖reprCLM‖ + 1) * C_all := by
            nlinarith [norm_nonneg reprCLM]
          have hu_norm : ‖u‖ = ‖(u : Fin n → ℂ)‖ := rfl
          calc
            (‖reprCLM‖ * ‖u‖) * (C_all * r_all ^ k)
              = (‖reprCLM‖ * C_all) * r_all ^ k * ‖(u : Fin n → ℂ)‖ := by rw [hu_norm]; ring
            _ ≤ ((‖reprCLM‖ + 1) * C_all) * r_all ^ k * ‖(u : Fin n → ℂ)‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right h1 (pow_nonneg hr_nn k)) (norm_nonneg _)

end Papers.arxiv_2506_17990
