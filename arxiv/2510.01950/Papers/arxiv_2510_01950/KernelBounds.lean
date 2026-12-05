module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaiyuan Cui, Fuzhou Gong, "The log-Sobolev
   inequality and correlation functions for the renormalization of 1D Ising model",
   arXiv:2510.01950, https://arxiv.org/abs/2510.01950. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01950.KernelAsymptotics
public import PaperLib.Probability.LogSobolev.HolleyStroock

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.SpecialFunctions.Gaussian.LatticeSum

/-!
# Gershgorin Matrix Bounds and Sharp Off-Diagonal Kernel Estimates

Formalizes the sharp Gershgorin lower bound and sharp off-diagonal
covariance bound (L1270–1271) of Kaiyuan Cui and Fuzhou Gong (`arXiv:2510.01950v1`), together
with the Case-1 disproof of the erroneous `∀ i` quantifier in `\label{lem:lowerbound}`.

## Main declarations

* `cHat_le_diag`, `gershgorin_le_cHat`, `not_lem_lowerbound_forall_i`
* `exp_neg_div_le_self`, `tsum_exp_neg_succ_sq_div_le_bound` (lattice Gaussian tail bounds)
* `abs_kKernel_le_sharp` (L1270–1271 off-diagonal covariance estimate)
-/

open MeasureTheory Filter Set Real
open scoped BigOperators InnerProductSpace Matrix Topology

namespace Papers.arxiv_2510_01950

public section

/-! ### 1. Eigenvalue & Gershgorin lower bounds -/

private lemma dotProduct_single_one {n : ℕ} (i : Fin n) :
    (Pi.single i (1 : ℝ) : Fin n → ℝ) ⬝ᵥ Pi.single i 1 = 1 := by
  simp [dotProduct, Pi.single_apply]

private lemma dotProduct_single_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    (Pi.single i (1 : ℝ) : Fin n → ℝ) ⬝ᵥ A *ᵥ Pi.single i 1 = A i i := by
  simp [dotProduct, Matrix.mulVec, Pi.single_apply]

/-- Diagonal upper bound `\hat{c}(ρ) ≤ \mathcal{K}(x_i, x_i)` for all `i`. -/
theorem cHat_le_diag {n : ℕ} [NeZero n] (ρ : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    cHat ρ x ≤ kKernel ρ (x i) (x i) := by
  have h := cHat_mul_dotProduct_le ρ x (Pi.single i 1)
  rwa [dotProduct_single_one, mul_one, dotProduct_single_mulVec, kHatMatrix_apply] at h

private lemma exists_eigenvector_cHat {n : ℕ} [NeZero n] (ρ : ℝ) (x : Fin n → ℝ) :
    ∃ v : Fin n → ℝ, v ≠ 0 ∧ v ⬝ᵥ kHatMatrix ρ x *ᵥ v = cHat ρ x * (v ⬝ᵥ v) := by
  have hA := isHermitian_kHatMatrix ρ x
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let idx : Fin (Fintype.card (Fin n)) := ⟨0, Fintype.card_pos⟩
  let u : EuclideanSpace ℝ (Fin n) := b idx.rev
  have hu_norm : ‖u‖ = 1 := b.orthonormal.norm_eq_one idx.rev
  have hu_ne : u.ofLp ≠ 0 := by
    intro h0
    have hu0 : u = 0 := by ext i; exact congr_fun h0 i
    rw [hu0, norm_zero] at hu_norm
    norm_num at hu_norm
  have hdot : u.ofLp ⬝ᵥ u.ofLp = 1 := by
    have hsq : u.ofLp ⬝ᵥ u.ofLp = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [dotProduct, sq]
    rw [hsq, hu_norm, one_pow]
  have hmul : u.ofLp ⬝ᵥ kHatMatrix ρ x *ᵥ u.ofLp = cHat ρ x := by
    have hlin : (kHatMatrix ρ x).toEuclideanLin u =
        hT.eigenvalues finrank_euclideanSpace idx.rev • u :=
      hT.apply_eigenvectorBasis finrank_euclideanSpace idx.rev
    have hinner : ⟪(kHatMatrix ρ x).toEuclideanLin u, u⟫_ℝ =
        hT.eigenvalues finrank_euclideanSpace idx.rev := by
      rw [hlin, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
    have hnum : u.ofLp ⬝ᵥ kHatMatrix ρ x *ᵥ u.ofLp =
        RCLike.re ⟪(kHatMatrix ρ x).toEuclideanLin u, u⟫_ℝ := by
      simp [PiLp.inner_apply, dotProduct]
    rw [hnum, hinner, RCLike.re_to_real]
    have hev : hT.eigenvalues finrank_euclideanSpace idx.rev = hA.eigenvalues₀ idx.rev := rfl
    rw [hev, cHat_def, Matrix.IsHermitian.eigenvaluesInc_def]
  exact ⟨u.ofLp, hu_ne, by rw [hmul, hdot, mul_one]⟩

/-- Corrected Gershgorin lower bound: if
`c ≤ \mathcal{K}(x_i, x_i) - ∑_{j ≠ i} |\mathcal{K}(x_i, x_j)|` for **all** `i : Fin n`,
then `c ≤ \hat{c}(ρ)` (`\label{lem:lowerbound}`, L397–416). -/
theorem gershgorin_le_cHat {n : ℕ} [NeZero n] {ρ : ℝ} {x : Fin n → ℝ} {c : ℝ}
    (hc : ∀ i : Fin n,
      c + ∑ j ∈ Finset.univ.erase i, |kKernel ρ (x i) (x j)| ≤ kKernel ρ (x i) (x i)) :
    c ≤ cHat ρ x := by
  have hc' : ∀ i : Fin n,
      c + ∑ j ∈ Finset.univ.erase i, |kHatMatrix ρ x i j| ≤ kHatMatrix ρ x i i := by
    intro i; simpa [kHatMatrix_apply] using hc i
  have hquad := (isHermitian_kHatMatrix ρ x).le_dotProduct_mulVec_of_rowSum_le hc'
  obtain ⟨v, hv0, hv_eq⟩ := exists_eigenvector_cHat ρ x
  have hv_pos : 0 < v ⬝ᵥ v := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _) fun h ↦ ?_
    exact hv0 (funext fun i ↦ mul_self_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (v j)).mp h.symm i
        (Finset.mem_univ i)))
  have hle := hquad v
  rw [hv_eq] at hle
  exact (mul_le_mul_iff_left₀ hv_pos).mp hle

private lemma exp_neg_six_pi_sq_lt_one_tenth : Real.exp (-6 * π ^ 2) < 1 / 10 := by
  have hpi : 3 < π := by linarith [Real.pi_gt_d2]
  have h6 : 10 < 6 * π ^ 2 := by nlinarith
  have hexp : 10 < Real.exp (6 * π ^ 2) := by
    linarith [Real.add_one_lt_exp (by linarith : (6 * π ^ 2 : ℝ) ≠ 0)]
  rw [show (-6 * π ^ 2 : ℝ) = -(6 * π ^ 2) by ring, Real.exp_neg, ← one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) hexp

private lemma tsum_kKernel_tail_le {x y : ℝ} :
    ∑' k : ℕ, |2 * Real.sin (((k + 1 : ℕ) + 1 : ℝ) * π * x) *
        Real.sin (((k + 1 : ℕ) + 1 : ℝ) * π * y) * Real.exp (-2 * dirichletEig (k + 1) * 1)| ≤
      (1 / 4 : ℝ) * Real.exp (-2 * π ^ 2) := by
  let r : ℝ := Real.exp (-6 * π ^ 2)
  have hr_nn : 0 ≤ r := (Real.exp_pos _).le
  have hr_lt : r < 1 / 10 := exp_neg_six_pi_sq_lt_one_tenth
  have hr_lt1 : r < 1 := hr_lt.trans (by norm_num)
  have hgeo : Summable fun k : ℕ ↦ 2 * Real.exp (-2 * π ^ 2) * r ^ (k + 1) :=
    ((summable_geometric_of_lt_one hr_nn hr_lt1).comp_injective
      fun _ _ h ↦ Nat.succ.inj h).mul_left _
  have hbd : ∀ k : ℕ, |2 * Real.sin (((k + 1 : ℕ) + 1 : ℝ) * π * x) *
        Real.sin (((k + 1 : ℕ) + 1 : ℝ) * π * y) * Real.exp (-2 * dirichletEig (k + 1) * 1)| ≤
      2 * Real.exp (-2 * π ^ 2) * r ^ (k + 1) := fun k ↦ by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (Real.exp_pos _)]
    have hsin : 2 * |Real.sin (((k + 1 : ℕ) + 1 : ℝ) * π * x)| *
          |Real.sin (((k + 1 : ℕ) + 1 : ℝ) * π * y)| * Real.exp (-2 * dirichletEig (k + 1) * 1) ≤
        2 * 1 * 1 * Real.exp (-2 * dirichletEig (k + 1) * 1) := by
      gcongr <;> exact Real.abs_sin_le_one _
    refine hsin.trans ?_
    rw [mul_one, mul_one, mul_assoc]
    have hexp_le : Real.exp (-2 * dirichletEig (k + 1) * 1) ≤
        Real.exp (-2 * π ^ 2) * r ^ (k + 1) := by
      rw [show r ^ (k + 1) = Real.exp (-6 * π ^ 2 * ((k : ℝ) + 1)) by
        dsimp [r]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring,
        ← Real.exp_add, Real.exp_le_exp]
      rw [dirichletEig_apply]
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hdiff : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
      rw [hdiff]
      have hpoly : 3 * ((k : ℝ) + 1) + 1 ≤ ((k : ℝ) + 2) ^ 2 := by nlinarith
      nlinarith [sq_nonneg π]
    calc 2 * Real.exp (-2 * (dirichletEig (k + 1) * 1))
        = 2 * Real.exp (-2 * dirichletEig (k + 1) * 1) := by ring_nf
      _ ≤ 2 * (Real.exp (-2 * π ^ 2) * r ^ (k + 1)) := by gcongr
      _ = 2 * Real.exp (-2 * π ^ 2) * r ^ (k + 1) := by ring
  have hs_term : Summable fun k : ℕ ↦ |2 * Real.sin (((k + 1 : ℕ) + 1 : ℝ) * π * x) *
        Real.sin (((k + 1 : ℕ) + 1 : ℝ) * π * y) * Real.exp (-2 * dirichletEig (k + 1) * 1)| :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hbd hgeo
  have hinv : (1 - r)⁻¹ ≤ (9 / 10 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
  calc ∑' k : ℕ, |2 * Real.sin (((k + 1 : ℕ) + 1 : ℝ) * π * x) *
          Real.sin (((k + 1 : ℕ) + 1 : ℝ) * π * y) * Real.exp (-2 * dirichletEig (k + 1) * 1)|
      ≤ ∑' k : ℕ, 2 * Real.exp (-2 * π ^ 2) * r ^ (k + 1) := hs_term.tsum_le_tsum hbd hgeo
    _ = 2 * Real.exp (-2 * π ^ 2) * (r * (1 - r)⁻¹) := by
        rw [tsum_mul_left]
        congr 1
        have heq : (fun k : ℕ ↦ r ^ (k + 1)) = fun k : ℕ ↦ r * r ^ k := by
          ext k; rw [pow_succ']
        rw [heq, tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt1]
    _ ≤ 2 * Real.exp (-2 * π ^ 2) * ((1 / 10) * (9 / 10)⁻¹) := by
        gcongr
    _ ≤ (1 / 4 : ℝ) * Real.exp (-2 * π ^ 2) := by
        have : (0 : ℝ) ≤ Real.exp (-2 * π ^ 2) := (Real.exp_pos _).le
        linarith

private lemma abs_kKernel_one_half_tenth_le :
    |kKernel 1 (1 / 2) (1 / 10)| ≤ (89 / 100 : ℝ) * Real.exp (-2 * π ^ 2) := by
  rw [kKernel_eq_tsum_sine one_pos]
  have hs : Summable fun k : ℕ ↦ 2 * Real.sin (((k : ℝ) + 1) * π * (1 / 2)) *
      Real.sin (((k : ℝ) + 1) * π * (1 / 10)) * Real.exp (-2 * dirichletEig k * 1) := by
    refine Summable.of_norm_bounded
      ((summable_exp_neg_dirichletEig (by norm_num : (0 : ℝ) < 2)).mul_left 2) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (Real.exp_pos _)]
    calc 2 * |Real.sin (((k : ℝ) + 1) * π * (1 / 2))| * |Real.sin (((k : ℝ) + 1) * π * (1 / 10))| *
          Real.exp (-2 * dirichletEig k * 1)
        ≤ 2 * 1 * 1 * Real.exp (-2 * dirichletEig k * 1) := by
          gcongr <;> exact Real.abs_sin_le_one _
      _ = 2 * Real.exp (-dirichletEig k * 2) := by ring_nf
  rw [← hs.sum_add_tsum_nat_add 1, Finset.sum_range_one]
  have hsin0 : |Real.sin (((0 : ℕ) + 1 : ℝ) * π * (1 / 10))| ≤ 32 / 100 := by
    have h1 := Real.abs_sin_le_abs (x := (((0 : ℕ) + 1 : ℝ) * π * (1 / 10)))
    have h2 : |(((0 : ℕ) + 1 : ℝ) * π * (1 / 10))| = π / 10 := by
      rw [Nat.cast_zero, zero_add, one_mul, abs_of_nonneg (by positivity)]; ring
    have hpi : π < 32 / 10 := by linarith [Real.pi_lt_d2]
    linarith
  have h0_bd : |2 * Real.sin (((0 : ℕ) + 1 : ℝ) * π * (1 / 2)) *
        Real.sin (((0 : ℕ) + 1 : ℝ) * π * (1 / 10)) * Real.exp (-2 * dirichletEig 0 * 1)| ≤
      (64 / 100 : ℝ) * Real.exp (-2 * π ^ 2) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (Real.exp_pos _)]
    have hde : dirichletEig 0 = π ^ 2 := by simp [dirichletEig_apply]
    rw [hde]
    calc 2 * |Real.sin (((0 : ℕ) + 1 : ℝ) * π * (1 / 2))| *
          |Real.sin (((0 : ℕ) + 1 : ℝ) * π * (1 / 10))| * Real.exp (-2 * π ^ 2 * 1)
        ≤ 2 * 1 * (32 / 100) * Real.exp (-2 * π ^ 2) := by
          rw [mul_one]; gcongr; exact Real.abs_sin_le_one _
      _ = (64 / 100 : ℝ) * Real.exp (-2 * π ^ 2) := by ring
  have hs_shift : Summable fun k : ℕ ↦ 2 * Real.sin (((k + 1 : ℕ) + 1 : ℝ) * π * (1 / 2)) *
      Real.sin (((k + 1 : ℕ) + 1 : ℝ) * π * (1 / 10)) * Real.exp (-2 * dirichletEig (k + 1) * 1) :=
    (summable_nat_add_iff 1).mpr hs
  have htail := (norm_tsum_le_tsum_norm hs_shift.norm).trans tsum_kKernel_tail_le
  have hsplit := abs_add_le
    (2 * Real.sin (((0 : ℕ) + 1 : ℝ) * π * (1 / 2)) *
      Real.sin (((0 : ℕ) + 1 : ℝ) * π * (1 / 10)) * Real.exp (-2 * dirichletEig 0 * 1))
    (∑' k : ℕ, 2 * Real.sin (((k + 1 : ℕ) + 1 : ℝ) * π * (1 / 2)) *
      Real.sin (((k + 1 : ℕ) + 1 : ℝ) * π * (1 / 10)) * Real.exp (-2 * dirichletEig (k + 1) * 1))
  have htail' : |∑' k : ℕ, 2 * Real.sin (((k + 1 : ℕ) + 1 : ℝ) * π * (1 / 2)) *
        Real.sin (((k + 1 : ℕ) + 1 : ℝ) * π * (1 / 10)) *
          Real.exp (-2 * dirichletEig (k + 1) * 1)| ≤
      (1 / 4 : ℝ) * Real.exp (-2 * π ^ 2) := by simpa only [Real.norm_eq_abs] using htail
  push_cast at h0_bd htail' hsplit ⊢
  linarith

private lemma kKernel_one_tenth_self_le :
    kKernel 1 (1 / 10) (1 / 10) ≤ (46 / 100 : ℝ) * Real.exp (-2 * π ^ 2) := by
  rw [kKernel_eq_tsum_sine one_pos]
  have hs : Summable fun k : ℕ ↦ 2 * Real.sin (((k : ℝ) + 1) * π * (1 / 10)) *
      Real.sin (((k : ℝ) + 1) * π * (1 / 10)) * Real.exp (-2 * dirichletEig k * 1) := by
    refine Summable.of_norm_bounded
      ((summable_exp_neg_dirichletEig (by norm_num : (0 : ℝ) < 2)).mul_left 2) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (Real.exp_pos _)]
    calc 2 * |Real.sin (((k : ℝ) + 1) * π * (1 / 10))| * |Real.sin (((k : ℝ) + 1) * π * (1 / 10))| *
          Real.exp (-2 * dirichletEig k * 1)
        ≤ 2 * 1 * 1 * Real.exp (-2 * dirichletEig k * 1) := by
          gcongr <;> exact Real.abs_sin_le_one _
      _ = 2 * Real.exp (-dirichletEig k * 2) := by ring_nf
  rw [← hs.sum_add_tsum_nat_add 1, Finset.sum_range_one]
  have hsin0 : |Real.sin (((0 : ℕ) + 1 : ℝ) * π * (1 / 10))| ≤ 32 / 100 := by
    have h1 := Real.abs_sin_le_abs (x := (((0 : ℕ) + 1 : ℝ) * π * (1 / 10)))
    have h2 : |(((0 : ℕ) + 1 : ℝ) * π * (1 / 10))| = π / 10 := by
      rw [Nat.cast_zero, zero_add, one_mul, abs_of_nonneg (by positivity)]; ring
    have hpi : π < 32 / 10 := by linarith [Real.pi_lt_d2]
    linarith
  have h0_bd : 2 * Real.sin (((0 : ℕ) + 1 : ℝ) * π * (1 / 10)) *
        Real.sin (((0 : ℕ) + 1 : ℝ) * π * (1 / 10)) * Real.exp (-2 * dirichletEig 0 * 1) ≤
      (21 / 100 : ℝ) * Real.exp (-2 * π ^ 2) := by
    have hsq : Real.sin (((0 : ℕ) + 1 : ℝ) * π * (1 / 10)) *
          Real.sin (((0 : ℕ) + 1 : ℝ) * π * (1 / 10)) ≤ (32 / 100) ^ 2 := by
      rw [← sq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin0 2
    have hde : dirichletEig 0 = π ^ 2 := by simp [dirichletEig_apply]
    rw [hde, mul_one]
    have hexp_nn : 0 ≤ Real.exp (-2 * π ^ 2) := (Real.exp_pos _).le
    calc 2 * Real.sin (((0 : ℕ) + 1 : ℝ) * π * (1 / 10)) *
          Real.sin (((0 : ℕ) + 1 : ℝ) * π * (1 / 10)) * Real.exp (-2 * π ^ 2)
        = 2 * (Real.sin (((0 : ℕ) + 1 : ℝ) * π * (1 / 10)) *
            Real.sin (((0 : ℕ) + 1 : ℝ) * π * (1 / 10))) * Real.exp (-2 * π ^ 2) := by ring
      _ ≤ 2 * (32 / 100) ^ 2 * Real.exp (-2 * π ^ 2) := by gcongr
      _ ≤ (21 / 100 : ℝ) * Real.exp (-2 * π ^ 2) := by norm_num at *; nlinarith
  have hs_shift : Summable fun k : ℕ ↦ 2 * Real.sin (((k + 1 : ℕ) + 1 : ℝ) * π * (1 / 10)) *
      Real.sin (((k + 1 : ℕ) + 1 : ℝ) * π * (1 / 10)) * Real.exp (-2 * dirichletEig (k + 1) * 1) :=
    (summable_nat_add_iff 1).mpr hs
  have htail := ((Real.norm_eq_abs _ ▸ le_abs_self _).trans
    (norm_tsum_le_tsum_norm hs_shift.norm)).trans tsum_kKernel_tail_le
  push_cast at h0_bd htail ⊢
  linarith [(Real.exp_pos (-2 * π ^ 2)).le]

/-- Case-1 erratum witness (`\label{lem:lowerbound}`, L402 & L413): the paper states the Gershgorin
lower bound for **any** row `i` (`∀ i`) instead of `min_i`. At `n = 2`, `ρ = 1`, `x = ![1/2, 1/10]`,
the bound fails for `i = 0`. -/
theorem not_lem_lowerbound_forall_i :
    let x : Fin 2 → ℝ := ![1 / 2, 1 / 10]
    ¬ (kKernel 1 (x 0) (x 0) - ∑ j ∈ Finset.univ.erase 0, |kKernel 1 (x 0) (x j)| ≤
      cHat 1 x) := by
  intro x h
  have h00 : (2 : ℝ) * Real.exp (-2 * π ^ 2) ≤ kKernel 1 (1 / 2) (1 / 2) := by
    rw [kKernel_eq_tsum_sine one_pos]
    have hs : Summable fun k : ℕ ↦ 2 * Real.sin (((k : ℝ) + 1) * π * (1 / 2)) *
        Real.sin (((k : ℝ) + 1) * π * (1 / 2)) * Real.exp (-2 * dirichletEig k * 1) := by
      refine Summable.of_norm_bounded
        ((summable_exp_neg_dirichletEig (by norm_num : (0 : ℝ) < 2)).mul_left 2) fun k ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (Real.exp_pos _)]
      calc 2 * |Real.sin (((k : ℝ) + 1) * π * (1 / 2))| *
            |Real.sin (((k : ℝ) + 1) * π * (1 / 2))| * Real.exp (-2 * dirichletEig k * 1)
          ≤ 2 * 1 * 1 * Real.exp (-2 * dirichletEig k * 1) := by
            gcongr <;> exact Real.abs_sin_le_one _
        _ = 2 * Real.exp (-dirichletEig k * 2) := by ring_nf
    rw [← hs.sum_add_tsum_nat_add 1, Finset.sum_range_one]
    have hterm0 : 2 * Real.sin (((0 : ℕ) + 1 : ℝ) * π * (1 / 2)) *
        Real.sin (((0 : ℕ) + 1 : ℝ) * π * (1 / 2)) * Real.exp (-2 * dirichletEig 0 * 1) =
        2 * Real.exp (-2 * π ^ 2) := by
      rw [Nat.cast_zero, zero_add, one_mul, show π * (1 / 2 : ℝ) = π / 2 by ring,
        Real.sin_pi_div_two, dirichletEig_apply]
      norm_num
    have htail_nn : 0 ≤ ∑' k : ℕ, 2 * Real.sin (((k + 1 : ℕ) + 1 : ℝ) * π * (1 / 2)) *
        Real.sin (((k + 1 : ℕ) + 1 : ℝ) * π * (1 / 2)) *
          Real.exp (-2 * dirichletEig (k + 1) * 1) := by
      refine tsum_nonneg fun k ↦ ?_
      rw [show 2 * Real.sin (((k + 1 : ℕ) + 1 : ℝ) * π * (1 / 2)) *
          Real.sin (((k + 1 : ℕ) + 1 : ℝ) * π * (1 / 2)) *
            Real.exp (-2 * dirichletEig (k + 1) * 1) =
          2 * (Real.sin (((k + 1 : ℕ) + 1 : ℝ) * π * (1 / 2))) ^ 2 *
            Real.exp (-2 * dirichletEig (k + 1) * 1) by ring]
      positivity
    linarith
  have hsum_off : ∑ j ∈ Finset.univ.erase (0 : Fin 2), |kKernel 1 (x 0) (x j)| =
      |kKernel 1 (1 / 2) (1 / 10)| := by
    have he : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    rw [he, Finset.sum_singleton]
    rfl
  have hc_le : cHat 1 x ≤ kKernel 1 (1 / 10) (1 / 10) := cHat_le_diag 1 x 1
  have h01 := abs_kKernel_one_half_tenth_le
  have h11 := kKernel_one_tenth_self_le
  have hexp_pos : 0 < Real.exp (-2 * π ^ 2) := Real.exp_pos _
  change kKernel 1 (1 / 2) (1 / 2) - ∑ j ∈ Finset.univ.erase (0 : Fin 2), |kKernel 1 (x 0) (x j)| ≤
    cHat 1 x at h
  rw [hsum_off] at h
  linarith

/-! ### 2. Sharp off-diagonal covariance bound (L1270–1271) -/

/-- Elementary Gaussian tail inequality `exp(-a / ρ) ≤ ρ / a` for `0 < a, 0 < ρ`. -/
theorem exp_neg_div_le_self {a ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ) :
    Real.exp (-a / ρ) ≤ ρ / a := by
  have h1 : a / ρ ≤ Real.exp (a / ρ) := le_trans (by linarith) (Real.add_one_le_exp (a / ρ))
  have hexp : Real.exp (-a / ρ) = (Real.exp (a / ρ))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [hexp]
  calc (Real.exp (a / ρ))⁻¹ ≤ (a / ρ)⁻¹ := inv_anti₀ (div_pos ha hρ) h1
    _ = ρ / a := inv_div a ρ

/-- Lattice Gaussian tail sum `∑_{k≥0} exp(-(k+1)² / ρ) ≤ π² ρ / 6` for `0 < ρ`. -/
theorem tsum_exp_neg_succ_sq_div_le_bound {ρ : ℝ} (hρ : 0 < ρ) :
    ∑' k : ℕ, Real.exp (-(((k : ℝ) + 1) ^ 2) / ρ) ≤ π ^ 2 * ρ / 6 := by
  have hzeta : Summable fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2 := by
    simpa [one_div] using (summable_nat_add_iff 1).mpr hasSum_zeta_two.summable
  have hs_inv : Summable fun k : ℕ ↦ ρ / ((k : ℝ) + 1) ^ 2 :=
    (hzeta.mul_left ρ).congr fun k ↦ by ring
  have hs_exp : Summable fun k : ℕ ↦ Real.exp (-(((k : ℝ) + 1) ^ 2) / ρ) :=
    Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le)
      (fun k ↦ exp_neg_div_le_self (by positivity) hρ) hs_inv
  have hsum_zeta : ∑' k : ℕ, ρ / ((k : ℝ) + 1) ^ 2 = π ^ 2 * ρ / 6 := by
    have hz := hasSum_zeta_two.tsum_eq
    have hsplit := hasSum_zeta_two.summable.sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, div_zero, zero_add, hz] at hsplit
    have h1 : ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2 = π ^ 2 / 6 := by
      simpa only [Nat.cast_add, Nat.cast_one] using hsplit
    calc ∑' k : ℕ, ρ / ((k : ℝ) + 1) ^ 2
        = ∑' k : ℕ, ρ * (1 / ((k : ℝ) + 1) ^ 2) := tsum_congr fun k ↦ by ring
      _ = ρ * ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2 := tsum_mul_left
      _ = π ^ 2 * ρ / 6 := by rw [h1]; ring
  exact (hs_exp.tsum_le_tsum (fun k ↦ exp_neg_div_le_self (by positivity) hρ) hs_inv).trans_eq
    hsum_zeta

/-- Equivalence splitting `ℤ` into `{k ≥ 1} ⊕ {k ≤ -2} ⊕ {0} ⊕ {-1}` for Gaussian series. -/
private def intFourSplit : ℕ ⊕ ℕ ⊕ Unit ⊕ Unit ≃ ℤ where
  toFun
    | .inl k => (k : ℤ) + 1
    | .inr (.inl k) => -((k : ℤ) + 2)
    | .inr (.inr (.inl ())) => 0
    | .inr (.inr (.inr ())) => -1
  invFun n :=
    if 1 ≤ n then .inl (n - 1).toNat
    else if n = 0 then .inr (.inr (.inl ()))
    else if n = -1 then .inr (.inr (.inr ()))
    else .inr (.inl (-n - 2).toNat)
  left_inv x := by
    rcases x with k | k | ⟨⟩ | ⟨⟩ <;> dsimp only
    · split_ifs <;> first | omega | (congr 1; omega)
    · split_ifs <;> first | omega | (congr 2; omega)
    · rfl
    · rfl
  right_inv n := by
    dsimp only
    split_ifs with h1 h2 h3
    · dsimp only; omega
    · exact h2.symm
    · exact h3.symm
    · dsimp only; omega

/-- Helper splitting `∑' n : ℤ, f n` into `f 0 + f (-1)` plus the positive and negative tails. -/
theorem tsum_int_split_zero_neg_one (f : ℤ → ℝ) (hs : Summable f) :
    ∑' n : ℤ, f n = (f 0 + f (-1)) +
      (∑' k : ℕ, f ((k : ℤ) + 1) + ∑' k : ℕ, f (-((k : ℤ) + 2))) := by
  have hs_e : Summable (f ∘ intFourSplit) := intFourSplit.summable_iff.mpr hs
  have hs_l := hs_e.comp_injective Sum.inl_injective
  have hs_r := hs_e.comp_injective Sum.inr_injective
  have hs_rl := hs_r.comp_injective Sum.inl_injective
  have hs_rr := hs_r.comp_injective Sum.inr_injective
  have hs_rrl := hs_rr.comp_injective Sum.inl_injective
  have hs_rrr := hs_rr.comp_injective Sum.inr_injective
  have h1 : ∑' u, (f ∘ intFourSplit) u =
      ∑' a, (f ∘ intFourSplit) (.inl a) + ∑' b, (f ∘ intFourSplit) (.inr b) :=
    hs_l.tsum_sum hs_r
  have h2 : ∑' b, (f ∘ intFourSplit) (.inr b) =
      ∑' a, (f ∘ intFourSplit) (.inr (.inl a)) + ∑' c, (f ∘ intFourSplit) (.inr (.inr c)) :=
    hs_rl.tsum_sum hs_rr
  have h3 : ∑' c, (f ∘ intFourSplit) (.inr (.inr c)) =
      ∑' u1, (f ∘ intFourSplit) (.inr (.inr (.inl u1))) +
        ∑' u2, (f ∘ intFourSplit) (.inr (.inr (.inr u2))) :=
    hs_rrl.tsum_sum hs_rrr
  have hu1 : ∑' u1 : Unit, (f ∘ intFourSplit) (.inr (.inr (.inl u1))) = f 0 :=
    tsum_eq_single () fun ⟨⟩ h ↦ (h rfl).elim
  have hu2 : ∑' u2 : Unit, (f ∘ intFourSplit) (.inr (.inr (.inr u2))) = f (-1) :=
    tsum_eq_single () fun ⟨⟩ h ↦ (h rfl).elim
  rw [(intFourSplit.tsum_eq f).symm]
  change ∑' u, (f ∘ intFourSplit) u = _
  rw [h1, h2, h3, hu1, hu2]
  dsimp only [Function.comp_apply, intFourSplit, Equiv.coe_fn_mk]
  ring

/-- Sharp off-diagonal bound matching L1270–1271:
`|\mathcal{K}(x₁, x₂)| ≤ (8πρ)^{-1/2} exp(-(x₂ - x₁)² / (8ρ)) + √2 π^{3/2} ρ^{1/2} / 6`.
Because the `n = 0` and `n = -1` terms in Eq. `(2.5)` have opposite signs for `0 < x₁ ≤ x₂ < 1`,
`|f 0 + f (-1)| ≤ exp(-(x₂ - x₁)² / (8ρ))` without an extra factor of `2`. -/
theorem abs_kKernel_le_sharp {ρ x₁ x₂ : ℝ} (hρ : 0 < ρ)
    (hx₁ : x₁ ∈ Ioo (0 : ℝ) 1) (hx₂ : x₂ ∈ Ioo (0 : ℝ) 1) :
    |kKernel ρ x₁ x₂| ≤ (8 * π * ρ) ^ (-(1 / 2 : ℝ)) * Real.exp (-(x₂ - x₁) ^ 2 / (8 * ρ)) +
      Real.sqrt 2 * π ^ (3 / 2 : ℝ) * ρ ^ (1 / 2 : ℝ) / 6 := by
  wlog hle : x₁ ≤ x₂ with H
  · rw [kKernel_symm, show (x₂ - x₁) ^ 2 = (x₁ - x₂) ^ 2 by ring]
    exact H hρ hx₂ hx₁ (le_of_not_ge hle)
  rw [kKernel_eq_theta_sum hρ x₁ x₂, abs_mul]
  have h8πρ : 0 < 8 * π * ρ := by positivity
  have hpref : |(8 * π * ρ) ^ (-(1 / 2 : ℝ))| = (8 * π * ρ) ^ (-(1 / 2 : ℝ)) :=
    abs_of_pos (Real.rpow_pos_of_pos h8πρ _)
  rw [hpref]
  let f : ℤ → ℝ := fun n ↦ Real.exp (-(2 * (n : ℝ) + x₂ - x₁) ^ 2 / (8 * ρ)) -
    Real.exp (-(2 * (n : ℝ) + x₂ + x₁) ^ 2 / (8 * ρ))
  have hs1 : Summable fun n : ℤ ↦ Real.exp (-(2 * (n : ℝ) + x₂ - x₁) ^ 2 / (8 * ρ)) := by
    have h := Real.summable_abs_pow_mul_exp_neg_sub_sq_div 0 (-((x₂ - x₁) / 2))
      (by positivity : 0 < 2 * ρ)
    refine h.congr fun n ↦ ?_
    simp only [pow_zero, one_mul, sub_neg_eq_add]; congr 1; field_simp; ring
  have hs2 : Summable fun n : ℤ ↦ Real.exp (-(2 * (n : ℝ) + x₂ + x₁) ^ 2 / (8 * ρ)) := by
    have h := Real.summable_abs_pow_mul_exp_neg_sub_sq_div 0 (-((x₂ + x₁) / 2))
      (by positivity : 0 < 2 * ρ)
    refine h.congr fun n ↦ ?_
    simp only [pow_zero, one_mul, sub_neg_eq_add]; congr 1; field_simp; ring
  have hs : Summable f := hs1.sub hs2
  have hsplit := tsum_int_split_zero_neg_one f hs
  have hf0_nn : 0 ≤ f 0 := by
    dsimp [f]; rw [sub_nonneg, Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
    simp only [Int.cast_zero, mul_zero, zero_add]
    exact div_le_div_of_nonneg_right (by nlinarith [hx₁.1, hle]) (by positivity)
  have hf0_le : f 0 ≤ Real.exp (-(x₂ - x₁) ^ 2 / (8 * ρ)) := by
    dsimp [f]; simp only [Int.cast_zero, mul_zero, zero_add]
    linarith [Real.exp_pos (-(x₂ + x₁) ^ 2 / (8 * ρ))]
  have hfn1_np : f (-1) ≤ 0 := by
    dsimp [f]; rw [sub_nonpos, Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
    simp only [Int.cast_neg, Int.cast_one]
    exact div_le_div_of_nonneg_right (by nlinarith [hx₁.1, hle, hx₂.2]) (by positivity)
  have hfn1_ge : -Real.exp (-(x₂ - x₁) ^ 2 / (8 * ρ)) ≤ f (-1) := by
    dsimp [f]; simp only [Int.cast_neg, Int.cast_one]
    have hle_e : Real.exp (-(2 * (-1 : ℝ) + x₂ + x₁) ^ 2 / (8 * ρ)) ≤
        Real.exp (-(x₂ - x₁) ^ 2 / (8 * ρ)) := by
      rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
      have hsq : (x₂ - x₁) ^ 2 ≤ (2 * (-1 : ℝ) + x₂ + x₁) ^ 2 := by
        nlinarith [hx₁.1, hx₂.2, hle]
      exact div_le_div_of_nonneg_right hsq (by positivity)
    linarith [Real.exp_pos (-(2 * (-1 : ℝ) + x₂ - x₁) ^ 2 / (8 * ρ))]
  have h01_abs : |f 0 + f (-1)| ≤ Real.exp (-(x₂ - x₁) ^ 2 / (8 * ρ)) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hpos_tail : |∑' k : ℕ, f ((k : ℤ) + 1)| ≤ π ^ 2 * (2 * ρ) / 6 := by
    have hs_pos : Summable fun k : ℕ ↦ f ((k : ℤ) + 1) := hs.comp_injective fun _ _ h ↦ by omega
    have hbd : ∀ k : ℕ, ‖f ((k : ℤ) + 1)‖ ≤ Real.exp (-(((k : ℝ) + 1) ^ 2) / (2 * ρ)) := fun k ↦ by
      rw [Real.norm_eq_abs]; dsimp [f]; push_cast
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have h1 : Real.exp (-(2 * ((k : ℝ) + 1) + x₂ + x₁) ^ 2 / (8 * ρ)) ≤
          Real.exp (-(2 * ((k : ℝ) + 1) + x₂ - x₁) ^ 2 / (8 * ρ)) := by
        rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_right (by nlinarith [hx₁.1, hle]) (by positivity)
      rw [abs_of_nonneg (sub_nonneg.mpr h1)]
      calc Real.exp (-(2 * ((k : ℝ) + 1) + x₂ - x₁) ^ 2 / (8 * ρ)) -
            Real.exp (-(2 * ((k : ℝ) + 1) + x₂ + x₁) ^ 2 / (8 * ρ))
          ≤ Real.exp (-(2 * ((k : ℝ) + 1) + x₂ - x₁) ^ 2 / (8 * ρ)) := by
            linarith [Real.exp_pos (-(2 * ((k : ℝ) + 1) + x₂ + x₁) ^ 2 / (8 * ρ))]
        _ ≤ Real.exp (-(((k : ℝ) + 1) ^ 2) / (2 * ρ)) := by
            rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
            have hsq : 4 * ((k : ℝ) + 1) ^ 2 ≤ (2 * ((k : ℝ) + 1) + x₂ - x₁) ^ 2 := by
              nlinarith [hle]
            have hd := div_le_div_of_nonneg_right hsq (by positivity : 0 ≤ 8 * ρ)
            rwa [show 4 * ((k : ℝ) + 1) ^ 2 / (8 * ρ) = ((k : ℝ) + 1) ^ 2 / (2 * ρ) by
              field_simp; ring] at hd
    have hs_exp : Summable fun k : ℕ ↦ Real.exp (-(((k : ℝ) + 1) ^ 2) / (2 * ρ)) :=
      Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le)
        (fun k ↦ exp_neg_div_le_self (by positivity) (by positivity))
        (by
          have hzeta : Summable fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2 := by
            simpa [one_div] using (summable_nat_add_iff 1).mpr hasSum_zeta_two.summable
          exact (hzeta.mul_left (2 * ρ)).congr fun k ↦ by ring)
    rw [← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm hs_pos.norm).trans
      ((hs_pos.norm.tsum_le_tsum hbd hs_exp).trans
        (tsum_exp_neg_succ_sq_div_le_bound (by positivity)))
  have hneg_tail : |∑' k : ℕ, f (-((k : ℤ) + 2))| ≤ π ^ 2 * (2 * ρ) / 6 := by
    have hs_neg : Summable fun k : ℕ ↦ f (-((k : ℤ) + 2)) :=
      hs.comp_injective fun _ _ h ↦ by omega
    have hbd : ∀ k : ℕ, ‖f (-((k : ℤ) + 2))‖ ≤
        Real.exp (-(((k : ℝ) + 1) ^ 2) / (2 * ρ)) := fun k ↦ by
      rw [Real.norm_eq_abs]; dsimp [f]; push_cast
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have h1 : Real.exp (-(2 * -((k : ℝ) + 2) + x₂ - x₁) ^ 2 / (8 * ρ)) ≤
          Real.exp (-(2 * -((k : ℝ) + 2) + x₂ + x₁) ^ 2 / (8 * ρ)) := by
        rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_right (by nlinarith [hx₁.1, hx₂.2, hle]) (by positivity)
      rw [abs_of_nonpos (sub_nonpos.mpr h1), neg_sub]
      calc Real.exp (-(2 * -((k : ℝ) + 2) + x₂ + x₁) ^ 2 / (8 * ρ)) -
            Real.exp (-(2 * -((k : ℝ) + 2) + x₂ - x₁) ^ 2 / (8 * ρ))
          ≤ Real.exp (-(2 * -((k : ℝ) + 2) + x₂ + x₁) ^ 2 / (8 * ρ)) := by
            linarith [Real.exp_pos (-(2 * -((k : ℝ) + 2) + x₂ - x₁) ^ 2 / (8 * ρ))]
        _ ≤ Real.exp (-(((k : ℝ) + 1) ^ 2) / (2 * ρ)) := by
            rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
            have hsq : 4 * ((k : ℝ) + 1) ^ 2 ≤ (2 * -((k : ℝ) + 2) + x₂ + x₁) ^ 2 := by
              nlinarith [hx₁.1, hx₂.2]
            have hd := div_le_div_of_nonneg_right hsq (by positivity : 0 ≤ 8 * ρ)
            rwa [show 4 * ((k : ℝ) + 1) ^ 2 / (8 * ρ) = ((k : ℝ) + 1) ^ 2 / (2 * ρ) by
              field_simp; ring] at hd
    have hs_exp : Summable fun k : ℕ ↦ Real.exp (-(((k : ℝ) + 1) ^ 2) / (2 * ρ)) :=
      Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le)
        (fun k ↦ exp_neg_div_le_self (by positivity) (by positivity))
        (by
          have hzeta : Summable fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2 := by
            simpa [one_div] using (summable_nat_add_iff 1).mpr hasSum_zeta_two.summable
          exact (hzeta.mul_left (2 * ρ)).congr fun k ↦ by ring)
    rw [← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm hs_neg.norm).trans
      ((hs_neg.norm.tsum_le_tsum hbd hs_exp).trans
        (tsum_exp_neg_succ_sq_div_le_bound (by positivity)))
  have hsum_abs : |∑' n : ℤ, f n| ≤
      Real.exp (-(x₂ - x₁) ^ 2 / (8 * ρ)) + 2 * (π ^ 2 * (2 * ρ) / 6) := by
    rw [hsplit]
    calc |f 0 + f (-1) + (∑' k : ℕ, f ((k : ℤ) + 1) + ∑' k : ℕ, f (-((k : ℤ) + 2)))|
        ≤ |f 0 + f (-1)| + |∑' k : ℕ, f ((k : ℤ) + 1) + ∑' k : ℕ, f (-((k : ℤ) + 2))| :=
          abs_add_le _ _
      _ ≤ |f 0 + f (-1)| + (|∑' k : ℕ, f ((k : ℤ) + 1)| + |∑' k : ℕ, f (-((k : ℤ) + 2))|) := by
          gcongr; exact abs_add_le _ _
      _ ≤ Real.exp (-(x₂ - x₁) ^ 2 / (8 * ρ)) + 2 * (π ^ 2 * (2 * ρ) / 6) := by linarith
  have hcoef : (8 * π * ρ) ^ (-(1 / 2 : ℝ)) * (2 * (π ^ 2 * (2 * ρ) / 6)) =
      Real.sqrt 2 * π ^ (3 / 2 : ℝ) * ρ ^ (1 / 2 : ℝ) / 6 := by
    rw [show (8 * π * ρ : ℝ) = 4 * (2 * (π * ρ)) by ring,
      Real.mul_rpow (by norm_num) (by positivity),
      show (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 by
        rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity),
      Real.mul_rpow pi_pos.le hρ.le, Real.sqrt_eq_rpow]
    have h2 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (1 : ℝ) = (2 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add (by norm_num)]; norm_num
    have hpi : π ^ (-(1 / 2 : ℝ)) * π ^ (2 : ℝ) = π ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_add pi_pos]; norm_num
    have hr : ρ ^ (-(1 / 2 : ℝ)) * ρ ^ (1 : ℝ) = ρ ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hρ]; norm_num
    calc (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (π ^ (-(1 / 2 : ℝ)) * ρ ^ (-(1 / 2 : ℝ)))) *
          (2 * (π ^ 2 * (2 * ρ) / 6))
        = (1 / 6 : ℝ) * ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (1 : ℝ)) *
            (π ^ (-(1 / 2 : ℝ)) * π ^ (2 : ℝ)) * (ρ ^ (-(1 / 2 : ℝ)) * ρ ^ (1 : ℝ)) := by
          rw [Real.rpow_one, Real.rpow_one, Real.rpow_two]; ring
      _ = (2 : ℝ) ^ (1 / 2 : ℝ) * π ^ (3 / 2 : ℝ) * ρ ^ (1 / 2 : ℝ) / 6 := by
          rw [h2, hpi, hr]; ring
  calc (8 * π * ρ) ^ (-(1 / 2 : ℝ)) * |∑' n : ℤ, f n|
      ≤ (8 * π * ρ) ^ (-(1 / 2 : ℝ)) *
          (Real.exp (-(x₂ - x₁) ^ 2 / (8 * ρ)) + 2 * (π ^ 2 * (2 * ρ) / 6)) :=
        mul_le_mul_of_nonneg_left hsum_abs (Real.rpow_nonneg h8πρ.le _)
    _ = (8 * π * ρ) ^ (-(1 / 2 : ℝ)) * Real.exp (-(x₂ - x₁) ^ 2 / (8 * ρ)) +
          Real.sqrt 2 * π ^ (3 / 2 : ℝ) * ρ ^ (1 / 2 : ℝ) / 6 := by rw [mul_add, hcoef]

end

end Papers.arxiv_2510_01950
