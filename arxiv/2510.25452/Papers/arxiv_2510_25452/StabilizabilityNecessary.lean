module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Shakouri, Henk J. van Waarde, Tren M.
   J. T. Baltussen, W. P. M. H. Heemels, "Data-Driven Stabilization Using Prior Knowledge on
   Stabilizability and Controllability", arXiv:2510.25452 (v3),
   https://arxiv.org/abs/2510.25452, DOI: https://doi.org/10.1109/TAC.2026.3740618. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25452.Defs
public import Papers.arxiv_2510_25452.RankDeficientPartition
public import TauCeti.Analysis.Matrix.L2OpNorm

import PaperLib.Analysis.Complex.UnitDiskStability
import PaperLib.LinearAlgebra.KalmanObservability.RankSupport
import PaperLib.Optimization.Control.DiscreteLyapunov.DiscreteKYPBase
import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import PaperLib.Optimization.Control.DiscreteH2.LqrSdp
import PaperLib.Optimization.Control.DiscreteH2.PinvSpectral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Papers.arxiv_2510_25452.ControllabilityPK
import Papers.arxiv_2510_25452.LMIStabilization

/-!
# Necessary and Sufficient Conditions for $\Sigma_{\mathrm{stab}}$-Informativity

This module completes the formalization of Section IV of `arXiv:2510.25452v3` (*Data-Driven
Stabilization Using Prior Knowledge on Stabilizability and Controllability*) under standard Lean
axioms:

1. **Openness under rank-one perturbations** (`isSchurStable_add_vecMulVec_of_norm_le`): small
   rank-one perturbations $M + Y u^\top$ preserve Schur stability, proved via the Stein Lyapunov
   matrix $P = \mathrm{steinSeries}(M^\top, I)$ and `Matrix.norm_apply_le_l2_opNorm`.
2. **Necessary conditions for $\Sigma_{\mathrm{stab}}$-informativity** (Theorem 10):
   * `annihilates_reachableSubmodule_of_forall_mem_sigmaD_inter_sigmaStab`: $(A_0 + B_0 K)
     \mathcal{R}(A, B) = \{0\}$ uniformly across all controllability ranks $n_1 \in [0, n]$.
   * `reachableSubmodule_le_range_of_isPkInformative_sigmaStab`: $\mathcal{R}(A, B) \subseteq
     \mathrm{im}\, X_-$ for all $(A, B) \in \Sigma_{\mathcal{D}} \cap \Sigma_{\mathrm{stab}}$.
   * `range_fromRows_eq_of_isPkInformative_sigmaStab_of_rank_lt`: when $\mathrm{rank}\, X_- < n$,
     $\mathrm{im} \begin{bmatrix} X_- \\ U_- \end{bmatrix} = \mathrm{im}\, X_- \times
     \mathbb{R}^m$.
   * `range_trajStatePlus_le_range_trajStateMinus` and
     `range_trajStateMinus_invariant_and_range_mul_le`: $\mathrm{im}\, X_+ \subseteq
     \mathrm{im}\, X_-$ and $A$-invariance / $\mathrm{im}\, B \subseteq \mathrm{im}\, X_-$ for
     trajectory data with $0 < m$, plus `necessary_conditions_of_isPkInformative_sigmaStab`.
3. **Full-rank equivalence** (`isPkInformative_sigmaStab_iff_of_rank_eq`, Theorem 14): when
   $\mathrm{rank}\, X_- = n$, $\Sigma_{\mathrm{stab}}$-informativity coincides with informativity
   for stabilization.
4. **Rank-deficient characterization, reduced-order LMI, and consequences** (Theorem 15,
   Proposition 16, Remark 18):
   `isPkInformative_sigmaStab_iff_range_cond`,
   `exists_lmi_and_isSchurStable_of_isPkInformative_sigmaStab`, and
   `properties_of_isPkInformative_sigmaStab_not_isInformative`.

## Main declarations

* `isSchurStable_add_vecMulVec_of_norm_le`
* `annihilates_reachableSubmodule_of_forall_mem_sigmaD_inter_sigmaStab`
* `reachableSubmodule_le_range_of_isPkInformative_sigmaStab`
* `range_fromRows_eq_of_isPkInformative_sigmaStab_of_rank_lt`
* `range_trajStatePlus_le_range_trajStateMinus`
* `range_trajStateMinus_invariant_and_range_mul_le`
* `necessary_conditions_of_isPkInformative_sigmaStab`
* `isPkInformative_sigmaStab_iff_of_rank_eq`
* `isPkInformative_sigmaStab_iff_range_cond`
* `exists_lmi_and_isSchurStable_of_isPkInformative_sigmaStab`
* `properties_of_isPkInformative_sigmaStab_not_isInformative`

## Source correspondence

Corresponds to `stabilizability.tex`:
* Theorem 10 (`stabilizability.tex:11-22, 98-223`):
  `annihilates_reachableSubmodule_of_forall_mem_sigmaD_inter_sigmaStab`,
  `reachableSubmodule_le_range_of_isPkInformative_sigmaStab`,
  `range_fromRows_eq_of_isPkInformative_sigmaStab_of_rank_lt`,
  `range_trajStatePlus_le_range_trajStateMinus`,
  `range_trajStateMinus_invariant_and_range_mul_le`,
  `necessary_conditions_of_isPkInformative_sigmaStab`.
* Theorem 14 (`stabilizability.tex:429-472`): `isPkInformative_sigmaStab_iff_of_rank_eq`.
* Theorem 15 (`stabilizability.tex:539-548`): `isPkInformative_sigmaStab_iff_range_cond`.
* Proposition 16 (`stabilizability.tex:566-582`):
  `exists_lmi_and_isSchurStable_of_isPkInformative_sigmaStab`.
* Remark 18 (`stabilizability.tex:895-898`):
  `properties_of_isPkInformative_sigmaStab_not_isInformative`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2510_25452

/-! ### 1. Openness of Schur stability under small rank-one perturbations -/

section Openness

open scoped Matrix.Norms.L2Operator

private def entryAbsSum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, |A i j|

private lemma entryAbsSum_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ entryAbsSum A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private lemma entryAbsSum_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    entryAbsSum Aᵀ = entryAbsSum A := by
  dsimp [entryAbsSum]
  rw [Finset.sum_comm]

private lemma entryAbsSum_add_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    entryAbsSum (A + B) ≤ entryAbsSum A + entryAbsSum B := by
  dsimp [entryAbsSum]
  calc ∑ i : Fin n, ∑ j : Fin n, |A i j + B i j|
      ≤ ∑ i : Fin n, ∑ j : Fin n, (|A i j| + |B i j|) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ abs_add_le _ _
    _ = (∑ i : Fin n, ∑ j : Fin n, |A i j|) + ∑ i : Fin n, ∑ j : Fin n, |B i j| := by
        simp only [Finset.sum_add_distrib]

private lemma entryAbsSum_mul_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    entryAbsSum (A * B) ≤ entryAbsSum A * entryAbsSum B := by
  dsimp [entryAbsSum]
  calc ∑ i : Fin n, ∑ j : Fin n, |(A * B) i j|
      ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, |A i k| * |B k j| := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [Matrix.mul_apply]
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        refine Finset.sum_congr rfl fun k _ ↦ abs_mul _ _
    _ = ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, |A i k| * |B k j| :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ k : Fin n, (∑ i : Fin n, |A i k|) * (∑ j : Fin n, |B k j|) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_mul_sum]
    _ ≤ ∑ k : Fin n, (∑ i : Fin n, ∑ k' : Fin n, |A i k'|) * (∑ j : Fin n, |B k j|) := by
        refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact Finset.single_le_sum (fun k' _ ↦ abs_nonneg (A i k')) (Finset.mem_univ k)
    _ = (∑ i : Fin n, ∑ k' : Fin n, |A i k'|) * (∑ k : Fin n, ∑ j : Fin n, |B k j|) := by
        rw [← Finset.mul_sum]

private lemma entryAbsSum_perturbation_le {n : ℕ} (M P N : Matrix (Fin n) (Fin n) ℝ)
    {Ku ε : ℝ} (hKu : 0 ≤ Ku) (hε_one : ε ≤ 1) (hN : entryAbsSum N ≤ Ku * ε) :
    entryAbsSum (M * P * Nᵀ + N * P * Mᵀ + N * P * Nᵀ) ≤
      (2 * entryAbsSum M * entryAbsSum P * Ku + Ku ^ 2 * entryAbsSum P) * ε := by
  have hM0 := entryAbsSum_nonneg M
  have hP0 := entryAbsSum_nonneg P
  have hN0 := entryAbsSum_nonneg N
  have h1 : entryAbsSum (M * P * Nᵀ) ≤ entryAbsSum M * entryAbsSum P * (Ku * ε) := by
    refine (entryAbsSum_mul_le (M * P) Nᵀ).trans ?_
    rw [entryAbsSum_transpose]
    exact mul_le_mul (entryAbsSum_mul_le M P) hN hN0 (mul_nonneg hM0 hP0)
  have h2 : entryAbsSum (N * P * Mᵀ) ≤ entryAbsSum M * entryAbsSum P * (Ku * ε) := by
    refine (entryAbsSum_mul_le (N * P) Mᵀ).trans ?_
    rw [entryAbsSum_transpose]
    have hNP := (entryAbsSum_mul_le N P).trans (mul_le_mul_of_nonneg_right hN hP0)
    calc entryAbsSum (N * P) * entryAbsSum M
        ≤ (Ku * ε * entryAbsSum P) * entryAbsSum M := mul_le_mul_of_nonneg_right hNP hM0
      _ = entryAbsSum M * entryAbsSum P * (Ku * ε) := by ac_rfl
  have h3 : entryAbsSum (N * P * Nᵀ) ≤ Ku ^ 2 * entryAbsSum P * ε := by
    have hNε : entryAbsSum N ≤ Ku := hN.trans (mul_le_of_le_one_right hKu hε_one)
    refine (entryAbsSum_mul_le (N * P) Nᵀ).trans ?_
    rw [entryAbsSum_transpose]
    calc entryAbsSum (N * P) * entryAbsSum N
        ≤ (entryAbsSum N * entryAbsSum P) * entryAbsSum N :=
          mul_le_mul_of_nonneg_right (entryAbsSum_mul_le N P) hN0
      _ ≤ (Ku * entryAbsSum P) * (Ku * ε) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hNε hP0) hN hN0 (mul_nonneg hKu hP0)
      _ = Ku ^ 2 * entryAbsSum P * ε := by
          rw [mul_mul_mul_comm, ← sq, ← mul_assoc]
  have h12 : entryAbsSum (M * P * Nᵀ + N * P * Mᵀ) ≤
      entryAbsSum (M * P * Nᵀ) + entryAbsSum (N * P * Mᵀ) :=
    entryAbsSum_add_le (M * P * Nᵀ) (N * P * Mᵀ)
  have h123 : entryAbsSum (M * P * Nᵀ + N * P * Mᵀ + N * P * Nᵀ) ≤
      entryAbsSum (M * P * Nᵀ + N * P * Mᵀ) + entryAbsSum (N * P * Nᵀ) :=
    entryAbsSum_add_le (M * P * Nᵀ + N * P * Mᵀ) (N * P * Nᵀ)
  calc entryAbsSum (M * P * Nᵀ + N * P * Mᵀ + N * P * Nᵀ)
      ≤ entryAbsSum (M * P * Nᵀ + N * P * Mᵀ) + entryAbsSum (N * P * Nᵀ) := h123
    _ ≤ entryAbsSum (M * P * Nᵀ) + entryAbsSum (N * P * Mᵀ) + entryAbsSum (N * P * Nᵀ) :=
        add_le_add h12 le_rfl
    _ ≤ entryAbsSum M * entryAbsSum P * (Ku * ε) +
          entryAbsSum M * entryAbsSum P * (Ku * ε) + Ku ^ 2 * entryAbsSum P * ε :=
        add_le_add (add_le_add h1 h2) h3
    _ = (2 * entryAbsSum M * entryAbsSum P * Ku + Ku ^ 2 * entryAbsSum P) * ε := by
        rw [← two_mul, add_mul, mul_assoc (2 * entryAbsSum M * entryAbsSum P) Ku ε]
        congr 1
        ac_rfl

private lemma abs_dotProduct_mulVec_le {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    |x ⬝ᵥ (E *ᵥ x)| ≤ entryAbsSum E * (x ⬝ᵥ x) := by
  have hterm : ∀ i j : Fin n, |x i * x j| ≤ x ⬝ᵥ x := by
    intro i j
    have h2 : 2 * |x i * x j| ≤ x i ^ 2 + x j ^ 2 := by
      have hsq : 0 ≤ (|x i| - |x j|) ^ 2 := sq_nonneg _
      have hab : |x i * x j| = |x i| * |x j| := abs_mul _ _
      nlinarith [sq_abs (x i), sq_abs (x j)]
    have hxi : x i ^ 2 ≤ x ⬝ᵥ x := by
      have hi : x i * x i ≤ ∑ k : Fin n, x k * x k :=
        Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (x k)) (Finset.mem_univ i)
      simpa [dotProduct, sq] using hi
    have hxj : x j ^ 2 ≤ x ⬝ᵥ x := by
      have hj : x j * x j ≤ ∑ k : Fin n, x k * x k :=
        Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (x k)) (Finset.mem_univ j)
      simpa [dotProduct, sq] using hj
    linarith
  have hsum : x ⬝ᵥ (E *ᵥ x) = ∑ i : Fin n, ∑ j : Fin n, E i j * (x i * x j) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  calc |∑ i : Fin n, ∑ j : Fin n, E i j * (x i * x j)|
      ≤ ∑ i : Fin n, |∑ j : Fin n, E i j * (x i * x j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, |E i j * (x i * x j)| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, |E i j| * (x ⬝ᵥ x) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hterm i j) (abs_nonneg _)
    _ = entryAbsSum E * (x ⬝ᵥ x) := by
        dsimp [entryAbsSum]
        simp_rw [← Finset.sum_mul]

/-- Small rank-one perturbations preserve Schur stability: if `M` is Schur stable and
`u : Fin n → ℝ`, then there exists `ε > 0` such that `M + vecMulVec (fun i ↦ Y i 0) u` is
Schur stable whenever `‖Y‖ ≤ ε` in the `ℓ²` operator norm. -/
theorem isSchurStable_add_vecMulVec_of_norm_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSchurStable) (u : Fin n → ℝ) :
    ∃ ε > 0, ∀ Y : Matrix (Fin n) (Fin 1) ℝ, ‖Y‖ ≤ ε →
      (M + Matrix.vecMulVec (fun i ↦ Y i 0) u).IsSchurStable := by
  have hMt : Mᵀ.IsSchurStable := hM.transpose
  set P : Matrix (Fin n) (Fin n) ℝ := Matrix.steinSeries Mᵀ 1
  have hP_pos : P.PosDef := hMt.posDef_steinSeries Matrix.PosDef.one
  have hP_symm : P.IsSymm := hP_pos.isHermitian.isSymm
  have hP_lyap : P - M * P * Mᵀ = 1 := by
    have hst := hMt.steinLinearMap_steinSeries (1 : Matrix (Fin n) (Fin n) ℝ)
    simpa [P, Matrix.steinLinearMap_apply] using hst
  set Ku : ℝ := (n : ℝ) * ∑ j : Fin n, |u j|
  set C : ℝ := 2 * entryAbsSum M * entryAbsSum P * Ku + Ku ^ 2 * entryAbsSum P
  have hKu : 0 ≤ Ku := mul_nonneg (Nat.cast_nonneg n) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hC : 0 ≤ C := by
    have hM0 := entryAbsSum_nonneg M
    have hP0 := entryAbsSum_nonneg P
    positivity
  set ε : ℝ := min 1 ((1 / 2 : ℝ) / (C + 1))
  have hε_pos : 0 < ε := lt_min one_pos (div_pos (by norm_num) (by linarith))
  have hε_le_one : ε ≤ 1 := min_le_left _ _
  have hCε : C * ε ≤ 1 / 2 := by
    have hε_le : ε ≤ (1 / 2 : ℝ) / (C + 1) := min_le_right _ _
    calc C * ε ≤ C * ((1 / 2 : ℝ) / (C + 1)) := mul_le_mul_of_nonneg_left hε_le hC
      _ ≤ (C + 1) * ((1 / 2 : ℝ) / (C + 1)) := by gcongr; linarith
      _ = 1 / 2 := by
          have hne : C + 1 ≠ 0 := by linarith
          field_simp [hne]
  refine ⟨ε, hε_pos, fun Y hY ↦ ?_⟩
  set N : Matrix (Fin n) (Fin n) ℝ := Matrix.vecMulVec (fun i ↦ Y i 0) u
  have hN_sum : entryAbsSum N ≤ Ku * ε := by
    dsimp [entryAbsSum, N]
    calc ∑ i : Fin n, ∑ j : Fin n, |Y i 0 * u j|
        ≤ ∑ i : Fin n, ∑ j : Fin n, ε * |u j| := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul]
          have hYi : |Y i 0| ≤ ε := by
            simpa [Real.norm_eq_abs] using (Matrix.norm_apply_le_l2_opNorm Y i 0).trans hY
          exact mul_le_mul_of_nonneg_right hYi (abs_nonneg _)
      _ = Ku * ε := by
          simp only [Ku, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← Finset.mul_sum]
          ring
  set E : Matrix (Fin n) (Fin n) ℝ := M * P * Nᵀ + N * P * Mᵀ + N * P * Nᵀ
  have hE_symm : E.IsSymm := by
    dsimp [E]
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_mul, hP_symm.eq]
    simp only [Matrix.transpose_transpose, Matrix.mul_assoc]
    abel
  have hE_sum : entryAbsSum E ≤ 1 / 2 :=
    (entryAbsSum_perturbation_le M P N hKu hε_le_one hN_sum).trans hCε
  have hdiff_eq :
      Matrix.steinLinearMap (M + N)ᵀ P - (1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) =
        (1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - E := by
    rw [Matrix.steinLinearMap_apply, Matrix.transpose_transpose, Matrix.transpose_add,
      Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
    have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) - (1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) =
        (1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      conv_lhs => arg 1; rw [← one_smul ℝ (1 : Matrix (Fin n) (Fin n) ℝ)]
      rw [← sub_smul]
      norm_num
    calc P - ((M * P * Mᵀ + N * P * Mᵀ) + (M * P * Nᵀ + N * P * Nᵀ)) -
            (1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)
        = (P - M * P * Mᵀ) - (1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - E := by
          dsimp [E]; abel
      _ = (1 : Matrix (Fin n) (Fin n) ℝ) - (1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - E := by
          rw [hP_lyap]
      _ = (1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - E := by rw [h1]
  have hdiff_psd : (Matrix.steinLinearMap (M + N)ᵀ P -
      (1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
    rw [hdiff_eq, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, star_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
        hE_symm.eq]
    · have hquad : star x ⬝ᵥ (((1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - E) *ᵥ x) =
          (1 / 2 : ℝ) * (x ⬝ᵥ x) - x ⬝ᵥ (E *ᵥ x) := by
        rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_sub, dotProduct_smul, smul_eq_mul]
      have hxx : 0 ≤ x ⬝ᵥ x := by
        simpa [dotProduct] using Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
      have hEx : x ⬝ᵥ (E *ᵥ x) ≤ (1 / 2 : ℝ) * (x ⬝ᵥ x) :=
        (le_abs_self _).trans ((abs_dotProduct_mulVec_le E x).trans
          (mul_le_mul_of_nonneg_right hE_sum hxx))
      linarith
  have hQ0 : ((1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num)
  have hstein_pd : (Matrix.steinLinearMap (M + N)ᵀ P).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    have hsplit : Matrix.steinLinearMap (M + N)ᵀ P =
        (1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) +
          (Matrix.steinLinearMap (M + N)ᵀ P - (1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
      abel
    have hdiff_mp := Matrix.posSemidef_iff_dotProduct_mulVec.mp hdiff_psd
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rw [hsplit]
      exact hQ0.isHermitian.add hdiff_mp.1
    · rw [hsplit, Matrix.add_mulVec, dotProduct_add]
      exact add_pos_of_pos_of_nonneg (hQ0.dotProduct_mulVec_pos hx) (hdiff_mp.2 x)
  exact Matrix.isSchurStable_transpose_iff.mp
    (Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mpr
      ⟨P, Matrix.steinLinearMap (M + N)ᵀ P, hP_pos, hstein_pd, rfl⟩)

end Openness

/-! ### 2. Necessary conditions for $\Sigma_{\mathrm{stab}}$-informativity (Theorem 10) -/

section NecessaryConditions

open scoped Matrix.Norms.L2Operator

private lemma submatrix_mul_id {α β γ δ₁ δ₃ : Type*} [Fintype β]
    (e₁ : δ₁ → α) (e₃ : δ₃ → γ) (M : Matrix α β ℝ) (N : Matrix β γ ℝ) :
    (M * N).submatrix e₁ e₃ = M.submatrix e₁ id * N.submatrix id e₃ := by
  ext i j; rfl

private lemma submatrix_smul_eq {α β δ₁ δ₂ : Type*}
    (c : ℝ) (M : Matrix α β ℝ) (e₁ : δ₁ → α) (e₂ : δ₂ → β) :
    (c • M).submatrix e₁ e₂ = c • M.submatrix e₁ e₂ := rfl

private lemma submatrix_add_eq {α β δ₁ δ₂ : Type*}
    (M N : Matrix α β ℝ) (e₁ : δ₁ → α) (e₂ : δ₂ → β) :
    (M + N).submatrix e₁ e₂ = M.submatrix e₁ e₂ + N.submatrix e₁ e₂ := rfl

private lemma col_add_mul_eq {α β γ δ : Type*} [Fintype β] [Fintype γ]
    (A : Matrix α β ℝ) (B : Matrix α γ ℝ) (K : Matrix γ β ℝ) (Tinv : Matrix β δ ℝ) (j : δ) :
    ((A + B * K) * Tinv).col j = A *ᵥ Tinv.col j + B *ᵥ (K * Tinv).col j := by
  ext r
  simp [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_apply, Matrix.mulVec, dotProduct]

private lemma isSchurStable_submatrix_equiv {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (e : n₁ ≃ n₂) (A : Matrix n₂ n₂ ℝ) :
    (A.submatrix e e).IsSchurStable ↔ A.IsSchurStable := by
  have hreidx : Matrix.reindex e.symm e.symm A = A.submatrix e e := by
    ext i j; simp [Matrix.reindex_apply]
  rw [← hreidx, Matrix.isSchurStable_reindex]

private lemma isStabilizable_submatrix_equiv {n₁ n₂ m : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [Fintype m]
    (e : n₁ ≃ n₂) (A : Matrix n₂ n₂ ℝ) (B : Matrix n₂ m ℝ) :
    Matrix.IsStabilizable (A.submatrix e e) (B.submatrix e id) ↔ Matrix.IsStabilizable A B := by
  simp only [← exists_isSchurStable_add_iff_isStabilizable]
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨K.submatrix id e.symm, ?_⟩
    have hsub : (A + B * K.submatrix id e.symm).submatrix e e =
        A.submatrix e e + B.submatrix e id * K := by
      ext i j; simp [Matrix.submatrix_apply, Matrix.mul_apply]
    exact (isSchurStable_submatrix_equiv e _).mp (hsub ▸ hK)
  · rintro ⟨K, hK⟩
    refine ⟨K.submatrix id e, ?_⟩
    have hsub : (A + B * K).submatrix e e =
        A.submatrix e e + B.submatrix e id * K.submatrix id e := by
      ext i j; simp [Matrix.submatrix_apply, Matrix.mul_apply]
    rw [← hsub, isSchurStable_submatrix_equiv]
    exact hK

private lemma conj_add_mul_submatrix {n m n₁ : ℕ} (e : Fin n₁ ⊕ Fin (n - n₁) ≃ Fin n)
    {T_mat A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {A₁₁ : Matrix (Fin n₁) (Fin n₁) ℝ} {A₁₂ : Matrix (Fin n₁) (Fin (n - n₁)) ℝ}
    {A₂₂ : Matrix (Fin (n - n₁)) (Fin (n - n₁)) ℝ} {B₁ : Matrix (Fin n₁) (Fin m) ℝ}
    (hTAT : (T_mat * A * T_mat⁻¹).submatrix e e = Matrix.fromBlocks A₁₁ A₁₂ 0 A₂₂)
    (hTB : (T_mat * B).submatrix e id = Matrix.fromRows B₁ 0)
    (K : Matrix (Fin m) (Fin n) ℝ)
    {F : Matrix (Fin m) (Fin n₁) ℝ} {G : Matrix (Fin m) (Fin (n - n₁)) ℝ}
    (hK : (K * T_mat⁻¹).submatrix id e = Matrix.fromCols F G) :
    (T_mat * (A + B * K) * T_mat⁻¹).submatrix e e =
      Matrix.fromBlocks (A₁₁ + B₁ * F) (A₁₂ + B₁ * G) 0 A₂₂ := by
  have hlin : T_mat * (A + B * K) * T_mat⁻¹ =
      T_mat * A * T_mat⁻¹ + (T_mat * B) * (K * T_mat⁻¹) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  have hprod : ((T_mat * B) * (K * T_mat⁻¹)).submatrix e e =
      Matrix.fromBlocks (B₁ * F) (B₁ * G) 0 0 := by
    calc ((T_mat * B) * (K * T_mat⁻¹)).submatrix e e
        = (T_mat * B).submatrix e id * (K * T_mat⁻¹).submatrix id e :=
          submatrix_mul_id e e _ _
      _ = Matrix.fromRows B₁ 0 * Matrix.fromCols F G := by rw [hTB, hK]
      _ = Matrix.fromBlocks (B₁ * F) (B₁ * G) 0 0 := by
          rw [Matrix.fromRows_mul_fromCols, Matrix.zero_mul, Matrix.zero_mul]
  rw [hlin, submatrix_add_eq, hTAT, hprod, Matrix.fromBlocks_add, add_zero, add_zero]

private lemma eq_zero_of_isSymm_of_pow_eq_zero {p : ℕ} {B : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.IsSymm) : ∀ k : ℕ, B ^ k = 0 → B = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    rcases Nat.lt_trichotomy k 1 with h0 | rfl | hge
    · have hk0 : k = 0 := by omega
      subst hk0
      rw [pow_zero] at hk
      calc B = B * 1 := (Matrix.mul_one B).symm
        _ = B * 0 := by rw [hk]
        _ = 0 := Matrix.mul_zero B
    · simpa using hk
    · let m : ℕ := (k + 1) / 2
      have hm_lt : m < k := by omega
      have hB2m : B ^ (2 * m) = 0 := by
        rw [show 2 * m = k + (2 * m - k) by omega, pow_add, hk, zero_mul]
      have hBm_symm : (B ^ m).IsSymm := by
        rw [Matrix.IsSymm, Matrix.transpose_pow, hB.eq]
      have hBm_sq : (B ^ m)ᴴ * (B ^ m) = 0 := by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial, hBm_symm.eq, ← pow_add,
          show m + m = 2 * m by omega, hB2m]
      have hBm_tr : ((B ^ m)ᴴ * (B ^ m)).trace = 0 := by rw [hBm_sq, Matrix.trace_zero]
      exact ih m hm_lt (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hBm_tr)

private lemma eq_zero_of_isNilpotent_transpose_mul {n p : ℕ}
    {N : Matrix (Fin n) (Fin p) ℝ} (hN : IsNilpotent (Nᵀ * N)) : N = 0 := by
  obtain ⟨k, hk⟩ := hN
  have hsymm : (Nᵀ * N).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hNtN : Nᵀ * N = 0 := eq_zero_of_isSymm_of_pow_eq_zero hsymm k hk
  have htr : (Nᴴ * N).trace = 0 := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hNtN, Matrix.trace_zero]
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp htr

/-- **Theorem 10(a)**: if `K` stabilizes every system in `SigmaD ∩ SigmaStab`, then
`(A₀ + B₀ * K) *ᵥ v = 0` for every `(A, B) ∈ SigmaD ∩ SigmaStab`, every `(A₀, B₀) ∈ SigmaDZero`,
and every vector `v ∈ Matrix.reachableSubmodule A B`. -/
theorem annihilates_reachableSubmodule_of_forall_mem_sigmaD_inter_sigmaStab {n m T : ℕ}
    {Xminus : Matrix (Fin n) (Fin T) ℝ} {Uminus : Matrix (Fin m) (Fin T) ℝ}
    {Xplus : Matrix (Fin n) (Fin T) ℝ} (K : Matrix (Fin m) (Fin n) ℝ)
    (hK : ∀ p ∈ SigmaD Xminus Uminus Xplus ∩ SigmaStab n m, (p.1 + p.2 * K).IsSchurStable) :
    ∀ A B, (A, B) ∈ SigmaD Xminus Uminus Xplus ∩ SigmaStab n m →
      ∀ A₀ B₀, (A₀, B₀) ∈ SigmaDZero Xminus Uminus →
        ∀ v ∈ Matrix.reachableSubmodule A B, (A₀ + B₀ * K) *ᵥ v = 0 := by
  intro A B hAB A₀ B₀ h0 v hv
  let n₁ : ℕ := Matrix.controllabilityRank A B
  let e : Fin n₁ ⊕ Fin (n - n₁) ≃ Fin n :=
    kalmanCtrlBlockEquiv (by simpa using Matrix.controllabilityRank_le A B)
  obtain ⟨T_mat, A₁₁, A₁₂, A₂₂, B₁, hTdet, hTAT, hTB, hCtrl, _, hzero_inr⟩ :=
    exists_kalman_controllable_decomposition A B
  have hTinvT : T_mat⁻¹ * T_mat = 1 := Matrix.nonsing_inv_mul T_mat hTdet
  have hTTinv : T_mat * T_mat⁻¹ = 1 := Matrix.mul_nonsing_inv T_mat hTdet
  have hA22 : A₂₂.IsSchurStable := by
    have hconj : Matrix.IsStabilizable (T_mat * A * T_mat⁻¹) (T_mat * B) :=
      (isStabilizable_conj hTdet).mpr (mem_sigmaStab_iff.mp hAB.2)
    have hsub : Matrix.IsStabilizable ((T_mat * A * T_mat⁻¹).submatrix e e)
        ((T_mat * B).submatrix e id) :=
      (isStabilizable_submatrix_equiv e _ _).mpr hconj
    rw [hTAT, hTB, isStabilizable_fromBlocks_zero₂₁_zero] at hsub
    exact hsub.2
  let N : Matrix (Fin n) (Fin n₁) ℝ := (((A₀ + B₀ * K) * T_mat⁻¹).submatrix id e).toCols₁
  let M : Matrix (Fin n) (Fin (n - n₁)) ℝ := (((A₀ + B₀ * K) * T_mat⁻¹).submatrix id e).toCols₂
  let F : Matrix (Fin m) (Fin n₁) ℝ := ((K * T_mat⁻¹).submatrix id e).toCols₁
  let G : Matrix (Fin m) (Fin (n - n₁)) ℝ := ((K * T_mat⁻¹).submatrix id e).toCols₂
  let Z : Matrix (Fin n₁) (Fin n) ℝ := Nᵀ
  let Zblk : Matrix (Fin n₁ ⊕ Fin (n - n₁)) (Fin n) ℝ := Matrix.fromRows Z 0
  let M_lift : Matrix (Fin n) (Fin n) ℝ := T_mat⁻¹ * Zblk.submatrix e.symm id
  have hTM_lift : (T_mat * M_lift).submatrix e id = Zblk := by
    have h1 : T_mat * M_lift = Zblk.submatrix e.symm id := by
      dsimp [M_lift]; rw [← Matrix.mul_assoc, hTTinv, Matrix.one_mul]
    rw [h1]; ext p q; simp [Matrix.submatrix_apply]
  let Rmat : Matrix (Fin n₁) (Fin n) ℝ := Z * A₀ * T_mat⁻¹
  let R₁ : Matrix (Fin n₁) (Fin n₁) ℝ := (Rmat.submatrix id e).toCols₁
  let R₂ : Matrix (Fin n₁) (Fin (n - n₁)) ℝ := (Rmat.submatrix id e).toCols₂
  have hTM_A : (T_mat * (M_lift * A₀) * T_mat⁻¹).submatrix e e =
      Matrix.fromBlocks R₁ R₂ 0 0 := by
    let Q := (A₀ * T_mat⁻¹).submatrix id e
    have hZQ : Z * Q = Matrix.fromCols R₁ R₂ := by
      rw [← show Rmat.submatrix id e = Matrix.fromCols R₁ R₂ from (Matrix.fromCols_toCols _).symm]
      change Z * ((A₀ * T_mat⁻¹).submatrix id e) = (Z * A₀ * T_mat⁻¹).submatrix id e
      rw [Matrix.mul_assoc]; rfl
    have hZQ_cols : Z * Q.toCols₁ = R₁ ∧ Z * Q.toCols₂ = R₂ := by
      have hQ : Q = Matrix.fromCols Q.toCols₁ Q.toCols₂ := (Matrix.fromCols_toCols Q).symm
      rw [hQ, Matrix.mul_fromCols] at hZQ
      exact ⟨by ext i j; simpa using congrFun (congrFun hZQ i) (Sum.inl j),
        by ext i j; simpa using congrFun (congrFun hZQ i) (Sum.inr j)⟩
    calc (T_mat * (M_lift * A₀) * T_mat⁻¹).submatrix e e
        = ((T_mat * M_lift) * (A₀ * T_mat⁻¹)).submatrix e e := by
          simp only [Matrix.mul_assoc]
      _ = (T_mat * M_lift).submatrix e id * Q := submatrix_mul_id e e _ _
      _ = Matrix.fromRows Z 0 * Matrix.fromCols Q.toCols₁ Q.toCols₂ := by
          rw [hTM_lift]; dsimp [Zblk]; conv_lhs => rw [← Matrix.fromCols_toCols Q]
      _ = Matrix.fromBlocks (Z * Q.toCols₁) (Z * Q.toCols₂) 0 0 := by
          rw [Matrix.fromRows_mul_fromCols, Matrix.zero_mul, Matrix.zero_mul]
      _ = Matrix.fromBlocks R₁ R₂ 0 0 := by rw [hZQ_cols.1, hZQ_cols.2]
  have hTM_B : (T_mat * (M_lift * B₀)).submatrix e id = Matrix.fromRows (Z * B₀) 0 := by
    calc (T_mat * (M_lift * B₀)).submatrix e id
        = ((T_mat * M_lift) * B₀).submatrix e id := by rw [← Matrix.mul_assoc T_mat M_lift B₀]
      _ = (T_mat * M_lift).submatrix e id * B₀ := submatrix_mul_id e id _ _
      _ = Matrix.fromRows (Z * B₀) 0 := by
          rw [hTM_lift]; dsimp [Zblk]; rw [Matrix.fromRows_mul, Matrix.zero_mul]
  obtain ⟨S, _, hS⟩ := isControllable_add_smul_except_finite (mem_sigmaCont_iff.mpr hCtrl)
    R₁ (Z * B₀)
  have hABK_sub : (T_mat * (A + B * K) * T_mat⁻¹).submatrix e e =
      Matrix.fromBlocks (A₁₁ + B₁ * F) (A₁₂ + B₁ * G) 0 A₂₂ :=
    conj_add_mul_submatrix e hTAT hTB K (Matrix.fromCols_toCols _).symm
  have h0K_sub : (T_mat * (M_lift * (A₀ + B₀ * K)) * T_mat⁻¹).submatrix e e =
      Matrix.fromBlocks (Z * N) (Z * M) 0 0 := by
    calc (T_mat * (M_lift * (A₀ + B₀ * K)) * T_mat⁻¹).submatrix e e
        = ((T_mat * M_lift) * ((A₀ + B₀ * K) * T_mat⁻¹)).submatrix e e := by
          simp only [Matrix.mul_assoc]
      _ = (T_mat * M_lift).submatrix e id * ((A₀ + B₀ * K) * T_mat⁻¹).submatrix id e :=
          submatrix_mul_id e e _ _
      _ = Matrix.fromRows Z 0 * Matrix.fromCols N M := by
          rw [hTM_lift, ← Matrix.fromCols_toCols (((A₀ + B₀ * K) * T_mat⁻¹).submatrix id e)]
      _ = Matrix.fromBlocks (Z * N) (Z * M) 0 0 := by
          rw [Matrix.fromRows_mul_fromCols, Matrix.zero_mul, Matrix.zero_mul]
  have hray : ∀ α : ℝ, α ∉ (S : Set ℝ) →
      ((A₁₁ + B₁ * F) + α • (Z * N)).IsSchurStable := by
    intro α hα
    let Aα : Matrix (Fin n) (Fin n) ℝ := A + α • (M_lift * A₀)
    let Bα : Matrix (Fin n) (Fin m) ℝ := B + α • (M_lift * B₀)
    have hDα : (Aα, Bα) ∈ SigmaD Xminus Uminus Xplus :=
      (add_mem_sigmaD_iff hAB.1).mpr (smul_mem_sigmaDZero α (mul_mem_sigmaDZero M_lift h0))
    have hTAα : (T_mat * Aα * T_mat⁻¹).submatrix e e =
        Matrix.fromBlocks (A₁₁ + α • R₁) (A₁₂ + α • R₂) 0 A₂₂ := by
      have hlin : T_mat * Aα * T_mat⁻¹ =
          T_mat * A * T_mat⁻¹ + α • (T_mat * (M_lift * A₀) * T_mat⁻¹) := by
        dsimp [Aα]; rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [hlin, submatrix_add_eq, submatrix_smul_eq, hTAT, hTM_A, Matrix.fromBlocks_smul,
        Matrix.fromBlocks_add, smul_zero, add_zero, smul_zero, add_zero]
    have hTBα : (T_mat * Bα).submatrix e id = Matrix.fromRows (B₁ + α • (Z * B₀)) 0 := by
      have hlin : T_mat * Bα = T_mat * B + α • (T_mat * (M_lift * B₀)) := by
        dsimp [Bα]; rw [Matrix.mul_add, Matrix.mul_smul]
      rw [hlin, submatrix_add_eq, submatrix_smul_eq, hTB, hTM_B]
      ext (i | i') l <;> simp
    have hStabα : (Aα, Bα) ∈ SigmaStab n m := by
      rw [mem_sigmaStab_iff, ← isStabilizable_conj hTdet, ← isStabilizable_submatrix_equiv e,
        hTAα, hTBα, isStabilizable_fromBlocks_zero₂₁_zero]
      exact ⟨Matrix.IsControllable.isStabilizable
        (mem_sigmaCont_iff.mp (hS α (Finset.mem_coe.not.mp hα))), hA22⟩
    have hcl_conj : ((T_mat * (Aα + Bα * K) * T_mat⁻¹).submatrix e e).IsSchurStable := by
      rw [isSchurStable_submatrix_equiv]
      exact (Matrix.isSchurStable_conj hTdet).mpr (hK (Aα, Bα) ⟨hDα, hStabα⟩)
    have hcl_eq : (T_mat * (Aα + Bα * K) * T_mat⁻¹).submatrix e e =
        Matrix.fromBlocks ((A₁₁ + B₁ * F) + α • (Z * N))
          ((A₁₂ + B₁ * G) + α • (Z * M)) 0 A₂₂ := by
      have hdecomp : Aα + Bα * K = (A + B * K) + α • (M_lift * (A₀ + B₀ * K)) := by
        dsimp [Aα, Bα]
        rw [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_add, smul_add]
        simp only [Matrix.mul_assoc]; abel
      rw [hdecomp, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        submatrix_add_eq, submatrix_smul_eq, hABK_sub, h0K_sub, Matrix.fromBlocks_smul,
        Matrix.fromBlocks_add, smul_zero, add_zero, smul_zero, add_zero]
    rw [hcl_eq, Matrix.isSchurStable_fromBlocks_zero₂₁] at hcl_conj
    exact hcl_conj.1
  have hnil : IsNilpotent (Z * N) :=
    (isNilpotent_and_forall_isSchurStable_add_smul (ε := 0) S.finite_toSet
      (A₁₁ + B₁ * F) (Z * N) (fun δ _ hδ ↦ hray δ hδ)).1
  have hN0 : N = 0 := eq_zero_of_isNilpotent_transpose_mul hnil
  ext p
  have hv_eq : (A₀ + B₀ * K) *ᵥ v = ((A₀ + B₀ * K) * T_mat⁻¹) *ᵥ (T_mat *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hTinvT, Matrix.mul_one]
  rw [hv_eq, Matrix.mulVec, dotProduct, ← Equiv.sum_comp e, Fintype.sum_sum_type]
  have h1 : ∀ i : Fin n₁, ((A₀ + B₀ * K) * T_mat⁻¹) p (e (Sum.inl i)) = 0 := fun i ↦ by
    change N p i = 0; rw [hN0]; rfl
  have h2 : ∀ j : Fin (n - n₁), (T_mat *ᵥ v) (e (Sum.inr j)) = 0 := hzero_inr v hv
  simp [h1, h2]

/-- Reachable subspace inclusion (Eq. (26)): if the data are
`SigmaStab`-informative for stabilization, then `Matrix.reachableSubmodule A B ≤ LinearMap.range
Xminus.mulVecLin` for every `(A, B) ∈ SigmaD Xminus Uminus Xplus ∩ SigmaStab n m`. -/
theorem reachableSubmodule_le_range_of_isPkInformative_sigmaStab {n m T : ℕ}
    {Xminus : Matrix (Fin n) (Fin T) ℝ} {Uminus : Matrix (Fin m) (Fin T) ℝ}
    {Xplus : Matrix (Fin n) (Fin T) ℝ}
    (hinf : IsPkInformativeForStabilization Xminus Uminus Xplus (SigmaStab n m))
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hAB : (A, B) ∈ SigmaD Xminus Uminus Xplus ∩ SigmaStab n m) :
    Matrix.reachableSubmodule A B ≤ LinearMap.range Xminus.mulVecLin := by
  classical
  obtain ⟨K, hK⟩ := isPkInformativeForStabilization_iff.mp hinf
  let V : Submodule ℝ (Fin n → ℝ) := LinearMap.range Xminus.mulVecLin
  obtain ⟨W, hVW⟩ := Submodule.exists_isCompl V
  let eVW : (V × W) ≃ₗ[ℝ] (Fin n → ℝ) := Submodule.prodEquivOfIsCompl V W hVW
  let f : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    (Submodule.subtype W).comp ((LinearMap.snd ℝ V W).comp eVW.symm.toLinearMap)
  let bStd : Module.Basis (Fin n) ℝ (Fin n → ℝ) := Pi.basisFun ℝ (Fin n)
  let A₀ : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix bStd bStd f
  have hA₀_mulVec : ∀ x : Fin n → ℝ, A₀ *ᵥ x = f x := by
    intro x
    have hx_sum : ∑ j : Fin n, x j • bStd j = x := by
      ext i; simp [bStd, Finset.sum_apply, Pi.single_apply]
    have hcol : ∀ i j : Fin n, A₀ i j = f (bStd j) i := fun i j ↦ by simp [A₀, bStd]
    ext i
    calc (A₀ *ᵥ x) i = ∑ j : Fin n, A₀ i j * x j := rfl
      _ = ∑ j : Fin n, (x j • f (bStd j)) i :=
          Finset.sum_congr rfl fun j _ ↦ by simp [hcol i j, mul_comm]
      _ = (∑ j : Fin n, x j • f (bStd j)) i := by simp [Finset.sum_apply]
      _ = f (∑ j : Fin n, x j • bStd j) i := by simp only [map_sum, map_smul]
      _ = f x i := by rw [hx_sum]
  have hf_zero_iff : ∀ x : Fin n → ℝ, f x = 0 ↔ x ∈ V := by
    intro x
    constructor
    · intro hfx
      let p := eVW.symm x
      have hp2 : (p.2 : Fin n → ℝ) = 0 := by simpa [f, p] using hfx
      have hx : x = (p.1 : Fin n → ℝ) := by
        rw [← eVW.apply_symm_apply x]
        change (p.1 : Fin n → ℝ) + (p.2 : Fin n → ℝ) = (p.1 : Fin n → ℝ)
        rw [hp2, add_zero]
      rw [hx]; exact p.1.2
    · intro hx
      have heq : eVW.symm x = (⟨x, hx⟩, 0) :=
        Submodule.prodEquivOfIsCompl_symm_apply_left V W hVW ⟨x, hx⟩
      simp [f, heq]
  have hA₀_mem : (A₀, (0 : Matrix (Fin n) (Fin m) ℝ)) ∈ SigmaDZero Xminus Uminus := by
    rw [mem_sigmaDZero_iff, Matrix.zero_mul, add_zero]
    ext i t
    have hXt : Xminus *ᵥ Pi.single t (1 : ℝ) ∈ V := ⟨Pi.single t 1, rfl⟩
    have h0 := congrFun ((hA₀_mulVec (Xminus *ᵥ Pi.single t 1)).trans
      ((hf_zero_iff _).mpr hXt)) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using h0
  intro v hv
  have hzero := annihilates_reachableSubmodule_of_forall_mem_sigmaD_inter_sigmaStab K
    (fun p hp ↦ hK p.1 p.2 hp) A B hAB A₀ 0 hA₀_mem v hv
  rw [Matrix.zero_mul, add_zero, hA₀_mulVec] at hzero
  exact (hf_zero_iff v).mp hzero

private lemma fromRows_range_le_prod {n m T : ℕ}
    (Xminus : Matrix (Fin n) (Fin T) ℝ) (Uminus : Matrix (Fin m) (Fin T) ℝ) :
    LinearMap.range (Matrix.fromRows Xminus Uminus).mulVecLin ≤
      Submodule.map
        (LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin m) ℝ ℝ).symm.toLinearMap
        ((LinearMap.range Xminus.mulVecLin).prod ⊤) := by
  rintro _ ⟨w, rfl⟩
  let eqv := LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin m) ℝ ℝ
  have hpair : eqv.symm (Xminus *ᵥ w, Uminus *ᵥ w) = Matrix.fromRows Xminus Uminus *ᵥ w := by
    ext (i | j) <;> simp [eqv, Matrix.fromRows_mulVec]
  change Matrix.fromRows Xminus Uminus *ᵥ w ∈ _
  rw [← hpair]
  exact Submodule.mem_map_of_mem (Submodule.mem_prod.mpr ⟨⟨w, rfl⟩, Submodule.mem_top⟩)

private lemma rank_lt_implies_range_lt_top {n T : ℕ} (Xminus : Matrix (Fin n) (Fin T) ℝ)
    (hrank : Xminus.rank < n) :
    LinearMap.range Xminus.mulVecLin < ⊤ := by
  rw [lt_top_iff_ne_top]
  intro htop
  have hdim : Xminus.rank = n := by
    rw [Matrix.rank, htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  omega

/-- **Theorem 10(b)**: if `(Atrue, Btrue) ∈ SigmaD ∩ SigmaStab`, the data are
`SigmaStab`-informative for stabilization, and `Xminus.rank < n`, then
`range (fromRows Xminus Uminus) = range Xminus × ℝᵐ`. -/
theorem range_fromRows_eq_of_isPkInformative_sigmaStab_of_rank_lt {n m T : ℕ}
    {Xminus : Matrix (Fin n) (Fin T) ℝ} {Uminus : Matrix (Fin m) (Fin T) ℝ}
    {Xplus : Matrix (Fin n) (Fin T) ℝ}
    {Atrue : Matrix (Fin n) (Fin n) ℝ} {Btrue : Matrix (Fin n) (Fin m) ℝ}
    (htrue : (Atrue, Btrue) ∈ SigmaD Xminus Uminus Xplus ∩ SigmaStab n m)
    (hinf : IsPkInformativeForStabilization Xminus Uminus Xplus (SigmaStab n m))
    (hrank : Xminus.rank < n) :
    LinearMap.range (Matrix.fromRows Xminus Uminus).mulVecLin =
      Submodule.map
        (LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin m) ℝ ℝ).symm.toLinearMap
        ((LinearMap.range Xminus.mulVecLin).prod ⊤) := by
  let V : Submodule ℝ (Fin n → ℝ) := LinearMap.range Xminus.mulVecLin
  have hV_lt : V < ⊤ := rank_lt_implies_range_lt_top Xminus hrank
  obtain ⟨K, hKtrue⟩ := mem_sigmaStab_iff_exists_add.mp htrue.2
  have hη_zero : ∀ (ξ : Fin n → ℝ) (η : Fin m → ℝ),
      ξ ᵥ* Xminus + η ᵥ* Uminus = 0 → η = 0 := by
    intro ξ η hξη
    obtain ⟨ε, hε, hopen⟩ := isSchurStable_add_vecMulVec_of_norm_le hKtrue (ξ + η ᵥ* K)
    let N₀ : Matrix (Fin 1) (Fin m) ℝ := Matrix.of fun _ j ↦ η j
    have hall : ∀ Y : Matrix (Fin n) (Fin 1) ℝ, ‖Y‖ ≤ ε →
        LinearMap.range (Btrue + Y * N₀).mulVecLin ≤ V := by
      intro Y hY
      let y : Fin n → ℝ := fun i ↦ Y i 0
      let A' : Matrix (Fin n) (Fin n) ℝ := Atrue + Matrix.vecMulVec y ξ
      let B' : Matrix (Fin n) (Fin m) ℝ := Btrue + Matrix.vecMulVec y η
      have h0 : (Matrix.vecMulVec y ξ, Matrix.vecMulVec y η) ∈ SigmaDZero Xminus Uminus := by
        rw [mem_sigmaDZero_iff]
        ext i t
        have hdot : (∑ k : Fin n, ξ k * Xminus k t) + ∑ k : Fin m, η k * Uminus k t = 0 := by
          simpa [Matrix.vecMul, dotProduct] using congrFun hξη t
        rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
        simp_rw [Matrix.vecMulVec_apply, mul_assoc, ← Finset.mul_sum]
        calc y i * (∑ k : Fin n, ξ k * Xminus k t) + y i * (∑ k : Fin m, η k * Uminus k t)
            = y i * ((∑ k : Fin n, ξ k * Xminus k t) + ∑ k : Fin m, η k * Uminus k t) := by
              ring
          _ = 0 := by rw [hdot, mul_zero]
      have hD' : (A', B') ∈ SigmaD Xminus Uminus Xplus := (add_mem_sigmaD_iff htrue.1).mpr h0
      have hcl' : (A' + B' * K).IsSchurStable := by
        have hvmv : Matrix.vecMulVec y ξ + Matrix.vecMulVec y η * K =
            Matrix.vecMulVec y (ξ + η ᵥ* K) := by
          ext i j
          simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.add_apply,
            Matrix.vecMul, dotProduct, mul_add, Finset.mul_sum, mul_assoc]
        have heq : A' + B' * K = (Atrue + Btrue * K) + Matrix.vecMulVec y (ξ + η ᵥ* K) := by
          calc A' + B' * K
              = (Atrue + Btrue * K) + (Matrix.vecMulVec y ξ + Matrix.vecMulVec y η * K) := by
                dsimp [A', B']; rw [Matrix.add_mul]; abel
            _ = (Atrue + Btrue * K) + Matrix.vecMulVec y (ξ + η ᵥ* K) := by rw [hvmv]
        rw [heq]; exact hopen Y hY
      have hS' : (A', B') ∈ SigmaStab n m := mem_sigmaStab_iff_exists_add.mpr ⟨K, hcl'⟩
      have hR := reachableSubmodule_le_range_of_isPkInformative_sigmaStab hinf ⟨hD', hS'⟩
      have hYN : Matrix.vecMulVec y η = Y * N₀ := by
        ext i j; simp [y, N₀, Matrix.mul_apply, Matrix.vecMulVec_apply]
      have hB_eq : B' = Btrue + Y * N₀ := by dsimp [B']; rw [hYN]
      rw [hB_eq] at hR
      have hB_le : LinearMap.range (Btrue + Y * N₀).mulVecLin ≤
          Matrix.reachableSubmodule A' (Btrue + Y * N₀) := by
        rintro _ ⟨w, rfl⟩
        exact Matrix.mulVec_mem_reachableSubmodule A' (Btrue + Y * N₀) w
      exact hB_le.trans hR
    have hN₀ : N₀ = 0 := ((forall_range_mulVec_le_iff hV_lt Btrue N₀ hε).mp hall).2
    ext j; exact congrFun (congrFun hN₀ 0) j
  let eqv := LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin m) ℝ ℝ
  let e : (Fin n ⊕ Fin m → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin m) :=
    (EuclideanSpace.equiv (Fin n ⊕ Fin m) ℝ).symm
  let S₁ : Submodule ℝ (EuclideanSpace ℝ (Fin n ⊕ Fin m)) :=
    Submodule.map e.toLinearMap (LinearMap.range (Matrix.fromRows Xminus Uminus).mulVecLin)
  let S₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n ⊕ Fin m)) :=
    Submodule.map e.toLinearMap (Submodule.map eqv.symm.toLinearMap (V.prod ⊤))
  have horth : S₁ᗮ ≤ S₂ᗮ := by
    intro z hz
    rw [Submodule.mem_orthogonal] at hz ⊢
    have hDz : z.ofLp ᵥ* Matrix.fromRows Xminus Uminus = 0 := by
      ext t
      have hz' := hz (e (Matrix.fromRows Xminus Uminus *ᵥ Pi.single t 1))
        ⟨Matrix.fromRows Xminus Uminus *ᵥ Pi.single t 1, ⟨Pi.single t 1, rfl⟩, rfl⟩
      have hdot : (Matrix.fromRows Xminus Uminus *ᵥ Pi.single t 1) ⬝ᵥ z.ofLp = 0 := by
        simpa [e, PiLp.inner_apply, dotProduct, mul_comm] using hz'
      rwa [dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_single, mul_one] at hdot
    let ξ : Fin n → ℝ := z.ofLp ∘ Sum.inl
    let η : Fin m → ℝ := z.ofLp ∘ Sum.inr
    have hξη : ξ ᵥ* Xminus + η ᵥ* Uminus = 0 := by
      ext t
      simpa [ξ, η, Matrix.vecMul, dotProduct, Fintype.sum_sum_type] using congrFun hDz t
    have hη : η = 0 := hη_zero ξ η hξη
    have hξ : ξ ᵥ* Xminus = 0 := by simpa [hη, Matrix.zero_vecMul] using hξη
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    obtain ⟨w, hw⟩ := (Submodule.mem_prod.mp hp).1
    have hsymm : eqv.symm p = Sum.elim p.1 p.2 := by ext (i | j) <;> rfl
    have hdot : eqv.symm p ⬝ᵥ z.ofLp = 0 := by
      rw [hsymm]
      calc Sum.elim p.1 p.2 ⬝ᵥ z.ofLp
          = p.1 ⬝ᵥ ξ + p.2 ⬝ᵥ η := by simp [ξ, η, dotProduct, Fintype.sum_sum_type]
        _ = (Xminus *ᵥ w) ⬝ᵥ ξ + p.2 ⬝ᵥ 0 := by rw [← hw, hη]; rfl
        _ = (ξ ᵥ* Xminus) ⬝ᵥ w := by
            rw [dotProduct_zero, add_zero, dotProduct_comm, Matrix.dotProduct_mulVec]
        _ = 0 := by rw [hξ, zero_dotProduct]
    simpa [e, PiLp.inner_apply, dotProduct, mul_comm] using hdot
  have hS₂_le : S₂ ≤ S₁ := Submodule.orthogonal_le_orthogonal_iff.mp horth
  refine le_antisymm (fromRows_range_le_prod Xminus Uminus) ?_
  intro y hy
  obtain ⟨v, hv, hvy⟩ := hS₂_le (Submodule.mem_map_of_mem hy)
  rwa [e.injective hvy] at hv

/-- **Theorem 10(c)**: for trajectory data `(trajStateMinus x T, trajInputMatrix u T,
trajStatePlus x T)` with `0 < m`, `(Atrue, Btrue) ∈ SigmaD ∩ SigmaStab`, and
`SigmaStab`-informativity, we have `range (trajStatePlus x T) ≤ range (trajStateMinus x T)`. -/
theorem range_trajStatePlus_le_range_trajStateMinus {n m T : ℕ}
    {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ}
    {Atrue : Matrix (Fin n) (Fin n) ℝ} {Btrue : Matrix (Fin n) (Fin m) ℝ}
    (hm : 0 < m)
    (htrue : (Atrue, Btrue) ∈
      SigmaD (trajStateMinus x T) (trajInputMatrix u T) (trajStatePlus x T) ∩ SigmaStab n m)
    (hinf : IsPkInformativeForStabilization
      (trajStateMinus x T) (trajInputMatrix u T) (trajStatePlus x T) (SigmaStab n m)) :
    LinearMap.range (trajStatePlus x T).mulVecLin ≤
      LinearMap.range (trajStateMinus x T).mulVecLin := by
  let Xminus := trajStateMinus x T
  let Uminus := trajInputMatrix u T
  let Xplus := trajStatePlus x T
  let V : Submodule ℝ (Fin n → ℝ) := LinearMap.range Xminus.mulVecLin
  by_cases hrank : Xminus.rank < n
  · have hrng_eq := range_fromRows_eq_of_isPkInformative_sigmaStab_of_rank_lt htrue hinf hrank
    have hdim_eq : (Matrix.fromRows Xminus Uminus).rank = Xminus.rank + m := by
      rw [Matrix.rank, hrng_eq, LinearEquiv.finrank_map_eq,
        (Submodule.prodEquiv V (⊤ : Submodule ℝ (Fin m → ℝ))).finrank_eq,
        Module.finrank_prod, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      rfl
    have hle_T : Xminus.rank + m ≤ T := by
      have hcard := Matrix.rank_le_card_width (Matrix.fromRows Xminus Uminus)
      simpa [hdim_eq, Fintype.card_fin] using hcard
    have hr_le : Module.finrank ℝ V ≤ T - 1 := by change Xminus.rank ≤ T - 1; omega
    have hT_pos : 0 < T := by omega
    have htraj : ∀ t ≤ T, x t = (Atrue ^ t) *ᵥ (x 0) +
        ∑ k ∈ Finset.range t, (Atrue ^ (t - 1 - k) * Btrue) *ᵥ u k := by
      have hctrl : ∀ t ≤ T, x t = Matrix.controlTrajectory Atrue Btrue (x 0) u t := by
        intro t ht
        induction t with
        | zero => rfl
        | succ t ih =>
          have hlt : t < T := by omega
          have hcol : x (t + 1) = Atrue *ᵥ x t + Btrue *ᵥ u t := by
            ext i
            have he := congrFun (congrFun (mem_sigmaD_iff.mp htrue.1) i) ⟨t, hlt⟩
            simpa [Xplus, Xminus, Uminus, Matrix.mul_apply, Matrix.mulVec, dotProduct] using he
          rw [hcol, ih (by omega)]; rfl
      intro t ht
      rw [hctrl t ht, Matrix.controlTrajectory_eq_pow_add_sum]
    have hR_le : Matrix.reachableSubmodule Atrue Btrue ≤ V :=
      reachableSubmodule_le_range_of_isPkInformative_sigmaStab hinf htrue
    have hx_mem : ∀ t < T, x t ∈ V := fun t ht ↦ by
      refine ⟨Pi.single ⟨t, ht⟩ (1 : ℝ), ?_⟩
      ext i; simp [Xminus, Matrix.mulVec, dotProduct, Pi.single_apply]
    have hsum_mem : ∀ t : ℕ,
        (∑ k ∈ Finset.range t, (Atrue ^ (t - 1 - k) * Btrue) *ᵥ u k) ∈ V := fun t ↦
      hR_le (Submodule.sum_mem _ fun k _ ↦
        Matrix.pow_mul_mulVec_mem_reachableSubmodule Atrue Btrue _ (u k))
    have hpow_le : ∀ k : ℕ, 1 ≤ k → k ≤ Module.finrank ℝ V → (Atrue ^ k) *ᵥ (x 0) ∈ V := by
      intro k _ hk
      have hkt : k < T := by omega
      have h1 := hx_mem k hkt
      rw [htraj k hkt.le] at h1
      have hsub : (Atrue ^ k) *ᵥ (x 0) = (Atrue ^ k *ᵥ x 0 +
          ∑ j ∈ Finset.range k, (Atrue ^ (k - 1 - j) * Btrue) *ᵥ u j) -
          ∑ j ∈ Finset.range k, (Atrue ^ (k - 1 - j) * Btrue) *ᵥ u j := by abel
      rw [hsub]
      exact V.sub_mem h1 (hsum_mem k)
    have hpow_all : ∀ k : ℕ, (Atrue ^ k) *ᵥ (x 0) ∈ V :=
      pow_mulVec_mem_of_le_finrank (hx_mem 0 hT_pos) hpow_le
    have hxT : x T ∈ V := by
      rw [htraj T le_rfl]
      exact V.add_mem (hpow_all T) (hsum_mem T)
    rintro _ ⟨w, rfl⟩
    have hcol_mem : ∀ t : Fin T, Xplus *ᵥ Pi.single t (1 : ℝ) ∈ V := fun t ↦ by
      have heq : Xplus *ᵥ Pi.single t (1 : ℝ) = x ((t : ℕ) + 1) := by
        ext i; simp [Xplus, Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [heq]
      by_cases hlt : (t : ℕ) + 1 < T
      · exact hx_mem ((t : ℕ) + 1) hlt
      · have heqT : (t : ℕ) + 1 = T := by omega
        rwa [heqT]
    have hw : Xplus *ᵥ w = ∑ t : Fin T, w t • (Xplus *ᵥ Pi.single t (1 : ℝ)) := by
      have hw_sum : w = ∑ t : Fin T, w t • Pi.single t (1 : ℝ) := by
        ext s; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hw_sum, Matrix.mulVec_sum]
      simp_rw [Matrix.mulVec_smul]
    change Xplus *ᵥ w ∈ V
    rw [hw]
    exact V.sum_mem fun t _ ↦ V.smul_mem _ (hcol_mem t)
  · have hle : Xminus.rank ≤ n := by
      simpa [Fintype.card_fin] using Matrix.rank_le_card_height Xminus
    have heq : Module.finrank ℝ V = n := by change Xminus.rank = n; omega
    have hVtop : V = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [heq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    change LinearMap.range Xplus.mulVecLin ≤ V
    rw [hVtop]
    exact le_top

private lemma eq_snd_of_fromRows_range_eq {n m T : ℕ}
    {Xminus : Matrix (Fin n) (Fin T) ℝ} {Uminus : Matrix (Fin m) (Fin T) ℝ}
    {Xplus : Matrix (Fin n) (Fin T) ℝ}
    {A Atrue : Matrix (Fin n) (Fin n) ℝ} {B Btrue : Matrix (Fin n) (Fin m) ℝ}
    (hrng : LinearMap.range (Matrix.fromRows Xminus Uminus).mulVecLin =
      Submodule.map
        (LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin m) ℝ ℝ).symm.toLinearMap
        ((LinearMap.range Xminus.mulVecLin).prod ⊤))
    (hAB : (A, B) ∈ SigmaD Xminus Uminus Xplus)
    (htrue : (Atrue, Btrue) ∈ SigmaD Xminus Uminus Xplus) :
    B = Btrue := by
  have h0 := mem_sigmaDZero_iff.mp (sub_mem_sigmaDZero hAB htrue)
  let eqv := LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin m) ℝ ℝ
  ext i k
  let ξ : Fin n → ℝ := fun j ↦ (A - Atrue) i j
  let η : Fin m → ℝ := fun l ↦ (B - Btrue) i l
  have hξη : ξ ᵥ* Xminus + η ᵥ* Uminus = 0 := by
    ext t
    simpa [ξ, η, Matrix.vecMul, dotProduct, Matrix.mul_apply] using congrFun (congrFun h0 i) t
  have hmem : Sum.elim (0 : Fin n → ℝ) η ∈
      LinearMap.range (Matrix.fromRows Xminus Uminus).mulVecLin := by
    rw [hrng]
    have hpair : eqv.symm (0, η) = Sum.elim (0 : Fin n → ℝ) η := by ext (a | b) <;> rfl
    rw [← hpair]
    exact Submodule.mem_map_of_mem
      (Submodule.mem_prod.mpr ⟨Submodule.zero_mem _, Submodule.mem_top⟩)
  obtain ⟨w, hw⟩ := hmem
  have hwX : Xminus *ᵥ w = 0 := funext fun j ↦ by
    simpa [Matrix.fromRows_mulVec] using congrFun hw (Sum.inl j)
  have hwU : Uminus *ᵥ w = η := funext fun l ↦ by
    simpa [Matrix.fromRows_mulVec] using congrFun hw (Sum.inr l)
  have hdot : η ⬝ᵥ η = 0 := by
    calc η ⬝ᵥ η = ξ ⬝ᵥ (Xminus *ᵥ w) + η ⬝ᵥ (Uminus *ᵥ w) := by
          rw [hwX, hwU, dotProduct_zero, zero_add]
      _ = (ξ ᵥ* Xminus + η ᵥ* Uminus) ⬝ᵥ w := by
          rw [Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec, add_dotProduct]
      _ = 0 := by rw [hξη, zero_dotProduct]
  exact sub_eq_zero.mp (congrFun (dotProduct_self_eq_zero.mp hdot) k)

/-- **Theorem 10(d)**: for trajectory data with `0 < m`,
`(Atrue, Btrue) ∈ SigmaD ∩ SigmaStab`, and `SigmaStab`-informativity, the subspace
`range (trajStateMinus x T)` is `A`-invariant and contains `range B` for every `(A, B) ∈ SigmaD`.
-/
theorem range_trajStateMinus_invariant_and_range_mul_le {n m T : ℕ}
    {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ}
    {Atrue : Matrix (Fin n) (Fin n) ℝ} {Btrue : Matrix (Fin n) (Fin m) ℝ}
    (hm : 0 < m)
    (htrue : (Atrue, Btrue) ∈
      SigmaD (trajStateMinus x T) (trajInputMatrix u T) (trajStatePlus x T) ∩ SigmaStab n m)
    (hinf : IsPkInformativeForStabilization
      (trajStateMinus x T) (trajInputMatrix u T) (trajStatePlus x T) (SigmaStab n m)) :
    ∀ A B, (A, B) ∈ SigmaD (trajStateMinus x T) (trajInputMatrix u T) (trajStatePlus x T) →
      Submodule.map A.mulVecLin (LinearMap.range (trajStateMinus x T).mulVecLin) ≤
          LinearMap.range (trajStateMinus x T).mulVecLin ∧
        LinearMap.range B.mulVecLin ≤ LinearMap.range (trajStateMinus x T).mulVecLin := by
  let Xminus := trajStateMinus x T
  let Uminus := trajInputMatrix u T
  let Xplus := trajStatePlus x T
  let V : Submodule ℝ (Fin n → ℝ) := LinearMap.range Xminus.mulVecLin
  intro A B hAB
  by_cases hrank : Xminus.rank < n
  · have hrng_eq := range_fromRows_eq_of_isPkInformative_sigmaStab_of_rank_lt htrue hinf hrank
    have hB_eq : B = Btrue := eq_snd_of_fromRows_range_eq hrng_eq hAB htrue.1
    have hB_le : LinearMap.range B.mulVecLin ≤ V := by
      rw [hB_eq]
      intro _ ⟨v, hv⟩
      rw [← hv]
      exact reachableSubmodule_le_range_of_isPkInformative_sigmaStab hinf htrue
        (Matrix.mulVec_mem_reachableSubmodule Atrue Btrue v)
    refine ⟨?_, hB_le⟩
    have hXp_le : LinearMap.range Xplus.mulVecLin ≤ V :=
      range_trajStatePlus_le_range_trajStateMinus hm htrue hinf
    rintro _ ⟨v, ⟨w, rfl⟩, rfl⟩
    have hD : Xplus = A * Xminus + B * Uminus := mem_sigmaD_iff.mp hAB
    have heq : A.mulVecLin (Xminus.mulVecLin w) = Xplus *ᵥ w - B *ᵥ (Uminus *ᵥ w) := by
      change A *ᵥ (Xminus *ᵥ w) = _
      rw [Matrix.mulVec_mulVec]
      have hsub : A * Xminus = Xplus - B * Uminus := eq_sub_of_add_eq hD.symm
      rw [hsub, Matrix.sub_mulVec, Matrix.mulVec_mulVec]
    rw [heq]
    exact V.sub_mem (hXp_le ⟨w, rfl⟩) (hB_le ⟨Uminus *ᵥ w, rfl⟩)
  · have hle : Xminus.rank ≤ n := by
      simpa [Fintype.card_fin] using Matrix.rank_le_card_height Xminus
    have heq : Module.finrank ℝ V = n := by change Xminus.rank = n; omega
    have hVtop : V = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [heq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    change Submodule.map A.mulVecLin V ≤ V ∧ LinearMap.range B.mulVecLin ≤ V
    rw [hVtop]
    exact ⟨le_top, le_top⟩

/-- **Theorem 10** (combined statement, parts (a)--(d)): necessary conditions for
$\Sigma_{\mathrm{stab}}$-informativity of trajectory data with $0 < m$ and
$(A_{\mathrm{true}}, B_{\mathrm{true}}) \in \Sigma_{\mathcal{D}} \cap \Sigma_{\mathrm{stab}}$. -/
theorem necessary_conditions_of_isPkInformative_sigmaStab {n m T : ℕ}
    {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ}
    {Atrue : Matrix (Fin n) (Fin n) ℝ} {Btrue : Matrix (Fin n) (Fin m) ℝ}
    (hm : 0 < m)
    (htrue : (Atrue, Btrue) ∈
      SigmaD (trajStateMinus x T) (trajInputMatrix u T) (trajStatePlus x T) ∩ SigmaStab n m)
    (K : Matrix (Fin m) (Fin n) ℝ)
    (hK : ∀ p ∈
        SigmaD (trajStateMinus x T) (trajInputMatrix u T) (trajStatePlus x T) ∩ SigmaStab n m,
      (p.1 + p.2 * K).IsSchurStable) :
    (∀ A B, (A, B) ∈
        SigmaD (trajStateMinus x T) (trajInputMatrix u T) (trajStatePlus x T) ∩ SigmaStab n m →
      ∀ A₀ B₀, (A₀, B₀) ∈ SigmaDZero (trajStateMinus x T) (trajInputMatrix u T) →
        ∀ v ∈ Matrix.reachableSubmodule A B, (A₀ + B₀ * K) *ᵥ v = 0) ∧
    ((trajStateMinus x T).rank < n →
      LinearMap.range
          (Matrix.fromRows (trajStateMinus x T) (trajInputMatrix u T)).mulVecLin =
        Submodule.map
          (LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin m) ℝ ℝ).symm.toLinearMap
          ((LinearMap.range (trajStateMinus x T).mulVecLin).prod ⊤)) ∧
    (LinearMap.range (trajStatePlus x T).mulVecLin ≤
      LinearMap.range (trajStateMinus x T).mulVecLin) ∧
    (∀ A B, (A, B) ∈
        SigmaD (trajStateMinus x T) (trajInputMatrix u T) (trajStatePlus x T) →
      Submodule.map A.mulVecLin (LinearMap.range (trajStateMinus x T).mulVecLin) ≤
          LinearMap.range (trajStateMinus x T).mulVecLin ∧
        LinearMap.range B.mulVecLin ≤ LinearMap.range (trajStateMinus x T).mulVecLin) := by
  have hinf : IsPkInformativeForStabilization
      (trajStateMinus x T) (trajInputMatrix u T) (trajStatePlus x T) (SigmaStab n m) :=
    isPkInformativeForStabilization_iff.mpr ⟨K, fun A B hAB ↦ hK (A, B) hAB⟩
  refine ⟨annihilates_reachableSubmodule_of_forall_mem_sigmaD_inter_sigmaStab K hK, ?_, ?_, ?_⟩
  · exact range_fromRows_eq_of_isPkInformative_sigmaStab_of_rank_lt htrue hinf
  · exact range_trajStatePlus_le_range_trajStateMinus hm htrue hinf
  · exact range_trajStateMinus_invariant_and_range_mul_le hm htrue hinf

end NecessaryConditions

/-! ### 3. Full-rank equivalence, rank-deficient characterization, LMI, and Remark 18 -/

section FullRankAndRankDeficient

private lemma mul_pinv_eq_one_of_vecMul_injective {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n]
    {A : Matrix m n ℝ} (hA : Function.Injective A.vecMul) :
    A * A.pinv = 1 := by
  classical
  ext i j
  have hrow : (A * A.pinv) i ᵥ* A = (1 : Matrix m m ℝ) i ᵥ* A := by
    ext k
    have h1 := congrFun (congrFun (Matrix.mul_pinv_mul_self A) i) k
    simpa [Matrix.vecMul, dotProduct, Matrix.mul_apply, Matrix.one_apply] using h1
  exact congrFun (hA hrow) j

/-- **Theorem 14**: if `(Atrue, Btrue) ∈ SigmaD ∩ SigmaStab` and `Xminus.rank = n`, then
`SigmaStab`-informativity for stabilization is equivalent to informativity for stabilization. -/
theorem isPkInformative_sigmaStab_iff_of_rank_eq {n m T : ℕ}
    {Xminus : Matrix (Fin n) (Fin T) ℝ} {Uminus : Matrix (Fin m) (Fin T) ℝ}
    {Xplus : Matrix (Fin n) (Fin T) ℝ}
    {Atrue : Matrix (Fin n) (Fin n) ℝ} {Btrue : Matrix (Fin n) (Fin m) ℝ}
    (htrue : (Atrue, Btrue) ∈ SigmaD Xminus Uminus Xplus ∩ SigmaStab n m)
    (hrank : Xminus.rank = n) :
    IsPkInformativeForStabilization Xminus Uminus Xplus (SigmaStab n m) ↔
      IsInformativeForStabilization Xminus Uminus Xplus := by
  constructor
  · intro hpk
    obtain ⟨K, hK⟩ := isPkInformativeForStabilization_iff.mp hpk
    have hinj : Function.Injective Xminus.vecMul := by
      change Function.Injective Xminus.vecMulLinear
      rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero (R := ℝ),
        Matrix.finrank_ker_vecMulLinear_eq, Fintype.card_fin, hrank, Nat.sub_self]
    have hXpinv : Xminus * Xminus.pinv = 1 :=
      mul_pinv_eq_one_of_vecMul_injective hinj
    let n₁ : ℕ := Matrix.controllabilityRank Atrue Btrue
    let e : Fin n₁ ⊕ Fin (n - n₁) ≃ Fin n :=
      kalmanCtrlBlockEquiv (by simpa using Matrix.controllabilityRank_le Atrue Btrue)
    obtain ⟨T_mat, A₁₁, A₁₂, A₂₂, B₁, hTdet, hTAT, hTB, _, hcol, _⟩ :=
      exists_kalman_controllable_decomposition Atrue Btrue
    have hTinvT : T_mat⁻¹ * T_mat = 1 := Matrix.nonsing_inv_mul T_mat hTdet
    have hA22 : A₂₂.IsSchurStable := by
      have hconj : Matrix.IsStabilizable (T_mat * Atrue * T_mat⁻¹) (T_mat * Btrue) :=
        (isStabilizable_conj hTdet).mpr (mem_sigmaStab_iff.mp htrue.2)
      have hsub : Matrix.IsStabilizable ((T_mat * Atrue * T_mat⁻¹).submatrix e e)
          ((T_mat * Btrue).submatrix e id) :=
        (isStabilizable_submatrix_equiv e _ _).mpr hconj
      rw [hTAT, hTB, isStabilizable_fromBlocks_zero₂₁_zero] at hsub
      exact hsub.2
    let F : Matrix (Fin m) (Fin n₁) ℝ := ((K * T_mat⁻¹).submatrix id e).toCols₁
    let Ghat : Matrix (Fin m) (Fin (n - n₁)) ℝ :=
      ((Uminus * Xminus.pinv * T_mat⁻¹).submatrix id e).toCols₂
    let Khat : Matrix (Fin m) (Fin n) ℝ := (Matrix.fromCols F Ghat).submatrix id e.symm * T_mat
    have hKhat_sub : (Khat * T_mat⁻¹).submatrix id e = Matrix.fromCols F Ghat := by
      have hmul : Khat * T_mat⁻¹ = (Matrix.fromCols F Ghat).submatrix id e.symm := by
        dsimp [Khat]; rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv T_mat hTdet, Matrix.mul_one]
      rw [hmul]; ext i j; simp [Matrix.submatrix_apply]
    have h11 : (A₁₁ + B₁ * F).IsSchurStable := by
      have hconj : ((T_mat * (Atrue + Btrue * K) * T_mat⁻¹).submatrix e e).IsSchurStable := by
        rw [isSchurStable_submatrix_equiv]
        exact (Matrix.isSchurStable_conj hTdet).mpr (hK Atrue Btrue htrue)
      rw [conj_add_mul_submatrix e hTAT hTB K (Matrix.fromCols_toCols _).symm,
        Matrix.isSchurStable_fromBlocks_zero₂₁] at hconj
      exact hconj.1
    have htrue_Khat : (Atrue + Btrue * Khat).IsSchurStable := by
      have hblk : ((T_mat * (Atrue + Btrue * Khat) * T_mat⁻¹).submatrix e e).IsSchurStable := by
        rw [conj_add_mul_submatrix e hTAT hTB Khat hKhat_sub,
          Matrix.isSchurStable_fromBlocks_zero₂₁]
        exact ⟨h11, hA22⟩
      rw [isSchurStable_submatrix_equiv] at hblk
      exact (Matrix.isSchurStable_conj hTdet).mp hblk
    rw [isInformativeForStabilization_iff]
    refine ⟨Khat, fun A B hAB ↦ ?_⟩
    let A₀ : Matrix (Fin n) (Fin n) ℝ := A - Atrue
    let B₀ : Matrix (Fin n) (Fin m) ℝ := B - Btrue
    have h0 : (A₀, B₀) ∈ SigmaDZero Xminus Uminus := sub_mem_sigmaDZero hAB htrue.1
    have hA₀_eq : A₀ + B₀ * (Uminus * Xminus.pinv) = 0 := by
      have hmul := congrArg (· * Xminus.pinv) (mem_sigmaDZero_iff.mp h0)
      rw [Matrix.add_mul, Matrix.mul_assoc, hXpinv, Matrix.mul_one, Matrix.mul_assoc,
        Matrix.zero_mul] at hmul
      exact hmul
    have hnull_T : (A₀ + B₀ * Khat) * T_mat⁻¹ = 0 := by
      ext i j
      obtain ⟨p, rfl⟩ := e.surjective j
      rcases p with i₁ | j₂
      · have hK_col : (Khat * T_mat⁻¹).col (e (Sum.inl i₁)) =
            (K * T_mat⁻¹).col (e (Sum.inl i₁)) := by
          ext r
          have h1 := congrFun (congrFun hKhat_sub r) (Sum.inl i₁)
          have h2 : ((K * T_mat⁻¹).submatrix id e) r (Sum.inl i₁) = F r i₁ := rfl
          simpa [Matrix.submatrix_apply] using h1.trans h2.symm
        have hcol_eq : ((A₀ + B₀ * Khat) * T_mat⁻¹).col (e (Sum.inl i₁)) =
            (A₀ + B₀ * K) *ᵥ ((T_mat⁻¹).col (e (Sum.inl i₁))) := by
          rw [col_add_mul_eq, hK_col, ← col_add_mul_eq]; rfl
        have hann := annihilates_reachableSubmodule_of_forall_mem_sigmaD_inter_sigmaStab K
          (fun p hp ↦ hK p.1 p.2 hp) Atrue Btrue htrue A₀ B₀ h0 _ (hcol i₁)
        exact congrFun (hcol_eq.trans hann) i
      · have hK_col : (Khat * T_mat⁻¹).col (e (Sum.inr j₂)) =
            (Uminus * Xminus.pinv * T_mat⁻¹).col (e (Sum.inr j₂)) := by
          ext r
          have h1 := congrFun (congrFun hKhat_sub r) (Sum.inr j₂)
          have h2 : ((Uminus * Xminus.pinv * T_mat⁻¹).submatrix id e) r (Sum.inr j₂) =
              Ghat r j₂ := rfl
          simpa [Matrix.submatrix_apply] using h1.trans h2.symm
        have hcol_eq : ((A₀ + B₀ * Khat) * T_mat⁻¹).col (e (Sum.inr j₂)) =
            ((A₀ + B₀ * (Uminus * Xminus.pinv)) * T_mat⁻¹).col (e (Sum.inr j₂)) := by
          rw [col_add_mul_eq, hK_col, ← col_add_mul_eq]
        have hzero_col : ((A₀ + B₀ * (Uminus * Xminus.pinv)) * T_mat⁻¹).col
            (e (Sum.inr j₂)) = 0 := by
          rw [hA₀_eq, Matrix.zero_mul]; rfl
        exact congrFun (hcol_eq.trans hzero_col) i
    have hnull : A₀ + B₀ * Khat = 0 := by
      calc A₀ + B₀ * Khat = (A₀ + B₀ * Khat) * (T_mat⁻¹ * T_mat) := by
            rw [hTinvT, Matrix.mul_one]
        _ = ((A₀ + B₀ * Khat) * T_mat⁻¹) * T_mat := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [hnull_T, Matrix.zero_mul]
    have heq : A + B * Khat = Atrue + Btrue * Khat := by
      calc A + B * Khat = (Atrue + A₀) + (Btrue + B₀) * Khat := by simp [A₀, B₀]
        _ = (Atrue + Btrue * Khat) + (A₀ + B₀ * Khat) := by rw [Matrix.add_mul]; abel
        _ = Atrue + Btrue * Khat := by rw [hnull, add_zero]
    rw [heq]; exact htrue_Khat
  · intro h
    exact h.isPkInformative (SigmaStab n m)

/-- **Theorem 14 (Moreover clause)**: if `(Atrue, Btrue) ∈ SigmaD ∩ SigmaStab`,
`Xminus.rank = n`, and the data are `SigmaStab`-informative for stabilization, then
`SigmaD Xminus Uminus Xplus ⊆ SigmaStab n m`. -/
theorem sigmaD_subset_sigmaStab_of_isPkInformative_sigmaStab_of_rank_eq {n m T : ℕ}
    {Xminus : Matrix (Fin n) (Fin T) ℝ} {Uminus : Matrix (Fin m) (Fin T) ℝ}
    {Xplus : Matrix (Fin n) (Fin T) ℝ}
    {Atrue : Matrix (Fin n) (Fin n) ℝ} {Btrue : Matrix (Fin n) (Fin m) ℝ}
    (htrue : (Atrue, Btrue) ∈ SigmaD Xminus Uminus Xplus ∩ SigmaStab n m)
    (hrank : Xminus.rank = n)
    (hpk : IsPkInformativeForStabilization Xminus Uminus Xplus (SigmaStab n m)) :
    SigmaD Xminus Uminus Xplus ⊆ SigmaStab n m := by
  obtain ⟨K, hK⟩ := isInformativeForStabilization_iff.mp
    ((isPkInformative_sigmaStab_iff_of_rank_eq htrue hrank).mp hpk)
  rintro ⟨A, B⟩ hAB
  exact mem_sigmaStab_iff_exists_add.mpr ⟨K, hK A B hAB⟩

/-- **Theorem 15**: for rank-deficient trajectory data (`rank Xminus < n`, `0 < m`) with
`(Atrue, Btrue) ∈ SigmaD ∩ SigmaStab`, the data are `SigmaStab`-informative for stabilization if
and only if `SatisfiesRankDeficientRangeCond` holds. -/
theorem isPkInformative_sigmaStab_iff_range_cond {n m T : ℕ}
    {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ}
    {Atrue : Matrix (Fin n) (Fin n) ℝ} {Btrue : Matrix (Fin n) (Fin m) ℝ}
    (hm : 0 < m)
    (htrue : (Atrue, Btrue) ∈
      SigmaD (trajStateMinus x T) (trajInputMatrix u T) (trajStatePlus x T) ∩ SigmaStab n m)
    (hrank : (trajStateMinus x T).rank < n) :
    IsPkInformativeForStabilization
        (trajStateMinus x T) (trajInputMatrix u T) (trajStatePlus x T) (SigmaStab n m) ↔
      SatisfiesRankDeficientRangeCond
        (trajStateMinus x T) (trajInputMatrix u T) (trajStatePlus x T) := by
  constructor
  · intro hinf
    rw [satisfiesRankDeficientRangeCond_def]
    exact ⟨range_trajStatePlus_le_range_trajStateMinus hm htrue hinf,
      range_fromRows_eq_of_isPkInformative_sigmaStab_of_rank_lt htrue hinf hrank⟩
  · intro hrange
    exact isPkInformative_sigmaStab_of_range_cond htrue hrange

/-- **Proposition 16**: for rank-deficient $\Sigma_{\mathrm{stab}}$-informative
trajectory data with `0 < m`, any row-space decomposition `IsRowSpaceDecomp` yields a feasible
reduced-order LMI whose solutions stabilize all `(A, B) ∈ SigmaD ∩ SigmaStab` for arbitrary `K₂`.
-/
theorem exists_lmi_and_isSchurStable_of_isPkInformative_sigmaStab {n m T : ℕ}
    {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ}
    {Atrue : Matrix (Fin n) (Fin n) ℝ} {Btrue : Matrix (Fin n) (Fin m) ℝ}
    {S : Matrix (Fin n) (Fin n) ℝ}
    {XhatMinus : Matrix (Fin (trajStateMinus x T).rank) (Fin T) ℝ}
    (hm : 0 < m)
    (htrue : (Atrue, Btrue) ∈
      SigmaD (trajStateMinus x T) (trajInputMatrix u T) (trajStatePlus x T) ∩ SigmaStab n m)
    (hinf : IsPkInformativeForStabilization
      (trajStateMinus x T) (trajInputMatrix u T) (trajStatePlus x T) (SigmaStab n m))
    (hrank : (trajStateMinus x T).rank < n)
    (hdecomp : IsRowSpaceDecomp (trajStateMinus x T) S XhatMinus) :
    let Xminus := trajStateMinus x T
    let Uminus := trajInputMatrix u T
    let Xplus := trajStatePlus x T
    let r := Xminus.rank
    let e := kalmanCtrlBlockEquiv (by simpa using Xminus.rank_le_card_height)
    let XhatPlus := rowSpacePlus Xminus S Xplus
    (∃ Θ : Matrix (Fin T) (Fin r) ℝ,
      (XhatMinus * Θ).IsSymm ∧
      (Matrix.fromBlocks (XhatMinus * Θ) (XhatPlus * Θ) ((XhatPlus * Θ)ᵀ)
        (XhatMinus * Θ)).PosDef) ∧
    (∀ (Θ : Matrix (Fin T) (Fin r) ℝ),
      (XhatMinus * Θ).IsSymm →
      (Matrix.fromBlocks (XhatMinus * Θ) (XhatPlus * Θ) ((XhatPlus * Θ)ᵀ)
        (XhatMinus * Θ)).PosDef →
      ∀ (K₂ : Matrix (Fin m) (Fin (n - r)) ℝ),
        let K₁ : Matrix (Fin m) (Fin r) ℝ := Uminus * Θ * (XhatMinus * Θ)⁻¹
        let K : Matrix (Fin m) (Fin n) ℝ := (Matrix.fromCols K₁ K₂).submatrix id e.symm * S
        ∀ A B, (A, B) ∈ SigmaD Xminus Uminus Xplus ∩ SigmaStab n m →
          (A + B * K).IsSchurStable) :=
  exists_lmi_and_isSchurStable_of_range_cond htrue
    ((isPkInformative_sigmaStab_iff_range_cond hm htrue hrank).mp hinf) hdecomp

private lemma abs_trace_le_of_isSchurStable' {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSchurStable) :
    |A.trace| ≤ (n : ℝ) := by
  have hdisk : A.charpoly.HasRootsInUnitDisk :=
    Matrix.isSchurStable_iff_charpoly_hasRootsInUnitDisk.mp hA
  let Aℂ : Matrix (Fin n) (Fin n) ℂ := A.map (algebraMap ℝ ℂ)
  have htr : (A.trace : ℂ) = Aℂ.trace := by simp [Aℂ, Matrix.trace]
  have hroots : ∀ z ∈ Aℂ.charpoly.roots, ‖z‖ ≤ 1 := by
    intro z hz
    have hrt : Polynomial.IsRoot Aℂ.charpoly z := (Polynomial.mem_roots'.mp hz).2
    have haev : Polynomial.aeval z A.charpoly = 0 := by
      have hchar : Aℂ.charpoly = A.charpoly.map (algebraMap ℝ ℂ) := Matrix.charpoly_map A _
      rw [hchar, Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap] at hrt
      exact hrt
    exact ((Polynomial.hasRootsInUnitDisk_iff.mp hdisk) z haev).le
  have hnorm_tr : ‖(A.trace : ℂ)‖ ≤ (Aℂ.charpoly.roots.card : ℝ) := by
    rw [htr, Matrix.trace_eq_sum_roots_charpoly Aℂ]
    refine (norm_multiset_sum_le _).trans ?_
    have hsum : (Aℂ.charpoly.roots.map norm).sum ≤ (Aℂ.charpoly.roots.map norm).card • (1 : ℝ) :=
      Multiset.sum_le_card_nsmul _ 1 fun r hr ↦ by
        obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hr
        exact hroots z hz
    simpa only [Multiset.card_map, nsmul_eq_mul, mul_one] using hsum
  have hcard : Aℂ.charpoly.roots.card ≤ n :=
    (Polynomial.card_roots' _).trans (by simp [Matrix.charpoly_natDegree_eq_dim])
  have hle : |A.trace| ≤ (Aℂ.charpoly.roots.card : ℝ) := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hnorm_tr
  exact hle.trans (by exact_mod_cast hcard)

/-- **Remark 18**: if `(Atrue, Btrue) ∈ SigmaD ∩ SigmaStab` and the data are
`SigmaStab`-informative for stabilization yet not informative for stabilization, then
`SigmaD ∩ SigmaCont = ∅`, `(Atrue, Btrue) ∉ SigmaCont`, `Xminus.rank < n`, every
`(A, B) ∈ SigmaD` satisfies `B = Btrue`, there exists a non-stabilizable pair `(A, B) ∈ SigmaD`,
and `(Xplus - Xminus).rank < n`. -/
theorem properties_of_isPkInformative_sigmaStab_not_isInformative {n m T : ℕ}
    {Xminus : Matrix (Fin n) (Fin T) ℝ} {Uminus : Matrix (Fin m) (Fin T) ℝ}
    {Xplus : Matrix (Fin n) (Fin T) ℝ}
    {Atrue : Matrix (Fin n) (Fin n) ℝ} {Btrue : Matrix (Fin n) (Fin m) ℝ}
    (htrue : (Atrue, Btrue) ∈ SigmaD Xminus Uminus Xplus ∩ SigmaStab n m)
    (hpk : IsPkInformativeForStabilization Xminus Uminus Xplus (SigmaStab n m))
    (hnot : ¬ IsInformativeForStabilization Xminus Uminus Xplus) :
    SigmaD Xminus Uminus Xplus ∩ SigmaCont n m = ∅ ∧
      (Atrue, Btrue) ∉ SigmaCont n m ∧
      Xminus.rank < n ∧
      (∀ A B, (A, B) ∈ SigmaD Xminus Uminus Xplus → B = Btrue) ∧
      (∃ A B, (A, B) ∈ SigmaD Xminus Uminus Xplus ∧ (A, B) ∉ SigmaStab n m) ∧
      (Xplus - Xminus).rank < n := by
  have hEmpty : SigmaD Xminus Uminus Xplus ∩ SigmaCont n m = ∅ := by
    by_contra hne
    obtain ⟨⟨A', B'⟩, hD', hC'⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hpkCont : IsPkInformativeForStabilization Xminus Uminus Xplus (SigmaCont n m) :=
      hpk.mono (sigmaCont_subset_sigmaStab n m)
    exact hnot ((isPkInformative_sigmaCont_iff hD' hC').mp hpkCont)
  have hNotCont : (Atrue, Btrue) ∉ SigmaCont n m := fun hC ↦ by
    have hmem : (Atrue, Btrue) ∈ SigmaD Xminus Uminus Xplus ∩ SigmaCont n m := ⟨htrue.1, hC⟩
    rw [hEmpty] at hmem
    exact hmem
  have hrank : Xminus.rank < n := by
    have hle : Xminus.rank ≤ n := by
      simpa [Fintype.card_fin] using Matrix.rank_le_card_height Xminus
    by_contra hge
    have heq : Xminus.rank = n := by omega
    exact hnot ((isPkInformative_sigmaStab_iff_of_rank_eq htrue heq).mp hpk)
  have hBeq : ∀ A B, (A, B) ∈ SigmaD Xminus Uminus Xplus → B = Btrue := fun A B hAB ↦
    eq_snd_of_fromRows_range_eq
      (range_fromRows_eq_of_isPkInformative_sigmaStab_of_rank_lt htrue hpk hrank) hAB htrue.1
  have hreach : Matrix.reachableSubmodule Atrue Btrue ≤ LinearMap.range Xminus.mulVecLin :=
    reachableSubmodule_le_range_of_isPkInformative_sigmaStab hpk htrue
  have hNotStab : ∃ A B, (A, B) ∈ SigmaD Xminus Uminus Xplus ∧ (A, B) ∉ SigmaStab n m := by
    have hker_ne : LinearMap.ker Xminusᵀ.mulVecLin ≠ ⊥ := by
      intro hbot
      have hdim : Module.finrank ℝ (LinearMap.ker Xminusᵀ.mulVecLin) = 0 := by
        rw [hbot, finrank_bot]
      have hfull : Xminusᵀ.rank = n := by
        have h := LinearMap.finrank_range_add_finrank_ker Xminusᵀ.mulVecLin
        rw [hdim, add_zero, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
        exact h
      rw [Matrix.rank_transpose] at hfull
      omega
    obtain ⟨ξ, hξker, hξne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hξmul : Xminusᵀ *ᵥ ξ = 0 := LinearMap.mem_ker.mp hξker
    have hξ_orth : ∀ v ∈ LinearMap.range Xminus.mulVecLin, ξ ⬝ᵥ v = 0 := by
      rintro _ ⟨w, rfl⟩
      calc ξ ⬝ᵥ (Xminus *ᵥ w) = (ξ ᵥ* Xminus) ⬝ᵥ w := Matrix.dotProduct_mulVec ξ Xminus w
        _ = (Xminusᵀ *ᵥ ξ) ⬝ᵥ w := by rw [Matrix.mulVec_transpose]
        _ = 0 := by rw [hξmul, zero_dotProduct]
    have hξdot : 0 < ξ ⬝ᵥ ξ := by
      have hnn : ∀ i : Fin n, 0 ≤ ξ i * ξ i := fun i ↦ mul_self_nonneg (ξ i)
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, ξ i₀ ≠ 0 := by
        by_contra h
        push Not at h
        exact hξne (funext h)
      have hpos : 0 < ξ i₀ * ξ i₀ := mul_self_pos.mpr hi₀
      exact Finset.sum_pos' (fun i _ ↦ hnn i) ⟨i₀, Finset.mem_univ i₀, hpos⟩
    let n₁ : ℕ := Matrix.controllabilityRank Atrue Btrue
    let e : Fin n₁ ⊕ Fin (n - n₁) ≃ Fin n :=
      kalmanCtrlBlockEquiv (by simpa using Matrix.controllabilityRank_le Atrue Btrue)
    obtain ⟨T_mat, A₁₁, A₁₂, A₂₂, B₁, hTdet, hTAT, hTB, _, hcol, _⟩ :=
      exists_kalman_controllable_decomposition Atrue Btrue
    have hTinvT : T_mat⁻¹ * T_mat = 1 := Matrix.nonsing_inv_mul T_mat hTdet
    let P : Matrix (Fin n) (Fin n) ℝ := Matrix.vecMulVec ξ ξ
    let M₂₂ : Matrix (Fin (n - n₁)) (Fin (n - n₁)) ℝ :=
      ((T_mat * P * T_mat⁻¹).submatrix e e).toBlocks₂₂
    have hcol_orth : ∀ i : Fin n₁, ξ ⬝ᵥ (T_mat⁻¹).col (e (Sum.inl i)) = 0 := fun i ↦
      hξ_orth _ (hreach (hcol i))
    have hM_entry : ∀ (p q : Fin n₁ ⊕ Fin (n - n₁)),
        ((T_mat * P * T_mat⁻¹).submatrix e e) p q =
          (T_mat *ᵥ ξ) (e p) * (ξ ⬝ᵥ (T_mat⁻¹).col (e q)) := fun p q ↦ by
      simp only [Matrix.submatrix_apply, Matrix.mul_assoc, Matrix.mul_apply, P,
        Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Matrix.col_apply]
      calc ∑ k : Fin n, T_mat (e p) k * ∑ l : Fin n, ξ k * ξ l * T_mat⁻¹ l (e q)
          = ∑ k : Fin n, (T_mat (e p) k * ξ k) * ∑ l : Fin n, ξ l * T_mat⁻¹ l (e q) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              ring
        _ = (∑ k : Fin n, T_mat (e p) k * ξ k) * ∑ l : Fin n, ξ l * T_mat⁻¹ l (e q) :=
              (Finset.sum_mul ..).symm
    have hM21 : ((T_mat * P * T_mat⁻¹).submatrix e e).toBlocks₂₁ = 0 := by
      ext j i
      simp only [Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.zero_apply, hM_entry,
        hcol_orth i, mul_zero]
    have hM22_tr : M₂₂.trace = ξ ⬝ᵥ ξ := by
      have htr_sum : M₂₂.trace = ∑ p : Fin n₁ ⊕ Fin (n - n₁),
          (T_mat * P * T_mat⁻¹) (e p) (e p) := by
        have hleft : (∑ i : Fin n₁,
            (T_mat * P * T_mat⁻¹) (e (Sum.inl i)) (e (Sum.inl i))) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            simpa [Matrix.submatrix_apply] using
              (hM_entry (Sum.inl i) (Sum.inl i)).trans (by rw [hcol_orth i, mul_zero])
        simp only [Matrix.trace, Matrix.diag_apply, M₂₂, Matrix.toBlocks₂₂, Matrix.submatrix_apply]
        rw [Fintype.sum_sum_type, hleft, zero_add]
        rfl
      rw [htr_sum, Fintype.sum_equiv e _ (fun k ↦ (T_mat * P * T_mat⁻¹) k k)
        (fun p ↦ rfl)]
      change (T_mat * P * T_mat⁻¹).trace = ξ ⬝ᵥ ξ
      rw [Matrix.trace_mul_cycle, hTinvT, Matrix.one_mul]
      simp only [Matrix.trace, Matrix.diag_apply, P, Matrix.vecMulVec_apply, dotProduct]
    let c : ℝ := ((n - n₁ : ℕ) + 1 - A₂₂.trace) / (ξ ⬝ᵥ ξ)
    let A : Matrix (Fin n) (Fin n) ℝ := Atrue + c • P
    refine ⟨A, Btrue, ?_, ?_⟩
    · rw [mem_sigmaD_iff]
      have hPX : (c • P) * Xminus = 0 := by
        ext i t
        simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, P, Matrix.vecMulVec_apply,
          Matrix.zero_apply]
        have hdot : ξ ⬝ᵥ Xminus.col t = 0 := hξ_orth _ ⟨Pi.single t 1, by ext k; simp⟩
        calc ∑ k : Fin n, c * (ξ i * ξ k) * Xminus k t
            = (c * ξ i) * ∑ k : Fin n, ξ k * Xminus k t := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ ↦ by ring
          _ = (c * ξ i) * (ξ ⬝ᵥ Xminus.col t) := rfl
          _ = 0 := by rw [hdot, mul_zero]
      rw [Matrix.add_mul, hPX, add_zero]
      exact (mem_sigmaD_iff.mp htrue.1)
    · intro hstab
      obtain ⟨K, hK⟩ := mem_sigmaStab_iff_exists_add.mp hstab
      have hblk : ((T_mat * (A + Btrue * K) * T_mat⁻¹).submatrix e e).IsSchurStable := by
        rw [isSchurStable_submatrix_equiv]
        exact (Matrix.isSchurStable_conj hTdet).mpr hK
      let Pblk := (T_mat * P * T_mat⁻¹).submatrix e e
      have hP21 : ∀ (j : Fin (n - n₁)) (k : Fin n₁),
          (T_mat * P * T_mat⁻¹) (e (Sum.inr j)) (e (Sum.inl k)) = 0 := fun j k ↦ by
        have h := congrFun (congrFun hM21 j) k
        simpa [Matrix.toBlocks₂₁] using h
      have hTAP : (T_mat * A * T_mat⁻¹).submatrix e e =
          Matrix.fromBlocks (A₁₁ + c • Pblk.toBlocks₁₁) (A₁₂ + c • Pblk.toBlocks₁₂)
            0 (A₂₂ + c • M₂₂) := by
        have hmul_eq : T_mat * A * T_mat⁻¹ =
            T_mat * Atrue * T_mat⁻¹ + c • (T_mat * P * T_mat⁻¹) := by
          simp only [A, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
        rw [hmul_eq, submatrix_add_eq, submatrix_smul_eq, hTAT]
        ext (i | j) (k | l)
        · simp [Pblk, Matrix.toBlocks₁₁]
        · simp [Pblk, Matrix.toBlocks₁₂]
        · simp [hP21 j k]
        · simp [M₂₂, Matrix.toBlocks₂₂]
      rw [conj_add_mul_submatrix e hTAP hTB K (Matrix.fromCols_toCols _).symm,
        Matrix.isSchurStable_fromBlocks_zero₂₁] at hblk
      have htr_le : |(A₂₂ + c • M₂₂).trace| ≤ ((n - n₁ : ℕ) : ℝ) :=
        abs_trace_le_of_isSchurStable' hblk.2
      have htr_eq : (A₂₂ + c • M₂₂).trace = (n - n₁ : ℕ) + 1 := by
        rw [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, hM22_tr]
        have hne0 : ξ ⬝ᵥ ξ ≠ 0 := ne_of_gt hξdot
        dsimp [c]
        field_simp [hne0]
        ring
      rw [htr_eq] at htr_le
      have hge0 : (0 : ℝ) ≤ ((n - n₁ : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith [le_abs_self ((n - n₁ : ℕ) + 1 : ℝ)]
  have hdiffRank : (Xplus - Xminus).rank < n := by
    let V : Submodule ℝ (Fin n → ℝ) := LinearMap.range Xminus.mulVecLin
    let R : Submodule ℝ (Fin n → ℝ) := Matrix.reachableSubmodule Atrue Btrue
    obtain ⟨W₀, hW₀⟩ := Submodule.exists_isCompl (R.comap V.subtype)
    let W : Submodule ℝ (Fin n → ℝ) := W₀.map V.subtype
    let L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := (Atrue - 1).mulVecLin
    have hV_eq : R ⊔ W = V := by
      have hreach' : R ≤ V.subtype.range := by simpa [V, R] using hreach
      have hmap : (R.comap V.subtype).map V.subtype = R := Submodule.map_comap_eq_of_le hreach'
      have htop : (⊤ : Submodule ℝ V).map V.subtype = V := Submodule.map_subtype_top V
      rw [← hmap, ← Submodule.map_sup, hW₀.sup_eq_top, htop]
    have hLR : Submodule.map L R ≤ R := by
      rintro _ ⟨v, hv, rfl⟩
      have hAv : Atrue *ᵥ v ∈ R :=
        Matrix.map_mulVecLin_reachableSubmodule_le Atrue Btrue ⟨v, hv, rfl⟩
      have hsub : L v = Atrue *ᵥ v - v := by
        simp [L]
      rw [hsub]
      exact R.sub_mem hAv hv
    have hB_le : LinearMap.range Btrue.mulVecLin ≤ R := by
      simpa using Matrix.range_pow_mul_le_reachableSubmodule Atrue Btrue 0
    have hrange_le : LinearMap.range (Xplus - Xminus).mulVecLin ≤ R ⊔ Submodule.map L W := by
      rintro _ ⟨w, rfl⟩
      have hXp : Xplus = Atrue * Xminus + Btrue * Uminus := mem_sigmaD_iff.mp htrue.1
      have hdiff_eq : (Xplus - Xminus).mulVecLin w =
          L (Xminus *ᵥ w) + Btrue *ᵥ (Uminus *ᵥ w) := by
        change (Xplus - Xminus) *ᵥ w = _
        rw [hXp, Matrix.sub_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec]
        simp only [L, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec]
        abel
      rw [hdiff_eq]
      have hLmem : L (Xminus *ᵥ w) ∈ Submodule.map L V := ⟨Xminus *ᵥ w, ⟨w, rfl⟩, rfl⟩
      rw [← hV_eq, Submodule.map_sup] at hLmem
      have hLmem' : L (Xminus *ᵥ w) ∈ R ⊔ Submodule.map L W :=
        sup_le_sup_right hLR (Submodule.map L W) hLmem
      exact Submodule.add_mem _ hLmem' (Submodule.mem_sup_left (hB_le ⟨Uminus *ᵥ w, rfl⟩))
    have hfin_V : Module.finrank ℝ R + Module.finrank ℝ W = Module.finrank ℝ V := by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq (R.comap V.subtype) W₀
      rw [hW₀.sup_eq_top, hW₀.inf_eq_bot, finrank_bot, add_zero, finrank_top] at hsum
      have hreach' : R ≤ V.subtype.range := by simpa [V, R] using hreach
      have hR_eq : Module.finrank ℝ (R.comap V.subtype) = Module.finrank ℝ R := by
        rw [← Submodule.finrank_map_subtype_eq V (R.comap V.subtype),
          Submodule.map_comap_eq_of_le hreach']
      have hW_eq : Module.finrank ℝ W = Module.finrank ℝ W₀ :=
        Submodule.finrank_map_subtype_eq V W₀
      rw [hR_eq, ← hW_eq] at hsum
      exact hsum.symm
    have hrank_le : (Xplus - Xminus).rank ≤ Xminus.rank := by
      have h1 : (Xplus - Xminus).rank ≤ Module.finrank ℝ ↥(R ⊔ Submodule.map L W) :=
        Submodule.finrank_mono hrange_le
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq R (Submodule.map L W)
      have h3 : Module.finrank ℝ (Submodule.map L W) ≤ Module.finrank ℝ W :=
        Submodule.finrank_map_le L W
      have hV_rank : Module.finrank ℝ V = Xminus.rank := rfl
      omega
    exact lt_of_le_of_lt hrank_le hrank
  exact ⟨hEmpty, hNotCont, hrank, hBeq, hNotStab, hdiffRank⟩

end FullRankAndRankDeficient

end Papers.arxiv_2510_25452
