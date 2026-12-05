module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Cass, Francesco Piatti, Jeffrey Pei,
   "Numerical Schemes for Signature Kernels", arXiv:2502.08470,
   https://arxiv.org/abs/2502.08470v1, DOI: https://doi.org/10.1137/25m1740681. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BoundedVariation.Polygonal.Basic
public import Papers.arxiv_2502_08470.GridPropagator
public import Papers.arxiv_2502_08470.PolyApproxScheme
public import Papers.arxiv_2502_08470.PowerSeriesPropagator
public import Papers.arxiv_2502_08470.SignatureKernelPDE
public import TauCeti.Analysis.SpecialFunctions.BesselI

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Global Truncation Error and Convergence of the Polynomial Approximation Scheme

Formalizes Theorem 3.2 and its convergence corollary for the order-$N$
polynomial approximation numerical scheme applied to piecewise-linear paths in a real Hilbert
space, under standard Lean axioms.

## Source correspondence

Formalizes Section 3.2: Eq. `\label{gtedef}` and Theorem 3.2 of
*Numerical Schemes for Signature Kernels* (`arXiv:2502.08470`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_08470

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval Nat InnerProductSpace

/-! ### Section 1: Global Truncation Error (Theorem 3.2) and Convergence -/

/-- Elementary power-sum bound $\sum_{m=0}^{M} m^{p} \le \frac{(M + 1)^{p+1} - 1}{p + 1}$ for
all $M \in \mathbb{N}$ and $p \ge 1$. -/
private lemma sum_nat_pow_le_div (M : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    (∑ m ∈ Finset.range (M + 1), ((m : ℝ) ^ p)) ≤
      ((((M + 1 : ℕ) : ℝ) ^ (p + 1) - 1) / ((p + 1 : ℕ) : ℝ)) := by
  induction M with
  | zero =>
    rw [Finset.sum_range_one, Nat.cast_zero, zero_pow (by omega)]
    simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hstep : (((k + 1 : ℕ) : ℝ) ^ p) ≤
        ((((k + 2 : ℕ) : ℝ) ^ (p + 1) - ((k + 1 : ℕ) : ℝ) ^ (p + 1)) / ((p + 1 : ℕ) : ℝ)) := by
      have hp1 : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := by positivity
      rw [le_div_iff₀ hp1]
      have hbin : (((k + 2 : ℕ) : ℝ) ^ (p + 1)) =
          ∑ j ∈ Finset.range (p + 2),
            (((k + 1 : ℕ) : ℝ) ^ j * (1 : ℝ) ^ (p + 1 - j) * ((p + 1).choose j : ℝ)) := by
        rw [← add_pow]; congr 1; push_cast; ring
      have hge : ∑ j ∈ ({p, p + 1} : Finset ℕ),
          (((k + 1 : ℕ) : ℝ) ^ j * (1 : ℝ) ^ (p + 1 - j) * ((p + 1).choose j : ℝ)) ≤
          ∑ j ∈ Finset.range (p + 2),
            (((k + 1 : ℕ) : ℝ) ^ j * (1 : ℝ) ^ (p + 1 - j) * ((p + 1).choose j : ℝ)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [Finset.mem_range]; omega
      have hpair : ∑ j ∈ ({p, p + 1} : Finset ℕ),
          (((k + 1 : ℕ) : ℝ) ^ j * (1 : ℝ) ^ (p + 1 - j) * ((p + 1).choose j : ℝ)) =
          ((k + 1 : ℕ) : ℝ) ^ p * ((p + 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) ^ (p + 1) := by
        rw [Finset.sum_pair (by omega)]
        simp [Nat.choose_succ_self_right, Nat.choose_self]
      linarith [hbin, hge, hpair]
    rw [show k + 1 + 1 = k + 2 by omega]
    have hcomb := add_le_add ih hstep
    have hrhs : ((((k + 1 : ℕ) : ℝ) ^ (p + 1) - 1) / ((p + 1 : ℕ) : ℝ)) +
        ((((k + 2 : ℕ) : ℝ) ^ (p + 1) - ((k + 1 : ℕ) : ℝ) ^ (p + 1)) / ((p + 1 : ℕ) : ℝ)) =
        ((((k + 2 : ℕ) : ℝ) ^ (p + 1) - 1) / ((p + 1 : ℕ) : ℝ)) := by ring
    linarith

section GlobalError

variable {u u' v v' : ℝ}
variable (N : ℕ) (P_I : IntervalSubdivision u u') (P_J : IntervalSubdivision v v')
variable (C : Fin P_I.n → Fin P_J.n → ℝ)

private lemma error_truncLE_bound_by_diag {K Δ : ℝ} (hK : 0 < K) (hΔ : 0 < Δ)
    (hC : ∀ i j, |C i j| ≤ K) (hI : P_I.mesh ≤ Δ) (hJ : P_J.mesh ≤ Δ) :
    let ξ := (K * Δ ^ 2) ^ (N + 1) / (((N + 1)! : ℝ) ^ 2)
    ∀ m : ℕ, ∀ (i : Fin P_I.n) (j : Fin P_J.n), i.1 + j.1 = m →
      weightedPairNorm (((m + 1 : ℕ) : ℝ) * K * Δ)
        (seqTruncLE N (gridCoeffP P_I P_J C i.1 (j.1 + 1) - polyApproxP N P_I P_J C i.1 (j.1 + 1)),
         seqTruncLE N (gridCoeffQ P_I P_J C (i.1 + 1) j.1 - polyApproxQ N P_I P_J C (i.1 + 1) j.1))
        ≤ ξ * multiStepBound K Δ m * ∑ r ∈ Finset.range (m + 1), ((r : ℝ) ^ (N + 1)) := by
  intro ξ m
  induction m with
  | zero =>
    intro i j hij
    have hi0 : i.1 = 0 := by omega
    have hj0 : j.1 = 0 := by omega
    have hP0 : gridCoeffP P_I P_J C i.1 j.1 = unitSeq := by rw [hj0, gridCoeffP_zero_right]
    have hQ0 : gridCoeffQ P_I P_J C i.1 j.1 = unitSeq := by rw [hi0, gridCoeffQ_zero_left]
    have hPh0 : polyApproxP N P_I P_J C i.1 j.1 = unitSeq := by rw [hj0, polyApproxP_zero_right]
    have hQh0 : polyApproxQ N P_I P_J C i.1 j.1 = unitSeq := by rw [hi0, polyApproxQ_zero_left]
    have hdiff1 : seqTruncLE N
        (gridCoeffP P_I P_J C i.1 (j.1 + 1) - polyApproxP N P_I P_J C i.1 (j.1 + 1)) = 0 := by
      rw [gridCoeffP_succ_right, polyApproxP_succ_right, hP0, hQ0, hPh0, hQh0]
      funext n; by_cases hn : n ≤ N <;> simp [seqTruncLE_def, hn]
    have hdiff2 : seqTruncLE N
        (gridCoeffQ P_I P_J C (i.1 + 1) j.1 - polyApproxQ N P_I P_J C (i.1 + 1) j.1) = 0 := by
      rw [gridCoeffQ_succ_left, polyApproxQ_succ_left, hP0, hQ0, hPh0, hQh0]
      funext n; by_cases hn : n ≤ N <;> simp [seqTruncLE_def, hn]
    rw [hdiff1, hdiff2, weightedPairNorm_def, weightedSeqNorm_zero, max_self,
      Finset.sum_range_one, Nat.cast_zero, zero_pow (Nat.succ_ne_zero N), mul_zero]
  | succ m ih =>
    intro i j hij
    set r₁ := ((m + 1 : ℕ) : ℝ) * K * Δ
    set r₂ := ((m + 2 : ℕ) : ℝ) * K * Δ
    have hr₁ : 0 < r₁ := by positivity
    have hγ : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
    set p := gridCoeffP P_I P_J C i.1 j.1
    set q := gridCoeffQ P_I P_J C i.1 j.1
    set ph := polyApproxP N P_I P_J C i.1 j.1
    set qh := polyApproxQ N P_I P_J C i.1 j.1
    have hpq_bdd := isWeightedBounded_gridCoeffP_Q P_I P_J C hK hΔ hC hI hJ i j (by omega)
    rw [hij] at hpq_bdd
    have hS : ∑ r ∈ Finset.range (m + 1), ((r : ℝ) ^ (N + 1)) ≥ 0 :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hξ0 : 0 ≤ ξ := by positivity
    have hμ_le : weightedSeqNorm r₁ (seqTruncLE N (p - ph)) ≤
        ξ * multiStepBound K Δ m * ∑ r ∈ Finset.range (m + 1), ((r : ℝ) ^ (N + 1)) := by
      cases hj : j.1 with
      | zero =>
        have hp0 : p = unitSeq := by simp [p, hj]
        have hph0 : ph = unitSeq := by simp [ph, hj]
        have hzero : seqTruncLE N (0 : ℕ → ℝ) = 0 := by funext n; simp [seqTruncLE_def]
        rw [hp0, hph0, sub_self, hzero, weightedSeqNorm_zero]
        have := (one_le_multiStepBound K Δ m)
        nlinarith [mul_nonneg hξ0 (show 0 ≤ multiStepBound K Δ m by linarith)]
      | succ j' =>
        have hih := ih i ⟨j', by omega⟩ (by dsimp; omega)
        rw [weightedPairNorm_def] at hih
        exact le_trans (le_max_left _ _) (by simpa [p, ph, hj] using hih)
    have hν_le : weightedSeqNorm r₁ (seqTruncLE N (q - qh)) ≤
        ξ * multiStepBound K Δ m * ∑ r ∈ Finset.range (m + 1), ((r : ℝ) ^ (N + 1)) := by
      cases hi : i.1 with
      | zero =>
        have hq0 : q = unitSeq := by simp [q, hi]
        have hqh0 : qh = unitSeq := by simp [qh, hi]
        have hzero : seqTruncLE N (0 : ℕ → ℝ) = 0 := by funext n; simp [seqTruncLE_def]
        rw [hq0, hqh0, sub_self, hzero, weightedSeqNorm_zero]
        have := (one_le_multiStepBound K Δ m)
        nlinarith [mul_nonneg hξ0 (show 0 ≤ multiStepBound K Δ m by linarith)]
      | succ i' =>
        have hih := ih ⟨i', by omega⟩ j (by dsimp; omega)
        rw [weightedPairNorm_def] at hih
        exact le_trans (le_max_right _ _) (by simpa [q, qh, hi] using hih)
    have hμ_bdd : IsWeightedBounded r₁ (seqTruncLE N (p - ph)) :=
      isWeightedBounded_of_mem_truncSubspace (seqTruncLE_mem_truncSubspace N _)
    have hν_bdd : IsWeightedBounded r₁ (seqTruncLE N (q - qh)) :=
      isWeightedBounded_of_mem_truncSubspace (seqTruncLE_mem_truncSubspace N _)
    have hph_eq : seqTruncLE N ph = ph := by
      funext n
      by_cases hn : n ≤ N
      · simp [seqTruncLE_def, hn]
      · simpa [ph, seqTruncLE_def, hn] using
          (mem_truncSubspace_iff.mp (polyApproxP_mem_truncSubspace N P_I P_J C i.1 j.1) n
            (not_le.mp hn)).symm
    have hqh_eq : seqTruncLE N qh = qh := by
      funext n
      by_cases hn : n ≤ N
      · simp [seqTruncLE_def, hn]
      · simpa [qh, seqTruncLE_def, hn] using
          (mem_truncSubspace_iff.mp (polyApproxQ_mem_truncSubspace N P_I P_J C i.1 j.1) n
            (not_le.mp hn)).symm
    -- Split (p^{i,j+1} - p̂^{i,j+1})^{<=N} = Λ^{<=N}(μ^{<=N}, ν^{<=N}) + Λ^{<=N}(p^{>N}, q^{>N})
    have hstep_comp : ∀ (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ Δ)
        (a₁ a₂ b₁ b₂ : ℕ → ℝ)
        (ha₁ : IsWeightedBounded r₁ a₁) (ha₂ : IsWeightedBounded r₁ a₂)
        (hb₁ : seqTruncLE N b₁ = b₁) (hb₂ : seqTruncLE N b₂ = b₂)
        (hpair_ab : weightedPairNorm r₁ (a₁, a₂) ≤ multiStepBound K Δ m)
        (hpair_err : weightedPairNorm r₁ (seqTruncLE N (a₁ - b₁), seqTruncLE N (a₂ - b₂)) ≤
          ξ * multiStepBound K Δ m * ∑ r ∈ Finset.range (m + 1), ((r : ℝ) ^ (N + 1))),
        weightedSeqNorm r₂ (seqTruncLE N (goursatTopCoeff (C i j) δ a₁ a₂ -
            seqTruncLE N (goursatTopCoeff (C i j) δ b₁ b₂))) ≤
          ξ * multiStepBound K Δ (m + 1) * ∑ r ∈ Finset.range (m + 2), ((r : ℝ) ^ (N + 1)) := by
      intro δ hδ0 hδ a₁ a₂ b₁ b₂ ha₁ ha₂ hb₁ hb₂ hpair_ab hpair_err
      have heq_fn : seqTruncLE N (goursatTopCoeff (C i j) δ a₁ a₂ -
          seqTruncLE N (goursatTopCoeff (C i j) δ b₁ b₂)) =
          seqTruncLE N (goursatTopCoeff (C i j) δ (seqTruncLE N (a₁ - b₁))
              (seqTruncLE N (a₂ - b₂))) +
          seqTruncLE N (goursatTopCoeff (C i j) δ (seqTruncGT N a₁) (seqTruncGT N a₂)) := by
        have hdecomp1 : a₁ = b₁ + (seqTruncLE N (a₁ - b₁) + seqTruncGT N a₁) := by
          funext n; rw [← hb₁]
          by_cases hn : n ≤ N
          · simp [seqTruncLE_def, seqTruncGT_def, hn, not_lt.mpr hn]
          · simp [seqTruncLE_def, seqTruncGT_def, hn, not_le.mp hn]
        have hdecomp2 : a₂ = b₂ + (seqTruncLE N (a₂ - b₂) + seqTruncGT N a₂) := by
          funext n; rw [← hb₂]
          by_cases hn : n ≤ N
          · simp [seqTruncLE_def, seqTruncGT_def, hn, not_lt.mpr hn]
          · simp [seqTruncLE_def, seqTruncGT_def, hn, not_le.mp hn]
        have hbdd_b2 : IsWeightedBounded r₁ b₂ := by
          rw [← hb₂]
          exact isWeightedBounded_of_mem_truncSubspace (seqTruncLE_mem_truncSubspace N _)
        have hbdd_e2 : IsWeightedBounded r₁ (seqTruncLE N (a₂ - b₂)) :=
          isWeightedBounded_of_mem_truncSubspace (seqTruncLE_mem_truncSubspace N _)
        have hbdd_t2 : IsWeightedBounded r₁ (seqTruncGT N a₂) := isWeightedBounded_seqTruncGT N ha₂
        funext n
        by_cases hn : n ≤ N
        · simp only [Pi.add_apply, Pi.sub_apply, seqTruncLE_def, hn, ite_true]
          have hadd1 := goursatTopCoeff_add (C := C i j) (Δcd := δ) (n := n)
            (p₁ := b₁) (p₂ := seqTruncLE N (a₁ - b₁) + seqTruncGT N a₁)
            (q₁ := b₂) (q₂ := seqTruncLE N (a₂ - b₂) + seqTruncGT N a₂)
            (summable_goursatTopCoeff_tail (summable_pow_of_isWeightedBounded hr₁ hbdd_b2 δ) n)
            (summable_goursatTopCoeff_tail
              (summable_pow_of_isWeightedBounded hr₁ (isWeightedBounded_add hbdd_e2 hbdd_t2) δ) n)
          have hadd2 := goursatTopCoeff_add (C := C i j) (Δcd := δ) (n := n)
            (p₁ := seqTruncLE N (a₁ - b₁)) (p₂ := seqTruncGT N a₁)
            (q₁ := seqTruncLE N (a₂ - b₂)) (q₂ := seqTruncGT N a₂)
            (summable_goursatTopCoeff_tail (summable_pow_of_isWeightedBounded hr₁ hbdd_e2 δ) n)
            (summable_goursatTopCoeff_tail (summable_pow_of_isWeightedBounded hr₁ hbdd_t2 δ) n)
          rw [← hdecomp1, ← hdecomp2] at hadd1
          linarith
        · simp [seqTruncLE_def, hn]
      rw [heq_fn]
      have hbdd1 : IsWeightedBounded r₂
          (seqTruncLE N (goursatTopCoeff (C i j) δ (seqTruncLE N (a₁ - b₁))
            (seqTruncLE N (a₂ - b₂)))) :=
        isWeightedBounded_of_mem_truncSubspace (seqTruncLE_mem_truncSubspace N _)
      have hbdd2 : IsWeightedBounded r₂
          (seqTruncLE N (goursatTopCoeff (C i j) δ (seqTruncGT N a₁) (seqTruncGT N a₂))) :=
        isWeightedBounded_of_mem_truncSubspace (seqTruncLE_mem_truncSubspace N _)
      have hbdd_e1 : IsWeightedBounded r₁ (seqTruncLE N (a₁ - b₁)) :=
        isWeightedBounded_of_mem_truncSubspace (seqTruncLE_mem_truncSubspace N _)
      have hbdd_e2 : IsWeightedBounded r₁ (seqTruncLE N (a₂ - b₂)) :=
        isWeightedBounded_of_mem_truncSubspace (seqTruncLE_mem_truncSubspace N _)
      have hbes0 : 0 ≤ Real.besselI 0 (2 * Real.sqrt (((m + 1 : ℕ) : ℝ) * K) * Δ) :=
        (Real.besselI_zero_left_pos _).le
      have hpart1 : weightedSeqNorm r₂
          (seqTruncLE N (goursatTopCoeff (C i j) δ (seqTruncLE N (a₁ - b₁))
            (seqTruncLE N (a₂ - b₂)))) ≤
          ξ * multiStepBound K Δ (m + 1) * ∑ r ∈ Finset.range (m + 1), ((r : ℝ) ^ (N + 1)) := by
        calc weightedSeqNorm r₂ _
            ≤ weightedSeqNorm r₂ (goursatTopCoeff (C i j) δ (seqTruncLE N (a₁ - b₁))
                (seqTruncLE N (a₂ - b₂))) :=
              weightedSeqNorm_seqTruncLE_le N
                (isWeightedBounded_goursatTopCoeff hK hΔ hγ (hC i j) hδ0 hδ hbdd_e1 hbdd_e2)
          _ ≤ weightedPairNorm r₁ (seqTruncLE N (a₁ - b₁), seqTruncLE N (a₂ - b₂)) *
                Real.besselI 0 (2 * Real.sqrt (((m + 1 : ℕ) : ℝ) * K) * Δ) :=
              weightedSeqNorm_goursatTopCoeff_le hK hΔ hγ (hC i j) hδ0 hδ hbdd_e1 hbdd_e2
          _ ≤ (ξ * multiStepBound K Δ m * ∑ r ∈ Finset.range (m + 1), ((r : ℝ) ^ (N + 1))) *
                Real.besselI 0 (2 * Real.sqrt (((m + 1 : ℕ) : ℝ) * K) * Δ) := by gcongr
          _ = ξ * multiStepBound K Δ (m + 1) * ∑ r ∈ Finset.range (m + 1), ((r : ℝ) ^ (N + 1)) := by
              rw [multiStepBound_succ]; ring
      have hpart2 : weightedSeqNorm r₂
          (seqTruncLE N (goursatTopCoeff (C i j) δ (seqTruncGT N a₁) (seqTruncGT N a₂))) ≤
          ξ * multiStepBound K Δ (m + 1) * (((m + 1 : ℕ) : ℝ) ^ (N + 1)) := by
        have hstep2 := weightedSeqNorm_truncLE_goursatTopCoeff_truncGT_le
          (p := a₁) (N := N) hK hΔ hγ (hC i j) hδ0 hδ ha₂
        have hpow_split : ((((m + 1 : ℕ) : ℝ) * K * Δ ^ 2) ^ (N + 1)) / (((N + 1)! : ℝ) ^ 2) =
            ξ * (((m + 1 : ℕ) : ℝ) ^ (N + 1)) := by
          simp only [ξ]; rw [mul_assoc ((m + 1 : ℕ) : ℝ), mul_pow]; ring
        rw [hpow_split] at hstep2
        calc weightedSeqNorm r₂ _
            ≤ weightedPairNorm r₁ (a₁, a₂) * (ξ * (((m + 1 : ℕ) : ℝ) ^ (N + 1))) *
                Real.besselI 0 (2 * Real.sqrt (((m + 1 : ℕ) : ℝ) * K) * Δ) := hstep2
          _ ≤ multiStepBound K Δ m * (ξ * (((m + 1 : ℕ) : ℝ) ^ (N + 1))) *
                Real.besselI 0 (2 * Real.sqrt (((m + 1 : ℕ) : ℝ) * K) * Δ) := by gcongr
          _ = ξ * multiStepBound K Δ (m + 1) * (((m + 1 : ℕ) : ℝ) ^ (N + 1)) := by
              rw [multiStepBound_succ]; ring
      calc weightedSeqNorm r₂ _
          ≤ weightedSeqNorm r₂ _ + weightedSeqNorm r₂ _ := weightedSeqNorm_add_le hbdd1 hbdd2
        _ ≤ ξ * multiStepBound K Δ (m + 1) * ∑ r ∈ Finset.range (m + 1), ((r : ℝ) ^ (N + 1)) +
            ξ * multiStepBound K Δ (m + 1) * (((m + 1 : ℕ) : ℝ) ^ (N + 1)) :=
            add_le_add hpart1 hpart2
        _ = ξ * multiStepBound K Δ (m + 1) * ∑ r ∈ Finset.range (m + 2), ((r : ℝ) ^ (N + 1)) := by
            rw [Finset.sum_range_succ (n := m + 1)]; ring
    have hpair_pq : weightedPairNorm r₁ (p, q) ≤ multiStepBound K Δ m := by
      simpa only [Nat.add_sub_cancel] using hpq_bdd.2.2
    have hpair_qp : weightedPairNorm r₁ (q, p) ≤ multiStepBound K Δ m := by
      rw [weightedPairNorm_def, max_comm]; simpa only [weightedPairNorm_def] using hpair_pq
    have hpair_err : weightedPairNorm r₁ (seqTruncLE N (p - ph), seqTruncLE N (q - qh)) ≤
        ξ * multiStepBound K Δ m * ∑ r ∈ Finset.range (m + 1), ((r : ℝ) ^ (N + 1)) := by
      rw [weightedPairNorm_def]; exact max_le hμ_le hν_le
    have hpair_err_sw : weightedPairNorm r₁ (seqTruncLE N (q - qh), seqTruncLE N (p - ph)) ≤
        ξ * multiStepBound K Δ m * ∑ r ∈ Finset.range (m + 1), ((r : ℝ) ^ (N + 1)) := by
      rw [weightedPairNorm_def, max_comm]; simpa only [weightedPairNorm_def] using hpair_err
    rw [weightedPairNorm_def, gridCoeffP_succ_right, polyApproxP_succ_right,
      gridCoeffQ_succ_left, polyApproxQ_succ_left]
    exact max_le
      (hstep_comp (P_J.pts j.succ - P_J.pts j.castSucc) (P_J.sub_nonneg_pts j)
        ((P_J.sub_le_mesh j).trans hJ) p q ph qh hpq_bdd.1 hpq_bdd.2.1 hph_eq hqh_eq
        hpair_pq hpair_err)
      (hstep_comp (P_I.pts i.succ - P_I.pts i.castSucc) (P_I.sub_nonneg_pts i)
        ((P_I.sub_le_mesh i).trans hI) q p qh ph hpq_bdd.2.1 hpq_bdd.1 hqh_eq hph_eq
        hpair_qp hpair_err_sw)

/-- **Theorem 3.2 (`\label{prop:globalte}`, Grid Global Truncation Error)**: for any partition
grid $\mathcal{D}_I \times \mathcal{D}_J$ with slopes $|C_{ij}| \le K$ and mesh sizes $\le \Delta$,
the difference between the exact terminal grid power series and the order-$N$ polynomial
approximation endpoint satisfies
$$
  \left|k(s_{\ell_x}, t_{\ell_y}) - \hat{k}^N(s_{\ell_x}, t_{\ell_y})\right| \le
  f(\ell_x + \ell_y - 1) \frac{(K \Delta^2)^{N+1}}{((N + 1)!)^2}
  \left[\frac{(\ell_x + \ell_y - 1)^{N+2}}{N + 2} + (\ell_x + \ell_y - 1)^{N+1}\right].
$$ -/
theorem global_truncation_error_grid {K Δ : ℝ} (hK0 : 0 ≤ K) (hΔ0 : 0 ≤ Δ)
    (hC : ∀ i j, |C i j| ≤ K) (hI : P_I.mesh ≤ Δ) (hJ : P_J.mesh ≤ Δ) :
    let iLast : Fin P_I.n := ⟨P_I.n - 1, by have := P_I.hn; omega⟩
    let kEnd := ∑' n : ℕ, gridCoeffP P_I P_J C iLast.1 P_J.n n *
      (P_I.pts (Fin.last P_I.n) - P_I.pts iLast.castSucc) ^ n
    let L := P_I.n + P_J.n - 1
    |kEnd - polyApproxEndpoint N P_I P_J C| ≤
      multiStepBound K Δ L * ((K * Δ ^ 2) ^ (N + 1) / (((N + 1)! : ℝ) ^ 2)) *
        ((((L : ℝ) ^ (N + 2)) / ((N + 2 : ℕ) : ℝ)) + ((L : ℝ) ^ (N + 1))) := by
  intro iLast kEnd L
  have hL_ge : 1 ≤ L := by have := P_I.hn; have := P_J.hn; omega
  rcases eq_or_lt_of_le hK0 with rfl | hK
  · have hC0 : ∀ i j, C i j = 0 := fun i j ↦ abs_nonpos_iff.mp (hC i j)
    have hk1 : kEnd = 1 := by
      simp only [kEnd, gridCoeffP_eq_unitSeq_of_zero P_I P_J hC0]
      exact (hasSum_unitSeq_pow _).tsum_eq
    have hhat1 : polyApproxEndpoint N P_I P_J C = 1 := by
      rw [polyApproxEndpoint_def]
      have hp1 := (polyApproxPQ_eq_unitSeq_of_zero N P_I P_J hC0 (P_I.n - 1) P_J.n).1
      have hq1 := (polyApproxPQ_eq_unitSeq_of_zero N P_I P_J hC0 P_I.n (P_J.n - 1)).2
      rw [hp1, hq1, Finset.sum_eq_single 0]
      · norm_num
      · intro n _ hn0; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0; simp
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h0
    rw [hk1, hhat1, sub_self, abs_zero]
    simp [zero_pow (Nat.succ_ne_zero N)]
  rcases eq_or_lt_of_le hΔ0 with rfl | hΔ
  · have hI0 : P_I.mesh = 0 := le_antisymm hI P_I.mesh_nonneg
    have hJ0 : P_J.mesh = 0 := le_antisymm hJ P_J.mesh_nonneg
    have hk1 : kEnd = 1 := by
      refine (gridLambda_endpoint_eq_sol P_I P_J C (k := fun _ ↦ (1 : ℝ)) continuousOn_const
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun i j s hs t _ ↦ ?_)).1
      have hδ : P_I.pts i.succ - P_I.pts i.castSucc = 0 :=
        le_antisymm ((P_I.sub_le_mesh i).trans hI0.le) (P_I.sub_nonneg_pts i)
      have hseq : s = P_I.pts i.castSucc := le_antisymm (by linarith [hs.2]) hs.1
      rw [hseq, intervalIntegral.integral_same]; ring
    have hhat1 : polyApproxEndpoint N P_I P_J C = 1 := by
      rw [polyApproxEndpoint_def]
      have hp1 := (polyApproxPQ_eq_unitSeq_of_mesh_zero N P_I P_J C hI0 hJ0 (P_I.n - 1) P_J.n).1
      have hq1 := (polyApproxPQ_eq_unitSeq_of_mesh_zero N P_I P_J C hI0 hJ0 P_I.n (P_J.n - 1)).2
      rw [hp1, hq1, Finset.sum_eq_single 0]
      · norm_num
      · intro n _ hn0; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0; simp
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h0
    rw [hk1, hhat1, sub_self, abs_zero]
    simp [zero_pow (Nat.succ_ne_zero N)]
  -- Main positive case: K > 0 and Δ > 0
  let jLast : Fin P_J.n := ⟨P_J.n - 1, by have := P_J.hn; omega⟩
  have hi_succ : iLast.succ = Fin.last P_I.n := by ext; simp [iLast]; have := P_I.hn; omega
  have hj_succ : jLast.succ = Fin.last P_J.n := by ext; simp [jLast]; have := P_J.hn; omega
  have hsum_ij : iLast.1 + jLast.1 = L - 1 := by
    simp [iLast, jLast, L]; have := P_I.hn; have := P_J.hn; omega
  have hL_eq : iLast.1 + jLast.1 + 1 = L := by omega
  set δI := P_I.pts (Fin.last P_I.n) - P_I.pts iLast.castSucc
  set δJ := P_J.pts (Fin.last P_J.n) - P_J.pts jLast.castSucc
  have hδI0 : 0 ≤ δI := by
    change 0 ≤ P_I.pts (Fin.last P_I.n) - P_I.pts iLast.castSucc
    rw [← hi_succ]; exact P_I.sub_nonneg_pts iLast
  have hδI : δI ≤ Δ := by
    change P_I.pts (Fin.last P_I.n) - P_I.pts iLast.castSucc ≤ Δ
    rw [← hi_succ]; exact (P_I.sub_le_mesh iLast).trans hI
  have hδJ0 : 0 ≤ δJ := by
    change 0 ≤ P_J.pts (Fin.last P_J.n) - P_J.pts jLast.castSucc
    rw [← hj_succ]; exact P_J.sub_nonneg_pts jLast
  have hδJ : δJ ≤ Δ := by
    change P_J.pts (Fin.last P_J.n) - P_J.pts jLast.castSucc ≤ Δ
    rw [← hj_succ]; exact (P_J.sub_le_mesh jLast).trans hJ
  set pEnd := gridCoeffP P_I P_J C iLast.1 P_J.n
  set qEnd := gridCoeffQ P_I P_J C P_I.n jLast.1
  set phEnd := polyApproxP N P_I P_J C iLast.1 P_J.n
  set qhEnd := polyApproxQ N P_I P_J C P_I.n jLast.1
  set rL := (L : ℝ) * K * Δ
  have hrL : 0 < rL := by positivity
  have hLam_bdd := isWeightedBounded_gridLambda P_I P_J C hK hΔ hC hI hJ iLast jLast
  have hLam_norm := weightedPairNorm_gridLambda_le P_I P_J C hK hΔ hC hI hJ iLast jLast
  rw [hL_eq, gridLambda_def, show jLast.1 + 1 = P_J.n by simp [jLast]; have := P_J.hn; omega,
    show iLast.1 + 1 = P_I.n by simp [iLast]; have := P_I.hn; omega] at hLam_bdd hLam_norm
  have hpEnd_bdd : IsWeightedBounded rL pEnd := hLam_bdd.1
  have hqEnd_bdd : IsWeightedBounded rL qEnd := hLam_bdd.2
  have hsym := gridLambda_endpoint_symm P_I P_J C
  have hsum_p : HasSum (fun n : ℕ ↦ pEnd n * δI ^ n) kEnd :=
    (summable_pow_of_isWeightedBounded hrL hpEnd_bdd δI).hasSum
  have hsum_q : HasSum (fun n : ℕ ↦ qEnd n * δJ ^ n) kEnd := by
    have hq_s := (summable_pow_of_isWeightedBounded hrL hqEnd_bdd δJ).hasSum
    rwa [show (∑' n : ℕ, qEnd n * δJ ^ n) = kEnd from hsym.symm] at hq_s
  have hsum_comb : HasSum (fun n : ℕ ↦ pEnd n * δI ^ n + qEnd n * δJ ^ n) (2 * kEnd) := by
    simpa [two_mul] using hsum_p.add hsum_q
  have hdecomp : kEnd - polyApproxEndpoint N P_I P_J C =
      (1 / 2 : ℝ) * ∑ n ∈ Finset.range (N + 1),
        (seqTruncLE N (pEnd - phEnd) n * δI ^ n + seqTruncLE N (qEnd - qhEnd) n * δJ ^ n) +
      (1 / 2 : ℝ) * ∑' k : ℕ,
        (pEnd (N + 1 + k) * δI ^ (N + 1 + k) + qEnd (N + 1 + k) * δJ ^ (N + 1 + k)) := by
    have hsplit := hsum_comb.summable.sum_add_tsum_nat_add (N + 1)
    rw [hsum_comb.tsum_eq] at hsplit
    rw [polyApproxEndpoint_def]
    have hsub : (∑ n ∈ Finset.range (N + 1), (pEnd n * δI ^ n + qEnd n * δJ ^ n)) -
        (∑ n ∈ Finset.range (N + 1), (phEnd n * δI ^ n + qhEnd n * δJ ^ n)) =
        ∑ n ∈ Finset.range (N + 1),
          (seqTruncLE N (pEnd - phEnd) n * δI ^ n + seqTruncLE N (qEnd - qhEnd) n * δJ ^ n) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn' : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      simp only [seqTruncLE_def, hn', ite_true, Pi.sub_apply]; ring
    have hts : (∑' k : ℕ, (pEnd (k + (N + 1)) * δI ^ (k + (N + 1)) +
        qEnd (k + (N + 1)) * δJ ^ (k + (N + 1)))) =
        ∑' k : ℕ, (pEnd (N + 1 + k) * δI ^ (N + 1 + k) +
          qEnd (N + 1 + k) * δJ ^ (N + 1 + k)) :=
      tsum_congr fun k ↦ by rw [Nat.add_comm k (N + 1)]
    rw [hts] at hsplit
    have hhat_eq : (∑ n ∈ Finset.range (N + 1),
        (polyApproxP N P_I P_J C (P_I.n - 1) P_J.n n *
            (P_I.pts (Fin.last P_I.n) - P_I.pts ⟨P_I.n - 1, by have := P_I.hn; omega⟩) ^ n +
         polyApproxQ N P_I P_J C P_I.n (P_J.n - 1) n *
            (P_J.pts (Fin.last P_J.n) - P_J.pts ⟨P_J.n - 1, by have := P_J.hn; omega⟩) ^ n)) =
        ∑ n ∈ Finset.range (N + 1), (phEnd n * δI ^ n + qhEnd n * δJ ^ n) := rfl
    rw [hhat_eq]
    linarith
  have hsqL : Real.sqrt (rL * Δ) = Real.sqrt ((L : ℝ) * K) * Δ := by
    rw [show rL * Δ = ((L : ℝ) * K) * Δ ^ 2 by simp only [rL]; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hΔ.le]
  set ξ := (K * Δ ^ 2) ^ (N + 1) / (((N + 1)! : ℝ) ^ 2)
  have herr_norm := error_truncLE_bound_by_diag N P_I P_J C hK hΔ hC hI hJ (L - 1) iLast jLast
    hsum_ij
  rw [show L - 1 + 1 = L by omega,
    show jLast.1 + 1 = P_J.n by simp [jLast]; have := P_J.hn; omega,
    show iLast.1 + 1 = P_I.n by simp [iLast]; have := P_I.hn; omega] at herr_norm
  have hsum_pow_le : (∑ r ∈ Finset.range L, ((r : ℝ) ^ (N + 1))) ≤
      ((L : ℝ) ^ (N + 2)) / ((N + 2 : ℕ) : ℝ) := by
    have h1 := sum_nat_pow_le_div (L - 1) (p := N + 1) (Nat.succ_le_succ (Nat.zero_le N))
    rw [show L - 1 + 1 = L by omega] at h1
    have h2 : (((L : ℝ) ^ (N + 2) - 1) / ((N + 2 : ℕ) : ℝ)) ≤
        ((L : ℝ) ^ (N + 2)) / ((N + 2 : ℕ) : ℝ) := by
      gcongr; linarith
    exact h1.trans h2
  have hf_succ : multiStepBound K Δ (L - 1) * Real.besselI 0 (2 * Real.sqrt ((L : ℝ) * K) * Δ) =
      multiStepBound K Δ L := by
    have := (multiStepBound_succ K Δ (L - 1)).symm
    rwa [show L - 1 + 1 = L by omega] at this
  have hbesL0 : 0 ≤ Real.besselI 0 (2 * Real.sqrt ((L : ℝ) * K) * Δ) :=
    (Real.besselI_zero_left_pos _).le
  have hGTE1 : |(1 / 2 : ℝ) * ∑ n ∈ Finset.range (N + 1),
      (seqTruncLE N (pEnd - phEnd) n * δI ^ n + seqTruncLE N (qEnd - qhEnd) n * δJ ^ n)| ≤
      multiStepBound K Δ L * ξ * (((L : ℝ) ^ (N + 2)) / ((N + 2 : ℕ) : ℝ)) := by
    have h1 := abs_half_sum_range_le hrL hδI0 hδI hδJ0 hδJ hΔ.le
      (isWeightedBounded_of_mem_truncSubspace (seqTruncLE_mem_truncSubspace N (pEnd - phEnd)))
      (isWeightedBounded_of_mem_truncSubspace (seqTruncLE_mem_truncSubspace N (qEnd - qhEnd))) N
    rw [hsqL, ← mul_assoc] at h1
    have hξ0 : 0 ≤ ξ := by positivity
    have hf0 : 0 ≤ multiStepBound K Δ (L - 1) := (one_le_multiStepBound K Δ _).trans' zero_le_one
    calc |(1 / 2 : ℝ) * ∑ n ∈ Finset.range (N + 1), _|
        ≤ weightedPairNorm rL (seqTruncLE N (pEnd - phEnd), seqTruncLE N (qEnd - qhEnd)) *
            Real.besselI 0 (2 * Real.sqrt ((L : ℝ) * K) * Δ) := h1
      _ ≤ (ξ * multiStepBound K Δ (L - 1) * ∑ r ∈ Finset.range L, ((r : ℝ) ^ (N + 1))) *
            Real.besselI 0 (2 * Real.sqrt ((L : ℝ) * K) * Δ) := by gcongr
      _ ≤ (ξ * multiStepBound K Δ (L - 1) * (((L : ℝ) ^ (N + 2)) / ((N + 2 : ℕ) : ℝ))) *
            Real.besselI 0 (2 * Real.sqrt ((L : ℝ) * K) * Δ) := by gcongr
      _ = multiStepBound K Δ L * ξ * (((L : ℝ) ^ (N + 2)) / ((N + 2 : ℕ) : ℝ)) := by
          rw [← hf_succ]; ring
  have hGTE2 : |(1 / 2 : ℝ) * ∑' k : ℕ,
      (pEnd (N + 1 + k) * δI ^ (N + 1 + k) + qEnd (N + 1 + k) * δJ ^ (N + 1 + k))| ≤
      multiStepBound K Δ L * ξ * ((L : ℝ) ^ (N + 1)) := by
    have h1 := abs_half_tsum_tail_le hrL hδI0 hδI hδJ0 hδJ hΔ.le hpEnd_bdd hqEnd_bdd N
    rw [hsqL, ← mul_assoc] at h1
    have hrL_pow : (rL * Δ) ^ (N + 1) / (((N + 1)! : ℝ) ^ 2) = ξ * ((L : ℝ) ^ (N + 1)) := by
      simp only [rL, ξ]; rw [show (L : ℝ) * K * Δ * Δ = (L : ℝ) * (K * Δ ^ 2) by ring, mul_pow]
      ring
    rw [hrL_pow] at h1
    calc |(1 / 2 : ℝ) * ∑' k : ℕ, _|
        ≤ weightedPairNorm rL (pEnd, qEnd) * (ξ * ((L : ℝ) ^ (N + 1))) *
            Real.besselI 0 (2 * Real.sqrt ((L : ℝ) * K) * Δ) := h1
      _ ≤ multiStepBound K Δ (L - 1) * (ξ * ((L : ℝ) ^ (N + 1))) *
            Real.besselI 0 (2 * Real.sqrt ((L : ℝ) * K) * Δ) := by
          gcongr; simpa [hsum_ij] using hLam_norm
      _ = multiStepBound K Δ L * ξ * ((L : ℝ) ^ (N + 1)) := by
          rw [← hf_succ]; ring
  rw [hdecomp]
  calc |_ + _| ≤ |_| + |_| := abs_add_le _ _
    _ ≤ multiStepBound K Δ L * ξ * (((L : ℝ) ^ (N + 2)) / ((N + 2 : ℕ) : ℝ)) +
        multiStepBound K Δ L * ξ * ((L : ℝ) ^ (N + 1)) := add_le_add hGTE1 hGTE2
    _ = multiStepBound K Δ L * ξ *
        ((((L : ℝ) ^ (N + 2)) / ((N + 2 : ℕ) : ℝ)) + ((L : ℝ) ^ (N + 1))) := by ring

end GlobalError

section SignatureKernelGTE

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Theorem 3.2 (`\label{prop:globalte}`, Signature Kernel Global Truncation Error)**: for any
two piecewise-linear paths $x, y$ on strict subdivisions $\mathcal{D}_I$ and $\mathcal{D}_J$ of
compact intervals $[u, u']$ and $[v, v']$ in a real Hilbert space $V$ with slope inner products
bounded by $K$, the order-$N$ polynomial approximation scheme satisfies
$$
  |k_{x,y}(u', v') - \hat{k}^N(u', v')| \le
  f(\ell_x + \ell_y - 1) \frac{(K \Delta^2)^{N+1}}{((N + 1)!)^2}
  \left[\frac{(\ell_x + \ell_y - 1)^{N+2}}{N + 2} + (\ell_x + \ell_y - 1)^{N+1}\right].
$$ -/
theorem global_truncation_error_signatureKernel {u u' v v' K : ℝ}
    (P_I : IntervalSubdivision u u') (P_J : IntervalSubdivision v v')
    (hI : StrictMono P_I.pts) (hJ : StrictMono P_J.pts)
    (x y : ℝ → V) (hK0 : 0 ≤ K)
    (hK : ∀ (i : Fin P_I.n) (j : Fin P_J.n),
      |⟪piecewiseLinearSlope P_I x i, piecewiseLinearSlope P_J y j⟫_ℝ| ≤ K)
    (N : ℕ) :
    let C : Fin P_I.n → Fin P_J.n → ℝ :=
      fun i j ↦ ⟪piecewiseLinearSlope P_I x i, piecewiseLinearSlope P_J y j⟫_ℝ
    let Δ := max P_I.mesh P_J.mesh
    let L := P_I.n + P_J.n - 1
    |signatureKernel (P_I.piecewiseLinear x) (P_J.piecewiseLinear y) u v u' v' -
        polyApproxEndpoint N P_I P_J C| ≤
      multiStepBound K Δ L * ((K * Δ ^ 2) ^ (N + 1) / (((N + 1)! : ℝ) ^ 2)) *
        ((((L : ℝ) ^ (N + 2)) / ((N + 2 : ℕ) : ℝ)) + ((L : ℝ) ^ (N + 1))) := by
  intro C Δ L
  obtain ⟨hx_m, _, hMx, hx_b⟩ := aestronglyMeasurable_and_ae_bdd_deriv_piecewiseLinear P_I hI x
  obtain ⟨hy_m, _, hMy, hy_b⟩ := aestronglyMeasurable_and_ae_bdd_deriv_piecewiseLinear P_J hJ y
  let k : ℝ × ℝ → ℝ := fun p ↦
    signatureKernel (P_I.piecewiseLinear x) (P_J.piecewiseLinear y) u v p.1 p.2
  have hk_cont : ContinuousOn k (Icc u u' ×ˢ Icc v v') :=
    continuousOn_signatureKernel P_I.hab P_J.hab hMx hMy hx_m hy_m hx_b hy_b
  have hk_bot : ∀ s ∈ Icc u u', k (s, v) = 1 := fun s _ ↦ by
    simp only [k, signatureKernel_bottom]
  have hk_left : ∀ t ∈ Icc v v', k (u, t) = 1 := fun t _ ↦ by
    simp only [k, signatureKernel_left]
  have hk_cell : ∀ (i : Fin P_I.n) (j : Fin P_J.n),
      ∀ s ∈ Icc (P_I.pts i.castSucc) (P_I.pts i.succ),
      ∀ t ∈ Icc (P_J.pts j.castSucc) (P_J.pts j.succ),
        k (s, t) = k (s, P_J.pts j.castSucc) + k (P_I.pts i.castSucc, t) -
          k (P_I.pts i.castSucc, P_J.pts j.castSucc) +
          C i j * ∫ r in P_I.pts i.castSucc..s, ∫ w in P_J.pts j.castSucc..t, k (r, w) :=
    fun i j s hs t ht ↦ signatureKernel_rect_integral_eq_piecewiseLinear P_I P_J hI hJ x y i j
      (left_mem_Icc.mpr (P_I.pts_castSucc_le_succ i)) hs
      (left_mem_Icc.mpr (P_J.pts_castSucc_le_succ j)) ht
  have hend := (gridLambda_endpoint_eq_sol P_I P_J C hk_cont hk_bot hk_left hk_cell).1
  have hΔ0 : 0 ≤ Δ := le_trans P_I.mesh_nonneg (le_max_left _ _)
  rw [show signatureKernel (P_I.piecewiseLinear x) (P_J.piecewiseLinear y) u v u' v' =
      ∑' n : ℕ, gridCoeffP P_I P_J C (P_I.n - 1) P_J.n n *
        (P_I.pts (Fin.last P_I.n) - P_I.pts ⟨P_I.n - 1, by have := P_I.hn; omega⟩) ^ n from
    hend.symm]
  exact global_truncation_error_grid N P_I P_J C hK0 hΔ0 hK (le_max_left _ _) (le_max_right _ _)

/-- Convergence corollary of Theorem 3.2: as the truncation order $N \to \infty$, the polynomial
approximation scheme converges to the exact signature kernel $k_{x,y}(u', v')$. -/
theorem tendsto_polyApproxEndpoint_signatureKernel {u u' v v' : ℝ}
    (P_I : IntervalSubdivision u u') (P_J : IntervalSubdivision v v')
    (hI : StrictMono P_I.pts) (hJ : StrictMono P_J.pts) (x y : ℝ → V) :
    let C : Fin P_I.n → Fin P_J.n → ℝ :=
      fun i j ↦ ⟪piecewiseLinearSlope P_I x i, piecewiseLinearSlope P_J y j⟫_ℝ
    Tendsto (fun N : ℕ ↦ polyApproxEndpoint N P_I P_J C) atTop
      (𝓝 (signatureKernel (P_I.piecewiseLinear x) (P_J.piecewiseLinear y) u v u' v')) := by
  intro C
  set K : ℝ := ∑ i : Fin P_I.n, ∑ j : Fin P_J.n, |C i j|
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hK : ∀ i j, |C i j| ≤ K := fun i j ↦
    le_trans (Finset.single_le_sum (f := fun b ↦ |C i b|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ j))
      (Finset.single_le_sum (f := fun a ↦ ∑ b, |C a b|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
  set Δ := max P_I.mesh P_J.mesh
  set L := P_I.n + P_J.n - 1
  set A := K * Δ ^ 2 * (L : ℝ)
  have hA0 : 0 ≤ A := by positivity
  have hbound : ∀ N : ℕ,
      ‖polyApproxEndpoint N P_I P_J C -
        signatureKernel (P_I.piecewiseLinear x) (P_J.piecewiseLinear y) u v u' v'‖ ≤
      multiStepBound K Δ L * ((L : ℝ) + 1) * (A ^ (N + 1) / ((N + 1)! : ℝ)) := by
    intro N
    rw [Real.norm_eq_abs, abs_sub_comm]
    have hg := global_truncation_error_signatureKernel P_I P_J hI hJ x y hK0 hK N
    have hfac_ge : (1 : ℝ) ≤ ((N + 1)! : ℝ) := by exact_mod_cast Nat.factorial_pos (N + 1)
    have hfac_sq : ((N + 1)! : ℝ) ≤ (((N + 1)! : ℝ) ^ 2) := by nlinarith
    have hN2 : (1 : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ N + 2 by omega)
    have hbr : (((L : ℝ) ^ (N + 2)) / ((N + 2 : ℕ) : ℝ)) + ((L : ℝ) ^ (N + 1)) ≤
        ((L : ℝ) + 1) * ((L : ℝ) ^ (N + 1)) := by
      have hdiv : ((L : ℝ) ^ (N + 2)) / ((N + 2 : ℕ) : ℝ) ≤ (L : ℝ) ^ (N + 2) :=
        div_le_self (by positivity) hN2
      rw [pow_succ (L : ℝ) (N + 1)] at hdiv ⊢
      linarith
    have hf0 : 0 ≤ multiStepBound K Δ L := (one_le_multiStepBound K Δ L).trans' zero_le_one
    have hdiv_fac : (K * Δ ^ 2) ^ (N + 1) / (((N + 1)! : ℝ) ^ 2) ≤
        (K * Δ ^ 2) ^ (N + 1) / ((N + 1)! : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hfac_sq
    calc |signatureKernel (P_I.piecewiseLinear x) (P_J.piecewiseLinear y) u v u' v' -
            polyApproxEndpoint N P_I P_J C|
        ≤ multiStepBound K Δ L * ((K * Δ ^ 2) ^ (N + 1) / (((N + 1)! : ℝ) ^ 2)) *
            ((((L : ℝ) ^ (N + 2)) / ((N + 2 : ℕ) : ℝ)) + ((L : ℝ) ^ (N + 1))) := hg
      _ ≤ multiStepBound K Δ L * ((K * Δ ^ 2) ^ (N + 1) / ((N + 1)! : ℝ)) *
            (((L : ℝ) + 1) * ((L : ℝ) ^ (N + 1))) := by gcongr
      _ = multiStepBound K Δ L * ((L : ℝ) + 1) * (A ^ (N + 1) / ((N + 1)! : ℝ)) := by
          simp only [A, mul_pow]; ring
  have htend0 : Tendsto (fun N : ℕ ↦
      multiStepBound K Δ L * ((L : ℝ) + 1) * (A ^ (N + 1) / ((N + 1)! : ℝ))) atTop (𝓝 0) := by
    have hpow := (Real.summable_pow_div_factorial A).tendsto_atTop_zero.comp
      (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def, mul_zero] using
      hpow.const_mul (multiStepBound K Δ L * ((L : ℝ) + 1))
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) hbound htend0)

end SignatureKernelGTE

end Papers.arxiv_2502_08470
