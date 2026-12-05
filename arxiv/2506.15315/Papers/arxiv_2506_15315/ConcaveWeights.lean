module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anne Gagneux, Mathurin Massias, and Emmanuel
   Soubies, "Proximal Operators of Sorted Nonconvex Penalties", arXiv:2506.15315 (v1),
   https://arxiv.org/abs/2506.15315v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_15315.Basic
public import Papers.arxiv_2506_15315.PAV
public import Papers.arxiv_2506_15315.ScalarExamples

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Global-Minimizer Weight Regime, Concave Weights for Sorted $\ell_q$, and Boundary Counterexamples

This module formalizes the global-minimizer weight regime hypothesis from Section IV-C of
`arXiv:2506.15315v1`, proves its prefix-subproblem stability and its validity for sorted $\ell_q$
($0 < q < 1$) under concave, non-increasing, nonnegative regularization weights (instantiated on
OSCAR linear weights and fractional-power concave weights), bridges `IsNonconvexScalarPenalty` to
`IsSortedPenaltyKernel`, and establishes standalone counterexamples on genuine carriers for the
boundary and tie conditions documented in `README.md#formalization-notes`.

## Main declarations

* `Papers.arxiv_2506_15315.IsGlobalMinWeightRegime`,
  `Papers.arxiv_2506_15315.IsGlobalMinWeightRegime.inflectionPoint_leftSplit_le`,
  `Papers.arxiv_2506_15315.Block.castLE`, `Papers.arxiv_2506_15315.blockAvg_castLE`,
  `Papers.arxiv_2506_15315.IsGlobalMinWeightRegime.prefix`,
  `Papers.arxiv_2506_15315.IsGlobalMinWeightRegime.smul_lqKernel`
* `Papers.arxiv_2506_15315.blockAvg_le_loFin_of_antitone`,
  `Papers.arxiv_2506_15315.half_mul_loFin_le_blockAvg_of_concaveOn`,
  `Papers.arxiv_2506_15315.isGlobalMinWeightRegime_lqKernel_iff`,
  `Papers.arxiv_2506_15315.isGlobalMinWeightRegime_lqKernel_of_concaveOn_Icc`,
  `Papers.arxiv_2506_15315.isGlobalMinWeightRegime_lqKernel_of_concaveOn_Ici`
* `Papers.arxiv_2506_15315.oscarWeights`,
  `Papers.arxiv_2506_15315.isSortedWeights_oscarWeights`,
  `Papers.arxiv_2506_15315.isGlobalMinWeightRegime_lqKernel_oscarWeights`,
  `Papers.arxiv_2506_15315.powerConcaveWeights`,
  `Papers.arxiv_2506_15315.isSortedWeights_powerConcaveWeights`,
  `Papers.arxiv_2506_15315.isGlobalMinWeightRegime_lqKernel_powerConcaveWeights`,
  `Papers.arxiv_2506_15315.powerConcaveWeights_strictly_nonlinear`
* `Papers.arxiv_2506_15315.IsNonconvexScalarPenalty.isSortedPenaltyKernel`,
  `Papers.arxiv_2506_15315.prox_cone_tie_errata_counterexample`,
  `Papers.arxiv_2506_15315.penalized_to_constrained_pos_tau_counterexample`,
  `Papers.arxiv_2506_15315.localMin_at_localThreshold_errata_counterexample`,
  `Papers.arxiv_2506_15315.localMin_at_derivZeroLim_errata_counterexample`,
  `Papers.arxiv_2506_15315.logSum_localThreshold_min_errata_counterexample`,
  `Papers.arxiv_2506_15315.scalar_variation_boundary_counterexamples`

## Source correspondence

Read against `TSP_clean.tex` (`arXiv:2506.15315v1`):

* `\label{hypothesis:global_mins}`: `Papers.arxiv_2506_15315.IsGlobalMinWeightRegime`,
  `Papers.arxiv_2506_15315.IsGlobalMinWeightRegime.prefix`.
* `\label{example:extension_concave}`, `\label{proof:concave_ellq}`:
  `Papers.arxiv_2506_15315.half_mul_loFin_le_blockAvg_of_concaveOn`,
  `Papers.arxiv_2506_15315.isGlobalMinWeightRegime_lqKernel_iff`,
  `Papers.arxiv_2506_15315.isGlobalMinWeightRegime_lqKernel_of_concaveOn_Icc`,
  `Papers.arxiv_2506_15315.isGlobalMinWeightRegime_lqKernel_of_concaveOn_Ici`,
  `Papers.arxiv_2506_15315.isGlobalMinWeightRegime_lqKernel_oscarWeights`,
  `Papers.arxiv_2506_15315.isGlobalMinWeightRegime_lqKernel_powerConcaveWeights`.
* `\label{hyp:nonconvex}` (bridge to `\label{hyp:gen}`):
  `Papers.arxiv_2506_15315.IsNonconvexScalarPenalty.isSortedPenaltyKernel`.

## Formalization Notes

Standalone witnesses on genuine carriers for the statement boundary notes recorded in
`README.md#formalization-notes`:

* `\label{prop:prox_cone}`: `prox_cone_tie_errata_counterexample` exhibits a vector
  `y ∈ nonnegAntitoneCone 3` with tied entries (`y = (c, c, 0)`) and sorted $\ell_{1/2}$ weights
  `(2, 2, 1)` where `proxMapReal` contains an unsorted permutation `(0, x^*, 0) ∉ K_3^+`.
* `\label{app:details_clustering}`: `penalized_to_constrained_pos_tau_counterexample` exhibits a
  smooth convex datafit `g` and SLOPE penalty `Ψ` where `x^* = 0` globally minimizes `g + Ψ`
  with `Ψ(0) = 0`, so `τ ≥ 0` cannot be strengthened to `τ > 0`.
* `\label{prop:variation_scalar}` (ii) and Section IV-A Log-sum example:
  `scalar_variation_boundary_counterexamples` shows uniqueness of the local minimizer `0` at
  `y = τ(λ)`, non-optimality of `0` at `y = λ ψ_0'(0^+) > τ(λ)`, and
  `τ(λ) = λ / ε > min(2√λ - ε, λ / ε)` for log-sum when `0 < λ < ε^2`.
-/

public section

open Filter Finset Function Set Topology

namespace Papers.arxiv_2506_15315

/-! ### 1. Global-Minimizer Weight Regime and Prefix Stability -/

section GlobalMinRegime

/-- The global-minimizer weight regime hypothesis on a regularization sequence `lam : Fin p → ℝ`
with respect to a scalar nonconvex kernel `ψ₀`: for every contiguous block `B` and every prefix
sub-block `B₁` sharing the same lower endpoint (`B₁.lo = B.lo` and `B₁.hi ≤ B.hi`), the inflection
point at `blockAvg lam B₁` is at most the positive minimizer at the global threshold for
`blockAvg lam B`. -/
def IsGlobalMinWeightRegime {p : ℕ} (ψ₀ : ℝ → ℝ) (lam : Fin p → ℝ) : Prop :=
  ∀ (B B₁ : Block p), B₁.lo = B.lo → B₁.hi ≤ B.hi →
    inflectionPoint ψ₀ (blockAvg lam B₁) ≤
      posLocalMin ψ₀ (blockAvg lam B) (globalThreshold ψ₀ (blockAvg lam B))

theorem isGlobalMinWeightRegime_def {p : ℕ} (ψ₀ : ℝ → ℝ) (lam : Fin p → ℝ) :
    IsGlobalMinWeightRegime ψ₀ lam =
      ∀ (B B₁ : Block p), B₁.lo = B.lo → B₁.hi ≤ B.hi →
        inflectionPoint ψ₀ (blockAvg lam B₁) ≤
          posLocalMin ψ₀ (blockAvg lam B) (globalThreshold ψ₀ (blockAvg lam B)) := by
  rw [IsGlobalMinWeightRegime]

@[simp]
theorem isGlobalMinWeightRegime_iff {p : ℕ} {ψ₀ : ℝ → ℝ} {lam : Fin p → ℝ} :
    IsGlobalMinWeightRegime ψ₀ lam ↔
      ∀ (B B₁ : Block p), B₁.lo = B.lo → B₁.hi ≤ B.hi →
        inflectionPoint ψ₀ (blockAvg lam B₁) ≤
          posLocalMin ψ₀ (blockAvg lam B) (globalThreshold ψ₀ (blockAvg lam B)) := by
  rw [IsGlobalMinWeightRegime]

/-- Specialization of `IsGlobalMinWeightRegime` to the left split `B.leftSplit j hq hj` of a block
`B` at any `j` with `B.lo ≤ j < B.hi`. -/
theorem IsGlobalMinWeightRegime.inflectionPoint_leftSplit_le {p : ℕ} {ψ₀ : ℝ → ℝ}
    {lam : Fin p → ℝ} (hreg : IsGlobalMinWeightRegime ψ₀ lam) (B : Block p) (j : ℕ)
    (hq : B.lo ≤ j) (hj : j < B.hi) :
    inflectionPoint ψ₀ (blockAvg lam (B.leftSplit j hq hj)) ≤
      posLocalMin ψ₀ (blockAvg lam B) (globalThreshold ψ₀ (blockAvg lam B)) :=
  (isGlobalMinWeightRegime_iff.mp hreg) B (B.leftSplit j hq hj) rfl (le_of_lt hj)

/-- Embed a block on `Fin k` into `Fin p` when `k ≤ p`. -/
def Block.castLE {k p : ℕ} (hk : k ≤ p) (B : Block k) : Block p :=
  ⟨B.lo, B.hi, B.lo_le_hi, lt_of_lt_of_le B.hi_lt hk⟩

@[simp]
theorem Block.castLE_lo {k p : ℕ} (hk : k ≤ p) (B : Block k) :
    (B.castLE hk).lo = B.lo := by rw [Block.castLE]

@[simp]
theorem Block.castLE_hi {k p : ℕ} (hk : k ≤ p) (B : Block k) :
    (B.castLE hk).hi = B.hi := by rw [Block.castLE]

/-- Embedding a block from `Fin k` into `Fin p` (`k ≤ p`) preserves its cardinality. -/
theorem Block.card_finset_castLE {k p : ℕ} (hk : k ≤ p) (B : Block k) :
    (B.castLE hk).finset.card = B.finset.card := by
  rw [Block.card_finset, Block.card_finset, Block.castLE_lo, Block.castLE_hi]

/-- The block average of the `Fin k` prefix of `v : Fin p → ℝ` over `B : Block k` coincides with
the block average of `v` over `B.castLE hk`. -/
theorem blockAvg_castLE {k p : ℕ} (hk : k ≤ p) (v : Fin p → ℝ) (B : Block k) :
    blockAvg (fun i : Fin k ↦ v ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) B =
      blockAvg v (B.castLE hk) := by
  rw [blockAvg_def, blockAvg_def, B.card_finset_castLE hk]
  congr 1
  refine Finset.sum_bij (fun (i : Fin k) _ ↦ (⟨i.val, lt_of_lt_of_le i.isLt hk⟩ : Fin p))
    (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) (fun j hj ↦ ?_) fun _ _ ↦ rfl
  · rw [Block.mem_finset_iff, Block.castLE_lo, Block.castLE_hi]
    exact (B.mem_finset_iff i).mp hi
  · rw [Block.mem_finset_iff, Block.castLE_lo, Block.castLE_hi] at hj
    exact ⟨⟨j.val, lt_of_le_of_lt hj.2 B.hi_lt⟩, (B.mem_finset_iff _).mpr hj, rfl⟩

/-- Restriction stability of `IsGlobalMinWeightRegime`: if `lam : Fin p → ℝ` satisfies
`IsGlobalMinWeightRegime ψ₀` and `k ≤ p`, then its `k`-prefix also satisfies
`IsGlobalMinWeightRegime ψ₀`. -/
theorem IsGlobalMinWeightRegime.prefix {p k : ℕ} {ψ₀ : ℝ → ℝ} {lam : Fin p → ℝ}
    (hreg : IsGlobalMinWeightRegime ψ₀ lam) (hk : k ≤ p) :
    IsGlobalMinWeightRegime ψ₀ (fun i : Fin k ↦ lam ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) := by
  rw [isGlobalMinWeightRegime_iff] at hreg ⊢
  intro B B₁ hlo hhi
  rw [blockAvg_castLE hk lam B, blockAvg_castLE hk lam B₁]
  exact hreg (B.castLE hk) (B₁.castLE hk) (by simp [hlo]) (by simp [hhi])

private lemma inflectionPoint_zero_eq (ψ₀ : ℝ → ℝ) : inflectionPoint ψ₀ 0 = 0 :=
  ite_eq_right (lt_irrefl (0 : ℝ))

private lemma posLocalMin_zero_eq (ψ₀ : ℝ → ℝ) (y : ℝ) : posLocalMin ψ₀ 0 y = 0 :=
  ite_eq_right (lt_irrefl (0 : ℝ))

/-- Nonnegative stepsize scaling `i ↦ η * lam i` preserves `IsGlobalMinWeightRegime (lqKernel q)`
for $0 < q < 1$. -/
theorem IsGlobalMinWeightRegime.smul_lqKernel {p : ℕ} {q η : ℝ} {lam : Fin p → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hη : 0 ≤ η) (hnn : ∀ i, 0 ≤ lam i)
    (hreg : IsGlobalMinWeightRegime (lqKernel q) lam) :
    IsGlobalMinWeightRegime (lqKernel q) (fun i ↦ η * lam i) := by
  rw [isGlobalMinWeightRegime_iff] at hreg ⊢
  intro B B₁ hlo hhi
  have havg_smul (C : Block p) : blockAvg (fun i ↦ η * lam i) C = η * blockAvg lam C := by
    rw [blockAvg_def, blockAvg_def, ← Finset.mul_sum, mul_div_assoc]
  rw [havg_smul B, havg_smul B₁]
  rcases hη.eq_or_lt with rfl | hη_pos
  · simp only [zero_mul, inflectionPoint_zero_eq, posLocalMin_zero_eq, le_rfl]
  · have hscale_m (l : ℝ) (hl : 0 ≤ l) :
        inflectionPoint (lqKernel q) (η * l) =
          η ^ (1 / (2 - q)) * inflectionPoint (lqKernel q) l := by
      rcases hl.eq_or_lt with rfl | hl_pos
      · rw [mul_zero, inflectionPoint_zero_eq, mul_zero]
      · rw [inflectionPoint_lqKernel hq0 hq1 (mul_pos hη_pos hl_pos),
          inflectionPoint_lqKernel hq0 hq1 hl_pos,
          show η * l * q * (1 - q) = η * (l * q * (1 - q)) by ring,
          Real.mul_rpow hη_pos.le (by positivity)]
    have hscale_r (l : ℝ) (hl : 0 ≤ l) :
        posLocalMin (lqKernel q) (η * l) (globalThreshold (lqKernel q) (η * l)) =
          η ^ (1 / (2 - q)) * posLocalMin (lqKernel q) l (globalThreshold (lqKernel q) l) := by
      rcases hl.eq_or_lt with rfl | hl_pos
      · rw [mul_zero, posLocalMin_zero_eq, mul_zero]
      · rw [posLocalMin_lqKernel_at_globalThreshold hq0 hq1 (mul_pos hη_pos hl_pos),
          posLocalMin_lqKernel_at_globalThreshold hq0 hq1 hl_pos,
          show 2 * (η * l) * (1 - q) = η * (2 * l * (1 - q)) by ring,
          Real.mul_rpow hη_pos.le (by positivity)]
    rw [hscale_m _ (blockAvg_nonneg B₁ fun i _ ↦ hnn i),
      hscale_r _ (blockAvg_nonneg B fun i _ ↦ hnn i)]
    exact mul_le_mul_of_nonneg_left (hreg B B₁ hlo hhi) (Real.rpow_nonneg hη_pos.le _)

end GlobalMinRegime

/-! ### 2. Concave and OSCAR Weight Verification for Sorted $\ell_q$ -/

section ConcaveWeights

/-- For an antitone weight vector `lam` and any block `B₁` with `B₁.lo = B.lo`, the block average
on `B₁` never exceeds `lam B.loFin`. -/
theorem blockAvg_le_loFin_of_antitone {p : ℕ} {lam : Fin p → ℝ} (hanti : Antitone lam)
    {B B₁ : Block p} (hlo : B₁.lo = B.lo) :
    blockAvg lam B₁ ≤ lam B.loFin := by
  have hcard : (0 : ℝ) < B₁.finset.card := by exact_mod_cast B₁.card_pos
  rw [blockAvg_def, div_le_iff₀ hcard]
  calc ∑ i ∈ B₁.finset, lam i ≤ ∑ _i ∈ B₁.finset, lam B.loFin :=
        Finset.sum_le_sum fun i hi ↦ hanti (Fin.le_def.mpr <| by
          rw [Block.loFin_val, ← hlo]; exact ((B₁.mem_finset_iff i).mp hi).1)
    _ = lam B.loFin * B₁.finset.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma sum_hi_sub_val_eq {p : ℕ} (B : Block p) :
    ∑ i ∈ B.finset, ((B.hi : ℝ) - (i.val : ℝ)) =
      (B.finset.card : ℝ) * ((B.hi : ℝ) - (B.lo : ℝ)) / 2 := by
  have hrev : ∑ i ∈ B.finset, ((B.hi : ℝ) - (i.val : ℝ)) =
      ∑ j ∈ B.finset, ((j.val : ℝ) - (B.lo : ℝ)) := by
    refine Finset.sum_bij (fun i hi ↦ ⟨B.lo + B.hi - i.val, by
        rw [Block.mem_finset_iff] at hi; have := B.hi_lt; omega⟩) ?_ ?_ ?_ ?_
    · intro i hi; rw [Block.mem_finset_iff] at hi ⊢; dsimp; omega
    · intro i₁ hi₁ i₂ hi₂ heq
      rw [Block.mem_finset_iff] at hi₁ hi₂; have := Fin.mk.inj heq; exact Fin.ext (by omega)
    · intro j hj; rw [Block.mem_finset_iff] at hj
      exact ⟨⟨B.lo + B.hi - j.val, by have := B.hi_lt; omega⟩,
        by rw [Block.mem_finset_iff]; dsimp; omega, Fin.ext (by dsimp; omega)⟩
    · intro i hi; rw [Block.mem_finset_iff] at hi
      dsimp; rw [Nat.cast_sub (by omega), Nat.cast_add]; ring
  have hadd : 2 * ∑ i ∈ B.finset, ((B.hi : ℝ) - (i.val : ℝ)) =
      (B.finset.card : ℝ) * ((B.hi : ℝ) - (B.lo : ℝ)) := by
    calc 2 * ∑ i ∈ B.finset, ((B.hi : ℝ) - (i.val : ℝ))
        = (∑ i ∈ B.finset, ((B.hi : ℝ) - (i.val : ℝ))) +
            ∑ i ∈ B.finset, ((i.val : ℝ) - (B.lo : ℝ)) := by rw [two_mul, ← hrev]
      _ = ∑ i ∈ B.finset, (((B.hi : ℝ) - (i.val : ℝ)) + ((i.val : ℝ) - (B.lo : ℝ))) :=
            Finset.sum_add_distrib.symm
      _ = ∑ _i ∈ B.finset, ((B.hi : ℝ) - (B.lo : ℝ)) := Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (B.finset.card : ℝ) * ((B.hi : ℝ) - (B.lo : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
  linarith

/-- Discrete concave lower bound on block averages: if `lam i = Λ i.val` for a function `Λ`
concave on `[0, p - 1]` and `0 ≤ lam B.hiFin`, then `(1 / 2) * lam B.loFin ≤ blockAvg lam B`. -/
theorem half_mul_loFin_le_blockAvg_of_concaveOn {p : ℕ} {Λ : ℝ → ℝ} {lam : Fin p → ℝ}
    (hconc : ConcaveOn ℝ (Set.Icc (0 : ℝ) ((p : ℝ) - 1)) Λ)
    (hlam_eq : ∀ i : Fin p, lam i = Λ (i.val : ℝ))
    (B : Block p) (hhi_nn : 0 ≤ lam B.hiFin) :
    (1 / 2 : ℝ) * lam B.loFin ≤ blockAvg lam B := by
  rcases B.lo_le_hi.eq_or_lt with heq | hlt
  · have hsing : B = Block.singleton B.loFin := Block.ext rfl heq.symm
    have hlo_nn : 0 ≤ lam B.loFin := (Fin.ext heq : B.loFin = B.hiFin) ▸ hhi_nn
    conv_rhs => rw [hsing, blockAvg_singleton]
    linarith
  · have hlr : 0 < (B.hi : ℝ) - (B.lo : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hlt)
    have hr_le : (B.hi : ℝ) ≤ (p : ℝ) - 1 := by
      have : (B.hi : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast B.hi_lt
      linarith
    have hl_mem : (B.lo : ℝ) ∈ Set.Icc (0 : ℝ) ((p : ℝ) - 1) :=
      ⟨Nat.cast_nonneg _, (Nat.cast_le.mpr B.lo_le_hi).trans hr_le⟩
    have hr_mem : (B.hi : ℝ) ∈ Set.Icc (0 : ℝ) ((p : ℝ) - 1) := ⟨Nat.cast_nonneg _, hr_le⟩
    have hlo_val : lam B.loFin = Λ (B.lo : ℝ) := by simpa [Block.loFin_val] using hlam_eq B.loFin
    have hhi_val : lam B.hiFin = Λ (B.hi : ℝ) := by simpa [Block.hiFin_val] using hlam_eq B.hiFin
    have hpt : ∀ i ∈ B.finset,
        (((B.hi : ℝ) - (i.val : ℝ)) / ((B.hi : ℝ) - (B.lo : ℝ))) * lam B.loFin ≤ lam i := by
      intro i hi; rw [Block.mem_finset_iff] at hi
      have hli : (B.lo : ℝ) ≤ (i.val : ℝ) := Nat.cast_le.mpr hi.1
      have hir : (i.val : ℝ) ≤ (B.hi : ℝ) := Nat.cast_le.mpr hi.2
      let a : ℝ := ((B.hi : ℝ) - (i.val : ℝ)) / ((B.hi : ℝ) - (B.lo : ℝ))
      let b : ℝ := ((i.val : ℝ) - (B.lo : ℝ)) / ((B.hi : ℝ) - (B.lo : ℝ))
      have ha : 0 ≤ a := div_nonneg (by linarith) hlr.le
      have hb : 0 ≤ b := div_nonneg (by linarith) hlr.le
      have hab : a + b = 1 := by simp only [a, b]; field_simp [hlr.ne']; ring
      have hcomb : a • (B.lo : ℝ) + b • (B.hi : ℝ) = (i.val : ℝ) := by
        simp only [a, b, smul_eq_mul]; field_simp [hlr.ne']; ring
      have hci := hconc.2 hl_mem hr_mem ha hb hab
      rw [hcomb, ← hlam_eq i, ← hlo_val, ← hhi_val, smul_eq_mul, smul_eq_mul] at hci
      linarith [mul_nonneg hb hhi_nn]
    have hquot : (∑ i ∈ B.finset, ((B.hi : ℝ) - (i.val : ℝ))) /
        ((B.hi : ℝ) - (B.lo : ℝ)) = (B.finset.card : ℝ) / 2 := by
      rw [sum_hi_sub_val_eq B]; field_simp [hlr.ne']
    have hsum : ((B.finset.card : ℝ) / 2) * lam B.loFin ≤ ∑ i ∈ B.finset, lam i := by
      calc ((B.finset.card : ℝ) / 2) * lam B.loFin
          = ((∑ i ∈ B.finset, ((B.hi : ℝ) - (i.val : ℝ))) /
              ((B.hi : ℝ) - (B.lo : ℝ))) * lam B.loFin := by rw [hquot]
        _ = ∑ i ∈ B.finset,
              ((((B.hi : ℝ) - (i.val : ℝ)) / ((B.hi : ℝ) - (B.lo : ℝ))) * lam B.loFin) := by
              rw [Finset.sum_div, Finset.sum_mul]
        _ ≤ ∑ i ∈ B.finset, lam i := Finset.sum_le_sum hpt
    have hcard : (0 : ℝ) < B.finset.card := by exact_mod_cast B.card_pos
    rw [blockAvg_def, le_div_iff₀ hcard]; linarith

/-- Equivalence between `IsGlobalMinWeightRegime (lqKernel q) lam` ($0 < q < 1$) and the
block-average inequality `(q / 2) * blockAvg lam B₁ ≤ blockAvg lam B` for nonnegative weights. -/
theorem isGlobalMinWeightRegime_lqKernel_iff {p : ℕ} {q : ℝ} {lam : Fin p → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hnn : ∀ i, 0 ≤ lam i) :
    IsGlobalMinWeightRegime (lqKernel q) lam ↔
      ∀ B B₁ : Block p, B₁.lo = B.lo → B₁.hi ≤ B.hi →
        (q / 2) * blockAvg lam B₁ ≤ blockAvg lam B := by
  rw [isGlobalMinWeightRegime_iff]
  have h1q : 0 < 1 - q := by linarith
  have hexp : 0 < 1 / (2 - q) := div_pos one_pos (by linarith)
  constructor
  · intro hreg B B₁ hlo hhi
    have hle := hreg B B₁ hlo hhi
    rcases (blockAvg_nonneg B₁ fun i _ ↦ hnn i).eq_or_lt with hB₁_zero | hB₁_pos
    · rw [← hB₁_zero, mul_zero]; exact blockAvg_nonneg B fun i _ ↦ hnn i
    · rw [inflectionPoint_lqKernel hq0 hq1 hB₁_pos] at hle
      have hm_pos : 0 < (blockAvg lam B₁ * q * (1 - q)) ^ (1 / (2 - q)) := by positivity
      rcases (blockAvg_nonneg B fun i _ ↦ hnn i).eq_or_lt with hB_zero | hB_pos
      · rw [← hB_zero, posLocalMin_zero_eq] at hle; linarith
      · rw [posLocalMin_lqKernel_at_globalThreshold hq0 hq1 hB_pos,
          Real.rpow_le_rpow_iff (by positivity) (by positivity) hexp] at hle
        nlinarith
  · intro havg B B₁ hlo hhi
    rcases (blockAvg_nonneg B₁ fun i _ ↦ hnn i).eq_or_lt with hB₁_zero | hB₁_pos
    · rw [← hB₁_zero, inflectionPoint_zero_eq]
      rcases (blockAvg_nonneg B fun i _ ↦ hnn i).eq_or_lt with hB_zero | hB_pos
      · rw [← hB_zero, posLocalMin_zero_eq]
      · have hψ := isNonconvexScalarPenalty_lqKernel hq0 hq1
        exact (inflectionPoint_nonneg _ _).trans
          (inflectionPoint_le_posLocalMin hψ hB_pos (localThreshold_le_globalThreshold hψ hB_pos))
    · have hbound := havg B B₁ hlo hhi
      have hB_pos : 0 < blockAvg lam B := lt_of_lt_of_le (by positivity) hbound
      rw [inflectionPoint_lqKernel hq0 hq1 hB₁_pos,
        posLocalMin_lqKernel_at_globalThreshold hq0 hq1 hB_pos]
      exact Real.rpow_le_rpow (by positivity) (by nlinarith) hexp.le

/-- Concave, non-increasing, nonnegative weights `lam i = Λ i.val` on `[0, p - 1]` satisfy
`IsGlobalMinWeightRegime (lqKernel q)` for every $0 < q < 1$. -/
theorem isGlobalMinWeightRegime_lqKernel_of_concaveOn_Icc {p : ℕ} {q : ℝ} {Λ : ℝ → ℝ}
    {lam : Fin p → ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hconc : ConcaveOn ℝ (Set.Icc (0 : ℝ) ((p : ℝ) - 1)) Λ)
    (hlam_eq : ∀ i : Fin p, lam i = Λ (i.val : ℝ))
    (hanti : Antitone lam) (hnn : ∀ i : Fin p, 0 ≤ lam i) :
    IsGlobalMinWeightRegime (lqKernel q) lam := by
  rw [isGlobalMinWeightRegime_lqKernel_iff hq0 hq1 hnn]
  intro B B₁ hlo _
  have h1 := blockAvg_le_loFin_of_antitone hanti hlo
  have h2 := half_mul_loFin_le_blockAvg_of_concaveOn hconc hlam_eq B (hnn B.hiFin)
  nlinarith [hnn B.loFin]

/-- If `Λ : ℝ → ℝ` is concave, non-increasing, and nonnegative on `[1, ∞)` and
`lam i = Λ (i.val + 1)`, then `IsGlobalMinWeightRegime (lqKernel q) lam` holds for $0 < q < 1$. -/
theorem isGlobalMinWeightRegime_lqKernel_of_concaveOn_Ici {p : ℕ} {q : ℝ} {Λ : ℝ → ℝ}
    {lam : Fin p → ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hconc : ConcaveOn ℝ (Set.Ici (1 : ℝ)) Λ)
    (hanti : AntitoneOn Λ (Set.Ici (1 : ℝ)))
    (hnn : ∀ t ∈ Set.Ici (1 : ℝ), 0 ≤ Λ t)
    (hlam_eq : ∀ i : Fin p, lam i = Λ ((i.val : ℝ) + 1)) :
    IsGlobalMinWeightRegime (lqKernel q) lam := by
  have hconc₀ : ConcaveOn ℝ (Set.Icc (0 : ℝ) ((p : ℝ) - 1)) (fun t ↦ Λ (t + 1)) := by
    refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have h := hconc.2 (show (1 : ℝ) ≤ x + 1 by linarith [hx.1])
      (show (1 : ℝ) ≤ y + 1 by linarith [hy.1]) ha hb hab
    rwa [show a • (x + 1) + b • (y + 1) = (a • x + b • y) + 1 by
      simp only [smul_eq_mul]; linear_combination hab] at h
  have hanti_lam : Antitone lam := fun i j hij ↦ by
    rw [hlam_eq i, hlam_eq j]
    have hij' : (i.val : ℝ) ≤ (j.val : ℝ) := Nat.cast_le.mpr (Fin.le_def.mp hij)
    exact hanti (by change (1 : ℝ) ≤ _; linarith [Nat.cast_nonneg (α := ℝ) i.val])
      (by change (1 : ℝ) ≤ _; linarith [Nat.cast_nonneg (α := ℝ) j.val]) (by linarith)
  have hnn_lam : ∀ i : Fin p, 0 ≤ lam i := fun i ↦ by
    rw [hlam_eq i]; exact hnn _ (by change (1 : ℝ) ≤ _; linarith [Nat.cast_nonneg (α := ℝ) i.val])
  exact isGlobalMinWeightRegime_lqKernel_of_concaveOn_Icc hq0 hq1 hconc₀ hlam_eq hanti_lam hnn_lam

/-- Linear (OSCAR) regularization weights `λ_i = α + β (p - 1 - i)` on `Fin p`. -/
def oscarWeights {p : ℕ} (α β : ℝ) (i : Fin p) : ℝ :=
  α + β * ((p : ℝ) - 1 - (i.val : ℝ))

theorem oscarWeights_def {p : ℕ} (α β : ℝ) (i : Fin p) :
    oscarWeights α β i = α + β * ((p : ℝ) - 1 - (i.val : ℝ)) := by rw [oscarWeights]

@[simp]
theorem oscarWeights_apply {p : ℕ} (α β : ℝ) (i : Fin p) :
    oscarWeights α β i = α + β * ((p : ℝ) - 1 - (i.val : ℝ)) := by rw [oscarWeights]

/-- For `β ≥ 0`, `oscarWeights α β` is antitone. -/
theorem oscarWeights_antitone {p : ℕ} {α β : ℝ} (hβ : 0 ≤ β) :
    Antitone (oscarWeights (p := p) α β) := fun i j hij ↦ by
  simp only [oscarWeights_apply]; nlinarith [Nat.cast_le (α := ℝ).mpr (Fin.le_def.mp hij)]

/-- For `α ≥ 0` and `β ≥ 0`, `oscarWeights α β` is componentwise nonnegative. -/
theorem oscarWeights_nonneg {p : ℕ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (i : Fin p) :
    0 ≤ oscarWeights α β i := by
  have hi : (i.val : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast i.isLt
  simp only [oscarWeights_apply]; nlinarith

/-- For `p ≥ 2`, `α ≥ 0`, and `β > 0`, `oscarWeights α β` satisfies `IsSortedWeights`. -/
theorem isSortedWeights_oscarWeights {p : ℕ} (hp : 2 ≤ p) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) :
    IsSortedWeights (oscarWeights (p := p) α β) :=
  ⟨oscarWeights_antitone hβ.le, oscarWeights_nonneg hα hβ.le, ⟨⟨0, by omega⟩, ⟨p - 1, by omega⟩, by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    simp only [oscarWeights_apply, Nat.cast_zero, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    nlinarith⟩⟩

/-- OSCAR weights `oscarWeights α β` (`α ≥ 0`, `β ≥ 0`) satisfy
`IsGlobalMinWeightRegime (lqKernel q)` for every $0 < q < 1$. -/
theorem isGlobalMinWeightRegime_lqKernel_oscarWeights {p : ℕ} {q α β : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    IsGlobalMinWeightRegime (lqKernel q) (oscarWeights (p := p) α β) :=
  isGlobalMinWeightRegime_lqKernel_of_concaveOn_Icc (Λ := fun t ↦ α + β * ((p : ℝ) - 1 - t))
    hq0 hq1 ⟨convex_Icc _ _, fun _ _ _ _ _ _ _ _ hab ↦ le_of_eq <| by
      simp only [smul_eq_mul]; linear_combination (α + β * ((p : ℝ) - 1)) * hab⟩
    (fun i ↦ oscarWeights_apply α β i) (oscarWeights_antitone hβ) (oscarWeights_nonneg hα hβ)

/-- Fractional-power concave regularization weights `λ_i = (p - i)^r` ($0 < r \le 1$) on
`Fin p`, providing a genuinely nonlinear concave weight family. -/
noncomputable def powerConcaveWeights {p : ℕ} (r : ℝ) (i : Fin p) : ℝ :=
  ((p : ℝ) - (i.val : ℝ)) ^ r

theorem powerConcaveWeights_def {p : ℕ} (r : ℝ) (i : Fin p) :
    powerConcaveWeights r i = ((p : ℝ) - (i.val : ℝ)) ^ r := by rw [powerConcaveWeights]

@[simp]
theorem powerConcaveWeights_apply {p : ℕ} (r : ℝ) (i : Fin p) :
    powerConcaveWeights r i = ((p : ℝ) - (i.val : ℝ)) ^ r := by rw [powerConcaveWeights]

/-- For `p ≥ 2` and `0 < r`, `powerConcaveWeights r` satisfies `IsSortedWeights`. -/
theorem isSortedWeights_powerConcaveWeights {p : ℕ} (hp : 2 ≤ p) {r : ℝ} (hr : 0 < r) :
    IsSortedWeights (powerConcaveWeights (p := p) r) where
  antitone i j hij := by
    have hij' : (i.val : ℝ) ≤ (j.val : ℝ) := Nat.cast_le.mpr (Fin.le_def.mp hij)
    have hj_lt : (j.val : ℝ) < (p : ℝ) := by exact_mod_cast j.isLt
    rw [powerConcaveWeights_apply, powerConcaveWeights_apply]
    exact Real.rpow_le_rpow (by linarith) (by linarith) hr.le
  nonneg i := by
    have hi_lt : (i.val : ℝ) < (p : ℝ) := by exact_mod_cast i.isLt
    rw [powerConcaveWeights_apply]; exact Real.rpow_nonneg (by linarith) r
  exists_strict := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    simp only [powerConcaveWeights_apply, Nat.cast_zero, Nat.cast_one, sub_zero]
    exact Real.rpow_lt_rpow (by linarith) (by linarith) hr⟩

/-- Fractional-power concave weights `powerConcaveWeights r` ($0 \le r \le 1$) satisfy
`IsGlobalMinWeightRegime (lqKernel q)` for every $0 < q < 1$. -/
theorem isGlobalMinWeightRegime_lqKernel_powerConcaveWeights {p : ℕ} {q r : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    IsGlobalMinWeightRegime (lqKernel q) (powerConcaveWeights (p := p) r) := by
  have hconc : ConcaveOn ℝ (Set.Icc (0 : ℝ) ((p : ℝ) - 1)) (fun t ↦ ((p : ℝ) - t) ^ r) := by
    refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hrpow := (Real.concaveOn_rpow hr0 hr1).2
      (show 0 ≤ (p : ℝ) - x by linarith [hx.2]) (show 0 ≤ (p : ℝ) - y by linarith [hy.2]) ha hb hab
    rwa [show a • ((p : ℝ) - x) + b • ((p : ℝ) - y) = (p : ℝ) - (a • x + b • y) by
      simp only [smul_eq_mul]; linear_combination (p : ℝ) * hab] at hrpow
  have hanti : Antitone (powerConcaveWeights (p := p) r) := fun i j hij ↦ by
    have hij' : (i.val : ℝ) ≤ (j.val : ℝ) := Nat.cast_le.mpr (Fin.le_def.mp hij)
    have hj_lt : (j.val : ℝ) < (p : ℝ) := by exact_mod_cast j.isLt
    rw [powerConcaveWeights_apply, powerConcaveWeights_apply]
    exact Real.rpow_le_rpow (by linarith) (by linarith) hr0
  have hnn : ∀ i : Fin p, 0 ≤ powerConcaveWeights r i := fun i ↦ by
    have hi_lt : (i.val : ℝ) < (p : ℝ) := by exact_mod_cast i.isLt
    rw [powerConcaveWeights_apply]; exact Real.rpow_nonneg (by linarith) r
  exact isGlobalMinWeightRegime_lqKernel_of_concaveOn_Icc hq0 hq1 hconc
    (fun i ↦ powerConcaveWeights_apply r i) hanti hnn

/-- For `p ≥ 3`, `powerConcaveWeights (1 / 2)` has unequal consecutive differences, witnessing
that concave weights strictly extend linear OSCAR weights. -/
theorem powerConcaveWeights_strictly_nonlinear {p : ℕ} (hp : 3 ≤ p) :
    powerConcaveWeights (p := p) (1 / 2) ⟨0, by omega⟩ -
      powerConcaveWeights (p := p) (1 / 2) ⟨1, by omega⟩ ≠
    powerConcaveWeights (p := p) (1 / 2) ⟨1, by omega⟩ -
      powerConcaveWeights (p := p) (1 / 2) ⟨2, by omega⟩ := by
  intro heq
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  simp only [powerConcaveWeights_apply, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero,
    ← Real.sqrt_eq_rpow] at heq
  have hmid : 2 * Real.sqrt ((p : ℝ) - 1) = Real.sqrt (p : ℝ) + Real.sqrt ((p : ℝ) - 2) := by
    linarith
  have hsq1 : (2 * Real.sqrt ((p : ℝ) - 1)) ^ 2 = 4 * ((p : ℝ) - 1) := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
  have hsq2 : (Real.sqrt (p : ℝ) + Real.sqrt ((p : ℝ) - 2)) ^ 2 =
      2 * (p : ℝ) - 2 + 2 * (Real.sqrt (p : ℝ) * Real.sqrt ((p : ℝ) - 2)) := by
    rw [add_sq, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring
  have hprod : Real.sqrt (p : ℝ) * Real.sqrt ((p : ℝ) - 2) = (p : ℝ) - 1 := by
    linarith [congrArg (fun t : ℝ ↦ t ^ 2) hmid]
  have hprod_sq : (Real.sqrt (p : ℝ) * Real.sqrt ((p : ℝ) - 2)) ^ 2 =
      (p : ℝ) * ((p : ℝ) - 2) := by
    rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
  nlinarith [congrArg (fun t : ℝ ↦ t ^ 2) hprod]

end ConcaveWeights

/-! ### 3. Kernel Bridge and Genuine-Carrier Boundary Counterexamples -/

section Counterexamples

/-- Every scalar kernel `ψ₀` satisfying `IsNonconvexScalarPenalty` induces a two-argument sorted
penalty kernel `(z, λ) ↦ λ * ψ₀(z)` satisfying `IsSortedPenaltyKernel`. -/
theorem IsNonconvexScalarPenalty.isSortedPenaltyKernel {ψ₀ : ℝ → ℝ}
    (hψ₀ : IsNonconvexScalarPenalty ψ₀) :
    IsSortedPenaltyKernel (fun z lam ↦ lam * ψ₀ z) where
  zero_right _ _ := zero_mul _
  continuousOn _ _ := continuousOn_const.mul hψ₀.continuousOn
  monotoneOn _ hlam _ ha _ hb hab := mul_le_mul_of_nonneg_left (hψ₀.monotoneOn ha hb hab) hlam.le
  concaveOn _ hlam := hψ₀.concaveOn.smul hlam.le
  map_zero lam _ := by rw [hψ₀.map_zero, mul_zero]
  contDiffOn_Ioi _ _ := contDiffOn_const.mul hψ₀.contDiffOn_Ioi
  exists_deriv_limit_zero lam hlam := by
    obtain ⟨L, hL_nn, hL_tend⟩ := hψ₀.exists_deriv_limit_zero
    have hderiv_eq : ∀ᶠ z in 𝓝[>] (0 : ℝ),
        ((deriv (fun t ↦ lam * ψ₀ t) z : ℝ) : EReal) =
          (lam : EReal) * ((deriv ψ₀ z : ℝ) : EReal) := by
      filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
      rw [deriv_const_mul lam (hψ₀.differentiableAt_of_pos hz), EReal.coe_mul]
    cases L using EReal.rec with
    | bot => exact absurd hL_nn (not_le_of_gt EReal.bot_lt_zero)
    | top =>
      refine ⟨⊤, le_top, (Filter.tendsto_congr' hderiv_eq).mpr ?_⟩
      rw [EReal.tendsto_nhds_top_iff_real] at hL_tend ⊢
      intro M; filter_upwards [hL_tend (M / lam)] with z hz
      rw [← EReal.coe_mul, EReal.coe_lt_coe_iff]
      rwa [EReal.coe_lt_coe_iff, div_lt_iff₀ hlam, mul_comm] at hz
    | coe r =>
      refine ⟨((lam * r : ℝ) : EReal),
        EReal.coe_nonneg.mpr (mul_nonneg hlam.le (EReal.coe_nonneg.mp hL_nn)),
        (Filter.tendsto_congr' hderiv_eq).mpr ?_⟩
      simpa only [EReal.coe_mul] using
        EReal.tendsto_coe.mpr ((EReal.tendsto_coe.mp hL_tend).const_mul lam)
  deriv_mono_lam z hz l₁ _ l₂ _ h12 := by
    change deriv (fun t ↦ l₁ * ψ₀ t) z ≤ deriv (fun t ↦ l₂ * ψ₀ t) z
    rw [deriv_const_mul l₁ (hψ₀.differentiableAt_of_pos hz),
      deriv_const_mul l₂ (hψ₀.differentiableAt_of_pos hz)]
    exact mul_le_mul_of_nonneg_right h12 (hψ₀.deriv_pos_of_pos hz).le

/-- When `y ∈ nonnegAntitoneCone 3` has tied entries (`y = (c, c, 0)` at
`c = globalThreshold (lqKernel (1 / 2)) 2`) under sorted $\ell_{1/2}$ weights `lam = (2, 2, 1)`,
the unsorted vector `(0, x^*, 0)` lies in `proxMapReal (sortedPenalty ψ lam) 1 y` yet outside
`nonnegAntitoneCone 3`. -/
theorem prox_cone_tie_errata_counterexample :
    let ψ : ℝ → ℝ → ℝ := fun z l ↦ l * lqKernel (1 / 2) z
    let lam : Fin 3 → ℝ := ![2, 2, 1]
    let c : ℝ := globalThreshold (lqKernel (1 / 2)) 2
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![c, c, 0]
    let xstar : ℝ := posLocalMin (lqKernel (1 / 2)) 2 c
    let x_unsorted : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, xstar, 0]
    IsSortedPenaltyKernel ψ ∧ IsSortedWeights lam ∧ y ∈ nonnegAntitoneCone 3 ∧
      x_unsorted ∈ proxMapReal (sortedPenalty ψ lam) 1 y ∧
      x_unsorted ∉ nonnegAntitoneCone 3 ∧
      proxMapReal (sortedPenalty ψ lam) 1 y ≠
        {x ∈ nonnegAntitoneCone 3 |
          IsMinOn (unsortedProxObj ψ lam 1 y) (nonnegAntitoneCone 3) x} := by
  have hψ₀ := isNonconvexScalarPenalty_lqKernel (q := 1 / 2) (by norm_num) (by norm_num)
  let ψ : ℝ → ℝ → ℝ := fun z l ↦ l * lqKernel (1 / 2) z
  let lam : Fin 3 → ℝ := ![2, 2, 1]
  let c : ℝ := globalThreshold (lqKernel (1 / 2)) 2
  let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![c, c, 0]
  let xstar : ℝ := posLocalMin (lqKernel (1 / 2)) 2 c
  let x_sorted : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![xstar, 0, 0]
  let x_unsorted : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, xstar, 0]
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hm_pos : 0 < inflectionPoint (lqKernel (1 / 2)) 2 := by
    rw [inflectionPoint_lqKernel (by norm_num) (by norm_num) h2pos]; positivity
  have htau_lt : localThreshold (lqKernel (1 / 2)) 2 < c :=
    localThreshold_lt_globalThreshold_of_pos hψ₀ h2pos hm_pos
  have hc_pos : 0 < c := (localThreshold_pos hψ₀ h2pos).trans htau_lt
  have hxstar_pos : 0 < xstar := posLocalMin_pos hψ₀ h2pos htau_lt
  have hlam : IsSortedWeights lam :=
    ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [lam],
     fun i ↦ by fin_cases i <;> simp [lam], ⟨0, 2, by simp [lam]⟩⟩
  have hy_cone : y ∈ nonnegAntitoneCone 3 := mem_nonnegAntitoneCone_iff.mpr
    ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [y, hc_pos.le],
     fun i ↦ by fin_cases i <;> simp [y, hc_pos.le]⟩
  have hx_sorted_cone : x_sorted ∈ nonnegAntitoneCone 3 := mem_nonnegAntitoneCone_iff.mpr
    ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [x_sorted, hxstar_pos.le],
     fun i ↦ by fin_cases i <;> simp [x_sorted, hxstar_pos.le]⟩
  have hglob := isMinOn_scalarProxObj_of_eq_globalThreshold hψ₀ h2pos (rfl : c = c)
  have hx_sorted_min : IsMinOn (unsortedProxObj ψ lam 1 y) (nonnegAntitoneCone 3) x_sorted := by
    intro z hz; rw [mem_nonnegAntitoneCone_iff] at hz
    change unsortedProxObj ψ lam 1 y x_sorted ≤ unsortedProxObj ψ lam 1 y z
    have hunfold (w : EuclideanSpace ℝ (Fin 3)) : unsortedProxObj ψ lam 1 y w =
        scalarProxObj (lqKernel (1 / 2)) 2 c (w 0) + scalarProxObj (lqKernel (1 / 2)) 2 c (w 1) +
        ((1 / 2 : ℝ) * (w 2) ^ 2 + lqKernel (1 / 2) (w 2)) := by
      rw [unsortedProxObj_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, scalarProxObj_eq, ψ, lam, y]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    rw [hunfold x_sorted, hunfold z]
    have h0 : scalarProxObj (lqKernel (1 / 2)) 2 c xstar ≤
        scalarProxObj (lqKernel (1 / 2)) 2 c (z 0) := hglob.2.1 (hz.2 0)
    have h1 : scalarProxObj (lqKernel (1 / 2)) 2 c 0 ≤
        scalarProxObj (lqKernel (1 / 2)) 2 c (z 1) := hglob.1 (hz.2 1)
    have h2 : (1 / 2 : ℝ) * (0 : ℝ) ^ 2 + lqKernel (1 / 2) 0 ≤
        (1 / 2 : ℝ) * (z 2) ^ 2 + lqKernel (1 / 2) (z 2) := by
      rw [hψ₀.map_zero]; nlinarith [sq_nonneg (z 2), hψ₀.nonneg_of_nonneg (hz.2 2)]
    have hxs : x_sorted 0 = xstar ∧ x_sorted 1 = 0 ∧ x_sorted 2 = 0 := ⟨rfl, rfl, rfl⟩
    rw [hxs.1, hxs.2.1, hxs.2.2]; linarith
  have hx_sorted_prox : x_sorted ∈ proxMapReal (sortedPenalty ψ lam) 1 y :=
    ((Set.ext_iff.mp (proxMapReal_sortedPenalty_inter_cone one_pos hy_cone) x_sorted).mpr
      ⟨hx_sorted_cone, hx_sorted_min⟩).1
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have hy_swap : permVec σ y = y := by
    ext i; fin_cases i <;> simp [permVec_apply, σ, y, Equiv.swap_apply_of_ne_of_ne]
  have hx_swap : permVec σ⁻¹ x_sorted = x_unsorted := by
    ext i
    fin_cases i <;> simp [permVec_apply, σ, x_sorted, x_unsorted, Equiv.swap_apply_of_ne_of_ne]
  have hx_unsorted_prox : x_unsorted ∈ proxMapReal (sortedPenalty ψ lam) 1 y := by
    rw [proxMapReal_sortedPenalty_perm ψ lam 1 y σ, hy_swap]
    exact ⟨x_sorted, hx_sorted_prox, hx_swap⟩
  have hx_unsorted_not_cone : x_unsorted ∉ nonnegAntitoneCone 3 := by
    rw [mem_nonnegAntitoneCone_iff]; rintro ⟨hanti, _⟩
    have hle : xstar ≤ 0 := hanti (by decide : (0 : Fin 3) ≤ 1); linarith
  exact ⟨hψ₀.isSortedPenaltyKernel, hlam, hy_cone, hx_unsorted_prox, hx_unsorted_not_cone,
    fun heq ↦ hx_unsorted_not_cone (heq ▸ hx_unsorted_prox).1⟩

/-- On `ℝ^2` with sorted weights `lam = (2, 1)`, SLOPE penalty `Ψ = slopePenalty lam`, and smooth
convex datafit `g(x) = -x_0`, the origin `0` globally minimizes `g + Ψ` yet fails to minimize `g`
over `{x | Ψ(x) ≤ τ}` for every `τ > 0`. -/
theorem penalized_to_constrained_pos_tau_counterexample :
    let lam : Fin 2 → ℝ := ![2, 1]
    let Ψ : EuclideanSpace ℝ (Fin 2) → ℝ := slopePenalty lam
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -x 0
    IsSortedWeights lam ∧ ContDiff ℝ (⊤ : ℕ∞) g ∧ ConvexOn ℝ Set.univ g ∧
      IsMinOn (fun x ↦ g x + Ψ x) Set.univ 0 ∧ ¬ ∃ τ > 0, IsMinOn g {x | Ψ x ≤ τ} 0 := by
  let lam : Fin 2 → ℝ := ![2, 1]
  let Ψ : EuclideanSpace ℝ (Fin 2) → ℝ := slopePenalty lam
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -x 0
  have hlam : IsSortedWeights lam :=
    ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [lam],
     fun i ↦ by fin_cases i <;> simp [lam], ⟨0, 1, by simp [lam]⟩⟩
  have hcont : ContDiff ℝ (⊤ : ℕ∞) g :=
    ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap).contDiff.neg
  have hconv : ConvexOn ℝ Set.univ g := ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by
    simp only [g, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith⟩
  have hΨ0 : Ψ 0 = 0 := by
    change slopePenalty lam 0 = 0
    rw [slopePenalty_def, sortedAbs_eq_self_of_mem_cone (zero_mem_nonnegAntitoneCone 2)]; simp
  have hmin : IsMinOn (fun x ↦ g x + Ψ x) Set.univ 0 := fun x _ ↦ by
    change g 0 + Ψ 0 ≤ g x + Ψ x
    obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort (fun i : Fin 2 ↦ |x i|)
    have hx0_le : |x 0| ≤ sortedAbs x 0 :=
      (show |x 0| = sortedAbs x (σ⁻¹ 0) by rw [sortedAbs_def, hσ]; simp) ▸
        sortedAbs_antitone x (Fin.zero_le _)
    have hΨx : Ψ x = 2 * sortedAbs x 0 + sortedAbs x 1 := by
      change slopePenalty lam x = _
      simp only [slopePenalty_def, Fin.sum_univ_two, lam, Matrix.cons_val_zero,
        Matrix.cons_val_one, one_mul]
    rw [show g 0 = 0 by simp [g], hΨ0, show g x = -x 0 from rfl, hΨx]
    linarith [le_abs_self (x 0), sortedAbs_nonneg x 0, sortedAbs_nonneg x 1]
  refine ⟨hlam, hcont, hconv, hmin, ?_⟩
  rintro ⟨τ, hτ_pos, hτ_min⟩
  have hτ2 : 0 ≤ τ / 2 := by positivity
  let xε : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![τ / 2, 0]
  have hxε_cone : xε ∈ nonnegAntitoneCone 2 := mem_nonnegAntitoneCone_iff.mpr
    ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [xε],
     fun i ↦ by fin_cases i <;> simp [xε, hτ2]⟩
  have hxε_feas : xε ∈ {x | Ψ x ≤ τ} := by
    change slopePenalty lam xε ≤ τ
    rw [slopePenalty_def, sortedAbs_eq_self_of_mem_cone hxε_cone, Fin.sum_univ_two]
    simp only [lam, xε, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
  have hle : g 0 ≤ g xε := hτ_min hxε_feas
  simp only [g, PiLp.zero_apply, neg_zero, xε, Matrix.cons_val_zero] at hle; linarith

/-- At `y = localThreshold (lqKernel (1 / 2)) 1 > 0`, `0` is the unique local minimizer of
`scalarProxObj (lqKernel (1 / 2)) 1 y` on `[0, ∞)`. -/
theorem localMin_at_localThreshold_errata_counterexample :
    let ψ₀ := lqKernel (1 / 2)
    let y := localThreshold ψ₀ 1
    IsNonconvexScalarPenalty ψ₀ ∧ 0 < y ∧
      {z ∈ Set.Ici (0 : ℝ) | IsLocalMinOn (scalarProxObj ψ₀ 1 y) (Set.Ici 0) z} = {0} := by
  have hψ := isNonconvexScalarPenalty_lqKernel (q := 1 / 2) (by norm_num) (by norm_num)
  have hy_pos := localThreshold_pos hψ one_pos
  refine ⟨hψ, hy_pos, Set.ext fun z ↦ ?_⟩
  rw [Set.mem_ofPred_eq, isLocalMinOn_scalarProxObj_iff hψ one_pos, Set.mem_singleton_iff]
  simp

/-- For `logSumKernel 1` and `lam = 4`, at the upper boundary `y = 4 = lam * ψ₀'(0^+)` (where
`localThreshold (logSumKernel 1) 4 = 3 < 4`), `0` is not a local minimizer of `scalarProxObj` on
`[0, ∞)`. -/
theorem localMin_at_derivZeroLim_errata_counterexample :
    let ψ₀ := logSumKernel 1
    IsNonconvexScalarPenalty ψ₀ ∧ localThreshold ψ₀ 4 = 3 ∧
      ((4 : ℝ) : EReal) = ((4 : ℝ) : EReal) * derivZeroLim ψ₀ ∧
      ¬ IsLocalMinOn (scalarProxObj ψ₀ 4 4) (Set.Ici 0) 0 ∧
      {z ∈ Set.Ici (0 : ℝ) | IsLocalMinOn (scalarProxObj ψ₀ 4 4) (Set.Ici 0) z} =
        {posLocalMin ψ₀ 4 4} := by
  have hψ := isNonconvexScalarPenalty_logSumKernel one_pos
  have h4pos : (0 : ℝ) < 4 := by norm_num
  have htau : localThreshold (logSumKernel 1) 4 = 3 := by
    rw [localThreshold_logSumKernel one_pos h4pos, ite_eq_left (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hlim : ((4 : ℝ) : EReal) = ((4 : ℝ) : EReal) * derivZeroLim (logSumKernel 1) := by
    rw [derivZeroLim_logSumKernel one_pos, div_one, ← EReal.coe_mul]; norm_num
  have hnot0 : ¬ IsLocalMinOn (scalarProxObj (logSumKernel 1) 4 4) (Set.Ici 0) 0 := by
    rw [isLocalMinOn_zero_iff hψ h4pos, htau, ← hlim]; push Not; exact ⟨by norm_num, le_rfl⟩
  refine ⟨hψ, htau, hlim, hnot0, Set.ext fun z ↦ ?_⟩
  rw [Set.mem_ofPred_eq, isLocalMinOn_scalarProxObj_iff hψ h4pos, Set.mem_singleton_iff,
    htau, ← hlim]
  exact ⟨fun | Or.inl ⟨hle, _⟩ => by norm_num at hle
             | Or.inr (Or.inl ⟨_, hlt, _⟩) => absurd hlt (lt_irrefl _)
             | Or.inr (Or.inr ⟨_, _, hz⟩) => hz,
    fun h ↦ h ▸ Or.inr (Or.inr ⟨by norm_num, le_rfl, rfl⟩)⟩

/-- For `logSumKernel 1` (`ε = 1`) and `lam = 1 / 4 < ε^2`, `localThreshold` equals `1 / 4` whereas
`min (2 * Real.sqrt (1 / 4) - 1) ((1 / 4) / 1) = 0`; moreover, at `y = 1 / 8 > 0`, `0` remains the
unique local minimizer of `scalarProxObj` on `[0, ∞)`. -/
theorem logSum_localThreshold_min_errata_counterexample :
    localThreshold (logSumKernel 1) (1 / 4) = 1 / 4 ∧
      min (2 * Real.sqrt (1 / 4) - 1) ((1 / 4 : ℝ) / 1) = 0 ∧
      localThreshold (logSumKernel 1) (1 / 4) ≠
        min (2 * Real.sqrt (1 / 4) - 1) ((1 / 4 : ℝ) / 1) ∧
      {z ∈ Set.Ici (0 : ℝ) |
        IsLocalMinOn (scalarProxObj (logSumKernel 1) (1 / 4) (1 / 8)) (Set.Ici 0) z} = {0} := by
  have hψ := isNonconvexScalarPenalty_logSumKernel one_pos
  have hlam : (0 : ℝ) < 1 / 4 := by norm_num
  have htau : localThreshold (logSumKernel 1) (1 / 4) = 1 / 4 := by
    rw [localThreshold_logSumKernel one_pos hlam, ite_eq_right (by norm_num), div_one]
  have hmin_eq : min (2 * Real.sqrt (1 / 4) - 1) ((1 / 4 : ℝ) / 1) = 0 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  refine ⟨htau, hmin_eq, by rw [htau, hmin_eq]; norm_num, Set.ext fun z ↦ ?_⟩
  rw [Set.mem_ofPred_eq, isLocalMinOn_scalarProxObj_iff hψ hlam, Set.mem_singleton_iff, htau]
  exact ⟨fun | Or.inl ⟨_, hz⟩ => hz
             | Or.inr (Or.inl ⟨hgt, _⟩) => by norm_num at hgt
             | Or.inr (Or.inr ⟨hgt, _⟩) => by norm_num at hgt,
    fun h ↦ h ▸ Or.inl ⟨by norm_num, rfl⟩⟩

/-- Combined summary of the three scalar boundary counterexamples: uniqueness of `0` at
`y = localThreshold (lqKernel (1 / 2)) 1`, non-optimality of `0` at `y = 4` for `logSumKernel 1`
with `lam = 4`, and `localThreshold (logSumKernel 1) (1 / 4) ≠ min (2 * √(1 / 4) - 1) (1 / 4)`. -/
theorem scalar_variation_boundary_counterexamples :
    ({z ∈ Set.Ici (0 : ℝ) |
        IsLocalMinOn (scalarProxObj (lqKernel (1 / 2)) 1
          (localThreshold (lqKernel (1 / 2)) 1)) (Set.Ici 0) z} = {0}) ∧
      ¬ IsLocalMinOn (scalarProxObj (logSumKernel 1) 4 4) (Set.Ici 0) 0 ∧
      localThreshold (logSumKernel 1) (1 / 4) ≠
        min (2 * Real.sqrt (1 / 4) - 1) ((1 / 4 : ℝ) / 1) :=
  ⟨localMin_at_localThreshold_errata_counterexample.2.2,
    localMin_at_derivZeroLim_errata_counterexample.2.2.2.1,
    logSum_localThreshold_min_errata_counterexample.2.2.1⟩

end Counterexamples

end Papers.arxiv_2506_15315
