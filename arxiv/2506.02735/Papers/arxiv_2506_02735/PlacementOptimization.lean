module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Min Fu, Lipeng Zhu, and Rui Zhang, "Extremely Large-Scale Movable Antenna-Enabled Multiuser
Communications: Modeling and Optimization", arXiv:2506.02735 (v1, 2025-06-03),
https://arxiv.org/abs/2506.02735v1. Original paper copyright (c) 2025 Min Fu, Lipeng Zhu, and
Rui Zhang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Data.Finset.Card
public import Mathlib.Topology.Order.Compact
public import Papers.arxiv_2506_02735.ChannelMoments
import Mathlib.Data.Finset.Powerset

/-!
# Subarray Placement Optimization, Successive Replacement, and Performance Bounds

Sections III-B, IV, and V of Min Fu, Lipeng Zhu, and Rui Zhang (`arXiv:2506.02735v1`):
Problem (P1) and selection-vector reformulation (P2), single-subarray marginal rate, linear
surrogate, LP relaxation (P2.1) and top-$N$ extraction, Algorithm 1 via (P2.3.$t$) and (P2.2.$t$),
three-tier hotspot probabilities, Jensen interference-free rate bound, normalized channel
correlation, and a 2-user, 2-subarray, 3-candidate XL-MA non-vacuity witness.

## Main declarations
* `Papers.arxiv_2506_02735.p1Objective`, `Papers.arxiv_2506_02735.IsSelectionVec`,
  `Papers.arxiv_2506_02735.isSelectionVec_iff_exists_isPlacementMatrix`,
  `Papers.arxiv_2506_02735.p1_feasible_values_eq_p2_feasible_values`.
* `Papers.arxiv_2506_02735.singleSubarrayMRCRate`, `Papers.arxiv_2506_02735.lpFeasibleSet`,
  `Papers.arxiv_2506_02735.convex_lpFeasibleSet`, `Papers.arxiv_2506_02735.topNSelection`,
  `Papers.arxiv_2506_02735.isCompact_lpFeasibleSet`,
  `Papers.arxiv_2506_02735.exists_isMaxOn_lpFeasibleSet`.
* `Papers.arxiv_2506_02735.successiveReplacementStep`,
  `Papers.arxiv_2506_02735.successiveReplacementAlg`,
  `Papers.arxiv_2506_02735.successiveReplacementAlg_mono`,
  `Papers.arxiv_2506_02735.successiveReplacementAlg_terminates_in_N`,
  `Papers.arxiv_2506_02735.successiveReplacementAlg_evals_le`.
* `Papers.arxiv_2506_02735.hotspotGridProb`, `Papers.arxiv_2506_02735.normalizedChannelCorr`,
  `Papers.arxiv_2506_02735.sum_hotspotGridProb_eq_KBar`,
  `Papers.arxiv_2506_02735.interferenceFreeRateBound`,
  `Papers.arxiv_2506_02735.interferenceFreeExpectedRate`,
  `Papers.arxiv_2506_02735.interferenceFreeExpectedRate_le_interferenceFreeRateBound`,
  `Papers.arxiv_2506_02735.nonvacuity_two_user_xlma_system`.

## Source correspondence
* Section III-B & IV-A: `p1Objective`, `p1Objective_reindex_rows`, `card_subarrayCombinations`,
  `IsSelectionVec`, `isSelectionVec_iff_exists_isPlacementMatrix`,
  `p1_feasible_values_eq_p2_feasible_values`, `isGreatest_p1_iff_isGreatest_p2`.
* Section IV-B & IV-C:
  `singleSubarrayMRCRate`, `linearSurrogateRate`, `topNGridSet`, `losReachableTopGrids`,
  `lpFeasibleSet`, `convex_lpFeasibleSet`, `isCompact_lpFeasibleSet`,
  `exists_isMaxOn_lpFeasibleSet`, `lpFeasibleSet_nonempty_of_card_le`, `topNSelection`,
  `removeSubarrayVec`, `ReplacementState`, `successiveReplacementStep`, `successiveReplacementAlg`.
* Section V: `hotspotGridProb`,
  `hotspotGridProb_one_le_two`, `sum_hotspotGridProb_eq_KBar`, `interferenceFreeRateBound`,
  `interferenceFreeExpectedRate`, `interferenceFreeExpectedRate_le_interferenceFreeRateBound`,
  `normalizedChannelCorr`, `normalizedChannelCorr_mem_Icc`, `nonvacuity_two_user_xlma_system`.
-/

@[expose] public section

namespace Papers.arxiv_2506_02735

open scoped BigOperators Matrix

section ProblemFormulation
variable {K N N₀ : ℕ} (M : ℕ) (PBar ρ : Fin K → ℝ) (βBar fBar : Fin K → Fin N₀ → ℝ)
  (φBar gBar qBar : Fin K → Fin K → Fin N₀ → ℝ)

/-- Objective $\sum_{k=1}^K \rho_k \tilde{R}_k^{\mathrm{MR}}(\bm{\Phi})$ of Problem (P1). -/
noncomputable def p1Objective (Φ : Matrix (Fin N) (Fin N₀) ℝ) : ℝ :=
  approxWeightedSumRate M PBar ρ βBar fBar φBar gBar qBar (selectionVec Φ)

theorem p1Objective_def (Φ : Matrix (Fin N) (Fin N₀) ℝ) :
    p1Objective M PBar ρ βBar fBar φBar gBar qBar Φ =
      approxWeightedSumRate M PBar ρ βBar fBar φBar gBar qBar (selectionVec Φ) := rfl

/-- Permuting the rows of $\bm{\Phi}$ leaves $\bm{\chi} = \bm{\Phi}^{\sf T}\bm{1}_N$ invariant. -/
theorem selectionVec_reindex_rows (σ : Fin N ≃ Fin N) (Φ : Matrix (Fin N) (Fin N₀) ℝ) :
    selectionVec (Matrix.reindex σ (Equiv.refl (Fin N₀)) Φ) = selectionVec Φ := by
  ext n₀; simp only [selectionVec_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.refl_symm, Equiv.refl_apply]; exact Equiv.sum_comp σ.symm (fun n ↦ Φ n n₀)

/-- Row permutations preserve the binary placement matrix constraint `IsPlacementMatrix`. -/
theorem isPlacementMatrix_reindex_rows (σ : Fin N ≃ Fin N) (Φ : Matrix (Fin N) (Fin N₀) ℝ) :
    IsPlacementMatrix (Matrix.reindex σ (Equiv.refl (Fin N₀)) Φ) ↔ IsPlacementMatrix Φ := by
  simp only [isPlacementMatrix_iff, isBinaryMatrix_iff, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply]
  exact ⟨fun ⟨hb, hc, hr⟩ ↦ ⟨fun n n₀ ↦ by simpa using hb (σ n) n₀, fun n₀ ↦ by
      simpa only [Equiv.sum_comp σ.symm (fun n ↦ Φ n n₀)] using hc n₀, fun n ↦ by
      simpa using hr (σ n)⟩, fun ⟨hb, hc, hr⟩ ↦ ⟨fun i j ↦ hb (σ.symm i) j, fun n₀ ↦ by
      rw [Equiv.sum_comp σ.symm (fun n ↦ Φ n n₀)]; exact hc n₀, fun i ↦ hr (σ.symm i)⟩⟩

/-- The objective value of (P1) is invariant under arbitrary row permutations of $\bm{\Phi}$. -/
theorem p1Objective_reindex_rows (σ : Fin N ≃ Fin N) (Φ : Matrix (Fin N) (Fin N₀) ℝ) :
    p1Objective M PBar ρ βBar fBar φBar gBar qBar (Matrix.reindex σ (Equiv.refl (Fin N₀)) Φ) =
      p1Objective M PBar ρ βBar fBar φBar gBar qBar Φ := by
  rw [p1Objective_def, p1Objective_def, selectionVec_reindex_rows]

/-- Exhaustive search over $N$-element subsets of $N_0$ candidates has $\binom{N_0}{N}$ choices. -/
theorem card_subarrayCombinations (N₀ N : ℕ) :
    Fintype.card {s : Finset (Fin N₀) // s.card = N} = Nat.choose N₀ N := by
  rw [Fintype.card_subtype, show (Finset.univ.filter fun s : Finset (Fin N₀) ↦ s.card = N) =
    Finset.powersetCard N Finset.univ by ext s; simp [Finset.mem_powersetCard],
    Finset.card_powersetCard, Finset.card_fin]

/-- Feasibility predicate for Problem (P2): $\bm{\chi} \in \{0, 1\}^{N_0}$ and $\sum \chi = N$. -/
def IsSelectionVec (N : ℕ) (χ : Fin N₀ → ℝ) : Prop :=
  (∀ n₀ : Fin N₀, χ n₀ = 0 ∨ χ n₀ = 1) ∧ ∑ n₀ : Fin N₀, χ n₀ = (N : ℝ)

theorem isSelectionVec_def (N : ℕ) (χ : Fin N₀ → ℝ) : IsSelectionVec N χ =
    ((∀ n₀ : Fin N₀, χ n₀ = 0 ∨ χ n₀ = 1) ∧ ∑ n₀ : Fin N₀, χ n₀ = (N : ℝ)) := rfl

@[simp, grind =] theorem isSelectionVec_iff (N : ℕ) (χ : Fin N₀ → ℝ) : IsSelectionVec N χ ↔
    (∀ n₀ : Fin N₀, χ n₀ = 0 ∨ χ n₀ = 1) ∧ ∑ n₀ : Fin N₀, χ n₀ = (N : ℝ) := Iff.rfl

/-- Equivalence between binary selection vectors for (P2) and placement matrices for (P1). -/
theorem isSelectionVec_iff_exists_isPlacementMatrix (χ : Fin N₀ → ℝ) : IsSelectionVec N χ ↔
    ∃ Φ : Matrix (Fin N) (Fin N₀) ℝ, IsPlacementMatrix Φ ∧ selectionVec Φ = χ := by
  classical
  refine ⟨fun ⟨hbin, hsum⟩ ↦ ?_, fun ⟨Φ, hΦ, hsel⟩ ↦ hsel ▸
    ⟨selectionVec_mem_zero_one hΦ, sum_selectionVec_eq hΦ⟩⟩
  let S : Finset (Fin N₀) := Finset.univ.filter fun n₀ ↦ χ n₀ = 1
  have hcard : S.card = N := Nat.cast_injective (R := ℝ) (by
    rw [Finset.card_filter, Nat.cast_sum, ← hsum]
    exact Finset.sum_congr rfl fun n₀ _ ↦ by rcases hbin n₀ with h0 | h1 <;> simp [*])
  let e : S ≃ Fin N := Finset.equivFinOfCardEq hcard; let μ : Fin N → Fin N₀ := fun n ↦ (e.symm n).1
  refine ⟨placementMatrix ℝ μ, (isPlacementMatrix_placementMatrix_iff_injective μ).mpr
    (Subtype.val_injective.comp e.symm.injective), ?_⟩
  ext n₀; rw [selectionVec_apply]; by_cases hn₀ : n₀ ∈ S
  · rw [(Finset.mem_filter.mp hn₀).2, Finset.sum_eq_single (e ⟨n₀, hn₀⟩)]
    · simp [placementMatrix_apply, μ]
    · intro n _ hne; simp [placementMatrix_apply, show n₀ ≠ μ n from fun heq ↦
        hne (e.symm.injective (by rw [Equiv.symm_apply_apply]; exact Subtype.ext heq.symm))]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · rw [(hbin n₀).resolve_right fun h1 ↦ hn₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ n₀, h1⟩)]
    exact Finset.sum_eq_zero fun n _ ↦ by
      simp [placementMatrix_apply, show n₀ ≠ μ n from fun h ↦ hn₀ (h ▸ (e.symm n).2)]

/-- Achievable objective value sets over the feasible regions of (P1) and (P2) coincide. -/
theorem p1_feasible_values_eq_p2_feasible_values :
    {v : ℝ | ∃ Φ : Matrix (Fin N) (Fin N₀) ℝ, IsPlacementMatrix Φ ∧
        p1Objective M PBar ρ βBar fBar φBar gBar qBar Φ = v} =
      {v : ℝ | ∃ χ : Fin N₀ → ℝ, IsSelectionVec N χ ∧
        approxWeightedSumRate M PBar ρ βBar fBar φBar gBar qBar χ = v} := by
  ext v; simp only [Set.mem_ofPred_eq, p1Objective_def]
  refine ⟨fun ⟨Φ, hΦ, hv⟩ ↦ ⟨selectionVec Φ,
    (isSelectionVec_iff_exists_isPlacementMatrix _).mpr ⟨Φ, hΦ, rfl⟩, hv⟩, fun ⟨χ, hχ, hv⟩ ↦ ?_⟩
  rcases (isSelectionVec_iff_exists_isPlacementMatrix χ).mp hχ with ⟨Φ, hΦ, rfl⟩; exact ⟨Φ, hΦ, hv⟩

/-- Problems (P1) and (P2) attain the exact same global maximum objective value. -/
theorem isGreatest_p1_iff_isGreatest_p2 (v : ℝ) :
    IsGreatest {w : ℝ | ∃ Φ : Matrix (Fin N) (Fin N₀) ℝ, IsPlacementMatrix Φ ∧
        p1Objective M PBar ρ βBar fBar φBar gBar qBar Φ = w} v ↔
      IsGreatest {w : ℝ | ∃ χ : Fin N₀ → ℝ, IsSelectionVec N χ ∧
        approxWeightedSumRate M PBar ρ βBar fBar φBar gBar qBar χ = w} v := by
  rw [p1_feasible_values_eq_p2_feasible_values]

/-- Whenever $N \ge 2$, permuting two rows of any feasible placement matrix $\bm{\Phi}$ yields a
strictly distinct feasible placement matrix $\bm{\Phi}' \ne \bm{\Phi}$ with the exact same (P1)
objective value, proving non-uniqueness of optimal solutions to (P1) (`Section III-B`, line 554). -/
theorem p1_optimal_solution_not_unique (hN : 2 ≤ N) {Φ : Matrix (Fin N) (Fin N₀) ℝ}
    (hΦ : IsPlacementMatrix Φ) :
    ∃ Φ' : Matrix (Fin N) (Fin N₀) ℝ, Φ' ≠ Φ ∧ IsPlacementMatrix Φ' ∧
      p1Objective M PBar ρ βBar fBar φBar gBar qBar Φ' =
        p1Objective M PBar ρ βBar fBar φBar gBar qBar Φ := by
  let r₀ : Fin N := ⟨0, by omega⟩
  let r₁ : Fin N := ⟨1, by omega⟩
  have hr : r₀ ≠ r₁ := by simp [r₀, r₁, Fin.ext_iff]
  let σ : Fin N ≃ Fin N := Equiv.swap r₀ r₁
  refine ⟨Matrix.reindex σ (Equiv.refl (Fin N₀)) Φ, ?_,
    (isPlacementMatrix_reindex_rows σ Φ).mpr hΦ,
      p1Objective_reindex_rows M PBar ρ βBar fBar φBar gBar qBar σ Φ⟩
  intro heq
  rcases (isPlacementMatrix_iff_exists_injective Φ).mp hΦ with ⟨μ, hinj, rfl⟩
  have h1 : Matrix.reindex σ (Equiv.refl (Fin N₀)) (placementMatrix ℝ μ) r₀ (μ r₁) = 1 := by
    simp [Matrix.reindex_apply, σ, Equiv.swap_apply_left, placementMatrix_apply]
  have h2 : placementMatrix ℝ μ r₀ (μ r₁) = 0 := by
    simp [placementMatrix_apply, Ne.symm (hinj.ne hr)]
  have hentry : Matrix.reindex σ (Equiv.refl (Fin N₀)) (placementMatrix ℝ μ) r₀ (μ r₁) =
      placementMatrix ℝ μ r₀ (μ r₁) := by rw [heq]
  linarith

/-- Whenever $N \le N_0$, Problem (P2) attains a global maximum over its finite nonempty feasible
set. -/
theorem exists_isGreatest_p2 (hN : N ≤ N₀) :
    ∃ v : ℝ, IsGreatest {w : ℝ | ∃ χ : Fin N₀ → ℝ, IsSelectionVec N χ ∧
      approxWeightedSumRate M PBar ρ βBar fBar φBar gBar qBar χ = w} v := by
  classical
  let obj := approxWeightedSumRate M PBar ρ βBar fBar φBar gBar qBar
  let ind : Finset (Fin N₀) → (Fin N₀ → ℝ) := fun S n₀ ↦ if n₀ ∈ S then 1 else 0
  let comb := Finset.powersetCard N (Finset.univ : Finset (Fin N₀))
  have hcomb_ne : comb.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hcard := congrArg Finset.card hemp
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Finset.card_empty] at hcard
    exact absurd hcard (Nat.ne_of_gt (Nat.choose_pos hN))
  rcases Finset.exists_max_image comb (fun S ↦ obj (ind S)) hcomb_ne with ⟨S_star, hS_mem, hS_max⟩
  have hind_feas : ∀ S ∈ comb, IsSelectionVec N (ind S) := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    refine ⟨fun n₀ ↦ by dsimp [ind]; split_ifs <;> simp, ?_⟩
    simp [ind, hS.2]
  refine ⟨obj (ind S_star), ⟨ind S_star, hind_feas S_star hS_mem, rfl⟩, ?_⟩
  rintro w ⟨χ, hχ, rfl⟩
  let S : Finset (Fin N₀) := Finset.univ.filter fun n₀ ↦ χ n₀ = 1
  have hS_comb : S ∈ comb := by
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, Nat.cast_injective (R := ℝ) ?_⟩
    rw [Finset.card_filter, Nat.cast_sum, ← hχ.2]
    exact Finset.sum_congr rfl fun n₀ _ ↦ by rcases hχ.1 n₀ with h0 | h1 <;> simp [*]
  have hχ_eq : χ = ind S := by
    ext n₀; dsimp [ind, S]; split_ifs with h
    · exact (Finset.mem_filter.mp h).2
    · exact (hχ.1 n₀).resolve_right fun h1 ↦ h (Finset.mem_filter.mpr ⟨Finset.mem_univ n₀, h1⟩)
  rw [hχ_eq]
  exact hS_max S hS_comb

/-- Whenever $N \le N_0$, Problem (P1) attains a global maximum over its finite nonempty feasible
set. -/
theorem exists_isGreatest_p1 (hN : N ≤ N₀) :
    ∃ v : ℝ, IsGreatest {w : ℝ | ∃ Φ : Matrix (Fin N) (Fin N₀) ℝ, IsPlacementMatrix Φ ∧
      p1Objective M PBar ρ βBar fBar φBar gBar qBar Φ = w} v := by
  rcases exists_isGreatest_p2 M PBar ρ βBar fBar φBar gBar qBar hN with ⟨v, hv⟩
  exact ⟨v, (isGreatest_p1_iff_isGreatest_p2 M PBar ρ βBar fBar φBar gBar qBar v).mpr hv⟩

end ProblemFormulation

section InitializationAndLP
variable {K N₀ : ℕ} (M : ℕ) (PBar ρ : Fin K → ℝ) (βBar fBar : Fin K → Fin N₀ → ℝ)
  (φBar gBar qBar : Fin K → Fin K → Fin N₀ → ℝ)

/-- Single-subarray marginal rate $\tilde{R}_k^{\mathrm{MR}}(\bm{e}_{\tilde{n}})$. -/
noncomputable def singleSubarrayMRCRate (k : Fin K) (n₀ : Fin N₀) : ℝ :=
  Real.logb 2 (1 + (PBar k * (M : ℝ) * βBar k n₀ * ((M : ℝ) + fBar k n₀)) /
    ((∑ i ∈ Finset.univ.erase k,
        PBar i * ρ i * βBar i n₀ * (φBar k i n₀ * gBar k i n₀ + qBar k i n₀)) + (M : ℝ)))

theorem singleSubarrayMRCRate_def (k : Fin K) (n₀ : Fin N₀) :
    singleSubarrayMRCRate M PBar ρ βBar fBar φBar gBar qBar k n₀ =
      Real.logb 2 (1 + (PBar k * (M : ℝ) * βBar k n₀ * ((M : ℝ) + fBar k n₀)) / ((∑ i ∈
        Finset.univ.erase k, PBar i * ρ i * βBar i n₀ * (φBar k i n₀ * gBar k i n₀ + qBar k i n₀)) +
          (M : ℝ))) := rfl

/-- Evaluating $\tilde{R}_k^{\mathrm{MR}}$ at $\bm{e}_{\tilde{n}}$ gives `singleSubarrayMRCRate`. -/
theorem approxMRCRate_single_eq_singleSubarrayMRCRate [DecidableEq (Fin N₀)] (k : Fin K)
    (n₀ : Fin N₀) : approxMRCRate M PBar ρ βBar fBar φBar gBar qBar (Pi.single n₀ (1 : ℝ)) k =
      singleSubarrayMRCRate M PBar ρ βBar fBar φBar gBar qBar k n₀ := by
  rw [approxMRCRate_def, singleSubarrayMRCRate_def, approxMRCSINR_def]; congr 2
  have h1 : ∑ m : Fin N₀, (Pi.single n₀ (1 : ℝ) : Fin N₀ → ℝ) m * βBar k m = βBar k n₀ := by
    simp [Pi.single_apply]
  have h2 : ∑ m : Fin N₀, (Pi.single n₀ (1 : ℝ) : Fin N₀ → ℝ) m * (βBar k m ^ 2 * fBar k m) =
      βBar k n₀ ^ 2 * fBar k n₀ := by simp [Pi.single_apply]
  have h3 : (∑ m : Fin N₀, (Pi.single n₀ (1 : ℝ) : Fin N₀ → ℝ) m * ((∑ i ∈ Finset.univ.erase k,
        PBar i * ρ i * βBar k m * βBar i m * (φBar k i m * gBar k i m + qBar k i m)) +
          (M : ℝ) * βBar k m)) = ((∑ i ∈ Finset.univ.erase k, PBar i * ρ i * βBar i n₀ *
            (φBar k i n₀ * gBar k i n₀ + qBar k i n₀)) + (M : ℝ)) * βBar k n₀ := by
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, add_mul, Finset.sum_mul]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1, h2, h3, show PBar k * ((M : ℝ) ^ 2 * βBar k n₀ ^ 2 + (M : ℝ) * (βBar k n₀ ^ 2 *
    fBar k n₀)) = (PBar k * (M : ℝ) * βBar k n₀ * ((M : ℝ) + fBar k n₀)) * βBar k n₀ by ring]
  by_cases hβ : βBar k n₀ = 0 <;> simp [hβ, mul_div_mul_right]

/-- Linear surrogate $\hat{R}_k(\bm{\chi}) = \sum \chi_{\tilde{n}} \tilde{R}_k^{\mathrm{MR}}$. -/
noncomputable def linearSurrogateRate (χ : Fin N₀ → ℝ) (k : Fin K) : ℝ :=
  ∑ n₀ : Fin N₀, χ n₀ * singleSubarrayMRCRate M PBar ρ βBar fBar φBar gBar qBar k n₀

theorem linearSurrogateRate_def (χ : Fin N₀ → ℝ) (k : Fin K) :
    linearSurrogateRate M PBar ρ βBar fBar φBar gBar qBar χ k =
      ∑ n₀ : Fin N₀, χ n₀ * singleSubarrayMRCRate M PBar ρ βBar fBar φBar gBar qBar k n₀ := rfl

/-- Additivity of the linear surrogate $\hat{R}_k(\bm{\chi})$ in $\bm{\chi}$. -/
theorem linearSurrogateRate_add (χ₁ χ₂ : Fin N₀ → ℝ) (k : Fin K) :
    linearSurrogateRate M PBar ρ βBar fBar φBar gBar qBar (χ₁ + χ₂) k =
      linearSurrogateRate M PBar ρ βBar fBar φBar gBar qBar χ₁ k +
        linearSurrogateRate M PBar ρ βBar fBar φBar gBar qBar χ₂ k := by
  simp only [linearSurrogateRate_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of the linear surrogate $\hat{R}_k(\bm{\chi})$ in $\bm{\chi}$. -/
theorem linearSurrogateRate_smul (c : ℝ) (χ : Fin N₀ → ℝ) (k : Fin K) :
    linearSurrogateRate M PBar ρ βBar fBar φBar gBar qBar (c • χ) k =
      c * linearSurrogateRate M PBar ρ βBar fBar φBar gBar qBar χ k := by
  simp only [linearSurrogateRate_def, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Weighted linear surrogate objective $\sum_{k=1}^K \rho_k \hat{R}_k(\bm{\chi})$ of (P2.1). -/
noncomputable def linearSurrogateWeightedSum (χ : Fin N₀ → ℝ) : ℝ :=
  ∑ k : Fin K, ρ k * linearSurrogateRate M PBar ρ βBar fBar φBar gBar qBar χ k

theorem linearSurrogateWeightedSum_def (χ : Fin N₀ → ℝ) :
    linearSurrogateWeightedSum M PBar ρ βBar fBar φBar gBar qBar χ =
      ∑ k : Fin K, ρ k * linearSurrogateRate M PBar ρ βBar fBar φBar gBar qBar χ k := rfl

/-- The weighted linear surrogate objective of (P2.1) is continuous in $\bm{\chi}$. -/
theorem continuous_linearSurrogateWeightedSum :
    Continuous (linearSurrogateWeightedSum M PBar ρ βBar fBar φBar gBar qBar) := by
  unfold linearSurrogateWeightedSum linearSurrogateRate; fun_prop

/-- Inductive greedy extraction of `m` elements of maximum weight `w` from a finite type `α`. -/
noncomputable def greedyTopMap {α : Type*} [Fintype α] [DecidableEq α] (w : α → ℝ) :
    (m : ℕ) → m ≤ Fintype.card α →
      {μ : Fin m → α // Function.Injective μ ∧ Antitone (fun j ↦ w (μ j)) ∧
        ∀ j : Fin m, ∀ a ∉ Finset.univ.image μ, w a ≤ w (μ j)}
  | 0, _ => ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | m + 1, hm => by
    rcases greedyTopMap w m (Nat.le_of_succ_le hm) with ⟨μ', hinj', hant', hdom'⟩
    let S' : Finset α := Finset.univ.image μ'
    have hrem : (Finset.univ \ S').Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Finset.card_image_of_injective _ hinj', Finset.card_fin]; omega
    let aStar := Classical.choose (Finset.exists_max_image (Finset.univ \ S') w hrem)
    have haSpec := Classical.choose_spec (Finset.exists_max_image (Finset.univ \ S') w hrem)
    have haNot : aStar ∉ S' := (Finset.mem_sdiff.mp haSpec.1).2
    let μ : Fin (m + 1) → α := Fin.snoc μ' aStar
    have hinj : Function.Injective μ := by
      intro i j hij; induction i using Fin.lastCases <;> induction j using Fin.lastCases
      · rfl
      · simp only [μ, Fin.snoc_last, Fin.snoc_castSucc] at hij
        exact False.elim (haNot (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, hij.symm⟩))
      · simp only [μ, Fin.snoc_castSucc, Fin.snoc_last] at hij
        exact False.elim (haNot (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, hij⟩))
      · simp only [μ, Fin.snoc_castSucc] at hij; exact congrArg Fin.castSucc (hinj' hij)
    have hant : Antitone (fun j ↦ w (μ j)) := by
      intro i j hij; induction j using Fin.lastCases with
      | last =>
        induction i using Fin.lastCases with
        | last => exact le_rfl
        | cast i' => simp only [μ, Fin.snoc_last, Fin.snoc_castSucc]; exact hdom' i' aStar haNot
      | cast j' =>
        let i' : Fin m := ⟨i, Nat.lt_of_le_of_lt hij j'.isLt⟩
        rw [show i = i'.castSucc from Fin.ext rfl] at hij ⊢; simp only [μ, Fin.snoc_castSucc]
        exact hant' (Fin.castSucc_le_castSucc_iff.mp hij)
    refine ⟨μ, hinj, hant, fun j a ha ↦ le_trans ?_ (hant (Fin.le_last j))⟩
    have haNotS' : a ∉ S' := fun haS' ↦ by
      rcases Finset.mem_image.mp haS' with ⟨i', _, rfl⟩
      exact ha (Finset.mem_image.mpr ⟨i'.castSucc, Finset.mem_univ _, by simp [μ]⟩)
    simp only [μ, Fin.snoc_last]; dsimp only [aStar]
    exact haSpec.2 a (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, haNotS'⟩)

/-- Top-$N$ index extraction sorting the $N$ largest entries. -/
noncomputable def topNSelection (N : ℕ) (hN : N ≤ N₀) (χ : Fin N₀ → ℝ) : Fin N → Fin N₀ :=
  (greedyTopMap χ N (by simpa using hN)).1

/-- The top-$N$ index mapping $\mu$ extracted from $\bm{\chi}^*$ is injective. -/
theorem topNSelection_injective (N : ℕ) (hN : N ≤ N₀) (χ : Fin N₀ → ℝ) :
    Function.Injective (topNSelection N hN χ) := (greedyTopMap χ N (by simpa using hN)).2.1

/-- Selected entries $[\bm{\chi}^*]_{\mu(0)} \ge \cdots \ge [\bm{\chi}^*]_{\mu(N-1)}$ are sorted. -/
theorem topNSelection_antitone (N : ℕ) (hN : N ≤ N₀) (χ : Fin N₀ → ℝ) :
    Antitone (fun j ↦ χ (topNSelection N hN χ j)) := (greedyTopMap χ N (by simpa using hN)).2.2.1

/-- Every selected candidate dominates all unselected candidates in $\bm{\chi}^*$. -/
theorem topNSelection_dominates (N : ℕ) (hN : N ≤ N₀) (χ : Fin N₀ → ℝ) (j : Fin N) {n₀ : Fin N₀}
    (hn₀ : n₀ ∉ Finset.univ.image (topNSelection N hN χ)) : χ n₀ ≤ χ (topNSelection N hN χ j) :=
  (greedyTopMap χ N (by simpa using hN)).2.2.2 j n₀ hn₀

/-- The binary placement matrix generated by `topNSelection N hN χ` is feasible for (P1). -/
theorem isPlacementMatrix_topNSelection (N : ℕ) (hN : N ≤ N₀) (χ : Fin N₀ → ℝ) :
    IsPlacementMatrix (placementMatrix ℝ (topNSelection N hN χ)) :=
  (isPlacementMatrix_placementMatrix_iff_injective _).mpr (topNSelection_injective N hN χ)

/-- Specification of a top-$N$ positive-density grid subset $\mathcal{K}_N$. -/
def IsTopNGridSet (N : ℕ) (ρ : Fin K → ℝ) (KN : Finset (Fin K)) : Prop :=
  (∀ k ∈ KN, 0 < ρ k) ∧ KN.card = min N (Finset.univ.filter fun k : Fin K ↦ 0 < ρ k).card ∧
    ∀ k ∈ KN, ∀ i ∉ KN, ρ i ≤ ρ k

/-- Canonical construction of the top-$N$ positive-density grid set $\mathcal{K}_N$. -/
noncomputable def topNGridSet (N : ℕ) (ρ : Fin K → ℝ) : Finset (Fin K) :=
  let posFinset := Finset.univ.filter fun k : Fin K ↦ 0 < ρ k
  Finset.univ.image fun j ↦ ((greedyTopMap (fun x : {k : Fin K // k ∈ posFinset} ↦ ρ x.1)
    (min N posFinset.card) (by rw [Fintype.card_coe]; exact Nat.min_le_right N _)).1 j).1

/-- `topNGridSet N ρ` satisfies `IsTopNGridSet N ρ`. -/
theorem isTopNGridSet_topNGridSet (N : ℕ) (ρ : Fin K → ℝ) :
    IsTopNGridSet N ρ (topNGridSet N ρ) := by
  dsimp only [topNGridSet, IsTopNGridSet]
  set posFinset := Finset.univ.filter fun k : Fin K ↦ 0 < ρ k
  have hm : min N posFinset.card ≤ Fintype.card {k : Fin K // k ∈ posFinset} := by
    rw [Fintype.card_coe]; exact Nat.min_le_right N posFinset.card
  rcases greedyTopMap (fun x : {k : Fin K // k ∈ posFinset} ↦ ρ x.1) _ hm with ⟨μ, hinj, _, hdom⟩
  have hinjVal : Function.Injective (fun j ↦ (μ j).1) := Subtype.val_injective.comp hinj
  refine ⟨fun k hk ↦ ?_, by dsimp only; rw [Finset.card_image_of_injective _ hinjVal,
    Finset.card_fin], fun k hk i hi ↦ ?_⟩
  · rcases Finset.mem_image.mp hk with ⟨j, _, rfl⟩; exact (Finset.mem_filter.mp (μ j).2).2
  · rcases Finset.mem_image.mp hk with ⟨j, _, rfl⟩; by_cases hipos : 0 < ρ i
    · refine hdom j ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hipos⟩⟩ fun hmem ↦ ?_
      rcases Finset.mem_image.mp hmem with ⟨j', _, hj'⟩
      exact hi (Finset.mem_image.mpr ⟨j', Finset.mem_univ _, congrArg Subtype.val hj'⟩)
    · push Not at hipos; exact le_trans hipos (le_of_lt (Finset.mem_filter.mp (μ j).2).2)

/-- When the number of active grids (`0 < ρ k`) is strictly less than $N$, `topNGridSet N ρ`
coincides with `{k | 0 < ρ k}` (`MA_Placement.tex`, line 618). -/
theorem topNGridSet_eq_filter_pos_of_card_lt (N : ℕ) (ρ : Fin K → ℝ)
    (hlt : (Finset.univ.filter fun k : Fin K ↦ 0 < ρ k).card < N) :
    topNGridSet N ρ = Finset.univ.filter fun k : Fin K ↦ 0 < ρ k := by
  rcases isTopNGridSet_topNGridSet N ρ with ⟨hpos, hcard, _⟩
  rw [Nat.min_eq_right (le_of_lt hlt)] at hcard
  exact Finset.eq_of_subset_of_card_le
    (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ k, hpos k hk⟩)
    (le_of_eq hcard.symm)

/-- Set $\hat{\mathcal{K}}$ of top-$N$ grids reachable via at least one LoS link. -/
noncomputable def losReachableTopGrids (ξLoS : Fin K → Fin N₀ → ℝ) (KN : Finset (Fin K)) :
    Finset (Fin K) := KN.filter fun k ↦ 1 ≤ ∑ n₀ : Fin N₀, ξLoS k n₀

theorem losReachableTopGrids_def (ξLoS : Fin K → Fin N₀ → ℝ) (KN : Finset (Fin K)) :
    losReachableTopGrids ξLoS KN = KN.filter fun k ↦ 1 ≤ ∑ n₀ : Fin N₀, ξLoS k n₀ := rfl

@[simp, grind =] theorem mem_losReachableTopGrids_iff (ξLoS : Fin K → Fin N₀ → ℝ)
    (KN : Finset (Fin K)) (k : Fin K) :
    k ∈ losReachableTopGrids ξLoS KN ↔ k ∈ KN ∧ 1 ≤ ∑ n₀ : Fin N₀, ξLoS k n₀ := Finset.mem_filter

/-- Feasible region of the continuous LP relaxation (P2.1). -/
def lpFeasibleSet (N : ℕ) (ξLoS : Fin K → Fin N₀ → ℝ) (KHat : Finset (Fin K)) : Set (Fin N₀ → ℝ) :=
  {χ | (∀ k ∈ KHat, 1 ≤ ∑ n₀ : Fin N₀, χ n₀ * ξLoS k n₀) ∧
       (∑ n₀ : Fin N₀, χ n₀ = (N : ℝ)) ∧ (∀ n₀ : Fin N₀, 0 ≤ χ n₀ ∧ χ n₀ ≤ 1)}

theorem lpFeasibleSet_def (N : ℕ) (ξLoS : Fin K → Fin N₀ → ℝ) (KHat : Finset (Fin K)) :
    lpFeasibleSet N ξLoS KHat = {χ | (∀ k ∈ KHat, 1 ≤ ∑ n₀ : Fin N₀, χ n₀ * ξLoS k n₀) ∧
      (∑ n₀ : Fin N₀, χ n₀ = (N : ℝ)) ∧ (∀ n₀ : Fin N₀, 0 ≤ χ n₀ ∧ χ n₀ ≤ 1)} := rfl

/-- The feasible set of Problem (P2.1) is convex over $\mathbb{R}$. -/
theorem convex_lpFeasibleSet (N : ℕ) (ξLoS : Fin K → Fin N₀ → ℝ) (KHat : Finset (Fin K)) :
    Convex ℝ (lpFeasibleSet N ξLoS KHat) := by
  rintro χ₁ ⟨hlos₁, hsum₁, hbox₁⟩ χ₂ ⟨hlos₂, hsum₂, hbox₂⟩ a b ha hb hab
  refine ⟨fun k hk ↦ ?_, ?_, fun n₀ ↦ ?_⟩
  · have hlin : ∑ n₀ : Fin N₀, (a * χ₁ n₀ + b * χ₂ n₀) * ξLoS k n₀ =
        a * ∑ n₀ : Fin N₀, χ₁ n₀ * ξLoS k n₀ + b * ∑ n₀ : Fin N₀, χ₂ n₀ * ξLoS k n₀ := by
      simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hlin]; nlinarith [hlos₁ k hk, hlos₂ k hk]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hsum₁, hsum₂]; nlinarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith [(hbox₁ n₀).1, (hbox₂ n₀).1], by nlinarith [(hbox₁ n₀).2, (hbox₂ n₀).2]⟩

/-- The feasible set of Problem (P2.1) is compact in $\mathbb{R}^{N_0}$. -/
theorem isCompact_lpFeasibleSet (N : ℕ) (ξLoS : Fin K → Fin N₀ → ℝ) (KHat : Finset (Fin K)) :
    IsCompact (lpFeasibleSet N ξLoS KHat) := by
  have hbox : IsCompact {χ : Fin N₀ → ℝ | ∀ n₀ : Fin N₀, 0 ≤ χ n₀ ∧ χ n₀ ≤ 1} := by
    simpa [Set.pi, Set.mem_Icc] using isCompact_univ_pi fun _ : Fin N₀ ↦ isCompact_Icc
  have hclosed1 : IsClosed {χ : Fin N₀ → ℝ | ∀ k ∈ KHat, 1 ≤ ∑ n₀ : Fin N₀, χ n₀ * ξLoS k n₀} := by
    have heq : {χ : Fin N₀ → ℝ | ∀ k ∈ KHat, 1 ≤ ∑ n₀ : Fin N₀, χ n₀ * ξLoS k n₀} =
        ⋂ k ∈ KHat, {χ : Fin N₀ → ℝ | 1 ≤ ∑ n₀ : Fin N₀, χ n₀ * ξLoS k n₀} := by ext χ; simp
    rw [heq]; exact isClosed_biInter fun k _ ↦ isClosed_le continuous_const (by fun_prop)
  have heq : lpFeasibleSet N ξLoS KHat = {χ : Fin N₀ → ℝ | ∀ n₀ : Fin N₀, 0 ≤ χ n₀ ∧ χ n₀ ≤ 1} ∩
      ({χ : Fin N₀ → ℝ | ∀ k ∈ KHat, 1 ≤ ∑ n₀ : Fin N₀, χ n₀ * ξLoS k n₀} ∩
        {χ : Fin N₀ → ℝ | ∑ n₀ : Fin N₀, χ n₀ = (N : ℝ)}) := by
    ext χ; simp only [lpFeasibleSet_def, Set.mem_ofPred_eq, Set.mem_inter_iff]; tauto
  rw [heq]; exact hbox.inter_right (hclosed1.inter (isClosed_eq (by fun_prop) continuous_const))

/-- Whenever `lpFeasibleSet` is nonempty, (P2.1) attains a global maximizer $\bm{\chi}^*$. -/
theorem exists_isMaxOn_lpFeasibleSet (N : ℕ) (ξLoS : Fin K → Fin N₀ → ℝ) (KHat : Finset (Fin K))
    (hne : (lpFeasibleSet N ξLoS KHat).Nonempty) : ∃ χStar ∈ lpFeasibleSet N ξLoS KHat,
      IsMaxOn (linearSurrogateWeightedSum M PBar ρ βBar fBar φBar gBar qBar)
        (lpFeasibleSet N ξLoS KHat) χStar :=
  (isCompact_lpFeasibleSet N ξLoS KHat).exists_isMaxOn hne
    (continuous_linearSurrogateWeightedSum M PBar ρ βBar fBar φBar gBar qBar).continuousOn

/-- Constructive feasibility of (P2.1) when $|\hat{\mathcal{K}}| \le N \le N_0$ and each grid in
$\hat{\mathcal{K}}$ has non-negative LoS indicators with at least one LoS candidate. -/
theorem lpFeasibleSet_nonempty_of_card_le (N : ℕ) (ξLoS : Fin K → Fin N₀ → ℝ)
    (KHat : Finset (Fin K)) (hKHat : KHat.card ≤ N) (hN : N ≤ N₀)
    (hnonneg : ∀ k ∈ KHat, ∀ n₀ : Fin N₀, 0 ≤ ξLoS k n₀)
    (hreach : ∀ k ∈ KHat, ∃ n₀ : Fin N₀, 1 ≤ ξLoS k n₀) :
    (lpFeasibleSet N ξLoS KHat).Nonempty := by
  classical
  have hN_univ : N ≤ (Finset.univ : Finset (Fin N₀)).card := by simpa using hN
  let S₀ : Finset (Fin N₀) := KHat.attach.image fun k ↦ Classical.choose (hreach k.1 k.2)
  have hS₀ : S₀.card ≤ N := le_trans Finset.card_image_le (by simpa using hKHat)
  rcases Finset.exists_superset_card_eq hS₀ hN_univ with ⟨S, hS₀S, hScard⟩
  let χ : Fin N₀ → ℝ := fun n₀ ↦ if n₀ ∈ S then 1 else 0
  refine ⟨χ, fun k hk ↦ ?_, by simp only [χ, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one, hScard],
    fun n₀ ↦ by dsimp [χ]; split_ifs <;> norm_num⟩
  let w := Classical.choose (hreach k hk)
  have hwS : w ∈ S := hS₀S (Finset.mem_image_of_mem
    (fun x : {x // x ∈ KHat} ↦ Classical.choose (hreach x.1 x.2)) (Finset.mem_attach _ ⟨k, hk⟩))
  have hterm : 1 ≤ χ w * ξLoS k w := by
    rw [show χ w = 1 from ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hwS), one_mul]
    exact Classical.choose_spec (hreach k hk)
  exact le_trans hterm (Finset.single_le_sum (f := fun n₀ ↦ χ n₀ * ξLoS k n₀)
    (fun n₀ _ ↦ mul_nonneg (by dsimp [χ]; split_ifs <;> norm_num) (hnonneg k hk n₀))
    (Finset.mem_univ w))

/-- When $N \le N_0$ and all LoS indicators $\xi_{\mathrm{LoS}}$ are binary $\{0, 1\}$,
`lpFeasibleSet N ξLoS (losReachableTopGrids ξLoS (topNGridSet N ρ))` is constructively nonempty. -/
theorem lpFeasibleSet_nonempty_of_binary_los (N : ℕ) (ρ : Fin K → ℝ)
    (ξLoS : Fin K → Fin N₀ → ℝ) (hN : N ≤ N₀)
    (hξ : ∀ k n₀, ξLoS k n₀ = 0 ∨ ξLoS k n₀ = 1) :
    (lpFeasibleSet N ξLoS (losReachableTopGrids ξLoS (topNGridSet N ρ))).Nonempty := by
  refine lpFeasibleSet_nonempty_of_card_le N ξLoS _ ?_ hN ?_ ?_
  · exact le_trans (Finset.card_filter_le _ _)
      (le_trans (le_of_eq (isTopNGridSet_topNGridSet N ρ).2.1) (Nat.min_le_left _ _))
  · intro k _ n₀
    rcases hξ k n₀ with h0 | h1 <;> linarith
  · intro k hk
    have hsum : 1 ≤ ∑ n₀ : Fin N₀, ξLoS k n₀ := (mem_losReachableTopGrids_iff ξLoS _ k).mp hk |>.2
    by_contra! hlt
    have hzero : ∀ n₀ : Fin N₀, ξLoS k n₀ = 0 := fun n₀ ↦
      (hξ k n₀).resolve_right fun h1 ↦ absurd (h1 ▸ hlt n₀) (lt_irrefl 1)
    have hsum0 : ∑ n₀ : Fin N₀, ξLoS k n₀ = 0 := Finset.sum_eq_zero fun n₀ _ ↦ hzero n₀
    linarith

end InitializationAndLP

section SuccessiveReplacement
variable {K N N₀ : ℕ} (M : ℕ) (PBar ρ : Fin K → ℝ) (βBar fBar : Fin K → Fin N₀ → ℝ)
  (φBar gBar qBar : Fin K → Fin K → Fin N₀ → ℝ)

/-- Selection vector with subarray $n$ temporarily removed. -/
def removeSubarrayVec (μ : Fin N → Fin N₀) (n : Fin N) : Fin N₀ → ℝ :=
  Function.update (selectionVec (placementMatrix ℝ μ)) (μ n) 0

theorem removeSubarrayVec_def (μ : Fin N → Fin N₀) (n : Fin N) :
    removeSubarrayVec μ n = Function.update (selectionVec (placementMatrix ℝ μ)) (μ n) 0 := rfl

/-- Feasibility predicate for subproblem `(P2.3.t)`: `n ∉ replaced` and
`χ` agrees with `selectionVec (placementMatrix ℝ μ)` outside `μ n` while setting `χ (μ n) = 0`. -/
def IsFeasibleP23 (μ : Fin N → Fin N₀) (replaced : Finset (Fin N)) (n : Fin N)
    (χ : Fin N₀ → ℝ) : Prop :=
  n ∉ replaced ∧ (∀ n₀ ≠ μ n, χ n₀ = selectionVec (placementMatrix ℝ μ) n₀) ∧ χ (μ n) = 0

@[simp, grind =] theorem isFeasibleP23_iff (μ : Fin N → Fin N₀) (replaced : Finset (Fin N))
    (n : Fin N) (χ : Fin N₀ → ℝ) :
    IsFeasibleP23 μ replaced n χ ↔
      n ∉ replaced ∧ (∀ n₀ ≠ μ n, χ n₀ = selectionVec (placementMatrix ℝ μ) n₀) ∧
        χ (μ n) = 0 := Iff.rfl

/-- `removeSubarrayVec μ n` is the unique feasible selection vector for `(P2.3.t)` at index `n`. -/
theorem isFeasibleP23_iff_eq_removeSubarrayVec (μ : Fin N → Fin N₀) (replaced : Finset (Fin N))
    (n : Fin N) (χ : Fin N₀ → ℝ) :
    IsFeasibleP23 μ replaced n χ ↔ n ∉ replaced ∧ χ = removeSubarrayVec μ n := by
  rw [isFeasibleP23_iff, removeSubarrayVec_def, funext_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hout, hat⟩ n₀ ↦ ?_, fun h ↦
    ⟨fun n₀ hne ↦ by simpa [Function.update_apply, hne] using h n₀, by
      simpa [Function.update_apply] using h (μ n)⟩⟩
  by_cases h : n₀ = μ n
  · subst h; simp [hat]
  · simp [h, hout n₀ h]

/-- Feasibility predicate for subproblem `(P2.2.t)`: `n₀New` is unselected
(`n₀New ∉ Finset.univ.image μ`) and `χ` selects `(Finset.univ.image μ \ {μ nt}) ∪ {n₀New}`. -/
def IsFeasibleP22 (μ : Fin N → Fin N₀) (nt : Fin N) (n₀New : Fin N₀) (χ : Fin N₀ → ℝ) : Prop :=
  n₀New ∉ Finset.univ.image μ ∧
    (∀ n₀ ∈ (Finset.univ.image μ).erase (μ nt) ∪ {n₀New}, χ n₀ = 1) ∧
    (∀ n₀ ∉ (Finset.univ.image μ).erase (μ nt) ∪ {n₀New}, χ n₀ = 0)

@[simp, grind =] theorem isFeasibleP22_iff (μ : Fin N → Fin N₀) (nt : Fin N) (n₀New : Fin N₀)
    (χ : Fin N₀ → ℝ) :
    IsFeasibleP22 μ nt n₀New χ ↔
      n₀New ∉ Finset.univ.image μ ∧
      (∀ n₀ ∈ (Finset.univ.image μ).erase (μ nt) ∪ {n₀New}, χ n₀ = 1) ∧
      (∀ n₀ ∉ (Finset.univ.image μ).erase (μ nt) ∪ {n₀New}, χ n₀ = 0) := Iff.rfl

/-- Updating `μ` at `nt` to an unselected `n₀New` produces the exact feasible vector for
`(P2.2.t)`. -/
theorem isFeasibleP22_iff_eq_update {μ : Fin N → Fin N₀} (hinj : Function.Injective μ)
    (nt : Fin N) (n₀New : Fin N₀) (χ : Fin N₀ → ℝ) :
    IsFeasibleP22 μ nt n₀New χ ↔
      n₀New ∉ Finset.univ.image μ ∧
        χ = selectionVec (placementMatrix ℝ (Function.update μ nt n₀New)) := by
  classical
  rw [isFeasibleP22_iff, funext_iff]
  refine and_congr_right fun hn₀New ↦ ?_
  have hinj' : Function.Injective (Function.update μ nt n₀New) := by
    intro a b hab
    by_cases ha : a = nt <;> by_cases hb : b = nt
    · rw [ha, hb]
    · simp only [Function.update_apply, ha, hb, ite_true, ite_false] at hab
      exact False.elim (hn₀New (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, hab.symm⟩))
    · simp only [Function.update_apply, ha, hb, ite_true, ite_false] at hab
      exact False.elim (hn₀New (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, hab⟩))
    · simp only [Function.update_apply, ha, hb, ite_false] at hab; exact hinj hab
  have himg_eq : Finset.univ.image (Function.update μ nt n₀New) =
      (Finset.univ.image μ).erase (μ nt) ∪ {n₀New} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro ⟨a, rfl⟩
      by_cases ha : a = nt
      · subst ha; right; simp
      · left; exact ⟨by simp [ha, hinj.ne ha], a, by simp [ha]⟩
    · rintro (⟨hxne, a, rfl⟩ | rfl)
      · have ha : a ≠ nt := fun h ↦ hxne (by rw [h])
        exact ⟨a, by simp [ha]⟩
      · exact ⟨nt, by simp⟩
  have hsel_mem : ∀ x : Fin N₀,
      selectionVec (placementMatrix ℝ (Function.update μ nt n₀New)) x =
        if x ∈ (Finset.univ.image μ).erase (μ nt) ∪ {n₀New} then 1 else 0 := by
    intro x
    rw [← himg_eq, selectionVec_apply]
    by_cases hx : ∃ a : Fin N, Function.update μ nt n₀New a = x
    · rcases hx with ⟨a, rfl⟩
      have hmem : Function.update μ nt n₀New a ∈
          Finset.univ.image (Function.update μ nt n₀New) :=
            Finset.mem_image_of_mem _ (Finset.mem_univ _)
      rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hmem), Finset.sum_eq_single a]
      · simp [placementMatrix_apply]
      · intro b _ hba
        have hne : Function.update μ nt n₀New a ≠ Function.update μ nt n₀New b :=
          fun h ↦ hba (hinj' h.symm)
        simp [placementMatrix_apply, hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · push Not at hx
      have hnot : x ∉ Finset.univ.image (Function.update μ nt n₀New) := by
        simpa [Finset.mem_image] using hx
      rw [ite_eq_right_iff.mpr fun hm ↦ False.elim (hnot hm)]
      exact Finset.sum_eq_zero fun b _ ↦ by
        have hne : x ≠ Function.update μ nt n₀New b := fun h ↦ hx b h.symm
        simp [placementMatrix_apply, hne]
  constructor
  · rintro ⟨h1, h0⟩ x
    rw [hsel_mem x]
    split_ifs with hx
    · exact h1 x hx
    · exact h0 x hx
  · intro h
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have := h x
      rw [hsel_mem x, ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hx)] at this
      exact this
    · have := h x
      rw [hsel_mem x, ite_eq_right_iff.mpr fun hm ↦ False.elim (hx hm)] at this
      exact this

/-- State of Algorithm 1. -/
structure ReplacementState (N N₀ : ℕ) where
  /-- Current subarray-to-candidate position mapping $\mu : \mathcal{N} \to \mathcal{N}_0$. -/
  μ : Fin N → Fin N₀
  /-- Subset $\mathcal{N}_{\text{repl}} \subseteq \mathcal{N}$ of already replaced subarrays. -/
  replaced : Finset (Fin N)
  /-- Cumulative count of objective function evaluations performed. -/
  evals : ℕ

/-- One iteration of Algorithm 1 solving (P2.3.$t$) and (P2.2.$t$). -/
noncomputable def successiveReplacementStep (obj : (Fin N₀ → ℝ) → ℝ)
    (s : ReplacementState N N₀) : Bool × ReplacementState N N₀ := by
  classical
  let avail : Finset (Fin N) := Finset.univ \ s.replaced
  let unsel : Finset (Fin N₀) := Finset.univ \ Finset.univ.image s.μ
  by_cases hne : avail.Nonempty ∧ unsel.Nonempty
  · let nt := Classical.choose
      (Finset.exists_max_image avail (fun n ↦ obj (removeSubarrayVec s.μ n)) hne.1)
    let n₀Star := Classical.choose (Finset.exists_max_image unsel
      (fun n₀ ↦ obj (selectionVec (placementMatrix ℝ (Function.update s.μ nt n₀)))) hne.2)
    let μCand := Function.update s.μ nt n₀Star; let ev := s.evals + (avail.card + unsel.card)
    exact if obj (selectionVec (placementMatrix ℝ s.μ)) <
        obj (selectionVec (placementMatrix ℝ μCand))
      then (true, { μ := μCand, replaced := insert nt s.replaced, evals := ev })
      else (false, { μ := s.μ, replaced := s.replaced, evals := ev })
  · exact (false, s)

/-- Fuel-bounded execution loop of Algorithm 1. -/
noncomputable def successiveReplacementLoop (obj : (Fin N₀ → ℝ) → ℝ) :
    ℕ → ReplacementState N N₀ → ReplacementState N N₀
  | 0, s => s
  | fuel + 1, s =>
    let res := successiveReplacementStep obj s
    if res.1 then successiveReplacementLoop obj fuel res.2 else res.2

/-- Complete Successive Replacement Algorithm (Algorithm 1). -/
noncomputable def successiveReplacementAlg (μInit : Fin N → Fin N₀) : ReplacementState N N₀ :=
  successiveReplacementLoop (approxWeightedSumRate M PBar ρ βBar fBar φBar gBar qBar) N
    { μ := μInit, replaced := ∅, evals := 0 }

private lemma injective_update_of_not_mem_image {μ : Fin N → Fin N₀} (hinj : Function.Injective μ)
    (nt : Fin N) {n₀ : Fin N₀} (hn₀ : n₀ ∉ Finset.univ.image μ) :
    Function.Injective (Function.update μ nt n₀) := by
  intro a b hab; by_cases ha : a = nt <;> by_cases hb : b = nt
  · rw [ha, hb]
  · simp only [Function.update_apply, ha, hb, ite_true, ite_false] at hab
    exact False.elim (hn₀ (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, hab.symm⟩))
  · simp only [Function.update_apply, ha, hb, ite_true, ite_false] at hab
    exact False.elim (hn₀ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, hab⟩))
  · simp only [Function.update_apply, ha, hb, ite_false] at hab; exact hinj hab

/-- Every iteration of `successiveReplacementStep` preserves injectivity of $\mu$. -/
theorem successiveReplacementStep_injective (obj : (Fin N₀ → ℝ) → ℝ) {s : ReplacementState N N₀}
    (hinj : Function.Injective s.μ) : Function.Injective (successiveReplacementStep obj s).2.μ := by
  classical
  dsimp only [successiveReplacementStep]; split_ifs with hne himp
  · exact injective_update_of_not_mem_image hinj _ (Finset.mem_sdiff.mp (Classical.choose_spec
      (Finset.exists_max_image (Finset.univ \ Finset.univ.image s.μ)
        (fun n₀ ↦ obj (selectionVec (placementMatrix ℝ (Function.update s.μ _ n₀)))) hne.2)).1).2
  · exact hinj
  · exact hinj

private lemma successiveReplacementLoop_prop (obj : (Fin N₀ → ℝ) → ℝ)
    (P : ReplacementState N N₀ → Prop) (hstep : ∀ s, P s → P (successiveReplacementStep obj s).2) :
    ∀ (fuel : ℕ) (s : ReplacementState N N₀), P s → P (successiveReplacementLoop obj fuel s)
  | 0, _, hs => hs
  | fuel + 1, s, hs => by
    dsimp only [successiveReplacementLoop]; split_ifs
    · exact successiveReplacementLoop_prop obj P hstep fuel _ (hstep s hs)
    · exact hstep s hs

/-- Algorithm 1 preserves injectivity of $\mu$, yielding a valid placement matrix for (P1). -/
theorem successiveReplacementAlg_injective {μInit : Fin N → Fin N₀}
    (hinj : Function.Injective μInit) :
    Function.Injective (successiveReplacementAlg M PBar ρ βBar fBar φBar gBar qBar μInit).μ :=
  successiveReplacementLoop_prop _ (fun s ↦ Function.Injective s.μ)
    (fun _ hs ↦ successiveReplacementStep_injective _ hs) N _ hinj

/-- Algorithm 1 returns a placement matrix satisfying all constraints of (P1). -/
theorem successiveReplacementAlg_isPlacementMatrix {μInit : Fin N → Fin N₀}
    (hinj : Function.Injective μInit) :
    IsPlacementMatrix
      (placementMatrix ℝ (successiveReplacementAlg M PBar ρ βBar fBar φBar gBar qBar μInit).μ) :=
  (isPlacementMatrix_placementMatrix_iff_injective _).mpr
    (successiveReplacementAlg_injective M PBar ρ βBar fBar φBar gBar qBar hinj)

/-- Algorithm 1 produces a binary selection vector satisfying `IsSelectionVec N`. -/
theorem successiveReplacementAlg_isSelectionVec {μInit : Fin N → Fin N₀}
    (hinj : Function.Injective μInit) :
    IsSelectionVec N (selectionVec
      (placementMatrix ℝ (successiveReplacementAlg M PBar ρ βBar fBar φBar gBar qBar μInit).μ)) :=
  (isSelectionVec_iff_exists_isPlacementMatrix _).mpr
    ⟨_, successiveReplacementAlg_isPlacementMatrix M PBar ρ βBar fBar φBar gBar qBar hinj, rfl⟩

/-- Accepted replacement steps strictly increase the objective and increment `replaced.card`. -/
theorem successiveReplacementStep_strict_of_accepted (obj : (Fin N₀ → ℝ) → ℝ)
    (s : ReplacementState N N₀) (hacc : (successiveReplacementStep obj s).1 = true) :
    obj (selectionVec (placementMatrix ℝ s.μ)) <
        obj (selectionVec (placementMatrix ℝ (successiveReplacementStep obj s).2.μ)) ∧
      (successiveReplacementStep obj s).2.replaced.card = s.replaced.card + 1 := by
  classical
  dsimp only [successiveReplacementStep] at hacc ⊢; split_ifs at hacc ⊢ with hne himp
  exact ⟨himp, Finset.card_insert_of_notMem (Finset.mem_sdiff.mp (Classical.choose_spec
    (Finset.exists_max_image (Finset.univ \ s.replaced)
      (fun n ↦ obj (removeSubarrayVec s.μ n)) hne.1)).1).2⟩

/-- Every step of Algorithm 1 monotonically improves (or preserves) the objective value. -/
theorem successiveReplacementStep_mono (obj : (Fin N₀ → ℝ) → ℝ) (s : ReplacementState N N₀) :
    obj (selectionVec (placementMatrix ℝ s.μ)) ≤
      obj (selectionVec (placementMatrix ℝ (successiveReplacementStep obj s).2.μ)) := by
  classical
  dsimp only [successiveReplacementStep]; split_ifs with hne himp
  · exact le_of_lt himp
  · exact le_rfl
  · exact le_rfl

/-- Algorithm 1 monotonically improves upon the initial placement $\mu_{\mathrm{init}}$. -/
theorem successiveReplacementAlg_mono (μInit : Fin N → Fin N₀) :
    approxWeightedSumRate M PBar ρ βBar fBar φBar gBar qBar
        (selectionVec (placementMatrix ℝ μInit)) ≤
      approxWeightedSumRate M PBar ρ βBar fBar φBar gBar qBar (selectionVec (placementMatrix ℝ
        (successiveReplacementAlg M PBar ρ βBar fBar φBar gBar qBar μInit).μ)) :=
  let obj := approxWeightedSumRate M PBar ρ βBar fBar φBar gBar qBar
  successiveReplacementLoop_prop obj (fun s ↦ obj (selectionVec (placementMatrix ℝ μInit)) ≤
    obj (selectionVec (placementMatrix ℝ s.μ)))
    (fun s hs ↦ le_trans hs (successiveReplacementStep_mono obj s)) N _ le_rfl

/-- Algorithm 1 terminates in at most $N$ iterations. -/
theorem successiveReplacementAlg_terminates_in_N (μInit : Fin N → Fin N₀) {fuel : ℕ}
    (hfuel : N ≤ fuel) : successiveReplacementLoop
      (approxWeightedSumRate M PBar ρ βBar fBar φBar gBar qBar) fuel
      { μ := μInit, replaced := ∅, evals := 0 } =
      successiveReplacementAlg M PBar ρ βBar fBar φBar gBar qBar μInit := by
  let obj := approxWeightedSumRate M PBar ρ βBar fBar φBar gBar qBar
  have hgen : ∀ (rem fuel' : ℕ) (s : ReplacementState N N₀), N - s.replaced.card = rem →
      rem ≤ fuel' →
      successiveReplacementLoop obj fuel' s = successiveReplacementLoop obj rem s := by
    intro rem; induction rem with
    | zero =>
      intro fuel' s hrem _
      have hemp : (Finset.univ \ s.replaced) = ∅ := by
        have hge := Nat.sub_eq_zero_iff_le.mp hrem
        rw [← Finset.card_eq_zero, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
          Fintype.card_fin]; omega
      have hstep : successiveReplacementStep obj s = (false, s) := by
        classical
        dsimp only [successiveReplacementStep]
        rw [dite_eq_right_iff.mpr (fun h ↦ False.elim (by simp [hemp] at h))]
      cases fuel' <;> simp [successiveReplacementLoop, hstep]
    | succ rem' ih =>
      intro fuel' s hrem hle; cases fuel' with
      | zero => omega
      | succ m =>
        dsimp only [successiveReplacementLoop]; split_ifs with hacc
        · have hinc := (successiveReplacementStep_strict_of_accepted obj s hacc).2
          have hleN : (successiveReplacementStep obj s).2.replaced.card ≤ N := by
            simpa using Finset.card_le_univ (successiveReplacementStep obj s).2.replaced
          exact ih m _ (by omega) (Nat.le_of_succ_le_succ hle)
        · rfl
  exact hgen N fuel { μ := μInit, replaced := ∅, evals := 0 } (by simp) hfuel

/-- Each step of Algorithm 1 performs at most $N_0$ objective evaluations when $N \le N_0$. -/
theorem successiveReplacementStep_evals_le (obj : (Fin N₀ → ℝ) → ℝ) {s : ReplacementState N N₀}
    (hinj : Function.Injective s.μ) (hN : N ≤ N₀) :
    (successiveReplacementStep obj s).2.evals ≤ s.evals + N₀ := by
  classical
  have hsub : (Finset.univ \ s.replaced).card ≤ N := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; omega
  have hpos : (Finset.univ \ Finset.univ.image s.μ).card = N₀ - N := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Finset.card_image_of_injective _ hinj, Finset.card_fin, Fintype.card_fin]
  dsimp only [successiveReplacementStep]; split_ifs <;> dsimp only <;> omega

/-- Algorithm 1 performs at most $N \cdot N_0$ objective evaluations. -/
theorem successiveReplacementAlg_evals_le {μInit : Fin N → Fin N₀} (hinj : Function.Injective μInit)
    (hN : N ≤ N₀) :
    (successiveReplacementAlg M PBar ρ βBar fBar φBar gBar qBar μInit).evals ≤ N * N₀ := by
  let obj := approxWeightedSumRate M PBar ρ βBar fBar φBar gBar qBar
  have hloop : ∀ (fuel : ℕ) (s : ReplacementState N N₀), Function.Injective s.μ →
      (successiveReplacementLoop obj fuel s).evals ≤ s.evals + fuel * N₀ := by
    intro fuel; induction fuel with
    | zero => intro s _; simp [successiveReplacementLoop]
    | succ fuel ih =>
      intro s hs; dsimp only [successiveReplacementLoop]; split_ifs
      · exact le_trans (ih _ (successiveReplacementStep_injective obj hs))
          (by linarith [successiveReplacementStep_evals_le obj hs hN])
      · exact le_trans (successiveReplacementStep_evals_le obj hs hN)
          (Nat.add_le_add_left (Nat.le_mul_of_pos_left N₀ (Nat.succ_pos fuel)) _)
  simpa [successiveReplacementAlg] using hloop N { μ := μInit, replaced := ∅, evals := 0 } hinj

end SuccessiveReplacement

section SimulationAndBounds

/-- Three-tier grid activation probabilities $\hat{\rho}_w$. -/
noncomputable def hotspotGridProb (KBar ζ : ℝ) (cardK0 cardK1 cardK2 : ℕ) : Fin 3 → ℝ
  | 0 => KBar * ζ / (cardK0 : ℝ)
  | 1 => max (2 * KBar * (1 - ζ) / (2 * (cardK1 : ℝ) + 3 * (cardK2 : ℝ)))
          ((KBar * (1 - ζ) - (cardK2 : ℝ)) / (cardK1 : ℝ))
  | 2 => min 1 (3 * KBar * (1 - ζ) / (2 * (cardK1 : ℝ) + 3 * (cardK2 : ℝ)))

theorem hotspotGridProb_def (KBar ζ : ℝ) (cardK0 cardK1 cardK2 : ℕ) (w : Fin 3) :
    hotspotGridProb KBar ζ cardK0 cardK1 cardK2 w = match w with
      | 0 => KBar * ζ / (cardK0 : ℝ)
      | 1 => max (2 * KBar * (1 - ζ) / (2 * (cardK1 : ℝ) + 3 * (cardK2 : ℝ)))
              ((KBar * (1 - ζ) - (cardK2 : ℝ)) / (cardK1 : ℝ))
      | 2 => min 1 (3 * KBar * (1 - ζ) / (2 * (cardK1 : ℝ) + 3 * (cardK2 : ℝ))) := rfl

/-- Under $0 \le \bar{K}(1-\zeta) \le |\mathcal{K}_1| + |\mathcal{K}_2|$ and $|\mathcal{K}_1| > 0$,
$\hat{\rho}_1 \le \hat{\rho}_2$. -/
theorem hotspotGridProb_one_le_two {KBar ζ : ℝ} {cardK0 cardK1 cardK2 : ℕ} (hc1 : 0 < cardK1)
    (hX0 : 0 ≤ KBar * (1 - ζ)) (hXub : KBar * (1 - ζ) ≤ (cardK1 : ℝ) + (cardK2 : ℝ)) :
    hotspotGridProb KBar ζ cardK0 cardK1 cardK2 1 ≤
      hotspotGridProb KBar ζ cardK0 cardK1 cardK2 2 := by
  dsimp only [hotspotGridProb]; generalize hX : KBar * (1 - ζ) = X at hX0 hXub ⊢
  set c1 : ℝ := (cardK1 : ℝ); set c2 : ℝ := (cardK2 : ℝ)
  have hc1_pos : 0 < c1 := Nat.cast_pos.mpr hc1; have hc2_nn : 0 ≤ c2 := Nat.cast_nonneg cardK2
  have hD_pos : 0 < 2 * c1 + 3 * c2 := by linarith
  refine max_le (le_min (by rw [div_le_one hD_pos]; linarith)
    (div_le_div_of_nonneg_right (by linarith) (le_of_lt hD_pos)))
    (le_min (by rw [div_le_one hc1_pos]; linarith) ?_)
  rw [div_le_div_iff₀ hc1_pos hD_pos, show 3 * KBar * (1 - ζ) = 3 * X by rw [← hX]; ring]
  by_cases hXc2 : X ≤ c2
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg (show X - c2 ≤ 0 by linarith) (le_of_lt hD_pos)]
  · nlinarith [mul_nonneg hc2_nn (show 0 ≤ c1 + c2 - X by linarith),
      mul_nonneg (le_of_lt hc1_pos) (show 0 ≤ X - c2 by linarith)]

/-- All three hotspot tier activation probabilities $\hat{\rho}_0, \hat{\rho}_1, \hat{\rho}_2$ lie
in $[0, 1]$. -/
theorem hotspotGridProb_mem_Icc {KBar ζ : ℝ} {cardK0 cardK1 cardK2 : ℕ}
    (hc1 : 0 < cardK1) (hKBar0 : 0 ≤ KBar) (hζ : ζ ∈ Set.Icc (0 : ℝ) 1)
    (hReg : KBar * ζ ≤ (cardK0 : ℝ))
    (hHot : KBar * (1 - ζ) ≤ (cardK1 : ℝ) + (cardK2 : ℝ)) (w : Fin 3) :
    hotspotGridProb KBar ζ cardK0 cardK1 cardK2 w ∈ Set.Icc (0 : ℝ) 1 := by
  rcases hζ with ⟨hζ0, hζ1⟩
  have hX0 : 0 ≤ KBar * (1 - ζ) := mul_nonneg hKBar0 (sub_nonneg.mpr hζ1)
  have hc1_pos : (0 : ℝ) < (cardK1 : ℝ) := Nat.cast_pos.mpr hc1
  have hc2_nn : (0 : ℝ) ≤ (cardK2 : ℝ) := Nat.cast_nonneg cardK2
  have hD_pos : (0 : ℝ) < 2 * (cardK1 : ℝ) + 3 * (cardK2 : ℝ) := by linarith
  fin_cases w
  · dsimp [hotspotGridProb]
    refine ⟨div_nonneg (mul_nonneg hKBar0 hζ0) (Nat.cast_nonneg cardK0), ?_⟩
    rcases Nat.eq_zero_or_pos cardK0 with hc0 | hc0
    · simp [hc0]
    · exact (div_le_one (Nat.cast_pos.mpr hc0)).mpr hReg
  · refine ⟨?_, le_trans (hotspotGridProb_one_le_two hc1 hX0 hHot) ?_⟩
    · dsimp [hotspotGridProb]
      exact le_max_of_le_left (div_nonneg (by linarith) (le_of_lt hD_pos))
    · dsimp [hotspotGridProb]
      exact min_le_left 1 _
  · dsimp [hotspotGridProb]
    exact ⟨le_min zero_le_one (div_nonneg (by linarith) (le_of_lt hD_pos)), min_le_left 1 _⟩

/-- Partitioning the $K$ grids into disjoint tiers $\mathcal{K}_0, \mathcal{K}_1, \mathcal{K}_2$
with probabilities $\hat{\rho}_0, \hat{\rho}_1, \hat{\rho}_2$ gives $\sum_k \rho_k = \bar{K}$. -/
theorem sum_hotspotGridProb_eq_KBar {K : ℕ} (KBar ζ : ℝ) (K0 K1 K2 : Finset (Fin K))
    (h01 : Disjoint K0 K1) (h02 : Disjoint K0 K2) (h12 : Disjoint K1 K2)
    (huniv : K0 ∪ K1 ∪ K2 = Finset.univ) (hc0 : 0 < K0.card) (hc1 : 0 < K1.card) :
    (∑ k : Fin K, if k ∈ K0 then hotspotGridProb KBar ζ K0.card K1.card K2.card 0
      else if k ∈ K1 then hotspotGridProb KBar ζ K0.card K1.card K2.card 1
      else hotspotGridProb KBar ζ K0.card K1.card K2.card 2) = KBar := by
  classical
  let p := hotspotGridProb KBar ζ K0.card K1.card K2.card
  have hsplit : (∑ k : Fin K, if k ∈ K0 then p 0 else if k ∈ K1 then p 1 else p 2) =
      (K0.card : ℝ) * p 0 + ((K1.card : ℝ) * p 1 + (K2.card : ℝ) * p 2) := by
    rw [← huniv, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨h02, h12⟩), Finset.sum_union h01]
    have hs (S : Finset (Fin K)) (v : ℝ) (hv : ∀ k ∈ S,
        (if k ∈ K0 then p 0 else if k ∈ K1 then p 1 else p 2) = v) :
        (∑ k ∈ S, if k ∈ K0 then p 0 else if k ∈ K1 then p 1 else p 2) = (S.card : ℝ) * v := by
      rw [Finset.sum_congr rfl hv]; simp [Finset.sum_const, nsmul_eq_mul]
    rw [hs K0 (p 0) fun k hk ↦ ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hk),
      hs K1 (p 1) fun k hk ↦ by
        rw [ite_eq_right_iff.mpr fun h0 ↦ False.elim (Finset.disjoint_left.mp h01 h0 hk),
          ite_eq_left_iff.mpr fun h1 ↦ False.elim (h1 hk)],
      hs K2 (p 2) fun k hk ↦ by
        rw [ite_eq_right_iff.mpr fun h0 ↦ False.elim (Finset.disjoint_left.mp h02 h0 hk),
          ite_eq_right_iff.mpr fun h1 ↦ False.elim (Finset.disjoint_left.mp h12 h1 hk)],
      add_assoc]
  rw [hsplit]; dsimp only [p, hotspotGridProb]; generalize hX : KBar * (1 - ζ) = X
  set c0 : ℝ := (K0.card : ℝ); set c1 : ℝ := (K1.card : ℝ); set c2 : ℝ := (K2.card : ℝ)
  have hc0_pos : 0 < c0 := Nat.cast_pos.mpr hc0; have hc1_pos : 0 < c1 := Nat.cast_pos.mpr hc1
  have hc2_nonneg : 0 ≤ c2 := Nat.cast_nonneg K2.card
  have hD_pos : 0 < 2 * c1 + 3 * c2 := by linarith
  have hpart12 : c1 * max (2 * X / (2 * c1 + 3 * c2)) ((X - c2) / c1) +
      c2 * min 1 (3 * X / (2 * c1 + 3 * c2)) = X := by
    by_cases hsat : 3 * X ≤ 2 * c1 + 3 * c2
    · rw [min_eq_right ((div_le_one hD_pos).mpr hsat),
        max_eq_left ((div_le_div_iff₀ hc1_pos hD_pos).mpr (by nlinarith)),
        show c1 * (2 * X / (2 * c1 + 3 * c2)) + c2 * (3 * X / (2 * c1 + 3 * c2)) =
          ((2 * c1 + 3 * c2) * X) / (2 * c1 + 3 * c2) by ring,
        mul_div_cancel_left₀ _ (ne_of_gt hD_pos)]
    · push Not at hsat
      rw [min_eq_left ((one_le_div hD_pos).mpr (le_of_lt hsat)),
        max_eq_right ((div_le_div_iff₀ hD_pos hc1_pos).mpr (by nlinarith)),
        mul_div_cancel₀ _ (ne_of_gt hc1_pos)]; ring
  rw [mul_div_cancel₀ _ (ne_of_gt hc0_pos), show 2 * KBar * (1 - ζ) = 2 * X by rw [← hX]; ring,
    show 3 * KBar * (1 - ζ) = 3 * X by rw [← hX]; ring, hpart12, ← hX]; ring

/-- Interference-free bound $\log_2(1 + \bar{P}_k M \bm{1}_N^{\sf T}\bm{\Phi}\bm{\bar{\beta}}_k)$
from Section V-A. -/
noncomputable def interferenceFreeRateBound {K N N₀ : ℕ} (M : ℕ) (PBar : Fin K → ℝ)
    (βBar : Fin K → Fin N₀ → ℝ) (Φ : Matrix (Fin N) (Fin N₀) ℝ) (k : Fin K) : ℝ :=
  Real.logb 2 (1 + PBar k * (M : ℝ) * ∑ n₀ : Fin N₀, selectionVec Φ n₀ * βBar k n₀)

theorem interferenceFreeRateBound_def {K N N₀ : ℕ} (M : ℕ) (PBar : Fin K → ℝ)
    (βBar : Fin K → Fin N₀ → ℝ) (Φ : Matrix (Fin N) (Fin N₀) ℝ) (k : Fin K) :
    interferenceFreeRateBound M PBar βBar Φ k =
      Real.logb 2 (1 + PBar k * (M : ℝ) * ∑ n₀ : Fin N₀, selectionVec Φ n₀ * βBar k n₀) := rfl

/-- Expected achievable uplink rate
$\mathbb{E}\{\log_2(1 + \bar{P}_k \|(\bm{\Phi} \otimes \mathbf{I}_M)\bm{\bar{h}}_k\|^2)\}$
of a user in grid $k$ under zero multiuser interference (`Section V-A`, `MA_Placement.tex`,
line 929). -/
noncomputable def interferenceFreeExpectedRate {K N N₀ : ℕ} (MV MH : ℕ) (lam dV dH : ℝ)
    (PBar : Fin K → ℝ) (Φ : Matrix (Fin N) (Fin N₀) ℝ)
    (ξLoS βLoS βNLoS : Fin K → Fin N₀ → ℝ)
    (u : Fin K → Fin N₀ → EuclideanSpace ℝ (Fin 3)) (k : Fin K) : ℝ :=
  ∫ ω, Real.logb 2
      (1 + PBar k * (selectedChannelInnerRV MV MH lam dV dH Φ ξLoS βLoS u k k ω).re)
    ∂jointChannelMeasure (Fin MV × Fin MH) βNLoS

theorem interferenceFreeExpectedRate_def {K N N₀ : ℕ} (MV MH : ℕ) (lam dV dH : ℝ)
    (PBar : Fin K → ℝ) (Φ : Matrix (Fin N) (Fin N₀) ℝ)
    (ξLoS βLoS βNLoS : Fin K → Fin N₀ → ℝ)
    (u : Fin K → Fin N₀ → EuclideanSpace ℝ (Fin 3)) (k : Fin K) :
    interferenceFreeExpectedRate MV MH lam dV dH PBar Φ ξLoS βLoS βNLoS u k =
      ∫ ω, Real.logb 2
          (1 + PBar k * (selectedChannelInnerRV MV MH lam dV dH Φ ξLoS βLoS u k k ω).re)
        ∂jointChannelMeasure (Fin MV × Fin MH) βNLoS := rfl

private lemma integrable_sum_po {α ι E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : MeasureTheory.Measure α} (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    MeasureTheory.Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- Jensen upper bound (`Section V-A`, `MA_Placement.tex`, line 929): when multiuser interference
is zero, the expected achievable rate in `\eqref{Eq:Rate1}` is bounded above by
$\log_2(1 + \bar{P}_k M \bm{1}_N^{\sf T}\bm{\Phi}\bm{\bar{\beta}}_k)$. -/
theorem interferenceFreeExpectedRate_le_interferenceFreeRateBound {K N N₀ : ℕ}
    (MV MH : ℕ) (lam dV dH : ℝ) (k : Fin K)
    {PBar : Fin K → ℝ} (hP : 0 ≤ PBar k)
    {Φ : Matrix (Fin N) (Fin N₀) ℝ} (hΦ : IsPlacementMatrix Φ)
    {ξLoS βLoS βNLoS : Fin K → Fin N₀ → ℝ} (u : Fin K → Fin N₀ → EuclideanSpace ℝ (Fin 3))
    (hξ : ∀ n₀, ξLoS k n₀ = 0 ∨ ξLoS k n₀ = 1)
    (hβLoS : ∀ n₀, 0 ≤ βLoS k n₀)
    (hβNLoS : ∀ n₀, 0 ≤ βNLoS k n₀) :
    interferenceFreeExpectedRate MV MH lam dV dH PBar Φ ξLoS βLoS βNLoS u k ≤
      interferenceFreeRateBound (MV * MH) PBar
        (fun j n₀ ↦ totalPathGain (ξLoS j n₀) (βLoS j n₀) (βNLoS j n₀)) Φ k := by
  let μ : MeasureTheory.Measure (ChannelSampleOmega K N₀ (Fin MV × Fin MH)) :=
    jointChannelMeasure (Fin MV × Fin MH) βNLoS
  let X : ChannelSampleOmega K N₀ (Fin MV × Fin MH) → ℝ := fun ω ↦
    (selectedChannelInnerRV MV MH lam dV dH Φ ξLoS βLoS u k k ω).re
  let g : ℝ → ℝ := fun x ↦ Real.logb 2 (1 + PBar k * x)
  have hX_eq : ∀ ω, X ω =
      ∑ n₀ : Fin N₀, selectionVec Φ n₀ * subarrayNormSqRV MV MH lam dV dH ξLoS βLoS u k n₀ ω := by
    intro ω
    have hinner := selectedChannel_inner_eq_weighted_sum hΦ
      (virtualChannelRV MV MH lam dV dH ξLoS βLoS u k ω)
      (virtualChannelRV MV MH lam dV dH ξLoS βLoS u k ω)
    change (∑ n : Fin N, ∑ m : Fin MV × Fin MH,
      star (selectedChannel Φ (virtualChannelRV MV MH lam dV dH ξLoS βLoS u k ω) n m) *
        selectedChannel Φ (virtualChannelRV MV MH lam dV dH ξLoS βLoS u k ω) n m).re = _
    rw [hinner]
    have hself : ∀ n₀ : Fin N₀,
        (∑ m : Fin MV × Fin MH,
          star (virtualChannelRV MV MH lam dV dH ξLoS βLoS u k ω n₀ m) *
            virtualChannelRV MV MH lam dV dH ξLoS βLoS u k ω n₀ m) =
        (subarrayNormSqRV MV MH lam dV dH ξLoS βLoS u k n₀ ω : ℂ) := by
      intro n₀
      rw [subarrayNormSqRV_def, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj]
    simp_rw [hself]
    have hcast :
        (∑ n₀ : Fin N₀, (selectionVec Φ n₀ : ℂ) *
          (subarrayNormSqRV MV MH lam dV dH ξLoS βLoS u k n₀ ω : ℂ)) =
        ((∑ n₀ : Fin N₀, selectionVec Φ n₀ *
          subarrayNormSqRV MV MH lam dV dH ξLoS βLoS u k n₀ ω : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.ofReal_re]
  have hX_nonneg : ∀ ω, 0 ≤ X ω := by
    intro ω
    rw [hX_eq]
    refine Finset.sum_nonneg fun n₀ _ ↦ mul_nonneg ?_ ?_
    · rcases selectionVec_mem_zero_one hΦ n₀ with h0 | h1
      · linarith
      · linarith
    · exact Finset.sum_nonneg fun m _ ↦ Complex.normSq_nonneg _
  have hX_int : MeasureTheory.Integrable X μ := by
    have heq_fn : X = fun ω ↦ ∑ n₀ : Fin N₀,
        selectionVec Φ n₀ * subarrayNormSqRV MV MH lam dV dH ξLoS βLoS u k n₀ ω := funext hX_eq
    rw [heq_fn]
    exact integrable_sum_po Finset.univ fun n₀ _ ↦
      (integrable_subarrayNormSqRV MV MH lam dV dH u (hξ n₀) (hβLoS n₀)).const_mul _
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hg_concave : ConcaveOn ℝ (Set.Ici (0 : ℝ)) g := by
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hx' : 0 ≤ x := hx
    have hy' : 0 ≤ y := hy
    let u₁ : ℝ := 1 + PBar k * x
    let u₂ : ℝ := 1 + PBar k * y
    let m : ℝ := a * u₁ + b * u₂
    have hu₁ : 0 < u₁ := by have := mul_nonneg hP hx'; linarith
    have hu₂ : 0 < u₂ := by have := mul_nonneg hP hy'; linarith
    have hm : 0 < m := by
      have hcomb_m : m = 1 + PBar k * (a * x + b * y) := by
        dsimp [m, u₁, u₂]
        calc a * (1 + PBar k * x) + b * (1 + PBar k * y)
          _ = (a + b) + PBar k * (a * x + b * y) := by ring
          _ = 1 + PBar k * (a * x + b * y) := by rw [hab]
      have := mul_nonneg hP (add_nonneg (mul_nonneg ha hx') (mul_nonneg hb hy'))
      linarith
    have h1 := Real.log_le_sub_one_of_pos (div_pos hu₁ hm)
    have h2 := Real.log_le_sub_one_of_pos (div_pos hu₂ hm)
    rw [Real.log_div (ne_of_gt hu₁) (ne_of_gt hm)] at h1
    rw [Real.log_div (ne_of_gt hu₂) (ne_of_gt hm)] at h2
    have hsum_le : a * (Real.log u₁ - Real.log m) + b * (Real.log u₂ - Real.log m) ≤ 0 := by
      have ha1 := mul_le_mul_of_nonneg_left h1 ha
      have hb2 := mul_le_mul_of_nonneg_left h2 hb
      have hrhs : a * (u₁ / m - 1) + b * (u₂ / m - 1) = 0 := by
        have hm_ne : m ≠ 0 := ne_of_gt hm
        calc a * (u₁ / m - 1) + b * (u₂ / m - 1)
          _ = (a * u₁ + b * u₂) / m - (a + b) := by ring
          _ = m / m - 1 := by rw [hab]
          _ = 0 := by rw [div_self hm_ne, sub_self]
      linarith
    have hlog : a * Real.log u₁ + b * Real.log u₂ ≤ Real.log m := by
      have hid : a * Real.log u₁ + b * Real.log u₂ - Real.log m =
          a * (Real.log u₁ - Real.log m) + b * (Real.log u₂ - Real.log m) := by
        calc a * Real.log u₁ + b * Real.log u₂ - Real.log m
          _ = a * Real.log u₁ + b * Real.log u₂ - (a + b) * Real.log m := by rw [hab, one_mul]
          _ = a * (Real.log u₁ - Real.log m) + b * (Real.log u₂ - Real.log m) := by ring
      linarith
    have hm_eq : m = 1 + PBar k * (a * x + b * y) := by
      dsimp [m, u₁, u₂]
      calc a * (1 + PBar k * x) + b * (1 + PBar k * y)
        _ = (a + b) + PBar k * (a * x + b * y) := by ring
        _ = 1 + PBar k * (a * x + b * y) := by rw [hab]
    simp only [g, Real.logb, smul_eq_mul]
    rw [← hm_eq]
    calc a * (Real.log (1 + PBar k * x) / Real.log 2) +
          b * (Real.log (1 + PBar k * y) / Real.log 2)
      _ = (a * Real.log u₁ + b * Real.log u₂) / Real.log 2 := by dsimp [u₁, u₂]; ring
      _ ≤ Real.log m / Real.log 2 := div_le_div_of_nonneg_right hlog (le_of_lt hlog2_pos)
  have hg_cont : ContinuousOn g (Set.Ici (0 : ℝ)) := by
    intro x hx
    have hx' : 0 ≤ x := hx
    have hpos : 1 + PBar k * x ≠ 0 := by have := mul_nonneg hP hx'; linarith
    exact ((continuous_const.add (continuous_const.mul continuous_id)).continuousAt.logb
      hpos).continuousWithinAt
  have hgX_int : MeasureTheory.Integrable (g ∘ X) μ := by
    let gClamp : ℝ → ℝ := fun x ↦ Real.logb 2 (1 + PBar k * max x 0)
    have hclamp_cont : Continuous gClamp := by
      refine Continuous.logb (by fun_prop) fun x ↦ ?_
      have : 0 ≤ PBar k * max x 0 := mul_nonneg hP (le_max_right x 0)
      linarith
    have haes : MeasureTheory.AEStronglyMeasurable (g ∘ X) μ := by
      refine (hclamp_cont.aestronglyMeasurable.comp_aemeasurable hX_int.aemeasurable).congr
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      simp only [Function.comp_apply, g, gClamp, max_eq_left (hX_nonneg ω)]
    refine (hX_int.const_mul (PBar k / Real.log 2)).mono' haes ?_
    filter_upwards with ω
    simp only [Function.comp_apply]
    have ht : 0 ≤ PBar k * X ω := mul_nonneg hP (hX_nonneg ω)
    have hg0 : 0 ≤ g (X ω) := Real.logb_nonneg (by norm_num) (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg hg0]
    simp only [g, Real.logb]
    have hlog_le : Real.log (1 + PBar k * X ω) ≤ PBar k * X ω := by
      have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + PBar k * X ω)
      linarith
    calc Real.log (1 + PBar k * X ω) / Real.log 2
      _ ≤ (PBar k * X ω) / Real.log 2 := div_le_div_of_nonneg_right hlog_le (le_of_lt hlog2_pos)
      _ = (PBar k / Real.log 2) * X ω := by ring
  have hjensen := hg_concave.le_map_integral hg_cont isClosed_Ici
    (Filter.Eventually.of_forall fun ω ↦ hX_nonneg ω) hX_int hgX_int
  rw [interferenceFreeExpectedRate_def, interferenceFreeRateBound_def]
  refine hjensen.trans_eq ?_
  simp only [g, X]
  rw [integral_selectedChannelInner_self_eq MV MH lam dV dH hΦ u hξ hβLoS hβNLoS]
  congr 1; ring

/-- Channel correlation $|\bm{h}_k^{\sf H} \bm{h}_i|^2 / (\|\bm{h}_k\|^2 \|\bm{h}_i\|^2)$. -/
noncomputable def normalizedChannelCorr {N : ℕ} {idx : Type*} [Fintype idx]
    (hK hI : Fin N → idx → ℂ) : ℝ :=
  Complex.normSq (∑ n : Fin N, ∑ m : idx, star (hK n m) * hI n m) /
    ((∑ n : Fin N, ∑ m : idx, Complex.normSq (hK n m)) *
      (∑ n : Fin N, ∑ m : idx, Complex.normSq (hI n m)))

theorem normalizedChannelCorr_def {N : ℕ} {idx : Type*} [Fintype idx] (hK hI : Fin N → idx → ℂ) :
    normalizedChannelCorr hK hI = Complex.normSq (∑ n : Fin N, ∑ m : idx, star (hK n m) * hI n m) /
      ((∑ n : Fin N, ∑ m : idx, Complex.normSq (hK n m)) *
        (∑ n : Fin N, ∑ m : idx, Complex.normSq (hI n m))) := rfl

/-- By Cauchy–Schwarz on $\mathbb{C}^{N M}$, `normalizedChannelCorr` always lies in $[0, 1]$. -/
theorem normalizedChannelCorr_mem_Icc {N : ℕ} {idx : Type*} [Fintype idx]
    (hK hI : Fin N → idx → ℂ) : normalizedChannelCorr hK hI ∈ Set.Icc (0 : ℝ) 1 := by
  rw [Set.mem_Icc, normalizedChannelCorr_def]
  have h0 (w : Fin N → idx → ℂ) : 0 ≤ ∑ n : Fin N, ∑ m : idx, Complex.normSq (w n m) :=
    Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun m _ ↦ Complex.normSq_nonneg _
  refine ⟨div_nonneg (Complex.normSq_nonneg _) (mul_nonneg (h0 hK) (h0 hI)),
    div_le_one_of_le₀ ?_ (mul_nonneg (h0 hK) (h0 hI))⟩
  let u : EuclideanSpace ℂ (Fin N × idx) := WithLp.toLp 2 fun p : Fin N × idx ↦ hK p.1 p.2
  let v : EuclideanSpace ℂ (Fin N × idx) := WithLp.toLp 2 fun p : Fin N × idx ↦ hI p.1 p.2
  have hinner : inner ℂ u v = ∑ n : Fin N, ∑ m : idx, star (hK n m) * hI n m := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ by
      simp [u, v, RCLike.inner_apply, mul_comm]
  have hnorm (w : Fin N → idx → ℂ) :
      ‖(WithLp.toLp 2 fun p : Fin N × idx ↦ w p.1 p.2 : EuclideanSpace ℂ (Fin N × idx))‖ ^ 2 =
        ∑ n : Fin N, ∑ m : idx, Complex.normSq (w n m) := by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ by
      simp [Complex.normSq_eq_norm_sq]
  rw [← hinner, ← hnorm hK, ← hnorm hI, Complex.normSq_eq_norm_sq]
  nlinarith [norm_inner_le_norm (𝕜 := ℂ) u v, norm_nonneg (inner ℂ u v), norm_nonneg u,
    norm_nonneg v]

private theorem approxWeightedSumRate_pos_of_pos {K N₀ : ℕ} (M : ℕ)
    {PBar ρ : Fin K → ℝ} {βBar fBar : Fin K → Fin N₀ → ℝ}
    {φBar gBar qBar : Fin K → Fin K → Fin N₀ → ℝ} {χ : Fin N₀ → ℝ} (k : Fin K)
    (hM : 0 < M) (hPk : 0 < PBar k) (hP : ∀ i, 0 ≤ PBar i)
    (hρk : 0 < ρ k) (hρ : ∀ i, 0 ≤ ρ i)
    (hβPos : ∀ n₀, 0 < βBar k n₀) (hβ : ∀ j n₀, 0 ≤ βBar j n₀)
    (hfPos : ∀ n₀, 0 < fBar k n₀) (hf : ∀ j n₀, 0 ≤ fBar j n₀)
    (hφ : ∀ j i n₀, 0 ≤ φBar j i n₀) (hg : ∀ j i n₀, 0 ≤ gBar j i n₀)
    (hq : ∀ j i n₀, 0 ≤ qBar j i n₀) (hχ : ∀ n₀, 0 ≤ χ n₀)
    (hχPos : ∃ n₀, 0 < χ n₀) :
    0 < approxWeightedSumRate M PBar ρ βBar fBar φBar gBar qBar χ := by
  rcases hχPos with ⟨n₀Star, hn₀Star⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hnum_pos : 0 < PBar k * ((M : ℝ) ^ 2 * (∑ n₀ : Fin N₀, χ n₀ * βBar k n₀) ^ 2 +
      (M : ℝ) * ∑ n₀ : Fin N₀, χ n₀ * (βBar k n₀ ^ 2 * fBar k n₀)) := by
    have hterm : 0 < χ n₀Star * (βBar k n₀Star ^ 2 * fBar k n₀Star) :=
      mul_pos hn₀Star (mul_pos (sq_pos_of_pos (hβPos n₀Star)) (hfPos n₀Star))
    have hsum : 0 < ∑ n₀ : Fin N₀, χ n₀ * (βBar k n₀ ^ 2 * fBar k n₀) :=
      lt_of_lt_of_le hterm (Finset.single_le_sum (fun n₀ _ ↦ mul_nonneg (hχ n₀)
        (mul_nonneg (sq_nonneg _) (hf k n₀))) (Finset.mem_univ n₀Star))
    exact mul_pos hPk (add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_pos hM_pos hsum))
  have hden_pos : 0 < ∑ n₀ : Fin N₀, χ n₀ * ((∑ i ∈ Finset.univ.erase k,
      PBar i * ρ i * βBar k n₀ * βBar i n₀ * (φBar k i n₀ * gBar k i n₀ + qBar k i n₀)) +
      (M : ℝ) * βBar k n₀) := by
    have hinterf_nn : ∀ n₀, 0 ≤ ∑ i ∈ Finset.univ.erase k,
        PBar i * ρ i * βBar k n₀ * βBar i n₀ * (φBar k i n₀ * gBar k i n₀ + qBar k i n₀) :=
      fun n₀ ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (hP i) (hρ i)) (hβ k n₀)) (hβ i n₀))
        (add_nonneg (mul_nonneg (hφ k i n₀) (hg k i n₀)) (hq k i n₀))
    have hterm : 0 < χ n₀Star * ((∑ i ∈ Finset.univ.erase k, PBar i * ρ i * βBar k n₀Star *
        βBar i n₀Star * (φBar k i n₀Star * gBar k i n₀Star + qBar k i n₀Star)) +
        (M : ℝ) * βBar k n₀Star) :=
      mul_pos hn₀Star (add_pos_of_nonneg_of_pos (hinterf_nn n₀Star)
        (mul_pos hM_pos (hβPos n₀Star)))
    exact lt_of_lt_of_le hterm (Finset.single_le_sum (fun n₀ _ ↦ mul_nonneg (hχ n₀)
      (add_nonneg (hinterf_nn n₀) (mul_nonneg (le_of_lt hM_pos) (hβ k n₀))))
      (Finset.mem_univ n₀Star))
  have hsinr_pos : 0 < approxMRCSINR M PBar ρ βBar fBar φBar gBar qBar χ k := by
    rw [approxMRCSINR_def]; exact div_pos hnum_pos hden_pos
  have hratek_pos : 0 < approxMRCRate M PBar ρ βBar fBar φBar gBar qBar χ k := by
    rw [approxMRCRate_def]; exact Real.logb_pos (by norm_num) (by linarith)
  have hterm_nn : ∀ i : Fin K,
      0 ≤ ρ i * approxMRCRate M PBar ρ βBar fBar φBar gBar qBar χ i := fun i ↦
    mul_nonneg (hρ i) (approxMRCRate_nonneg M i hP hρ hβ hf hφ hg hq hχ)
  rw [approxWeightedSumRate_def]
  exact lt_of_lt_of_le (mul_pos hρk hratek_pos)
    (Finset.single_le_sum (fun i _ ↦ hterm_nn i) (Finset.mem_univ k))

private theorem lp_topN_alg1_witness_aux (PBar ρ : Fin 2 → ℝ) (ξLoS : Fin 2 → Fin 3 → ℝ)
    (βBar fBar : Fin 2 → Fin 3 → ℝ) (φBar gBar qBar : Fin 2 → Fin 2 → Fin 3 → ℝ)
    (hρ : ∀ k : Fin 2, 0 < ρ k) (hP : ∀ k : Fin 2, 0 < PBar k)
    (hξ : ∀ (k : Fin 2) (n₀ : Fin 3), ξLoS k n₀ = 0 ∨ ξLoS k n₀ = 1)
    (hβPos : ∀ j n₀, 0 < βBar j n₀) (hfPos : ∀ j n₀, 0 < fBar j n₀)
    (hφ : ∀ j i n₀, 0 ≤ φBar j i n₀) (hg : ∀ j i n₀, 0 ≤ gBar j i n₀)
    (hq : ∀ j i n₀, 0 ≤ qBar j i n₀) :
    ∃ (χLP : Fin 3 → ℝ) (μInit : Fin 2 → Fin 3) (sOut : ReplacementState 2 3),
      χLP ∈ lpFeasibleSet 2 ξLoS (losReachableTopGrids ξLoS (topNGridSet 2 ρ)) ∧
      IsMaxOn (linearSurrogateWeightedSum (2 * 2) PBar ρ βBar fBar φBar gBar qBar)
        (lpFeasibleSet 2 ξLoS (losReachableTopGrids ξLoS (topNGridSet 2 ρ))) χLP ∧
      μInit = topNSelection 2 (Nat.le_succ 2) χLP ∧
      IsPlacementMatrix (placementMatrix ℝ μInit) ∧
      IsSelectionVec 2 (selectionVec (placementMatrix ℝ μInit)) ∧
      sOut = successiveReplacementAlg (2 * 2) PBar ρ βBar fBar φBar gBar qBar μInit ∧
      IsPlacementMatrix (placementMatrix ℝ sOut.μ) ∧
      IsSelectionVec 2 (selectionVec (placementMatrix ℝ sOut.μ)) ∧
      approxWeightedSumRate (2 * 2) PBar ρ βBar fBar φBar gBar qBar
          (selectionVec (placementMatrix ℝ μInit)) ≤
        approxWeightedSumRate (2 * 2) PBar ρ βBar fBar φBar gBar qBar
          (selectionVec (placementMatrix ℝ sOut.μ)) ∧
      0 < approxWeightedSumRate (2 * 2) PBar ρ βBar fBar φBar gBar qBar
          (selectionVec (placementMatrix ℝ sOut.μ)) ∧
      sOut.evals ≤ 2 * 3 := by
  have hne_lp :
      (lpFeasibleSet 2 ξLoS (losReachableTopGrids ξLoS (topNGridSet 2 ρ))).Nonempty :=
    lpFeasibleSet_nonempty_of_binary_los 2 ρ ξLoS (by decide) hξ
  rcases exists_isMaxOn_lpFeasibleSet (2 * 2) PBar ρ βBar fBar φBar gBar qBar 2 ξLoS
      (losReachableTopGrids ξLoS (topNGridSet 2 ρ)) hne_lp with ⟨χLP, hχLP_mem, hχLP_max⟩
  let μInit : Fin 2 → Fin 3 := topNSelection 2 (Nat.le_succ 2) χLP
  have hinjInit : Function.Injective μInit := topNSelection_injective 2 (Nat.le_succ 2) χLP
  have hΦInit : IsPlacementMatrix (placementMatrix ℝ μInit) :=
    isPlacementMatrix_topNSelection 2 (Nat.le_succ 2) χLP
  let sOut := successiveReplacementAlg (2 * 2) PBar ρ βBar fBar φBar gBar qBar μInit
  have hΦOut : IsPlacementMatrix (placementMatrix ℝ sOut.μ) :=
    successiveReplacementAlg_isPlacementMatrix _ _ _ _ _ _ _ _ hinjInit
  have hχOut_nn : ∀ n₀, 0 ≤ selectionVec (placementMatrix ℝ sOut.μ) n₀ := fun n₀ ↦ by
    rcases selectionVec_mem_zero_one hΦOut n₀ with h0 | h1 <;> linarith
  have hχOut_pos : ∃ n₀, 0 < selectionVec (placementMatrix ℝ sOut.μ) n₀ := by
    by_contra! hle
    have hsum_le : ∑ n₀ : Fin 3, selectionVec (placementMatrix ℝ sOut.μ) n₀ ≤ 0 :=
      Finset.sum_nonpos fun n₀ _ ↦ hle n₀
    rw [sum_selectionVec_eq hΦOut] at hsum_le
    norm_num at hsum_le
  have hwsr_pos :
      0 < approxWeightedSumRate (2 * 2) PBar ρ βBar fBar φBar gBar qBar
        (selectionVec (placementMatrix ℝ sOut.μ)) :=
    approxWeightedSumRate_pos_of_pos (2 * 2) (0 : Fin 2) (by decide) (hP 0)
      (fun i ↦ le_of_lt (hP i)) (hρ 0) (fun i ↦ le_of_lt (hρ i))
      (fun n₀ ↦ hβPos 0 n₀) (fun j n₀ ↦ le_of_lt (hβPos j n₀))
      (fun n₀ ↦ hfPos 0 n₀) (fun j n₀ ↦ le_of_lt (hfPos j n₀))
      hφ hg hq hχOut_nn hχOut_pos
  exact ⟨χLP, μInit, sOut, hχLP_mem, hχLP_max, rfl, hΦInit,
    (isSelectionVec_iff_exists_isPlacementMatrix _).mpr ⟨_, hΦInit, rfl⟩, rfl, hΦOut,
    (isSelectionVec_iff_exists_isPlacementMatrix _).mpr ⟨_, hΦOut, rfl⟩,
    successiveReplacementAlg_mono _ _ _ _ _ _ _ _ μInit, hwsr_pos,
    successiveReplacementAlg_evals_le _ _ _ _ _ _ _ _ hinjInit (Nat.le_succ 2)⟩

/-- Intended-domain non-vacuity theorem constructing a concrete 2-user, 2-subarray, 3-candidate
XL-MA system jointly satisfying all geometric, probabilistic, LP optimality, top-$N$ extraction,
and Algorithm 1 hypotheses. -/
theorem nonvacuity_two_user_xlma_system :
    let rCand : Fin (3 * 1) → EuclideanSpace ℝ (Fin 3) := @maCandidatePos (-3) 3 1 3 3 1
    let tUE : Fin (1 * 2 * 1) → EuclideanSpace ℝ (Fin 3) := @ueGridCenter 10 20 (-4) 4 0 2 1 2 1
    let u : Fin 2 → Fin 3 → EuclideanSpace ℝ (Fin 3) := fun k n₀ ↦ waveVec (rCand n₀) (tUE k)
    ∃ (ρ PBar : Fin 2 → ℝ) (ξLoS βLoS βNLoS : Fin 2 → Fin 3 → ℝ)
      (χLP : Fin 3 → ℝ) (μInit : Fin 2 → Fin 3) (sOut : ReplacementState 2 3),
      let βBar : Fin 2 → Fin 3 → ℝ :=
        fun j n₀ ↦ totalPathGain (ξLoS j n₀) (βLoS j n₀) (βNLoS j n₀)
      let fBar : Fin 2 → Fin 3 → ℝ :=
        fun j n₀ ↦ auxFCorr (ricianRatio (βLoS j n₀) (βNLoS j n₀)) (ξLoS j n₀)
      let φBar : Fin 2 → Fin 2 → Fin 3 → ℝ :=
        fun j i n₀ ↦ spatialCorrFactor 2 2 1 0.5 0.5 (u j n₀) (u i n₀)
      let gBar : Fin 2 → Fin 2 → Fin 3 → ℝ := fun j i n₀ ↦
        auxG (ricianRatio (βLoS j n₀) (βNLoS j n₀))
          (ricianRatio (βLoS i n₀) (βNLoS i n₀)) (ξLoS j n₀) (ξLoS i n₀)
      let qBar : Fin 2 → Fin 2 → Fin 3 → ℝ := fun j i n₀ ↦
        auxQ (2 * 2) (ricianRatio (βLoS j n₀) (βNLoS j n₀))
          (ricianRatio (βLoS i n₀) (βNLoS i n₀)) (ξLoS j n₀) (ξLoS i n₀)
      (∀ n₀ : Fin (3 * 1), rCand n₀ ∈ maRegion (-3) 3 1 3) ∧
      (∀ k : Fin (1 * 2 * 1), tUE k ∈ ueRegion 10 20 (-4) 4 0 2) ∧
      (∀ (n₀ : Fin (3 * 1)) (k : Fin (1 * 2 * 1)), 10 ≤ ‖tUE k - rCand n₀‖) ∧
      IsSubarrayFarField 2 2 0.5 0.5 1 rCand tUE ∧
      IsXLMANearField 1 rCand tUE ∧
      (∀ k : Fin 2, 0 < ρ k ∧ ρ k ≤ 1) ∧
      (∀ k : Fin 2, 0 < PBar k) ∧
      (∀ (k : Fin 2) (n₀ : Fin 3),
        (ξLoS k n₀ = 0 ∨ ξLoS k n₀ = 1) ∧ 0 < βLoS k n₀ ∧ 0 < βNLoS k n₀) ∧
      (∃ k n₀, ξLoS k n₀ = 1) ∧
      (∀ k n₀, βLoS k n₀ = friisLoSPathGain 1 (rCand n₀) (tUE k)) ∧
      expectedActiveUsers ρ = 1 ∧
      IsTopNGridSet 2 ρ (topNGridSet 2 ρ) ∧
      topNGridSet 2 ρ = Finset.univ ∧
      (losReachableTopGrids ξLoS (topNGridSet 2 ρ)).Nonempty ∧
      χLP ∈ lpFeasibleSet 2 ξLoS (losReachableTopGrids ξLoS (topNGridSet 2 ρ)) ∧
      IsMaxOn (linearSurrogateWeightedSum (2 * 2) PBar ρ βBar fBar φBar gBar qBar)
        (lpFeasibleSet 2 ξLoS (losReachableTopGrids ξLoS (topNGridSet 2 ρ))) χLP ∧
      μInit = topNSelection 2 (Nat.le_succ 2) χLP ∧
      IsPlacementMatrix (placementMatrix ℝ μInit) ∧
      IsSelectionVec 2 (selectionVec (placementMatrix ℝ μInit)) ∧
      sOut = successiveReplacementAlg (2 * 2) PBar ρ βBar fBar φBar gBar qBar μInit ∧
      IsPlacementMatrix (placementMatrix ℝ sOut.μ) ∧
      IsSelectionVec 2 (selectionVec (placementMatrix ℝ sOut.μ)) ∧
      approxWeightedSumRate (2 * 2) PBar ρ βBar fBar φBar gBar qBar
          (selectionVec (placementMatrix ℝ μInit)) ≤
        approxWeightedSumRate (2 * 2) PBar ρ βBar fBar φBar gBar qBar
          (selectionVec (placementMatrix ℝ sOut.μ)) ∧
      0 < approxWeightedSumRate (2 * 2) PBar ρ βBar fBar φBar gBar qBar
          (selectionVec (placementMatrix ℝ sOut.μ)) ∧
      sOut.evals ≤ 2 * 3 := by
  intro rCand tUE u
  let ρ : Fin 2 → ℝ := ![3 / 5, 2 / 5]
  let PBar : Fin 2 → ℝ := ![100, 100]
  let ξLoS : Fin 2 → Fin 3 → ℝ := fun k n₀ ↦ if k = 0 ∧ n₀ = 0 then 1 else 0
  let βLoS : Fin 2 → Fin 3 → ℝ := fun k n₀ ↦ friisLoSPathGain 1 (rCand n₀) (tUE k)
  let βNLoS : Fin 2 → Fin 3 → ℝ :=
    fun k n₀ ↦ ricianNLoSPathGain ((1 / (4 * Real.pi)) ^ 2) 2 10 (rCand n₀) (tUE k)
  have hrMem : ∀ n₀ : Fin (3 * 1), rCand n₀ ∈ maRegion (-3) 3 1 3 := fun n₀ ↦
    maCandidatePos_mem_maRegion (yMin := -3) (yMax := 3) (zMin := 1) (zMax := 3)
      (by norm_num) (by norm_num) n₀
  have htMem : ∀ k : Fin (1 * 2 * 1), tUE k ∈ ueRegion 10 20 (-4) 4 0 2 := fun k ↦
    ueGridCenter_mem_ueRegion (xMin := 10) (xMax := 20) (yMin := -4) (yMax := 4)
      (zMin := 0) (zMax := 2) (by norm_num) (by norm_num) (by norm_num) k
  have hdist_ge : ∀ (n₀ : Fin (3 * 1)) (k : Fin (1 * 2 * 1)), 10 ≤ ‖tUE k - rCand n₀‖ :=
    fun n₀ k ↦ dist_ma_ue_ge_xMin (hrMem n₀) (htMem k)
  have hsubRay : rayleighDistance (subarrayAperture 2 2 0.5 0.5) 1 = 1 := by
    rw [rayleighDistance_def, subarrayAperture_def]
    have hsq : (((2 : ℕ) : ℝ) - 1) ^ 2 * 0.5 ^ 2 + (((2 : ℕ) : ℝ) - 1) ^ 2 * 0.5 ^ 2 = 1 / 2 := by
      norm_num
    rw [hsq, Real.sq_sqrt (by norm_num)]; norm_num
  have hfar : IsSubarrayFarField 2 2 0.5 0.5 1 rCand tUE := fun k n₀ ↦ by
    rw [hsubRay, norm_sub_rev]; linarith [hdist_ge n₀ k]
  have hxlmaAp : 4 ≤ xlmaAperture rCand := by
    have h02 := norm_sub_le_xlmaAperture rCand (0 : Fin (3 * 1)) (2 : Fin (3 * 1))
    have hnorm02 : (4 : ℝ) ≤ ‖rCand 0 - rCand 2‖ := by
      have hy : rCand 0 1 - rCand 2 1 = -4 := by
        simp only [rCand, maCandidatePos_one, maLinearEquiv_def, maStepY_def, Equiv.trans_apply,
          Equiv.prodComm_apply, finCongr_apply, Prod.fst_swap, finProdFinEquiv_symm_apply]
        norm_num
      have habs : (4 : ℝ) ≤ |rCand 0 1 - rCand 2 1| := by rw [hy]; norm_num
      exact le_trans habs (by
        simpa [PiLp.sub_apply, Real.norm_eq_abs] using
          PiLp.norm_apply_le (rCand 0 - rCand 2) (1 : Fin 3))
    exact le_trans hnorm02 h02
  have hxlmaRay : 32 ≤ rayleighDistance (xlmaAperture rCand) 1 := by
    rw [rayleighDistance_def]; nlinarith
  have hnear : IsXLMANearField 1 rCand tUE := by
    intro k n₀
    have hlt32 : ‖rCand n₀ - tUE k‖ < 32 := by
      have hsq_lt : ‖rCand n₀ - tUE k‖ ^ 2 < 32 ^ 2 := by
        have h0 : rCand n₀ 0 - tUE k 0 = -15 := by
          have hk1 : (ueLinearEquiv 1 2 1 k).1 = 0 := Fin.eq_zero _
          simp only [rCand, tUE, maCandidatePos_zero, ueGridCenter_zero, hk1, ueStepX_def]
          norm_num
        have h1 : |rCand n₀ 1 - tUE k 1| ≤ 7 := by
          have hr1 := (mem_maRegion_iff _ _ _ _ _).mp (hrMem n₀)
          have ht1 := (mem_ueRegion_iff _ _ _ _ _ _ _).mp (htMem k)
          exact abs_le.mpr ⟨by linarith [hr1.2.1, ht1.2.2.1], by linarith [hr1.2.2.1, ht1.2.1]⟩
        have h2 : |rCand n₀ 2 - tUE k 2| ≤ 3 := by
          have hr2 := (mem_maRegion_iff _ _ _ _ _).mp (hrMem n₀)
          have ht2 := (mem_ueRegion_iff _ _ _ _ _ _ _).mp (htMem k)
          exact abs_le.mpr ⟨by linarith [hr2.2.2.1, ht2.2.2.2.2],
            by linarith [hr2.2.2.2, ht2.2.2.2.1]⟩
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_three, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        have hs1 : (rCand n₀ 1 - tUE k 1) ^ 2 ≤ 49 := by
          nlinarith [abs_nonneg (rCand n₀ 1 - tUE k 1), sq_abs (rCand n₀ 1 - tUE k 1)]
        have hs2 : (rCand n₀ 2 - tUE k 2) ^ 2 ≤ 9 := by
          nlinarith [abs_nonneg (rCand n₀ 2 - tUE k 2), sq_abs (rCand n₀ 2 - tUE k 2)]
        rw [h0]; norm_num; linarith
      nlinarith [norm_nonneg (rCand n₀ - tUE k)]
    exact lt_of_lt_of_le hlt32 hxlmaRay
  have hρ : ∀ k : Fin 2, 0 < ρ k ∧ ρ k ≤ 1 := fun k ↦ by
    fin_cases k <;> simp [ρ] <;> norm_num
  have hPBar : ∀ k : Fin 2, 0 < PBar k := fun k ↦ by
    fin_cases k <;> simp [PBar]
  have hξ : ∀ (k : Fin 2) (n₀ : Fin 3), ξLoS k n₀ = 0 ∨ ξLoS k n₀ = 1 := fun k n₀ ↦ by
    dsimp [ξLoS]; split_ifs <;> simp
  have hβPos : ∀ (k : Fin 2) (n₀ : Fin 3), 0 < βLoS k n₀ ∧ 0 < βNLoS k n₀ := by
    intro k n₀
    have hd : (0 : ℝ) < ‖tUE k - rCand n₀‖ := by linarith [hdist_ge n₀ k]
    have hd' : (0 : ℝ) < ‖rCand n₀ - tUE k‖ := by rw [norm_sub_rev]; exact hd
    refine ⟨?_, ?_⟩
    · dsimp [βLoS]; rw [friisLoSPathGain_def]
      exact sq_pos_of_pos (div_pos one_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hd))
    · dsimp [βNLoS]; rw [ricianNLoSPathGain_def]
      exact div_pos (mul_pos (sq_pos_of_pos (div_pos one_pos (mul_pos (by norm_num) Real.pi_pos)))
        (Real.rpow_pos_of_pos hd' _)) (by norm_num)
  have htopN_univ : topNGridSet 2 ρ = Finset.univ := by
    have hcard := (isTopNGridSet_topNGridSet 2 ρ).2.1
    have hfilt : (Finset.univ.filter fun k : Fin 2 ↦ 0 < ρ k) = Finset.univ := by
      ext k; simp [(hρ k).1]
    rw [hfilt, Finset.card_univ, Fintype.card_fin, min_self] at hcard
    exact Finset.eq_univ_of_card _ (by simpa using hcard)
  have hreach_ne : (losReachableTopGrids ξLoS (topNGridSet 2 ρ)).Nonempty :=
    ⟨0, (mem_losReachableTopGrids_iff ξLoS (topNGridSet 2 ρ) 0).mpr
      ⟨htopN_univ ▸ Finset.mem_univ 0, by simp [ξLoS]⟩⟩
  have hβBar_pos : ∀ j n₀, 0 < totalPathGain (ξLoS j n₀) (βLoS j n₀) (βNLoS j n₀) :=
    fun j n₀ ↦ by
      rw [totalPathGain_def]
      rcases hξ j n₀ with h0 | h1
      · rw [h0, zero_mul, zero_add]; exact (hβPos j n₀).2
      · rw [h1, one_mul]; exact add_pos (hβPos j n₀).1 (hβPos j n₀).2
  have hfBar_pos :
      ∀ j n₀, 0 < auxFCorr (ricianRatio (βLoS j n₀) (βNLoS j n₀)) (ξLoS j n₀) :=
    fun j n₀ ↦ by
      rw [auxFCorr_def, ricianRatio_def]
      have hκ : 0 < βLoS j n₀ / βNLoS j n₀ := div_pos (hβPos j n₀).1 (hβPos j n₀).2
      rcases hξ j n₀ with h0 | h1
      · rw [h0]; norm_num
      · rw [h1]; positivity
  have hφBar_nn : ∀ j i n₀, 0 ≤ spatialCorrFactor 2 2 1 0.5 0.5 (u j n₀) (u i n₀) :=
    fun j i n₀ ↦ spatialCorrFactor_nonneg 2 2 1 0.5 0.5 (u j n₀) (u i n₀)
  have hgBar_nn : ∀ j i n₀, 0 ≤ auxG (ricianRatio (βLoS j n₀) (βNLoS j n₀))
      (ricianRatio (βLoS i n₀) (βNLoS i n₀)) (ξLoS j n₀) (ξLoS i n₀) := fun j i n₀ ↦ by
    rw [auxG_def, ricianRatio_def, ricianRatio_def]
    have hκj : 0 < βLoS j n₀ / βNLoS j n₀ := div_pos (hβPos j n₀).1 (hβPos j n₀).2
    have hκi : 0 < βLoS i n₀ / βNLoS i n₀ := div_pos (hβPos i n₀).1 (hβPos i n₀).2
    rcases hξ j n₀ with hj | hj <;> rcases hξ i n₀ with hi | hi <;>
      rw [hj, hi] <;> positivity
  have hqBar_nn : ∀ j i n₀, 0 ≤ auxQ (2 * 2) (ricianRatio (βLoS j n₀) (βNLoS j n₀))
      (ricianRatio (βLoS i n₀) (βNLoS i n₀)) (ξLoS j n₀) (ξLoS i n₀) := fun j i n₀ ↦ by
    rw [auxQ_def, ricianRatio_def, ricianRatio_def]
    have hκj : 0 < βLoS j n₀ / βNLoS j n₀ := div_pos (hβPos j n₀).1 (hβPos j n₀).2
    have hκi : 0 < βLoS i n₀ / βNLoS i n₀ := div_pos (hβPos i n₀).1 (hβPos i n₀).2
    rcases hξ j n₀ with hj | hj <;> rcases hξ i n₀ with hi | hi <;>
      rw [hj, hi] <;> positivity
  rcases lp_topN_alg1_witness_aux PBar ρ ξLoS
      (fun j n₀ ↦ totalPathGain (ξLoS j n₀) (βLoS j n₀) (βNLoS j n₀))
      (fun j n₀ ↦ auxFCorr (ricianRatio (βLoS j n₀) (βNLoS j n₀)) (ξLoS j n₀))
      (fun j i n₀ ↦ spatialCorrFactor 2 2 1 0.5 0.5 (u j n₀) (u i n₀))
      (fun j i n₀ ↦ auxG (ricianRatio (βLoS j n₀) (βNLoS j n₀))
        (ricianRatio (βLoS i n₀) (βNLoS i n₀)) (ξLoS j n₀) (ξLoS i n₀))
      (fun j i n₀ ↦ auxQ (2 * 2) (ricianRatio (βLoS j n₀) (βNLoS j n₀))
        (ricianRatio (βLoS i n₀) (βNLoS i n₀)) (ξLoS j n₀) (ξLoS i n₀))
      (fun k ↦ (hρ k).1) hPBar hξ hβBar_pos hfBar_pos hφBar_nn hgBar_nn hqBar_nn with
    ⟨χLP, μInit, sOut, hχLP_mem, hχLP_max, hμ_eq, hΦInit, hχInit, hsOut_eq, hΦOut, hχOut,
      hmono, hpos, hevals⟩
  exact ⟨ρ, PBar, ξLoS, βLoS, βNLoS, χLP, μInit, sOut, hrMem, htMem, hdist_ge, hfar, hnear,
    hρ, hPBar, fun k n₀ ↦ ⟨hξ k n₀, hβPos k n₀⟩, ⟨0, 0, by simp [ξLoS]⟩, fun _ _ ↦ rfl,
    by simp [expectedActiveUsers_def, Fin.sum_univ_two, ρ]; norm_num,
    isTopNGridSet_topNGridSet 2 ρ, htopN_univ, hreach_ne, hχLP_mem, hχLP_max, hμ_eq,
    hΦInit, hχInit, hsOut_eq, hΦOut, hχOut, hmono, hpos, hevals⟩

end SimulationAndBounds

end Papers.arxiv_2506_02735
