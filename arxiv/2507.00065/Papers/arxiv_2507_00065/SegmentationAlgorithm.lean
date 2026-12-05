module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James C. Hateley, "Segmentation-Based
   Regression for Quantum Neural Networks", arXiv:2507.00065 (v1),
   https://arxiv.org/abs/2507.00065. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00065.DigitLattice

/-!
# Segmentation–Elimination Algorithm and Complexity Analysis

Formalizes Sections 3.1 (`3.tex:10-41`: `digitNeighborhood`, `IsGreedyDigitStep`,
`greedyDigitStep`, `greedyScheduleSweep`, `layerOfStep`, `algorithm1LayerStep`,
`algorithm1Trajectory`, `algorithm1Output`, `algorithm1ParallelLayerStep`) and 3.3 (`3.tex:213-256`,
Prop. 2: `totalForwardCost`, `totalForwardCostNat`, `totalForwardCost_le_of_resolution`,
`totalForwardCost_le_O_Mdw_div_delta`) of *Segmentation-Based Regression for Quantum Neural
Networks* (James C. Hateley, `arXiv:2507.00065v1`), proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2507_00065

attribute [local instance] Classical.propDecidable

/-! ### 1. Digitwise Optimization Framework and Algorithm 1 (Section 3.1) -/

/-- The digitwise neighborhood `{vecDigitEval (δ_{k,i}^{(j)}(y)) | j ∈ C}` in `ℝ^M`. -/
noncomputable def digitNeighborhood (M b n m : ℕ) (k : Fin M) (i : ℤ) (C : Finset ℕ)
    (y : Fin M → ℤ → ℕ) : Finset (EuclideanSpace ℝ (Fin M)) :=
  C.image (fun j ↦ vecDigitEval M b n m (perturbDigitTable k i j y))
theorem digitNeighborhood_def (M b n m : ℕ) (k : Fin M) (i : ℤ) (C : Finset ℕ)
    (y : Fin M → ℤ → ℕ) : digitNeighborhood M b n m k i C y =
      C.image (fun j ↦ vecDigitEval M b n m (perturbDigitTable k i j y)) := by rfl

@[simp, grind =] theorem mem_digitNeighborhood {M b n m : ℕ} {k : Fin M} {i : ℤ} {C : Finset ℕ}
    {y : Fin M → ℤ → ℕ} {v : EuclideanSpace ℝ (Fin M)} : v ∈ digitNeighborhood M b n m k i C y ↔
      ∃ j ∈ C, vecDigitEval M b n m (perturbDigitTable k i j y) = v := Finset.mem_image

theorem digitNeighborhood_subset_segmentedSpace {M b n m : ℕ} {k : Fin M} {i : ℤ}
    (hi : i ∈ digitIndices n m) {C : Finset ℕ} (hC : ∀ j ∈ C, j < b)
    {y : Fin M → ℤ → ℕ} (hy : IsValidVecDigits M b n m y) :
    digitNeighborhood M b n m k i C y ⊆ segmentedSpace M b n m := by
  intro v hv; rcases mem_digitNeighborhood.mp hv with ⟨j, hjC, rfl⟩
  rw [segmentedSpace_def, Finset.mem_image]
  exact ⟨perturbDigitTable k i j y,
    mem_validVecDigitFinset.mpr (hy.perturbDigitTable k hi (hC j hjC)), rfl⟩

/-- Relational specification of a single-digit greedy update at `(k, i)` over `C`. -/
def IsGreedyDigitStep {M : ℕ} (L_obj : (Fin M → ℤ → ℕ) → ℝ) (k : Fin M) (i : ℤ)
    (C : Finset ℕ) (y y' : Fin M → ℤ → ℕ) : Prop :=
  ∃ j_star ∈ C, y' = perturbDigitTable k i j_star y ∧
    ∀ j ∈ C, L_obj y' ≤ L_obj (perturbDigitTable k i j y)
theorem isGreedyDigitStep_iff {M : ℕ} {L_obj : (Fin M → ℤ → ℕ) → ℝ} {k : Fin M} {i : ℤ}
    {C : Finset ℕ} {y y' : Fin M → ℤ → ℕ} : IsGreedyDigitStep L_obj k i C y y' ↔
      ∃ j_star ∈ C, y' = perturbDigitTable k i j_star y ∧
        ∀ j ∈ C, L_obj y' ≤ L_obj (perturbDigitTable k i j y) := Iff.rfl

/-- Single-digit greedy update operator selecting a minimizer `j_star ∈ C` when `C.Nonempty`. -/
noncomputable def greedyDigitStep {M : ℕ} (L_obj : (Fin M → ℤ → ℕ) → ℝ) (k : Fin M) (i : ℤ)
    (C : Finset ℕ) (y : Fin M → ℤ → ℕ) : Fin M → ℤ → ℕ :=
  if hC : C.Nonempty then
    perturbDigitTable k i
      (Finset.exists_min_image C (fun j ↦ L_obj (perturbDigitTable k i j y)) hC).choose y
  else y
theorem greedyDigitStep_def {M : ℕ} (L_obj : (Fin M → ℤ → ℕ) → ℝ) (k : Fin M) (i : ℤ)
    (C : Finset ℕ) (y : Fin M → ℤ → ℕ) : greedyDigitStep L_obj k i C y = if hC : C.Nonempty then
      perturbDigitTable k i
        (Finset.exists_min_image C (fun j ↦ L_obj (perturbDigitTable k i j y)) hC).choose y
    else y := by rfl

theorem isGreedyDigitStep_greedyDigitStep {M : ℕ} (L_obj : (Fin M → ℤ → ℕ) → ℝ)
    (k : Fin M) (i : ℤ) {C : Finset ℕ} (hC : C.Nonempty) (y : Fin M → ℤ → ℕ) :
    IsGreedyDigitStep L_obj k i C y (greedyDigitStep L_obj k i C y) := by
  simp only [greedyDigitStep_def, hC, ↓reduceDIte]
  set h_min := Finset.exists_min_image C (fun j ↦ L_obj (perturbDigitTable k i j y)) hC
  exact ⟨h_min.choose, h_min.choose_spec.1, rfl, h_min.choose_spec.2⟩

theorem greedyDigitStep_eq_of_unique_min {M : ℕ} (L_obj : (Fin M → ℤ → ℕ) → ℝ)
    (k : Fin M) (i : ℤ) {C : Finset ℕ} {j_star : ℕ} (hj_mem : j_star ∈ C)
    (y : Fin M → ℤ → ℕ) (h_strict : ∀ j ∈ C, j ≠ j_star →
      L_obj (perturbDigitTable k i j_star y) < L_obj (perturbDigitTable k i j y)) :
    greedyDigitStep L_obj k i C y = perturbDigitTable k i j_star y := by
  rcases isGreedyDigitStep_greedyDigitStep L_obj k i ⟨j_star, hj_mem⟩ y with ⟨j', hj', h_eq, h_le⟩
  rw [h_eq]; by_cases h_same : j' = j_star
  · rw [h_same]
  · have h1 := h_le j_star hj_mem; rw [h_eq] at h1
    exact absurd (h_strict j' hj' h_same) (not_lt_of_ge h1)

theorem IsValidVecDigits.of_isGreedyDigitStep {M b n m : ℕ}
    {L_obj : (Fin M → ℤ → ℕ) → ℝ} {k : Fin M} {i : ℤ} (hi : i ∈ digitIndices n m)
    {C : Finset ℕ} (hC : ∀ j ∈ C, j < b) {y y' : Fin M → ℤ → ℕ}
    (hy : IsValidVecDigits M b n m y) (h_step : IsGreedyDigitStep L_obj k i C y y') :
    IsValidVecDigits M b n m y' := by
  rcases h_step with ⟨j_star, hjC, rfl, _⟩; exact hy.perturbDigitTable k hi (hC j_star hjC)

theorem greedyDigitStep_apply_of_ne {M : ℕ} (L_obj : (Fin M → ℤ → ℕ) → ℝ)
    {k k' : Fin M} {i i' : ℤ} (hne : (k', i') ≠ (k, i)) (C : Finset ℕ) (y : Fin M → ℤ → ℕ) :
    greedyDigitStep L_obj k i C y k' i' = y k' i' := by
  by_cases hC : C.Nonempty
  · rcases isGreedyDigitStep_greedyDigitStep L_obj k i hC y with ⟨j_star, _, h_eq, _⟩
    rw [h_eq]; by_cases hk : k' = k
    · rw [hk, perturbDigitTable_of_ne_idx k (fun h ↦ hne (Prod.ext hk h))]
    · exact perturbDigitTable_of_ne_comp hk i i' j_star y
  · simp [greedyDigitStep_def, hC]

theorem IsValidVecDigits.greedyDigitStep {M b n m : ℕ} {L_obj : (Fin M → ℤ → ℕ) → ℝ}
    {k : Fin M} {i : ℤ} (hi : i ∈ digitIndices n m) {C : Finset ℕ} (hC : ∀ j ∈ C, j < b)
    {y : Fin M → ℤ → ℕ} (hy : IsValidVecDigits M b n m y) :
    IsValidVecDigits M b n m (Papers.arxiv_2507_00065.greedyDigitStep L_obj k i C y) := by
  by_cases hne : C.Nonempty
  · exact hy.of_isGreedyDigitStep hi hC (isGreedyDigitStep_greedyDigitStep L_obj k i hne y)
  · simp [greedyDigitStep_def, hne, hy]

/-- Multi-step greedy sweep executing `greedyDigitStep` sequentially along `(k, i)` pairs. -/
noncomputable def greedyScheduleSweep {M : ℕ} (L_obj : (Fin M → ℤ → ℕ) → ℝ)
    (C : Fin M → ℤ → Finset ℕ) (schedule : List (Fin M × ℤ)) (y₀ : Fin M → ℤ → ℕ) :
    Fin M → ℤ → ℕ :=
  schedule.foldl (fun y p ↦ greedyDigitStep L_obj p.1 p.2 (C p.1 p.2) y) y₀
theorem greedyScheduleSweep_def {M : ℕ} (L_obj : (Fin M → ℤ → ℕ) → ℝ) (C : Fin M → ℤ → Finset ℕ)
    (schedule : List (Fin M × ℤ)) (y₀ : Fin M → ℤ → ℕ) : greedyScheduleSweep L_obj C schedule y₀ =
      schedule.foldl (fun y p ↦ greedyDigitStep L_obj p.1 p.2 (C p.1 p.2) y) y₀ := by rfl
@[simp, grind =] theorem greedyScheduleSweep_nil {M : ℕ} (L_obj : (Fin M → ℤ → ℕ) → ℝ)
    (C : Fin M → ℤ → Finset ℕ) (y₀ : Fin M → ℤ → ℕ) :
    greedyScheduleSweep L_obj C [] y₀ = y₀ := by rfl
@[simp, grind =] theorem greedyScheduleSweep_cons {M : ℕ} (L_obj : (Fin M → ℤ → ℕ) → ℝ)
    (C : Fin M → ℤ → Finset ℕ) (p : Fin M × ℤ) (s : List (Fin M × ℤ)) (y₀ : Fin M → ℤ → ℕ) :
    greedyScheduleSweep L_obj C (p :: s) y₀ =
      greedyScheduleSweep L_obj C s (greedyDigitStep L_obj p.1 p.2 (C p.1 p.2) y₀) := by rfl

theorem greedyScheduleSweep_append {M : ℕ} (L_obj : (Fin M → ℤ → ℕ) → ℝ)
    (C : Fin M → ℤ → Finset ℕ) (s₁ s₂ : List (Fin M × ℤ)) (y₀ : Fin M → ℤ → ℕ) :
    greedyScheduleSweep L_obj C (s₁ ++ s₂) y₀ =
      greedyScheduleSweep L_obj C s₂ (greedyScheduleSweep L_obj C s₁ y₀) := by
  simp [greedyScheduleSweep_def, List.foldl_append]

/-- The coarse-to-fine digit layer index `i = n - ℓ` at outer iteration `ℓ` of Algorithm 1. -/
def layerOfStep (n ℓ : ℕ) : ℤ := (n : ℤ) - (ℓ : ℤ)
theorem layerOfStep_def (n ℓ : ℕ) : layerOfStep n ℓ = (n : ℤ) - (ℓ : ℤ) := by rfl
@[simp, grind =] theorem layerOfStep_zero (n : ℕ) : layerOfStep n 0 = (n : ℤ) := by
  simp [layerOfStep]

theorem layerOfStep_mem_digitIndices {n m ℓ : ℕ} (hℓ : ℓ < digitDepth n m) :
    layerOfStep n ℓ ∈ digitIndices n m := by
  rw [layerOfStep, mem_digitIndices]; rw [digitDepth_def] at hℓ; omega

/-- Sequential component sweep across `List.finRange M` at layer `i` (Algorithm 1, `3.tex:30-38`).
-/
noncomputable def algorithm1LayerStep {M : ℕ} (L_obj : (Fin M → ℤ → ℕ) → ℝ)
    (C : Fin M → ℤ → Finset ℕ) (i : ℤ) (y : Fin M → ℤ → ℕ) : Fin M → ℤ → ℕ :=
  (List.finRange M).foldl (fun y' k ↦ greedyDigitStep L_obj k i (C k i) y') y
theorem algorithm1LayerStep_def {M : ℕ} (L_obj : (Fin M → ℤ → ℕ) → ℝ)
    (C : Fin M → ℤ → Finset ℕ) (i : ℤ) (y : Fin M → ℤ → ℕ) : algorithm1LayerStep L_obj C i y =
      (List.finRange M).foldl (fun y' k ↦ greedyDigitStep L_obj k i (C k i) y') y := by rfl

/-- Outer coarse-to-fine trajectory `y^{(ℓ)}` of Algorithm 1 after `ℓ` layer sweeps from `y₀`. -/
noncomputable def algorithm1Trajectory {M : ℕ} (L_obj : (Fin M → ℤ → ℕ) → ℝ)
    (C : Fin M → ℤ → Finset ℕ) (n : ℕ) : ℕ → (Fin M → ℤ → ℕ) → (Fin M → ℤ → ℕ)
  | 0, y₀ => y₀
  | ℓ + 1, y₀ =>
    algorithm1LayerStep L_obj C (layerOfStep n ℓ) (algorithm1Trajectory L_obj C n ℓ y₀)
@[simp, grind =] theorem algorithm1Trajectory_zero {M : ℕ} (L_obj : (Fin M → ℤ → ℕ) → ℝ)
    (C : Fin M → ℤ → Finset ℕ) (n : ℕ) (y₀ : Fin M → ℤ → ℕ) :
    algorithm1Trajectory L_obj C n 0 y₀ = y₀ := by rfl
@[simp, grind =] theorem algorithm1Trajectory_succ {M : ℕ} (L_obj : (Fin M → ℤ → ℕ) → ℝ)
    (C : Fin M → ℤ → Finset ℕ) (n ℓ : ℕ) (y₀ : Fin M → ℤ → ℕ) :
    algorithm1Trajectory L_obj C n (ℓ + 1) y₀ = algorithm1LayerStep L_obj C (layerOfStep n ℓ)
      (algorithm1Trajectory L_obj C n ℓ y₀) := by rfl

/-- Final output `y_tilde = y^{(d)}` of Algorithm 1 after `d = digitDepth n m` sweeps from `0`. -/
noncomputable def algorithm1Output {M : ℕ} (L_obj : (Fin M → ℤ → ℕ) → ℝ)
    (C : Fin M → ℤ → Finset ℕ) (n m : ℕ) : Fin M → ℤ → ℕ :=
  algorithm1Trajectory L_obj C n (digitDepth n m) (fun _ _ ↦ 0)
theorem algorithm1Output_def {M : ℕ} (L_obj : (Fin M → ℤ → ℕ) → ℝ) (C : Fin M → ℤ → Finset ℕ)
    (n m : ℕ) : algorithm1Output L_obj C n m =
      algorithm1Trajectory L_obj C n (digitDepth n m) (fun _ _ ↦ 0) := by rfl

theorem algorithm1LayerStep_eq_greedyScheduleSweep {M : ℕ} (L_obj : (Fin M → ℤ → ℕ) → ℝ)
    (C : Fin M → ℤ → Finset ℕ) (i : ℤ) (y : Fin M → ℤ → ℕ) : algorithm1LayerStep L_obj C i y =
      greedyScheduleSweep L_obj C ((List.finRange M).map (fun k ↦ (k, i))) y := by
  rw [algorithm1LayerStep_def, greedyScheduleSweep_def, List.foldl_map]

theorem algorithm1Trajectory_eq_greedyScheduleSweep {M : ℕ} (L_obj : (Fin M → ℤ → ℕ) → ℝ)
    (C : Fin M → ℤ → Finset ℕ) (n d : ℕ) (y₀ : Fin M → ℤ → ℕ) :
    algorithm1Trajectory L_obj C n d y₀ = greedyScheduleSweep L_obj C
      ((List.range d).flatMap (fun ℓ ↦ (List.finRange M).map (fun k ↦ (k, layerOfStep n ℓ))))
      y₀ := by
  induction d with
  | zero => simp
  | succ d ih => rw [algorithm1Trajectory_succ, ih, List.range_succ, List.flatMap_append,
      List.flatMap_singleton, greedyScheduleSweep_append,
      algorithm1LayerStep_eq_greedyScheduleSweep]

theorem algorithm1Output_eq_greedyScheduleSweep {M : ℕ} (L_obj : (Fin M → ℤ → ℕ) → ℝ)
    (C : Fin M → ℤ → Finset ℕ) (n m : ℕ) : algorithm1Output L_obj C n m =
      greedyScheduleSweep L_obj C ((List.range (digitDepth n m)).flatMap
        (fun ℓ ↦ (List.finRange M).map (fun k ↦ (k, layerOfStep n ℓ)))) (fun _ _ ↦ 0) :=
  algorithm1Trajectory_eq_greedyScheduleSweep L_obj C n (digitDepth n m) (fun _ _ ↦ 0)

private theorem foldl_greedyDigitStep_valid {M b n m : ℕ} (L_obj : (Fin M → ℤ → ℕ) → ℝ)
    (C : Fin M → ℤ → Finset ℕ) {i : ℤ} (hi : i ∈ digitIndices n m)
    (hC : ∀ k : Fin M, ∀ j ∈ C k i, j < b) : ∀ (ks : List (Fin M)) {y : Fin M → ℤ → ℕ},
      IsValidVecDigits M b n m y →
      IsValidVecDigits M b n m (ks.foldl (fun y' k ↦ greedyDigitStep L_obj k i (C k i) y') y)
  | [], _, hy => hy
  | k :: ks, _, hy => foldl_greedyDigitStep_valid L_obj C hi hC ks (hy.greedyDigitStep hi (hC k))

theorem IsValidVecDigits.algorithm1LayerStep {M b n m : ℕ} {L_obj : (Fin M → ℤ → ℕ) → ℝ}
    {C : Fin M → ℤ → Finset ℕ} {i : ℤ} (hi : i ∈ digitIndices n m)
    (hC : ∀ k : Fin M, ∀ j ∈ C k i, j < b) {y : Fin M → ℤ → ℕ} (hy : IsValidVecDigits M b n m y) :
    IsValidVecDigits M b n m (Papers.arxiv_2507_00065.algorithm1LayerStep L_obj C i y) :=
  foldl_greedyDigitStep_valid L_obj C hi hC (List.finRange M) hy

theorem IsValidVecDigits.algorithm1Trajectory {M b n m : ℕ} {L_obj : (Fin M → ℤ → ℕ) → ℝ}
    {C : Fin M → ℤ → Finset ℕ} (hC : ∀ k : Fin M, ∀ i ∈ digitIndices n m, ∀ j ∈ C k i, j < b) :
    ∀ {ℓ : ℕ}, ℓ ≤ digitDepth n m → ∀ {y₀ : Fin M → ℤ → ℕ}, IsValidVecDigits M b n m y₀ →
      IsValidVecDigits M b n m (Papers.arxiv_2507_00065.algorithm1Trajectory L_obj C n ℓ y₀)
  | 0, _, _, hy₀ => hy₀
  | ℓ + 1, hℓ, _, hy₀ => by
    have hi := layerOfStep_mem_digitIndices (n := n) (m := m) (ℓ := ℓ) (by omega)
    exact (IsValidVecDigits.algorithm1Trajectory hC (by omega) hy₀).algorithm1LayerStep hi
      (fun k ↦ hC k _ hi)

theorem IsValidVecDigits.algorithm1Output {M b n m : ℕ} (hb : 1 ≤ b)
    (L_obj : (Fin M → ℤ → ℕ) → ℝ) {C : Fin M → ℤ → Finset ℕ}
    (hC : ∀ k : Fin M, ∀ i ∈ digitIndices n m, ∀ j ∈ C k i, j < b) :
    IsValidVecDigits M b n m (Papers.arxiv_2507_00065.algorithm1Output L_obj C n m) :=
  IsValidVecDigits.algorithm1Trajectory hC le_rfl (isValidVecDigits_zero hb n m)

private theorem foldl_greedyDigitStep_apply_of_ne {M : ℕ} (L_obj : (Fin M → ℤ → ℕ) → ℝ)
    (C : Fin M → ℤ → Finset ℕ) (i : ℤ) (k' : Fin M) {i' : ℤ} (hi' : i' ≠ i) :
    ∀ (ks : List (Fin M)) (y : Fin M → ℤ → ℕ),
      (ks.foldl (fun y' k ↦ greedyDigitStep L_obj k i (C k i) y') y) k' i' = y k' i'
  | [], _ => rfl
  | k :: ks, y => by
    rw [List.foldl_cons, foldl_greedyDigitStep_apply_of_ne L_obj C i k' hi' ks]
    exact greedyDigitStep_apply_of_ne L_obj (fun h ↦ hi' (congr_arg Prod.snd h)) (C k i) y

private theorem foldl_greedyDigitStep_le {M : ℕ} (L_obj : (Fin M → ℤ → ℕ) → ℝ)
    (C : Fin M → ℤ → Finset ℕ) (i : ℤ) : ∀ (ks : List (Fin M)), ks.Nodup →
      ∀ (y : Fin M → ℤ → ℕ), (∀ k ∈ ks, y k i ∈ C k i) →
        L_obj (ks.foldl (fun y' k ↦ greedyDigitStep L_obj k i (C k i) y') y) ≤ L_obj y
  | [], _, _, _ => le_rfl
  | k :: ks, hnodup, y, hy => by
    rw [List.nodup_cons] at hnodup; have hk_mem := hy k List.mem_cons_self
    have h_step : L_obj (greedyDigitStep L_obj k i (C k i) y) ≤ L_obj y := by
      rcases isGreedyDigitStep_greedyDigitStep L_obj k i ⟨y k i, hk_mem⟩ y with ⟨_, _, _, h_min⟩
      simpa [perturbDigitTable_self] using h_min (y k i) hk_mem
    have hy_rest : ∀ k' ∈ ks, greedyDigitStep L_obj k i (C k i) y k' i ∈ C k' i := fun k' hk' ↦ by
      have hne : k' ≠ k := fun h ↦ hnodup.1 (h ▸ hk')
      rw [greedyDigitStep_apply_of_ne L_obj (fun h ↦ hne (congr_arg Prod.fst h))]
      exact hy k' (List.mem_cons_of_mem k hk')
    exact le_trans (foldl_greedyDigitStep_le L_obj C i ks hnodup.2 _ hy_rest) h_step

theorem algorithm1LayerStep_le {M : ℕ} (L_obj : (Fin M → ℤ → ℕ) → ℝ)
    (C : Fin M → ℤ → Finset ℕ) (i : ℤ) {y : Fin M → ℤ → ℕ} (hy : ∀ k : Fin M, y k i ∈ C k i) :
    L_obj (algorithm1LayerStep L_obj C i y) ≤ L_obj y :=
  foldl_greedyDigitStep_le L_obj C i (List.finRange M) (List.nodup_finRange M) y (fun k _ ↦ hy k)

theorem algorithm1Trajectory_apply_layerOfStep_of_le {M : ℕ} (L_obj : (Fin M → ℤ → ℕ) → ℝ)
    (C : Fin M → ℤ → Finset ℕ) (n : ℕ) (y₀ : Fin M → ℤ → ℕ) (k : Fin M) {t ℓ : ℕ} (htℓ : t ≤ ℓ) :
    algorithm1Trajectory L_obj C n t y₀ k (layerOfStep n ℓ) = y₀ k (layerOfStep n ℓ) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [algorithm1Trajectory_succ, algorithm1LayerStep_def]
    have hne : layerOfStep n ℓ ≠ layerOfStep n t := by
      rw [layerOfStep_def, layerOfStep_def]; omega
    rw [foldl_greedyDigitStep_apply_of_ne L_obj C (layerOfStep n t) k hne]
    exact ih (Nat.le_of_succ_le htℓ)

theorem algorithm1Trajectory_antitone {M : ℕ} (L_obj : (Fin M → ℤ → ℕ) → ℝ)
    (C : Fin M → ℤ → Finset ℕ) (n m : ℕ) {y₀ : Fin M → ℤ → ℕ}
    (hy₀ : ∀ k : Fin M, ∀ ℓ < digitDepth n m, y₀ k (layerOfStep n ℓ) ∈ C k (layerOfStep n ℓ)) :
    (∀ ℓ < digitDepth n m, L_obj (algorithm1Trajectory L_obj C n (ℓ + 1) y₀) ≤
      L_obj (algorithm1Trajectory L_obj C n ℓ y₀)) ∧
    (∀ ℓ₁ ℓ₂, ℓ₁ ≤ ℓ₂ → ℓ₂ ≤ digitDepth n m → L_obj (algorithm1Trajectory L_obj C n ℓ₂ y₀) ≤
      L_obj (algorithm1Trajectory L_obj C n ℓ₁ y₀)) := by
  have h_one : ∀ ℓ < digitDepth n m, L_obj (algorithm1Trajectory L_obj C n (ℓ + 1) y₀) ≤
      L_obj (algorithm1Trajectory L_obj C n ℓ y₀) := fun ℓ hℓ ↦ by
    rw [algorithm1Trajectory_succ]; refine algorithm1LayerStep_le L_obj C _ (fun k ↦ ?_)
    rw [algorithm1Trajectory_apply_layerOfStep_of_le L_obj C n y₀ k le_rfl]; exact hy₀ k ℓ hℓ
  refine ⟨h_one, fun ℓ₁ ℓ₂ h12 h2d ↦ ?_⟩
  induction ℓ₂ with
  | zero => simp [Nat.le_zero.mp h12]
  | succ s ih =>
    rcases Nat.of_le_succ h12 with hle | rfl
    · exact le_trans (h_one s (by omega)) (ih hle (by omega))
    · exact le_rfl

/-- Parallel Jacobi variant of the Algorithm 1 layer step (`3.tex:36`, `eq:III.1-argmin`). -/
noncomputable def algorithm1ParallelLayerStep {M : ℕ} (L_obj : (Fin M → ℤ → ℕ) → ℝ)
    (C : Fin M → ℤ → Finset ℕ) (i : ℤ) (y : Fin M → ℤ → ℕ) : Fin M → ℤ → ℕ :=
  fun k i' ↦ if i' = i then greedyDigitStep L_obj k i (C k i) y k i else y k i'
theorem algorithm1ParallelLayerStep_def {M : ℕ} (L_obj : (Fin M → ℤ → ℕ) → ℝ)
    (C : Fin M → ℤ → Finset ℕ) (i : ℤ) (y : Fin M → ℤ → ℕ) :
    algorithm1ParallelLayerStep L_obj C i y =
      fun k i' ↦ if i' = i then greedyDigitStep L_obj k i (C k i) y k i else y k i' := by rfl

private theorem choose_congr_pred {α : Sort*} {p₁ p₂ : α → Prop}
    (hp : p₁ = p₂) (h₁ : ∃ a, p₁ a) (h₂ : ∃ a, p₂ a) :
    Classical.choose h₁ = Classical.choose h₂ := by cases hp; rfl

private theorem greedyDigitStep_eq_of_component_agree {M : ℕ} {L_obj : (Fin M → ℤ → ℕ) → ℝ}
    {c₀ : ℝ} {ψ : Fin M → (ℤ → ℕ) → ℝ} (hL : ∀ y, L_obj y = c₀ + ∑ k : Fin M, ψ k (y k))
    (k : Fin M) (i : ℤ) (C : Finset ℕ) {y₁ y₂ : Fin M → ℤ → ℕ} (hy : y₁ k = y₂ k) :
    greedyDigitStep L_obj k i C y₁ k i = greedyDigitStep L_obj k i C y₂ k i := by
  by_cases hC : C.Nonempty
  · simp only [greedyDigitStep_def, hC, ↓reduceDIte, perturbDigitTable_same]
    refine choose_congr_pred ?_ (Finset.exists_min_image C _ hC) (Finset.exists_min_image C _ hC)
    have h_diff : ∀ y a b, L_obj (perturbDigitTable k i a y) - L_obj (perturbDigitTable k i b y) =
        ψ k (Function.update (y k) i a) - ψ k (Function.update (y k) i b) := fun y a b ↦ by
      rw [hL, hL, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single k]
      · simp [perturbDigitTable_def]
      · intro k' _ hkk; simp [perturbDigitTable_def, hkk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    funext a; apply propext; constructor <;> rintro ⟨ha, h⟩ <;> refine ⟨ha, fun b hb ↦ ?_⟩ <;>
      have h1 := h_diff y₁ a b <;> have h2 := h_diff y₂ a b <;> rw [hy] at h1 <;>
      linarith [h b hb]
  · simp [greedyDigitStep_def, hC, hy]

/-- When `L_obj` is separable across components `k` (for any `M : ℕ`), `algorithm1LayerStep`
coincides with `algorithm1ParallelLayerStep`. -/
theorem algorithm1LayerStep_of_separable {M : ℕ} {L_obj : (Fin M → ℤ → ℕ) → ℝ} {c₀ : ℝ}
    {ψ : Fin M → (ℤ → ℕ) → ℝ} (hL : ∀ y, L_obj y = c₀ + ∑ k : Fin M, ψ k (y k))
    (C : Fin M → ℤ → Finset ℕ) (i : ℤ) (y : Fin M → ℤ → ℕ) :
    algorithm1LayerStep L_obj C i y = algorithm1ParallelLayerStep L_obj C i y := by
  have h_not : ∀ (ks : List (Fin M)) k i' y', k ∉ ks → (ks.foldl (fun u k₀ ↦
      greedyDigitStep L_obj k₀ i (C k₀ i) u) y') k i' = y' k i' := by
    intro ks k i' y' hk; induction ks generalizing y' with
    | nil => rfl
    | cons k₀ ks ih =>
      rw [List.mem_cons, not_or] at hk
      rw [List.foldl_cons, ih _ hk.2,
        greedyDigitStep_apply_of_ne L_obj (fun h ↦ hk.1 (congr_arg Prod.fst h))]
  have h_gen : ∀ (ks : List (Fin M)), ks.Nodup → ∀ y', (∀ k ∈ ks, y' k = y k) → ∀ k i',
      (ks.foldl (fun u k₀ ↦ greedyDigitStep L_obj k₀ i (C k₀ i) u) y') k i' =
        if k ∈ ks ∧ i' = i then greedyDigitStep L_obj k i (C k i) y k i else y' k i' := by
    intro ks hnodup y' hy' k i'; induction ks generalizing y' with
    | nil => simp
    | cons k₀ ks ih =>
      rw [List.nodup_cons] at hnodup; rw [List.foldl_cons]; by_cases hk0 : k = k₀
      · subst hk0; rw [h_not ks k i' _ hnodup.1]; by_cases hii : i' = i
        · simp [hii, greedyDigitStep_eq_of_component_agree hL k i (C k i)
            (hy' k List.mem_cons_self)]
        · simp [hii, greedyDigitStep_apply_of_ne L_obj (fun h ↦ hii (congr_arg Prod.snd h))]
      · rw [ih hnodup.2 _ fun k₁ hk₁ ↦ by
          funext i₁; have hne : k₁ ≠ k₀ := fun h ↦ hnodup.1 (h ▸ hk₁)
          rw [greedyDigitStep_apply_of_ne L_obj (fun h ↦ hne (congr_arg Prod.fst h)),
            hy' k₁ (List.mem_cons_of_mem k₀ hk₁)]]
        simp [hk0, greedyDigitStep_apply_of_ne L_obj (fun h ↦ hk0 (congr_arg Prod.fst h))]
  ext k i'; rw [algorithm1LayerStep_def, h_gen (List.finRange M) (List.nodup_finRange M) y
    (fun _ _ ↦ rfl), algorithm1ParallelLayerStep_def]; simp [List.mem_finRange]

/-- For coupled components (`M = 2`), `algorithm1LayerStep` descends while
`algorithm1ParallelLayerStep` can strictly increase `L_obj`. -/
theorem algorithm1ParallelLayerStep_coupled_increase_counterexample :
    let L_obj : (Fin 2 → ℤ → ℕ) → ℝ := fun y ↦ ((y 0 0 : ℝ) + (y 1 0 : ℝ) - 3 / 4) ^ 2
    let C : Fin 2 → ℤ → Finset ℕ := fun _ _ ↦ Finset.range 2
    let y₀ : Fin 2 → ℤ → ℕ := fun _ _ ↦ 0
    L_obj (algorithm1LayerStep L_obj C 0 y₀) < L_obj y₀ ∧
      L_obj y₀ < L_obj (algorithm1ParallelLayerStep L_obj C 0 y₀) := by
  intro L_obj C y₀
  have h_step : ∀ (k : Fin 2) j_star y, j_star < 2 → (∀ j < 2, j ≠ j_star →
      L_obj (perturbDigitTable k 0 j_star y) < L_obj (perturbDigitTable k 0 j y)) →
      greedyDigitStep L_obj k 0 (C k 0) y = perturbDigitTable k 0 j_star y :=
    fun k j_star y hj h ↦ greedyDigitStep_eq_of_unique_min L_obj k 0 (Finset.mem_range.mpr hj) y
      (fun j hj' hne ↦ h j (Finset.mem_range.mp hj') hne)
  have h_k0 := h_step 0 1 y₀ (by decide) fun j hj _ ↦ by
    rcases (by omega : j = 0) with rfl; dsimp [L_obj, y₀]; simp; norm_num
  have h_k1 := h_step 1 1 y₀ (by decide) fun j hj _ ↦ by
    rcases (by omega : j = 0) with rfl; dsimp [L_obj, y₀]; simp; norm_num
  have h_seq1 : greedyDigitStep L_obj 1 0 (C 1 0) (perturbDigitTable 0 0 1 y₀) =
      perturbDigitTable 0 0 1 y₀ := by
    rw [h_step 1 0 _ (by decide) fun j hj _ ↦ by
      rcases (by omega : j = 1) with rfl; dsimp [L_obj, y₀]; simp; norm_num]
    ext k i; fin_cases k <;> by_cases hi : i = 0 <;> simp [hi, y₀]
  have h_seq : algorithm1LayerStep L_obj C 0 y₀ = perturbDigitTable 0 0 1 y₀ := by
    rw [algorithm1LayerStep_def, List.finRange_succ, List.finRange_succ, List.finRange_zero]
    simp [List.foldl_cons, List.foldl_nil, h_k0, h_seq1]
  refine ⟨by rw [h_seq]; dsimp [L_obj, y₀]; simp; norm_num, ?_⟩
  rw [show L_obj (algorithm1ParallelLayerStep L_obj C 0 y₀) =
    ((algorithm1ParallelLayerStep L_obj C 0 y₀ 0 0 : ℝ) +
      (algorithm1ParallelLayerStep L_obj C 0 y₀ 1 0 : ℝ) - 3 / 4) ^ 2 from rfl,
    show algorithm1ParallelLayerStep L_obj C 0 y₀ 0 0 = 1 by
      simp [algorithm1ParallelLayerStep_def, h_k0],
    show algorithm1ParallelLayerStep L_obj C 0 y₀ 1 0 = 1 by
      simp [algorithm1ParallelLayerStep_def, h_k1]]
  dsimp [L_obj, y₀]; norm_num

/-! ### 2. Refined Runtime Complexity (Section 3.3, Proposition 2) -/

/-- Total runtime cost `(r M d w + B M k r + M G + M F) C_F` (`3.tex:219-247`). -/
def totalForwardCost (r M d w B k G F C_F : ℝ) : ℝ :=
  (r * M * d * w + B * M * k * r + M * G + M * F) * C_F
theorem totalForwardCost_def (r M d w B k G F C_F : ℝ) : totalForwardCost r M d w B k G F C_F =
    (r * M * d * w + B * M * k * r + M * G + M * F) * C_F := by rfl

/-- Exact natural-number forward evaluation cost across algorithm phases. -/
def totalForwardCostNat (r M d w B k G F C_F : ℕ) : ℕ :=
  (r * M * d * w + B * M * k * r + M * G + M * F) * C_F
theorem totalForwardCostNat_def (r M d w B k G F C_F : ℕ) :
    totalForwardCostNat r M d w B k G F C_F =
      (r * M * d * w + B * M * k * r + M * G + M * F) * C_F := by rfl
@[simp, grind =] theorem totalForwardCostNat_cast (r M d w B k G F C_F : ℕ) :
    (totalForwardCostNat r M d w B k G F C_F : ℝ) = totalForwardCost r M d w B k G F C_F := by
  rw [totalForwardCostNat_def, totalForwardCost_def]; push_cast; rfl
theorem totalForwardCost_eq_phase_sum (r M d w B k G F C_F : ℝ) :
    totalForwardCost r M d w B k G F C_F =
      (r * M * d * w) * C_F + (B * M * k * r) * C_F + (M * G) * C_F + (M * F) * C_F := by
  rw [totalForwardCost_def]; ring

/-- Resolution-`δ` scaling bound (`3.tex:224-227`, `3.tex:246`). -/
theorem totalForwardCost_le_of_resolution {r M d w B k G F C_F δ c_r c_G c_F : ℝ}
    (hM : 0 ≤ M) (hd : 0 ≤ d) (hw : 0 ≤ w) (hB : 0 ≤ B) (hk : 0 ≤ k)
    (hCF : 0 ≤ C_F) (hr : r ≤ c_r / δ) (hG : G ≤ c_G / δ) (hF : F ≤ c_F / δ) :
    totalForwardCost r M d w B k G F C_F ≤
      ((c_r * d * w + B * k * c_r + c_G + c_F) * (M / δ)) * C_F := by
  rw [totalForwardCost_def]; apply mul_le_mul_of_nonneg_right _ hCF
  have h1 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr hM) hd) hw
  linarith [mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ B * M * k),
    mul_le_mul_of_nonneg_left hG hM, mul_le_mul_of_nonneg_left hF hM,
    show (c_r / δ) * M * d * w + B * M * k * (c_r / δ) + M * (c_G / δ) + M * (c_F / δ) =
      (c_r * d * w + B * k * c_r + c_G + c_F) * (M / δ) from by ring]

/-- Asymptotic `O(M d w / δ) · C_F` bound (`3.tex:225-227`, `eq:asymptotic-runtime`). -/
theorem totalForwardCost_le_O_Mdw_div_delta {r M d w B k G F C_F δ c_r c_G c_F : ℝ}
    (hδ : 0 < δ) (hM : 0 ≤ M) (hd : 1 ≤ d) (hw : 1 ≤ w) (hB : 0 ≤ B) (hk : 0 ≤ k)
    (hCF : 0 ≤ C_F) (hcr : 0 ≤ c_r) (hcG : 0 ≤ c_G) (hcF : 0 ≤ c_F)
    (hr : r ≤ c_r / δ) (hG : G ≤ c_G / δ) (hF : F ≤ c_F / δ) :
    totalForwardCost r M d w B k G F C_F ≤
      ((c_r + B * k * c_r + c_G + c_F) * (M * d * w / δ)) * C_F := by
  have h_base := totalForwardCost_le_of_resolution hM (le_trans zero_le_one hd)
    (le_trans zero_le_one hw) hB hk hCF hr hG hF
  have h_tail := le_mul_of_one_le_right (by positivity : 0 ≤ B * k * c_r + c_G + c_F)
    (one_le_mul_of_one_le_of_one_le hd hw)
  have h_mid := mul_le_mul_of_nonneg_right (by linarith :
    c_r * d * w + B * k * c_r + c_G + c_F ≤ (c_r + B * k * c_r + c_G + c_F) * (d * w))
    (div_nonneg hM (le_of_lt hδ))
  rw [show (c_r + B * k * c_r + c_G + c_F) * (d * w) * (M / δ) =
    (c_r + B * k * c_r + c_G + c_F) * (M * d * w / δ) from by ring] at h_mid
  exact le_trans h_base (mul_le_mul_of_nonneg_right h_mid hCF)

end Papers.arxiv_2507_00065
