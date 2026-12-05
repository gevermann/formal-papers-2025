module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor Blanco, Alfredo Marín, Justo
   Puerto, "Exact Matrix Seriation through Mathematical Optimization: Stress and
   Effectiveness-Based Models", arXiv:2506.19821, https://arxiv.org/abs/2506.19821. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_19821.HamiltonianPathModel
public import Papers.arxiv_2506_19821.PositionAssignment

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cross-Shaped Neighborhoods and Linear Position Constraints in Gavish–Graves Seriation

Formalization of Sections 3.4 and 3.5 of `heatmaps_arxiv.tex`
(`arXiv:2506.19821`), establishing exact stress decomposition and big-M mixed-integer linear
programming equivalences for 2-steps cross-shaped neighborhoods together with linear
vertex-position constraints in the Gavish–Graves Hamiltonian path model under standard Lean
axioms.

## Main declarations

- **Cross-neighborhood symmetries and weights**: `rowRev_mem_crossTwoNeighborhood_iff`,
  `colRev_mem_crossTwoNeighborhood_iff`, `bothRev_mem_crossTwoNeighborhood_iff`,
  `crossRowWeight`, `crossColWeight`.
- **Exact cross-neighborhood stress identity**: `totalStress_crossTwo_eq` (`0 < p`),
  decomposing `totalStress A (crossTwoNeighborhood n m) p σr σc` into one-step Hamiltonian-path
  weights plus two-step path terms.
- **Big-M cross-neighborhood MILP (`CrossTwoHPM` and `CoordCrossTwoHPM`)**: `crossDeltaRow`,
  `crossDeltaCol`, `IsCrossTwoHPMFeasible`, `IsLiteralCrossTwoHPMConstraints`,
  `crossTwoHPMObjective`, `IsCrossTwoHPMOptimal`, `totalStress_crossTwo_le_crossTwoHPMObjective`,
  `exists_isCrossTwoHPMFeasible_eq`, `isCrossTwoHPMOptimal_iff_isOptimalStressSeriation`, and
  coordinated square counterparts `IsCoordCrossTwoHPMFeasible`, `coordCrossTwoHPMObjective`,
  `IsCoordCrossTwoHPMOptimal`, `isCoordCrossTwoHPMOptimal_iff_isOptimalCoordStressSeriation`.
- **Linear tailoring constraints in Gavish–Graves variables**:
  - Exact vertex-position identity `sum_ggFlowOfPerm_add_mul_ggLastOfPerm_eq` and
    `sum_ggFlow_add_mul_last_eq`.
  - Cluster-based protection constraint `SatisfiesClusterBound`,
    `satisfiesClusterBound_of_perm_iff`, `satisfiesClusterBound_iff_perm_dist_le`, and literal
    counterpart `SatisfiesLiteralClusterBound`.
  - Flexible sorting position specification `IsPositionSubsetLinked`,
    `eq_assignMatrixOfPerm_of_position_linked`, `isPositionSubsetLinked_iff_perm_mem`, and
    literal counterpart `SatisfiesLiteralPositionSpec`.

## Source correspondence

- `heatmaps_arxiv.tex` Section 3.4 (`L599–629`) and `neigh_cross.tex`: 2-steps cross-shaped
  neighborhood `\mathcal{N}^\oplus_{ij}` and auxiliary big-M variables `u^R_r`.
- `heatmaps_arxiv.tex` Section 3.5 (`L630–646`): cluster-based proximity bounds and flexible
  sorting position specifications in Gavish–Graves flow variables.

## Formalization Notes

See `README.md#formalization-notes` for verified counterexamples concerning:
- Literal `L619–621` (`IsLiteralCrossTwoHPMConstraints`), where omitting `0 ≤ u^R_r` allows
  negative `u^R_r` at the terminal path vertex and undercuts `totalStress`.
- Literal `L636` (`SatisfiesLiteralClusterBound`), where omitting `n * t^N_i` assigns outgoing
  flow sum `0` instead of position `n` to the terminal path vertex.
- Literal `L642` (`SatisfiesLiteralPositionSpec`), where applying `\sum_{k \in \mathcal{P}} = 1`
  to the flow variables `g^N_{ik}` instead of linked binary position variables forces `(σ i) = 0`.
-/

public section

namespace Papers.arxiv_2506_19821

open Finset

/-! ### Reversal symmetries and local weights for 2-steps cross-shaped neighborhoods -/

section CrossTwoWeights

private lemma abs_rev_sub_rev {d : ℕ} (a b : Fin d) :
    |(a.rev : ℤ) - (b.rev : ℤ)| = |(a : ℤ) - (b : ℤ)| := by
  have ha : (a.rev : ℕ) + (a : ℕ) = d - 1 := by simp [Fin.val_rev]; omega
  have hb : (b.rev : ℕ) + (b : ℕ) = d - 1 := by simp [Fin.val_rev]; omega
  have hdiff : (a.rev : ℤ) - (b.rev : ℤ) = -((a : ℤ) - (b : ℤ)) := by omega
  rw [hdiff, abs_neg]

theorem rowRev_mem_crossTwoNeighborhood_iff {n m : ℕ} {p q : Fin n × Fin m} :
    (q.1.rev, q.2) ∈ crossTwoNeighborhood n m (p.1.rev, p.2) ↔
      q ∈ crossTwoNeighborhood n m p := by
  simp only [mem_crossTwoNeighborhood_iff, abs_rev_sub_rev, Fin.rev_inj]

theorem colRev_mem_crossTwoNeighborhood_iff {n m : ℕ} {p q : Fin n × Fin m} :
    (q.1, q.2.rev) ∈ crossTwoNeighborhood n m (p.1, p.2.rev) ↔
      q ∈ crossTwoNeighborhood n m p := by
  simp only [mem_crossTwoNeighborhood_iff, abs_rev_sub_rev, Fin.rev_inj]

theorem bothRev_mem_crossTwoNeighborhood_iff {n m : ℕ} {p q : Fin n × Fin m} :
    (q.1.rev, q.2.rev) ∈ crossTwoNeighborhood n m (p.1.rev, p.2.rev) ↔
      q ∈ crossTwoNeighborhood n m p := by
  have h1 := rowRev_mem_crossTwoNeighborhood_iff (n := n) (m := m)
    (p := (p.1, p.2.rev)) (q := (q.1, q.2.rev))
  exact h1.trans (colRev_mem_crossTwoNeighborhood_iff (n := n) (m := m) (p := p) (q := q))

/-- Existence of a symmetry-broken optimal seriation (`σr 0 < σr 1` when `2 ≤ n`) for the
2-steps cross-shaped neighborhood `crossTwoNeighborhood n m`. -/
theorem exists_isOptimalStressSeriation_crossTwo_symmBroken {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ) :
    ∃ σr : Equiv.Perm (Fin n), ∃ σc : Equiv.Perm (Fin m),
      IsOptimalStressSeriation A (crossTwoNeighborhood n m) p σr σc ∧
        SatisfiesSymmetryBreaking (assignMatrixOfPerm σr) :=
  exists_isOptimalStressSeriation_symmBroken_of_rowRev A (crossTwoNeighborhood n m)
    (fun _ _ ↦ rowRev_mem_crossTwoNeighborhood_iff) p

/-- Existence of a symmetry-broken optimal coordinated seriation (`σ 0 < σ 1` when `2 ≤ n`)
for the square 2-steps cross-shaped neighborhood `crossTwoNeighborhood n n`. -/
theorem exists_isOptimalCoordStressSeriation_crossTwo_symmBroken {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (p : ℝ) :
    ∃ σ : Equiv.Perm (Fin n),
      IsOptimalCoordStressSeriation A (crossTwoNeighborhood n n) p σ ∧
        SatisfiesSymmetryBreaking (assignMatrixOfPerm σ) :=
  exists_isOptimalCoordStressSeriation_symmBroken_of_bothRev A (crossTwoNeighborhood n n)
    (fun _ _ ↦ bothRev_mem_crossTwoNeighborhood_iff) p

/-- Row-pair `ℓ_p` arc weight `\omega^N_{ik} = 2 \sum_{j \in M} |a_{ij} - a_{kj}|^p`. -/
noncomputable def crossRowWeight {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k ↦ 2 * ∑ j : Fin m, |A i j - A k j| ^ p

lemma crossRowWeight_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ) :
    crossRowWeight A p = Matrix.of fun i k ↦ 2 * ∑ j : Fin m, |A i j - A k j| ^ p := by
  rfl

@[simp]
lemma crossRowWeight_apply {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ) (i k : Fin n) :
    crossRowWeight A p i k = 2 * ∑ j : Fin m, |A i j - A k j| ^ p := by
  rfl

theorem crossRowWeight_nonneg {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ) (i k : Fin n) :
    0 ≤ crossRowWeight A p i k := by
  rw [crossRowWeight_apply]
  exact mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)

theorem crossRowWeight_symm {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ) (i k : Fin n) :
    crossRowWeight A p i k = crossRowWeight A p k i := by
  simp only [crossRowWeight_apply, abs_sub_comm]

theorem crossRowWeight_diag {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) {p : ℝ} (hp : 0 < p)
    (i : Fin n) : crossRowWeight A p i i = 0 := by
  simp [crossRowWeight_apply, hp.ne']

/-- Column-pair `ℓ_p` arc weight `\omega^M_{j\ell} = 2 \sum_{i \in N} |a_{ij} - a_{i\ell}|^p`. -/
noncomputable def crossColWeight {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun j l ↦ 2 * ∑ i : Fin n, |A i j - A i l| ^ p

lemma crossColWeight_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ) :
    crossColWeight A p = Matrix.of fun j l ↦ 2 * ∑ i : Fin n, |A i j - A i l| ^ p := by
  rfl

@[simp]
lemma crossColWeight_apply {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ) (j l : Fin m) :
    crossColWeight A p j l = 2 * ∑ i : Fin n, |A i j - A i l| ^ p := by
  rfl

theorem crossColWeight_nonneg {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ) (j l : Fin m) :
    0 ≤ crossColWeight A p j l := by
  rw [crossColWeight_apply]
  exact mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)

theorem crossColWeight_symm {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ) (j l : Fin m) :
    crossColWeight A p j l = crossColWeight A p l j := by
  simp only [crossColWeight_apply, abs_sub_comm]

theorem crossColWeight_diag {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) {p : ℝ} (hp : 0 < p)
    (j : Fin m) : crossColWeight A p j j = 0 := by
  simp [crossColWeight_apply, hp.ne']

end CrossTwoWeights

/-! ### Exact stress decomposition for 2-steps cross-shaped neighborhoods -/

section CrossTwoStressIdentity

private lemma sum_crossTwoNeighborhood_eq {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    {p : ℝ} (hp : 0 < p) (k : Fin n) (l : Fin m) :
    (∑ kl' ∈ crossTwoNeighborhood n m (k, l), |B k l - B kl'.1 kl'.2| ^ p) =
      (∑ k' : Fin n,
        if |(k' : ℤ) - (k : ℤ)| = 1 ∨ |(k' : ℤ) - (k : ℤ)| = 2 then
          |B k l - B k' l| ^ p else 0) +
      (∑ l' : Fin m,
        if |(l' : ℤ) - (l : ℤ)| = 1 ∨ |(l' : ℤ) - (l : ℤ)| = 2 then
          |B k l - B k l'| ^ p else 0) := by
  rw [crossTwoNeighborhood_def, Finset.sum_filter, Fintype.sum_prod_type]
  have hpt : ∀ (k' : Fin n) (l' : Fin m),
      (if (|(k' : ℤ) - (k : ℤ)| ≤ 2 ∧ l' = l) ∨ (k' = k ∧ |(l' : ℤ) - (l : ℤ)| ≤ 2) then
        |B k l - B k' l'| ^ p else 0) =
      (if l' = l ∧ (|(k' : ℤ) - (k : ℤ)| = 1 ∨ |(k' : ℤ) - (k : ℤ)| = 2) then
        |B k l - B k' l'| ^ p else 0) +
      (if k' = k ∧ (|(l' : ℤ) - (l : ℤ)| = 1 ∨ |(l' : ℤ) - (l : ℤ)| = 2) then
        |B k l - B k' l'| ^ p else 0) := by
    intro k' l'
    by_cases hk : k' = k <;> by_cases hl : l' = l
    · subst hk; subst hl; simp [hp.ne']
    · subst hk
      have hne : (l' : ℤ) ≠ (l : ℤ) := fun h ↦ hl (Fin.ext (Int.ofNat.inj h))
      have hpos : 1 ≤ |(l' : ℤ) - (l : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr hne)
      have hiff : |(l' : ℤ) - (l : ℤ)| ≤ 2 ↔
          |(l' : ℤ) - (l : ℤ)| = 1 ∨ |(l' : ℤ) - (l : ℤ)| = 2 := by omega
      simp [hl, hiff]
    · subst hl
      have hne : (k' : ℤ) ≠ (k : ℤ) := fun h ↦ hk (Fin.ext (Int.ofNat.inj h))
      have hpos : 1 ≤ |(k' : ℤ) - (k : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr hne)
      have hiff : |(k' : ℤ) - (k : ℤ)| ≤ 2 ↔
          |(k' : ℤ) - (k : ℤ)| = 1 ∨ |(k' : ℤ) - (k : ℤ)| = 2 := by omega
      simp [hk, hiff]
    · simp [hk, hl]
  simp_rw [hpt, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [Finset.sum_eq_single l]
    · simp
    · intro l' _ hl'; simp [hl']
    · simp
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l' _ ↦ ?_
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'; simp [hk']
    · simp

private lemma sum_two_step_adj_eq {d : ℕ} (w : Matrix (Fin d) (Fin d) ℝ)
    (σ : Equiv.Perm (Fin d)) (r t : Fin d) :
    (∑ s : Fin d,
      if r ≠ s ∧ s ≠ t then w r t * ggAdjOfPerm σ r s * ggAdjOfPerm σ s t else 0) =
      if (σ r).val + 2 = (σ t).val then w r t else 0 := by
  split_ifs with h2
  · have hlt : (σ r).val + 1 < d := by have := (σ t).isLt; omega
    set s₀ : Fin d := σ.symm ⟨(σ r).val + 1, hlt⟩
    rw [Finset.sum_eq_single s₀]
    · have hrs : r ≠ s₀ := fun h ↦ by
        have hv := congrArg (fun x ↦ (σ x).val) h; simp [s₀] at hv
      have hst : s₀ ≠ t := fun h ↦ by
        have hv := congrArg (fun x ↦ (σ x).val) h; simp [s₀] at hv; omega
      have h1 : (σ r).val + 1 = (σ s₀).val := by simp [s₀]
      have h1' : (σ s₀).val + 1 = (σ t).val := by simp [s₀]; omega
      simp [hrs, hst, ggAdjOfPerm_apply, h1, h1']
    · intro s _ hs
      have hne : (σ r).val + 1 ≠ (σ s).val := fun heq ↦
        hs (σ.injective (Fin.ext (by simp [s₀, heq])))
      simp [ggAdjOfPerm_apply, hne]
    · simp
  · refine Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases h1 : (σ r).val + 1 = (σ s).val
    · have h1' : (σ s).val + 1 ≠ (σ t).val := by omega
      simp [ggAdjOfPerm_apply, h1']
    · simp [ggAdjOfPerm_apply, h1]

private lemma axial_step_one_two_sum_eq {d : ℕ} (w : Matrix (Fin d) (Fin d) ℝ)
    (hw : ∀ i k, w i k = w k i) (σ : Equiv.Perm (Fin d)) :
    (∑ k : Fin d, ∑ k' : Fin d,
      if |(k' : ℤ) - (k : ℤ)| = 1 ∨ |(k' : ℤ) - (k : ℤ)| = 2 then
        (1 / 2 : ℝ) * w (σ.symm k) (σ.symm k') else 0) =
      (∑ r : Fin d, ∑ s : Fin d, w r s * ggAdjOfPerm σ r s) +
      (∑ r : Fin d, ∑ s : Fin d, ∑ t : Fin d,
        if r ≠ s ∧ s ≠ t then w r t * ggAdjOfPerm σ r s * ggAdjOfPerm σ s t else 0) := by
  have hsplit : ∀ k k' : Fin d,
      (if |(k' : ℤ) - (k : ℤ)| = 1 ∨ |(k' : ℤ) - (k : ℤ)| = 2 then
        (1 / 2 : ℝ) * w (σ.symm k) (σ.symm k') else 0) =
      (if (k : ℕ) + 1 = (k' : ℕ) then (1 / 2 : ℝ) * w (σ.symm k) (σ.symm k') else 0) +
      (if (k' : ℕ) + 1 = (k : ℕ) then (1 / 2 : ℝ) * w (σ.symm k) (σ.symm k') else 0) +
      (if (k : ℕ) + 2 = (k' : ℕ) then (1 / 2 : ℝ) * w (σ.symm k) (σ.symm k') else 0) +
      (if (k' : ℕ) + 2 = (k : ℕ) then (1 / 2 : ℝ) * w (σ.symm k) (σ.symm k') else 0) := by
    intro k k'
    have h1 : (|(k' : ℤ) - (k : ℤ)| = 1 ∨ |(k' : ℤ) - (k : ℤ)| = 2) ↔
        ((k : ℕ) + 1 = (k' : ℕ) ∨ (k' : ℕ) + 1 = (k : ℕ) ∨
          (k : ℕ) + 2 = (k' : ℕ) ∨ (k' : ℕ) + 2 = (k : ℕ)) := by
      rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1), abs_eq (by norm_num : (0 : ℤ) ≤ 2)]
      omega
    by_cases ha : (k : ℕ) + 1 = (k' : ℕ)
    · have hb : (k' : ℕ) + 1 ≠ (k : ℕ) := by omega
      have hc : (k : ℕ) + 2 ≠ (k' : ℕ) := by omega
      have hd : (k' : ℕ) + 2 ≠ (k : ℕ) := by omega
      simp [h1, ha, hb, hc, hd]
    · by_cases hb : (k' : ℕ) + 1 = (k : ℕ)
      · have hc : (k : ℕ) + 2 ≠ (k' : ℕ) := by omega
        have hd : (k' : ℕ) + 2 ≠ (k : ℕ) := by omega
        simp [h1, ha, hb, hc, hd]
      · by_cases hc : (k : ℕ) + 2 = (k' : ℕ)
        · have hd : (k' : ℕ) + 2 ≠ (k : ℕ) := by omega
          simp [h1, ha, hb, hc, hd]
        · by_cases hd : (k' : ℕ) + 2 = (k : ℕ)
          · simp [h1, ha, hb, hc, hd]
          · simp [h1, ha, hb, hc, hd]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hsymm_step : ∀ step : ℕ,
      (∑ x : Fin d, ∑ y : Fin d,
        if (y : ℕ) + step = (x : ℕ) then (1 / 2 : ℝ) * w (σ.symm x) (σ.symm y) else 0) =
      ∑ x : Fin d, ∑ y : Fin d,
        if (x : ℕ) + step = (y : ℕ) then (1 / 2 : ℝ) * w (σ.symm x) (σ.symm y) else 0 := by
    intro step
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hw (σ.symm x) (σ.symm y)]
  rw [hsymm_step 1, hsymm_step 2]
  have hcombine : ∀ step : ℕ,
      (∑ x : Fin d, ∑ y : Fin d,
        if (x : ℕ) + step = (y : ℕ) then (1 / 2 : ℝ) * w (σ.symm x) (σ.symm y) else 0) +
      (∑ x : Fin d, ∑ y : Fin d,
        if (x : ℕ) + step = (y : ℕ) then (1 / 2 : ℝ) * w (σ.symm x) (σ.symm y) else 0) =
      ∑ r : Fin d, ∑ t : Fin d, if (σ r).val + step = (σ t).val then w r t else 0 := by
    intro step
    rw [← Finset.sum_add_distrib]
    have htwo : ∀ x : Fin d,
        (∑ y : Fin d,
          if (x : ℕ) + step = (y : ℕ) then (1 / 2 : ℝ) * w (σ.symm x) (σ.symm y) else 0) +
        (∑ y : Fin d,
          if (x : ℕ) + step = (y : ℕ) then (1 / 2 : ℝ) * w (σ.symm x) (σ.symm y) else 0) =
        ∑ y : Fin d, if (x : ℕ) + step = (y : ℕ) then w (σ.symm x) (σ.symm y) else 0 := by
      intro x; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      split_ifs <;> ring
    simp_rw [htwo]
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Equiv.sum_comp σ]
    simp only [Equiv.symm_apply_apply]
  have hassoc : ∀ a b c d_1 : ℝ, a + b + c + d_1 = (a + b) + (c + d_1) := fun _ _ _ _ ↦ by ring
  rw [hassoc, hcombine 1, hcombine 2]
  congr 1
  · refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    simp [ggAdjOfPerm_apply]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ (sum_two_step_adj_eq w σ r t).symm

/-- Exact stress identity for 2-steps cross-shaped neighborhoods (`0 < p`): `totalStress` equals
the one-step Hamiltonian-path objective `hpmObjective` plus the two-step consecutive-arc weights
along the row and column Hamiltonian paths. -/
theorem totalStress_crossTwo_eq {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    {p : ℝ} (hp : 0 < p) (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) :
    totalStress A (crossTwoNeighborhood n m) p σr σc =
      hpmObjective (crossRowWeight A p) (crossColWeight A p)
        (ggAdjOfPerm σr) (ggAdjOfPerm σc) +
      (∑ r : Fin n, ∑ s : Fin n, ∑ t : Fin n,
        if r ≠ s ∧ s ≠ t then
          crossRowWeight A p r t * ggAdjOfPerm σr r s * ggAdjOfPerm σr s t
        else 0) +
      (∑ c1 : Fin m, ∑ c2 : Fin m, ∑ c3 : Fin m,
        if c1 ≠ c2 ∧ c2 ≠ c3 then
          crossColWeight A p c1 c3 * ggAdjOfPerm σc c1 c2 * ggAdjOfPerm σc c2 c3
        else 0) := by
  rw [totalStress_eq_reordered]
  simp_rw [sum_crossTwoNeighborhood_eq (reorderMatrix A σr σc) hp, Finset.sum_add_distrib]
  have hrow :
      (∑ k : Fin n, ∑ l : Fin m, ∑ k' : Fin n,
        if |(k' : ℤ) - (k : ℤ)| = 1 ∨ |(k' : ℤ) - (k : ℤ)| = 2 then
          |reorderMatrix A σr σc k l - reorderMatrix A σr σc k' l| ^ p else 0) =
      ∑ k : Fin n, ∑ k' : Fin n,
        if |(k' : ℤ) - (k : ℤ)| = 1 ∨ |(k' : ℤ) - (k : ℤ)| = 2 then
          (1 / 2 : ℝ) * crossRowWeight A p (σr.symm k) (σr.symm k') else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    split_ifs
    · simp only [reorderMatrix_apply, crossRowWeight_apply]
      have hbij : (∑ l : Fin m, |A (σr.symm k) (σc.symm l) - A (σr.symm k') (σc.symm l)| ^ p) =
          ∑ j : Fin m, |A (σr.symm k) j - A (σr.symm k') j| ^ p :=
        Equiv.sum_comp σc.symm fun j ↦ |A (σr.symm k) j - A (σr.symm k') j| ^ p
      rw [hbij]; ring
    · simp
  have hcol :
      (∑ k : Fin n, ∑ l : Fin m, ∑ l' : Fin m,
        if |(l' : ℤ) - (l : ℤ)| = 1 ∨ |(l' : ℤ) - (l : ℤ)| = 2 then
          |reorderMatrix A σr σc k l - reorderMatrix A σr σc k l'| ^ p else 0) =
      ∑ l : Fin m, ∑ l' : Fin m,
        if |(l' : ℤ) - (l : ℤ)| = 1 ∨ |(l' : ℤ) - (l : ℤ)| = 2 then
          (1 / 2 : ℝ) * crossColWeight A p (σc.symm l) (σc.symm l') else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l' _ ↦ ?_
    split_ifs
    · simp only [reorderMatrix_apply, crossColWeight_apply]
      have hbij : (∑ k : Fin n, |A (σr.symm k) (σc.symm l) - A (σr.symm k) (σc.symm l')| ^ p) =
          ∑ i : Fin n, |A i (σc.symm l) - A i (σc.symm l')| ^ p :=
        Equiv.sum_comp σr.symm fun i ↦ |A i (σc.symm l) - A i (σc.symm l')| ^ p
      rw [hbij]; ring
    · simp
  rw [hrow, hcol,
    axial_step_one_two_sum_eq (crossRowWeight A p) (crossRowWeight_symm A p) σr,
    axial_step_one_two_sum_eq (crossColWeight A p) (crossColWeight_symm A p) σc,
    hpmObjective_def]
  ring

end CrossTwoStressIdentity

/-! ### Big-M cross-neighborhood MILP (`CrossTwoHPM`) and coordinated square model -/

section CrossTwoHPM

/-- Row big-M constant `\Delta^N_r = \max_{s \in N} \omega^N_{rs}`. -/
noncomputable def crossDeltaRow {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ)
    (r : Fin n) : ℝ :=
  (Finset.univ : Finset (Fin n)).sup' ⟨r, Finset.mem_univ r⟩ fun s ↦ crossRowWeight A p r s

lemma crossDeltaRow_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ) (r : Fin n) :
    crossDeltaRow A p r =
      (Finset.univ : Finset (Fin n)).sup' ⟨r, Finset.mem_univ r⟩
        fun s ↦ crossRowWeight A p r s := by
  rfl

theorem crossRowWeight_le_crossDeltaRow {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ)
    (r s : Fin n) : crossRowWeight A p r s ≤ crossDeltaRow A p r :=
  Finset.le_sup' (fun t ↦ crossRowWeight A p r t) (Finset.mem_univ s)

theorem crossDeltaRow_nonneg {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ) (r : Fin n) :
    0 ≤ crossDeltaRow A p r :=
  (crossRowWeight_nonneg A p r r).trans (crossRowWeight_le_crossDeltaRow A p r r)

theorem crossDeltaRow_le_iff {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ) (r : Fin n)
    (B : ℝ) : crossDeltaRow A p r ≤ B ↔ ∀ s : Fin n, crossRowWeight A p r s ≤ B :=
  ⟨fun h s ↦ (crossRowWeight_le_crossDeltaRow A p r s).trans h,
    fun h ↦ by rw [crossDeltaRow_def]; exact Finset.sup'_le _ _ fun s _ ↦ h s⟩

/-- Column big-M constant `\Delta^M_j = \max_{\ell \in M} \omega^M_{j\ell}`. -/
noncomputable def crossDeltaCol {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ)
    (j : Fin m) : ℝ :=
  (Finset.univ : Finset (Fin m)).sup' ⟨j, Finset.mem_univ j⟩ fun l ↦ crossColWeight A p j l

lemma crossDeltaCol_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ) (j : Fin m) :
    crossDeltaCol A p j =
      (Finset.univ : Finset (Fin m)).sup' ⟨j, Finset.mem_univ j⟩
        fun l ↦ crossColWeight A p j l := by
  rfl

theorem crossColWeight_le_crossDeltaCol {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ)
    (j l : Fin m) : crossColWeight A p j l ≤ crossDeltaCol A p j :=
  Finset.le_sup' (fun c ↦ crossColWeight A p j c) (Finset.mem_univ l)

theorem crossDeltaCol_nonneg {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ) (j : Fin m) :
    0 ≤ crossDeltaCol A p j :=
  (crossColWeight_nonneg A p j j).trans (crossColWeight_le_crossDeltaCol A p j j)

theorem crossDeltaCol_le_iff {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ) (j : Fin m)
    (B : ℝ) : crossDeltaCol A p j ≤ B ↔ ∀ l : Fin m, crossColWeight A p j l ≤ B :=
  ⟨fun h l ↦ (crossColWeight_le_crossDeltaCol A p j l).trans h,
    fun h ↦ by rw [crossDeltaCol_def]; exact Finset.sup'_le _ _ fun l _ ↦ h l⟩

/-- Repaired big-M feasibility for the 2-steps cross-shaped Hamiltonian path model, with
nonnegativity `0 ≤ uR r`, `0 ≤ uC j` and off-diagonal arc guards. -/
def IsCrossTwoHPMFeasible {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ)
    (zR : Matrix (Fin n) (Fin n) ℝ) (tR : Fin n → ℝ) (gR : Matrix (Fin n) (Fin n) ℝ)
    (uR : Fin n → ℝ)
    (zC : Matrix (Fin m) (Fin m) ℝ) (tC : Fin m → ℝ) (gC : Matrix (Fin m) (Fin m) ℝ)
    (uC : Fin m → ℝ) : Prop :=
  IsHPMFeasible zR tR gR zC tC gC ∧
    (∀ r : Fin n, 0 ≤ uR r) ∧
    (∀ j : Fin m, 0 ≤ uC j) ∧
    (∀ r s : Fin n, r ≠ s →
      (∑ t ∈ Finset.univ.erase s, crossRowWeight A p r t * zR s t) -
        crossDeltaRow A p r * (1 - zR r s) ≤ uR r) ∧
    (∀ j l : Fin m, j ≠ l →
      (∑ c ∈ Finset.univ.erase l, crossColWeight A p j c * zC l c) -
        crossDeltaCol A p j * (1 - zC j l) ≤ uC j)

lemma isCrossTwoHPMFeasible_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ)
    (zR : Matrix (Fin n) (Fin n) ℝ) (tR : Fin n → ℝ) (gR : Matrix (Fin n) (Fin n) ℝ)
    (uR : Fin n → ℝ)
    (zC : Matrix (Fin m) (Fin m) ℝ) (tC : Fin m → ℝ) (gC : Matrix (Fin m) (Fin m) ℝ)
    (uC : Fin m → ℝ) :
    IsCrossTwoHPMFeasible A p zR tR gR uR zC tC gC uC =
      (IsHPMFeasible zR tR gR zC tC gC ∧
        (∀ r : Fin n, 0 ≤ uR r) ∧ (∀ j : Fin m, 0 ≤ uC j) ∧
        (∀ r s : Fin n, r ≠ s →
          (∑ t ∈ Finset.univ.erase s, crossRowWeight A p r t * zR s t) -
            crossDeltaRow A p r * (1 - zR r s) ≤ uR r) ∧
        (∀ j l : Fin m, j ≠ l →
          (∑ c ∈ Finset.univ.erase l, crossColWeight A p j c * zC l c) -
            crossDeltaCol A p j * (1 - zC j l) ≤ uC j)) := by
  rfl

@[simp]
lemma isCrossTwoHPMFeasible_iff {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ)
    (zR : Matrix (Fin n) (Fin n) ℝ) (tR : Fin n → ℝ) (gR : Matrix (Fin n) (Fin n) ℝ)
    (uR : Fin n → ℝ)
    (zC : Matrix (Fin m) (Fin m) ℝ) (tC : Fin m → ℝ) (gC : Matrix (Fin m) (Fin m) ℝ)
    (uC : Fin m → ℝ) :
    IsCrossTwoHPMFeasible A p zR tR gR uR zC tC gC uC ↔
      IsHPMFeasible zR tR gR zC tC gC ∧
        (∀ r : Fin n, 0 ≤ uR r) ∧ (∀ j : Fin m, 0 ≤ uC j) ∧
        (∀ r s : Fin n, r ≠ s →
          (∑ t ∈ Finset.univ.erase s, crossRowWeight A p r t * zR s t) -
            crossDeltaRow A p r * (1 - zR r s) ≤ uR r) ∧
        (∀ j l : Fin m, j ≠ l →
          (∑ c ∈ Finset.univ.erase l, crossColWeight A p j c * zC l c) -
            crossDeltaCol A p j * (1 - zC j l) ≤ uC j) :=
  Iff.rfl

lemma IsCrossTwoHPMFeasible.hpmFeasible {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ} {p : ℝ}
    {zR : Matrix (Fin n) (Fin n) ℝ} {tR : Fin n → ℝ} {gR : Matrix (Fin n) (Fin n) ℝ}
    {uR : Fin n → ℝ}
    {zC : Matrix (Fin m) (Fin m) ℝ} {tC : Fin m → ℝ} {gC : Matrix (Fin m) (Fin m) ℝ}
    {uC : Fin m → ℝ}
    (h : IsCrossTwoHPMFeasible A p zR tR gR uR zC tC gC uC) :
    IsHPMFeasible zR tR gR zC tC gC :=
  ((isCrossTwoHPMFeasible_iff A p zR tR gR uR zC tC gC uC).mp h).1

/-- Literal cross-neighborhood big-M constraints omitting `0 ≤ uR r`, `0 ≤ uC j`, and
off-diagonal restrictions `r ≠ s` / `t ≠ s`. -/
def IsLiteralCrossTwoHPMConstraints {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ)
    (zR : Matrix (Fin n) (Fin n) ℝ) (tR : Fin n → ℝ) (gR : Matrix (Fin n) (Fin n) ℝ)
    (uR : Fin n → ℝ)
    (zC : Matrix (Fin m) (Fin m) ℝ) (tC : Fin m → ℝ) (gC : Matrix (Fin m) (Fin m) ℝ)
    (uC : Fin m → ℝ) : Prop :=
  IsHPMFeasible zR tR gR zC tC gC ∧
    (∀ r s : Fin n,
      (∑ t : Fin n, crossRowWeight A p r t * zR s t) -
        crossDeltaRow A p r * (1 - zR r s) ≤ uR r) ∧
    (∀ j l : Fin m,
      (∑ c : Fin m, crossColWeight A p j c * zC l c) -
        crossDeltaCol A p j * (1 - zC j l) ≤ uC j)

lemma isLiteralCrossTwoHPMConstraints_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ)
    (zR : Matrix (Fin n) (Fin n) ℝ) (tR : Fin n → ℝ) (gR : Matrix (Fin n) (Fin n) ℝ)
    (uR : Fin n → ℝ)
    (zC : Matrix (Fin m) (Fin m) ℝ) (tC : Fin m → ℝ) (gC : Matrix (Fin m) (Fin m) ℝ)
    (uC : Fin m → ℝ) :
    IsLiteralCrossTwoHPMConstraints A p zR tR gR uR zC tC gC uC =
      (IsHPMFeasible zR tR gR zC tC gC ∧
        (∀ r s : Fin n,
          (∑ t : Fin n, crossRowWeight A p r t * zR s t) -
            crossDeltaRow A p r * (1 - zR r s) ≤ uR r) ∧
        (∀ j l : Fin m,
          (∑ c : Fin m, crossColWeight A p j c * zC l c) -
            crossDeltaCol A p j * (1 - zC j l) ≤ uC j)) := by
  rfl

@[simp]
lemma isLiteralCrossTwoHPMConstraints_iff {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ)
    (zR : Matrix (Fin n) (Fin n) ℝ) (tR : Fin n → ℝ) (gR : Matrix (Fin n) (Fin n) ℝ)
    (uR : Fin n → ℝ)
    (zC : Matrix (Fin m) (Fin m) ℝ) (tC : Fin m → ℝ) (gC : Matrix (Fin m) (Fin m) ℝ)
    (uC : Fin m → ℝ) :
    IsLiteralCrossTwoHPMConstraints A p zR tR gR uR zC tC gC uC ↔
      IsHPMFeasible zR tR gR zC tC gC ∧
        (∀ r s : Fin n,
          (∑ t : Fin n, crossRowWeight A p r t * zR s t) -
            crossDeltaRow A p r * (1 - zR r s) ≤ uR r) ∧
        (∀ j l : Fin m,
          (∑ c : Fin m, crossColWeight A p j c * zC l c) -
            crossDeltaCol A p j * (1 - zC j l) ≤ uC j) :=
  Iff.rfl

private lemma sum_weight_mul_adj_le_delta {d : ℕ} (w : Fin d → ℝ) {z : Matrix (Fin d) (Fin d) ℝ}
    {t : Fin d → ℝ} {g : Matrix (Fin d) (Fin d) ℝ} (hgg : IsGGFeasible d z t g)
    {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hw : ∀ x : Fin d, w x ≤ Δ) (s : Fin d) :
    ∑ x ∈ Finset.univ.erase s, w x * z s x ≤ Δ := by
  have hgg' := (isGGFeasible_iff d z t g).mp hgg
  have hz0 : ∀ x ∈ Finset.univ.erase s, 0 ≤ z s x := fun x hx ↦
    (hgg'.2.1 s x (Finset.mem_erase.mp hx).1.symm).nonneg
  have h1 : ∑ x ∈ Finset.univ.erase s, w x * z s x ≤
      ∑ x ∈ Finset.univ.erase s, Δ * z s x :=
    Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_right (hw x) (hz0 x hx)
  rw [← Finset.mul_sum] at h1
  have hsum_le : ∑ x ∈ Finset.univ.erase s, z s x ≤ 1 := by
    linarith [hgg'.2.2.2.2.2.1 s, (hgg'.2.2.1 s).nonneg]
  exact h1.trans ((mul_le_mul_of_nonneg_left hsum_le hΔ0).trans_eq (mul_one Δ))

/-- Every solution of `IsCrossTwoHPMFeasible` also satisfies the literal inequalities
`IsLiteralCrossTwoHPMConstraints`. -/
theorem IsCrossTwoHPMFeasible.isLiteralCrossTwoHPMConstraints {n m : ℕ}
    {A : Matrix (Fin n) (Fin m) ℝ} {p : ℝ}
    {zR : Matrix (Fin n) (Fin n) ℝ} {tR : Fin n → ℝ} {gR : Matrix (Fin n) (Fin n) ℝ}
    {uR : Fin n → ℝ}
    {zC : Matrix (Fin m) (Fin m) ℝ} {tC : Fin m → ℝ} {gC : Matrix (Fin m) (Fin m) ℝ}
    {uC : Fin m → ℝ}
    (h : IsCrossTwoHPMFeasible A p zR tR gR uR zC tC gC uC) :
    IsLiteralCrossTwoHPMConstraints A p zR tR gR uR zC tC gC uC := by
  obtain ⟨hhpm, huR0, huC0, huR, huC⟩ :=
    (isCrossTwoHPMFeasible_iff A p zR tR gR uR zC tC gC uC).mp h
  obtain ⟨hR, hC⟩ := (isHPMFeasible_iff zR tR gR zC tC gC).mp hhpm
  have hR' := (isGGFeasible_iff n zR tR gR).mp hR
  have hC' := (isGGFeasible_iff m zC tC gC).mp hC
  refine (isLiteralCrossTwoHPMConstraints_iff A p zR tR gR uR zC tC gC uC).mpr
    ⟨hhpm, fun r s ↦ ?_, fun j l ↦ ?_⟩
  · have herase : (∑ t : Fin n, crossRowWeight A p r t * zR s t) =
        ∑ t ∈ Finset.univ.erase s, crossRowWeight A p r t * zR s t := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s), hR'.1 s, mul_zero, zero_add]
    rw [herase]
    by_cases hrs : r = s
    · subst hrs
      rw [hR'.1 r, sub_zero, mul_one]
      have hle := sum_weight_mul_adj_le_delta (crossRowWeight A p r) hR
        (crossDeltaRow_nonneg A p r) (crossRowWeight_le_crossDeltaRow A p r) r
      linarith [huR0 r]
    · exact huR r s hrs
  · have herase : (∑ c : Fin m, crossColWeight A p j c * zC l c) =
        ∑ c ∈ Finset.univ.erase l, crossColWeight A p j c * zC l c := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l), hC'.1 l, mul_zero, zero_add]
    rw [herase]
    by_cases hjl : j = l
    · subst hjl
      rw [hC'.1 j, sub_zero, mul_one]
      have hle := sum_weight_mul_adj_le_delta (crossColWeight A p j) hC
        (crossDeltaCol_nonneg A p j) (crossColWeight_le_crossDeltaCol A p j) j
      linarith [huC0 j]
    · exact huC j l hjl

/-- Objective function of the 2-steps cross-shaped Hamiltonian path model. -/
noncomputable def crossTwoHPMObjective {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ)
    (zR : Matrix (Fin n) (Fin n) ℝ) (uR : Fin n → ℝ)
    (zC : Matrix (Fin m) (Fin m) ℝ) (uC : Fin m → ℝ) : ℝ :=
  hpmObjective (crossRowWeight A p) (crossColWeight A p) zR zC +
    (∑ r : Fin n, uR r) + (∑ j : Fin m, uC j)

lemma crossTwoHPMObjective_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ)
    (zR : Matrix (Fin n) (Fin n) ℝ) (uR : Fin n → ℝ)
    (zC : Matrix (Fin m) (Fin m) ℝ) (uC : Fin m → ℝ) :
    crossTwoHPMObjective A p zR uR zC uC =
      hpmObjective (crossRowWeight A p) (crossColWeight A p) zR zC +
        (∑ r : Fin n, uR r) + (∑ j : Fin m, uC j) := by
  rfl

private lemma sum_two_step_le_u {d : ℕ} (w : Matrix (Fin d) (Fin d) ℝ)
    (Δ : Fin d → ℝ) (σ : Equiv.Perm (Fin d)) (u : Fin d → ℝ)
    (hu0 : ∀ r : Fin d, 0 ≤ u r)
    (hbigM : ∀ r s : Fin d, r ≠ s →
      (∑ t ∈ Finset.univ.erase s, w r t * ggAdjOfPerm σ s t) -
        Δ r * (1 - ggAdjOfPerm σ r s) ≤ u r) :
    (∑ r : Fin d, ∑ s : Fin d, ∑ t : Fin d,
      if r ≠ s ∧ s ≠ t then w r t * ggAdjOfPerm σ r s * ggAdjOfPerm σ s t else 0) ≤
      ∑ r : Fin d, u r := by
  refine Finset.sum_le_sum fun r _ ↦ ?_
  by_cases hlt : (σ r).val + 1 < d
  · set s₀ : Fin d := σ.symm ⟨(σ r).val + 1, hlt⟩
    have hrs : r ≠ s₀ := fun h ↦ by
      have hv := congrArg (fun x ↦ (σ x).val) h; simp [s₀] at hv
    have hs_eq : (∑ s : Fin d, ∑ t : Fin d,
        if r ≠ s ∧ s ≠ t then w r t * ggAdjOfPerm σ r s * ggAdjOfPerm σ s t else 0) =
        ∑ t ∈ Finset.univ.erase s₀, w r t * ggAdjOfPerm σ s₀ t := by
      rw [Finset.sum_eq_single s₀]
      · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s₀)]
        simp only [hrs, ne_eq, not_true_eq_false, and_false, ↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have hst : s₀ ≠ t := (Finset.mem_erase.mp ht).1.symm
        have h1 : (σ r).val + 1 = (σ s₀).val := by simp [s₀]
        simp [hst, ggAdjOfPerm_apply, h1]
      · intro s _ hs
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        have hne : (σ r).val + 1 ≠ (σ s).val := fun heq ↦
          hs (σ.injective (Fin.ext (by simp [s₀, heq])))
        simp [ggAdjOfPerm_apply, hne]
      · simp
    rw [hs_eq]
    have h1 : ggAdjOfPerm σ r s₀ = 1 := by
      rw [ggAdjOfPerm_eq_one_iff]; simp [s₀]
    have hm := hbigM r s₀ hrs
    rw [h1, sub_self, mul_zero, sub_zero] at hm
    exact hm
  · have hzero : (∑ s : Fin d, ∑ t : Fin d,
        if r ≠ s ∧ s ≠ t then w r t * ggAdjOfPerm σ r s * ggAdjOfPerm σ s t else 0) = 0 := by
      refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun t _ ↦ ?_
      have hne : (σ r).val + 1 ≠ (σ s).val := by have := (σ s).isLt; omega
      simp [ggAdjOfPerm_apply, hne]
    rw [hzero]
    exact hu0 r

/-- Lower-bound soundness on permutation-induced Gavish–Graves tuples (`0 < p`). -/
theorem totalStress_crossTwo_le_crossTwoHPMObjective_of_perm {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) ℝ) {p : ℝ} (hp : 0 < p)
    (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m))
    {uR : Fin n → ℝ} {uC : Fin m → ℝ}
    (hfeas : IsCrossTwoHPMFeasible A p
      (ggAdjOfPerm σr) (ggLastOfPerm σr) (ggFlowOfPerm σr) uR
      (ggAdjOfPerm σc) (ggLastOfPerm σc) (ggFlowOfPerm σc) uC) :
    totalStress A (crossTwoNeighborhood n m) p σr σc ≤
      crossTwoHPMObjective A p (ggAdjOfPerm σr) uR (ggAdjOfPerm σc) uC := by
  obtain ⟨-, huR0, huC0, huR, huC⟩ := (isCrossTwoHPMFeasible_iff _ _ _ _ _ _ _ _ _ _).mp hfeas
  rw [totalStress_crossTwo_eq A hp σr σc, crossTwoHPMObjective_def]
  have h1 := sum_two_step_le_u (crossRowWeight A p) (crossDeltaRow A p) σr uR huR0 huR
  have h2 := sum_two_step_le_u (crossColWeight A p) (crossDeltaCol A p) σc uC huC0 huC
  linarith

private lemma ggTupleEquivPerm_components {d : ℕ} (hd : 0 < d)
    {z : Matrix (Fin d) (Fin d) ℝ} {t : Fin d → ℝ} {g : Matrix (Fin d) (Fin d) ℝ}
    (h : IsGGFeasible d z t g) :
    ∃ σ : Equiv.Perm (Fin d), σ = ggTupleEquivPerm hd ⟨(z, t, g), h⟩ ∧
      ggAdjOfPerm σ = z ∧ ggLastOfPerm σ = t ∧ ggFlowOfPerm σ = g := by
  set σ := ggTupleEquivPerm hd ⟨(z, t, g), h⟩
  have hsymm := (ggTupleEquivPerm hd).symm_apply_apply ⟨(z, t, g), h⟩
  have heq : (ggAdjOfPerm σ, ggLastOfPerm σ, ggFlowOfPerm σ) = (z, t, g) := by
    simpa only [ggTupleEquivPerm_symm_apply] using congrArg Subtype.val hsymm
  exact ⟨σ, rfl, congrArg Prod.fst heq,
    congrArg (fun x ↦ x.2.1) heq, congrArg (fun x ↦ x.2.2) heq⟩

/-- Lower-bound soundness for arbitrary feasible tuples of `IsCrossTwoHPMFeasible` (`0 < p`). -/
theorem totalStress_crossTwo_le_crossTwoHPMObjective {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) ℝ) {p : ℝ} (hp : 0 < p)
    {zR : Matrix (Fin n) (Fin n) ℝ} {tR : Fin n → ℝ} {gR : Matrix (Fin n) (Fin n) ℝ}
    {uR : Fin n → ℝ}
    {zC : Matrix (Fin m) (Fin m) ℝ} {tC : Fin m → ℝ} {gC : Matrix (Fin m) (Fin m) ℝ}
    {uC : Fin m → ℝ}
    (hfeas : IsCrossTwoHPMFeasible A p zR tR gR uR zC tC gC uC) :
    totalStress A (crossTwoNeighborhood n m) p
      (ggTupleEquivPerm ((isHPMFeasible_iff _ _ _ _ _ _).mp hfeas.hpmFeasible).1.pos
        ⟨(zR, tR, gR), ((isHPMFeasible_iff _ _ _ _ _ _).mp hfeas.hpmFeasible).1⟩)
      (ggTupleEquivPerm ((isHPMFeasible_iff _ _ _ _ _ _).mp hfeas.hpmFeasible).2.pos
        ⟨(zC, tC, gC), ((isHPMFeasible_iff _ _ _ _ _ _).mp hfeas.hpmFeasible).2⟩) ≤
      crossTwoHPMObjective A p zR uR zC uC := by
  have hhpm := (isHPMFeasible_iff zR tR gR zC tC gC).mp hfeas.hpmFeasible
  obtain ⟨σr, hσr, hzR, htR, hgR⟩ := ggTupleEquivPerm_components hhpm.1.pos hhpm.1
  obtain ⟨σc, hσc, hzC, htC, hgC⟩ := ggTupleEquivPerm_components hhpm.2.pos hhpm.2
  rw [← hσr, ← hσc, ← hzR, ← hzC]
  apply totalStress_crossTwo_le_crossTwoHPMObjective_of_perm A hp σr σc
  rwa [hzR, htR, hgR, hzC, htC, hgC]

private lemma u_tight_bigM_bound {d : ℕ} (hd : 0 < d) (w : Matrix (Fin d) (Fin d) ℝ)
    (hw0 : ∀ r t : Fin d, 0 ≤ w r t) (Δ : Fin d → ℝ) (hΔ0 : ∀ r : Fin d, 0 ≤ Δ r)
    (hwΔ : ∀ r t : Fin d, w r t ≤ Δ r) (σ : Equiv.Perm (Fin d)) :
    let u : Fin d → ℝ := fun r ↦
      ∑ s : Fin d, ∑ t : Fin d,
        if r ≠ s ∧ s ≠ t then w r t * ggAdjOfPerm σ r s * ggAdjOfPerm σ s t else 0
    (∀ r : Fin d, 0 ≤ u r) ∧
      ∀ r s : Fin d, r ≠ s →
        (∑ t ∈ Finset.univ.erase s, w r t * ggAdjOfPerm σ s t) -
          Δ r * (1 - ggAdjOfPerm σ r s) ≤ u r := by
  let u : Fin d → ℝ := fun r ↦
    ∑ s : Fin d, ∑ t : Fin d,
      if r ≠ s ∧ s ≠ t then w r t * ggAdjOfPerm σ r s * ggAdjOfPerm σ s t else 0
  have hu0 : ∀ r : Fin d, 0 ≤ u r := fun r ↦
    Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun t _ ↦ by
      split_ifs
      · exact mul_nonneg (mul_nonneg (hw0 r t) (ggAdjOfPerm_isBinary σ r s).nonneg)
          (ggAdjOfPerm_isBinary σ s t).nonneg
      · exact le_rfl
  refine ⟨hu0, fun r s hrs ↦ ?_⟩
  rcases ggAdjOfPerm_isBinary σ r s with hz0 | hz1
  · rw [hz0, sub_zero, mul_one]
    have hle := sum_weight_mul_adj_le_delta (w r) (isGGFeasible_of_perm hd σ)
      (hΔ0 r) (hwΔ r) s
    linarith [hu0 r]
  · rw [hz1, sub_self, mul_zero, sub_zero]
    have h1 := (ggAdjOfPerm_eq_one_iff σ r s).mp hz1
    have hu_eq : u r = ∑ t ∈ Finset.univ.erase s, w r t * ggAdjOfPerm σ s t := by
      dsimp only [u]
      rw [Finset.sum_eq_single s]
      · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s)]
        simp only [hrs, ne_eq, not_true_eq_false, and_false, ↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have hst : s ≠ t := (Finset.mem_erase.mp ht).1.symm
        simp [hst, h1]
      · intro s' _ hs'
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        have hne : (σ r).val + 1 ≠ (σ s').val := fun heq ↦
          hs' (σ.injective (Fin.ext (by omega)))
        simp [ggAdjOfPerm_apply, hne]
      · simp
    linarith

/-- Tightness: every pair of permutations `(σr, σc)` with `0 < n`, `0 < m`, `0 < p` lifts to a
feasible tuple of `IsCrossTwoHPMFeasible` achieving `totalStress` with equality. -/
theorem exists_isCrossTwoHPMFeasible_eq {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (A : Matrix (Fin n) (Fin m) ℝ) {p : ℝ} (hp : 0 < p)
    (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) :
    ∃ (uR : Fin n → ℝ) (uC : Fin m → ℝ),
      IsCrossTwoHPMFeasible A p
        (ggAdjOfPerm σr) (ggLastOfPerm σr) (ggFlowOfPerm σr) uR
        (ggAdjOfPerm σc) (ggLastOfPerm σc) (ggFlowOfPerm σc) uC ∧
      crossTwoHPMObjective A p (ggAdjOfPerm σr) uR (ggAdjOfPerm σc) uC =
        totalStress A (crossTwoNeighborhood n m) p σr σc := by
  obtain ⟨huR0, huR⟩ := u_tight_bigM_bound hn (crossRowWeight A p)
    (crossRowWeight_nonneg A p) (crossDeltaRow A p) (crossDeltaRow_nonneg A p)
    (crossRowWeight_le_crossDeltaRow A p) σr
  obtain ⟨huC0, huC⟩ := u_tight_bigM_bound hm (crossColWeight A p)
    (crossColWeight_nonneg A p) (crossDeltaCol A p) (crossDeltaCol_nonneg A p)
    (crossColWeight_le_crossDeltaCol A p) σc
  refine ⟨_, _, (isCrossTwoHPMFeasible_iff _ _ _ _ _ _ _ _ _ _).mpr
    ⟨(isHPMFeasible_iff _ _ _ _ _ _).mpr
      ⟨isGGFeasible_of_perm hn σr, isGGFeasible_of_perm hm σc⟩,
      huR0, huC0, huR, huC⟩, ?_⟩
  rw [crossTwoHPMObjective_def, totalStress_crossTwo_eq A hp σr σc]

/-- Optimality predicate for the repaired 2-steps cross-shaped Hamiltonian path MILP. -/
def IsCrossTwoHPMOptimal {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ)
    (zR : Matrix (Fin n) (Fin n) ℝ) (tR : Fin n → ℝ) (gR : Matrix (Fin n) (Fin n) ℝ)
    (uR : Fin n → ℝ)
    (zC : Matrix (Fin m) (Fin m) ℝ) (tC : Fin m → ℝ) (gC : Matrix (Fin m) (Fin m) ℝ)
    (uC : Fin m → ℝ) : Prop :=
  IsCrossTwoHPMFeasible A p zR tR gR uR zC tC gC uC ∧
    ∀ zR' tR' gR' uR' zC' tC' gC' uC',
      IsCrossTwoHPMFeasible A p zR' tR' gR' uR' zC' tC' gC' uC' →
        crossTwoHPMObjective A p zR uR zC uC ≤ crossTwoHPMObjective A p zR' uR' zC' uC'

lemma isCrossTwoHPMOptimal_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ)
    (zR : Matrix (Fin n) (Fin n) ℝ) (tR : Fin n → ℝ) (gR : Matrix (Fin n) (Fin n) ℝ)
    (uR : Fin n → ℝ)
    (zC : Matrix (Fin m) (Fin m) ℝ) (tC : Fin m → ℝ) (gC : Matrix (Fin m) (Fin m) ℝ)
    (uC : Fin m → ℝ) :
    IsCrossTwoHPMOptimal A p zR tR gR uR zC tC gC uC =
      (IsCrossTwoHPMFeasible A p zR tR gR uR zC tC gC uC ∧
        ∀ zR' tR' gR' uR' zC' tC' gC' uC',
          IsCrossTwoHPMFeasible A p zR' tR' gR' uR' zC' tC' gC' uC' →
            crossTwoHPMObjective A p zR uR zC uC ≤
              crossTwoHPMObjective A p zR' uR' zC' uC') := by
  rfl

lemma isCrossTwoHPMOptimal_iff {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (p : ℝ)
    (zR : Matrix (Fin n) (Fin n) ℝ) (tR : Fin n → ℝ) (gR : Matrix (Fin n) (Fin n) ℝ)
    (uR : Fin n → ℝ)
    (zC : Matrix (Fin m) (Fin m) ℝ) (tC : Fin m → ℝ) (gC : Matrix (Fin m) (Fin m) ℝ)
    (uC : Fin m → ℝ) :
    IsCrossTwoHPMOptimal A p zR tR gR uR zC tC gC uC ↔
      IsCrossTwoHPMFeasible A p zR tR gR uR zC tC gC uC ∧
        ∀ zR' tR' gR' uR' zC' tC' gC' uC',
          IsCrossTwoHPMFeasible A p zR' tR' gR' uR' zC' tC' gC' uC' →
            crossTwoHPMObjective A p zR uR zC uC ≤
              crossTwoHPMObjective A p zR' uR' zC' uC' :=
  Iff.rfl

/-- Exact equivalence between `IsCrossTwoHPMOptimal` and `IsOptimalStressSeriation` on
`crossTwoNeighborhood n m` (`0 < p`). -/
theorem isCrossTwoHPMOptimal_iff_isOptimalStressSeriation {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) ℝ) {p : ℝ} (hp : 0 < p)
    (zR : Matrix (Fin n) (Fin n) ℝ) (tR : Fin n → ℝ) (gR : Matrix (Fin n) (Fin n) ℝ)
    (uR : Fin n → ℝ)
    (zC : Matrix (Fin m) (Fin m) ℝ) (tC : Fin m → ℝ) (gC : Matrix (Fin m) (Fin m) ℝ)
    (uC : Fin m → ℝ) :
    IsCrossTwoHPMOptimal A p zR tR gR uR zC tC gC uC ↔
      IsCrossTwoHPMFeasible A p zR tR gR uR zC tC gC uC ∧
        ∃ (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)),
          zR = ggAdjOfPerm σr ∧ tR = ggLastOfPerm σr ∧ gR = ggFlowOfPerm σr ∧
          zC = ggAdjOfPerm σc ∧ tC = ggLastOfPerm σc ∧ gC = ggFlowOfPerm σc ∧
          IsOptimalStressSeriation A (crossTwoNeighborhood n m) p σr σc ∧
          crossTwoHPMObjective A p zR uR zC uC =
            totalStress A (crossTwoNeighborhood n m) p σr σc := by
  rw [isCrossTwoHPMOptimal_iff]
  constructor
  · rintro ⟨hfeas, hopt⟩
    have hhpm := (isHPMFeasible_iff zR tR gR zC tC gC).mp hfeas.hpmFeasible
    have hn := hhpm.1.pos
    have hm := hhpm.2.pos
    obtain ⟨⟨σr, hzR, htR, hgR⟩, ⟨σc, hzC, htC, hgC⟩⟩ :=
      (isHPMFeasible_iff_exists_perm hn hm zR tR gR zC tC gC).mp hfeas.hpmFeasible
    have hfeas' : IsCrossTwoHPMFeasible A p
        (ggAdjOfPerm σr) (ggLastOfPerm σr) (ggFlowOfPerm σr) uR
        (ggAdjOfPerm σc) (ggLastOfPerm σc) (ggFlowOfPerm σc) uC := by
      rwa [← hzR, ← htR, ← hgR, ← hzC, ← htC, ← hgC]
    have hlow : totalStress A (crossTwoNeighborhood n m) p σr σc ≤
        crossTwoHPMObjective A p zR uR zC uC := by
      rw [hzR, hzC]
      exact totalStress_crossTwo_le_crossTwoHPMObjective_of_perm A hp σr σc hfeas'
    obtain ⟨uR₀, uC₀, hfeas₀, heq₀⟩ := exists_isCrossTwoHPMFeasible_eq hn hm A hp σr σc
    have heq : crossTwoHPMObjective A p zR uR zC uC =
        totalStress A (crossTwoNeighborhood n m) p σr σc :=
      le_antisymm ((hopt _ _ _ _ _ _ _ _ hfeas₀).trans_eq heq₀) hlow
    refine ⟨hfeas, σr, σc, hzR, htR, hgR, hzC, htC, hgC,
      (isOptimalStressSeriation_iff _ _ _ _ _).mpr fun τr τc ↦ ?_, heq⟩
    obtain ⟨uR', uC', hfeas_τ, heq_τ⟩ := exists_isCrossTwoHPMFeasible_eq hn hm A hp τr τc
    exact (heq.symm.trans_le (hopt _ _ _ _ _ _ _ _ hfeas_τ)).trans_eq heq_τ
  · rintro ⟨hfeas, σr, σc, rfl, rfl, rfl, rfl, rfl, rfl, hser, heq⟩
    refine ⟨hfeas, fun zR' tR' gR' uR' zC' tC' gC' uC' hfeas' ↦ ?_⟩
    have hle := totalStress_crossTwo_le_crossTwoHPMObjective A hp hfeas'
    exact (heq.trans_le ((isOptimalStressSeriation_iff _ _ _ _ _).mp hser _ _)).trans hle

theorem exists_isCrossTwoHPMOptimal {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (A : Matrix (Fin n) (Fin m) ℝ) {p : ℝ} (hp : 0 < p) :
    ∃ zR tR gR uR zC tC gC uC, IsCrossTwoHPMOptimal A p zR tR gR uR zC tC gC uC := by
  obtain ⟨σr, σc, hopt, -⟩ := exists_isOptimalStressSeriation A (crossTwoNeighborhood n m) p
  obtain ⟨uR, uC, hfeas, heq⟩ := exists_isCrossTwoHPMFeasible_eq hn hm A hp σr σc
  exact ⟨ggAdjOfPerm σr, ggLastOfPerm σr, ggFlowOfPerm σr, uR,
    ggAdjOfPerm σc, ggLastOfPerm σc, ggFlowOfPerm σc, uC,
    (isCrossTwoHPMOptimal_iff_isOptimalStressSeriation A hp _ _ _ _ _ _ _ _).mpr
      ⟨hfeas, σr, σc, rfl, rfl, rfl, rfl, rfl, rfl, hopt, heq⟩⟩

/-- Feasibility predicate for the coordinated square 2-steps cross-shaped Hamiltonian path
model (`σr = σc`, sharing a single Gavish–Graves tuple `(z, t, g)`). -/
def IsCoordCrossTwoHPMFeasible {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (p : ℝ)
    (z : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℝ) (g : Matrix (Fin n) (Fin n) ℝ)
    (uR uC : Fin n → ℝ) : Prop :=
  IsCrossTwoHPMFeasible A p z t g uR z t g uC

lemma isCoordCrossTwoHPMFeasible_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (p : ℝ)
    (z : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℝ) (g : Matrix (Fin n) (Fin n) ℝ)
    (uR uC : Fin n → ℝ) :
    IsCoordCrossTwoHPMFeasible A p z t g uR uC =
      IsCrossTwoHPMFeasible A p z t g uR z t g uC := by
  rfl

@[simp]
lemma isCoordCrossTwoHPMFeasible_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (p : ℝ)
    (z : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℝ) (g : Matrix (Fin n) (Fin n) ℝ)
    (uR uC : Fin n → ℝ) :
    IsCoordCrossTwoHPMFeasible A p z t g uR uC ↔
      IsCrossTwoHPMFeasible A p z t g uR z t g uC :=
  Iff.rfl

/-- Objective function of the coordinated square 2-steps cross-shaped model. -/
noncomputable def coordCrossTwoHPMObjective {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (p : ℝ)
    (z : Matrix (Fin n) (Fin n) ℝ) (uR uC : Fin n → ℝ) : ℝ :=
  crossTwoHPMObjective A p z uR z uC

lemma coordCrossTwoHPMObjective_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (p : ℝ)
    (z : Matrix (Fin n) (Fin n) ℝ) (uR uC : Fin n → ℝ) :
    coordCrossTwoHPMObjective A p z uR uC = crossTwoHPMObjective A p z uR z uC := by
  rfl

theorem coordCrossTwoHPMObjective_eq_coordHpmObjective_add {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (p : ℝ)
    (z : Matrix (Fin n) (Fin n) ℝ) (uR uC : Fin n → ℝ) :
    coordCrossTwoHPMObjective A p z uR uC =
      coordHpmObjective (crossRowWeight A p) (crossColWeight A p) z +
        (∑ r : Fin n, uR r) + (∑ j : Fin n, uC j) := by
  rw [coordCrossTwoHPMObjective_def, crossTwoHPMObjective_def, coordHpmObjective_eq_hpmObjective]

/-- Optimality predicate for the coordinated square 2-steps cross-shaped MILP. -/
def IsCoordCrossTwoHPMOptimal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (p : ℝ)
    (z : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℝ) (g : Matrix (Fin n) (Fin n) ℝ)
    (uR uC : Fin n → ℝ) : Prop :=
  IsCoordCrossTwoHPMFeasible A p z t g uR uC ∧
    ∀ z' t' g' uR' uC',
      IsCoordCrossTwoHPMFeasible A p z' t' g' uR' uC' →
        coordCrossTwoHPMObjective A p z uR uC ≤ coordCrossTwoHPMObjective A p z' uR' uC'

lemma isCoordCrossTwoHPMOptimal_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (p : ℝ)
    (z : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℝ) (g : Matrix (Fin n) (Fin n) ℝ)
    (uR uC : Fin n → ℝ) :
    IsCoordCrossTwoHPMOptimal A p z t g uR uC =
      (IsCoordCrossTwoHPMFeasible A p z t g uR uC ∧
        ∀ z' t' g' uR' uC',
          IsCoordCrossTwoHPMFeasible A p z' t' g' uR' uC' →
            coordCrossTwoHPMObjective A p z uR uC ≤
              coordCrossTwoHPMObjective A p z' uR' uC') := by
  rfl

lemma isCoordCrossTwoHPMOptimal_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (p : ℝ)
    (z : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℝ) (g : Matrix (Fin n) (Fin n) ℝ)
    (uR uC : Fin n → ℝ) :
    IsCoordCrossTwoHPMOptimal A p z t g uR uC ↔
      IsCoordCrossTwoHPMFeasible A p z t g uR uC ∧
        ∀ z' t' g' uR' uC',
          IsCoordCrossTwoHPMFeasible A p z' t' g' uR' uC' →
            coordCrossTwoHPMObjective A p z uR uC ≤
              coordCrossTwoHPMObjective A p z' uR' uC' :=
  Iff.rfl

theorem totalStress_crossTwo_le_coordCrossTwoHPMObjective {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) {p : ℝ} (hp : 0 < p)
    {z : Matrix (Fin n) (Fin n) ℝ} {t : Fin n → ℝ} {g : Matrix (Fin n) (Fin n) ℝ}
    {uR uC : Fin n → ℝ}
    (hfeas : IsCoordCrossTwoHPMFeasible A p z t g uR uC) :
    let hgg := ((isHPMFeasible_iff z t g z t g).mp
      ((isCoordCrossTwoHPMFeasible_iff A p z t g uR uC).mp hfeas).hpmFeasible).1
    let σ := ggTupleEquivPerm hgg.pos ⟨(z, t, g), hgg⟩
    totalStress A (crossTwoNeighborhood n n) p σ σ ≤
      coordCrossTwoHPMObjective A p z uR uC := by
  rw [coordCrossTwoHPMObjective_def]
  exact totalStress_crossTwo_le_crossTwoHPMObjective A hp
    ((isCoordCrossTwoHPMFeasible_iff A p z t g uR uC).mp hfeas)

theorem exists_isCoordCrossTwoHPMFeasible_eq {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℝ) {p : ℝ} (hp : 0 < p) (σ : Equiv.Perm (Fin n)) :
    ∃ uR uC : Fin n → ℝ,
      IsCoordCrossTwoHPMFeasible A p
        (ggAdjOfPerm σ) (ggLastOfPerm σ) (ggFlowOfPerm σ) uR uC ∧
      coordCrossTwoHPMObjective A p (ggAdjOfPerm σ) uR uC =
        totalStress A (crossTwoNeighborhood n n) p σ σ :=
  exists_isCrossTwoHPMFeasible_eq hn hn A hp σ σ

theorem isCoordCrossTwoHPMOptimal_iff_isOptimalCoordStressSeriation {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) {p : ℝ} (hp : 0 < p)
    (z : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℝ) (g : Matrix (Fin n) (Fin n) ℝ)
    (uR uC : Fin n → ℝ) :
    IsCoordCrossTwoHPMOptimal A p z t g uR uC ↔
      IsCoordCrossTwoHPMFeasible A p z t g uR uC ∧
        ∃ σ : Equiv.Perm (Fin n),
          z = ggAdjOfPerm σ ∧ t = ggLastOfPerm σ ∧ g = ggFlowOfPerm σ ∧
          IsOptimalCoordStressSeriation A (crossTwoNeighborhood n n) p σ ∧
          coordCrossTwoHPMObjective A p z uR uC =
            totalStress A (crossTwoNeighborhood n n) p σ σ := by
  rw [isCoordCrossTwoHPMOptimal_iff]
  constructor
  · rintro ⟨hfeas, hopt⟩
    have hf := (isCoordCrossTwoHPMFeasible_iff A p z t g uR uC).mp hfeas
    have hgg := ((isHPMFeasible_iff z t g z t g).mp hf.hpmFeasible).1
    have hn := hgg.pos
    obtain ⟨σ, hz, ht, hg⟩ := (isGGFeasible_iff_exists_perm hn z t g).mp hgg
    have hfeas' : IsCrossTwoHPMFeasible A p
        (ggAdjOfPerm σ) (ggLastOfPerm σ) (ggFlowOfPerm σ) uR
        (ggAdjOfPerm σ) (ggLastOfPerm σ) (ggFlowOfPerm σ) uC := by
      rwa [← hz, ← ht, ← hg]
    have hlow : totalStress A (crossTwoNeighborhood n n) p σ σ ≤
        coordCrossTwoHPMObjective A p z uR uC := by
      rw [coordCrossTwoHPMObjective_def, hz]
      exact totalStress_crossTwo_le_crossTwoHPMObjective_of_perm A hp σ σ hfeas'
    obtain ⟨uR₀, uC₀, hfeas₀, heq₀⟩ := exists_isCoordCrossTwoHPMFeasible_eq hn A hp σ
    have heq : coordCrossTwoHPMObjective A p z uR uC =
        totalStress A (crossTwoNeighborhood n n) p σ σ :=
      le_antisymm ((hopt _ _ _ _ _ hfeas₀).trans_eq heq₀) hlow
    refine ⟨hfeas, σ, hz, ht, hg,
      (isOptimalCoordStressSeriation_iff _ _ _ _).mpr fun τ ↦ ?_, heq⟩
    obtain ⟨uR', uC', hfeas_τ, heq_τ⟩ := exists_isCoordCrossTwoHPMFeasible_eq hn A hp τ
    exact (heq.symm.trans_le (hopt _ _ _ _ _ hfeas_τ)).trans_eq heq_τ
  · rintro ⟨hfeas, σ, rfl, rfl, rfl, hser, heq⟩
    refine ⟨hfeas, fun z' t' g' uR' uC' hfeas' ↦ ?_⟩
    have hle := totalStress_crossTwo_le_coordCrossTwoHPMObjective A hp hfeas'
    exact (heq.trans_le ((isOptimalCoordStressSeriation_iff _ _ _ _).mp hser _)).trans hle

theorem exists_isCoordCrossTwoHPMOptimal {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℝ) {p : ℝ} (hp : 0 < p) :
    ∃ z t g uR uC, IsCoordCrossTwoHPMOptimal A p z t g uR uC := by
  obtain ⟨σ, hopt, -⟩ := exists_isOptimalCoordStressSeriation A (crossTwoNeighborhood n n) p
  obtain ⟨uR, uC, hfeas, heq⟩ := exists_isCoordCrossTwoHPMFeasible_eq hn A hp σ
  exact ⟨ggAdjOfPerm σ, ggLastOfPerm σ, ggFlowOfPerm σ, uR, uC,
    (isCoordCrossTwoHPMOptimal_iff_isOptimalCoordStressSeriation A hp _ _ _ _ _).mpr
      ⟨hfeas, σ, rfl, rfl, rfl, hopt, heq⟩⟩

end CrossTwoHPM

/-! ### Tailoring seriation through linear constraints in Gavish–Graves variables -/

section TailoredConstraints

/-- Outgoing flow sum of `ggFlowOfPerm σ` at vertex `i`: equals `0` at the terminal path vertex
`(σ i).val + 1 = n`, and `((σ i : ℕ) : ℝ) + 1` at every non-terminal vertex. -/
theorem sum_ggFlowOfPerm_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    ∑ k : Fin n, ggFlowOfPerm σ i k =
      if (σ i).val + 1 = n then 0 else ((σ i : ℕ) : ℝ) + 1 := by
  have hi := (σ i).isLt
  split_ifs with hlast
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk := (σ k).isLt
    simp [ggFlowOfPerm_apply, show (σ i).val + 1 ≠ (σ k).val by omega]
  · have hlt : (σ i).val + 1 < n := by omega
    set k₀ : Fin n := σ.symm ⟨(σ i).val + 1, hlt⟩
    rw [Finset.sum_eq_single k₀]
    · have h1 : (σ i).val + 1 = (σ k₀).val := by simp [k₀]
      simp [ggFlowOfPerm_apply, h1]
    · intro k _ hk
      have hne : (σ i).val + 1 ≠ (σ k).val := fun heq ↦
        hk (σ.injective (Fin.ext (by simp [k₀, heq])))
      simp [ggFlowOfPerm_apply, hne]
    · simp

/-- Exact 1-indexed vertex-position identity on permutation-induced Gavish–Graves variables:
adding `(n : ℝ) * ggLastOfPerm σ i` restores the missing terminal position `n`. -/
theorem sum_ggFlowOfPerm_add_mul_ggLastOfPerm_eq {n : ℕ} (σ : Equiv.Perm (Fin n))
    (i : Fin n) :
    (∑ k : Fin n, ggFlowOfPerm σ i k) + (n : ℝ) * ggLastOfPerm σ i =
      ((σ i : ℕ) : ℝ) + 1 := by
  rw [sum_ggFlowOfPerm_eq, ggLastOfPerm_apply]
  split_ifs with hlast
  · have hcast : ((σ i : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hlast
    linarith
  · ring

/-- Exact Gavish–Graves vertex-position identity for variables `(t, g)` induced by `σ`. -/
theorem sum_ggFlow_add_mul_last_eq_of_eq {n : ℕ} {t : Fin n → ℝ}
    {g : Matrix (Fin n) (Fin n) ℝ} {σ : Equiv.Perm (Fin n)}
    (ht : t = ggLastOfPerm σ) (hg : g = ggFlowOfPerm σ) (i : Fin n) :
    (∑ k : Fin n, g i k) + (n : ℝ) * t i = ((σ i : ℕ) : ℝ) + 1 := by
  subst ht; subst hg
  exact sum_ggFlowOfPerm_add_mul_ggLastOfPerm_eq σ i

/-- Exact Gavish–Graves vertex-position identity for any feasible tuple `(z, t, g)` (`0 < n`),
expressed via the induced permutation `ggTupleEquivPerm hn ⟨(z, t, g), h⟩`. -/
theorem sum_ggFlow_add_mul_last_eq {n : ℕ} (hn : 0 < n) {z : Matrix (Fin n) (Fin n) ℝ}
    {t : Fin n → ℝ} {g : Matrix (Fin n) (Fin n) ℝ} (h : IsGGFeasible n z t g) (i : Fin n) :
    (∑ k : Fin n, g i k) + (n : ℝ) * t i =
      (((ggTupleEquivPerm hn ⟨(z, t, g), h⟩) i : ℕ) : ℝ) + 1 := by
  obtain ⟨σ, hσ, _, ht, hg⟩ := ggTupleEquivPerm_components hn h
  rw [← hσ]
  exact sum_ggFlow_add_mul_last_eq_of_eq ht.symm hg.symm i

/-- Repaired cluster-based protection constraint: bounds pairwise differences of vertex positions
`(∑ k, g i k) + n * t i` across `C` by `κ`. -/
def SatisfiesClusterBound (n : ℕ) (g : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℝ)
    (C : Finset (Fin n)) (κ : ℕ) : Prop :=
  ∀ i ∈ C, ∀ j ∈ C,
    |((∑ k : Fin n, g i k) + (n : ℝ) * t i) -
      ((∑ k : Fin n, g j k) + (n : ℝ) * t j)| ≤ (κ : ℝ)

lemma satisfiesClusterBound_def (n : ℕ) (g : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℝ)
    (C : Finset (Fin n)) (κ : ℕ) :
    SatisfiesClusterBound n g t C κ =
      (∀ i ∈ C, ∀ j ∈ C,
        |((∑ k : Fin n, g i k) + (n : ℝ) * t i) -
          ((∑ k : Fin n, g j k) + (n : ℝ) * t j)| ≤ (κ : ℝ)) := by
  rfl

@[simp]
lemma satisfiesClusterBound_iff (n : ℕ) (g : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℝ)
    (C : Finset (Fin n)) (κ : ℕ) :
    SatisfiesClusterBound n g t C κ ↔
      ∀ i ∈ C, ∀ j ∈ C,
        |((∑ k : Fin n, g i k) + (n : ℝ) * t i) -
          ((∑ k : Fin n, g j k) + (n : ℝ) * t j)| ≤ (κ : ℝ) :=
  Iff.rfl

/-- Pure linear-inequality reformulation of `SatisfiesClusterBound` (exploiting symmetry in
`(i, j) ∈ C × C`). -/
theorem satisfiesClusterBound_iff_linear (n : ℕ) (g : Matrix (Fin n) (Fin n) ℝ)
    (t : Fin n → ℝ) (C : Finset (Fin n)) (κ : ℕ) :
    SatisfiesClusterBound n g t C κ ↔
      ∀ i ∈ C, ∀ j ∈ C,
        ((∑ k : Fin n, g i k) + (n : ℝ) * t i) -
          ((∑ k : Fin n, g j k) + (n : ℝ) * t j) ≤ (κ : ℝ) := by
  rw [satisfiesClusterBound_iff]
  constructor
  · exact fun h i hi j hj ↦ (le_abs_self _).trans (h i hi j hj)
  · intro h i hi j hj
    exact abs_le.mpr ⟨by linarith [h j hj i hi], h i hi j hj⟩

/-- Exact equivalence between `SatisfiesClusterBound` on permutation-induced Gavish–Graves
variables and pairwise index-distance bound `|(σ i : ℤ) - (σ j : ℤ)| ≤ κ` on `C`. -/
theorem satisfiesClusterBound_of_perm_iff {n : ℕ} (σ : Equiv.Perm (Fin n))
    (C : Finset (Fin n)) (κ : ℕ) :
    SatisfiesClusterBound n (ggFlowOfPerm σ) (ggLastOfPerm σ) C κ ↔
      ∀ i ∈ C, ∀ j ∈ C, |(σ i : ℤ) - (σ j : ℤ)| ≤ (κ : ℤ) := by
  rw [satisfiesClusterBound_iff]
  refine forall₂_congr fun i _ ↦ forall₂_congr fun j _ ↦ ?_
  rw [sum_ggFlowOfPerm_add_mul_ggLastOfPerm_eq, sum_ggFlowOfPerm_add_mul_ggLastOfPerm_eq]
  have hsub : (((σ i : ℕ) : ℝ) + 1) - (((σ j : ℕ) : ℝ) + 1) =
      (((σ i : ℤ) - (σ j : ℤ) : ℤ) : ℝ) := by
    push_cast; ring
  rw [hsub, ← Int.cast_abs]
  exact_mod_cast Iff.rfl

/-- Exact equivalence between `SatisfiesClusterBound` and pairwise permutation-position distance
on any feasible Gavish–Graves tuple `(z, t, g)` (`0 < n`). -/
theorem satisfiesClusterBound_iff_perm_dist_le {n : ℕ} (hn : 0 < n)
    {z : Matrix (Fin n) (Fin n) ℝ} {t : Fin n → ℝ} {g : Matrix (Fin n) (Fin n) ℝ}
    (h : IsGGFeasible n z t g) (C : Finset (Fin n)) (κ : ℕ) :
    SatisfiesClusterBound n g t C κ ↔
      ∀ i ∈ C, ∀ j ∈ C,
        |((ggTupleEquivPerm hn ⟨(z, t, g), h⟩ i : ℤ) -
          (ggTupleEquivPerm hn ⟨(z, t, g), h⟩ j : ℤ))| ≤ (κ : ℤ) := by
  obtain ⟨σ, hσ, _, ht, hg⟩ := ggTupleEquivPerm_components hn h
  rw [← hσ, ← ht, ← hg]
  exact satisfiesClusterBound_of_perm_iff σ C κ

/-- Literal cluster constraint `|∑_k g_{ik} - ∑_k g_{jk}| ≤ κ` omitting the terminal-vertex term
`n * t_i`. -/
def SatisfiesLiteralClusterBound (n : ℕ) (g : Matrix (Fin n) (Fin n) ℝ)
    (C : Finset (Fin n)) (κ : ℕ) : Prop :=
  ∀ i ∈ C, ∀ j ∈ C,
    |(∑ k : Fin n, g i k) - (∑ k : Fin n, g j k)| ≤ (κ : ℝ)

lemma satisfiesLiteralClusterBound_def (n : ℕ) (g : Matrix (Fin n) (Fin n) ℝ)
    (C : Finset (Fin n)) (κ : ℕ) :
    SatisfiesLiteralClusterBound n g C κ =
      (∀ i ∈ C, ∀ j ∈ C,
        |(∑ k : Fin n, g i k) - (∑ k : Fin n, g j k)| ≤ (κ : ℝ)) := by
  rfl

@[simp]
lemma satisfiesLiteralClusterBound_iff (n : ℕ) (g : Matrix (Fin n) (Fin n) ℝ)
    (C : Finset (Fin n)) (κ : ℕ) :
    SatisfiesLiteralClusterBound n g C κ ↔
      ∀ i ∈ C, ∀ j ∈ C,
        |(∑ k : Fin n, g i k) - (∑ k : Fin n, g j k)| ≤ (κ : ℝ) :=
  Iff.rfl

/-- Repaired linear position-subset specification in the Gavish–Graves model, linking the path
position `(∑ k, g i k) + n * t i` to an auxiliary binary assignment matrix `p` and constraining
`∑ k ∈ P, p i k = 1` for every `i ∈ C`. -/
def IsPositionSubsetLinked (n : ℕ) (g : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℝ)
    (p : Matrix (Fin n) (Fin n) ℝ) (C P : Finset (Fin n)) : Prop :=
  IsAssignmentMatrix p ∧
    (∀ i : Fin n,
      (∑ k : Fin n, g i k) + (n : ℝ) * t i =
        ∑ k : Fin n, (((k : ℕ) : ℝ) + 1) * p i k) ∧
    (∀ i ∈ C, ∑ k ∈ P, p i k = 1)

lemma isPositionSubsetLinked_def (n : ℕ) (g : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℝ)
    (p : Matrix (Fin n) (Fin n) ℝ) (C P : Finset (Fin n)) :
    IsPositionSubsetLinked n g t p C P =
      (IsAssignmentMatrix p ∧
        (∀ i : Fin n,
          (∑ k : Fin n, g i k) + (n : ℝ) * t i =
            ∑ k : Fin n, (((k : ℕ) : ℝ) + 1) * p i k) ∧
        (∀ i ∈ C, ∑ k ∈ P, p i k = 1)) := by
  rfl

@[simp]
lemma isPositionSubsetLinked_iff (n : ℕ) (g : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℝ)
    (p : Matrix (Fin n) (Fin n) ℝ) (C P : Finset (Fin n)) :
    IsPositionSubsetLinked n g t p C P ↔
      IsAssignmentMatrix p ∧
        (∀ i : Fin n,
          (∑ k : Fin n, g i k) + (n : ℝ) * t i =
            ∑ k : Fin n, (((k : ℕ) : ℝ) + 1) * p i k) ∧
        (∀ i ∈ C, ∑ k ∈ P, p i k = 1) :=
  Iff.rfl

private lemma sum_pos_mul_assignMatrixOfPerm {n : ℕ} (τ : Equiv.Perm (Fin n)) (i : Fin n) :
    ∑ k : Fin n, (((k : ℕ) : ℝ) + 1) * assignMatrixOfPerm τ i k = ((τ i : ℕ) : ℝ) + 1 := by
  rw [Finset.sum_eq_single (τ i)]
  · simp
  · intro k _ hk; simp [hk.symm]
  · simp

private lemma sum_subset_assignMatrixOfPerm {n : ℕ} (σ : Equiv.Perm (Fin n))
    (P : Finset (Fin n)) (i : Fin n) :
    (∑ k ∈ P, assignMatrixOfPerm σ i k = 1) ↔ σ i ∈ P := by
  by_cases hmem : σ i ∈ P
  · rw [Finset.sum_eq_single (σ i)]
    · simp [hmem]
    · intro k _ hk; simp [hk.symm]
    · intro hnot; exact absurd hmem hnot
  · have hzero : ∑ k ∈ P, assignMatrixOfPerm σ i k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hne : σ i ≠ k := fun heq ↦ hmem (heq ▸ hk)
      simp [hne]
    rw [hzero]
    simp [hmem]

/-- The linear position-linking equation uniquely forces the auxiliary binary assignment matrix
`p` to equal `assignMatrixOfPerm σ`. -/
theorem eq_assignMatrixOfPerm_of_position_linked {n : ℕ} (σ : Equiv.Perm (Fin n))
    {p : Matrix (Fin n) (Fin n) ℝ} (hp : IsAssignmentMatrix p)
    (hlink : ∀ i : Fin n,
      (∑ k : Fin n, ggFlowOfPerm σ i k) + (n : ℝ) * ggLastOfPerm σ i =
        ∑ k : Fin n, (((k : ℕ) : ℝ) + 1) * p i k) :
    p = assignMatrixOfPerm σ := by
  set τ := permOfAssignMatrix p hp
  have hpτ : assignMatrixOfPerm τ = p := assignMatrixOfPerm_permOfAssignMatrix p hp
  have hστ : τ = σ := by
    ext i
    have hi := hlink i
    rw [sum_ggFlowOfPerm_add_mul_ggLastOfPerm_eq, ← hpτ, sum_pos_mul_assignMatrixOfPerm] at hi
    have hnat : ((σ i : ℕ) : ℝ) = ((τ i : ℕ) : ℝ) := by linarith
    exact (Nat.cast_injective (R := ℝ) hnat).symm
  rw [← hpτ, hστ]

/-- Pointwise characterization of `IsPositionSubsetLinked` on permutation-induced Gavish–Graves
variables. -/
theorem isPositionSubsetLinked_of_perm_iff {n : ℕ} (σ : Equiv.Perm (Fin n))
    (p : Matrix (Fin n) (Fin n) ℝ) (C P : Finset (Fin n)) :
    IsPositionSubsetLinked n (ggFlowOfPerm σ) (ggLastOfPerm σ) p C P ↔
      p = assignMatrixOfPerm σ ∧ ∀ i ∈ C, σ i ∈ P := by
  rw [isPositionSubsetLinked_iff]
  constructor
  · rintro ⟨hp, hlink, hsub⟩
    have hp_eq := eq_assignMatrixOfPerm_of_position_linked σ hp hlink
    subst hp_eq
    exact ⟨rfl, fun i hi ↦ (sum_subset_assignMatrixOfPerm σ P i).mp (hsub i hi)⟩
  · rintro ⟨rfl, hmem⟩
    refine ⟨isAssignmentMatrix_assignMatrixOfPerm σ, fun i ↦ ?_,
      fun i hi ↦ (sum_subset_assignMatrixOfPerm σ P i).mpr (hmem i hi)⟩
    rw [sum_ggFlowOfPerm_add_mul_ggLastOfPerm_eq, sum_pos_mul_assignMatrixOfPerm]

/-- Existential position-subset characterization on permutation-induced Gavish–Graves
variables. -/
theorem exists_isPositionSubsetLinked_of_perm_iff {n : ℕ} (σ : Equiv.Perm (Fin n))
    (C P : Finset (Fin n)) :
    (∃ p : Matrix (Fin n) (Fin n) ℝ,
      IsPositionSubsetLinked n (ggFlowOfPerm σ) (ggLastOfPerm σ) p C P) ↔
      ∀ i ∈ C, σ i ∈ P := by
  simp_rw [isPositionSubsetLinked_of_perm_iff]
  exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨assignMatrixOfPerm σ, rfl, h⟩⟩

/-- Exact equivalence between existence of a linked position-assignment matrix `p` and
`∀ i ∈ C, σ i ∈ P` for any feasible Gavish–Graves tuple `(z, t, g)` (`0 < n`). -/
theorem isPositionSubsetLinked_iff_perm_mem {n : ℕ} (hn : 0 < n)
    {z : Matrix (Fin n) (Fin n) ℝ} {t : Fin n → ℝ} {g : Matrix (Fin n) (Fin n) ℝ}
    (h : IsGGFeasible n z t g) (C P : Finset (Fin n)) :
    (∃ p : Matrix (Fin n) (Fin n) ℝ, IsPositionSubsetLinked n g t p C P) ↔
      ∀ i ∈ C, ggTupleEquivPerm hn ⟨(z, t, g), h⟩ i ∈ P := by
  obtain ⟨σ, hσ, _, ht, hg⟩ := ggTupleEquivPerm_components hn h
  rw [← hσ, ← ht, ← hg]
  exact exists_isPositionSubsetLinked_of_perm_iff σ C P

/-- Literal position specification `∀ i ∈ C, ∑ k ∈ P, g i k = 1` summing flow entries `g i k`
directly over `P`. -/
def SatisfiesLiteralPositionSpec (n : ℕ) (g : Matrix (Fin n) (Fin n) ℝ)
    (C P : Finset (Fin n)) : Prop :=
  ∀ i ∈ C, ∑ k ∈ P, g i k = 1

lemma satisfiesLiteralPositionSpec_def (n : ℕ) (g : Matrix (Fin n) (Fin n) ℝ)
    (C P : Finset (Fin n)) :
    SatisfiesLiteralPositionSpec n g C P = (∀ i ∈ C, ∑ k ∈ P, g i k = 1) := by
  rfl

@[simp]
lemma satisfiesLiteralPositionSpec_iff (n : ℕ) (g : Matrix (Fin n) (Fin n) ℝ)
    (C P : Finset (Fin n)) :
    SatisfiesLiteralPositionSpec n g C P ↔ ∀ i ∈ C, ∑ k ∈ P, g i k = 1 :=
  Iff.rfl

/-- Under `ggFlowOfPerm σ`, satisfying `SatisfiesLiteralPositionSpec` forces every `i ∈ C` to
occupy the initial position `(σ i).val = 0` (since any positive position produces flow `0` or
`≥ 2`). -/
theorem satisfiesLiteralPositionSpec_ggFlowOfPerm_val_eq_zero {n : ℕ}
    {σ : Equiv.Perm (Fin n)} {C P : Finset (Fin n)}
    (h : SatisfiesLiteralPositionSpec n (ggFlowOfPerm σ) C P) {i : Fin n} (hi : i ∈ C) :
    (σ i).val = 0 := by
  have hsum := (satisfiesLiteralPositionSpec_iff n (ggFlowOfPerm σ) C P).mp h i hi
  by_contra hpos
  have hge : 2 ≤ (σ i).val + 1 := by omega
  have hne_one : ∑ k ∈ P, ggFlowOfPerm σ i k ≠ 1 := by
    by_cases hex : ∃ k ∈ P, (σ i).val + 1 = (σ k).val
    · obtain ⟨k₀, hk₀P, hk₀⟩ := hex
      have hval : ∑ k ∈ P, ggFlowOfPerm σ i k = ((σ i).val + 1 : ℝ) := by
        rw [Finset.sum_eq_single k₀]
        · simp [ggFlowOfPerm_apply, hk₀]
        · intro k _ hk
          have hne : (σ i).val + 1 ≠ (σ k).val := fun heq ↦
            hk (σ.injective (Fin.ext (by omega)))
          simp [ggFlowOfPerm_apply, hne]
        · intro hnot; exact absurd hk₀P hnot
      rw [hval]
      have hcast : (2 : ℝ) ≤ ((σ i).val + 1 : ℝ) := by exact_mod_cast hge
      linarith
    · push Not at hex
      have hzero : ∑ k ∈ P, ggFlowOfPerm σ i k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by simp [ggFlowOfPerm_apply, hex k hk]
      rw [hzero]; norm_num
  exact hne_one hsum

/-- Consequently, `SatisfiesLiteralPositionSpec` is infeasible on `ggFlowOfPerm σ` whenever
`C` contains at least two distinct observations (`1 < C.card`). -/
theorem not_satisfiesLiteralPositionSpec_of_one_lt_card {n : ℕ} (σ : Equiv.Perm (Fin n))
    {C : Finset (Fin n)} (hC : 1 < C.card) (P : Finset (Fin n)) :
    ¬ SatisfiesLiteralPositionSpec n (ggFlowOfPerm σ) C P := by
  intro hspec
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hC
  have hi0 := satisfiesLiteralPositionSpec_ggFlowOfPerm_val_eq_zero hspec hi
  have hj0 := satisfiesLiteralPositionSpec_ggFlowOfPerm_val_eq_zero hspec hj
  exact hij (σ.injective (Fin.ext (hi0.trans hj0.symm)))

end TailoredConstraints

end Papers.arxiv_2506_19821
