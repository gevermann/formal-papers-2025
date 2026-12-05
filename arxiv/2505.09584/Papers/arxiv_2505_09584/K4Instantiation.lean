module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shelby Cox, John Sabol, Roan Talbut, Ruriko
   Yoshida, "Tropical Fermat-Weber Points over Spaces of $M$-Ultrametrics", arXiv:2505.09584
   (v1), https://arxiv.org/abs/2505.09584v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_09584.GraphicMatroidBridge
public import Papers.arxiv_2505_09584.StochasticSafety

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete $M(K_4)$ Counterexamples and Joint Non-Vacuity Instantiation

This module instantiates the deterministic, stochastic, and phylogenetic safety-radius theory of
*Tropical Fermat-Weber Points over Spaces of $M$-Ultrametrics* (`arXiv:2505.09584v1`) on the
complete-graph cycle matroid $M(K_4)$ (`q = 6`, `rank = 3`) under standard Lean axioms:

1. **Counterexamples for the un-repaired cone clearance**: taking the supremum of $w_{\min}$ over
   the closed cone $K$ rather than its relative interior allows boundary points of $K$ to have
   arbitrarily large circuit gap $w_{\min} = L$ while remaining arbitrarily close to an adjacent
   maximal cone $K_2$. On $M(K_4)$, this refutes both the deterministic un-repaired safety radius
   predicate (`not_isFWSafetyRadiusUnrepaired_completeGraphMatroid_four`) and the fixed-sample and
   uniform stochastic un-repaired safety radius predicates
   (`not_isFWStochasticSafetyRadiusAtUnrepaired_completeGraphMatroid_four`,
   `not_isFWStochasticSafetyRadiusUnrepaired_completeGraphMatroid_four`).
2. **Joint intended-domain non-vacuity**: `k4_joint_nonvacuity` simultaneously exhibits a maximal
   nested cone of $M(K_4)$, the sharp projection safety radius $1 / 2$, the Fermat–Weber safety
   radius $1 / 2$, a strictly positive uniform $(1 / 10)$-stochastic safety radius, a binary
   equidistant phylogenetic tree $T$ on `Fin 4` realizing the circuit-gap identity
   $w_{\min}(D_T) = 2 \min_{e \in E^\circ(T)} \ell(e)$, and a non-constant Bergman-fan sample
   achieving strictly positive repaired cone clearance.

## Main declarations

- `Papers.arxiv_2505_09584.circuitGap_neg_smul_indicatorVec_cliqueEdges_zero_one`: exact circuit
  gap $L$ for the boundary ray $-L \cdot \mathbf{1}_{F_{01}}$ on $M(K_4)$.
- `Papers.arxiv_2505_09584.not_isFWSafetyRadiusUnrepaired_completeGraphMatroid_four`: no positive
  deterministic safety radius holds under the un-repaired closed-cone clearance on $M(K_4)$.
- `Papers.arxiv_2505_09584.not_isFWStochasticSafetyRadiusAtUnrepaired_completeGraphMatroid_four`,
  `Papers.arxiv_2505_09584.not_isFWStochasticSafetyRadiusUnrepaired_completeGraphMatroid_four`:
  there exists $\eta > 0$ for which no positive stochastic safety radius holds under the
  un-repaired closed-cone clearance on $M(K_4)$.
- `Papers.arxiv_2505_09584.k4_joint_nonvacuity`: unconditional joint non-vacuity witness for
  all main deterministic, stochastic, and phylogenetic theorems on $M(K_4)$.
-/

public section

namespace Papers.arxiv_2505_09584

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators

/-! ### 1. Private Helpers for $M(K_4)$ Cones, Circuit Gaps, and Two-Point Samples -/

section Helpers

private abbrev k4F01 : Set (CompleteGraphEdge 4) :=
  cliqueEdges ({(0 : Fin 4), 1} : Set (Fin 4))

private abbrev k4F012 : Set (CompleteGraphEdge 4) :=
  cliqueEdges ({(0 : Fin 4), 1, 2} : Set (Fin 4))

private abbrev k4F013 : Set (CompleteGraphEdge 4) :=
  cliqueEdges ({(0 : Fin 4), 1, 3} : Set (Fin 4))

private lemma k4F01_ne_k4F012 : k4F01 ≠ k4F012 := by
  intro h
  have hmem : mkCompleteEdge (1 : Fin 4) 2 (by decide) ∈ k4F01 := by
    rw [h, mkCompleteEdge_mem_cliqueEdges_iff]
    simp
  rw [mkCompleteEdge_mem_cliqueEdges_iff] at hmem
  simp at hmem

private lemma k4F01_ne_k4F013 : k4F01 ≠ k4F013 := by
  intro h
  have hmem : mkCompleteEdge (1 : Fin 4) 3 (by decide) ∈ k4F01 := by
    rw [h, mkCompleteEdge_mem_cliqueEdges_iff]
    simp
  rw [mkCompleteEdge_mem_cliqueEdges_iff] at hmem
  simp at hmem

private lemma k4F01_subset_k4F013 : k4F01 ⊆ k4F013 :=
  cliqueEdges_mono fun x hx ↦ by
    rcases hx with rfl | rfl <;> simp

private lemma k4_pair_toFinset_eq {A B : Set (CompleteGraphEdge 4)} :
    (toFinite ({A, B} : Set (Set (CompleteGraphEdge 4)))).toFinset = {A, B} := by
  ext F
  simp

private lemma mem_nestedCone_k4_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    -a • indicatorVec k4F01 - b • indicatorVec k4F012 ∈ nestedCone k4MaximalNestedSet₁ := by
  classical
  rw [mem_nestedCone]
  refine ⟨0, fun F ↦ if F = k4F01 then a else b, ?_, ?_⟩
  · rintro F (rfl | rfl)
    · simp only [↓reduceIte]; exact ha
    · simp only [k4F01_ne_k4F012.symm, ↓reduceIte]; exact hb
  · change -a • indicatorVec k4F01 - b • indicatorVec k4F012 =
      (0 : ℝ) • (1 : CompleteGraphEdge 4 → ℝ) -
        ∑ F ∈ (toFinite ({k4F01, k4F012} : Set (Set (CompleteGraphEdge 4)))).toFinset,
          (if F = k4F01 then a else b) • indicatorVec F
    rw [k4_pair_toFinset_eq, Finset.sum_pair k4F01_ne_k4F012]
    simp only [↓reduceIte, k4F01_ne_k4F012.symm, zero_smul, zero_sub, neg_add, neg_smul]
    abel

private lemma mem_intrinsicInterior_k4_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    -a • indicatorVec k4F01 - b • indicatorVec k4F012 ∈
      intrinsicInterior ℝ (nestedCone k4MaximalNestedSet₁) := by
  classical
  have _ : Nonempty (CompleteGraphEdge 4) := nonempty_completeGraphEdge (by decide)
  have _ : (completeGraphMatroid 4).Connected := connected_completeGraphMatroid 4
  rw [isNestedSet_k4MaximalNestedSet₁.intrinsicInterior_nestedCone]
  refine ⟨0, fun F ↦ if F = k4F01 then a else b, ?_, ?_⟩
  · rintro F (rfl | rfl)
    · simp only [↓reduceIte]; exact ha
    · simp only [k4F01_ne_k4F012.symm, ↓reduceIte]; exact hb
  · change -a • indicatorVec k4F01 - b • indicatorVec k4F012 =
      (0 : ℝ) • (1 : CompleteGraphEdge 4 → ℝ) -
        ∑ F ∈ (toFinite ({k4F01, k4F012} : Set (Set (CompleteGraphEdge 4)))).toFinset,
          (if F = k4F01 then a else b) • indicatorVec F
    rw [k4_pair_toFinset_eq, Finset.sum_pair k4F01_ne_k4F012]
    simp only [↓reduceIte, k4F01_ne_k4F012.symm, zero_smul, zero_sub, neg_add, neg_smul]
    abel

private lemma mem_intrinsicInterior_k4_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    -a • indicatorVec k4F01 - b • indicatorVec k4F013 ∈
      intrinsicInterior ℝ (nestedCone k4MaximalNestedSet₂) := by
  classical
  have _ : Nonempty (CompleteGraphEdge 4) := nonempty_completeGraphEdge (by decide)
  have _ : (completeGraphMatroid 4).Connected := connected_completeGraphMatroid 4
  rw [isNestedSet_k4MaximalNestedSet₂.intrinsicInterior_nestedCone]
  refine ⟨0, fun F ↦ if F = k4F01 then a else b, ?_, ?_⟩
  · rintro F (rfl | rfl)
    · simp only [↓reduceIte]; exact ha
    · simp only [k4F01_ne_k4F013.symm, ↓reduceIte]; exact hb
  · change -a • indicatorVec k4F01 - b • indicatorVec k4F013 =
      (0 : ℝ) • (1 : CompleteGraphEdge 4 → ℝ) -
        ∑ F ∈ (toFinite ({k4F01, k4F013} : Set (Set (CompleteGraphEdge 4)))).toFinset,
          (if F = k4F01 then a else b) • indicatorVec F
    rw [k4_pair_toFinset_eq, Finset.sum_pair k4F01_ne_k4F013]
    simp only [↓reduceIte, k4F01_ne_k4F013.symm, zero_smul, zero_sub, neg_add, neg_smul]
    abel

private lemma disjoint_image_mk_intrinsicInterior_k4 :
    Disjoint (TropProjTorus.mk '' intrinsicInterior ℝ (nestedCone k4MaximalNestedSet₁))
      (TropProjTorus.mk '' intrinsicInterior ℝ (nestedCone k4MaximalNestedSet₂)) := by
  have _ : Nonempty (CompleteGraphEdge 4) := nonempty_completeGraphEdge (by decide)
  have _ : (completeGraphMatroid 4).Connected := connected_completeGraphMatroid 4
  refine Set.disjoint_left.2 ?_
  rintro x ⟨w₁, hw₁, rfl⟩ hx₂
  have hw₁₂ : w₁ ∈ intrinsicInterior ℝ (nestedCone k4MaximalNestedSet₂) :=
    (mk_mem_image_mk_intrinsicInterior_of_mem_nestedFan
      isMaximalNestedCone_k4MaximalNestedSet₂.prop).1 hx₂
  exact Set.disjoint_left.1
    (disjoint_intrinsicInterior_of_mem_nestedFan (completeGraphMatroid_ground 4)
      isMaximalNestedCone_k4MaximalNestedSet₁.prop
      isMaximalNestedCone_k4MaximalNestedSet₂.prop
      nestedCone_k4MaximalNestedSet₁_ne_two) hw₁ hw₁₂

private lemma tropNorm_indicatorVec_le_one {ι : Type*} [Fintype ι] (F : Set ι) :
    tropNorm (indicatorVec F) ≤ 1 := by
  rw [tropNorm_le_iff zero_le_one]
  intro i j
  have hi : indicatorVec F i ≤ 1 := by
    by_cases h : i ∈ F
    · rw [indicatorVec_apply_of_mem h]
    · rw [indicatorVec_apply_of_notMem h]; exact zero_le_one
  have hj : 0 ≤ indicatorVec F j := indicatorVec_nonneg F j
  linarith

private lemma mem_fermatWeberSet_fin2 {X : Type*} [PseudoMetricSpace X]
    (v : Fin 2 → X) (j : Fin 2) : v j ∈ fermatWeberSet v := by
  rw [fermatWeberSet_def]
  intro y
  simp only [fermatWeberFun_def, Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two]
  have htri : dist (v 0) (v 1) ≤ dist y (v 0) + dist y (v 1) := by
    simpa [dist_comm] using dist_triangle (v 0) y (v 1)
  match j with
  | 0 =>
    simp only [dist_self, zero_add]
    linarith
  | 1 =>
    simp only [dist_self, add_zero, dist_comm (v 1) (v 0)]
    linarith

private lemma fermatWeberSet_const {X : Type*} [MetricSpace X] {κ : Type*} [Fintype κ]
    [Nonempty κ] (x₀ : X) : fermatWeberSet (fun _ : κ ↦ x₀) = {x₀} := by
  ext x
  simp only [fermatWeberSet_def, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro hx
    have hle := hx x₀
    simp only [fermatWeberFun_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, dist_self,
      mul_zero] at hle
    have hcard : (0 : ℝ) < (Fintype.card κ : ℝ) := Nat.cast_pos.2 Fintype.card_pos
    have hd : dist x x₀ ≤ 0 := by
      have hmul : (1 / (Fintype.card κ : ℝ)) * ((Fintype.card κ : ℝ) * dist x x₀) =
          dist x x₀ := by
        field_simp [hcard.ne']
      linarith
    exact dist_le_zero.1 hd
  · intro hx y
    subst hx
    have h0 : fermatWeberFun (fun _ : κ ↦ x) x = 0 := by
      simp [fermatWeberFun_def]
    rw [h0]
    exact fermatWeberFun_nonneg _ y

private lemma circuitGap_le_tropNorm {ι : Type*} [Fintype ι] (M : Matroid ι) (w : ι → ℝ) :
    circuitGap M w ≤ tropNorm w := by
  rw [circuitGap_def]
  dsimp only
  split_ifs with hne
  · obtain ⟨C, hC⟩ := hne
    have hle : _ ≤ setMax₁ C w - setMax₂ C w :=
      Finset.inf'_le (fun C' ↦ setMax₁ C' w - setMax₂ C' w) hC
    have hCmem := (Set.Finite.mem_toFinset _).1 hC
    have hss : circuitArgmax C w ⊂ C := setMax₁_sub_setMax₂_ne_zero_iff.1 hCmem.2
    obtain ⟨e₁, _, he₁⟩ := exists_mem_eq_setMax₁ hCmem.1.nonempty w
    obtain ⟨e₂, _, he₂⟩ := exists_mem_sdiff_eq_setMax₂ hss
    have hsub : w e₁ - w e₂ ≤ tropNorm w := sub_le_tropNorm w e₁ e₂
    linarith
  · exact tropNorm_nonneg w

private lemma circuitGapTorus_le_norm {ι : Type*} [Fintype ι] (M : Matroid ι)
    (x : TropProjTorus ι) : circuitGapTorus M x ≤ ‖x‖ := by
  induction x using TropProjTorus.induction_on with
  | h w =>
    rw [circuitGapTorus_mk, TropProjTorus.norm_mk]
    exact circuitGap_le_tropNorm M w

private lemma bddAbove_circuitGapTorus_image {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    (M : Matroid ι) (v : κ → TropProjTorus ι) (A : Set (TropProjTorus ι)) :
    BddAbove (circuitGapTorus M '' (fwBergmanSet M v ∩ A)) := by
  obtain ⟨B, hB⟩ := ((isCompact_fwBergmanSet M v).image continuous_norm).bddAbove
  refine ⟨B, ?_⟩
  rintro _ ⟨x, ⟨hx, -⟩, rfl⟩
  exact (circuitGapTorus_le_norm M x).trans (hB ⟨x, hx, rfl⟩)

private lemma two_le_circuitGap_k4_u {L : ℝ} (hL : 2 ≤ L) :
    2 ≤ circuitGap (completeGraphMatroid 4)
      (-L • indicatorVec k4F01 - (2 : ℝ) • indicatorVec k4F013) := by
  set u : CompleteGraphEdge 4 → ℝ := -L • indicatorVec k4F01 - (2 : ℝ) • indicatorVec k4F013
  have hval : ∀ e : CompleteGraphEdge 4, u e = 0 ∨ u e = -2 ∨ u e = -L - 2 := by
    intro e
    by_cases h1 : e ∈ k4F01
    · have h3 : e ∈ k4F013 := k4F01_subset_k4F013 h1
      right; right
      simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        indicatorVec_apply_of_mem h1, indicatorVec_apply_of_mem h3]
      ring
    · by_cases h3 : e ∈ k4F013
      · right; left
        simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          indicatorVec_apply_of_notMem h1, indicatorVec_apply_of_mem h3]
        ring
      · left
        simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          indicatorVec_apply_of_notMem h1, indicatorVec_apply_of_notMem h3]
        ring
  have hC₀ : (completeGraphMatroid 4).IsCircuit
      ({mkCompleteEdge 0 1 (by decide), mkCompleteEdge 1 2 (by decide),
        mkCompleteEdge 2 0 (by decide)} : Set (CompleteGraphEdge 4)) :=
    triangleCircuit (by decide) (by decide) (by decide)
  set C₀ : Set (CompleteGraphEdge 4) :=
    {mkCompleteEdge 0 1 (by decide), mkCompleteEdge 1 2 (by decide),
      mkCompleteEdge 2 0 (by decide)}
  have hC₀_ss : circuitArgmax C₀ u ⊂ C₀ := by
    refine ssubset_of_subset_not_subset (circuitArgmax_subset C₀ u) fun hsub ↦ ?_
    have he01 : mkCompleteEdge (0 : Fin 4) 1 (by decide) ∈ circuitArgmax C₀ u :=
      hsub (by simp [C₀])
    have he12 : mkCompleteEdge (1 : Fin 4) 2 (by decide) ∈ C₀ := by simp [C₀]
    have hle := he01.2 _ he12
    have h01_1 : mkCompleteEdge (0 : Fin 4) 1 (by decide) ∈ k4F01 := by
      rw [mkCompleteEdge_mem_cliqueEdges_iff]; simp
    have h01_3 : mkCompleteEdge (0 : Fin 4) 1 (by decide) ∈ k4F013 := k4F01_subset_k4F013 h01_1
    have h12_1 : mkCompleteEdge (1 : Fin 4) 2 (by decide) ∉ k4F01 := by
      rw [mkCompleteEdge_mem_cliqueEdges_iff]; simp
    have h12_3 : mkCompleteEdge (1 : Fin 4) 2 (by decide) ∉ k4F013 := by
      rw [mkCompleteEdge_mem_cliqueEdges_iff]; simp
    simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      indicatorVec_apply_of_mem h01_1, indicatorVec_apply_of_mem h01_3,
      indicatorVec_apply_of_notMem h12_1, indicatorVec_apply_of_notMem h12_3] at hle
    linarith
  have hSne : ({C : Set (CompleteGraphEdge 4) | (completeGraphMatroid 4).IsCircuit C ∧
      setMax₁ C u - setMax₂ C u ≠ 0}.toFinite).toFinset.Nonempty :=
    ⟨C₀, (Set.Finite.mem_toFinset _).2 ⟨hC₀, setMax₁_sub_setMax₂_ne_zero_iff.2 hC₀_ss⟩⟩
  rw [circuitGap_def]
  simp only [hSne, ↓reduceDIte]
  refine Finset.le_inf' hSne _ fun C hC ↦ ?_
  have hCmem := (Set.Finite.mem_toFinset _).1 hC
  have hss : circuitArgmax C u ⊂ C := setMax₁_sub_setMax₂_ne_zero_iff.1 hCmem.2
  obtain ⟨e₁, _, he₁⟩ := exists_mem_eq_setMax₁ hCmem.1.nonempty u
  obtain ⟨e₂, _, he₂⟩ := exists_mem_sdiff_eq_setMax₂ hss
  have hlt : u e₂ < u e₁ := by
    rw [he₁, he₂]
    exact setMax₂_lt_setMax₁_iff.2 hss
  rcases hval e₁ with h1 | h1 | h1 <;> rcases hval e₂ with h2 | h2 | h2 <;> linarith

end Helpers

/-! ### 2. $M(K_4)$ Counterexamples for Un-Repaired $\widetilde{w}_{\min}$ -/

section UnrepairedCounterexamples

/-- On $M(K_4)$, the boundary ray $-L \cdot \mathbf{1}_{\mathrm{cliqueEdges}\{0, 1\}}$ ($L > 0$)
has exact tropical circuit gap $L$. -/
theorem circuitGap_neg_smul_indicatorVec_cliqueEdges_zero_one {L : ℝ} (hL : 0 < L) :
    circuitGap (completeGraphMatroid 4)
      (-L • indicatorVec (cliqueEdges ({(0 : Fin 4), 1} : Set (Fin 4)))) = L := by
  set w : CompleteGraphEdge 4 → ℝ := -L • indicatorVec k4F01
  have hval : ∀ e : CompleteGraphEdge 4, w e = 0 ∨ w e = -L := by
    intro e
    by_cases h : e ∈ k4F01
    · right
      simp only [w, Pi.smul_apply, smul_eq_mul, indicatorVec_apply_of_mem h, mul_one]
    · left
      simp only [w, Pi.smul_apply, smul_eq_mul, indicatorVec_apply_of_notMem h, mul_zero]
  set C₀ : Set (CompleteGraphEdge 4) :=
    {mkCompleteEdge 0 1 (by decide), mkCompleteEdge 1 2 (by decide),
      mkCompleteEdge 2 0 (by decide)}
  have hC₀ : (completeGraphMatroid 4).IsCircuit C₀ :=
    triangleCircuit (by decide) (by decide) (by decide)
  have hC₀_ss : circuitArgmax C₀ w ⊂ C₀ := by
    refine ssubset_of_subset_not_subset (circuitArgmax_subset C₀ w) fun hsub ↦ ?_
    have he01 : mkCompleteEdge (0 : Fin 4) 1 (by decide) ∈ circuitArgmax C₀ w :=
      hsub (by simp [C₀])
    have he12 : mkCompleteEdge (1 : Fin 4) 2 (by decide) ∈ C₀ := by simp [C₀]
    have hle := he01.2 _ he12
    have h01 : mkCompleteEdge (0 : Fin 4) 1 (by decide) ∈ k4F01 := by
      rw [mkCompleteEdge_mem_cliqueEdges_iff]; simp
    have h12 : mkCompleteEdge (1 : Fin 4) 2 (by decide) ∉ k4F01 := by
      rw [mkCompleteEdge_mem_cliqueEdges_iff]; simp
    simp only [w, Pi.smul_apply, smul_eq_mul,
      indicatorVec_apply_of_mem h01, indicatorVec_apply_of_notMem h12] at hle
    linarith
  have hSne : ({C : Set (CompleteGraphEdge 4) | (completeGraphMatroid 4).IsCircuit C ∧
      setMax₁ C w - setMax₂ C w ≠ 0}.toFinite).toFinset.Nonempty :=
    ⟨C₀, (Set.Finite.mem_toFinset _).2 ⟨hC₀, setMax₁_sub_setMax₂_ne_zero_iff.2 hC₀_ss⟩⟩
  have hgap_eq : ∀ C ∈ ({C : Set (CompleteGraphEdge 4) | (completeGraphMatroid 4).IsCircuit C ∧
      setMax₁ C w - setMax₂ C w ≠ 0}.toFinite).toFinset, setMax₁ C w - setMax₂ C w = L := by
    intro C hC
    have hCmem := (Set.Finite.mem_toFinset _).1 hC
    have hss : circuitArgmax C w ⊂ C := setMax₁_sub_setMax₂_ne_zero_iff.1 hCmem.2
    obtain ⟨e₁, _, he₁⟩ := exists_mem_eq_setMax₁ hCmem.1.nonempty w
    obtain ⟨e₂, _, he₂⟩ := exists_mem_sdiff_eq_setMax₂ hss
    have hlt : w e₂ < w e₁ := by
      rw [he₁, he₂]
      exact setMax₂_lt_setMax₁_iff.2 hss
    rcases hval e₁ with h1 | h1 <;> rcases hval e₂ with h2 | h2 <;> linarith
  rw [circuitGap_def]
  simp only [hSne, ↓reduceDIte]
  refine le_antisymm ?_ (Finset.le_inf' hSne _ fun C hC ↦ (hgap_eq C hC).ge)
  obtain ⟨C, hC⟩ := hSne
  exact (Finset.inf'_le (fun C' ↦ setMax₁ C' w - setMax₂ C' w) hC).trans (hgap_eq C hC).le

private lemma clearance_ge_of_k4_two_point_sample {L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) :
    let w_b : CompleteGraphEdge 4 → ℝ := -L • indicatorVec k4F01
    let w_int : CompleteGraphEdge 4 → ℝ := -L • indicatorVec k4F01 - δ • indicatorVec k4F012
    let v : Fin 2 → TropProjTorus (CompleteGraphEdge 4) :=
      ![TropProjTorus.mk w_b, TropProjTorus.mk w_int]
    (fermatWeberSet v ∩
      (TropProjTorus.mk '' intrinsicInterior ℝ (nestedCone k4MaximalNestedSet₁))).Nonempty ∧
    L ≤ fwConeClearanceUnrepaired (completeGraphMatroid 4) v (nestedCone k4MaximalNestedSet₁) := by
  intro w_b w_int v
  have _ : Nonempty (CompleteGraphEdge 4) := nonempty_completeGraphEdge (by decide)
  have hw_b_mem : w_b ∈ nestedCone k4MaximalNestedSet₁ := by
    simpa [w_b] using mem_nestedCone_k4_one hL.le le_rfl
  have hw_int_mem : w_int ∈ intrinsicInterior ℝ (nestedCone k4MaximalNestedSet₁) :=
    mem_intrinsicInterior_k4_one hL hδ
  have hFW_int : (fermatWeberSet v ∩
      (TropProjTorus.mk '' intrinsicInterior ℝ (nestedCone k4MaximalNestedSet₁))).Nonempty :=
    ⟨v 1, mem_fermatWeberSet_fin2 v 1, ⟨w_int, hw_int_mem, rfl⟩⟩
  have hwb_berg : TropProjTorus.mk w_b ∈ bergmanFanTorus (completeGraphMatroid 4) :=
    mk_mem_bergmanFanTorus_iff.2
      (isNestedSet_k4MaximalNestedSet₁.nestedCone_subset_bergmanFan hw_b_mem)
  have hv0_fwB : v 0 ∈ fwBergmanSet (completeGraphMatroid 4) v :=
    ⟨v 0, mem_fermatWeberSet_fin2 v 0,
      bergmanProj_eq_self (completeGraphMatroid_ground 4) hwb_berg⟩
  have hv0_in : v 0 ∈ fwBergmanSet (completeGraphMatroid 4) v ∩
      (TropProjTorus.mk '' nestedCone k4MaximalNestedSet₁) :=
    ⟨hv0_fwB, ⟨w_b, hw_b_mem, rfl⟩⟩
  have hgap : circuitGapTorus (completeGraphMatroid 4) (v 0) = L := by
    change circuitGapTorus (completeGraphMatroid 4) (TropProjTorus.mk w_b) = L
    rw [circuitGapTorus_mk]
    exact circuitGap_neg_smul_indicatorVec_cliqueEdges_zero_one hL
  refine ⟨hFW_int, ?_⟩
  rw [fwConeClearanceUnrepaired_def, ← hgap]
  exact le_csSup (bddAbove_circuitGapTorus_image (completeGraphMatroid 4) v _)
    (mem_image_of_mem (circuitGapTorus (completeGraphMatroid 4)) hv0_in)

/-- No positive constant `s > 0` satisfies the un-repaired deterministic Fermat–Weber safety
radius predicate on `completeGraphMatroid 4`. -/
theorem not_isFWSafetyRadiusUnrepaired_completeGraphMatroid_four {s : ℝ} (hs : 0 < s) :
    ¬ IsFWSafetyRadiusUnrepaired (completeGraphMatroid 4) s := by
  intro hrad
  have _ : Nonempty (CompleteGraphEdge 4) := nonempty_completeGraphEdge (by decide)
  set w_b : CompleteGraphEdge 4 → ℝ := -(10 : ℝ) • indicatorVec k4F01
  set w_int : CompleteGraphEdge 4 → ℝ := -(10 : ℝ) • indicatorVec k4F01 - s • indicatorVec k4F012
  set v : Fin 2 → TropProjTorus (CompleteGraphEdge 4) :=
    ![TropProjTorus.mk w_b, TropProjTorus.mk w_int]
  set u : CompleteGraphEdge 4 → ℝ := -(10 : ℝ) • indicatorVec k4F01 - (2 * s) • indicatorVec k4F013
  set ε : Fin 2 → CompleteGraphEdge 4 → ℝ := ![u - w_b, u - w_int]
  obtain ⟨hFW_int, h10_le⟩ :=
    clearance_ge_of_k4_two_point_sample (by norm_num : (0 : ℝ) < 10) hs
  have hε0 : tropNorm (ε 0) ≤ 2 * s := by
    have h0 : ε 0 = -(2 * s) • indicatorVec k4F013 := by
      ext e
      change u e - w_b e = _
      simp only [u, w_b, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h0, tropNorm_smul, abs_neg, abs_of_pos (by linarith : 0 < 2 * s)]
    nlinarith [tropNorm_indicatorVec_le_one k4F013]
  have hε1 : tropNorm (ε 1) ≤ 3 * s := by
    have h1 : ε 1 = -(2 * s) • indicatorVec k4F013 + s • indicatorVec k4F012 := by
      ext e
      change u e - w_int e = _
      simp only [u, w_int, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h1]
    have hadd := tropNorm_add_le (-(2 * s) • indicatorVec k4F013) (s • indicatorVec k4F012)
    rw [tropNorm_smul, tropNorm_smul, abs_neg, abs_of_pos (by linarith : 0 < 2 * s),
      abs_of_pos hs] at hadd
    nlinarith [tropNorm_indicatorVec_le_one k4F013, tropNorm_indicatorVec_le_one k4F012]
  have hsum_lt : ∑ j : Fin 2, tropNorm (ε j) <
      s * fwConeClearanceUnrepaired (completeGraphMatroid 4) v
        (nestedCone k4MaximalNestedSet₁) := by
    rw [Fin.sum_univ_two]
    nlinarith
  have hrec := ((isFWSafetyRadiusUnrepaired_def _ _).1 hrad).2 2 v (nestedCone k4MaximalNestedSet₁)
    isMaximalNestedCone_k4MaximalNestedSet₁ hFW_int ε hsum_lt
  have hv_add : (fun j : Fin 2 ↦ v j + TropProjTorus.mk (ε j)) = fun _ ↦ TropProjTorus.mk u := by
    funext j
    match j with
    | 0 =>
      change TropProjTorus.mk w_b + TropProjTorus.mk (u - w_b) = TropProjTorus.mk u
      rw [← map_add, add_sub_cancel]
    | 1 =>
      change TropProjTorus.mk w_int + TropProjTorus.mk (u - w_int) = TropProjTorus.mk u
      rw [← map_add, add_sub_cancel]
  have hu_int2 : u ∈ intrinsicInterior ℝ (nestedCone k4MaximalNestedSet₂) :=
    mem_intrinsicInterior_k4_two (by norm_num) (by linarith)
  have hu_berg : TropProjTorus.mk u ∈ bergmanFanTorus (completeGraphMatroid 4) :=
    mk_mem_bergmanFanTorus_iff.2 (isNestedSet_k4MaximalNestedSet₂.nestedCone_subset_bergmanFan
      (intrinsicInterior_subset hu_int2))
  obtain ⟨y, hy_fwB, hy_int1⟩ := hrec
  rw [hv_add, fwBergmanSet_def, fermatWeberSet_const] at hy_fwB
  rcases hy_fwB with ⟨z, rfl, rfl⟩
  rw [bergmanProj_eq_self (completeGraphMatroid_ground 4) hu_berg] at hy_int1
  exact Set.disjoint_left.1 disjoint_image_mk_intrinsicInterior_k4 hy_int1
    (mem_image_of_mem TropProjTorus.mk hu_int2)

/-- There exists `η > 0` such that no positive constant `s > 0` satisfies the un-repaired
fixed-sample (`n = 2`) $\eta$-stochastic safety radius predicate on `completeGraphMatroid 4`. -/
theorem not_isFWStochasticSafetyRadiusAtUnrepaired_completeGraphMatroid_four :
    ∃ η > 0, ∀ {s : ℝ}, 0 < s →
      ¬ IsFWStochasticSafetyRadiusAtUnrepaired (completeGraphMatroid 4) η 2 s := by
  have _ : Nonempty (CompleteGraphEdge 4) := nonempty_completeGraphEdge (by decide)
  have _ : (completeGraphMatroid 4).Connected := connected_completeGraphMatroid 4
  set c : Fin 2 → CompleteGraphEdge 4 → ℝ :=
    ![-(2 : ℝ) • indicatorVec k4F013, -(2 : ℝ) • indicatorVec k4F013 + indicatorVec k4F012]
  set U : Set (Fin 2 → CompleteGraphEdge 4 → ℝ) :=
    {ε | ∀ (j : Fin 2) (e : CompleteGraphEdge 4), |ε j e - c j e| < 1 / 16}
  have hU_open : IsOpen U := by
    have hU_eq : U = ⋂ j : Fin 2, ⋂ e : CompleteGraphEdge 4,
        (fun ε : Fin 2 → CompleteGraphEdge 4 → ℝ ↦ |ε j e - c j e|) ⁻¹' Set.Iio (1 / 16) := by
      ext ε
      simp [U]
    rw [hU_eq]
    refine isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun e ↦
      isOpen_Iio.preimage ?_
    have hcont : Continuous (fun ε : Fin 2 → CompleteGraphEdge 4 → ℝ ↦ ε j e) :=
      (continuous_apply e).comp (continuous_apply j)
    exact (hcont.sub continuous_const).abs
  have hU_ne : U.Nonempty := ⟨c, fun j e ↦ by norm_num⟩
  have hopen_pos : (sampleGaussianPi (Fin 2) (CompleteGraphEdge 4) 1).IsOpenPosMeasure := by
    rw [sampleGaussianPi_one]
    exact Measure.pi.isOpenPosMeasure _
  have hU_pos : 0 < (sampleGaussianPi (Fin 2) (CompleteGraphEdge 4) 1).real U := by
    rw [Measure.real]
    exact ENNReal.toReal_pos (hU_open.measure_pos _ hU_ne).ne' (measure_ne_top _ _)
  refine ⟨(sampleGaussianPi (Fin 2) (CompleteGraphEdge 4) 1).real U / 2, by linarith, ?_⟩
  intro s hs hrad
  have hcard6 : Fintype.card (CompleteGraphEdge 4) = 6 := by
    rw [card_completeGraphEdge]
    decide
  have hlog_pos : 0 < Real.log (Fintype.card (CompleteGraphEdge 4) : ℝ) := by
    rw [hcard6]
    exact Real.log_pos (by norm_num)
  have hC_pos : 0 < s * (Real.sqrt 2 /
      (((2 : ℕ) : ℝ) * Real.sqrt (Real.log (Fintype.card (CompleteGraphEdge 4) : ℝ)))) := by
    positivity
  set C := s * (Real.sqrt 2 /
    (((2 : ℕ) : ℝ) * Real.sqrt (Real.log (Fintype.card (CompleteGraphEdge 4) : ℝ))))
  set L : ℝ := max 2 (2 / C)
  have hL2 : 2 ≤ L := le_max_left _ _
  have hL_pos : 0 < L := by linarith
  have hCL : 1 < C * L := by
    have h2C : 2 / C ≤ L := le_max_right _ _
    have hmul : C * (2 / C) ≤ C * L := mul_le_mul_of_nonneg_left h2C hC_pos.le
    rw [mul_div_cancel₀ _ hC_pos.ne'] at hmul
    linarith
  set w_b : CompleteGraphEdge 4 → ℝ := -L • indicatorVec k4F01
  set w_int : CompleteGraphEdge 4 → ℝ := -L • indicatorVec k4F01 - (1 : ℝ) • indicatorVec k4F012
  set v : Fin 2 → TropProjTorus (CompleteGraphEdge 4) :=
    ![TropProjTorus.mk w_b, TropProjTorus.mk w_int]
  set u : CompleteGraphEdge 4 → ℝ := -L • indicatorVec k4F01 - (2 : ℝ) • indicatorVec k4F013
  obtain ⟨hFW_int, hL_le⟩ := clearance_ge_of_k4_two_point_sample hL_pos zero_lt_one
  have hσ_lt : (1 : ℝ) < s * (Real.sqrt 2 *
      fwConeClearanceUnrepaired (completeGraphMatroid 4) v (nestedCone k4MaximalNestedSet₁) /
      (((2 : ℕ) : ℝ) * Real.sqrt (Real.log (Fintype.card (CompleteGraphEdge 4) : ℝ)))) := by
    have hrew : s * (Real.sqrt 2 *
        fwConeClearanceUnrepaired (completeGraphMatroid 4) v (nestedCone k4MaximalNestedSet₁) /
        (((2 : ℕ) : ℝ) * Real.sqrt (Real.log (Fintype.card (CompleteGraphEdge 4) : ℝ)))) =
        C * fwConeClearanceUnrepaired (completeGraphMatroid 4) v
          (nestedCone k4MaximalNestedSet₁) := by
      dsimp only [C]
      ring
    rw [hrew]
    exact hCL.trans_le (mul_le_mul_of_nonneg_left hL_le hC_pos.le)
  have hprob := ((isFWStochasticSafetyRadiusAtUnrepaired_def _ _ _ _).1 hrad).2 v
    (nestedCone k4MaximalNestedSet₁) isMaximalNestedCone_k4MaximalNestedSet₁ hFW_int 1
    zero_le_one hσ_lt
  set E : Set (Fin 2 → CompleteGraphEdge 4 → ℝ) :=
    {ε | (fwBergmanSet (completeGraphMatroid 4)
        (fun j ↦ v j + TropProjTorus.mk (ε j)) ∩
      (TropProjTorus.mk '' intrinsicInterior ℝ (nestedCone k4MaximalNestedSet₁))).Nonempty}
  have hu_int2 : u ∈ intrinsicInterior ℝ (nestedCone k4MaximalNestedSet₂) :=
    mem_intrinsicInterior_k4_two hL_pos zero_lt_two
  have hu_berg : TropProjTorus.mk u ∈ bergmanFanTorus (completeGraphMatroid 4) :=
    mk_mem_bergmanFanTorus_iff.2 (isNestedSet_k4MaximalNestedSet₂.nestedCone_subset_bergmanFan
      (intrinsicInterior_subset hu_int2))
  have hgap_u : 2 ≤ circuitGapTorus (completeGraphMatroid 4) (TropProjTorus.mk u) := by
    rw [circuitGapTorus_mk]
    exact two_le_circuitGap_k4_u hL2
  have hE_sub : E ⊆ Uᶜ := by
    intro ε hεE hεU
    set v_u : Fin 2 → TropProjTorus (CompleteGraphEdge 4) := fun _ ↦ TropProjTorus.mk u
    set δ : Fin 2 → CompleteGraphEdge 4 → ℝ := fun j ↦ ε j - c j
    have hv_eq : (fun j : Fin 2 ↦ v j + TropProjTorus.mk (ε j)) =
        fun j ↦ v_u j + TropProjTorus.mk (δ j) := by
      funext j
      match j with
      | 0 =>
        change TropProjTorus.mk w_b + TropProjTorus.mk (ε 0) =
          TropProjTorus.mk u + TropProjTorus.mk (ε 0 - c 0)
        rw [← map_add, ← map_add]
        congr 1
        ext e
        simp only [w_b, u, c, Matrix.cons_val_zero, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul]
        ring
      | 1 =>
        change TropProjTorus.mk w_int + TropProjTorus.mk (ε 1) =
          TropProjTorus.mk u + TropProjTorus.mk (ε 1 - c 1)
        rw [← map_add, ← map_add]
        congr 1
        ext e
        simp only [w_int, u, c, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.add_apply,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
    have hδ_lt : ∀ j : Fin 2, tropNorm (δ j) < 1 / 8 := fun j ↦ by
      have h := tropNorm_lt_two_mul_of_abs_lt (ε := δ j) (by norm_num : (0 : ℝ) < 1 / 16)
        (fun e ↦ hεU j e)
      linarith
    have hsum_lt : 2 * ∑ j : Fin 2, tropNorm (δ j) < 1 / 2 := by
      rw [Fin.sum_univ_two]
      linarith [hδ_lt 0, hδ_lt 1]
    obtain ⟨y, hy_fwB, hy_int1⟩ := hεE
    rw [hv_eq] at hy_fwB
    obtain ⟨x, hx_fw, rfl⟩ := hy_fwB
    have hfin : Metric.hausdorffEDist (fermatWeberSet (fun j ↦ v_u j + TropProjTorus.mk (δ j)))
        (fermatWeberSet v_u) ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
        (fermatWeberSet_nonempty _) (fermatWeberSet_nonempty _)
        (isCompact_fermatWeberSet _).isBounded (isCompact_fermatWeberSet _).isBounded
    have hdist_x : dist x (TropProjTorus.mk u) < 1 / 2 := by
      have hinf := Metric.infDist_le_hausdorffDist_of_mem hx_fw hfin
      have hdist_eq : dist x (TropProjTorus.mk u) = Metric.infDist x (fermatWeberSet v_u) := by
        rw [fermatWeberSet_const, Metric.infDist_singleton]
      rw [hdist_eq]
      exact hinf.trans_lt (by
        rw [Metric.hausdorffDist_comm]
        exact (hausdorffDist_fermatWeberSet_le v_u δ).trans_lt hsum_lt)
    have hdist_proj : dist (bergmanProj (completeGraphMatroid 4) x) (TropProjTorus.mk u) <
        circuitGapTorus (completeGraphMatroid 4) (TropProjTorus.mk u) := by
      calc dist (bergmanProj (completeGraphMatroid 4) x) (TropProjTorus.mk u)
        _ = dist (bergmanProj (completeGraphMatroid 4) x)
              (bergmanProj (completeGraphMatroid 4) (TropProjTorus.mk u)) := by
            rw [bergmanProj_eq_self (completeGraphMatroid_ground 4) hu_berg]
        _ ≤ dist x (TropProjTorus.mk u) := dist_bergmanProj_le_dist _ _ _
        _ < 1 / 2 := hdist_x
        _ < 2 := by norm_num
        _ ≤ circuitGapTorus (completeGraphMatroid 4) (TropProjTorus.mk u) := hgap_u
    have hy_int2 : bergmanProj (completeGraphMatroid 4) x ∈
        TropProjTorus.mk '' intrinsicInterior ℝ (nestedCone k4MaximalNestedSet₂) :=
      mem_image_intrinsicInterior_of_dist_lt_circuitGapTorus (completeGraphMatroid_ground 4)
        isMaximalNestedCone_k4MaximalNestedSet₂ (mem_image_of_mem TropProjTorus.mk hu_int2)
        (bergmanProj_mem_bergmanFanTorus (completeGraphMatroid_ground 4) x) hdist_proj
    exact Set.disjoint_left.1 disjoint_image_mk_intrinsicInterior_k4 hy_int1 hy_int2
  have hle_compl : (sampleGaussianPi (Fin 2) (CompleteGraphEdge 4) 1).real E ≤
      1 - (sampleGaussianPi (Fin 2) (CompleteGraphEdge 4) 1).real U := by
    calc (sampleGaussianPi (Fin 2) (CompleteGraphEdge 4) 1).real E
      _ ≤ (sampleGaussianPi (Fin 2) (CompleteGraphEdge 4) 1).real Uᶜ := measureReal_mono hE_sub
      _ = 1 - (sampleGaussianPi (Fin 2) (CompleteGraphEdge 4) 1).real U :=
          probReal_compl_eq_one_sub hU_open.measurableSet
  linarith

/-- There exists `η > 0` such that no positive constant `s > 0` satisfies the un-repaired
sample-size-uniform $\eta$-stochastic safety radius predicate on `completeGraphMatroid 4`. -/
theorem not_isFWStochasticSafetyRadiusUnrepaired_completeGraphMatroid_four :
    ∃ η > 0, ∀ {s : ℝ}, 0 < s →
      ¬ IsFWStochasticSafetyRadiusUnrepaired (completeGraphMatroid 4) η s := by
  obtain ⟨η, hη, hnot⟩ := not_isFWStochasticSafetyRadiusAtUnrepaired_completeGraphMatroid_four
  exact ⟨η, hη, fun hs hrad ↦
    hnot hs (((isFWStochasticSafetyRadiusUnrepaired_def _ _ _).1 hrad).2 2)⟩

end UnrepairedCounterexamples

/-! ### 3. Joint Intended-Domain Non-Vacuity on $M(K_4)$ -/

section JointNonVacuity

/-- Unconditional joint intended-domain non-vacuity witness on $M(K_4)$ (`q = 6`, `rank = 3 ≥ 2`),
simultaneously instantiating maximal cone structure, sharp projection safety radius $1 / 2$,
Fermat–Weber safety radius $1 / 2$, positive uniform $(1 / 10)$-stochastic safety radius, a binary
equidistant phylogenetic tree realizing the circuit-gap branch-length identity, and a Bergman-fan
sample achieving strictly positive repaired cone clearance. -/
theorem k4_joint_nonvacuity :
    2 ≤ (completeGraphMatroid 4).rank ∧
    IsMaximalNestedCone (completeGraphMatroid 4) (nestedCone k4MaximalNestedSet₁) ∧
    IsGreatest {s : ℝ | IsProjSafetyRadius (completeGraphMatroid 4) s} (1 / 2) ∧
    IsFWSafetyRadius (completeGraphMatroid 4) (1 / 2) ∧
    (∃ s > 0, IsFWStochasticSafetyRadius (completeGraphMatroid 4) (1 / 10) s) ∧
    ∃ (T : RootedPhyloTree 4) (v : Fin 2 → TropProjTorus (CompleteGraphEdge 4)),
      T.IsBinary ∧
      T.IsEquidistant ∧
      T.internalEdges.Nonempty ∧
      (∀ e ∈ T.internalEdges, 0 < T.edgeWeight e) ∧
      circuitGap (completeGraphMatroid 4) (toCompleteGraphWeight T.treeMetric) =
        2 * T.minInternalEdgeWeight ∧
      (∀ j, v j ∈ bergmanFanTorus (completeGraphMatroid 4)) ∧
      fermatWeberSet v ∩ bergmanFanTorus (completeGraphMatroid 4) =
        fwBergmanSet (completeGraphMatroid 4) v ∧
      (fermatWeberSet v ∩
        (TropProjTorus.mk '' intrinsicInterior ℝ (nestedCone k4MaximalNestedSet₁))).Nonempty ∧
      0 < fwConeClearance (completeGraphMatroid 4) v (nestedCone k4MaximalNestedSet₁) := by
  have _ : Nonempty (CompleteGraphEdge 4) := nonempty_completeGraphEdge (by decide)
  have _ : (completeGraphMatroid 4).Connected := connected_completeGraphMatroid 4
  have hrk : 2 ≤ (completeGraphMatroid 4).rank := two_le_rank_completeGraphMatroid (by decide)
  have hq : 2 ≤ Fintype.card (CompleteGraphEdge 4) := by
    rw [card_completeGraphEdge]
    decide
  obtain ⟨T, _, hT_bin, _, hT_eq, hT_min_pos, _, _, _⟩ :=
    exists_binary_rootedPhyloTree_eq_treeMetric_not_sameTopology (by decide : 3 ≤ 4)
  have hT_ne : T.internalEdges.Nonempty := by
    by_contra hne
    exact hT_min_pos.ne' (T.minInternalEdgeWeight_eq_zero_of_not_nonempty hne)
  have hT_pos : ∀ e ∈ T.internalEdges, 0 < T.edgeWeight e := fun e he ↦
    hT_min_pos.trans_le (T.minInternalEdgeWeight_le he)
  set w₀ : CompleteGraphEdge 4 → ℝ :=
    -(2 : ℝ) • indicatorVec k4F01 - (1 : ℝ) • indicatorVec k4F012
  set w₁ : CompleteGraphEdge 4 → ℝ :=
    -(1 : ℝ) • indicatorVec k4F01 - (1 : ℝ) • indicatorVec k4F012
  set v : Fin 2 → TropProjTorus (CompleteGraphEdge 4) :=
    ![TropProjTorus.mk w₀, TropProjTorus.mk w₁]
  have hw₀_int : w₀ ∈ intrinsicInterior ℝ (nestedCone k4MaximalNestedSet₁) :=
    mem_intrinsicInterior_k4_one zero_lt_two zero_lt_one
  have hw₁_int : w₁ ∈ intrinsicInterior ℝ (nestedCone k4MaximalNestedSet₁) :=
    mem_intrinsicInterior_k4_one zero_lt_one zero_lt_one
  have hv_berg : ∀ j : Fin 2, v j ∈ bergmanFanTorus (completeGraphMatroid 4) := by
    intro j
    fin_cases j
    · exact mk_mem_bergmanFanTorus_iff.2
        (isNestedSet_k4MaximalNestedSet₁.nestedCone_subset_bergmanFan
          (intrinsicInterior_subset hw₀_int))
    · exact mk_mem_bergmanFanTorus_iff.2
        (isNestedSet_k4MaximalNestedSet₁.nestedCone_subset_bergmanFan
          (intrinsicInterior_subset hw₁_int))
  have hFW_int : (fermatWeberSet v ∩
      (TropProjTorus.mk '' intrinsicInterior ℝ (nestedCone k4MaximalNestedSet₁))).Nonempty :=
    ⟨v 0, mem_fermatWeberSet_fin2 v 0, ⟨w₀, hw₀_int, rfl⟩⟩
  refine ⟨hrk, isMaximalNestedCone_k4MaximalNestedSet₁,
    isGreatest_isProjSafetyRadius (completeGraphMatroid_ground 4) hrk,
    isFWSafetyRadius_half (completeGraphMatroid_ground 4),
    exists_pos_isFWStochasticSafetyRadius (completeGraphMatroid_ground 4) (by norm_num) hq,
    T, v, hT_bin, hT_eq, hT_ne, hT_pos,
    circuitGap_completeGraphMatroid_treeMetric (by decide) hT_eq hT_ne hT_pos,
    hv_berg,
    fermatWeberSet_inter_bergmanFanTorus_eq (completeGraphMatroid_ground 4) hv_berg,
    hFW_int,
    fwConeClearance_pos (completeGraphMatroid_ground 4) hrk
      isMaximalNestedCone_k4MaximalNestedSet₁ hFW_int⟩

end JointNonVacuity

end Papers.arxiv_2505_09584
