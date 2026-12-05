

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Morotti, Davide Evangelista, Andrea
   Sebastiani, Elena Loli Piccolomini, "Adaptive Weighted Total Variation boosted by learning
   techniques in few-view tomographic imaging", arXiv:2501.09845v1,
   https://arxiv.org/abs/2501.09845v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09845.Model

/-!
# Coercivity, Existence, and Solution-Set Properties for Adaptive Weighted TV

Coercivity of the adaptive weighted TV objective `weightedTVObj`, existence of constrained
minimizers over `nonnegCone`, and fidelity/regularization invariance across the optimal set `M`
(`arXiv:2501.09845v1`, Section 3 and Appendix A.1, A.3).

## Main declarations

* `Papers.arxiv_2501_09845.exists_pos_mul_norm_le_norm_add_tvFunctional` — positive
  norm equivalence `c * ‖x‖ ≤ ‖K x‖ + TV x` derived from Assumption (A.1).
* `Papers.arxiv_2501_09845.weightedTVObj_coercive` — coercivity (`Tendsto` at
  `cobounded`) of `weightedTVObj`.
* `Papers.arxiv_2501_09845.isCompact_sublevel_weightedTVObj` — compactness of constrained
  sublevel sets `{x ∈ X | J_{Ψ,δ}(x) ≤ C}`.
* `Papers.arxiv_2501_09845.exists_mem_minimizerSet` — existence of constrained minimizers
  over `nonnegCone n`.
* `Papers.arxiv_2501_09845.sub_mem_ker_of_mem_minimizerSet` — difference of any two
  minimizers lies in `ker K`.
* `Papers.arxiv_2501_09845.weightedTVReg_eq_of_mem_minimizerSet` — invariance of
  `weightedTVReg` across all minimizers.

## Source correspondence

* Section 3 (`4_well-posedness.tex`): Assumption (A.1), Lemma 2 (`weightedTVObj_coercive`),
  Theorem 1 (`exists_mem_minimizerSet`), Lemma 5 (`sub_mem_ker_of_mem_minimizerSet`,
  `weightedTVReg_eq_of_mem_minimizerSet`).
* Appendix A (`7_appendix_proof.tex`): Appendix A.1 and A.3 proofs of coercivity and
  solution-set properties.

## Implementation notes

* Generalizes Theorem 1 by omitting the unused hypotheses `Ψ ∈ Rec_{m,n}` and `p ∈ (0, 1)`,
  proves Lemma 2 via unit-sphere compactness without the split-complement gap in Appendix A.1,
  and omits Assumption (A.1) where unneeded in `sub_mem_ker_of_mem_minimizerSet`.
-/

@[expose] public section

noncomputable section

open Bornology Filter Metric Set Topology
open scoped BigOperators

namespace Papers.arxiv_2501_09845

section CoercivityAndExistence

/-- Under `ker K ⊓ ker (gradOp D_h D_v) = ⊥`, the seminorm
`x ↦ ‖K x‖ + tvFunctional D_h D_v x` bounds `c * ‖x‖` from below for some `c > 0`. -/
theorem exists_pos_mul_norm_le_norm_add_tvFunctional {m n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hker : LinearMap.ker K ⊓ LinearMap.ker (gradOp D_h D_v) = ⊥) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : EuclideanSpace ℝ (Fin n), c * ‖x‖ ≤ ‖K x‖ + tvFunctional D_h D_v x := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨1, one_pos, fun x ↦ ?_⟩
    have hx0 : x = 0 := Subsingleton.elim x 0
    simp [hx0]
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    let i₀ : Fin n := ⟨0, hpos⟩
    let e₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ if i = i₀ then (1 : ℝ) else 0
    have he₀_norm : ‖e₀‖ = 1 := by
      have hsq : ‖e₀‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp [e₀]
      nlinarith [norm_nonneg e₀]
    let S : Set (EuclideanSpace ℝ (Fin n)) := Metric.sphere 0 1
    have hS_ne : S.Nonempty := ⟨e₀, by simp [S, he₀_norm]⟩
    have hS_compact : IsCompact S := isCompact_sphere 0 1
    let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ‖K x‖ + tvFunctional D_h D_v x
    have hφ_cont : Continuous φ :=
      (K.continuous_of_finiteDimensional.norm).add (continuous_tvFunctional D_h D_v)
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := hS_compact.exists_isMinOn hS_ne hφ_cont.continuousOn
    have hx₀_norm : ‖x₀‖ = 1 := by simpa [S] using hx₀_mem
    have hx₀_ne : x₀ ≠ 0 := fun h ↦ by simp [h] at hx₀_norm
    have hφ_pos : 0 < φ x₀ := by
      have h_nonneg : 0 ≤ φ x₀ := add_nonneg (norm_nonneg _) (tvFunctional_nonneg D_h D_v x₀)
      refine lt_of_le_of_ne h_nonneg ?_
      intro hzero
      have hK0 : ‖K x₀‖ = 0 := by
        linarith [norm_nonneg (K x₀), tvFunctional_nonneg D_h D_v x₀]
      have hTV0 : tvFunctional D_h D_v x₀ = 0 := by
        linarith [norm_nonneg (K x₀), tvFunctional_nonneg D_h D_v x₀]
      have hx_kerK : x₀ ∈ LinearMap.ker K := by rwa [LinearMap.mem_ker, ← norm_eq_zero]
      have hx_kerD : x₀ ∈ LinearMap.ker (gradOp D_h D_v) :=
        (tvFunctional_eq_zero_iff D_h D_v).1 hTV0
      have hx_bot : x₀ ∈ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) := by
        rw [← hker]
        exact ⟨hx_kerK, hx_kerD⟩
      exact hx₀_ne ((Submodule.mem_bot ℝ).1 hx_bot)
    refine ⟨φ x₀, hφ_pos, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    · have hnx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
      let u : EuclideanSpace ℝ (Fin n) := ‖x‖⁻¹ • x
      have hu_mem : u ∈ S := by
        simp only [S, Metric.mem_sphere, dist_zero_right, u, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.2 hnx_pos.le)]
        field_simp [hnx_pos.ne']
      have hu_le : φ x₀ ≤ φ u := hx₀_min hu_mem
      have hφ_u : φ u = ‖x‖⁻¹ * φ x := by
        have hinv : 0 ≤ ‖x‖⁻¹ := inv_nonneg.2 hnx_pos.le
        simp only [φ, u, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hinv,
          tvFunctional_smul]
        ring
      rw [hφ_u] at hu_le
      calc
        φ x₀ * ‖x‖ ≤ (‖x‖⁻¹ * φ x) * ‖x‖ := mul_le_mul_of_nonneg_right hu_le hnx_pos.le
        _ = φ x := by field_simp [hnx_pos.ne']

/-- Coercivity of `weightedTVObj` along `cobounded` under `ker K ⊓ ker (gradOp D_h D_v) = ⊥`,
`0 < η`, and `0 < lam`. -/
theorem weightedTVObj_coercive {m n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hker : LinearMap.ker K ⊓ LinearMap.ker (gradOp D_h D_v) = ⊥)
    {η lam : ℝ} (hη : 0 < η) (hlam : 0 < lam) (p : ℝ)
    (Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) :
    Tendsto (weightedTVObj K D_h D_v η p lam Ψ y)
      (cobounded (EuclideanSpace ℝ (Fin n))) atTop := by
  by_cases hn : n = 0
  · subst hn
    have hbd : BoundedSpace (EuclideanSpace ℝ (Fin 0)) := by
      refine ⟨isBounded_iff_forall_norm_le.2 ⟨0, fun x _ ↦ ?_⟩⟩
      rw [Subsingleton.elim x 0, norm_zero]
    rw [cobounded_eq_bot_iff.2 hbd]
    exact tendsto_bot
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    let i₀ : Fin n := ⟨0, hpos⟩
    let w : EuclideanSpace ℝ (Fin n) := adaptiveWeights D_h D_v η p (Ψ y)
    let w₀ : ℝ := Finset.univ.inf' ⟨i₀, Finset.mem_univ i₀⟩ fun i ↦ w i
    have hw₀_pos : 0 < w₀ :=
      (Finset.lt_inf'_iff _).2 fun i _ ↦ adaptiveWeights_pos D_h D_v hη p (Ψ y) i
    have hw_le : ∀ i, w₀ ≤ w i := fun i ↦ Finset.inf'_le _ (Finset.mem_univ i)
    have hR_lower : ∀ x, w₀ * tvFunctional D_h D_v x ≤ weightedTVReg D_h D_v η p Ψ y x := by
      intro x
      rw [tvFunctional_def, weightedTVReg_def, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (hw_le i) (gradMag_nonneg D_h D_v x i)
    obtain ⟨c, hc, hnorm⟩ := exists_pos_mul_norm_le_norm_add_tvFunctional K D_h D_v hker
    rw [Filter.tendsto_atTop]
    intro M
    let M₀ : ℝ := max M 0
    let R : ℝ := (‖y‖ + max (2 * √M₀) (2 * M₀ / (lam * w₀))) / c + 1
    filter_upwards [eventually_cobounded_le_norm (E := EuclideanSpace ℝ (Fin n)) R] with x hx
    have hcx : ‖y‖ + max (2 * √M₀) (2 * M₀ / (lam * w₀)) ≤ c * ‖x‖ := by
      have h1 : (‖y‖ + max (2 * √M₀) (2 * M₀ / (lam * w₀))) / c ≤ ‖x‖ :=
        (le_add_of_nonneg_right (by positivity : (0 : ℝ) ≤ 1)).trans hx
      exact ((div_le_iff₀ hc).1 h1).trans_eq (mul_comm _ _)
    let t : ℝ := c * ‖x‖ - ‖y‖
    have hmax_le_t : max (2 * √M₀) (2 * M₀ / (lam * w₀)) ≤ t :=
      le_sub_iff_add_le'.2 hcx
    have hK_tri : ‖K x‖ ≤ ‖K x - y‖ + ‖y‖ := by
      calc
        ‖K x‖ = ‖(K x - y) + y‖ := by simp
        _ ≤ ‖K x - y‖ + ‖y‖ := norm_add_le _ _
    have ht_le : t ≤ ‖K x - y‖ + tvFunctional D_h D_v x := by
      have h := hnorm x
      exact sub_le_iff_le_add.2 (h.trans (by
        calc
          ‖K x‖ + tvFunctional D_h D_v x
              ≤ (‖K x - y‖ + ‖y‖) + tvFunctional D_h D_v x := by gcongr
          _ = ‖K x - y‖ + tvFunctional D_h D_v x + ‖y‖ := by ring))
    have hM₀_le : M₀ ≤ weightedTVObj K D_h D_v η p lam Ψ y x := by
      rw [weightedTVObj_def]
      have hfid_nonneg : 0 ≤ ‖K x - y‖ ^ 2 := sq_nonneg _
      have hreg_nonneg : 0 ≤ lam * weightedTVReg D_h D_v η p Ψ y x :=
        mul_nonneg hlam.le (weightedTVReg_nonneg D_h D_v hη p Ψ y x)
      rcases le_or_gt (t / 2) ‖K x - y‖ with hfid | hfid
      · have hsqrt : √M₀ ≤ ‖K x - y‖ := by
          have h2 : 2 * √M₀ ≤ t := (le_max_left _ _).trans hmax_le_t
          exact (le_div_iff₀ zero_lt_two).2 (h2.trans_eq' (mul_comm _ _)) |>.trans hfid
        have hsq : M₀ ≤ ‖K x - y‖ ^ 2 := by
          have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
          rwa [Real.sq_sqrt (le_max_right M 0)] at hpow
        exact hsq.trans (le_add_of_nonneg_right hreg_nonneg)
      · have htv : t / 2 ≤ tvFunctional D_h D_v x := by
          have : t / 2 + t / 2 = t := add_halves t
          linarith
        have hlw : 0 < lam * w₀ := mul_pos hlam hw₀_pos
        have ht_bound : M₀ / (lam * w₀) ≤ t / 2 := by
          have h2 : 2 * (M₀ / (lam * w₀)) ≤ t := by
            rw [← mul_div_assoc]
            exact (le_max_right _ _).trans hmax_le_t
          exact ((le_div_iff₀ zero_lt_two).2 (h2.trans_eq' (mul_comm _ _)))
        have hmul : M₀ ≤ (lam * w₀) * tvFunctional D_h D_v x := by
          have h1 : M₀ / (lam * w₀) ≤ tvFunctional D_h D_v x := ht_bound.trans htv
          exact ((div_le_iff₀ hlw).1 h1).trans_eq (mul_comm _ _)
        have hreg_bound : (lam * w₀) * tvFunctional D_h D_v x ≤
            lam * weightedTVReg D_h D_v η p Ψ y x := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (hR_lower x) hlam.le
        exact (hmul.trans hreg_bound).trans (le_add_of_nonneg_left hfid_nonneg)
    exact (le_max_left M 0).trans hM₀_le

/-- Compactness of every constrained sublevel set `{x ∈ nonnegCone n | J_{Ψ,δ}(x) ≤ C}`. -/
theorem isCompact_sublevel_weightedTVObj {m n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hker : LinearMap.ker K ⊓ LinearMap.ker (gradOp D_h D_v) = ⊥)
    {η lam : ℝ} (hη : 0 < η) (hlam : 0 < lam) (p : ℝ)
    (Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (C : ℝ) :
    IsCompact {x ∈ nonnegCone n | weightedTVObj K D_h D_v η p lam Ψ y x ≤ C} := by
  have hcoerc : Tendsto (weightedTVObj K D_h D_v η p lam Ψ y)
      (cobounded (EuclideanSpace ℝ (Fin n))) atTop :=
    weightedTVObj_coercive K D_h D_v hker hη hlam p Ψ y
  have hev : ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin n)),
      C < weightedTVObj K D_h D_v η p lam Ψ y x :=
    hcoerc.eventually_gt_atTop C
  obtain ⟨R, -, hR⟩ :=
    (Filter.hasBasis_cobounded_norm (E := EuclideanSpace ℝ (Fin n))).eventually_iff.1 hev
  have hbd : IsBounded {x ∈ nonnegCone n | weightedTVObj K D_h D_v η p lam Ψ y x ≤ C} := by
    refine isBounded_iff_forall_norm_le.2 ⟨R, fun x hx ↦ ?_⟩
    by_contra hgt
    have hx_gt : R ≤ ‖x‖ := (not_le.1 hgt).le
    exact (not_le_of_gt (hR hx_gt)) hx.2
  have hclosed : IsClosed {x ∈ nonnegCone n | weightedTVObj K D_h D_v η p lam Ψ y x ≤ C} :=
    (isClosed_nonnegCone n).inter
      (isClosed_le (continuous_weightedTVObj K D_h D_v η p lam Ψ y) continuous_const)
  exact isCompact_of_isClosed_isBounded hclosed hbd

/-- Existence of a constrained minimizer of `weightedTVObj` over `nonnegCone n` under
`ker K ⊓ ker (gradOp D_h D_v) = ⊥`, `0 < η`, and `0 < lam`. -/
theorem exists_mem_minimizerSet {m n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hker : LinearMap.ker K ⊓ LinearMap.ker (gradOp D_h D_v) = ⊥)
    {η lam : ℝ} (hη : 0 < η) (hlam : 0 < lam) (p : ℝ)
    (Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) :
    (minimizerSet K D_h D_v η p lam Ψ y).Nonempty := by
  let S : Set (EuclideanSpace ℝ (Fin n)) :=
    {x ∈ nonnegCone n |
      weightedTVObj K D_h D_v η p lam Ψ y x ≤ weightedTVObj K D_h D_v η p lam Ψ y 0}
  have hS_ne : S.Nonempty := ⟨0, zero_mem_nonnegCone n, le_rfl⟩
  have hS_compact : IsCompact S :=
    isCompact_sublevel_weightedTVObj K D_h D_v hker hη hlam p Ψ y
      (weightedTVObj K D_h D_v η p lam Ψ y 0)
  obtain ⟨xStar, hxStar_mem, hxStar_min⟩ :=
    hS_compact.exists_isMinOn hS_ne
      (continuous_weightedTVObj K D_h D_v η p lam Ψ y).continuousOn
  refine ⟨xStar, ?_⟩
  rw [mem_minimizerSet_iff]
  refine ⟨hxStar_mem.1, fun x hx ↦ ?_⟩
  by_cases hxS : x ∈ S
  · exact hxStar_min hxS
  · have hx_gt :
        weightedTVObj K D_h D_v η p lam Ψ y 0 < weightedTVObj K D_h D_v η p lam Ψ y x :=
      lt_of_not_ge fun hle ↦ hxS ⟨hx, hle⟩
    exact hxStar_mem.2.trans hx_gt.le

end CoercivityAndExistence

section SolutionSetProperties

/-- Any two minimizers of `weightedTVObj` over `nonnegCone n` differ by an element of `ker K`
when `0 < η` and `0 ≤ lam`. -/
theorem sub_mem_ker_of_mem_minimizerSet {m n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {η lam : ℝ} (hη : 0 < η) (hlam : 0 ≤ lam) (p : ℝ)
    (Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    (hx₁ : x₁ ∈ minimizerSet K D_h D_v η p lam Ψ y)
    (hx₂ : x₂ ∈ minimizerSet K D_h D_v η p lam Ψ y) :
    x₁ - x₂ ∈ LinearMap.ker K := by
  rw [mem_minimizerSet_iff] at hx₁ hx₂
  have hx_mid_mem : (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂ ∈ nonnegCone n :=
    (convex_nonnegCone n) hx₁.1 hx₂.1 (by norm_num) (by norm_num) (by norm_num)
  have hmin1 :
      weightedTVObj K D_h D_v η p lam Ψ y x₁ ≤
        weightedTVObj K D_h D_v η p lam Ψ y ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) :=
    hx₁.2 hx_mid_mem
  have heq_val :
      weightedTVObj K D_h D_v η p lam Ψ y x₁ = weightedTVObj K D_h D_v η p lam Ψ y x₂ :=
    le_antisymm (hx₁.2 hx₂.1) (hx₂.2 hx₁.1)
  have hmid := weightedTVObj_midpoint_le K D_h D_v hη p hlam Ψ y x₁ x₂
  have hnorm_sq : ‖K x₁ - K x₂‖ ^ 2 ≤ 0 := by linarith
  have hKeq : K x₁ = K x₂ := sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm (by
    nlinarith [sq_nonneg ‖K x₁ - K x₂‖]) (norm_nonneg _)))
  rw [LinearMap.mem_ker, map_sub, hKeq, sub_self]

/-- Any two minimizers of `weightedTVObj` over `nonnegCone n` have equal `weightedTVReg` values
when `0 < η` and `0 < lam`. -/
theorem weightedTVReg_eq_of_mem_minimizerSet {m n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {η lam : ℝ} (hη : 0 < η) (hlam : 0 < lam) (p : ℝ)
    (Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    (hx₁ : x₁ ∈ minimizerSet K D_h D_v η p lam Ψ y)
    (hx₂ : x₂ ∈ minimizerSet K D_h D_v η p lam Ψ y) :
    weightedTVReg D_h D_v η p Ψ y x₁ = weightedTVReg D_h D_v η p Ψ y x₂ := by
  have hker := sub_mem_ker_of_mem_minimizerSet K D_h D_v hη hlam.le p Ψ y hx₁ hx₂
  have hKeq : K x₁ = K x₂ := sub_eq_zero.1 (by rwa [LinearMap.mem_ker, map_sub] at hker)
  rw [mem_minimizerSet_iff] at hx₁ hx₂
  have heq_val :
      weightedTVObj K D_h D_v η p lam Ψ y x₁ = weightedTVObj K D_h D_v η p lam Ψ y x₂ :=
    le_antisymm (hx₁.2 hx₂.1) (hx₂.2 hx₁.1)
  rw [weightedTVObj_def, weightedTVObj_def, hKeq] at heq_val
  have hmul : lam * weightedTVReg D_h D_v η p Ψ y x₁ =
      lam * weightedTVReg D_h D_v η p Ψ y x₂ := by linarith
  exact mul_left_cancel₀ hlam.ne' hmul

end SolutionSetProperties

end Papers.arxiv_2501_09845
