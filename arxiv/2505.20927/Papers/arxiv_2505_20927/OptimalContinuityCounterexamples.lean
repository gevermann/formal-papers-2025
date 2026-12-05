module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cordiano, Matin Jafarian, Bart De
   Schutter, "Uncertainty Partitioning with Probabilistic Feasibility and Performance Guarantees
   for Chance-Constrained Optimization", arXiv:2505.20927, https://arxiv.org/abs/2505.20927.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_20927.OptimalContinuityBounds

/-!
# Continuity Counterexamples and 2D Euclidean Non-Vacuity Witness

Counterexamples documenting the two boundary/sign discrepancies in Lemma 6
(`\label{lemma:optimality_hdist}`, p. 5, Appendix F, pp. 11–12) of Francesco Cordiano, Matin
Jafarian, and Bart De Schutter, *"Uncertainty Partitioning with Probabilistic Feasibility and
Performance Guarantees for Chance-Constrained Optimization"* (`arXiv:2505.20927v1`), together with
a joint two-dimensional Euclidean intended-domain benchmark witness under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_20927.exists_counterexample_strictSubset_jump_margin`: shows why restricting
  the non-jump margin to strict subsets `J ⊂ Finset.univ` fails when `ε + δ > 1`.
- `Papers.arxiv_2505_20927.exists_counterexample_lemma6_sub_sign`: shows why `‖τ - γ‖₂` vanishes
  on symmetric bounded cells while `chanceOptVal - partitionOptVal < -c` a.s.
- `Papers.arxiv_2505_20927.exists_euclidean_optimality_continuity_witness`: joint 2D Euclidean
  non-vacuity witness for `probabilistic_optimality_continuity_affine_singleMode_aPriori`.

## Source correspondence

- `root.tex`:
  - Section IV.C & Appendix F, Lemma 6 (`\label{lemma:optimality_hdist}`,
    `\eqref{lemma:feas_set_jump:assum}`–`\eqref{lemma:optimality_hdist_claim}`, pp. 5–6, 11–12).

## Formalization notes

1. `exists_counterexample_strictSubset_jump_margin`: shows why reading `\subset` in
   `\eqref{lemma:feas_set_jump:assum}`–`\eqref{lemma:feas_set_jump:delta_interval}` strictly
   (`J ⊊ Finset.univ`) fails at `K = 2, hp = (1/2, 1/2), ε = 4/5, δ = 1/4 ∈ (0, 3/10)` because
   `ε + δ = 21/20 > 1`, confirming that Appendix F's `2^K`-subset convention (`J ⊆ Finset.univ`)
   is required.
2. `exists_counterexample_lemma6_sub_sign`: `P = 1/2 δ_{-1/2} + 1/2 δ_{1/2}` on `[-1, 1]` yields
   `‖τ - γ‖₂ = 0` so the raw interval fails with probability `1`.
-/

@[expose] public section

noncomputable section

open Bornology Function MeasureTheory Metric Set
open scoped BigOperators ENNReal Matrix NNReal

namespace Papers.arxiv_2505_20927

/-! ### 4. Counterexamples and 2D Euclidean intended-domain non-vacuity witness -/

section CounterexamplesAndWitness

private lemma measureReal_le_of_subset_union_null {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {A B N : Set α} (hN : μ N = 0)
    (hsub : A ⊆ B ∪ N) : μ.real A ≤ μ.real B :=
  (measureReal_mono hsub).trans ((measureReal_union_le B N).trans (by simp [Measure.real, hN]))

private lemma minSubmatrixSingularValue_pmOne :
    minSubmatrixSingularValue
      (Matrix.of fun (l : Fin 2) (_ : Fin 1) ↦ if l = 0 then (1 : ℝ) else -1) = 1 := by
  classical
  let C₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun l _ ↦ if l = 0 then 1 else -1
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  have hunit (e : Fin 1 → Fin 2) : IsUnit (C₀.submatrix e id).det := by
    rw [Matrix.det_fin_one]
    rcases hfin2 (e 0) with h0 | h0 <;> simp [C₀, h0]
  have hsval (e : Fin 1 → Fin 2) : (C₀.submatrix e id).minSingularValue = 1 := by
    rw [matrix_minSingularValue_finOne]
    rcases hfin2 (e 0) with h0 | h0 <;> simp [C₀, h0]
  rw [minSubmatrixSingularValue_def]; dsimp only
  rw [Finset.filter_true_of_mem fun e _ ↦ hunit e, dite_eq_left Finset.univ_nonempty]
  exact le_antisymm ((Finset.inf'_le _ (Finset.mem_univ (fun _ ↦ 0))).trans_eq (hsval _))
    ((Finset.le_inf'_iff _ _).mpr fun e _ ↦ (hsval e).ge)

/-- **Counterexample 1 (Strict-subset `J ⊂ {1,...,K}` vs. all-subset `J ⊆ {1,...,K}` jump margin)**:
for `K = 2`, uniform positive weights `hp = ![1 / 2, 1 / 2]`, `ε = 4 / 5 ∈ (0, 1)`, and
`δ = 1 / 4 ∈ (0, ε]` on `𝒳 = [-4, 4]` with nonnegative bi-Lipschitz cost `J(x, θ) = x 0 + 4`,
`0 < minSubmatrixSingularValue (C 0)`, nonempty tightened pieces `polytopeTightSet`, and
`polytopeRelaxSet ⊆ 𝒳` for all `J_k ∈ activeCellSubsets hp (4 / 5)`, `δ` satisfies
`0 < δ < |ε - ∑ j ∈ J, hp j|` for every strict subset `J ⊂ Finset.univ` (`min_{J ⊂} = 3 / 10`),
yet `affineRPFeasibleSet ... (ε - δ) ≠ affineRPFeasibleSet ... (ε + δ)` and the relaxed optimal
value strictly drops at `ε + δ`. -/
theorem exists_counterexample_strictSubset_jump_margin :
    ∃ (𝒳 : Set (EuclideanSpace ℝ (Fin 1))) (Dcell : Fin 2 → Set (Fin 1 → ℝ))
      (C : Fin 1 → Matrix (Fin 2) (Fin 1) ℝ) (D : Fin 1 → Matrix (Fin 2) (Fin 1) ℝ)
      (b : Fin 1 → Fin 2 → ℝ) (htheta : Fin 2 → Fin 1 → ℝ) (hp : Fin 2 → ℝ)
      (J : EuclideanSpace ℝ (Fin 1) → (Fin 1 → ℝ) → ℝ),
      IsCompact 𝒳 ∧ (∀ j, 0 < hp j) ∧ (∑ j, hp j = 1) ∧
      (∀ j, htheta j ∈ Dcell j) ∧ (∀ j, (Dcell j).Nonempty) ∧ (∀ j, IsBounded (Dcell j)) ∧
      0 < minSubmatrixSingularValue (C 0) ∧
      IsCostBiLipschitz 𝒳 (⋃ j, Dcell j) J 1 1 ∧
      (∀ x ∈ 𝒳, ∀ θ ∈ ⋃ j, Dcell j, 0 ≤ J x θ) ∧
      (∀ J_k ∈ activeCellSubsets hp (4 / 5),
        (polytopeTightSet (singleModeStackedMatrix (C 0) J_k)
          (fun p ↦ -(D 0 *ᵥ htheta p.1.1) p.2 - b 0 p.2)
          (fun p ↦ affineTightening Dcell D htheta p.1.1 0 p.2)).Nonempty) ∧
      (∀ J_k ∈ activeCellSubsets hp (4 / 5),
        polytopeRelaxSet (singleModeStackedMatrix (C 0) J_k)
          (fun p ↦ -(D 0 *ᵥ htheta p.1.1) p.2 - b 0 p.2)
          (fun p ↦ affineRelaxation Dcell D htheta p.1.1 0 p.2) ⊆ 𝒳) ∧
      (∀ S : Finset (Fin 2), S ⊂ Finset.univ → (4 / 5 : ℝ) ≠ ∑ j ∈ S, hp j) ∧
      (∀ S : Finset (Fin 2), S ⊂ Finset.univ → (1 / 4 : ℝ) < |(4 / 5 : ℝ) - ∑ j ∈ S, hp j|) ∧
      (affinePPFeasibleSet 𝒳 Dcell C D b htheta hp (4 / 5)).Nonempty ∧
      affineRPFeasibleSet 𝒳 Dcell C D b htheta hp (4 / 5 - 1 / 4) ≠
        affineRPFeasibleSet 𝒳 Dcell C D b htheta hp (4 / 5 + 1 / 4) ∧
      sInf (partitionObj hp htheta J ''
          affineRPFeasibleSet 𝒳 Dcell C D b htheta hp (4 / 5 + 1 / 4)) <
        sInf (partitionObj hp htheta J ''
          affineRPFeasibleSet 𝒳 Dcell C D b htheta hp (4 / 5 - 1 / 4)) := by
  let 𝒳 : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 4
  let Dcell : Fin 2 → Set (Fin 1 → ℝ) :=
    ![{θ | -1 ≤ θ 0 ∧ θ 0 ≤ 0}, {θ | 0 ≤ θ 0 ∧ θ 0 ≤ 1}]
  let C : Fin 1 → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ Matrix.of fun l _ ↦ if l = 0 then 1 else -1
  let D : Fin 1 → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ 1
  let b : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ -2
  let htheta : Fin 2 → Fin 1 → ℝ := fun j _ ↦ if j = 0 then -1 / 2 else 1 / 2
  let hp : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let J : EuclideanSpace ℝ (Fin 1) → (Fin 1 → ℝ) → ℝ := fun x _ ↦ x 0 + 4
  have hhp_pos : ∀ j, 0 < hp j := fun j ↦ by fin_cases j <;> norm_num [hp]
  have hhp_sum : ∑ j, hp j = 1 := by simp [Fin.sum_univ_two, hp]; norm_num
  have hmem : ∀ j, htheta j ∈ Dcell j := fun j ↦ by
    fin_cases j <;> simp [htheta, Dcell] <;> norm_num
  have hbdd : ∀ j, IsBounded (Dcell j) := fun j ↦ by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨1, fun θ hθ ↦ (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_⟩
    rw [Subsingleton.elim i 0, Real.norm_eq_abs]
    fin_cases j
    · change -1 ≤ θ 0 ∧ θ 0 ≤ 0 at hθ; exact abs_le.mpr ⟨hθ.1, by linarith [hθ.2]⟩
    · change 0 ≤ θ 0 ∧ θ 0 ≤ 1 at hθ; exact abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩
  have hσC_pos : 0 < minSubmatrixSingularValue (C 0) := by
    rw [show C 0 = Matrix.of fun (l : Fin 2) (_ : Fin 1) ↦ if l = 0 then (1 : ℝ) else -1 from rfl,
      minSubmatrixSingularValue_pmOne]
    norm_num
  have hJlip : IsCostBiLipschitz 𝒳 (⋃ j, Dcell j) J 1 1 := ⟨one_pos, one_pos,
    fun x _ θ₁ _ θ₂ _ ↦ by simp [J],
    fun θ _ x₁ _ x₂ _ ↦ by
      rw [show J x₁ θ - J x₂ θ = x₁ 0 - x₂ 0 by simp [J], one_mul, EuclideanSpace.norm_eq,
        Fin.sum_univ_one, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]⟩
  have hJ_nonneg : ∀ x ∈ 𝒳, ∀ θ ∈ ⋃ j, Dcell j, 0 ≤ J x θ := by
    intro x hx θ _
    rw [mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_one,
      Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs, abs_le] at hx
    simp only [J]; linarith [hx.1]
  have hss_margin : ∀ S : Finset (Fin 2), S ⊂ Finset.univ →
      (1 / 4 : ℝ) < |(4 / 5 : ℝ) - ∑ j ∈ S, hp j| := by
    intro S hS; obtain ⟨j₀, _, hj₀⟩ := Finset.exists_of_ssubset hS
    have hle : ∑ j ∈ S, hp j ≤ ∑ j ∈ Finset.univ.erase j₀, hp j :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj ↦ Finset.mem_erase.mpr ⟨fun heq ↦ hj₀ (heq ▸ hj), Finset.mem_univ j⟩)
        (fun j _ _ ↦ (hhp_pos j).le)
    have herase : ∑ j ∈ Finset.univ.erase j₀, hp j = 1 / 2 := by
      have := Finset.add_sum_erase Finset.univ hp (Finset.mem_univ j₀)
      have hj₀_val : hp j₀ = 1 / 2 := by fin_cases j₀ <;> rfl
      linarith
    have hnonneg : 0 ≤ ∑ j ∈ S, hp j := Finset.sum_nonneg fun j _ ↦ (hhp_pos j).le
    rw [abs_of_pos (by linarith)]; linarith
  have hτ_le (j : Fin 2) (l : Fin 2) : affineTightening Dcell D htheta j 0 l ≤ 1 / 2 := by
    rw [affineTightening_def]; refine csSup_le ⟨0, htheta j, hmem j, by simp⟩ ?_
    rintro _ ⟨θ, hθ, rfl⟩
    have hmul : (D 0 *ᵥ (θ - htheta j)) l = θ 0 - htheta j 0 := by
      fin_cases l <;> simp [D, Matrix.mulVec, dotProduct]
    dsimp only; rw [hmul]; fin_cases j
    · change -1 ≤ θ 0 ∧ θ 0 ≤ 0 at hθ
      simp [htheta]; linarith [hθ.1, hθ.2]
    · change 0 ≤ θ 0 ∧ θ 0 ≤ 1 at hθ
      simp [htheta]; linarith [hθ.1, hθ.2]
  have hγ_le (j : Fin 2) (l : Fin 2) : affineRelaxation Dcell D htheta j 0 l ≤ 1 / 2 := by
    rw [affineRelaxation_def]; refine csSup_le ⟨0, htheta j, hmem j, by simp⟩ ?_
    rintro _ ⟨θ, hθ, rfl⟩
    have hmul : (D 0 *ᵥ (htheta j - θ)) l = htheta j 0 - θ 0 := by
      fin_cases l <;> simp [D, Matrix.mulVec, dotProduct]
    dsimp only; rw [hmul]; fin_cases j
    · change -1 ≤ θ 0 ∧ θ 0 ≤ 0 at hθ
      simp [htheta]; linarith [hθ.1, hθ.2]
    · change 0 ≤ θ 0 ∧ θ 0 ≤ 1 at hθ
      simp [htheta]; linarith [hθ.1, hθ.2]
  have hne_tight : ∀ J_k ∈ activeCellSubsets hp (4 / 5),
      (polytopeTightSet (singleModeStackedMatrix (C 0) J_k)
        (fun p ↦ -(D 0 *ᵥ htheta p.1.1) p.2 - b 0 p.2)
        (fun p ↦ affineTightening Dcell D htheta p.1.1 0 p.2)).Nonempty := by
    intro J_k _; refine ⟨0, fun ⟨j, l⟩ ↦ ?_⟩
    have hm : (singleModeStackedMatrix (C 0) J_k *ᵥ
        (0 : EuclideanSpace ℝ (Fin 1)).ofLp) (j, l) = 0 := by
      rw [WithLp.ofLp_zero, Matrix.mulVec_zero, Pi.zero_apply]
    rw [hm]; simp only [Pi.sub_apply]
    have hτ := hτ_le j.1 l
    rcases (by decide : ∀ y : Fin 2, y = 0 ∨ y = 1) j.1 with hj0 | hj1
    · rw [hj0] at hτ ⊢; simp [D, htheta, b, Matrix.mulVec, dotProduct] at hτ ⊢; linarith
    · rw [hj1] at hτ ⊢; simp [D, htheta, b, Matrix.mulVec, dotProduct] at hτ ⊢; linarith
  have hsub_𝒳 : ∀ J_k ∈ activeCellSubsets hp (4 / 5),
      polytopeRelaxSet (singleModeStackedMatrix (C 0) J_k)
        (fun p ↦ -(D 0 *ᵥ htheta p.1.1) p.2 - b 0 p.2)
        (fun p ↦ affineRelaxation Dcell D htheta p.1.1 0 p.2) ⊆ 𝒳 := by
    intro J_k hJ_k x hx
    have hJ_sum := mem_activeCellSubsets_iff.mp hJ_k
    have hJ_ne : J_k.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty] at hJ_sum; norm_num at hJ_sum
    obtain ⟨j₀, hj₀⟩ := hJ_ne
    have hx0 := hx (⟨j₀, hj₀⟩, 0)
    have hx1 := hx (⟨j₀, hj₀⟩, 1)
    have hm0 : (singleModeStackedMatrix (C 0) J_k *ᵥ x.ofLp) (⟨j₀, hj₀⟩, 0) = (C 0 *ᵥ x.ofLp) 0 :=
      rfl
    have hm1 : (singleModeStackedMatrix (C 0) J_k *ᵥ x.ofLp) (⟨j₀, hj₀⟩, 1) = (C 0 *ᵥ x.ofLp) 1 :=
      rfl
    simp only [Pi.add_apply] at hx0 hx1
    rw [hm0] at hx0; rw [hm1] at hx1
    have hbx : -3 ≤ x 0 ∧ x 0 ≤ 3 := by
      fin_cases j₀
      · have h0 := hγ_le 0 0; have h1 := hγ_le 0 1
        simp [C, D, b, htheta, Matrix.mulVec, dotProduct] at hx0 hx1 h0 h1
        exact ⟨by linarith, by linarith⟩
      · have h0 := hγ_le 1 0; have h1 := hγ_le 1 1
        simp [C, D, b, htheta, Matrix.mulVec, dotProduct] at hx0 hx1 h0 h1
        exact ⟨by linarith, by linarith⟩
    simp only [𝒳, mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_one,
      Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs, abs_le]
    exact ⟨by linarith [hbx.1], by linarith [hbx.2]⟩
  have h0_rob : ∀ θ ∈ Dcell 0, affineBranchVec C D b 0 0 θ ≤ 0 := fun θ hθ l ↦ by
    rw [affineBranchVec_apply]
    fin_cases l <;> simp [C, D, b, Matrix.mulVec, dotProduct] <;> linarith [hθ.1, hθ.2]
  have h0_PP (ε' : ℝ) (hε' : 1 / 2 ≤ ε') :
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ affinePPFeasibleSet 𝒳 Dcell C D b htheta hp ε' := by
    classical
    rw [affinePPFeasibleSet_eq_robust 𝒳 C D b htheta hp ε' (fun j ↦ ⟨htheta j, hmem j⟩) hbdd]
    refine ⟨by simp [𝒳], ?_⟩
    have hge : (1 / 2 : ℝ) ≤ ∑ j : Fin 2,
        if ∃ h : Fin 1, ∀ θ ∈ Dcell j, affineBranchVec C D b h 0 θ ≤ 0 then hp j else 0 := by
      rw [Fin.sum_univ_two, ite_eq_left ⟨0, h0_rob⟩]; split_ifs <;> norm_num [hp]
    linarith
  let x_bad : EuclideanSpace ℝ (Fin 1) := !₂[-4]
  have hx_bad_X : x_bad ∈ 𝒳 := by
    simp only [𝒳, mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_one,
      x_bad]
    norm_num [Real.sqrt_le_iff]
  have hx_bad_not_minus :
      x_bad ∉ affineRPFeasibleSet 𝒳 Dcell C D b htheta hp (4 / 5 - 1 / 4) := by
    rw [mem_affineRPFeasibleSet_iff]; rintro ⟨_, hsum_ge⟩
    have hfail (j : Fin 2) :
        ¬ ∃ h : Fin 1, C h *ᵥ x_bad.ofLp + D h *ᵥ htheta j + b h ≤
          affineRelaxation Dcell D htheta j h := by
      rintro ⟨h, hh⟩; rw [Subsingleton.elim h 0] at hh
      have hh1 := (hh 1).trans (hγ_le j 1)
      fin_cases j <;>
        simp [C, D, b, htheta, x_bad, Matrix.mulVec, dotProduct] at hh1 <;> linarith
    simp only [hfail, ↓reduceIte, Finset.sum_const_zero] at hsum_ge; norm_num at hsum_ge
  have hx_bad_in_plus :
      x_bad ∈ affineRPFeasibleSet 𝒳 Dcell C D b htheta hp (4 / 5 + 1 / 4) := by
    rw [mem_affineRPFeasibleSet_iff]; refine ⟨hx_bad_X, ?_⟩
    have hnonneg : (0 : ℝ) ≤ ∑ j : Fin 2,
        if ∃ h : Fin 1, C h *ᵥ x_bad.ofLp + D h *ᵥ htheta j + b h ≤
          affineRelaxation Dcell D htheta j h then hp j else 0 :=
      Finset.sum_nonneg fun j _ ↦ by split_ifs <;> [exact (hhp_pos j).le; exact le_rfl]
    linarith
  have hobj_eq (x : EuclideanSpace ℝ (Fin 1)) : partitionObj hp htheta J x = x 0 + 4 := by
    simp [partitionObj_def, Fin.sum_univ_two, hp, J]; ring
  have hRP_minus_lb : ∀ x ∈ affineRPFeasibleSet 𝒳 Dcell C D b htheta hp (4 / 5 - 1 / 4),
      (1 : ℝ) ≤ partitionObj hp htheta J x := by
    intro x hx; rw [mem_affineRPFeasibleSet_iff] at hx
    have hex : ∃ j : Fin 2, C 0 *ᵥ x.ofLp + D 0 *ᵥ htheta j + b 0 ≤
        affineRelaxation Dcell D htheta j 0 := by
      by_contra hall; push Not at hall
      have hzero : (∑ j : Fin 2,
          if ∃ h : Fin 1, C h *ᵥ x.ofLp + D h *ᵥ htheta j + b h ≤
            affineRelaxation Dcell D htheta j h then hp j else 0) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun ⟨h, hh⟩ ↦
          hall j (Subsingleton.elim h 0 ▸ hh)
      rw [hzero] at hx; linarith [hx.2]
    obtain ⟨j, hj⟩ := hex; have hj1 := (hj 1).trans (hγ_le j 1)
    rw [hobj_eq]
    fin_cases j <;> simp [C, D, b, htheta, Matrix.mulVec, dotProduct] at hj1 <;> linarith
  have hRP_minus_ne :
      (affineRPFeasibleSet 𝒳 Dcell C D b htheta hp (4 / 5 - 1 / 4)).Nonempty :=
    ⟨0, affinePPFeasibleSet_subset_affineRPFeasibleSet 𝒳 C D b htheta
      (fun j ↦ (hhp_pos j).le) le_rfl (fun j ↦ ⟨htheta j, hmem j⟩) hbdd
      (h0_PP (4 / 5 - 1 / 4) (by norm_num))⟩
  have hbdd_plus :
      BddBelow (partitionObj hp htheta J ''
        affineRPFeasibleSet 𝒳 Dcell C D b htheta hp (4 / 5 + 1 / 4)) := by
    refine ⟨0, ?_⟩; rintro _ ⟨x, hx, rfl⟩; have hxX : x ∈ 𝒳 := hx.1
    rw [mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_one,
      Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs, abs_le] at hxX
    rw [hobj_eq]; linarith [hxX.1]
  have hinf_plus : sInf (partitionObj hp htheta J ''
      affineRPFeasibleSet 𝒳 Dcell C D b htheta hp (4 / 5 + 1 / 4)) ≤ 0 :=
    (csInf_le hbdd_plus ⟨x_bad, hx_bad_in_plus, rfl⟩).trans_eq (by norm_num [hobj_eq, x_bad])
  have hinf_minus : (1 : ℝ) ≤ sInf (partitionObj hp htheta J ''
      affineRPFeasibleSet 𝒳 Dcell C D b htheta hp (4 / 5 - 1 / 4)) :=
    le_csInf (hRP_minus_ne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hRP_minus_lb x hx)
  refine ⟨𝒳, Dcell, C, D, b, htheta, hp, J, isCompact_closedBall 0 4, hhp_pos, hhp_sum, hmem,
    fun j ↦ ⟨htheta j, hmem j⟩, hbdd, hσC_pos, hJlip, hJ_nonneg, hne_tight, hsub_𝒳,
    fun S hS heq ↦ by
      have := hss_margin S hS; rw [heq, sub_self, abs_zero] at this; norm_num at this,
    hss_margin, ⟨0, h0_PP (4 / 5) (by norm_num)⟩,
    fun heq ↦ hx_bad_not_minus (heq ▸ hx_bad_in_plus), by linarith⟩

/-- **Counterexample 2 (Sign cancellation `‖τ - γ‖₂` in optimal-value continuity)**: on a
non-degenerate two-point distribution `P = 1/2 δ_{-1/2} + 1/2 δ_{1/2}` inside `D = [-1, 1]`
(`K = 1, Z = 1, n_x = 1`), with `𝒳 = [-3, 3]`, nonnegative `J(x, θ) = x 0 + (1/100) θ 0 + 4`
(`L_x = 1, L_θ = 1/100`), `C 0 = !![1; -1]`, `D 0 = !![1; 1]`, `b 0 = ![-2, -2]`, fixed cell
center `htheta _ 0 = 0`, `ε = 1 / 4`, `δ = 1 / 12` (`2 * δ < nonJumpMargin P.real ε`),
`β = 1 / 10`, `r = 1 / 100`, `N = 1000` (`HasSampleComplexity N 1 (1 / 12) (1 / 10)`), robust
feasibility, single-cell relaxation containment, nonempty `chanceFeasibleSet`, and almost-sure
nonemptiness and non-jump margin: `σ(C 0) = 1` and `τ = γ = ![1, 1]` (`‖τ - γ‖₂ = 0`), while
`chanceOptVal - partitionOptVal ≤ -1/2 < -c` on `P^N`-a.e. sample, so the un-repaired `‖τ - γ‖₂`
interval holds with probability `0 < 1 - 3 * β`. -/
theorem exists_counterexample_lemma6_sub_sign :
    ∃ (N : ℕ) (P : Measure (EuclideanSpace ℝ (Fin 1))) (_ : IsProbabilityMeasure P)
      (𝒳 : Set (EuclideanSpace ℝ (Fin 1))) (Θ D : Set (EuclideanSpace ℝ (Fin 1)))
      (Dcell : Fin 1 → Set (EuclideanSpace ℝ (Fin 1)))
      (J : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (C : Fin 1 → Matrix (Fin 2) (Fin 1) ℝ) (D_mat : Fin 1 → Matrix (Fin 2) (Fin 1) ℝ)
      (b : Fin 1 → Fin 2 → ℝ)
      (htheta : (Fin N → EuclideanSpace ℝ (Fin 1)) → Fin 1 → EuclideanSpace ℝ (Fin 1)),
      IsUncertaintyPartition P Θ D Dcell ∧
      IsCompact 𝒳 ∧ IsBounded D ∧ (∀ j, IsBounded (Dcell j)) ∧
      IsCostBiLipschitz 𝒳 D J 1 (1 / 100) ∧ (∀ x ∈ 𝒳, Measurable (J x)) ∧
      (∀ x ∈ 𝒳, ∀ θ ∈ D, 0 ≤ J x θ) ∧
      HasSampleComplexity N 1 (1 / 12) (1 / 10) ∧
      (1 / 100 : ℝ) ≤ Metric.diam 𝒳 ∧
      2 * (1 / 12 : ℝ) < nonJumpMargin (fun j ↦ P.real (Dcell j)) (1 / 4) ∧
      (∀ θs, ∀ j, htheta θs j ∈ Dcell j) ∧
      minSubmatrixSingularValue (C 0) = 1 ∧
      (∃ x₀ ∈ 𝒳, ∀ θ ∈ D, affineBranchVec C D_mat b 0 x₀ θ.ofLp ≤ 0) ∧
      (∀ θs : Fin N → EuclideanSpace ℝ (Fin 1), ∀ j : Fin 1,
        {x : EuclideanSpace ℝ (Fin 1) |
          C 0 *ᵥ x.ofLp + D_mat 0 *ᵥ (htheta θs j).ofLp + b 0 ≤
            affineRelaxation (piLpCellImage Dcell) D_mat
              (fun k ↦ (htheta θs k).ofLp) j 0} ⊆ 𝒳) ∧
      (chanceFeasibleSet P 𝒳
        (minConstraint (fun h ↦ maxConstraint (affinePiLpRowConstraint C D_mat b h)))
        (1 / 4)).Nonempty ∧
      (∀ᵐ θs ∂Measure.pi (fun _ : Fin N ↦ P),
        (1 / 12 : ℝ) < nonJumpMargin (empiricalCellProb Dcell θs) (1 / 4) ∧
        (partitionFeasibleSet 𝒳 Dcell (empiricalCellProb Dcell θs)
          (fun h ↦ maxConstraint (affinePiLpRowConstraint C D_mat b h))
          (1 / 4 - 1 / 12)).Nonempty ∧
        (∀ J_k ∈ activeCellSubsets (empiricalCellProb Dcell θs) (1 / 4),
          (polytopeTightSet (singleModeStackedMatrix (C 0) J_k)
            (fun p ↦ -(D_mat 0 *ᵥ (htheta θs p.1.1).ofLp) p.2 - b 0 p.2)
            (fun p ↦ affineTightening (piLpCellImage Dcell) D_mat
              (fun k ↦ (htheta θs k).ofLp) p.1.1 0 p.2)).Nonempty ∧
          polytopeRelaxSet (singleModeStackedMatrix (C 0) J_k)
            (fun p ↦ -(D_mat 0 *ᵥ (htheta θs p.1.1).ofLp) p.2 - b 0 p.2)
            (fun p ↦ affineRelaxation (piLpCellImage Dcell) D_mat
              (fun k ↦ (htheta θs k).ofLp) p.1.1 0 p.2) ⊆ 𝒳)) ∧
      (∀ θs, ‖WithLp.toLp 2 (affineTightening (piLpCellImage Dcell) D_mat
          (fun j ↦ (htheta θs j).ofLp) 0 0 -
        affineRelaxation (piLpCellImage Dcell) D_mat (fun j ↦ (htheta θs j).ofLp) 0 0)‖ /
        minSubmatrixSingularValue (C 0) = 0) ∧
      (Measure.pi (fun _ : Fin N ↦ P)).real
        {θs |
          let hp := empiricalCellProb Dcell θs
          let htheta_raw : Fin 1 → Fin 1 → ℝ := fun j ↦ (htheta θs j).ofLp
          let rawΔ := ‖WithLp.toLp 2 (affineTightening (piLpCellImage Dcell) D_mat htheta_raw 0 0 -
            affineRelaxation (piLpCellImage Dcell) D_mat htheta_raw 0 0)‖ /
            minSubmatrixSingularValue (C 0)
          let c := totalPerformanceError Dcell 1 (1 / 100) (Metric.diam D) 1 (1 / 10)
            (Metric.diam 𝒳) (1 / 100) (htheta θs) θs
          chanceOptVal P 𝒳 J
              (minConstraint (fun h ↦ maxConstraint (affinePiLpRowConstraint C D_mat b h)))
              (1 / 4) -
            partitionOptVal 𝒳 Dcell hp (htheta θs) J
              (fun h ↦ maxConstraint (affinePiLpRowConstraint C D_mat b h)) (1 / 4 - 1 / 12) ∈
            Set.Icc (-1 * rawΔ - c) c} < 1 - 3 * (1 / 10 : ℝ) := by
  let p₀ : EuclideanSpace ℝ (Fin 1) := !₂[-1 / 2]
  let p₁ : EuclideanSpace ℝ (Fin 1) := !₂[1 / 2]
  let P : Measure (EuclideanSpace ℝ (Fin 1)) :=
    ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac p₀ + ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac p₁
  have hP_prob : IsProbabilityMeasure P := ⟨by
    simp only [P, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩
  let _ : IsProbabilityMeasure P := hP_prob
  let Θ : Set (EuclideanSpace ℝ (Fin 1)) := {p₀, p₁}
  let D : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  let Dcell : Fin 1 → Set (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ D
  have hball_iff (r : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
      x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) r ↔ -r ≤ x 0 ∧ x 0 ≤ r := by
    simp only [mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_one,
      Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs, abs_le]
  have hpart : IsUncertaintyPartition P Θ D Dcell := ⟨
    by rintro θ (rfl | rfl) <;> exact (hball_iff 1 _).mpr (by simp [p₀, p₁]; norm_num),
    by simp [P, Θ], fun _ ↦ ⟨0, (hball_iff 1 0).mpr (by simp)⟩,
    fun _ ↦ isClosed_closedBall.measurableSet,
    fun i j hij ↦ (hij (Subsingleton.elim i j)).elim, by ext θ; simp [Dcell]⟩
  let 𝒳 : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 3
  let J : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun x θ ↦ x 0 + (1 / 100) * θ 0 + 4
  have hJlip : IsCostBiLipschitz 𝒳 D J 1 (1 / 100) := ⟨one_pos, by norm_num,
    fun x _ θ₁ _ θ₂ _ ↦ by
      rw [show J x θ₁ - J x θ₂ = (1 / 100 : ℝ) * (θ₁ 0 - θ₂ 0) by simp [J]; ring, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 100)]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one, PiLp.sub_apply, Real.norm_eq_abs,
        sq_abs, Real.sqrt_sq_eq_abs],
    fun θ _ x₁ _ x₂ _ ↦ by
      rw [show J x₁ θ - J x₂ θ = x₁ 0 - x₂ 0 by simp [J], one_mul, EuclideanSpace.norm_eq,
        Fin.sum_univ_one, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]⟩
  have hJmeas : ∀ x ∈ 𝒳, Measurable (J x) := fun x _ ↦
    (measurable_const.add (measurable_const.mul (EuclideanSpace.proj 0).continuous.measurable)).add
      measurable_const
  have hJ_nonneg : ∀ x ∈ 𝒳, ∀ θ ∈ D, 0 ≤ J x θ := by
    intro x hx θ hθ
    rw [hball_iff] at hx hθ
    simp only [J]; linarith [hx.1, hθ.1]
  let C : Fin 1 → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ Matrix.of fun l _ ↦ if l = 0 then 1 else -1
  let D_mat : Fin 1 → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ 1
  let b : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ -2
  let N : ℕ := 1000
  have hsample : HasSampleComplexity N 1 (1 / 12) (1 / 10) := by
    refine HasSampleComplexity.of_bound (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ?_
    have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have hlog10 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / (1 / 10 : ℝ))
    have hN : (N : ℝ) = 1000 := by norm_num [N]
    rw [hN]; norm_num at hlog2 hlog10 ⊢; linarith
  let htheta : (Fin N → EuclideanSpace ℝ (Fin 1)) → Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  have hdiam_D_le : Metric.diam D ≤ 2 :=
    Metric.diam_le_of_forall_dist_le (by norm_num) fun u hu v hv ↦ by
      linarith [dist_triangle u 0 v, mem_closedBall.mp hu, (dist_comm 0 v ▸ mem_closedBall.mp hv)]
  have hdiam_X_le : Metric.diam 𝒳 ≤ 6 :=
    Metric.diam_le_of_forall_dist_le (by norm_num) fun u hu v hv ↦ by
      linarith [dist_triangle u 0 v, mem_closedBall.mp hu, (dist_comm 0 v ▸ mem_closedBall.mp hv)]
  have hdiam_X_ge : (1 / 100 : ℝ) ≤ Metric.diam 𝒳 := by
    have hdist : dist (!₂[(1 : ℝ)] : EuclideanSpace ℝ (Fin 1)) 0 = 1 := by
      simp [dist_zero_right, EuclideanSpace.norm_eq]
    have h1 : (1 : ℝ) ≤ Metric.diam 𝒳 := hdist ▸ Metric.dist_le_diam_of_mem isBounded_closedBall
      ((hball_iff 3 !₂[1]).mpr (by simp; norm_num)) ((hball_iff 3 0).mpr (by simp))
    linarith
  have hP_cell0 : P.real (Dcell 0) = 1 := by
    simpa [Dcell] using hpart.measureReal_overapprox
  have hmargin_P : 2 * (1 / 12 : ℝ) < nonJumpMargin (fun j ↦ P.real (Dcell j)) (1 / 4) := by
    rw [lt_nonJumpMargin_iff]; intro S
    rcases Finset.eq_empty_or_nonempty S with rfl | hSne
    · simp; norm_num
    · have hSuniv : S = Finset.univ := by
        ext j; simp only [Finset.mem_univ, iff_true]
        obtain ⟨j₀, hj₀⟩ := hSne; rwa [Subsingleton.elim j j₀]
      rw [hSuniv, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hP_cell0]
      norm_num
  have hσC : minSubmatrixSingularValue (C 0) = 1 := by
    rw [show C 0 = Matrix.of fun (l : Fin 2) (_ : Fin 1) ↦ if l = 0 then (1 : ℝ) else -1 from rfl,
      minSubmatrixSingularValue_pmOne]
  have hrob : ∃ x₀ ∈ 𝒳, ∀ θ ∈ D, affineBranchVec C D_mat b 0 x₀ θ.ofLp ≤ 0 := by
    refine ⟨0, (hball_iff 3 0).mpr (by norm_num), fun θ hθ l ↦ ?_⟩
    have hθD := (hball_iff 1 θ).mp hθ
    rw [affineBranchVec_apply]
    fin_cases l <;> simp [C, D_mat, b, Matrix.mulVec, dotProduct] <;> linarith [hθD.1, hθD.2]
  have himg_Dcell : piLpCellImage Dcell 0 = {θ : Fin 1 → ℝ | -1 ≤ θ 0 ∧ θ 0 ≤ 1} := by
    ext θ; simp only [piLpCellImage_def, mem_image, Dcell, D, hball_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨u, hu, heq⟩ ↦ heq ▸ hu, fun h ↦ ⟨WithLp.toLp 2 θ, h, rfl⟩⟩
  have hτ_eq (θs : Fin N → EuclideanSpace ℝ (Fin 1)) :
      affineTightening (piLpCellImage Dcell) D_mat (fun j ↦ (htheta θs j).ofLp) 0 0 =
        fun _ ↦ 1 := by
    ext l; rw [affineTightening_def, himg_Dcell]
    have hD_eval (θ : Fin 1 → ℝ) : (D_mat 0 *ᵥ (θ - (0 : EuclideanSpace ℝ (Fin 1)).ofLp)) l =
        θ 0 := by fin_cases l <;> simp [D_mat, Matrix.mulVec, dotProduct]
    have himg : ((fun θ : Fin 1 → ℝ ↦ (D_mat 0 *ᵥ (θ - (htheta θs 0).ofLp)) l) ''
        {θ : Fin 1 → ℝ | -1 ≤ θ 0 ∧ θ 0 ≤ 1}) = Set.Icc (-1) 1 := by
      ext v; simp only [mem_image, Set.mem_ofPred_eq, Set.mem_Icc, htheta, hD_eval]
      exact ⟨fun ⟨θ, hθ, hv⟩ ↦ hv ▸ hθ, fun hv ↦ ⟨fun _ ↦ v, hv, rfl⟩⟩
    rw [himg, csSup_Icc (by norm_num : (-1 : ℝ) ≤ 1)]
  have hγ_eq (θs : Fin N → EuclideanSpace ℝ (Fin 1)) :
      affineRelaxation (piLpCellImage Dcell) D_mat (fun j ↦ (htheta θs j).ofLp) 0 0 =
        fun _ ↦ 1 := by
    ext l; rw [affineRelaxation_def, himg_Dcell]
    have hD_eval (θ : Fin 1 → ℝ) : (D_mat 0 *ᵥ ((0 : EuclideanSpace ℝ (Fin 1)).ofLp - θ)) l =
        -θ 0 := by fin_cases l <;> simp [D_mat, Matrix.mulVec, dotProduct]
    have himg : ((fun θ : Fin 1 → ℝ ↦ (D_mat 0 *ᵥ ((htheta θs 0).ofLp - θ)) l) ''
        {θ : Fin 1 → ℝ | -1 ≤ θ 0 ∧ θ 0 ≤ 1}) = Set.Icc (-1) 1 := by
      ext v; simp only [mem_image, Set.mem_ofPred_eq, Set.mem_Icc, htheta, hD_eval]
      exact ⟨fun ⟨θ, hθ, hv⟩ ↦ ⟨by linarith [hθ.2], by linarith [hθ.1]⟩,
        fun hv ↦ ⟨fun _ ↦ -v, ⟨by linarith [hv.2], by linarith [hv.1]⟩, neg_neg v⟩⟩
    rw [himg, csSup_Icc (by norm_num : (-1 : ℝ) ≤ 1)]
  have hcell_relax_sub : ∀ θs : Fin N → EuclideanSpace ℝ (Fin 1), ∀ j : Fin 1,
      {x : EuclideanSpace ℝ (Fin 1) |
        C 0 *ᵥ x.ofLp + D_mat 0 *ᵥ (htheta θs j).ofLp + b 0 ≤
          affineRelaxation (piLpCellImage Dcell) D_mat
            (fun k ↦ (htheta θs k).ofLp) j 0} ⊆ 𝒳 := by
    intro θs j x hx
    rw [Subsingleton.elim j 0, hγ_eq θs] at hx
    have hx0 := hx 0; have hx1 := hx 1
    simp only [C, D_mat, b, htheta, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      Matrix.of_apply, ↓reduceIte, one_ne_zero, WithLp.ofLp_zero, Pi.zero_apply,
      Pi.add_apply, mul_zero, add_zero] at hx0 hx1
    exact (hball_iff 3 x).mpr ⟨by linarith, by linarith⟩
  have hraw_zero (θs : Fin N → EuclideanSpace ℝ (Fin 1)) :
      ‖WithLp.toLp 2 (affineTightening (piLpCellImage Dcell) D_mat
          (fun j ↦ (htheta θs j).ofLp) 0 0 -
        affineRelaxation (piLpCellImage Dcell) D_mat (fun j ↦ (htheta θs j).ofLp) 0 0)‖ /
        minSubmatrixSingularValue (C 0) = 0 := by
    rw [hτ_eq θs, hγ_eq θs, sub_self, hσC, div_one]; simp
  have hE_cost (x : EuclideanSpace ℝ (Fin 1)) : chanceExpectedCost P J x = x 0 + 4 := by
    rw [chanceExpectedCost_def]
    have hint : ∀ y : EuclideanSpace ℝ (Fin 1), Integrable (J x) (Measure.dirac y) :=
      fun _ ↦ integrable_dirac (by simp)
    rw [show P = ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac p₀ +
        ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac p₁ from rfl,
      integral_add_measure ((hint p₀).smul_measure ENNReal.ofReal_ne_top)
        ((hint p₁).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2), J, p₀, p₁]
    norm_num; ring
  let x_cp : EuclideanSpace ℝ (Fin 1) := !₂[-3 / 2]
  have hsat_cp (θ : EuclideanSpace ℝ (Fin 1)) (hθ : θ ∈ Θ) :
      minConstraint (fun h ↦ maxConstraint (affinePiLpRowConstraint C D_mat b h)) x_cp θ ≤ 0 := by
    rw [minConstraint_maxConstraint_le_zero_iff]; refine ⟨0, fun l ↦ ?_⟩
    rw [affinePiLpRowConstraint_apply, affineBranchVec_apply]
    rcases hθ with rfl | rfl <;> fin_cases l <;>
      simp [C, D_mat, b, x_cp, p₀, p₁, Matrix.mulVec, dotProduct] <;> norm_num
  have hx_cp_feas : x_cp ∈ chanceFeasibleSet P 𝒳
      (minConstraint (fun h ↦ maxConstraint (affinePiLpRowConstraint C D_mat b h))) (1 / 4) := by
    refine ⟨(hball_iff 3 x_cp).mpr (by simp [x_cp]; norm_num), ?_⟩
    have hsub_meas : Θ ⊆ {θ | minConstraint
        (fun h ↦ maxConstraint (affinePiLpRowConstraint C D_mat b h)) x_cp θ ≤ 0} := hsat_cp
    have hmeas_ge := measureReal_mono hsub_meas (μ := P)
    rw [hpart.measureReal_support] at hmeas_ge
    linarith
  have hCP_le : chanceOptVal P 𝒳 J
      (minConstraint (fun h ↦ maxConstraint (affinePiLpRowConstraint C D_mat b h))) (1 / 4) ≤
        5 / 2 := by
    rw [chanceOptVal_def]
    have hbdd_CP := hJlip.bddBelow_chanceExpectedCost P isBounded_closedBall isBounded_closedBall
      hpart.measure_compl_overapprox (chanceFeasibleSet_subset P 𝒳
        (minConstraint (fun h ↦ maxConstraint (affinePiLpRowConstraint C D_mat b h))) (1 / 4))
    exact (csInf_le hbdd_CP ⟨x_cp, hx_cp_feas, rfl⟩).trans_eq
      (by rw [hE_cost]; simp [x_cp]; norm_num)
  have hhp0 (θs : Fin N → EuclideanSpace ℝ (Fin 1)) (hθsD : ∀ i, θs i ∈ D) :
      empiricalCellProb Dcell θs 0 = 1 := by
    rw [empiricalCellProb_def, show sampleCellIndices Dcell θs 0 = Finset.univ by
      ext i; simp [mem_sampleCellIndices_iff, Dcell, hθsD i], Finset.card_fin,
      inv_mul_cancel₀ (by norm_num [N])]
  have hset_eq (θs : Fin N → EuclideanSpace ℝ (Fin 1)) (hθsD : ∀ i, θs i ∈ D) :
      partitionFeasibleSet 𝒳 Dcell (empiricalCellProb Dcell θs)
        (fun h ↦ maxConstraint (affinePiLpRowConstraint C D_mat b h)) (1 / 4 - 1 / 12) =
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    classical
    rw [partitionFeasibleSet_affinePiLp_eq 𝒳 C D_mat b (htheta θs) _ _
      hpart.cell_nonempty (fun _ ↦ isBounded_closedBall)]
    ext x; rw [mem_affinePPFeasibleSet_iff, hball_iff 1, hball_iff 3]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hhp0 θs hθsD,
      Fin.exists_fin_one, hτ_eq θs]
    have hcond : (C 0 *ᵥ x.ofLp + D_mat 0 *ᵥ (htheta θs 0).ofLp + b 0 ≤ -(fun _ ↦ (1 : ℝ))) ↔
        -1 ≤ x 0 ∧ x 0 ≤ 1 := by
      rw [Pi.le_def, Fin.forall_fin_two]
      simp only [Pi.add_apply, Pi.neg_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
        htheta, C, D_mat, b, Matrix.of_apply, ↓reduceIte, one_ne_zero, WithLp.ofLp_zero,
        Pi.zero_apply]
      exact ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩,
        fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩⟩
    have hite : (if C 0 *ᵥ x.ofLp + D_mat 0 *ᵥ (htheta θs 0).ofLp + b 0 ≤ -(fun _ ↦ (1 : ℝ))
        then (1 : ℝ) else 0) = if -1 ≤ x 0 ∧ x 0 ≤ 1 then 1 else 0 :=
      if_congr hcond rfl rfl
    rw [hite]
    by_cases hx : -1 ≤ x 0 ∧ x 0 ≤ 1
    · rw [ite_eq_left hx]
      exact ⟨fun _ ↦ hx, fun _ ↦ ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, by norm_num⟩⟩
    · rw [ite_eq_right hx]
      exact ⟨fun h ↦ absurd h.2 (by norm_num), fun h ↦ absurd h hx⟩
  have hPP_ge (θs : Fin N → EuclideanSpace ℝ (Fin 1)) (hθsD : ∀ i, θs i ∈ D) :
      (3 : ℝ) ≤ partitionOptVal 𝒳 Dcell (empiricalCellProb Dcell θs) (htheta θs) J
        (fun h ↦ maxConstraint (affinePiLpRowConstraint C D_mat b h)) (1 / 4 - 1 / 12) := by
    rw [partitionOptVal_def, hset_eq θs hθsD]
    refine le_csInf ((nonempty_closedBall.mpr zero_le_one).image _) ?_
    rintro _ ⟨x, hx, rfl⟩; rw [hball_iff 1] at hx
    simp only [partitionObj_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      hhp0 θs hθsD, one_mul, J, htheta, WithLp.ofLp_zero, Pi.zero_apply, mul_zero, add_zero]
    linarith [hx.1]
  have hc_lt (θs : Fin N → EuclideanSpace ℝ (Fin 1)) (hθsD : ∀ i, θs i ∈ D) :
      totalPerformanceError Dcell 1 (1 / 100) (Metric.diam D) 1 (1 / 10)
        (Metric.diam 𝒳) (1 / 100) (htheta θs) θs < 1 / 2 := by
    rw [totalPerformanceError_def, samplingErrorBound_def, discretizationErrorBound_def,
      partitionErrorBound_def]
    have hc₁_lt : Real.sqrt (((1 / 100 : ℝ) ^ 2 * Metric.diam D ^ 2 / (2 * (N : ℝ))) *
        (Real.log (1 / (1 / 10 : ℝ)) + (1 : ℕ) * Real.log (3 * Metric.diam 𝒳 / (1 / 100)))) ≤
        1 / 10 := by
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      have hD_sq : Metric.diam D ^ 2 ≤ 4 := by have := Metric.diam_nonneg (s := D); nlinarith
      have hlog10 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / (1 / 10 : ℝ))
      have hlogX := Real.log_le_sub_one_of_pos
        (by linarith : (0 : ℝ) < 3 * Metric.diam 𝒳 / (1 / 100))
      have hN_eq : (N : ℝ) = 1000 := by norm_num [N]
      rw [hN_eq]; push_cast
      have hfac_nonneg : 0 ≤ (1 / 100 : ℝ) ^ 2 * Metric.diam D ^ 2 / (2 * 1000) := by positivity
      have hsum_le : Real.log (1 / (1 / 10 : ℝ)) + 1 * Real.log (3 * Metric.diam 𝒳 / (1 / 100)) ≤
          1809 := by linarith
      have hfac_le : (1 / 100 : ℝ) ^ 2 * Metric.diam D ^ 2 / (2 * 1000) ≤
          (1 / 100 : ℝ) ^ 2 * 4 / (2 * 1000) := by linarith
      nlinarith
    have hc₃_le : (N : ℝ)⁻¹ * ∑ j : Fin 1, ∑ i ∈ sampleCellIndices Dcell θs j,
        (1 / 100 : ℝ) * dist (htheta θs j) (θs i) ≤ 1 / 100 := by
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      have hsum_le : ∑ i ∈ sampleCellIndices Dcell θs 0,
          (1 / 100 : ℝ) * dist (htheta θs 0) (θs i) ≤ ∑ _i : Fin N, (1 / 100 : ℝ) :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ ↦ mul_nonneg (by norm_num) dist_nonneg)).trans
          (Finset.sum_le_sum fun i _ ↦ by
            have hd : dist (htheta θs 0) (θs i) ≤ 1 := by
              rw [dist_comm]; exact mem_closedBall.mp (hθsD i)
            linarith)
      calc (N : ℝ)⁻¹ * ∑ i ∈ sampleCellIndices Dcell θs 0,
            (1 / 100 : ℝ) * dist (htheta θs 0) (θs i)
          ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, (1 / 100 : ℝ) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = 1 / 100 := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ (by norm_num [N]), one_mul]
    linarith
  have hnull : Measure.pi (fun _ : Fin N ↦ P)
      {θs : Fin N → EuclideanSpace ℝ (Fin 1) | ∀ i : Fin N, θs i ∈ D}ᶜ = 0 := by
    refine measure_mono_null (fun θs hθs ↦ ?_) (measure_iUnion_null fun i : Fin N ↦ by
      rw [(MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ P) i).measure_preimage
        hpart.measurableSet_overapprox.compl.nullMeasurableSet]
      exact hpart.measure_compl_overapprox)
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hθs
    obtain ⟨i, hi⟩ := hθs; exact Set.mem_iUnion.mpr ⟨i, hi⟩
  have hae_good : ∀ᵐ θs ∂Measure.pi (fun _ : Fin N ↦ P),
      (1 / 12 : ℝ) < nonJumpMargin (empiricalCellProb Dcell θs) (1 / 4) ∧
      (partitionFeasibleSet 𝒳 Dcell (empiricalCellProb Dcell θs)
        (fun h ↦ maxConstraint (affinePiLpRowConstraint C D_mat b h))
        (1 / 4 - 1 / 12)).Nonempty ∧
      (∀ J_k ∈ activeCellSubsets (empiricalCellProb Dcell θs) (1 / 4),
        (polytopeTightSet (singleModeStackedMatrix (C 0) J_k)
          (fun p ↦ -(D_mat 0 *ᵥ (htheta θs p.1.1).ofLp) p.2 - b 0 p.2)
          (fun p ↦ affineTightening (piLpCellImage Dcell) D_mat
            (fun k ↦ (htheta θs k).ofLp) p.1.1 0 p.2)).Nonempty ∧
        polytopeRelaxSet (singleModeStackedMatrix (C 0) J_k)
          (fun p ↦ -(D_mat 0 *ᵥ (htheta θs p.1.1).ofLp) p.2 - b 0 p.2)
          (fun p ↦ affineRelaxation (piLpCellImage Dcell) D_mat
            (fun k ↦ (htheta θs k).ofLp) p.1.1 0 p.2) ⊆ 𝒳) := by
    filter_upwards [ae_iff.mpr hnull] with θs hθsD
    refine ⟨?_, ?_, ?_⟩
    · rw [lt_nonJumpMargin_iff]; intro S
      rcases Finset.eq_empty_or_nonempty S with rfl | hSne
      · simp; norm_num
      · have hSuniv : S = Finset.univ := by
          ext j; simp only [Finset.mem_univ, iff_true]
          obtain ⟨j₀, hj₀⟩ := hSne; rwa [Subsingleton.elim j j₀]
        rw [hSuniv, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hhp0 θs hθsD]
        norm_num
    · rw [hset_eq θs hθsD]; exact nonempty_closedBall.mpr zero_le_one
    · intro J_k hJ_k
      have hJ_sum := mem_activeCellSubsets_iff.mp hJ_k
      have hJ_ne : J_k.Nonempty := by
        by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
        rw [hempty, Finset.sum_empty] at hJ_sum; norm_num at hJ_sum
      refine ⟨⟨0, fun ⟨j, l⟩ ↦ ?_⟩, ?_⟩
      · have hm : (singleModeStackedMatrix (C 0) J_k *ᵥ
            (0 : EuclideanSpace ℝ (Fin 1)).ofLp) (j, l) = 0 := by
          rw [WithLp.ofLp_zero, Matrix.mulVec_zero, Pi.zero_apply]
        rw [hm]; simp only [Pi.sub_apply]
        rw [Subsingleton.elim j.1 0, hτ_eq θs]
        simp [D_mat, htheta, b, Matrix.mulVec, dotProduct]
      · obtain ⟨j₀, hj₀⟩ := hJ_ne
        intro x hx
        refine hcell_relax_sub θs j₀ fun l ↦ ?_
        have hxl := hx (⟨j₀, hj₀⟩, l)
        have hm : (singleModeStackedMatrix (C 0) J_k *ᵥ x.ofLp) (⟨j₀, hj₀⟩, l) =
            (C 0 *ᵥ x.ofLp) l := rfl
        simp only [hm, Pi.add_apply] at hxl ⊢; linarith
  have hprob_zero : (Measure.pi (fun _ : Fin N ↦ P)).real
      {θs |
        let hp := empiricalCellProb Dcell θs
        let htheta_raw : Fin 1 → Fin 1 → ℝ := fun j ↦ (htheta θs j).ofLp
        let rawΔ := ‖WithLp.toLp 2 (affineTightening (piLpCellImage Dcell) D_mat htheta_raw 0 0 -
          affineRelaxation (piLpCellImage Dcell) D_mat htheta_raw 0 0)‖ /
          minSubmatrixSingularValue (C 0)
        let c := totalPerformanceError Dcell 1 (1 / 100) (Metric.diam D) 1 (1 / 10)
          (Metric.diam 𝒳) (1 / 100) (htheta θs) θs
        chanceOptVal P 𝒳 J
            (minConstraint (fun h ↦ maxConstraint (affinePiLpRowConstraint C D_mat b h))) (1 / 4) -
          partitionOptVal 𝒳 Dcell hp (htheta θs) J
            (fun h ↦ maxConstraint (affinePiLpRowConstraint C D_mat b h)) (1 / 4 - 1 / 12) ∈
          Set.Icc (-1 * rawΔ - c) c} = 0 := by
    rw [Measure.real, measure_mono_null
      (t := {θs : Fin N → EuclideanSpace ℝ (Fin 1) | ∀ i : Fin N, θs i ∈ D}ᶜ)
      (fun θs hmem hθsD ↦ ?_) hnull, ENNReal.toReal_zero]
    have hlow := hmem.1; rw [hraw_zero θs] at hlow
    linarith [hc_lt θs hθsD, hPP_ge θs hθsD]
  refine ⟨N, P, hP_prob, 𝒳, Θ, D, Dcell, J, C, D_mat, b, htheta, hpart,
    isCompact_closedBall 0 3, isBounded_closedBall, fun _ ↦ isBounded_closedBall, hJlip, hJmeas,
    hJ_nonneg, hsample, hdiam_X_ge, hmargin_P, fun _ _ ↦ (hball_iff 1 0).mpr (by simp), hσC,
    hrob, hcell_relax_sub, ⟨x_cp, hx_cp_feas⟩, hae_good, hraw_zero, ?_⟩
  rw [hprob_zero]; norm_num

/-- **Joint intended-domain 2D Euclidean benchmark witness** (`n_x = 2, n_θ = 2, K = 2, Z = 1,
n_c = 4`): simultaneously satisfies all hypotheses of
`probabilistic_optimality_continuity_affine_singleMode_aPriori` with two-point probability measure
`P = 1/2 δ_{(-1/2, 0)} + 1/2 δ_{(1/2, 0)}` inside `Θ ⊊ D = closedBall 0 1`, convex cells `Dcell`,
sample centroids `sampleCellMean`, bi-Lipschitz cost `J x θ = ‖x - θ‖`, box constraint matrix
`C 0 = !![1, 0; -1, 0; 0, 1; 0, -1]` with `0 < minSubmatrixSingularValue (C 0)`, robust feasibility
in `𝒳`, single-cell relaxed polyhedra contained in `𝒳`, nonempty `chanceFeasibleSet`, `ε = 1 / 4`,
`δ = 1 / 12` (so `2 * δ = 1 / 6 < 1 / 4 = nonJumpMargin`), `β = 1 / 10` (`1 - 3 * β = 7 / 10 > 0`),
explicit `HasSampleComplexity`, and probability at least `7 / 10` of simultaneous nonemptiness of
`partitionFeasibleSet` and `multiRelaxedFeasibleSet` together with the continuity interval. -/
theorem exists_euclidean_optimality_continuity_witness :
    ∃ (N : ℕ) (P : Measure (EuclideanSpace ℝ (Fin 2))) (_ : IsProbabilityMeasure P)
      (𝒳 : Set (EuclideanSpace ℝ (Fin 2))) (Θ D : Set (EuclideanSpace ℝ (Fin 2)))
      (Dcell : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)))
      (defaultRep : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (J : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
      (C : Fin 1 → Matrix (Fin 4) (Fin 2) ℝ) (D_mat : Fin 1 → Matrix (Fin 4) (Fin 2) ℝ)
      (b : Fin 1 → Fin 4 → ℝ) (r : ℝ),
      IsUncertaintyPartition P Θ D Dcell ∧
      IsCompact 𝒳 ∧ IsBounded D ∧ (∀ j, IsBounded (Dcell j)) ∧
      IsCostBiLipschitz 𝒳 D J 1 1 ∧ (∀ x ∈ 𝒳, Measurable (J x)) ∧
      HasSampleComplexity N 2 (1 / 12) (1 / 10) ∧ 0 < r ∧ r ≤ Metric.diam 𝒳 ∧
      2 * (1 / 12 : ℝ) < nonJumpMargin (fun j ↦ P.real (Dcell j)) (1 / 4) ∧
      (∀ θs : Fin N → EuclideanSpace ℝ (Fin 2),
        ∀ j : Fin 2, sampleCellMean Dcell θs defaultRep j ∈ Dcell j) ∧
      0 < minSubmatrixSingularValue (C 0) ∧
      (∃ x₀ ∈ 𝒳, ∀ θ ∈ D, affineBranchVec C D_mat b 0 x₀ θ.ofLp ≤ 0) ∧
      (∀ θs : Fin N → EuclideanSpace ℝ (Fin 2), ∀ j : Fin 2,
        {x : EuclideanSpace ℝ (Fin 2) |
          C 0 *ᵥ x.ofLp + D_mat 0 *ᵥ (sampleCellMean Dcell θs defaultRep j).ofLp + b 0 ≤
            affineRelaxation (piLpCellImage Dcell) D_mat
              (fun k ↦ (sampleCellMean Dcell θs defaultRep k).ofLp) j 0} ⊆ 𝒳) ∧
      (chanceFeasibleSet P 𝒳
        (minConstraint (fun h ↦ maxConstraint (affinePiLpRowConstraint C D_mat b h)))
        (1 / 4)).Nonempty ∧
      (7 / 10 : ℝ) ≤ (Measure.pi (fun _ : Fin N ↦ P)).real
        {θs |
          let hp := empiricalCellProb Dcell θs
          let htheta := sampleCellMean Dcell θs defaultRep
          let htheta_raw : Fin 2 → Fin 2 → ℝ := fun j ↦ (htheta j).ofLp
          let Dcell_raw := piLpCellImage Dcell
          let Δ := Real.sqrt ((min 2 2 : ℕ) : ℝ) *
            Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 2 ↦
              ‖WithLp.toLp 2 (affineRelaxation Dcell_raw D_mat htheta_raw j 0 +
                affineTightening Dcell_raw D_mat htheta_raw j 0)‖) /
            minSubmatrixSingularValue (C 0)
          let c := totalPerformanceError Dcell 1 1 (Metric.diam D) 2 (1 / 10)
            (Metric.diam 𝒳) r htheta θs
          (partitionFeasibleSet 𝒳 Dcell hp
            (fun h ↦ maxConstraint (affinePiLpRowConstraint C D_mat b h))
            (1 / 4 - 1 / 12)).Nonempty ∧
          (multiRelaxedFeasibleSet 𝒳 htheta hp (affinePiLpRowConstraint C D_mat b)
            (affinePiLpRelaxation Dcell D_mat htheta) (1 / 4 + 1 / 12)).Nonempty ∧
          chanceOptVal P 𝒳 J
              (minConstraint (fun h ↦ maxConstraint (affinePiLpRowConstraint C D_mat b h)))
              (1 / 4) -
            partitionOptVal 𝒳 Dcell hp htheta J
              (fun h ↦ maxConstraint (affinePiLpRowConstraint C D_mat b h)) (1 / 4 - 1 / 12) ∈
            Set.Icc (-1 * Δ - c) c} := by
  let p₀ : EuclideanSpace ℝ (Fin 2) := !₂[(-1 / 2 : ℝ), 0]
  let p₁ : EuclideanSpace ℝ (Fin 2) := !₂[(1 / 2 : ℝ), 0]
  let P : Measure (EuclideanSpace ℝ (Fin 2)) :=
    ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac p₀ + ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac p₁
  have hP_prob : IsProbabilityMeasure P := ⟨by
    simp only [P, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩
  let _ : IsProbabilityMeasure P := hP_prob
  let Θ : Set (EuclideanSpace ℝ (Fin 2)) := {p₀, p₁}
  let D : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  let Dcell : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) :=
    ![D ∩ {θ | θ 0 ≤ 0}, D ∩ {θ | 0 ≤ θ 0}]
  let defaultRep : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![p₀, p₁]
  have hp₀_D : p₀ ∈ D := by
    simp only [D, mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_one.mpr ?_; simp [Fin.sum_univ_two, p₀]; norm_num
  have hp₁_D : p₁ ∈ D := by
    simp only [D, mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_one.mpr ?_; simp [Fin.sum_univ_two, p₁]; norm_num
  have hp₀_cell : p₀ ∈ Dcell 0 := ⟨hp₀_D, by simp [p₀]; norm_num⟩
  have hp₁_cell : p₁ ∈ Dcell 1 := ⟨hp₁_D, by simp [p₁]⟩
  have hp₀_not1 : p₀ ∉ Dcell 1 := by simp [Dcell, p₀]; norm_num
  have hp₁_not0 : p₁ ∉ Dcell 0 := by simp [Dcell, p₁]
  have hpart : IsUncertaintyPartition P Θ D Dcell := ⟨
    by rintro θ (rfl | rfl) <;> [exact hp₀_D; exact hp₁_D],
    by simp [P, Θ],
    fun j ↦ by fin_cases j <;> [exact ⟨p₀, hp₀_cell⟩; exact ⟨p₁, hp₁_cell⟩],
    fun j ↦ by
      fin_cases j
      · exact isClosed_closedBall.measurableSet.inter
          ((EuclideanSpace.proj 0).continuous.measurable measurableSet_Iic)
      · exact isClosed_closedBall.measurableSet.inter
          ((EuclideanSpace.proj 0).continuous.measurable measurableSet_Ici),
    fun i j hij ↦ by
      have hov : p₀ ∉ Dcell 0 ∩ Dcell 1 ∧ p₁ ∉ Dcell 0 ∩ Dcell 1 :=
        ⟨fun h ↦ hp₀_not1 h.2, fun h ↦ hp₁_not0 h.1⟩
      fin_cases i <;> fin_cases j <;> simp_all [P, Set.inter_comm],
    by ext θ; simp only [mem_iUnion, Fin.exists_fin_two, Dcell, Matrix.cons_val_zero,
         Matrix.cons_val_one, mem_inter_iff, Set.mem_ofPred_eq]
       exact ⟨fun h ↦ h.elim And.left And.left,
         fun hD ↦ (le_total (θ 0) 0).imp (fun h0 ↦ ⟨hD, h0⟩) (fun h0 ↦ ⟨hD, h0⟩)⟩⟩
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  have hP_cell (j : Fin 2) : P.real (Dcell j) = 1 / 2 := by
    rw [Measure.real]; rcases hfin2 j with rfl | rfl
    · simp only [P, add_apply, smul_apply, Measure.dirac_apply' _ (hpart.cell_measurable 0),
        Set.indicator_of_mem hp₀_cell, Set.indicator_of_notMem hp₁_not0, Pi.one_apply, smul_eq_mul,
        mul_one, mul_zero, add_zero, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    · simp only [P, add_apply, smul_apply, Measure.dirac_apply' _ (hpart.cell_measurable 1),
        Set.indicator_of_notMem hp₀_not1, Set.indicator_of_mem hp₁_cell, Pi.one_apply, smul_eq_mul,
        mul_one, mul_zero, zero_add, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hmargin : 2 * (1 / 12 : ℝ) < nonJumpMargin (fun j ↦ P.real (Dcell j)) (1 / 4) := by
    rw [lt_nonJumpMargin_iff]; intro S
    have hcard : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by
      have : S.card ≤ 2 := (Finset.card_le_univ S).trans_eq (Fintype.card_fin 2); omega
    rw [show ∑ j ∈ S, P.real (Dcell j) = (S.card : ℝ) * (1 / 2) by
      simp [hP_cell, Finset.sum_const, nsmul_eq_mul]]
    rcases hcard with h | h | h <;> rw [h] <;> norm_num
  have hcell_geom (j : Fin 2) :
      Convex ℝ (Dcell j) ∧ IsBounded (Dcell j) ∧ defaultRep j ∈ Dcell j := by
    fin_cases j
    · exact ⟨(convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).inter
        ((convex_Iic (0 : ℝ)).linear_preimage (EuclideanSpace.proj 0).toLinearMap),
        isBounded_closedBall.subset inter_subset_left, hp₀_cell⟩
    · exact ⟨(convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).inter
        ((convex_Ici (0 : ℝ)).linear_preimage (EuclideanSpace.proj 0).toLinearMap),
        isBounded_closedBall.subset inter_subset_left, hp₁_cell⟩
  let 𝒳 : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 8
  let J : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ := fun x θ ↦ ‖x - θ‖
  have hJlip : IsCostBiLipschitz 𝒳 D J 1 1 := ⟨one_pos, one_pos,
    fun x _ θ₁ _ θ₂ _ ↦ by
      simpa only [J, one_mul, dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev] using
        abs_norm_sub_norm_le (x - θ₁) (x - θ₂),
    fun θ _ x₁ _ x₂ _ ↦ by
      simpa only [J, one_mul, sub_sub_sub_cancel_right] using
        abs_norm_sub_norm_le (x₁ - θ) (x₂ - θ)⟩
  have hJmeas : ∀ x ∈ 𝒳, Measurable (J x) := fun x _ ↦
    (continuous_const.sub continuous_id).norm.measurable
  let C : Fin 1 → Matrix (Fin 4) (Fin 2) ℝ := fun _ ↦ Matrix.of fun l i ↦
    if l = 0 then (if i = 0 then 1 else 0)
    else if l = 1 then (if i = 0 then -1 else 0)
    else if l = 2 then (if i = 1 then 1 else 0)
    else (if i = 1 then -1 else 0)
  let D_mat : Fin 1 → Matrix (Fin 4) (Fin 2) ℝ := fun _ ↦ Matrix.of fun l i ↦
    if l = 0 ∨ l = 1 then (if i = 0 then 1 else 0) else (if i = 1 then 1 else 0)
  let b : Fin 1 → Fin 4 → ℝ := fun _ _ ↦ -2
  let N : ℕ := Nat.ceil (((2 : ℝ) * Real.log 2 + Real.log (1 / (1 / 10 : ℝ))) /
    (2 * (1 / 12 : ℝ) ^ 2)) + 1
  have hsample : HasSampleComplexity N 2 (1 / 12) (1 / 10) :=
    HasSampleComplexity.of_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))
  let r : ℝ := 1
  have hrR : r ≤ Metric.diam 𝒳 := by
    let e₁ : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
    have he₁_X : e₁ ∈ 𝒳 := by
      simp only [𝒳, mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two, e₁]
      norm_num
    have hdist : dist e₁ 0 = 1 := by
      simp only [dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two, e₁]; norm_num
    exact hdist.symm.trans_le (Metric.dist_le_diam_of_mem isBounded_closedBall he₁_X (by simp [𝒳]))
  have hhtheta_mem : ∀ θs : Fin N → EuclideanSpace ℝ (Fin 2), ∀ j : Fin 2,
      sampleCellMean Dcell θs defaultRep j ∈ Dcell j := fun θs j ↦
    sampleCellMean_mem θs (hcell_geom j).1 (hcell_geom j).2.2
  have hcoord_le (θ : EuclideanSpace ℝ (Fin 2)) (hθ : θ ∈ D) (i : Fin 2) : |θ i| ≤ 1 :=
    (PiLp.norm_apply_le θ i).trans (by simpa [D, mem_closedBall, dist_zero_right] using hθ)
  have h0_rob : ∀ θ ∈ D, affineBranchVec C D_mat b 0 0 θ.ofLp ≤ 0 := fun θ hθ l ↦ by
    have h0 := abs_le.mp (hcoord_le θ hθ 0); have h1 := abs_le.mp (hcoord_le θ hθ 1)
    rw [affineBranchVec_apply]
    fin_cases l <;> simp [C, D_mat, b, Matrix.mulVec, dotProduct] <;> linarith
  have hrob : ∃ x₀ ∈ 𝒳, ∀ θ ∈ D, affineBranchVec C D_mat b 0 x₀ θ.ofLp ≤ 0 :=
    ⟨0, by simp [𝒳], h0_rob⟩
  have hcell_relax_sub : ∀ θs : Fin N → EuclideanSpace ℝ (Fin 2), ∀ j : Fin 2,
      {x : EuclideanSpace ℝ (Fin 2) |
        C 0 *ᵥ x.ofLp + D_mat 0 *ᵥ (sampleCellMean Dcell θs defaultRep j).ofLp + b 0 ≤
          affineRelaxation (piLpCellImage Dcell) D_mat
            (fun k ↦ (sampleCellMean Dcell θs defaultRep k).ofLp) j 0} ⊆ 𝒳 := by
    intro θs j x hx
    have hrep_D := hpart.cell_subset j (hhtheta_mem θs j)
    have hr0 := abs_le.mp (hcoord_le _ hrep_D 0); have hr1 := abs_le.mp (hcoord_le _ hrep_D 1)
    have hγ_le (l : Fin 4) : affineRelaxation (piLpCellImage Dcell) D_mat
        (fun k ↦ (sampleCellMean Dcell θs defaultRep k).ofLp) j 0 l ≤ 2 := by
      rw [affineRelaxation_def]
      refine csSup_le ⟨0, (sampleCellMean Dcell θs defaultRep j).ofLp,
        mem_image_of_mem WithLp.ofLp (hhtheta_mem θs j), by simp⟩ ?_
      rintro _ ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩
      have hθ0 := abs_le.mp (hcoord_le θ (hpart.cell_subset j hθ) 0)
      have hθ1 := abs_le.mp (hcoord_le θ (hpart.cell_subset j hθ) 1)
      fin_cases l <;> simp [D_mat, Matrix.mulVec, dotProduct] <;> linarith
    have hx0 := hx 0; have hx1 := hx 1; have hx2 := hx 2; have hx3 := hx 3
    simp [C, D_mat, b, Matrix.mulVec, dotProduct] at hx0 hx1 hx2 hx3
    have hbx0 : |x 0| ≤ 5 := abs_le.mpr ⟨by linarith [hγ_le 1], by linarith [hγ_le 0]⟩
    have hbx1 : |x 1| ≤ 5 := abs_le.mpr ⟨by linarith [hγ_le 3], by linarith [hγ_le 2]⟩
    simp only [𝒳, mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two,
      Real.norm_eq_abs]
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    have hsq0 : |x 0| ^ 2 ≤ 25 := by nlinarith [abs_nonneg (x 0)]
    have hsq1 : |x 1| ^ 2 ≤ 25 := by nlinarith [abs_nonneg (x 1)]
    linarith
  let θs₀ : Fin N → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let htheta₀ : Fin 2 → Fin 2 → ℝ := fun k ↦ (sampleCellMean Dcell θs₀ defaultRep k).ofLp
  let b₀ : Fin 4 → ℝ := -(D_mat 0 *ᵥ htheta₀ 0) - b 0
  let γ₀ : Fin 4 → ℝ := affineRelaxation (piLpCellImage Dcell) D_mat htheta₀ 0 0
  have hne_relax : (polytopeRelaxSet (C 0) b₀ γ₀).Nonempty := by
    refine ⟨0, fun l ↦ ?_⟩
    have hle := affineBranchVec_htheta_le_affineRelaxation_of_le_zero C D_mat b htheta₀
      (isBounded_piLpCellImage (hcell_geom 0).2.1) 0 0
      (mem_image_of_mem WithLp.ofLp hp₀_cell) (h0_rob p₀ hp₀_D) l
    simp only [b₀, γ₀, Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at hle ⊢
    linarith
  have hbdd_relax : IsBounded (polytopeRelaxSet (C 0) b₀ γ₀) :=
    isBounded_closedBall.subset fun x hx ↦ hcell_relax_sub θs₀ 0 fun l ↦ by
      have hl := hx l
      simp only [b₀, γ₀, htheta₀, Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at hl ⊢
      linarith
  have hσC_pos : 0 < minSubmatrixSingularValue (C 0) :=
    minSubmatrixSingularValue_pos_of_nonempty_isBounded (by norm_num) hne_relax hbdd_relax
  have hchance_ne : (chanceFeasibleSet P 𝒳
      (minConstraint (fun h ↦ maxConstraint (affinePiLpRowConstraint C D_mat b h)))
      (1 / 4)).Nonempty := by
    refine ⟨0, by simp [𝒳], ?_⟩
    have huniv_sub : (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        {θ | minConstraint (fun h ↦ maxConstraint (affinePiLpRowConstraint C D_mat b h))
          0 θ ≤ 0} ∪ Dᶜ := fun θ _ ↦ by
      by_cases hD : θ ∈ D
      · left; exact (minConstraint_maxConstraint_le_zero_iff _ _ _).mpr ⟨0, fun l ↦ h0_rob θ hD l⟩
      · exact Or.inr hD
    have h1 : (1 : ℝ) = P.real Set.univ := (probReal_univ (μ := P)).symm
    have h2 := (measureReal_mono (μ := P) huniv_sub).trans (measureReal_union_le _ _)
    have hD0 : P.real Dᶜ = 0 := by simp [Measure.real, hpart.measure_compl_overapprox]
    rw [hD0, add_zero] at h2
    linarith
  have hcont := probabilistic_optimality_continuity_affine_singleMode_aPriori P (by norm_num)
    isClosed_closedBall isBounded_closedBall hpart isBounded_closedBall
    (fun j ↦ (hcell_geom j).2.1) hJlip hJmeas C D_mat b
    (fun θs ↦ sampleCellMean Dcell θs defaultRep) hhtheta_mem hrob hcell_relax_sub
    (ε := 1 / 4) (δ := 1 / 12) (β := 1 / 10) (r := r)
    (by norm_num) (by norm_num) (by norm_num) hmargin (by norm_num) (by norm_num) hsample
    (by norm_num [r]) hrR
  have hseven : (7 / 10 : ℝ) ≤ 1 - 3 * (1 / 10 : ℝ) := by norm_num
  refine ⟨N, P, hP_prob, 𝒳, Θ, D, Dcell, defaultRep, J, C, D_mat, b, r, hpart,
    isCompact_closedBall 0 8, isBounded_closedBall, fun j ↦ (hcell_geom j).2.1, hJlip, hJmeas,
    hsample, by norm_num [r], hrR, hmargin, hhtheta_mem, hσC_pos, hrob, hcell_relax_sub,
    hchance_ne, ?_⟩
  let E_sum : Set (Fin N → EuclideanSpace ℝ (Fin 2)) :=
    {θs | ∑ j : Fin 2, empiricalCellProb Dcell θs j = 1}
  have hE_sum_null : Measure.pi (fun _ : Fin N ↦ P) E_sumᶜ = 0 :=
    ae_iff.mp (hpart.ae_sum_empiricalCellProb (Nat.succ_pos _))
  exact (hseven.trans hcont).trans (measureReal_le_of_subset_union_null _ hE_sum_null
    fun θs hθs ↦ by
      by_cases hsum : θs ∈ E_sum
      · change ∑ j : Fin 2, empiricalCellProb Dcell θs j = 1 at hsum
        refine Or.inl ⟨?_, ?_, ?_⟩
        · classical
          refine ⟨0, ?_⟩
          rw [mem_partitionFeasibleSet_iff]
          refine ⟨by simp [𝒳], ?_⟩
          have hsat : ∀ j : Fin 2, IsCellRobustSatisfied Dcell
              (fun h ↦ maxConstraint (affinePiLpRowConstraint C D_mat b h)) 0 j := by
            intro j
            rw [isCellRobustSatisfied_maxConstraint_iff]
            exact ⟨0, fun θ hθ l ↦ h0_rob θ (hpart.cell_subset j hθ) l⟩
          refine le_trans (by norm_num : (1 : ℝ) - (1 / 4 - 1 / 12) ≤ 1) ?_
          rw [← hsum]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          split_ifs with h
          · exact le_rfl
          · exact (h (hsat j)).elim
        · classical
          refine ⟨0, ?_⟩
          rw [mem_multiRelaxedFeasibleSet_iff]
          refine ⟨by simp [𝒳], ?_⟩
          have hrel := isMultiRelaxationBound_affinePiLp 𝒳 C D_mat b (hhtheta_mem θs)
            (fun j ↦ (hcell_geom j).2.1)
          have hsat : ∀ j : Fin 2, ∃ h : Fin 1, ∀ l : Fin 4,
              affinePiLpRowConstraint C D_mat b h l (0 : EuclideanSpace ℝ (Fin 2))
                (sampleCellMean Dcell θs defaultRep j) ≤
                affinePiLpRelaxation Dcell D_mat (sampleCellMean Dcell θs defaultRep)
                  j h l (0 : EuclideanSpace ℝ (Fin 2))
                  (sampleCellMean Dcell θs defaultRep j) := by
            intro j; refine ⟨0, fun l ↦ ?_⟩
            have h1 := h0_rob (sampleCellMean Dcell θs defaultRep j)
              (hpart.cell_subset j (hhtheta_mem θs j)) l
            have h2 := hrel.nonneg j 0 l 0 (by simp [𝒳])
            exact le_trans h1 h2
          refine le_trans (by norm_num : (1 : ℝ) - (1 / 4 + 1 / 12) ≤ 1) ?_
          rw [← hsum]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          split_ifs with h
          · exact le_rfl
          · exact (h (hsat j)).elim
        · exact hθs
      · exact Or.inr hsum)

end CounterexamplesAndWitness


end Papers.arxiv_2505_20927
