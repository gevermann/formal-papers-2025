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

public import Papers.arxiv_2505_20927.OptimalContinuity

/-!
# Deterministic and Probabilistic Local Optimal-Value Continuity Intervals

Formalization of deterministic and high-probability local optimal-value continuity intervals
avoiding auxiliary relaxed solves (Section IV.C & Appendix F, Lemma 6 of `arXiv:2505.20927v1`),
under standard Lean axioms. Counterexamples to the raw source boundary/sign formulas and a 2D
Euclidean intended-domain witness appear in
`Papers.arxiv_2505_20927.OptimalContinuityCounterexamples`.

## Main declarations

- `Papers.arxiv_2505_20927.deterministic_optVal_continuity_interval`,
  `Papers.arxiv_2505_20927.partitionOptVal_sub_relaxedOptVal_le_hausdorffDist`,
  `Papers.arxiv_2505_20927.probabilistic_optimality_continuity_hausdorff`,
  `Papers.arxiv_2505_20927.probabilistic_multiOptimality_continuity_hausdorff`,
  `Papers.arxiv_2505_20927.probabilistic_optimality_continuity_affine_stacked`,
  `Papers.arxiv_2505_20927.probabilistic_optimality_continuity_affine_singleMode_uniform`,
  `Papers.arxiv_2505_20927.probabilistic_optimality_continuity_affine_singleMode_general`,
  `Papers.arxiv_2505_20927.probabilistic_optimality_continuity_affine_singleMode_aPriori`:
  deterministic and `1 - 3 * β` high-probability optimal-value continuity intervals.

## Source correspondence

- `root.tex`:
  - Section IV.C & Appendix F, Lemma 6 (`\label{lemma:optimality_hdist}`,
    `\eqref{lemma:optimality_hdist_claim}`, pp. 5–6, 11–12):
    `deterministic_optVal_continuity_interval`, `probabilistic_optimality_continuity_hausdorff`,
    `probabilistic_optimality_continuity_affine_stacked`,
    `probabilistic_optimality_continuity_affine_singleMode_uniform`,
    `probabilistic_optimality_continuity_affine_singleMode_general`,
    `probabilistic_optimality_continuity_affine_singleMode_aPriori`.

## Formalization notes

In `arXiv:2505.20927v1`, Lemma 6 (`\label{lemma:optimality_hdist}`, p. 5) and Appendix F
(pp. 11–12) require reading `\subset` non-strictly as `J ⊆ Finset.univ` (matching the `2^K`-element
family `Pcal` in Appendix F and avoiding the `ε + δ > 1` jump), using `γ + τ` instead of `τ - γ`,
and using `σ(A^k)` (or `√(min n_x K)` with `σ(C₀)` for single-mode bounds); see
`Papers.arxiv_2505_20927.OptimalContinuityCounterexamples` for compiling witnesses.
-/

@[expose] public section

noncomputable section

open Bornology Function MeasureTheory Metric Set
open scoped BigOperators ENNReal Matrix NNReal

namespace Papers.arxiv_2505_20927

/-! ### 3. Deterministic and probabilistic local optimal-value continuity -/

section OptimalContinuity

/-- **Deterministic optimal-value continuity interval**: under `F_PP ⊆ F_CP ⊆ F_RP_plus ⊆ 𝒳`,
`F_RP_minus = F_RP_plus`, `F_PP ⊆ F_RP_minus`, closed nonempty `F_PP`, bounded `F_RP_minus`,
uniform objective approximation `|f_CP - f_PP| ≤ c` on `𝒳`, `L_x`-Lipschitz `f_PP`, and
`Metric.hausdorffDist F_PP F_RP_minus ≤ Δ`,
`sInf (f_CP '' F_CP) - sInf (f_PP '' F_PP) ∈ Set.Icc (-L_x * Δ - c) c`. -/
theorem deterministic_optVal_continuity_interval {n_x : ℕ}
    {𝒳 F_PP F_CP F_RP_minus F_RP_plus : Set (EuclideanSpace ℝ (Fin n_x))}
    {f_CP f_PP : EuclideanSpace ℝ (Fin n_x) → ℝ} {L_x c Δ : ℝ}
    (hL : 0 ≤ L_x) (hPP_CP : F_PP ⊆ F_CP) (hCP_RP : F_CP ⊆ F_RP_plus)
    (hRP_sub : F_RP_plus ⊆ 𝒳) (hRP_eq : F_RP_minus = F_RP_plus) (hPP_RP : F_PP ⊆ F_RP_minus)
    (hne_PP : F_PP.Nonempty) (hcl_PP : IsClosed F_PP) (hbdd_RP : IsBounded F_RP_minus)
    (hbdd_CP : BddBelow (f_CP '' F_CP)) (hbdd_fRP : BddBelow (f_PP '' F_RP_plus))
    (hcost : ∀ x ∈ 𝒳, |f_CP x - f_PP x| ≤ c)
    (hlip : ∀ x₁ ∈ F_RP_minus, ∀ x₂ ∈ F_RP_minus, |f_PP x₁ - f_PP x₂| ≤ L_x * ‖x₁ - x₂‖)
    (hΔ : Metric.hausdorffDist F_PP F_RP_minus ≤ Δ) :
    sInf (f_CP '' F_CP) - sInf (f_PP '' F_PP) ∈ Set.Icc (-L_x * Δ - c) c := by
  have hsand := optVal_sandwich_of_subset hPP_CP hCP_RP hRP_sub hbdd_CP hbdd_fRP hcost
  have hupper : sInf (f_CP '' F_CP) ≤ sInf (f_PP '' F_PP) + c := hsand.2 hne_PP
  have hlower_RP : sInf (f_PP '' F_RP_minus) - c ≤ sInf (f_CP '' F_CP) := by
    rw [hRP_eq]; exact hsand.1 (hne_PP.mono hPP_CP)
  have hgap := (sInf_image_gap_bounds_of_hausdorffDist hL hPP_RP hne_PP hcl_PP hbdd_RP hlip).2
  have hLΔ := mul_le_mul_of_nonneg_left hΔ hL
  exact ⟨by linarith, by linarith⟩

/-- Deterministic Hausdorff optimal-value gap bound between `PP_{ε - δ}` and `RP_{ε + δ}` under
`δ < nonJumpMargin hp ε`. -/
theorem partitionOptVal_sub_relaxedOptVal_le_hausdorffDist {K Z n_x : ℕ} {Y : Type*}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n_x))} (h𝒳_bdd : IsBounded 𝒳)
    {Dcell : Fin K → Set Y} (hne_cell : ∀ j, (Dcell j).Nonempty)
    {hp : Fin K → ℝ} (hhp : ∀ j, 0 ≤ hp j) (hsum : ∑ j : Fin K, hp j = 1)
    {htheta : Fin K → Y} {J : EuclideanSpace ℝ (Fin n_x) → Y → ℝ}
    {g : Fin Z → EuclideanSpace ℝ (Fin n_x) → Y → ℝ}
    {γ : Fin K → Fin Z → EuclideanSpace ℝ (Fin n_x) → Y → ℝ}
    (hγ : IsRelaxationBound 𝒳 Dcell g htheta γ)
    {L_x ε δ : ℝ} (hL : 0 ≤ L_x) (hδ0 : 0 ≤ δ) (hδ : δ < nonJumpMargin hp ε)
    (hne_PP : (partitionFeasibleSet 𝒳 Dcell hp g (ε - δ)).Nonempty)
    (hcl_PP : IsClosed (partitionFeasibleSet 𝒳 Dcell hp g (ε - δ)))
    (hJ_lip : ∀ j, ∀ x₁ ∈ 𝒳, ∀ x₂ ∈ 𝒳, |J x₁ (htheta j) - J x₂ (htheta j)| ≤ L_x * ‖x₁ - x₂‖) :
    0 ≤ partitionOptVal 𝒳 Dcell hp htheta J g (ε - δ) -
        relaxedOptVal 𝒳 hp htheta J g γ (ε + δ) ∧
      partitionOptVal 𝒳 Dcell hp htheta J g (ε - δ) -
          relaxedOptVal 𝒳 hp htheta J g γ (ε + δ) ≤
        L_x * Metric.hausdorffDist
          (partitionFeasibleSet 𝒳 Dcell hp g (ε - δ))
          (relaxedFeasibleSet 𝒳 htheta hp g γ (ε - δ)) := by
  rw [← relaxedOptVal_sub_eq_add 𝒳 hsum htheta J g γ hδ0 hδ, partitionOptVal_def, relaxedOptVal_def]
  exact partitionCost_sInf_gap_le_hausdorffDist hL hhp hsum
    (partitionFeasibleSet_subset_relaxedFeasibleSet 𝒳 hne_cell hhp htheta g γ hγ (ε - δ))
    (relaxedFeasibleSet_subset 𝒳 htheta hp g γ (ε - δ))
    hne_PP hcl_PP (h𝒳_bdd.subset (relaxedFeasibleSet_subset 𝒳 htheta hp g γ (ε - δ))) hJ_lip

private lemma exists_good_continuity_event {N K n_x : ℕ} {Y : Type*}
    [PseudoMetricSpace Y] [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P]
    (𝒳 : Set (EuclideanSpace ℝ (Fin n_x))) {Θ D : Set Y} {Dcell : Fin K → Set Y}
    (hpart : IsUncertaintyPartition P Θ D Dcell)
    (h𝒳_ne : 𝒳.Nonempty) (h𝒳_bdd : IsBounded 𝒳) (hD_bdd : IsBounded D)
    {J : EuclideanSpace ℝ (Fin n_x) → Y → ℝ} {L_x L_θ : ℝ}
    (hJlip : IsCostBiLipschitz 𝒳 D J L_x L_θ) (hJmeas : ∀ x ∈ 𝒳, Measurable (J x))
    (htheta : (Fin N → Y) → Fin K → Y)
    (hhtheta : ∀ θs : Fin N → Y, ∀ j : Fin K, htheta θs j ∈ D)
    {δ β r : ℝ} (hδ0 : 0 < δ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hsample : HasSampleComplexity N K δ β) (hr0 : 0 < r) (hrR : r ≤ Metric.diam 𝒳) :
    ∃ Good : Set (Fin N → Y),
      1 - 3 * β ≤ (Measure.pi (fun _ : Fin N ↦ P)).real Good ∧
      ∀ θs ∈ Good,
        (∀ x ∈ 𝒳, |chanceExpectedCost P J x -
            partitionObj (empiricalCellProb Dcell θs) (htheta θs) J x| ≤
          totalPerformanceError Dcell L_x L_θ (Metric.diam D) n_x β (Metric.diam 𝒳) r
            (htheta θs) θs) ∧
        maxSubsetProbError P Dcell θs ≤ δ ∧
        ∑ j : Fin K, empiricalCellProb Dcell θs j = 1 := by
  let μN : Measure (Fin N → Y) := Measure.pi (fun _ : Fin N ↦ P)
  have hN : 0 < N := hsample.pos_samples hpart.pos_cells hδ0 hβ0 hβ1
  let E_cost : Set (Fin N → Y) := {θs | ∀ x ∈ 𝒳,
    |chanceExpectedCost P J x -
        partitionObj (empiricalCellProb Dcell θs) (htheta θs) J x| ≤
      totalPerformanceError Dcell L_x L_θ (Metric.diam D) n_x β (Metric.diam 𝒳) r
        (htheta θs) θs}
  have hE_cost := uniform_partitionObj_cost_concentration P hpart h𝒳_ne h𝒳_bdd hD_bdd hJlip hJmeas
    htheta hhtheta hN hβ0 hβ1 hr0 hrR
  let Gp : Set (Fin N → Y) := {θs | maxSubsetProbError P Dcell θs ≤ δ}
  have hGp_eq : Gp = ⋂ J : Finset (Fin K), {θs : Fin N → Y |
      |∑ j ∈ J, (P.real (Dcell j) -
        (N : ℝ)⁻¹ * ∑ i : Fin N, (Dcell j).indicator (1 : Y → ℝ) (θs i))| ≤ δ} := by
    ext θs; simp only [Gp, Set.mem_ofPred_eq, maxSubsetProbError_le_iff, Set.mem_iInter,
      empiricalCellProb_eq_sum_indicator]
  have hGp_meas : MeasurableSet Gp := hGp_eq ▸ MeasurableSet.iInter fun J ↦ by
    have hfn : Measurable (fun θs : Fin N → Y ↦ ∑ j ∈ J, (P.real (Dcell j) -
        (N : ℝ)⁻¹ * ∑ i : Fin N, (Dcell j).indicator (1 : Y → ℝ) (θs i))) :=
      Finset.measurable_sum J fun j _ ↦ measurable_const.sub (measurable_const.mul
        (Finset.measurable_sum Finset.univ fun i _ ↦
          (measurable_const.indicator (hpart.cell_measurable j)).comp (measurable_pi_apply i)))
    exact (continuous_abs.measurable.comp hfn) measurableSet_Iic
  have hGp_compl : μN.real Gpᶜ ≤ β := by
    have hprob := uniform_subset_prob_concentration P hpart hδ0 hβ0 hβ1 hsample
    have hcompl : μN.real Gp + μN.real Gpᶜ = 1 := by
      rw [measureReal_add_measureReal_compl hGp_meas, probReal_univ]
    linarith
  let E_sum : Set (Fin N → Y) := {θs | ∑ j : Fin K, empiricalCellProb Dcell θs j = 1}
  have hE_sum_null : μN E_sumᶜ = 0 := ae_iff.mp (hpart.ae_sum_empiricalCellProb hN)
  let Good : Set (Fin N → Y) := E_cost ∩ Gp ∩ E_sum
  have hsub : E_cost ⊆ Good ∪ Gpᶜ ∪ E_sumᶜ := fun θs h1 ↦ by
    by_cases h2 : θs ∈ Gp
    · by_cases h3 : θs ∈ E_sum
      · exact Or.inl (Or.inl ⟨⟨h1, h2⟩, h3⟩)
      · exact Or.inr h3
    · exact Or.inl (Or.inr h2)
  have hle : 1 - 2 * β ≤ μN.real Good + β := calc
    1 - 2 * β ≤ μN.real E_cost := hE_cost
    _ ≤ μN.real (Good ∪ Gpᶜ ∪ E_sumᶜ) := measureReal_mono hsub
    _ ≤ μN.real (Good ∪ Gpᶜ) + μN.real E_sumᶜ := measureReal_union_le _ _
    _ ≤ μN.real Good + μN.real Gpᶜ + μN.real E_sumᶜ :=
        add_le_add (measureReal_union_le _ _) le_rfl
    _ = μN.real Good + μN.real Gpᶜ := by simp [Measure.real, hE_sum_null]
    _ ≤ μN.real Good + β := add_le_add le_rfl hGp_compl
  exact ⟨Good, by linarith, fun _ ⟨⟨hc, hp⟩, hs⟩ ↦ ⟨hc, hp, hs⟩⟩

private lemma deterministic_affine_optVal_continuity {N K Z n_c n_x n_θ : ℕ}
    [NeZero Z] [NeZero n_c] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (P : Measure (PiLp q (fun _ : Fin n_θ ↦ ℝ))) [IsProbabilityMeasure P]
    {𝒳 : Set (EuclideanSpace ℝ (Fin n_x))} (h𝒳_cl : IsClosed 𝒳) (h𝒳_bdd : IsBounded 𝒳)
    {Θ D : Set (PiLp q (fun _ : Fin n_θ ↦ ℝ))}
    {Dcell : Fin K → Set (PiLp q (fun _ : Fin n_θ ↦ ℝ))}
    (hpart : IsUncertaintyPartition P Θ D Dcell)
    (hD_bdd : IsBounded D) (hbdd_cell : ∀ j, IsBounded (Dcell j))
    {J : EuclideanSpace ℝ (Fin n_x) → PiLp q (fun _ : Fin n_θ ↦ ℝ) → ℝ} {L_x L_θ : ℝ}
    (hJlip : IsCostBiLipschitz 𝒳 D J L_x L_θ)
    (C : Fin Z → Matrix (Fin n_c) (Fin n_x) ℝ) (D_mat : Fin Z → Matrix (Fin n_c) (Fin n_θ) ℝ)
    (b : Fin Z → Fin n_c → ℝ) {θs : Fin N → PiLp q (fun _ : Fin n_θ ↦ ℝ)}
    {htheta : Fin K → PiLp q (fun _ : Fin n_θ ↦ ℝ)} (hhtheta_mem : ∀ j, htheta j ∈ Dcell j)
    {ε δ c Δ : ℝ} (hδ0 : 0 ≤ δ) (hsum : ∑ j : Fin K, empiricalCellProb Dcell θs j = 1)
    (herr : maxSubsetProbError P Dcell θs ≤ δ)
    (hcost : ∀ x ∈ 𝒳, |chanceExpectedCost P J x -
        partitionObj (empiricalCellProb Dcell θs) htheta J x| ≤ c)
    (hmargin : δ < nonJumpMargin (empiricalCellProb Dcell θs) ε)
    (hne_aff : (affinePPFeasibleSet 𝒳 (piLpCellImage Dcell) C D_mat b
      (fun j ↦ (htheta j).ofLp) (empiricalCellProb Dcell θs) ε).Nonempty)
    (hΔ : Metric.hausdorffDist
        (affinePPFeasibleSet 𝒳 (piLpCellImage Dcell) C D_mat b
          (fun j ↦ (htheta j).ofLp) (empiricalCellProb Dcell θs) ε)
        (affineRPFeasibleSet 𝒳 (piLpCellImage Dcell) C D_mat b
          (fun j ↦ (htheta j).ofLp) (empiricalCellProb Dcell θs) ε) ≤ Δ) :
    chanceOptVal P 𝒳 J
        (minConstraint (fun h ↦ maxConstraint (affinePiLpRowConstraint C D_mat b h))) ε -
      partitionOptVal 𝒳 Dcell (empiricalCellProb Dcell θs) htheta J
        (fun h ↦ maxConstraint (affinePiLpRowConstraint C D_mat b h)) (ε - δ) ∈
      Set.Icc (-L_x * Δ - c) c := by
  let hp := empiricalCellProb Dcell θs
  let htheta_raw : Fin K → Fin n_θ → ℝ := fun j ↦ (htheta j).ofLp
  let Dcell_raw := piLpCellImage Dcell
  have hhtheta_D : ∀ j, htheta j ∈ D := fun j ↦ hpart.cell_subset j (hhtheta_mem j)
  have hne_raw : ∀ j, (Dcell_raw j).Nonempty := fun j ↦
    nonempty_piLpCellImage (hpart.cell_nonempty j)
  have hbdd_raw : ∀ j, IsBounded (Dcell_raw j) := fun j ↦ isBounded_piLpCellImage (hbdd_cell j)
  have hγ := isMultiRelaxationBound_affinePiLp 𝒳 C D_mat b hhtheta_mem hbdd_cell
  have hPP_CP := partitionFeasibleSet_subset_chanceFeasibleSet_of_maxSubsetProbError_le
    P 𝒳 hpart (fun h ↦ maxConstraint (affinePiLpRowConstraint C D_mat b h)) ε δ herr
  have hCP_RP := chanceFeasibleSet_subset_multiRelaxedFeasibleSet_of_maxSubsetProbError_le
    P 𝒳 hpart (affinePiLpRowConstraint C D_mat b) hγ ε δ herr
  have hPP_eq :
      partitionFeasibleSet 𝒳 Dcell hp
        (fun h ↦ maxConstraint (affinePiLpRowConstraint C D_mat b h)) (ε - δ) =
      affinePPFeasibleSet 𝒳 Dcell_raw C D_mat b htheta_raw hp ε :=
    (partitionFeasibleSet_affinePiLp_eq 𝒳 C D_mat b htheta hp (ε - δ)
      hpart.cell_nonempty hbdd_cell).trans
      (affinePPFeasibleSet_sub_eq_self 𝒳 Dcell_raw C D_mat b htheta_raw hsum hδ0 hmargin)
  have hRP_minus_eq :
      multiRelaxedFeasibleSet 𝒳 htheta hp (affinePiLpRowConstraint C D_mat b)
        (affinePiLpRelaxation Dcell D_mat htheta) (ε - δ) =
      affineRPFeasibleSet 𝒳 Dcell_raw C D_mat b htheta_raw hp ε :=
    (multiRelaxedFeasibleSet_affinePiLp_eq 𝒳 Dcell C D_mat b htheta hp (ε - δ)).trans
      (affineRPFeasibleSet_sub_eq_self 𝒳 Dcell_raw C D_mat b htheta_raw hsum hδ0 hmargin)
  have hRP_eq := multiRelaxedFeasibleSet_sub_eq_add 𝒳 htheta hsum
    (affinePiLpRowConstraint C D_mat b) (affinePiLpRelaxation Dcell D_mat htheta) hδ0 hmargin
  have hPP_RP :
      partitionFeasibleSet 𝒳 Dcell hp
        (fun h ↦ maxConstraint (affinePiLpRowConstraint C D_mat b h)) (ε - δ) ⊆
      multiRelaxedFeasibleSet 𝒳 htheta hp (affinePiLpRowConstraint C D_mat b)
        (affinePiLpRelaxation Dcell D_mat htheta) (ε - δ) := by
    rw [hPP_eq, hRP_minus_eq]
    exact affinePPFeasibleSet_subset_affineRPFeasibleSet 𝒳 C D_mat b htheta_raw
      (empiricalCellProb_nonneg Dcell θs) le_rfl hne_raw hbdd_raw
  have hcl_PP :
      IsClosed (partitionFeasibleSet 𝒳 Dcell hp
        (fun h ↦ maxConstraint (affinePiLpRowConstraint C D_mat b h)) (ε - δ)) := by
    rw [hPP_eq]
    exact isClosed_affinePPFeasibleSet h𝒳_cl Dcell_raw C D_mat b htheta_raw
      (empiricalCellProb_nonneg Dcell θs) ε
  have hRP_sub_plus :
      multiRelaxedFeasibleSet 𝒳 htheta hp (affinePiLpRowConstraint C D_mat b)
        (affinePiLpRelaxation Dcell D_mat htheta) (ε + δ) ⊆ 𝒳 := fun _ hx ↦ hx.1
  have hRP_sub_minus :
      multiRelaxedFeasibleSet 𝒳 htheta hp (affinePiLpRowConstraint C D_mat b)
        (affinePiLpRelaxation Dcell D_mat htheta) (ε - δ) ⊆ 𝒳 := fun _ hx ↦ hx.1
  have hbdd_CP := hJlip.bddBelow_chanceExpectedCost P h𝒳_bdd hD_bdd hpart.measure_compl_overapprox
    (chanceFeasibleSet_subset P 𝒳
      (minConstraint (fun h ↦ maxConstraint (affinePiLpRowConstraint C D_mat b h))) ε)
  have hbdd_fRP := hJlip.bddBelow_partitionObj (Dcell := Dcell) h𝒳_bdd hD_bdd hhtheta_D θs
    hRP_sub_plus
  have hlip : ∀ x₁ ∈ multiRelaxedFeasibleSet 𝒳 htheta hp (affinePiLpRowConstraint C D_mat b)
      (affinePiLpRelaxation Dcell D_mat htheta) (ε - δ),
      ∀ x₂ ∈ multiRelaxedFeasibleSet 𝒳 htheta hp (affinePiLpRowConstraint C D_mat b)
        (affinePiLpRelaxation Dcell D_mat htheta) (ε - δ),
      |partitionObj hp htheta J x₁ - partitionObj hp htheta J x₂| ≤ L_x * ‖x₁ - x₂‖ :=
    fun x₁ hx₁ x₂ hx₂ ↦ hJlip.abs_partitionObj_sub_le (empiricalCellProb_nonneg Dcell θs)
      hsum hhtheta_D hx₁.1 hx₂.1
  exact deterministic_optVal_continuity_interval hJlip.pos_Lx.le hPP_CP hCP_RP hRP_sub_plus
    hRP_eq hPP_RP (hPP_eq.symm ▸ hne_aff) hcl_PP (h𝒳_bdd.subset hRP_sub_minus) hbdd_CP hbdd_fRP
    hcost hlip (by rwa [hPP_eq, hRP_minus_eq])

private lemma affinePP_nonempty_of_singleMode_pieces {K n_c n_x n_θ : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n_x))} {Dcell : Fin K → Set (Fin n_θ → ℝ)}
    {C : Fin 1 → Matrix (Fin n_c) (Fin n_x) ℝ} {D_mat : Fin 1 → Matrix (Fin n_c) (Fin n_θ) ℝ}
    {b : Fin 1 → Fin n_c → ℝ} {htheta : Fin K → Fin n_θ → ℝ} {hp : Fin K → ℝ} {ε : ℝ}
    (hhp : ∀ j, 0 ≤ hp j) (hsum : ∑ j : Fin K, hp j = 1) (hε : 0 ≤ ε)
    (hne_raw : ∀ j, (Dcell j).Nonempty) (hbdd_raw : ∀ j, IsBounded (Dcell j))
    (hne_pieces : ∀ J_k ∈ activeCellSubsets hp ε,
      (polytopeTightSet (singleModeStackedMatrix (C 0) J_k)
        (fun p ↦ -(D_mat 0 *ᵥ htheta p.1.1) p.2 - b 0 p.2)
        (fun p ↦ affineTightening Dcell D_mat htheta p.1.1 0 p.2)).Nonempty)
    (hsub_pieces : ∀ J_k ∈ activeCellSubsets hp ε,
      polytopeRelaxSet (singleModeStackedMatrix (C 0) J_k)
        (fun p ↦ -(D_mat 0 *ᵥ htheta p.1.1) p.2 - b 0 p.2)
        (fun p ↦ affineRelaxation Dcell D_mat htheta p.1.1 0 p.2) ⊆ 𝒳) :
    (affinePPFeasibleSet 𝒳 Dcell C D_mat b htheta hp ε).Nonempty := by
  rw [singleMode_affinePP_eq_biUnion 𝒳 Dcell C D_mat b htheta hhp ε hne_raw hbdd_raw hsub_pieces]
  obtain ⟨J₀, hJ₀⟩ := activeCellSubsets_nonempty hsum hε
  obtain ⟨x₀, hx₀⟩ := hne_pieces J₀ hJ₀
  exact ⟨x₀, mem_iUnion₂.mpr ⟨J₀, hJ₀, hx₀⟩⟩

/-- **Probabilistic optimal-value continuity via Hausdorff distance (scalar branches)**: with
`P^N`-probability at least `1 - 3 * β`, whenever `δ < nonJumpMargin (empiricalCellProb Dcell θs) ε`
and `partitionFeasibleSet ... (ε - δ)` is nonempty and closed, `chanceOptVal - partitionOptVal` lies
in `[- L_x * Metric.hausdorffDist F_PP(ε - δ) F_RP(ε - δ) - c, c]`. -/
theorem probabilistic_optimality_continuity_hausdorff {N K Z n_x : ℕ} [NeZero Z] {Y : Type*}
    [PseudoMetricSpace Y] [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P]
    (𝒳 : Set (EuclideanSpace ℝ (Fin n_x))) {Θ D : Set Y} {Dcell : Fin K → Set Y}
    (hpart : IsUncertaintyPartition P Θ D Dcell)
    (h𝒳_ne : 𝒳.Nonempty) (h𝒳_bdd : IsBounded 𝒳) (hD_bdd : IsBounded D)
    {J : EuclideanSpace ℝ (Fin n_x) → Y → ℝ} {L_x L_θ : ℝ}
    (hJlip : IsCostBiLipschitz 𝒳 D J L_x L_θ) (hJmeas : ∀ x ∈ 𝒳, Measurable (J x))
    (g : Fin Z → EuclideanSpace ℝ (Fin n_x) → Y → ℝ)
    (htheta : (Fin N → Y) → Fin K → Y)
    (hhtheta : ∀ θs : Fin N → Y, ∀ j : Fin K, htheta θs j ∈ D)
    (γ : (Fin N → Y) → Fin K → Fin Z → EuclideanSpace ℝ (Fin n_x) → Y → ℝ)
    (hγ : ∀ θs : Fin N → Y, IsRelaxationBound 𝒳 Dcell g (htheta θs) (γ θs))
    (ε : ℝ) {δ β r : ℝ} (hδ0 : 0 < δ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hsample : HasSampleComplexity N K δ β) (hr0 : 0 < r) (hrR : r ≤ Metric.diam 𝒳) :
    1 - 3 * β ≤ (Measure.pi (fun _ : Fin N ↦ P)).real
      {θs |
        δ < nonJumpMargin (empiricalCellProb Dcell θs) ε →
        (partitionFeasibleSet 𝒳 Dcell (empiricalCellProb Dcell θs) g (ε - δ)).Nonempty →
        IsClosed (partitionFeasibleSet 𝒳 Dcell (empiricalCellProb Dcell θs) g (ε - δ)) →
        let hp := empiricalCellProb Dcell θs
        let c := totalPerformanceError Dcell L_x L_θ (Metric.diam D) n_x β (Metric.diam 𝒳) r
          (htheta θs) θs
        chanceOptVal P 𝒳 J (minConstraint g) ε -
            partitionOptVal 𝒳 Dcell hp (htheta θs) J g (ε - δ) ∈
          Set.Icc
            (-L_x * Metric.hausdorffDist
                (partitionFeasibleSet 𝒳 Dcell hp g (ε - δ))
                (relaxedFeasibleSet 𝒳 (htheta θs) hp g (γ θs) (ε - δ)) - c) c} := by
  obtain ⟨Good, hGood_prob, hGood⟩ := exists_good_continuity_event P 𝒳 hpart h𝒳_ne h𝒳_bdd hD_bdd
    hJlip hJmeas htheta hhtheta hδ0 hβ0 hβ1 hsample hr0 hrR
  refine hGood_prob.trans (measureReal_mono fun θs hθs hmargin hne_PP hcl_PP ↦ ?_)
  obtain ⟨hcost, herr, hsum⟩ := hGood θs hθs
  let hp := empiricalCellProb Dcell θs
  have hPP_CP := partitionFeasibleSet_subset_chanceFeasibleSet_of_maxSubsetProbError_le
    P 𝒳 hpart g ε δ herr
  have hCP_RP := chanceFeasibleSet_subset_relaxedFeasibleSet_of_maxSubsetProbError_le
    P 𝒳 hpart g (hγ θs) ε δ herr
  have hRP_eq := relaxedFeasibleSet_sub_eq_add 𝒳 (htheta θs) hsum g (γ θs) hδ0.le hmargin
  have hPP_RP := partitionFeasibleSet_subset_relaxedFeasibleSet 𝒳 hpart.cell_nonempty
    (empiricalCellProb_nonneg Dcell θs) (htheta θs) g (γ θs) (hγ θs) (ε - δ)
  have hbdd_CP := hJlip.bddBelow_chanceExpectedCost P h𝒳_bdd hD_bdd hpart.measure_compl_overapprox
    (chanceFeasibleSet_subset P 𝒳 (minConstraint g) ε)
  have hbdd_fRP := hJlip.bddBelow_partitionObj (Dcell := Dcell) h𝒳_bdd hD_bdd (hhtheta θs) θs
    (relaxedFeasibleSet_subset 𝒳 (htheta θs) hp g (γ θs) (ε + δ))
  have hlip : ∀ x₁ ∈ relaxedFeasibleSet 𝒳 (htheta θs) hp g (γ θs) (ε - δ),
      ∀ x₂ ∈ relaxedFeasibleSet 𝒳 (htheta θs) hp g (γ θs) (ε - δ),
      |partitionObj hp (htheta θs) J x₁ - partitionObj hp (htheta θs) J x₂| ≤ L_x * ‖x₁ - x₂‖ :=
    fun x₁ hx₁ x₂ hx₂ ↦ hJlip.abs_partitionObj_sub_le (empiricalCellProb_nonneg Dcell θs) hsum
      (hhtheta θs) hx₁.1 hx₂.1
  exact deterministic_optVal_continuity_interval hJlip.pos_Lx.le hPP_CP hCP_RP
    (relaxedFeasibleSet_subset 𝒳 (htheta θs) hp g (γ θs) (ε + δ)) hRP_eq hPP_RP hne_PP hcl_PP
    (h𝒳_bdd.subset (relaxedFeasibleSet_subset 𝒳 (htheta θs) hp g (γ θs) (ε - δ)))
    hbdd_CP hbdd_fRP hcost hlip le_rfl

/-- **Probabilistic optimal-value continuity via Hausdorff distance (multidimensional branches)**
with `P^N`-probability at least `1 - 3 * β`. -/
theorem probabilistic_multiOptimality_continuity_hausdorff {N K Z n_x : ℕ} [NeZero Z]
    {L : Fin Z → ℕ} [∀ h, NeZero (L h)] {Y : Type*}
    [PseudoMetricSpace Y] [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P]
    (𝒳 : Set (EuclideanSpace ℝ (Fin n_x))) {Θ D : Set Y} {Dcell : Fin K → Set Y}
    (hpart : IsUncertaintyPartition P Θ D Dcell)
    (h𝒳_ne : 𝒳.Nonempty) (h𝒳_bdd : IsBounded 𝒳) (hD_bdd : IsBounded D)
    {J : EuclideanSpace ℝ (Fin n_x) → Y → ℝ} {L_x L_θ : ℝ}
    (hJlip : IsCostBiLipschitz 𝒳 D J L_x L_θ) (hJmeas : ∀ x ∈ 𝒳, Measurable (J x))
    (gm : ∀ h : Fin Z, Fin (L h) → EuclideanSpace ℝ (Fin n_x) → Y → ℝ)
    (htheta : (Fin N → Y) → Fin K → Y)
    (hhtheta : ∀ θs : Fin N → Y, ∀ j : Fin K, htheta θs j ∈ D)
    (γm : (Fin N → Y) → ∀ (_ : Fin K) (h : Fin Z), Fin (L h) →
      EuclideanSpace ℝ (Fin n_x) → Y → ℝ)
    (hγ : ∀ θs : Fin N → Y, IsMultiRelaxationBound 𝒳 Dcell gm (htheta θs) (γm θs))
    (ε : ℝ) {δ β r : ℝ} (hδ0 : 0 < δ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hsample : HasSampleComplexity N K δ β) (hr0 : 0 < r) (hrR : r ≤ Metric.diam 𝒳) :
    1 - 3 * β ≤ (Measure.pi (fun _ : Fin N ↦ P)).real
      {θs |
        δ < nonJumpMargin (empiricalCellProb Dcell θs) ε →
        let hp := empiricalCellProb Dcell θs
        let F_PP := partitionFeasibleSet 𝒳 Dcell hp (fun h ↦ maxConstraint (gm h)) (ε - δ)
        let F_RP := multiRelaxedFeasibleSet 𝒳 (htheta θs) hp gm (γm θs) (ε - δ)
        F_PP.Nonempty → IsClosed F_PP →
        let c := totalPerformanceError Dcell L_x L_θ (Metric.diam D) n_x β (Metric.diam 𝒳) r
          (htheta θs) θs
        chanceOptVal P 𝒳 J (minConstraint (fun h ↦ maxConstraint (gm h))) ε -
            partitionOptVal 𝒳 Dcell hp (htheta θs) J (fun h ↦ maxConstraint (gm h)) (ε - δ) ∈
          Set.Icc (-L_x * Metric.hausdorffDist F_PP F_RP - c) c} := by
  classical
  obtain ⟨Good, hGood_prob, hGood⟩ := exists_good_continuity_event P 𝒳 hpart h𝒳_ne h𝒳_bdd hD_bdd
    hJlip hJmeas htheta hhtheta hδ0 hβ0 hβ1 hsample hr0 hrR
  refine hGood_prob.trans (measureReal_mono fun θs hθs hmargin hne_PP hcl_PP ↦ ?_)
  obtain ⟨hcost, herr, hsum⟩ := hGood θs hθs
  let hp := empiricalCellProb Dcell θs
  have hPP_CP := partitionFeasibleSet_subset_chanceFeasibleSet_of_maxSubsetProbError_le
    P 𝒳 hpart (fun h ↦ maxConstraint (gm h)) ε δ herr
  have hCP_RP := chanceFeasibleSet_subset_multiRelaxedFeasibleSet_of_maxSubsetProbError_le
    P 𝒳 hpart gm (hγ θs) ε δ herr
  have hRP_eq := multiRelaxedFeasibleSet_sub_eq_add 𝒳 (htheta θs) hsum gm (γm θs) hδ0.le hmargin
  have hPP_RP : partitionFeasibleSet 𝒳 Dcell hp (fun h ↦ maxConstraint (gm h)) (ε - δ) ⊆
      multiRelaxedFeasibleSet 𝒳 (htheta θs) hp gm (γm θs) (ε - δ) := by
    intro x hx
    obtain ⟨hxX, hfeas⟩ := (mem_partitionFeasibleSet_iff 𝒳 Dcell hp
      (fun h ↦ maxConstraint (gm h)) (ε - δ) x).mp hx
    rw [mem_multiRelaxedFeasibleSet_iff]
    refine ⟨hxX, hfeas.trans (Finset.sum_le_sum fun j _ ↦ ?_)⟩
    split_ifs with hrob hrel
    · exact le_rfl
    · obtain ⟨h, hh⟩ := (isCellRobustSatisfied_maxConstraint_iff Dcell gm x j).mp hrob
      obtain ⟨θ₀, hθ₀⟩ := hpart.cell_nonempty j
      exact (hrel ⟨h, fun l ↦ by linarith [hh θ₀ hθ₀ l, (hγ θs).sub_le j h l x hxX θ₀ hθ₀]⟩).elim
    · exact empiricalCellProb_nonneg Dcell θs j
    · exact le_rfl
  have hRP_sub_plus : multiRelaxedFeasibleSet 𝒳 (htheta θs) hp gm (γm θs) (ε + δ) ⊆ 𝒳 :=
    fun _ hx ↦ hx.1
  have hRP_sub_minus : multiRelaxedFeasibleSet 𝒳 (htheta θs) hp gm (γm θs) (ε - δ) ⊆ 𝒳 :=
    fun _ hx ↦ hx.1
  have hbdd_CP := hJlip.bddBelow_chanceExpectedCost P h𝒳_bdd hD_bdd hpart.measure_compl_overapprox
    (chanceFeasibleSet_subset P 𝒳 (minConstraint (fun h ↦ maxConstraint (gm h))) ε)
  have hbdd_fRP := hJlip.bddBelow_partitionObj (Dcell := Dcell) h𝒳_bdd hD_bdd (hhtheta θs) θs
    hRP_sub_plus
  have hlip : ∀ x₁ ∈ multiRelaxedFeasibleSet 𝒳 (htheta θs) hp gm (γm θs) (ε - δ),
      ∀ x₂ ∈ multiRelaxedFeasibleSet 𝒳 (htheta θs) hp gm (γm θs) (ε - δ),
      |partitionObj hp (htheta θs) J x₁ - partitionObj hp (htheta θs) J x₂| ≤ L_x * ‖x₁ - x₂‖ :=
    fun x₁ hx₁ x₂ hx₂ ↦ hJlip.abs_partitionObj_sub_le (empiricalCellProb_nonneg Dcell θs) hsum
      (hhtheta θs) hx₁.1 hx₂.1
  exact deterministic_optVal_continuity_interval hJlip.pos_Lx.le hPP_CP hCP_RP hRP_sub_plus
    hRP_eq hPP_RP hne_PP hcl_PP (h𝒳_bdd.subset hRP_sub_minus) hbdd_CP hbdd_fRP hcost hlip le_rfl

private lemma prob_affine_continuity_of_event {N K Z n_c n_x n_θ : ℕ}
    [NeZero Z] [NeZero n_c] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (P : Measure (PiLp q (fun _ : Fin n_θ ↦ ℝ))) [IsProbabilityMeasure P]
    {𝒳 : Set (EuclideanSpace ℝ (Fin n_x))} (h𝒳_ne : 𝒳.Nonempty) (h𝒳_cl : IsClosed 𝒳)
    (h𝒳_bdd : IsBounded 𝒳)
    {Θ D : Set (PiLp q (fun _ : Fin n_θ ↦ ℝ))}
    {Dcell : Fin K → Set (PiLp q (fun _ : Fin n_θ ↦ ℝ))}
    (hpart : IsUncertaintyPartition P Θ D Dcell)
    (hD_bdd : IsBounded D) (hbdd_cell : ∀ j, IsBounded (Dcell j))
    {J : EuclideanSpace ℝ (Fin n_x) → PiLp q (fun _ : Fin n_θ ↦ ℝ) → ℝ} {L_x L_θ : ℝ}
    (hJlip : IsCostBiLipschitz 𝒳 D J L_x L_θ) (hJmeas : ∀ x ∈ 𝒳, Measurable (J x))
    (C : Fin Z → Matrix (Fin n_c) (Fin n_x) ℝ) (D_mat : Fin Z → Matrix (Fin n_c) (Fin n_θ) ℝ)
    (b : Fin Z → Fin n_c → ℝ)
    (htheta : (Fin N → PiLp q (fun _ : Fin n_θ ↦ ℝ)) → Fin K → PiLp q (fun _ : Fin n_θ ↦ ℝ))
    (hhtheta_mem : ∀ θs, ∀ j : Fin K, htheta θs j ∈ Dcell j)
    {ε δ β r : ℝ} (hδ0 : 0 < δ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hsample : HasSampleComplexity N K δ β) (hr0 : 0 < r) (hrR : r ≤ Metric.diam 𝒳)
    (Q : (Fin N → PiLp q (fun _ : Fin n_θ ↦ ℝ)) → Prop)
    (hQ : ∀ θs,
      (∀ x ∈ 𝒳, |chanceExpectedCost P J x -
          partitionObj (empiricalCellProb Dcell θs) (htheta θs) J x| ≤
        totalPerformanceError Dcell L_x L_θ (Metric.diam D) n_x β (Metric.diam 𝒳) r
          (htheta θs) θs) →
      maxSubsetProbError P Dcell θs ≤ δ →
      ∑ j : Fin K, empiricalCellProb Dcell θs j = 1 →
      (∀ Δ, δ < nonJumpMargin (empiricalCellProb Dcell θs) ε →
        (affinePPFeasibleSet 𝒳 (piLpCellImage Dcell) C D_mat b
          (fun j ↦ (htheta θs j).ofLp) (empiricalCellProb Dcell θs) ε).Nonempty →
        Metric.hausdorffDist
            (affinePPFeasibleSet 𝒳 (piLpCellImage Dcell) C D_mat b
              (fun j ↦ (htheta θs j).ofLp) (empiricalCellProb Dcell θs) ε)
            (affineRPFeasibleSet 𝒳 (piLpCellImage Dcell) C D_mat b
              (fun j ↦ (htheta θs j).ofLp) (empiricalCellProb Dcell θs) ε) ≤ Δ →
        chanceOptVal P 𝒳 J
            (minConstraint (fun h ↦ maxConstraint (affinePiLpRowConstraint C D_mat b h))) ε -
          partitionOptVal 𝒳 Dcell (empiricalCellProb Dcell θs) (htheta θs) J
            (fun h ↦ maxConstraint (affinePiLpRowConstraint C D_mat b h)) (ε - δ) ∈
          Set.Icc (-L_x * Δ -
            totalPerformanceError Dcell L_x L_θ (Metric.diam D) n_x β (Metric.diam 𝒳) r
              (htheta θs) θs)
            (totalPerformanceError Dcell L_x L_θ (Metric.diam D) n_x β (Metric.diam 𝒳) r
              (htheta θs) θs)) →
      Q θs) :
    1 - 3 * β ≤ (Measure.pi (fun _ : Fin N ↦ P)).real {θs | Q θs} := by
  obtain ⟨Good, hGood_prob, hGood⟩ := exists_good_continuity_event P 𝒳 hpart h𝒳_ne h𝒳_bdd hD_bdd
    hJlip hJmeas htheta (fun θs j ↦ hpart.cell_subset j (hhtheta_mem θs j))
    hδ0 hβ0 hβ1 hsample hr0 hrR
  refine hGood_prob.trans (measureReal_mono fun θs hθs ↦ ?_)
  obtain ⟨hcost, herr, hsum⟩ := hGood θs hθs
  exact hQ θs hcost herr hsum fun Δ hmargin hne hΔ ↦
    deterministic_affine_optVal_continuity P h𝒳_cl h𝒳_bdd hpart hD_bdd hbdd_cell hJlip
      C D_mat b (hhtheta_mem θs) hδ0.le hsum herr hcost hmargin hne hΔ

/-- **Repaired multi-mode (`Z ≥ 1`) affine polyhedral optimal-value continuity**: with
`P^N`-probability at least `1 - 3 * β`, whenever `δ < nonJumpMargin (empiricalCellProb Dcell θs) ε`
(`0 ≤ ε`) and each active mode piece at `ε` has nonempty tightened polytope and relaxed polytope
contained in `𝒳`, `chanceOptVal - partitionOptVal` lies in
`[- L_x * max_{k ∈ activeModePieces hp ε} (‖γ^k + τ^k‖₂ / σ(A^k)) - c, c]`. -/
theorem probabilistic_optimality_continuity_affine_stacked {N K Z n_c n_x n_θ : ℕ}
    [NeZero Z] [NeZero n_c] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (P : Measure (PiLp q (fun _ : Fin n_θ ↦ ℝ))) [IsProbabilityMeasure P]
    (hn : 0 < n_x)
    {𝒳 : Set (EuclideanSpace ℝ (Fin n_x))} (h𝒳_ne : 𝒳.Nonempty) (h𝒳_cl : IsClosed 𝒳)
    (h𝒳_bdd : IsBounded 𝒳)
    {Θ D : Set (PiLp q (fun _ : Fin n_θ ↦ ℝ))}
    {Dcell : Fin K → Set (PiLp q (fun _ : Fin n_θ ↦ ℝ))}
    (hpart : IsUncertaintyPartition P Θ D Dcell)
    (hD_bdd : IsBounded D) (hbdd_cell : ∀ j, IsBounded (Dcell j))
    {J : EuclideanSpace ℝ (Fin n_x) → PiLp q (fun _ : Fin n_θ ↦ ℝ) → ℝ} {L_x L_θ : ℝ}
    (hJlip : IsCostBiLipschitz 𝒳 D J L_x L_θ) (hJmeas : ∀ x ∈ 𝒳, Measurable (J x))
    (C : Fin Z → Matrix (Fin n_c) (Fin n_x) ℝ) (D_mat : Fin Z → Matrix (Fin n_c) (Fin n_θ) ℝ)
    (b : Fin Z → Fin n_c → ℝ)
    (htheta : (Fin N → PiLp q (fun _ : Fin n_θ ↦ ℝ)) → Fin K → PiLp q (fun _ : Fin n_θ ↦ ℝ))
    (hhtheta_mem : ∀ θs, ∀ j : Fin K, htheta θs j ∈ Dcell j)
    {ε δ β r : ℝ} (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hsample : HasSampleComplexity N K δ β) (hr0 : 0 < r) (hrR : r ≤ Metric.diam 𝒳) :
    1 - 3 * β ≤ (Measure.pi (fun _ : Fin N ↦ P)).real
      {θs |
        let hp := empiricalCellProb Dcell θs
        let htheta_raw : Fin K → Fin n_θ → ℝ := fun j ↦ (htheta θs j).ofLp
        let Dcell_raw := piLpCellImage Dcell
        δ < nonJumpMargin hp ε →
        (∀ k ∈ activeModePieces (Z := Z) hp ε,
          (polytopeTightSet (modePieceMatrix C k) (modePieceOffset D_mat b htheta_raw k)
            (modePieceTight Dcell_raw D_mat htheta_raw k)).Nonempty) →
        (∀ k ∈ activeModePieces (Z := Z) hp ε,
          polytopeRelaxSet (modePieceMatrix C k) (modePieceOffset D_mat b htheta_raw k)
            (modePieceRelax Dcell_raw D_mat htheta_raw k) ⊆ 𝒳) →
        (∃ hsum : ∑ j : Fin K, hp j = 1,
          let Δ := (activeModePieces (Z := Z) hp ε).sup' (activeModePieces_nonempty hsum hε)
            (fun k ↦ ‖WithLp.toLp 2 (modePieceRelax Dcell_raw D_mat htheta_raw k +
                modePieceTight Dcell_raw D_mat htheta_raw k)‖ /
              minSubmatrixSingularValue (modePieceMatrix C k))
          let c := totalPerformanceError Dcell L_x L_θ (Metric.diam D) n_x β (Metric.diam 𝒳) r
            (htheta θs) θs
          chanceOptVal P 𝒳 J
              (minConstraint (fun h ↦ maxConstraint (affinePiLpRowConstraint C D_mat b h))) ε -
            partitionOptVal 𝒳 Dcell hp (htheta θs) J
              (fun h ↦ maxConstraint (affinePiLpRowConstraint C D_mat b h)) (ε - δ) ∈
            Set.Icc (-L_x * Δ - c) c)} :=
  prob_affine_continuity_of_event P h𝒳_ne h𝒳_cl h𝒳_bdd hpart hD_bdd hbdd_cell hJlip hJmeas
    C D_mat b htheta hhtheta_mem hδ0 hβ0 hβ1 hsample hr0 hrR _
    fun θs _ _ hsum hcont hmargin hne_pieces hsub_pieces ↦ by
      refine ⟨hsum, hcont _ hmargin ?_
        (hausdorffDist_affine_stacked_le hn h𝒳_bdd
          (fun j ↦ nonempty_piLpCellImage (hpart.cell_nonempty j))
          (fun j ↦ isBounded_piLpCellImage (hbdd_cell j)) C D_mat b (fun j ↦ (htheta θs j).ofLp)
          (empiricalCellProb_nonneg Dcell θs) hsum hε hne_pieces hsub_pieces)⟩
      rw [affinePPFeasibleSet_eq_biUnion_activeModePieces 𝒳 (piLpCellImage Dcell) C D_mat b
        (fun j ↦ (htheta θs j).ofLp) (empiricalCellProb_nonneg Dcell θs) ε]
      obtain ⟨k₀, hk₀⟩ := activeModePieces_nonempty (Z := Z) hsum hε
      obtain ⟨x₀, hx₀⟩ := hne_pieces k₀ hk₀
      have hτγ₀ : 0 ≤ modePieceTight (piLpCellImage Dcell) D_mat (fun j ↦ (htheta θs j).ofLp) k₀ +
          modePieceRelax (piLpCellImage Dcell) D_mat (fun j ↦ (htheta θs j).ofLp) k₀ :=
        fun p ↦ affineTightening_add_affineRelaxation_nonneg D_mat (fun j ↦ (htheta θs j).ofLp)
          (nonempty_piLpCellImage (hpart.cell_nonempty p.1.1))
          (isBounded_piLpCellImage (hbdd_cell p.1.1)) (k₀.2 p.1) p.2
      exact ⟨x₀, mem_iUnion₂.mpr ⟨k₀, hk₀,
        hsub_pieces k₀ hk₀ (polytopeTightSet_subset_polytopeRelaxSet _ _ _ _ hτγ₀ hx₀), hx₀⟩⟩

/-- **Repaired single-mode (`Z = 1`) uniform-cell affine optimal-value continuity**: bounds
`chanceOptVal - partitionOptVal` in `[- L_x * (‖δ_max‖₂ / σ(C 0)) - c, c]` with `P^N`-probability
at least `1 - 3 * β`. -/
theorem probabilistic_optimality_continuity_affine_singleMode_uniform {N K n_c n_x n_θ : ℕ}
    [NeZero n_c] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (P : Measure (PiLp q (fun _ : Fin n_θ ↦ ℝ))) [IsProbabilityMeasure P]
    (hn : 0 < n_x)
    {𝒳 : Set (EuclideanSpace ℝ (Fin n_x))} (h𝒳_ne : 𝒳.Nonempty) (h𝒳_cl : IsClosed 𝒳)
    (h𝒳_bdd : IsBounded 𝒳)
    {Θ D : Set (PiLp q (fun _ : Fin n_θ ↦ ℝ))}
    {Dcell : Fin K → Set (PiLp q (fun _ : Fin n_θ ↦ ℝ))}
    (hpart : IsUncertaintyPartition P Θ D Dcell)
    (hD_bdd : IsBounded D) (hbdd_cell : ∀ j, IsBounded (Dcell j))
    {J : EuclideanSpace ℝ (Fin n_x) → PiLp q (fun _ : Fin n_θ ↦ ℝ) → ℝ} {L_x L_θ : ℝ}
    (hJlip : IsCostBiLipschitz 𝒳 D J L_x L_θ) (hJmeas : ∀ x ∈ 𝒳, Measurable (J x))
    (C : Fin 1 → Matrix (Fin n_c) (Fin n_x) ℝ) (D_mat : Fin 1 → Matrix (Fin n_c) (Fin n_θ) ℝ)
    (b : Fin 1 → Fin n_c → ℝ)
    (htheta : (Fin N → PiLp q (fun _ : Fin n_θ ↦ ℝ)) → Fin K → PiLp q (fun _ : Fin n_θ ↦ ℝ))
    (hhtheta_mem : ∀ θs, ∀ j : Fin K, htheta θs j ∈ Dcell j)
    (δ_max : (Fin N → PiLp q (fun _ : Fin n_θ ↦ ℝ)) → Fin n_c → ℝ)
    (hδ_max : ∀ θs j l,
      affineRelaxation (piLpCellImage Dcell) D_mat (fun k ↦ (htheta θs k).ofLp) j 0 l +
        affineTightening (piLpCellImage Dcell) D_mat (fun k ↦ (htheta θs k).ofLp) j 0 l ≤
        δ_max θs l)
    {ε δ β r : ℝ} (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hsample : HasSampleComplexity N K δ β) (hr0 : 0 < r) (hrR : r ≤ Metric.diam 𝒳) :
    1 - 3 * β ≤ (Measure.pi (fun _ : Fin N ↦ P)).real
      {θs |
        let hp := empiricalCellProb Dcell θs
        let htheta_raw : Fin K → Fin n_θ → ℝ := fun j ↦ (htheta θs j).ofLp
        let Dcell_raw := piLpCellImage Dcell
        δ < nonJumpMargin hp ε →
        (∀ J_k ∈ activeCellSubsets hp ε,
          (polytopeTightSet (singleModeStackedMatrix (C 0) J_k)
            (fun p ↦ -(D_mat 0 *ᵥ htheta_raw p.1.1) p.2 - b 0 p.2)
            (fun p ↦ affineTightening Dcell_raw D_mat htheta_raw p.1.1 0 p.2)).Nonempty) →
        (∀ J_k ∈ activeCellSubsets hp ε,
          polytopeRelaxSet (singleModeStackedMatrix (C 0) J_k)
            (fun p ↦ -(D_mat 0 *ᵥ htheta_raw p.1.1) p.2 - b 0 p.2)
            (fun p ↦ affineRelaxation Dcell_raw D_mat htheta_raw p.1.1 0 p.2) ⊆ 𝒳) →
        let c := totalPerformanceError Dcell L_x L_θ (Metric.diam D) n_x β (Metric.diam 𝒳) r
          (htheta θs) θs
        chanceOptVal P 𝒳 J
            (minConstraint (fun h ↦ maxConstraint (affinePiLpRowConstraint C D_mat b h))) ε -
          partitionOptVal 𝒳 Dcell hp (htheta θs) J
            (fun h ↦ maxConstraint (affinePiLpRowConstraint C D_mat b h)) (ε - δ) ∈
          Set.Icc
            (-L_x * (‖WithLp.toLp 2 (δ_max θs)‖ / minSubmatrixSingularValue (C 0)) - c) c} := by
  let _ : NeZero K := ⟨hpart.pos_cells.ne'⟩
  exact prob_affine_continuity_of_event P h𝒳_ne h𝒳_cl h𝒳_bdd hpart hD_bdd hbdd_cell hJlip hJmeas
    C D_mat b htheta hhtheta_mem hδ0 hβ0 hβ1 hsample hr0 hrR _
    fun θs _ _ hsum hcont hmargin hne_pieces hsub_pieces ↦
      hcont _ hmargin
        (affinePP_nonempty_of_singleMode_pieces (empiricalCellProb_nonneg Dcell θs) hsum hε
          (fun j ↦ nonempty_piLpCellImage (hpart.cell_nonempty j))
          (fun j ↦ isBounded_piLpCellImage (hbdd_cell j)) hne_pieces hsub_pieces)
        (hausdorffDist_affine_singleMode_uniform_le hn h𝒳_bdd
          (fun j ↦ nonempty_piLpCellImage (hpart.cell_nonempty j))
          (fun j ↦ isBounded_piLpCellImage (hbdd_cell j)) C D_mat b (fun j ↦ (htheta θs j).ofLp)
          (empiricalCellProb_nonneg Dcell θs) hsum hε (δ_max θs) (hδ_max θs) hne_pieces hsub_pieces)

/-- **Repaired single-mode (`Z = 1`) general cell-dependent affine optimal-value continuity**:
bounds `chanceOptVal - partitionOptVal` in
`[- L_x * (√(min n_x K) * max_j ‖γ^{(j)} + τ^{(j)}‖₂ / σ(C 0)) - c, c]` with `P^N`-probability at
least `1 - 3 * β`. -/
theorem probabilistic_optimality_continuity_affine_singleMode_general {N K n_c n_x n_θ : ℕ}
    [NeZero K] [NeZero n_c] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (P : Measure (PiLp q (fun _ : Fin n_θ ↦ ℝ))) [IsProbabilityMeasure P]
    (hn : 0 < n_x)
    {𝒳 : Set (EuclideanSpace ℝ (Fin n_x))} (h𝒳_ne : 𝒳.Nonempty) (h𝒳_cl : IsClosed 𝒳)
    (h𝒳_bdd : IsBounded 𝒳)
    {Θ D : Set (PiLp q (fun _ : Fin n_θ ↦ ℝ))}
    {Dcell : Fin K → Set (PiLp q (fun _ : Fin n_θ ↦ ℝ))}
    (hpart : IsUncertaintyPartition P Θ D Dcell)
    (hD_bdd : IsBounded D) (hbdd_cell : ∀ j, IsBounded (Dcell j))
    {J : EuclideanSpace ℝ (Fin n_x) → PiLp q (fun _ : Fin n_θ ↦ ℝ) → ℝ} {L_x L_θ : ℝ}
    (hJlip : IsCostBiLipschitz 𝒳 D J L_x L_θ) (hJmeas : ∀ x ∈ 𝒳, Measurable (J x))
    (C : Fin 1 → Matrix (Fin n_c) (Fin n_x) ℝ) (D_mat : Fin 1 → Matrix (Fin n_c) (Fin n_θ) ℝ)
    (b : Fin 1 → Fin n_c → ℝ)
    (htheta : (Fin N → PiLp q (fun _ : Fin n_θ ↦ ℝ)) → Fin K → PiLp q (fun _ : Fin n_θ ↦ ℝ))
    (hhtheta_mem : ∀ θs, ∀ j : Fin K, htheta θs j ∈ Dcell j)
    {ε δ β r : ℝ} (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hsample : HasSampleComplexity N K δ β) (hr0 : 0 < r) (hrR : r ≤ Metric.diam 𝒳) :
    1 - 3 * β ≤ (Measure.pi (fun _ : Fin N ↦ P)).real
      {θs |
        let hp := empiricalCellProb Dcell θs
        let htheta_raw : Fin K → Fin n_θ → ℝ := fun j ↦ (htheta θs j).ofLp
        let Dcell_raw := piLpCellImage Dcell
        δ < nonJumpMargin hp ε →
        (∀ J_k ∈ activeCellSubsets hp ε,
          (polytopeTightSet (singleModeStackedMatrix (C 0) J_k)
            (fun p ↦ -(D_mat 0 *ᵥ htheta_raw p.1.1) p.2 - b 0 p.2)
            (fun p ↦ affineTightening Dcell_raw D_mat htheta_raw p.1.1 0 p.2)).Nonempty) →
        (∀ J_k ∈ activeCellSubsets hp ε,
          polytopeRelaxSet (singleModeStackedMatrix (C 0) J_k)
            (fun p ↦ -(D_mat 0 *ᵥ htheta_raw p.1.1) p.2 - b 0 p.2)
            (fun p ↦ affineRelaxation Dcell_raw D_mat htheta_raw p.1.1 0 p.2) ⊆ 𝒳) →
        let Δ := Real.sqrt ((min n_x K : ℕ) : ℝ) *
          Finset.univ.sup' Finset.univ_nonempty (fun j : Fin K ↦
            ‖WithLp.toLp 2 (affineRelaxation Dcell_raw D_mat htheta_raw j 0 +
              affineTightening Dcell_raw D_mat htheta_raw j 0)‖) /
          minSubmatrixSingularValue (C 0)
        let c := totalPerformanceError Dcell L_x L_θ (Metric.diam D) n_x β (Metric.diam 𝒳) r
          (htheta θs) θs
        chanceOptVal P 𝒳 J
            (minConstraint (fun h ↦ maxConstraint (affinePiLpRowConstraint C D_mat b h))) ε -
          partitionOptVal 𝒳 Dcell hp (htheta θs) J
            (fun h ↦ maxConstraint (affinePiLpRowConstraint C D_mat b h)) (ε - δ) ∈
          Set.Icc (-L_x * Δ - c) c} :=
  prob_affine_continuity_of_event P h𝒳_ne h𝒳_cl h𝒳_bdd hpart hD_bdd hbdd_cell hJlip hJmeas
    C D_mat b htheta hhtheta_mem hδ0 hβ0 hβ1 hsample hr0 hrR _
    fun θs _ _ hsum hcont hmargin hne_pieces hsub_pieces ↦
      hcont _ hmargin
        (affinePP_nonempty_of_singleMode_pieces (empiricalCellProb_nonneg Dcell θs) hsum hε
          (fun j ↦ nonempty_piLpCellImage (hpart.cell_nonempty j))
          (fun j ↦ isBounded_piLpCellImage (hbdd_cell j)) hne_pieces hsub_pieces)
        (hausdorffDist_affine_singleMode_general_le hn h𝒳_bdd
          (fun j ↦ nonempty_piLpCellImage (hpart.cell_nonempty j))
          (fun j ↦ isBounded_piLpCellImage (hbdd_cell j)) C D_mat b (fun j ↦ (htheta θs j).ofLp)
          (empiricalCellProb_nonneg Dcell θs) hsum hε hne_pieces hsub_pieces)

/-- **Unconditional a priori single-mode (`Z = 1`) probabilistic optimal-value continuity**: when
`0 ≤ ε < 1`, `2 * δ < nonJumpMargin (fun j ↦ P.real (Dcell j)) ε`, some `x₀ ∈ 𝒳` robustly satisfies
`affineBranchVec C D_mat b 0 x₀ θ.ofLp ≤ 0` across `D`, and every single-cell relaxed polyhedron
lies in `𝒳`, the interval bound holds unconditionally with `P^N`-probability at least `1 - 3 * β`.
-/
theorem probabilistic_optimality_continuity_affine_singleMode_aPriori {N K n_c n_x n_θ : ℕ}
    [NeZero K] [NeZero n_c] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (P : Measure (PiLp q (fun _ : Fin n_θ ↦ ℝ))) [IsProbabilityMeasure P]
    (hn : 0 < n_x)
    {𝒳 : Set (EuclideanSpace ℝ (Fin n_x))} (h𝒳_cl : IsClosed 𝒳) (h𝒳_bdd : IsBounded 𝒳)
    {Θ D : Set (PiLp q (fun _ : Fin n_θ ↦ ℝ))}
    {Dcell : Fin K → Set (PiLp q (fun _ : Fin n_θ ↦ ℝ))}
    (hpart : IsUncertaintyPartition P Θ D Dcell)
    (hD_bdd : IsBounded D) (hbdd_cell : ∀ j, IsBounded (Dcell j))
    {J : EuclideanSpace ℝ (Fin n_x) → PiLp q (fun _ : Fin n_θ ↦ ℝ) → ℝ} {L_x L_θ : ℝ}
    (hJlip : IsCostBiLipschitz 𝒳 D J L_x L_θ) (hJmeas : ∀ x ∈ 𝒳, Measurable (J x))
    (C : Fin 1 → Matrix (Fin n_c) (Fin n_x) ℝ) (D_mat : Fin 1 → Matrix (Fin n_c) (Fin n_θ) ℝ)
    (b : Fin 1 → Fin n_c → ℝ)
    (htheta : (Fin N → PiLp q (fun _ : Fin n_θ ↦ ℝ)) → Fin K → PiLp q (fun _ : Fin n_θ ↦ ℝ))
    (hhtheta_mem : ∀ θs, ∀ j : Fin K, htheta θs j ∈ Dcell j)
    (hrob : ∃ x₀ ∈ 𝒳, ∀ θ ∈ D, affineBranchVec C D_mat b 0 x₀ θ.ofLp ≤ 0)
    (hcell_relax_sub : ∀ θs, ∀ j : Fin K,
      {x : EuclideanSpace ℝ (Fin n_x) |
        C 0 *ᵥ x.ofLp + D_mat 0 *ᵥ (htheta θs j).ofLp + b 0 ≤
          affineRelaxation (piLpCellImage Dcell) D_mat (fun k ↦ (htheta θs k).ofLp) j 0} ⊆ 𝒳)
    {ε δ β r : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hδ0 : 0 < δ)
    (hmargin : 2 * δ < nonJumpMargin (fun j ↦ P.real (Dcell j)) ε)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hsample : HasSampleComplexity N K δ β) (hr0 : 0 < r) (hrR : r ≤ Metric.diam 𝒳) :
    1 - 3 * β ≤ (Measure.pi (fun _ : Fin N ↦ P)).real
      {θs |
        let hp := empiricalCellProb Dcell θs
        let htheta_raw : Fin K → Fin n_θ → ℝ := fun j ↦ (htheta θs j).ofLp
        let Dcell_raw := piLpCellImage Dcell
        let Δ := Real.sqrt ((min n_x K : ℕ) : ℝ) *
          Finset.univ.sup' Finset.univ_nonempty (fun j : Fin K ↦
            ‖WithLp.toLp 2 (affineRelaxation Dcell_raw D_mat htheta_raw j 0 +
              affineTightening Dcell_raw D_mat htheta_raw j 0)‖) /
          minSubmatrixSingularValue (C 0)
        let c := totalPerformanceError Dcell L_x L_θ (Metric.diam D) n_x β (Metric.diam 𝒳) r
          (htheta θs) θs
        chanceOptVal P 𝒳 J
            (minConstraint (fun h ↦ maxConstraint (affinePiLpRowConstraint C D_mat b h))) ε -
          partitionOptVal 𝒳 Dcell hp (htheta θs) J
            (fun h ↦ maxConstraint (affinePiLpRowConstraint C D_mat b h)) (ε - δ) ∈
          Set.Icc (-L_x * Δ - c) c} := by
  obtain ⟨x₀, hx₀_X, hx₀_rob⟩ := hrob
  exact prob_affine_continuity_of_event P ⟨x₀, hx₀_X⟩ h𝒳_cl h𝒳_bdd hpart hD_bdd hbdd_cell
    hJlip hJmeas C D_mat b htheta hhtheta_mem hδ0 hβ0 hβ1 hsample hr0 hrR _
    fun θs _ herr hsum hcont ↦ by
      have hemp_margin := nonJumpMargin_empirical_gt_of_maxSubsetProbError_le P Dcell hmargin herr
      have hne_raw : ∀ j, (piLpCellImage Dcell j).Nonempty :=
        fun j ↦ nonempty_piLpCellImage (hpart.cell_nonempty j)
      have hbdd_raw : ∀ j, IsBounded (piLpCellImage Dcell j) :=
        fun j ↦ isBounded_piLpCellImage (hbdd_cell j)
      have hne_pieces : ∀ J_k ∈ activeCellSubsets (empiricalCellProb Dcell θs) ε,
          (polytopeTightSet (singleModeStackedMatrix (C 0) J_k)
            (fun p ↦ -(D_mat 0 *ᵥ (htheta θs p.1.1).ofLp) p.2 - b 0 p.2)
            (fun p ↦ affineTightening (piLpCellImage Dcell) D_mat
              (fun k ↦ (htheta θs k).ofLp) p.1.1 0 p.2)).Nonempty := by
        intro J_k _; refine ⟨x₀, fun ⟨j, l⟩ ↦ ?_⟩
        have htight_j : C 0 *ᵥ x₀.ofLp + D_mat 0 *ᵥ (htheta θs j.1).ofLp + b 0 ≤
            -affineTightening (piLpCellImage Dcell) D_mat (fun k ↦ (htheta θs k).ofLp) j.1 0 := by
          rw [← forall_affineBranchVec_le_zero_iff C D_mat b (fun k ↦ (htheta θs k).ofLp)
            (hne_raw j.1) (hbdd_raw j.1) 0 x₀]
          rintro _ ⟨θ, hθ, rfl⟩; exact hx₀_rob θ (hpart.cell_subset j.1 hθ)
        have hjl := htight_j l
        have hm : (singleModeStackedMatrix (C 0) J_k *ᵥ x₀.ofLp) (j, l) = (C 0 *ᵥ x₀.ofLp) l := rfl
        simp only [hm, Pi.sub_apply, Pi.add_apply, Pi.neg_apply] at hjl ⊢; linarith
      have hsub_pieces : ∀ J_k ∈ activeCellSubsets (empiricalCellProb Dcell θs) ε,
          polytopeRelaxSet (singleModeStackedMatrix (C 0) J_k)
            (fun p ↦ -(D_mat 0 *ᵥ (htheta θs p.1.1).ofLp) p.2 - b 0 p.2)
            (fun p ↦ affineRelaxation (piLpCellImage Dcell) D_mat
              (fun k ↦ (htheta θs k).ofLp) p.1.1 0 p.2) ⊆ 𝒳 := by
        intro J_k hJ_k x hx
        have hJ_sum := mem_activeCellSubsets_iff.mp hJ_k
        have hJ_ne : J_k.Nonempty := by
          by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
          rw [hempty, Finset.sum_empty] at hJ_sum; linarith
        obtain ⟨j₀, hj₀⟩ := hJ_ne
        refine hcell_relax_sub θs j₀ fun l ↦ ?_
        have hxl := hx (⟨j₀, hj₀⟩, l)
        have hm : (singleModeStackedMatrix (C 0) J_k *ᵥ x.ofLp) (⟨j₀, hj₀⟩, l) =
            (C 0 *ᵥ x.ofLp) l := rfl
        simp only [hm, Pi.add_apply] at hxl ⊢; linarith
      exact hcont _ hemp_margin
        (affinePP_nonempty_of_singleMode_pieces (empiricalCellProb_nonneg Dcell θs) hsum hε0
          hne_raw hbdd_raw hne_pieces hsub_pieces)
        (hausdorffDist_affine_singleMode_general_le hn h𝒳_bdd hne_raw hbdd_raw C D_mat b
          (fun j ↦ (htheta θs j).ofLp) (empiricalCellProb_nonneg Dcell θs) hsum hε0
          hne_pieces hsub_pieces)

end OptimalContinuity

end Papers.arxiv_2505_20927
