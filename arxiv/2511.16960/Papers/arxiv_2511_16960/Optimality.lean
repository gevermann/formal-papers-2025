module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shibshankar Dey, Sanjay Mehrotra, Anirudh
   Subramanyam, "On Solving Chance-Constrained Models with Gaussian Mixture Distribution",
   arXiv:2511.16960, https://arxiv.org/abs/2511.16960v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_16960.BreakpointComplexity
public import Papers.arxiv_2511_16960.PwlOuterModel
public import Papers.arxiv_2511_16960.PwlInnerModel
public import Papers.arxiv_2511_16960.ValueContinuity

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Convergence and Breakpoint-Complexity Optimality Guarantees (Theorem 2)

This module formalizes the uniform score lower bound, breakpoint clamping inclusions for PWL-O and
PWL-I, compactness and optimal attainment of both piecewise-linear relaxations/restrictions, and
**Theorem 2** together with its `τ̂`-optimality corollary
(L1103–L1104) from Section 3.3 of Dey, Mehrotra, and Subramanyam, *On Solving Chance-Constrained
Models with Gaussian Mixture Distribution* (`arXiv:2511.16960v1`).

## Main declarations

- `Papers.arxiv_2511_16960.exists_score_lowerBound_on_feasibleSet_of_ge`: uniform lower bound on
  the standardized component scores `(b - ⟪μ_k, x⟫) / √(xᵀ Σ_k x)` over `P(θ') \ {0}` for all
  `θ' ≥ θ`.
- `Papers.arxiv_2511_16960.feasibleSet_subset_pwlOuterFeasibleSet_of_barPhi_eq_one`,
  `Papers.arxiv_2511_16960.pwlOuterFeasibleSet_subset_feasibleSet`,
  `Papers.arxiv_2511_16960.feasibleSet_add_subset_pwlInnerFeasibleSet`: clamping containment
  relations `P(θ + τ) ⊆ PWL-I(θ) ⊆ P(θ) ⊆ PWL-O(θ) ⊆ P(θ - τ)`.
- `Papers.arxiv_2511_16960.isCompact_pwlOuterFeasibleSet`,
  `Papers.arxiv_2511_16960.isCompact_pwlInnerFeasibleSet`,
  `Papers.arxiv_2511_16960.exists_isMinOn_pwlOuterFeasibleSet`,
  `Papers.arxiv_2511_16960.exists_isMinOn_pwlInnerFeasibleSet`: compactness and global minimum
  attainment for PWL-O and PWL-I.
- `Papers.arxiv_2511_16960.theorem2_convergence_and_complexity`,
  `corollary_tau_optimal_approx`: **Theorem 2** and its `τ̂`-optimality corollary (L1103–L1104).

## Source correspondence

Anchored to `INFORMS-IJOC-Template.tex` (`arXiv:2511.16960v1`):
- Theorem 2 `\label{thm:convergence-outer}` (L1086–L1094, proof L1096–L1102).
- Corollary (L1103–L1104).

## Formalization Notes

Theorem 2 in the source preprint leaves implicit two technical conditions required for the
convergence proof: `τ ≤ ρ` (so `P(θ + τ)` is nonempty and PWL-I is feasible) and domain bounds
`zLo, zHi` covering all component scores `(b - ⟪μ_k, x⟫) / √(xᵀ Σ_k x)` (or upper clamping with
`\bar{\Phi}(zHi) = 1` together with a uniform lower bound `zLo`). The formalization establishes the
uniform lower bound from Assumptions 1 and 3 plus compactness of `X`, clamps upper scores at `zHi`,
and enforces `τ ≤ ρ` from Assumption 2.
-/

public section

noncomputable section

open Convexity Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal InnerProductSpace RealInnerProductSpace Matrix Topology

namespace Papers.arxiv_2511_16960

/-! ### 1. Uniform Score Lower Bound on `P(θ') \ {0}` -/

private lemma quadStd_continuous {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (quadStd S) := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) S
  have hq : Continuous (quadForm S) := by
    have hfun : quadForm S = fun x ↦ ⟪x, T x⟫_ℝ := by
      ext x; rw [quadForm_def, Matrix.toEuclideanCLM_apply]
    rw [hfun]
    exact continuous_id.inner T.continuous
  rw [show quadStd S = fun x ↦ Real.sqrt (quadForm S x) from funext (quadStd_def S)]
  exact hq.sqrt

private lemma continuous_sum_fin {K : ℕ} {α : Type*} [TopologicalSpace α]
    (f : Fin K → α → ℝ) (hf : ∀ k, Continuous (f k)) :
    Continuous fun x ↦ ∑ k : Fin K, f k x := by
  have hs : ∀ s : Finset (Fin K), Continuous fun x ↦ ∑ k ∈ s, f k x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s has ih =>
      simp only [Finset.sum_insert has]
      exact (hf a).add ih
  exact hs Finset.univ

private lemma exists_pos_disjoint_closedBall_feasibleSet_of_b_le_zero {n K : ℕ}
    (P : GmmChanceConstrainedProblem n K) (hX : IsCompact P.X) (hpos : AssumptionPosDef P)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hz : AssumptionZeroInfeasible P θ)
    (hb : P.b ≤ 0) :
    ∃ δ > 0, feasibleSet P θ ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ = ∅ := by
  rcases eq_or_lt_of_le hb with hb0 | hb_neg
  · exact (assumptionZeroInfeasible_iff P θ).mp hz hb0
  · have hx0 : (0 : EuclideanSpace ℝ (Fin n)) ∉ feasibleSet P θ :=
      zero_not_mem_feasibleSet_of_b_neg P hθ0 hb_neg
    have hclosed : IsClosed (feasibleSet P θ) :=
      isClosed_feasibleSet P hX.isClosed hpos hθ1 hz θ
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl 0 hx0
    refine ⟨r / 2, half_pos hr, Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hx_feas, hx_ball⟩ ↦ ?_⟩
    exact hball (Metric.closedBall_subset_ball (half_lt_self hr) hx_ball) hx_feas

/-- Under `IsCompact P.X`, `AssumptionPosDef P`, `0 < θ ≤ 1`, and `AssumptionZeroInfeasible P θ`,
there exists a uniform lower bound `zStar` on `compScore P.b (P.mu k) (P.Sigma k) x` over all
`θ' ≥ θ`, `x ∈ feasibleSet P θ' \ {0}`, and `k : Fin K`. -/
theorem exists_score_lowerBound_on_feasibleSet_of_ge {n K : ℕ}
    (P : GmmChanceConstrainedProblem n K) (hX : IsCompact P.X) (hpos : AssumptionPosDef P)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hz : AssumptionZeroInfeasible P θ) :
    ∃ zStar : ℝ, ∀ θ' : ℝ, θ ≤ θ' → ∀ x ∈ feasibleSet P θ', x ≠ 0 → ∀ k : Fin K,
      zStar ≤ compScore P.b (P.mu k) (P.Sigma k) x := by
  classical
  have hpos' := (assumptionPosDef_iff P).mp hpos
  have hK_ne : Nonempty (Fin K) := P.weights.nonempty
  let _ : Nonempty (Fin K) := hK_ne
  obtain ⟨R₀, hR₀⟩ := hX.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let R : ℝ := max R₀ 0
  have hR_nn : 0 ≤ R := le_max_right _ _
  have hx_norm_le : ∀ x ∈ P.X, ‖x‖ ≤ R := fun x hx ↦ by
    have hxR : ‖x‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hx
    exact hxR.trans (le_max_left _ _)
  let Mμ : ℝ := Finset.univ.sup' Finset.univ_nonempty fun k : Fin K ↦ ‖P.mu k‖
  have hMμ_nn : 0 ≤ Mμ := by
    obtain ⟨k0⟩ := hK_ne
    exact (norm_nonneg _).trans (Finset.le_sup' (fun k : Fin K ↦ ‖P.mu k‖) (Finset.mem_univ k0))
  have hmu_le : ∀ k : Fin K, ‖P.mu k‖ ≤ Mμ := fun k ↦
    Finset.le_sup' (fun j : Fin K ↦ ‖P.mu j‖) (Finset.mem_univ k)
  have hc_ex : ∀ k : Fin K, ∃ c > 0, ∀ x : EuclideanSpace ℝ (Fin n),
      c * ‖x‖ ≤ quadStd (P.Sigma k) x := fun k ↦ exists_pos_mul_norm_le_quadStd (hpos' k)
  choose c hc_pos hc_le using hc_ex
  let cMin : ℝ := Finset.univ.inf' Finset.univ_nonempty c
  have hcMin_pos : 0 < cMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hc_pos k
  have hcMin_le : ∀ (k : Fin K) (x : EuclideanSpace ℝ (Fin n)),
      cMin * ‖x‖ ≤ quadStd (P.Sigma k) x := fun k x ↦ by
    have hck : cMin ≤ c k := Finset.inf'_le c (Finset.mem_univ k)
    exact (mul_le_mul_of_nonneg_right hck (norm_nonneg x)).trans (hc_le k x)
  let B : ℝ := |P.b| + Mμ * R
  have hB_nn : 0 ≤ B := by positivity
  have hnum_ge : ∀ (k : Fin K) {x : EuclideanSpace ℝ (Fin n)},
      x ∈ P.X → -B ≤ P.b - ⟪P.mu k, x⟫_ℝ := fun k x hx ↦ by
    have hcs : |⟪P.mu k, x⟫_ℝ| ≤ Mμ * R :=
      (abs_real_inner_le_norm (P.mu k) x).trans
        (mul_le_mul (hmu_le k) (hx_norm_le x hx) (norm_nonneg x) hMμ_nn)
    have h1 := (abs_le.mp hcs).2
    have h2 := neg_abs_le P.b
    linarith
  by_cases hb_pos : 0 < P.b
  · let r₀ : ℝ := P.b / (2 * (Mμ + 1))
    have hr₀_pos : 0 < r₀ := by positivity
    let zStar : ℝ := -B / (cMin * r₀)
    refine ⟨zStar, fun θ' hθ' x hx hx0 k ↦ ?_⟩
    have hxX : x ∈ P.X := ((mem_feasibleSet_iff P θ' x).mp hx).1
    have hstd_pos : 0 < quadStd (P.Sigma k) x := quadStd_pos_of_posDef (hpos' k) hx0
    by_cases hnorm : ‖x‖ ≤ r₀
    · have hinner : |⟪P.mu k, x⟫_ℝ| ≤ P.b / 2 := by
        calc |⟪P.mu k, x⟫_ℝ| ≤ ‖P.mu k‖ * ‖x‖ := abs_real_inner_le_norm (P.mu k) x
          _ ≤ (Mμ + 1) * ‖x‖ :=
            mul_le_mul_of_nonneg_right ((hmu_le k).trans (by linarith)) (norm_nonneg _)
          _ ≤ (Mμ + 1) * r₀ := mul_le_mul_of_nonneg_left hnorm (by positivity)
          _ = P.b / 2 := by simp only [r₀]; field_simp
      have hnum_pos : 0 ≤ P.b - ⟪P.mu k, x⟫_ℝ := by linarith [(abs_le.mp hinner).2]
      have hzStar_np : zStar ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hB_nn)
        (mul_pos hcMin_pos hr₀_pos).le
      exact hzStar_np.trans (by rw [compScore_def]; exact div_nonneg hnum_pos hstd_pos.le)
    · have hr₀_le : r₀ ≤ ‖x‖ := (not_le.mp hnorm).le
      have hden_ge : cMin * r₀ ≤ quadStd (P.Sigma k) x :=
        (mul_le_mul_of_nonneg_left hr₀_le hcMin_pos.le).trans (hcMin_le k x)
      have hdiv_B : B / quadStd (P.Sigma k) x ≤ B / (cMin * r₀) :=
        div_le_div_of_nonneg_left hB_nn (mul_pos hcMin_pos hr₀_pos) hden_ge
      have hneg_div : zStar ≤ (-B) / quadStd (P.Sigma k) x := by
        rw [show zStar = -(B / (cMin * r₀)) by simp only [zStar]; ring,
          show (-B) / quadStd (P.Sigma k) x = -(B / quadStd (P.Sigma k) x) by ring]
        linarith
      rw [compScore_def]
      exact hneg_div.trans (div_le_div_of_nonneg_right (hnum_ge k hxX) hstd_pos.le)
  · have hb_le : P.b ≤ 0 := not_lt.mp hb_pos
    obtain ⟨δ, hδ_pos, hempty⟩ :=
      exists_pos_disjoint_closedBall_feasibleSet_of_b_le_zero P hX hpos hθ0 hθ1 hz hb_le
    let zStar : ℝ := -B / (cMin * δ)
    refine ⟨zStar, fun θ' hθ' x hx hx0 k ↦ ?_⟩
    have hx_θ : x ∈ feasibleSet P θ := feasibleSet_antitone P hθ' hx
    have hxX : x ∈ P.X := ((mem_feasibleSet_iff P θ x).mp hx_θ).1
    have hx_notin : x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ := by
      intro hxball
      have hmem : x ∈ feasibleSet P θ ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ :=
        ⟨hx_θ, hxball⟩
      rw [hempty] at hmem
      exact hmem
    have hδ_le : δ ≤ ‖x‖ :=
      (not_le.mp (by simpa [Metric.mem_closedBall, dist_zero_right] using hx_notin)).le
    have hstd_pos : 0 < quadStd (P.Sigma k) x := quadStd_pos_of_posDef (hpos' k) hx0
    have hden_ge : cMin * δ ≤ quadStd (P.Sigma k) x :=
      (mul_le_mul_of_nonneg_left hδ_le hcMin_pos.le).trans (hcMin_le k x)
    have hdiv_B : B / quadStd (P.Sigma k) x ≤ B / (cMin * δ) :=
      div_le_div_of_nonneg_left hB_nn (mul_pos hcMin_pos hδ_pos) hden_ge
    have hneg_div : zStar ≤ (-B) / quadStd (P.Sigma k) x := by
      rw [show zStar = -(B / (cMin * δ)) by simp only [zStar]; ring,
        show (-B) / quadStd (P.Sigma k) x = -(B / quadStd (P.Sigma k) x) by ring]
      linarith
    rw [compScore_def]
    exact hneg_div.trans (div_le_div_of_nonneg_right (hnum_ge k hxX) hstd_pos.le)

/-! ### 2. Clamping Feasibility Inclusions and Compactness / Optimal Attainment -/

private lemma zPos_last_le_of_barPhi_eq_one {L R : ℕ} (B : ValidBreakpoints L R) {zHi : ℝ}
    (hone : barPhi B zHi = 1) : B.zPos (Fin.last R) ≤ zHi := by
  by_contra hlt
  have hle : barPhi B zHi ≤ barPhi B (B.zPos (Fin.last R)) :=
    monotone_barPhi B (not_le.mp hlt).le
  linarith [barPhi_at_zPos_last_lt_one B]

/-- Upper-clamped outer feasibility inclusion (`P(θ) ⊆ pwlOuterFeasibleSet P B zLo zHi θ`)
requiring only a uniform lower score bound `zLo` and `barPhi B zHi = 1` (no upper score bound). -/
theorem feasibleSet_subset_pwlOuterFeasibleSet_of_barPhi_eq_one {n K L R : ℕ}
    (P : GmmChanceConstrainedProblem n K) (B : ValidBreakpoints L R)
    (hpos : AssumptionPosDef P) {zLo zHi θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hzLo : zLo ≤ B.zNeg (Fin.last L)) (hzHi_one : barPhi B zHi = 1) (hz_ord : zLo ≤ zHi)
    (hzLo_bd : ∀ x ∈ feasibleSet P θ, x ≠ 0 → ∀ k : Fin K,
      zLo ≤ compScore P.b (P.mu k) (P.Sigma k) x) :
    feasibleSet P θ ⊆ pwlOuterFeasibleSet P B zLo zHi θ := by
  have hzHi : B.zPos (Fin.last R) ≤ zHi := zPos_last_le_of_barPhi_eq_one B hzHi_one
  have hpos' := (assumptionPosDef_iff P).mp hpos
  have hw_sum : ∑ k : Fin K, (P.weights.weights k : ℝ) = 1 := by
    exact_mod_cast P.weights.total_of_fintype
  intro x hx
  rw [mem_pwlOuterFeasibleSet_iff_exists_barPhi P B hzLo hzHi θ x]
  obtain ⟨hxX, hxP⟩ := (mem_feasibleSet_iff P θ x).mp hx
  by_cases hx0 : x = 0
  · subst hx0
    have hb_nn : 0 ≤ P.b := by
      by_contra hb_neg
      have hzero : gmmProb P 0 = 0 := by simp [gmmProb_def, compProb_zero, not_le.mp hb_neg]
      linarith
    refine ⟨fun _ ↦ zHi, fun _ ↦ θ, fun _ ↦ 0, hxX, ?_, fun _ ↦ ⟨hθ0.le, hθ1.le⟩,
      fun _ ↦ le_rfl, fun _ ↦ ⟨hz_ord, le_rfl⟩, fun _ ↦ by rw [hzHi_one]; exact hθ1.le,
      fun _ ↦ by simp [hb_nn], fun _ ↦ by simp⟩
    exact ge_of_eq <| by rw [← Finset.sum_mul, hw_sum, one_mul]
  · let s : Fin K → ℝ := fun k ↦ compScore P.b (P.mu k) (P.Sigma k) x
    let z : Fin K → ℝ := fun k ↦ min (s k) zHi
    let ζ : Fin K → ℝ := fun k ↦ cdf (gaussianReal 0 1) (s k)
    let lam : Fin K → ℝ := fun k ↦ quadStd (P.Sigma k) x
    refine ⟨z, ζ, lam, hxX, ?_, fun k ↦ ⟨cdf_nonneg _ _, cdf_le_one _ _⟩,
      fun k ↦ quadStd_nonneg _ _, fun k ↦ ⟨le_min (hzLo_bd x hx hx0 k) hz_ord, min_le_right _ _⟩,
      fun k ↦ ?_, fun k ↦ ?_, fun k ↦ (quadStd_sq_of_posSemidef (hpos' k).posSemidef x).symm⟩
    · simpa [gmmProb_def, compProb_of_ne_zero _ _ _ hx0, compScore_def, s, ζ] using hxP
    · by_cases hsz : s k ≤ zHi
      · simp only [z, min_eq_left hsz, ζ]
        exact cdf_le_barPhi B (s k)
      · simp only [z, min_eq_right (not_le.mp hsz).le, hzHi_one, ζ]
        exact cdf_le_one _ _
    · have hlam_pos : 0 < lam k := quadStd_pos_of_posDef (hpos' k) hx0
      have hmul_le : z k * lam k ≤ s k * lam k :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hlam_pos.le
      have hsk : s k * lam k = P.b - ⟪P.mu k, x⟫_ℝ := by
        simp only [s, lam, compScore_def, div_mul_cancel₀ _ hlam_pos.ne']
      linarith

/-- Outer PWL relaxation inclusion: if `0 ≤ τ` and `∀ z, barPhi B z - Φ(z) ≤ τ`, then every
feasible point of PWL-O belongs to `feasibleSet P (θ - τ)`. -/
theorem pwlOuterFeasibleSet_subset_feasibleSet {n K L R : ℕ}
    (P : GmmChanceConstrainedProblem n K) (B : ValidBreakpoints L R)
    (hpos : AssumptionPosDef P) {zLo zHi θ τ : ℝ} (hτ : 0 ≤ τ)
    (herr : ∀ z : ℝ, barPhi B z - cdf (gaussianReal 0 1) z ≤ τ) :
    pwlOuterFeasibleSet P B zLo zHi θ ⊆ feasibleSet P (θ - τ) := by
  have hpos' := (assumptionPosDef_iff P).mp hpos
  have hw_sum : ∑ k : Fin K, (P.weights.weights k : ℝ) = 1 := by
    exact_mod_cast P.weights.total_of_fintype
  intro x hx
  rw [mem_pwlOuterFeasibleSet_iff] at hx
  rcases hx with ⟨z, ζ, lam, α, t, y, hfeas⟩
  rw [pwlOuterFeasible_def] at hfeas
  rcases hfeas with ⟨hxX, hsum, hζ01, hlam_nn, hH, hbil, hquad⟩
  refine (mem_feasibleSet_iff P (θ - τ) x).mpr ⟨hxX, ?_⟩
  by_cases hx0 : x = 0
  · subst hx0
    have hK_ne : Nonempty (Fin K) := P.weights.nonempty
    have hlam0 : ∀ k, lam k = 0 := fun k ↦ by
      have hsq : (lam k) ^ 2 = 0 := by simpa using (hquad k).symm
      exact sq_eq_zero_iff.mp hsq
    obtain ⟨k0⟩ := hK_ne
    have hb_nn : 0 ≤ P.b := by simpa [hlam0 k0] using hbil k0
    have hθ_le1 : θ ≤ 1 := calc
      θ ≤ ∑ k : Fin K, (P.weights.weights k : ℝ) * ζ k := hsum
      _ ≤ ∑ k : Fin K, (P.weights.weights k : ℝ) * 1 :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hζ01 k).2
          (P.weights.weights k).coe_nonneg
      _ = 1 := by simpa using hw_sum
    have hp1 : gmmProb P 0 = 1 := by simp [gmmProb_def, compProb_zero, hb_nn, hw_sum]
    linarith
  · have hlam_pos : ∀ k, 0 < lam k := fun k ↦ by
      have hqpos : 0 < quadForm (P.Sigma k) x := quadForm_pos_of_posDef (hpos' k) hx0
      have hsq_pos : 0 < (lam k) ^ 2 := by linarith [hquad k]
      exact lt_of_le_of_ne (hlam_nn k) fun h ↦ by simp [← h] at hsq_pos
    have hlam_eq : ∀ k, lam k = quadStd (P.Sigma k) x := fun k ↦ by
      have hsq : (lam k) ^ 2 = (quadStd (P.Sigma k) x) ^ 2 := by
        rw [← hquad k, quadStd_sq_of_posSemidef (hpos' k).posSemidef x]
      nlinarith [hlam_nn k, quadStd_nonneg (P.Sigma k) x]
    have hz_le : ∀ k, z k ≤ compScore P.b (P.mu k) (P.Sigma k) x := fun k ↦ by
      rw [compScore_def, ← hlam_eq k]
      exact (le_div_iff₀ (hlam_pos k)).mpr (hbil k)
    have hmono := (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
    have hprob_add : θ ≤ gmmProb P x + τ := calc
      θ ≤ ∑ k : Fin K, (P.weights.weights k : ℝ) * ζ k := hsum
      _ ≤ ∑ k : Fin K, (P.weights.weights k : ℝ) * barPhi B (z k) :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hH k).le_barPhi
          (P.weights.weights k).coe_nonneg
      _ ≤ ∑ k : Fin K, (P.weights.weights k : ℝ) * (cdf (gaussianReal 0 1) (z k) + τ) :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (by linarith [herr (z k)])
          (P.weights.weights k).coe_nonneg
      _ ≤ ∑ k : Fin K, (P.weights.weights k : ℝ) *
            (compProb P.b (P.mu k) (P.Sigma k) x + τ) :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (by
          rw [compProb_of_ne_zero _ _ _ hx0, ← compScore_def]
          exact add_le_add (hmono (hz_le k)) le_rfl) (P.weights.weights k).coe_nonneg
      _ = gmmProb P x + τ := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw_sum, one_mul, gmmProb_def]
    linarith

/-- Clamped inner feasibility inclusion: under `0 < θ`, `0 ≤ τ`, `θ + τ ≤ 1`, uniform lower score
bound `zLo` on `P(θ + τ) \ {0}`, and `1 - Φ(B.zPos (Fin.last R)) ≤ τ` with
`Φ(z) - \underline{\Phi}(z) ≤ τ`, we have `P(θ + τ) ⊆ pwlInnerFeasibleSet P B zLo zHi θ`. -/
theorem feasibleSet_add_subset_pwlInnerFeasibleSet {n K L R : ℕ}
    (P : GmmChanceConstrainedProblem n K) (B : ValidBreakpoints L R)
    (hpos : AssumptionPosDef P) {zLo zHi θ τ : ℝ} (hθ0 : 0 < θ) (hτ : 0 ≤ τ)
    (hθτ : θ + τ ≤ 1) (hzLo : zLo ≤ B.zNeg (Fin.last L)) (hzHi : B.zPos (Fin.last R) ≤ zHi)
    (hz_ord : zLo ≤ zHi) (htailR : 1 - cdf (gaussianReal 0 1) (B.zPos (Fin.last R)) ≤ τ)
    (herr : ∀ z : ℝ, cdf (gaussianReal 0 1) z - underPhi B z ≤ τ)
    (hzLo_bd : ∀ x ∈ feasibleSet P (θ + τ), x ≠ 0 → ∀ k : Fin K,
      zLo ≤ compScore P.b (P.mu k) (P.Sigma k) x) :
    feasibleSet P (θ + τ) ⊆ pwlInnerFeasibleSet P B zLo zHi θ := by
  have hpos' := (assumptionPosDef_iff P).mp hpos
  have hw_sum : ∑ k : Fin K, (P.weights.weights k : ℝ) = 1 := by
    exact_mod_cast P.weights.total_of_fintype
  intro x hx
  rw [mem_pwlInnerFeasibleSet_iff_exists_underPhi P B hzLo hzHi θ x]
  obtain ⟨hxX, hxP⟩ := (mem_feasibleSet_iff P (θ + τ) x).mp hx
  by_cases hx0 : x = 0
  · subst hx0
    have hb_nn : 0 ≤ P.b := by
      by_contra hb_neg
      have hzero : gmmProb P 0 = 0 := by simp [gmmProb_def, compProb_zero, not_le.mp hb_neg]
      linarith
    have hund_hi : 1 - τ ≤ underPhi B zHi := by
      rw [underPhi_eq_cdf_zPos_last_of_ge B hzHi]
      linarith
    refine ⟨fun _ ↦ zHi, fun _ ↦ θ, fun _ ↦ 0, hxX, ?_,
      fun _ ↦ ⟨hθ0.le, by linarith⟩, fun _ ↦ le_rfl, fun _ ↦ ⟨hz_ord, le_rfl⟩,
      fun _ ↦ by linarith, fun _ ↦ by simp [hb_nn], fun _ ↦ by simp⟩
    exact ge_of_eq <| by rw [← Finset.sum_mul, hw_sum, one_mul]
  · let s : Fin K → ℝ := fun k ↦ compScore P.b (P.mu k) (P.Sigma k) x
    let z : Fin K → ℝ := fun k ↦ min (s k) zHi
    let ζ : Fin K → ℝ := fun k ↦ max 0 (cdf (gaussianReal 0 1) (s k) - τ)
    let lam : Fin K → ℝ := fun k ↦ quadStd (P.Sigma k) x
    refine ⟨z, ζ, lam, hxX, ?_, fun k ↦ ⟨le_max_left _ _, max_le zero_le_one (by
      linarith [cdf_le_one (gaussianReal 0 1) (s k)])⟩,
      fun k ↦ quadStd_nonneg _ _, fun k ↦ ⟨le_min (hzLo_bd x hx hx0 k) hz_ord, min_le_right _ _⟩,
      fun k ↦ ?_, fun k ↦ ?_, fun k ↦ (quadStd_sq_of_posSemidef (hpos' k).posSemidef x).symm⟩
    · have hp : gmmProb P x = ∑ k : Fin K, (P.weights.weights k : ℝ) *
          cdf (gaussianReal 0 1) (s k) := by
        simp [gmmProb_def, compProb_of_ne_zero _ _ _ hx0, compScore_def, s]
      calc θ ≤ gmmProb P x - τ := by linarith
        _ = ∑ k : Fin K, (P.weights.weights k : ℝ) * (cdf (gaussianReal 0 1) (s k) - τ) := by
          simp only [hp, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul]
        _ ≤ ∑ k : Fin K, (P.weights.weights k : ℝ) * ζ k :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (le_max_right _ _)
            (P.weights.weights k).coe_nonneg
    · refine max_le (zero_le_underPhi B (z k)) ?_
      by_cases hsz : s k ≤ zHi
      · simp only [z, min_eq_left hsz]
        linarith [herr (s k)]
      · simp only [z, min_eq_right (not_le.mp hsz).le, underPhi_eq_cdf_zPos_last_of_ge B hzHi]
        linarith [cdf_le_one (gaussianReal 0 1) (s k)]
    · have hlam_pos : 0 < lam k := quadStd_pos_of_posDef (hpos' k) hx0
      have hmul_le : z k * lam k ≤ s k * lam k :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hlam_pos.le
      have hsk : s k * lam k = P.b - ⟪P.mu k, x⟫_ℝ := by
        simp only [s, lam, compScore_def, div_mul_cancel₀ _ hlam_pos.ne']
      linarith

private lemma isCompact_pwlAuxSet {n K : ℕ} (P : GmmChanceConstrainedProblem n K)
    (hX : IsCompact P.X) (zLo zHi θ : ℝ) (f : ℝ → ℝ) (hf : Continuous f) :
    IsCompact {p : EuclideanSpace ℝ (Fin n) × (Fin K → ℝ) |
      p.1 ∈ P.X ∧ (∀ k : Fin K, p.2 k ∈ Set.Icc zLo zHi) ∧
        θ ≤ ∑ k : Fin K, (P.weights.weights k : ℝ) * f (p.2 k) ∧
        ∀ k : Fin K, p.2 k * quadStd (P.Sigma k) p.1 ≤ P.b - ⟪P.mu k, p.1⟫_ℝ} := by
  let K₀ : Set (EuclideanSpace ℝ (Fin n) × (Fin K → ℝ)) :=
    P.X ×ˢ Set.pi Set.univ fun _ : Fin K ↦ Set.Icc zLo zHi
  have hK₀ : IsCompact K₀ := hX.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  let S₁ : Set (EuclideanSpace ℝ (Fin n) × (Fin K → ℝ)) :=
    (fun p ↦ ∑ k : Fin K, (P.weights.weights k : ℝ) * f (p.2 k)) ⁻¹' Set.Ici θ
  have hS₁ : IsClosed S₁ := by
    refine isClosed_Ici.preimage ?_
    exact continuous_sum_fin _ fun k ↦
      continuous_const.mul (hf.comp ((continuous_apply k).comp continuous_snd))
  let S₂ : Set (EuclideanSpace ℝ (Fin n) × (Fin K → ℝ)) :=
    ⋂ k : Fin K, (fun p ↦ (P.b - ⟪P.mu k, p.1⟫_ℝ) -
      p.2 k * quadStd (P.Sigma k) p.1) ⁻¹' Set.Ici 0
  have hS₂ : IsClosed S₂ := by
    refine isClosed_iInter fun k ↦ isClosed_Ici.preimage ?_
    have h1 : Continuous fun p : EuclideanSpace ℝ (Fin n) × (Fin K → ℝ) ↦
        P.b - ⟪P.mu k, p.1⟫_ℝ :=
      continuous_const.sub (continuous_const.inner continuous_fst)
    have h2 : Continuous fun p : EuclideanSpace ℝ (Fin n) × (Fin K → ℝ) ↦
        p.2 k * quadStd (P.Sigma k) p.1 :=
      ((continuous_apply k).comp continuous_snd).mul
        ((quadStd_continuous (P.Sigma k)).comp continuous_fst)
    exact h1.sub h2
  have heq : {p : EuclideanSpace ℝ (Fin n) × (Fin K → ℝ) |
      p.1 ∈ P.X ∧ (∀ k : Fin K, p.2 k ∈ Set.Icc zLo zHi) ∧
        θ ≤ ∑ k : Fin K, (P.weights.weights k : ℝ) * f (p.2 k) ∧
        ∀ k : Fin K, p.2 k * quadStd (P.Sigma k) p.1 ≤ P.b - ⟪P.mu k, p.1⟫_ℝ} =
      K₀ ∩ (S₁ ∩ S₂) := by
    ext ⟨x, z⟩
    simp [K₀, S₁, S₂, Set.mem_Icc, Pi.le_def, sub_nonneg, and_assoc, forall_and]
  rw [heq]
  exact hK₀.of_isClosed_subset (hK₀.isClosed.inter (hS₁.inter hS₂)) Set.inter_subset_left

/-- Compactness of the PWL-O feasible set `pwlOuterFeasibleSet P B zLo zHi θ`. -/
theorem isCompact_pwlOuterFeasibleSet {n K L R : ℕ} (P : GmmChanceConstrainedProblem n K)
    (B : ValidBreakpoints L R) (hX : IsCompact P.X) (hpos : AssumptionPosDef P)
    {zLo zHi : ℝ} (hzLo : zLo ≤ B.zNeg (Fin.last L)) (hzHi : B.zPos (Fin.last R) ≤ zHi)
    (θ : ℝ) :
    IsCompact (pwlOuterFeasibleSet P B zLo zHi θ) := by
  have hpos' := (assumptionPosDef_iff P).mp hpos
  let S : Set (EuclideanSpace ℝ (Fin n) × (Fin K → ℝ)) :=
    {p | p.1 ∈ P.X ∧ (∀ k : Fin K, p.2 k ∈ Set.Icc zLo zHi) ∧
      θ ≤ ∑ k : Fin K, (P.weights.weights k : ℝ) * barPhi B (p.2 k) ∧
      ∀ k : Fin K, p.2 k * quadStd (P.Sigma k) p.1 ≤ P.b - ⟪P.mu k, p.1⟫_ℝ}
  have himg : pwlOuterFeasibleSet P B zLo zHi θ = Prod.fst '' S := by
    ext x
    rw [mem_pwlOuterFeasibleSet_iff_exists_barPhi P B hzLo hzHi θ x]
    constructor
    · rintro ⟨z, ζ, lam, hxX, hsum, _, hlam_nn, hz_mem, hbar, hbil, hquad⟩
      have hlam_eq : ∀ k, lam k = quadStd (P.Sigma k) x := fun k ↦ by
        have hsq : (lam k) ^ 2 = (quadStd (P.Sigma k) x) ^ 2 := by
          rw [← hquad k, quadStd_sq_of_posSemidef (hpos' k).posSemidef x]
        nlinarith [hlam_nn k, quadStd_nonneg (P.Sigma k) x]
      refine ⟨(x, z), ⟨hxX, hz_mem, ?_, fun k ↦ ?_⟩, rfl⟩
      · exact hsum.trans (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hbar k)
          (P.weights.weights k).coe_nonneg)
      · simpa [hlam_eq k] using hbil k
    · rintro ⟨⟨x', z⟩, ⟨hxX, hz_mem, hsum, hbil⟩, rfl⟩
      refine ⟨z, fun k ↦ barPhi B (z k), fun k ↦ quadStd (P.Sigma k) x', hxX, hsum,
        fun k ↦ ⟨(zero_lt_barPhi B (z k)).le, barPhi_le_one B (z k)⟩,
        fun k ↦ quadStd_nonneg _ _, hz_mem, fun _ ↦ le_rfl, hbil,
        fun k ↦ (quadStd_sq_of_posSemidef (hpos' k).posSemidef x').symm⟩
  rw [himg]
  exact (isCompact_pwlAuxSet P hX zLo zHi θ (barPhi B) (continuous_barPhi B)).image continuous_fst

/-- Compactness of the PWL-I feasible set `pwlInnerFeasibleSet P B zLo zHi θ`. -/
theorem isCompact_pwlInnerFeasibleSet {n K L R : ℕ} (P : GmmChanceConstrainedProblem n K)
    (B : ValidBreakpoints L R) (hX : IsCompact P.X) (hpos : AssumptionPosDef P)
    {zLo zHi : ℝ} (hzLo : zLo ≤ B.zNeg (Fin.last L)) (hzHi : B.zPos (Fin.last R) ≤ zHi)
    (θ : ℝ) :
    IsCompact (pwlInnerFeasibleSet P B zLo zHi θ) := by
  have hpos' := (assumptionPosDef_iff P).mp hpos
  let S : Set (EuclideanSpace ℝ (Fin n) × (Fin K → ℝ)) :=
    {p | p.1 ∈ P.X ∧ (∀ k : Fin K, p.2 k ∈ Set.Icc zLo zHi) ∧
      θ ≤ ∑ k : Fin K, (P.weights.weights k : ℝ) * underPhi B (p.2 k) ∧
      ∀ k : Fin K, p.2 k * quadStd (P.Sigma k) p.1 ≤ P.b - ⟪P.mu k, p.1⟫_ℝ}
  have himg : pwlInnerFeasibleSet P B zLo zHi θ = Prod.fst '' S := by
    ext x
    rw [mem_pwlInnerFeasibleSet_iff_exists_underPhi P B hzLo hzHi θ x]
    constructor
    · rintro ⟨z, ζ, lam, hxX, hsum, _, hlam_nn, hz_mem, hund, hbil, hquad⟩
      have hlam_eq : ∀ k, lam k = quadStd (P.Sigma k) x := fun k ↦ by
        have hsq : (lam k) ^ 2 = (quadStd (P.Sigma k) x) ^ 2 := by
          rw [← hquad k, quadStd_sq_of_posSemidef (hpos' k).posSemidef x]
        nlinarith [hlam_nn k, quadStd_nonneg (P.Sigma k) x]
      refine ⟨(x, z), ⟨hxX, hz_mem, ?_, fun k ↦ ?_⟩, rfl⟩
      · exact hsum.trans (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hund k)
          (P.weights.weights k).coe_nonneg)
      · simpa [hlam_eq k] using hbil k
    · rintro ⟨⟨x', z⟩, ⟨hxX, hz_mem, hsum, hbil⟩, rfl⟩
      refine ⟨z, fun k ↦ underPhi B (z k), fun k ↦ quadStd (P.Sigma k) x', hxX, hsum,
        fun k ↦ ⟨zero_le_underPhi B (z k), underPhi_le_one B (z k)⟩,
        fun k ↦ quadStd_nonneg _ _, hz_mem, fun _ ↦ le_rfl, hbil,
        fun k ↦ (quadStd_sq_of_posSemidef (hpos' k).posSemidef x').symm⟩
  rw [himg]
  exact (isCompact_pwlAuxSet P hX zLo zHi θ (underPhi B) (continuous_underPhi B)).image
    continuous_fst

/-- Optimal solution attainment for the PWL-O model when its feasible set is nonempty. -/
theorem exists_isMinOn_pwlOuterFeasibleSet {n K L R : ℕ}
    (P : GmmChanceConstrainedProblem n K) (B : ValidBreakpoints L R)
    (hX : IsCompact P.X) (hpos : AssumptionPosDef P)
    {zLo zHi : ℝ} (hzLo : zLo ≤ B.zNeg (Fin.last L)) (hzHi : B.zPos (Fin.last R) ≤ zHi)
    {θ : ℝ} (hne : (pwlOuterFeasibleSet P B zLo zHi θ).Nonempty) :
    ∃ xOA ∈ pwlOuterFeasibleSet P B zLo zHi θ,
      IsMinOn (fun y ↦ ⟪P.c, y⟫_ℝ) (pwlOuterFeasibleSet P B zLo zHi θ) xOA ∧
        ⟪P.c, xOA⟫_ℝ = pwlOuterOptVal P B zLo zHi θ := by
  have hcomp := isCompact_pwlOuterFeasibleSet P B hX hpos hzLo hzHi θ
  obtain ⟨xOA, hx_mem, hx_min⟩ :=
    hcomp.exists_isMinOn hne (innerSL ℝ P.c).continuous.continuousOn
  have hbd : BddBelow ((fun y ↦ ⟪P.c, y⟫_ℝ) '' pwlOuterFeasibleSet P B zLo zHi θ) :=
    ⟨⟪P.c, xOA⟫_ℝ, by rintro _ ⟨y, hy, rfl⟩; exact hx_min hy⟩
  have hle : pwlOuterOptVal P B zLo zHi θ ≤ ⟪P.c, xOA⟫_ℝ := by
    rw [pwlOuterOptVal_def]; exact csInf_le hbd ⟨xOA, hx_mem, rfl⟩
  have hge : ⟪P.c, xOA⟫_ℝ ≤ pwlOuterOptVal P B zLo zHi θ := by
    rw [pwlOuterOptVal_def]
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hx_min hy
  exact ⟨xOA, hx_mem, hx_min, le_antisymm hge hle⟩

/-- Optimal solution attainment for the PWL-I model when its feasible set is nonempty. -/
theorem exists_isMinOn_pwlInnerFeasibleSet {n K L R : ℕ}
    (P : GmmChanceConstrainedProblem n K) (B : ValidBreakpoints L R)
    (hX : IsCompact P.X) (hpos : AssumptionPosDef P)
    {zLo zHi : ℝ} (hzLo : zLo ≤ B.zNeg (Fin.last L)) (hzHi : B.zPos (Fin.last R) ≤ zHi)
    {θ : ℝ} (hne : (pwlInnerFeasibleSet P B zLo zHi θ).Nonempty) :
    ∃ xIA ∈ pwlInnerFeasibleSet P B zLo zHi θ,
      IsMinOn (fun y ↦ ⟪P.c, y⟫_ℝ) (pwlInnerFeasibleSet P B zLo zHi θ) xIA ∧
        ⟪P.c, xIA⟫_ℝ = pwlInnerOptVal P B zLo zHi θ := by
  have hcomp := isCompact_pwlInnerFeasibleSet P B hX hpos hzLo hzHi θ
  obtain ⟨xIA, hx_mem, hx_min⟩ :=
    hcomp.exists_isMinOn hne (innerSL ℝ P.c).continuous.continuousOn
  have hbd : BddBelow ((fun y ↦ ⟪P.c, y⟫_ℝ) '' pwlInnerFeasibleSet P B zLo zHi θ) :=
    ⟨⟪P.c, xIA⟫_ℝ, by rintro _ ⟨y, hy, rfl⟩; exact hx_min hy⟩
  have hle : pwlInnerOptVal P B zLo zHi θ ≤ ⟪P.c, xIA⟫_ℝ := by
    rw [pwlInnerOptVal_def]; exact csInf_le hbd ⟨xIA, hx_mem, rfl⟩
  have hge : ⟪P.c, xIA⟫_ℝ ≤ pwlInnerOptVal P B zLo zHi θ := by
    rw [pwlInnerOptVal_def]
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hx_min hy
  exact ⟨xIA, hx_mem, hx_min, le_antisymm hge hle⟩

/-! ### 3. Theorem 2 and `τ̂`-Optimality Corollary -/

/-- **Theorem 2**: under `IsCompact P.X`, `0 < θ < 1`,
`AssumptionPosDef P`, `AssumptionNonemptyInterior P θ ρ`, `AssumptionZeroInfeasible P θ`, and
`AssumptionLICQ P D θ`, for every tolerance `τHat > 0` there exist
`τ ∈ (0, min τHat (min (1/8) ρ)]`, explicit adaptive outer/inner breakpoints `(Lo, Ro, Bo)` and
`(Li, Ri, Bi)` of size `≤ 9 √(log(1/τ)/τ)`, uniform domain bounds `[zLo, zHi]`, and global optimal
solutions `xOA`, `xIA` of PWL-O and PWL-I satisfying:
- `optVal P (θ - τ) ≤ ⟪P.c, xOA⟫ ≤ optVal P θ ≤ ⟪P.c, xIA⟫ ≤ optVal P (θ + τ)`,
- `xIA ∈ feasibleSet P θ` and `xOA ∈ feasibleSet P (θ - τ)`,
- both `xOA` and `xIA` are `τHat`-optimal (`IsTauOptimal P θ τHat`), and
- `|⟪P.c, xIA⟫ - ⟪P.c, xOA⟫| ≤ |optVal P (θ + τ) - optVal P (θ - τ)| ≤ τHat`. -/
theorem theorem2_convergence_and_complexity {n K mEq mIneq : ℕ}
    (P : GmmChanceConstrainedProblem n K) (D : PolyhedralDomain n mEq mIneq)
    (hX : IsCompact P.X) {θ ρ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hpos : AssumptionPosDef P) (hni : AssumptionNonemptyInterior P θ ρ)
    (hz : AssumptionZeroInfeasible P θ) (hlicq : AssumptionLICQ P D θ)
    {τHat : ℝ} (hτHat : 0 < τHat) :
    ∃ (τ : ℝ) (Lo Ro : ℕ) (Bo : ValidBreakpoints Lo Ro)
      (Li Ri : ℕ) (Bi : ValidBreakpoints Li Ri)
      (zLo zHi : ℝ) (xOA xIA : EuclideanSpace ℝ (Fin n)),
      0 < τ ∧ τ ≤ τHat ∧ τ ≤ 1 / 8 ∧ τ ≤ ρ ∧ 0 < θ - τ ∧ θ + τ < 1 ∧
      zLo ≤ Bo.zNeg (Fin.last Lo) ∧ Bo.zPos (Fin.last Ro) ≤ zHi ∧ barPhi Bo zHi = 1 ∧
      zLo ≤ Bi.zNeg (Fin.last Li) ∧ Bi.zPos (Fin.last Ri) ≤ zHi ∧ zLo ≤ zHi ∧
      (∀ z : ℝ, 0 ≤ barPhi Bo z - cdf (gaussianReal 0 1) z ∧
        barPhi Bo z - cdf (gaussianReal 0 1) z ≤ τ) ∧
      (∀ z : ℝ, 0 ≤ cdf (gaussianReal 0 1) z - underPhi Bi z ∧
        cdf (gaussianReal 0 1) z - underPhi Bi z ≤ τ) ∧
      (Lo + Ro + 1 : ℝ) ≤ 9 * Real.sqrt (Real.log (1 / τ) / τ) ∧
      (Li + Ri + 1 : ℝ) ≤ 9 * Real.sqrt (Real.log (1 / τ) / τ) ∧
      xOA ∈ pwlOuterFeasibleSet P Bo zLo zHi θ ∧
      IsMinOn (fun y ↦ ⟪P.c, y⟫_ℝ) (pwlOuterFeasibleSet P Bo zLo zHi θ) xOA ∧
      ⟪P.c, xOA⟫_ℝ = pwlOuterOptVal P Bo zLo zHi θ ∧
      xIA ∈ pwlInnerFeasibleSet P Bi zLo zHi θ ∧
      IsMinOn (fun y ↦ ⟪P.c, y⟫_ℝ) (pwlInnerFeasibleSet P Bi zLo zHi θ) xIA ∧
      ⟪P.c, xIA⟫_ℝ = pwlInnerOptVal P Bi zLo zHi θ ∧
      xIA ∈ feasibleSet P θ ∧ xOA ∈ feasibleSet P (θ - τ) ∧
      optVal P (θ - τ) ≤ ⟪P.c, xOA⟫_ℝ ∧ ⟪P.c, xOA⟫_ℝ ≤ optVal P θ ∧
      optVal P θ ≤ ⟪P.c, xIA⟫_ℝ ∧ ⟪P.c, xIA⟫_ℝ ≤ optVal P (θ + τ) ∧
      IsTauOptimal P θ τHat xOA ∧ IsTauOptimal P θ τHat xIA ∧
      |⟪P.c, xIA⟫_ℝ - ⟪P.c, xOA⟫_ℝ| ≤ |optVal P (θ + τ) - optVal P (θ - τ)| ∧
      |optVal P (θ + τ) - optVal P (θ - τ)| ≤ τHat := by
  obtain ⟨hρ_pos, hni_all⟩ := (assumptionNonemptyInterior_iff P θ ρ).mp hni
  obtain ⟨δ, hδ_mem, hval_bd⟩ :=
    optVal_abs_sub_le_of_mem_Icc P D hX hpos hni hz hlicq hθ1.le (half_pos hτHat)
  let τ : ℝ := min τHat (min (1 / 8) (min (θ / 2) (min ((1 - θ) / 2) δ)))
  have hτ_pos : 0 < τ :=
    lt_min hτHat (lt_min (by norm_num) (lt_min (half_pos hθ0)
      (lt_min (half_pos (sub_pos.mpr hθ1)) hδ_mem.1)))
  have hτ_τHat : τ ≤ τHat := min_le_left _ _
  have hτ_8 : τ ≤ 1 / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hτ_θ2 : τ ≤ θ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτ_1θ2 : τ ≤ (1 - θ) / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hτ_δ : τ ≤ δ :=
    (min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hτ_ρ : τ ≤ ρ := hτ_δ.trans hδ_mem.2
  have hθ_sub_pos : 0 < θ - τ := by linarith
  have hθ_add_lt : θ + τ < 1 := by linarith
  obtain ⟨Lo, Ro, Bo, _, _, _, _, herrO, hcntO⟩ :=
    theorem1_outer_breakpoint_complexity hτ_pos hτ_8
  obtain ⟨Li, Ri, Bi, _, _, htailRi, _, herrI, hcntI⟩ :=
    theorem3_inner_breakpoint_complexity hτ_pos hτ_8
  obtain ⟨zStar, hzStar⟩ :=
    exists_score_lowerBound_on_feasibleSet_of_ge P hX hpos hθ0 hθ1.le hz
  let zLo : ℝ := min zStar (min (Bo.zNeg (Fin.last Lo)) (Bi.zNeg (Fin.last Li)))
  have hzLo_star : zLo ≤ zStar := min_le_left _ _
  have hzLo_O : zLo ≤ Bo.zNeg (Fin.last Lo) := (min_le_right _ _).trans (min_le_left _ _)
  have hzLo_I : zLo ≤ Bi.zNeg (Fin.last Li) := (min_le_right _ _).trans (min_le_right _ _)
  let zRightTan : ℝ := Bo.zPos (Fin.last Ro) +
    (1 - cdf (gaussianReal 0 1) (Bo.zPos (Fin.last Ro))) /
      gaussianPDFReal 0 1 (Bo.zPos (Fin.last Ro))
  let zHi : ℝ := max zRightTan (max (Bi.zPos (Fin.last Ri)) zLo)
  have hzHi_tan : zRightTan ≤ zHi := le_max_left _ _
  have hzHi_one : barPhi Bo zHi = 1 := barPhi_eq_one_of_ge Bo hzHi_tan
  have hzHi_O : Bo.zPos (Fin.last Ro) ≤ zHi := zPos_last_le_of_barPhi_eq_one Bo hzHi_one
  have hzHi_I : Bi.zPos (Fin.last Ri) ≤ zHi := (le_max_left _ _).trans (le_max_right _ _)
  have hz_ord : zLo ≤ zHi := (le_max_right _ _).trans (le_max_right _ _)
  have hsubO : feasibleSet P θ ⊆ pwlOuterFeasibleSet P Bo zLo zHi θ :=
    feasibleSet_subset_pwlOuterFeasibleSet_of_barPhi_eq_one P Bo hpos hθ0 hθ1 hzLo_O hzHi_one
      hz_ord fun x hx hx0 k ↦ hzLo_star.trans (hzStar θ le_rfl x hx hx0 k)
  have hsupO : pwlOuterFeasibleSet P Bo zLo zHi θ ⊆ feasibleSet P (θ - τ) :=
    pwlOuterFeasibleSet_subset_feasibleSet P Bo hpos hτ_pos.le fun z ↦ (herrO z).2
  have hsubI : feasibleSet P (θ + τ) ⊆ pwlInnerFeasibleSet P Bi zLo zHi θ :=
    feasibleSet_add_subset_pwlInnerFeasibleSet P Bi hpos hθ0 hτ_pos.le hθ_add_lt.le
      hzLo_I hzHi_I hz_ord htailRi (fun z ↦ (herrI z).2) fun x hx hx0 k ↦
      hzLo_star.trans (hzStar (θ + τ) (by linarith) x hx hx0 k)
  have hsupI : pwlInnerFeasibleSet P Bi zLo zHi θ ⊆ feasibleSet P θ :=
    pwlInnerFeasibleSet_subset_feasibleSet P Bi hpos hθ0 hθ1
  have hne_θ : (feasibleSet P θ).Nonempty := hni_all θ ⟨by linarith, by linarith⟩
  have hne_plus : (feasibleSet P (θ + τ)).Nonempty :=
    hni_all (θ + τ) ⟨by linarith, by linarith⟩
  have hneO : (pwlOuterFeasibleSet P Bo zLo zHi θ).Nonempty := hne_θ.mono hsubO
  have hneI : (pwlInnerFeasibleSet P Bi zLo zHi θ).Nonempty := hne_plus.mono hsubI
  obtain ⟨xOA, hxOA_mem, hxOA_min, hxOA_val⟩ :=
    exists_isMinOn_pwlOuterFeasibleSet P Bo hX hpos hzLo_O hzHi_O hneO
  obtain ⟨xIA, hxIA_mem, hxIA_min, hxIA_val⟩ :=
    exists_isMinOn_pwlInnerFeasibleSet P Bi hX hpos hzLo_I hzHi_I hneI
  obtain ⟨xStar, hxStar_mem, _, hxStar_val⟩ :=
    exists_isMinOn_feasibleSet P hX hpos hz hθ1.le hne_θ
  have hxIA_feas : xIA ∈ feasibleSet P θ := hsupI hxIA_mem
  have hxOA_feas : xOA ∈ feasibleSet P (θ - τ) := hsupO hxOA_mem
  have hval_1 : optVal P (θ - τ) ≤ ⟪P.c, xOA⟫_ℝ :=
    optVal_le_of_mem P hX.isBounded hxOA_feas
  have hval_2 : ⟪P.c, xOA⟫_ℝ ≤ optVal P θ := by
    rw [← hxStar_val]
    exact hxOA_min (hsubO hxStar_mem)
  have hval_3 : optVal P θ ≤ ⟪P.c, xIA⟫_ℝ :=
    optVal_le_of_mem P hX.isBounded hxIA_feas
  have hval_4 : ⟪P.c, xIA⟫_ℝ ≤ optVal P (θ + τ) := by
    rw [optVal_def]
    refine le_csInf (hne_plus.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hxIA_min (hsubI hx)
  have hcont_sub : |optVal P (θ - τ) - optVal P θ| ≤ τHat / 2 :=
    hval_bd (θ - τ) ⟨by linarith, by linarith⟩
  have hcont_add : |optVal P (θ + τ) - optVal P θ| ≤ τHat / 2 :=
    hval_bd (θ + τ) ⟨by linarith, by linarith⟩
  have hOA_tau : IsTauOptimal P θ τHat xOA := by
    rw [isTauOptimal_iff, isTauFeasible_iff]
    refine ⟨⟨((mem_feasibleSet_iff P (θ - τ) xOA).mp hxOA_feas).1, ?_⟩, ?_⟩
    · linarith [((mem_feasibleSet_iff P (θ - τ) xOA).mp hxOA_feas).2]
    · rw [abs_sub_le_iff]
      constructor
      · linarith [(abs_sub_le_iff.mp hcont_sub).2]
      · linarith
  have hIA_tau : IsTauOptimal P θ τHat xIA := by
    rw [isTauOptimal_iff, isTauFeasible_iff]
    refine ⟨⟨((mem_feasibleSet_iff P θ xIA).mp hxIA_feas).1, ?_⟩, ?_⟩
    · linarith [((mem_feasibleSet_iff P θ xIA).mp hxIA_feas).2]
    · rw [abs_sub_le_iff]
      constructor
      · linarith
      · linarith [(abs_sub_le_iff.mp hcont_add).1]
  have hgap_opt : |optVal P (θ + τ) - optVal P (θ - τ)| ≤ τHat := by
    rw [abs_sub_le_iff]
    constructor <;> linarith [(abs_sub_le_iff.mp hcont_add).1, (abs_sub_le_iff.mp hcont_add).2,
      (abs_sub_le_iff.mp hcont_sub).1, (abs_sub_le_iff.mp hcont_sub).2]
  have hgap_pwl : |⟪P.c, xIA⟫_ℝ - ⟪P.c, xOA⟫_ℝ| ≤ |optVal P (θ + τ) - optVal P (θ - τ)| := by
    have hnn1 : 0 ≤ ⟪P.c, xIA⟫_ℝ - ⟪P.c, xOA⟫_ℝ := by linarith
    have hnn2 : 0 ≤ optVal P (θ + τ) - optVal P (θ - τ) := by linarith
    rw [abs_of_nonneg hnn1, abs_of_nonneg hnn2]
    linarith
  exact ⟨τ, Lo, Ro, Bo, Li, Ri, Bi, zLo, zHi, xOA, xIA,
    hτ_pos, hτ_τHat, hτ_8, hτ_ρ, hθ_sub_pos, hθ_add_lt,
    hzLo_O, hzHi_O, hzHi_one, hzLo_I, hzHi_I, hz_ord,
    herrO, herrI, hcntO, hcntI,
    hxOA_mem, hxOA_min, hxOA_val, hxIA_mem, hxIA_min, hxIA_val,
    hxIA_feas, hxOA_feas, hval_1, hval_2, hval_3, hval_4,
    hOA_tau, hIA_tau, hgap_pwl, hgap_opt⟩

/-- **Corollary (L1103–L1104)**: under the standing assumptions of Theorem 2, for any `τHat > 0`
the adaptive PWL-O and PWL-I models attain `τHat`-optimal solutions `xOA` and `xIA` (with `xIA`
strictly feasible for `P(θ)` and `|⟪P.c, xIA⟫ - ⟪P.c, xOA⟫| ≤ τHat`) using at most
`O(√(log(1/τ)/τ))` breakpoints. -/
theorem corollary_tau_optimal_approx {n K mEq mIneq : ℕ}
    (P : GmmChanceConstrainedProblem n K) (D : PolyhedralDomain n mEq mIneq)
    (hX : IsCompact P.X) {θ ρ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hpos : AssumptionPosDef P) (hni : AssumptionNonemptyInterior P θ ρ)
    (hz : AssumptionZeroInfeasible P θ) (hlicq : AssumptionLICQ P D θ)
    {τHat : ℝ} (hτHat : 0 < τHat) :
    ∃ (τ : ℝ) (Lo Ro : ℕ) (Bo : ValidBreakpoints Lo Ro)
      (Li Ri : ℕ) (Bi : ValidBreakpoints Li Ri)
      (zLo zHi : ℝ) (xOA xIA : EuclideanSpace ℝ (Fin n)),
      0 < τ ∧ τ ≤ τHat ∧
      (Lo + Ro + 1 : ℝ) ≤ 9 * Real.sqrt (Real.log (1 / τ) / τ) ∧
      (Li + Ri + 1 : ℝ) ≤ 9 * Real.sqrt (Real.log (1 / τ) / τ) ∧
      xOA ∈ pwlOuterFeasibleSet P Bo zLo zHi θ ∧
      xIA ∈ pwlInnerFeasibleSet P Bi zLo zHi θ ∧
      xIA ∈ feasibleSet P θ ∧
      IsTauOptimal P θ τHat xOA ∧ IsTauOptimal P θ τHat xIA ∧
      |⟪P.c, xIA⟫_ℝ - ⟪P.c, xOA⟫_ℝ| ≤ τHat := by
  obtain ⟨τ, Lo, Ro, Bo, Li, Ri, Bi, zLo, zHi, xOA, xIA,
    hτ_pos, hτ_τHat, _, _, _, _, _, _, _, _, _, _, _, _, hcntO, hcntI,
    hxOA_mem, _, _, hxIA_mem, _, _, hxIA_feas, _, _, _, _, _,
    hOA_tau, hIA_tau, hgap_pwl, hgap_opt⟩ :=
    theorem2_convergence_and_complexity P D hX hθ0 hθ1 hpos hni hz hlicq hτHat
  exact ⟨τ, Lo, Ro, Bo, Li, Ri, Bi, zLo, zHi, xOA, xIA, hτ_pos, hτ_τHat, hcntO, hcntI,
    hxOA_mem, hxIA_mem, hxIA_feas, hOA_tau, hIA_tau, hgap_pwl.trans hgap_opt⟩

end Papers.arxiv_2511_16960
