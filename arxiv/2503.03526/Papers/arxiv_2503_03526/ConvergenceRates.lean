module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Varner, Vivak Patel, "A Novel
   First-order Method with Event-driven Objective Evaluations", arXiv:2503.03526 (v1),
   https://arxiv.org/abs/2503.03526v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2503_03526.GlobalConvergence

import TauCeti.Analysis.Calculus.Gradient

/-!
# Global and Local Convergence Rates

Global sublinear gradient convergence rates on bounded sublevel sets and local linear objective
convergence rates on isolated Polyak-Łojasiewicz regions for the event-driven first-order method
under standard Lean axioms, together with concrete two-dimensional Euclidean witnesses.

## Main declarations

- **Bounded sublevel trapping and global sublinear gradient rate**:
  `Papers.arxiv_2503_03526.isBounded_range_thetaSeq_of_bounded_sublevel`,
  `Papers.arxiv_2503_03526.thm_rate_on_gradient`,
  `Papers.arxiv_2503_03526.thm_rate_on_gradient_of_hasLowerBound`.
- **Isolated local Polyak-Łojasiewicz regions**:
  `Papers.arxiv_2503_03526.IsIsolatedPLRegionWith`,
  `Papers.arxiv_2503_03526.IsIsolatedPLRegion`,
  `Papers.arxiv_2503_03526.plNeighborhoodGradSup`,
  `Papers.arxiv_2503_03526.isCompact_union_infDist_le`,
  `Papers.arxiv_2503_03526.gradSupOnBall_le_plNeighborhoodGradSup`.
- **Local trapping and linear convergence rate**:
  `Papers.arxiv_2503_03526.thetaSeq_mem_of_isIsolatedPLRegionWith`,
  `Papers.arxiv_2503_03526.thm_locally_pl_convergence_rate`,
  `Papers.arxiv_2503_03526.thm_locally_pl_convergence_rate_of_isIsolatedPLRegion`.
- **Two-dimensional Euclidean witnesses**:
  `Papers.arxiv_2503_03526.quadObjective2D`,
  `Papers.arxiv_2503_03526.isIsolatedPLRegionWith_quadObjective2D_closedBall_one`,
  `Papers.arxiv_2503_03526.quadObjective2D_global_rate_witness`,
  `Papers.arxiv_2503_03526.quadObjective2D_local_pl_rate_witness`.

## Source correspondence

Read against `sections/convergence-rates.tex`
(`arXiv:2503.03526v1`):

- `\label{thm-rate-on-gradient}`:
  `isBounded_range_thetaSeq_of_bounded_sublevel`, `thm_rate_on_gradient`,
  `thm_rate_on_gradient_of_hasLowerBound`.
- `\label{def-isolated-pl-region}`:
  `IsIsolatedPLRegionWith`, `IsIsolatedPLRegion`, `plNeighborhoodGradSup`.
- `\label{thm-locally-pl-convergence-rate}`, `\label{eq-local-pl-rate}`:
  `thetaSeq_mem_of_isIsolatedPLRegionWith`, `thm_locally_pl_convergence_rate`,
  `thm_locally_pl_convergence_rate_of_isIsolatedPLRegion`.

## Formalization Notes

None.
-/

public section

open Filter Set Metric
open scoped Gradient InnerProductSpace RealInnerProductSpace Topology NNReal

namespace Papers.arxiv_2503_03526

/-! ### 1. Global sublinear gradient convergence rate (`thm-rate-on-gradient`) -/

section GlobalGradientRate

section BoundedSublevel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- If some outer iterate `θ_k` enters a bounded sublevel set `{ψ | F ψ ≤ s}`, then objective
monotonicity keeps all subsequent outer iterates in that sublevel set, so the outer iterate
trajectory `{θ_n : n ∈ ℕ}` is bounded. -/
theorem isBounded_range_thetaSeq_of_bounded_sublevel {F : E → ℝ} {ρ δBar δ₀ : ℝ}
    (hρ₀ : 0 < ρ) (hδBar : 0 < δBar) (hδ₀ : 0 < δ₀) (hδ_le : δ₀ ≤ δBar) (θ₀ : E)
    (hlev : ∃ (k : ℕ) (s : ℝ),
      F (thetaSeq F θ₀ δ₀ ρ δBar 0 k) ≤ s ∧ Bornology.IsBounded {ψ : E | F ψ ≤ s}) :
    Bornology.IsBounded (Set.range (thetaSeq F θ₀ δ₀ ρ δBar 0)) := by
  obtain ⟨k, s, hFk, hbdd_s⟩ := hlev
  set θ := thetaSeq F θ₀ δ₀ ρ δBar 0
  have hant := antitone_objective_outerSeq F θ₀ hρ₀ hδBar hδ₀ hδ_le (ε := 0)
  refine (((Set.finite_Iio k).image θ).isBounded.union hbdd_s).subset ?_
  rintro _ ⟨n, rfl⟩
  rcases lt_or_ge n k with hlt | hge
  · exact Or.inl ⟨n, hlt, rfl⟩
  · exact Or.inr ((hant hge).trans hFk)

end BoundedSublevel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Global sublinear convergence rate on squared gradient norms when the outer iterates enter a
bounded sublevel set: either a stationary accepted iterate `∇ F(θ_{ℓ_t}) = 0` with
`F(θ_{ℓ_t}) ≤ F(θ_0)` is reached in finite time, or all accepted indices `ℓ_t` are finite,
`δ_k` is uniformly bounded below by some `δLower > 0`, and for every `T > 0`,
`min_{0 ≤ t < T} ‖∇ F(θ_{ℓ_t})‖^2 ≤ (F(θ_0) - fStar) / (T * ρ * δLower * alphaLower)`. -/
theorem thm_rate_on_gradient {F : E → ℝ} {fStar ρ δBar δ₀ : ℝ}
    (hF_lb : IsLowerBounded F fStar) (hf : IsLocallyLipSmooth F)
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hδBar : 0 < δBar) (hδ₀ : 0 < δ₀) (hδ_le : δ₀ ≤ δBar)
    (θ₀ : E)
    (hlev : ∃ (k : ℕ) (s : ℝ),
      F (thetaSeq F θ₀ δ₀ ρ δBar 0 k) ≤ s ∧ Bornology.IsBounded {ψ : E | F ψ ≤ s}) :
    let θ := thetaSeq F θ₀ δ₀ ρ δBar 0
    let δ := deltaSeq F θ₀ δ₀ ρ δBar 0
    let ℓ := acceptedSubseq θ
    (∃ t n : ℕ, ℓ t = (n : ℕ) ∧ F (θ n) ≤ F θ₀ ∧ ∇ F (θ n) = 0) ∨
      ((∀ t : ℕ, ℓ t < ⊤) ∧
        ∃ δLower : ℝ, 0 < δLower ∧ (∀ k : ℕ, δLower ≤ δ k) ∧
          ∀ (T : ℕ) (hT : 0 < T),
            (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne')
                (fun t ↦ ‖∇ F (θ (ℓ t).toNat)‖ ^ 2) ≤
              (F θ₀ - fStar) / ((T : ℝ) * ρ * δLower * alphaLower)) := by
  dsimp only
  set θ := thetaSeq F θ₀ δ₀ ρ δBar 0
  set δ := deltaSeq F θ₀ δ₀ ρ δBar 0
  set ℓ := acceptedSubseq θ
  rcases stationary_or_all_acceptedSubseq_lt_top hf θ₀ hρ₀ hρ₁ hδBar hδ₀ hδ_le with hstat | hall
  · exact Or.inl hstat
  · refine Or.inr ?_
    have hfin : ∀ t : ℕ, ℓ t < ⊤ := fun t ↦ (hall t).1
    have hbdd : Bornology.IsBounded (Set.range θ) :=
      isBounded_range_thetaSeq_of_bounded_sublevel hρ₀ hδBar hδ₀ hδ_le θ₀ hlev
    obtain ⟨⟨δLower, hδLower_pos, hδLower⟩, _⟩ :=
      result_adjustment_parameter_lower_bound hf θ₀ hρ₀ hρ₁ hδBar hδ₀ hδ_le hbdd
    have hsum :=
      (sum_norm_grad_sq_le_of_delta_lower hF_lb θ₀ hρ₀ hδBar hδ₀ hδ_le hfin hδLower_pos hδLower).1
    refine ⟨hfin, δLower, hδLower_pos, hδLower, fun T hT ↦ ?_⟩
    set hne := Finset.nonempty_range_iff.mpr hT.ne'
    set m := (Finset.range T).inf' hne (fun t ↦ ‖∇ F (θ (ℓ t).toNat)‖ ^ 2)
    have hc_pos : 0 < ρ * δLower * alphaLower := mul_pos (mul_pos hρ₀ hδLower_pos) alphaLower_pos
    have hdenom_pos : 0 < (T : ℝ) * ρ * δLower * alphaLower :=
      mul_pos (mul_pos (mul_pos (Nat.cast_pos.mpr hT) hρ₀) hδLower_pos) alphaLower_pos
    have hcard_mul : (T : ℝ) * m ≤ ∑ t ∈ Finset.range T, ‖∇ F (θ (ℓ t).toNat)‖ ^ 2 := by
      calc (T : ℝ) * m = ∑ _t ∈ Finset.range T, m := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ t ∈ Finset.range T, ‖∇ F (θ (ℓ t).toNat)‖ ^ 2 :=
            Finset.sum_le_sum fun t ht ↦ Finset.inf'_le (fun s ↦ ‖∇ F (θ (ℓ s).toNat)‖ ^ 2) ht
    have hsum_T := (le_div_iff₀ hc_pos).mp (hsum T)
    rw [le_div_iff₀ hdenom_pos]
    have hmul_le := mul_le_mul_of_nonneg_right hcard_mul hc_pos.le
    have hrew : m * ((T : ℝ) * ρ * δLower * alphaLower) =
        ((T : ℝ) * m) * (ρ * δLower * alphaLower) := by ring
    linarith

/-- Companion formulation of `thm_rate_on_gradient` assuming `HasLowerBound F`
(`∃ fStar, IsLowerBounded F fStar`). -/
theorem thm_rate_on_gradient_of_hasLowerBound {F : E → ℝ} {ρ δBar δ₀ : ℝ}
    (hF_lb : HasLowerBound F) (hf : IsLocallyLipSmooth F)
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hδBar : 0 < δBar) (hδ₀ : 0 < δ₀) (hδ_le : δ₀ ≤ δBar)
    (θ₀ : E)
    (hlev : ∃ (k : ℕ) (s : ℝ),
      F (thetaSeq F θ₀ δ₀ ρ δBar 0 k) ≤ s ∧ Bornology.IsBounded {ψ : E | F ψ ≤ s}) :
    let θ := thetaSeq F θ₀ δ₀ ρ δBar 0
    let δ := deltaSeq F θ₀ δ₀ ρ δBar 0
    let ℓ := acceptedSubseq θ
    ∃ fStar : ℝ, IsLowerBounded F fStar ∧
      ((∃ t n : ℕ, ℓ t = (n : ℕ) ∧ F (θ n) ≤ F θ₀ ∧ ∇ F (θ n) = 0) ∨
        ((∀ t : ℕ, ℓ t < ⊤) ∧
          ∃ δLower : ℝ, 0 < δLower ∧ (∀ k : ℕ, δLower ≤ δ k) ∧
            ∀ (T : ℕ) (hT : 0 < T),
              (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne')
                  (fun t ↦ ‖∇ F (θ (ℓ t).toNat)‖ ^ 2) ≤
                (F θ₀ - fStar) / ((T : ℝ) * ρ * δLower * alphaLower))) := by
  dsimp only
  obtain ⟨fStar, hfStar⟩ := hasLowerBound_iff_exists_isLowerBounded.mp hF_lb
  exact ⟨fStar, hfStar, thm_rate_on_gradient hfStar hf hρ₀ hρ₁ hδBar hδ₀ hδ_le θ₀ hlev⟩

end GlobalGradientRate

/-! ### 2. Isolated local Polyak-Łojasiewicz regions (`def-isolated-pl-region`) -/

section IsolatedPLRegion

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A nonempty compact region `C ⊆ E` is an isolated local Polyak-Łojasiewicz region for a
differentiable objective `F : E → ℝ` of isolation radius `R > 0` with constant `μ > 0` if
`μ * (F θ - sInf (F '' C)) ≤ ‖∇ F θ‖ ^ 2` holds on `C` and `sSup (F '' C) < F θ` holds on the
surrounding collar `{θ | Metric.infDist θ C ≤ R} \ C`. -/
def IsIsolatedPLRegionWith (F : E → ℝ) (C : Set E) (R μ : ℝ) : Prop :=
  Differentiable ℝ F ∧ IsCompact C ∧ C.Nonempty ∧ 0 < R ∧ 0 < μ ∧
    (∀ θ ∈ C, μ * (F θ - sInf (F '' C)) ≤ ‖∇ F θ‖ ^ 2) ∧
    (∀ θ : E, θ ∉ C → Metric.infDist θ C ≤ R → sSup (F '' C) < F θ)

theorem isIsolatedPLRegionWith_def (F : E → ℝ) (C : Set E) (R μ : ℝ) :
    IsIsolatedPLRegionWith F C R μ =
      (Differentiable ℝ F ∧ IsCompact C ∧ C.Nonempty ∧ 0 < R ∧ 0 < μ ∧
        (∀ θ ∈ C, μ * (F θ - sInf (F '' C)) ≤ ‖∇ F θ‖ ^ 2) ∧
        (∀ θ : E, θ ∉ C → Metric.infDist θ C ≤ R → sSup (F '' C) < F θ)) := by
  delta IsIsolatedPLRegionWith; rfl

@[simp, grind =]
theorem isIsolatedPLRegionWith_iff {F : E → ℝ} {C : Set E} {R μ : ℝ} :
    IsIsolatedPLRegionWith F C R μ ↔
      Differentiable ℝ F ∧ IsCompact C ∧ C.Nonempty ∧ 0 < R ∧ 0 < μ ∧
        (∀ θ ∈ C, μ * (F θ - sInf (F '' C)) ≤ ‖∇ F θ‖ ^ 2) ∧
        (∀ θ : E, θ ∉ C → Metric.infDist θ C ≤ R → sSup (F '' C) < F θ) := by
  rw [isIsolatedPLRegionWith_def]

/-- Existential isolated local Polyak-Łojasiewicz predicate over the PL constant `μ > 0`. -/
def IsIsolatedPLRegion (F : E → ℝ) (C : Set E) (R : ℝ) : Prop :=
  ∃ μ : ℝ, IsIsolatedPLRegionWith F C R μ

theorem isIsolatedPLRegion_def (F : E → ℝ) (C : Set E) (R : ℝ) :
    IsIsolatedPLRegion F C R = (∃ μ : ℝ, IsIsolatedPLRegionWith F C R μ) := by
  delta IsIsolatedPLRegion; rfl

@[simp, grind =]
theorem isIsolatedPLRegion_iff {F : E → ℝ} {C : Set E} {R : ℝ} :
    IsIsolatedPLRegion F C R ↔ ∃ μ : ℝ, IsIsolatedPLRegionWith F C R μ := by
  rw [isIsolatedPLRegion_def]

/-- Forgetting the explicit constant `μ` yields `IsIsolatedPLRegion`. -/
theorem IsIsolatedPLRegionWith.isIsolatedPLRegion {F : E → ℝ} {C : Set E} {R μ : ℝ}
    (h : IsIsolatedPLRegionWith F C R μ) : IsIsolatedPLRegion F C R :=
  isIsolatedPLRegion_iff.mpr ⟨μ, h⟩

/-- Supremum `𝒢` of `‖∇ F θ‖` over the radius-`10` closed neighborhood
`C ∪ {ψ | Metric.infDist ψ C ≤ 10}` of a region `C`. -/
noncomputable def plNeighborhoodGradSup (F : E → ℝ) (C : Set E) : ℝ :=
  sSup ((fun θ ↦ ‖∇ F θ‖) '' (C ∪ {ψ : E | Metric.infDist ψ C ≤ 10}))

theorem plNeighborhoodGradSup_def (F : E → ℝ) :
    plNeighborhoodGradSup F = fun C ↦
      sSup ((fun θ ↦ ‖∇ F θ‖) '' (C ∪ {ψ : E | Metric.infDist ψ C ≤ 10})) := by
  funext C; delta plNeighborhoodGradSup; rfl

@[simp]
theorem plNeighborhoodGradSup_apply (F : E → ℝ) (C : Set E) :
    plNeighborhoodGradSup F C =
      sSup ((fun θ ↦ ‖∇ F θ‖) '' (C ∪ {ψ : E | Metric.infDist ψ C ≤ 10})) := by
  delta plNeighborhoodGradSup; rfl

/-- The neighborhood gradient-norm supremum `plNeighborhoodGradSup F C` is always nonnegative. -/
theorem plNeighborhoodGradSup_nonneg (F : E → ℝ) (C : Set E) :
    0 ≤ plNeighborhoodGradSup F C := by
  rw [plNeighborhoodGradSup_apply]
  refine Real.sSup_nonneg ?_; rintro _ ⟨θ, _, rfl⟩; exact norm_nonneg _

end Definitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- In a finite-dimensional real inner product space, the closed `r`-thickening
`{ψ | Metric.infDist ψ C ≤ r}` of a nonempty compact set `C` is compact. -/
theorem isCompact_infDist_le {C : Set E} (hC : IsCompact C) (hne : C.Nonempty) (r : ℝ) :
    IsCompact {ψ : E | Metric.infDist ψ C ≤ r} := by
  obtain ⟨c₀, hc₀⟩ := hne
  obtain ⟨R₀, hR₀⟩ := hC.isBounded.subset_closedBall c₀
  have hclosed : IsClosed {ψ : E | Metric.infDist ψ C ≤ r} :=
    isClosed_Iic.preimage (Metric.continuous_infDist_pt C)
  have hbdd : Bornology.IsBounded {ψ : E | Metric.infDist ψ C ≤ r} := by
    refine (Metric.isBounded_closedBall (x := c₀) (r := r + R₀)).subset fun ψ hψ ↦ ?_
    obtain ⟨y, hyC, hydist⟩ := hC.exists_infDist_eq_dist ⟨c₀, hc₀⟩ ψ
    rw [Metric.mem_closedBall]
    exact (dist_triangle ψ y c₀).trans
      (add_le_add (hydist ▸ hψ) (Metric.mem_closedBall.mp (hR₀ hyC)))
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

/-- For a nonempty compact set `C`, the neighborhood `C ∪ {ψ | Metric.infDist ψ C ≤ 10}` is
compact. -/
theorem isCompact_union_infDist_le {C : Set E} (hC : IsCompact C) (hne : C.Nonempty) :
    IsCompact (C ∪ {ψ : E | Metric.infDist ψ C ≤ 10}) :=
  hC.union (isCompact_infDist_le hC hne 10)

/-- Under local Lipschitz smoothness, `‖∇ F ·‖` is bounded above on
`C ∪ {ψ | Metric.infDist ψ C ≤ 10}` for every nonempty compact set `C`. -/
theorem bddAbove_norm_grad_plNeighborhood {F : E → ℝ} (hf : IsLocallyLipSmooth F) {C : Set E}
    (hC : IsCompact C) (hne : C.Nonempty) :
    BddAbove ((fun θ ↦ ‖∇ F θ‖) '' (C ∪ {ψ : E | Metric.infDist ψ C ≤ 10})) :=
  ((isCompact_union_infDist_le hC hne).image hf.continuous_gradient.norm).bddAbove

/-- For every point `θ ∈ C` of a compact set `C`, the trigger-ball gradient supremum
`gradSupOnBall F θ` is bounded above by `plNeighborhoodGradSup F C`. -/
theorem gradSupOnBall_le_plNeighborhoodGradSup {F : E → ℝ} (hf : IsLocallyLipSmooth F)
    {C : Set E} (hC : IsCompact C) {θ : E} (hθ : θ ∈ C) :
    gradSupOnBall F θ ≤ plNeighborhoodGradSup F C := by
  rw [gradSupOnBall_apply, plNeighborhoodGradSup_apply]
  refine csSup_le_csSup (bddAbove_norm_grad_plNeighborhood hf hC ⟨θ, hθ⟩)
    ⟨‖∇ F θ‖, θ, self_mem_triggerBall θ, rfl⟩ (Set.image_mono ?_)
  intro ψ hψ; rw [mem_triggerBall_iff, ← dist_eq_norm] at hψ
  exact Or.inr ((Metric.infDist_le_dist_of_mem hθ).trans hψ)

end IsolatedPLRegion

/-! ### 3. Local trapping and linear convergence rate (`thm-locally-pl-convergence-rate`) -/

section LocalPLConvergenceRate

private lemma linear_descent_le_pow {Δ : ℕ → ℝ} {γ : ℝ} {τ : ℕ}
    (hΔ_nonneg : ∀ t, τ ≤ t → 0 ≤ Δ t)
    (hstep : ∀ t, τ ≤ t → γ * Δ t ≤ Δ t - Δ (t + 1)) :
    ∀ t, τ ≤ t → Δ t ≤ (1 - γ) ^ (t - τ) * Δ τ := by
  have hshift : ∀ k : ℕ, Δ (τ + k) ≤ (1 - γ) ^ k * Δ τ := by
    rcases eq_or_lt_of_le (hΔ_nonneg τ le_rfl) with hzero | hpos
    · intro k
      have hzero_all : ∀ j : ℕ, Δ (τ + j) = 0 := by
        intro j; induction j with
        | zero => simpa using hzero.symm
        | succ j ih =>
          have hnn := hΔ_nonneg (τ + (j + 1)) (Nat.le_add_right τ (j + 1))
          have hst := hstep (τ + j) (Nat.le_add_right τ j)
          rw [ih, mul_zero, zero_sub] at hst; rw [← Nat.add_assoc] at hnn ⊢; linarith
      rw [hzero_all k, ← hzero, mul_zero]
    · have h1mγ_nonneg : 0 ≤ 1 - γ :=
        nonneg_of_mul_nonneg_left
          (by linarith [hΔ_nonneg (τ + 1) (Nat.le_succ τ), hstep τ le_rfl]) hpos
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        have hle1 : Δ (τ + (k + 1)) ≤ (1 - γ) * Δ (τ + k) := by
          rw [← Nat.add_assoc]; linarith [hstep (τ + k) (Nat.le_add_right τ k)]
        calc Δ (τ + (k + 1)) ≤ (1 - γ) * Δ (τ + k) := hle1
          _ ≤ (1 - γ) * ((1 - γ) ^ k * Δ τ) := mul_le_mul_of_nonneg_left ih h1mγ_nonneg
          _ = (1 - γ) ^ (k + 1) * Δ τ := by rw [pow_succ', mul_assoc]
  intro t ht; simpa only [Nat.add_sub_of_le ht] using hshift (t - τ)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Outer-loop trapping inside an isolated local Polyak-Łojasiewicz region `C` of radius
`10 + alphaUpper * δBar * plNeighborhoodGradSup F C`: once `θ_n ∈ C`, every subsequent outer
iterate `θ_k` (`k ≥ n`) remains in `C`. -/
theorem thetaSeq_mem_of_isIsolatedPLRegionWith {F : E → ℝ} (hf : IsLocallyLipSmooth F)
    {ρ δBar δ₀ : ℝ} (hρ₀ : 0 < ρ) (hδBar : 0 < δBar) (hδ₀ : 0 < δ₀) (hδ_le : δ₀ ≤ δBar)
    {C : Set E} {μ : ℝ}
    (hPL : IsIsolatedPLRegionWith F C (10 + alphaUpper * δBar * plNeighborhoodGradSup F C) μ)
    (θ₀ : E) {n : ℕ} (hθn : thetaSeq F θ₀ δ₀ ρ δBar 0 n ∈ C) :
    ∀ k : ℕ, n ≤ k → thetaSeq F θ₀ δ₀ ρ δBar 0 k ∈ C := by
  obtain ⟨_, hC_compact, _, _, _, _, hC_iso⟩ := isIsolatedPLRegionWith_iff.mp hPL
  set θ := thetaSeq F θ₀ δ₀ ρ δBar 0
  set δ := deltaSeq F θ₀ δ₀ ρ δBar 0
  have hC_bddAbove : BddAbove (F '' C) := (hC_compact.image hf.continuous).bddAbove
  intro k hnk; induction k with
  | zero => rcases Nat.eq_zero_of_le_zero hnk with rfl; exact hθn
  | succ k ih =>
    rcases eq_or_lt_of_le hnk with rfl | hlt
    · exact hθn
    · have hθk : θ k ∈ C := ih (Nat.lt_succ_iff.mp hlt)
      by_cases heq : θ (k + 1) = θ k
      · rw [heq]; exact hθk
      · obtain ⟨_, hψ_eq, harm⟩ := thetaSeq_succ_ne_armijo F θ₀ heq
        set ψ := innerPsiSeq F θ₀ δ₀ ρ δBar 0 k (exitIndexSeq F θ₀ δ₀ ρ δBar 0 k)
        have hδ_bounds := deltaSeq_bounds F θ₀ hδBar hδ₀ hδ_le (ρ := ρ) (ε := 0) k
        have hdrop_nonneg :
            0 ≤ ρ * δ k * innerAlphaSeq F θ₀ δ₀ ρ δBar 0 k 0 * ‖∇ F (θ k)‖ ^ 2 :=
          mul_nonneg (mul_nonneg (mul_nonneg hρ₀.le hδ_bounds.1.le)
            (innerAlphaSeq_pos F θ₀ δ₀ ρ δBar 0 k 0).le) (sq_nonneg _)
        have hFψ_lt : F ψ < F (θ k) := by linarith
        have hψ_in_Ck : ψ ∈ outerCompactSet F θ₀ δ₀ ρ δBar 0 k :=
          (result_compact_sets hf θ₀ hρ₀ hδBar hδ₀ hδ_le k).2.2.1 _ le_rfl
        rw [outerCompactSet_apply, Metric.mem_closedBall, outerCompactRadius_apply] at hψ_in_Ck
        have hgrad_le : gradSupOnBall F (θ k) ≤ plNeighborhoodGradSup F C :=
          gradSupOnBall_le_plNeighborhoodGradSup hf hC_compact hθk
        have hrad_le :
            10 + δ k * alphaUpper * gradSupOnBall F (θ k) ≤
              10 + alphaUpper * δBar * plNeighborhoodGradSup F C := by
          have h1 : δ k * alphaUpper ≤ alphaUpper * δBar := by
            linarith [mul_le_mul_of_nonneg_left hδ_bounds.2 alphaUpper_pos.le]
          linarith [mul_le_mul h1 hgrad_le (gradSupOnBall_nonneg F _)
            (mul_nonneg alphaUpper_pos.le hδBar.le)]
        have hinfDist_le :
            Metric.infDist ψ C ≤ 10 + alphaUpper * δBar * plNeighborhoodGradSup F C :=
          (Metric.infDist_le_dist_of_mem hθk).trans (hψ_in_Ck.trans hrad_le)
        change thetaSeq F θ₀ δ₀ ρ δBar 0 (k + 1) ∈ C
        rw [hψ_eq]; by_contra hψ_not_mem
        linarith [hC_iso ψ hψ_not_mem hinfDist_le, le_csSup hC_bddAbove ⟨θ k, hθk, rfl⟩]

/-- Once an outer iterate enters an isolated local Polyak-Łojasiewicz region `C` of radius
`10 + alphaUpper * δBar * plNeighborhoodGradSup F C`, the outer iterate range is bounded. -/
theorem isBounded_range_thetaSeq_of_isIsolatedPLRegionWith {F : E → ℝ} (hf : IsLocallyLipSmooth F)
    {ρ δBar δ₀ : ℝ} (hρ₀ : 0 < ρ) (hδBar : 0 < δBar) (hδ₀ : 0 < δ₀) (hδ_le : δ₀ ≤ δBar)
    {C : Set E} {μ : ℝ}
    (hPL : IsIsolatedPLRegionWith F C (10 + alphaUpper * δBar * plNeighborhoodGradSup F C) μ)
    (θ₀ : E) {n : ℕ} (hθn : thetaSeq F θ₀ δ₀ ρ δBar 0 n ∈ C) :
    Bornology.IsBounded (Set.range (thetaSeq F θ₀ δ₀ ρ δBar 0)) := by
  obtain ⟨_, hC_compact, _, _, _, _, _⟩ := isIsolatedPLRegionWith_iff.mp hPL
  set θ := thetaSeq F θ₀ δ₀ ρ δBar 0
  have htrap := thetaSeq_mem_of_isIsolatedPLRegionWith hf hρ₀ hδBar hδ₀ hδ_le hPL θ₀ hθn
  refine (((Set.finite_Iio n).image θ).isBounded.union hC_compact.isBounded).subset ?_
  rintro _ ⟨k, rfl⟩
  rcases lt_or_ge k n with hlt | hge
  · exact Or.inl ⟨k, hlt, rfl⟩
  · exact Or.inr (htrap k hge)

/-- Local linear convergence rate inside an isolated local Polyak-Łojasiewicz region `C` of radius
`10 + alphaUpper * δBar * plNeighborhoodGradSup F C` with PL constant `μ`: if `ℓ_τ = n` with
`θ_n ∈ C`, then either the method terminates in finite time at a stationary iterate in `C` with
`F(θ_m) ≤ F(θ_0)`, or all `ℓ_t` are finite, `δ_k ≥ δLower > 0` for all `k`, and for all `t ≥ τ`
both `θ_{ℓ_t} ∈ C` and `F(θ_{ℓ_t}) - sInf (F '' C) ≤ (1 - ρ * δLower * alphaLower * μ) ^ (t - τ) *`
`(F(θ_n) - sInf (F '' C))` hold. -/
theorem thm_locally_pl_convergence_rate {F : E → ℝ} {fStar ρ δBar δ₀ : ℝ}
    (hF_lb : IsLowerBounded F fStar) (hf : IsLocallyLipSmooth F)
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hδBar : 0 < δBar) (hδ₀ : 0 < δ₀) (hδ_le : δ₀ ≤ δBar)
    {C : Set E} {μ : ℝ}
    (hPL : IsIsolatedPLRegionWith F C (10 + alphaUpper * δBar * plNeighborhoodGradSup F C) μ)
    (θ₀ : E) {τ n : ℕ}
    (hτ : acceptedSubseq (thetaSeq F θ₀ δ₀ ρ δBar 0) τ = (n : ℕ))
    (hθn : thetaSeq F θ₀ δ₀ ρ δBar 0 n ∈ C) :
    let θ := thetaSeq F θ₀ δ₀ ρ δBar 0
    let δ := deltaSeq F θ₀ δ₀ ρ δBar 0
    let ℓ := acceptedSubseq θ
    (∃ t m : ℕ, ℓ t = (m : ℕ) ∧ θ m ∈ C ∧ F (θ m) ≤ F θ₀ ∧ ∇ F (θ m) = 0) ∨
      ((∀ t : ℕ, ℓ t < ⊤) ∧
        ∃ δLower : ℝ, 0 < δLower ∧ (∀ k : ℕ, δLower ≤ δ k) ∧
          ∀ t : ℕ, τ ≤ t →
            θ (ℓ t).toNat ∈ C ∧
              F (θ (ℓ t).toNat) - sInf (F '' C) ≤
                (1 - ρ * δLower * alphaLower * μ) ^ (t - τ) *
                  (F (θ n) - sInf (F '' C))) := by
  dsimp only
  set θ := thetaSeq F θ₀ δ₀ ρ δBar 0
  set δ := deltaSeq F θ₀ δ₀ ρ δBar 0
  set ℓ := acceptedSubseq θ
  obtain ⟨_, hC_compact, _, _, _, hPL_ineq, _⟩ := isIsolatedPLRegionWith_iff.mp hPL
  have htrap := thetaSeq_mem_of_isIsolatedPLRegionWith hf hρ₀ hδBar hδ₀ hδ_le hPL θ₀ hθn
  have hbdd :=
    isBounded_range_thetaSeq_of_isIsolatedPLRegionWith hf hρ₀ hδBar hδ₀ hδ_le hPL θ₀ hθn
  have hzout : (∃ t m : ℕ, ℓ t = (m : ℕ) ∧ F (θ m) ≤ F θ₀ ∧ ∇ F (θ m) = 0) ∨ (∀ t : ℕ, ℓ t < ⊤) :=
    match result_zoutendjik hF_lb hf θ₀ hρ₀ hρ₁ hδBar hδ₀ hδ_le with
    | Or.inl hstat => Or.inl hstat
    | Or.inr (Or.inl ⟨hfin, _, _⟩) => Or.inr hfin
    | Or.inr (Or.inr ⟨hfin, _, _⟩) => Or.inr hfin
  rcases hzout with hstat | hfin
  · obtain ⟨t₁, m, ht₁, hFm_le, hgrad_zero⟩ := hstat
    have hτ_le_t₁ : τ ≤ t₁ := by
      by_contra hnot_le
      have hlt : t₁ < τ := Nat.lt_of_not_ge hnot_le
      have hfrz := outerSeq_eq_of_norm_grad_le F θ₀ δ₀ ρ δBar 0 (m := m)
        (by rw [hgrad_zero, norm_zero])
      have hconst : ∀ k, m ≤ k → θ k = θ m := fun k hmk ↦ by
        simp only [θ, thetaSeq_apply, hfrz k hmk]
      have ht₁_succ_top : ℓ (t₁ + 1) = ⊤ := acceptedSubseq_succ_eq_top_of_const ht₁ hconst
      have hτ_top : ℓ τ = ⊤ :=
        top_le_iff.mp (ht₁_succ_top ▸ acceptedSubseq_monotone θ (Nat.succ_le_of_lt hlt))
      rw [hτ] at hτ_top
      exact ENat.natCast_ne_top n hτ_top
    have hnm : n ≤ m := by
      have hle : (n : ℕ∞) ≤ (m : ℕ∞) := by
        rw [← hτ, ← ht₁]; exact acceptedSubseq_monotone θ hτ_le_t₁
      exact ENat.natCast_le_natCast.mp hle
    exact Or.inl ⟨t₁, m, ht₁, htrap m hnm, hFm_le, hgrad_zero⟩
  · refine Or.inr ?_
    obtain ⟨⟨δLower, hδLower_pos, hδLower⟩, _⟩ :=
      result_adjustment_parameter_lower_bound hf θ₀ hρ₀ hρ₁ hδBar hδ₀ hδ_le hbdd
    have hmem_sub : ∀ t : ℕ, τ ≤ t → θ (ℓ t).toNat ∈ C := by
      intro t ht
      have ht_cast : ℓ t = ((ℓ t).toNat : ℕ) := (ENat.natCast_toNat (hfin t).ne).symm
      have hle : (n : ℕ∞) ≤ ((ℓ t).toNat : ℕ∞) := by
        rw [← hτ, ← ht_cast]; exact acceptedSubseq_monotone θ ht
      exact htrap (ℓ t).toNat (ENat.natCast_le_natCast.mp hle)
    have hC_bddBelow : BddBelow (F '' C) := (hC_compact.image hf.continuous).bddBelow
    set fInf := sInf (F '' C)
    set Δ : ℕ → ℝ := fun t ↦ F (θ (ℓ t).toNat) - fInf
    have hΔ_nonneg : ∀ t : ℕ, τ ≤ t → 0 ≤ Δ t := fun t ht ↦
      sub_nonneg.mpr (csInf_le hC_bddBelow ⟨θ (ℓ t).toNat, hmem_sub t ht, rfl⟩)
    have hc_nonneg : 0 ≤ ρ * δLower * alphaLower :=
      mul_nonneg (mul_nonneg hρ₀.le hδLower_pos.le) alphaLower_pos.le
    have hΔ_step : ∀ t : ℕ, τ ≤ t →
        (ρ * δLower * alphaLower * μ) * Δ t ≤ Δ t - Δ (t + 1) := by
      intro t ht
      have hdrop := objective_acceptedSubseq_succ_lt_of_delta_lower F θ₀ hρ₀ hδBar hδ₀ hδ_le
        hδLower (hfin (t + 1))
      have hmul := mul_le_mul_of_nonneg_left (hPL_ineq (θ (ℓ t).toNat) (hmem_sub t ht)) hc_nonneg
      have hrew : (ρ * δLower * alphaLower) * (μ * Δ t) =
          (ρ * δLower * alphaLower * μ) * Δ t := by ring
      dsimp only [Δ] at hmul hrew ⊢
      linarith
    have hpow := linear_descent_le_pow hΔ_nonneg hΔ_step
    have hτ_toNat : (ℓ τ).toNat = n := by rw [hτ, ENat.toNat_natCast]
    refine ⟨hfin, δLower, hδLower_pos, hδLower, fun t ht ↦ ⟨hmem_sub t ht, ?_⟩⟩
    have hrate := hpow t ht
    dsimp only [Δ] at hrate
    rwa [hτ_toNat] at hrate

/-- Existential variant of `thm_locally_pl_convergence_rate` taking `IsIsolatedPLRegion` directly
and extracting the witnessing PL constant `μ > 0`. -/
theorem thm_locally_pl_convergence_rate_of_isIsolatedPLRegion {F : E → ℝ} {fStar ρ δBar δ₀ : ℝ}
    (hF_lb : IsLowerBounded F fStar) (hf : IsLocallyLipSmooth F)
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hδBar : 0 < δBar) (hδ₀ : 0 < δ₀) (hδ_le : δ₀ ≤ δBar)
    {C : Set E}
    (hPL : IsIsolatedPLRegion F C (10 + alphaUpper * δBar * plNeighborhoodGradSup F C))
    (θ₀ : E) {τ n : ℕ}
    (hτ : acceptedSubseq (thetaSeq F θ₀ δ₀ ρ δBar 0) τ = (n : ℕ))
    (hθn : thetaSeq F θ₀ δ₀ ρ δBar 0 n ∈ C) :
    let θ := thetaSeq F θ₀ δ₀ ρ δBar 0
    let δ := deltaSeq F θ₀ δ₀ ρ δBar 0
    let ℓ := acceptedSubseq θ
    ∃ μ : ℝ, IsIsolatedPLRegionWith F C (10 + alphaUpper * δBar * plNeighborhoodGradSup F C) μ ∧
      ((∃ t m : ℕ, ℓ t = (m : ℕ) ∧ θ m ∈ C ∧ F (θ m) ≤ F θ₀ ∧ ∇ F (θ m) = 0) ∨
        ((∀ t : ℕ, ℓ t < ⊤) ∧
          ∃ δLower : ℝ, 0 < δLower ∧ (∀ k : ℕ, δLower ≤ δ k) ∧
            ∀ t : ℕ, τ ≤ t →
              θ (ℓ t).toNat ∈ C ∧
                F (θ (ℓ t).toNat) - sInf (F '' C) ≤
                  (1 - ρ * δLower * alphaLower * μ) ^ (t - τ) *
                    (F (θ n) - sInf (F '' C)))) := by
  dsimp only
  obtain ⟨μ, hμ⟩ := isIsolatedPLRegion_iff.mp hPL
  exact ⟨μ, hμ, thm_locally_pl_convergence_rate hF_lb hf hρ₀ hρ₁ hδBar hδ₀ hδ_le hμ θ₀ hτ hθn⟩

end LocalPLConvergenceRate

/-! ### 4. Concrete two-dimensional Euclidean witnesses -/

section ConcreteEuclideanWitnesses

/-- Half-squared Euclidean norm `x ↦ (1 / 2) * ‖x‖^2` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def quadObjective2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ‖x‖ ^ 2

theorem quadObjective2D_def :
    quadObjective2D = fun (x : EuclideanSpace ℝ (Fin 2)) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
  funext x; delta quadObjective2D; rfl

@[simp]
theorem quadObjective2D_apply (x : EuclideanSpace ℝ (Fin 2)) :
    quadObjective2D x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
  delta quadObjective2D; rfl

private lemma quadObjective2D_eq_mul_norm_sq_add :
    quadObjective2D = fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ) / 2 * ‖y‖ ^ 2 + 0 := by
  ext y; simp

/-- The gradient of `quadObjective2D` is the identity map `∇ quadObjective2D x = x`. -/
@[simp]
theorem gradient_quadObjective2D (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ quadObjective2D x = x := by
  rw [quadObjective2D_eq_mul_norm_sq_add]; simpa using TauCeti.gradient_mul_norm_sq_add 1 0 x

/-- `quadObjective2D` is everywhere Fréchet differentiable over `ℝ`. -/
theorem differentiable_quadObjective2D : Differentiable ℝ quadObjective2D := by
  rw [quadObjective2D_eq_mul_norm_sq_add]
  exact fun x ↦ (TauCeti.hasGradientAt_mul_norm_sq_add 1 0 x).differentiableAt

/-- `quadObjective2D` satisfies `IsLocallyLipSmooth`. -/
theorem isLocallyLipSmooth_quadObjective2D : IsLocallyLipSmooth quadObjective2D := by
  rw [isLocallyLipSmooth_iff]; refine ⟨differentiable_quadObjective2D, ?_⟩
  have hgrad : ∇ quadObjective2D = id := by ext x; simp
  rw [hgrad]; exact LipschitzWith.id.locallyLipschitz

/-- `quadObjective2D` is continuous and bounded below by `0`. -/
theorem isLowerBounded_quadObjective2D : IsLowerBounded quadObjective2D 0 := by
  rw [isLowerBounded_iff]; refine ⟨differentiable_quadObjective2D.continuous, fun x ↦ ?_⟩
  rw [quadObjective2D_apply]; positivity

/-- Every sublevel set `{ψ | quadObjective2D ψ ≤ s}` in `EuclideanSpace ℝ (Fin 2)` is bounded. -/
theorem isBounded_sublevel_quadObjective2D (s : ℝ) :
    Bornology.IsBounded {ψ : EuclideanSpace ℝ (Fin 2) | quadObjective2D ψ ≤ s} := by
  refine (Metric.isBounded_closedBall
      (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := √(max (2 * s) 0))).subset fun ψ hψ ↦ ?_
  change quadObjective2D ψ ≤ s at hψ
  rw [quadObjective2D_apply] at hψ; rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖ψ‖ ^ 2 ≤ max (2 * s) 0 := (by linarith : ‖ψ‖ ^ 2 ≤ 2 * s).trans (le_max_left _ _)
  exact (Real.sqrt_sq (norm_nonneg ψ)).symm.trans_le (Real.sqrt_le_sqrt hsq)

/-- On the unit closed ball `Metric.closedBall 0 1` in `EuclideanSpace ℝ (Fin 2)`, the infimum of
`quadObjective2D` equals `0`. -/
theorem sInf_quadObjective2D_closedBall_one :
    sInf (quadObjective2D '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) = 0 := by
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Metric.closedBall 0 1 := by simp
  refine le_antisymm ?_ ?_
  · have hbdd : BddBelow (quadObjective2D '' Metric.closedBall 0 1) :=
      ⟨0, by rintro _ ⟨x, _, rfl⟩; rw [quadObjective2D_apply]; positivity⟩
    exact (csInf_le hbdd ⟨0, h0_mem, rfl⟩).trans_eq (by simp)
  · refine le_csInf ⟨quadObjective2D 0, 0, h0_mem, rfl⟩ ?_
    rintro _ ⟨x, _, rfl⟩; rw [quadObjective2D_apply]; positivity

/-- On the unit closed ball `Metric.closedBall 0 1` in `EuclideanSpace ℝ (Fin 2)`, the supremum of
`quadObjective2D` equals `1 / 2`. -/
theorem sSup_quadObjective2D_closedBall_one :
    sSup (quadObjective2D '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) = 1 / 2 := by
  set e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he₀_norm : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e₀]
  have he₀_mem : e₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    simp [Metric.mem_closedBall, he₀_norm]
  have hub : ∀ y ∈ quadObjective2D '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      y ≤ 1 / 2 := by
    rintro _ ⟨x, hx, rfl⟩
    have hx_norm : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hx
    rw [quadObjective2D_apply]; nlinarith [norm_nonneg x]
  refine le_antisymm (csSup_le ⟨quadObjective2D e₀, e₀, he₀_mem, rfl⟩ hub) ?_
  calc (1 / 2 : ℝ) = quadObjective2D e₀ := by rw [quadObjective2D_apply, he₀_norm]; norm_num
    _ ≤ sSup (quadObjective2D '' Metric.closedBall 0 1) := le_csSup ⟨1 / 2, hub⟩ ⟨e₀, he₀_mem, rfl⟩

/-- The unit closed ball `Metric.closedBall 0 1` in `EuclideanSpace ℝ (Fin 2)` is an isolated
local Polyak-Łojasiewicz region for `quadObjective2D` with constant `μ = 2` and arbitrary positive
isolation radius `R > 0`. -/
theorem isIsolatedPLRegionWith_quadObjective2D_closedBall_one {R : ℝ} (hR : 0 < R) :
    IsIsolatedPLRegionWith quadObjective2D
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) R 2 := by
  rw [isIsolatedPLRegionWith_iff]
  refine ⟨differentiable_quadObjective2D, isCompact_closedBall 0 1,
    ⟨0, by simp⟩, hR, by norm_num, ?_, ?_⟩
  · intro θ _
    rw [sInf_quadObjective2D_closedBall_one, quadObjective2D_apply, gradient_quadObjective2D]
    linarith
  · intro θ hθ _
    have hgt1 : 1 < ‖θ‖ := by simpa [Metric.mem_closedBall] using hθ
    rw [sSup_quadObjective2D_closedBall_one, quadObjective2D_apply]
    nlinarith [norm_nonneg θ]

/-- Existential isolated local Polyak-Łojasiewicz region witness on `Metric.closedBall 0 1` for
every `R > 0`. -/
theorem isIsolatedPLRegion_quadObjective2D_closedBall_one {R : ℝ} (hR : 0 < R) :
    IsIsolatedPLRegion quadObjective2D (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) R :=
  (isIsolatedPLRegionWith_quadObjective2D_closedBall_one hR).isIsolatedPLRegion

/-- Joint non-vacuity instantiation on `EuclideanSpace ℝ (Fin 2)` at the non-stationary initial
iterate `θ₀ = (1, 1)` verifying the hypotheses and conclusions of `result_accept_new_iterates`,
`result_zoutendjik`, and `thm_rate_on_gradient`. -/
theorem quadObjective2D_global_rate_witness :
    let θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let θ := thetaSeq quadObjective2D θ₀ 1 (1 / 2) 2 0
    let δ := deltaSeq quadObjective2D θ₀ 1 (1 / 2) 2 0
    let ℓ := acceptedSubseq θ
    ∇ quadObjective2D θ₀ ≠ 0 ∧
      ℓ 1 < ⊤ ∧
      ((∃ t n : ℕ, ℓ t = (n : ℕ) ∧
          quadObjective2D (θ n) ≤ quadObjective2D θ₀ ∧ ∇ quadObjective2D (θ n) = 0) ∨
        Tendsto (fun k ↦ ‖∇ quadObjective2D (θ k)‖) atTop (𝓝 0)) ∧
      ((∃ t n : ℕ, ℓ t = (n : ℕ) ∧
          quadObjective2D (θ n) ≤ quadObjective2D θ₀ ∧ ∇ quadObjective2D (θ n) = 0) ∨
        ((∀ t : ℕ, ℓ t < ⊤) ∧
          ∃ δLower : ℝ, 0 < δLower ∧ (∀ k : ℕ, δLower ≤ δ k) ∧
            ∀ (T : ℕ) (hT : 0 < T),
              (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne')
                  (fun t ↦ ‖∇ quadObjective2D (θ (ℓ t).toNat)‖ ^ 2) ≤
                (quadObjective2D θ₀ - 0) / ((T : ℝ) * (1 / 2) * δLower * alphaLower))) := by
  dsimp only
  set θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hgrad_ne : ∇ quadObjective2D θ₀ ≠ 0 := by
    rw [gradient_quadObjective2D]; intro h0
    have hc0 : (θ₀ : Fin 2 → ℝ) 0 = 0 := by rw [h0]; rfl
    simp [θ₀] at hc0
  have haccept1 : acceptedSubseq (thetaSeq quadObjective2D θ₀ 1 (1 / 2) 2 0) 1 < ⊤ :=
    result_accept_new_iterates isLocallyLipSmooth_quadObjective2D θ₀
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (t := 0) (n := 0) (by simp) (by simpa using hgrad_ne)
  have hlev : ∃ (k : ℕ) (s : ℝ),
      quadObjective2D (thetaSeq quadObjective2D θ₀ 1 (1 / 2) 2 0 k) ≤ s ∧
        Bornology.IsBounded {ψ : EuclideanSpace ℝ (Fin 2) | quadObjective2D ψ ≤ s} :=
    ⟨0, quadObjective2D θ₀, by simp, isBounded_sublevel_quadObjective2D _⟩
  have hrate :=
    thm_rate_on_gradient isLowerBounded_quadObjective2D isLocallyLipSmooth_quadObjective2D
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) θ₀ hlev
  have hzout_tendsto :
      (∃ t n : ℕ, acceptedSubseq (thetaSeq quadObjective2D θ₀ 1 (1 / 2) 2 0) t = (n : ℕ) ∧
        quadObjective2D (thetaSeq quadObjective2D θ₀ 1 (1 / 2) 2 0 n) ≤ quadObjective2D θ₀ ∧
        ∇ quadObjective2D (thetaSeq quadObjective2D θ₀ 1 (1 / 2) 2 0 n) = 0) ∨
      Tendsto (fun k ↦ ‖∇ quadObjective2D (thetaSeq quadObjective2D θ₀ 1 (1 / 2) 2 0 k)‖)
        atTop (𝓝 0) := by
    rcases result_zoutendjik isLowerBounded_quadObjective2D isLocallyLipSmooth_quadObjective2D θ₀
        (δ₀ := 1) (ρ := 1 / 2) (δBar := 2)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) with
      hstat | ⟨_, _, htend⟩ | ⟨hfin3, hlim0, _⟩
    · exact Or.inl hstat
    · exact Or.inr htend
    · exfalso
      rcases hrate with ⟨t₁, m, ht₁, _, hg0⟩ | ⟨_, δLower, hδL_pos, hδL, _⟩
      · have hfrz := outerSeq_eq_of_norm_grad_le quadObjective2D θ₀ 1 (1 / 2) 2 0 (m := m)
          (by rw [hg0, norm_zero])
        have htop := acceptedSubseq_succ_eq_top_of_const ht₁ fun k hmk ↦ by
          simp only [thetaSeq_apply, hfrz k hmk]
        exact (hfin3 (t₁ + 1)).ne htop
      · have hle : ((δLower : ℝ) : EReal) ≤
            Filter.liminf
              (fun k ↦ ((deltaSeq quadObjective2D θ₀ 1 (1 / 2) 2 0 k : ℝ) : EReal)) atTop := by
          rw [Filter.liminf_eq]
          exact le_sSup (Filter.Eventually.of_forall fun k ↦ EReal.coe_le_coe_iff.mpr (hδL k))
        exact not_lt_of_ge (hle.trans_eq hlim0) (EReal.coe_pos.mpr hδL_pos)
  exact ⟨hgrad_ne, haccept1, hzout_tendsto, hrate⟩

/-- Joint non-vacuity instantiation of `IsIsolatedPLRegionWith`,
`thetaSeq_mem_of_isIsolatedPLRegionWith`, and `thm_locally_pl_convergence_rate` on
`EuclideanSpace ℝ (Fin 2)` with `C = Metric.closedBall 0 1`, `μ = 2`, and non-stationary initial
iterate `θ₀ = (1 / 2, 0) ∈ C`. -/
theorem quadObjective2D_local_pl_rate_witness :
    let C : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 2 : ℝ), 0]
    let θ := thetaSeq quadObjective2D θ₀ 1 (1 / 2) 2 0
    let δ := deltaSeq quadObjective2D θ₀ 1 (1 / 2) 2 0
    let ℓ := acceptedSubseq θ
    θ₀ ∈ C ∧
      ∇ quadObjective2D θ₀ ≠ 0 ∧
      IsIsolatedPLRegionWith quadObjective2D C
        (10 + alphaUpper * 2 * plNeighborhoodGradSup quadObjective2D C) 2 ∧
      (∀ k : ℕ, θ k ∈ C) ∧
      ((∃ t m : ℕ, ℓ t = (m : ℕ) ∧ θ m ∈ C ∧
          quadObjective2D (θ m) ≤ quadObjective2D θ₀ ∧ ∇ quadObjective2D (θ m) = 0) ∨
        ((∀ t : ℕ, ℓ t < ⊤) ∧
          ∃ δLower : ℝ, 0 < δLower ∧ (∀ k : ℕ, δLower ≤ δ k) ∧
            ∀ t : ℕ,
              θ (ℓ t).toNat ∈ C ∧
                quadObjective2D (θ (ℓ t).toNat) - sInf (quadObjective2D '' C) ≤
                  (1 - (1 / 2) * δLower * alphaLower * 2) ^ t *
                    (quadObjective2D (θ 0) - sInf (quadObjective2D '' C)))) := by
  dsimp only
  set C : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  set θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 2 : ℝ), 0]
  have hθ₀_norm : ‖θ₀‖ = 1 / 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [θ₀]
  have hθ₀_mem : θ₀ ∈ C := by rw [Metric.mem_closedBall, dist_zero_right, hθ₀_norm]; norm_num
  have hgrad_ne : ∇ quadObjective2D θ₀ ≠ 0 := by
    rw [gradient_quadObjective2D]; intro h0
    have hc0 : (θ₀ : Fin 2 → ℝ) 0 = 0 := by rw [h0]; rfl
    simp [θ₀] at hc0
  have hR_pos : 0 < 10 + alphaUpper * 2 * plNeighborhoodGradSup quadObjective2D C := by
    linarith [mul_nonneg (mul_nonneg alphaUpper_pos.le (by norm_num : (0 : ℝ) ≤ 2))
      (plNeighborhoodGradSup_nonneg quadObjective2D C)]
  have hPL := isIsolatedPLRegionWith_quadObjective2D_closedBall_one hR_pos
  have hθ0_mem : thetaSeq quadObjective2D θ₀ 1 (1 / 2) 2 0 0 ∈ C := by simpa using hθ₀_mem
  have htrap := thetaSeq_mem_of_isIsolatedPLRegionWith isLocallyLipSmooth_quadObjective2D
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hPL θ₀ hθ0_mem
  have hrate := thm_locally_pl_convergence_rate isLowerBounded_quadObjective2D
    isLocallyLipSmooth_quadObjective2D
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hPL θ₀ (τ := 0) (n := 0) (by simp) hθ0_mem
  refine ⟨hθ₀_mem, hgrad_ne, hPL, fun k ↦ htrap k (Nat.zero_le k), ?_⟩
  rcases hrate with hstat | ⟨hfin, δLower, hδL_pos, hδL, hlin⟩
  · exact Or.inl hstat
  · refine Or.inr ⟨hfin, δLower, hδL_pos, hδL, fun t ↦ ?_⟩
    obtain ⟨hmem, hle⟩ := hlin t (Nat.zero_le t)
    exact ⟨hmem, by simpa only [Nat.sub_zero] using hle⟩

end ConcreteEuclideanWitnesses

end Papers.arxiv_2503_03526
