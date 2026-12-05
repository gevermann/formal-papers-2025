module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. M. Mallikarjunaiah, "An $hp$-adaptive
   finite element framework for static cracks: The impact of pointwise density variations on
   mode I, mode II, and mixed-mode fracture", arXiv:2512.21443 (v1),
   https://arxiv.org/abs/2512.21443. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_21443.WeakFormulation

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Existence, Uniqueness, and Stability of Weak Solutions in the Elliptic Regime

Formalization of Section 3.3 (Theorem 1, `thm:existence_uniqueness`) of Mallikarjunaiah
(`arXiv:2512.21443v1`) on connected bounded Lipschitz domains `Ω ⊆ ℝ^d` (`0 < d`) with positive
Dirichlet boundary clamping `σ_∂(Γ_D) > 0`:
- Stampacchia variational inequality existence and uniqueness on `ellipticAdmissibleSet` (and any
  nonempty complete convex subset `K ⊆ ellipticAdmissibleSet`), interior-solution consistency, and
  unconditional uniqueness of exact weak solutions across the entire elliptic admissible regime.
- Constitutive dilatation thresholding onto `[ξMin, ξMax]` (`clampStrainInterval`,
  `thresholdedVolumetricStress`, `thresholdedElasticPairing`, `IsThresholdedWeakElasticSolution`),
  yielding global Browder-Minty / Lions-Stampacchia existence, uniqueness, and `H¹` energy
  stability for arbitrary `(f, u₀, G_N)`, together with exact consistency with un-thresholded
  Eq. (22) whenever the solution's volumetric strain stays in `[ξMin, ξMax]` a.e. (Theorem 1).
- Global well-posedness and stability in the classical linear elastic limit `β = 0` for arbitrary
  external data (`existsUnique_linearElastic_weakSolution`).
- Concrete 2D physical non-vacuity witness on the open unit disk `B(0, 1) ⊆ ℝ²` with density
  softening parameters `E₁ = 5/4, E₂ = -1/4, β = -1, [ξMin, ξMax] = [-1/2, 1/2], ξ_crit = -3/2`
  (`planarDiskWellPosedness_witness`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations
- Variational inequality well-posedness and unconditional elliptic uniqueness:
  `existsUnique_ellipticVariationalSolution`, `existsUnique_ellipticAdmissible_vi`,
  `eq_of_isWeakNonlinearElasticSolution`, `isWeakNonlinearElasticSolution_of_interior_vi`.
- Global dilatation-thresholded solvability, energy stability, and Theorem 1 consistency:
  `clampStrainInterval`, `thresholdedVolumetricStress`, `thresholdedElasticPairing`,
  `IsThresholdedWeakElasticSolution`, `thresholdedElasticOp`,
  `existsUnique_thresholdedWeakElasticSolution`,
  `existsUnique_weakSolution_of_thresholded_in_ellipticRegime`,
  `isWeakNonlinearElasticSolution_constW1pVec_zero_loads`.
- Linear elastic (`β = 0`) global solvability and 2D unit-disk witness:
  `nonlinearElasticPairing_beta_zero_eq_isotropicElasticBilin`,
  `existsUnique_linearElastic_weakSolution`, `planarDiskWellPosedness_witness`.

## Source correspondence
- Existence and uniqueness of weak solutions in the subcritical elliptic regime:
  Section 3.3, Theorem 1 (`hp_DDM_draft.tex`, lines 397-407).
-/

public section

noncomputable section

namespace Papers.arxiv_2512_21443

open Bornology Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

section EllipticVariationalWellPosedness

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- **Theorem 1 (Variational inequality well-posedness in the elliptic regime)**: on any nonempty
complete convex subset `K ⊆ ellipticAdmissibleSet` (including `ellipticAdmissibleSet` itself when
`div u₀ ∈ [ξMin, ξMax]` a.e.), `VI(K, 𝒜)` admits a unique solution in `K`. -/
theorem existsUnique_ellipticVariationalSolution (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD : Set (EuclideanSpace ℝ (Fin d))} (hΓD_meas : MeasurableSet ΓD)
    (hΓD_sub : ΓD ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓD_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD)
    {E₁ E₂ β ξMin ξMax DMin cBulk : ℝ} (hE₁ : 0 < E₁) (hDMin : 0 < DMin) (hcBulk : 0 < cBulk)
    (hDen : ∀ t ∈ Set.Icc ξMin ξMax, DMin ≤ constitutiveDenom E₁ E₂ (d : ℝ) β t)
    (hEll : ∀ t ∈ Set.Icc ξMin ξMax,
      cBulk ≤ 1 / E₁ + (d : ℝ) * scalarVolumetricStressDeriv E₁ E₂ (d : ℝ) β t)
    (u₀ : SobolevH1Vec Ω)
    (f : PiLp 2 fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (G_N : StrongDual ℝ (MixedDirichletH1Vec hd hΩ ΓD))
    {K : Set (MixedDirichletH1Vec hd hΩ ΓD)}
    (hK_sub : K ⊆ ellipticAdmissibleSet hd hΩ ΓD u₀ ξMin ξMax)
    (hK_ne : K.Nonempty) (hK_comp : IsComplete K) (hK_conv : Convex ℝ K) :
    ∃! w : MixedDirichletH1Vec hd hΩ ΓD,
      GameTheory.IsVariationalInequalitySol K
        (nonlinearElasticOp hd hΩ ΓD E₁ E₂ β u₀ f G_N ξMin ξMax DMin hDMin hDen) w := by
  obtain ⟨α, hα, hstrong⟩ := nonlinearElasticOp_stronglyMonotoneOn hd hΩ hconn hΓD_meas hΓD_sub
    hΓD_pos hE₁ hDMin hcBulk hDen hEll u₀ f G_N
  obtain ⟨L, _, hlip⟩ := nonlinearElasticOp_lipschitzOn hd hΩ ΓD hDMin hDen u₀ f G_N
  exact GameTheory.existsUnique_isVariationalInequalitySol_of_stronglyMonotone hK_ne hK_comp hK_conv
    hα (le_max_left α L)
    (fun w₁ hw₁ w₂ hw₂ ↦ hstrong w₁ (hK_sub hw₁) w₂ (hK_sub hw₂))
    (fun w₁ hw₁ w₂ hw₂ ↦ (hlip w₁ (hK_sub hw₁) w₂ (hK_sub hw₂)).trans
      (mul_le_mul_of_nonneg_right (le_max_right α L) (norm_nonneg _)))

/-- Direct specialization of `existsUnique_ellipticVariationalSolution` to the full closed convex
set `ellipticAdmissibleSet` whenever the Dirichlet lift `u₀` satisfies `div u₀ ∈ [ξMin, ξMax]` a.e.
on `Ω`. -/
theorem existsUnique_ellipticAdmissible_vi (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD : Set (EuclideanSpace ℝ (Fin d))} (hΓD_meas : MeasurableSet ΓD)
    (hΓD_sub : ΓD ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓD_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD)
    {E₁ E₂ β ξMin ξMax DMin cBulk : ℝ} (hE₁ : 0 < E₁) (hDMin : 0 < DMin) (hcBulk : 0 < cBulk)
    (hDen : ∀ t ∈ Set.Icc ξMin ξMax, DMin ≤ constitutiveDenom E₁ E₂ (d : ℝ) β t)
    (hEll : ∀ t ∈ Set.Icc ξMin ξMax,
      cBulk ≤ 1 / E₁ + (d : ℝ) * scalarVolumetricStressDeriv E₁ E₂ (d : ℝ) β t)
    (u₀ : SobolevH1Vec Ω)
    (hu₀ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      sobolevDivL u₀ x ∈ Set.Icc ξMin ξMax)
    (f : PiLp 2 fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (G_N : StrongDual ℝ (MixedDirichletH1Vec hd hΩ ΓD)) :
    ∃! w : MixedDirichletH1Vec hd hΩ ΓD,
      GameTheory.IsVariationalInequalitySol (ellipticAdmissibleSet hd hΩ ΓD u₀ ξMin ξMax)
        (nonlinearElasticOp hd hΩ ΓD E₁ E₂ β u₀ f G_N ξMin ξMax DMin hDMin hDen) w :=
  existsUnique_ellipticVariationalSolution hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hE₁ hDMin hcBulk
    hDen hEll u₀ f G_N Subset.rfl ⟨0, zero_mem_ellipticAdmissibleSet hd hΩ ΓD u₀ hu₀⟩
    (isComplete_ellipticAdmissibleSet hd hΩ ΓD u₀ ξMin ξMax)
    (convex_ellipticAdmissibleSet hd hΩ ΓD u₀ ξMin ξMax)

/-- **Theorem 1 (Unconditional uniqueness in the elliptic regime)**: any two weak solutions
`u₁, u₂ ∈ H¹(Ω; ℝ^d)` to Eq. (22) whose volumetric strains lie in the elliptic admissible regime
(`uₖ - u₀ ∈ ellipticAdmissibleSet`) must coincide. -/
theorem eq_of_isWeakNonlinearElasticSolution (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD : Set (EuclideanSpace ℝ (Fin d))} (hΓD_meas : MeasurableSet ΓD)
    (hΓD_sub : ΓD ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓD_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD)
    {E₁ E₂ β ξMin ξMax DMin cBulk : ℝ} (hE₁ : 0 < E₁) (hDMin : 0 < DMin) (hcBulk : 0 < cBulk)
    (hDen : ∀ t ∈ Set.Icc ξMin ξMax, DMin ≤ constitutiveDenom E₁ E₂ (d : ℝ) β t)
    (hEll : ∀ t ∈ Set.Icc ξMin ξMax,
      cBulk ≤ 1 / E₁ + (d : ℝ) * scalarVolumetricStressDeriv E₁ E₂ (d : ℝ) β t)
    {f : PiLp 2 fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u₀ : SobolevH1Vec Ω} {G_N : StrongDual ℝ (MixedDirichletH1Vec hd hΩ ΓD)}
    {u₁ u₂ : SobolevH1Vec Ω}
    (hsol₁ : IsWeakNonlinearElasticSolution hd hΩ ΓD E₁ E₂ β f u₀ G_N u₁)
    (hsol₂ : IsWeakNonlinearElasticSolution hd hΩ ΓD E₁ E₂ β f u₀ G_N u₂)
    (hadm₁ : (⟨u₁ - u₀, ((isWeakNonlinearElasticSolution_iff ..).mp hsol₁).1⟩ :
      MixedDirichletH1Vec hd hΩ ΓD) ∈ ellipticAdmissibleSet hd hΩ ΓD u₀ ξMin ξMax)
    (hadm₂ : (⟨u₂ - u₀, ((isWeakNonlinearElasticSolution_iff ..).mp hsol₂).1⟩ :
      MixedDirichletH1Vec hd hΩ ΓD) ∈ ellipticAdmissibleSet hd hΩ ΓD u₀ ξMin ξMax) :
    u₁ = u₂ := by
  rcases (isWeakNonlinearElasticSolution_iff ..).mp hsol₁ with ⟨hdir₁, hpde₁⟩
  rcases (isWeakNonlinearElasticSolution_iff ..).mp hsol₂ with ⟨hdir₂, hpde₂⟩
  let w₁ : MixedDirichletH1Vec hd hΩ ΓD := ⟨u₁ - u₀, hdir₁⟩
  let w₂ : MixedDirichletH1Vec hd hΩ ΓD := ⟨u₂ - u₀, hdir₂⟩
  obtain ⟨K, hK⟩ : ∃ K, K = ellipticAdmissibleSet hd hΩ ΓD u₀ ξMin ξMax := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A,
      A = nonlinearElasticOp hd hΩ ΓD E₁ E₂ β u₀ f G_N ξMin ξMax DMin hDMin hDen := ⟨_, rfl⟩
  have hA_eq (w : MixedDirichletH1Vec hd hΩ ΓD) (hw : w ∈ K) (y : MixedDirichletH1Vec hd hΩ ΓD) :
      ⟪A w, y⟫_ℝ =
        nonlinearElasticPairing E₁ E₂ β (u₀ + (w : SobolevH1Vec Ω)) (y : SobolevH1Vec Ω) -
          ⟪f, sobolevH1VecValueL (y : SobolevH1Vec Ω)⟫_ℝ - G_N y := by
    rw [hA]
    exact inner_nonlinearElasticOp_eq hd hΩ ΓD E₁ E₂ β u₀ f G_N ξMin ξMax DMin hDMin hDen
      (hK ▸ hw) y
  have hvi₁ : GameTheory.IsVariationalInequalitySol K A w₁ := by
    refine ⟨hK ▸ hadm₁, fun y _ ↦ ?_⟩
    have heq1 : nonlinearElasticPairing E₁ E₂ β (u₀ + (w₁ : SobolevH1Vec Ω))
        ((y - w₁ : MixedDirichletH1Vec hd hΩ ΓD) : SobolevH1Vec Ω) =
        ⟪f, sobolevH1VecValueL ((y - w₁ : MixedDirichletH1Vec hd hΩ ΓD) : SobolevH1Vec Ω)⟫_ℝ +
          G_N (y - w₁) := by
      have hu₁ : u₀ + (w₁ : SobolevH1Vec Ω) = u₁ := add_sub_cancel u₀ u₁
      exact (congrArg (fun z ↦ nonlinearElasticPairing E₁ E₂ β z _) hu₁).trans (hpde₁ (y - w₁))
    exact (le_of_eq (by linarith [heq1] : (0 : ℝ) = _)).trans_eq
      (hA_eq w₁ (hK ▸ hadm₁) (y - w₁)).symm
  have hvi₂ : GameTheory.IsVariationalInequalitySol K A w₂ := by
    refine ⟨hK ▸ hadm₂, fun y _ ↦ ?_⟩
    have heq2 : nonlinearElasticPairing E₁ E₂ β (u₀ + (w₂ : SobolevH1Vec Ω))
        ((y - w₂ : MixedDirichletH1Vec hd hΩ ΓD) : SobolevH1Vec Ω) =
        ⟪f, sobolevH1VecValueL ((y - w₂ : MixedDirichletH1Vec hd hΩ ΓD) : SobolevH1Vec Ω)⟫_ℝ +
          G_N (y - w₂) := by
      have hu₂ : u₀ + (w₂ : SobolevH1Vec Ω) = u₂ := add_sub_cancel u₀ u₂
      exact (congrArg (fun z ↦ nonlinearElasticPairing E₁ E₂ β z _) hu₂).trans (hpde₂ (y - w₂))
    exact (le_of_eq (by linarith [heq2] : (0 : ℝ) = _)).trans_eq
      (hA_eq w₂ (hK ▸ hadm₂) (y - w₂)).symm
  have hstrict : GameTheory.IsStrictlyMonotoneOperatorOn K A := by
    rw [hK, hA]
    exact nonlinearElasticOp_strictlyMonotoneOn hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hE₁ hDMin
      hcBulk hDen hEll u₀ f G_N
  have hw_eq : w₁ = w₂ :=
    GameTheory.eq_of_isVariationalInequalitySol_of_isStrictlyMonotoneOperatorOn hstrict hvi₁ hvi₂
  exact sub_left_injective (congrArg Subtype.val hw_eq)

private lemma inner_eq_zero_of_ball_subset_vi {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {K : Set V} {A : V → V} {w : V} (hvi : GameTheory.IsVariationalInequalitySol K A w)
    {r : ℝ} (hr : 0 < r) (hball : Metric.ball w r ⊆ K) (v : V) :
    ⟪A w, v⟫_ℝ = 0 := by
  by_cases hv : v = 0
  · rw [hv, inner_zero_right]
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let t : ℝ := r / (2 * ‖v‖)
    have ht_pos : 0 < t := div_pos hr (by positivity)
    have hplus_mem : w + t • v ∈ K := hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht_pos.le]
      dsimp only [t]; field_simp [hv_pos.ne']; linarith
    have hminus_mem : w - t • v ∈ K := hball <| by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg ht_pos.le]
      dsimp only [t]; field_simp [hv_pos.ne']; linarith
    have h1 : 0 ≤ ⟪A w, v⟫_ℝ := by
      have h := hvi.2 (w + t • v) hplus_mem
      rw [add_sub_cancel_left, real_inner_smul_right] at h
      exact (mul_nonneg_iff_of_pos_left ht_pos).mp h
    have h2 : ⟪A w, v⟫_ℝ ≤ 0 := by
      have h := hvi.2 (w - t • v) hminus_mem
      rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right, neg_nonneg] at h
      exact nonpos_of_mul_nonpos_right h ht_pos
    exact le_antisymm h2 h1

/-- Any variational inequality solution `w` lying in the norm-interior of
`K ⊆ ellipticAdmissibleSet` defines an exact weak solution `u₀ + w` to Eq. (22).
Note: on nonempty open domains, $H^1(\Omega) \not\hookrightarrow W^{1,\infty}(\Omega)$, so
`ellipticAdmissibleSet` has empty $H^1$-norm interior and `hball : Metric.ball w r ⊆ K` is
intended for finite-dimensional or $W^{1,\infty}$-regularized subsets; the non-vacuous continuous
existence results instead use `existsUnique_thresholdedWeakElasticSolution` and
`existsUnique_weakSolution_of_thresholded_in_ellipticRegime`. -/
theorem isWeakNonlinearElasticSolution_of_interior_vi (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) (E₁ E₂ β : ℝ) (u₀ : SobolevH1Vec Ω)
    (f : PiLp 2 fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (G_N : StrongDual ℝ (MixedDirichletH1Vec hd hΩ ΓD))
    (ξMin ξMax DMin : ℝ) (hDMin : 0 < DMin)
    (hDen : ∀ t ∈ Set.Icc ξMin ξMax, DMin ≤ constitutiveDenom E₁ E₂ (d : ℝ) β t)
    {K : Set (MixedDirichletH1Vec hd hΩ ΓD)}
    (hK_sub : K ⊆ ellipticAdmissibleSet hd hΩ ΓD u₀ ξMin ξMax)
    {w : MixedDirichletH1Vec hd hΩ ΓD}
    (hvi : GameTheory.IsVariationalInequalitySol K
      (nonlinearElasticOp hd hΩ ΓD E₁ E₂ β u₀ f G_N ξMin ξMax DMin hDMin hDen) w)
    {r : ℝ} (hr : 0 < r) (hball : Metric.ball w r ⊆ K) :
    IsWeakNonlinearElasticSolution hd hΩ ΓD E₁ E₂ β f u₀ G_N (u₀ + (w : SobolevH1Vec Ω)) := by
  rw [isWeakNonlinearElasticSolution_iff]
  refine ⟨by simp, fun v ↦ ?_⟩
  have hinner0 := inner_eq_zero_of_ball_subset_vi hvi hr hball v
  have heq := inner_nonlinearElasticOp_eq hd hΩ ΓD E₁ E₂ β u₀ f G_N ξMin ξMax DMin hDMin hDen
    (hK_sub hvi.1) v
  have h0 : nonlinearElasticPairing E₁ E₂ β (u₀ + (w : SobolevH1Vec Ω)) (v : SobolevH1Vec Ω) -
      ⟪f, sobolevH1VecValueL (v : SobolevH1Vec Ω)⟫_ℝ - G_N v = 0 := heq.symm.trans hinner0
  rw [sub_sub] at h0
  exact sub_eq_zero.mp h0

end EllipticVariationalWellPosedness

section ThresholdedGlobalWellPosedness

/-- Scalar projection clamping any volumetric strain `ξ ∈ ℝ` onto the subcritical elliptic interval
`[ξMin, ξMax]`. -/
def clampStrainInterval (ξMin ξMax ξ : ℝ) : ℝ :=
  max ξMin (min ξMax ξ)

theorem clampStrainInterval_def (ξMin ξMax ξ : ℝ) :
    clampStrainInterval ξMin ξMax ξ = max ξMin (min ξMax ξ) := by
  unfold clampStrainInterval; rfl

theorem clampStrainInterval_mem_Icc {ξMin ξMax : ℝ} (hle : ξMin ≤ ξMax) (ξ : ℝ) :
    clampStrainInterval ξMin ξMax ξ ∈ Set.Icc ξMin ξMax :=
  ⟨le_max_left _ _, max_le hle (min_le_left _ _)⟩

@[simp]
theorem clampStrainInterval_eq_self {ξMin ξMax ξ : ℝ} (hξ : ξ ∈ Set.Icc ξMin ξMax) :
    clampStrainInterval ξMin ξMax ξ = ξ := by
  rw [clampStrainInterval_def, min_eq_right hξ.2, max_eq_right hξ.1]

private lemma clampStrainInterval_sub_bounds (ξMin ξMax a b : ℝ) (hab : a ≤ b) :
    0 ≤ clampStrainInterval ξMin ξMax b - clampStrainInterval ξMin ξMax a ∧
      clampStrainInterval ξMin ξMax b - clampStrainInterval ξMin ξMax a ≤ b - a := by
  have hm_lo : min ξMax a ≤ min ξMax b := min_le_min_left ξMax hab
  have hm_hi : min ξMax b - min ξMax a ≤ b - a := by
    rcases le_total ξMax a with ha | ha <;> rcases le_total ξMax b with hb | hb <;>
      simp only [min_eq_left, min_eq_right, ha, hb] <;> linarith
  refine ⟨sub_nonneg.mpr (max_le_max_left ξMin hm_lo), ?_⟩
  rcases le_total ξMin (min ξMax a) with h1 | h1 <;>
    rcases le_total ξMin (min ξMax b) with h2 | h2 <;>
    simp only [clampStrainInterval_def, max_eq_left, max_eq_right, h1, h2] <;> linarith

theorem abs_clampStrainInterval_sub_le (ξMin ξMax ξ₁ ξ₂ : ℝ) :
    |clampStrainInterval ξMin ξMax ξ₁ - clampStrainInterval ξMin ξMax ξ₂| ≤ |ξ₁ - ξ₂| := by
  rcases le_total ξ₂ ξ₁ with h | h
  · obtain ⟨h0, h1⟩ := clampStrainInterval_sub_bounds ξMin ξMax ξ₂ ξ₁ h
    rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr h)]; exact h1
  · obtain ⟨h0, h1⟩ := clampStrainInterval_sub_bounds ξMin ξMax ξ₁ ξ₂ h
    rw [← abs_neg, neg_sub, abs_of_nonneg h0, ← abs_neg (ξ₁ - ξ₂), neg_sub,
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact h1

private lemma clampStrainInterval_mul_sub_bounds (ξMin ξMax ξ₁ ξ₂ : ℝ) :
    0 ≤ (clampStrainInterval ξMin ξMax ξ₁ - clampStrainInterval ξMin ξMax ξ₂) * (ξ₁ - ξ₂) ∧
      (clampStrainInterval ξMin ξMax ξ₁ - clampStrainInterval ξMin ξMax ξ₂) * (ξ₁ - ξ₂) ≤
        (ξ₁ - ξ₂) ^ 2 := by
  rcases le_total ξ₂ ξ₁ with h | h
  · obtain ⟨h0, h1⟩ := clampStrainInterval_sub_bounds ξMin ξMax ξ₂ ξ₁ h
    have hd : 0 ≤ ξ₁ - ξ₂ := sub_nonneg.mpr h
    exact ⟨mul_nonneg h0 hd, by nlinarith⟩
  · obtain ⟨h0, h1⟩ := clampStrainInterval_sub_bounds ξMin ξMax ξ₁ ξ₂ h
    have hd : 0 ≤ ξ₂ - ξ₁ := sub_nonneg.mpr h
    have heq : (clampStrainInterval ξMin ξMax ξ₁ - clampStrainInterval ξMin ξMax ξ₂) * (ξ₁ - ξ₂) =
        (clampStrainInterval ξMin ξMax ξ₂ - clampStrainInterval ξMin ξMax ξ₁) * (ξ₂ - ξ₁) := by ring
    have hsq : (ξ₁ - ξ₂) ^ 2 = (ξ₂ - ξ₁) ^ 2 := by ring
    rw [heq, hsq]
    exact ⟨mul_nonneg h0 hd, by nlinarith⟩

/-- Dilatation-thresholded scalar volumetric stress `h_clamp(ξ) = h(clamp_{[ξMin, ξMax]}(ξ))`,
globally bounded, monotone-compatible, and Lipschitz on all of `ℝ`, agreeing identically with
`scalarVolumetricStress` on `[ξMin, ξMax]`. -/
def thresholdedVolumetricStress (E₁ E₂ dim β ξMin ξMax ξ : ℝ) : ℝ :=
  scalarVolumetricStress E₁ E₂ dim β (clampStrainInterval ξMin ξMax ξ)

theorem thresholdedVolumetricStress_def (E₁ E₂ dim β ξMin ξMax ξ : ℝ) :
    thresholdedVolumetricStress E₁ E₂ dim β ξMin ξMax ξ =
      scalarVolumetricStress E₁ E₂ dim β (clampStrainInterval ξMin ξMax ξ) := by
  unfold thresholdedVolumetricStress; rfl

@[simp]
theorem thresholdedVolumetricStress_eq_of_mem_Icc {E₁ E₂ dim β ξMin ξMax ξ : ℝ}
    (hξ : ξ ∈ Set.Icc ξMin ξMax) :
    thresholdedVolumetricStress E₁ E₂ dim β ξMin ξMax ξ =
      scalarVolumetricStress E₁ E₂ dim β ξ := by
  rw [thresholdedVolumetricStress_def, clampStrainInterval_eq_self hξ]

private lemma measurable_thresholdedVolumetricStress (E₁ E₂ dim β ξMin ξMax : ℝ) :
    Measurable (thresholdedVolumetricStress E₁ E₂ dim β ξMin ξMax) := by
  have hclamp : Measurable (clampStrainInterval ξMin ξMax) :=
    measurable_const.max (measurable_const.min measurable_id)
  have hscal : Measurable (scalarVolumetricStress E₁ E₂ dim β) := by
    have heq : scalarVolumetricStress E₁ E₂ dim β =
        fun t ↦ -E₂ * ((t + β * t ^ 2) / (E₁ + dim * E₂ * (1 + β * t))) := by
      ext t; rw [scalarVolumetricStress_def, constitutiveDenom_def]
    rw [heq]
    exact ((measurable_id.add (measurable_const.mul (measurable_id.pow_const 2))).div
      (measurable_const.add (measurable_const.mul
        (measurable_const.add (measurable_const.mul measurable_id))))).const_mul (-E₂)
  exact hscal.comp hclamp

theorem abs_thresholdedVolumetricStress_le {E₁ E₂ dim β ξMin ξMax DMin : ℝ}
    (hle : ξMin ≤ ξMax) (hDMin : 0 < DMin)
    (hDen : ∀ t ∈ Set.Icc ξMin ξMax, DMin ≤ constitutiveDenom E₁ E₂ dim β t) (ξ : ℝ) :
    |thresholdedVolumetricStress E₁ E₂ dim β ξMin ξMax ξ| ≤
      |E₂| * ((max |ξMin| |ξMax| + |β| * (max |ξMin| |ξMax|) ^ 2) / DMin) :=
  abs_scalarVolumetricStress_le hDMin hDen (clampStrainInterval_mem_Icc hle ξ)

theorem thresholdedVolumetricStress_lipschitz {E₁ E₂ dim β ξMin ξMax DMin Mh : ℝ}
    (hle : ξMin ≤ ξMax) (hDMin : 0 < DMin) (hMh : 0 ≤ Mh)
    (hDen : ∀ t ∈ Set.Icc ξMin ξMax, DMin ≤ constitutiveDenom E₁ E₂ dim β t)
    (hDeriv : ∀ t ∈ Set.Icc ξMin ξMax, |scalarVolumetricStressDeriv E₁ E₂ dim β t| ≤ Mh)
    (ξ₁ ξ₂ : ℝ) :
    |thresholdedVolumetricStress E₁ E₂ dim β ξMin ξMax ξ₁ -
      thresholdedVolumetricStress E₁ E₂ dim β ξMin ξMax ξ₂| ≤ Mh * |ξ₁ - ξ₂| := by
  obtain ⟨ξBar, hBar, hslope⟩ := scalarVolumetricStress_sub_eq_slope_mul hDMin hDen
    (clampStrainInterval_mem_Icc hle ξ₁) (clampStrainInterval_mem_Icc hle ξ₂)
  rw [thresholdedVolumetricStress_def, thresholdedVolumetricStress_def, hslope, abs_mul]
  exact mul_le_mul (hDeriv ξBar hBar) (abs_clampStrainInterval_sub_le ξMin ξMax ξ₁ ξ₂)
    (abs_nonneg _) hMh

theorem thresholdedVolumetricStress_sub_mul_ge {E₁ E₂ dim β ξMin ξMax DMin cBulk : ℝ}
    (hdim : 0 < dim) (hle : ξMin ≤ ξMax) (hDMin : 0 < DMin)
    (hDen : ∀ t ∈ Set.Icc ξMin ξMax, DMin ≤ constitutiveDenom E₁ E₂ dim β t)
    (hEll : ∀ t ∈ Set.Icc ξMin ξMax,
      cBulk ≤ 1 / E₁ + dim * scalarVolumetricStressDeriv E₁ E₂ dim β t)
    (ξ₁ ξ₂ : ℝ) :
    min 0 ((cBulk - 1 / E₁) / dim) * (ξ₁ - ξ₂) ^ 2 ≤
      (thresholdedVolumetricStress E₁ E₂ dim β ξMin ξMax ξ₁ -
        thresholdedVolumetricStress E₁ E₂ dim β ξMin ξMax ξ₂) * (ξ₁ - ξ₂) := by
  obtain ⟨ξBar, hBar, hslope⟩ := scalarVolumetricStress_sub_eq_slope_mul hDMin hDen
    (clampStrainInterval_mem_Icc hle ξ₁) (clampStrainInterval_mem_Icc hle ξ₂)
  obtain ⟨hmul0, hmul_sq⟩ := clampStrainInterval_mul_sub_bounds ξMin ξMax ξ₁ ξ₂
  set s : ℝ := scalarVolumetricStressDeriv E₁ E₂ dim β ξBar
  set c_lo : ℝ := min 0 ((cBulk - 1 / E₁) / dim)
  have hclo_nonpos : c_lo ≤ 0 := min_le_left _ _
  have hclo_le_s : c_lo ≤ s :=
    (min_le_right _ _).trans ((div_le_iff₀' hdim).mpr (by linarith [hEll ξBar hBar]))
  rw [thresholdedVolumetricStress_def, thresholdedVolumetricStress_def, hslope, mul_assoc]
  rcases le_or_gt 0 s with hs | hs
  · exact (mul_nonpos_of_nonpos_of_nonneg hclo_nonpos (sq_nonneg _)).trans (mul_nonneg hs hmul0)
  · calc c_lo * (ξ₁ - ξ₂) ^ 2 ≤ s * (ξ₁ - ξ₂) ^ 2 :=
          mul_le_mul_of_nonneg_right hclo_le_s (sq_nonneg _)
      _ ≤ s * ((clampStrainInterval ξMin ξMax ξ₁ - clampStrainInterval ξMin ξMax ξ₂) *
            (ξ₁ - ξ₂)) :=
          mul_le_mul_of_nonpos_left hmul_sq hs.le

section DomainThresholdedOperator

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Globally defined dilatation-thresholded nonlinear elastic semilinear form on
`SobolevH1Vec Ω`. -/
def thresholdedElasticPairing (E₁ E₂ β ξMin ξMax : ℝ) (u v : SobolevH1Vec Ω) : ℝ :=
  (1 / E₁) * ⟪sobolevSymmStrainL u, sobolevSymmStrainL v⟫_ℝ +
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      thresholdedVolumetricStress E₁ E₂ (d : ℝ) β ξMin ξMax (sobolevDivL u x) * sobolevDivL v x

theorem thresholdedElasticPairing_def (E₁ E₂ β ξMin ξMax : ℝ) (u v : SobolevH1Vec Ω) :
    thresholdedElasticPairing E₁ E₂ β ξMin ξMax u v =
      (1 / E₁) * ⟪sobolevSymmStrainL u, sobolevSymmStrainL v⟫_ℝ +
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          thresholdedVolumetricStress E₁ E₂ (d : ℝ) β ξMin ξMax (sobolevDivL u x) *
            sobolevDivL v x := by
  unfold thresholdedElasticPairing; rfl

/-- Weak solution predicate for the globally regularized (dilatation-thresholded) elasticity BVP. -/
def IsThresholdedWeakElasticSolution (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) (E₁ E₂ β ξMin ξMax : ℝ)
    (f : PiLp 2 fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u₀ : SobolevH1Vec Ω) (G_N : StrongDual ℝ (MixedDirichletH1Vec hd hΩ ΓD))
    (u : SobolevH1Vec Ω) : Prop :=
  u - u₀ ∈ mixedDirichletSubmodule hd hΩ ΓD ∧
    ∀ v : MixedDirichletH1Vec hd hΩ ΓD,
      thresholdedElasticPairing E₁ E₂ β ξMin ξMax u (v : SobolevH1Vec Ω) =
        ⟪f, sobolevH1VecValueL (v : SobolevH1Vec Ω)⟫_ℝ + G_N v

@[simp]
theorem isThresholdedWeakElasticSolution_iff (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) (E₁ E₂ β ξMin ξMax : ℝ)
    (f : PiLp 2 fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u₀ : SobolevH1Vec Ω) (G_N : StrongDual ℝ (MixedDirichletH1Vec hd hΩ ΓD))
    (u : SobolevH1Vec Ω) :
    IsThresholdedWeakElasticSolution hd hΩ ΓD E₁ E₂ β ξMin ξMax f u₀ G_N u ↔
      u - u₀ ∈ mixedDirichletSubmodule hd hΩ ΓD ∧
        ∀ v : MixedDirichletH1Vec hd hΩ ΓD,
          thresholdedElasticPairing E₁ E₂ β ξMin ξMax u (v : SobolevH1Vec Ω) =
            ⟪f, sobolevH1VecValueL (v : SobolevH1Vec Ω)⟫_ℝ + G_N v := by
  unfold IsThresholdedWeakElasticSolution; exact Iff.rfl

private lemma memLp_thresholdedVolumetricStress_div
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {E₁ E₂ β ξMin ξMax DMin : ℝ} (hle : ξMin ≤ ξMax) (hDMin : 0 < DMin)
    (hDen : ∀ t ∈ Set.Icc ξMin ξMax, DMin ≤ constitutiveDenom E₁ E₂ (d : ℝ) β t)
    (u : SobolevH1Vec Ω) :
    MemLp (fun x ↦ thresholdedVolumetricStress E₁ E₂ (d : ℝ) β ξMin ξMax (sobolevDivL u x)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]; exact (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top⟩
  let C_h : ℝ := |E₂| * ((max |ξMin| |ξMax| + |β| * (max |ξMin| |ξMax|) ^ 2) / DMin)
  refine MemLp.of_bound
    ((measurable_thresholdedVolumetricStress E₁ E₂ (d : ℝ) β ξMin ξMax).comp_aemeasurable
      (Lp.aestronglyMeasurable (sobolevDivL u)).aemeasurable).aestronglyMeasurable
    C_h (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_thresholdedVolumetricStress_le hle hDMin hDen (sobolevDivL u x)

/-- Whenever `div u ∈ [ξMin, ξMax]` a.e. on `Ω`, `thresholdedElasticPairing` agrees identically
with the exact un-thresholded `nonlinearElasticPairing` of Eq. (22). -/
theorem thresholdedElasticPairing_eq_nonlinearElasticPairing
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {E₁ E₂ β ξMin ξMax DMin : ℝ} (hle : ξMin ≤ ξMax) (hDMin : 0 < DMin)
    (hDen : ∀ t ∈ Set.Icc ξMin ξMax, DMin ≤ constitutiveDenom E₁ E₂ (d : ℝ) β t)
    {u : SobolevH1Vec Ω}
    (hu : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      sobolevDivL u x ∈ Set.Icc ξMin ξMax)
    (v : SobolevH1Vec Ω) :
    thresholdedElasticPairing E₁ E₂ β ξMin ξMax u v = nonlinearElasticPairing E₁ E₂ β u v := by
  have hint_th : Integrable (fun x ↦
      thresholdedVolumetricStress E₁ E₂ (d : ℝ) β ξMin ξMax (sobolevDivL u x) * sobolevDivL v x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (memLp_thresholdedVolumetricStress_div hΩ hle hDMin hDen u).integrable_mul
      (Lp.memLp (sobolevDivL v))
  have hae : (fun x ↦
      thresholdedVolumetricStress E₁ E₂ (d : ℝ) β ξMin ξMax (sobolevDivL u x) * sobolevDivL v x) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ scalarVolumetricStress E₁ E₂ (d : ℝ) β (sobolevDivL u x) * sobolevDivL v x := by
    filter_upwards [hu] with x hx
    rw [thresholdedVolumetricStress_eq_of_mem_Icc hx]
  rw [thresholdedElasticPairing_def,
    nonlinearElasticPairing_eq_inner_add_integral (hint_th.congr hae), integral_congr_ae hae]

private lemma sobolevDivL_add_ae' (v₁ v₂ : SobolevH1Vec Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      sobolevDivL (v₁ + v₂) x = sobolevDivL v₁ x + sobolevDivL v₂ x := by
  have hpt : ∀ x, sobolevDivL (v₁ + v₂) x = (sobolevDivL v₁ + sobolevDivL v₂) x :=
    fun x ↦ congrArg (fun f ↦ f x) (map_add sobolevDivL v₁ v₂)
  filter_upwards [Lp.coeFn_add (sobolevDivL v₁) (sobolevDivL v₂)] with x hx
  rw [hpt, hx, Pi.add_apply]

private lemma sobolevDivL_sub_ae' (v₁ v₂ : SobolevH1Vec Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      sobolevDivL (v₁ - v₂) x = sobolevDivL v₁ x - sobolevDivL v₂ x := by
  have hpt : ∀ x, sobolevDivL (v₁ - v₂) x = (sobolevDivL v₁ - sobolevDivL v₂) x :=
    fun x ↦ congrArg (fun f ↦ f x) (map_sub sobolevDivL v₁ v₂)
  filter_upwards [Lp.coeFn_sub (sobolevDivL v₁) (sobolevDivL v₂)] with x hx
  rw [hpt, hx, Pi.sub_apply]

private lemma sobolevDivL_smul_ae' (c : ℝ) (v : SobolevH1Vec Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      sobolevDivL (c • v) x = c * sobolevDivL v x := by
  have hpt : ∀ x, sobolevDivL (c • v) x = (c • sobolevDivL v) x :=
    fun x ↦ congrArg (fun f ↦ f x) (map_smul sobolevDivL c v)
  filter_upwards [Lp.coeFn_smul c (sobolevDivL v)] with x hx
  rw [hpt, hx, Pi.smul_apply, smul_eq_mul]

private lemma thresholdedElasticPairing_add_right
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {E₁ E₂ β ξMin ξMax DMin : ℝ} (hle : ξMin ≤ ξMax) (hDMin : 0 < DMin)
    (hDen : ∀ t ∈ Set.Icc ξMin ξMax, DMin ≤ constitutiveDenom E₁ E₂ (d : ℝ) β t)
    (u v₁ v₂ : SobolevH1Vec Ω) :
    thresholdedElasticPairing E₁ E₂ β ξMin ξMax u (v₁ + v₂) =
      thresholdedElasticPairing E₁ E₂ β ξMin ξMax u v₁ +
        thresholdedElasticPairing E₁ E₂ β ξMin ξMax u v₂ := by
  have hmem := memLp_thresholdedVolumetricStress_div hΩ hle hDMin hDen u
  have hi₁ : Integrable (fun x ↦
      thresholdedVolumetricStress E₁ E₂ (d : ℝ) β ξMin ξMax (sobolevDivL u x) * sobolevDivL v₁ x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    hmem.integrable_mul (Lp.memLp (sobolevDivL v₁))
  have hi₂ : Integrable (fun x ↦
      thresholdedVolumetricStress E₁ E₂ (d : ℝ) β ξMin ξMax (sobolevDivL u x) * sobolevDivL v₂ x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    hmem.integrable_mul (Lp.memLp (sobolevDivL v₂))
  have hae : (fun x ↦ thresholdedVolumetricStress E₁ E₂ (d : ℝ) β ξMin ξMax (sobolevDivL u x) *
      sobolevDivL (v₁ + v₂) x) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ thresholdedVolumetricStress E₁ E₂ (d : ℝ) β ξMin ξMax (sobolevDivL u x) *
          sobolevDivL v₁ x +
        thresholdedVolumetricStress E₁ E₂ (d : ℝ) β ξMin ξMax (sobolevDivL u x) *
          sobolevDivL v₂ x := by
    filter_upwards [sobolevDivL_add_ae' v₁ v₂] with x hx; rw [hx]; ring
  have hlin : (1 / E₁) * ⟪sobolevSymmStrainL u, sobolevSymmStrainL (v₁ + v₂)⟫_ℝ =
      (1 / E₁) * ⟪sobolevSymmStrainL u, sobolevSymmStrainL v₁⟫_ℝ +
        (1 / E₁) * ⟪sobolevSymmStrainL u, sobolevSymmStrainL v₂⟫_ℝ := by
    rw [map_add, inner_add_right, mul_add]
  have hint_eq := (integral_congr_ae hae).trans (integral_add hi₁ hi₂)
  exact (thresholdedElasticPairing_def E₁ E₂ β ξMin ξMax u (v₁ + v₂)).trans
    ((congrArg₂ HAdd.hAdd hlin hint_eq).trans
      ((add_add_add_comm _ _ _ _).trans
        (congrArg₂ HAdd.hAdd (thresholdedElasticPairing_def E₁ E₂ β ξMin ξMax u v₁).symm
          (thresholdedElasticPairing_def E₁ E₂ β ξMin ξMax u v₂).symm)))

private lemma thresholdedElasticPairing_smul_right
    (E₁ E₂ β ξMin ξMax : ℝ) (u : SobolevH1Vec Ω) (c : ℝ) (v : SobolevH1Vec Ω) :
    thresholdedElasticPairing E₁ E₂ β ξMin ξMax u (c • v) =
      c * thresholdedElasticPairing E₁ E₂ β ξMin ξMax u v := by
  have hae : (fun x ↦ thresholdedVolumetricStress E₁ E₂ (d : ℝ) β ξMin ξMax (sobolevDivL u x) *
      sobolevDivL (c • v) x) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ c * (thresholdedVolumetricStress E₁ E₂ (d : ℝ) β ξMin ξMax (sobolevDivL u x) *
        sobolevDivL v x) := by
    filter_upwards [sobolevDivL_smul_ae' c v] with x hx; rw [hx]; ring
  have hlin : (1 / E₁) * ⟪sobolevSymmStrainL u, sobolevSymmStrainL (c • v)⟫_ℝ =
      c * ((1 / E₁) * ⟪sobolevSymmStrainL u, sobolevSymmStrainL v⟫_ℝ) := by
    rw [map_smul, real_inner_smul_right, mul_left_comm]
  have hint_eq := (integral_congr_ae hae).trans (integral_const_mul c _)
  exact (thresholdedElasticPairing_def E₁ E₂ β ξMin ξMax u (c • v)).trans
    ((congrArg₂ HAdd.hAdd hlin hint_eq).trans
      ((mul_add c _ _).symm.trans
        (congrArg (c * ·) (thresholdedElasticPairing_def E₁ E₂ β ξMin ξMax u v).symm)))

private lemma abs_mul_inner_le_of_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (c : ℝ) (x y : H) {nv : ℝ} (hy : ‖y‖ ≤ nv) :
    |c * ⟪x, y⟫_ℝ| ≤ (|c| * ‖x‖) * nv := by
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((abs_real_inner_le_norm x y).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg x)))
    (abs_nonneg c)

private lemma mul_mul_mul_assoc (a b c x : ℝ) : a * (b * (c * x)) = (a * b * c) * x := by ring

private lemma thresholdedElasticPairing_bound
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {E₁ E₂ β ξMin ξMax DMin : ℝ} (hle : ξMin ≤ ξMax) (hDMin : 0 < DMin)
    (hDen : ∀ t ∈ Set.Icc ξMin ξMax, DMin ≤ constitutiveDenom E₁ E₂ (d : ℝ) β t)
    (u v : SobolevH1Vec Ω) :
    let C_h : ℝ := |E₂| * ((max |ξMin| |ξMax| + |β| * (max |ξMin| |ξMax|) ^ 2) / DMin)
    let volΩ : ℝ := (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal
    |thresholdedElasticPairing E₁ E₂ β ξMin ξMax u v| ≤
      (|1 / E₁| * ‖sobolevSymmStrainL u‖ + C_h * Real.sqrt volΩ * Real.sqrt (d : ℝ)) * ‖v‖ := by
  intro C_h volΩ
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top⟩
  have hint_vol : Integrable (fun x ↦
      thresholdedVolumetricStress E₁ E₂ (d : ℝ) β ξMin ξMax (sobolevDivL u x) * sobolevDivL v x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (memLp_thresholdedVolumetricStress_div hΩ hle hDMin hDen u).integrable_mul (Lp.memLp _)
  have hCh : 0 ≤ C_h := by
    have hR : 0 ≤ max |ξMin| |ξMax| := (abs_nonneg ξMin).trans (le_max_left _ _)
    dsimp only [C_h]; positivity
  have hvol_le : |∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      thresholdedVolumetricStress E₁ E₂ (d : ℝ) β ξMin ξMax (sobolevDivL u x) * sobolevDivL v x| ≤
      (C_h * Real.sqrt volΩ * Real.sqrt (d : ℝ)) * ‖v‖ := by
    have h1 : |∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        thresholdedVolumetricStress E₁ E₂ (d : ℝ) β ξMin ξMax (sobolevDivL u x) * sobolevDivL v x| ≤
        C_h * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), |sobolevDivL v x| := by
      rw [← integral_const_mul]
      refine abs_integral_le_integral_abs.trans (integral_mono_ae hint_vol.abs
        (((Lp.memLp (sobolevDivL v)).integrable one_le_two).abs.const_mul C_h)
        (Filter.Eventually.of_forall fun x ↦ ?_))
      dsimp only
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right
        (abs_thresholdedVolumetricStress_le hle hDMin hDen _) (abs_nonneg _)
    have h2 := mul_le_mul_of_nonneg_left (integral_abs_sobolevDivL_le hΩ v) hCh
    have h3 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (norm_sobolevDivL_le_sqrt_dim_mul_h1 v) (Real.sqrt_nonneg volΩ))
      hCh
    exact h1.trans (h2.trans (h3.trans_eq (mul_mul_mul_assoc C_h _ _ _)))
  have hlin_le := abs_mul_inner_le_of_le (1 / E₁) (sobolevSymmStrainL u) (sobolevSymmStrainL v)
    (norm_sobolevSymmStrainL_le_h1 v)
  rw [thresholdedElasticPairing_def]
  exact (abs_add_le _ _).trans ((add_le_add hlin_le hvol_le).trans_eq (add_mul _ _ _).symm)

/-- Globally defined Riesz-represented weak operator on `MixedDirichletH1Vec hd hΩ ΓD` associated
with `thresholdedElasticPairing`. -/
def thresholdedElasticOp (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) (E₁ E₂ β : ℝ) (u₀ : SobolevH1Vec Ω)
    (f : PiLp 2 fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (G_N : StrongDual ℝ (MixedDirichletH1Vec hd hΩ ΓD))
    {ξMin ξMax DMin : ℝ} (hle : ξMin ≤ ξMax) (hDMin : 0 < DMin)
    (hDen : ∀ t ∈ Set.Icc ξMin ξMax, DMin ≤ constitutiveDenom E₁ E₂ (d : ℝ) β t)
    (w : MixedDirichletH1Vec hd hΩ ΓD) : MixedDirichletH1Vec hd hΩ ΓD :=
  hilbertRieszSubspaceOp (mixedDirichletSubmodule hd hΩ ΓD) sobolevH1VecValueL
    norm_sobolevH1VecValueL_le (thresholdedElasticPairing E₁ E₂ β ξMin ξMax) u₀ f G_N Set.univ
    (fun _ _ v₁ v₂ ↦ thresholdedElasticPairing_add_right hΩ hle hDMin hDen _ v₁ v₂)
    (fun _ _ c v ↦ thresholdedElasticPairing_smul_right E₁ E₂ β ξMin ξMax _ c v)
    (fun _ _ ↦ ⟨_, fun v ↦ thresholdedElasticPairing_bound hΩ hle hDMin hDen _ v⟩)
    w

theorem inner_thresholdedElasticOp_eq (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) (E₁ E₂ β : ℝ) (u₀ : SobolevH1Vec Ω)
    (f : PiLp 2 fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (G_N : StrongDual ℝ (MixedDirichletH1Vec hd hΩ ΓD))
    {ξMin ξMax DMin : ℝ} (hle : ξMin ≤ ξMax) (hDMin : 0 < DMin)
    (hDen : ∀ t ∈ Set.Icc ξMin ξMax, DMin ≤ constitutiveDenom E₁ E₂ (d : ℝ) β t)
    (w v : MixedDirichletH1Vec hd hΩ ΓD) :
    ⟪thresholdedElasticOp hd hΩ ΓD E₁ E₂ β u₀ f G_N hle hDMin hDen w, v⟫_ℝ =
      thresholdedElasticPairing E₁ E₂ β ξMin ξMax (u₀ + (w : SobolevH1Vec Ω)) (v : SobolevH1Vec Ω) -
        ⟪f, sobolevH1VecValueL (v : SobolevH1Vec Ω)⟫_ℝ - G_N v :=
  inner_hilbertRieszSubspaceOp_eq (mixedDirichletSubmodule hd hΩ ΓD) sobolevH1VecValueL
    norm_sobolevH1VecValueL_le (thresholdedElasticPairing E₁ E₂ β ξMin ξMax) u₀ f G_N Set.univ
    (fun _ _ v₁ v₂ ↦ thresholdedElasticPairing_add_right hΩ hle hDMin hDen _ v₁ v₂)
    (fun _ _ c v' ↦ thresholdedElasticPairing_smul_right E₁ E₂ β ξMin ξMax _ c v')
    (fun _ _ ↦ ⟨_, fun v' ↦ thresholdedElasticPairing_bound hΩ hle hDMin hDen _ v'⟩)
    (Set.mem_univ w) v

private lemma lp_norm_sq_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (g : Lp ℝ 2 μ) : ‖g‖ ^ 2 = ∫ x, (g x) ^ 2 ∂μ := by
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [sq_abs])

private lemma strain_sub_inner_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a : ℝ) (x y z : H) (hz : x - y = z) :
    a * ⟪x, z⟫_ℝ - a * ⟪y, z⟫_ℝ = a * ‖z‖ ^ 2 := by
  rw [← mul_sub, ← inner_sub_left, hz, real_inner_self_eq_norm_sq]

private lemma min_modulus_eq_add_mul_min {e cb d : ℝ} (hd : 0 < d) :
    e + d * min 0 ((cb - e) / d) = min e cb := by
  rcases le_total 0 ((cb - e) / d) with h | h
  · have hle : e ≤ cb := by
      have := mul_nonneg h hd.le
      rw [div_mul_cancel₀ _ hd.ne'] at this; linarith
    rw [min_eq_left h, mul_zero, add_zero, min_eq_left hle]
  · have hle : cb ≤ e := by
      have := mul_nonpos_of_nonpos_of_nonneg h hd.le
      rw [div_mul_cancel₀ _ hd.ne'] at this; linarith
    rw [min_eq_right h, mul_div_cancel₀ _ hd.ne', min_eq_right hle]; ring

private lemma thresholded_sub_ge_alg {cb e cl d ns nd s₁ s₂ v₁ v₂ p₁ p₂ : ℝ}
    (hp₁ : p₁ = s₁ + v₁) (hp₂ : p₂ = s₂ + v₂) (hs : s₁ - s₂ = e * ns)
    (hm : e + d * cl = cb) (hd_le : cl * (d * ns) ≤ cl * nd) (hv : cl * nd ≤ v₁ - v₂) :
    cb * ns ≤ p₁ - p₂ := by
  have h1 : cb * ns = e * ns + cl * (d * ns) := by rw [← hm]; ring
  linarith

private lemma sub_sub_eq_zero_iff {a b c : ℝ} : a - b - c = 0 ↔ a = b + c :=
  ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma sub_sub_congr_left {a₁ a₂ : ℝ} (b c : ℝ) (h : a₁ = a₂) :
    a₁ - b - c = a₂ - b - c :=
  congrArg (fun x ↦ x - b - c) h

private lemma sqrt_dim_mul_pair_le {d n₁ n₂ m₁ m₂ : ℝ} (hd : 0 ≤ d) (hm₁ : 0 ≤ m₁) (hn₂ : 0 ≤ n₂)
    (h₁ : n₁ ≤ Real.sqrt d * m₁) (h₂ : n₂ ≤ Real.sqrt d * m₂) :
    n₁ * n₂ ≤ d * (m₁ * m₂) := by
  calc n₁ * n₂ ≤ (Real.sqrt d * m₁) * (Real.sqrt d * m₂) :=
        mul_le_mul h₁ h₂ hn₂ (mul_nonneg (Real.sqrt_nonneg d) hm₁)
    _ = (Real.sqrt d * Real.sqrt d) * (m₁ * m₂) := by ring
    _ = d * (m₁ * m₂) := by rw [Real.mul_self_sqrt hd]

private lemma thresholded_sub_le_alg {p₁ p₂ s₁ s₂ v₁ v₂ a b x : ℝ}
    (hp₁ : p₁ = s₁ + v₁) (hp₂ : p₂ = s₂ + v₂) (hs : s₁ - s₂ ≤ a * x) (hv : v₁ - v₂ ≤ b * x) :
    p₁ - p₂ ≤ (a + b) * x := by
  linarith

private lemma mul_norm_pair_eq {L n₁ n₂ m₁ m₂ : ℝ} (h₁ : n₁ = m₁) (h₂ : n₂ = m₂) :
    L * (n₁ * n₂) = L * m₁ * m₂ := by
  rw [h₁, h₂, mul_assoc]

private lemma abs_sub_sub_le {a b c ca nf ng nv : ℝ}
    (ha : |a| ≤ ca * nv) (hb : |b| ≤ nf * nv) (hc : |c| ≤ ng * nv) :
    a - b - c ≤ (ca + nf + ng) * nv := by
  linarith [le_abs_self (a - b - c), abs_sub (a - b) c, abs_sub a b]

private lemma thresholdedElasticPairing_sub_ge
    (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {E₁ E₂ β ξMin ξMax DMin cBulk : ℝ} (hle : ξMin ≤ ξMax) (hDMin : 0 < DMin)
    (hDen : ∀ t ∈ Set.Icc ξMin ξMax, DMin ≤ constitutiveDenom E₁ E₂ (d : ℝ) β t)
    (hEll : ∀ t ∈ Set.Icc ξMin ξMax,
      cBulk ≤ 1 / E₁ + (d : ℝ) * scalarVolumetricStressDeriv E₁ E₂ (d : ℝ) β t)
    {u₁ u₂ dw : SobolevH1Vec Ω} (hdiff : u₁ - u₂ = dw) :
    min (1 / E₁) cBulk * ‖sobolevSymmStrainL dw‖ ^ 2 ≤
      thresholdedElasticPairing E₁ E₂ β ξMin ξMax u₁ dw -
        thresholdedElasticPairing E₁ E₂ β ξMin ξMax u₂ dw := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let c_lo : ℝ := min 0 ((cBulk - 1 / E₁) / (d : ℝ))
  have hclo_nonpos : c_lo ≤ 0 := min_le_left _ _
  have hi₁ : Integrable (fun x ↦
      thresholdedVolumetricStress E₁ E₂ (d : ℝ) β ξMin ξMax (sobolevDivL u₁ x) * sobolevDivL dw x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (memLp_thresholdedVolumetricStress_div hΩ hle hDMin hDen u₁).integrable_mul
      (Lp.memLp (sobolevDivL dw))
  have hi₂ : Integrable (fun x ↦
      thresholdedVolumetricStress E₁ E₂ (d : ℝ) β ξMin ξMax (sobolevDivL u₂ x) * sobolevDivL dw x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (memLp_thresholdedVolumetricStress_div hΩ hle hDMin hDen u₂).integrable_mul
      (Lp.memLp (sobolevDivL dw))
  have hint_sq : Integrable (fun x ↦ (sobolevDivL dw x) ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    simpa [sq_abs] using (Lp.memLp (sobolevDivL dw)).norm.integrable_sq
  have hvol_ge : c_lo * ‖sobolevDivL dw‖ ^ 2 ≤
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          thresholdedVolumetricStress E₁ E₂ (d : ℝ) β ξMin ξMax (sobolevDivL u₁ x) *
            sobolevDivL dw x) -
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          thresholdedVolumetricStress E₁ E₂ (d : ℝ) β ξMin ξMax (sobolevDivL u₂ x) *
            sobolevDivL dw x := by
    rw [lp_norm_sq_eq_integral, ← integral_const_mul, ← integral_sub hi₁ hi₂]
    refine integral_mono_ae (hint_sq.const_mul c_lo) (hi₁.sub hi₂) ?_
    have hsub_ae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        sobolevDivL dw x = sobolevDivL u₁ x - sobolevDivL u₂ x := by
      rw [← hdiff]; exact sobolevDivL_sub_ae' u₁ u₂
    filter_upwards [hsub_ae] with x hdx
    rw [hdx, ← sub_mul]
    exact thresholdedVolumetricStress_sub_mul_ge hd_pos hle hDMin hDen hEll _ _
  have hstrain_eq := strain_sub_inner_eq (1 / E₁) (sobolevSymmStrainL u₁) (sobolevSymmStrainL u₂)
    (sobolevSymmStrainL dw) (by rw [← map_sub, hdiff])
  have hdiv_le : c_lo * ((d : ℝ) * ‖sobolevSymmStrainL dw‖ ^ 2) ≤ c_lo * ‖sobolevDivL dw‖ ^ 2 :=
    mul_le_mul_of_nonpos_left (norm_sobolevDivL_sq_le_dim_mul_norm_sobolevSymmStrainL_sq dw)
      hclo_nonpos
  have hmod := min_modulus_eq_add_mul_min (e := 1 / E₁) (cb := cBulk) hd_pos
  exact thresholded_sub_ge_alg (thresholdedElasticPairing_def E₁ E₂ β ξMin ξMax u₁ dw)
    (thresholdedElasticPairing_def E₁ E₂ β ξMin ξMax u₂ dw)
    hstrain_eq hmod hdiv_le hvol_ge

private lemma integral_abs_lp_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f g : Lp ℝ 2 μ) : ∫ x, |f x| * |g x| ∂μ ≤ ‖f‖ * ‖g‖ := by
  let A : Lp ℝ 2 μ := (Lp.memLp f).norm.toLp _
  let B : Lp ℝ 2 μ := (Lp.memLp g).norm.toLp _
  have hAn : ‖A‖ = ‖f‖ := by
    rw [Lp.norm_toLp _ (Lp.memLp f).norm, eLpNorm_norm _ (Lp.aestronglyMeasurable f), ← Lp.norm_def]
  have hBn : ‖B‖ = ‖g‖ := by
    rw [Lp.norm_toLp _ (Lp.memLp g).norm, eLpNorm_norm _ (Lp.aestronglyMeasurable g), ← Lp.norm_def]
  have hinner : ∫ x, |f x| * |g x| ∂μ = ⟪A, B⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(Lp.memLp f).norm.coeFn_toLp, (Lp.memLp g).norm.coeFn_toLp] with x hA hB
    rw [hA, hB, Real.norm_eq_abs, Real.norm_eq_abs, RCLike.inner_apply, conj_trivial]; ring
  rw [hinner, ← hAn, ← hBn]
  exact real_inner_le_norm A B

private lemma integral_lipschitz_lp_sub_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {H : ℝ → ℝ} {Mh : ℝ} (hMh : 0 ≤ Mh)
    (hlip : ∀ a b : ℝ, |H a - H b| ≤ Mh * |a - b|)
    (f₁ f₂ dw dv : Lp ℝ 2 μ)
    (hi₁ : Integrable (fun x ↦ H (f₁ x) * dv x) μ)
    (hi₂ : Integrable (fun x ↦ H (f₂ x) * dv x) μ)
    (hsub_ae : ∀ᵐ x ∂μ, dw x = f₁ x - f₂ x) :
    (∫ x, H (f₁ x) * dv x ∂μ) - (∫ x, H (f₂ x) * dv x ∂μ) ≤ Mh * (‖dw‖ * ‖dv‖) := by
  have hint_abs_prod : Integrable (fun x ↦ Mh * (|dw x| * |dv x|)) μ :=
    (((Lp.memLp dw).norm.integrable_mul (Lp.memLp dv).norm).const_mul Mh).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs])
  have hdiff_int : Integrable (fun x ↦ H (f₁ x) * dv x - H (f₂ x) * dv x) μ := hi₁.sub hi₂
  have h1 : (∫ x, (H (f₁ x) * dv x - H (f₂ x) * dv x) ∂μ) ≤
      Mh * ∫ x, |dw x| * |dv x| ∂μ := by
    refine (le_abs_self _).trans ((abs_integral_le_integral_abs.trans
      (integral_mono_ae hdiff_int.abs hint_abs_prod ?_)).trans_eq
        (integral_const_mul Mh _))
    filter_upwards [hsub_ae] with x hdx
    rw [← sub_mul, abs_mul]
    calc |H (f₁ x) - H (f₂ x)| * |dv x|
        ≤ (Mh * |f₁ x - f₂ x|) * |dv x| :=
          mul_le_mul_of_nonneg_right (hlip _ _) (abs_nonneg _)
      _ = Mh * (|dw x| * |dv x|) := by rw [hdx]; ring
  exact (integral_sub hi₁ hi₂).symm.trans_le
    (h1.trans (mul_le_mul_of_nonneg_left (integral_abs_lp_mul_le dw dv) hMh))

private lemma strain_inner_sub_le (E₁ : ℝ) {u₁ u₂ dw dv : SobolevH1Vec Ω}
    (hdiff : u₁ - u₂ = dw) :
    (1 / E₁) * ⟪sobolevSymmStrainL u₁, sobolevSymmStrainL dv⟫_ℝ -
      (1 / E₁) * ⟪sobolevSymmStrainL u₂, sobolevSymmStrainL dv⟫_ℝ ≤
      |1 / E₁| * (‖dw‖ * ‖dv‖) := by
  have heq : (1 / E₁) * ⟪sobolevSymmStrainL u₁, sobolevSymmStrainL dv⟫_ℝ -
      (1 / E₁) * ⟪sobolevSymmStrainL u₂, sobolevSymmStrainL dv⟫_ℝ =
      (1 / E₁) * ⟪sobolevSymmStrainL dw, sobolevSymmStrainL dv⟫_ℝ := by
    rw [← mul_sub, ← inner_sub_left, ← map_sub, hdiff]
  rw [heq]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left
    ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul (norm_sobolevSymmStrainL_le_h1 dw) (norm_sobolevSymmStrainL_le_h1 dv)
        (norm_nonneg _) (norm_nonneg dw)))
    (abs_nonneg _)

private lemma thresholdedVol_integral_sub_le
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {E₁ E₂ β ξMin ξMax DMin Mh : ℝ} (hle : ξMin ≤ ξMax) (hDMin : 0 < DMin) (hMh : 0 ≤ Mh)
    (hDen : ∀ t ∈ Set.Icc ξMin ξMax, DMin ≤ constitutiveDenom E₁ E₂ (d : ℝ) β t)
    (hDeriv : ∀ t ∈ Set.Icc ξMin ξMax,
      |scalarVolumetricStressDeriv E₁ E₂ (d : ℝ) β t| ≤ Mh)
    {u₁ u₂ dw dv : SobolevH1Vec Ω} (hdiff : u₁ - u₂ = dw) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        thresholdedVolumetricStress E₁ E₂ (d : ℝ) β ξMin ξMax (sobolevDivL u₁ x) *
          sobolevDivL dv x) -
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        thresholdedVolumetricStress E₁ E₂ (d : ℝ) β ξMin ξMax (sobolevDivL u₂ x) *
          sobolevDivL dv x) ≤
      ((d : ℝ) * Mh) * (‖dw‖ * ‖dv‖) := by
  have hi₁ : Integrable (fun x ↦
      thresholdedVolumetricStress E₁ E₂ (d : ℝ) β ξMin ξMax (sobolevDivL u₁ x) * sobolevDivL dv x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (memLp_thresholdedVolumetricStress_div hΩ hle hDMin hDen u₁).integrable_mul
      (Lp.memLp (sobolevDivL dv))
  have hi₂ : Integrable (fun x ↦
      thresholdedVolumetricStress E₁ E₂ (d : ℝ) β ξMin ξMax (sobolevDivL u₂ x) * sobolevDivL dv x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (memLp_thresholdedVolumetricStress_div hΩ hle hDMin hDen u₂).integrable_mul
      (Lp.memLp (sobolevDivL dv))
  have hsub_ae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      sobolevDivL dw x = sobolevDivL u₁ x - sobolevDivL u₂ x := by
    rw [← hdiff]; exact sobolevDivL_sub_ae' u₁ u₂
  have h12 := integral_lipschitz_lp_sub_le hMh
    (thresholdedVolumetricStress_lipschitz hle hDMin hMh hDen hDeriv)
    (sobolevDivL u₁) (sobolevDivL u₂) (sobolevDivL dw) (sobolevDivL dv) hi₁ hi₂ hsub_ae
  have h3 : ‖sobolevDivL dw‖ * ‖sobolevDivL dv‖ ≤ (d : ℝ) * (‖dw‖ * ‖dv‖) :=
    sqrt_dim_mul_pair_le (Nat.cast_nonneg d) (norm_nonneg dw) (norm_nonneg (sobolevDivL dv))
      (norm_sobolevDivL_le_sqrt_dim_mul_h1 dw) (norm_sobolevDivL_le_sqrt_dim_mul_h1 dv)
  have hmul_re (m d x : ℝ) : m * (d * x) = (d * m) * x := by ring
  exact h12.trans ((mul_le_mul_of_nonneg_left h3 hMh).trans_eq (hmul_re Mh _ _))

private lemma thresholdedElasticPairing_sub_le
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {E₁ E₂ β ξMin ξMax DMin Mh : ℝ} (hle : ξMin ≤ ξMax) (hDMin : 0 < DMin) (hMh : 0 ≤ Mh)
    (hDen : ∀ t ∈ Set.Icc ξMin ξMax, DMin ≤ constitutiveDenom E₁ E₂ (d : ℝ) β t)
    (hDeriv : ∀ t ∈ Set.Icc ξMin ξMax,
      |scalarVolumetricStressDeriv E₁ E₂ (d : ℝ) β t| ≤ Mh)
    {u₁ u₂ dw dv : SobolevH1Vec Ω} (hdiff : u₁ - u₂ = dw) :
    thresholdedElasticPairing E₁ E₂ β ξMin ξMax u₁ dv -
      thresholdedElasticPairing E₁ E₂ β ξMin ξMax u₂ dv ≤
      (|1 / E₁| + (d : ℝ) * Mh) * (‖dw‖ * ‖dv‖) :=
  thresholded_sub_le_alg (thresholdedElasticPairing_def E₁ E₂ β ξMin ξMax u₁ dv)
    (thresholdedElasticPairing_def E₁ E₂ β ξMin ξMax u₂ dv)
    (strain_inner_sub_le E₁ hdiff)
    (thresholdedVol_integral_sub_le hΩ hle hDMin hMh hDen hDeriv hdiff)

private lemma mul_mul_sq_le' {a c x y : ℝ} (ha : 0 ≤ a) (hk : c * x ≤ y) :
    (a * c) * x ≤ a * y := by
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hk ha

private lemma vi_univ_iff_eq_zero {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (A : V → V) (w : V) :
    GameTheory.IsVariationalInequalitySol Set.univ A w ↔ ∀ v : V, ⟪A w, v⟫_ℝ = 0 := by
  refine ⟨fun hvi v ↦ ?_, fun h0 ↦ ⟨Set.mem_univ w, fun y _ ↦ by rw [h0 (y - w)]⟩⟩
  have h1 : 0 ≤ ⟪A w, v⟫_ℝ := by simpa using hvi.2 (w + v) (Set.mem_univ _)
  have h2 : ⟪A w, v⟫_ℝ ≤ 0 := by
    have h := hvi.2 (w - v) (Set.mem_univ _)
    rw [sub_sub_cancel_left, inner_neg_right, neg_nonneg] at h; exact h
  exact le_antisymm h2 h1

private lemma norm_le_of_stronglyMonotone_zero {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {A : V → V} {α : ℝ} (hα : 0 < α)
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn Set.univ α A)
    {w : V} (hw : ∀ v : V, ⟪A w, v⟫_ℝ = 0) :
    ‖w‖ ≤ ‖A 0‖ / α := by
  rcases eq_or_lt_of_le (norm_nonneg w) with h0 | hpos
  · rw [← h0]; positivity
  · have hm := hstrong w (Set.mem_univ w) 0 (Set.mem_univ 0)
    rw [sub_zero, inner_sub_left, hw w, zero_sub, ← inner_neg_left] at hm
    have hle : α * ‖w‖ ^ 2 ≤ ‖A 0‖ * ‖w‖ :=
      hm.trans ((real_inner_le_norm (-A 0) w).trans_eq (by rw [norm_neg]))
    have hlin : α * ‖w‖ ≤ ‖A 0‖ := by nlinarith
    exact (le_div_iff₀' hα).mpr hlin

private lemma inner_thresholdedElasticOp_sub_eq (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d))) (E₁ E₂ β : ℝ) (u₀ : SobolevH1Vec Ω)
    (f : PiLp 2 fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (G_N : StrongDual ℝ (MixedDirichletH1Vec hd hΩ ΓD))
    {ξMin ξMax DMin : ℝ} (hle : ξMin ≤ ξMax) (hDMin : 0 < DMin)
    (hDen : ∀ t ∈ Set.Icc ξMin ξMax, DMin ≤ constitutiveDenom E₁ E₂ (d : ℝ) β t)
    (w₁ w₂ v : MixedDirichletH1Vec hd hΩ ΓD) :
    ⟪thresholdedElasticOp hd hΩ ΓD E₁ E₂ β u₀ f G_N hle hDMin hDen w₁ -
        thresholdedElasticOp hd hΩ ΓD E₁ E₂ β u₀ f G_N hle hDMin hDen w₂, v⟫_ℝ =
      thresholdedElasticPairing E₁ E₂ β ξMin ξMax
          (u₀ + (w₁ : SobolevH1Vec Ω)) (v : SobolevH1Vec Ω) -
        thresholdedElasticPairing E₁ E₂ β ξMin ξMax
          (u₀ + (w₂ : SobolevH1Vec Ω)) (v : SobolevH1Vec Ω) :=
  (inner_sub_left _ _ v).trans
    ((congrArg₂ Sub.sub
      (inner_thresholdedElasticOp_eq hd hΩ ΓD E₁ E₂ β u₀ f G_N hle hDMin hDen w₁ v)
      (inner_thresholdedElasticOp_eq hd hΩ ΓD E₁ E₂ β u₀ f G_N hle hDMin hDen w₂ v)).trans
      (riesz_diff_cancel _ _ _ _))

private lemma thresholdedElasticOp_stronglyMonotone (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD : Set (EuclideanSpace ℝ (Fin d))} (hΓD_meas : MeasurableSet ΓD)
    (hΓD_sub : ΓD ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓD_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD)
    {E₁ E₂ β ξMin ξMax DMin cBulk : ℝ} (hle : ξMin ≤ ξMax)
    (hE₁ : 0 < E₁) (hDMin : 0 < DMin) (hcBulk : 0 < cBulk)
    (hDen : ∀ t ∈ Set.Icc ξMin ξMax, DMin ≤ constitutiveDenom E₁ E₂ (d : ℝ) β t)
    (hEll : ∀ t ∈ Set.Icc ξMin ξMax,
      cBulk ≤ 1 / E₁ + (d : ℝ) * scalarVolumetricStressDeriv E₁ E₂ (d : ℝ) β t)
    (u₀ : SobolevH1Vec Ω)
    (f : PiLp 2 fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (G_N : StrongDual ℝ (MixedDirichletH1Vec hd hΩ ΓD)) :
    ∃ α : ℝ, 0 < α ∧
      GameTheory.IsStronglyMonotoneOperatorOn Set.univ α
        (thresholdedElasticOp hd hΩ ΓD E₁ E₂ β u₀ f G_N hle hDMin hDen) := by
  obtain ⟨C_K, hCK, hKorn⟩ :=
    korn_first_clamped_inequality hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos
  let α_pt : ℝ := min (1 / E₁) cBulk
  have hα_pt : 0 < α_pt := lt_min (one_div_pos.mpr hE₁) hcBulk
  refine ⟨α_pt * C_K, mul_pos hα_pt hCK, fun w₁ _ w₂ _ ↦ ?_⟩
  have hdiff : (u₀ + (w₁ : SobolevH1Vec Ω)) - (u₀ + (w₂ : SobolevH1Vec Ω)) =
      ((w₁ - w₂ : MixedDirichletH1Vec hd hΩ ΓD) : SobolevH1Vec Ω) :=
    add_sub_add_left_eq_sub (w₁ : SobolevH1Vec Ω) (w₂ : SobolevH1Vec Ω) u₀
  exact ((mul_mul_sq_le' hα_pt.le (hKorn (w₁ - w₂))).trans
    (thresholdedElasticPairing_sub_ge hd hΩ hle hDMin hDen hEll hdiff)).trans_eq
    (inner_thresholdedElasticOp_sub_eq hd hΩ ΓD E₁ E₂ β u₀ f G_N hle hDMin hDen w₁ w₂
      (w₁ - w₂)).symm

private lemma thresholdedElasticOp_lipschitz (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d)))
    {E₁ E₂ β ξMin ξMax DMin : ℝ} (hle : ξMin ≤ ξMax) (hDMin : 0 < DMin)
    (hDen : ∀ t ∈ Set.Icc ξMin ξMax, DMin ≤ constitutiveDenom E₁ E₂ (d : ℝ) β t)
    (u₀ : SobolevH1Vec Ω)
    (f : PiLp 2 fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (G_N : StrongDual ℝ (MixedDirichletH1Vec hd hΩ ΓD)) :
    ∃ L : ℝ, 0 < L ∧ ∀ w₁ ∈ (Set.univ : Set (MixedDirichletH1Vec hd hΩ ΓD)),
      ∀ w₂ ∈ (Set.univ : Set (MixedDirichletH1Vec hd hΩ ΓD)),
        ‖thresholdedElasticOp hd hΩ ΓD E₁ E₂ β u₀ f G_N hle hDMin hDen w₁ -
          thresholdedElasticOp hd hΩ ΓD E₁ E₂ β u₀ f G_N hle hDMin hDen w₂‖ ≤
          L * ‖w₁ - w₂‖ := by
  let R : ℝ := max |ξMin| |ξMax|
  let Mh : ℝ := |E₂| * ((|E₁| * (1 + 2 * |β| * R) +
    |(d : ℝ)| * |E₂| * (1 + |β| * R) ^ 2) / DMin ^ 2)
  have hR_nonneg : 0 ≤ R := (abs_nonneg ξMin).trans (le_max_left _ _)
  have hMh_nonneg : 0 ≤ Mh := by dsimp only [Mh]; positivity
  let L_pt : ℝ := |1 / E₁| + (d : ℝ) * Mh
  have hL_pt : 0 ≤ L_pt := by dsimp only [L_pt]; positivity
  refine op_lipschitzOn_of_inner_sub_le (K₀ := Set.univ)
    (A := thresholdedElasticOp hd hΩ ΓD E₁ E₂ β u₀ f G_N hle hDMin hDen) hL_pt
    fun w₁ _ w₂ _ v ↦ ?_
  have hdiff : (u₀ + (w₁ : SobolevH1Vec Ω)) - (u₀ + (w₂ : SobolevH1Vec Ω)) =
      ((w₁ - w₂ : MixedDirichletH1Vec hd hΩ ΓD) : SobolevH1Vec Ω) :=
    add_sub_add_left_eq_sub (w₁ : SobolevH1Vec Ω) (w₂ : SobolevH1Vec Ω) u₀
  have hnorm_eq : L_pt * (‖((w₁ - w₂ : MixedDirichletH1Vec hd hΩ ΓD) : SobolevH1Vec Ω)‖ *
      ‖(v : SobolevH1Vec Ω)‖) = L_pt * ‖w₁ - w₂‖ * ‖v‖ :=
    mul_norm_pair_eq (Submodule.norm_coe (w₁ - w₂)) (Submodule.norm_coe v)
  exact (inner_thresholdedElasticOp_sub_eq hd hΩ ΓD E₁ E₂ β u₀ f G_N hle hDMin hDen w₁ w₂
      v).trans_le
    ((thresholdedElasticPairing_sub_le hΩ hle hDMin hMh_nonneg hDen
      (fun t ht ↦ abs_scalarVolumetricStressDeriv_le hDMin hDen ht) (dv := v) hdiff).trans_eq
      hnorm_eq)

private lemma norm_thresholdedElasticOp_zero_le (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d)))
    {E₁ E₂ β ξMin ξMax DMin : ℝ} (hle : ξMin ≤ ξMax) (hDMin : 0 < DMin)
    (hDen : ∀ t ∈ Set.Icc ξMin ξMax, DMin ≤ constitutiveDenom E₁ E₂ (d : ℝ) β t)
    (u₀ : SobolevH1Vec Ω)
    (f : PiLp 2 fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (G_N : StrongDual ℝ (MixedDirichletH1Vec hd hΩ ΓD)) :
    let C_h : ℝ := |E₂| * ((max |ξMin| |ξMax| + |β| * (max |ξMin| |ξMax|) ^ 2) / DMin)
    let volΩ : ℝ := (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal
    ‖thresholdedElasticOp hd hΩ ΓD E₁ E₂ β u₀ f G_N hle hDMin hDen 0‖ ≤
      (|1 / E₁| * ‖sobolevSymmStrainL u₀‖ + C_h * Real.sqrt volΩ * Real.sqrt (d : ℝ)) +
        ‖f‖ + ‖G_N‖ := by
  intro C_h volΩ
  have hR0 : 0 ≤ max |ξMin| |ξMax| := (abs_nonneg ξMin).trans (le_max_left _ _)
  have hCh_nonneg : 0 ≤ C_h := by dsimp only [C_h]; positivity
  have hC_tot_nonneg :
      0 ≤ (|1 / E₁| * ‖sobolevSymmStrainL u₀‖ + C_h * Real.sqrt volΩ * Real.sqrt (d : ℝ)) +
        ‖f‖ + ‖G_N‖ :=
    add_nonneg
      (add_nonneg
        (add_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))
          (mul_nonneg (mul_nonneg hCh_nonneg (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)))
        (norm_nonneg f))
      (norm_nonneg G_N)
  refine norm_op_le_of_inner_le
    (A := thresholdedElasticOp hd hΩ ΓD E₁ E₂ β u₀ f G_N hle hDMin hDen) (w := 0)
    hC_tot_nonneg fun v ↦ ?_
  have hpair0 : thresholdedElasticPairing E₁ E₂ β ξMin ξMax
      (u₀ + ((0 : MixedDirichletH1Vec hd hΩ ΓD) : SobolevH1Vec Ω)) (v : SobolevH1Vec Ω) =
      thresholdedElasticPairing E₁ E₂ β ξMin ξMax u₀ (v : SobolevH1Vec Ω) :=
    congrArg (fun z ↦ thresholdedElasticPairing E₁ E₂ β ξMin ξMax z (v : SobolevH1Vec Ω))
      (add_zero u₀)
  refine ((inner_thresholdedElasticOp_eq hd hΩ ΓD E₁ E₂ β u₀ f G_N hle hDMin hDen 0 v).trans
    (sub_sub_congr_left _ _ hpair0)).trans_le ?_
  have h1 : |thresholdedElasticPairing E₁ E₂ β ξMin ξMax u₀ (v : SobolevH1Vec Ω)| ≤
      (|1 / E₁| * ‖sobolevSymmStrainL u₀‖ + C_h * Real.sqrt volΩ * Real.sqrt (d : ℝ)) * ‖v‖ :=
    (thresholdedElasticPairing_bound hΩ hle hDMin hDen u₀ (v : SobolevH1Vec Ω)).trans_eq
      (congrArg ((|1 / E₁| * ‖sobolevSymmStrainL u₀‖ +
        C_h * Real.sqrt volΩ * Real.sqrt (d : ℝ)) * ·) (Submodule.norm_coe v))
  have h2 : |⟪f, sobolevH1VecValueL (v : SobolevH1Vec Ω)⟫_ℝ| ≤ ‖f‖ * ‖v‖ :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left
        ((norm_sobolevH1VecValueL_le (v : SobolevH1Vec Ω)).trans_eq (Submodule.norm_coe v))
        (norm_nonneg f))
  have h3 : |G_N v| ≤ ‖G_N‖ * ‖v‖ :=
    (Real.norm_eq_abs (G_N v)).symm.trans_le (G_N.le_opNorm v)
  exact abs_sub_sub_le h1 h2 h3

/-- **Global existence, uniqueness, and stability of dilatation-thresholded weak solutions**:
under Proposition 1's clamped ellipticity conditions on `[ξMin, ξMax]`, for EVERY body force `f`,
Dirichlet lift `u₀`, and traction functional `G_N`, the thresholded weak BVP admits a unique
solution `u ∈ H¹(Ω; ℝ^d)` obeying an explicit `H¹` stability estimate. -/
theorem existsUnique_thresholdedWeakElasticSolution (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD : Set (EuclideanSpace ℝ (Fin d))} (hΓD_meas : MeasurableSet ΓD)
    (hΓD_sub : ΓD ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓD_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD)
    {E₁ E₂ β ξMin ξMax DMin cBulk : ℝ} (hle : ξMin ≤ ξMax)
    (hE₁ : 0 < E₁) (hDMin : 0 < DMin) (hcBulk : 0 < cBulk)
    (hDen : ∀ t ∈ Set.Icc ξMin ξMax, DMin ≤ constitutiveDenom E₁ E₂ (d : ℝ) β t)
    (hEll : ∀ t ∈ Set.Icc ξMin ξMax,
      cBulk ≤ 1 / E₁ + (d : ℝ) * scalarVolumetricStressDeriv E₁ E₂ (d : ℝ) β t)
    (u₀ : SobolevH1Vec Ω)
    (f : PiLp 2 fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (G_N : StrongDual ℝ (MixedDirichletH1Vec hd hΩ ΓD)) :
    (∃! u : SobolevH1Vec Ω,
      IsThresholdedWeakElasticSolution hd hΩ ΓD E₁ E₂ β ξMin ξMax f u₀ G_N u) ∧
      ∃ C_stab : ℝ, 0 < C_stab ∧
        ∀ u : SobolevH1Vec Ω,
          IsThresholdedWeakElasticSolution hd hΩ ΓD E₁ E₂ β ξMin ξMax f u₀ G_N u →
          let C_h : ℝ := |E₂| * ((max |ξMin| |ξMax| + |β| * (max |ξMin| |ξMax|) ^ 2) / DMin)
          let volΩ : ℝ := (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal
          ‖u - u₀‖ ≤ C_stab * (|1 / E₁| * ‖sobolevSymmStrainL u₀‖ +
            C_h * Real.sqrt volΩ * Real.sqrt (d : ℝ) + ‖f‖ + ‖G_N‖) := by
  obtain ⟨α, hα, hstrong⟩ := thresholdedElasticOp_stronglyMonotone hd hΩ hconn hΓD_meas hΓD_sub
    hΓD_pos hle hE₁ hDMin hcBulk hDen hEll u₀ f G_N
  obtain ⟨L, _, hlip⟩ := thresholdedElasticOp_lipschitz hd hΩ ΓD hle hDMin hDen u₀ f G_N
  let A := thresholdedElasticOp hd hΩ ΓD E₁ E₂ β u₀ f G_N hle hDMin hDen
  obtain ⟨w, hw_vi, hw_uniq⟩ :=
    GameTheory.existsUnique_isVariationalInequalitySol_of_stronglyMonotone
      Set.univ_nonempty isClosed_univ.isComplete convex_univ hα (le_max_left α L) hstrong
      (fun w₁ hw₁ w₂ hw₂ ↦ (hlip w₁ hw₁ w₂ hw₂).trans
        (mul_le_mul_of_nonneg_right (le_max_right α L) (norm_nonneg _)))
  have hw0 := (vi_univ_iff_eq_zero A w).mp hw_vi
  have hw_mem : (u₀ + (w : SobolevH1Vec Ω)) - u₀ ∈ mixedDirichletSubmodule hd hΩ ΓD := by
    rw [add_sub_cancel_left]; exact w.property
  have hw_sol : IsThresholdedWeakElasticSolution hd hΩ ΓD E₁ E₂ β ξMin ξMax f u₀ G_N
      (u₀ + (w : SobolevH1Vec Ω)) :=
    ⟨hw_mem, fun v ↦
      sub_sub_eq_zero_iff.mp
        ((inner_thresholdedElasticOp_eq hd hΩ ΓD E₁ E₂ β u₀ f G_N hle hDMin hDen w v).symm.trans
          (hw0 v))⟩
  have hinner_of_sol {u : SobolevH1Vec Ω}
      (hu : IsThresholdedWeakElasticSolution hd hΩ ΓD E₁ E₂ β ξMin ξMax f u₀ G_N u) :
      ∀ v : MixedDirichletH1Vec hd hΩ ΓD, ⟪A ⟨u - u₀, hu.1⟩, v⟫_ℝ = 0 := fun v ↦ by
    have hpair : thresholdedElasticPairing E₁ E₂ β ξMin ξMax
        (u₀ + ((⟨u - u₀, hu.1⟩ : MixedDirichletH1Vec hd hΩ ΓD) : SobolevH1Vec Ω))
        (v : SobolevH1Vec Ω) =
        thresholdedElasticPairing E₁ E₂ β ξMin ξMax u (v : SobolevH1Vec Ω) :=
      congrArg (fun z ↦ thresholdedElasticPairing E₁ E₂ β ξMin ξMax z (v : SobolevH1Vec Ω))
        (add_sub_cancel u₀ u)
    exact ((inner_thresholdedElasticOp_eq hd hΩ ΓD E₁ E₂ β u₀ f G_N hle hDMin hDen
      ⟨u - u₀, hu.1⟩ v).trans (sub_sub_congr_left _ _ hpair)).trans
      (sub_sub_eq_zero_iff.mpr (hu.2 v))
  refine ⟨⟨u₀ + (w : SobolevH1Vec Ω), hw_sol, fun u' hu' ↦ ?_⟩,
    ⟨1 / α, one_div_pos.mpr hα, fun u hu ↦ ?_⟩⟩
  · have hw_eq : (⟨u' - u₀, hu'.1⟩ : MixedDirichletH1Vec hd hΩ ΓD) = w :=
      hw_uniq ⟨u' - u₀, hu'.1⟩ ((vi_univ_iff_eq_zero A _).mpr (hinner_of_sol hu'))
    exact (add_sub_cancel u₀ u').symm.trans
      (congrArg (u₀ + ·) (congrArg Subtype.val hw_eq))
  · intro _ _
    have hnorm_w := norm_le_of_stronglyMonotone_zero hα hstrong (hinner_of_sol hu)
    have hA0_le := norm_thresholdedElasticOp_zero_le hd hΩ ΓD hle hDMin hDen u₀ f G_N
    have hdiv_re (x α : ℝ) : x / α = (1 / α) * x := by ring
    exact (Submodule.norm_coe ⟨u - u₀, hu.1⟩).symm.trans_le
      (hnorm_w.trans ((div_le_div_of_nonneg_right hA0_le hα.le).trans_eq (hdiv_re _ α)))

/-- **Theorem 1 (`thm:existence_uniqueness`, exact subcritical weak existence & uniqueness)**:
whenever the unique global dilatation-thresholded weak solution `u` has volumetric strain strictly
away from `ξ_crit` (`div u ∈ [ξMin, ξMax]` a.e. on `Ω`), `u` is an exact weak solution of Eq. (22)
and is the unique weak solution across the entire elliptic admissible regime. -/
theorem existsUnique_weakSolution_of_thresholded_in_ellipticRegime (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD : Set (EuclideanSpace ℝ (Fin d))} (hΓD_meas : MeasurableSet ΓD)
    (hΓD_sub : ΓD ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓD_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD)
    {E₁ E₂ β ξMin ξMax DMin cBulk : ℝ} (hle : ξMin ≤ ξMax)
    (hE₁ : 0 < E₁) (hDMin : 0 < DMin) (hcBulk : 0 < cBulk)
    (hDen : ∀ t ∈ Set.Icc ξMin ξMax, DMin ≤ constitutiveDenom E₁ E₂ (d : ℝ) β t)
    (hEll : ∀ t ∈ Set.Icc ξMin ξMax,
      cBulk ≤ 1 / E₁ + (d : ℝ) * scalarVolumetricStressDeriv E₁ E₂ (d : ℝ) β t)
    {u₀ : SobolevH1Vec Ω}
    {f : PiLp 2 fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {G_N : StrongDual ℝ (MixedDirichletH1Vec hd hΩ ΓD)}
    {u : SobolevH1Vec Ω}
    (hth : IsThresholdedWeakElasticSolution hd hΩ ΓD E₁ E₂ β ξMin ξMax f u₀ G_N u)
    (hu_adm : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      sobolevDivL u x ∈ Set.Icc ξMin ξMax) :
    IsWeakNonlinearElasticSolution hd hΩ ΓD E₁ E₂ β f u₀ G_N u ∧
      ∀ u' : SobolevH1Vec Ω,
        IsWeakNonlinearElasticSolution hd hΩ ΓD E₁ E₂ β f u₀ G_N u' →
        (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
          sobolevDivL u' x ∈ Set.Icc ξMin ξMax) →
        u' = u := by
  rcases hth with ⟨hdir, hpde_th⟩
  have hsol : IsWeakNonlinearElasticSolution hd hΩ ΓD E₁ E₂ β f u₀ G_N u := by
    rw [isWeakNonlinearElasticSolution_iff]
    refine ⟨hdir, fun v ↦ ?_⟩
    rw [← thresholdedElasticPairing_eq_nonlinearElasticPairing hΩ hle hDMin hDen hu_adm]
    exact hpde_th v
  refine ⟨hsol, fun u' hsol' hu'_adm ↦ ?_⟩
  have hadm₁ : (⟨u' - u₀, ((isWeakNonlinearElasticSolution_iff ..).mp hsol').1⟩ :
      MixedDirichletH1Vec hd hΩ ΓD) ∈ ellipticAdmissibleSet hd hΩ ΓD u₀ ξMin ξMax := by
    rw [mem_ellipticAdmissibleSet_iff]
    change ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      sobolevDivL (u₀ + (u' - u₀)) x ∈ Set.Icc ξMin ξMax
    rwa [add_sub_cancel u₀ u']
  have hadm₂ : (⟨u - u₀, ((isWeakNonlinearElasticSolution_iff ..).mp hsol).1⟩ :
      MixedDirichletH1Vec hd hΩ ΓD) ∈ ellipticAdmissibleSet hd hΩ ΓD u₀ ξMin ξMax := by
    rw [mem_ellipticAdmissibleSet_iff]
    change ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      sobolevDivL (u₀ + (u - u₀)) x ∈ Set.Icc ξMin ξMax
    rwa [add_sub_cancel u₀ u]
  exact eq_of_isWeakNonlinearElasticSolution hd hΩ hconn hΓD_meas hΓD_sub hΓD_pos hE₁ hDMin hcBulk
    hDen hEll hsol' hsol hadm₁ hadm₂

/-- For zero external forces (`f = 0, G_N = 0`) and any rigid translation Dirichlet lift
`u₀ = constW1pVec hfin c` (`0 ∈ [ξMin, ξMax]`), `u₀` is the unique weak solution of Eq. (22) in
`ellipticAdmissibleSet`. -/
theorem isWeakNonlinearElasticSolution_constW1pVec_zero_loads (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD : Set (EuclideanSpace ℝ (Fin d))} (hΓD_meas : MeasurableSet ΓD)
    (hΓD_sub : ΓD ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓD_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD)
    {E₁ E₂ β ξMin ξMax DMin cBulk : ℝ}
    (hE₁ : 0 < E₁) (hDMin : 0 < DMin) (hcBulk : 0 < cBulk)
    (h0_mem : (0 : ℝ) ∈ Set.Icc ξMin ξMax)
    (hDen : ∀ t ∈ Set.Icc ξMin ξMax, DMin ≤ constitutiveDenom E₁ E₂ (d : ℝ) β t)
    (hEll : ∀ t ∈ Set.Icc ξMin ξMax,
      cBulk ≤ 1 / E₁ + (d : ℝ) * scalarVolumetricStressDeriv E₁ E₂ (d : ℝ) β t)
    (c : EuclideanSpace ℝ (Fin d)) :
    let hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤ :=
      (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top
    let u₀ : SobolevH1Vec Ω := constW1pVec hfin c
    IsWeakNonlinearElasticSolution hd hΩ ΓD E₁ E₂ β 0 u₀ 0 u₀ ∧
      ∀ u' : SobolevH1Vec Ω,
        IsWeakNonlinearElasticSolution hd hΩ ΓD E₁ E₂ β 0 u₀ 0 u' →
        (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
          sobolevDivL u' x ∈ Set.Icc ξMin ξMax) →
        u' = u₀ := by
  intro hfin u₀
  have hdiv0 : sobolevDivL u₀ =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun _ ↦ (0 : ℝ) := by
    dsimp only [u₀]; rw [sobolevDivL_constW1pVec]; exact Lp.coeFn_zero ℝ 2 _
  have hu₀_adm : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      sobolevDivL u₀ x ∈ Set.Icc ξMin ξMax := by
    filter_upwards [hdiv0] with x hx; rw [hx]; exact h0_mem
  have hth : IsThresholdedWeakElasticSolution hd hΩ ΓD E₁ E₂ β ξMin ξMax 0 u₀ 0 u₀ := by
    refine ⟨by simp, fun v ↦ ?_⟩
    have hae : (fun x ↦ thresholdedVolumetricStress E₁ E₂ (d : ℝ) β ξMin ξMax (sobolevDivL u₀ x) *
        sobolevDivL (v : SobolevH1Vec Ω) x) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hdiv0] with x hx
      rw [hx, thresholdedVolumetricStress_eq_of_mem_Icc h0_mem, scalarVolumetricStress_zero,
        zero_mul]
    have hs0 : sobolevSymmStrainL u₀ = 0 := sobolevSymmStrainL_constW1pVec hfin c
    have hpair0 : thresholdedElasticPairing E₁ E₂ β ξMin ξMax u₀ (v : SobolevH1Vec Ω) = 0 := by
      refine (thresholdedElasticPairing_def E₁ E₂ β ξMin ξMax u₀ (v : SobolevH1Vec Ω)).trans ?_
      have hlin0 : (1 / E₁) * ⟪sobolevSymmStrainL u₀, sobolevSymmStrainL (v : SobolevH1Vec Ω)⟫_ℝ =
          0 := by rw [hs0, inner_zero_left, mul_zero]
      have hint0 : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          thresholdedVolumetricStress E₁ E₂ (d : ℝ) β ξMin ξMax (sobolevDivL u₀ x) *
            sobolevDivL (v : SobolevH1Vec Ω) x) = 0 :=
        (integral_congr_ae hae).trans (by simp)
      exact (congrArg₂ HAdd.hAdd hlin0 hint0).trans (zero_add 0)
    have hf0 : ⟪(0 : PiLp 2 fun _ : Fin d ↦
        Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))),
        sobolevH1VecValueL (v : SobolevH1Vec Ω)⟫_ℝ = 0 :=
      inner_zero_left _
    have hg0 : (0 : StrongDual ℝ (MixedDirichletH1Vec hd hΩ ΓD)) v = 0 := rfl
    exact hpair0.trans ((add_zero 0).symm.trans (congrArg₂ HAdd.hAdd hf0.symm hg0.symm))
  exact existsUnique_weakSolution_of_thresholded_in_ellipticRegime hd hΩ hconn hΓD_meas hΓD_sub
    hΓD_pos (h0_mem.1.trans h0_mem.2) hE₁ hDMin hcBulk hDen hEll hth hu₀_adm

end DomainThresholdedOperator

end ThresholdedGlobalWellPosedness

section LinearElasticLimitAndDiskWitness

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- At `β = 0` (`E₁ + d E₂ ≠ 0`), `nonlinearElasticPairing E₁ E₂ 0` coincides identically with
`TauCeti.PDE.isotropicElasticBilin (1 / (2 * E₁)) (-E₂ / (E₁ + d * E₂))`. -/
theorem nonlinearElasticPairing_beta_zero_eq_isotropicElasticBilin
    (E₁ E₂ : ℝ) (u v : SobolevH1Vec Ω) :
    nonlinearElasticPairing E₁ E₂ 0 u v =
      isotropicElasticBilin (1 / (2 * E₁)) (-E₂ / (E₁ + (d : ℝ) * E₂)) u v := by
  have hlin : ∀ t : ℝ, scalarVolumetricStress E₁ E₂ (d : ℝ) 0 t =
      (-E₂ / (E₁ + (d : ℝ) * E₂)) * t := fun t ↦ by
    rw [scalarVolumetricStress_def, constitutiveDenom_zero_beta]; ring
  have hint : Integrable (fun x ↦
      scalarVolumetricStress E₁ E₂ (d : ℝ) 0 (sobolevDivL u x) * sobolevDivL v x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    have heq :
        (fun x ↦ scalarVolumetricStress E₁ E₂ (d : ℝ) 0 (sobolevDivL u x) * sobolevDivL v x) =
          fun x ↦ (-E₂ / (E₁ + (d : ℝ) * E₂)) * (sobolevDivL u x * sobolevDivL v x) := by
      ext x; rw [hlin]; ring
    rw [heq]
    exact ((Lp.memLp (sobolevDivL u)).integrable_mul (Lp.memLp (sobolevDivL v))).const_mul _
  have h1 : (1 / E₁) = 2 * (1 / (2 * E₁)) := by ring
  have hvol : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      scalarVolumetricStress E₁ E₂ (d : ℝ) 0 (sobolevDivL u x) * sobolevDivL v x =
      (-E₂ / (E₁ + (d : ℝ) * E₂)) * ⟪sobolevDivL u, sobolevDivL v⟫_ℝ := by
    rw [L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [hlin]; simp only [RCLike.inner_apply, conj_trivial]; ring
  exact (nonlinearElasticPairing_eq_inner_add_integral hint).trans
    ((congrArg₂ HAdd.hAdd
      (congrArg (· * ⟪sobolevSymmStrainL u, sobolevSymmStrainL v⟫_ℝ) h1) hvol).trans
      (isotropicElasticBilin_apply _ _ u v).symm)

/-- **Global well-posedness in the linear elastic limit (`β = 0`)**: when `0 < E₁`,
`E₁ + d * E₂ ≠ 0`, and Proposition 1's spherical ellipticity
`0 < 1 / E₁ - d * E₂ / (E₁ + d * E₂)` holds (in particular whenever `E₂ ≤ 0` and
`0 < E₁ + d * E₂`), Eq. (22) admits a globally unique weak solution `u ∈ H¹(Ω; ℝ^d)` for arbitrary
data `(f, u₀, G_N)` without any strain-truncation or smallness restriction, together with a uniform
`H¹` stability bound `‖u‖ ≤ C (‖f‖ + ‖u₀‖ + ‖G_N‖)`. -/
theorem existsUnique_linearElastic_weakSolution (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD : Set (EuclideanSpace ℝ (Fin d))} (hΓD_meas : MeasurableSet ΓD)
    (hΓD_sub : ΓD ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓD_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD)
    {E₁ E₂ : ℝ} (hE₁ : 0 < E₁) (hBulk : E₁ + (d : ℝ) * E₂ ≠ 0)
    (hSph : 0 < 1 / E₁ - (d : ℝ) * E₂ / (E₁ + (d : ℝ) * E₂)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : PiLp 2 fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
        (u₀ : SobolevH1Vec Ω)
        (G_N : StrongDual ℝ (MixedDirichletH1Vec hd hΩ ΓD)),
        (∃! u : SobolevH1Vec Ω, IsWeakNonlinearElasticSolution hd hΩ ΓD E₁ E₂ 0 f u₀ G_N u) ∧
        ∀ u : SobolevH1Vec Ω,
          IsWeakNonlinearElasticSolution hd hΩ ΓD E₁ E₂ 0 f u₀ G_N u →
          ‖u‖ ≤ C * (‖f‖ + ‖u₀‖ + ‖G_N‖) := by
  let μ : ℝ := 1 / (2 * E₁)
  let lam : ℝ := -E₂ / (E₁ + (d : ℝ) * E₂)
  have hμ : 0 < μ := by dsimp only [μ]; positivity
  have hbulk_lame : 0 < 2 * μ + (d : ℝ) * lam := by
    have heq : 2 * μ + (d : ℝ) * lam = 1 / E₁ - (d : ℝ) * E₂ / (E₁ + (d : ℝ) * E₂) := by
      dsimp only [μ, lam]; field_simp [hE₁.ne', hBulk]; ring
    rwa [heq]
  obtain ⟨C, hC, hsol⟩ := existsUnique_weakMixedLame_inhomogeneous hd hΩ hconn hΓD_meas hΓD_sub
    hΓD_pos hμ hbulk_lame
  refine ⟨C, hC, fun f u₀ G_N ↦ ?_⟩
  have hequiv (u : SobolevH1Vec Ω) :
      IsWeakNonlinearElasticSolution hd hΩ ΓD E₁ E₂ 0 f u₀ G_N u ↔
        u - u₀ ∈ mixedDirichletSubmodule hd hΩ ΓD ∧
        ∀ v : MixedDirichletH1Vec hd hΩ ΓD,
          isotropicElasticBilin μ lam u (v : SobolevH1Vec Ω) =
            ⟪f, sobolevH1VecValueL (v : SobolevH1Vec Ω)⟫_ℝ + G_N v := by
    simp only [isWeakNonlinearElasticSolution_iff,
      nonlinearElasticPairing_beta_zero_eq_isotropicElasticBilin, μ, lam]
  obtain ⟨huniq, hstab⟩ := hsol f u₀ G_N
  refine ⟨?_, fun u hu ↦ hstab u ((hequiv u).mp hu).1 ((hequiv u).mp hu).2⟩
  simpa only [hequiv] using huniq

/-- **Concrete 2D non-vacuity witness for Proposition 1 and Theorem 1**: on the open unit disk
`Ω = B(0, 1) ⊆ ℝ²` with clamped boundary `Γ_D = ∂B(0, 1)` and physical density-softening parameters
`E₁ = 5/4`, `E₂ = -1/4`, `β = -1` (`ξ_crit = -3/2`), the subcritical strain interval `[-1/2, 1/2]`
satisfies `1/2 ≤ D(ξ) ≤ 1` and `59/80 ≤ 1 / E₁ + 2 h'(ξ)`, so every assumption of Proposition 1
and Theorem 1 holds unconditionally on `B(0, 1)`. -/
theorem planarDiskWellPosedness_witness :
    let Ω2 : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
    let hLip : IsBoundedLipschitzDomain (Ω2 : Set (EuclideanSpace ℝ (Fin 2))) :=
      (isBoundedCkHolderDomain_ball (d := 2) le_rfl le_rfl le_rfl zero_le_one zero_lt_one
        0).isBoundedLipschitzDomain
    let ΓD : Set (EuclideanSpace ℝ (Fin 2)) := frontier (Ω2 : Set (EuclideanSpace ℝ (Fin 2)))
    criticalVolumetricStrain (5 / 4) (-(1 / 4)) 2 (-1) = -(3 / 2) ∧
      (∀ t ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2),
        (1 / 2 : ℝ) ≤ constitutiveDenom (5 / 4) (-(1 / 4)) 2 (-1) t ∧
          (59 / 80 : ℝ) ≤ 1 / (5 / 4 : ℝ) +
            2 * scalarVolumetricStressDeriv (5 / 4) (-(1 / 4)) 2 (-1) t) ∧
      (∀ (f : PiLp 2 fun _ : Fin 2 ↦
            Lp ℝ 2 (volume.restrict (Ω2 : Set (EuclideanSpace ℝ (Fin 2)))))
          (u₀ : SobolevH1Vec Ω2)
          (G_N : StrongDual ℝ (MixedDirichletH1Vec (by decide) hLip ΓD)),
        ∃! u : SobolevH1Vec Ω2,
          IsThresholdedWeakElasticSolution (by decide) hLip ΓD
            (5 / 4) (-(1 / 4)) (-1) (-(1 / 2)) (1 / 2) f u₀ G_N u) ∧
      IsWeakNonlinearElasticSolution (by decide) hLip ΓD (5 / 4) (-(1 / 4)) (-1) 0 0 0 0 := by
  intro Ω2 hLip ΓD
  have hcrit : criticalVolumetricStrain (5 / 4) (-(1 / 4)) 2 (-1) = -(3 / 2) := by
    rw [criticalVolumetricStrain_def]; norm_num
  have hden_bounds : ∀ t ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2),
      (1 / 2 : ℝ) ≤ constitutiveDenom (5 / 4) (-(1 / 4)) 2 (-1) t ∧
        constitutiveDenom (5 / 4) (-(1 / 4)) 2 (-1) t ≤ 1 := fun t ht ↦ by
    rw [constitutiveDenom_def]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hell_bounds : ∀ t ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2),
      (59 / 80 : ℝ) ≤ 1 / (5 / 4 : ℝ) +
        2 * scalarVolumetricStressDeriv (5 / 4) (-(1 / 4)) 2 (-1) t := fun t ht ↦ by
    have hb := (one_div_add_dim_mul_scalarVolumetricStressDeriv_bounds
      (by norm_num : (0 : ℝ) < 5 / 4) (by norm_num : (0 : ℝ) < 5 / 4 + 2 * (-(1 / 4)))
      (by norm_num : (0 : ℝ) < 1 / 2) hden_bounds ht).1
    linarith
  have hconn : IsConnected (Ω2 : Set (EuclideanSpace ℝ (Fin 2))) :=
    (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).isConnected ⟨0, mem_ball_self zero_lt_one⟩
  have hΓD_pos : 0 < euclideanSurfaceMeasure (Ω2 : Set (EuclideanSpace ℝ (Fin 2))) ΓD :=
    euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain hLip
      ⟨0, mem_ball_self zero_lt_one⟩
  have hDen1 : ∀ t ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2),
      (1 / 2 : ℝ) ≤ constitutiveDenom (5 / 4) (-(1 / 4)) ((2 : ℕ) : ℝ) (-1) t :=
    fun t ht ↦ by simpa using (hden_bounds t ht).1
  have hEll1 : ∀ t ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2),
      (59 / 80 : ℝ) ≤ 1 / (5 / 4 : ℝ) +
        ((2 : ℕ) : ℝ) * scalarVolumetricStressDeriv (5 / 4) (-(1 / 4)) ((2 : ℕ) : ℝ) (-1) t :=
    fun t ht ↦ by simpa using hell_bounds t ht
  refine ⟨hcrit, fun t ht ↦ ⟨(hden_bounds t ht).1, hell_bounds t ht⟩, fun f u₀ G_N ↦ ?_, ?_⟩
  · exact (existsUnique_thresholdedWeakElasticSolution (by decide) hLip hconn
      isClosed_frontier.measurableSet Subset.rfl hΓD_pos (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hDen1 hEll1 u₀ f G_N).1
  · have hzero := (isWeakNonlinearElasticSolution_constW1pVec_zero_loads (by decide) hLip hconn
      isClosed_frontier.measurableSet Subset.rfl hΓD_pos (by norm_num : (0 : ℝ) < 5 / 4)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 59 / 80)
      (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Set.Icc (-(1 / 2)) (1 / 2)) hDen1 hEll1 0).1
    have hc0 : constW1pVec (Ω := Ω2)
        ((isBoundedLipschitzDomain_iff.mp hLip).1.measure_lt_top) 0 = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [norm_constW1pVec_sq, norm_zero]; ring))
    simpa [hc0] using hzero

end LinearElasticLimitAndDiskWitness

end Papers.arxiv_2512_21443
