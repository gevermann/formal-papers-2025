module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Weigl, Ronny Bergmann, Anton Schiela,
   "Newton's method for nonlinear mappings into vector bundles Part II: Application to
   variational problems", arXiv:2507.13836, https://arxiv.org/abs/2507.13836v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13836.ObstacleOperators

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Semismooth Newton Differentiability for the Geodesic Obstacle Problem

Formalization under standard Lean axioms of semismooth Newton differentiability
(`IsNewtonDifferentiableAt`) for the Moreau–Yosida penalized obstacle geodesic problem in Section
6.2 of Laura Weigl, Ronny Bergmann, and Anton
Schiela, *"Newton's method for nonlinear mappings into vector bundles Part II: Application to
Variational Problems"* (`arXiv:2507.13836v1`).

## Main declarations

- **Euclidean and covariantly back-transported semismoothness**:
  `isNewtonDifferentiableAt_obstaclePenaltyDerivCLM`,
  `isNewtonDifferentiableAt_obstacleTransportedDerivCLM`.
- **North-pole spherical cap semismoothness & transverse cap-crossing `S²` witness**:
  `isNewtonDifferentiableAt_northPoleCap_transported`, `capCrossingCurve`,
  `capCrossingCurve_mem_sphere`, `contDiff_capCrossingCurve`, `capCrossingCurve_zero`,
  `capCrossingCurve_one`, `capCrossingCurve_half`, `capCrossingCurve_contact`,
  `isNewtonDifferentiableAt_northPoleCap_capCrossing`.

## Source correspondence

Anchored to `contentMain.tex` (`arXiv:2507.13836v1`),
Section 6.2 (`\label{sec:ObstacleProblemElasticGeodesics}`, lines 846–893).

## Formalization Notes

None.
-/

@[expose] public section

open Bundle Filter Set
open scoped InnerProductSpace Manifold Topology

namespace Papers.arxiv_2507_13836

section ObstacleSemismoothCLM

/-! ### Semismooth Newton differentiability on `C1Curve T E` (Section 6.2) -/

private theorem fderiv2_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E → E →L[ℝ] E) (hP : ContDiff ℝ 2 P) (x v w : E) :
    fderiv ℝ (fderiv ℝ P) x v w = fderiv ℝ (fderiv ℝ P) x w v :=
  ((hP.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)).eq v w

private theorem norm_sub_le_of_mem_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y z : E} (hy : y ∈ segment ℝ x z) : ‖y - x‖ ≤ ‖z - x‖ := by
  rcases hy with ⟨a, b, _, hb, hab, rfl⟩
  have ha1 : a = 1 - b := by linarith
  subst ha1
  have hEq : (1 - b) • x + b • z - x = b • (z - x) := by
    rw [sub_smul, one_smul, smul_sub]; abel
  rw [hEq, norm_smul, Real.norm_of_nonneg hb]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)

private theorem mvt_diff_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} (hg : ContDiff ℝ 1 g) {x₀ x : E}
    {M : ℝ} (hbd : ∀ y ∈ segment ℝ x₀ x, ‖fderiv ℝ g y‖ ≤ M) :
    ‖g x - g x₀‖ ≤ M * ‖x - x₀‖ :=
  (convex_segment x₀ x).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun y _ ↦ (hg.differentiable one_ne_zero y).hasFDerivAt.hasFDerivWithinAt)
    hbd (left_mem_segment ℝ x₀ x) (right_mem_segment ℝ x₀ x)

private theorem mvt_fderiv_rem_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} (hg : ContDiff ℝ 1 g) {x₀ x : E}
    {ε : ℝ} (hmod : ∀ y ∈ segment ℝ x₀ x, ‖fderiv ℝ g y - fderiv ℝ g x‖ ≤ ε) :
    ‖g x - g x₀ - fderiv ℝ g x (x - x₀)‖ ≤ ε * ‖x - x₀‖ :=
  (convex_segment x₀ x).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f' := fderiv ℝ g) (φ := fderiv ℝ g x)
    (fun y _ ↦ (hg.differentiable one_ne_zero y).hasFDerivAt.hasFDerivWithinAt)
    hmod (left_mem_segment ℝ x₀ x) (right_mem_segment ℝ x₀ x)

private theorem exists_uniform_modulus_on_c1Curve {T : ℝ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    (G : E → F) (hG : Continuous G) (γStar : C1Curve T E) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t : Set.uIcc (0 : ℝ) T, ∀ v : E, ‖v‖ < δ →
      ‖G (c1CurveVal γStar t + v) - G (c1CurveVal γStar t)‖ < ε := by
  let H : Set.uIcc (0 : ℝ) T × E → ℝ :=
    fun q ↦ ‖G (c1CurveVal γStar q.1 + q.2) - G (c1CurveVal γStar q.1)‖
  have hH : Continuous H :=
    ((hG.comp ((c1CurveVal γStar).continuous.comp continuous_fst |>.add continuous_snd)).sub
      (hG.comp ((c1CurveVal γStar).continuous.comp continuous_fst))).norm
  have h0 : ∀ t : Set.uIcc (0 : ℝ) T,
      ∃ r > 0, ∃ s ∈ 𝓝 t, ∀ t' ∈ s, ∀ v : E, ‖v‖ < r → H (t', v) < ε := by
    intro t
    have hMem : H ⁻¹' Set.Iio ε ∈ 𝓝 (t, (0 : E)) :=
      hH.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds (by simpa [H] using hε))
    rw [nhds_prod_eq] at hMem
    obtain ⟨s, hs, u, hu, hsu⟩ := Filter.mem_prod_iff.mp hMem
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hu
    exact ⟨r, hr, s, hs, fun t' ht' v hv ↦ hsu ⟨ht', hball (by simpa [dist_zero_right] using hv)⟩⟩
  choose r hr s hs hbound using h0
  let : CompactSpace (Set.uIcc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_uIcc
  obtain ⟨I, hI⟩ := isCompact_univ.elim_nhds_subcover s (fun t _ ↦ hs t)
  by_cases hIne : I.Nonempty
  · refine ⟨I.inf' hIne r, (Finset.lt_inf'_iff hIne).mpr fun t _ ↦ hr t, fun t' v hv ↦ ?_⟩
    rcases Set.mem_iUnion₂.mp (hI.2 (Set.mem_univ t')) with ⟨t, htI, hts⟩
    exact hbound t t' hts v (hv.trans_le (Finset.inf'_le r htI))
  · refine ⟨1, one_pos, fun t' _ _ ↦ ?_⟩
    exfalso
    rcases Set.mem_iUnion₂.mp (hI.2 (Set.mem_univ t')) with ⟨t, htI, _⟩
    exact hIne ⟨t, htI⟩

private theorem exists_uniform_bound_near_c1Curve {T : ℝ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    (G : E → F) (hG : Continuous G) (γStar : C1Curve T E) :
    ∃ δ > 0, ∃ M : ℝ, 0 ≤ M ∧ ∀ t : Set.uIcc (0 : ℝ) T, ∀ v : E, ‖v‖ < δ →
      ‖G (c1CurveVal γStar t + v)‖ ≤ M := by
  obtain ⟨δ, hδ, hmod⟩ := exists_uniform_modulus_on_c1Curve G hG γStar one_pos
  let : CompactSpace (Set.uIcc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_uIcc
  have hcomp : IsCompact ((fun t : Set.uIcc (0 : ℝ) T ↦ G (c1CurveVal γStar t)) '' Set.univ) :=
    isCompact_univ.image (hG.comp (c1CurveVal γStar).continuous)
  obtain ⟨C, hC⟩ := hcomp.isBounded.exists_norm_le
  refine ⟨δ, hδ, max C 0 + 1, by positivity, fun t v hv ↦ ?_⟩
  have hbase : ‖G (c1CurveVal γStar t)‖ ≤ max C 0 :=
    (hC _ (Set.mem_image_of_mem _ (Set.mem_univ t))).trans (le_max_left _ _)
  calc ‖G (c1CurveVal γStar t + v)‖
      = ‖(G (c1CurveVal γStar t + v) - G (c1CurveVal γStar t)) + G (c1CurveVal γStar t)‖ := by
        congr 1; abel
    _ ≤ ‖G (c1CurveVal γStar t + v) - G (c1CurveVal γStar t)‖ + ‖G (c1CurveVal γStar t)‖ :=
        norm_add_le _ _
    _ ≤ 1 + max C 0 := add_le_add (hmod t v hv).le hbase
    _ = max C 0 + 1 := add_comm _ _

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Local `NormedAddCommGroup` instance on bilinear CLMs `E →L[ℝ] E →L[ℝ] E`. -/
noncomputable local instance instLocalSemiCLM2NACG :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
/-- Local `NormedSpace` instance on bilinear CLMs `E →L[ℝ] E →L[ℝ] E`. -/
noncomputable local instance instLocalSemiCLM2NS :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
/-- Local `NormedAddCommGroup` instance on trilinear CLMs `E →L[ℝ] E →L[ℝ] E →L[ℝ] E`. -/
noncomputable local instance instLocalSemiCLM3NACG :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
/-- Local `NormedSpace` instance on trilinear CLMs `E →L[ℝ] E →L[ℝ] E →L[ℝ] E`. -/
noncomputable local instance instLocalSemiCLM3NS :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
/-- Local `NormedAddCommGroup` instance on bilinear forms `E →L[ℝ] E →L[ℝ] ℝ`. -/
noncomputable local instance instLocalSemiCLM2RNACG :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
/-- Local `NormedSpace` instance on bilinear forms `E →L[ℝ] E →L[ℝ] ℝ`. -/
noncomputable local instance instLocalSemiCLM2RNS :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

private theorem abs_posPart_sub_le (x y : ℝ) : |posPart x - posPart y| ≤ |x - y| := by
  simp_rw [posPart_def]
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · simp [max_eq_right hx, max_eq_right hy]
  · rw [max_eq_right hx, max_eq_left hy, sub_zero, abs_of_nonneg hx, abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left hx, max_eq_right hy, zero_sub, abs_neg, abs_of_nonneg hy, abs_sub_comm,
      abs_of_nonneg (by linarith)]
    linarith
  · simp [max_eq_left hx, max_eq_left hy]

private theorem posPart_newtonRemainder_eq_zero (s u uStar : ℝ)
    (h : uStar = 0 ∨ (0 < u ∧ 0 < uStar) ∨ (u < 0 ∧ uStar < 0)) :
    posPartNewtonDeriv s u * (u - uStar) - (posPart u - posPart uStar) = 0 := by
  rcases h with rfl | ⟨hu, huStar⟩ | ⟨hu, huStar⟩
  · simp only [sub_zero, posPart_def, max_self, posPartNewtonDeriv_def]
    rcases lt_trichotomy u 0 with hlt | rfl | hgt
    · simp [hlt, max_eq_left hlt.le]
    · simp
    · simp [not_lt.mpr hgt.le, hgt, max_eq_right hgt.le]
  · simp [posPartNewtonDeriv_def, posPart_def, not_lt.mpr hu.le, hu,
      max_eq_right hu.le, max_eq_right huStar.le]
  · simp [posPartNewtonDeriv_def, posPart_def, hu, max_eq_left hu.le, max_eq_left huStar.le]

private theorem abs_le_sub_of_posPart_newtonRemainder_ne_zero (s u uStar : ℝ)
    (hne : posPartNewtonDeriv s u * (u - uStar) - (posPart u - posPart uStar) ≠ 0) :
    0 < |uStar| ∧ |uStar| ≤ |u - uStar| := by
  have huStar_ne : uStar ≠ 0 := fun h0 ↦
    hne (posPart_newtonRemainder_eq_zero s u uStar (Or.inl h0))
  refine ⟨abs_pos.mpr huStar_ne, ?_⟩
  rcases lt_or_gt_of_ne huStar_ne with huStar_neg | huStar_pos
  · have hu_nonneg : 0 ≤ u := by
      by_contra hu_neg
      exact hne (posPart_newtonRemainder_eq_zero s u uStar
        (Or.inr (Or.inr ⟨not_le.mp hu_neg, huStar_neg⟩)))
    rw [abs_of_neg huStar_neg, abs_of_nonneg (by linarith)]
    linarith
  · have hu_nonpos : u ≤ 0 := by
      by_contra hu_pos
      exact hne (posPart_newtonRemainder_eq_zero s u uStar
        (Or.inr (Or.inl ⟨not_le.mp hu_pos, huStar_pos⟩)))
    rw [abs_of_pos huStar_pos, abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith

private theorem abs_posPart_newtonRemainder_le (s u uStar : ℝ) :
    |posPartNewtonDeriv s u * (u - uStar) - (posPart u - posPart uStar)| ≤
      (max 1 |s| + 1) * |u - uStar| := by
  have h1 : |posPartNewtonDeriv s u * (u - uStar)| ≤ max 1 |s| * |u - uStar| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_posPartNewtonDeriv_le s u) (abs_nonneg _)
  calc |posPartNewtonDeriv s u * (u - uStar) - (posPart u - posPart uStar)|
      ≤ |posPartNewtonDeriv s u * (u - uStar)| + |posPart u - posPart uStar| := abs_sub _ _
    _ ≤ max 1 |s| * |u - uStar| + 1 * |u - uStar| :=
        add_le_add h1 (by simpa only [one_mul] using abs_posPart_sub_le u uStar)
    _ = (max 1 |s| + 1) * |u - uStar| := (add_mul _ _ _).symm

private theorem measurableSet_activeShell (T : ℝ) (g : C(Set.uIcc (0 : ℝ) T, ℝ)) (η : ℝ) :
    MeasurableSet
      {t ∈ Set.uIoc (0 : ℝ) T |
        ∃ ht : t ∈ Set.uIcc (0 : ℝ) T, 0 < |g ⟨t, ht⟩| ∧ |g ⟨t, ht⟩| ≤ η} := by
  have hcont : Continuous (fun t : Set.uIcc (0 : ℝ) T ↦ |g t|) := g.continuous.abs
  have hOpen : IsOpen {t : Set.uIcc (0 : ℝ) T | 0 < |g t|} :=
    (isOpen_Ioi (a := (0 : ℝ))).preimage hcont
  have hClosed : IsClosed {t : Set.uIcc (0 : ℝ) T | |g t| ≤ η} := isClosed_Iic.preimage hcont
  obtain ⟨U, hUo, hU⟩ := isOpen_induced_iff.mp hOpen
  have hEq :
      {t ∈ Set.uIoc (0 : ℝ) T |
        ∃ ht : t ∈ Set.uIcc (0 : ℝ) T, 0 < |g ⟨t, ht⟩| ∧ |g ⟨t, ht⟩| ≤ η} =
        Set.uIoc (0 : ℝ) T ∩ ((U ∩ Set.uIcc 0 T) ∩ ((Subtype.val : Set.uIcc (0 : ℝ) T → ℝ) ''
          {t : Set.uIcc (0 : ℝ) T | |g t| ≤ η})) := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_image, Subtype.exists]
    constructor
    · rintro ⟨htIoc, htIcc, hpos, hle⟩
      have hmemU : (⟨t, htIcc⟩ : Set.uIcc (0 : ℝ) T) ∈ Subtype.val ⁻¹' U := by rwa [hU]
      exact ⟨htIoc, ⟨hmemU, htIcc⟩, t, htIcc, hle, rfl⟩
    · rintro ⟨htIoc, ⟨htU, _⟩, s, hsIcc, hle, rfl⟩
      have hpos : 0 < |g ⟨s, hsIcc⟩| := by
        change (⟨s, hsIcc⟩ : Set.uIcc (0 : ℝ) T) ∈ {t : Set.uIcc (0 : ℝ) T | 0 < |g t|}
        rw [← hU]; exact htU
      exact ⟨htIoc, hsIcc, hpos, hle⟩
  rw [hEq]
  have hClosedR : IsClosed ((Subtype.val : Set.uIcc (0 : ℝ) T → ℝ) ''
      {t : Set.uIcc (0 : ℝ) T | |g t| ≤ η}) :=
    (Topology.IsClosedEmbedding.subtypeVal isClosed_uIcc).isClosed_iff_image_isClosed.mp hClosed
  exact measurableSet_uIoc.inter
    ((hUo.measurableSet.inter measurableSet_uIcc).inter hClosedR.measurableSet)

private theorem tendsto_volume_activeShell (T : ℝ) (g : C(Set.uIcc (0 : ℝ) T, ℝ)) :
    Tendsto
      (fun η : ℝ ↦ (MeasureTheory.volume
        {t ∈ Set.uIoc (0 : ℝ) T |
          ∃ ht : t ∈ Set.uIcc (0 : ℝ) T, 0 < |g ⟨t, ht⟩| ∧ |g ⟨t, ht⟩| ≤ η}).toReal)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let S : ℝ → Set ℝ := fun η ↦
    {t ∈ Set.uIoc (0 : ℝ) T | ∃ ht : t ∈ Set.uIcc (0 : ℝ) T, 0 < |g ⟨t, ht⟩| ∧ |g ⟨t, ht⟩| ≤ η}
  let Sn : ℕ → Set ℝ := fun n ↦ S (1 / ((n : ℝ) + 1))
  have hSn_anti : Antitone Sn := fun m n hmn t ht ↦ by
    rcases ht.2 with ⟨htIcc, hpos, hle⟩
    exact ⟨ht.1, htIcc, hpos, hle.trans (one_div_le_one_div_of_le (by positivity) (by gcongr))⟩
  have hSn_fin : ∀ n : ℕ, MeasureTheory.volume (Sn n) ≠ ⊤ := fun n ↦
    ne_top_of_le_ne_top (by rw [Real.volume_uIoc]; exact ENNReal.ofReal_ne_top)
      (MeasureTheory.measure_mono fun t ht ↦ ht.1)
  have hInter_empty : (⋂ n : ℕ, Sn n) = ∅ := by
    ext t
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
    intro hAll
    obtain ⟨_, _, hpos, _⟩ := hAll 0
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    obtain ⟨_, _, _, hle⟩ := hAll n
    linarith
  have hLim : Tendsto (fun n : ℕ ↦ (MeasureTheory.volume (Sn n)).toReal) atTop (𝓝 0) := by
    have hMeas := MeasureTheory.tendsto_measure_iInter_atTop (s := Sn)
      (fun n ↦ (measurableSet_activeShell T g (1 / ((n : ℝ) + 1))).nullMeasurableSet)
      hSn_anti ⟨0, hSn_fin 0⟩
    rw [hInter_empty, MeasureTheory.measure_empty] at hMeas
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hMeas
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hLim) ε hε
  refine ⟨1 / ((N : ℝ) + 1), by positivity, fun η hη_pos hη_lt ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos] at hη_lt
  have hsub : S η ⊆ Sn N := fun t ht ↦ by
    rcases ht.2 with ⟨htIcc, hpos, hle⟩
    exact ⟨ht.1, htIcc, hpos, hle.trans hη_lt.le⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
  refine (ENNReal.toReal_mono (hSn_fin N) (MeasureTheory.measure_mono hsub)).trans_lt ?_
  have hdist := hN N le_rfl
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hdist

private theorem norm_integral_uIoc_split_shell {T C : ℝ} {S : Set ℝ} {f : ℝ → ℝ}
    (hS : MeasurableSet S) (hSsub : S ⊆ Set.uIoc (0 : ℝ) T) (hC : 0 ≤ C)
    (hZero : ∀ t ∈ Set.uIoc (0 : ℝ) T, t ∉ S → f t = 0)
    (hBound : ∀ t ∈ Set.uIoc (0 : ℝ) T, t ∈ S → |f t| ≤ C) :
    ‖∫ t in (0 : ℝ)..T, f t‖ ≤ C * (MeasureTheory.volume S).toReal := by
  by_cases hf : MeasureTheory.IntegrableOn f (Set.uIoc (0 : ℝ) T) MeasureTheory.volume
  · refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
    have hVol : MeasureTheory.volume (Set.uIoc (0 : ℝ) T) ≠ ⊤ := by
      rw [Real.volume_uIoc]; exact ENNReal.ofReal_ne_top
    have hgInt : MeasureTheory.IntegrableOn (S.indicator fun _ ↦ C)
        (Set.uIoc (0 : ℝ) T) MeasureTheory.volume :=
      (MeasureTheory.integrableOn_const (hs := hVol)).indicator hS
    have hle : (fun t ↦ ‖f t‖) ≤ᵐ[MeasureTheory.volume.restrict (Set.uIoc (0 : ℝ) T)]
        S.indicator fun _ ↦ C := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with t ht
      by_cases htS : t ∈ S
      · simpa [Set.indicator_of_mem htS, Real.norm_eq_abs] using hBound t ht htS
      · simp [Set.indicator_of_notMem htS, hZero t ht htS]
    calc ∫ t in Set.uIoc (0 : ℝ) T, ‖f t‖
        ≤ ∫ t in Set.uIoc (0 : ℝ) T, S.indicator (fun _ ↦ C) t :=
          MeasureTheory.setIntegral_mono_ae_restrict hf.norm hgInt hle
      _ = ∫ t in Set.uIoc (0 : ℝ) T ∩ S, C := MeasureTheory.setIntegral_indicator hS
      _ = C * (MeasureTheory.volume S).toReal := by
          rw [Set.inter_eq_self_of_subset_right hSsub, MeasureTheory.setIntegral_const,
            smul_eq_mul, mul_comm, MeasureTheory.Measure.real]
  · have hni : ¬ IntervalIntegrable f MeasureTheory.volume 0 T := by rwa [intervalIntegrable_iff]
    rw [intervalIntegral.integral_undef hni]
    simp only [norm_zero]; positivity

private theorem isNewtonDifferentiableAt_of_apply_bound {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {W : X → StrongDual ℝ Y} {W' : X → X →L[ℝ] StrongDual ℝ Y} {xStar : X}
    (h : ∀ ε > 0, ∀ᶠ x in 𝓝 xStar, ∀ y : Y,
      |W' x (x - xStar) y - (W x y - W xStar y)| ≤ ε * ‖x - xStar‖ * ‖y‖) :
    IsNewtonDifferentiableAt W W' xStar := by
  rw [isNewtonDifferentiableAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [h ε hε] with x hx
  exact ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hε.le (norm_nonneg _)) fun y ↦ by
    simpa [Real.norm_eq_abs, mul_assoc] using hx y

private theorem single_obstacle_semismooth_bound (T s : ℝ) (g : E → ℝ) (hg : ContDiff ℝ 2 g)
    (γStar : C1Curve T E) :
    ∀ ε > 0, ∀ᶠ γ : C1Curve T E in 𝓝 γStar, ∀ φ : C1Curve T E,
      |∫ t in (0 : ℝ)..T, (posPartNewtonDeriv s (g (extUicc (c1CurveVal γ) t)) *
          fderiv ℝ g (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal (γ - γStar)) t) *
          fderiv ℝ g (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal φ) t) +
        posPart (g (extUicc (c1CurveVal γ) t)) *
          fderiv ℝ (fderiv ℝ g) (extUicc (c1CurveVal γ) t)
            (extUicc (c1CurveVal (γ - γStar)) t) (extUicc (c1CurveVal φ) t) -
        (posPart (g (extUicc (c1CurveVal γ) t)) *
            fderiv ℝ g (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal φ) t) -
          posPart (g (extUicc (c1CurveVal γStar) t)) *
            fderiv ℝ g (extUicc (c1CurveVal γStar) t) (extUicc (c1CurveVal φ) t)))| ≤
        ε * ‖γ - γStar‖ * ‖φ‖ := by
  intro ε hε
  have hDg : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (m := 1) le_rfl
  obtain ⟨δ₁, hδ₁, Mg, hMg0, hMg⟩ := exists_uniform_bound_near_c1Curve g hg.continuous γStar
  obtain ⟨δ₂, hδ₂, MDg, hMDg0, hMDg⟩ :=
    exists_uniform_bound_near_c1Curve (fderiv ℝ g) (hg.continuous_fderiv (by simp)) γStar
  obtain ⟨δ₃, hδ₃, MD2g, hMD2g0, hMD2g⟩ :=
    exists_uniform_bound_near_c1Curve (fderiv ℝ (fderiv ℝ g))
      (hDg.continuous_fderiv one_ne_zero) γStar
  let C_T : ℝ := max |T| 1
  have hCT : 0 < C_T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let η : ℝ := ε / (4 * C_T * ((max 1 |s| + 1) * MDg * 2 + 1))
  have hη : 0 < η := by positivity
  obtain ⟨δ₄, hδ₄, hmod1⟩ := exists_uniform_modulus_on_c1Curve (fderiv ℝ g)
    (hg.continuous_fderiv (by simp)) γStar hη
  let η₂ : ℝ := ε / (4 * C_T * (2 * Mg + 1))
  have hη₂ : 0 < η₂ := by positivity
  obtain ⟨δ₅, hδ₅, hmod2⟩ :=
    exists_uniform_modulus_on_c1Curve (fderiv ℝ (fderiv ℝ g))
      (hDg.continuous_fderiv one_ne_zero) γStar hη₂
  let gStarC : C(Set.uIcc (0 : ℝ) T, ℝ) := ⟨fun t ↦ g (c1CurveVal γStar t),
    hg.continuous.comp (c1CurveVal γStar).continuous⟩
  have hShellLim := tendsto_volume_activeShell T gStarC
  let C_shell : ℝ := (max 1 |s| + 1) * MDg * MDg + 1
  have hCS0 : 0 < C_shell := by positivity
  rw [Metric.tendsto_nhdsWithin_nhds] at hShellLim
  obtain ⟨δ_shell, hδ_shell, hShell⟩ := hShellLim (ε / (4 * C_shell)) (by positivity)
  let δ_main : ℝ := min (min δ₁ (min δ₂ δ₃)) (min (min δ₄ δ₅)
    (min (δ_shell / (MDg + 1)) (ε / (4 * C_T * (MDg * MD2g + 1)))))
  have hδ_main : 0 < δ_main := by positivity
  filter_upwards [Metric.ball_mem_nhds γStar hδ_main] with γ hγ_ball φ
  rw [Metric.mem_ball, dist_eq_norm] at hγ_ball
  have hγ_δ1 : ‖γ - γStar‖ < δ₁ := hγ_ball.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hγ_δ2 : ‖γ - γStar‖ < δ₂ :=
    hγ_ball.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hγ_δ3 : ‖γ - γStar‖ < δ₃ :=
    hγ_ball.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hγ_δ4 : ‖γ - γStar‖ < δ₄ :=
    hγ_ball.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hγ_δ5 : ‖γ - γStar‖ < δ₅ :=
    hγ_ball.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hγ_shell : ‖γ - γStar‖ < δ_shell / (MDg + 1) :=
    hγ_ball.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hγ_quad : ‖γ - γStar‖ < ε / (4 * C_T * (MDg * MD2g + 1)) :=
    hγ_ball.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  by_cases hEqγ : γ = γStar
  · subst hEqγ; simp
  have hDistPos : 0 < ‖γ - γStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hEqγ)
  have hγVal_dist : ∀ t : Set.uIcc (0 : ℝ) T,
      ‖c1CurveVal γ t - c1CurveVal γStar t‖ ≤ ‖γ - γStar‖ := fun t ↦ by
    simpa only [c1CurveVal_sub, ContinuousMap.coe_sub, Pi.sub_apply] using
      norm_c1CurveVal_le (γ - γStar) t
  have hSeg_bound : ∀ t : Set.uIcc (0 : ℝ) T,
      ∀ y ∈ segment ℝ (c1CurveVal γStar t) (c1CurveVal γ t),
      ‖fderiv ℝ g y‖ ≤ MDg ∧ ‖fderiv ℝ g y - fderiv ℝ g (c1CurveVal γ t)‖ ≤ 2 * η ∧
        ‖fderiv ℝ (fderiv ℝ g) y - fderiv ℝ (fderiv ℝ g) (c1CurveVal γ t)‖ ≤ 2 * η₂ := by
    intro t y hy
    have hySub := norm_sub_le_of_mem_segment hy
    refine ⟨?_, ?_, ?_⟩
    · simpa [add_sub_cancel] using hMDg t (y - c1CurveVal γStar t)
        (hySub.trans_lt ((hγVal_dist t).trans_lt hγ_δ2))
    · have h1 := hmod1 t (y - c1CurveVal γStar t)
        (hySub.trans_lt ((hγVal_dist t).trans_lt hγ_δ4))
      have h2 := hmod1 t (c1CurveVal γ t - c1CurveVal γStar t) ((hγVal_dist t).trans_lt hγ_δ4)
      simp only [add_sub_cancel] at h1 h2
      calc _ = ‖(fderiv ℝ g y - fderiv ℝ g (c1CurveVal γStar t)) -
              (fderiv ℝ g (c1CurveVal γ t) - fderiv ℝ g (c1CurveVal γStar t))‖ := by
            congr 1; abel
        _ ≤ ‖fderiv ℝ g y - fderiv ℝ g (c1CurveVal γStar t)‖ +
              ‖fderiv ℝ g (c1CurveVal γ t) - fderiv ℝ g (c1CurveVal γStar t)‖ := norm_sub_le _ _
        _ ≤ η + η := add_le_add h1.le h2.le
        _ = 2 * η := (two_mul η).symm
    · have h1 := hmod2 t (y - c1CurveVal γStar t)
        (hySub.trans_lt ((hγVal_dist t).trans_lt hγ_δ5))
      have h2 := hmod2 t (c1CurveVal γ t - c1CurveVal γStar t) ((hγVal_dist t).trans_lt hγ_δ5)
      simp only [add_sub_cancel] at h1 h2
      calc _ = ‖(fderiv ℝ (fderiv ℝ g) y - fderiv ℝ (fderiv ℝ g) (c1CurveVal γStar t)) -
              (fderiv ℝ (fderiv ℝ g) (c1CurveVal γ t) -
                fderiv ℝ (fderiv ℝ g) (c1CurveVal γStar t))‖ := by
            congr 1; abel
        _ ≤ ‖fderiv ℝ (fderiv ℝ g) y - fderiv ℝ (fderiv ℝ g) (c1CurveVal γStar t)‖ +
              ‖fderiv ℝ (fderiv ℝ g) (c1CurveVal γ t) -
                fderiv ℝ (fderiv ℝ g) (c1CurveVal γStar t)‖ := norm_sub_le _ _
        _ ≤ η₂ + η₂ := add_le_add h1.le h2.le
        _ = 2 * η₂ := (two_mul η₂).symm
  let P1 : ℝ → ℝ := fun t ↦
    (posPartNewtonDeriv s (g (extUicc (c1CurveVal γ) t)) *
        (g (extUicc (c1CurveVal γ) t) - g (extUicc (c1CurveVal γStar) t)) -
      (posPart (g (extUicc (c1CurveVal γ) t)) - posPart (g (extUicc (c1CurveVal γStar) t)))) *
      fderiv ℝ g (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal φ) t)
  let P2 : ℝ → ℝ := fun t ↦
    posPartNewtonDeriv s (g (extUicc (c1CurveVal γ) t)) *
      (fderiv ℝ g (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal (γ - γStar)) t) -
        (g (extUicc (c1CurveVal γ) t) - g (extUicc (c1CurveVal γStar) t))) *
      fderiv ℝ g (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal φ) t)
  let P3 : ℝ → ℝ := fun t ↦
    posPart (g (extUicc (c1CurveVal γStar) t)) *
      (fderiv ℝ (fderiv ℝ g) (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal (γ - γStar)) t)
          (extUicc (c1CurveVal φ) t) -
        (fderiv ℝ g (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal φ) t) -
          fderiv ℝ g (extUicc (c1CurveVal γStar) t) (extUicc (c1CurveVal φ) t)))
  let P4 : ℝ → ℝ := fun t ↦
    (posPart (g (extUicc (c1CurveVal γ) t)) - posPart (g (extUicc (c1CurveVal γStar) t))) *
      fderiv ℝ (fderiv ℝ g) (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal (γ - γStar)) t)
        (extUicc (c1CurveVal φ) t)
  have hContValγ := continuousOn_extUicc (c1CurveVal γ)
  have hContValS := continuousOn_extUicc (c1CurveVal γStar)
  have hContValδ := continuousOn_extUicc (c1CurveVal (γ - γStar))
  have hContValφ := continuousOn_extUicc (c1CurveVal φ)
  have hPosCont : Continuous posPart := continuous_const.max continuous_id
  have hDfγ : ContinuousOn (fun t ↦ fderiv ℝ g (extUicc (c1CurveVal γ) t)
      (extUicc (c1CurveVal φ) t)) (Set.uIcc 0 T) :=
    ((hg.continuous_fderiv (by simp)).comp_continuousOn hContValγ).clm_apply hContValφ
  have hP1Int : IntervalIntegrable P1 MeasureTheory.volume 0 T := by
    have hh : ContinuousOn (fun t ↦
        (g (extUicc (c1CurveVal γ) t) - g (extUicc (c1CurveVal γStar) t)) *
          fderiv ℝ g (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal φ) t)) (Set.uIcc 0 T) :=
      ((hg.continuous.comp_continuousOn hContValγ).sub
        (hg.continuous.comp_continuousOn hContValS)).mul hDfγ
    have hA := intervalIntegrable_posPartNewtonDeriv_mul (s := s) hg.continuous γ hh
    have hB : ContinuousOn (fun t ↦ (posPart (g (extUicc (c1CurveVal γ) t)) -
        posPart (g (extUicc (c1CurveVal γStar) t))) *
        fderiv ℝ g (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal φ) t)) (Set.uIcc 0 T) :=
      (((hPosCont.comp hg.continuous).comp_continuousOn hContValγ).sub
        ((hPosCont.comp hg.continuous).comp_continuousOn hContValS)).mul hDfγ
    simpa only [P1, sub_mul, mul_assoc] using hA.sub hB.intervalIntegrable
  have hP2Int : IntervalIntegrable P2 MeasureTheory.volume 0 T := by
    have hh : ContinuousOn (fun t ↦
        (fderiv ℝ g (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal (γ - γStar)) t) -
          (g (extUicc (c1CurveVal γ) t) - g (extUicc (c1CurveVal γStar) t))) *
          fderiv ℝ g (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal φ) t)) (Set.uIcc 0 T) :=
      ((((hg.continuous_fderiv (by simp)).comp_continuousOn hContValγ).clm_apply hContValδ).sub
        ((hg.continuous.comp_continuousOn hContValγ).sub
          (hg.continuous.comp_continuousOn hContValS))).mul hDfγ
    simpa only [P2, mul_assoc] using
      intervalIntegrable_posPartNewtonDeriv_mul (s := s) hg.continuous γ hh
  have hD2Cont : ContinuousOn (fun t ↦ fderiv ℝ (fderiv ℝ g) (extUicc (c1CurveVal γ) t)
      (extUicc (c1CurveVal (γ - γStar)) t) (extUicc (c1CurveVal φ) t)) (Set.uIcc 0 T) :=
    (((hDg.continuous_fderiv one_ne_zero).comp_continuousOn hContValγ).clm_apply
      hContValδ).clm_apply hContValφ
  have hP3Int : IntervalIntegrable P3 MeasureTheory.volume 0 T :=
    (((hPosCont.comp hg.continuous).comp_continuousOn hContValS).mul
      (hD2Cont.sub (hDfγ.sub
        (((hg.continuous_fderiv (by simp)).comp_continuousOn hContValS).clm_apply
          hContValφ)))).intervalIntegrable
  have hP4Int : IntervalIntegrable P4 MeasureTheory.volume 0 T :=
    ((((hPosCont.comp hg.continuous).comp_continuousOn hContValγ).sub
      ((hPosCont.comp hg.continuous).comp_continuousOn hContValS)).mul hD2Cont).intervalIntegrable
  have hIntEq : (∫ t in (0 : ℝ)..T, (posPartNewtonDeriv s (g (extUicc (c1CurveVal γ) t)) *
          fderiv ℝ g (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal (γ - γStar)) t) *
          fderiv ℝ g (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal φ) t) +
        posPart (g (extUicc (c1CurveVal γ) t)) *
          fderiv ℝ (fderiv ℝ g) (extUicc (c1CurveVal γ) t)
            (extUicc (c1CurveVal (γ - γStar)) t) (extUicc (c1CurveVal φ) t) -
        (posPart (g (extUicc (c1CurveVal γ) t)) *
            fderiv ℝ g (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal φ) t) -
          posPart (g (extUicc (c1CurveVal γStar) t)) *
            fderiv ℝ g (extUicc (c1CurveVal γStar) t) (extUicc (c1CurveVal φ) t)))) =
      (∫ t in (0 : ℝ)..T, P1 t) + (∫ t in (0 : ℝ)..T, P2 t) +
        (∫ t in (0 : ℝ)..T, P3 t) + (∫ t in (0 : ℝ)..T, P4 t) := by
    have hCongr : (∫ t in (0 : ℝ)..T, (posPartNewtonDeriv s (g (extUicc (c1CurveVal γ) t)) *
          fderiv ℝ g (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal (γ - γStar)) t) *
          fderiv ℝ g (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal φ) t) +
        posPart (g (extUicc (c1CurveVal γ) t)) *
          fderiv ℝ (fderiv ℝ g) (extUicc (c1CurveVal γ) t)
            (extUicc (c1CurveVal (γ - γStar)) t) (extUicc (c1CurveVal φ) t) -
        (posPart (g (extUicc (c1CurveVal γ) t)) *
            fderiv ℝ g (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal φ) t) -
          posPart (g (extUicc (c1CurveVal γStar) t)) *
            fderiv ℝ g (extUicc (c1CurveVal γStar) t) (extUicc (c1CurveVal φ) t)))) =
        ∫ t in (0 : ℝ)..T, ((P1 t + P2 t) + P3 t) + P4 t :=
      intervalIntegral.integral_congr fun t _ ↦ by dsimp only [P1, P2, P3, P4]; ring
    rw [hCongr, intervalIntegral.integral_add ((hP1Int.add hP2Int).add hP3Int) hP4Int,
      intervalIntegral.integral_add (hP1Int.add hP2Int) hP3Int,
      intervalIntegral.integral_add hP1Int hP2Int]
  let ηShell : ℝ := (MDg + 1) * ‖γ - γStar‖
  have hηShell_pos : 0 < ηShell := mul_pos (by positivity) hDistPos
  have hηShell_lt : ηShell < δ_shell := by
    calc (MDg + 1) * ‖γ - γStar‖
        < (MDg + 1) * (δ_shell / (MDg + 1)) := mul_lt_mul_of_pos_left hγ_shell (by positivity)
      _ = δ_shell := mul_div_cancel₀ _ (by positivity)
  let S_act : Set ℝ := {t ∈ Set.uIoc (0 : ℝ) T |
    ∃ ht : t ∈ Set.uIcc (0 : ℝ) T, 0 < |gStarC ⟨t, ht⟩| ∧ |gStarC ⟨t, ht⟩| ≤ ηShell}
  have hS_vol : (MeasureTheory.volume S_act).toReal < ε / (4 * C_shell) := by
    have hη_dist : dist ηShell 0 = ηShell := by rw [Real.dist_eq, sub_zero, abs_of_pos hηShell_pos]
    have hs := hShell hηShell_pos (hη_dist.trans_lt hηShell_lt)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hs
  have hDfγ_bd : ∀ t : Set.uIcc (0 : ℝ) T, ‖fderiv ℝ g (c1CurveVal γ t)‖ ≤ MDg := fun t ↦ by
    simpa [add_sub_cancel] using hMDg t _ ((hγVal_dist t).trans_lt hγ_δ2)
  have hD2gγ_bd : ∀ t : Set.uIcc (0 : ℝ) T, ‖fderiv ℝ (fderiv ℝ g) (c1CurveVal γ t)‖ ≤ MD2g :=
    fun t ↦ by simpa [add_sub_cancel] using hMD2g t _ ((hγVal_dist t).trans_lt hγ_δ3)
  have hP1_bound : |∫ t in (0 : ℝ)..T, P1 t| ≤ (ε / 4) * ‖γ - γStar‖ * ‖φ‖ := by
    have hZero : ∀ t ∈ Set.uIoc (0 : ℝ) T, t ∉ S_act → P1 t = 0 := fun t ht hnS ↦ by
      have htIcc := Set.uIoc_subset_uIcc ht
      by_contra hne
      simp only [P1, extUicc_of_mem _ htIcc] at hne
      obtain ⟨hpos, hle⟩ := abs_le_sub_of_posPart_newtonRemainder_ne_zero _ _ _
        (left_ne_zero_of_mul hne)
      have hdiff : |g (c1CurveVal γ ⟨t, htIcc⟩) - g (c1CurveVal γStar ⟨t, htIcc⟩)| ≤ ηShell :=
        (mvt_diff_le (hg.of_le one_le_two) (fun y hy ↦ (hSeg_bound ⟨t, htIcc⟩ y hy).1)).trans
          (mul_le_mul (by linarith) (hγVal_dist ⟨t, htIcc⟩) (norm_nonneg _) (by positivity))
      exact hnS ⟨ht, htIcc, hpos, hle.trans hdiff⟩
    have hB : ∀ t ∈ Set.uIoc (0 : ℝ) T, t ∈ S_act →
        |P1 t| ≤ C_shell * ‖γ - γStar‖ * ‖φ‖ := fun t ht _ ↦ by
      have htIcc := Set.uIoc_subset_uIcc ht
      simp only [P1, extUicc_of_mem _ htIcc]
      rw [abs_mul]
      have hmvt : |g (c1CurveVal γ ⟨t, htIcc⟩) - g (c1CurveVal γStar ⟨t, htIcc⟩)| ≤
          MDg * ‖γ - γStar‖ :=
        (mvt_diff_le (hg.of_le one_le_two) (fun y hy ↦ (hSeg_bound ⟨t, htIcc⟩ y hy).1)).trans
          (mul_le_mul_of_nonneg_left (hγVal_dist ⟨t, htIcc⟩) hMDg0)
      have hφt : |fderiv ℝ g (c1CurveVal γ ⟨t, htIcc⟩) (c1CurveVal φ ⟨t, htIcc⟩)| ≤
          MDg * ‖φ‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul (hDfγ_bd ⟨t, htIcc⟩) (norm_c1CurveVal_le φ ⟨t, htIcc⟩)
            (norm_nonneg _) hMDg0)
      have hrem := (abs_posPart_newtonRemainder_le s (g (c1CurveVal γ ⟨t, htIcc⟩))
        (g (c1CurveVal γStar ⟨t, htIcc⟩))).trans (mul_le_mul_of_nonneg_left hmvt (by positivity))
      calc _ ≤ ((max 1 |s| + 1) * (MDg * ‖γ - γStar‖)) * (MDg * ‖φ‖) :=
            mul_le_mul hrem hφt (abs_nonneg _) (by positivity)
        _ ≤ C_shell * (‖γ - γStar‖ * ‖φ‖) := by
            rw [show ((max 1 |s| + 1) * (MDg * ‖γ - γStar‖)) * (MDg * ‖φ‖) =
              ((max 1 |s| + 1) * MDg * MDg) * (‖γ - γStar‖ * ‖φ‖) by ring]
            exact mul_le_mul_of_nonneg_right (by simp [C_shell])
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = C_shell * ‖γ - γStar‖ * ‖φ‖ := by ring
    have hsplit := norm_integral_uIoc_split_shell (T := T)
      (C := C_shell * ‖γ - γStar‖ * ‖φ‖)
      (measurableSet_activeShell T gStarC ηShell) (fun _ ht ↦ ht.1) (by positivity) hZero hB
    rw [Real.norm_eq_abs] at hsplit
    calc |∫ t in (0 : ℝ)..T, P1 t|
        ≤ (C_shell * ‖γ - γStar‖ * ‖φ‖) * (MeasureTheory.volume S_act).toReal := hsplit
      _ ≤ (C_shell * ‖γ - γStar‖ * ‖φ‖) * (ε / (4 * C_shell)) :=
          mul_le_mul_of_nonneg_left hS_vol.le (by positivity)
      _ = (ε / 4) * ‖γ - γStar‖ * ‖φ‖ := by have := hCS0.ne'; field_simp
  have hP2_bound : |∫ t in (0 : ℝ)..T, P2 t| ≤ (ε / 4) * ‖γ - γStar‖ * ‖φ‖ := by
    have hInt : |∫ t in (0 : ℝ)..T, P2 t| ≤
        (max 1 |s| * (2 * η) * MDg) * ‖γ - γStar‖ * ‖φ‖ * |T| :=
      norm_integral_le_of_nonneg_bound (by positivity) fun t ht ↦ by
        dsimp only [P2]
        simp only [extUicc_of_mem _ ht, c1CurveVal_sub, ContinuousMap.coe_sub, Pi.sub_apply]
        rw [abs_mul, abs_mul]
        have hmvt : |fderiv ℝ g (c1CurveVal γ ⟨t, ht⟩) (c1CurveVal γ ⟨t, ht⟩ -
              c1CurveVal γStar ⟨t, ht⟩) -
              (g (c1CurveVal γ ⟨t, ht⟩) - g (c1CurveVal γStar ⟨t, ht⟩))| ≤
            (2 * η) * ‖γ - γStar‖ := by
          rw [abs_sub_comm]
          exact (mvt_fderiv_rem_le (hg.of_le one_le_two)
            (fun y hy ↦ (hSeg_bound ⟨t, ht⟩ y hy).2.1)).trans
            (mul_le_mul_of_nonneg_left (hγVal_dist ⟨t, ht⟩) (by positivity))
        have hφt : |fderiv ℝ g (c1CurveVal γ ⟨t, ht⟩) (c1CurveVal φ ⟨t, ht⟩)| ≤ MDg * ‖φ‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul (hDfγ_bd ⟨t, ht⟩) (norm_c1CurveVal_le φ ⟨t, ht⟩) (norm_nonneg _) hMDg0)
        calc _ ≤ max 1 |s| * ((2 * η) * ‖γ - γStar‖) * (MDg * ‖φ‖) :=
              mul_le_mul (mul_le_mul (abs_posPartNewtonDeriv_le s _) hmvt (abs_nonneg _)
                (by positivity)) hφt (abs_nonneg _) (by positivity)
          _ = (max 1 |s| * (2 * η) * MDg) * ‖γ - γStar‖ * ‖φ‖ := by ring
    have hCoeff : max 1 |s| * (2 * η) * MDg * |T| ≤ ε / 4 := by
      have hDen : 0 < (max 1 |s| + 1) * MDg * 2 + 1 := by positivity
      calc max 1 |s| * (2 * η) * MDg * |T|
          ≤ max 1 |s| * (2 * η) * MDg * C_T :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
        _ = η * C_T * ((max 1 |s| * MDg) * 2) := by ring
        _ ≤ η * C_T * ((max 1 |s| + 1) * MDg * 2 + 1) := by gcongr; linarith
        _ = ε / 4 := by simp only [η]; field_simp
    calc _ ≤ (max 1 |s| * (2 * η) * MDg) * ‖γ - γStar‖ * ‖φ‖ * |T| := hInt
      _ = (max 1 |s| * (2 * η) * MDg * |T|) * (‖γ - γStar‖ * ‖φ‖) := by ring
      _ ≤ (ε / 4) * ‖γ - γStar‖ * ‖φ‖ := by
          rw [mul_assoc (ε / 4)]
          exact mul_le_mul_of_nonneg_right hCoeff (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hP3_bound : |∫ t in (0 : ℝ)..T, P3 t| ≤ (ε / 4) * ‖γ - γStar‖ * ‖φ‖ := by
    have hInt : |∫ t in (0 : ℝ)..T, P3 t| ≤
        (Mg * (2 * η₂)) * ‖γ - γStar‖ * ‖φ‖ * |T| :=
      norm_integral_le_of_nonneg_bound (by positivity) fun t ht ↦ by
        dsimp only [P3]
        simp only [extUicc_of_mem _ ht, c1CurveVal_sub, ContinuousMap.coe_sub, Pi.sub_apply]
        rw [abs_mul]
        have hpos_bd : |posPart (g (c1CurveVal γStar ⟨t, ht⟩))| ≤ Mg := by
          have h1 : |posPart (g (c1CurveVal γStar ⟨t, ht⟩))| ≤
              |g (c1CurveVal γStar ⟨t, ht⟩)| := by
            simpa [posPart_def] using abs_posPart_sub_le (g (c1CurveVal γStar ⟨t, ht⟩)) 0
          have h2 : |g (c1CurveVal γStar ⟨t, ht⟩)| ≤ Mg := by
            simpa using hMg ⟨t, ht⟩ 0 (by simpa using hδ₁)
          exact h1.trans h2
        have hOp := (mvt_fderiv_rem_le hDg (fun y hy ↦ (hSeg_bound ⟨t, ht⟩ y hy).2.2)).trans
          (mul_le_mul_of_nonneg_left (hγVal_dist ⟨t, ht⟩) (by positivity))
        have hEval := (ContinuousLinearMap.le_opNorm _ (c1CurveVal φ ⟨t, ht⟩)).trans
          (mul_le_mul hOp (norm_c1CurveVal_le φ ⟨t, ht⟩) (norm_nonneg _) (by positivity))
        rw [Real.norm_eq_abs, ← abs_neg] at hEval
        simp only [sub_apply, neg_sub] at hEval
        calc _ ≤ Mg * ((2 * η₂) * ‖γ - γStar‖ * ‖φ‖) :=
              mul_le_mul hpos_bd hEval (abs_nonneg _) hMg0
          _ = (Mg * (2 * η₂)) * ‖γ - γStar‖ * ‖φ‖ := by ring
    have hCoeff : Mg * (2 * η₂) * |T| ≤ ε / 4 := by
      calc Mg * (2 * η₂) * |T| ≤ Mg * (2 * η₂) * C_T :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
        _ = η₂ * C_T * (2 * Mg) := by ring
        _ ≤ η₂ * C_T * (2 * Mg + 1) := by gcongr; linarith
        _ = ε / 4 := by simp only [η₂]; field_simp
    calc _ ≤ (Mg * (2 * η₂)) * ‖γ - γStar‖ * ‖φ‖ * |T| := hInt
      _ = (Mg * (2 * η₂) * |T|) * (‖γ - γStar‖ * ‖φ‖) := by ring
      _ ≤ (ε / 4) * ‖γ - γStar‖ * ‖φ‖ := by
          rw [mul_assoc (ε / 4)]
          exact mul_le_mul_of_nonneg_right hCoeff (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hP4_bound : |∫ t in (0 : ℝ)..T, P4 t| ≤ (ε / 4) * ‖γ - γStar‖ * ‖φ‖ := by
    have hInt : |∫ t in (0 : ℝ)..T, P4 t| ≤
        (MDg * MD2g * ‖γ - γStar‖) * ‖γ - γStar‖ * ‖φ‖ * |T| :=
      norm_integral_le_of_nonneg_bound (by positivity) fun t ht ↦ by
        dsimp only [P4]
        simp only [extUicc_of_mem _ ht, c1CurveVal_sub, ContinuousMap.coe_sub, Pi.sub_apply]
        rw [abs_mul]
        have hpos_lip : |posPart (g (c1CurveVal γ ⟨t, ht⟩)) -
              posPart (g (c1CurveVal γStar ⟨t, ht⟩))| ≤ MDg * ‖γ - γStar‖ :=
          (abs_posPart_sub_le _ _).trans ((mvt_diff_le (hg.of_le one_le_two)
            (fun y hy ↦ (hSeg_bound ⟨t, ht⟩ y hy).1)).trans
            (mul_le_mul_of_nonneg_left (hγVal_dist ⟨t, ht⟩) hMDg0))
        have hD2_bd : |fderiv ℝ (fderiv ℝ g) (c1CurveVal γ ⟨t, ht⟩)
              (c1CurveVal γ ⟨t, ht⟩ - c1CurveVal γStar ⟨t, ht⟩) (c1CurveVal φ ⟨t, ht⟩)| ≤
            MD2g * ‖γ - γStar‖ * ‖φ‖ :=
          (ContinuousLinearMap.le_opNorm₂ _ _ _).trans (mul_le_mul
            (mul_le_mul (hD2gγ_bd ⟨t, ht⟩) (hγVal_dist ⟨t, ht⟩) (norm_nonneg _) hMD2g0)
            (norm_c1CurveVal_le φ ⟨t, ht⟩) (norm_nonneg _) (by positivity))
        calc _ ≤ (MDg * ‖γ - γStar‖) * (MD2g * ‖γ - γStar‖ * ‖φ‖) :=
              mul_le_mul hpos_lip hD2_bd (abs_nonneg _) (by positivity)
          _ = (MDg * MD2g * ‖γ - γStar‖) * ‖γ - γStar‖ * ‖φ‖ := by ring
    have hCoeff : MDg * MD2g * ‖γ - γStar‖ * |T| ≤ ε / 4 := by
      have h1 : (MDg * MD2g + 1) ≠ 0 := by positivity
      have h2 : C_T ≠ 0 := hCT.ne'
      calc MDg * MD2g * ‖γ - γStar‖ * |T|
          ≤ MDg * MD2g * ‖γ - γStar‖ * C_T :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
        _ ≤ (MDg * MD2g + 1) * ‖γ - γStar‖ * C_T := by gcongr; linarith
        _ ≤ (MDg * MD2g + 1) * (ε / (4 * C_T * (MDg * MD2g + 1))) * C_T := by gcongr
        _ = ε / 4 := by field_simp
    calc _ ≤ (MDg * MD2g * ‖γ - γStar‖) * ‖γ - γStar‖ * ‖φ‖ * |T| := hInt
      _ = (MDg * MD2g * ‖γ - γStar‖ * |T|) * (‖γ - γStar‖ * ‖φ‖) := by ring
      _ ≤ (ε / 4) * ‖γ - γStar‖ * ‖φ‖ := by
          rw [mul_assoc (ε / 4)]
          exact mul_le_mul_of_nonneg_right hCoeff (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [hIntEq]
  have hTri1 := abs_add_le
    ((∫ t in (0 : ℝ)..T, P1 t) + (∫ t in (0 : ℝ)..T, P2 t) + (∫ t in (0 : ℝ)..T, P3 t))
    (∫ t in (0 : ℝ)..T, P4 t)
  have hTri2 := abs_add_le
    ((∫ t in (0 : ℝ)..T, P1 t) + (∫ t in (0 : ℝ)..T, P2 t))
    (∫ t in (0 : ℝ)..T, P3 t)
  have hTri3 := abs_add_le (∫ t in (0 : ℝ)..T, P1 t) (∫ t in (0 : ℝ)..T, P2 t)
  linarith [hP1_bound, hP2_bound, hP3_bound, hP4_bound]

/-- Semismooth Newton differentiability of the Euclidean obstacle first variation
`obstaclePenaltyDerivCLM` wrt `obstaclePenaltySecondDerivCLM` on `C1Curve T E` for arbitrary
`s : ℝ` and without any active-set measure hypothesis. -/
theorem isNewtonDifferentiableAt_obstaclePenaltyDerivCLM (T p : ℝ) {l : ℕ}
    (c : Fin l → E → ℝ) (hc : ∀ i, ContDiff ℝ 2 (c i)) (s : ℝ) (γStar : C1Curve T E) :
    IsNewtonDifferentiableAt (obstaclePenaltyDerivCLM T p c (fun i ↦ (hc i).of_le one_le_two))
      (obstaclePenaltySecondDerivCLM T p c hc s) γStar := by
  refine isNewtonDifferentiableAt_of_apply_bound fun ε hε ↦ ?_
  by_cases hp : p = 0
  · refine Eventually.of_forall fun γ φ ↦ ?_
    have hDiff : obstaclePenaltySecondDerivCLM T p c hc s γ (γ - γStar) φ -
        (obstaclePenaltyDerivCLM T p c (fun i ↦ (hc i).of_le one_le_two) γ φ -
          obstaclePenaltyDerivCLM T p c (fun i ↦ (hc i).of_le one_le_two) γStar φ) = 0 := by
      simp only [obstaclePenaltySecondDerivCLM_apply, obstaclePenaltyDerivCLM_apply, hp, zero_mul,
        add_zero]
      have hInt : ∀ u : C1Curve T E, IntervalIntegrable
          (fun t ↦ ⟪extUicc (c1CurveVel u) t, extUicc (c1CurveVel φ) t⟫_ℝ)
          MeasureTheory.volume 0 T := fun u ↦
        ((continuousOn_extUicc (c1CurveVel u)).inner
          (continuousOn_extUicc (c1CurveVel φ))).intervalIntegrable
      rw [← intervalIntegral.integral_sub (hInt γ) (hInt γStar),
        ← intervalIntegral.integral_sub (hInt (γ - γStar)) ((hInt γ).sub (hInt γStar)),
        intervalIntegral.integral_congr (g := fun _ ↦ 0) fun t _ ↦ by simp [inner_sub_left],
        intervalIntegral.integral_zero]
    rw [hDiff, abs_zero]
    positivity
  by_cases hl : l = 0
  · subst hl
    refine Eventually.of_forall fun γ φ ↦ ?_
    have hDiff : obstaclePenaltySecondDerivCLM T p c hc s γ (γ - γStar) φ -
        (obstaclePenaltyDerivCLM T p c (fun i ↦ (hc i).of_le one_le_two) γ φ -
          obstaclePenaltyDerivCLM T p c (fun i ↦ (hc i).of_le one_le_two) γStar φ) = 0 := by
      simp only [obstaclePenaltySecondDerivCLM_apply, obstaclePenaltyDerivCLM_apply,
        Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero]
      have hInt : ∀ u : C1Curve T E, IntervalIntegrable
          (fun t ↦ ⟪extUicc (c1CurveVel u) t, extUicc (c1CurveVel φ) t⟫_ℝ)
          MeasureTheory.volume 0 T := fun u ↦
        ((continuousOn_extUicc (c1CurveVel u)).inner
          (continuousOn_extUicc (c1CurveVel φ))).intervalIntegrable
      rw [← intervalIntegral.integral_sub (hInt γ) (hInt γStar),
        ← intervalIntegral.integral_sub (hInt (γ - γStar)) ((hInt γ).sub (hInt γStar)),
        intervalIntegral.integral_congr (g := fun _ ↦ 0) fun t _ ↦ by simp [inner_sub_left],
        intervalIntegral.integral_zero]
    rw [hDiff, abs_zero]
    positivity
  have hlpos : 0 < l := Nat.pos_of_ne_zero hl
  let εi : ℝ := ε / (|p| * (l : ℝ))
  have hεi : 0 < εi := by positivity
  have hEach : ∀ i : Fin l, ∀ᶠ γ in 𝓝 γStar, ∀ φ : C1Curve T E,
      |∫ t in (0 : ℝ)..T, (posPartNewtonDeriv s (c i (extUicc (c1CurveVal γ) t)) *
          fderiv ℝ (c i) (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal (γ - γStar)) t) *
          fderiv ℝ (c i) (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal φ) t) +
        posPart (c i (extUicc (c1CurveVal γ) t)) *
          fderiv ℝ (fderiv ℝ (c i)) (extUicc (c1CurveVal γ) t)
            (extUicc (c1CurveVal (γ - γStar)) t) (extUicc (c1CurveVal φ) t) -
        (posPart (c i (extUicc (c1CurveVal γ) t)) *
            fderiv ℝ (c i) (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal φ) t) -
          posPart (c i (extUicc (c1CurveVal γStar) t)) *
            fderiv ℝ (c i) (extUicc (c1CurveVal γStar) t) (extUicc (c1CurveVal φ) t)))| ≤
        εi * ‖γ - γStar‖ * ‖φ‖ := fun i ↦
    single_obstacle_semismooth_bound T s (c i) (hc i) γStar εi hεi
  filter_upwards [Filter.eventually_all.mpr hEach] with γ hγ φ
  let Fi : Fin l → ℝ → ℝ := fun i t ↦
    posPartNewtonDeriv s (c i (extUicc (c1CurveVal γ) t)) *
      fderiv ℝ (c i) (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal (γ - γStar)) t) *
      fderiv ℝ (c i) (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal φ) t) +
    posPart (c i (extUicc (c1CurveVal γ) t)) *
      fderiv ℝ (fderiv ℝ (c i)) (extUicc (c1CurveVal γ) t)
        (extUicc (c1CurveVal (γ - γStar)) t) (extUicc (c1CurveVal φ) t) -
    (posPart (c i (extUicc (c1CurveVal γ) t)) *
        fderiv ℝ (c i) (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal φ) t) -
      posPart (c i (extUicc (c1CurveVal γStar) t)) *
        fderiv ℝ (c i) (extUicc (c1CurveVal γStar) t) (extUicc (c1CurveVal φ) t))
  have hFiInt : ∀ i : Fin l, IntervalIntegrable (Fi i) MeasureTheory.volume 0 T := fun i ↦ by
    have hA1 : IntervalIntegrable (fun t ↦ posPartNewtonDeriv s (c i (extUicc (c1CurveVal γ) t)) *
        (fderiv ℝ (c i) (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal (γ - γStar)) t) *
         fderiv ℝ (c i) (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal φ) t)))
        MeasureTheory.volume 0 T :=
      intervalIntegrable_posPartNewtonDeriv_mul (hc i).continuous γ
        (((((hc i).continuous_fderiv (by simp)).comp_continuousOn
          (continuousOn_extUicc (c1CurveVal γ))).clm_apply
          (continuousOn_extUicc (c1CurveVal (γ - γStar)))).mul
          ((((hc i).continuous_fderiv (by simp)).comp_continuousOn
            (continuousOn_extUicc (c1CurveVal γ))).clm_apply (continuousOn_extUicc (c1CurveVal φ))))
    have hDci : ContDiff ℝ 1 (fderiv ℝ (c i)) := (hc i).fderiv_right (m := 1) le_rfl
    have hA2 : ContinuousOn (fun t ↦ posPart (c i (extUicc (c1CurveVal γ) t)) *
        fderiv ℝ (fderiv ℝ (c i)) (extUicc (c1CurveVal γ) t)
          (extUicc (c1CurveVal (γ - γStar)) t) (extUicc (c1CurveVal φ) t)) (Set.uIcc 0 T) :=
      (((continuous_const.max continuous_id).comp (hc i).continuous).comp_continuousOn
        (continuousOn_extUicc (c1CurveVal γ))).mul
        ((((hDci.continuous_fderiv one_ne_zero).comp_continuousOn
          (continuousOn_extUicc (c1CurveVal γ))).clm_apply
          (continuousOn_extUicc (c1CurveVal (γ - γStar)))).clm_apply
          (continuousOn_extUicc (c1CurveVal φ)))
    have hB1 : ContinuousOn (fun t ↦ posPart (c i (extUicc (c1CurveVal γ) t)) *
        fderiv ℝ (c i) (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal φ) t)) (Set.uIcc 0 T) :=
      (((continuous_const.max continuous_id).comp (hc i).continuous).comp_continuousOn
        (continuousOn_extUicc (c1CurveVal γ))).mul
        ((((hc i).continuous_fderiv (by simp)).comp_continuousOn
          (continuousOn_extUicc (c1CurveVal γ))).clm_apply (continuousOn_extUicc (c1CurveVal φ)))
    have hB2 : ContinuousOn (fun t ↦ posPart (c i (extUicc (c1CurveVal γStar) t)) *
        fderiv ℝ (c i) (extUicc (c1CurveVal γStar) t) (extUicc (c1CurveVal φ) t))
        (Set.uIcc 0 T) :=
      (((continuous_const.max continuous_id).comp (hc i).continuous).comp_continuousOn
        (continuousOn_extUicc (c1CurveVal γStar))).mul
        ((((hc i).continuous_fderiv (by simp)).comp_continuousOn
          (continuousOn_extUicc (c1CurveVal γStar))).clm_apply
          (continuousOn_extUicc (c1CurveVal φ)))
    simpa only [Fi, mul_assoc, Pi.sub_apply] using (hA1.add hA2.intervalIntegrable).sub
      (hB1.sub hB2).intervalIntegrable
  have hDiffEq : obstaclePenaltySecondDerivCLM T p c hc s γ (γ - γStar) φ -
      (obstaclePenaltyDerivCLM T p c (fun i ↦ (hc i).of_le one_le_two) γ φ -
        obstaclePenaltyDerivCLM T p c (fun i ↦ (hc i).of_le one_le_two) γStar φ) =
      p * ∑ i : Fin l, ∫ t in (0 : ℝ)..T, Fi i t := by
    simp only [obstaclePenaltySecondDerivCLM_apply, obstaclePenaltyDerivCLM_apply]
    rw [← intervalIntegral.integral_sub
      (intervalIntegrable_obstaclePenaltyDeriv p c (fun i ↦ (hc i).of_le one_le_two) γ φ)
      (intervalIntegrable_obstaclePenaltyDeriv p c (fun i ↦ (hc i).of_le one_le_two) γStar φ),
      ← intervalIntegral.integral_sub
      (intervalIntegrable_obstaclePenaltySecondDeriv p s c hc γ (γ - γStar) φ)
      ((intervalIntegrable_obstaclePenaltyDeriv p c (fun i ↦ (hc i).of_le one_le_two) γ φ).sub
        (intervalIntegrable_obstaclePenaltyDeriv p c (fun i ↦ (hc i).of_le one_le_two) γStar φ)),
      ← intervalIntegral.integral_finsetSum (fun i _ ↦ hFiInt i),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [Fi]
    simp only [c1CurveVel_sub, extUicc_sub, inner_sub_left, mul_sub, mul_add, Finset.mul_sum,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  rw [hDiffEq, abs_mul]
  calc |p| * |∑ i : Fin l, ∫ t in (0 : ℝ)..T, Fi i t|
      ≤ |p| * ∑ i : Fin l, |∫ t in (0 : ℝ)..T, Fi i t| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg p)
    _ ≤ |p| * ∑ _i : Fin l, (εi * ‖γ - γStar‖ * ‖φ‖) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hγ i φ) (abs_nonneg p)
    _ = ε * ‖γ - γStar‖ * ‖φ‖ := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, εi]
        have hp0 : |p| ≠ 0 := abs_ne_zero.mpr hp
        have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl
        field_simp

/-- Semismooth Newton differentiability of the covariantly back-transported obstacle first
variation `obstacleTransportedDerivCLM` wrt `obstacleCovariantSecondDerivCLM` on
`TangentC1Curve T P γStar` for arbitrary `s : ℝ` and without any active-set measure hypothesis. -/
theorem isNewtonDifferentiableAt_obstacleTransportedDerivCLM (T p : ℝ) {l : ℕ}
    (c : Fin l → E → ℝ) (hc : ∀ i, ContDiff ℝ 2 (c i))
    (P : E → E →L[ℝ] E) (hP : ContDiff ℝ 2 P) (s : ℝ) (γStar : C1Curve T E) :
    IsNewtonDifferentiableAt
      (obstacleTransportedDerivCLM T p c (fun i ↦ (hc i).of_le one_le_two) P
        (hP.of_le one_le_two) γStar)
      (obstacleCovariantSecondDerivCLM T p c hc P hP s γStar) γStar := by
  have hEuc := isNewtonDifferentiableAt_obstaclePenaltyDerivCLM T p c hc s γStar
  rw [isNewtonDifferentiableAt_iff_isLittleO, Asymptotics.isLittleO_iff] at hEuc
  refine isNewtonDifferentiableAt_of_apply_bound fun ε hε ↦ ?_
  by_cases hT : T = 0
  · refine Eventually.of_forall fun γ φ ↦ ?_
    subst hT
    have h0 : obstacleCovariantSecondDerivCLM 0 p c hc P hP s γStar γ (γ - γStar) φ -
        (obstacleTransportedDerivCLM 0 p c (fun i ↦ (hc i).of_le one_le_two) P
          (hP.of_le one_le_two) γStar γ φ -
        obstacleTransportedDerivCLM 0 p c (fun i ↦ (hc i).of_le one_le_two) P
          (hP.of_le one_le_two) γStar γStar φ) = 0 := by
      simp only [obstacleCovariantSecondDerivCLM_apply, obstacleTransportedDerivCLM_apply,
        obstaclePenaltySecondDerivCLM_apply, intervalIntegral.integral_same, add_zero, sub_self]
    rw [h0, abs_zero]
    positivity
  have hDP : ContDiff ℝ 1 (fderiv ℝ P) := hP.fderiv_right (m := 1) le_rfl
  let C_T : ℝ := max |T| 1
  have hCT : 0 < C_T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hcSumBd : ∃ δc > 0, ∃ Mc : ℝ, 0 ≤ Mc ∧
      ∀ γ : C1Curve T E, ‖γ - γStar‖ < δc → ∀ t ∈ Set.uIcc (0 : ℝ) T,
        |p| * ∑ i : Fin l, |posPart (c i (extUicc (c1CurveVal γ) t))| *
          ‖fderiv ℝ (c i) (extUicc (c1CurveVal γ) t)‖ ≤ Mc := by
    have hEach : ∀ i : Fin l, ∃ δi > 0, ∃ Mi ≥ 0, ∀ t : Set.uIcc (0 : ℝ) T, ∀ v : E,
        ‖v‖ < δi → |posPart (c i (c1CurveVal γStar t + v))| *
          ‖fderiv ℝ (c i) (c1CurveVal γStar t + v)‖ ≤ Mi := fun i ↦ by
      obtain ⟨da, hda, A, hA0, hA⟩ := exists_uniform_bound_near_c1Curve (fun x ↦ posPart (c i x))
        ((continuous_const.max continuous_id).comp (hc i).continuous) γStar
      obtain ⟨db, hdb, B, hB0, hB⟩ := exists_uniform_bound_near_c1Curve (fderiv ℝ (c i))
        ((hc i).continuous_fderiv (by simp)) γStar
      exact ⟨min da db, lt_min hda hdb, A * B, mul_nonneg hA0 hB0, fun t v hv ↦ by
        simpa only [Real.norm_eq_abs] using mul_le_mul
          (hA t v (lt_of_lt_of_le hv (min_le_left _ _)))
          (hB t v (lt_of_lt_of_le hv (min_le_right _ _)))
          (norm_nonneg _) hA0⟩
    choose δi hδi Mi hMi0 hMi using hEach
    by_cases hl0 : l = 0
    · subst hl0
      exact ⟨1, one_pos, 0, le_rfl, fun _ _ _ _ ↦ by simp⟩
    · have hne : (Finset.univ : Finset (Fin l)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hl0⟩, Finset.mem_univ _⟩
      refine ⟨(Finset.univ : Finset (Fin l)).inf' hne δi,
        (Finset.lt_inf'_iff hne).mpr (fun i _ ↦ hδi i),
        |p| * ∑ i : Fin l, Mi i, mul_nonneg (abs_nonneg p) (Finset.sum_nonneg fun i _ ↦ hMi0 i),
        fun γ hγ t ht ↦ ?_⟩
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (abs_nonneg p)
      have hv : ‖c1CurveVal γ ⟨t, ht⟩ - c1CurveVal γStar ⟨t, ht⟩‖ < δi i := by
        have h1 : ‖c1CurveVal γ ⟨t, ht⟩ - c1CurveVal γStar ⟨t, ht⟩‖ ≤ ‖γ - γStar‖ := by
          simpa only [c1CurveVal_sub, ContinuousMap.coe_sub, Pi.sub_apply] using
            norm_c1CurveVal_le (γ - γStar) ⟨t, ht⟩
        exact h1.trans_lt (hγ.trans_le (Finset.inf'_le δi (Finset.mem_univ i)))
      simpa only [extUicc_of_mem _ ht, add_sub_cancel] using hMi i ⟨t, ht⟩ _ hv
  obtain ⟨δc, hδc, Mc, hMc0, hMc⟩ := hcSumBd
  let ηP : ℝ := ε / (16 * C_T * (‖γStar‖ + 1 + Mc + 1))
  have hηP : 0 < ηP := by positivity
  obtain ⟨δP, hδP, hmodP⟩ :=
    exists_uniform_modulus_on_c1Curve (fderiv ℝ P) (hP.continuous_fderiv (by simp)) γStar hηP
  let ηD2P : ℝ := ε / (8 * C_T * (‖γStar‖ + 1) * (‖γStar‖ + 1) + 1)
  have hηD2P : 0 < ηD2P := by positivity
  obtain ⟨δD2P, hδD2P, hmodD2P⟩ :=
    exists_uniform_modulus_on_c1Curve (fderiv ℝ (fderiv ℝ P))
      (hDP.continuous_fderiv one_ne_zero) γStar hηD2P
  obtain ⟨δ2P, hδ2P, MD2P, hMD2P0, hMD2P⟩ :=
    exists_uniform_bound_near_c1Curve (fderiv ℝ (fderiv ℝ P))
      (hDP.continuous_fderiv one_ne_zero) γStar
  have hQuad_bound : ∀ᶠ γ : C1Curve T E in 𝓝 γStar,
      ‖obstaclePenaltySecondDerivCLM T p c hc s γ (γ - γStar) -
        (obstaclePenaltyDerivCLM T p c (fun i ↦ (hc i).of_le one_le_two) γ -
          obstaclePenaltyDerivCLM T p c (fun i ↦ (hc i).of_le one_le_two) γStar)‖ ≤
        (ε / 2) * ‖γ - γStar‖ := @hEuc (ε / 2) (by positivity)
  let δ_main : ℝ := min (min δc (min δP δD2P))
    (min δ2P (min 1 (ε / (8 * C_T * (‖γStar‖ + 1) * (MD2P + 1)))))
  have hδ_main : 0 < δ_main := by positivity
  filter_upwards [hQuad_bound, Metric.ball_mem_nhds γStar hδ_main] with γ hEucγ hγ_ball φ
  rw [Metric.mem_ball, dist_eq_norm] at hγ_ball
  have hγ_δc : ‖γ - γStar‖ < δc := hγ_ball.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hγ_δP : ‖γ - γStar‖ < δP :=
    hγ_ball.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hγ_δD2P : ‖γ - γStar‖ < δD2P :=
    hγ_ball.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hγ_δ2P : ‖γ - γStar‖ < δ2P := hγ_ball.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hγ_one : ‖γ - γStar‖ < 1 :=
    hγ_ball.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hγ_quad : ‖γ - γStar‖ < ε / (8 * C_T * (‖γStar‖ + 1) * (MD2P + 1)) :=
    hγ_ball.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hEucApply : |obstaclePenaltySecondDerivCLM T p c hc s γ (γ - γStar) φ.1 -
      (obstaclePenaltyDerivCLM T p c (fun i ↦ (hc i).of_le one_le_two) γ φ.1 -
        obstaclePenaltyDerivCLM T p c (fun i ↦ (hc i).of_le one_le_two) γStar φ.1)| ≤
      (ε / 2) * ‖γ - γStar‖ * ‖φ‖ := by
    have h1 : ‖(obstaclePenaltySecondDerivCLM T p c hc s γ (γ - γStar) -
          (obstaclePenaltyDerivCLM T p c (fun i ↦ (hc i).of_le one_le_two) γ -
            obstaclePenaltyDerivCLM T p c (fun i ↦ (hc i).of_le one_le_two) γStar)) φ.1‖ ≤
        ‖obstaclePenaltySecondDerivCLM T p c hc s γ (γ - γStar) -
          (obstaclePenaltyDerivCLM T p c (fun i ↦ (hc i).of_le one_le_two) γ -
            obstaclePenaltyDerivCLM T p c (fun i ↦ (hc i).of_le one_le_two) γStar)‖ *
          ‖φ.1‖ := ContinuousLinearMap.le_opNorm _ _
    have hφnorm : ‖φ.1‖ = ‖φ‖ := rfl
    calc _ ≤ ‖obstaclePenaltySecondDerivCLM T p c hc s γ (γ - γStar) -
            (obstaclePenaltyDerivCLM T p c (fun i ↦ (hc i).of_le one_le_two) γ -
              obstaclePenaltyDerivCLM T p c (fun i ↦ (hc i).of_le one_le_two) γStar)‖ *
            ‖φ‖ := by simpa only [sub_apply, Real.norm_eq_abs, hφnorm] using h1
      _ ≤ ((ε / 2) * ‖γ - γStar‖) * ‖φ‖ := mul_le_mul_of_nonneg_right hEucγ (norm_nonneg _)
      _ = (ε / 2) * ‖γ - γStar‖ * ‖φ‖ := by ring
  let δγ : C1Curve T E := γ - γStar
  have hConnDiff : obstacleCovariantSecondDerivCLM T p c hc P hP s γStar γ δγ φ -
      (obstacleTransportedDerivCLM T p c (fun i ↦ (hc i).of_le one_le_two) P
        (hP.of_le one_le_two) γStar γ φ -
        obstacleTransportedDerivCLM T p c (fun i ↦ (hc i).of_le one_le_two) P
          (hP.of_le one_le_two) γStar γStar φ) =
      (obstaclePenaltySecondDerivCLM T p c hc s γ δγ φ.1 -
        (obstaclePenaltyDerivCLM T p c (fun i ↦ (hc i).of_le one_le_two) γ φ.1 -
          obstaclePenaltyDerivCLM T p c (fun i ↦ (hc i).of_le one_le_two) γStar φ.1)) +
      (∫ t in (0 : ℝ)..T, (⟪extUicc (c1CurveVel γ) t,
          (fderiv ℝ (fderiv ℝ P) (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal δγ) t) -
            (fderiv ℝ P (extUicc (c1CurveVal γ) t) - fderiv ℝ P (extUicc (c1CurveVal γStar) t)))
              (extUicc (c1CurveVel γStar) t) (extUicc (c1CurveVal φ.1) t) +
          fderiv ℝ (fderiv ℝ P) (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal δγ) t)
            (extUicc (c1CurveVel δγ) t) (extUicc (c1CurveVal φ.1) t) +
          (fderiv ℝ P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal δγ) t) -
            (P (extUicc (c1CurveVal γ) t) - P (extUicc (c1CurveVal γStar) t)))
              (extUicc (c1CurveVel φ.1) t)⟫_ℝ +
        p * ∑ i : Fin l, posPart (c i (extUicc (c1CurveVal γ) t)) *
          fderiv ℝ (c i) (extUicc (c1CurveVal γ) t)
            ((fderiv ℝ P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal δγ) t) -
              (P (extUicc (c1CurveVal γ) t) - P (extUicc (c1CurveVal γStar) t)))
                (extUicc (c1CurveVal φ.1) t)))) := by
    rw [obstacleTransportedDerivCLM_self, obstacleCovariantSecondDerivCLM_apply,
      obstacleTransportedDerivCLM_apply]
    have hI1 := intervalIntegrable_covariantConn p c (fun i ↦ (hc i).of_le one_le_two) P hP
      γ δγ φ.1
    have hI2 := intervalIntegrable_transportedDeriv p c (fun i ↦ (hc i).of_le one_le_two) P
      (hP.of_le one_le_two) γ φ.1
    have hI3 := intervalIntegrable_obstaclePenaltyDeriv p c (fun i ↦ (hc i).of_le one_le_two)
      γ φ.1
    let Iconn : ℝ := ∫ t in (0 : ℝ)..T, (⟪extUicc (c1CurveVel γ) t,
        fderiv ℝ (fderiv ℝ P) (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVel γ) t)
          (extUicc (c1CurveVal δγ) t) (extUicc (c1CurveVal φ.1) t) +
        fderiv ℝ P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVel δγ) t)
          (extUicc (c1CurveVal φ.1) t) +
        fderiv ℝ P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal δγ) t)
          (extUicc (c1CurveVel φ.1) t)⟫_ℝ +
      p * ∑ i : Fin l, posPart (c i (extUicc (c1CurveVal γ) t)) *
        fderiv ℝ (c i) (extUicc (c1CurveVal γ) t)
          (fderiv ℝ P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal δγ) t)
            (extUicc (c1CurveVal φ.1) t)))
    let Itrans : ℝ := ∫ t in (0 : ℝ)..T, (⟪extUicc (c1CurveVel γ) t,
        fderiv ℝ P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVel γ) t)
          (extUicc (c1CurveVal φ.1) t) +
        P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVel φ.1) t)⟫_ℝ +
      p * ∑ i : Fin l, posPart (c i (extUicc (c1CurveVal γ) t)) *
        fderiv ℝ (c i) (extUicc (c1CurveVal γ) t)
          (P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal φ.1) t)))
    let Ieuc : ℝ := obstaclePenaltyDerivCLM T p c (fun i ↦ (hc i).of_le one_le_two) γ φ.1
    have hAb : (obstaclePenaltySecondDerivCLM T p c hc s γ δγ φ.1 + Iconn) -
        (Itrans - obstaclePenaltyDerivCLM T p c (fun i ↦ (hc i).of_le one_le_two) γStar φ.1) =
        (obstaclePenaltySecondDerivCLM T p c hc s γ δγ φ.1 -
          (Ieuc - obstaclePenaltyDerivCLM T p c (fun i ↦ (hc i).of_le one_le_two) γStar φ.1)) +
        (Iconn - (Itrans - Ieuc)) := by
      abel
    rw [hAb]
    congr 1
    dsimp only [Iconn, Itrans, Ieuc]
    rw [obstaclePenaltyDerivCLM_apply, ← intervalIntegral.integral_sub hI2 hI3,
      ← intervalIntegral.integral_sub hI1 (hI2.sub hI3)]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    obtain ⟨hTanVel, hTanVal⟩ := tangentC1Curve_deriv_eq hT P (hP.of_le one_le_two) γStar φ ht
    have hSplitVel : extUicc (c1CurveVel γ) t =
        extUicc (c1CurveVel γStar) t + extUicc (c1CurveVel δγ) t := by
      simp only [δγ, c1CurveVel_sub, extUicc_sub]; abel
    have hSymm : fderiv ℝ (fderiv ℝ P) (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVel γ) t)
          (extUicc (c1CurveVal δγ) t) =
        fderiv ℝ (fderiv ℝ P) (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal δγ) t)
          (extUicc (c1CurveVel γ) t) :=
      fderiv2_comm P hP _ _ _
    have hInnerPt : (⟪extUicc (c1CurveVel γ) t,
          fderiv ℝ (fderiv ℝ P) (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVel γ) t)
            (extUicc (c1CurveVal δγ) t) (extUicc (c1CurveVal φ.1) t) +
          fderiv ℝ P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVel δγ) t)
            (extUicc (c1CurveVal φ.1) t) +
          fderiv ℝ P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal δγ) t)
            (extUicc (c1CurveVel φ.1) t)⟫_ℝ) -
        (⟪extUicc (c1CurveVel γ) t,
          fderiv ℝ P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVel γ) t)
            (extUicc (c1CurveVal φ.1) t) +
          P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVel φ.1) t)⟫_ℝ -
          ⟪extUicc (c1CurveVel γ) t, extUicc (c1CurveVel φ.1) t⟫_ℝ) =
        ⟪extUicc (c1CurveVel γ) t,
          (fderiv ℝ (fderiv ℝ P) (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal δγ) t) -
            (fderiv ℝ P (extUicc (c1CurveVal γ) t) - fderiv ℝ P (extUicc (c1CurveVal γStar) t)))
              (extUicc (c1CurveVel γStar) t) (extUicc (c1CurveVal φ.1) t) +
          fderiv ℝ (fderiv ℝ P) (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal δγ) t)
            (extUicc (c1CurveVel δγ) t) (extUicc (c1CurveVal φ.1) t) +
          (fderiv ℝ P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal δγ) t) -
            (P (extUicc (c1CurveVal γ) t) - P (extUicc (c1CurveVal γStar) t)))
              (extUicc (c1CurveVel φ.1) t)⟫_ℝ := by
      rw [← inner_sub_right, ← inner_sub_right]
      congr 1
      have h1 : fderiv ℝ (fderiv ℝ P) (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVel γ) t)
            (extUicc (c1CurveVal δγ) t) (extUicc (c1CurveVal φ.1) t) =
          fderiv ℝ (fderiv ℝ P) (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal δγ) t)
            (extUicc (c1CurveVel γStar) t) (extUicc (c1CurveVal φ.1) t) +
          fderiv ℝ (fderiv ℝ P) (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal δγ) t)
            (extUicc (c1CurveVel δγ) t) (extUicc (c1CurveVal φ.1) t) := by
        rw [hSymm, hSplitVel, map_add, add_apply]
      have h2 : fderiv ℝ P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVel γ) t)
            (extUicc (c1CurveVal φ.1) t) =
          fderiv ℝ P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVel γStar) t)
            (extUicc (c1CurveVal φ.1) t) +
          fderiv ℝ P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVel δγ) t)
            (extUicc (c1CurveVal φ.1) t) := by
        rw [hSplitVel, map_add, add_apply]
      rw [h1, h2]
      conv_lhs => rhs; rhs; rw [← hTanVel]
      simp only [sub_apply]
      abel
    have hPenPt : (p * ∑ i : Fin l, posPart (c i (extUicc (c1CurveVal γ) t)) *
          fderiv ℝ (c i) (extUicc (c1CurveVal γ) t)
            (fderiv ℝ P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal δγ) t)
              (extUicc (c1CurveVal φ.1) t))) -
        (p * ∑ i : Fin l, posPart (c i (extUicc (c1CurveVal γ) t)) *
          fderiv ℝ (c i) (extUicc (c1CurveVal γ) t)
            (P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal φ.1) t)) -
          p * ∑ i : Fin l, posPart (c i (extUicc (c1CurveVal γ) t)) *
            fderiv ℝ (c i) (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal φ.1) t)) =
        p * ∑ i : Fin l, posPart (c i (extUicc (c1CurveVal γ) t)) *
          fderiv ℝ (c i) (extUicc (c1CurveVal γ) t)
            ((fderiv ℝ P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal δγ) t) -
              (P (extUicc (c1CurveVal γ) t) - P (extUicc (c1CurveVal γStar) t)))
                (extUicc (c1CurveVal φ.1) t)) := by
      rw [← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_sub, ← mul_sub]
      congr 1
      rw [← map_sub, ← map_sub]
      congr 1
      simp only [sub_apply, hTanVal]
    linarith [hInnerPt, hPenPt]
  have hConnBound : |∫ t in (0 : ℝ)..T, (⟪extUicc (c1CurveVel γ) t,
        (fderiv ℝ (fderiv ℝ P) (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal δγ) t) -
          (fderiv ℝ P (extUicc (c1CurveVal γ) t) - fderiv ℝ P (extUicc (c1CurveVal γStar) t)))
            (extUicc (c1CurveVel γStar) t) (extUicc (c1CurveVal φ.1) t) +
        fderiv ℝ (fderiv ℝ P) (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal δγ) t)
          (extUicc (c1CurveVel δγ) t) (extUicc (c1CurveVal φ.1) t) +
        (fderiv ℝ P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal δγ) t) -
          (P (extUicc (c1CurveVal γ) t) - P (extUicc (c1CurveVal γStar) t)))
            (extUicc (c1CurveVel φ.1) t)⟫_ℝ +
      p * ∑ i : Fin l, posPart (c i (extUicc (c1CurveVal γ) t)) *
        fderiv ℝ (c i) (extUicc (c1CurveVal γ) t)
          ((fderiv ℝ P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal δγ) t) -
            (P (extUicc (c1CurveVal γ) t) - P (extUicc (c1CurveVal γStar) t)))
              (extUicc (c1CurveVal φ.1) t)))| ≤ (ε / 2) * ‖γ - γStar‖ * ‖φ‖ := by
    let C_conn : ℝ := (‖γStar‖ + 1) * (2 * ηD2P * ‖γStar‖ + MD2P * ‖γ - γStar‖ + 2 * ηP) +
      Mc * (2 * ηP)
    have hC0 : 0 ≤ C_conn := by positivity
    have hInt : |∫ t in (0 : ℝ)..T, (⟪extUicc (c1CurveVel γ) t,
          (fderiv ℝ (fderiv ℝ P) (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal δγ) t) -
            (fderiv ℝ P (extUicc (c1CurveVal γ) t) - fderiv ℝ P (extUicc (c1CurveVal γStar) t)))
              (extUicc (c1CurveVel γStar) t) (extUicc (c1CurveVal φ.1) t) +
          fderiv ℝ (fderiv ℝ P) (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal δγ) t)
            (extUicc (c1CurveVel δγ) t) (extUicc (c1CurveVal φ.1) t) +
          (fderiv ℝ P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal δγ) t) -
            (P (extUicc (c1CurveVal γ) t) - P (extUicc (c1CurveVal γStar) t)))
              (extUicc (c1CurveVel φ.1) t)⟫_ℝ +
        p * ∑ i : Fin l, posPart (c i (extUicc (c1CurveVal γ) t)) *
          fderiv ℝ (c i) (extUicc (c1CurveVal γ) t)
            ((fderiv ℝ P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal δγ) t) -
              (P (extUicc (c1CurveVal γ) t) - P (extUicc (c1CurveVal γStar) t)))
                (extUicc (c1CurveVal φ.1) t)))| ≤
        C_conn * ‖γ - γStar‖ * ‖φ‖ * |T| :=
      norm_integral_le_of_nonneg_bound (by positivity) fun t ht ↦ by
      have hγVal_dist : ‖c1CurveVal γ ⟨t, ht⟩ - c1CurveVal γStar ⟨t, ht⟩‖ ≤ ‖γ - γStar‖ := by
        simpa only [c1CurveVal_sub, ContinuousMap.coe_sub, Pi.sub_apply] using
          norm_c1CurveVal_le (γ - γStar) ⟨t, ht⟩
      have hModP : ‖P (c1CurveVal γ ⟨t, ht⟩) - P (c1CurveVal γStar ⟨t, ht⟩) -
          fderiv ℝ P (c1CurveVal γ ⟨t, ht⟩)
            (c1CurveVal γ ⟨t, ht⟩ - c1CurveVal γStar ⟨t, ht⟩)‖ ≤ (2 * ηP) * ‖γ - γStar‖ := by
        refine (mvt_fderiv_rem_le (hP.of_le one_le_two) fun y hy ↦ ?_).trans
          (mul_le_mul_of_nonneg_left hγVal_dist (by positivity))
        have hySub := norm_sub_le_of_mem_segment hy
        have h1 := hmodP ⟨t, ht⟩ (y - c1CurveVal γStar ⟨t, ht⟩)
          (hySub.trans_lt (hγVal_dist.trans_lt hγ_δP))
        have h2 := hmodP ⟨t, ht⟩ (c1CurveVal γ ⟨t, ht⟩ - c1CurveVal γStar ⟨t, ht⟩)
          (hγVal_dist.trans_lt hγ_δP)
        simp only [add_sub_cancel] at h1 h2
        calc _ = ‖(fderiv ℝ P y - fderiv ℝ P (c1CurveVal γStar ⟨t, ht⟩)) -
                (fderiv ℝ P (c1CurveVal γ ⟨t, ht⟩) - fderiv ℝ P (c1CurveVal γStar ⟨t, ht⟩))‖ := by
              congr 1; abel
          _ ≤ ‖fderiv ℝ P y - fderiv ℝ P (c1CurveVal γStar ⟨t, ht⟩)‖ +
                ‖fderiv ℝ P (c1CurveVal γ ⟨t, ht⟩) - fderiv ℝ P (c1CurveVal γStar ⟨t, ht⟩)‖ :=
              norm_sub_le _ _
          _ ≤ ηP + ηP := add_le_add h1.le h2.le
          _ = 2 * ηP := (two_mul ηP).symm
      have hModD2P : ‖fderiv ℝ P (c1CurveVal γ ⟨t, ht⟩) - fderiv ℝ P (c1CurveVal γStar ⟨t, ht⟩) -
          fderiv ℝ (fderiv ℝ P) (c1CurveVal γ ⟨t, ht⟩)
            (c1CurveVal γ ⟨t, ht⟩ - c1CurveVal γStar ⟨t, ht⟩)‖ ≤
          (2 * ηD2P) * ‖γ - γStar‖ := by
        refine (mvt_fderiv_rem_le hDP fun y hy ↦ ?_).trans
          (mul_le_mul_of_nonneg_left hγVal_dist (by positivity))
        have hySub := norm_sub_le_of_mem_segment hy
        have h1 := hmodD2P ⟨t, ht⟩ (y - c1CurveVal γStar ⟨t, ht⟩)
          (hySub.trans_lt (hγVal_dist.trans_lt hγ_δD2P))
        have h2 := hmodD2P ⟨t, ht⟩ (c1CurveVal γ ⟨t, ht⟩ - c1CurveVal γStar ⟨t, ht⟩)
          (hγVal_dist.trans_lt hγ_δD2P)
        simp only [add_sub_cancel] at h1 h2
        calc _ = ‖(fderiv ℝ (fderiv ℝ P) y - fderiv ℝ (fderiv ℝ P) (c1CurveVal γStar ⟨t, ht⟩)) -
                (fderiv ℝ (fderiv ℝ P) (c1CurveVal γ ⟨t, ht⟩) -
                  fderiv ℝ (fderiv ℝ P) (c1CurveVal γStar ⟨t, ht⟩))‖ := by
              congr 1; abel
          _ ≤ ‖fderiv ℝ (fderiv ℝ P) y - fderiv ℝ (fderiv ℝ P) (c1CurveVal γStar ⟨t, ht⟩)‖ +
                ‖fderiv ℝ (fderiv ℝ P) (c1CurveVal γ ⟨t, ht⟩) -
                  fderiv ℝ (fderiv ℝ P) (c1CurveVal γStar ⟨t, ht⟩)‖ := norm_sub_le _ _
          _ ≤ ηD2P + ηD2P := add_le_add h1.le h2.le
          _ = 2 * ηD2P := (two_mul ηD2P).symm
      have hD2P_bd : ‖fderiv ℝ (fderiv ℝ P) (extUicc (c1CurveVal γ) t)‖ ≤ MD2P := by
        simpa [extUicc_of_mem _ ht, add_sub_cancel] using
          hMD2P ⟨t, ht⟩ _ (hγVal_dist.trans_lt hγ_δ2P)
      have hγVel : ‖extUicc (c1CurveVel γ) t‖ ≤ ‖γStar‖ + 1 := by
        have hle := norm_extUicc_vel_le γ ht
        have htri : ‖γ‖ ≤ ‖γStar‖ + ‖γ - γStar‖ := by
          simpa [add_sub_cancel] using norm_add_le γStar (γ - γStar)
        exact hle.trans (htri.trans (add_le_add le_rfl hγ_one.le))
      have hδv := norm_extUicc_val_le δγ ht
      have hδd := norm_extUicc_vel_le δγ ht
      have hγSd := norm_extUicc_vel_le γStar ht
      have hφv : ‖extUicc (c1CurveVal φ.1) t‖ ≤ ‖φ‖ := norm_extUicc_val_le φ.1 ht
      have hφd : ‖extUicc (c1CurveVel φ.1) t‖ ≤ ‖φ‖ := norm_extUicc_vel_le φ.1 ht
      have hRemP : ‖fderiv ℝ P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal δγ) t) -
          (P (extUicc (c1CurveVal γ) t) - P (extUicc (c1CurveVal γStar) t))‖ ≤
          (2 * ηP) * ‖γ - γStar‖ := by
        rw [norm_sub_rev]
        simpa only [δγ, c1CurveVal_sub, ContinuousMap.coe_sub, Pi.sub_apply,
          extUicc_of_mem _ ht] using hModP
      have hRemDP : ‖fderiv ℝ (fderiv ℝ P) (extUicc (c1CurveVal γ) t)
            (extUicc (c1CurveVal δγ) t) -
          (fderiv ℝ P (extUicc (c1CurveVal γ) t) - fderiv ℝ P (extUicc (c1CurveVal γStar) t))‖ ≤
          (2 * ηD2P) * ‖γ - γStar‖ := by
        rw [norm_sub_rev]
        simpa only [δγ, c1CurveVal_sub, ContinuousMap.coe_sub, Pi.sub_apply,
          extUicc_of_mem _ ht] using hModD2P
      have hT1 : ‖(fderiv ℝ (fderiv ℝ P) (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal δγ) t) -
            (fderiv ℝ P (extUicc (c1CurveVal γ) t) - fderiv ℝ P (extUicc (c1CurveVal γStar) t)))
              (extUicc (c1CurveVel γStar) t) (extUicc (c1CurveVal φ.1) t)‖ ≤
          2 * ηD2P * ‖γStar‖ * ‖γ - γStar‖ * ‖φ‖ :=
        ((ContinuousLinearMap.le_opNorm₂ _ _ _).trans (mul_le_mul (mul_le_mul hRemDP hγSd
          (norm_nonneg _) (by positivity)) hφv (norm_nonneg _) (by positivity))).trans_eq
          (by ring)
      have hT2 : ‖fderiv ℝ (fderiv ℝ P) (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal δγ) t)
            (extUicc (c1CurveVel δγ) t) (extUicc (c1CurveVal φ.1) t)‖ ≤
          MD2P * ‖γ - γStar‖ * ‖γ - γStar‖ * ‖φ‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ((ContinuousLinearMap.le_opNorm₂
          _ _ _).trans (mul_le_mul (mul_le_mul hD2P_bd hδv (norm_nonneg _) hMD2P0) hδd
          (norm_nonneg _) (by positivity))) hφv (norm_nonneg _) (by positivity))
      have hT3 : ‖(fderiv ℝ P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal δγ) t) -
            (P (extUicc (c1CurveVal γ) t) - P (extUicc (c1CurveVal γStar) t)))
              (extUicc (c1CurveVel φ.1) t)‖ ≤ (2 * ηP) * ‖γ - γStar‖ * ‖φ‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hRemP hφd (norm_nonneg _)
          (by positivity))
      have hInn : |⟪extUicc (c1CurveVel γ) t,
            (fderiv ℝ (fderiv ℝ P) (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal δγ) t) -
              (fderiv ℝ P (extUicc (c1CurveVal γ) t) - fderiv ℝ P (extUicc (c1CurveVal γStar) t)))
                (extUicc (c1CurveVel γStar) t) (extUicc (c1CurveVal φ.1) t) +
            fderiv ℝ (fderiv ℝ P) (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal δγ) t)
              (extUicc (c1CurveVel δγ) t) (extUicc (c1CurveVal φ.1) t) +
            (fderiv ℝ P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal δγ) t) -
              (P (extUicc (c1CurveVal γ) t) - P (extUicc (c1CurveVal γStar) t)))
                (extUicc (c1CurveVel φ.1) t)⟫_ℝ| ≤
          (‖γStar‖ + 1) * (2 * ηD2P * ‖γStar‖ + MD2P * ‖γ - γStar‖ + 2 * ηP) *
            ‖γ - γStar‖ * ‖φ‖ := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        have hsum := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add hT1 hT2)) hT3)
        calc _ ≤ (‖γStar‖ + 1) * (2 * ηD2P * ‖γStar‖ * ‖γ - γStar‖ * ‖φ‖ +
                MD2P * ‖γ - γStar‖ * ‖γ - γStar‖ * ‖φ‖ + 2 * ηP * ‖γ - γStar‖ * ‖φ‖) :=
              mul_le_mul hγVel hsum (norm_nonneg _) (by positivity)
          _ = _ := by ring
      have hPen : |p * ∑ i : Fin l, posPart (c i (extUicc (c1CurveVal γ) t)) *
            fderiv ℝ (c i) (extUicc (c1CurveVal γ) t)
              ((fderiv ℝ P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal δγ) t) -
                (P (extUicc (c1CurveVal γ) t) - P (extUicc (c1CurveVal γStar) t)))
                  (extUicc (c1CurveVal φ.1) t))| ≤
          Mc * (2 * ηP) * ‖γ - γStar‖ * ‖φ‖ := by
        rw [abs_mul]
        have hSum : ∑ i : Fin l, |posPart (c i (extUicc (c1CurveVal γ) t)) *
              fderiv ℝ (c i) (extUicc (c1CurveVal γ) t)
                ((fderiv ℝ P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal δγ) t) -
                  (P (extUicc (c1CurveVal γ) t) - P (extUicc (c1CurveVal γStar) t)))
                    (extUicc (c1CurveVal φ.1) t))| ≤
            (∑ i : Fin l, |posPart (c i (extUicc (c1CurveVal γ) t))| *
              ‖fderiv ℝ (c i) (extUicc (c1CurveVal γ) t)‖) * (2 * ηP * ‖γ - γStar‖ * ‖φ‖) := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul]
          have hArg : ‖(fderiv ℝ P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal δγ) t) -
                (P (extUicc (c1CurveVal γ) t) - P (extUicc (c1CurveVal γStar) t)))
                  (extUicc (c1CurveVal φ.1) t)‖ ≤ 2 * ηP * ‖γ - γStar‖ * ‖φ‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hRemP hφv (norm_nonneg _)
              (by positivity))
          have hci : |fderiv ℝ (c i) (extUicc (c1CurveVal γ) t)
                ((fderiv ℝ P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal δγ) t) -
                  (P (extUicc (c1CurveVal γ) t) - P (extUicc (c1CurveVal γStar) t)))
                    (extUicc (c1CurveVal φ.1) t))| ≤
              ‖fderiv ℝ (c i) (extUicc (c1CurveVal γ) t)‖ * (2 * ηP * ‖γ - γStar‖ * ‖φ‖) := by
            simpa only [Real.norm_eq_abs] using (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_left hArg
                (norm_nonneg (fderiv ℝ (c i) (extUicc (c1CurveVal γ) t))))
          calc _ ≤ |posPart (c i (extUicc (c1CurveVal γ) t))| *
                (‖fderiv ℝ (c i) (extUicc (c1CurveVal γ) t)‖ * (2 * ηP * ‖γ - γStar‖ * ‖φ‖)) :=
                mul_le_mul_of_nonneg_left hci (abs_nonneg _)
            _ = (|posPart (c i (extUicc (c1CurveVal γ) t))| *
                  ‖fderiv ℝ (c i) (extUicc (c1CurveVal γ) t)‖) *
                  (2 * ηP * ‖γ - γStar‖ * ‖φ‖) := by ring
        calc _ ≤ |p| * ∑ i : Fin l, |posPart (c i (extUicc (c1CurveVal γ) t)) * _| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg p)
          _ ≤ |p| * ((∑ i : Fin l, |posPart (c i (extUicc (c1CurveVal γ) t))| *
                  ‖fderiv ℝ (c i) (extUicc (c1CurveVal γ) t)‖) *
                (2 * ηP * ‖γ - γStar‖ * ‖φ‖)) :=
              mul_le_mul_of_nonneg_left hSum (abs_nonneg p)
          _ = (|p| * ∑ i : Fin l, |posPart (c i (extUicc (c1CurveVal γ) t))| *
                  ‖fderiv ℝ (c i) (extUicc (c1CurveVal γ) t)‖) *
                (2 * ηP * ‖γ - γStar‖ * ‖φ‖) := by ring
          _ ≤ Mc * (2 * ηP * ‖γ - γStar‖ * ‖φ‖) :=
              mul_le_mul_of_nonneg_right (hMc γ hγ_δc t ht) (by positivity)
          _ = Mc * (2 * ηP) * ‖γ - γStar‖ * ‖φ‖ := by ring
      exact (abs_add_le _ _).trans ((add_le_add hInn hPen).trans_eq (by simp only [C_conn]; ring))
    have hCoeff : C_conn * |T| ≤ ε / 2 := by
      have h1 : (‖γStar‖ + 1) * (2 * ηD2P * ‖γStar‖) * |T| ≤ ε / 4 := by
        have hDen : 0 < 8 * C_T * (‖γStar‖ + 1) * (‖γStar‖ + 1) + 1 := by positivity
        calc (‖γStar‖ + 1) * (2 * ηD2P * ‖γStar‖) * |T|
            ≤ (‖γStar‖ + 1) * (2 * ηD2P * (‖γStar‖ + 1)) * C_T := by
              gcongr
              · linarith
              · exact le_max_left _ _
          _ = ηD2P * (2 * C_T * (‖γStar‖ + 1) * (‖γStar‖ + 1)) := by ring
          _ ≤ ηD2P * ((8 * C_T * (‖γStar‖ + 1) * (‖γStar‖ + 1) + 1) / 4) := by
              gcongr; nlinarith [hCT]
          _ = ε / 4 := by simp only [ηD2P]; field_simp
      have h2 : (‖γStar‖ + 1) * (MD2P * ‖γ - γStar‖) * |T| ≤ ε / 8 := by
        have hDen : 0 < MD2P + 1 := by positivity
        calc (‖γStar‖ + 1) * (MD2P * ‖γ - γStar‖) * |T|
            ≤ (‖γStar‖ + 1) * ((MD2P + 1) * ‖γ - γStar‖) * C_T := by
              gcongr
              · linarith
              · exact le_max_left _ _
          _ ≤ (‖γStar‖ + 1) * ((MD2P + 1) * (ε / (8 * C_T * (‖γStar‖ + 1) * (MD2P + 1)))) *
                C_T := by gcongr
          _ = ε / 8 := by
              have hC0' : C_T ≠ 0 := hCT.ne'
              have hG0 : ‖γStar‖ + 1 ≠ 0 := by positivity
              have hM0 : MD2P + 1 ≠ 0 := by positivity
              field_simp
      have h3 : ((‖γStar‖ + 1) * (2 * ηP) + Mc * (2 * ηP)) * |T| ≤ ε / 8 := by
        have hDen : 0 < 16 * C_T * (‖γStar‖ + 1 + Mc + 1) := by positivity
        calc ((‖γStar‖ + 1) * (2 * ηP) + Mc * (2 * ηP)) * |T|
            ≤ ((‖γStar‖ + 1) * (2 * ηP) + Mc * (2 * ηP)) * C_T :=
              mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
          _ = ηP * (2 * C_T * (‖γStar‖ + 1 + Mc)) := by ring
          _ ≤ ηP * ((16 * C_T * (‖γStar‖ + 1 + Mc + 1)) / 8) := by
              gcongr; nlinarith [hCT]
          _ = ε / 8 := by simp only [ηP]; field_simp
      calc C_conn * |T|
          = (‖γStar‖ + 1) * (2 * ηD2P * ‖γStar‖) * |T| +
              (‖γStar‖ + 1) * (MD2P * ‖γ - γStar‖) * |T| +
              ((‖γStar‖ + 1) * (2 * ηP) + Mc * (2 * ηP)) * |T| := by
            simp only [C_conn]; ring
        _ ≤ ε / 4 + ε / 8 + ε / 8 := add_le_add (add_le_add h1 h2) h3
        _ = ε / 2 := by ring
    calc _ ≤ C_conn * ‖γ - γStar‖ * ‖φ‖ * |T| := hInt
      _ = (C_conn * |T|) * (‖γ - γStar‖ * ‖φ‖) := by ring
      _ ≤ (ε / 2) * (‖γ - γStar‖ * ‖φ‖) :=
          mul_le_mul_of_nonneg_right hCoeff (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = (ε / 2) * ‖γ - γStar‖ * ‖φ‖ := by ring
  rw [hConnDiff]
  calc |(_ + _)| ≤ |_| + |_| := abs_add_le _ _
    _ ≤ (ε / 2) * ‖γ - γStar‖ * ‖φ‖ + (ε / 2) * ‖γ - γStar‖ * ‖φ‖ := add_le_add hEucApply hConnBound
    _ = ε * ‖γ - γStar‖ * ‖φ‖ := by ring

end ObstacleSemismoothCLM

section NorthPoleCapSemismooth

/-- Covariant semismooth Newton differentiability for the north-pole spherical cap obstacle
problem (`northPoleCapConstraint hRef`, `sphereOrthProj`) on `TangentC1Curve` for every `s : ℝ`
without active-set measure restrictions. -/
theorem isNewtonDifferentiableAt_northPoleCap_transported (T p hRef s : ℝ)
    (γStar : C1Curve T (EuclideanSpace ℝ (Fin 3))) :
    IsNewtonDifferentiableAt
      (obstacleTransportedDerivCLM T p (fun _ : Fin 1 ↦ northPoleCapConstraint hRef)
        (fun _ ↦ ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).contDiff.sub contDiff_const).add
          contDiff_const)
        sphereOrthProj (contDiff_sphereOrthProj.of_le one_le_two) γStar)
      (obstacleCovariantSecondDerivCLM T p (fun _ : Fin 1 ↦ northPoleCapConstraint hRef)
        (fun _ ↦ ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).contDiff.sub contDiff_const).add
          contDiff_const)
        sphereOrthProj contDiff_sphereOrthProj s γStar) γStar :=
  isNewtonDifferentiableAt_obstacleTransportedDerivCLM T p
    (fun _ : Fin 1 ↦ northPoleCapConstraint hRef)
    (fun _ ↦ ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).contDiff.sub contDiff_const).add
      contDiff_const)
    sphereOrthProj contDiff_sphereOrthProj s γStar

/-- Smooth meridian arc on `S² ⊂ ℝ³` crossing the north-pole spherical cap boundary `c = 0`:
feasible at endpoints `t = 0, 1` (`c < 0`) and penetrating the cap at `t = 1 / 2` (`c > 0`). -/
noncomputable def capCrossingCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.sin (Real.pi * (t - 1 / 2)), 0, Real.cos (Real.pi * (t - 1 / 2))]

theorem capCrossingCurve_mem_sphere (t : ℝ) :
    capCrossingCurve t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [capCrossingCurve, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero]
  exact Real.sin_sq_add_cos_sq _

theorem contDiff_capCrossingCurve {n : WithTop ℕ∞} : ContDiff ℝ n capCrossingCurve := by
  have hVec : ContDiff ℝ n (fun t : ℝ ↦ ![Real.sin (Real.pi * (t - 1 / 2)), 0,
      Real.cos (Real.pi * (t - 1 / 2))]) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact Real.contDiff_sin.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
    · exact contDiff_const
    · exact Real.contDiff_cos.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  exact (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp hVec

theorem capCrossingCurve_zero :
    northPoleCapConstraint (1 / 5 : ℝ) (capCrossingCurve 0) = -4 / 5 := by
  simp only [northPoleCapConstraint_def, capCrossingCurve, Matrix.cons_val]
  have hcos : Real.cos (Real.pi * ((0 : ℝ) - 1 / 2)) = 0 := by
    rw [show Real.pi * ((0 : ℝ) - 1 / 2) = -(Real.pi / 2) by ring, Real.cos_neg,
      Real.cos_pi_div_two]
  rw [hcos]; norm_num

theorem capCrossingCurve_one :
    northPoleCapConstraint (1 / 5 : ℝ) (capCrossingCurve 1) = -4 / 5 := by
  simp only [northPoleCapConstraint_def, capCrossingCurve, Matrix.cons_val]
  have hcos : Real.cos (Real.pi * ((1 : ℝ) - 1 / 2)) = 0 := by
    rw [show Real.pi * ((1 : ℝ) - 1 / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  rw [hcos]; norm_num

theorem capCrossingCurve_half :
    northPoleCapConstraint (1 / 5 : ℝ) (capCrossingCurve (1 / 2)) = 1 / 5 := by
  simp only [northPoleCapConstraint_def, capCrossingCurve, Matrix.cons_val]
  have hcos : Real.cos (Real.pi * ((1 / 2 : ℝ) - 1 / 2)) = 1 := by
    rw [show Real.pi * ((1 / 2 : ℝ) - 1 / 2) = 0 by ring, Real.cos_zero]
  rw [hcos]; norm_num

/-- `capCrossingCurve` attains the obstacle boundary `c = 0` on `[0, 1]`. -/
theorem capCrossingCurve_contact :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, northPoleCapConstraint (1 / 5 : ℝ) (capCrossingCurve t) = 0 := by
  have hcont : ContinuousOn (fun t : ℝ ↦ northPoleCapConstraint (1 / 5 : ℝ) (capCrossingCurve t))
      (Set.Icc 0 (1 / 2)) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous.comp
      (contDiff_capCrossingCurve (n := 0)).continuous).sub continuous_const |>.add
      continuous_const).continuousOn
  have hmem : (0 : ℝ) ∈ Set.Icc (northPoleCapConstraint (1 / 5 : ℝ) (capCrossingCurve 0))
      (northPoleCapConstraint (1 / 5 : ℝ) (capCrossingCurve (1 / 2))) := by
    rw [capCrossingCurve_zero, capCrossingCurve_half]; norm_num
  obtain ⟨t, ht, hEq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) hcont hmem
  exact ⟨t, ⟨ht.1, ht.2.trans (by norm_num)⟩, hEq⟩

/-- The transported north-pole cap operator is `IsNewtonDifferentiableAt` at `capCrossingCurve`
for every `s : ℝ`, even though `capCrossingCurve` crosses `c = 0` transversely. -/
theorem isNewtonDifferentiableAt_northPoleCap_capCrossing (p s : ℝ) :
    let γStar := c1CurveOfContDiff 1 capCrossingCurve contDiff_capCrossingCurve
    IsNewtonDifferentiableAt
      (obstacleTransportedDerivCLM 1 p (fun _ : Fin 1 ↦ northPoleCapConstraint (1 / 5 : ℝ))
        (fun _ ↦ ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).contDiff.sub contDiff_const).add
          contDiff_const)
        sphereOrthProj (contDiff_sphereOrthProj.of_le one_le_two) γStar)
      (obstacleCovariantSecondDerivCLM 1 p (fun _ : Fin 1 ↦ northPoleCapConstraint (1 / 5 : ℝ))
        (fun _ ↦ ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).contDiff.sub contDiff_const).add
          contDiff_const)
        sphereOrthProj contDiff_sphereOrthProj s γStar) γStar :=
  isNewtonDifferentiableAt_northPoleCap_transported 1 p (1 / 5 : ℝ) s
    (c1CurveOfContDiff 1 capCrossingCurve contDiff_capCrossingCurve)

end NorthPoleCapSemismooth

end Papers.arxiv_2507_13836
