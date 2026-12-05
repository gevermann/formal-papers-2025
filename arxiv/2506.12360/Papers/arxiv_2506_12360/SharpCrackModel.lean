module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria P. Fernando, S. M. Mallikarjunaiah,
   "$\xi$-Based adaptive phase field model for quasi-static anti-plane fracture",
   arXiv:2506.12360v1, https://arxiv.org/abs/2506.12360. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12360.AntiPlaneKinematics
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import TauCeti.Analysis.BoundedVariation.LebesgueDecomposition
public import TauCeti.Analysis.BoundedVariation.Space
public import TauCeti.Analysis.BoundedVariation.WeakDerivative
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.BoundedVariation.Hyperplane
import TauCeti.MeasureTheory.Measure.Subtype

/-!
# Planar `BV`/`SBV` Jump Sets, Approximate-Gradient Griffith Energy, and Francfort–Marigo Evolution

This module formalizes under standard Lean axioms the free-discontinuity `BV`/`SBV` and
Francfort–Marigo sharp-crack variational model for quasi-static anti-plane brittle fracture on
planar Euclidean domains (`arXiv:2506.12360v1`):

1. **Bounded variation, metric-ball approximate limits, and planar `SBV` jump sets**:
   distributional characterization of $\mathrm{BV}(\Omega)$ via `TauCeti.MemBV` and
   `TauCeti.totalVariationOn`, metric-ball approximate limits `HasPlanarApproxLimitAt` and their
   uniqueness, approximate jump sets `approxJumpSet`, special functions of bounded variation
   `MemPlanarSBV` with vanishing Cantor variation outside `approxJumpSet`, Lebesgue-null invariance
   (`hasPlanarApproxLimitAt_congr_ae`, `approxJumpSet_congr_ae`, `memPlanarSBV_congr_ae`), and
   explicit jump-set calculation and `SBV` membership for `planarHalfSpaceJump` on
   `unitSquareOpens`.
2. **Griffith sharp-crack energies via the `BV` absolutely-continuous derivative density**:
   `griffithBulkEnergy` integrating $W(\nabla u)$ with respect to the $\mathrm{BV}$
   absolutely-continuous / approximate derivative density `TauCeti.acDerivativeDensity` over
   $\Omega \setminus S(u)$, Lebesgue-null invariance `griffithBulkEnergy_congr_ae`, agreement with
   weak and classical $C^1$ gradients (`acDerivativeDensity_ae_eq_of_hasWeakFDerivOn`,
   `griffithBulkEnergy_eq_setLIntegral_of_hasWeakFDerivOn`,
   `griffithBulkEnergy_eq_setLIntegral_of_contDiffOn`), `antiPlaneBulkEnergy`,
   `normalizedAntiPlaneBulkEnergy`, `griffithSurfaceEnergy`, and `griffithTotalEnergy`.
3. **One-sided interior boundary traces and discrete-time Francfort–Marigo evolution**:
   `HasInteriorPlanarApproxLimitAt` coupling $u\rvert_\Omega$ to boundary data $g$ on
   $\Gamma_D \subseteq \overline{\Omega}$ with positive finite relative-ball denominators,
   uniqueness `HasInteriorPlanarApproxLimitAt.unique`, Lebesgue-null invariance, continuity trace
   agreement, `admissibleAntiPlaneClass`, `francfortMarigoCrackUpdate`, `IsFrancfortMarigoStep`,
   and multi-step crack irreversibility `francfortMarigo_crack_monotone`, verified on intact
   constant fields, $\mathcal{L}^2$-null perturbations of linear shear, and Mode-III top-boundary
   jump displacements (`unitSquareTopBoundary`,
   `planarHalfSpaceJump_mem_admissibleAntiPlaneClass_unitSquareTopBoundary`,
   `ae_const_notMem_admissibleAntiPlaneClass_unitSquareTopBoundary`).

## Main declarations

* `Papers.«arxiv-2506.12360».memBV_volume_planar_iff_distributional_sup_lt_top`,
  `HasPlanarApproxLimitAt`, `approxJumpSet`, `approxJumpSet_congr_ae`, `MemPlanarSBV`,
  `memPlanarSBV_congr_ae`.
* `Papers.«arxiv-2506.12360».griffithBulkEnergy`, `griffithBulkEnergy_congr_ae`,
  `acDerivativeDensity_ae_eq_of_hasWeakFDerivOn`,
  `griffithBulkEnergy_eq_setLIntegral_of_hasWeakFDerivOn`,
  `griffithBulkEnergy_eq_setLIntegral_of_contDiffOn`, `antiPlaneBulkEnergy`,
  `normalizedAntiPlaneBulkEnergy`, `griffithSurfaceEnergy`, `griffithTotalEnergy`.
* `Papers.«arxiv-2506.12360».HasInteriorPlanarApproxLimitAt`, `admissibleAntiPlaneClass`,
  `francfortMarigoCrackUpdate`, `IsFrancfortMarigoStep`, `francfortMarigo_crack_monotone`.
* `Papers.«arxiv-2506.12360».unitSquareOpens`, `unitSquareTopBoundary`, `planarHalfSpaceJump`,
  `midlineCrackSet`, `approxJumpSet_unitSquareOpens_planarHalfSpaceJump`,
  `memPlanarSBV_unitSquareOpens_planarHalfSpaceJump`,
  `antiPlaneBulkEnergy_unitSquareOpens_linearShear_of_ae_eq`,
  `griffithTotalEnergy_planarHalfSpaceJump_midlineCrackSet`,
  `planarHalfSpaceJump_mem_admissibleAntiPlaneClass_unitSquareTopBoundary`,
  `ae_const_notMem_admissibleAntiPlaneClass_unitSquareTopBoundary`.

## Source correspondence

Corresponds to `Paper-1-draft.tex` (`arXiv:2506.12360v1`):
* Subsection 2.1 (lines 236–284, `Eqs. (7)–(12)`, `\label{eq:elastic_revised}`,
  `\label{eq:surene_revised}`, `\label{eq:totene_revised}`, `\label{eq:bc_revised}`):
  `memBV_volume_planar_iff_distributional_sup_lt_top`, `HasPlanarApproxLimitAt`, `approxJumpSet`,
  `MemPlanarSBV`, `griffithBulkEnergy`, `antiPlaneBulkEnergy`, `normalizedAntiPlaneBulkEnergy`,
  `griffithSurfaceEnergy`, `griffithTotalEnergy`, `HasInteriorPlanarApproxLimitAt`,
  `admissibleAntiPlaneClass`.
* Subsection 2.2 opening (lines 285–294, `Eqs. (13)–(14)`):
  `francfortMarigoCrackUpdate`, `IsFrancfortMarigoStep`, `francfortMarigoCrackUpdate_subset_right`,
  `francfortMarigo_crack_monotone`, `griffithTotalEnergy_francfortMarigoCrackUpdate`.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_12360

open Filter MeasureTheory Metric Set TopologicalSpace WithLp
open scoped ENNReal RealInnerProductSpace Topology Distributions

/-! ### Section 1: Bounded Variation, Approximate Limits, and Planar `SBV` Jump Sets -/

/-- Distributional characterization of planar bounded variation on an open domain
$\Omega \subseteq \mathbb{R}^2$: $u$ belongs to `TauCeti.MemBV volume Ω u` if and only if
$u \in L^1(\Omega)$ and the supremum of $\int_\Omega u\,\mathrm{div}\,\boldsymbol{\varphi}\,dx$
over smooth compactly supported fields $\boldsymbol{\varphi} \in \mathcal{D}(\Omega; \mathbb{R}^2)$
with $\|\boldsymbol{\varphi}\|_{L^\infty} \le 1$ is finite. -/
theorem memBV_volume_planar_iff_distributional_sup_lt_top
    (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    TauCeti.MemBV volume Ω u ↔
      IntegrableOn u Ω volume ∧
        (⨆ (φ : 𝓓(Ω, EuclideanSpace ℝ (Fin 2))) (_ : ∀ x, ‖φ x‖ ≤ 1),
          ENNReal.ofReal
            (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
              u x * TestFunction.divergenceCLM φ x ∂volume)) < ⊤ := by
  rw [TauCeti.memBV_iff, TauCeti.totalVariationOn_def]
  refine and_congr Iff.rfl (iff_of_eq (congrArg (· < ⊤) ?_))
  refine iSup_congr fun φ ↦ iSup_congr fun _ ↦ congrArg ENNReal.ofReal ?_
  rw [← integral_indicator Ω.isOpen.measurableSet]
  congr 1 with x
  by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  · simp [hx, mul_comm]
  · have hzero : TestFunction.divergenceCLM φ x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hts ↦
        hx ((TestFunction.divergenceCLM φ).tsupport_subset hts)
    simp [hx, hzero]

/-- Metric-ball approximate limit of a planar function $u : \mathbb{R}^2 \to \mathbb{R}$ at $x$:
for every threshold $\varepsilon > 0$, the relative Lebesgue measure in $\overline{B}(x, r)$ of
$\{z \in \overline{B}(x, r) : |u(z) - y| \ge \varepsilon\}$ tends to $0$ as $r \to 0^+$. -/
def HasPlanarApproxLimitAt (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (y : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Filter.Tendsto (fun r : ℝ ↦
    MeasureTheory.volume ({z ∈ Metric.closedBall x r | ε ≤ |u z - y|}) /
      MeasureTheory.volume (Metric.closedBall x r))
    (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)

theorem hasPlanarApproxLimitAt_def (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (y : ℝ) :
    HasPlanarApproxLimitAt u x y ↔
      ∀ ε : ℝ, 0 < ε → Filter.Tendsto (fun r : ℝ ↦
        MeasureTheory.volume ({z ∈ Metric.closedBall x r | ε ≤ |u z - y|}) /
          MeasureTheory.volume (Metric.closedBall x r))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by rfl

/-- Approximate discontinuity (jump) set $S(u) \subseteq \Omega$ of a planar field $u$ on an open
domain $\Omega \subseteq \mathbb{R}^2$, consisting of all points in $\Omega$ at which $u$ admits no
metric-ball approximate limit. -/
def approxJumpSet (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) | ¬ ∃ y : ℝ, HasPlanarApproxLimitAt u x y}

theorem approxJumpSet_def (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    approxJumpSet Ω u =
      {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) | ¬ ∃ y : ℝ, HasPlanarApproxLimitAt u x y} := by
  rfl

@[simp, grind =]
theorem mem_approxJumpSet_iff (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ approxJumpSet Ω u ↔
      x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧ ¬ ∃ y : ℝ, HasPlanarApproxLimitAt u x y := by rfl

theorem approxJumpSet_subset (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    approxJumpSet Ω u ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))) := fun _ hx ↦ hx.1

private lemma volume_closedBall_planar_ne_zero (x : EuclideanSpace ℝ (Fin 2)) {r : ℝ}
    (hr : 0 < r) : volume (Metric.closedBall x r) ≠ 0 := by
  rw [EuclideanSpace.volume_closedBall_fin_two]
  exact mul_ne_zero (pow_ne_zero 2 (ENNReal.ofReal_pos.mpr hr).ne')
    (ENNReal.ofReal_pos.mpr Real.pi_pos).ne'

private lemma volume_closedBall_planar_ne_top (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    volume (Metric.closedBall x r) ≠ ⊤ := by
  rw [EuclideanSpace.volume_closedBall_fin_two]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top

private lemma approx_limit_unique_of_pos_lt_top {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {B : ℝ → Set (EuclideanSpace ℝ (Fin 2))}
    (hpos : ∀ {r : ℝ}, 0 < r → volume (B r) ≠ 0)
    (htop : ∀ r : ℝ, volume (B r) ≠ ⊤)
    {y₁ y₂ : ℝ}
    (h₁ : ∀ ε : ℝ, 0 < ε → Tendsto (fun r : ℝ ↦ volume {z ∈ B r | ε ≤ |u z - y₁|} / volume (B r))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (h₂ : ∀ ε : ℝ, 0 < ε → Tendsto (fun r : ℝ ↦ volume {z ∈ B r | ε ≤ |u z - y₂|} / volume (B r))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) : y₁ = y₂ := by
  by_contra hne
  have hε : 0 < |y₁ - y₂| / 2 := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
  set ε := |y₁ - y₂| / 2
  have hsum : Tendsto (fun r : ℝ ↦
      volume {z ∈ B r | ε ≤ |u z - y₁|} / volume (B r) +
        volume {z ∈ B r | ε ≤ |u z - y₂|} / volume (B r))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by simpa using (h₁ ε hε).add (h₂ ε hε)
  have hev : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (1 : ℝ≥0∞) ≤
        volume {z ∈ B r | ε ≤ |u z - y₁|} / volume (B r) +
          volume {z ∈ B r | ε ≤ |u z - y₂|} / volume (B r) := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hcov : B r ⊆ {z ∈ B r | ε ≤ |u z - y₁|} ∪ {z ∈ B r | ε ≤ |u z - y₂|} := by
      intro z hz; by_contra hnot
      simp only [mem_union, mem_ofPred_eq, not_or, not_and, not_le] at hnot
      have hlt₁ := hnot.1 hz; have hlt₂ := hnot.2 hz
      have htri : |y₁ - y₂| ≤ |u z - y₁| + |u z - y₂| := by
        calc |y₁ - y₂| = |(y₁ - u z) + (u z - y₂)| := by ring_nf
          _ ≤ |y₁ - u z| + |u z - y₂| := abs_add_le _ _
          _ = |u z - y₁| + |u z - y₂| := by rw [abs_sub_comm]
      dsimp only [ε] at hlt₁ hlt₂; linarith
    have hmeas : volume (B r) ≤
        volume {z ∈ B r | ε ≤ |u z - y₁|} + volume {z ∈ B r | ε ≤ |u z - y₂|} :=
      (measure_mono hcov).trans (measure_union_le _ _)
    rw [← ENNReal.add_div, ← ENNReal.div_self (hpos hr) (htop r)]
    exact ENNReal.div_le_div_right hmeas _
  have hfalse : ∀ᶠ _ : ℝ in nhdsWithin 0 (Set.Ioi 0), False :=
    (hsum.eventually (Iio_mem_nhds zero_lt_one)).mp (hev.mono fun _ hge hlt ↦ hlt.not_ge hge)
  exact hfalse.exists.choose_spec

/-- Uniqueness of metric-ball approximate limits in $\mathbb{R}^2$. -/
theorem HasPlanarApproxLimitAt.unique {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {y₁ y₂ : ℝ}
    (h₁ : HasPlanarApproxLimitAt u x y₁) (h₂ : HasPlanarApproxLimitAt u x y₂) : y₁ = y₂ :=
  approx_limit_unique_of_pos_lt_top (fun hr ↦ volume_closedBall_planar_ne_zero x hr)
    (volume_closedBall_planar_ne_top x) h₁ h₂

/-- Any function continuous at $x \in \mathbb{R}^2$ has metric-ball approximate limit $u(x)$ at
$x$. -/
theorem hasPlanarApproxLimitAt_of_continuousAt {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : ContinuousAt u x) : HasPlanarApproxLimitAt u x (u x) := by
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hu ε hε
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [inter_mem_nhdsWithin (Set.Ioi (0 : ℝ)) (Iio_mem_nhds hδ)] with r ⟨_hr₀, hrδ⟩
  have hempty : {z ∈ Metric.closedBall x r | ε ≤ |u z - u x|} = ∅ := by
    ext z
    simp only [mem_ofPred_eq, mem_closedBall, mem_empty_iff_false, iff_false, not_and, not_le]
    intro hzx
    have hlt := hball (lt_of_le_of_lt hzx hrδ)
    rwa [Real.dist_eq] at hlt
  rw [hempty, measure_empty, ENNReal.zero_div]

/-- Every function continuous on an open planar domain $\Omega$ has empty approximate jump set on
$\Omega$. -/
theorem approxJumpSet_eq_empty_of_continuousOn {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContinuousOn u Ω) : approxJumpSet Ω u = ∅ := by
  ext x
  simp only [mem_approxJumpSet_iff, mem_empty_iff_false, iff_false, not_and, not_not]
  exact fun hx ↦
    ⟨u x, hasPlanarApproxLimitAt_of_continuousAt (hu.continuousAt (Ω.isOpen.mem_nhds hx))⟩

@[simp]
theorem approxJumpSet_const (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (c : ℝ) :
    approxJumpSet Ω (fun _ ↦ c) = ∅ :=
  approxJumpSet_eq_empty_of_continuousOn continuousOn_const

private lemma measure_eq_of_diff_null {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s t N : Set α} (hN : μ N = 0) (hst : ∀ z, (z ∈ s ↔ z ∈ t) ∨ z ∈ N) : μ s = μ t := by
  have hsub₁ : s ⊆ t ∪ N := fun z hz ↦ (hst z).elim (fun h ↦ Or.inl (h.mp hz)) Or.inr
  have hsub₂ : t ⊆ s ∪ N := fun z hz ↦ (hst z).elim (fun h ↦ Or.inl (h.mpr hz)) Or.inr
  exact le_antisymm
    ((measure_mono hsub₁).trans ((measure_union_le t N).trans_eq (by rw [hN, add_zero])))
    ((measure_mono hsub₂).trans ((measure_union_le s N).trans_eq (by rw [hN, add_zero])))

private lemma volume_diff_set_eq_zero {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {u₁ u₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : u₁ =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))] u₂) :
    volume {z ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) | u₁ z ≠ u₂ z} = 0 := by
  have h0 : (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) {z | u₁ z ≠ u₂ z} = 0 :=
    ae_iff.mp h
  rwa [Measure.restrict_apply' Ω.isOpen.measurableSet, Set.inter_comm] at h0

/-- At any interior point $x \in \Omega$, metric-ball approximate limits depend only on the
$\mathcal{L}^2$-a.e. equivalence class of $u$ on $\Omega$. -/
theorem hasPlanarApproxLimitAt_congr_ae {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {u₁ u₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : u₁ =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))] u₂)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) (y : ℝ) :
    HasPlanarApproxLimitAt u₁ x y ↔ HasPlanarApproxLimitAt u₂ x y := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp Ω.isOpen x hx
  have hN := volume_diff_set_eq_zero h
  refine forall₂_congr fun ε _ ↦ tendsto_congr' ?_
  filter_upwards [inter_mem_nhdsWithin (Set.Ioi (0 : ℝ)) (Iio_mem_nhds hδ)] with r ⟨_hr0, hrδ⟩
  have hcb : Metric.closedBall x r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
    (Metric.closedBall_subset_ball hrδ).trans hball
  congr 1
  refine measure_eq_of_diff_null hN fun z ↦ ?_
  by_cases hz : z ∈ Metric.closedBall x r
  · by_cases heq : u₁ z = u₂ z
    · exact Or.inl (and_congr_right fun _ ↦ by rw [heq])
    · exact Or.inr ⟨hcb hz, heq⟩
  · exact Or.inl ⟨fun h ↦ (hz h.1).elim, fun h ↦ (hz h.1).elim⟩

/-- The approximate jump set $S(u)$ on $\Omega$ is invariant under $\mathcal{L}^2$-null
modifications of $u$ inside $\Omega$. -/
theorem approxJumpSet_congr_ae {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {u₁ u₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : u₁ =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))] u₂) :
    approxJumpSet Ω u₁ = approxJumpSet Ω u₂ := by
  ext x
  simp only [mem_approxJumpSet_iff]
  exact and_congr_right fun hx ↦ not_congr (exists_congr fun y ↦
    hasPlanarApproxLimitAt_congr_ae h hx y)

/-- Membership in the space $\mathrm{SBV}(\Omega)$ of special functions of bounded variation on a
planar open set $\Omega$: $u$ belongs to $\mathrm{BV}(\Omega)$ (`TauCeti.MemBV volume Ω u`) and the
singular part of its variation measure $|Du|$ with respect to Lebesgue measure vanishes on
$\Omega \setminus S(u)$ (no Cantor part). -/
def MemPlanarSBV (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    Prop :=
  TauCeti.MemBV volume Ω u ∧
    (TauCeti.variationMeasure volume Ω u).singularPart
      (Measure.comap Subtype.val volume)
      {x : Ω | (x : EuclideanSpace ℝ (Fin 2)) ∉ approxJumpSet Ω u} = 0

theorem memPlanarSBV_def (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    MemPlanarSBV Ω u ↔
      TauCeti.MemBV volume Ω u ∧
        (TauCeti.variationMeasure volume Ω u).singularPart
          (Measure.comap Subtype.val volume)
          {x : Ω | (x : EuclideanSpace ℝ (Fin 2)) ∉ approxJumpSet Ω u} = 0 := by rfl

theorem MemPlanarSBV.memBV {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : MemPlanarSBV Ω u) : TauCeti.MemBV volume Ω u := hu.1

/-- Planar $\mathrm{SBV}(\Omega)$ membership is invariant under $\mathcal{L}^2$-null modifications
on $\Omega$. -/
theorem memPlanarSBV_congr_ae {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {u₁ u₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : u₁ =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))] u₂) :
    MemPlanarSBV Ω u₁ ↔ MemPlanarSBV Ω u₂ := by
  rw [memPlanarSBV_def, memPlanarSBV_def, TauCeti.memBV_iff, TauCeti.memBV_iff,
    integrableOn_congr_fun_ae h, TauCeti.totalVariationOn_congr_ae h,
    TauCeti.variationMeasure_congr_ae h, approxJumpSet_congr_ae h]

/-- Open unit square $(0, 1) \times (0, 1) \subseteq \mathbb{R}^2$ used as the canonical planar
reference configuration for sharp-crack benchmarks. -/
def unitSquareOpens : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{x | x 0 ∈ Set.Ioo 0 1 ∧ x 1 ∈ Set.Ioo 0 1},
    (isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj 1).continuous)⟩

theorem unitSquareOpens_def :
    (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2))) =
      {x | x 0 ∈ Set.Ioo 0 1 ∧ x 1 ∈ Set.Ioo 0 1} := by rfl

@[simp, grind =]
theorem mem_unitSquareOpens_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ unitSquareOpens ↔ x 0 ∈ Set.Ioo 0 1 ∧ x 1 ∈ Set.Ioo 0 1 := by rfl

theorem mem_unitSquareOpens_coe_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2))) ↔
      x 0 ∈ Set.Ioo 0 1 ∧ x 1 ∈ Set.Ioo 0 1 := by rfl

private lemma volume_unitSquareOpens_lt_top :
    volume (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2))) < ⊤ := by
  have hsub : (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.closedBall 0 2 := by
    intro x hx
    rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg x) (by norm_num),
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hx0 := hx.1; have hx1 := hx.2
    simp only [mem_Ioo] at hx0 hx1; nlinarith
  exact (measure_mono hsub).trans_lt (volume_closedBall_planar_ne_top 0 2).lt_top

/-- Anti-plane Mode-III piecewise constant jump displacement $u(x_1, x_2) = -c$ for $x_1 < \tfrac12$
and $u(x_1, x_2) = c$ for $x_1 \ge \tfrac12$. -/
def planarHalfSpaceJump (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if x 0 < 1 / 2 then -c else c

theorem planarHalfSpaceJump_def (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarHalfSpaceJump c x = if x 0 < 1 / 2 then -c else c := by rfl

theorem planarHalfSpaceJump_of_lt (c : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x 0 < 1 / 2) :
    planarHalfSpaceJump c x = -c := ite_eq_left hx

theorem planarHalfSpaceJump_of_ge (c : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : 1 / 2 ≤ x 0) :
    planarHalfSpaceJump c x = c := ite_eq_right (not_lt.mpr hx)

@[simp, grind =]
theorem planarHalfSpaceJump_zero : planarHalfSpaceJump 0 = fun _ ↦ 0 := by
  ext x; simp [planarHalfSpaceJump]

/-- Vertical midline crack segment $\Gamma_{\mathrm{mid}} = \{x \in \mathbb{R}^2 : x_1 = \tfrac12,
\, x_2 \in (0, 1)\}$ inside the open unit square. -/
def midlineCrackSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 = 1 / 2 ∧ x 1 ∈ Set.Ioo 0 1}

theorem midlineCrackSet_def :
    midlineCrackSet = {x : EuclideanSpace ℝ (Fin 2) | x 0 = 1 / 2 ∧ x 1 ∈ Set.Ioo 0 1} := by rfl

@[simp, grind =]
theorem mem_midlineCrackSet_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ midlineCrackSet ↔ x 0 = 1 / 2 ∧ x 1 ∈ Set.Ioo 0 1 := by rfl

private lemma continuousAt_planarHalfSpaceJump_of_ne (c : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x 0 ≠ 1 / 2) : ContinuousAt (planarHalfSpaceJump c) x := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have hev : planarHalfSpaceJump c =ᶠ[𝓝 x] fun _ ↦ -c := by
      filter_upwards [(isOpen_lt (EuclideanSpace.proj 0).continuous continuous_const).mem_nhds hlt]
        with z hz; exact planarHalfSpaceJump_of_lt c hz
    exact continuousAt_const.congr hev.symm
  · have hev : planarHalfSpaceJump c =ᶠ[𝓝 x] fun _ ↦ c := by
      filter_upwards [(isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous).mem_nhds hgt]
        with z hz; exact planarHalfSpaceJump_of_ge c hz.le
    exact continuousAt_const.congr hev.symm

/-- Exact approximate jump set of the Mode-III half-space jump displacement on the open unit
square when $c \ne 0$: $S(u) = \{x \in \mathbb{R}^2 : x_1 = \tfrac12 \wedge x_2 \in (0, 1)\}$. -/
theorem approxJumpSet_unitSquareOpens_planarHalfSpaceJump {c : ℝ} (hc : c ≠ 0) :
    approxJumpSet unitSquareOpens (planarHalfSpaceJump c) =
      {x | x 0 = 1 / 2 ∧ x 1 ∈ Set.Ioo 0 1} := by
  ext x
  simp only [mem_approxJumpSet_iff, mem_unitSquareOpens_coe_iff, mem_ofPred_eq]
  refine ⟨fun ⟨⟨_hx0, hx1⟩, hno⟩ ↦ ⟨?_, hx1⟩, fun ⟨hx0, hx1⟩ ↦ ⟨⟨?_, hx1⟩, ?_⟩⟩
  · by_contra hne
    exact hno ⟨planarHalfSpaceJump c x,
      hasPlanarApproxLimitAt_of_continuousAt (continuousAt_planarHalfSpaceJump_of_ne c hne)⟩
  · rw [hx0]; norm_num
  · rintro ⟨y, hy⟩
    have hlim := hy |c| (abs_pos.mpr hc)
    have hmax : |c| ≤ |-c - y| ∨ |c| ≤ |c - y| := by
      by_contra hnot; push Not at hnot
      have h2c : 2 * |c| ≤ |c - y| + |-c - y| := by
        calc 2 * |c| = |(c - y) - (-c - y)| := by
              rw [show (c - y) - (-c - y) = 2 * c by ring, abs_mul,
                abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ ≤ |c - y| + |-c - y| := abs_sub _ _
      linarith
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ 0
    have he₀_norm : ‖e₀‖ = 1 := OrthonormalBasis.norm_eq_one _ 0
    have he₀_zero : e₀ 0 = 1 := by simp [e₀]
    have hev : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
        (1 / 9 : ℝ≥0∞) ≤
          volume {z ∈ Metric.closedBall x r | |c| ≤ |planarHalfSpaceJump c z - y|} /
            volume (Metric.closedBall x r) := by
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      have hshift (s : ℝ) (hs : |s| = 1)
          (hval : ∀ z, |z 0 - (1 / 2 + s * (r / 2))| ≤ r / 3 →
            |c| ≤ |planarHalfSpaceJump c z - y|) :
          (1 / 9 : ℝ≥0∞) ≤
            volume {z ∈ Metric.closedBall x r | |c| ≤ |planarHalfSpaceJump c z - y|} /
              volume (Metric.closedBall x r) := by
        let w : EuclideanSpace ℝ (Fin 2) := x + (s * (r / 2)) • e₀
        have hsub : Metric.closedBall w (r / 3) ⊆
            {z ∈ Metric.closedBall x r | |c| ≤ |planarHalfSpaceJump c z - y|} := by
          intro z hz; rw [mem_closedBall, dist_eq_norm] at hz
          have hzx : z ∈ Metric.closedBall x r := by
            rw [mem_closedBall, dist_eq_norm, show z - x = (z - w) + (s * (r / 2)) • e₀ by
              simp only [w]; abel]
            have hsn : ‖(s * (r / 2)) • e₀‖ = r / 2 := by
              rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_mul, hs, one_mul,
                abs_of_pos (by positivity)]
            linarith [norm_add_le (z - w) ((s * (r / 2)) • e₀)]
          have hcoord : |z 0 - (1 / 2 + s * (r / 2))| ≤ r / 3 := by
            simpa [w, hx0, he₀_zero] using (PiLp.norm_apply_le (z - w) 0).trans hz
          exact ⟨hzx, hval z hcoord⟩
        have hratio :
            volume (Metric.closedBall w (r / 3)) / volume (Metric.closedBall x r) = 1 / 9 := by
          rw [EuclideanSpace.volume_closedBall_fin_two, EuclideanSpace.volume_closedBall_fin_two]
          have h19 : ENNReal.ofReal (r / 3) ^ 2 = (1 / 9 : ℝ≥0∞) * ENNReal.ofReal r ^ 2 := by
            rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow hr.le,
              show (r / 3) ^ 2 = (1 / 9 : ℝ) * r ^ 2 by ring, ENNReal.ofReal_mul (by norm_num)]
            congr 1
            rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat, one_div]
          rw [h19, mul_assoc, mul_div_assoc,
            ENNReal.div_self (EuclideanSpace.volume_closedBall_fin_two x r ▸
                volume_closedBall_planar_ne_zero x hr)
              (EuclideanSpace.volume_closedBall_fin_two x r ▸
                volume_closedBall_planar_ne_top x r), mul_one]
        exact hratio ▸ ENNReal.div_le_div_right (measure_mono hsub) _
      rcases hmax with hleft | hright
      · exact hshift (-1) (by norm_num) fun z hz ↦ by
          rwa [planarHalfSpaceJump_of_lt c (by linarith [(abs_le.mp hz).2])]
      · exact hshift 1 (by norm_num) fun z hz ↦ by
          rwa [planarHalfSpaceJump_of_ge c (by linarith [(abs_le.mp hz).1])]
    have hfalse : ∀ᶠ _ : ℝ in nhdsWithin 0 (Set.Ioi 0), False :=
      (hlim.eventually (Iio_mem_nhds (by simp : (0 : ℝ≥0∞) < 1 / 9))).mp
        (hev.mono fun _ hge hlt ↦ hlt.not_ge hge)
    exact hfalse.exists.choose_spec

/-- Sharpness of `hc : c ≠ 0`: at zero jump amplitude $c = 0$, the approximate jump set vanishes. -/
theorem approxJumpSet_unitSquareOpens_planarHalfSpaceJump_zero :
    approxJumpSet unitSquareOpens (planarHalfSpaceJump 0) = ∅ := by simp

private def midlineEmbed (t : ℝ) : EuclideanSpace ℝ (Fin 2) := toLp 2 ![1 / 2, t]

private lemma isometry_midlineEmbed : Isometry midlineEmbed := by
  refine Isometry.of_dist_eq fun s t ↦ ?_
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  have h0 : dist (midlineEmbed s 0) (midlineEmbed t 0) = 0 := dist_self (1 / 2 : ℝ)
  have h1 : dist (midlineEmbed s 1) (midlineEmbed t 1) = dist s t := rfl
  rw [h0, h1, sq, zero_mul, zero_add, Real.sqrt_sq dist_nonneg]

private lemma image_midlineEmbed_Ioo :
    midlineEmbed '' Set.Ioo (0 : ℝ) 1 =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 = 1 / 2 ∧ x 1 ∈ Set.Ioo 0 1} := by
  ext x
  simp only [mem_image, mem_Ioo, mem_ofPred_eq]
  refine ⟨?_, fun ⟨hx0, hx1⟩ ↦ ⟨x 1, hx1, ?_⟩⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨rfl, ht⟩
  · ext i; fin_cases i
    · exact hx0.symm
    · simp [midlineEmbed]

/-- Exact 1-dimensional Hausdorff measure of the vertical midline crack segment inside the unit
square: $\mathcal{H}^1(\Gamma_{\mathrm{mid}}) = 1$. -/
@[simp, grind =]
theorem hausdorffMeasure_midlineCrackSet :
    μH[1] midlineCrackSet = 1 := by
  rw [midlineCrackSet_def, ← image_midlineEmbed_Ioo,
    isometry_midlineEmbed.hausdorffMeasure_image (Or.inl zero_le_one),
    MeasureTheory.hausdorffMeasure_real, Real.volume_Ioo]
  norm_num

/-- Positivity of the 1-dimensional Hausdorff measure of the vertical midline crack segment. -/
theorem hausdorffMeasure_midlineCrackSet_pos :
    0 < μH[1] midlineCrackSet := by
  rw [hausdorffMeasure_midlineCrackSet]; exact zero_lt_one

private lemma variationMeasure_const_eq_zero (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (c₀ : ℝ) :
    TauCeti.variationMeasure volume Ω (fun _ ↦ c₀) = 0 := by
  by_cases h : LocallyIntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c₀) Ω volume ∧
      ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens (EuclideanSpace ℝ (Fin 2)),
        K ⊆ (U : Set (EuclideanSpace ℝ (Fin 2))) ∧
          TauCeti.totalVariationOn volume U (fun _ ↦ c₀) ≠ ∞
  · rw [← Measure.measure_univ_eq_zero, TauCeti.variationMeasure_univ h.1 h.2,
      TauCeti.totalVariationOn_const]
  · exact TauCeti.variationMeasure_eq_zero_of_not h

/-- Every constant displacement field on the open unit square belongs to `MemPlanarSBV`. -/
theorem memPlanarSBV_unitSquareOpens_const (c : ℝ) :
    MemPlanarSBV unitSquareOpens (fun _ ↦ c) := by
  refine ⟨TauCeti.memBV_iff.mpr ⟨integrableOn_const volume_unitSquareOpens_lt_top.ne, ?_⟩, ?_⟩
  · rw [TauCeti.totalVariationOn_const]; exact ENNReal.zero_lt_top
  · simp [variationMeasure_const_eq_zero]

/-- The Mode-III half-space jump displacement `planarHalfSpaceJump c` belongs to
$\mathrm{BV}(\Omega)$ on the open unit square for every $c \in \mathbb{R}$. -/
theorem memBV_unitSquareOpens_planarHalfSpaceJump (c : ℝ) :
    TauCeti.MemBV volume unitSquareOpens (planarHalfSpaceJump c) := by
  let ν : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ 0
  have hν : ‖ν‖ = 1 := OrthonormalBasis.norm_eq_one _ 0
  let H : Set (EuclideanSpace ℝ (Fin 2)) := {z | ⟪z, ν⟫ < 1 / 2}
  have hH_meas : MeasurableSet H := measurableSet_lt (by fun_prop) measurable_const
  have hH_ind_bv : TauCeti.MemBV volume unitSquareOpens (H.indicator 1) := by
    refine TauCeti.memBV_iff.mpr ⟨?_, ?_⟩
    · exact (integrableOn_const volume_unitSquareOpens_lt_top.ne).indicator hH_meas
    · let w : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • ν
      have hw : ⟪w, ν⟫ = 1 / 2 := by simp [w, real_inner_smul_left, hν]
      let Bw : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball w 4, Metric.isOpen_ball⟩
      have hsubw : unitSquareOpens ≤ Bw := by
        intro x hx
        change x 0 ∈ Set.Ioo 0 1 ∧ x 1 ∈ Set.Ioo 0 1 at hx
        change x ∈ Metric.ball w 4
        rw [mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) (by norm_num),
          EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        have hx0 := hx.1; have hx1 := hx.2
        have hw0 : w 0 = 1 / 2 := by simp [w, ν]
        have hw1 : w 1 = 0 := by simp [w, ν]
        simp only [PiLp.sub_apply, hw0, hw1, mem_Ioo] at hx0 hx1 ⊢; nlinarith
      have hH_eq : H = {z | ⟪z, ν⟫ < ⟪w, ν⟫} := by simp [H, hw]
      calc TauCeti.totalVariationOn volume unitSquareOpens (H.indicator 1)
          = TauCeti.perimeter volume unitSquareOpens H := TauCeti.perimeter_def.symm
        _ ≤ TauCeti.perimeter volume Bw H := TauCeti.perimeter_mono hsubw
        _ < ⊤ := by
          rw [hH_eq, TauCeti.perimeter_ball_setOf_inner_lt hν w (by norm_num : (0 : ℝ) < 4)]
          exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) measure_ball_lt_top
  have hform : planarHalfSpaceJump c = (fun _ ↦ c) - (2 * c) • H.indicator 1 := by
    ext x
    have hxν : ⟪x, ν⟫ = x 0 := EuclideanSpace.inner_basisFun_real (Fin 2) x 0
    by_cases hx : x 0 < 1 / 2
    · have hxH : x ∈ H := by simpa [H, hxν] using hx
      simp [planarHalfSpaceJump_of_lt c hx, hxH]; ring
    · have hxH : x ∉ H := by simpa [H, hxν] using hx
      simp [planarHalfSpaceJump_of_ge c (not_lt.mp hx), hxH]
  rw [hform]
  exact (memPlanarSBV_unitSquareOpens_const c).memBV.sub (hH_ind_bv.smul (2 * c))

private lemma variationMeasure_planarHalfSpaceJump_compl_jumpSet_eq_zero (c : ℝ) :
    TauCeti.variationMeasure volume unitSquareOpens (planarHalfSpaceJump c)
      {x : unitSquareOpens | (x : EuclideanSpace ℝ (Fin 2)) ∉
        approxJumpSet unitSquareOpens (planarHalfSpaceJump c)} = 0 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [variationMeasure_const_eq_zero]
  have hbv := memBV_unitSquareOpens_planarHalfSpaceJump c
  let UL : Opens (EuclideanSpace ℝ (Fin 2)) :=
    ⟨{x ∈ (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2))) | x 0 < 1 / 2},
      unitSquareOpens.isOpen.inter (isOpen_lt (EuclideanSpace.proj 0).continuous continuous_const)⟩
  let UR : Opens (EuclideanSpace ℝ (Fin 2)) :=
    ⟨{x ∈ (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2))) | 1 / 2 < x 0},
      unitSquareOpens.isOpen.inter (isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous)⟩
  have hUL_le : UL ≤ unitSquareOpens := fun _ hx ↦ hx.1
  have hUR_le : UR ≤ unitSquareOpens := fun _ hx ↦ hx.1
  have hUL_tv : TauCeti.totalVariationOn volume UL (planarHalfSpaceJump c) = 0 := by
    have hae : planarHalfSpaceJump c =ᵐ[volume.restrict UL] fun _ ↦ -c :=
      (ae_restrict_mem UL.isOpen.measurableSet).mono fun x hx ↦ planarHalfSpaceJump_of_lt c hx.2
    rw [TauCeti.totalVariationOn_congr_ae hae, TauCeti.totalVariationOn_const]
  have hUR_tv : TauCeti.totalVariationOn volume UR (planarHalfSpaceJump c) = 0 := by
    have hae : planarHalfSpaceJump c =ᵐ[volume.restrict UR] fun _ ↦ c :=
      (ae_restrict_mem UR.isOpen.measurableSet).mono fun x hx ↦ planarHalfSpaceJump_of_ge c hx.2.le
    rw [TauCeti.totalVariationOn_congr_ae hae, TauCeti.totalVariationOn_const]
  have hloc := hbv.integrableOn.locallyIntegrableOn
  have hfin : ∀ K, IsCompact K → K ⊆ unitSquareOpens →
      ∃ U : Opens (EuclideanSpace ℝ (Fin 2)),
        K ⊆ (U : Set (EuclideanSpace ℝ (Fin 2))) ∧
          TauCeti.totalVariationOn volume U (planarHalfSpaceJump c) ≠ ∞ :=
    fun K _ hK ↦ ⟨unitSquareOpens, hK, hbv.totalVariationOn_lt_top.ne⟩
  have hset : {x : unitSquareOpens | (x : EuclideanSpace ℝ (Fin 2)) ∉
      approxJumpSet unitSquareOpens (planarHalfSpaceJump c)} ⊆
        ((↑) ⁻¹' ((UL ⊔ UR : Opens (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2)))) := by
    intro x hx
    rw [approxJumpSet_unitSquareOpens_planarHalfSpaceJump hc] at hx
    have hx_mem : (x : EuclideanSpace ℝ (Fin 2)) ∈
        (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2))) := x.2
    rw [mem_unitSquareOpens_coe_iff] at hx_mem
    rcases lt_or_gt_of_ne (fun h0 ↦ hx ⟨h0, hx_mem.2⟩) with hlt | hgt
    · exact Or.inl ⟨x.2, hlt⟩
    · exact Or.inr ⟨x.2, hgt⟩
  rw [← nonpos_iff_eq_zero]
  calc TauCeti.variationMeasure volume unitSquareOpens (planarHalfSpaceJump c)
        {x : unitSquareOpens | (x : EuclideanSpace ℝ (Fin 2)) ∉
          approxJumpSet unitSquareOpens (planarHalfSpaceJump c)}
      ≤ TauCeti.variationMeasure volume unitSquareOpens (planarHalfSpaceJump c)
          ((↑) ⁻¹' ((UL ⊔ UR : Opens (EuclideanSpace ℝ (Fin 2))) :
            Set (EuclideanSpace ℝ (Fin 2)))) := measure_mono hset
    _ = TauCeti.totalVariationOn volume (UL ⊔ UR) (planarHalfSpaceJump c) :=
        TauCeti.variationMeasure_preimage_coe hloc hfin (sup_le hUL_le hUR_le)
    _ ≤ TauCeti.totalVariationOn volume UL (planarHalfSpaceJump c) +
          TauCeti.totalVariationOn volume UR (planarHalfSpaceJump c) :=
        TauCeti.totalVariationOn_sup_le (hloc.mono_set (sup_le hUL_le hUR_le))
    _ = 0 := by rw [hUL_tv, hUR_tv, add_zero]

/-- The Mode-III half-space jump displacement `planarHalfSpaceJump c` belongs to
$\mathrm{SBV}(\Omega)$ on the open unit square for every $c \in \mathbb{R}$. -/
theorem memPlanarSBV_unitSquareOpens_planarHalfSpaceJump (c : ℝ) :
    MemPlanarSBV unitSquareOpens (planarHalfSpaceJump c) :=
  ⟨memBV_unitSquareOpens_planarHalfSpaceJump c, nonpos_iff_eq_zero.mp
    ((Measure.singularPart_le _ _ _).trans_eq
      (variationMeasure_planarHalfSpaceJump_compl_jumpSet_eq_zero c))⟩

/-! ### Section 2: Griffith Energies, Interior Boundary Traces, and Francfort–Marigo Evolution -/

/-- Griffith bulk (elastic) energy functional
$E_b(u) = \int_{\Omega \setminus S(u)} W(\nabla u(x))\,dx$ evaluated in extended nonnegative reals
against the $\mathrm{BV}$ absolutely-continuous / approximate derivative density
`TauCeti.acDerivativeDensity` on $\Omega \setminus S(u)$. -/
def griffithBulkEnergy (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (W : EuclideanSpace ℝ (Fin 2) → ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ≥0∞ :=
  ∫⁻ x in {x : Ω | (x : EuclideanSpace ℝ (Fin 2)) ∉ approxJumpSet Ω u},
    ENNReal.ofReal
      (W (TauCeti.acDerivativeDensity volume Ω u (Measure.comap Subtype.val volume) x))
    ∂Measure.comap Subtype.val volume

theorem griffithBulkEnergy_def (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (W : EuclideanSpace ℝ (Fin 2) → ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    griffithBulkEnergy Ω W u =
      ∫⁻ x in {x : Ω | (x : EuclideanSpace ℝ (Fin 2)) ∉ approxJumpSet Ω u},
        ENNReal.ofReal
          (W (TauCeti.acDerivativeDensity volume Ω u (Measure.comap Subtype.val volume) x))
        ∂Measure.comap Subtype.val volume := by rfl

/-- Invariance of `griffithBulkEnergy` under $\mathcal{L}^2$-null perturbations inside $\Omega$. -/
theorem griffithBulkEnergy_congr_ae {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (W : EuclideanSpace ℝ (Fin 2) → ℝ) {u₁ u₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : u₁ =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))] u₂) :
    griffithBulkEnergy Ω W u₁ = griffithBulkEnergy Ω W u₂ := by
  rw [griffithBulkEnergy_def, griffithBulkEnergy_def, approxJumpSet_congr_ae h]
  exact lintegral_congr_ae (ae_restrict_of_ae
    ((TauCeti.acDerivativeDensity_congr_ae (Measure.comap Subtype.val volume) h).mono fun _ hx ↦
      congrArg (fun d ↦ ENNReal.ofReal (W d)) hx))

/-- Agreement of the $\mathrm{BV}$ absolutely-continuous derivative density with any weak gradient
$g$ satisfying `TauCeti.HasWeakFDerivOn volume Ω u (fun x ↦ innerSL ℝ (g x))`. -/
theorem acDerivativeDensity_ae_eq_of_hasWeakFDerivOn {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (h : TauCeti.HasWeakFDerivOn volume Ω u (fun x ↦ innerSL ℝ (g x))) :
    TauCeti.acDerivativeDensity volume Ω u (Measure.comap Subtype.val volume)
      =ᵐ[Measure.comap Subtype.val volume] fun x : Ω ↦ g x := by
  have := Ω.isOpen.locallyCompactSpace
  let ν : Measure Ω := Measure.comap (Subtype.val : Ω → EuclideanSpace ℝ (Fin 2)) volume
  have hgm : AEStronglyMeasurable (fun x : Ω ↦ g x) ν := by
    have hg := h.locallyIntegrableOn_gradient.aestronglyMeasurable
    rw [← map_comap_subtype_coe Ω.isOpen.measurableSet] at hg
    exact (MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet).aestronglyMeasurable_map_iff.mp
      hg
  have hvar : TauCeti.variationMeasure volume Ω u = ν.withDensity fun x : Ω ↦ ‖g x‖ₑ := by
    rw [h.variationMeasure_eq_withDensity]
    congr 1 with x
    simp [← ofReal_norm, innerSL_apply_norm]
  have hrn : (TauCeti.variationMeasure volume Ω u).rnDeriv ν =ᵐ[ν] fun x : Ω ↦ ‖g x‖ₑ := by
    rw [hvar]
    exact Measure.rnDeriv_withDensity₀ ν hgm.eNorm
  filter_upwards [hrn, h.ae_norm_smul_polarDensity_eq] with x hrx hpx
  rw [TauCeti.acDerivativeDensity_def, hrx, ← ofReal_norm,
    ENNReal.toReal_ofReal (norm_nonneg _), hpx]

/-- On any continuous weakly differentiable field $u$ on $\Omega$, `griffithBulkEnergy` coincides
identically with the Lebesgue integral $\int_\Omega W(g(x))\,dx$ of its weak gradient $g$. -/
theorem griffithBulkEnergy_eq_setLIntegral_of_hasWeakFDerivOn
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {W : EuclideanSpace ℝ (Fin 2) → ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu : ContinuousOn u Ω)
    (hg : TauCeti.HasWeakFDerivOn volume Ω u (fun x ↦ innerSL ℝ (g x))) :
    griffithBulkEnergy Ω W u =
      ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), ENNReal.ofReal (W (g x)) ∂volume := by
  have hset : {x : Ω | (x : EuclideanSpace ℝ (Fin 2)) ∉ approxJumpSet Ω u} = Set.univ := by
    rw [approxJumpSet_eq_empty_of_continuousOn hu]; ext x; simp
  rw [griffithBulkEnergy_def, hset, Measure.restrict_univ,
    lintegral_congr_ae ((acDerivativeDensity_ae_eq_of_hasWeakFDerivOn hg).mono fun _ hx ↦
      congrArg (fun d ↦ ENNReal.ofReal (W d)) hx)]
  exact lintegral_subtype_comap Ω.isOpen.measurableSet fun y ↦ ENNReal.ofReal (W (g y))

/-- On any $C^1$ field $u$ on $\Omega$, `griffithBulkEnergy` coincides identically with the
classical gradient integral $\int_\Omega W(\nabla u(x))\,dx$. -/
theorem griffithBulkEnergy_eq_setLIntegral_of_contDiffOn {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (W : EuclideanSpace ℝ (Fin 2) → ℝ) {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiffOn ℝ 1 u Ω) :
    griffithBulkEnergy Ω W u =
      ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        ENNReal.ofReal (W (_root_.gradient u x)) ∂volume :=
  griffithBulkEnergy_eq_setLIntegral_of_hasWeakFDerivOn hu.continuousOn
    (TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn hu)

/-- Physical anti-plane shear bulk strain energy functional
$\int_{\Omega \setminus S(u)} \tfrac{\mu}{2}\|\nabla u(x)\|^2\,dx$ with shear modulus $\mu$. -/
def antiPlaneBulkEnergy (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (mu : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ≥0∞ :=
  griffithBulkEnergy Ω (fun g ↦ (mu / 2) * ‖g‖ ^ 2) u

theorem antiPlaneBulkEnergy_def (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (mu : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    antiPlaneBulkEnergy Ω mu u = griffithBulkEnergy Ω (fun g ↦ (mu / 2) * ‖g‖ ^ 2) u := by rfl

/-- Normalized anti-plane bulk energy functional
$\int_{\Omega \setminus S(u)} \|\nabla u(x)\|^2\,dx$ corresponding to $\tfrac{\mu}{2} = 1$. -/
def normalizedAntiPlaneBulkEnergy (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ≥0∞ :=
  griffithBulkEnergy Ω (fun g ↦ ‖g‖ ^ 2) u

theorem normalizedAntiPlaneBulkEnergy_def (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    normalizedAntiPlaneBulkEnergy Ω u = griffithBulkEnergy Ω (fun g ↦ ‖g‖ ^ 2) u := by rfl

@[simp, grind =]
theorem antiPlaneBulkEnergy_two (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    antiPlaneBulkEnergy Ω 2 u = normalizedAntiPlaneBulkEnergy Ω u := by
  simp [antiPlaneBulkEnergy, normalizedAntiPlaneBulkEnergy]

/-- Griffith surface fracture energy functional
$E_s(\Gamma) = \int_\Gamma \kappa(x)\,d\mathcal{H}^1(x)$ for spatially varying fracture toughness
$\kappa : \mathbb{R}^2 \to [0, \infty]$ and crack set $\Gamma \subseteq \mathbb{R}^2$. -/
def griffithSurfaceEnergy (κ : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞)
    (Γ : Set (EuclideanSpace ℝ (Fin 2))) : ℝ≥0∞ :=
  ∫⁻ x in Γ, κ x ∂MeasureTheory.Measure.hausdorffMeasure 1

theorem griffithSurfaceEnergy_def (κ : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞)
    (Γ : Set (EuclideanSpace ℝ (Fin 2))) :
    griffithSurfaceEnergy κ Γ = ∫⁻ x in Γ, κ x ∂μH[1] := by rfl

@[simp, grind =]
theorem griffithSurfaceEnergy_empty (κ : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) :
    griffithSurfaceEnergy κ ∅ = 0 := by simp [griffithSurfaceEnergy]

/-- Monotonicity of the Griffith surface energy with respect to crack inclusion
$\Gamma_1 \subseteq \Gamma_2$. -/
theorem griffithSurfaceEnergy_mono (κ : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞)
    {Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin 2))} (h : Γ₁ ⊆ Γ₂) :
    griffithSurfaceEnergy κ Γ₁ ≤ griffithSurfaceEnergy κ Γ₂ := lintegral_mono_set h

/-- For spatially constant fracture toughness $\kappa(x) = \kappa_0$, the Griffith surface energy
reduces identically to $\kappa_0 \mathcal{H}^1(\Gamma)$. -/
@[simp]
theorem griffithSurfaceEnergy_const (κ₀ : ℝ≥0∞) (Γ : Set (EuclideanSpace ℝ (Fin 2))) :
    griffithSurfaceEnergy (fun _ ↦ κ₀) Γ = κ₀ * μH[1] Γ := by
  rw [griffithSurfaceEnergy, setLIntegral_const]

/-- Francfort–Marigo total sharp-crack energy functional $E(u, \Gamma)$, equal to
$E_b(u) + E_s(\Gamma)$ when $\mathcal{H}^1(S(u) \setminus \Gamma) = 0$ and $+\infty$ otherwise. -/
def griffithTotalEnergy (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (W : EuclideanSpace ℝ (Fin 2) → ℝ) (κ : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (Γ : Set (EuclideanSpace ℝ (Fin 2))) : ℝ≥0∞ :=
  if μH[1] (approxJumpSet Ω u \ Γ) = 0 then
    griffithBulkEnergy Ω W u + griffithSurfaceEnergy κ Γ
  else ⊤

theorem griffithTotalEnergy_def (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (W : EuclideanSpace ℝ (Fin 2) → ℝ) (κ : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (Γ : Set (EuclideanSpace ℝ (Fin 2))) :
    griffithTotalEnergy Ω W κ u Γ =
      if μH[1] (approxJumpSet Ω u \ Γ) = 0 then
        griffithBulkEnergy Ω W u + griffithSurfaceEnergy κ Γ
      else ⊤ := by rfl

@[simp, grind =]
theorem griffithTotalEnergy_of_compatible {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {W : EuclideanSpace ℝ (Fin 2) → ℝ} {κ : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {Γ : Set (EuclideanSpace ℝ (Fin 2))}
    (h : μH[1] (approxJumpSet Ω u \ Γ) = 0) :
    griffithTotalEnergy Ω W κ u Γ = griffithBulkEnergy Ω W u + griffithSurfaceEnergy κ Γ :=
  ite_eq_left h

@[simp, grind =]
theorem griffithTotalEnergy_of_incompatible {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {W : EuclideanSpace ℝ (Fin 2) → ℝ} {κ : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {Γ : Set (EuclideanSpace ℝ (Fin 2))}
    (h : μH[1] (approxJumpSet Ω u \ Γ) ≠ 0) :
    griffithTotalEnergy Ω W κ u Γ = ⊤ := ite_eq_right h

/-- One-sided interior approximate limit (trace) of $u$ from inside $\Omega \subseteq \mathbb{R}^2$
at a point $x \in \overline{\Omega}$: $x \in \overline{\Omega}$ (ensuring
$0 < \mathcal{L}^2(\Omega \cap \overline{B}(x, r)) < \infty$ for every $r > 0$) and for every
$\varepsilon > 0$, the relative Lebesgue measure inside $\Omega \cap \overline{B}(x, r)$ of
$\{z \in \Omega \cap \overline{B}(x, r) : |u(z) - y| \ge \varepsilon\}$ tends to $0$ as
$r \to 0^+$. -/
def HasInteriorPlanarApproxLimitAt (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) (y : ℝ) : Prop :=
  x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
    ∀ ε : ℝ, 0 < ε → Filter.Tendsto (fun r : ℝ ↦
      MeasureTheory.volume
        ({z ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩ Metric.closedBall x r | ε ≤ |u z - y|}) /
        MeasureTheory.volume ((Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩ Metric.closedBall x r))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)

theorem hasInteriorPlanarApproxLimitAt_def (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) (y : ℝ) :
    HasInteriorPlanarApproxLimitAt Ω u x y ↔
      x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
        ∀ ε : ℝ, 0 < ε → Filter.Tendsto (fun r : ℝ ↦
          MeasureTheory.volume
            ({z ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩ Metric.closedBall x r | ε ≤ |u z - y|}) /
            MeasureTheory.volume ((Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩ Metric.closedBall x r))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by rfl

private lemma volume_inter_closedBall_ne_zero {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {r : ℝ} (hr : 0 < r) :
    volume ((Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩ Metric.closedBall x r) ≠ 0 := by
  obtain ⟨w, hwΩ, hwx⟩ := Metric.mem_closure_iff.mp hx r hr
  have hopen : IsOpen ((Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩ Metric.ball x r) :=
    Ω.isOpen.inter Metric.isOpen_ball
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hopen w ⟨hwΩ, by rwa [Metric.mem_ball, dist_comm]⟩
  have hpos : 0 < volume (Metric.ball w δ) := Metric.measure_ball_pos volume w hδ
  exact (hpos.trans_le (measure_mono (hsub.trans
    (Set.inter_subset_inter_right _ Metric.ball_subset_closedBall)))).ne'

private lemma volume_inter_closedBall_ne_top (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    volume ((Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩ Metric.closedBall x r) ≠ ⊤ :=
  ((measure_mono Set.inter_subset_right).trans_lt
    (volume_closedBall_planar_ne_top x r).lt_top).ne

/-- Uniqueness of one-sided interior approximate limits at any $x \in \overline{\Omega}$. -/
theorem HasInteriorPlanarApproxLimitAt.unique {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)} {y₁ y₂ : ℝ}
    (h₁ : HasInteriorPlanarApproxLimitAt Ω u x y₁)
    (h₂ : HasInteriorPlanarApproxLimitAt Ω u x y₂) : y₁ = y₂ :=
  approx_limit_unique_of_pos_lt_top (fun hr ↦ volume_inter_closedBall_ne_zero h₁.1 hr)
    (volume_inter_closedBall_ne_top Ω x) h₁.2 h₂.2

/-- One-sided interior approximate limits depend only on the values of $u$ up to an
$\mathcal{L}^2$-null set inside $\Omega$. -/
theorem hasInteriorPlanarApproxLimitAt_congr_ae {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {u₁ u₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : u₁ =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))] u₂)
    (x : EuclideanSpace ℝ (Fin 2)) (y : ℝ) :
    HasInteriorPlanarApproxLimitAt Ω u₁ x y ↔ HasInteriorPlanarApproxLimitAt Ω u₂ x y := by
  have hN := volume_diff_set_eq_zero h
  refine and_congr_right fun _ ↦ forall₂_congr fun ε _ ↦ tendsto_congr fun r ↦ ?_
  congr 1
  refine measure_eq_of_diff_null hN fun z ↦ ?_
  by_cases hz : z ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩ Metric.closedBall x r
  · by_cases heq : u₁ z = u₂ z
    · exact Or.inl (and_congr_right fun _ ↦ by rw [heq])
    · exact Or.inr ⟨hz.1, heq⟩
  · exact Or.inl ⟨fun h ↦ (hz h.1).elim, fun h ↦ (hz h.1).elim⟩

/-- Any function continuous within $\Omega$ at $x \in \overline{\Omega}$ has interior approximate
limit $u(x)$ at $x$. -/
theorem hasInteriorPlanarApproxLimitAt_of_continuousWithinAt
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hu : ContinuousWithinAt u (Ω : Set (EuclideanSpace ℝ (Fin 2))) x) :
    HasInteriorPlanarApproxLimitAt Ω u x (u x) := by
  refine ⟨hx, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hu ε hε
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [inter_mem_nhdsWithin (Set.Ioi (0 : ℝ)) (Iio_mem_nhds hδ)] with r ⟨_hr0, hrδ⟩
  have hempty :
      {z ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩ Metric.closedBall x r | ε ≤ |u z - u x|} = ∅ := by
    ext z
    simp only [mem_ofPred_eq, mem_inter_iff, mem_closedBall, mem_empty_iff_false, iff_false,
      not_and, not_le]
    intro ⟨hzΩ, hzx⟩
    have hlt := hball hzΩ (lt_of_le_of_lt hzx hrδ)
    rwa [Real.dist_eq] at hlt
  rw [hempty, measure_empty, ENNReal.zero_div]

/-- Kinematically admissible anti-plane displacement class $\mathcal{A}(g)$ on $\Omega$ with
prescribed Dirichlet boundary values $g$ on $\Gamma_D$: scalar fields $u \in \mathrm{SBV}(\Omega)$
whose one-sided interior approximate trace from $\Omega$ equals $g$ $\mathcal{H}^1$-almost
everywhere on $\Gamma_D$. -/
def admissibleAntiPlaneClass (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (Γ_D : Set (EuclideanSpace ℝ (Fin 2))) (g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    Set (EuclideanSpace ℝ (Fin 2) → ℝ) :=
  {u | MemPlanarSBV Ω u ∧
    μH[1] {x ∈ Γ_D | ¬ HasInteriorPlanarApproxLimitAt Ω u x (g x)} = 0}

theorem admissibleAntiPlaneClass_def (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (Γ_D : Set (EuclideanSpace ℝ (Fin 2))) (g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    admissibleAntiPlaneClass Ω Γ_D g =
      {u | MemPlanarSBV Ω u ∧
        μH[1] {x ∈ Γ_D | ¬ HasInteriorPlanarApproxLimitAt Ω u x (g x)} = 0} := by rfl

@[simp, grind =]
theorem mem_admissibleAntiPlaneClass_iff (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (Γ_D : Set (EuclideanSpace ℝ (Fin 2))) (g u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    u ∈ admissibleAntiPlaneClass Ω Γ_D g ↔
      MemPlanarSBV Ω u ∧
        μH[1] {x ∈ Γ_D | ¬ HasInteriorPlanarApproxLimitAt Ω u x (g x)} = 0 := by rfl

/-- Membership in `admissibleAntiPlaneClass` depends only on the $\mathcal{L}^2$-a.e. values of
$u$ inside $\Omega$. -/
theorem admissibleAntiPlaneClass_congr_ae {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {Γ_D : Set (EuclideanSpace ℝ (Fin 2))} {g u₁ u₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : u₁ =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))] u₂) :
    u₁ ∈ admissibleAntiPlaneClass Ω Γ_D g ↔ u₂ ∈ admissibleAntiPlaneClass Ω Γ_D g := by
  have hset : {x ∈ Γ_D | ¬ HasInteriorPlanarApproxLimitAt Ω u₁ x (g x)} =
      {x ∈ Γ_D | ¬ HasInteriorPlanarApproxLimitAt Ω u₂ x (g x)} := by
    ext x; simp [hasInteriorPlanarApproxLimitAt_congr_ae h x (g x)]
  rw [mem_admissibleAntiPlaneClass_iff, mem_admissibleAntiPlaneClass_iff,
    memPlanarSBV_congr_ae h, hset]

/-- Discrete-time Francfort–Marigo crack-set update $\Gamma_{\mathrm{next}} = S(u) \cup
\Gamma_{\mathrm{prev}}$ enforcing crack irreversibility. -/
def francfortMarigoCrackUpdate (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (Γ_prev : Set (EuclideanSpace ℝ (Fin 2))) (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  approxJumpSet Ω u ∪ Γ_prev

theorem francfortMarigoCrackUpdate_def (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (Γ_prev : Set (EuclideanSpace ℝ (Fin 2))) (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    francfortMarigoCrackUpdate Ω Γ_prev u = approxJumpSet Ω u ∪ Γ_prev := by rfl

@[simp, grind =]
theorem mem_francfortMarigoCrackUpdate_iff (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (Γ_prev : Set (EuclideanSpace ℝ (Fin 2))) (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ francfortMarigoCrackUpdate Ω Γ_prev u ↔ x ∈ approxJumpSet Ω u ∨ x ∈ Γ_prev := by rfl

/-- Single-step crack irreversibility: the updated crack set always contains the previous crack
set. -/
theorem francfortMarigoCrackUpdate_subset_right (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (Γ_prev : Set (EuclideanSpace ℝ (Fin 2))) (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    Γ_prev ⊆ francfortMarigoCrackUpdate Ω Γ_prev u := Set.subset_union_right

/-- Compatibility of the Francfort–Marigo crack update with the Griffith total energy: evaluating
`griffithTotalEnergy` at `francfortMarigoCrackUpdate Ω Γ_prev u` always yields the finite-form sum
`griffithBulkEnergy Ω W u + griffithSurfaceEnergy κ (approxJumpSet Ω u ∪ Γ_prev)`. -/
@[simp, grind =]
theorem griffithTotalEnergy_francfortMarigoCrackUpdate (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (W : EuclideanSpace ℝ (Fin 2) → ℝ) (κ : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞)
    (Γ_prev : Set (EuclideanSpace ℝ (Fin 2))) (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    griffithTotalEnergy Ω W κ u (francfortMarigoCrackUpdate Ω Γ_prev u) =
      griffithBulkEnergy Ω W u + griffithSurfaceEnergy κ (approxJumpSet Ω u ∪ Γ_prev) := by
  have hdiff : approxJumpSet Ω u \ francfortMarigoCrackUpdate Ω Γ_prev u = ∅ := by
    rw [francfortMarigoCrackUpdate_def, Set.sdiff_eq_empty]; exact Set.subset_union_left
  have hcompat : μH[1] (approxJumpSet Ω u \ francfortMarigoCrackUpdate Ω Γ_prev u) = 0 := by
    rw [hdiff, measure_empty]
  rw [griffithTotalEnergy_of_compatible hcompat, francfortMarigoCrackUpdate_def]

/-- Two-step discrete-time Francfort–Marigo minimization step from previous crack
$\Gamma_{\mathrm{prev}}$ under Dirichlet load $g$: $u_{\mathrm{next}} \in \mathcal{A}(g)$ minimizes
$E_b(v) + E_s(S(v) \cup \Gamma_{\mathrm{prev}})$ over $v \in \mathcal{A}(g)$, and
$\Gamma_{\mathrm{next}} = S(u_{\mathrm{next}}) \cup \Gamma_{\mathrm{prev}}$. -/
def IsFrancfortMarigoStep (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (W : EuclideanSpace ℝ (Fin 2) → ℝ) (κ : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞)
    (Γ_D : Set (EuclideanSpace ℝ (Fin 2))) (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (Γ_prev : Set (EuclideanSpace ℝ (Fin 2))) (u_next : EuclideanSpace ℝ (Fin 2) → ℝ)
    (Γ_next : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  u_next ∈ admissibleAntiPlaneClass Ω Γ_D g ∧
    (∀ v ∈ admissibleAntiPlaneClass Ω Γ_D g,
      griffithBulkEnergy Ω W u_next +
          griffithSurfaceEnergy κ (francfortMarigoCrackUpdate Ω Γ_prev u_next) ≤
        griffithBulkEnergy Ω W v +
          griffithSurfaceEnergy κ (francfortMarigoCrackUpdate Ω Γ_prev v)) ∧
    Γ_next = francfortMarigoCrackUpdate Ω Γ_prev u_next

theorem isFrancfortMarigoStep_def (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (W : EuclideanSpace ℝ (Fin 2) → ℝ) (κ : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞)
    (Γ_D : Set (EuclideanSpace ℝ (Fin 2))) (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (Γ_prev : Set (EuclideanSpace ℝ (Fin 2))) (u_next : EuclideanSpace ℝ (Fin 2) → ℝ)
    (Γ_next : Set (EuclideanSpace ℝ (Fin 2))) :
    IsFrancfortMarigoStep Ω W κ Γ_D g Γ_prev u_next Γ_next ↔
      u_next ∈ admissibleAntiPlaneClass Ω Γ_D g ∧
        (∀ v ∈ admissibleAntiPlaneClass Ω Γ_D g,
          griffithBulkEnergy Ω W u_next +
              griffithSurfaceEnergy κ (francfortMarigoCrackUpdate Ω Γ_prev u_next) ≤
            griffithBulkEnergy Ω W v +
              griffithSurfaceEnergy κ (francfortMarigoCrackUpdate Ω Γ_prev v)) ∧
        Γ_next = francfortMarigoCrackUpdate Ω Γ_prev u_next := by rfl

/-- Every Francfort–Marigo step preserves all previously formed cracks. -/
theorem IsFrancfortMarigoStep.crack_subset {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {W : EuclideanSpace ℝ (Fin 2) → ℝ} {κ : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞}
    {Γ_D : Set (EuclideanSpace ℝ (Fin 2))} {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {Γ_prev : Set (EuclideanSpace ℝ (Fin 2))} {u_next : EuclideanSpace ℝ (Fin 2) → ℝ}
    {Γ_next : Set (EuclideanSpace ℝ (Fin 2))}
    (hstep : IsFrancfortMarigoStep Ω W κ Γ_D g Γ_prev u_next Γ_next) : Γ_prev ⊆ Γ_next := by
  rw [hstep.2.2]; exact francfortMarigoCrackUpdate_subset_right Ω Γ_prev u_next

/-- Multi-step crack irreversibility along any discrete-time Francfort–Marigo evolution sequence:
whenever $j \le k$, $\Gamma_j \subseteq \Gamma_k$. -/
theorem francfortMarigo_crack_monotone {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {W : EuclideanSpace ℝ (Fin 2) → ℝ} {κ : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞}
    {Γ_D : Set (EuclideanSpace ℝ (Fin 2))} {g : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {u : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} {Γ : ℕ → Set (EuclideanSpace ℝ (Fin 2))}
    (hsteps : ∀ n : ℕ, IsFrancfortMarigoStep Ω W κ Γ_D (g (n + 1)) (Γ n) (u (n + 1)) (Γ (n + 1)))
    {j k : ℕ} (hjk : j ≤ k) : Γ j ⊆ Γ k :=
  monotone_nat_of_le_succ (fun n ↦ (hsteps n).crack_subset) hjk

/-! ### Section 3: Intact, Linear-Shear, and Mode-III Sharp-Crack Benchmark Witnesses -/

private lemma acDerivativeDensity_const_ae_zero (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (c₀ : ℝ) :
    TauCeti.acDerivativeDensity volume Ω (fun _ ↦ c₀) (Measure.comap Subtype.val volume)
      =ᵐ[Measure.comap Subtype.val volume] 0 := by
  have := Ω.isOpen.locallyCompactSpace
  let ν : Measure Ω := Measure.comap (Subtype.val : Ω → EuclideanSpace ℝ (Fin 2)) volume
  have hrn : (TauCeti.variationMeasure volume Ω (fun _ ↦ c₀)).rnDeriv ν =ᵐ[ν] 0 := by
    rw [variationMeasure_const_eq_zero]
    exact Measure.rnDeriv_zero ν
  filter_upwards [hrn] with x hx
  rw [TauCeti.acDerivativeDensity_def, hx]; simp

/-- Intact constant-displacement benchmark: a spatially uniform displacement $u \equiv c_0$ with
$W(0) \le 0$ has zero Griffith bulk energy and, with $\Gamma = \emptyset$, zero Griffith total
energy. -/
theorem griffithTotalEnergy_const_empty {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {W : EuclideanSpace ℝ (Fin 2) → ℝ} (hW0 : W 0 ≤ 0)
    (κ : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) (c₀ : ℝ) :
    griffithTotalEnergy Ω W κ (fun _ ↦ c₀) ∅ = 0 := by
  have hcompat : μH[1] (approxJumpSet Ω (fun _ ↦ c₀) \ ∅) = 0 := by simp
  rw [griffithTotalEnergy_of_compatible hcompat, griffithSurfaceEnergy_empty, add_zero,
    griffithBulkEnergy_def]
  have hae := ae_restrict_of_ae (s := {x : Ω | (x : EuclideanSpace ℝ (Fin 2)) ∉
      approxJumpSet Ω (fun _ ↦ c₀)}) (acDerivativeDensity_const_ae_zero Ω c₀)
  refine (lintegral_congr_ae (hae.mono fun x hx ↦ ?_)).trans lintegral_zero
  rw [hx]; exact ENNReal.ofReal_of_nonpos hW0

@[simp]
theorem antiPlaneBulkEnergy_const (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (mu c₀ : ℝ) :
    antiPlaneBulkEnergy Ω mu (fun _ ↦ c₀) = 0 := by
  have h0 : (fun g : EuclideanSpace ℝ (Fin 2) ↦ (mu / 2) * ‖g‖ ^ 2) 0 ≤ 0 := by simp
  have htot := griffithTotalEnergy_const_empty (Ω := Ω)
    (W := fun g ↦ (mu / 2) * ‖g‖ ^ 2) h0 (fun _ ↦ 0) c₀
  have hcompat : μH[1] (approxJumpSet Ω (fun _ ↦ c₀) \ ∅) = 0 := by simp
  simpa [antiPlaneBulkEnergy_def, griffithTotalEnergy_of_compatible hcompat] using htot

/-- Every uniform constant Dirichlet boundary load $g \equiv c_0$ on any subset
$\Gamma_D \subseteq \overline{\Omega}$ of the unit square admits the constant displacement
$u_{\mathrm{next}} \equiv c_0$ and unchanged crack $\Gamma_{\mathrm{next}} = \Gamma_{\mathrm{prev}}$
as an exact Francfort–Marigo step. -/
theorem isFrancfortMarigoStep_unitSquareOpens_const (mu : ℝ)
    (κ : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) {Γ_D : Set (EuclideanSpace ℝ (Fin 2))}
    (hΓ_D : Γ_D ⊆ closure (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2))))
    (Γ_prev : Set (EuclideanSpace ℝ (Fin 2))) (c₀ : ℝ) :
    IsFrancfortMarigoStep unitSquareOpens (fun g ↦ (mu / 2) * ‖g‖ ^ 2) κ Γ_D
      (fun _ ↦ c₀) Γ_prev (fun _ ↦ c₀) Γ_prev := by
  have hempty : {x ∈ Γ_D |
      ¬ HasInteriorPlanarApproxLimitAt unitSquareOpens (fun _ ↦ c₀) x c₀} = ∅ := by
    ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_not]
    exact fun hx ↦ hasInteriorPlanarApproxLimitAt_of_continuousWithinAt (hΓ_D hx)
      continuousWithinAt_const
  refine ⟨⟨memPlanarSBV_unitSquareOpens_const c₀, by rw [hempty, measure_empty]⟩, ?_, ?_⟩
  · intro v _hv
    have hbulk : griffithBulkEnergy unitSquareOpens (fun g ↦ (mu / 2) * ‖g‖ ^ 2)
        (fun _ ↦ c₀) = 0 := antiPlaneBulkEnergy_const unitSquareOpens mu c₀
    have hupd : francfortMarigoCrackUpdate unitSquareOpens Γ_prev (fun _ ↦ c₀) = Γ_prev := by
      simp [francfortMarigoCrackUpdate]
    rw [hbulk, zero_add, hupd]
    exact (griffithSurfaceEnergy_mono κ
      (francfortMarigoCrackUpdate_subset_right unitSquareOpens Γ_prev v)).trans le_add_self
  · simp [francfortMarigoCrackUpdate]

private lemma volume_unitSquareOpens_eq_one :
    volume (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2))) = 1 := by
  rw [← (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
      unitSquareOpens.isOpen.measurableSet.nullMeasurableSet]
  have heq : (toLp 2) ⁻¹' (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2))) =
      Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) 1) := by
    ext x; simp [Fin.forall_fin_two]
  rw [heq, Real.volume_pi_Ioo]
  simp

/-- Any field equal $\mathcal{L}^2$-a.e. on `unitSquareOpens` to the linear shear
$x \mapsto \gamma x_1$ (including dense null-set perturbations such as $\mathbb{Q}^2$) has exact
anti-plane bulk energy $\mathrm{ofReal}((\mu / 2) \gamma^2)$. -/
theorem antiPlaneBulkEnergy_unitSquareOpens_linearShear_of_ae_eq (mu γ : ℝ)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : u =ᵐ[volume.restrict (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2)))]
      fun x ↦ γ * x 0) :
    antiPlaneBulkEnergy unitSquareOpens mu u = ENNReal.ofReal ((mu / 2) * γ ^ 2) := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := γ • EuclideanSpace.proj 0
  have hcd : ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ L x) unitSquareOpens :=
    (L.contDiff (n := 1)).contDiffOn
  rw [antiPlaneBulkEnergy_def, griffithBulkEnergy_congr_ae _ hu,
    show (fun x : EuclideanSpace ℝ (Fin 2) ↦ γ * x 0) = fun x ↦ L x from rfl,
    griffithBulkEnergy_eq_setLIntegral_of_contDiffOn _ hcd]
  have hnorm (x : EuclideanSpace ℝ (Fin 2)) : ‖_root_.gradient (fun y ↦ L y) x‖ ^ 2 = γ ^ 2 := by
    have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ L y) L x := L.hasFDerivAt
    have hg : _root_.gradient (fun y ↦ L y) x = γ • EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
      ext i
      rw [← EuclideanSpace.inner_basisFun_real (Fin 2) (_root_.gradient _ x) i,
        inner_gradient_left, hd.fderiv]
      fin_cases i <;> simp [L]
    rw [hg, norm_smul, OrthonormalBasis.norm_eq_one _ 0, mul_one, Real.norm_eq_abs, sq_abs]
  simp_rw [hnorm]
  rw [setLIntegral_const, volume_unitSquareOpens_eq_one, mul_one]

/-- Bulk energy of the piecewise rigid Mode-III jump displacement `planarHalfSpaceJump c` on the
open unit square vanishes because its $\mathrm{BV}$ absolutely-continuous derivative density
vanishes a.e. on $\Omega \setminus S(u)$. -/
theorem antiPlaneBulkEnergy_unitSquareOpens_planarHalfSpaceJump (mu c : ℝ) :
    antiPlaneBulkEnergy unitSquareOpens mu (planarHalfSpaceJump c) = 0 := by
  have := unitSquareOpens.isOpen.locallyCompactSpace
  let ν : Measure unitSquareOpens :=
    Measure.comap (Subtype.val : unitSquareOpens → EuclideanSpace ℝ (Fin 2)) volume
  set S : Set unitSquareOpens := {x : unitSquareOpens |
    (x : EuclideanSpace ℝ (Fin 2)) ∉ approxJumpSet unitSquareOpens (planarHalfSpaceJump c)}
  have hbv := memBV_unitSquareOpens_planarHalfSpaceJump c
  have hloc := hbv.integrableOn.locallyIntegrableOn
  have hfin : ∀ K, IsCompact K → K ⊆ unitSquareOpens →
      ∃ U : Opens (EuclideanSpace ℝ (Fin 2)),
        K ⊆ (U : Set (EuclideanSpace ℝ (Fin 2))) ∧
          TauCeti.totalVariationOn volume U (planarHalfSpaceJump c) ≠ ∞ :=
    fun K _ hK ↦ ⟨unitSquareOpens, hK, hbv.totalVariationOn_lt_top.ne⟩
  have hlin : ∫⁻ x in S,
      ‖TauCeti.acDerivativeDensity volume unitSquareOpens (planarHalfSpaceJump c) ν x‖ₑ ∂ν = 0 := by
    have hsplit := TauCeti.lintegral_enorm_acDerivativeDensity_add_singularPart hloc hfin ν S
    rw [variationMeasure_planarHalfSpaceJump_compl_jumpSet_eq_zero c] at hsplit
    exact nonpos_iff_eq_zero.mp (le_self_add.trans_eq hsplit)
  have hae : ∀ᵐ x ∂ν.restrict S,
      TauCeti.acDerivativeDensity volume unitSquareOpens (planarHalfSpaceJump c) ν x = 0 := by
    have hm := (TauCeti.measurable_acDerivativeDensity
      (μ := volume) (Ω := unitSquareOpens) (u := planarHalfSpaceJump c) ν).eNorm
    exact ((lintegral_eq_zero_iff hm).mp hlin).mono fun x hx ↦ eNorm_eq_zero.mp hx
  rw [antiPlaneBulkEnergy_def, griffithBulkEnergy_def]
  refine (lintegral_congr_ae (hae.mono fun x hx ↦ ?_)).trans lintegral_zero
  rw [hx]; simp

/-- Against an uncracked state $\Gamma = \emptyset$, a nonzero Mode-III jump displacement incurs
infinite Griffith total energy because $\mathcal{H}^1(S(u) \setminus \emptyset) = 1 \ne 0$. -/
theorem griffithTotalEnergy_planarHalfSpaceJump_empty_eq_top
    (W : EuclideanSpace ℝ (Fin 2) → ℝ) (κ : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞)
    {c : ℝ} (hc : c ≠ 0) :
    griffithTotalEnergy unitSquareOpens W κ (planarHalfSpaceJump c) ∅ = ⊤ := by
  apply griffithTotalEnergy_of_incompatible
  rw [Set.sdiff_empty, approxJumpSet_unitSquareOpens_planarHalfSpaceJump hc,
    ← midlineCrackSet_def, hausdorffMeasure_midlineCrackSet]
  exact one_ne_zero

/-- On the compatible midline crack $\Gamma_{\mathrm{mid}}$, a nonzero Mode-III jump displacement
has exact Griffith total energy equal to the constant fracture toughness $\kappa_0$. -/
theorem griffithTotalEnergy_planarHalfSpaceJump_midlineCrackSet (mu : ℝ) {κ₀ : ℝ≥0∞}
    {c : ℝ} (hc : c ≠ 0) :
    griffithTotalEnergy unitSquareOpens (fun g ↦ (mu / 2) * ‖g‖ ^ 2) (fun _ ↦ κ₀)
        (planarHalfSpaceJump c) midlineCrackSet = κ₀ := by
  have hcompat :
      μH[1] (approxJumpSet unitSquareOpens (planarHalfSpaceJump c) \ midlineCrackSet) = 0 := by
    rw [approxJumpSet_unitSquareOpens_planarHalfSpaceJump hc, midlineCrackSet_def, Set.sdiff_self,
      measure_empty]
  rw [griffithTotalEnergy_of_compatible hcompat, ← antiPlaneBulkEnergy_def,
    antiPlaneBulkEnergy_unitSquareOpens_planarHalfSpaceJump, zero_add, griffithSurfaceEnergy_const,
    hausdorffMeasure_midlineCrackSet, mul_one]

theorem griffithTotalEnergy_planarHalfSpaceJump_midlineCrackSet_pos (mu : ℝ) {κ₀ : ℝ≥0∞}
    (hκ₀ : 0 < κ₀) {c : ℝ} (hc : c ≠ 0) :
    0 < griffithTotalEnergy unitSquareOpens (fun g ↦ (mu / 2) * ‖g‖ ^ 2) (fun _ ↦ κ₀)
      (planarHalfSpaceJump c) midlineCrackSet := by
  rwa [griffithTotalEnergy_planarHalfSpaceJump_midlineCrackSet mu hc]

/-- Top boundary edge $\Gamma_3 = [0, 1] \times \{1\}$ of the unit square where opposing Mode-III
anti-plane shear displacements are prescribed. -/
def unitSquareTopBoundary : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc 0 1 ∧ x 1 = 1}

theorem unitSquareTopBoundary_def :
    unitSquareTopBoundary = {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc 0 1 ∧ x 1 = 1} := by rfl

@[simp, grind =]
theorem mem_unitSquareTopBoundary_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ unitSquareTopBoundary ↔ x 0 ∈ Set.Icc 0 1 ∧ x 1 = 1 := by rfl

private lemma unitSquareTopBoundary_subset_closure :
    unitSquareTopBoundary ⊆ closure (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro x ⟨⟨hx0, hx1⟩, hy⟩
  refine Metric.mem_closure_iff.mpr fun r hr ↦ ?_
  let δ : ℝ := min (r / 4) (1 / 4)
  have hδ : 0 < δ := by positivity
  let z0 : ℝ := if x 0 ≤ 1 / 2 then x 0 + δ else x 0 - δ
  let z : EuclideanSpace ℝ (Fin 2) := toLp 2 ![z0, 1 - δ]
  refine ⟨z, ?_, ?_⟩
  · rw [mem_unitSquareOpens_coe_iff]
    have hz0 : z 0 = z0 := rfl
    have hz1 : z 1 = 1 - δ := rfl
    rw [hz0, hz1]; dsimp only [z0]
    split_ifs with hle <;> refine ⟨⟨by linarith [min_le_right (r / 4) (1 / 4)],
      by linarith [min_le_right (r / 4) (1 / 4)]⟩,
      ⟨by linarith [min_le_right (r / 4) (1 / 4)], by linarith⟩⟩
  · rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    have hd0 : dist (x 0) (z 0) = δ := by
      change |x 0 - z0| = δ; dsimp only [z0]
      split_ifs
      · rw [show x 0 - (x 0 + δ) = -δ by ring, abs_neg, abs_of_pos hδ]
      · rw [show x 0 - (x 0 - δ) = δ by ring, abs_of_pos hδ]
    have hd1 : dist (x 1) (z 1) = δ := by
      change |x 1 - (1 - δ)| = δ; rw [hy, show (1 : ℝ) - (1 - δ) = δ by ring, abs_of_pos hδ]
    rw [hd0, hd1, ← Real.sqrt_lt_sqrt_iff (by positivity)]
    have hlt : δ ^ 2 + δ ^ 2 < r ^ 2 := by nlinarith [min_le_left (r / 4) (1 / 4)]
    simpa [Real.sqrt_sq hr.le] using Real.sqrt_lt_sqrt (by positivity) hlt

private def topEdgeEmbed (s : ℝ) : EuclideanSpace ℝ (Fin 2) := toLp 2 ![s, 1]

private lemma isometry_topEdgeEmbed : Isometry topEdgeEmbed := by
  refine Isometry.of_dist_eq fun s t ↦ ?_
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  have h0 : dist (topEdgeEmbed s 0) (topEdgeEmbed t 0) = dist s t := rfl
  have h1 : dist (topEdgeEmbed s 1) (topEdgeEmbed t 1) = 0 := dist_self (1 : ℝ)
  rw [h0, h1]; simp [Real.sqrt_sq dist_nonneg]

/-- The Mode-III jump field `planarHalfSpaceJump c` belongs to `admissibleAntiPlaneClass` on the
top boundary `unitSquareTopBoundary` under its own opposing Mode-III Dirichlet trace $\mp c$. -/
theorem planarHalfSpaceJump_mem_admissibleAntiPlaneClass_unitSquareTopBoundary (c : ℝ) :
    planarHalfSpaceJump c ∈
      admissibleAntiPlaneClass unitSquareOpens unitSquareTopBoundary (planarHalfSpaceJump c) := by
  refine ⟨memPlanarSBV_unitSquareOpens_planarHalfSpaceJump c, ?_⟩
  have hsub : {x ∈ unitSquareTopBoundary |
      ¬ HasInteriorPlanarApproxLimitAt unitSquareOpens (planarHalfSpaceJump c) x
          (planarHalfSpaceJump c x)} ⊆ {toLp 2 ![1 / 2, 1]} := by
    intro x ⟨hxB, hnot⟩
    by_cases hne : x 0 ≠ 1 / 2
    · exact (hnot (hasInteriorPlanarApproxLimitAt_of_continuousWithinAt
        (unitSquareTopBoundary_subset_closure hxB)
        (continuousAt_planarHalfSpaceJump_of_ne c hne).continuousWithinAt)).elim
    · push Not at hne
      rw [Set.mem_singleton_iff]
      ext i; fin_cases i
      · exact hne
      · exact hxB.2
  have := Measure.nullSingletonClass_hausdorff (EuclideanSpace ℝ (Fin 2)) zero_lt_one
  exact nonpos_iff_eq_zero.mp ((measure_mono hsub).trans_eq (measure_singleton _))

/-- Boundary-trace non-triviality: for every nonzero Mode-III shear load $c \ne 0$, no field equal
$\mathcal{L}^2$-a.e. on `unitSquareOpens` to a constant $c_0$ (in particular, no zero-interior
extension $u_{\mathrm{triv}}$) belongs to `admissibleAntiPlaneClass` on `unitSquareTopBoundary`. -/
theorem ae_const_notMem_admissibleAntiPlaneClass_unitSquareTopBoundary
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {c c₀ : ℝ} (hc : c ≠ 0)
    (hu : u =ᵐ[volume.restrict (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2)))] fun _ ↦ c₀) :
    u ∉ admissibleAntiPlaneClass unitSquareOpens unitSquareTopBoundary (planarHalfSpaceJump c) := by
  rw [admissibleAntiPlaneClass_congr_ae hu]
  rintro ⟨_, hnull⟩
  have hseg (a b : ℝ) (hab : a < b) (ha : 0 ≤ a) (hb : b ≤ 1)
      (hval : ∀ s ∈ Set.Ioo a b, planarHalfSpaceJump c (topEdgeEmbed s) ≠ c₀) : False := by
    have hpos : μH[1] (topEdgeEmbed '' Set.Ioo a b) ≠ 0 := by
      rw [isometry_topEdgeEmbed.hausdorffMeasure_image (Or.inl zero_le_one),
        MeasureTheory.hausdorffMeasure_real, Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
    refine hpos (nonpos_iff_eq_zero.mp ((measure_mono ?_).trans_eq hnull))
    rintro _ ⟨s, hs, rfl⟩
    have hxB : topEdgeEmbed s ∈ unitSquareTopBoundary :=
      ⟨⟨ha.trans hs.1.le, hs.2.le.trans hb⟩, rfl⟩
    refine ⟨hxB, fun hlim ↦ hval s hs ?_⟩
    exact hlim.unique (hasInteriorPlanarApproxLimitAt_of_continuousWithinAt
      (unitSquareTopBoundary_subset_closure hxB) continuousWithinAt_const)
  by_cases hL : c₀ = -c
  · have hc0_ne : c ≠ c₀ := by rw [hL]; intro heq; exact hc (by linarith)
    exact hseg (1 / 2) 1 (by norm_num) (by norm_num) le_rfl fun s hs ↦ by
      rw [planarHalfSpaceJump_of_ge c hs.1.le]; exact hc0_ne
  · exact hseg 0 (1 / 2) (by norm_num) le_rfl (by norm_num) fun s hs ↦ by
      rw [planarHalfSpaceJump_of_lt c hs.2]; exact Ne.symm hL

end Papers.arxiv_2506_12360
end
end
