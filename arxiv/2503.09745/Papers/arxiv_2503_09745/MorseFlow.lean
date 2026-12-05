module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jelena Katić, Darko Milinković,
   "Shadowing property on hyperspace of continua induced by Morse gradient system",
   arXiv:2503.09745v3, https://arxiv.org/abs/2503.09745v3, DOI:
   https://doi.org/10.1016/j.topol.2025.109693. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import TauCeti.Dynamics.Flow.Stable
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.TangentCone.Prod
import Mathlib.Topology.Separation.Regular
import TauCeti.Geometry.Manifold.Morse.GradientFlow
import TauCeti.Geometry.Manifold.Morse.NormalizedChart
import TauCeti.Geometry.Manifold.Morse.Trajectory
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# Negative Morse Gradient Flow, Extremal Basins, and Morse–Smale Condition

This module formalizes Section 2.3 ("Morse gradient systems") of Jelena Katić and Darko
Milinković, *"Shadowing property on hyperspace of continua induced by Morse gradient system"*
(`arXiv:2503.09745`, 2026), on an arbitrary closed boundaryless smooth Riemannian manifold `(M, g)`:

- **Negative gradient flow and time-one map**: constructs `negGradientFlow` and
  `negGradientFlow_timeOne` (`φᵗ` and `f = φ¹` of Eq. (4)), together
  with orbit regularity, fixed-point characterization, strict energy decrease along non-constant
  trajectories, and forward/backward convergence to critical points.
- **Morse–Smale condition**: defines `IsRiemannianMorseSmale` (with `_def` and `_iff`) via
  transverse intersection of unstable and stable manifolds using intrinsic tangent cones
  `TauCeti.mtangentConeAt`, and verifies it whenever all critical indices are extremal (`0` or
  `dim M`).
- **Openness of extremal invariant manifolds**: proves that `W^s(q)` is open when `m_F(q) = 0` and
  `W^u(p)` is open when `m_F(p) = dim M`.

## Main declarations

- `Papers.arxiv_2503_09745.negGradientFlow`: global negative gradient flow `φᵗ`.
- `Papers.arxiv_2503_09745.negGradientFlow_timeOne`: time-one homeomorphism `f = φ¹`.
- `Papers.arxiv_2503_09745.IsRiemannianMorseSmale`: Riemannian Morse–Smale condition.
- `Papers.arxiv_2503_09745.isOpen_stableSet_of_manifoldMorseIndex_eq_zero`: openness of
  `W^s(q)` at index `0`.
- `Papers.arxiv_2503_09745.isOpen_unstableSet_of_manifoldMorseIndex_eq_finrank`: openness of
  `W^u(p)` at index `dim M`.

## Source correspondence

Corresponds to `katic-milinkovic-2nd-revision.tex`:
- Section 2.3 (Eq. (4)): `negGradientFlow`, `negGradientFlow_timeOne`, `IsRiemannianMorseSmale`.
-/

public section

namespace Papers.arxiv_2503_09745

open Bundle Filter Set Topology
open scoped ContDiff Manifold

section GradientFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- The global negative gradient flow $\phi^t$ of a $C^2$ function $F$ on a closed boundaryless
Riemannian manifold, solving $\frac{d}{dt}\phi^t(x) = -\nabla_g F(\phi^t(x))$. -/
noncomputable def negGradientFlow [CompactSpace M] {F : M → ℝ} (hF : ContMDiff I 𝓘(ℝ) 2 F) :
    Flow ℝ M :=
  let _ : IsManifold I 2 M := IsManifold.of_le (WithTop.coe_le_coe.mpr le_top)
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  TauCeti.globalFlow (-TauCeti.Manifold.mgradient I F)
    (TauCeti.Manifold.contMDiff_neg_mgradient_one hF)
    (TauCeti.isCompleteVectorField_of_compactSpace
      (TauCeti.Manifold.contMDiff_neg_mgradient_one hF))

/-- The time-one map $f = \phi^1$ of the negative gradient flow as a homeomorphism
$M \simeq_t M$. -/
noncomputable def negGradientFlow_timeOne [CompactSpace M] {F : M → ℝ}
    (hF : ContMDiff I 𝓘(ℝ) 2 F) : M ≃ₜ M :=
  (negGradientFlow I hF).toHomeomorph (1 : ℝ)

variable {I}

/-- Evaluating `negGradientFlow` agrees with `maximalIntegralCurve (-mgradient I F)`. -/
theorem negGradientFlow_apply [CompactSpace M] {F : M → ℝ} (hF : ContMDiff I 𝓘(ℝ) 2 F)
    (t : ℝ) (x : M) :
    negGradientFlow I hF t x = maximalIntegralCurve (-TauCeti.Manifold.mgradient I F) x t := by
  let _ : IsManifold I 2 M := IsManifold.of_le (WithTop.coe_le_coe.mpr le_top)
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  rw [negGradientFlow]
  exact TauCeti.globalFlow_apply _ _ t x

/-- Evaluating `negGradientFlow_timeOne` is `negGradientFlow I hF 1`. -/
@[simp]
theorem negGradientFlow_timeOne_apply [CompactSpace M] {F : M → ℝ}
    (hF : ContMDiff I 𝓘(ℝ) 2 F) (x : M) :
    negGradientFlow_timeOne I hF x = negGradientFlow I hF 1 x := by
  rw [negGradientFlow_timeOne, Flow.toHomeomorph_apply]

/-- Every orbit $t \mapsto \phi^t(x)$ of `negGradientFlow` is an integral curve of `-grad F`. -/
theorem isMIntegralCurve_negGradientFlow [CompactSpace M] {F : M → ℝ}
    (hF : ContMDiff I 𝓘(ℝ) 2 F) (x : M) :
    IsMIntegralCurve (fun t ↦ negGradientFlow I hF t x) (-TauCeti.Manifold.mgradient I F) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (WithTop.coe_le_coe.mpr le_top)
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  rw [negGradientFlow]
  exact TauCeti.isMIntegralCurve_globalFlow _ _ x

/-- Every orbit $t \mapsto \phi^t(x)$ of `negGradientFlow` is $C^1$. -/
theorem contMDiff_negGradientFlow_orbit [CompactSpace M] {F : M → ℝ}
    (hF : ContMDiff I 𝓘(ℝ) 2 F) (x : M) :
    ContMDiff 𝓘(ℝ) I 1 (fun t ↦ negGradientFlow I hF t x) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (WithTop.coe_le_coe.mpr le_top)
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hcomplete := TauCeti.isCompleteVectorField_of_compactSpace
    (TauCeti.Manifold.contMDiff_neg_mgradient_one hF)
  have h := (TauCeti.contMDiffOn_maximalIntegralCurve_neg_mgradient (I := I) (x := x) hF)
  rw [hcomplete.maximalIntegralCurveInterval_eq_univ x, contMDiffOn_univ] at h
  simpa only [negGradientFlow_apply] using h

/-- A point is stationary for `negGradientFlow` iff it is a critical point of `F`. -/
theorem forall_negGradientFlow_eq_self_iff [CompactSpace M] {F : M → ℝ}
    (hF : ContMDiff I 𝓘(ℝ) 2 F) (x : M) :
    (∀ t : ℝ, negGradientFlow I hF t x = x) ↔ x ∈ TauCeti.criticalPoints I F := by
  let _ : IsManifold I 2 M := IsManifold.of_le (WithTop.coe_le_coe.mpr le_top)
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  rw [negGradientFlow, TauCeti.forall_globalFlow_eq_self_iff, TauCeti.mem_criticalPoints,
    Pi.neg_apply, neg_eq_zero, TauCeti.Manifold.mgradient_eq_zero_iff]

/-- Every critical point of `F` is fixed by the time-one map $f = \phi^1$. -/
theorem negGradientFlow_timeOne_fixed_of_mem_criticalPoints [CompactSpace M] {F : M → ℝ}
    (hF : ContMDiff I 𝓘(ℝ) 2 F) {p : M} (hp : p ∈ TauCeti.criticalPoints I F) :
    negGradientFlow_timeOne I hF p = p := by
  rw [negGradientFlow_timeOne_apply]
  exact (forall_negGradientFlow_eq_self_iff hF p).mpr hp 1

/-- Reversing time in the negative gradient flow of `F` gives the negative gradient flow of `-F`. -/
theorem negGradientFlow_neg_eq_reverse [CompactSpace M] {F : M → ℝ}
    (hF : ContMDiff I 𝓘(ℝ) 2 F) :
    negGradientFlow I hF.neg = (negGradientFlow I hF).reverse := by
  let _ : IsManifold I 2 M := IsManifold.of_le (WithTop.coe_le_coe.mpr le_top)
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  ext t x
  rw [negGradientFlow, Flow.reverse_apply]
  have hcurve : IsMIntegralCurve (fun s ↦ negGradientFlow I hF (-s) x)
      (-TauCeti.Manifold.mgradient I (-F)) := by
    intro s
    have hneg_deriv : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun u : ℝ ↦ -u) s
        (-ContinuousLinearMap.id ℝ ℝ) :=
      (hasFDerivAt_id s).neg.hasMFDerivAt
    have hs := (isMIntegralCurve_negGradientFlow hF x (-s)).comp s hneg_deriv
    have hgrad : -TauCeti.Manifold.mgradient I (-F) = TauCeti.Manifold.mgradient I F := by
      funext y
      simp
    rw [hgrad]
    have hsmul : (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        ((-TauCeti.Manifold.mgradient I F) (negGradientFlow I hF (-s) x))).comp
        (-ContinuousLinearMap.id ℝ ℝ) =
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (TauCeti.Manifold.mgradient I F (negGradientFlow I hF (-s) x)) := by
      ext
      simp [ContinuousLinearMap.smulRight]
    rw [← hsmul]
    exact hs
  have h0 : negGradientFlow I hF (-0) x = x := by simp
  have hres := TauCeti.globalFlow_eq_of_isMIntegralCurve
      (TauCeti.Manifold.contMDiff_neg_mgradient_one hF.neg)
      (TauCeti.isCompleteVectorField_of_compactSpace
        (TauCeti.Manifold.contMDiff_neg_mgradient_one hF.neg)) hcurve t
  simpa only [h0] using hres

/-- `F` is antitone along every orbit of `negGradientFlow`. -/
theorem antitone_comp_negGradientFlow [CompactSpace M] {F : M → ℝ}
    (hF : ContMDiff I 𝓘(ℝ) 2 F) (x : M) :
    Antitone fun t ↦ F (negGradientFlow I hF t x) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (WithTop.coe_le_coe.mpr le_top)
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hcomplete := TauCeti.isCompleteVectorField_of_compactSpace
    (TauCeti.Manifold.contMDiff_neg_mgradient_one hF)
  have hanti := TauCeti.antitoneOn_comp_maximalIntegralCurve_neg_mgradient (I := I) (x := x) hF
  rw [hcomplete.maximalIntegralCurveInterval_eq_univ x, antitoneOn_univ] at hanti
  intro s t hst
  simpa only [negGradientFlow_apply] using hanti hst

/-- `F` is strictly decreasing along any orbit through a non-critical point. -/
theorem strictAnti_comp_negGradientFlow_of_notMem_criticalPoints [CompactSpace M] {F : M → ℝ}
    (hF : ContMDiff I 𝓘(ℝ) 2 F) {x : M} (hx : x ∉ TauCeti.criticalPoints I F) :
    StrictAnti fun t ↦ F (negGradientFlow I hF t x) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (WithTop.coe_le_coe.mpr le_top)
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hcomplete := TauCeti.isCompleteVectorField_of_compactSpace
    (TauCeti.Manifold.contMDiff_neg_mgradient_one hF)
  intro s t hst
  refine lt_of_le_of_ne (antitone_comp_negGradientFlow hF x hst.le) fun heq ↦ ?_
  dsimp only at heq
  have hconst : ∀ u ∈ Icc s t, F (negGradientFlow I hF u x) = F (negGradientFlow I hF s x) :=
    fun u ⟨hsu, hut⟩ ↦ le_antisymm
      (antitone_comp_negGradientFlow hF x hsu)
      (le_of_eq_of_le heq.symm (antitone_comp_negGradientFlow hF x hut))
  set u₀ := (s + t) / 2
  have hu₀ : u₀ ∈ Ioo s t := ⟨by dsimp [u₀]; linarith, by dsimp [u₀]; linarith⟩
  have hcurve_eq : (fun u ↦ F (negGradientFlow I hF u x)) =
      fun u ↦ F (maximalIntegralCurve (-TauCeti.Manifold.mgradient I F) x u) := by
    funext u
    rw [negGradientFlow_apply]
  have hderiv : HasDerivAt (fun u ↦ F (negGradientFlow I hF u x))
      (-‖TauCeti.Manifold.mgradient I F (negGradientFlow I hF u₀ x)‖ ^ 2) u₀ := by
    rw [hcurve_eq, negGradientFlow_apply]
    exact TauCeti.hasDerivAt_comp_maximalIntegralCurve_neg_mgradient (I := I) (x := x) hF
      (hcomplete.mem_maximalIntegralCurveInterval x u₀)
  have hzero : HasDerivAt (fun u ↦ F (negGradientFlow I hF u x)) 0 u₀ :=
    (hasDerivAt_const u₀ (F (negGradientFlow I hF s x))).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Icc_mem_nhds hu₀.1 hu₀.2) hconst)
  have hgrad0 : TauCeti.Manifold.mgradient I F (negGradientFlow I hF u₀ x) = 0 := by
    have := hderiv.unique hzero
    rw [neg_eq_zero, sq_eq_zero_iff, norm_eq_zero] at this
    exact this
  have hcrit : negGradientFlow I hF u₀ x ∈ TauCeti.criticalPoints I F := by
    rwa [TauCeti.mem_criticalPoints, ← TauCeti.Manifold.mgradient_eq_zero_iff]
  have hfix := (forall_negGradientFlow_eq_self_iff hF _).mpr hcrit (-u₀)
  rw [← Flow.map_add, neg_add_cancel, Flow.map_zero_apply] at hfix
  exact hx (hfix ▸ hcrit)

/-- On a closed manifold, every forward negative gradient trajectory of a Morse function
converges to a critical point. -/
theorem exists_tendsto_atTop_negGradientFlow [CompactSpace M] {F : M → ℝ}
    (hF : TauCeti.IsMorse I F) (x : M) :
    ∃ q ∈ TauCeti.criticalPoints I F,
      Tendsto (fun t ↦ negGradientFlow I (hF.contMDiff.of_le (by norm_cast)) t x) atTop (𝓝 q) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (WithTop.coe_le_coe.mpr le_top)
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hF2 : ContMDiff I 𝓘(ℝ) 2 F := hF.contMDiff.of_le (by norm_cast)
  obtain ⟨q, hq, ht⟩ := TauCeti.IsMorse.exists_tendsto_of_isMIntegralCurveOn_neg_mgradient hF
    ((isMIntegralCurve_negGradientFlow hF2 x).isMIntegralCurveOn (Ici 0))
    isCompact_univ (mapsTo_univ _ _)
  exact ⟨q, hq.1, ht⟩

/-- On a closed manifold, every backward negative gradient trajectory of a Morse function
converges to a critical point. -/
theorem exists_tendsto_atBot_negGradientFlow [CompactSpace M] {F : M → ℝ}
    (hF : TauCeti.IsMorse I F) (x : M) :
    ∃ p ∈ TauCeti.criticalPoints I F,
      Tendsto (fun t ↦ negGradientFlow I (hF.contMDiff.of_le (by norm_cast)) t x) atBot (𝓝 p) := by
  have hF2 : ContMDiff I 𝓘(ℝ) 2 F := hF.contMDiff.of_le (by norm_cast)
  obtain ⟨p, hp, ht⟩ := exists_tendsto_atTop_negGradientFlow hF.neg x
  rw [TauCeti.criticalPoints_neg] at hp
  have hrev : (fun t ↦ negGradientFlow I (hF.neg.contMDiff.of_le (by norm_cast)) t x) =
      fun t ↦ negGradientFlow I hF2 (-t) x := by
    funext t
    rw [negGradientFlow_neg_eq_reverse hF2, Flow.reverse_apply]
  rw [hrev] at ht
  exact ⟨p, hp, by simpa only [Function.comp_def, neg_neg] using ht.comp tendsto_neg_atBot_atTop⟩

end GradientFlow

section MorseSmale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- The Riemannian Morse–Smale condition for a $C^2$ function `F` on a closed boundaryless
$C^1$ Riemannian manifold `(M, g)`: for every pair of critical points `p, q` of `F` and every
`y ∈ W^u(p) ∩ W^s(q)`, the tangent cones of `W^u(p)` and `W^s(q)` at `y` span the model tangent
space `E`. -/
def IsRiemannianMorseSmale [CompactSpace M] {F : M → ℝ} (hF : ContMDiff I 𝓘(ℝ) 2 F) : Prop :=
  ∀ ⦃p q y : M⦄, p ∈ TauCeti.criticalPoints I F → q ∈ TauCeti.criticalPoints I F →
    y ∈ (negGradientFlow I hF).unstableSet p ∩ (negGradientFlow I hF).stableSet q →
    Submodule.span ℝ
        (TauCeti.mtangentConeAt I ((negGradientFlow I hF).unstableSet p) y) ⊔
      Submodule.span ℝ
        (TauCeti.mtangentConeAt I ((negGradientFlow I hF).stableSet q) y) = ⊤

/-- Definitional unfolding of `IsRiemannianMorseSmale`. -/
lemma isRiemannianMorseSmale_def [CompactSpace M] {F : M → ℝ}
    (hF : ContMDiff I 𝓘(ℝ) 2 F) :
    IsRiemannianMorseSmale I hF ↔
      ∀ ⦃p q y : M⦄, p ∈ TauCeti.criticalPoints I F → q ∈ TauCeti.criticalPoints I F →
        y ∈ (negGradientFlow I hF).unstableSet p ∩ (negGradientFlow I hF).stableSet q →
        Submodule.span ℝ
            (TauCeti.mtangentConeAt I ((negGradientFlow I hF).unstableSet p) y) ⊔
          Submodule.span ℝ
            (TauCeti.mtangentConeAt I ((negGradientFlow I hF).stableSet q) y) = ⊤ :=
  Iff.rfl

/-- Characterization of `IsRiemannianMorseSmale`. -/
@[simp]
theorem isRiemannianMorseSmale_iff [CompactSpace M] {F : M → ℝ}
    (hF : ContMDiff I 𝓘(ℝ) 2 F) :
    IsRiemannianMorseSmale I hF ↔
      ∀ ⦃p q y : M⦄, p ∈ TauCeti.criticalPoints I F → q ∈ TauCeti.criticalPoints I F →
        y ∈ (negGradientFlow I hF).unstableSet p ∩ (negGradientFlow I hF).stableSet q →
        Submodule.span ℝ
            (TauCeti.mtangentConeAt I ((negGradientFlow I hF).unstableSet p) y) ⊔
          Submodule.span ℝ
            (TauCeti.mtangentConeAt I ((negGradientFlow I hF).stableSet q) y) = ⊤ :=
  Iff.rfl

end MorseSmale

section ExtremalOpen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
private lemma mem_tangentConeAt_span_univ_of_mem_nhds {s : Set M} {y : M} (hs : s ∈ 𝓝 y) :
    Submodule.span ℝ (TauCeti.mtangentConeAt I s y) = ⊤ := by
  rw [TauCeti.mtangentConeAt_def]
  have hev : ((extChartAt I y).symm ⁻¹' s ∩ range I) ∈ 𝓝 (extChartAt I y y) := by
    rw [I.range_eq_univ, inter_univ]
    have hcont := (continuousAt_extChartAt_symm (I := I) y).tendsto
    rw [extChartAt_to_inv] at hcont
    exact hcont hs
  rw [tangentConeAt_of_mem_nhds hev]
  exact Submodule.span_univ

/-- For a Morse function on a closed manifold, the stable set $W^s(q)$ of any critical point of
index $0$ is open in $M$. -/
theorem isOpen_stableSet_of_manifoldMorseIndex_eq_zero [CompactSpace M] {F : M → ℝ}
    (hF : TauCeti.IsMorse I F) {q : M} (hq : q ∈ TauCeti.criticalPoints I F)
    (hidx : TauCeti.manifoldMorseIndex I F q = 0) :
    IsOpen ((negGradientFlow I (hF.contMDiff.of_le (by norm_cast))).stableSet q) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (WithTop.coe_le_coe.mpr le_top)
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hF2 : ContMDiff I 𝓘(ℝ) 2 F := hF.contMDiff.of_le (by norm_cast)
  set φ := negGradientFlow I hF2
  have hmin := (hF.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints hq)
    |>.eventually_lt_of_manifoldMorseIndex_eq_zero
      (Filter.Eventually.of_forall fun y ↦ hF.contMDiff y) hidx
  have hiso := hF.eventually_eq_of_mem_criticalPoints q
  have hW_nhds : {y : M | (y ≠ q → F q < F y) ∧ (y ∈ TauCeti.criticalPoints I F → y = q)} ∈
      𝓝 q := by
    rw [eventually_nhdsWithin_iff] at hmin
    filter_upwards [hmin, hiso] with y hymin hyiso
    exact ⟨hymin, hyiso⟩
  obtain ⟨W, hW_sub, hW_open, hqW⟩ := mem_nhds_iff.mp hW_nhds
  obtain ⟨K, hK_nhds, hK_closed, hK_sub⟩ := exists_mem_nhds_isClosed_subset (hW_open.mem_nhds hqW)
  obtain ⟨U, hU_sub, hU_open, hqU⟩ := mem_nhds_iff.mp hK_nhds
  have hU_cl : closure U ⊆ K := hK_closed.closure_subset_iff.mpr hU_sub
  have hcl_sub : closure U ⊆ W := hU_cl.trans hK_sub
  have hV_exists : ∃ V : Set M, IsOpen V ∧ q ∈ V ∧ V ⊆ U ∧
      ∀ x ∈ V, ∀ t : ℝ, 0 ≤ t → φ t x ∈ U := by
    by_cases hfr : (frontier U).Nonempty
    · obtain ⟨z, hz_fr, hz_min⟩ :=
        isClosed_frontier.isCompact.exists_isMinOn hfr hF2.continuous.continuousOn
      have hz_ne : z ≠ q := fun h ↦ by
        have hzq : q ∈ closure U \ interior U := h ▸ hz_fr
        rw [hU_open.interior_eq] at hzq
        exact hzq.2 hqU
      have hz_W : z ∈ W := hcl_sub (frontier_subset_closure hz_fr)
      have hqz : F q < F z := (hW_sub hz_W).1 hz_ne
      let V : Set M := U ∩ {y : M | F y < F z}
      refine ⟨V, hU_open.inter (isOpen_lt hF2.continuous continuous_const), ⟨hqU, hqz⟩,
        inter_subset_left, fun x hx t ht ↦ ?_⟩
      let O : Set ℝ := (fun s : ℝ ↦ φ s x) ⁻¹' U
      let D : Set ℝ := ((fun s : ℝ ↦ φ s x) ⁻¹' closure U)ᶜ
      have hO_open : IsOpen O :=
        hU_open.preimage (φ.continuous continuous_id continuous_const)
      have hD_open : IsOpen D :=
        (isClosed_closure.preimage (φ.continuous continuous_id continuous_const)).isOpen_compl
      have hOD_disj : Disjoint O D :=
        Set.disjoint_left.mpr fun _ hsO hsD ↦ hsD (subset_closure hsO)
      have hIci_sub : Ici (0 : ℝ) ⊆ O ∪ D := by
        intro s hs0
        by_cases hscl : φ s x ∈ closure U
        · refine Or.inl ?_
          by_contra hnot
          have hs_fr : φ s x ∈ frontier U := ⟨hscl, by rwa [hU_open.interior_eq]⟩
          have hle1 : F z ≤ F (φ s x) := hz_min hs_fr
          have hle2 : F (φ s x) ≤ F x :=
            (antitone_comp_negGradientFlow hF2 x hs0).trans_eq (by simp)
          exact not_lt_of_ge (hle1.trans hle2) hx.2
        · exact Or.inr hscl
      have h0_mem : (0 : ℝ) ∈ Ici (0 : ℝ) ∩ O := ⟨le_rfl, by simpa [O, φ] using hx.1⟩
      have hsub := isPreconnected_Ici.subset_left_of_subset_union hO_open hD_open hOD_disj
        hIci_sub ⟨0, h0_mem⟩
      exact hsub ht
    · rw [not_nonempty_iff_eq_empty] at hfr
      have hU_clopen : IsClopen U := by
        refine ⟨?_, hU_open⟩
        rw [← frontier_subset_iff_isClosed, hfr]
        exact empty_subset _
      refine ⟨U, hU_open, hqU, le_rfl, fun x hx t _ ↦ ?_⟩
      have hconn := isConnected_univ.image (fun s : ℝ ↦ φ s x)
        (φ.continuous continuous_id continuous_const).continuousOn
      have hx0 : x ∈ (fun s : ℝ ↦ φ s x) '' univ := ⟨0, mem_univ _, by simp⟩
      have hsub := hconn.isPreconnected.subset_left_of_subset_union hU_clopen.isOpen
        hU_clopen.isClosed.isOpen_compl disjoint_compl_right
        (by rw [union_compl_self]; exact subset_univ _) ⟨x, hx0, hx⟩
      exact hsub ⟨t, mem_univ _, rfl⟩
  obtain ⟨V, hV_open, hqV, hVU, hV_trap⟩ := hV_exists
  have hV_sub : V ⊆ φ.stableSet q := by
    intro x hx
    rw [Flow.mem_stableSet]
    obtain ⟨r, hr, htend⟩ := TauCeti.IsMorse.exists_tendsto_of_isMIntegralCurveOn_neg_mgradient hF
      ((isMIntegralCurve_negGradientFlow hF2 x).isMIntegralCurveOn (Ici 0))
      isClosed_closure.isCompact (fun t ht ↦ subset_closure (hV_trap x hx t ht))
    have hr_W : r ∈ W := hcl_sub hr.2
    have hr_eq : r = q := (hW_sub hr_W).2 hr.1
    simpa [hr_eq] using htend
  rw [isOpen_iff_forall_mem_open]
  intro y hy
  rw [Flow.mem_stableSet] at hy
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (hy (hV_open.mem_nhds hqV))
  refine ⟨(φ.toHomeomorph T) ⁻¹' V, fun z hz ↦ ?_,
    hV_open.preimage (φ.toHomeomorph T).continuous, hT T le_rfl⟩
  exact (Flow.apply_mem_stableSet_iff φ T).mp (hV_sub hz)

/-- For a Morse function on a closed manifold, the unstable set $W^u(p)$ of any critical point of
index $\dim M$ is open in $M$. -/
theorem isOpen_unstableSet_of_manifoldMorseIndex_eq_finrank [CompactSpace M] {F : M → ℝ}
    (hF : TauCeti.IsMorse I F) {p : M} (hp : p ∈ TauCeti.criticalPoints I F)
    (hidx : TauCeti.manifoldMorseIndex I F p = Module.finrank ℝ E) :
    IsOpen ((negGradientFlow I (hF.contMDiff.of_le (by norm_cast))).unstableSet p) := by
  have hF2 : ContMDiff I 𝓘(ℝ) 2 F := hF.contMDiff.of_le (by norm_cast)
  have hrev : (negGradientFlow I hF2).unstableSet p =
      (negGradientFlow I (hF.neg.contMDiff.of_le (by norm_cast))).stableSet p := by
    rw [negGradientFlow_neg_eq_reverse hF2, Flow.stableSet_reverse]
  rw [hrev]
  have hp_nd := hF.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints hp
  have hneg_idx : TauCeti.manifoldMorseIndex I (-F) p = 0 := by
    have := hp_nd.manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank
    omega
  exact isOpen_stableSet_of_manifoldMorseIndex_eq_zero hF.neg
    (by rwa [TauCeti.criticalPoints_neg]) hneg_idx

/-- If every critical point of a Morse function on a closed manifold has index `0` or `\dim M`, then
its negative gradient flow satisfies the Riemannian Morse–Smale condition. -/
theorem isRiemannianMorseSmale_of_extremal_indices [CompactSpace M] {F : M → ℝ}
    (hF : TauCeti.IsMorse I F)
    (hind : ∀ x ∈ TauCeti.criticalPoints I F,
      TauCeti.manifoldMorseIndex I F x = 0 ∨
        TauCeti.manifoldMorseIndex I F x = Module.finrank ℝ E) :
    IsRiemannianMorseSmale I (hF.contMDiff.of_le (by norm_cast)) := by
  intro p q y hp hq ⟨hyu, hys⟩
  have hF2 : ContMDiff I 𝓘(ℝ) 2 F := hF.contMDiff.of_le (by norm_cast)
  set φ := negGradientFlow I hF2
  rcases hind p hp with hp0 | hpn
  · rcases hind q hq with hq0 | hqn
    · rw [mem_tangentConeAt_span_univ_of_mem_nhds
        ((isOpen_stableSet_of_manifoldMorseIndex_eq_zero hF hq hq0).mem_nhds hys), sup_top_eq]
    · rcases eq_or_ne (Module.finrank ℝ E) 0 with hdim0 | hdimpos
      · have : Subsingleton E := Module.finrank_zero_iff.mp hdim0
        exact Subsingleton.elim _ _
      · have hpq : p ≠ q := fun h ↦ by
          rw [h] at hp0
          omega
        exfalso
        have hy_eq : y = p := by
          by_contra hyp
          have hlt := (hF.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints hp)
            |>.eventually_lt_of_manifoldMorseIndex_eq_zero
              (Filter.Eventually.of_forall fun z ↦ hF.contMDiff z) hp0
          have hyu_tend : Tendsto (fun t ↦ φ t y) atBot (𝓝 p) := Flow.mem_unstableSet.mp hyu
          have hne_all : ∀ t : ℝ, φ t y ≠ p := fun t htp ↦ by
            have hy_eq_p : y = p := by
              calc y = φ (-t) (φ t y) := by
                    rw [← Flow.map_add, neg_add_cancel, Flow.map_zero_apply]
                _ = φ (-t) p := by rw [htp]
                _ = p := (forall_negGradientFlow_eq_self_iff hF2 p).mpr hp (-t)
            exact hyp hy_eq_p
          have htend := tendsto_nhdsWithin_iff.mpr
            ⟨hyu_tend, Filter.Eventually.of_forall fun t ↦ mem_compl_singleton_iff.mpr (hne_all t)⟩
          obtain ⟨t, ht⟩ := (htend.eventually hlt).exists
          have hle : F (φ t y) ≤ F p := by
            have hanti := antitone_comp_negGradientFlow hF2 y
            exact ge_of_tendsto ((hF2.continuous.continuousAt (x := p)).tendsto.comp hyu_tend)
              ((eventually_le_atBot t).mono fun s hs ↦ hanti hs)
          linarith
        rw [hy_eq, Flow.mem_stableSet] at hys
        have hconst : ∀ t : ℝ, φ t p = p :=
          (forall_negGradientFlow_eq_self_iff hF2 p).mpr hp
        simp only [hconst] at hys
        exact hpq (tendsto_nhds_unique tendsto_const_nhds hys)
  · rw [mem_tangentConeAt_span_univ_of_mem_nhds
      ((isOpen_unstableSet_of_manifoldMorseIndex_eq_finrank hF hp hpn).mem_nhds hyu), top_sup_eq]

end ExtremalOpen

end Papers.arxiv_2503_09745
