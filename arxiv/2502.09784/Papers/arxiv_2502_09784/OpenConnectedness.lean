module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Douglas S. Bridges,
"On the Constructive Theory of Jordan Curves", arXiv:2502.09784 (v1),
https://arxiv.org/abs/2502.09784. Original paper copyright (c) 14 February 2025
Douglas S. Bridges, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of CC BY 4.0; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2502_09784.MetricComplements
public import Papers.arxiv_2502_09784.ParamJordanCurves

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.RCLike.Lemmas

/-!
# Open-Set Regularity, Homotopies, and Connectedness (`arXiv:2502.09784v1`)

Bishop-style local compactness, open-set Bishop continuity and differentiability, bounded-away
sets, paths in compact/open sets, homotopies, and open-set connectedness from Section 2 of
Douglas S. Bridges, *On the Constructive Theory of Jordan Curves* (`arXiv:2502.09784v1`), proved
under standard Lean axioms on canonical `Mathlib` and `TauCeti` carriers.

## Main declarations

- **Local compactness**: `IsBishopLocallyCompact`, `isBishopLocallyCompact_of_isClosed`.
- **Open-set regularity**: `IsBishopContinuousOnOpen`,
  `isBishopContinuousOnOpen_iff_continuousOn`,
  `IsBishopContinuousOnOpen.uniformContinuousOn_of_totallyBounded`,
  `IsBishopDifferentiableOnOpenWith`, `IsBishopDifferentiableOnOpen`,
  `IsBishopDifferentiableOnOpen.differentiableOn`, `isBishopDifferentiableOnOpen_complex_iff`.
- **Bounded-away sets and paths**: `BoundedAwayFrom`, `PointBoundedAwayFrom`,
  `PathLiesInCompact`, `PathLiesInOpen`, `pathLiesInOpen_iff_subset`,
  `PathLiesInOpen.exists_boundedAwayFrom`, `IsParamPath.infDist_pathCarrier_pos_iff`,
  `mem_metricCompl_pathCarrier_iff`.
- **Homotopies and connectedness**: `AreHomotopicInCompact`, `AreHomotopicInOpen`,
  `IsNullHomotopicInOpen`, `exists_polygonalPath_of_isOpen_isPreconnected`,
  `IsBishopPathConnectedOpen`, `IsBishopConnectedOpen`, `IsBishopSimplyConnectedOpen`,
  `isBishopPathConnectedOpen_iff_isConnected`, `isBishopConnectedOpen_iff_isConnected`,
  `IsBishopPathConnectedOpen.isBishopConnectedOpen`.

## Source correspondence

- `main.tex` (`arXiv:2502.09784v1`), Section 2:
  - Open-set regularity (lines 276–305), bounded-away sets & `\label{jun06p1}` (lines 390–422),
    homotopies and open-set connectedness (lines 481–526).
-/

public section

noncomputable section

namespace Papers.arxiv_2502_09784

open Filter Metric Set Topology

/-! ### 1. Bishop-style local compactness in pseudometric spaces -/

section LocalCompactness

/-- Bishop-style local compactness of $S \subseteq X$: every bounded subset of $S$ is contained in
a compact subset of $S$. -/
def IsBishopLocallyCompact {X : Type*} [PseudoMetricSpace X] (S : Set X) : Prop :=
  ∀ B : Set X, B ⊆ S → Bornology.IsBounded B → ∃ K : Set X, K ⊆ S ∧ IsCompact K ∧ B ⊆ K

theorem isBishopLocallyCompact_def {X : Type*} [PseudoMetricSpace X] (S : Set X) :
    IsBishopLocallyCompact S ↔
      ∀ B : Set X, B ⊆ S → Bornology.IsBounded B →
        ∃ K : Set X, K ⊆ S ∧ IsCompact K ∧ B ⊆ K := by rfl

@[grind =]
theorem isBishopLocallyCompact_iff {X : Type*} [PseudoMetricSpace X] {S : Set X} :
    IsBishopLocallyCompact S ↔
      ∀ B : Set X, B ⊆ S → Bornology.IsBounded B →
        ∃ K : Set X, K ⊆ S ∧ IsCompact K ∧ B ⊆ K := by rfl

/-- Every closed subset of a proper pseudometric space is Bishop-locally compact. -/
theorem isBishopLocallyCompact_of_isClosed {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    {S : Set X} (hS : IsClosed S) : IsBishopLocallyCompact S :=
  fun B hBS hB ↦ ⟨closure B, closure_minimal hBS hS, hB.isCompact_closure, subset_closure⟩

end LocalCompactness

/-! ### 2. Open-set Bishop continuity and differentiability -/

section OpenRegularity

/-- Bishop continuity of `f : 𝔽 → ℂ` on an open set `U ⊆ 𝔽`: `U` is open and `f` is
Bishop-continuous on every compact set well-contained in `U`. -/
def IsBishopContinuousOnOpen {𝔽 : Type*} [RCLike 𝔽] (f : 𝔽 → ℂ) (U : Set 𝔽) : Prop :=
  IsOpen U ∧ ∀ K : Set 𝔽, IsCompact K → WellContained K U → IsBishopContinuousOnCompact f K

theorem isBishopContinuousOnOpen_def {𝔽 : Type*} [RCLike 𝔽] (f : 𝔽 → ℂ) (U : Set 𝔽) :
    IsBishopContinuousOnOpen f U ↔
      IsOpen U ∧ ∀ K : Set 𝔽, IsCompact K → WellContained K U →
        IsBishopContinuousOnCompact f K := by rfl

@[grind =]
theorem isBishopContinuousOnOpen_iff {𝔽 : Type*} [RCLike 𝔽] {f : 𝔽 → ℂ} {U : Set 𝔽} :
    IsBishopContinuousOnOpen f U ↔
      IsOpen U ∧ ∀ K : Set 𝔽, IsCompact K → WellContained K U →
        IsBishopContinuousOnCompact f K := by rfl

/-- For `𝔽` satisfying `RCLike 𝔽`, Bishop continuity on `U` is equivalent to `IsOpen U ∧
ContinuousOn f U`. -/
theorem isBishopContinuousOnOpen_iff_continuousOn {𝔽 : Type*} [RCLike 𝔽] {f : 𝔽 → ℂ}
    {U : Set 𝔽} : IsBishopContinuousOnOpen f U ↔ IsOpen U ∧ ContinuousOn f U := by
  have : ProperSpace 𝔽 := FiniteDimensional.proper_rclike 𝔽 𝔽
  refine ⟨fun ⟨hU, hK⟩ ↦ ⟨hU, fun z hz ↦ ?_⟩,
    fun ⟨hU, hc⟩ ↦ ⟨hU, fun K hK hKU ↦
      isBishopContinuousOnCompact_iff_continuousOn.mpr ⟨hK, hc.mono hKU.subset⟩⟩⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z hz
  have hsub : Metric.closedBall z (r / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  have hcomp := isCompact_closedBall z (r / 2)
  have hcont := (isBishopContinuousOnCompact_iff.mp
    (hK _ hcomp (wellContained_of_isCompact_isOpen hcomp hU hsub))).2.continuousOn
  exact ((hcont z (Metric.mem_closedBall_self (half_pos hr).le)).continuousAt
    (Metric.closedBall_mem_nhds z (half_pos hr))).continuousWithinAt

/-- If `f` is Bishop-continuous on an open set `U` and `S` is totally bounded with `S ⊂⊂ U`, then
`f` is uniformly continuous on `S`. -/
theorem IsBishopContinuousOnOpen.uniformContinuousOn_of_totallyBounded {𝔽 : Type*} [RCLike 𝔽]
    {f : 𝔽 → ℂ} {U S : Set 𝔽} (hf : IsBishopContinuousOnOpen f U) (hS : TotallyBounded S)
    (hSU : WellContained S U) : UniformContinuousOn f S := by
  have : ProperSpace 𝔽 := FiniteDimensional.proper_rclike 𝔽 𝔽
  obtain ⟨r, hr, hsub⟩ := wellContained_iff.mp hSU
  have hK_comp := isCompact_cthickening_of_totallyBounded hS (r / 2)
  have hK_sub := (Metric.cthickening_mono (half_le_self hr.le) S).trans hsub
  exact (isBishopContinuousOnCompact_iff.mp
    (hf.2 _ hK_comp (wellContained_of_isCompact_isOpen hK_comp hf.1 hK_sub))).2.mono
    (Metric.self_subset_cthickening S)

/-- Bishop differentiability of `f : 𝔽 → ℂ` on an open set `U ⊆ 𝔽` with derivative
`g : 𝔽 → ℂ`. -/
def IsBishopDifferentiableOnOpenWith {𝔽 : Type*} [RCLike 𝔽] [NormedSpace 𝔽 ℂ]
    (f g : 𝔽 → ℂ) (U : Set 𝔽) : Prop :=
  IsBishopContinuousOnOpen g U ∧
    ∀ K : Set 𝔽, IsCompact K → WellContained K U → IsBishopDifferentiableOnCompactWith f g K

/-- Bishop differentiability of `f : 𝔽 → ℂ` on an open set `U ⊆ 𝔽`. -/
def IsBishopDifferentiableOnOpen {𝔽 : Type*} [RCLike 𝔽] [NormedSpace 𝔽 ℂ]
    (f : 𝔽 → ℂ) (U : Set 𝔽) : Prop :=
  ∃ g : 𝔽 → ℂ, IsBishopDifferentiableOnOpenWith f g U

theorem isBishopDifferentiableOnOpenWith_def {𝔽 : Type*} [RCLike 𝔽] [NormedSpace 𝔽 ℂ]
    (f g : 𝔽 → ℂ) (U : Set 𝔽) :
    IsBishopDifferentiableOnOpenWith f g U ↔
      IsBishopContinuousOnOpen g U ∧
        ∀ K : Set 𝔽, IsCompact K → WellContained K U →
          IsBishopDifferentiableOnCompactWith f g K := by rfl

@[grind =]
theorem isBishopDifferentiableOnOpenWith_iff {𝔽 : Type*} [RCLike 𝔽] [NormedSpace 𝔽 ℂ]
    {f g : 𝔽 → ℂ} {U : Set 𝔽} :
    IsBishopDifferentiableOnOpenWith f g U ↔
      IsBishopContinuousOnOpen g U ∧
        ∀ K : Set 𝔽, IsCompact K → WellContained K U →
          IsBishopDifferentiableOnCompactWith f g K := by rfl

theorem isBishopDifferentiableOnOpen_def {𝔽 : Type*} [RCLike 𝔽] [NormedSpace 𝔽 ℂ]
    (f : 𝔽 → ℂ) (U : Set 𝔽) :
    IsBishopDifferentiableOnOpen f U ↔ ∃ g : 𝔽 → ℂ, IsBishopDifferentiableOnOpenWith f g U := by
  rfl

@[grind =]
theorem isBishopDifferentiableOnOpen_iff {𝔽 : Type*} [RCLike 𝔽] [NormedSpace 𝔽 ℂ]
    {f : 𝔽 → ℂ} {U : Set 𝔽} :
    IsBishopDifferentiableOnOpen f U ↔ ∃ g : 𝔽 → ℂ, IsBishopDifferentiableOnOpenWith f g U := by
  rfl

/-- Every function Bishop-differentiable on an open set `U ⊆ 𝔽` is differentiable on `U`. -/
theorem IsBishopDifferentiableOnOpen.differentiableOn {𝔽 : Type*} [RCLike 𝔽] [NormedSpace 𝔽 ℂ]
    {f : 𝔽 → ℂ} {U : Set 𝔽} (hf : IsBishopDifferentiableOnOpen f U) :
    DifferentiableOn 𝔽 f U := by
  have : ProperSpace 𝔽 := FiniteDimensional.proper_rclike 𝔽 𝔽
  obtain ⟨g, hg_cont, hK⟩ := hf
  intro z hz
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hg_cont.1 z hz
  have hsub := (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  have hcomp := isCompact_closedBall z (r / 2)
  have hdiff := hK _ hcomp (wellContained_of_isCompact_isOpen hcomp hg_cont.1 hsub)
  exact ((hdiff.hasDerivWithinAt (Metric.mem_closedBall_self (half_pos hr).le)).hasDerivAt
    (Metric.closedBall_mem_nhds z (half_pos hr))).differentiableAt.differentiableWithinAt

/-- For `f : ℂ → ℂ` and `U : Set ℂ`, Bishop differentiability on `U` is equivalent to `IsOpen U ∧
DifferentiableOn ℂ f U`. -/
theorem isBishopDifferentiableOnOpen_complex_iff {f : ℂ → ℂ} {U : Set ℂ} :
    IsBishopDifferentiableOnOpen f U ↔ IsOpen U ∧ DifferentiableOn ℂ f U := by
  refine ⟨fun hf ↦ ⟨(let ⟨_, hg, _⟩ := hf; hg.1), hf.differentiableOn⟩, fun ⟨hU, hf⟩ ↦ ?_⟩
  have hderiv_cont : ContinuousOn (deriv f) U := (hf.deriv hU).continuousOn
  refine ⟨deriv f, isBishopContinuousOnOpen_iff_continuousOn.mpr ⟨hU, hderiv_cont⟩,
    fun K hK hKU ↦ ?_⟩
  obtain ⟨r, hr, hrsub⟩ := wellContained_iff.mp hKU
  set L : Set ℂ := Metric.cthickening r K
  have hL_uc : UniformContinuousOn (deriv f) L :=
    (isCompact_cthickening_of_isCompact hK r).uniformContinuousOn_of_continuous
      (hderiv_cont.mono hrsub)
  refine isBishopDifferentiableOnCompactWith_iff.mpr
    ⟨hK, hL_uc.mono (Metric.self_subset_cthickening K), fun ε hε ↦ ?_⟩
  obtain ⟨δ₁, hδ₁, huc⟩ := Metric.uniformContinuousOn_iff_le.mp hL_uc ε hε
  refine ⟨min r δ₁, lt_min hr hδ₁, fun ζ hζ z hz hle ↦ ?_⟩
  set δ := min r δ₁
  have hball_sub : Metric.closedBall ζ δ ⊆ L :=
    (Metric.closedBall_subset_closedBall (min_le_left r δ₁)).trans
      (Metric.closedBall_subset_cthickening hζ r)
  let φ : ℂ → ℂ := fun w ↦ f w - (w - ζ) • deriv f ζ
  have hφ_deriv : ∀ w ∈ Metric.closedBall ζ δ,
      HasFDerivWithinAt φ (ContinuousLinearMap.toSpanSingleton ℂ (deriv f w - deriv f ζ))
        (Metric.closedBall ζ δ) w := fun w hw ↦ by
    have hfw : HasDerivAt f (deriv f w) w :=
      (hf.differentiableAt (hU.mem_nhds (hrsub (hball_sub hw)))).hasDerivAt
    have hlin : HasDerivAt (fun u : ℂ ↦ (u - ζ) • deriv f ζ) (deriv f ζ) w := by
      simpa using ((hasDerivAt_id' w).sub_const ζ).smul_const (deriv f ζ)
    exact (hfw.sub hlin).hasFDerivAt.hasFDerivWithinAt
  have hφ_bound : ∀ w ∈ Metric.closedBall ζ δ,
      ‖ContinuousLinearMap.toSpanSingleton ℂ (deriv f w - deriv f ζ)‖ ≤ ε := fun w hw ↦ by
    rw [ContinuousLinearMap.norm_toSpanSingleton]
    have hw_dist : dist w ζ ≤ δ₁ := (Metric.mem_closedBall.mp hw).trans (min_le_right r δ₁)
    simpa only [dist_eq_norm] using
      huc w (hball_sub hw) ζ (Metric.self_subset_cthickening K hζ) hw_dist
  have hmvt := (convex_closedBall ζ δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hφ_deriv hφ_bound (Metric.mem_closedBall_self (lt_min hr hδ₁).le)
    (by rwa [Metric.mem_closedBall, dist_eq_norm])
  have hφ_sub : φ z - φ ζ = f z - f ζ - (z - ζ) • deriv f ζ := by
    simp only [φ, sub_self, zero_smul, sub_zero]; abel
  rwa [hφ_sub] at hmvt

end OpenRegularity

/-! ### 3. Bounded-away sets and paths lying in compact or open sets -/

section BoundedAwayAndPathsInSets

/-- A subset `X ⊆ ℂ` is **bounded away** from `γ` on `[a, b]` by `c` if `0 < c` and
`c ≤ Metric.infDist z (pathCarrier γ a b)` for all `z ∈ X`. -/
def BoundedAwayFrom (X : Set ℂ) (γ : ℝ → ℂ) (a b c : ℝ) : Prop :=
  0 < c ∧ ∀ z ∈ X, c ≤ Metric.infDist z (pathCarrier γ a b)

theorem boundedAwayFrom_def (X : Set ℂ) (γ : ℝ → ℂ) (a b c : ℝ) :
    BoundedAwayFrom X γ a b c ↔
      0 < c ∧ ∀ z ∈ X, c ≤ Metric.infDist z (pathCarrier γ a b) := by rfl

@[simp, grind =]
theorem boundedAwayFrom_iff {X : Set ℂ} {γ : ℝ → ℂ} {a b c : ℝ} :
    BoundedAwayFrom X γ a b c ↔
      0 < c ∧ ∀ z ∈ X, c ≤ Metric.infDist z (pathCarrier γ a b) := by rfl

/-- A point `ζ ∈ ℂ` is **bounded away from** (or **off**) `γ` on `[a, b]` if
`ζ ∈ metricCompl (pathCarrier γ a b)`. -/
def PointBoundedAwayFrom (ζ : ℂ) (γ : ℝ → ℂ) (a b : ℝ) : Prop :=
  ζ ∈ metricCompl (pathCarrier γ a b)

theorem pointBoundedAwayFrom_def (ζ : ℂ) (γ : ℝ → ℂ) (a b : ℝ) :
    PointBoundedAwayFrom ζ γ a b ↔ ζ ∈ metricCompl (pathCarrier γ a b) := by rfl

@[grind =]
theorem pointBoundedAwayFrom_iff {ζ : ℂ} {γ : ℝ → ℂ} {a b : ℝ} :
    PointBoundedAwayFrom ζ γ a b ↔ ζ ∈ metricCompl (pathCarrier γ a b) := by rfl

/-- A set bounded away from a path `γ` lies in the metric complement of `pathCarrier γ a b`. -/
theorem BoundedAwayFrom.subset_metricCompl {X : Set ℂ} {γ : ℝ → ℂ} {a b c : ℝ}
    (h : BoundedAwayFrom X γ a b c) : X ⊆ metricCompl (pathCarrier γ a b) := by
  intro z hz
  rcases (pathCarrier γ a b).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, metricCompl_empty]; trivial
  · exact (mem_metricCompl_iff_infDist_pos hne).mpr (lt_of_lt_of_le h.1 (h.2 z hz))

/-- A path `γ` on `[a, b]` **lies in** a compact set `S ⊆ ℂ` if `IsParamPath γ a b`,
`IsCompact S`, and `pathCarrier γ a b ⊆ S`. -/
def PathLiesInCompact (γ : ℝ → ℂ) (a b : ℝ) (S : Set ℂ) : Prop :=
  IsParamPath γ a b ∧ IsCompact S ∧ pathCarrier γ a b ⊆ S

theorem pathLiesInCompact_def (γ : ℝ → ℂ) (a b : ℝ) (S : Set ℂ) :
    PathLiesInCompact γ a b S ↔ IsParamPath γ a b ∧ IsCompact S ∧ pathCarrier γ a b ⊆ S := by rfl

@[grind =]
theorem pathLiesInCompact_iff {γ : ℝ → ℂ} {a b : ℝ} {S : Set ℂ} :
    PathLiesInCompact γ a b S ↔ IsParamPath γ a b ∧ IsCompact S ∧ pathCarrier γ a b ⊆ S := by rfl

/-- A path `γ` on `[a, b]` **lies in** an open set `U ⊆ ℂ` if `IsParamPath γ a b`, `IsOpen U`,
and `pathCarrier γ a b ⊂⊂ U`. -/
def PathLiesInOpen (γ : ℝ → ℂ) (a b : ℝ) (U : Set ℂ) : Prop :=
  IsParamPath γ a b ∧ IsOpen U ∧ WellContained (pathCarrier γ a b) U

theorem pathLiesInOpen_def (γ : ℝ → ℂ) (a b : ℝ) (U : Set ℂ) :
    PathLiesInOpen γ a b U ↔
      IsParamPath γ a b ∧ IsOpen U ∧ WellContained (pathCarrier γ a b) U := by rfl

@[grind =]
theorem pathLiesInOpen_iff {γ : ℝ → ℂ} {a b : ℝ} {U : Set ℂ} :
    PathLiesInOpen γ a b U ↔
      IsParamPath γ a b ∧ IsOpen U ∧ WellContained (pathCarrier γ a b) U := by rfl

/-- Underlying parameterized path of `PathLiesInOpen`. -/
theorem PathLiesInOpen.isParamPath {γ : ℝ → ℂ} {a b : ℝ} {U : Set ℂ}
    (h : PathLiesInOpen γ a b U) : IsParamPath γ a b := h.1

/-- Openness of the target set of `PathLiesInOpen`. -/
theorem PathLiesInOpen.isOpen {γ : ℝ → ℂ} {a b : ℝ} {U : Set ℂ}
    (h : PathLiesInOpen γ a b U) : IsOpen U := h.2.1

/-- Well-containedness of the carrier in the open target set. -/
theorem PathLiesInOpen.wellContained {γ : ℝ → ℂ} {a b : ℝ} {U : Set ℂ}
    (h : PathLiesInOpen γ a b U) : WellContained (pathCarrier γ a b) U := h.2.2

/-- Inclusion of the carrier of a path lying in an open set `U`. -/
theorem PathLiesInOpen.subset {γ : ℝ → ℂ} {a b : ℝ} {U : Set ℂ}
    (h : PathLiesInOpen γ a b U) : pathCarrier γ a b ⊆ U := h.2.2.subset

/-- Because `pathCarrier γ a b` is compact, `PathLiesInOpen γ a b U` holds iff
`IsParamPath γ a b`, `IsOpen U`, and `pathCarrier γ a b ⊆ U`. -/
theorem pathLiesInOpen_iff_subset {γ : ℝ → ℂ} {a b : ℝ} {U : Set ℂ} :
    PathLiesInOpen γ a b U ↔ IsParamPath γ a b ∧ IsOpen U ∧ pathCarrier γ a b ⊆ U :=
  ⟨fun ⟨hγ, hU, hwc⟩ ↦ ⟨hγ, hU, hwc.subset⟩,
    fun ⟨hγ, hU, hsub⟩ ↦
      ⟨hγ, hU, wellContained_of_isCompact_isOpen hγ.isCompact_pathCarrier hU hsub⟩⟩

/-- Every parameterized path lying in `metricCompl (pathCarrier γ a b)` is bounded away from
`γ` by some `r > 0`. -/
theorem PathLiesInOpen.exists_boundedAwayFrom {γ μ : ℝ → ℂ} {a b c d : ℝ}
    (hμ : PathLiesInOpen μ c d (metricCompl (pathCarrier γ a b))) (hγ : IsParamPath γ a b) :
    ∃ r > 0, BoundedAwayFrom (pathCarrier μ c d) γ a b r := by
  obtain ⟨w₀, hw₀, hmin⟩ := hμ.1.isCompact_pathCarrier.exists_isMinOn hμ.1.nonempty_pathCarrier
    (Metric.continuous_infDist_pt (pathCarrier γ a b)).continuousOn
  have hr : 0 < Metric.infDist w₀ (pathCarrier γ a b) :=
    (mem_metricCompl_iff_infDist_pos hγ.nonempty_pathCarrier).mp (hμ.2.2.subset hw₀)
  exact ⟨Metric.infDist w₀ (pathCarrier γ a b), hr, hr, fun w hw ↦ hmin hw⟩

/-- For a parameterized path `γ` on `[a, b]`, `0 < Metric.infDist ζ (pathCarrier γ a b)` iff
`ζ ≠ z` for every `z ∈ pathCarrier γ a b`. -/
theorem IsParamPath.infDist_pathCarrier_pos_iff {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : IsParamPath γ a b) (ζ : ℂ) :
    0 < Metric.infDist ζ (pathCarrier γ a b) ↔ ∀ z ∈ pathCarrier γ a b, ζ ≠ z := by
  rw [← mem_metricCompl_iff_infDist_pos hγ.nonempty_pathCarrier,
    mem_metricCompl_iff_notMem_closure, (isClosed_pathCarrier γ a b).closure_eq]
  exact ⟨fun h z hz heq ↦ h (heq ▸ hz), fun h hζ ↦ h ζ hζ rfl⟩

/-- `ζ ∈ metricCompl (pathCarrier γ a b)` iff `ζ ≠ z` for all `z ∈ pathCarrier γ a b`. -/
theorem mem_metricCompl_pathCarrier_iff {γ : ℝ → ℂ} {a b : ℝ} (ζ : ℂ) :
    ζ ∈ metricCompl (pathCarrier γ a b) ↔ ∀ z ∈ pathCarrier γ a b, ζ ≠ z := by
  rw [mem_metricCompl_iff_notMem_closure, (isClosed_pathCarrier γ a b).closure_eq]
  exact ⟨fun h z hz heq ↦ h (heq ▸ hz), fun h hζ ↦ h ζ hζ rfl⟩

end BoundedAwayAndPathsInSets

/-! ### 4. Homotopies and open-set connectedness -/

section HomotopiesAndConnectedness

/-- Two closed paths `γ₀, γ₁` on `[a, b]` lying in a compact set `K ⊆ ℂ` are **homotopic in `K`**
if there exists a continuous homotopy `σ : [0, 1] × [a, b] → K` through closed paths from `γ₀` to
`γ₁`. -/
def AreHomotopicInCompact (γ₀ γ₁ : ℝ → ℂ) (a b : ℝ) (K : Set ℂ) : Prop :=
  IsClosedParamPath γ₀ a b ∧ IsClosedParamPath γ₁ a b ∧
    PathLiesInCompact γ₀ a b K ∧ PathLiesInCompact γ₁ a b K ∧
    ∃ σ : ℝ × ℝ → ℂ, ContinuousOn σ (Icc 0 1 ×ˢ Icc a b) ∧
      (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b, σ p ∈ K) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, IsClosedParamPath (fun x ↦ σ (t, x)) a b) ∧
      (∀ x ∈ Icc a b, σ (0, x) = γ₀ x) ∧ (∀ x ∈ Icc a b, σ (1, x) = γ₁ x)

theorem areHomotopicInCompact_def (γ₀ γ₁ : ℝ → ℂ) (a b : ℝ) (K : Set ℂ) :
    AreHomotopicInCompact γ₀ γ₁ a b K ↔
      IsClosedParamPath γ₀ a b ∧ IsClosedParamPath γ₁ a b ∧
        PathLiesInCompact γ₀ a b K ∧ PathLiesInCompact γ₁ a b K ∧
        ∃ σ : ℝ × ℝ → ℂ, ContinuousOn σ (Icc 0 1 ×ˢ Icc a b) ∧
          (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b, σ p ∈ K) ∧
          (∀ t ∈ Icc (0 : ℝ) 1, IsClosedParamPath (fun x ↦ σ (t, x)) a b) ∧
          (∀ x ∈ Icc a b, σ (0, x) = γ₀ x) ∧ (∀ x ∈ Icc a b, σ (1, x) = γ₁ x) := by rfl

@[grind =]
theorem areHomotopicInCompact_iff {γ₀ γ₁ : ℝ → ℂ} {a b : ℝ} {K : Set ℂ} :
    AreHomotopicInCompact γ₀ γ₁ a b K ↔
      IsClosedParamPath γ₀ a b ∧ IsClosedParamPath γ₁ a b ∧
        PathLiesInCompact γ₀ a b K ∧ PathLiesInCompact γ₁ a b K ∧
        ∃ σ : ℝ × ℝ → ℂ, ContinuousOn σ (Icc 0 1 ×ˢ Icc a b) ∧
          (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b, σ p ∈ K) ∧
          (∀ t ∈ Icc (0 : ℝ) 1, IsClosedParamPath (fun x ↦ σ (t, x)) a b) ∧
          (∀ x ∈ Icc a b, σ (0, x) = γ₀ x) ∧ (∀ x ∈ Icc a b, σ (1, x) = γ₁ x) := by rfl

/-- Two closed paths `γ₀, γ₁` on `[a, b]` are **homotopic in** an open set `U ⊆ ℂ` if `U` is open
and they are homotopic in some compact set `K ⊂⊂ U`. -/
def AreHomotopicInOpen (γ₀ γ₁ : ℝ → ℂ) (a b : ℝ) (U : Set ℂ) : Prop :=
  IsOpen U ∧ ∃ K : Set ℂ, IsCompact K ∧ WellContained K U ∧
    AreHomotopicInCompact γ₀ γ₁ a b K

theorem areHomotopicInOpen_def (γ₀ γ₁ : ℝ → ℂ) (a b : ℝ) (U : Set ℂ) :
    AreHomotopicInOpen γ₀ γ₁ a b U ↔
      IsOpen U ∧ ∃ K : Set ℂ, IsCompact K ∧ WellContained K U ∧
        AreHomotopicInCompact γ₀ γ₁ a b K := by rfl

@[grind =]
theorem areHomotopicInOpen_iff {γ₀ γ₁ : ℝ → ℂ} {a b : ℝ} {U : Set ℂ} :
    AreHomotopicInOpen γ₀ γ₁ a b U ↔
      IsOpen U ∧ ∃ K : Set ℂ, IsCompact K ∧ WellContained K U ∧
        AreHomotopicInCompact γ₀ γ₁ a b K := by rfl

/-- A closed path `γ` on `[a, b]` is **null-homotopic in** an open set `U ⊆ ℂ` if it is homotopic
in `U` to a constant path. -/
def IsNullHomotopicInOpen (γ : ℝ → ℂ) (a b : ℝ) (U : Set ℂ) : Prop :=
  ∃ c : ℂ, AreHomotopicInOpen γ (fun _ ↦ c) a b U

theorem isNullHomotopicInOpen_def (γ : ℝ → ℂ) (a b : ℝ) (U : Set ℂ) :
    IsNullHomotopicInOpen γ a b U ↔ ∃ c : ℂ, AreHomotopicInOpen γ (fun _ ↦ c) a b U := by rfl

@[simp, grind =]
theorem isNullHomotopicInOpen_iff {γ : ℝ → ℂ} {a b : ℝ} {U : Set ℂ} :
    IsNullHomotopicInOpen γ a b U ↔ ∃ c : ℂ, AreHomotopicInOpen γ (fun _ ↦ c) a b U := by rfl

private theorem append_linPath_polygonal {U : Set ℂ} {z₀ w w' : ℂ} {μ : ℝ → ℂ}
    (hμ : IsPolygonalPath μ 0 1) (hμ₀ : μ 0 = z₀) (hμ₁ : μ 1 = w)
    (hμU : pathCarrier μ 0 1 ⊆ U) (hseg : segment ℝ w w' ⊆ U) :
    ∃ μ' : ℝ → ℂ, IsPolygonalPath μ' 0 1 ∧ μ' 0 = z₀ ∧ μ' 1 = w' ∧
      pathCarrier μ' 0 1 ⊆ U := by
  let ν : ℝ → ℂ := pathSum μ 1 (linPath w w') 0
  have hν_poly : IsPolygonalPath ν 0 2 := by
    have hsum := hμ.pathSum (isPolygonalPath_linPath w w') (by rw [hμ₁, linPath_zero])
    rwa [show (1 : ℝ) + 1 - 0 = 2 by norm_num] at hsum
  have hν_car : pathCarrier ν 0 2 ⊆ U := by
    have hcar := pathCarrier_pathSum (γ₁ := μ) (γ₂ := linPath w w')
      zero_le_one zero_le_one (by rw [hμ₁, linPath_zero])
    rw [show (1 : ℝ) + 1 - 0 = 2 by norm_num, pathCarrier_linPath] at hcar
    exact hcar ▸ union_subset hμU hseg
  let μ' : ℝ → ℂ := ν ∘ affineIntervalMap 0 1 0 2
  have heq : AreEquivalentPaths ν 0 2 μ' 0 1 :=
    areEquivalentPaths_iff.mpr ⟨hν_poly.isParamPath, zero_lt_one, fun _ _ ↦ rfl⟩
  refine ⟨μ', heq.isPolygonalPath_iff.mp hν_poly, ?_, ?_, heq.pathCarrier_eq ▸ hν_car⟩
  · change pathSum μ 1 (linPath w w') 0 (affineIntervalMap 0 1 0 2 0) = z₀
    rw [affineIntervalMap_left, pathSum_apply_of_le zero_le_one, hμ₀]
  · change pathSum μ 1 (linPath w w') 0 (affineIntervalMap 0 1 0 2 1) = w'
    rw [affineIntervalMap_right zero_lt_one, pathSum_apply_of_gt (by norm_num : (1 : ℝ) < 2),
      show (0 : ℝ) + (2 - 1) = 1 by norm_num, linPath_one]

/-- Any two points of an open preconnected subset `U ⊆ ℂ` can be joined by a polygonal path
parameterized on `[0, 1]` lying in `U`. -/
theorem exists_polygonalPath_of_isOpen_isPreconnected {U : Set ℂ} (hU : IsOpen U)
    (hconn : IsPreconnected U) {z₀ z₁ : ℂ} (hz₀ : z₀ ∈ U) (hz₁ : z₁ ∈ U) :
    ∃ μ : ℝ → ℂ, IsPolygonalPath μ 0 1 ∧ μ 0 = z₀ ∧ μ 1 = z₁ ∧ PathLiesInOpen μ 0 1 U := by
  let S : Set ℂ := {w ∈ U | ∃ μ : ℝ → ℂ, IsPolygonalPath μ 0 1 ∧ μ 0 = z₀ ∧ μ 1 = w ∧
    pathCarrier μ 0 1 ⊆ U}
  have hz₀S : z₀ ∈ S :=
    ⟨hz₀, linPath z₀ z₀, isPolygonalPath_linPath z₀ z₀, linPath_zero z₀ z₀, linPath_one z₀ z₀,
      by rw [pathCarrier_linPath, segment_same, singleton_subset_iff]; exact hz₀⟩
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    rintro w ⟨hwU, μ, hμ, hμ₀, hμ₁, hμU⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU w hwU
    refine ⟨r, hr, fun w' hw' ↦ ⟨hball hw', append_linPath_polygonal hμ hμ₀ hμ₁ hμU
      (((convex_ball w r).segment_subset (Metric.mem_ball_self hr) hw').trans hball)⟩⟩
  have hUS_open : IsOpen (U \ S) := by
    rw [Metric.isOpen_iff]
    rintro w ⟨hwU, hwS⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU w hwU
    refine ⟨r, hr, fun w' hw' ↦ ⟨hball hw', fun hw'S ↦ ?_⟩⟩
    obtain ⟨-, μ, hμ, hμ₀, hμ₁, hμU⟩ := hw'S
    exact hwS ⟨hwU, append_linPath_polygonal hμ hμ₀ hμ₁ hμU
      (((convex_ball w r).segment_subset hw' (Metric.mem_ball_self hr)).trans hball)⟩
  have hz₁S : z₁ ∈ S := by
    by_contra hz₁S
    have hcov : U ⊆ S ∪ (U \ S) := fun u hu ↦ by
      by_cases huS : u ∈ S
      · exact Or.inl huS
      · exact Or.inr ⟨hu, huS⟩
    obtain ⟨x, -, hxS, -, hxnotS⟩ := hconn S (U \ S) hS_open hUS_open hcov
      ⟨z₀, hz₀, hz₀S⟩ ⟨z₁, hz₁, hz₁, hz₁S⟩
    exact hxnotS hxS
  obtain ⟨-, μ, hμ, hμ₀, hμ₁, hμU⟩ := hz₁S
  exact ⟨μ, hμ, hμ₀, hμ₁, pathLiesInOpen_iff_subset.mpr ⟨hμ.isParamPath, hU, hμU⟩⟩

/-- An open set `U ⊆ ℂ` is **Bishop path-connected** if any two points of `U` can be joined by a
parameterized path lying in `U`. -/
def IsBishopPathConnectedOpen (U : Set ℂ) : Prop :=
  IsOpen U ∧ ∀ z₀ ∈ U, ∀ z₁ ∈ U,
    ∃ γ : ℝ → ℂ, ∃ a b : ℝ, PathLiesInOpen γ a b U ∧ γ a = z₀ ∧ γ b = z₁

theorem isBishopPathConnectedOpen_def (U : Set ℂ) :
    IsBishopPathConnectedOpen U ↔
      IsOpen U ∧ ∀ z₀ ∈ U, ∀ z₁ ∈ U,
        ∃ γ : ℝ → ℂ, ∃ a b : ℝ, PathLiesInOpen γ a b U ∧ γ a = z₀ ∧ γ b = z₁ := by rfl

@[grind =]
theorem isBishopPathConnectedOpen_iff {U : Set ℂ} :
    IsBishopPathConnectedOpen U ↔
      IsOpen U ∧ ∀ z₀ ∈ U, ∀ z₁ ∈ U,
        ∃ γ : ℝ → ℂ, ∃ a b : ℝ, PathLiesInOpen γ a b U ∧ γ a = z₀ ∧ γ b = z₁ := by rfl

/-- An open set `U ⊆ ℂ` is **Bishop connected** if any two inhabited open subsets `A, B ⊆ U` with
`U = A ∪ B` have nonempty intersection. -/
def IsBishopConnectedOpen (U : Set ℂ) : Prop :=
  IsOpen U ∧ ∀ A B : Set ℂ, IsOpen A → IsOpen B → A ⊆ U → B ⊆ U →
    A.Nonempty → B.Nonempty → U = A ∪ B → (A ∩ B).Nonempty

theorem isBishopConnectedOpen_def (U : Set ℂ) :
    IsBishopConnectedOpen U ↔
      IsOpen U ∧ ∀ A B : Set ℂ, IsOpen A → IsOpen B → A ⊆ U → B ⊆ U →
        A.Nonempty → B.Nonempty → U = A ∪ B → (A ∩ B).Nonempty := by rfl

@[grind =]
theorem isBishopConnectedOpen_iff {U : Set ℂ} :
    IsBishopConnectedOpen U ↔
      IsOpen U ∧ ∀ A B : Set ℂ, IsOpen A → IsOpen B → A ⊆ U → B ⊆ U →
        A.Nonempty → B.Nonempty → U = A ∪ B → (A ∩ B).Nonempty := by rfl

/-- An open set `U ⊆ ℂ` is **Bishop simply connected** if it is Bishop path-connected and every
closed path lying in `U` is null-homotopic in `U`. -/
def IsBishopSimplyConnectedOpen (U : Set ℂ) : Prop :=
  IsBishopPathConnectedOpen U ∧
    ∀ γ : ℝ → ℂ, ∀ a b : ℝ, IsClosedParamPath γ a b → PathLiesInOpen γ a b U →
      IsNullHomotopicInOpen γ a b U

theorem isBishopSimplyConnectedOpen_def (U : Set ℂ) :
    IsBishopSimplyConnectedOpen U ↔
      IsBishopPathConnectedOpen U ∧
        ∀ γ : ℝ → ℂ, ∀ a b : ℝ, IsClosedParamPath γ a b → PathLiesInOpen γ a b U →
          IsNullHomotopicInOpen γ a b U := by rfl

@[grind =]
theorem isBishopSimplyConnectedOpen_iff {U : Set ℂ} :
    IsBishopSimplyConnectedOpen U ↔
      IsBishopPathConnectedOpen U ∧
        ∀ γ : ℝ → ℂ, ∀ a b : ℝ, IsClosedParamPath γ a b → PathLiesInOpen γ a b U →
          IsNullHomotopicInOpen γ a b U := by rfl

/-- Equivalence between `IsBishopPathConnectedOpen U` and `IsOpen U ∧ IsPreconnected U`. -/
theorem isBishopPathConnectedOpen_iff_isPreconnected {U : Set ℂ} :
    IsBishopPathConnectedOpen U ↔ IsOpen U ∧ IsPreconnected U := by
  constructor
  · rintro ⟨hU, hpath⟩
    refine ⟨hU, fun A B hA hB hsub ⟨z₀, hz₀U, hz₀A⟩ ⟨z₁, hz₁U, hz₁B⟩ ↦ ?_⟩
    obtain ⟨γ, a, b, hγU, hγa, hγb⟩ := hpath z₀ hz₀U z₁ hz₁U
    have hpre : IsPreconnected (pathCarrier γ a b) :=
      hγU.1.pathCarrier_eq_image ▸ isPreconnected_Icc.image γ hγU.1.continuousOn
    obtain ⟨z, hz_car, hzAB⟩ := hpre A B hA hB (hγU.2.2.subset.trans hsub)
      ⟨z₀, hγa ▸ mem_pathCarrier_of_mem_Icc (left_mem_Icc.mpr hγU.1.lt.le), hz₀A⟩
      ⟨z₁, hγb ▸ mem_pathCarrier_of_mem_Icc (right_mem_Icc.mpr hγU.1.lt.le), hz₁B⟩
    exact ⟨z, hγU.2.2.subset hz_car, hzAB⟩
  · rintro ⟨hU, hpre⟩
    refine ⟨hU, fun z₀ hz₀ z₁ hz₁ ↦ ?_⟩
    obtain ⟨μ, -, hμ₀, hμ₁, hμU⟩ := exists_polygonalPath_of_isOpen_isPreconnected hU hpre hz₀ hz₁
    exact ⟨μ, 0, 1, hμU, hμ₀, hμ₁⟩

/-- Equivalence between `IsBishopConnectedOpen U` and `IsOpen U ∧ IsPreconnected U`. -/
theorem isBishopConnectedOpen_iff_isPreconnected {U : Set ℂ} :
    IsBishopConnectedOpen U ↔ IsOpen U ∧ IsPreconnected U := by
  constructor
  · rintro ⟨hU, hconn⟩
    refine ⟨hU, fun A B hA hB hsub hUA hUB ↦ ?_⟩
    have hEq : U = (U ∩ A) ∪ (U ∩ B) := by
      ext z
      exact ⟨fun hz ↦ (hsub hz).elim (fun h ↦ Or.inl ⟨hz, h⟩) (fun h ↦ Or.inr ⟨hz, h⟩),
        fun hz ↦ hz.elim And.left And.left⟩
    obtain ⟨z, ⟨hzU, hzA⟩, ⟨-, hzB⟩⟩ :=
      hconn (U ∩ A) (U ∩ B) (hU.inter hA) (hU.inter hB) inter_subset_left inter_subset_left
        hUA hUB hEq
    exact ⟨z, hzU, hzA, hzB⟩
  · rintro ⟨hU, hpre⟩
    refine ⟨hU, fun A B hA hB hAU hBU hAne hBne hEq ↦ ?_⟩
    obtain ⟨z, -, hzAB⟩ := hpre A B hA hB hEq.subset
      (hAne.imp fun x hx ↦ ⟨hAU hx, hx⟩) (hBne.imp fun x hx ↦ ⟨hBU hx, hx⟩)
    exact ⟨z, hzAB⟩

/-- For nonempty `U : Set ℂ`, `IsBishopPathConnectedOpen U ↔ IsOpen U ∧ IsConnected U`. -/
theorem isBishopPathConnectedOpen_iff_isConnected {U : Set ℂ} (hne : U.Nonempty) :
    IsBishopPathConnectedOpen U ↔ IsOpen U ∧ IsConnected U := by
  rw [isBishopPathConnectedOpen_iff_isPreconnected]
  exact ⟨fun ⟨hU, hpre⟩ ↦ ⟨hU, hne, hpre⟩, fun ⟨hU, hconn⟩ ↦ ⟨hU, hconn.isPreconnected⟩⟩

/-- For nonempty `U : Set ℂ`, `IsBishopConnectedOpen U ↔ IsOpen U ∧ IsConnected U`. -/
theorem isBishopConnectedOpen_iff_isConnected {U : Set ℂ} (hne : U.Nonempty) :
    IsBishopConnectedOpen U ↔ IsOpen U ∧ IsConnected U := by
  rw [isBishopConnectedOpen_iff_isPreconnected]
  exact ⟨fun ⟨hU, hpre⟩ ↦ ⟨hU, hne, hpre⟩, fun ⟨hU, hconn⟩ ↦ ⟨hU, hconn.isPreconnected⟩⟩

/-- Every Bishop path-connected open planar set is Bishop connected. -/
theorem IsBishopPathConnectedOpen.isBishopConnectedOpen {U : Set ℂ}
    (hU : IsBishopPathConnectedOpen U) : IsBishopConnectedOpen U :=
  isBishopConnectedOpen_iff_isPreconnected.mpr
    (isBishopPathConnectedOpen_iff_isPreconnected.mp hU)

end HomotopiesAndConnectedness

end Papers.arxiv_2502_09784

end

end
