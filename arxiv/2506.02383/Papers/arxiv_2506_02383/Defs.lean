module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Rego, C. Rojas, X. Wen, "Rescaled
   topological entropy", arXiv:2506.02383, https://arxiv.org/abs/2506.02383v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.BowenPotential.Pressure
public import PaperLib.Dynamics.Flow.ClosingLemma.FlowboxBump
public import PaperLib.Dynamics.Flow.InvariantSubmanifold
public import Mathlib.Dynamics.TopologicalEntropy.CoverEntropy
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import TauCeti.Dynamics.Flow.ClosedOrbit
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Topology
public import TauCeti.Geometry.Manifold.Flow.Complete
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
public import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Core Definitions for Rescaled Topological Entropy

Formalizes the foundational objects of E. Rego, C. Rojas, and X. Wen, *Rescaled topological
entropy* (`arXiv:2506.02383v1`), on compact connected boundaryless Riemannian manifolds using
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

- `Papers.arxiv_2506_02383.singSet`, `Papers.arxiv_2506_02383.regSet`,
  `Papers.arxiv_2506_02383.levelSet`, `Papers.arxiv_2506_02383.supNorm`,
  `Papers.arxiv_2506_02383.continuous_norm_vecField`,
  `Papers.arxiv_2506_02383.flowOfVecField`: singular locus, regular locus, norm level sets,
  supremum norm, fiber-norm continuity, and complete global flow of a $C^1$ vector field.
- `Papers.arxiv_2506_02383.rescaledBowenDist`, `Papers.arxiv_2506_02383.rescaledBowenBall`,
  `Papers.arxiv_2506_02383.IsRescaledSpanning`,
  `Papers.arxiv_2506_02383.IsRescaledSpanningOn`,
  `Papers.arxiv_2506_02383.rescaledSpanMincard`,
  `Papers.arxiv_2506_02383.rescaledSpanMincardOn`,
  `Papers.arxiv_2506_02383.IsRescaledSepOn`,
  `Papers.arxiv_2506_02383.rescaledSepMaxcardOn`: rescaled Bowen distance, balls, spanning and
  separating predicates, and covering/packing cardinalities in `ℕ∞`.
- `Papers.arxiv_2506_02383.rescaledTopEntropy`, `Papers.arxiv_2506_02383.rescaledTopEntropyOn`,
  `Papers.arxiv_2506_02383.topologicalEntropy`,
  `Papers.arxiv_2506_02383.rescaledMetricEntropy`,
  `Papers.arxiv_2506_02383.rescaledMetricEntropyOn`: rescaled topological entropy $e^*(X)$,
  localized entropy $e^*(X, K)$, classical topological entropy $e(X)$, and rescaled metric entropy.
- `Papers.arxiv_2506_02383.IsRescalingExpansive`, `Papers.arxiv_2506_02383.IsKStarExpansive`,
  `Papers.arxiv_2506_02383.IsRescaledContinuous`,
  `Papers.arxiv_2506_02383.IsRescaledHomeomorph`,
  `Papers.arxiv_2506_02383.IsRescaledConj`,
  `Papers.arxiv_2506_02383.IsDynamicallyIsolatedSing`,
  `Papers.arxiv_2506_02383.periodicOrbitCount`,
  `Papers.arxiv_2506_02383.crSectionTopology`,
  `Papers.arxiv_2506_02383.IsHyperbolicSingularityAt`: expansivity notions, rescaled conjugacy,
  isolated singularities, periodic orbit counts, $C^r$ Whitney section topology, and hyperbolicity.

## Source correspondence

Corresponds to `Rescaled_topological_entropy_arXiv1.tex`
(`arXiv:2506.02383v1`), Section 1, Section 2 (`\label{hit}`, Definition
`\label{dino}`), and Section 3.

## Formalization Notes

- Definition of $k^*$-expansivity (lines 249–250): adds the missing positivity guard `0 < δ` and
  quantifies the unbound variable `s₀` existentially (`∃ s₀ : ℝ`).
- Definition of rescaled $(t, \epsilon, K)$-separating set (line 587): uses the rescaled ball
  `B^*(x, t, ε)` rather than the unrescaled ball `B(x, t, ε)`.
-/

public section

namespace Papers.arxiv_2506_02383

open Bundle Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal Manifold

noncomputable section

section LogGrowth

/-- Normalized logarithmic growth rate `log n / t` in `EReal`, mapping `0` to `0` (guarding
`Real.log 0`) and `⊤` to `⊤` (preventing `ENat.toNat` truncation). -/
def enatLogRate (n : ℕ∞) (t : ℝ) : EReal :=
  match n with
  | ⊤ => ⊤
  | (k : ℕ) => if k = 0 then 0 else ((Real.log k / t : ℝ) : EReal)

/-- Definitional unfolding of `enatLogRate`. -/
lemma enatLogRate_def (n : ℕ∞) (t : ℝ) :
    enatLogRate n t = match n with
      | ⊤ => ⊤
      | (k : ℕ) => if k = 0 then 0 else ((Real.log k / t : ℝ) : EReal) := by
  unfold enatLogRate; rfl

@[simp, grind =] lemma enatLogRate_top (t : ℝ) : enatLogRate ⊤ t = ⊤ := by
  unfold enatLogRate; rfl

@[simp, grind =] lemma enatLogRate_zero (t : ℝ) : enatLogRate 0 t = 0 := by
  unfold enatLogRate; rfl

lemma enatLogRate_coe_of_ne_zero {k : ℕ} (hk : k ≠ 0) (t : ℝ) :
    enatLogRate (k : ℕ∞) t = ((Real.log k / t : ℝ) : EReal) := by
  simp [enatLogRate_def, hk]

lemma enatLogRate_coe_of_pos {k : ℕ} (hk : 0 < k) (t : ℝ) :
    enatLogRate (k : ℕ∞) t = ((Real.log k / t : ℝ) : EReal) :=
  enatLogRate_coe_of_ne_zero hk.ne' t

/-- Nonnegativity of `enatLogRate n t` for positive time `t`. -/
lemma enatLogRate_nonneg {n : ℕ∞} {t : ℝ} (ht : 0 < t) : 0 ≤ enatLogRate n t := by
  cases n with
  | top => simp
  | coe k =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [enatLogRate_coe_of_pos hk, EReal.coe_nonneg]
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      exact div_nonneg (Real.log_nonneg hk1) ht.le

/-- Monotonicity of `enatLogRate · t` in the cardinality argument for `0 < t`. -/
lemma enatLogRate_mono_left {t : ℝ} (ht : 0 < t) : Monotone fun n : ℕ∞ ↦ enatLogRate n t := by
  intro a b hab
  dsimp only
  cases a with
  | top =>
    obtain rfl : b = ⊤ := top_unique hab
    exact le_rfl
  | coe m =>
    cases b with
    | top => simp
    | coe n =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simpa using enatLogRate_nonneg ht
      · have hmn : m ≤ n := by exact_mod_cast hab
        have hn : 0 < n := lt_of_lt_of_le hm hmn
        rw [enatLogRate_coe_of_pos hm, enatLogRate_coe_of_pos hn, EReal.coe_le_coe_iff]
        have hm' : (0 : ℝ) < m := by exact_mod_cast hm
        have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
        exact div_le_div_of_nonneg_right (Real.log_le_log hm' hmn') ht.le

/-- Upper bound `enatLogRate n t ≤ r` from `n ≤ exp (r * t)` when `n ≠ ⊤`. -/
lemma enatLogRate_le_coe {n : ℕ∞} {t r : ℝ} (ht : 0 < t) (hr : 0 ≤ r) (hn_top : n ≠ ⊤)
    (h : (n.toNat : ℝ) ≤ Real.exp (r * t)) : enatLogRate n t ≤ (r : EReal) := by
  cases n with
  | top => exact absurd rfl hn_top
  | coe k =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa using EReal.coe_le_coe_iff.mpr hr
    · rw [enatLogRate_coe_of_pos hk, EReal.coe_le_coe_iff, div_le_iff₀ ht]
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      calc Real.log k ≤ Real.log (Real.exp (r * t)) :=
            Real.log_le_log hk' (by simpa using h)
        _ = r * t := Real.log_exp _

/-- Upper bound `enatLogRate n t ≤ r` from an `ENNReal` exponential bound. -/
lemma enatLogRate_le_coe_of_nonneg {n : ℕ∞} {t r : ℝ} (ht : 0 < t) (hr : 0 ≤ r)
    (h : (n : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (r * t))) : enatLogRate n t ≤ (r : EReal) := by
  cases n with
  | top => simp at h
  | coe k =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa using EReal.coe_le_coe_iff.mpr hr
    · rw [enatLogRate_coe_of_pos hk, EReal.coe_le_coe_iff, div_le_iff₀ ht]
      have h' : (k : ℝ) ≤ Real.exp (r * t) := by
        have h1 : (k : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (r * t)) := by simpa using h
        rw [← ENNReal.ofReal_natCast] at h1
        exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp h1
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      calc Real.log k ≤ Real.log (Real.exp (r * t)) := Real.log_le_log hk' h'
        _ = r * t := Real.log_exp _

end LogGrowth

section LocusDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The singular set `Sing(X) = {x ∈ M | X x = 0}` of a vector field `X`. -/
def singSet (X : (x : M) → TangentSpace I x) : Set M := {x : M | X x = 0}

/-- Definitional unfolding of `singSet`. -/
lemma singSet_def (X : (x : M) → TangentSpace I x) :
    singSet X = {x : M | X x = 0} := by
  unfold singSet; rfl

@[simp, grind =] lemma mem_singSet_iff {X : (x : M) → TangentSpace I x} {x : M} :
    x ∈ singSet X ↔ X x = 0 := by
  unfold singSet; rfl

/-- The regular locus `M^* = M \ Sing(X) = {x ∈ M | X x ≠ 0}` of a vector field `X`. -/
def regSet (X : (x : M) → TangentSpace I x) : Set M := {x : M | X x ≠ 0}

/-- Definitional unfolding of `regSet`. -/
lemma regSet_def (X : (x : M) → TangentSpace I x) :
    regSet X = {x : M | X x ≠ 0} := by
  unfold regSet; rfl

@[simp, grind =] lemma mem_regSet_iff {X : (x : M) → TangentSpace I x} {x : M} :
    x ∈ regSet X ↔ X x ≠ 0 := by
  unfold regSet; rfl

/-- The regular locus is the complement of the singular set. -/
lemma regSet_eq_compl_singSet (X : (x : M) → TangentSpace I x) :
    regSet X = (singSet X)ᶜ := by
  ext x; simp

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Superlevel set `M_δ = {x ∈ M | δ ≤ ‖X x‖}` of a vector field `X`. -/
def levelSet (X : (x : M) → TangentSpace I x) (δ : ℝ) : Set M := {x : M | δ ≤ ‖X x‖}

/-- Definitional unfolding of `levelSet`. -/
lemma levelSet_def (X : (x : M) → TangentSpace I x) (δ : ℝ) :
    levelSet X δ = {x : M | δ ≤ ‖X x‖} := by
  unfold levelSet; rfl

@[simp, grind =] lemma mem_levelSet_iff {X : (x : M) → TangentSpace I x} {δ : ℝ} {x : M} :
    x ∈ levelSet X δ ↔ δ ≤ ‖X x‖ := by
  unfold levelSet; rfl

/-- Any positive superlevel set `M_δ` (`δ > 0`) lies in the regular locus `M^*`. -/
lemma levelSet_subset_regSet {X : (x : M) → TangentSpace I x} {δ : ℝ} (hδ : 0 < δ) :
    levelSet X δ ⊆ regSet X := fun _ hx h0 ↦ by
  rw [mem_levelSet_iff, h0, norm_zero] at hx
  exact absurd hx (not_le_of_gt hδ)

/-- Antitonicity of `levelSet X` in the threshold `δ`. -/
lemma levelSet_antitone (X : (x : M) → TangentSpace I x) : Antitone (levelSet X) :=
  fun _ _ h _ hx ↦ h.trans hx

section ContinuousNormLocus

variable [IsManifold I 1 M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Fiberwise norm continuity for a continuous tangent section. -/
lemma continuous_norm_vecField {X : (x : M) → TangentSpace I x}
    (hX : Continuous (fun x ↦ (⟨x, X x⟩ : TangentBundle I M))) :
    Continuous (fun x ↦ ‖X x‖) :=
  Continuous.norm_bundle (v := X) hX

/-- The singular set of a continuous vector field is closed. -/
lemma isClosed_singSet {X : (x : M) → TangentSpace I x}
    (hX : Continuous (fun x ↦ (⟨x, X x⟩ : TangentBundle I M))) :
    IsClosed (singSet X) := by
  have heq : singSet X = (fun x ↦ ‖X x‖) ⁻¹' {0} := by
    ext x
    simp
  rw [heq]
  exact isClosed_singleton.preimage (continuous_norm_vecField hX)

/-- The regular locus of a continuous vector field is open. -/
lemma isOpen_regSet {X : (x : M) → TangentSpace I x}
    (hX : Continuous (fun x ↦ (⟨x, X x⟩ : TangentBundle I M))) :
    IsOpen (regSet X) := by
  rw [regSet_eq_compl_singSet]
  exact (isClosed_singSet hX).isOpen_compl

/-- Every norm superlevel set `M_δ` of a continuous vector field on a compact manifold is compact.
-/
lemma isCompact_levelSet [CompactSpace M] {X : (x : M) → TangentSpace I x}
    (hX : Continuous (fun x ↦ (⟨x, X x⟩ : TangentBundle I M))) (δ : ℝ) :
    IsCompact (levelSet X δ) :=
  (isClosed_Ici.preimage (continuous_norm_vecField hX)).isCompact

end ContinuousNormLocus

/-- Supremum norm `‖X‖_∞ = ⨆ x : M, ‖X x‖` of a continuous vector field on a compact manifold. -/
def supNorm (X : (x : M) → TangentSpace I x) : ℝ := ⨆ x : M, ‖X x‖

/-- Definitional unfolding of `supNorm`. -/
lemma supNorm_def (X : (x : M) → TangentSpace I x) : supNorm X = ⨆ x : M, ‖X x‖ := by
  unfold supNorm; rfl

section ContinuousSupNorm

variable [IsManifold I 1 M] [CompactSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Pointwise norm bound by `supNorm X` on a compact manifold. -/
lemma norm_le_supNorm {X : (x : M) → TangentSpace I x}
    (hX : Continuous (fun x ↦ (⟨x, X x⟩ : TangentBundle I M))) (x : M) :
    ‖X x‖ ≤ supNorm X := by
  rw [supNorm_def]
  exact le_ciSup (isCompact_range (continuous_norm_vecField hX)).bddAbove x

/-- Positivity of `supNorm X` for a nonzero continuous vector field on a compact manifold. -/
lemma supNorm_pos_of_ne_zero {X : (x : M) → TangentSpace I x}
    (hX : Continuous (fun x ↦ (⟨x, X x⟩ : TangentBundle I M))) (hne : X ≠ 0) :
    0 < supNorm X := by
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hne
  exact (norm_pos_iff.mpr hx₀).trans_le (norm_le_supNorm hX x₀)

/-- Nonemptiness of `levelSet X δ` whenever `δ ≤ supNorm X` and `X ≠ 0`. -/
lemma levelSet_nonempty_of_le_supNorm {X : (x : M) → TangentSpace I x}
    (hX : Continuous (fun x ↦ (⟨x, X x⟩ : TangentBundle I M))) (hne : X ≠ 0)
    {δ : ℝ} (hδ : δ ≤ supNorm X) : (levelSet X δ).Nonempty := by
  obtain ⟨x₀, _⟩ := Function.ne_iff.mp hne
  have _ : Nonempty M := ⟨x₀⟩
  obtain ⟨xm, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuous_norm_vecField hX).continuousOn
  refine ⟨xm, hδ.trans ?_⟩
  rw [supNorm_def]
  exact ciSup_le fun y ↦ hmax (Set.mem_univ y)

end ContinuousSupNorm

end LocusDefs

section FlowDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M]

/-- Complete global flow `φ : Flow ℝ M` generated by a $C^1$ vector field `X` on a compact
boundaryless manifold `M`. -/
def flowOfVecField (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) : Flow ℝ M :=
  TauCeti.globalFlow X hv (TauCeti.isCompleteVectorField_of_compactSpace hv)

/-- Definitional unfolding of `flowOfVecField`. -/
lemma flowOfVecField_def (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) :
    flowOfVecField X hv =
      TauCeti.globalFlow X hv (TauCeti.isCompleteVectorField_of_compactSpace hv) := by
  unfold flowOfVecField; rfl

/-- Every trajectory of `flowOfVecField X hv` is a global integral curve of `X`. -/
lemma isMIntegralCurve_flowOfVecField (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) (x : M) :
    IsMIntegralCurve (fun t ↦ flowOfVecField X hv t x) X := by
  rw [flowOfVecField_def]
  exact TauCeti.isMIntegralCurve_globalFlow hv (TauCeti.isCompleteVectorField_of_compactSpace hv) x

@[simp] lemma flowOfVecField_eq_self_iff (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) (x : M) :
    (∀ t : ℝ, flowOfVecField X hv t x = x) ↔ X x = 0 := by
  rw [flowOfVecField_def]
  exact TauCeti.forall_globalFlow_eq_self_iff hv
    (TauCeti.isCompleteVectorField_of_compactSpace hv) x

/-- Flow invariance of the singular locus `Sing(X)`. -/
lemma flowOfVecField_mem_singSet_iff (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) (t : ℝ) (x : M) :
    flowOfVecField X hv t x ∈ singSet X ↔ x ∈ singSet X := by
  simp only [mem_singSet_iff, ← flowOfVecField_eq_self_iff X hv]
  constructor
  · intro h s
    have hs : flowOfVecField X hv (s - t) (flowOfVecField X hv t x) =
        flowOfVecField X hv t x := h (s - t)
    rw [← Flow.map_add, sub_add_cancel] at hs
    have hx : x = flowOfVecField X hv t x := by
      have h1 := h (-t)
      rwa [← Flow.map_add, neg_add_cancel, Flow.map_zero_apply] at h1
    rw [hs, ← hx]
  · intro h s
    rw [← Flow.map_add, h (s + t), h t]

/-- Flow invariance of the regular locus `M^*`. -/
lemma flowOfVecField_mem_regSet_iff (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) (t : ℝ) (x : M) :
    flowOfVecField X hv t x ∈ regSet X ↔ x ∈ regSet X := by
  simp only [regSet_eq_compl_singSet, mem_compl_iff, flowOfVecField_mem_singSet_iff]

/-- Along any regular orbit `x ∈ M^*`, the vector field norm remains strictly positive. -/
lemma norm_flowOfVecField_pos [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    {x : M} (hx : x ∈ regSet X) (s : ℝ) : 0 < ‖X (flowOfVecField X hv s x)‖ :=
  norm_pos_iff.mpr ((flowOfVecField_mem_regSet_iff X hv s x).mpr hx)

end FlowDefs

section RescaledMetricsAndEntropy

section MetricOnly

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Rescaled dynamical distance `d^*_t(x, y) = sup_{0 ≤ s ≤ t} d(φ_s x, φ_s y) / ‖X(φ_s x)‖`
(intended for `x ∈ regSet X` and `t ≥ 0`, with `Icc 0 (max t 0)` guaranteeing a nonempty domain). -/
def rescaledBowenDist (X : (x : M) → TangentSpace I x) (φ : Flow ℝ M) (t : ℝ) (x y : M) : ℝ :=
  sSup ((fun s : ℝ ↦ dist (φ s x) (φ s y) / ‖X (φ s x)‖) '' Icc 0 (max t 0))

/-- Definitional unfolding of `rescaledBowenDist`. -/
lemma rescaledBowenDist_def (X : (x : M) → TangentSpace I x) (φ : Flow ℝ M) (t : ℝ)
    (x y : M) :
    rescaledBowenDist X φ t x y =
      sSup ((fun s : ℝ ↦ dist (φ s x) (φ s y) / ‖X (φ s x)‖) '' Icc 0 (max t 0)) := by
  unfold rescaledBowenDist; rfl

/-- Nonnegativity of `rescaledBowenDist`. -/
lemma rescaledBowenDist_nonneg (X : (x : M) → TangentSpace I x) (φ : Flow ℝ M) (t : ℝ)
    (x y : M) : 0 ≤ rescaledBowenDist X φ t x y := by
  rw [rescaledBowenDist_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, hEq⟩ ↦ hEq ▸ div_nonneg dist_nonneg (norm_nonneg _)

@[simp, grind =] lemma rescaledBowenDist_self (X : (x : M) → TangentSpace I x) (φ : Flow ℝ M)
    (t : ℝ) (x : M) : rescaledBowenDist X φ t x x = 0 := by
  have hne : (Icc (0 : ℝ) (max t 0)).Nonempty := nonempty_Icc.mpr (le_max_right t 0)
  have himg : (fun s : ℝ ↦ dist (φ s x) (φ s x) / ‖X (φ s x)‖) '' Icc 0 (max t 0) = {0} := by
    simp [dist_self, zero_div, hne.image_const]
  rw [rescaledBowenDist_def, himg, csSup_singleton]

/-- Open rescaled dynamical `(t, ε)`-ball `B^*(x, t, ε) = {y ∈ M | d^*_t(x, y) < ε}`. -/
def rescaledBowenBall (X : (x : M) → TangentSpace I x) (φ : Flow ℝ M)
    (t : ℝ) (x : M) (ε : ℝ) : Set M :=
  {y : M | rescaledBowenDist X φ t x y < ε}

/-- Definitional unfolding of `rescaledBowenBall`. -/
lemma rescaledBowenBall_def (X : (x : M) → TangentSpace I x) (φ : Flow ℝ M)
    (t : ℝ) (x : M) (ε : ℝ) :
    rescaledBowenBall X φ t x ε = {y : M | rescaledBowenDist X φ t x y < ε} := by
  unfold rescaledBowenBall; rfl

@[simp, grind =] lemma mem_rescaledBowenBall_iff {X : (x : M) → TangentSpace I x} {φ : Flow ℝ M}
    {t : ℝ} {x y : M} {ε : ℝ} :
    y ∈ rescaledBowenBall X φ t x ε ↔ rescaledBowenDist X φ t x y < ε := by
  unfold rescaledBowenBall; rfl

/-- A point belongs to its own positive-radius rescaled dynamical ball. -/
lemma self_mem_rescaledBowenBall (X : (x : M) → TangentSpace I x) (φ : Flow ℝ M)
    (t : ℝ) (x : M) {ε : ℝ} (hε : 0 < ε) : x ∈ rescaledBowenBall X φ t x ε := by
  simpa using hε

/-- Monotonicity of `rescaledBowenBall` in the radius `ε`. -/
lemma rescaledBowenBall_mono_radius {X : (x : M) → TangentSpace I x} {φ : Flow ℝ M}
    {t : ℝ} {x : M} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    rescaledBowenBall X φ t x ε₁ ⊆ rescaledBowenBall X φ t x ε₂ :=
  fun _ hy ↦ lt_of_lt_of_le hy hε

/-- A subset `F ⊆ M` is rescaled `(t, ε)`-spanning if `F ⊆ M^*` and `M_ε ⊆ B^*(F, t, ε)`. -/
def IsRescaledSpanning (X : (x : M) → TangentSpace I x) (φ : Flow ℝ M)
    (t ε : ℝ) (F : Set M) : Prop :=
  F ⊆ regSet X ∧ levelSet X ε ⊆ ⋃ x ∈ F, rescaledBowenBall X φ t x ε

/-- Definitional unfolding of `IsRescaledSpanning`. -/
lemma isRescaledSpanning_def (X : (x : M) → TangentSpace I x) (φ : Flow ℝ M)
    (t ε : ℝ) (F : Set M) :
    IsRescaledSpanning X φ t ε F =
      (F ⊆ regSet X ∧ levelSet X ε ⊆ ⋃ x ∈ F, rescaledBowenBall X φ t x ε) := by
  unfold IsRescaledSpanning; rfl

@[simp, grind =] lemma isRescaledSpanning_iff {X : (x : M) → TangentSpace I x} {φ : Flow ℝ M}
    {t ε : ℝ} {F : Set M} :
    IsRescaledSpanning X φ t ε F ↔
      F ⊆ regSet X ∧ levelSet X ε ⊆ ⋃ x ∈ F, rescaledBowenBall X φ t x ε := by
  unfold IsRescaledSpanning; rfl

/-- A subset `F ⊆ M` is rescaled `(t, ε, K)`-spanning if `F ⊆ M^*` and `K ⊆ B^*(F, t, ε)`. -/
def IsRescaledSpanningOn (X : (x : M) → TangentSpace I x) (φ : Flow ℝ M)
    (t ε : ℝ) (K F : Set M) : Prop :=
  F ⊆ regSet X ∧ K ⊆ ⋃ x ∈ F, rescaledBowenBall X φ t x ε

/-- Definitional unfolding of `IsRescaledSpanningOn`. -/
lemma isRescaledSpanningOn_def (X : (x : M) → TangentSpace I x) (φ : Flow ℝ M)
    (t ε : ℝ) (K F : Set M) :
    IsRescaledSpanningOn X φ t ε K F =
      (F ⊆ regSet X ∧ K ⊆ ⋃ x ∈ F, rescaledBowenBall X φ t x ε) := by
  unfold IsRescaledSpanningOn; rfl

@[simp, grind =] lemma isRescaledSpanningOn_iff {X : (x : M) → TangentSpace I x} {φ : Flow ℝ M}
    {t ε : ℝ} {K F : Set M} :
    IsRescaledSpanningOn X φ t ε K F ↔
      F ⊆ regSet X ∧ K ⊆ ⋃ x ∈ F, rescaledBowenBall X φ t x ε := by
  unfold IsRescaledSpanningOn; rfl

/-- Minimal cardinality `R^*(t, ε)` in `ℕ∞` of a finite rescaled `(t, ε)`-spanning set. -/
def rescaledSpanMincard (X : (x : M) → TangentSpace I x) (φ : Flow ℝ M)
    (t ε : ℝ) : ℕ∞ :=
  ⨅ (F : Finset M) (_ : IsRescaledSpanning X φ t ε F), (F.card : ℕ∞)

/-- Definitional unfolding of `rescaledSpanMincard`. -/
lemma rescaledSpanMincard_def (X : (x : M) → TangentSpace I x) (φ : Flow ℝ M)
    (t ε : ℝ) :
    rescaledSpanMincard X φ t ε =
      ⨅ (F : Finset M) (_ : IsRescaledSpanning X φ t ε F), (F.card : ℕ∞) := by
  unfold rescaledSpanMincard; rfl

/-- Cardinality bound for `rescaledSpanMincard`. -/
lemma rescaledSpanMincard_le_card {X : (x : M) → TangentSpace I x} {φ : Flow ℝ M}
    {t ε : ℝ} {F : Finset M} (h : IsRescaledSpanning X φ t ε F) :
    rescaledSpanMincard X φ t ε ≤ F.card := by
  rw [rescaledSpanMincard_def]
  exact iInf₂_le F h

/-- Antitonicity of `rescaledSpanMincard` in the radius `ε`. -/
lemma rescaledSpanMincard_antitone_radius (X : (x : M) → TangentSpace I x)
    (φ : Flow ℝ M) (t : ℝ) :
    Antitone (fun ε : ℝ ↦ rescaledSpanMincard X φ t ε) := by
  intro ε₁ ε₂ hε
  dsimp only
  rw [rescaledSpanMincard_def]
  refine le_iInf₂ fun F hF ↦ rescaledSpanMincard_le_card ?_
  rw [isRescaledSpanning_iff] at hF ⊢
  refine ⟨hF.1, (levelSet_antitone X hε).trans (hF.2.trans ?_)⟩
  exact iUnion₂_mono fun _ _ ↦ rescaledBowenBall_mono_radius hε

/-- Minimal cardinality `R^*(t, ε, K)` in `ℕ∞` of a finite rescaled `(t, ε, K)`-spanning set. -/
def rescaledSpanMincardOn (X : (x : M) → TangentSpace I x) (φ : Flow ℝ M)
    (t ε : ℝ) (K : Set M) : ℕ∞ :=
  ⨅ (F : Finset M) (_ : IsRescaledSpanningOn X φ t ε K F), (F.card : ℕ∞)

/-- Definitional unfolding of `rescaledSpanMincardOn`. -/
lemma rescaledSpanMincardOn_def (X : (x : M) → TangentSpace I x) (φ : Flow ℝ M)
    (t ε : ℝ) (K : Set M) :
    rescaledSpanMincardOn X φ t ε K =
      ⨅ (F : Finset M) (_ : IsRescaledSpanningOn X φ t ε K F), (F.card : ℕ∞) := by
  unfold rescaledSpanMincardOn; rfl

/-- Cardinality bound for `rescaledSpanMincardOn`. -/
lemma rescaledSpanMincardOn_le_card {X : (x : M) → TangentSpace I x} {φ : Flow ℝ M}
    {t ε : ℝ} {K : Set M} {F : Finset M} (h : IsRescaledSpanningOn X φ t ε K F) :
    rescaledSpanMincardOn X φ t ε K ≤ F.card := by
  rw [rescaledSpanMincardOn_def]
  exact iInf₂_le F h

/-- Antitonicity of `rescaledSpanMincardOn` in the radius `ε`. -/
lemma rescaledSpanMincardOn_antitone_radius (X : (x : M) → TangentSpace I x)
    (φ : Flow ℝ M) (t : ℝ) (K : Set M) :
    Antitone (fun ε : ℝ ↦ rescaledSpanMincardOn X φ t ε K) := by
  intro ε₁ ε₂ hε
  dsimp only
  rw [rescaledSpanMincardOn_def]
  refine le_iInf₂ fun F hF ↦ rescaledSpanMincardOn_le_card ?_
  rw [isRescaledSpanningOn_iff] at hF ⊢
  exact ⟨hF.1, hF.2.trans (iUnion₂_mono fun _ _ ↦ rescaledBowenBall_mono_radius hε)⟩

/-- Monotonicity of `rescaledSpanMincardOn` in the covered set `K`. -/
lemma rescaledSpanMincardOn_mono_set (X : (x : M) → TangentSpace I x) (φ : Flow ℝ M)
    (t ε : ℝ) {K₁ K₂ : Set M} (hK : K₁ ⊆ K₂) :
    rescaledSpanMincardOn X φ t ε K₁ ≤ rescaledSpanMincardOn X φ t ε K₂ := by
  rw [rescaledSpanMincardOn_def]
  refine le_iInf₂ fun _ hF ↦ rescaledSpanMincardOn_le_card ?_
  rw [isRescaledSpanningOn_iff] at hF ⊢
  exact ⟨hF.1, hK.trans hF.2⟩

/-- Rescaled `(t, ε, K)`-separating set `E`: `E ⊆ K` and `B^*(x, t, ε) ∩ E = {x}` for all
`x ∈ E`. Uses the rescaled ball `B^*` (correcting the unrescaled ball typo on line 587). -/
def IsRescaledSepOn (X : (x : M) → TangentSpace I x) (φ : Flow ℝ M)
    (t ε : ℝ) (K E : Set M) : Prop :=
  E ⊆ K ∧ ∀ x ∈ E, rescaledBowenBall X φ t x ε ∩ E = {x}

/-- Definitional unfolding of `IsRescaledSepOn`. -/
lemma isRescaledSepOn_def (X : (x : M) → TangentSpace I x) (φ : Flow ℝ M)
    (t ε : ℝ) (K E : Set M) :
    IsRescaledSepOn X φ t ε K E =
      (E ⊆ K ∧ ∀ x ∈ E, rescaledBowenBall X φ t x ε ∩ E = {x}) := by
  unfold IsRescaledSepOn; rfl

@[simp, grind =] lemma isRescaledSepOn_iff {X : (x : M) → TangentSpace I x} {φ : Flow ℝ M}
    {t ε : ℝ} {K E : Set M} :
    IsRescaledSepOn X φ t ε K E ↔
      E ⊆ K ∧ ∀ x ∈ E, rescaledBowenBall X φ t x ε ∩ E = {x} := by
  unfold IsRescaledSepOn; rfl

/-- Pairwise distance characterization of rescaled separating sets for `ε > 0`. -/
lemma isRescaledSepOn_iff_pairwise {X : (x : M) → TangentSpace I x} {φ : Flow ℝ M}
    {t ε : ℝ} (hε : 0 < ε) {K E : Set M} :
    IsRescaledSepOn X φ t ε K E ↔
      E ⊆ K ∧ E.Pairwise (fun x y ↦ ε ≤ rescaledBowenDist X φ t x y) := by
  rw [isRescaledSepOn_iff]
  refine and_congr_right' ⟨fun h x hx y hy hne ↦ ?_, fun h x hx ↦ ?_⟩
  · by_contra hlt
    push Not at hlt
    have hyB : y ∈ rescaledBowenBall X φ t x ε ∩ E := ⟨hlt, hy⟩
    rw [h x hx] at hyB
    exact hne (mem_singleton_iff.mp hyB).symm
  · ext y
    simp only [mem_inter_iff, mem_rescaledBowenBall_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hlt, hy⟩
      by_contra hne
      exact absurd hlt (not_lt_of_ge (h hx hy (Ne.symm hne)))
    · rintro rfl
      exact ⟨by simpa using hε, hx⟩

/-- Maximal cardinality `S^*(t, ε, K)` in `ℕ∞` of a finite rescaled `(t, ε, K)`-separating set. -/
def rescaledSepMaxcardOn (X : (x : M) → TangentSpace I x) (φ : Flow ℝ M)
    (t ε : ℝ) (K : Set M) : ℕ∞ :=
  ⨆ (E : Finset M) (_ : IsRescaledSepOn X φ t ε K E), (E.card : ℕ∞)

/-- Definitional unfolding of `rescaledSepMaxcardOn`. -/
lemma rescaledSepMaxcardOn_def (X : (x : M) → TangentSpace I x) (φ : Flow ℝ M)
    (t ε : ℝ) (K : Set M) :
    rescaledSepMaxcardOn X φ t ε K =
      ⨆ (E : Finset M) (_ : IsRescaledSepOn X φ t ε K E), (E.card : ℕ∞) := by
  unfold rescaledSepMaxcardOn; rfl

/-- Cardinality lower bound for `rescaledSepMaxcardOn`. -/
lemma card_le_rescaledSepMaxcardOn {X : (x : M) → TangentSpace I x} {φ : Flow ℝ M}
    {t ε : ℝ} {K : Set M} {E : Finset M} (h : IsRescaledSepOn X φ t ε K E) :
    (E.card : ℕ∞) ≤ rescaledSepMaxcardOn X φ t ε K := by
  rw [rescaledSepMaxcardOn_def]
  exact le_iSup₂ (f := fun (E : Finset M) (_ : IsRescaledSepOn X φ t ε K E) ↦ (E.card : ℕ∞)) E h

/-- Antitonicity of `rescaledSepMaxcardOn` in the radius `ε > 0`. -/
lemma rescaledSepMaxcardOn_antitone_radius (X : (x : M) → TangentSpace I x)
    (φ : Flow ℝ M) (t : ℝ) (K : Set M) :
    AntitoneOn (fun ε : ℝ ↦ rescaledSepMaxcardOn X φ t ε K) (Ioi 0) := by
  intro ε₁ hε₁ ε₂ hε₂ hε
  dsimp only
  rw [rescaledSepMaxcardOn_def]
  refine iSup₂_le fun E hE ↦ card_le_rescaledSepMaxcardOn ?_
  rw [isRescaledSepOn_iff_pairwise hε₁]
  rw [isRescaledSepOn_iff_pairwise hε₂] at hE
  exact ⟨hE.1, fun x hx y hy hne ↦ hε.trans (hE.2 hx hy hne)⟩

/-- Scale-`ε` growth rate `limsup_{t → ∞} t⁻¹ log R^*(t, ε)` in `EReal`. -/
def rescaledTopEntropyScale (X : (x : M) → TangentSpace I x) (φ : Flow ℝ M) (ε : ℝ) : EReal :=
  Filter.limsup (fun t : ℝ ↦ enatLogRate (rescaledSpanMincard X φ t ε) t) atTop

/-- Definitional unfolding of `rescaledTopEntropyScale`. -/
lemma rescaledTopEntropyScale_def (X : (x : M) → TangentSpace I x) (φ : Flow ℝ M) (ε : ℝ) :
    rescaledTopEntropyScale X φ ε =
      Filter.limsup (fun t : ℝ ↦ enatLogRate (rescaledSpanMincard X φ t ε) t) atTop := by
  unfold rescaledTopEntropyScale; rfl

/-- Extended rescaled topological entropy `lim_{ε → 0⁺} limsup_{t → ∞} t⁻¹ log R^*(t, ε)`. -/
def rescaledTopEntropyEReal (X : (x : M) → TangentSpace I x) (φ : Flow ℝ M) : EReal :=
  ⨆ ε ∈ Set.Ioi (0 : ℝ), rescaledTopEntropyScale X φ ε

/-- Definitional unfolding of `rescaledTopEntropyEReal`. -/
lemma rescaledTopEntropyEReal_def (X : (x : M) → TangentSpace I x) (φ : Flow ℝ M) :
    rescaledTopEntropyEReal X φ = ⨆ ε ∈ Set.Ioi (0 : ℝ), rescaledTopEntropyScale X φ ε := by
  unfold rescaledTopEntropyEReal; rfl

/-- Nonnegativity of `rescaledTopEntropyScale X φ ε`. -/
lemma rescaledTopEntropyScale_nonneg (X : (x : M) → TangentSpace I x) (φ : Flow ℝ M)
    (ε : ℝ) : 0 ≤ rescaledTopEntropyScale X φ ε := by
  rw [rescaledTopEntropyScale_def]
  exact le_limsup_of_frequently_le
    ((eventually_gt_atTop (0 : ℝ)).frequently.mono fun t ht ↦ enatLogRate_nonneg ht)

/-- Nonnegativity of `rescaledTopEntropyEReal X φ`. -/
lemma rescaledTopEntropyEReal_nonneg (X : (x : M) → TangentSpace I x) (φ : Flow ℝ M) :
    0 ≤ rescaledTopEntropyEReal X φ := by
  rw [rescaledTopEntropyEReal_def]
  exact le_iSup₂_of_le (1 : ℝ) (mem_Ioi.mpr zero_lt_one) (rescaledTopEntropyScale_nonneg X φ 1)

/-- Antitonicity of the scale-`ε` growth rate `rescaledTopEntropyScale X φ` in `ε`. -/
lemma rescaledTopEntropyScale_antitone (X : (x : M) → TangentSpace I x) (φ : Flow ℝ M) :
    Antitone (rescaledTopEntropyScale X φ) := by
  intro ε₁ ε₂ hε
  rw [rescaledTopEntropyScale_def, rescaledTopEntropyScale_def]
  refine Filter.limsup_le_limsup ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact enatLogRate_mono_left ht (rescaledSpanMincard_antitone_radius X φ t hε)

/-- Monotone right-hand limit characterization of `rescaledTopEntropyEReal`. -/
lemma tendsto_rescaledTopEntropyScale (X : (x : M) → TangentSpace I x) (φ : Flow ℝ M) :
    Tendsto (rescaledTopEntropyScale X φ) (𝓝[>] 0) (𝓝 (rescaledTopEntropyEReal X φ)) := by
  rw [rescaledTopEntropyEReal_def, ← sSup_image]
  exact (rescaledTopEntropyScale_antitone X φ).tendsto_nhdsGT 0

/-- Localized scale-`ε` growth rate `limsup_{t → ∞} t⁻¹ log R^*(t, ε, K)` in `EReal`. -/
def rescaledTopEntropyOnScale (X : (x : M) → TangentSpace I x) (φ : Flow ℝ M)
    (ε : ℝ) (K : Set M) : EReal :=
  Filter.limsup (fun t : ℝ ↦ enatLogRate (rescaledSpanMincardOn X φ t ε K) t) atTop

/-- Definitional unfolding of `rescaledTopEntropyOnScale`. -/
lemma rescaledTopEntropyOnScale_def (X : (x : M) → TangentSpace I x) (φ : Flow ℝ M)
    (ε : ℝ) (K : Set M) :
    rescaledTopEntropyOnScale X φ ε K =
      Filter.limsup (fun t : ℝ ↦ enatLogRate (rescaledSpanMincardOn X φ t ε K) t) atTop := by
  unfold rescaledTopEntropyOnScale; rfl

/-- Extended localized rescaled topological entropy `e^*(X, K)` in `EReal`. -/
def rescaledTopEntropyOnEReal (X : (x : M) → TangentSpace I x) (φ : Flow ℝ M)
    (K : Set M) : EReal :=
  ⨆ ε ∈ Set.Ioi (0 : ℝ), rescaledTopEntropyOnScale X φ ε K

/-- Definitional unfolding of `rescaledTopEntropyOnEReal`. -/
lemma rescaledTopEntropyOnEReal_def (X : (x : M) → TangentSpace I x) (φ : Flow ℝ M)
    (K : Set M) :
    rescaledTopEntropyOnEReal X φ K =
      ⨆ ε ∈ Set.Ioi (0 : ℝ), rescaledTopEntropyOnScale X φ ε K := by
  unfold rescaledTopEntropyOnEReal; rfl

/-- Nonnegativity of `rescaledTopEntropyOnScale X φ ε K`. -/
lemma rescaledTopEntropyOnScale_nonneg (X : (x : M) → TangentSpace I x) (φ : Flow ℝ M)
    (ε : ℝ) (K : Set M) : 0 ≤ rescaledTopEntropyOnScale X φ ε K := by
  rw [rescaledTopEntropyOnScale_def]
  exact le_limsup_of_frequently_le
    ((eventually_gt_atTop (0 : ℝ)).frequently.mono fun t ht ↦ enatLogRate_nonneg ht)

/-- Nonnegativity of `rescaledTopEntropyOnEReal X φ K`. -/
lemma rescaledTopEntropyOnEReal_nonneg (X : (x : M) → TangentSpace I x) (φ : Flow ℝ M)
    (K : Set M) : 0 ≤ rescaledTopEntropyOnEReal X φ K := by
  rw [rescaledTopEntropyOnEReal_def]
  exact le_iSup₂_of_le (1 : ℝ) (mem_Ioi.mpr zero_lt_one)
    (rescaledTopEntropyOnScale_nonneg X φ 1 K)

/-- Antitonicity of the localized scale-`ε` growth rate in `ε`. -/
lemma rescaledTopEntropyOnScale_antitone (X : (x : M) → TangentSpace I x) (φ : Flow ℝ M)
    (K : Set M) : Antitone (fun ε : ℝ ↦ rescaledTopEntropyOnScale X φ ε K) := by
  intro ε₁ ε₂ hε
  dsimp only
  rw [rescaledTopEntropyOnScale_def, rescaledTopEntropyOnScale_def]
  refine Filter.limsup_le_limsup ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact enatLogRate_mono_left ht (rescaledSpanMincardOn_antitone_radius X φ t K hε)

/-- Monotone right-hand limit characterization of `rescaledTopEntropyOnEReal`. -/
lemma tendsto_rescaledTopEntropyOnScale (X : (x : M) → TangentSpace I x) (φ : Flow ℝ M)
    (K : Set M) :
    Tendsto (fun ε : ℝ ↦ rescaledTopEntropyOnScale X φ ε K) (𝓝[>] 0)
      (𝓝 (rescaledTopEntropyOnEReal X φ K)) := by
  rw [rescaledTopEntropyOnEReal_def, ← sSup_image]
  exact (rescaledTopEntropyOnScale_antitone X φ K).tendsto_nhdsGT 0

end MetricOnly

section FlowMetrics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [BoundarylessManifold I M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [CompactSpace M]

section WithContMetric

variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private lemma continuousOn_rescaledRatio {X : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    {x : M} (hx : x ∈ regSet X) (y : M) :
    Continuous (fun s : ℝ ↦
      dist (flowOfVecField X hv s x) (flowOfVecField X hv s y) /
        ‖X (flowOfVecField X hv s x)‖) := by
  let φ := flowOfVecField X hv
  have hcont_dist : Continuous (fun s : ℝ ↦ dist (φ s x) (φ s y)) :=
    (φ.continuous continuous_id continuous_const).dist
      (φ.continuous continuous_id continuous_const)
  have hcont_norm : Continuous (fun s : ℝ ↦ ‖X (φ s x)‖) :=
    (continuous_norm_vecField hv.continuous).comp (φ.continuous continuous_id continuous_const)
  exact hcont_dist.div hcont_norm fun s ↦ (norm_flowOfVecField_pos X hv hx s).ne'

/-- Pointwise time-`s` normalized distance bound by `rescaledBowenDist`. -/
lemma div_norm_le_rescaledBowenDist {X : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    {x : M} (hx : x ∈ regSet X) {t s : ℝ} (hs : s ∈ Icc 0 (max t 0)) (y : M) :
    dist (flowOfVecField X hv s x) (flowOfVecField X hv s y) /
        ‖X (flowOfVecField X hv s x)‖ ≤
      rescaledBowenDist X (flowOfVecField X hv) t x y := by
  rw [rescaledBowenDist_def]
  exact le_csSup (isCompact_Icc.image (continuousOn_rescaledRatio hv hx y)).bddAbove ⟨s, hs, rfl⟩

/-- Equivalence between `rescaledBowenDist < ε` and the pointwise-in-time bound for regular `x`. -/
lemma rescaledBowenDist_lt_iff {X : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    {x : M} (hx : x ∈ regSet X) {t : ℝ} {y : M} {ε : ℝ} :
    rescaledBowenDist X (flowOfVecField X hv) t x y < ε ↔
      ∀ s ∈ Icc 0 (max t 0),
        dist (flowOfVecField X hv s x) (flowOfVecField X hv s y) <
          ε * ‖X (flowOfVecField X hv s x)‖ := by
  let φ := flowOfVecField X hv
  have hne : (Icc (0 : ℝ) (max t 0)).Nonempty := nonempty_Icc.mpr (le_max_right t 0)
  have hcont := continuousOn_rescaledRatio hv hx y
  obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont.continuousOn
  have hsSup : rescaledBowenDist X φ t x y =
      dist (φ s₀ x) (φ s₀ y) / ‖X (φ s₀ x)‖ := by
    rw [rescaledBowenDist_def]
    exact le_antisymm (csSup_le (hne.image _) fun _ ⟨s, hs, hEq⟩ ↦ hEq ▸ hmax hs)
      (le_csSup (isCompact_Icc.image hcont).bddAbove ⟨s₀, hs₀, rfl⟩)
  rw [hsSup, div_lt_iff₀ (norm_flowOfVecField_pos X hv hx s₀)]
  constructor
  · intro hlt s hs
    rw [← div_lt_iff₀ (norm_flowOfVecField_pos X hv hx s)]
    exact (hmax hs).trans_lt (by rwa [div_lt_iff₀ (norm_flowOfVecField_pos X hv hx s₀)])
  · intro hall
    exact hall s₀ hs₀

/-- Monotonicity of `rescaledBowenDist` in the horizon `t` for regular `x`. -/
lemma rescaledBowenDist_mono_time (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) {x : M} (hx : x ∈ regSet X) (y : M) :
    rescaledBowenDist X (flowOfVecField X hv) t₁ x y ≤
      rescaledBowenDist X (flowOfVecField X hv) t₂ x y := by
  have hne : (Icc (0 : ℝ) (max t₁ 0)).Nonempty := nonempty_Icc.mpr (le_max_right t₁ 0)
  rw [rescaledBowenDist_def]
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨s, hs, rfl⟩
  exact div_norm_le_rescaledBowenDist hv hx ⟨hs.1, hs.2.trans (max_le_max_right 0 ht)⟩ y

/-- Membership in a rescaled dynamical ball expressed pointwise along `[0, max t 0]`. -/
lemma mem_rescaledBowenBall_iff_forall {X : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    {x : M} (hx : x ∈ regSet X) {t : ℝ} {y : M} {ε : ℝ} :
    y ∈ rescaledBowenBall X (flowOfVecField X hv) t x ε ↔
      ∀ s ∈ Icc 0 (max t 0),
        dist (flowOfVecField X hv s x) (flowOfVecField X hv s y) <
          ε * ‖X (flowOfVecField X hv s x)‖ := by
  rw [mem_rescaledBowenBall_iff]
  exact rescaledBowenDist_lt_iff hv hx

/-- Every rescaled dynamical ball centered at a regular point `x ∈ M^*` is open. -/
lemma isOpen_rescaledBowenBall {X : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    {x : M} (hx : x ∈ regSet X) (t ε : ℝ) :
    IsOpen (rescaledBowenBall X (flowOfVecField X hv) t x ε) := by
  let φ := flowOfVecField X hv
  have heq : rescaledBowenBall X φ t x ε =
      {y : M | ∀ s ∈ Icc (0 : ℝ) (max t 0),
        dist (φ s x) (φ s y) < ε * ‖X (φ s x)‖} := by
    ext y; exact mem_rescaledBowenBall_iff_forall hv hx
  rw [heq, isOpen_iff_mem_nhds]
  intro y₀ hy₀
  let U : Set (ℝ × M) :=
    {p : ℝ × M | dist (φ p.1 x) (φ p.1 p.2) < ε * ‖X (φ p.1 x)‖}
  have hUo : IsOpen U := isOpen_lt
    ((φ.continuous continuous_fst continuous_const).dist
      (φ.continuous continuous_fst continuous_snd))
    (continuous_const.mul
      ((continuous_norm_vecField hv.continuous).comp
        (φ.continuous continuous_fst continuous_const)))
  have hprod : ∀ s : ℝ, ∃ A : Set ℝ, ∃ B : Set M, IsOpen A ∧ IsOpen B ∧
      (s ∈ Icc (0 : ℝ) (max t 0) → s ∈ A ∧ y₀ ∈ B ∧ A ×ˢ B ⊆ U) := fun s ↦ by
    by_cases hs : s ∈ Icc (0 : ℝ) (max t 0)
    · obtain ⟨A, B, hAo, hBo, hsA, hyB, hAB⟩ := isOpen_prod_iff.mp hUo s y₀ (hy₀ s hs)
      exact ⟨A, B, hAo, hBo, fun _ ↦ ⟨hsA, hyB, hAB⟩⟩
    · exact ⟨univ, univ, isOpen_univ, isOpen_univ, fun h ↦ False.elim (hs h)⟩
  choose A B hAo hBo hAB using hprod
  obtain ⟨F, hFIcc, hFfin, hcov⟩ := isCompact_Icc.elim_finite_subcover_image
    (fun s _ ↦ hAo s) (fun s hs ↦ mem_biUnion hs (hAB s hs).1)
  have hnhds : (⋂ s ∈ hFfin.toFinset, B s) ∈ 𝓝 y₀ :=
    (Filter.biInter_finset_mem hFfin.toFinset).mpr fun s hs ↦
      (hBo s).mem_nhds (hAB s (hFIcc (hFfin.mem_toFinset.mp hs))).2.1
  filter_upwards [hnhds] with y hy s hs
  obtain ⟨s₁, hs₁F, hss₁⟩ := mem_iUnion₂.mp (hcov hs)
  have hp : (s, y) ∈ A s₁ ×ˢ B s₁ := ⟨hss₁, mem_iInter₂.mp hy s₁ (hFfin.mem_toFinset.mpr hs₁F)⟩
  exact (hAB s₁ (hFIcc hs₁F)).2.2 hp

/-- Finiteness of `rescaledSpanMincard` for every `t : ℝ` and `ε > 0`. -/
lemma rescaledSpanMincard_lt_top {X : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    rescaledSpanMincard X (flowOfVecField X hv) t ε < ⊤ := by
  classical
  let φ := flowOfVecField X hv
  have hcov : levelSet X ε ⊆ ⋃ x ∈ levelSet X ε, rescaledBowenBall X φ t x ε :=
    fun x hx ↦ mem_biUnion hx (self_mem_rescaledBowenBall X φ t x hε)
  have hopen : ∀ x ∈ levelSet X ε, IsOpen (rescaledBowenBall X φ t x ε) :=
    fun x hx ↦ isOpen_rescaledBowenBall hv (levelSet_subset_regSet hε hx) t ε
  obtain ⟨F, hFsub, hFfin, hFcov⟩ :=
    (isCompact_levelSet hv.continuous ε).elim_finite_subcover_image hopen hcov
  have hspan : IsRescaledSpanning X φ t ε hFfin.toFinset := by
    rw [isRescaledSpanning_iff]
    refine ⟨fun x hx ↦ levelSet_subset_regSet hε (hFsub (hFfin.mem_toFinset.mp hx)), ?_⟩
    simpa using hFcov
  exact (rescaledSpanMincard_le_card hspan).trans_lt (ENat.natCast_lt_top _)

/-- Finiteness of `rescaledSpanMincardOn` on any compact subset `K ⊆ M^*` for `ε > 0`. -/
lemma rescaledSpanMincardOn_lt_top {X : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (t : ℝ) {ε : ℝ} (hε : 0 < ε) {K : Set M} (hK : IsCompact K) (hKreg : K ⊆ regSet X) :
    rescaledSpanMincardOn X (flowOfVecField X hv) t ε K < ⊤ := by
  classical
  let φ := flowOfVecField X hv
  obtain ⟨F, hFsub, hFfin, hFcov⟩ := hK.elim_finite_subcover_image
    (fun x hx ↦ isOpen_rescaledBowenBall hv (hKreg hx) t ε)
    (fun x hx ↦ mem_biUnion hx (self_mem_rescaledBowenBall X φ t x hε))
  have hspan : IsRescaledSpanningOn X φ t ε K hFfin.toFinset := by
    rw [isRescaledSpanningOn_iff]
    refine ⟨fun x hx ↦ hKreg (hFsub (hFfin.mem_toFinset.mp hx)), ?_⟩
    simpa using hFcov
  exact (rescaledSpanMincardOn_le_card hspan).trans_lt (ENat.natCast_lt_top _)

/-- Time monotonicity of `rescaledSepMaxcardOn` on `K ⊆ M^*` for `ε > 0`. -/
lemma rescaledSepMaxcardOn_mono_time (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) {ε : ℝ} (hε : 0 < ε) {K : Set M} (hKreg : K ⊆ regSet X) :
    rescaledSepMaxcardOn X (flowOfVecField X hv) t₁ ε K ≤
      rescaledSepMaxcardOn X (flowOfVecField X hv) t₂ ε K := by
  rw [rescaledSepMaxcardOn_def]
  refine iSup₂_le fun E hE ↦ card_le_rescaledSepMaxcardOn ?_
  rw [isRescaledSepOn_iff_pairwise hε] at hE ⊢
  exact ⟨hE.1, fun x hx y hy hne ↦ (hE.2 hx hy hne).trans
    (rescaledBowenDist_mono_time X hv ht (hKreg (hE.1 hx)) y)⟩

end WithContMetric

/-- Rescaled topological entropy `e^*(X) ∈ [0, ∞)` of a $C^1$ vector field `X`. -/
def rescaledTopEntropy (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) : ℝ :=
  (rescaledTopEntropyEReal X (flowOfVecField X hv)).toReal

/-- Definitional unfolding of `rescaledTopEntropy`. -/
lemma rescaledTopEntropy_def (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) :
    rescaledTopEntropy X hv = (rescaledTopEntropyEReal X (flowOfVecField X hv)).toReal := by
  unfold rescaledTopEntropy; rfl

/-- Nonnegativity of `rescaledTopEntropy`. -/
lemma rescaledTopEntropy_nonneg (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) :
    0 ≤ rescaledTopEntropy X hv := by
  rw [rescaledTopEntropy_def]
  exact EReal.toReal_nonneg (rescaledTopEntropyEReal_nonneg X (flowOfVecField X hv))

/-- Localized rescaled topological entropy `e^*(X, K)` in `ℝ`. -/
def rescaledTopEntropyOn (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (K : Set M) : ℝ :=
  (rescaledTopEntropyOnEReal X (flowOfVecField X hv) K).toReal

/-- Definitional unfolding of `rescaledTopEntropyOn`. -/
lemma rescaledTopEntropyOn_def (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) (K : Set M) :
    rescaledTopEntropyOn X hv K = (rescaledTopEntropyOnEReal X (flowOfVecField X hv) K).toReal := by
  unfold rescaledTopEntropyOn; rfl

/-- Nonnegativity of `rescaledTopEntropyOn`. -/
lemma rescaledTopEntropyOn_nonneg (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) (K : Set M) :
    0 ≤ rescaledTopEntropyOn X hv K := by
  rw [rescaledTopEntropyOn_def]
  exact EReal.toReal_nonneg (rescaledTopEntropyOnEReal_nonneg X (flowOfVecField X hv) K)

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- Classical topological entropy `e(X) = h(φ_1)` of the time-one map of `X`. -/
def topologicalEntropy (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) : ℝ :=
  (Dynamics.coverEntropy (flowOfVecField X hv 1) Set.univ).toReal

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- Definitional unfolding of `topologicalEntropy`. -/
lemma topologicalEntropy_def (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) :
    topologicalEntropy X hv = (Dynamics.coverEntropy (flowOfVecField X hv 1) Set.univ).toReal := by
  unfold topologicalEntropy; rfl

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- Nonnegativity of `topologicalEntropy`. -/
lemma topologicalEntropy_nonneg (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) :
    0 ≤ topologicalEntropy X hv := by
  rw [topologicalEntropy_def]
  rcases isEmpty_or_nonempty M with hM | _
  · simp [Set.univ_eq_empty_iff.mpr hM]
  · exact EReal.toReal_nonneg (Dynamics.coverEntropy_nonneg _ Set.univ_nonempty)

end FlowMetrics

end RescaledMetricsAndEntropy

section MetricEntropyDefs

section MetricEntropyGeneral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [MeasurableSpace M]

/-- A set `F ⊆ M^*` is rescaled `μ-(t, ε, δ)`-spanning of `K` if
`μ(K \ B^*(F, t, ε)) < ENNReal.ofReal δ`. -/
def IsRescaledMetricSpanningOn (X : (x : M) → TangentSpace I x) (φ : Flow ℝ M)
    (μ : Measure M) (t ε δ : ℝ) (K F : Set M) : Prop :=
  F ⊆ regSet X ∧ μ (K \ ⋃ x ∈ F, rescaledBowenBall X φ t x ε) < ENNReal.ofReal δ

/-- Definitional unfolding of `IsRescaledMetricSpanningOn`. -/
lemma isRescaledMetricSpanningOn_def (X : (x : M) → TangentSpace I x) (φ : Flow ℝ M)
    (μ : Measure M) (t ε δ : ℝ) (K F : Set M) :
    IsRescaledMetricSpanningOn X φ μ t ε δ K F =
      (F ⊆ regSet X ∧ μ (K \ ⋃ x ∈ F, rescaledBowenBall X φ t x ε) < ENNReal.ofReal δ) := by
  unfold IsRescaledMetricSpanningOn; rfl

@[simp, grind =] lemma isRescaledMetricSpanningOn_iff {X : (x : M) → TangentSpace I x}
    {φ : Flow ℝ M} {μ : Measure M} {t ε δ : ℝ} {K F : Set M} :
    IsRescaledMetricSpanningOn X φ μ t ε δ K F ↔
      F ⊆ regSet X ∧ μ (K \ ⋃ x ∈ F, rescaledBowenBall X φ t x ε) < ENNReal.ofReal δ := by
  unfold IsRescaledMetricSpanningOn; rfl

/-- Minimal cardinality `R^{μ*}(t, ε, δ, K)` in `ℕ∞` of a finite rescaled `μ-(t, ε, δ)`-spanning
set of `K`. When `K = Set.univ`, this equals `N_μ^*(t, ε, δ)` for `0 < δ < 1`. -/
def rescaledMetricSpanMincard (X : (x : M) → TangentSpace I x) (φ : Flow ℝ M)
    (μ : Measure M) (t ε δ : ℝ) (K : Set M) : ℕ∞ :=
  ⨅ (F : Finset M) (_ : IsRescaledMetricSpanningOn X φ μ t ε δ K F), (F.card : ℕ∞)

/-- Definitional unfolding of `rescaledMetricSpanMincard`. -/
lemma rescaledMetricSpanMincard_def (X : (x : M) → TangentSpace I x) (φ : Flow ℝ M)
    (μ : Measure M) (t ε δ : ℝ) (K : Set M) :
    rescaledMetricSpanMincard X φ μ t ε δ K =
      ⨅ (F : Finset M) (_ : IsRescaledMetricSpanningOn X φ μ t ε δ K F), (F.card : ℕ∞) := by
  unfold rescaledMetricSpanMincard; rfl

/-- Cardinality bound for `rescaledMetricSpanMincard`. -/
lemma rescaledMetricSpanMincard_le_card {X : (x : M) → TangentSpace I x} {φ : Flow ℝ M}
    {μ : Measure M} {t ε δ : ℝ} {K : Set M} {F : Finset M}
    (h : IsRescaledMetricSpanningOn X φ μ t ε δ K F) :
    rescaledMetricSpanMincard X φ μ t ε δ K ≤ F.card := by
  rw [rescaledMetricSpanMincard_def]
  exact iInf₂_le F h

/-- Antitonicity of `rescaledMetricSpanMincard` in the radius `ε`. -/
lemma rescaledMetricSpanMincard_antitone_radius (X : (x : M) → TangentSpace I x)
    (φ : Flow ℝ M) (μ : Measure M) (t δ : ℝ) (K : Set M) :
    Antitone (fun ε : ℝ ↦ rescaledMetricSpanMincard X φ μ t ε δ K) := by
  intro ε₁ ε₂ hε
  dsimp only
  rw [rescaledMetricSpanMincard_def]
  refine le_iInf₂ fun F hF ↦ rescaledMetricSpanMincard_le_card ?_
  rw [isRescaledMetricSpanningOn_iff] at hF ⊢
  refine ⟨hF.1, lt_of_le_of_lt (measure_mono (Set.sdiff_subset_sdiff_right ?_)) hF.2⟩
  exact iUnion₂_mono fun _ _ ↦ rescaledBowenBall_mono_radius hε

/-- Antitonicity of `rescaledMetricSpanMincard` in the measure tolerance `δ`. -/
lemma rescaledMetricSpanMincard_antitone_delta (X : (x : M) → TangentSpace I x)
    (φ : Flow ℝ M) (μ : Measure M) (t ε : ℝ) (K : Set M) :
    Antitone (fun δ : ℝ ↦ rescaledMetricSpanMincard X φ μ t ε δ K) := by
  intro δ₁ δ₂ hδ
  dsimp only
  rw [rescaledMetricSpanMincard_def]
  refine le_iInf₂ fun F hF ↦ rescaledMetricSpanMincard_le_card ?_
  rw [isRescaledMetricSpanningOn_iff] at hF ⊢
  exact ⟨hF.1, hF.2.trans_le (ENNReal.ofReal_le_ofReal hδ)⟩

/-- Extended localized rescaled metric entropy `e^*_μ(X, K)` in `EReal`. -/
def rescaledMetricEntropyOnEReal (X : (x : M) → TangentSpace I x) (φ : Flow ℝ M)
    (μ : Measure M) (K : Set M) : EReal :=
  ⨆ δ ∈ Set.Ioi (0 : ℝ), ⨆ ε ∈ Set.Ioi (0 : ℝ),
    Filter.limsup (fun t : ℝ ↦ enatLogRate (rescaledMetricSpanMincard X φ μ t ε δ K) t) atTop

/-- Definitional unfolding of `rescaledMetricEntropyOnEReal`. -/
lemma rescaledMetricEntropyOnEReal_def (X : (x : M) → TangentSpace I x) (φ : Flow ℝ M)
    (μ : Measure M) (K : Set M) :
    rescaledMetricEntropyOnEReal X φ μ K =
      ⨆ δ ∈ Set.Ioi (0 : ℝ), ⨆ ε ∈ Set.Ioi (0 : ℝ),
        Filter.limsup (fun t : ℝ ↦ enatLogRate (rescaledMetricSpanMincard X φ μ t ε δ K) t)
          atTop := by
  unfold rescaledMetricEntropyOnEReal; rfl

/-- Nonnegativity of `rescaledMetricEntropyOnEReal`. -/
lemma rescaledMetricEntropyOnEReal_nonneg (X : (x : M) → TangentSpace I x) (φ : Flow ℝ M)
    (μ : Measure M) (K : Set M) : 0 ≤ rescaledMetricEntropyOnEReal X φ μ K := by
  rw [rescaledMetricEntropyOnEReal_def]
  refine le_iSup₂_of_le (1 : ℝ) (mem_Ioi.mpr zero_lt_one)
    (le_iSup₂_of_le (1 : ℝ) (mem_Ioi.mpr zero_lt_one) ?_)
  exact le_limsup_of_frequently_le
    ((eventually_gt_atTop (0 : ℝ)).frequently.mono fun t ht ↦ enatLogRate_nonneg ht)

/-- Minimal number `N_μ^*(t, ε, δ)` of rescaled `(t, ε)`-balls covering a subset of `μ`-measure
strictly greater than `1 - δ`. -/
def rescaledMetricCoverMincard (X : (x : M) → TangentSpace I x) (φ : Flow ℝ M)
    (μ : Measure M) (t ε δ : ℝ) : ℕ∞ :=
  ⨅ (F : Finset M) (_ : (F : Set M) ⊆ regSet X ∧
    (1 : ℝ≥0∞) - ENNReal.ofReal δ < μ (⋃ x ∈ F, rescaledBowenBall X φ t x ε)), (F.card : ℕ∞)

/-- Definitional unfolding of `rescaledMetricCoverMincard`. -/
lemma rescaledMetricCoverMincard_def (X : (x : M) → TangentSpace I x) (φ : Flow ℝ M)
    (μ : Measure M) (t ε δ : ℝ) :
    rescaledMetricCoverMincard X φ μ t ε δ =
      ⨅ (F : Finset M) (_ : (F : Set M) ⊆ regSet X ∧
        (1 : ℝ≥0∞) - ENNReal.ofReal δ < μ (⋃ x ∈ F, rescaledBowenBall X φ t x ε)),
        (F.card : ℕ∞) := by
  unfold rescaledMetricCoverMincard; rfl

/-- Cardinality bound for `rescaledMetricCoverMincard`. -/
lemma rescaledMetricCoverMincard_le_card {X : (x : M) → TangentSpace I x} {φ : Flow ℝ M}
    {μ : Measure M} {t ε δ : ℝ} {F : Finset M} (hFreg : (F : Set M) ⊆ regSet X)
    (hcov : (1 : ℝ≥0∞) - ENNReal.ofReal δ < μ (⋃ x ∈ F, rescaledBowenBall X φ t x ε)) :
    rescaledMetricCoverMincard X φ μ t ε δ ≤ F.card := by
  rw [rescaledMetricCoverMincard_def]
  exact iInf₂_le F ⟨hFreg, hcov⟩

/-- Extended rescaled metric entropy `e^*_μ(X)` in `EReal`. -/
def rescaledMetricEntropyEReal (X : (x : M) → TangentSpace I x) (φ : Flow ℝ M)
    (μ : Measure M) : EReal :=
  ⨆ δ ∈ Set.Ioo (0 : ℝ) 1, ⨆ ε ∈ Set.Ioi (0 : ℝ),
    Filter.limsup (fun t : ℝ ↦ enatLogRate (rescaledMetricCoverMincard X φ μ t ε δ) t) atTop

/-- Definitional unfolding of `rescaledMetricEntropyEReal`. -/
lemma rescaledMetricEntropyEReal_def (X : (x : M) → TangentSpace I x) (φ : Flow ℝ M)
    (μ : Measure M) :
    rescaledMetricEntropyEReal X φ μ =
      ⨆ δ ∈ Set.Ioo (0 : ℝ) 1, ⨆ ε ∈ Set.Ioi (0 : ℝ),
        Filter.limsup (fun t : ℝ ↦ enatLogRate (rescaledMetricCoverMincard X φ μ t ε δ) t)
          atTop := by
  unfold rescaledMetricEntropyEReal; rfl

/-- Nonnegativity of `rescaledMetricEntropyEReal`. -/
lemma rescaledMetricEntropyEReal_nonneg (X : (x : M) → TangentSpace I x) (φ : Flow ℝ M)
    (μ : Measure M) : 0 ≤ rescaledMetricEntropyEReal X φ μ := by
  rw [rescaledMetricEntropyEReal_def]
  refine le_iSup₂_of_le (1 / 2 : ℝ) ⟨by norm_num, by norm_num⟩
    (le_iSup₂_of_le (1 : ℝ) (mem_Ioi.mpr zero_lt_one) ?_)
  exact le_limsup_of_frequently_le
    ((eventually_gt_atTop (0 : ℝ)).frequently.mono fun t ht ↦ enatLogRate_nonneg ht)

end MetricEntropyGeneral

section MetricEntropyReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [BoundarylessManifold I M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [CompactSpace M] [MeasurableSpace M]

/-- Localized rescaled metric entropy `e^*_μ(X, K)` in `ℝ`. -/
def rescaledMetricEntropyOn (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (μ : Measure M) (K : Set M) : ℝ :=
  (rescaledMetricEntropyOnEReal X (flowOfVecField X hv) μ K).toReal

/-- Definitional unfolding of `rescaledMetricEntropyOn`. -/
lemma rescaledMetricEntropyOn_def (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (μ : Measure M) (K : Set M) :
    rescaledMetricEntropyOn X hv μ K =
      (rescaledMetricEntropyOnEReal X (flowOfVecField X hv) μ K).toReal := by
  unfold rescaledMetricEntropyOn; rfl

/-- Rescaled metric entropy `e^*_μ(X)` of a probability measure `μ` with `μ(Sing(X)) = 0`. -/
def rescaledMetricEntropy (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (μ : Measure M) : ℝ :=
  (rescaledMetricEntropyEReal X (flowOfVecField X hv) μ).toReal

/-- Definitional unfolding of `rescaledMetricEntropy`. -/
lemma rescaledMetricEntropy_def (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) (μ : Measure M) :
    rescaledMetricEntropy X hv μ =
      (rescaledMetricEntropyEReal X (flowOfVecField X hv) μ).toReal := by
  unfold rescaledMetricEntropy; rfl

end MetricEntropyReal

end MetricEntropyDefs

section ExpansivityConjugacyPeriodicGenericity

section FlowProperties

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [BoundarylessManifold I M] [CompactSpace M]

/-- Rescaling expansivity (`\cite{wew}`): for every `ε > 0`, there is `δ > 0` such that if
`d(φ_s x, φ_{h s} y) ≤ δ ‖X(φ_s x)‖` for all `s : ℝ` and an increasing homeomorphism `h : ℝ ≃ₜ ℝ`,
then `φ (h 0) y = φ s* x` for some `s* ∈ [-ε, ε]`. -/
def IsRescalingExpansive [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) : Prop :=
  let φ := flowOfVecField X hv
  ∀ ε > 0, ∃ δ > 0, ∀ (x y : M) (h : ℝ ≃ₜ ℝ), StrictMono h →
    (∀ s : ℝ, dist (φ s x) (φ (h s) y) ≤ δ * ‖X (φ s x)‖) →
    ∃ s ∈ Set.Icc (-ε) ε, φ (h 0) y = φ s x

/-- Definitional unfolding of `IsRescalingExpansive`. -/
lemma isRescalingExpansive_def [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) :
    IsRescalingExpansive X hv =
      (∀ ε > 0, ∃ δ > 0, ∀ (x y : M) (h : ℝ ≃ₜ ℝ), StrictMono h →
        (∀ s : ℝ, dist (flowOfVecField X hv s x) (flowOfVecField X hv (h s) y) ≤
          δ * ‖X (flowOfVecField X hv s x)‖) →
        ∃ s ∈ Set.Icc (-ε) ε, flowOfVecField X hv (h 0) y = flowOfVecField X hv s x) := by
  unfold IsRescalingExpansive; rfl

@[simp, grind =] lemma isRescalingExpansive_iff
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {X : (x : M) → TangentSpace I x}
    {hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))} :
    IsRescalingExpansive X hv ↔
      ∀ ε > 0, ∃ δ > 0, ∀ (x y : M) (h : ℝ ≃ₜ ℝ), StrictMono h →
        (∀ s : ℝ, dist (flowOfVecField X hv s x) (flowOfVecField X hv (h s) y) ≤
          δ * ‖X (flowOfVecField X hv s x)‖) →
        ∃ s ∈ Set.Icc (-ε) ε, flowOfVecField X hv (h 0) y = flowOfVecField X hv s x := by
  unfold IsRescalingExpansive; rfl

/-- Komuro's `k*`-expansivity (`\cite{k}`): for every `ε > 0`, there is `δ > 0` such that if
`d(φ_s x, φ_{h s} y) ≤ δ` for all `s : ℝ` and an increasing homeomorphism `h : ℝ ≃ₜ ℝ` fixing `0`,
then `∃ s₀ : ℝ, φ (h s₀) y ∈ φ_[s₀ - ε, s₀ + ε](x)`. Includes the `0 < δ` guard and `∃ s₀`
quantifier missing from lines 249–250 of the source. -/
def IsKStarExpansive (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) : Prop :=
  let φ := flowOfVecField X hv
  ∀ ε > 0, ∃ δ > 0, ∀ (x y : M) (h : ℝ ≃ₜ ℝ), StrictMono h → h 0 = 0 →
    (∀ s : ℝ, dist (φ s x) (φ (h s) y) ≤ δ) →
    ∃ s₀ : ℝ, ∃ t ∈ Set.Icc (s₀ - ε) (s₀ + ε), φ (h s₀) y = φ t x

/-- Definitional unfolding of `IsKStarExpansive`. -/
lemma isKStarExpansive_def (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) :
    IsKStarExpansive X hv =
      (∀ ε > 0, ∃ δ > 0, ∀ (x y : M) (h : ℝ ≃ₜ ℝ), StrictMono h → h 0 = 0 →
        (∀ s : ℝ, dist (flowOfVecField X hv s x) (flowOfVecField X hv (h s) y) ≤ δ) →
        ∃ s₀ : ℝ, ∃ t ∈ Set.Icc (s₀ - ε) (s₀ + ε),
          flowOfVecField X hv (h s₀) y = flowOfVecField X hv t x) := by
  unfold IsKStarExpansive; rfl

@[simp, grind =] lemma isKStarExpansive_iff {X : (x : M) → TangentSpace I x}
    {hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))} :
    IsKStarExpansive X hv ↔
      ∀ ε > 0, ∃ δ > 0, ∀ (x y : M) (h : ℝ ≃ₜ ℝ), StrictMono h → h 0 = 0 →
        (∀ s : ℝ, dist (flowOfVecField X hv s x) (flowOfVecField X hv (h s) y) ≤ δ) →
        ∃ s₀ : ℝ, ∃ t ∈ Set.Icc (s₀ - ε) (s₀ + ε),
          flowOfVecField X hv (h s₀) y = flowOfVecField X hv t x := by
  unfold IsKStarExpansive; rfl

/-- `Sing(X)` is dynamically isolated when it is the maximal invariant set of an open
neighborhood `U ⊇ Sing(X)`. -/
def IsDynamicallyIsolatedSing (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) : Prop :=
  ∃ U : Set M, IsOpen U ∧ singSet X ⊆ U ∧
    ∀ x : M, (∀ t : ℝ, flowOfVecField X hv t x ∈ U) → x ∈ singSet X

/-- Definitional unfolding of `IsDynamicallyIsolatedSing`. -/
lemma isDynamicallyIsolatedSing_def (X : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))) :
    IsDynamicallyIsolatedSing X hv =
      (∃ U : Set M, IsOpen U ∧ singSet X ⊆ U ∧
        ∀ x : M, (∀ t : ℝ, flowOfVecField X hv t x ∈ U) → x ∈ singSet X) := by
  unfold IsDynamicallyIsolatedSing; rfl

@[simp, grind =] lemma isDynamicallyIsolatedSing_iff {X : (x : M) → TangentSpace I x}
    {hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M))} :
    IsDynamicallyIsolatedSing X hv ↔
      ∃ U : Set M, IsOpen U ∧ singSet X ⊆ U ∧
        ∀ x : M, (∀ t : ℝ, flowOfVecField X hv t x ∈ U) → x ∈ singSet X := by
  unfold IsDynamicallyIsolatedSing; rfl

end FlowProperties

section PeriodicAndHyperbolic

/-- Number `v(t)` in `ℕ∞` of primitive periodic orbits of period at most `t`. -/
def periodicOrbitCount {M : Type*} [TopologicalSpace M] (φ : Flow ℝ M) (t : ℝ) : ℕ∞ :=
  {γ : Flow.ClosedOrbit φ | γ.IsPrimitive ∧ γ.period ≤ t}.encard

/-- Number `v_β(t)` in `ℕ∞` of primitive periodic orbits with period in `[t - β, t + β]`. -/
def periodicOrbitCountBetween {M : Type*} [TopologicalSpace M]
    (φ : Flow ℝ M) (t β : ℝ) : ℕ∞ :=
  {γ : Flow.ClosedOrbit φ | γ.IsPrimitive ∧ γ.period ∈ Set.Icc (t - β) (t + β)}.encard

/-- Definitional unfolding of `periodicOrbitCount`. -/
lemma periodicOrbitCount_def {M : Type*} [TopologicalSpace M] (φ : Flow ℝ M) (t : ℝ) :
    periodicOrbitCount φ t =
      {γ : Flow.ClosedOrbit φ | γ.IsPrimitive ∧ γ.period ≤ t}.encard := by
  unfold periodicOrbitCount; rfl

/-- Definitional unfolding of `periodicOrbitCountBetween`. -/
lemma periodicOrbitCountBetween_def {M : Type*} [TopologicalSpace M]
    (φ : Flow ℝ M) (t β : ℝ) :
    periodicOrbitCountBetween φ t β =
      {γ : Flow.ClosedOrbit φ | γ.IsPrimitive ∧ γ.period ∈ Set.Icc (t - β) (t + β)}.encard := by
  unfold periodicOrbitCountBetween; rfl

/-- Hyperbolicity of a singularity `x ∈ Sing(X)`: `X x = 0` and the coordinate derivative
`DX(x)` in the chart at `x` has no eigenvalues on the imaginary axis (`re ≠ 0`). -/
def IsHyperbolicSingularityAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (X : (x : M) → TangentSpace I x) (x : M) : Prop :=
  Dynamics.IsHyperbolicSingularity (Dynamics.ClosingLemma.chartVecField (chartAt H x) X)
    (extChartAt I x x)

/-- Definitional unfolding of `IsHyperbolicSingularityAt`. -/
lemma isHyperbolicSingularityAt_def
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (X : (x : M) → TangentSpace I x) (x : M) :
    IsHyperbolicSingularityAt X x =
      Dynamics.IsHyperbolicSingularity (Dynamics.ClosingLemma.chartVecField (chartAt H x) X)
        (extChartAt I x x) := by
  unfold IsHyperbolicSingularityAt; rfl

@[simp, grind =] lemma isHyperbolicSingularityAt_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {X : (x : M) → TangentSpace I x} {x : M} :
    IsHyperbolicSingularityAt X x ↔
      Dynamics.IsHyperbolicSingularity (Dynamics.ClosingLemma.chartVecField (chartAt H x) X)
        (extChartAt I x x) := by
  unfold IsHyperbolicSingularityAt; rfl

/-- Embedding a $C^r$ vector field section into $C^r$ maps `M → TM`. -/
@[expose] def sectionToContMDiffMap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (r : WithTop ℕ∞) (X : Cₛ^r⟮I; E, fun x : M ↦ TangentSpace I x⟯) :
    C^r⟮I, M; I.tangent, TangentBundle I M⟯ :=
  ⟨fun x ↦ TotalSpace.mk' E x (X x), X.contMDiff⟩

/-- The weak Whitney $C^r$-topology on the space of $C^r$ vector fields
`Cₛ^r⟮I; E, fun x : M ↦ TangentSpace I x⟯`, induced from
`ContMDiffMap.manifoldWeakWhitneyTopology` on `M → TM`. -/
@[instance_reducible, expose]
def crSectionTopology
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (r : WithTop ℕ∞) [IsManifold I r M] [IsManifold I.tangent r (TangentBundle I M)] :
    TopologicalSpace Cₛ^r⟮I; E, fun x : M ↦ TangentSpace I x⟯ :=
  TopologicalSpace.induced (sectionToContMDiffMap r)
    (ContMDiffMap.manifoldWeakWhitneyTopology (I := I) (J := I.tangent) (n := r))

scoped[Papers.arxiv_2506_02383] attribute [instance] crSectionTopology

end PeriodicAndHyperbolic

end ExpansivityConjugacyPeriodicGenericity

section RescaledConjugacyDefs

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {N : Type*} [MetricSpace N] [ChartedSpace H₁ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I₁ y)]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {M : Type*} [MetricSpace M] [ChartedSpace H₂ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I₂ x)]

/-- A map `h : N → M` is rescaled continuous with respect to `(Y, X)` if for every `ε > 0`,
there exists `δ > 0` such that `d(y, y') ≤ δ ‖Y y‖ → d(h y, h y') ≤ ε ‖X (h y)‖`. -/
def IsRescaledContinuous (Y : (y : N) → TangentSpace I₁ y)
    (X : (x : M) → TangentSpace I₂ x) (h : N → M) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ y y' : N,
    dist y y' ≤ δ * ‖Y y‖ → dist (h y) (h y') ≤ ε * ‖X (h y)‖

/-- Definitional unfolding of `IsRescaledContinuous`. -/
lemma isRescaledContinuous_def (Y : (y : N) → TangentSpace I₁ y)
    (X : (x : M) → TangentSpace I₂ x) (h : N → M) :
    IsRescaledContinuous Y X h =
      (∀ ε > 0, ∃ δ > 0, ∀ y y' : N,
        dist y y' ≤ δ * ‖Y y‖ → dist (h y) (h y') ≤ ε * ‖X (h y)‖) := by
  unfold IsRescaledContinuous; rfl

@[simp, grind =] lemma isRescaledContinuous_iff {Y : (y : N) → TangentSpace I₁ y}
    {X : (x : M) → TangentSpace I₂ x} {h : N → M} :
    IsRescaledContinuous Y X h ↔
      ∀ ε > 0, ∃ δ > 0, ∀ y y' : N,
        dist y y' ≤ δ * ‖Y y‖ → dist (h y) (h y') ≤ ε * ‖X (h y)‖ := by
  unfold IsRescaledContinuous; rfl

/-- `h : N ≃ M` is a rescaled homeomorphism if `h` and `h.symm` are both rescaled continuous. -/
def IsRescaledHomeomorph (Y : (y : N) → TangentSpace I₁ y)
    (X : (x : M) → TangentSpace I₂ x) (h : N ≃ M) : Prop :=
  IsRescaledContinuous Y X h ∧ IsRescaledContinuous X Y h.symm

/-- Definitional unfolding of `IsRescaledHomeomorph`. -/
lemma isRescaledHomeomorph_def (Y : (y : N) → TangentSpace I₁ y)
    (X : (x : M) → TangentSpace I₂ x) (h : N ≃ M) :
    IsRescaledHomeomorph Y X h =
      (IsRescaledContinuous Y X h ∧ IsRescaledContinuous X Y h.symm) := by
  unfold IsRescaledHomeomorph; rfl

@[simp, grind =] lemma isRescaledHomeomorph_iff {Y : (y : N) → TangentSpace I₁ y}
    {X : (x : M) → TangentSpace I₂ x} {h : N ≃ M} :
    IsRescaledHomeomorph Y X h ↔
      IsRescaledContinuous Y X h ∧ IsRescaledContinuous X Y h.symm := by
  unfold IsRescaledHomeomorph; rfl

/-- `Y` on `N` and `X` on `M` are rescaled topologically conjugate via `h : N ≃ M` if `h` is a
rescaled homeomorphism intertwining the flows (`φ_t ∘ h = h ∘ ψ_t` for all `t : ℝ`). -/
def IsRescaledConj [CompleteSpace E₁] [IsManifold I₁ 1 N] [BoundarylessManifold I₁ N]
    [CompactSpace N] [CompleteSpace E₂] [IsManifold I₂ 1 M] [BoundarylessManifold I₂ M]
    [CompactSpace M]
    (Y : (y : N) → TangentSpace I₁ y)
    (hY : ContMDiff I₁ I₁.tangent 1 (fun y ↦ (⟨y, Y y⟩ : TangentBundle I₁ N)))
    (X : (x : M) → TangentSpace I₂ x)
    (hX : ContMDiff I₂ I₂.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I₂ M)))
    (h : N ≃ M) : Prop :=
  IsRescaledHomeomorph Y X h ∧
    ∀ t : ℝ, ∀ y : N, flowOfVecField X hX t (h y) = h (flowOfVecField Y hY t y)

/-- Definitional unfolding of `IsRescaledConj`. -/
lemma isRescaledConj_def [CompleteSpace E₁] [IsManifold I₁ 1 N] [BoundarylessManifold I₁ N]
    [CompactSpace N] [CompleteSpace E₂] [IsManifold I₂ 1 M] [BoundarylessManifold I₂ M]
    [CompactSpace M]
    (Y : (y : N) → TangentSpace I₁ y)
    (hY : ContMDiff I₁ I₁.tangent 1 (fun y ↦ (⟨y, Y y⟩ : TangentBundle I₁ N)))
    (X : (x : M) → TangentSpace I₂ x)
    (hX : ContMDiff I₂ I₂.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I₂ M)))
    (h : N ≃ M) :
    IsRescaledConj Y hY X hX h =
      (IsRescaledHomeomorph Y X h ∧
        ∀ t : ℝ, ∀ y : N, flowOfVecField X hX t (h y) = h (flowOfVecField Y hY t y)) := by
  unfold IsRescaledConj; rfl

@[simp, grind =] lemma isRescaledConj_iff [CompleteSpace E₁] [IsManifold I₁ 1 N]
    [BoundarylessManifold I₁ N] [CompactSpace N] [CompleteSpace E₂] [IsManifold I₂ 1 M]
    [BoundarylessManifold I₂ M] [CompactSpace M]
    {Y : (y : N) → TangentSpace I₁ y}
    {hY : ContMDiff I₁ I₁.tangent 1 (fun y ↦ (⟨y, Y y⟩ : TangentBundle I₁ N))}
    {X : (x : M) → TangentSpace I₂ x}
    {hX : ContMDiff I₂ I₂.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I₂ M))}
    {h : N ≃ M} :
    IsRescaledConj Y hY X hX h ↔
      IsRescaledHomeomorph Y X h ∧
        ∀ t : ℝ, ∀ y : N, flowOfVecField X hX t (h y) = h (flowOfVecField Y hY t y) := by
  unfold IsRescaledConj; rfl

end RescaledConjugacyDefs

end

end Papers.arxiv_2506_02383
