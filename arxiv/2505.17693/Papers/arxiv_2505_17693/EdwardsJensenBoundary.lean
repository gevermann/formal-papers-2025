module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gian Maria Dall'Ara, Samuele Mongodi, John
   N. Treuer, "The Levi $q$-core and Property ($P_q$)", arXiv:2505.17693 (v1),
   https://arxiv.org/abs/2505.17693. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.CompactQSubharmonic
public import PaperLib.Analysis.SeveralComplexVariables.PropertyPq
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import TauCeti.Analysis.Complex.QuadraticLeviForm

/-!
# Property ($P_q$), Edwards' Duality Theorem, and the $q$-Jensen Boundary

This module formalizes the first half of Appendix A of Gian Maria Dall'Ara, Samuele Mongodi, and
John N. Treuer, *The Levi $q$-core and Property ($P_q$)* (`arXiv:2505.17693`), developing the
continuous $q$-subharmonic envelope, $q$-Jensen measures, Edwards' theorem (`q_core.tex`,
equation `(A.1)`), the $q$-Jensen boundary characterization of Property ($P_q$) (via
`Complex.HasPropertyPq` from `PaperLib.Analysis.SeveralComplexVariables.PropertyPq`),
continuity-implies-subharmonicity for envelopes, and smooth near-quadratic approximation near
closed balls inside the relative interior of the $q$-Jensen boundary.

## Main declarations

- `jensenEnvelope`, `IsQJensenMeasure`, `jensenEnvelope_eq_sInf_integral`: the continuous
  $q$-subharmonic envelope, $q$-Jensen measures, and Edwards' theorem (`q_core.tex`, equation
  `(A.1)`).
- `qJensenBoundary`, `hasPropertyPq_iff_subset_qJensenBoundary`: the $q$-Jensen boundary and its
  equivalence with `Complex.HasPropertyPq` on compact sets (reusing `Complex.HasPropertyPq` and
  `Complex.hasPropertyPq_iff_sumSmallestEigenvalues` from
  `PaperLib.Analysis.SeveralComplexVariables.PropertyPq`).
- `isCompactQSubharmonic_jensenEnvelope_of_continuousOn`,
  `exists_smooth_isQSubharmonicOn_near_closedBall_of_subset_interior_qJensenBoundary`:
  continuity implies continuous $q$-subharmonicity for the envelope, and smooth near-quadratic
  approximation near closed balls inside the relative interior of the $q$-Jensen boundary.
-/

@[expose] public section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped CompactlySupported ContDiff ENNReal InnerProductSpace Matrix Topology

noncomputable section

namespace Papers.arxiv_2505_17693

/-! ### 1. Continuous $q$-Subharmonic Envelope and $q$-Jensen Measures -/

section JensenEnvelopeAndMeasures

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The **continuous $q$-subharmonic envelope** `f̃(z)` of `f : V → ℝ` on `X ⊆ V`:
$$\tilde{f}(z) = \sup\{\phi(z) : \phi \in P_q(X),\ \phi \le f \text{ on } X\}.$$ -/
def jensenEnvelope (q : ℕ) (X : Set V) (f : V → ℝ) (z : V) : ℝ :=
  sSup {y : ℝ | ∃ φ : V → ℝ,
    Complex.IsCompactQSubharmonic q X φ ∧ (∀ x ∈ X, φ x ≤ f x) ∧ y = φ z}

/-- Definitional unfolding of `jensenEnvelope`. -/
theorem jensenEnvelope_def (q : ℕ) (X : Set V) (f : V → ℝ) (z : V) :
    jensenEnvelope q X f z =
      sSup {y : ℝ | ∃ φ : V → ℝ,
        Complex.IsCompactQSubharmonic q X φ ∧ (∀ x ∈ X, φ x ≤ f x) ∧ y = φ z} :=
  rfl

/-- A Borel probability measure `μ` on `V` is a **$q$-Jensen measure** on `X` centered at `z` if
`μ` is supported on `X` (`μ Xᶜ = 0`) and `φ z ≤ ∫ x, φ x ∂μ` for every `φ ∈ P_q(X)`. -/
def IsQJensenMeasure (q : ℕ) (X : Set V) (z : V) (μ : Measure V) : Prop :=
  IsProbabilityMeasure μ ∧ μ Xᶜ = 0 ∧
    ∀ φ : V → ℝ, Complex.IsCompactQSubharmonic q X φ → φ z ≤ ∫ x, φ x ∂μ

/-- Definitional unfolding of `IsQJensenMeasure`. -/
theorem isQJensenMeasure_def (q : ℕ) (X : Set V) (z : V) (μ : Measure V) :
    IsQJensenMeasure q X z μ =
      (IsProbabilityMeasure μ ∧ μ Xᶜ = 0 ∧
        ∀ φ : V → ℝ, Complex.IsCompactQSubharmonic q X φ → φ z ≤ ∫ x, φ x ∂μ) :=
  rfl

/-- Logical equivalence unfolding `IsQJensenMeasure`. -/
theorem isQJensenMeasure_iff {q : ℕ} {X : Set V} {z : V} {μ : Measure V} :
    IsQJensenMeasure q X z μ ↔
      IsProbabilityMeasure μ ∧ μ Xᶜ = 0 ∧
        ∀ φ : V → ℝ, Complex.IsCompactQSubharmonic q X φ → φ z ≤ ∫ x, φ x ∂μ :=
  Iff.rfl

/-- The Dirac mass at any point `z ∈ X` is a $q$-Jensen measure on `X` centered at `z`. -/
theorem isQJensenMeasure_dirac {q : ℕ} {X : Set V} {z : V} (hz : z ∈ X) :
    IsQJensenMeasure q X z (Measure.dirac z) := by
  refine ⟨Measure.dirac.isProbabilityMeasure, ?_, fun φ _ ↦ ?_⟩
  · have hdir0 : Measure.dirac z {z}ᶜ = 0 := by
      rw [Measure.dirac_apply' z (measurableSet_singleton z).compl,
        indicator_of_notMem (notMem_compl_iff.mpr (mem_singleton z))]
    exact measure_mono_null (compl_subset_compl.mpr (singleton_subset_iff.mpr hz)) hdir0
  · rw [integral_dirac]

omit [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] in
/-- A function continuous on a compact set `X` is integrable with respect to any finite Borel
measure supported on `X`. -/
theorem integrable_of_continuousOn_of_isCompact
    {X : Set V} (hX : IsCompact X) {μ : Measure V} [IsFiniteMeasure μ] (hμX : μ Xᶜ = 0)
    {g : V → ℝ} (hg : ContinuousOn g X) : Integrable g μ := by
  have hae_mem : ∀ᵐ x ∂μ, x ∈ X := ae_iff.mpr hμX
  have hae_eq : g =ᵐ[μ] X.indicator g :=
    hae_mem.mono fun x hx ↦ (indicator_of_mem hx g).symm
  have hmeas_ind : AEStronglyMeasurable (X.indicator g) μ :=
    (aestronglyMeasurable_indicator_iff hX.isClosed.measurableSet).mpr
      (hg.aestronglyMeasurable hX.isClosed.measurableSet)
  have hmeas : AEStronglyMeasurable g μ := hmeas_ind.congr hae_eq.symm
  rcases X.eq_empty_or_nonempty with rfl | hXne
  · refine Integrable.of_bound hmeas 0 ?_
    filter_upwards [hae_mem] with _ hx
    exact False.elim hx
  · obtain ⟨x₀, _, hx₀⟩ := hX.exists_isMaxOn hXne hg.norm
    refine Integrable.of_bound hmeas ‖g x₀‖ ?_
    filter_upwards [hae_mem] with x hx
    exact hx₀ hx

/-- For a continuous function `f` on compact `X` and `z ∈ X`, the set of point values defining
`jensenEnvelope q X f z` is nonempty and bounded above. -/
theorem jensenEnvelope_nonempty_and_bddAbove {q : ℕ} {X : Set V} (hX : IsCompact X)
    {z : V} (hz : z ∈ X) {f : V → ℝ} (hf : ContinuousOn f X) :
    {y : ℝ | ∃ φ : V → ℝ,
      Complex.IsCompactQSubharmonic q X φ ∧ (∀ x ∈ X, φ x ≤ f x) ∧ y = φ z}.Nonempty ∧
    BddAbove {y : ℝ | ∃ φ : V → ℝ,
      Complex.IsCompactQSubharmonic q X φ ∧ (∀ x ∈ X, φ x ≤ f x) ∧ y = φ z} := by
  obtain ⟨x₀, _, hx₀⟩ := hX.exists_isMinOn ⟨z, hz⟩ hf
  refine ⟨⟨f x₀, fun _ ↦ f x₀, Complex.IsCompactQSubharmonic.const q X (f x₀),
    fun x hx ↦ hx₀ hx, rfl⟩, ⟨f z, ?_⟩⟩
  rintro _ ⟨φ, _, hφf, rfl⟩
  exact hφf z hz

/-- Any continuous $q$-subharmonic function `φ ≤ f` on `X` lies below `jensenEnvelope q X f`. -/
theorem le_jensenEnvelope {q : ℕ} {X : Set V} (hX : IsCompact X)
    {z : V} (hz : z ∈ X) {f φ : V → ℝ} (hf : ContinuousOn f X)
    (hφ : Complex.IsCompactQSubharmonic q X φ) (hφf : ∀ x ∈ X, φ x ≤ f x) :
    φ z ≤ jensenEnvelope q X f z :=
  le_csSup (jensenEnvelope_nonempty_and_bddAbove hX hz hf).2 ⟨φ, hφ, hφf, rfl⟩

/-- The envelope `jensenEnvelope q X f` is bounded above by `f` on compact `X`. -/
theorem jensenEnvelope_le {q : ℕ} {X : Set V} (hX : IsCompact X)
    {z : V} (hz : z ∈ X) {f : V → ℝ} (hf : ContinuousOn f X) :
    jensenEnvelope q X f z ≤ f z := by
  refine csSup_le (jensenEnvelope_nonempty_and_bddAbove hX hz hf).1 ?_
  rintro _ ⟨φ, _, hφf, rfl⟩
  exact hφf z hz

/-- If `f` is already continuous $q$-subharmonic on compact `X`, then `jensenEnvelope q X f = f`
on `X`. -/
theorem jensenEnvelope_eq_self_of_isCompactQSubharmonic {q : ℕ} {X : Set V} (hX : IsCompact X)
    {z : V} (hz : z ∈ X) {f : V → ℝ} (hf : Complex.IsCompactQSubharmonic q X f) :
    jensenEnvelope q X f z = f z :=
  le_antisymm (jensenEnvelope_le hX hz hf.continuousOn)
    (le_jensenEnvelope hX hz hf.continuousOn hf fun _ _ ↦ le_rfl)

/-! ### 2. Edwards' Theorem -/

/-- **Edwards' Theorem** (`q_core.tex`, equation `(A.1)`): for a compact set `X ⊆ V`, a point
`z ∈ X`, and a continuous function `f` on `X`,
$$\tilde{f}(z) = \inf\left\{\int_X f\,d\mu : \mu \in J_{q, z}(X)\right\}.$$ -/
theorem jensenEnvelope_eq_sInf_integral {q : ℕ} {X : Set V} (hX : IsCompact X)
    {z : V} (hz : z ∈ X) {f : V → ℝ} (hf : ContinuousOn f X) :
    jensenEnvelope q X f z =
      sInf {y : ℝ | ∃ μ : Measure V, IsQJensenMeasure q X z μ ∧ y = ∫ x, f x ∂μ} := by
  classical
  let Sμ : Set ℝ :=
    {y : ℝ | ∃ μ : Measure V, IsQJensenMeasure q X z μ ∧ y = ∫ x, f x ∂μ}
  have hSμ_ne : Sμ.Nonempty :=
    ⟨∫ x, f x ∂(Measure.dirac z), Measure.dirac z, isQJensenMeasure_dirac hz, rfl⟩
  have hSμ_lb : ∀ y ∈ Sμ, jensenEnvelope q X f z ≤ y := by
    rintro _ ⟨μ, hμ, rfl⟩
    have : IsProbabilityMeasure μ := hμ.1
    refine csSup_le (jensenEnvelope_nonempty_and_bddAbove hX hz hf).1 ?_
    rintro _ ⟨φ, hφ, hφf, rfl⟩
    refine (hμ.2.2 φ hφ).trans (integral_mono_ae
      (integrable_of_continuousOn_of_isCompact hX hμ.2.1 hφ.continuousOn)
      (integrable_of_continuousOn_of_isCompact hX hμ.2.1 hf) ?_)
    exact (ae_iff.mpr hμ.2.1).mono fun x hx ↦ hφf x hx
  have hle : jensenEnvelope q X f z ≤ sInf Sμ := le_csInf hSμ_ne hSμ_lb
  refine le_antisymm hle (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  let α : ℝ := jensenEnvelope q X f z
  have : CompactSpace ↥X := isCompact_iff_compactSpace.mp hX
  let fX : C(↥X, ℝ) := ⟨fun x : ↥X ↦ f x.1, continuousOn_iff_continuous_domRestrict.mp hf⟩
  let s : Set C(↥X, ℝ) := {g : C(↥X, ℝ) | ∀ x : ↥X, g x < fX x}
  let t : Set C(↥X, ℝ) :=
    {g : C(↥X, ℝ) | ∃ φ : V → ℝ,
      Complex.IsCompactQSubharmonic q X φ ∧ α + ε ≤ φ z ∧ ∀ x : ↥X, g x = φ x.1}
  have hs_conv : Convex ℝ s := by
    intro g₁ hg₁ g₂ hg₂ a b ha hb hab x
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_add] at hab
      subst hab
      simpa using hg₂ x
    · calc a * g₁ x + b * g₂ x
          < a * fX x + b * fX x :=
            add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hg₁ x) ha_pos)
              (mul_le_mul_of_nonneg_left (hg₂ x).le hb)
        _ = (a + b) * fX x := by ring
        _ = fX x := by rw [hab, one_mul]
  have hs_open : IsOpen s := by
    rw [Metric.isOpen_iff]
    intro g₀ hg₀
    have : Nonempty ↥X := ⟨⟨z, hz⟩⟩
    obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
      (fX.continuous.sub g₀.continuous).continuousOn
    have hδ : 0 < fX x₀ - g₀ x₀ := sub_pos.mpr (hg₀ x₀)
    refine ⟨fX x₀ - g₀ x₀, hδ, fun g hg x ↦ ?_⟩
    have hdist : |g x - g₀ x| < fX x₀ - g₀ x₀ :=
      (ContinuousMap.norm_coe_le_norm (g - g₀) x).trans_lt (mem_ball_iff_norm.mp hg)
    have hsub : g x - g₀ x < fX x₀ - g₀ x₀ := lt_of_abs_lt hdist
    have hx₀_le : fX x₀ - g₀ x₀ ≤ fX x - g₀ x := hx₀ (mem_univ x)
    linarith
  have ht_conv : Convex ℝ t := by
    rintro g₁ ⟨φ₁, hφ₁, hφ₁z, hg₁⟩ g₂ ⟨φ₂, hφ₂, hφ₂z, hg₂⟩ a b ha hb hab
    refine ⟨fun w ↦ a * φ₁ w + b * φ₂ w,
      (hφ₁.const_smul ha).add (hφ₂.const_smul hb), ?_, fun x ↦ ?_⟩
    · calc α + ε = (a + b) * (α + ε) := by rw [hab, one_mul]
        _ = a * (α + ε) + b * (α + ε) := by ring
        _ ≤ a * φ₁ z + b * φ₂ z :=
          add_le_add (mul_le_mul_of_nonneg_left hφ₁z ha) (mul_le_mul_of_nonneg_left hφ₂z hb)
    · simp [hg₁ x, hg₂ x]
  have hdisj : Disjoint s t := by
    rw [Set.disjoint_left]
    rintro g hgs ⟨φ, hφ, hφz, hgφ⟩
    have hφf : ∀ x ∈ X, φ x ≤ f x := fun x hx ↦ by
      have := hgs ⟨x, hx⟩
      rw [hgφ ⟨x, hx⟩] at this
      exact this.le
    have hle_α : φ z ≤ α := le_jensenEnvelope hX hz hf hφ hφf
    linarith
  obtain ⟨L, u, hLs, hLt⟩ := geometric_hahn_banach_open hs_conv hs_open ht_conv hdisj
  have hL_nonneg : ∀ h : C(↥X, ℝ), (∀ x : ↥X, 0 ≤ h x) → 0 ≤ L h := by
    intro h hh
    by_contra! hneg
    let g₀ : C(↥X, ℝ) := fX - ContinuousMap.const ↥X 1
    have hg₀ : g₀ ∈ s := fun x ↦ by
      simp only [g₀, ContinuousMap.sub_apply, ContinuousMap.const_apply, sub_lt_self_iff,
        zero_lt_one]
    let c : ℝ := (|L g₀ - u| + 1) / (-L h)
    have hc : 0 < c := div_pos (by positivity) (neg_pos.mpr hneg)
    have hmem : g₀ - c • h ∈ s := fun x ↦ by
      have h1 : g₀ x < fX x := hg₀ x
      have h2 : 0 ≤ c * h x := mul_nonneg hc.le (hh x)
      simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul]
      linarith
    have hlt : L g₀ - c * L h < u := by
      simpa [map_sub, map_smul, smul_eq_mul] using hLs (g₀ - c • h) hmem
    have hcL : -(c * L h) = |L g₀ - u| + 1 := by
      rw [← mul_neg]
      exact div_mul_cancel₀ _ (ne_of_gt (neg_pos.mpr hneg))
    have habs : -(L g₀ - u) ≤ |L g₀ - u| := neg_le_abs _
    linarith
  have hL1_pos : 0 < L 1 := by
    rcases lt_trichotomy (L 1) 0 with hlt | heq | hgt
    · exact False.elim ((hL_nonneg 1 fun _ ↦ zero_le_one).not_gt hlt)
    · have hzero : ∀ g : C(↥X, ℝ), L g = 0 := fun g ↦ by
        have hup : g ≤ ‖g‖ • (1 : C(↥X, ℝ)) := fun x ↦ by
          simpa using (Real.le_norm_self (g x)).trans (ContinuousMap.norm_coe_le_norm g x)
        have hlo : (-(‖g‖)) • (1 : C(↥X, ℝ)) ≤ g := fun x ↦ by
          have := (neg_abs_le (g x)).trans' (neg_le_neg (ContinuousMap.norm_coe_le_norm g x))
          simpa using this
        have h1 : 0 ≤ L (‖g‖ • (1 : C(↥X, ℝ)) - g) :=
          hL_nonneg _ fun x ↦ sub_nonneg.mpr (hup x)
        have h2 : 0 ≤ L (g - (-(‖g‖)) • (1 : C(↥X, ℝ))) :=
          hL_nonneg _ fun x ↦ sub_nonneg.mpr (hlo x)
        rw [map_sub, map_smul, smul_eq_mul, heq, mul_zero, zero_sub] at h1
        rw [map_sub, map_smul, smul_eq_mul, heq, mul_zero, sub_zero] at h2
        linarith
      have hg₀ : fX - ContinuousMap.const ↥X 1 ∈ s := fun x ↦ by
        simp only [ContinuousMap.sub_apply, ContinuousMap.const_apply, sub_lt_self_iff,
          zero_lt_one]
      have hg₁ : ContinuousMap.const ↥X (α + ε) ∈ t :=
        ⟨fun _ ↦ α + ε, Complex.IsCompactQSubharmonic.const q X (α + ε), le_rfl, fun _ ↦ rfl⟩
      have h1 := hLs _ hg₀
      have h2 := hLt _ hg₁
      rw [hzero] at h1 h2
      linarith
    · exact hgt
  let Λ₀ : C(↥X, ℝ) →ₗ[ℝ] ℝ := (L 1)⁻¹ • L.toLinearMap
  let u₀ : ℝ := (L 1)⁻¹ * u
  have hΛ₀_one : Λ₀ 1 = 1 := by simp [Λ₀, inv_mul_cancel₀ hL1_pos.ne']
  have hΛ₀_nonneg : ∀ h : C(↥X, ℝ), (∀ x : ↥X, 0 ≤ h x) → 0 ≤ Λ₀ h := fun h hh ↦
    mul_nonneg (inv_nonneg.mpr hL1_pos.le) (hL_nonneg h hh)
  have hΛ₀_s : ∀ g ∈ s, Λ₀ g < u₀ := fun g hg ↦
    mul_lt_mul_of_pos_left (hLs g hg) (inv_pos.mpr hL1_pos)
  have hΛ₀_t : ∀ g ∈ t, u₀ ≤ Λ₀ g := fun g hg ↦
    mul_le_mul_of_nonneg_left (hLt g hg) (inv_nonneg.mpr hL1_pos.le)
  have hu₀_le : u₀ ≤ α + ε := by
    have hconst_t : ContinuousMap.const ↥X (α + ε) ∈ t :=
      ⟨fun _ ↦ α + ε, Complex.IsCompactQSubharmonic.const q X (α + ε), le_rfl, fun _ ↦ rfl⟩
    have h1 := hΛ₀_t _ hconst_t
    have h2 : ContinuousMap.const ↥X (α + ε) = (α + ε) • (1 : C(↥X, ℝ)) := by ext; simp
    rw [h2, map_smul, smul_eq_mul, hΛ₀_one, mul_one] at h1
    exact h1
  have hΛ₀_fX : Λ₀ fX ≤ α + ε := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hmem : fX - δ • (1 : C(↥X, ℝ)) ∈ s := fun x ↦ by simp [hδ]
    have h1 := hΛ₀_s _ hmem
    rw [map_sub, map_smul, smul_eq_mul, hΛ₀_one, mul_one] at h1
    linarith
  have hΛ₀_qsub : ∀ (φ : V → ℝ) (hφ : Complex.IsCompactQSubharmonic q X φ),
      φ z ≤ Λ₀ ⟨fun x : ↥X ↦ φ x.1,
        continuousOn_iff_continuous_domRestrict.mp hφ.continuousOn⟩ := by
    intro φ hφ
    let φX : C(↥X, ℝ) :=
      ⟨fun x : ↥X ↦ φ x.1, continuousOn_iff_continuous_domRestrict.mp hφ.continuousOn⟩
    by_contra! hlt
    let lam : ℝ := (|u₀ - (α + ε)| + 1) / (φ z - Λ₀ φX)
    have hlam : 0 < lam := div_pos (by positivity) (sub_pos.mpr hlt)
    let ψ : V → ℝ := fun w ↦ lam * φ w + (-lam * φ z + (α + ε))
    have hψ : Complex.IsCompactQSubharmonic q X ψ :=
      (hφ.const_smul hlam.le).add (Complex.IsCompactQSubharmonic.const q X _)
    have hψz : α + ε ≤ ψ z := by dsimp [ψ]; linarith
    let ψX : C(↥X, ℝ) := lam • φX + (-lam * φ z + (α + ε)) • (1 : C(↥X, ℝ))
    have hφX_apply (x : ↥X) : φX x = φ x.1 := rfl
    have hψX_t : ψX ∈ t := ⟨ψ, hψ, hψz, fun x ↦ by simp [ψX, ψ, hφX_apply]⟩
    have h1 := hΛ₀_t ψX hψX_t
    have h2 : Λ₀ ψX = lam * (Λ₀ φX - φ z) + (α + ε) := by
      simp only [ψX, map_add, map_smul, smul_eq_mul, hΛ₀_one, mul_one]
      ring
    rw [h2] at h1
    have hlam_eq : lam * (φ z - Λ₀ φX) = |u₀ - (α + ε)| + 1 :=
      div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'
    have habs : -(u₀ - (α + ε)) ≤ |u₀ - (α + ε)| := neg_le_abs _
    linarith [hu₀_le, hlam_eq, habs]
  let Λc : C_c(↥X, ℝ) →ₚ[ℝ] ℝ :=
    PositiveLinearMap.mk₀
      { toFun := fun g ↦ Λ₀ g.toContinuousMap
        map_add' := fun g₁ g₂ ↦ Λ₀.map_add g₁.toContinuousMap g₂.toContinuousMap
        map_smul' := fun c g ↦ Λ₀.map_smul c g.toContinuousMap }
      (fun g hg ↦ hΛ₀_nonneg g.toContinuousMap hg)
  let μ₀ : Measure ↥X := RealRMK.rieszMeasure Λc
  have : IsFiniteMeasure (RealRMK.rieszMeasure Λc) := inferInstance
  have hμ₀_int : ∀ g : C(↥X, ℝ), ∫ x : ↥X, g x ∂μ₀ = Λ₀ g := fun g ↦ by
    let gc : C_c(↥X, ℝ) := ⟨g, HasCompactSupport.of_compactSpace g⟩
    exact RealRMK.integral_rieszMeasure Λc gc
  have hμ₀_prob : IsProbabilityMeasure μ₀ := by
    refine ⟨?_⟩
    have h1 : ∫ x : ↥X, (1 : ℝ) ∂μ₀ = 1 := by
      simpa [hΛ₀_one] using hμ₀_int 1
    rw [integral_const, measureReal_def, smul_eq_mul, mul_one] at h1
    have hfin : μ₀ univ ≠ ⊤ := measure_ne_top (RealRMK.rieszMeasure Λc) univ
    rw [← ENNReal.ofReal_toReal hfin, h1, ENNReal.ofReal_one]
  let μ : Measure V := μ₀.map Subtype.val
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [Measure.map_apply continuous_subtype_val.measurable MeasurableSet.univ, preimage_univ]
    exact hμ₀_prob.measure_univ
  have : IsProbabilityMeasure μ := hμ_prob
  have hμ_supp : μ Xᶜ = 0 := by
    rw [Measure.map_apply continuous_subtype_val.measurable hX.isClosed.measurableSet.compl]
    simp
  have hμ_qsub : ∀ φ : V → ℝ, Complex.IsCompactQSubharmonic q X φ → φ z ≤ ∫ x, φ x ∂μ := by
    intro φ hφ
    let φX : C(↥X, ℝ) :=
      ⟨fun x : ↥X ↦ φ x.1, continuousOn_iff_continuous_domRestrict.mp hφ.continuousOn⟩
    have hint_φ : ∫ x, φ x ∂μ = ∫ x : ↥X, φX x ∂μ₀ :=
      integral_map continuous_subtype_val.aemeasurable
        (integrable_of_continuousOn_of_isCompact hX hμ_supp hφ.continuousOn).aestronglyMeasurable
    rw [hint_φ, hμ₀_int φX]
    exact hΛ₀_qsub φ hφ
  have hμ_mem : IsQJensenMeasure q X z μ := ⟨hμ_prob, hμ_supp, hμ_qsub⟩
  have hμ_f : ∫ x, f x ∂μ ≤ α + ε := by
    have hint_f : ∫ x, f x ∂μ = ∫ x : ↥X, fX x ∂μ₀ :=
      integral_map continuous_subtype_val.aemeasurable
        (integrable_of_continuousOn_of_isCompact hX hμ_supp hf).aestronglyMeasurable
    rw [hint_f, hμ₀_int fX]
    exact hΛ₀_fX
  exact (csInf_le ⟨jensenEnvelope q X f z, hSμ_lb⟩
    (⟨μ, hμ_mem, rfl⟩ : (∫ x, f x ∂μ) ∈ Sμ)).trans hμ_f

end JensenEnvelopeAndMeasures

/-! ### 3. The $q$-Jensen Boundary and Equivalence with Property ($P_q$) -/

section QJensenBoundary

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The **$q$-Jensen boundary** `J_q(X)` of `X ⊆ V`: the set of points `z ∈ X` whose only
$q$-Jensen measure on `X` is the Dirac mass `Measure.dirac z`. -/
def qJensenBoundary (q : ℕ) (X : Set V) : Set V :=
  {z ∈ X | ∀ μ : Measure V, IsQJensenMeasure q X z μ → μ = Measure.dirac z}

/-- Definitional unfolding of `qJensenBoundary`. -/
theorem qJensenBoundary_def (q : ℕ) (X : Set V) :
    qJensenBoundary q X =
      {z ∈ X | ∀ μ : Measure V, IsQJensenMeasure q X z μ → μ = Measure.dirac z} :=
  rfl

/-- Membership characterization for `qJensenBoundary`. -/
@[simp]
theorem mem_qJensenBoundary_iff {q : ℕ} {X : Set V} {z : V} :
    z ∈ qJensenBoundary q X ↔
      z ∈ X ∧ ∀ μ : Measure V, IsQJensenMeasure q X z μ → μ = Measure.dirac z :=
  Iff.rfl

/-- On `qJensenBoundary q X`, the continuous $q$-subharmonic envelope of any continuous function
agrees with the function itself. -/
theorem jensenEnvelope_eq_self_of_mem_qJensenBoundary {q : ℕ} {X : Set V} (hX : IsCompact X)
    {z : V} (hz : z ∈ qJensenBoundary q X) {f : V → ℝ} (hf : ContinuousOn f X) :
    jensenEnvelope q X f z = f z := by
  rw [jensenEnvelope_eq_sInf_integral hX hz.1 hf]
  have hset : {y : ℝ | ∃ μ : Measure V, IsQJensenMeasure q X z μ ∧ y = ∫ x, f x ∂μ} = {f z} := by
    ext y
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨μ, hμ, rfl⟩
      rw [hz.2 μ hμ, integral_dirac]
    · rintro rfl
      exact ⟨Measure.dirac z, isQJensenMeasure_dirac hz.1, by rw [integral_dirac]⟩
  rw [hset, csInf_singleton]

omit [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] in
private lemma eq_dirac_of_integral_norm_sq_sub_le_zero
    {X : Set V} (hX : IsCompact X) {z : V}
    {μ : Measure V} [IsProbabilityMeasure μ] (hμX : μ Xᶜ = 0)
    (hint : ∫ x, ‖x - z‖ ^ 2 ∂μ ≤ 0) :
    μ = Measure.dirac z := by
  have hcont : ContinuousOn (fun x : V ↦ ‖x - z‖ ^ 2) X :=
    ((continuous_id.sub continuous_const).norm.pow 2).continuousOn
  have h_int : Integrable (fun x : V ↦ ‖x - z‖ ^ 2) μ :=
    integrable_of_continuousOn_of_isCompact hX hμX hcont
  have h_eq0 : ∫ x, ‖x - z‖ ^ 2 ∂μ = 0 :=
    le_antisymm hint (integral_nonneg fun _ ↦ sq_nonneg _)
  have hae : ∀ᵐ x ∂μ, x = z := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) h_int).mp h_eq0] with x hx
    simpa [sub_eq_zero] using sq_eq_zero_iff.mp hx
  have hcompl : μ {z}ᶜ = 0 := by
    have hset : ({z}ᶜ : Set V) = {x | ¬x = z} := by ext; simp
    rw [hset]
    exact ae_iff.mp hae
  ext s hs
  by_cases hzs : z ∈ s
  · rw [Measure.dirac_apply_of_mem hzs]
    have hsc : μ sᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr (singleton_subset_iff.mpr hzs)) hcompl
    have huniv := (prob_compl_eq_zero_iff hs).mp hsc
    simpa using huniv
  · rw [Measure.dirac_apply' z hs, indicator_of_notMem hzs]
    exact measure_mono_null (subset_compl_singleton_iff.mpr hzs) hcompl

omit [FiniteDimensional ℂ V] [MeasurableSpace V] [BorelSpace V] in
private lemma re_leviForm_norm_sq_sub (z x v : V) :
    (TauCeti.leviForm (fun w : V ↦ ‖w - z‖ ^ 2) x v v).re = ‖v‖ ^ 2 := by
  have hshift : ContDiff ℂ 2 (fun w : V ↦ w - z) := contDiff_id.sub contDiff_const
  have hd : HasFDerivAt (fun w : V ↦ w - z) (ContinuousLinearMap.id ℂ V) x := by
    simpa using (hasFDerivAt_id x).sub_const z
  have hc := TauCeti.leviForm_comp_apply (b := x)
    ((contDiff_norm_sq ℂ).contDiffAt (x := x - z))
    (hshift.contDiffAt (x := x)) v v
  rw [hd.fderiv, TauCeti.leviForm_norm_sq] at hc
  change (TauCeti.leviForm (fun w : V ↦ ‖w - z‖ ^ 2) x v v) = ⟪v, v⟫_ℂ at hc
  rw [hc, inner_self_eq_norm_sq_to_K]
  norm_cast

private lemma exists_isCompactQSubharmonic_max_approx_of_isCompact
    {q : ℕ} {X K : Set V} (hX : IsCompact X) (hK : IsCompact K) (hKX : K ⊆ X)
    {f : V → ℝ} (hf : ContinuousOn f X)
    (heq : ∀ z ∈ K, jensenEnvelope q X f z = f z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : V → ℝ, Complex.IsCompactQSubharmonic q X g ∧
      (∀ x ∈ X, g x ≤ f x) ∧ ∀ z ∈ K, f z - ε < g z := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · rcases X.eq_empty_or_nonempty with rfl | hXne
    · exact ⟨fun _ ↦ 0, Complex.IsCompactQSubharmonic.const q ∅ 0,
        fun _ hz ↦ False.elim hz, fun _ hz ↦ False.elim hz⟩
    · obtain ⟨y₀, _, hy₀⟩ := hX.exists_isMinOn hXne hf
      exact ⟨fun _ ↦ f y₀, Complex.IsCompactQSubharmonic.const q X (f y₀),
        fun x hx ↦ hy₀ hx, fun _ hz ↦ False.elim hz⟩
  · have hchoose : ∀ p : ↥K, ∃ (φ : V → ℝ) (δ : ℝ),
        0 < δ ∧ Complex.IsCompactQSubharmonic q X φ ∧
        (∀ x ∈ X, φ x ≤ f x) ∧
        ∀ z ∈ K ∩ Metric.ball p.1 δ, f z - ε < φ z := by
      intro p
      have hpX : p.1 ∈ X := hKX p.2
      have hsup_gt : f p.1 - ε / 3 < jensenEnvelope q X f p.1 := by
        rw [heq p.1 p.2]
        linarith
      obtain ⟨_, ⟨φ, hφ, hφf, rfl⟩, hφp⟩ :=
        exists_lt_of_lt_csSup (jensenEnvelope_nonempty_and_bddAbove hX hpX hf).1 hsup_gt
      obtain ⟨δ₁, hδ₁, hφ_cont⟩ := Metric.continuousOn_iff.mp hφ.continuousOn p.1 hpX
        (ε / 3) (by positivity)
      obtain ⟨δ₂, hδ₂, hf_cont⟩ := Metric.continuousOn_iff.mp hf p.1 hpX
        (ε / 3) (by positivity)
      refine ⟨φ, min δ₁ δ₂, lt_min hδ₁ hδ₂, hφ, hφf, fun z hz ↦ ?_⟩
      have hzX : z ∈ X := hKX hz.1
      have hd1 : dist z p.1 < δ₁ := (mem_ball.mp hz.2).trans_le (min_le_left _ _)
      have hd2 : dist z p.1 < δ₂ := (mem_ball.mp hz.2).trans_le (min_le_right _ _)
      have h1 : |φ z - φ p.1| < ε / 3 := by simpa [Real.dist_eq] using hφ_cont z hzX hd1
      have h2 : |f z - f p.1| < ε / 3 := by simpa [Real.dist_eq] using hf_cont z hzX hd2
      have h1' : -(ε / 3) < φ z - φ p.1 := neg_lt_of_abs_lt h1
      have h2' : f z - f p.1 < ε / 3 := lt_of_abs_lt h2
      linarith
    choose φ δ hδ hφ hφf hφ_ball using hchoose
    have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
    obtain ⟨s, _, hs⟩ := isCompact_univ.elim_nhds_subcover
      (fun p : ↥K ↦ Subtype.val ⁻¹' Metric.ball p.1 (δ p))
      (fun p _ ↦ (isOpen_ball.preimage continuous_subtype_val).mem_nhds
        (mem_ball_self (hδ p)))
    have hs_ne : s.Nonempty := by
      rcases s.eq_empty_or_nonempty with rfl | hne
      · obtain ⟨p₀⟩ := hKne.to_subtype
        have := hs (mem_univ p₀)
        simp at this
      · exact hne
    suffices hfold : ∀ t : Finset ↥K, t.Nonempty →
        ∃ g : V → ℝ, Complex.IsCompactQSubharmonic q X g ∧
          (∀ x ∈ X, g x ≤ f x) ∧
          ∀ p ∈ t, ∀ z ∈ K ∩ Metric.ball p.1 (δ p), f z - ε < g z by
      obtain ⟨g, hg, hgf, hgt⟩ := hfold s hs_ne
      refine ⟨g, hg, hgf, fun z hz ↦ ?_⟩
      obtain ⟨p', hp's, hzp'⟩ := mem_iUnion₂.mp (hs (mem_univ (⟨z, hz⟩ : ↥K)))
      exact hgt p' hp's z ⟨hz, hzp'⟩
    intro t ht
    exact ht.cons_induction
      (motive := fun t _ ↦ ∃ g : V → ℝ, Complex.IsCompactQSubharmonic q X g ∧
        (∀ x ∈ X, g x ≤ f x) ∧ ∀ p ∈ t, ∀ z ∈ K ∩ Metric.ball p.1 (δ p), f z - ε < g z)
      (fun p ↦ ⟨φ p, hφ p, hφf p, fun p' hp' z hz ↦ by
        rw [Finset.mem_singleton] at hp'
        rw [hp'] at hz
        exact hφ_ball p z hz⟩)
      (fun p t _ _ ih ↦ by
        obtain ⟨g₁, hg₁, hg₁f, hg₁t⟩ := ih
        refine ⟨fun z ↦ Max.max (φ p z) (g₁ z), (hφ p).max hg₁,
          fun x hx ↦ max_le (hφf p x hx) (hg₁f x hx), fun p' hp' z hz ↦ ?_⟩
        rw [Finset.mem_cons] at hp'
        rcases hp' with heq' | hp't
        · rw [heq'] at hz
          exact (hφ_ball p z hz).trans_le (le_max_left _ _)
        · exact (hg₁t p' hp't z hz).trans_le (le_max_right _ _))

/-- **Characterizing Property ($P_q$) via the $q$-Jensen boundary** (`q_core.tex`, Section A):
for `1 ≤ q` and compact `X ⊆ V`, `X` satisfies Property ($P_q$) if and only if every point of `X`
lies in the $q$-Jensen boundary `qJensenBoundary q X`. -/
theorem hasPropertyPq_iff_subset_qJensenBoundary {q : ℕ} (hq : 1 ≤ q)
    {X : Set V} (hX : IsCompact X) :
    Complex.HasPropertyPq q X ↔ X ⊆ qJensenBoundary q X := by
  let _ : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal ℂ V
  constructor
  · intro hPq z hz
    rw [Complex.hasPropertyPq_iff] at hPq
    rw [mem_qJensenBoundary_iff]
    refine ⟨hz, fun μ hμ ↦ ?_⟩
    have : IsProbabilityMeasure μ := hμ.1
    refine eq_dirac_of_integral_norm_sq_sub_le_zero hX hμ.2.1 ?_
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    let M : ℝ := (q : ℝ) / ε + 1
    have hM : 0 < M := by positivity
    obtain ⟨U, φ, hU, hXU, hφc, hφ01, hφlevi⟩ := hPq M hM
    let c : ℝ := M / (q : ℝ)
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have hc : 0 < c := div_pos hM hq_pos
    let ψ : V → ℝ := fun x ↦ φ x - c * ‖x - z‖ ^ 2
    have hψc : ContDiffOn ℝ 2 ψ U :=
      hφc.sub (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).const_smul c).contDiffOn
    have hψ_qsub : Complex.IsQSubharmonicOn q ψ U := by
      refine (Complex.isQSubharmonicOn_iff_forall_orthonormal_re_leviForm_nonneg hU hψc).mpr
        fun x hx v hv ↦ ?_
      have h1 : ContDiffAt ℝ 2 φ x := hφc.contDiffAt (hU.mem_nhds hx)
      have h2 : ContDiffAt ℝ 2 (fun w : V ↦ (-c) * ‖w - z‖ ^ 2) x :=
        (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).const_smul (-c)).contDiffAt
      have hsum_eq_fn : ψ = φ + fun w : V ↦ (-c) * ‖w - z‖ ^ 2 := by
        ext w; dsimp [ψ]; ring
      have hsmul_eq : (fun w : V ↦ (-c) * ‖w - z‖ ^ 2) = (-c) • fun w : V ↦ ‖w - z‖ ^ 2 := rfl
      have hlevi_eq : ∑ r : Fin q, (TauCeti.leviForm ψ x (v r) (v r)).re =
          (∑ r : Fin q, (TauCeti.leviForm φ x (v r) (v r)).re) - c * (q : ℝ) := by
        rw [hsum_eq_fn, TauCeti.leviForm_add h1 h2, hsmul_eq, TauCeti.leviForm_smul]
        simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, Complex.add_re,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          re_leviForm_norm_sq_sub]
        have horth : ∀ r : Fin q, ‖v r‖ ^ 2 = 1 := fun r ↦ by
          rw [hv.1 r, one_pow]
        simp_rw [horth, mul_one]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring
      rw [hlevi_eq]
      have hcq : c * (q : ℝ) = M := div_mul_cancel₀ M hq_pos.ne'
      linarith [hφlevi x hx v hv]
    have hψ_comp : Complex.IsCompactQSubharmonic q X ψ :=
      Complex.IsCompactQSubharmonic.of_isQSubharmonicOn hU hXU hψ_qsub
    have hφ_int : Integrable φ μ :=
      integrable_of_continuousOn_of_isCompact hX hμ.2.1 (hφc.continuousOn.mono hXU)
    have hnorm_int : Integrable (fun x : V ↦ c * ‖x - z‖ ^ 2) μ :=
      integrable_of_continuousOn_of_isCompact hX hμ.2.1
        ((continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)).continuousOn)
    have hjensen := hμ.2.2 ψ hψ_comp
    have hψz : ψ z = φ z := by simp [ψ]
    rw [hψz, integral_sub hφ_int hnorm_int, integral_const_mul] at hjensen
    have hφ_le_one : ∫ x, φ x ∂μ ≤ ∫ _, (1 : ℝ) ∂μ := by
      refine integral_mono_ae hφ_int (integrable_const 1) ?_
      exact (ae_iff.mpr hμ.2.1).mono fun x hx ↦ (hφ01 x (hXU hx)).2
    rw [integral_const, probReal_univ, smul_eq_mul, mul_one] at hφ_le_one
    have hφz_nonneg : 0 ≤ φ z := (hφ01 z (hXU hz)).1
    have hmul_le : c * ∫ x, ‖x - z‖ ^ 2 ∂μ ≤ 1 := by linarith
    have hint_le : ∫ x, ‖x - z‖ ^ 2 ∂μ ≤ 1 / c := by
      rwa [le_div_iff₀' hc]
    have h1c : 1 / c ≤ ε := by
      have hM_ge : (q : ℝ) / ε < M := by dsimp [M]; linarith
      calc 1 / c = (q : ℝ) / M := by dsimp [c]; rw [one_div_div]
        _ ≤ (q : ℝ) / ((q : ℝ) / ε) :=
          div_le_div_of_nonneg_left hq_pos.le (div_pos hq_pos hε) hM_ge.le
        _ = ε := by rw [div_div_eq_mul_div, mul_div_cancel_left₀ ε hq_pos.ne']
    exact hint_le.trans h1c
  · intro hsub
    rw [Complex.hasPropertyPq_iff]
    intro M hM
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    let c : ℝ := (2 * M + 1) / (q : ℝ)
    have hc : 0 < c := div_pos (by linarith) hq_pos
    let f : V → ℝ := fun z ↦ -c * ‖z‖ ^ 2
    have hf_cont : ContinuousOn f X :=
      (continuous_const.mul (continuous_norm.pow 2)).continuousOn
    obtain ⟨g, hg, hgf, hgf_gt⟩ := exists_isCompactQSubharmonic_max_approx_of_isCompact
      hX hX Subset.rfl hf_cont
      (fun z hz ↦ jensenEnvelope_eq_self_of_mem_qJensenBoundary hX (hsub hz) hf_cont)
      (by norm_num : (0 : ℝ) < 1 / 4)
    obtain ⟨U₀, u, hU₀, hXU₀, hu_cinf, hu_qsub, hug⟩ :=
      hg.exists_smooth_approx hX (by norm_num : (0 : ℝ) < 1 / 4)
    have hquad_cont : Continuous (fun z : V ↦ c * ‖z‖ ^ 2) :=
      continuous_const.mul (continuous_norm.pow 2)
    let U : Set V := U₀ ∩ ((fun z : V ↦ u z + c * ‖z‖ ^ 2) ⁻¹' Ioo (-1) 1)
    have hU : IsOpen U :=
      (hu_qsub.continuousOn.add hquad_cont.continuousOn).isOpen_inter_preimage hU₀ isOpen_Ioo
    have hXU : X ⊆ U := by
      intro z hz
      refine ⟨hXU₀ hz, ?_⟩
      have h1 : |u z - g z| < 1 / 4 := hug z hz
      have h2 : g z ≤ -c * ‖z‖ ^ 2 := hgf z hz
      have h3 : -c * ‖z‖ ^ 2 - 1 / 4 < g z := hgf_gt z hz
      have h1_lo : -(1 / 4 : ℝ) < u z - g z := neg_lt_of_abs_lt h1
      have h1_hi : u z - g z < 1 / 4 := lt_of_abs_lt h1
      simp only [mem_preimage, mem_Ioo]
      constructor <;> linarith
    let φ : V → ℝ := fun z ↦ (u z + c * ‖z‖ ^ 2 + 1) / 2
    have hquad_c2 : ContDiff ℝ 2 (fun z : V ↦ c * ‖z‖ ^ 2) :=
      (contDiff_norm_sq ℝ).const_smul c
    have hφc : ContDiffOn ℝ 2 φ U :=
      (((hu_cinf.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).mono inter_subset_left).add
        hquad_c2.contDiffOn |>.add contDiffOn_const).div_const 2
    refine ⟨U, φ, hU, hXU, hφc, fun z hz ↦ ?_, fun z hz v hv ↦ ?_⟩
    · simp only [U, mem_inter_iff, mem_preimage, mem_Ioo] at hz
      dsimp [φ]
      constructor <;> linarith
    · have hu_c2 : ContDiffOn ℝ 2 u U₀ := hu_cinf.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
      have hu_levi :=
        (Complex.isQSubharmonicOn_iff_forall_orthonormal_re_leviForm_nonneg hU₀ hu_c2).mp
          hu_qsub z hz.1 v hv
      have hu_at : ContDiffAt ℝ 2 u z := hu_c2.contDiffAt (hU₀.mem_nhds hz.1)
      have hq_at : ContDiffAt ℝ 2 (fun w : V ↦ c * ‖w‖ ^ 2) z := hquad_c2.contDiffAt
      have huq_at : ContDiffAt ℝ 2 (u + fun w : V ↦ c * ‖w‖ ^ 2) z := hu_at.add hq_at
      have h1_at : ContDiffAt ℝ 2 (fun _ : V ↦ (1 : ℝ)) z := contDiffAt_const
      have h1_zero : TauCeti.leviForm (fun _ : V ↦ (1 : ℝ)) z = 0 := by
        simpa using TauCeti.leviForm_re_eq_zero (x := z) (contDiffAt_const (c := (1 : ℂ)))
      have hq_levi : TauCeti.leviForm (fun w : V ↦ c * ‖w‖ ^ 2) z =
          (c : ℂ) • TauCeti.leviForm (fun w : V ↦ ‖w‖ ^ 2) z :=
        TauCeti.leviForm_smul c (fun w : V ↦ ‖w‖ ^ 2) z
      have huq_levi : TauCeti.leviForm (u + fun w : V ↦ c * ‖w‖ ^ 2) z =
          TauCeti.leviForm u z + TauCeti.leviForm (fun w : V ↦ c * ‖w‖ ^ 2) z :=
        TauCeti.leviForm_add hu_at hq_at
      have hφ_eq : φ = (2⁻¹ : ℝ) • ((u + fun w : V ↦ c * ‖w‖ ^ 2) + fun _ : V ↦ (1 : ℝ)) := by
        ext w; simp [φ]; ring
      have hφ_levi : TauCeti.leviForm φ z =
          ((2⁻¹ : ℝ) : ℂ) • (TauCeti.leviForm u z +
            (c : ℂ) • TauCeti.leviForm (fun w : V ↦ ‖w‖ ^ 2) z) := by
        rw [hφ_eq, TauCeti.leviForm_smul, TauCeti.leviForm_add huq_at h1_at, h1_zero, add_zero,
          huq_levi, hq_levi]
      have hsum_eq : ∑ r : Fin q, (TauCeti.leviForm φ z (v r) (v r)).re =
          (2⁻¹ : ℝ) * ((∑ r : Fin q, (TauCeti.leviForm u z (v r) (v r)).re) + c * (q : ℝ)) := by
        rw [hφ_levi]
        simp only [LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul, Complex.mul_re,
          Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          TauCeti.leviForm_norm_sq]
        have horth : ∀ r : Fin q, (⟪v r, v r⟫_ℂ).re = 1 := fun r ↦ by
          rw [orthonormal_iff_ite.mp hv r r]; simp
        simp_rw [innerₛₗ_apply_apply, horth, mul_one]
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_comm (q : ℝ) c]
      rw [hsum_eq]
      have hcq : c * (q : ℝ) = 2 * M + 1 := div_mul_cancel₀ _ hq_pos.ne'
      linarith

end QJensenBoundary

/-! ### 4. Continuity of the Envelope and Near-Quadratic Smooth Approximation -/

section EnvelopeAndBoundaryApprox

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **Lemma `tilde in Pq`** (`q_core.tex`, Lemma A.6): if `f` is continuous on compact `X` and its
$q$-subharmonic envelope `jensenEnvelope q X f` is also continuous on `X`, then
`jensenEnvelope q X f` is continuous $q$-subharmonic on `X`. -/
theorem isCompactQSubharmonic_jensenEnvelope_of_continuousOn {q : ℕ} {X : Set V}
    (hX : IsCompact X) {f : V → ℝ} (hf : ContinuousOn f X)
    (htilde : ContinuousOn (jensenEnvelope q X f) X) :
    Complex.IsCompactQSubharmonic q X (jensenEnvelope q X f) := by
  have happrox : ∀ k : ℕ, ∃ g : V → ℝ,
      Complex.IsCompactQSubharmonic q X g ∧
      (∀ x ∈ X, g x ≤ f x) ∧
      ∀ z ∈ X, jensenEnvelope q X f z - 1 / ((k : ℝ) + 1) < g z := by
    intro k
    rcases X.eq_empty_or_nonempty with rfl | hXne
    · exact ⟨fun _ ↦ 0, Complex.IsCompactQSubharmonic.const q ∅ 0,
        fun _ hz ↦ False.elim hz, fun _ hz ↦ False.elim hz⟩
    · have hchoose : ∀ p : ↥X, ∃ (φ : V → ℝ) (δ : ℝ),
          0 < δ ∧ Complex.IsCompactQSubharmonic q X φ ∧
          (∀ x ∈ X, φ x ≤ f x) ∧
          ∀ z ∈ X ∩ Metric.ball p.1 δ, jensenEnvelope q X f z - 1 / ((k : ℝ) + 1) < φ z := by
        intro p
        have hsup_gt : jensenEnvelope q X f p.1 - (1 / ((k : ℝ) + 1)) / 3 <
            jensenEnvelope q X f p.1 := by
          linarith [show (0 : ℝ) < (1 / ((k : ℝ) + 1)) / 3 by positivity]
        obtain ⟨_, ⟨φ, hφ, hφf, rfl⟩, hφp⟩ :=
          exists_lt_of_lt_csSup (jensenEnvelope_nonempty_and_bddAbove hX p.2 hf).1 hsup_gt
        obtain ⟨δ₁, hδ₁, hφ_cont⟩ := Metric.continuousOn_iff.mp hφ.continuousOn p.1 p.2
          ((1 / ((k : ℝ) + 1)) / 3) (by positivity)
        obtain ⟨δ₂, hδ₂, htilde_cont⟩ := Metric.continuousOn_iff.mp htilde p.1 p.2
          ((1 / ((k : ℝ) + 1)) / 3) (by positivity)
        refine ⟨φ, min δ₁ δ₂, lt_min hδ₁ hδ₂, hφ, hφf, fun z hz ↦ ?_⟩
        have hd1 : dist z p.1 < δ₁ := (mem_ball.mp hz.2).trans_le (min_le_left _ _)
        have hd2 : dist z p.1 < δ₂ := (mem_ball.mp hz.2).trans_le (min_le_right _ _)
        have h1 : |φ z - φ p.1| < (1 / ((k : ℝ) + 1)) / 3 := by
          simpa [Real.dist_eq] using hφ_cont z hz.1 hd1
        have h2 : |jensenEnvelope q X f z - jensenEnvelope q X f p.1| <
            (1 / ((k : ℝ) + 1)) / 3 := by
          simpa [Real.dist_eq] using htilde_cont z hz.1 hd2
        have h1' : -((1 / ((k : ℝ) + 1)) / 3) < φ z - φ p.1 := neg_lt_of_abs_lt h1
        have h2' : jensenEnvelope q X f z - jensenEnvelope q X f p.1 <
            (1 / ((k : ℝ) + 1)) / 3 := lt_of_abs_lt h2
        linarith
      choose φ δ hδ hφ hφf hφ_ball using hchoose
      have : CompactSpace ↥X := isCompact_iff_compactSpace.mp hX
      obtain ⟨s, _, hs⟩ := isCompact_univ.elim_nhds_subcover
        (fun p : ↥X ↦ Subtype.val ⁻¹' Metric.ball p.1 (δ p))
        (fun p _ ↦ (isOpen_ball.preimage continuous_subtype_val).mem_nhds
          (mem_ball_self (hδ p)))
      have hs_ne : s.Nonempty := by
        rcases s.eq_empty_or_nonempty with rfl | hne
        · obtain ⟨p₀⟩ := hXne.to_subtype
          have := hs (mem_univ p₀)
          simp at this
        · exact hne
      suffices hfold : ∀ t : Finset ↥X, t.Nonempty →
          ∃ g : V → ℝ, Complex.IsCompactQSubharmonic q X g ∧
            (∀ x ∈ X, g x ≤ f x) ∧
            ∀ p ∈ t, ∀ z ∈ X ∩ Metric.ball p.1 (δ p),
              jensenEnvelope q X f z - 1 / ((k : ℝ) + 1) < g z by
        obtain ⟨g, hg, hgf, hgt⟩ := hfold s hs_ne
        refine ⟨g, hg, hgf, fun z hz ↦ ?_⟩
        obtain ⟨p', hp's, hzp'⟩ := mem_iUnion₂.mp (hs (mem_univ (⟨z, hz⟩ : ↥X)))
        exact hgt p' hp's z ⟨hz, hzp'⟩
      intro t ht
      exact ht.cons_induction
        (motive := fun t _ ↦ ∃ g : V → ℝ, Complex.IsCompactQSubharmonic q X g ∧
          (∀ x ∈ X, g x ≤ f x) ∧
          ∀ p ∈ t, ∀ z ∈ X ∩ Metric.ball p.1 (δ p),
            jensenEnvelope q X f z - 1 / ((k : ℝ) + 1) < g z)
        (fun p ↦ ⟨φ p, hφ p, hφf p, fun p' hp' z hz ↦ by
          rw [Finset.mem_singleton] at hp'
          rw [hp'] at hz
          exact hφ_ball p z hz⟩)
        (fun p t _ _ ih ↦ by
          obtain ⟨g₁, hg₁, hg₁f, hg₁t⟩ := ih
          refine ⟨fun z ↦ Max.max (φ p z) (g₁ z), (hφ p).max hg₁,
            fun x hx ↦ max_le (hφf p x hx) (hg₁f x hx), fun p' hp' z hz ↦ ?_⟩
          rw [Finset.mem_cons] at hp'
          rcases hp' with heq' | hp't
          · rw [heq'] at hz
            exact (hφ_ball p z hz).trans_le (le_max_left _ _)
          · exact (hg₁t p' hp't z hz).trans_le (le_max_right _ _))
  choose fseq hfseq_qsub hfseq_le hfseq_gt using happrox
  refine Complex.IsCompactQSubharmonic.of_uniform_limit hfseq_qsub ?_
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  filter_upwards [Filter.eventually_ge_atTop N] with k hk z hz
  have hle_env : fseq k z ≤ jensenEnvelope q X f z :=
    le_jensenEnvelope hX hz hf (hfseq_qsub k) (hfseq_le k)
  have hgt_env : jensenEnvelope q X f z - 1 / ((k : ℝ) + 1) < fseq k z := hfseq_gt k z hz
  have hk_lt : 1 / ((k : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have hkN : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    have h1 : 1 < ε * (N : ℝ) := by
      rwa [div_lt_iff₀' hε] at hN
    nlinarith
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle_env)]
  linarith

/-- **Lemma `A Pq function which is close on the Jensen boundary`** (`q_core.tex`, Lemma A.8):
if `X` is compact and `Metric.closedBall p r ∩ X` lies in the relative interior of
`qJensenBoundary q X` in `X`, then for every `C : ℝ` and `m ≥ 1` there exist an open
neighborhood `U_m ⊇ X` and a `C^∞` continuous $q$-subharmonic function `φ_m` on `U_m` satisfying
`|φ_m z + C * ‖z‖ ^ 2| < 1 / m` on `Metric.closedBall p r ∩ U_m`. -/
theorem exists_smooth_isQSubharmonicOn_near_closedBall_of_subset_interior_qJensenBoundary
    {q : ℕ} {X : Set V} (hX : IsCompact X) {p : V} {r : ℝ}
    (hsub : Metric.closedBall p r ∩ X ⊆
      (Subtype.val : ↥X → V) '' interior ((Subtype.val : ↥X → V) ⁻¹' qJensenBoundary q X))
    (C : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ∃ (U_m : Set V) (φ_m : V → ℝ),
      IsOpen U_m ∧ X ⊆ U_m ∧ ContDiffOn ℝ ∞ φ_m U_m ∧
      Complex.IsQSubharmonicOn q φ_m U_m ∧
      ∀ z ∈ Metric.closedBall p r ∩ U_m, |φ_m z + C * ‖z‖ ^ 2| < 1 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let K : Set V := Metric.closedBall p r ∩ X
  have hK : IsCompact K := (isCompact_closedBall p r).inter_right hX.isClosed
  have hKJ : K ⊆ qJensenBoundary q X := by
    refine hsub.trans ?_
    rintro _ ⟨x, hx, rfl⟩
    exact mem_preimage.mp (interior_subset hx)
  let f : V → ℝ := fun z ↦ -C * ‖z‖ ^ 2
  have hf_cont : ContinuousOn f X :=
    (continuous_const.mul (continuous_norm.pow 2)).continuousOn
  let ε : ℝ := 1 / (4 * (m : ℝ))
  have hε : 0 < ε := by positivity
  obtain ⟨fm, hfm_qsub, hfm_le, hfm_gt⟩ := exists_isCompactQSubharmonic_max_approx_of_isCompact
    hX hK inter_subset_right hf_cont
    (fun z hz ↦ jensenEnvelope_eq_self_of_mem_qJensenBoundary hX (hKJ hz) hf_cont) hε
  obtain ⟨U₀, φ_m, hU₀, hXU₀, hφ_cinf, hφ_qsub, hφ_fm⟩ := hfm_qsub.exists_smooth_approx hX hε
  have hquad_cont : Continuous (fun z : V ↦ C * ‖z‖ ^ 2) :=
    continuous_const.mul (continuous_norm.pow 2)
  let U_m : Set V := (U₀ ∩ (Metric.closedBall p r)ᶜ) ∪
    (U₀ ∩ ((fun z : V ↦ |φ_m z + C * ‖z‖ ^ 2|) ⁻¹' Iio (1 / (m : ℝ))))
  have hU_m : IsOpen U_m :=
    (hU₀.inter isClosed_closedBall.isOpen_compl).union
      ((hφ_qsub.continuousOn.add hquad_cont.continuousOn).norm.isOpen_inter_preimage
        hU₀ isOpen_Iio)
  have hXU_m : X ⊆ U_m := by
    intro z hz
    by_cases hzb : z ∈ Metric.closedBall p r
    · right
      refine ⟨hXU₀ hz, ?_⟩
      have h1 : |φ_m z - fm z| < ε := hφ_fm z hz
      have h2 : fm z ≤ f z := hfm_le z hz
      have h3 : f z - ε < fm z := hfm_gt z ⟨hzb, hz⟩
      simp only [mem_preimage, mem_Iio]
      have hsum : φ_m z + C * ‖z‖ ^ 2 = (φ_m z - fm z) + (fm z - f z) := by
        dsimp [f]; ring
      rw [hsum]
      have h2m : (1 : ℝ) / (2 * (m : ℝ)) < 1 / (m : ℝ) :=
        one_div_lt_one_div_of_lt hm_pos (by linarith)
      have h2eps : ε + ε = 1 / (2 * (m : ℝ)) := by
        dsimp [ε]
        ring
      calc |(φ_m z - fm z) + (fm z - f z)|
          ≤ |φ_m z - fm z| + |fm z - f z| := abs_add_le _ _
        _ < ε + ε := by
          refine add_lt_add h1 ?_
          rw [abs_of_nonpos (sub_nonpos.mpr h2)]
          linarith
        _ < 1 / (m : ℝ) := by linarith
    · left
      exact ⟨hXU₀ hz, hzb⟩
  refine ⟨U_m, φ_m, hU_m, hXU_m, hφ_cinf.mono ?_, hφ_qsub.mono ?_, fun z hz ↦ ?_⟩
  · rintro z (⟨hz₀, _⟩ | ⟨hz₀, _⟩) <;> exact hz₀
  · rintro z (⟨hz₀, _⟩ | ⟨hz₀, _⟩) <;> exact hz₀
  · rcases hz.2 with ⟨_, hnot⟩ | ⟨_, hlt⟩
    · exact False.elim (hnot hz.1)
    · exact hlt

end EnvelopeAndBoundaryApprox

end Papers.arxiv_2505_17693
