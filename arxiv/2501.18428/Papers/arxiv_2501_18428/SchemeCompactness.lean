module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diana Al Zareef, Ahmad El Hajj, Hassan
   Ibrahim, Antoine Zurek, "Convergence of a semi-explicit scheme for a one dimensional periodic
   nonlocal eikonal equation modeling dislocation dynamics", arXiv:2501.18428,
   https://arxiv.org/abs/2501.18428. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2501_18428.UniformEstimatesH1

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Papers.arxiv_2501_18428.WeakL1Compactness
import TauCeti.Analysis.Distribution.AELeOfIntegral

/-!
# Section 5.2 Compactness of `Q¹` Scheme Reconstructions (`\label{prop.compactness}`)

This module formalizes Section 5.2 (Proposition 3, `\label{prop.compactness}`) of `arXiv:2501.18428`
under standard Lean axioms:

1. `wrapPeriodic`: fundamental-domain projection onto `[-P, P)`, plus finite-measure Zygmund
   bounds `memLlogL_of_bounded_ae`, `llogLNorm_le_of_bounded_ae`, and
   `llogLNorm_diff_tendsto_zero_of_logModulus`.
2. `exists_subseq_tendstoUniformly_Icc_box` and `exists_subseq_q1Ext_arzela_ascoli`: Arzelà–Ascoli
   compactness for sequences of continuous functions / `2 * P`-periodic `Q¹` reconstructions
   satisfying uniform `L^∞` and logarithmic modulus bounds.
3. `IsPeriodicLimitRegularity`: regularity, `L^∞`, `L log L`, modulus, and weak-derivative
   structure for periodic limit profiles `(u, ux, ut)`.
4. `prop_compactness_of_h4` and `prop_compactness`: extraction of a convergent subsequence `φ` and
   limit triple `(uLim, uxLim, utLim)` for Theorem 2 and Proposition 1.

## Source correspondence

`main.tex` (`arXiv:2501.18428`):
* Section 5.2, Proposition 3 (`\label{prop.compactness}`, `\label{mod-continuite}`):
  `IsPeriodicLimitRegularity`, `prop_compactness_of_h4`, `prop_compactness`.
* Remark `\label{rem.constansMP}`: `prop_compactness` carries the `(P ≥ 1, M, N, NT)`-uniform
  constants `unifAlpha` and `unifGEBoundC`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2501_18428

/-! ### Periodic Projection and Finite-Measure Zygmund Continuity Helpers -/

/-- Projection `wrapPeriodic P x = x - ⌊(x + P) / (2 * P)⌋ * (2 * P)` onto `[-P, P)`. -/
noncomputable def wrapPeriodic (P x : ℝ) : ℝ :=
  x - (⌊(x + P) / (2 * P)⌋ : ℝ) * (2 * P)

theorem wrapPeriodic_def (P x : ℝ) :
    wrapPeriodic P x = x - (⌊(x + P) / (2 * P)⌋ : ℝ) * (2 * P) := by rfl

theorem wrapPeriodic_mem_Ico {P : ℝ} (hP : 0 < P) (x : ℝ) :
    wrapPeriodic P x ∈ Ico (-P) P := by
  have h2P : 0 < 2 * P := by linarith
  have hlo : (⌊(x + P) / (2 * P)⌋ : ℝ) * (2 * P) ≤ x + P :=
    (le_div_iff₀ h2P).1 (Int.floor_le _)
  have hhi : x + P < ((⌊(x + P) / (2 * P)⌋ : ℝ) + 1) * (2 * P) :=
    (div_lt_iff₀ h2P).1 (Int.lt_floor_add_one _)
  rw [wrapPeriodic_def]
  exact ⟨by linarith, by linarith⟩

theorem wrapPeriodic_eq_self {P : ℝ} (hP : 0 < P) {x : ℝ} (hx : x ∈ Ico (-P) P) :
    wrapPeriodic P x = x := by
  have h2P : 0 < 2 * P := by linarith
  have hfl : ⌊(x + P) / (2 * P)⌋ = 0 :=
    Int.floor_eq_zero_iff.2 ⟨div_nonneg (by linarith [hx.1]) h2P.le,
      (div_lt_one h2P).2 (by linarith [hx.2])⟩
  rw [wrapPeriodic_def, hfl, Int.cast_zero, zero_mul, sub_zero]

theorem wrapPeriodic_per {P : ℝ} (hP : 0 < P) (x : ℝ) :
    wrapPeriodic P (x + 2 * P) = wrapPeriodic P x := by
  have h2P : 2 * P ≠ 0 := by linarith
  rw [wrapPeriodic_def, wrapPeriodic_def,
    show (x + 2 * P + P) / (2 * P) = (x + P) / (2 * P) + 1 by field_simp [h2P]; ring,
    Int.floor_add_one, Int.cast_add, Int.cast_one]
  ring

theorem periodic_comp_wrapPeriodic {P : ℝ} {f : ℝ → ℝ} (hf : ∀ x, f (x + 2 * P) = f x)
    (x : ℝ) : f (wrapPeriodic P x) = f x := by
  have hp : Function.Periodic f (2 * P) := hf
  have hx : x = wrapPeriodic P x + (⌊(x + P) / (2 * P)⌋ : ℝ) * (2 * P) := by
    rw [wrapPeriodic_def]; ring
  conv_rhs => rw [hx, hp.int_mul ⌊(x + P) / (2 * P)⌋ (wrapPeriodic P x)]

theorem measurable_wrapPeriodic (P : ℝ) : Measurable (wrapPeriodic P) :=
  measurable_id.sub
    (((measurable_from_top (f := fun k : ℤ ↦ (k : ℝ))).comp
      (((measurable_id.add_const P).div_const (2 * P)).floor)).mul_const (2 * P))

/-- Any a.e.-bounded `AEStronglyMeasurable` function on a finite measure space belongs to
`L log L`. -/
theorem memLlogL_of_bounded_ae {α : Type*} [MeasurableSpace α] {f : α → ℝ} {μ : Measure α}
    [IsFiniteMeasure μ] (hf : AEStronglyMeasurable f μ) {B : ℝ} (hB : 0 ≤ B)
    (hbd : ∀ᵐ x ∂μ, |f x| ≤ B) : MemLlogL f μ := by
  rw [memLlogL_iff_integrable_zygmund]
  refine ⟨hf, (integrable_const (B * Real.log (Real.exp 1 + B))).mono'
    ((continuous_abs.mul (Real.continuousOn_log.comp_continuous
      (continuous_const.add continuous_abs) fun y ↦
        (add_pos_of_pos_of_nonneg (Real.exp_pos 1) (abs_nonneg y)).ne')).comp_aestronglyMeasurable
      hf) ?_⟩
  filter_upwards [hbd] with x hx
  have hpos : 0 < Real.exp 1 + |f x| := add_pos_of_pos_of_nonneg (Real.exp_pos 1) (abs_nonneg _)
  have hlog : 0 ≤ Real.log (Real.exp 1 + |f x|) :=
    Real.log_nonneg ((Real.one_le_exp zero_le_one).trans (by linarith [abs_nonneg (f x)]))
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) hlog)]
  exact mul_le_mul hx (Real.log_le_log hpos (by linarith)) hlog hB

/-- Almost-everywhere bound `|f x| ≤ B` gives `‖f‖_{L log L(μ)} ≤ B * ‖1‖_{L log L(μ)}` on any
finite measure space. -/
theorem llogLNorm_le_of_bounded_ae {α : Type*} [MeasurableSpace α] {f : α → ℝ} {μ : Measure α}
    [IsFiniteMeasure μ] {B : ℝ} (hB : 0 ≤ B) (hbd : ∀ᵐ x ∂μ, |f x| ≤ B) :
    llogLNorm f μ ≤ B * llogLNorm (fun _ : α ↦ (1 : ℝ)) μ := by
  have h1_mem : MemLlogL (fun _ : α ↦ (1 : ℝ)) μ :=
    memLlogL_of_bounded_ae aestronglyMeasurable_const zero_le_one (Eventually.of_forall fun _ ↦ by
      norm_num)
  have hg_mem : MemLlogL (B • fun _ : α ↦ (1 : ℝ)) μ :=
    memLlogL_iff.2 (MemOrlicz.const_smul isYoungFunction_zygmundYoung B (memLlogL_iff.1 h1_mem))
  have hle := llogLNorm_mono_ae hg_mem (by
    filter_upwards [hbd] with x hx
    simpa [abs_of_nonneg hB] using hx)
  rwa [llogLNorm_const_smul, abs_of_nonneg hB] at hle

/-- Any continuous function `w : ℝ × ℝ → ℝ` obeying a temporal `logModulus` continuity estimate
on `[0, T]` defines a continuous curve `t ↦ w(·, t)` into `L log L(S)` on every subset
`S ⊆ Icc (-R) R`. -/
theorem llogLNorm_diff_tendsto_zero_of_logModulus {T C R : ℝ} (hC : 0 ≤ C)
    {w : ℝ × ℝ → ℝ} (hw : Continuous w)
    (hmod : ∀ x : ℝ, ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
      |w (x, t₂) - w (x, t₁)| ≤ C * logModulus |t₂ - t₁|)
    {S : Set ℝ} (hS : S ⊆ Icc (-R) R) :
    (∀ t : ℝ, MemLlogL (fun x ↦ w (x, t)) (volume.restrict S)) ∧
    (∀ t₀ ∈ Icc 0 T, Tendsto (fun t ↦
      llogLNorm (fun x ↦ w (x, t) - w (x, t₀)) (volume.restrict S)) (𝓝[Icc 0 T] t₀) (𝓝 0)) := by
  have hS_fin : volume S < ∞ := (measure_mono hS).trans_lt (by simp [Real.volume_Icc])
  have : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using hS_fin⟩
  have hIcc_fin : IsFiniteMeasure (volume.restrict (Icc (-R) R)) := ⟨by simp [Real.volume_Icc]⟩
  have hmem : ∀ t : ℝ, MemLlogL (fun x ↦ w (x, t)) (volume.restrict S) := fun t ↦ by
    have hcont_t : Continuous (fun x ↦ w (x, t)) := hw.comp (continuous_id.prodMk continuous_const)
    obtain ⟨B, hB⟩ := (isCompact_Icc : IsCompact (Icc (-R) R)).exists_bound_of_continuousOn
      hcont_t.continuousOn
    have hmem_R : MemLlogL (fun x ↦ w (x, t)) (volume.restrict (Icc (-R) R)) := by
      refine memLlogL_of_bounded_ae hcont_t.aestronglyMeasurable
        (le_max_right B 0) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact (hB x hx).trans (le_max_left B 0)
    exact (memLlogL_mono_measure (Measure.restrict_mono hS le_rfl) hmem_R).1
  refine ⟨hmem, fun t₀ ht₀ ↦ ?_⟩
  let c1 : ℝ := llogLNorm (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict S)
  have hle : ∀ t ∈ Icc 0 T,
      llogLNorm (fun x ↦ w (x, t) - w (x, t₀)) (volume.restrict S) ≤
        (C * logModulus |t - t₀|) * c1 := fun t ht ↦
    llogLNorm_le_of_bounded_ae (mul_nonneg hC (logModulus_nonneg _))
      (Eventually.of_forall fun x ↦ hmod x t₀ ht₀ t ht)
  have hlim_rhs : Tendsto (fun t : ℝ ↦ (C * logModulus |t - t₀|) * c1) (𝓝[Icc 0 T] t₀) (𝓝 0) := by
    have hbase : Tendsto (fun t : ℝ ↦ (C * logModulus |t - t₀|) * c1) (𝓝 t₀)
        (𝓝 ((C * logModulus |t₀ - t₀|) * c1)) :=
      ((continuous_const.mul (continuous_logModulus.comp
        (continuous_id.sub continuous_const).abs)).mul continuous_const).tendsto t₀
    simp only [sub_self, abs_zero, logModulus_zero, mul_zero, zero_mul] at hbase
    exact hbase.mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
    (Eventually.of_forall fun t ↦ llogLNorm_nonneg _ _)
    (eventually_nhdsWithin_of_forall fun t ht ↦ hle t ht)

/-! ### Arzelà–Ascoli Compactness on `[a, b] × [0, T]` and Periodic `ℝ × ℝ` Lifting -/

/-- General Arzelà–Ascoli subsequence extraction on a closed box `Icc (-R) R ×ˢ Icc 0 T` for any
sequence of continuous functions `F : ℕ → ℝ × ℝ → ℝ` satisfying uniform `L^∞` and logarithmic
modulus bounds. -/
theorem exists_subseq_tendstoUniformly_Icc_box
    {R T α C_mod : ℝ} (hC : 0 ≤ C_mod)
    {F : ℕ → ℝ × ℝ → ℝ} (hF_cont : ∀ m, Continuous (F m))
    (hF_linf : ∀ m p, p ∈ Icc (-R) R ×ˢ Icc 0 T → |F m p| ≤ α)
    (hF_mod : ∀ m p₁ p₂, p₁ ∈ Icc (-R) R ×ˢ Icc 0 T → p₂ ∈ Icc (-R) R ×ˢ Icc 0 T →
      |F m p₂ - F m p₁| ≤ 6 * C_mod * (logModulus |p₂.1 - p₁.1| + logModulus |p₂.2 - p₁.2|)) :
    ∃ (φ : ℕ → ℕ) (g : ℝ × ℝ → ℝ),
      StrictMono φ ∧
      ContinuousOn g (Icc (-R) R ×ˢ Icc 0 T) ∧
      TendstoUniformlyOn (F ∘ φ) g atTop (Icc (-R) R ×ˢ Icc 0 T) := by
  let K : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc 0 T
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK_comp
  let G : ℕ → BoundedContinuousFunction K ℝ := fun m ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨fun p : K ↦ F m p.1, (hF_cont m).comp continuous_subtype_val⟩
  have hin_s : ∀ (f : BoundedContinuousFunction K ℝ) (p : K),
      f ∈ Set.range G → f p ∈ Icc (-α) α := by
    rintro _ p ⟨m, rfl⟩
    exact abs_le.1 (hF_linf m p.1 p.2)
  have hequi : Equicontinuous ((↑) : Set.range G → K → ℝ) := by
    refine Metric.equicontinuous_of_continuity_modulus (fun r ↦ 12 * C_mod * logModulus r) ?_
      ((↑) : Set.range G → K → ℝ) ?_
    · have h0 := (continuous_logModulus.tendsto 0).const_mul (12 * C_mod)
      simpa [logModulus_zero] using h0
    · rintro p₁ p₂ ⟨_, m, rfl⟩
      have hdx_le : |p₂.1.1 - p₁.1.1| ≤ dist p₁ p₂ := by
        rw [dist_comm, ← Real.dist_eq]
        exact (le_max_left _ _ : dist p₂.1.1 p₁.1.1 ≤ dist p₂.1 p₁.1)
      have hdt_le : |p₂.1.2 - p₁.1.2| ≤ dist p₁ p₂ := by
        rw [dist_comm, ← Real.dist_eq]
        exact (le_max_right _ _ : dist p₂.1.2 p₁.1.2 ≤ dist p₂.1 p₁.1)
      have hmod := hF_mod m p₁.1 p₂.1 p₁.2 p₂.2
      have hm1 : logModulus |p₂.1.1 - p₁.1.1| ≤ logModulus (dist p₁ p₂) :=
        monotone_logModulus hdx_le
      have hm2 : logModulus |p₂.1.2 - p₁.1.2| ≤ logModulus (dist p₁ p₂) :=
        monotone_logModulus hdt_le
      rw [Real.dist_eq, abs_sub_comm]
      calc |F m p₂.1 - F m p₁.1|
          ≤ 6 * C_mod * (logModulus |p₂.1.1 - p₁.1.1| + logModulus |p₂.1.2 - p₁.1.2|) := hmod
        _ ≤ 6 * C_mod * (logModulus (dist p₁ p₂) + logModulus (dist p₁ p₂)) := by gcongr
        _ = 12 * C_mod * logModulus (dist p₁ p₂) := by ring
  have hcomp_cl : IsCompact (closure (Set.range G)) :=
    BoundedContinuousFunction.arzela_ascoli (Icc (-α) α) isCompact_Icc (Set.range G) hin_s hequi
  obtain ⟨g₀, _, φ, hφ, hlim⟩ := hcomp_cl.isSeqCompact (fun m ↦ subset_closure ⟨m, rfl⟩)
  classical
  let g : ℝ × ℝ → ℝ := fun p ↦ if hp : p ∈ K then g₀ ⟨p, hp⟩ else 0
  have hg_cont : ContinuousOn g K := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : K.domRestrict g = g₀ := by
      ext ⟨p, hp⟩
      simp [Set.domRestrict_apply, g, hp]
    rw [heq]
    exact g₀.continuous
  have hunif : TendstoUniformlyOn (F ∘ φ) g atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.1 hlim) ε hε
    refine eventually_atTop.2 ⟨M₀, fun k hk p hp ↦ ?_⟩
    have hgp : g p = g₀ ⟨p, hp⟩ := by simp [g, hp]
    rw [hgp, Function.comp_apply, dist_comm]
    calc dist (F (φ k) p) (g₀ ⟨p, hp⟩)
        = dist (G (φ k) ⟨p, hp⟩) (g₀ ⟨p, hp⟩) := rfl
      _ ≤ dist (G (φ k)) g₀ :=
          BoundedContinuousFunction.dist_coe_le_dist (f := G (φ k)) (g := g₀) ⟨p, hp⟩
      _ < ε := hM₀ k hk
  exact ⟨φ, g, hφ, hg_cont, hunif⟩

/-- Arzelà–Ascoli subsequence extraction for `q1Ext`, lifting uniform convergence from
`[-P, P] × [0, T]` to global uniform convergence on all of `ℝ × ℝ`. -/
theorem exists_subseq_q1Ext_arzela_ascoli
    {P T α C_mod : ℝ} (hP : 0 < P) (hT : 0 < T) (hC : 0 ≤ C_mod)
    {N NT : ℕ → ℕ} (hN : ∀ m, 0 < N m) (uSeq : ∀ m, Fin (NT m + 1) → ZMod (2 * N m) → ℝ)
    (hlinf : ∀ m x t, |q1Ext P T (N m) (NT m) (uSeq m) x t| ≤ α)
    (hmod : ∀ m x₁ x₂ t₁ t₂, t₁ ∈ Icc 0 T → t₂ ∈ Icc 0 T →
      |q1Ext P T (N m) (NT m) (uSeq m) x₂ t₂ - q1Ext P T (N m) (NT m) (uSeq m) x₁ t₁| ≤
        6 * C_mod * (logModulus |x₂ - x₁| + logModulus |t₂ - t₁|)) :
    ∃ (φ : ℕ → ℕ) (uLim : ℝ × ℝ → ℝ),
      StrictMono φ ∧
      Continuous uLim ∧
      (∀ x t, uLim (x + 2 * P, t) = uLim (x, t)) ∧
      (∀ x t, uLim (x, t) = uLim (x, min (max t 0) T)) ∧
      TendstoUniformly
        (fun k (p : ℝ × ℝ) ↦ q1Ext P T (N (φ k)) (NT (φ k)) (uSeq (φ k)) p.1 p.2)
        uLim atTop := by
  let F : ℕ → ℝ × ℝ → ℝ := fun m p ↦ q1Ext P T (N m) (NT m) (uSeq m) p.1 p.2
  obtain ⟨φ, g, hφ, _, hunif_K⟩ := exists_subseq_tendstoUniformly_Icc_box (R := P) (T := T)
    (α := α) hC (fun m ↦ continuous_q1Ext P T (N m) (NT m) (uSeq m))
    (fun m p _ ↦ hlinf m p.1 p.2)
    (fun m p₁ p₂ hp₁ hp₂ ↦ hmod m p₁.1 p₂.1 p₁.2 p₂.2 hp₁.2 hp₂.2)
  let clampT : ℝ → ℝ := fun t ↦ min (max t 0) T
  let proj : ℝ × ℝ → ℝ × ℝ := fun p ↦ (wrapPeriodic P p.1, clampT p.2)
  let uLim : ℝ × ℝ → ℝ := fun p ↦ g (proj p)
  have hproj_mem : ∀ p : ℝ × ℝ, proj p ∈ Icc (-P) P ×ˢ Icc 0 T := fun p ↦
    ⟨⟨(wrapPeriodic_mem_Ico hP p.1).1, (wrapPeriodic_mem_Ico hP p.1).2.le⟩,
      ⟨le_min (le_max_right _ _) hT.le, min_le_right _ _⟩⟩
  have hF_proj : ∀ m p, F m p = F m (proj p) := fun m p ↦ by
    dsimp only [F, proj, clampT]
    rw [q1Ext_clamp_time hT.le]
    have hper_x := periodic_comp_wrapPeriodic (P := P)
      (f := fun x ↦ q1Ext P T (N m) (NT m) (uSeq m) x (min (max p.2 0) T))
      (fun x ↦ q1Ext_per hP (hN m) (uSeq m) x (min (max p.2 0) T)) p.1
    exact hper_x.symm
  have hunif : TendstoUniformly (fun k (p : ℝ × ℝ) ↦ F (φ k) p) uLim atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 ((Metric.tendstoUniformlyOn_iff.1 hunif_K) ε hε)
    refine eventually_atTop.2 ⟨K₀, fun k hk p ↦ ?_⟩
    rw [hF_proj (φ k) p]
    exact hK₀ k hk (proj p) (hproj_mem p)
  have hcont : Continuous uLim :=
    hunif.continuous ((Eventually.of_forall (f := atTop) fun k ↦
      (continuous_q1Ext P T (N (φ k)) (NT (φ k)) (uSeq (φ k)) :
        Continuous (fun p : ℝ × ℝ ↦ F (φ k) p))).frequently)
  have hper : ∀ x t, uLim (x + 2 * P, t) = uLim (x, t) := fun x t ↦ by
    dsimp only [uLim, proj]
    rw [wrapPeriodic_per hP x]
  have hclamp : ∀ x t, uLim (x, t) = uLim (x, min (max t 0) T) := fun x t ↦ by
    dsimp only [uLim, proj, clampT]
    rw [max_eq_left (le_min (le_max_right t 0) hT.le), min_eq_left (min_le_right _ _)]
  exact ⟨φ, uLim, hφ, hcont, hper, hclamp, hunif⟩

/-! ### Initial Condition Recovery and Weak-`L¹` Helpers -/

private lemma gridPoint_intCast_periodic {P : ℝ} (hP : 0 < P) {N : ℕ} (hN : 0 < N)
    {u₀ : ℝ → ℝ} (hu_per : ∀ x, u₀ (x + 2 * P) = u₀ x) (k : ℤ) :
    u₀ (gridPoint P N (k : ZMod (2 * N))) = u₀ ((k : ℝ) * gridDx P N) := by
  have : NeZero (2 * N) := ⟨by omega⟩
  have hmod_val : ((k : ZMod (2 * N)).val : ℤ) = k % (2 * N : ℕ) := ZMod.val_intCast k
  have hdiv : ((2 * N : ℕ) : ℤ) * (k / (2 * N : ℕ)) + k % (2 * N : ℕ) = k :=
    Int.mul_ediv_add_emod k (2 * N : ℕ)
  have hk_eq : (k : ℝ) = ((k / (2 * N : ℕ) : ℤ) : ℝ) * (2 * N : ℝ) +
      ((k : ZMod (2 * N)).val : ℝ) := by
    have h1 : (k : ℝ) = ((2 * N : ℕ) : ℝ) * ((k / (2 * N : ℕ) : ℤ) : ℝ) +
        ((k % (2 * N : ℕ) : ℤ) : ℝ) := by exact_mod_cast hdiv.symm
    rw [h1, ← hmod_val, Int.cast_natCast, mul_comm ((2 * N : ℕ) : ℝ)]
    push_cast; rfl
  have hgrid : (k : ℝ) * gridDx P N =
      gridPoint P N (k : ZMod (2 * N)) + ((k / (2 * N : ℕ) : ℤ) : ℝ) * (2 * P) := by
    rw [hk_eq, add_mul, gridPoint_def, gridDx_def]
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have heq2P : (2 * (N : ℝ)) * (P / N) = 2 * P := by field_simp [hN_ne]
    rw [mul_assoc, heq2P]; ring
  rw [hgrid]
  exact (Function.Periodic.int_mul hu_per (k / (2 * N : ℕ))
    (gridPoint P N (k : ZMod (2 * N)))).symm

private lemma tendsto_q1Ext_init_zero
    {P T : ℝ} (hP : 0 < P) (hT : 0 < T) {u₀ : ℝ → ℝ} (hu_cont : Continuous u₀)
    (hu_per : ∀ x, u₀ (x + 2 * P) = u₀ x)
    {N NT : ℕ → ℕ} (hN : ∀ m, 0 < N m) (hNT : ∀ m, 0 < NT m)
    (hdx_tend : Tendsto (fun m ↦ gridDx P (N m)) atTop (𝓝 0))
    (uSeq : ∀ m, Fin (NT m + 1) → ZMod (2 * N m) → ℝ)
    (hu_ic : ∀ m, uSeq m 0 = schemeIC u₀ P (N m)) (x : ℝ) :
    Tendsto (fun m ↦ q1Ext P T (N m) (NT m) (uSeq m) x 0) atTop (𝓝 (u₀ x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.1 hu_cont.continuousAt ε hε
  obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.1 hdx_tend) δ hδ_pos
  refine ⟨M₀, fun m hm ↦ ?_⟩
  have hdx_pos : 0 < gridDx P (N m) := gridDx_pos hP (hN m)
  have hdt_pos : 0 < gridDt T (NT m) := gridDt_pos hT (hNT m)
  have hdx_lt : gridDx P (N m) < δ := by
    simpa [Real.dist_eq, abs_of_pos hdx_pos] using hM₀ m hm
  set dx : ℝ := gridDx P (N m)
  set k : ℤ := ⌊x / dx⌋
  have hx_lo : (k : ℝ) * dx ≤ x := (le_div_iff₀ hdx_pos).1 (Int.floor_le _)
  have hx_hi : x < ((k : ℝ) + 1) * dx := (div_lt_iff₀ hdx_pos).1 (Int.lt_floor_add_one _)
  have hcell := q1Ext_cell_eq hP hT (hN m) (hNT m) (uSeq m) (k := k) (n := 0) (t := 0) (hNT m)
    ⟨hx_lo, hx_hi.le⟩ ⟨by simp, by simpa using hdt_pos.le⟩
  simp only [Nat.cast_zero, zero_mul, sub_self, zero_div, sub_zero, one_mul, zero_add] at hcell
  rw [show (⟨0, Nat.lt_succ_of_lt (hNT m)⟩ : Fin (NT m + 1)) = 0 from Fin.ext rfl] at hcell
  set rx : ℝ := (x - (k : ℝ) * dx) / dx
  have hrx0 : 0 ≤ rx := div_nonneg (sub_nonneg.2 hx_lo) hdx_pos.le
  have hrx1 : rx ≤ 1 := (div_le_one hdx_pos).2 (by linarith)
  have huL : uSeq m 0 (k : ZMod (2 * N m)) = u₀ ((k : ℝ) * dx) := by
    rw [hu_ic m, schemeIC_apply]
    exact gridPoint_intCast_periodic hP (hN m) hu_per k
  have huR : uSeq m 0 ((k + 1 : ℤ) : ZMod (2 * N m)) = u₀ (((k : ℝ) + 1) * dx) := by
    rw [hu_ic m, schemeIC_apply]
    simpa [Int.cast_add, Int.cast_one] using gridPoint_intCast_periodic hP (hN m) hu_per (k + 1)
  have hdistL : |u₀ ((k : ℝ) * dx) - u₀ x| < ε :=
    hδ (by rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hx_lo)]; linarith)
  have hdistR : |u₀ (((k : ℝ) + 1) * dx) - u₀ x| < ε :=
    hδ (by rw [Real.dist_eq, abs_of_pos (sub_pos.2 hx_hi)]; linarith)
  rw [Real.dist_eq, hcell, huL, huR,
    show rx * u₀ (((k : ℝ) + 1) * dx) + (1 - rx) * u₀ ((k : ℝ) * dx) - u₀ x =
      rx * (u₀ (((k : ℝ) + 1) * dx) - u₀ x) + (1 - rx) * (u₀ ((k : ℝ) * dx) - u₀ x) by ring]
  calc |rx * (u₀ (((k : ℝ) + 1) * dx) - u₀ x) + (1 - rx) * (u₀ ((k : ℝ) * dx) - u₀ x)|
      ≤ rx * |u₀ (((k : ℝ) + 1) * dx) - u₀ x| +
          (1 - rx) * |u₀ ((k : ℝ) * dx) - u₀ x| := by
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_of_nonneg hrx0, abs_mul, abs_of_nonneg (sub_nonneg.2 hrx1)]
    _ < rx * ε + (1 - rx) * ε := by
        by_cases hr0 : rx = 0
        · simp only [hr0, zero_mul, sub_zero, one_mul, zero_add]; exact hdistL
        · have hr_pos : 0 < rx := lt_of_le_of_ne hrx0 (Ne.symm hr0)
          linarith [mul_lt_mul_of_pos_left hdistR hr_pos,
            mul_le_mul_of_nonneg_left hdistL.le (sub_nonneg.2 hrx1)]
    _ = ε := by ring

private lemma integrableOn_of_slicewise_l1_bound {P T A : ℝ}
    {f : ℝ × ℝ → ℝ} (hf_meas : AEStronglyMeasurable f (volume.restrict (Ico (-P) P ×ˢ Ioo 0 T)))
    (hf_slice : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      IntegrableOn (fun x ↦ f (x, t)) (Ico (-P) P) volume ∧
      (∫ x in Ico (-P) P, |f (x, t)|) ≤ A) :
    IntegrableOn f (Ico (-P) P ×ˢ Ioo 0 T) volume := by
  let μI : Measure ℝ := volume.restrict (Ico (-P) P)
  let μT : Measure ℝ := volume.restrict (Ioo 0 T)
  let μΩ : Measure (ℝ × ℝ) := volume.restrict (Ico (-P) P ×ˢ Ioo 0 T)
  have hμΩ : μΩ = μI.prod μT := (Measure.prod_restrict (Ico (-P) P) (Ioo 0 T)).symm
  have hmeas_prod : AEMeasurable (fun p ↦ ‖f p‖ₑ) (μI.prod μT) := by
    rw [← hμΩ]; exact hf_meas.eNorm
  have hlint_le : ∫⁻ p, ‖f p‖ₑ ∂μΩ ≤ ENNReal.ofReal T * ENNReal.ofReal A := by
    rw [hμΩ, lintegral_prod_symm _ hmeas_prod]
    have hslice_enorm : ∀ᵐ t ∂μT, ∫⁻ x, ‖f (x, t)‖ₑ ∂μI ≤ ENNReal.ofReal A := by
      filter_upwards [hf_slice] with t ⟨hint, hle⟩
      have h1 : ∫⁻ x, ‖f (x, t)‖ₑ ∂μI = ENNReal.ofReal (∫ x, |f (x, t)| ∂μI) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint.abs
          (Eventually.of_forall fun _ ↦ abs_nonneg _)]
        refine lintegral_congr fun x ↦ ?_
        simp [Real.eNorm_eq_ofReal_abs]
      rw [h1]
      exact ENNReal.ofReal_le_ofReal hle
    calc ∫⁻ t, ∫⁻ x, ‖f (x, t)‖ₑ ∂μI ∂μT
        ≤ ∫⁻ _ : ℝ, ENNReal.ofReal A ∂μT := lintegral_mono_ae hslice_enorm
      _ = ENNReal.ofReal T * ENNReal.ofReal A := by
          rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, mul_comm]
  exact ⟨hf_meas, hlint_le.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)⟩

private lemma ae_nonneg_of_weak_limit_Ico {P T : ℝ}
    {w : ℕ → ℝ × ℝ → ℝ} (hw_nn : ∀ m p, 0 ≤ w m p)
    {w₀ : ℝ × ℝ → ℝ} (hw₀_int : IntegrableOn w₀ (Ico (-P) P ×ˢ Ioo 0 T) volume)
    (hw_test : ∀ ψ : ℝ × ℝ → ℝ, Continuous ψ → HasCompactSupport ψ →
      Tendsto (fun k ↦ ∫ p in Ico (-P) P ×ˢ Ioo 0 T, w k p * ψ p)
        atTop (𝓝 (∫ p in Ico (-P) P ×ˢ Ioo 0 T, w₀ p * ψ p))) :
    ∀ᵐ p ∂(volume.restrict (Ico (-P) P ×ˢ Ioo 0 T)), 0 ≤ w₀ p := by
  let Ω₀ : Set (ℝ × ℝ) := Ioo (-P) P ×ˢ Ioo 0 T
  have hμ_eq : volume.restrict Ω₀ = volume.restrict (Ico (-P) P ×ˢ Ioo 0 T) := by
    dsimp only [Ω₀]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
      Measure.restrict_congr_set Ioo_ae_eq_Ico]
  let f : ℝ × ℝ → ℝ := Ω₀.indicator w₀
  have hf_int : Integrable f volume :=
    (hw₀_int.mono_set (prod_mono Ioo_subset_Ico_self Subset.rfl)).integrable_indicator
      (measurableSet_Ioo.prod measurableSet_Ioo)
  let U : TopologicalSpace.Opens (ℝ × ℝ) := ⊤
  let ρ : Measure U := (volume : Measure (ℝ × ℝ)).comap Subtype.val
  have hfU_loc : LocallyIntegrable (fun x : U ↦ f x.1) ρ :=
    (locallyIntegrable_comap MeasurableSet.univ).mpr hf_int.integrableOn.locallyIntegrableOn
  have hfU_nonneg : ∀ᵐ x : U ∂ρ, 0 ≤ f x.1 := by
    refine TauCeti.ae_nonneg_of_forall_integral_mul_nonneg hfU_loc fun ψ hψ_nn ↦ ?_
    let φ : ℝ × ℝ → ℝ := ψ
    have hlim := hw_test φ ψ.continuous ψ.hasCompactSupport
    have hlim_nn : 0 ≤ ∫ p in Ico (-P) P ×ˢ Ioo 0 T, w₀ p * φ p :=
      ge_of_tendsto hlim (Eventually.of_forall fun k ↦
        setIntegral_nonneg (measurableSet_Ico.prod measurableSet_Ioo) fun p _ ↦
          mul_nonneg (hw_nn k p) (hψ_nn p))
    have heq_sub : ∫ x : U, ψ x * f x.1 ∂ρ =
        ∫ p in (Set.univ : Set (ℝ × ℝ)), φ p * f p := by
      have h1 := integral_subtype_comap (μ := (volume : Measure (ℝ × ℝ)))
        U.isOpen.measurableSet (fun p ↦ φ p * f p)
      change ∫ x : U, ψ x * f x.1 ∂ρ = _
      rwa [show (U : Set (ℝ × ℝ)) = Set.univ from TopologicalSpace.Opens.coe_top] at h1
    have heq_f : ∫ p : ℝ × ℝ, φ p * f p = ∫ p in Ico (-P) P ×ˢ Ioo 0 T, w₀ p * φ p := by
      dsimp only [f]
      rw [show (fun p : ℝ × ℝ ↦ φ p * Ω₀.indicator w₀ p) = Ω₀.indicator (fun p ↦ w₀ p * φ p) from by
        ext p; by_cases hp : p ∈ Ω₀ <;> simp [hp, mul_comm]]
      rw [integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
      change ∫ p, w₀ p * φ p ∂(volume.restrict Ω₀) =
        ∫ p, w₀ p * φ p ∂(volume.restrict (Ico (-P) P ×ˢ Ioo 0 T))
      rw [hμ_eq]
    rw [heq_sub, setIntegral_univ, heq_f]
    exact hlim_nn
  have hf_nonneg : ∀ᵐ p ∂volume, 0 ≤ f p := by
    rwa [← Measure.restrict_univ (μ := volume), ae_restrict_iff_subtype MeasurableSet.univ]
  rw [← hμ_eq]
  have hf_res : ∀ᵐ p ∂(volume.restrict Ω₀), 0 ≤ f p := ae_restrict_of_ae hf_nonneg
  filter_upwards [hf_res, ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp1 hp2
  simpa [f, hp2] using hp1

private lemma tendsto_integral_uniform_mul {P T : ℝ} (hP : 0 < P) (hT : 0 < T)
    {uSeq : ℕ → ℝ × ℝ → ℝ} {uLim g : ℝ × ℝ → ℝ}
    (hu_unif : TendstoUniformly uSeq uLim atTop)
    (hu_cont : ∀ k, Continuous (uSeq k)) (hg_cont : Continuous g) :
    Tendsto (fun k ↦ ∫ p in Ico (-P) P ×ˢ Ioo 0 T, uSeq k p * g p) atTop
      (𝓝 (∫ p in Ico (-P) P ×ˢ Ioo 0 T, uLim p * g p)) := by
  let Ω : Set (ℝ × ℝ) := Ico (-P) P ×ˢ Ioo 0 T
  let K : Set (ℝ × ℝ) := Icc (-P) P ×ˢ Icc 0 T
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B, hB⟩ := hK_comp.exists_bound_of_continuousOn hg_cont.continuousOn
  set B₀ : ℝ := max B 0
  have hB₀_nn : 0 ≤ B₀ := le_max_right B 0
  have hvol_real : volume.real Ω = 2 * P * T := by
    rw [show Ω = Ico (-P) P ×ˢ Ioo 0 T from rfl, measureReal_def, Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_Ico, Real.volume_Ioo, sub_zero,
      show P - -P = 2 * P by ring, ← ENNReal.ofReal_mul (by linarith),
      ENNReal.toReal_ofReal (by positivity)]
  have huLim_cont : Continuous uLim :=
    hu_unif.continuous ((Eventually.of_forall (f := atTop) hu_cont).frequently)
  have hΩ_sub : Ω ⊆ K := prod_mono Ico_subset_Icc_self Ioo_subset_Icc_self
  have hint_lim : IntegrableOn (fun p ↦ uLim p * g p) Ω volume :=
    ((huLim_cont.mul hg_cont).continuousOn.integrableOn_compact hK_comp).mono_set hΩ_sub
  have hint_seq : ∀ k, IntegrableOn (fun p ↦ uSeq k p * g p) Ω volume := fun k ↦
    (((hu_cont k).mul hg_cont).continuousOn.integrableOn_compact hK_comp).mono_set hΩ_sub
  rw [Metric.tendsto_atTop]
  intro ε hε
  set M : ℝ := max ((2 * P * T) * B₀) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1
    ((Metric.tendstoUniformly_iff.1 hu_unif) (ε / (2 * M)) (div_pos hε (by linarith)))
  refine ⟨K₀, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, ← integral_sub (hint_seq k) hint_lim]
  have hle : |∫ p in Ω, (uSeq k p * g p - uLim p * g p)| ≤
      (2 * P * T) * (B₀ * (ε / (2 * M))) := by
    have hnorm := norm_integral_le_integral_norm (fun p ↦ uSeq k p * g p - uLim p * g p)
      (μ := volume.restrict Ω)
    rw [Real.norm_eq_abs] at hnorm
    refine hnorm.trans ?_
    have hpt : ∀ p ∈ Ω, ‖uSeq k p * g p - uLim p * g p‖ ≤ B₀ * (ε / (2 * M)) := fun p hp ↦ by
      rw [Real.norm_eq_abs, show uSeq k p * g p - uLim p * g p = (uSeq k p - uLim p) * g p by ring,
        abs_mul, mul_comm]
      have hg_bd : |g p| ≤ B₀ := (hB p (hΩ_sub hp)).trans (le_max_left B 0)
      have hdu : |uSeq k p - uLim p| ≤ ε / (2 * M) := by
        rw [abs_sub_comm, ← Real.dist_eq]
        exact (hK₀ k hk p).le
      exact mul_le_mul hg_bd hdu (abs_nonneg _) hB₀_nn
    have hmono := setIntegral_mono_on ((hint_seq k).sub hint_lim).norm
      (integrableOn_const (by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ioo]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
      (measurableSet_Ico.prod measurableSet_Ioo) hpt
    refine hmono.trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, hvol_real]
  have hM_ge : 2 * P * T * B₀ ≤ M := le_max_left _ _
  calc |∫ p in Ω, (uSeq k p * g p - uLim p * g p)|
      ≤ (2 * P * T * B₀) * (ε / (2 * M)) := by linarith
    _ ≤ M * (ε / (2 * M)) := mul_le_mul_of_nonneg_right hM_ge (div_pos hε (by linarith)).le
    _ = ε / 2 := by field_simp [hM_pos.ne']
    _ < ε := half_lt_self hε

private lemma continuous_deriv_fst_comp {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (y, p.2)) p.1) := by
  rw [show (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (y, p.2)) p.1) = fun p ↦ fderiv ℝ φ p (1, 0) from
    funext fun p ↦ (((hφ.differentiable one_ne_zero p).hasFDerivAt).comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv]
  exact (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma continuous_deriv_snd_comp {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (p.1, s)) p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (p.1, s)) p.2) = fun p ↦ fderiv ℝ φ p (0, 1) from
    funext fun p ↦ (((hφ.differentiable one_ne_zero p).hasFDerivAt).comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv]
  exact (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma periodic_test_cutoff_eq {P T : ℝ}
    {ψ : ℝ × ℝ → ℝ} (hψ_cont : Continuous ψ)
    (hψ_supp : ∃ δ > 0, δ < T / 2 ∧ ∀ x t, t ∉ Icc δ (T - δ) → ψ (x, t) = 0) :
    let χ : ℝ → ℝ := fun x ↦ max 0 (min 1 (P + 1 - |x|))
    let ψc : ℝ × ℝ → ℝ := fun p ↦ χ p.1 * ψ p
    Continuous ψc ∧ HasCompactSupport ψc ∧
      ∀ p ∈ Ico (-P) P ×ˢ Ioo 0 T, ψc p = ψ p := by
  rcases hψ_supp with ⟨δ, hδ0, hδT, hψ0⟩
  let χ : ℝ → ℝ := fun x ↦ max 0 (min 1 (P + 1 - |x|))
  let ψc : ℝ × ℝ → ℝ := fun p ↦ χ p.1 * ψ p
  have hχ_cont : Continuous χ :=
    continuous_const.max (continuous_const.min (continuous_const.sub continuous_abs))
  refine ⟨(hχ_cont.comp continuous_fst).mul hψ_cont, ?_, fun p hp ↦ ?_⟩
  · refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (-(P + 1)) (P + 1) ×ˢ Icc 0 T)) ?_
    rintro ⟨x, t⟩ hne
    rw [Function.mem_support] at hne
    have hχ_ne : χ x ≠ 0 := fun h0 ↦ hne (by change χ x * ψ (x, t) = 0; rw [h0, zero_mul])
    have hψ_ne : ψ (x, t) ≠ 0 := fun h0 ↦ hne (by change χ x * ψ (x, t) = 0; rw [h0, mul_zero])
    have hx_abs : |x| ≤ P + 1 := by
      by_contra hgt
      have hgt' : P + 1 < |x| := not_le.1 hgt
      apply hχ_ne
      simp only [χ, min_eq_right (by linarith : P + 1 - |x| ≤ 1),
        max_eq_left (by linarith : P + 1 - |x| ≤ 0)]
    have ht_mem : t ∈ Icc δ (T - δ) := by
      by_contra hnot
      exact hψ_ne (hψ0 x t hnot)
    exact ⟨abs_le.1 hx_abs, ⟨hδ0.le.trans ht_mem.1, ht_mem.2.trans (by linarith)⟩⟩
  · have hx_abs : |p.1| ≤ P := abs_le.2 ⟨hp.1.1, hp.1.2.le⟩
    have hχ_one : χ p.1 = 1 := by
      simp only [χ, min_eq_left (by linarith : (1 : ℝ) ≤ P + 1 - |p.1|),
        max_eq_right zero_le_one]
    change χ p.1 * ψ p = ψ p
    rw [hχ_one, one_mul]

/-! ### Main Regularity Package and Proposition 3 (`\label{prop.compactness}`) -/

/-- Complete regularity, boundedness, `L log L`, modulus of continuity, and weak-derivative
package satisfied by periodic limit triples `(u, ux, ut)` in Proposition 3 and Theorem 2. -/
structure IsPeriodicLimitRegularity (P LP T α dxBound dtBound cBound : ℝ)
    (u₀ : ℝ → ℝ) (u ux ut : ℝ × ℝ → ℝ) : Prop where
  cont : Continuous u
  per : ∀ x t, u (x + 2 * P, t) = u (x, t)
  clamp : ∀ x t, u (x, t) = u (x, min (max t 0) T)
  init : ∀ x, u (x, 0) = u₀ x
  ux_per : ∀ x t, ux (x + 2 * P, t) = ux (x, t)
  ut_per : ∀ x t, ut (x + 2 * P, t) = ut (x, t)
  u_linf : ∀ x t, |u (x, t)| ≤ α
  ramp_mono : ∀ t : ℝ, Monotone (fun x ↦ u (x, t) + LP * x)
  modulus : ∀ {x γ t h : ℝ}, 0 ≤ γ → 0 ≤ h → 0 ≤ t → t + h ≤ T →
    |u (x + γ, t + h) - u (x, t)| ≤ 6 * cBound * (logModulus γ + logModulus h)
  modulus_signed : ∀ {x₁ x₂ t₁ t₂ : ℝ}, t₁ ∈ Icc 0 T → t₂ ∈ Icc 0 T →
    |u (x₂, t₂) - u (x₁, t₁)| ≤ 6 * cBound * (logModulus |x₂ - x₁| + logModulus |t₂ - t₁|)
  u_llogL : ∀ t : ℝ, MemLlogL (fun x ↦ u (x, t)) (volume.restrict (Ico (-P) P))
  u_llogL_cont : ∀ t₀ ∈ Icc 0 T, Tendsto (fun t ↦
    llogLNorm (fun x ↦ u (x, t) - u (x, t₀)) (volume.restrict (Ico (-P) P)))
    (𝓝[Icc 0 T] t₀) (𝓝 0)
  ux_meas : AEStronglyMeasurable ux (volume.restrict (Ico (-P) P ×ˢ Ioo 0 T))
  ut_meas : AEStronglyMeasurable ut (volume.restrict (Ico (-P) P ×ˢ Ioo 0 T))
  ux_int : IntegrableOn ux (Ico (-P) P ×ˢ Ioo 0 T) volume
  ut_int : IntegrableOn ut (Ico (-P) P ×ˢ Ioo 0 T) volume
  ux_add_LP_ae_nonneg : ∀ᵐ p ∂(volume.restrict (Ico (-P) P ×ˢ Ioo 0 T)), 0 ≤ ux p + LP
  grad_llogL : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
    MemLlogL (fun x ↦ ux (x, t)) (volume.restrict (Ico (-P) P)) ∧
    MemLlogL (fun x ↦ ut (x, t)) (volume.restrict (Ico (-P) P)) ∧
    llogLNorm (fun x ↦ ux (x, t)) (volume.restrict (Ico (-P) P)) ≤ dxBound ∧
    llogLNorm (fun x ↦ ut (x, t)) (volume.restrict (Ico (-P) P)) ≤ dtBound ∧
    llogLNorm (fun x ↦ ux (x, t)) (volume.restrict (Ico (-P) P)) +
      llogLNorm (fun x ↦ ut (x, t)) (volume.restrict (Ico (-P) P)) ≤ cBound
  weakDeriv_x : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ →
    (∀ x t, ψ (x + 2 * P, t) = ψ (x, t)) →
    (∃ δ > 0, δ < T / 2 ∧ ∀ x t, t ∉ Icc δ (T - δ) → ψ (x, t) = 0) →
    ∫ p in Ico (-P) P ×ˢ Ioo 0 T, u p * deriv (fun x ↦ ψ (x, p.2)) p.1 =
      - ∫ p in Ico (-P) P ×ˢ Ioo 0 T, ux p * ψ p
  weakDeriv_t : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ →
    (∀ x t, ψ (x + 2 * P, t) = ψ (x, t)) →
    (∃ δ > 0, δ < T / 2 ∧ ∀ x t, t ∉ Icc δ (T - δ) → ψ (x, t) = 0) →
    ∫ p in Ico (-P) P ×ˢ Ioo 0 T, u p * deriv (fun s ↦ ψ (p.1, s)) p.2 =
      - ∫ p in Ico (-P) P ×ˢ Ioo 0 T, ut p * ψ p

theorem IsPeriodicLimitRegularity.mono
    {P LP T α α' dx dx' dt dt' c c' : ℝ} {u₀ : ℝ → ℝ} {u ux ut : ℝ × ℝ → ℝ}
    (h : IsPeriodicLimitRegularity P LP T α dx dt c u₀ u ux ut)
    (hα : α ≤ α') (hdx : dx ≤ dx') (hdt : dt ≤ dt') (hc : c ≤ c') :
    IsPeriodicLimitRegularity P LP T α' dx' dt' c' u₀ u ux ut where
  cont := h.cont
  per := h.per
  clamp := h.clamp
  init := h.init
  ux_per := h.ux_per
  ut_per := h.ut_per
  u_linf x t := (h.u_linf x t).trans hα
  ramp_mono := h.ramp_mono
  modulus hγ hh ht0 hth := (h.modulus hγ hh ht0 hth).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num))
      (add_nonneg (logModulus_nonneg _) (logModulus_nonneg _)))
  modulus_signed ht₁ ht₂ := (h.modulus_signed ht₁ ht₂).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num))
      (add_nonneg (logModulus_nonneg _) (logModulus_nonneg _)))
  u_llogL := h.u_llogL
  u_llogL_cont := h.u_llogL_cont
  ux_meas := h.ux_meas
  ut_meas := h.ut_meas
  ux_int := h.ux_int
  ut_int := h.ut_int
  ux_add_LP_ae_nonneg := h.ux_add_LP_ae_nonneg
  grad_llogL := by
    filter_upwards [h.grad_llogL] with t ht
    exact ⟨ht.1, ht.2.1, ht.2.2.1.trans hdx, ht.2.2.2.1.trans hdt, ht.2.2.2.2.trans hc⟩
  weakDeriv_x := h.weakDeriv_x
  weakDeriv_t := h.weakDeriv_t

/-- **Proposition 3 (`\label{prop.compactness}`)** for general `(H4)` periodic initial data:
extracts a subsequence `φ` along which `(q1Ext (φ k))` converges uniformly on all `ℝ × ℝ` to a
continuous `2 * P`-periodic limit `uLim` satisfying `IsPeriodicLimitRegularity`, and `q1ExtDx`,
`q1ExtDt` converge weakly in `L¹(I_P × (0, T))` to `uxLim`, `utLim`. -/
theorem prop_compactness_of_h4
    {T P LP : ℝ} {K u₀ du₀ : ℝ → ℝ} {M : ℕ}
    (hK : IsKernelH2 K) (h3 : IsPeriodicParamsH3 P M)
    (h4 : IsPeriodicInitialDataH4 P LP u₀ du₀) (hT : 0 < T)
    {N NT : ℕ → ℕ} (hMN : ∀ m, M ≤ N m) (hNT : ∀ m, 0 < NT m)
    (hdx_tend : Tendsto (fun m ↦ gridDx P (N m)) atTop (𝓝 0))
    (hcflT : ∀ m, SatisfiesCFLTime T P LP K u₀ (NT m))
    (hcflR : ∀ m, SatisfiesCFLRatio T P LP K u₀ (N m) (NT m))
    (uSeq : ∀ m, Fin (NT m + 1) → ZMod (2 * N m) → ℝ)
    (hu_sol : ∀ m, IsSchemeSolution T P LP K u₀ M (N m) (NT m) (uSeq m))
    (hu_linf : ∀ m n i, |uSeq m n i| ≤ linftyAlpha P LP T K u₀) :
    ∃ (φ : ℕ → ℕ) (uLim uxLim utLim : ℝ × ℝ → ℝ),
      StrictMono φ ∧
      IsPeriodicLimitRegularity P LP T (linftyAlpha P LP T K u₀)
        (h4GEBoundDx P LP T K u₀ du₀) (h4GEBoundDt P LP T K u₀ du₀)
        (h4GEBoundC P LP T K u₀ du₀) u₀ uLim uxLim utLim ∧
      TendstoUniformly
        (fun k (p : ℝ × ℝ) ↦ q1Ext P T (N (φ k)) (NT (φ k)) (uSeq (φ k)) p.1 p.2)
        uLim atTop ∧
      (∀ ψ : ℝ × ℝ → ℝ, Continuous ψ → HasCompactSupport ψ →
        Tendsto (fun k ↦ ∫ p in Ico (-P) P ×ˢ Ioo 0 T,
          q1ExtDx P T (N (φ k)) (NT (φ k)) (uSeq (φ k)) p.1 p.2 * ψ p)
          atTop (𝓝 (∫ p in Ico (-P) P ×ˢ Ioo 0 T, uxLim p * ψ p)) ∧
        Tendsto (fun k ↦ ∫ p in Ico (-P) P ×ˢ Ioo 0 T,
          q1ExtDt P T (N (φ k)) (NT (φ k)) (uSeq (φ k)) p.1 p.2 * ψ p)
          atTop (𝓝 (∫ p in Ico (-P) P ×ˢ Ioo 0 T, utLim p * ψ p))) := by
  obtain ⟨hP, hM⟩ := (isPeriodicParamsH3_iff P M).1 h3
  have hN : ∀ m, 0 < N m := fun m ↦ lt_of_lt_of_le hM (hMN m)
  have hLP := h4.LP_nonneg
  have hC_pos := h4GEBoundC_pos P LP T K u₀ du₀
  obtain ⟨φ₁, uLim, hφ₁, hu_cont, hu_per, hu_clamp, hu_unif₁⟩ :=
    exists_subseq_q1Ext_arzela_ascoli hP hT hC_pos.le hN uSeq
      (fun m x t ↦ abs_q1Ext_le P T (N m) (NT m) (uSeq m) (hu_linf m) x t)
      (fun m x₁ x₂ t₁ t₂ ht₁ ht₂ ↦
        q1Ext_modulus_signed_of_h4 hK h3 h4 (hMN m) hT (hNT m) (hcflT m) (hcflR m)
          (hu_sol m) (hu_linf m) ht₁ ht₂)
  let Cdx : ℝ := (∫ x in Ico (-P) P, entropyF (du₀ x + LP)) +
    discreteEntropyZeta T LP K * periodicTV P u₀
  let Λ : ℝ := max 1 (5 * linftyAlpha P LP T K u₀ * l1NormReal K)
  let Cdt : ℝ := 4 * Λ * Cdx + 8 * P * LP * entropyF Λ
  let L1dx : ℝ := 2 * periodicTV P u₀ * Real.exp (10 * LP * T * l1NormReal K)
  let L1dt : ℝ := 10 * linftyAlpha P LP T K u₀ * l1NormReal K *
    (2 * P * LP + periodicTV P u₀ * Real.exp (10 * LP * T * l1NormReal K))
  let Ax : ℝ := L1dx + 2 * P * LP + Cdx
  let At : ℝ := L1dt + Cdt
  have hCdx_nn : 0 ≤ Cdx := add_nonneg
    (setIntegral_nonneg measurableSet_Ico fun _ _ ↦ entropyF_nonneg _)
    (mul_nonneg (discreteEntropyZeta_nonneg hT.le hLP K) (periodicTV_nonneg P u₀))
  have hAx_nn : 0 ≤ Ax := by
    have hL1 : 0 ≤ L1dx := mul_nonneg (mul_nonneg zero_le_two (periodicTV_nonneg P u₀))
      (Real.exp_pos _).le
    have hPLP : 0 ≤ 2 * P * LP := mul_nonneg (mul_nonneg zero_le_two hP.le) hLP
    exact add_nonneg (add_nonneg hL1 hPLP) hCdx_nn
  have hAt_nn : 0 ≤ At := by
    have hΛ : 0 ≤ Λ := zero_le_one.trans (le_max_left _ _)
    have hCdt_nn : 0 ≤ Cdt := add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hΛ) hCdx_nn)
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hP.le) hLP) (entropyF_nonneg _))
    have hL1dt_nn : 0 ≤ L1dt := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (linftyAlpha_nonneg P LP T K u₀)) (l1NormReal_nonneg K))
      (add_nonneg (mul_nonneg (mul_nonneg zero_le_two hP.le) hLP)
        (mul_nonneg (periodicTV_nonneg P u₀) (Real.exp_pos _).le))
    exact add_nonneg hL1dt_nn hCdt_nn
  let Ω : Set (ℝ × ℝ) := Ico (-P) P ×ˢ Ioo 0 T
  let μP : Measure ℝ := volume.restrict (Ico (-P) P)
  have : IsFiniteMeasure μP := ⟨by simp⟩
  let θx₁ : ℕ → ℝ × ℝ → ℝ := fun k p ↦
    q1ExtDx P T (N (φ₁ k)) (NT (φ₁ k)) (uSeq (φ₁ k)) p.1 p.2 + LP
  have hθx₁_meas : ∀ k, AEStronglyMeasurable (θx₁ k) (volume.restrict Ω) := fun k ↦
    ((measurable_q1ExtDx P T (N (φ₁ k)) (NT (φ₁ k)) (uSeq (φ₁ k))).add_const
      LP).aestronglyMeasurable
  have hθx₁_slice : ∀ k, ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      IntegrableOn (fun x ↦ θx₁ k (x, t)) (Ico (-P) P) volume ∧
      IntegrableOn (fun x ↦ entropyF |θx₁ k (x, t)|) (Ico (-P) P) volume ∧
      (∫ x in Ico (-P) P, |θx₁ k (x, t)|) +
        (∫ x in Ico (-P) P, entropyF |θx₁ k (x, t)|) ≤ Ax := fun k ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (q1Ext_abs_add_entropyF_bounds_of_h4 hK h3 h4 (hMN (φ₁ k)) hT (hNT (φ₁ k))
      (hcflT (φ₁ k)) (hcflR (φ₁ k)) (hu_sol (φ₁ k)) (hu_linf (φ₁ k))
      (Ioo_subset_Icc_self ht)).1
  obtain ⟨φ₂, wx₀, hφ₂, hwx₀_meas, hwx₀_slice, hwx₀_test⟩ :=
    exists_subseq_weak_l1_compactness measurableSet_Ico hT hAx_nn hθx₁_meas hθx₁_slice
  let θt₂ : ℕ → ℝ × ℝ → ℝ := fun k p ↦
    q1ExtDt P T (N (φ₁ (φ₂ k))) (NT (φ₁ (φ₂ k))) (uSeq (φ₁ (φ₂ k))) p.1 p.2
  have hθt₂_meas : ∀ k, AEStronglyMeasurable (θt₂ k) (volume.restrict Ω) := fun k ↦
    (measurable_q1ExtDt P T (N (φ₁ (φ₂ k))) (NT (φ₁ (φ₂ k)))
      (uSeq (φ₁ (φ₂ k)))).aestronglyMeasurable
  have hθt₂_slice : ∀ k, ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      IntegrableOn (fun x ↦ θt₂ k (x, t)) (Ico (-P) P) volume ∧
      IntegrableOn (fun x ↦ entropyF |θt₂ k (x, t)|) (Ico (-P) P) volume ∧
      (∫ x in Ico (-P) P, |θt₂ k (x, t)|) +
        (∫ x in Ico (-P) P, entropyF |θt₂ k (x, t)|) ≤ At := fun k ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (q1Ext_abs_add_entropyF_bounds_of_h4 hK h3 h4 (hMN (φ₁ (φ₂ k))) hT (hNT (φ₁ (φ₂ k)))
      (hcflT (φ₁ (φ₂ k))) (hcflR (φ₁ (φ₂ k))) (hu_sol (φ₁ (φ₂ k))) (hu_linf (φ₁ (φ₂ k)))
      (Ioo_subset_Icc_self ht)).2
  obtain ⟨φ₃, ut₀, hφ₃, hut₀_meas, hut₀_slice, hut₀_test⟩ :=
    exists_subseq_weak_l1_compactness measurableSet_Ico hT hAt_nn hθt₂_meas hθt₂_slice
  let φ : ℕ → ℕ := fun k ↦ φ₁ (φ₂ (φ₃ k))
  have hφ : StrictMono φ := hφ₁.comp (hφ₂.comp hφ₃)
  let uxLim : ℝ × ℝ → ℝ := fun p ↦ wx₀ (wrapPeriodic P p.1, p.2) - LP
  let utLim : ℝ × ℝ → ℝ := fun p ↦ ut₀ (wrapPeriodic P p.1, p.2)
  have hu_unif : TendstoUniformly
      (fun k (p : ℝ × ℝ) ↦ q1Ext P T (N (φ k)) (NT (φ k)) (uSeq (φ k)) p.1 p.2) uLim atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 ((Metric.tendstoUniformly_iff.1 hu_unif₁) ε hε)
    refine eventually_atTop.2 ⟨K₀, fun k hk p ↦ ?_⟩
    exact hK₀ (φ₂ (φ₃ k)) (hk.trans ((hφ₂.comp hφ₃).id_le k)) p
  have hux_eq_on : ∀ p ∈ Ω, uxLim p = wx₀ p - LP := fun p hp ↦ by
    dsimp only [uxLim]; rw [wrapPeriodic_eq_self hP hp.1]
  have hut_eq_on : ∀ p ∈ Ω, utLim p = ut₀ p := fun p hp ↦ by
    dsimp only [utLim]; rw [wrapPeriodic_eq_self hP hp.1]
  have hux_per : ∀ x t, uxLim (x + 2 * P, t) = uxLim (x, t) := fun x t ↦ by
    dsimp only [uxLim]; rw [wrapPeriodic_per hP x]
  have hut_per : ∀ x t, utLim (x + 2 * P, t) = utLim (x, t) := fun x t ↦ by
    dsimp only [utLim]; rw [wrapPeriodic_per hP x]
  have hwx₀_int : IntegrableOn wx₀ Ω volume :=
    integrableOn_of_slicewise_l1_bound hwx₀_meas (by
      filter_upwards [hwx₀_slice] with t ht
      exact ⟨ht.1, (le_add_of_nonneg_right
        (setIntegral_nonneg measurableSet_Ico fun _ _ ↦ entropyF_nonneg _)).trans ht.2.2⟩)
  have hut₀_int : IntegrableOn ut₀ Ω volume :=
    integrableOn_of_slicewise_l1_bound hut₀_meas (by
      filter_upwards [hut₀_slice] with t ht
      exact ⟨ht.1, (le_add_of_nonneg_right
        (setIntegral_nonneg measurableSet_Ico fun _ _ ↦ entropyF_nonneg _)).trans ht.2.2⟩)
  have hux_meas : AEStronglyMeasurable uxLim (volume.restrict Ω) :=
    (hwx₀_meas.sub aestronglyMeasurable_const).congr
      ((ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ioo)).mono fun p hp ↦
        (hux_eq_on p hp).symm)
  have hut_meas : AEStronglyMeasurable utLim (volume.restrict Ω) :=
    hut₀_meas.congr ((ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ioo)).mono fun p hp ↦
      (hut_eq_on p hp).symm)
  have hux_int : IntegrableOn uxLim Ω volume :=
    (hwx₀_int.sub (integrableOn_const (by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ioo]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))).congr_fun
      (fun p hp ↦ (hux_eq_on p hp).symm) (measurableSet_Ico.prod measurableSet_Ioo)
  have hut_int : IntegrableOn utLim Ω volume :=
    hut₀_int.congr_fun (fun p hp ↦ (hut_eq_on p hp).symm)
      (measurableSet_Ico.prod measurableSet_Ioo)
  have hwx_test : ∀ ψ : ℝ × ℝ → ℝ, Continuous ψ → HasCompactSupport ψ →
      Tendsto (fun k ↦ ∫ p in Ω, q1ExtDx P T (N (φ k)) (NT (φ k)) (uSeq (φ k)) p.1 p.2 * ψ p)
        atTop (𝓝 (∫ p in Ω, uxLim p * ψ p)) := fun ψ hψ_cont hψ_supp ↦ by
    have h1 := (hwx₀_test ψ hψ_cont hψ_supp).comp hφ₃.tendsto_atTop
    have hLP_int : IntegrableOn (fun p : ℝ × ℝ ↦ LP * ψ p) Ω volume :=
      ((continuous_const.mul hψ_cont).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (-P) P ×ˢ Icc 0 T))).mono_set
        (prod_mono Ico_subset_Icc_self Ioo_subset_Icc_self)
    have hint_wxψ : IntegrableOn (fun p ↦ wx₀ p * ψ p) Ω volume := by
      obtain ⟨Bψ, hBψ⟩ := hψ_supp.exists_bound_of_continuous hψ_cont
      refine (hwx₀_int.norm.mul_const (max Bψ 0)).mono'
        (hwx₀_meas.mul hψ_cont.aestronglyMeasurable) (Eventually.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((hBψ p).trans (le_max_left _ _)) (abs_nonneg _)
    have hint_seq : ∀ k, IntegrableOn
        (fun p ↦ q1ExtDx P T (N (φ k)) (NT (φ k)) (uSeq (φ k)) p.1 p.2 * ψ p) Ω volume := by
      intro k
      obtain ⟨Bψ, hBψ⟩ := hψ_supp.exists_bound_of_continuous hψ_cont
      have hdx_int := integrableOn_q1ExtDx_prod P T (N (φ k)) (NT (φ k)) (uSeq (φ k))
        (s := Ico (-P) P) (t := Ioo 0 T) (by simp) (by simp)
      refine (hdx_int.norm.mul_const (max Bψ 0)).mono'
        ((measurable_q1ExtDx P T (N (φ k)) (NT (φ k)) (uSeq (φ k))).aestronglyMeasurable.mul
          hψ_cont.aestronglyMeasurable) (Eventually.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((hBψ p).trans (le_max_left _ _)) (abs_nonneg _)
    have h2 := h1.sub_const (∫ p in Ω, LP * ψ p)
    have hrhs : (∫ p in Ω, wx₀ p * ψ p) - ∫ p in Ω, LP * ψ p = ∫ p in Ω, uxLim p * ψ p := by
      rw [← integral_sub hint_wxψ hLP_int]
      exact setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ioo) fun p hp ↦ by
        rw [hux_eq_on p hp]; ring
    rw [hrhs] at h2
    refine h2.congr' (Eventually.of_forall fun k ↦ ?_)
    dsimp only [Function.comp_apply, θx₁, φ]
    have hadd_int : IntegrableOn
        (fun p ↦ (q1ExtDx P T (N (φ k)) (NT (φ k)) (uSeq (φ k)) p.1 p.2 + LP) * ψ p)
        Ω volume :=
      ((hint_seq k).add hLP_int).congr_fun (fun p _ ↦ by simp only [Pi.add_apply]; ring)
        (measurableSet_Ico.prod measurableSet_Ioo)
    rw [← integral_sub hadd_int hLP_int]
    exact setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ioo) fun p _ ↦ by ring
  have hut_test : ∀ ψ : ℝ × ℝ → ℝ, Continuous ψ → HasCompactSupport ψ →
      Tendsto (fun k ↦ ∫ p in Ω, q1ExtDt P T (N (φ k)) (NT (φ k)) (uSeq (φ k)) p.1 p.2 * ψ p)
        atTop (𝓝 (∫ p in Ω, utLim p * ψ p)) := fun ψ hψ_cont hψ_supp ↦ by
    have h1 := hut₀_test ψ hψ_cont hψ_supp
    have hrhs : ∫ p in Ω, ut₀ p * ψ p = ∫ p in Ω, utLim p * ψ p :=
      setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ioo) fun p hp ↦ by
        rw [hut_eq_on p hp]
    have h1' : Tendsto
        (fun k ↦ ∫ p in Ω, q1ExtDt P T (N (φ k)) (NT (φ k)) (uSeq (φ k)) p.1 p.2 * ψ p)
        atTop (𝓝 (∫ p in Ω, ut₀ p * ψ p)) := h1
    exact hrhs ▸ h1'
  have hwx_nn_ae : ∀ᵐ p ∂(volume.restrict Ω), 0 ≤ uxLim p + LP := by
    have hnonneg : ∀ k (p : ℝ × ℝ),
        0 ≤ q1ExtDx P T (N (φ k)) (NT (φ k)) (uSeq (φ k)) p.1 p.2 + LP :=
      fun k p ↦ by
        have hgrad := (schemeSolution_properties_of_linfty hK h3 h4 (hMN (φ k)) hT (hNT (φ k))
          (hcflT (φ k)) (hcflR (φ k)) (hu_sol (φ k)) (hu_linf (φ k))).1
        exact q1ExtDx_add_LP_nonneg P T LP (N (φ k)) (NT (φ k)) (uSeq (φ k)) hLP hgrad p.1 p.2
    have hae_w0 := ae_nonneg_of_weak_limit_Ico (P := P) (T := T)
      (w := fun k p ↦ q1ExtDx P T (N (φ k)) (NT (φ k)) (uSeq (φ k)) p.1 p.2 + LP) hnonneg
      hwx₀_int (fun ψ hψc hψs ↦ (hwx₀_test ψ hψc hψs).comp hφ₃.tendsto_atTop)
    filter_upwards
      [hae_w0, ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ioo)] with p hp1 hp2
    rw [hux_eq_on p hp2]; linarith
  have hlog2_ge1 : 1 ≤ Real.log (1 + Real.exp 2) := by
    have hle : Real.exp 1 ≤ 1 + Real.exp 2 := by
      have := Real.exp_le_exp.2 (by norm_num : (1 : ℝ) ≤ 2); linarith
    have := Real.log_le_log (Real.exp_pos 1) hle
    rwa [Real.log_exp] at this
  have hlog2_nn : 0 ≤ Real.log (1 + Real.exp 2) := zero_le_one.trans hlog2_ge1
  have hgrad_llogL : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      MemLlogL (fun x ↦ uxLim (x, t)) μP ∧
      MemLlogL (fun x ↦ utLim (x, t)) μP ∧
      llogLNorm (fun x ↦ uxLim (x, t)) μP ≤ h4GEBoundDx P LP T K u₀ du₀ ∧
      llogLNorm (fun x ↦ utLim (x, t)) μP ≤ h4GEBoundDt P LP T K u₀ du₀ ∧
      llogLNorm (fun x ↦ uxLim (x, t)) μP + llogLNorm (fun x ↦ utLim (x, t)) μP ≤
        h4GEBoundC P LP T K u₀ du₀ := by
    filter_upwards [hwx₀_slice, hut₀_slice] with t hx_sl ht_sl
    rcases hx_sl with ⟨hw_int, hw_ent, hw_sum⟩
    rcases ht_sl with ⟨ht_int, ht_ent, ht_sum⟩
    have hLP_mem : MemLlogL (fun _ : ℝ ↦ -LP) μP := memLlogL_const_Ico P (-LP)
    have hw_nn : ∀ᵐ x ∂μP, 0 ≤ |wx₀ (x, t)| := Eventually.of_forall fun _ ↦ abs_nonneg _
    have hwa_mem : MemLlogL (fun x ↦ |wx₀ (x, t)|) μP :=
      (integrable_entropyF_iff_memLlogL hw_int.abs hw_nn).1 hw_ent
    have hw_mem : MemLlogL (fun x ↦ wx₀ (x, t)) μP :=
      memLlogL_of_abs hw_int.aestronglyMeasurable hwa_mem
    have hux_sub : (fun x ↦ uxLim (x, t)) =ᵐ[μP] (fun x ↦ wx₀ (x, t)) + (fun _ ↦ -LP) := by
      filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
      dsimp only [uxLim, Pi.add_apply]; rw [wrapPeriodic_eq_self hP hx]; ring
    have hux_mem : MemLlogL (fun x ↦ uxLim (x, t)) μP :=
      memLlogL_iff.2 (MemOrlicz.congr_ae (MemOrlicz.add isYoungFunction_zygmundYoung
        (memLlogL_iff.1 hw_mem) (memLlogL_iff.1 hLP_mem)) hux_sub.symm)
    have hw_norm_le : llogLNorm (fun x ↦ wx₀ (x, t)) μP ≤
        1 + Ax * Real.log (1 + Real.exp 2) := by
      rw [← llogLNorm_abs]
      have h1 := llogLNorm_le_integral_entropyF hw_int.abs hw_nn hw_ent
      have h_int_nn : 0 ≤ ∫ x, |wx₀ (x, t)| ∂μP := integral_nonneg fun _ ↦ abs_nonneg _
      have h_ent_nn : 0 ≤ ∫ x, entropyF |wx₀ (x, t)| ∂μP :=
        integral_nonneg fun _ ↦ entropyF_nonneg _
      have hcomb : (∫ x, |wx₀ (x, t)| ∂μP) * Real.log (1 + Real.exp 2) +
            ∫ x, entropyF |wx₀ (x, t)| ∂μP ≤
          ((∫ x, |wx₀ (x, t)| ∂μP) + ∫ x, entropyF |wx₀ (x, t)| ∂μP) *
            Real.log (1 + Real.exp 2) := by nlinarith
      have hmul := mul_le_mul_of_nonneg_right hw_sum hlog2_nn
      change llogLNorm (fun x ↦ |wx₀ (x, t)|) μP ≤ _; linarith
    have hLP_norm_le : llogLNorm (fun _ : ℝ ↦ -LP) μP ≤
        LP * (1 + 2 * P * Real.log (1 + Real.exp 2) + 2 * P * (Real.exp 1)⁻¹) := by
      rw [show (fun _ : ℝ ↦ -LP) = (-LP) • (fun _ : ℝ ↦ (1 : ℝ)) from funext fun _ ↦ by simp,
        llogLNorm_const_smul, abs_neg, abs_of_nonneg hLP]
      exact mul_le_mul_of_nonneg_left (llogLNorm_const_one_Ico_le hP.le) hLP
    have hux_norm_le : llogLNorm (fun x ↦ uxLim (x, t)) μP ≤ h4GEBoundDx P LP T K u₀ du₀ := by
      rw [llogLNorm_congr_ae hux_sub]
      have htri := llogLNorm_add_le hw_mem hLP_mem
      rw [h4GEBoundDx_def]; dsimp only [Ax, L1dx, Cdx] at hw_norm_le ⊢; linarith
    have hta_nn : ∀ᵐ x ∂μP, 0 ≤ |ut₀ (x, t)| := Eventually.of_forall fun _ ↦ abs_nonneg _
    have hta_mem : MemLlogL (fun x ↦ |ut₀ (x, t)|) μP :=
      (integrable_entropyF_iff_memLlogL ht_int.abs hta_nn).1 ht_ent
    have hut₀_mem : MemLlogL (fun x ↦ ut₀ (x, t)) μP :=
      memLlogL_of_abs ht_int.aestronglyMeasurable hta_mem
    have hut_sub : (fun x ↦ utLim (x, t)) =ᵐ[μP] (fun x ↦ ut₀ (x, t)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
      dsimp only [utLim]; rw [wrapPeriodic_eq_self hP hx]
    have hut_mem : MemLlogL (fun x ↦ utLim (x, t)) μP :=
      memLlogL_iff.2 (MemOrlicz.congr_ae (memLlogL_iff.1 hut₀_mem) hut_sub.symm)
    have hut_norm_le : llogLNorm (fun x ↦ utLim (x, t)) μP ≤ h4GEBoundDt P LP T K u₀ du₀ := by
      rw [llogLNorm_congr_ae hut_sub, ← llogLNorm_abs]
      have h1 := llogLNorm_le_integral_entropyF ht_int.abs hta_nn ht_ent
      have h_ent_nn : 0 ≤ ∫ x, entropyF |ut₀ (x, t)| ∂μP :=
        integral_nonneg fun _ ↦ entropyF_nonneg _
      have hcomb : (∫ x, |ut₀ (x, t)| ∂μP) * Real.log (1 + Real.exp 2) +
            ∫ x, entropyF |ut₀ (x, t)| ∂μP ≤
          ((∫ x, |ut₀ (x, t)| ∂μP) + ∫ x, entropyF |ut₀ (x, t)| ∂μP) *
            Real.log (1 + Real.exp 2) := by nlinarith
      have hmul := mul_le_mul_of_nonneg_right ht_sum hlog2_nn
      rw [h4GEBoundDt_def]; dsimp only [At, L1dt, Cdt, Λ, Cdx] at hmul ⊢
      change llogLNorm (fun x ↦ |ut₀ (x, t)|) μP ≤ _; linarith
    have hsum_le : llogLNorm (fun x ↦ uxLim (x, t)) μP + llogLNorm (fun x ↦ utLim (x, t)) μP ≤
        h4GEBoundC P LP T K u₀ du₀ := by
      rw [h4GEBoundC_def]
      exact (add_le_add hux_norm_le hut_norm_le).trans ((le_max_left _ _).trans (le_max_left _ _))
    exact ⟨hux_mem, hut_mem, hux_norm_le, hut_norm_le, hsum_le⟩
  have hu_init : ∀ x, uLim (x, 0) = u₀ x := fun x ↦ by
    have ht1 : Tendsto (fun k ↦ q1Ext P T (N (φ k)) (NT (φ k)) (uSeq (φ k)) x 0)
        atTop (𝓝 (uLim (x, 0))) := hu_unif.tendsto_at (x, 0)
    have ht2 := (tendsto_q1Ext_init_zero hP hT h4.cont h4.per hN hNT hdx_tend uSeq
      (fun m ↦ ((isSchemeSolution_iff T P LP K u₀ M (N m) (NT m) (uSeq m)).1
        (hu_sol m)).1) x).comp hφ.tendsto_atTop
    exact tendsto_nhds_unique ht1 ht2
  have hu_linf_lim : ∀ x t, |uLim (x, t)| ≤ linftyAlpha P LP T K u₀ := fun x t ↦
    le_of_tendsto ((hu_unif.tendsto_at (x, t)).abs) (Eventually.of_forall fun k ↦
      abs_q1Ext_le P T (N (φ k)) (NT (φ k)) (uSeq (φ k)) (hu_linf (φ k)) x t)
  have hu_ramp_mono : ∀ t : ℝ, Monotone (fun x ↦ uLim (x, t) + LP * x) := fun t x₁ x₂ h12 ↦ by
    set s : ℝ := min (max t 0) T
    have hs : s ∈ Icc 0 T := ⟨le_min (le_max_right _ _) hT.le, min_le_right _ _⟩
    have hstep : ∀ k : ℕ, q1Ext P T (N (φ k)) (NT (φ k)) (uSeq (φ k)) x₁ t + LP * x₁ ≤
        q1Ext P T (N (φ k)) (NT (φ k)) (uSeq (φ k)) x₂ t + LP * x₂ := fun k ↦ by
      have hgrad := (schemeSolution_properties_of_linfty hK h3 h4 (hMN (φ k)) hT (hNT (φ k))
        (hcflT (φ k)) (hcflR (φ k)) (hu_sol (φ k)) (hu_linf (φ k))).1
      rw [q1Ext_clamp_time hT.le (x := x₁), q1Ext_clamp_time hT.le (x := x₂)]
      have hdiff : q1Ext P T (N (φ k)) (NT (φ k)) (uSeq (φ k)) x₂ s + LP * x₂ -
          (q1Ext P T (N (φ k)) (NT (φ k)) (uSeq (φ k)) x₁ s + LP * x₁) =
          ∫ x in x₁..x₂, (q1ExtDx P T (N (φ k)) (NT (φ k)) (uSeq (φ k)) x s + LP) := by
        rw [intervalIntegral.integral_add
          (intervalIntegrable_q1ExtDx_x P T (N (φ k)) (NT (φ k)) (uSeq (φ k)) s x₁ x₂)
          intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul,
          ← q1Ext_sub_eq_integral_q1ExtDx hP hT (hN (φ k)) (hNT (φ k)) (uSeq (φ k)) hs x₁ x₂]
        ring
      have hint_nn : 0 ≤ ∫ x in x₁..x₂,
          (q1ExtDx P T (N (φ k)) (NT (φ k)) (uSeq (φ k)) x s + LP) :=
        intervalIntegral.integral_nonneg h12 fun x _ ↦
          q1ExtDx_add_LP_nonneg P T LP (N (φ k)) (NT (φ k)) (uSeq (φ k)) hLP hgrad x s
      linarith
    exact le_of_tendsto_of_tendsto' ((hu_unif.tendsto_at (x₁, t)).add tendsto_const_nhds)
      ((hu_unif.tendsto_at (x₂, t)).add tendsto_const_nhds) hstep
  have hu_mod : ∀ {x γ t h : ℝ}, 0 ≤ γ → 0 ≤ h → 0 ≤ t → t + h ≤ T →
      |uLim (x + γ, t + h) - uLim (x, t)| ≤
        6 * h4GEBoundC P LP T K u₀ du₀ * (logModulus γ + logModulus h) :=
    fun {x γ t h} hγ hh ht0 hth ↦
      le_of_tendsto (((hu_unif.tendsto_at (x + γ, t + h)).sub (hu_unif.tendsto_at (x, t))).abs)
        (Eventually.of_forall fun k ↦ q1Ext_modulus_of_h4 hK h3 h4 (hMN (φ k)) hT (hNT (φ k))
          (hcflT (φ k)) (hcflR (φ k)) (hu_sol (φ k)) (hu_linf (φ k)) hγ hh ht0 hth)
  have hu_mod_signed : ∀ {x₁ x₂ t₁ t₂ : ℝ}, t₁ ∈ Icc 0 T → t₂ ∈ Icc 0 T →
      |uLim (x₂, t₂) - uLim (x₁, t₁)| ≤
        6 * h4GEBoundC P LP T K u₀ du₀ * (logModulus |x₂ - x₁| + logModulus |t₂ - t₁|) :=
    fun {x₁ x₂ t₁ t₂} ht₁ ht₂ ↦
      le_of_tendsto (((hu_unif.tendsto_at (x₂, t₂)).sub (hu_unif.tendsto_at (x₁, t₁))).abs)
        (Eventually.of_forall fun k ↦ q1Ext_modulus_signed_of_h4 hK h3 h4 (hMN (φ k)) hT
          (hNT (φ k)) (hcflT (φ k)) (hcflR (φ k)) (hu_sol (φ k)) (hu_linf (φ k)) ht₁ ht₂)
  obtain ⟨hu_llogL, hu_llogL_cont⟩ := llogLNorm_diff_tendsto_zero_of_logModulus
    (T := T) (C := 6 * h4GEBoundC P LP T K u₀ du₀)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) hC_pos.le) hu_cont
    (fun x t₁ ht₁ t₂ ht₂ ↦ by
      have h := hu_mod_signed (x₁ := x) (x₂ := x) ht₁ ht₂
      simpa [sub_self, abs_zero, logModulus_zero, zero_add, mul_assoc] using h)
    (S := Ico (-P) P) (R := P) Ico_subset_Icc_self
  have hwd_x : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ →
      (∀ x t, ψ (x + 2 * P, t) = ψ (x, t)) →
      (∃ δ > 0, δ < T / 2 ∧ ∀ x t, t ∉ Icc δ (T - δ) → ψ (x, t) = 0) →
      ∫ p in Ω, uLim p * deriv (fun x ↦ ψ (x, p.2)) p.1 = - ∫ p in Ω, uxLim p * ψ p :=
    fun ψ hψ hψ_per hψ_supp ↦ by
      have h1 := tendsto_integral_uniform_mul hP hT hu_unif
        (fun k ↦ continuous_q1Ext P T (N (φ k)) (NT (φ k)) (uSeq (φ k)))
        (continuous_deriv_fst_comp (hψ.of_le (by simp)))
      obtain ⟨hψc_cont, hψc_supp, hψc_eq⟩ := periodic_test_cutoff_eq hψ.continuous hψ_supp
      have h2 := (hwx_test _ hψc_cont hψc_supp).neg
      have h2' : Tendsto (fun k ↦ - ∫ p in Ω,
          q1ExtDx P T (N (φ k)) (NT (φ k)) (uSeq (φ k)) p.1 p.2 * ψ p)
          atTop (𝓝 (- ∫ p in Ω, uxLim p * ψ p)) := by
        rw [setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ioo) fun p hp ↦
          congrArg (uxLim p * ·) (hψc_eq p hp)] at h2
        refine h2.congr' (Eventually.of_forall fun k ↦ ?_)
        congr 1
        exact setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ioo) fun p hp ↦
          congrArg (_ * ·) (hψc_eq p hp)
      have heq_seq : ∀ k, (∫ p in Ω, q1Ext P T (N (φ k)) (NT (φ k)) (uSeq (φ k)) p.1 p.2 *
            deriv (fun x ↦ ψ (x, p.2)) p.1) =
          - ∫ p in Ω, q1ExtDx P T (N (φ k)) (NT (φ k)) (uSeq (φ k)) p.1 p.2 * ψ p := fun k ↦
        integral_q1Ext_mul_deriv_x hP hT (hN (φ k)) (hNT (φ k)) (uSeq (φ k))
          (hψ.of_le (by simp)) hψ_per
      exact tendsto_nhds_unique h1 (h2'.congr fun k ↦ (heq_seq k).symm)
  have hwd_t : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ →
      (∀ x t, ψ (x + 2 * P, t) = ψ (x, t)) →
      (∃ δ > 0, δ < T / 2 ∧ ∀ x t, t ∉ Icc δ (T - δ) → ψ (x, t) = 0) →
      ∫ p in Ω, uLim p * deriv (fun s ↦ ψ (p.1, s)) p.2 = - ∫ p in Ω, utLim p * ψ p :=
    fun ψ hψ _ hψ_supp ↦ by
      rcases hψ_supp with ⟨δ, hδ0, hδT, hψ0⟩
      have h1 := tendsto_integral_uniform_mul hP hT hu_unif
        (fun k ↦ continuous_q1Ext P T (N (φ k)) (NT (φ k)) (uSeq (φ k)))
        (continuous_deriv_snd_comp (hψ.of_le (by simp)))
      obtain ⟨hψc_cont, hψc_supp, hψc_eq⟩ :=
        periodic_test_cutoff_eq hψ.continuous ⟨δ, hδ0, hδT, hψ0⟩
      have h2 := (hut_test _ hψc_cont hψc_supp).neg
      have h2' : Tendsto (fun k ↦ - ∫ p in Ω,
          q1ExtDt P T (N (φ k)) (NT (φ k)) (uSeq (φ k)) p.1 p.2 * ψ p)
          atTop (𝓝 (- ∫ p in Ω, utLim p * ψ p)) := by
        rw [setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ioo) fun p hp ↦
          congrArg (utLim p * ·) (hψc_eq p hp)] at h2
        refine h2.congr' (Eventually.of_forall fun k ↦ ?_)
        congr 1
        exact setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ioo) fun p hp ↦
          congrArg (_ * ·) (hψc_eq p hp)
      have hvanish : ∀ x ∈ Ico (-P) P, ψ (x, 0) = 0 ∧ ψ (x, T) = 0 := fun x _ ↦
        ⟨hψ0 x 0 (fun hmem ↦ by linarith [hmem.1]), hψ0 x T (fun hmem ↦ by linarith [hmem.2])⟩
      have heq_seq : ∀ k, (∫ p in Ω, q1Ext P T (N (φ k)) (NT (φ k)) (uSeq (φ k)) p.1 p.2 *
            deriv (fun s ↦ ψ (p.1, s)) p.2) =
          - ∫ p in Ω, q1ExtDt P T (N (φ k)) (NT (φ k)) (uSeq (φ k)) p.1 p.2 * ψ p := fun k ↦
        integral_q1Ext_mul_deriv_t_of_vanish hP hT (hN (φ k)) (hNT (φ k)) (uSeq (φ k))
          (hψ.of_le (by simp)) hvanish
      exact tendsto_nhds_unique h1 (h2'.congr fun k ↦ (heq_seq k).symm)
  exact ⟨φ, uLim, uxLim, utLim, hφ,
    { cont := hu_cont
      per := hu_per
      clamp := hu_clamp
      init := hu_init
      ux_per := hux_per
      ut_per := hut_per
      u_linf := hu_linf_lim
      ramp_mono := hu_ramp_mono
      modulus := hu_mod
      modulus_signed := hu_mod_signed
      u_llogL := hu_llogL
      u_llogL_cont := hu_llogL_cont
      ux_meas := hux_meas
      ut_meas := hut_meas
      ux_int := hux_int
      ut_int := hut_int
      ux_add_LP_ae_nonneg := hwx_nn_ae
      grad_llogL := hgrad_llogL
      weakDeriv_x := hwd_x
      weakDeriv_t := hwd_t },
    hu_unif, fun ψ hψc hψs ↦ ⟨hwx_test ψ hψc hψs, hut_test ψ hψc hψs⟩⟩

/-- **Proposition 3 (`\label{prop.compactness}`, `\label{rem.constansMP}`)**: `(P ≥ 1, M, N, NT)`-
uniform compactness theorem for `(H1)` initial data `v₀` lifted to `periodicInitialData v₀ P`. -/
theorem prop_compactness
    {T P : ℝ} {K v₀ dv₀ : ℝ → ℝ} {M : ℕ}
    (hv : IsInitialDataH1 v₀ dv₀) (hK : IsKernelH2 K) (h3 : IsPeriodicParamsH3 P M)
    (hP : 1 ≤ P) (hT : 0 < T)
    {N NT : ℕ → ℕ} (hMN : ∀ m, M ≤ N m) (hNT : ∀ m, 0 < NT m)
    (hdx_tend : Tendsto (fun m ↦ gridDx P (N m)) atTop (𝓝 0))
    (hcflT : ∀ m, SatisfiesCFLTime T P (periodicSlopeLP v₀ P) K (periodicInitialData v₀ P) (NT m))
    (hcflR : ∀ m, SatisfiesCFLRatio T P (periodicSlopeLP v₀ P) K (periodicInitialData v₀ P)
      (N m) (NT m))
    (uSeq : ∀ m, Fin (NT m + 1) → ZMod (2 * N m) → ℝ)
    (hu_sol : ∀ m, IsSchemeSolution T P (periodicSlopeLP v₀ P) K (periodicInitialData v₀ P)
      M (N m) (NT m) (uSeq m))
    (hu_linf : ∀ m n i,
      |uSeq m n i| ≤ linftyAlpha P (periodicSlopeLP v₀ P) T K (periodicInitialData v₀ P)) :
    ∃ (φ : ℕ → ℕ) (uLim uxLim utLim : ℝ × ℝ → ℝ),
      StrictMono φ ∧
      IsPeriodicLimitRegularity P (periodicSlopeLP v₀ P) T (unifAlpha T K v₀)
        (unifGEBoundDx T K v₀ dv₀) (unifGEBoundDt T K v₀ dv₀) (unifGEBoundC T K v₀ dv₀)
        (periodicInitialData v₀ P) uLim uxLim utLim ∧
      TendstoUniformly
        (fun k (p : ℝ × ℝ) ↦ q1Ext P T (N (φ k)) (NT (φ k)) (uSeq (φ k)) p.1 p.2)
        uLim atTop ∧
      (∀ ψ : ℝ × ℝ → ℝ, Continuous ψ → HasCompactSupport ψ →
        Tendsto (fun k ↦ ∫ p in Ico (-P) P ×ˢ Ioo 0 T,
          q1ExtDx P T (N (φ k)) (NT (φ k)) (uSeq (φ k)) p.1 p.2 * ψ p)
          atTop (𝓝 (∫ p in Ico (-P) P ×ˢ Ioo 0 T, uxLim p * ψ p)) ∧
        Tendsto (fun k ↦ ∫ p in Ico (-P) P ×ˢ Ioo 0 T,
          q1ExtDt P T (N (φ k)) (NT (φ k)) (uSeq (φ k)) p.1 p.2 * ψ p)
          atTop (𝓝 (∫ p in Ico (-P) P ×ˢ Ioo 0 T, utLim p * ψ p))) := by
  obtain ⟨h4, _, _⟩ := isPeriodicInitialDataH4_periodicInitialData hv hP
  obtain ⟨φ, uLim, uxLim, utLim, hφ, hreg, hunif, hweak⟩ :=
    prop_compactness_of_h4 hK h3 h4 hT hMN hNT hdx_tend hcflT hcflR uSeq hu_sol hu_linf
  refine ⟨φ, uLim, uxLim, utLim, hφ, hreg.mono
    ((linftyAlpha_periodicInitialData_le hv hP hT K).2.trans_eq (unifAlpha_def T K v₀).symm)
    (h4GEBoundDx_le_unifGEBoundDx (K := K) hv hP hT)
    (h4GEBoundDt_le_unifGEBoundDt (K := K) hv hP hT)
    (h4GEBoundC_le_unifGEBoundC (K := K) hv hP hT), hunif, hweak⟩

end Papers.arxiv_2501_18428
