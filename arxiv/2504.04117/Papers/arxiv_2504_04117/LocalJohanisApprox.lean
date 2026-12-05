module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michael Dymond and Olga Maleva, "Extreme non-differentiability of typical Lipschitz mappings",
arXiv:2504.04117, https://arxiv.org/abs/2504.04117 (published in Forum of Mathematics, Sigma 14
(2026) e93, DOI: 10.1017/fms.2026.10236). Original paper copyright (c) 2025 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Local Johanis Mollification Helpers

This internal helper module provides the interior `ε`-shrinking `Q_ε`,
1D bump mollifiers, and finite-dimensional mollified approximations (`johanisApprox`,
`johanisDerivApprox`) supporting `Papers/arxiv_2504_04117/LocalJohanis.lean`.

## Main declarations

- `interiorShrink`: the interior `ε`-shrinking `Q_ε = {x ∈ Q | ε < infEDist x Qᶜ}`.
- `interiorShrink_subset`, `interiorShrink_mono`,
  `interiorShrink_univ`, `isOpen_interiorShrink`,
  `thickening_subset_interiorShrink`: topological and inclusion API for
  `interiorShrink`.

## Source correspondence

- `td25.tex` (`arXiv:2504.04117v1`):
  - `\label{eq:qeps}`: `interiorShrink`, `interiorShrink_def`, `mem_interiorShrink_iff`,
    `interiorShrink_subset`, `isOpen_interiorShrink`, `thickening_subset_interiorShrink`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_04117

/-! ### Interior `ε`-shrinking `Q_ε` -/

section InteriorShrink

/-- Interior `ε`-shrinking of `Q`: `{x ∈ Q | ENNReal.ofReal ε < Metric.infEDist x Qᶜ}`. Using
`Metric.infEDist` handles `Q = Set.univ` faithfully (`interiorShrink Set.univ ε = Set.univ`). -/
def interiorShrink {X : Type*} [PseudoMetricSpace X] (Q : Set X) (ε : ℝ) : Set X :=
  {x ∈ Q | ENNReal.ofReal ε < Metric.infEDist x Qᶜ}

theorem interiorShrink_def {X : Type*} [PseudoMetricSpace X] (Q : Set X) (ε : ℝ) :
    interiorShrink Q ε = {x ∈ Q | ENNReal.ofReal ε < Metric.infEDist x Qᶜ} := rfl

@[simp, grind =]
theorem mem_interiorShrink_iff {X : Type*} [PseudoMetricSpace X] {Q : Set X} {ε : ℝ} {x : X} :
    x ∈ interiorShrink Q ε ↔ x ∈ Q ∧ ENNReal.ofReal ε < Metric.infEDist x Qᶜ := Iff.rfl

theorem interiorShrink_subset {X : Type*} [PseudoMetricSpace X] (Q : Set X) (ε : ℝ) :
    interiorShrink Q ε ⊆ Q := fun _ h ↦ h.1

theorem interiorShrink_mono {X : Type*} [PseudoMetricSpace X] {Q₁ Q₂ : Set X} (hQ : Q₁ ⊆ Q₂)
    {ε₁ ε₂ : ℝ} (hε : ε₂ ≤ ε₁) : interiorShrink Q₁ ε₁ ⊆ interiorShrink Q₂ ε₂ := fun x hx ↦
  ⟨hQ hx.1, ((ENNReal.ofReal_le_ofReal hε).trans_lt hx.2).trans_le
    (Metric.infEDist_anti (compl_subset_compl.mpr hQ) (x := x))⟩

@[simp]
theorem interiorShrink_univ {X : Type*} [PseudoMetricSpace X] (ε : ℝ) :
    interiorShrink (Set.univ : Set X) ε = Set.univ := by ext x; simp [ENNReal.ofReal_lt_top]

theorem isOpen_interiorShrink {X : Type*} [PseudoMetricSpace X] (Q : Set X) (ε : ℝ) :
    IsOpen (interiorShrink Q ε) := by
  by_cases hε : ε ≤ 0
  · have heq : interiorShrink Q ε = interior Q := by
      ext x; simp only [interiorShrink, mem_ofPred_eq, ENNReal.ofReal_of_nonpos hε, pos_iff_ne_zero,
        ne_eq, ← Metric.mem_closure_iff_infEDist_zero, closure_compl, mem_compl_iff, not_not]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨interior_subset h, h⟩⟩
    rw [heq]; exact isOpen_interior
  · push Not at hε
    have heq : interiorShrink Q ε = (fun x ↦ Metric.infEDist x Qᶜ) ⁻¹' Ioi (ENNReal.ofReal ε) := by
      ext x; simp only [interiorShrink, mem_ofPred_eq, mem_preimage, mem_Ioi]
      refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
      by_contra hx; rw [Metric.infEDist_zero_of_mem hx] at h; exact not_lt_of_ge bot_le h
    rw [heq]; exact Metric.continuous_infEDist.isOpen_preimage _ isOpen_Ioi

theorem thickening_subset_interiorShrink {X : Type*} [PseudoMetricSpace X] {Q E : Set X}
    {r ρ ε : ℝ} (hρ : 0 ≤ ρ) (hε : 0 < ε) (hsum : ρ + ε < r) (hrQ : Metric.thickening r E ⊆ Q) :
    Metric.thickening ρ E ⊆ interiorShrink Q ε := by
  intro x hx; refine ⟨hrQ (Metric.thickening_mono (by linarith) E hx), ?_⟩
  have hrρ_pos : 0 < r - ρ := by linarith
  have hle_inf : ENNReal.ofReal (r - ρ) ≤ Metric.infEDist x Qᶜ := by
    rw [Metric.le_infEDist]; intro z hz; by_contra hlt; push Not at hlt
    have hz_not : z ∉ Metric.thickening r E := fun hm ↦ hz (hrQ hm)
    rw [Metric.mem_thickening_iff_infEDist_lt, not_lt] at hz_not
    exact hz_not.not_gt (calc
      Metric.infEDist z E ≤ edist z x + Metric.infEDist x E := Metric.infEDist_le_edist_add_infEDist
      _ = edist x z + Metric.infEDist x E := by rw [edist_comm]
      _ < ENNReal.ofReal (r - ρ) + ENNReal.ofReal ρ :=
          ENNReal.add_lt_add hlt (Metric.mem_thickening_iff_infEDist_lt.mp hx)
      _ = ENNReal.ofReal r := by rw [← ENNReal.ofReal_add hrρ_pos.le hρ, sub_add_cancel])
  exact ((ENNReal.ofReal_lt_ofReal_iff hrρ_pos).mpr (by linarith)).trans_le hle_inf

theorem closed_infEDist_compl_ge_of_le_infEDist_shrink {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {Q : Set X} {ε : ℝ} {x v : X}
    (hx : x ∈ interiorShrink Q ε)
    (hv : ENNReal.ofReal ‖v‖ ≤ Metric.infEDist x (interiorShrink Q ε)ᶜ) :
    ENNReal.ofReal ε ≤ Metric.infEDist (x + v) Qᶜ := by
  by_contra hlt; push Not at hlt
  rcases eq_or_ne v 0 with rfl | hv0
  · simp only [add_zero] at hlt; exact (hx.2.le.trans_lt hlt).false
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hmem_s : ∀ s ∈ Ioo (0 : ℝ) 1, x + s • v ∈ interiorShrink Q ε := fun s hs ↦ by
      have hlt_s : ENNReal.ofReal ‖s • v‖ < Metric.infEDist x (interiorShrink Q ε)ᶜ := by
        rw [norm_smul, Real.norm_of_nonneg hs.1.le]
        exact ((ENNReal.ofReal_lt_ofReal_iff hv_pos).mpr
          (mul_lt_of_lt_one_left hv_pos hs.2)).trans_le hv
      by_contra hnot
      have hle := Metric.infEDist_le_edist_of_mem (x := x) (s := (interiorShrink Q ε)ᶜ) hnot
      rw [eDist_eq_eNorm_sub, show x - (x + s • v) = -(s • v) by abel, eNorm_neg,
        ← ofReal_norm] at hle
      exact hlt_s.not_ge hle
    have hc : Continuous (fun s : ℝ ↦ Metric.infEDist (x + s • v) Qᶜ) :=
      Metric.continuous_infEDist.comp (continuous_const.add (continuous_id.smul continuous_const))
    have htend : Tendsto (fun s : ℝ ↦ Metric.infEDist (x + s • v) Qᶜ) (𝓝[<] 1)
        (𝓝 (Metric.infEDist (x + v) Qᶜ)) := by
      simpa using (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact hlt.not_ge (ge_of_tendsto htend
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun s hs ↦ (hmem_s s hs).2.le))

end InteriorShrink

/-! ### 1D smooth mollifiers -/

section BumpMollifier

/-- Normalized 1D bump mollifier supported in `[-r, r]`. -/
noncomputable def bumpMollifier (r : ℝ) (hr : 0 < r) : ℝ → ℝ :=
  ({ rIn := r / 2, rOut := r, rIn_pos := half_pos hr, rIn_lt_rOut := half_lt_self hr } :
    ContDiffBump (0 : ℝ)).normed volume

/-- Unfolding identity for `bumpMollifier`. -/
theorem bumpMollifier_def (r : ℝ) (hr : 0 < r) :
    bumpMollifier r hr =
      ({ rIn := r / 2, rOut := r, rIn_pos := half_pos hr, rIn_lt_rOut := half_lt_self hr } :
        ContDiffBump (0 : ℝ)).normed volume :=
  rfl

lemma bumpMollifier_nonneg {r : ℝ} (hr : 0 < r) (t : ℝ) : 0 ≤ bumpMollifier r hr t :=
  ContDiffBump.nonneg_normed _ _

lemma bumpMollifier_integral {r : ℝ} (hr : 0 < r) : ∫ t, bumpMollifier r hr t = 1 :=
  ContDiffBump.integral_normed _

lemma bumpMollifier_integrable {r : ℝ} (hr : 0 < r) : Integrable (bumpMollifier r hr) :=
  ContDiffBump.integrable_normed _

lemma bumpMollifier_contDiff {r : ℝ} (hr : 0 < r) : ContDiff ℝ 2 (bumpMollifier r hr) :=
  ContDiffBump.contDiff_normed _

lemma bumpMollifier_deriv_hasCompactSupport {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (deriv (bumpMollifier r hr)) :=
  (ContDiffBump.hasCompactSupport_normed _).deriv

lemma bumpMollifier_tsupport {r : ℝ} (hr : 0 < r) :
    tsupport (bumpMollifier r hr) ⊆ Icc (-r) r := by
  rw [bumpMollifier, ContDiffBump.tsupport_normed_eq]
  intro t ht; rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at ht

lemma bumpMollifier_eq_zero_of_not_mem {r : ℝ} (hr : 0 < r) {t : ℝ}
    (ht : t ∉ Icc (-r) r) : bumpMollifier r hr t = 0 :=
  image_eq_zero_of_notMem_tsupport fun hm ↦ ht (bumpMollifier_tsupport hr hm)

lemma bumpMollifier_deriv_eq_zero_of_not_mem {r : ℝ} (hr : 0 < r) {t : ℝ}
    (ht : t ∉ Icc (-r) r) : deriv (bumpMollifier r hr) t = 0 :=
  image_eq_zero_of_notMem_tsupport fun hm ↦
    ht (tsupport_deriv_subset.trans (bumpMollifier_tsupport hr) hm)

lemma bumpMollifier_deriv_integrable {r : ℝ} (hr : 0 < r) :
    Integrable (deriv (bumpMollifier r hr)) :=
  ((bumpMollifier_contDiff hr).continuous_deriv (by norm_num)).integrable_of_hasCompactSupport
    (bumpMollifier_deriv_hasCompactSupport hr)

lemma bumpMollifier_integral_deriv_eq_zero {r : ℝ} (hr : 0 < r) :
    ∫ t, deriv (bumpMollifier r hr) t = 0 := by
  have hcomp : ∀ t ∉ Ioc (-(r + 1)) (r + 1), deriv (bumpMollifier r hr) t = 0 := fun t ht ↦
    bumpMollifier_deriv_eq_zero_of_not_mem hr fun hs ↦
      ht ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hd : ∀ t ∈ uIcc (-(r + 1)) (r + 1),
      HasDerivAt (bumpMollifier r hr) (deriv (bumpMollifier r hr) t) t := fun t _ ↦
    ((bumpMollifier_contDiff hr).differentiable (by norm_num)).differentiableAt.hasDerivAt
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcomp,
    ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (bumpMollifier_deriv_integrable hr).intervalIntegrable,
    bumpMollifier_eq_zero_of_not_mem hr (fun h ↦ by linarith [h.2]),
    bumpMollifier_eq_zero_of_not_mem hr (fun h ↦ by linarith [h.1]), sub_self]

lemma integral_abs_bumpMollifier_sub_sub_deriv_le {r : ℝ} (hr : 0 < r)
    {C : ℝ≥0} (hC : LipschitzWith C (deriv (bumpMollifier r hr))) (τ : ℝ) :
    ∫ s : ℝ, |bumpMollifier r hr (s + τ) - bumpMollifier r hr s -
        τ * deriv (bumpMollifier r hr) s| ≤ (2 * (r + |τ|)) * ((C : ℝ) * τ ^ 2) := by
  let φ := bumpMollifier r hr; let D : ℝ → ℝ := fun s ↦ φ (s + τ) - φ s - τ * deriv φ s
  have hD_pt : ∀ s : ℝ, |D s| ≤ (C : ℝ) * τ ^ 2 := fun s ↦ by
    let ψ : ℝ → ℝ := fun u ↦ φ (s + u) - φ s - u * deriv φ s
    have hψ_deriv : ∀ u : ℝ, HasDerivAt ψ (deriv φ (s + u) - deriv φ s) u := fun u ↦ by
      have hφ_diff : ∀ t : ℝ, DifferentiableAt ℝ φ t := fun t ↦
        ((bumpMollifier_contDiff hr).differentiable (by norm_num)).differentiableAt
      have h1 : HasDerivAt (fun w : ℝ ↦ φ (s + w)) (deriv φ (s + u)) u :=
        (((hφ_diff (s + u)).hasDerivAt.comp u ((hasDerivAt_id u).const_add s)).congr_deriv
          (mul_one _)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      exact (h1.sub_const (φ s)).sub (by simpa using (hasDerivAt_id u).mul_const (deriv φ s))
    have hbd : ∀ u ∈ Metric.closedBall (0 : ℝ) |τ|, ‖deriv φ (s + u) - deriv φ s‖ ≤ (C : ℝ) * |τ| :=
      fun u hu ↦ by
        have hl := hC.dist_le_mul (s + u) s; simp only [Real.dist_eq, add_sub_cancel_left] at hl
        rw [Real.norm_eq_abs]; exact hl.trans (mul_le_mul_of_nonneg_left
          (by simpa [Metric.mem_closedBall, Real.dist_eq] using hu) C.coe_nonneg)
    have hm := (convex_closedBall (0 : ℝ) |τ|).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ ↦ (hψ_deriv u).hasDerivWithinAt) hbd (Metric.mem_closedBall_self (abs_nonneg τ))
      (by rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs])
    simp only [ψ, add_zero, zero_mul, sub_self, sub_zero, Real.norm_eq_abs] at hm
    calc |D s| = |ψ τ| := rfl
      _ ≤ (C : ℝ) * |τ| * |τ| := hm
      _ = (C : ℝ) * τ ^ 2 := by rw [mul_assoc, abs_mul_abs_self, sq]
  let S : Set ℝ := Icc (-(r + |τ|)) (r + |τ|)
  have hD_off : ∀ s ∉ S, |D s| = 0 := fun s hs ↦ by
    have hs1 : s ∉ Icc (-r) r := fun hm ↦
      hs ⟨by linarith [hm.1, abs_nonneg τ], by linarith [hm.2, abs_nonneg τ]⟩
    have hs2 : s + τ ∉ Icc (-r) r := fun hm ↦
      hs ⟨by linarith [hm.1, le_abs_self τ], by linarith [hm.2, neg_abs_le τ]⟩
    simp [D, φ, bumpMollifier_eq_zero_of_not_mem hr hs2, bumpMollifier_eq_zero_of_not_mem hr hs1,
      bumpMollifier_deriv_eq_zero_of_not_mem hr hs1]
  have hD_int : Integrable (fun s ↦ |D s|) := (((bumpMollifier_integrable hr).comp_add_right τ).sub
    (bumpMollifier_integrable hr)).sub ((bumpMollifier_deriv_integrable hr).const_mul τ) |>.abs
  have hI_int : Integrable (S.indicator fun _ : ℝ ↦ (C : ℝ) * τ ^ 2) :=
    (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).integrable_indicator
      measurableSet_Icc
  calc ∫ s : ℝ, |D s| ≤ ∫ s : ℝ, S.indicator (fun _ : ℝ ↦ (C : ℝ) * τ ^ 2) s :=
        integral_mono hD_int hI_int fun s ↦ by by_cases hs : s ∈ S <;> simp [hs, hD_pt, hD_off]
    _ = (2 * (r + |τ|)) * ((C : ℝ) * τ ^ 2) := by
        rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
          Real.volume_real_Icc, max_eq_left (by linarith [hr, abs_nonneg τ])]; ring

end BumpMollifier

/-! ### Finite-dimensional mollified approximations and derivative estimates -/

section JohanisApprox

/-- `n`-coordinate mollified approximation `g_n` of `f` along directions `h`. -/
noncomputable def johanisApprox {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : X → Y) (h : ℕ → X) (φ : ℕ → ℝ → ℝ) (n : ℕ) (x : X) : Y :=
  ∫ t : Fin n → ℝ, (∏ i : Fin n, φ i (t i)) • f (x - ∑ i : Fin n, t i • h i)

/-- Unfolding identity for `johanisApprox`. -/
theorem johanisApprox_def {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : X → Y) (h : ℕ → X) (φ : ℕ → ℝ → ℝ) (n : ℕ) (x : X) :
    johanisApprox f h φ n x =
      ∫ t : Fin n → ℝ, (∏ i : Fin n, φ i (t i)) • f (x - ∑ i : Fin n, t i • h i) :=
  rfl

/-- Derivative approximation along `h i₀` for `johanisApprox f h φ n`. -/
noncomputable def johanisDerivApprox {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : X → Y) (h : ℕ → X) (φ : ℕ → ℝ → ℝ) (i₀ n : ℕ) (x : X) : Y :=
  ∫ t : Fin n → ℝ, (∏ j : Fin n, if j.1 = i₀ then deriv (φ i₀) (t j) else φ j (t j)) •
    f (x - ∑ j : Fin n, t j • h j)

/-- Unfolding identity for `johanisDerivApprox`. -/
theorem johanisDerivApprox_def {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : X → Y) (h : ℕ → X) (φ : ℕ → ℝ → ℝ) (i₀ n : ℕ) (x : X) :
    johanisDerivApprox f h φ i₀ n x =
      ∫ t : Fin n → ℝ, (∏ j : Fin n, if j.1 = i₀ then deriv (φ i₀) (t j) else φ j (t j)) •
        f (x - ∑ j : Fin n, t j • h j) :=
  rfl

private lemma sum_r_tail_le {ε : ℝ} (hε : 0 < ε) {K : ℝ≥0}
    {r : ℕ → ℝ} (hr : ∀ i, r i = ε / (2 * ((K : ℝ) + 1) * 2 ^ (i + 1))) (n k : ℕ) :
    ∑ m ∈ Finset.range k, r (n + m) ≤ ε / (2 * ((K : ℝ) + 1)) * (1 / 2 ^ n) := by
  have hgeom : ∑ m ∈ Finset.range k, (2 : ℝ)⁻¹ ^ (m + 1) = 1 - (2 : ℝ)⁻¹ ^ k := by
    induction k with | zero => simp | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ']; ring
  calc ∑ m ∈ Finset.range k, r (n + m)
      = (ε / (2 * ((K : ℝ) + 1))) * (1 / 2 ^ n) * ∑ m ∈ Finset.range k, (2 : ℝ)⁻¹ ^ (m + 1) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [hr (n + m), pow_succ, pow_add, pow_succ, inv_pow, one_div]; field_simp
    _ ≤ (ε / (2 * ((K : ℝ) + 1))) * (1 / 2 ^ n) * 1 := mul_le_mul_of_nonneg_left
        (by rw [hgeom]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) k]) (by positivity)
    _ = ε / (2 * ((K : ℝ) + 1)) * (1 / 2 ^ n) := mul_one _

private lemma norm_sum_smul_le_half_eps {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ε : ℝ} (hε : 0 < ε) {K : ℝ≥0} {h : ℕ → X} (hh_norm : ∀ i, ‖h i‖ ≤ 1)
    {r : ℕ → ℝ} (hr : ∀ i, r i = ε / (2 * ((K : ℝ) + 1) * 2 ^ (i + 1)))
    {n : ℕ} {t : Fin n → ℝ} (ht : ∀ i : Fin n, t i ∈ Icc (-(r i)) (r i)) :
    ‖∑ i : Fin n, t i • h i‖ ≤ ε / 2 := calc
  ‖∑ i : Fin n, t i • h i‖ ≤ ∑ i : Fin n, ‖t i • h i‖ := norm_sum_le _ _
  _ ≤ ∑ i : Fin n, r i := Finset.sum_le_sum fun i _ ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (abs_le.mpr (ht i)) (hh_norm i) (norm_nonneg _)
        (by rw [hr i]; positivity)).trans_eq (mul_one _)
  _ = ∑ m ∈ Finset.range n, r (0 + m) := by simpa [Nat.zero_add] using Fin.sum_univ_eq_sum_range r n
  _ ≤ ε / (2 * ((K : ℝ) + 1)) * (1 / 2 ^ 0) := sum_r_tail_le hε hr 0 n
  _ ≤ ε / 2 := by
      simp only [pow_zero, div_one, mul_one]
      exact (div_le_div_iff_of_pos_left hε (by positivity) two_pos).mpr (by linarith [K.coe_nonneg])

private lemma johanis_shift_mem_Q_of_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Q : Set X} {ε : ℝ} (hε : 0 < ε) {K : ℝ≥0} {h : ℕ → X} (hh_norm : ∀ i, ‖h i‖ ≤ 1)
    {r : ℕ → ℝ} (hr : ∀ i, r i = ε / (2 * ((K : ℝ) + 1) * 2 ^ (i + 1)))
    {x : X} (hx : ENNReal.ofReal ε ≤ Metric.infEDist x Qᶜ) {n : ℕ} {t : Fin n → ℝ}
    (ht : ∀ i : Fin n, t i ∈ Icc (-(r i)) (r i)) : x - ∑ i : Fin n, t i • h i ∈ Q := by
  have hnorm_sum : ‖-(∑ i : Fin n, t i • h i)‖ ≤ ε / 2 := by
    rw [norm_neg]; exact norm_sum_smul_le_half_eps hε hh_norm hr ht
  have hlt : ENNReal.ofReal (ε / 2) < Metric.infEDist x Qᶜ :=
    ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε)).trans_le hx
  rw [sub_eq_add_neg]; by_contra hnot
  have hle := Metric.infEDist_le_edist_of_mem (x := x) (s := Qᶜ) hnot
  rw [eDist_eq_eNorm_sub, show x - (x + -(∑ i : Fin n, t i • h i)) = ∑ i : Fin n, t i • h i by abel,
    ← ofReal_norm] at hle
  exact (hlt.trans_le (hle.trans (ENNReal.ofReal_le_ofReal (by rwa [norm_neg] at hnorm_sum)))).false

private lemma integrable_johanis_prod {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Q : Set X} {K : ℝ≥0} {f : X → Y} (hf : LipschitzOnWith K f Q)
    {ε : ℝ} (hε : 0 < ε) {h : ℕ → X} (hh_norm : ∀ i, ‖h i‖ ≤ 1)
    {r : ℕ → ℝ} (hr : ∀ i, r i = ε / (2 * ((K : ℝ) + 1) * 2 ^ (i + 1)))
    {x : X} (hx : ENNReal.ofReal ε ≤ Metric.infEDist x Qᶜ)
    (n m : ℕ) (hnm : n ≤ m) (κ : ℕ → ℝ → ℝ) (hκ_cont : ∀ i, Continuous (κ i))
    (hκ_zero : ∀ i s, s ∉ Icc (-(r i)) (r i) → κ i s = 0) :
    Integrable (fun t : Fin m → ℝ ↦
      (∏ j : Fin m, κ j.1 (t j)) • f (x - ∑ j : Fin n, t (Fin.castLE hnm j) • h j)) := by
  let S : Set (Fin m → ℝ) := Set.univ.pi fun i : Fin m ↦ Icc (-(r i)) (r i)
  let g : (Fin m → ℝ) → Y := fun t ↦
    (∏ j : Fin m, κ j.1 (t j)) • f (x - ∑ j : Fin n, t (Fin.castLE hnm j) • h j)
  have hg_zero : ∀ t ∉ S, g t = 0 := fun t ht ↦ by
    have ⟨j, hj⟩ : ∃ j : Fin m, t j ∉ Icc (-(r j)) (r j) := by
      simpa only [S, mem_univ_pi, not_forall] using ht
    dsimp only [g]; rw [Finset.prod_eq_zero (Finset.mem_univ j) (hκ_zero j.1 (t j) hj), zero_smul]
  have hg_cont : ContinuousOn g S :=
    (continuous_finsetProd Finset.univ fun j _ ↦
      (hκ_cont j.1).comp (continuous_apply j)).continuousOn.smul
      (hf.continuousOn.comp (continuous_const.sub (continuous_finsetSum Finset.univ fun j _ ↦
        (continuous_apply (Fin.castLE hnm j)).smul continuous_const)).continuousOn fun t ht ↦
          johanis_shift_mem_Q_of_le hε hh_norm hr hx fun j ↦ ht (Fin.castLE hnm j) (mem_univ _))
  change Integrable g
  rw [show g = S.indicator g from by
    ext t; by_cases ht : t ∈ S <;> [simp [ht]; simp [ht, hg_zero t ht]]]
  exact (hg_cont.integrableOn_compact
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)).integrable_indicator
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)

private lemma norm_integral_sub_prod_le {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {m : ℕ} {r : ℕ → ℝ} {κ : ℕ → ℝ → ℝ} {g₁ g₂ : (Fin m → ℝ) → Y} (c : ℝ) (hc : 0 ≤ c)
    (hg₁ : Integrable (fun t : Fin m → ℝ ↦ (∏ j : Fin m, κ j.1 (t j)) • g₁ t))
    (hg₂ : Integrable (fun t : Fin m → ℝ ↦ (∏ j : Fin m, κ j.1 (t j)) • g₂ t))
    (hκ_int : Integrable (fun t : Fin m → ℝ ↦ |∏ j : Fin m, κ j.1 (t j)|))
    (hκ_zero : ∀ i s, s ∉ Icc (-(r i)) (r i) → κ i s = 0)
    (hbd : ∀ t : Fin m → ℝ, (∀ j : Fin m, t j ∈ Icc (-(r j)) (r j)) → ‖g₁ t - g₂ t‖ ≤ c) :
    ‖(∫ t : Fin m → ℝ, (∏ j : Fin m, κ j.1 (t j)) • g₁ t) -
        (∫ t : Fin m → ℝ, (∏ j : Fin m, κ j.1 (t j)) • g₂ t)‖ ≤
      (∫ t : Fin m → ℝ, |∏ j : Fin m, κ j.1 (t j)|) * c := by
  rw [← integral_sub hg₁ hg₂]
  calc ‖∫ t : Fin m → ℝ, (∏ j : Fin m, κ j.1 (t j)) • g₁ t - (∏ j : Fin m, κ j.1 (t j)) • g₂ t‖
      ≤ ∫ t : Fin m → ℝ,
          ‖(∏ j : Fin m, κ j.1 (t j)) • g₁ t - (∏ j : Fin m, κ j.1 (t j)) • g₂ t‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t : Fin m → ℝ, |∏ j : Fin m, κ j.1 (t j)| * c := by
        refine integral_mono (hg₁.sub hg₂).norm (hκ_int.mul_const c) fun t ↦ ?_
        rw [← smul_sub]
        by_cases ht : ∀ j : Fin m, t j ∈ Icc (-(r j)) (r j)
        · rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hbd t ht) (abs_nonneg _)
        · push Not at ht; obtain ⟨j, hj⟩ := ht
          rw [Finset.prod_eq_zero (Finset.mem_univ j) (hκ_zero j.1 (t j) hj), zero_smul,
            norm_zero, abs_zero]; positivity
    _ = (∫ t : Fin m → ℝ, |∏ j : Fin m, κ j.1 (t j)|) * c := integral_mul_const _ _

private lemma integral_johanis_prod_eq_add {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r : ℕ → ℝ} (hr_pos : ∀ i, 0 < r i) (φ : ℕ → ℝ → ℝ)
    (hφ_eq : ∀ i, φ i = bumpMollifier (r i) (hr_pos i))
    (f : X → Y) (h : ℕ → X) (x : X) (κ : ℕ → ℝ → ℝ) (n : ℕ)
    (hκ : ∀ i ≥ n, κ i = φ i) (k : ℕ) :
    (∫ t : Fin n → ℝ, (∏ j : Fin n, κ j.1 (t j)) • f (x - ∑ j : Fin n, t j • h j)) =
      ∫ t : Fin (n + k) → ℝ, (∏ j : Fin (n + k), κ j.1 (t j)) •
        f (x - ∑ j : Fin n, t (Fin.castLE (Nat.le_add_right n k) j) • h j) := by
  induction k with
  | zero => simp only [Nat.add_zero, Fin.castLE_refl]
  | succ k ih =>
      rw [ih]
      let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + k + 1) ↦ ℝ)
        (Fin.last (n + k))).symm
      have hem : MeasurePreserving e (volume.prod volume) volume := by
        simpa [e, Measure.volume_eq_prod] using (volume_preserving_piFinSuccAbove
          (fun _ : Fin (n + k + 1) ↦ ℝ) (Fin.last (n + k))).symm
      let F : (Fin (n + k + 1) → ℝ) → Y := fun t ↦ (∏ j : Fin (n + k + 1), κ j.1 (t j)) •
        f (x - ∑ j : Fin n, t (Fin.castLE (Nat.le_add_right n (k + 1)) j) • h j)
      let g_u : (Fin (n + k) → ℝ) → Y := fun u ↦ (∏ j : Fin (n + k), κ j.1 (u j)) •
        f (x - ∑ j : Fin n, u (Fin.castLE (Nat.le_add_right n k) j) • h j)
      have hF_eq : ∀ p : ℝ × (Fin (n + k) → ℝ), F (e p) = φ (n + k) p.1 • g_u p.2 := by
        rintro ⟨s, u⟩
        have hlast : e (s, u) (Fin.last (n + k)) = s := by
          dsimp [e]; rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
            Fin.insertNth_apply_same]
        have hcast : ∀ j : Fin (n + k), e (s, u) j.castSucc = u j := fun j ↦ by
          dsimp [e]; rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
            ← Fin.succAbove_last, Fin.insertNth_apply_succAbove]
        have hprod : (∏ j : Fin (n + k + 1), κ j.1 (e (s, u) j)) =
            φ (n + k) s * ∏ j : Fin (n + k), κ j.1 (u j) := by
          rw [Fin.prod_univ_castSucc, hlast, Fin.val_last, hκ (n + k) (Nat.le_add_right n k),
            mul_comm]
          congr 1; exact Finset.prod_congr rfl fun j _ ↦ by rw [hcast j]; rfl
        have hsum : ∑ j : Fin n, e (s, u) (Fin.castLE (Nat.le_add_right n (k + 1)) j) • h j =
            ∑ j : Fin n, u (Fin.castLE (Nat.le_add_right n k) j) • h j :=
          Finset.sum_congr rfl fun j _ ↦ by rw [show Fin.castLE (Nat.le_add_right n (k + 1)) j =
            (Fin.castLE (Nat.le_add_right n k) j).castSucc from rfl, hcast]
        dsimp [F, g_u]; rw [hprod, hsum, smul_smul]
      have hsep : (∫ p : ℝ × (Fin (n + k) → ℝ), φ (n + k) p.1 • g_u p.2 ∂(volume.prod volume)) =
          (∫ s : ℝ, φ (n + k) s) • ∫ u : Fin (n + k) → ℝ, g_u u :=
        integral_prod_smul (f := fun s ↦ φ (n + k) s) (g := g_u)
      rw [show (∫ t : Fin (n + (k + 1)) → ℝ, (∏ j : Fin (n + (k + 1)), κ j.1 (t j)) •
          f (x - ∑ j : Fin n, t (Fin.castLE (Nat.le_add_right n (k + 1)) j) • h j)) =
          ∫ t : Fin (n + k + 1) → ℝ, F t from rfl, (hem.integral_comp' F).symm,
        integral_congr_ae (Eventually.of_forall hF_eq), hsep,
        show ∫ s : ℝ, φ (n + k) s = 1 from hφ_eq (n + k) ▸ bumpMollifier_integral (hr_pos (n + k)),
        one_smul]

private lemma integrable_and_integral_abs_prod_if {n i₀ : ℕ} (hi₀ : i₀ < n) {r : ℕ → ℝ}
    (hr_pos : ∀ i, 0 < r i) {φ : ℕ → ℝ → ℝ} (hφ_eq : ∀ i, φ i = bumpMollifier (r i) (hr_pos i))
    {ψ : ℝ → ℝ} (hψ_int : Integrable ψ) :
    Integrable (fun t : Fin n → ℝ ↦
      |∏ j : Fin n, if j.1 = i₀ then ψ (t j) else φ j.1 (t j)|) ∧
      ∫ t : Fin n → ℝ, |∏ j : Fin n, if j.1 = i₀ then ψ (t j) else φ j.1 (t j)| =
        ∫ s : ℝ, |ψ s| := by
  let fac : Fin n → ℝ → ℝ := fun j s ↦ |if j.1 = i₀ then ψ s else φ j.1 s|
  have hprod_eq : (fun t : Fin n → ℝ ↦
      |∏ j : Fin n, if j.1 = i₀ then ψ (t j) else φ j.1 (t j)|) =
      fun t ↦ ∏ j : Fin n, fac j (t j) := by ext t; simp [fac, Finset.abs_prod]
  refine ⟨hprod_eq ▸ Integrable.fintype_prod (f := fac) fun j ↦ by
    dsimp [fac]; split_ifs <;>
      [exact hψ_int.abs; exact (hφ_eq j.1 ▸ bumpMollifier_integrable (hr_pos j.1)).abs], ?_⟩
  rw [hprod_eq, integral_fintype_prod_volume_eq_prod fac]
  let j₀ : Fin n := ⟨i₀, hi₀⟩
  rw [Finset.prod_eq_single j₀]
  · simp [fac, j₀]
  · intro j _ hj; have hne : j.1 ≠ i₀ := fun heq ↦ hj (Fin.ext heq)
    simp only [fac, hne, ↓reduceIte]
    rw [integral_congr_ae (Eventually.of_forall fun s ↦ abs_of_nonneg
      (hφ_eq j.1 ▸ bumpMollifier_nonneg (hr_pos j.1) s))]
    exact hφ_eq j.1 ▸ bumpMollifier_integral (hr_pos j.1)
  · intro hm; exact (hm (Finset.mem_univ j₀)).elim

private lemma integrable_and_integral_abs_prod_φ {r : ℕ → ℝ} (hr_pos : ∀ i, 0 < r i)
    (φ : ℕ → ℝ → ℝ) (hφ_eq : ∀ i, φ i = bumpMollifier (r i) (hr_pos i)) (n : ℕ) :
    Integrable (fun t : Fin n → ℝ ↦ |∏ i : Fin n, φ i.1 (t i)|) ∧
      ∫ t : Fin n → ℝ, |∏ i : Fin n, φ i.1 (t i)| = 1 := by
  have hi : Integrable (fun t : Fin n → ℝ ↦ ∏ i : Fin n, φ i.1 (t i)) :=
    Integrable.fintype_prod (f := fun i : Fin n ↦ φ i.1) fun i ↦
      hφ_eq i.1 ▸ bumpMollifier_integrable (hr_pos i.1)
  refine ⟨hi.abs, ?_⟩
  have hpos : ∀ t : Fin n → ℝ, |∏ i : Fin n, φ i.1 (t i)| = ∏ i : Fin n, φ i.1 (t i) := fun t ↦
    abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ hφ_eq i.1 ▸ bumpMollifier_nonneg (hr_pos i.1) (t i))
  simp_rw [hpos]; rw [integral_fintype_prod_volume_eq_prod (fun i : Fin n ↦ φ i.1)]
  exact Finset.prod_eq_one fun i _ ↦ hφ_eq i.1 ▸ bumpMollifier_integral (hr_pos i.1)

lemma johanisApprox_lipschitz_of_le {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Q : Set X} {K : ℝ≥0} {f : X → Y} (hf : LipschitzOnWith K f Q)
    {ε : ℝ} (hε : 0 < ε) {h : ℕ → X} (hh_norm : ∀ i, ‖h i‖ ≤ 1)
    {r : ℕ → ℝ} (hr : ∀ i, r i = ε / (2 * ((K : ℝ) + 1) * 2 ^ (i + 1)))
    (hr_pos : ∀ i, 0 < r i) (φ : ℕ → ℝ → ℝ)
    (hφ_eq : ∀ i, φ i = bumpMollifier (r i) (hr_pos i))
    {x y : X} (hx : ENNReal.ofReal ε ≤ Metric.infEDist x Qᶜ)
    (hy : ENNReal.ofReal ε ≤ Metric.infEDist y Qᶜ) (n : ℕ) :
    ‖johanisApprox f h φ n x - johanisApprox f h φ n y‖ ≤ (K : ℝ) * ‖x - y‖ := by
  have hφ_c : ∀ i, Continuous (φ i) := fun i ↦
    (hφ_eq i ▸ bumpMollifier_contDiff (hr_pos i)).continuous
  have hφ_z : ∀ i s, s ∉ Icc (-(r i)) (r i) → φ i s = 0 := fun i s hs ↦
    hφ_eq i ▸ bumpMollifier_eq_zero_of_not_mem (hr_pos i) hs
  obtain ⟨habs_int, habs_eq⟩ := integrable_and_integral_abs_prod_φ hr_pos φ hφ_eq n
  have hle := norm_integral_sub_prod_le (r := r) (κ := φ) ((K : ℝ) * ‖x - y‖) (by positivity)
    (integrable_johanis_prod hf hε hh_norm hr hx n n le_rfl φ hφ_c hφ_z)
    (integrable_johanis_prod hf hε hh_norm hr hy n n le_rfl φ hφ_c hφ_z)
    habs_int hφ_z fun t ht ↦ by
      have hsub := hf.norm_sub_le (johanis_shift_mem_Q_of_le hε hh_norm hr hx ht)
        (johanis_shift_mem_Q_of_le hε hh_norm hr hy ht)
      rwa [show (x - ∑ i : Fin n, t i • h i) - (y - ∑ i : Fin n, t i • h i) = x - y by abel]
        at hsub
  simpa [johanisApprox, habs_eq] using hle

private lemma johanisApprox_tail_norm_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ε : ℝ} (hε : 0 < ε) {K : ℝ≥0} {h : ℕ → X} (hh_norm : ∀ i, ‖h i‖ ≤ 1)
    {r : ℕ → ℝ} (hr : ∀ i, r i = ε / (2 * ((K : ℝ) + 1) * 2 ^ (i + 1)))
    (hr_pos : ∀ i, 0 < r i) {x : X} {n k : ℕ} {t : Fin (n + k) → ℝ}
    (ht : ∀ j : Fin (n + k), t j ∈ Icc (-(r j)) (r j)) :
    ‖(x - ∑ j : Fin (n + k), t j • h j) -
        (x - ∑ j : Fin n, t (Fin.castLE (Nat.le_add_right n k) j) • h j)‖ ≤
      ε / (2 * ((K : ℝ) + 1)) * (1 / 2 ^ n) := by
  have htail_diff : (x - ∑ j : Fin (n + k), t j • h j) -
      (x - ∑ j : Fin n, t (Fin.castLE (Nat.le_add_right n k) j) • h j) =
      -(∑ j : Fin (n + k) with n ≤ j.1, t j • h j) := by
    have hsplit : (∑ j : Fin n, t (Fin.castLE (Nat.le_add_right n k) j) • h j) +
          ∑ j : Fin (n + k) with n ≤ j.1, t j • h j = ∑ j : Fin (n + k), t j • h j := by
      have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin (n + k) ↦ ¬ n ≤ j.1) (f := fun j : Fin (n + k) ↦ t j • h j)
      rw [Finset.filter_congr (fun j _ ↦ not_not)] at hpart; rw [← hpart]; congr 1
      exact Finset.sum_bij (fun j _ ↦ Fin.castLE (Nat.le_add_right n k) j)
        (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mpr j.isLt⟩)
        (fun a _ b _ hab ↦ by simpa [Fin.ext_iff] using hab)
        (fun j hj ↦ ⟨⟨j.1, not_le.mp (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, by ext; rfl⟩)
        (fun _ _ ↦ rfl)
    rw [← hsplit]; abel
  rw [htail_diff, norm_neg]
  calc ‖∑ j : Fin (n + k) with n ≤ j.1, t j • h j‖
      ≤ ∑ j : Fin (n + k) with n ≤ j.1, ‖t j • h j‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin (n + k) with n ≤ j.1, r j := Finset.sum_le_sum fun j _ ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul (abs_le.mpr (ht j)) (hh_norm j) (norm_nonneg _)
          (hr_pos j).le).trans_eq (mul_one _)
    _ = ∑ m ∈ Finset.range k, r (n + m) := Finset.sum_bij (fun j _ ↦ j.1 - n)
        (fun j hj ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega))
        (fun a ha b hb hab ↦ by
          have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; ext; omega)
        (fun m hm ↦ ⟨⟨n + m, by rw [Finset.mem_range] at hm; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, by simp⟩)
        (fun j hj ↦ by rw [Nat.add_sub_cancel' (Finset.mem_filter.mp hj).2])
    _ ≤ ε / (2 * ((K : ℝ) + 1)) * (1 / 2 ^ n) := sum_r_tail_le hε hr n k

lemma johanisApprox_cauchy_of_le {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Q : Set X} {K : ℝ≥0} {f : X → Y} (hf : LipschitzOnWith K f Q)
    {ε : ℝ} (hε : 0 < ε) {h : ℕ → X} (hh_norm : ∀ i, ‖h i‖ ≤ 1)
    {r : ℕ → ℝ} (hr : ∀ i, r i = ε / (2 * ((K : ℝ) + 1) * 2 ^ (i + 1)))
    (hr_pos : ∀ i, 0 < r i) (φ : ℕ → ℝ → ℝ)
    (hφ_eq : ∀ i, φ i = bumpMollifier (r i) (hr_pos i))
    {x : X} (hx : ENNReal.ofReal ε ≤ Metric.infEDist x Qᶜ) {m n : ℕ} (hnm : n ≤ m) :
    ‖johanisApprox f h φ m x - johanisApprox f h φ n x‖ ≤ ε / 2 / 2 ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  have hφ_c : ∀ i, Continuous (φ i) := fun i ↦
    (hφ_eq i ▸ bumpMollifier_contDiff (hr_pos i)).continuous
  have hφ_z : ∀ i s, s ∉ Icc (-(r i)) (r i) → φ i s = 0 := fun i s hs ↦
    hφ_eq i ▸ bumpMollifier_eq_zero_of_not_mem (hr_pos i) hs
  obtain ⟨habs_int, habs_eq⟩ := integrable_and_integral_abs_prod_φ hr_pos φ hφ_eq (n + k)
  rw [show johanisApprox f h φ n x =
      ∫ t : Fin (n + k) → ℝ, (∏ i : Fin (n + k), φ i (t i)) •
        f (x - ∑ i : Fin n, t (Fin.castLE (Nat.le_add_right n k) i) • h i) from by
      dsimp only [johanisApprox]
      exact integral_johanis_prod_eq_add hr_pos φ hφ_eq f h x φ n (fun _ _ ↦ rfl) k]
  have hle := norm_integral_sub_prod_le (r := r) (κ := φ) (ε / 2 / 2 ^ n) (by positivity)
    (integrable_johanis_prod hf hε hh_norm hr hx (n + k) (n + k) le_rfl φ hφ_c hφ_z)
    (integrable_johanis_prod hf hε hh_norm hr hx n (n + k) (Nat.le_add_right n k) φ hφ_c hφ_z)
    habs_int hφ_z fun t ht ↦ calc
      ‖f (x - ∑ j : Fin (n + k), t j • h j) -
          f (x - ∑ j : Fin n, t (Fin.castLE (Nat.le_add_right n k) j) • h j)‖
          ≤ (K : ℝ) * _ := hf.norm_sub_le (johanis_shift_mem_Q_of_le hε hh_norm hr hx ht)
            (johanis_shift_mem_Q_of_le hε hh_norm hr hx (n := n)
              (t := fun j ↦ t (Fin.castLE (Nat.le_add_right n k) j))
              fun j ↦ ht (Fin.castLE (Nat.le_add_right n k) j))
      _ ≤ ((K : ℝ) + 1) * (ε / (2 * ((K : ℝ) + 1)) * (1 / 2 ^ n)) :=
          (mul_le_mul_of_nonneg_left (johanisApprox_tail_norm_le hε hh_norm hr hr_pos ht)
            K.coe_nonneg).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      _ = ε / 2 / 2 ^ n := by field_simp
  simpa [johanisApprox, habs_eq] using hle

lemma johanisApprox_one_sub_le_of_le {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {Q : Set X} {K : ℝ≥0} {f : X → Y} (hf : LipschitzOnWith K f Q)
    {ε : ℝ} (hε : 0 < ε) {h : ℕ → X} (hh_norm : ∀ i, ‖h i‖ ≤ 1)
    {r : ℕ → ℝ} (hr : ∀ i, r i = ε / (2 * ((K : ℝ) + 1) * 2 ^ (i + 1)))
    (hr_pos : ∀ i, 0 < r i) (φ : ℕ → ℝ → ℝ)
    (hφ_eq : ∀ i, φ i = bumpMollifier (r i) (hr_pos i))
    {x : X} (hx : ENNReal.ofReal ε ≤ Metric.infEDist x Qᶜ) :
    ‖johanisApprox f h φ 1 x - f x‖ ≤ ε / 2 := by
  have hφ_c : ∀ i, Continuous (φ i) := fun i ↦
    (hφ_eq i ▸ bumpMollifier_contDiff (hr_pos i)).continuous
  have hφ_z : ∀ i s, s ∉ Icc (-(r i)) (r i) → φ i s = 0 := fun i s hs ↦
    hφ_eq i ▸ bumpMollifier_eq_zero_of_not_mem (hr_pos i) hs
  obtain ⟨habs_int, habs_eq⟩ := integrable_and_integral_abs_prod_φ hr_pos φ hφ_eq 1
  have h2 : Integrable (fun t : Fin 1 → ℝ ↦ (∏ i : Fin 1, φ i (t i)) • f x) :=
    (Integrable.fintype_prod (f := fun i : Fin 1 ↦ φ i.1) fun i ↦
      hφ_eq i.1 ▸ bumpMollifier_integrable (hr_pos i.1)).smul_const (f x)
  have hfx_eq : f x = ∫ t : Fin 1 → ℝ, (∏ i : Fin 1, φ i (t i)) • f x := by
    rw [integral_smul_const, integral_fintype_prod_volume_eq_prod (fun i : Fin 1 ↦ φ i.1),
      Finset.prod_eq_one (fun i _ ↦ hφ_eq i.1 ▸ bumpMollifier_integral (hr_pos i.1)), one_smul]
  rw [hfx_eq]
  have hle := norm_integral_sub_prod_le (r := r) (κ := φ) (ε / 2) (by positivity)
    (integrable_johanis_prod hf hε hh_norm hr hx 1 1 le_rfl φ hφ_c hφ_z) h2 habs_int hφ_z
    fun t ht ↦ by
      have hxQ : x ∈ Q := by
        by_contra hnot; rw [Metric.infEDist_zero_of_mem hnot] at hx
        exact (ENNReal.ofReal_pos.mpr hε).not_ge hx
      have h0 : ‖(x - ∑ i : Fin 1, t i • h i) - x‖ ≤ r 0 := by
        rw [show (x - ∑ i : Fin 1, t i • h i) - x = -(t 0 • h 0) by simp, norm_neg,
          norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul (abs_le.mpr (ht 0)) (hh_norm 0) (norm_nonneg _)
          (hr_pos 0).le).trans_eq (mul_one _)
      have hK_bd : (K : ℝ) * ‖(x - ∑ i : Fin 1, t i • h i) - x‖ ≤ ε / 2 := calc
        (K : ℝ) * ‖(x - ∑ i : Fin 1, t i • h i) - x‖ ≤ (K : ℝ) * r 0 :=
          mul_le_mul_of_nonneg_left h0 K.coe_nonneg
        _ ≤ ((K : ℝ) + 1) * (ε / (2 * ((K : ℝ) + 1) * 2 ^ 1)) := by
          rw [hr 0]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ε / 4 := by
          have hpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
          simp only [pow_one]; field_simp [hpos.ne']; norm_num
        _ ≤ ε / 2 := by linarith
      exact (hf.norm_sub_le (johanis_shift_mem_Q_of_le hε hh_norm hr hx ht) hxQ).trans hK_bd
  dsimp only [johanisApprox]
  rw [habs_eq, one_mul] at hle; simpa only [Fin.castLE_refl] using hle

lemma johanisDerivApprox_cauchy_and_lip {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Q : Set X} {K : ℝ≥0} {f : X → Y} (hf : LipschitzOnWith K f Q)
    {ε : ℝ} (hε : 0 < ε) {h : ℕ → X} (hh_norm : ∀ i, ‖h i‖ ≤ 1)
    {r : ℕ → ℝ} (hr : ∀ i, r i = ε / (2 * ((K : ℝ) + 1) * 2 ^ (i + 1)))
    (hr_pos : ∀ i, 0 < r i) (φ : ℕ → ℝ → ℝ)
    (hφ_eq : ∀ i, φ i = bumpMollifier (r i) (hr_pos i)) (i₀ : ℕ) :
    (∀ x ∈ interiorShrink Q ε, ∀ m n, i₀ < n → n ≤ m →
      ‖johanisDerivApprox f h φ i₀ m x - johanisDerivApprox f h φ i₀ n x‖ ≤
        (∫ s, |deriv (φ i₀) s|) * ε / 2 / 2 ^ n) ∧
    (∀ x y, x ∈ interiorShrink Q ε → y ∈ interiorShrink Q ε → ∀ n > i₀,
      ‖johanisDerivApprox f h φ i₀ n x - johanisDerivApprox f h φ i₀ n y‖ ≤
        (K : ℝ) * (∫ s, |deriv (φ i₀) s|) * ‖x - y‖) := by
  let κ : ℕ → ℝ → ℝ := fun i s ↦ if i = i₀ then deriv (φ i₀) s else φ i s
  have hκ_c : ∀ i, Continuous (κ i) := fun i ↦ by
    dsimp [κ]; split_ifs
    · exact (hφ_eq i₀ ▸ bumpMollifier_contDiff (hr_pos i₀)).continuous_deriv (by norm_num)
    · exact (hφ_eq i ▸ bumpMollifier_contDiff (hr_pos i)).continuous
  have hκ_z : ∀ i s, s ∉ Icc (-(r i)) (r i) → κ i s = 0 := fun i s hs ↦ by
    dsimp [κ]; split_ifs with h1
    · subst h1; exact hφ_eq i ▸ bumpMollifier_deriv_eq_zero_of_not_mem (hr_pos i) hs
    · exact hφ_eq i ▸ bumpMollifier_eq_zero_of_not_mem (hr_pos i) hs
  refine ⟨fun x hx m n hi₀ hnm ↦ ?_, fun x y hx hy n hi₀ ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    obtain ⟨hKabs_int, hKabs_eq⟩ := integrable_and_integral_abs_prod_if
      (by omega : i₀ < n + k) hr_pos hφ_eq (hφ_eq i₀ ▸ bumpMollifier_deriv_integrable (hr_pos i₀))
    rw [show johanisDerivApprox f h φ i₀ n x =
        ∫ t : Fin (n + k) → ℝ, (∏ j : Fin (n + k), κ j.1 (t j)) •
          f (x - ∑ j : Fin n, t (Fin.castLE (Nat.le_add_right n k) j) • h j) from by
        dsimp only [johanisDerivApprox]
        exact integral_johanis_prod_eq_add hr_pos φ hφ_eq f h x κ n
          (fun i hi ↦ by dsimp [κ]; split_ifs with heq <;> [omega; rfl]) k]
    have hle := norm_integral_sub_prod_le (r := r) (κ := κ) (ε / 2 / 2 ^ n) (by positivity)
      (integrable_johanis_prod hf hε hh_norm hr hx.2.le (n + k) (n + k) le_rfl κ hκ_c hκ_z)
      (integrable_johanis_prod hf hε hh_norm hr hx.2.le n (n + k) (Nat.le_add_right n k) κ hκ_c
        hκ_z)
      hKabs_int hκ_z fun t ht ↦ calc
        ‖f (x - ∑ j : Fin (n + k), t j • h j) -
            f (x - ∑ j : Fin n, t (Fin.castLE (Nat.le_add_right n k) j) • h j)‖
            ≤ (K : ℝ) * _ := hf.norm_sub_le (johanis_shift_mem_Q_of_le hε hh_norm hr hx.2.le ht)
              (johanis_shift_mem_Q_of_le hε hh_norm hr hx.2.le (n := n)
                (t := fun j ↦ t (Fin.castLE (Nat.le_add_right n k) j))
                fun j ↦ ht (Fin.castLE (Nat.le_add_right n k) j))
        _ ≤ ((K : ℝ) + 1) * (ε / (2 * ((K : ℝ) + 1)) * (1 / 2 ^ n)) :=
            (mul_le_mul_of_nonneg_left (johanisApprox_tail_norm_le hε hh_norm hr hr_pos ht)
              K.coe_nonneg).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
        _ = ε / 2 / 2 ^ n := by field_simp
    dsimp [johanisDerivApprox, κ] at hle ⊢; rw [hKabs_eq] at hle; exact hle.trans_eq (by ring)
  · obtain ⟨hKabs_int, hKabs_eq⟩ := integrable_and_integral_abs_prod_if
      hi₀ hr_pos hφ_eq (hφ_eq i₀ ▸ bumpMollifier_deriv_integrable (hr_pos i₀))
    have hle := norm_integral_sub_prod_le (r := r) (κ := κ) ((K : ℝ) * ‖x - y‖) (by positivity)
      (integrable_johanis_prod hf hε hh_norm hr hx.2.le n n le_rfl κ hκ_c hκ_z)
      (integrable_johanis_prod hf hε hh_norm hr hy.2.le n n le_rfl κ hκ_c hκ_z)
      hKabs_int hκ_z fun t ht ↦ by
        have hsub := hf.norm_sub_le (johanis_shift_mem_Q_of_le hε hh_norm hr hx.2.le ht)
          (johanis_shift_mem_Q_of_le hε hh_norm hr hy.2.le ht)
        rwa [show (x - ∑ j : Fin n, t j • h j) - (y - ∑ j : Fin n, t j • h j) = x - y by abel]
          at hsub
    dsimp [johanisDerivApprox, κ] at hle ⊢
    rw [hKabs_eq] at hle
    exact hle.trans_eq (by ring)

lemma johanisApprox_rem_bound {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {Q : Set X} {K : ℝ≥0} {f : X → Y} (hf : LipschitzOnWith K f Q)
    {ε : ℝ} (hε : 0 < ε) {h : ℕ → X} (hh_norm : ∀ i, ‖h i‖ ≤ 1)
    {r : ℕ → ℝ} (hr : ∀ i, r i = ε / (2 * ((K : ℝ) + 1) * 2 ^ (i + 1)))
    (hr_pos : ∀ i, 0 < r i) (φ : ℕ → ℝ → ℝ)
    (hφ_eq : ∀ i, φ i = bumpMollifier (r i) (hr_pos i)) (i₀ : ℕ)
    {x : X} (hx : x ∈ interiorShrink Q ε) {n : ℕ} (hi₀ : i₀ < n) {τ : ℝ}
    (hτ : ENNReal.ofReal |τ| ≤ Metric.infEDist x (interiorShrink Q ε)ᶜ) :
    ‖johanisApprox f h φ n (x + τ • h i₀) - johanisApprox f h φ n x -
        τ • johanisDerivApprox f h φ i₀ n x‖ ≤
      (∫ s : ℝ, |φ i₀ (s + τ) - φ i₀ s - τ * deriv (φ i₀) s|) * ((K : ℝ) * (|τ| + ε / 2)) := by
  let κ : ℕ → ℝ → ℝ := fun i s ↦ if i = i₀ then deriv (φ i₀) s else φ i s
  have hκ_c : ∀ i, Continuous (κ i) := fun i ↦ by
    dsimp [κ]; split_ifs
    · exact (hφ_eq i₀ ▸ bumpMollifier_contDiff (hr_pos i₀)).continuous_deriv (by norm_num)
    · exact (hφ_eq i ▸ bumpMollifier_contDiff (hr_pos i)).continuous
  have hκ_z : ∀ i s, s ∉ Icc (-(r i)) (r i) → κ i s = 0 := fun i s hs ↦ by
    dsimp [κ]; split_ifs with h1
    · subst h1; exact hφ_eq i ▸ bumpMollifier_deriv_eq_zero_of_not_mem (hr_pos i) hs
    · exact hφ_eq i ▸ bumpMollifier_eq_zero_of_not_mem (hr_pos i) hs
  have hφ_c : ∀ i, Continuous (φ i) := fun i ↦
    (hφ_eq i ▸ bumpMollifier_contDiff (hr_pos i)).continuous
  have hφ_z : ∀ i s, s ∉ Icc (-(r i)) (r i) → φ i s = 0 := fun i s hs ↦
    hφ_eq i ▸ bumpMollifier_eq_zero_of_not_mem (hr_pos i) hs
  let j₀ : Fin n := ⟨i₀, hi₀⟩
  let D : ℝ → ℝ := fun s ↦ φ i₀ (s + τ) - φ i₀ s - τ * deriv (φ i₀) s
  let G : (Fin n → ℝ) → ℝ := fun t ↦ ∏ j : Fin n, if j.1 = i₀ then D (t j) else φ j.1 (t j)
  have hD_int : Integrable D :=
    (((hφ_eq i₀ ▸ bumpMollifier_integrable (hr_pos i₀)).comp_add_right τ).sub
      (hφ_eq i₀ ▸ bumpMollifier_integrable (hr_pos i₀))).sub
      ((hφ_eq i₀ ▸ bumpMollifier_deriv_integrable (hr_pos i₀)).const_mul τ)
  have hD_zero : ∫ s, D s = 0 := by
    have h1 := (hφ_eq i₀ ▸ bumpMollifier_integrable (hr_pos i₀)).comp_add_right τ
    have h2 := hφ_eq i₀ ▸ bumpMollifier_integrable (hr_pos i₀)
    have h3 := hφ_eq i₀ ▸ bumpMollifier_deriv_integrable (hr_pos i₀)
    have h12 : (∫ s : ℝ, φ i₀ (s + τ) - φ i₀ s) = 0 := by
      rw [integral_sub h1 h2, integral_add_right_eq_self (φ i₀) τ, sub_self]
    have hD_int_eq : ∫ s : ℝ, D s =
        (∫ s : ℝ, φ i₀ (s + τ) - φ i₀ s) - ∫ s : ℝ, τ * deriv (φ i₀) s :=
      integral_sub (f := fun s ↦ φ i₀ (s + τ) - φ i₀ s) (g := fun s ↦ τ * deriv (φ i₀) s)
        (h1.sub h2) (h3.const_mul τ)
    rw [hD_int_eq, h12, zero_sub, integral_const_mul,
      show ∫ s, deriv (φ i₀) s = 0 from hφ_eq i₀ ▸ bumpMollifier_integral_deriv_eq_zero (hr_pos i₀),
      mul_zero, neg_zero]
  have hxt_inf : ENNReal.ofReal ε ≤ Metric.infEDist (x + τ • h i₀) Qᶜ :=
    closed_infEDist_compl_ge_of_le_infEDist_shrink hx (by
      rw [norm_smul, Real.norm_eq_abs]
      exact (ENNReal.ofReal_le_ofReal
        (mul_le_of_le_one_right (abs_nonneg _) (hh_norm i₀))).trans hτ)
  have hshift_pt : ∀ t : Fin n → ℝ,
      (∏ j : Fin n, φ j.1 ((t + (Pi.single j₀ τ : Fin n → ℝ)) j)) •
        f ((x + τ • h i₀) - ∑ j : Fin n, (t + (Pi.single j₀ τ : Fin n → ℝ)) j • h j) =
      (∏ j : Fin n, if j.1 = i₀ then φ i₀ (t j + τ) else φ j.1 (t j)) •
        f (x - ∑ j : Fin n, t j • h j) := fun t ↦ by
    have hprod : (∏ j : Fin n, φ j.1 ((t + (Pi.single j₀ τ : Fin n → ℝ)) j)) =
        ∏ j : Fin n, if j.1 = i₀ then φ i₀ (t j + τ) else φ j.1 (t j) :=
      Finset.prod_congr rfl fun j _ ↦ by
        by_cases hji : j = j₀
        · subst hji; simp [j₀]
        · have hne : j.1 ≠ i₀ := fun heq ↦ hji (Fin.ext heq); simp [hne, hji]
    have hterm : ∑ j : Fin n, (t + (Pi.single j₀ τ : Fin n → ℝ)) j • h j =
        (∑ j : Fin n, t j • h j) + τ • h i₀ := by
      have hadd : ∀ j : Fin n, (t + (Pi.single j₀ τ : Fin n → ℝ)) j • h j =
          t j • h j + ((Pi.single j₀ τ : Fin n → ℝ) j) • h j := fun j ↦ add_smul _ _ _
      simp_rw [hadd, Finset.sum_add_distrib]
      congr 1; rw [Finset.sum_eq_single j₀]
      · simp [j₀]
      · intro j _ hj; simp [hj]
      · intro hm; exact (hm (Finset.mem_univ j₀)).elim
    rw [hprod, show (x + τ • h i₀) - ∑ j : Fin n, (t + (Pi.single j₀ τ : Fin n → ℝ)) j • h j =
      x - ∑ j : Fin n, t j • h j by rw [hterm]; abel]
  have : Measure.IsAddHaarMeasure (volume : Measure (Fin n → ℝ)) :=
    isAddHaarMeasure_volume_pi (Fin n)
  let f1 : (Fin n → ℝ) → Y := fun t ↦
    (∏ j : Fin n, if j.1 = i₀ then φ i₀ (t j + τ) else φ j.1 (t j)) •
      f (x - ∑ j : Fin n, t j • h j)
  let f2 : (Fin n → ℝ) → Y := fun t ↦ (∏ j : Fin n, φ j.1 (t j)) • f (x - ∑ j : Fin n, t j • h j)
  let f3 : (Fin n → ℝ) → Y := fun t ↦
    τ • ((∏ j : Fin n, κ j.1 (t j)) • f (x - ∑ j : Fin n, t j • h j))
  have hint1 : Integrable f1 :=
    ((integrable_johanis_prod hf hε hh_norm hr hxt_inf n n le_rfl φ hφ_c hφ_z).comp_add_right
      (Pi.single j₀ τ)).congr (Eventually.of_forall hshift_pt)
  have hint2 : Integrable f2 := by
    simpa only [Fin.castLE_refl] using
      integrable_johanis_prod hf hε hh_norm hr hx.2.le n n le_rfl φ hφ_c hφ_z
  have hint3 : Integrable f3 := by
    change Integrable (τ • fun t : Fin n → ℝ ↦
      (∏ j : Fin n, κ j.1 (t j)) • f (x - ∑ j : Fin n, t j • h j))
    simpa only [Fin.castLE_refl] using
      (integrable_johanis_prod hf hε hh_norm hr hx.2.le n n le_rfl κ hκ_c hκ_z).smul τ
  have hshift_formula : johanisApprox f h φ n (x + τ • h i₀) = ∫ t : Fin n → ℝ, f1 t := by
    dsimp only [johanisApprox, f1]
    rw [← integral_add_right_eq_self (fun t : Fin n → ℝ ↦
      (∏ j : Fin n, φ j.1 (t j)) • f ((x + τ • h i₀) - ∑ j : Fin n, t j • h j)) (Pi.single j₀ τ)]
    exact integral_congr_ae (Eventually.of_forall hshift_pt)
  have hG_eq : ∀ t : Fin n → ℝ, G t =
      (∏ j : Fin n, if j.1 = i₀ then φ i₀ (t j + τ) else φ j.1 (t j)) -
        (∏ j : Fin n, φ j.1 (t j)) - τ * (∏ j : Fin n, κ j.1 (t j)) := fun t ↦ by
    have hsplit : ∀ ψ : ℝ → ℝ, (∏ j : Fin n, if j.1 = i₀ then ψ (t j) else φ j.1 (t j)) =
        ψ (t j₀) * ∏ j ∈ Finset.univ.erase j₀, φ j.1 (t j) := fun ψ ↦ by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]; simp only [j₀, ↓reduceIte]
      congr 1; exact Finset.prod_congr rfl fun j hj ↦ by
        simp [show j.1 ≠ i₀ from fun heq ↦ (Finset.mem_erase.mp hj).1 (Fin.ext heq)]
    have hP0 : (∏ j : Fin n, φ j.1 (t j)) =
        φ i₀ (t j₀) * ∏ j ∈ Finset.univ.erase j₀, φ j.1 (t j) :=
      (Finset.mul_prod_erase Finset.univ (fun j ↦ φ j.1 (t j)) (Finset.mem_univ j₀)).symm
    dsimp only [G]; rw [hsplit D, hsplit (fun s ↦ φ i₀ (s + τ)), hP0, hsplit (deriv (φ i₀))]
    dsimp [D]; ring
  have hG_diff_int : Integrable (fun t : Fin n → ℝ ↦ G t • f (x - ∑ j : Fin n, t j • h j)) :=
    ((hint1.sub hint2).sub hint3).congr (Eventually.of_forall fun t ↦ by
      dsimp [f1, f2, f3]; rw [hG_eq t, sub_smul, sub_smul, mul_smul])
  have hG_fx_int : Integrable (fun t : Fin n → ℝ ↦ G t • f x) :=
    (Integrable.fintype_prod (f := fun j : Fin n ↦ fun s ↦ if j.1 = i₀ then D s else φ j.1 s)
      fun j ↦ by
        split_ifs <;> [exact hD_int; exact hφ_eq j.1 ▸ bumpMollifier_integrable (hr_pos j.1)]
      ).smul_const (f x)
  have hG_fx_zero : ∫ t : Fin n → ℝ, G t • f x = 0 := by
    rw [integral_smul_const, show ∫ t : Fin n → ℝ, G t =
        ∏ j : Fin n, ∫ s : ℝ, (if j.1 = i₀ then D s else φ j.1 s) from
      integral_fintype_prod_volume_eq_prod
        (fun j : Fin n ↦ fun s : ℝ ↦ if j.1 = i₀ then D s else φ j.1 s)]
    rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (by simpa [j₀] using hD_zero), zero_smul]
  have hrew : johanisApprox f h φ n (x + τ • h i₀) - johanisApprox f h φ n x -
      τ • johanisDerivApprox f h φ i₀ n x =
      ∫ t : Fin n → ℝ, G t • (f (x - ∑ j : Fin n, t j • h j) - f x) := by
    have hsub3 : (∫ t : Fin n → ℝ, (f1 t - f2 t)) - ∫ t : Fin n → ℝ, f3 t =
        ∫ t : Fin n → ℝ, (f1 t - f2 t - f3 t) := (integral_sub (hint1.sub hint2) hint3).symm
    have hsub4 : (∫ t : Fin n → ℝ, (f1 t - f2 t - f3 t)) - ∫ t : Fin n → ℝ, G t • f x =
        ∫ t : Fin n → ℝ, ((f1 t - f2 t - f3 t) - G t • f x) :=
      (integral_sub ((hint1.sub hint2).sub hint3) hG_fx_int).symm
    rw [hshift_formula, show johanisApprox f h φ n x = ∫ t : Fin n → ℝ, f2 t by
        dsimp only [johanisApprox, f2],
      show τ • johanisDerivApprox f h φ i₀ n x = ∫ t : Fin n → ℝ, f3 t by
        dsimp only [johanisDerivApprox, f3]; rw [integral_smul],
      ← integral_sub hint1 hint2, hsub3,
      ← sub_zero (∫ t : Fin n → ℝ, (f1 t - f2 t - f3 t)), ← hG_fx_zero, hsub4]
    exact integral_congr_ae (Eventually.of_forall fun t ↦ by
      simp only [f1, f2, f3, hG_eq, sub_smul, mul_smul, smul_sub])
  rw [hrew]
  obtain ⟨hGabs_int, hGabs_integral⟩ := integrable_and_integral_abs_prod_if hi₀ hr_pos hφ_eq hD_int
  have hdiff_int : Integrable (fun t : Fin n → ℝ ↦ G t • (f (x - ∑ j : Fin n, t j • h j) - f x)) :=
    (hG_diff_int.sub hG_fx_int).congr (Eventually.of_forall fun t ↦ by dsimp; rw [smul_sub])
  calc ‖∫ t : Fin n → ℝ, G t • (f (x - ∑ j : Fin n, t j • h j) - f x)‖
      ≤ ∫ t : Fin n → ℝ, ‖G t • (f (x - ∑ j : Fin n, t j • h j) - f x)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t : Fin n → ℝ, |G t| * ((K : ℝ) * (|τ| + ε / 2)) := by
        refine integral_mono hdiff_int.norm (hGabs_int.mul_const _) fun t ↦ ?_
        by_cases ht_other : ∀ j : Fin n, j ≠ j₀ → t j ∈ Icc (-(r j)) (r j)
        · by_cases hD0 : D (t j₀) = 0
          · simp [show G t = 0 from Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [j₀, hD0])]
          · have hcase : t j₀ ∈ Icc (-(r i₀)) (r i₀) ∨ t j₀ + τ ∈ Icc (-(r i₀)) (r i₀) := by
              by_contra hn; push Not at hn; apply hD0; dsimp only [D]
              rw [hφ_eq i₀, bumpMollifier_eq_zero_of_not_mem (hr_pos i₀) hn.2,
                bumpMollifier_eq_zero_of_not_mem (hr_pos i₀) hn.1,
                bumpMollifier_deriv_eq_zero_of_not_mem (hr_pos i₀) hn.1]; ring
            have hmemQ_and_dist : x - ∑ j : Fin n, t j • h j ∈ Q ∧
                ‖(x - ∑ j : Fin n, t j • h j) - x‖ ≤ |τ| + ε / 2 := by
              rcases hcase with ht0 | htτ
              · have ht_all : ∀ j : Fin n, t j ∈ Icc (-(r j)) (r j) := fun j ↦ by
                  by_cases hjj : j = j₀ <;> [subst hjj; exact ht_other j hjj]
                  simpa [j₀] using ht0
                refine ⟨johanis_shift_mem_Q_of_le hε hh_norm hr hx.2.le ht_all, ?_⟩
                rw [show (x - ∑ j : Fin n, t j • h j) - x = -(∑ j : Fin n, t j • h j) by abel,
                  norm_neg]
                exact (norm_sum_smul_le_half_eps hε hh_norm hr ht_all).trans
                  (by linarith [abs_nonneg τ])
              · let t' : Fin n → ℝ := Function.update t j₀ (t j₀ + τ)
                have ht' : ∀ j : Fin n, t' j ∈ Icc (-(r j)) (r j) := fun j ↦ by
                  by_cases hjj : j = j₀ <;> [subst hjj; simp [t', hjj, ht_other j hjj]]
                  simpa [t', j₀] using htτ
                have hsum_eq : ∑ j : Fin n, t' j • h j = (∑ j : Fin n, t j • h j) + τ • h i₀ := by
                  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ t' j • h j) (Finset.mem_univ j₀),
                    ← Finset.add_sum_erase Finset.univ (fun j ↦ t j • h j) (Finset.mem_univ j₀)]
                  have hrest : ∑ j ∈ Finset.univ.erase j₀, t' j • h j =
                      ∑ j ∈ Finset.univ.erase j₀, t j • h j :=
                    Finset.sum_congr rfl fun j hj ↦ by simp [t', (Finset.mem_erase.mp hj).1]
                  rw [hrest]; simp [t', j₀, add_smul]; abel
                refine ⟨?_, ?_⟩
                · have hmem' := johanis_shift_mem_Q_of_le hε hh_norm hr hxt_inf ht'
                  rwa [show (x + τ • h i₀) - ∑ j : Fin n, t' j • h j =
                    x - ∑ j : Fin n, t j • h j by rw [hsum_eq]; abel] at hmem'
                · rw [show (x - ∑ j : Fin n, t j • h j) - x =
                    τ • h i₀ - ∑ j : Fin n, t' j • h j by rw [hsum_eq]; abel]
                  have h2 : ‖τ • h i₀‖ ≤ |τ| := by
                    rw [norm_smul, Real.norm_eq_abs]
                    exact mul_le_of_le_one_right (abs_nonneg _) (hh_norm i₀)
                  linarith [norm_sub_le (τ • h i₀) (∑ j : Fin n, t' j • h j),
                    norm_sum_smul_le_half_eps hε hh_norm hr ht']
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left ((hf.norm_sub_le hmemQ_and_dist.1 hx.1).trans
              (mul_le_mul_of_nonneg_left hmemQ_and_dist.2 K.coe_nonneg)) (abs_nonneg _)
        · push Not at ht_other; obtain ⟨j, hj_ne, hj⟩ := ht_other
          have hne : j.1 ≠ i₀ := fun heq ↦ hj_ne (Fin.ext heq)
          simp [show G t = 0 from Finset.prod_eq_zero (Finset.mem_univ j)
            (by simp [hne, hφ_z j.1 (t j) hj])]
    _ = (∫ s : ℝ, |D s|) * ((K : ℝ) * (|τ| + ε / 2)) := by rw [integral_mul_const, hGabs_integral]

end JohanisApprox

end Papers.arxiv_2504_04117
