module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Seyyed Sadegh Kazemipoor and Hadiseh Ebrahimi,
"A Laplacian System With Sign-Changing Weight Function", arXiv:2511.21447 (v1),
https://arxiv.org/abs/2511.21447. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.WeakSolution

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.NormPow
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Nemytskii Calculus, Weighted Power Integrals, and Nehari Multiplier Theory

This module develops the `C¹` Fréchet calculus and Vitali–Krasnoselskii `Lᵖ` continuity theory for
`p`-Laplace gradient functionals on `W^{1,p}_0(Ω)` and sign-changing weighted single-power and
coupled product `(r, s)`-power integral functionals on `Lᵖ(ν)`, together with the abstract Nehari
multiplier theorem and quantitative Ekeland ray-projection Palais–Smale estimate on real normed
spaces.

## Main declarations

* **Scalar power-flux identity and Krasnoselskii `Lᵖ` continuity**:
  `Papers.arxiv_2511_21447.pLaplaceVec_real_eq`,
  `Papers.arxiv_2511_21447.pLaplaceVec_real_mul_self`,
  `Papers.arxiv_2511_21447.memLp_pLaplaceVec`,
  `Papers.arxiv_2511_21447.norm_toLp_pLaplaceVec`,
  `Papers.arxiv_2511_21447.continuous_toLp_pLaplaceVec`.
* **`C¹` Fréchet calculus on `W^{1,p}_0(Ω)`**:
  `Papers.arxiv_2511_21447.pLaplacePairingW1p0L`,
  `Papers.arxiv_2511_21447.continuous_pLaplacePairingW1p0L`,
  `Papers.arxiv_2511_21447.hasFDerivAt_pDirichletEnergy_w1p0`,
  `Papers.arxiv_2511_21447.contDiff_one_pDirichletEnergy_w1p0`,
  `Papers.arxiv_2511_21447.hasFDerivAt_norm_gradient_rpow_w1p0`,
  `Papers.arxiv_2511_21447.contDiff_one_norm_gradient_rpow_w1p0`,
  `Papers.arxiv_2511_21447.fderiv_norm_gradient_rpow_w1p0_self`.
* **Weighted single-power integral functional on `L^q(ν)`**:
  `Papers.arxiv_2511_21447.weightedPowerIntegral`,
  `Papers.arxiv_2511_21447.integrable_weightedPower`,
  `Papers.arxiv_2511_21447.memLp_weightedPowerDeriv`,
  `Papers.arxiv_2511_21447.integrable_weightedPowerDeriv`,
  `Papers.arxiv_2511_21447.weightedPowerDerivL`,
  `Papers.arxiv_2511_21447.continuous_weightedPowerDerivL`,
  `Papers.arxiv_2511_21447.hasFDerivAt_weightedPowerIntegral`,
  `Papers.arxiv_2511_21447.contDiff_one_weightedPowerIntegral`.
* **Coupled product `(r, s)`-power integral functional on `L^{r+s}(ν) × L^{r+s}(ν)`**:
  `Papers.arxiv_2511_21447.coupledPowerIntegral`,
  `Papers.arxiv_2511_21447.integrable_coupledPower`,
  `Papers.arxiv_2511_21447.memLp_coupledPowerDeriv_fst`,
  `Papers.arxiv_2511_21447.continuous_toLp_coupledPowerDeriv_fst`,
  `Papers.arxiv_2511_21447.memLp_coupledPowerDeriv_snd`,
  `Papers.arxiv_2511_21447.continuous_toLp_coupledPowerDeriv_snd`,
  `Papers.arxiv_2511_21447.integrable_coupledPowerDeriv_fst`,
  `Papers.arxiv_2511_21447.integrable_coupledPowerDeriv_snd`,
  `Papers.arxiv_2511_21447.coupledPowerDerivL`,
  `Papers.arxiv_2511_21447.continuous_coupledPowerDerivL`,
  `Papers.arxiv_2511_21447.hasFDerivAt_coupledPowerIntegral`,
  `Papers.arxiv_2511_21447.contDiff_one_coupledPowerIntegral`.
* **Abstract Nehari multiplier and quantitative Ekeland ray-projection estimates**:
  `Papers.arxiv_2511_21447.norm_fderiv_le_of_nehari_approx_min`,
  `Papers.arxiv_2511_21447.fderiv_eq_zero_of_nehari_localMin`.

## Source correspondence

* `Kazemipoor,Ebrahimi.tex`, Section 2 (weak formulation of
  $(E_{\lambda,\mu})$, energy functional $J_{\lambda,\mu}$, Nehari functional $\psi_{\lambda,\mu}$,
  identities (1)–(2)):
  `Papers.arxiv_2511_21447.pLaplacePairingW1p0L`,
  `Papers.arxiv_2511_21447.hasFDerivAt_pDirichletEnergy_w1p0`,
  `Papers.arxiv_2511_21447.contDiff_one_pDirichletEnergy_w1p0`,
  `Papers.arxiv_2511_21447.hasFDerivAt_norm_gradient_rpow_w1p0`,
  `Papers.arxiv_2511_21447.weightedPowerIntegral`,
  `Papers.arxiv_2511_21447.weightedPowerDerivL`,
  `Papers.arxiv_2511_21447.hasFDerivAt_weightedPowerIntegral`,
  `Papers.arxiv_2511_21447.coupledPowerIntegral`,
  `Papers.arxiv_2511_21447.coupledPowerDerivL`,
  `Papers.arxiv_2511_21447.hasFDerivAt_coupledPowerIntegral`.
* `Kazemipoor,Ebrahimi.tex`, `\label{maintheorem0}`:
  `Papers.arxiv_2511_21447.fderiv_eq_zero_of_nehari_localMin`.
* `Kazemipoor,Ebrahimi.tex`, `\label{maintheorem}`:
  `Papers.arxiv_2511_21447.norm_fderiv_le_of_nehari_approx_min`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2511_21447

/-! ### Scalar power-flux identity, Krasnoselskii `Lᵖ` continuity, and Gâteaux-to-`C¹` criterion -/

section KrasnoselskiiAndGateaux

/-- On `ℝ`, the `p`-Laplace nonlinearity `pLaplaceVec q t` equals `|t| ^ (q - 2) * t` for all real
exponents `q` and scalars `t` (including `t = 0` and `1 < q ≤ 2`). -/
theorem pLaplaceVec_real_eq (q t : ℝ) : pLaplaceVec q t = |t| ^ (q - 2) * t := by
  rw [pLaplaceVec_def, Real.norm_eq_abs, smul_eq_mul]

/-- Scalar homogeneity identity `(|t| ^ (q - 2) * t) * t = |t| ^ q` for `1 < q` and all `t : ℝ`. -/
theorem pLaplaceVec_real_mul_self {q : ℝ} (hq : 1 < q) (t : ℝ) :
    |t| ^ (q - 2) * t * t = |t| ^ q := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [Real.zero_rpow (zero_lt_one.trans hq).ne']
  · calc |t| ^ (q - 2) * t * t = |t| ^ (q - 2) * |t| ^ (2 : ℕ) := by rw [mul_assoc, ← sq, ← sq_abs]
      _ = |t| ^ q := by
          rw [← Real.rpow_natCast |t| 2, ← Real.rpow_add (abs_pos.mpr ht)]
          congr 1; push_cast; ring

private lemma eLpNorm_comp_eq_rpow {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {p q : ℝ≥0∞} {θ : ℝ}
    (hp0 : p ≠ 0) (hp_top : p ≠ ∞) (hq0 : q ≠ 0) (hq_top : q ≠ ∞) (hθ : 0 < θ)
    (hθq : θ * q.toReal = p.toReal) {Φ : E → F} (hΦ_cont : Continuous Φ)
    (hΦ_norm : ∀ ξ : E, ‖Φ ξ‖ = ‖ξ‖ ^ θ) {f : α → E} (hf : AEStronglyMeasurable f μ) :
    eLpNorm (fun x ↦ Φ (f x)) q μ = eLpNorm f p μ ^ θ := by
  have hΦf : AEStronglyMeasurable (fun x ↦ Φ (f x)) μ := hΦ_cont.comp_aestronglyMeasurable hf
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hΦf,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hf, ← ENNReal.rpow_mul]
  have hlint : (∫⁻ x, ‖Φ (f x)‖ₑ ^ q.toReal ∂μ) = ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ := by
    refine lintegral_congr fun x ↦ ?_
    rw [← ofReal_norm, ← ofReal_norm, hΦ_norm,
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hθ.le, ← ENNReal.rpow_mul, hθq]
  rw [hlint, ← hθq]
  congr 1
  field_simp [hθ.ne']

private lemma memLp_comp_of_norm_rpow {α E F : Type*} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {p q : ℝ≥0∞} {θ : ℝ}
    (hp0 : p ≠ 0) (hp_top : p ≠ ∞) (hq0 : q ≠ 0) (hq_top : q ≠ ∞) (hθ : 0 < θ)
    (hθq : θ * q.toReal = p.toReal) {Φ : E → F} (hΦ_cont : Continuous Φ)
    (hΦ_norm : ∀ ξ : E, ‖Φ ξ‖ = ‖ξ‖ ^ θ) {f : α → E} (hf : MemLp f p ν) :
    MemLp (fun x ↦ Φ (f x)) q ν := by
  rw [memLp_iff, eLpNorm_comp_eq_rpow hp0 hp_top hq0 hq_top hθ hθq hΦ_cont hΦ_norm
    hf.aestronglyMeasurable]
  exact ENNReal.rpow_lt_top_of_nonneg hθ.le hf.eLpNorm_ne_top

private lemma unifIntegrable_comp_of_norm_rpow {α E F : Type*} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {p q : ℝ≥0∞} {θ : ℝ}
    (hp0 : p ≠ 0) (hp_top : p ≠ ∞) (hq0 : q ≠ 0) (hq_top : q ≠ ∞) (hθ : 0 < θ)
    (hθq : θ * q.toReal = p.toReal) {Φ : E → F} (hΦ_cont : Continuous Φ)
    (hΦ_norm : ∀ ξ : E, ‖Φ ξ‖ = ‖ξ‖ ^ θ) {f : ℕ → α → E}
    (hf : ∀ n, AEStronglyMeasurable (f n) ν) (hui : UnifIntegrable f p ν) :
    UnifIntegrable (fun n x ↦ Φ (f n x)) q ν := by
  rw [unifIntegrable_iff] at hui ⊢
  intro ε hε
  rcases eq_or_ne ε ∞ with rfl | hε_top
  · exact ⟨1, zero_lt_one, fun _ _ _ ↦ le_top⟩
  obtain ⟨δ, hδ, hbound⟩ := hui (ε ^ (1 / θ)) (ENNReal.rpow_pos hε hε_top)
  refine ⟨δ, hδ, fun n s hs ↦ ?_⟩
  rw [eLpNorm_comp_eq_rpow hp0 hp_top hq0 hq_top hθ hθq hΦ_cont hΦ_norm (hf n).restrict]
  calc eLpNorm (f n) p (ν.restrict s) ^ θ ≤ (ε ^ (1 / θ)) ^ θ :=
        ENNReal.rpow_le_rpow (hbound n s hs) hθ.le
    _ = ε := by rw [← ENNReal.rpow_mul, one_div_mul_cancel hθ.ne', ENNReal.rpow_one]

private lemma unifTight_comp_of_norm_rpow {α E F : Type*} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {p q : ℝ≥0∞} {θ : ℝ}
    (hp0 : p ≠ 0) (hp_top : p ≠ ∞) (hq0 : q ≠ 0) (hq_top : q ≠ ∞) (hθ : 0 < θ)
    (hθq : θ * q.toReal = p.toReal) {Φ : E → F} (hΦ_cont : Continuous Φ)
    (hΦ_norm : ∀ ξ : E, ‖Φ ξ‖ = ‖ξ‖ ^ θ) {f : ℕ → α → E}
    (hf : ∀ n, AEStronglyMeasurable (f n) ν) (hut : UnifTight f p ν) :
    UnifTight (fun n x ↦ Φ (f n x)) q ν := by
  have hΦ0 : Φ 0 = 0 := norm_eq_zero.mp (by rw [hΦ_norm, norm_zero, Real.zero_rpow hθ.ne'])
  intro ε hε
  rcases eq_or_ne ε ∞ with rfl | hε_top
  · exact ⟨∅, by simp, fun _ ↦ le_top⟩
  obtain ⟨s, hs_meas, hs_lt, hbound⟩ :=
    hut.exists_measurableSet_indicator (ENNReal.rpow_pos hε hε_top).ne'
  refine ⟨s, hs_lt.ne, fun n ↦ ?_⟩
  have hind : sᶜ.indicator (fun x ↦ Φ (f n x)) = fun x ↦ Φ (sᶜ.indicator (f n) x) :=
    Set.indicator_comp_of_zero (g := Φ) hΦ0
  rw [hind, eLpNorm_comp_eq_rpow hp0 hp_top hq0 hq_top hθ hθq hΦ_cont hΦ_norm
    ((hf n).indicator hs_meas.compl)]
  calc eLpNorm (sᶜ.indicator (f n)) p ν ^ θ ≤ (ε ^ (1 / θ)) ^ θ :=
        ENNReal.rpow_le_rpow (hbound n) hθ.le
    _ = ε := by rw [← ENNReal.rpow_mul, one_div_mul_cancel hθ.ne', ENNReal.rpow_one]

private lemma continuous_toLp_comp_of_norm_rpow {α E F : Type*} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {θ : ℝ} (hp_top : p ≠ ∞) (hq_top : q ≠ ∞) (hθ : 0 < θ)
    (hθq : θ * q.toReal = p.toReal) {Φ : E → F} (hΦ_cont : Continuous Φ)
    (hΦ_norm : ∀ ξ : E, ‖Φ ξ‖ = ‖ξ‖ ^ θ) :
    Continuous (fun u : Lp E p ν ↦
      (memLp_comp_of_norm_rpow (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp_top
        (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne' hq_top hθ hθq hΦ_cont hΦ_norm
        (Lp.memLp u)).toLp (fun x ↦ Φ (u x))) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
  rw [continuous_iff_seqContinuous]
  intro a u ha
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have hsrc : Tendsto (fun n ↦ a (ns n)) atTop (𝓝 u) := ha.comp hns
  obtain ⟨ms, hms, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hsrc).exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  let f : ℕ → Lp E p ν := fun n ↦ a (ns (ms n))
  let gLp : Lp E p ν → Lp F q ν := fun w ↦
    (memLp_comp_of_norm_rpow hp0 hp_top hq0 hq_top hθ hθq hΦ_cont hΦ_norm
      (Lp.memLp w)).toLp (fun x ↦ Φ (w x))
  have hf : Tendsto f atTop (𝓝 u) := hsrc.comp hms.tendsto_atTop
  have hvitali := (tendstoInMeasure_iff_tendsto_Lp (Fact.out : 1 ≤ p) hp_top
    (fun n ↦ Lp.memLp (f n)) (Lp.memLp u)).mpr ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hf)
  have hgae (w : Lp E p ν) : gLp w =ᵐ[ν] fun x ↦ Φ (w x) :=
    (memLp_comp_of_norm_rpow hp0 hp_top hq0 hq_top hθ hθq hΦ_cont hΦ_norm (Lp.memLp w)).coeFn_toLp
  have hui : UnifIntegrable (fun n x ↦ gLp (f n) x) q ν :=
    (unifIntegrable_comp_of_norm_rpow hp0 hp_top hq0 hq_top hθ hθq hΦ_cont hΦ_norm
      (fun n ↦ Lp.aestronglyMeasurable (f n)) hvitali.2.1).ae_eq fun n ↦ (hgae (f n)).symm
  have hut : UnifTight (fun n x ↦ gLp (f n) x) q ν :=
    (unifTight_comp_of_norm_rpow hp0 hp_top hq0 hq_top hθ hθq hΦ_cont hΦ_norm
      (fun n ↦ Lp.aestronglyMeasurable (f n)) hvitali.2.2).aeeq fun n ↦ (hgae (f n)).symm
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
  refine tendsto_Lp_of_tendsto_ae (Fact.out : 1 ≤ q) hq_top
    (fun n ↦ Lp.aestronglyMeasurable (gLp (f n))) (Lp.memLp (gLp u)) hui hut ?_
  filter_upwards [hae, ae_all_iff.mpr fun n ↦ hgae (f n), hgae u] with x hx hfn hu_ae
  rw [hu_ae]
  exact (hΦ_cont.continuousAt.tendsto.comp hx).congr' (Eventually.of_forall fun n ↦ (hfn n).symm)

private lemma conjExponent_ofReal_props {p₀ : ℝ} (hp₀ : 1 < p₀) :
    let p := ENNReal.ofReal p₀
    1 < p ∧ p ≠ 0 ∧ p ≠ ∞ ∧ 1 ≤ ENNReal.conjExponent p ∧
      ENNReal.conjExponent p ≠ 0 ∧ ENNReal.conjExponent p ≠ ∞ ∧
      (p₀ - 1) * (ENNReal.conjExponent p).toReal = p.toReal := by
  intro p
  have hp1 : 1 < p := by rwa [ENNReal.one_lt_ofReal]
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hp_top : p ≠ ∞ := ENNReal.ofReal_ne_top
  let _ : Fact (1 ≤ p) := ⟨hp1.le⟩
  have hq1 : 1 ≤ ENNReal.conjExponent p :=
    ENNReal.HolderConjugate.one_le (ENNReal.conjExponent p) p
  have hq0 : ENNReal.conjExponent p ≠ 0 :=
    ENNReal.HolderConjugate.ne_zero (ENNReal.conjExponent p) p
  have hq_top : ENNReal.conjExponent p ≠ ∞ :=
    ((ENNReal.HolderConjugate.lt_top_iff_one_lt (ENNReal.conjExponent p) p).mpr hp1).ne
  have hp_toReal : p.toReal = p₀ := ENNReal.toReal_ofReal (zero_lt_one.trans hp₀).le
  have hq_toReal : (ENNReal.conjExponent p).toReal = p₀ / (p₀ - 1) := by
    simpa [hp_toReal] using
      (ENNReal.HolderConjugate.toReal (p := p) (q := ENNReal.conjExponent p)
        (hp_toReal.symm ▸ hp₀)).conjugate_eq
  refine ⟨hp1, hp0, hp_top, hq1, hq0, hq_top, ?_⟩
  rw [hq_toReal, hp_toReal, mul_div_cancel₀ _ (sub_pos.mpr hp₀).ne']

/-- For `1 < p₀` and `u ∈ L^{p₀}(ν; E)` with values in a real inner product space `E`, the
nonlinear `p₀`-Laplace flux `x ↦ pLaplaceVec p₀ (u x)` belongs to the dual Bochner space
`L^{p₀ / (p₀ - 1)}(ν; E)`. -/
theorem memLp_pLaplaceVec {α E : Type*} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p₀ : ℝ} (hp₀ : 1 < p₀)
    (u : Lp E (ENNReal.ofReal p₀) ν) :
    MemLp (fun x ↦ pLaplaceVec p₀ (u x)) (ENNReal.conjExponent (ENNReal.ofReal p₀)) ν := by
  obtain ⟨_, hp0, hp_top, _, hq0, hq_top, hθq⟩ := conjExponent_ofReal_props hp₀
  exact memLp_comp_of_norm_rpow hp0 hp_top hq0 hq_top (sub_pos.mpr hp₀) hθq
    (continuous_pLaplaceVec hp₀) (norm_pLaplaceVec hp₀) (Lp.memLp u)

/-- The `L^{p₀ / (p₀ - 1)}(ν; E)` norm of `pLaplaceVec p₀ ∘ u` equals
`‖u‖_{L^{p₀}(ν; E)} ^ (p₀ - 1)` for `1 < p₀`. -/
theorem norm_toLp_pLaplaceVec {α E : Type*} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p₀ : ℝ} (hp₀ : 1 < p₀)
    (u : Lp E (ENNReal.ofReal p₀) ν) :
    ‖(memLp_pLaplaceVec hp₀ u).toLp (fun x ↦ pLaplaceVec p₀ (u x))‖ = ‖u‖ ^ (p₀ - 1) := by
  obtain ⟨_, hp0, hp_top, _, hq0, hq_top, hθq⟩ := conjExponent_ofReal_props hp₀
  rw [Lp.norm_toLp, eLpNorm_comp_eq_rpow hp0 hp_top hq0 hq_top (sub_pos.mpr hp₀) hθq
    (continuous_pLaplaceVec hp₀) (norm_pLaplaceVec hp₀) (Lp.aestronglyMeasurable u),
    ← ENNReal.toReal_rpow, Lp.norm_def]

/-- **Krasnoselskii–Vitali `Lᵖ` continuity of `pLaplaceVec`.** For `1 < p₀` and any real inner
product space `E`, the Nemytskii operator `u ↦ pLaplaceVec p₀ ∘ u` is continuous from
`L^{p₀}(ν; E)` to `L^{p₀ / (p₀ - 1)}(ν; E)`. -/
theorem continuous_toLp_pLaplaceVec {α E : Type*} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p₀ : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p₀)] [Fact (1 ≤ ENNReal.conjExponent (ENNReal.ofReal p₀))]
    (hp₀ : 1 < p₀) :
    Continuous (fun u : Lp E (ENNReal.ofReal p₀) ν ↦
      (memLp_pLaplaceVec hp₀ u).toLp (fun x ↦ pLaplaceVec p₀ (u x))) := by
  obtain ⟨_, _, hp_top, _, _, hq_top, hθq⟩ := conjExponent_ofReal_props hp₀
  exact continuous_toLp_comp_of_norm_rpow hp_top hq_top (sub_pos.mpr hp₀) hθq
    (continuous_pLaplaceVec hp₀) (norm_pLaplaceVec hp₀)

/-- General Gâteaux-to-Fréchet upgrade: if `Φ : X → ℝ` has directional derivative `D x v` along
every line at `0` and `D : X → (X →L[ℝ] ℝ)` is continuous, then `Φ` has Fréchet derivative `D x`
at every `x : X`. -/
private lemma hasFDerivAt_of_hasDerivAt_line_and_continuous {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {Φ : X → ℝ} {D : X → (X →L[ℝ] ℝ)}
    (hD_cont : Continuous D)
    (hDeriv : ∀ x v : X, HasDerivAt (fun t : ℝ ↦ Φ (x + t • v)) (D x v) 0) (x : X) :
    HasFDerivAt Φ (D x) x := by
  have hline (v : X) (t₀ : ℝ) :
      HasDerivAt (fun t : ℝ ↦ Φ (x + t • v)) (D (x + t₀ • v) v) t₀ := by
    let shift : ℝ → ℝ := fun t ↦ t - t₀
    have hsub : HasDerivAt shift 1 t₀ := by
      simpa [shift] using (hasDerivAt_id t₀).sub_const t₀
    have h0 : HasDerivAt (fun t : ℝ ↦ Φ ((x + t₀ • v) + t • v))
        (D (x + t₀ • v) v) (shift t₀) := by
      simpa only [shift, sub_self] using hDeriv (x + t₀ • v) v
    refine ((h0.comp t₀ hsub).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv
      (mul_one _)
    dsimp only [Function.comp_apply, shift]
    rw [add_assoc, ← add_smul, add_comm t₀, sub_add_cancel]
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hD_cont.continuousAt (x := x)) c hc
  filter_upwards [Metric.ball_mem_nhds (0 : X) hδ_pos] with v hv
  have hv_lt : ‖v‖ < δ := by simpa using hv
  have hg_cont : ContinuousOn (fun t : ℝ ↦ Φ (x + t • v)) (Icc 0 1) :=
    fun t _ ↦ (hline v t).continuousAt.continuousWithinAt
  obtain ⟨θ, hθ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ Φ (x + t • v))
    (fun t : ℝ ↦ D (x + t • v) v) zero_lt_one hg_cont fun t _ ↦ hline v t
  have hdiff : Φ (x + v) - Φ x - D x v = (D (x + θ • v) - D x) v := by
    have h1 : Φ (x + v) - Φ x = D (x + θ • v) v := by
      simpa [one_smul, zero_smul] using hslope.symm
    rw [h1, sub_apply]
  have hdist : dist (x + θ • v) x < δ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hθ.1.le]
    calc θ * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hθ.2.le (norm_nonneg v)
      _ < δ := by simpa using hv_lt
  have hD_le : ‖D (x + θ • v) - D x‖ ≤ c := by
    rw [← dist_eq_norm]
    exact (hδ hdist).le
  rw [hdiff]
  exact ((D (x + θ • v) - D x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right hD_le (norm_nonneg v))

private lemma contDiff_one_of_hasDerivAt_line_and_continuous {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {Φ : X → ℝ} {D : X → (X →L[ℝ] ℝ)}
    (hD_cont : Continuous D)
    (hDeriv : ∀ x v : X, HasDerivAt (fun t : ℝ ↦ Φ (x + t • v)) (D x v) 0) :
    ContDiff ℝ 1 Φ := by
  have hFD : ∀ x, HasFDerivAt Φ (D x) x :=
    hasFDerivAt_of_hasDerivAt_line_and_continuous hD_cont hDeriv
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦ (hFD x).differentiableAt, ?_⟩
  have hfderiv : fderiv ℝ Φ = D := funext fun x ↦ (hFD x).fderiv
  rwa [hfderiv]

end KrasnoselskiiAndGateaux

/-! ### `C¹` Fréchet calculus of `pDirichletEnergy` and `‖∇u‖^p` on `W^{1,p}_0(Ω)` -/

section W1p0Calculus

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {m : Measure E} [m.IsAddHaarMeasure]
  {Ω : Opens E} {p₀ : ℝ} [Fact (1 ≤ ENNReal.ofReal p₀)]

private noncomputable local instance instNormedAddCommGroupW1p0 :
    NormedAddCommGroup (W1p0 m Ω (ENNReal.ofReal p₀)) := inferInstance

/-- Bundled continuous linear weak `p₀`-Laplace pairing `v ↦ A_{p₀}(u, v)` on
`W^{1,p₀}_0(Ω, m)` for `1 < p₀`. -/
def pLaplacePairingW1p0L (hp : 1 < p₀) (u : W1p0 m Ω (ENNReal.ofReal p₀)) :
    W1p0 m Ω (ENNReal.ofReal p₀) →L[ℝ] ℝ :=
  (pLaplacePairingL (by rwa [ENNReal.one_lt_ofReal]) ENNReal.ofReal_ne_top u.1).comp
    (w1p0Submodule m Ω (ENNReal.ofReal p₀)).toSubmodule.subtypeL

/-- Definitional unfolding of `pLaplacePairingW1p0L` as the restriction of `pLaplacePairingL` to
`W^{1,p₀}_0(Ω, m)`. -/
theorem pLaplacePairingW1p0L_def (hp : 1 < p₀) (u : W1p0 m Ω (ENNReal.ofReal p₀)) :
    pLaplacePairingW1p0L hp u =
      (pLaplacePairingL (by rwa [ENNReal.one_lt_ofReal]) ENNReal.ofReal_ne_top u.1).comp
        (w1p0Submodule m Ω (ENNReal.ofReal p₀)).toSubmodule.subtypeL := by rfl

@[simp, grind =] theorem pLaplacePairingW1p0L_apply (hp : 1 < p₀)
    (u v : W1p0 m Ω (ENNReal.ofReal p₀)) :
    pLaplacePairingW1p0L hp u v = pLaplacePairing u.1 v.1 := by
  simp [pLaplacePairingW1p0L]

/-- Diagonal evaluation `pLaplacePairingW1p0L hp u u = ‖∇u‖_{L^{p₀}(Ω)} ^ p₀` for `1 < p₀`. -/
theorem pLaplacePairingW1p0L_self (hp : 1 < p₀) (u : W1p0 m Ω (ENNReal.ofReal p₀)) :
    pLaplacePairingW1p0L hp u u = ‖W1p.gradient u.1‖ ^ p₀ := by
  have hp1 : 1 < ENNReal.ofReal p₀ := by rwa [ENNReal.one_lt_ofReal]
  rw [pLaplacePairingW1p0L_apply, pLaplacePairing_self hp1 ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (zero_lt_one.trans hp).le]

/-- Continuity of the bundled weak `p₀`-Laplace operator `u ↦ pLaplacePairingW1p0L hp u` from
`W^{1,p₀}_0(Ω, m)` into its strong dual for `1 < p₀`. -/
theorem continuous_pLaplacePairingW1p0L (hp : 1 < p₀) :
    Continuous (pLaplacePairingW1p0L (m := m) (Ω := Ω) hp) := by
  let p := ENNReal.ofReal p₀
  let q := ENNReal.conjExponent p
  let _ : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  let grad0L : W1p0 m Ω p →L[ℝ] Lp E p (m.restrict Ω) :=
    W1p.gradientL.comp (w1p0Submodule m Ω p).toSubmodule.subtypeL
  let preL : (Lp E p (m.restrict Ω) →L[ℝ] ℝ) →L[ℝ] W1p0 m Ω p →L[ℝ] ℝ := grad0L.precomp ℝ
  let pairCLM : Lp E q (m.restrict Ω) →L[ℝ] W1p0 m Ω p →L[ℝ] ℝ :=
    preL.comp ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).lpPairing (m.restrict Ω) q p)
  have hcont : Continuous (fun u : W1p0 m Ω p ↦
      pairCLM ((memLp_pLaplaceVec hp (grad0L u)).toLp
        (fun x ↦ pLaplaceVec p₀ (grad0L u x)))) :=
    pairCLM.continuous.comp ((continuous_toLp_pLaplaceVec hp).comp grad0L.continuous)
  refine hcont.congr fun u ↦ ?_
  ext v
  change ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).lpPairing (m.restrict Ω) q p
    ((memLp_pLaplaceVec hp (grad0L u)).toLp (fun x ↦ pLaplaceVec p₀ (grad0L u x))))
      (grad0L v) = pLaplacePairingW1p0L hp u v
  have hgrad_u : grad0L u = W1p.gradient u.1 := by simp [grad0L]
  have hgrad_v : grad0L v = W1p.gradient v.1 := by simp [grad0L]
  simp_rw [hgrad_u, hgrad_v]
  rw [ContinuousLinearMap.lpPairing_eq_integral, pLaplacePairingW1p0L_apply, pLaplacePairing_def,
    ENNReal.toReal_ofReal (zero_lt_one.trans hp).le]
  refine integral_congr_ae ((memLp_pLaplaceVec hp (W1p.gradient u.1)).coeFn_toLp.mono
    fun x hx ↦ ?_)
  dsimp only
  rw [hx, innerSL_apply_apply]

/-- Fréchet differentiability of `u ↦ pDirichletEnergy u.1` on `W^{1,p₀}_0(Ω, m)` for `1 < p₀`,
with derivative `pLaplacePairingW1p0L hp u`. -/
theorem hasFDerivAt_pDirichletEnergy_w1p0 (hp : 1 < p₀)
    (u : W1p0 m Ω (ENNReal.ofReal p₀)) :
    HasFDerivAt (fun w : W1p0 m Ω (ENNReal.ofReal p₀) ↦ pDirichletEnergy w.1)
      (pLaplacePairingW1p0L hp u) u := by
  have hp1 : 1 < ENNReal.ofReal p₀ := by rwa [ENNReal.one_lt_ofReal]
  refine hasFDerivAt_of_hasDerivAt_line_and_continuous
    (X := W1p0 m Ω (ENNReal.ofReal p₀)) (continuous_pLaplacePairingW1p0L (m := m) (Ω := Ω) hp)
    (fun w v ↦ ?_) u
  rw [pLaplacePairingW1p0L_apply]
  exact hasDerivAt_pDirichletEnergy_line hp1 ENNReal.ofReal_ne_top w.1 v.1

/-- `C¹` smoothness of the `p₀`-Dirichlet energy `u ↦ pDirichletEnergy u.1` on
`W^{1,p₀}_0(Ω, m)` for `1 < p₀`. -/
theorem contDiff_one_pDirichletEnergy_w1p0 (hp : 1 < p₀) :
    ContDiff ℝ 1 (fun u : W1p0 m Ω (ENNReal.ofReal p₀) ↦ pDirichletEnergy u.1) := by
  have hp1 : 1 < ENNReal.ofReal p₀ := by rwa [ENNReal.one_lt_ofReal]
  refine contDiff_one_of_hasDerivAt_line_and_continuous
    (X := W1p0 m Ω (ENNReal.ofReal p₀)) (continuous_pLaplacePairingW1p0L (m := m) (Ω := Ω) hp)
    fun w v ↦ ?_
  rw [pLaplacePairingW1p0L_apply]
  exact hasDerivAt_pDirichletEnergy_line hp1 ENNReal.ofReal_ne_top w.1 v.1

private lemma norm_gradient_rpow_eq_mul_pDirichletEnergy (hp : 1 < p₀)
    (u : W1p0 m Ω (ENNReal.ofReal p₀)) :
    ‖W1p.gradient u.1‖ ^ p₀ = p₀ * pDirichletEnergy u.1 := by
  have hp_pos : 0 < p₀ := zero_lt_one.trans hp
  rw [pDirichletEnergy_def, ENNReal.toReal_ofReal hp_pos.le, mul_div_cancel₀ _ hp_pos.ne']

/-- Fréchet differentiability of `u ↦ ‖∇u‖_{L^{p₀}(Ω)} ^ p₀` on `W^{1,p₀}_0(Ω, m)` for `1 < p₀`,
with derivative `p₀ • pLaplacePairingW1p0L hp u`. -/
theorem hasFDerivAt_norm_gradient_rpow_w1p0 (hp : 1 < p₀)
    (u : W1p0 m Ω (ENNReal.ofReal p₀)) :
    HasFDerivAt (fun w : W1p0 m Ω (ENNReal.ofReal p₀) ↦ ‖W1p.gradient w.1‖ ^ p₀)
      (p₀ • pLaplacePairingW1p0L hp u) u := by
  have hfun : (fun w : W1p0 m Ω (ENNReal.ofReal p₀) ↦ ‖W1p.gradient w.1‖ ^ p₀) =
      fun w ↦ p₀ • pDirichletEnergy w.1 :=
    funext fun w ↦ by simpa [smul_eq_mul] using norm_gradient_rpow_eq_mul_pDirichletEnergy hp w
  rw [hfun]
  exact (hasFDerivAt_pDirichletEnergy_w1p0 hp u).const_smul p₀

/-- `C¹` smoothness of `u ↦ ‖∇u‖_{L^{p₀}(Ω)} ^ p₀` on `W^{1,p₀}_0(Ω, m)` for `1 < p₀`. -/
theorem contDiff_one_norm_gradient_rpow_w1p0 (hp : 1 < p₀) :
    ContDiff ℝ 1 (fun u : W1p0 m Ω (ENNReal.ofReal p₀) ↦ ‖W1p.gradient u.1‖ ^ p₀) := by
  have hfun : (fun w : W1p0 m Ω (ENNReal.ofReal p₀) ↦ ‖W1p.gradient w.1‖ ^ p₀) =
      fun w ↦ p₀ * pDirichletEnergy w.1 :=
    funext fun w ↦ norm_gradient_rpow_eq_mul_pDirichletEnergy hp w
  rw [hfun]
  exact contDiff_const.mul (contDiff_one_pDirichletEnergy_w1p0 hp)

/-- Diagonal evaluation of the Fréchet derivative of `u ↦ ‖∇u‖_{L^{p₀}(Ω)} ^ p₀` at `u` equals
`p₀ * ‖∇u‖_{L^{p₀}(Ω)} ^ p₀` for `1 < p₀`. -/
theorem fderiv_norm_gradient_rpow_w1p0_self (hp : 1 < p₀)
    (u : W1p0 m Ω (ENNReal.ofReal p₀)) :
    fderiv ℝ (fun w : W1p0 m Ω (ENNReal.ofReal p₀) ↦ ‖W1p.gradient w.1‖ ^ p₀) u u =
      p₀ * ‖W1p.gradient u.1‖ ^ p₀ := by
  rw [(hasFDerivAt_norm_gradient_rpow_w1p0 hp u).fderiv, smul_apply, smul_eq_mul,
    pLaplacePairingW1p0L_self hp u]

end W1p0Calculus

/-! ### `C¹` Fréchet calculus of weighted single-power and coupled product integrals on `Lᵖ` -/

section ScalarDerivativeHelpers

private lemma hasDerivAt_abs_rpow {q : ℝ} (hq : 1 < q) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ q) (q * (|x| ^ (q - 2) * x)) x := by
  have hfd := (hasFDerivAt_norm_rpow x hq).hasDerivAt
  have hin : ⟪x, (1 : ℝ)⟫_ℝ = x := by simp
  refine (hfd.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · simp [Real.norm_eq_abs]
  · simp only [smul_apply, innerSL_apply_apply, hin, Real.norm_eq_abs, smul_eq_mul, mul_assoc]

private lemma hasDerivAt_abs_rpow_line {q : ℝ} (hq : 1 < q) (x₀ y₀ t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ |x₀ + τ * y₀| ^ q)
      (q * (|x₀ + t * y₀| ^ (q - 2) * (x₀ + t * y₀)) * y₀) t := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ x₀ + τ * y₀) y₀ t := by
    simpa using ((hasDerivAt_id t).mul_const y₀).const_add x₀
  exact (hasDerivAt_abs_rpow hq (x₀ + t * y₀)).comp t hlin

private lemma abs_add_mul_le_of_abs_le {x₀ y₀ t : ℝ} (ht : |t| ≤ 1) :
    |x₀ + t * y₀| ≤ |x₀| + |y₀| := by
  calc |x₀ + t * y₀| ≤ |x₀| + |t * y₀| := abs_add_le _ _
    _ = |x₀| + |t| * |y₀| := by rw [abs_mul]
    _ ≤ |x₀| + 1 * |y₀| := by gcongr
    _ = |x₀| + |y₀| := by ring

private lemma abs_signed_rpow_le_of_abs_le {q : ℝ} (hq : 1 < q) {x₀ y₀ t : ℝ} (ht : |t| ≤ 1) :
    |(|x₀ + t * y₀| ^ (q - 2) * (x₀ + t * y₀))| ≤ (|x₀| + |y₀|) ^ (q - 1) := by
  rw [← pLaplaceVec_real_eq, ← Real.norm_eq_abs (pLaplaceVec _ _), norm_pLaplaceVec hq,
    Real.norm_eq_abs]
  exact Real.rpow_le_rpow (abs_nonneg _) (abs_add_mul_le_of_abs_le ht) (sub_pos.mpr hq).le

private lemma memLp_top_of_ae_abs_bdd {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {a : α → ℝ} (ha_meas : AEStronglyMeasurable a ν) (ha_bdd : ∃ M ≥ 0, ∀ᵐ x ∂ν, |a x| ≤ M) :
    MemLp a ∞ ν := by
  obtain ⟨M, _, hM⟩ := ha_bdd
  exact memLp_top_of_bound ha_meas M (hM.mono fun _ hx ↦ by rwa [Real.norm_eq_abs])

private lemma continuous_abs_rpow {θ : ℝ} (hθ : 0 < θ) : Continuous (fun t : ℝ ↦ |t| ^ θ) :=
  continuous_abs.rpow_const fun _ ↦ Or.inr hθ.le

private lemma norm_abs_rpow (θ t : ℝ) : ‖|t| ^ θ‖ = ‖t‖ ^ θ := by
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) θ)]

private lemma memLp_abs_rpow {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {p₀ θ : ℝ} (hp₀ : 1 ≤ p₀) (hθ : 0 < θ) {u : α → ℝ} (hu : MemLp u (ENNReal.ofReal p₀) ν) :
    MemLp (fun x ↦ |u x| ^ θ) (ENNReal.ofReal (p₀ / θ)) ν := by
  have hθq : θ * (ENNReal.ofReal (p₀ / θ)).toReal = (ENNReal.ofReal p₀).toReal := by
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
      mul_div_cancel₀ _ hθ.ne']
  exact memLp_comp_of_norm_rpow (by positivity) ENNReal.ofReal_ne_top (by positivity)
    ENNReal.ofReal_ne_top hθ hθq (continuous_abs_rpow hθ) (norm_abs_rpow θ) hu

private lemma memLp_signed_rpow {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {p₀ r : ℝ} (hp₀ : 1 ≤ p₀) (hr : 1 < r) {u : α → ℝ} (hu : MemLp u (ENNReal.ofReal p₀) ν) :
    MemLp (fun x ↦ |u x| ^ (r - 2) * u x) (ENNReal.ofReal (p₀ / (r - 1))) ν := by
  have hθ : 0 < r - 1 := sub_pos.mpr hr
  have hθq : (r - 1) * (ENNReal.ofReal (p₀ / (r - 1))).toReal = (ENNReal.ofReal p₀).toReal := by
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
      mul_div_cancel₀ _ hθ.ne']
  simpa only [pLaplaceVec_real_eq] using memLp_comp_of_norm_rpow (by positivity)
    ENNReal.ofReal_ne_top (by positivity) ENNReal.ofReal_ne_top hθ hθq
    (continuous_pLaplaceVec hr) (norm_pLaplaceVec hr) hu

end ScalarDerivativeHelpers

section WeightedSinglePower

variable {α : Type*} [MeasurableSpace α] {ν : Measure α}

/-- The weighted single-power integral functional `u ↦ ∫ x, a x * |u x| ^ q ∂ν` on `L^q(ν; ℝ)`. -/
def weightedPowerIntegral (a : α → ℝ) (q : ℝ) (u : Lp ℝ (ENNReal.ofReal q) ν) : ℝ :=
  ∫ x, a x * |u x| ^ q ∂ν

/-- Definitional unfolding of `weightedPowerIntegral a q u`. -/
theorem weightedPowerIntegral_def (a : α → ℝ) (q : ℝ) (u : Lp ℝ (ENNReal.ofReal q) ν) :
    weightedPowerIntegral a q u = ∫ x, a x * |u x| ^ q ∂ν := by rfl

/-- Integrability of `x ↦ a x * |u x| ^ q` for a bounded measurable weight `a` and
`u ∈ L^q(ν; ℝ)` with `1 < q`. -/
theorem integrable_weightedPower {a : α → ℝ} {q : ℝ}
    (ha_meas : AEStronglyMeasurable a ν) (ha_bdd : ∃ M ≥ 0, ∀ᵐ x ∂ν, |a x| ≤ M)
    (hq : 1 < q) (u : Lp ℝ (ENNReal.ofReal q) ν) :
    Integrable (fun x ↦ a x * |u x| ^ q) ν := by
  obtain ⟨_, hp0, hp_top, _, _, _, _⟩ := conjExponent_ofReal_props hq
  have hu_int : Integrable (fun x ↦ |u x| ^ q) ν := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal (zero_lt_one.trans hq).le] using
      (Lp.memLp u).integrable_norm_rpow hp0 hp_top
  obtain ⟨M, _, hM⟩ := ha_bdd
  exact (ContinuousLinearMap.mul ℝ ℝ).integrable_of_bilin_of_bdd_left M ha_meas
    (hM.mono fun _ hx ↦ by rwa [Real.norm_eq_abs]) hu_int

/-- Dual `L^{q / (q - 1)}(ν)` membership of the weighted power flux
`x ↦ a x * (|u x| ^ (q - 2) * u x)` for `1 < q`. -/
theorem memLp_weightedPowerDeriv {a : α → ℝ} {q : ℝ}
    (ha_meas : AEStronglyMeasurable a ν) (ha_bdd : ∃ M ≥ 0, ∀ᵐ x ∂ν, |a x| ≤ M)
    (hq : 1 < q) (u : Lp ℝ (ENNReal.ofReal q) ν) :
    MemLp (fun x ↦ a x * (|u x| ^ (q - 2) * u x))
      (ENNReal.conjExponent (ENNReal.ofReal q)) ν := by
  have hflux : MemLp (fun x ↦ |u x| ^ (q - 2) * u x)
      (ENNReal.conjExponent (ENNReal.ofReal q)) ν := by
    simpa only [pLaplaceVec_real_eq] using memLp_pLaplaceVec hq u
  exact (ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin
    (ENNReal.conjExponent (ENNReal.ofReal q))
    (memLp_top_of_ae_abs_bdd ha_meas ha_bdd) hflux

/-- Integrability of the weighted power directional derivative integrand
`x ↦ a x * (|u x| ^ (q - 2) * u x) * v x` for `u, v ∈ L^q(ν; ℝ)` and `1 < q`. -/
theorem integrable_weightedPowerDeriv {a : α → ℝ} {q : ℝ}
    (ha_meas : AEStronglyMeasurable a ν) (ha_bdd : ∃ M ≥ 0, ∀ᵐ x ∂ν, |a x| ≤ M)
    (hq : 1 < q) (u v : Lp ℝ (ENNReal.ofReal q) ν) :
    Integrable (fun x ↦ a x * (|u x| ^ (q - 2) * u x) * v x) ν := by
  let _ : Fact (1 ≤ ENNReal.ofReal q) := ⟨by rw [ENNReal.one_le_ofReal]; exact hq.le⟩
  exact memLp_one_iff_integrable.mp <| (ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1
    (memLp_weightedPowerDeriv ha_meas ha_bdd hq u) (Lp.memLp v)

/-- Bundled continuous linear Fréchet derivative `v ↦ q * ∫ x, a x * (|u x| ^ (q - 2) * u x) * v x`
of `weightedPowerIntegral a q` at `u ∈ L^q(ν; ℝ)` for `1 < q`. -/
def weightedPowerDerivL {a : α → ℝ} {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]
    (ha_meas : AEStronglyMeasurable a ν) (ha_bdd : ∃ M ≥ 0, ∀ᵐ x ∂ν, |a x| ≤ M)
    (hq : 1 < q) (u : Lp ℝ (ENNReal.ofReal q) ν) :
    Lp ℝ (ENNReal.ofReal q) ν →L[ℝ] ℝ :=
  let q' := ENNReal.conjExponent (ENNReal.ofReal q)
  let _ : Fact (1 ≤ q') := ⟨ENNReal.HolderConjugate.one_le q' (ENNReal.ofReal q)⟩
  q • ((ContinuousLinearMap.mul ℝ ℝ).lpPairing ν q' (ENNReal.ofReal q)
    ((memLp_weightedPowerDeriv ha_meas ha_bdd hq u).toLp _))

/-- Definitional unfolding of `weightedPowerDerivL`. -/
theorem weightedPowerDerivL_def {a : α → ℝ} {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]
    (ha_meas : AEStronglyMeasurable a ν) (ha_bdd : ∃ M ≥ 0, ∀ᵐ x ∂ν, |a x| ≤ M)
    (hq : 1 < q) (u : Lp ℝ (ENNReal.ofReal q) ν) :
    weightedPowerDerivL ha_meas ha_bdd hq u =
      let q' := ENNReal.conjExponent (ENNReal.ofReal q)
      let _ : Fact (1 ≤ q') := ⟨ENNReal.HolderConjugate.one_le q' (ENNReal.ofReal q)⟩
      q • ((ContinuousLinearMap.mul ℝ ℝ).lpPairing ν q' (ENNReal.ofReal q)
        ((memLp_weightedPowerDeriv ha_meas ha_bdd hq u).toLp _)) := by rfl

@[simp, grind =] theorem weightedPowerDerivL_apply {a : α → ℝ} {q : ℝ}
    [Fact (1 ≤ ENNReal.ofReal q)]
    (ha_meas : AEStronglyMeasurable a ν) (ha_bdd : ∃ M ≥ 0, ∀ᵐ x ∂ν, |a x| ≤ M)
    (hq : 1 < q) (u v : Lp ℝ (ENNReal.ofReal q) ν) :
    weightedPowerDerivL ha_meas ha_bdd hq u v =
      q * ∫ x, a x * (|u x| ^ (q - 2) * u x) * v x ∂ν := by
  let q' := ENNReal.conjExponent (ENNReal.ofReal q)
  let _ : Fact (1 ≤ q') := ⟨ENNReal.HolderConjugate.one_le q' (ENNReal.ofReal q)⟩
  simp only [weightedPowerDerivL, smul_apply, smul_eq_mul,
    ContinuousLinearMap.lpPairing_eq_integral, ContinuousLinearMap.mul_apply']
  congr 1
  exact integral_congr_ae ((memLp_weightedPowerDeriv ha_meas ha_bdd hq u).coeFn_toLp.mono
    fun x hx ↦ by dsimp only; rw [hx])

/-- Diagonal Euler identity `weightedPowerDerivL ha_meas ha_bdd hq u u =
q * weightedPowerIntegral a q u` for `1 < q`. -/
theorem weightedPowerDerivL_self {a : α → ℝ} {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]
    (ha_meas : AEStronglyMeasurable a ν) (ha_bdd : ∃ M ≥ 0, ∀ᵐ x ∂ν, |a x| ≤ M)
    (hq : 1 < q) (u : Lp ℝ (ENNReal.ofReal q) ν) :
    weightedPowerDerivL ha_meas ha_bdd hq u u = q * weightedPowerIntegral a q u := by
  rw [weightedPowerDerivL_apply, weightedPowerIntegral_def]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [mul_assoc, pLaplaceVec_real_mul_self hq (u x)]

/-- Continuity of `u ↦ weightedPowerDerivL ha_meas ha_bdd hq u` from `L^q(ν; ℝ)` into its strong
dual for `1 < q`. -/
theorem continuous_weightedPowerDerivL {a : α → ℝ} {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]
    (ha_meas : AEStronglyMeasurable a ν) (ha_bdd : ∃ M ≥ 0, ∀ᵐ x ∂ν, |a x| ≤ M) (hq : 1 < q) :
    Continuous (weightedPowerDerivL ha_meas ha_bdd hq) := by
  let q' := ENNReal.conjExponent (ENNReal.ofReal q)
  let _ : Fact (1 ≤ q') := ⟨ENNReal.HolderConjugate.one_le q' (ENNReal.ofReal q)⟩
  let _ : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
  let aLp : Lp ℝ ∞ ν := (memLp_top_of_ae_abs_bdd ha_meas ha_bdd).toLp a
  have hcont : Continuous (fun u : Lp ℝ (ENNReal.ofReal q) ν ↦
      q • ((ContinuousLinearMap.mul ℝ ℝ).lpPairing ν q' (ENNReal.ofReal q)
        ((ContinuousLinearMap.mul ℝ ℝ).holderL ν ∞ q' q' aLp
          ((memLp_pLaplaceVec hq u).toLp (fun x ↦ pLaplaceVec q (u x)))))) :=
    (((ContinuousLinearMap.mul ℝ ℝ).lpPairing ν q' (ENNReal.ofReal q)).continuous.comp
      (((ContinuousLinearMap.mul ℝ ℝ).holderL ν ∞ q' q' aLp).continuous.comp
        (continuous_toLp_pLaplaceVec hq))).const_smul q
  refine hcont.congr fun u ↦ ?_
  dsimp only [weightedPowerDerivL]
  congr 2
  apply Lp.ext
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := q') aLp
      ((memLp_pLaplaceVec hq u).toLp (fun x ↦ pLaplaceVec q (u x))),
    (memLp_top_of_ae_abs_bdd ha_meas ha_bdd).coeFn_toLp,
    (memLp_pLaplaceVec hq u).coeFn_toLp,
    (memLp_weightedPowerDeriv ha_meas ha_bdd hq u).coeFn_toLp] with x hh ha_ae hu_ae hw_ae
  simp only [ContinuousLinearMap.holderL_apply_apply]
  rw [hh, hw_ae, ContinuousLinearMap.mul_apply', ha_ae, hu_ae, pLaplaceVec_real_eq]

private lemma hasDerivAt_weightedPowerIntegral_line {a : α → ℝ} {q : ℝ}
    [Fact (1 ≤ ENNReal.ofReal q)]
    (ha_meas : AEStronglyMeasurable a ν) (ha_bdd : ∃ M ≥ 0, ∀ᵐ x ∂ν, |a x| ≤ M)
    (hq : 1 < q) (u v : Lp ℝ (ENNReal.ofReal q) ν) :
    HasDerivAt (fun t : ℝ ↦ weightedPowerIntegral a q (u + t • v))
      (weightedPowerDerivL ha_meas ha_bdd hq u v) 0 := by
  obtain ⟨_, hp0, hp_top, _, hq0, hq_top, hθq⟩ := conjExponent_ofReal_props hq
  obtain ⟨M, hM_nn, hM⟩ := ha_bdd
  have hq_pos : 0 < q := zero_lt_one.trans hq
  let F : ℝ → α → ℝ := fun t x ↦ a x * |u x + t * v x| ^ q
  let F' : ℝ → α → ℝ := fun t x ↦ q * (a x * (|u x + t * v x| ^ (q - 2) * (u x + t * v x)) * v x)
  let bound : α → ℝ := fun x ↦ q * M * (|u x| + |v x|) ^ (q - 1) * |v x|
  have hline : (fun t : ℝ ↦ weightedPowerIntegral a q (u + t • v)) =
      fun t : ℝ ↦ ∫ x, F t x ∂ν := funext fun t ↦ by
    rw [weightedPowerIntegral_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add u (t • v), Lp.coeFn_smul t v] with x hx1 hx2
    dsimp only [F, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx1 hx2 ⊢
    rw [hx1, hx2]
  have hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) ν :=
    Eventually.of_forall fun t ↦ ha_meas.mul <|
      (continuous_abs_rpow hq_pos).comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable u).add ((Lp.aestronglyMeasurable v).const_mul t))
  have hF_int : Integrable (F 0) ν := by
    simpa [F] using integrable_weightedPower ha_meas ⟨M, hM_nn, hM⟩ hq u
  have hF'_int0 := (integrable_weightedPowerDeriv ha_meas ⟨M, hM_nn, hM⟩ hq u v).const_mul q
  have hF'_meas : AEStronglyMeasurable (F' 0) ν := by
    simpa [F'] using hF'_int0.aestronglyMeasurable
  have hbound_int : Integrable bound ν := by
    have hsum : MemLp (fun x ↦ ‖u x‖ + ‖v x‖) (ENNReal.ofReal q) ν :=
      (Lp.memLp u).norm.add (Lp.memLp v).norm
    simp_rw [Real.norm_eq_abs] at hsum
    have hrpow : MemLp (fun x ↦ (|u x| + |v x|) ^ (q - 1))
        (ENNReal.conjExponent (ENNReal.ofReal q)) ν := by
      have hm := memLp_comp_of_norm_rpow hp0 hp_top hq0 hq_top (sub_pos.mpr hq) hθq
        (continuous_abs_rpow (sub_pos.mpr hq)) (norm_abs_rpow (q - 1)) hsum
      have habs : ∀ x, |(|u x| + |v x|)| = |u x| + |v x| := fun _ ↦ abs_of_nonneg (by positivity)
      simpa only [habs] using hm
    have hv_abs : MemLp (fun x ↦ |v x|) (ENNReal.ofReal q) ν := by
      simpa only [Real.norm_eq_abs] using (Lp.memLp v).norm
    have hprod : Integrable (fun x ↦ (|u x| + |v x|) ^ (q - 1) * |v x|) ν :=
      memLp_one_iff_integrable.mp <|
        (ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 hrpow hv_abs
    simpa only [bound, mul_assoc] using hprod.const_mul (q * M)
  have hdiff : ∀ᵐ x ∂ν, ∀ t ∈ ball (0 : ℝ) 1, HasDerivAt (F · x) (F' t x) t :=
    Eventually.of_forall fun x t _ ↦
      ((hasDerivAt_abs_rpow_line hq (u x) (v x) t).const_mul (a x)).congr_deriv
        (by dsimp only [F']; ring)
  have hbound : ∀ᵐ x ∂ν, ∀ t ∈ ball (0 : ℝ) 1, ‖F' t x‖ ≤ bound x := by
    filter_upwards [hM] with x hx t ht
    have ht_le : |t| ≤ 1 := (mem_ball_zero_iff.mp ht).le
    rw [Real.norm_eq_abs]
    dsimp only [F', bound]
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hq_pos]
    calc q * (|a x| * |(|u x + t * v x| ^ (q - 2) * (u x + t * v x))| * |v x|)
        ≤ q * (M * (|u x| + |v x|) ^ (q - 1) * |v x|) := by
          gcongr
          exact abs_signed_rpow_le_of_abs_le hq ht_le
      _ = q * M * (|u x| + |v x|) ^ (q - 1) * |v x| := by ring
  rw [hline, weightedPowerDerivL_apply, ← integral_const_mul]
  simpa [F'] using
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds (0 : ℝ) zero_lt_one)
      hF_meas hF_int hF'_meas hbound hbound_int hdiff).2

/-- Fréchet differentiability of `weightedPowerIntegral a q` on `L^q(ν; ℝ)` for `1 < q` and a
bounded measurable weight `a`. -/
theorem hasFDerivAt_weightedPowerIntegral {a : α → ℝ} {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]
    (ha_meas : AEStronglyMeasurable a ν) (ha_bdd : ∃ M ≥ 0, ∀ᵐ x ∂ν, |a x| ≤ M)
    (hq : 1 < q) (u : Lp ℝ (ENNReal.ofReal q) ν) :
    HasFDerivAt (weightedPowerIntegral (ν := ν) a q)
      (weightedPowerDerivL ha_meas ha_bdd hq u) u :=
  hasFDerivAt_of_hasDerivAt_line_and_continuous
    (continuous_weightedPowerDerivL ha_meas ha_bdd hq)
    (hasDerivAt_weightedPowerIntegral_line ha_meas ha_bdd hq) u

/-- `C¹` smoothness of `weightedPowerIntegral a q` on `L^q(ν; ℝ)` for `1 < q` and a bounded
measurable weight `a`. -/
theorem contDiff_one_weightedPowerIntegral {a : α → ℝ} {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]
    (ha_meas : AEStronglyMeasurable a ν) (ha_bdd : ∃ M ≥ 0, ∀ᵐ x ∂ν, |a x| ≤ M) (hq : 1 < q) :
    ContDiff ℝ 1 (weightedPowerIntegral (ν := ν) a q) :=
  contDiff_one_of_hasDerivAt_line_and_continuous
    (continuous_weightedPowerDerivL ha_meas ha_bdd hq)
    (hasDerivAt_weightedPowerIntegral_line ha_meas ha_bdd hq)

end WeightedSinglePower

section CoupledProductPower

variable {α : Type*} [MeasurableSpace α] {ν : Measure α}

/-- The coupled product `(r, s)`-power integral functional
`(u, v) ↦ ∫ x, b x * |u x| ^ r * |v x| ^ s ∂ν` on `L^{r+s}(ν; ℝ) × L^{r+s}(ν; ℝ)`. -/
def coupledPowerIntegral (b : α → ℝ) (r s : ℝ)
    (uv : Lp ℝ (ENNReal.ofReal (r + s)) ν × Lp ℝ (ENNReal.ofReal (r + s)) ν) : ℝ :=
  ∫ x, b x * |uv.1 x| ^ r * |uv.2 x| ^ s ∂ν

/-- Definitional unfolding of `coupledPowerIntegral b r s uv`. -/
theorem coupledPowerIntegral_def (b : α → ℝ) (r s : ℝ)
    (uv : Lp ℝ (ENNReal.ofReal (r + s)) ν × Lp ℝ (ENNReal.ofReal (r + s)) ν) :
    coupledPowerIntegral b r s uv = ∫ x, b x * |uv.1 x| ^ r * |uv.2 x| ^ s ∂ν := by rfl

private lemma holderConjugate_coupled {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ENNReal.HolderConjugate (ENNReal.ofReal ((r + s) / r)) (ENNReal.ofReal ((r + s) / s)) := by
  refine Real.HolderConjugate.ennrealOfReal ⟨?_, by positivity, by positivity⟩; field_simp

private lemma holderTriple_coupled_sum {p₀ α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hsum : α₁ + α₂ = p₀ - 1) :
    ENNReal.HolderTriple (ENNReal.ofReal (p₀ / α₁)) (ENNReal.ofReal (p₀ / α₂))
      (ENNReal.ofReal (p₀ / (p₀ - 1))) := by
  have : 0 < p₀ - 1 := by linarith
  have : 0 < p₀ := by linarith
  refine Real.HolderTriple.ennrealOfReal ⟨?_, by positivity, by positivity⟩
  rw [← hsum]; field_simp

private lemma holderConjugate_coupled_dual {r s : ℝ} (hr : 1 < r) (hs : 1 < s) :
    ENNReal.HolderConjugate (ENNReal.ofReal ((r + s) / (r + s - 1)))
      (ENNReal.ofReal (r + s)) := by
  have : 0 < r + s - 1 := by linarith
  refine Real.HolderConjugate.ennrealOfReal ⟨?_, by positivity, by positivity⟩
  field_simp; ring

/-- Integrability of `x ↦ b x * |uv.1 x| ^ r * |uv.2 x| ^ s` via Hölder's inequality
(`r / (r + s) + s / (r + s) = 1`) for `1 < r`, `1 < s`, and a bounded measurable weight `b`. -/
theorem integrable_coupledPower {b : α → ℝ} {r s : ℝ}
    (hb_meas : AEStronglyMeasurable b ν) (hb_bdd : ∃ M ≥ 0, ∀ᵐ x ∂ν, |b x| ≤ M)
    (hr : 1 < r) (hs : 1 < s)
    (uv : Lp ℝ (ENNReal.ofReal (r + s)) ν × Lp ℝ (ENNReal.ofReal (r + s)) ν) :
    Integrable (fun x ↦ b x * |uv.1 x| ^ r * |uv.2 x| ^ s) ν := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hs0 : 0 < s := zero_lt_one.trans hs
  let _ := holderConjugate_coupled hr0 hs0
  have hu := memLp_abs_rpow (by linarith) hr0 (Lp.memLp uv.1)
  have hv := memLp_abs_rpow (by linarith) hs0 (Lp.memLp uv.2)
  have hprod : Integrable (fun x ↦ |uv.1 x| ^ r * |uv.2 x| ^ s) ν :=
    memLp_one_iff_integrable.mp <| (ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 hu hv
  obtain ⟨M, _, hM⟩ := hb_bdd
  simpa only [ContinuousLinearMap.mul_apply', mul_assoc] using
    (ContinuousLinearMap.mul ℝ ℝ).integrable_of_bilin_of_bdd_left M hb_meas
      (hM.mono fun _ hx ↦ by rwa [Real.norm_eq_abs]) hprod

private lemma continuous_toLp_weighted_bilin_comp {b : α → ℝ} {P Q₁ Q₂ P' : ℝ≥0∞}
    [Fact (1 ≤ P)] [Fact (1 ≤ Q₁)] [Fact (1 ≤ Q₂)] [Fact (1 ≤ P')]
    [ENNReal.HolderTriple Q₁ Q₂ P'] {θ₁ θ₂ : ℝ}
    (hb_meas : AEStronglyMeasurable b ν) (hb_bdd : ∃ M ≥ 0, ∀ᵐ x ∂ν, |b x| ≤ M)
    (hP_top : P ≠ ∞) (hQ₁_top : Q₁ ≠ ∞) (hQ₂_top : Q₂ ≠ ∞)
    (hθ₁_pos : 0 < θ₁) (hθ₂_pos : 0 < θ₂)
    (hθ₁ : θ₁ * Q₁.toReal = P.toReal) (hθ₂ : θ₂ * Q₂.toReal = P.toReal)
    {Φ₁ Φ₂ : ℝ → ℝ} (hΦ₁_cont : Continuous Φ₁) (hΦ₂_cont : Continuous Φ₂)
    (hΦ₁_norm : ∀ ξ : ℝ, ‖Φ₁ ξ‖ = ‖ξ‖ ^ θ₁) (hΦ₂_norm : ∀ ξ : ℝ, ‖Φ₂ ξ‖ = ‖ξ‖ ^ θ₂)
    (hmem : ∀ uv : Lp ℝ P ν × Lp ℝ P ν,
      MemLp (fun x ↦ b x * Φ₁ (uv.1 x) * Φ₂ (uv.2 x)) P' ν) :
    Continuous (fun uv : Lp ℝ P ν × Lp ℝ P ν ↦
      (hmem uv).toLp (fun x ↦ b x * Φ₁ (uv.1 x) * Φ₂ (uv.2 x))) := by
  let _ : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
  have hP0 : P ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ P)).ne'
  have hQ₁0 : Q₁ ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ Q₁)).ne'
  have hQ₂0 : Q₂ ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ Q₂)).ne'
  have hc₁ := continuous_toLp_comp_of_norm_rpow (ν := ν) (p := P) (q := Q₁)
    hP_top hQ₁_top hθ₁_pos hθ₁ hΦ₁_cont hΦ₁_norm
  have hc₂ := continuous_toLp_comp_of_norm_rpow (ν := ν) (p := P) (q := Q₂)
    hP_top hQ₂_top hθ₂_pos hθ₂ hΦ₂_cont hΦ₂_norm
  let bLp : Lp ℝ ∞ ν := (memLp_top_of_ae_abs_bdd hb_meas hb_bdd).toLp b
  have hm₁ (u : Lp ℝ P ν) := memLp_comp_of_norm_rpow hP0 hP_top hQ₁0 hQ₁_top hθ₁_pos hθ₁
    hΦ₁_cont hΦ₁_norm (Lp.memLp u)
  have hm₂ (v : Lp ℝ P ν) := memLp_comp_of_norm_rpow hP0 hP_top hQ₂0 hQ₂_top hθ₂_pos hθ₂
    hΦ₂_cont hΦ₂_norm (Lp.memLp v)
  have hcomp : Continuous (fun uv : Lp ℝ P ν × Lp ℝ P ν ↦
      (ContinuousLinearMap.mul ℝ ℝ).holderL ν ∞ P' P' bLp
        ((ContinuousLinearMap.mul ℝ ℝ).holderL ν Q₁ Q₂ P'
          ((hm₁ uv.1).toLp (fun x ↦ Φ₁ (uv.1 x)))
          ((hm₂ uv.2).toLp (fun x ↦ Φ₂ (uv.2 x))))) :=
    ((ContinuousLinearMap.mul ℝ ℝ).holderL ν ∞ P' P' bLp).continuous.comp
      (((ContinuousLinearMap.mul ℝ ℝ).holderL ν Q₁ Q₂ P').continuous₂.comp
        ((hc₁.comp continuous_fst).prodMk (hc₂.comp continuous_snd)))
  refine hcomp.congr fun uv ↦ Lp.ext ?_
  set f₁ := (hm₁ uv.1).toLp (fun x ↦ Φ₁ (uv.1 x))
  set f₂ := (hm₂ uv.2).toLp (fun x ↦ Φ₂ (uv.2 x))
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := P') bLp
      ((ContinuousLinearMap.mul ℝ ℝ).holder P' f₁ f₂),
    (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := P') f₁ f₂,
    (memLp_top_of_ae_abs_bdd hb_meas hb_bdd).coeFn_toLp,
    (hm₁ uv.1).coeFn_toLp, (hm₂ uv.2).coeFn_toLp, (hmem uv).coeFn_toLp] with
      x hb_mul h12 hb_ae hf₁_ae hf₂_ae hgoal_ae
  simp only [ContinuousLinearMap.holderL_apply_apply]
  rw [hb_mul, hgoal_ae, ContinuousLinearMap.mul_apply', hb_ae, h12,
    ContinuousLinearMap.mul_apply', hf₁_ae, hf₂_ae, mul_assoc]

/-- Dual `L^{(r + s) / (r + s - 1)}(ν)` membership of the first partial coupled flux
`x ↦ b x * (|uv.1 x| ^ (r - 2) * uv.1 x) * |uv.2 x| ^ s` for `1 < r`, `1 < s`. -/
theorem memLp_coupledPowerDeriv_fst {b : α → ℝ} {r s : ℝ}
    (hb_meas : AEStronglyMeasurable b ν) (hb_bdd : ∃ M ≥ 0, ∀ᵐ x ∂ν, |b x| ≤ M)
    (hr : 1 < r) (hs : 1 < s)
    (uv : Lp ℝ (ENNReal.ofReal (r + s)) ν × Lp ℝ (ENNReal.ofReal (r + s)) ν) :
    MemLp (fun x ↦ b x * (|uv.1 x| ^ (r - 2) * uv.1 x) * |uv.2 x| ^ s)
      (ENNReal.ofReal ((r + s) / (r + s - 1))) ν := by
  let P' := ENNReal.ofReal ((r + s) / (r + s - 1))
  let _ := holderTriple_coupled_sum (p₀ := r + s) (sub_pos.mpr hr) (zero_lt_one.trans hs) (by ring)
  have hu := memLp_signed_rpow (by linarith) hr (Lp.memLp uv.1)
  have hv := memLp_abs_rpow (by linarith) (zero_lt_one.trans hs) (Lp.memLp uv.2)
  have hprod := (ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin P' hu hv
  simpa only [ContinuousLinearMap.mul_apply', mul_assoc] using
    (ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin P' (memLp_top_of_ae_abs_bdd hb_meas hb_bdd) hprod

/-- Dual `L^{(r + s) / (r + s - 1)}(ν)` membership of the second partial coupled flux
`x ↦ b x * |uv.1 x| ^ r * (|uv.2 x| ^ (s - 2) * uv.2 x)` for `1 < r`, `1 < s`. -/
theorem memLp_coupledPowerDeriv_snd {b : α → ℝ} {r s : ℝ}
    (hb_meas : AEStronglyMeasurable b ν) (hb_bdd : ∃ M ≥ 0, ∀ᵐ x ∂ν, |b x| ≤ M)
    (hr : 1 < r) (hs : 1 < s)
    (uv : Lp ℝ (ENNReal.ofReal (r + s)) ν × Lp ℝ (ENNReal.ofReal (r + s)) ν) :
    MemLp (fun x ↦ b x * |uv.1 x| ^ r * (|uv.2 x| ^ (s - 2) * uv.2 x))
      (ENNReal.ofReal ((r + s) / (r + s - 1))) ν := by
  let P' := ENNReal.ofReal ((r + s) / (r + s - 1))
  let _ := holderTriple_coupled_sum (p₀ := r + s) (zero_lt_one.trans hr) (sub_pos.mpr hs) (by ring)
  have hu := memLp_abs_rpow (by linarith) (zero_lt_one.trans hr) (Lp.memLp uv.1)
  have hv := memLp_signed_rpow (by linarith) hs (Lp.memLp uv.2)
  have hprod := (ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin P' hu hv
  simpa only [ContinuousLinearMap.mul_apply', mul_assoc] using
    (ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin P' (memLp_top_of_ae_abs_bdd hb_meas hb_bdd) hprod

/-- Vitali–Krasnoselskii `L^{(r + s) / (r + s - 1)}(ν)` continuity of the first partial coupled
flux `uv ↦ b * (|uv.1| ^ (r - 2) * uv.1) * |uv.2| ^ s` for `1 < r`, `1 < s`. -/
theorem continuous_toLp_coupledPowerDeriv_fst {b : α → ℝ} {r s : ℝ}
    [Fact (1 ≤ ENNReal.ofReal (r + s))] [Fact (1 ≤ ENNReal.ofReal ((r + s) / (r + s - 1)))]
    (hb_meas : AEStronglyMeasurable b ν) (hb_bdd : ∃ M ≥ 0, ∀ᵐ x ∂ν, |b x| ≤ M)
    (hr : 1 < r) (hs : 1 < s) :
    Continuous (fun uv : Lp ℝ (ENNReal.ofReal (r + s)) ν × Lp ℝ (ENNReal.ofReal (r + s)) ν ↦
      (memLp_coupledPowerDeriv_fst hb_meas hb_bdd hr hs uv).toLp
        (fun x ↦ b x * (|uv.1 x| ^ (r - 2) * uv.1 x) * |uv.2 x| ^ s)) := by
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hs0 : 0 < s := zero_lt_one.trans hs
  let _ : Fact (1 ≤ ENNReal.ofReal ((r + s) / (r - 1))) :=
    ⟨by rw [ENNReal.one_le_ofReal, le_div_iff₀ hr1]; linarith⟩
  let _ : Fact (1 ≤ ENNReal.ofReal ((r + s) / s)) :=
    ⟨by rw [ENNReal.one_le_ofReal, le_div_iff₀ hs0]; linarith⟩
  let _ := holderTriple_coupled_sum (p₀ := r + s) hr1 hs0 (by ring)
  have hθ₁ : (r - 1) * (ENNReal.ofReal ((r + s) / (r - 1))).toReal =
      (ENNReal.ofReal (r + s)).toReal := by
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
      mul_div_cancel₀ _ hr1.ne']
  have hθ₂ : s * (ENNReal.ofReal ((r + s) / s)).toReal = (ENNReal.ofReal (r + s)).toReal := by
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
      mul_div_cancel₀ _ hs0.ne']
  have hmem : ∀ uv : Lp ℝ (ENNReal.ofReal (r + s)) ν × Lp ℝ (ENNReal.ofReal (r + s)) ν,
      MemLp (fun x ↦ b x * pLaplaceVec r (uv.1 x) * |uv.2 x| ^ s)
        (ENNReal.ofReal ((r + s) / (r + s - 1))) ν := fun uv ↦ by
    simpa only [pLaplaceVec_real_eq] using memLp_coupledPowerDeriv_fst hb_meas hb_bdd hr hs uv
  refine (continuous_toLp_weighted_bilin_comp hb_meas hb_bdd ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hr1 hs0 hθ₁ hθ₂ (continuous_pLaplaceVec hr)
    (continuous_abs_rpow hs0) (norm_pLaplaceVec hr) (norm_abs_rpow s) hmem).congr fun uv ↦
      Lp.ext ?_
  filter_upwards [(hmem uv).coeFn_toLp,
    (memLp_coupledPowerDeriv_fst hb_meas hb_bdd hr hs uv).coeFn_toLp] with x hx₁ hx₂
  rw [hx₁, hx₂, pLaplaceVec_real_eq]

/-- Vitali–Krasnoselskii `L^{(r + s) / (r + s - 1)}(ν)` continuity of the second partial coupled
flux `uv ↦ b * |uv.1| ^ r * (|uv.2| ^ (s - 2) * uv.2)` for `1 < r`, `1 < s`. -/
theorem continuous_toLp_coupledPowerDeriv_snd {b : α → ℝ} {r s : ℝ}
    [Fact (1 ≤ ENNReal.ofReal (r + s))] [Fact (1 ≤ ENNReal.ofReal ((r + s) / (r + s - 1)))]
    (hb_meas : AEStronglyMeasurable b ν) (hb_bdd : ∃ M ≥ 0, ∀ᵐ x ∂ν, |b x| ≤ M)
    (hr : 1 < r) (hs : 1 < s) :
    Continuous (fun uv : Lp ℝ (ENNReal.ofReal (r + s)) ν × Lp ℝ (ENNReal.ofReal (r + s)) ν ↦
      (memLp_coupledPowerDeriv_snd hb_meas hb_bdd hr hs uv).toLp
        (fun x ↦ b x * |uv.1 x| ^ r * (|uv.2 x| ^ (s - 2) * uv.2 x))) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hs1 : 0 < s - 1 := sub_pos.mpr hs
  let _ : Fact (1 ≤ ENNReal.ofReal ((r + s) / r)) :=
    ⟨by rw [ENNReal.one_le_ofReal, le_div_iff₀ hr0]; linarith⟩
  let _ : Fact (1 ≤ ENNReal.ofReal ((r + s) / (s - 1))) :=
    ⟨by rw [ENNReal.one_le_ofReal, le_div_iff₀ hs1]; linarith⟩
  let _ := holderTriple_coupled_sum (p₀ := r + s) hr0 hs1 (by ring)
  have hθ₁ : r * (ENNReal.ofReal ((r + s) / r)).toReal = (ENNReal.ofReal (r + s)).toReal := by
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
      mul_div_cancel₀ _ hr0.ne']
  have hθ₂ : (s - 1) * (ENNReal.ofReal ((r + s) / (s - 1))).toReal =
      (ENNReal.ofReal (r + s)).toReal := by
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
      mul_div_cancel₀ _ hs1.ne']
  have hmem : ∀ uv : Lp ℝ (ENNReal.ofReal (r + s)) ν × Lp ℝ (ENNReal.ofReal (r + s)) ν,
      MemLp (fun x ↦ b x * |uv.1 x| ^ r * pLaplaceVec s (uv.2 x))
        (ENNReal.ofReal ((r + s) / (r + s - 1))) ν := fun uv ↦ by
    simpa only [pLaplaceVec_real_eq] using memLp_coupledPowerDeriv_snd hb_meas hb_bdd hr hs uv
  refine (continuous_toLp_weighted_bilin_comp hb_meas hb_bdd ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hr0 hs1 hθ₁ hθ₂ (continuous_abs_rpow hr0)
    (continuous_pLaplaceVec hs) (norm_abs_rpow r) (norm_pLaplaceVec hs) hmem).congr fun uv ↦
      Lp.ext ?_
  filter_upwards [(hmem uv).coeFn_toLp,
    (memLp_coupledPowerDeriv_snd hb_meas hb_bdd hr hs uv).coeFn_toLp] with x hx₁ hx₂
  rw [hx₁, hx₂, pLaplaceVec_real_eq]

/-- Integrability of the first partial coupled derivative integrand
`x ↦ b x * (|uv.1 x| ^ (r - 2) * uv.1 x) * |uv.2 x| ^ s * w.1 x` via three-factor Hölder
(`(r - 1) / (r + s) + s / (r + s) + 1 / (r + s) = 1`) for `1 < r`, `1 < s`. -/
theorem integrable_coupledPowerDeriv_fst {b : α → ℝ} {r s : ℝ}
    (hb_meas : AEStronglyMeasurable b ν) (hb_bdd : ∃ M ≥ 0, ∀ᵐ x ∂ν, |b x| ≤ M)
    (hr : 1 < r) (hs : 1 < s)
    (uv w : Lp ℝ (ENNReal.ofReal (r + s)) ν × Lp ℝ (ENNReal.ofReal (r + s)) ν) :
    Integrable (fun x ↦ b x * (|uv.1 x| ^ (r - 2) * uv.1 x) * |uv.2 x| ^ s * w.1 x) ν := by
  let _ := holderConjugate_coupled_dual hr hs
  exact memLp_one_iff_integrable.mp <| (ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1
    (memLp_coupledPowerDeriv_fst hb_meas hb_bdd hr hs uv) (Lp.memLp w.1)

/-- Integrability of the second partial coupled derivative integrand
`x ↦ b x * |uv.1 x| ^ r * (|uv.2 x| ^ (s - 2) * uv.2 x) * w.2 x` via three-factor Hölder
(`r / (r + s) + (s - 1) / (r + s) + 1 / (r + s) = 1`) for `1 < r`, `1 < s`. -/
theorem integrable_coupledPowerDeriv_snd {b : α → ℝ} {r s : ℝ}
    (hb_meas : AEStronglyMeasurable b ν) (hb_bdd : ∃ M ≥ 0, ∀ᵐ x ∂ν, |b x| ≤ M)
    (hr : 1 < r) (hs : 1 < s)
    (uv w : Lp ℝ (ENNReal.ofReal (r + s)) ν × Lp ℝ (ENNReal.ofReal (r + s)) ν) :
    Integrable (fun x ↦ b x * |uv.1 x| ^ r * (|uv.2 x| ^ (s - 2) * uv.2 x) * w.2 x) ν := by
  let _ := holderConjugate_coupled_dual hr hs
  exact memLp_one_iff_integrable.mp <| (ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1
    (memLp_coupledPowerDeriv_snd hb_meas hb_bdd hr hs uv) (Lp.memLp w.2)

/-- Bundled continuous linear Fréchet derivative of `coupledPowerIntegral b r s` at `uv` on
`L^{r+s}(ν; ℝ) × L^{r+s}(ν; ℝ)` for `1 < r`, `1 < s`. -/
def coupledPowerDerivL {b : α → ℝ} {r s : ℝ} [Fact (1 ≤ ENNReal.ofReal (r + s))]
    (hb_meas : AEStronglyMeasurable b ν) (hb_bdd : ∃ M ≥ 0, ∀ᵐ x ∂ν, |b x| ≤ M)
    (hr : 1 < r) (hs : 1 < s)
    (uv : Lp ℝ (ENNReal.ofReal (r + s)) ν × Lp ℝ (ENNReal.ofReal (r + s)) ν) :
    (Lp ℝ (ENNReal.ofReal (r + s)) ν × Lp ℝ (ENNReal.ofReal (r + s)) ν) →L[ℝ] ℝ :=
  let P := ENNReal.ofReal (r + s)
  let P' := ENNReal.ofReal ((r + s) / (r + s - 1))
  let _ : Fact (1 ≤ P') := ⟨by
    rw [ENNReal.one_le_ofReal, le_div_iff₀ (by linarith : 0 < r + s - 1)]; linarith⟩
  let _ : ENNReal.HolderConjugate P' P := Real.HolderConjugate.ennrealOfReal
    ⟨by have : 0 < r + s - 1 := by linarith
        field_simp; ring, div_pos (by linarith) (by linarith), by linarith⟩
  r • (((ContinuousLinearMap.mul ℝ ℝ).lpPairing ν P' P
        ((memLp_coupledPowerDeriv_fst hb_meas hb_bdd hr hs uv).toLp _)).comp
        (ContinuousLinearMap.fst ℝ (Lp ℝ P ν) (Lp ℝ P ν))) +
    s • (((ContinuousLinearMap.mul ℝ ℝ).lpPairing ν P' P
          ((memLp_coupledPowerDeriv_snd hb_meas hb_bdd hr hs uv).toLp _)).comp
          (ContinuousLinearMap.snd ℝ (Lp ℝ P ν) (Lp ℝ P ν)))

/-- Definitional unfolding of `coupledPowerDerivL`. -/
theorem coupledPowerDerivL_def {b : α → ℝ} {r s : ℝ} [Fact (1 ≤ ENNReal.ofReal (r + s))]
    (hb_meas : AEStronglyMeasurable b ν) (hb_bdd : ∃ M ≥ 0, ∀ᵐ x ∂ν, |b x| ≤ M)
    (hr : 1 < r) (hs : 1 < s)
    (uv : Lp ℝ (ENNReal.ofReal (r + s)) ν × Lp ℝ (ENNReal.ofReal (r + s)) ν) :
    coupledPowerDerivL hb_meas hb_bdd hr hs uv =
      let P := ENNReal.ofReal (r + s)
      let P' := ENNReal.ofReal ((r + s) / (r + s - 1))
      let _ : Fact (1 ≤ P') := ⟨by
        rw [ENNReal.one_le_ofReal, le_div_iff₀ (by linarith : 0 < r + s - 1)]; linarith⟩
      let _ : ENNReal.HolderConjugate P' P := Real.HolderConjugate.ennrealOfReal
        ⟨by have : 0 < r + s - 1 := by linarith
            field_simp; ring, div_pos (by linarith) (by linarith), by linarith⟩
      r • (((ContinuousLinearMap.mul ℝ ℝ).lpPairing ν P' P
            ((memLp_coupledPowerDeriv_fst hb_meas hb_bdd hr hs uv).toLp _)).comp
            (ContinuousLinearMap.fst ℝ (Lp ℝ P ν) (Lp ℝ P ν))) +
        s • (((ContinuousLinearMap.mul ℝ ℝ).lpPairing ν P' P
              ((memLp_coupledPowerDeriv_snd hb_meas hb_bdd hr hs uv).toLp _)).comp
              (ContinuousLinearMap.snd ℝ (Lp ℝ P ν) (Lp ℝ P ν))) := by rfl

@[simp, grind =] theorem coupledPowerDerivL_apply {b : α → ℝ} {r s : ℝ}
    [Fact (1 ≤ ENNReal.ofReal (r + s))]
    (hb_meas : AEStronglyMeasurable b ν) (hb_bdd : ∃ M ≥ 0, ∀ᵐ x ∂ν, |b x| ≤ M)
    (hr : 1 < r) (hs : 1 < s)
    (uv w : Lp ℝ (ENNReal.ofReal (r + s)) ν × Lp ℝ (ENNReal.ofReal (r + s)) ν) :
    coupledPowerDerivL hb_meas hb_bdd hr hs uv w =
      r * ∫ x, b x * (|uv.1 x| ^ (r - 2) * uv.1 x) * |uv.2 x| ^ s * w.1 x ∂ν +
        s * ∫ x, b x * |uv.1 x| ^ r * (|uv.2 x| ^ (s - 2) * uv.2 x) * w.2 x ∂ν := by
  let P := ENNReal.ofReal (r + s)
  let P' := ENNReal.ofReal ((r + s) / (r + s - 1))
  let _ : Fact (1 ≤ P') := ⟨by
    rw [ENNReal.one_le_ofReal, le_div_iff₀ (by linarith : 0 < r + s - 1)]; linarith⟩
  let _ : ENNReal.HolderConjugate P' P := holderConjugate_coupled_dual hr hs
  simp only [coupledPowerDerivL, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.lpPairing_eq_integral, ContinuousLinearMap.mul_apply', smul_eq_mul]
  congr 2
  · exact integral_congr_ae ((memLp_coupledPowerDeriv_fst hb_meas hb_bdd hr hs uv).coeFn_toLp.mono
      fun x hx ↦ by dsimp only; rw [hx])
  · exact integral_congr_ae ((memLp_coupledPowerDeriv_snd hb_meas hb_bdd hr hs uv).coeFn_toLp.mono
      fun x hx ↦ by dsimp only; rw [hx])

/-- Euler homogeneity identity `coupledPowerDerivL hb_meas hb_bdd hr hs uv uv =
(r + s) * coupledPowerIntegral b r s uv` for `1 < r`, `1 < s`. -/
theorem coupledPowerDerivL_self {b : α → ℝ} {r s : ℝ} [Fact (1 ≤ ENNReal.ofReal (r + s))]
    (hb_meas : AEStronglyMeasurable b ν) (hb_bdd : ∃ M ≥ 0, ∀ᵐ x ∂ν, |b x| ≤ M)
    (hr : 1 < r) (hs : 1 < s)
    (uv : Lp ℝ (ENNReal.ofReal (r + s)) ν × Lp ℝ (ENNReal.ofReal (r + s)) ν) :
    coupledPowerDerivL hb_meas hb_bdd hr hs uv uv = (r + s) * coupledPowerIntegral b r s uv := by
  rw [coupledPowerDerivL_apply, coupledPowerIntegral_def]
  have h₁ : (∫ x, b x * (|uv.1 x| ^ (r - 2) * uv.1 x) * |uv.2 x| ^ s * uv.1 x ∂ν) =
      ∫ x, b x * |uv.1 x| ^ r * |uv.2 x| ^ s ∂ν :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [← pLaplaceVec_real_mul_self hr (uv.1 x)]; ring)
  have h₂ : (∫ x, b x * |uv.1 x| ^ r * (|uv.2 x| ^ (s - 2) * uv.2 x) * uv.2 x ∂ν) =
      ∫ x, b x * |uv.1 x| ^ r * |uv.2 x| ^ s ∂ν :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [← pLaplaceVec_real_mul_self hs (uv.2 x)]; ring)
  rw [h₁, h₂]; ring

/-- Continuity of `uv ↦ coupledPowerDerivL hb_meas hb_bdd hr hs uv` from
`L^{r+s}(ν; ℝ) × L^{r+s}(ν; ℝ)` into its strong dual for `1 < r`, `1 < s`. -/
theorem continuous_coupledPowerDerivL {b : α → ℝ} {r s : ℝ} [Fact (1 ≤ ENNReal.ofReal (r + s))]
    (hb_meas : AEStronglyMeasurable b ν) (hb_bdd : ∃ M ≥ 0, ∀ᵐ x ∂ν, |b x| ≤ M)
    (hr : 1 < r) (hs : 1 < s) :
    Continuous (coupledPowerDerivL hb_meas hb_bdd hr hs) := by
  let P := ENNReal.ofReal (r + s)
  let P' := ENNReal.ofReal ((r + s) / (r + s - 1))
  let _ : Fact (1 ≤ P') := ⟨by
    rw [ENNReal.one_le_ofReal, le_div_iff₀ (by linarith : 0 < r + s - 1)]; linarith⟩
  let _ : ENNReal.HolderConjugate P' P := holderConjugate_coupled_dual hr hs
  let preFst : (Lp ℝ P ν →L[ℝ] ℝ) →L[ℝ] (Lp ℝ P ν × Lp ℝ P ν) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ (Lp ℝ P ν) (Lp ℝ P ν)).precomp ℝ
  let preSnd : (Lp ℝ P ν →L[ℝ] ℝ) →L[ℝ] (Lp ℝ P ν × Lp ℝ P ν) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (Lp ℝ P ν) (Lp ℝ P ν)).precomp ℝ
  let fstCLM : Lp ℝ P' ν →L[ℝ] (Lp ℝ P ν × Lp ℝ P ν) →L[ℝ] ℝ :=
    preFst.comp ((ContinuousLinearMap.mul ℝ ℝ).lpPairing ν P' P)
  let sndCLM : Lp ℝ P' ν →L[ℝ] (Lp ℝ P ν × Lp ℝ P ν) →L[ℝ] ℝ :=
    preSnd.comp ((ContinuousLinearMap.mul ℝ ℝ).lpPairing ν P' P)
  exact ((fstCLM.continuous.comp
      (continuous_toLp_coupledPowerDeriv_fst hb_meas hb_bdd hr hs)).const_smul r).add
    ((sndCLM.continuous.comp
      (continuous_toLp_coupledPowerDeriv_snd hb_meas hb_bdd hr hs)).const_smul s)

private lemma integrable_triple_abs_rpow {p₀ α₁ α₂ : ℝ} (hp₁ : 0 < p₀ - 1)
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hsum : α₁ + α₂ = p₀ - 1)
    (u z v w : Lp ℝ (ENNReal.ofReal p₀) ν) :
    Integrable (fun x ↦ (|u x| + |z x|) ^ α₁ * (|v x| + |w x|) ^ α₂ * |z x|) ν := by
  have hp₀ : 1 ≤ p₀ := by linarith
  let P' := ENNReal.ofReal (p₀ / (p₀ - 1))
  let _ : ENNReal.HolderConjugate P' (ENNReal.ofReal p₀) := Real.HolderConjugate.ennrealOfReal
    ⟨by
      have : 0 < p₀ := by linarith
      field_simp; ring,
      div_pos (by linarith) hp₁, by linarith⟩
  let _ := holderTriple_coupled_sum hα₁ hα₂ hsum
  have hsum₁ : MemLp (fun x ↦ ‖u x‖ + ‖z x‖) (ENNReal.ofReal p₀) ν :=
    (Lp.memLp u).norm.add (Lp.memLp z).norm
  have hsum₂ : MemLp (fun x ↦ ‖v x‖ + ‖w x‖) (ENNReal.ofReal p₀) ν :=
    (Lp.memLp v).norm.add (Lp.memLp w).norm
  simp_rw [Real.norm_eq_abs] at hsum₁ hsum₂
  have h₁ : ∀ x, |(|u x| + |z x|)| = |u x| + |z x| := fun _ ↦ abs_of_nonneg (by positivity)
  have h₂ : ∀ x, |(|v x| + |w x|)| = |v x| + |w x| := fun _ ↦ abs_of_nonneg (by positivity)
  have hm₁ : MemLp (fun x ↦ (|u x| + |z x|) ^ α₁) (ENNReal.ofReal (p₀ / α₁)) ν := by
    simpa only [h₁] using memLp_abs_rpow hp₀ hα₁ hsum₁
  have hm₂ : MemLp (fun x ↦ (|v x| + |w x|) ^ α₂) (ENNReal.ofReal (p₀ / α₂)) ν := by
    simpa only [h₂] using memLp_abs_rpow hp₀ hα₂ hsum₂
  have hz : MemLp (fun x ↦ |z x|) (ENNReal.ofReal p₀) ν := by
    simpa only [Real.norm_eq_abs] using (Lp.memLp z).norm
  exact memLp_one_iff_integrable.mp <| (ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1
    ((ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin P' hm₁ hm₂) hz

private lemma hasDerivAt_coupledPowerIntegral_line {b : α → ℝ} {r s : ℝ}
    [Fact (1 ≤ ENNReal.ofReal (r + s))]
    (hb_meas : AEStronglyMeasurable b ν) (hb_bdd : ∃ M ≥ 0, ∀ᵐ x ∂ν, |b x| ≤ M)
    (hr : 1 < r) (hs : 1 < s)
    (uv w : Lp ℝ (ENNReal.ofReal (r + s)) ν × Lp ℝ (ENNReal.ofReal (r + s)) ν) :
    HasDerivAt (fun t : ℝ ↦ coupledPowerIntegral b r s (uv + t • w))
      (coupledPowerDerivL hb_meas hb_bdd hr hs uv w) 0 := by
  obtain ⟨M, hM_nn, hM⟩ := hb_bdd
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hs_pos : 0 < s := zero_lt_one.trans hs
  let F : ℝ → α → ℝ := fun t x ↦ b x * |uv.1 x + t * w.1 x| ^ r * |uv.2 x + t * w.2 x| ^ s
  let F' : ℝ → α → ℝ := fun t x ↦
    r * (b x * (|uv.1 x + t * w.1 x| ^ (r - 2) * (uv.1 x + t * w.1 x)) *
      |uv.2 x + t * w.2 x| ^ s * w.1 x) +
      s * (b x * |uv.1 x + t * w.1 x| ^ r *
        (|uv.2 x + t * w.2 x| ^ (s - 2) * (uv.2 x + t * w.2 x)) * w.2 x)
  let bound : α → ℝ := fun x ↦
    r * M * ((|uv.1 x| + |w.1 x|) ^ (r - 1) * (|uv.2 x| + |w.2 x|) ^ s * |w.1 x|) +
      s * M * ((|uv.1 x| + |w.1 x|) ^ r * (|uv.2 x| + |w.2 x|) ^ (s - 1) * |w.2 x|)
  have hline : (fun t : ℝ ↦ coupledPowerIntegral b r s (uv + t • w)) =
      fun t : ℝ ↦ ∫ x, F t x ∂ν := funext fun t ↦ by
    rw [coupledPowerIntegral_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add uv.1 (t • w.1), Lp.coeFn_smul t w.1,
      Lp.coeFn_add uv.2 (t • w.2), Lp.coeFn_smul t w.2] with x hu1 hu2 hv1 hv2
    dsimp only [F, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu1 hu2 hv1 hv2 ⊢
    rw [hu1, hu2, hv1, hv2]
  have hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) ν :=
    Eventually.of_forall fun t ↦
      (hb_meas.mul <| (continuous_abs_rpow hr_pos).comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable uv.1).add ((Lp.aestronglyMeasurable w.1).const_mul t))).mul <|
        (continuous_abs_rpow hs_pos).comp_aestronglyMeasurable
          ((Lp.aestronglyMeasurable uv.2).add ((Lp.aestronglyMeasurable w.2).const_mul t))
  have hF_int : Integrable (F 0) ν := by
    simpa [F] using integrable_coupledPower hb_meas ⟨M, hM_nn, hM⟩ hr hs uv
  have h₁ := (integrable_coupledPowerDeriv_fst hb_meas ⟨M, hM_nn, hM⟩ hr hs uv w).const_mul r
  have h₂ := (integrable_coupledPowerDeriv_snd hb_meas ⟨M, hM_nn, hM⟩ hr hs uv w).const_mul s
  have hF'_int0 : Integrable (F' 0) ν :=
    (h₁.add h₂).congr (Eventually.of_forall fun x ↦ by simp [F'])
  have hbound_int : Integrable bound ν := by
    have hint₁ := integrable_triple_abs_rpow (p₀ := r + s) (by linarith) (sub_pos.mpr hr)
      hs_pos (by ring) uv.1 w.1 uv.2 w.2
    have hint₂_swap := integrable_triple_abs_rpow (p₀ := r + s) (by linarith) (sub_pos.mpr hs)
      hr_pos (by ring) uv.2 w.2 uv.1 w.1
    have hint₂ : Integrable
        (fun x ↦ (|uv.1 x| + |w.1 x|) ^ r * (|uv.2 x| + |w.2 x|) ^ (s - 1) * |w.2 x|) ν :=
      hint₂_swap.congr (Eventually.of_forall fun x ↦ by dsimp only; ring)
    exact (hint₁.const_mul (r * M)).add (hint₂.const_mul (s * M))
  have hdiff : ∀ᵐ x ∂ν, ∀ t ∈ ball (0 : ℝ) 1, HasDerivAt (F · x) (F' t x) t :=
    Eventually.of_forall fun x t _ ↦ by
      have hd₁ := hasDerivAt_abs_rpow_line hr (uv.1 x) (w.1 x) t
      have hd₂ := hasDerivAt_abs_rpow_line hs (uv.2 x) (w.2 x) t
      exact (((hd₁.const_mul (b x)).mul hd₂).congr_of_eventuallyEq
        (Eventually.of_forall fun τ ↦ by dsimp only [F, Pi.mul_apply])).congr_deriv
          (by dsimp only [F']; ring)
  have hbound : ∀ᵐ x ∂ν, ∀ t ∈ ball (0 : ℝ) 1, ‖F' t x‖ ≤ bound x := by
    filter_upwards [hM] with x hx t ht
    have ht_le : |t| ≤ 1 := (mem_ball_zero_iff.mp ht).le
    rw [Real.norm_eq_abs]; dsimp only [F', bound]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hr_pos,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) s)]
      calc r * (|b x| * |(|uv.1 x + t * w.1 x| ^ (r - 2) * (uv.1 x + t * w.1 x))| *
              |uv.2 x + t * w.2 x| ^ s * |w.1 x|)
          ≤ r * (M * (|uv.1 x| + |w.1 x|) ^ (r - 1) * (|uv.2 x| + |w.2 x|) ^ s * |w.1 x|) := by
            gcongr
            · exact abs_signed_rpow_le_of_abs_le hr ht_le
            · exact abs_add_mul_le_of_abs_le ht_le
        _ = _ := by ring
    · rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hs_pos,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]
      calc s * (|b x| * |uv.1 x + t * w.1 x| ^ r *
              |(|uv.2 x + t * w.2 x| ^ (s - 2) * (uv.2 x + t * w.2 x))| * |w.2 x|)
          ≤ s * (M * (|uv.1 x| + |w.1 x|) ^ r * (|uv.2 x| + |w.2 x|) ^ (s - 1) * |w.2 x|) := by
            gcongr
            · exact abs_add_mul_le_of_abs_le ht_le
            · exact abs_signed_rpow_le_of_abs_le hs ht_le
        _ = _ := by ring
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (ball_mem_nhds (0 : ℝ) zero_lt_one) hF_meas hF_int hF'_int0.aestronglyMeasurable
    hbound hbound_int hdiff).2
  rw [hline, coupledPowerDerivL_apply]
  have hint_eq : ∫ x, F' 0 x ∂ν =
      r * ∫ x, b x * (|uv.1 x| ^ (r - 2) * uv.1 x) * |uv.2 x| ^ s * w.1 x ∂ν +
        s * ∫ x, b x * |uv.1 x| ^ r * (|uv.2 x| ^ (s - 2) * uv.2 x) * w.2 x ∂ν := by
    have hF'0 : F' 0 = fun x ↦
        r * (b x * (|uv.1 x| ^ (r - 2) * uv.1 x) * |uv.2 x| ^ s * w.1 x) +
          s * (b x * |uv.1 x| ^ r * (|uv.2 x| ^ (s - 2) * uv.2 x) * w.2 x) := by
      funext x; simp [F']
    rw [hF'0, integral_add h₁ h₂, integral_const_mul, integral_const_mul]
  rwa [← hint_eq]

/-- Fréchet differentiability of `coupledPowerIntegral b r s` on
`L^{r+s}(ν; ℝ) × L^{r+s}(ν; ℝ)` for `1 < r`, `1 < s` and a bounded measurable weight `b`. -/
theorem hasFDerivAt_coupledPowerIntegral {b : α → ℝ} {r s : ℝ}
    [Fact (1 ≤ ENNReal.ofReal (r + s))]
    (hb_meas : AEStronglyMeasurable b ν) (hb_bdd : ∃ M ≥ 0, ∀ᵐ x ∂ν, |b x| ≤ M)
    (hr : 1 < r) (hs : 1 < s)
    (uv : Lp ℝ (ENNReal.ofReal (r + s)) ν × Lp ℝ (ENNReal.ofReal (r + s)) ν) :
    HasFDerivAt (coupledPowerIntegral (ν := ν) b r s)
      (coupledPowerDerivL hb_meas hb_bdd hr hs uv) uv :=
  hasFDerivAt_of_hasDerivAt_line_and_continuous
    (continuous_coupledPowerDerivL hb_meas hb_bdd hr hs)
    (hasDerivAt_coupledPowerIntegral_line hb_meas hb_bdd hr hs) uv

/-- `C¹` smoothness of `coupledPowerIntegral b r s` on `L^{r+s}(ν; ℝ) × L^{r+s}(ν; ℝ)` for
`1 < r`, `1 < s` and a bounded measurable weight `b`. -/
theorem contDiff_one_coupledPowerIntegral {b : α → ℝ} {r s : ℝ}
    [Fact (1 ≤ ENNReal.ofReal (r + s))]
    (hb_meas : AEStronglyMeasurable b ν) (hb_bdd : ∃ M ≥ 0, ∀ᵐ x ∂ν, |b x| ≤ M)
    (hr : 1 < r) (hs : 1 < s) :
    ContDiff ℝ 1 (coupledPowerIntegral (ν := ν) b r s) :=
  contDiff_one_of_hasDerivAt_line_and_continuous
    (continuous_coupledPowerDerivL hb_meas hb_bdd hr hs)
    (hasDerivAt_coupledPowerIntegral_line hb_meas hb_bdd hr hs)

end CoupledProductPower

/-! ### Abstract Nehari multiplier and quantitative Ekeland ray-projection estimates -/

section NehariMultiplier

private lemma hasDerivAt_nehari_ray {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ψ : W → ℝ} {w₀ : W} (hψ_diff : DifferentiableAt ℝ ψ w₀) (Φ : W) (c : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ψ ((1 + c * s) • (w₀ + s • Φ)))
      (c * fderiv ℝ ψ w₀ w₀ + fderiv ℝ ψ w₀ Φ) 0 := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 + c * s) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c).const_add 1
  have h2 : HasDerivAt (fun s : ℝ ↦ w₀ + s • Φ) Φ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Φ).const_add w₀
  have hcurve : HasDerivAt (fun s : ℝ ↦ (1 + c * s) • (w₀ + s • Φ)) (c • w₀ + Φ) 0 := by
    refine ((h1.smul h2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    simp [one_smul, zero_smul, add_comm]
  have hψ_at : HasFDerivAt ψ (fderiv ℝ ψ w₀) ((1 + c * (0 : ℝ)) • (w₀ + (0 : ℝ) • Φ)) := by
    simpa using hψ_diff.hasFDerivAt
  refine ((hψ_at.comp_hasDerivAt (0 : ℝ) hcurve).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  simp [map_add, map_smul, smul_eq_mul]

private lemma exists_nehari_ray_root_eventually {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {ψ : W → ℝ} {w₀ : W} (hψ_diff : DifferentiableAt ℝ ψ w₀)
    (hψ_cont : Continuous ψ) (hψ₀ : ψ w₀ = 0) (hψ' : fderiv ℝ ψ w₀ w₀ ≠ 0)
    (Φ : W) {η : ℝ} (hη : 0 < η) :
    let a := fderiv ℝ ψ w₀ w₀
    let b := fderiv ℝ ψ w₀ Φ
    ∃ s₀ > 0, ∀ s : ℝ, 0 < s → s < s₀ →
      ∃ c ∈ Icc (-b / a - η) (-b / a + η), ψ ((1 + c * s) • (w₀ + s • Φ)) = 0 := by
  intro a b
  let c₁ := -b / a - η
  let c₂ := -b / a + η
  have hhalf_pos : 0 < η * |a| / 2 := by have := abs_pos.mpr hψ'; positivity
  have hd₁ : HasDerivAt (fun s : ℝ ↦ ψ ((1 + c₁ * s) • (w₀ + s • Φ))) (-(η * a)) 0 :=
    (hasDerivAt_nehari_ray hψ_diff Φ c₁).congr_deriv
      (by dsimp only [c₁, a, b]; field_simp [hψ']; ring)
  have hd₂ : HasDerivAt (fun s : ℝ ↦ ψ ((1 + c₂ * s) • (w₀ + s • Φ))) (η * a) 0 :=
    (hasDerivAt_nehari_ray hψ_diff Φ c₂).congr_deriv
      (by dsimp only [c₂, a, b]; field_simp [hψ']; ring)
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hd₁) hhalf_pos)
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.eventually_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hd₂) hhalf_pos)
  refine ⟨min r₁ r₂, lt_min hr₁_pos hr₂_pos, fun s hs_pos hs_lt ↦ ?_⟩
  have hs_r₁ : dist s 0 < r₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]; exact hs_lt.trans_le (min_le_left _ _)
  have hs_r₂ : dist s 0 < r₂ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]; exact hs_lt.trans_le (min_le_right _ _)
  have hb₁ : |ψ ((1 + c₁ * s) • (w₀ + s • Φ)) + s * (η * a)| ≤ η * |a| / 2 * s := by
    have h := hr₁ hs_r₁
    simp only [zero_smul, add_zero, mul_zero, one_smul, hψ₀, sub_zero, smul_eq_mul,
      Real.norm_eq_abs, abs_of_pos hs_pos] at h
    simpa only [mul_neg, sub_neg_eq_add] using h
  have hb₂ : |ψ ((1 + c₂ * s) • (w₀ + s • Φ)) - s * (η * a)| ≤ η * |a| / 2 * s := by
    have h := hr₂ hs_r₂
    simpa only [zero_smul, add_zero, mul_zero, one_smul, hψ₀, sub_zero, smul_eq_mul,
      Real.norm_eq_abs, abs_of_pos hs_pos] using h
  have hcont_c : ContinuousOn (fun c : ℝ ↦ ψ ((1 + c * s) • (w₀ + s • Φ))) (Icc c₁ c₂) :=
    (hψ_cont.comp ((continuous_const.add (continuous_id.mul continuous_const)).smul
      continuous_const)).continuousOn
  have hc_le : c₁ ≤ c₂ := by dsimp only [c₁, c₂]; linarith
  rcases lt_or_gt_of_ne hψ' with ha_neg | ha_pos
  · have h₁ := (abs_le.mp hb₁).1; have h₂ := (abs_le.mp hb₂).2
    rw [abs_of_neg ha_neg] at h₁ h₂
    dsimp only [a] at h₁ h₂
    have hprod_neg : s * (η * fderiv ℝ ψ w₀ w₀) < 0 :=
      mul_neg_of_pos_of_neg hs_pos (mul_neg_of_pos_of_neg hη ha_neg)
    exact intermediate_value_Icc' hc_le hcont_c ⟨by linarith, by linarith⟩
  · have h₁ := (abs_le.mp hb₁).2; have h₂ := (abs_le.mp hb₂).1
    rw [abs_of_pos ha_pos] at h₁ h₂
    dsimp only [a] at h₁ h₂
    have hprod_pos : 0 < s * (η * fderiv ℝ ψ w₀ w₀) :=
      mul_pos hs_pos (mul_pos hη ha_pos)
    exact intermediate_value_Icc hc_le hcont_c ⟨by linarith, by linarith⟩

private lemma neg_le_fderiv_of_nehari_approx_min_eta {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {J ψ : W → ℝ} {w₀ : W} (hw₀ : w₀ ≠ 0)
    (hJ : DifferentiableAt ℝ J w₀) (hψ_diff : DifferentiableAt ℝ ψ w₀)
    (hψ_cont : Continuous ψ) (hJ₀ : fderiv ℝ J w₀ w₀ = 0)
    (hψ₀ : ψ w₀ = 0) (hψ' : fderiv ℝ ψ w₀ w₀ ≠ 0)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ_pos : 0 < δ)
    (hδ : ∀ w : W, w ≠ 0 → ψ w = 0 → ‖w - w₀‖ < δ → J w₀ - ε * ‖w - w₀‖ ≤ J w)
    {Φ : W} (hΦ : ‖Φ‖ ≤ 1) {η : ℝ} (hη_pos : 0 < η) :
    -(ε * ((|fderiv ℝ ψ w₀ Φ| / |fderiv ℝ ψ w₀ w₀| + η) * ‖w₀‖ + 1)) ≤ fderiv ℝ J w₀ Φ := by
  let a := fderiv ℝ ψ w₀ w₀
  let b := fderiv ℝ ψ w₀ Φ
  let M := |b| / |a| + η
  have hM_pos : 0 < M := by positivity
  have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀
  refine le_of_forall_pos_le_add fun κ hκ ↦ ?_
  let B := M * ‖w₀‖ + 1 + M
  have hB_pos : 0 < B := by positivity
  let α_err := κ / (2 * B)
  have hα_pos : 0 < α_err := by positivity
  obtain ⟨r_J, hrJ_pos, hrJ⟩ := Metric.eventually_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hJ.hasFDerivAt) hα_pos)
  obtain ⟨s₀, hs₀_pos, hs₀⟩ :=
    exists_nehari_ray_root_eventually hψ_diff hψ_cont hψ₀ hψ' Φ hη_pos
  let L_tail := ε * M + M * |fderiv ℝ J w₀ Φ| + 1
  have hL_pos : 0 < L_tail := by positivity
  let s_cap := min (min s₀ 1) (min (min (δ / B) (‖w₀‖ / B)) (min (r_J / B) (κ / (2 * L_tail))))
  have hs_cap_pos : 0 < s_cap := by
    refine lt_min (lt_min hs₀_pos zero_lt_one) (lt_min (lt_min ?_ ?_) (lt_min ?_ ?_)) <;> positivity
  let s := s_cap / 2
  have hs_pos : 0 < s := half_pos hs_cap_pos
  have hs_lt : s < s_cap := half_lt_self hs_cap_pos
  have hs_s₀ : s < s₀ := hs_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hs_one : s ≤ 1 := (hs_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le
  have hs_δ : s < δ / B :=
    hs_lt.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hs_w₀ : s < ‖w₀‖ / B :=
    hs_lt.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hs_rJ : s < r_J / B :=
    hs_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hs_tail : s < κ / (2 * L_tail) :=
    hs_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨c, hc_mem, hψ_zero⟩ := hs₀ s hs_pos hs_s₀
  have hc_abs : |c| ≤ M := by
    have h := abs_le.mp (le_of_eq (by rw [abs_div, abs_neg] : |-b / a| = |b| / |a|))
    exact abs_le.mpr ⟨by dsimp only [M]; linarith [hc_mem.1, h.1],
      by dsimp only [M]; linarith [hc_mem.2, h.2]⟩
  let w := (1 + c * s) • (w₀ + s • Φ)
  let u_dir := c • w₀ + Φ + (c * s) • Φ
  have hw_sub : w - w₀ = s • u_dir := by
    dsimp only [w, u_dir]
    simp only [smul_add, add_mul, one_mul, add_smul, one_smul, smul_smul,
      mul_comm s c, mul_comm s (c * s)]
    abel
  have hu_norm : ‖u_dir‖ ≤ M * ‖w₀‖ + 1 + M * s := by
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      exact add_le_add (mul_le_mul_of_nonneg_right hc_abs (norm_nonneg w₀)) hΦ
    · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hs_pos]
      calc |c| * s * ‖Φ‖ ≤ M * s * 1 := by gcongr
        _ = M * s := mul_one _
  have hw_norm_le : ‖w - w₀‖ ≤ s * (M * ‖w₀‖ + 1 + M * s) := by
    rw [hw_sub, norm_smul, Real.norm_of_nonneg hs_pos.le]
    exact mul_le_mul_of_nonneg_left hu_norm hs_pos.le
  have hw_lt_B : ‖w - w₀‖ ≤ s * B :=
    hw_norm_le.trans (mul_le_mul_of_nonneg_left (by dsimp only [B]; nlinarith) hs_pos.le)
  have hw_lt_w₀ : ‖w - w₀‖ < ‖w₀‖ := hw_lt_B.trans_lt ((lt_div_iff₀ hB_pos).mp hs_w₀)
  have hw_ne : w ≠ 0 := fun h0 ↦
    lt_irrefl ‖w₀‖ (by simpa only [h0, zero_sub, norm_neg] using hw_lt_w₀)
  have hmin_w := hδ w hw_ne hψ_zero (hw_lt_B.trans_lt ((lt_div_iff₀ hB_pos).mp hs_δ))
  have hfderiv_J_sub : fderiv ℝ J w₀ (w - w₀) = s * (1 + c * s) * fderiv ℝ J w₀ Φ := by
    rw [hw_sub]; dsimp only [u_dir]
    simp only [map_smul, map_add, hJ₀, smul_eq_mul, mul_zero, zero_add]; ring
  have hJ_tay : J w - J w₀ ≤ s * (1 + c * s) * fderiv ℝ J w₀ Φ + α_err * ‖w - w₀‖ := by
    have h := hrJ (by rw [dist_zero_right]; exact hw_lt_B.trans_lt ((lt_div_iff₀ hB_pos).mp hs_rJ))
    rw [add_sub_cancel, Real.norm_eq_abs, hfderiv_J_sub] at h
    linarith [(abs_le.mp h).2]
  have hdiv_s : -(ε + α_err) * (M * ‖w₀‖ + 1 + M * s) ≤ (1 + c * s) * fderiv ℝ J w₀ Φ := by
    have h1 : -(ε + α_err) * ‖w - w₀‖ ≤ s * (1 + c * s) * fderiv ℝ J w₀ Φ := by
      linarith [hmin_w, hJ_tay]
    have h2 : (ε + α_err) * ‖w - w₀‖ ≤ (ε + α_err) * (s * (M * ‖w₀‖ + 1 + M * s)) :=
      mul_le_mul_of_nonneg_left hw_norm_le (by positivity)
    exact le_of_mul_le_mul_left (a := s) (by linarith) hs_pos
  have hα_term : α_err * (M * ‖w₀‖ + 1 + M * s) ≤ κ / 2 := by
    calc α_err * (M * ‖w₀‖ + 1 + M * s) ≤ α_err * B :=
          mul_le_mul_of_nonneg_left (by dsimp only [B]; nlinarith) hα_pos.le
      _ = κ / 2 := by dsimp only [α_err]; field_simp [hB_pos.ne']
  have hcs_term : |c * s * fderiv ℝ J w₀ Φ| ≤ M * |fderiv ℝ J w₀ Φ| * s := by
    rw [abs_mul, abs_mul, abs_of_pos hs_pos]
    calc |c| * s * |fderiv ℝ J w₀ Φ| ≤ M * s * |fderiv ℝ J w₀ Φ| := by gcongr
      _ = M * |fderiv ℝ J w₀ Φ| * s := by ring
  have htail_le : (ε * M + M * |fderiv ℝ J w₀ Φ|) * s ≤ κ / 2 := by
    have h := (lt_div_iff₀ (by positivity : 0 < 2 * L_tail)).mp hs_tail
    dsimp only [L_tail] at h; nlinarith
  linarith [(abs_le.mp hcs_term).1, (abs_le.mp hcs_term).2]

/-- **Quantitative Nehari ray-projection estimate.** Let `J, ψ : W → ℝ` on a real normed space `W`,
and let `w₀ ∈ W` satisfy `w₀ ≠ 0`, `ψ w₀ = 0`, `fderiv ℝ J w₀ w₀ = 0`, and
`fderiv ℝ ψ w₀ w₀ ≠ 0`. If `w₀` is an `ε`-approximate local minimizer of `J` on
`{w ∈ W \ {0} | ψ w = 0}` in the Ekeland variational sense `J w₀ - ε * ‖w - w₀‖ ≤ J w`, then
`‖fderiv ℝ J w₀‖ ≤ ε * (‖fderiv ℝ ψ w₀‖ * ‖w₀‖ / |fderiv ℝ ψ w₀ w₀| + 1)`. -/
theorem norm_fderiv_le_of_nehari_approx_min {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {J ψ : W → ℝ} {w₀ : W} (hw₀ : w₀ ≠ 0)
    (hJ : DifferentiableAt ℝ J w₀) (hψ_diff : DifferentiableAt ℝ ψ w₀)
    (hψ_cont : Continuous ψ) (hJ₀ : fderiv ℝ J w₀ w₀ = 0)
    (hψ₀ : ψ w₀ = 0) (hψ' : fderiv ℝ ψ w₀ w₀ ≠ 0)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hmin : ∃ δ > 0, ∀ w : W, w ≠ 0 → ψ w = 0 → ‖w - w₀‖ < δ → J w₀ - ε * ‖w - w₀‖ ≤ J w) :
    ‖fderiv ℝ J w₀‖ ≤ ε * (‖fderiv ℝ ψ w₀‖ * ‖w₀‖ / |fderiv ℝ ψ w₀ w₀| + 1) := by
  let a := fderiv ℝ ψ w₀ w₀
  have ha_pos : 0 < |a| := abs_pos.mpr hψ'
  let K := ε * (‖fderiv ℝ ψ w₀‖ * ‖w₀‖ / |a| + 1)
  obtain ⟨δ, hδ_pos, hδ⟩ := hmin
  suffices hunit : ∀ Φ : W, ‖Φ‖ ≤ 1 → -K ≤ fderiv ℝ J w₀ Φ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let Φ := ‖v‖⁻¹ • v
      have hΦ_norm : ‖Φ‖ ≤ 1 := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hv_pos.le, inv_mul_cancel₀ hv_pos.ne']
      have hhi : fderiv ℝ J w₀ Φ ≤ K := by
        have h := hunit (-Φ) (by simpa only [norm_neg] using hΦ_norm)
        rw [map_neg] at h; linarith
      have habs : |fderiv ℝ J w₀ Φ| ≤ K := abs_le.mpr ⟨hunit Φ hΦ_norm, hhi⟩
      have hv_eq : v = ‖v‖ • Φ := by
        simp only [Φ, smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
      calc ‖fderiv ℝ J w₀ v‖ = ‖fderiv ℝ J w₀ (‖v‖ • Φ)‖ := by rw [← hv_eq]
        _ = |fderiv ℝ J w₀ Φ| * ‖v‖ := by
            rw [map_smul, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos hv_pos, mul_comm]
        _ ≤ K * ‖v‖ := mul_le_mul_of_nonneg_right habs hv_pos.le
  intro Φ hΦ
  let b := fderiv ℝ ψ w₀ Φ
  have hb_le : |b| ≤ ‖fderiv ℝ ψ w₀‖ := by
    simpa only [Real.norm_eq_abs, mul_one] using
      ((fderiv ℝ ψ w₀).le_opNorm Φ).trans (mul_le_mul_of_nonneg_left hΦ (norm_nonneg _))
  have hK_le : -K ≤ -(ε * (|b| * ‖w₀‖ / |a| + 1)) := by
    dsimp only [K]; have : |b| * ‖w₀‖ / |a| ≤ ‖fderiv ℝ ψ w₀‖ * ‖w₀‖ / |a| := by gcongr
    nlinarith
  refine hK_le.trans (le_of_forall_pos_le_add fun κ' hκ' ↦ ?_)
  let η := κ' / (ε * ‖w₀‖ + 1)
  have hη_pos : 0 < η := by positivity
  have hM := neg_le_fderiv_of_nehari_approx_min_eta hw₀ hJ hψ_diff hψ_cont hJ₀ hψ₀ hψ' hε hδ_pos
    hδ hΦ hη_pos
  have hη_mul : ε * η * ‖w₀‖ ≤ κ' := by
    have hden_pos : 0 < ε * ‖w₀‖ + 1 := by positivity
    have hrewrite : ε * η * ‖w₀‖ = ε * ‖w₀‖ * κ' / (ε * ‖w₀‖ + 1) := by dsimp only [η]; ring
    rw [hrewrite, div_le_iff₀ hden_pos]; nlinarith
  have h_eq : ε * ((|b| / |a| + η) * ‖w₀‖ + 1) = ε * (|b| * ‖w₀‖ / |a| + 1) + ε * η * ‖w₀‖ := by
    field_simp [ha_pos.ne']; ring
  dsimp only [a, b] at h_eq
  linarith

/-- **Abstract Nehari multiplier lemma.** If `w₀ ≠ 0` is a local minimizer of `J` on the Nehari
constraint `{w ∈ W \ {0} | ψ w = 0}` with `fderiv ℝ J w₀ w₀ = 0` and nondegenerate transversal
derivative `fderiv ℝ ψ w₀ w₀ ≠ 0`, then `w₀` is a free critical point of `J` (`fderiv ℝ J w₀ = 0`).
-/
theorem fderiv_eq_zero_of_nehari_localMin {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {J ψ : W → ℝ} {w₀ : W} (hw₀ : w₀ ≠ 0)
    (hJ : DifferentiableAt ℝ J w₀) (hψ_diff : DifferentiableAt ℝ ψ w₀)
    (hψ_cont : Continuous ψ) (hJ₀ : fderiv ℝ J w₀ w₀ = 0)
    (hψ₀ : ψ w₀ = 0) (hψ' : fderiv ℝ ψ w₀ w₀ ≠ 0)
    (hmin : ∃ δ > 0, ∀ w : W, w ≠ 0 → ψ w = 0 → ‖w - w₀‖ < δ → J w₀ ≤ J w) :
    fderiv ℝ J w₀ = 0 := by
  obtain ⟨δ, hδ_pos, hδ⟩ := hmin
  have hbound := norm_fderiv_le_of_nehari_approx_min hw₀ hJ hψ_diff hψ_cont hJ₀ hψ₀ hψ' le_rfl
    ⟨δ, hδ_pos, fun w hw hψw hdist ↦ by simpa using hδ w hw hψw hdist⟩
  rw [zero_mul] at hbound
  exact norm_le_zero_iff.mp hbound

end NehariMultiplier

end Papers.arxiv_2511_21447
