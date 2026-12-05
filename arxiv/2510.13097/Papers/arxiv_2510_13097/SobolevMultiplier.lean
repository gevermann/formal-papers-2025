module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Te Li, Le Zhang, "Enhanced dissipation and
   Taylor dispersion by a parallel shear flow in an infinite cylinder with unbounded cross
   section", arXiv:2510.13097 (v1), https://arxiv.org/abs/2510.13097. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.MagneticSchrodinger.ComplexSobolev
public import Papers.arxiv_2510_13097.Defs
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
public import TauCeti.Analysis.Sobolev.W1p.Restriction

import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Complex Sobolev Gradient Norms, 1D Gagliardo–Nirenberg Bounds, and Lipschitz Multipliers
Formalizes `complexGradNorm`, Appendix A Lemma A.1 and its bounded-interval variant,
bounded Lipschitz multiplication and radial cutoffs on `MagneticSchrodinger.ComplexW12`, and the
Couette `H²(ℝ)` unweighted operator-domain witness for `arXiv:2510.13097v1`.
-/

public section
noncomputable section
namespace Papers.arxiv_2510_13097

open Filter MagneticSchrodinger MagneticSchrodinger.ComplexW12 MeasureTheory Metric Set TauCeti
  TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### Section 1: Complex Sobolev gradient norm -/

section ComplexGradNorm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
/-- The `L²(Ω; E)` norm of the complex weak gradient `∇ g = ∇(Re g) + i ∇(Im g)`. -/
def complexGradNorm (g : ComplexW12 μ Ω) : ℝ := Real.sqrt (‖reGrad g‖ ^ 2 + ‖imGrad g‖ ^ 2)
theorem complexGradNorm_def (g : ComplexW12 μ Ω) :
    complexGradNorm g = Real.sqrt (‖reGrad g‖ ^ 2 + ‖imGrad g‖ ^ 2) := by rfl
theorem complexGradNorm_nonneg (g : ComplexW12 μ Ω) : 0 ≤ complexGradNorm g := Real.sqrt_nonneg _
@[simp] theorem complexGradNorm_sq (g : ComplexW12 μ Ω) :
    complexGradNorm g ^ 2 = ‖reGrad g‖ ^ 2 + ‖imGrad g‖ ^ 2 := Real.sq_sqrt (by positivity)
@[simp] theorem complexGradNorm_zero : complexGradNorm (0 : ComplexW12 μ Ω) = 0 := by
  simp [complexGradNorm_def]
@[simp] theorem complexGradNorm_neg (g : ComplexW12 μ Ω) :
    complexGradNorm (-g) = complexGradNorm g := by simp [complexGradNorm_def]
@[simp] theorem complexGradNorm_smul (c : ℂ) (g : ComplexW12 μ Ω) :
    complexGradNorm (c • g) = ‖c‖ * complexGradNorm g := by
  have hnn : 0 ≤ ‖c‖ * complexGradNorm g := mul_nonneg (norm_nonneg _) (complexGradNorm_nonneg _)
  rw [← sq_eq_sq₀ (complexGradNorm_nonneg _) hnn, mul_pow, complexGradNorm_sq, complexGradNorm_sq,
    Complex.sq_norm, Complex.normSq_apply,
    show reGrad (c • g) = c.re • reGrad g - c.im • imGrad g by
      simp [reGrad_apply, ← W1p.gradientL_apply],
    show imGrad (c • g) = c.im • reGrad g + c.re • imGrad g by
      simp [imGrad_apply, ← W1p.gradientL_apply],
    norm_sub_sq_real, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
@[simp] theorem complexGradNorm_ofRealW1p (u : W1p μ Ω 2) :
    complexGradNorm (ofRealW1p u) = ‖W1p.gradient u‖ := by simp [complexGradNorm_def]
/-- Decomposition of the squared `ComplexW12` norm into `L²` and weak-gradient norms. -/
theorem norm_sq_eq_norm_toLp_sq_add_complexGradNorm_sq (g : ComplexW12 μ Ω) :
    ‖g‖ ^ 2 = ‖toLp g‖ ^ 2 + complexGradNorm g ^ 2 := by
  rw [norm_sq_eq, W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
    W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, norm_toLp_sq, complexGradNorm_sq,
    reGrad_apply, imGrad_apply]; ring
theorem complexGradNorm_le_norm (g : ComplexW12 μ Ω) : complexGradNorm g ≤ ‖g‖ := by
  rw [← sq_le_sq₀ (complexGradNorm_nonneg g) (norm_nonneg g),
    norm_sq_eq_norm_toLp_sq_add_complexGradNorm_sq]; linarith [sq_nonneg ‖toLp g‖]
end ComplexGradNorm

/-! ### Section 2: Appendix A Lemma A.1 and bounded-interval 1D Sobolev bounds -/

section GagliardoNirenberg1D
section RestrictHelpers
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {U Ω : Opens E}
private def complexW12Restrict (hU : U ≤ Ω) (g : ComplexW12 μ Ω) : ComplexW12 μ U :=
  ofPair (W1p.restrictL hU g.re) (W1p.restrictL hU g.im)
private lemma toLp_complexW12Restrict_ae (hU : U ≤ Ω) (g : ComplexW12 μ Ω) :
    toLp (complexW12Restrict hU g) =ᵐ[μ.restrict U] toLp g := by
  filter_upwards [toLp_apply_ae (complexW12Restrict hU g), (toLp_apply_ae g).filter_mono
    (ae_mono (Measure.restrict_mono_set μ (SetLike.coe_subset_coe.mpr hU))),
    W1p.value_restrictL_ae hU g.re, W1p.value_restrictL_ae hU g.im] with x h1 h2 hre him
  rw [h1, h2, rePart_apply, imPart_apply, rePart_apply, imPart_apply]
  dsimp only [complexW12Restrict]; rw [re_ofPair, im_ofPair, hre, him]
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
private lemma norm_lp_sq_le_of_ae {F : Type*} [NormedAddCommGroup F]
    (hU : U ≤ Ω) {f : Lp F 2 (μ.restrict U)} {g : Lp F 2 (μ.restrict Ω)}
    (hae : f =ᵐ[μ.restrict U] g) : ‖f‖ ^ 2 ≤ ‖g‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq,
    integral_congr_ae (hae.mono fun _ hx ↦ congrArg (fun z ↦ ‖z‖ ^ 2) hx)]
  exact Lp.setIntegral_norm_sq_le_norm_sq g (SetLike.coe_subset_coe.mpr hU)
private lemma norm_toLp_complexW12Restrict_le (hU : U ≤ Ω) (g : ComplexW12 μ Ω) :
    ‖toLp (complexW12Restrict hU g)‖ ≤ ‖toLp g‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (norm_lp_sq_le_of_ae hU (toLp_complexW12Restrict_ae hU g))
private lemma complexGradNorm_complexW12Restrict_le (hU : U ≤ Ω) (g : ComplexW12 μ Ω) :
    complexGradNorm (complexW12Restrict hU g) ≤ complexGradNorm g := by
  rw [← sq_le_sq₀ (complexGradNorm_nonneg _) (complexGradNorm_nonneg _),
    complexGradNorm_sq, complexGradNorm_sq]
  simpa [complexW12Restrict] using add_le_add
    (norm_lp_sq_le_of_ae hU (W1p.gradient_restrictL_ae hU g.re))
    (norm_lp_sq_le_of_ae hU (W1p.gradient_restrictL_ae hU g.im))
end RestrictHelpers
private lemma two_mul_abs_mul_le {ε a b : ℝ} (hε : 0 < ε) :
    2 * |a * b| ≤ ε * a ^ 2 + ε⁻¹ * b ^ 2 := by
  have h2 : 2 * ε * |a * b| ≤ ε ^ 2 * a ^ 2 + b ^ 2 := by
    rw [abs_mul]; nlinarith [sq_nonneg (ε * |a| - |b|), sq_abs a, sq_abs b]
  calc 2 * |a * b| = ε⁻¹ * (2 * ε * |a * b|) := by field_simp
    _ ≤ ε⁻¹ * (ε ^ 2 * a ^ 2 + b ^ 2) := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hε.le)
    _ = ε * a ^ 2 + ε⁻¹ * b ^ 2 := by field_simp
private lemma le_two_mul_of_forall_pos {D A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ ε > 0, D ≤ ε * A ^ 2 + ε⁻¹ * B ^ 2) : D ≤ 2 * A * B := by
  rcases hA.eq_or_lt with rfl | hA_pos
  · rw [mul_zero, zero_mul]; refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have : ((B ^ 2 + 1) / δ)⁻¹ * B ^ 2 ≤ δ := by
      rw [inv_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    linarith [h ((B ^ 2 + 1) / δ) (div_pos (by positivity) hδ)]
  rcases hB.eq_or_lt with rfl | hB_pos
  · rw [mul_zero]; refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have : δ / (A ^ 2 + 1) * A ^ 2 ≤ δ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    linarith [h (δ / (A ^ 2 + 1)) (div_pos hδ (by positivity))]
  have : B / A * A ^ 2 + (B / A)⁻¹ * B ^ 2 = 2 * A * B := by field_simp; ring
  linarith [h (B / A) (div_pos hB_pos hA_pos)]
private lemma abs_intervalIntegral_le_setIntegral_Ioo {a b s x : ℝ} (hs : s ∈ Icc a b)
    (hx : x ∈ Icc a b) {h g : ℝ → ℝ} (hg : Integrable g (volume.restrict (Ioo a b)))
    (hg_nn : ∀ r, 0 ≤ g r) (hle : ∀ r, |h r| ≤ g r) :
    |∫ r in s..x, h r| ≤ ∫ r in Ioo a b, g r := by
  have hg_on : IntegrableOn g (Ioo a b) volume := hg
  have haux {p q : ℝ} (hp : p ∈ Icc a b) (hq : q ∈ Icc a b) (hpq : p ≤ q) :
      |∫ r in p..q, h r| ≤ ∫ r in Ioo a b, g r := by
    rw [intervalIntegral.integral_of_le hpq, ← restrict_Ioo_eq_restrict_Ioc, ← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le (hg_on.mono_set (Ioo_subset_Ioo hp.1 hq.2))
      (ae_of_all _ fun r ↦ by simpa [Real.norm_eq_abs] using hle r)).trans
      (setIntegral_mono_set hg_on (ae_of_all _ hg_nn) (Ioo_subset_Ioo hp.1 hq.2).eventuallySubset)
  exact (le_total s x).elim (haux hs hx) fun hxs ↦ by
    rw [intervalIntegral.integral_symm, abs_neg]; exact haux hx hs hxs
private lemma sq_sub_sq_intervalRepresentativeL {a b : ℝ} (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) {s x : ℝ} (hs : s ∈ Icc a b) (hx : x ∈ Icc a b) :
    (W1p.intervalRepresentativeL hab u ⟨x, hx⟩) ^ 2 -
        (W1p.intervalRepresentativeL hab u ⟨s, hs⟩) ^ 2 =
      2 * ∫ r in s..x, W1p.intervalRepresentativeL hab u (projIcc a b hab.le r) *
        W1p.gradient u r := by
  let f : ℝ → ℝ := fun r ↦ W1p.intervalRepresentativeL hab u (projIcc a b hab.le r)
  have hsub_cc : uIcc s x ⊆ uIcc a b := by rw [uIcc_of_le hab.le]; exact uIcc_subset_Icc hs hx
  have hsub_oc : uIoc s x ⊆ uIoc a b := fun r hr ↦ by
    rw [Set.mem_uIoc] at hr; rw [uIoc_of_le hab.le]
    exact hr.elim (fun ⟨h1, h2⟩ ↦ ⟨hs.1.trans_lt h1, h2.trans hx.2⟩)
      (fun ⟨h1, h2⟩ ↦ ⟨hx.1.trans_lt h1, h2.trans hs.2⟩)
  have hAC := (W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hab u).mono hsub_cc
  have hD : ∀ᵐ r, r ∈ uIoc s x → HasDerivAt f (W1p.gradient u r) r :=
    (W1p.ae_hasDerivAt_intervalRepresentativeL hab u).mono fun _ hr hm ↦ hr (hsub_oc hm)
  have hibp := hAC.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hAC hD hD
  simp_rw [mul_comm (W1p.gradient u _)] at hibp
  rw [show f x * f x = (W1p.intervalRepresentativeL hab u ⟨x, hx⟩) ^ 2 by
    simp [f, projIcc_of_mem hab.le hx, sq],
    show f s * f s = (W1p.intervalRepresentativeL hab u ⟨s, hs⟩) ^ 2 by
      simp [f, projIcc_of_mem hab.le hs, sq]] at hibp; linarith
private lemma w1p_intervalRep_sq_props {L₃ L₄ : ℝ} (hL : L₃ < L₄)
    (u : W1p volume ⟨Ioo L₃ L₄, isOpen_Ioo⟩ 2) :
    Integrable (fun r ↦ (W1p.intervalRepresentativeL hL u (projIcc L₃ L₄ hL.le r)) ^ 2)
        (volume.restrict (Ioo L₃ L₄)) ∧
      (∫ r in Ioo L₃ L₄, (W1p.intervalRepresentativeL hL u (projIcc L₃ L₄ hL.le r)) ^ 2) =
        ‖W1p.value u‖ ^ 2 := by
  have hae := W1p.value_ae_eq_intervalRepresentativeL hL u
  refine ⟨((Lp.memLp (W1p.value u)).integrable_sq).congr
    (hae.mono fun _ hr ↦ congrArg (· ^ 2) hr), ?_⟩
  rw [← W1p.integral_value_sq_eq_norm_value_sq u]
  exact integral_congr_ae (hae.symm.mono fun _ hr ↦ congrArg (· ^ 2) hr)
private lemma w1p_intervalRep_diff_bound {L₃ L₄ : ℝ} (hL : L₃ < L₄)
    (u : W1p volume ⟨Ioo L₃ L₄, isOpen_Ioo⟩ 2) {s x ε : ℝ}
    (hs : s ∈ Icc L₃ L₄) (hx : x ∈ Icc L₃ L₄) (hε : 0 < ε) :
    (W1p.intervalRepresentativeL hL u ⟨x, hx⟩) ^ 2 -
        (W1p.intervalRepresentativeL hL u ⟨s, hs⟩) ^ 2 ≤
      ε * ‖W1p.value u‖ ^ 2 + ε⁻¹ * ‖W1p.gradient u‖ ^ 2 := by
  obtain ⟨hU_int, hU_eq⟩ := w1p_intervalRep_sq_props hL u
  have hg_int : Integrable (fun r ↦ (W1p.gradient u r) ^ 2) (volume.restrict (Ioo L₃ L₄)) := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp (W1p.gradient u)).norm.integrable_sq
  have hg_eq : ∫ r in Ioo L₃ L₄, (W1p.gradient u r) ^ 2 = ‖W1p.gradient u‖ ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u
  let U : ℝ → ℝ := fun r ↦ W1p.intervalRepresentativeL hL u (projIcc L₃ L₄ hL.le r)
  have hbd := abs_intervalIntegral_le_setIntegral_Ioo hs hx
    (h := fun r ↦ 2 * (U r * W1p.gradient u r))
    (g := fun r ↦ ε * U r ^ 2 + ε⁻¹ * (W1p.gradient u r) ^ 2)
    ((hU_int.const_mul ε).add (hg_int.const_mul ε⁻¹)) (fun _ ↦ by positivity)
    (fun _ ↦ by rw [abs_mul, abs_of_pos two_pos]; exact two_mul_abs_mul_le hε)
  rw [intervalIntegral.integral_const_mul, integral_add (hU_int.const_mul ε) (hg_int.const_mul ε⁻¹),
    integral_const_mul, integral_const_mul, hU_eq, hg_eq] at hbd
  rw [sq_sub_sq_intervalRepresentativeL hL u hs hx]; exact (le_abs_self _).trans hbd
private lemma ae_norm_toLp_sq_le_Ioo {L₃ L₄ : ℝ} (hL : L₃ < L₄)
    (g : ComplexW12 volume ⟨Set.Ioo L₃ L₄, isOpen_Ioo⟩) :
    ∀ᵐ y ∂volume.restrict (Set.Ioo L₃ L₄), ‖toLp g y‖ ^ 2 ≤
      (1 / (L₄ - L₃)) * ‖toLp g‖ ^ 2 + 2 * ‖toLp g‖ * complexGradNorm g := by
  let U₀ := W1p.intervalRepresentativeL hL g.re; let W₀ := W1p.intervalRepresentativeL hL g.im
  obtain ⟨hU_int, hU_eq⟩ := w1p_intervalRep_sq_props hL g.re
  obtain ⟨hW_int, hW_eq⟩ := w1p_intervalRep_sq_props hL g.im
  let C₀ := 2 * ‖toLp g‖ * complexGradNorm g
  have hdiff (s x : ℝ) (hs : s ∈ Icc L₃ L₄) (hx : x ∈ Icc L₃ L₄) :
      U₀ ⟨x, hx⟩ ^ 2 + W₀ ⟨x, hx⟩ ^ 2 - (U₀ ⟨s, hs⟩ ^ 2 + W₀ ⟨s, hs⟩ ^ 2) ≤ C₀ := by
    refine le_two_mul_of_forall_pos (norm_nonneg _) (complexGradNorm_nonneg _) fun ε hε ↦ ?_
    have h1 := w1p_intervalRep_diff_bound hL g.re hs hx hε
    have h2 := w1p_intervalRep_diff_bound hL g.im hs hx hε
    rw [norm_toLp_sq, complexGradNorm_sq, reGrad_apply, imGrad_apply]; dsimp only [U₀, W₀]; linarith
  have hpt (x : ℝ) (hx : x ∈ Icc L₃ L₄) :
      U₀ ⟨x, hx⟩ ^ 2 + W₀ ⟨x, hx⟩ ^ 2 ≤ (1 / (L₄ - L₃)) * ‖toLp g‖ ^ 2 + C₀ := by
    have hfin : volume (Ioo L₃ L₄) ≠ ⊤ := by simp [Real.volume_Ioo]
    have hlen : 0 < L₄ - L₃ := sub_pos.mpr hL
    have hint_uw : Integrable (fun s ↦ U₀ (projIcc L₃ L₄ hL.le s) ^ 2 +
        W₀ (projIcc L₃ L₄ hL.le s) ^ 2) (volume.restrict (Ioo L₃ L₄)) := hU_int.add hW_int
    have hint_c : Integrable (fun _ : ℝ ↦ C₀) (volume.restrict (Ioo L₃ L₄)) :=
      integrableOn_const hfin
    have hmono : ∫ _ in Ioo L₃ L₄, (U₀ ⟨x, hx⟩ ^ 2 + W₀ ⟨x, hx⟩ ^ 2) ≤
        ∫ s in Ioo L₃ L₄, (U₀ (projIcc L₃ L₄ hL.le s) ^ 2 + W₀ (projIcc L₃ L₄ hL.le s) ^ 2 + C₀) :=
      setIntegral_mono_on (integrableOn_const hfin) (hint_uw.add hint_c) measurableSet_Ioo
        fun s hs ↦ by
          have hds := hdiff s x (Ioo_subset_Icc_self hs) hx
          simp only [projIcc_of_mem hL.le (Ioo_subset_Icc_self hs)]; linarith
    have hvol : volume.real (Ioo L₃ L₄) = L₄ - L₃ := by
      simp [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hlen.le]
    rw [setIntegral_const, smul_eq_mul, hvol, integral_add hint_uw hint_c,
      integral_add hU_int hW_int, hU_eq, hW_eq, setIntegral_const, smul_eq_mul, hvol,
      ← norm_toLp_sq] at hmono
    calc U₀ ⟨x, hx⟩ ^ 2 + W₀ ⟨x, hx⟩ ^ 2
        ≤ (‖toLp g‖ ^ 2 + (L₄ - L₃) * C₀) / (L₄ - L₃) := (le_div_iff₀' hlen).mpr hmono
      _ = (1 / (L₄ - L₃)) * ‖toLp g‖ ^ 2 + C₀ := by field_simp [hlen.ne']
  filter_upwards [toLp_apply_ae g, W1p.value_ae_eq_intervalRepresentativeL hL g.re,
    W1p.value_ae_eq_intervalRepresentativeL hL g.im, ae_restrict_mem measurableSet_Ioo]
    with y hy hyU hyW hy_mem
  have hy_cc : y ∈ Icc L₃ L₄ := Ioo_subset_Icc_self hy_mem
  rw [show ‖toLp g y‖ ^ 2 = U₀ ⟨y, hy_cc⟩ ^ 2 + W₀ ⟨y, hy_cc⟩ ^ 2 by
    rw [hy, rePart_apply, imPart_apply, hyU, hyW, Complex.sq_norm, Complex.normSq_apply]
    simp [U₀, W₀, projIcc_of_mem hL.le hy_cc, pow_two]]
  exact hpt y hy_cc
private lemma eLpNorm_top_sq_le_of_ae_sq_le {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {μ : Measure α} {f : α → F} (hf : AEStronglyMeasurable f μ)
    {C : ℝ} (hC : 0 ≤ C) (hae : ∀ᵐ x ∂μ, ‖f x‖ ^ 2 ≤ C) : eLpNorm f ⊤ μ ^ 2 ≤ ENNReal.ofReal C := by
  rw [eLpNorm_exponent_top hf, ← Real.sq_sqrt hC, ENNReal.ofReal_pow (Real.sqrt_nonneg C) 2]
  exact pow_le_pow_left' (eLpNormEssSup_le_of_ae_bound (hae.mono fun _ ↦ Real.le_sqrt_of_sq_le)) 2
private lemma setIntegral_norm_toLp_sq_le_of_ae {Ω : Opens ℝ} (g : ComplexW12 volume Ω) {C : ℝ}
    (hae : ∀ᵐ y ∂volume.restrict (Ω : Set ℝ), ‖toLp g y‖ ^ 2 ≤ C)
    {S : Set ℝ} (hSm : MeasurableSet S) (hSΩ : S ⊆ (Ω : Set ℝ)) (hSfin : volume S ≠ ⊤) :
    ∫ y in S, ‖toLp g y‖ ^ 2 ≤ (volume S).toReal * C := by
  rw [ae_restrict_iff' Ω.isOpen.measurableSet] at hae
  calc ∫ y in S, ‖toLp g y‖ ^ 2 ≤ ∫ _ in S, C :=
        integral_mono_ae (((Lp.memLp (toLp g)).norm.integrable_sq).mono_measure
          (Measure.restrict_mono_set volume hSΩ)) (integrableOn_const hSfin)
          ((ae_restrict_iff' hSm).mpr (hae.mono fun _ hy hyS ↦ hy (hSΩ hyS)))
    _ = (volume S).toReal * C := by simp [Measure.real]
/-- **1D Gagliardo–Nirenberg `L^∞` bound on a bounded open interval `(L₃, L₄)`.** -/
theorem eLpNorm_toLp_top_sq_le_Ioo {L₃ L₄ : ℝ} (hL : L₃ < L₄)
    (g : ComplexW12 volume ⟨Set.Ioo L₃ L₄, isOpen_Ioo⟩) :
    eLpNorm (toLp g) ⊤ (volume.restrict (Set.Ioo L₃ L₄)) ^ 2 ≤
      ENNReal.ofReal ((1 / (L₄ - L₃)) * ‖toLp g‖ ^ 2 + 2 * ‖toLp g‖ * complexGradNorm g) := by
  have hlen : 0 < L₄ - L₃ := sub_pos.mpr hL
  exact eLpNorm_top_sq_le_of_ae_sq_le (Lp.aestronglyMeasurable _)
    (add_nonneg (by positivity)
      (mul_nonneg (mul_nonneg zero_le_two (norm_nonneg _)) (complexGradNorm_nonneg _)))
    (ae_norm_toLp_sq_le_Ioo hL g)
/-- Interior set-integral bound on a measurable subset `S ⊆ (L₃, L₄)`. -/
theorem setIntegral_norm_toLp_sq_le_Ioo {L₃ L₄ : ℝ} (hL : L₃ < L₄)
    (g : ComplexW12 volume ⟨Set.Ioo L₃ L₄, isOpen_Ioo⟩)
    {S : Set ℝ} (hSm : MeasurableSet S) (hS : S ⊆ Set.Ioo L₃ L₄) :
    ∫ y in S, ‖toLp g y‖ ^ 2 ≤
      (volume S).toReal * ((1 / (L₄ - L₃)) * ‖toLp g‖ ^ 2 + 2 * ‖toLp g‖ * complexGradNorm g) :=
  setIntegral_norm_toLp_sq_le_of_ae g (ae_norm_toLp_sq_le_Ioo hL g) hSm hS
    (ne_top_of_le_ne_top (by simp [Real.volume_Ioo]) (measure_mono hS))
private lemma exists_exhaustion_of_unbounded {Ω : Opens ℝ} (hΩ : IsUnboundedCrossSection1D Ω) :
    ∃ a b : ℕ → ℝ, (∀ n, a n < b n ∧ (n : ℝ) + 1 ≤ b n - a n) ∧
      Monotone (fun n ↦ Ioo (a n) (b n)) ∧ (Ω : Set ℝ) = ⋃ n, Ioo (a n) (b n) := by
  rw [isUnboundedCrossSection1D_iff] at hΩ; rcases hΩ with rfl | ⟨L₁, rfl⟩ | ⟨L₂, rfl⟩
  · refine ⟨fun n ↦ -((n : ℝ) + 1), fun n ↦ (n : ℝ) + 1,
      fun n ↦ ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], by linarith [Nat.cast_nonneg (α := ℝ) n]⟩,
      fun m n hmn ↦ Ioo_subset_Ioo (by linarith [(Nat.cast_le (α := ℝ)).mpr hmn])
        (by linarith [(Nat.cast_le (α := ℝ)).mpr hmn]), ?_⟩
    ext y; simp only [Opens.coe_top, mem_univ, mem_iUnion, mem_Ioo, true_iff]
    obtain ⟨n, hn⟩ := exists_nat_gt |y|
    exact ⟨n, by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩
  · refine ⟨fun n ↦ L₁ - ((n : ℝ) + 1), fun _ ↦ L₁,
      fun n ↦ ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], by linarith⟩,
      fun m n hmn ↦ Ioo_subset_Ioo (by linarith [(Nat.cast_le (α := ℝ)).mpr hmn]) le_rfl, ?_⟩
    ext y; simp only [Opens.coe_mk, mem_Iio, mem_iUnion, mem_Ioo]
    exact ⟨fun hy ↦ let ⟨n, hn⟩ := exists_nat_gt (L₁ - y); ⟨n, by linarith, hy⟩, fun ⟨_, _, h⟩ ↦ h⟩
  · refine ⟨fun _ ↦ L₂, fun n ↦ L₂ + ((n : ℝ) + 1),
      fun n ↦ ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], by linarith⟩,
      fun m n hmn ↦ Ioo_subset_Ioo le_rfl (by linarith [(Nat.cast_le (α := ℝ)).mpr hmn]), ?_⟩
    ext y; simp only [Opens.coe_mk, mem_Ioi, mem_iUnion, mem_Ioo]
    exact ⟨fun hy ↦ let ⟨n, hn⟩ := exists_nat_gt (y - L₂); ⟨n, hy, by linarith⟩, fun ⟨_, h, _⟩ ↦ h⟩
private lemma ae_norm_toLp_sq_le_of_isUnboundedCrossSection1D {Ω : Opens ℝ}
    (hΩ : IsUnboundedCrossSection1D Ω) (g : ComplexW12 volume Ω) :
    ∀ᵐ y ∂volume.restrict (Ω : Set ℝ), ‖toLp g y‖ ^ 2 ≤ 2 * ‖toLp g‖ * complexGradNorm g := by
  obtain ⟨a, b, hab, hmono, hcov⟩ := exists_exhaustion_of_unbounded hΩ
  let P : ℝ → Prop := fun y ↦ ‖toLp g y‖ ^ 2 ≤ 2 * ‖toLp g‖ * complexGradNorm g
  change ∀ᵐ y ∂volume.restrict (Ω : Set ℝ), P y; rw [hcov, ae_restrict_iUnion_iff]; intro k
  have hall (m : ℕ) : ∀ᵐ y ∂volume.restrict (Ioo (a k) (b k)),
      ‖toLp g y‖ ^ 2 ≤ (1 / ((m : ℝ) + 1)) * ‖toLp g‖ ^ 2 + 2 * ‖toLp g‖ * complexGradNorm g := by
    let U' : Opens ℝ := ⟨Ioo (a (k + m)) (b (k + m)), isOpen_Ioo⟩
    have hU' : U' ≤ Ω := show Ioo (a (k + m)) (b (k + m)) ⊆ (Ω : Set ℝ) from
      hcov ▸ subset_iUnion (fun i ↦ Ioo (a i) (b i)) (k + m)
    have hmk := ae_mono (Measure.restrict_mono_set volume (hmono (Nat.le_add_right k m)))
    filter_upwards [(ae_norm_toLp_sq_le_Ioo (hab (k + m)).1
      (complexW12Restrict hU' g)).filter_mono hmk,
      (toLp_complexW12Restrict_ae hU' g).filter_mono hmk] with y hy1 hy2
    rw [hy2] at hy1
    have hn := norm_toLp_complexW12Restrict_le hU' g
    have hg := complexGradNorm_complexW12Restrict_le hU' g
    have hcg := complexGradNorm_nonneg (complexW12Restrict hU' g)
    have hlen : (m : ℝ) + 1 ≤ b (k + m) - a (k + m) := by
      linarith [(hab (k + m)).2, Nat.cast_add (R := ℝ) k m, Nat.cast_nonneg (α := ℝ) k]
    exact hy1.trans (by gcongr)
  filter_upwards [ae_all_iff.mpr hall] with y hy; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨m, hm⟩ := exists_nat_ge (‖toLp g‖ ^ 2 / ε)
  have h2 : (1 / ((m : ℝ) + 1)) * ‖toLp g‖ ^ 2 ≤ ε := by
    rw [one_div_mul_eq_div, div_le_iff₀ (Nat.cast_add_one_pos m)]; linarith [(div_le_iff₀ hε).mp hm]
  linarith [hy m]
/-- **Appendix A, Lemma A.1.** For any `g ∈ H¹(Ω)` on an unbounded 1D cross-section
`Ω ∈ {ℝ, (-∞, L₁), (L₂, ∞)}`, `‖g‖_{L^∞(Ω)}² ≤ 2 ‖g‖_{L²(Ω)} ‖g'‖_{L²(Ω)}`. -/
theorem eLpNorm_toLp_top_sq_le_of_isUnboundedCrossSection1D {Ω : Opens ℝ}
    (hΩ : IsUnboundedCrossSection1D Ω) (g : ComplexW12 volume Ω) :
    eLpNorm (toLp g) ⊤ (volume.restrict (Ω : Set ℝ)) ^ 2 ≤
      ENNReal.ofReal (2 * ‖toLp g‖ * complexGradNorm g) :=
  eLpNorm_top_sq_le_of_ae_sq_le (Lp.aestronglyMeasurable _)
    (mul_nonneg (mul_nonneg zero_le_two (norm_nonneg _)) (complexGradNorm_nonneg _))
    (ae_norm_toLp_sq_le_of_isUnboundedCrossSection1D hΩ g)
/-- Real-valued `W^{1,2}(Ω)` specialization of Appendix A Lemma A.1. -/
theorem eLpNorm_value_top_sq_le_of_isUnboundedCrossSection1D {Ω : Opens ℝ}
    (hΩ : IsUnboundedCrossSection1D Ω) (u : W1p volume Ω 2) :
    eLpNorm (W1p.value u) ⊤ (volume.restrict (Ω : Set ℝ)) ^ 2 ≤
      ENNReal.ofReal (2 * ‖W1p.value u‖ * ‖W1p.gradient u‖) := by
  let g := ofRealW1p u
  have h0 : W1p.value (0 : W1p volume Ω 2) = 0 := by rw [← W1p.valueL_apply, map_zero]
  have hnorm : ‖toLp g‖ = ‖W1p.value u‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_toLp_sq]; simp [g, h0]
  refine eLpNorm_top_sq_le_of_ae_sq_le (Lp.aestronglyMeasurable _) (by positivity) ?_
  filter_upwards [toLp_apply_ae g, Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set ℝ)),
    ae_norm_toLp_sq_le_of_isUnboundedCrossSection1D hΩ g] with y hy hz hbd
  rwa [hy, rePart_apply, imPart_apply, re_ofRealW1p, im_ofRealW1p, h0, hz, Pi.zero_apply,
    Complex.ofReal_zero, mul_zero, add_zero, Complex.norm_real, hnorm,
    complexGradNorm_ofRealW1p] at hbd
/-- Interior set-integral bound (`\eqref{inside}`) on a finite-measure measurable subset `S ⊆ Ω`. -/
theorem setIntegral_norm_toLp_sq_le_of_isUnboundedCrossSection1D {Ω : Opens ℝ}
    (hΩ : IsUnboundedCrossSection1D Ω) (g : ComplexW12 volume Ω) {S : Set ℝ}
    (hSm : MeasurableSet S) (hSΩ : S ⊆ (Ω : Set ℝ)) (hSfin : volume S ≠ ⊤) :
    ∫ y in S, ‖toLp g y‖ ^ 2 ≤ 2 * (volume S).toReal * complexGradNorm g * ‖toLp g‖ := by
  linarith [setIntegral_norm_toLp_sq_le_of_ae g
    (ae_norm_toLp_sq_le_of_isUnboundedCrossSection1D hΩ g) hSm hSΩ hSfin]
end GagliardoNirenberg1D

/-! ### Section 3: Bounded Lipschitz multiplication and radial cutoffs on `ComplexW12` -/

section RadialCutoff
variable {E : Type*} [NormedAddCommGroup E]
/-- Radial Lipschitz cutoff `ζ_R(x) = max(0, min(1, 2 - ‖x‖ / R))`. -/
def radialCutoff (R : ℝ) (x : E) : ℝ := max 0 (min 1 (2 - ‖x‖ / R))
theorem radialCutoff_def (R : ℝ) : radialCutoff R = fun x : E ↦ max 0 (min 1 (2 - ‖x‖ / R)) := by
  rfl
@[simp] theorem radialCutoff_apply (R : ℝ) (x : E) :
    radialCutoff R x = max 0 (min 1 (2 - ‖x‖ / R)) := by rfl
theorem radialCutoff_nonneg (R : ℝ) (x : E) : 0 ≤ radialCutoff R x := le_max_left _ _
theorem radialCutoff_le_one (R : ℝ) (x : E) : radialCutoff R x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)
theorem abs_radialCutoff_le_one (R : ℝ) (x : E) : |radialCutoff R x| ≤ 1 :=
  abs_le.mpr ⟨by linarith [radialCutoff_nonneg R x], radialCutoff_le_one R x⟩
theorem radialCutoff_eq_one_of_norm_le {R : ℝ} (hR : 0 < R) {x : E} (hx : ‖x‖ ≤ R) :
    radialCutoff R x = 1 := by
  rw [radialCutoff_apply, min_eq_left (by linarith [(div_le_one hR).mpr hx]),
    max_eq_right zero_le_one]
theorem radialCutoff_eq_zero_of_two_mul_le_norm {R : ℝ} (hR : 0 < R) {x : E}
    (hx : 2 * R ≤ ‖x‖) : radialCutoff R x = 0 := by
  rw [radialCutoff_apply, max_eq_left (min_le_of_right_le (by linarith [(le_div_iff₀ hR).mpr hx]))]
/-- `radialCutoff R` is `(1 / R)`-Lipschitz on `E` for `R > 0`. -/
theorem lipschitzWith_radialCutoff {R : ℝ} (hR : 0 < R) :
    LipschitzWith (Real.toNNReal (1 / R)) (radialCutoff R : E → ℝ) := by
  refine ((LipschitzWith.of_dist_le_mul fun x y ↦ ?_).const_min 1).const_max 0
  rw [Real.coe_toNNReal (1 / R) (by positivity), Real.dist_eq, dist_eq_norm,
    show (2 - ‖x‖ / R) - (2 - ‖y‖ / R) = (‖y‖ - ‖x‖) / R by ring, abs_div, abs_of_pos hR]
  calc |‖y‖ - ‖x‖| / R ≤ ‖x - y‖ / R :=
        div_le_div_of_nonneg_right (abs_sub_comm ‖y‖ ‖x‖ ▸ abs_norm_sub_norm_le x y) hR.le
    _ = 1 / R * ‖x - y‖ := by ring
end RadialCutoff
section GradientHelpers
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
/-- Pointwise gradient bound `‖∇ φ x‖ ≤ K` on an open set `Ω` for a `K`-Lipschitz function `φ`. -/
theorem norm_gradient_le_of_lipschitzOnWith {Ω : Opens E} {φ : E → ℝ} {K : ℝ≥0}
    (hφ_lip : LipschitzOnWith K φ (Ω : Set E)) : ∀ x ∈ Ω, ‖∇ φ x‖ ≤ (K : ℝ) := fun x hx ↦ by
  rw [← (InnerProductSpace.toDual ℝ E).norm_map, toDual_gradient]
  exact norm_fderiv_le_of_lipschitzOn ℝ (Ω.isOpen.mem_nhds hx) hφ_lip
private lemma gradient_radialCutoff_eq_zero_of_lt {R : ℝ} (hR : 0 < R) {x : E} (hx : ‖x‖ < R) :
    ∇ (radialCutoff R : E → ℝ) x = 0 := by
  have hev : (radialCutoff R : E → ℝ) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)] with y hy
    exact radialCutoff_eq_one_of_norm_le hR (mem_ball_zero_iff.mp hy).le
  rw [← (InnerProductSpace.toDual ℝ E).map_eq_zero_iff, toDual_gradient, hev.fderiv_eq,
    fderiv_const_apply]
end GradientHelpers
section BoundedSupport
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
/-- Predicate asserting that `w : ComplexW12 μ Ω` vanishes a.e. outside a ball of radius `R > 0`. -/
def IsBoundedSupportW12 (Ω : Opens E) (w : ComplexW12 μ Ω) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ᵐ x ∂μ.restrict Ω, R ≤ ‖x‖ → toLp w x = 0
theorem isBoundedSupportW12_def (Ω : Opens E) (w : ComplexW12 μ Ω) : IsBoundedSupportW12 Ω w =
    (∃ R : ℝ, 0 < R ∧ ∀ᵐ x ∂μ.restrict Ω, R ≤ ‖x‖ → toLp w x = 0) := by rfl
@[simp] theorem isBoundedSupportW12_iff (Ω : Opens E) (w : ComplexW12 μ Ω) :
    IsBoundedSupportW12 Ω w ↔ ∃ R : ℝ, 0 < R ∧ ∀ᵐ x ∂μ.restrict Ω, R ≤ ‖x‖ → toLp w x = 0 := by rfl
theorem IsBoundedSupportW12.zero : IsBoundedSupportW12 Ω (0 : ComplexW12 μ Ω) :=
  ⟨1, zero_lt_one, by rw [map_zero]; exact (Lp.coeFn_zero ℂ 2 _).mono fun _ hx _ ↦ hx⟩
theorem IsBoundedSupportW12.add {w₁ w₂ : ComplexW12 μ Ω}
    (h₁ : IsBoundedSupportW12 Ω w₁) (h₂ : IsBoundedSupportW12 Ω w₂) :
    IsBoundedSupportW12 Ω (w₁ + w₂) := by
  obtain ⟨R₁, hR₁, hae₁⟩ := h₁; obtain ⟨R₂, _, hae₂⟩ := h₂
  refine ⟨max R₁ R₂, lt_max_of_lt_left hR₁, ?_⟩; rw [map_add]
  filter_upwards [Lp.coeFn_add (toLp w₁) (toLp w₂), hae₁, hae₂] with x hadd hw₁ hw₂ hx
  rw [hadd, Pi.add_apply, hw₁ ((le_max_left _ _).trans hx), hw₂ ((le_max_right _ _).trans hx),
    add_zero]
theorem IsBoundedSupportW12.smul (c : ℂ) {w : ComplexW12 μ Ω} (hw : IsBoundedSupportW12 Ω w) :
    IsBoundedSupportW12 Ω (c • w) := by
  obtain ⟨R, hR, hae⟩ := hw; refine ⟨R, hR, ?_⟩; rw [map_smul]
  filter_upwards [Lp.coeFn_smul c (toLp w), hae] with _ hsm hx hRx
  rw [hsm, Pi.smul_apply, hx hRx, smul_zero]
theorem IsBoundedSupportW12.neg {w : ComplexW12 μ Ω} (hw : IsBoundedSupportW12 Ω w) :
    IsBoundedSupportW12 Ω (-w) := neg_one_smul ℂ w ▸ hw.smul (-1)
theorem IsBoundedSupportW12.sub {w₁ w₂ : ComplexW12 μ Ω}
    (h₁ : IsBoundedSupportW12 Ω w₁) (h₂ : IsBoundedSupportW12 Ω w₂) :
    IsBoundedSupportW12 Ω (w₁ - w₂) := sub_eq_add_neg w₁ w₂ ▸ h₁.add h₂.neg
omit [InnerProductSpace ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
private lemma tendsto_lp_two_of_dominated {F : Type*} [NormedAddCommGroup F]
    {f : ℕ → Lp F 2 (μ.restrict Ω)} {g : Lp F 2 (μ.restrict Ω)} {bound : E → ℝ}
    (hb : Integrable bound (μ.restrict Ω))
    (hle : ∀ n, ∀ᵐ x ∂μ.restrict Ω, ‖f n x - g x‖ ^ 2 ≤ bound x)
    (h0 : ∀ᵐ x ∂μ.restrict Ω, ∀ᶠ n in atTop, f n x - g x = 0) : Tendsto f atTop (𝓝 g) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun n ↦ ‖f n - g‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [← Lp.integral_norm_sq_eq_norm_sq]; rw [show (0 : ℝ) = ∫ _ in Ω, (0 : ℝ) ∂μ by simp]
    refine tendsto_integral_of_dominated_convergence bound
      (fun n ↦ (Lp.aestronglyMeasurable (f n - g)).norm.pow 2) hb (fun n ↦ ?_) ?_
    · filter_upwards [Lp.coeFn_sub (f n) g, hle n] with x hsub hx
      rwa [Real.norm_of_nonneg (sq_nonneg _), hsub, Pi.sub_apply]
    · filter_upwards [ae_all_iff.mpr fun n ↦ Lp.coeFn_sub (f n) g, h0] with x hsub hx
      exact tendsto_const_nhds.congr' (hx.mono fun n hn ↦ by
        dsimp only; rw [hsub n, Pi.sub_apply, hn, norm_zero, zero_pow two_ne_zero])
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    Real.continuous_sqrt.continuousAt.tendsto.comp hsq
end BoundedSupport

section LipschitzMultipliers
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
private lemma memLp_smul_of_bdd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ψ : E → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (hψm : AEStronglyMeasurable ψ (μ.restrict Ω)) (hψ : ∀ x ∈ Ω, |ψ x| ≤ C)
    (f : Lp F 2 (μ.restrict Ω)) : MemLp (fun x ↦ ψ x • f x) 2 (μ.restrict Ω) :=
  ((Lp.memLp f).const_smul C).of_le (hψm.smul (Lp.aestronglyMeasurable f))
    ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ by
      simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hC]
      exact mul_le_mul_of_nonneg_right (hψ x hx) (norm_nonneg _))
omit [FiniteDimensional ℝ E] in
private lemma memLp_w1pLipschitz_val {φ : E → ℝ} {M : ℝ} {K : ℝ≥0} (hM : 0 ≤ M)
    (hφ_bdd : ∀ x ∈ Ω, |φ x| ≤ M) (hφ_lip : LipschitzOnWith K φ (Ω : Set E)) (u : W1p μ Ω 2) :
    MemLp (fun x ↦ φ x * W1p.value u x) 2 (μ.restrict Ω) :=
  memLp_smul_of_bdd hM (hφ_lip.continuousOn.aestronglyMeasurable Ω.isOpen.measurableSet) hφ_bdd
    (W1p.value u)
private lemma memLp_w1pLipschitz_grad {φ : E → ℝ} {M : ℝ} {K : ℝ≥0} (hM : 0 ≤ M)
    (hφ_bdd : ∀ x ∈ Ω, |φ x| ≤ M) (hφ_lip : LipschitzOnWith K φ (Ω : Set E)) (u : W1p μ Ω 2) :
    MemLp (fun x ↦ φ x • W1p.gradient u x + W1p.value u x • ∇ φ x) 2 (μ.restrict Ω) := by
  have hloc : LocallyLipschitzOn Ω φ := fun _ _ ↦ ⟨K, Ω, self_mem_nhdsWithin, hφ_lip⟩
  have hg_m : AEStronglyMeasurable (∇ φ) (μ.restrict Ω) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp_aestronglyMeasurable
      hloc.hasWeakFDerivOn_fderiv.locallyIntegrableOn_deriv.aestronglyMeasurable
  refine (memLp_smul_of_bdd hM (hφ_lip.continuousOn.aestronglyMeasurable Ω.isOpen.measurableSet)
    hφ_bdd (W1p.gradient u)).add
    (((Lp.memLp (W1p.value u)).const_smul (K : ℝ)).of_le ((Lp.aestronglyMeasurable _).smul hg_m)
      ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ by
        simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, smul_eq_mul, abs_mul,
          abs_of_nonneg (NNReal.coe_nonneg K), mul_comm |W1p.value u x|]
        exact mul_le_mul_of_nonneg_right (norm_gradient_le_of_lipschitzOnWith hφ_lip x hx)
          (abs_nonneg _)))
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma memLp_compact_of_bound {F : Type*} [NormedAddCommGroup F] {f : E → F} {C : ℝ}
    {K₀ : Set E} (hK₀ : IsCompact K₀) (hf : AEStronglyMeasurable f (μ.restrict K₀))
    (hb : ∀ x ∈ K₀, ‖f x‖ ≤ C) : MemLp f 2 (μ.restrict K₀) := by
  have : IsFiniteMeasure (μ.restrict K₀) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK₀.measure_lt_top⟩
  exact MemLp.of_bound hf C (ae_restrict_of_forall_mem hK₀.measurableSet hb)
private def w1pLipschitzSMul {φ : E → ℝ} {M : ℝ} {K : ℝ≥0} (hM : 0 ≤ M)
    (hφ_bdd : ∀ x ∈ Ω, |φ x| ≤ M) (hφ_lip : LipschitzOnWith K φ (Ω : Set E))
    (u : W1p μ Ω 2) : W1p μ Ω 2 := by
  have hloc : LocallyLipschitzOn Ω φ := fun _ _ ↦ ⟨K, Ω, self_mem_nhdsWithin, hφ_lip⟩
  have hwφ : HasWeakFDerivOn μ Ω φ (fderiv ℝ φ) := hloc.hasWeakFDerivOn_fderiv
  have hφ_m := hφ_lip.continuousOn.aestronglyMeasurable Ω.isOpen.measurableSet (μ := μ)
  have hv := memLp_w1pLipschitz_val hM hφ_bdd hφ_lip u
  have hg := memLp_w1pLipschitz_grad hM hφ_bdd hφ_lip u
  have hhalf : (2 : ℝ≥0∞)⁻¹ + 2⁻¹ ≤ 1 := by rw [ENNReal.inv_two_add_inv_two]
  have hw_prod := hwφ.bilin_of_memLp (ContinuousLinearMap.mul ℝ ℝ) (p := 2) (p' := 2) (q := 2)
    (q' := 2) ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top
    hhalf hhalf hhalf (W1p.hasWeakFDerivOn u)
    (fun _ hK₀ hK₀Ω ↦ memLp_compact_of_bound hK₀ (hφ_m.mono_set hK₀Ω) fun x hx ↦ by
      simpa [Real.norm_eq_abs] using hφ_bdd x (hK₀Ω hx))
    (fun _ hK₀ hK₀Ω ↦ memLp_compact_of_bound hK₀
      (hwφ.locallyIntegrableOn_deriv.integrableOn_compact_subset hK₀Ω hK₀).aestronglyMeasurable
      fun x hx ↦ norm_fderiv_le_of_lipschitzOn ℝ (Ω.isOpen.mem_nhds (hK₀Ω hx)) hφ_lip)
    (fun _ _ hK₀Ω ↦ (Lp.memLp (W1p.value u)).mono_measure (Measure.restrict_mono_set μ hK₀Ω))
    (fun _ _ hK₀Ω ↦ ((Lp.memLp (W1p.gradient u)).continuousLinearMap_comp
      (innerSL ℝ)).mono_measure (Measure.restrict_mono_set μ hK₀Ω))
  refine W1p.mk (hv.toLp _) (hg.toLp _) ((hw_prod.congr_ae hv.coeFn_toLp.symm).congr_ae_deriv ?_)
  filter_upwards [hg.coeFn_toLp] with x hx; ext v
  simp only [add_apply, ContinuousLinearMap.precompL_apply, ContinuousLinearMap.precompR_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
    hx, innerSL_apply_apply, ← toDual_gradient (f := φ) (x := x),
    InnerProductSpace.toDual_apply_apply]
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]; ring
private lemma value_w1pLipschitzSMul_ae {φ : E → ℝ} {M : ℝ} {K : ℝ≥0} (hM : 0 ≤ M)
    (hφ_bdd : ∀ x ∈ Ω, |φ x| ≤ M) (hφ_lip : LipschitzOnWith K φ (Ω : Set E)) (u : W1p μ Ω 2) :
    ∀ᵐ x ∂μ.restrict Ω, W1p.value (w1pLipschitzSMul hM hφ_bdd hφ_lip u) x = φ x * W1p.value u x :=
  (memLp_w1pLipschitz_val hM hφ_bdd hφ_lip u).coeFn_toLp.mono fun _ hx ↦ by
    simpa [w1pLipschitzSMul] using hx
private lemma gradient_w1pLipschitzSMul_ae {φ : E → ℝ} {M : ℝ} {K : ℝ≥0} (hM : 0 ≤ M)
    (hφ_bdd : ∀ x ∈ Ω, |φ x| ≤ M) (hφ_lip : LipschitzOnWith K φ (Ω : Set E)) (u : W1p μ Ω 2) :
    ∀ᵐ x ∂μ.restrict Ω, W1p.gradient (w1pLipschitzSMul hM hφ_bdd hφ_lip u) x =
      φ x • W1p.gradient u x + W1p.value u x • ∇ φ x :=
  (memLp_w1pLipschitz_grad hM hφ_bdd hφ_lip u).coeFn_toLp.mono fun _ hx ↦ by
    simpa [w1pLipschitzSMul] using hx

/-- Multiplication of `g : ComplexW12 μ Ω` by a real-valued bounded Lipschitz function `φ`. -/
def complexW12LipschitzSMul {φ : E → ℝ} {M : ℝ} {K : ℝ≥0}
    (hM : 0 ≤ M) (hφ_bdd : ∀ x ∈ Ω, |φ x| ≤ M) (hφ_lip : LipschitzOnWith K φ (Ω : Set E))
    (g : ComplexW12 μ Ω) : ComplexW12 μ Ω :=
  ofPair (w1pLipschitzSMul hM hφ_bdd hφ_lip g.re) (w1pLipschitzSMul hM hφ_bdd hφ_lip g.im)
theorem toLp_complexW12LipschitzSMul_ae {φ : E → ℝ} {M : ℝ} {K : ℝ≥0}
    (hM : 0 ≤ M) (hφ_bdd : ∀ x ∈ Ω, |φ x| ≤ M) (hφ_lip : LipschitzOnWith K φ (Ω : Set E))
    (g : ComplexW12 μ Ω) : ∀ᵐ x ∂μ.restrict Ω,
      toLp (complexW12LipschitzSMul hM hφ_bdd hφ_lip g) x = (φ x : ℂ) * toLp g x := by
  filter_upwards [toLp_apply_ae (complexW12LipschitzSMul hM hφ_bdd hφ_lip g), toLp_apply_ae g,
    value_w1pLipschitzSMul_ae hM hφ_bdd hφ_lip g.re,
    value_w1pLipschitzSMul_ae hM hφ_bdd hφ_lip g.im] with x h1 h2 hre him
  rw [h1, h2]; dsimp only [complexW12LipschitzSMul]
  rw [rePart_apply, imPart_apply, re_ofPair, im_ofPair, hre, him, rePart_apply, imPart_apply]
  push_cast; ring
theorem reGrad_complexW12LipschitzSMul_ae {φ : E → ℝ} {M : ℝ} {K : ℝ≥0}
    (hM : 0 ≤ M) (hφ_bdd : ∀ x ∈ Ω, |φ x| ≤ M) (hφ_lip : LipschitzOnWith K φ (Ω : Set E))
    (g : ComplexW12 μ Ω) : ∀ᵐ x ∂μ.restrict Ω,
      reGrad (complexW12LipschitzSMul hM hφ_bdd hφ_lip g) x =
        φ x • reGrad g x + W1p.value g.re x • ∇ φ x := by
  simpa [complexW12LipschitzSMul] using gradient_w1pLipschitzSMul_ae hM hφ_bdd hφ_lip g.re
theorem imGrad_complexW12LipschitzSMul_ae {φ : E → ℝ} {M : ℝ} {K : ℝ≥0}
    (hM : 0 ≤ M) (hφ_bdd : ∀ x ∈ Ω, |φ x| ≤ M) (hφ_lip : LipschitzOnWith K φ (Ω : Set E))
    (g : ComplexW12 μ Ω) : ∀ᵐ x ∂μ.restrict Ω,
      imGrad (complexW12LipschitzSMul hM hφ_bdd hφ_lip g) x =
        φ x • imGrad g x + W1p.value g.im x • ∇ φ x := by
  simpa [complexW12LipschitzSMul] using gradient_w1pLipschitzSMul_ae hM hφ_bdd hφ_lip g.im
theorem IsBoundedSupportW12.complexW12LipschitzSMul {φ : E → ℝ} {M : ℝ} {K : ℝ≥0}
    (hM : 0 ≤ M) (hφ_bdd : ∀ x ∈ Ω, |φ x| ≤ M) (hφ_lip : LipschitzOnWith K φ (Ω : Set E))
    {w : ComplexW12 μ Ω} (hw : IsBoundedSupportW12 Ω w) :
    IsBoundedSupportW12 Ω (complexW12LipschitzSMul hM hφ_bdd hφ_lip w) := by
  obtain ⟨R, hR, hae⟩ := hw; refine ⟨R, hR, ?_⟩
  filter_upwards [toLp_complexW12LipschitzSMul_ae hM hφ_bdd hφ_lip w, hae] with _ hmul hx hRx
  rw [hmul, hx hRx, mul_zero]
private lemma w1p_grad_ae_zero_of_outside_ball {u : W1p μ Ω 2} {R : ℝ}
    (hval : ∀ᵐ x ∂μ.restrict Ω, R ≤ ‖x‖ → W1p.value u x = 0) :
    ∀ᵐ x ∂μ.restrict Ω, R < ‖x‖ → W1p.gradient u x = 0 := by
  have hv : ∀ᵐ x ∂μ.restrict Ω, x ∉ closedBall (0 : E) R → W1p.value u x = 0 :=
    hval.mono fun _ h hx ↦ h (le_of_not_ge (by simpa [mem_closedBall_zero_iff] using hx))
  filter_upwards [W1p.gradient_ae_eq_zero_of_value_ae_eq_zero_of_isClosed
    isClosed_closedBall hv] with x hx hlt using hx (by simpa [mem_closedBall_zero_iff] using hlt)
theorem reGrad_ae_eq_zero_of_isBoundedSupportW12 {w : ComplexW12 μ Ω} {R : ℝ}
    (hae : ∀ᵐ x ∂μ.restrict Ω, R ≤ ‖x‖ → toLp w x = 0) :
    ∀ᵐ x ∂μ.restrict Ω, R < ‖x‖ → reGrad w x = 0 := by
  rw [reGrad_apply]; refine w1p_grad_ae_zero_of_outside_ball ((toLp_apply_ae w).and hae |>.mono
    fun _ ⟨h1, h2⟩ hR ↦ by simpa [rePart_apply] using congrArg Complex.re (h1.symm.trans (h2 hR)))
theorem imGrad_ae_eq_zero_of_isBoundedSupportW12 {w : ComplexW12 μ Ω} {R : ℝ}
    (hae : ∀ᵐ x ∂μ.restrict Ω, R ≤ ‖x‖ → toLp w x = 0) :
    ∀ᵐ x ∂μ.restrict Ω, R < ‖x‖ → imGrad w x = 0 := by
  rw [imGrad_apply]; refine w1p_grad_ae_zero_of_outside_ball ((toLp_apply_ae w).and hae |>.mono
    fun _ ⟨h1, h2⟩ hR ↦ by simpa [imPart_apply] using congrArg Complex.im (h1.symm.trans (h2 hR)))
/-- Radial Lipschitz truncation `ζ_R g` of `g : ComplexW12 μ Ω`. -/
def radialCutoffSMul {R : ℝ} (hR : 0 < R) (g : ComplexW12 μ Ω) : ComplexW12 μ Ω :=
  complexW12LipschitzSMul zero_le_one (fun x _ ↦ abs_radialCutoff_le_one R x)
    (lipschitzWith_radialCutoff hR).lipschitzOnWith g
theorem radialCutoffSMul_def {R : ℝ} (hR : 0 < R) (g : ComplexW12 μ Ω) : radialCutoffSMul hR g =
    complexW12LipschitzSMul zero_le_one (fun x _ ↦ abs_radialCutoff_le_one R x)
      (lipschitzWith_radialCutoff hR).lipschitzOnWith g := by rfl
/-- Squared radial Lipschitz truncation `ζ_R² g` of `g : ComplexW12 μ Ω`. -/
def radialCutoffSqSMul {R : ℝ} (hR : 0 < R) (g : ComplexW12 μ Ω) : ComplexW12 μ Ω :=
  radialCutoffSMul hR (radialCutoffSMul hR g)
theorem radialCutoffSqSMul_def {R : ℝ} (hR : 0 < R) (g : ComplexW12 μ Ω) :
    radialCutoffSqSMul hR g = radialCutoffSMul hR (radialCutoffSMul hR g) := by rfl
theorem isBoundedSupportW12_radialCutoffSMul {R : ℝ} (hR : 0 < R) (g : ComplexW12 μ Ω) :
    IsBoundedSupportW12 Ω (radialCutoffSMul hR g) := by
  refine ⟨2 * R, by positivity, ?_⟩
  filter_upwards [toLp_complexW12LipschitzSMul_ae zero_le_one
    (fun x _ ↦ abs_radialCutoff_le_one R x) (lipschitzWith_radialCutoff hR).lipschitzOnWith g]
    with x hx h2R
  rw [radialCutoffSMul, hx, radialCutoff_eq_zero_of_two_mul_le_norm hR h2R, Complex.ofReal_zero,
    zero_mul]
theorem isBoundedSupportW12_radialCutoffSqSMul {R : ℝ} (hR : 0 < R) (g : ComplexW12 μ Ω) :
    IsBoundedSupportW12 Ω (radialCutoffSqSMul hR g) :=
  (isBoundedSupportW12_radialCutoffSMul hR g).complexW12LipschitzSMul zero_le_one
    (fun x _ ↦ abs_radialCutoff_le_one R x) (lipschitzWith_radialCutoff hR).lipschitzOnWith
private def w1pRadialCutoffNat (n : ℕ) (u : W1p μ Ω 2) : W1p μ Ω 2 :=
  w1pLipschitzSMul zero_le_one (fun x _ ↦ abs_radialCutoff_le_one ((n : ℝ) + 1) x)
    (lipschitzWith_radialCutoff (Nat.cast_add_one_pos n)).lipschitzOnWith u
private lemma tendsto_w1pRadialCutoffNat (u : W1p μ Ω 2) :
    Tendsto (fun n ↦ w1pRadialCutoffNat n u) atTop (𝓝 u) := by
  rw [W1p.tendsto_iff_value_gradient]; let ζ (n : ℕ) : E → ℝ := radialCutoff ((n : ℝ) + 1)
  have hRn (n : ℕ) : 0 < (n : ℝ) + 1 := Nat.cast_add_one_pos n
  have hlt_nat {x : E} {n : ℕ} (hn : Nat.floor ‖x‖ + 1 ≤ n) : ‖x‖ < (n : ℝ) + 1 := by
    have : (Nat.floor ‖x‖ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [Nat.lt_floor_add_one ‖x‖]
  have hv_ae (n : ℕ) : ∀ᵐ x ∂μ.restrict Ω,
      W1p.value (w1pRadialCutoffNat n u) x - W1p.value u x = (ζ n x - 1) * W1p.value u x :=
    (value_w1pLipschitzSMul_ae zero_le_one (fun x _ ↦ abs_radialCutoff_le_one _ x)
      (lipschitzWith_radialCutoff (hRn n)).lipschitzOnWith u).mono fun x hv ↦ by
        dsimp only [w1pRadialCutoffNat, ζ]; rw [hv]; ring
  have hg_ae (n : ℕ) : ∀ᵐ x ∂μ.restrict Ω,
      W1p.gradient (w1pRadialCutoffNat n u) x - W1p.gradient u x =
        (ζ n x - 1) • W1p.gradient u x + W1p.value u x • ∇ (ζ n) x :=
    (gradient_w1pLipschitzSMul_ae zero_le_one (fun x _ ↦ abs_radialCutoff_le_one _ x)
      (lipschitzWith_radialCutoff (hRn n)).lipschitzOnWith u).mono fun x hg ↦ by
        dsimp only [w1pRadialCutoffNat, ζ]; rw [hg]; module
  have h01 (n : ℕ) (x : E) : |ζ n x - 1| ≤ 1 := abs_le.mpr
    ⟨by linarith [radialCutoff_nonneg ((n : ℝ) + 1) x],
      by linarith [radialCutoff_le_one ((n : ℝ) + 1) x]⟩
  refine ⟨tendsto_lp_two_of_dominated (Lp.memLp (W1p.value u)).norm.integrable_sq
    (fun n ↦ (hv_ae n).mono fun x hx ↦ ?_) ((ae_all_iff.mpr hv_ae).mono fun x hx ↦ ?_),
    tendsto_lp_two_of_dominated (((Lp.memLp (W1p.gradient u)).norm.integrable_sq.const_mul 2).add
      ((Lp.memLp (W1p.value u)).norm.integrable_sq.const_mul 2))
      (fun n ↦ (hg_ae n).and (ae_restrict_mem Ω.isOpen.measurableSet) |>.mono fun x ⟨hx, hΩ⟩ ↦ ?_)
      ((ae_all_iff.mpr hg_ae).mono fun x hx ↦ ?_)⟩
  · rw [hx, norm_mul, mul_pow, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [h01 n x, abs_nonneg (ζ n x - 1)])
  · filter_upwards [eventually_ge_atTop (Nat.floor ‖x‖ + 1)] with n hn
    rw [hx n]; dsimp only [ζ]; rw [radialCutoff_eq_one_of_norm_le (hRn n) (hlt_nat hn).le]; simp
  · rw [hx]
    have hgn : ‖∇ (ζ n) x‖ ≤ 1 := by
      have h1 := norm_gradient_le_of_lipschitzOnWith
        (lipschitzWith_radialCutoff (hRn n)).lipschitzOnWith x hΩ
      rw [Real.coe_toNNReal _ (by positivity)] at h1
      exact h1.trans (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (hRn n).le)
    have hA : ‖(ζ n x - 1) • W1p.gradient u x‖ ≤ ‖W1p.gradient u x‖ := by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _) (h01 n x)
    have hB : ‖W1p.value u x • ∇ (ζ n) x‖ ≤ ‖W1p.value u x‖ := by
      rw [norm_smul]; exact mul_le_of_le_one_right (norm_nonneg _) hgn
    have hsq2 := pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add hA hB)) 2
    dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (‖W1p.gradient u x‖ - ‖W1p.value u x‖)]
  · filter_upwards [eventually_ge_atTop (Nat.floor ‖x‖ + 1)] with n hn
    rw [hx n]; dsimp only [ζ]; rw [radialCutoff_eq_one_of_norm_le (hRn n) (hlt_nat hn).le,
      gradient_radialCutoff_eq_zero_of_lt (hRn n) (hlt_nat hn)]; simp
/-- Radial Lipschitz truncations `ζ_{n+1} g` converge strongly to `g` in `ComplexW12 μ Ω`. -/
theorem tendsto_radialCutoffSMul_nat (g : ComplexW12 μ Ω) :
    Tendsto (fun n : ℕ ↦ radialCutoffSMul (Nat.cast_add_one_pos n) g) atTop (𝓝 g) := by
  let reT := (ofRealW1p.continuous.tendsto g.re).comp (tendsto_w1pRadialCutoffNat g.re)
  have h := reT.add (((ofRealW1p.continuous.tendsto g.im).comp
    (tendsto_w1pRadialCutoffNat g.im)).const_smul Complex.I)
  rw [ofRealW1p_re_add_I_smul_im] at h
  refine h.congr fun n ↦ ext_re_im ?_ ?_ <;>
    simp only [Function.comp_apply, re_add, im_add, re_ofRealW1p, im_ofRealW1p, re_smul, im_smul,
      Complex.I_re, Complex.I_im, zero_smul, one_smul, sub_zero, add_zero, zero_add,
      radialCutoffSMul, complexW12LipschitzSMul, re_ofPair, im_ofPair, w1pRadialCutoffNat]
end LipschitzMultipliers
/-! ### Section 4: Couette `H²(ℝ)` unweighted operator-domain counterexample -/
section CouetteWitness
/-- Smooth witness `g(y) = (1 + y²)^{-1/2}` in `H²(ℝ)` with `i k y g ∉ L²(ℝ)` for `k ≠ 0`. -/
def couetteUnweightedH2Witness (y : ℝ) : ℂ := (((1 + y ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
theorem couetteUnweightedH2Witness_def (y : ℝ) :
    couetteUnweightedH2Witness y = (((1 + y ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by rfl
/-- Linear Couette profile `v(y) = y` on `Ω = ℝ` satisfies all standing 1D hypotheses (`m = 1`). -/
theorem couette_profile_satisfies_hypotheses : IsUnboundedCrossSection1D ⊤ ∧
    HasNonvanishingDerivUpTo 1 (fun y : ℝ ↦ y) (closure ((⊤ : Opens ℝ) : Set ℝ)) ∧
    IsNondegenerateAtInfinity (fun y : ℝ ↦ y) ⊤ := by
  refine ⟨IsUnboundedCrossSection1D.top, ?_, ?_⟩
  · rw [hasNonvanishingDerivUpTo_iff, Opens.coe_top, closure_univ]
    refine ⟨le_rfl, contDiffOn_id, fun y _ ↦ ?_⟩
    rw [Finset.Icc_self, Finset.sum_singleton, iteratedDerivWithin_one, derivWithin_univ]
    change 0 < |deriv id y|; rw [deriv_id]; norm_num
  · rw [isNondegenerateAtInfinity_iff_eventually_ge IsUnboundedCrossSection1D.top]
    refine ⟨1, zero_lt_one, 1, zero_lt_one, fun y _ _ ↦ ?_⟩
    rw [Opens.coe_top, closure_univ, derivWithin_univ]; change (1 : ℝ) ≤ |deriv id y|
    rw [deriv_id]; norm_num
private def couetteReal (y : ℝ) : ℝ := (1 + y ^ 2) ^ (-(1 / 2 : ℝ))
private lemma couetteReal_nonneg (y : ℝ) : 0 ≤ couetteReal y := Real.rpow_nonneg (by positivity) _
private lemma hasDerivAt_couetteReal (y : ℝ) :
    HasDerivAt couetteReal (-(y * (1 + y ^ 2) ^ (-(3 / 2 : ℝ)))) y := by
  have h := ((hasDerivAt_pow 2 y).const_add 1).rpow_const (p := -(1 / 2 : ℝ))
    (Or.inl (by positivity))
  rw [show (-(1 / 2 : ℝ) - 1) = -(3 / 2 : ℝ) by norm_num] at h; exact h.congr_deriv (by ring)
private lemma hasDerivAt_deriv_couetteReal (y : ℝ) : HasDerivAt (deriv couetteReal)
    (-(1 + y ^ 2) ^ (-(3 / 2 : ℝ)) + 3 * y ^ 2 * (1 + y ^ 2) ^ (-(5 / 2 : ℝ))) y := by
  rw [show deriv couetteReal = fun t : ℝ ↦ -(t * (1 + t ^ 2) ^ (-(3 / 2 : ℝ))) from
    funext fun t ↦ (hasDerivAt_couetteReal t).deriv]
  have h := ((hasDerivAt_pow 2 y).const_add 1).rpow_const (p := -(3 / 2 : ℝ))
    (Or.inl (by positivity))
  rw [show (-(3 / 2 : ℝ) - 1) = -(5 / 2 : ℝ) by norm_num] at h
  exact ((hasDerivAt_id' y).mul h).neg.congr_deriv (by ring)
private lemma contDiff_couetteReal : ContDiff ℝ 2 couetteReal :=
  ((contDiff_const.add (contDiff_id.pow 2) : ContDiff ℝ 2 _)).rpow_const_of_ne fun _ ↦ by positivity
private lemma memLp_couetteReal : MemLp couetteReal 2 volume := by
  rw [memLp_two_iff_integrable_sq contDiff_couetteReal.continuous.aestronglyMeasurable]
  refine integrable_inv_one_add_sq.congr (ae_of_all _ fun y ↦ ?_); symm; dsimp only [couetteReal]
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num [Real.rpow_neg_one]
private lemma deriv_ofReal_eq {f f' : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (f' y) y) :
    deriv (fun y : ℝ ↦ ((f y : ℝ) : ℂ)) = fun y ↦ ((deriv f y : ℝ) : ℂ) :=
  funext fun y ↦ (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hf y)).deriv.trans
    (by simp [(hf y).deriv])
/-- `couetteUnweightedH2Witness` is `C²` and belongs to `H²(ℝ)` (`g, g', g'' ∈ L²(ℝ)`), yet for
every `ν > 0` and `k ≠ 0` the formal shear expression `-ν g'' + i k y g` is not in `L²(ℝ)`. -/
theorem couetteUnweightedH2Witness_mem_H2_and_not_memLp_shear :
    ContDiff ℝ 2 couetteUnweightedH2Witness ∧ MemLp couetteUnweightedH2Witness 2 volume ∧
      MemLp (deriv couetteUnweightedH2Witness) 2 volume ∧
      MemLp (iteratedDeriv 2 couetteUnweightedH2Witness) 2 volume ∧
      ∀ ⦃ν k : ℝ⦄, 0 < ν → k ≠ 0 → ¬ MemLp (fun y : ℝ ↦
        -(ν : ℂ) * iteratedDeriv 2 couetteUnweightedH2Witness y +
          Complex.I * (k : ℂ) * (y : ℂ) * couetteUnweightedH2Witness y) 2 volume := by
  have hd1 : deriv couetteUnweightedH2Witness = fun y : ℝ ↦ ((deriv couetteReal y : ℝ) : ℂ) :=
    deriv_ofReal_eq hasDerivAt_couetteReal
  have hd2 : iteratedDeriv 2 couetteUnweightedH2Witness =
      fun y : ℝ ↦ ((deriv (deriv couetteReal) y : ℝ) : ℂ) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    exact deriv_ofReal_eq hasDerivAt_deriv_couetteReal
  have hm1_real : MemLp (deriv couetteReal) 2 volume := by
    refine memLp_couetteReal.of_le
      (contDiff_couetteReal.continuous_deriv (by norm_num)).aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    have hpos : 0 < 1 + y ^ 2 := by positivity
    rw [(hasDerivAt_couetteReal y).deriv, Real.norm_eq_abs, abs_neg, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hpos _), Real.norm_of_nonneg (couetteReal_nonneg y)]
    have hy : |y| ≤ (1 + y ^ 2) ^ (1 : ℝ) := by rw [Real.rpow_one]; cases abs_cases y <;> nlinarith
    exact (mul_le_mul_of_nonneg_right hy (by positivity)).trans_eq
      (by dsimp [couetteReal]; rw [← Real.rpow_add hpos]; norm_num)
  have hm2_real : MemLp (deriv (deriv couetteReal)) 2 volume := by
    have hcont2 : Continuous (deriv (deriv couetteReal)) := by
      simpa [iteratedDeriv_succ] using contDiff_couetteReal.continuous_iteratedDeriv 2 le_rfl
    refine (memLp_couetteReal.const_smul (4 : ℝ)).of_le hcont2.aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    have hpos : 0 < 1 + y ^ 2 := by positivity
    rw [(hasDerivAt_deriv_couetteReal y).deriv, Real.norm_eq_abs, Pi.smul_apply, smul_eq_mul,
      Real.norm_of_nonneg (mul_nonneg (by positivity) (couetteReal_nonneg y))]
    have ht1 : (1 + y ^ 2) ^ (-(3 / 2 : ℝ)) ≤ couetteReal y :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg y]) (by norm_num)
    have ht2 : y ^ 2 * (1 + y ^ 2) ^ (-(5 / 2 : ℝ)) ≤ couetteReal y :=
      calc y ^ 2 * (1 + y ^ 2) ^ (-(5 / 2 : ℝ))
          ≤ (1 + y ^ 2) ^ (1 : ℝ) * (1 + y ^ 2) ^ (-(5 / 2 : ℝ)) := by
            rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ couetteReal y := by rw [← Real.rpow_add hpos]; norm_num; exact ht1
    have hnn3 : 0 ≤ 3 * y ^ 2 * (1 + y ^ 2) ^ (-(5 / 2 : ℝ)) := by positivity
    have htri := abs_add_le (-(1 + y ^ 2) ^ (-(3 / 2 : ℝ)))
      (3 * y ^ 2 * (1 + y ^ 2) ^ (-(5 / 2 : ℝ)))
    rw [abs_neg, abs_of_pos (Real.rpow_pos_of_pos hpos _), abs_of_nonneg hnn3] at htri; linarith
  have hm2 : MemLp (iteratedDeriv 2 couetteUnweightedH2Witness) 2 volume :=
    hd2 ▸ Complex.ofRealCLM.comp_memLp' hm2_real
  refine ⟨Complex.ofRealCLM.contDiff.comp contDiff_couetteReal,
    Complex.ofRealCLM.comp_memLp' memLp_couetteReal,
    hd1 ▸ Complex.ofRealCLM.comp_memLp' hm1_real, hm2, fun ν k hν hk hmem ↦ ?_⟩
  have hm_diff : MemLp (fun y : ℝ ↦ -(ν : ℂ) * iteratedDeriv 2 couetteUnweightedH2Witness y)
      2 volume := (hm2.const_smul ν).of_le (aestronglyMeasurable_const.mul hm2.aestronglyMeasurable)
    (ae_of_all _ fun y ↦ by rw [Pi.smul_apply, Complex.real_smul, norm_mul, norm_mul, norm_neg,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν])
  have hdrift : MemLp (fun y : ℝ ↦ Complex.I * (k : ℂ) * (y : ℂ) * couetteUnweightedH2Witness y)
      2 volume := (hmem.sub hm_diff).congr_norm ((hmem.sub hm_diff).aestronglyMeasurable.congr
    (ae_of_all _ fun _ ↦ by simp)) (ae_of_all _ fun _ ↦ by simp)
  have hint := (hdrift.integrable_norm_pow two_ne_zero).integrableOn (s := Ici (1 : ℝ))
  have hc_pos : 0 < k ^ 2 / 2 := div_pos (sq_pos_of_ne_zero hk) two_pos
  have hle (y : ℝ) (hy : y ∈ Ici (1 : ℝ)) :
      k ^ 2 / 2 ≤ ‖Complex.I * (k : ℂ) * (y : ℂ) * couetteUnweightedH2Witness y‖ ^ 2 := by
    have hy1 : 1 ≤ y := hy; have hpos : 0 < 1 + y ^ 2 := by positivity
    have hsq_u : ‖couetteUnweightedH2Witness y‖ ^ 2 = (1 + y ^ 2)⁻¹ := by
      rw [couetteUnweightedH2Witness_def, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos.le]; norm_num [Real.rpow_neg_one]
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
      sq_abs, hsq_u]
    rw [div_le_iff₀ two_pos, show k ^ 2 * y ^ 2 * (1 + y ^ 2)⁻¹ * 2 =
      k ^ 2 * (2 * y ^ 2 / (1 + y ^ 2)) by ring]
    have hge1 : 1 ≤ 2 * y ^ 2 / (1 + y ^ 2) := (le_div_iff₀ hpos).mpr (by nlinarith)
    nlinarith [sq_pos_of_ne_zero hk]
  have htop : ∫⁻ _ in Ici (1 : ℝ), ENNReal.ofReal (k ^ 2 / 2) = ⊤ := by
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ici,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne']
  refine (lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ici fun y hy ↦ ?_) hint.2).ne htop
  rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]; exact ENNReal.ofReal_le_ofReal (hle y hy)
end CouetteWitness

end Papers.arxiv_2510_13097
end
