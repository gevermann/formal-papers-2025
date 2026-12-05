module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitali Vougalter, "Solvability of some
   integro-differential equations with the bi-Laplacian and transport", arXiv:2509.11515,
   https://arxiv.org/abs/2509.11515, DOI: https://doi.org/10.1007/s44007-026-00194-0. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_11515/README.md.
-/

public import Papers.arxiv_2509_11515.Defs
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.Convolution
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Sobolev.WeakDeriv.TemperedDistribution

/-!
# Whole-Line Fourier-Plancherel Sobolev Calculus

This module develops the Fourier-Plancherel calculus on $L^2(\mathbb{R})$ and $H^4(\mathbb{R})$
needed for the whole-line solvability and kernel-approximation theorems (`arXiv:2509.11515`,
under standard Lean axioms).

## Main declarations

* `Papers.arxiv_2509_11515.coeFn_realPlancherelTransform_of_integrable`,
  `Papers.arxiv_2509_11515.mem_range_realPlancherelTransform_iff`: $L^1 \cap L^2$ integral
  agreement and almost-everywhere conjugate-symmetry characterization of
  `realPlancherelTransform`.
* `Papers.arxiv_2509_11515.hasWeakLineDerivOn_iff_realPlancherelTransform`,
  `Papers.arxiv_2509_11515.realPlancherelTransform_h4RealDerivL`,
  `Papers.arxiv_2509_11515.realPlancherelTransform_biLaplacianTransportOp`: Plancherel symbol
  identities for weak derivatives and the operator $L_{a,b}$, yielding injectivity
  `realLineBiLaplacianTransportOp_injective` and graph-norm equivalence
  `norm_le_two_mul_h4RealGraphNorm`, `tendsto_h4Real_iff_graphNorm`.
* `Papers.arxiv_2509_11515.h4RealOfMultiplier`: inverse $H^4(\mathbb{R})$ synthesis from bounded
  conjugate-symmetric Fourier multipliers with bounded $p^4$-weighted symbols.
* `Papers.arxiv_2509_11515.realLineConvLp`,
  `Papers.arxiv_2509_11515.realPlancherelTransform_realLineConvLp`: Young's
  $L^1(\mathbb{R}) * L^2(\mathbb{R}) \to L^2(\mathbb{R})$ convolution operator and Plancherel
  convolution identity $\widehat{G * f}(p) = \sqrt{2\pi}\,\widehat{G}(p)\widehat{f}(p)$.

## Source correspondence

* Real-valued Plancherel range and conjugate symmetry (`nfnldbi.tex:584-587`, Remark 2):
  `coeFn_dilate_neg_one_realPlancherelTransform`,
  `realPlancherelTransform_reCLM_bochnerPlancherelEquivReal_symm`,
  `mem_range_realPlancherelTransform_iff`.
* Trivial kernel of $L_{a,b}$, Fourier multiplier synthesis, and Plancherel convolution on
  $\mathbb{R}$ (`nfnldbi.tex:604-680`):
  `realLineBiLaplacianTransportOp_injective`, `h4RealOfMultiplier`,
  `realPlancherelTransform_realLineConvLp`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_11515

open MeasureTheory Filter Topology TopologicalSpace Set ContinuousLinearMap TauCeti
open scoped ENNReal NNReal Convolution FourierTransform SchwartzMap LineDeriv InnerProductSpace

/-! ### Section 1: Plancherel Linearity, Injectivity, and Conjugate Symmetry -/

private def realPlancherelTransformCLM :
    Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℂ 2 (volume : Measure ℝ) :=
  ((Lp.bochnerPlancherelEquivReal ℂ).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ)
    |>.comp (Complex.ofRealCLM.compLpL 2 (volume : Measure ℝ))

private theorem realPlancherelTransformCLM_apply (f : Lp ℝ 2 (volume : Measure ℝ)) :
    realPlancherelTransformCLM f = realPlancherelTransform f := by
  rw [realPlancherelTransformCLM, realPlancherelTransform_def]; rfl

@[simp]
theorem realPlancherelTransform_zero : realPlancherelTransform 0 = 0 := by
  rw [← realPlancherelTransformCLM_apply, map_zero]

theorem realPlancherelTransform_add (f g : Lp ℝ 2 (volume : Measure ℝ)) :
    realPlancherelTransform (f + g) =
      realPlancherelTransform f + realPlancherelTransform g := by
  simp only [← realPlancherelTransformCLM_apply, map_add]

@[simp]
theorem realPlancherelTransform_neg (f : Lp ℝ 2 (volume : Measure ℝ)) :
    realPlancherelTransform (-f) = -realPlancherelTransform f := by
  simp only [← realPlancherelTransformCLM_apply, map_neg]

theorem realPlancherelTransform_sub (f g : Lp ℝ 2 (volume : Measure ℝ)) :
    realPlancherelTransform (f - g) =
      realPlancherelTransform f - realPlancherelTransform g := by
  simp only [← realPlancherelTransformCLM_apply, map_sub]

theorem realPlancherelTransform_smul (c : ℝ) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    realPlancherelTransform (c • f) = c • realPlancherelTransform f := by
  simp only [← realPlancherelTransformCLM_apply, map_smul]

theorem realPlancherelTransform_injective : Function.Injective realPlancherelTransform := by
  intro f g hfg
  have hsub : realPlancherelTransform (f - g) = 0 := by
    rw [realPlancherelTransform_sub, hfg, sub_self]
  have hnorm : ‖f - g‖ = 0 := by rw [← norm_realPlancherelTransform (f - g), hsub, norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

/-- On $L^1(\mathbb{R}) \cap L^2(\mathbb{R})$, `realPlancherelTransform` agrees almost everywhere
with the pointwise integral `realFourierTransform`. -/
theorem coeFn_realPlancherelTransform_of_integrable {f : ℝ → ℝ}
    (hf : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    (realPlancherelTransform (hf₂.toLp f) : ℝ → ℂ) =ᵐ[volume] realFourierTransform f := by
  rw [realPlancherelTransform_def, Lp.bochnerPlancherelEquivReal_def, realFourierTransform_def]
  have hf_c : Integrable (fun x : ℝ ↦ (f x : ℂ)) volume := Complex.ofRealCLM.integrable_comp hf
  have hf₂_c : MemLp (fun x : ℝ ↦ (f x : ℂ)) 2 volume := Complex.ofRealCLM.comp_memLp' hf₂
  have htoLp : Complex.ofRealCLM.compLp (hf₂.toLp f) = hf₂_c.toLp (fun x : ℝ ↦ (f x : ℂ)) := by
    apply Lp.ext
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (hf₂.toLp f), hf₂.coeFn_toLp,
      hf₂_c.coeFn_toLp] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3, Complex.ofRealCLM_apply]
  rw [htoLp]
  exact hf_c.coeFn_bochnerPlancherelEquiv_toLp hf₂_c

private theorem bochnerFourier_conj_real (φ : ℝ → ℂ) (p : ℝ) :
    bochnerFourier (fun x : ℝ ↦ star (φ x)) p = star (bochnerFourier φ (-p)) := by
  rw [bochnerFourier_def, bochnerFourier_def]
  simp only [Complex.real_smul, Complex.star_def, map_mul, Complex.conj_ofReal]
  congr 1; rw [← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [smul_eq_mul, smul_eq_mul, map_mul, ← Complex.exp_conj]
  congr 1; congr 1
  simp only [RCLike.inner_apply, conj_trivial, mul_neg, Complex.ofReal_neg, Complex.ofReal_mul,
    map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring

private theorem continuous_realFourierTransform_aux {G : ℝ → ℝ} (hG : Integrable G volume) :
    Continuous (realFourierTransform G) := by
  have hG_c : Integrable (fun x : ℝ ↦ (G x : ℂ)) volume := Complex.ofRealCLM.integrable_comp hG
  have h_eq : realFourierTransform G = fun p : ℝ ↦
      ((2 * Real.pi) ^ (-(Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) •
        𝓕 (fun x : ℝ ↦ (G x : ℂ)) ((2 * Real.pi)⁻¹ * p) := by
    ext p; rw [realFourierTransform_def]; exact bochnerFourier_eq_smul_fourier _ p
  rw [h_eq]
  exact (continuous_const (y := ((2 * Real.pi) ^ (-(Module.finrank ℝ ℝ : ℝ) / 2) : ℝ))).smul
    (hG_c.continuous_fourier.comp (by fun_prop : Continuous fun p : ℝ ↦ (2 * Real.pi)⁻¹ * p))

private def conjLpCLM : Lp ℂ 2 (volume : Measure ℝ) →L[ℝ] Lp ℂ 2 (volume : Measure ℝ) :=
  Complex.conjCLE.toContinuousLinearMap.compLpL 2 (volume : Measure ℝ)

private theorem coeFn_conjLpCLM (g : Lp ℂ 2 (volume : Measure ℝ)) :
    (conjLpCLM g : ℝ → ℂ) =ᵐ[volume] fun p ↦ star (g p) := by
  filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL g] with p hp
  rw [conjLpCLM, hp]; rfl

private theorem dilate_neg_one_involutive (g : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp.dilateLinearIsometryEquiv ℝ ℂ (-1) (by norm_num)
      (Lp.dilateLinearIsometryEquiv ℝ ℂ (-1) (by norm_num) g) = g := by
  have happ := LinearIsometryEquiv.congr_fun
    (Lp.dilateLinearIsometryEquiv_trans (E := ℝ) (H := ℂ) (-1) (-1) (by norm_num) (by norm_num)) g
  dsimp only [LinearIsometryEquiv.trans_apply] at happ
  have hid := LinearIsometryEquiv.congr_fun
    (Lp.dilateLinearIsometryEquiv_one (E := ℝ) (H := ℂ)) g
  rw [happ]; simp [show (-1 : ℝ) * (-1 : ℝ) = 1 by norm_num] at hid ⊢

private theorem bochnerPlancherelEquivReal_conj (w : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp.bochnerPlancherelEquivReal ℂ (conjLpCLM w) =
      Lp.dilateLinearIsometryEquiv ℝ ℂ (-1) (by norm_num)
        (conjLpCLM (Lp.bochnerPlancherelEquivReal ℂ w)) := by
  let dil := (Lp.dilateLinearIsometryEquiv ℝ ℂ (-1) (by norm_num)).toLinearIsometry
  let B := (Lp.bochnerPlancherelEquivReal ℂ).toLinearIsometry
  refine DenseRange.induction_on
    (p := fun g ↦ Lp.bochnerPlancherelEquivReal ℂ (conjLpCLM g) =
      Lp.dilateLinearIsometryEquiv ℝ ℂ (-1) (by norm_num)
        (conjLpCLM (Lp.bochnerPlancherelEquivReal ℂ g)))
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) w
    (isClosed_eq (B.continuous.comp conjLpCLM.continuous)
      (dil.continuous.comp (conjLpCLM.continuous.comp B.continuous))) fun φ ↦ ?_
  change Lp.bochnerPlancherelEquivReal ℂ (conjLpCLM (φ.toLp 2 volume)) =
    Lp.dilateLinearIsometryEquiv ℝ ℂ (-1) (by norm_num)
      (conjLpCLM (Lp.bochnerPlancherelEquivReal ℂ (φ.toLp 2 volume)))
  have hφ_int : Integrable (φ : ℝ → ℂ) volume := φ.integrable
  have hφ₂ : MemLp (φ : ℝ → ℂ) 2 volume := φ.memLp 2 volume
  let ψ : ℝ → ℂ := fun x ↦ star (φ x)
  have hψ_int : Integrable ψ volume :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hφ_int
  have hψ₂ : MemLp ψ 2 volume := Complex.conjCLE.toContinuousLinearMap.comp_memLp' hφ₂
  have htoLp_φ : φ.toLp 2 volume = hφ₂.toLp (φ : ℝ → ℂ) :=
    Lp.ext_iff.mpr ((φ.coeFn_toLp 2 volume).trans hφ₂.coeFn_toLp.symm)
  have htoLp_ψ : conjLpCLM (φ.toLp 2 volume) = hψ₂.toLp ψ := by
    apply Lp.ext
    filter_upwards [coeFn_conjLpCLM (φ.toLp 2 volume), φ.coeFn_toLp 2 volume,
      hψ₂.coeFn_toLp] with x hx1 hx2 hx3; rw [hx1, hx2, hx3]
  rw [htoLp_ψ, htoLp_φ, Lp.bochnerPlancherelEquivReal_def]; apply Lp.ext
  have hqmp : QuasiMeasurePreserving (fun p : ℝ ↦ (-1 : ℝ) • p) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (by norm_num)
  filter_upwards [hψ_int.coeFn_bochnerPlancherelEquiv_toLp hψ₂,
    Lp.coeFn_dilateLinearIsometryEquiv (-1) (by norm_num)
      (conjLpCLM (Lp.bochnerPlancherelEquiv ℝ ℂ (hφ₂.toLp (φ : ℝ → ℂ)))),
    hqmp.ae_eq_comp (coeFn_conjLpCLM (Lp.bochnerPlancherelEquiv ℝ ℂ (hφ₂.toLp (φ : ℝ → ℂ)))),
    hqmp.ae_eq_comp (hφ_int.coeFn_bochnerPlancherelEquiv_toLp hφ₂)] with p hp1 hp2 hp3 hp4
  dsimp only [Function.comp_apply] at hp3 hp4
  rw [hp1, hp2, hp3, hp4, neg_one_smul, abs_neg, abs_one, Real.one_rpow, one_smul]
  exact bochnerFourier_conj_real φ p

/-- Conjugate symmetry of the Plancherel transform of a real-valued $L^2(\mathbb{R})$ function:
$\widehat{f}(-p) = \overline{\widehat{f}(p)}$ almost everywhere. -/
theorem coeFn_dilate_neg_one_realPlancherelTransform (f : Lp ℝ 2 (volume : Measure ℝ)) :
    (Lp.dilateLinearIsometryEquiv ℝ ℂ (-1) (by norm_num) (realPlancherelTransform f) : ℝ → ℂ)
      =ᵐ[volume] fun p : ℝ ↦ star (realPlancherelTransform f p) := by
  have hreal : conjLpCLM (Complex.ofRealCLM.compLp f) = Complex.ofRealCLM.compLp f := by
    apply Lp.ext
    filter_upwards [coeFn_conjLpCLM (Complex.ofRealCLM.compLp f),
      Complex.ofRealCLM.coeFn_compLp f] with x hx1 hx2
    rw [hx1, hx2, Complex.ofRealCLM_apply, Complex.star_def, Complex.conj_ofReal]
  have hconj := bochnerPlancherelEquivReal_conj (Complex.ofRealCLM.compLp f)
  rw [hreal, ← realPlancherelTransform_def] at hconj
  have hdil : Lp.dilateLinearIsometryEquiv ℝ ℂ (-1) (by norm_num) (realPlancherelTransform f) =
      conjLpCLM (realPlancherelTransform f) := by
    conv_lhs => rw [hconj]
    exact dilate_neg_one_involutive (conjLpCLM (realPlancherelTransform f))
  rw [hdil]; exact coeFn_conjLpCLM (realPlancherelTransform f)

/-- Inverse Plancherel synthesis for conjugate-symmetric $g \in L^2(\mathbb{R}; \mathbb{C})$: if
$g(-p) = \overline{g(p)}$ almost everywhere, then the real part of $\mathcal{F}_B^{-1} g$ lies in
$L^2(\mathbb{R}; \mathbb{R})$ and has `realPlancherelTransform` equal to $g$. -/
theorem realPlancherelTransform_reCLM_bochnerPlancherelEquivReal_symm
    {g : Lp ℂ 2 (volume : Measure ℝ)}
    (hg : (Lp.dilateLinearIsometryEquiv ℝ ℂ (-1) (by norm_num) g : ℝ → ℂ) =ᵐ[volume]
      fun p : ℝ ↦ star (g p)) :
    realPlancherelTransform
      (Complex.reCLM.compLp ((Lp.bochnerPlancherelEquivReal ℂ).symm g)) = g := by
  have hg_eq : Lp.dilateLinearIsometryEquiv ℝ ℂ (-1) (by norm_num) g = conjLpCLM g :=
    Lp.ext_iff.mpr (hg.trans (coeFn_conjLpCLM g).symm)
  set w := (Lp.bochnerPlancherelEquivReal ℂ).symm g
  have hw_conj : conjLpCLM w = w := by
    apply (Lp.bochnerPlancherelEquivReal ℂ).injective
    rw [bochnerPlancherelEquivReal_conj w, (Lp.bochnerPlancherelEquivReal ℂ).apply_symm_apply,
      ← hg_eq, dilate_neg_one_involutive]
  have hw_real : Complex.ofRealCLM.compLp (Complex.reCLM.compLp w) = w := by
    apply Lp.ext
    have hc : (conjLpCLM w : ℝ → ℂ) =ᵐ[volume] w := by rw [hw_conj]
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (Complex.reCLM.compLp w),
      Complex.reCLM.coeFn_compLp w, coeFn_conjLpCLM w, hc] with x hx1 hx2 hx3 hx4
    rw [hx1, hx2, Complex.ofRealCLM_apply, Complex.reCLM_apply]
    have him := congrArg Complex.im (hx3.symm.trans hx4)
    simp only [Complex.star_def, Complex.conj_im] at him
    exact Complex.ext rfl (by simp; linarith)
  rw [realPlancherelTransform_def, hw_real]
  exact (Lp.bochnerPlancherelEquivReal ℂ).apply_symm_apply g

/-- Exact characterization of the range of `realPlancherelTransform` by almost-everywhere
conjugate symmetry. -/
theorem mem_range_realPlancherelTransform_iff (g : Lp ℂ 2 (volume : Measure ℝ)) :
    g ∈ Set.range realPlancherelTransform ↔
      (Lp.dilateLinearIsometryEquiv ℝ ℂ (-1) (by norm_num) g : ℝ → ℂ) =ᵐ[volume]
        fun p : ℝ ↦ star (g p) :=
  ⟨fun ⟨f, hf⟩ ↦ hf ▸ coeFn_dilate_neg_one_realPlancherelTransform f,
    fun hg ↦ ⟨_, realPlancherelTransform_reCLM_bochnerPlancherelEquivReal_symm hg⟩⟩

/-! ### Section 2: Weak Derivatives and Differential Symbol in Plancherel Space -/

/-- First-order weak differentiability on $\mathbb{R}$ for $u, u' \in L^2(\mathbb{R})$ is
equivalent to multiplication by $i p$ in Plancherel space. -/
theorem hasWeakLineDerivOn_iff_realPlancherelTransform
    (u u' : Lp ℝ 2 (volume : Measure ℝ)) :
    HasWeakLineDerivOn (volume : Measure ℝ) ⊤ u u' 1 ↔
      (realPlancherelTransform u' : ℝ → ℂ) =ᵐ[volume]
        fun p : ℝ ↦ (Complex.I * (p : ℂ)) * realPlancherelTransform u p := by
  rw [hasWeakLineDerivOn_iff_lineDerivOp_toTemperedDistribution_ofReal_eq]
  set u_c : Lp ℂ 2 (volume : Measure ℝ) := Complex.ofRealCLM.compLp u
  set u'_c : Lp ℂ 2 (volume : Measure ℝ) := Complex.ofRealCLM.compLp u'
  have hfour_iff :
      ∂_{(1 : ℝ)} (Lp.toTemperedDistribution u_c) = Lp.toTemperedDistribution u'_c ↔
        𝓕 (∂_{(1 : ℝ)} (Lp.toTemperedDistribution u_c)) =
          𝓕 (Lp.toTemperedDistribution u'_c) :=
    ⟨fun h ↦ by rw [h], fun h ↦ by
      simpa only [FourierPair.fourierInv_fourier_eq] using
        congrArg (𝓕⁻ : 𝓢'(ℝ, ℂ) → 𝓢'(ℝ, ℂ)) h⟩
  rw [hfour_iff, TemperedDistribution.fourier_lineDerivOp_eq,
    Lp.fourier_toTemperedDistribution_eq, Lp.fourier_toTemperedDistribution_eq]
  set Fu : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 u_c
  set Fu' : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 u'_c
  have hm_temp : (fun ξ : ℝ ↦ ((inner ℝ ξ (1 : ℝ) : ℝ) : ℂ)).HasTemperateGrowth := by
    have : (fun ξ : ℝ ↦ ((inner ℝ ξ (1 : ℝ) : ℝ) : ℂ)) = fun ξ : ℝ ↦ (ξ : ℂ) := by ext ξ; simp
    rw [this]; fun_prop
  have hsmul_apply : ∀ φ : 𝓢(ℝ, ℂ),
      ((2 * (Real.pi : ℂ) * Complex.I) •
        TemperedDistribution.smulLeftCLM ℂ (fun ξ : ℝ ↦ inner ℝ ξ (1 : ℝ))
          (Fu : 𝓢'(ℝ, ℂ))) φ =
        ∫ ξ : ℝ, φ ξ • ((2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) * Fu ξ) := fun φ ↦ by
    rw [smul_apply, TemperedDistribution.smulLeftCLM_apply_apply,
      Lp.toTemperedDistribution_apply, ← integral_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only; rw [SchwartzMap.smulLeftCLM_apply_apply hm_temp]
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial, one_mul]; ring
  have hg_loc : LocallyIntegrable
      (fun ξ : ℝ ↦ (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) * Fu ξ) volume :=
    ((Lp.memLp Fu).locallyIntegrable (by norm_num)).continuous_mul (by fun_prop)
  have hdist_iff :
      (2 * (Real.pi : ℂ) * Complex.I) •
        TemperedDistribution.smulLeftCLM ℂ (fun ξ : ℝ ↦ inner ℝ ξ (1 : ℝ))
          (Fu : 𝓢'(ℝ, ℂ)) = (Fu' : 𝓢'(ℝ, ℂ)) ↔
        (Fu' : ℝ → ℂ) =ᵐ[volume]
          fun ξ : ℝ ↦ (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) * Fu ξ :=
    ⟨fun h ↦ Lp.ae_eq_of_toTemperedDistribution_apply_eq Fu' hg_loc fun φ ↦ by
        rw [← h, hsmul_apply φ],
     fun hae ↦ by
        ext φ
        rw [hsmul_apply φ, Lp.toTemperedDistribution_apply]
        exact integral_congr_ae (hae.mono fun ξ hξ ↦ by dsimp only; rw [hξ])⟩
  rw [hdist_iff]
  have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have hpi_inv_ne : (2 * Real.pi : ℝ)⁻¹ ≠ 0 := inv_ne_zero hpi_ne
  have hR_ae (v : Lp ℝ 2 (volume : Measure ℝ)) : (realPlancherelTransform v : ℝ → ℂ) =ᵐ[volume]
      fun p : ℝ ↦ (|(2 * Real.pi)⁻¹| ^ ((Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) •
        (𝓕 (Complex.ofRealCLM.compLp v) : Lp ℂ 2 volume) ((2 * Real.pi)⁻¹ • p) := by
    rw [realPlancherelTransform_def, Lp.bochnerPlancherelEquivReal_def,
      Lp.bochnerPlancherelEquiv_def, LinearIsometryEquiv.trans_apply]
    exact Lp.coeFn_dilateLinearIsometryEquiv (2 * Real.pi)⁻¹ hpi_inv_ne _
  have hqmp_inv : QuasiMeasurePreserving (fun p : ℝ ↦ (2 * Real.pi)⁻¹ • p) volume volume :=
    Measure.quasiMeasurePreserving_smul volume hpi_inv_ne
  have hqmp_mul : QuasiMeasurePreserving (fun ξ : ℝ ↦ (2 * Real.pi) • ξ) volume volume :=
    Measure.quasiMeasurePreserving_smul volume hpi_ne
  constructor
  · intro hF
    filter_upwards [hR_ae u', hR_ae u, hqmp_inv.ae_eq_comp hF] with p hp' hp hcomp
    dsimp only [Function.comp_apply] at hcomp
    rw [hp', hp, hcomp]
    simp only [Complex.real_smul, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv]
    have hpi_c : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast hpi_ne
    field_simp [hpi_c]; push_cast; ring
  · intro hR
    have hc_c_ne : ((|(2 * Real.pi)⁻¹| ^ ((Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.rpow_pos_of_pos (abs_pos.mpr hpi_inv_ne) _).ne'
    filter_upwards [hqmp_mul.ae_eq_comp (hR_ae u'), hqmp_mul.ae_eq_comp (hR_ae u),
      hqmp_mul.ae_eq_comp hR] with ξ hξ' hξ hcomp
    dsimp only [Function.comp_apply] at hξ' hξ hcomp
    have hcancel : (2 * Real.pi)⁻¹ • ((2 * Real.pi) • ξ) = ξ := by
      rw [smul_smul, inv_mul_cancel₀ hpi_ne, one_smul]
    rw [hcancel] at hξ' hξ; rw [hξ', hξ] at hcomp
    simp only [Complex.real_smul, smul_eq_mul, Complex.ofReal_mul] at hcomp
    apply mul_left_cancel₀ hc_c_ne
    calc ((|(2 * Real.pi)⁻¹| ^ ((Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) : ℂ) * Fu' ξ
        = Complex.I * ((2 : ℂ) * (Real.pi : ℂ) * (ξ : ℂ)) *
            (((|(2 * Real.pi)⁻¹| ^ ((Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) : ℂ) * Fu ξ) := hcomp
      _ = ((|(2 * Real.pi)⁻¹| ^ ((Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) : ℂ) *
            ((2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) * Fu ξ) := by ring

/-- Plancherel transform of the scalar weak derivative of order $j \in \{0, \dots, 4\}$ on
$H^4(\mathbb{R})$: $\widehat{u^{(j)}}(p) = (i p)^j \widehat{u}(p)$ almost everywhere. -/
theorem realPlancherelTransform_h4RealDerivL (j : Fin 5)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 4) :
    (realPlancherelTransform (h4RealDerivL j u) : ℝ → ℂ) =ᵐ[volume]
      fun p : ℝ ↦ (Complex.I * (p : ℂ)) ^ (j : ℕ) *
        realPlancherelTransform (h4RealDerivL 0 u) p := by
  induction j using Fin.induction with
  | zero => filter_upwards with p; simp
  | succ k ih =>
    filter_upwards [(hasWeakLineDerivOn_iff_realPlancherelTransform _ _).mp
      (hasWeakLineDerivOn_h4RealDerivL k u), ih] with p hps hpc
    rw [hps, hpc, Fin.val_succ, Fin.val_castSucc, pow_succ']; ring

private theorem cpow_I_mul_four (p : ℝ) : (Complex.I * (p : ℂ)) ^ (4 : ℕ) = (p : ℂ) ^ 4 := by
  calc (Complex.I * (p : ℂ)) ^ 4 = (Complex.I ^ 2) ^ 2 * (p : ℂ) ^ 4 := by ring
    _ = (p : ℂ) ^ 4 := by rw [Complex.I_sq]; ring

/-- Plancherel transform of the bi-Laplacian-with-transport operator:
$\widehat{L_{a,b} u}(p) = (p^4 - a - i b p)\,\widehat{u}(p)$ almost everywhere. -/
theorem realPlancherelTransform_biLaplacianTransportOp (a b : ℝ)
    (u : Wkp (volume : Measure ℝ) ⊤ 2 4) :
    (realPlancherelTransform (realLineBiLaplacianTransportOp a b u) : ℝ → ℂ) =ᵐ[volume]
      fun p : ℝ ↦ realLineSymbol a b p * realPlancherelTransform (h4RealDerivL 0 u) p := by
  rw [realLineBiLaplacianTransportOp_apply, realPlancherelTransform_sub,
    realPlancherelTransform_sub, realPlancherelTransform_smul, realPlancherelTransform_smul]
  let d4 := realPlancherelTransform (h4RealDerivL 4 u)
  let d1 := realPlancherelTransform (h4RealDerivL 1 u)
  let d0 := realPlancherelTransform (h4RealDerivL 0 u)
  filter_upwards [Lp.coeFn_sub (d4 - b • d1) (a • d0), Lp.coeFn_sub d4 (b • d1),
    Lp.coeFn_smul b d1, Lp.coeFn_smul a d0, realPlancherelTransform_h4RealDerivL 4 u,
    realPlancherelTransform_h4RealDerivL 1 u] with p hs1 hs2 hsb hsa hp4 hp1
  rw [hs1, Pi.sub_apply, hs2, Pi.sub_apply, hsb, Pi.smul_apply, hsa, Pi.smul_apply,
    Complex.real_smul, Complex.real_smul]
  change d4 p - (b : ℂ) * d1 p - (a : ℂ) * d0 p = _
  rw [hp4, hp1, realLineSymbol_apply]
  change (Complex.I * (p : ℂ)) ^ (4 : ℕ) * d0 p -
      (b : ℂ) * ((Complex.I * (p : ℂ)) ^ (1 : ℕ) * d0 p) - (a : ℂ) * d0 p = _
  rw [cpow_I_mul_four]; ring

private theorem norm_sq_realLineSymbol_aux (a b p : ℝ) :
    ‖realLineSymbol a b p‖ ^ 2 = (p ^ 4 - a) ^ 2 + b ^ 2 * p ^ 2 := by
  have hre : (realLineSymbol a b p).re = p ^ 4 - a := by simp [realLineSymbol_apply, pow_succ]
  have him : (realLineSymbol a b p).im = -(b * p) := by
    simp [realLineSymbol_apply, pow_succ, mul_assoc]
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him]; ring

theorem realLineSymbol_ne_zero_of_ne_zero {a b p : ℝ} (hb : b ≠ 0) (hp : p ≠ 0) :
    realLineSymbol a b p ≠ 0 := by
  intro h0
  have hsq : ‖realLineSymbol a b p‖ ^ 2 = 0 := by rw [h0, norm_zero, sq, mul_zero]
  rw [norm_sq_realLineSymbol_aux] at hsq
  linarith [mul_pos (sq_pos_of_ne_zero hb) (sq_pos_of_ne_zero hp), sq_nonneg (p ^ 4 - a)]

theorem realLineSymbol_ne_zero {a b : ℝ} (ha : 0 < a) (hb : b ≠ 0) (p : ℝ) :
    realLineSymbol a b p ≠ 0 := by
  rcases eq_or_ne p 0 with rfl | hp
  · intro h0
    have hsq : ‖realLineSymbol a b 0‖ ^ 2 = 0 := by rw [h0, norm_zero, sq, mul_zero]
    rw [norm_sq_realLineSymbol_aux] at hsq; nlinarith
  · exact realLineSymbol_ne_zero_of_ne_zero hb hp

theorem ae_realLineSymbol_ne_zero (a b : ℝ) :
    ∀ᵐ p : ℝ ∂volume, realLineSymbol a b p ≠ 0 := by
  have hsub : {p : ℝ | realLineSymbol a b p = 0} ⊆ {p : ℝ | p ^ 4 = a} := by
    intro p (hp : realLineSymbol a b p = 0)
    have hsq : ‖realLineSymbol a b p‖ ^ 2 = 0 := by rw [hp, norm_zero, sq, mul_zero]
    rw [norm_sq_realLineSymbol_aux] at hsq
    have hpa : (p ^ 4 - a) ^ 2 = 0 :=
      le_antisymm (by linarith [mul_nonneg (sq_nonneg b) (sq_nonneg p)]) (sq_nonneg _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hpa)
  have hfin : ({p : ℝ | p ^ 4 = a} : Set ℝ).Finite := by
    by_cases hne : ({p : ℝ | p ^ 4 = a} : Set ℝ).Nonempty
    · obtain ⟨p₀, hp₀⟩ := hne
      refine Set.Finite.subset (Set.toFinite ({p₀, -p₀} : Set ℝ)) fun p hp ↦ ?_
      have hfac : (p - p₀) * (p + p₀) * (p ^ 2 + p₀ ^ 2) = 0 := by
        linear_combination hp.trans hp₀.symm
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact (mul_eq_zero.mp h1).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
      · have hp0 : p = 0 :=
          sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg p₀]) (sq_nonneg p))
        have hp₀0 : p₀ = 0 :=
          sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg p]) (sq_nonneg p₀))
        exact Or.inl (hp0.trans hp₀0.symm)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.finite_empty
  rw [ae_iff]
  exact measure_mono_null (fun p hp ↦ hsub (by simpa using hp)) (hfin.measure_zero volume)

/-- The whole-line bi-Laplacian-with-transport operator $L_{a,b} : H^4(\mathbb{R}) \to
L^2(\mathbb{R})$ has trivial kernel. -/
theorem realLineBiLaplacianTransportOp_injective (a b : ℝ) :
    Function.Injective (realLineBiLaplacianTransportOp a b) := by
  intro u₁ u₂ h
  have hplan : realPlancherelTransform (realLineBiLaplacianTransportOp a b (u₁ - u₂)) = 0 := by
    rw [map_sub, h, sub_self, realPlancherelTransform_zero]
  have hae0 : (realPlancherelTransform (h4RealDerivL 0 (u₁ - u₂)) : ℝ → ℂ) =ᵐ[volume] 0 := by
    have hp0 : (realPlancherelTransform
        (realLineBiLaplacianTransportOp a b (u₁ - u₂)) : ℝ → ℂ) =ᵐ[volume] 0 := by
      rw [hplan]; exact Lp.coeFn_zero ℂ 2 volume
    filter_upwards [realPlancherelTransform_biLaplacianTransportOp a b (u₁ - u₂), hp0,
      ae_realLineSymbol_ne_zero a b] with p hp hpz hsym
    exact (mul_eq_zero.mp (hp.symm.trans hpz)).resolve_left hsym
  have hplan_u : realPlancherelTransform (h4RealDerivL 0 (u₁ - u₂)) = 0 :=
    Lp.ext_iff.mpr (hae0.trans (Lp.coeFn_zero ℂ 2 volume).symm)
  have hu0 : h4RealDerivL 0 (u₁ - u₂) = 0 :=
    realPlancherelTransform_injective (hplan_u.trans realPlancherelTransform_zero.symm)
  exact sub_eq_zero.mp (h4RealDerivL_zero_injective (hu0.trans (map_zero (h4RealDerivL 0)).symm))

private theorem norm_sq_lp_complex_eq_integral (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖g‖ ^ 2 = ∫ p : ℝ, ‖g p‖ ^ 2 := by
  rw [← (norm_sq_eq_re_inner (𝕜 := ℂ) g).symm,
    L2.inner_def (𝕜 := ℂ) (E := ℂ) (μ := (volume : Measure ℝ)) g g]
  change Complex.reCLM (∫ p : ℝ, ⟪g p, g p⟫_ℂ) = _
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner g g)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦
    (norm_sq_eq_re_inner (𝕜 := ℂ) (g p)).symm)

private theorem pow_two_mul_le_one_add_pow_eight (j : Fin 5) (p : ℝ) :
    p ^ (2 * (j : ℕ)) ≤ 1 + p ^ 8 := by
  have heq : p ^ (2 * (j : ℕ)) = (p ^ 2) ^ (j : ℕ) := pow_mul p 2 (j : ℕ)
  have hp8 : (p ^ 2) ^ 4 = p ^ 8 := by ring
  have hp8_nn : 0 ≤ p ^ 8 := by rw [← hp8]; positivity
  rw [heq]
  by_cases h1 : p ^ 2 ≤ 1
  · linarith [pow_le_one₀ (n := (j : ℕ)) (sq_nonneg p) h1]
  · push Not at h1
    linarith [pow_le_pow_right₀ h1.le (Nat.lt_succ_iff.mp j.isLt)]

/-- Every scalar weak derivative of order $j \in \{0, \dots, 4\}$ is controlled in
$L^2(\mathbb{R})$ by the graph norm `h4RealGraphNorm`. -/
theorem norm_h4RealDerivL_le_graphNorm (j : Fin 5) (u : Wkp (volume : Measure ℝ) ⊤ 2 4) :
    ‖h4RealDerivL j u‖ ≤ h4RealGraphNorm u := by
  refine (sq_le_sq₀ (norm_nonneg _) (h4RealGraphNorm_nonneg u)).mp ?_
  rw [h4RealGraphNorm_sq, ← norm_realPlancherelTransform (h4RealDerivL j u),
    ← norm_realPlancherelTransform (h4RealDerivL 0 u),
    ← norm_realPlancherelTransform (h4RealDerivL 4 u),
    norm_sq_lp_complex_eq_integral, norm_sq_lp_complex_eq_integral,
    norm_sq_lp_complex_eq_integral]
  set g₀ := realPlancherelTransform (h4RealDerivL 0 u)
  set g₄ := realPlancherelTransform (h4RealDerivL 4 u)
  set gⱼ := realPlancherelTransform (h4RealDerivL j u)
  have hint0 : Integrable (fun p : ℝ ↦ ‖g₀ p‖ ^ 2) volume :=
    (Lp.memLp g₀).integrable_norm_pow (by norm_num)
  have hint4 : Integrable (fun p : ℝ ↦ ‖g₄ p‖ ^ 2) volume :=
    (Lp.memLp g₄).integrable_norm_pow (by norm_num)
  rw [← integral_add hint0 hint4]
  refine integral_mono_ae ((Lp.memLp gⱼ).integrable_norm_pow (by norm_num)) (hint0.add hint4) ?_
  filter_upwards [realPlancherelTransform_h4RealDerivL j u,
    realPlancherelTransform_h4RealDerivL 4 u] with p hpj hp4
  rw [show gⱼ p = (Complex.I * (p : ℂ)) ^ (j : ℕ) * g₀ p from hpj,
    show g₄ p = (Complex.I * (p : ℂ)) ^ (4 : ℕ) * g₀ p from hp4]
  simp only [norm_mul, norm_pow, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hj_eq : (|p| ^ (j : ℕ) * ‖g₀ p‖) ^ 2 = p ^ (2 * (j : ℕ)) * ‖g₀ p‖ ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm (j : ℕ) 2, pow_mul, sq_abs, ← pow_mul]
  have h4_eq : (|p| ^ 4 * ‖g₀ p‖) ^ 2 = p ^ 8 * ‖g₀ p‖ ^ 2 := by
    rw [mul_pow, ← pow_mul, show 4 * 2 = 2 * 4 by norm_num, pow_mul, sq_abs]; ring
  rw [hj_eq, h4_eq]; nlinarith [pow_two_mul_le_one_add_pow_eight j p, sq_nonneg ‖g₀ p‖]

/-- Equivalence upper bound between the full $W^{4,2}(\mathbb{R})$ norm and `h4RealGraphNorm`:
$\|u\|_{W^{4,2}(\mathbb{R})} \le 2 \|u\|_{H^4(\mathbb{R})}$. -/
theorem norm_le_two_mul_h4RealGraphNorm (u : Wkp (volume : Measure ℝ) ⊤ 2 4) :
    ‖u‖ ≤ 2 * h4RealGraphNorm u := by
  refine (sq_le_sq₀ (norm_nonneg u) (mul_nonneg (by norm_num) (h4RealGraphNorm_nonneg u))).mp ?_
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_h4RealDerivL_le_graphNorm 1 u) 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_h4RealDerivL_le_graphNorm 2 u) 2
  have h3 := pow_le_pow_left₀ (norm_nonneg _) (norm_h4RealDerivL_le_graphNorm 3 u) 2
  have h04 := (h4RealGraphNorm_sq u).symm
  rw [norm_sq_h4Real_eq, Fin.sum_univ_five]; linarith

/-- Convergence in $H^4(\mathbb{R})$ (`Wkp (volume : Measure ℝ) ⊤ 2 4`) is equivalent to
convergence to $0$ in `h4RealGraphNorm`. -/
theorem tendsto_h4Real_iff_graphNorm {ι : Type*} {l : Filter ι}
    {u_seq : ι → Wkp (volume : Measure ℝ) ⊤ 2 4} {u : Wkp (volume : Measure ℝ) ⊤ 2 4} :
    Tendsto u_seq l (nhds u) ↔
      Tendsto (fun m ↦ h4RealGraphNorm (u_seq m - u)) l (nhds 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine ⟨fun h ↦ squeeze_zero (fun _ ↦ h4RealGraphNorm_nonneg _)
      (fun _ ↦ h4RealGraphNorm_le_norm _) h, fun h ↦ ?_⟩
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_le_two_mul_h4RealGraphNorm _)
    (by simpa using h.const_mul 2)

/-! ### Section 3: Bounded Multipliers and Inverse $H^4(\mathbb{R})$ Synthesis -/

private theorem ae_norm_le_toReal_eLpNorm_top {m : ℝ → ℂ} (hm_top : eLpNorm m ⊤ volume < ⊤) :
    ∀ᵐ p : ℝ ∂volume, ‖m p‖ ≤ (eLpNorm m ⊤ volume).toReal := by
  filter_upwards [ae_le_eLpNormEssSup (f := m) (μ := volume)] with p hp
  simpa [toReal_eNorm] using ENNReal.toReal_mono hm_top.ne (hp.trans eLpNormEssSup_le_eLpNorm_top)

/-- Pointwise almost-everywhere $L^\infty$ multiplication bound in
$L^2(\mathbb{R}; \mathbb{C})$. -/
theorem norm_lp_le_eLpNorm_top_mul {m : ℝ → ℂ} {g h : Lp ℂ 2 (volume : Measure ℝ)}
    (hm_top : eLpNorm m ⊤ volume < ⊤)
    (h_ae : (h : ℝ → ℂ) =ᵐ[volume] fun p : ℝ ↦ m p * g p) :
    ‖h‖ ≤ (eLpNorm m ⊤ volume).toReal * ‖g‖ := by
  set C := (eLpNorm m ⊤ volume).toReal
  have hC_nn : 0 ≤ C := ENNReal.toReal_nonneg
  rw [Lp.norm_def, Lp.norm_def]
  have hae_norm : ∀ᵐ p : ℝ ∂volume, ‖(h : ℝ → ℂ) p‖ ≤ ‖((C : ℂ) • g : Lp ℂ 2 volume) p‖ := by
    filter_upwards [h_ae, ae_norm_le_toReal_eLpNorm_top hm_top, Lp.coeFn_smul (C : ℂ) g]
      with p hp hmp hsmul
    rw [hp, hsmul, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hC_nn]
    exact mul_le_mul_of_nonneg_right hmp (norm_nonneg (g p))
  calc (eLpNorm h 2 volume).toReal
      ≤ (eLpNorm ((C : ℂ) • g : Lp ℂ 2 volume) 2 volume).toReal :=
        ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
          (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) hae_norm)
    _ = ‖((C : ℂ) • g : Lp ℂ 2 volume)‖ := (Lp.norm_def _).symm
    _ = C * ‖g‖ := by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hC_nn, Lp.norm_def]

private theorem memLp_mul_of_eLpNorm_top {m : ℝ → ℂ} (hm_top : eLpNorm m ⊤ volume < ⊤)
    (g : Lp ℂ 2 (volume : Measure ℝ)) : MemLp (fun p : ℝ ↦ m p * g p) 2 volume := by
  refine MemLp.mono' ((Lp.memLp g).norm.const_mul (eLpNorm m ⊤ volume).toReal)
    ((aestronglyMeasurable_of_eLpNorm_ne_top hm_top.ne).mul (Lp.aestronglyMeasurable g)) ?_
  filter_upwards [ae_norm_le_toReal_eLpNorm_top hm_top] with p hp
  rw [norm_mul]; exact mul_le_mul_of_nonneg_right hp (norm_nonneg (g p))

private def mulTopCLM {m : ℝ → ℂ} (hm_top : eLpNorm m ⊤ volume < ⊤) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℝ] Lp ℂ 2 (volume : Measure ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ (memLp_mul_of_eLpNorm_top hm_top g).toLp (fun p : ℝ ↦ m p * g p)
      map_add' := fun g₁ g₂ ↦ Lp.ext_iff.mpr <| by
        filter_upwards [(memLp_mul_of_eLpNorm_top hm_top (g₁ + g₂)).coeFn_toLp,
          Lp.coeFn_add g₁ g₂, Lp.coeFn_add ((memLp_mul_of_eLpNorm_top hm_top g₁).toLp _)
            ((memLp_mul_of_eLpNorm_top hm_top g₂).toLp _),
          (memLp_mul_of_eLpNorm_top hm_top g₁).coeFn_toLp,
          (memLp_mul_of_eLpNorm_top hm_top g₂).coeFn_toLp] with p hp12 hgadd hpadd hp1 hp2
        rw [hp12, hgadd, Pi.add_apply, hpadd, Pi.add_apply, hp1, hp2, mul_add]
      map_smul' := fun c g ↦ Lp.ext_iff.mpr <| by
        filter_upwards [(memLp_mul_of_eLpNorm_top hm_top (c • g)).coeFn_toLp, Lp.coeFn_smul c g,
          Lp.coeFn_smul c ((memLp_mul_of_eLpNorm_top hm_top g).toLp _),
          (memLp_mul_of_eLpNorm_top hm_top g).coeFn_toLp] with p hpc hgsmul hpsmul hp
        rw [RingHom.id_apply, hpc, hgsmul, Pi.smul_apply, hpsmul, Pi.smul_apply, hp,
          Complex.real_smul, Complex.real_smul]; ring }
    (eLpNorm m ⊤ volume).toReal
    fun g ↦ norm_lp_le_eLpNorm_top_mul hm_top (memLp_mul_of_eLpNorm_top hm_top g).coeFn_toLp

private theorem coeFn_mulTopCLM {m : ℝ → ℂ} (hm_top : eLpNorm m ⊤ volume < ⊤)
    (g : Lp ℂ 2 (volume : Measure ℝ)) :
    (mulTopCLM hm_top g : ℝ → ℂ) =ᵐ[volume] fun p ↦ m p * g p :=
  (memLp_mul_of_eLpNorm_top hm_top g).coeFn_toLp

private theorem abs_pow_four (p : ℝ) : |p| ^ 4 = p ^ 4 := by
  calc |p| ^ 4 = (|p| ^ 2) ^ 2 := by ring
    _ = p ^ 4 := by rw [sq_abs]; ring

private theorem abs_pow_le_one_add_pow_four (j : Fin 5) (p : ℝ) :
    |p| ^ (j : ℕ) ≤ 1 + p ^ 4 := by
  have hp4_nn : 0 ≤ p ^ 4 := by rw [← abs_pow_four]; positivity
  by_cases h1 : |p| ≤ 1
  · linarith [pow_le_one₀ (n := (j : ℕ)) (abs_nonneg p) h1]
  · push Not at h1; linarith [pow_le_pow_right₀ h1.le (Nat.lt_succ_iff.mp j.isLt), abs_pow_four p]

private theorem memLp_deriv_multiplier (f : Lp ℝ 2 (volume : Measure ℝ)) {M : ℝ → ℂ}
    (hM0 : eLpNorm M ⊤ volume < ⊤) (hM4 : eLpNorm (fun p : ℝ ↦ (p : ℂ) ^ 4 * M p) ⊤ volume < ⊤)
    (j : Fin 5) :
    MemLp (fun p : ℝ ↦ (Complex.I * (p : ℂ)) ^ (j : ℕ) * M p * realPlancherelTransform f p)
      2 volume := by
  set C₀ := (eLpNorm M ⊤ volume).toReal
  set C₄ := (eLpNorm (fun p : ℝ ↦ (p : ℂ) ^ 4 * M p) ⊤ volume).toReal
  have hM_meas : AEStronglyMeasurable M volume := aestronglyMeasurable_of_eLpNorm_ne_top hM0.ne
  have hpoly_meas : AEStronglyMeasurable (fun p : ℝ ↦ (Complex.I * (p : ℂ)) ^ (j : ℕ)) volume :=
    (by fun_prop : Continuous (fun p : ℝ ↦ (Complex.I * (p : ℂ)) ^ (j : ℕ))).aestronglyMeasurable
  refine MemLp.mono' ((Lp.memLp (realPlancherelTransform f)).norm.const_mul (C₀ + C₄))
    ((hpoly_meas.mul hM_meas).mul (Lp.aestronglyMeasurable _)) ?_
  filter_upwards [ae_norm_le_toReal_eLpNorm_top hM0, ae_norm_le_toReal_eLpNorm_top hM4]
    with p hp0 hp4
  rw [norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs]
  have hp4' : p ^ 4 * ‖M p‖ ≤ C₄ := by
    simpa [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_pow_four] using hp4
  have hmul_le : |p| ^ (j : ℕ) * ‖M p‖ ≤ C₀ + C₄ :=
    calc |p| ^ (j : ℕ) * ‖M p‖
        ≤ (1 + p ^ 4) * ‖M p‖ :=
          mul_le_mul_of_nonneg_right (abs_pow_le_one_add_pow_four j p) (norm_nonneg _)
      _ = ‖M p‖ + p ^ 4 * ‖M p‖ := by ring
      _ ≤ C₀ + C₄ := add_le_add hp0 hp4'
  exact mul_le_mul_of_nonneg_right hmul_le (norm_nonneg _)

private def derivMultiplierLp (f : Lp ℝ 2 (volume : Measure ℝ)) {M : ℝ → ℂ}
    (hM0 : eLpNorm M ⊤ volume < ⊤) (hM4 : eLpNorm (fun p : ℝ ↦ (p : ℂ) ^ 4 * M p) ⊤ volume < ⊤)
    (j : Fin 5) : Lp ℝ 2 (volume : Measure ℝ) :=
  Complex.reCLM.compLp ((Lp.bochnerPlancherelEquivReal ℂ).symm
    ((memLp_deriv_multiplier f hM0 hM4 j).toLp
      (fun p : ℝ ↦ (Complex.I * (p : ℂ)) ^ (j : ℕ) * M p * realPlancherelTransform f p)))

private theorem realPlancherelTransform_derivMultiplierLp
    (f : Lp ℝ 2 (volume : Measure ℝ)) {M : ℝ → ℂ} (hM_symm : ∀ p : ℝ, M (-p) = star (M p))
    (hM0 : eLpNorm M ⊤ volume < ⊤) (hM4 : eLpNorm (fun p : ℝ ↦ (p : ℂ) ^ 4 * M p) ⊤ volume < ⊤)
    (j : Fin 5) :
    (realPlancherelTransform (derivMultiplierLp f hM0 hM4 j) : ℝ → ℂ) =ᵐ[volume]
      fun p : ℝ ↦ (Complex.I * (p : ℂ)) ^ (j : ℕ) * M p * realPlancherelTransform f p := by
  set hmem := memLp_deriv_multiplier f hM0 hM4 j
  set g_hat := hmem.toLp
    (fun p : ℝ ↦ (Complex.I * (p : ℂ)) ^ (j : ℕ) * M p * realPlancherelTransform f p)
  have hg_symm : (Lp.dilateLinearIsometryEquiv ℝ ℂ (-1) (by norm_num) g_hat : ℝ → ℂ)
      =ᵐ[volume] fun p : ℝ ↦ star (g_hat p) := by
    have hqmp : QuasiMeasurePreserving (fun p : ℝ ↦ (-1 : ℝ) • p) volume volume :=
      Measure.quasiMeasurePreserving_smul volume (by norm_num)
    filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv (-1) (by norm_num) g_hat,
      hqmp.ae_eq_comp hmem.coeFn_toLp, hmem.coeFn_toLp,
      coeFn_dilate_neg_one_realPlancherelTransform f,
      Lp.coeFn_dilateLinearIsometryEquiv (-1) (by norm_num) (realPlancherelTransform f)]
      with p hgd hgc hgp hfs hfd
    dsimp only [Function.comp_apply] at hgc
    have hf_neg : realPlancherelTransform f ((-1 : ℝ) • p) = star (realPlancherelTransform f p) :=
      by simpa using hfd.symm.trans hfs
    have hIp : Complex.I * ((-p : ℝ) : ℂ) = star (Complex.I * (p : ℂ)) := by simp
    rw [hgd, hgc, hgp, hf_neg, neg_one_smul ℝ p, hM_symm p]
    simp only [abs_neg, abs_one, Real.one_rpow, one_smul, hIp, ← star_pow, ← star_mul,
      mul_comm, mul_assoc]
  have heq := realPlancherelTransform_reCLM_bochnerPlancherelEquivReal_symm hg_symm
  change (realPlancherelTransform
    (Complex.reCLM.compLp ((Lp.bochnerPlancherelEquivReal ℂ).symm g_hat)) : ℝ → ℂ) =ᵐ[volume] _
  rw [heq]; exact hmem.coeFn_toLp

/-- Inverse Sobolev synthesis on $H^4(\mathbb{R})$: given $f \in L^2(\mathbb{R})$ and a
conjugate-symmetric multiplier $M : \mathbb{R} \to \mathbb{C}$ with $M, p^4 M \in
L^\infty(\mathbb{R})$, constructs $u \in H^4(\mathbb{R})$ whose Plancherel transform is
$M(p)\,\widehat{f}(p)$. -/
def h4RealOfMultiplier (f : Lp ℝ 2 (volume : Measure ℝ)) (M : ℝ → ℂ)
    (hM_symm : ∀ p : ℝ, M (-p) = star (M p)) (hM0 : eLpNorm M ⊤ volume < ⊤)
    (hM4 : eLpNorm (fun p : ℝ ↦ (p : ℂ) ^ 4 * M p) ⊤ volume < ⊤) :
    Wkp (volume : Measure ℝ) ⊤ 2 4 :=
  h4RealOfChain (fun j ↦ derivMultiplierLp f hM0 hM4 j) fun k ↦ by
    rw [hasWeakLineDerivOn_iff_realPlancherelTransform]
    filter_upwards [realPlancherelTransform_derivMultiplierLp f hM_symm hM0 hM4 k.succ,
      realPlancherelTransform_derivMultiplierLp f hM_symm hM0 hM4 k.castSucc] with p hps hpc
    rw [hps, hpc, Fin.val_succ, Fin.val_castSucc, pow_succ']; ring

theorem realPlancherelTransform_h4RealDerivL_h4RealOfMultiplier
    (f : Lp ℝ 2 (volume : Measure ℝ)) (M : ℝ → ℂ) (hM_symm : ∀ p : ℝ, M (-p) = star (M p))
    (hM0 : eLpNorm M ⊤ volume < ⊤) (hM4 : eLpNorm (fun p : ℝ ↦ (p : ℂ) ^ 4 * M p) ⊤ volume < ⊤)
    (j : Fin 5) :
    (realPlancherelTransform
      (h4RealDerivL j (h4RealOfMultiplier f M hM_symm hM0 hM4)) : ℝ → ℂ) =ᵐ[volume]
      fun p : ℝ ↦ (Complex.I * (p : ℂ)) ^ (j : ℕ) * M p * realPlancherelTransform f p := by
  rw [h4RealOfMultiplier, h4RealDerivL_h4RealOfChain]
  exact realPlancherelTransform_derivMultiplierLp f hM_symm hM0 hM4 j

theorem realPlancherelTransform_zero_h4RealOfMultiplier
    (f : Lp ℝ 2 (volume : Measure ℝ)) (M : ℝ → ℂ) (hM_symm : ∀ p : ℝ, M (-p) = star (M p))
    (hM0 : eLpNorm M ⊤ volume < ⊤) (hM4 : eLpNorm (fun p : ℝ ↦ (p : ℂ) ^ 4 * M p) ⊤ volume < ⊤) :
    (realPlancherelTransform
      (h4RealDerivL 0 (h4RealOfMultiplier f M hM_symm hM0 hM4)) : ℝ → ℂ) =ᵐ[volume]
      fun p : ℝ ↦ M p * realPlancherelTransform f p := by
  filter_upwards [
    realPlancherelTransform_h4RealDerivL_h4RealOfMultiplier f M hM_symm hM0 hM4 0] with p hp
  simpa using hp

theorem realPlancherelTransform_four_h4RealOfMultiplier
    (f : Lp ℝ 2 (volume : Measure ℝ)) (M : ℝ → ℂ) (hM_symm : ∀ p : ℝ, M (-p) = star (M p))
    (hM0 : eLpNorm M ⊤ volume < ⊤) (hM4 : eLpNorm (fun p : ℝ ↦ (p : ℂ) ^ 4 * M p) ⊤ volume < ⊤) :
    (realPlancherelTransform
      (h4RealDerivL 4 (h4RealOfMultiplier f M hM_symm hM0 hM4)) : ℝ → ℂ) =ᵐ[volume]
      fun p : ℝ ↦ (p : ℂ) ^ 4 * M p * realPlancherelTransform f p := by
  filter_upwards [
    realPlancherelTransform_h4RealDerivL_h4RealOfMultiplier f M hM_symm hM0 hM4 4] with p hp
  simpa [cpow_I_mul_four] using hp

/-! ### Section 4: Young $L^1 * L^2 \to L^2$ Estimate and Plancherel Convolution Formula -/

private theorem realLineConv_eq_convolution (G f : ℝ → ℝ) (x : ℝ) :
    (∫ y : ℝ, G (x - y) * f y) = (G ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f) x := by
  rw [convolution_def]
  simpa only [ContinuousLinearMap.mul_apply', sub_sub_self] using
    integral_sub_left_eq_self (fun t : ℝ ↦ G t * f (x - t)) volume x

/-- Young's $L^1(\mathbb{R}) * L^2(\mathbb{R}) \to L^2(\mathbb{R})$ membership for the convolution
$x \mapsto \int_{\mathbb{R}} G(x - y) f(y)\,dy$. -/
theorem memLp_realLineConv {G f : ℝ → ℝ} (hG : Integrable G volume) (hf : MemLp f 2 volume) :
    MemLp (fun x : ℝ ↦ ∫ y : ℝ, G (x - y) * f y) 2 volume := by
  have heq : (fun x : ℝ ↦ ∫ y : ℝ, G (x - y) * f y) =
      (G ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f) := funext (realLineConv_eq_convolution G f)
  rw [heq, memLp_iff]
  refine (eLpNorm_convolution_le (ContinuousLinearMap.mul ℝ ℝ) hG.aestronglyMeasurable
    hf.aestronglyMeasurable (by norm_num)).trans_lt ?_
  exact ENNReal.mul_lt_top
    (ENNReal.mul_lt_top eNorm_lt_top (memLp_one_iff_integrable.mpr hG).eLpNorm_lt_top)
    hf.eLpNorm_lt_top

/-- Bundled $L^2(\mathbb{R})$ convolution operator $f \mapsto (x \mapsto \int G(x - y) f(y)\,dy)$
for $G \in L^1(\mathbb{R})$. -/
def realLineConvLp {G : ℝ → ℝ} (hG : Integrable G volume)
    (f : Lp ℝ 2 (volume : Measure ℝ)) : Lp ℝ 2 (volume : Measure ℝ) :=
  (memLp_realLineConv hG (Lp.memLp f)).toLp (fun x : ℝ ↦ ∫ y : ℝ, G (x - y) * f y)

theorem realLineConvLp_def {G : ℝ → ℝ} (hG : Integrable G volume)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    realLineConvLp hG f =
      (memLp_realLineConv hG (Lp.memLp f)).toLp (fun x : ℝ ↦ ∫ y : ℝ, G (x - y) * f y) := by rfl

theorem coeFn_realLineConvLp {G : ℝ → ℝ} (hG : Integrable G volume)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    (realLineConvLp hG f : ℝ → ℝ) =ᵐ[volume] fun x : ℝ ↦ ∫ y : ℝ, G (x - y) * f y :=
  (memLp_realLineConv hG (Lp.memLp f)).coeFn_toLp

/-- Almost-everywhere agreement between `realLineConvLp` applied to `nemytskiiLp` and the nonlocal
convolution `realLineNonlocalConv`. -/
theorem coeFn_realLineConvLp_nemytskii {G : ℝ → ℝ} (hG : Integrable G volume)
    {F : ℝ → ℝ → ℝ} {k : ℝ} {h : ℝ → ℝ} {l : ℝ}
    (hF : IsCaratheodoryLipschitz (volume : Measure ℝ) F k h l)
    (v : Wkp (volume : Measure ℝ) ⊤ 2 4) :
    (realLineConvLp hG (nemytskiiLp hF (h4RealDerivL 0 v)) : ℝ → ℝ) =ᵐ[volume]
      realLineNonlocalConv G F v := by
  have hnem := coeFn_nemytskiiLp hF (h4RealDerivL 0 v)
  filter_upwards [coeFn_realLineConvLp hG (nemytskiiLp hF (h4RealDerivL 0 v))] with x hx
  rw [hx, realLineNonlocalConv_apply]
  exact integral_congr_ae (hnem.mono fun y hy ↦ by dsimp only at hy ⊢; rw [hy])

private theorem ae_convolutionExistsAt_of_memLp {G f : ℝ → ℝ}
    (hG : Integrable G volume) (hf : MemLp f 2 volume) :
    ∀ᵐ x : ℝ ∂volume, ConvolutionExistsAt G f x (ContinuousLinearMap.mul ℝ ℝ) volume := by
  have hlconv_le := eLpNorm_lconvolution_le (μ := (volume : Measure ℝ))
    (p := 1) (r := 2) (q := 2) le_rfl (by norm_num) (by norm_num)
    hG.aestronglyMeasurable.eNorm hf.aestronglyMeasurable.eNorm
  have hG1 : eLpNorm (fun t : ℝ ↦ ‖G t‖ₑ) 1 volume < ⊤ := by
    rw [eLpNorm_eNorm G hG.aestronglyMeasurable]
    exact (memLp_one_iff_integrable.mpr hG).eLpNorm_lt_top
  have hf2 : eLpNorm (fun t : ℝ ↦ ‖f t‖ₑ) 2 volume < ⊤ := by
    rw [eLpNorm_eNorm f hf.aestronglyMeasurable]; exact hf.eLpNorm_lt_top
  have hlt_top : eLpNorm ((fun t : ℝ ↦ ‖G t‖ₑ) ⋆ₗ[volume] (fun t : ℝ ↦ ‖f t‖ₑ)) 2 volume < ⊤ :=
    hlconv_le.trans_lt (ENNReal.mul_lt_top hG1 hf2)
  have hm := aemeasurable_lconvolution
    hG.aestronglyMeasurable.eNorm hf.aestronglyMeasurable.eNorm
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
    hm.aestronglyMeasurable] at hlt_top
  simp only [ENNReal.toReal_ofNat, eNorm_eq_self] at hlt_top
  have hlint_lt : ∫⁻ x : ℝ,
      ((fun t : ℝ ↦ ‖G t‖ₑ) ⋆ₗ[volume] (fun t : ℝ ↦ ‖f t‖ₑ)) x ^ (2 : ℝ) ∂volume < ⊤ := by
    by_contra htop; rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at hlt_top; exact lt_irrefl ⊤ hlt_top
  filter_upwards [ae_lt_top' (hm.pow_const (2 : ℝ)) hlint_lt.ne] with x hx
  have hx1 : ((fun t : ℝ ↦ ‖G t‖ₑ) ⋆ₗ[volume] (fun t : ℝ ↦ ‖f t‖ₑ)) x < ⊤ := by
    by_contra htop; rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at hx; exact lt_irrefl ⊤ hx
  refine ⟨(hG.aestronglyMeasurable.mul
    (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving)), ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  refine (lintegral_mono fun t ↦ ?_).trans_lt hx1
  simp [neg_add_eq_sub, ContinuousLinearMap.mul_apply']

private def realLineConvCLM {G : ℝ → ℝ} (hG : Integrable G volume) :
    Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  LinearMap.mkContinuous
    { toFun := realLineConvLp hG
      map_add' := fun f₁ f₂ ↦ Lp.ext_iff.mpr <| by
        have hf12 := Lp.coeFn_add f₁ f₂
        filter_upwards [coeFn_realLineConvLp hG (f₁ + f₂),
          Lp.coeFn_add (realLineConvLp hG f₁) (realLineConvLp hG f₂),
          coeFn_realLineConvLp hG f₁, coeFn_realLineConvLp hG f₂,
          ae_convolutionExistsAt_of_memLp hG (Lp.memLp f₁),
          ae_convolutionExistsAt_of_memLp hG (Lp.memLp f₂)] with x hx12 hxadd hx1 hx2 hex1 hex2
        have hcongr : (∫ y : ℝ, G (x - y) * (f₁ + f₂ : Lp ℝ 2 volume) y) =
            ∫ y : ℝ, G (x - y) * (f₁ y + f₂ y) :=
          integral_congr_ae (hf12.mono fun y hy ↦ by dsimp only; rw [hy, Pi.add_apply])
        rw [hx12, hxadd, Pi.add_apply, hx1, hx2, hcongr,
          realLineConv_eq_convolution G (fun y ↦ f₁ y + f₂ y) x,
          realLineConv_eq_convolution G f₁ x, realLineConv_eq_convolution G f₂ x]
        exact ConvolutionExistsAt.distrib_add hex1 hex2
      map_smul' := fun c f ↦ Lp.ext_iff.mpr <| by
        have hcf := Lp.coeFn_smul c f
        filter_upwards [coeFn_realLineConvLp hG (c • f),
          Lp.coeFn_smul c (realLineConvLp hG f), coeFn_realLineConvLp hG f]
          with x hxc hxsmul hxf
        have hcongr : (∫ y : ℝ, G (x - y) * (c • f : Lp ℝ 2 volume) y) =
            c * ∫ y : ℝ, G (x - y) * f y :=
          (integral_congr_ae (hcf.mono fun y hy ↦ by
            rw [hy, Pi.smul_apply, smul_eq_mul]; ring)).trans (integral_const_mul c _)
        rw [RingHom.id_apply, hxc, hxsmul, Pi.smul_apply, smul_eq_mul, hxf, hcongr] }
    (‖ContinuousLinearMap.mul ℝ ℝ‖ * (eLpNorm G 1 volume).toReal)
    fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coeFn_realLineConvLp hG f),
        funext (realLineConv_eq_convolution G f)]
      have hle := eLpNorm_convolution_le (ContinuousLinearMap.mul ℝ ℝ)
        hG.aestronglyMeasurable (Lp.aestronglyMeasurable f) (p := 2) (by norm_num)
      have hG1 : eLpNorm G 1 volume ≠ ⊤ := (memLp_one_iff_integrable.mpr hG).eLpNorm_lt_top.ne
      have htop_ne : ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ * eLpNorm G 1 volume *
          eLpNorm f 2 volume ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.mul_ne_top eNorm_ne_top hG1) (Lp.eLpNorm_ne_top f)
      calc (eLpNorm (G ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f) 2 volume).toReal
          ≤ (‖ContinuousLinearMap.mul ℝ ℝ‖ₑ * eLpNorm G 1 volume *
              eLpNorm f 2 volume).toReal := ENNReal.toReal_mono htop_ne hle
        _ = ‖ContinuousLinearMap.mul ℝ ℝ‖ * (eLpNorm G 1 volume).toReal *
              (eLpNorm f 2 volume).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_mul, toReal_eNorm]

private theorem eLpNorm_sqrt_two_pi_mul_realFourierTransform_lt_top {G : ℝ → ℝ}
    (hG : Integrable G volume) :
    eLpNorm (fun p : ℝ ↦ (Real.sqrt (2 * Real.pi) : ℂ) * realFourierTransform G p) ⊤ volume < ⊤ :=
  by
  have hm_cont : Continuous (fun p ↦ (Real.sqrt (2 * Real.pi) : ℂ) * realFourierTransform G p) :=
    continuous_const.mul (continuous_realFourierTransform_aux hG)
  rw [eLpNorm_exponent_top hm_cont.aestronglyMeasurable]
  refine (eLpNormEssSup_le_of_ae_eNorm_bound (C := ENNReal.ofReal (∫ x : ℝ, ‖G x‖))
    (Filter.Eventually.of_forall fun p ↦ ?_)).trans_lt ENNReal.ofReal_lt_top
  rw [← ofReal_norm]; apply ENNReal.ofReal_le_ofReal
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr Real.two_pi_pos
  have hft_le : ‖realFourierTransform G p‖ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * ∫ x : ℝ, ‖G x‖ := by
    rw [realFourierTransform_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
    gcongr; refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hexp : -(Complex.I * (p : ℂ) * (x : ℂ)) = ((-(p * x) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le]
  calc Real.sqrt (2 * Real.pi) * ‖realFourierTransform G p‖
      ≤ Real.sqrt (2 * Real.pi) * ((Real.sqrt (2 * Real.pi))⁻¹ * ∫ x : ℝ, ‖G x‖) :=
        mul_le_mul_of_nonneg_left hft_le hsqrt_pos.le
    _ = ∫ x : ℝ, ‖G x‖ := by rw [← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul]

private theorem realFourierTransform_convolution_integrable {G φ : ℝ → ℝ}
    (hG : Integrable G volume) (hφ : Integrable φ volume) (p : ℝ) :
    realFourierTransform (G ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] φ) p =
      (Real.sqrt (2 * Real.pi) : ℂ) * realFourierTransform G p * realFourierTransform φ p := by
  let G_c : ℝ → ℂ := fun x ↦ (G x : ℂ)
  let φ_c : ℝ → ℂ := fun x ↦ (φ x : ℂ)
  have hG_c : Integrable G_c volume := Complex.ofRealCLM.integrable_comp hG
  have hφ_c : Integrable φ_c volume := Complex.ofRealCLM.integrable_comp hφ
  have hconv_eq : (fun x : ℝ ↦ ((G ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] φ) x : ℂ)) =
      (G_c ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] φ_c) := funext fun x ↦ by
    rw [convolution_def, convolution_def, ← integral_complex_ofReal]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
      simp [G_c, φ_c, ContinuousLinearMap.mul_apply'])
  rw [realFourierTransform_def, realFourierTransform_def, realFourierTransform_def]; dsimp only
  rw [hconv_eq, bochnerFourier_eq_smul_fourier, bochnerFourier_eq_smul_fourier,
    bochnerFourier_eq_smul_fourier,
    Real.fourier_mul_convolution_eq hG_c hφ_c ((2 * Real.pi)⁻¹ • p)]
  have hfin : (Module.finrank ℝ ℝ : ℝ) = 1 := by simp
  have hpow : (2 * Real.pi) ^ (-(1 : ℝ) / 2) = (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg Real.two_pi_pos.le,
      Real.sqrt_eq_rpow]
  have hsqrt_ne : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
  rw [hfin, hpow]; simp only [Complex.real_smul, Complex.ofReal_inv]
  field_simp [hsqrt_ne]; ring

/-- **Plancherel Convolution Formula** on $L^1(\mathbb{R}) * L^2(\mathbb{R})$: for
$G \in L^1(\mathbb{R})$ and $f \in L^2(\mathbb{R})$,
$\widehat{G * f}(p) = \sqrt{2\pi}\,\widehat{G}(p)\,\widehat{f}(p)$ almost everywhere. -/
theorem realPlancherelTransform_realLineConvLp {G : ℝ → ℝ} (hG : Integrable G volume)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    (realPlancherelTransform (realLineConvLp hG f) : ℝ → ℂ) =ᵐ[volume]
      fun p : ℝ ↦
        (Real.sqrt (2 * Real.pi) : ℂ) * realFourierTransform G p *
          realPlancherelTransform f p := by
  let hm_top := eLpNorm_sqrt_two_pi_mul_realFourierTransform_lt_top hG
  let multCLM := mulTopCLM hm_top
  suffices h_lp : realPlancherelTransformCLM (realLineConvCLM hG f) =
      multCLM (realPlancherelTransformCLM f) by
    have h_eq : realPlancherelTransform (realLineConvLp hG f) =
        multCLM (realPlancherelTransform f) := by
      simpa [realPlancherelTransformCLM_apply, realLineConvCLM] using h_lp
    rw [h_eq]; exact coeFn_mulTopCLM hm_top (realPlancherelTransform f)
  refine DenseRange.induction_on
    (p := fun g ↦ realPlancherelTransformCLM (realLineConvCLM hG g) =
      multCLM (realPlancherelTransformCLM g))
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) f
    (isClosed_eq (realPlancherelTransformCLM.continuous.comp (realLineConvCLM hG).continuous)
      (multCLM.continuous.comp realPlancherelTransformCLM.continuous)) fun φ ↦ ?_
  change realPlancherelTransformCLM (realLineConvCLM hG (φ.toLp 2 volume)) =
    multCLM (realPlancherelTransformCLM (φ.toLp 2 volume))
  have hφ_int : Integrable (φ : ℝ → ℝ) volume := φ.integrable
  have hφ₂ : MemLp (φ : ℝ → ℝ) 2 volume := φ.memLp 2 volume
  have htoLp_φ : φ.toLp 2 volume = hφ₂.toLp (φ : ℝ → ℝ) :=
    Lp.ext_iff.mpr ((φ.coeFn_toLp 2 volume).trans hφ₂.coeFn_toLp.symm)
  let ψ : ℝ → ℝ := G ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (φ : ℝ → ℝ)
  have hψ_int : Integrable ψ volume := by
    rw [← memLp_one_iff_integrable, memLp_iff]
    refine (eLpNorm_convolution_le (ContinuousLinearMap.mul ℝ ℝ) hG.aestronglyMeasurable
      hφ_int.aestronglyMeasurable le_rfl).trans_lt ?_
    exact ENNReal.mul_lt_top
      (ENNReal.mul_lt_top eNorm_lt_top (memLp_one_iff_integrable.mpr hG).eLpNorm_lt_top)
      (memLp_one_iff_integrable.mpr hφ_int).eLpNorm_lt_top
  have hψ₂ : MemLp ψ 2 volume := by
    have heq : ψ = fun x : ℝ ↦ ∫ y : ℝ, G (x - y) * φ y :=
      funext fun x ↦ (realLineConv_eq_convolution G φ x).symm
    rw [heq]; exact memLp_realLineConv hG hφ₂
  have hconv_toLp : realLineConvCLM hG (φ.toLp 2 volume) = hψ₂.toLp ψ := Lp.ext_iff.mpr <| by
    filter_upwards [coeFn_realLineConvLp hG (φ.toLp 2 volume), hψ₂.coeFn_toLp] with x hx1 hx2
    change (realLineConvLp hG (φ.toLp 2 volume) : ℝ → ℝ) x = _
    rw [hx1, hx2]
    have hcongr : (∫ y : ℝ, G (x - y) * (φ.toLp 2 volume : ℝ → ℝ) y) = ∫ y : ℝ, G (x - y) * φ y :=
      integral_congr_ae ((φ.coeFn_toLp 2 volume).mono fun y hy ↦ by dsimp only; rw [hy])
    rw [hcongr, realLineConv_eq_convolution G φ x]
  rw [hconv_toLp, realPlancherelTransformCLM_apply, realPlancherelTransformCLM_apply, htoLp_φ]
  apply Lp.ext
  filter_upwards [coeFn_realPlancherelTransform_of_integrable hψ_int hψ₂,
    coeFn_mulTopCLM hm_top (realPlancherelTransform (hφ₂.toLp (φ : ℝ → ℝ))),
    coeFn_realPlancherelTransform_of_integrable hφ_int hφ₂] with p hp1 hp2 hp3
  rw [hp1, hp2, hp3]; exact realFourierTransform_convolution_integrable hG hφ_int p

end Papers.arxiv_2509_11515
