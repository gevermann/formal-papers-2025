module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zelin Zhao, Zongyi Li, Kimia Hassibi,
   Kamyar Azizzadenesheli, Junchi Yan, H. Jane Bae, Di Zhou, Anima Anandkumar, "Physics-informed
   Neural-operator Predictive Control for Drag Reduction in Turbulent Flows", arXiv:2510.03360
   (v1), https://arxiv.org/abs/2510.03360. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Homeomorph.Lemmas
public import Papers.arxiv_2510_03360.ChannelFlow

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Fourier Neural Operators, Multiplicative Filter Conditioning, Policy, and Observer Operators

This module formalizes the infinite-dimensional neural-operator architectures of PINO-PC from
Z. Zhao et al., *Physics-informed Neural-operator Predictive Control for Drag Reduction in
Turbulent Flows*, `arXiv:2510.03360v1`, under standard Lean axioms:

1. Continuous-domain Fourier Neural Operator (FNO) spectral-convolution layers on Banach spaces
   `C(D, Fin d → ℝ)`, operator-level continuity, and 2D real Fourier modes on `WallTorus Lx Lz`.
2. Multiplicative Filter Networks (MFNs) with sinusoidal Reynolds-number filters normalized by
   $\mathrm{Re}_m = 100{,}000$ and multi-layer Hadamard recursions.
3. The zero-net-mass-flux policy operator $M_p$, $L^2(\mu_\Gamma)$ orthogonality, operator-norm
   bound, a smooth Hilbert-space policy family with locally uniformly bounded Fréchet derivatives
   over all boundary pressures `pw : C(Γ, ℝ)`, and the policy loss $L_{\mathrm{policy}}$.
4. Dyadic wall-normal positional embeddings, 2D-to-3D feature inflation, and the 3D FNO observer
   operator $M_O$.

## Source correspondence

- Specification file: `texts/3_method.tex` (`arXiv:2510.03360v1`).
- Policy FNO encoder/decoder:
  `FourierLayer`, `fnoModalCoeff`, `fnoPreActivation`, `fnoLayer`, `wallFourierCos`,
  `wallFourierSin`, `wallMean`, `zeroMeanSub`, `zeroMeanSubCLM`, `policyOperator`,
  `paramSinPolicyOperator`.
- Reynolds-number MFN conditioning (`texts/3_method.tex` lines 133–152): `reynoldsScale`,
  `sinusoidalReynoldsFilter`, `MfnStep`, `mfnStepEval`, `mfnHiddenRecursion`, `mfnEval`.
- Policy loss: `defaultPolicyRegWeight`, `episodeStepPolicyLoss`,
  `policyLoss`.
- Observer operator: `posEmbCoord`, `posEmb`, `inflateFeature`, `observerOperator`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_03360

open MeasureTheory Set
open scoped Topology Matrix

/-! ### 1. Continuous-domain Fourier Neural Operator layers and wall-torus Fourier modes -/

private theorem continuous_finset_sum' {ι X M : Type*} [TopologicalSpace X] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι) {f : ι → X → M}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integrable_continuous_of_compact {D : Type*} [TopologicalSpace D] [CompactSpace D]
    [MeasurableSpace D] [OpensMeasurableSpace D] (μD : Measure D) [IsFiniteMeasure μD]
    (f : C(D, ℝ)) : Integrable f μD :=
  (integrable_const ‖f‖).mono' f.continuous.measurable.aestronglyMeasurable
    (Filter.Eventually.of_forall fun s ↦ f.norm_coe_le_norm s)

/-- Embedding of a scalar continuous field `u : C(D, ℝ)` into `C(D, Fin 1 → ℝ)`. -/
def liftScalarChannel {D : Type*} [TopologicalSpace D] (u : C(D, ℝ)) : C(D, Fin 1 → ℝ) :=
  ⟨fun s _ ↦ u s, continuous_pi fun _ ↦ u.continuous⟩

theorem liftScalarChannel_def {D : Type*} [TopologicalSpace D] :
    liftScalarChannel (D := D) = fun u ↦ ⟨fun s _ ↦ u s, continuous_pi fun _ ↦ u.continuous⟩ := by
  rfl

@[simp, grind =]
theorem liftScalarChannel_apply {D : Type*} [TopologicalSpace D] (u : C(D, ℝ)) (s : D)
    (i : Fin 1) : liftScalarChannel u s i = u s := by rfl

/-- Extraction of channel `0` from `v : C(D, Fin 1 → ℝ)`. -/
def projScalarChannel {D : Type*} [TopologicalSpace D] (v : C(D, Fin 1 → ℝ)) : C(D, ℝ) :=
  ⟨fun s ↦ v s 0, (continuous_apply 0).comp v.continuous⟩

theorem projScalarChannel_def {D : Type*} [TopologicalSpace D] :
    projScalarChannel (D := D) =
      fun v ↦ ⟨fun s ↦ v s 0, (continuous_apply 0).comp v.continuous⟩ := by rfl

@[simp, grind =]
theorem projScalarChannel_apply {D : Type*} [TopologicalSpace D] (v : C(D, Fin 1 → ℝ)) (s : D) :
    projScalarChannel v s = v s 0 := by rfl

/-- Weights of a continuous-domain Fourier Neural Operator layer. -/
@[ext]
structure FourierLayer (M d_in d_out : ℕ) where
  /-- Pointwise channel-mixing matrix
  $W \in \mathbb{R}^{d_{\mathrm{out}} \times d_{\mathrm{in}}}$. -/
  localWeight : Matrix (Fin d_out) (Fin d_in) ℝ
  /-- Mode-wise spectral multiplier
  $R_m \in \mathbb{R}^{d_{\mathrm{out}} \times d_{\mathrm{in}}}$. -/
  spectralWeight : Fin M → Matrix (Fin d_out) (Fin d_in) ℝ
  /-- Output channel bias $b \in \mathbb{R}^{d_{\mathrm{out}}}$. -/
  bias : Fin d_out → ℝ

/-- Modal projection $\hat{v}_{m, j} = \int_D \psi_m(s) v_j(s) \, \mathrm{d}\mu_D(s)$. -/
def fnoModalCoeff {D : Type*} [TopologicalSpace D] [MeasurableSpace D] {M d_in : ℕ}
    (μD : Measure D) (modes : Fin M → C(D, ℝ)) (v : C(D, Fin d_in → ℝ)) (m : Fin M)
    (j : Fin d_in) : ℝ :=
  ∫ s, modes m s * v s j ∂μD

theorem fnoModalCoeff_def {D : Type*} [TopologicalSpace D] [MeasurableSpace D] {M d_in : ℕ} :
    fnoModalCoeff (D := D) (M := M) (d_in := d_in) =
      fun μD modes v m j ↦ ∫ s, modes m s * v s j ∂μD := by rfl

@[simp, grind =]
theorem fnoModalCoeff_apply {D : Type*} [TopologicalSpace D] [MeasurableSpace D] {M d_in : ℕ}
    (μD : Measure D) (modes : Fin M → C(D, ℝ)) (v : C(D, Fin d_in → ℝ)) (m : Fin M)
    (j : Fin d_in) : fnoModalCoeff μD modes v m j = ∫ s, modes m s * v s j ∂μD := by rfl

private def fnoModalCoeffCLM {D : Type*} [TopologicalSpace D] [CompactSpace D]
    [MeasurableSpace D] [OpensMeasurableSpace D] {M d_in : ℕ} (μD : Measure D)
    [IsFiniteMeasure μD] (modes : Fin M → C(D, ℝ)) (m : Fin M) (j : Fin d_in) :
    C(D, Fin d_in → ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ fnoModalCoeff μD modes v m j
      map_add' := fun v₁ v₂ ↦ by
        simp only [fnoModalCoeff_apply, ContinuousMap.add_apply, Pi.add_apply, mul_add]
        exact integral_add
          (integrable_continuous_of_compact μD (modes m * ⟨fun s ↦ v₁ s j,
            (continuous_apply j).comp v₁.continuous⟩))
          (integrable_continuous_of_compact μD (modes m * ⟨fun s ↦ v₂ s j,
            (continuous_apply j).comp v₂.continuous⟩))
      map_smul' := fun c v ↦ by
        simp only [fnoModalCoeff_apply, ContinuousMap.smul_apply, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        have h_eq : (fun s ↦ modes m s * (c * v s j)) = fun s ↦ c * (modes m s * v s j) := by
          ext s; ring
        rw [h_eq, integral_const_mul] }
    (‖modes m‖ * μD.real Set.univ)
    (fun v ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, fnoModalCoeff_apply]
      have hle : ‖∫ s, modes m s * v s j ∂μD‖ ≤ (‖modes m‖ * ‖v‖) * μD.real Set.univ :=
        norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun s ↦ by
          rw [norm_mul]
          exact mul_le_mul ((modes m).norm_coe_le_norm s)
            ((norm_le_pi_norm (v s) j).trans (v.norm_coe_le_norm s)) (norm_nonneg _)
            (norm_nonneg _))
      linarith)

/-- Continuity of `v ↦ fnoModalCoeff μD modes v m j` on `C(D, Fin d_in → ℝ)`. -/
theorem continuous_fnoModalCoeff {D : Type*} [TopologicalSpace D] [CompactSpace D]
    [MeasurableSpace D] [OpensMeasurableSpace D] {M d_in : ℕ} (μD : Measure D)
    [IsFiniteMeasure μD] (modes : Fin M → C(D, ℝ)) (m : Fin M) (j : Fin d_in) :
    Continuous (fun v : C(D, Fin d_in → ℝ) ↦ fnoModalCoeff μD modes v m j) :=
  (fnoModalCoeffCLM μD modes m j).continuous

/-- Spectral-plus-pointwise pre-activation $W v(s) + \sum_m \psi_m(s) R_m \hat{v}_m + b$. -/
def fnoPreActivation {D : Type*} [TopologicalSpace D] [MeasurableSpace D] {M d_in d_out : ℕ}
    (μD : Measure D) (modes : Fin M → C(D, ℝ)) (W : Matrix (Fin d_out) (Fin d_in) ℝ)
    (R : Fin M → Matrix (Fin d_out) (Fin d_in) ℝ) (b : Fin d_out → ℝ)
    (v : C(D, Fin d_in → ℝ)) : C(D, Fin d_out → ℝ) :=
  ContinuousMap.pi fun i ↦
    (∑ j : Fin d_in, W i j • ⟨fun s ↦ v s j, (continuous_apply j).comp v.continuous⟩) +
      (∑ m : Fin M, modes m *
        ContinuousMap.const D ((R m).mulVec (fnoModalCoeff μD modes v m) i)) +
      ContinuousMap.const D (b i)

theorem fnoPreActivation_def {D : Type*} [TopologicalSpace D] [MeasurableSpace D]
    {M d_in d_out : ℕ} :
    fnoPreActivation (D := D) (M := M) (d_in := d_in) (d_out := d_out) =
      fun μD modes W R b v ↦ ContinuousMap.pi fun i ↦
        (∑ j : Fin d_in, W i j • ⟨fun s ↦ v s j, (continuous_apply j).comp v.continuous⟩) +
          (∑ m : Fin M, modes m *
            ContinuousMap.const D ((R m).mulVec (fnoModalCoeff μD modes v m) i)) +
          ContinuousMap.const D (b i) := by rfl

@[simp, grind =]
theorem fnoPreActivation_apply {D : Type*} [TopologicalSpace D] [MeasurableSpace D]
    {M d_in d_out : ℕ} (μD : Measure D) (modes : Fin M → C(D, ℝ))
    (W : Matrix (Fin d_out) (Fin d_in) ℝ) (R : Fin M → Matrix (Fin d_out) (Fin d_in) ℝ)
    (b : Fin d_out → ℝ) (v : C(D, Fin d_in → ℝ)) (s : D) (i : Fin d_out) :
    fnoPreActivation μD modes W R b v s i =
      (W.mulVec (v s)) i +
        (∑ m : Fin M, modes m s * ((R m).mulVec (fnoModalCoeff μD modes v m)) i) + b i := by
  simp [fnoPreActivation, Matrix.mulVec, dotProduct]

/-- Continuous-domain FNO layer applying continuous activation `σ` coordinatewise. -/
def fnoLayer {D : Type*} [TopologicalSpace D] [MeasurableSpace D] {M d_in d_out : ℕ}
    (μD : Measure D) (modes : Fin M → C(D, ℝ)) (σ : ℝ → ℝ) (hσ : Continuous σ)
    (W : Matrix (Fin d_out) (Fin d_in) ℝ) (R : Fin M → Matrix (Fin d_out) (Fin d_in) ℝ)
    (b : Fin d_out → ℝ) (v : C(D, Fin d_in → ℝ)) : C(D, Fin d_out → ℝ) :=
  (ContinuousMap.mk (fun x ↦ σ ∘ x) (Pi.continuous_postcomp hσ)).comp
    (fnoPreActivation μD modes W R b v)

theorem fnoLayer_def {D : Type*} [TopologicalSpace D] [MeasurableSpace D] {M d_in d_out : ℕ} :
    fnoLayer (D := D) (M := M) (d_in := d_in) (d_out := d_out) = fun μD modes σ hσ W R b v ↦
      (ContinuousMap.mk (fun x ↦ σ ∘ x) (Pi.continuous_postcomp hσ)).comp
        (fnoPreActivation μD modes W R b v) := by rfl

@[simp, grind =]
theorem fnoLayer_apply {D : Type*} [TopologicalSpace D] [MeasurableSpace D] {M d_in d_out : ℕ}
    (μD : Measure D) (modes : Fin M → C(D, ℝ)) (σ : ℝ → ℝ) (hσ : Continuous σ)
    (W : Matrix (Fin d_out) (Fin d_in) ℝ) (R : Fin M → Matrix (Fin d_out) (Fin d_in) ℝ)
    (b : Fin d_out → ℝ) (v : C(D, Fin d_in → ℝ)) (s : D) (i : Fin d_out) :
    fnoLayer μD modes σ hσ W R b v s i = σ (fnoPreActivation μD modes W R b v s i) := by rfl

/-- Continuity of `fnoPreActivation` between Banach spaces of continuous fields. -/
theorem continuous_fnoPreActivation {D : Type*} [TopologicalSpace D] [CompactSpace D]
    [MeasurableSpace D] [OpensMeasurableSpace D] {M d_in d_out : ℕ} (μD : Measure D)
    [IsFiniteMeasure μD] (modes : Fin M → C(D, ℝ)) (W : Matrix (Fin d_out) (Fin d_in) ℝ)
    (R : Fin M → Matrix (Fin d_out) (Fin d_in) ℝ) (b : Fin d_out → ℝ) :
    Continuous (fnoPreActivation μD modes W R b) := by
  let wMap : C(Fin d_in → ℝ, Fin d_out → ℝ) :=
    ⟨fun x i ↦ (W.mulVec x) i, continuous_pi fun i ↦ by
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finset_sum' _ (f := fun j (x : Fin d_in → ℝ) ↦ W i j * x j) fun j _ ↦
        continuous_const.mul (continuous_apply j)⟩
  let modeLift (m : Fin M) (i : Fin d_out) : C(D, Fin d_out → ℝ) :=
    ⟨fun s k ↦ if k = i then modes m s else 0, continuous_pi fun k ↦ by
      by_cases hk : k = i <;> simp [hk, (modes m).continuous, continuous_const]⟩
  have h_eq : fnoPreActivation μD modes W R b = fun v ↦ wMap.comp v +
      (∑ m : Fin M, ∑ i : Fin d_out, ∑ j : Fin d_in,
        (R m i j * fnoModalCoeff μD modes v m j) • modeLift m i) + ContinuousMap.const D b := by
    ext v s i
    simp only [fnoPreActivation_apply, ContinuousMap.add_apply, ContinuousMap.comp_apply,
      ContinuousMap.sum_apply, ContinuousMap.smul_apply, ContinuousMap.const_apply, Pi.add_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, wMap, modeLift, ContinuousMap.coe_mk,
      Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun m _ ↦ ?_)) rfl
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  rw [h_eq]
  refine ((ContinuousMap.continuous_postcomp wMap).add ?_).add continuous_const
  exact continuous_finset_sum' _ fun m _ ↦ continuous_finset_sum' _ fun i _ ↦
    continuous_finset_sum' _ fun j _ ↦
      (continuous_const.mul (continuous_fnoModalCoeff μD modes m j)).smul continuous_const

/-- Continuity of `v ↦ fnoLayer μD modes σ hσ W R b v` on
`C(D, Fin d_in → ℝ) → C(D, Fin d_out → ℝ)`. -/
theorem continuous_fnoLayer {D : Type*} [TopologicalSpace D] [CompactSpace D]
    [MeasurableSpace D] [OpensMeasurableSpace D] {M d_in d_out : ℕ} (μD : Measure D)
    [IsFiniteMeasure μD] (modes : Fin M → C(D, ℝ)) (σ : ℝ → ℝ) (hσ : Continuous σ)
    (W : Matrix (Fin d_out) (Fin d_in) ℝ) (R : Fin M → Matrix (Fin d_out) (Fin d_in) ℝ)
    (b : Fin d_out → ℝ) :
    Continuous (fnoLayer μD modes σ hσ W R b) := by
  let post : C(Fin d_out → ℝ, Fin d_out → ℝ) := ⟨fun x ↦ σ ∘ x, Pi.continuous_postcomp hσ⟩
  exact (ContinuousMap.continuous_postcomp post).comp (continuous_fnoPreActivation μD modes W R b)

/-- Real cosine 2D Fourier mode $\mathrm{Re}(e^{2\pi i k_x x / L_x} e^{2\pi i k_z z / L_z})$ on
`WallTorus Lx Lz`. -/
def wallFourierCos (Lx Lz : ℝ) (kx kz : ℤ) : C(WallTorus Lx Lz, ℝ) :=
  ⟨fun s ↦ (fourier kx s.1 * fourier kz s.2).re, Complex.continuous_re.comp
    (((fourier kx).continuous.comp continuous_fst).mul ((fourier kz).continuous.comp
      continuous_snd))⟩

theorem wallFourierCos_def : wallFourierCos = fun (Lx Lz : ℝ) (kx kz : ℤ) ↦
    ⟨fun (s : WallTorus Lx Lz) ↦ (fourier kx s.1 * fourier kz s.2).re, Complex.continuous_re.comp
      (((fourier kx).continuous.comp continuous_fst).mul ((fourier kz).continuous.comp
        continuous_snd))⟩ := by rfl

@[simp, grind =]
theorem wallFourierCos_apply (Lx Lz : ℝ) (kx kz : ℤ) (s : WallTorus Lx Lz) :
    wallFourierCos Lx Lz kx kz s = (fourier kx s.1 * fourier kz s.2).re := by rfl

/-- Real sine 2D Fourier mode $\mathrm{Im}(e^{2\pi i k_x x / L_x} e^{2\pi i k_z z / L_z})$ on
`WallTorus Lx Lz`. -/
def wallFourierSin (Lx Lz : ℝ) (kx kz : ℤ) : C(WallTorus Lx Lz, ℝ) :=
  ⟨fun s ↦ (fourier kx s.1 * fourier kz s.2).im, Complex.continuous_im.comp
    (((fourier kx).continuous.comp continuous_fst).mul ((fourier kz).continuous.comp
      continuous_snd))⟩

theorem wallFourierSin_def : wallFourierSin = fun (Lx Lz : ℝ) (kx kz : ℤ) ↦
    ⟨fun (s : WallTorus Lx Lz) ↦ (fourier kx s.1 * fourier kz s.2).im, Complex.continuous_im.comp
      (((fourier kx).continuous.comp continuous_fst).mul ((fourier kz).continuous.comp
        continuous_snd))⟩ := by rfl

@[simp, grind =]
theorem wallFourierSin_apply (Lx Lz : ℝ) (kx kz : ℤ) (s : WallTorus Lx Lz) :
    wallFourierSin Lx Lz kx kz s = (fourier kx s.1 * fourier kz s.2).im := by rfl

/-- The $(0, 0)$ cosine Fourier mode on `WallTorus Lx Lz` equals `1`. -/
@[simp]
theorem wallFourierCos_zero_zero (Lx Lz : ℝ) : wallFourierCos Lx Lz 0 0 = 1 := by ext s; simp

/-- The $(0, 0)$ sine Fourier mode on `WallTorus Lx Lz` equals `0`. -/
@[simp]
theorem wallFourierSin_zero_zero (Lx Lz : ℝ) : wallFourierSin Lx Lz 0 0 = 0 := by ext s; simp

/-! ### 2. Multiplicative Filter Network conditioning on the Reynolds number -/

/-- Reference Reynolds-number normalization constant $\mathrm{Re}_m = 100{,}000$. -/
def reynoldsScale : ℝ := 100000

theorem reynoldsScale_def : reynoldsScale = 100000 := by rfl

@[simp, grind =]
theorem reynoldsScale_val : reynoldsScale = 100000 := by rfl

/-- Sinusoidal Reynolds-number filter
$g(\mathrm{Re}; \omega, \tau)_j = \sin(\omega_j \frac{\mathrm{Re}}{\mathrm{Re}_m} + \tau_j)$. -/
def sinusoidalReynoldsFilter {d : ℕ} (ω τ : Fin d → ℝ) (Re : ℝ) : Fin d → ℝ :=
  fun j ↦ Real.sin (ω j * (Re / reynoldsScale) + τ j)

theorem sinusoidalReynoldsFilter_def {d : ℕ} :
    sinusoidalReynoldsFilter (d := d) =
      fun ω τ Re j ↦ Real.sin (ω j * (Re / reynoldsScale) + τ j) := by rfl

@[simp, grind =]
theorem sinusoidalReynoldsFilter_apply {d : ℕ} (ω τ : Fin d → ℝ) (Re : ℝ) (j : Fin d) :
    sinusoidalReynoldsFilter ω τ Re j = Real.sin (ω j * (Re / reynoldsScale) + τ j) := by rfl

/-- Uniform amplitude bound `|sinusoidalReynoldsFilter ω τ Re j| ≤ 1`. -/
theorem abs_sinusoidalReynoldsFilter_le {d : ℕ} (ω τ : Fin d → ℝ) (Re : ℝ) (j : Fin d) :
    |sinusoidalReynoldsFilter ω τ Re j| ≤ 1 :=
  Real.abs_sin_le_one _

/-- Single multiplicative-filter hidden layer
$(W^{(i)}, b^{(i)}, \omega^{(i+1)}, \tau^{(i+1)})$. -/
@[ext]
structure MfnStep (d : ℕ) where
  /-- Affine weight matrix $W^{(i)} \in \mathbb{R}^{d \times d}$. -/
  weight : Matrix (Fin d) (Fin d) ℝ
  /-- Affine bias vector $b^{(i)} \in \mathbb{R}^d$. -/
  bias : Fin d → ℝ
  /-- Sinusoidal Reynolds-filter frequency $\omega^{(i+1)} \in \mathbb{R}^d$. -/
  freq : Fin d → ℝ
  /-- Sinusoidal Reynolds-filter phase $\tau^{(i+1)} \in \mathbb{R}^d$. -/
  phase : Fin d → ℝ

/-- Evaluation of one multiplicative-filter layer
$z \mapsto (W z + b) \circ g(\mathrm{Re}; \omega, \tau)$. -/
def mfnStepEval {d : ℕ} (step : MfnStep d) (Re : ℝ) (z : Fin d → ℝ) : Fin d → ℝ :=
  fun j ↦ (step.weight.mulVec z j + step.bias j) *
    sinusoidalReynoldsFilter step.freq step.phase Re j

theorem mfnStepEval_def {d : ℕ} : mfnStepEval (d := d) = fun step Re z j ↦
    (step.weight.mulVec z j + step.bias j) *
      sinusoidalReynoldsFilter step.freq step.phase Re j := by rfl

@[simp, grind =]
theorem mfnStepEval_apply {d : ℕ} (step : MfnStep d) (Re : ℝ) (z : Fin d → ℝ) (j : Fin d) :
    mfnStepEval step Re z j = (step.weight.mulVec z j + step.bias j) *
      sinusoidalReynoldsFilter step.freq step.phase Re j := by rfl

/-- Multi-layer MFN hidden-feature recursion $z^{(1)} \mapsto z^{(L)}$ across `steps`. -/
def mfnHiddenRecursion {d : ℕ} (steps : List (MfnStep d)) (Re : ℝ) (z1 : Fin d → ℝ) :
    Fin d → ℝ :=
  steps.foldl (fun z step ↦ mfnStepEval step Re z) z1

theorem mfnHiddenRecursion_def {d : ℕ} : mfnHiddenRecursion (d := d) =
    fun steps Re z1 ↦ steps.foldl (fun z step ↦ mfnStepEval step Re z) z1 := by rfl

@[simp, grind =]
theorem mfnHiddenRecursion_nil {d : ℕ} (Re : ℝ) (z1 : Fin d → ℝ) :
    mfnHiddenRecursion [] Re z1 = z1 := by rfl

@[simp, grind =]
theorem mfnHiddenRecursion_cons {d : ℕ} (step : MfnStep d) (steps : List (MfnStep d)) (Re : ℝ)
    (z1 : Fin d → ℝ) : mfnHiddenRecursion (step :: steps) Re z1 =
      mfnHiddenRecursion steps Re (mfnStepEval step Re z1) := by rfl

@[simp, grind =]
theorem mfnHiddenRecursion_append_singleton {d : ℕ} (steps : List (MfnStep d)) (step : MfnStep d)
    (Re : ℝ) (z1 : Fin d → ℝ) : mfnHiddenRecursion (steps ++ [step]) Re z1 =
      mfnStepEval step Re (mfnHiddenRecursion steps Re z1) := by
  simp [mfnHiddenRecursion_def]

/-- Continuity of the multi-layer MFN hidden recursion `z ↦ mfnHiddenRecursion steps Re z`. -/
theorem continuous_mfnHiddenRecursion {d : ℕ} (steps : List (MfnStep d)) (Re : ℝ) :
    Continuous (mfnHiddenRecursion steps Re) := by
  induction steps with
  | nil => exact continuous_id
  | cons step rest ih =>
    have hs : Continuous (mfnStepEval step Re) := continuous_pi fun j ↦ by
      simp only [mfnStepEval_apply, Matrix.mulVec, dotProduct]
      exact ((continuous_finset_sum' _ fun k _ ↦
        (continuous_const : Continuous fun _ ↦ step.weight j k).mul (continuous_apply k)).add
        continuous_const).mul continuous_const
    exact ih.comp hs

/-- Continuity of the MFN readout `z ↦ W_last.mulVec (mfnHiddenRecursion steps Re z) + b_last`. -/
theorem continuous_mfnReadout {d d_out : ℕ} (steps : List (MfnStep d))
    (W_last : Matrix (Fin d_out) (Fin d) ℝ) (b_last : Fin d_out → ℝ) (Re : ℝ) :
    Continuous (fun z ↦ W_last.mulVec (mfnHiddenRecursion steps Re z) + b_last) :=
  continuous_pi fun i ↦ by
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
    exact (continuous_finset_sum' _ fun j _ ↦
      (continuous_const : Continuous fun _ ↦ W_last i j).mul
        ((continuous_apply j).comp (continuous_mfnHiddenRecursion steps Re))).add continuous_const

/-- Full Multiplicative Filter Network evaluation $h_{pm}(s) = W^{(L)} z^{(L)}(s) + b^{(L)}$. -/
def mfnEval {D : Type*} [TopologicalSpace D] {d d_out : ℕ} (steps : List (MfnStep d))
    (W_last : Matrix (Fin d_out) (Fin d) ℝ) (b_last : Fin d_out → ℝ) (Re : ℝ)
    (hp : C(D, Fin d → ℝ)) : C(D, Fin d_out → ℝ) :=
  (ContinuousMap.mk _ (continuous_mfnReadout steps W_last b_last Re)).comp hp

theorem mfnEval_def {D : Type*} [TopologicalSpace D] {d d_out : ℕ} :
    mfnEval (D := D) (d := d) (d_out := d_out) = fun steps W_last b_last Re hp ↦
      (ContinuousMap.mk _ (continuous_mfnReadout steps W_last b_last Re)).comp hp := by rfl

@[simp, grind =]
theorem mfnEval_apply {D : Type*} [TopologicalSpace D] {d d_out : ℕ} (steps : List (MfnStep d))
    (W_last : Matrix (Fin d_out) (Fin d) ℝ) (b_last : Fin d_out → ℝ) (Re : ℝ)
    (hp : C(D, Fin d → ℝ)) (s : D) :
    mfnEval steps W_last b_last Re hp s =
      W_last.mulVec (mfnHiddenRecursion steps Re (hp s)) + b_last := by rfl

/-- Operator-level continuity of `mfnEval`. -/
theorem continuous_mfnEval {D : Type*} [TopologicalSpace D] {d d_out : ℕ}
    (steps : List (MfnStep d)) (W_last : Matrix (Fin d_out) (Fin d) ℝ) (b_last : Fin d_out → ℝ)
    (Re : ℝ) : Continuous (mfnEval (D := D) steps W_last b_last Re) :=
  ContinuousMap.continuous_postcomp _

/-! ### 3. Zero-net-mass-flux policy operator $M_p$, smooth readout family, and policy loss -/

/-- Spatial mean $\frac{1}{\mu_\Gamma(\Gamma)} \int_\Gamma \psi(s) \, \mathrm{d}\mu_\Gamma(s)$. -/
def wallMean {Γ : Type*} [TopologicalSpace Γ] [MeasurableSpace Γ] (μΓ : Measure Γ)
    (ψ : C(Γ, ℝ)) : ℝ :=
  (μΓ.real Set.univ)⁻¹ * ∫ s, ψ s ∂μΓ

theorem wallMean_def {Γ : Type*} [TopologicalSpace Γ] [MeasurableSpace Γ] :
    wallMean (Γ := Γ) = fun μΓ ψ ↦ (μΓ.real Set.univ)⁻¹ * ∫ s, ψ s ∂μΓ := by rfl

@[simp, grind =]
theorem wallMean_apply {Γ : Type*} [TopologicalSpace Γ] [MeasurableSpace Γ] (μΓ : Measure Γ)
    (ψ : C(Γ, ℝ)) : wallMean μΓ ψ = (μΓ.real Set.univ)⁻¹ * ∫ s, ψ s ∂μΓ := by rfl

/-- Zero-mean normalization $\psi - \mathrm{mean}(\psi)$ enforcing zero net mass flux. -/
def zeroMeanSub {Γ : Type*} [TopologicalSpace Γ] [MeasurableSpace Γ] (μΓ : Measure Γ)
    (ψ : C(Γ, ℝ)) : C(Γ, ℝ) :=
  ψ - ContinuousMap.const Γ (wallMean μΓ ψ)

theorem zeroMeanSub_def {Γ : Type*} [TopologicalSpace Γ] [MeasurableSpace Γ] :
    zeroMeanSub (Γ := Γ) = fun μΓ ψ ↦ ψ - ContinuousMap.const Γ (wallMean μΓ ψ) := by rfl

@[simp, grind =]
theorem zeroMeanSub_apply {Γ : Type*} [TopologicalSpace Γ] [MeasurableSpace Γ] (μΓ : Measure Γ)
    (ψ : C(Γ, ℝ)) (s : Γ) : zeroMeanSub μΓ ψ s = ψ s - wallMean μΓ ψ := by rfl

/-- Uniform bound `|wallMean μΓ ψ| ≤ ‖ψ‖` on compact walls. -/
theorem abs_wallMean_le_norm {Γ : Type*} [TopologicalSpace Γ] [CompactSpace Γ] [MeasurableSpace Γ]
    (μΓ : Measure Γ) [IsFiniteMeasure μΓ] (ψ : C(Γ, ℝ)) :
    |wallMean μΓ ψ| ≤ ‖ψ‖ := by
  rw [wallMean_apply, abs_mul, abs_inv, abs_of_nonneg measureReal_nonneg]
  by_cases h0 : μΓ.real Set.univ = 0
  · simp [h0]
  · have hpos : 0 < μΓ.real Set.univ := lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
    have hint : |∫ s, ψ s ∂μΓ| ≤ ‖ψ‖ * μΓ.real Set.univ := by
      simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const
        (Filter.Eventually.of_forall fun s ↦ ψ.norm_coe_le_norm s)
    calc (μΓ.real Set.univ)⁻¹ * |∫ s, ψ s ∂μΓ|
        ≤ (μΓ.real Set.univ)⁻¹ * (‖ψ‖ * μΓ.real Set.univ) :=
          mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hpos.le)
      _ = ‖ψ‖ := by field_simp [h0]

/-- Zero net mass flux: `∫ s, zeroMeanSub μΓ ψ s ∂μΓ = 0` when `μΓ Set.univ ≠ 0`. -/
theorem integral_zeroMeanSub_eq_zero {Γ : Type*} [TopologicalSpace Γ] [CompactSpace Γ]
    [MeasurableSpace Γ] [OpensMeasurableSpace Γ] {μΓ : Measure Γ} [IsFiniteMeasure μΓ]
    (hμ : μΓ Set.univ ≠ 0) (ψ : C(Γ, ℝ)) : ∫ s, zeroMeanSub μΓ ψ s ∂μΓ = 0 := by
  have hreal : μΓ.real Set.univ ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hμ, measure_ne_top μΓ Set.univ⟩
  simp only [zeroMeanSub_apply]
  rw [integral_sub (integrable_continuous_of_compact μΓ ψ) (integrable_const _), integral_const,
    smul_eq_mul, wallMean_apply]
  field_simp [hreal]; ring

/-- Idempotence of zero-mean projection. -/
theorem zeroMeanSub_idem {Γ : Type*} [TopologicalSpace Γ] [CompactSpace Γ] [MeasurableSpace Γ]
    [OpensMeasurableSpace Γ] {μΓ : Measure Γ} [IsFiniteMeasure μΓ] (hμ : μΓ Set.univ ≠ 0)
    (ψ : C(Γ, ℝ)) : zeroMeanSub μΓ (zeroMeanSub μΓ ψ) = zeroMeanSub μΓ ψ := by
  ext s
  rw [zeroMeanSub_apply, wallMean_apply, integral_zeroMeanSub_eq_zero hμ ψ, mul_zero, sub_zero]

/-- Constant-shift invariance of `zeroMeanSub`. -/
theorem zeroMeanSub_add_const {Γ : Type*} [TopologicalSpace Γ] [CompactSpace Γ]
    [MeasurableSpace Γ] [OpensMeasurableSpace Γ] {μΓ : Measure Γ} [IsFiniteMeasure μΓ]
    (hμ : μΓ Set.univ ≠ 0) (ψ : C(Γ, ℝ)) (c : ℝ) :
    zeroMeanSub μΓ (ψ + ContinuousMap.const Γ c) = zeroMeanSub μΓ ψ := by
  have hreal : μΓ.real Set.univ ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hμ, measure_ne_top μΓ Set.univ⟩
  ext s
  simp only [zeroMeanSub_apply, ContinuousMap.add_apply, ContinuousMap.const_apply,
    wallMean_apply]
  rw [integral_add (integrable_continuous_of_compact μΓ ψ) (integrable_const c), integral_const,
    smul_eq_mul]
  field_simp [hreal]; ring

/-- $L^2(\mu_\Gamma)$ Pythagorean orthogonality of `zeroMeanSub` relative to any zero-mean `φ`. -/
theorem integral_sub_sq_zeroMeanSub {Γ : Type*} [TopologicalSpace Γ] [CompactSpace Γ]
    [MeasurableSpace Γ] [OpensMeasurableSpace Γ] {μΓ : Measure Γ} [IsFiniteMeasure μΓ]
    (hμ : μΓ Set.univ ≠ 0) (ψ φ : C(Γ, ℝ)) (hφ : ∫ s, φ s ∂μΓ = 0) :
    ∫ s, (ψ s - φ s) ^ 2 ∂μΓ =
      ∫ s, (ψ s - zeroMeanSub μΓ ψ s) ^ 2 ∂μΓ + ∫ s, (zeroMeanSub μΓ ψ s - φ s) ^ 2 ∂μΓ := by
  set m := wallMean μΓ ψ
  let d : C(Γ, ℝ) := zeroMeanSub μΓ ψ - φ
  have hd_int : ∫ s, d s ∂μΓ = 0 := by
    change ∫ s, (zeroMeanSub μΓ ψ s - φ s) ∂μΓ = 0
    rw [integral_sub (integrable_continuous_of_compact μΓ (zeroMeanSub μΓ ψ))
      (integrable_continuous_of_compact μΓ φ), integral_zeroMeanSub_eq_zero hμ ψ, hφ, sub_zero]
  let f₁ : C(Γ, ℝ) := ⟨fun s ↦ (ψ s - zeroMeanSub μΓ ψ s) ^ 2,
    ((ψ.continuous.sub (zeroMeanSub μΓ ψ).continuous).pow 2)⟩
  let f₂ : C(Γ, ℝ) := ⟨fun s ↦ (zeroMeanSub μΓ ψ s - φ s) ^ 2,
    (((zeroMeanSub μΓ ψ).continuous.sub φ.continuous).pow 2)⟩
  have hpt : (fun s ↦ (ψ s - φ s) ^ 2) = fun s ↦ (f₁ + f₂) s + 2 * m * d s := by
    ext s; simp only [f₁, f₂, d, ContinuousMap.add_apply, ContinuousMap.sub_apply,
      ContinuousMap.coe_mk, zeroMeanSub_apply, m]; ring
  rw [hpt, integral_add (integrable_continuous_of_compact μΓ (f₁ + f₂))
      ((integrable_continuous_of_compact μΓ d).const_mul (2 * m)),
    show (fun s ↦ (f₁ + f₂) s) = fun s ↦ f₁ s + f₂ s from rfl,
    integral_add (integrable_continuous_of_compact μΓ f₁)
      (integrable_continuous_of_compact μΓ f₂),
    integral_const_mul, hd_int, mul_zero, add_zero]
  rfl

/-- Continuous linear map `zeroMeanSubCLM μΓ : C(Γ, ℝ) →L[ℝ] C(Γ, ℝ)`. -/
def zeroMeanSubCLM {Γ : Type*} [TopologicalSpace Γ] [CompactSpace Γ] [MeasurableSpace Γ]
    [OpensMeasurableSpace Γ] (μΓ : Measure Γ) [IsFiniteMeasure μΓ] : C(Γ, ℝ) →L[ℝ] C(Γ, ℝ) :=
  LinearMap.mkContinuous
    { toFun := zeroMeanSub μΓ
      map_add' := fun ψ₁ ψ₂ ↦ by
        ext s; simp only [zeroMeanSub_apply, ContinuousMap.add_apply, wallMean_apply]
        rw [integral_add (integrable_continuous_of_compact μΓ ψ₁)
          (integrable_continuous_of_compact μΓ ψ₂)]; ring
      map_smul' := fun c ψ ↦ by
        ext s; simp only [zeroMeanSub_apply, ContinuousMap.smul_apply, smul_eq_mul,
          RingHom.id_apply, wallMean_apply, integral_const_mul]; ring }
    2 (fun ψ ↦ ((zeroMeanSub μΓ ψ).norm_le (by positivity)).mpr fun s ↦ by
      calc ‖zeroMeanSub μΓ ψ s‖ = ‖ψ s - wallMean μΓ ψ‖ := rfl
        _ ≤ ‖ψ s‖ + ‖wallMean μΓ ψ‖ := norm_sub_le _ _
        _ ≤ ‖ψ‖ + ‖ψ‖ := add_le_add (ψ.norm_coe_le_norm s)
            (by simpa [Real.norm_eq_abs] using abs_wallMean_le_norm μΓ ψ)
        _ = 2 * ‖ψ‖ := by ring)

theorem zeroMeanSubCLM_def {Γ : Type*} [TopologicalSpace Γ] [CompactSpace Γ] [MeasurableSpace Γ]
    [OpensMeasurableSpace Γ] (μΓ : Measure Γ) [IsFiniteMeasure μΓ] :
    (zeroMeanSubCLM μΓ : C(Γ, ℝ) → C(Γ, ℝ)) = zeroMeanSub μΓ := by rfl

@[simp, grind =]
theorem zeroMeanSubCLM_apply {Γ : Type*} [TopologicalSpace Γ] [CompactSpace Γ] [MeasurableSpace Γ]
    [OpensMeasurableSpace Γ] (μΓ : Measure Γ) [IsFiniteMeasure μΓ] (ψ : C(Γ, ℝ)) :
    zeroMeanSubCLM μΓ ψ = zeroMeanSub μΓ ψ := by rfl

/-- Operator-norm bound `‖zeroMeanSubCLM μΓ‖ ≤ 2`. -/
theorem norm_zeroMeanSubCLM_le {Γ : Type*} [TopologicalSpace Γ] [CompactSpace Γ]
    [MeasurableSpace Γ] [OpensMeasurableSpace Γ] (μΓ : Measure Γ) [IsFiniteMeasure μΓ] :
    ‖zeroMeanSubCLM μΓ‖ ≤ 2 :=
  LinearMap.mkContinuous_norm_le _ (by norm_num) _

/-- Policy operator $M_p(p_w)$ composing an FNO encoder, Reynolds-conditioned MFN, FNO decoder,
and zero-mean normalization. -/
def policyOperator {Γ : Type*} [TopologicalSpace Γ] [MeasurableSpace Γ] {M d d_m : ℕ}
    (μΓ : Measure Γ) (modes : Fin M → C(Γ, ℝ)) (σ_enc : ℝ → ℝ) (hσ_enc : Continuous σ_enc)
    (enc : FourierLayer M 1 d) (steps : List (MfnStep d)) (W_mfn : Matrix (Fin d_m) (Fin d) ℝ)
    (b_mfn : Fin d_m → ℝ) (σ_dec : ℝ → ℝ) (hσ_dec : Continuous σ_dec) (dec : FourierLayer M d_m 1)
    (Re : ℝ) (pw : C(Γ, ℝ)) : C(Γ, ℝ) :=
  zeroMeanSub μΓ (projScalarChannel
    (fnoLayer μΓ modes σ_dec hσ_dec dec.localWeight dec.spectralWeight dec.bias
      (mfnEval steps W_mfn b_mfn Re
        (fnoLayer μΓ modes σ_enc hσ_enc enc.localWeight enc.spectralWeight enc.bias
          (liftScalarChannel pw)))))

theorem policyOperator_def {Γ : Type*} [TopologicalSpace Γ] [MeasurableSpace Γ] {M d d_m : ℕ} :
    policyOperator (Γ := Γ) (M := M) (d := d) (d_m := d_m) =
      fun μΓ modes σ_enc hσ_enc enc steps W_mfn b_mfn σ_dec hσ_dec dec Re pw ↦
        zeroMeanSub μΓ (projScalarChannel
          (fnoLayer μΓ modes σ_dec hσ_dec dec.localWeight dec.spectralWeight dec.bias
            (mfnEval steps W_mfn b_mfn Re
              (fnoLayer μΓ modes σ_enc hσ_enc enc.localWeight enc.spectralWeight enc.bias
                (liftScalarChannel pw))))) := by rfl

@[simp, grind =]
theorem policyOperator_apply {Γ : Type*} [TopologicalSpace Γ] [MeasurableSpace Γ] {M d d_m : ℕ}
    (μΓ : Measure Γ) (modes : Fin M → C(Γ, ℝ)) (σ_enc : ℝ → ℝ) (hσ_enc : Continuous σ_enc)
    (enc : FourierLayer M 1 d) (steps : List (MfnStep d)) (W_mfn : Matrix (Fin d_m) (Fin d) ℝ)
    (b_mfn : Fin d_m → ℝ) (σ_dec : ℝ → ℝ) (hσ_dec : Continuous σ_dec) (dec : FourierLayer M d_m 1)
    (Re : ℝ) (pw : C(Γ, ℝ)) :
    policyOperator μΓ modes σ_enc hσ_enc enc steps W_mfn b_mfn σ_dec hσ_dec dec Re pw =
      zeroMeanSub μΓ (projScalarChannel
        (fnoLayer μΓ modes σ_dec hσ_dec dec.localWeight dec.spectralWeight dec.bias
          (mfnEval steps W_mfn b_mfn Re
            (fnoLayer μΓ modes σ_enc hσ_enc enc.localWeight enc.spectralWeight enc.bias
              (liftScalarChannel pw))))) := by rfl

/-- Zero-net-mass-flux guarantee for `policyOperator`. -/
theorem integral_policyOperator_eq_zero {Γ : Type*} [TopologicalSpace Γ] [CompactSpace Γ]
    [MeasurableSpace Γ] [OpensMeasurableSpace Γ] {M d d_m : ℕ} {μΓ : Measure Γ}
    [IsFiniteMeasure μΓ] (hμ : μΓ Set.univ ≠ 0) (modes : Fin M → C(Γ, ℝ))
    (σ_enc : ℝ → ℝ) (hσ_enc : Continuous σ_enc) (enc : FourierLayer M 1 d)
    (steps : List (MfnStep d)) (W_mfn : Matrix (Fin d_m) (Fin d) ℝ) (b_mfn : Fin d_m → ℝ)
    (σ_dec : ℝ → ℝ) (hσ_dec : Continuous σ_dec) (dec : FourierLayer M d_m 1) (Re : ℝ)
    (pw : C(Γ, ℝ)) :
    ∫ s, policyOperator μΓ modes σ_enc hσ_enc enc steps W_mfn b_mfn σ_dec hσ_dec dec Re pw s
      ∂μΓ = 0 :=
  integral_zeroMeanSub_eq_zero hμ _

/-- Continuity of `pw ↦ policyOperator ... pw` on `C(Γ, ℝ) → C(Γ, ℝ)`. -/
theorem continuous_policyOperator {Γ : Type*} [TopologicalSpace Γ] [CompactSpace Γ]
    [MeasurableSpace Γ] [OpensMeasurableSpace Γ] {M d d_m : ℕ} (μΓ : Measure Γ)
    [IsFiniteMeasure μΓ] (modes : Fin M → C(Γ, ℝ)) (σ_enc : ℝ → ℝ) (hσ_enc : Continuous σ_enc)
    (enc : FourierLayer M 1 d) (steps : List (MfnStep d)) (W_mfn : Matrix (Fin d_m) (Fin d) ℝ)
    (b_mfn : Fin d_m → ℝ) (σ_dec : ℝ → ℝ) (hσ_dec : Continuous σ_dec) (dec : FourierLayer M d_m 1)
    (Re : ℝ) :
    Continuous
      (policyOperator μΓ modes σ_enc hσ_enc enc steps W_mfn b_mfn σ_dec hσ_dec dec Re) := by
  let pProj : C(Fin 1 → ℝ, ℝ) := ⟨fun x ↦ x 0, continuous_apply 0⟩
  let pLift : C(ℝ, Fin 1 → ℝ) := ⟨fun x ↦ fun _ ↦ x, continuous_pi fun _ ↦ continuous_id⟩
  exact (zeroMeanSubCLM μΓ).continuous.comp ((ContinuousMap.continuous_postcomp pProj).comp
    ((continuous_fnoLayer μΓ modes σ_dec hσ_dec _ _ _).comp
      ((continuous_mfnEval steps W_mfn b_mfn Re).comp
        ((continuous_fnoLayer μΓ modes σ_enc hσ_enc _ _ _).comp
          (ContinuousMap.continuous_postcomp pLift)))))

/-- Finite index type for all trainable weights of a 1-step MFN and spectral FNO decoder. -/
abbrev PolicyWeightIndex (M d : ℕ) : Type :=
  (Fin 2 × Fin d × Fin d) ⊕ (Fin 5 × Fin d) ⊕ Option (Fin M × Fin d)

/-- 1-step MFN layer extracted from Hilbert-space weight vector `θ`. -/
def policyMfnStep {M d : ℕ} (θ : EuclideanSpace ℝ (PolicyWeightIndex M d)) : MfnStep d where
  weight i j := θ (Sum.inl (0, i, j))
  bias i := θ (Sum.inr (Sum.inl (0, i)))
  freq i := θ (Sum.inr (Sum.inl (1, i)))
  phase i := θ (Sum.inr (Sum.inl (2, i)))

theorem policyMfnStep_def {M d : ℕ} : policyMfnStep (M := M) (d := d) = fun θ ↦
    ⟨fun i j ↦ θ (Sum.inl (0, i, j)), fun i ↦ θ (Sum.inr (Sum.inl (0, i))),
      fun i ↦ θ (Sum.inr (Sum.inl (1, i))), fun i ↦ θ (Sum.inr (Sum.inl (2, i)))⟩ := by rfl

@[simp, grind =]
theorem policyMfnStep_apply {M d : ℕ} (θ : EuclideanSpace ℝ (PolicyWeightIndex M d)) :
    policyMfnStep θ =
      ⟨fun i j ↦ θ (Sum.inl (0, i, j)), fun i ↦ θ (Sum.inr (Sum.inl (0, i))),
        fun i ↦ θ (Sum.inr (Sum.inl (1, i))), fun i ↦ θ (Sum.inr (Sum.inl (2, i)))⟩ := by rfl

/-- Output MFN linear transform $W^{(2)}$ extracted from `θ`. -/
def policyMfnWeight {M d : ℕ} (θ : EuclideanSpace ℝ (PolicyWeightIndex M d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun i j ↦ θ (Sum.inl (1, i, j))

theorem policyMfnWeight_def {M d : ℕ} :
    policyMfnWeight (M := M) (d := d) = fun θ i j ↦ θ (Sum.inl (1, i, j)) := by rfl

@[simp, grind =]
theorem policyMfnWeight_apply {M d : ℕ} (θ : EuclideanSpace ℝ (PolicyWeightIndex M d))
    (i j : Fin d) : policyMfnWeight θ i j = θ (Sum.inl (1, i, j)) := by rfl

/-- Output MFN bias $b^{(2)}$ extracted from `θ`. -/
def policyMfnBias {M d : ℕ} (θ : EuclideanSpace ℝ (PolicyWeightIndex M d)) : Fin d → ℝ :=
  fun i ↦ θ (Sum.inr (Sum.inl (3, i)))

theorem policyMfnBias_def {M d : ℕ} :
    policyMfnBias (M := M) (d := d) = fun θ i ↦ θ (Sum.inr (Sum.inl (3, i))) := by rfl

@[simp, grind =]
theorem policyMfnBias_apply {M d : ℕ} (θ : EuclideanSpace ℝ (PolicyWeightIndex M d)) (i : Fin d) :
    policyMfnBias θ i = θ (Sum.inr (Sum.inl (3, i))) := by rfl

/-- Spectral FNO readout decoder layer extracted from `θ`. -/
def policyDecoderLayer {M d : ℕ} (θ : EuclideanSpace ℝ (PolicyWeightIndex M d)) :
    FourierLayer M d 1 where
  localWeight _ j := θ (Sum.inr (Sum.inl (4, j)))
  spectralWeight m _ j := θ (Sum.inr (Sum.inr (some (m, j))))
  bias _ := θ (Sum.inr (Sum.inr none))

theorem policyDecoderLayer_def {M d : ℕ} : policyDecoderLayer (M := M) (d := d) = fun θ ↦
    ⟨fun _ j ↦ θ (Sum.inr (Sum.inl (4, j))),
      fun m _ j ↦ θ (Sum.inr (Sum.inr (some (m, j)))),
      fun _ ↦ θ (Sum.inr (Sum.inr none))⟩ := by rfl

@[simp, grind =]
theorem policyDecoderLayer_apply {M d : ℕ} (θ : EuclideanSpace ℝ (PolicyWeightIndex M d)) :
    policyDecoderLayer θ =
      ⟨fun _ j ↦ θ (Sum.inr (Sum.inl (4, j))),
        fun m _ j ↦ θ (Sum.inr (Sum.inr (some (m, j)))),
        fun _ ↦ θ (Sum.inr (Sum.inr none))⟩ := by rfl

/-- Parameterized policy operator family on `EuclideanSpace ℝ (PolicyWeightIndex M d)` with
`Real.sin` FNO encoder, 1-step MFN conditioning, linear/spectral FNO decoder, and zero-mean
projection. -/
def paramSinPolicyOperator {Γ : Type*} [TopologicalSpace Γ] [MeasurableSpace Γ] {M d : ℕ}
    (μΓ : Measure Γ) (modes : Fin M → C(Γ, ℝ)) (enc : FourierLayer M 1 d) (Re : ℝ)
    (θ : EuclideanSpace ℝ (PolicyWeightIndex M d)) (pw : C(Γ, ℝ)) : C(Γ, ℝ) :=
  policyOperator μΓ modes Real.sin Real.continuous_sin enc [policyMfnStep θ] (policyMfnWeight θ)
    (policyMfnBias θ) id continuous_id (policyDecoderLayer θ) Re pw

theorem paramSinPolicyOperator_def {Γ : Type*} [TopologicalSpace Γ] [MeasurableSpace Γ]
    {M d : ℕ} (μΓ : Measure Γ) (modes : Fin M → C(Γ, ℝ)) (enc : FourierLayer M 1 d) (Re : ℝ) :
    paramSinPolicyOperator μΓ modes enc Re = fun θ pw ↦
      policyOperator μΓ modes Real.sin Real.continuous_sin enc [policyMfnStep θ]
        (policyMfnWeight θ) (policyMfnBias θ) id continuous_id (policyDecoderLayer θ) Re pw := by
  rfl

@[simp, grind =]
theorem paramSinPolicyOperator_apply {Γ : Type*} [TopologicalSpace Γ] [MeasurableSpace Γ]
    {M d : ℕ} (μΓ : Measure Γ) (modes : Fin M → C(Γ, ℝ)) (enc : FourierLayer M 1 d) (Re : ℝ)
    (θ : EuclideanSpace ℝ (PolicyWeightIndex M d)) (pw : C(Γ, ℝ)) :
    paramSinPolicyOperator μΓ modes enc Re θ pw =
      policyOperator μΓ modes Real.sin Real.continuous_sin enc [policyMfnStep θ]
        (policyMfnWeight θ) (policyMfnBias θ) id continuous_id (policyDecoderLayer θ) Re pw := by
  rfl

/-- Zero-net-mass-flux property of `paramSinPolicyOperator`. -/
theorem integral_paramSinPolicyOperator_eq_zero {Γ : Type*} [TopologicalSpace Γ] [CompactSpace Γ]
    [MeasurableSpace Γ] [OpensMeasurableSpace Γ] {M d : ℕ} {μΓ : Measure Γ} [IsFiniteMeasure μΓ]
    (hμ : μΓ Set.univ ≠ 0) (modes : Fin M → C(Γ, ℝ)) (enc : FourierLayer M 1 d) (Re : ℝ)
    (θ : EuclideanSpace ℝ (PolicyWeightIndex M d)) (pw : C(Γ, ℝ)) :
    ∫ s, paramSinPolicyOperator μΓ modes enc Re θ pw s ∂μΓ = 0 :=
  integral_policyOperator_eq_zero hμ _ _ _ _ _ _ _ _ _ _ _ _

private def IsSmoothUniformFamily {Θ X E : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Θ → X → E) : Prop :=
  Continuous (Function.uncurry F) ∧
  (∀ θ x, DifferentiableAt ℝ (fun θ' ↦ F θ' x) θ) ∧
  Continuous (fun q : Θ × X ↦ fderiv ℝ (fun θ' ↦ F θ' q.2) q.1) ∧
  ∀ R : ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ θ : Θ, ‖θ‖ ≤ R → ∀ x : X,
    ‖F θ x‖ ≤ M ∧ ‖fderiv ℝ (fun θ' ↦ F θ' x) θ‖ ≤ M

private theorem isSmoothUniformFamily_const_theta {Θ X E : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : X → E} {C : ℝ} (hg : Continuous g) (hb : ∀ x, ‖g x‖ ≤ C) :
    IsSmoothUniformFamily (fun (_ : Θ) x ↦ g x) :=
  ⟨hg.comp continuous_snd, fun _ x ↦ differentiableAt_const (g x),
    by simpa [fderiv_const_apply] using
      (continuous_const : Continuous fun _ : Θ × X ↦ (0 : Θ →L[ℝ] E)),
    fun _ ↦ ⟨max C 0, le_max_right C 0, fun _ _ x ↦
      ⟨(hb x).trans (le_max_left C 0), by simp [fderiv_const_apply]⟩⟩⟩

private theorem isSmoothUniformFamily_const_x {Θ X : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] [ProperSpace Θ] [TopologicalSpace X] {c : Θ → ℝ} (hc : ContDiff ℝ 2 c) :
    IsSmoothUniformFamily (fun θ (_ : X) ↦ c θ) := by
  refine ⟨hc.continuous.comp continuous_fst, fun θ _ ↦ hc.differentiable (by norm_num) θ,
    (hc.continuous_fderiv (by norm_num)).comp continuous_fst, fun R ↦ ?_⟩
  have hcont : Continuous (fun θ : Θ ↦ max ‖c θ‖ ‖fderiv ℝ c θ‖) :=
    hc.continuous.norm.max (hc.continuous_fderiv (by norm_num)).norm
  obtain ⟨B, hB⟩ :=
    (isCompact_closedBall (0 : Θ) R).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max B 0, le_max_right B 0, fun θ hθ _ ↦ ?_⟩
  have hmem : θ ∈ Metric.closedBall (0 : Θ) R := by simpa using hθ
  have hB' : ‖max ‖c θ‖ ‖fderiv ℝ c θ‖‖ ≤ B := hB θ hmem
  rw [Real.norm_eq_abs] at hB'
  have hle : max ‖c θ‖ ‖fderiv ℝ c θ‖ ≤ max B 0 :=
    (le_abs_self _).trans (hB'.trans (le_max_left B 0))
  exact ⟨(le_max_left _ _).trans hle, (le_max_right _ _).trans hle⟩

private theorem IsSmoothUniformFamily.add {Θ X E : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] {F₁ F₂ : Θ → X → E}
    (h1 : IsSmoothUniformFamily F₁) (h2 : IsSmoothUniformFamily F₂) :
    IsSmoothUniformFamily (fun θ x ↦ F₁ θ x + F₂ θ x) := by
  have hfd (θ : Θ) (x : X) : fderiv ℝ (fun θ' ↦ F₁ θ' x + F₂ θ' x) θ =
      fderiv ℝ (fun θ' ↦ F₁ θ' x) θ + fderiv ℝ (fun θ' ↦ F₂ θ' x) θ :=
    ((h1.2.1 θ x).hasFDerivAt.add (h2.2.1 θ x).hasFDerivAt).fderiv
  refine ⟨h1.1.add h2.1, fun θ x ↦ (h1.2.1 θ x).add (h2.2.1 θ x), ?_, fun R ↦ ?_⟩
  · dsimp only
    rw [show (fun q : Θ × X ↦ fderiv ℝ (fun θ' ↦ F₁ θ' q.2 + F₂ θ' q.2) q.1) =
      fun q ↦ fderiv ℝ (fun θ' ↦ F₁ θ' q.2) q.1 + fderiv ℝ (fun θ' ↦ F₂ θ' q.2) q.1 from
      funext fun q ↦ hfd q.1 q.2]
    exact h1.2.2.1.add h2.2.2.1
  · obtain ⟨M₁, hM₁0, hM₁⟩ := h1.2.2.2 R
    obtain ⟨M₂, hM₂0, hM₂⟩ := h2.2.2.2 R
    refine ⟨M₁ + M₂, add_nonneg hM₁0 hM₂0, fun θ hθ x ↦ ⟨(norm_add_le _ _).trans
      (add_le_add (hM₁ θ hθ x).1 (hM₂ θ hθ x).1), ?_⟩⟩
    dsimp only; rw [hfd θ x]
    exact (norm_add_le _ _).trans (add_le_add (hM₁ θ hθ x).2 (hM₂ θ hθ x).2)

private theorem isSmoothUniformFamily_sum {ι Θ X E : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {F : ι → Θ → X → E} (hF : ∀ i ∈ s, IsSmoothUniformFamily (F i)) :
    IsSmoothUniformFamily (fun θ x ↦ ∑ i ∈ s, F i θ x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isSmoothUniformFamily_const_theta (C := 0) continuous_const (by simp)
  | insert a s ha ih =>
    have h_eq : (fun θ x ↦ ∑ i ∈ insert a s, F i θ x) =
        fun θ x ↦ F a θ x + ∑ i ∈ s, F i θ x := by ext θ x; simp [Finset.sum_insert ha]
    rw [h_eq]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private theorem IsSmoothUniformFamily.clm_comp {Θ X E F : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {G : Θ → X → E}
    (hG : IsSmoothUniformFamily G) : IsSmoothUniformFamily (fun θ x ↦ L (G θ x)) := by
  have hfd (θ : Θ) (x : X) :
      fderiv ℝ (fun θ' ↦ L (G θ' x)) θ = L.comp (fderiv ℝ (fun θ' ↦ G θ' x) θ) :=
    (L.hasFDerivAt.comp θ (hG.2.1 θ x).hasFDerivAt).fderiv
  refine ⟨L.continuous.comp hG.1,
    fun θ x ↦ (L.hasFDerivAt.comp θ (hG.2.1 θ x).hasFDerivAt).differentiableAt, ?_, fun R ↦ ?_⟩
  · rw [show (fun q : Θ × X ↦ fderiv ℝ (fun θ' ↦ L (G θ' q.2)) q.1) =
      fun q ↦ ContinuousLinearMap.compL ℝ Θ E F L (fderiv ℝ (fun θ' ↦ G θ' q.2) q.1) from
      funext fun q ↦ hfd q.1 q.2]
    exact (ContinuousLinearMap.compL ℝ Θ E F L).continuous.comp hG.2.2.1
  · obtain ⟨M, hM0, hM⟩ := hG.2.2.2 R
    refine ⟨‖L‖ * M, mul_nonneg (norm_nonneg L) hM0, fun θ hθ x ↦
      ⟨(L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hM θ hθ x).1 (norm_nonneg L)), ?_⟩⟩
    dsimp only; rw [hfd θ x]
    exact (L.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (hM θ hθ x).2 (norm_nonneg L))

private theorem IsSmoothUniformFamily.smul {Θ X E : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : Θ → X → ℝ} {V : Θ → X → E} (hc : IsSmoothUniformFamily c)
    (hV : IsSmoothUniformFamily V) : IsSmoothUniformFamily (fun θ x ↦ c θ x • V θ x) := by
  have hfd (θ : Θ) (x : X) : fderiv ℝ (fun θ' ↦ c θ' x • V θ' x) θ =
      c θ x • fderiv ℝ (fun θ' ↦ V θ' x) θ +
        (fderiv ℝ (fun θ' ↦ c θ' x) θ).smulRight (V θ x) :=
    ((hc.2.1 θ x).hasFDerivAt.smul (hV.2.1 θ x).hasFDerivAt).fderiv
  refine ⟨hc.1.smul hV.1, fun θ x ↦ ((hc.2.1 θ x).hasFDerivAt.smul
    (hV.2.1 θ x).hasFDerivAt).differentiableAt, ?_, fun R ↦ ?_⟩
  · rw [show (fun q : Θ × X ↦ fderiv ℝ (fun θ' ↦ c θ' q.2 • V θ' q.2) q.1) =
      fun q ↦ c q.1 q.2 • fderiv ℝ (fun θ' ↦ V θ' q.2) q.1 +
        ContinuousLinearMap.smulRightL ℝ Θ E (fderiv ℝ (fun θ' ↦ c θ' q.2) q.1) (V q.1 q.2) from
      funext fun q ↦ hfd q.1 q.2]
    exact (hc.1.smul hV.2.2.1).add
      (((ContinuousLinearMap.smulRightL ℝ Θ E).continuous.comp hc.2.2.1).clm_apply hV.1)
  · obtain ⟨Mc, hMc0, hMc⟩ := hc.2.2.2 R
    obtain ⟨MV, hMV0, hMV⟩ := hV.2.2.2 R
    refine ⟨2 * (Mc * MV), by positivity, fun θ hθ x ↦ ?_⟩
    have h1 : ‖c θ x • V θ x‖ ≤ 2 * (Mc * MV) := by
      rw [norm_smul]
      linarith [mul_le_mul (hMc θ hθ x).1 (hMV θ hθ x).1 (norm_nonneg _) hMc0,
        mul_nonneg hMc0 hMV0]
    refine ⟨h1, ?_⟩
    dsimp only; rw [hfd θ x]
    have ha : ‖c θ x • fderiv ℝ (fun θ' ↦ V θ' x) θ‖ ≤ Mc * MV := by
      rw [norm_smul]; exact mul_le_mul (hMc θ hθ x).1 (hMV θ hθ x).2 (norm_nonneg _) hMc0
    have hb : ‖(fderiv ℝ (fun θ' ↦ c θ' x) θ).smulRight (V θ x)‖ ≤ Mc * MV := by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul (hMc θ hθ x).2 (hMV θ hθ x).1 (norm_nonneg _) hMc0
    linarith [norm_add_le (c θ x • fderiv ℝ (fun θ' ↦ V θ' x) θ)
      ((fderiv ℝ (fun θ' ↦ c θ' x) θ).smulRight (V θ x))]

private theorem isSmoothUniformFamily_paramSinPolicy {Γ : Type*} [TopologicalSpace Γ]
    [CompactSpace Γ] [MeasurableSpace Γ] [OpensMeasurableSpace Γ] {M d : ℕ} (μΓ : Measure Γ)
    [IsFiniteMeasure μΓ] (modes : Fin M → C(Γ, ℝ)) (enc : FourierLayer M 1 d) (Re : ℝ) :
    IsSmoothUniformFamily (paramSinPolicyOperator μΓ modes enc Re) := by
  let hp (pw : C(Γ, ℝ)) : C(Γ, Fin d → ℝ) :=
    fnoLayer μΓ modes Real.sin Real.continuous_sin enc.localWeight enc.spectralWeight enc.bias
      (liftScalarChannel pw)
  let liftPost : C(ℝ, Fin 1 → ℝ) := ⟨fun x ↦ fun _ ↦ x, continuous_pi fun _ ↦ continuous_id⟩
  have hhp_cont : Continuous hp :=
    (continuous_fnoLayer μΓ modes Real.sin Real.continuous_sin _ _ _).comp
      (ContinuousMap.continuous_postcomp liftPost)
  have hhp_fam : IsSmoothUniformFamily
      (fun (_ : EuclideanSpace ℝ (PolicyWeightIndex M d)) pw ↦ hp pw) :=
    isSmoothUniformFamily_const_theta hhp_cont fun pw ↦ ((hp pw).norm_le zero_le_one).mpr fun s ↦
      pi_norm_le_iff_of_nonneg zero_le_one |>.mpr fun k ↦ by simp [hp, Real.abs_sin_le_one]
  have hcoord (idx : PolicyWeightIndex M d) : IsSmoothUniformFamily
      (fun (θ : EuclideanSpace ℝ (PolicyWeightIndex M d)) (_ : C(Γ, ℝ)) ↦ θ idx) :=
    isSmoothUniformFamily_const_x (EuclideanSpace.proj (𝕜 := ℝ) idx).contDiff
  have hsin (j : Fin d) : IsSmoothUniformFamily
      (fun (θ : EuclideanSpace ℝ (PolicyWeightIndex M d)) (_ : C(Γ, ℝ)) ↦
        sinusoidalReynoldsFilter (policyMfnStep θ).freq (policyMfnStep θ).phase Re j) := by
    let pf := EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr (Sum.inl (1, j)) : PolicyWeightIndex M d)
    let pp := EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr (Sum.inl (2, j)) : PolicyWeightIndex M d)
    have hcd : ContDiff ℝ 2 (fun θ : EuclideanSpace ℝ (PolicyWeightIndex M d) ↦
        Real.sin (pf θ * (Re / reynoldsScale) + pp θ)) :=
      Real.contDiff_sin.comp ((pf.contDiff.mul contDiff_const).add pp.contDiff)
    exact isSmoothUniformFamily_const_x hcd
  let chProj (k : Fin d) : C(Γ, Fin d → ℝ) →L[ℝ] C(Γ, ℝ) :=
    LinearMap.mkContinuous
      { toFun := fun v ↦ ⟨fun s ↦ v s k, (continuous_apply k).comp v.continuous⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1 fun v ↦ (((⟨fun s ↦ v s k, (continuous_apply k).comp v.continuous⟩ : C(Γ, ℝ)).norm_le
        (by positivity)).mpr fun s ↦ by
          simpa using (norm_le_pi_norm (v s) k).trans (v.norm_coe_le_norm s))
  let chLift (k : Fin d) : C(Γ, ℝ) →L[ℝ] C(Γ, Fin d → ℝ) :=
    LinearMap.mkContinuous
      { toFun := fun u ↦ ⟨fun s j ↦ if j = k then u s else 0, continuous_pi fun j ↦ by
          by_cases hj : j = k <;> simp [hj, u.continuous, continuous_const]⟩
        map_add' := fun u₁ u₂ ↦ by ext s j; by_cases hj : j = k <;> simp [hj]
        map_smul' := fun c u ↦ by ext s j; by_cases hj : j = k <;> simp [hj] }
      1 fun u ↦ (((⟨fun s j ↦ if j = k then u s else 0, continuous_pi fun j ↦ by
          by_cases hj : j = k <;> simp [hj, u.continuous, continuous_const]⟩ :
            C(Γ, Fin d → ℝ)).norm_le (by positivity)).mpr fun s ↦
          (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ by
            by_cases hj : j = k
            · simpa [hj] using u.norm_coe_le_norm s
            · simp [hj])
  let oneFam : IsSmoothUniformFamily
      (fun (_ : EuclideanSpace ℝ (PolicyWeightIndex M d)) (_ : C(Γ, ℝ)) ↦ (1 : C(Γ, ℝ))) :=
    isSmoothUniformFamily_const_theta continuous_const fun _ ↦
      ((1 : C(Γ, ℝ)).norm_le zero_le_one).mpr fun _ ↦ by simp
  let z2 (θ : EuclideanSpace ℝ (PolicyWeightIndex M d)) (pw : C(Γ, ℝ)) : C(Γ, Fin d → ℝ) :=
    ∑ j : Fin d, chLift j (sinusoidalReynoldsFilter (policyMfnStep θ).freq
      (policyMfnStep θ).phase Re j • ((∑ k : Fin d, θ (Sum.inl (0, j, k)) •
        chProj k (hp pw)) + θ (Sum.inr (Sum.inl (0, j))) • (1 : C(Γ, ℝ))))
  have hz2_fam : IsSmoothUniformFamily z2 :=
    isSmoothUniformFamily_sum _ fun j _ ↦ IsSmoothUniformFamily.clm_comp (chLift j) ((hsin j).smul
      ((isSmoothUniformFamily_sum _ fun k _ ↦ (hcoord (Sum.inl (0, j, k))).smul
        (hhp_fam.clm_comp (chProj k))).add ((hcoord (Sum.inr (Sum.inl (0, j)))).smul oneFam)))
  let hpm (θ : EuclideanSpace ℝ (PolicyWeightIndex M d)) (pw : C(Γ, ℝ)) : C(Γ, Fin d → ℝ) :=
    ∑ l : Fin d, chLift l ((∑ j : Fin d, θ (Sum.inl (1, l, j)) • chProj j (z2 θ pw)) +
      θ (Sum.inr (Sum.inl (3, l))) • (1 : C(Γ, ℝ)))
  have hhpm_fam : IsSmoothUniformFamily hpm :=
    isSmoothUniformFamily_sum _ fun l _ ↦ IsSmoothUniformFamily.clm_comp (chLift l)
      ((isSmoothUniformFamily_sum _ fun j _ ↦ (hcoord (Sum.inl (1, l, j))).smul
        (hz2_fam.clm_comp (chProj j))).add ((hcoord (Sum.inr (Sum.inl (3, l)))).smul oneFam))
  let ψ (θ : EuclideanSpace ℝ (PolicyWeightIndex M d)) (pw : C(Γ, ℝ)) : C(Γ, ℝ) :=
    (∑ l : Fin d, θ (Sum.inr (Sum.inl (4, l))) • chProj l (hpm θ pw)) +
      (∑ m : Fin M, (∑ l : Fin d, θ (Sum.inr (Sum.inr (some (m, l)))) •
        fnoModalCoeffCLM μΓ modes m l (hpm θ pw)) • modes m) +
      θ (Sum.inr (Sum.inr none)) • (1 : C(Γ, ℝ))
  have hψ_fam : IsSmoothUniformFamily ψ :=
    (((isSmoothUniformFamily_sum _ fun l _ ↦ (hcoord (Sum.inr (Sum.inl (4, l)))).smul
        (hhpm_fam.clm_comp (chProj l))).add
      (isSmoothUniformFamily_sum _ fun m _ ↦
        (isSmoothUniformFamily_sum _ fun l _ ↦
          (hcoord (Sum.inr (Sum.inr (some (m, l))))).smul
            (hhpm_fam.clm_comp (fnoModalCoeffCLM μΓ modes m l))).smul
            (isSmoothUniformFamily_const_theta (C := ‖modes m‖) continuous_const
              fun _ ↦ le_rfl))).add ((hcoord (Sum.inr (Sum.inr none))).smul oneFam))
  have h_eq : paramSinPolicyOperator μΓ modes enc Re = fun θ pw ↦ zeroMeanSubCLM μΓ (ψ θ pw) := by
    funext θ pw
    have hz2_eq (s' : Γ) (j : Fin d) :
        z2 θ pw s' j = mfnStepEval (policyMfnStep θ) Re (hp pw s') j := by
      simp only [z2, chLift, chProj, ContinuousMap.sum_apply, Finset.sum_apply,
        LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk,
        ContinuousMap.smul_apply, ContinuousMap.add_apply, ContinuousMap.one_apply, smul_eq_mul,
        mul_one, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mfnStepEval_apply,
        policyMfnStep_apply, Matrix.mulVec, dotProduct]
      ring
    have hhpm_eq : mfnEval [policyMfnStep θ] (policyMfnWeight θ) (policyMfnBias θ) Re (hp pw) =
        hpm θ pw := by
      ext s' l
      simp only [mfnEval_apply, mfnHiddenRecursion_cons, mfnHiddenRecursion_nil, Pi.add_apply,
        Matrix.mulVec, dotProduct, policyMfnWeight_apply, policyMfnBias_apply, hpm, chLift,
        chProj, ContinuousMap.sum_apply, Finset.sum_apply, LinearMap.mkContinuous_apply,
        LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk, ContinuousMap.add_apply,
        ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hz2_eq]
    rw [paramSinPolicyOperator_apply, policyOperator_apply, zeroMeanSubCLM_apply]
    refine congrArg (zeroMeanSub μΓ) ?_
    change projScalarChannel
      (fnoLayer μΓ modes id continuous_id (policyDecoderLayer θ).localWeight
        (policyDecoderLayer θ).spectralWeight (policyDecoderLayer θ).bias
        (mfnEval [policyMfnStep θ] (policyMfnWeight θ) (policyMfnBias θ) Re (hp pw))) = ψ θ pw
    rw [hhpm_eq]
    ext s'
    rw [projScalarChannel_apply, fnoLayer_apply, id_eq, fnoPreActivation_apply]
    simp only [policyDecoderLayer_apply, Matrix.mulVec, dotProduct, ψ, chProj, fnoModalCoeffCLM,
      ContinuousMap.add_apply, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
      ContinuousMap.one_apply, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
      ContinuousMap.coe_mk, smul_eq_mul, mul_one, Finset.mul_sum, Finset.sum_mul]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl
      (Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring)) rfl
  rw [h_eq]
  exact hψ_fam.clm_comp (zeroMeanSubCLM μΓ)

/-- Joint continuity of `(θ, pw) ↦ paramSinPolicyOperator μΓ modes enc Re θ pw`. -/
theorem continuous_paramSinPolicyOperator {Γ : Type*} [TopologicalSpace Γ] [CompactSpace Γ]
    [MeasurableSpace Γ] [OpensMeasurableSpace Γ] {M d : ℕ} (μΓ : Measure Γ) [IsFiniteMeasure μΓ]
    (modes : Fin M → C(Γ, ℝ)) (enc : FourierLayer M 1 d) (Re : ℝ) :
    Continuous (Function.uncurry (paramSinPolicyOperator μΓ modes enc Re)) :=
  (isSmoothUniformFamily_paramSinPolicy μΓ modes enc Re).1

/-- Parameter Fréchet differentiability of `θ ↦ paramSinPolicyOperator μΓ modes enc Re θ pw`. -/
theorem differentiable_paramSinPolicyOperator {Γ : Type*} [TopologicalSpace Γ] [CompactSpace Γ]
    [MeasurableSpace Γ] [OpensMeasurableSpace Γ] {M d : ℕ} (μΓ : Measure Γ) [IsFiniteMeasure μΓ]
    (modes : Fin M → C(Γ, ℝ)) (enc : FourierLayer M 1 d) (Re : ℝ) (pw : C(Γ, ℝ)) :
    Differentiable ℝ (fun θ ↦ paramSinPolicyOperator μΓ modes enc Re θ pw) :=
  fun θ ↦ (isSmoothUniformFamily_paramSinPolicy μΓ modes enc Re).2.1 θ pw

/-- Joint continuity of `(θ, pw) ↦ fderiv ℝ (fun θ' ↦ paramSinPolicyOperator ... θ' pw) θ`. -/
theorem continuous_fderiv_paramSinPolicyOperator {Γ : Type*} [TopologicalSpace Γ] [CompactSpace Γ]
    [MeasurableSpace Γ] [OpensMeasurableSpace Γ] {M d : ℕ} (μΓ : Measure Γ) [IsFiniteMeasure μΓ]
    (modes : Fin M → C(Γ, ℝ)) (enc : FourierLayer M 1 d) (Re : ℝ) :
    Continuous (fun q : EuclideanSpace ℝ (PolicyWeightIndex M d) × C(Γ, ℝ) ↦
      fderiv ℝ (fun θ' ↦ paramSinPolicyOperator μΓ modes enc Re θ' q.2) q.1) :=
  (isSmoothUniformFamily_paramSinPolicy μΓ modes enc Re).2.2.1

/-- Uniform operator-norm bound on `fderiv ℝ (fun θ' ↦ paramSinPolicyOperator ... θ' pw) θ` over
every bounded ball `θ ∈ Metric.ball θ₀ ε` and **all** boundary pressures `pw : C(Γ, ℝ)`. -/
theorem exists_norm_fderiv_paramSinPolicyOperator_le_on_ball {Γ : Type*} [TopologicalSpace Γ]
    [CompactSpace Γ] [MeasurableSpace Γ] [OpensMeasurableSpace Γ] {M d : ℕ} (μΓ : Measure Γ)
    [IsFiniteMeasure μΓ] (modes : Fin M → C(Γ, ℝ)) (enc : FourierLayer M 1 d) (Re : ℝ)
    (θ₀ : EuclideanSpace ℝ (PolicyWeightIndex M d)) (ε : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ θ ∈ Metric.ball θ₀ ε, ∀ pw : C(Γ, ℝ),
      ‖fderiv ℝ (fun θ' ↦ paramSinPolicyOperator μΓ modes enc Re θ' pw) θ‖ ≤ K := by
  obtain ⟨K, hK0, hK⟩ :=
    (isSmoothUniformFamily_paramSinPolicy μΓ modes enc Re).2.2.2 (‖θ₀‖ + max ε 0)
  refine ⟨K, hK0, fun θ hθ pw ↦ (hK θ ?_ pw).2⟩
  have hd : ‖θ - θ₀‖ ≤ max ε 0 := (Metric.mem_ball.mp hθ).le.trans (le_max_left ε 0)
  calc ‖θ‖ = ‖(θ - θ₀) + θ₀‖ := by abel_nf
    _ ≤ ‖θ - θ₀‖ + ‖θ₀‖ := norm_add_le _ _
    _ ≤ max ε 0 + ‖θ₀‖ := add_le_add hd le_rfl
    _ = ‖θ₀‖ + max ε 0 := add_comm _ _

/-- Default control-effort regularization weight $\lambda_n = 1/2$ in the policy loss. -/
def defaultPolicyRegWeight : ℝ := 1 / 2

theorem defaultPolicyRegWeight_def : defaultPolicyRegWeight = 1 / 2 := by rfl

@[simp, grind =]
theorem defaultPolicyRegWeight_val : defaultPolicyRegWeight = 1 / 2 := by rfl

/-- Single-window policy objective combining terminal turbulent kinetic energy and wall control
effort. -/
def episodeStepPolicyLoss {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    (μΩ : Measure Ω) (μΓ : Measure Γ) (lam Δt t : ℝ) (u_pred : ℝ → Ω → Vec3)
    (φ : ℝ → Γ → ℝ) : ℝ :=
  (∫ x, ‖u_pred (t + Δt) x‖ ^ 2 ∂μΩ) +
    (lam / Δt) * ∫ s, (∫ τ in t..(t + Δt), (φ τ s) ^ 2) ∂μΓ

theorem episodeStepPolicyLoss_def {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ] :
    episodeStepPolicyLoss (Ω := Ω) (Γ := Γ) = fun μΩ μΓ lam Δt t u_pred φ ↦
      (∫ x, ‖u_pred (t + Δt) x‖ ^ 2 ∂μΩ) +
        (lam / Δt) * ∫ s, (∫ τ in t..(t + Δt), (φ τ s) ^ 2) ∂μΓ := by rfl

@[simp, grind =]
theorem episodeStepPolicyLoss_apply {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    (μΩ : Measure Ω) (μΓ : Measure Γ) (lam Δt t : ℝ) (u_pred : ℝ → Ω → Vec3)
    (φ : ℝ → Γ → ℝ) :
    episodeStepPolicyLoss μΩ μΓ lam Δt t u_pred φ =
      (∫ x, ‖u_pred (t + Δt) x‖ ^ 2 ∂μΩ) +
        (lam / Δt) * ∫ s, (∫ τ in t..(t + Δt), (φ τ s) ^ 2) ∂μΓ := by rfl

/-- Nonnegativity of `episodeStepPolicyLoss` for $\lambda_n \ge 0$ and $\Delta t > 0$. -/
theorem episodeStepPolicyLoss_nonneg {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    (μΩ : Measure Ω) (μΓ : Measure Γ) {lam Δt : ℝ} (hlam : 0 ≤ lam) (hΔt : 0 < Δt) (t : ℝ)
    (u_pred : ℝ → Ω → Vec3) (φ : ℝ → Γ → ℝ) :
    0 ≤ episodeStepPolicyLoss μΩ μΓ lam Δt t u_pred φ := by
  rw [episodeStepPolicyLoss_apply]
  refine add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
    (mul_nonneg (div_nonneg hlam hΔt.le) (integral_nonneg fun _ ↦ ?_))
  exact intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _

/-- Episode-averaged policy loss $L_{\mathrm{policy}}(\varphi)$ under `μT : Measure ℝ`. -/
def policyLoss {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ] (μT : Measure ℝ)
    (μΩ : Measure Ω) (μΓ : Measure Γ) (lam Δt : ℝ) (u_pred : ℝ → Ω → Vec3)
    (φ : ℝ → Γ → ℝ) : ℝ :=
  ∫ t, episodeStepPolicyLoss μΩ μΓ lam Δt t u_pred φ ∂μT

theorem policyLoss_def {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ] :
    policyLoss (Ω := Ω) (Γ := Γ) =
      fun μT μΩ μΓ lam Δt u_pred φ ↦ ∫ t, episodeStepPolicyLoss μΩ μΓ lam Δt t u_pred φ ∂μT := by
  rfl

@[simp, grind =]
theorem policyLoss_apply {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ] (μT : Measure ℝ)
    (μΩ : Measure Ω) (μΓ : Measure Γ) (lam Δt : ℝ) (u_pred : ℝ → Ω → Vec3)
    (φ : ℝ → Γ → ℝ) : policyLoss μT μΩ μΓ lam Δt u_pred φ =
      ∫ t, episodeStepPolicyLoss μΩ μΓ lam Δt t u_pred φ ∂μT := by rfl

/-- Nonnegativity of `policyLoss` for $\lambda_n \ge 0$ and $\Delta t > 0$. -/
theorem policyLoss_nonneg {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ] (μT : Measure ℝ)
    (μΩ : Measure Ω) (μΓ : Measure Γ) {lam Δt : ℝ} (hlam : 0 ≤ lam) (hΔt : 0 < Δt)
    (u_pred : ℝ → Ω → Vec3) (φ : ℝ → Γ → ℝ) :
    0 ≤ policyLoss μT μΩ μΓ lam Δt u_pred φ :=
  integral_nonneg fun t ↦ episodeStepPolicyLoss_nonneg μΩ μΓ hlam hΔt t u_pred φ

/-! ### 4. Dyadic positional embeddings, feature inflation, and 3D FNO observer $M_O$ -/

/-- Dyadic wall-normal Fourier positional embedding coordinate $\gamma(y, j)$. -/
def posEmbCoord (y : ℝ) (j : ℕ) : ℝ :=
  if j % 2 = 0 then Real.sin ((2 : ℝ) ^ (j / 2) * Real.pi * y)
  else Real.cos ((2 : ℝ) ^ (j / 2) * Real.pi * y)

theorem posEmbCoord_def : posEmbCoord = fun y j ↦
    if j % 2 = 0 then Real.sin ((2 : ℝ) ^ (j / 2) * Real.pi * y)
    else Real.cos ((2 : ℝ) ^ (j / 2) * Real.pi * y) := by rfl

@[simp, grind =]
theorem posEmbCoord_apply (y : ℝ) (j : ℕ) : posEmbCoord y j =
    if j % 2 = 0 then Real.sin ((2 : ℝ) ^ (j / 2) * Real.pi * y)
    else Real.cos ((2 : ℝ) ^ (j / 2) * Real.pi * y) := by rfl

/-- 1-indexed dyadic positional embedding vector
$\mathrm{PosEmb}(y) = (\gamma(y, 1), \dots, \gamma(y, n_p)) \in \mathbb{R}^{n_p}$. -/
def posEmb (np : ℕ) (y : ℝ) : Fin np → ℝ := fun k ↦ posEmbCoord y (k.1 + 1)

theorem posEmb_def : posEmb = fun (np : ℕ) (y : ℝ) (k : Fin np) ↦ posEmbCoord y (k.1 + 1) := by
  rfl

@[simp, grind =]
theorem posEmb_apply (np : ℕ) (y : ℝ) (k : Fin np) :
    posEmb np y k = posEmbCoord y (k.1 + 1) := by rfl

/-- Continuity of `y ↦ posEmbCoord y j`. -/
theorem continuous_posEmbCoord (j : ℕ) : Continuous (fun y ↦ posEmbCoord y j) := by
  by_cases hj : j % 2 = 0 <;> simp only [posEmbCoord_apply, hj, ↓reduceIte]
  · exact Real.continuous_sin.comp (continuous_const.mul continuous_id)
  · exact Real.continuous_cos.comp (continuous_const.mul continuous_id)

/-- Continuity of `posEmb np`. -/
theorem continuous_posEmb (np : ℕ) : Continuous (posEmb np) :=
  continuous_pi fun k ↦ continuous_posEmbCoord (k.1 + 1)

/-- Uniform amplitude bound `|posEmbCoord y j| ≤ 1`. -/
theorem abs_posEmbCoord_le (y : ℝ) (j : ℕ) : |posEmbCoord y j| ≤ 1 := by
  rw [posEmbCoord_apply]; split_ifs
  · exact Real.abs_sin_le_one _
  · exact Real.abs_cos_le_one _

/-- Pythagorean identity $\gamma(y, 2m)^2 + \gamma(y, 2m + 1)^2 = 1$ for paired dyadic modes. -/
theorem posEmbCoord_even_sq_add_odd_sq (y : ℝ) (m : ℕ) :
    posEmbCoord y (2 * m) ^ 2 + posEmbCoord y (2 * m + 1) ^ 2 = 1 := by
  have heven : (2 * m) % 2 = 0 := Nat.mul_mod_right 2 m
  have hodd : (2 * m + 1) % 2 ≠ 0 := by omega
  simp only [posEmbCoord_apply, heven, hodd, ↓reduceIte, show (2 * m) / 2 = m by omega,
    show (2 * m + 1) / 2 = m by omega]
  exact Real.sin_sq_add_cos_sq _

/-- Dyadic spatial periodicity $\gamma(y + 2 / 2^{\lfloor j/2 \rfloor}, j) = \gamma(y, j)$. -/
theorem posEmbCoord_periodic (y : ℝ) (j : ℕ) :
    posEmbCoord (y + 2 / (2 : ℝ) ^ (j / 2)) j = posEmbCoord y j := by
  have hpow : (2 : ℝ) ^ (j / 2) ≠ 0 := pow_ne_zero (j / 2) two_ne_zero
  have harg : (2 : ℝ) ^ (j / 2) * Real.pi * (y + 2 / (2 : ℝ) ^ (j / 2)) =
      (2 : ℝ) ^ (j / 2) * Real.pi * y + 2 * Real.pi := by field_simp [hpow]
  simp only [posEmbCoord_apply, harg, Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- Feature inflation $h_{\mathrm{in}}(x, y, z) = h_c(x, z) \oplus \mathrm{PosEmb}(y)$ lifting a
2D wall latent field to the 3D channel domain. -/
def inflateFeature {Lx δ Lz : ℝ} {d1 np : ℕ} (hc : C(WallTorus Lx Lz, Fin d1 → ℝ)) :
    C(ChannelDomain Lx δ Lz, Fin (d1 + np) → ℝ) :=
  ⟨fun p ↦ Fin.append (hc (p.1, p.2.2)) (posEmb np (p.2.1 : ℝ)),
    (Fin.appendHomeomorph d1 np).continuous.comp
      ((hc.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).prodMk
        ((continuous_posEmb np).comp (continuous_subtype_val.comp
          (continuous_fst.comp continuous_snd))))⟩

theorem inflateFeature_def {Lx δ Lz : ℝ} {d1 np : ℕ} :
    inflateFeature (Lx := Lx) (δ := δ) (Lz := Lz) (d1 := d1) (np := np) = fun hc ↦
      ⟨fun p ↦ Fin.append (hc (p.1, p.2.2)) (posEmb np (p.2.1 : ℝ)),
        (Fin.appendHomeomorph d1 np).continuous.comp
          ((hc.continuous.comp
              (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).prodMk
            ((continuous_posEmb np).comp (continuous_subtype_val.comp
              (continuous_fst.comp continuous_snd))))⟩ := by rfl

@[simp, grind =]
theorem inflateFeature_apply {Lx δ Lz : ℝ} {d1 np : ℕ} (hc : C(WallTorus Lx Lz, Fin d1 → ℝ))
    (p : ChannelDomain Lx δ Lz) :
    inflateFeature (np := np) hc p = Fin.append (hc (p.1, p.2.2)) (posEmb np (p.2.1 : ℝ)) := by
  rfl

/-- Reynolds-conditioned 3D FNO observer operator $M_O$ mapping boundary actuation
`φ : C(WallTorus Lx Lz, ℝ)` through a 2D FNO encoder, MFN conditioning on `Re`, feature inflation,
and three 3D FNO velocity heads $(u, v, w)$. -/
def observerOperator {Lx δ Lz : ℝ} {M2 M3 d0 d1 np : ℕ}
    (μΓ : Measure (WallTorus Lx Lz)) (modes2D : Fin M2 → C(WallTorus Lx Lz, ℝ))
    (μΩ : Measure (ChannelDomain Lx δ Lz)) (modes3D : Fin M3 → C(ChannelDomain Lx δ Lz, ℝ))
    (σ_enc : ℝ → ℝ) (hσ_enc : Continuous σ_enc) (enc2D : FourierLayer M2 1 d0)
    (steps : List (MfnStep d0)) (W_mfn : Matrix (Fin d1) (Fin d0) ℝ) (b_mfn : Fin d1 → ℝ)
    (σ_dec : ℝ → ℝ) (hσ_dec : Continuous σ_dec) (heads3D : Fin 3 → FourierLayer M3 (d1 + np) 1)
    (Re : ℝ) (φ : C(WallTorus Lx Lz, ℝ)) : C(ChannelDomain Lx δ Lz, Vec3) :=
  let hin := inflateFeature (np := np) (mfnEval steps W_mfn b_mfn Re
    (fnoLayer μΓ modes2D σ_enc hσ_enc enc2D.localWeight enc2D.spectralWeight enc2D.bias
      (liftScalarChannel φ)))
  let comp (i : Fin 3) := projScalarChannel (fnoLayer μΩ modes3D σ_dec hσ_dec
    (heads3D i).localWeight (heads3D i).spectralWeight (heads3D i).bias hin)
  ⟨fun p ↦ WithLp.toLp 2 fun i ↦ comp i p,
    (PiLp.continuous_toLp 2 fun _ : Fin 3 ↦ ℝ).comp (continuous_pi fun i ↦ (comp i).continuous)⟩

theorem observerOperator_def {Lx δ Lz : ℝ} {M2 M3 d0 d1 np : ℕ} :
    observerOperator (Lx := Lx) (δ := δ) (Lz := Lz) (M2 := M2) (M3 := M3) (d0 := d0) (d1 := d1)
      (np := np) =
      fun μΓ modes2D μΩ modes3D σ_enc hσ_enc enc2D steps W_mfn b_mfn σ_dec hσ_dec heads3D Re φ ↦
        let hin := inflateFeature (np := np) (mfnEval steps W_mfn b_mfn Re
          (fnoLayer μΓ modes2D σ_enc hσ_enc enc2D.localWeight enc2D.spectralWeight enc2D.bias
            (liftScalarChannel φ)))
        let comp (i : Fin 3) := projScalarChannel (fnoLayer μΩ modes3D σ_dec hσ_dec
          (heads3D i).localWeight (heads3D i).spectralWeight (heads3D i).bias hin)
        ⟨fun p ↦ WithLp.toLp 2 fun i ↦ comp i p, (PiLp.continuous_toLp 2 fun _ : Fin 3 ↦ ℝ).comp
          (continuous_pi fun i ↦ (comp i).continuous)⟩ := by rfl

@[simp, grind =]
theorem observerOperator_apply {Lx δ Lz : ℝ} {M2 M3 d0 d1 np : ℕ}
    (μΓ : Measure (WallTorus Lx Lz)) (modes2D : Fin M2 → C(WallTorus Lx Lz, ℝ))
    (μΩ : Measure (ChannelDomain Lx δ Lz)) (modes3D : Fin M3 → C(ChannelDomain Lx δ Lz, ℝ))
    (σ_enc : ℝ → ℝ) (hσ_enc : Continuous σ_enc) (enc2D : FourierLayer M2 1 d0)
    (steps : List (MfnStep d0)) (W_mfn : Matrix (Fin d1) (Fin d0) ℝ) (b_mfn : Fin d1 → ℝ)
    (σ_dec : ℝ → ℝ) (hσ_dec : Continuous σ_dec) (heads3D : Fin 3 → FourierLayer M3 (d1 + np) 1)
    (Re : ℝ) (φ : C(WallTorus Lx Lz, ℝ)) (p : ChannelDomain Lx δ Lz) (i : Fin 3) :
    observerOperator (np := np) μΓ modes2D μΩ modes3D σ_enc hσ_enc enc2D steps W_mfn b_mfn σ_dec
      hσ_dec heads3D Re φ p i =
      fnoLayer μΩ modes3D σ_dec hσ_dec (heads3D i).localWeight (heads3D i).spectralWeight
        (heads3D i).bias (inflateFeature (np := np) (mfnEval steps W_mfn b_mfn Re
          (fnoLayer μΓ modes2D σ_enc hσ_enc enc2D.localWeight enc2D.spectralWeight enc2D.bias
            (liftScalarChannel φ)))) p 0 := by rfl

end Papers.arxiv_2510_03360

end
