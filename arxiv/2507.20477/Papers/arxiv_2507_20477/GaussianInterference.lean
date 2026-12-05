module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maojun Zhang, Guangxu Zhu, Xiaoming Chen,
   Kaibin Huang, Zhaoyang Zhang, "Rethinking Multi-User Communication in Semantic Domain:
   Enhanced OMDMA by Shuffle-Based Orthogonalization and Diffusion Denoising", arXiv:2507.20477
   (v1), https://arxiv.org/abs/2507.20477. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_20477.SymbolMapping
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import PaperLib.Probability.Distributions.GaussianSum
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# Multi-User MISO Recovery and Gaussian Inter-User Interference Distribution

This module formalizes the downlink multi-user MISO signal recovery model and the deterministic
and distributional signal-interference-noise decomposition of `arXiv:2507.20477v1`
(`SGDJSCC_arxiv.tex`, Section II-A and Section III-B, Lemma 1), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2507.20477».precodedSignal`, `Papers.«arxiv-2507.20477».receivedSignal`, and
  `Papers.«arxiv-2507.20477».recoveredFeature`: MISO precoding, received baseband sequence, and
  phase-compensated inverse-mapped latent feature recovery.
- `Papers.«arxiv-2507.20477».signalGain`, `Papers.«arxiv-2507.20477».interferencePower`,
  `Papers.«arxiv-2507.20477».unitCnInterferencePower`, and
  `Papers.«arxiv-2507.20477».recoveredFeature_decomp`: desired gain $\alpha_k$, interference-noise
  amplitudes $\tau_k$, and deterministic decomposition of $\hat{\mathbf{f}}_k$.
- `Papers.«arxiv-2507.20477».isOrthogonal_userPhaseMatrix`,
  `Papers.«arxiv-2507.20477».hasLaw_userPhaseMatrix_multivariateGaussian`,
  `Papers.«arxiv-2507.20477».not_indepFun_cos_sin_userRot90_stdGaussian`, and
  `Papers.«arxiv-2507.20477».exists_not_indepFun_cos_sin_userRot90`: orthogonality and Gaussian
  invariance of `userPhaseMatrix`, plus an unconditional $N = 1$, $\theta = \pi / 4$ witness.
- `Papers.«arxiv-2507.20477».hasLaw_symbolUnmap_cexp_properComplexGaussian_scale`,
  `Papers.«arxiv-2507.20477».hasLaw_symbolUnmap_cexp_properComplexGaussian`,
  `Papers.«arxiv-2507.20477».hasLaw_symbolUnmap_cexp_properComplexGaussian_unit`, and
  `Papers.«arxiv-2507.20477».not_hasLaw_symbolUnmap_unit_cn_stdGaussian`: complex Gaussian noise
  demapping across $v \ge 0$ and $N = 1$ separation of $\mathcal{CN}(0, 1)$ vs $\mathcal{N}(0, 1)$.
- `Papers.«arxiv-2507.20477».hasLaw_recoveredFeature_sub_signal`,
  `Papers.«arxiv-2507.20477».received_latent_feature_lemma`,
  `Papers.«arxiv-2507.20477».received_latent_feature_unit_cn`, and
  `Papers.«arxiv-2507.20477».exists_received_latent_feature_witness`: Gaussian residual law from
  primitive independence, plus a $K = 2$, $N_t = 2$, $N = 2$ witness with nonzero cross-phase.

## Source correspondence

- Section II-A (`SGDJSCC_arxiv.tex`, eqs. (3)–(5), lines 189–209): `precodedSignal`,
  `receivedSignal`, `receivedSignal_eq_inner_precodedSignal`, `recoveredFeature`.
- Section III-B, Lemma 1 (`\label{lemma: received latent feature}`, eqs. (10)–(15), lines
  283–320): `signalGain`, `interferencePower`, `unitCnInterferencePower`,
  `recoveredFeature_decomp`, `hasLaw_userPhaseMatrix_multivariateGaussian`,
  `hasLaw_symbolUnmap_cexp_properComplexGaussian_scale`,
  `hasLaw_symbolUnmap_cexp_properComplexGaussian`,
  `hasLaw_symbolUnmap_cexp_properComplexGaussian_unit`,
  `hasLaw_cross_shuffle_multivariateGaussian`, `hasLaw_recoveredFeature_sub_signal`,
  `received_latent_feature_lemma`, `received_latent_feature_unit_cn`,
  `exists_received_latent_feature_witness`.

## Mathematical notes

- In Lemma 1 (`SGDJSCC_arxiv.tex`, lines 310–316), user $m$'s interference is split into
  $(a) = \cos(\phi_{k,m} - \phi_{k,k}) |\mathbf{h}_k^H \mathbf{v}_m| X_{k,m}$ and
  $(b) = \sin(\phi_{k,m} - \phi_{k,k}) |\mathbf{h}_k^H \mathbf{v}_m| \mathbf{P}_k X_{k,m}$ with
  $X_{k,m} = \mathcal{C}_k^{-1}(\mathcal{C}_m(\mathbf{f}_m))$, appealing to independence to add
  covariances. Since $(a)$ and $(b)$ are linear images of $X_{k,m}$, they are not independent
  (`not_indepFun_cos_sin_userRot90_stdGaussian`, `exists_not_indepFun_cos_sin_userRot90`);
  instead, $(a) + (b) = |\mathbf{h}_k^H \mathbf{v}_m| \mathbf{Q}_{\sigma_k}(\phi_{k,m} -
  \phi_{k,k}) X_{k,m}$ is isotropic Gaussian by `hasLaw_userPhaseMatrix_multivariateGaussian`.
- In eq. (4) (`SGDJSCC_arxiv.tex`, line 201) and line 317, noise is written $n \sim
  \mathcal{CN}(0, 1)$ while $\mathcal{C}_k^{-1}(\sigma e^{-j\phi} \mathbf{n})$ is given covariance
  $\sigma^2 \mathbf{I}_{2N}$. Under unit-energy $\mathcal{CN}(0, I_N)$
  (`properComplexGaussianMeasure 0 1`, real/imag variance $1 / 2$), $\mathcal{C}_k^{-1}(\sigma
  e^{-j\phi} \mathbf{n})$ has covariance $(\sigma^2 / 2) \mathbf{I}_{2N}$
  (`hasLaw_symbolUnmap_cexp_properComplexGaussian_unit`,
  `not_hasLaw_symbolUnmap_unit_cn_stdGaussian`, `received_latent_feature_unit_cn`), whereas
  $\sigma^2 \mathbf{I}_{2N}$ corresponds to $\mathcal{CN}(0, 2 I_N)$
  (`hasLaw_symbolUnmap_cexp_properComplexGaussian`, `received_latent_feature_lemma`).
-/

public section

namespace Papers.arxiv_2507_20477

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators InnerProductSpace Matrix

/-! ### Multi-User MISO Downlink Signal and Recovery Model -/

/-- Precoded transmit vector $\sum_{k=1}^K [\mathbf{z}_k]_n \mathbf{v}_k$ at channel slot $n$. -/
noncomputable def precodedSignal {K Nt N : ℕ} (v : Fin K → EuclideanSpace ℂ (Fin Nt))
    (z : Fin K → Fin N → ℂ) (n : Fin N) : EuclideanSpace ℂ (Fin Nt) := ∑ k, z k n • v k

theorem precodedSignal_def {K Nt N : ℕ} (v : Fin K → EuclideanSpace ℂ (Fin Nt))
    (z : Fin K → Fin N → ℂ) : precodedSignal v z = fun n ↦ ∑ k, z k n • v k := by rfl

@[simp] theorem precodedSignal_apply {K Nt N : ℕ} (v : Fin K → EuclideanSpace ℂ (Fin Nt))
    (z : Fin K → Fin N → ℂ) (n : Fin N) : precodedSignal v z n = ∑ k, z k n • v k := by rfl

/-- Complex baseband symbol sequence received at user $k$, decomposing into the desired signal
component, cross-user MISO interference, and scaled additive channel noise. -/
noncomputable def receivedSignal {K Nt N : ℕ} (h v : Fin K → EuclideanSpace ℂ (Fin Nt))
    (z : Fin K → Fin N → ℂ) (σ_noise : ℝ) (noise : Fin N → ℂ) (k : Fin K) : Fin N → ℂ :=
  fun n ↦ inner ℂ (h k) (v k) * z k n +
    ∑ m ∈ Finset.univ.erase k, inner ℂ (h k) (v m) * z m n + (σ_noise : ℂ) * noise n

theorem receivedSignal_def {K Nt N : ℕ} (h v : Fin K → EuclideanSpace ℂ (Fin Nt))
    (z : Fin K → Fin N → ℂ) (σ_noise : ℝ) (noise : Fin N → ℂ) (k : Fin K) :
    receivedSignal h v z σ_noise noise k = fun n ↦ inner ℂ (h k) (v k) * z k n +
      ∑ m ∈ Finset.univ.erase k, inner ℂ (h k) (v m) * z m n + (σ_noise : ℂ) * noise n := by rfl

@[simp] theorem receivedSignal_apply {K Nt N : ℕ} (h v : Fin K → EuclideanSpace ℂ (Fin Nt))
    (z : Fin K → Fin N → ℂ) (σ_noise : ℝ) (noise : Fin N → ℂ) (k : Fin K) (n : Fin N) :
    receivedSignal h v z σ_noise noise k n = inner ℂ (h k) (v k) * z k n +
      ∑ m ∈ Finset.univ.erase k, inner ℂ (h k) (v m) * z m n + (σ_noise : ℂ) * noise n := by rfl

/-- User $k$'s received symbol at slot $n$ equals $\mathbf{h}_k^H [\mathbf{w}]_n$ plus noise. -/
theorem receivedSignal_eq_inner_precodedSignal {K Nt N : ℕ}
    (h v : Fin K → EuclideanSpace ℂ (Fin Nt)) (z : Fin K → Fin N → ℂ)
    (σ_noise : ℝ) (noise : Fin N → ℂ) (k : Fin K) (n : Fin N) :
    receivedSignal h v z σ_noise noise k n =
      inner ℂ (h k) (precodedSignal v z n) + (σ_noise : ℂ) * noise n := by
  rw [receivedSignal_apply, precodedSignal_apply, inner_sum]
  have hsum : inner ℂ (h k) (v k) * z k n +
        ∑ m ∈ Finset.univ.erase k, inner ℂ (h k) (v m) * z m n =
      ∑ m : Fin K, z m n * inner ℂ (h k) (v m) := by
    rw [Finset.add_sum_erase Finset.univ (fun m ↦ inner ℂ (h k) (v m) * z m n) (Finset.mem_univ k)]
    exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
  simp only [inner_smul_right, hsum]

/-- Phase-compensated and inverse-mapped latent feature $\hat{\mathbf{f}}_k =
\mathcal{C}_k^{-1}(e^{-j\phi_{k,k}} \mathbf{y}_k)$ recovered at user $k$. -/
noncomputable def recoveredFeature {K Nt N : ℕ} (σ : Fin K → Equiv.Perm (Fin N ⊕ Fin N))
    (h v : Fin K → EuclideanSpace ℂ (Fin Nt)) (σ_noise : ℝ) (noise : Fin N → ℂ)
    (k : Fin K) (f : Fin K → EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    EuclideanSpace ℝ (Fin N ⊕ Fin N) :=
  symbolUnmap (σ k) (Complex.exp (-(Complex.arg (inner ℂ (h k) (v k)) : ℂ) * Complex.I) •
    receivedSignal h v (fun m ↦ symbolMap (σ m) (f m)) σ_noise noise k)

theorem recoveredFeature_def {K Nt N : ℕ} (σ : Fin K → Equiv.Perm (Fin N ⊕ Fin N))
    (h v : Fin K → EuclideanSpace ℂ (Fin Nt)) (σ_noise : ℝ) (noise : Fin N → ℂ)
    (k : Fin K) (f : Fin K → EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    recoveredFeature σ h v σ_noise noise k f =
      symbolUnmap (σ k) (Complex.exp (-(Complex.arg (inner ℂ (h k) (v k)) : ℂ) * Complex.I) •
        receivedSignal h v (fun m ↦ symbolMap (σ m) (f m)) σ_noise noise k) := by rfl

/-! ### Deterministic Signal-Interference-Noise Decomposition -/

/-- Effective real amplitude gain $\alpha_k = |\mathbf{h}_k^H \mathbf{v}_k|$ at user $k$. -/
noncomputable def signalGain {Nt : ℕ} (h_k v_k : EuclideanSpace ℂ (Fin Nt)) : ℝ := ‖inner ℂ h_k v_k‖

theorem signalGain_def {Nt : ℕ} (h_k v_k : EuclideanSpace ℂ (Fin Nt)) :
    signalGain h_k v_k = ‖inner ℂ h_k v_k‖ := by rfl

@[simp] theorem signalGain_nonneg {Nt : ℕ} (h_k v_k : EuclideanSpace ℂ (Fin Nt)) :
    0 ≤ signalGain h_k v_k := norm_nonneg _

/-- Aggregated interference-plus-noise amplitude $\tau_k = \sqrt{\sum_{m \neq k} |\mathbf{h}_k^H
\mathbf{v}_m|^2 + \sigma^2}$ under $\mathcal{CN}(0, 2 I_N)$ noise. -/
noncomputable def interferencePower {K Nt : ℕ} (h v : Fin K → EuclideanSpace ℂ (Fin Nt))
    (σ_noise : ℝ) (k : Fin K) : ℝ :=
  Real.sqrt (∑ m ∈ Finset.univ.erase k, ‖inner ℂ (h k) (v m)‖ ^ 2 + σ_noise ^ 2)

theorem interferencePower_def {K Nt : ℕ} (h v : Fin K → EuclideanSpace ℂ (Fin Nt))
    (σ_noise : ℝ) (k : Fin K) : interferencePower h v σ_noise k =
      Real.sqrt (∑ m ∈ Finset.univ.erase k, ‖inner ℂ (h k) (v m)‖ ^ 2 + σ_noise ^ 2) := by rfl

@[simp] theorem interferencePower_nonneg {K Nt : ℕ} (h v : Fin K → EuclideanSpace ℂ (Fin Nt))
    (σ_noise : ℝ) (k : Fin K) : 0 ≤ interferencePower h v σ_noise k := Real.sqrt_nonneg _

@[simp] theorem sq_interferencePower {K Nt : ℕ} (h v : Fin K → EuclideanSpace ℂ (Fin Nt))
    (σ_noise : ℝ) (k : Fin K) : interferencePower h v σ_noise k ^ 2 =
      ∑ m ∈ Finset.univ.erase k, ‖inner ℂ (h k) (v m)‖ ^ 2 + σ_noise ^ 2 := by
  rw [interferencePower_def, Real.sq_sqrt]; positivity

/-- Aggregated interference-plus-noise amplitude $\sqrt{\sum_{m \neq k} |\mathbf{h}_k^H
\mathbf{v}_m|^2 + \sigma^2 / 2}$ under unit-energy $\mathcal{CN}(0, I_N)$ noise. -/
noncomputable def unitCnInterferencePower {K Nt : ℕ} (h v : Fin K → EuclideanSpace ℂ (Fin Nt))
    (σ_noise : ℝ) (k : Fin K) : ℝ :=
  Real.sqrt (∑ m ∈ Finset.univ.erase k, ‖inner ℂ (h k) (v m)‖ ^ 2 + σ_noise ^ 2 / 2)

theorem unitCnInterferencePower_def {K Nt : ℕ} (h v : Fin K → EuclideanSpace ℂ (Fin Nt))
    (σ_noise : ℝ) (k : Fin K) : unitCnInterferencePower h v σ_noise k =
      Real.sqrt (∑ m ∈ Finset.univ.erase k, ‖inner ℂ (h k) (v m)‖ ^ 2 + σ_noise ^ 2 / 2) := by rfl

@[simp] theorem unitCnInterferencePower_nonneg {K Nt : ℕ} (h v : Fin K → EuclideanSpace ℂ (Fin Nt))
    (σ_noise : ℝ) (k : Fin K) : 0 ≤ unitCnInterferencePower h v σ_noise k := Real.sqrt_nonneg _

@[simp] theorem sq_unitCnInterferencePower {K Nt : ℕ} (h v : Fin K → EuclideanSpace ℂ (Fin Nt))
    (σ_noise : ℝ) (k : Fin K) : unitCnInterferencePower h v σ_noise k ^ 2 =
      ∑ m ∈ Finset.univ.erase k, ‖inner ℂ (h k) (v m)‖ ^ 2 + σ_noise ^ 2 / 2 := by
  rw [unitCnInterferencePower_def, Real.sq_sqrt]; positivity

private lemma exp_neg_arg_mul_self (z : ℂ) :
    Complex.exp (-(z.arg : ℂ) * Complex.I) * z = (‖z‖ : ℂ) := by
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
  rw [mul_left_comm, ← Complex.exp_add]; simp

private lemma exp_neg_arg_mul_other (z w : ℂ) : Complex.exp (-(z.arg : ℂ) * Complex.I) * w =
    (‖w‖ : ℂ) * Complex.exp (((w.arg - z.arg : ℝ) : ℂ) * Complex.I) := by
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
  rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring

/-- Exact deterministic decomposition of $\hat{\mathbf{f}}_k$ into desired scaled feature
$\alpha_k \mathbf{f}_k$, phase-rotated cross-user shuffled features, and demapped channel noise. -/
theorem recoveredFeature_decomp {K Nt N : ℕ} (σ : Fin K → Equiv.Perm (Fin N ⊕ Fin N))
    (h v : Fin K → EuclideanSpace ℂ (Fin Nt)) (σ_noise : ℝ) (noise : Fin N → ℂ)
    (k : Fin K) (f : Fin K → EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    recoveredFeature σ h v σ_noise noise k f = signalGain (h k) (v k) • f k +
      ∑ m ∈ Finset.univ.erase k, ‖inner ℂ (h k) (v m)‖ • (userPhaseMatrix (σ k)
        (Complex.arg (inner ℂ (h k) (v m)) - Complex.arg (inner ℂ (h k) (v k)))).toEuclideanLin
        (symbolUnmap (σ k) (symbolMap (σ m) (f m))) +
      σ_noise • symbolUnmap (σ k)
        (Complex.exp (-(Complex.arg (inner ℂ (h k) (v k)) : ℂ) * Complex.I) • noise) := by
  let φ : ℝ := Complex.arg (inner ℂ (h k) (v k))
  let u : ℂ := Complex.exp (-(φ : ℂ) * Complex.I)
  have hvec : u • receivedSignal h v (fun m ↦ symbolMap (σ m) (f m)) σ_noise noise k =
      ((‖inner ℂ (h k) (v k)‖ : ℂ) • symbolMap (σ k) (f k)) +
        (∑ m ∈ Finset.univ.erase k, (‖inner ℂ (h k) (v m)‖ : ℂ) •
          (Complex.exp (((Complex.arg (inner ℂ (h k) (v m)) - φ : ℝ) : ℂ) * Complex.I) •
            symbolMap (σ m) (f m))) + ((σ_noise : ℂ) • (u • noise)) := by
    ext n; simp only [Pi.smul_apply, Pi.add_apply, Finset.sum_apply, receivedSignal_apply,
      smul_eq_mul]; rw [mul_add, mul_add, Finset.mul_sum]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (by rw [← mul_assoc, exp_neg_arg_mul_self]) ?_)
      (by ring)
    exact Finset.sum_congr rfl fun m _ ↦ by rw [← mul_assoc, exp_neg_arg_mul_other, mul_assoc]
  rw [recoveredFeature_def, show Complex.exp (-(Complex.arg (inner ℂ (h k) (v k)) : ℂ) *
      Complex.I) = u from rfl, hvec, symbolUnmap_add, symbolUnmap_add, symbolUnmap_ofReal_smul,
    symbolUnmap_symbolMap, signalGain_def, symbolUnmap_sum, symbolUnmap_ofReal_smul]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun m _ ↦ ?_)) rfl
  rw [symbolUnmap_ofReal_smul, symbolUnmap_cexp_mul_eq_userPhaseMatrix]

/-! ### Orthogonal Phase Rotation and Gaussian Interference Law -/

/-- Every `userPhaseMatrix σ θ` belongs to the real orthogonal group on `Fin N ⊕ Fin N`. -/
theorem isOrthogonal_userPhaseMatrix {N : ℕ} (σ : Equiv.Perm (Fin N ⊕ Fin N)) (θ : ℝ) :
    userPhaseMatrix σ θ ∈ Matrix.orthogonalGroup (Fin N ⊕ Fin N) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]; exact userPhaseMatrix_mul_transpose_self σ θ

/-- Isotropic centered multivariate Gaussian laws `multivariateGaussian 0 (v • 1)` (`0 ≤ v`) are
invariant under `userPhaseMatrix σ θ`. -/
theorem hasLaw_userPhaseMatrix_multivariateGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ} (σ : Equiv.Perm (Fin N ⊕ Fin N)) (θ : ℝ) {v : ℝ} (hv : 0 ≤ v)
    {X : Ω → EuclideanSpace ℝ (Fin N ⊕ Fin N)} (hX : HasLaw X (multivariateGaussian 0 (v • 1)) P) :
    HasLaw (fun ω ↦ (userPhaseMatrix σ θ).toEuclideanLin (X ω))
      (multivariateGaussian 0 (v • 1)) P := by
  have hmap := map_affine_multivariateGaussian (0 : EuclideanSpace ℝ (Fin N ⊕ Fin N))
    (Matrix.PosSemidef.one.smul hv) (userPhaseMatrix σ θ) 0
  have hcov : userPhaseMatrix σ θ * (v • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)) *
      (userPhaseMatrix σ θ)ᵀ = v • 1 := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, userPhaseMatrix_mul_transpose_self]
  simp only [map_zero, add_zero, hcov] at hmap
  exact (HasLaw.mk
    (userPhaseMatrix σ θ).toEuclideanLin.toContinuousLinearMap.measurable.aemeasurable hmap).comp hX

/-- On $N = 1$ at $\theta = \pi / 4$, the in-phase term $\cos(\pi / 4) X$ and quadrature term
$\sin(\pi / 4) \mathbf{P}_1 X$ of $X \sim \mathcal{N}(0, I_2)$ are not independent, although
their sum equals $\mathbf{Q}_1(\pi / 4) X \sim \mathcal{N}(0, I_2)$. -/
theorem not_indepFun_cos_sin_userRot90_stdGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)} (hX : HasLaw X (multivariateGaussian 0 1) P) :
    ¬ IndepFun (fun ω ↦ Real.cos (Real.pi / 4) • X ω) (fun ω ↦ Real.sin (Real.pi / 4) •
        (userRot90Matrix (1 : Equiv.Perm (Fin 1 ⊕ Fin 1))).toEuclideanLin (X ω)) P ∧
      (∀ ω, Real.cos (Real.pi / 4) • X ω + Real.sin (Real.pi / 4) •
          (userRot90Matrix (1 : Equiv.Perm (Fin 1 ⊕ Fin 1))).toEuclideanLin (X ω) =
        (userPhaseMatrix (1 : Equiv.Perm (Fin 1 ⊕ Fin 1)) (Real.pi / 4)).toEuclideanLin (X ω)) ∧
      HasLaw (fun ω ↦
        (userPhaseMatrix (1 : Equiv.Perm (Fin 1 ⊕ Fin 1)) (Real.pi / 4)).toEuclideanLin (X ω))
        (multivariateGaussian 0 1) P := by
  refine ⟨fun hind ↦ ?_, fun ω ↦ ?_, ?_⟩
  · let projInl : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℝ := fun u ↦ u (Sum.inl 0)
    let projInr : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℝ := fun u ↦ u (Sum.inr 0)
    have hind_coord := hind.comp (φ := projInl) (ψ := projInr) (by fun_prop) (by fun_prop)
    have heq : (projInr ∘ fun ω ↦ Real.sin (Real.pi / 4) •
          (userRot90Matrix (1 : Equiv.Perm (Fin 1 ⊕ Fin 1))).toEuclideanLin (X ω)) =
        (projInl ∘ fun ω ↦ Real.cos (Real.pi / 4) • X ω) := by
      funext ω; simp only [Function.comp_apply, projInl, projInr, PiLp.smul_apply, smul_eq_mul,
        userRot90Matrix_one, Real.cos_pi_div_four, Real.sin_pi_div_four]
      congr 1; change ((rot90Matrix 1) *ᵥ (X ω).ofLp) (Sum.inr 0) = X ω (Sum.inl 0)
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    rw [heq] at hind_coord
    let hL : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) →L[ℝ] ℝ :=
      Real.cos (Real.pi / 4) • EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl (0 : Fin 1))
    have hmem : MemLp (projInl ∘ fun ω ↦ Real.cos (Real.pi / 4) • X ω) 2 P := by
      have hL_mem : MemLp hL 2 (P.map X) := by
        rw [hX.map_eq]; exact hL.comp_memLp' IsGaussian.memLp_two_id
      rw [show (projInl ∘ fun ω ↦ Real.cos (Real.pi / 4) • X ω) = hL ∘ X by
        funext ω; simp [hL, projInl]]
      exact (memLp_map_measure_iff hL.continuous.aestronglyMeasurable hX.aemeasurable).mp hL_mem
    have hcov_val := hX.covariance_comp
      (f := fun x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ Real.cos (Real.pi / 4) * x (Sum.inl 0))
      (g := fun x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ Real.cos (Real.pi / 4) * x (Sum.inl 0))
      (by fun_prop) (by fun_prop)
    rw [covariance_const_mul_left, covariance_const_mul_right,
      covariance_eval_multivariateGaussian Matrix.PosSemidef.one,
      show ((fun x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦
        Real.cos (Real.pi / 4) * x (Sum.inl 0)) ∘ X) =
        (projInl ∘ fun ω ↦ Real.cos (Real.pi / 4) • X ω) by funext ω; simp [projInl],
      hind_coord.covariance_eq_zero hmem hmem] at hcov_val
    simp only [Matrix.one_apply_eq, Real.cos_pi_div_four] at hcov_val
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  · rw [userPhaseMatrix_def, map_add, map_smul, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.smul_apply]
    congr 2; ext idx
    change (X ω).ofLp idx = ((1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) *ᵥ (X ω).ofLp) idx
    rw [Matrix.one_mulVec]
  · simpa only [one_smul] using hasLaw_userPhaseMatrix_multivariateGaussian
      (1 : Equiv.Perm (Fin 1 ⊕ Fin 1)) (Real.pi / 4) zero_le_one (by simpa only [one_smul] using hX)

/-- Unconditional probability-space witness on `(EuclideanSpace ℝ (Fin 1 ⊕ Fin 1),
multivariateGaussian 0 1)` for `not_indepFun_cos_sin_userRot90_stdGaussian`. -/
theorem exists_not_indepFun_cos_sin_userRot90 :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)), HasLaw X (multivariateGaussian 0 1) P ∧
      ¬ IndepFun (fun ω ↦ Real.cos (Real.pi / 4) • X ω) (fun ω ↦ Real.sin (Real.pi / 4) •
          (userRot90Matrix (1 : Equiv.Perm (Fin 1 ⊕ Fin 1))).toEuclideanLin (X ω)) P ∧
      (∀ ω, Real.cos (Real.pi / 4) • X ω + Real.sin (Real.pi / 4) •
          (userRot90Matrix (1 : Equiv.Perm (Fin 1 ⊕ Fin 1))).toEuclideanLin (X ω) =
        (userPhaseMatrix (1 : Equiv.Perm (Fin 1 ⊕ Fin 1)) (Real.pi / 4)).toEuclideanLin (X ω)) ∧
      HasLaw (fun ω ↦
        (userPhaseMatrix (1 : Equiv.Perm (Fin 1 ⊕ Fin 1)) (Real.pi / 4)).toEuclideanLin (X ω))
        (multivariateGaussian 0 1) P := by
  let μ : Measure (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) := multivariateGaussian 0 1
  have hX : HasLaw (id : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
      μ μ := ⟨aemeasurable_id, Measure.map_id⟩
  exact ⟨_, inferInstance, μ, inferInstance, id, hX, not_indepFun_cos_sin_userRot90_stdGaussian hX⟩

/-- Phase-rotating a centered proper complex Gaussian noise vector of covariance $(2v) I_N$
($v \ge 0$, variance $v$ per real/imaginary coordinate) and applying `symbolUnmap σ` yields
`multivariateGaussian 0 (v • 1)`. -/
theorem hasLaw_symbolUnmap_cexp_properComplexGaussian_scale
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    (σ : Equiv.Perm (Fin N ⊕ Fin N)) (θ : ℝ) {v : ℝ} (hv : 0 ≤ v) {Z : Ω → Fin N → ℂ}
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 (((2 * v : ℝ) : ℂ) • 1)) P) :
    HasLaw (fun ω ↦ symbolUnmap σ (Complex.exp ((θ : ℂ) * Complex.I) • Z ω))
      (multivariateGaussian 0 (v • 1)) P := by
  let u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  let C : Matrix (Fin N) (Fin N) ℂ := ((2 * v : ℝ) : ℂ) • 1
  have hZ_rot : HasLaw (fun ω ↦ u • Z ω) (properComplexGaussianMeasure 0 C) P :=
    (HasLaw.mk (by fun_prop : Measurable fun z : Fin N → ℂ ↦ u • z).aemeasurable
      (properComplexGaussianMeasure_centered_rotation C (Complex.norm_exp_ofReal_mul_I θ))).comp hZ
  have hreal := hZ_rot.complexToRealEuclidean_properComplexGaussianMeasure
  have hcov : complexGaussianRealCovariance C =
      v • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) := by
    ext (i | i) (j | j)
    · rw [complexGaussianRealCovariance_inl_inl]; by_cases hij : i = j <;> simp [C, hij]
    · rw [complexGaussianRealCovariance_inl_inr]; by_cases hij : i = j <;> simp [C, hij]
    · rw [complexGaussianRealCovariance_inr_inl]; by_cases hij : i = j <;> simp [C, hij]
    · rw [complexGaussianRealCovariance_inr_inr]; by_cases hij : i = j <;> simp [C, hij]
  rw [map_zero, hcov] at hreal
  have hperm_map := map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin N ⊕ Fin N)) (Matrix.PosSemidef.one.smul hv) (permMatrix σ)ᵀ 0
  have hperm_cov : (permMatrix σ)ᵀ * (v • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)) *
      (permMatrix σ)ᵀᵀ = v • 1 := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.transpose_transpose,
      permMatrix_transpose_mul_self]
  simp only [map_zero, add_zero, hperm_cov] at hperm_map
  refine ((HasLaw.mk
    (permMatrix σ)ᵀ.toEuclideanLin.toContinuousLinearMap.measurable.aemeasurable
    hperm_map).comp hreal).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [Function.comp_apply, LinearMap.coe_toContinuousLinearMap',
    permMatrix_transpose_toEuclideanLin_apply, symbolUnmap_def, u]

/-- Phase-rotating a centered proper complex Gaussian vector of covariance $2 I_N$ and applying
`symbolUnmap σ` yields `multivariateGaussian 0 1`. -/
theorem hasLaw_symbolUnmap_cexp_properComplexGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    (σ : Equiv.Perm (Fin N ⊕ Fin N)) (θ : ℝ) {Z : Ω → Fin N → ℂ}
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 ((2 : ℂ) • 1)) P) :
    HasLaw (fun ω ↦ symbolUnmap σ (Complex.exp ((θ : ℂ) * Complex.I) • Z ω))
      (multivariateGaussian 0 1) P := by
  simpa only [one_smul] using hasLaw_symbolUnmap_cexp_properComplexGaussian_scale σ θ
    zero_le_one (by simpa only [mul_one, Complex.ofReal_ofNat] using hZ)

/-- Phase-rotating a unit-energy centered proper complex Gaussian vector $\mathcal{CN}(0, I_N)$
and applying `symbolUnmap σ` yields `multivariateGaussian 0 ((2⁻¹ : ℝ) • 1)`. -/
theorem hasLaw_symbolUnmap_cexp_properComplexGaussian_unit
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    (σ : Equiv.Perm (Fin N ⊕ Fin N)) (θ : ℝ) {Z : Ω → Fin N → ℂ}
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 1) P) :
    HasLaw (fun ω ↦ symbolUnmap σ (Complex.exp ((θ : ℂ) * Complex.I) • Z ω))
      (multivariateGaussian 0 ((2⁻¹ : ℝ) • 1)) P := by
  refine hasLaw_symbolUnmap_cexp_properComplexGaussian_scale σ θ (by positivity) ?_
  have h1 : (((2 * (2⁻¹ : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) = 1 := by norm_num
  rwa [h1]

/-- On $N = 1$, applying `symbolUnmap` to a unit-energy complex Gaussian sample from
`properComplexGaussianMeasure 0 1` does not yield `multivariateGaussian 0 1`. -/
theorem not_hasLaw_symbolUnmap_unit_cn_stdGaussian :
    ¬ HasLaw (fun ω : Fin 1 → ℂ ↦ symbolUnmap (1 : Equiv.Perm (Fin 1 ⊕ Fin 1)) ω)
      (multivariateGaussian 0 1)
      (properComplexGaussianMeasure 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
  intro h_one
  let μ : Measure (Fin 1 → ℂ) := properComplexGaussianMeasure 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)
  have h_half : HasLaw (fun ω : Fin 1 → ℂ ↦ symbolUnmap (1 : Equiv.Perm (Fin 1 ⊕ Fin 1)) ω)
      (multivariateGaussian 0 ((2⁻¹ : ℝ) • 1)) μ :=
    (hasLaw_symbolUnmap_cexp_properComplexGaussian_unit (1 : Equiv.Perm (Fin 1 ⊕ Fin 1)) 0
      (⟨aemeasurable_id, Measure.map_id⟩ : HasLaw id μ μ)).congr
      (Filter.Eventually.of_forall fun ω ↦ by simp)
  let proj0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℝ := fun x ↦ x (Sum.inl 0)
  have hcov1 := h_one.covariance_comp (f := proj0) (g := proj0) (by fun_prop) (by fun_prop)
  have hcov2 := h_half.covariance_comp (f := proj0) (g := proj0) (by fun_prop) (by fun_prop)
  rw [covariance_eval_multivariateGaussian Matrix.PosSemidef.one] at hcov1
  rw [covariance_eval_multivariateGaussian
    (Matrix.PosSemidef.one.smul (by positivity : (0 : ℝ) ≤ 2⁻¹))] at hcov2
  have heq := hcov1.symm.trans hcov2; simp at heq

/-- Cross-user mapping and demapping $\mathcal{C}_{\sigma_k}^{-1}(\mathcal{C}_{\sigma_m}(\cdot))$
preserves the standard multivariate Gaussian law `multivariateGaussian 0 1`. -/
theorem hasLaw_cross_shuffle_multivariateGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    (σₖ σₘ : Equiv.Perm (Fin N ⊕ Fin N)) {X : Ω → EuclideanSpace ℝ (Fin N ⊕ Fin N)}
    (hX : HasLaw X (multivariateGaussian 0 1) P) :
    HasLaw (fun ω ↦ symbolUnmap σₖ (symbolMap σₘ (X ω))) (multivariateGaussian 0 1) P := by
  have hmap := map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin N ⊕ Fin N)) Matrix.PosSemidef.one (permMatrix (σₘ * σₖ⁻¹)) 0
  simp only [map_zero, add_zero, Matrix.mul_one, permMatrix_mul_transpose_self] at hmap
  refine ((HasLaw.mk
    (permMatrix (σₘ * σₖ⁻¹)).toEuclideanLin.toContinuousLinearMap.measurable.aemeasurable
    hmap).comp hX).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [Function.comp_apply, LinearMap.coe_toContinuousLinearMap',
    permMatrix_toEuclideanLin_apply, symbolUnmap_symbolMap_cross]

private lemma hasLaw_smul_multivariateGaussian_scale {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ} (c : ℝ) {v : ℝ} (hv : 0 ≤ v)
    {X : Ω → EuclideanSpace ℝ (Fin N ⊕ Fin N)} (hX : HasLaw X (multivariateGaussian 0 (v • 1)) P) :
    HasLaw (fun ω ↦ c • X ω)
      (multivariateGaussian 0
        ((c ^ 2 * v) • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ))) P := by
  have hmap := map_add_smul_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin N ⊕ Fin N)) (Matrix.PosSemidef.one.smul hv) 0 c
  simp only [zero_add, smul_zero, smul_smul] at hmap
  exact (HasLaw.mk (by fun_prop : Measurable fun z : EuclideanSpace ℝ (Fin N ⊕ Fin N) ↦
    c • z).aemeasurable hmap).comp hX

private lemma hasLaw_recoveredFeature_sub_signal_scale
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K Nt N : ℕ} (σ : Fin K → Equiv.Perm (Fin N ⊕ Fin N))
    (h v : Fin K → EuclideanSpace ℂ (Fin Nt)) (σ_noise : ℝ) {v_noise : ℝ} (hv : 0 ≤ v_noise)
    (noise : Ω → Fin N → ℂ) (k : Fin K) (f : Fin K → Ω → EuclideanSpace ℝ (Fin N ⊕ Fin N))
    (hindep : iIndepFun (β := fun o : Option { m : Fin K // m ≠ k } ↦
        Option.rec (Fin N → ℂ) (fun _ ↦ EuclideanSpace ℝ (Fin N ⊕ Fin N)) o)
      (m := fun o ↦ Option.rec inferInstance (fun _ ↦ inferInstance) o)
      (fun o ↦ Option.rec noise (fun m ↦ f m.1) o) P)
    (h_cross : ∀ m, m ≠ k →
      HasLaw (fun ω ↦ symbolUnmap (σ k) (symbolMap (σ m) (f m ω))) (multivariateGaussian 0 1) P)
    (h_noise : HasLaw noise (properComplexGaussianMeasure 0 (((2 * v_noise : ℝ) : ℂ) • 1)) P) :
    HasLaw (fun ω ↦ recoveredFeature σ h v σ_noise (noise ω) k (fun m ↦ f m ω) -
        signalGain (h k) (v k) • f k ω)
      (multivariateGaussian 0
        ((∑ m ∈ Finset.univ.erase k, ‖inner ℂ (h k) (v m)‖ ^ 2 +
          σ_noise ^ 2 * v_noise) • 1)) P := by
  let mβ : (o : Option { m : Fin K // m ≠ k }) →
      MeasurableSpace (Option.rec (Fin N → ℂ) (fun _ ↦ EuclideanSpace ℝ (Fin N ⊕ Fin N)) o) :=
    fun o ↦ Option.rec inferInstance (fun _ ↦ inferInstance) o
  let Y : (o : Option { m : Fin K // m ≠ k }) → Ω →
      Option.rec (Fin N → ℂ) (fun _ ↦ EuclideanSpace ℝ (Fin N ⊕ Fin N)) o :=
    fun o ↦ Option.rec noise (fun m ↦ f m.1) o
  let u : ℂ := Complex.exp (-(Complex.arg (inner ℂ (h k) (v k)) : ℂ) * Complex.I)
  let g : (o : Option { m : Fin K // m ≠ k }) →
      Option.rec (Fin N → ℂ) (fun _ ↦ EuclideanSpace ℝ (Fin N ⊕ Fin N)) o →
      EuclideanSpace ℝ (Fin N ⊕ Fin N) := fun o ↦
    Option.rec (fun z ↦ σ_noise • (symbolEquiv (σ k)).symm (u • z)) (fun m x ↦
      ‖inner ℂ (h k) (v m.1)‖ • (userPhaseMatrix (σ k) (Complex.arg (inner ℂ (h k) (v m.1)) -
        Complex.arg (inner ℂ (h k) (v k)))).toEuclideanLin
        ((symbolEquiv (σ k)).symm (symbolEquiv (σ m.1) x))) o
  have hg_meas : ∀ o, @Measurable _ _ (mβ o) _ (g o) := by
    rintro (_ | m)
    · exact Measurable.const_smul ((symbolEquiv (σ k)).symm.continuous.measurable.comp
        (by fun_prop : Measurable fun z : Fin N → ℂ ↦ u • z)) σ_noise
    · exact Measurable.const_smul
        ((userPhaseMatrix (σ k) (Complex.arg (inner ℂ (h k) (v m.1)) -
          Complex.arg (inner ℂ (h k) (v k)))).toEuclideanLin.toContinuousLinearMap.measurable.comp
          ((symbolEquiv (σ k)).symm.continuous.measurable.comp
            (symbolEquiv (σ m.1)).continuous.measurable)) ‖inner ℂ (h k) (v m.1)‖
  have hindep_Z : iIndepFun (fun o ↦ g o ∘ Y o) P :=
    hindep.comp (mβ := mβ) (γ := fun _ ↦ EuclideanSpace ℝ (Fin N ⊕ Fin N)) g hg_meas
  let w : Option { m : Fin K // m ≠ k } → ℝ := fun o ↦
    Option.rec (σ_noise ^ 2 * v_noise) (fun m ↦ ‖inner ℂ (h k) (v m.1)‖ ^ 2) o
  have hS : ∀ o, (w o • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)).PosSemidef := by
    rintro (_ | m) <;> exact Matrix.PosSemidef.one.smul (by dsimp only [w]; positivity)
  have hZ_law : ∀ o, HasLaw (g o ∘ Y o)
      (multivariateGaussian 0 (w o • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ))) P := by
    rintro (_ | m)
    · simp only [g, Y, w, Function.comp_def, symbolEquiv_symm_apply]
      have hdemap : HasLaw (fun ω ↦ symbolUnmap (σ k) (u • noise ω))
          (multivariateGaussian 0 (v_noise • 1)) P := by
        have h0 := hasLaw_symbolUnmap_cexp_properComplexGaussian_scale (σ k)
          (-Complex.arg (inner ℂ (h k) (v k))) hv h_noise
        simpa only [u, Complex.ofReal_neg, neg_mul] using h0
      exact hasLaw_smul_multivariateGaussian_scale σ_noise hv hdemap
    · simp only [g, Y, w, Function.comp_def, symbolEquiv_apply, symbolEquiv_symm_apply]
      have hrot := hasLaw_userPhaseMatrix_multivariateGaussian (σ k)
        (Complex.arg (inner ℂ (h k) (v m.1)) - Complex.arg (inner ℂ (h k) (v k)))
        zero_le_one (by simpa only [one_smul] using h_cross m.1 m.2)
      simpa only [mul_one] using
        hasLaw_smul_multivariateGaussian_scale ‖inner ℂ (h k) (v m.1)‖ zero_le_one hrot
  have hsum := hindep_Z.hasLaw_sum_multivariateGaussian_zero hZ_law hS
  have hcov_eq : (∑ o : Option { m : Fin K // m ≠ k },
        w o • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)) =
      (∑ m ∈ Finset.univ.erase k, ‖inner ℂ (h k) (v m)‖ ^ 2 + σ_noise ^ 2 * v_noise) • 1 := by
    rw [← Finset.sum_smul, Fintype.sum_option]; congr 1; dsimp only [w]
    rw [add_comm (σ_noise ^ 2 * v_noise), ← Finset.sum_subtype (Finset.univ.erase k)
      (fun m ↦ by simp) (fun m ↦ ‖inner ℂ (h k) (v m)‖ ^ 2)]
  rw [hcov_eq] at hsum
  refine hsum.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [Finset.sum_apply, Fintype.sum_option, recoveredFeature_decomp]
  simp only [g, Y, u, Function.comp_apply, symbolEquiv_apply, symbolEquiv_symm_apply]
  rw [← Finset.sum_subtype (Finset.univ.erase k) (fun m ↦ by simp)
    (fun m ↦ ‖inner ℂ (h k) (v m)‖ • (userPhaseMatrix (σ k)
      (Complex.arg (inner ℂ (h k) (v m)) - Complex.arg (inner ℂ (h k) (v k)))).toEuclideanLin
      (symbolUnmap (σ k) (symbolMap (σ m) (f m ω))))]
  abel

/-- When complex channel noise $\mathbf{n} \sim \mathcal{CN}(0, 2 I_N)$ and interfering latent
features $\mathbf{f}_m$ ($m \neq k$) are mutually independent and each cross-demapped feature
$\mathcal{C}_k^{-1}(\mathcal{C}_m(\mathbf{f}_m))$ has law $\mathcal{N}(\mathbf{0},
\mathbf{I}_{2N})$, the residual $\hat{\mathbf{f}}_k - \alpha_k \mathbf{f}_k$ has law
$\mathcal{N}(\mathbf{0}, \tau_k^2 \mathbf{I}_{2N})$. -/
theorem hasLaw_recoveredFeature_sub_signal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K Nt N : ℕ} (σ : Fin K → Equiv.Perm (Fin N ⊕ Fin N))
    (h v : Fin K → EuclideanSpace ℂ (Fin Nt)) (σ_noise : ℝ) (noise : Ω → Fin N → ℂ) (k : Fin K)
    (f : Fin K → Ω → EuclideanSpace ℝ (Fin N ⊕ Fin N))
    (hindep : iIndepFun (β := fun o : Option { m : Fin K // m ≠ k } ↦
        Option.rec (Fin N → ℂ) (fun _ ↦ EuclideanSpace ℝ (Fin N ⊕ Fin N)) o)
      (m := fun o ↦ Option.rec inferInstance (fun _ ↦ inferInstance) o)
      (fun o ↦ Option.rec noise (fun m ↦ f m.1) o) P)
    (h_cross : ∀ m, m ≠ k →
      HasLaw (fun ω ↦ symbolUnmap (σ k) (symbolMap (σ m) (f m ω))) (multivariateGaussian 0 1) P)
    (h_noise : HasLaw noise (properComplexGaussianMeasure 0 ((2 : ℂ) • 1)) P) :
    HasLaw (fun ω ↦ recoveredFeature σ h v σ_noise (noise ω) k (fun m ↦ f m ω) -
        signalGain (h k) (v k) • f k ω)
      (multivariateGaussian 0 ((interferencePower h v σ_noise k ^ 2) • 1)) P := by
  rw [sq_interferencePower]
  simpa only [mul_one] using hasLaw_recoveredFeature_sub_signal_scale σ h v σ_noise zero_le_one
    noise k f hindep h_cross (by simpa only [mul_one, Complex.ofReal_ofNat] using h_noise)

private lemma normalize_residual_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {τ : ℝ} (hτ : 0 < τ) {R : Ω → EuclideanSpace ℝ (Fin N ⊕ Fin N)}
    (hR : HasLaw R (multivariateGaussian 0 ((τ ^ 2) • 1)) P) :
    HasLaw (fun ω ↦ τ⁻¹ • R ω) (multivariateGaussian 0 1) P := by
  have hmap := map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin N ⊕ Fin N))
    (Matrix.PosSemidef.one.smul (sq_nonneg τ)) 0 τ⁻¹
  have hscale : (τ⁻¹ ^ 2) • ((τ ^ 2) • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)) = 1 := by
    rw [smul_smul, ← mul_pow, inv_mul_cancel₀ hτ.ne', one_pow, one_smul]
  simp only [zero_add, smul_zero, hscale] at hmap
  exact (HasLaw.mk (by fun_prop : Measurable fun z : EuclideanSpace ℝ (Fin N ⊕ Fin N) ↦
    τ⁻¹ • z).aemeasurable hmap).comp hR

/-- Normalized Gaussian representation of user $k$'s recovered latent feature under
$\mathcal{CN}(0, 2 I_N)$ noise: when `0 < interferencePower h v σ_noise k`, scaling the residual
by $\tau_k^{-1}$ yields $\mathbf{n}_r \sim \mathcal{N}(\mathbf{0}, \mathbf{I}_{2N})$ with
$\hat{\mathbf{f}}_k = \alpha_k \mathbf{f}_k + \tau_k \mathbf{n}_r$. -/
theorem received_latent_feature_lemma {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K Nt N : ℕ} (σ : Fin K → Equiv.Perm (Fin N ⊕ Fin N))
    (h v : Fin K → EuclideanSpace ℂ (Fin Nt)) (σ_noise : ℝ) (noise : Ω → Fin N → ℂ) (k : Fin K)
    (f : Fin K → Ω → EuclideanSpace ℝ (Fin N ⊕ Fin N)) (hτ : 0 < interferencePower h v σ_noise k)
    (hindep : iIndepFun (β := fun o : Option { m : Fin K // m ≠ k } ↦
        Option.rec (Fin N → ℂ) (fun _ ↦ EuclideanSpace ℝ (Fin N ⊕ Fin N)) o)
      (m := fun o ↦ Option.rec inferInstance (fun _ ↦ inferInstance) o)
      (fun o ↦ Option.rec noise (fun m ↦ f m.1) o) P)
    (h_cross : ∀ m, m ≠ k →
      HasLaw (fun ω ↦ symbolUnmap (σ k) (symbolMap (σ m) (f m ω))) (multivariateGaussian 0 1) P)
    (h_noise : HasLaw noise (properComplexGaussianMeasure 0 ((2 : ℂ) • 1)) P) :
    let n_r : Ω → EuclideanSpace ℝ (Fin N ⊕ Fin N) := fun ω ↦ (interferencePower h v σ_noise k)⁻¹ •
      (recoveredFeature σ h v σ_noise (noise ω) k (fun m ↦ f m ω) - signalGain (h k) (v k) • f k ω)
    HasLaw n_r (multivariateGaussian 0 1) P ∧
      ∀ ω, recoveredFeature σ h v σ_noise (noise ω) k (fun m ↦ f m ω) =
        signalGain (h k) (v k) • f k ω + interferencePower h v σ_noise k • n_r ω := by
  intro n_r
  refine ⟨normalize_residual_hasLaw hτ
    (hasLaw_recoveredFeature_sub_signal σ h v σ_noise noise k f hindep h_cross h_noise), fun ω ↦ ?_⟩
  dsimp only [n_r]; rw [smul_smul, mul_inv_cancel₀ hτ.ne', one_smul, add_sub_cancel]

/-- Unit-energy $\mathcal{CN}(0, I_N)$ counterpart of `received_latent_feature_lemma` with
amplitude `unitCnInterferencePower`. -/
theorem received_latent_feature_unit_cn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K Nt N : ℕ} (σ : Fin K → Equiv.Perm (Fin N ⊕ Fin N))
    (h v : Fin K → EuclideanSpace ℂ (Fin Nt)) (σ_noise : ℝ) (noise : Ω → Fin N → ℂ) (k : Fin K)
    (f : Fin K → Ω → EuclideanSpace ℝ (Fin N ⊕ Fin N))
    (hτ : 0 < unitCnInterferencePower h v σ_noise k)
    (hindep : iIndepFun (β := fun o : Option { m : Fin K // m ≠ k } ↦
        Option.rec (Fin N → ℂ) (fun _ ↦ EuclideanSpace ℝ (Fin N ⊕ Fin N)) o)
      (m := fun o ↦ Option.rec inferInstance (fun _ ↦ inferInstance) o)
      (fun o ↦ Option.rec noise (fun m ↦ f m.1) o) P)
    (h_cross : ∀ m, m ≠ k →
      HasLaw (fun ω ↦ symbolUnmap (σ k) (symbolMap (σ m) (f m ω))) (multivariateGaussian 0 1) P)
    (h_noise : HasLaw noise (properComplexGaussianMeasure 0 1) P) :
    let n_r : Ω → EuclideanSpace ℝ (Fin N ⊕ Fin N) := fun ω ↦
      (unitCnInterferencePower h v σ_noise k)⁻¹ • (recoveredFeature σ h v σ_noise (noise ω) k
        (fun m ↦ f m ω) - signalGain (h k) (v k) • f k ω)
    HasLaw n_r (multivariateGaussian 0 1) P ∧
      ∀ ω, recoveredFeature σ h v σ_noise (noise ω) k (fun m ↦ f m ω) =
        signalGain (h k) (v k) • f k ω + unitCnInterferencePower h v σ_noise k • n_r ω := by
  intro n_r
  have h1 : (((2 * (2⁻¹ : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) = 1 := by norm_num
  have hsub := hasLaw_recoveredFeature_sub_signal_scale σ h v σ_noise
    (by positivity : (0 : ℝ) ≤ 2⁻¹) noise k f hindep h_cross (by rwa [h1])
  rw [show ∑ m ∈ Finset.univ.erase k, ‖inner ℂ (h k) (v m)‖ ^ 2 + σ_noise ^ 2 * 2⁻¹ =
    unitCnInterferencePower h v σ_noise k ^ 2 by rw [sq_unitCnInterferencePower]; ring] at hsub
  refine ⟨normalize_residual_hasLaw hτ hsub, fun ω ↦ ?_⟩
  dsimp only [n_r]; rw [smul_smul, mul_inv_cancel₀ hτ.ne', one_smul, add_sub_cancel]

/-- Non-degenerate ($K = 2$, $N_t = 2$, $N = 2$) witness instantiating
`received_latent_feature_lemma` with distinct user permutations, nonzero complex cross-phase,
positive signal gain, and positive interference-plus-noise amplitude. -/
theorem exists_received_latent_feature_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (σ : Fin 2 → Equiv.Perm (Fin 2 ⊕ Fin 2)) (h v : Fin 2 → EuclideanSpace ℂ (Fin 2))
      (noise : Ω → Fin 2 → ℂ) (f : Fin 2 → Ω → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)),
      σ 0 ≠ σ 1 ∧ Complex.arg (inner ℂ (h 0) (v 1)) - Complex.arg (inner ℂ (h 0) (v 0)) ≠ 0 ∧
      0 < signalGain (h 0) (v 0) ∧ 0 < interferencePower h v 1 0 ∧
      HasLaw (fun ω ↦ (interferencePower h v 1 0)⁻¹ •
        (recoveredFeature σ h v 1 (noise ω) 0 (fun m ↦ f m ω) - signalGain (h 0) (v 0) • f 0 ω))
        (multivariateGaussian 0 1) P := by
  let μ : Measure (Fin 2 → ℂ) := properComplexGaussianMeasure 0 ((2 : ℂ) • 1)
  let P : Measure (Option (Fin 2) → Fin 2 → ℂ) := Measure.pi fun _ ↦ μ
  let σ : Fin 2 → Equiv.Perm (Fin 2 ⊕ Fin 2) := ![1, Equiv.swap (Sum.inl 0) (Sum.inr 0)]
  let e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  let h : Fin 2 → EuclideanSpace ℂ (Fin 2) := ![e0, e1]
  let v : Fin 2 → EuclideanSpace ℂ (Fin 2) := ![e0, (1 + Complex.I) • e0 + e1]
  let noise : (Option (Fin 2) → Fin 2 → ℂ) → Fin 2 → ℂ := fun ω ↦ ω none
  let f : Fin 2 → (Option (Fin 2) → Fin 2 → ℂ) → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) :=
    fun m ω ↦ symbolUnmap (σ m) (ω (some m))
  have hσ_ne : σ 0 ≠ σ 1 := fun heq ↦ by
    have hval := Equiv.Perm.ext_iff.mp heq (Sum.inl 0); simp [σ] at hval
  have hinner00 : inner ℂ (h 0) (v 0) = 1 := by simp [h, v, e0]
  have hinner01 : inner ℂ (h 0) (v 1) = 1 + Complex.I := by
    simp [h, v, e0, e1, EuclideanSpace.inner_single_left]
  have hphase_ne : Complex.arg (inner ℂ (h 0) (v 1)) - Complex.arg (inner ℂ (h 0) (v 0)) ≠ 0 := by
    rw [hinner01, hinner00, Complex.arg_one, sub_zero]
    exact fun harg ↦ by have him := (Complex.arg_eq_zero_iff.mp harg).2; norm_num at him
  have hgain_pos : 0 < signalGain (h 0) (v 0) := by simp [signalGain_def, hinner00]
  have hτ_pos : 0 < interferencePower h v 1 0 := by
    rw [interferencePower_def]; exact Real.sqrt_pos.mpr (by positivity)
  let emb : Option { m : Fin 2 // m ≠ 0 } → Option (Fin 2) := fun o ↦ o.map Subtype.val
  have hind_coord : iIndepFun (fun o : Option { m : Fin 2 // m ≠ 0 } ↦
      fun ω : Option (Fin 2) → Fin 2 → ℂ ↦ ω (emb o)) P :=
    (iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id).precomp
      (Option.map_injective Subtype.val_injective)
  let mγ : (o : Option { m : Fin 2 // m ≠ 0 }) →
      MeasurableSpace (Option.rec (Fin 2 → ℂ) (fun _ ↦ EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) o) :=
    fun o ↦ Option.rec inferInstance (fun _ ↦ inferInstance) o
  let ψ : (o : Option { m : Fin 2 // m ≠ 0 }) → (Fin 2 → ℂ) →
      Option.rec (Fin 2 → ℂ) (fun _ ↦ EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) o :=
    fun o ↦ Option.rec id (fun m ↦ (symbolEquiv (σ m.1)).symm) o
  have hψ_meas : ∀ o, @Measurable _ _ _ (mγ o) (ψ o) := by
    rintro (_ | m); exacts [measurable_id, (symbolEquiv (σ m.1)).symm.continuous.measurable]
  have hindep : iIndepFun (β := fun o : Option { m : Fin 2 // m ≠ 0 } ↦
        Option.rec (Fin 2 → ℂ) (fun _ ↦ EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) o)
      (m := fun o ↦ Option.rec inferInstance (fun _ ↦ inferInstance) o)
      (fun o ↦ Option.rec noise (fun m ↦ f m.1) o) P := by
    refine (hind_coord.comp
      (γ := fun o ↦ Option.rec (Fin 2 → ℂ) (fun _ ↦ EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) o)
      (mγ := mγ) ψ hψ_meas).congr fun o ↦ Filter.Eventually.of_forall fun ω ↦ ?_
    cases o <;> simp [ψ, emb, noise, f]
  have h_noise : HasLaw noise (properComplexGaussianMeasure 0 ((2 : ℂ) • 1)) P :=
    (measurePreserving_eval (fun _ : Option (Fin 2) ↦ μ) none).hasLaw
  have h_cross : ∀ m, m ≠ (0 : Fin 2) → HasLaw (fun ω ↦ symbolUnmap (σ 0) (symbolMap (σ m) (f m ω)))
      (multivariateGaussian 0 1) P := fun m _ ↦
    (hasLaw_symbolUnmap_cexp_properComplexGaussian (σ 0) 0
      (measurePreserving_eval (fun _ : Option (Fin 2) ↦ μ) (some m)).hasLaw).congr
      (Filter.Eventually.of_forall fun ω ↦ by simp [f])
  exact ⟨_, inferInstance, P, inferInstance, σ, h, v, noise, f, hσ_ne, hphase_ne, hgain_pos, hτ_pos,
    (received_latent_feature_lemma (P := P) σ h v 1 noise 0 f hτ_pos hindep h_cross h_noise).1⟩

end Papers.arxiv_2507_20477
