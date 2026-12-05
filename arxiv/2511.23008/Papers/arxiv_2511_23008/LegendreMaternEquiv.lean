module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessia Caponera, Vinicius Ferreira, Emilio
   Porcu, "Functional Gaussian Fields on Hyperspheres with their Equivalent Gaussian Measures",
   arXiv:2511.23008, https://arxiv.org/abs/2511.23008. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.HaarSubspace
public import PaperLib.Probability.Distributions.HilbertGaussian
public import PaperLib.Topology.LocallyCompactGroupLie.HilbertSchmidt
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Papers.arxiv_2511_23008.FeldmanHajekSphere
public import Papers.arxiv_2511_23008.LegendreMatern
public import Papers.arxiv_2511_23008.SphericalField
public import Papers.arxiv_2511_23008.SphericalIsotropic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Analysis.ProductAnova.UnitIntervalBases
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Gaussian Measure Equivalence for Legendre–Matérn Spherical Fields (Proposition 3.5)

Constructs the orthonormal real trigonometric Fourier basis `realFourierBasis` of periodic
$L^2([0, 1])$ on `AddCircle (1 : ℝ)` and proves the Gaussian measure equivalence (`MeasureEquiv`)
conclusions of Proposition 3.5 of Caponera, Ferreira, and Porcu, *Functional Gaussian Fields on
Hyperspheres with their Equivalent Gaussian Measures*, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2511.23008».realFourierBasis`: orthonormal trigonometric basis $\{1\} \cup
  \{\sqrt{2}\cos(2\pi k t), \sqrt{2}\sin(2\pi k t)\}_{k \ge 1}$ of periodic $L^2(\mathbb{T}) =
  L^2([0, 1])$ on `Lp ℝ 2 (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩)`.
* `Papers.«arxiv-2511.23008».separableSpace_of_hilbertBasisInt` and
  `Papers.«arxiv-2511.23008».secondCountableTopology_periodicL2`: separability and
  second-countability of $\mathbb{Z}$-indexed Hilbert spaces and periodic $L^2([0, 1])$.
* `Papers.«arxiv-2511.23008».measureEquiv_legendreMatern_iff`,
  `Papers.«arxiv-2511.23008».measureEquiv_hilbertGaussian_legendreMatern_iff`,
  `Papers.«arxiv-2511.23008».measureEquiv_hilbertGaussian_legendreMatern_periodicL2_iff`,
  `Papers.«arxiv-2511.23008».measureEquiv_hilbertGaussian_legendreMatern_l2Int_iff`, and
  `Papers.«arxiv-2511.23008».measureEquiv_map_fieldPathLp_legendreMatern_iff`: Proposition 3.5,
  showing that centered Gaussian laws on $L^2(\mathbb{S}^2; \mathcal{H})$ with Legendre–Matérn
  covariances ($\alpha^{(j)}, \sigma^{(j)} > 0$, $\nu^{(j)} > 1/2$) are equivalent iff
  $\sigma^{(1)} = \sigma^{(2)}$ and $\nu^{(1)} = \nu^{(2)}$.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set InnerProductSpace ContinuousLinearMap
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2511_23008

/-! ### Section 1: Real Fourier orthonormal basis of periodic $L^2(\mathbb{T})$ -/

section RealFourierBasis

local instance instFactOnePos : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

private abbrev circleOneHaar : Measure (AddCircle (1 : ℝ)) :=
  @AddCircle.haarAddCircle 1 instFactOnePos

private def realFourierVec (k : ℤ) : C(AddCircle (1 : ℝ), ℝ) :=
  if 0 < k then √2 • AddCircle.realFourierCos 1 k.natAbs
  else if k < 0 then √2 • AddCircle.realFourierSin 1 k.natAbs
  else 1

private lemma realFourierVec_zero : realFourierVec 0 = 1 := by
  simp [realFourierVec]

private lemma realFourierVec_succ (n : ℕ) :
    realFourierVec ((n + 1 : ℕ) : ℤ) = √2 • AddCircle.realFourierCos 1 (n + 1) := by
  have hk : (0 : ℤ) < ((n + 1 : ℕ) : ℤ) := by omega
  simp only [realFourierVec, hk, ↓reduceIte, Int.natAbs_natCast]

private lemma realFourierVec_negSucc (n : ℕ) :
    realFourierVec (Int.negSucc n) = √2 • AddCircle.realFourierSin 1 (n + 1) := by
  have h1 : ¬ (0 : ℤ) < Int.negSucc n := by
    simp only [Int.negSucc_eq]; omega
  have h2 : Int.negSucc n < 0 := by
    simp only [Int.negSucc_eq]; omega
  simp [realFourierVec, h1, h2]

private def liftRealCToL2C (f : C(AddCircle (1 : ℝ), ℝ)) : Lp ℂ 2 circleOneHaar :=
  ContinuousMap.toLp 2 circleOneHaar ℂ
    ⟨fun x ↦ (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩

private lemma liftRealCToL2C_zero :
    liftRealCToL2C (realFourierVec 0) = @_root_.fourierBasis 1 ⟨zero_lt_one⟩ 0 := by
  rw [AddCircle.fourierBasis_eq_toLp 1 0]
  refine congrArg (ContinuousMap.toLp 2 circleOneHaar ℂ) (ContinuousMap.ext fun x ↦ ?_)
  simp [realFourierVec_zero]

private lemma liftRealCToL2C_succ (n : ℕ) :
    liftRealCToL2C (realFourierVec ((n + 1 : ℕ) : ℤ)) =
      ((√2 / 2 : ℝ) : ℂ) •
        (@_root_.fourierBasis 1 ⟨zero_lt_one⟩ ((n + 1 : ℕ) : ℤ) +
          @_root_.fourierBasis 1 ⟨zero_lt_one⟩ (-((n + 1 : ℕ) : ℤ))) := by
  have h1 := AddCircle.fourierBasis_eq_toLp 1 ((n + 1 : ℕ) : ℤ)
  have h2 := AddCircle.fourierBasis_eq_toLp 1 (-((n + 1 : ℕ) : ℤ))
  rw [h1, h2, ← map_add, ← map_smul]
  refine congrArg (ContinuousMap.toLp 2 circleOneHaar ℂ) (ContinuousMap.ext fun x ↦ ?_)
  simp only [ContinuousMap.coe_mk, ContinuousMap.coe_smul, ContinuousMap.coe_add, Pi.smul_apply,
    Pi.add_apply, smul_eq_mul, realFourierVec_succ, AddCircle.realFourierCos_apply]
  have hfn := @fourier_neg 1 ((n + 1 : ℕ) : ℤ) x
  have hadd := Complex.add_conj (@fourier 1 ((n + 1 : ℕ) : ℤ) x)
  simp only [hfn, hadd, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
  ring

private lemma liftRealCToL2C_negSucc (n : ℕ) :
    liftRealCToL2C (realFourierVec (Int.negSucc n)) =
      (-(((√2 / 2 : ℝ) : ℂ) * Complex.I)) •
        (@_root_.fourierBasis 1 ⟨zero_lt_one⟩ ((n + 1 : ℕ) : ℤ) -
          @_root_.fourierBasis 1 ⟨zero_lt_one⟩ (-((n + 1 : ℕ) : ℤ))) := by
  have h1 := AddCircle.fourierBasis_eq_toLp 1 ((n + 1 : ℕ) : ℤ)
  have h2 := AddCircle.fourierBasis_eq_toLp 1 (-((n + 1 : ℕ) : ℤ))
  rw [h1, h2, ← map_sub, ← map_smul]
  refine congrArg (ContinuousMap.toLp 2 circleOneHaar ℂ) (ContinuousMap.ext fun x ↦ ?_)
  simp only [ContinuousMap.coe_mk, ContinuousMap.coe_smul, ContinuousMap.coe_sub, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul, realFourierVec_negSucc, AddCircle.realFourierSin_apply]
  have hfn := @fourier_neg 1 ((n + 1 : ℕ) : ℤ) x
  have hsub := Complex.sub_conj (@fourier 1 ((n + 1 : ℕ) : ℤ) x)
  simp only [hfn, hsub, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
  have him (a : ℂ) :
      (√2 : ℂ) * a = -(((√2 : ℂ) / 2) * Complex.I) * ((2 : ℂ) * a * Complex.I) := by
    calc (√2 : ℂ) * a
      _ = -((√2 : ℂ) * a * (Complex.I * Complex.I)) := by rw [Complex.I_mul_I]; ring
      _ = -(((√2 : ℂ) / 2) * Complex.I) * ((2 : ℂ) * a * Complex.I) := by ring
  exact him _

private lemma inner_toLp_real_eq_re_lift (f g : C(AddCircle (1 : ℝ), ℝ)) :
    ⟪ContinuousMap.toLp 2 circleOneHaar ℝ f, ContinuousMap.toLp 2 circleOneHaar ℝ g⟫_ℝ =
      (⟪liftRealCToL2C f, liftRealCToL2C g⟫_ℂ).re := by
  have hint_r :
      ⟪ContinuousMap.toLp 2 circleOneHaar ℝ f, ContinuousMap.toLp 2 circleOneHaar ℝ g⟫_ℝ =
        ∫ t : AddCircle 1, f t * g t ∂circleOneHaar := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) circleOneHaar f,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) circleOneHaar g] with t hf hg
    change ⟪(ContinuousMap.toLp 2 circleOneHaar ℝ f) t,
      (ContinuousMap.toLp 2 circleOneHaar ℝ g) t⟫_ℝ = f t * g t
    rw [hf, hg, RCLike.inner_apply, conj_trivial, mul_comm]
  have hint_c :
      ⟪liftRealCToL2C f, liftRealCToL2C g⟫_ℂ =
        ∫ t : AddCircle 1, ((f t * g t : ℝ) : ℂ) ∂circleOneHaar := by
    let fC : C(AddCircle (1 : ℝ), ℂ) :=
      ⟨fun x ↦ (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
    let gC : C(AddCircle (1 : ℝ), ℂ) :=
      ⟨fun x ↦ (g x : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) circleOneHaar fC,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) circleOneHaar gC] with t hf hg
    change ⟪ContinuousMap.toLp 2 circleOneHaar ℂ fC t,
      ContinuousMap.toLp 2 circleOneHaar ℂ gC t⟫_ℂ = ((f t * g t : ℝ) : ℂ)
    rw [hf, hg, RCLike.inner_apply]
    change (g t : ℂ) * starRingEnd ℂ (f t : ℂ) = ((f t * g t : ℝ) : ℂ)
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, mul_comm]
  rw [hint_r, hint_c, integral_complex_ofReal, Complex.ofReal_re]

private lemma inner_liftRealCToL2C_ofRealCLM (f : C(AddCircle (1 : ℝ), ℝ))
    (g : Lp ℝ 2 circleOneHaar) :
    ⟪liftRealCToL2C f, Complex.ofRealCLM.compLp g⟫_ℂ =
      ((⟪ContinuousMap.toLp 2 circleOneHaar ℝ f, g⟫_ℝ : ℝ) : ℂ) := by
  have hint_r : ⟪ContinuousMap.toLp 2 circleOneHaar ℝ f, g⟫_ℝ =
      ∫ t : AddCircle 1, f t * g t ∂circleOneHaar := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) circleOneHaar f] with t hf
    change ⟪(ContinuousMap.toLp 2 circleOneHaar ℝ f) t, g t⟫_ℝ = f t * g t
    rw [hf, RCLike.inner_apply, conj_trivial, mul_comm]
  have hint_c : ⟪liftRealCToL2C f, Complex.ofRealCLM.compLp g⟫_ℂ =
      ∫ t : AddCircle 1, ((f t * g t : ℝ) : ℂ) ∂circleOneHaar := by
    let fC : C(AddCircle (1 : ℝ), ℂ) :=
      ⟨fun x ↦ (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) circleOneHaar fC,
      Complex.ofRealCLM.coeFn_compLp g] with t hf hg
    change ⟪ContinuousMap.toLp 2 circleOneHaar ℂ fC t,
      (Complex.ofRealCLM.compLp g) t⟫_ℂ = ((f t * g t : ℝ) : ℂ)
    rw [hf, hg, RCLike.inner_apply]
    change Complex.ofRealCLM (g t) * starRingEnd ℂ (f t : ℂ) = ((f t * g t : ℝ) : ℂ)
    rw [Complex.ofRealCLM_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, mul_comm]
  rw [hint_c, integral_complex_ofReal, hint_r]

private lemma int_cases (z : ℤ) :
    z = 0 ∨ (∃ n : ℕ, z = ((n + 1 : ℕ) : ℤ)) ∨ (∃ n : ℕ, z = Int.negSucc n) := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => exact Or.inl rfl
    | succ m => exact Or.inr (Or.inl ⟨m, rfl⟩)
  | negSucc m => exact Or.inr (Or.inr ⟨m, rfl⟩)

private lemma orthonormal_realFourierVec :
    Orthonormal ℝ (fun k : ℤ ↦ ContinuousMap.toLp 2 circleOneHaar ℝ (realFourierVec k)) := by
  let fb := @_root_.fourierBasis 1 ⟨zero_lt_one⟩
  have hfb := fb.orthonormal
  have hfb_ite := orthonormal_iff_ite.mp hfb
  have hhalf_r : √2 / 2 * (√2 / 2 * (1 + 1)) = 1 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hstar_c : star ((√2 / 2 : ℝ) : ℂ) = ((√2 / 2 : ℝ) : ℂ) := by simp
  have hstar_s : star (-(((√2 / 2 : ℝ) : ℂ) * Complex.I)) =
      ((√2 / 2 : ℝ) : ℂ) * Complex.I := by simp
  have hf_pp (m n : ℕ) :
      ⟪fb ((m + 1 : ℕ) : ℤ), fb ((n + 1 : ℕ) : ℤ)⟫_ℂ = if m = n then 1 else 0 := by
    rw [hfb_ite]; by_cases h : m = n
    · subst h; simp
    · rw [ite_eq_right (fun heq ↦ h (by omega)), ite_eq_right h]
  have hf_mm (m n : ℕ) :
      ⟪fb (-((m + 1 : ℕ) : ℤ)), fb (-((n + 1 : ℕ) : ℤ))⟫_ℂ = if m = n then 1 else 0 := by
    rw [hfb_ite]; by_cases h : m = n
    · subst h; simp
    · rw [ite_eq_right (fun heq ↦ h (by omega)), ite_eq_right h]
  have hf_pm (m n : ℕ) : ⟪fb ((m + 1 : ℕ) : ℤ), fb (-((n + 1 : ℕ) : ℤ))⟫_ℂ = 0 :=
    hfb.2 (by omega)
  have hf_mp (m n : ℕ) : ⟪fb (-((m + 1 : ℕ) : ℤ)), fb ((n + 1 : ℕ) : ℤ)⟫_ℂ = 0 :=
    hfb.2 (by omega)
  have hf_0p (n : ℕ) : ⟪fb 0, fb ((n + 1 : ℕ) : ℤ)⟫_ℂ = 0 := hfb.2 (by omega)
  have hf_0m (n : ℕ) : ⟪fb 0, fb (-((n + 1 : ℕ) : ℤ))⟫_ℂ = 0 := hfb.2 (by omega)
  have hf_p0 (n : ℕ) : ⟪fb ((n + 1 : ℕ) : ℤ), fb 0⟫_ℂ = 0 := hfb.2 (by omega)
  have hf_m0 (n : ℕ) : ⟪fb (-((n + 1 : ℕ) : ℤ)), fb 0⟫_ℂ = 0 := hfb.2 (by omega)
  rw [orthonormal_iff_ite]; intro j k
  rw [inner_toLp_real_eq_re_lift]
  rcases int_cases j with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    rcases int_cases k with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · simp only [↓reduceIte, liftRealCToL2C_zero]
    change (⟪fb 0, fb 0⟫_ℂ).re = 1; rw [hfb_ite 0 0]; simp
  · rw [ite_eq_right (fun h ↦ by omega), liftRealCToL2C_zero, liftRealCToL2C_succ]
    change (⟪fb 0, ((√2 / 2 : ℝ) : ℂ) •
      (fb ((k + 1 : ℕ) : ℤ) + fb (-((k + 1 : ℕ) : ℤ)))⟫_ℂ).re = 0
    rw [inner_smul_right, inner_add_right, hf_0p, hf_0m, add_zero, mul_zero, Complex.zero_re]
  · rw [ite_eq_right (fun h ↦ by simp only [Int.negSucc_eq] at h; omega),
      liftRealCToL2C_zero, liftRealCToL2C_negSucc]
    change (⟪fb 0, (-(((√2 / 2 : ℝ) : ℂ) * Complex.I)) •
      (fb ((k + 1 : ℕ) : ℤ) - fb (-((k + 1 : ℕ) : ℤ)))⟫_ℂ).re = 0
    rw [inner_smul_right, inner_sub_right, hf_0p, hf_0m, sub_zero, mul_zero, Complex.zero_re]
  · rw [ite_eq_right (fun h ↦ by omega), liftRealCToL2C_succ, liftRealCToL2C_zero]
    change (⟪((√2 / 2 : ℝ) : ℂ) •
      (fb ((j + 1 : ℕ) : ℤ) + fb (-((j + 1 : ℕ) : ℤ))), fb 0⟫_ℂ).re = 0
    rw [inner_smul_left, inner_add_left, hf_p0, hf_m0, add_zero, mul_zero, Complex.zero_re]
  · rw [liftRealCToL2C_succ, liftRealCToL2C_succ]
    change (⟪((√2 / 2 : ℝ) : ℂ) • (fb ((j + 1 : ℕ) : ℤ) + fb (-((j + 1 : ℕ) : ℤ))),
      ((√2 / 2 : ℝ) : ℂ) • (fb ((k + 1 : ℕ) : ℤ) + fb (-((k + 1 : ℕ) : ℤ)))⟫_ℂ).re = _
    rw [inner_smul_left, inner_smul_right, starRingEnd_apply, hstar_c,
      inner_add_left, inner_add_right, inner_add_right,
      hf_pp, hf_pm, hf_mp, hf_mm, add_zero, zero_add]
    by_cases hjk : j = k
    · subst hjk; simp [hhalf_r]
    · simp [hjk]
  · rw [ite_eq_right (fun h ↦ by simp only [Int.negSucc_eq] at h; omega),
      liftRealCToL2C_succ, liftRealCToL2C_negSucc]
    change (⟪((√2 / 2 : ℝ) : ℂ) • (fb ((j + 1 : ℕ) : ℤ) + fb (-((j + 1 : ℕ) : ℤ))),
      (-(((√2 / 2 : ℝ) : ℂ) * Complex.I)) •
        (fb ((k + 1 : ℕ) : ℤ) - fb (-((k + 1 : ℕ) : ℤ)))⟫_ℂ).re = 0
    rw [inner_smul_left, inner_smul_right, starRingEnd_apply, hstar_c,
      inner_add_left, inner_sub_right, inner_sub_right,
      hf_pp, hf_pm, hf_mp, hf_mm, sub_zero, zero_sub, add_neg_cancel,
      mul_zero, mul_zero, Complex.zero_re]
  · rw [ite_eq_right (fun h ↦ by simp only [Int.negSucc_eq] at h; omega),
      liftRealCToL2C_negSucc, liftRealCToL2C_zero]
    change (⟪(-(((√2 / 2 : ℝ) : ℂ) * Complex.I)) •
      (fb ((j + 1 : ℕ) : ℤ) - fb (-((j + 1 : ℕ) : ℤ))), fb 0⟫_ℂ).re = 0
    rw [inner_smul_left, inner_sub_left, hf_p0, hf_m0, sub_zero, mul_zero, Complex.zero_re]
  · rw [ite_eq_right (fun h ↦ by simp only [Int.negSucc_eq] at h; omega),
      liftRealCToL2C_negSucc, liftRealCToL2C_succ]
    change (⟪(-(((√2 / 2 : ℝ) : ℂ) * Complex.I)) •
        (fb ((j + 1 : ℕ) : ℤ) - fb (-((j + 1 : ℕ) : ℤ))),
      ((√2 / 2 : ℝ) : ℂ) • (fb ((k + 1 : ℕ) : ℤ) + fb (-((k + 1 : ℕ) : ℤ)))⟫_ℂ).re = 0
    rw [inner_smul_left, inner_smul_right, starRingEnd_apply, hstar_s,
      inner_sub_left, inner_add_right, inner_add_right,
      hf_pp, hf_pm, hf_mp, hf_mm, add_zero, zero_add, sub_self,
      mul_zero, mul_zero, Complex.zero_re]
  · rw [liftRealCToL2C_negSucc, liftRealCToL2C_negSucc]
    change (⟪(-(((√2 / 2 : ℝ) : ℂ) * Complex.I)) •
        (fb ((j + 1 : ℕ) : ℤ) - fb (-((j + 1 : ℕ) : ℤ))),
      (-(((√2 / 2 : ℝ) : ℂ) * Complex.I)) •
        (fb ((k + 1 : ℕ) : ℤ) - fb (-((k + 1 : ℕ) : ℤ)))⟫_ℂ).re = _
    rw [inner_smul_left, inner_smul_right, starRingEnd_apply, hstar_s,
      inner_sub_left, inner_sub_right, inner_sub_right,
      hf_pp, hf_pm, hf_mp, hf_mm, sub_zero, zero_sub, sub_neg_eq_add]
    by_cases hjk : j = k
    · subst hjk
      have hc : (((√2 / 2 : ℝ) : ℂ) * Complex.I) *
          ((-(((√2 / 2 : ℝ) : ℂ) * Complex.I)) * (1 + 1)) =
          ((√2 / 2 * (√2 / 2 * (1 + 1)) : ℝ) : ℂ) := by
        push_cast
        let c : ℂ := ((√2 : ℂ) / 2) * ((√2 : ℂ) / 2 * (1 + 1))
        calc (((√2 : ℂ) / 2 * Complex.I) * (-((√2 : ℂ) / 2 * Complex.I) * (1 + 1)))
          _ = -c * (Complex.I * Complex.I) := by dsimp only [c]; ring
          _ = c := by rw [Complex.I_mul_I]; ring
      simp only [↓reduceIte, hc, Complex.ofReal_re, hhalf_r]
    · simp [hjk, show Int.negSucc j ≠ Int.negSucc k by omega]

private lemma orthogonal_realFourierVec_eq_bot :
    (Submodule.span ℝ (Set.range fun k : ℤ ↦
      ContinuousMap.toLp 2 circleOneHaar ℝ (realFourierVec k)))ᗮ = ⊥ := by
  let fb := @_root_.fourierBasis 1 ⟨zero_lt_one⟩
  rw [Submodule.eq_bot_iff]; intro g hg
  have horth (k : ℤ) :
      ⟪liftRealCToL2C (realFourierVec k), Complex.ofRealCLM.compLp g⟫_ℂ = 0 := by
    rw [inner_liftRealCToL2C_ofRealCLM,
      (Submodule.mem_orthogonal _ g).mp hg _ (Submodule.subset_span ⟨k, rfl⟩),
      Complex.ofReal_zero]
  have hrepr_zero : fb.repr (Complex.ofRealCLM.compLp g) = 0 := by
    ext m
    simp only [lp.coeFn_zero, Pi.zero_apply, fb.repr_apply_apply]
    rcases int_cases m with rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩
    · simpa [fb, liftRealCToL2C_zero] using horth 0
    · have h1 := horth ((n + 1 : ℕ) : ℤ)
      have h2 := horth (Int.negSucc n)
      rw [liftRealCToL2C_succ, inner_smul_left, inner_add_left] at h1
      rw [liftRealCToL2C_negSucc, inner_smul_left, inner_sub_left] at h2
      have hc1 : starRingEnd ℂ ((√2 / 2 : ℝ) : ℂ) ≠ 0 := by simp [ne_eq, div_eq_zero_iff]
      have hc2 : starRingEnd ℂ (-(((√2 / 2 : ℝ) : ℂ) * Complex.I)) ≠ 0 := by
        simp [ne_eq, div_eq_zero_iff, Complex.I_ne_zero]
      have hs1 := (mul_eq_zero.mp h1).resolve_left hc1
      have hs2 := (mul_eq_zero.mp h2).resolve_left hc2
      change ⟪fb ((n + 1 : ℕ) : ℤ), Complex.ofRealCLM.compLp g⟫_ℂ +
        ⟪fb (-((n + 1 : ℕ) : ℤ)), Complex.ofRealCLM.compLp g⟫_ℂ = 0 at hs1
      change ⟪fb ((n + 1 : ℕ) : ℤ), Complex.ofRealCLM.compLp g⟫_ℂ -
        ⟪fb (-((n + 1 : ℕ) : ℤ)), Complex.ofRealCLM.compLp g⟫_ℂ = 0 at hs2
      have htwice : (2 : ℂ) * ⟪fb ((n + 1 : ℕ) : ℤ), Complex.ofRealCLM.compLp g⟫_ℂ = 0 := by
        linear_combination hs1 + hs2
      exact (mul_eq_zero.mp htwice).resolve_left two_ne_zero
    · have h1 := horth ((n + 1 : ℕ) : ℤ)
      have h2 := horth (Int.negSucc n)
      rw [liftRealCToL2C_succ, inner_smul_left, inner_add_left] at h1
      rw [liftRealCToL2C_negSucc, inner_smul_left, inner_sub_left] at h2
      have hc1 : starRingEnd ℂ ((√2 / 2 : ℝ) : ℂ) ≠ 0 := by simp [ne_eq, div_eq_zero_iff]
      have hc2 : starRingEnd ℂ (-(((√2 / 2 : ℝ) : ℂ) * Complex.I)) ≠ 0 := by
        simp [ne_eq, div_eq_zero_iff, Complex.I_ne_zero]
      have hs1 := (mul_eq_zero.mp h1).resolve_left hc1
      have hs2 := (mul_eq_zero.mp h2).resolve_left hc2
      change ⟪fb ((n + 1 : ℕ) : ℤ), Complex.ofRealCLM.compLp g⟫_ℂ +
        ⟪fb (-((n + 1 : ℕ) : ℤ)), Complex.ofRealCLM.compLp g⟫_ℂ = 0 at hs1
      change ⟪fb ((n + 1 : ℕ) : ℤ), Complex.ofRealCLM.compLp g⟫_ℂ -
        ⟪fb (-((n + 1 : ℕ) : ℤ)), Complex.ofRealCLM.compLp g⟫_ℂ = 0 at hs2
      have htwice : (2 : ℂ) * ⟪fb (-((n + 1 : ℕ) : ℤ)), Complex.ofRealCLM.compLp g⟫_ℂ = 0 := by
        linear_combination hs1 - hs2
      have hneg := (mul_eq_zero.mp htwice).resolve_left two_ne_zero
      simpa [Int.negSucc_eq] using hneg
  have hgℂ : Complex.ofRealCLM.compLp g = 0 :=
    fb.repr.injective (hrepr_zero.trans (map_zero _).symm)
  refine Lp.ext_iff.mpr ?_
  filter_upwards [Complex.ofRealCLM.coeFn_compLp g, Lp.coeFn_zero ℝ 2 circleOneHaar,
    Lp.coeFn_zero ℂ 2 circleOneHaar] with t ht h0r h0c
  have h1 : (g t : ℂ) = 0 := by
    rw [← Complex.ofRealCLM_apply, ← ht, hgℂ, h0c, Pi.zero_apply]
  rw [h0r, Pi.zero_apply]; exact Complex.ofReal_eq_zero.mp h1

/-- Orthonormal real trigonometric Fourier basis $\{1\} \cup \{\sqrt{2}\cos(2\pi k t),
\sqrt{2}\sin(2\pi k t)\}_{k \ge 1}$ of periodic $L^2(\mathbb{T}) = L^2([0, 1])$ on
`AddCircle (1 : ℝ)` with normalized Haar measure. -/
def realFourierBasis :
    HilbertBasis ℤ ℝ (Lp ℝ 2 (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩)) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_realFourierVec orthogonal_realFourierVec_eq_bot

/-- Evaluation of `realFourierBasis` at index $0$ (constant mode $1$). -/
theorem realFourierBasis_zero :
    realFourierBasis 0 =
      ContinuousMap.toLp 2 (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) ℝ 1 := by
  change (HilbertBasis.mkOfOrthogonalEqBot orthonormal_realFourierVec
    orthogonal_realFourierVec_eq_bot) 0 = _
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot, realFourierVec_zero]

/-- Evaluation of `realFourierBasis` at positive cosine index $n + 1$. -/
theorem realFourierBasis_succ (n : ℕ) :
    realFourierBasis ((n + 1 : ℕ) : ℤ) =
      ContinuousMap.toLp 2 (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) ℝ
        (√2 • AddCircle.realFourierCos 1 (n + 1)) := by
  change (HilbertBasis.mkOfOrthogonalEqBot orthonormal_realFourierVec
    orthogonal_realFourierVec_eq_bot) ((n + 1 : ℕ) : ℤ) = _
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot, realFourierVec_succ]

/-- Evaluation of `realFourierBasis` at negative sine index `Int.negSucc n` ($-(n+1)$). -/
theorem realFourierBasis_negSucc (n : ℕ) :
    realFourierBasis (Int.negSucc n) =
      ContinuousMap.toLp 2 (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) ℝ
        (√2 • AddCircle.realFourierSin 1 (n + 1)) := by
  change (HilbertBasis.mkOfOrthogonalEqBot orthonormal_realFourierVec
    orthogonal_realFourierVec_eq_bot) (Int.negSucc n) = _
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot, realFourierVec_negSucc]

end RealFourierBasis

/-! ### Section 2: Proposition 3.5 — Gaussian measure equivalence for Legendre–Matérn fields -/

section Proposition35MeasureEquiv

local notation "𝕊" d:arg => Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1
local notation "σₛ" d:arg =>
  TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))

/-- Any real Hilbert space equipped with a $\mathbb{Z}$-indexed Hilbert basis is separable. -/
theorem separableSpace_of_hilbertBasisInt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e : HilbertBasis ℤ ℝ H) : TopologicalSpace.SeparableSpace H := by
  have : TopologicalSpace.SeparableSpace (lp (fun _ : ℤ ↦ ℝ) 2) := lp.separableSpace (by norm_num)
  exact e.repr.symm.toHomeomorph.isQuotientMap.separableSpace

/-- Second-countability of periodic $L^2(\mathbb{T}) = L^2([0, 1])$ on `AddCircle (1 : ℝ)`. -/
theorem secondCountableTopology_periodicL2 :
    SecondCountableTopology (Lp ℝ 2 (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩)) :=
  have : TopologicalSpace.SeparableSpace (Lp ℝ 2 (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩)) :=
    separableSpace_of_hilbertBasisInt realFourierBasis
  UniformSpace.secondCountable_of_separable _

/-- **Proposition 3.5 (Gaussian measure equivalence on $L^2(\mathbb{S}^2; \mathcal{H})$)**:
for any Hilbert space $\mathcal{H}$ with orthonormal basis `e : HilbertBasis ℤ ℝ H`, centered
Gaussian measures $P_1, P_2$ on $L^2(\mathbb{S}^2; \mathcal{H})$ with Legendre–Matérn
covariance operators ($\alpha^{(j)}, \sigma^{(j)} > 0$, $\nu^{(j)} > 1/2$) are equivalent
(`MeasureEquiv`) if and only if $\sigma^{(1)} = \sigma^{(2)}$ and $\nu^{(1)} = \nu^{(2)}$. -/
theorem measureEquiv_legendreMatern_iff
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : HilbertBasis ℤ ℝ H)
    [MeasurableSpace (Lp H 2 (σₛ 2))] [BorelSpace (Lp H 2 (σₛ 2))]
    {α₁ ν₁ σ₁ α₂ ν₂ σ₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hν₁ : 1 / 2 < ν₁)
    (hν₂ : 1 / 2 < ν₂) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    {P₁ P₂ : Measure (Lp H 2 (σₛ 2))} [IsGaussian P₁] [IsGaussian P₂]
    (hmean₁ : P₁[id] = 0) (hmean₂ : P₂[id] = 0)
    (hcov₁ : centeredCovarianceOperator P₁ =
      schoenbergCovOp 2 (fourierDiagSchoenbergOp e (legendreMaternGamma α₁ ν₁ σ₁)))
    (hcov₂ : centeredCovarianceOperator P₂ =
      schoenbergCovOp 2 (fourierDiagSchoenbergOp e (legendreMaternGamma α₂ ν₂ σ₂))) :
    MeasureEquiv P₁ P₂ ↔ σ₁ = σ₂ ∧ ν₁ = ν₂ := by
  have : TopologicalSpace.SeparableSpace H := separableSpace_of_hilbertBasisInt e
  have hb₁ := isStrictlyPositiveSchoenbergOperatorSeq_legendreMatern e hα₁ hν₁ hσ₁
  have hb₂ := isStrictlyPositiveSchoenbergOperatorSeq_legendreMatern e hα₂ hν₂ hσ₂
  rw [measureEquiv_iff_summable_hilbertSchmidtNorm_sq (by decide : 1 ≤ 2) hb₁ hb₂
    hmean₁ hmean₂ hcov₁ hcov₂]
  exact legendreMatern_hilbertSchmidt_equiv_iff e hα₁ hα₂ hν₁ hν₂ hσ₁ hσ₂

/-- **Proposition 3.5 (`hilbertGaussian` instantiation)** on $L^2(\mathbb{S}^2; \mathcal{H})$ for
any Hilbert space $\mathcal{H}$ equipped with `e : HilbertBasis ℤ ℝ H`. -/
theorem measureEquiv_hilbertGaussian_legendreMatern_iff
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : HilbertBasis ℤ ℝ H)
    [MeasurableSpace (Lp H 2 (σₛ 2))] [BorelSpace (Lp H 2 (σₛ 2))]
    {α₁ ν₁ σ₁ α₂ ν₂ σ₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hν₁ : 1 / 2 < ν₁)
    (hν₂ : 1 / 2 < ν₂) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    MeasureEquiv
      (@hilbertGaussian (Lp H 2 (σₛ 2)) _ _ _
        (@secondCountableTopology_lp_sphere H _ _ _ (separableSpace_of_hilbertBasisInt e) 2) _ _
        (0 : Lp H 2 (σₛ 2))
        (schoenbergCovOp 2 (fourierDiagSchoenbergOp e (legendreMaternGamma α₁ ν₁ σ₁))))
      (@hilbertGaussian (Lp H 2 (σₛ 2)) _ _ _
        (@secondCountableTopology_lp_sphere H _ _ _ (separableSpace_of_hilbertBasisInt e) 2) _ _
        (0 : Lp H 2 (σₛ 2))
        (schoenbergCovOp 2 (fourierDiagSchoenbergOp e (legendreMaternGamma α₂ ν₂ σ₂)))) ↔
      σ₁ = σ₂ ∧ ν₁ = ν₂ := by
  have : TopologicalSpace.SeparableSpace H := separableSpace_of_hilbertBasisInt e
  have : SecondCountableTopology (Lp H 2 (σₛ 2)) := secondCountableTopology_lp_sphere 2
  have hb₁ := isStrictlyPositiveSchoenbergOperatorSeq_legendreMatern e hα₁ hν₁ hσ₁
  have hb₂ := isStrictlyPositiveSchoenbergOperatorSeq_legendreMatern e hα₂ hν₂ hσ₂
  let B₁ := schoenbergCovOp 2 (fourierDiagSchoenbergOp e (legendreMaternGamma α₁ ν₁ σ₁))
  let B₂ := schoenbergCovOp 2 (fourierDiagSchoenbergOp e (legendreMaternGamma α₂ ν₂ σ₂))
  exact measureEquiv_legendreMatern_iff e hα₁ hα₂ hν₁ hν₂ hσ₁ hσ₂
    (integral_id_hilbertGaussian 0 B₁) (integral_id_hilbertGaussian 0 B₂)
    (centeredCovarianceOperator_hilbertGaussian 0
      (isPositive_schoenbergCovOp 2 hb₁.isPositive
        (summable_schoenbergCovOp_term (by decide : 1 ≤ 2) hb₁.toIsSchoenbergOperatorSeq))
      (schoenbergCovOp_mem_traceClass (by decide : 1 ≤ 2) hb₁.toIsSchoenbergOperatorSeq))
    (centeredCovarianceOperator_hilbertGaussian 0
      (isPositive_schoenbergCovOp 2 hb₂.isPositive
        (summable_schoenbergCovOp_term (by decide : 1 ≤ 2) hb₂.toIsSchoenbergOperatorSeq))
      (schoenbergCovOp_mem_traceClass (by decide : 1 ≤ 2) hb₂.toIsSchoenbergOperatorSeq))

/-- **Proposition 3.5 (`L²([0, 1])` instantiation)** via `realFourierBasis` on
`Lp ℝ 2 (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩)`. -/
theorem measureEquiv_hilbertGaussian_legendreMatern_periodicL2_iff
    {α₁ ν₁ σ₁ α₂ ν₂ σ₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hν₁ : 1 / 2 < ν₁)
    (hν₂ : 1 / 2 < ν₂) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    let _ : MeasurableSpace (Lp (Lp ℝ 2 (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩)) 2 (σₛ 2)) :=
      borel _
    let _ : BorelSpace (Lp (Lp ℝ 2 (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩)) 2 (σₛ 2)) := ⟨rfl⟩
    MeasureEquiv
      (@hilbertGaussian (Lp (Lp ℝ 2 (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩)) 2 (σₛ 2)) _ _ _
        (@secondCountableTopology_lp_sphere _ _ _ _
          (separableSpace_of_hilbertBasisInt realFourierBasis) 2)
        _ _ 0
        (schoenbergCovOp 2
          (fourierDiagSchoenbergOp realFourierBasis (legendreMaternGamma α₁ ν₁ σ₁))))
      (@hilbertGaussian (Lp (Lp ℝ 2 (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩)) 2 (σₛ 2)) _ _ _
        (@secondCountableTopology_lp_sphere _ _ _ _
          (separableSpace_of_hilbertBasisInt realFourierBasis) 2)
        _ _ 0
        (schoenbergCovOp 2
          (fourierDiagSchoenbergOp realFourierBasis (legendreMaternGamma α₂ ν₂ σ₂)))) ↔
      σ₁ = σ₂ ∧ ν₁ = ν₂ := by
  let _ : MeasurableSpace (Lp (Lp ℝ 2 (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩)) 2 (σₛ 2)) :=
    borel _
  let _ : BorelSpace (Lp (Lp ℝ 2 (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩)) 2 (σₛ 2)) := ⟨rfl⟩
  exact measureEquiv_hilbertGaussian_legendreMatern_iff realFourierBasis hα₁ hα₂ hν₁ hν₂ hσ₁ hσ₂

/-- **Proposition 3.5 ($\ell^2(\mathbb{Z}, \mathbb{R})$ instantiation)** via `intL2Basis`. -/
theorem measureEquiv_hilbertGaussian_legendreMatern_l2Int_iff
    {α₁ ν₁ σ₁ α₂ ν₂ σ₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hν₁ : 1 / 2 < ν₁)
    (hν₂ : 1 / 2 < ν₂) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    let _ : MeasurableSpace (Lp (lp (fun _ : ℤ ↦ ℝ) 2) 2 (σₛ 2)) := borel _
    let _ : BorelSpace (Lp (lp (fun _ : ℤ ↦ ℝ) 2) 2 (σₛ 2)) := ⟨rfl⟩
    MeasureEquiv
      (@hilbertGaussian (Lp (lp (fun _ : ℤ ↦ ℝ) 2) 2 (σₛ 2)) _ _ _
        (@secondCountableTopology_lp_sphere _ _ _ _
          (separableSpace_of_hilbertBasisInt intL2Basis) 2)
        _ _ 0
        (schoenbergCovOp 2
          (fourierDiagSchoenbergOp intL2Basis (legendreMaternGamma α₁ ν₁ σ₁))))
      (@hilbertGaussian (Lp (lp (fun _ : ℤ ↦ ℝ) 2) 2 (σₛ 2)) _ _ _
        (@secondCountableTopology_lp_sphere _ _ _ _
          (separableSpace_of_hilbertBasisInt intL2Basis) 2)
        _ _ 0
        (schoenbergCovOp 2
          (fourierDiagSchoenbergOp intL2Basis (legendreMaternGamma α₂ ν₂ σ₂)))) ↔
      σ₁ = σ₂ ∧ ν₁ = ν₂ := by
  let _ : MeasurableSpace (Lp (lp (fun _ : ℤ ↦ ℝ) 2) 2 (σₛ 2)) := borel _
  let _ : BorelSpace (Lp (lp (fun _ : ℤ ↦ ℝ) 2) 2 (σₛ 2)) := ⟨rfl⟩
  exact measureEquiv_hilbertGaussian_legendreMatern_iff intL2Basis hα₁ hα₂ hν₁ hν₂ hσ₁ hσ₂

/-- **Proposition 3.5 (Isotropic field path-law equivalence)**: for two isotropic Gaussian
random fields $Z^{(1)}, Z^{(2)}$ on $\mathbb{S}^2$ valued in $\mathcal{H}$ with
`e : HilbertBasis ℤ ℝ H` whose isotropic Schoenberg operators are `fourierDiagSchoenbergOp e`
with Legendre–Matérn spectral weights ($\alpha^{(j)}, \sigma^{(j)} > 0$, $\nu^{(j)} > 1/2$), their
$L^2(\mathbb{S}^2; \mathcal{H})$ path laws are equivalent (`MeasureEquiv`) iff
$\sigma^{(1)} = \sigma^{(2)}$ and $\nu^{(1)} = \nu^{(2)}$. -/
theorem measureEquiv_map_fieldPathLp_legendreMatern_iff
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (e : HilbertBasis ℤ ℝ H)
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    [MeasurableSpace (Lp H 2 (σₛ 2))] [BorelSpace (Lp H 2 (σₛ 2))]
    {α₁ ν₁ σ₁ α₂ ν₂ σ₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hν₁ : 1 / 2 < ν₁)
    (hν₂ : 1 / 2 < ν₂) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    {Z₁ : Ω₁ → 𝕊 2 → H} {Z₂ : Ω₂ → 𝕊 2 → H}
    (hZ₁ : IsIsotropicSphericalField P₁ 2 Z₁) (hZ₂ : IsIsotropicSphericalField P₂ 2 Z₂)
    [IsGaussian (P₁.map (fieldPathLp 2 Z₁))] [IsGaussian (P₂.map (fieldPathLp 2 Z₂))]
    (hiso₁ : isotropicSchoenbergOp P₁ (by decide : 1 ≤ 2) Z₁ =
      fourierDiagSchoenbergOp e (legendreMaternGamma α₁ ν₁ σ₁))
    (hiso₂ : isotropicSchoenbergOp P₂ (by decide : 1 ≤ 2) Z₂ =
      fourierDiagSchoenbergOp e (legendreMaternGamma α₂ ν₂ σ₂)) :
    MeasureEquiv (P₁.map (fieldPathLp 2 Z₁)) (P₂.map (fieldPathLp 2 Z₂)) ↔
      σ₁ = σ₂ ∧ ν₁ = ν₂ := by
  have hb₁ := isStrictlyPositiveSchoenbergOperatorSeq_legendreMatern e hα₁ hν₁ hσ₁
  have hb₂ := isStrictlyPositiveSchoenbergOperatorSeq_legendreMatern e hα₂ hν₂ hσ₂
  have hker₁ :
      ∀ l : ℕ, LinearMap.ker (isotropicSchoenbergOp P₁ (by decide : 1 ≤ 2) Z₁ l).toLinearMap = ⊥ :=
    fun l ↦ by rw [hiso₁]; exact hb₁.ker_eq_bot l
  have hker₂ :
      ∀ l : ℕ, LinearMap.ker (isotropicSchoenbergOp P₂ (by decide : 1 ≤ 2) Z₂ l).toLinearMap = ⊥ :=
    fun l ↦ by rw [hiso₂]; exact hb₂.ker_eq_bot l
  rw [measureEquiv_map_fieldPathLp_iff_summable_hilbertSchmidtNorm_sq (by decide : 1 ≤ 2)
    hZ₁ hZ₂ hker₁ hker₂]
  rw [hiso₁, hiso₂]
  exact legendreMatern_hilbertSchmidt_equiv_iff e hα₁ hα₂ hν₁ hν₂ hσ₁ hσ₂

end Proposition35MeasureEquiv

end Papers.arxiv_2511_23008
