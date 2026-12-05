module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mario P. Maletzki,
"Embedding $H^\infty(\mathbb{D})$ into $L^\infty(\mathbb{T})$: a proof without non-tangential
limits", arXiv:2511.16489 (v1), https://arxiv.org/abs/2511.16489.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.SeveralComplexVariables.HolomorphicAlgebra
public import Papers.arxiv_2511_16489.HarmonicIsomorphism

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Polydisk Extensions on $\mathbb{D}^n$ for $H^\infty(\mathbb{D}^n)$ and
$h^\infty_{\mathbb{C}}(\mathbb{D}^n)$

This module formalizes the polydisk remark at lines 285--287 of Mario P. Maletzki,
*"Embedding $H^\infty(\mathbb{D})$ into $L^\infty(\mathbb{T})$: a proof without non-tangential
limits"* (`arXiv:2511.16489v1`), adapting the full theory to arbitrary finite dimension
$n : \mathbb{N}$ on the unit polydisk $\mathbb{D}^n = B(0, 1) \subseteq \mathbb{C}^n$ and
distinguished boundary $\mathbb{T}^n = (\partial\mathbb{D})^n$.
-/

public section

noncomputable section

open BoundedContinuousFunction Complex Filter InnerProductSpace MeasureTheory Metric Set
  TauCeti.Probability
open scoped ComplexConjugate ENNReal Topology

namespace Papers.arxiv_2511_16489

local instance instFactOneLeTopPolydisk : Fact ((1 : ℝ≥0∞) ≤ ∞) := ⟨le_top⟩

local instance instFactOneNeTopPolydisk : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩

/-! ### 1. Product Torus Measure on $\mathbb{T}^n$ -/

/-- The normalized product Haar probability measure on the $n$-torus $\mathbb{T}^n$. -/
def torusCircleMeasure (n : ℕ) : Measure (Fin n → Circle) :=
  Measure.pi fun _ : Fin n ↦ uniformSphereMeasure ℂ

/-- Explicit definition of `torusCircleMeasure`. -/
theorem torusCircleMeasure_def (n : ℕ) :
    torusCircleMeasure n = Measure.pi fun _ : Fin n ↦ uniformSphereMeasure ℂ := by
  rw [torusCircleMeasure]; rfl

/-- Probability-measure instance for `torusCircleMeasure n`. -/
instance instIsProbabilityMeasureTorusCircleMeasure (n : ℕ) :
    IsProbabilityMeasure (torusCircleMeasure n) := by
  rw [torusCircleMeasure_def]
  exact Measure.pi.instIsProbabilityMeasure _

private lemma weaklyRegular_torusCircleMeasure (n : ℕ) :
    (torusCircleMeasure n).WeaklyRegular :=
  Measure.WeaklyRegular.of_pseudoMetrizableSpace_of_isFiniteMeasure (torusCircleMeasure n)

/-- Separability of $L^1(\mathbb{T}^n)$ with respect to `torusCircleMeasure n`. -/
scoped instance instSeparableSpaceLpOneTorusCircleMeasure (n : ℕ) :
    TopologicalSpace.SeparableSpace (Lp ℂ 1 (torusCircleMeasure n)) := by
  have : IsSeparable (torusCircleMeasure n) := isSeparable_of_sigmaFinite (torusCircleMeasure n)
  infer_instance

/-! ### 2. Polydisk Poisson Kernel in $L^1(\mathbb{T}^n)$ -/

private lemma mem_polydisk_iff {n : ℕ} {z : Fin n → ℂ} :
    z ∈ ball (0 : Fin n → ℂ) 1 ↔ ∀ i : Fin n, z i ∈ ball (0 : ℂ) 1 := by
  simp only [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]

private lemma norm_sub_ne_zero_of_polydisk {n : ℕ} (z : ball (0 : Fin n → ℂ) 1)
    (ζ : Fin n → Circle) (i : Fin n) :
    (ζ i : ℂ) - z.1 i ≠ 0 := by
  intro h
  have hz : ‖z.1 i‖ < 1 := mem_ball_zero_iff.mp (mem_polydisk_iff.mp z.2 i)
  have heq : ‖(ζ i : ℂ)‖ = ‖z.1 i‖ := congrArg norm (sub_eq_zero.mp h)
  rw [Circle.norm_coe] at heq
  linarith

private lemma polydiskPoissonKernelCircle_eq_prod_disk {n : ℕ} (z : Fin n → ℂ)
    (ζ : Fin n → Circle) :
    polydiskPoissonKernelCircle n z (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) =
      ∏ i : Fin n, diskPoissonKernelCircle (z i) (ζ i) := by
  have hdef : polydiskPoissonKernelCircle n z (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) =
      ∏ i : Fin n, poissonKernel 0 (z i) ((ζ i : sphere (0 : ℂ) 1) : ℂ) :=
    polydiskPoissonKernelCircle_def n z (fun i ↦ (ζ i : sphere (0 : ℂ) 1))
  rw [hdef]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact (diskPoissonKernelCircle_eq_poissonKernel (z i) (ζ i)).symm

/-- Continuity of `ζ ↦ polydiskPoissonKernelCircle n z ζ` on `Fin n → Circle` for
`z ∈ ball (0 : Fin n → ℂ) 1`. -/
@[fun_prop]
theorem continuous_polydiskPoissonKernelCircle {n : ℕ} {z : Fin n → ℂ}
    (hz : z ∈ ball (0 : Fin n → ℂ) 1) :
    Continuous (fun ζ : Fin n → Circle ↦
      polydiskPoissonKernelCircle n z (fun i ↦ (ζ i : sphere (0 : ℂ) 1))) := by
  have hfun : (fun ζ : Fin n → Circle ↦
        polydiskPoissonKernelCircle n z (fun i ↦ (ζ i : sphere (0 : ℂ) 1))) =
      fun ζ ↦ ∏ i : Fin n, diskPoissonKernelCircle (z i) (ζ i) := by
    ext ζ
    exact polydiskPoissonKernelCircle_eq_prod_disk z ζ
  rw [hfun]
  exact continuous_finsetProd Finset.univ fun i _ ↦
    (continuous_diskPoissonKernelCircle (mem_ball_zero_iff.mp (mem_polydisk_iff.mp hz i))).comp
      (continuous_apply i)

/-- Bundled continuous complex-valued polydisk Poisson kernel
`ζ ↦ (polydiskPoissonKernelCircle n z.1 ζ : ℂ)` on `Fin n → Circle` for
`z ∈ ball (0 : Fin n → ℂ) 1`. -/
def polydiskPoissonKernelContinuousMap (n : ℕ) (z : ball (0 : Fin n → ℂ) 1) :
    C(Fin n → Circle, ℂ) :=
  ⟨fun ζ ↦ (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ),
    continuous_ofReal.comp (continuous_polydiskPoissonKernelCircle z.2)⟩

/-- Explicit definition of `polydiskPoissonKernelContinuousMap`. -/
theorem polydiskPoissonKernelContinuousMap_def (n : ℕ) (z : ball (0 : Fin n → ℂ) 1) :
    polydiskPoissonKernelContinuousMap n z =
      ⟨fun ζ ↦ (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ),
        continuous_ofReal.comp (continuous_polydiskPoissonKernelCircle z.2)⟩ := by
  rw [polydiskPoissonKernelContinuousMap]

@[simp, grind =]
theorem polydiskPoissonKernelContinuousMap_apply (n : ℕ) (z : ball (0 : Fin n → ℂ) 1)
    (ζ : Fin n → Circle) :
    polydiskPoissonKernelContinuousMap n z ζ =
      (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) := by
  rw [polydiskPoissonKernelContinuousMap_def]
  rfl

/-- Continuity of `z ↦ polydiskPoissonKernelContinuousMap n z` into `C(Fin n → Circle, ℂ)`. -/
@[fun_prop]
theorem continuous_polydiskPoissonKernelContinuousMap (n : ℕ) :
    Continuous (polydiskPoissonKernelContinuousMap n) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have hfun : Function.uncurry (fun x y ↦ polydiskPoissonKernelContinuousMap n x y) =
      fun p : ball (0 : Fin n → ℂ) 1 × (Fin n → Circle) ↦
        ((∏ i : Fin n, diskPoissonKernelCircle (p.1.1 i) (p.2 i) : ℝ) : ℂ) := by
    ext p
    rw [Function.uncurry_apply_pair, polydiskPoissonKernelContinuousMap_apply,
      polydiskPoissonKernelCircle_eq_prod_disk]
  rw [hfun]
  refine continuous_ofReal.comp (continuous_finsetProd Finset.univ fun i _ ↦ ?_)
  have hsub : Continuous fun p : ball (0 : Fin n → ℂ) 1 × (Fin n → Circle) ↦
      (p.2 i : ℂ) - p.1.1 i :=
    (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)).sub
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst))
  have hden_ne : ∀ p : ball (0 : Fin n → ℂ) 1 × (Fin n → Circle),
      ‖(p.2 i : ℂ) - p.1.1 i‖ ^ 2 ≠ 0 :=
    fun p ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (norm_sub_ne_zero_of_polydisk p.1 p.2 i))
  have hk : (fun p : ball (0 : Fin n → ℂ) 1 × (Fin n → Circle) ↦
        diskPoissonKernelCircle (p.1.1 i) (p.2 i)) =
      fun p ↦ (1 - ‖p.1.1 i‖ ^ 2) / ‖(p.2 i : ℂ) - p.1.1 i‖ ^ 2 := by
    ext p
    exact diskPoissonKernelCircle_def (p.1.1 i) (p.2 i)
  rw [hk]
  exact (continuous_const.sub (((continuous_apply i).comp
    (continuous_subtype_val.comp continuous_fst)).norm.pow 2)).div (hsub.norm.pow 2) hden_ne

/-- Bundled $L^1(\mathbb{T}^n)$ polydisk Poisson kernel $P_z \in L^1(\mathbb{T}^n)$ for
$z \in \mathbb{D}^n$. -/
def polydiskPoissonKernelL1 (n : ℕ) (z : ball (0 : Fin n → ℂ) 1) :
    Lp ℂ 1 (torusCircleMeasure n) :=
  ContinuousMap.toLp 1 (torusCircleMeasure n) ℂ (polydiskPoissonKernelContinuousMap n z)

/-- Explicit definition of `polydiskPoissonKernelL1`. -/
theorem polydiskPoissonKernelL1_def (n : ℕ) (z : ball (0 : Fin n → ℂ) 1) :
    polydiskPoissonKernelL1 n z =
      ContinuousMap.toLp 1 (torusCircleMeasure n) ℂ (polydiskPoissonKernelContinuousMap n z) := by
  rw [polydiskPoissonKernelL1]

/-- Almost-everywhere evaluation of `polydiskPoissonKernelL1 n z` on `Fin n → Circle`. -/
theorem coeFn_polydiskPoissonKernelL1 (n : ℕ) (z : ball (0 : Fin n → ℂ) 1) :
    ⇑(polydiskPoissonKernelL1 n z) =ᵐ[torusCircleMeasure n]
      fun ζ : Fin n → Circle ↦
        (polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) : ℂ) := by
  rw [polydiskPoissonKernelL1_def]
  exact (ContinuousMap.coeFn_toLp (torusCircleMeasure n)
    (polydiskPoissonKernelContinuousMap n z)).trans
    (Eventually.of_forall fun ζ ↦ polydiskPoissonKernelContinuousMap_apply n z ζ)

/-- Continuity of `z ↦ polydiskPoissonKernelL1 n z` from `ball (0 : Fin n → ℂ) 1` into
`L^1(\mathbb{T}^n)`. -/
@[fun_prop]
theorem continuous_polydiskPoissonKernelL1 (n : ℕ) : Continuous (polydiskPoissonKernelL1 n) := by
  rw [funext (polydiskPoissonKernelL1_def n)]
  exact (ContinuousMap.toLp 1 (torusCircleMeasure n) ℂ).continuous.comp
    (continuous_polydiskPoissonKernelContinuousMap n)

private lemma inv_smul_mem_polydisk {n : ℕ} {z : ball (0 : Fin n → ℂ) 1} {ρ : ℝ}
    (hρ : ‖z.1‖ < ρ) :
    ((ρ⁻¹ : ℝ) : ℂ) • z.1 ∈ ball (0 : Fin n → ℂ) 1 := by
  have hρ_pos : 0 < ρ := (norm_nonneg z.1).trans_lt hρ
  rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr
    hρ_pos.le), inv_mul_lt_one₀ hρ_pos]
  exact hρ

/-- Radial-dilation $L^1(\mathbb{T}^n)$ convergence: for $z \in \mathbb{D}^n$,
$\|P_{\rho^{-1} z} - P_z\|_1 \to 0$ as $\rho \to 1^-$. -/
theorem tendsto_norm_polydiskPoissonKernelL1_div_sub (n : ℕ) (z : ball (0 : Fin n → ℂ) 1) :
    Tendsto
      (fun ρ : ℝ ↦
        if h : ‖z.1‖ < ρ ∧ ρ < 1 then
          ‖polydiskPoissonKernelL1 n ⟨((ρ⁻¹ : ℝ) : ℂ) • z.1, by
              have hρ_pos : 0 < ρ := (norm_nonneg z.1).trans_lt h.1
              rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg
                (inv_nonneg.mpr hρ_pos.le), inv_mul_lt_one₀ hρ_pos]
              exact h.1⟩ -
            polydiskPoissonKernelL1 n z‖
        else 0)
      (𝓝[<] 1) (𝓝 0) := by
  have hz_norm : ‖z.1‖ < 1 := mem_ball_zero_iff.mp z.2
  let m : ℝ → ℝ := fun ρ ↦ max ρ ((‖z.1‖ + 1) / 2)
  have hm_gt : ∀ ρ : ℝ, ‖z.1‖ < m ρ := fun ρ ↦
    lt_of_lt_of_le (by linarith) (le_max_right ρ _)
  let γ : ℝ → ball (0 : Fin n → ℂ) 1 := fun ρ ↦
    ⟨(((m ρ)⁻¹ : ℝ) : ℂ) • z.1, inv_smul_mem_polydisk (hm_gt ρ)⟩
  have hm_ne : ∀ ρ : ℝ, m ρ ≠ 0 := fun ρ ↦
    ((norm_nonneg z.1).trans_lt (hm_gt ρ)).ne'
  have hγ_cont : Continuous γ := by
    refine Continuous.subtype_mk ?_ fun ρ ↦ inv_smul_mem_polydisk (hm_gt ρ)
    exact (continuous_ofReal.comp
      ((continuous_id.max continuous_const).inv₀ hm_ne)).smul continuous_const
  have hγ_one : γ 1 = z := by
    ext i
    simp only [γ, m, max_eq_left (show (‖z.1‖ + 1) / 2 ≤ 1 by linarith), inv_one,
      Complex.ofReal_one, one_smul]
  have hlim : Tendsto (fun ρ : ℝ ↦ ‖polydiskPoissonKernelL1 n (γ ρ) -
      polydiskPoissonKernelL1 n z‖) (𝓝[<] 1) (𝓝 0) := by
    have hc : Continuous (polydiskPoissonKernelL1 n ∘ γ) :=
      (continuous_polydiskPoissonKernelL1 n).comp hγ_cont
    have ht1 : Tendsto (polydiskPoissonKernelL1 n ∘ γ) (𝓝[<] (1 : ℝ))
        (𝓝 (polydiskPoissonKernelL1 n (γ 1))) :=
      (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    rw [hγ_one] at ht1
    exact tendsto_iff_norm_sub_tendsto_zero.mp ht1
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (‖z.1‖ + 1) / 2 < 1 by linarith)] with ρ hρ
  have hρ_cond : ‖z.1‖ < ρ ∧ ρ < 1 := ⟨by linarith [hρ.1], hρ.2⟩
  simp only [hρ_cond, and_self, ↓reduceDIte]
  have hpt : γ ρ = ⟨((ρ⁻¹ : ℝ) : ℂ) • z.1, inv_smul_mem_polydisk hρ_cond.1⟩ := by
    ext i
    simp only [γ, m, max_eq_left hρ.1.le]
  rw [hpt]

/-! ### 3. Polydisk Approximate Identity on $L^1(\mathbb{T}^n)$ -/

/-- Symmetry of the disk Poisson kernel on `Circle`: $P_{r\zeta}(\xi) = P_{r\xi}(\zeta)$ for
real $r$. -/
theorem diskPoissonKernelCircle_real_mul_comm (r : ℝ) (ζ ξ : Circle) :
    diskPoissonKernelCircle ((r : ℂ) * (ζ : ℂ)) ξ =
      diskPoissonKernelCircle ((r : ℂ) * (ξ : ℂ)) ζ := by
  rw [diskPoissonKernelCircle_def, diskPoissonKernelCircle_def]
  have hn1 : ‖(r : ℂ) * (ζ : ℂ)‖ = |r| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Circle.norm_coe, mul_one]
  have hn2 : ‖(r : ℂ) * (ξ : ℂ)‖ = |r| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Circle.norm_coe, mul_one]
  have hden : ‖(ξ : ℂ) - (r : ℂ) * (ζ : ℂ)‖ = ‖(ζ : ℂ) - (r : ℂ) * (ξ : ℂ)‖ := by
    have hfac1 : (ξ : ℂ) - (r : ℂ) * (ζ : ℂ) =
        (ξ : ℂ) * (ζ : ℂ) * (star (ζ : ℂ) - (r : ℂ) * star (ξ : ℂ)) := by
      have h1 : (ξ : ℂ) * star (ξ : ℂ) = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe,
          one_pow, Complex.ofReal_one]
      have h2 : (ζ : ℂ) * star (ζ : ℂ) = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe,
          one_pow, Complex.ofReal_one]
      calc (ξ : ℂ) - (r : ℂ) * (ζ : ℂ)
          = (ξ : ℂ) * ((ζ : ℂ) * star (ζ : ℂ)) -
              (r : ℂ) * ((ζ : ℂ) * ((ξ : ℂ) * star (ξ : ℂ))) := by rw [h1, h2, mul_one, mul_one]
        _ = (ξ : ℂ) * (ζ : ℂ) * (star (ζ : ℂ) - (r : ℂ) * star (ξ : ℂ)) := by ring
    have hconj : star ((ζ : ℂ) - (r : ℂ) * (ξ : ℂ)) =
        star (ζ : ℂ) - (r : ℂ) * star (ξ : ℂ) := by
      simp [star_sub, star_mul, Complex.conj_ofReal, mul_comm]
    rw [hfac1, norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, one_mul, one_mul, ← hconj,
      norm_star]
  rw [hn1, hn2, hden]

/-- Far-field denominator identity on `Circle`: for $r \in \mathbb{R}$ and $\xi, \zeta \in
\mathbb{T}$, $\|\xi - r \zeta\|^2 = (1 - r)^2 + r \|\xi - \zeta\|^2$. -/
theorem norm_sq_circle_sub_real_mul_eq (r : ℝ) (ξ ζ : Circle) :
    ‖(ξ : ℂ) - (r : ℂ) * (ζ : ℂ)‖ ^ 2 = (1 - r) ^ 2 + r * ‖(ξ : ℂ) - (ζ : ℂ)‖ ^ 2 := by
  have hre : ((ξ : ℂ) * star (ζ : ℂ)).re = 1 - (1 / 2 : ℝ) * ‖(ξ : ℂ) - (ζ : ℂ)‖ ^ 2 := by
    have hns : ‖(ξ : ℂ) - (ζ : ℂ)‖ ^ 2 =
        2 - 2 * ((ξ : ℂ) * star (ζ : ℂ)).re := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq, Circle.norm_coe, Circle.norm_coe, one_pow, Complex.star_def]
      ring
    linarith
  have h1 : ‖(ξ : ℂ) - (r : ℂ) * (ζ : ℂ)‖ ^ 2 =
      1 - 2 * r * ((ξ : ℂ) * star (ζ : ℂ)).re + r ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, Circle.norm_coe, mul_one, sq_abs]
    have hmul_re : ((ξ : ℂ) * (starRingEnd ℂ) ((r : ℂ) * (ζ : ℂ))).re =
        r * ((ξ : ℂ) * star (ζ : ℂ)).re := by
      rw [map_mul, Complex.conj_ofReal, Complex.star_def, ← mul_assoc, mul_comm (ξ : ℂ) (r : ℂ),
        mul_assoc, Complex.re_ofReal_mul]
    rw [hmul_re]
    ring
  rw [h1, hre]
  ring

private lemma real_mul_mem_polydisk {n : ℕ} {r : ℝ} (hr : |r| < 1) (ζ : Fin n → Circle) :
    (fun i : Fin n ↦ (r : ℂ) * (ζ i : ℂ)) ∈ ball (0 : Fin n → ℂ) 1 := by
  rw [mem_polydisk_iff]
  intro i
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, Circle.norm_coe, mul_one]
  exact hr

private lemma polydiskPoissonKernelCircle_real_mul_comm {n : ℕ} (r : ℝ)
    (ζ ξ : Fin n → Circle) :
    polydiskPoissonKernelCircle n (fun i ↦ (r : ℂ) * (ζ i : ℂ))
        (fun i ↦ (ξ i : sphere (0 : ℂ) 1)) =
      polydiskPoissonKernelCircle n (fun i ↦ (r : ℂ) * (ξ i : ℂ))
        (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) := by
  rw [polydiskPoissonKernelCircle_eq_prod_disk, polydiskPoissonKernelCircle_eq_prod_disk]
  exact Finset.prod_congr rfl fun i _ ↦ diskPoissonKernelCircle_real_mul_comm r (ζ i) (ξ i)

private lemma integral_polydiskPoissonKernelCircle_real {n : ℕ} (z : ball (0 : Fin n → ℂ) 1) :
    ∫ ζ : Fin n → Circle,
        polydiskPoissonKernelCircle n z.1 (fun i ↦ (ζ i : sphere (0 : ℂ) 1))
        ∂(torusCircleMeasure n) = 1 := by
  let z' : Fin n → ball (0 : ℂ) 1 := fun i ↦ ⟨z.1 i, mem_polydisk_iff.mp z.2 i⟩
  rw [torusCircleMeasure_def]
  exact integral_polydiskPoissonKernelCircle_eq_one n z'

/-- Unbundled Poisson convolution on the $n$-torus $\mathbb{T}^n$: for $|r| < 1$,
`(P_r * f)(ζ) = ∫ ξ : Fin n → Circle, f ξ * P_{rζ}(ξ) ∂(torusCircleMeasure n)`, and `0` for
`1 ≤ |r|`. -/
def polydiskPoissonConv (n : ℕ) (r : ℝ) (f : (Fin n → Circle) → ℂ)
    (ζ : Fin n → Circle) : ℂ :=
  if |r| < 1 then
    ∫ ξ : Fin n → Circle,
      f ξ * (polydiskPoissonKernelCircle n (fun i ↦ (r : ℂ) * (ζ i : ℂ))
        (fun i ↦ (ξ i : sphere (0 : ℂ) 1)) : ℂ)
      ∂(torusCircleMeasure n)
  else 0

/-- Explicit definition of `polydiskPoissonConv`. -/
theorem polydiskPoissonConv_def (n : ℕ) (r : ℝ) (f : (Fin n → Circle) → ℂ)
    (ζ : Fin n → Circle) :
    polydiskPoissonConv n r f ζ =
      if |r| < 1 then
        ∫ ξ : Fin n → Circle,
          f ξ * (polydiskPoissonKernelCircle n (fun i ↦ (r : ℂ) * (ζ i : ℂ))
            (fun i ↦ (ξ i : sphere (0 : ℂ) 1)) : ℂ)
          ∂(torusCircleMeasure n)
      else 0 := by
  rw [polydiskPoissonConv]

@[simp, grind =]
theorem polydiskPoissonConv_of_one_le_abs {n : ℕ} {r : ℝ} (hr : 1 ≤ |r|)
    (f : (Fin n → Circle) → ℂ) (ζ : Fin n → Circle) :
    polydiskPoissonConv n r f ζ = 0 := by
  rw [polydiskPoissonConv_def]
  simp [not_lt.mpr hr]

private lemma polydiskPoissonKernel_prod_continuous {n : ℕ} {r : ℝ} (hr : |r| < 1) :
    Continuous fun p : (Fin n → Circle) × (Fin n → Circle) ↦
      polydiskPoissonKernelCircle n (fun i ↦ (r : ℂ) * (p.1 i : ℂ))
        (fun i ↦ (p.2 i : sphere (0 : ℂ) 1)) := by
  have hfun : (fun p : (Fin n → Circle) × (Fin n → Circle) ↦
        polydiskPoissonKernelCircle n (fun i ↦ (r : ℂ) * (p.1 i : ℂ))
          (fun i ↦ (p.2 i : sphere (0 : ℂ) 1))) =
      fun p ↦ ∏ i : Fin n, diskPoissonKernelCircle ((r : ℂ) * (p.1 i : ℂ)) (p.2 i) := by
    ext p
    exact polydiskPoissonKernelCircle_eq_prod_disk _ _
  rw [hfun]
  refine continuous_finsetProd Finset.univ fun i _ ↦ ?_
  have hsub : Continuous fun p : (Fin n → Circle) × (Fin n → Circle) ↦
      (p.2 i : ℂ) - (r : ℂ) * (p.1 i : ℂ) :=
    (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)).sub
      (continuous_const.mul (continuous_subtype_val.comp ((continuous_apply i).comp
        continuous_fst)))
  have hden_ne : ∀ p : (Fin n → Circle) × (Fin n → Circle),
      ‖(p.2 i : ℂ) - (r : ℂ) * (p.1 i : ℂ)‖ ^ 2 ≠ 0 := fun p ↦ by
    refine pow_ne_zero 2 (norm_ne_zero_iff.mpr ?_)
    exact norm_sub_ne_zero_of_polydisk ⟨_, real_mul_mem_polydisk hr p.1⟩ p.2 i
  have hk : (fun p : (Fin n → Circle) × (Fin n → Circle) ↦
        diskPoissonKernelCircle ((r : ℂ) * (p.1 i : ℂ)) (p.2 i)) =
      fun p ↦ (1 - |r| ^ 2) / ‖(p.2 i : ℂ) - (r : ℂ) * (p.1 i : ℂ)‖ ^ 2 := by
    ext p
    rw [diskPoissonKernelCircle_def, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Circle.norm_coe, mul_one]
  rw [hk]
  exact continuous_const.div (hsub.norm.pow 2) hden_ne

private lemma integrable_prod_polydiskKernel {n : ℕ} {r : ℝ} (hr : |r| < 1)
    {g : (Fin n → Circle) → ℂ} (hg : Integrable g (torusCircleMeasure n)) :
    Integrable (fun p : (Fin n → Circle) × (Fin n → Circle) ↦
      g p.2 * (polydiskPoissonKernelCircle n (fun i ↦ (r : ℂ) * (p.1 i : ℂ))
        (fun i ↦ (p.2 i : sphere (0 : ℂ) 1)) : ℂ))
      ((torusCircleMeasure n).prod (torusCircleMeasure n)) := by
  let μ := torusCircleMeasure n
  have hcontK : Continuous fun p : (Fin n → Circle) × (Fin n → Circle) ↦
      (polydiskPoissonKernelCircle n (fun i ↦ (r : ℂ) * (p.1 i : ℂ))
        (fun i ↦ (p.2 i : sphere (0 : ℂ) 1)) : ℂ) :=
    continuous_ofReal.comp (polydiskPoissonKernel_prod_continuous hr)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcontK.continuousOn
  exact ((hg.comp_snd μ).bdd_mul hcontK.aestronglyMeasurable
    (Eventually.of_forall fun p ↦ hC p (mem_univ p))).congr
    (Eventually.of_forall fun _ ↦ mul_comm _ _)

/-- `L^1`-membership of `polydiskPoissonConv n r f` for `f ∈ L^1(𝕋ⁿ)`. -/
theorem memLp_polydiskPoissonConv {n : ℕ} (r : ℝ)
    (f : Lp ℂ 1 (torusCircleMeasure n)) :
    MemLp (polydiskPoissonConv n r f) 1 (torusCircleMeasure n) := by
  by_cases hr : |r| < 1
  · have hfun : polydiskPoissonConv n r f = fun ζ ↦
        ∫ ξ : Fin n → Circle,
          f ξ * (polydiskPoissonKernelCircle n (fun i ↦ (r : ℂ) * (ζ i : ℂ))
            (fun i ↦ (ξ i : sphere (0 : ℂ) 1)) : ℂ)
          ∂(torusCircleMeasure n) := by
      ext ζ
      rw [polydiskPoissonConv_def, ite_eq_left_iff.mpr fun h ↦ (h hr).elim]
    rw [hfun]
    exact memLp_one_iff_integrable.mpr
      (integrable_prod_polydiskKernel hr ((Lp.memLp f).integrable le_rfl)).integral_prod_left
  · have hfun : polydiskPoissonConv n r f = 0 := by
      ext ζ
      exact polydiskPoissonConv_of_one_le_abs (not_lt.mp hr) f ζ
    rw [hfun]
    exact MemLp.zero

/-- Bundled Poisson convolution `P_r * f` on `L^1(\mathbb{T}^n)`. -/
def polydiskPoissonConvL1 (n : ℕ) (r : ℝ) (f : Lp ℂ 1 (torusCircleMeasure n)) :
    Lp ℂ 1 (torusCircleMeasure n) :=
  (memLp_polydiskPoissonConv r f).toLp (polydiskPoissonConv n r f)

/-- Explicit definition of `polydiskPoissonConvL1`. -/
theorem polydiskPoissonConvL1_def (n : ℕ) (r : ℝ) (f : Lp ℂ 1 (torusCircleMeasure n)) :
    polydiskPoissonConvL1 n r f =
      (memLp_polydiskPoissonConv r f).toLp (polydiskPoissonConv n r f) := by
  rw [polydiskPoissonConvL1]

/-- Almost-everywhere evaluation of `polydiskPoissonConvL1 n r f` on `Fin n → Circle`. -/
theorem coeFn_polydiskPoissonConvL1 (n : ℕ) (r : ℝ) (f : Lp ℂ 1 (torusCircleMeasure n)) :
    ⇑(polydiskPoissonConvL1 n r f) =ᵐ[torusCircleMeasure n] polydiskPoissonConv n r f :=
  (memLp_polydiskPoissonConv r f).coeFn_toLp

private lemma norm_polydiskPoissonConvL1_le_aux (n : ℕ) (r : ℝ)
    (f : Lp ℂ 1 (torusCircleMeasure n)) :
    ‖polydiskPoissonConvL1 n r f‖ ≤ ‖f‖ := by
  by_cases hr : |r| < 1
  · rw [L1.norm_eq_integral_norm]
    have hae_le : (fun ζ : Fin n → Circle ↦ ‖polydiskPoissonConvL1 n r f ζ‖)
        ≤ᵐ[torusCircleMeasure n]
        fun ζ : Fin n → Circle ↦ ∫ ξ : Fin n → Circle,
          ‖f ξ‖ * polydiskPoissonKernelCircle n (fun i ↦ (r : ℂ) * (ζ i : ℂ))
            (fun i ↦ (ξ i : sphere (0 : ℂ) 1)) ∂(torusCircleMeasure n) := by
      filter_upwards [coeFn_polydiskPoissonConvL1 n r f] with ζ hζ
      have hζ' : polydiskPoissonConvL1 n r f ζ = polydiskPoissonConv n r f ζ := hζ
      rw [hζ', polydiskPoissonConv_def, ite_eq_left_iff.mpr fun h ↦ (h hr).elim]
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      have hker_nn : 0 ≤ polydiskPoissonKernelCircle n (fun i ↦ (r : ℂ) * (ζ i : ℂ))
          (fun i ↦ (ξ i : sphere (0 : ℂ) 1)) :=
        polydiskPoissonKernelCircle_nonneg (mem_polydisk_iff.mp (real_mul_mem_polydisk hr ζ)) _
      dsimp only
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hker_nn]
    have hcontK_real : Continuous fun p : (Fin n → Circle) × (Fin n → Circle) ↦
        polydiskPoissonKernelCircle n (fun i ↦ (r : ℂ) * (p.1 i : ℂ))
          (fun i ↦ (p.2 i : sphere (0 : ℂ) 1)) :=
      polydiskPoissonKernel_prod_continuous hr
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcontK_real.continuousOn
    have hprod_real : Integrable (fun p : (Fin n → Circle) × (Fin n → Circle) ↦
        ‖f p.2‖ * polydiskPoissonKernelCircle n (fun i ↦ (r : ℂ) * (p.1 i : ℂ))
          (fun i ↦ (p.2 i : sphere (0 : ℂ) 1)))
        ((torusCircleMeasure n).prod (torusCircleMeasure n)) := by
      have h1 := (((Lp.memLp f).integrable le_rfl).norm.comp_snd (torusCircleMeasure n)).bdd_mul
        hcontK_real.aestronglyMeasurable (Eventually.of_forall fun p ↦ hC p (mem_univ p))
      exact h1.congr (Eventually.of_forall fun p ↦ mul_comm _ _)
    have hint_rhs : Integrable (fun ζ : Fin n → Circle ↦ ∫ ξ : Fin n → Circle,
        ‖f ξ‖ * polydiskPoissonKernelCircle n (fun i ↦ (r : ℂ) * (ζ i : ℂ))
          (fun i ↦ (ξ i : sphere (0 : ℂ) 1)) ∂(torusCircleMeasure n))
        (torusCircleMeasure n) :=
      hprod_real.integral_prod_left
    calc ∫ ζ : Fin n → Circle, ‖polydiskPoissonConvL1 n r f ζ‖ ∂(torusCircleMeasure n)
        ≤ ∫ ζ : Fin n → Circle, ∫ ξ : Fin n → Circle,
            ‖f ξ‖ * polydiskPoissonKernelCircle n (fun i ↦ (r : ℂ) * (ζ i : ℂ))
              (fun i ↦ (ξ i : sphere (0 : ℂ) 1)) ∂(torusCircleMeasure n)
            ∂(torusCircleMeasure n) :=
          integral_mono_ae ((Lp.memLp _).integrable le_rfl).norm hint_rhs hae_le
      _ = ∫ ξ : Fin n → Circle, ∫ ζ : Fin n → Circle,
            ‖f ξ‖ * polydiskPoissonKernelCircle n (fun i ↦ (r : ℂ) * (ζ i : ℂ))
              (fun i ↦ (ξ i : sphere (0 : ℂ) 1)) ∂(torusCircleMeasure n)
            ∂(torusCircleMeasure n) :=
          integral_integral_swap hprod_real
      _ = ∫ ξ : Fin n → Circle, ‖f ξ‖ * (∫ ζ : Fin n → Circle,
            polydiskPoissonKernelCircle n (fun i ↦ (r : ℂ) * (ξ i : ℂ))
              (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) ∂(torusCircleMeasure n))
            ∂(torusCircleMeasure n) := by
          refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
          dsimp only
          have hsymm : (fun ζ : Fin n → Circle ↦
              ‖f ξ‖ * polydiskPoissonKernelCircle n (fun i ↦ (r : ℂ) * (ζ i : ℂ))
                (fun i ↦ (ξ i : sphere (0 : ℂ) 1))) =
              fun ζ : Fin n → Circle ↦
              ‖f ξ‖ * polydiskPoissonKernelCircle n (fun i ↦ (r : ℂ) * (ξ i : ℂ))
                (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) := by
            ext ζ
            rw [polydiskPoissonKernelCircle_real_mul_comm r ζ ξ]
          rw [hsymm, integral_const_mul]
      _ = ∫ ξ : Fin n → Circle, ‖f ξ‖ ∂(torusCircleMeasure n) := by
          refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
          dsimp only
          have hmass : (∫ ζ : Fin n → Circle,
              polydiskPoissonKernelCircle n (fun i ↦ (r : ℂ) * (ξ i : ℂ))
                (fun i ↦ (ζ i : sphere (0 : ℂ) 1)) ∂(torusCircleMeasure n)) = 1 :=
            integral_polydiskPoissonKernelCircle_real ⟨_, real_mul_mem_polydisk hr ξ⟩
          rw [hmass, mul_one]
      _ = ‖f‖ := (L1.norm_eq_integral_norm f).symm
  · have hzero : polydiskPoissonConvL1 n r f = 0 := by
      apply Lp.ext
      filter_upwards [coeFn_polydiskPoissonConvL1 n r f,
        Lp.coeFn_zero (E := ℂ) (p := 1) (μ := torusCircleMeasure n)] with ζ h1 h2
      have h1' : polydiskPoissonConvL1 n r f ζ = polydiskPoissonConv n r f ζ := h1
      have h2' : (0 : Lp ℂ 1 (torusCircleMeasure n)) ζ = 0 := h2
      rw [h1', h2', polydiskPoissonConv_of_one_le_abs (not_lt.mp hr)]
    rw [hzero, norm_zero]
    exact norm_nonneg f

/-- Linearity of `polydiskPoissonConvL1 n r` as a continuous linear map on `L^1(\mathbb{T}^n)`. -/
def polydiskPoissonConvCLM (n : ℕ) (r : ℝ) :
    Lp ℂ 1 (torusCircleMeasure n) →L[ℂ] Lp ℂ 1 (torusCircleMeasure n) := by
  refine LinearMap.mkContinuous
    { toFun := polydiskPoissonConvL1 n r
      map_add' := fun f g ↦ ?_
      map_smul' := fun c f ↦ ?_ }
    1 fun f ↦ ?_
  · apply Lp.ext
    filter_upwards [coeFn_polydiskPoissonConvL1 n r (f + g),
      Lp.coeFn_add (polydiskPoissonConvL1 n r f) (polydiskPoissonConvL1 n r g),
      coeFn_polydiskPoissonConvL1 n r f, coeFn_polydiskPoissonConvL1 n r g]
      with ζ hfg hadd hf hg
    have hfg' : polydiskPoissonConvL1 n r (f + g) ζ = polydiskPoissonConv n r ⇑(f + g) ζ := hfg
    have hadd' : (polydiskPoissonConvL1 n r f + polydiskPoissonConvL1 n r g) ζ =
        polydiskPoissonConvL1 n r f ζ + polydiskPoissonConvL1 n r g ζ := hadd
    have hf' : polydiskPoissonConvL1 n r f ζ = polydiskPoissonConv n r ⇑f ζ := hf
    have hg' : polydiskPoissonConvL1 n r g ζ = polydiskPoissonConv n r ⇑g ζ := hg
    rw [hfg', hadd', hf', hg', polydiskPoissonConv_def, polydiskPoissonConv_def,
      polydiskPoissonConv_def]
    split_ifs with hr
    · have hcontK : Continuous fun ξ : Fin n → Circle ↦
          (polydiskPoissonKernelCircle n (fun i ↦ (r : ℂ) * (ζ i : ℂ))
            (fun i ↦ (ξ i : sphere (0 : ℂ) 1)) : ℂ) :=
        continuous_ofReal.comp (continuous_polydiskPoissonKernelCircle (real_mul_mem_polydisk hr ζ))
      obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcontK.continuousOn
      have hint_f : Integrable (fun ξ ↦ f ξ * (polydiskPoissonKernelCircle n
          (fun i ↦ (r : ℂ) * (ζ i : ℂ)) (fun i ↦ (ξ i : sphere (0 : ℂ) 1)) : ℂ))
          (torusCircleMeasure n) :=
        (((Lp.memLp f).integrable le_rfl).bdd_mul hcontK.aestronglyMeasurable
          (Eventually.of_forall fun ξ ↦ hC ξ (mem_univ ξ))).congr
          (Eventually.of_forall fun _ ↦ mul_comm _ _)
      have hint_g : Integrable (fun ξ ↦ g ξ * (polydiskPoissonKernelCircle n
          (fun i ↦ (r : ℂ) * (ζ i : ℂ)) (fun i ↦ (ξ i : sphere (0 : ℂ) 1)) : ℂ))
          (torusCircleMeasure n) :=
        (((Lp.memLp g).integrable le_rfl).bdd_mul hcontK.aestronglyMeasurable
          (Eventually.of_forall fun ξ ↦ hC ξ (mem_univ ξ))).congr
          (Eventually.of_forall fun _ ↦ mul_comm _ _)
      rw [← integral_add hint_f hint_g]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add f g] with ξ hξ
      have hξ' : (f + g) ξ = f ξ + g ξ := hξ
      rw [hξ', add_mul]
    · simp
  · apply Lp.ext
    filter_upwards [coeFn_polydiskPoissonConvL1 n r (c • f),
      Lp.coeFn_smul c (polydiskPoissonConvL1 n r f), coeFn_polydiskPoissonConvL1 n r f]
      with ζ hcf hsmul hf
    have hcf' : polydiskPoissonConvL1 n r (c • f) ζ = polydiskPoissonConv n r ⇑(c • f) ζ := hcf
    have hsmul' : (c • polydiskPoissonConvL1 n r f) ζ = c • polydiskPoissonConvL1 n r f ζ := hsmul
    have hf' : polydiskPoissonConvL1 n r f ζ = polydiskPoissonConv n r ⇑f ζ := hf
    change polydiskPoissonConvL1 n r (c • f) ζ =
      (c • polydiskPoissonConvL1 n r f) ζ
    rw [hcf', hsmul', hf', smul_eq_mul, polydiskPoissonConv_def, polydiskPoissonConv_def]
    split_ifs with hr
    · rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul c f] with ξ hξ
      have hξ' : (c • f) ξ = c • f ξ := hξ
      rw [hξ', smul_eq_mul, mul_assoc]
    · simp
  · rw [one_mul]
    exact norm_polydiskPoissonConvL1_le_aux n r f

@[simp, grind =]
theorem polydiskPoissonConvCLM_apply (n : ℕ) (r : ℝ) (f : Lp ℂ 1 (torusCircleMeasure n)) :
    polydiskPoissonConvCLM n r f = polydiskPoissonConvL1 n r f := by
  rw [polydiskPoissonConvCLM]
  rfl

/-- $L^1(\mathbb{T}^n)$-contractivity of polydisk Poisson convolution:
$\|P_r \ast f\|_1 \le \|f\|_1$. -/
theorem norm_polydiskPoissonConvL1_le (n : ℕ) (r : ℝ) (f : Lp ℂ 1 (torusCircleMeasure n)) :
    ‖polydiskPoissonConvL1 n r f‖ ≤ ‖f‖ :=
  norm_polydiskPoissonConvL1_le_aux n r f

private lemma tendsto_polydiskPoissonConvL1_continuousMap (n : ℕ)
    (F : C(Fin n → Circle, ℂ)) :
    Tendsto
      (fun r : ℝ ↦ polydiskPoissonConvL1 n r (ContinuousMap.toLp 1 (torusCircleMeasure n) ℂ F))
      (𝓝[<] 1) (𝓝 (ContinuousMap.toLp 1 (torusCircleMeasure n) ℂ F)) := by
  let μ := torusCircleMeasure n
  let f : Lp ℂ 1 μ := ContinuousMap.toLp 1 μ ℂ F
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous F.continuous) (ε / 2) (half_pos hε)
  let M : ℝ := ‖F‖ + 1
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos (norm_nonneg F) zero_lt_one
  let δ₀ : ℝ := δ / ((n : ℝ) + 1)
  have hδ₀_pos : 0 < δ₀ := div_pos hδ_pos (by positivity)
  have hfar_lim : Tendsto (fun r : ℝ ↦
      (n : ℝ) * (2 * M) * ((1 - r ^ 2) / (r * δ₀ ^ 2))) (𝓝[<] 1) (𝓝 0) := by
    have hcont : ContinuousAt (fun r : ℝ ↦
        (n : ℝ) * (2 * M) * ((1 - r ^ 2) / (r * δ₀ ^ 2))) 1 := by
      have hden : (1 : ℝ) * δ₀ ^ 2 ≠ 0 := by positivity
      exact continuousAt_const.mul
        ((continuousAt_const.sub (continuousAt_id.pow 2)).div
          (continuousAt_id.mul continuousAt_const) hden)
    have ht : Tendsto (fun r : ℝ ↦
        (n : ℝ) * (2 * M) * ((1 - r ^ 2) / (r * δ₀ ^ 2))) (𝓝[<] (1 : ℝ))
        (𝓝 ((n : ℝ) * (2 * M) * ((1 - (1 : ℝ) ^ 2) / ((1 : ℝ) * δ₀ ^ 2)))) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hval : (n : ℝ) * (2 * M) * ((1 - (1 : ℝ) ^ 2) / ((1 : ℝ) * δ₀ ^ 2)) = 0 := by
      ring
    rwa [hval] at ht
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1),
    hfar_lim.eventually (gt_mem_nhds (half_pos hε))] with r ⟨hr_half, hr1⟩ hfar
  have hr0 : 0 < r := by linarith
  have habs : |r| < 1 := abs_lt.mpr ⟨by linarith, hr1⟩
  rw [dist_eq_norm, L1.norm_eq_integral_norm]
  have hae_pt : ∀ᵐ ζ : Fin n → Circle ∂μ,
      ‖(polydiskPoissonConvL1 n r f - f) ζ‖ ≤
        ∫ ξ : Fin n → Circle, ‖F ξ - F ζ‖ *
          polydiskPoissonKernelCircle n (fun i ↦ (r : ℂ) * (ζ i : ℂ))
            (fun i ↦ (ξ i : sphere (0 : ℂ) 1)) ∂μ := by
    filter_upwards [Lp.coeFn_sub (polydiskPoissonConvL1 n r f) f,
      coeFn_polydiskPoissonConvL1 n r f,
      ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) μ F] with ζ hsub hconv hFζ
    have hsub' : (polydiskPoissonConvL1 n r f - f) ζ = polydiskPoissonConvL1 n r f ζ - f ζ := hsub
    have hconv' : polydiskPoissonConvL1 n r f ζ = polydiskPoissonConv n r f ζ := hconv
    have hFζ' : f ζ = F ζ := hFζ
    rw [hsub', hconv', hFζ', polydiskPoissonConv_def, ite_eq_left_iff.mpr fun h ↦ (h habs).elim]
    have hcontK : Continuous fun ξ : Fin n → Circle ↦
        (polydiskPoissonKernelCircle n (fun i ↦ (r : ℂ) * (ζ i : ℂ))
          (fun i ↦ (ξ i : sphere (0 : ℂ) 1)) : ℂ) :=
      continuous_ofReal.comp (continuous_polydiskPoissonKernelCircle
        (real_mul_mem_polydisk habs ζ))
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcontK.continuousOn
    have hint1 : Integrable (fun ξ : Fin n → Circle ↦
        f ξ * (polydiskPoissonKernelCircle n (fun i ↦ (r : ℂ) * (ζ i : ℂ))
          (fun i ↦ (ξ i : sphere (0 : ℂ) 1)) : ℂ)) μ :=
      (((Lp.memLp f).integrable le_rfl).bdd_mul hcontK.aestronglyMeasurable
        (Eventually.of_forall fun ξ ↦ hC ξ (mem_univ ξ))).congr
        (Eventually.of_forall fun _ ↦ mul_comm _ _)
    have hint2 : Integrable (fun ξ : Fin n → Circle ↦
        F ζ * (polydiskPoissonKernelCircle n (fun i ↦ (r : ℂ) * (ζ i : ℂ))
          (fun i ↦ (ξ i : sphere (0 : ℂ) 1)) : ℂ)) μ :=
      (Continuous.const_mul hcontK (F ζ)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hFζ_eq : F ζ = ∫ ξ : Fin n → Circle,
        F ζ * (polydiskPoissonKernelCircle n (fun i ↦ (r : ℂ) * (ζ i : ℂ))
          (fun i ↦ (ξ i : sphere (0 : ℂ) 1)) : ℂ) ∂μ := by
      rw [integral_const_mul]
      have h1 : (∫ ξ : Fin n → Circle,
          (polydiskPoissonKernelCircle n (fun i ↦ (r : ℂ) * (ζ i : ℂ))
            (fun i ↦ (ξ i : sphere (0 : ℂ) 1)) : ℂ) ∂μ) = 1 := by
        have hcontK_real : Continuous fun ξ : Fin n → Circle ↦
            polydiskPoissonKernelCircle n (fun i ↦ (r : ℂ) * (ζ i : ℂ))
              (fun i ↦ (ξ i : sphere (0 : ℂ) 1)) :=
          continuous_polydiskPoissonKernelCircle (real_mul_mem_polydisk habs ζ)
        have hintK : Integrable (fun ξ : Fin n → Circle ↦
            polydiskPoissonKernelCircle n (fun i ↦ (r : ℂ) * (ζ i : ℂ))
              (fun i ↦ (ξ i : sphere (0 : ℂ) 1))) μ :=
          hcontK_real.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        change (∫ ξ : Fin n → Circle, Complex.ofRealCLM
            (polydiskPoissonKernelCircle n (fun i ↦ (r : ℂ) * (ζ i : ℂ))
              (fun i ↦ (ξ i : sphere (0 : ℂ) 1))) ∂μ) = 1
        rw [Complex.ofRealCLM.integral_comp_comm hintK,
          integral_polydiskPoissonKernelCircle_real ⟨_, real_mul_mem_polydisk habs ζ⟩]
        rfl
      rw [h1, mul_one]
    have hsub_int : (∫ ξ : Fin n → Circle,
          f ξ * (polydiskPoissonKernelCircle n (fun i ↦ (r : ℂ) * (ζ i : ℂ))
            (fun i ↦ (ξ i : sphere (0 : ℂ) 1)) : ℂ) ∂μ) - F ζ =
        ∫ ξ : Fin n → Circle,
          (f ξ - F ζ) * (polydiskPoissonKernelCircle n (fun i ↦ (r : ℂ) * (ζ i : ℂ))
            (fun i ↦ (ξ i : sphere (0 : ℂ) 1)) : ℂ) ∂μ := by
      conv_lhs => rhs; rw [hFζ_eq]
      rw [← integral_sub hint1 hint2]
      refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      ring
    rw [hsub_int]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) μ F] with ξ hFξ
    have hFξ' : f ξ = F ξ := hFξ
    have hker_nn : 0 ≤ polydiskPoissonKernelCircle n (fun i ↦ (r : ℂ) * (ζ i : ℂ))
        (fun i ↦ (ξ i : sphere (0 : ℂ) 1)) :=
      polydiskPoissonKernelCircle_nonneg (mem_polydisk_iff.mp (real_mul_mem_polydisk habs ζ)) _
    rw [hFξ', norm_mul, Complex.norm_real, Real.norm_of_nonneg hker_nn]
  have hinner_le : ∀ ζ : Fin n → Circle,
      (∫ ξ : Fin n → Circle, ‖F ξ - F ζ‖ *
          polydiskPoissonKernelCircle n (fun i ↦ (r : ℂ) * (ζ i : ℂ))
            (fun i ↦ (ξ i : sphere (0 : ℂ) 1)) ∂μ) ≤
        ε / 2 + (n : ℝ) * (2 * M) * ((1 - r ^ 2) / (r * δ₀ ^ 2)) := by
    intro ζ
    let S : Set (Fin n → Circle) := {ξ : Fin n → Circle | dist ξ ζ < δ}
    have hS_meas : MeasurableSet S := isOpen_ball.measurableSet
    have hker_cont : Continuous fun ξ : Fin n → Circle ↦
        polydiskPoissonKernelCircle n (fun i ↦ (r : ℂ) * (ζ i : ℂ))
          (fun i ↦ (ξ i : sphere (0 : ℂ) 1)) :=
      continuous_polydiskPoissonKernelCircle (real_mul_mem_polydisk habs ζ)
    have hintegrand_cont : Continuous fun ξ : Fin n → Circle ↦
        ‖F ξ - F ζ‖ * polydiskPoissonKernelCircle n (fun i ↦ (r : ℂ) * (ζ i : ℂ))
          (fun i ↦ (ξ i : sphere (0 : ℂ) 1)) :=
      ((F.continuous.sub continuous_const).norm).mul hker_cont
    have hintegrand_int : Integrable (fun ξ : Fin n → Circle ↦
        ‖F ξ - F ζ‖ * polydiskPoissonKernelCircle n (fun i ↦ (r : ℂ) * (ζ i : ℂ))
          (fun i ↦ (ξ i : sphere (0 : ℂ) 1))) μ :=
      hintegrand_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← integral_add_compl hS_meas hintegrand_int]
    have hnear : (∫ ξ in S, ‖F ξ - F ζ‖ *
          polydiskPoissonKernelCircle n (fun i ↦ (r : ℂ) * (ζ i : ℂ))
            (fun i ↦ (ξ i : sphere (0 : ℂ) 1)) ∂μ) ≤ ε / 2 := by
      have h1 : (∫ ξ in S, ‖F ξ - F ζ‖ *
            polydiskPoissonKernelCircle n (fun i ↦ (r : ℂ) * (ζ i : ℂ))
              (fun i ↦ (ξ i : sphere (0 : ℂ) 1)) ∂μ) ≤
          ∫ ξ in S, (ε / 2) *
            polydiskPoissonKernelCircle n (fun i ↦ (r : ℂ) * (ζ i : ℂ))
              (fun i ↦ (ξ i : sphere (0 : ℂ) 1)) ∂μ := by
        refine setIntegral_mono_on (hintegrand_int.integrableOn)
          ((hker_cont.const_mul (ε / 2)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)).integrableOn hS_meas fun ξ hξ ↦ ?_
        have hker_nn : 0 ≤ polydiskPoissonKernelCircle n (fun i ↦ (r : ℂ) * (ζ i : ℂ))
            (fun i ↦ (ξ i : sphere (0 : ℂ) 1)) :=
          polydiskPoissonKernelCircle_nonneg (mem_polydisk_iff.mp (real_mul_mem_polydisk habs ζ)) _
        have hF_le : ‖F ξ - F ζ‖ ≤ ε / 2 := by
          rw [← dist_eq_norm]
          exact (hδ hξ).le
        exact mul_le_mul_of_nonneg_right hF_le hker_nn
      have h2 : (∫ ξ in S, (ε / 2) *
            polydiskPoissonKernelCircle n (fun i ↦ (r : ℂ) * (ζ i : ℂ))
              (fun i ↦ (ξ i : sphere (0 : ℂ) 1)) ∂μ) ≤
          ∫ ξ : Fin n → Circle, (ε / 2) *
            polydiskPoissonKernelCircle n (fun i ↦ (r : ℂ) * (ζ i : ℂ))
              (fun i ↦ (ξ i : sphere (0 : ℂ) 1)) ∂μ := by
        refine setIntegral_le_integral
          ((hker_cont.const_mul (ε / 2)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          (Eventually.of_forall fun ξ ↦ mul_nonneg (half_pos hε).le
            (polydiskPoissonKernelCircle_nonneg (mem_polydisk_iff.mp (real_mul_mem_polydisk habs ζ))
              _))
      have h3 : (∫ ξ : Fin n → Circle, (ε / 2) *
            polydiskPoissonKernelCircle n (fun i ↦ (r : ℂ) * (ζ i : ℂ))
              (fun i ↦ (ξ i : sphere (0 : ℂ) 1)) ∂μ) = ε / 2 := by
        rw [integral_const_mul,
          integral_polydiskPoissonKernelCircle_real ⟨_, real_mul_mem_polydisk habs ζ⟩, mul_one]
      exact h1.trans (h2.trans_eq h3)
    have hfar_term : (∫ ξ in Sᶜ, ‖F ξ - F ζ‖ *
          polydiskPoissonKernelCircle n (fun i ↦ (r : ℂ) * (ζ i : ℂ))
            (fun i ↦ (ξ i : sphere (0 : ℂ) 1)) ∂μ) ≤
        (n : ℝ) * (2 * M) * ((1 - r ^ 2) / (r * δ₀ ^ 2)) := by
      let farBound : ℝ := (1 - r ^ 2) / (r * δ₀ ^ 2)
      let A : Fin n → Set (Fin n → Circle) := fun i ↦
        {ξ : Fin n → Circle | δ₀ ≤ dist (ξ i) (ζ i)}
      have hS_sub : Sᶜ ⊆ ⋃ i : Fin n, A i := by
        intro ξ hξ
        by_contra hnot
        simp only [mem_iUnion, not_exists] at hnot
        have hlt : dist ξ ζ < δ := by
          rw [dist_pi_lt_iff hδ_pos]
          intro i
          have hnot_i : ¬ (δ₀ ≤ dist (ξ i) (ζ i)) := hnot i
          exact (lt_of_not_ge hnot_i).trans_le (div_le_self hδ_pos.le (by linarith))
        exact hξ hlt
      have hF_bd : ∀ ξ : Fin n → Circle, ‖F ξ - F ζ‖ ≤ 2 * M := fun ξ ↦ by
        calc ‖F ξ - F ζ‖ ≤ ‖F ξ‖ + ‖F ζ‖ := norm_sub_le _ _
          _ ≤ ‖F‖ + ‖F‖ := add_le_add (F.norm_coe_le_norm ξ) (F.norm_coe_le_norm ζ)
          _ ≤ 2 * M := by dsimp [M]; linarith
      have hA_le : ∀ i : Fin n, (∫ ξ in A i, ‖F ξ - F ζ‖ *
            polydiskPoissonKernelCircle n (fun j ↦ (r : ℂ) * (ζ j : ℂ))
              (fun j ↦ (ξ j : sphere (0 : ℂ) 1)) ∂μ) ≤ (2 * M) * farBound := by
        intro i
        have hi_le : ∀ ξ ∈ A i,
            diskPoissonKernelCircle ((r : ℂ) * (ζ i : ℂ)) (ξ i) ≤ farBound := by
          intro ξ hξ
          rw [diskPoissonKernelCircle_def, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            Circle.norm_coe, mul_one, sq_abs, norm_sq_circle_sub_real_mul_eq]
          have hnum : 0 ≤ 1 - r ^ 2 := by nlinarith
          have hden_pos : 0 < r * δ₀ ^ 2 := by positivity
          have hdist_norm : δ₀ ≤ ‖(ξ i : ℂ) - (ζ i : ℂ)‖ := by
            have hξ' : δ₀ ≤ dist (ξ i : ℂ) (ζ i : ℂ) := hξ
            rwa [dist_eq_norm] at hξ'
          have hden_le : r * δ₀ ^ 2 ≤ (1 - r) ^ 2 + r * ‖(ξ i : ℂ) - (ζ i : ℂ)‖ ^ 2 := by
            have hsq : δ₀ ^ 2 ≤ ‖(ξ i : ℂ) - (ζ i : ℂ)‖ ^ 2 :=
              pow_le_pow_left₀ hδ₀_pos.le hdist_norm 2
            nlinarith [sq_nonneg (1 - r)]
          exact div_le_div_of_nonneg_left hnum hden_pos hden_le
        have hfarBound_nn : 0 ≤ farBound := div_nonneg (by nlinarith) (by positivity)
        let g : Fin n → Circle → ℝ := fun j η ↦
          if j = i then 1 else diskPoissonKernelCircle ((r : ℂ) * (ζ j : ℂ)) η
        have hg_nn : ∀ (j : Fin n) (η : Circle), 0 ≤ g j η := fun j η ↦ by
          by_cases hj : j = i
          · simp [g, hj]
          · simp only [g, hj, ↓reduceIte]
            rw [diskPoissonKernelCircle_def, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              Circle.norm_coe, mul_one, sq_abs]
            exact div_nonneg (by nlinarith) (sq_nonneg _)
        have hg_cont : ∀ j : Fin n, Continuous (g j) := fun j ↦ by
          by_cases hj : j = i
          · simp only [g, hj, ↓reduceIte]
            exact continuous_const
          · simp only [g, hj, ↓reduceIte]
            refine continuous_diskPoissonKernelCircle ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Circle.norm_coe, mul_one]
            exact habs
        have hG_cont : Continuous fun ξ : Fin n → Circle ↦ ∏ j : Fin n, g j (ξ j) :=
          continuous_finsetProd Finset.univ fun j _ ↦ (hg_cont j).comp (continuous_apply j)
        have hG_int : Integrable (fun ξ : Fin n → Circle ↦ ∏ j : Fin n, g j (ξ j)) μ :=
          hG_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hpt_A : ∀ ξ ∈ A i,
            ‖F ξ - F ζ‖ * polydiskPoissonKernelCircle n (fun j ↦ (r : ℂ) * (ζ j : ℂ))
              (fun j ↦ (ξ j : sphere (0 : ℂ) 1)) ≤
            ((2 * M) * farBound) * ∏ j : Fin n, g j (ξ j) := by
          intro ξ hξ
          rw [polydiskPoissonKernelCircle_eq_prod_disk]
          have hprod_eq : (∏ j : Fin n, diskPoissonKernelCircle ((r : ℂ) * (ζ j : ℂ)) (ξ j)) =
              diskPoissonKernelCircle ((r : ℂ) * (ζ i : ℂ)) (ξ i) * ∏ j : Fin n, g j (ξ j) := by
            rw [← Finset.mul_prod_erase Finset.univ
              (fun j ↦ diskPoissonKernelCircle ((r : ℂ) * (ζ j : ℂ)) (ξ j)) (Finset.mem_univ i),
              ← Finset.mul_prod_erase Finset.univ (fun j ↦ g j (ξ j)) (Finset.mem_univ i)]
            simp only [g, ↓reduceIte, one_mul]
            congr 1
            refine Finset.prod_congr rfl fun j hj ↦ ?_
            have hne : j ≠ i := (Finset.mem_erase.mp hj).1
            simp only [hne, ↓reduceIte]
          have hG_nn : 0 ≤ ∏ j : Fin n, g j (ξ j) :=
            Finset.prod_nonneg fun j _ ↦ hg_nn j (ξ j)
          have hker_i_nn : 0 ≤ diskPoissonKernelCircle ((r : ℂ) * (ζ i : ℂ)) (ξ i) := by
            rw [diskPoissonKernelCircle_def, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              Circle.norm_coe, mul_one, sq_abs]
            exact div_nonneg (by nlinarith) (sq_nonneg _)
          rw [hprod_eq, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ hG_nn
          exact mul_le_mul (hF_bd ξ) (hi_le ξ hξ) hker_i_nn (by positivity)
        have hAi_meas : MeasurableSet (A i) :=
          (isClosed_le continuous_const ((continuous_apply i).dist continuous_const)).measurableSet
        have hset_le : (∫ ξ in A i, ‖F ξ - F ζ‖ *
              polydiskPoissonKernelCircle n (fun j ↦ (r : ℂ) * (ζ j : ℂ))
                (fun j ↦ (ξ j : sphere (0 : ℂ) 1)) ∂μ) ≤
            ∫ ξ in A i, ((2 * M) * farBound) * ∏ j : Fin n, g j (ξ j) ∂μ :=
          setIntegral_mono_on hintegrand_int.integrableOn
            (hG_int.const_mul _).integrableOn hAi_meas hpt_A
        have huniv_le : (∫ ξ in A i, ((2 * M) * farBound) * ∏ j : Fin n, g j (ξ j) ∂μ) ≤
            ∫ ξ : Fin n → Circle, ((2 * M) * farBound) * ∏ j : Fin n, g j (ξ j) ∂μ :=
          setIntegral_le_integral (hG_int.const_mul _) (Eventually.of_forall fun ξ ↦
            mul_nonneg (mul_nonneg (by positivity) hfarBound_nn)
              (Finset.prod_nonneg fun j _ ↦ hg_nn j (ξ j)))
        have hprod_int : (∫ ξ : Fin n → Circle, ∏ j : Fin n, g j (ξ j) ∂μ) = 1 := by
          have hpi : (∫ ξ : Fin n → Circle, ∏ j : Fin n, g j (ξ j) ∂μ) =
              ∏ j : Fin n, ∫ η : Circle, g j η ∂(uniformSphereMeasure ℂ) := by
            dsimp only [μ]
            rw [torusCircleMeasure_def]
            exact MeasureTheory.integral_fintype_prod_eq_prod
              (E := fun _ : Fin n ↦ sphere (0 : ℂ) 1)
              (μ := fun _ : Fin n ↦ uniformSphereMeasure ℂ) g
          rw [hpi]
          refine Finset.prod_eq_one fun j _ ↦ ?_
          by_cases hj : j = i
          · simp only [g, hj, ↓reduceIte]
            change (∫ _ : sphere (0 : ℂ) 1, (1 : ℝ) ∂uniformSphereMeasure ℂ) = 1
            rw [integral_const, probReal_univ, one_smul]
          · simp only [g, hj, ↓reduceIte]
            have hz_mem : (r : ℂ) * (ζ j : ℂ) ∈ ball (0 : ℂ) 1 := by
              rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                Circle.norm_coe, mul_one]
              exact habs
            have h1D : (∫ η : Circle, diskPoissonKernelCircle ((r : ℂ) * (ζ j : ℂ)) η
                ∂(uniformSphereMeasure ℂ)) = 1 := by
              have h1 := integral_polydiskPoissonKernelCircle_eq_one 1
                (fun _ : Fin 1 ↦ ⟨(r : ℂ) * (ζ j : ℂ), hz_mem⟩)
              simp_rw [polydiskPoissonKernelCircle_def] at h1
              rw [MeasureTheory.integral_fintype_prod_eq_prod
                (f := fun (_ : Fin 1) (η : sphere (0 : ℂ) 1) ↦
                  poissonKernel 0 ((r : ℂ) * (ζ j : ℂ)) (η : ℂ))] at h1
              simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton] at h1
              simp_rw [diskPoissonKernelCircle_eq_poissonKernel]
              exact h1
            exact h1D
        have hconst_int : (∫ ξ : Fin n → Circle, ((2 * M) * farBound) * ∏ j : Fin n, g j (ξ j) ∂μ) =
            (2 * M) * farBound := by
          rw [integral_const_mul, hprod_int, mul_one]
        exact hset_le.trans (huniv_le.trans_eq hconst_int)
      let H : (Fin n → Circle) → ℝ := fun ξ ↦
        ‖F ξ - F ζ‖ * polydiskPoissonKernelCircle n (fun j ↦ (r : ℂ) * (ζ j : ℂ))
          (fun j ↦ (ξ j : sphere (0 : ℂ) 1))
      have hH_nn : ∀ ξ, 0 ≤ H ξ := fun ξ ↦ mul_nonneg (norm_nonneg _)
        (polydiskPoissonKernelCircle_nonneg (mem_polydisk_iff.mp (real_mul_mem_polydisk habs ζ)) _)
      have hAi_meas : ∀ i : Fin n, MeasurableSet (A i) := fun i ↦
        (isClosed_le continuous_const ((continuous_apply i).dist continuous_const)).measurableSet
      have hpt_sum : Sᶜ.indicator H ≤ ∑ i : Fin n, (A i).indicator H := by
        intro ξ
        rw [Finset.sum_apply]
        by_cases hξ : ξ ∈ Sᶜ
        · rw [indicator_of_mem hξ]
          obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hS_sub hξ)
          have hsingle : H ξ = (A i₀).indicator H ξ := (indicator_of_mem hi₀ H).symm
          rw [hsingle]
          exact Finset.single_le_sum (fun j _ ↦ indicator_nonneg (fun y _ ↦ hH_nn y) ξ)
            (Finset.mem_univ i₀)
        · rw [indicator_of_notMem hξ]
          exact Finset.sum_nonneg fun j _ ↦ indicator_nonneg (fun y _ ↦ hH_nn y) ξ
      have hind_int : ∀ i : Fin n, Integrable ((A i).indicator H) μ := fun i ↦
        hintegrand_int.indicator (hAi_meas i)
      have hSc_meas : MeasurableSet Sᶜ := hS_meas.compl
      have hsum_int_and_eq :
          Integrable (fun ξ ↦ ∑ i : Fin n, (A i).indicator H ξ) μ ∧
            (∫ ξ, (∑ i : Fin n, (A i).indicator H ξ) ∂μ) =
              ∑ i : Fin n, ∫ ξ, (A i).indicator H ξ ∂μ := by
        suffices ∀ t : Finset (Fin n),
            Integrable (fun ξ ↦ ∑ i ∈ t, (A i).indicator H ξ) μ ∧
              (∫ ξ, (∑ i ∈ t, (A i).indicator H ξ) ∂μ) =
                ∑ i ∈ t, ∫ ξ, (A i).indicator H ξ ∂μ from this Finset.univ
        intro t
        induction t using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          have h1 : (fun ξ ↦ ∑ i ∈ Finset.cons a s ha, (A i).indicator H ξ) =
              fun ξ ↦ (A a).indicator H ξ + ∑ i ∈ s, (A i).indicator H ξ := by
            ext ξ; exact Finset.sum_cons ha
          rw [h1]
          refine ⟨(hind_int a).add ih.1, ?_⟩
          rw [integral_add (hind_int a) ih.1, ih.2, Finset.sum_cons ha]
      have hpt_sum' : Sᶜ.indicator H ≤ fun ξ ↦ ∑ i : Fin n, (A i).indicator H ξ := by
        intro ξ
        simpa [Finset.sum_apply] using hpt_sum ξ
      calc ∫ ξ in Sᶜ, H ξ ∂μ
          = ∫ ξ, Sᶜ.indicator H ξ ∂μ := (integral_indicator hSc_meas).symm
        _ ≤ ∫ ξ, (∑ i : Fin n, (A i).indicator H ξ) ∂μ :=
            integral_mono (hintegrand_int.indicator hSc_meas) hsum_int_and_eq.1 hpt_sum'
        _ = ∑ i : Fin n, ∫ ξ, (A i).indicator H ξ ∂μ := hsum_int_and_eq.2
        _ = ∑ i : Fin n, ∫ ξ in A i, H ξ ∂μ := by
            refine Finset.sum_congr rfl fun i _ ↦ integral_indicator (hAi_meas i)
        _ ≤ ∑ _i : Fin n, (2 * M) * farBound := Finset.sum_le_sum fun i _ ↦ hA_le i
        _ = (n : ℝ) * ((2 * M) * farBound) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ = (n : ℝ) * (2 * M) * farBound := (mul_assoc _ _ _).symm
    exact add_le_add hnear hfar_term
  have hint_const : Integrable (fun _ : Fin n → Circle ↦
      ε / 2 + (n : ℝ) * (2 * M) * ((1 - r ^ 2) / (r * δ₀ ^ 2))) μ :=
    integrable_const _
  have hmono : (∫ ζ : Fin n → Circle, ‖(polydiskPoissonConvL1 n r f - f) ζ‖ ∂μ) ≤
      ∫ _ : Fin n → Circle, ε / 2 + (n : ℝ) * (2 * M) * ((1 - r ^ 2) / (r * δ₀ ^ 2)) ∂μ :=
    integral_mono_ae ((Lp.memLp _).integrable le_rfl).norm hint_const
      (hae_pt.mono fun ζ hζ ↦ hζ.trans (hinner_le ζ))
  rw [integral_const, probReal_univ, one_smul] at hmono
  exact hmono.trans_lt (by linarith)

/-- Approximate identity on $L^1(\mathbb{T}^n)$ (`Tendsto` form):
`polydiskPoissonConvL1 n r f → f` in $L^1(\mathbb{T}^n)$ as `r → 1⁻`. -/
theorem tendsto_polydiskPoissonConvL1 (n : ℕ) (f : Lp ℂ 1 (torusCircleMeasure n)) :
    Tendsto (fun r : ℝ ↦ polydiskPoissonConvL1 n r f) (𝓝[<] 1) (𝓝 f) := by
  have : (torusCircleMeasure n).WeaklyRegular := weaklyRegular_torusCircleMeasure n
  have hdense : DenseRange (ContinuousMap.toLp 1 (torusCircleMeasure n) ℂ :
      C(Fin n → Circle, ℂ) →L[ℂ] Lp ℂ 1 (torusCircleMeasure n)) :=
    ContinuousMap.toLp_denseRange ℂ (torusCircleMeasure n) ℂ ENNReal.one_ne_top
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨F, hF⟩ := Metric.denseRange_iff.mp hdense f (ε / 3) (by positivity)
  have hF_lim := Metric.tendsto_nhds.mp
    (tendsto_polydiskPoissonConvL1_continuousMap n F) (ε / 3) (by positivity)
  filter_upwards [hF_lim] with r hr
  let g : Lp ℂ 1 (torusCircleMeasure n) := ContinuousMap.toLp 1 (torusCircleMeasure n) ℂ F
  have h1 : ‖polydiskPoissonConvL1 n r f - polydiskPoissonConvL1 n r g‖ ≤ ‖f - g‖ := by
    have hsub : polydiskPoissonConvL1 n r f - polydiskPoissonConvL1 n r g =
        polydiskPoissonConvL1 n r (f - g) := by
      rw [← polydiskPoissonConvCLM_apply, ← polydiskPoissonConvCLM_apply,
        ← polydiskPoissonConvCLM_apply, ← map_sub]
    rw [hsub]
    exact norm_polydiskPoissonConvL1_le n r (f - g)
  rw [dist_eq_norm] at hF hr ⊢
  have htri1 : ‖polydiskPoissonConvL1 n r f - f‖ ≤
      ‖polydiskPoissonConvL1 n r f - polydiskPoissonConvL1 n r g‖ +
        ‖polydiskPoissonConvL1 n r g - f‖ := by
    have heq : polydiskPoissonConvL1 n r f - f =
        (polydiskPoissonConvL1 n r f - polydiskPoissonConvL1 n r g) +
          (polydiskPoissonConvL1 n r g - f) := by abel
    rw [heq]
    exact norm_add_le _ _
  have htri2 : ‖polydiskPoissonConvL1 n r g - f‖ ≤
      ‖polydiskPoissonConvL1 n r g - g‖ + ‖g - f‖ := by
    have heq : polydiskPoissonConvL1 n r g - f =
        (polydiskPoissonConvL1 n r g - g) + (g - f) := by abel
    rw [heq]
    exact norm_add_le _ _
  have hgf : ‖g - f‖ < ε / 3 := by
    rw [norm_sub_rev]
    exact hF
  linarith

/-- Approximate identity on $L^1(\mathbb{T}^n)$ (norm difference form):
`‖polydiskPoissonConvL1 n r f - f‖ → 0` as `r → 1⁻`. -/
theorem tendsto_norm_polydiskPoissonConvL1_sub (n : ℕ) (f : Lp ℂ 1 (torusCircleMeasure n)) :
    Tendsto (fun r : ℝ ↦ ‖polydiskPoissonConvL1 n r f - f‖) (𝓝[<] 1) (𝓝 0) :=
  tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_polydiskPoissonConvL1 n f)

end Papers.arxiv_2511_16489
