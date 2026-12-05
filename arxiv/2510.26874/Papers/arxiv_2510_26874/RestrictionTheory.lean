module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Brunello, Vsevolod Chestnov, Giulio
   Crisanti, Mathieu Giroux, Sid Smith, "Gravitational waveforms from restriction theory and
   rapid-decay homology", arXiv:2510.26874 (v1), https://arxiv.org/abs/2510.26874. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.PowerSeries.Derivative

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Restriction Theory for Pfaffian Systems and the `_2F_1` Worked Example

Formalizes Section 4 (`Sections/Method.tex`) of arXiv:2510.26874v1:
gauge transformation (`Method.tex:50`), Frobenius leading constraints and recursion,
symmetry-relation and integrability
block-triangular restriction,
and the `_2F_1(a, b, c; z)` example (`\label{eq:example_Gauss}`–`\label{eq:example_Pfaffian}`).

## Formalization Notes
- `Method.tex:450`: `(2, 2)` regular-part entry is printed
  as `a + b - c + 1` instead of `a + b - c`, refuted by `hypergeom_omega0_erratum_counterexample`
  and `hypergeom_omega0_erratum_witness`.
-/

namespace Papers.arxiv_2510_26874

open Filter Finset Matrix Polynomial
open scoped Topology

public section

/-! ### 1. Gauge Transformation for Differentiable Pfaffian Systems -/

section GaugeTransformation
variable {ν : ℕ} {𝕜 : Type*}

/-- Gauge-transformed connection `G⁻¹ * (Ω * G - dG)` under `J = G *ᵥ J'`. -/
noncomputable def gaugeTransformedConn [CommRing 𝕜] (G dG Ω : Matrix (Fin ν) (Fin ν) 𝕜) :
    Matrix (Fin ν) (Fin ν) 𝕜 := G⁻¹ * (Ω * G - dG)
theorem gaugeTransformedConn_def [CommRing 𝕜] (G dG Ω : Matrix (Fin ν) (Fin ν) 𝕜) :
    gaugeTransformedConn G dG Ω = G⁻¹ * (Ω * G - dG) := by rfl
@[simp] theorem gaugeTransformedConn_apply [CommRing 𝕜] (G dG Ω : Matrix (Fin ν) (Fin ν) 𝕜)
    (i j : Fin ν) : gaugeTransformedConn G dG Ω i j = (G⁻¹ * (Ω * G - dG)) i j := by rfl

/-- Algebraic relation between `gaugeTransformedConn` at `G = M⁻¹` and `(dM + M * Ω) * M⁻¹`. -/
theorem gaugeTransformedConn_inv_eq [CommRing 𝕜] {M : Matrix (Fin ν) (Fin ν) 𝕜}
    (hM : IsUnit M.det) (dM Ω : Matrix (Fin ν) (Fin ν) 𝕜) :
    gaugeTransformedConn M⁻¹ (-(M⁻¹ * dM * M⁻¹)) Ω = (dM + M * Ω) * M⁻¹ := by
  rw [gaugeTransformedConn_def, Matrix.nonsing_inv_nonsing_inv M hM, sub_neg_eq_add,
    Matrix.mul_add, Matrix.add_mul, add_comm (dM * M⁻¹)]
  simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv M hM, Matrix.one_mul]

open scoped Matrix.Norms.Elementwise

/-- **Gauge transformation for Pfaffian ODEs** (`Method.tex:50`). -/
theorem gauge_transformation_ode [NontriviallyNormedField 𝕜] {J J' : 𝕜 → Fin ν → 𝕜}
    {G Ω : 𝕜 → Matrix (Fin ν) (Fin ν) 𝕜} {dG : Matrix (Fin ν) (Fin ν) 𝕜} {dJ' : Fin ν → 𝕜} {x : 𝕜}
    (hEq : ∀ᶠ t in 𝓝 x, J t = G t *ᵥ J' t) (hG_unit : IsUnit (G x))
    (hJ : HasDerivAt J (Ω x *ᵥ J x) x) (hG : HasDerivAt G dG x) (hJ' : HasDerivAt J' dJ' x) :
    dJ' = gaugeTransformedConn (G x) dG (Ω x) *ᵥ J' x := by
  have hprod : HasDerivAt (fun t ↦ G t *ᵥ J' t) (dG *ᵥ J' x + G x *ᵥ dJ') x := by
    rw [hasDerivAt_pi]; intro i
    have hs := HasDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦
      (hasDerivAt_pi.mp (hasDerivAt_pi.mp hG i) j).mul (hasDerivAt_pi.mp hJ' j)
    exact (hs.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      simp [Matrix.mulVec, dotProduct])).congr_deriv (by
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Finset.sum_add_distrib])
  have hEqx : J x = G x *ᵥ J' x := mem_of_mem_nhds hEq
  have hmul : G x *ᵥ dJ' = (Ω x * G x - dG) *ᵥ J' x := by
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec]; apply eq_sub_of_add_eq'
    simpa only [hEqx] using
      hprod.unique (hJ.congr_of_eventuallyEq (Eventually.mono hEq fun _ h ↦ h.symm))
  rw [show dJ' = (G x)⁻¹ *ᵥ (G x *ᵥ dJ') by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det (G x)).mp hG_unit), Matrix.one_mulVec], hmul,
    gaugeTransformedConn_def, Matrix.mulVec_mulVec]

/-- Derivative formulation of `gauge_transformation_ode`. -/
theorem hasDerivAt_gauge_transformed_ode [NontriviallyNormedField 𝕜] {J J' : 𝕜 → Fin ν → 𝕜}
    {G Ω : 𝕜 → Matrix (Fin ν) (Fin ν) 𝕜} {dG : Matrix (Fin ν) (Fin ν) 𝕜} {dJ' : Fin ν → 𝕜} {x : 𝕜}
    (hEq : ∀ᶠ t in 𝓝 x, J t = G t *ᵥ J' t) (hG_unit : IsUnit (G x))
    (hJ : HasDerivAt J (Ω x *ᵥ J x) x) (hG : HasDerivAt G dG x) (hJ' : HasDerivAt J' dJ' x) :
    HasDerivAt J' (gaugeTransformedConn (G x) dG (Ω x) *ᵥ J' x) x :=
  (gauge_transformation_ode hEq hG_unit hJ hG hJ') ▸ hJ'

end GaugeTransformation

/-! ### 2. Frobenius Leading Constraint and Higher-Order Recursion -/

section FrobeniusTheory

/-- Witness that `𝓝[Complex.slitPlane] (0 : ℂ)` is non-trivial (`NeBot`). -/
theorem neBot_nhdsWithin_slitPlane : (𝓝[Complex.slitPlane] (0 : ℂ)).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.mp (Metric.mem_closure_iff.mpr fun ε hε ↦ ?_)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  refine ⟨((1 / ((n : ℝ) + 1) : ℝ) : ℂ), Or.inl (by rw [Complex.ofReal_re]; exact hpos), ?_⟩
  simpa only [dist_zero_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos] using hn

private lemma tendsto_matrix_mulVec_of_tendsto {ν : ℕ} {α : Type*} {l : Filter α}
    {A : α → Matrix (Fin ν) (Fin ν) ℂ} {A₀ : Matrix (Fin ν) (Fin ν) ℂ} {v : α → Fin ν → ℂ}
    {v₀ : Fin ν → ℂ} (hA : Tendsto A l (𝓝 A₀)) (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun z ↦ A z *ᵥ v z) l (𝓝 (A₀ *ᵥ v₀)) := by
  rw [tendsto_pi_nhds]; intro i; simp only [Matrix.mulVec, dotProduct]
  exact tendsto_finsetSum _ fun j _ ↦
    ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hA) i)) j).mul ((tendsto_pi_nhds.mp hv) j)

/-- **Analytic Frobenius leading constraint** (`Method.tex:137-152`). -/
theorem frobenius_leading_constraint_tendsto {ν : ℕ} {lam : ℂ} {J₀ r₀ : Fin ν → ℂ}
    {Ω₁_res Ω₁₀ : Matrix (Fin ν) (Fin ν) ℂ} {Ω₁ Ω₁_reg : ℂ → Matrix (Fin ν) (Fin ν) ℂ}
    {J dJ rem drem : ℂ → Fin ν → ℂ}
    (hΩ : ∀ᶠ z in 𝓝[Complex.slitPlane] 0, Ω₁ z = z⁻¹ • Ω₁_res + Ω₁_reg z)
    (hΩ_reg : Tendsto Ω₁_reg (𝓝[Complex.slitPlane] 0) (𝓝 Ω₁₀))
    (hJ : ∀ᶠ z in 𝓝[Complex.slitPlane] 0, J z = z ^ lam • (J₀ + z • rem z))
    (hdJ : ∀ᶠ z in 𝓝[Complex.slitPlane] 0, HasDerivAt J (dJ z) z)
    (hdrem : ∀ᶠ z in 𝓝[Complex.slitPlane] 0, HasDerivAt rem (drem z) z)
    (hrem_lim : Tendsto rem (𝓝[Complex.slitPlane] 0) (𝓝 r₀))
    (hdrem_lim : Tendsto (fun z ↦ z • drem z) (𝓝[Complex.slitPlane] 0) (𝓝 0))
    (hode : Tendsto (fun z ↦ (z ^ lam)⁻¹ • (z • (dJ z - Ω₁ z *ᵥ J z)))
      (𝓝[Complex.slitPlane] 0) (𝓝 0)) : (lam • 1 - Ω₁_res) *ᵥ J₀ = 0 := by
  have := neBot_nhdsWithin_slitPlane
  have hJ_nhd : ∀ᶠ z in 𝓝[Complex.slitPlane] 0, J =ᶠ[𝓝 z] fun w ↦ w ^ lam • (J₀ + w • rem w) := by
    rw [eventually_nhdsWithin_iff] at hJ ⊢; rcases mem_nhds_iff.mp hJ with ⟨U, hU, hUo, h0U⟩
    exact mem_nhds_iff.mpr ⟨U, fun z hz hzs ↦ Filter.eventuallyEq_iff_exists_mem.mpr ⟨U ∩
      Complex.slitPlane, (hUo.inter Complex.isOpen_slitPlane).mem_nhds ⟨hz, hzs⟩,
      fun _ hw ↦ hU hw.1 hw.2⟩, hUo, h0U⟩
  have hev_eq : ∀ᶠ z in 𝓝[Complex.slitPlane] 0, (z ^ lam)⁻¹ • (z • (dJ z - Ω₁ z *ᵥ J z)) =
      (lam • (J₀ + z • rem z) + (z • rem z + z • (z • drem z))) -
        (Ω₁_res *ᵥ (J₀ + z • rem z) + z • (Ω₁_reg z *ᵥ (J₀ + z • rem z))) := by
    filter_upwards [self_mem_nhdsWithin, hΩ, hJ, hJ_nhd, hdJ, hdrem] with
        z hzs hΩz hJz hJnz hdJz hdremz
    have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hzs
    have hp1 : (z ^ lam)⁻¹ * z ^ lam = 1 :=
      inv_mul_cancel₀ (Complex.cpow_ne_zero_iff.mpr (Or.inl hz0))
    have hp2 : (z ^ lam)⁻¹ * (z * z ^ (lam - 1)) = 1 := by
      rw [show z * z ^ (lam - 1) = z ^ lam from by
        simpa [Complex.cpow_one, add_sub_cancel] using (Complex.cpow_add 1 (lam - 1) hz0).symm, hp1]
    have hdJ_val : dJ z =
        z ^ lam • (z • drem z + rem z) + (lam * z ^ (lam - 1)) • (J₀ + z • rem z) :=
      (hdJz.congr_of_eventuallyEq hJnz.symm).unique (((Complex.hasStrictDerivAt_cpow_const
        hzs).hasDerivAt).smul (hasDerivAt_pi.mpr fun i ↦ (((hasDerivAt_id z).mul
          (hasDerivAt_pi.mp hdremz i)).const_add (J₀ i)).congr_deriv (by dsimp; ring)))
    rw [smul_sub, smul_sub]; congr 1 <;> ext i
    · simp only [hdJ_val, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      linear_combination (z * (z * drem z i + rem z i)) * hp1 + (lam * (J₀ i + z * rem z i)) * hp2
    · simp only [hΩz, hJz, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (z * (z⁻¹ * (Ω₁_res *ᵥ (J₀ + z • rem z)) i +
        (Ω₁_reg z *ᵥ (J₀ + z • rem z)) i)) * hp1 + (Ω₁_res *ᵥ (J₀ + z • rem z)) i *
        mul_inv_cancel₀ hz0
  have hid : Tendsto (fun z : ℂ ↦ z) (𝓝[Complex.slitPlane] 0) (𝓝 0) :=
    continuousWithinAt_id.tendsto
  have hrem0 : Tendsto (fun z ↦ J₀ + z • rem z) (𝓝[Complex.slitPlane] 0) (𝓝 J₀) := by
    simpa only [zero_smul, add_zero] using tendsto_const_nhds.add (hid.smul hrem_lim)
  simpa only [zero_smul, add_zero, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using
    tendsto_nhds_unique (((((tendsto_const_nhds (x := lam)).smul hrem0).add ((hid.smul hrem_lim).add
      (hid.smul hdrem_lim))).sub ((tendsto_matrix_mulVec_of_tendsto tendsto_const_nhds hrem0).add
      (hid.smul (tendsto_matrix_mulVec_of_tendsto hΩ_reg hrem0)))).congr'
      (hev_eq.mono fun _ h ↦ h.symm)) hode

variable {ν : ℕ} {𝕜 : Type*}

/-- Embed a vector sequence `J : ℕ → Fin ν → 𝕜` as formal power series. -/
noncomputable def seriesOfSeq (J : ℕ → Fin ν → 𝕜) : Fin ν → PowerSeries 𝕜 :=
  fun i ↦ PowerSeries.mk fun k ↦ J k i
@[simp] theorem coeff_seriesOfSeq [Semiring 𝕜] (J : ℕ → Fin ν → 𝕜) (k : ℕ) (i : Fin ν) :
    PowerSeries.coeff k (seriesOfSeq J i) = J k i := by simp [seriesOfSeq]
/-- Embed a matrix sequence `A : ℕ → Matrix (Fin ν) (Fin ν) 𝕜` into formal power series. -/
noncomputable def matrixSeriesOfSeq (A : ℕ → Matrix (Fin ν) (Fin ν) 𝕜) :
    Matrix (Fin ν) (Fin ν) (PowerSeries 𝕜) := Matrix.of fun i j ↦ PowerSeries.mk fun k ↦ A k i j
@[simp] theorem coeff_matrixSeriesOfSeq [Semiring 𝕜] (A : ℕ → Matrix (Fin ν) (Fin ν) 𝕜)
    (k : ℕ) (i j : Fin ν) : PowerSeries.coeff k (matrixSeriesOfSeq A i j) = A k i j := by
  simp [matrixSeriesOfSeq]
/-- **Formal Frobenius ODE system** (`Method.tex:146-151, 281-302`). -/
def FormalFrobeniusSystem [CommRing 𝕜] (lam : 𝕜) (Ω₁_res : Matrix (Fin ν) (Fin ν) 𝕜)
    (Ω₁_reg : Matrix (Fin ν) (Fin ν) (PowerSeries 𝕜)) (J : Fin ν → PowerSeries 𝕜) : Prop :=
  lam • J + (PowerSeries.X : PowerSeries 𝕜) • (fun i ↦ PowerSeries.derivative (J i)) =
    (Ω₁_res.map PowerSeries.C + (PowerSeries.X : PowerSeries 𝕜) • Ω₁_reg) *ᵥ J
theorem formalFrobeniusSystem_def [CommRing 𝕜] (lam : 𝕜) (Ω₁_res : Matrix (Fin ν) (Fin ν) 𝕜)
    (Ω₁_reg : Matrix (Fin ν) (Fin ν) (PowerSeries 𝕜)) (J : Fin ν → PowerSeries 𝕜) :
    FormalFrobeniusSystem lam Ω₁_res Ω₁_reg J ↔
      lam • J + (PowerSeries.X : PowerSeries 𝕜) • (fun i ↦ PowerSeries.derivative (J i)) =
        (Ω₁_res.map PowerSeries.C + (PowerSeries.X : PowerSeries 𝕜) • Ω₁_reg) *ᵥ J := by rfl

section
variable [CommRing 𝕜]

private lemma coeff_zero_frobenius_rhs (Ω₁_res : Matrix (Fin ν) (Fin ν) 𝕜)
    (Ω₁_reg : Matrix (Fin ν) (Fin ν) (PowerSeries 𝕜)) (J : Fin ν → PowerSeries 𝕜) (i : Fin ν) :
    PowerSeries.coeff 0 (((Ω₁_res.map PowerSeries.C + (PowerSeries.X : PowerSeries 𝕜) • Ω₁_reg)
      *ᵥ J) i) = (Ω₁_res *ᵥ fun j ↦ PowerSeries.constantCoeff (J j)) i := by
  simp [Matrix.mulVec, dotProduct]

private lemma coeff_succ_frobenius_eq_iff (lam : 𝕜) (Ω₁_res : Matrix (Fin ν) (Fin ν) 𝕜)
    (Ω₁_reg : ℕ → Matrix (Fin ν) (Fin ν) 𝕜) (J : ℕ → Fin ν → 𝕜) (k : ℕ) (i : Fin ν) :
    PowerSeries.coeff (k + 1) ((lam • seriesOfSeq J + (PowerSeries.X : PowerSeries 𝕜) •
        (fun j ↦ PowerSeries.derivative (seriesOfSeq J j))) i) = PowerSeries.coeff (k + 1)
        (((Ω₁_res.map PowerSeries.C + (PowerSeries.X : PowerSeries 𝕜) • matrixSeriesOfSeq Ω₁_reg)
          *ᵥ seriesOfSeq J) i) ↔ ((((k : 𝕜) + 1 + lam) • 1 - Ω₁_res) *ᵥ J (k + 1)) i =
        (∑ m ∈ Finset.range (k + 1), Ω₁_reg m *ᵥ J (k - m)) i := by
  have hrhs : PowerSeries.coeff (k + 1) (((Ω₁_res.map PowerSeries.C + (PowerSeries.X :
      PowerSeries 𝕜) • matrixSeriesOfSeq Ω₁_reg) *ᵥ seriesOfSeq J) i) = (Ω₁_res *ᵥ J (k + 1)) i +
      (∑ m ∈ Finset.range (k + 1), Ω₁_reg m *ᵥ J (k - m)) i := by
    simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply,
      smul_eq_mul, add_mul, map_sum, map_add, PowerSeries.coeff_C_mul, _root_.mul_assoc,
      PowerSeries.coeff_succ_X_mul, Finset.sum_add_distrib, Finset.sum_apply, coeff_seriesOfSeq]
    congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun m n ↦
      PowerSeries.coeff m (matrixSeriesOfSeq Ω₁_reg i x) * PowerSeries.coeff n (seriesOfSeq J x))]
    simp
  simp only [Pi.add_apply, Pi.smul_apply, map_add, PowerSeries.coeff_smul, smul_eq_mul,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, coeff_seriesOfSeq,
    Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply]
  rw [hrhs]; exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-- **Leading-order Frobenius constraint (formal power series)** (`Method.tex:146-151`). -/
theorem frobenius_leading_constraint_formal {lam : 𝕜} {Ω₁_res : Matrix (Fin ν) (Fin ν) 𝕜}
    {Ω₁_reg : Matrix (Fin ν) (Fin ν) (PowerSeries 𝕜)} {J : Fin ν → PowerSeries 𝕜}
    (hsys : FormalFrobeniusSystem lam Ω₁_res Ω₁_reg J) :
    (lam • 1 - Ω₁_res) *ᵥ (fun i ↦ PowerSeries.constantCoeff (J i)) = 0 := by
  ext i; have h0 := congrArg (fun v : Fin ν → PowerSeries 𝕜 ↦ PowerSeries.coeff 0 (v i)) hsys
  simp only [Pi.add_apply, Pi.smul_apply, map_add, PowerSeries.coeff_smul, smul_eq_mul,
    PowerSeries.coeff_zero_X_mul, add_zero, coeff_zero_frobenius_rhs] at h0
  simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero,
    PowerSeries.coeff_zero_eq_constantCoeff] using h0

/-- Equivalence between `FormalFrobeniusSystem` on sequences and leading + recursive laws. -/
theorem formalFrobeniusSystem_iff_seq (lam : 𝕜) (Ω₁_res : Matrix (Fin ν) (Fin ν) 𝕜)
    (Ω₁_reg : ℕ → Matrix (Fin ν) (Fin ν) 𝕜) (J : ℕ → Fin ν → 𝕜) :
    FormalFrobeniusSystem lam Ω₁_res (matrixSeriesOfSeq Ω₁_reg) (seriesOfSeq J) ↔
      (lam • 1 - Ω₁_res) *ᵥ J 0 = 0 ∧ ∀ k : ℕ, (((k : 𝕜) + 1 + lam) • 1 - Ω₁_res) *ᵥ
        J (k + 1) = ∑ m ∈ Finset.range (k + 1), Ω₁_reg m *ᵥ J (k - m) := by
  refine ⟨fun h ↦ ⟨by simpa [seriesOfSeq] using frobenius_leading_constraint_formal h, fun k ↦
      funext fun i ↦ (coeff_succ_frobenius_eq_iff lam Ω₁_res Ω₁_reg J k i).mp
        (congrArg (fun v : Fin ν → PowerSeries 𝕜 ↦ PowerSeries.coeff (k + 1) (v i)) h)⟩,
    fun ⟨h0, hk⟩ ↦ funext fun i ↦ PowerSeries.ext fun n ↦ ?_⟩
  cases n with
  | zero =>
    simp only [Pi.add_apply, Pi.smul_apply, map_add, PowerSeries.coeff_smul, smul_eq_mul,
      PowerSeries.coeff_zero_X_mul, add_zero, coeff_seriesOfSeq]; rw [coeff_zero_frobenius_rhs]
    simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply] using congrFun h0 i
  | succ k => exact (coeff_succ_frobenius_eq_iff lam Ω₁_res Ω₁_reg J k i).mpr (congrFun (hk k) i)

/-- Sequence specialization of `frobenius_leading_constraint_formal`. -/
theorem frobenius_leading_constraint_seq {lam : 𝕜} {Ω₁_res : Matrix (Fin ν) (Fin ν) 𝕜}
    {Ω₁_reg : ℕ → Matrix (Fin ν) (Fin ν) 𝕜} {J : ℕ → Fin ν → 𝕜} (hsys : FormalFrobeniusSystem lam
      Ω₁_res (matrixSeriesOfSeq Ω₁_reg) (seriesOfSeq J)) : (lam • 1 - Ω₁_res) *ᵥ J 0 = 0 :=
  ((formalFrobeniusSystem_iff_seq lam Ω₁_res Ω₁_reg J).mp hsys).1
/-- **Higher-order Frobenius recursion** (`Method.tex:299-315`). -/
theorem frobenius_recursion_relation {lam : 𝕜} {Ω₁_res : Matrix (Fin ν) (Fin ν) 𝕜}
    {Ω₁_reg : ℕ → Matrix (Fin ν) (Fin ν) 𝕜} {J : ℕ → Fin ν → 𝕜} (hsys : FormalFrobeniusSystem lam
      Ω₁_res (matrixSeriesOfSeq Ω₁_reg) (seriesOfSeq J)) (k : ℕ) : (((k : 𝕜) + 1 + lam) • 1 -
        Ω₁_res) *ᵥ J (k + 1) = ∑ m ∈ Finset.range (k + 1), Ω₁_reg m *ᵥ J (k - m) :=
  ((formalFrobeniusSystem_iff_seq lam Ω₁_res Ω₁_reg J).mp hsys).2 k
/-- Inverted form of `frobenius_recursion_relation` (`Method.tex:308-314`). -/
theorem frobenius_recursion_solve {lam : 𝕜} {Ω₁_res : Matrix (Fin ν) (Fin ν) 𝕜}
    {Ω₁_reg : ℕ → Matrix (Fin ν) (Fin ν) 𝕜} {J : ℕ → Fin ν → 𝕜}
    (hsys : FormalFrobeniusSystem lam Ω₁_res (matrixSeriesOfSeq Ω₁_reg) (seriesOfSeq J)) (k : ℕ)
    (hinv : IsUnit (((k : 𝕜) + 1 + lam) • 1 - Ω₁_res).det) : J (k + 1) = (((k : 𝕜) + 1 + lam) •
      1 - Ω₁_res)⁻¹ *ᵥ ∑ m ∈ Finset.range (k + 1), Ω₁_reg m *ᵥ J (k - m) := by
  rw [← frobenius_recursion_relation hsys k, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hinv,
    Matrix.one_mulVec]
end

end FrobeniusTheory

/-! ### 3. Symmetry-Relation and Integrability Block-Triangular Restriction -/

section RestrictionTheorem
variable {N r : ℕ} {𝕜 : Type*}

/-- Bottom `r` rows of an `(N + r) × (N + r)` matrix. -/
def bottomRows (M : Matrix (Fin (N + r)) (Fin (N + r)) 𝕜) : Matrix (Fin r) (Fin (N + r)) 𝕜 :=
  Matrix.of fun a j ↦ M (Fin.natAdd N a) j
@[simp] theorem bottomRows_apply (M : Matrix (Fin (N + r)) (Fin (N + r)) 𝕜) (a : Fin r)
    (j : Fin (N + r)) : bottomRows M a j = M (Fin.natAdd N a) j := by rfl
/-- Top-left `N × N` subsystem block of an `(N + r) × (N + r)` matrix. -/
def topLeftBlock (W : Matrix (Fin (N + r)) (Fin (N + r)) 𝕜) : Matrix (Fin N) (Fin N) 𝕜 :=
  Matrix.of fun i j ↦ W (Fin.castAdd r i) (Fin.castAdd r j)
@[simp] theorem topLeftBlock_apply (W : Matrix (Fin (N + r)) (Fin (N + r)) 𝕜) (i j : Fin N) :
    topLeftBlock W i j = W (Fin.castAdd r i) (Fin.castAdd r j) := by rfl
/-- Top `N` coordinates of an `(N + r)`-vector. -/
def topVec (F : Fin (N + r) → 𝕜) : Fin N → 𝕜 := fun i ↦ F (Fin.castAdd r i)
@[simp] theorem topVec_apply (F : Fin (N + r) → 𝕜) (i : Fin N) :
    topVec F i = F (Fin.castAdd r i) := by rfl

section
variable [CommRing 𝕜]

private lemma mulVec_bottom_eq_zero_of_lowerLeft_zero {W : Matrix (Fin (N + r)) (Fin (N + r)) 𝕜}
    (hW : ∀ a : Fin r, ∀ b : Fin N, W (Fin.natAdd N a) (Fin.castAdd r b) = 0)
    {F : Fin (N + r) → 𝕜} (hF : ∀ a : Fin r, F (Fin.natAdd N a) = 0) (a : Fin r) :
    (W *ᵥ F) (Fin.natAdd N a) = 0 := by
  rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_add]; simp [hW a, hF]
private lemma topVec_mulVec_of_bottom_eq_zero (W : Matrix (Fin (N + r)) (Fin (N + r)) 𝕜)
    {F : Fin (N + r) → 𝕜} (hF : ∀ a : Fin r, F (Fin.natAdd N a) = 0) :
    topVec (W *ᵥ F) = topLeftBlock W *ᵥ topVec F := by
  ext i; rw [topVec_apply, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_add, Matrix.mulVec_apply_eq_sum]
  simp [hF]

section
variable {M dM Ωᵢ₀ : Matrix (Fin (N + r)) (Fin (N + r)) 𝕜}
  {R dR : Matrix (Fin r) (Fin (N + r)) 𝕜}

/-- **Symmetry-relation block-triangular restriction** (`Method.tex:320-363`). -/
theorem symmetry_relation_lowerLeft_zero (hM_inv : IsUnit M.det) (hM_bot : bottomRows M = R)
    (hdM_bot : bottomRows dM = dR) (hsym : ∀ v, R *ᵥ v = 0 → (dR + R * Ωᵢ₀) *ᵥ v = 0)
    (a : Fin r) (b : Fin N) : ((dM + M * Ωᵢ₀) * M⁻¹) (Fin.natAdd N a) (Fin.castAdd r b) = 0 := by
  let v : Fin (N + r) → 𝕜 := M⁻¹ *ᵥ Pi.single (Fin.castAdd r b) 1
  have hRv : R *ᵥ v = 0 := by
    ext c; rw [show (R *ᵥ v) c = (M *ᵥ v) (Fin.natAdd N c) by
      simp [Matrix.mulVec, dotProduct, ← hM_bot], show M *ᵥ v = Pi.single (Fin.castAdd r b) 1 by
      dsimp only [v]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM_inv, Matrix.one_mulVec]]
    simp [show Fin.natAdd N c ≠ Fin.castAdd r b from fun h ↦ by
      have hv := congrArg Fin.val h; simp only [Fin.val_natAdd, Fin.val_castAdd] at hv; omega]
  rw [show ((dM + M * Ωᵢ₀) * M⁻¹) (Fin.natAdd N a) (Fin.castAdd r b) = ((dM + M * Ωᵢ₀) *ᵥ v)
      (Fin.natAdd N a) by dsimp only [v]; rw [Matrix.mulVec_mulVec]; simp [Matrix.mulVec_single],
    show ((dM + M * Ωᵢ₀) *ᵥ v) (Fin.natAdd N a) = ((dR + R * Ωᵢ₀) *ᵥ v) a by
      simp only [Matrix.add_mulVec, Pi.add_apply]
      congr 1 <;> simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, ← hdM_bot, ← hM_bot],
    show ((dR + R * Ωᵢ₀) *ᵥ v) a = 0 by simpa using congrFun (hsym v hRv) a]

/-- Subspace invariance under symmetry-relation restriction (`Method.tex:356-363`). -/
theorem symmetry_relation_subspace_invariant (hM_inv : IsUnit M.det) (hM_bot : bottomRows M = R)
    (hdM_bot : bottomRows dM = dR) (hsym : ∀ v, R *ᵥ v = 0 → (dR + R * Ωᵢ₀) *ᵥ v = 0)
    {F : Fin (N + r) → 𝕜} (hF : ∀ a : Fin r, F (Fin.natAdd N a) = 0) (a : Fin r) :
    (((dM + M * Ωᵢ₀) * M⁻¹) *ᵥ F) (Fin.natAdd N a) = 0 :=
  mulVec_bottom_eq_zero_of_lowerLeft_zero
    (symmetry_relation_lowerLeft_zero hM_inv hM_bot hdM_bot hsym) hF a
end

/-- Restricted `N × N` subsystem action on `{F | ∀ a, F (Fin.natAdd N a) = 0}`. -/
theorem symmetry_relation_subsystem_eq (M dM Ωᵢ₀ : Matrix (Fin (N + r)) (Fin (N + r)) 𝕜)
    {F : Fin (N + r) → 𝕜} (hF : ∀ a : Fin r, F (Fin.natAdd N a) = 0) :
    topVec (((dM + M * Ωᵢ₀) * M⁻¹) *ᵥ F) = topLeftBlock ((dM + M * Ωᵢ₀) * M⁻¹) *ᵥ topVec F :=
  topVec_mulVec_of_bottom_eq_zero ((dM + M * Ωᵢ₀) * M⁻¹) hF

/-- **Integrability identity**: `dΩ₁_res + [Ω₁_res, Ωᵢ₀] = 0` yields
`dR + R * Ωᵢ₀ = (dC + C * Ωᵢ₀) * (λ • 1 - Ω₁_res)`. -/
theorem integrability_constraint_preserved {ν : ℕ} {lam : 𝕜}
    {Ω₁_res dΩ₁_res Ωᵢ₀ : Matrix (Fin ν) (Fin ν) 𝕜} {R dR C dC : Matrix (Fin r) (Fin ν) 𝕜}
    (hR : R = C * (lam • 1 - Ω₁_res)) (hdR : dR = dC * (lam • 1 - Ω₁_res) - C * dΩ₁_res)
    (hint : dΩ₁_res + (Ω₁_res * Ωᵢ₀ - Ωᵢ₀ * Ω₁_res) = 0) :
    dR + R * Ωᵢ₀ = (dC + C * Ωᵢ₀) * (lam • 1 - Ω₁_res) := by
  rw [hR, hdR, eq_neg_of_add_eq_zero_left hint, neg_sub]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.mul_assoc, smul_add]; abel

section
variable {lam : 𝕜} {M dM Ω₁_res dΩ₁_res Ωᵢ₀ : Matrix (Fin (N + r)) (Fin (N + r)) 𝕜}
  {R dR C dC : Matrix (Fin r) (Fin (N + r)) 𝕜}

/-- **Integrability and eigenspace block-triangular restriction theorem** (`Method.tex:183-267`). -/
theorem eigenspace_restriction_lowerLeft_zero (hM_inv : IsUnit M.det) (hM_bot : bottomRows M = R)
    (hdM_bot : bottomRows dM = dR) (hR : R = C * (lam • 1 - Ω₁_res))
    (hdR : dR = dC * (lam • 1 - Ω₁_res) - C * dΩ₁_res) (hker : ∀ v, R *ᵥ v = 0 ↔
      (lam • 1 - Ω₁_res) *ᵥ v = 0) (hint : dΩ₁_res + (Ω₁_res * Ωᵢ₀ - Ωᵢ₀ * Ω₁_res) = 0)
    (a : Fin r) (b : Fin N) : ((dM + M * Ωᵢ₀) * M⁻¹) (Fin.natAdd N a) (Fin.castAdd r b) = 0 := by
  refine symmetry_relation_lowerLeft_zero hM_inv hM_bot hdM_bot (fun v hv ↦ ?_) a b
  rw [integrability_constraint_preserved hR hdR hint, ← Matrix.mulVec_mulVec, (hker v).mp hv,
    Matrix.mulVec_zero]

/-- **Subsystem reduction and inversion** (`Method.tex:211-267`). -/
theorem eigenspace_restriction_subsystem (hM_inv : IsUnit M.det) (hM_bot : bottomRows M = R)
    (hdM_bot : bottomRows dM = dR) (hR : R = C * (lam • 1 - Ω₁_res))
    (hdR : dR = dC * (lam • 1 - Ω₁_res) - C * dΩ₁_res) (hker : ∀ v, R *ᵥ v = 0 ↔
      (lam • 1 - Ω₁_res) *ᵥ v = 0) (hint : dΩ₁_res + (Ω₁_res * Ωᵢ₀ - Ωᵢ₀ * Ω₁_res) = 0)
    {J₀ : Fin (N + r) → 𝕜} (hJ₀ : (lam • 1 - Ω₁_res) *ᵥ J₀ = 0) : let F₀ := M *ᵥ J₀
    (∀ a : Fin r, F₀ (Fin.natAdd N a) = 0) ∧
      (∀ a : Fin r, (((dM + M * Ωᵢ₀) * M⁻¹) *ᵥ F₀) (Fin.natAdd N a) = 0) ∧
      topVec (((dM + M * Ωᵢ₀) * M⁻¹) *ᵥ F₀) =
        topLeftBlock ((dM + M * Ωᵢ₀) * M⁻¹) *ᵥ topVec F₀ ∧ M⁻¹ *ᵥ F₀ = J₀ := by
  intro F₀
  have hF₀ : ∀ a : Fin r, F₀ (Fin.natAdd N a) = 0 := fun a ↦ by
    rw [show F₀ (Fin.natAdd N a) = (R *ᵥ J₀) a by simp [F₀, Matrix.mulVec, dotProduct, ← hM_bot],
      (hker J₀).mpr hJ₀, Pi.zero_apply]
  refine ⟨hF₀, fun a ↦ mulVec_bottom_eq_zero_of_lowerLeft_zero
      (eigenspace_restriction_lowerLeft_zero hM_inv hM_bot hdM_bot hR hdR hker hint) hF₀ a,
    topVec_mulVec_of_bottom_eq_zero ((dM + M * Ωᵢ₀) * M⁻¹) hF₀, ?_⟩
  dsimp only [F₀]; rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM_inv, Matrix.one_mulVec]
end
end

end RestrictionTheorem

/-! ### 4. Univariate `_2F_1(a, b, c; z)` Worked Example -/

section HypergeometricExample
variable {𝕜 : Type*}

/-- State vector `![₂F₁(a, b, c; z), (1 - z) * ∂_z ₂F₁(a, b, c; z)]` (`Method.tex:401-405`). -/
noncomputable def hypergeomVec [RCLike 𝕜] (a b c z : 𝕜) : Fin 2 → 𝕜 :=
  ![ordinaryHypergeometric a b c z, (1 - z) * deriv (ordinaryHypergeometric a b c) z]
theorem hypergeomVec_def [RCLike 𝕜] (a b c z : 𝕜) : hypergeomVec a b c z =
    ![ordinaryHypergeometric a b c z, (1 - z) * deriv (ordinaryHypergeometric a b c) z] := by rfl
/-- Residue matrix `Ω_z^{(-1)} = !![0, 0; a * b, -c]` (`Method.tex:415-420`). -/
def hypergeomRes [Ring 𝕜] (a b c : 𝕜) : Matrix (Fin 2) (Fin 2) 𝕜 := !![0, 0; a * b, -c]
theorem hypergeomRes_def [Ring 𝕜] (a b c : 𝕜) : hypergeomRes a b c = !![0, 0; a * b, -c] := by rfl
/-- Regular-part matrix `Ω_z^{(m)} = !![0, 1; 0, a + b - c]` (`Method.tex:423-427`). -/
def hypergeomReg [Ring 𝕜] (a b c : 𝕜) : Matrix (Fin 2) (Fin 2) 𝕜 := !![0, 1; 0, a + b - c]
theorem hypergeomReg_def [Ring 𝕜] (a b c : 𝕜) :
    hypergeomReg a b c = !![0, 1; 0, a + b - c] := by rfl
/-- Pfaffian connection `Ω_z` for `_2F_1(a, b, c; z)` (`Method.tex:415-429`). -/
noncomputable def hypergeomConn [Field 𝕜] (a b c z : 𝕜) : Matrix (Fin 2) (Fin 2) 𝕜 :=
  z⁻¹ • !![0, 0; a * b, -c] + (1 - z)⁻¹ • !![0, 1; 0, a + b - c]
theorem hypergeomConn_def [Field 𝕜] (a b c z : 𝕜) :
    hypergeomConn a b c z = z⁻¹ • hypergeomRes a b c + (1 - z)⁻¹ • hypergeomReg a b c := by rfl

private lemma hc_succ [Field 𝕜] {c : 𝕜} (hc : ∀ n : ℕ, c + n ≠ 0) :
    ∀ n : ℕ, (c + 1) + n ≠ 0 := fun n ↦ by
  simpa [add_assoc, Nat.cast_succ, add_comm (1 : 𝕜)] using hc (n + 1)

private lemma deriv_ordinaryHypergeometric_eventuallyEq [RCLike 𝕜] (a b : 𝕜) {c : 𝕜}
    (hc : ∀ n : ℕ, c + n ≠ 0) {z : 𝕜} (hz : ‖z‖ < 1) : deriv (ordinaryHypergeometric a b c) =ᶠ[𝓝 z]
      fun w ↦ a * b / c * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) w := by
  filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with w hw
  exact deriv_ordinaryHypergeometric a b hc (mem_ball_zero_iff.mp hw)

private lemma hasDerivAt_deriv_ordinaryHypergeometric [RCLike 𝕜] (a b : 𝕜) {c : 𝕜}
    (hc : ∀ n : ℕ, c + n ≠ 0) {z : 𝕜} (hz : ‖z‖ < 1) :
    HasDerivAt (deriv (ordinaryHypergeometric a b c))
      (deriv (deriv (ordinaryHypergeometric a b c)) z) z := by
  have hd2 := ((hasDerivAt_ordinaryHypergeometric (a + 1) (b + 1) (hc_succ hc) hz).const_mul
    (a * b / c)).congr_of_eventuallyEq (deriv_ordinaryHypergeometric_eventuallyEq a b hc hz)
  simpa only [hd2.deriv] using hd2

/-- **Pfaffian differential equation for `_2F_1`** (`Method.tex:401-430`). -/
theorem hasDerivAt_hypergeomVec [RCLike 𝕜] (a b : 𝕜) {c z : 𝕜} (hc : ∀ n : ℕ, c + n ≠ 0)
    (hz : ‖z‖ < 1) (hz0 : z ≠ 0) :
    HasDerivAt (hypergeomVec a b c) (hypergeomConn a b c z *ᵥ hypergeomVec a b c z) z := by
  have h1z : (1 : 𝕜) - z ≠ 0 := fun h ↦ by
    rw [(sub_eq_zero.mp h).symm, norm_one] at hz; exact lt_irrefl (1 : ℝ) hz
  have hy1 := hasDerivAt_ordinaryHypergeometric a b hc hz
  have hprod := ((hasDerivAt_const z (1 : 𝕜)).sub (hasDerivAt_id z)).mul
    (hasDerivAt_deriv_ordinaryHypergeometric a b hc hz)
  rw [hasDerivAt_pi]; refine Fin.forall_fin_two.mpr ⟨hy1.congr_deriv ?_, hprod.congr_deriv ?_⟩
  · simp [hypergeomConn, hypergeomVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      inv_mul_cancel_left₀ h1z, hy1.deriv]
  · rw [show (hypergeomConn a b c z *ᵥ hypergeomVec a b c z) 1 = z⁻¹ * (a * b) *
        ordinaryHypergeometric a b c z + (z⁻¹ * (-c) + (1 - z)⁻¹ * (a + b - c)) * ((1 - z) *
          deriv (ordinaryHypergeometric a b c) z) by
      simp [hypergeomConn, hypergeomVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]]
    simp only [Pi.sub_apply, id_eq]; field_simp [hz0, h1z]
    linear_combination ordinaryHypergeometric_ode a b hc hz

private lemma hasDerivAt_hypergeomVec_zero [RCLike 𝕜] (a b : 𝕜) {c : 𝕜}
    (hc : ∀ n : ℕ, c + n ≠ 0) : HasDerivAt (hypergeomVec a b c)
      ![a * b / c, a * b * ((a + 1) * (b + 1) - (c + 1)) / (c * (c + 1))] 0 := by
  have h0 : ‖(0 : 𝕜)‖ < 1 := by simp
  have hy1 := hasDerivAt_ordinaryHypergeometric a b hc h0
  have hy2 : deriv (deriv (ordinaryHypergeometric a b c)) 0 =
      a * b / c * ((a + 1) * (b + 1) / (c + 1)) := by
    rw [(deriv_ordinaryHypergeometric_eventuallyEq a b hc h0).deriv_eq,
      ((hasDerivAt_ordinaryHypergeometric (a + 1) (b + 1) (hc_succ hc) h0).const_mul _).deriv]
    simp [add_assoc, one_add_one_eq_two]
  have hprod := ((hasDerivAt_const (0 : 𝕜) (1 : 𝕜)).sub (hasDerivAt_id 0)).mul
    (hasDerivAt_deriv_ordinaryHypergeometric a b hc h0)
  rw [hasDerivAt_pi]; refine Fin.forall_fin_two.mpr
    ⟨hy1.congr_deriv (by simp [ordinaryHypergeometric_zero]), hprod.congr_deriv ?_⟩
  rw [hy1.deriv, hy2]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero,
    ordinaryHypergeometric_zero, Pi.sub_apply, id_eq, sub_zero, zero_sub, mul_one, neg_one_mul]
  field_simp [by simpa using hc 0, by simpa using hc 1]; ring

/-- **Case-1 source erratum at `Method.tex:450`**: printed `(2, 2)` entry `a + b - c + 1` differs
from `a + b - c` (`Method.tex:426`) and fails the leading-regular ODE at `z = 0`. -/
theorem hypergeom_omega0_erratum_counterexample [RCLike 𝕜] {a b c : 𝕜}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hab : a * b ≠ 0) :
    let regErr : Matrix (Fin 2) (Fin 2) 𝕜 := !![0, 1; 0, a + b - c + 1]
    regErr 1 1 ≠ hypergeomReg a b c 1 1 ∧ (1 - hypergeomRes a b c) *ᵥ deriv (hypergeomVec a b c) 0 =
        hypergeomReg a b c *ᵥ hypergeomVec a b c 0 ∧
      (1 - hypergeomRes a b c) *ᵥ deriv (hypergeomVec a b c) 0 ≠
        regErr *ᵥ hypergeomVec a b c 0 := by
  intro regErr; have hc0 : c ≠ 0 := by simpa using hc 0
  have hvec0 : hypergeomVec a b c 0 = ![1, a * b / c] := by
    simp [hypergeomVec_def, deriv_ordinaryHypergeometric a b hc (by simp : ‖(0 : 𝕜)‖ < 1)]
  have hgood : (1 - hypergeomRes a b c) *ᵥ deriv (hypergeomVec a b c) 0 =
      hypergeomReg a b c *ᵥ hypergeomVec a b c 0 := by
    rw [(hasDerivAt_hypergeomVec_zero a b hc).deriv, hvec0]
    refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hypergeomRes, hypergeomReg,
        Matrix.sub_apply, Matrix.one_apply, Fin.reduceEq, ↓reduceIte, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [hc0, by simpa using hc 1]; ring
  refine ⟨by simp [regErr, hypergeomReg], hgood, fun hbad ↦ ?_⟩
  rw [hgood] at hbad; have h1 := congrFun hbad 1; rw [hvec0] at h1
  simp only [hypergeomReg, regErr, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add] at h1
  exact hab ((div_eq_zero_iff.mp (by linear_combination -h1 : a * b / c = 0)).resolve_right hc0)

/-- Non-vacuous witness (`a = 1`, `b = 1`, `c = 2 : ℝ`) for `Method.tex:450` erratum. -/
theorem hypergeom_omega0_erratum_witness :
    let regErr : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, (1 : ℝ) + 1 - 2 + 1]
    (∀ n : ℕ, (2 : ℝ) + n ≠ 0) ∧ (1 : ℝ) * 1 ≠ 0 ∧ (1 - hypergeomRes 1 1 2) *ᵥ
      deriv (hypergeomVec (1 : ℝ) 1 2) 0 ≠ regErr *ᵥ hypergeomVec (1 : ℝ) 1 2 0 :=
  have hc : ∀ n : ℕ, (2 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  ⟨hc, by norm_num,
    (hypergeom_omega0_erratum_counterexample hc (a := (1 : ℝ)) (b := 1) (by norm_num)).2.2⟩

/-- Restriction matrix `R^{(0)} = !![-a * b, c]` for `λ = 0` (`Method.tex:496-500`). -/
def hypergeomR0 [Ring 𝕜] (a b c : 𝕜) : Matrix (Fin 1) (Fin 2) 𝕜 := !![-a * b, c]
theorem hypergeomR0_def [Ring 𝕜] (a b c : 𝕜) : hypergeomR0 a b c = !![-a * b, c] := by rfl
/-- Restriction matrix `R^{(-c)} = !![-c, 0]` for `λ = -c` (`Method.tex:504-508`). -/
def hypergeomRNegC [Ring 𝕜] (c : 𝕜) : Matrix (Fin 1) (Fin 2) 𝕜 := !![-c, 0]
theorem hypergeomRNegC_def [Ring 𝕜] (c : 𝕜) : hypergeomRNegC c = !![-c, 0] := by rfl

/-- Nullspace characterization of `R^{(0)}` (`Method.tex:478-520`). -/
theorem hypergeomR0_mulVec_eq_zero_iff [Field 𝕜] (a b : 𝕜) {c : 𝕜} (hc : c ≠ 0) (v : Fin 2 → 𝕜) :
    (hypergeomR0 a b c *ᵥ v = 0 ↔ v = v 0 • ![1, a * b / c]) ∧
      (hypergeomR0 a b c *ᵥ v = 0 ↔ ((0 : 𝕜) • 1 - hypergeomRes a b c) *ᵥ v = 0) := by
  have h1 : hypergeomR0 a b c *ᵥ v = 0 ↔ v 1 = v 0 * (a * b / c) := by
    simp only [hypergeomR0, funext_iff, Fin.forall_fin_one, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]
    exact ⟨fun h ↦ by
      rw [(eq_div_iff hc).mpr (by linear_combination h : v 1 * c = a * b * v 0)]; ring,
      fun h ↦ by rw [h]; field_simp [hc]; ring⟩
  exact ⟨h1.trans (by simp [funext_iff, Fin.forall_fin_two] : v = v 0 • ![1, a * b / c] ↔ _).symm,
    (by simp [hypergeomRes, hypergeomR0, funext_iff, Fin.forall_fin_two, dotProduct] :
      ((0 : 𝕜) • 1 - hypergeomRes a b c) *ᵥ v = 0 ↔ _).symm⟩

/-- Nullspace characterization of `R^{(-c)}` (`Method.tex:486-528`). -/
theorem hypergeomRNegC_mulVec_eq_zero_iff [Field 𝕜] (a b : 𝕜) {c : 𝕜} (hc : c ≠ 0) (v : Fin 2 → 𝕜) :
    (hypergeomRNegC c *ᵥ v = 0 ↔ v = v 1 • ![0, 1]) ∧
      (hypergeomRNegC c *ᵥ v = 0 ↔ ((-c) • 1 - hypergeomRes a b c) *ᵥ v = 0) := by
  have h1 : hypergeomRNegC c *ᵥ v = 0 ↔ v 0 = 0 := by
    simp [hypergeomRNegC, funext_iff, dotProduct, hc]
  have h3 : ((-c) • 1 - hypergeomRes a b c) *ᵥ v = 0 ↔ v 0 = 0 :=
    ⟨fun h ↦ (mul_eq_zero.mp (neg_eq_zero.mp (by
        simpa [hypergeomRes, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
          congrFun h 0))).resolve_left hc, fun h0 ↦ funext (Fin.forall_fin_two.mpr (by
        simp [hypergeomRes, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0]))⟩
  exact ⟨h1.trans (by simp [funext_iff, Fin.forall_fin_two] : v = v 1 • ![0, 1] ↔ _).symm,
    h1.trans h3.symm⟩

/-- **Euler integral boundary check at `z = 0`** (`Method.tex:531-564`). -/
theorem hypergeom_euler_boundary_values (a : ℝ) {b c : ℝ} (hb : 0 < b) (hbc : b < c) :
    (Real.Gamma c / (Real.Gamma b * Real.Gamma (c - b)) * ∫ t in (0 : ℝ)..1,
        t ^ (b - 1) * (1 - t) ^ (c - b - 1) = 1) ∧ ordinaryHypergeometric a b c (0 : ℝ) = 1 ∧
      deriv (ordinaryHypergeometric a b c) 0 = a * b / c ∧
      hypergeomVec a b c 0 = ![1, a * b / c] := by
  have hc : ∀ n : ℕ, c + n ≠ 0 := fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hint := Real.ordinaryHypergeometric_eq_euler_integral a hb hbc (x := (0 : ℝ)) (by norm_num)
  rw [← ordinaryHypergeometric_symm] at hint
  simp only [ordinaryHypergeometric_zero, zero_mul, sub_zero, Real.one_rpow, mul_one] at hint
  have hderiv : deriv (ordinaryHypergeometric a b c) 0 = a * b / c := by
    simp [deriv_ordinaryHypergeometric a b hc (by norm_num : ‖(0 : ℝ)‖ < 1)]
  exact ⟨hint.symm, ordinaryHypergeometric_zero a b c (𝔸 := ℝ), hderiv,
    by simp [hypergeomVec_def, hderiv]⟩

/-- The `2 × 2` recursion step matrix for `_2F_1` (`Method.tex:573-578`). -/
noncomputable def hypergeomStepMatrix [Field 𝕜] (a b c : 𝕜) (k : ℕ) : Matrix (Fin 2) (Fin 2) 𝕜 :=
  !![0, 1 / ((k : 𝕜) + 1);
     0, a * b / (c * ((k : 𝕜) + 1)) - (a - c) * (b - c) / (c * (c + (k : 𝕜) + 1))]
theorem hypergeomStepMatrix_def [Field 𝕜] (a b c : 𝕜) (k : ℕ) : hypergeomStepMatrix a b c k =
    !![0, 1 / ((k : 𝕜) + 1);
       0, a * b / (c * ((k : 𝕜) + 1)) - (a - c) * (b - c) / (c * (c + (k : 𝕜) + 1))] := by rfl

/-- Verification that `((k + 1) • 1 - hypergeomRes a b c)⁻¹ * hypergeomReg a b c` equals
`hypergeomStepMatrix a b c k` (`Method.tex:573-578`). -/
theorem hypergeomStepMatrix_eq_inv_mul [Field 𝕜] [CharZero 𝕜] (a b : 𝕜) {c : 𝕜} (hc0 : c ≠ 0)
    (k : ℕ) (hck : c + (k : 𝕜) + 1 ≠ 0) :
    (((k : 𝕜) + 1) • 1 - hypergeomRes a b c)⁻¹ * hypergeomReg a b c =
      hypergeomStepMatrix a b c k := by
  have hk1 : (k : 𝕜) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  let invA : Matrix (Fin 2) (Fin 2) 𝕜 := !![((k : 𝕜) + 1)⁻¹, 0;
    a * b / (((k : 𝕜) + 1) * (c + (k : 𝕜) + 1)), (c + (k : 𝕜) + 1)⁻¹]
  have hinv : (((k : 𝕜) + 1) • 1 - hypergeomRes a b c)⁻¹ = invA := by
    refine Matrix.inv_eq_right_inv (funext₂ (Fin.forall_fin_two.mpr
      ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩)) <;>
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, invA, hypergeomRes, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply, Fin.reduceEq, ↓reduceIte, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]; field_simp [hk1, hck]; ring
  rw [hinv]; refine funext₂ (Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩) <;>
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, invA, hypergeomReg, hypergeomStepMatrix,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [hc0, hk1, hck]; ring

/-- Exact series coefficient vector of `[₂F₁(a, b, c; z), (1 - z) ∂_z ₂F₁(a, b, c; z)]`. -/
noncomputable def hypergeomSeriesVec [Field 𝕜] (a b c : 𝕜) (k : ℕ) : Fin 2 → 𝕜 :=
  ![ordinaryHypergeometricCoefficient a b c k, a * b / c *
    ordinaryHypergeometricCoefficient (a + 1) (b + 1) (c + 1) k -
      (k : 𝕜) * ordinaryHypergeometricCoefficient a b c k]
theorem hypergeomSeriesVec_def [Field 𝕜] (a b c : 𝕜) (k : ℕ) : hypergeomSeriesVec a b c k =
    ![ordinaryHypergeometricCoefficient a b c k, a * b / c *
      ordinaryHypergeometricCoefficient (a + 1) (b + 1) (c + 1) k -
        (k : 𝕜) * ordinaryHypergeometricCoefficient a b c k] := by rfl

/-- Sequence generated iteratively by the `2 × 2` Frobenius recursion (`Method.tex:568-581`). -/
noncomputable def hypergeomRecVec [Field 𝕜] (a b c : 𝕜) : ℕ → Fin 2 → 𝕜
  | 0 => ![1, a * b / c]
  | k + 1 => hypergeomStepMatrix a b c k *ᵥ
      ∑ m ∈ Finset.range (k + 1), hypergeomRecVec a b c (k - m)
@[simp] theorem hypergeomRecVec_zero [Field 𝕜] (a b c : 𝕜) :
    hypergeomRecVec a b c 0 = ![1, a * b / c] := by simp [hypergeomRecVec]
@[simp] theorem hypergeomRecVec_succ [Field 𝕜] (a b c : 𝕜) (k : ℕ) : hypergeomRecVec a b c (k + 1) =
    hypergeomStepMatrix a b c k *ᵥ ∑ m ∈ Finset.range (k + 1), hypergeomRecVec a b c (k - m) := by
  simp [hypergeomRecVec]

private lemma ascPochhammer_eval_succ_left_field [CommRing 𝕜] (x : 𝕜) (n : ℕ) :
    (ascPochhammer 𝕜 (n + 1)).eval x = x * (ascPochhammer 𝕜 n).eval (x + 1) := by
  have hp : (Polynomial.X + 1 : 𝕜[X]) = (Polynomial.X + 1 : ℕ[X]).map (algebraMap ℕ 𝕜) := by simp
  rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, hp,
    ascPochhammer_eval_comp]; simp
private lemma hypergeom_coeff_shift [Field 𝕜] [CharZero 𝕜] (a b : 𝕜) {c : 𝕜} (hc : c ≠ 0)
    (n : ℕ) : ((n : 𝕜) + 1) * ordinaryHypergeometricCoefficient a b c (n + 1) =
      a * b / c * ordinaryHypergeometricCoefficient (a + 1) (b + 1) (c + 1) n := by
  have hn1 : (n : 𝕜) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_eval_succ_left_field,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [mul_inv, mul_inv]; field_simp [hc, hn1]
private lemma hypergeom_coeff_recurrence [Field 𝕜] [CharZero 𝕜] (a b : 𝕜) {c : 𝕜}
    (hc : ∀ n : ℕ, c + n ≠ 0) (n : ℕ) :
    (c + n) * (((n : 𝕜) + 1) * ordinaryHypergeometricCoefficient a b c (n + 1)) =
      (a + n) * (b + n) * ordinaryHypergeometricCoefficient a b c n := by
  have hn1 : (n : 𝕜) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [mul_inv, mul_inv]; field_simp [hn1, hc n]

/-- **Inductive verification of the `_2F_1` Frobenius recursion** (`Method.tex:568-634`). -/
theorem hypergeomRecVec_eq_hypergeomSeriesVec [Field 𝕜] [CharZero 𝕜] (a b : 𝕜) {c : 𝕜}
    (hc : ∀ n : ℕ, c + n ≠ 0) (k : ℕ) : hypergeomRecVec a b c k = hypergeomSeriesVec a b c k := by
  have hc0 : c ≠ 0 := by simpa using hc 0
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp [hypergeomSeriesVec, ordinaryHypergeometricCoefficient]
    | succ n =>
      have hsum : ∑ m ∈ Finset.range (n + 1), hypergeomRecVec a b c (n - m) 1 =
          ((n : 𝕜) + 1) * ordinaryHypergeometricCoefficient a b c (n + 1) := by
        rw [← Finset.sum_apply, show ∑ m ∈ Finset.range (n + 1), hypergeomRecVec a b c (n - m) =
            ∑ m ∈ Finset.range (n + 1), hypergeomRecVec a b c m by
          simpa only [Nat.add_succ_sub_one, add_zero] using
            Finset.sum_range_reflect (hypergeomRecVec a b c) (n + 1), Finset.sum_apply]
        have hsub : ∑ m ∈ Finset.range (n + 1), hypergeomRecVec a b c m 1 =
            ∑ m ∈ Finset.range (n + 1), (((m : 𝕜) + 1) * ordinaryHypergeometricCoefficient a b c
              (m + 1) - (m : 𝕜) * ordinaryHypergeometricCoefficient a b c m) :=
          Finset.sum_congr rfl fun m hm ↦ by
            rw [congrFun (ih m (Finset.mem_range.mp hm)) 1]
            simp [hypergeomSeriesVec, ← hypergeom_coeff_shift a b hc0 m]
        simpa [hsub] using Finset.sum_range_sub
          (fun m ↦ (m : 𝕜) * ordinaryHypergeometricCoefficient a b c m) (n + 1)
      have hn1 : (n : 𝕜) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have hcn1 : c + (n : 𝕜) + 1 ≠ 0 := by simpa [add_assoc, Nat.cast_succ] using hc (n + 1)
      have hrec_n1 := hypergeom_coeff_recurrence a b hc (n + 1); push_cast at hrec_n1
      refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · rw [show hypergeomRecVec a b c (n + 1) 0 = (1 / ((n : 𝕜) + 1)) *
            (((n : 𝕜) + 1) * ordinaryHypergeometricCoefficient a b c (n + 1)) by
          simp [hypergeomStepMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hsum],
          one_div, inv_mul_cancel_left₀ hn1]; rfl
      · have hd_shift := hypergeom_coeff_shift a b hc0 (n + 1); push_cast at hd_shift
        simp only [hypergeomRecVec_succ, hypergeomSeriesVec, hypergeomStepMatrix, Matrix.mulVec,
          dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Finset.sum_apply, hsum, zero_mul, zero_add]
        push_cast; rw [← hd_shift]; field_simp [hc0, hn1, hcn1]; linear_combination -c * hrec_n1

/-- The `0`-th coordinate of `hypergeomRecVec a b c k` is
`ordinaryHypergeometricCoefficient a b c k`. -/
theorem hypergeomRecVec_zero_coord [Field 𝕜] [CharZero 𝕜] (a b : 𝕜) {c : 𝕜}
    (hc : ∀ n : ℕ, c + n ≠ 0) (k : ℕ) :
    hypergeomRecVec a b c k 0 = ordinaryHypergeometricCoefficient a b c k := by
  rw [hypergeomRecVec_eq_hypergeomSeriesVec a b hc k]; rfl

/-- `hypergeomSeriesVec a b c` solves the `λ = 0` `FormalFrobeniusSystem`. -/
theorem formalFrobeniusSystem_hypergeomSeriesVec [Field 𝕜] [CharZero 𝕜] (a b : 𝕜) {c : 𝕜}
    (hc : ∀ n : ℕ, c + n ≠ 0) : FormalFrobeniusSystem (0 : 𝕜) (hypergeomRes a b c)
      (matrixSeriesOfSeq fun _ ↦ hypergeomReg a b c) (seriesOfSeq (hypergeomSeriesVec a b c)) := by
  have hc0 : c ≠ 0 := by simpa using hc 0
  rw [formalFrobeniusSystem_iff_seq]
  refine ⟨funext (Fin.forall_fin_two.mpr ⟨by simp [hypergeomRes, hypergeomSeriesVec, Matrix.mulVec,
      dotProduct], ?_⟩), fun k ↦ ?_⟩
  · rw [show (((0 : 𝕜) • 1 - hypergeomRes a b c) *ᵥ hypergeomSeriesVec a b c 0) 1 =
        c * (a * b / c) - a * b by
      simp [hypergeomRes, hypergeomSeriesVec, Matrix.mulVec, dotProduct,
        ordinaryHypergeometricCoefficient]; ring, mul_div_cancel₀ _ hc0, sub_self]; rfl
  · have hck : c + (k : 𝕜) + 1 ≠ 0 := by simpa [add_assoc, Nat.cast_succ] using hc (k + 1)
    set A : Matrix (Fin 2) (Fin 2) 𝕜 := ((k : 𝕜) + 1 + 0) • 1 - hypergeomRes a b c
    have hA_det : IsUnit A.det := by
      rw [show A.det = ((k : 𝕜) + 1) * (c + (k : 𝕜) + 1) by
        simp only [Matrix.det_fin_two, A, hypergeomRes, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply, Fin.reduceEq, ↓reduceIte, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, smul_eq_mul]; ring]
      exact (isUnit_iff_ne_zero.mpr (by exact_mod_cast Nat.succ_ne_zero k)).mul
        (isUnit_iff_ne_zero.mpr hck)
    have hLHS : hypergeomSeriesVec a b c (k + 1) = A⁻¹ *ᵥ (hypergeomReg a b c *ᵥ
        ∑ m ∈ Finset.range (k + 1), hypergeomRecVec a b c (k - m)) := by
      rw [← hypergeomRecVec_eq_hypergeomSeriesVec a b hc (k + 1), hypergeomRecVec_succ,
        ← show A⁻¹ * hypergeomReg a b c = hypergeomStepMatrix a b c k by
          simpa [A, add_zero] using hypergeomStepMatrix_eq_inv_mul a b hc0 k hck,
        Matrix.mulVec_mulVec]
    simp_rw [← Matrix.mulVec_sum, ← Finset.sum_congr rfl fun m _ ↦
      hypergeomRecVec_eq_hypergeomSeriesVec a b hc (k - m)]
    rw [hLHS, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA_det, Matrix.one_mulVec]

/-- Resummation of `hypergeomSeriesVec a b c k * z ^ k` to `hypergeomVec a b c z` on `‖z‖ < 1`
(`Method.tex:611-634`). -/
theorem hasSum_hypergeomVec [RCLike 𝕜] (a b : 𝕜) {c z : 𝕜} (hc : ∀ n : ℕ, c + n ≠ 0)
    (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ ↦ z ^ k • hypergeomSeriesVec a b c k) (hypergeomVec a b c z) := by
  have hc0 : c ≠ 0 := by simpa using hc 0
  have hsum1b : HasSum (fun k : ℕ ↦ z ^ k * ((k : 𝕜) * ordinaryHypergeometricCoefficient a b c k))
      (z * (a * b / c * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) z)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, mul_zero, sub_zero]
    refine (((hasSum_ordinaryHypergeometric (a + 1) (b + 1) (c + 1) hz).mul_left
      (a * b / c)).mul_left z).congr_fun fun m ↦ ?_
    push_cast; rw [hypergeom_coeff_shift a b hc0 m, pow_succ]; ring
  rw [Pi.hasSum]; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · simpa [hypergeomVec_def, hypergeomSeriesVec, smul_eq_mul] using
      (hasSum_ordinaryHypergeometric a b c hz).congr_fun fun k ↦ mul_comm _ _
  · simpa [hypergeomVec_def, hypergeomSeriesVec, deriv_ordinaryHypergeometric a b hc hz, mul_sub,
      sub_mul, one_mul, smul_eq_mul] using
      (((hasSum_ordinaryHypergeometric (a + 1) (b + 1) (c + 1) hz).mul_left
        (a * b / c)).congr_fun (fun k ↦ by ring)).sub hsum1b

end HypergeometricExample

end

end Papers.arxiv_2510_26874
