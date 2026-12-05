module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristan Barkman, "From Kinetic
   Nonequilibrium to Deviatoric Stress: An Operator Formulation of the First-Order
   Chapman--Enskog Transport Map", arXiv:2511.05514, https://arxiv.org/abs/2511.05514, DOI:
   https://doi.org/10.1515/tp-2026-0121. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.ContinuumStrain
public import PaperLib.Analysis.Sobolev.PeriodicBox.Embedding
public import Papers.arxiv_2511_05514.SonineBurnettModes
public import TauCeti.Analysis.Distribution.Sobolev

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Sobolev.BesselPotential.Embedding

/-!
# Nondimensional Scaling, Spatial Regularity Domains, and Streaming Projection

Nondimensional Boltzmann scaling, spatial Sobolev regularity classes, Gaussian-to-polynomial
velocity weight embeddings, Fréchet differentiation of the local Maxwellian along
$\mathcal{S} = \partial_t^{(0)} + v \cdot \nabla_x$, compressible Euler compatibility, and
Burnett--Sonine projection decomposition (`arXiv:2511.05514`), under standard Lean axioms.

* `\label{boltzmann}`, `\label{eq:boltzmann-nondim}`: `knudsenNumber`,
  `nondimCollisionOp`, `nondimVelocityScaledCollisionOp`, `rescaledDist`,
  `hasDerivAt_rescaledDist_along_streaming`, `boltzmann_nondim_scaling_iff`.
* `\label{sec:assumptions}` (A2, A3, A7), `\label{eq:init-reg}`: `IsRealPeriodicSobolev`,
  `realPeriodicEval`, `tendsto_cocompact_of_mem_realSobolevFunctions`,
  `contDiff_of_mem_realSobolevFunctions`, `memLp_polySubWeight_of_weightedVelL2`,
  `IsUniformlyBoundedMacroscopic`.
* `\label{eq:Soperator}`, `\label{eq:projection}`:
  `deviatoricStrain`, `streamingMaxwellian`, `streamingMaxwellianLp`, `IsCompressibleEulerAt`,
  `hasDerivAt_maxwellianRT_along_streaming`,
  `streamingMaxwellianLp_eq_hydro_add_burnett_add_sonine`,
  `collProj_streamingMaxwellianLp_eq_zero_iff_euler`, `norm_collProj_streamingMaxwellianLp_le`,
  `norm_streamingMaxwellianLp_le`.

Source discrepancies: None. (`Molecular_Seeds_of_Shear_final.tex`)
-/

public section
noncomputable section
namespace Papers.arxiv_2511_05514
open Filter MeasureTheory Real Set Topology
open scoped ENNReal InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Nondimensional Boltzmann Scaling -/
section NondimensionalScaling
/-- Knudsen number `Kn = λ / L_c`, ratio of molecular mean free path to length scale. -/
def knudsenNumber (meanFreePath Lc : ℝ) : ℝ := meanFreePath / Lc
/-- Defining formula for `knudsenNumber`. -/
theorem knudsenNumber_def (meanFreePath Lc : ℝ) :
    knudsenNumber meanFreePath Lc = meanFreePath / Lc := by rfl
/-- `knudsenNumber` is strictly positive when `meanFreePath > 0` and `Lc > 0`. -/
theorem knudsenNumber_pos {meanFreePath Lc : ℝ} (hlam : 0 < meanFreePath) (hL : 0 < Lc) :
    0 < knudsenNumber meanFreePath Lc := div_pos hlam hL
/-- `knudsenNumber` is nonzero when `meanFreePath ≠ 0` and `Lc ≠ 0`. -/
theorem knudsenNumber_ne_zero {meanFreePath Lc : ℝ} (hlam : meanFreePath ≠ 0) (hL : Lc ≠ 0) :
    knudsenNumber meanFreePath Lc ≠ 0 := div_ne_zero hlam hL
section CollisionRescaling
variable {d : ℕ} (meanFreePath U f₀ : ℝ)
  (Q : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
  (fHat : EuclideanSpace ℝ (Fin d) → ℝ)
/-- Nondimensional collision operator `(λ / (U f₀)) Q(f₀ • f̂)(v̂)`. -/
def nondimCollisionOp (vHat : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (meanFreePath / (U * f₀)) * Q (f₀ • fHat) vHat
/-- Defining formula for `nondimCollisionOp`. -/
theorem nondimCollisionOp_def : nondimCollisionOp meanFreePath U f₀ Q fHat =
    fun vHat ↦ (meanFreePath / (U * f₀)) * Q (f₀ • fHat) vHat := by rfl
/-- Pointwise evaluation of `nondimCollisionOp`. -/
@[simp, grind =] theorem nondimCollisionOp_apply (vHat : EuclideanSpace ℝ (Fin d)) :
    nondimCollisionOp meanFreePath U f₀ Q fHat vHat =
      (meanFreePath / (U * f₀)) * Q (f₀ • fHat) vHat := by rfl
/-- Nondimensional collision operator with explicit velocity rescaling `v = U • v̂`. -/
def nondimVelocityScaledCollisionOp (vHat : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (meanFreePath / (U * f₀)) * Q (fun v ↦ f₀ * fHat (U⁻¹ • v)) (U • vHat)
/-- Pointwise evaluation of `nondimVelocityScaledCollisionOp`. -/
@[simp, grind =] theorem nondimVelocityScaledCollisionOp_apply (vHat : EuclideanSpace ℝ (Fin d)) :
    nondimVelocityScaledCollisionOp meanFreePath U f₀ Q fHat vHat =
      (meanFreePath / (U * f₀)) * Q (fun v ↦ f₀ * fHat (U⁻¹ • v)) (U • vHat) := by rfl
end CollisionRescaling
/-- Equivalence between the singular `ε⁻¹` form and the Knudsen-multiplied streaming form. -/
theorem boltzmann_nondim_iff {ε lhs rhs : ℝ} (hε : ε ≠ 0) : lhs = ε⁻¹ * rhs ↔ ε * lhs = rhs :=
  ⟨fun h ↦ by rw [h, ← mul_assoc, mul_inv_cancel₀ hε, one_mul],
   fun h ↦ by rw [← h, ← mul_assoc, inv_mul_cancel₀ hε, one_mul]⟩
/-- Dimensional distribution `f(t, x, v) = f₀ * f̂(t U / Lc, Lc⁻¹ • x, U⁻¹ • v)`. -/
def rescaledDist {d : ℕ} (Lc U f₀ : ℝ)
    (fHat : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  f₀ * fHat (t * U / Lc) (Lc⁻¹ • x) (U⁻¹ • v)
/-- Pointwise evaluation of `rescaledDist`. -/
@[simp, grind =] theorem rescaledDist_apply {d : ℕ} (Lc U f₀ : ℝ)
    (fHat : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    rescaledDist Lc U f₀ fHat t x v = f₀ * fHat (t * U / Lc) (Lc⁻¹ • x) (U⁻¹ • v) := by rfl
/-- Chain-rule scaling `(∂_t + v · ∇_x) f = (U f₀ / Lc) (∂_{t̂} + v̂ · ∇_{x̂}) f̂`. -/
theorem hasDerivAt_rescaledDist_along_streaming {d : ℕ} {Lc U f₀ : ℝ} (hU : U ≠ 0)
    (fHat : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) {dfHat : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ}
    (hf : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fHat p.1 p.2 (U⁻¹ • v)) dfHat
      (t * U / Lc, Lc⁻¹ • x)) : HasDerivAt (fun s ↦ rescaledDist Lc U f₀ fHat (t + s)
      (x + s • v) v) ((U * f₀ / Lc) * (dfHat (1, 0) + dfHat (0, U⁻¹ • v))) 0 := by
  have ht : HasDerivAt (fun s : ℝ ↦ (t + s) * U / Lc) (U / Lc) 0 := by
    simpa [div_eq_mul_inv] using
      (((hasDerivAt_id (0 : ℝ)).const_add t).mul_const U).mul_const Lc⁻¹
  have hx : HasDerivAt (fun s : ℝ ↦ Lc⁻¹ • (x + s • v)) ((U / Lc) • (U⁻¹ • v)) 0 := by
    rw [show (U / Lc) • (U⁻¹ • v) = Lc⁻¹ • v by rw [smul_smul]; congr 1; field_simp [hU]]
    have hx0 : HasDerivAt (fun s : ℝ ↦ x + s • v) v 0 := by
      simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    exact hx0.const_smul Lc⁻¹
  refine (((by simpa using hf : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      fHat p.1 p.2 (U⁻¹ • v)) dfHat ((t + 0) * U / Lc, Lc⁻¹ • (x + (0 : ℝ) • v))).comp_hasDerivAt
    (0 : ℝ) (ht.prodMk hx)).const_mul f₀).congr_deriv ?_
  rw [show ((U / Lc : ℝ), (U / Lc) • (U⁻¹ • v)) = (U / Lc) • ((1 : ℝ), (0 : _)) +
      (U / Lc) • ((0 : ℝ), U⁻¹ • v) by ext <;> simp,
    dfHat.map_add, dfHat.map_smul, dfHat.map_smul, smul_eq_mul, smul_eq_mul]; ring
/-- Nondimensional Boltzmann scaling equivalence for `λ, Lc, U, f₀ > 0`. -/
theorem boltzmann_nondim_scaling_iff {meanFreePath Lc U f₀ sHat qVal : ℝ}
    (hlam : 0 < meanFreePath) (hLc : 0 < Lc) (hU : 0 < U) (hf₀ : 0 < f₀) :
    ((U * f₀ / Lc) * sHat = qVal ↔
      sHat = (knudsenNumber meanFreePath Lc)⁻¹ * ((meanFreePath / (U * f₀)) * qVal)) ∧
    ((U * f₀ / Lc) * sHat = qVal ↔
      knudsenNumber meanFreePath Lc * sHat = (meanFreePath / (U * f₀)) * qVal) := by
  have h2 : (U * f₀ / Lc) * sHat = qVal ↔
      knudsenNumber meanFreePath Lc * sHat = (meanFreePath / (U * f₀)) * qVal := by
    rw [knudsenNumber_def]; constructor <;> intro h
    · rw [← h]; field_simp [hlam.ne', hLc.ne', hU.ne', hf₀.ne']
    · linear_combination (norm := (field_simp [hlam.ne', hLc.ne', hU.ne', hf₀.ne']; ring))
        congrArg ((U * f₀ / meanFreePath) * ·) h
  exact ⟨h2.trans (boltzmann_nondim_iff (knudsenNumber_ne_zero hlam.ne' hLc.ne')).symm, h2⟩
end NondimensionalScaling

/-! ### 2. Spatial Regularity Domains and Velocity Weight Embeddings (A2, A3, A7) -/
section SpatialRegularityAndWeights
/-- Reality condition `conj f = f` for Fourier-represented periodic box Sobolev elements. -/
def IsRealPeriodicSobolev {d : ℕ} {L : Fin d → ℝ} {s : ℝ}
    (f : PeriodicBox.PeriodicBoxSobolev L s) : Prop := PeriodicBox.conj f = f
/-- Defining equivalence for `IsRealPeriodicSobolev`. -/
@[simp, grind =] theorem isRealPeriodicSobolev_iff {d : ℕ} {L : Fin d → ℝ} {s : ℝ}
    (f : PeriodicBox.PeriodicBoxSobolev L s) :
    IsRealPeriodicSobolev f ↔ PeriodicBox.conj f = f := by rfl
section PeriodicEval
variable {d : ℕ} (a b : Fin d → ℝ) {s : ℝ}
/-- Real-valued pointwise Fourier evaluation on `[a, b]` for `PeriodicBoxSobolev`. -/
def realPeriodicEval (f : PeriodicBox.PeriodicBoxSobolev (fun j ↦ b j - a j) s)
    (x : Fin d → ℝ) : ℝ := (PeriodicBox.eval a b f x).re
/-- Defining formula for `realPeriodicEval`. -/
theorem realPeriodicEval_def (f : PeriodicBox.PeriodicBoxSobolev (fun j ↦ b j - a j) s) :
    realPeriodicEval a b f = fun x ↦ (PeriodicBox.eval a b f x).re := by rfl
/-- Pointwise evaluation of `realPeriodicEval`. -/
@[simp, grind =] theorem realPeriodicEval_apply
    (f : PeriodicBox.PeriodicBoxSobolev (fun j ↦ b j - a j) s) (x : Fin d → ℝ) :
    realPeriodicEval a b f x = (PeriodicBox.eval a b f x).re := by rfl
/-- Imaginary part of `PeriodicBox.eval` vanishes when `IsRealPeriodicSobolev f`. -/
theorem eval_im_eq_zero_of_isRealPeriodicSobolev
    {f : PeriodicBox.PeriodicBoxSobolev (fun j ↦ b j - a j) s} (hf : IsRealPeriodicSobolev f)
    (x : Fin d → ℝ) : (PeriodicBox.eval a b f x).im = 0 := by
  have hc := PeriodicBox.eval_conj a b f x; rw [(isRealPeriodicSobolev_iff f).mp hf] at hc
  have := congrArg Complex.im hc; simp only [Complex.conj_im] at this; linarith
/-- Coercing `realPeriodicEval` to `ℂ` recovers `PeriodicBox.eval` when `f` is real. -/
theorem ofReal_realPeriodicEval_eq_eval
    {f : PeriodicBox.PeriodicBoxSobolev (fun j ↦ b j - a j) s} (hf : IsRealPeriodicSobolev f)
    (x : Fin d → ℝ) : (realPeriodicEval a b f x : ℂ) = PeriodicBox.eval a b f x :=
  Complex.ext rfl (by simp [eval_im_eq_zero_of_isRealPeriodicSobolev a b hf x])
/-- Supercritical Sobolev continuity (`s > d / 2`) for `realPeriodicEval`. -/
theorem continuous_realPeriodicEval (hs : (d : ℝ) / 2 < s)
    (f : PeriodicBox.PeriodicBoxSobolev (fun j ↦ b j - a j) s) :
    Continuous (realPeriodicEval a b f) :=
  Complex.continuous_re.comp (PeriodicBox.continuous_eval a b hs f)
/-- Uniform $L^\infty$ Sobolev embedding bound (`s > d / 2`) for `realPeriodicEval`. -/
theorem abs_realPeriodicEval_le (hs : (d : ℝ) / 2 < s)
    (f : PeriodicBox.PeriodicBoxSobolev (fun j ↦ b j - a j) s) (x : Fin d → ℝ) :
    |realPeriodicEval a b f x| ≤ PeriodicBox.embeddingConst (fun j ↦ b j - a j) s * ‖f‖ :=
  (Complex.abs_re_le_norm (PeriodicBox.eval a b f x)).trans (PeriodicBox.norm_eval_le a b hs f x)
end PeriodicEval
/-- Lattice periodicity of `realPeriodicEval` when `∀ j, a j < b j`. -/
theorem realPeriodicEval_periodic {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ j, a j < b j) {s : ℝ}
    (f : PeriodicBox.PeriodicBoxSobolev (fun j ↦ b j - a j) s) (x : Fin d → ℝ) (n : Fin d → ℤ) :
    realPeriodicEval a b f (fun j ↦ x j + (n j : ℝ) * (b j - a j)) = realPeriodicEval a b f x :=
  by simp only [realPeriodicEval_apply, PeriodicBox.eval_periodic hab]
/-- Whole-space $\mathbb{R}^d$ decay at infinity for continuous $f \in H^s(\mathbb{R}^d)$. -/
theorem tendsto_cocompact_of_mem_realSobolevFunctions {d : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ TemperedDistribution.realSobolevFunctions
      (EuclideanSpace ℝ (Fin d)) s 2) (hcont : Continuous f) :
    Tendsto f (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0) :=
  TemperedDistribution.tendsto_cocompact_of_mem_realSobolevFunctions
    (by rw [finrank_euclideanSpace_fin]; linarith) hf hcont
/-- Whole-space $\mathbb{R}^d$ $C^k$ smoothness for continuous $f \in H^s(\mathbb{R}^d)$. -/
theorem contDiff_of_mem_realSobolevFunctions {d : ℕ} {s : ℝ} {k : ℕ}
    (hs : (d : ℝ) / 2 + (k : ℝ) < s) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f ∈ TemperedDistribution.realSobolevFunctions (EuclideanSpace ℝ (Fin d)) s 2)
    (hcont : Continuous f) : ContDiff ℝ k f :=
  TemperedDistribution.contDiff_of_mem_realSobolevFunctions
    (by rw [finrank_euclideanSpace_fin]; linarith) hf hcont
/-- Pointwise upper bound on `(1 + ‖v - u‖²)ᵏ * M(v)`. -/
theorem polySubWeight_mul_maxwellianRT_le {d : ℕ} {R ρ : ℝ} (u : EuclideanSpace ℝ (Fin d))
    {T : ℝ} (hR : 0 < R) (hρ : 0 ≤ ρ) (hT : 0 < T) (k : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    (1 + ‖v - u‖ ^ 2) ^ k * maxwellianRT R ρ u T v ≤
      ρ * (2 * Real.pi * R * T) ^ (-(d : ℝ) / 2) * (1 + 2 * R * T) ^ k * (k : ℝ) ^ k := by
  let y := ‖v - u‖ ^ 2 / (2 * R * T); have hy : 0 ≤ y := div_nonneg (sq_nonneg _) (by positivity)
  have hexp : (1 + y) ^ k * Real.exp (-y) ≤ (k : ℝ) ^ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy)]
    · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have h1 : 1 + y ≤ (k : ℝ) * (1 + y / k) := by
        have := mul_div_cancel₀ y hk_pos.ne'; nlinarith [show (1 : ℝ) ≤ k by exact_mod_cast hk]
      have hexp1 : 1 + y / k ≤ Real.exp (y / k) := by linarith [Real.add_one_le_exp (y / k)]
      have hpow : (1 + y) ^ k ≤ (k : ℝ) ^ k * Real.exp y :=
        (pow_le_pow_left₀ (by positivity) (h1.trans (mul_le_mul_of_nonneg_left hexp1 hk_pos.le))
          k).trans_eq (by rw [mul_pow, ← Real.exp_nat_mul, mul_div_cancel₀ y hk_pos.ne'])
      exact (mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)).trans_eq
        (by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one])
  have h1 : 1 + ‖v - u‖ ^ 2 ≤ (1 + 2 * R * T) * (1 + y) := by
    have := mul_div_cancel₀ (‖v - u‖ ^ 2) (show 2 * R * T ≠ 0 by positivity); nlinarith
  rw [maxwellianRT_apply, show -‖v - u‖ ^ 2 / (2 * R * T) = -y from neg_div _ _]
  exact (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity) h1 k).trans_eq
    (mul_pow _ _ _)) (by positivity)).trans ((mul_le_mul_of_nonneg_left hexp
    (by positivity)).trans_eq' (by ring))
private lemma memLp_withDensity_of_mul_maxwellianRT_le {d : ℕ} {R ρ : ℝ}
    {u : EuclideanSpace ℝ (Fin d)} {T : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw_meas : Measurable w) (hw_nn : ∀ v, 0 ≤ w v)
    {B : ℝ} (hw_le : ∀ v, w v * maxwellianRT R ρ u T v ≤ B) (g : WeightedVelL2 R ρ u T) :
    MemLp g 2 (volume.withDensity fun v ↦ ENNReal.ofReal (w v)) := by
  let gfn : EuclideanSpace ℝ (Fin d) → ℝ := g
  have hg_vol : AEStronglyMeasurable gfn volume :=
    (Lp.aestronglyMeasurable g).mono_ac (volume_absolutelyContinuous_velWeightMeasure hR hρ hT)
  have hg_int : Integrable (fun v ↦ gfn v ^ 2) (velWeightMeasure R ρ u T) :=
    (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
  have hm_inv : Measurable (fun v ↦ ENNReal.ofReal (maxwellianRT R ρ u T v)⁻¹) :=
    (measurable_maxwellianRT R ρ u T).inv.ennreal_ofReal
  rw [velWeightMeasure_def, integrable_withDensity_iff hm_inv
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hg_int
  change MemLp gfn 2 _
  rw [memLp_two_iff_integrable_sq (hg_vol.mono_ac (withDensity_absolutelyContinuous _ _)),
    integrable_withDensity_iff hw_meas.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine (hg_int.const_mul B).mono' ((hg_vol.pow 2).mul
    hw_meas.ennreal_ofReal.ennreal_toReal.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun v ↦ ?_)
  have hM : 0 < maxwellianRT R ρ u T v := maxwellianRT_pos hR hρ hT v
  rw [ENNReal.toReal_ofReal (hw_nn v), ENNReal.toReal_ofReal (inv_nonneg.mpr hM.le),
    Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hw_nn v))]
  exact (mul_le_mul_of_nonneg_left ((le_mul_inv_iff₀ hM).mpr (hw_le v)) (sq_nonneg _)).trans_eq
    (by ring)
/-- Every `g ∈ WeightedVelL2 R ρ u T` embeds into `L²_v((1 + ‖v - u‖²)ᵏ dv)` for all `k : ℕ`. -/
theorem memLp_polySubWeight_of_weightedVelL2 {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)}
    {T : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (k : ℕ) (g : WeightedVelL2 R ρ u T) :
    MemLp g 2 (volume.withDensity fun v ↦ ENNReal.ofReal ((1 + ‖v - u‖ ^ 2) ^ k)) :=
  memLp_withDensity_of_mul_maxwellianRT_le hR hρ hT (by fun_prop) (fun _ ↦ by positivity)
    (polySubWeight_mul_maxwellianRT_le u hR hρ.le hT k) g
/-- Every `g ∈ WeightedVelL2 R ρ u T` embeds into `L²_v((1 + ‖v‖²)ᵏ dv)` for all `k : ℕ`. -/
theorem memLp_polyVelWeight_of_weightedVelL2 {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)}
    {T : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (k : ℕ) (g : WeightedVelL2 R ρ u T) :
    MemLp g 2 (volume.withDensity fun v ↦ ENNReal.ofReal ((1 + ‖v‖ ^ 2) ^ k)) := by
  refine memLp_withDensity_of_mul_maxwellianRT_le hR hρ hT (by fun_prop) (fun _ ↦ by positivity)
    (B := (2 + 2 * ‖u‖ ^ 2) ^ k * (ρ * (2 * Real.pi * R * T) ^ (-(d : ℝ) / 2) *
      (1 + 2 * R * T) ^ k * (k : ℝ) ^ k)) (fun v ↦ ?_) g
  have hsq : 1 + ‖v‖ ^ 2 ≤ (2 + 2 * ‖u‖ ^ 2) * (1 + ‖v - u‖ ^ 2) := by
    have := pow_le_pow_left₀ (norm_nonneg _)
      (by simpa [sub_add_cancel] using norm_add_le (v - u) u) 2
    nlinarith [sq_nonneg (‖v - u‖ - ‖u‖), sq_nonneg ‖v - u‖, sq_nonneg ‖u‖]
  exact (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity) hsq k).trans_eq
    (mul_pow _ _ _)) (maxwellianRT_nonneg hR.le hρ.le hT.le v)).trans (by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
      (polySubWeight_mul_maxwellianRT_le u hR hρ.le hT k v) (by positivity))
/-- Uniform pointwise macroscopic bounds on `(ρ, u, T)` across a domain `Ω`. -/
def IsUniformlyBoundedMacroscopic {d : ℕ} {Ω : Type*} (ρ : Ω → ℝ)
    (u : Ω → EuclideanSpace ℝ (Fin d)) (T : Ω → ℝ) (ρ_min ρ_max U_max T_min T_max : ℝ) : Prop :=
  0 < ρ_min ∧ ρ_min ≤ ρ_max ∧ 0 ≤ U_max ∧ 0 < T_min ∧ T_min ≤ T_max ∧
    ∀ x, ρ_min ≤ ρ x ∧ ρ x ≤ ρ_max ∧ ‖u x‖ ≤ U_max ∧ T_min ≤ T x ∧ T x ≤ T_max
/-- Defining equivalence for `IsUniformlyBoundedMacroscopic`. -/
@[simp, grind =] theorem isUniformlyBoundedMacroscopic_iff {d : ℕ} {Ω : Type*} (ρ : Ω → ℝ)
    (u : Ω → EuclideanSpace ℝ (Fin d)) (T : Ω → ℝ) (ρ_min ρ_max U_max T_min T_max : ℝ) :
    IsUniformlyBoundedMacroscopic ρ u T ρ_min ρ_max U_max T_min T_max ↔
      0 < ρ_min ∧ ρ_min ≤ ρ_max ∧ 0 ≤ U_max ∧ 0 < T_min ∧ T_min ≤ T_max ∧
        ∀ x, ρ_min ≤ ρ x ∧ ρ x ≤ ρ_max ∧ ‖u x‖ ≤ U_max ∧ T_min ≤ T x ∧ T x ≤ T_max := by rfl
section BoundedMacroscopicProps
variable {d : ℕ} {Ω : Type*} {ρ : Ω → ℝ} {u : Ω → EuclideanSpace ℝ (Fin d)} {T : Ω → ℝ}
  {ρ_min ρ_max U_max T_min T_max : ℝ}
/-- Pointwise strict positivity `0 < ρ x` from `IsUniformlyBoundedMacroscopic`. -/
theorem IsUniformlyBoundedMacroscopic.rho_pos (h : IsUniformlyBoundedMacroscopic ρ u T ρ_min
    ρ_max U_max T_min T_max) (x : Ω) : 0 < ρ x := h.1.trans_le (h.2.2.2.2.2 x).1
/-- Pointwise strict positivity `0 < T x` from `IsUniformlyBoundedMacroscopic`. -/
theorem IsUniformlyBoundedMacroscopic.temp_pos (h : IsUniformlyBoundedMacroscopic ρ u T ρ_min
    ρ_max U_max T_min T_max) (x : Ω) : 0 < T x := h.2.2.2.1.trans_le (h.2.2.2.2.2 x).2.2.2.1
/-- Uniform operator norm bound on `pressureMomentCLM` across `x : Ω`. -/
theorem IsUniformlyBoundedMacroscopic.norm_pressureMomentCLM_le {R : ℝ} (hR : 0 < R)
    (h : IsUniformlyBoundedMacroscopic ρ u T ρ_min ρ_max U_max T_min T_max) (x : Ω) :
    ‖pressureMomentCLM R (ρ x) (u x) (T x) hR (h.rho_pos x) (h.temp_pos x)‖ ≤
      √((d : ℝ) * ((d : ℝ) + 2) * ρ_max) * (R * T_max) := by
  have hx := h.2.2.2.2.2 x; have hρ_max : 0 ≤ ρ_max := h.1.le.trans h.2.1
  exact (Papers.arxiv_2511_05514.norm_pressureMomentCLM_le hR (h.rho_pos x)
    (h.temp_pos x)).trans (mul_le_mul (Real.sqrt_le_sqrt (by gcongr; exact hx.2.1))
      (mul_le_mul_of_nonneg_left hx.2.2.2.2 hR.le) (mul_pos hR (h.temp_pos x)).le (by positivity))
/-- Uniform operator norm bound on `deviatoricMomentCLM` across `x : Ω` (`1 ≤ d`). -/
theorem IsUniformlyBoundedMacroscopic.norm_deviatoricMomentCLM_le (hd : 1 ≤ d) {R : ℝ}
    (hR : 0 < R) (h : IsUniformlyBoundedMacroscopic ρ u T ρ_min ρ_max U_max T_min T_max) (x : Ω) :
    ‖deviatoricMomentCLM R (ρ x) (u x) (T x) hR (h.rho_pos x) (h.temp_pos x)‖ ≤
      √(((d : ℝ) - 1) * ((d : ℝ) + 2) * ρ_max) * (R * T_max) := by
  have hx := h.2.2.2.2.2 x; have hρ_max : 0 ≤ ρ_max := h.1.le.trans h.2.1
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hd)
  exact (Papers.arxiv_2511_05514.norm_deviatoricMomentCLM_le hd hR (h.rho_pos x)
    (h.temp_pos x)).trans (mul_le_mul (Real.sqrt_le_sqrt (by gcongr; exact hx.2.1))
      (mul_le_mul_of_nonneg_left hx.2.2.2.2 hR.le) (mul_pos hR (h.temp_pos x)).le (by positivity))
/-- Uniform operator norm bound on `heatFluxMomentCLM` across `x : Ω`. -/
theorem IsUniformlyBoundedMacroscopic.norm_heatFluxMomentCLM_le {R : ℝ} (hR : 0 < R)
    (h : IsUniformlyBoundedMacroscopic ρ u T ρ_min ρ_max U_max T_min T_max) (x : Ω) :
    ‖heatFluxMomentCLM R (ρ x) (u x) (T x) hR (h.rho_pos x) (h.temp_pos x)‖ ≤
      √((1 / 4 : ℝ) * (d : ℝ) * ((d : ℝ) + 2) * ((d : ℝ) + 4) * ρ_max * (R * T_max) ^ 3) := by
  have hx := h.2.2.2.2.2 x; have hρ_max : 0 ≤ ρ_max := h.1.le.trans h.2.1
  have hTx : 0 ≤ R * T x := (mul_pos hR (h.temp_pos x)).le
  exact (Papers.arxiv_2511_05514.norm_heatFluxMomentCLM_le hR (h.rho_pos x)
    (h.temp_pos x)).trans (Real.sqrt_le_sqrt (mul_le_mul (mul_le_mul_of_nonneg_left hx.2.1
      (by positivity)) (pow_le_pow_left₀ hTx (mul_le_mul_of_nonneg_left hx.2.2.2.2 hR.le) 3)
      (by positivity) (by positivity)))
end BoundedMacroscopicProps
end SpatialRegularityAndWeights

/-! ### 3. Fréchet Differentiation of the Local Maxwellian & Streaming Operator -/
section StreamingMaxwellianCalculus
private lemma euclidean_eq_sum_single {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    w = ∑ i : Fin d, w i • EuclideanSpace.single i (1 : ℝ) := by
  ext j; simp [Pi.single_apply]
private lemma norm_euclidean_single_one {d : ℕ} (i : Fin d) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
section SpatialDerivatives
variable {d : ℕ} (df : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
/-- Euclidean gradient vector `∇f ∈ ℝ^d` of a continuous linear form `df : ℝ^d →L[ℝ] ℝ`. -/
def spatialGradVec : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ df (EuclideanSpace.single i 1)
/-- Defining formula for `spatialGradVec`. -/
theorem spatialGradVec_def :
    spatialGradVec df = WithLp.toLp 2 fun i ↦ df (EuclideanSpace.single i 1) := by rfl
/-- Coordinate evaluation of `spatialGradVec`. -/
@[simp, grind =] theorem spatialGradVec_apply (i : Fin d) :
    spatialGradVec df i = df (EuclideanSpace.single i 1) := by rfl
/-- Riesz representation identity `⟪spatialGradVec df, w⟫_ℝ = df w`. -/
@[simp] theorem inner_spatialGradVec_left (w : EuclideanSpace ℝ (Fin d)) :
    ⟪spatialGradVec df, w⟫_ℝ = df w := by
  conv_rhs => rw [euclidean_eq_sum_single w, map_sum]
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
/-- Symmetric Riesz identity `⟪w, spatialGradVec df⟫_ℝ = df w`. -/
@[simp] theorem inner_spatialGradVec_right (w : EuclideanSpace ℝ (Fin d)) :
    ⟪w, spatialGradVec df⟫_ℝ = df w := by rw [real_inner_comm, inner_spatialGradVec_left]
/-- Exact isometric norm identity `‖spatialGradVec df‖ = ‖df‖`. -/
theorem norm_spatialGradVec_eq : ‖spatialGradVec df‖ = ‖df‖ := by
  refine le_antisymm ?_ (df.opNorm_le_bound (norm_nonneg _) fun w ↦ by
    rw [Real.norm_eq_abs, ← inner_spatialGradVec_left]; exact abs_real_inner_le_norm _ w)
  rcases eq_or_lt_of_le (norm_nonneg (spatialGradVec df)) with h0 | hpos
  · rw [← h0]; exact norm_nonneg df
  · have hsq : ‖spatialGradVec df‖ ^ 2 ≤ ‖df‖ * ‖spatialGradVec df‖ := by
      rw [← real_inner_self_eq_norm_sq, inner_spatialGradVec_left]
      exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using df.le_opNorm _)
    exact le_of_mul_le_mul_right (by simpa [sq] using hsq) hpos
end SpatialDerivatives
section VelocityGrad
variable {d : ℕ} (du : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
/-- Spatial velocity-gradient matrix `(∇u)_{ij} = ∂_i u_j` of `du : ℝ^d →L[ℝ] ℝ^d`. -/
def velocityGradMatrix : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ du (EuclideanSpace.single i 1) j
/-- Defining formula for `velocityGradMatrix`. -/
theorem velocityGradMatrix_def :
    velocityGradMatrix du = Matrix.of fun i j ↦ du (EuclideanSpace.single i 1) j := by rfl
/-- Entrywise evaluation of `velocityGradMatrix`. -/
@[simp, grind =] theorem velocityGradMatrix_apply (i j : Fin d) :
    velocityGradMatrix du i j = du (EuclideanSpace.single i 1) j := by rfl
/-- Directional action identity `∑ i, w_i ∂_i u_j = (du w)_j`. -/
theorem sum_mul_velocityGradMatrix (w : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    ∑ i : Fin d, w i * velocityGradMatrix du i j = du w j := by
  conv_rhs => rw [euclidean_eq_sum_single w, map_sum]
  change _ = (EuclideanSpace.proj (𝕜 := ℝ) j) _
  rw [map_sum]; simp [map_smul]
/-- Frobenius norm bound `‖velocityGradMatrix du‖ ≤ √d * ‖du‖`. -/
theorem norm_velocityGradMatrix_le : ‖velocityGradMatrix du‖ ≤ √(d : ℝ) * ‖du‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  have hrow (i : Fin d) :
      ∑ j : Fin d, velocityGradMatrix du i j * velocityGradMatrix du i j ≤ ‖du‖ ^ 2 := by
    have h1 : ∑ j : Fin d, velocityGradMatrix du i j * velocityGradMatrix du i j =
        ‖du (EuclideanSpace.single i (1 : ℝ))‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [sq]
    rw [h1]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (by simpa [norm_euclidean_single_one] using du.le_opNorm (EuclideanSpace.single i 1)) 2
  exact (Finset.sum_le_sum fun i _ ↦ hrow i).trans_eq
    (by simp [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)])
/-- Spatial velocity divergence `∇ · u = tr(∇u)`. -/
def velocityDivergence : ℝ := (velocityGradMatrix du).trace
/-- Defining formula for `velocityDivergence`. -/
theorem velocityDivergence_def : velocityDivergence du = (velocityGradMatrix du).trace := by rfl
/-- Divergence bound `|velocityDivergence du| ≤ d * ‖du‖`. -/
theorem abs_velocityDivergence_le : |velocityDivergence du| ≤ (d : ℝ) * ‖du‖ := by
  rw [velocityDivergence_def, Matrix.trace]
  have hdiag (i : Fin d) : |(velocityGradMatrix du).diag i| ≤ ‖du‖ := by
    rw [Matrix.diag_apply, velocityGradMatrix_apply, ← Real.norm_eq_abs]
    have hle := du.le_opNorm (EuclideanSpace.single i (1 : ℝ))
    rw [norm_euclidean_single_one, mul_one] at hle
    exact (PiLp.norm_apply_le _ i).trans hle
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ ↦ hdiag i).trans_eq (by simp))
/-- Deviatoric infinitesimal strain tensor `S = dev(sym(∇u))`. -/
def deviatoricStrain : Matrix (Fin d) (Fin d) ℝ :=
  Elasticity.deviatoric (Matrix.infinitesimalStrain (velocityGradMatrix du))
/-- Defining formula for `deviatoricStrain`. -/
theorem deviatoricStrain_def : deviatoricStrain du =
    Elasticity.deviatoric (Matrix.infinitesimalStrain (velocityGradMatrix du)) := by rfl
/-- Entrywise formula `(1 / 2) * (∂_i u_j + ∂_j u_i) - d⁻¹ * (∇ · u) * δ_{ij}`. -/
@[simp, grind =] theorem deviatoricStrain_apply (i j : Fin d) : deviatoricStrain du i j =
    (1 / 2 : ℝ) * (velocityGradMatrix du i j + velocityGradMatrix du j i) -
      (d : ℝ)⁻¹ * velocityDivergence du * (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
  rw [deviatoricStrain_def, Elasticity.deviatoric_apply, Matrix.infinitesimalStrain_apply,
    Matrix.trace_infinitesimalStrain, Fintype.card_fin, ← velocityDivergence_def]
/-- `deviatoricStrain du` is symmetric. -/
theorem isSymm_deviatoricStrain : (deviatoricStrain du).IsSymm :=
  Elasticity.isSymm_deviatoric (Matrix.isSymm_infinitesimalStrain (velocityGradMatrix du))
/-- Frobenius norm bound `‖deviatoricStrain du‖ ≤ √d * ‖du‖`. -/
theorem norm_deviatoricStrain_le : ‖deviatoricStrain du‖ ≤ √(d : ℝ) * ‖du‖ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [show deviatoricStrain du = 0 from by ext i; exact Fin.elim0 i]
  · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have hdev := Elasticity.frobenius_norm_sq_eq_trace_add_deviatoric
      (Matrix.infinitesimalStrain (velocityGradMatrix du))
    have hsym := Matrix.frobenius_norm_sq_eq_infinitesimalStrain_add_infinitesimalRotation
      (velocityGradMatrix du)
    rw [← deviatoricStrain_def] at hdev
    have hnn1 : (0 : ℝ) ≤ (Fintype.card (Fin d) : ℝ)⁻¹ *
        (Matrix.infinitesimalStrain (velocityGradMatrix du)).trace ^ 2 := by positivity
    have hnn2 : 0 ≤ ‖Matrix.infinitesimalRotation (velocityGradMatrix du)‖ ^ 2 := sq_nonneg _
    exact ((pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
      (by linarith)).trans (norm_velocityGradMatrix_le du)
end VelocityGrad
/-- `deviatoricStrain du` is traceless for `1 ≤ d`. -/
@[simp] theorem trace_deviatoricStrain {d : ℕ} (hd : 1 ≤ d)
    (du : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    (deviatoricStrain du).trace = 0 :=
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  Elasticity.trace_deviatoric (Matrix.infinitesimalStrain (velocityGradMatrix du))
section StreamingWeightDefs
variable {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T dt_ρ : ℝ)
  (dt_u : EuclideanSpace ℝ (Fin d)) (dt_T : ℝ) (dρ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
  (du : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
  (dT : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
/-- Polynomial factor multiplying `M(v)` in `(∂_t^{(0)} + v · ∇_x) M[ρ, u, T](v)`. -/
def streamingMaxwellianWeight (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (dt_ρ + dρ v) / ρ - ((d : ℝ) / (2 * T)) * (dt_T + dT v) +
    ⟪v - u, dt_u + du v⟫_ℝ / (R * T) + (‖v - u‖ ^ 2 / (2 * R * T ^ 2)) * (dt_T + dT v)
/-- Defining formula for `streamingMaxwellianWeight`. -/
theorem streamingMaxwellianWeight_def :
    streamingMaxwellianWeight R ρ u T dt_ρ dt_u dt_T dρ du dT = fun v ↦
      (dt_ρ + dρ v) / ρ - ((d : ℝ) / (2 * T)) * (dt_T + dT v) +
        ⟪v - u, dt_u + du v⟫_ℝ / (R * T) + (‖v - u‖ ^ 2 / (2 * R * T ^ 2)) * (dt_T + dT v) :=
  by rfl
/-- Pointwise evaluation of `streamingMaxwellianWeight`. -/
@[simp, grind =] theorem streamingMaxwellianWeight_apply (v : EuclideanSpace ℝ (Fin d)) :
    streamingMaxwellianWeight R ρ u T dt_ρ dt_u dt_T dρ du dT v =
      (dt_ρ + dρ v) / ρ - ((d : ℝ) / (2 * T)) * (dt_T + dT v) +
        ⟪v - u, dt_u + du v⟫_ℝ / (R * T) + (‖v - u‖ ^ 2 / (2 * R * T ^ 2)) * (dt_T + dT v) :=
  by rfl
/-- Pointwise streaming local Maxwellian `(𝒮 f^{(0)})(v)`. -/
def streamingMaxwellian (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  streamingMaxwellianWeight R ρ u T dt_ρ dt_u dt_T dρ du dT v * maxwellianRT R ρ u T v
/-- Defining formula for `streamingMaxwellian`. -/
theorem streamingMaxwellian_def : streamingMaxwellian R ρ u T dt_ρ dt_u dt_T dρ du dT = fun v ↦
    streamingMaxwellianWeight R ρ u T dt_ρ dt_u dt_T dρ du dT v * maxwellianRT R ρ u T v :=
  by rfl
/-- Pointwise evaluation of `streamingMaxwellian`. -/
@[simp, grind =] theorem streamingMaxwellian_apply (v : EuclideanSpace ℝ (Fin d)) :
    streamingMaxwellian R ρ u T dt_ρ dt_u dt_T dρ du dT v =
      streamingMaxwellianWeight R ρ u T dt_ρ dt_u dt_T dρ du dT v * maxwellianRT R ρ u T v :=
  by rfl
end StreamingWeightDefs
/-- Chain rule differentiating `maxwellianRT` along `s ↦ (t₀ + s, x₀ + s • v)` at `s = 0`. -/
theorem hasDerivAt_maxwellianRT_along_streaming {d : ℕ} {R : ℝ} (hR : 0 < R)
    (ρ_fn : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u_fn : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (T_fn : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t₀ : ℝ) (x₀ v : EuclideanSpace ℝ (Fin d))
    (hρ : 0 < ρ_fn t₀ x₀) (hT : 0 < T_fn t₀ x₀) {dt_ρ : ℝ} {dt_u : EuclideanSpace ℝ (Fin d)}
    {dt_T : ℝ} {dρ dT : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    {du : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hρ_deriv : HasDerivAt (fun s ↦ ρ_fn (t₀ + s) (x₀ + s • v)) (dt_ρ + dρ v) 0)
    (hu_deriv : HasDerivAt (fun s ↦ u_fn (t₀ + s) (x₀ + s • v)) (dt_u + du v) 0)
    (hT_deriv : HasDerivAt (fun s ↦ T_fn (t₀ + s) (x₀ + s • v)) (dt_T + dT v) 0) :
    HasDerivAt (fun s ↦ maxwellianRT R (ρ_fn (t₀ + s) (x₀ + s • v))
        (u_fn (t₀ + s) (x₀ + s • v)) (T_fn (t₀ + s) (x₀ + s • v)) v)
      (streamingMaxwellian R (ρ_fn t₀ x₀) (u_fn t₀ x₀) (T_fn t₀ x₀) dt_ρ dt_u dt_T dρ du dT v)
      0 := by
  let ρ₀ := ρ_fn t₀ x₀; let u₀ := u_fn t₀ x₀; let T₀ := T_fn t₀ x₀
  have hg_pos : 0 < 2 * Real.pi * R * T₀ := by positivity
  have h0 : 2 * Real.pi * R * T_fn (t₀ + 0) (x₀ + (0 : ℝ) • v) = 2 * Real.pi * R * T₀ := by
    simp [T₀]
  have hrpow := ((by simpa [mul_assoc] using hT_deriv.const_mul (2 * Real.pi * R) :
    HasDerivAt (fun s ↦ 2 * Real.pi * R * T_fn (t₀ + s) (x₀ + s • v))
      (2 * Real.pi * R * (dt_T + dT v)) 0).rpow_const (p := -(d : ℝ) / 2)
    (Or.inl (by rw [h0]; exact hg_pos.ne')))
  rw [h0] at hrpow
  have hsub : HasDerivAt (fun s ↦ v - u_fn (t₀ + s) (x₀ + s • v)) (-(dt_u + du v)) 0 := by
    convert (hasDerivAt_const 0 v).fun_sub hu_deriv using 1; simp
  have hdiv := ((hsub.norm_sq.neg).congr_deriv (g' := 2 * ⟪v - u₀, dt_u + du v⟫_ℝ) (by
      simp only [zero_smul, add_zero, inner_neg_right]; dsimp only [u₀]; ring)).fun_div
    (by simpa [mul_assoc] using hT_deriv.const_mul (2 * R) :
      HasDerivAt (fun s ↦ 2 * R * T_fn (t₀ + s) (x₀ + s • v)) (2 * R * (dt_T + dT v)) 0)
    (by simp only [zero_smul, add_zero]; exact (by positivity : 0 < 2 * R * T₀).ne')
  refine (((hρ_deriv.mul hrpow).mul hdiv.exp).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ by simp [maxwellianRT_apply])).congr_deriv ?_
  simp only [Pi.mul_apply, Pi.neg_apply, zero_smul, add_zero, streamingMaxwellian_apply,
    streamingMaxwellianWeight_apply, maxwellianRT_apply]
  rw [show (2 * Real.pi * R * T₀) ^ (-(d : ℝ) / 2 - 1) =
      (2 * Real.pi * R * T₀) ^ (-(d : ℝ) / 2) / (2 * Real.pi * R * T₀) by
      rw [Real.rpow_sub hg_pos, Real.rpow_one]]
  dsimp only [ρ₀, u₀, T₀]
  field_simp [(by positivity : (2 * Real.pi : ℝ) ≠ 0), hR.ne', hρ.ne', hT.ne']; ring
/-- Joint space-time Fréchet derivative corollary along `s ↦ (t₀ + s, x₀ + s • v)`. -/
theorem hasDerivAt_maxwellianRT_along_streaming_of_hasFDerivAt {d : ℕ} {R : ℝ} (hR : 0 < R)
    (ρ_fn : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u_fn : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (T_fn : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t₀ : ℝ) (x₀ v : EuclideanSpace ℝ (Fin d))
    (hρ : 0 < ρ_fn t₀ x₀) (hT : 0 < T_fn t₀ x₀) {Dρ DT : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ}
    {Du : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hDρ : HasFDerivAt (Function.uncurry ρ_fn) Dρ (t₀, x₀))
    (hDu : HasFDerivAt (Function.uncurry u_fn) Du (t₀, x₀))
    (hDT : HasFDerivAt (Function.uncurry T_fn) DT (t₀, x₀)) :
    HasDerivAt (fun s ↦ maxwellianRT R (ρ_fn (t₀ + s) (x₀ + s • v))
        (u_fn (t₀ + s) (x₀ + s • v)) (T_fn (t₀ + s) (x₀ + s • v)) v)
      (streamingMaxwellian R (ρ_fn t₀ x₀) (u_fn t₀ x₀) (T_fn t₀ x₀)
        (Dρ (1, 0)) (Du (1, 0)) (DT (1, 0))
        (Dρ.comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))))
        (Du.comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))))
        (DT.comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) v) 0 := by
  have hγ : HasDerivAt (fun s : ℝ ↦ (t₀ + s, x₀ + s • v)) (1, v) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_add t₀).prodMk
      (by simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x₀)
  have step {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {fn : ℝ → EuclideanSpace ℝ (Fin d) → F} {D : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] F}
      (hD : HasFDerivAt (Function.uncurry fn) D (t₀, x₀)) :
      HasDerivAt (fun s ↦ fn (t₀ + s) (x₀ + s • v))
        (D (1, 0) + (D.comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) v) 0 := by
    change HasDerivAt ((Function.uncurry fn) ∘ fun s : ℝ ↦ (t₀ + s, x₀ + s • v)) _ 0
    refine ((by simpa using hD : HasFDerivAt (Function.uncurry fn) D
      (t₀ + 0, x₀ + (0 : ℝ) • v)).comp_hasDerivAt (0 : ℝ) hγ).congr_deriv ?_
    rw [show ((1 : ℝ), v) = ((1 : ℝ), (0 : _)) + ((0 : ℝ), v) by ext <;> simp, D.map_add]; rfl
  exact hasDerivAt_maxwellianRT_along_streaming hR ρ_fn u_fn T_fn t₀ x₀ v hρ hT
    (step hDρ) (step hDu) (step hDT)
private lemma continuous_streamingMaxwellianWeight {d : ℕ} (R ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (T dt_ρ : ℝ) (dt_u : EuclideanSpace ℝ (Fin d)) (dt_T : ℝ)
    (dρ dT : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (du : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    Continuous (streamingMaxwellianWeight R ρ u T dt_ρ dt_u dt_T dρ du dT) := by
  rw [streamingMaxwellianWeight_def]; fun_prop
private lemma integrable_streamingWeight_sq_mul_maxwellianRT {d : ℕ} {R ρ : ℝ}
    (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T)
    (dt_ρ : ℝ) (dt_u : EuclideanSpace ℝ (Fin d)) (dt_T : ℝ)
    (dρ dT : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (du : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    Integrable (fun v ↦ streamingMaxwellianWeight R ρ u T dt_ρ dt_u dt_T dρ du dT v ^ 2 *
        maxwellianRT R ρ u T v) volume := by
  let c0 := (|dt_ρ| + |dρ u|) / ρ + ((d : ℝ) / (2 * T)) * (|dt_T| + |dT u|)
  let c1 := ‖dρ‖ / ρ + ((d : ℝ) / (2 * T)) * ‖dT‖ + (‖dt_u‖ + ‖du u‖) / (R * T)
  let c2 := ‖du‖ / (R * T) + (|dt_T| + |dT u|) / (2 * R * T ^ 2)
  let c3 := ‖dT‖ / (2 * R * T ^ 2)
  refine integrable_of_poly_bound_mul_maxwellianRT ρ u hR hT
    ((continuous_streamingMaxwellianWeight R ρ u T dt_ρ dt_u dt_T dρ dT du).pow 2
      ).aestronglyMeasurable (C := 2 * (c0 + c1 + c2 + c3) ^ 2) (m := 6) fun v ↦ ?_
  let r := ‖v - u‖; have hr : 0 ≤ r := norm_nonneg _
  have lin_le (dt : ℝ) (df : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
      |dt + df v| ≤ |dt| + |df u| + ‖df‖ * r := by
    rw [show dt + df v = dt + df u + df (v - u) by rw [map_sub]; ring]
    linarith [abs_add_le (dt + df u) (df (v - u)), abs_add_le dt (df u),
      show |df (v - u)| ≤ ‖df‖ * r by simpa [Real.norm_eq_abs] using df.le_opNorm (v - u)]
  have hdu_le : |⟪v - u, dt_u + du v⟫_ℝ| ≤ (‖dt_u‖ + ‖du u‖) * r + ‖du‖ * r ^ 2 := by
    rw [show dt_u + du v = (dt_u + du u) + du (v - u) by rw [map_sub]; abel]
    have h2 := (norm_add_le _ _).trans (add_le_add (norm_add_le dt_u (du u))
      (du.le_opNorm (v - u)))
    exact (abs_real_inner_le_norm (v - u) _).trans ((mul_le_mul_of_nonneg_left h2 hr).trans_eq
      (by ring))
  have mul_lin_le (a dt : ℝ) (ha : 0 ≤ a) (df : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
      |a * (dt + df v)| ≤ a * (|dt| + |df u| + ‖df‖ * r) := by
    rw [abs_mul, abs_of_nonneg ha]; exact mul_le_mul_of_nonneg_left (lin_le dt df) ha
  have htri : |streamingMaxwellianWeight R ρ u T dt_ρ dt_u dt_T dρ du dT v| ≤
      |(dt_ρ + dρ v) / ρ| + |((d : ℝ) / (2 * T)) * (dt_T + dT v)| +
        |⟪v - u, dt_u + du v⟫_ℝ / (R * T)| + |(r ^ 2 / (2 * R * T ^ 2)) * (dt_T + dT v)| := by
    rw [streamingMaxwellianWeight_apply]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (abs_sub _ _) le_rfl)) le_rfl)
  have hw_poly : |streamingMaxwellianWeight R ρ u T dt_ρ dt_u dt_T dρ du dT v| ≤
      c0 + c1 * r + c2 * r ^ 2 + c3 * r ^ 3 := by
    have h1 : |(dt_ρ + dρ v) / ρ| ≤ (|dt_ρ| + |dρ u| + ‖dρ‖ * r) / ρ := by
      rw [abs_div, abs_of_pos hρ]; exact div_le_div_of_nonneg_right (lin_le dt_ρ dρ) hρ.le
    have h3 : |⟪v - u, dt_u + du v⟫_ℝ / (R * T)| ≤
        ((‖dt_u‖ + ‖du u‖) * r + ‖du‖ * r ^ 2) / (R * T) := by
      rw [abs_div, abs_of_pos (mul_pos hR hT)]
      exact div_le_div_of_nonneg_right hdu_le (mul_pos hR hT).le
    exact (htri.trans (add_le_add (add_le_add (add_le_add h1
      (mul_lin_le ((d : ℝ) / (2 * T)) dt_T (by positivity) dT)) h3)
      (mul_lin_le (r ^ 2 / (2 * R * T ^ 2)) dt_T (by positivity) dT))).trans_eq
      (by dsimp only [c0, c1, c2, c3]; ring)
  have hr1 : r ≤ 1 + r ^ 3 := by rcases le_or_gt r 1 with h | h <;> nlinarith [pow_nonneg hr 3]
  have hr2 : r ^ 2 ≤ 1 + r ^ 3 := by
    rcases le_or_gt r 1 with h | h <;> nlinarith [pow_nonneg hr 3]
  have hc0 : 0 ≤ c0 := by dsimp only [c0]; positivity
  have hc1 : 0 ≤ c1 := by dsimp only [c1]; positivity
  have hc2 : 0 ≤ c2 := by dsimp only [c2]; positivity
  have hc3 : 0 ≤ c3 := by dsimp only [c3]; positivity
  have hwK : |streamingMaxwellianWeight R ρ u T dt_ρ dt_u dt_T dρ du dT v| ≤
      (c0 + c1 + c2 + c3) * (1 + r ^ 3) := hw_poly.trans (by nlinarith [pow_nonneg hr 3])
  rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
  have hp6 : (1 + r ^ 3) ^ 2 ≤ 2 * (1 + r ^ 6) := by nlinarith [sq_nonneg (r ^ 3 - 1)]
  exact ((pow_le_pow_left₀ (abs_nonneg _) hwK 2).trans_eq (mul_pow _ _ 2)).trans
    ((mul_le_mul_of_nonneg_left hp6 (sq_nonneg _)).trans_eq (by ring))
/-- Leading-order streaming local Maxwellian `𝒮 f^{(0)}` embedded into `WeightedVelL2 R ρ u T`. -/
def streamingMaxwellianLp {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (dt_ρ : ℝ) (dt_u : EuclideanSpace ℝ (Fin d))
    (dt_T : ℝ) (dρ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (du : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (dT : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) : WeightedVelL2 R ρ u T :=
  maxwellianMulLp hR hρ hT
    (continuous_streamingMaxwellianWeight R ρ u T dt_ρ dt_u dt_T dρ dT du).aestronglyMeasurable
    (integrable_streamingWeight_sq_mul_maxwellianRT u hR hρ hT dt_ρ dt_u dt_T dρ dT du)
/-- Pointwise a.e. representative of `streamingMaxwellianLp` against Lebesgue measure. -/
theorem coeFn_streamingMaxwellianLp {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (dt_ρ : ℝ) (dt_u : EuclideanSpace ℝ (Fin d))
    (dt_T : ℝ) (dρ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (du : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (dT : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    streamingMaxwellianLp R ρ u T hR hρ hT dt_ρ dt_u dt_T dρ du dT =ᵐ[volume]
      streamingMaxwellian R ρ u T dt_ρ dt_u dt_T dρ du dT :=
  coeFn_maxwellianMulLp hR hρ hT
    (continuous_streamingMaxwellianWeight R ρ u T dt_ρ dt_u dt_T dρ dT du).aestronglyMeasurable
    (integrable_streamingWeight_sq_mul_maxwellianRT u hR hρ hT dt_ρ dt_u dt_T dρ dT du)
end StreamingMaxwellianCalculus

/-! ### 4. Compressible Euler Compatibility, Burnett--Sonine Decomposition & Projection -/
section EulerAndProjection
section EulerResiduals
variable {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T dt_ρ : ℝ)
  (dt_u : EuclideanSpace ℝ (Fin d)) (dt_T : ℝ) (dρ dT : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
  (du : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
section MassRes
variable {R T dt_u dt_T dT}
/-- Compressible Euler mass residual `∂_t ρ + u · ∇ρ + ρ (∇ · u)`. -/
def eulerMassResidual : ℝ := dt_ρ + dρ u + ρ * velocityDivergence du
/-- Defining formula for `eulerMassResidual`. -/
theorem eulerMassResidual_def :
    eulerMassResidual ρ u dt_ρ dρ du = dt_ρ + dρ u + ρ * velocityDivergence du := by rfl
end MassRes
section MomRes
variable {dt_ρ dt_T}
/-- Compressible Euler momentum residual `ρ (∂_t u + (u · ∇) u) + R T ∇ρ + ρ R ∇T`. -/
def eulerMomentumResidual : EuclideanSpace ℝ (Fin d) :=
  ρ • (dt_u + du u) + (R * T) • spatialGradVec dρ + (ρ * R) • spatialGradVec dT
/-- Defining formula for `eulerMomentumResidual`. -/
theorem eulerMomentumResidual_def : eulerMomentumResidual R ρ u T dt_u dρ dT du =
    ρ • (dt_u + du u) + (R * T) • spatialGradVec dρ + (ρ * R) • spatialGradVec dT := by rfl
/-- Coordinate evaluation of `eulerMomentumResidual`. -/
@[simp, grind =] theorem eulerMomentumResidual_apply (k : Fin d) :
    eulerMomentumResidual R ρ u T dt_u dρ dT du k =
      ρ * (dt_u k + du u k) + (R * T) * spatialGradVec dρ k + (ρ * R) * spatialGradVec dT k := by
  simp [eulerMomentumResidual_def]; ring
end MomRes
section TempRes
variable {R ρ dt_ρ dt_u dρ}
/-- Compressible Euler temperature residual `∂_t T + u · ∇T + (2 / d) T (∇ · u)`. -/
def eulerTempResidual : ℝ := dt_T + dT u + (2 / (d : ℝ)) * T * velocityDivergence du
/-- Defining formula for `eulerTempResidual`. -/
theorem eulerTempResidual_def : eulerTempResidual u T dt_T dT du =
    dt_T + dT u + (2 / (d : ℝ)) * T * velocityDivergence du := by rfl
end TempRes
end EulerResiduals
section EulerAndHydroDefs
variable {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T dt_ρ : ℝ)
  (dt_u : EuclideanSpace ℝ (Fin d)) (dt_T : ℝ) (dρ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
  (du : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
  (dT : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
/-- Pointwise compressible Euler equations at `(ρ, u, T, dt_ρ, dt_u, dt_T, dρ, du, dT)`. -/
def IsCompressibleEulerAt : Prop :=
  eulerMassResidual ρ u dt_ρ dρ du = 0 ∧
    eulerMomentumResidual R ρ u T dt_u dρ dT du = 0 ∧ eulerTempResidual u T dt_T dT du = 0
/-- Defining equivalence for `IsCompressibleEulerAt`. -/
@[simp, grind =] theorem isCompressibleEulerAt_iff :
    IsCompressibleEulerAt R ρ u T dt_ρ dt_u dt_T dρ du dT ↔
      eulerMassResidual ρ u dt_ρ dρ du = 0 ∧
        eulerMomentumResidual R ρ u T dt_u dρ dT du = 0 ∧
        eulerTempResidual u T dt_T dT du = 0 := by rfl
end EulerAndHydroDefs
section StreamingHydroDefs
variable {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ)
  (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (dt_ρ : ℝ) (dt_u : EuclideanSpace ℝ (Fin d))
  (dt_T : ℝ) (dρ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
  (du : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
  (dT : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
/-- Hydrodynamic component of `streamingMaxwellianLp` in `collisionInvariantSubspace R ρ u T`. -/
def streamingHydroLp : WeightedVelL2 R ρ u T :=
  (eulerMassResidual ρ u dt_ρ dρ du / ρ) • maxwellianLp R ρ u T hR hρ hT +
    ∑ k : Fin d, (eulerMomentumResidual R ρ u T dt_u dρ dT du k / (ρ * R * T)) •
      maxwellianCenteredCoordLp R ρ u T hR hρ hT k +
    (eulerTempResidual u T dt_T dT du / (2 * R * T ^ 2)) •
      maxwellianCenteredEnergyOrthogLp R ρ u T hR hρ hT
/-- Defining formula for `streamingHydroLp`. -/
theorem streamingHydroLp_def :
    streamingHydroLp R ρ u T hR hρ hT dt_ρ dt_u dt_T dρ du dT =
      (eulerMassResidual ρ u dt_ρ dρ du / ρ) • maxwellianLp R ρ u T hR hρ hT +
        ∑ k : Fin d, (eulerMomentumResidual R ρ u T dt_u dρ dT du k / (ρ * R * T)) •
          maxwellianCenteredCoordLp R ρ u T hR hρ hT k +
        (eulerTempResidual u T dt_T dT du / (2 * R * T ^ 2)) •
          maxwellianCenteredEnergyOrthogLp R ρ u T hR hρ hT := by rfl
end StreamingHydroDefs
private lemma coeFn_finset_sum_vol {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (s : Finset (Fin d))
    (f : Fin d → WeightedVelL2 R ρ u T) :
    (⇑(∑ a ∈ s, f a) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] fun v ↦ ∑ a ∈ s, f a v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact (ae_eq_velWeightMeasure_iff hR hρ hT).mp (Lp.coeFn_zero ℝ 2 _)
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]; filter_upwards [(ae_eq_velWeightMeasure_iff hR hρ hT).mp
        (Lp.coeFn_add (f a) (∑ b ∈ s, f b)), ih] with v h1 h2
      dsimp only [Pi.add_apply] at h1 ⊢; rw [h1, h2, Finset.sum_insert ha]
private lemma sum_deviatoricStrain_deviatoricQuadWeight {d : ℕ} (hd : 1 ≤ d)
    (u : EuclideanSpace ℝ (Fin d)) (du : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d, ∑ j : Fin d, deviatoricStrain du i j * deviatoricQuadWeight u i j v =
      ⟪v - u, du (v - u)⟫_ℝ - (d : ℝ)⁻¹ * velocityDivergence du * ‖v - u‖ ^ 2 := by
  let S := deviatoricStrain du; let H := velocityGradMatrix du
  have htr0 : ∑ i : Fin d, ∑ j : Fin d,
      S i j * ((d : ℝ)⁻¹ * ‖v - u‖ ^ 2 * (1 : Matrix (Fin d) (Fin d) ℝ) i j) = 0 := by
    rw [show ∑ i : Fin d, ∑ j : Fin d, S i j * ((d : ℝ)⁻¹ * ‖v - u‖ ^ 2 *
        (1 : Matrix (Fin d) (Fin d) ℝ) i j) = ((d : ℝ)⁻¹ * ‖v - u‖ ^ 2) * S.trace by
      simp_rw [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true, Matrix.trace, Matrix.diag_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring, trace_deviatoricStrain hd du, mul_zero]
  have hquad_H : ∑ i : Fin d, ∑ j : Fin d, H i j * ((v i - u i) * (v j - u j)) =
      ⟪v - u, du (v - u)⟫_ℝ := by
    rw [Finset.sum_comm, show ∑ j : Fin d, ∑ i : Fin d, H i j * ((v i - u i) * (v j - u j)) =
        ∑ j : Fin d, du (v - u) j * (v j - u j) from Finset.sum_congr rfl fun j _ ↦ by
      rw [← sum_mul_velocityGradMatrix du (v - u) j, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [PiLp.sub_apply]; ring,
      EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, PiLp.sub_apply, mul_comm]
  have hquad_one : ∑ i : Fin d, ∑ j : Fin d,
      (1 : Matrix (Fin d) (Fin d) ℝ) i j * ((v i - u i) * (v j - u j)) = ‖v - u‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.one_apply, PiLp.sub_apply, sq]
  rw [show ∑ i : Fin d, ∑ j : Fin d, S i j * deviatoricQuadWeight u i j v =
      (∑ i : Fin d, ∑ j : Fin d, S i j * ((v i - u i) * (v j - u j))) - 0 by
      rw [← htr0, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [deviatoricQuadWeight_apply]; ring, sub_zero,
    show ∑ i : Fin d, ∑ j : Fin d, S i j * ((v i - u i) * (v j - u j)) =
      (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d, H i j * ((v i - u i) * (v j - u j))) +
        (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d, H j i * ((v i - u i) * (v j - u j))) -
        ((d : ℝ)⁻¹ * velocityDivergence du) * ∑ i : Fin d, ∑ j : Fin d,
          (1 : Matrix (Fin d) (Fin d) ℝ) i j * ((v i - u i) * (v j - u j)) by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        dsimp only [S, H]; rw [deviatoricStrain_apply]; ring,
    show ∑ i : Fin d, ∑ j : Fin d, H j i * ((v i - u i) * (v j - u j)) =
      ∑ i : Fin d, ∑ j : Fin d, H i j * ((v i - u i) * (v j - u j)) from Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring),
    hquad_H, hquad_one]; ring
/-- Pointwise polynomial identity decomposing `streamingMaxwellianWeight` into hydrodynamic,
Burnett shear, and Sonine thermal weights (`1 ≤ d`). -/
theorem streamingMaxwellianWeight_eq_hydro_add_burnett_add_sonine {d : ℕ} (hd : 1 ≤ d)
    {R ρ : ℝ} (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hR : R ≠ 0) (hρ : ρ ≠ 0) (hT : T ≠ 0)
    (dt_ρ : ℝ) (dt_u : EuclideanSpace ℝ (Fin d)) (dt_T : ℝ)
    (dρ dT : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (du : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) :
    streamingMaxwellianWeight R ρ u T dt_ρ dt_u dt_T dρ du dT v =
      (eulerMassResidual ρ u dt_ρ dρ du / ρ +
        (∑ k : Fin d, (eulerMomentumResidual R ρ u T dt_u dρ dT du k / (ρ * R * T)) *
          (v k - u k)) +
        (eulerTempResidual u T dt_T dT du / (2 * R * T ^ 2)) *
          (‖v - u‖ ^ 2 - (d : ℝ) * R * T)) +
      (R * T)⁻¹ * (∑ i : Fin d, ∑ j : Fin d,
        deviatoricStrain du i j * deviatoricQuadWeight u i j v) +
      (∑ k : Fin d, (spatialGradVec dT k / T) * sonineCoordWeight R u T k v) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hd)
  have hv : v = u + (v - u) := (add_sub_cancel u v).symm
  have hdρ_v : dρ v = dρ u + dρ (v - u) := by conv_lhs => rw [hv, dρ.map_add]
  have hdT_v : dT v = dT u + dT (v - u) := by conv_lhs => rw [hv, dT.map_add]
  have hdu_v : ⟪v - u, dt_u + du v⟫_ℝ = ⟪v - u, dt_u + du u⟫_ℝ + ⟪v - u, du (v - u)⟫_ℝ := by
    have hdu : du v = du u + du (v - u) := by conv_lhs => rw [hv, du.map_add]
    rw [hdu, ← add_assoc, inner_add_right]
  have hmom : ∑ k : Fin d,
      (eulerMomentumResidual R ρ u T dt_u dρ dT du k / (ρ * R * T)) * (v k - u k) =
      (ρ * ⟪v - u, dt_u + du u⟫_ℝ + (R * T) * dρ (v - u) + (ρ * R) * dT (v - u)) /
        (ρ * R * T) := by
    rw [show (∑ k : Fin d, (eulerMomentumResidual R ρ u T dt_u dρ dT du k / (ρ * R * T)) *
          (v k - u k)) = (∑ k : Fin d, eulerMomentumResidual R ρ u T dt_u dρ dT du k *
          (v k - u k)) / (ρ * R * T) by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      show ∑ k : Fin d, eulerMomentumResidual R ρ u T dt_u dρ dT du k * (v k - u k) =
          ⟪eulerMomentumResidual R ρ u T dt_u dρ dT du, v - u⟫_ℝ by
        rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, PiLp.sub_apply, mul_comm],
      eulerMomentumResidual_def, inner_add_left, inner_add_left, inner_smul_left,
      inner_smul_left, inner_smul_left, inner_spatialGradVec_left, inner_spatialGradVec_left,
      real_inner_comm (dt_u + du u)]; simp
  have hson : ∑ k : Fin d, (spatialGradVec dT k / T) * sonineCoordWeight R u T k v =
      ((‖v - u‖ ^ 2 / (2 * R * T) - ((d : ℝ) + 2) / 2) / T) * dT (v - u) := by
    rw [show dT (v - u) = ∑ k : Fin d, spatialGradVec dT k * (v k - u k) by
        rw [← inner_spatialGradVec_left dT (v - u), EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, PiLp.sub_apply, mul_comm], Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [sonineCoordWeight_apply]; ring
  rw [streamingMaxwellianWeight_apply, hdρ_v, hdT_v, hdu_v, hmom,
    sum_deviatoricStrain_deviatoricQuadWeight hd u du v, hson,
    eulerMassResidual_def, eulerTempResidual_def]; field_simp [hd0, hR, hρ, hT]; ring
section HydroProps
variable {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ}
  (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (dt_ρ : ℝ) (dt_u : EuclideanSpace ℝ (Fin d))
  (dt_T : ℝ) (dρ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
  (du : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
  (dT : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
/-- `streamingHydroLp` belongs to `collisionInvariantSubspace R ρ u T`. -/
theorem streamingHydroLp_mem_collisionInvariantSubspace :
    streamingHydroLp R ρ u T hR hρ hT dt_ρ dt_u dt_T dρ du dT ∈
      collisionInvariantSubspace R ρ u T := by
  rw [streamingHydroLp_def]; exact Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (maxwellianLp_mem_collisionInvariantSubspace R ρ u T hR hρ hT))
    (Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _
      (maxwellianCenteredCoordLp_mem_collisionInvariantSubspace R ρ u T hR hρ hT k)))
    (Submodule.smul_mem _ _ (maxwellianCenteredEnergyOrthogLp_mem_collisionInvariantSubspace
      R ρ u T hR hρ hT))
/-- `collProj` fixes `streamingHydroLp`. -/
@[simp] theorem collProj_streamingHydroLp :
    collProj R ρ u T (streamingHydroLp R ρ u T hR hρ hT dt_ρ dt_u dt_T dρ du dT) =
      streamingHydroLp R ρ u T hR hρ hT dt_ρ dt_u dt_T dρ du dT :=
  (collProj_eq_self_iff hR hρ hT).mpr
    (streamingHydroLp_mem_collisionInvariantSubspace hR hρ hT dt_ρ dt_u dt_T dρ du dT)
/-- Pointwise a.e. representative of `streamingHydroLp` against Lebesgue measure. -/
theorem coeFn_streamingHydroLp :
    streamingHydroLp R ρ u T hR hρ hT dt_ρ dt_u dt_T dρ du dT =ᵐ[volume] fun v ↦
      (eulerMassResidual ρ u dt_ρ dρ du / ρ +
        (∑ k : Fin d, (eulerMomentumResidual R ρ u T dt_u dρ dT du k / (ρ * R * T)) *
          (v k - u k)) +
        (eulerTempResidual u T dt_T dT du / (2 * R * T ^ 2)) *
          (‖v - u‖ ^ 2 - (d : ℝ) * R * T)) * maxwellianRT R ρ u T v := by
  let a := eulerMassResidual ρ u dt_ρ dρ du / ρ
  let b := fun k : Fin d ↦ eulerMomentumResidual R ρ u T dt_u dρ dT du k / (ρ * R * T)
  let c := eulerTempResidual u T dt_T dT du / (2 * R * T ^ 2)
  let M := maxwellianLp R ρ u T hR hρ hT; let C := maxwellianCenteredCoordLp R ρ u T hR hρ hT
  let E := maxwellianCenteredEnergyOrthogLp R ρ u T hR hρ hT
  have hsmul_C (k : Fin d) : (⇑(b k • C k) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      fun v ↦ b k * ((v k - u k) * maxwellianRT R ρ u T v) := by
    filter_upwards [(ae_eq_velWeightMeasure_iff hR hρ hT).mp (Lp.coeFn_smul (b k) (C k)),
      coeFn_maxwellianCenteredCoordLp R ρ u T hR hρ hT k] with v h1 h2
    dsimp only [Pi.smul_apply, smul_eq_mul] at h1 ⊢; rw [h1, h2]
  rw [streamingHydroLp_def]
  filter_upwards [(ae_eq_velWeightMeasure_iff hR hρ hT).mp
      (Lp.coeFn_add (a • M + ∑ k : Fin d, b k • C k) (c • E)),
    (ae_eq_velWeightMeasure_iff hR hρ hT).mp (Lp.coeFn_add (a • M) (∑ k : Fin d, b k • C k)),
    (ae_eq_velWeightMeasure_iff hR hρ hT).mp (Lp.coeFn_smul a M),
    (ae_eq_velWeightMeasure_iff hR hρ hT).mp (Lp.coeFn_smul c E),
    coeFn_finset_sum_vol hR hρ hT Finset.univ (fun k ↦ b k • C k),
    Filter.eventually_all.mpr hsmul_C, coeFn_maxwellianLp R ρ u T hR hρ hT,
    coeFn_maxwellianCenteredEnergyOrthogLp R ρ u T hR hρ hT]
    with v ha1 ha2 hsM hsE hsum hC hM hE
  dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha1 ha2 hsM hsE
  rw [ha1, ha2, hsM, hsE, hM, hE, hsum, show ∑ k : Fin d, (b k • C k) v =
      (∑ k : Fin d, b k * (v k - u k)) * maxwellianRT R ρ u T v by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hC k]; ring]
  dsimp only [a, b, c]; ring
/-- Exact `L²_v(M⁻¹ dv)` squared norm of `streamingHydroLp` in terms of the Euler residuals. -/
theorem norm_sq_streamingHydroLp_eq :
    ‖streamingHydroLp R ρ u T hR hρ hT dt_ρ dt_u dt_T dρ du dT‖ ^ 2 =
      eulerMassResidual ρ u dt_ρ dρ du ^ 2 / ρ +
        ‖eulerMomentumResidual R ρ u T dt_u dρ dT du‖ ^ 2 / (ρ * R * T) +
        ((d : ℝ) / (2 * T ^ 2)) * ρ * eulerTempResidual u T dt_T dT du ^ 2 := by
  let r_ρ := eulerMassResidual ρ u dt_ρ dρ du
  let r_u := eulerMomentumResidual R ρ u T dt_u dρ dT du
  let r_T := eulerTempResidual u T dt_T dT du; let a := r_ρ / ρ
  let b := fun k : Fin d ↦ r_u k / (ρ * R * T); let c := r_T / (2 * R * T ^ 2)
  let M := maxwellianLp R ρ u T hR hρ hT; let C := maxwellianCenteredCoordLp R ρ u T hR hρ hT
  let E := maxwellianCenteredEnergyOrthogLp R ρ u T hR hρ hT
  have hMC : ⟪a • M, ∑ k : Fin d, b k • C k⟫_ℝ = 0 := by
    rw [inner_smul_left, inner_sum]; exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ ↦ by
      rw [inner_smul_right, inner_maxwellianLp_centeredCoord, mul_zero])
  have hM_E : ⟪a • M + ∑ k : Fin d, b k • C k, c • E⟫_ℝ = 0 := by
    rw [inner_add_left, inner_smul_left, inner_smul_right,
      inner_maxwellianLp_centeredEnergyOrthog, sum_inner, Finset.sum_eq_zero fun k _ ↦ by
        rw [inner_smul_left, inner_smul_right, inner_centeredCoord_centeredEnergyOrthog]
        ring]
    simp
  have hsum_norm : ‖∑ k : Fin d, b k • C k‖ ^ 2 = ‖r_u‖ ^ 2 / (ρ * R * T) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    have hk (k : Fin d) : ⟪b k • C k, ∑ j : Fin d, b j • C j⟫_ℝ = b k ^ 2 * (ρ * R * T) := by
      rw [inner_sum, Finset.sum_eq_single k]
      · rw [inner_smul_left, inner_smul_right, inner_centeredCoord_centeredCoord]; simp [sq]; ring
      · intro j _ hjk; rw [inner_smul_left, inner_smul_right, inner_centeredCoord_centeredCoord,
          ite_eq_right_iff.mpr fun h ↦ absurd h.symm hjk, mul_zero, mul_zero]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    simp_rw [hk]; rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp [b]; field_simp [hρ.ne', hR.ne', hT.ne']
  rw [streamingHydroLp_def]; change ‖(a • M + ∑ k : Fin d, b k • C k) + c • E‖ ^ 2 =
    r_ρ ^ 2 / ρ + ‖r_u‖ ^ 2 / (ρ * R * T) + ((d : ℝ) / (2 * T ^ 2)) * ρ * r_T ^ 2
  rw [norm_add_sq_real, hM_E, mul_zero, add_zero, norm_add_sq_real, hMC, mul_zero, add_zero,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
    norm_sq_maxwellianLp, norm_sq_maxwellianCenteredEnergyOrthogLp, hsum_norm]
  dsimp only [a, c]; field_simp [hρ.ne', hR.ne', hT.ne']
end HydroProps
section EulerHdProps
variable {d : ℕ} (hd : 1 ≤ d) {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ}
  (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (dt_ρ : ℝ) (dt_u : EuclideanSpace ℝ (Fin d))
  (dt_T : ℝ) (dρ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
  (du : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
  (dT : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
include hd
/-- **Fundamental Burnett--Sonine Decomposition of `streamingMaxwellianLp`** (`1 ≤ d`). -/
theorem streamingMaxwellianLp_eq_hydro_add_burnett_add_sonine :
    streamingMaxwellianLp R ρ u T hR hρ hT dt_ρ dt_u dt_T dρ du dT =
      streamingHydroLp R ρ u T hR hρ hT dt_ρ dt_u dt_T dρ du dT +
        shearBurnettLp R ρ u T hR hρ hT (deviatoricStrain du) +
        thermalSonineLp R ρ u T hR hρ hT (spatialGradVec dT) := by
  let H := streamingHydroLp R ρ u T hR hρ hT dt_ρ dt_u dt_T dρ du dT
  let B := shearBurnettLp R ρ u T hR hρ hT (deviatoricStrain du)
  let A := thermalSonineLp R ρ u T hR hρ hT (spatialGradVec dT)
  refine Lp.ext ((ae_eq_velWeightMeasure_iff hR hρ hT).mpr ?_)
  filter_upwards [coeFn_streamingMaxwellianLp hR hρ hT dt_ρ dt_u dt_T dρ du dT,
    (ae_eq_velWeightMeasure_iff hR hρ hT).mp (Lp.coeFn_add (H + B) A),
    (ae_eq_velWeightMeasure_iff hR hρ hT).mp (Lp.coeFn_add H B),
    coeFn_streamingHydroLp hR hρ hT dt_ρ dt_u dt_T dρ du dT,
    coeFn_shearBurnettLp hR hρ hT (deviatoricStrain du),
    coeFn_thermalSonineLp hR hρ hT (spatialGradVec dT)] with v hS ha1 ha2 hH hB hA
  dsimp only [Pi.add_apply] at ha1 ha2
  rw [hS, streamingMaxwellian_apply, streamingMaxwellianWeight_eq_hydro_add_burnett_add_sonine hd
    u hR.ne' hρ.ne' hT.ne' dt_ρ dt_u dt_T dρ dT du v]
  change _ = ((H + B) + A) v; rw [ha1, ha2, hH, hB, hA]; ring
/-- Orthogonal projection of `streamingMaxwellianLp` onto `N(L)` equals `streamingHydroLp`. -/
theorem collProj_streamingMaxwellianLp_eq :
    collProj R ρ u T (streamingMaxwellianLp R ρ u T hR hρ hT dt_ρ dt_u dt_T dρ du dT) =
      streamingHydroLp R ρ u T hR hρ hT dt_ρ dt_u dt_T dρ du dT := by
  rw [streamingMaxwellianLp_eq_hydro_add_burnett_add_sonine hd hR hρ hT, map_add, map_add,
    collProj_streamingHydroLp, collProj_shearBurnettLp, collProj_thermalSonineLp, add_zero,
    add_zero]
/-- Complementary projection `(I - Π) 𝒮 f^{(0)}` equals Burnett shear plus Sonine thermal. -/
theorem sub_collProj_streamingMaxwellianLp_eq :
    streamingMaxwellianLp R ρ u T hR hρ hT dt_ρ dt_u dt_T dρ du dT -
        collProj R ρ u T (streamingMaxwellianLp R ρ u T hR hρ hT dt_ρ dt_u dt_T dρ du dT) =
      shearBurnettLp R ρ u T hR hρ hT (deviatoricStrain du) +
        thermalSonineLp R ρ u T hR hρ hT (spatialGradVec dT) := by
  rw [collProj_streamingMaxwellianLp_eq hd hR hρ hT,
    streamingMaxwellianLp_eq_hydro_add_burnett_add_sonine hd hR hρ hT]; abel
/-- `streamingHydroLp = 0` iff the compressible Euler equations hold (`1 ≤ d`). -/
theorem streamingHydroLp_eq_zero_iff_euler :
    streamingHydroLp R ρ u T hR hρ hT dt_ρ dt_u dt_T dρ du dT = 0 ↔
      IsCompressibleEulerAt R ρ u T dt_ρ dt_u dt_T dρ du dT := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_sq_streamingHydroLp_eq hR hρ hT,
    isCompressibleEulerAt_iff, add_eq_zero_iff_of_nonneg (by positivity) (by positivity),
    add_eq_zero_iff_of_nonneg (by positivity) (by positivity)]
  simp [hR.ne', hρ.ne', hT.ne', hd_pos.ne', and_assoc]
/-- **Projection Identity Equivalence** (`1 ≤ d`): `Π(𝒮 f^{(0)}) = 0` iff Euler holds. -/
theorem collProj_streamingMaxwellianLp_eq_zero_iff_euler :
    collProj R ρ u T (streamingMaxwellianLp R ρ u T hR hρ hT dt_ρ dt_u dt_T dρ du dT) = 0 ↔
      IsCompressibleEulerAt R ρ u T dt_ρ dt_u dt_T dρ du dT := by
  rw [collProj_streamingMaxwellianLp_eq hd hR hρ hT]
  exact streamingHydroLp_eq_zero_iff_euler hd hR hρ hT dt_ρ dt_u dt_T dρ du dT
/-- Exact deviatoric second moment of `(I - Π) 𝒮 f^{(0)}` (`1 ≤ d`). -/
theorem deviatoricMomentCLM_sub_collProj_streamingMaxwellianLp :
    deviatoricMomentCLM R ρ u T hR hρ hT
        (streamingMaxwellianLp R ρ u T hR hρ hT dt_ρ dt_u dt_T dρ du dT -
          collProj R ρ u T (streamingMaxwellianLp R ρ u T hR hρ hT dt_ρ dt_u dt_T dρ du dT)) =
      (2 * ρ * R * T) • deviatoricStrain du := by
  rw [sub_collProj_streamingMaxwellianLp_eq hd hR hρ hT, map_add,
    deviatoricMomentCLM_shearBurnettLp hd hR hρ hT (isSymm_deviatoricStrain du)
      (trace_deviatoricStrain hd du), deviatoricMomentCLM_thermalSonineLp, add_zero]
/-- Exact deviatoric second moment of `𝒮 f^{(0)}` (`1 ≤ d`). -/
theorem deviatoricMomentCLM_streamingMaxwellianLp :
    deviatoricMomentCLM R ρ u T hR hρ hT
        (streamingMaxwellianLp R ρ u T hR hρ hT dt_ρ dt_u dt_T dρ du dT) =
      (2 * ρ * R * T) • deviatoricStrain du := by
  rw [deviatoricMomentCLM_eq_sub_collProj hR hρ hT]
  exact deviatoricMomentCLM_sub_collProj_streamingMaxwellianLp hd hR hρ hT dt_ρ dt_u dt_T dρ du dT
/-- Exact heat-flux third moment of `(I - Π) 𝒮 f^{(0)}` (`1 ≤ d`). -/
theorem heatFluxMomentCLM_sub_collProj_streamingMaxwellianLp :
    heatFluxMomentCLM R ρ u T hR hρ hT
        (streamingMaxwellianLp R ρ u T hR hρ hT dt_ρ dt_u dt_T dρ du dT -
          collProj R ρ u T (streamingMaxwellianLp R ρ u T hR hρ hT dt_ρ dt_u dt_T dρ du dT)) =
      (((d : ℝ) + 2) / 2 * ρ * R ^ 2 * T) • spatialGradVec dT := by
  rw [sub_collProj_streamingMaxwellianLp_eq hd hR hρ hT, map_add,
    heatFluxMomentCLM_shearBurnettLp, heatFluxMomentCLM_thermalSonineLp, zero_add]
end EulerHdProps
section EulerImplicits
variable {d : ℕ} (hd : 1 ≤ d) {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ}
  (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) {dt_ρ : ℝ} {dt_u : EuclideanSpace ℝ (Fin d)}
  {dt_T : ℝ} {dρ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
  {du : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
  {dT : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
include hd
/-- **Exact Euler Projection Vanishing** (`1 ≤ d`): Euler implies `Π(𝒮 f^{(0)}) = 0`. -/
theorem collProj_streamingMaxwellianLp_eq_zero_of_euler
    (hEuler : IsCompressibleEulerAt R ρ u T dt_ρ dt_u dt_T dρ du dT) :
    collProj R ρ u T (streamingMaxwellianLp R ρ u T hR hρ hT dt_ρ dt_u dt_T dρ du dT) = 0 :=
  (collProj_streamingMaxwellianLp_eq_zero_iff_euler hd hR hρ hT
    dt_ρ dt_u dt_T dρ du dT).mpr hEuler
/-- When `IsCompressibleEulerAt` holds (`1 ≤ d`), `streamingMaxwellianLp` lies in `N(L)ᗮ`. -/
theorem streamingMaxwellianLp_mem_orthog_of_euler
    (hEuler : IsCompressibleEulerAt R ρ u T dt_ρ dt_u dt_T dρ du dT) :
    streamingMaxwellianLp R ρ u T hR hρ hT dt_ρ dt_u dt_T dρ du dT ∈
      (collisionInvariantSubspace R ρ u T)ᗮ :=
  (collProj_eq_zero_iff R ρ u T).mp
    (collProj_streamingMaxwellianLp_eq_zero_of_euler hd hR hρ hT hEuler)
/-- When `IsCompressibleEulerAt` holds (`1 ≤ d`), `streamingMaxwellianLp` = Burnett + Sonine. -/
theorem streamingMaxwellianLp_eq_burnett_add_sonine_of_euler
    (hEuler : IsCompressibleEulerAt R ρ u T dt_ρ dt_u dt_T dρ du dT) :
    streamingMaxwellianLp R ρ u T hR hρ hT dt_ρ dt_u dt_T dρ du dT =
      shearBurnettLp R ρ u T hR hρ hT (deviatoricStrain du) +
        thermalSonineLp R ρ u T hR hρ hT (spatialGradVec dT) := by
  have h0 := (streamingHydroLp_eq_zero_iff_euler hd hR hρ hT dt_ρ dt_u dt_T dρ du dT).mpr hEuler
  rw [streamingMaxwellianLp_eq_hydro_add_burnett_add_sonine hd hR hρ hT, h0, zero_add]
/-- **$O(\varepsilon)$ Euler Compatibility Error Bound** (`1 ≤ d`). -/
theorem norm_collProj_streamingMaxwellianLp_le {C₁ C₂ C₃ ε : ℝ} (hε : 0 ≤ ε)
    (hr_ρ : |eulerMassResidual ρ u dt_ρ dρ du| ≤ C₁ * ε)
    (hr_u : ‖eulerMomentumResidual R ρ u T dt_u dρ dT du‖ ≤ C₂ * ε)
    (hr_T : |eulerTempResidual u T dt_T dT du| ≤ C₃ * ε) :
    ‖collProj R ρ u T (streamingMaxwellianLp R ρ u T hR hρ hT dt_ρ dt_u dt_T dρ du dT)‖ ≤
      √(C₁ ^ 2 / ρ + C₂ ^ 2 / (ρ * R * T) + ((d : ℝ) / (2 * T ^ 2)) * ρ * C₃ ^ 2) * ε := by
  have hK_nn : 0 ≤ C₁ ^ 2 / ρ + C₂ ^ 2 / (ρ * R * T) + ((d : ℝ) / (2 * T ^ 2)) * ρ * C₃ ^ 2 :=
    by positivity
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  rw [collProj_streamingMaxwellianLp_eq hd hR hρ hT, norm_sq_streamingHydroLp_eq hR hρ hT,
    mul_pow, Real.sq_sqrt hK_nn]
  have h1 : eulerMassResidual ρ u dt_ρ dρ du ^ 2 ≤ C₁ ^ 2 * ε ^ 2 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hr_ρ 2).trans_eq (mul_pow _ _ _)
  have h2 : ‖eulerMomentumResidual R ρ u T dt_u dρ dT du‖ ^ 2 ≤ C₂ ^ 2 * ε ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hr_u 2).trans_eq (mul_pow _ _ _)
  have h3 : eulerTempResidual u T dt_T dT du ^ 2 ≤ C₃ ^ 2 * ε ^ 2 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hr_T 2).trans_eq (mul_pow _ _ _)
  exact (by gcongr : _ ≤ (C₁ ^ 2 * ε ^ 2) / ρ + (C₂ ^ 2 * ε ^ 2) / (ρ * R * T) +
    ((d : ℝ) / (2 * T ^ 2)) * ρ * (C₃ ^ 2 * ε ^ 2)).trans_eq (by ring)
end EulerImplicits
private lemma inner_sonineCoordLp_right_of_mem_orthog {d : ℕ} {R ρ : ℝ}
    {u : EuclideanSpace ℝ (Fin d)} {T : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T)
    {g : WeightedVelL2 R ρ u T} (hg : g ∈ (collisionInvariantSubspace R ρ u T)ᗮ) (k : Fin d) :
    ⟪g, sonineCoordLp R ρ u T hR hρ hT k⟫_ℝ =
      (R * T)⁻¹ * heatFluxMomentCLM R ρ u T hR hρ hT g k := by
  have hcoe : (fun v ↦ ⟪g v, sonineCoordLp R ρ u T hR hρ hT k v⟫_ℝ) =ᵐ[velWeightMeasure R ρ u T]
      fun v ↦ (sonineCoordWeight R u T k v * maxwellianRT R ρ u T v) * g v := by
    filter_upwards [(ae_eq_velWeightMeasure_iff hR hρ hT).mpr
      (coeFn_sonineCoordLp (u := u) hR hρ hT k)] with v hv
    rw [RCLike.inner_apply, conj_trivial, hv]
  have hint_prod : ⟪g, sonineCoordLp R ρ u T hR hρ hT k⟫_ℝ =
      ∫ v, g v * sonineCoordWeight R u T k v := by
    have hm_inv : Measurable (fun v ↦ ENNReal.ofReal (maxwellianRT R ρ u T v)⁻¹) :=
      (measurable_maxwellianRT R ρ u T).inv.ennreal_ofReal
    have hwd : ∫ v, (sonineCoordWeight R u T k v * maxwellianRT R ρ u T v) * g v
          ∂velWeightMeasure R ρ u T =
        ∫ v, (sonineCoordWeight R u T k v * maxwellianRT R ρ u T v) * g v
          ∂(volume.withDensity fun v ↦ ENNReal.ofReal (maxwellianRT R ρ u T v)⁻¹) := rfl
    rw [L2.inner_def, integral_congr_ae hcoe, hwd, integral_withDensity_eq_integral_toReal_smul
      hm_inv (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_); dsimp only
    have hM := maxwellianRT_ne_zero (u := u) hR hρ hT v
    rw [smul_eq_mul,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (maxwellianRT_pos hR hρ hT v).le)]; field_simp
  have hint_heat : Integrable (fun v ↦ (1 / 2 : ℝ) * ‖v - u‖ ^ 2 * (v k - u k) * g v) volume :=
    (integrable_mul_of_weightedVelL2 hR hρ hT g
      (ψ := fun v ↦ (1 / 2 : ℝ) * ‖v - u‖ ^ 2 * (v k - u k)) (by fun_prop)
      (integrable_of_poly_bound_mul_maxwellianRT ρ u hR hT (by fun_prop) (C := 1) (m := 6)
        fun v ↦ by
          have h1 : |(1 / 2 : ℝ) * ‖v - u‖ ^ 2 * (v k - u k)| ≤ ‖v - u‖ ^ 3 := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
              abs_of_nonneg (sq_nonneg _)]
            have hle : ‖v - u‖ ^ 2 * |v k - u k| ≤ ‖v - u‖ ^ 3 :=
              (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (v - u) k) (sq_nonneg _)).trans_eq
                (by ring)
            linarith [mul_nonneg (sq_nonneg ‖v - u‖) (abs_nonneg (v k - u k))]
          rw [abs_pow]
          linarith [pow_le_pow_left₀ (abs_nonneg _) h1 2,
            pow_nonneg (norm_nonneg (v - u)) 6])).congr
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring)
  have hint_c : Integrable (fun v ↦ (v k - u k) * g v) volume :=
    (integrable_mul_of_weightedVelL2 hR hρ hT g (ψ := fun v ↦ v k - u k) (by fun_prop)
      (by simpa using integrable_sub_coord_pair_mul_maxwellianRT ρ u hR hT k k 2 0)).congr
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring)
  have hc0 : ∫ v, (v k - u k) * g v = 0 :=
    ((collProj_eq_zero_iff_centered_moments hR hρ hT).mp
      ((collProj_eq_zero_iff R ρ u T).mpr hg)).2.1 k
  rw [hint_prod, show (fun v ↦ g v * sonineCoordWeight R u T k v) =
      fun v ↦ (R * T)⁻¹ * ((1 / 2 : ℝ) * ‖v - u‖ ^ 2 * (v k - u k) * g v) -
        (((d : ℝ) + 2) / 2) * ((v k - u k) * g v) by
      ext v; rw [sonineCoordWeight_apply, div_eq_mul_inv]; ring,
    integral_sub (hint_heat.const_mul _) (hint_c.const_mul _), integral_const_mul,
    integral_const_mul, hc0, mul_zero, sub_zero, heatFluxMomentCLM_apply, heatFluxVector_apply]
/-- Exact `L²_v(M⁻¹ dv)` squared norm of `thermalSonineLp ... gT`. -/
theorem norm_sq_thermalSonineLp {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (gT : EuclideanSpace ℝ (Fin d)) :
    ‖thermalSonineLp R ρ u T hR hρ hT gT‖ ^ 2 = (((d : ℝ) + 2) / (2 * T)) * ρ * R * ‖gT‖ ^ 2 := by
  let A := thermalSonineLp R ρ u T hR hρ hT gT
  have hA := thermalSonineLp_mem_orthog (u := u) hR hρ hT gT
  rw [← real_inner_self_eq_norm_sq]; change ⟪A, thermalSonineLp R ρ u T hR hρ hT gT⟫_ℝ = _
  rw [thermalSonineLp_def, inner_sum]
  have hk (k : Fin d) : ⟪A, (gT k / T) • sonineCoordLp R ρ u T hR hρ hT k⟫_ℝ =
      (((d : ℝ) + 2) / (2 * T)) * ρ * R * gT k ^ 2 := by
    rw [inner_smul_right, inner_sonineCoordLp_right_of_mem_orthog hR hρ hT hA k]
    change (gT k / T) * ((R * T)⁻¹ * (heatFluxMomentCLM R ρ u T hR hρ hT A k)) = _
    rw [heatFluxMomentCLM_thermalSonineLp hR hρ hT gT, PiLp.smul_apply, smul_eq_mul]
    field_simp [hR.ne', hT.ne']
  simp_rw [hk, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
/-- `shearBurnettLp` and `thermalSonineLp` are orthogonal in `WeightedVelL2` by parity. -/
theorem inner_shearBurnettLp_thermalSonineLp {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)}
    {T : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (S : Matrix (Fin d) (Fin d) ℝ)
    (gT : EuclideanSpace ℝ (Fin d)) :
    ⟪shearBurnettLp R ρ u T hR hρ hT S, thermalSonineLp R ρ u T hR hρ hT gT⟫_ℝ = 0 := by
  have hB := shearBurnettLp_mem_orthog (u := u) hR hρ hT S
  rw [thermalSonineLp_def, inner_sum]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [inner_smul_right, inner_sonineCoordLp_right_of_mem_orthog hR hρ hT hB k,
    heatFluxMomentCLM_shearBurnettLp hR hρ hT S, PiLp.zero_apply, mul_zero, mul_zero]
/-- Exact `L²_v(M⁻¹ dv)` squared norm of `shearBurnettLp ... S` (`1 ≤ d`). -/
theorem norm_sq_shearBurnettLp {d : ℕ} (hd : 1 ≤ d) {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)}
    {T : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) {S : Matrix (Fin d) (Fin d) ℝ}
    (hSymm : S.IsSymm) (hTrace : S.trace = 0) :
    ‖shearBurnettLp R ρ u T hR hρ hT S‖ ^ 2 = 2 * ρ * ‖S‖ ^ 2 := by
  let B := shearBurnettLp R ρ u T hR hρ hT S
  rw [← real_inner_self_eq_norm_sq]; change ⟪B, shearBurnettLp R ρ u T hR hρ hT S⟫_ℝ = _
  rw [shearBurnettLp_def, inner_smul_right, inner_sum]
  have hrow (i : Fin d) : ⟪B, ∑ j : Fin d, S i j • deviatoricQuadLp R ρ u T hR hρ hT i j⟫_ℝ =
      ∑ j : Fin d, 2 * ρ * R * T * (S i j * S i j) := by
    rw [inner_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_right, inner_deviatoricQuadLp_right hR hρ hT B i j]
    change S i j * (deviatoricMomentCLM R ρ u T hR hρ hT B i j) = _
    rw [deviatoricMomentCLM_shearBurnettLp hd hR hρ hT hSymm hTrace,
      Matrix.smul_apply, smul_eq_mul]; ring
  simp_rw [hrow, ← Finset.mul_sum, ← Matrix.frobenius_real_inner_eq_sum_mul,
    real_inner_self_eq_norm_sq]; have hRT : R * T ≠ 0 := (mul_pos hR hT).ne'; field_simp [hRT]
section NormPythagAndBounds
variable {d : ℕ} (hd : 1 ≤ d) {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)} {T : ℝ}
  (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (dt_ρ : ℝ) (dt_u : EuclideanSpace ℝ (Fin d))
  (dt_T : ℝ) (dρ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
  (du : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
  (dT : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
include hd
/-- **Exact Pythagorean Norm Identity for `streamingMaxwellianLp`** (`1 ≤ d`). -/
theorem norm_sq_streamingMaxwellianLp_eq :
    ‖streamingMaxwellianLp R ρ u T hR hρ hT dt_ρ dt_u dt_T dρ du dT‖ ^ 2 =
      ‖streamingHydroLp R ρ u T hR hρ hT dt_ρ dt_u dt_T dρ du dT‖ ^ 2 +
        2 * ρ * ‖deviatoricStrain du‖ ^ 2 +
        (((d : ℝ) + 2) / (2 * T)) * ρ * R * ‖spatialGradVec dT‖ ^ 2 := by
  let H := streamingHydroLp R ρ u T hR hρ hT dt_ρ dt_u dt_T dρ du dT
  let B := shearBurnettLp R ρ u T hR hρ hT (deviatoricStrain du)
  let A := thermalSonineLp R ρ u T hR hρ hT (spatialGradVec dT)
  have hH_BA : ⟪H, B + A⟫_ℝ = 0 := (Submodule.mem_orthogonal _ _).mp
    (Submodule.add_mem _ (shearBurnettLp_mem_orthog hR hρ hT _)
      (thermalSonineLp_mem_orthog hR hρ hT _)) H
    (streamingHydroLp_mem_collisionInvariantSubspace hR hρ hT dt_ρ dt_u dt_T dρ du dT)
  rw [streamingMaxwellianLp_eq_hydro_add_burnett_add_sonine hd hR hρ hT]
  change ‖(H + B) + A‖ ^ 2 = _
  rw [add_assoc, norm_add_sq_real, hH_BA, mul_zero, add_zero, norm_add_sq_real,
    inner_shearBurnettLp_thermalSonineLp, mul_zero, add_zero, norm_sq_shearBurnettLp hd hR hρ hT
      (isSymm_deviatoricStrain du) (trace_deviatoricStrain hd du),
    norm_sq_thermalSonineLp hR hρ hT, add_assoc]
omit hd hR hρ hT dt_ρ dt_u dt_T dρ du dT in
private lemma le_sum_five_of_sq {x a b c d e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd' : 0 ≤ d) (he : 0 ≤ e) (hx : x ^ 2 ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2) :
    x ≤ a + b + c + d + e := by
  rcases le_or_gt x 0 with hx0 | hx0
  · exact hx0.trans (by positivity)
  · exact (pow_le_pow_iff_left₀ hx0.le (by positivity) two_ne_zero).mp (by nlinarith)
/-- Explicit `L²_v(M⁻¹ dv)` streaming norm bound (`1 ≤ d`). -/
theorem norm_streamingMaxwellianLp_le :
    ‖streamingMaxwellianLp R ρ u T hR hρ hT dt_ρ dt_u dt_T dρ du dT‖ ≤
      (|dt_ρ| + ‖dρ‖ * ‖u‖ + ρ * (d : ℝ) * ‖du‖) / √ρ +
        (ρ * (‖dt_u‖ + ‖du‖ * ‖u‖) + R * T * ‖dρ‖ + ρ * R * ‖dT‖) / √(ρ * R * T) +
        √((d : ℝ) * ρ / 2) * ((|dt_T| + ‖dT‖ * ‖u‖ + 2 * T * ‖du‖) / T) +
        √(2 * ρ * (d : ℝ)) * ‖du‖ + √(((d : ℝ) + 2) * ρ * R / (2 * T)) * ‖dT‖ := by
  let p := (|dt_ρ| + ‖dρ‖ * ‖u‖ + ρ * (d : ℝ) * ‖du‖) / √ρ
  let q := (ρ * (‖dt_u‖ + ‖du‖ * ‖u‖) + R * T * ‖dρ‖ + ρ * R * ‖dT‖) / √(ρ * R * T)
  let r := √((d : ℝ) * ρ / 2) * ((|dt_T| + ‖dT‖ * ‖u‖ + 2 * T * ‖du‖) / T)
  let s := √(2 * ρ * (d : ℝ)) * ‖du‖; let t := √(((d : ℝ) + 2) * ρ * R / (2 * T)) * ‖dT‖
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd; have hdiv := abs_velocityDivergence_le du
  have hrρ : |eulerMassResidual ρ u dt_ρ dρ du| ≤ |dt_ρ| + ‖dρ‖ * ‖u‖ + ρ * (d : ℝ) * ‖du‖ := by
    rw [eulerMassResidual_def]
    linarith [abs_add_le (dt_ρ + dρ u) (ρ * velocityDivergence du), abs_add_le dt_ρ (dρ u),
      show |dρ u| ≤ ‖dρ‖ * ‖u‖ by simpa [Real.norm_eq_abs] using dρ.le_opNorm u,
      show |ρ * velocityDivergence du| ≤ ρ * (d : ℝ) * ‖du‖ by
        rw [abs_mul, abs_of_pos hρ, mul_assoc]; exact mul_le_mul_of_nonneg_left hdiv hρ.le]
  have hru : ‖eulerMomentumResidual R ρ u T dt_u dρ dT du‖ ≤
      ρ * (‖dt_u‖ + ‖du‖ * ‖u‖) + R * T * ‖dρ‖ + ρ * R * ‖dT‖ := by
    rw [eulerMomentumResidual_def]
    have h1 : ‖ρ • (dt_u + du u)‖ ≤ ρ * (‖dt_u‖ + ‖du‖ * ‖u‖) := by
      rw [norm_smul, Real.norm_of_nonneg hρ.le]
      exact mul_le_mul_of_nonneg_left
        ((norm_add_le _ _).trans (add_le_add le_rfl (du.le_opNorm u))) hρ.le
    have h2 : ‖(R * T) • spatialGradVec dρ‖ = R * T * ‖dρ‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_spatialGradVec_eq]
    have h3 : ‖(ρ * R) • spatialGradVec dT‖ = ρ * R * ‖dT‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_spatialGradVec_eq]
    linarith [norm_add_le (ρ • (dt_u + du u) + (R * T) • spatialGradVec dρ)
      ((ρ * R) • spatialGradVec dT),
      norm_add_le (ρ • (dt_u + du u)) ((R * T) • spatialGradVec dρ)]
  have hrT : |eulerTempResidual u T dt_T dT du| ≤ |dt_T| + ‖dT‖ * ‖u‖ + 2 * T * ‖du‖ := by
    rw [eulerTempResidual_def]
    linarith [abs_add_le (dt_T + dT u) ((2 / (d : ℝ)) * T * velocityDivergence du),
      abs_add_le dt_T (dT u),
      show |dT u| ≤ ‖dT‖ * ‖u‖ by simpa [Real.norm_eq_abs] using dT.le_opNorm u,
      show |(2 / (d : ℝ)) * T * velocityDivergence du| ≤ 2 * T * ‖du‖ by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact (mul_le_mul_of_nonneg_left hdiv (by positivity)).trans_eq
          (by field_simp [hd_pos.ne'])]
  refine le_sum_five_of_sq (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) ?_
  rw [norm_sq_streamingMaxwellianLp_eq hd hR hρ hT, norm_sq_streamingHydroLp_eq hR hρ hT]
  refine add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) ?_
  · rw [show p ^ 2 = (|dt_ρ| + ‖dρ‖ * ‖u‖ + ρ * (d : ℝ) * ‖du‖) ^ 2 / ρ by
      dsimp [p]; rw [div_pow, Real.sq_sqrt hρ.le], ← sq_abs (eulerMassResidual ρ u dt_ρ dρ du)]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hrρ 2) hρ.le
  · rw [show q ^ 2 = (ρ * (‖dt_u‖ + ‖du‖ * ‖u‖) + R * T * ‖dρ‖ + ρ * R * ‖dT‖) ^ 2 /
        (ρ * R * T) by dsimp [q]; rw [div_pow, Real.sq_sqrt (by positivity)]]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hru 2) (by positivity)
  · rw [show r ^ 2 = ((d : ℝ) * ρ / 2) * ((|dt_T| + ‖dT‖ * ‖u‖ + 2 * T * ‖du‖) / T) ^ 2 by
      dsimp [r]; rw [mul_pow, Real.sq_sqrt (by positivity)],
      div_pow, ← sq_abs (eulerTempResidual u T dt_T dT du)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hrT 2)
      (by positivity)).trans_eq (by field_simp [hT.ne'])
  · rw [show s ^ 2 = (2 * ρ * (d : ℝ)) * ‖du‖ ^ 2 by
      dsimp [s]; rw [mul_pow, Real.sq_sqrt (by positivity)]]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (norm_deviatoricStrain_le du) 2) (by positivity)).trans_eq
      (by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring)
  · rw [show t ^ 2 = (((d : ℝ) + 2) * ρ * R / (2 * T)) * ‖dT‖ ^ 2 by
      dsimp [t]; rw [mul_pow, Real.sq_sqrt (by positivity)], norm_spatialGradVec_eq]
    exact le_of_eq (by ring)
end NormPythagAndBounds
end EulerAndProjection
end Papers.arxiv_2511_05514
