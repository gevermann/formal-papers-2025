module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kansei Ushiyama, Shun Sato, Takayasu
   Matsuo, "Essential Convergence Rates of Continuous-Time Models for Optimization Methods",
   arXiv:2512.23317, https://arxiv.org/abs/2512.23317v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_23317.Defs
public import Papers.arxiv_2512_23317.SpectralBlocks

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Section 4.3: Shifted-Gradient Accelerated ODE and $1$-Essentiality

Formalization of the vector field `\eqref{NAGS}`, its $b$-dependent $1$-essential time rescaling
`nagsEssentialScale`, its spatial Jacobian `blockTwoOp` decomposition, spectral radius bounds, and
$1$-essentiality from Section 4.3 (L860–899) of Ushiyama, Sato, and Matsuo,
*"Essential Convergence Rates of Continuous-Time Models for Optimization Methods"*
(`arXiv:2512.23317`), using only standard Lean axioms.

Equivalence with `\eqref{ODEshifted}`, asymptotic gradient-norm decay rates, and optimality at
$b = 2/\sqrt{L}$ appear in `Papers.arxiv_2512_23317.ShiftedNesterovRate`, and the Case 1
finite-time counterexample for `\eqref{eq:rate:NAGS}` / L873 appears in
`Papers.arxiv_2512_23317.ShiftedNesterovCounterexample`.

## Source correspondence

* `arxiv.tex` Section 4.3 (`\eqref{NAGS}`, L860–899): `nagsShiftCoord`, `nagsVec`,
  `nagsEssentialScale`, `nagsEssentialSlope`, `isTimeRescaling_nagsEssentialScale`,
  `vecFieldJacobian_nagsVec`, `vecFieldSpectralRadius_nagsVec_le`,
  `vecFieldSpectralRadius_nagsVec_quadObj_tendsto`, `isEssentialDynamics_nags`.

## Formalization Notes

None in this module; see `ShiftedNesterovRate` and `ShiftedNesterovCounterexample` for the Case 1
erratum on L873 / L186.
-/

public section

open Filter Set Topology
open scoped ENNReal

namespace Papers.arxiv_2512_23317

/-! ### 1. Spectrum helper -/

section Helpers

private theorem mem_complexifiedSpectrum_smul_id {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (c : ℝ) :
    (c : ℂ) ∈ Dynamics.complexifiedSpectrum (c • (LinearMap.id : E →ₗ[ℝ] E)) := by
  rw [Dynamics.mem_complexifiedSpectrum_iff, spectrum.mem_iff]
  have hbase : (c • (LinearMap.id : E →ₗ[ℝ] E)).baseChange ℂ =
      algebraMap ℂ (Module.End ℂ (TensorProduct ℝ ℂ E)) (c : ℂ) := by
    refine LinearMap.ext fun t ↦ TensorProduct.inductionOn t ?_ ?_
    · intro a v
      simp only [LinearMap.baseChange_tmul, LinearMap.smul_apply, LinearMap.id_coe, id_eq,
        Module.algebraMap_end_apply, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      rw [Complex.real_smul, smul_eq_mul]
    · intro x y hx hy
      rw [map_add, map_add, hx, hy]
  rw [hbase, sub_self]
  have hpos : 0 < Module.finrank ℂ (TensorProduct ℝ ℂ E) := by
    simpa [Module.finrank_tensorProduct] using (Module.finrank_pos (R := ℝ) (M := E))
  have : Nontrivial (TensorProduct ℝ ℂ E) := Module.finrank_pos_iff.1 hpos
  exact not_isUnit_zero

end Helpers

/-! ### 2. Shifted-gradient accelerated ODE (`\eqref{NAGS}`) and essential time scale -/

section NagsDefinitions

variable {E : Type*}

/-- Shifted-gradient evaluation point $z(t) = (1 - \frac{2b}{\alpha(t)}) x + \frac{2b}{\alpha(t)} v$
appearing inside `\nabla f` in `\eqref{NAGS}`. -/
noncomputable def nagsShiftCoord [AddCommGroup E] [Module ℝ E]
    (b : ℝ) (a : ℝ) (y : E × E) : E :=
  (1 - 2 * b / a) • y.1 + (2 * b / a) • y.2

/-- Definitional unfolding of `nagsShiftCoord`. -/
theorem nagsShiftCoord_def [AddCommGroup E] [Module ℝ E] (b a : ℝ) (y : E × E) :
    nagsShiftCoord b a y = (1 - 2 * b / a) • y.1 + (2 * b / a) • y.2 := by
  rfl

/-- Pointwise evaluation of `nagsShiftCoord`. -/
@[simp, grind =]
theorem nagsShiftCoord_apply [AddCommGroup E] [Module ℝ E] (b a : ℝ) (y : E × E) :
    nagsShiftCoord b a y = (1 - 2 * b / a) • y.1 + (2 * b / a) • y.2 := by
  rfl

/-- Alternate expression $z = x + \frac{2b}{\alpha(t)} (v - x)$ for `nagsShiftCoord`. -/
theorem nagsShiftCoord_eq_add_smul_sub [AddCommGroup E] [Module ℝ E] (b a : ℝ) (y : E × E) :
    nagsShiftCoord b a y = y.1 + (2 * b / a) • (y.2 - y.1) := by
  rw [nagsShiftCoord_apply, sub_smul, one_smul, smul_sub]
  abel

/-- Rescaled ODE vector field `\eqref{NAGS}` (Section 4.3, L863–866):
$\dot{x} = \frac{2 \dot{\alpha}(t)}{\alpha(t)}(v - x)$,
$\dot{v} = -\frac{\alpha(t) \dot{\alpha}(t)}{2} \nabla f\big((1 - \frac{2b}{\alpha(t)}) x +
\frac{2b}{\alpha(t)} v\big)$. -/
noncomputable def nagsVec [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (b : ℝ) (α : ℝ → ℝ) (f : E → ℝ) (y : E × E) (t : ℝ) : E × E :=
  ((2 * deriv α t / α t) • (y.2 - y.1),
    -((α t * deriv α t) / 2) • gradient f (nagsShiftCoord b (α t) y))

/-- Definitional unfolding of `nagsVec`. -/
theorem nagsVec_def [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (b : ℝ) (α : ℝ → ℝ) (f : E → ℝ) :
    nagsVec b α f = fun y t ↦
      ((2 * deriv α t / α t) • (y.2 - y.1),
        -((α t * deriv α t) / 2) • gradient f (nagsShiftCoord b (α t) y)) := by
  rfl

/-- Pointwise evaluation of `nagsVec`. -/
@[simp, grind =]
theorem nagsVec_apply [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (b : ℝ) (α : ℝ → ℝ) (f : E → ℝ) (y : E × E) (t : ℝ) :
    nagsVec b α f y t =
      ((2 * deriv α t / α t) • (y.2 - y.1),
        -((α t * deriv α t) / 2) • gradient f (nagsShiftCoord b (α t) y)) := by
  rfl

/-- Essential time-rescaling $\alpha(t)$ for `\eqref{NAGS}` (L892, L899):
$t / \sqrt{L}$ when $b \le 2 / \sqrt{L}$, and
$2 t / (b L + \sqrt{(b L)^2 - 4 L})$ when $b > 2 / \sqrt{L}$. -/
noncomputable def nagsEssentialScale (b L t : ℝ) : ℝ :=
  if b ≤ 2 / Real.sqrt L then t / Real.sqrt L
  else 2 * t / (b * L + Real.sqrt ((b * L) ^ 2 - 4 * L))

/-- Definitional unfolding of `nagsEssentialScale`. -/
theorem nagsEssentialScale_def (b L : ℝ) :
    nagsEssentialScale b L = fun t ↦
      if b ≤ 2 / Real.sqrt L then t / Real.sqrt L
      else 2 * t / (b * L + Real.sqrt ((b * L) ^ 2 - 4 * L)) := by
  rfl

/-- Pointwise evaluation of `nagsEssentialScale`. -/
@[simp, grind =]
theorem nagsEssentialScale_apply (b L t : ℝ) :
    nagsEssentialScale b L t =
      if b ≤ 2 / Real.sqrt L then t / Real.sqrt L
      else 2 * t / (b * L + Real.sqrt ((b * L) ^ 2 - 4 * L)) := by
  rfl

/-- Essential scale slope `nagsEssentialSlope b L` such that
`nagsEssentialScale b L t = nagsEssentialSlope b L * t`. -/
noncomputable def nagsEssentialSlope (b L : ℝ) : ℝ :=
  if b ≤ 2 / Real.sqrt L then 1 / Real.sqrt L
  else 2 / (b * L + Real.sqrt ((b * L) ^ 2 - 4 * L))

/-- Definitional unfolding of `nagsEssentialSlope`. -/
theorem nagsEssentialSlope_def (b L : ℝ) :
    nagsEssentialSlope b L =
      if b ≤ 2 / Real.sqrt L then 1 / Real.sqrt L
      else 2 / (b * L + Real.sqrt ((b * L) ^ 2 - 4 * L)) := by
  rfl

/-- `nagsEssentialSlope b L` is strictly positive for `0 < b` and `0 < L`. -/
theorem nagsEssentialSlope_pos {b L : ℝ} (hb : 0 < b) (hL : 0 < L) :
    0 < nagsEssentialSlope b L := by
  rw [nagsEssentialSlope_def]
  split_ifs
  · exact div_pos one_pos (Real.sqrt_pos.2 hL)
  · have h1 : 0 < b * L := mul_pos hb hL
    have h2 : 0 ≤ Real.sqrt ((b * L) ^ 2 - 4 * L) := Real.sqrt_nonneg _
    exact div_pos two_pos (by linarith)

/-- `nagsEssentialScale b L t = nagsEssentialSlope b L * t`. -/
theorem nagsEssentialScale_eq_slope_mul (b L t : ℝ) :
    nagsEssentialScale b L t = nagsEssentialSlope b L * t := by
  rw [nagsEssentialScale_apply, nagsEssentialSlope_def]
  split_ifs <;> ring

/-- Derivative of `nagsEssentialScale b L` is constantly `nagsEssentialSlope b L`. -/
@[simp]
theorem deriv_nagsEssentialScale (b L t : ℝ) :
    deriv (nagsEssentialScale b L) t = nagsEssentialSlope b L := by
  have heq : nagsEssentialScale b L = fun s ↦ nagsEssentialSlope b L * s :=
    funext (nagsEssentialScale_eq_slope_mul b L)
  rw [heq]
  have hd : HasDerivAt (fun s : ℝ ↦ nagsEssentialSlope b L * s) (nagsEssentialSlope b L) t := by
    simpa using (hasDerivAt_id t).const_mul (nagsEssentialSlope b L)
  exact hd.deriv

/-- `nagsEssentialScale b L` is a valid time-rescaling whenever `0 < b` and `0 < L`. -/
theorem isTimeRescaling_nagsEssentialScale {b L : ℝ} (hb : 0 < b) (hL : 0 < L) :
    IsTimeRescaling (nagsEssentialScale b L) := by
  have heq : nagsEssentialScale b L = fun t ↦ nagsEssentialSlope b L * t :=
    funext (nagsEssentialScale_eq_slope_mul b L)
  rw [heq]
  exact IsTimeRescaling.linear (nagsEssentialSlope_pos hb hL)

end NagsDefinitions

/-! ### 3. Jacobian, complexified spectrum, and $1$-essentiality -/

section NagsEssential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Spatial Jacobian of `nagsVec b α f` at `(y, t)` equals
`blockTwoOp (TauCeti.hessianOperator f z).toLinearMap` where `z = nagsShiftCoord b (α t) y`. -/
theorem vecFieldJacobian_nagsVec [CompleteSpace E] {b : ℝ} {α : ℝ → ℝ} {f : E → ℝ}
    {y : E × E} {t : ℝ}
    (hc2 : ContDiffAt ℝ 2 f (nagsShiftCoord b (α t) y)) :
    vecFieldJacobian (nagsVec b α f) y t =
      blockTwoOp (TauCeti.hessianOperator f (nagsShiftCoord b (α t) y)).toLinearMap
        (-(2 * deriv α t / α t)) (2 * deriv α t / α t)
        (-((α t * deriv α t) / 2) * (1 - 2 * b / α t)) 0
        (-((α t * deriv α t) / 2) * (2 * b / α t)) 0 := by
  let a : ℝ := 2 * deriv α t / α t
  let c₀ : ℝ := -((α t * deriv α t) / 2)
  let w₁ : ℝ := 1 - 2 * b / α t
  let w₂ : ℝ := 2 * b / α t
  let H := TauCeti.hessianOperator f (nagsShiftCoord b (α t) y)
  have h1 : HasFDerivAt (fun z : E × E ↦ a • (z.2 - z.1))
      (a • (ContinuousLinearMap.snd ℝ E E - ContinuousLinearMap.fst ℝ E E)) y :=
    (hasFDerivAt_snd.sub hasFDerivAt_fst).const_smul a
  have hshift : HasFDerivAt (fun z : E × E ↦ nagsShiftCoord b (α t) z)
      (w₁ • ContinuousLinearMap.fst ℝ E E + w₂ • ContinuousLinearMap.snd ℝ E E) y := by
    have heq : (fun z : E × E ↦ nagsShiftCoord b (α t) z) =
        fun z : E × E ↦ w₁ • z.1 + w₂ • z.2 := rfl
    rw [heq]
    exact (hasFDerivAt_fst.const_smul w₁).add (hasFDerivAt_snd.const_smul w₂)
  have h2 : HasFDerivAt (fun z : E × E ↦ c₀ • gradient f (nagsShiftCoord b (α t) z))
      (c₀ • (H.comp (w₁ • ContinuousLinearMap.fst ℝ E E +
        w₂ • ContinuousLinearMap.snd ℝ E E))) y := by
    have hgrad := hc2.hasFDerivAt_gradient.comp y hshift
    exact hgrad.const_smul c₀
  have hprod : HasFDerivAt (fun z : E × E ↦ nagsVec b α f z t)
      ((a • (ContinuousLinearMap.snd ℝ E E - ContinuousLinearMap.fst ℝ E E)).prod
        (c₀ • (H.comp (w₁ • ContinuousLinearMap.fst ℝ E E +
          w₂ • ContinuousLinearMap.snd ℝ E E)))) y := by
    have heq : (fun z : E × E ↦ nagsVec b α f z t) =
        fun z : E × E ↦ (a • (z.2 - z.1), c₀ • gradient f (nagsShiftCoord b (α t) z)) := rfl
    rw [heq]
    exact h1.prodMk h2
  rw [vecFieldJacobian_def, hprod.fderiv]
  refine LinearMap.ext fun ⟨dx, dv⟩ ↦ Prod.ext ?_ ?_
  · simp [blockTwoOp_apply, a, sub_eq_add_neg, add_comm, neg_smul]
  · simp [blockTwoOp_apply, ContinuousLinearMap.coe_coe, smul_add, smul_smul, c₀, w₁, w₂, H]

private theorem nags_charpoly_eq {z lam : ℂ} {d α b : ℝ} (hα : α ≠ 0)
    (hz : (z - ((-(2 * d / α) : ℝ) : ℂ)) *
        (z - (((0 : ℝ) : ℂ) + ((-((α * d) / 2) * (2 * b / α) : ℝ) : ℂ) * lam)) -
        ((2 * d / α : ℝ) : ℂ) *
          (((0 : ℝ) : ℂ) + ((-((α * d) / 2) * (1 - 2 * b / α) : ℝ) : ℂ) * lam) = 0) :
    z ^ 2 + 2 * (d : ℂ) * ((1 / α + b * lam / 2 : ℂ)) * z + (d : ℂ) ^ 2 * lam = 0 := by
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hα
  push_cast at hz ⊢
  field_simp [hαC] at hz ⊢
  linear_combination hz

private theorem nags_charpoly_iff_of_pos {z lam : ℂ} {d α b : ℝ} (hα : α ≠ 0) (hd : d ≠ 0) :
    ((z - ((-(2 * d / α) : ℝ) : ℂ)) *
        (z - (((0 : ℝ) : ℂ) + ((-((α * d) / 2) * (2 * b / α) : ℝ) : ℂ) * lam)) -
        ((2 * d / α : ℝ) : ℂ) *
          (((0 : ℝ) : ℂ) + ((-((α * d) / 2) * (1 - 2 * b / α) : ℝ) : ℂ) * lam) = 0) ↔
      ((z / d) ^ 2 + 2 * ((1 / α : ℂ) + (b : ℂ) * lam / 2) * (z / d) + lam = 0) := by
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hα
  have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd
  constructor
  · intro hz
    have hq := nags_charpoly_eq hα hz
    have hid : (d : ℂ) ^ 2 * ((z / d) ^ 2 + 2 * ((1 / α : ℂ) + (b : ℂ) * lam / 2) * (z / d) + lam) =
        z ^ 2 + 2 * (d : ℂ) * ((1 / α + b * lam / 2 : ℂ)) * z + (d : ℂ) ^ 2 * lam := by
      field_simp [hdC, hαC]
    rw [← hid, mul_eq_zero] at hq
    exact hq.resolve_left (pow_ne_zero 2 hdC)
  · intro hz
    push_cast at hz ⊢
    have hq : z ^ 2 + 2 * (d : ℂ) * ((1 / (α : ℂ) + (b : ℂ) * lam / 2)) * z +
        (d : ℂ) ^ 2 * lam = 0 := by
      have hid : z ^ 2 + 2 * (d : ℂ) * ((1 / (α : ℂ) + (b : ℂ) * lam / 2)) * z +
          (d : ℂ) ^ 2 * lam =
          (d : ℂ) ^ 2 * ((z / d) ^ 2 + 2 * (1 / (α : ℂ) + (b : ℂ) * lam / 2) * (z / d) + lam) := by
        field_simp [hdC, hαC]
      rw [hid, hz, mul_zero]
    field_simp [hαC] at hq ⊢
    linear_combination hq

/-- Spectral radius upper bound for `nagsVec b α f` on $\mathcal{S}_{0, L}$ (L887–889):
$\rho(\partial g / \partial y) \le \dot{\alpha}(t) \cdot \big(R(b, L) + \frac{1}{\alpha(t)} +
\sqrt{\frac{1}{\alpha(t)^2} + \frac{b L}{\alpha(t)}}\big)$, where
$R(b, L) = \sqrt{L}$ if $b \le 2/\sqrt{L}$ and $(b L + \sqrt{(b L)^2 - 4 L}) / 2$ otherwise. -/
theorem vecFieldSpectralRadius_nagsVec_le [FiniteDimensional ℝ E] {b L : ℝ} {α : ℝ → ℝ}
    {f : E → ℝ} {y : E × E} {t : ℝ} (hb : 0 < b) (hL : 0 < L)
    (hf : SmoothStronglyConvex 0 L f) (hc2 : ContDiffAt ℝ 2 f (nagsShiftCoord b (α t) y))
    (hα : 0 < α t) (hdα : 0 ≤ deriv α t) :
    vecFieldSpectralRadius (nagsVec b α f) y t ≤
      deriv α t * ((if b ≤ 2 / Real.sqrt L then Real.sqrt L
          else (b * L + Real.sqrt ((b * L) ^ 2 - 4 * L)) / 2) +
        1 / α t + Real.sqrt ((1 / α t) ^ 2 + b * L * (1 / α t))) := by
  let R : ℝ := if b ≤ 2 / Real.sqrt L then Real.sqrt L
    else (b * L + Real.sqrt ((b * L) ^ 2 - 4 * L)) / 2
  let η : ℝ := 1 / α t
  have hη : 0 ≤ η := div_nonneg zero_le_one hα.le
  have hR : 0 ≤ R := by
    simp only [R]
    split_ifs
    · exact Real.sqrt_nonneg L
    · positivity
  have hbd_nn : 0 ≤ deriv α t * (R + η + Real.sqrt (η ^ 2 + b * L * η)) :=
    mul_nonneg hdα (by positivity)
  by_cases hnt : Nontrivial E
  · rw [vecFieldSpectralRadius_def, vecFieldJacobian_nagsVec hc2]
    refine linearSpectralRadius_le_of_forall_mem hbd_nn fun z hz ↦ ?_
    rw [mem_complexifiedSpectrum_blockTwoOp_iff] at hz
    obtain ⟨lam, hlam_spec, hquad⟩ := hz
    obtain ⟨him, hlow, hupp⟩ :=
      mem_complexifiedSpectrum_hessianOperator_mem_Icc hf hc2 hlam_spec
    have hlam_eq : lam = (lam.re : ℂ) := Complex.ext rfl (by simp [him])
    rw [hlam_eq] at hquad
    rcases hdα.eq_or_lt with hd0 | hd_pos
    · have hquad0 := nags_charpoly_eq hα.ne' hquad
      rw [← hd0] at hquad0
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_pow (by norm_num : 2 ≠ 0),
        add_zero, pow_eq_zero_iff (by norm_num : 2 ≠ 0)] at hquad0
      rw [hquad0, norm_zero]
      exact hbd_nn
    · have hq := (nags_charpoly_iff_of_pos hα.ne' hd_pos.ne').1 hquad
      have hq' : (z / ((deriv α t : ℝ) : ℂ)) ^ 2 +
          2 * ((η + b * lam.re / 2 : ℝ) : ℂ) * (z / ((deriv α t : ℝ) : ℂ)) + (lam.re : ℂ) = 0 := by
        dsimp only [η]; push_cast; exact hq
      have hw := norm_le_of_nags_quadratic hη hb hL hlow hupp hq'
      have hnorm : ‖z / ((deriv α t : ℝ) : ℂ)‖ = ‖z‖ / deriv α t := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hdα]
      rw [hnorm, div_le_iff₀ hd_pos] at hw
      rwa [mul_comm (deriv α t)]
  · have : Subsingleton E := not_nontrivial_iff_subsingleton.1 hnt
    have hzero : vecFieldJacobian (nagsVec b α f) y t = 0 := Subsingleton.elim _ _
    rw [vecFieldSpectralRadius_def, hzero, linearSpectralRadius_zero]
    exact hbd_nn

private theorem nagsSlope_mul_radius {b L : ℝ} (hb : 0 < b) (hL : 0 < L) :
    nagsEssentialSlope b L * (if b ≤ 2 / Real.sqrt L then Real.sqrt L
      else (b * L + Real.sqrt ((b * L) ^ 2 - 4 * L)) / 2) = 1 := by
  rw [nagsEssentialSlope_def]
  split_ifs
  · have hs : Real.sqrt L ≠ 0 := (Real.sqrt_pos.2 hL).ne'
    field_simp [hs]
  · have hs : 0 < b * L + Real.sqrt ((b * L) ^ 2 - 4 * L) :=
      add_pos_of_pos_of_nonneg (mul_pos hb hL) (Real.sqrt_nonneg _)
    field_simp [hs.ne']

private theorem nags_upper_bound_tendsto {b L : ℝ} (hb : 0 < b) (hL : 0 < L) :
    let α := nagsEssentialScale b L
    let R : ℝ := if b ≤ 2 / Real.sqrt L then Real.sqrt L
      else (b * L + Real.sqrt ((b * L) ^ 2 - 4 * L)) / 2
    Tendsto (fun t : ℝ ↦ nagsEssentialSlope b L *
      (R + 1 / α t + Real.sqrt ((1 / α t) ^ 2 + b * L * (1 / α t)))) atTop (𝓝 1) := by
  intro α R
  have hα_top : Tendsto α atTop atTop := (isTimeRescaling_nagsEssentialScale hb hL).tendsto_atTop
  have hη_lim : Tendsto (fun t : ℝ ↦ 1 / α t) atTop (𝓝 0) := by
    simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hα_top
  have hrad : Tendsto (fun t : ℝ ↦ Real.sqrt ((1 / α t) ^ 2 + b * L * (1 / α t)))
      atTop (𝓝 (Real.sqrt (0 ^ 2 + b * L * 0))) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp
      ((hη_lim.pow 2).add (tendsto_const_nhds.mul hη_lim))
  rw [zero_pow (by norm_num), mul_zero, add_zero, Real.sqrt_zero] at hrad
  have hsum : Tendsto (fun t : ℝ ↦ R + 1 / α t + Real.sqrt ((1 / α t) ^ 2 + b * L * (1 / α t)))
      atTop (𝓝 (R + 0 + 0)) :=
    (tendsto_const_nhds.add hη_lim).add hrad
  rw [add_zero, add_zero] at hsum
  have hlim := (tendsto_const_nhds (x := nagsEssentialSlope b L)).mul hsum
  rwa [nagsSlope_mul_radius hb hL] at hlim

/-- Spectral radius limit on `quadObj L` under `nagsEssentialScale b L`:
for any `y : ℝ → E × E`, $\rho(\partial g / \partial y) \to 1$ as $t \to \infty$ (L893, L899). -/
theorem vecFieldSpectralRadius_nagsVec_quadObj_tendsto [FiniteDimensional ℝ E] [Nontrivial E]
    {b L : ℝ} (hb : 0 < b) (hL : 0 < L) (y : ℝ → E × E) :
    Tendsto (fun t ↦ vecFieldSpectralRadius (nagsVec b (nagsEssentialScale b L) (quadObj L))
        (y t) t) atTop (𝓝 1) := by
  let α := nagsEssentialScale b L
  let R : ℝ := if b ≤ 2 / Real.sqrt L then Real.sqrt L
    else (b * L + Real.sqrt ((b * L) ^ 2 - 4 * L)) / 2
  let d : ℝ := nagsEssentialSlope b L
  have hd_pos : 0 < d := nagsEssentialSlope_pos hb hL
  have hα_res : IsTimeRescaling α := isTimeRescaling_nagsEssentialScale hb hL
  have hη_lim : Tendsto (fun t : ℝ ↦ 1 / α t) atTop (𝓝 0) := by
    simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hα_res.tendsto_atTop
  have hRd := nagsSlope_mul_radius hb hL
  have hub_lim := nags_upper_bound_tendsto hb hL
  have hspec_char : ∀ t : ℝ, 0 < t → ∀ z : ℂ,
      z ∈ Dynamics.complexifiedSpectrum
        (vecFieldJacobian (nagsVec b α (quadObj (E := E) L)) (y t) t) ↔
      (z / d) ^ 2 + 2 * ((1 / α t + b * L / 2 : ℝ) : ℂ) * (z / d) + (L : ℂ) = 0 := by
    intro t ht z
    have hαt : 0 < α t := hα_res.pos_of_pos ht
    have hc2 : ContDiffAt ℝ 2 (quadObj (E := E) L) (nagsShiftCoord b (α t) (y t)) :=
      (quadObj_contDiff L).contDiffAt
    rw [vecFieldJacobian_nagsVec hc2, deriv_nagsEssentialScale,
      mem_complexifiedSpectrum_blockTwoOp_iff]
    constructor
    · rintro ⟨lam, hlam_spec, hquad⟩
      have hsc := quadObj_smoothStronglyConvex (E := E) hL.le le_rfl le_rfl
      obtain ⟨him, hlow, hupp⟩ :=
        mem_complexifiedSpectrum_hessianOperator_mem_Icc hsc hc2 hlam_spec
      have hlam_eq : lam = (L : ℂ) := Complex.ext (le_antisymm hupp hlow) (by simp [him])
      rw [hlam_eq] at hquad
      simpa using (nags_charpoly_iff_of_pos hαt.ne' hd_pos.ne').1 hquad
    · intro hquad
      have hL_mem : (L : ℂ) ∈ Dynamics.complexifiedSpectrum
          (TauCeti.hessianOperator (quadObj (E := E) L)
            (nagsShiftCoord b (α t) (y t))).toLinearMap := by
        rw [quadObj_hessianOperator]
        exact mem_complexifiedSpectrum_smul_id L
      refine ⟨(L : ℂ), hL_mem, (nags_charpoly_iff_of_pos hαt.ne' hd_pos.ne').2 ?_⟩
      simpa using hquad
  have hub_ev : ∀ᶠ t in atTop,
      vecFieldSpectralRadius (nagsVec b α (quadObj (E := E) L)) (y t) t ≤
        d * (R + 1 / α t + Real.sqrt ((1 / α t) ^ 2 + b * L * (1 / α t))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hq_mem := quadObj_smoothStronglyConvex (E := E) (μ := 0) (L := L) hL.le hL.le le_rfl
    have hc2 : ContDiffAt ℝ 2 (quadObj (E := E) L) (nagsShiftCoord b (α t) (y t)) :=
      (quadObj_contDiff L).contDiffAt
    have hle := vecFieldSpectralRadius_nagsVec_le (y := y t) hb hL
      hq_mem hc2 (hα_res.pos_of_pos ht)
      (by dsimp only [α]; rw [deriv_nagsEssentialScale]; exact hd_pos.le)
    dsimp only [α] at hle
    rw [deriv_nagsEssentialScale] at hle
    exact hle
  by_cases hlt : b < 2 / Real.sqrt L
  · have hble : b ≤ 2 / Real.sqrt L := hlt.le
    have hR_eq : R = Real.sqrt L := by simp [R, hble]
    have hdiff_pos : 0 < Real.sqrt L - b * L / 2 := by
      have h1 : b * Real.sqrt L < 2 := (lt_div_iff₀ (Real.sqrt_pos.2 hL)).1 hlt
      have h2 : b * Real.sqrt L * Real.sqrt L < 2 * Real.sqrt L :=
        mul_lt_mul_of_pos_right h1 (Real.sqrt_pos.2 hL)
      rw [mul_assoc, Real.mul_self_sqrt hL.le] at h2
      linarith
    have hev_one : ∀ᶠ t in atTop,
        vecFieldSpectralRadius (nagsVec b α (quadObj (E := E) L)) (y t) t = 1 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ),
        hη_lim.eventually (gt_mem_nhds hdiff_pos)] with t ht hsm
      let m : ℝ := 1 / α t + b * L / 2
      have hm_lt : m < Real.sqrt L := by simp only [m]; linarith
      have hm_pos : 0 < m := add_pos (div_pos one_pos (hα_res.pos_of_pos ht)) (by positivity)
      have hm2 : m ^ 2 < L := by
        have h1 : m ^ 2 < (Real.sqrt L) ^ 2 := sq_lt_sq' (by linarith [hm_pos]) hm_lt
        rwa [Real.sq_sqrt hL.le] at h1
      let s : ℝ := Real.sqrt (L - m ^ 2)
      let w₀ : ℂ := ((-m : ℝ) : ℂ) + (s : ℂ) * Complex.I
      have hw₀_eq : (w₀ + (m : ℂ)) ^ 2 = -((L - m ^ 2 : ℝ) : ℂ) := by
        have hs_sq : (s : ℂ) ^ 2 = ((L - m ^ 2 : ℝ) : ℂ) := by
          rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith [hm2])]
        have hw : w₀ + (m : ℂ) = (s : ℂ) * Complex.I := by
          simp only [w₀]; push_cast; ring
        rw [hw, mul_pow, Complex.I_sq, hs_sq]; ring
      have hw₀_poly : w₀ ^ 2 + 2 * (m : ℂ) * w₀ + (L : ℂ) = 0 := by
        push_cast at hw₀_eq ⊢; linear_combination hw₀_eq
      have hw₀_norm : ‖w₀‖ = Real.sqrt L := by
        have hsq : ‖w₀‖ ^ 2 = L := by
          rw [← Complex.normSq_eq_norm_sq]
          simp only [w₀, Complex.normSq_add_mul_I, neg_sq, s]
          rw [Real.sq_sqrt (by linarith [hm2])]; ring
        rw [← Real.sqrt_sq (norm_nonneg w₀), hsq]
      let z₀ : ℂ := (d : ℂ) * w₀
      have hz₀_mem : z₀ ∈ Dynamics.complexifiedSpectrum
          (vecFieldJacobian (nagsVec b α (quadObj (E := E) L)) (y t) t) := by
        rw [hspec_char t ht]
        have hzd : z₀ / (d : ℂ) = w₀ := by
          simp only [z₀]; exact mul_div_cancel_left₀ w₀ (Complex.ofReal_ne_zero.2 hd_pos.ne')
        simpa [hzd, m] using hw₀_poly
      have hz₀_norm : ‖z₀‖ = 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hd_pos.le, hw₀_norm, ← hR_eq, hRd]
      have hge1 : 1 ≤ vecFieldSpectralRadius (nagsVec b α (quadObj (E := E) L)) (y t) t := by
        rw [vecFieldSpectralRadius_def]; exact le_linearSpectralRadius_of_mem hz₀_mem hz₀_norm.ge
      have hle1 : vecFieldSpectralRadius (nagsVec b α (quadObj (E := E) L)) (y t) t ≤ 1 := by
        rw [vecFieldSpectralRadius_def]
        refine linearSpectralRadius_le_of_forall_mem zero_le_one fun z hz ↦ ?_
        have hq := (hspec_char t ht z).1 hz
        let w : ℂ := z / d
        have hq' : w ^ 2 + 2 * (m : ℂ) * w + (L : ℂ) = 0 := hq
        have hsq : (w + (m : ℂ)) ^ 2 = -((L - m ^ 2 : ℝ) : ℂ) := by
          push_cast; linear_combination hq'
        have hw_norm_sq : ‖w‖ ^ 2 = L := by
          have hs_sq : (w + (m : ℂ)) ^ 2 = (Complex.I * (Real.sqrt (L - m ^ 2) : ℂ)) ^ 2 := by
            rw [hsq, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith [hm2])]
            ring
          rcases sq_eq_sq_iff_eq_or_eq_neg.1 hs_sq with hr | hr
          · have hwe : w = ((-m : ℝ) : ℂ) + (Real.sqrt (L - m ^ 2) : ℂ) * Complex.I := by
              push_cast; linear_combination hr
            rw [← Complex.normSq_eq_norm_sq, hwe, Complex.normSq_add_mul_I, neg_sq,
              Real.sq_sqrt (by linarith [hm2])]; ring
          · have hwe : w = ((-m : ℝ) : ℂ) + ((-Real.sqrt (L - m ^ 2) : ℝ) : ℂ) * Complex.I := by
              push_cast; linear_combination hr
            rw [← Complex.normSq_eq_norm_sq, hwe, Complex.normSq_add_mul_I, neg_sq, neg_sq,
              Real.sq_sqrt (by linarith [hm2])]; ring
        have hw_norm : ‖w‖ = Real.sqrt L := by
          rw [← Real.sqrt_sq (norm_nonneg w), hw_norm_sq]
        have hz_norm : ‖z‖ = d * ‖w‖ := by
          have hzw : z = (d : ℂ) * w := by
            simp only [w]; exact (mul_div_cancel₀ z (Complex.ofReal_ne_zero.2 hd_pos.ne')).symm
          rw [hzw, norm_mul, Complex.norm_real, Real.norm_of_nonneg hd_pos.le]
        rw [hz_norm, hw_norm, ← hR_eq, hRd]
      exact le_antisymm hle1 hge1
    exact tendsto_const_nhds.congr' (hev_one.mono fun _ h ↦ h.symm)
  · push Not at hlt
    have h4L_le : 4 * L ≤ (b * L) ^ 2 := by
      have h1 : 2 ≤ b * Real.sqrt L := (div_le_iff₀ (Real.sqrt_pos.2 hL)).1 hlt
      have hsq : (2 : ℝ) ^ 2 ≤ (b * Real.sqrt L) ^ 2 :=
        sq_le_sq' (by linarith [mul_nonneg hb.le (Real.sqrt_nonneg L)]) h1
      rw [mul_pow, Real.sq_sqrt hL.le] at hsq
      nlinarith [hL.le, sq_nonneg b]
    have hlb_fun : ∀ t : ℝ, 0 < t →
        d * ((1 / α t + b * L / 2) + Real.sqrt ((1 / α t + b * L / 2) ^ 2 - L)) ≤
          vecFieldSpectralRadius (nagsVec b α (quadObj (E := E) L)) (y t) t := by
      intro t ht
      have hαt : 0 < α t := hα_res.pos_of_pos ht
      let m : ℝ := 1 / α t + b * L / 2
      have hm_pos : 0 < m := add_pos (div_pos one_pos hαt) (by positivity)
      have hΔ : 0 ≤ m ^ 2 - L := by
        have hm_gt : b * L / 2 < m := by simp only [m]; linarith [div_pos one_pos hαt]
        have h1 : L ≤ (b * L / 2) ^ 2 := by linarith [h4L_le]
        have h2 : (b * L / 2) ^ 2 ≤ m ^ 2 :=
          sq_le_sq' (by linarith [mul_nonneg hb.le hL.le]) hm_gt.le
        linarith
      let r : ℝ := Real.sqrt (m ^ 2 - L)
      let w₁ : ℝ := -m - r
      let z₁ : ℂ := ((d * w₁ : ℝ) : ℂ)
      have hw₁_poly : w₁ ^ 2 + 2 * m * w₁ + L = 0 := by
        have hr_sq : r ^ 2 = m ^ 2 - L := Real.sq_sqrt hΔ
        simp only [w₁]; linear_combination hr_sq
      have hz₁_mem : z₁ ∈ Dynamics.complexifiedSpectrum
          (vecFieldJacobian (nagsVec b α (quadObj (E := E) L)) (y t) t) := by
        rw [hspec_char t ht]
        have hzd : z₁ / (d : ℂ) = (w₁ : ℂ) := by
          simp only [z₁]; push_cast
          exact mul_div_cancel_left₀ (w₁ : ℂ) (Complex.ofReal_ne_zero.2 hd_pos.ne')
        rw [hzd]
        exact_mod_cast hw₁_poly
      have hz₁_norm : ‖z₁‖ = d * (m + r) := by
        have hr0 : 0 ≤ r := Real.sqrt_nonneg _
        simp only [z₁, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hd_pos, w₁]
        rw [show |-m - r| = m + r by rw [abs_of_nonpos (by linarith)]; ring]
      rw [vecFieldSpectralRadius_def]
      exact hz₁_norm ▸ le_linearSpectralRadius_of_mem hz₁_mem le_rfl
    have hlb_lim : Tendsto (fun t : ℝ ↦
        d * ((1 / α t + b * L / 2) + Real.sqrt ((1 / α t + b * L / 2) ^ 2 - L))) atTop (𝓝 1) := by
      have hm_lim : Tendsto (fun t : ℝ ↦ 1 / α t + b * L / 2) atTop (𝓝 (b * L / 2)) := by
        simpa using hη_lim.add tendsto_const_nhds
      have hsq_lim : Tendsto (fun t : ℝ ↦ Real.sqrt ((1 / α t + b * L / 2) ^ 2 - L))
          atTop (𝓝 (Real.sqrt ((b * L / 2) ^ 2 - L))) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp ((hm_lim.pow 2).sub tendsto_const_nhds)
      have hsum_lim := hm_lim.add hsq_lim
      have hval : d * (b * L / 2 + Real.sqrt ((b * L / 2) ^ 2 - L)) = 1 := by
        have hs4 : Real.sqrt ((b * L / 2) ^ 2 - L) = Real.sqrt ((b * L) ^ 2 - 4 * L) / 2 := by
          rw [show (b * L / 2) ^ 2 - L = ((b * L) ^ 2 - 4 * L) / 4 by ring,
            Real.sqrt_div (by linarith), show Real.sqrt 4 = 2 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        rw [hs4]
        by_cases hbeq : b = 2 / Real.sqrt L
        · have hR_eq : R = Real.sqrt L := by simp [R, hbeq]
          have hs : Real.sqrt L ≠ 0 := (Real.sqrt_pos.2 hL).ne'
          have hbL : b * L = 2 * Real.sqrt L := by
            rw [hbeq]
            calc
              2 / Real.sqrt L * L = 2 * (Real.sqrt L) ^ 2 / Real.sqrt L := by
                rw [Real.sq_sqrt hL.le]; ring
              _ = 2 * Real.sqrt L := by field_simp [hs]
          have hrad0 : (b * L) ^ 2 - 4 * L = 0 := by
            rw [hbL, mul_pow, Real.sq_sqrt hL.le]; ring
          rw [hrad0, Real.sqrt_zero, zero_div, add_zero, hbL]
          have heq : 2 * Real.sqrt L / 2 = R := by rw [hR_eq]; ring
          rwa [heq]
        · have hbgt : ¬ (b ≤ 2 / Real.sqrt L) := fun h ↦ hbeq (le_antisymm h hlt)
          have hR_eq : R = (b * L + Real.sqrt ((b * L) ^ 2 - 4 * L)) / 2 := by simp [R, hbgt]
          have heq : b * L / 2 + Real.sqrt ((b * L) ^ 2 - 4 * L) / 2 = R := by
            rw [hR_eq]; ring
          rwa [heq]
      have hlim := (tendsto_const_nhds (x := d)).mul hsum_lim
      rwa [hval] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb_lim hub_lim ?_ hub_ev
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact hlb_fun t ht

/-- Section 4.3: under `nagsEssentialScale b L`, the shifted-gradient accelerated ODE
`\eqref{NAGS}` is $1$-essential on $\mathcal{S}_{0, L} \cap C^2$ for every $b > 0$, $L > 0$,
nonempty initial set `𝒱`, and solution map `sol`. -/
theorem isEssentialDynamics_nags [FiniteDimensional ℝ E] [Nontrivial E]
    {b L : ℝ} (hb : 0 < b) (hL : 0 < L) {𝒱 : Set (E × E)} (h𝒱 : 𝒱.Nonempty)
    (sol : (E → ℝ) → (E × E) → ℝ → (E × E)) :
    IsEssentialDynamics {f : E → ℝ | SmoothStronglyConvex 0 L f ∧ ContDiff ℝ 2 f} 𝒱
      (nagsVec b (nagsEssentialScale b L)) sol 1 := by
  let ℱ : Set (E → ℝ) := {f : E → ℝ | SmoothStronglyConvex 0 L f ∧ ContDiff ℝ 2 f}
  obtain ⟨y₀, hy₀⟩ := h𝒱
  let q : E → ℝ := quadObj L
  have hq_mem : q ∈ ℱ := ⟨quadObj_smoothStronglyConvex hL.le hL.le le_rfl, quadObj_contDiff L⟩
  have hq_tendsto := vecFieldSpectralRadius_nagsVec_quadObj_tendsto hb hL (sol q y₀)
  have hq_conv : (q, y₀) ∈ convergingDomain ℱ 𝒱 (nagsVec b (nagsEssentialScale b L)) sol := by
    rw [mem_convergingDomain_iff]
    exact ⟨hq_mem, hy₀, 1, hq_tendsto⟩
  refine isEssentialDynamics_of_ub_of_lb zero_lt_one ⟨(q, y₀), hq_conv⟩ ?_ ?_
  · intro f hf x₀ _
    let α := nagsEssentialScale b L
    let R : ℝ := if b ≤ 2 / Real.sqrt L then Real.sqrt L
      else (b * L + Real.sqrt ((b * L) ^ 2 - 4 * L)) / 2
    have hα_res : IsTimeRescaling α := isTimeRescaling_nagsEssentialScale hb hL
    have hd_pos : 0 < nagsEssentialSlope b L := nagsEssentialSlope_pos hb hL
    have hub_enn : Tendsto (fun t : ℝ ↦ ENNReal.ofReal (nagsEssentialSlope b L *
        (R + 1 / α t + Real.sqrt ((1 / α t) ^ 2 + b * L * (1 / α t)))))
        atTop (𝓝 (ENNReal.ofReal 1)) :=
      (ENNReal.continuous_ofReal.tendsto 1).comp (nags_upper_bound_tendsto hb hL)
    have hle_ev : ∀ᶠ t in atTop,
        ENNReal.ofReal (vecFieldSpectralRadius (nagsVec b α f) (sol f x₀ t) t) ≤
          ENNReal.ofReal (nagsEssentialSlope b L * (R + 1 / α t +
            Real.sqrt ((1 / α t) ^ 2 + b * L * (1 / α t)))) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hle := vecFieldSpectralRadius_nagsVec_le (y := sol f x₀ t) hb hL hf.1 hf.2.contDiffAt
        (hα_res.pos_of_pos ht) (by rw [deriv_nagsEssentialScale]; exact hd_pos.le)
      rw [deriv_nagsEssentialScale] at hle
      exact ENNReal.ofReal_le_ofReal hle
    calc
      Filter.limsup (fun t ↦ ENNReal.ofReal (vecFieldSpectralRadius (nagsVec b α f)
          (sol f x₀ t) t)) atTop
          ≤ Filter.limsup (fun t ↦ ENNReal.ofReal (nagsEssentialSlope b L * (R + 1 / α t +
              Real.sqrt ((1 / α t) ^ 2 + b * L * (1 / α t))))) atTop :=
            Filter.limsup_le_limsup hle_ev (by isBoundedDefault) (by isBoundedDefault)
      _ = ENNReal.ofReal 1 := hub_enn.limsup_eq
  · refine le_iSup₂_of_le (q, y₀) hq_conv ?_
    have hlim_enn : Tendsto (fun t ↦ ENNReal.ofReal (vecFieldSpectralRadius
        (nagsVec b (nagsEssentialScale b L) q) (sol q y₀ t) t))
        atTop (𝓝 (ENNReal.ofReal 1)) :=
      (ENNReal.continuous_ofReal.tendsto 1).comp hq_tendsto
    rw [hlim_enn.limsup_eq]

end NagsEssential

end Papers.arxiv_2512_23317
