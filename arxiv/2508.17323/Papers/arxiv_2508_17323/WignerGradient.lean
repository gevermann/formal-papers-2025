module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qijia Zhai, "Is the Frequency Principle
   always valid?", arXiv:2508.17323 (v1), https://arxiv.org/abs/2508.17323. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17323.VariableDirection
public import Papers.arxiv_2508_17323.GradientDynamics

import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.AdditionTheorem
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.MvPolynomial.Jacobian

/-!
# Fréchet Gradient Norm Identity and Operator Bounds for Wigner Zonal Elements

Formalizes the spatial gradient analysis of the degree-zero homogeneous Wigner zonal elements
$D_{j, 0}^{(\ell)}(w)$ on $\mathbb{R}^3 \setminus \{0\}$ from Section 4.4 of `arXiv:2508.17323v1`
(*Is the Frequency Principle always valid?* by Qijia Zhai):
1. **Smoothness and radial homogeneity**: Fréchet differentiability of `wignerZonal ℓ j` away
   from the origin (`differentiableAt_wignerZonal`), radial annihilation along $w$
   (`fderiv_wignerZonal_self`), invariance under tangential projection
   (`fderiv_wignerZonal_sphereTangentProj`), and degree-$(-1)$ positive scaling
   (`fderiv_wignerZonal_smul_pos`).
2. **Exact addition-theorem gradient norm identity and $O(\ell)$ operator bound**: two-step
   differentiation of the rotated Legendre addition theorem yields
   $\sum_{j=-\ell}^\ell \|\nabla_w D_{j, 0}^{(\ell)}(w)(v)\|^2 =
   \frac{\ell(\ell + 1)}{2\|w\|^2} \|P_{T_{\hat{w}}\mathbb{S}^2} v\|^2$
   (`sum_norm_fderiv_wignerZonal_sq`), its basis trace $\ell(\ell + 1) / \|w\|^2$
   (`sum_sum_norm_fderiv_wignerZonal_basis_sq`), and $\|\nabla_w D_{j, 0}^{(\ell)}(w)\| \le
   (\ell + 1) / \|w\|$ (`opNorm_fderiv_wignerZonal_le`).

Explicit low-degree derivatives, north-pole $\Theta(\ell)$ sharpness, and polar-coordinate
gradient errata are formalized in `WignerGradientSpecial`. All proofs rely only on standard Lean
axioms.

## Main declarations

* **Smoothness and radial homogeneity**: `differentiableAt_wignerZonal`,
  `fderiv_const_mul_wignerZonal`, `fderiv_wignerZonal_self`,
  `fderiv_wignerZonal_sphereTangentProj`, `fderiv_wignerZonal_smul_pos`.
* **Gradient norm identity and operator bounds**: `sum_norm_fderiv_wignerZonal_sq`,
  `sum_sum_norm_fderiv_wignerZonal_basis_sq`, `norm_fderiv_wignerZonal_le`,
  `norm_fderiv_wignerZonal_le_add_one`, `opNorm_fderiv_wignerZonal_le_sqrt`,
  `opNorm_fderiv_wignerZonal_le`.

## Source correspondence

* Section 4.4 (`sphereharmoic0331.tex`, lines 1477–1598): Euclidean gradient of
  $c_\ell D_{j, 0}^{(\ell)}(R_{w_i})$ (`\eqref{gradiectclidlrw}`, `\eqref{Gelljexact}`) and
  its $O(\ell)$ frequency growth in Lemma 4.1 (lines 1658–1667); polar-coordinate derivative
  discrepancies in lines 1515, 1518–1524, and 1579 are analyzed in `WignerGradientSpecial.lean`
  and `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_17323

open MeasureTheory
open scoped Real Topology RealInnerProductSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-! ### 1. Differentiability and Radial Homogeneity of `wignerZonal` -/

private def coordToComplex : E3 →L[ℝ] (Fin 3 → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u i ↦ (u i : ℂ)
      map_add' := fun u v ↦ by ext i; simp
      map_smul' := fun r u ↦ by ext i; simp }

private lemma coordToComplex_apply (u : E3) : coordToComplex u = fun i ↦ (u i : ℂ) := rfl

private lemma hasDerivAt_comp_fderiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {g : ℝ → E} {x : E} {g' : E} {t : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : HasDerivAt g g' t) (hgx : g t = x) :
    HasDerivAt (fun s ↦ f (g s)) (fderiv ℝ f x g') t := by
  have hfd : HasFDerivAt f (fderiv ℝ f x) (g t) := by rw [hgx]; exact hf.hasFDerivAt
  exact hfd.comp_hasDerivAt t hg

private lemma hasDerivAt_line (w v : E3) : HasDerivAt (fun s : ℝ ↦ w + s • v) v 0 := by
  simpa using (hasDerivAt_const (0 : ℝ) w).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const v)

private lemma hasDerivAt_norm_line {w : E3} (hw : w ≠ 0) (v : E3) :
    HasDerivAt (fun s : ℝ ↦ ‖w + s • v‖) (inner ℝ (‖w‖⁻¹ • w) v) 0 := by
  have hu := hasDerivAt_line w v
  have hsq : HasDerivAt (fun s : ℝ ↦ inner ℝ (w + s • v) (w + s • v)) (2 * inner ℝ w v) 0 := by
    simpa [real_inner_comm, two_mul] using HasDerivAt.inner ℝ hu hu
  have hpos : 0 < inner ℝ (w + (0 : ℝ) • v) (w + (0 : ℝ) • v) := by
    simpa using real_inner_self_pos.mpr hw
  have hsqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (inner ℝ (w + s • v) (w + s • v)))
      (1 / (2 * Real.sqrt (inner ℝ (w + (0 : ℝ) • v) (w + (0 : ℝ) • v))) *
        (2 * inner ℝ w v)) 0 :=
    ((Real.hasDerivAt_sqrt hpos.ne').comp (0 : ℝ) hsq).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine (hsqrt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
    dsimp only; rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)])).congr_deriv ?_
  have hsqrt_w : Real.sqrt (inner ℝ (w + (0 : ℝ) • v) (w + (0 : ℝ) • v)) = ‖w‖ := by
    simp [Real.sqrt_sq (norm_nonneg _)]
  have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  rw [hsqrt_w, real_inner_smul_left]; field_simp [hwn]

private lemma hasDerivAt_inv_norm_smul_line {w : E3} (hw : w ≠ 0) (v : E3) :
    HasDerivAt (fun s : ℝ ↦ ‖w + s • v‖⁻¹ • (w + s • v))
      (‖w‖⁻¹ • sphereTangentProj (‖w‖⁻¹ • w) v) 0 := by
  have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  have hinv := (hasDerivAt_norm_line hw v).fun_inv (by simpa using hwn)
  refine (hinv.fun_smul (hasDerivAt_line w v)).congr_deriv ?_
  simp only [zero_smul, add_zero, sphereTangentProj_apply]
  rw [smul_sub, smul_smul, smul_smul, neg_div, neg_smul, sub_eq_add_neg]
  congr 3; field_simp [hwn]

/-- Fréchet differentiability of `wignerZonal ℓ j` at every nonzero direction $w \neq 0$. -/
theorem differentiableAt_wignerZonal (ℓ : ℕ) (j : ℤ) {w : E3} (hw : w ≠ 0) :
    DifferentiableAt ℝ (wignerZonal ℓ j) w := by
  have hev : wignerZonal ℓ j =ᶠ[nhds w] fun u : E3 ↦
      ((Real.sqrt (4 * π / (2 * (ℓ : ℝ) + 1)) : ℝ) : ℂ) * ((‖u‖ ^ ℓ : ℝ) : ℂ)⁻¹ *
        star (MvPolynomial.eval (coordToComplex u)
          (SphericalHarmonic.solidHarmonicPoly3D ℓ j)) :=
    Filter.eventually_of_mem (isOpen_ne.mem_nhds hw) fun u hu ↦ by
      simpa only [coordToComplex_apply] using wignerZonal_eq_solidHarmonicPoly3D hu ℓ j
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
  have hpow : DifferentiableAt ℝ (fun u : E3 ↦ (‖u‖ ^ ℓ)⁻¹) w :=
    ((differentiableAt_id.norm ℝ hw).pow ℓ).inv (pow_ne_zero ℓ (norm_ne_zero_iff.mpr hw))
  have hinv_c : DifferentiableAt ℝ (fun u : E3 ↦ ((‖u‖ ^ ℓ : ℝ) : ℂ)⁻¹) w := by
    refine (Complex.ofRealCLM.differentiableAt.comp w hpow).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ by simp)
  have heval_c : DifferentiableAt ℂ
      (fun y : Fin 3 → ℂ ↦ MvPolynomial.eval y (SphericalHarmonic.solidHarmonicPoly3D ℓ j))
      (coordToComplex w) :=
    (MvPolynomial.hasFDerivAt_eval _ _).differentiableAt
  have heval_r : DifferentiableAt ℝ (fun u : E3 ↦
      MvPolynomial.eval (coordToComplex u) (SphericalHarmonic.solidHarmonicPoly3D ℓ j)) w :=
    (heval_c.restrictScalars ℝ).comp w coordToComplex.differentiableAt
  exact (hinv_c.const_mul _).mul (Complex.conjCLE.differentiableAt.comp w heval_r)

/-- Scalar-multiple Fréchet derivative rule for `c * wignerZonal ℓ j` away from the origin. -/
theorem fderiv_const_mul_wignerZonal (c : ℂ) (ℓ : ℕ) (j : ℤ) {w : E3} (hw : w ≠ 0) (v : E3) :
    fderiv ℝ (fun u ↦ c * wignerZonal ℓ j u) w v = c * fderiv ℝ (wignerZonal ℓ j) w v := by
  have hd := (differentiableAt_wignerZonal ℓ j hw).hasFDerivAt.const_mul c
  rw [hd.fderiv]; rfl

/-- Radial annihilation of the spatial gradient of `wignerZonal` along $w \neq 0$:
$\nabla_w D_{j, 0}^{(\ell)}(w)(w) = 0$. -/
theorem fderiv_wignerZonal_self (ℓ : ℕ) (j : ℤ) {w : E3} (hw : w ≠ 0) :
    fderiv ℝ (wignerZonal ℓ j) w w = 0 := by
  have hcurve : HasDerivAt (fun t : ℝ ↦ (1 + t) • w) w 0 := by
    have ht : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) + t) 1 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add (hasDerivAt_id (0 : ℝ))
    simpa using ht.smul_const w
  have hcomp := hasDerivAt_comp_fderiv (differentiableAt_wignerZonal ℓ j hw) hcurve (by simp)
  have hconst : HasDerivAt (fun t : ℝ ↦ wignerZonal ℓ j ((1 + t) • w)) 0 0 := by
    refine (hasDerivAt_const (0 : ℝ) (wignerZonal ℓ j w)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_Ioi.mem_nhds (by norm_num : (-1 : ℝ) < 0))] with t ht
    exact wignerZonal_smul_pos ℓ j (by linarith [Set.mem_Ioi.mp ht]) w
  exact HasDerivAt.unique hcomp hconst

/-- Tangential projection invariance of the Fréchet derivative of `wignerZonal`: evaluating along
$P_{T_{\hat{w}}\mathbb{S}^2} v$ equals evaluating along $v$. -/
theorem fderiv_wignerZonal_sphereTangentProj (ℓ : ℕ) (j : ℤ) {w : E3} (hw : w ≠ 0) (v : E3) :
    fderiv ℝ (wignerZonal ℓ j) w (sphereTangentProj (‖w‖⁻¹ • w) v) =
      fderiv ℝ (wignerZonal ℓ j) w v := by
  rw [sphereTangentProj_apply, map_sub, smul_smul, map_smul, fderiv_wignerZonal_self ℓ j hw,
    smul_zero, sub_zero]

/-- Degree-$(-1)$ positive homogeneity of the Fréchet derivative of `wignerZonal`:
$\nabla_w D_{j, 0}^{(\ell)}(r w)(v) = r^{-1} \nabla_w D_{j, 0}^{(\ell)}(w)(v)$ for $r > 0$. -/
theorem fderiv_wignerZonal_smul_pos (ℓ : ℕ) (j : ℤ) {w : E3} (hw : w ≠ 0) {r : ℝ} (hr : 0 < r)
    (v : E3) :
    fderiv ℝ (wignerZonal ℓ j) (r • w) v = r⁻¹ • fderiv ℝ (wignerZonal ℓ j) w v := by
  have hrw : r • w ≠ 0 := smul_ne_zero hr.ne' hw
  let S : E3 →L[ℝ] E3 := r • ContinuousLinearMap.id ℝ E3
  have hcomp : HasFDerivAt (fun u : E3 ↦ wignerZonal ℓ j (r • u))
      ((fderiv ℝ (wignerZonal ℓ j) (r • w)).comp S) w :=
    (differentiableAt_wignerZonal ℓ j hrw).hasFDerivAt.comp w S.hasFDerivAt
  rw [show (fun u : E3 ↦ wignerZonal ℓ j (r • u)) = wignerZonal ℓ j from
    funext fun u ↦ wignerZonal_smul_pos ℓ j hr u] at hcomp
  have hval := congrArg (fun L : E3 →L[ℝ] ℂ ↦ L v)
    (HasFDerivAt.unique hcomp (differentiableAt_wignerZonal ℓ j hw).hasFDerivAt)
  simp only [ContinuousLinearMap.comp_apply, S, smul_apply, ContinuousLinearMap.id_apply,
    map_smul] at hval
  rw [← hval, inv_smul_smul₀ hr.ne']

/-! ### 2. Addition-Theorem Gradient Norm Identity and Operator Bounds -/

private lemma derivative_legendre_eval_one (ℓ : ℕ) :
    (Polynomial.derivative (Polynomial.legendre ℓ)).eval 1 = (ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2 := by
  have hode := congrArg (Polynomial.eval (1 : ℝ)) (Polynomial.legendre_ode ℓ)
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero,
    Polynomial.legendre_eval_one, one_pow, sub_self, zero_mul, zero_sub, mul_one] at hode
  linarith

private lemma norm_sq_sphereTangentProj_le {u : E3} (hu : ‖u‖ = 1) (v : E3) :
    ‖sphereTangentProj u v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  rw [sphereTangentProj_apply, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, one_pow,
    real_inner_comm v u]
  nlinarith [sq_nonneg (inner ℝ u v)]

private lemma sum_norm_sq_sphereTangentProj_basis {u : E3} (hu : ‖u‖ = 1) :
    ∑ k : Fin 3, ‖sphereTangentProj u (EuclideanSpace.single k 1)‖ ^ 2 = 2 := by
  have hterm : ∀ k : Fin 3,
      ‖sphereTangentProj u (EuclideanSpace.single k 1)‖ ^ 2 = 1 - u k ^ 2 := fun k ↦ by
    have hek : ‖(EuclideanSpace.single k (1 : ℝ) : E3)‖ = 1 := by simp [PiLp.norm_single]
    have hink1 : inner ℝ u (EuclideanSpace.single k (1 : ℝ) : E3) = u k := by
      simp [EuclideanSpace.inner_single_right]
    have hink2 : inner ℝ (EuclideanSpace.single k (1 : ℝ) : E3) u = u k := by
      simp [EuclideanSpace.inner_single_left]
    rw [sphereTangentProj_apply, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      hu, hek, one_pow, hink1, hink2]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    mul_one]
  have hnorm : ∑ k : Fin 3, u k ^ 2 = 1 := by
    have hsq := congrArg (· ^ 2) hu
    rw [EuclideanSpace.norm_sq_eq, one_pow] at hsq
    simpa only [Real.norm_eq_abs, sq_abs] using hsq
  norm_num [hnorm]

/-- Exact spherical-harmonic addition-theorem gradient norm identity on $\mathbb{R}^3 \setminus
\{0\}$:
$\sum_{j = -\ell}^\ell \|\nabla_w D_{j, 0}^{(\ell)}(w)(v)\|^2 =
\frac{\ell(\ell + 1)}{2\|w\|^2} \|P_{T_{\hat{w}}\mathbb{S}^2} v\|^2$. -/
theorem sum_norm_fderiv_wignerZonal_sq (ℓ : ℕ) {w : E3} (hw : w ≠ 0) (v : E3) :
    ∑ j ∈ Finset.Icc (-(ℓ : ℤ)) ℓ, ‖fderiv ℝ (wignerZonal ℓ j) w v‖ ^ 2 =
      ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / (2 * ‖w‖ ^ 2)) *
        ‖sphereTangentProj (‖w‖⁻¹ • w) v‖ ^ 2 := by
  let u : ℝ → E3 := fun s ↦ w + s • v
  let n : ℝ → E3 := fun s ↦ normalizeDirection (u s)
  let nS : ℝ → S2 := fun s ↦ ⟨n s, mem_sphere_zero_iff_norm.mpr (norm_normalizeDirection (u s))⟩
  let n₀ : E3 := ‖w‖⁻¹ • w
  let vT : E3 := ‖w‖⁻¹ • sphereTangentProj n₀ v
  have hn₀_norm : ‖n₀‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  have hu_cont : Continuous u := continuous_const.add (continuous_id.smul continuous_const)
  have hu_mem : u ⁻¹' {x : E3 | x ≠ 0} ∈ nhds (0 : ℝ) :=
    (isOpen_ne.preimage hu_cont).mem_nhds (by simpa [u] using hw)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp hu_mem
  have hu_ne : ∀ {s : ℝ}, s ∈ Metric.ball 0 δ → u s ≠ 0 := fun hs ↦ hδ_ball hs
  have hn_eq : ∀ {s : ℝ}, s ∈ Metric.ball 0 δ → n s = ‖u s‖⁻¹ • u s := fun hs ↦
    normalizeDirection_of_ne_zero (hu_ne hs)
  have hn_zero : n 0 = n₀ := by
    rw [hn_eq (Metric.mem_ball_self hδ_pos)]; simp [u, n₀]
  have hn_deriv : HasDerivAt n vT 0 := by
    refine (hasDerivAt_inv_norm_smul_line hw v).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds 0 hδ_pos] with s hs
    exact hn_eq hs
  have hu_deriv : HasDerivAt u v 0 := hasDerivAt_line w v
  have hu0 : u 0 = w := by simp [u]
  have hadd : ∀ {s t : ℝ}, s ∈ Metric.ball 0 δ → t ∈ Metric.ball 0 δ →
      (((Polynomial.legendre ℓ).eval (inner ℝ (n s) (n t)) : ℝ) : ℂ) =
        ∑ j ∈ Finset.Icc (-(ℓ : ℤ)) ℓ, wignerZonal ℓ j (u s) * star (wignerZonal ℓ j (u t)) := by
    intro s t hs ht
    have hscale : Real.sqrt (4 * π / (2 * (ℓ : ℝ) + 1)) *
        Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * π)) = 1 := by
      rw [← Real.sqrt_mul (by positivity)]
      field_simp [(by positivity : (2 * (ℓ : ℝ) + 1) ≠ 0), (by positivity : (4 * π : ℝ) ≠ 0)]
      exact Real.sqrt_one
    have hmul := congrArg (fun z : ℂ ↦
        ((Real.sqrt (4 * π / (2 * (ℓ : ℝ) + 1)) : ℝ) : ℂ) * z)
      (zonalHarmonic_inner_eq_sum_wignerZonal (norm_normalizeDirection (u s)) (nS t) ℓ)
    have hlhs : ((Real.sqrt (4 * π / (2 * (ℓ : ℝ) + 1)) : ℝ) : ℂ) *
        ((Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * π)) *
          (Polynomial.legendre ℓ).eval (inner ℝ (n s) (nS t : E3)) : ℝ) : ℂ) =
        (((Polynomial.legendre ℓ).eval (inner ℝ (n s) (n t)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← mul_assoc, hscale, one_mul]
    rw [hlhs, Finset.mul_sum] at hmul
    rw [hmul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hws : wignerZonal ℓ j (n s) = wignerZonal ℓ j (u s) := by
      rw [hn_eq hs]
      exact wignerZonal_smul_pos ℓ j (inv_pos.mpr (norm_pos_iff.mpr (hu_ne hs))) (u s)
    have hwt : wignerZonal ℓ j (n t) = wignerZonal ℓ j (u t) := by
      rw [hn_eq ht]
      exact wignerZonal_smul_pos ℓ j (inv_pos.mpr (norm_pos_iff.mpr (hu_ne ht))) (u t)
    have hstar : ((Real.sqrt (4 * π / (2 * (ℓ : ℝ) + 1)) : ℝ) : ℂ) *
        SphericalHarmonic.sphereHarmonic3D ℓ j (nS t) = star (wignerZonal ℓ j (u t)) := by
      have hsphere := congrArg star (wignerZonal_sphere ℓ j (nS t))
      rw [star_mul', star_star, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
        at hsphere
      simpa only [nS, hwt] using hsphere.symm
    rw [hws, ← hstar]; ring
  have hstep1 : ∀ {t : ℝ}, t ∈ Metric.ball 0 δ →
      (((Polynomial.derivative (Polynomial.legendre ℓ)).eval (inner ℝ n₀ (n t)) *
          inner ℝ vT (n t) : ℝ) : ℂ) =
        ∑ j ∈ Finset.Icc (-(ℓ : ℤ)) ℓ,
          fderiv ℝ (wignerZonal ℓ j) w v * star (wignerZonal ℓ j (u t)) := by
    intro t ht
    have hin_s : HasDerivAt (fun s : ℝ ↦ inner ℝ (n s) (n t)) (inner ℝ vT (n t)) 0 := by
      simpa [hn_zero] using HasDerivAt.inner ℝ hn_deriv (hasDerivAt_const (0 : ℝ) (n t))
    have hlhs_r : HasDerivAt (fun s : ℝ ↦ (Polynomial.legendre ℓ).eval (inner ℝ (n s) (n t)))
        ((Polynomial.derivative (Polynomial.legendre ℓ)).eval (inner ℝ n₀ (n t)) *
          inner ℝ vT (n t)) 0 := by
      have hc : HasDerivAt (fun s : ℝ ↦ (Polynomial.legendre ℓ).eval (inner ℝ (n s) (n t)))
          ((Polynomial.derivative (Polynomial.legendre ℓ)).eval (inner ℝ (n 0) (n t)) *
            inner ℝ vT (n t)) 0 :=
        (((Polynomial.legendre ℓ).hasDerivAt (inner ℝ (n 0) (n t))).comp 0
          hin_s).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
      exact hc.congr_deriv (by rw [hn_zero])
    have hrhs_c : HasDerivAt
        (fun s : ℝ ↦ ∑ j ∈ Finset.Icc (-(ℓ : ℤ)) ℓ,
          wignerZonal ℓ j (u s) * star (wignerZonal ℓ j (u t)))
        (∑ j ∈ Finset.Icc (-(ℓ : ℤ)) ℓ,
          fderiv ℝ (wignerZonal ℓ j) w v * star (wignerZonal ℓ j (u t))) 0 :=
      HasDerivAt.fun_sum (u := Finset.Icc (-(ℓ : ℤ)) ℓ) fun j _ ↦
        (hasDerivAt_comp_fderiv (differentiableAt_wignerZonal ℓ j hw) hu_deriv hu0).mul_const
          (star (wignerZonal ℓ j (u t)))
    have hrhs_c' : HasDerivAt
        (fun s : ℝ ↦ (((Polynomial.legendre ℓ).eval (inner ℝ (n s) (n t)) : ℝ) : ℂ))
        (∑ j ∈ Finset.Icc (-(ℓ : ℤ)) ℓ,
          fderiv ℝ (wignerZonal ℓ j) w v * star (wignerZonal ℓ j (u t))) 0 :=
      hrhs_c.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ_pos) fun s hs ↦ hadd hs ht)
    exact HasDerivAt.unique hlhs_r.ofReal_comp hrhs_c'
  have hin_t1 : HasDerivAt (fun t : ℝ ↦ inner ℝ n₀ (n t)) (inner ℝ n₀ vT) 0 :=
    (HasDerivAt.inner ℝ (hasDerivAt_const (0 : ℝ) n₀) hn_deriv).congr_deriv (by simp)
  have hA_deriv : HasDerivAt
      (fun t : ℝ ↦ (Polynomial.derivative (Polynomial.legendre ℓ)).eval (inner ℝ n₀ (n t)))
      ((Polynomial.derivative (Polynomial.derivative (Polynomial.legendre ℓ))).eval
        (inner ℝ n₀ n₀) * inner ℝ n₀ vT) 0 := by
    have hc : HasDerivAt
        (fun t : ℝ ↦ (Polynomial.derivative (Polynomial.legendre ℓ)).eval (inner ℝ n₀ (n t)))
        ((Polynomial.derivative (Polynomial.derivative (Polynomial.legendre ℓ))).eval
          (inner ℝ n₀ (n 0)) * inner ℝ n₀ vT) 0 :=
      (((Polynomial.derivative (Polynomial.legendre ℓ)).hasDerivAt
        (inner ℝ n₀ (n 0))).comp 0 hin_t1).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    exact hc.congr_deriv (by rw [hn_zero])
  have hB_deriv : HasDerivAt (fun t : ℝ ↦ inner ℝ vT (n t)) (inner ℝ vT vT) 0 :=
    (HasDerivAt.inner ℝ (hasDerivAt_const (0 : ℝ) vT) hn_deriv).congr_deriv (by simp)
  have hB0 : inner ℝ vT (n 0) = 0 := by
    rw [hn_zero, real_inner_smul_left, real_inner_comm,
      inner_self_sphereTangentProj hn₀_norm v, mul_zero]
  have hA0 : (Polynomial.derivative (Polynomial.legendre ℓ)).eval (inner ℝ n₀ (n 0)) =
      (ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2 := by
    rw [hn_zero, real_inner_self_eq_norm_sq, hn₀_norm, one_pow, derivative_legendre_eval_one]
  have hprod : HasDerivAt
      (fun t : ℝ ↦ (Polynomial.derivative (Polynomial.legendre ℓ)).eval (inner ℝ n₀ (n t)) *
        inner ℝ vT (n t))
      (((ℓ : ℝ) * ((ℓ : ℝ) + 1) / (2 * ‖w‖ ^ 2)) * ‖sphereTangentProj n₀ v‖ ^ 2) 0 := by
    refine (hA_deriv.fun_mul hB_deriv).congr_deriv ?_
    rw [hB0, mul_zero, zero_add, hA0, real_inner_self_eq_norm_sq]
    simp only [vT, norm_smul, norm_inv, norm_norm]
    have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    field_simp [hwn]
  have hrhs_t : HasDerivAt
      (fun t : ℝ ↦ ∑ j ∈ Finset.Icc (-(ℓ : ℤ)) ℓ,
        fderiv ℝ (wignerZonal ℓ j) w v * star (wignerZonal ℓ j (u t)))
      (∑ j ∈ Finset.Icc (-(ℓ : ℤ)) ℓ,
        fderiv ℝ (wignerZonal ℓ j) w v * star (fderiv ℝ (wignerZonal ℓ j) w v)) 0 := by
    refine HasDerivAt.fun_sum (u := Finset.Icc (-(ℓ : ℤ)) ℓ) fun j _ ↦ ?_
    have hterm := hasDerivAt_comp_fderiv (differentiableAt_wignerZonal ℓ j hw) hu_deriv hu0
    exact (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 hterm).const_mul _
  have hrhs_t' : HasDerivAt
      (fun t : ℝ ↦ (((Polynomial.derivative (Polynomial.legendre ℓ)).eval (inner ℝ n₀ (n t)) *
        inner ℝ vT (n t) : ℝ) : ℂ))
      (∑ j ∈ Finset.Icc (-(ℓ : ℤ)) ℓ,
        fderiv ℝ (wignerZonal ℓ j) w v * star (fderiv ℝ (wignerZonal ℓ j) w v)) 0 :=
    hrhs_t.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ_pos) fun _ ht ↦ hstep1 ht)
  have hfin := congrArg Complex.re (HasDerivAt.unique hprod.ofReal_comp hrhs_t')
  simp only [Complex.ofReal_re, Complex.re_sum] at hfin
  have hrhs_eq : ∑ j ∈ Finset.Icc (-(ℓ : ℤ)) ℓ, ‖fderiv ℝ (wignerZonal ℓ j) w v‖ ^ 2 =
      ∑ j ∈ Finset.Icc (-(ℓ : ℤ)) ℓ,
        (fderiv ℝ (wignerZonal ℓ j) w v * star (fderiv ℝ (wignerZonal ℓ j) w v)).re :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hrhs_eq, ← hfin]

/-- Coordinate-basis gradient norm trace:
$\sum_{j = -\ell}^\ell \sum_{k=0}^2 \|\nabla_w D_{j, 0}^{(\ell)}(w)(e_k)\|^2 =
\ell(\ell + 1) / \|w\|^2$. -/
theorem sum_sum_norm_fderiv_wignerZonal_basis_sq (ℓ : ℕ) {w : E3} (hw : w ≠ 0) :
    ∑ j ∈ Finset.Icc (-(ℓ : ℤ)) ℓ,
      ∑ k : Fin 3, ‖fderiv ℝ (wignerZonal ℓ j) w (EuclideanSpace.single k 1)‖ ^ 2 =
      (ℓ : ℝ) * ((ℓ : ℝ) + 1) / ‖w‖ ^ 2 := by
  rw [Finset.sum_comm]
  simp_rw [sum_norm_fderiv_wignerZonal_sq ℓ hw, ← Finset.mul_sum]
  have hu : ‖‖w‖⁻¹ • w‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  rw [sum_norm_sq_sphereTangentProj_basis hu]; ring

/-- Tight pointwise directional derivative bound
$\|\nabla_w D_{j, 0}^{(\ell)}(w)(v)\| \le \sqrt{\ell(\ell + 1) / 2}\, \|v\| / \|w\|$ for all
$w \neq 0$, $\ell \in \mathbb{N}$, $j \in \mathbb{Z}$, and $v \in \mathbb{R}^3$. -/
theorem norm_fderiv_wignerZonal_le (ℓ : ℕ) (j : ℤ) {w : E3} (hw : w ≠ 0) (v : E3) :
    ‖fderiv ℝ (wignerZonal ℓ j) w v‖ ≤
      Real.sqrt ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2) * ‖v‖ / ‖w‖ := by
  by_cases hj : |j| ≤ (ℓ : ℤ)
  · have hmem : j ∈ Finset.Icc (-(ℓ : ℤ)) ℓ := Finset.mem_Icc.mpr (abs_le.mp hj)
    have hu : ‖‖w‖⁻¹ • w‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
    have hle_sum : ‖fderiv ℝ (wignerZonal ℓ j) w v‖ ^ 2 ≤
        ∑ k ∈ Finset.Icc (-(ℓ : ℤ)) ℓ, ‖fderiv ℝ (wignerZonal ℓ k) w v‖ ^ 2 :=
      Finset.single_le_sum (f := fun k ↦ ‖fderiv ℝ (wignerZonal ℓ k) w v‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) hmem
    have hsq_le : ‖fderiv ℝ (wignerZonal ℓ j) w v‖ ^ 2 ≤
        ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / (2 * ‖w‖ ^ 2)) * ‖v‖ ^ 2 := by
      rw [sum_norm_fderiv_wignerZonal_sq ℓ hw v] at hle_sum
      exact hle_sum.trans (mul_le_mul_of_nonneg_left (norm_sq_sphereTangentProj_le hu v)
        (by positivity))
    have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    have hrhs_sq : (Real.sqrt ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2) * ‖v‖ / ‖w‖) ^ 2 =
        ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / (2 * ‖w‖ ^ 2)) * ‖v‖ ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hwn]
    rw [← hrhs_sq] at hsq_le
    exact le_of_sq_le_sq hsq_le (by positivity)
  · have hzero : wignerZonal ℓ j = fun _ ↦ 0 :=
      funext fun u ↦ wignerZonal_eq_zero_of_abs_gt (not_le.mp hj) u
    simp only [hzero, fderiv_const_apply, zero_apply, norm_zero]; positivity

/-- Linear-in-$\ell$ pointwise directional derivative bound
$\|\nabla_w D_{j, 0}^{(\ell)}(w)(v)\| \le (\ell + 1) \|v\| / \|w\|$ for $w \neq 0$. -/
theorem norm_fderiv_wignerZonal_le_add_one (ℓ : ℕ) (j : ℤ) {w : E3} (hw : w ≠ 0) (v : E3) :
    ‖fderiv ℝ (wignerZonal ℓ j) w v‖ ≤ ((ℓ : ℝ) + 1) * ‖v‖ / ‖w‖ := by
  refine (norm_fderiv_wignerZonal_le ℓ j hw v).trans ?_
  have hsqrt : Real.sqrt ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2) ≤ (ℓ : ℝ) + 1 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [show (0 : ℝ) ≤ (ℓ : ℝ) by positivity]
  gcongr

/-- Tight operator-norm bound on `fderiv ℝ (wignerZonal ℓ j) w` for $w \neq 0$. -/
theorem opNorm_fderiv_wignerZonal_le_sqrt (ℓ : ℕ) (j : ℤ) {w : E3} (hw : w ≠ 0) :
    ‖fderiv ℝ (wignerZonal ℓ j) w‖ ≤ Real.sqrt ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2) / ‖w‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  simpa only [div_mul_eq_mul_div] using norm_fderiv_wignerZonal_le ℓ j hw v

/-- Linear-in-$\ell$ operator-norm bound
$\|\nabla_w D_{j, 0}^{(\ell)}(w)\| \le (\ell + 1) / \|w\|$ for all $w \neq 0$,
$\ell \in \mathbb{N}$, and $j \in \mathbb{Z}$. -/
theorem opNorm_fderiv_wignerZonal_le (ℓ : ℕ) (j : ℤ) {w : E3} (hw : w ≠ 0) :
    ‖fderiv ℝ (wignerZonal ℓ j) w‖ ≤ ((ℓ : ℝ) + 1) / ‖w‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  simpa only [div_mul_eq_mul_div] using norm_fderiv_wignerZonal_le_add_one ℓ j hw v

end Papers.arxiv_2508_17323
