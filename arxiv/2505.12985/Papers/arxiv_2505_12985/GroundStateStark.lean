module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaurav Bhandari, S. D. Pathak, "Stark
   Energy Shifts due to Quantum Gravity in RGUP Algebra", arXiv:2505.12985 (v1),
   https://arxiv.org/abs/2505.12985. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Papers.arxiv_2505_12985.ElectrostaticRGUP
public import Papers.arxiv_2505_12985.GroundStateLaplacian
public import Papers.arxiv_2505_12985.HydrogenRadial

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Ground-State Stark Shift, Polarizability, and RGUP Parameter Bound

Formalization of Section 3.1 (`GS_St.tex:228-323`) of `arXiv:2505.12985v1` under standard Lean
axioms (re-exporting the distributional biharmonic Coulomb-cusp results from
`GroundStateBiharmonic`):

1. **Exact $L^2(\mathbb{R}^3)$ `psi100` dipole and cross expectations (`GS_St.tex:238, 268-272`)**:
   $\langle z \rangle = 0$, $\langle z^2 \rangle = a_0^2$, pointwise dipole Laplacian
   $\Delta(z \psi_{100})$, and `coordFlip 2` parity vanishing.
2. **Ground-state linear shift (`GS_St.tex:231-244`)**: `groundLinearShift` (Eq. 242), $\beta = 0$
   vanishing, $c \to \infty$ limit, `correctedLinearVrgup`, `correctedGroundLinearShift`.
3. **Exact weak $H^2$ form, polarizability, and $\beta$ bound (`GS_St.tex:248-304`)**: exact weak
   $H^2$ sesquilinear matrix element `vPrimeMatrixElement` (preserving the $(8\pi/a_0) \delta_0$
   Coulomb-cusp contribution proven in `GroundStateBiharmonic`), `coordFlip 2` parity selection,
   genuine $L^2$ dipole component `vPrimeDipoleLp`, `unsold_bessel_polarizability_le`,
   `unsold_bessel_dipole_le`, `unsold_bessel_vPrimeMatrixElement_odd_le` (with explicit $2p_0$
   non-vacuity witness), Eq. (288)–(292), and Eq. (298) erratum + numerical bounds.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_12985

open Asymptotics Filter InnerProductSpace Laplacian MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal RealInnerProductSpace

/-! ### 1. Exact Ground-State `psi100` Dipole and Cross Expectations in `L²(E3)` -/

private lemma psi100_eq_ofReal (a₀ : ℝ) (x : E3) : psi100 a₀ x =
    (((Real.sqrt (Real.pi * a₀ ^ 3))⁻¹ * Real.exp (-(1 / a₀) * ‖x‖) : ℝ) : ℂ) := by
  rw [psi100_apply, ← Complex.ofReal_div, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
    ← Complex.ofReal_inv, ← Complex.ofReal_mul]; congr 3; ring

private lemma psi100_re_eq (a₀ : ℝ) (x : E3) : (psi100 a₀ x).re =
    (Real.sqrt (Real.pi * a₀ ^ 3))⁻¹ * Real.exp (-(1 / a₀) * ‖x‖) := by
  rw [psi100_eq_ofReal, Complex.ofReal_re]

private lemma psi100_re_sq {a₀ : ℝ} (ha₀ : 0 < a₀) (x : E3) :
    (psi100 a₀ x).re ^ 2 = (Real.pi * a₀ ^ 3)⁻¹ * Real.exp (-(2 / a₀) * ‖x‖) := by
  rw [psi100_re_eq, mul_pow, inv_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
  congr 2; push_cast; ring

private lemma integral_eq_zero_of_coordFlip {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : Fin 3) {f : E3 → F} (hf : ∀ x : E3, f (coordFlip j x) = -f x) : ∫ x : E3, f x = 0 := by
  have hc : (∫ x : E3, f (coordFlip j x)) = ∫ x : E3, f x :=
    (coordFlip j).measurePreserving.integral_comp' (f := (coordFlip j).toMeasurableEquiv) f
  have hn : (∫ x : E3, f (coordFlip j x)) = -∫ x : E3, f x := by simp_rw [hf, integral_neg]
  exact (smul_eq_zero.mp (by rw [show (2 : ℝ) • ∫ x : E3, f x =
    (∫ x : E3, f x) + ∫ x : E3, f x from two_smul ..]; nth_rw 2 [← hc]; rw [hn, add_neg_cancel]
    : (2 : ℝ) • ∫ x : E3, f x = 0)).resolve_left two_ne_zero

private lemma laplacian_coordFlip {f : E3 → ℝ} (j : Fin 3)
    (hf : ∀ x : E3, f (coordFlip j x) = f x) (x : E3) : Δ f (coordFlip j x) = Δ f x := by
  have h := congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right (coordFlip j) f) x
  rwa [show f ∘ coordFlip j = f from funext hf, eq_comm] at h

private lemma laplacian_coordFlip_complex {f : E3 → ℂ} (j : Fin 3)
    (hf : ∀ x : E3, f (coordFlip j x) = f x) (x : E3) : Δ f (coordFlip j x) = Δ f x := by
  have h := congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right (coordFlip j) f) x
  rwa [show f ∘ coordFlip j = f from funext hf, eq_comm] at h

private lemma laplacian_coordFlip_neg_complex {f : E3 → ℂ} (j : Fin 3)
    (hf : ∀ x : E3, f (coordFlip j x) = -f x) (x : E3) : Δ f (coordFlip j x) = -Δ f x := by
  have h := congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right (coordFlip j) f) x
  rw [show f ∘ coordFlip j = -f from funext hf, laplacian_neg] at h
  exact h.symm

/-- Vanishing ground-state dipole expectation $\langle 1,0,0 | z | 1,0,0 \rangle = 0$
(Eq. 238, 272). -/
theorem expect_z_psi100 (a₀ : ℝ) :
    ∫ x : E3, starRingEnd ℂ (psi100 a₀ x) * (x 2 : ℂ) * psi100 a₀ x = 0 := by
  let g : ℝ → ℂ := fun r ↦
    (((Real.sqrt (Real.pi * a₀ ^ 3))⁻¹ * Real.exp (-(1 / a₀) * r)) ^ 2 : ℝ)
  rw [show (fun x : E3 ↦ starRingEnd ℂ (psi100 a₀ x) * (x 2 : ℂ) * psi100 a₀ x) =
      fun x : E3 ↦ (x 2 : ℂ) * g ‖x‖ from funext fun x ↦ by
    rw [psi100_eq_ofReal, Complex.conj_ofReal]; dsimp [g]; push_cast; ring]
  exact integral_coord_mul_radial_complex 2 g

/-- Exact ground-state quadratic dipole moment $\langle 1,0,0 | z^2 | 1,0,0 \rangle = a_0^2$
(Eq. 271). -/
theorem expect_z_sq_psi100 {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ∫ x : E3, starRingEnd ℂ (psi100 a₀ x) * ((x 2 : ℂ) ^ 2) * psi100 a₀ x = (a₀ ^ 2 : ℂ) := by
  let f : E3 → ℝ := fun x ↦ (Real.pi * a₀ ^ 3)⁻¹ * (x 2 ^ 2 * Real.exp (-(2 / a₀) * ‖x‖))
  have heq : (fun x : E3 ↦ starRingEnd ℂ (psi100 a₀ x) * ((x 2 : ℂ) ^ 2) * psi100 a₀ x) =
      fun x : E3 ↦ ((f x : ℝ) : ℂ) := funext fun x ↦ by
    rw [psi100_eq_ofReal, Complex.conj_ofReal, mul_assoc, mul_comm ((x 2 : ℂ) ^ 2), ← mul_assoc,
      ← Complex.ofReal_mul, ← sq, ← psi100_re_eq, psi100_re_sq ha₀ x]
    dsimp [f]; push_cast; ring
  rw [heq, show ∫ x : E3, ((f x : ℝ) : ℂ) = ((∫ x : E3, f x : ℝ) : ℂ) from integral_ofReal]
  dsimp [f]
  rw [integral_const_mul, integral_coord_sq_mul_radial 2 (g := fun r ↦ Real.exp (-(2 / a₀) * r))
      (integrable_norm_pow_mul_exp_neg_mul 2 (a := 2 / a₀) (by positivity)),
    integral_norm_pow_mul_exp_neg_mul 2 (a := 2 / a₀) (by positivity)]
  have hr : (Real.pi * a₀ ^ 3)⁻¹ * ((1 / 3 : ℝ) *
      (4 * Real.pi * ↑(2 + 2).factorial / (2 / a₀) ^ (2 + 3))) = a₀ ^ 2 := by
    norm_num [Nat.factorial]; field_simp [Real.pi_ne_zero, ha₀.ne']; ring
  rw [hr, Complex.ofReal_pow]

/-- Pointwise dipole Laplacian $\Delta(z \psi_{100})(x)$ away from the origin. -/
theorem laplacian_z_mul_psi100Real {a₀ : ℝ} (ha₀ : 0 < a₀) {x : E3} (hx : x ≠ 0) :
    Δ (fun y : E3 ↦ y 2 * (psi100 a₀ y).re) x =
      x 2 * (1 / a₀ ^ 2 - 4 / (a₀ * ‖x‖)) * (psi100 a₀ x).re := by
  let N : ℝ := (Real.sqrt (Real.pi * a₀ ^ 3))⁻¹
  have hrad : ContDiffAt ℝ 2 (fun y : E3 ↦ y 2 * Real.exp (-(1 / a₀) * ‖y‖)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) 2).contDiff.contDiffAt.mul
      ((by fun_prop : ContDiff ℝ 2 fun r : ℝ ↦ Real.exp (-(1 / a₀) * r)).contDiffAt.comp x
        (contDiffAt_norm ℝ hx))
  rw [show (fun y : E3 ↦ y 2 * (psi100 a₀ y).re) =
        N • fun y : E3 ↦ y 2 * Real.exp (-(1 / a₀) * ‖y‖) from
      funext fun y ↦ by rw [psi100_re_eq]; simp [N]; ring,
    laplacian_smul N hrad, smul_eq_mul, laplacian_coord_mul_exp_neg_mul_norm 2 hx, psi100_re_eq]
  dsimp [N]; field_simp [ha₀.ne', norm_ne_zero_iff.mpr hx]

/-- Vanishing of dipole-Laplacian cross expectations (`GS_St.tex:268-269`) by `coordFlip 2` parity:
the first conjunct is $\langle z \psi_{100}, \Delta \psi_{100} \rangle = 0$, the second is the
exact weak $H^2$ pairing $\langle \Delta(z \psi_{100}), \Delta \psi_{100} \rangle = 0$, and the
third is the pointwise integral away from $0$ (which agrees with the distributional pairing since
$(z \psi_{100})(0) = 0$). -/
theorem expect_laplacian_z_vanish_psi100 (a₀ : ℝ) :
    (∫ x : E3, x 2 * Δ (fun y : E3 ↦ (psi100 a₀ y).re) x * (psi100 a₀ x).re = 0) ∧
      (∫ x : E3, Δ (fun y : E3 ↦ y 2 * (psi100 a₀ y).re) x *
          Δ (fun y : E3 ↦ (psi100 a₀ y).re) x = 0) ∧
      (∫ x : E3, x 2 * Δ (Δ (fun y : E3 ↦ (psi100 a₀ y).re)) x * (psi100 a₀ x).re = 0) := by
  have h1 : ∀ x : E3, Δ (fun y : E3 ↦ (psi100 a₀ y).re) (coordFlip 2 x) =
      Δ (fun y : E3 ↦ (psi100 a₀ y).re) x :=
    laplacian_coordFlip 2 fun y ↦ by rw [psi100_coordFlip]
  have h2 : ∀ x : E3, Δ (Δ (fun y : E3 ↦ (psi100 a₀ y).re)) (coordFlip 2 x) =
      Δ (Δ (fun y : E3 ↦ (psi100 a₀ y).re)) x := laplacian_coordFlip 2 h1
  have hΔz : ∀ x : E3, Δ (fun y : E3 ↦ y 2 * (psi100 a₀ y).re) (coordFlip 2 x) =
      -Δ (fun y : E3 ↦ y 2 * (psi100 a₀ y).re) x := fun x ↦ by
    have h := congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right (coordFlip 2)
      (fun y : E3 ↦ y 2 * (psi100 a₀ y).re)) x
    rw [show (fun y : E3 ↦ y 2 * (psi100 a₀ y).re) ∘ coordFlip 2 =
        -(fun y : E3 ↦ y 2 * (psi100 a₀ y).re) from funext fun y ↦ by simp, laplacian_neg] at h
    exact h.symm
  refine ⟨integral_eq_zero_of_coordFlip 2 fun x ↦ ?_,
    integral_eq_zero_of_coordFlip 2 fun x ↦ ?_, integral_eq_zero_of_coordFlip 2 fun x ↦ ?_⟩
  · simp only [coordFlip_apply, ite_true, h1 x, psi100_coordFlip]; ring
  · rw [hΔz x, h1 x]; ring
  · simp only [coordFlip_apply, ite_true, h2 x, psi100_coordFlip]; ring

/-! ### 2. Ground-State Linear Shift (`GS_St.tex:231-244`) -/

/-- First-order RGUP energy shift for the hydrogen ground state (`\label{Els}`, Eq. 242). -/
def groundLinearShift (β m c ħ a₀ : ℝ) : ℝ :=
  -2 * β * (m * c) ^ 2 * (ħ ^ 2 / (2 * m * a₀ ^ 2) - 5 * ħ ^ 4 / (8 * m * c ^ 2 * a₀ ^ 4))
theorem groundLinearShift_def : groundLinearShift = fun β m c ħ a₀ : ℝ ↦ -2 * β * (m * c) ^ 2 *
    (ħ ^ 2 / (2 * m * a₀ ^ 2) - 5 * ħ ^ 4 / (8 * m * c ^ 2 * a₀ ^ 4)) := by
  funext β m c ħ a₀; rw [groundLinearShift]
@[simp] theorem groundLinearShift_apply (β m c ħ a₀ : ℝ) : groundLinearShift β m c ħ a₀ =
    -(2 * β * (m * c) ^ 2 *
      (ħ ^ 2 / (2 * m * a₀ ^ 2) - 5 * ħ ^ 4 / (8 * m * c ^ 2 * a₀ ^ 4))) := by
  rw [groundLinearShift, neg_mul, neg_mul, neg_mul]

/-- Derivation of `groundLinearShift` (Eq. 242) from `paperStarkPerturbation` and $L^2$
expectations. -/
theorem paperStarkPerturbation_groundExpect_eq_groundLinearShift (β m c e E_mag ħ : ℝ) {a₀ : ℝ}
    (ha₀ : 0 < a₀) : paperStarkPerturbation β m c e E_mag
      (ħ ^ 2 * ∫ x : E3, (psi100 a₀ x).re * (-Δ (fun y : E3 ↦ (psi100 a₀ y).re) x))
      (ħ ^ 4 * ∫ x : E3, (Δ (fun y : E3 ↦ (psi100 a₀ y).re) x) ^ 2)
      (∫ x : E3, starRingEnd ℂ (psi100 a₀ x) * (x 2 : ℂ) * psi100 a₀ x).re =
      groundLinearShift β m c ħ a₀ := by
  rw [expect_neg_laplacian_psi100 ha₀, expect_laplacian_sq_psi100 ha₀, expect_z_psi100 a₀,
    Complex.zero_re, paperStarkPerturbation_apply, groundLinearShift_apply]; ring

/-- Vanishing of the ground-state linear shift at $\beta = 0$ (`GS_St.tex:244`). -/
theorem groundLinearShift_zero_beta (m c ħ a₀ : ℝ) : groundLinearShift 0 m c ħ a₀ = 0 := by simp

/-- Non-relativistic limit $c \to \infty$ of `groundLinearShift` with
$\beta = \varepsilon / (M_{\mathrm{Pl}} c)^2$ (`GS_St.tex:123, 172, 244`). -/
theorem tendsto_groundLinearShift_atTop (ε M_Pl m ħ a₀ : ℝ) (hM : M_Pl ≠ 0) :
    Tendsto (fun c : ℝ ↦ groundLinearShift (ε * (1 / (M_Pl * c)) ^ 2) m c ħ a₀) atTop
      (𝓝 (-2 * ε * (m / M_Pl) ^ 2 * (ħ ^ 2 / (2 * m * a₀ ^ 2)))) := by
  have hsub : Tendsto (fun c : ℝ ↦ 5 * ħ ^ 4 / (8 * m * a₀ ^ 4) / c ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
  have hfac : Tendsto (fun c : ℝ ↦ -2 * ε * (m / M_Pl) ^ 2 * (ħ ^ 2 / (2 * m * a₀ ^ 2) -
      5 * ħ ^ 4 / (8 * m * a₀ ^ 4) / c ^ 2)) atTop
      (𝓝 (-2 * ε * (m / M_Pl) ^ 2 * (ħ ^ 2 / (2 * m * a₀ ^ 2)))) := by
    simpa only [sub_zero] using tendsto_const_nhds.mul (tendsto_const_nhds.sub hsub)
  refine hfac.congr' ?_; filter_upwards [eventually_ne_atTop (0 : ℝ)] with c hc
  rw [groundLinearShift_apply]; field_simp [hM, hc]

/-- Ground-state expectation of `correctedLinearVrgup`, isolating $(1 - 4\beta)$ on $p^4$. -/
theorem correctedLinearVrgup_groundExpect (β m e E_mag ħ : ℝ) {c a₀ : ℝ} (hc : c ≠ 0)
    (ha₀ : 0 < a₀) : correctedLinearVrgup β m c e E_mag
      (ħ ^ 2 * ∫ x : E3, (psi100 a₀ x).re * (-Δ (fun y : E3 ↦ (psi100 a₀ y).re) x))
      (ħ ^ 4 * ∫ x : E3, (Δ (fun y : E3 ↦ (psi100 a₀ y).re) x) ^ 2)
      (∫ x : E3, starRingEnd ℂ (psi100 a₀ x) * (x 2 : ℂ) * psi100 a₀ x).re =
      groundLinearShift β m c ħ a₀ + 5 * β * m * ħ ^ 4 / (4 * a₀ ^ 4) := by
  rw [expect_neg_laplacian_psi100 ha₀, expect_laplacian_sq_psi100 ha₀, expect_z_psi100 a₀,
    Complex.zero_re, correctedLinearVrgup_apply, groundLinearShift_apply]
  field_simp [hc, ha₀.ne']; ring

/-- Corrected first-order ground-state energy shift using `correctedVrgup` (`(1 - 4\beta)` on
$p^4$ and $8 m^3 c^2$ relativistic denominator). -/
def correctedGroundLinearShift (β m c ħ a₀ : ℝ) : ℝ :=
  -2 * β * (m * c) ^ 2 * (ħ ^ 2 / (2 * m * a₀ ^ 2)) +
    4 * β * (m * c) ^ 2 * (5 * ħ ^ 4 / (8 * m ^ 3 * c ^ 2 * a₀ ^ 4))
theorem correctedGroundLinearShift_def : correctedGroundLinearShift = fun β m c ħ a₀ : ℝ ↦
    -2 * β * (m * c) ^ 2 * (ħ ^ 2 / (2 * m * a₀ ^ 2)) +
      4 * β * (m * c) ^ 2 * (5 * ħ ^ 4 / (8 * m ^ 3 * c ^ 2 * a₀ ^ 4)) := by
  funext β m c ħ a₀; rw [correctedGroundLinearShift]
@[simp] theorem correctedGroundLinearShift_apply (β m c ħ a₀ : ℝ) :
    correctedGroundLinearShift β m c ħ a₀ = -(2 * β * (m * c) ^ 2 * (ħ ^ 2 / (2 * m * a₀ ^ 2))) +
      4 * β * (m * c) ^ 2 * (5 * ħ ^ 4 / (8 * m ^ 3 * c ^ 2 * a₀ ^ 4)) := by
  rw [correctedGroundLinearShift, neg_mul, neg_mul, neg_mul]

/-- Derivation of `correctedGroundLinearShift` from `correctedVrgup` and $L^2$ expectations. -/
theorem correctedVrgup_groundExpect_eq_correctedGroundLinearShift (β m c e E_mag ħ : ℝ)
    {a₀ : ℝ} (ha₀ : 0 < a₀) : correctedVrgup β m c e E_mag
      (ħ ^ 2 * ∫ x : E3, (psi100 a₀ x).re * (-Δ (fun y : E3 ↦ (psi100 a₀ y).re) x))
      (ħ ^ 4 * ∫ x : E3, (Δ (fun y : E3 ↦ (psi100 a₀ y).re) x) ^ 2)
      (∫ x : E3, starRingEnd ℂ (psi100 a₀ x) * (x 2 : ℂ) * psi100 a₀ x).re =
      correctedGroundLinearShift β m c ħ a₀ := by
  rw [expect_neg_laplacian_psi100 ha₀, expect_laplacian_sq_psi100 ha₀, expect_z_psi100 a₀,
    Complex.zero_re, correctedVrgup_apply, correctedGroundLinearShift_apply]; ring

/-- Vanishing of `correctedGroundLinearShift` at $\beta = 0$. -/
theorem correctedGroundLinearShift_zero_beta (m c ħ a₀ : ℝ) :
    correctedGroundLinearShift 0 m c ħ a₀ = 0 := by simp

/-- Exact discrepancy between `groundLinearShift` and `correctedGroundLinearShift`. -/
theorem groundLinearShift_sub_correctedGroundLinearShift (β : ℝ) {m c : ℝ} (hm : m ≠ 0)
    (hc : c ≠ 0) (ħ : ℝ) {a₀ : ℝ} (ha₀ : a₀ ≠ 0) :
    groundLinearShift β m c ħ a₀ - correctedGroundLinearShift β m c ħ a₀ =
      5 * β * ħ ^ 4 * (m ^ 2 - 2) / (4 * m * a₀ ^ 4) := by
  rw [groundLinearShift_apply, correctedGroundLinearShift_apply]; field_simp [hm, hc, ha₀]; ring

/-! ### 3. Weak $H^2$ Form, Dipole $L^2$ Vector, and Polarizability (`GS_St.tex:248-304`) -/

/-- Dipole-weighted $1s$ wavefunction $x_2 \psi_{100}(x)$. -/
def zPsi100 (a₀ : ℝ) (x : E3) : ℂ := (x 2 : ℂ) * psi100 a₀ x
theorem zPsi100_def (a₀ : ℝ) : zPsi100 a₀ = fun x : E3 ↦ (x 2 : ℂ) * psi100 a₀ x := by
  ext x; rw [zPsi100]
theorem zPsi100_apply (a₀ : ℝ) (x : E3) : zPsi100 a₀ x = (x 2 : ℂ) * psi100 a₀ x := by
  rw [zPsi100]

/-- `zPsi100 a₀` lies in `L²(E3)` when `0 < a₀`. -/
theorem memLp_zPsi100 {a₀ : ℝ} (ha₀ : 0 < a₀) : MemLp (zPsi100 a₀) 2 volume := by
  have hm : AEStronglyMeasurable (zPsi100 a₀) volume := by
    rw [zPsi100_def]; simp_rw [psi100_apply]; fun_prop
  rw [memLp_two_iff_integrable_sq_norm hm]
  refine ((integrable_norm_pow_mul_exp_neg_mul 2 (a := 2 / a₀) (by positivity)).const_mul
    (Real.pi * a₀ ^ 3)⁻¹).mono' (hm.norm.pow 2) (ae_of_all _ fun x ↦ ?_)
  have h2 : x 2 ^ 2 ≤ ‖x‖ ^ 2 := by
    simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (norm_nonneg (x 2)) (PiLp.norm_apply_le x 2) 2
  rw [Real.norm_of_nonneg (sq_nonneg _), zPsi100_apply, psi100_eq_ofReal, ← Complex.ofReal_mul,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, ← psi100_re_eq, psi100_re_sq ha₀ x]
  rw [mul_left_comm (Real.pi * a₀ ^ 3)⁻¹]; gcongr

/-- $L^2(\mathbb{R}^3)$ embedding of `zPsi100 a₀`. -/
def zPsi100Lp (a₀ : ℝ) (ha₀ : 0 < a₀) : Lp ℂ 2 (volume : Measure E3) :=
  (memLp_zPsi100 ha₀).toLp (zPsi100 a₀)
theorem zPsi100Lp_def (a₀ : ℝ) (ha₀ : 0 < a₀) :
    zPsi100Lp a₀ ha₀ = (memLp_zPsi100 ha₀).toLp (zPsi100 a₀) := by rw [zPsi100Lp]
/-- Almost-everywhere representative of `zPsi100Lp a₀ ha₀`. -/
theorem zPsi100Lp_coeFn (a₀ : ℝ) (ha₀ : 0 < a₀) : (zPsi100Lp a₀ ha₀ : E3 → ℂ) =ᵐ[volume]
    zPsi100 a₀ := by rw [zPsi100Lp_def]; exact (memLp_zPsi100 ha₀).coeFn_toLp

/-- `psi100Lp` and `zPsi100Lp` are orthogonal in `L²(E3)` (`⟨z⟩ = 0`). -/
theorem inner_psi100Lp_zPsi100Lp {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ⟪psi100Lp a₀ ha₀, zPsi100Lp a₀ ha₀⟫_ℂ = 0 := by
  rw [psi100Lp_def, zPsi100Lp_def, inner_toLp_eq_integral]
  simpa [zPsi100_apply, mul_assoc] using expect_z_psi100 a₀

/-- Exact $L^2$ squared norm `‖zPsi100Lp a₀ ha₀‖ ^ 2 = a₀ ^ 2` (`⟨z²⟩ = a₀²`, Eq. 271). -/
theorem norm_zPsi100Lp_sq {a₀ : ℝ} (ha₀ : 0 < a₀) : ‖zPsi100Lp a₀ ha₀‖ ^ 2 = a₀ ^ 2 := by
  rw [zPsi100Lp_def, norm_toLp_sq_eq_integral]
  refine Complex.ofReal_injective ?_
  have heq : ((∫ x : E3, ‖zPsi100 a₀ x‖ ^ 2 : ℝ) : ℂ) =
      ∫ x : E3, starRingEnd ℂ (psi100 a₀ x) * ((x 2 : ℂ) ^ 2) * psi100 a₀ x := by
    rw [← show ∫ x : E3, ((‖zPsi100 a₀ x‖ ^ 2 : ℝ) : ℂ) =
        ((∫ x : E3, ‖zPsi100 a₀ x‖ ^ 2 : ℝ) : ℂ) from integral_ofReal]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hl : ‖zPsi100 a₀ x‖ ^ 2 =
        x 2 ^ 2 * ((Real.pi * a₀ ^ 3)⁻¹ * Real.exp (-(2 / a₀) * ‖x‖)) := by
      rw [zPsi100_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        psi100_eq_ofReal, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← psi100_re_eq,
        psi100_re_sq ha₀ x]
    have hr : starRingEnd ℂ (psi100 a₀ x) * ((x 2 : ℂ) ^ 2) * psi100 a₀ x =
        (((Real.pi * a₀ ^ 3)⁻¹ * Real.exp (-(2 / a₀) * ‖x‖) : ℝ) : ℂ) * (x 2 : ℂ) ^ 2 := by
      rw [psi100_eq_ofReal, Complex.conj_ofReal, mul_assoc, mul_comm ((x 2 : ℂ) ^ 2), ← mul_assoc,
        ← Complex.ofReal_mul, ← sq, ← psi100_re_eq, psi100_re_sq ha₀ x]
    simp only [hl, hr, Complex.ofReal_mul, Complex.ofReal_pow]; ring
  rw [heq, expect_z_sq_psi100 ha₀, Complex.ofReal_pow]

/-- Exact weak $H^2$ matrix element $\langle u | V'_{\mathrm{RGUP}} | 1,0,0 \rangle$
(`GS_St.tex:233, 252, 261`), realizing $\langle u | \nabla^4 | 1,0,0 \rangle$ via the symmetric
quadratic form $\langle \Delta u, \Delta \psi_{100} \rangle_{L^2}$ so the Coulomb-cusp $\delta_0$
contribution is preserved exactly. -/
def vPrimeMatrixElement (β m c e E_mag a₀ ħ : ℝ) (u : E3 → ℂ) : ℂ :=
  ((-2 * β * (m * c) ^ 2 / (e * E_mag) : ℝ) : ℂ) *
      ((ħ ^ 2 / (2 * m) : ℂ) * (∫ x : E3, starRingEnd ℂ (u x) * (-Δ (psi100 a₀) x)) -
        (ħ ^ 4 / (8 * m * c ^ 2) : ℂ) *
          (∫ x : E3, starRingEnd ℂ (Δ u x) * Δ (psi100 a₀) x)) -
    ((1 - β * (m * c) ^ 2 : ℝ) : ℂ) *
      (∫ x : E3, starRingEnd ℂ (u x) * zPsi100 a₀ x)

theorem vPrimeMatrixElement_def (β m c e E_mag a₀ ħ : ℝ) :
    vPrimeMatrixElement β m c e E_mag a₀ ħ = fun u : E3 → ℂ ↦
      ((-2 * β * (m * c) ^ 2 / (e * E_mag) : ℝ) : ℂ) *
          ((ħ ^ 2 / (2 * m) : ℂ) * (∫ x : E3, starRingEnd ℂ (u x) * (-Δ (psi100 a₀) x)) -
            (ħ ^ 4 / (8 * m * c ^ 2) : ℂ) *
              (∫ x : E3, starRingEnd ℂ (Δ u x) * Δ (psi100 a₀) x)) -
        ((1 - β * (m * c) ^ 2 : ℝ) : ℂ) *
          (∫ x : E3, starRingEnd ℂ (u x) * zPsi100 a₀ x) := by
  ext u; rw [vPrimeMatrixElement]

theorem vPrimeMatrixElement_apply (β m c e E_mag a₀ ħ : ℝ) (u : E3 → ℂ) :
    vPrimeMatrixElement β m c e E_mag a₀ ħ u =
      ((-2 * β * (m * c) ^ 2 / (e * E_mag) : ℝ) : ℂ) *
          ((ħ ^ 2 / (2 * m) : ℂ) * (∫ x : E3, starRingEnd ℂ (u x) * (-Δ (psi100 a₀) x)) -
            (ħ ^ 4 / (8 * m * c ^ 2) : ℂ) *
              (∫ x : E3, starRingEnd ℂ (Δ u x) * Δ (psi100 a₀) x)) -
        ((1 - β * (m * c) ^ 2 : ℝ) : ℂ) *
          (∫ x : E3, starRingEnd ℂ (u x) * zPsi100 a₀ x) := by
  rw [vPrimeMatrixElement]

/-- Physical scaling relation `(e * E_mag) * ⟨u | V'_RGUP | 1,0,0⟩ = ⟨u | V_RGUP | 1,0,0⟩`
(`GS_St.tex:224, 233, 261`), valid whenever `e ≠ 0` and `E_mag ≠ 0`. -/
theorem mul_vPrimeMatrixElement_eq (β m c a₀ ħ : ℝ) {e E_mag : ℝ} (he : e ≠ 0) (hE : E_mag ≠ 0)
    (u : E3 → ℂ) :
    ((e * E_mag : ℝ) : ℂ) * vPrimeMatrixElement β m c e E_mag a₀ ħ u =
      ((-2 * β * (m * c) ^ 2 : ℝ) : ℂ) *
          ((ħ ^ 2 / (2 * m) : ℂ) * (∫ x : E3, starRingEnd ℂ (u x) * (-Δ (psi100 a₀) x)) -
            (ħ ^ 4 / (8 * m * c ^ 2) : ℂ) *
              (∫ x : E3, starRingEnd ℂ (Δ u x) * Δ (psi100 a₀) x)) -
        ((e * E_mag * (1 - β * (m * c) ^ 2) : ℝ) : ℂ) *
          (∫ x : E3, starRingEnd ℂ (u x) * zPsi100 a₀ x) := by
  rw [vPrimeMatrixElement_apply, mul_sub, ← mul_assoc, ← Complex.ofReal_mul,
    mul_div_cancel₀ _ (mul_ne_zero he hE), ← mul_assoc, ← Complex.ofReal_mul]

/-- Diagonal ground-state matrix element $\langle 1,0,0 | V'_{\mathrm{RGUP}} | 1,0,0 \rangle$
matches `groundLinearShift β m c ħ a₀ / (e * E_mag)` exactly (preserving the $+5 / a_0^4$
biharmonic expectation). -/
theorem vPrimeMatrixElement_psi100 (β m c ħ : ℝ) {e E_mag a₀ : ℝ} (he : e ≠ 0) (hE : E_mag ≠ 0)
    (ha₀ : 0 < a₀) :
    vPrimeMatrixElement β m c e E_mag a₀ ħ (psi100 a₀) =
      ((groundLinearShift β m c ħ a₀ / (e * E_mag) : ℝ) : ℂ) := by
  have h1 : ∫ x : E3, starRingEnd ℂ (psi100 a₀ x) * (-Δ (psi100 a₀) x) =
      ((1 / a₀ ^ 2 : ℝ) : ℂ) := by
    rw [← expect_neg_laplacian_psi100 ha₀,
      show ((∫ x : E3, (psi100 a₀ x).re * (-Δ (fun y : E3 ↦ (psi100 a₀ y).re) x) : ℝ) : ℂ) =
        ∫ x : E3, (((psi100 a₀ x).re * (-Δ (fun y : E3 ↦ (psi100 a₀ y).re) x) : ℝ) : ℂ) from
        integral_ofReal.symm]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [psi100_eq_ofReal, Complex.conj_ofReal, laplacian_psi100_eq_ofReal, Complex.ofReal_re]
    push_cast; ring
  have h2 : ∫ x : E3, starRingEnd ℂ (Δ (psi100 a₀) x) * Δ (psi100 a₀) x =
      ((5 / a₀ ^ 4 : ℝ) : ℂ) := by
    rw [← expect_laplacian_sq_psi100 ha₀,
      show ((∫ x : E3, (Δ (fun y : E3 ↦ (psi100 a₀ y).re) x) ^ 2 : ℝ) : ℂ) =
        ∫ x : E3, (((Δ (fun y : E3 ↦ (psi100 a₀ y).re) x) ^ 2 : ℝ) : ℂ) from
        integral_ofReal.symm]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [laplacian_psi100_eq_ofReal, Complex.conj_ofReal]; push_cast; ring
  have h3 : ∫ x : E3, starRingEnd ℂ (psi100 a₀ x) * zPsi100 a₀ x = 0 := by
    simpa [zPsi100_apply, mul_assoc] using expect_z_psi100 a₀
  rw [vPrimeMatrixElement_apply, h1, h2, h3, groundLinearShift_apply]
  push_cast; field_simp [he, hE]; ring

/-- Cross matrix element $\langle z \psi_{100} | V'_{\mathrm{RGUP}} | 1,0,0 \rangle$: the weak
$H^2$ kinetic-biharmonic cross terms vanish identically by `coordFlip 2` parity, leaving
$-(1 - \beta (m c)^2) a_0^2$ (`GS_St.tex:266-276`). -/
theorem vPrimeMatrixElement_zPsi100 (β m c e E_mag ħ : ℝ) {a₀ : ℝ} (ha₀ : 0 < a₀) :
    vPrimeMatrixElement β m c e E_mag a₀ ħ (zPsi100 a₀) =
      ((-((1 - β * (m * c) ^ 2) * a₀ ^ 2) : ℝ) : ℂ) := by
  have h1 : ∫ x : E3, starRingEnd ℂ (zPsi100 a₀ x) * (-Δ (psi100 a₀) x) = 0 := by
    refine integral_eq_zero_of_coordFlip 2 fun x ↦ ?_
    rw [zPsi100_apply, zPsi100_apply,
      laplacian_coordFlip_complex 2 (fun y ↦ psi100_coordFlip a₀ 2 y) x]
    simp only [coordFlip_apply, ite_true, psi100_coordFlip, map_mul, Complex.conj_ofReal]
    push_cast; ring
  have h2 : ∫ x : E3, starRingEnd ℂ (Δ (zPsi100 a₀) x) * Δ (psi100 a₀) x = 0 := by
    have hz_odd : ∀ y : E3, zPsi100 a₀ (coordFlip 2 y) = -zPsi100 a₀ y := fun y ↦ by
      rw [zPsi100_apply, zPsi100_apply]; simp [coordFlip_apply]
    refine integral_eq_zero_of_coordFlip 2 fun x ↦ ?_
    rw [laplacian_coordFlip_neg_complex 2 hz_odd x,
      laplacian_coordFlip_complex 2 (fun y ↦ psi100_coordFlip a₀ 2 y) x, map_neg]
    ring
  have h3 : ∫ x : E3, starRingEnd ℂ (zPsi100 a₀ x) * zPsi100 a₀ x = (a₀ ^ 2 : ℂ) := by
    rw [← expect_z_sq_psi100 ha₀]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [zPsi100_apply, map_mul, Complex.conj_ofReal]; ring
  rw [vPrimeMatrixElement_apply, h1, h2, h3]; push_cast; ring

/-- Exact parity selection for `coordFlip 2`-odd states: the kinetic and biharmonic $H^2$ matrix
elements vanish identically, so `vPrimeMatrixElement` reduces to the pure dipole pairing. -/
theorem vPrimeMatrixElement_of_odd_coordFlip2 (β m c e E_mag a₀ ħ : ℝ) {u : E3 → ℂ}
    (hu : ∀ x : E3, u (coordFlip 2 x) = -u x) :
    vPrimeMatrixElement β m c e E_mag a₀ ħ u =
      -((1 - β * (m * c) ^ 2 : ℝ) : ℂ) * ∫ x : E3, starRingEnd ℂ (u x) * zPsi100 a₀ x := by
  have h1 : ∫ x : E3, starRingEnd ℂ (u x) * (-Δ (psi100 a₀) x) = 0 := by
    refine integral_eq_zero_of_coordFlip 2 fun x ↦ ?_
    rw [hu x, laplacian_coordFlip_complex 2 (fun y ↦ psi100_coordFlip a₀ 2 y) x, map_neg]; ring
  have h2 : ∫ x : E3, starRingEnd ℂ (Δ u x) * Δ (psi100 a₀) x = 0 := by
    refine integral_eq_zero_of_coordFlip 2 fun x ↦ ?_
    rw [laplacian_coordFlip_neg_complex 2 hu x,
      laplacian_coordFlip_complex 2 (fun y ↦ psi100_coordFlip a₀ 2 y) x, map_neg]; ring
  rw [vPrimeMatrixElement_apply, h1, h2]; ring

/-- Exact parity selection for `coordFlip 2`-even states: the dipole matrix element vanishes
identically, so the squared matrix element is $\mathcal{O}(\beta^2)$ as $\beta \to 0$. -/
theorem vPrimeMatrixElement_of_even_coordFlip2 (β m c e E_mag a₀ ħ : ℝ) {u : E3 → ℂ}
    (hu : ∀ x : E3, u (coordFlip 2 x) = u x) :
    vPrimeMatrixElement β m c e E_mag a₀ ħ u =
      ((-2 * β * (m * c) ^ 2 / (e * E_mag) : ℝ) : ℂ) *
        ((ħ ^ 2 / (2 * m) : ℂ) * (∫ x : E3, starRingEnd ℂ (u x) * (-Δ (psi100 a₀) x)) -
          (ħ ^ 4 / (8 * m * c ^ 2) : ℂ) *
            (∫ x : E3, starRingEnd ℂ (Δ u x) * Δ (psi100 a₀) x)) := by
  have h3 : ∫ x : E3, starRingEnd ℂ (u x) * zPsi100 a₀ x = 0 := by
    refine integral_eq_zero_of_coordFlip 2 fun x ↦ ?_
    rw [hu x, zPsi100_apply, zPsi100_apply]
    simp only [coordFlip_apply, ite_true, psi100_coordFlip]; push_cast; ring
  rw [vPrimeMatrixElement_apply, h3, mul_zero, sub_zero]

/-- For any fixed `coordFlip 2`-even state `u`, the squared matrix element
`|vPrimeMatrixElement ... u|²` is $\mathcal{O}(\beta^2)$ as $\beta \to 0$. -/
theorem isBigO_norm_vPrimeMatrixElement_sq_of_even (m c a₀ ħ : ℝ) {e E_mag : ℝ} (he : e ≠ 0)
    (hE : E_mag ≠ 0) {u : E3 → ℂ} (hu : ∀ x : E3, u (coordFlip 2 x) = u x) :
    (fun β : ℝ ↦ ‖vPrimeMatrixElement β m c e E_mag a₀ ħ u‖ ^ 2) =O[𝓝 (0 : ℝ)]
      (fun β : ℝ ↦ β ^ 2) := by
  let K : ℂ := (ħ ^ 2 / (2 * m) : ℂ) * (∫ x : E3, starRingEnd ℂ (u x) * (-Δ (psi100 a₀) x)) -
      (ħ ^ 4 / (8 * m * c ^ 2) : ℂ) * (∫ x : E3, starRingEnd ℂ (Δ u x) * Δ (psi100 a₀) x)
  have hEq : (fun β : ℝ ↦ ‖vPrimeMatrixElement β m c e E_mag a₀ ħ u‖ ^ 2) =
      fun β : ℝ ↦ ((4 * (m * c) ^ 4 / (e * E_mag) ^ 2) * ‖K‖ ^ 2) * β ^ 2 := funext fun β ↦ by
    rw [vPrimeMatrixElement_of_even_coordFlip2 β m c e E_mag a₀ ħ hu]
    change ‖((-2 * β * (m * c) ^ 2 / (e * E_mag) : ℝ) : ℂ) * K‖ ^ 2 = _
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    field_simp [he, hE]; ring
  rw [hEq]; exact (isBigO_refl _ _).const_mul_left _

/-- Dipole $L^2(\mathbb{R}^3)$ component $(1 - \beta (m c)^2) z \psi_{100}$ of
$V'_{\mathrm{RGUP}} |1,0,0\rangle$ (`GS_St.tex:261-276`), which is genuinely in `Lp ℂ 2 volume`
and captures the entire $\mathcal{O}(\beta)$ polarizability expectation. -/
def vPrimeDipoleLp (β m c a₀ : ℝ) (ha₀ : 0 < a₀) : Lp ℂ 2 (volume : Measure E3) :=
  ((1 - β * (m * c) ^ 2 : ℝ) : ℂ) • zPsi100Lp a₀ ha₀

theorem vPrimeDipoleLp_def (β m c a₀ : ℝ) (ha₀ : 0 < a₀) :
    vPrimeDipoleLp β m c a₀ ha₀ = ((1 - β * (m * c) ^ 2 : ℝ) : ℂ) • zPsi100Lp a₀ ha₀ := by
  rw [vPrimeDipoleLp]

/-- `vPrimeDipoleLp` is orthogonal to `psi100Lp` in `L²(E3)` (`⟨z⟩ = 0`). -/
theorem inner_psi100Lp_vPrimeDipoleLp (β m c : ℝ) {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ⟪psi100Lp a₀ ha₀, vPrimeDipoleLp β m c a₀ ha₀⟫_ℂ = 0 := by
  rw [vPrimeDipoleLp_def, inner_smul_right, inner_psi100Lp_zPsi100Lp ha₀, mul_zero]

/-- Exact $L^2$ norm squared `‖vPrimeDipoleLp β m c a₀ ha₀‖ ^ 2 = (1 - β(mc)²)² a₀²`. -/
theorem norm_vPrimeDipoleLp_sq (β m c : ℝ) {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ‖vPrimeDipoleLp β m c a₀ ha₀‖ ^ 2 = (1 - β * (m * c) ^ 2) ^ 2 * a₀ ^ 2 := by
  rw [vPrimeDipoleLp_def, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    norm_zPsi100Lp_sq ha₀]

/-- Eq. (276) (`\label{2p}`) matches `‖vPrimeDipoleLp‖²` up to $\mathcal{O}(\beta^2)$ as
$\beta \to 0$, while `‖vPrimeMatrixElement ... (psi100 a₀)‖²` (the omitted $n = 1$ term in
Eq. 256) is also $\mathcal{O}(\beta^2)$ for `e ≠ 0`, `E_mag ≠ 0`. -/
theorem isBigO_norm_vPrimeDipoleLp_sq (m c : ℝ) {e E_mag a₀ : ℝ} (he : e ≠ 0) (hE : E_mag ≠ 0)
    (ha₀ : 0 < a₀) (ħ : ℝ) :
    ((fun β : ℝ ↦ ‖vPrimeDipoleLp β m c a₀ ha₀‖ ^ 2 - (1 - 2 * β * (m * c) ^ 2) * a₀ ^ 2)
        =O[𝓝 (0 : ℝ)] (fun β ↦ β ^ 2)) ∧
      ((fun β : ℝ ↦ ‖vPrimeMatrixElement β m c e E_mag a₀ ħ (psi100 a₀)‖ ^ 2)
        =O[𝓝 (0 : ℝ)] (fun β ↦ β ^ 2)) := by
  have h1 : ∀ β, ‖vPrimeDipoleLp β m c a₀ ha₀‖ ^ 2 - (1 - 2 * β * (m * c) ^ 2) * a₀ ^ 2 =
      ((m * c) ^ 4 * a₀ ^ 2) * β ^ 2 := fun β ↦ by rw [norm_vPrimeDipoleLp_sq]; ring
  have h2 : ∀ β, ‖vPrimeMatrixElement β m c e E_mag a₀ ħ (psi100 a₀)‖ ^ 2 =
      ((4 * (m * c) ^ 4 / (e * E_mag) ^ 2) *
        (ħ ^ 2 / (2 * m * a₀ ^ 2) - 5 * ħ ^ 4 / (8 * m * c ^ 2 * a₀ ^ 4)) ^ 2) * β ^ 2 :=
    fun β ↦ by
      rw [vPrimeMatrixElement_psi100 β m c ħ he hE ha₀, groundLinearShift_apply,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
      field_simp [he, hE]; ring
  simp_rw [funext h1, funext h2]
  exact ⟨(isBigO_refl _ _).const_mul_left _, (isBigO_refl _ _).const_mul_left _⟩

/-- Bessel completeness bound for any orthonormal family `u` orthogonal to `psi100Lp`, proved
from `Orthonormal.tsum_inner_products_le`. -/
theorem bessel_perp_ground_tsum_le {ι : Type*} {a₀ : ℝ} (ha₀ : 0 < a₀)
    {u : ι → Lp ℂ 2 (volume : Measure E3)} (hu : Orthonormal ℂ u)
    (hu_perp : ∀ k, ⟪u k, psi100Lp a₀ ha₀⟫_ℂ = 0) (w : Lp ℂ 2 (volume : Measure E3)) :
    Summable (fun k ↦ ‖⟪u k, w⟫_ℂ‖ ^ 2) ∧
      ∑' k, ‖⟪u k, w⟫_ℂ‖ ^ 2 ≤ ‖w‖ ^ 2 - ‖⟪psi100Lp a₀ ha₀, w⟫_ℂ‖ ^ 2 := by
  let g := psi100Lp a₀ ha₀; let y := w - ⟪g, w⟫_ℂ • g
  have hi : ∀ k, ⟪u k, y⟫_ℂ = ⟪u k, w⟫_ℂ := fun k ↦ by
    dsimp [y]; rw [inner_sub_right, inner_smul_right, hu_perp k, mul_zero, sub_zero]
  have hy : ‖y‖ ^ 2 = ‖w‖ ^ 2 - ‖⟪g, w⟫_ℂ‖ ^ 2 := by
    dsimp [y]
    rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right, norm_smul, mul_pow, norm_psi100Lp ha₀, one_pow,
      mul_one, mul_comm ⟪g, w⟫_ℂ ⟪w, g⟫_ℂ, show RCLike.re (⟪w, g⟫_ℂ * ⟪g, w⟫_ℂ) =
        ‖⟪g, w⟫_ℂ‖ ^ 2 by rw [← inner_conj_symm (𝕜 := ℂ) w g, mul_comm, Complex.mul_conj',
          ← Complex.ofReal_pow, RCLike.re_eq_complex_re, Complex.ofReal_re]]; ring
  exact ⟨by simpa [hi] using hu.inner_products_summable y,
    by rw [← hy]; simpa [hi] using hu.tsum_inner_products_le y⟩

private lemma summable_div_sub_le {ι : Type*} {M E : ι → ℝ} {E₁ d₀ : ℝ} (hd₀ : 0 < d₀)
    (hM_nonneg : ∀ k, 0 ≤ M k) (hM_sum : Summable M) (hE : ∀ k, d₀ ≤ E k - E₁) :
    Summable (fun k ↦ M k / (E k - E₁)) ∧ ∑' k, M k / (E k - E₁) ≤ d₀⁻¹ * ∑' k, M k := by
  have ht : ∀ k, M k / (E k - E₁) ≤ d₀⁻¹ * M k := fun k ↦ by
    rw [inv_mul_eq_div]; exact div_le_div_of_nonneg_left (hM_nonneg k) hd₀ (hE k)
  have hs : Summable (fun k ↦ M k / (E k - E₁)) := Summable.of_nonneg_of_le
    (fun k ↦ div_nonneg (hM_nonneg k) (hd₀.le.trans (hE k))) ht (hM_sum.mul_left d₀⁻¹)
  exact ⟨hs, by rw [← hM_sum.tsum_mul_left]; exact hs.tsum_le_tsum ht (hM_sum.mul_left d₀⁻¹)⟩

/-- Unsöld / Bessel polarizability upper bound (`GS_St.tex:252, 284`) via
`Orthonormal.tsum_inner_products_le`. -/
theorem unsold_bessel_polarizability_le {ι : Type*} {a₀ e : ℝ} (ha₀ : 0 < a₀) (he : e ≠ 0)
    {u : ι → Lp ℂ 2 (volume : Measure E3)} (hu : Orthonormal ℂ u)
    (hu_perp : ∀ k, ⟪u k, psi100Lp a₀ ha₀⟫_ℂ = 0)
    {E : ι → ℝ} {E₁ : ℝ} (hE : ∀ k, (3 / 8 : ℝ) * (e ^ 2 / a₀) ≤ E k - E₁)
    (w : Lp ℂ 2 (volume : Measure E3)) :
    Summable (fun k ↦ ‖⟪u k, w⟫_ℂ‖ ^ 2 / (E k - E₁)) ∧
      2 * e ^ 2 * ∑' k, ‖⟪u k, w⟫_ℂ‖ ^ 2 / (E k - E₁) ≤
        (16 * a₀ / 3) * (‖w‖ ^ 2 - ‖⟪psi100Lp a₀ ha₀, w⟫_ℂ‖ ^ 2) := by
  let d₀ : ℝ := (3 / 8 : ℝ) * (e ^ 2 / a₀); have hd₀ : 0 < d₀ := by dsimp [d₀]; positivity
  obtain ⟨hsn, hle⟩ := bessel_perp_ground_tsum_le ha₀ hu hu_perp w
  obtain ⟨hsum, htsum⟩ := summable_div_sub_le hd₀ (fun _ ↦ sq_nonneg _) hsn hE
  refine ⟨hsum, ?_⟩
  have h1 := (mul_le_mul_of_nonneg_left htsum (by positivity : 0 ≤ 2 * e ^ 2)).trans_eq
    (by rw [← mul_assoc, show 2 * e ^ 2 * d₀⁻¹ = 16 * a₀ / 3 by
      dsimp [d₀]; field_simp [he, ha₀.ne']; ring])
  exact h1.trans (mul_le_mul_of_nonneg_left hle (by positivity))

/-- Specialization of `unsold_bessel_polarizability_le` to `vPrimeDipoleLp`, giving the exact
$L^2$ Bessel upper bound on the dipole polarizability sum. -/
theorem unsold_bessel_dipole_le {ι : Type*} (β m c : ℝ) {a₀ e : ℝ} (ha₀ : 0 < a₀) (he : e ≠ 0)
    {u : ι → Lp ℂ 2 (volume : Measure E3)} (hu : Orthonormal ℂ u)
    (hu_perp : ∀ k, ⟪u k, psi100Lp a₀ ha₀⟫_ℂ = 0)
    {E : ι → ℝ} {E₁ : ℝ} (hE : ∀ k, (3 / 8 : ℝ) * (e ^ 2 / a₀) ≤ E k - E₁) :
    Summable (fun k ↦ ‖⟪u k, vPrimeDipoleLp β m c a₀ ha₀⟫_ℂ‖ ^ 2 / (E k - E₁)) ∧
      2 * e ^ 2 * ∑' k, ‖⟪u k, vPrimeDipoleLp β m c a₀ ha₀⟫_ℂ‖ ^ 2 / (E k - E₁) ≤
        (16 * a₀ / 3) * ((1 - β * (m * c) ^ 2) ^ 2 * a₀ ^ 2) := by
  have h := unsold_bessel_polarizability_le ha₀ he hu hu_perp hE (vPrimeDipoleLp β m c a₀ ha₀)
  rwa [inner_psi100Lp_vPrimeDipoleLp β m c ha₀, norm_zero, zero_pow two_ne_zero, sub_zero,
    norm_vPrimeDipoleLp_sq β m c ha₀] at h

/-- Exact Unsöld–Bessel polarizability bound for any orthonormal family of `coordFlip 2`-odd
states evaluated via the exact weak $H^2$ form `vPrimeMatrixElement` (with zero missing $\delta_0$
contribution). -/
theorem unsold_bessel_vPrimeMatrixElement_odd_le {ι : Type*} (β m c E_mag ħ : ℝ) {a₀ e : ℝ}
    (ha₀ : 0 < a₀) (he : e ≠ 0) {f : ι → E3 → ℂ}
    (hf_mem : ∀ k, MemLp (f k) 2 volume) (hf_odd : ∀ k x, f k (coordFlip 2 x) = -f k x)
    (hu : Orthonormal ℂ (fun k ↦ (hf_mem k).toLp (f k)))
    {E : ι → ℝ} {E₁ : ℝ} (hE : ∀ k, (3 / 8 : ℝ) * (e ^ 2 / a₀) ≤ E k - E₁) :
    Summable (fun k ↦ ‖vPrimeMatrixElement β m c e E_mag a₀ ħ (f k)‖ ^ 2 / (E k - E₁)) ∧
      2 * e ^ 2 * ∑' k, ‖vPrimeMatrixElement β m c e E_mag a₀ ħ (f k)‖ ^ 2 / (E k - E₁) ≤
        (16 * a₀ / 3) * ((1 - β * (m * c) ^ 2) ^ 2 * a₀ ^ 2) := by
  have hu_perp : ∀ k, ⟪(hf_mem k).toLp (f k), psi100Lp a₀ ha₀⟫_ℂ = 0 := fun k ↦ by
    rw [psi100Lp_def, inner_toLp_eq_integral]
    refine integral_eq_zero_of_coordFlip 2 fun x ↦ ?_
    rw [hf_odd k x, psi100_coordFlip, map_neg]; ring
  have hmat : ∀ k, ‖vPrimeMatrixElement β m c e E_mag a₀ ħ (f k)‖ ^ 2 =
      ‖⟪(hf_mem k).toLp (f k), vPrimeDipoleLp β m c a₀ ha₀⟫_ℂ‖ ^ 2 := fun k ↦ by
    rw [vPrimeMatrixElement_of_odd_coordFlip2 β m c e E_mag a₀ ħ (hf_odd k),
      vPrimeDipoleLp_def, inner_smul_right, zPsi100Lp_def, inner_toLp_eq_integral,
      neg_mul, norm_neg]
  simpa only [hmat] using unsold_bessel_dipole_le β m c ha₀ he hu hu_perp hE

/-! ### 4. Hydrogen Energy Gaps, Polarizability Bound, and Eq. (298) Erratum -/

/-- Unperturbed hydrogen Bohr energy level $E_n = -e^2 / (2 a_0 n^2)$ (`GS_St.tex:280`). -/
def hydrogenEnergy (e a₀ : ℝ) (n : ℕ) : ℝ := -(e ^ 2) / (2 * a₀ * (n : ℝ) ^ 2)
theorem hydrogenEnergy_def : hydrogenEnergy = fun (e a₀ : ℝ) (n : ℕ) ↦ -(e ^ 2) /
    (2 * a₀ * (n : ℝ) ^ 2) := by funext e a₀ n; rw [hydrogenEnergy]
@[simp] theorem hydrogenEnergy_apply (e a₀ : ℝ) (n : ℕ) :
    hydrogenEnergy e a₀ n = -(e ^ 2) / (2 * a₀ * (n : ℝ) ^ 2) := by rw [hydrogenEnergy]

/-- Exact energy difference $-E_1 + E_n = \frac{e^2}{2 a_0}\left(1 - \frac{1}{n^2}\right)$
(`GS_St.tex:284`). -/
theorem hydrogenEnergy_sub_ground_eq (e a₀ : ℝ) {n : ℕ} (hn : n ≠ 0) :
    hydrogenEnergy e a₀ n - hydrogenEnergy e a₀ 1 =
      (e ^ 2 / (2 * a₀)) * (1 - 1 / (n : ℝ) ^ 2) := by
  rw [hydrogenEnergy_apply, hydrogenEnergy_apply]; field_simp [Nat.cast_ne_zero.mpr hn]; ring

/-- Exact first excited gap $-E_1 + E_2 = \frac{3}{8}\frac{e^2}{a_0}$ (`\label{3p}`, Eq. 284). -/
theorem hydrogenEnergy_sub_ground_eq_two (e a₀ : ℝ) :
    hydrogenEnergy e a₀ 2 - hydrogenEnergy e a₀ 1 = (3 / 8 : ℝ) * (e ^ 2 / a₀) := by
  rw [hydrogenEnergy_sub_ground_eq e a₀ (by norm_num)]; norm_num; ring

/-- Uniform hydrogen denominator lower bound $-E_1 + E_n \ge \frac{3}{8}\frac{e^2}{a_0}$ for all
$n \ge 2$ (`\label{3p}`, Eq. 284). -/
theorem hydrogenEnergy_sub_ground_ge (e : ℝ) {a₀ : ℝ} (ha₀ : 0 < a₀) {n : ℕ} (hn : 2 ≤ n) :
    (3 / 8 : ℝ) * (e ^ 2 / a₀) ≤ hydrogenEnergy e a₀ n - hydrogenEnergy e a₀ 1 := by
  have h2n : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith [show (2 : ℝ) ≤ n from by exact_mod_cast hn]
  rw [hydrogenEnergy_sub_ground_eq e a₀ (by omega),
    show (3 / 8 : ℝ) * (e ^ 2 / a₀) = (e ^ 2 / (2 * a₀)) * (1 - 1 / 4) by ring]
  gcongr

/-- Strict gap bound $-E_1 + E_n > \frac{3}{8}\frac{e^2}{a_0}$ for $n \ge 3$ when $e \neq 0$. -/
theorem hydrogenEnergy_sub_ground_gt {e a₀ : ℝ} (he : e ≠ 0) (ha₀ : 0 < a₀) {n : ℕ}
    (hn : 3 ≤ n) :
    (3 / 8 : ℝ) * (e ^ 2 / a₀) < hydrogenEnergy e a₀ n - hydrogenEnergy e a₀ 1 := by
  have h9 : (9 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith [show (3 : ℝ) ≤ n from by exact_mod_cast hn]
  have hlt : (1 / (n : ℝ) ^ 2) < 1 / 4 :=
    lt_of_le_of_lt (one_div_le_one_div_of_le (by norm_num) h9) (by norm_num)
  rw [hydrogenEnergy_sub_ground_eq e a₀ (by omega),
    show (3 / 8 : ℝ) * (e ^ 2 / a₀) = (e ^ 2 / (2 * a₀)) * (1 - 1 / 4) by ring]
  exact mul_lt_mul_of_pos_left (by linarith) (by positivity)

/-- Non-vacuity witness for `unsold_bessel_vPrimeMatrixElement_odd_le`: the genuine $2p_0$
hydrogen eigenstate `psi210 a₀` is `coordFlip 2`-odd, normalized in `Lp ℂ 2 volume`, and satisfies
the Bohr gap hypothesis at `n = 2`. -/
theorem unsold_bessel_vPrimeMatrixElement_odd_le_witness_psi210 (β m c E_mag ħ : ℝ) {a₀ e : ℝ}
    (ha₀ : 0 < a₀) (he : e ≠ 0) :
    2 * e ^ 2 * (‖vPrimeMatrixElement β m c e E_mag a₀ ħ (psi210 a₀)‖ ^ 2 /
        (hydrogenEnergy e a₀ 2 - hydrogenEnergy e a₀ 1)) ≤
      (16 * a₀ / 3) * ((1 - β * (m * c) ^ 2) ^ 2 * a₀ ^ 2) := by
  have hodd : ∀ _ : Unit, ∀ x : E3, psi210 a₀ (coordFlip 2 x) = -psi210 a₀ x := fun _ x ↦ by
    rw [psi210_apply, psi210_apply]
    simp only [coordFlip_apply, ite_true, neg_div, Complex.ofReal_neg, norm_coordFlip]
    ring
  have hnorm210 : ‖(memLp_psi210 ha₀).toLp (psi210 a₀)‖ = 1 := by
    simpa [psi210Lp_def] using (orthonormal_n2Basis ha₀).1 (2 : Fin 4)
  have horth : Orthonormal ℂ (fun _ : Unit ↦ (memLp_psi210 ha₀).toLp (psi210 a₀)) :=
    ⟨fun _ ↦ hnorm210, fun _ _ h ↦ absurd rfl h⟩
  have h := (unsold_bessel_vPrimeMatrixElement_odd_le (ι := Unit) β m c E_mag ħ ha₀ he
    (fun _ ↦ memLp_psi210 ha₀) hodd horth (E := fun _ ↦ hydrogenEnergy e a₀ 2)
    (E₁ := hydrogenEnergy e a₀ 1) (fun _ ↦ (hydrogenEnergy_sub_ground_eq_two e a₀).ge)).2
  rw [tsum_fintype, Fintype.sum_unique] at h
  exact h

/-- Second-order Stark shift $\Delta_{\mathrm{shift}} = -\frac{1}{2} \alpha_p |\vec{E}|^2$. -/
def starkShiftFromPolarizability (αp E_mag : ℝ) : ℝ := -(1 / 2 : ℝ) * αp * E_mag ^ 2
theorem starkShiftFromPolarizability_def : starkShiftFromPolarizability = fun αp E_mag : ℝ ↦
    -(1 / 2 : ℝ) * αp * E_mag ^ 2 := by funext αp E_mag; rw [starkShiftFromPolarizability]
@[simp] theorem starkShiftFromPolarizability_apply (αp E_mag : ℝ) :
    starkShiftFromPolarizability αp E_mag = -(2⁻¹ * αp * E_mag ^ 2) := by
  rw [starkShiftFromPolarizability, one_div, neg_mul, neg_mul]

/-- Eq. (288) (`\label{ma}`) strict polarizability upper bound
$\alpha_p < (1 - 2\beta (mc)^2) \frac{16 a_0^3}{3}$. -/
theorem polarizability_lt_paper_bound {ι : Type*} {β m c e a₀ : ℝ} (ha₀ : 0 < a₀) (he : e ≠ 0)
    {M : ι → ℝ} {E : ι → ℝ} {E₁ : ℝ} (hM_nonneg : ∀ k, 0 ≤ M k) (hM_sum : Summable M)
    (hM_bd : ∑' k, M k ≤ (1 - 2 * β * (m * c) ^ 2) * a₀ ^ 2)
    (hE : ∀ k, (3 / 8 : ℝ) * (e ^ 2 / a₀) ≤ E k - E₁)
    (hstrict : ∑' k, M k < (1 - 2 * β * (m * c) ^ 2) * a₀ ^ 2 ∨
      ∃ k, 0 < M k ∧ (3 / 8 : ℝ) * (e ^ 2 / a₀) < E k - E₁) :
    2 * e ^ 2 * ∑' k, M k / (E k - E₁) < (1 - 2 * β * (m * c) ^ 2) * (16 * a₀ ^ 3 / 3) := by
  let d₀ : ℝ := (3 / 8 : ℝ) * (e ^ 2 / a₀); have hd₀ : 0 < d₀ := by dsimp [d₀]; positivity
  obtain ⟨hsum, htsum_le⟩ := summable_div_sub_le hd₀ hM_nonneg hM_sum hE
  have hlt : ∑' k, M k / (E k - E₁) < d₀⁻¹ * ((1 - 2 * β * (m * c) ^ 2) * a₀ ^ 2) := by
    rcases hstrict with hlt | ⟨k₀, hk₀, hEk₀⟩
    · exact htsum_le.trans_lt (mul_lt_mul_of_pos_left hlt (inv_pos.mpr hd₀))
    · have hk_lt : M k₀ / (E k₀ - E₁) < d₀⁻¹ * M k₀ := by
        rw [inv_mul_eq_div]; exact div_lt_div_of_pos_left hk₀ hd₀ hEk₀
      have hdiff := ((hM_sum.mul_left d₀⁻¹).sub hsum).le_tsum k₀ fun k _ ↦ sub_nonneg.mpr
        (by rw [inv_mul_eq_div]; exact div_le_div_of_nonneg_left (hM_nonneg k) hd₀ (hE k))
      rw [(hM_sum.mul_left d₀⁻¹).tsum_sub hsum, hM_sum.tsum_mul_left] at hdiff
      exact (by linarith : ∑' k, M k / (E k - E₁) < d₀⁻¹ * ∑' k, M k).trans_le
        (mul_le_mul_of_nonneg_left hM_bd (inv_nonneg.mpr hd₀.le))
  have hlt2 := mul_lt_mul_of_pos_left hlt (by positivity : 0 < 2 * e ^ 2)
  rwa [← mul_assoc, show 2 * e ^ 2 * d₀⁻¹ = 16 * a₀ / 3 by
    dsimp [d₀]; field_simp [he, ha₀.ne']; ring,
    show (16 * a₀ / 3) * ((1 - 2 * β * (m * c) ^ 2) * a₀ ^ 2) =
      (1 - 2 * β * (m * c) ^ 2) * (16 * a₀ ^ 3 / 3) by ring] at hlt2

/-- Specialization of `polarizability_lt_paper_bound` to Bohr hydrogen levels `n k ≥ 2`. -/
theorem polarizability_lt_paper_bound_hydrogen {ι : Type*} {β m c e a₀ : ℝ} (ha₀ : 0 < a₀)
    (he : e ≠ 0) {M : ι → ℝ} {n : ι → ℕ} (hM_nonneg : ∀ k, 0 ≤ M k) (hM_sum : Summable M)
    (hM_bd : ∑' k, M k ≤ (1 - 2 * β * (m * c) ^ 2) * a₀ ^ 2) (hn : ∀ k, 2 ≤ n k)
    (hstrict : ∑' k, M k < (1 - 2 * β * (m * c) ^ 2) * a₀ ^ 2 ∨ ∃ k, 0 < M k ∧ 3 ≤ n k) :
    2 * e ^ 2 * ∑' k, M k / (hydrogenEnergy e a₀ (n k) - hydrogenEnergy e a₀ 1) <
      (1 - 2 * β * (m * c) ^ 2) * (16 * a₀ ^ 3 / 3) :=
  polarizability_lt_paper_bound ha₀ he hM_nonneg hM_sum hM_bd
    (fun k ↦ hydrogenEnergy_sub_ground_ge e ha₀ (hn k)) (hstrict.elim Or.inl fun ⟨k, hk, hn3⟩ ↦
      Or.inr ⟨k, hk, hydrogenEnergy_sub_ground_gt he ha₀ hn3⟩)

/-- Eq. (292) (`\label{uls}`) Stark energy shift lower bound
$\Delta_{\mathrm{shift}} > -(1 - 2\beta (mc)^2)\frac{8 a_0^3}{3}|\vec{E}|^2$. -/
theorem starkShift_gt_paper_bound {αp β m c a₀ E_mag : ℝ} (hE : E_mag ≠ 0)
    (hα : αp < (1 - 2 * β * (m * c) ^ 2) * (16 * a₀ ^ 3 / 3)) :
    -(1 - 2 * β * (m * c) ^ 2) * (8 * a₀ ^ 3 / 3) * E_mag ^ 2 <
      starkShiftFromPolarizability αp E_mag := by
  have hE2 : 0 < E_mag ^ 2 := sq_pos_of_ne_zero hE
  rw [starkShiftFromPolarizability_apply]; nlinarith

/-- Standard $\beta = 0$ lower bound $-\frac{8 a_0^3}{3}|\vec{E}|^2$ (`GS_St.tex:294`) and strict
raising of the lower limit for $\beta > 0$. -/
theorem starkShift_lower_bound_beta_zero_and_strictMono {β m c a₀ E_mag : ℝ} (hβ : 0 < β)
    (hmc : m * c ≠ 0) (ha₀ : 0 < a₀) (hE : E_mag ≠ 0) :
    -(1 - 2 * (0 : ℝ) * (m * c) ^ 2) * (8 * a₀ ^ 3 / 3) * E_mag ^ 2 =
        -(8 * a₀ ^ 3 / 3) * E_mag ^ 2 ∧ -(8 * a₀ ^ 3 / 3) * E_mag ^ 2 <
        -(1 - 2 * β * (m * c) ^ 2) * (8 * a₀ ^ 3 / 3) * E_mag ^ 2 := by
  have hpos : 0 < 2 * β * (m * c) ^ 2 * (8 * a₀ ^ 3 / 3) * E_mag ^ 2 := by positivity
  exact ⟨by ring, by linarith⟩

/-- Repaired upper bound on $\beta$ equivalent to Eq. (288) (fixes Eq. 298 factor of $1/2$). -/
def repairedBetaBound (αp m c a₀ : ℝ) : ℝ :=
  (1 / (2 * (m * c) ^ 2)) * (1 - 3 * αp / (16 * a₀ ^ 3))
theorem repairedBetaBound_def : repairedBetaBound = fun αp m c a₀ : ℝ ↦
    (1 / (2 * (m * c) ^ 2)) * (1 - 3 * αp / (16 * a₀ ^ 3)) := by
  funext αp m c a₀; rw [repairedBetaBound]
@[simp] theorem repairedBetaBound_apply (αp m c a₀ : ℝ) :
    repairedBetaBound αp m c a₀ = ((m * c) ^ 2)⁻¹ * 2⁻¹ * (1 - 3 * αp / (16 * a₀ ^ 3)) := by
  rw [repairedBetaBound, one_div, mul_inv_rev]

/-- Paper Eq. (298) upper bound on $\beta$ (missing the factor of $1/2$). -/
def paperBetaBound (αp m c a₀ : ℝ) : ℝ := (1 / ((m * c) ^ 2)) * (1 - 3 * αp / (16 * a₀ ^ 3))
theorem paperBetaBound_def : paperBetaBound = fun αp m c a₀ : ℝ ↦
    (1 / ((m * c) ^ 2)) * (1 - 3 * αp / (16 * a₀ ^ 3)) := by
  funext αp m c a₀; rw [paperBetaBound]
@[simp] theorem paperBetaBound_apply (αp m c a₀ : ℝ) :
    paperBetaBound αp m c a₀ = ((m * c) ^ 2)⁻¹ * (1 - 3 * αp / (16 * a₀ ^ 3)) := by
  rw [paperBetaBound, one_div]

/-- Exact equivalence between Eq. (288) and `β < repairedBetaBound αp m c a₀`. -/
theorem polarizability_bound_iff_beta_lt_repaired {αp β m c a₀ : ℝ} (ha₀ : 0 < a₀)
    (hmc : m * c ≠ 0) : αp < (1 - 2 * β * (m * c) ^ 2) * (16 * a₀ ^ 3 / 3) ↔
      β < repairedBetaBound αp m c a₀ := by
  have hden : 0 < 2 * (m * c) ^ 2 * (16 * a₀ ^ 3 / 3) := by positivity
  rw [repairedBetaBound_apply, show ((m * c) ^ 2)⁻¹ * 2⁻¹ * (1 - 3 * αp / (16 * a₀ ^ 3)) =
    (16 * a₀ ^ 3 / 3 - αp) / (2 * (m * c) ^ 2 * (16 * a₀ ^ 3 / 3)) by field_simp [ha₀.ne', hmc],
    lt_div_iff₀ hden]
  constructor <;> intro h <;> linarith

/-- Erratum (Eq. 298): `paperBetaBound` is exactly twice `repairedBetaBound`. -/
theorem paperBetaBound_eq_two_mul_repaired (αp m c a₀ : ℝ) :
    paperBetaBound αp m c a₀ = 2 * repairedBetaBound αp m c a₀ := by
  rw [paperBetaBound_apply, repairedBetaBound_apply]; ring

/-- Formal disproof of Eq. (298): for any `0 < a₀`, `m * c ≠ 0`, and `αp < 16 * a₀ ^ 3 / 3`,
the midpoint `β` satisfies `0 < β` and Eq. (298), yet violates Eq. (288). -/
theorem paperBetaBound_erratum_disproof {αp m c a₀ : ℝ} (ha₀ : 0 < a₀) (hmc : m * c ≠ 0)
    (hα : αp < 16 * a₀ ^ 3 / 3) :
    let β : ℝ := (repairedBetaBound αp m c a₀ + paperBetaBound αp m c a₀) / 2
    0 < β ∧ β < paperBetaBound αp m c a₀ ∧
      ¬(αp < (1 - 2 * β * (m * c) ^ 2) * (16 * a₀ ^ 3 / 3)) := by
  intro β
  have hpos : 0 < repairedBetaBound αp m c a₀ := by
    rw [← polarizability_bound_iff_beta_lt_repaired ha₀ hmc]; simpa using hα
  have h2 := paperBetaBound_eq_two_mul_repaired αp m c a₀
  have hβ_gt : repairedBetaBound αp m c a₀ < β := by dsimp [β]; linarith
  refine ⟨hpos.trans hβ_gt, by dsimp [β]; linarith, ?_⟩
  rw [polarizability_bound_iff_beta_lt_repaired ha₀ hmc]; exact not_lt_of_ge hβ_gt.le

/-- Exact numerical verification for Eq. (300)-(303) (`αp = 0.667e-30`, `m = 9.1e-31`,
`a₀ = 5.3e-11`, `c = 3e8`): `repairedBetaBound ∈ (10^42, 1.08e42)` and
`paperBetaBound ∈ (2.14e42, 2.15e42)`, with `β = 1.5e42` witnessing the Eq. (298) erratum. -/
theorem betaBound_numerical_bounds :
    ((10 : ℝ) ^ 42 < repairedBetaBound 0.667e-30 9.1e-31 3e8 5.3e-11 ∧
      repairedBetaBound 0.667e-30 9.1e-31 3e8 5.3e-11 < 1.08e42) ∧
    (2.14e42 < paperBetaBound 0.667e-30 9.1e-31 3e8 5.3e-11 ∧
      paperBetaBound 0.667e-30 9.1e-31 3e8 5.3e-11 < 2.15e42) ∧
    (1.5e42 < paperBetaBound 0.667e-30 9.1e-31 3e8 5.3e-11 ∧ ¬((0.667e-30 : ℝ) <
      (1 - 2 * 1.5e42 * (9.1e-31 * 3e8) ^ 2) * (16 * (5.3e-11) ^ 3 / 3))) := by
  simp only [repairedBetaBound_apply, paperBetaBound_apply]
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

end Papers.arxiv_2505_12985
