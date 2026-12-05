module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Hunter, Eirik Endeve, M. Paul Laiu,
   Yulong Xing, "Realizability-Preserving Discontinuous Galerkin Method for Spectral Two-Moment
   Radiation Transport in Special Relativity", arXiv:2501.06388,
   https://arxiv.org/abs/2501.06388. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_06388.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Convergence Analysis for Conserved-to-Primitive Moment Conversion

This module formalizes Appendix B and Remark 3 of Hunter, Endeve, Laiu, and Xing
(`arXiv:2501.06388`), proving under standard Lean axioms that the modified Richardson
fixed-point iteration for conserved-to-primitive moment conversion with the algebraic Minerbo
closure preserves realizability, is a strict contraction on the realizable Lagrangian cone in
the Euclidean 2-norm whenever $\|v\|_2 < 0.221075$ and $0 < \lambda \le (1 + \|v\|_2)^{-1}$,
and converges to the unique realizable Lagrangian solution of the nonlinear moment inversion
system.
-/

namespace Papers.arxiv_2501_06388

open scoped RealInnerProductSpace NNReal

public section
noncomputable section

private lemma isRealizable_iff_expanded {M : MomentPair} :
    IsRealizable M ↔
      0 < M.1 ∧ 0 ≤ minkowskiNormSq M.2 ∧ Real.sqrt (minkowskiNormSq M.2) ≤ M.1 := by
  rw [isRealizable_def]

/-! ### Section 1: Lagrangian Lift, Metric Form, and Component Bounds -/
/-- Lift a spatial three-vector $\mathscr{H}_{\mathrm{sp}}$ to its unique Lagrangian four-vector
$(\langle v, \mathscr{H}_{\mathrm{sp}}\rangle, \mathscr{H}_{\mathrm{sp}})$ orthogonal to
$u^\mu$. -/
def liftLag (v Hsp : Vec3) : Vec4 := mkVec4 ⟪v, Hsp⟫ Hsp
lemma liftLag_def : liftLag = fun v Hsp => mkVec4 ⟪v, Hsp⟫ Hsp := by rfl
@[simp] lemma liftLag_zero (v Hsp : Vec3) : liftLag v Hsp 0 = ⟪v, Hsp⟫ := by simp [liftLag]
@[simp] lemma liftLag_succ (v Hsp : Vec3) (i : Fin 3) : liftLag v Hsp i.succ = Hsp i := by
  simp [liftLag]
@[simp] lemma spatialPart_liftLag (v Hsp : Vec3) : spatialPart (liftLag v Hsp) = Hsp :=
  spatialPart_mkVec4 ⟪v, Hsp⟫ Hsp
lemma isLagrangianMoment_liftLag {v : Vec3} (hv : ‖v‖ < 1) (J : ℝ) (Hsp : Vec3) :
    IsLagrangianMoment v (J, liftLag v Hsp) := by rw [isLagrangianMoment_iff hv]; simp
lemma eq_liftLag_of_isLagrangianMoment {v : Vec3} (hv : ‖v‖ < 1) {M : MomentPair}
    (hL : IsLagrangianMoment v M) : M.2 = liftLag v (spatialPart M.2) := by
  have h0 : M.2 0 = ⟪v, spatialPart M.2⟫ := (isLagrangianMoment_iff hv).mp hL
  ext μ; exact Fin.cases (by simpa using h0) (fun i => by simp) μ

/-- Induced spatial bilinear form $\langle x, y\rangle - \langle v, x\rangle\langle v, y\rangle$
for Lagrangian four-vectors orthogonal to $u^\mu$. -/
def lagInner (v x y : Vec3) : ℝ := ⟪x, y⟫ - ⟪v, x⟫ * ⟪v, y⟫
lemma lagInner_def : lagInner = fun v x y => ⟪x, y⟫ - ⟪v, x⟫ * ⟪v, y⟫ := by rfl

/-- Squared Minkowski norm $\mathscr{H}_\mu \mathscr{H}^\mu = \|\mathscr{H}_{\mathrm{sp}}\|_2^2 -
\langle v, \mathscr{H}_{\mathrm{sp}}\rangle^2$ of the Lagrangian lift. -/
def lagNormSq (v Hsp : Vec3) : ℝ := ‖Hsp‖ ^ 2 - ⟪v, Hsp⟫ ^ 2
lemma lagNormSq_def : lagNormSq = fun v Hsp => ‖Hsp‖ ^ 2 - ⟪v, Hsp⟫ ^ 2 := by rfl
@[simp] lemma lagNormSq_zero (v : Vec3) : lagNormSq v 0 = 0 := by simp [lagNormSq]
lemma lagInner_self (v x : Vec3) : lagInner v x x = lagNormSq v x := by
  rw [lagInner, lagNormSq, real_inner_self_eq_norm_sq]; ring
lemma minkowskiNormSq_liftLag (v Hsp : Vec3) :
    minkowskiNormSq (liftLag v Hsp) = lagNormSq v Hsp := by
  rw [minkowskiNormSq_eq, liftLag_zero, spatialPart_liftLag, lagNormSq]; ring
lemma minkowskiNormSq_eq_lagNormSq {v : Vec3} (hv : ‖v‖ < 1) {M : MomentPair}
    (hL : IsLagrangianMoment v M) : minkowskiNormSq M.2 = lagNormSq v (spatialPart M.2) := by
  conv_lhs => rw [eq_liftLag_of_isLagrangianMoment hv hL]
  exact minkowskiNormSq_liftLag v (spatialPart M.2)
lemma lagNormSq_nonneg {v : Vec3} (hv : ‖v‖ < 1) (Hsp : Vec3) : 0 ≤ lagNormSq v Hsp := by
  rw [← minkowskiNormSq_liftLag]
  exact minkowskiNormSq_nonneg_of_isLagrangianMoment hv (isLagrangianMoment_liftLag hv 0 Hsp)
lemma lagNormSq_le_norm_sq (v Hsp : Vec3) : lagNormSq v Hsp ≤ ‖Hsp‖ ^ 2 := by
  rw [lagNormSq]; linarith [sq_nonneg ⟪v, Hsp⟫]
lemma lagNormSq_smul (v : Vec3) (c : ℝ) (Hsp : Vec3) :
    lagNormSq v (c • Hsp) = c ^ 2 * lagNormSq v Hsp := by
  rw [lagNormSq, lagNormSq, norm_smul, Real.norm_eq_abs, inner_smul_right, mul_pow, sq_abs]; ring
/-- Spatial norm bound $\mathscr{H}_i \mathscr{H}^i \le W^2 \mathscr{H}^2$ (Appendix B). -/
theorem spatial_norm_sq_le_of_lagrangian {v : Vec3} (hv : ‖v‖ < 1) (Hsp : Vec3) :
    ‖Hsp‖ ^ 2 ≤ lorentzW v ^ 2 * lagNormSq v Hsp := by
  have hsq : ⟪v, Hsp⟫ ^ 2 ≤ ‖v‖ ^ 2 * ‖Hsp‖ ^ 2 := by
    simpa [sq, mul_mul_mul_comm] using
      mul_self_le_mul_self (abs_nonneg _) (abs_real_inner_le_norm v Hsp)
  have hlow : (1 - ‖v‖ ^ 2) * ‖Hsp‖ ^ 2 ≤ lagNormSq v Hsp := by rw [lagNormSq]; nlinarith
  have hc : lorentzW v ^ 2 * ((1 - ‖v‖ ^ 2) * ‖Hsp‖ ^ 2) = ‖Hsp‖ ^ 2 := by
    rw [← mul_assoc, lorentzW_sq_mul_one_sub hv, one_mul]
  linarith [mul_le_mul_of_nonneg_left hlow (sq_nonneg (lorentzW v))]
/-- Temporal component bound $(\mathscr{H}^0)^2 \le W^2 \mathscr{H}^2 \|v\|_2^2$ (Appendix B). -/
theorem time_comp_sq_le_of_lagrangian {v : Vec3} (hv : ‖v‖ < 1) (Hsp : Vec3) :
    ⟪v, Hsp⟫ ^ 2 ≤ lorentzW v ^ 2 * lagNormSq v Hsp * ‖v‖ ^ 2 := by
  have hsq : ⟪v, Hsp⟫ ^ 2 ≤ ‖v‖ ^ 2 * ‖Hsp‖ ^ 2 := by
    simpa [sq, mul_mul_mul_comm] using
      mul_self_le_mul_self (abs_nonneg _) (abs_real_inner_le_norm v Hsp)
  nlinarith [spatial_norm_sq_le_of_lagrangian hv Hsp, sq_nonneg ‖v‖]
/-- Spatial norm bound for a Lagrangian `MomentPair` (Appendix B). -/
theorem spatial_norm_sq_le_of_isLagrangianMoment {v : Vec3} (hv : ‖v‖ < 1) {M : MomentPair}
    (hL : IsLagrangianMoment v M) :
    ‖spatialPart M.2‖ ^ 2 ≤ lorentzW v ^ 2 * minkowskiNormSq M.2 := by
  rw [minkowskiNormSq_eq_lagNormSq hv hL]; exact spatial_norm_sq_le_of_lagrangian hv _
/-- Temporal component bound for a Lagrangian `MomentPair` (Appendix B). -/
theorem time_comp_sq_le_of_isLagrangianMoment {v : Vec3} (hv : ‖v‖ < 1) {M : MomentPair}
    (hL : IsLagrangianMoment v M) :
    M.2 0 ^ 2 ≤ lorentzW v ^ 2 * minkowskiNormSq M.2 * ‖v‖ ^ 2 := by
  rw [(isLagrangianMoment_iff hv).mp hL, minkowskiNormSq_eq_lagNormSq hv hL]
  exact time_comp_sq_le_of_lagrangian hv _
lemma lagNormSq_pos_of_ne_zero {v : Vec3} (hv : ‖v‖ < 1) {Hsp : Vec3} (hH : Hsp ≠ 0) :
    0 < lagNormSq v Hsp := by
  nlinarith [spatial_norm_sq_le_of_lagrangian hv Hsp,
    sq_pos_of_pos (norm_pos_iff.mpr hH), sq_pos_of_pos (lorentzW_pos hv)]
lemma lagNormSq_eq_zero_iff {v : Vec3} (hv : ‖v‖ < 1) {Hsp : Vec3} :
    lagNormSq v Hsp = 0 ↔ Hsp = 0 :=
  ⟨fun h => by by_contra hne; linarith [lagNormSq_pos_of_ne_zero hv hne], fun h => by simp [h]⟩
lemma lagInner_sq_le {v : Vec3} (hv : ‖v‖ < 1) (x y : Vec3) :
    lagInner v x y ^ 2 ≤ lagNormSq v x * lagNormSq v y := by
  have hexp : ∀ t : ℝ, lagNormSq v (t • x + y) =
      t ^ 2 * lagNormSq v x + 2 * t * lagInner v x y + lagNormSq v y := fun t => by
    simp only [lagNormSq, lagInner]; rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs,
      inner_smul_left, inner_add_right, inner_smul_right]
    simp only [conj_trivial, mul_pow, sq_abs]; ring
  by_cases hx : lagNormSq v x = 0
  · simp [(lagNormSq_eq_zero_iff hv).mp hx, lagInner, lagNormSq]
  · have hmin := lagNormSq_nonneg hv ((-lagInner v x y / lagNormSq v x) • x + y)
    rw [hexp] at hmin; have hmul := mul_nonneg (lagNormSq_nonneg hv x) hmin
    have hcalc : lagNormSq v x * ((-lagInner v x y / lagNormSq v x) ^ 2 * lagNormSq v x +
        2 * (-lagInner v x y / lagNormSq v x) * lagInner v x y + lagNormSq v y) =
        lagNormSq v x * lagNormSq v y - lagInner v x y ^ 2 := by field_simp [hx]; ring
    linarith
lemma sqrt_lagNormSq_add_le {v : Vec3} (hv : ‖v‖ < 1) (x y : Vec3) :
    Real.sqrt (lagNormSq v (x + y)) ≤ Real.sqrt (lagNormSq v x) + Real.sqrt (lagNormSq v y) := by
  have hx := lagNormSq_nonneg hv x; have hy := lagNormSq_nonneg hv y
  have hcs : lagInner v x y ≤ Real.sqrt (lagNormSq v x) * Real.sqrt (lagNormSq v y) := by
    have h2 : (Real.sqrt (lagNormSq v x) * Real.sqrt (lagNormSq v y)) ^ 2 =
        lagNormSq v x * lagNormSq v y := by rw [mul_pow, Real.sq_sqrt hx, Real.sq_sqrt hy]
    nlinarith [lagInner_sq_le hv x y,
      mul_nonneg (Real.sqrt_nonneg (lagNormSq v x)) (Real.sqrt_nonneg (lagNormSq v y))]
  have hexp : lagNormSq v (x + y) = lagNormSq v x + 2 * lagInner v x y + lagNormSq v y := by
    simp only [lagNormSq, lagInner]; rw [norm_add_sq_real, inner_add_right]; ring
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  exact Real.sqrt_le_sqrt (by rw [add_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]; linarith)
lemma sqrt_lagNormSq_smul (v : Vec3) {c : ℝ} (hc : 0 ≤ c) (x : Vec3) :
    Real.sqrt (lagNormSq v (c • x)) = c * Real.sqrt (lagNormSq v x) := by
  rw [lagNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-! ### Section 2: Vectorized Pressure Contraction and Its Fréchet Derivatives -/
/-- Spatial contraction $v^j \mathcal{K}_{ij}(\mathbf{M})$ for a Lagrangian moment pair
$(\mathscr{J}, \mathscr{H}^\mu)$ under the algebraic Minerbo closure. -/
def vContractK (v : Vec3) (J : ℝ) (Hsp : Vec3) : Vec3 :=
  WithLp.toLp 2 fun i : Fin 3 =>
    ∑ j : Fin 3, v j * algebraicPressureTensor v (J, liftLag v Hsp) i.succ j.succ
lemma vContractK_def : vContractK = fun v J Hsp => WithLp.toLp 2 fun i : Fin 3 =>
    ∑ j : Fin 3, v j * algebraicPressureTensor v (J, liftLag v Hsp) i.succ j.succ := by rfl
@[simp] lemma vContractK_apply (v : Vec3) (J : ℝ) (Hsp : Vec3) (i : Fin 3) :
    vContractK v J Hsp i =
      ∑ j : Fin 3, v j * algebraicPressureTensor v (J, liftLag v Hsp) i.succ j.succ := by rfl
/-- Closed-form expression for $v^j \mathcal{K}_{ij}(\mathscr{J}, \mathscr{H}_{\mathrm{sp}})$
using $v^j h_{ij} = W^2 v_i$ and
$v^j \mathscr{H}_i \mathscr{H}_j = \langle v, \mathscr{H}_{\mathrm{sp}}\rangle \mathscr{H}_i$. -/
theorem vContractK_eq {v : Vec3} (hv : ‖v‖ < 1) (J : ℝ) (Hsp : Vec3) :
    let h := Real.sqrt (lagNormSq v Hsp) / J
    vContractK v J Hsp =
      ((1 - eddingtonFactor h) / 2 * J * lorentzW v ^ 2) • v +
        ((1 : ℝ) / 5 * (3 - h + 3 * h ^ 2) * (⟪v, Hsp⟫ / J)) • Hsp := by
  dsimp only
  have hvn : ∑ j : Fin 3, v j * v j = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]; simp [sq]
  have hvH : ∑ j : Fin 3, v j * Hsp j = ⟪v, Hsp⟫ := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ => by simp [RCLike.inner_apply]; ring
  have hWsq : 1 + lorentzW v ^ 2 * ‖v‖ ^ 2 = lorentzW v ^ 2 := by linarith [lorentzW_sq_sub_one hv]
  ext i
  rw [vContractK_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  set h := Real.sqrt (lagNormSq v Hsp) / J
  have hproj : ∑ j : Fin 3, v j * lagrangianProjContra v i.succ j.succ = lorentzW v ^ 2 * v i := by
    have hterm : ∀ j : Fin 3, v j * lagrangianProjContra v i.succ j.succ =
        (if i = j then v j else 0) + (lorentzW v ^ 2 * v i) * (v j * v j) := fun j => by
      simp only [lagrangianProjContra_apply, Fin.succ_inj, minkowskiSign_succ, uFourVec_succ]
      split_ifs <;> ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      ← Finset.mul_sum, hvn]
    linear_combination v i * hWsq
  have hsum : ∑ j : Fin 3, v j * algebraicPressureTensor v (J, liftLag v Hsp) i.succ j.succ =
      ((1 - eddingtonFactor h) / 2 * J) *
        (∑ j : Fin 3, v j * lagrangianProjContra v i.succ j.succ) +
      ((1 : ℝ) / 5 * (3 - h + 3 * h ^ 2) * (Hsp i / J)) * (∑ j : Fin 3, v j * Hsp j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [algebraicPressureTensor_apply, minkowskiNormSq_liftLag]; simp only [liftLag_succ]; ring
  rw [hsum, hproj, hvH]; ring

/-- Derivative $\mathsf{k}'(\mathsf{h}) = \frac{2}{5}\mathsf{h}(2 - \mathsf{h} + 4\mathsf{h}^2)$
of the algebraic Minerbo Eddington factor. -/
def eddingtonDeriv (h : ℝ) : ℝ := (2 : ℝ) / 5 * h * (2 - h + 4 * h ^ 2)
lemma eddingtonDeriv_def :
    eddingtonDeriv = fun h => (2 : ℝ) / 5 * h * (2 - h + 4 * h ^ 2) := by rfl
private lemma eddingtonFactor_eval (h : ℝ) :
    eddingtonFactor h = (1 : ℝ) / 3 + (2 : ℝ) / 15 * (3 * h ^ 2 - h ^ 3 + 3 * h ^ 4) :=
  congrFun eddingtonFactor_def h
/-- Auxiliary polynomial $\psi_0(\mathsf{h}) = 1 - \mathsf{k}(\mathsf{h}) +
\mathsf{k}'(\mathsf{h})\mathsf{h}$ from Appendix B, Lemma 1. -/
def appendixPsi0 (h : ℝ) : ℝ := 1 - eddingtonFactor h + eddingtonDeriv h * h
lemma appendixPsi0_def :
    appendixPsi0 = fun h => 1 - eddingtonFactor h + eddingtonDeriv h * h := by rfl
/-- Auxiliary polynomial $\psi_1(\mathsf{h}) = 3\mathsf{k}(\mathsf{h}) - 1 -
3\mathsf{k}'(\mathsf{h})\mathsf{h}$ from Appendix B, Lemma 1. -/
def appendixPsi1 (h : ℝ) : ℝ := 3 * eddingtonFactor h - 1 - 3 * eddingtonDeriv h * h
lemma appendixPsi1_def :
    appendixPsi1 = fun h => 3 * eddingtonFactor h - 1 - 3 * eddingtonDeriv h * h := by rfl
/-- Singularity-free polynomial $\psi_2(\mathsf{h}) = (3\mathsf{k}(\mathsf{h}) - 1)/\mathsf{h} =
\frac{2}{5}\mathsf{h}(3 - \mathsf{h} + 3\mathsf{h}^2)$ from Appendix B, Lemma 2. -/
def appendixPsi2 (h : ℝ) : ℝ := (2 : ℝ) / 5 * h * (3 - h + 3 * h ^ 2)
lemma appendixPsi2_def : appendixPsi2 = fun h => (2 : ℝ) / 5 * h * (3 - h + 3 * h ^ 2) := by rfl
/-- Partial derivative $v^j \partial \mathcal{K}_{ij} / \partial \mathscr{J}$ in singularity-free
form, continuous at $\mathscr{H}_{\mathrm{sp}} = 0$. -/
def vContractKDerivJ (v : Vec3) (J : ℝ) (Hsp : Vec3) : Vec3 :=
  let h := Real.sqrt (lagNormSq v Hsp) / J
  ((1 : ℝ) / 2 * appendixPsi0 h * lorentzW v ^ 2) • v -
    ((1 : ℝ) / 5 * (3 - 2 * h + 9 * h ^ 2) * (⟪v, Hsp⟫ / J ^ 2)) • Hsp
lemma vContractKDerivJ_def : vContractKDerivJ = fun v J Hsp =>
    let h := Real.sqrt (lagNormSq v Hsp) / J
    ((1 : ℝ) / 2 * appendixPsi0 h * lorentzW v ^ 2) • v -
      ((1 : ℝ) / 5 * (3 - 2 * h + 9 * h ^ 2) * (⟪v, Hsp⟫ / J ^ 2)) • Hsp := by rfl
lemma vContractKDerivJ_zero_right (v : Vec3) (J : ℝ) :
    vContractKDerivJ v J 0 = ((1 : ℝ) / 3 * lorentzW v ^ 2) • v := by
  simp only [vContractKDerivJ, lagNormSq_zero, Real.sqrt_zero, zero_div, appendixPsi0,
    eddingtonFactor_eval, eddingtonDeriv, inner_zero_right, smul_zero, sub_zero]; congr 1; ring
lemma vContractKDerivJ_eq_psi {v : Vec3} (hv : ‖v‖ < 1) {J : ℝ} (hJ : J ≠ 0) {Hsp : Vec3}
    (hH : Hsp ≠ 0) :
    let H := Real.sqrt (lagNormSq v Hsp); let h := H / J; let hhat := H⁻¹ • Hsp
    vContractKDerivJ v J Hsp = ((1 : ℝ) / 2) •
      ((lorentzW v ^ 2 * appendixPsi0 h) • v + (⟪v, hhat⟫ * appendixPsi1 h) • hhat) := by
  dsimp only
  have hHne : Real.sqrt (lagNormSq v Hsp) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (lagNormSq_pos_of_ne_zero hv hH))
  set h := Real.sqrt (lagNormSq v Hsp) / J
  have hpsi1 : appendixPsi1 h = -((2 : ℝ) / 5) * h ^ 2 * (3 - 2 * h + 9 * h ^ 2) := by
    simp only [appendixPsi1, eddingtonFactor_eval, eddingtonDeriv]; ring
  rw [vContractKDerivJ, smul_add, smul_smul, smul_smul, smul_smul, inner_smul_right, hpsi1,
    sub_eq_add_neg, ← neg_smul]
  congr 1 <;> congr 1
  · ring
  · dsimp only [h]; field_simp [hJ, hHne]
/-- Continuous linear functional $y \mapsto \langle \mathscr{H}_{\mathrm{sp}}, y\rangle -
\langle v, \mathscr{H}_{\mathrm{sp}}\rangle \langle v, y\rangle$. -/
def lagInnerCLM (v Hsp : Vec3) : Vec3 →L[ℝ] ℝ := innerSL ℝ Hsp - ⟪v, Hsp⟫ • innerSL ℝ v
lemma lagInnerCLM_def : lagInnerCLM = fun v Hsp => innerSL ℝ Hsp - ⟪v, Hsp⟫ • innerSL ℝ v := by rfl
@[simp] lemma lagInnerCLM_apply (v Hsp y : Vec3) :
    lagInnerCLM v Hsp y = lagInner v Hsp y := by simp [lagInnerCLM, lagInner]
/-- Partial Fréchet derivative $y \mapsto v^j y^k \partial \mathcal{K}_{ij} / \partial
\mathscr{H}_k$ in singularity-free form, vanishing continuously at
$\mathscr{H}_{\mathrm{sp}} = 0$. -/
def vContractKDerivH (v : Vec3) (J : ℝ) (Hsp : Vec3) : Vec3 →L[ℝ] Vec3 :=
  let H := Real.sqrt (lagNormSq v Hsp); let h := H / J
  (-((1 : ℝ) / 5) * (2 - h + 4 * h ^ 2) * lorentzW v ^ 2 / J) •
      (lagInnerCLM v Hsp).smulRight v +
    (((1 : ℝ) / 5) * (3 - h + 3 * h ^ 2) * (⟪v, Hsp⟫ / J)) • ContinuousLinearMap.id ℝ Vec3 +
    (((1 : ℝ) / 5) * (3 - h + 3 * h ^ 2) / J) • (innerSL ℝ v).smulRight Hsp +
    (((1 : ℝ) / 5) * (-1 + 6 * h) * (⟪v, Hsp⟫ / (J ^ 2 * H))) •
      (lagInnerCLM v Hsp).smulRight Hsp
lemma vContractKDerivH_def : vContractKDerivH = fun v J Hsp =>
    let H := Real.sqrt (lagNormSq v Hsp); let h := H / J
    (-((1 : ℝ) / 5) * (2 - h + 4 * h ^ 2) * lorentzW v ^ 2 / J) •
        (lagInnerCLM v Hsp).smulRight v +
      (((1 : ℝ) / 5) * (3 - h + 3 * h ^ 2) * (⟪v, Hsp⟫ / J)) • ContinuousLinearMap.id ℝ Vec3 +
      (((1 : ℝ) / 5) * (3 - h + 3 * h ^ 2) / J) • (innerSL ℝ v).smulRight Hsp +
      (((1 : ℝ) / 5) * (-1 + 6 * h) * (⟪v, Hsp⟫ / (J ^ 2 * H))) •
        (lagInnerCLM v Hsp).smulRight Hsp := by rfl
lemma vContractKDerivH_apply (v : Vec3) (J : ℝ) (Hsp y : Vec3) :
    let H := Real.sqrt (lagNormSq v Hsp); let h := H / J
    vContractKDerivH v J Hsp y =
      (-((1 : ℝ) / 5) * (2 - h + 4 * h ^ 2) * lorentzW v ^ 2 * (lagInner v Hsp y / J)) • v +
        (((1 : ℝ) / 5) * (3 - h + 3 * h ^ 2) * (⟪v, Hsp⟫ / J)) • y +
        (((1 : ℝ) / 5) * (3 - h + 3 * h ^ 2) * (⟪v, y⟫ / J)) • Hsp +
        (((1 : ℝ) / 5) * (-1 + 6 * h) * (⟪v, Hsp⟫ / (J ^ 2 * H)) * lagInner v Hsp y) • Hsp := by
  ext i
  simp only [vContractKDerivH, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, lagInnerCLM_apply, innerSL_apply_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]; ring
lemma vContractKDerivH_zero_right (v : Vec3) (J : ℝ) : vContractKDerivH v J 0 = 0 := by
  ext y; simp [vContractKDerivH_apply, lagInner]
lemma vContractKDerivH_eq_psi {v : Vec3} (hv : ‖v‖ < 1) {J : ℝ} (hJ : J ≠ 0) {Hsp : Vec3}
    (hH : Hsp ≠ 0) (y : Vec3) :
    let H := Real.sqrt (lagNormSq v Hsp); let h := H / J; let hhat := H⁻¹ • Hsp
    let h0 := ⟪v, hhat⟫; let beta := ⟪v, y⟫; let ay := ⟪hhat, y⟫ - h0 * beta
    vContractKDerivH v J Hsp y =
      (((3 : ℝ) / 2 * eddingtonDeriv h - appendixPsi2 h) * h0 * ay +
        (1 : ℝ) / 2 * appendixPsi2 h * beta) • hhat +
        (-((1 : ℝ) / 2) * eddingtonDeriv h * lorentzW v ^ 2 * ay) • v +
        ((1 : ℝ) / 2 * appendixPsi2 h * h0) • y := by
  dsimp only
  have hHne : Real.sqrt (lagNormSq v Hsp) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (lagNormSq_pos_of_ne_zero hv hH))
  have hay : ⟪(Real.sqrt (lagNormSq v Hsp))⁻¹ • Hsp, y⟫ -
      ⟪v, (Real.sqrt (lagNormSq v Hsp))⁻¹ • Hsp⟫ * ⟪v, y⟫ =
      (Real.sqrt (lagNormSq v Hsp))⁻¹ * lagInner v Hsp y := by
    rw [inner_smul_left, inner_smul_right, lagInner]; simp only [conj_trivial]; ring
  ext i; rw [vContractKDerivH_apply, hay]
  simp only [eddingtonDeriv, appendixPsi2, PiLp.add_apply, PiLp.smul_apply, inner_smul_right,
    smul_eq_mul]; field_simp [hJ, hHne]; ring
private lemma hasFDerivAt_lagNormSq (v Hsp : Vec3) :
    HasFDerivAt (lagNormSq v) ((2 : ℝ) • lagInnerCLM v Hsp) Hsp := by
  have h1 : HasFDerivAt (fun x : Vec3 => ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ Hsp) Hsp := by
    convert (hasFDerivAt_id Hsp).inner ℝ (hasFDerivAt_id Hsp) using 1
    · ext x; exact (real_inner_self_eq_norm_sq x).symm
    · exact ContinuousLinearMap.ext fun y => by
        simp [fderivInnerCLM_apply, real_inner_comm, two_mul]
  have h2 : HasFDerivAt (fun x : Vec3 => ⟪v, x⟫ ^ 2) ((2 * ⟪v, Hsp⟫) • innerSL ℝ v) Hsp := by
    have hlin : HasFDerivAt (fun x : Vec3 => ⟪v, x⟫) (innerSL ℝ v) Hsp := (innerSL ℝ v).hasFDerivAt
    convert hlin.pow 2 using 1
    exact ContinuousLinearMap.ext fun y => by simp [smul_eq_mul]
  convert h1.sub h2 using 1
  · ext x; rfl
  · exact ContinuousLinearMap.ext fun y => by simp [lagInnerCLM]; ring
private lemma hasFDerivAt_vContractK_zero {v : Vec3} (hv : ‖v‖ < 1) {J : ℝ} (hJ : 0 < J) :
    HasFDerivAt (fun p : ℝ × Vec3 => vContractK v p.1 p.2)
      ((ContinuousLinearMap.fst ℝ ℝ Vec3).smulRight (vContractKDerivJ v J 0) +
        (vContractKDerivH v J 0).comp (ContinuousLinearMap.snd ℝ ℝ Vec3)) (J, 0) := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc; set W := lorentzW v
  set C : ℝ := (1 : ℝ) / 15 * 7 * (3 * J / 2) * W ^ 2 * ‖v‖ * (2 / J) ^ 2 +
    (1 : ℝ) / 5 * 7 * (2 / J)
  have hCnn : 0 ≤ C := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ × Vec3)
    (lt_min (half_pos hJ) (div_pos hc (by linarith : 0 < C + 1)))] with dp hdp
  rw [Metric.mem_ball, dist_zero_right] at hdp
  have hdJ : |dp.1| ≤ ‖dp‖ := by simpa [Real.norm_eq_abs] using norm_fst_le dp
  have hdH : ‖dp.2‖ ≤ ‖dp‖ := norm_snd_le dp
  have hdp_J : ‖dp‖ ≤ J / 2 := le_of_lt (lt_of_lt_of_le hdp (min_le_left _ _))
  have ⟨hJ1_lo, hJ1_hi, hJ1_pos⟩ : J / 2 ≤ J + dp.1 ∧ J + dp.1 ≤ 3 * J / 2 ∧ 0 < J + dp.1 :=
    ⟨by linarith [(abs_le.mp (le_trans hdJ hdp_J)).1],
     by linarith [(abs_le.mp (le_trans hdJ hdp_J)).2],
     by linarith [(abs_le.mp (le_trans hdJ hdp_J)).1]⟩
  have hJ1_inv : (J + dp.1)⁻¹ ≤ 2 / J := by
    rw [inv_le_comm₀ hJ1_pos (by positivity), show (2 / J)⁻¹ = J / 2 by field_simp]; exact hJ1_lo
  set h := Real.sqrt (lagNormSq v dp.2) / (J + dp.1)
  have hh0 : 0 ≤ h := div_nonneg (Real.sqrt_nonneg _) (le_of_lt hJ1_pos)
  have hh_le : h ≤ (2 / J) * ‖dp‖ := by
    have hH : Real.sqrt (lagNormSq v dp.2) ≤ ‖dp‖ := le_trans (by
      rw [← Real.sqrt_sq (norm_nonneg dp.2)]; exact Real.sqrt_le_sqrt (lagNormSq_le_norm_sq v dp.2))
      hdH
    rw [show h = Real.sqrt (lagNormSq v dp.2) * (J + dp.1)⁻¹ from div_eq_mul_inv _ _,
      mul_comm (2 / J)]
    exact mul_le_mul hH hJ1_inv (inv_nonneg.mpr (le_of_lt hJ1_pos)) (norm_nonneg _)
  have hh1 : h ≤ 1 := le_trans hh_le (le_trans (mul_le_mul_of_nonneg_left hdp_J (by positivity))
    (by rw [show (2 / J) * (J / 2) = 1 by field_simp]))
  simp only [Prod.fst_add, Prod.snd_add, zero_add]
  have hrem : vContractK v (J + dp.1) dp.2 - vContractK v J 0 -
      ((ContinuousLinearMap.fst ℝ ℝ Vec3).smulRight (vContractKDerivJ v J 0) +
        (vContractKDerivH v J 0).comp (ContinuousLinearMap.snd ℝ ℝ Vec3)) dp =
      (-((1 : ℝ) / 15) * (3 * h ^ 2 - h ^ 3 + 3 * h ^ 4) * (J + dp.1) * W ^ 2) • v +
        ((1 : ℝ) / 5 * (3 - h + 3 * h ^ 2) * (⟪v, dp.2⟫ / (J + dp.1))) • dp.2 := by
    rw [vContractK_eq hv (J + dp.1) dp.2, vContractK_eq hv J 0]
    simp only [lagNormSq_zero, Real.sqrt_zero, zero_div, inner_zero_right, smul_zero, add_zero,
      add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', vContractKDerivJ_zero_right,
      vContractKDerivH_zero_right, zero_apply, smul_smul]
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      eddingtonFactor_eval, W]; ring
  rw [hrem]
  have hp1 : |3 * h ^ 2 - h ^ 3 + 3 * h ^ 4| ≤ 7 * h ^ 2 := abs_le.mpr
    ⟨by linarith [mul_nonneg (sq_nonneg h) (by nlinarith : 0 ≤ 10 - h + 3 * h ^ 2)],
     by linarith [mul_nonneg (sq_nonneg h) (by nlinarith : 0 ≤ 4 + h - 3 * h ^ 2)]⟩
  have hp2 : |3 - h + 3 * h ^ 2| ≤ 7 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hterm1 : ‖(-((1 : ℝ) / 15) * (3 * h ^ 2 - h ^ 3 + 3 * h ^ 4) * (J + dp.1) * W ^ 2) • v‖ ≤
      ((1 : ℝ) / 15 * 7 * (3 * J / 2) * W ^ 2 * ‖v‖ * (2 / J) ^ 2) * ‖dp‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 15), abs_of_pos hJ1_pos, abs_of_nonneg (sq_nonneg W)]
    have hh2 : h ^ 2 ≤ (2 / J) ^ 2 * ‖dp‖ ^ 2 := by
      simpa [sq, mul_mul_mul_comm] using mul_self_le_mul_self hh0 hh_le
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left
      (le_trans hp1 (mul_le_mul_of_nonneg_left hh2 (by norm_num))) (by norm_num : (0 : ℝ) ≤ 1 / 15))
      hJ1_hi (le_of_lt hJ1_pos) (by positivity)) (mul_nonneg (sq_nonneg W) (norm_nonneg v))]
  have hterm2 : ‖((1 : ℝ) / 5 * (3 - h + 3 * h ^ 2) * (⟪v, dp.2⟫ / (J + dp.1))) • dp.2‖ ≤
      ((1 : ℝ) / 5 * 7 * (2 / J)) * ‖dp‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5), abs_div, abs_of_pos hJ1_pos]
    have hinner : |⟪v, dp.2⟫| ≤ ‖dp‖ := le_trans (abs_real_inner_le_norm v dp.2)
      (by simpa using mul_le_mul (le_of_lt hv) hdH (norm_nonneg _) zero_le_one)
    have hdiv : |⟪v, dp.2⟫| / (J + dp.1) ≤ (2 / J) * ‖dp‖ := by
      rw [div_eq_mul_inv _ (J + dp.1), mul_comm (2 / J)]
      exact mul_le_mul hinner hJ1_inv (inv_nonneg.mpr (le_of_lt hJ1_pos)) (norm_nonneg _)
    linarith only [mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hp2
      (by norm_num : (0 : ℝ) ≤ 1 / 5)) hdiv (div_nonneg (abs_nonneg _) (le_of_lt hJ1_pos))
      (by positivity)) hdH (norm_nonneg _) (by positivity)]
  have hCbound : C * ‖dp‖ ≤ c := le_trans (mul_le_mul_of_nonneg_left
    (le_of_lt (lt_of_lt_of_le hdp (min_le_right _ _))) hCnn)
    (by rw [mul_div_assoc', div_le_iff₀ (by linarith : 0 < C + 1)]; nlinarith)
  calc _ ≤ C * ‖dp‖ ^ 2 := by
        simpa only [C, add_mul] using le_trans (norm_add_le _ _) (add_le_add hterm1 hterm2)
    _ = (C * ‖dp‖) * ‖dp‖ := by ring
    _ ≤ c * ‖dp‖ := mul_le_mul_of_nonneg_right hCbound (norm_nonneg dp)

/-- Full Fréchet derivative of `(J, Hsp) ↦ vContractK v J Hsp` on `{p : ℝ × Vec3 | 0 < p.1}`,
holding at both `Hsp ≠ 0` and `Hsp = 0`. -/
theorem hasFDerivAt_vContractK {v : Vec3} (hv : ‖v‖ < 1) {J : ℝ} (hJ : 0 < J) (Hsp : Vec3) :
    HasFDerivAt (fun p : ℝ × Vec3 => vContractK v p.1 p.2)
      ((ContinuousLinearMap.fst ℝ ℝ Vec3).smulRight (vContractKDerivJ v J Hsp) +
        (vContractKDerivH v J Hsp).comp (ContinuousLinearMap.snd ℝ ℝ Vec3)) (J, Hsp) := by
  by_cases hH : Hsp = 0
  · subst hH; exact hasFDerivAt_vContractK_zero hv hJ
  have hJne : J ≠ 0 := ne_of_gt hJ
  have hRpos : 0 < lagNormSq v Hsp := lagNormSq_pos_of_ne_zero hv hH
  have hHne : Real.sqrt (lagNormSq v Hsp) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hRpos)
  set H := Real.sqrt (lagNormSq v Hsp)
  have hfst := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := Vec3) (p := (J, Hsp))
  have hsnd := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := Vec3) (p := (J, Hsp))
  have hfst_inv := (hasDerivAt_inv hJne).comp_hasFDerivAt (J, Hsp) hfst
  have hh := ((Real.hasDerivAt_sqrt (ne_of_gt hRpos)).comp_hasFDerivAt (J, Hsp)
    ((hasFDerivAt_lagNormSq v Hsp).comp (J, Hsp) hsnd)).mul hfst_inv
  have hk_deriv : HasDerivAt eddingtonFactor (eddingtonDeriv (H / J)) (H / J) := by
    have hpoly := (((hasDerivAt_pow 2 (H / J)).const_mul 3).sub (hasDerivAt_pow 3 (H / J))).add
      ((hasDerivAt_pow 4 (H / J)).const_mul 3)
    convert (hasDerivAt_const (H / J) ((1 : ℝ) / 3)).add (hpoly.const_mul ((2 : ℝ) / 15)) using 1
    · ext t; exact eddingtonFactor_eval t
    · simp only [eddingtonDeriv]; norm_num; ring
  have hk := hk_deriv.comp_hasFDerivAt (J, Hsp) (by simpa [div_eq_mul_inv] using hh)
  have ht1 := (((((hasFDerivAt_const (1 : ℝ) (J, Hsp)).sub hk).const_smul ((1 : ℝ) / 2)).mul
    hfst).mul_const (lorentzW v ^ 2)).smul_const v
  let gfun : ℝ → ℝ := fun t => (1 : ℝ) / 5 * (3 - t + 3 * t ^ 2)
  have hg_deriv : HasDerivAt gfun ((1 : ℝ) / 5 * (-1 + 6 * (H / J))) (H / J) :=
    ((((hasDerivAt_const (H / J) (3 : ℝ)).sub (hasDerivAt_id (H / J))).add
      ((hasDerivAt_pow 2 (H / J)).const_mul 3)).const_mul ((1 : ℝ) / 5)).congr_deriv
        (by norm_num; ring)
  have hg := hg_deriv.comp_hasFDerivAt (J, Hsp) (by simpa [div_eq_mul_inv] using hh)
  have ht2 := (hg.mul (((innerSL ℝ v).hasFDerivAt.comp (J, Hsp) hsnd).mul hfst_inv)).smul hsnd
  refine ((ht1.add ht2).congr_fderiv (ContinuousLinearMap.ext fun dp => ?_)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun p => ?_)
  · ext i
    simp only [add_apply, sub_apply, neg_apply, smul_apply, zero_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', lagInnerCLM_apply,
      innerSL_apply_apply, vContractKDerivJ, vContractKDerivH_apply, appendixPsi0, eddingtonDeriv,
      gfun, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, Pi.sub_apply, Pi.mul_apply,
      Pi.smul_apply, smul_eq_mul, Function.comp_apply, div_eq_mul_inv, H]
    field_simp [hJne, hHne]; ring
  · ext i
    have h := congrFun (congrArg WithLp.ofLp (vContractK_eq hv p.1 p.2)) i
    simpa [gfun, div_eq_mul_inv, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, mul_comm,
      mul_left_comm, mul_assoc] using h

/-! ### Section 3: Appendix B Lemma 1 -/
/-- Bounds $\frac{2}{3} \le \psi_0(\mathsf{h}) \le 2$ for $\mathsf{h} \in [0, 1]$. -/
lemma appendixPsi0_bounds {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    (2 : ℝ) / 3 ≤ appendixPsi0 h ∧ appendixPsi0 h ≤ 2 := by
  have hexp : appendixPsi0 h = (2 : ℝ) / 3 + (2 : ℝ) / 15 * h ^ 2 * (3 - 2 * h + 9 * h ^ 2) := by
    simp only [appendixPsi0, eddingtonFactor_eval, eddingtonDeriv]; ring
  have hup : 2 - appendixPsi0 h =
      (2 : ℝ) / 15 * (1 - h) * (10 + 10 * h + 7 * h ^ 2 + 9 * h ^ 3) := by
    simp only [appendixPsi0, eddingtonFactor_eval, eddingtonDeriv]; ring
  have hprod : 0 ≤ (1 - h) * (10 + 10 * h + 7 * h ^ 2 + 9 * h ^ 3) :=
    mul_nonneg (by linarith) (by positivity)
  exact ⟨by rw [hexp]; nlinarith [sq_nonneg h, show 0 ≤ 3 - 2 * h + 9 * h ^ 2 by nlinarith],
    by linarith⟩

/-- Bounds $-4 \le \psi_1(\mathsf{h}) \le 0$ for $\mathsf{h} \in [0, 1]$. -/
lemma appendixPsi1_bounds {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    -4 ≤ appendixPsi1 h ∧ appendixPsi1 h ≤ 0 := by
  have hrel : appendixPsi1 h = 2 - 3 * appendixPsi0 h := by
    simp only [appendixPsi0, appendixPsi1]; ring
  have ⟨hlo, hhi⟩ := appendixPsi0_bounds h0 h1; exact ⟨by linarith, by linarith⟩

/-- Key sign inequality $\psi_1(\mathsf{h})^2 + 2\psi_0(\mathsf{h})\psi_1(\mathsf{h}) \le 0$
for $\mathsf{h} \in [0, 1]$. -/
lemma appendixPsi1_sq_add_two_mul_nonpos {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    appendixPsi1 h ^ 2 + 2 * appendixPsi0 h * appendixPsi1 h ≤ 0 := by
  rw [show appendixPsi1 h ^ 2 + 2 * appendixPsi0 h * appendixPsi1 h =
    appendixPsi1 h * (2 - appendixPsi0 h) by simp only [appendixPsi0, appendixPsi1]; ring]
  exact mul_nonpos_of_nonpos_of_nonneg (appendixPsi1_bounds h0 h1).2
    (by linarith [(appendixPsi0_bounds h0 h1).2])

/-- Appendix B, Lemma 1: for any realizable Lagrangian moment pair,
$\|v^j \partial \mathcal{K}_{ij}/\partial \mathscr{J}\|_2 \le W^2 \|v\|_2$. -/
theorem lemma_appendix_1 {v : Vec3} (hv : ‖v‖ < 1) {J : ℝ} {Hsp : Vec3}
    (hJ : 0 < J) (hH : Real.sqrt (lagNormSq v Hsp) ≤ J) :
    ‖vContractKDerivJ v J Hsp‖ ≤ lorentzW v ^ 2 * ‖v‖ := by
  by_cases h0 : Hsp = 0
  · subst h0; rw [vContractKDerivJ_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 : ℝ) / 3 * lorentzW v ^ 2)]
    linarith [show 0 ≤ lorentzW v ^ 2 * ‖v‖ by positivity]
  set H := Real.sqrt (lagNormSq v Hsp)
  have hHpos : 0 < H := Real.sqrt_pos.mpr (lagNormSq_pos_of_ne_zero hv h0)
  set h := H / J; have hh0 : 0 ≤ h := div_nonneg (le_of_lt hHpos) (le_of_lt hJ)
  have hh1 : h ≤ 1 := (div_le_one hJ).mpr hH; set hhat := H⁻¹ • Hsp; set hhat0 := ⟪v, hhat⟫
  have hhhat_sq : ‖hhat‖ ^ 2 ≤ lorentzW v ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hHpos), mul_pow, inv_pow,
      Real.sq_sqrt (lagNormSq_nonneg hv Hsp), inv_mul_le_iff₀ (lagNormSq_pos_of_ne_zero hv h0)]
    linarith [spatial_norm_sq_le_of_lagrangian hv Hsp]
  have ⟨hp0lo, hp0hi⟩ := appendixPsi0_bounds hh0 hh1
  rw [vContractKDerivJ_eq_psi hv (ne_of_gt hJ) h0, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hnorm_sq : ‖(lorentzW v ^ 2 * appendixPsi0 h) • v + (hhat0 * appendixPsi1 h) • hhat‖ ^ 2 ≤
      (2 * lorentzW v ^ 2 * ‖v‖) ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      inner_smul_left, inner_smul_right, mul_pow, mul_pow, sq_abs, sq_abs, conj_trivial]
    rw [show ⟪v, hhat⟫ = hhat0 from rfl]
    have hstep4 : (lorentzW v ^ 2 * appendixPsi0 h) ^ 2 * ‖v‖ ^ 2 ≤
        (2 * lorentzW v ^ 2 * ‖v‖) ^ 2 := by
      rw [show (lorentzW v ^ 2 * appendixPsi0 h) ^ 2 * ‖v‖ ^ 2 =
          lorentzW v ^ 4 * ‖v‖ ^ 2 * appendixPsi0 h ^ 2 by ring,
        show (2 * lorentzW v ^ 2 * ‖v‖) ^ 2 = lorentzW v ^ 4 * ‖v‖ ^ 2 * 4 by ring]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    linarith [mul_le_mul_of_nonneg_left hhhat_sq (sq_nonneg (hhat0 * appendixPsi1 h)),
      mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ lorentzW v ^ 2 * hhat0 ^ 2)
        (appendixPsi1_sq_add_two_mul_nonpos hh0 hh1)]
  nlinarith only [hnorm_sq, show 0 ≤ 2 * lorentzW v ^ 2 * ‖v‖ by positivity,
    norm_nonneg ((lorentzW v ^ 2 * appendixPsi0 h) • v + (hhat0 * appendixPsi1 h) • hhat)]

/-! ### Section 4: Appendix B Lemma 2 -/
private lemma eddingtonDeriv_and_psi2_bounds {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    (0 ≤ eddingtonDeriv h ∧ eddingtonDeriv h ≤ 2) ∧
      (0 ≤ appendixPsi2 h ∧ appendixPsi2 h ≤ 2) ∧
      eddingtonDeriv h ≤ appendixPsi2 h := by
  refine ⟨⟨by simp only [eddingtonDeriv]; nlinarith [sq_nonneg h], ?_⟩,
    ⟨by simp only [appendixPsi2]; nlinarith [sq_nonneg h], ?_⟩, ?_⟩
  · linarith [show 2 - eddingtonDeriv h = (2 : ℝ) / 5 * (1 - h) * (5 + 3 * h + 4 * h ^ 2) by
      simp only [eddingtonDeriv]; ring,
      mul_nonneg (by linarith : 0 ≤ 1 - h) (by positivity : 0 ≤ 5 + 3 * h + 4 * h ^ 2)]
  · linarith [show 2 - appendixPsi2 h = (2 : ℝ) / 5 * (1 - h) * (5 + 2 * h + 3 * h ^ 2) by
      simp only [appendixPsi2]; ring,
      mul_nonneg (by linarith : 0 ≤ 1 - h) (by positivity : 0 ≤ 5 + 2 * h + 3 * h ^ 2)]
  · linarith [show appendixPsi2 h - eddingtonDeriv h = (2 : ℝ) / 5 * h * (1 - h) * (1 + h) by
      simp only [appendixPsi2, eddingtonDeriv]; ring,
      mul_nonneg (mul_nonneg h0 (by linarith : 0 ≤ 1 - h)) (by linarith : 0 ≤ 1 + h)]
private lemma lem2_poly_bounds {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    let kp := eddingtonDeriv h; let p2 := appendixPsi2 h
    ((9 : ℝ) / 4 * kp ^ 2 - 3 * kp * p2 + p2 ^ 2) +
        (-((3 : ℝ) / 2) * kp ^ 2 + kp * p2) + (1 : ℝ) / 2 * kp * p2 ≤ 1 ∧
      (1 : ℝ) / 4 * p2 * (3 * p2 - kp) ≤ 2 ∧ kp * ((7 : ℝ) / 4 * kp - p2) ≤ 3 := by
  dsimp only; set kp := eddingtonDeriv h; set p2 := appendixPsi2 h
  have ⟨⟨hkp0, hkp2⟩, ⟨hp20, hp22⟩, _⟩ := eddingtonDeriv_and_psi2_bounds h0 h1
  refine ⟨?_, ?_, ?_⟩
  · linarith [show 1 - (((9 : ℝ) / 4 * kp ^ 2 - 3 * kp * p2 + p2 ^ 2) +
        (-((3 : ℝ) / 2) * kp ^ 2 + kp * p2) + (1 : ℝ) / 2 * kp * p2) =
        (1 : ℝ) / 25 * (1 - h) *
          (25 + 25 * h + 13 * h ^ 2 + 19 * h ^ 3 + 6 * h ^ 4 + 12 * h ^ 5) by
        simp only [kp, p2, eddingtonDeriv, appendixPsi2]; ring,
      mul_nonneg (by linarith : 0 ≤ 1 - h)
        (by positivity : 0 ≤ 25 + 25 * h + 13 * h ^ 2 + 19 * h ^ 3 + 6 * h ^ 4 + 12 * h ^ 5)]
  · have h3p : 3 * p2 - kp ≤ 4 := by
      linarith [show 4 - (3 * p2 - kp) = (2 : ℝ) / 5 * (1 - h) * (10 + 3 * h + 5 * h ^ 2) by
          simp only [kp, p2, eddingtonDeriv, appendixPsi2]; ring,
        mul_nonneg (by linarith : 0 ≤ 1 - h) (by positivity : 0 ≤ 10 + 3 * h + 5 * h ^ 2)]
    nlinarith
  · have hlin : (7 : ℝ) / 4 * kp - p2 ≤ 3 / 2 := by
      linarith [show (3 : ℝ) / 2 - ((7 : ℝ) / 4 * kp - p2) =
          (1 : ℝ) / 10 * (1 - h) * (15 + 13 * h + 16 * h ^ 2) by
          simp only [kp, p2, eddingtonDeriv, appendixPsi2]; ring,
        mul_nonneg (by linarith : 0 ≤ 1 - h) (by positivity : 0 ≤ 15 + 13 * h + 16 * h ^ 2)]
    nlinarith
private lemma lem2_sos_ineq {S W vn yn h0 b g kp p2 A B C : ℝ}
    (hA : A = (9 : ℝ) / 4 * kp ^ 2 - 3 * kp * p2 + p2 ^ 2)
    (hB : B = -((3 : ℝ) / 2) * kp ^ 2 + kp * p2) (hC : C = (3 : ℝ) / 2 * kp * p2 - p2 ^ 2)
    (hc1 : 0 ≤ -((1 : ℝ) / 2) * S * C + (1 : ℝ) / 2 * W ^ 2 * kp * p2 - (1 : ℝ) / 4 * p2 ^ 2)
    (hc2 : S * A + W ^ 2 * B + (1 : ℝ) / 2 * C ≤ 0) :
    let ch := ((3 : ℝ) / 2 * kp - p2) * h0 * (g - h0 * b) + (1 : ℝ) / 2 * p2 * b
    let cv := -((1 : ℝ) / 2) * kp * W ^ 2 * (g - h0 * b); let cy := (1 : ℝ) / 2 * p2 * h0
    ch ^ 2 * S + cv ^ 2 * vn ^ 2 + cy ^ 2 * yn ^ 2 +
      2 * ch * cv * h0 + 2 * ch * cy * g + 2 * cv * cy * b ≤
    g ^ 2 * h0 ^ 2 * (S * A - (1 : ℝ) / 2 * S * C + W ^ 2 * B +
        (1 : ℝ) / 2 * W ^ 2 * kp * p2 + C - (1 : ℝ) / 4 * p2 ^ 2) +
      b ^ 2 * (S * ((1 : ℝ) / 4 * p2 ^ 2) - (1 : ℝ) / 2 * S * C +
        (1 : ℝ) / 2 * W ^ 2 * kp * p2 - (1 : ℝ) / 4 * p2 ^ 2) +
      (h0 * b) ^ 2 * (-((1 : ℝ) / 2) * h0 ^ 2 * C + (1 : ℝ) / 2 * W ^ 4 * vn ^ 2 * kp ^ 2 -
        S * C + W ^ 2 * kp * p2) +
      (1 : ℝ) / 4 * W ^ 4 * vn ^ 2 * g ^ 2 * kp ^ 2 + (1 : ℝ) / 4 * h0 ^ 2 * yn ^ 2 * p2 ^ 2 +
      g ^ 2 * (-S * h0 ^ 2 * A - W ^ 2 * h0 ^ 2 * B - (1 : ℝ) / 2 * h0 ^ 2 * C +
        (1 : ℝ) / 4 * W ^ 4 * vn ^ 2 * kp ^ 2) := by
  dsimp only; rw [← sub_nonneg]
  have hpos : 0 ≤ (-((1 : ℝ) / 2) * S * C + (1 : ℝ) / 2 * W ^ 2 * kp * p2 -
      (1 : ℝ) / 4 * p2 ^ 2) * (h0 * g + b) ^ 2 +
      h0 ^ 2 * (-(S * A + W ^ 2 * B + (1 : ℝ) / 2 * C)) * (h0 * b - g) ^ 2 +
      ((1 : ℝ) / 4 * W ^ 4 * vn ^ 2 * kp ^ 2) * (h0 * b + g) ^ 2 :=
    add_nonneg (add_nonneg (mul_nonneg hc1 (sq_nonneg _))
      (mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith only [hc2])) (sq_nonneg _)))
      (by positivity)
  convert hpos using 1; rw [hA, hB, hC]; ring
private lemma lem2_small_case {h W vn yn h0_val beta ay : ℝ} {hhat v y : Vec3}
    (hh0 : 0 ≤ h) (hsmall : h ≤ 1 / 6) (hWge1 : 1 ≤ W)
    (hvn : ‖v‖ = vn) (hyn : ‖y‖ = yn) (hhhat_leW : ‖hhat‖ ≤ W)
    (h0_abs : |h0_val| ≤ W * vn) (hbeta_abs : |beta| ≤ vn * yn) (hay_abs : |ay| ≤ yn) :
    ‖(((3 : ℝ) / 2 * eddingtonDeriv h - appendixPsi2 h) * h0_val * ay +
        (1 : ℝ) / 2 * appendixPsi2 h * beta) • hhat +
      (-((1 : ℝ) / 2) * eddingtonDeriv h * W ^ 2 * ay) • v +
      ((1 : ℝ) / 2 * appendixPsi2 h * h0_val) • y‖ ≤
      Real.sqrt 14 * W ^ 3 * vn * yn := by
  have ⟨⟨hkp0, _⟩, ⟨hp20, _⟩, _⟩ := eddingtonDeriv_and_psi2_bounds hh0 (by linarith)
  have hvn0 : 0 ≤ vn := hvn ▸ norm_nonneg v; have hyn0 : 0 ≤ yn := hyn ▸ norm_nonneg y
  have hvy : 0 ≤ vn * yn := mul_nonneg hvn0 hyn0
  have ⟨hW_W2, h1_W2, hW2_W3⟩ : W ≤ W ^ 2 ∧ 1 ≤ W ^ 2 ∧ W ^ 2 ≤ W ^ 3 :=
    ⟨by nlinarith, by nlinarith, by nlinarith⟩
  have hkp_hi : eddingtonDeriv h ≤ 2 / 15 := by rw [eddingtonDeriv]; nlinarith [sq_nonneg h]
  have hp2_hi : appendixPsi2 h ≤ 1 / 5 := by rw [appendixPsi2]; nlinarith [sq_nonneg h]
  have hdiff_abs : |(3 : ℝ) / 2 * eddingtonDeriv h - appendixPsi2 h| ≤ 2 / 5 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  set c1 := ((3 : ℝ) / 2 * eddingtonDeriv h - appendixPsi2 h) * h0_val * ay +
    (1 : ℝ) / 2 * appendixPsi2 h * beta
  set c2 := -((1 : ℝ) / 2) * eddingtonDeriv h * W ^ 2 * ay
  set c3 := (1 : ℝ) / 2 * appendixPsi2 h * h0_val
  have ht1 : ‖c1 • hhat‖ ≤ (1 / 2 : ℝ) * W ^ 3 * vn * yn := by
    rw [norm_smul, Real.norm_eq_abs]
    have hc1 : |((3 : ℝ) / 2 * eddingtonDeriv h - appendixPsi2 h) * h0_val * ay| ≤
        (2 / 5 : ℝ) * W * vn * yn := by
      rw [abs_mul, abs_mul]; linarith [mul_le_mul (mul_le_mul hdiff_abs h0_abs (abs_nonneg _)
        (by positivity)) hay_abs (abs_nonneg _) (by positivity)]
    have hc2 : |(1 : ℝ) / 2 * appendixPsi2 h * beta| ≤ (1 / 10 : ℝ) * vn * yn := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg hp20]
      linarith [mul_le_mul (by linarith : (1 : ℝ) / 2 * appendixPsi2 h ≤ 1 / 10)
        hbeta_abs (abs_nonneg _) (by positivity)]
    have hsum : |c1| ≤ (1 / 2 : ℝ) * W ^ 2 * vn * yn := by
      linarith only [le_trans (abs_add_le _ _) (add_le_add hc1 hc2),
        mul_le_mul_of_nonneg_right hW_W2 hvy, mul_le_mul_of_nonneg_right h1_W2 hvy]
    linarith only [mul_le_mul hsum hhhat_leW (norm_nonneg _) (by positivity)]
  have ht2 : ‖c2 • v‖ ≤ (1 / 15 : ℝ) * W ^ 3 * vn * yn := by
    rw [norm_smul, Real.norm_eq_abs, hvn, abs_mul, abs_mul, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg hkp0, abs_of_nonneg (sq_nonneg W)]
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul
      (by nlinarith [sq_nonneg W] : (1 / 2 : ℝ) * eddingtonDeriv h * W ^ 2 ≤ (1 / 15 : ℝ) * W ^ 3)
      hay_abs (abs_nonneg _) (by positivity)) hvn0]
  have ht3 : ‖c3 • y‖ ≤ (1 / 10 : ℝ) * W ^ 3 * vn * yn := by
    rw [norm_smul, Real.norm_eq_abs, hyn, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg hp20]
    have h2 : (1 / 2 : ℝ) * appendixPsi2 h * |h0_val| ≤ (1 / 10 : ℝ) * W ^ 3 * vn := by
      linarith only [mul_le_mul (by linarith : (1 / 2 : ℝ) * appendixPsi2 h ≤ 1 / 10)
        h0_abs (abs_nonneg _) (by positivity),
        mul_le_mul_of_nonneg_right (le_trans hW_W2 hW2_W3) hvn0]
    linarith only [mul_le_mul_of_nonneg_right h2 hyn0]
  have hsq14 : (1 : ℝ) ≤ Real.sqrt 14 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hWvy : 0 ≤ W ^ 3 * vn * yn := by positivity
  linarith only [le_trans (norm_add_le _ _)
    (add_le_add (le_trans (norm_add_le _ _) (add_le_add ht1 ht2)) ht3),
    mul_le_mul_of_nonneg_right hsq14 hWvy, hWvy]
private lemma lem2_large_case_sq {h W S vn yn h0_val beta gamma : ℝ}
    (hge6 : (1 : ℝ) / 6 ≤ h) (hh1 : h ≤ 1) (hWge1 : 1 ≤ W) (hvn_lt : vn < 1)
    (hvn0 : 0 ≤ vn) (hS_ge1 : 1 ≤ S) (hS_leW2 : S ≤ W ^ 2)
    (h0_sq : h0_val ^ 2 ≤ W ^ 2 * vn ^ 2) (hbeta_sq : beta ^ 2 ≤ vn ^ 2 * yn ^ 2)
    (hgamma_sq : gamma ^ 2 ≤ W ^ 2 * yn ^ 2) :
    let kp := eddingtonDeriv h; let p2 := appendixPsi2 h
    let ch := ((3 : ℝ) / 2 * kp - p2) * h0_val * (gamma - h0_val * beta) + (1 : ℝ) / 2 * p2 * beta
    let cv := -((1 : ℝ) / 2) * kp * W ^ 2 * (gamma - h0_val * beta)
    let cy := (1 : ℝ) / 2 * p2 * h0_val
    ch ^ 2 * S + cv ^ 2 * vn ^ 2 + cy ^ 2 * yn ^ 2 +
      2 * ch * cv * h0_val + 2 * ch * cy * gamma + 2 * cv * cy * beta ≤
      14 * W ^ 6 * vn ^ 2 * yn ^ 2 := by
  dsimp only; have hh0 : 0 ≤ h := by linarith
  have ⟨⟨hkp0, hkp2⟩, ⟨hp20, hp22⟩, hkp_le_p2⟩ := eddingtonDeriv_and_psi2_bounds hh0 hh1
  have ⟨hpb1, hpb2, hpb4⟩ := lem2_poly_bounds hh0 hh1
  set kp := eddingtonDeriv h; set p2 := appendixPsi2 h
  have hd_nn : 0 ≤ (3 : ℝ) / 2 * kp - p2 := by
    rw [show (3 : ℝ) / 2 * kp - p2 = (1 : ℝ) / 5 * h ^ 2 * (6 * h - 1) by
      simp only [kp, p2, eddingtonDeriv, appendixPsi2]; ring]
    exact mul_nonneg (mul_nonneg (by positivity) (sq_nonneg h)) (by linarith)
  set A := (9 : ℝ) / 4 * kp ^ 2 - 3 * kp * p2 + p2 ^ 2
  set B := -((3 : ℝ) / 2) * kp ^ 2 + kp * p2; set C := (3 : ℝ) / 2 * kp * p2 - p2 ^ 2
  have hA_nn : 0 ≤ A := by
    rw [show A = ((3 : ℝ) / 2 * kp - p2) ^ 2 by simp only [A]; ring]; positivity
  have hB_np : B ≤ 0 := by
    rw [show B = -(kp * ((3 : ℝ) / 2 * kp - p2)) by simp only [B]; ring]
    exact neg_nonpos.mpr (mul_nonneg hkp0 hd_nn)
  have hC_nn : 0 ≤ C := by
    rw [show C = p2 * ((3 : ℝ) / 2 * kp - p2) by simp only [C]; ring]; exact mul_nonneg hp20 hd_nn
  have hW2ge1 : 1 ≤ W ^ 2 := by nlinarith
  have ⟨hW4geW2, hW6geW2, hv2le1⟩ : W ^ 2 ≤ W ^ 4 ∧ W ^ 2 ≤ W ^ 6 ∧ vn ^ 2 ≤ 1 :=
    ⟨by nlinarith, by nlinarith [sq_nonneg (W ^ 2)], by nlinarith⟩
  have hc1_nn :
      0 ≤ -((1 : ℝ) / 2) * S * C + (1 : ℝ) / 2 * W ^ 2 * kp * p2 - (1 : ℝ) / 4 * p2 ^ 2 := by
    have hkpc : kp * p2 - C = p2 ^ 2 - (1 : ℝ) / 2 * kp * p2 := by simp only [C]; ring
    have hpos : 0 ≤ kp * p2 - C := by rw [hkpc]; nlinarith
    have h3 : (1 : ℝ) / 2 * (kp * p2 - C) - (1 : ℝ) / 4 * p2 ^ 2 =
        (1 : ℝ) / 4 * p2 * (p2 - kp) := by rw [hkpc]; ring
    linarith only [mul_le_mul_of_nonneg_right hS_leW2 hC_nn, mul_le_mul_of_nonneg_right hW2ge1 hpos,
      h3, mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 4 * p2)
        (by linarith only [hkp_le_p2] : 0 ≤ p2 - kp)]
  have hc2_np : S * A + W ^ 2 * B + (1 : ℝ) / 2 * C ≤ 0 := by
    have hneg : A + B + (1 : ℝ) / 2 * C ≤ 0 := by
      linarith only [show A + B + (1 : ℝ) / 2 * C =
          -((1 : ℝ) / 2) * ((3 : ℝ) / 2 * kp - p2) * (p2 - kp) by simp only [A, B, C]; ring,
        mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hd_nn)
          (by linarith only [hkp_le_p2] : 0 ≤ p2 - kp)]
    linarith only [mul_le_mul_of_nonneg_right hS_leW2 hA_nn,
      mul_le_mul_of_nonneg_right hW2ge1 hC_nn, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg W) hneg]
  have hmain := lem2_sos_ineq (S := S) (W := W) (vn := vn) (yn := yn) (h0 := h0_val)
    (b := beta) (g := gamma) (kp := kp) (p2 := p2) rfl rfl rfl hc1_nn hc2_np
  dsimp only at hmain
  set b1 := S * A - (1 : ℝ) / 2 * S * C + W ^ 2 * B + (1 : ℝ) / 2 * W ^ 2 * kp * p2 +
    C - (1 : ℝ) / 4 * p2 ^ 2
  set b2 := S * ((1 : ℝ) / 4 * p2 ^ 2) - (1 : ℝ) / 2 * S * C +
    (1 : ℝ) / 2 * W ^ 2 * kp * p2 - (1 : ℝ) / 4 * p2 ^ 2
  set b3 := -((1 : ℝ) / 2) * h0_val ^ 2 * C + (1 : ℝ) / 2 * W ^ 4 * vn ^ 2 * kp ^ 2 -
    S * C + W ^ 2 * kp * p2
  set b4 := -S * h0_val ^ 2 * A - W ^ 2 * h0_val ^ 2 * B - (1 : ℝ) / 2 * h0_val ^ 2 * C +
    (1 : ℝ) / 4 * W ^ 4 * vn ^ 2 * kp ^ 2
  have hb1 : b1 ≤ W ^ 2 := by
    simp only [b1]; linarith only [mul_le_mul_of_nonneg_right hS_leW2 hA_nn,
      mul_le_mul_of_nonneg_right hS_ge1 hC_nn,
      show (1 : ℝ) / 2 * C - (1 : ℝ) / 4 * p2 ^ 2 = -((3 : ℝ) / 4) * p2 * (p2 - kp) by
        simp only [C]; ring,
      mul_nonneg (by positivity : (0 : ℝ) ≤ 3 / 4 * p2)
        (by linarith only [hkp_le_p2] : 0 ≤ p2 - kp), mul_le_mul_of_nonneg_left hpb1 (sq_nonneg W)]
  have hb2 : b2 ≤ 2 * W ^ 2 := by
    have hpc : 0 ≤ (1 : ℝ) / 4 * p2 ^ 2 - (1 : ℝ) / 2 * C := by
      rw [show (1 : ℝ) / 4 * p2 ^ 2 - (1 : ℝ) / 2 * C = (3 : ℝ) / 4 * p2 * (p2 - kp) by
        simp only [C]; ring]; exact mul_nonneg (by positivity) (by linarith only [hkp_le_p2])
    have h2 : (1 : ℝ) / 4 * p2 ^ 2 - (1 : ℝ) / 2 * C + (1 : ℝ) / 2 * kp * p2 ≤ 2 := by
      rw [show (1 : ℝ) / 4 * p2 ^ 2 - (1 : ℝ) / 2 * C + (1 : ℝ) / 2 * kp * p2 =
        (1 : ℝ) / 4 * p2 * (3 * p2 - kp) by simp only [C]; ring]; exact hpb2
    simp only [b2]; linarith only [mul_le_mul_of_nonneg_right hS_leW2 hpc,
      mul_le_mul_of_nonneg_left h2 (sq_nonneg W), sq_nonneg p2]
  have ⟨hkp_sq4, hp2_sq4⟩ : kp ^ 2 ≤ 4 ∧ p2 ^ 2 ≤ 4 :=
    ⟨by nlinarith only [hkp0, hkp2], by nlinarith only [hp20, hp22]⟩
  have hb3 : b3 ≤ 6 * W ^ 4 := by
    have hv_kp : vn ^ 2 * kp ^ 2 ≤ 4 := by
      linarith only [mul_le_mul hv2le1 hkp_sq4 (sq_nonneg _) zero_le_one]
    have hkp2_le : kp * p2 ≤ 4 := by linarith only [mul_le_mul hkp2 hp22 hp20 (by norm_num)]
    simp only [b3]; linarith only [show 0 ≤ (1 : ℝ) / 2 * h0_val ^ 2 * C by positivity,
      mul_nonneg (by linarith only [hS_ge1] : 0 ≤ S) hC_nn,
      mul_le_mul_of_nonneg_left hv_kp (by positivity : 0 ≤ (1 : ℝ) / 2 * W ^ 4),
      mul_le_mul hW4geW2 hkp2_le (mul_nonneg hkp0 hp20) (by positivity)]
  have hb4 : b4 ≤ 3 * W ^ 4 * vn ^ 2 := by
    have h4 : (1 : ℝ) / 4 * kp ^ 2 - B ≤ 3 := by
      rw [show (1 : ℝ) / 4 * kp ^ 2 - B = kp * ((7 : ℝ) / 4 * kp - p2) by simp only [B]; ring]
      exact hpb4
    simp only [b4]; linarith only [mul_nonneg (mul_nonneg (by linarith only [hS_ge1] : 0 ≤ S)
      (sq_nonneg h0_val)) hA_nn, show 0 ≤ (1 : ℝ) / 2 * h0_val ^ 2 * C by positivity,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h0_sq
        (by linarith only [hB_np] : 0 ≤ -B)) (sq_nonneg W),
      mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ W ^ 4 * vn ^ 2)]
  have hvy2 : 0 ≤ vn ^ 2 * yn ^ 2 := by positivity
  have h2 : (h0_val * beta) ^ 2 ≤ W ^ 2 * vn ^ 2 * yn ^ 2 := by
    rw [mul_pow]; linarith only [mul_le_mul h0_sq hbeta_sq (sq_nonneg _) (by positivity),
      mul_le_mul_of_nonneg_right hv2le1 (mul_nonneg (sq_nonneg W) hvy2)]
  linarith only [hmain,
    mul_le_mul_of_nonneg_left hb1 (mul_nonneg (sq_nonneg gamma) (sq_nonneg h0_val)),
    mul_le_mul_of_nonneg_right (mul_le_mul hgamma_sq h0_sq (sq_nonneg _) (by positivity))
      (sq_nonneg W),
    mul_le_mul_of_nonneg_left hb2 (sq_nonneg beta),
    mul_le_mul_of_nonneg_right hbeta_sq (by positivity : 0 ≤ 2 * W ^ 2),
    mul_le_mul_of_nonneg_right hW6geW2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hvy2),
    mul_le_mul_of_nonneg_left hb3 (sq_nonneg (h0_val * beta)),
    mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 6 * W ^ 4),
    mul_le_mul_of_nonneg_left (mul_le_mul hgamma_sq hkp_sq4 (sq_nonneg _) (by positivity))
      (by positivity : 0 ≤ (1 : ℝ) / 4 * W ^ 4 * vn ^ 2),
    mul_le_mul_of_nonneg_left (mul_le_mul h0_sq hp2_sq4 (sq_nonneg _) (by positivity))
      (by positivity : 0 ≤ (1 : ℝ) / 4 * yn ^ 2), mul_le_mul_of_nonneg_right hW6geW2 hvy2,
    mul_le_mul_of_nonneg_left hb4 (sq_nonneg gamma),
    mul_le_mul_of_nonneg_right hgamma_sq (by positivity : 0 ≤ 3 * W ^ 4 * vn ^ 2)]

/-- Appendix B, Lemma 2: for any realizable Lagrangian moment pair and any $y \in \mathbb{R}^3$,
$\|v^j y^k \partial \mathcal{K}_{ij} / \partial \mathscr{H}_k\|_2 \le
\sqrt{14} W^3 \|v\|_2 \|y\|_2$. -/
theorem lemma_appendix_2 {v : Vec3} (hv : ‖v‖ < 1) {J : ℝ} {Hsp : Vec3}
    (hJ : 0 < J) (hH : Real.sqrt (lagNormSq v Hsp) ≤ J) (y : Vec3) :
    ‖vContractKDerivH v J Hsp y‖ ≤ Real.sqrt 14 * lorentzW v ^ 3 * ‖v‖ * ‖y‖ := by
  have hWpos : 0 < lorentzW v := lorentzW_pos hv; have hWge1 : 1 ≤ lorentzW v := one_le_lorentzW hv
  by_cases h0 : Hsp = 0
  · subst h0; rw [vContractKDerivH_zero_right, zero_apply, norm_zero]; positivity
  set W := lorentzW v; set H := Real.sqrt (lagNormSq v Hsp)
  have hRpos : 0 < lagNormSq v Hsp := lagNormSq_pos_of_ne_zero hv h0
  have hHpos : 0 < H := Real.sqrt_pos.mpr hRpos; set h := H / J
  have hh0 : 0 ≤ h := div_nonneg (le_of_lt hHpos) (le_of_lt hJ)
  have hh1 : h ≤ 1 := (div_le_one hJ).mpr hH
  set hhat := H⁻¹ • Hsp; set h0_val := ⟪v, hhat⟫; set beta := ⟪v, y⟫
  set gamma := ⟪hhat, y⟫; set ay := gamma - h0_val * beta
  have hS_eq : lagNormSq v hhat = 1 := by
    rw [lagNormSq_smul, inv_pow, Real.sq_sqrt (le_of_lt hRpos), inv_mul_cancel₀ (ne_of_gt hRpos)]
  have hS_ge1 : 1 ≤ ‖hhat‖ ^ 2 := by
    have : ‖hhat‖ ^ 2 - h0_val ^ 2 = 1 := by simpa [lagNormSq, h0_val] using hS_eq
    linarith [sq_nonneg h0_val]
  have hS_leW2 : ‖hhat‖ ^ 2 ≤ W ^ 2 := by
    simpa [hS_eq, W] using spatial_norm_sq_le_of_lagrangian hv hhat
  have h0_sq_le : h0_val ^ 2 ≤ W ^ 2 * ‖v‖ ^ 2 := by
    simpa [hS_eq, h0_val, W] using time_comp_sq_le_of_lagrangian hv hhat
  have hhhat_leW : ‖hhat‖ ≤ W := by nlinarith [norm_nonneg hhat, hWpos]
  have h0_abs_le : |h0_val| ≤ W * ‖v‖ := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, mul_pow]; exact h0_sq_le
  have hbeta_abs : |beta| ≤ ‖v‖ * ‖y‖ := abs_real_inner_le_norm v y
  have hbeta_sq : beta ^ 2 ≤ ‖v‖ ^ 2 * ‖y‖ ^ 2 := by
    simpa [sq, mul_mul_mul_comm] using mul_self_le_mul_self (abs_nonneg _) hbeta_abs
  have hgamma_sq : gamma ^ 2 ≤ W ^ 2 * ‖y‖ ^ 2 := by
    simpa [sq, mul_mul_mul_comm] using mul_self_le_mul_self (abs_nonneg _)
      (le_trans (abs_real_inner_le_norm hhat y)
        (mul_le_mul_of_nonneg_right hhhat_leW (norm_nonneg y)))
  have hay_abs : |ay| ≤ ‖y‖ := by
    have hcs := lagInner_sq_le hv hhat y; rw [hS_eq, one_mul] at hcs
    rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg y), sq_abs]
    exact le_trans hcs (lagNormSq_le_norm_sq v y)
  have hderiv_eq := vContractKDerivH_eq_psi hv (ne_of_gt hJ) h0 y; dsimp only at hderiv_eq
  rw [hderiv_eq]
  by_cases hsmall : h ≤ 1 / 6
  · exact lem2_small_case hh0 hsmall hWge1 rfl rfl hhhat_leW h0_abs_le hbeta_abs hay_abs
  · push Not at hsmall
    set ch := ((3 : ℝ) / 2 * eddingtonDeriv h - appendixPsi2 h) * h0_val * ay +
      (1 : ℝ) / 2 * appendixPsi2 h * beta
    set cv := -((1 : ℝ) / 2) * eddingtonDeriv h * W ^ 2 * ay
    set cy := (1 : ℝ) / 2 * appendixPsi2 h * h0_val
    have hnorm_sq_eq : ‖ch • hhat + cv • v + cy • y‖ ^ 2 =
        ch ^ 2 * ‖hhat‖ ^ 2 + cv ^ 2 * ‖v‖ ^ 2 + cy ^ 2 * ‖y‖ ^ 2 +
          2 * ch * cv * h0_val + 2 * ch * cy * gamma + 2 * cv * cy * beta := by
      rw [norm_add_sq_real, norm_add_sq_real, inner_add_left]
      simp only [norm_smul, Real.norm_eq_abs, inner_smul_left, inner_smul_right,
        conj_trivial, mul_pow, sq_abs]
      rw [real_inner_comm v hhat, show ⟪v, hhat⟫ = h0_val from rfl,
        show ⟪hhat, y⟫ = gamma from rfl, show ⟪v, y⟫ = beta from rfl]; ring
    have hsq_final : ‖ch • hhat + cv • v + cy • y‖ ^ 2 ≤
        (Real.sqrt 14 * W ^ 3 * ‖v‖ * ‖y‖) ^ 2 := by
      rw [hnorm_sq_eq,
        show (Real.sqrt 14 * W ^ 3 * ‖v‖ * ‖y‖) ^ 2 = 14 * W ^ 6 * ‖v‖ ^ 2 * ‖y‖ ^ 2 by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 14)]; ring]
      exact lem2_large_case_sq (le_of_lt hsmall) hh1 hWge1 hv (norm_nonneg v)
        hS_ge1 hS_leW2 h0_sq_le hbeta_sq hgamma_sq
    nlinarith only [hsq_final, show 0 ≤ Real.sqrt 14 * W ^ 3 * ‖v‖ * ‖y‖ by positivity,
      norm_nonneg (ch • hhat + cv • v + cy • y)]

/-! ### Section 5: Mean-Value Bound, Contraction Constant, and Velocity Threshold -/
/-- Mean-value bound for $v^j \Delta \mathcal{K}_{ij}$ on the convex cone of realizable
Lagrangian moments (Appendix B). -/
theorem norm_vContractK_sub_le {v : Vec3} (hv : ‖v‖ < 1) {p q : ℝ × Vec3}
    (hpJ : 0 < p.1) (hpH : Real.sqrt (lagNormSq v p.2) ≤ p.1)
    (hqJ : 0 < q.1) (hqH : Real.sqrt (lagNormSq v q.2) ≤ q.1) :
    ‖vContractK v p.1 p.2 - vContractK v q.1 q.2‖ ≤
      lorentzW v ^ 2 * ‖v‖ * |p.1 - q.1| +
        Real.sqrt 14 * lorentzW v ^ 3 * ‖v‖ * ‖p.2 - q.2‖ := by
  let seg : ℝ → ℝ × Vec3 := fun t => ((1 - t) * q.1 + t * p.1, (1 - t) • q.2 + t • p.2)
  let γ : ℝ → Vec3 := fun t => vContractK v (seg t).1 (seg t).2
  let γ' : ℝ → Vec3 := fun t =>
    (p.1 - q.1) • vContractKDerivJ v (seg t).1 (seg t).2 +
      vContractKDerivH v (seg t).1 (seg t).2 (p.2 - q.2)
  have hseg_deriv : ∀ t : ℝ, HasDerivAt seg (p.1 - q.1, p.2 - q.2) t := fun t =>
    (((((hasDerivAt_id t).const_sub (1 : ℝ)).mul_const q.1).add
      ((hasDerivAt_id t).mul_const p.1)).congr_deriv (by ring)).prodMk
    (((((hasDerivAt_id t).const_sub (1 : ℝ)).smul_const q.2).add
      ((hasDerivAt_id t).smul_const p.2)).congr_deriv (by simp; abel))
  have hcone : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      0 < (seg t).1 ∧ Real.sqrt (lagNormSq v (seg t).2) ≤ (seg t).1 := fun t ⟨ht0, ht1⟩ => by
    have h1t : 0 ≤ 1 - t := by linarith
    refine ⟨by by_cases ht : t = 0
               · subst ht; simp [seg, hqJ]
               · dsimp [seg]; linarith [mul_nonneg h1t (le_of_lt hqJ),
                   mul_pos (lt_of_le_of_ne ht0 (Ne.symm ht)) hpJ], ?_⟩
    calc Real.sqrt (lagNormSq v ((1 - t) • q.2 + t • p.2))
        ≤ Real.sqrt (lagNormSq v ((1 - t) • q.2)) + Real.sqrt (lagNormSq v (t • p.2)) :=
          sqrt_lagNormSq_add_le hv _ _
      _ = (1 - t) * Real.sqrt (lagNormSq v q.2) + t * Real.sqrt (lagNormSq v p.2) := by
          rw [sqrt_lagNormSq_smul v h1t, sqrt_lagNormSq_smul v ht0]
      _ ≤ (1 - t) * q.1 + t * p.1 :=
          add_le_add (mul_le_mul_of_nonneg_left hqH h1t) (mul_le_mul_of_nonneg_left hpH ht0)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt γ (γ' t) (Set.Icc 0 1) t := by
    intro t ht
    have hcomp := (hasFDerivAt_vContractK hv (hcone t ht).1 (seg t).2).comp_hasDerivAt t
      (hseg_deriv t)
    exact hcomp.hasDerivWithinAt.congr_deriv
      (by simp [γ', add_apply, ContinuousLinearMap.smulRight_apply])
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖γ' t‖ ≤ lorentzW v ^ 2 * ‖v‖ * |p.1 - q.1| +
        Real.sqrt 14 * lorentzW v ^ 3 * ‖v‖ * ‖p.2 - q.2‖ := fun t ht => by
    have ⟨hJt, hHt⟩ := hcone t ht
    have h1 : ‖(p.1 - q.1) • vContractKDerivJ v (seg t).1 (seg t).2‖ ≤
        lorentzW v ^ 2 * ‖v‖ * |p.1 - q.1| := by
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (lemma_appendix_1 hv hJt hHt) (abs_nonneg _)
    exact le_trans (norm_add_le _ _) (add_le_add h1 (lemma_appendix_2 hv hJt hHt (p.2 - q.2)))
  simpa [γ, seg] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (convex_Icc (0 : ℝ) 1) ⟨le_refl 0, zero_le_one⟩ ⟨zero_le_one, le_refl 1⟩

/-- Lipschitz constant $\widetilde{L}(v) = \|v\|_2 \sqrt{14 W^6 + \sqrt{14} W^5 + 1}$ from
Appendix B. -/
def ltilde (v : Vec3) : ℝ :=
  ‖v‖ * Real.sqrt (14 * lorentzW v ^ 6 + Real.sqrt 14 * lorentzW v ^ 5 + 1)
lemma ltilde_def : ltilde = fun v =>
    ‖v‖ * Real.sqrt (14 * lorentzW v ^ 6 + Real.sqrt 14 * lorentzW v ^ 5 + 1) := by rfl
lemma ltilde_nonneg (v : Vec3) : 0 ≤ ltilde v := by rw [ltilde]; positivity

/-- Appendix B Lipschitz bound on the nonlinear perturbation
$(v^i \Delta \mathscr{H}_i, v^j \Delta \mathcal{K}_{ij})$ in the Euclidean 2-norm. -/
theorem appendix_bound_target {v : Vec3} (hv : ‖v‖ < 1) {p q : ℝ × Vec3}
    (hpJ : 0 < p.1) (hpH : Real.sqrt (lagNormSq v p.2) ≤ p.1)
    (hqJ : 0 < q.1) (hqH : Real.sqrt (lagNormSq v q.2) ≤ q.1) :
    Real.sqrt (⟪v, p.2 - q.2⟫ ^ 2 + ‖vContractK v p.1 p.2 - vContractK v q.1 q.2‖ ^ 2) ≤
      ltilde v * Real.sqrt ((p.1 - q.1) ^ 2 + ‖p.2 - q.2‖ ^ 2) := by
  set W := lorentzW v; have hWge1 : 1 ≤ W := one_le_lorentzW hv
  have hcs : ⟪v, p.2 - q.2⟫ ^ 2 ≤ ‖v‖ ^ 2 * ‖p.2 - q.2‖ ^ 2 := by
    simpa [sq, mul_mul_mul_comm] using
      mul_self_le_mul_self (abs_nonneg _) (abs_real_inner_le_norm v (p.2 - q.2))
  have hK_sq : ‖vContractK v p.1 p.2 - vContractK v q.1 q.2‖ ^ 2 ≤
      (W ^ 2 * ‖v‖ * |p.1 - q.1| + Real.sqrt 14 * W ^ 3 * ‖v‖ * ‖p.2 - q.2‖) ^ 2 := by
    simpa [sq] using
      mul_self_le_mul_self (norm_nonneg _) (norm_vContractK_sub_le hv hpJ hpH hqJ hqH)
  have hcross := mul_le_mul_of_nonneg_left
    (show 2 * |p.1 - q.1| * ‖p.2 - q.2‖ ≤ (p.1 - q.1) ^ 2 + ‖p.2 - q.2‖ ^ 2 by
      nlinarith [sq_nonneg (|p.1 - q.1| - ‖p.2 - q.2‖), sq_abs (p.1 - q.1)])
    (by positivity : 0 ≤ Real.sqrt 14 * W ^ 5 * ‖v‖ ^ 2)
  have hW4_le : W ^ 4 ≤ 14 * W ^ 6 + 1 := by
    have : W ^ 4 ≤ W ^ 6 := by nlinarith [show 1 ≤ W ^ 2 by nlinarith, show 0 ≤ W ^ 4 by positivity]
    linarith [show 0 ≤ W ^ 6 by positivity]
  have hexp : (W ^ 2 * ‖v‖ * |p.1 - q.1| + Real.sqrt 14 * W ^ 3 * ‖v‖ * ‖p.2 - q.2‖) ^ 2 =
      W ^ 4 * ‖v‖ ^ 2 * (p.1 - q.1) ^ 2 + 14 * W ^ 6 * ‖v‖ ^ 2 * ‖p.2 - q.2‖ ^ 2 +
        Real.sqrt 14 * W ^ 5 * ‖v‖ ^ 2 * (2 * |p.1 - q.1| * ‖p.2 - q.2‖) := by
    calc _ = W ^ 4 * ‖v‖ ^ 2 * |p.1 - q.1| ^ 2 +
              (Real.sqrt 14 ^ 2) * W ^ 6 * ‖v‖ ^ 2 * ‖p.2 - q.2‖ ^ 2 +
              Real.sqrt 14 * W ^ 5 * ‖v‖ ^ 2 * (2 * |p.1 - q.1| * ‖p.2 - q.2‖) := by ring
      _ = _ := by rw [Real.sq_sqrt (by norm_num), sq_abs]
  have hsq_bound : ⟪v, p.2 - q.2⟫ ^ 2 + ‖vContractK v p.1 p.2 - vContractK v q.1 q.2‖ ^ 2 ≤
      (14 * W ^ 6 + Real.sqrt 14 * W ^ 5 + 1) * ‖v‖ ^ 2 * ((p.1 - q.1) ^ 2 + ‖p.2 - q.2‖ ^ 2) := by
    have hJ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : W ^ 4 + Real.sqrt 14 * W ^ 5 ≤
        14 * W ^ 6 + Real.sqrt 14 * W ^ 5 + 1) (sq_nonneg ‖v‖)) (sq_nonneg (p.1 - q.1))
    linarith only [hcs, hK_sq, hexp, hcross, hJ]
  have hrhs_sq : (ltilde v * Real.sqrt ((p.1 - q.1) ^ 2 + ‖p.2 - q.2‖ ^ 2)) ^ 2 =
      (14 * W ^ 6 + Real.sqrt 14 * W ^ 5 + 1) * ‖v‖ ^ 2 * ((p.1 - q.1) ^ 2 + ‖p.2 - q.2‖ ^ 2) := by
    rw [ltilde, mul_pow, mul_pow,
      Real.sq_sqrt (by positivity : 0 ≤ 14 * W ^ 6 + Real.sqrt 14 * W ^ 5 + 1),
      Real.sq_sqrt (by positivity : 0 ≤ (p.1 - q.1) ^ 2 + ‖p.2 - q.2‖ ^ 2)]; ring
  rw [← Real.sqrt_sq (mul_nonneg (ltilde_nonneg v) (Real.sqrt_nonneg _)), hrhs_sq]
  exact Real.sqrt_le_sqrt hsq_bound

/-- Velocity threshold (Appendix B): for $\|v\|_2 < 0.221075$, $\widetilde{L}(v) < W(v)$. -/
theorem ltilde_lt_lorentzW {v : Vec3} (hv : ‖v‖ < 221075 / 1000000) :
    ltilde v < lorentzW v := by
  have hv1 : ‖v‖ < 1 := by linarith
  have hv0 : 0 ≤ ‖v‖ := norm_nonneg v; set W := lorentzW v; have hWpos : 0 < W := lorentzW_pos hv1
  set r0 : ℝ := 221075 / 1000000; set W_hi : ℝ := 1025371 / 1000000
  set s14_hi : ℝ := 374166 / 100000
  have h14 : Real.sqrt 14 < s14_hi := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < s14_hi)]; norm_num [s14_hi]
  have hW_lt : W < W_hi := by
    have hWsq_lt : W ^ 2 < W_hi ^ 2 := by
      rw [lorentzW_sq hv1]
      exact lt_trans (inv_strictAnti₀ (by norm_num [r0]) (by nlinarith) :
        (1 - ‖v‖ ^ 2)⁻¹ < (1 - r0 ^ 2)⁻¹) (by norm_num [r0, W_hi])
    nlinarith [hWpos, show (0 : ℝ) < W_hi by norm_num [W_hi]]
  have hr2_le : ‖v‖ ^ 2 ≤ r0 ^ 2 := by nlinarith
  have hr2_sub : ‖v‖ ^ 2 * (1 - ‖v‖ ^ 2) ≤ r0 ^ 2 * (1 - r0 ^ 2) := by
    have h1m : 0 ≤ 1 - r0 ^ 2 - ‖v‖ ^ 2 := by
      rw [sub_sub, sub_nonneg]
      exact le_trans (add_le_add (le_refl (r0 ^ 2)) hr2_le) (by norm_num [r0])
    linarith [show r0 ^ 2 * (1 - r0 ^ 2) - ‖v‖ ^ 2 * (1 - ‖v‖ ^ 2) =
        (r0 ^ 2 - ‖v‖ ^ 2) * (1 - r0 ^ 2 - ‖v‖ ^ 2) by ring,
      mul_nonneg (by linarith only [hr2_le] : 0 ≤ r0 ^ 2 - ‖v‖ ^ 2) h1m]
  have hcore : ‖v‖ ^ 2 * (14 * W ^ 4 + Real.sqrt 14 * W ^ 3 + (1 - ‖v‖ ^ 2)) < 1 := by
    have hW3 : W ^ 3 ≤ W_hi ^ 3 := pow_le_pow_left₀ (le_of_lt hWpos) (le_of_lt hW_lt) 3
    have hW4 : W ^ 4 ≤ W_hi ^ 4 := pow_le_pow_left₀ (le_of_lt hWpos) (le_of_lt hW_lt) 4
    have h1 : 14 * W ^ 4 + Real.sqrt 14 * W ^ 3 ≤ 14 * W_hi ^ 4 + s14_hi * W_hi ^ 3 := by
      linarith [mul_le_mul (le_of_lt h14) hW3 (by positivity) (by norm_num [s14_hi])]
    linarith [mul_le_mul hr2_le h1 (by positivity) (by positivity),
      show r0 ^ 2 * (14 * W_hi ^ 4 + s14_hi * W_hi ^ 3) + r0 ^ 2 * (1 - r0 ^ 2) < 1 by
        norm_num [r0, W_hi, s14_hi]]
  have hsq : ltilde v ^ 2 < W ^ 2 := by
    rw [ltilde, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 14 * W ^ 6 + Real.sqrt 14 * W ^ 5 + 1)]
    have hWcancel : (1 - ‖v‖ ^ 2) * W ^ 2 = 1 := by rw [mul_comm]; exact lorentzW_sq_mul_one_sub hv1
    linarith [mul_lt_mul_of_pos_right hcore (sq_pos_of_pos hWpos),
      show ‖v‖ ^ 2 * (14 * W ^ 4 + Real.sqrt 14 * W ^ 3 + (1 - ‖v‖ ^ 2)) * W ^ 2 =
        ‖v‖ ^ 2 * (14 * W ^ 6 + Real.sqrt 14 * W ^ 5 + 1) by linear_combination ‖v‖ ^ 2 * hWcancel]
  nlinarith [ltilde_nonneg v, hWpos]

/-! ### Section 6: Realizability Preservation, Contraction, and Banach Convergence -/
private lemma closure_realizable_poly_nonneg {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (s : ℝ) :
    let k := eddingtonFactor h
    0 ≤ (1 - h ^ 2 - (1 - k) ^ 2 / 4) - 2 * (1 - k) * s * h +
      (h ^ 2 - (1 + k) * (3 * k - 1) / 4) * s ^ 2 := by
  dsimp only; set k := eddingtonFactor h; set c0 := 1 - h ^ 2 - (1 - k) ^ 2 / 4
  set c1 := 2 * (1 - k) * h; set c2 := h ^ 2 - (1 + k) * (3 * k - 1) / 4
  have ⟨h1mh, h3mh⟩ : 0 ≤ 1 - h ∧ 0 ≤ 3 - h := ⟨by linarith, by linarith⟩
  have hc0 : 0 ≤ c0 := by
    rw [show c0 = (1 - h) * (9 * h ^ 7 + 3 * h ^ 6 + 22 * h ^ 5 + 16 * h ^ 4 +
      5 * h ^ 2 * (1 - h) + 200 * h + 200) / 225 by simp only [c0, k, eddingtonFactor_eval]; ring]
    positivity
  have hc2 : 0 ≤ c2 := by
    rw [show c2 = h ^ 2 * (1 - h) *
      (9 * h ^ 5 + 3 * h ^ 4 + 22 * h ^ 3 + 16 * h ^ 2 + 55 * h + 45) / 75 by
      simp only [c2, k, eddingtonFactor_eval]; ring]; positivity
  have hdisc : 0 ≤ 4 * c0 * c2 - c1 ^ 2 := by
    rw [show 4 * c0 * c2 - c1 ^ 2 = 4 * h ^ 2 * (1 - h) ^ 4 * (3 * h ^ 2 + 5 * h + 10) *
      (3 * h ^ 4 + h ^ 2 * (3 - h) + 15 * h + 10) *
      (9 * h ^ 4 + 12 * h ^ 3 + 34 * h ^ 2 + 50 * h + 15) / 16875 by
      simp only [c0, c1, c2, k, eddingtonFactor_eval]; ring]; positivity
  have heq : (1 - h ^ 2 - (1 - k) ^ 2 / 4) - 2 * (1 - k) * s * h +
      (h ^ 2 - (1 + k) * (3 * k - 1) / 4) * s ^ 2 = c0 - c1 * s + c2 * s ^ 2 := by
    simp only [c0, c1, c2]; ring
  rw [heq]; by_cases hc2z : c2 = 0
  · have hc1z : c1 = 0 := by nlinarith [sq_nonneg c1]
    rw [hc2z, hc1z]; linarith
  · have hc2pos : 0 < c2 := lt_of_le_of_ne hc2 (Ne.symm hc2z)
    nlinarith [sq_nonneg (2 * c2 * s - c1)]
private lemma vContractK_worst_step_realizable {v : Vec3} (hv : ‖v‖ < 1) {J : ℝ} {Hsp : Vec3}
    (hJ : 0 < J) (hH : Real.sqrt (lagNormSq v Hsp) ≤ J) :
    let Jw := ‖v‖ * J - (lorentzW v)⁻¹ * ⟪v, Hsp⟫
    let Hw := ‖v‖ • Hsp - (lorentzW v)⁻¹ • vContractK v J Hsp
    0 ≤ Jw ∧ Real.sqrt (lagNormSq v Hw) ≤ Jw := by
  dsimp only; set W := lorentzW v
  have hWpos : 0 < W := lorentzW_pos hv; have hWne : W ≠ 0 := ne_of_gt hWpos
  have hWsq_inv : 1 - ‖v‖ ^ 2 = W⁻¹ ^ 2 := by rw [inv_pow, lorentzW_sq hv, inv_inv]
  have hJ0 : 0 ≤ ‖v‖ * J - W⁻¹ * ⟪v, Hsp⟫ := by
    have hHsq : lagNormSq v Hsp ≤ J ^ 2 := by
      have := mul_self_le_mul_self (Real.sqrt_nonneg _) hH
      rwa [Real.mul_self_sqrt (lagNormSq_nonneg hv Hsp), ← sq] at this
    have hsq : ⟪v, Hsp⟫ ^ 2 ≤ (W * ‖v‖ * J) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hHsq (sq_nonneg W)) (sq_nonneg ‖v‖)
      linarith [time_comp_sq_le_of_lagrangian hv Hsp,
        show (W * ‖v‖ * J) ^ 2 = W ^ 2 * J ^ 2 * ‖v‖ ^ 2 by ring]
    have hle : ⟪v, Hsp⟫ ≤ W * ‖v‖ * J := by nlinarith [show 0 ≤ W * ‖v‖ * J by positivity]
    linarith [mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (le_of_lt hWpos)),
      show W⁻¹ * (W * ‖v‖ * J) = ‖v‖ * J by field_simp [hWne]]
  refine ⟨hJ0, ?_⟩; rw [← Real.sqrt_sq hJ0]; apply Real.sqrt_le_sqrt
  by_cases hv0 : ‖v‖ = 0
  · have hvz := norm_eq_zero.mp hv0; subst hvz; simp [vContractK_eq hv]
  have hlag_vv : lagNormSq v v = ‖v‖ ^ 2 * W⁻¹ ^ 2 := by
    rw [lagNormSq, real_inner_self_eq_norm_sq, ← hWsq_inv]; ring
  by_cases hH0 : Hsp = 0
  · subst hH0
    have hK0 : vContractK v J 0 = ((1 : ℝ) / 3 * J * W ^ 2) • v := by
      rw [vContractK_eq hv]; simp only [lagNormSq_zero, Real.sqrt_zero, zero_div,
        eddingtonFactor_eval, inner_zero_right, smul_zero, add_zero, W]; congr 1; ring
    rw [hK0, smul_zero, zero_sub, smul_smul, ← neg_smul, lagNormSq_smul, hlag_vv,
      inner_zero_right, mul_zero, sub_zero,
      show (-(W⁻¹ * ((1 : ℝ) / 3 * J * W ^ 2))) ^ 2 * (‖v‖ ^ 2 * W⁻¹ ^ 2) =
        (1 : ℝ) / 9 * (‖v‖ * J) ^ 2 by field_simp [hWne]; ring]
    nlinarith [sq_nonneg (‖v‖ * J)]
  have hRpos : 0 < lagNormSq v Hsp := lagNormSq_pos_of_ne_zero hv hH0
  set H := Real.sqrt (lagNormSq v Hsp); have hHpos : 0 < H := Real.sqrt_pos.mpr hRpos
  have hHne : H ≠ 0 := ne_of_gt hHpos; have hJne : J ≠ 0 := ne_of_gt hJ
  set h := H / J; have hh0 : 0 ≤ h := div_nonneg (le_of_lt hHpos) (le_of_lt hJ)
  have hh1 : h ≤ 1 := (div_le_one hJ).mpr hH; set s := ⟪v, Hsp⟫ / (W * ‖v‖ * H)
  have hvH_eq : ⟪v, Hsp⟫ = W * ‖v‖ * H * s := by dsimp only [s]; field_simp [hWne, hv0, hHne]
  have hH_eq : H = h * J := by dsimp only [h]; field_simp [hJne]
  set a := (1 - eddingtonFactor h) / 2; set b := (1 : ℝ) / 5 * (3 - h + 3 * h ^ 2)
  have hHw : ‖v‖ • Hsp - W⁻¹ • vContractK v J Hsp =
      (‖v‖ * (1 - b * h * s)) • Hsp - (a * J * W) • v := by
    rw [vContractK_eq hv, smul_add, smul_smul, smul_smul]
    calc _ = (‖v‖ - W⁻¹ * (b * (⟪v, Hsp⟫ / J))) • Hsp - (W⁻¹ * (a * J * W ^ 2)) • v := by
          rw [sub_smul]; abel
      _ = _ := by rw [show W⁻¹ * (a * J * W ^ 2) = a * J * W by field_simp [hWne],
          show ‖v‖ - W⁻¹ * (b * (⟪v, Hsp⟫ / J)) = ‖v‖ * (1 - b * h * s) by
            rw [hvH_eq, hH_eq]; field_simp [hWne, hJne]]
  have hlag_sub : ∀ (α β : ℝ), lagNormSq v (α • Hsp - β • v) =
      α ^ 2 * lagNormSq v Hsp - 2 * α * β * lagInner v Hsp v + β ^ 2 * lagNormSq v v := by
    intro α β; simp only [lagNormSq, lagInner]
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      inner_smul_left, inner_smul_right, inner_sub_right, inner_smul_right, inner_smul_right]
    simp only [conj_trivial, mul_pow, sq_abs]; ring
  have hlag_Hv : lagInner v Hsp v = W⁻¹ ^ 2 * ⟪v, Hsp⟫ := by
    rw [lagInner, real_inner_comm v Hsp, real_inner_self_eq_norm_sq, ← hWsq_inv]; ring
  have hR_eq : lagNormSq v Hsp = h ^ 2 * J ^ 2 := by
    rw [← Real.sq_sqrt (le_of_lt hRpos), show Real.sqrt (lagNormSq v Hsp) = H from rfl, hH_eq]; ring
  have hdiff : (‖v‖ * J - W⁻¹ * ⟪v, Hsp⟫) ^ 2 - lagNormSq v (‖v‖ • Hsp - W⁻¹ • vContractK v J Hsp) =
      ‖v‖ ^ 2 * J ^ 2 * ((1 - h ^ 2 - (1 - eddingtonFactor h) ^ 2 / 4) -
        2 * (1 - eddingtonFactor h) * s * h +
        (h ^ 2 - (1 + eddingtonFactor h) * (3 * eddingtonFactor h - 1) / 4) * s ^ 2) := by
    rw [hHw, hlag_sub, hR_eq, hlag_Hv, hlag_vv, hvH_eq, hH_eq]
    have hbh2 : b * h ^ 2 = (3 * eddingtonFactor h - 1) / 2 := by
      simp only [b, eddingtonFactor_eval]; ring
    calc _ = ‖v‖ ^ 2 * J ^ 2 * ((1 - h * s) ^ 2 -
            ((h - (b * h ^ 2) * s) ^ 2 - 2 * a * (h - (b * h ^ 2) * s) * s + a ^ 2)) := by
          field_simp [hWne]
      _ = _ := by rw [hbh2]; simp only [a]; ring
  linarith [mul_nonneg (by positivity : 0 ≤ ‖v‖ ^ 2 * J ^ 2)
    (closure_realizable_poly_nonneg hh0 hh1 s)]

private lemma spatialPart_primToHat_algebraic {v : Vec3} (hv : ‖v‖ < 1) {M : MomentPair}
    (hL : IsLagrangianMoment v M) :
    spatialPart (primToHat v (algebraicPressureTensor v M) M).2 =
      lorentzW v • spatialPart M.2 + vContractK v M.1 (spatialPart M.2) := by
  have hMeq : M = (M.1, liftLag v (spatialPart M.2)) :=
    Prod.ext rfl (eq_liftLag_of_isLagrangianMoment hv hL)
  ext i; rw [primToHat_def]
  simp only [spatialPart_mkVec4, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vContractK_apply,
    spatialPart_apply]
  congr 1; exact Finset.sum_congr rfl fun j _ => by rw [← hMeq]

/-- Realizability preservation and uniform lower bound on $\mathscr{J}$ for the modified
Richardson update `momentConvMap` with the algebraic Minerbo closure (Remark 3). -/
theorem momentConvMap_realizable_and_lower_bound {v : Vec3} (hv : ‖v‖ < 1)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ (1 + ‖v‖)⁻¹)
    {Uhat M : MomentPair} (hU_real : IsRealizable Uhat) (hU_lag : IsLagrangianMoment v Uhat)
    (hM_real : IsRealizable M) (hM_lag : IsLagrangianMoment v M) :
    let M' := momentConvMap v (algebraicPressureTensor v) lam Uhat M
    IsRealizable M' ∧ IsLagrangianMoment v M' ∧ (lam / lorentzW v) * Uhat.1 ≤ M'.1 := by
  dsimp only; rw [isRealizable_iff_expanded] at hU_real hM_real ⊢
  set M' := momentConvMap v (algebraicPressureTensor v) lam Uhat M
  set W := lorentzW v; have hWpos : 0 < W := lorentzW_pos hv; have hWne : W ≠ 0 := ne_of_gt hWpos
  set Hsp := spatialPart M.2
  have hMH : Real.sqrt (lagNormSq v Hsp) ≤ M.1 := by
    rw [← minkowskiNormSq_eq_lagNormSq hv hM_lag]; exact hM_real.2.2
  have hUH : Real.sqrt (lagNormSq v (spatialPart Uhat.2)) ≤ Uhat.1 := by
    rw [← minkowskiNormSq_eq_lagNormSq hv hU_lag]; exact hU_real.2.2
  have hJnew : M'.1 = ((1 - lam) * M.1 - (lam / W) * ⟪v, Hsp⟫) + (lam / W) * Uhat.1 := by
    dsimp only [M']; rw [momentConvMap_def, primToHat_def]; dsimp only [W, Hsp]
    have hWne' : lorentzW v ≠ 0 := hWne; field_simp [hWne']; ring
  have hHnew : spatialPart M'.2 =
      ((1 - lam) • Hsp - (lam / W) • vContractK v M.1 Hsp) + (lam / W) • spatialPart Uhat.2 := by
    dsimp only [M']; rw [momentConvMap_def]; dsimp only
    rw [spatialPart_mkVec4, spatialPart_primToHat_algebraic hv hM_lag, smul_sub, smul_add,
      smul_smul, div_mul_cancel₀ _ hWne, sub_smul, one_smul]; abel
  have hM'_lag : IsLagrangianMoment v M' := by
    dsimp only [M']; rw [momentConvMap_def]; dsimp only; exact isLagrangianMoment_liftLag hv _ _
  have ⟨hJw0, hHw_le⟩ := vContractK_worst_step_realizable hv hM_real.1 hMH
  have h1mt : 0 ≤ 1 - lam * (1 + ‖v‖) := by
    have h1v : 0 < 1 + ‖v‖ := by linarith [norm_nonneg v]
    have hmul := mul_le_mul_of_nonneg_right hlam1 (le_of_lt h1v)
    rw [inv_mul_cancel₀ (ne_of_gt h1v)] at hmul; linarith
  have hM1J_eq : (1 - lam) * M.1 - (lam / W) * ⟪v, Hsp⟫ =
      (1 - lam * (1 + ‖v‖)) * M.1 + lam * (‖v‖ * M.1 - W⁻¹ * ⟪v, Hsp⟫) := by
    rw [div_eq_mul_inv]; ring
  have hM1H_eq : (1 - lam) • Hsp - (lam / W) • vContractK v M.1 Hsp =
      (1 - lam * (1 + ‖v‖)) • Hsp + lam • (‖v‖ • Hsp - W⁻¹ • vContractK v M.1 Hsp) := by
    rw [show 1 - lam = (1 - lam * (1 + ‖v‖)) + lam * ‖v‖ by ring,
      add_smul, smul_sub, smul_smul, smul_smul, div_eq_mul_inv]; abel
  have hM1_cone : Real.sqrt (lagNormSq v ((1 - lam) • Hsp - (lam / W) • vContractK v M.1 Hsp)) ≤
      (1 - lam) * M.1 - (lam / W) * ⟪v, Hsp⟫ := by
    rw [hM1H_eq, hM1J_eq]
    calc _ ≤ Real.sqrt (lagNormSq v ((1 - lam * (1 + ‖v‖)) • Hsp)) +
            Real.sqrt (lagNormSq v (lam • (‖v‖ • Hsp - W⁻¹ • vContractK v M.1 Hsp))) :=
          sqrt_lagNormSq_add_le hv _ _
      _ = _ := by rw [sqrt_lagNormSq_smul v h1mt, sqrt_lagNormSq_smul v (le_of_lt hlam0)]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hMH h1mt)
          (mul_le_mul_of_nonneg_left hHw_le (le_of_lt hlam0))
  have hM'_lb : (lam / W) * Uhat.1 ≤ M'.1 := by
    rw [hJnew, hM1J_eq]
    linarith [mul_nonneg h1mt (le_of_lt hM_real.1), mul_nonneg (le_of_lt hlam0) hJw0]
  have hM'_cone : Real.sqrt (minkowskiNormSq M'.2) ≤ M'.1 := by
    rw [minkowskiNormSq_eq_lagNormSq hv hM'_lag, hHnew, hJnew]
    have hlW : 0 ≤ lam / W := div_nonneg (le_of_lt hlam0) (le_of_lt hWpos)
    calc _ ≤ Real.sqrt (lagNormSq v ((1 - lam) • Hsp - (lam / W) • vContractK v M.1 Hsp)) +
            Real.sqrt (lagNormSq v ((lam / W) • spatialPart Uhat.2)) := sqrt_lagNormSq_add_le hv _ _
      _ = _ := by rw [sqrt_lagNormSq_smul v hlW]
      _ ≤ _ := add_le_add hM1_cone (mul_le_mul_of_nonneg_left hUH hlW)
  exact ⟨⟨lt_of_lt_of_le (mul_pos (div_pos hlam0 hWpos) hU_real.1) hM'_lb,
    minkowskiNormSq_nonneg_of_isLagrangianMoment hv hM'_lag, hM'_cone⟩, hM'_lag, hM'_lb⟩

/-- Reduced Euclidean-space representation of `momentConvMap` on `WithLp 2 (ℝ × Vec3)`. -/
def reducedConvMap (v : Vec3) (lam : ℝ) (Uhat : MomentPair)
    (p : WithLp 2 (ℝ × Vec3)) : WithLp 2 (ℝ × Vec3) :=
  let M' := momentConvMap v (algebraicPressureTensor v) lam Uhat (p.ofLp.1, liftLag v p.ofLp.2)
  WithLp.toLp 2 (M'.1, spatialPart M'.2)
lemma reducedConvMap_def : reducedConvMap = fun v lam Uhat p =>
    let M' := momentConvMap v (algebraicPressureTensor v) lam Uhat (p.ofLp.1, liftLag v p.ofLp.2)
    WithLp.toLp 2 (M'.1, spatialPart M'.2) := by rfl

/-- Closed invariant subset of the realizable Lagrangian cone bounded away from $\mathscr{J} = 0$
by $\delta > 0$, inside `WithLp 2 (ℝ × Vec3)`. -/
def realizableSubcone (v : Vec3) (δ : ℝ) : Set (WithLp 2 (ℝ × Vec3)) :=
  {p | δ ≤ p.ofLp.1 ∧ Real.sqrt (lagNormSq v p.ofLp.2) ≤ p.ofLp.1}
lemma realizableSubcone_def : realizableSubcone = fun v δ =>
    {p : WithLp 2 (ℝ × Vec3) |
      δ ≤ p.ofLp.1 ∧ Real.sqrt (lagNormSq v p.ofLp.2) ≤ p.ofLp.1} := by rfl

private lemma isRealizable_of_subcone {v : Vec3} (hv : ‖v‖ < 1) {δ : ℝ} (hδ : 0 < δ)
    {p : WithLp 2 (ℝ × Vec3)} (hp : p ∈ realizableSubcone v δ) :
    IsRealizable (p.ofLp.1, liftLag v p.ofLp.2) :=
  isRealizable_iff_expanded.mpr ⟨lt_of_lt_of_le hδ hp.1,
    by rw [minkowskiNormSq_liftLag]; exact lagNormSq_nonneg hv p.ofLp.2,
    by rw [minkowskiNormSq_liftLag]; exact hp.2⟩
private lemma withLp2_norm_eq (p : WithLp 2 (ℝ × Vec3)) :
    ‖p‖ = Real.sqrt (p.ofLp.1 ^ 2 + ‖p.ofLp.2‖ ^ 2) := by
  rw [WithLp.prod_norm_eq_add (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs]
  rw [← Real.sqrt_eq_rpow, Real.rpow_two, Real.rpow_two, sq_abs]; rfl
lemma isClosed_realizableSubcone (v : Vec3) (δ : ℝ) : IsClosed (realizableSubcone v δ) := by
  have hof : Continuous (WithLp.ofLp : WithLp 2 (ℝ × Vec3) → ℝ × Vec3) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Vec3).continuous
  have h1 : Continuous (fun p : WithLp 2 (ℝ × Vec3) => p.ofLp.1) := continuous_fst.comp hof
  have hlag : Continuous (fun p : WithLp 2 (ℝ × Vec3) => Real.sqrt (lagNormSq v p.ofLp.2)) :=
    Real.continuous_sqrt.comp (((continuous_norm.pow 2).sub
      (((innerSL ℝ v).continuous).pow 2)).comp (continuous_snd.comp hof))
  exact (isClosed_le continuous_const h1).inter (isClosed_le hlag h1)

/-- Lipschitz inequality for `reducedConvMap` on the entire realizable Lagrangian cone
(Appendix B). -/
theorem norm_reducedConvMap_sub_le {v : Vec3} (hv : ‖v‖ < 1)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (Uhat : MomentPair)
    {p q : WithLp 2 (ℝ × Vec3)}
    (hpJ : 0 < p.ofLp.1) (hpH : Real.sqrt (lagNormSq v p.ofLp.2) ≤ p.ofLp.1)
    (hqJ : 0 < q.ofLp.1) (hqH : Real.sqrt (lagNormSq v q.ofLp.2) ≤ q.ofLp.1) :
    ‖reducedConvMap v lam Uhat p - reducedConvMap v lam Uhat q‖ ≤
      (1 - (lam / lorentzW v) * (lorentzW v - ltilde v)) * ‖p - q‖ := by
  set W := lorentzW v; have hWpos : 0 < W := lorentzW_pos hv; have hWne : W ≠ 0 := ne_of_gt hWpos
  set pert : WithLp 2 (ℝ × Vec3) := WithLp.toLp 2
    (⟪v, p.ofLp.2 - q.ofLp.2⟫, vContractK v p.ofLp.1 p.ofLp.2 - vContractK v q.ofLp.1 q.ofLp.2)
  have hdiff_eq : reducedConvMap v lam Uhat p - reducedConvMap v lam Uhat q =
      (1 - lam) • (p - q) - (lam / W) • pert := by
    have hM : ∀ r : WithLp 2 (ℝ × Vec3),
        (reducedConvMap v lam Uhat r).ofLp.1 =
          (1 - lam) * r.ofLp.1 - (lam / W) * ⟪v, r.ofLp.2⟫ + (lam / W) * Uhat.1 ∧
        (reducedConvMap v lam Uhat r).ofLp.2 =
          (1 - lam) • r.ofLp.2 - (lam / W) • vContractK v r.ofLp.1 r.ofLp.2 +
            (lam / W) • spatialPart Uhat.2 := fun r => by
      have hL := isLagrangianMoment_liftLag hv r.ofLp.1 r.ofLp.2
      refine ⟨by rw [reducedConvMap_def]; dsimp only; rw [momentConvMap_def, primToHat_def]
                 dsimp only [W]; rw [spatialPart_liftLag]
                 have hWne' : lorentzW v ≠ 0 := hWne; field_simp [hWne']; ring,
        by rw [reducedConvMap_def]; dsimp only; rw [momentConvMap_def]; dsimp only
           rw [spatialPart_mkVec4, spatialPart_primToHat_algebraic hv hL, spatialPart_liftLag,
             smul_sub, smul_add, smul_smul, div_mul_cancel₀ _ hWne, sub_smul, one_smul]; abel⟩
    apply WithLp.ofLp_injective 2; apply Prod.ext
    · simp only [pert, WithLp.ofLp_sub, WithLp.ofLp_smul, Prod.fst_sub, Prod.smul_fst,
        smul_eq_mul, (hM p).1, (hM q).1, inner_sub_right]; ring
    · simp only [pert, WithLp.ofLp_sub, WithLp.ofLp_smul, Prod.snd_sub, Prod.smul_snd,
        (hM p).2, (hM q).2, smul_sub]; abel
  rw [hdiff_eq]
  have htri : ‖(1 - lam) • (p - q) - (lam / W) • pert‖ ≤
      (1 - lam) * ‖p - q‖ + (lam / W) * ‖pert‖ := by
    have h1 := norm_sub_le ((1 - lam) • (p - q)) ((lam / W) • pert)
    rwa [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by linarith : 0 ≤ 1 - lam), abs_of_pos (div_pos hlam0 hWpos)] at h1
  have hpert_norm : ‖pert‖ ≤ ltilde v * ‖p - q‖ := by
    rw [withLp2_norm_eq, withLp2_norm_eq]
    simpa only [pert, WithLp.ofLp_toLp, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub] using
      appendix_bound_target hv hpJ hpH hqJ hqH
  linarith [add_le_add_left (mul_le_mul_of_nonneg_left hpert_norm
    (div_nonneg (le_of_lt hlam0) (le_of_lt hWpos))) ((1 - lam) * ‖p - q‖),
    show (1 - lam) * ‖p - q‖ + (lam / W) * (ltilde v * ‖p - q‖) =
      (1 - (lam / W) * (W - ltilde v)) * ‖p - q‖ by field_simp [hWne]; ring]

/-- Restriction of `reducedConvMap` to the closed invariant subcone `realizableSubcone v δ`. -/
def restrictedConvMap {v : Vec3} (hv : ‖v‖ < 1) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ (1 + ‖v‖)⁻¹) {Uhat : MomentPair}
    (hU_real : IsRealizable Uhat) (hU_lag : IsLagrangianMoment v Uhat)
    {δ : ℝ} (hδ0 : 0 < δ) (hδU : δ ≤ (lam / lorentzW v) * Uhat.1)
    (x : realizableSubcone v δ) : realizableSubcone v δ :=
  ⟨reducedConvMap v lam Uhat x.1, by
    have ⟨hR', hL', hlb⟩ := momentConvMap_realizable_and_lower_bound hv hlam0 hlam1 hU_real hU_lag
      (isRealizable_of_subcone hv hδ0 x.2) (isLagrangianMoment_liftLag hv x.1.ofLp.1 x.1.ofLp.2)
    refine ⟨le_trans hδU hlb, ?_⟩
    rw [reducedConvMap_def]; dsimp only; rw [← minkowskiNormSq_eq_lagNormSq hv hL']
    exact (isRealizable_iff_expanded.mp hR').2.2⟩

/-- Contraction mapping theorem on the closed invariant subcone `realizableSubcone v δ`
with Lipschitz factor $K = 1 - \frac{\lambda}{W}(W - \widetilde{L}(v)) < 1$ for
$\|v\|_2 < 0.221075$ and $0 < \lambda \le (1 + \|v\|_2)^{-1}$. -/
theorem momentConvMap_contraction {v : Vec3} (hv : ‖v‖ < 221075 / 1000000)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ (1 + ‖v‖)⁻¹)
    {Uhat : MomentPair} (hU_real : IsRealizable Uhat) (hU_lag : IsLagrangianMoment v Uhat)
    {δ : ℝ} (hδ0 : 0 < δ) (hδU : δ ≤ (lam / lorentzW v) * Uhat.1) :
    let Kval : ℝ := 1 - (lam / lorentzW v) * (lorentzW v - ltilde v)
    have hK0 : 0 ≤ Kval := by
      have hv1 : ‖v‖ < 1 := by linarith
      have hWpos : 0 < lorentzW v := lorentzW_pos hv1
      have hlam_le1 : lam ≤ 1 :=
        le_trans hlam1 (inv_le_one_of_one_le₀ (by linarith [norm_nonneg v]))
      have hlt0 : 0 ≤ ltilde v := ltilde_nonneg v
      rw [show Kval = (1 - lam) + (lam / lorentzW v) * ltilde v by
        dsimp [Kval]; field_simp [ne_of_gt hWpos]; ring]; positivity
    ContractingWith ⟨Kval, hK0⟩
      (restrictedConvMap (by linarith : ‖v‖ < 1) hlam0 hlam1 hU_real hU_lag hδ0 hδU) := by
  intro Kval hK0; have hv1 : ‖v‖ < 1 := by linarith
  have hWpos : 0 < lorentzW v := lorentzW_pos hv1
  have hlam_le1 : lam ≤ 1 := le_trans hlam1 (inv_le_one_of_one_le₀ (by linarith [norm_nonneg v]))
  have hKlt1 : (⟨Kval, hK0⟩ : ℝ≥0) < 1 := by
    change Kval < 1; dsimp [Kval]
    linarith [mul_pos (div_pos hlam0 hWpos) (sub_pos.mpr (ltilde_lt_lorentzW hv))]
  refine ⟨hKlt1, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  change dist (reducedConvMap v lam Uhat x.1) (reducedConvMap v lam Uhat y.1) ≤ Kval * dist x.1 y.1
  rw [dist_eq_norm, dist_eq_norm]
  exact norm_reducedConvMap_sub_le hv1 hlam0 hlam_le1 Uhat
    (lt_of_lt_of_le hδ0 x.2.1) x.2.2 (lt_of_lt_of_le hδ0 y.2.1) y.2.2

private lemma momentConvMap_fixed_iff_primToHat {v : Vec3} (hv : ‖v‖ < 1)
    {lam : ℝ} (hlam : lam ≠ 0) {Uhat M : MomentPair}
    (hU_lag : IsLagrangianMoment v Uhat) (hM_lag : IsLagrangianMoment v M) :
    momentConvMap v (algebraicPressureTensor v) lam Uhat M = M ↔
      primToHat v (algebraicPressureTensor v M) M = Uhat := by
  have hlamW : lam / lorentzW v ≠ 0 := div_ne_zero hlam (ne_of_gt (lorentzW_pos hv))
  refine ⟨fun hfix => ?_, fun heq => ?_⟩
  · have h1 := congrArg Prod.fst hfix
    have h2 := congrArg (fun P : MomentPair => spatialPart P.2) hfix
    rw [momentConvMap_def] at h1 h2; dsimp only at h1 h2; rw [spatialPart_mkVec4] at h2
    have hJ : (primToHat v (algebraicPressureTensor v M) M).1 = Uhat.1 :=
      sub_eq_zero.mp ((mul_eq_zero.mp (by linarith)).resolve_left hlamW)
    have hH : spatialPart (primToHat v (algebraicPressureTensor v M) M).2 =
        spatialPart Uhat.2 := by
      have hsub := sub_eq_zero.mpr h2; rw [sub_sub_cancel_left, neg_eq_zero] at hsub
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left hlamW)
    have hP_lag : IsLagrangianMoment v (primToHat v (algebraicPressureTensor v M) M) := by
      rw [primToHat_def]; dsimp only; exact isLagrangianMoment_liftLag hv _ _
    exact Prod.ext hJ (by rw [eq_liftLag_of_isLagrangianMoment hv hP_lag,
      eq_liftLag_of_isLagrangianMoment hv hU_lag, hH])
  · rw [momentConvMap_def]; dsimp only
    rw [heq, sub_self, mul_zero, sub_zero, sub_self, smul_zero, sub_zero]
    exact Prod.ext rfl (eq_liftLag_of_isLagrangianMoment hv hM_lag).symm
private lemma reducedConvMap_fixed_to_primToHat {v : Vec3} (hv : ‖v‖ < 1)
    {lam : ℝ} (hlam : lam ≠ 0) {Uhat : MomentPair} (hU_lag : IsLagrangianMoment v Uhat)
    {p : WithLp 2 (ℝ × Vec3)} (hfp : reducedConvMap v lam Uhat p = p) :
    let M : MomentPair := (p.ofLp.1, liftLag v p.ofLp.2)
    primToHat v (algebraicPressureTensor v M) M = Uhat := by
  dsimp only; set M : MomentPair := (p.ofLp.1, liftLag v p.ofLp.2)
  have h1 := congrArg (fun q : WithLp 2 (ℝ × Vec3) => q.ofLp.1) hfp
  have h2 := congrArg (fun q : WithLp 2 (ℝ × Vec3) => q.ofLp.2) hfp
  rw [reducedConvMap_def] at h1 h2; dsimp only at h1 h2
  have hL' : IsLagrangianMoment v (momentConvMap v (algebraicPressureTensor v) lam Uhat M) := by
    rw [momentConvMap_def]; dsimp only; exact isLagrangianMoment_liftLag hv _ _
  exact (momentConvMap_fixed_iff_primToHat hv hlam hU_lag
    (isLagrangianMoment_liftLag hv p.ofLp.1 p.ofLp.2)).mp
    (Prod.ext h1 (by rw [eq_liftLag_of_isLagrangianMoment hv hL', h2]))
private lemma iterate_momentConvMap_eq_reduced {v : Vec3} (hv : ‖v‖ < 1)
    (lam : ℝ) (Uhat : MomentPair) {M₀ : MomentPair} (hM₀ : IsLagrangianMoment v M₀) :
    ∀ k : ℕ, (momentConvMap v (algebraicPressureTensor v) lam Uhat)^[k] M₀ =
      (((reducedConvMap v lam Uhat)^[k] (WithLp.toLp 2 (M₀.1, spatialPart M₀.2))).ofLp.1,
       liftLag v (((reducedConvMap v lam Uhat)^[k]
         (WithLp.toLp 2 (M₀.1, spatialPart M₀.2))).ofLp.2)) := fun k => by
  induction k with
  | zero => exact Prod.ext rfl (eq_liftLag_of_isLagrangianMoment hv hM₀)
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, reducedConvMap_def]
    dsimp only
    exact Prod.ext rfl (eq_liftLag_of_isLagrangianMoment hv (by
      rw [momentConvMap_def]; dsimp only; exact isLagrangianMoment_liftLag hv _ _))

/-- Convergence and uniqueness theorem for the conserved-to-primitive modified Richardson
iteration (Appendix B and Remark 3): for $\|v\|_2 < 0.221075$, $0 < \lambda \le (1 + \|v\|_2)^{-1}$,
and any realizable Lagrangian hat moment $\widehat{\mathbf{U}}$, there exists a unique realizable
Lagrangian solution $\mathbf{M}^* \in \mathcal{R}$ of the nonlinear moment conversion system, and
starting from any realizable Lagrangian initial guess $\mathbf{M}^{[0]}$, every Picard iterate
remains realizable and Lagrangian and converges to $\mathbf{M}^*$. -/
theorem momentConv_converges_unique {v : Vec3} (hv : ‖v‖ < 221075 / 1000000)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ (1 + ‖v‖)⁻¹)
    {Uhat : MomentPair} (hU_real : IsRealizable Uhat) (hU_lag : IsLagrangianMoment v Uhat) :
    ∃! Mstar : MomentPair,
      IsRealizable Mstar ∧ IsLagrangianMoment v Mstar ∧
        primToHat v (algebraicPressureTensor v Mstar) Mstar = Uhat ∧
      ∀ M₀ : MomentPair, IsRealizable M₀ → IsLagrangianMoment v M₀ →
        (∀ k : ℕ,
          IsRealizable ((momentConvMap v (algebraicPressureTensor v) lam Uhat)^[k] M₀) ∧
          IsLagrangianMoment v ((momentConvMap v (algebraicPressureTensor v) lam Uhat)^[k] M₀)) ∧
        Filter.Tendsto
          (fun k : ℕ => (momentConvMap v (algebraicPressureTensor v) lam Uhat)^[k] M₀)
          Filter.atTop (nhds Mstar) := by
  have hv1 : ‖v‖ < 1 := by linarith
  have hWpos : 0 < lorentzW v := lorentzW_pos hv1
  have hlam_le1 : lam ≤ 1 := le_trans hlam1 (inv_le_one_of_one_le₀ (by linarith [norm_nonneg v]))
  have hU_r := isRealizable_iff_expanded.mp hU_real
  set δ0 : ℝ := (lam / lorentzW v) * Uhat.1
  have hδ0_pos : 0 < δ0 := mul_pos (div_pos hlam0 hWpos) hU_r.1
  have : CompleteSpace (realizableSubcone v δ0) :=
    (isClosed_realizableSubcone v δ0).completeSpace_coe
  have hinit_mem : WithLp.toLp 2 (Uhat.1 / lorentzW v, (lorentzW v)⁻¹ • spatialPart Uhat.2) ∈
      realizableSubcone v δ0 := ⟨by
    dsimp [δ0]
    have := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hlam_le1 (le_of_lt hWpos)) (le_of_lt hU_r.1)
    linarith [show 1 / lorentzW v * Uhat.1 = Uhat.1 / lorentzW v by ring], by
    rw [sqrt_lagNormSq_smul v (inv_nonneg.mpr (le_of_lt hWpos)),
      ← minkowskiNormSq_eq_lagNormSq hv1 hU_lag, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hU_r.2.2 (inv_nonneg.mpr (le_of_lt hWpos))⟩
  have : Nonempty (realizableSubcone v δ0) := ⟨⟨_, hinit_mem⟩⟩
  have hcontr := momentConvMap_contraction hv hlam0 hlam1 hU_real hU_lag hδ0_pos (le_refl δ0)
  set pstar_sub := ContractingWith.fixedPoint _ hcontr; set pstar := pstar_sub.1
  set Mstar : MomentPair := (pstar.ofLp.1, liftLag v pstar.ofLp.2)
  have hfp_sub : reducedConvMap v lam Uhat pstar = pstar :=
    congrArg Subtype.val (ContractingWith.fixedPoint_isFixedPt hcontr)
  have huniq : ∀ M : MomentPair, IsRealizable M → IsLagrangianMoment v M →
      primToHat v (algebraicPressureTensor v M) M = Uhat → M = Mstar := fun M hMR hML hMsol => by
    have hMR' := isRealizable_iff_expanded.mp hMR
    have hMfix := (momentConvMap_fixed_iff_primToHat hv1 (ne_of_gt hlam0) hU_lag hML).mpr hMsol
    set pM : WithLp 2 (ℝ × Vec3) := WithLp.toLp 2 (M.1, spatialPart M.2)
    have hpM_fix : reducedConvMap v lam Uhat pM = pM := by
      apply WithLp.ofLp_injective 2
      have hMeq : (pM.ofLp.1, liftLag v pM.ofLp.2) = M :=
        Prod.ext rfl (eq_liftLag_of_isLagrangianMoment hv1 hML).symm
      rw [reducedConvMap_def]; dsimp only; rw [hMeq, hMfix]
    have hlip := norm_reducedConvMap_sub_le hv1 hlam0 hlam_le1 Uhat (p := pM) (q := pstar)
      hMR'.1 (by dsimp [pM]; rw [← minkowskiNormSq_eq_lagNormSq hv1 hML]; exact hMR'.2.2)
      (lt_of_lt_of_le hδ0_pos pstar_sub.2.1) pstar_sub.2.2
    rw [hpM_fix, hfp_sub] at hlip
    have hKlt1 : 1 - (lam / lorentzW v) * (lorentzW v - ltilde v) < 1 := by
      linarith [mul_pos (div_pos hlam0 hWpos) (sub_pos.mpr (ltilde_lt_lorentzW hv))]
    have hpEq : pM = pstar :=
      sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (pM - pstar)]))
    have h1 := congrArg (fun q : WithLp 2 (ℝ × Vec3) => q.ofLp.1) hpEq
    have h2 := congrArg (fun q : WithLp 2 (ℝ × Vec3) => q.ofLp.2) hpEq
    dsimp only [pM] at h1 h2
    exact Prod.ext h1 (by rw [eq_liftLag_of_isLagrangianMoment hv1 hML, h2])
  refine ⟨Mstar, ⟨isRealizable_of_subcone hv1 hδ0_pos pstar_sub.2,
    isLagrangianMoment_liftLag hv1 _ _,
    reducedConvMap_fixed_to_primToHat hv1 (ne_of_gt hlam0) hU_lag hfp_sub, ?_⟩,
    fun M ⟨hMR, hML, hMsol, _⟩ => huniq M hMR hML hMsol⟩
  intro M₀ hM₀_real hM₀_lag
  have hM₀_r := isRealizable_iff_expanded.mp hM₀_real
  refine ⟨fun k => by
    induction k with
    | zero => exact ⟨hM₀_real, hM₀_lag⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have ⟨hR', hL', _⟩ :=
        momentConvMap_realizable_and_lower_bound hv1 hlam0 hlam1 hU_real hU_lag ih.1 ih.2
      exact ⟨hR', hL'⟩, ?_⟩
  set δ := min M₀.1 δ0
  have hδ_pos : 0 < δ := lt_min hM₀_r.1 hδ0_pos; have hδ_le : δ ≤ δ0 := min_le_right _ _
  have : CompleteSpace (realizableSubcone v δ) := (isClosed_realizableSubcone v δ).completeSpace_coe
  set p₀ : WithLp 2 (ℝ × Vec3) := WithLp.toLp 2 (M₀.1, spatialPart M₀.2)
  have hp₀_mem : p₀ ∈ realizableSubcone v δ := ⟨min_le_left _ _, by
    dsimp [p₀]; rw [← minkowskiNormSq_eq_lagNormSq hv1 hM₀_lag]; exact hM₀_r.2.2⟩
  have : Nonempty (realizableSubcone v δ) := ⟨⟨p₀, hp₀_mem⟩⟩
  have hcontr_δ := momentConvMap_contraction hv hlam0 hlam1 hU_real hU_lag hδ_pos hδ_le
  set pstar_δ := ContractingWith.fixedPoint _ hcontr_δ
  have hpstar_δ_eq : pstar_δ.1 = pstar := by
    have hMeq := huniq (pstar_δ.1.ofLp.1, liftLag v pstar_δ.1.ofLp.2)
      (isRealizable_of_subcone hv1 hδ_pos pstar_δ.2) (isLagrangianMoment_liftLag hv1 _ _)
      (reducedConvMap_fixed_to_primToHat hv1 (ne_of_gt hlam0) hU_lag
        (congrArg Subtype.val (ContractingWith.fixedPoint_isFixedPt hcontr_δ)))
    exact WithLp.ofLp_injective 2 (Prod.ext (by simpa [Mstar] using congrArg Prod.fst hMeq)
      (by simpa [Mstar] using congrArg (fun P : MomentPair => spatialPart P.2) hMeq))
  have htend_val : Filter.Tendsto (fun k : ℕ => (reducedConvMap v lam Uhat)^[k] p₀)
      Filter.atTop (nhds pstar) := by
    have hval : ∀ k : ℕ,
        (((restrictedConvMap hv1 hlam0 hlam1 hU_real hU_lag hδ_pos hδ_le)^[k]
          ⟨p₀, hp₀_mem⟩) : WithLp 2 (ℝ × Vec3)) = (reducedConvMap v lam Uhat)^[k] p₀ := fun k => by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        change reducedConvMap v lam Uhat _ = _; rw [ih]
    have hc := (continuous_subtype_val.tendsto pstar_δ).comp
      (ContractingWith.tendsto_iterate_fixedPoint hcontr_δ ⟨p₀, hp₀_mem⟩)
    rw [hpstar_δ_eq] at hc; exact hc.congr hval
  have hcont_lift : Continuous (fun q : WithLp 2 (ℝ × Vec3) => (q.ofLp.1, liftLag v q.ofLp.2)) := by
    have hof := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Vec3).continuous
    refine (continuous_fst.comp hof).prodMk (continuous_pi fun μ => Fin.cases ?_ ?_ μ)
    · simp only [liftLag_zero]; exact (innerSL ℝ v).continuous.comp (continuous_snd.comp hof)
    · intro i; simp only [liftLag_succ]
      exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp (continuous_snd.comp hof)
  exact ((hcont_lift.tendsto pstar).comp htend_val).congr
    fun k => (iterate_momentConvMap_eq_reduced hv1 lam Uhat hM₀_lag k).symm

/-- Specialization of `momentConv_converges_unique` to the default initial guess
$\mathbf{M}^{[0]} = \widehat{\mathbf{U}} / W$. -/
theorem momentConv_converges_from_initial_guess {v : Vec3} (hv : ‖v‖ < 221075 / 1000000)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ (1 + ‖v‖)⁻¹)
    {Uhat : MomentPair} (hU_real : IsRealizable Uhat) (hU_lag : IsLagrangianMoment v Uhat) :
    let M₀ : MomentPair := (Uhat.1 / lorentzW v, (1 / lorentzW v) • Uhat.2)
    ∃ Mstar : MomentPair,
      IsRealizable Mstar ∧ IsLagrangianMoment v Mstar ∧
        primToHat v (algebraicPressureTensor v Mstar) Mstar = Uhat ∧
        (∀ k : ℕ,
          IsRealizable ((momentConvMap v (algebraicPressureTensor v) lam Uhat)^[k] M₀) ∧
          IsLagrangianMoment v ((momentConvMap v (algebraicPressureTensor v) lam Uhat)^[k] M₀)) ∧
        Filter.Tendsto
          (fun k : ℕ => (momentConvMap v (algebraicPressureTensor v) lam Uhat)^[k] M₀)
          Filter.atTop (nhds Mstar) := by
  dsimp only; have hv1 : ‖v‖ < 1 := by linarith
  have hWpos : 0 < lorentzW v := lorentzW_pos hv1
  have hU_r := isRealizable_iff_expanded.mp hU_real
  set M₀ : MomentPair := (Uhat.1 / lorentzW v, (1 / lorentzW v) • Uhat.2)
  have hM₀_lag : IsLagrangianMoment v M₀ := by
    rw [isLagrangianMoment_iff hv1]; have h0 := (isLagrangianMoment_iff hv1).mp hU_lag
    simp only [M₀, Pi.smul_apply, smul_eq_mul, spatialPart_smul, inner_smul_right, h0]
  have hM₀_real : IsRealizable M₀ :=
    isRealizable_iff_expanded.mpr ⟨div_pos hU_r.1 hWpos,
      by rw [minkowskiNormSq_smul]; exact mul_nonneg (sq_nonneg _) hU_r.2.1,
      by dsimp only [M₀]; rw [minkowskiNormSq_smul, Real.sqrt_mul (sq_nonneg _),
           Real.sqrt_sq (div_nonneg zero_le_one (le_of_lt hWpos)), one_div, div_eq_inv_mul]
         exact mul_le_mul_of_nonneg_left hU_r.2.2 (inv_nonneg.mpr (le_of_lt hWpos))⟩
  obtain ⟨Mstar, ⟨hR, hL, hsol, hconv⟩, _⟩ :=
    momentConv_converges_unique hv hlam0 hlam1 hU_real hU_lag
  exact ⟨Mstar, hR, hL, hsol, hconv M₀ hM₀_real hM₀_lag⟩

end
end
end Papers.arxiv_2501_06388
