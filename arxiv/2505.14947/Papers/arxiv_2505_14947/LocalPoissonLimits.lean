module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianhong Zhao, "A finite dimensional trace
   formula", arXiv:2505.14947 (v1), https://arxiv.org/abs/2505.14947. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2505_14947.Defs
public import Papers.arxiv_2505_14947.EigenvalueSpeed

import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.Analysis.Matrix.SimpleEigenvalue
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Local Zero-Free and Simple-Zero Abel–Poisson Limits

This module establishes the local analytic ingredients for passing to the `t → 1⁻` limit in the
Abel–Poisson regularized trace formula:

* uniform resolvent bounds on compact intervals avoiding zeros of `spectralDet U`, giving
  convergence to `0` (`tendsto_abelPoisson_integral_zero_of_no_zero`);
* the scalar change-of-variables circle Poisson limit (`tendsto_local_scalar_poisson_comp_theta`);
* the scalar simple-eigenvalue Dirac pullback limit
  (`exists_pos_tendsto_scalar_eigenvalue_poisson_simple_zero`) used for the middle eigenvalue sum
  in Theorem 2.2;
* the unitary rank-one splitting and local simple-zero Abel–Poisson limit
  (`exists_pos_tendsto_abelPoisson_integral_simple_zero`).

## Main declarations

* `Papers.«arxiv-2505.14947».tendsto_abelPoisson_integral_zero_of_no_zero`
* `Papers.«arxiv-2505.14947».tendsto_local_scalar_poisson_comp_theta`
* `Papers.«arxiv-2505.14947».exists_pos_tendsto_scalar_eigenvalue_poisson_simple_zero`
* `Papers.«arxiv-2505.14947».exists_pos_tendsto_abelPoisson_integral_simple_zero`

## Source correspondence

* `document.tex` (`arXiv:2505.14947v1`):
  Section 2, Proof of Theorem 2.2 and Theorem 2.4 (lines 151–171, 193–200).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Real Set Topology
open scoped ContDiff InnerProductSpace Matrix

namespace Papers.arxiv_2505_14947

/-! ### Uniform Resolvent Bound and Zero-Free Decay -/

section UniformResolventBounds

open scoped Matrix.Norms.L2Operator

private def matrixPiToL2CLM {n : Type*} [Fintype n] [DecidableEq n] :
    (n → n → ℂ) →L[ℝ] Matrix n n ℂ :=
  LinearMap.mkContinuous
    ({ toFun := fun M i j ↦ M i j, map_add' := fun _ _ ↦ rfl,
       map_smul' := fun _ _ ↦ rfl } : (n → n → ℂ) →ₗ[ℝ] Matrix n n ℂ)
    (Fintype.card n : ℝ) fun M ↦ Matrix.l2_opNorm_le_card_mul_of_entry_le (norm_nonneg M)
      fun i j ↦ (norm_le_pi_norm (M i) j).trans (norm_le_pi_norm M i)

private lemma l2_opNorm_unitary_le_one {n : Type*} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) : ‖U‖ ≤ 1 := by
  have hstar : ‖Uᴴ * U‖ = ‖U‖ * ‖U‖ := Matrix.l2_opNorm_conjTranspose_mul_self U
  have hone : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU
  rw [hone] at hstar
  have hsq : ‖U‖ ^ 2 ≤ 1 := by rw [sq, ← hstar]; exact Matrix.l2_opNorm_one_le
  nlinarith [norm_nonneg U]

private lemma one_sub_smul_inv_uniform_bound_l2 {n : Type*} [Fintype n] [DecidableEq n]
    {U : ℝ → Matrix n n ℂ} {a b : ℝ} (hab : a ≤ b)
    (hUc : ContinuousOn U (Set.Icc a b))
    (hU : ∀ k ∈ Set.Icc a b, U k ∈ Matrix.unitaryGroup n ℂ)
    (hdet : ∀ k ∈ Set.Icc a b, (1 - U k).det ≠ 0) :
    ∃ η ∈ Set.Ioo (0 : ℝ) 1, ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ Set.Ico (1 - η) 1, ∀ k ∈ Set.Icc a b,
        (∀ i j : n, ‖((1 - (t : ℂ) • U k)⁻¹) i j‖ ≤ C) ∧
        (∀ i j : n, ‖((1 - (t : ℂ) • (U k)ᴴ)⁻¹) i j‖ ≤ C) := by
  have hinv_cont : ContinuousOn (fun k : ℝ ↦ (1 - U k)⁻¹) (Set.Icc a b) := by
    have heq : (fun k : ℝ ↦ (1 - U k)⁻¹) =
        fun k ↦ ((1 - U k).det)⁻¹ • (1 - U k).adjugate := funext fun k ↦ by
      rw [Matrix.inv_def, Ring.inverse_eq_inv]
    rw [heq]
    rw [continuousOn_iff_continuous_domRestrict] at hUc ⊢
    have h1U : Continuous (fun k : Set.Icc a b ↦ (1 : Matrix n n ℂ) - U k.1) :=
      continuous_const.sub hUc
    have hdet_c : Continuous (fun k : Set.Icc a b ↦ ((1 - U k.1).det)⁻¹) :=
      h1U.matrix_det.inv₀ fun k ↦ hdet k.1 k.2
    have hadj_c : Continuous (fun k : Set.Icc a b ↦ (1 - U k.1).adjugate) :=
      h1U.matrix_adjugate
    exact hdet_c.smul ((matrixPiToL2CLM (n := n)).continuous.comp hadj_c)
  obtain ⟨k_max, -, hk_max⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab⟩ hinv_cont.norm
  let M₀ : ℝ := max 1 ‖(1 - U k_max)⁻¹‖
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hinv_le : ∀ k ∈ Set.Icc a b, ‖(1 - U k)⁻¹‖ ≤ M₀ := fun k hk ↦
    (hk_max hk).trans (le_max_right _ _)
  let η : ℝ := (2 * M₀)⁻¹
  refine ⟨η, ⟨by positivity, by
    rw [inv_lt_one₀ (by positivity)]; linarith [le_max_left 1 ‖(1 - U k_max)⁻¹‖]⟩,
    2 * M₀, by positivity, fun t ht k hk ↦ ?_⟩
  let X : Matrix n n ℂ := ((t : ℂ) - 1) • ((1 - U k)⁻¹ * U k)
  have hX_norm : ‖X‖ ≤ 1 / 2 := by
    have h1t_le : ‖(t : ℂ) - 1‖ ≤ η := by
      have h1t : (t : ℂ) - 1 = ((t - 1 : ℝ) : ℂ) := by push_cast; ring
      rw [h1t, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr ht.2)]
      linarith [ht.1]
    calc ‖X‖ = ‖(t : ℂ) - 1‖ * ‖(1 - U k)⁻¹ * U k‖ := norm_smul _ _
      _ ≤ η * (M₀ * 1) := mul_le_mul h1t_le
        ((norm_mul_le _ _).trans (mul_le_mul (hinv_le k hk) (l2_opNorm_unitary_le_one (hU k hk))
          (norm_nonneg _) (by positivity))) (norm_nonneg _) (by positivity)
      _ = 1 / 2 := by dsimp [η]; field_simp [hM₀_pos.ne']
  have hX_pow : ∀ m : ℕ, ‖X ^ m‖ ≤ (1 / 2 : ℝ) ^ m := fun m ↦ by
    induction m with
    | zero => simpa only [pow_zero] using Matrix.l2_opNorm_one_le
    | succ m ih =>
      rw [pow_succ, pow_succ]
      exact (norm_mul_le _ _).trans (mul_le_mul ih hX_norm (norm_nonneg _) (by positivity))
  have hX_sum : Summable (fun m : ℕ ↦ X ^ m) :=
    Summable.of_norm_bounded (summable_geometric_of_lt_one (by norm_num) (by norm_num)) hX_pow
  have hSX_norm : ‖∑' m : ℕ, X ^ m‖ ≤ 2 := by
    have hge : Summable (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    calc ‖∑' m : ℕ, X ^ m‖ ≤ ∑' m : ℕ, ‖X ^ m‖ := norm_tsum_le_tsum_norm hX_sum.norm
      _ ≤ ∑' m : ℕ, (1 / 2 : ℝ) ^ m := hX_sum.norm.tsum_le_tsum hX_pow hge
      _ = 2 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have h1U_mul : (1 - U k) * (1 - U k)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet k hk))
  have hfac : (1 - U k) * (1 - X) = 1 - (t : ℂ) • U k := by
    calc (1 - U k) * (1 - X)
        = (1 - U k) - ((t : ℂ) - 1) • (((1 - U k) * (1 - U k)⁻¹) * U k) := by
          rw [mul_sub, mul_one]; simp only [X, Matrix.mul_smul, Matrix.mul_assoc]
      _ = (1 - U k) - ((t : ℂ) - 1) • U k := by rw [h1U_mul, Matrix.one_mul]
      _ = 1 - (t : ℂ) • U k := by rw [sub_smul, one_smul]; abel
  have hinv_eq : (1 - (t : ℂ) • U k)⁻¹ = (∑' m : ℕ, X ^ m) * (1 - U k)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [← hfac, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - X), hX_sum.one_sub_mul_tsum_pow,
      Matrix.one_mul, h1U_mul]
  have hbound_pos_l2 : ‖(1 - (t : ℂ) • U k)⁻¹‖ ≤ 2 * M₀ := by
    rw [hinv_eq]
    exact (norm_mul_le _ _).trans (mul_le_mul hSX_norm (hinv_le k hk) (norm_nonneg _) (by norm_num))
  have hinv_conj : (1 - (t : ℂ) • (U k)ᴴ)⁻¹ = ((1 - (t : ℂ) • U k)⁻¹)ᴴ := by
    rw [show (1 - (t : ℂ) • (U k)ᴴ) = (1 - (t : ℂ) • U k)ᴴ by
      simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one],
      Matrix.conjTranspose_nonsing_inv]
  exact ⟨fun i j ↦ (Matrix.norm_apply_le_l2_opNorm _ i j).trans hbound_pos_l2,
    fun i j ↦ (Matrix.norm_apply_le_l2_opNorm _ i j).trans
      (by rw [hinv_conj, Matrix.l2_opNorm_conjTranspose]; exact hbound_pos_l2)⟩

end UniformResolventBounds

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Uniform decay to `0` of the Abel–Poisson weighted trace integral on any compact interval
`[a, b]` free of zeros of `spectralDet U`. -/
theorem tendsto_abelPoisson_integral_zero_of_no_zero
    {U A : ℝ → Matrix n n ℂ} {g : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hUc : ContinuousOn U (Set.Icc a b))
    (hU : ∀ k ∈ Set.Icc a b, U k ∈ Matrix.unitaryGroup n ℂ)
    (hAc : ContinuousOn A (Set.Icc a b))
    (hg : ContinuousOn g (Set.Icc a b))
    (hno : ∀ k ∈ Set.Icc a b, spectralDet U k ≠ 0) :
    Tendsto (fun t : ℝ ↦ (1 / (2 * Real.pi : ℂ)) *
      ∫ k in a..b, (∑' m : ℤ, (t ^ m.natAbs : ℂ) * (U k ^ m * A k).trace) * g k)
      (𝓝[<] 1) (𝓝 0) := by
  have hdet1 : ∀ k ∈ Set.Icc a b, (1 - U k).det ≠ 0 := fun k hk ↦
    mt (spectralDet_eq_zero_iff_det_one_sub U k).mpr (hno k hk)
  obtain ⟨η, ⟨hη0, hη1⟩, C, hC0, hCbound⟩ := one_sub_smul_inv_uniform_bound_l2 hab hUc hU hdet1
  obtain ⟨MA, hMA⟩ := open scoped Matrix.Norms.Elementwise in
    isCompact_Icc.exists_bound_of_continuousOn hAc
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hMA0 : 0 ≤ MA := open scoped Matrix.Norms.Elementwise in
    (norm_nonneg (A a)).trans (hMA a ⟨le_rfl, hab⟩)
  let B_const : ℝ := ‖(1 / (2 * Real.pi : ℂ))‖ *
    ((Fintype.card n : ℝ) ^ 3 * C ^ 2 * (MA * Mg) * (b - a))
  have hlim0 : Tendsto (fun t : ℝ ↦ (1 - t ^ 2) * B_const) (𝓝[<] 1) (𝓝 0) := by
    simpa using ((by fun_prop : Continuous (fun t : ℝ ↦ (1 - t ^ 2) * B_const)).tendsto 1).mono_left
      nhdsWithin_le_nhds
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hlim0
  filter_upwards [Ico_mem_nhdsLT (show 1 - η < 1 by linarith)] with t ht
  have ht_abs : |t| < 1 := abs_lt.mpr ⟨by linarith [ht.1, hη1], ht.2⟩
  have h1t2_nn : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.2, ht.1, hη1]
  have hbound_k : ∀ k ∈ Set.Icc a b,
      ‖(∑' m : ℤ, (t ^ m.natAbs : ℂ) * (U k ^ m * A k).trace) * g k‖ ≤
        (1 - t ^ 2) * ((Fintype.card n : ℝ) ^ 3 * C ^ 2 * (MA * Mg)) := fun k hk ↦ by
    have hsum_m : Summable (fun m : ℤ ↦ (t ^ m.natAbs : ℂ) • U k ^ m) := by
      change Summable (fun m : ℤ ↦ fun i j : n ↦ ((t ^ m.natAbs : ℂ) • U k ^ m) i j)
      rw [Pi.summable]; intro i; rw [Pi.summable]; intro j
      refine Summable.of_norm_bounded (summable_abs_pow_natAbs ht_abs) fun m ↦ ?_
      simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_eq_abs]
      exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg t) m.natAbs)
        (entry_norm_bound_of_unitary (zpow_mem_unitaryGroup (hU k hk) m) i j)
    let trCLM : Matrix n n ℂ →L[ℂ] ℂ :=
      { toFun := fun M ↦ (M * A k).trace
        map_add' := fun M N ↦ by simp [add_mul, Matrix.trace_add]
        map_smul' := fun c M ↦ by simp [Matrix.trace_smul]
        cont := (continuous_id.matrix_mul continuous_const).matrix_trace }
    have htsum_eq : (∑' m : ℤ, (t ^ m.natAbs : ℂ) * (U k ^ m * A k).trace) =
        ((1 - t ^ 2 : ℝ) : ℂ) *
          (((1 - (t : ℂ) • U k)⁻¹ * (1 - (t : ℂ) • (U k)ᴴ)⁻¹ * A k).trace) := by
      have hmap_t := (hsum_m.hasSum.map trCLM trCLM.continuous).tsum_eq
      simp only [trCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        Function.comp_apply, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at hmap_t
      rw [hmap_t, abelPoisson_resolvent_eq (hU k hk) ht_abs, Matrix.smul_mul, Matrix.trace_smul,
        smul_eq_mul]
    rw [htsum_eq, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1t2_nn]
    obtain ⟨hinv1, hinv2⟩ := hCbound t ht k hk
    have hprod1 : ∀ r s : n,
        ‖((1 - (t : ℂ) • U k)⁻¹ * (1 - (t : ℂ) • (U k)ᴴ)⁻¹) r s‖ ≤
          (Fintype.card n : ℝ) * C ^ 2 := fun r s ↦ by
      rw [Matrix.mul_apply]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ l : n, ‖((1 - (t : ℂ) • U k)⁻¹) r l * ((1 - (t : ℂ) • (U k)ᴴ)⁻¹) l s‖
          ≤ ∑ _l : n, C * C := Finset.sum_le_sum fun l _ ↦ by
            rw [norm_mul]; exact mul_le_mul (hinv1 r l) (hinv2 l s) (norm_nonneg _) hC0
        _ = (Fintype.card n : ℝ) * C ^ 2 := by simp [sq, Finset.sum_const, nsmul_eq_mul]
    have hAentry : ∀ l i : n, ‖A k l i‖ ≤ MA := by
      open scoped Matrix.Norms.Elementwise in
      exact (Matrix.norm_le_iff hMA0).mp (hMA k hk)
    have htr_le : ‖((1 - (t : ℂ) • U k)⁻¹ * (1 - (t : ℂ) • (U k)ᴴ)⁻¹ * A k).trace‖ ≤
        (Fintype.card n : ℝ) ^ 3 * C ^ 2 * MA := by
      rw [Matrix.trace]; refine (norm_sum_le _ _).trans ?_
      calc ∑ i : n, ‖((1 - (t : ℂ) • U k)⁻¹ * (1 - (t : ℂ) • (U k)ᴴ)⁻¹ * A k) i i‖
          ≤ ∑ _i : n, (Fintype.card n : ℝ) ^ 2 * C ^ 2 * MA := Finset.sum_le_sum fun i _ ↦ by
            rw [Matrix.mul_apply]; refine (norm_sum_le _ _).trans ?_
            calc ∑ l : n, ‖((1 - (t : ℂ) • U k)⁻¹ * (1 - (t : ℂ) • (U k)ᴴ)⁻¹) i l * A k l i‖
                ≤ ∑ _l : n, ((Fintype.card n : ℝ) * C ^ 2) * MA := Finset.sum_le_sum fun l _ ↦ by
                  rw [norm_mul]
                  exact mul_le_mul (hprod1 i l) (hAentry l i) (norm_nonneg _) (by positivity)
              _ = (Fintype.card n : ℝ) ^ 2 * C ^ 2 * MA := by
                simp [sq, Finset.sum_const, nsmul_eq_mul]; ring
        _ = (Fintype.card n : ℝ) ^ 3 * C ^ 2 * MA := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
    calc (1 - t ^ 2) * ‖((1 - (t : ℂ) • U k)⁻¹ * (1 - (t : ℂ) • (U k)ᴴ)⁻¹ * A k).trace‖ * ‖g k‖
        ≤ (1 - t ^ 2) * ((Fintype.card n : ℝ) ^ 3 * C ^ 2 * MA) * Mg := by
          gcongr; exact hMg k hk
      _ = (1 - t ^ 2) * ((Fintype.card n : ℝ) ^ 3 * C ^ 2 * (MA * Mg)) := by ring
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (C := (1 - t ^ 2) * ((Fintype.card n : ℝ) ^ 3 * C ^ 2 * (MA * Mg)))
    (f := fun k ↦ (∑' m : ℤ, (t ^ m.natAbs : ℂ) * (U k ^ m * A k).trace) * g k)
    fun k hk ↦ hbound_k k (Set.uIcc_of_le hab ▸ Set.uIoc_subset_uIcc hk)
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hint_le
  rw [norm_mul]
  calc ‖(1 / (2 * Real.pi : ℂ))‖ *
        ‖∫ k in a..b, (∑' m : ℤ, (t ^ m.natAbs : ℂ) * (U k ^ m * A k).trace) * g k‖
      ≤ ‖(1 / (2 * Real.pi : ℂ))‖ *
          ((1 - t ^ 2) * ((Fintype.card n : ℝ) ^ 3 * C ^ 2 * (MA * Mg)) * (b - a)) := by gcongr
    _ = (1 - t ^ 2) * B_const := by dsimp [B_const]; ring

/-! ### Scalar Circle Poisson Limit and Eigenvalue Pullback -/

private def circlePoissonR (t u : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ((1 - t ^ 2) / ‖(t : ℂ) - Complex.exp (Complex.I * (u : ℂ))‖ ^ 2)

private lemma circlePoissonR_nonneg {t : ℝ} (ht : |t| < 1) (u : ℝ) : 0 ≤ circlePoissonR t u := by
  have h1t2 : 0 ≤ 1 - t ^ 2 := by nlinarith [abs_lt.mp ht]
  exact mul_nonneg (by positivity) (div_nonneg h1t2 (sq_nonneg _))

private lemma circlePoissonR_periodic (t : ℝ) :
    Function.Periodic (circlePoissonR t) (2 * Real.pi) := fun u ↦ by
  dsimp [circlePoissonR]
  have hexp : Complex.exp (Complex.I * ((u + 2 * Real.pi : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (u : ℂ)) := by
    push_cast; rw [mul_add, Complex.exp_add,
      show Complex.I * (2 * ↑Real.pi) = 2 * ↑Real.pi * Complex.I by ring,
      Complex.exp_two_pi_mul_I, mul_one]
  rw [hexp]

private lemma circlePoissonR_continuous (t : ℝ) (ht : |t| < 1) : Continuous (circlePoissonR t) := by
  have hne : ∀ u : ℝ, ‖(t : ℂ) - Complex.exp (Complex.I * (u : ℂ))‖ ^ 2 ≠ 0 := fun u ↦
    pow_ne_zero 2 fun h0 ↦ by
      have hnorm := congrArg norm (sub_eq_zero.mp (norm_eq_zero.mp h0))
      rw [Complex.norm_real, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
        Real.norm_eq_abs] at hnorm
      linarith [abs_lt.mp ht]
  exact continuous_const.mul (continuous_const.div (by fun_prop) hne)

private lemma norm_sub_exp_sq_eq (t u : ℝ) :
    ‖(t : ℂ) - Complex.exp (Complex.I * (u : ℂ))‖ ^ 2 = (1 - t) ^ 2 + 2 * t * (1 - Real.cos u) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re,
    Complex.sub_im, Complex.ofReal_im, zero_sub, mul_comm Complex.I,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  nlinarith [Real.cos_sq_add_sin_sq u, sq (t - Real.cos u), sq (-Real.sin u)]

private lemma integral_circlePoissonR_neg_pi_pi {t : ℝ} (ht : |t| < 1) :
    ∫ u in (-Real.pi)..Real.pi, circlePoissonR t u = 1 := by
  have hball : (t : ℂ) ∈ Metric.ball (0 : ℂ) |(1 : ℝ)| := by
    simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real] using ht
  have havg := TauCeti.circleAverage_poissonKernel (c := 0) (R := 1) hball
  rw [Real.circleAverage_def, smul_eq_mul] at havg
  have hfun : (fun θ : ℝ ↦ poissonKernel 0 (t : ℂ) (circleMap 0 1 θ)) =
      fun θ : ℝ ↦ ((2 * Real.pi) * circlePoissonR t θ) := funext fun θ ↦ by
    have hcm : circleMap 0 1 θ = Complex.exp (Complex.I * (θ : ℂ)) := by
      simp [circleMap, mul_comm Complex.I]
    have hexp_norm : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
      rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    rw [hcm, poissonKernel_def]
    simp only [sub_zero, hexp_norm, one_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      norm_sub_rev, circlePoissonR]
    field_simp [Real.pi_ne_zero]
  rw [hfun, intervalIntegral.integral_const_mul] at havg
  have h0_2pi : ∫ θ in (0 : ℝ)..(2 * Real.pi), circlePoissonR t θ = 1 := by
    calc ∫ θ in (0 : ℝ)..(2 * Real.pi), circlePoissonR t θ
        = (2 * Real.pi)⁻¹ * ((2 * Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            circlePoissonR t θ) := by field_simp [Real.pi_ne_zero]
      _ = 1 := havg
  have hper := (circlePoissonR_periodic t).intervalIntegral_add_eq (-Real.pi) 0
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hper
  exact hper.trans h0_2pi

private lemma tendsto_integral_circlePoissonR_of_Icc {α β : ℝ}
    (hα1 : -Real.pi ≤ α) (hα2 : α < 0) (hβ1 : 0 < β) (hβ2 : β ≤ Real.pi) :
    Tendsto (fun t : ℝ ↦ ∫ u in α..β, circlePoissonR t u) (𝓝[<] 1) (𝓝 1) := by
  let ρ : ℝ := min (-α) β
  have hρ_pos : 0 < ρ := lt_min (by linarith) hβ1
  have hcos_lt : Real.cos ρ < 1 := by
    simpa [Real.cos_zero] using
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hρ_pos.le, (min_le_right _ _).trans hβ2⟩
        hρ_pos
  have hgap_pos : 0 < 1 - Real.cos ρ := sub_pos.mpr hcos_lt
  have htail : ∀ c d : ℝ, -Real.pi ≤ c → c ≤ d → d ≤ Real.pi →
      (∀ u ∈ Set.Icc c d, ρ ≤ |u|) →
      Tendsto (fun t : ℝ ↦ ∫ u in c..d, circlePoissonR t u) (𝓝[<] 1) (𝓝 0) :=
    fun c d hc hcd hd hu_abs ↦ by
      let M_const : ℝ := (2 * Real.pi)⁻¹ * ((1 - Real.cos ρ)⁻¹ * (d - c))
      have hlim0 : Tendsto (fun t : ℝ ↦ (1 - t ^ 2) * M_const) (𝓝[<] 1) (𝓝 0) := by
        simpa using ((by fun_prop : Continuous (fun t : ℝ ↦ (1 - t ^ 2) * M_const)).tendsto
          1).mono_left nhdsWithin_le_nhds
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hlim0
      filter_upwards [Ico_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with t ht
      have ht_abs : |t| < 1 := abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩
      have h1t2_nn : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := d)
        (C := (1 - t ^ 2) * ((2 * Real.pi)⁻¹ * (1 - Real.cos ρ)⁻¹))
        (f := circlePoissonR t) fun u hu ↦ by
          have hu_icc : u ∈ Set.Icc c d := Set.uIcc_of_le hcd ▸ Set.uIoc_subset_uIcc hu
          have hcos_u : Real.cos u ≤ Real.cos ρ := by
            rw [← Real.cos_abs u]
            exact Real.cos_le_cos_of_nonneg_of_le_pi hρ_pos.le
              (abs_le.mpr ⟨by linarith [hc, hu_icc.1], by linarith [hd, hu_icc.2]⟩)
              (hu_abs u hu_icc)
          have hden_ge : 1 - Real.cos ρ ≤ ‖(t : ℂ) - Complex.exp (Complex.I * (u : ℂ))‖ ^ 2 := by
            rw [norm_sub_exp_sq_eq]
            have h1 : 1 - Real.cos ρ ≤ 2 * t * (1 - Real.cos u) := by nlinarith [ht.1]
            linarith [sq_nonneg (1 - t)]
          rw [Real.norm_of_nonneg (circlePoissonR_nonneg ht_abs u)]
          dsimp [circlePoissonR]
          calc (2 * Real.pi)⁻¹ * ((1 - t ^ 2) / ‖(t : ℂ) - Complex.exp (Complex.I * (u : ℂ))‖ ^ 2)
              ≤ (2 * Real.pi)⁻¹ * ((1 - t ^ 2) / (1 - Real.cos ρ)) := by gcongr
            _ = (1 - t ^ 2) * ((2 * Real.pi)⁻¹ * (1 - Real.cos ρ)⁻¹) := by
              rw [div_eq_mul_inv]; ring
      rw [abs_of_nonneg (sub_nonneg.mpr hcd)] at hint
      calc ‖∫ u in c..d, circlePoissonR t u‖
          ≤ (1 - t ^ 2) * ((2 * Real.pi)⁻¹ * (1 - Real.cos ρ)⁻¹) * (d - c) := hint
        _ = (1 - t ^ 2) * M_const := by dsimp [M_const]; ring
  have hleft := htail (-Real.pi) α le_rfl hα1 (by linarith) fun u hu ↦ by
    have : u ≤ α := hu.2; rw [abs_of_nonpos (by linarith)]
    exact (min_le_left (-α) β).trans (by linarith)
  have hright := htail β Real.pi (by linarith) hβ2 le_rfl fun u hu ↦ by
    have : β ≤ u := hu.1; rw [abs_of_nonneg (by linarith)]
    exact (min_le_right (-α) β).trans this
  have hsum : Tendsto (fun t : ℝ ↦
      1 - (∫ u in (-Real.pi)..α, circlePoissonR t u) - ∫ u in β..Real.pi, circlePoissonR t u)
      (𝓝[<] 1) (𝓝 (1 - 0 - 0)) := (tendsto_const_nhds.sub hleft).sub hright
  rw [sub_zero, sub_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with t ht
  have ht_abs : |t| < 1 := abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩
  have hcont := circlePoissonR_continuous t ht_abs
  have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable (-Real.pi) α) (hcont.intervalIntegrable α β)
  have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable (-Real.pi) β) (hcont.intervalIntegrable β Real.pi)
  rw [← h1, integral_circlePoissonR_neg_pi_pi ht_abs] at h2; linarith

private lemma integral_circlePoissonR_subinterval_le_one {t c d : ℝ} (ht : |t| < 1)
    (hc : -Real.pi ≤ c) (hd : d ≤ Real.pi) :
    ∫ u in c..d, circlePoissonR t u ≤ 1 := by
  have hcont := circlePoissonR_continuous t ht
  have h1 : 0 ≤ ∫ u in (-Real.pi)..c, circlePoissonR t u ∂volume :=
    intervalIntegral.integral_nonneg hc fun u _ ↦ circlePoissonR_nonneg ht u
  have h2 : 0 ≤ ∫ u in d..Real.pi, circlePoissonR t u ∂volume :=
    intervalIntegral.integral_nonneg hd fun u _ ↦ circlePoissonR_nonneg ht u
  have h3 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable (-Real.pi) c) (hcont.intervalIntegrable c d)
  have h4 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable (-Real.pi) d) (hcont.intervalIntegrable d Real.pi)
  rw [← h3, integral_circlePoissonR_neg_pi_pi ht] at h4; linarith

/-- Local change-of-variables circle Poisson limit: for a `C^1` monotone/antitone phase `θ`
crossing `0` cleanly at `k₀ ∈ (a, b)` with `|θ| ≤ π / 2` and `|θ'| ≥ c₀ > 0`, integrating
`circlePoissonR t (θ k) * h k` over `a..b` converges to `h k₀ / |θ' k₀|` as `t → 1⁻`. -/
theorem tendsto_local_scalar_poisson_comp_theta
    {θ θ' : ℝ → ℝ} {h : ℝ → ℂ} {a k₀ b c₀ : ℝ}
    (hak : a < k₀) (hkb : k₀ < b)
    (hθ_diff : ∀ k ∈ Set.Icc a b, HasDerivAt θ (θ' k) k)
    (hθ'_cont : ContinuousOn θ' (Set.Icc a b))
    (hθ₀ : θ k₀ = 0)
    (hθ_bd : ∀ k ∈ Set.Icc a b, |θ k| ≤ Real.pi / 2)
    (hc₀_pos : 0 < c₀)
    (hθ'_sign : (∀ k ∈ Set.Icc a b, c₀ ≤ θ' k) ∨ (∀ k ∈ Set.Icc a b, θ' k ≤ -c₀))
    (hh_cont : ContinuousOn h (Set.Icc a b)) :
    Tendsto (fun t : ℝ ↦
      ∫ k in a..b,
        ((1 / (2 * Real.pi : ℂ)) *
          (((1 - t ^ 2 : ℝ) / ‖(t : ℂ) - Complex.exp (Complex.I * (θ k : ℂ))‖ ^ 2 : ℝ) : ℂ)) *
        h k)
      (𝓝[<] 1) (𝓝 (h k₀ / ((|θ' k₀| : ℝ) : ℂ))) := by
  have hab : a ≤ b := (hak.trans hkb).le
  have hk₀_mem : k₀ ∈ Set.Icc a b := ⟨hak.le, hkb.le⟩
  have hθ_cont : ContinuousOn θ (Set.Icc a b) := fun k hk ↦
    (hθ_diff k hk).continuousAt.continuousWithinAt
  have hsign_or :
      ((∀ k ∈ Set.Icc a b, c₀ ≤ θ' k) ∧ StrictMonoOn θ (Set.Icc a b) ∧
        (∀ k ∈ Set.Icc a b, |θ' k| = θ' k)) ∨
      ((∀ k ∈ Set.Icc a b, θ' k ≤ -c₀) ∧ StrictAntiOn θ (Set.Icc a b) ∧
        (∀ k ∈ Set.Icc a b, |θ' k| = -θ' k)) := by
    rcases hθ'_sign with hpos | hneg
    · exact Or.inl ⟨hpos, strictMonoOn_of_deriv_pos (convex_Icc a b) hθ_cont fun k hk ↦ by
        have hk_icc := interior_subset hk; rw [(hθ_diff k hk_icc).deriv]; linarith [hpos k hk_icc],
        fun k hk ↦ abs_of_nonneg (by linarith [hpos k hk])⟩
    · exact Or.inr ⟨hneg, strictAntiOn_of_deriv_neg (convex_Icc a b) hθ_cont fun k hk ↦ by
        have hk_icc := interior_subset hk; rw [(hθ_diff k hk_icc).deriv]; linarith [hneg k hk_icc],
        fun k hk ↦ abs_of_nonpos (by linarith [hneg k hk])⟩
  have hc₀_le : ∀ k ∈ Set.Icc a b, c₀ ≤ |θ' k| := fun k hk ↦ by
    rcases hsign_or with ⟨hpos, _, habs⟩ | ⟨hneg, _, habs⟩
    · rw [habs k hk]; exact hpos k hk
    · rw [habs k hk]; linarith [hneg k hk]
  have hchange : ∀ {c d : ℝ}, a ≤ c → c ≤ d → d ≤ b → ∀ {t : ℝ}, |t| < 1 →
      ∫ k in c..d, circlePoissonR t (θ k) * |θ' k| =
        ∫ u in min (θ c) (θ d)..max (θ c) (θ d), circlePoissonR t u :=
    fun {c d} hac hcd hdb {t} ht ↦ by
      have hsub_icc : Set.uIcc c d ⊆ Set.Icc a b := fun k hk ↦ by
        rw [Set.uIcc_of_le hcd] at hk; exact ⟨hac.trans hk.1, hk.2.trans hdb⟩
      have hsub := intervalIntegral.integral_comp_mul_deriv' (a := c) (b := d) (f := θ) (f' := θ')
        (g := circlePoissonR t) (fun k hk ↦ hθ_diff k (hsub_icc hk))
        (hθ'_cont.mono (Set.uIcc_of_le hcd ▸ Set.Icc_subset_Icc hac hdb))
        (circlePoissonR_continuous t ht).continuousOn
      rcases hsign_or with ⟨_, hmono, habs⟩ | ⟨_, hanti, habs⟩
      · have hθcd : θ c ≤ θ d := hmono.monotoneOn ⟨hac, hcd.trans hdb⟩ ⟨hac.trans hcd, hdb⟩ hcd
        have hcongr : ∫ k in c..d, circlePoissonR t (θ k) * |θ' k| =
            ∫ k in c..d, (circlePoissonR t ∘ θ) k * θ' k :=
          intervalIntegral.integral_congr fun k hk ↦ by
            rw [Function.comp_apply, habs k (hsub_icc hk)]
        rw [hcongr, hsub, min_eq_left hθcd, max_eq_right hθcd]
      · have hθdc : θ d ≤ θ c := hanti.antitoneOn ⟨hac, hcd.trans hdb⟩ ⟨hac.trans hcd, hdb⟩ hcd
        have hcongr : ∫ k in c..d, circlePoissonR t (θ k) * |θ' k| =
            -(∫ k in c..d, (circlePoissonR t ∘ θ) k * θ' k) := by
          rw [← intervalIntegral.integral_neg]
          exact intervalIntegral.integral_congr fun k hk ↦ by
            rw [Function.comp_apply, habs k (hsub_icc hk)]; ring
        rw [hcongr, hsub, ← intervalIntegral.integral_symm, min_eq_right hθdc, max_eq_left hθdc]
  have hθ_ab_bounds :
      (-Real.pi ≤ min (θ a) (θ b) ∧ min (θ a) (θ b) < 0) ∧
        (0 < max (θ a) (θ b) ∧ max (θ a) (θ b) ≤ Real.pi) := by
    have ha_bd := abs_le.mp (hθ_bd a ⟨le_rfl, hab⟩)
    have hb_bd := abs_le.mp (hθ_bd b ⟨hab, le_rfl⟩)
    rcases hsign_or with ⟨_, hmono, _⟩ | ⟨_, hanti, _⟩
    · have hθa : θ a < 0 := hθ₀ ▸ hmono ⟨le_rfl, hab⟩ hk₀_mem hak
      have hθb : 0 < θ b := hθ₀ ▸ hmono hk₀_mem ⟨hab, le_rfl⟩ hkb
      rw [min_eq_left (by linarith), max_eq_right (by linarith)]
      exact ⟨⟨by linarith [Real.pi_pos], hθa⟩, ⟨hθb, by linarith [Real.pi_pos]⟩⟩
    · have hθa : 0 < θ a := hθ₀ ▸ hanti ⟨le_rfl, hab⟩ hk₀_mem hak
      have hθb : θ b < 0 := hθ₀ ▸ hanti hk₀_mem ⟨hab, le_rfl⟩ hkb
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      exact ⟨⟨by linarith [Real.pi_pos], hθb⟩, ⟨hθa, by linarith [Real.pi_pos]⟩⟩
  have hmain_int :
      Tendsto (fun t : ℝ ↦ ∫ k in a..b, circlePoissonR t (θ k) * |θ' k|) (𝓝[<] 1) (𝓝 1) := by
    have hlim := tendsto_integral_circlePoissonR_of_Icc
      hθ_ab_bounds.1.1 hθ_ab_bounds.1.2 hθ_ab_bounds.2.1 hθ_ab_bounds.2.2
    refine hlim.congr' ?_
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with t ht
    exact (hchange le_rfl hab le_rfl (abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩)).symm
  let L₀ : ℂ := h k₀ / ((|θ' k₀| : ℝ) : ℂ)
  let E : ℝ → ℂ := fun k ↦ h k - L₀ * ((|θ' k| : ℝ) : ℂ)
  have hE_cont : ContinuousOn E (Set.Icc a b) :=
    hh_cont.sub (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hθ'_cont.abs))
  have hE₀ : E k₀ = 0 := by
    dsimp [E, L₀]
    rw [div_mul_cancel₀ _
      (Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le hc₀_pos (hc₀_le k₀ hk₀_mem)).ne'), sub_self]
  have hE_lim : Tendsto (fun t : ℝ ↦ ∫ k in a..b, (circlePoissonR t (θ k) : ℂ) * E k)
      (𝓝[<] 1) (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.continuousAt_iff.mp
      (hE_cont.continuousAt (Icc_mem_nhds hak hkb)) (ε * c₀ / 2) (by positivity)
    let r : ℝ := min (r₁ / 2) (min ((k₀ - a) / 2) ((b - k₀) / 2))
    have hr_pos : 0 < r := lt_min (by positivity) (lt_min (by linarith) (by linarith))
    have har : a < k₀ - r := by
      linarith [min_le_right (r₁ / 2) (min ((k₀ - a) / 2) ((b - k₀) / 2)),
        min_le_left ((k₀ - a) / 2) ((b - k₀) / 2)]
    have hrb : k₀ + r < b := by
      linarith [min_le_right (r₁ / 2) (min ((k₀ - a) / 2) ((b - k₀) / 2)),
        min_le_right ((k₀ - a) / 2) ((b - k₀) / 2)]
    have hkr_sub : Set.Icc (k₀ - r) (k₀ + r) ⊆ Set.Icc a b := Set.Icc_subset_Icc har.le hrb.le
    have hE_small : ∀ k ∈ Set.Icc (k₀ - r) (k₀ + r), ‖E k‖ ≤ ε * c₀ / 2 := fun k hk ↦ by
      have hdist : dist k k₀ < r₁ := by
        rw [Real.dist_eq, abs_lt]
        have hr_le : r ≤ r₁ / 2 := min_le_left _ _
        exact ⟨by linarith [hk.1], by linarith [hk.2]⟩
      simpa [Real.dist_eq, hE₀] using (hr₁ hdist).le
    let ρ : ℝ := min |θ (k₀ - r)| |θ (k₀ + r)|
    have hρ_pos : 0 < ρ := by
      rcases hsign_or with ⟨_, hmono, _⟩ | ⟨_, hanti, _⟩
      · exact lt_min (abs_pos.mpr (hθ₀ ▸ (hmono ⟨har.le, by linarith⟩ hk₀_mem (by linarith)).ne))
          (abs_pos.mpr (hθ₀ ▸ (hmono hk₀_mem ⟨by linarith, hrb.le⟩ (by linarith)).ne'))
      · exact lt_min (abs_pos.mpr (hθ₀ ▸ (hanti ⟨har.le, by linarith⟩ hk₀_mem (by linarith)).ne'))
          (abs_pos.mpr (hθ₀ ▸ (hanti hk₀_mem ⟨by linarith, hrb.le⟩ (by linarith)).ne))
    have hρ_le_pi : ρ ≤ Real.pi :=
      (min_le_left _ _).trans
        ((hθ_bd (k₀ - r) ⟨har.le, by linarith⟩).trans (by linarith [Real.pi_pos]))
    have hgap_pos : 0 < 1 - Real.cos ρ := sub_pos.mpr <| by
      simpa [Real.cos_zero] using
        Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hρ_pos.le, hρ_le_pi⟩ hρ_pos
    have houter_abs : ∀ k ∈ Set.Icc a b, (k ≤ k₀ - r ∨ k₀ + r ≤ k) → ρ ≤ |θ k| := by
      intro k hk hside
      rcases hside with hl | hr_side
      · refine (min_le_left _ _).trans ?_
        rcases hsign_or with ⟨_, hmono, _⟩ | ⟨_, hanti, _⟩
        · have h1 := hmono.monotoneOn hk ⟨har.le, by linarith⟩ hl
          have h2 : θ (k₀ - r) < 0 := hθ₀ ▸ hmono ⟨har.le, by linarith⟩ hk₀_mem (by linarith)
          rw [abs_of_nonpos (by linarith : θ k ≤ 0), abs_of_neg h2]; linarith
        · have h1 := hanti.antitoneOn hk ⟨har.le, by linarith⟩ hl
          have h2 : 0 < θ (k₀ - r) := hθ₀ ▸ hanti ⟨har.le, by linarith⟩ hk₀_mem (by linarith)
          rw [abs_of_nonneg (by linarith : 0 ≤ θ k), abs_of_pos h2]; linarith
      · refine (min_le_right _ _).trans ?_
        rcases hsign_or with ⟨_, hmono, _⟩ | ⟨_, hanti, _⟩
        · have h1 := hmono.monotoneOn ⟨by linarith, hrb.le⟩ hk hr_side
          have h2 : 0 < θ (k₀ + r) := hθ₀ ▸ hmono hk₀_mem ⟨by linarith, hrb.le⟩ (by linarith)
          rw [abs_of_nonneg (by linarith : 0 ≤ θ k), abs_of_pos h2]; linarith
        · have h1 := hanti.antitoneOn ⟨by linarith, hrb.le⟩ hk hr_side
          have h2 : θ (k₀ + r) < 0 := hθ₀ ▸ hanti hk₀_mem ⟨by linarith, hrb.le⟩ (by linarith)
          rw [abs_of_nonpos (by linarith : θ k ≤ 0), abs_of_neg h2]; linarith
    obtain ⟨ME, hME⟩ := isCompact_Icc.exists_bound_of_continuousOn hE_cont
    have hME_nn : 0 ≤ ME := (norm_nonneg (E k₀)).trans (hME k₀ hk₀_mem)
    let C_outer : ℝ := (2 * Real.pi)⁻¹ * (1 - Real.cos ρ)⁻¹ * ME * (b - a)
    have hC_outer_nn : 0 ≤ C_outer := by positivity
    let η₀ : ℝ := min (1 / 2) (ε / (8 * (C_outer + 1)))
    have hη₀_pos : 0 < η₀ := lt_min (by norm_num) (by positivity)
    filter_upwards [Ico_mem_nhdsLT (show 1 - η₀ < 1 by linarith)] with t ht
    have hη_le1 : η₀ ≤ 1 / 2 := min_le_left _ _
    have hη_le2 : η₀ ≤ ε / (8 * (C_outer + 1)) := min_le_right _ _
    have ht_ge_half : 1 / 2 ≤ t := by linarith [ht.1]
    have ht_lt_one : t < 1 := ht.2
    have ht_abs : |t| < 1 := abs_lt.mpr ⟨by linarith, ht_lt_one⟩
    have h1t2_nn : 0 ≤ 1 - t ^ 2 := by nlinarith
    have h1t2_lt : 1 - t ^ 2 < ε / (4 * (C_outer + 1)) := by
      have h1t_le : 1 - t ≤ ε / (8 * (C_outer + 1)) := by linarith [ht.1]
      have h1t_nn : 0 ≤ 1 - t := by linarith
      have h1pt_lt : 1 + t < 2 := by linarith
      have hpos : 0 < ε / (8 * (C_outer + 1)) := by positivity
      have hC1 : C_outer + 1 ≠ 0 := by linarith
      calc 1 - t ^ 2 = (1 - t) * (1 + t) := by ring
        _ ≤ (ε / (8 * (C_outer + 1))) * (1 + t) := mul_le_mul_of_nonneg_right h1t_le (by linarith)
        _ < (ε / (8 * (C_outer + 1))) * 2 := mul_lt_mul_of_pos_left h1pt_lt hpos
        _ = ε / (4 * (C_outer + 1)) := by field_simp [hC1]; ring
    have hintegrand_cont :
        ContinuousOn (fun k ↦ (circlePoissonR t (θ k) : ℂ) * E k) (Set.Icc a b) :=
      (Complex.continuous_ofReal.comp_continuousOn
        ((circlePoissonR_continuous t ht_abs).comp_continuousOn hθ_cont)).mul hE_cont
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hintegrand_cont.mono (Set.Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc
        har.le)
      ((hintegrand_cont.mono hkr_sub).intervalIntegrable_of_Icc (by linarith))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hintegrand_cont.mono (Set.Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc
        (by linarith))
      ((hintegrand_cont.mono (Set.Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc
        hrb.le)
    rw [← hsplit1] at hsplit2
    have hcenter_le :
        ‖∫ k in (k₀ - r)..(k₀ + r), (circlePoissonR t (θ k) : ℂ) * E k‖ ≤ ε / 2 := by
      let g_bd : ℝ → ℝ := fun k ↦ (ε / 2) * (circlePoissonR t (θ k) * |θ' k|)
      have hg_bd_cont : ContinuousOn g_bd (Set.Icc (k₀ - r) (k₀ + r)) := continuousOn_const.mul
        (((circlePoissonR_continuous t ht_abs).comp_continuousOn (hθ_cont.mono hkr_sub)).mul
          (hθ'_cont.mono hkr_sub).abs)
      have hint1 := intervalIntegral.norm_integral_le_of_norm_le (a := k₀ - r) (b := k₀ + r)
        (μ := volume) (f := fun k ↦ (circlePoissonR t (θ k) : ℂ) * E k) (by linarith)
        (.of_forall fun k hk ↦ by
          have hk' : k ∈ Set.Icc (k₀ - r) (k₀ + r) := ⟨hk.1.le, hk.2⟩
          have hP_nn : 0 ≤ circlePoissonR t (θ k) := circlePoissonR_nonneg ht_abs (θ k)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hP_nn]
          calc circlePoissonR t (θ k) * ‖E k‖
              ≤ circlePoissonR t (θ k) * (ε * c₀ / 2) :=
                mul_le_mul_of_nonneg_left (hE_small k hk') hP_nn
            _ = (ε / 2) * (circlePoissonR t (θ k) * c₀) := by ring
            _ ≤ g_bd k := by
              dsimp [g_bd]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hc₀_le k (hkr_sub hk')) hP_nn) (by positivity))
        (hg_bd_cont.intervalIntegrable_of_Icc (by linarith))
      rw [show ∫ k in (k₀ - r)..(k₀ + r), g_bd k =
        (ε / 2) * ∫ k in (k₀ - r)..(k₀ + r), circlePoissonR t (θ k) * |θ' k| from
        intervalIntegral.integral_const_mul _ _] at hint1
      have hsub_le_one : ∫ k in (k₀ - r)..(k₀ + r), circlePoissonR t (θ k) * |θ' k| ≤ 1 := by
        rw [hchange har.le (by linarith) hrb.le ht_abs]
        have h1 := (abs_le.mp (hθ_bd (k₀ - r) ⟨har.le, by linarith⟩)).1
        have h2 := (abs_le.mp (hθ_bd (k₀ + r) ⟨by linarith, hrb.le⟩)).1
        have h3 := (abs_le.mp (hθ_bd (k₀ - r) ⟨har.le, by linarith⟩)).2
        have h4 := (abs_le.mp (hθ_bd (k₀ + r) ⟨by linarith, hrb.le⟩)).2
        exact integral_circlePoissonR_subinterval_le_one ht_abs
          (le_min (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))
          (max_le (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))
      exact hint1.trans
        ((mul_le_mul_of_nonneg_left hsub_le_one (by positivity)).trans_eq (mul_one _))
    have houter_le : ∀ {c d : ℝ}, a ≤ c → c ≤ d → d ≤ b →
        (∀ k ∈ Set.Icc c d, ρ ≤ |θ k|) →
        ‖∫ k in c..d, (circlePoissonR t (θ k) : ℂ) * E k‖ ≤ (1 - t ^ 2) * C_outer :=
      fun {c d} hac hcd hdb hρ_k ↦ by
        have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := d)
          (C := (1 - t ^ 2) * ((2 * Real.pi)⁻¹ * (1 - Real.cos ρ)⁻¹ * ME))
          (f := fun k ↦ (circlePoissonR t (θ k) : ℂ) * E k) fun k hk ↦ by
            have hk_icc : k ∈ Set.Icc c d := Set.uIcc_of_le hcd ▸ Set.uIoc_subset_uIcc hk
            have hk_ab : k ∈ Set.Icc a b := ⟨hac.trans hk_icc.1, hk_icc.2.trans hdb⟩
            have hcos_k : Real.cos (θ k) ≤ Real.cos ρ := by
              rw [← Real.cos_abs (θ k)]
              exact Real.cos_le_cos_of_nonneg_of_le_pi hρ_pos.le
                ((hθ_bd k hk_ab).trans (by linarith [Real.pi_pos])) (hρ_k k hk_icc)
            have hden_ge :
                1 - Real.cos ρ ≤ ‖(t : ℂ) - Complex.exp (Complex.I * (θ k : ℂ))‖ ^ 2 := by
              rw [norm_sub_exp_sq_eq]
              have h1 : 1 - Real.cos ρ ≤ 2 * t * (1 - Real.cos (θ k)) := by
                nlinarith [ht_ge_half]
              linarith [sq_nonneg (1 - t)]
            have hK_le : circlePoissonR t (θ k) ≤
                (1 - t ^ 2) * ((2 * Real.pi)⁻¹ * (1 - Real.cos ρ)⁻¹) := by
              dsimp [circlePoissonR]
              calc (2 * Real.pi)⁻¹ *
                    ((1 - t ^ 2) / ‖(t : ℂ) - Complex.exp (Complex.I * (θ k : ℂ))‖ ^ 2)
                  ≤ (2 * Real.pi)⁻¹ * ((1 - t ^ 2) / (1 - Real.cos ρ)) := by gcongr
                _ = (1 - t ^ 2) * ((2 * Real.pi)⁻¹ * (1 - Real.cos ρ)⁻¹) := by
                  rw [div_eq_mul_inv]; ring
            rw [norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (circlePoissonR_nonneg ht_abs (θ k))]
            exact (mul_le_mul hK_le (hME k hk_ab)
              (norm_nonneg _) (by positivity)).trans_eq (by ring)
        rw [abs_of_nonneg (sub_nonneg.mpr hcd)] at hint
        calc ‖∫ k in c..d, (circlePoissonR t (θ k) : ℂ) * E k‖
            ≤ (1 - t ^ 2) * ((2 * Real.pi)⁻¹ * (1 - Real.cos ρ)⁻¹ * ME) * (d - c) := hint
          _ ≤ (1 - t ^ 2) * ((2 * Real.pi)⁻¹ * (1 - Real.cos ρ)⁻¹ * ME) * (b - a) := by
            gcongr
          _ = (1 - t ^ 2) * C_outer := by dsimp [C_outer]; ring
    have hleft_le := houter_le le_rfl har.le (by linarith) fun k hk ↦
      houter_abs k ⟨hk.1, by linarith [hk.2]⟩ (Or.inl hk.2)
    have hright_le := houter_le (by linarith) hrb.le le_rfl fun k hk ↦
      houter_abs k ⟨by linarith [hk.1], hk.2⟩ (Or.inr hk.1)
    have hC1 : C_outer + 1 ≠ 0 := by linarith
    have houter_bd : (1 - t ^ 2) * C_outer < ε / 4 := by
      calc (1 - t ^ 2) * C_outer ≤ (1 - t ^ 2) * (C_outer + 1) := by gcongr; linarith
        _ < (ε / (4 * (C_outer + 1))) * (C_outer + 1) := by gcongr
        _ = ε / 4 := by field_simp [hC1]
    rw [Complex.dist_eq, sub_zero, ← hsplit2]
    calc ‖(∫ k in a..(k₀ - r), (circlePoissonR t (θ k) : ℂ) * E k) +
          (∫ k in (k₀ - r)..(k₀ + r), (circlePoissonR t (θ k) : ℂ) * E k) +
          (∫ k in (k₀ + r)..b, (circlePoissonR t (θ k) : ℂ) * E k)‖
        ≤ ‖∫ k in a..(k₀ - r), (circlePoissonR t (θ k) : ℂ) * E k‖ +
          ‖∫ k in (k₀ - r)..(k₀ + r), (circlePoissonR t (θ k) : ℂ) * E k‖ +
          ‖∫ k in (k₀ + r)..b, (circlePoissonR t (θ k) : ℂ) * E k‖ :=
          (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ (1 - t ^ 2) * C_outer + ε / 2 + (1 - t ^ 2) * C_outer :=
          add_le_add (add_le_add hleft_le hcenter_le) hright_le
      _ < ε / 4 + ε / 2 + ε / 4 := by linarith
      _ = ε := by ring
  have hmain_c : Tendsto (fun t : ℝ ↦
      L₀ * ((∫ k in a..b, circlePoissonR t (θ k) * |θ' k| : ℝ) : ℂ)) (𝓝[<] 1) (𝓝 L₀) := by
    simpa using
      tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hmain_int)
  have hsum_lim := hE_lim.add hmain_c
  rw [zero_add] at hsum_lim
  refine hsum_lim.congr' ?_
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with t ht
  have ht_abs : |t| < 1 := abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩
  have hK_cont : ContinuousOn (fun k ↦ (circlePoissonR t (θ k) : ℂ)) (Set.Icc a b) :=
    Complex.continuous_ofReal.comp_continuousOn
      ((circlePoissonR_continuous t ht_abs).comp_continuousOn hθ_cont)
  have h1_int : IntervalIntegrable (fun k ↦ (circlePoissonR t (θ k) : ℂ) * E k) volume a b :=
    (hK_cont.mul hE_cont).intervalIntegrable_of_Icc hab
  have h2_int : IntervalIntegrable
      (fun k ↦ (circlePoissonR t (θ k) : ℂ) * (L₀ * ((|θ' k| : ℝ) : ℂ))) volume a b :=
    (hK_cont.mul (continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn hθ'_cont.abs))).intervalIntegrable_of_Icc hab
  have hadd := intervalIntegral.integral_add h1_int h2_int
  have hmul : L₀ * ((∫ k in a..b, circlePoissonR t (θ k) * |θ' k| : ℝ) : ℂ) =
      ∫ k in a..b, (circlePoissonR t (θ k) : ℂ) * (L₀ * ((|θ' k| : ℝ) : ℂ)) := by
    calc L₀ * ((∫ k in a..b, circlePoissonR t (θ k) * |θ' k| : ℝ) : ℂ)
        = L₀ * ∫ k in a..b, ((circlePoissonR t (θ k) * |θ' k| : ℝ) : ℂ) := by
          rw [← intervalIntegral.integral_ofReal]
      _ = ∫ k in a..b, L₀ * ((circlePoissonR t (θ k) * |θ' k| : ℝ) : ℂ) :=
          (intervalIntegral.integral_const_mul L₀ _).symm
      _ = ∫ k in a..b, (circlePoissonR t (θ k) : ℂ) * (L₀ * ((|θ' k| : ℝ) : ℂ)) :=
          intervalIntegral.integral_congr fun k _ ↦ by push_cast; ring
  rw [hmul, ← hadd]
  refine intervalIntegral.integral_congr fun k _ ↦ ?_
  have hK_eq : (circlePoissonR t (θ k) : ℂ) =
      (1 / (2 * Real.pi : ℂ)) *
        (((1 - t ^ 2 : ℝ) / ‖(t : ℂ) - Complex.exp (Complex.I * (θ k : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
    dsimp [circlePoissonR]; push_cast; ring
  rw [hK_eq]; dsimp [E]; ring

private lemma exists_local_unit_circle_phase {μ : ℝ → ℂ} {k₀ : ℝ}
    (hμ_smooth : ContDiffAt ℝ ∞ μ k₀) (hμ₀ : μ k₀ = 1)
    (hμn : ∀ᶠ k in 𝓝 k₀, ‖μ k‖ = 1) (hμ' : deriv μ k₀ ≠ 0) :
    ∃ (θ : ℝ → ℝ) (δ c₀ : ℝ),
      0 < δ ∧ 0 < c₀ ∧ θ k₀ = 0 ∧ |deriv θ k₀| = ‖deriv μ k₀‖ ∧
      (∀ k ∈ Set.Icc (k₀ - δ) (k₀ + δ),
        Complex.exp (Complex.I * (θ k : ℂ)) = μ k ∧ |θ k| ≤ Real.pi / 2 ∧
        HasDerivAt θ (deriv θ k) k ∧ (μ k = 1 ↔ k = k₀)) ∧
      ContinuousOn (deriv θ) (Set.Icc (k₀ - δ) (k₀ + δ)) ∧
      ((∀ k ∈ Set.Icc (k₀ - δ) (k₀ + δ), c₀ ≤ deriv θ k) ∨
        (∀ k ∈ Set.Icc (k₀ - δ) (k₀ + δ), deriv θ k ≤ -c₀)) := by
  let θ : ℝ → ℝ := fun k ↦ (Complex.log (μ k)).im
  have hθ₀ : θ k₀ = 0 := by simp [θ, hμ₀]
  have hθ_smooth : ContDiffAt ℝ ∞ θ k₀ := by
    have hlog : ContDiffAt ℝ ∞ (Complex.log ∘ μ) k₀ :=
      ((Complex.contDiffAt_log (by simp [hμ₀])).restrict_scalars ℝ).comp k₀ hμ_smooth
    exact Complex.imCLM.contDiff.contDiffAt.comp k₀ hlog
  obtain ⟨u, hu_open, hk₀_u, hθ_C1⟩ :=
    (hθ_smooth.of_le (show ((1 : ℕ) : WithTop ℕ∞) ≤ ∞ from by simp)).contDiffOn' le_rfl (by simp)
  rw [Set.insert_eq_of_mem (Set.mem_univ k₀), Set.univ_inter] at hθ_C1
  have hθ'_cont_at : ContinuousAt (deriv θ) k₀ :=
    (hθ_C1.continuousOn_deriv_of_isOpen hu_open le_rfl).continuousAt (hu_open.mem_nhds hk₀_u)
  have hμ_slit : ∀ᶠ k in 𝓝 k₀, μ k ∈ Complex.slitPlane :=
    hμ_smooth.continuousAt.eventually
      (Complex.isOpen_slitPlane.mem_nhds (by simp [hμ₀]))
  have hθ_exp : ∀ᶠ k in 𝓝 k₀, Complex.exp (Complex.I * (θ k : ℂ)) = μ k := by
    filter_upwards [hμ_slit, hμn] with k hk_slit hk_norm
    have hexp := Complex.exp_log (Complex.slitPlane_ne_zero hk_slit)
    have hnorm1 : Real.exp (Complex.log (μ k)).re = 1 := by
      have := congrArg norm hexp; rwa [Complex.norm_exp, hk_norm] at this
    have hre0 : (Complex.log (μ k)).re = 0 := Real.exp_injective (by simpa using hnorm1)
    have hlog_eq : Complex.log (μ k) = Complex.I * (θ k : ℂ) :=
      Complex.ext (by simp [hre0]) (by simp [θ])
    rwa [← hlog_eq]
  have hθ'_k₀ : Complex.I * ((deriv θ k₀ : ℝ) : ℂ) = deriv μ k₀ := by
    have hder_θ : HasDerivAt θ (deriv θ k₀) k₀ :=
      ((hθ_C1.differentiableOn (by simp) k₀ hk₀_u).differentiableAt
        (hu_open.mem_nhds hk₀_u)).hasDerivAt
    have hder_exp : HasDerivAt (fun k ↦ Complex.exp (Complex.I * (θ k : ℂ)))
        (Complex.I * ((deriv θ k₀ : ℝ) : ℂ)) k₀ := by
      have h1 := ((hder_θ.ofReal_comp).const_mul Complex.I).cexp
      simpa [hθ₀, mul_comm] using h1
    exact (hder_exp.congr_of_eventuallyEq (hθ_exp.mono fun _ h ↦ h.symm)).unique
      (hμ_smooth.differentiableAt (by simp)).hasDerivAt
  have hθ'_abs_k₀ : |deriv θ k₀| = ‖deriv μ k₀‖ := by
    have h1 := congrArg norm hθ'_k₀
    rwa [norm_mul, Complex.norm_I, one_mul, Complex.norm_real] at h1
  have hθ'_ne0 : deriv θ k₀ ≠ 0 := fun h0 ↦
    hμ' (norm_eq_zero.mp (by rw [← hθ'_abs_k₀, h0, abs_zero]))
  let c₀ : ℝ := |deriv θ k₀| / 2
  have hc₀_pos : 0 < c₀ := half_pos (abs_pos.mpr hθ'_ne0)
  have hθ'_sign_ev : (∀ᶠ k in 𝓝 k₀, c₀ ≤ deriv θ k) ∨ (∀ᶠ k in 𝓝 k₀, deriv θ k ≤ -c₀) := by
    rcases lt_or_gt_of_ne hθ'_ne0 with hlt | hgt
    · right
      have hlt' : deriv θ k₀ < -c₀ := by dsimp [c₀]; rw [abs_of_neg hlt]; linarith
      exact (hθ'_cont_at.tendsto.eventually (Iio_mem_nhds hlt')).mono fun _ h ↦ h.le
    · left
      have hgt' : c₀ < deriv θ k₀ := by dsimp [c₀]; rw [abs_of_pos hgt]; linarith
      exact (hθ'_cont_at.tendsto.eventually (Ioi_mem_nhds hgt')).mono fun _ h ↦ h.le
  have hθ_bd_ev : ∀ᶠ k in 𝓝 k₀, |θ k| ≤ Real.pi / 2 := by
    have hcb : Metric.closedBall (θ k₀) (Real.pi / 2) ∈ 𝓝 (θ k₀) :=
      Metric.closedBall_mem_nhds (θ k₀) (by positivity)
    refine (hθ_smooth.continuousAt.tendsto.eventually hcb).mono fun k hk ↦ ?_
    simpa [Real.dist_eq, hθ₀] using hk
  have hgood := Filter.Eventually.and (hu_open.mem_nhds hk₀_u) (hθ_exp.and hθ_bd_ev)
  have hpair : ∃ δ > 0, (∀ k, dist k k₀ < δ → k ∈ u ∧ Complex.exp (Complex.I * (θ k : ℂ)) = μ k ∧
        |θ k| ≤ Real.pi / 2) ∧
      ((∀ k, dist k k₀ < δ → c₀ ≤ deriv θ k) ∨ (∀ k, dist k k₀ < δ → deriv θ k ≤ -c₀)) := by
    rcases hθ'_sign_ev with hpos | hneg
    · obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hgood.and hpos)
      exact ⟨δ, hδ_pos, fun k hk ↦ (hδ hk).1, Or.inl fun k hk ↦ (hδ hk).2⟩
    · obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hgood.and hneg)
      exact ⟨δ, hδ_pos, fun k hk ↦ (hδ hk).1, Or.inr fun k hk ↦ (hδ hk).2⟩
  obtain ⟨δ₁, hδ₁_pos, hδg, hδs⟩ := hpair
  let δ : ℝ := δ₁ / 2
  have hδ_pos : 0 < δ := half_pos hδ₁_pos
  have hsub_ball : ∀ k ∈ Set.Icc (k₀ - δ) (k₀ + δ), dist k k₀ < δ₁ := fun k hk ↦ by
    dsimp only [δ] at hk
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hk.1, hk.2]
  have hθ_inj : ∀ k ∈ Set.Icc (k₀ - δ) (k₀ + δ), θ k = 0 → k = k₀ := fun k hk hθk ↦ by
    have hcont : ContinuousOn θ (Set.Icc (k₀ - δ) (k₀ + δ)) := fun x hx ↦
      (hθ_C1.continuousOn.continuousAt
        (hu_open.mem_nhds (hδg x (hsub_ball x hx)).1)).continuousWithinAt
    have hk₀_mem : k₀ ∈ Set.Icc (k₀ - δ) (k₀ + δ) := ⟨by linarith, by linarith⟩
    by_contra hne_k
    rcases hδs with hpos | hneg
    · have hmono := strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont fun x hx ↦ by
        linarith [hpos x (hsub_ball x (interior_subset hx))]
      rcases lt_or_gt_of_ne hne_k with hlt | hgt
      · linarith [hθ₀ ▸ hmono hk hk₀_mem hlt]
      · linarith [hθ₀ ▸ hmono hk₀_mem hk hgt]
    · have hanti := strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont fun x hx ↦ by
        linarith [hneg x (hsub_ball x (interior_subset hx))]
      rcases lt_or_gt_of_ne hne_k with hlt | hgt
      · linarith [hθ₀ ▸ hanti hk hk₀_mem hlt]
      · linarith [hθ₀ ▸ hanti hk₀_mem hk hgt]
  have hθ_inj_zero : ∀ k ∈ Set.Icc (k₀ - δ) (k₀ + δ), μ k = 1 → θ k = 0 := fun k hk hμ1 ↦ by
    rw [← (hδg k (hsub_ball k hk)).2.1] at hμ1
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hμ1
    have hm_re : θ k = (m : ℝ) * (2 * Real.pi) := by
      simpa [Complex.mul_im] using congrArg Complex.im hm
    have hbd_m := hm_re ▸ (hδg k (hsub_ball k hk)).2.2
    have hm0 : m = 0 := by
      by_contra hm_ne
      have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hm_ne
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hbd_m
      nlinarith [Real.pi_pos]
    simp [hm_re, hm0]
  refine ⟨θ, δ, c₀, hδ_pos, hc₀_pos, hθ₀, hθ'_abs_k₀, fun k hk ↦ ?_, ?_, ?_⟩
  · have hku := (hδg k (hsub_ball k hk)).1
    exact ⟨(hδg k (hsub_ball k hk)).2.1, (hδg k (hsub_ball k hk)).2.2,
      ((hθ_C1.differentiableOn (by simp) k hku).differentiableAt
        (hu_open.mem_nhds hku)).hasDerivAt,
      ⟨fun hμ1 ↦ hθ_inj k hk (hθ_inj_zero k hk hμ1), fun hk0 ↦ hk0 ▸ hμ₀⟩⟩
  · exact (hθ_C1.continuousOn_deriv_of_isOpen hu_open le_rfl).mono fun k hk ↦
      (hδg k (hsub_ball k hk)).1
  · rcases hδs with hpos | hneg
    · exact Or.inl fun k hk ↦ hpos k (hsub_ball k hk)
    · exact Or.inr fun k hk ↦ hneg k (hsub_ball k hk)

/-- Scalar eigenvalue Dirac pullback limit: if `μ : ℝ → ℂ` is locally `C^∞` on the unit circle
around `k₀` with `μ k₀ = 1` and `deriv μ k₀ ≠ 0`, then for any continuous `g` on `[a', b']`
containing `k₀` inside `[k₀ - δ, k₀ + δ]`,
`(1 / (2 * π)) * ∫ k in a'..b', ((1 - t^2) / ‖t - μ k‖^2) * g k → (1 / ‖deriv μ k₀‖) * g k₀`
as `t → 1⁻`. -/
theorem exists_pos_tendsto_scalar_eigenvalue_poisson_simple_zero
    {μ : ℝ → ℂ} {k₀ : ℝ}
    (hμ_smooth : ContDiffAt ℝ ∞ μ k₀) (hμ₀ : μ k₀ = 1)
    (hμn : ∀ᶠ k in 𝓝 k₀, ‖μ k‖ = 1) (hμ' : deriv μ k₀ ≠ 0) :
    ∃ δ > 0,
      (∀ k ∈ Set.Icc (k₀ - δ) (k₀ + δ), μ k = 1 ↔ k = k₀) ∧
      (∀ {a' b' : ℝ}, k₀ - δ ≤ a' → a' < k₀ → k₀ < b' → b' ≤ k₀ + δ →
        ∀ {g : ℝ → ℂ}, ContinuousOn g (Set.Icc a' b') →
          Tendsto (fun t : ℝ ↦ (1 / (2 * Real.pi : ℂ)) *
            ∫ k in a'..b', (((1 - t ^ 2 : ℝ) / ‖(t : ℂ) - μ k‖ ^ 2 : ℝ) : ℂ) * g k)
            (𝓝[<] 1) (𝓝 ((1 / (‖deriv μ k₀‖ : ℂ)) * g k₀))) := by
  obtain ⟨θ, δ, c₀, hδ_pos, hc₀_pos, hθ₀, hθ'_abs, hθ_icc, hθ'_cont, hθ'_sign⟩ :=
    exists_local_unit_circle_phase hμ_smooth hμ₀ hμn hμ'
  refine ⟨δ, hδ_pos, fun k hk ↦ (hθ_icc k hk).2.2.2,
    fun {a' b'} ha' hak hkb hb' {g} hg_cont ↦ ?_⟩
  have hsub : Set.Icc a' b' ⊆ Set.Icc (k₀ - δ) (k₀ + δ) := Set.Icc_subset_Icc ha' hb'
  have hlim := tendsto_local_scalar_poisson_comp_theta hak hkb
    (fun k hk ↦ (hθ_icc k (hsub hk)).2.2.1) (hθ'_cont.mono hsub) hθ₀
    (fun k hk ↦ (hθ_icc k (hsub hk)).2.1) hc₀_pos
    (hθ'_sign.imp (fun h k hk ↦ h k (hsub hk)) (fun h k hk ↦ h k (hsub hk))) hg_cont
  have htarget : g k₀ / ((|deriv θ k₀| : ℝ) : ℂ) = (1 / (‖deriv μ k₀‖ : ℂ)) * g k₀ := by
    rw [hθ'_abs]; ring
  rw [htarget] at hlim
  refine hlim.congr' (.of_forall fun t ↦ ?_)
  simp_rw [mul_assoc]
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun k hk ↦ ?_
  have hk_icc : k ∈ Set.Icc (k₀ - δ) (k₀ + δ) := hsub (Set.uIcc_of_le (hak.trans hkb).le ▸ hk)
  rw [(hθ_icc k hk_icc).1]

/-! ### Unitary Rank-One Splitting and Simple-Zero Trace Limit -/

private lemma unitary_rankOne_splitting {U A : Matrix n n ℂ} {μ : ℂ} {v : EuclideanSpace ℂ n}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (hvn : ‖v‖ = 1) (hμn : ‖μ‖ = 1)
    (hUv : U.toEuclideanLin v = μ • v) :
    let P := Matrix.vecMulVec v.ofLp (star v.ofLp)
    let Q := 1 - P
    let Uperp := U * Q - P
    Uperp ∈ Matrix.unitaryGroup n ℂ ∧
      (∀ m : ℤ, (U ^ m * A).trace =
        μ ^ m * ⟪v, A.toEuclideanLin v⟫_ℂ + (Uperp ^ m * (Q * A)).trace) ∧
      ((1 - Uperp).det = 0 →
        ∃ w : EuclideanSpace ℂ n, w ≠ 0 ∧ U.toEuclideanLin w = w ∧ ⟪v, w⟫_ℂ = 0) := by
  intro P Q Uperp
  have hPP : P * P = P := by
    ext i j
    have hvv : ∑ r : n, star (v.ofLp r) * v.ofLp r = 1 := by
      have h1 : ⟪v, v⟫_ℂ = (‖v‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K v
      rw [hvn] at h1
      simp only [PiLp.inner_apply, RCLike.inner_apply] at h1
      have h1' : ∑ r : n, star (v.ofLp r) * v.ofLp r = 1 := by
        calc ∑ r : n, star (v.ofLp r) * v.ofLp r
            = ∑ r : n, v.ofLp r * star (v.ofLp r) := by
              refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
          _ = 1 := by simpa [Complex.star_def] using h1
      exact h1'
    simp only [P, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    calc ∑ r : n, v.ofLp i * star (v.ofLp r) * (v.ofLp r * star (v.ofLp j))
        = v.ofLp i * (∑ r : n, star (v.ofLp r) * v.ofLp r) * star (v.ofLp j) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun r _ ↦ by ring
      _ = v.ofLp i * star (v.ofLp j) := by rw [hvv, mul_one]
  have hPh : Pᴴ = P := by
    ext i j; simp [P, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  have hUP : U * P = μ • P := by
    ext i j
    have happly : ∑ r : n, U i r * v.ofLp r = μ * v.ofLp i := by
      have h1 := congrArg (fun x : EuclideanSpace ℂ n ↦ x.ofLp i) hUv
      rwa [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply] at h1
    simp only [P, Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      smul_eq_mul]
    calc ∑ r : n, U i r * (v.ofLp r * star (v.ofLp j))
        = (∑ r : n, U i r * v.ofLp r) * star (v.ofLp j) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ ↦ by ring
      _ = μ * (v.ofLp i * star (v.ofLp j)) := by rw [happly]; ring
  have hμ0 : μ ≠ 0 := norm_ne_zero_iff.mp (by rw [hμn]; norm_num)
  have hμinv : star μ = μ⁻¹ := by
    have hmul : μ * star μ = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hμn]; norm_num
    exact ((mul_eq_one_iff_inv_eq₀ hμ0).mp hmul).symm
  have hUstar_v : Uᴴ.toEuclideanLin v = star μ • v := by
    have h1 : (Uᴴ * U).toEuclideanLin v = v := by
      have hU' : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU
      rw [hU', Matrix.toLpLin_one, LinearMap.id_apply]
    have h2 : Uᴴ.toEuclideanLin (U.toEuclideanLin v) = v := by
      simpa only [Matrix.toLpLin_mul_same, LinearMap.comp_apply] using h1
    rw [hUv, map_smul] at h2
    have h3 := congrArg (fun x ↦ star μ • x) h2
    rw [smul_smul, hμinv, inv_mul_cancel₀ hμ0, one_smul] at h3
    exact h3.symm ▸ by simp [hμinv]
  have hUstarP : Uᴴ * P = star μ • P := by
    ext i j
    have happly : ∑ r : n, Uᴴ i r * v.ofLp r = star μ * v.ofLp i := by
      have h1 := congrArg (fun x : EuclideanSpace ℂ n ↦ x.ofLp i) hUstar_v
      rwa [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply] at h1
    simp only [P, Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      smul_eq_mul]
    calc ∑ r : n, Uᴴ i r * (v.ofLp r * star (v.ofLp j))
        = (∑ r : n, Uᴴ i r * v.ofLp r) * star (v.ofLp j) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ ↦ by ring
      _ = star μ * (v.ofLp i * star (v.ofLp j)) := by rw [happly]; ring
  have hPU : P * U = μ • P := by
    have h1 := congrArg Matrix.conjTranspose hUstarP
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hPh,
      Matrix.conjTranspose_smul, hPh] at h1
    simpa only [Complex.star_def, starRingEnd_self_apply] using h1
  have hQQ : Q * Q = Q := by dsimp [Q]; noncomm_ring [hPP]
  have hQh : Qᴴ = Q := by dsimp [Q]; rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh]
  have hPQ : P * Q = 0 := by dsimp [Q]; noncomm_ring [hPP]
  have hQP : Q * P = 0 := by dsimp [Q]; noncomm_ring [hPP]
  have hUQ_comm : U * Q = Q * U := by dsimp [Q]; rw [mul_sub, sub_mul, mul_one, one_mul, hUP, hPU]
  have hUperp_mem : Uperp ∈ Matrix.unitaryGroup n ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    change Uperpᴴ * Uperp = 1
    dsimp [Uperp]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hQh, hPh]
    have hUU : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU
    calc (Q * Uᴴ - P) * (U * Q - P)
        = Q * (Uᴴ * U) * Q - Q * (Uᴴ * P) - (P * U) * Q + P * P := by
          simp only [sub_mul, mul_sub, Matrix.mul_assoc]; abel
      _ = Q * 1 * Q - Q * (star μ • P) - (μ • P) * Q + P := by rw [hUU, hUstarP, hPU, hPP]
      _ = Q + P := by
        simp only [Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, hQP, hPQ, smul_zero, sub_zero,
          hQQ]
      _ = 1 := by dsimp [Q]; abel
  have hUinv : U⁻¹ = Uᴴ := Matrix.inv_eq_right_inv (Unitary.mul_star_self_of_mem hU)
  have hUperpinv : Uperp⁻¹ = Uperpᴴ :=
    Matrix.inv_eq_right_inv (Unitary.mul_star_self_of_mem hUperp_mem)
  have hUperpQ : Uperp * Q = U * Q := by
    dsimp [Uperp]; rw [sub_mul, Matrix.mul_assoc, hQQ, hPQ, sub_zero]
  have hUstar_Q : Uᴴ * Q = Q * Uᴴ := by
    have h1 := congrArg Matrix.conjTranspose hUQ_comm
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hQh] at h1
    exact h1.symm
  have hUperpStarQ : Uperpᴴ * Q = Uᴴ * Q := by
    dsimp [Uperp]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hQh, hPh, sub_mul,
      Matrix.mul_assoc, hUstar_Q, ← Matrix.mul_assoc, hQQ, hPQ, sub_zero]
  have hpow_P : ∀ m : ℤ, U ^ m * P = μ ^ m • P := fun m ↦ by
    have hnat : ∀ (M : Matrix n n ℂ) (c : ℂ), M * P = c • P → ∀ k : ℕ, M ^ k * P = c ^ k • P :=
      fun M c hc k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', Matrix.mul_assoc, ih, Matrix.mul_smul, hc, smul_smul, pow_succ',
            mul_comm c]
    cases m with
    | ofNat k => simpa using hnat U μ hUP k
    | negSucc k =>
      have hUinvP : U⁻¹ * P = μ⁻¹ • P := by rw [hUinv, hUstarP, hμinv]
      simpa [zpow_negSucc, ← Matrix.inv_pow'] using hnat U⁻¹ μ⁻¹ hUinvP (k + 1)
  have hpow_Q : ∀ m : ℤ, U ^ m * Q = Uperp ^ m * Q := fun m ↦ by
    have hUperpQ_comm : Uperp * Q = Q * Uperp := by
      calc Uperp * Q = Q * U := hUperpQ.trans hUQ_comm
        _ = Q * Q * U := by rw [hQQ]
        _ = Q * (Q * U) := by rw [Matrix.mul_assoc]
        _ = Q * (U * Q) := by rw [← hUQ_comm]
        _ = Q * (U * Q) - Q * P := by rw [hQP, sub_zero]
        _ = Q * (U * Q - P) := by rw [← mul_sub]
    have hnat : ∀ (M₁ M₂ : Matrix n n ℂ), M₁ * Q = Q * M₁ → M₂ * Q = Q * M₂ →
        M₁ * Q = M₂ * Q → ∀ k : ℕ, M₁ ^ k * Q = M₂ ^ k * Q := fun M₁ M₂ hc₁ hc₂ h12 k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        calc M₁ ^ (k + 1) * Q = M₁ ^ k * (M₁ * Q) := by rw [pow_succ, Matrix.mul_assoc]
          _ = M₁ ^ k * (Q * M₁) := by rw [hc₁]
          _ = (M₁ ^ k * Q) * M₁ := by rw [← Matrix.mul_assoc]
          _ = (M₂ ^ k * Q) * M₁ := by rw [ih]
          _ = M₂ ^ k * (Q * M₁) := by rw [Matrix.mul_assoc]
          _ = M₂ ^ k * (M₁ * Q) := by rw [← hc₁]
          _ = M₂ ^ k * (M₂ * Q) := by rw [h12]
          _ = M₂ ^ (k + 1) * Q := by rw [← Matrix.mul_assoc, ← pow_succ]
    cases m with
    | ofNat k => exact hnat U Uperp hUQ_comm hUperpQ_comm hUperpQ.symm k
    | negSucc k =>
      have hUinvQ_comm : U⁻¹ * Q = Q * U⁻¹ := by
        rw [hUinv]; exact hUstar_Q
      have hUperpinvQ_comm : Uperp⁻¹ * Q = Q * Uperp⁻¹ := by
        rw [hUperpinv]; have h1 := congrArg Matrix.conjTranspose hUperpQ_comm
        simpa [Matrix.conjTranspose_mul, hQh] using h1.symm
      have h12 : U⁻¹ * Q = Uperp⁻¹ * Q := by rw [hUinv, hUperpinv, hUperpStarQ]
      simpa [zpow_negSucc, ← Matrix.inv_pow'] using
        hnat U⁻¹ Uperp⁻¹ hUinvQ_comm hUperpinvQ_comm h12 (k + 1)
  refine ⟨hUperp_mem, fun m ↦ ?_, fun hdet ↦ ?_⟩
  · have hPQ_A : A = P * A + Q * A := by dsimp [Q]; simp [sub_mul]
    calc (U ^ m * A).trace
        = (U ^ m * (P * A) + U ^ m * (Q * A)).trace := by conv_lhs => rw [hPQ_A, mul_add]
      _ = ((U ^ m * P) * A).trace + ((U ^ m * Q) * A).trace := by
        rw [Matrix.trace_add, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = μ ^ m * (P * A).trace + (Uperp ^ m * (Q * A)).trace := by
        rw [hpow_P m, hpow_Q m, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc]
      _ = μ ^ m * ⟪v, A.toEuclideanLin v⟫_ℂ + (Uperp ^ m * (Q * A)).trace := by
        rw [trace_vecMulVec_mul_eq_inner]
  · obtain ⟨w, hw0, hw_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    let wE : EuclideanSpace ℂ n := WithLp.toLp 2 w
    have hwE_ne : wE ≠ 0 := fun h0 ↦ hw0 (funext fun i ↦
      congrArg (fun x : EuclideanSpace ℂ n ↦ x.ofLp i) h0)
    have hUw : Uperp.toEuclideanLin wE = wE := by
      have h1 : (1 - Uperp) *ᵥ w = 0 := hw_ker
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h1
      ext i; rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply]
      exact (congrFun h1 i).symm
    have hPw : P.toEuclideanLin wE = 0 := by
      have hPUperp : P * Uperp = -P := by
        dsimp [Uperp]; rw [mul_sub, ← Matrix.mul_assoc, hPU, Matrix.smul_mul, hPQ, smul_zero,
          zero_sub, hPP]
      have h1 := congrArg P.toEuclideanLin hUw
      have h2 : (P * Uperp).toEuclideanLin wE = P.toEuclideanLin wE := by
        simpa only [Matrix.toLpLin_mul_same, LinearMap.comp_apply] using h1
      rw [hPUperp, map_neg, LinearMap.neg_apply, neg_eq_iff_add_eq_zero] at h2
      exact (smul_eq_zero.mp (show (2 : ℂ) • P.toEuclideanLin wE = 0 by
        rw [two_smul]; exact h2)).resolve_left (by norm_num)
    have hQw : Q.toEuclideanLin wE = wE := by
      have hPQ_w : P.toEuclideanLin wE + Q.toEuclideanLin wE = wE := by
        dsimp [Q]; simp [map_sub]
      rwa [hPw, zero_add] at hPQ_w
    have hU_w : U.toEuclideanLin wE = wE := by
      calc U.toEuclideanLin wE = U.toEuclideanLin (Q.toEuclideanLin wE) := by rw [hQw]
        _ = (U * Q).toEuclideanLin wE := by
          simp only [Matrix.toLpLin_mul_same, LinearMap.comp_apply]
        _ = (Uperp * Q).toEuclideanLin wE := by rw [hUperpQ]
        _ = Uperp.toEuclideanLin (Q.toEuclideanLin wE) := by
          simp only [Matrix.toLpLin_mul_same, LinearMap.comp_apply]
        _ = wE := by rw [hQw, hUw]
    have hinner0 : ⟪v, wE⟫_ℂ = 0 := by
      have hPw_eq : P.toEuclideanLin wE = ⟪v, wE⟫_ℂ • v := by
        ext i
        simp only [P, ← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply,
          Matrix.vecMulVec_apply, Pi.star_apply, PiLp.smul_apply, smul_eq_mul,
          PiLp.inner_apply, RCLike.inner_apply, Complex.star_def, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hPw_eq] at hPw
      have hv0 : v ≠ 0 := fun h0 ↦ by simp [h0] at hvn
      exact (smul_eq_zero.mp hPw).resolve_right hv0
    exact ⟨wE, hwE_ne, hU_w, hinner0⟩

/-- Local Abel–Poisson limit around an isolated simple zero `k₀` of `spectralDet U`. -/
theorem exists_pos_tendsto_abelPoisson_integral_simple_zero
    {U A : ℝ → Matrix n n ℂ} {k₀ : ℝ}
    (hUc : open scoped Matrix.Norms.Elementwise in ContDiffAt ℝ ∞ U k₀)
    (hU : ∀ k : ℝ, U k ∈ Matrix.unitaryGroup n ℂ)
    (hAc : ∀ᶠ k in 𝓝 k₀, ContinuousAt A k)
    (hdet0 : spectralDet U k₀ = 0)
    (hderiv0 : deriv (spectralDet U) k₀ ≠ 0) :
    ∃ δ > 0,
      (∀ k ∈ Set.Icc (k₀ - δ) (k₀ + δ), spectralDet U k = 0 ↔ k = k₀) ∧
      (∀ {a' b' : ℝ}, k₀ - δ ≤ a' → a' < k₀ → k₀ < b' → b' ≤ k₀ + δ →
        ∀ {g : ℝ → ℂ}, ContinuousOn g (Set.Icc a' b') →
          Tendsto (fun t : ℝ ↦ (1 / (2 * Real.pi : ℂ)) *
            ∫ k in a'..b', (∑' m : ℤ, (t ^ m.natAbs : ℂ) * (U k ^ m * A k).trace) * g k)
            (𝓝[<] 1)
            (𝓝 ((fixedRayleigh (U k₀) (A k₀) / (‖eigenvalueSpeed U k₀‖ : ℂ)) * g k₀))) := by
  obtain ⟨μ, v, hμ₀, hμ_smooth, hv_smooth, heig_all, _, hspeed, hne, r, hr_pos, huniq⟩ :=
    exists_contDiffAt_unitary_simple_eigenpair_at_one hU hUc hdet0 hderiv0
  have hU_diff_e : open scoped Matrix.Norms.Elementwise in DifferentiableAt ℝ U k₀ := by
    open scoped Matrix.Norms.Elementwise in exact hUc.differentiableAt (by simp)
  have hfin_ker : Module.finrank ℂ (fixedSubspace (U k₀)) = 1 :=
    finrank_fixedSubspace_eq_one_of_simple (isStarNormal_of_mem_unitary (hU k₀)) hU_diff_e hdet0
      hderiv0
  have hμ' : deriv μ k₀ ≠ 0 := hspeed.symm ▸ hne
  obtain ⟨θ, δ₂, c₀, hδ₂_pos, hc₀_pos, hθ₀, hθ'_abs_k₀, hθ_icc, hθ'_cont, hθ'_sign⟩ :=
    exists_local_unit_circle_phase hμ_smooth hμ₀ (heig_all.mono fun _ h ↦ h.2.2.1) hμ'
  have hθ'_abs_speed : |deriv θ k₀| = ‖eigenvalueSpeed U k₀‖ := by
    rw [hθ'_abs_k₀, hspeed]
  have hgood_ev : ∀ᶠ k in 𝓝 k₀,
      ContinuousAt U k ∧ ContinuousAt A k ∧ ContinuousAt v k ∧
      ‖v k‖ = 1 ∧ (U k).toEuclideanLin (v k) = μ k • v k ∧ ‖μ k‖ = 1 ∧
      (∀ z ∈ Metric.ball (1 : ℂ) r, (U k).charpoly.IsRoot z → z = μ k) := by
    filter_upwards [entrywise_contDiffAt_to_continuousAt hUc, hAc,
      ((hv_smooth.of_le (show ((1 : ℕ) : WithTop ℕ∞) ≤ ∞ from by simp)).eventually
        (by simp)).mono fun _ hk ↦ hk.continuousAt, heig_all, huniq] with
      k hUc_k hAc_k hvc_k ⟨hvn, hUv, hμn, _, _⟩ huni
    exact ⟨hUc_k, hAc_k, hvc_k, hvn, hUv, hμn, huni⟩
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp hgood_ev
  let δ : ℝ := min (δ₁ / 2) δ₂
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₁_pos) hδ₂_pos
  have hsub₂ : Set.Icc (k₀ - δ) (k₀ + δ) ⊆ Set.Icc (k₀ - δ₂) (k₀ + δ₂) :=
    Set.Icc_subset_Icc (by linarith [min_le_right (δ₁ / 2) δ₂])
      (by linarith [min_le_right (δ₁ / 2) δ₂])
  have hsub₁ : ∀ k ∈ Set.Icc (k₀ - δ) (k₀ + δ), dist k k₀ < δ₁ := fun k hk ↦ by
    have hle : δ ≤ δ₁ / 2 := min_le_left _ _
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hk.1, hk.2]
  have hrayleigh_k₀ : fixedRayleigh (U k₀) (A k₀) = ⟪v k₀, (A k₀).toEuclideanLin (v k₀)⟫_ℂ :=
    fixedRayleigh_eq_inner_of_finrank_eq_one hfin_ker
      (by have h := heig_all.self_of_nhds.2.1; rwa [hμ₀, one_smul] at h) heig_all.self_of_nhds.1
  have hspec_iff : ∀ k ∈ Set.Icc (k₀ - δ) (k₀ + δ), spectralDet U k = 0 ↔ k = k₀ := fun k hk ↦ by
    refine ⟨fun hdet_k ↦ ?_, fun hk0 ↦ hk0 ▸ hdet0⟩
    have hroot1 : (U k).charpoly.IsRoot 1 := by
      rw [Polynomial.IsRoot, Matrix.eval_charpoly]
      simp only [Matrix.scalar_apply]
      have h1 : Matrix.diagonal (fun _ : n ↦ (1 : ℂ)) - U k = -(U k - 1) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [h1, Matrix.det_neg, ← spectralDet_def, hdet_k, mul_zero]
    have h1_eq := (hδ₁ (hsub₁ k hk)).2.2.2.2.2.2 1 (Metric.mem_ball_self hr_pos) hroot1
    exact (hθ_icc k (hsub₂ hk)).2.2.2.mp h1_eq.symm
  refine ⟨δ, hδ_pos, hspec_iff, fun {a' b'} ha' hak hkb hb' {g} hg_cont ↦ ?_⟩
  have hsub_ab : Set.Icc a' b' ⊆ Set.Icc (k₀ - δ) (k₀ + δ) := Set.Icc_subset_Icc ha' hb'
  have hsub_ball : ∀ k ∈ Set.Icc a' b', dist k k₀ < δ₁ := fun k hk ↦ hsub₁ k (hsub_ab hk)
  let P : ℝ → Matrix n n ℂ := fun k ↦ Matrix.vecMulVec (v k).ofLp (star (v k).ofLp)
  let Q : ℝ → Matrix n n ℂ := fun k ↦ 1 - P k
  let Uperp : ℝ → Matrix n n ℂ := fun k ↦ U k * Q k - P k
  have hUperp_mem : ∀ k ∈ Set.Icc a' b', Uperp k ∈ Matrix.unitaryGroup n ℂ := fun k hk ↦
    (unitary_rankOne_splitting (A := A k) (hU k) (hδ₁ (hsub_ball k hk)).2.2.2.1
      (hδ₁ (hsub_ball k hk)).2.2.2.2.2.1 (hδ₁ (hsub_ball k hk)).2.2.2.2.1).1
  have hUperp_no : ∀ k ∈ Set.Icc a' b', spectralDet Uperp k ≠ 0 := fun k hk hdet_p ↦ by
    obtain ⟨w, hw0, hUw, hvw0⟩ := (unitary_rankOne_splitting (A := A k) (hU k)
      (hδ₁ (hsub_ball k hk)).2.2.2.1 (hδ₁ (hsub_ball k hk)).2.2.2.2.2.1
      (hδ₁ (hsub_ball k hk)).2.2.2.2.1).2.2
      ((spectralDet_eq_zero_iff_det_one_sub Uperp k).mp hdet_p)
    by_cases hkk₀ : k = k₀
    · subst hkk₀
      have hw_mem : w ∈ fixedSubspace (U k) := (mem_fixedSubspace_iff (U k) w).mpr hUw
      have hv_mem : v k ∈ fixedSubspace (U k) := by
        rw [mem_fixedSubspace_iff]; have h1 := heig_all.self_of_nhds.2.1; rwa [hμ₀, one_smul] at h1
      have hv_ne : (⟨v k, hv_mem⟩ : fixedSubspace (U k)) ≠ 0 := fun h0 ↦ by
        have hval : v k = 0 := congrArg Subtype.val h0
        have hn0 := heig_all.self_of_nhds.1
        rw [hval, norm_zero] at hn0; norm_num at hn0
      obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hfin_ker hv_ne ⟨w, hw_mem⟩
      have hw_eq : w = c • v k := (congrArg Subtype.val hc).symm
      rw [hw_eq, inner_smul_right, inner_self_eq_norm_sq_to_K, heig_all.self_of_nhds.1] at hvw0
      have hc0 : c = 0 := by simpa using hvw0
      exact hw0 (by rw [hw_eq, hc0, zero_smul])
    · have hroot1 : (U k).charpoly.IsRoot 1 := by
        rw [Polynomial.IsRoot, Matrix.eval_charpoly]
        simp only [Matrix.scalar_apply]
        have hdiag1 : Matrix.diagonal (fun _ : n ↦ (1 : ℂ)) = 1 := Matrix.diagonal_one
        rw [hdiag1, ← Matrix.exists_mulVec_eq_zero_iff]
        refine ⟨w.ofLp, fun h0 ↦ hw0 (by ext i; exact congrFun h0 i), ?_⟩
        ext i; have h1 := congrArg (fun x : EuclideanSpace ℂ n ↦ x.ofLp i) hUw
        rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply] at h1
        simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
        exact sub_eq_zero.mpr h1.symm
      have h1_eq := (hδ₁ (hsub_ball k hk)).2.2.2.2.2.2 1 (Metric.mem_ball_self hr_pos) hroot1
      exact hkk₀ ((hθ_icc k (hsub₂ (hsub_ab hk))).2.2.2.mp h1_eq.symm)
  have hUc_ab : Continuous ((Set.Icc a' b').domRestrict U) :=
    continuousOn_iff_continuous_domRestrict.mp fun k hk ↦
      (hδ₁ (hsub_ball k hk)).1.continuousWithinAt
  have hAc_ab : Continuous ((Set.Icc a' b').domRestrict A) :=
    continuousOn_iff_continuous_domRestrict.mp fun k hk ↦
      (hδ₁ (hsub_ball k hk)).2.1.continuousWithinAt
  have hvc_ab : Continuous ((Set.Icc a' b').domRestrict v) :=
    continuousOn_iff_continuous_domRestrict.mp fun k hk ↦
      (hδ₁ (hsub_ball k hk)).2.2.1.continuousWithinAt
  have hPc_ab : Continuous ((Set.Icc a' b').domRestrict P) := by
    have hv_coord : ∀ i : n, Continuous (fun k : Set.Icc a' b' ↦ (v k.1).ofLp i) := fun i ↦
      (PiLp.continuous_apply 2 (fun _ : n ↦ ℂ) i).comp hvc_ab
    exact continuous_matrix fun i j ↦ (hv_coord i).mul (hv_coord j).star
  have hQc_ab : Continuous ((Set.Icc a' b').domRestrict Q) := continuous_const.sub hPc_ab
  have hUperpc_ab : ContinuousOn Uperp (Set.Icc a' b') :=
    continuousOn_iff_continuous_domRestrict.mpr ((hUc_ab.matrix_mul hQc_ab).sub hPc_ab)
  have hQAc_ab : ContinuousOn (fun k ↦ Q k * A k) (Set.Icc a' b') :=
    continuousOn_iff_continuous_domRestrict.mpr (hQc_ab.matrix_mul hAc_ab)
  have hperp_lim := tendsto_abelPoisson_integral_zero_of_no_zero (hak.trans hkb).le hUperpc_ab
    hUperp_mem hQAc_ab hg_cont hUperp_no
  let h_loc : ℝ → ℂ := fun k ↦ ⟪v k, (A k).toEuclideanLin (v k)⟫_ℂ * g k
  have hinner_cont :
      ContinuousOn (fun k ↦ ⟪v k, (A k).toEuclideanLin (v k)⟫_ℂ) (Set.Icc a' b') := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun k : Set.Icc a' b' ↦ ⟪v k.1, (A k.1).toEuclideanLin (v k.1)⟫_ℂ)
    have heq : (fun k : Set.Icc a' b' ↦ ⟪v k.1, (A k.1).toEuclideanLin (v k.1)⟫_ℂ) =
        fun k ↦ ∑ i : n, ∑ j : n, star ((v k.1).ofLp i) * A k.1 i j * (v k.1).ofLp j := by
      funext k
      have happly : ∀ i : n, ((A k.1).toEuclideanLin (v k.1)).ofLp i =
          ∑ j : n, A k.1 i j * (v k.1).ofLp j := fun i ↦ by
        rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply]
      simp only [PiLp.inner_apply, RCLike.inner_apply, Complex.star_def, happly, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heq]
    have hv_coord : ∀ r : n, Continuous (fun k : Set.Icc a' b' ↦ (v k.1).ofLp r) := fun r ↦
      (PiLp.continuous_apply 2 (fun _ : n ↦ ℂ) r).comp hvc_ab
    have hA_coord : ∀ i j : n, Continuous (fun k : Set.Icc a' b' ↦ A k.1 i j) := fun i j ↦
      (continuous_apply j).comp ((continuous_apply i).comp hAc_ab)
    have hsum_c : ∀ (s : Finset n) (f : n → Set.Icc a' b' → ℂ),
        (∀ i ∈ s, Continuous (f i)) → Continuous (fun k ↦ ∑ i ∈ s, f i k) := by
      intro s f hf
      classical
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hf a (Finset.mem_insert_self a s)).add
          (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    refine hsum_c Finset.univ _ fun i _ ↦ hsum_c Finset.univ _ fun j _ ↦ ?_
    exact ((hv_coord i).star.mul (hA_coord i j)).mul (hv_coord j)
  have hsub₂_ab : Set.Icc a' b' ⊆ Set.Icc (k₀ - δ₂) (k₀ + δ₂) := hsub_ab.trans hsub₂
  have hrank1_lim := tendsto_local_scalar_poisson_comp_theta hak hkb
    (fun k hk ↦ (hθ_icc k (hsub₂_ab hk)).2.2.1) (hθ'_cont.mono hsub₂_ab) hθ₀
    (fun k hk ↦ (hθ_icc k (hsub₂_ab hk)).2.1) hc₀_pos
    (hθ'_sign.imp (fun h k hk ↦ h k (hsub₂_ab hk)) (fun h k hk ↦ h k (hsub₂_ab hk)))
    (hinner_cont.mul hg_cont)
  have htarget_eq : (h_loc k₀ / ((|deriv θ k₀| : ℝ) : ℂ)) + 0 =
      (fixedRayleigh (U k₀) (A k₀) / (‖eigenvalueSpeed U k₀‖ : ℂ)) * g k₀ := by
    rw [add_zero, hrayleigh_k₀, hθ'_abs_speed]; dsimp [h_loc]; ring
  rw [← htarget_eq]
  refine (hrank1_lim.add hperp_lim).congr' ?_
  obtain ⟨M1, hM1⟩ := open scoped Matrix.Norms.Elementwise in
    isCompact_Icc.exists_bound_of_continuousOn hQAc_ab
  have hM1_nn : 0 ≤ M1 := open scoped Matrix.Norms.Elementwise in
    (norm_nonneg (Q a' * A a')).trans (hM1 a' ⟨le_rfl, (hak.trans hkb).le⟩)
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with t ht
  have ht_abs : |t| < 1 := abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩
  have hsplit_int : ∀ k ∈ Set.Icc a' b',
      (∑' m : ℤ, (t ^ m.natAbs : ℂ) * (U k ^ m * A k).trace) =
        ((((1 - t ^ 2 : ℝ) / ‖(t : ℂ) - Complex.exp (Complex.I * (θ k : ℂ))‖ ^ 2 : ℝ) : ℂ) *
          ⟪v k, (A k).toEuclideanLin (v k)⟫_ℂ) +
          ∑' m : ℤ, (t ^ m.natAbs : ℂ) * (Uperp k ^ m * (Q k * A k)).trace := fun k hk ↦ by
    have hspl := unitary_rankOne_splitting (A := A k) (hU k)
      (hδ₁ (hsub_ball k hk)).2.2.2.1 (hδ₁ (hsub_ball k hk)).2.2.2.2.2.1
      (hδ₁ (hsub_ball k hk)).2.2.2.2.1
    have hsum_scalar : Summable (fun m : ℤ ↦
        (t ^ m.natAbs : ℂ) * (μ k) ^ m * ⟪v k, (A k).toEuclideanLin (v k)⟫_ℂ) :=
      ((hasSum_scalar_abelPoisson ht_abs
        (hδ₁ (hsub_ball k hk)).2.2.2.2.2.1).mul_right
        ⟪v k, (A k).toEuclideanLin (v k)⟫_ℂ).summable
    have hQA_entry : ∀ i j : n, ‖(Q k * A k) i j‖ ≤ M1 := by
      open scoped Matrix.Norms.Elementwise in exact (Matrix.norm_le_iff hM1_nn).mp (hM1 k hk)
    have hsum_perp : Summable (fun m : ℤ ↦
        (t ^ m.natAbs : ℂ) * (Uperp k ^ m * (Q k * A k)).trace) :=
      Summable.of_norm_bounded ((summable_abs_pow_natAbs ht_abs).mul_right
        ((Fintype.card n : ℝ) ^ 2 * M1)) fun m ↦ by
        rw [norm_mul, norm_pow, Complex.norm_real]
        exact mul_le_mul_of_nonneg_left
          (norm_trace_zpow_mul_le_at (hUperp_mem k hk) hM1_nn hQA_entry m) (by positivity)
    have htsum_add := hsum_scalar.tsum_add hsum_perp
    have hcongr_lhs :
        (∑' m : ℤ, (t ^ m.natAbs : ℂ) * (U k ^ m * A k).trace) =
          (∑' m : ℤ, (t ^ m.natAbs : ℂ) * (μ k) ^ m * ⟪v k, (A k).toEuclideanLin (v k)⟫_ℂ) +
            ∑' m : ℤ, (t ^ m.natAbs : ℂ) * (Uperp k ^ m * (Q k * A k)).trace := by
      rw [← htsum_add]
      exact tsum_congr fun m ↦ by rw [hspl.2.1 m]; ring
    have hscalar_val :=
      (hasSum_scalar_abelPoisson ht_abs (hδ₁ (hsub_ball k hk)).2.2.2.2.2.1).tsum_eq
    rw [hcongr_lhs, (hasSum_scalar_abelPoisson ht_abs
      (hδ₁ (hsub_ball k hk)).2.2.2.2.2.1).summable.tsum_mul_right, hscalar_val,
      (hθ_icc k (hsub₂_ab hk)).1]
  have hden_ne : ∀ k ∈ Set.Icc a' b',
      ‖(t : ℂ) - Complex.exp (Complex.I * (θ k : ℂ))‖ ^ 2 ≠ 0 := fun k _ ↦
    pow_ne_zero 2 fun h0 ↦ by
      have hn := congrArg norm (sub_eq_zero.mp (norm_eq_zero.mp h0))
      rw [Complex.norm_real, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
        Real.norm_eq_abs] at hn
      linarith [abs_lt.mp ht_abs]
  have hθ_cont_ab : ContinuousOn θ (Set.Icc a' b') := fun k hk ↦
    (hθ_icc k (hsub₂_ab hk)).2.2.1.continuousAt.continuousWithinAt
  have hnorm_cont : ContinuousOn
      (fun k ↦ ‖(t : ℂ) - Complex.exp (Complex.I * (θ k : ℂ))‖ ^ 2) (Set.Icc a' b') :=
    ((continuousOn_const.sub (Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hθ_cont_ab)))).norm
      ).pow 2
  have hcont_rank1 : ContinuousOn (fun k ↦
      ((1 / (2 * Real.pi : ℂ)) *
        (((1 - t ^ 2 : ℝ) / ‖(t : ℂ) - Complex.exp (Complex.I * (θ k : ℂ))‖ ^ 2 : ℝ) : ℂ)) *
        h_loc k) (Set.Icc a' b') :=
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn <|
      continuousOn_const.div hnorm_cont hden_ne)).mul (hinner_cont.mul hg_cont)
  have htsum_perp_cont : ContinuousOn
      (fun k ↦ ∑' m : ℤ, (t ^ m.natAbs : ℂ) * (Uperp k ^ m * (Q k * A k)).trace)
      (Set.Icc a' b') := by
    refine continuousOn_tsum (u := fun m : ℤ ↦ |t| ^ m.natAbs * ((Fintype.card n : ℝ) ^ 2 * M1))
      (fun m ↦ continuousOn_const.mul ?_) ((summable_abs_pow_natAbs ht_abs).mul_right _)
      fun m k hk ↦ ?_
    · rw [continuousOn_iff_continuous_domRestrict] at hUperpc_ab hQAc_ab ⊢
      exact ((continuous_zpow_unitary hUperpc_ab (fun k ↦ hUperp_mem k.1 k.2) m).matrix_mul
        hQAc_ab).matrix_trace
    · have hQA_entry : ∀ i j : n, ‖(Q k * A k) i j‖ ≤ M1 := by
        open scoped Matrix.Norms.Elementwise in exact (Matrix.norm_le_iff hM1_nn).mp (hM1 k hk)
      rw [norm_mul, norm_pow, Complex.norm_real]
      exact mul_le_mul_of_nonneg_left
        (norm_trace_zpow_mul_le_at (hUperp_mem k hk) hM1_nn hQA_entry m) (by positivity)
  have hcont_perp : ContinuousOn (fun k ↦
      (1 / (2 * Real.pi : ℂ)) *
        ((∑' m : ℤ, (t ^ m.natAbs : ℂ) * (Uperp k ^ m * (Q k * A k)).trace) * g k))
      (Set.Icc a' b') :=
    continuousOn_const.mul (htsum_perp_cont.mul hg_cont)
  have hab' := (hak.trans hkb).le
  have h1_int : IntervalIntegrable (fun k ↦
      ((1 / (2 * Real.pi : ℂ)) *
        (((1 - t ^ 2 : ℝ) / ‖(t : ℂ) - Complex.exp (Complex.I * (θ k : ℂ))‖ ^ 2 : ℝ) : ℂ)) *
        h_loc k) volume a' b' :=
    hcont_rank1.intervalIntegrable_of_Icc hab'
  have h2_int : IntervalIntegrable (fun k ↦
      (1 / (2 * Real.pi : ℂ)) *
        ((∑' m : ℤ, (t ^ m.natAbs : ℂ) * (Uperp k ^ m * (Q k * A k)).trace) * g k))
      volume a' b' :=
    hcont_perp.intervalIntegrable_of_Icc hab'
  have hadd_i := intervalIntegral.integral_add h1_int h2_int
  change (∫ k in a'..b',
      ((1 / (2 * Real.pi : ℂ)) *
        (((1 - t ^ 2 : ℝ) / ‖(t : ℂ) - Complex.exp (Complex.I * (θ k : ℂ))‖ ^ 2 : ℝ) : ℂ)) *
        h_loc k) +
      (1 / (2 * Real.pi : ℂ)) *
        ∫ k in a'..b', (∑' m : ℤ, (t ^ m.natAbs : ℂ) * (Uperp k ^ m * (Q k * A k)).trace) * g k =
    (1 / (2 * Real.pi : ℂ)) *
      ∫ k in a'..b', (∑' m : ℤ, (t ^ m.natAbs : ℂ) * (U k ^ m * A k).trace) * g k
  simp_rw [← intervalIntegral.integral_const_mul]
  rw [← hadd_i]
  refine intervalIntegral.integral_congr fun k hk ↦ ?_
  have hk_icc : k ∈ Set.Icc a' b' := Set.uIcc_of_le hab' ▸ hk
  rw [hsplit_int k hk_icc]; dsimp [h_loc]; ring

end Papers.arxiv_2505_14947

end

end
