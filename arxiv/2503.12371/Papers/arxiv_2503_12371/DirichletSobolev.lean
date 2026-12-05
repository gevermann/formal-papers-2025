module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrei Stan, "Localization of critical points in annular conical sets via the method of Nehari
manifold", arXiv:2503.12371 (v1), https://arxiv.org/abs/2503.12371. Original paper copyright (c)
2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Sobolev.IntervalWirtinger
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2503_12371.AnnularNehari
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.W1p.Interval.Basic
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
public import TauCeti.Analysis.Sobolev.W1p.Interval.Trace

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus

/-!
# Energetic Sobolev Space $H_0^1(0, 1)$, Continuous Embedding, and Wirtinger Inequality

This module constructs the energetic Hilbert space $H_0^1(0, 1)$ used in Section 3 of Andrei Stan,
*"Localization of critical points in annular conical sets via the method of Nehari manifold"*
(`arXiv:2503.12371v1`, lines 413–435, 463):

1. **Energetic Hilbert space `DirH01` ($H_0^1(0, 1)$)**: built over the canonical Sobolev space
   `TauCeti.W1p0 volume ⟨Set.Ioo 0 1, isOpen_Ioo⟩ 2` with the Dirichlet inner product
   $\langle u, v \rangle_{H_0^1} = \int_0^1 u'(t) v'(t)\,dt$, completeness (`CompleteSpace DirH01`),
   and the continuous boundary-vanishing representative `DirH01.valCLM : DirH01 →L[ℝ] C([0, 1], ℝ)`.
2. **Sup-norm embedding (`\label{scufundare}`)**: $\sup_{t \in [0, 1]} |u(t)| \le |u|_{H_0^1}$
   (`DirH01.norm_val_le`, `DirH01.abs_val_le`).
3. **Wirtinger's inequality (`\label{Wirtinger}`)**:
   $\int_0^1 u(t)^2\,dt \le \pi^{-2} |u|_{H_0^1}^2$ (`DirH01.wirtinger_ineq`).
4. **Sine eigenfunction `sinPiDirH01`**: the explicit element $t \mapsto \sin(\pi t)$ in
   `DirH01` with `sinPiDirH01.val t = Real.sin (Real.pi * t.1)`.

## Main declarations

- `Papers.«arxiv-2503.12371».unitIoo`, `Papers.«arxiv-2503.12371».DirH01`,
  `Papers.«arxiv-2503.12371».DirH01.valCLM`, `Papers.«arxiv-2503.12371».DirH01.val`,
  `Papers.«arxiv-2503.12371».DirH01.val_eq_integral_deriv`,
  `Papers.«arxiv-2503.12371».DirH01.norm_val_le`, `Papers.«arxiv-2503.12371».DirH01.abs_val_le`,
  `Papers.«arxiv-2503.12371».DirH01.wirtinger_ineq`,
  `Papers.«arxiv-2503.12371».sinPiDirH01`, `Papers.«arxiv-2503.12371».val_sinPiDirH01`.

## Source correspondence

Read against `main.tex` (`arXiv:2503.12371v1`, Section 3):
- Lines 413–415: `DirH01` and its `InnerProductSpace ℝ` / `CompleteSpace` instances.
- Lines 428–431 (`\label{scufundare}`): `DirH01.norm_val_le`, `DirH01.abs_val_le`.
- Lines 432–435 (`\label{Wirtinger}`): `DirH01.wirtinger_ineq`.
- Line 463: `sinPiDirH01`, `val_sinPiDirH01`.

-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff Distributions ENNReal InnerProductSpace

namespace Papers.arxiv_2503_12371

/-! ### Energetic Hilbert space $H_0^1(0, 1)$ -/

section EnergeticSobolev

/-- The open unit interval `(0, 1)` as an object of `TopologicalSpace.Opens ℝ`. -/
abbrev unitIoo : Opens ℝ := ⟨Ioo 0 1, isOpen_Ioo⟩

/-- The Sobolev space $H_0^1(0, 1)$ equipped with the energetic (Dirichlet) inner product
$\langle u, v \rangle_{H_0^1} = \int_0^1 u'(t) v'(t)\,dt$, built over the canonical Sobolev space
`TauCeti.W1p0 volume unitIoo 2`. -/
@[ext] structure DirH01 where
  /-- Underlying element of `TauCeti.W1p0 volume unitIoo 2`. -/
  toW1p0 : TauCeti.W1p0 volume unitIoo 2

namespace DirH01

noncomputable section

/-- View `u : DirH01` in the ambient Sobolev space `TauCeti.W1p volume unitIoo 2`. -/
abbrev toW1p (u : DirH01) : TauCeti.W1p volume unitIoo 2 :=
  (u.toW1p0 : TauCeti.W1p volume unitIoo 2)

/-- The weak derivative `u' ∈ L²(0, 1)` of `u : DirH01`. -/
abbrev derivLp (u : DirH01) : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  TauCeti.W1p.gradient u.toW1p

/-- The value class `u ∈ L²(0, 1)` of `u : DirH01`. -/
abbrev valueLp (u : DirH01) : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  TauCeti.W1p.value u.toW1p

instance instZero : Zero DirH01 where zero := ⟨0⟩
instance instAdd : Add DirH01 where add u v := ⟨u.toW1p0 + v.toW1p0⟩
instance instNeg : Neg DirH01 where neg u := ⟨-u.toW1p0⟩
instance instSub : Sub DirH01 where sub u v := ⟨u.toW1p0 - v.toW1p0⟩
instance instSMulNat : SMul ℕ DirH01 where smul n u := ⟨n • u.toW1p0⟩
instance instSMulInt : SMul ℤ DirH01 where smul n u := ⟨n • u.toW1p0⟩
instance instSMulReal : SMul ℝ DirH01 where smul c u := ⟨c • u.toW1p0⟩

instance instAddCommGroup : AddCommGroup DirH01 where
  add_assoc u v w := by ext1; exact add_assoc _ _ _
  zero_add u := by ext1; exact zero_add _
  add_zero u := by ext1; exact add_zero _
  nsmul n u := n • u
  nsmul_zero u := by ext1; exact zero_nsmul _
  nsmul_succ n u := by ext1; exact succ_nsmul _ _
  zsmul n u := n • u
  zsmul_zero' u := by ext1; exact zero_zsmul _
  zsmul_succ' n u := by ext1; exact SubNegMonoid.zsmul_succ' n u.toW1p0
  zsmul_neg' n u := by ext1; exact SubNegMonoid.zsmul_neg' n u.toW1p0
  neg_add_cancel u := by ext1; exact neg_add_cancel _
  add_comm u v := by ext1; exact add_comm _ _
  sub_eq_add_neg u v := by ext1; exact sub_eq_add_neg _ _

instance instModuleReal : Module ℝ DirH01 where
  one_smul u := by ext1; exact one_smul _ _
  mul_smul a b u := by ext1; exact mul_smul _ _ _
  smul_zero a := by ext1; exact smul_zero _
  smul_add a u v := by ext1; exact smul_add _ _ _
  add_smul a b u := by ext1; exact add_smul _ _ _
  zero_smul u := by ext1; exact zero_smul _ _

theorem toW1p_def (u : DirH01) :
    u.toW1p = (u.toW1p0 : TauCeti.W1p volume unitIoo 2) := rfl
@[simp] theorem derivLp_def (u : DirH01) :
    u.derivLp = TauCeti.W1p.gradient u.toW1p := rfl
@[simp] theorem valueLp_def (u : DirH01) :
    u.valueLp = TauCeti.W1p.value u.toW1p := rfl
@[simp] theorem toW1p_zero : (0 : DirH01).toW1p = 0 := rfl
@[simp] theorem toW1p_add (u v : DirH01) : (u + v).toW1p = u.toW1p + v.toW1p := rfl
@[simp] theorem toW1p_neg (u : DirH01) : (-u).toW1p = -u.toW1p := rfl
@[simp] theorem toW1p_sub (u v : DirH01) : (u - v).toW1p = u.toW1p - v.toW1p := rfl
@[simp] theorem toW1p_smul (c : ℝ) (u : DirH01) : (c • u).toW1p = c • u.toW1p := rfl

private lemma abs_integral_deriv_le (u : DirH01) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |∫ s in (0 : ℝ)..t, u.derivLp s| ≤ ‖u.derivLp‖ := by
  have hint_sq_01 : IntegrableOn (fun s ↦ (u.derivLp s) ^ 2) (Ioo (0 : ℝ) 1) volume := by
    have h2 : Integrable (fun s ↦ ‖u.derivLp s‖ ^ (2 : ℝ)) (volume.restrict (Ioo (0 : ℝ) 1)) :=
      (Lp.memLp u.derivLp).integrable_norm_rpow (by norm_num) (by norm_num)
    exact h2.congr (Filter.Eventually.of_forall fun s ↦ by simp)
  have hint_sq_Ioc01 : IntegrableOn (fun s ↦ (u.derivLp s) ^ 2) (Ioc (0 : ℝ) 1) volume := by
    rwa [integrableOn_Ioc_iff_integrableOn_Ioo]
  have hint_sq : IntegrableOn (fun s ↦ (u.derivLp s) ^ 2) (Ioc (0 : ℝ) t) volume :=
    hint_sq_Ioc01.mono_set (Ioc_subset_Ioc_right ht1)
  have hint_abs01 : IntegrableOn (fun s ↦ |u.derivLp s|) (Ioo (0 : ℝ) 1) volume :=
    ((Lp.memLp u.derivLp).integrable (by norm_num)).norm
  have hint_abs_Ioc01 : IntegrableOn (fun s ↦ |u.derivLp s|) (Ioc (0 : ℝ) 1) volume := by
    rwa [integrableOn_Ioc_iff_integrableOn_Ioo]
  have hint_abs : IntegrableOn (fun s ↦ |u.derivLp s|) (Ioc (0 : ℝ) t) volume :=
    hint_abs_Ioc01.mono_set (Ioc_subset_Ioc_right ht1)
  have h_amgm (c : ℝ) (hc : 0 < c) :
      2 * |∫ s in (0 : ℝ)..t, u.derivLp s| ≤ c + c⁻¹ * ‖u.derivLp‖ ^ 2 := by
    rw [integral_of_le ht0]
    have h1 : |∫ s in Ioc (0 : ℝ) t, u.derivLp s| ≤ ∫ s in Ioc (0 : ℝ) t, |u.derivLp s| :=
      abs_integral_le_integral_abs
    have h2 : ∫ s in Ioc (0 : ℝ) t, (2 * |u.derivLp s|) ≤
        ∫ s in Ioc (0 : ℝ) t, (c + c⁻¹ * (u.derivLp s) ^ 2) := by
      refine integral_mono (hint_abs.const_mul 2)
        ((integrableOn_const (by simp)).add (hint_sq.const_mul c⁻¹)) fun s ↦ ?_
      have hsq : 0 ≤ (c - |u.derivLp s|) ^ 2 := sq_nonneg _
      have hmul := mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hc.le)
      have hcc : c⁻¹ * (c - |u.derivLp s|) ^ 2 =
          c - 2 * |u.derivLp s| + c⁻¹ * (u.derivLp s) ^ 2 := by
        rw [sub_sq, sq_abs]
        field_simp [hc.ne']
      rw [hcc] at hmul
      linarith
    rw [MeasureTheory.integral_const_mul,
      integral_add (integrableOn_const (by simp)) (hint_sq.const_mul c⁻¹),
      MeasureTheory.integral_const, MeasureTheory.integral_const_mul, Measure.real_def,
      Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal ht0,
      smul_eq_mul] at h2
    have h_int_le : ∫ s in Ioc (0 : ℝ) t, (u.derivLp s) ^ 2 ≤ ‖u.derivLp‖ ^ 2 := by
      have hnorm : ‖u.derivLp‖ ^ 2 = ∫ s in Ioc (0 : ℝ) 1, (u.derivLp s) ^ 2 := by
        rw [integral_Ioc_eq_integral_Ioo, ← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
        simp [sq]
      rw [hnorm]
      exact setIntegral_mono_set hint_sq_Ioc01
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall (Ioc_subset_Ioc_right ht1))
    have hc_le : t * c ≤ c := by nlinarith
    have hinv_le : c⁻¹ * ∫ s in Ioc (0 : ℝ) t, (u.derivLp s) ^ 2 ≤ c⁻¹ * ‖u.derivLp‖ ^ 2 :=
      mul_le_mul_of_nonneg_left h_int_le (inv_nonneg.mpr hc.le)
    linarith
  rcases eq_or_lt_of_le (norm_nonneg u.derivLp) with h0 | hpos
  · rw [← h0]
    by_contra! hgt
    have he := h_amgm (|∫ s in (0 : ℝ)..t, u.derivLp s|) (by linarith)
    rw [← h0] at he
    norm_num at he
    linarith
  · have he := h_amgm ‖u.derivLp‖ hpos
    have hcancel : ‖u.derivLp‖⁻¹ * ‖u.derivLp‖ ^ 2 = ‖u.derivLp‖ := by
      field_simp [hpos.ne']
    rw [hcancel] at he
    linarith

/-- Poincaré inequality on `(0, 1)`: `‖u.valueLp‖ ≤ ‖u.derivLp‖` for every `u : DirH01`. -/
theorem norm_valueLp_le_norm_derivLp (u : DirH01) : ‖u.valueLp‖ ≤ ‖u.derivLp‖ := by
  refine sq_le_sq₀ (norm_nonneg u.valueLp) (norm_nonneg u.derivLp) |>.mp ?_
  have hv_sq : ‖u.valueLp‖ ^ 2 = ∫ t in Ioo (0 : ℝ) 1, (u.valueLp t) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    simp [sq]
  rw [hv_sq]
  have hae := TauCeti.W1p.value_ae_eq_intervalIntegral_gradient_of_mem_w1p0Submodule u.toW1p0.2
  have hle_ae : (fun t ↦ (u.valueLp t) ^ 2) ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun _ ↦ ‖u.derivLp‖ ^ 2 := by
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    rw [ht]
    have hab := abs_integral_deriv_le u hmem.1.le hmem.2.le
    nlinarith [abs_nonneg (∫ s in (0 : ℝ)..t, u.derivLp s), sq_abs (∫ s in (0 : ℝ)..t, u.derivLp s)]
  have hval_sq_int : IntegrableOn (fun t ↦ (u.valueLp t) ^ 2) (Ioo (0 : ℝ) 1) volume := by
    have h2 : Integrable (fun s ↦ ‖u.valueLp s‖ ^ (2 : ℝ)) (volume.restrict (Ioo (0 : ℝ) 1)) :=
      (Lp.memLp u.valueLp).integrable_norm_rpow (by norm_num) (by norm_num)
    exact h2.congr (Filter.Eventually.of_forall fun s ↦ by simp)
  calc
    ∫ t in Ioo (0 : ℝ) 1, (u.valueLp t) ^ 2 ≤ ∫ _ in Ioo (0 : ℝ) 1, ‖u.derivLp‖ ^ 2 :=
      integral_mono_ae hval_sq_int (integrableOn_const (by simp)) hle_ae
    _ = ‖u.derivLp‖ ^ 2 := by simp [Measure.real, Real.volume_Ioo]

/-- An element of `DirH01` with zero weak derivative is identically zero. -/
theorem eq_zero_of_derivLp_eq_zero {u : DirH01} (h : u.derivLp = 0) : u = 0 := by
  have hv0 : u.valueLp = 0 := norm_le_zero_iff.mp <| by
    have hle := norm_valueLp_le_norm_derivLp u
    rw [h, norm_zero] at hle
    exact hle
  ext1
  apply Subtype.ext
  apply TauCeti.W1p.ext_value
  dsimp only [valueLp] at hv0
  rw [hv0, ← TauCeti.W1p.valueL_apply]
  exact (map_zero (TauCeti.W1p.valueL (mu := volume) (Omega := unitIoo) (p := 2))).symm

/-- `InnerProductSpace.Core` defining the energetic inner product
`⟪u, v⟫_ℝ = ⟪u.derivLp, v.derivLp⟫_ℝ` on `DirH01`. -/
@[instance_reducible] def dirCore : InnerProductSpace.Core ℝ DirH01 where
  inner u v := ⟪u.derivLp, v.derivLp⟫_ℝ
  conj_inner_symm u v := by
    simp only [starRingEnd_apply, star_trivial]
    exact real_inner_comm _ _
  re_inner_nonneg u := by
    rw [RCLike.re_to_real]
    exact real_inner_self_nonneg
  definite u h := eq_zero_of_derivLp_eq_zero (inner_self_eq_zero.mp h)
  add_left u v w := by
    have hadd : (u + v).derivLp = u.derivLp + v.derivLp := by
      dsimp only [derivLp]
      rw [← TauCeti.W1p.gradientL_apply, ← TauCeti.W1p.gradientL_apply,
        ← TauCeti.W1p.gradientL_apply, toW1p_add, map_add]
    change ⟪(u + v).derivLp, w.derivLp⟫_ℝ = ⟪u.derivLp, w.derivLp⟫_ℝ + ⟪v.derivLp, w.derivLp⟫_ℝ
    rw [hadd, inner_add_left]
  smul_left u v c := by
    have hsm : (c • u).derivLp = c • u.derivLp := by
      dsimp only [derivLp]
      rw [← TauCeti.W1p.gradientL_apply, ← TauCeti.W1p.gradientL_apply, toW1p_smul, map_smul]
    change ⟪(c • u).derivLp, v.derivLp⟫_ℝ = starRingEnd ℝ c * ⟪u.derivLp, v.derivLp⟫_ℝ
    rw [hsm, inner_smul_left, starRingEnd_apply, star_trivial]

attribute [local instance] dirCore

instance instNormedAddCommGroup : NormedAddCommGroup DirH01 :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ) (F := DirH01)

instance instInnerProductSpace : InnerProductSpace ℝ DirH01 :=
  InnerProductSpace.ofCore dirCore.toCore

/-- Explicit inner-product formula `⟪u, v⟫_ℝ = ⟪u.derivLp, v.derivLp⟫_ℝ`. -/
theorem inner_def (u v : DirH01) : ⟪u, v⟫_ℝ = ⟪u.derivLp, v.derivLp⟫_ℝ := rfl

/-- Explicit norm formula `‖u‖ = ‖u.derivLp‖`. -/
theorem norm_def (u : DirH01) : ‖u‖ = ‖u.derivLp‖ := by
  refine sq_le_sq₀ (norm_nonneg u) (norm_nonneg u.derivLp) |>.mp ?_ |>.antisymm
    (sq_le_sq₀ (norm_nonneg u.derivLp) (norm_nonneg u) |>.mp ?_)
  · rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_def]
  · rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_def]

/-- Explicit integral formula for the energetic inner product on `DirH01`. -/
theorem inner_eq_integral (u v : DirH01) :
    ⟪u, v⟫_ℝ = ∫ t in Ioo (0 : ℝ) 1, u.derivLp t * v.derivLp t := by
  rw [inner_def, L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  simp [RCLike.inner_apply, mul_comm]

/-- Explicit integral formula for the squared energetic norm `‖u‖ ^ 2` on `DirH01`. -/
theorem norm_sq_eq_integral (u : DirH01) :
    ‖u‖ ^ 2 = ∫ t in Ioo (0 : ℝ) 1, (u.derivLp t) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_integral]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  ring

/-- The inclusion `u ↦ u.toW1p` into `TauCeti.W1p volume unitIoo 2` is bounded linear with
norm `≤ 2`. -/
def toW1pCLM : DirH01 →L[ℝ] TauCeti.W1p volume unitIoo 2 :=
  LinearMap.mkContinuous
    { toFun := fun u : DirH01 ↦ u.toW1p
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    2 fun u ↦ by
      calc
        ‖u.toW1p‖ ≤ ‖u.valueLp‖ + ‖u.derivLp‖ :=
          TauCeti.W1p.norm_le_norm_value_add_norm_gradient u.toW1p
        _ ≤ ‖u.derivLp‖ + ‖u.derivLp‖ :=
          add_le_add_left (norm_valueLp_le_norm_derivLp u) _
        _ = 2 * ‖u‖ := by rw [norm_def]; ring

theorem opNorm_toW1pCLM_le : ‖toW1pCLM‖ ≤ 2 :=
  LinearMap.mkContinuous_norm_le _ zero_le_two _

instance instCompleteSpace : CompleteSpace DirH01 := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hW_cauchy : CauchySeq (fun n ↦ (u n).toW1p) :=
    toW1pCLM.uniformContinuous.comp_cauchySeq hu
  obtain ⟨w, hw⟩ :=
    (TauCeti.w1pSubmodule volume unitIoo 2).isClosed.completeSpace_coe.complete hW_cauchy
  have hw0 : w ∈ TauCeti.w1p0Submodule volume unitIoo 2 :=
    (TauCeti.w1p0Submodule volume unitIoo 2).isClosed.mem_of_tendsto hw
      (Eventually.of_forall fun n ↦ (u n).toW1p0.2)
  refine ⟨⟨⟨w, hw0⟩⟩, ?_⟩
  have hw' := Metric.tendsto_nhds.mp hw
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hw' ε hε] with n hn
  have h1 : dist (u n) ⟨⟨w, hw0⟩⟩ = ‖(u n - ⟨⟨w, hw0⟩⟩).derivLp‖ :=
    (dist_eq_norm _ _).trans (norm_def _)
  have h2 : (u n - ⟨⟨w, hw0⟩⟩).derivLp = TauCeti.W1p.gradient ((u n).toW1p - w) := by
    rw [derivLp_def, toW1p_sub, TauCeti.W1p.gradient_sub]
  rw [h1, h2]
  exact (TauCeti.W1p.norm_gradient_le _).trans_lt ((dist_eq_norm _ _).symm.trans_lt hn)

/-- Continuous representative `u.val ∈ C([0, 1], ℝ)` of `u : DirH01` as a bounded linear map. -/
def valCLM : DirH01 →L[ℝ] C(Icc (0 : ℝ) 1, ℝ) :=
  (TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one).comp toW1pCLM

/-- Evaluation of `u : DirH01` as a continuous function on `[0, 1]`. -/
def val (u : DirH01) : C(Icc (0 : ℝ) 1, ℝ) := valCLM u

theorem val_def (u : DirH01) :
    u.val = TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one u.toW1p := rfl

@[simp] theorem val_zero_func : (0 : DirH01).val = 0 := map_zero valCLM
@[simp] theorem val_add (u v : DirH01) : (u + v).val = u.val + v.val := map_add valCLM u v
@[simp] theorem val_sub (u v : DirH01) : (u - v).val = u.val - v.val := map_sub valCLM u v
@[simp] theorem val_neg (u : DirH01) : (-u).val = -u.val := map_neg valCLM u
@[simp] theorem val_smul (c : ℝ) (u : DirH01) : (c • u).val = c • u.val := map_smul valCLM c u

/-- Left Dirichlet boundary condition `u(0) = 0`. -/
@[simp] theorem val_left (u : DirH01) : u.val ⟨0, le_rfl, zero_le_one⟩ = 0 := by
  rw [val_def]
  have h := TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule zero_lt_one u.toW1p0.2
  rw [TauCeti.W1p.intervalTraceL_apply] at h
  exact (Prod.ext_iff.mp h).1

/-- Right Dirichlet boundary condition `u(1) = 0`. -/
@[simp] theorem val_right (u : DirH01) : u.val ⟨1, zero_le_one, le_rfl⟩ = 0 := by
  rw [val_def]
  have h := TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule zero_lt_one u.toW1p0.2
  rw [TauCeti.W1p.intervalTraceL_apply] at h
  exact (Prod.ext_iff.mp h).2

/-- Almost-everywhere agreement between `u.valueLp` and `u.val` on `(0, 1)`. -/
theorem valueLp_ae_eq_val (u : DirH01) :
    u.valueLp =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun t ↦ u.val (projIcc 0 1 zero_le_one t) :=
  TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one u.toW1p

/-- Fundamental theorem of calculus representation `u(t) = ∫_0^t u'(s) ds` for `t ∈ [0, 1]`. -/
theorem val_eq_integral_deriv (u : DirH01) (t : Icc (0 : ℝ) 1) :
    u.val t = ∫ s in (0 : ℝ)..t.1, u.derivLp s := by
  have h := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one u.toW1p
    ⟨0, le_rfl, zero_le_one⟩ t
  have h0 : u.val ⟨0, le_rfl, zero_le_one⟩ = 0 := val_left u
  rw [val_def] at h0 ⊢
  rw [h0, sub_zero] at h
  exact h.symm

/-- Continuous embedding `H_0^1(0, 1) ↪ C[0, 1]` (`\eqref{scufundare}`): `‖u.val‖ ≤ ‖u‖`. -/
theorem norm_val_le (u : DirH01) : ‖u.val‖ ≤ ‖u‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg u)]
  intro t
  rw [val_eq_integral_deriv, Real.norm_eq_abs, norm_def]
  exact abs_integral_deriv_le u t.2.1 t.2.2

/-- Pointwise supremum bound `|u(t)| ≤ ‖u‖` for every `t ∈ [0, 1]`. -/
theorem abs_val_le (u : DirH01) (t : Icc (0 : ℝ) 1) : |u.val t| ≤ ‖u‖ :=
  (u.val.norm_coe_le_norm t).trans (norm_val_le u)

/-- **Wirtinger's inequality on $H_0^1(0, 1)$ (`\label{Wirtinger}`)**:
$\int_0^1 u(t)^2\,dt \le \pi^{-2} |u|_{H_0^1}^2$ for every `u : DirH01`. -/
theorem wirtinger_ineq (u : DirH01) :
    ∫ t in Ioo (0 : ℝ) 1, (u.val (projIcc 0 1 zero_le_one t)) ^ 2 ≤
      (1 / Real.pi ^ 2) * ‖u‖ ^ 2 := by
  have h0 : TauCeti.W1p.intervalTraceL (p := 2) zero_lt_one u.toW1p = (0, 0) :=
    TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule zero_lt_one u.toW1p0.2
  have hw := TauCeti.W1p.integral_intervalRepresentativeL_sq_le_wirtinger (hab := zero_lt_one)
    u.toW1p h0
  simp only [sub_zero, ← val_def, integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, one_div, inv_pow] at hw
  rwa [norm_sq_eq_integral, one_div]

end

end DirH01

/-! ### Sine eigenfunction $t \mapsto \sin(\pi t)$ in `DirH01` -/

section SineEigenfunction

noncomputable section

/-- Any continuous function `g : ℝ → ℝ` is `MemLp 2` on `(0, 1)`. -/
theorem memLp_two_Ioo_of_continuous {g : ℝ → ℝ} (hg : Continuous g) :
    MemLp g 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  rw [memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable.restrict]
  exact ((hg.norm.pow 2).integrableOn_Icc).mono_set Ioo_subset_Icc_self

/-- A everywhere-differentiable scalar function has directional derivative `g' t` in direction
`1`. -/
theorem hasLineDerivAt_one_of_hasDerivAt {g g' : ℝ → ℝ} (h : ∀ t : ℝ, HasDerivAt g (g' t) t)
    (t : ℝ) : HasLineDerivAt ℝ g (g' t) t 1 := by
  have hc : HasDerivAt (fun s : ℝ ↦ g (t + s)) (g' (t + 0)) 0 := (h (t + 0)).comp_const_add t
  simpa [HasLineDerivAt] using hc

/-- The sine eigenfunction $t \mapsto \sin(\pi t)$ as an element of `DirH01`. -/
def sinPiDirH01 : DirH01 := by
  have hf_cont : Continuous (fun t : ℝ ↦ Real.sin (Real.pi * t)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hg_cont : Continuous (fun t : ℝ ↦ Real.pi * Real.cos (Real.pi * t)) :=
    continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hf_mem := memLp_two_Ioo_of_continuous hf_cont
  have hg_mem := memLp_two_Ioo_of_continuous hg_cont
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.sin (Real.pi * s))
      (Real.pi * Real.cos (Real.pi * t)) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ Real.pi * s) Real.pi t := by
      simpa using (hasDerivAt_id' t).const_mul Real.pi
    refine ((Real.hasDerivAt_sin (Real.pi * t)).comp t hlin).congr_deriv ?_
    ring
  have hweak : TauCeti.HasWeakFDerivOn volume unitIoo (fun t : ℝ ↦ Real.sin (Real.pi * t))
      (fun t ↦ innerSL ℝ (Real.pi * Real.cos (Real.pi * t))) := by
    apply TauCeti.hasWeakFDerivOn_iff.2
    intro c
    have hline : TauCeti.HasWeakLineDerivOn volume unitIoo
        (fun t : ℝ ↦ Real.sin (Real.pi * t)) (fun t : ℝ ↦ Real.pi * Real.cos (Real.pi * t)) 1 :=
      TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
        (hf_cont.locallyIntegrable.locallyIntegrableOn (s := unitIoo))
        (hg_cont.locallyIntegrable.locallyIntegrableOn (s := unitIoo))
        (fun t _ ↦ hasLineDerivAt_one_of_hasDerivAt hderiv t)
    simpa [Pi.smul_def, smul_eq_mul, real_inner_comm, mul_comm] using hline.smul_direction c
  let w : TauCeti.W1p volume unitIoo 2 :=
    TauCeti.W1p.mk (hf_mem.toLp _) (hg_mem.toLp _)
      ((hweak.congr_ae hf_mem.coeFn_toLp.symm).congr_ae_deriv
        (by filter_upwards [hg_mem.coeFn_toLp] with t ht; rw [ht]))
  have hw0 : w ∈ TauCeti.w1p0Submodule volume unitIoo 2 := by
    rw [TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) zero_lt_one,
      TauCeti.W1p.intervalTraceL_apply]
    let wC : C(Icc (0 : ℝ) 1, ℝ) :=
      ⟨fun x ↦ Real.sin (Real.pi * x.1), hf_cont.comp continuous_subtype_val⟩
    have hrep : TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one w = wC := by
      rw [TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one]
      have hval : TauCeti.W1p.value w =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
          fun s : ℝ ↦ Real.sin (Real.pi * s) := by
        dsimp only [w]
        rw [TauCeti.W1p.value_mk (mu := volume) (Omega := unitIoo) (p := 2)]
        exact MemLp.coeFn_toLp _
      filter_upwards [hval, ae_restrict_mem measurableSet_Ioo] with x hx hmem
      rw [hx, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hmem)]; rfl
    rw [hrep]
    ext <;> simp [wC]
  exact ⟨⟨w, hw0⟩⟩

/-- Pointwise evaluation `sinPiDirH01.val t = Real.sin (Real.pi * t.1)` on `[0, 1]`. -/
theorem val_sinPiDirH01 (t : Icc (0 : ℝ) 1) : sinPiDirH01.val t = Real.sin (Real.pi * t.1) := by
  have hf_cont : Continuous (fun s : ℝ ↦ Real.sin (Real.pi * s)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  let wC : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun x ↦ Real.sin (Real.pi * x.1),
    hf_cont.comp continuous_subtype_val⟩
  have hw_eq : sinPiDirH01.val = wC := by
    rw [DirH01.val_def, TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one]
    have hval : sinPiDirH01.valueLp =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun s : ℝ ↦ Real.sin (Real.pi * s) := by
      dsimp only [DirH01.valueLp, sinPiDirH01, DirH01.toW1p]
      rw [TauCeti.W1p.value_mk (mu := volume) (Omega := unitIoo) (p := 2)]
      exact MemLp.coeFn_toLp _
    filter_upwards [hval, ae_restrict_mem measurableSet_Ioo] with x hx hmem
    rw [hx, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hmem)]
    rfl
  rw [hw_eq]; rfl

/-- Almost-everywhere weak derivative `sinPiDirH01.derivLp t = Real.pi * Real.cos (Real.pi * t)` on
`(0, 1)`. -/
theorem derivLp_sinPiDirH01_ae :
    sinPiDirH01.derivLp =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun t : ℝ ↦ Real.pi * Real.cos (Real.pi * t) := by
  have hg_cont : Continuous (fun t : ℝ ↦ Real.pi * Real.cos (Real.pi * t)) :=
    continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hg_mem := memLp_two_Ioo_of_continuous hg_cont
  have hgrad : sinPiDirH01.derivLp = hg_mem.toLp _ := by
    dsimp only [DirH01.derivLp, sinPiDirH01, DirH01.toW1p]
    exact TauCeti.W1p.gradient_mk (mu := volume) (Omega := unitIoo) (p := 2) _ _ _
  rw [hgrad]
  exact hg_mem.coeFn_toLp

end

end SineEigenfunction

end EnergeticSobolev

end Papers.arxiv_2503_12371
