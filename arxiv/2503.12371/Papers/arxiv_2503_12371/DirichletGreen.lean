module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrei Stan, "Localization of critical points in annular conical sets via the method of Nehari
manifold", arXiv:2503.12371 (v1), https://arxiv.org/abs/2503.12371. Original paper copyright (c)
2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2503_12371.DirichletSobolev
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Dirichlet Green's Operator and Conical Harnack Inequality (`\label{lema Harnack}`)

This module builds the Green's operator and conical Harnack estimate of Section 3 of Andrei Stan,
*"Localization of critical points in annular conical sets via the method of Nehari manifold"*
(`arXiv:2503.12371v1`, lines 416–427, 454–504):

1. **Dirichlet Green's function and inverse operator**: `greenKernel`
   $G(t, s) = \min(s, t)(1 - \max(s, t))$, its symmetries and reflections on $[0, 1]^2$, and the
   bounded linear inverse operator `greenOp : Lp ℝ 2 (volume.restrict (Ioo 0 1)) →L[ℝ] DirH01`
   satisfying the weak Dirichlet problem $\langle \mathrm{greenOp}(v), \varphi \rangle_{H_0^1} =
   \int_0^1 v \varphi$ (`inner_greenOp_eq_integral`) and pointwise representation
   $(\mathrm{greenOp}(v))(t) = \int_0^1 G(t, s) v(s)\,ds$ (`val_greenOp`).
2. **Symmetric concave-type cone `dirichletCone` and Harnack-type inequality
   (`\label{lema Harnack}`)**:
   the weight $\phi(t) = t(1 - 2t)$, the closed nondegenerate cone $K \subseteq H_0^1(0, 1)$
   (witnessed by `sinPiDirH01`), and the Harnack lower bound $u(t) \ge \phi(t)|u|_{H_0^1}$ on
   $[0, 1/2]$ for Dirichlet solutions with symmetric, nonnegative, nondecreasing-on-$[0, 1/2]$
   right-hand side (`harnack_ineq_of_nondecreasing_source` and
   `harnack_ineq_of_continuous_source`).

## Main declarations

- `Papers.«arxiv-2503.12371».greenKernel`, `Papers.«arxiv-2503.12371».greenOp`,
  `Papers.«arxiv-2503.12371».val_greenOp`,
  `Papers.«arxiv-2503.12371».inner_greenOp_eq_integral`,
  `Papers.«arxiv-2503.12371».derivLp_greenOp_ae`.
- `Papers.«arxiv-2503.12371».harnackWeight`, `Papers.«arxiv-2503.12371».dirichletCone`,
  `Papers.«arxiv-2503.12371».sinPiDirH01_mem_dirichletCone_diff_zero`,
  `Papers.«arxiv-2503.12371».isNondegenerateCone_dirichletCone`,
  `Papers.«arxiv-2503.12371».harnack_ineq_of_nondecreasing_source`,
  `Papers.«arxiv-2503.12371».harnack_ineq_of_continuous_source`.

## Source correspondence

Read against `main.tex` (`arXiv:2503.12371v1`, Section 3):
- Lines 416–427: `greenKernel`, `greenOp`, `val_greenOp`, `inner_greenOp_eq_integral`.
- Lines 454–464: `harnackWeight`, `dirichletCone`, `sinPiDirH01_mem_dirichletCone_diff_zero`,
  `isNondegenerateCone_dirichletCone`.
- Lines 469–504 (`\label{lema Harnack}`, `\label{inegalitate Harnack}`):
  `harnack_ineq_of_nondecreasing_source`, `harnack_ineq_of_continuous_source`.

-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff Distributions ENNReal InnerProductSpace

namespace Papers.arxiv_2503_12371

/-! ### Green's function and inverse Dirichlet operator $J^{-1}$ -/

section GreenOperator

noncomputable section

/-- Green's function $G(t, s)$ for $-u'' = v$ on $[0, 1]$ with $u(0) = u(1) = 0$:
$G(t, s) = s(1 - t)$ for $s \le t$ and $G(t, s) = t(1 - s)$ for $s > t$. -/
def greenKernel (t s : ℝ) : ℝ :=
  if s ≤ t then s * (1 - t) else t * (1 - s)

theorem greenKernel_def (t s : ℝ) :
    greenKernel t s = if s ≤ t then s * (1 - t) else t * (1 - s) := rfl

/-- Symmetry `G(t, s) = G(s, t)`. -/
theorem greenKernel_symm (t s : ℝ) : greenKernel t s = greenKernel s t := by
  dsimp only [greenKernel]
  split_ifs with h1 h2 h3
  · have heq : s = t := le_antisymm h1 h2; subst heq; rfl
  · ring
  · ring
  · linarith

/-- Midpoint reflection symmetry `G(1 - t, 1 - s) = G(t, s)`. -/
theorem greenKernel_one_sub_one_sub (t s : ℝ) :
    greenKernel (1 - t) (1 - s) = greenKernel t s := by
  dsimp only [greenKernel]
  split_ifs with h1 h2 h3
  · have heq : s = t := by linarith
    subst heq
    ring
  · ring
  · ring
  · linarith

/-- Cross-reflection identity `G(t, 1 - s) = G(1 - t, s)`. -/
theorem greenKernel_one_sub_right (t s : ℝ) :
    greenKernel t (1 - s) = greenKernel (1 - t) s := by
  rw [← greenKernel_one_sub_one_sub (1 - t) s]
  ring_nf

/-- Nonnegativity `0 ≤ G(t, s)` on `[0, 1] × [0, 1]`. -/
theorem greenKernel_nonneg {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    0 ≤ greenKernel t s := by
  dsimp only [greenKernel]
  split_ifs
  · exact mul_nonneg hs.1 (sub_nonneg.mpr ht.2)
  · exact mul_nonneg ht.1 (sub_nonneg.mpr hs.2)

/-- Uniform upper bound `G(t, s) ≤ 1 / 4` on `[0, 1] × [0, 1]`. -/
theorem greenKernel_le_quarter {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (_hs : s ∈ Icc (0 : ℝ) 1) :
    greenKernel t s ≤ 1 / 4 := by
  dsimp only [greenKernel]
  split_ifs with hst
  · nlinarith [sq_nonneg (t - 1 / 2), mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr ht.2)]
  · push Not at hst
    nlinarith [sq_nonneg (t - 1 / 2), mul_nonneg (sub_nonneg.mpr hst.le) ht.1]

/-- Raw piecewise antiderivative formula for the Green's integral `∫_0^1 G(t, s) v(s) ds`. -/
def greenRaw (v : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 - t) * (∫ s in (0 : ℝ)..t, s * v s) + t * (∫ s in t..1, (1 - s) * v s)

/-- Derivative formula `(∫_t^1 v(s) ds) - ∫_0^1 s v(s) ds` of `greenRaw v`. -/
def greenRawDeriv (v : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ s in t..1, v s) - ∫ s in (0 : ℝ)..1, s * v s

/-- Any function continuous on `[0, 1]` is `MemLp 2` on `(0, 1)`. -/
theorem memLp_two_Ioo_of_continuousOn {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) :
    MemLp g 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  rw [memLp_two_iff_integrable_sq_norm
    ((hg.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)]
  exact ((hg.norm.pow 2).integrableOn_Icc).mono_set Ioo_subset_Icc_self

lemma intervalIntegrable_mul_of_continuousOn {g v : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (hv : IntervalIntegrable v volume a b) :
    IntervalIntegrable (fun s ↦ g s * v s) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hv ⊢
  rw [integrableOn_Ioc_iff_integrableOn_Ioo] at hv ⊢
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine (hv.norm.const_mul |C|).mono'
    ((hg.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo |>.mul hv.1) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((hC s (Ioo_subset_Icc_self hs)).trans (le_abs_self C))
    (norm_nonneg (v s))

lemma greenRaw_eq_integral_greenKernel {v : ℝ → ℝ} (hv : IntegrableOn v (Ioo (0 : ℝ) 1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    greenRaw v t = ∫ s in (0 : ℝ)..1, greenKernel t s * v s := by
  have hv_int : IntervalIntegrable v volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hv
  have hv1 : IntervalIntegrable (fun s ↦ s * v s) volume 0 1 :=
    intervalIntegrable_mul_of_continuousOn zero_le_one continuous_id.continuousOn hv_int
  have hv2 : IntervalIntegrable (fun s ↦ (1 - s) * v s) volume 0 1 :=
    intervalIntegrable_mul_of_continuousOn zero_le_one
      (continuous_const.sub continuous_id).continuousOn hv_int
  have ht_u : t ∈ uIcc (0 : ℝ) 1 := by rwa [uIcc_of_le zero_le_one]
  have h1 : (1 - t) * ∫ s in (0 : ℝ)..t, s * v s = ∫ s in (0 : ℝ)..t, greenKernel t s * v s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    dsimp only [greenKernel]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs.2 h)]; ring
  have h2 : t * ∫ s in t..1, (1 - s) * v s = ∫ s in t..1, greenKernel t s * v s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.2] at hs
    by_cases hst : s = t
    · rw [hst]; dsimp only [greenKernel]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]; ring
    · have hgt : t < s := lt_of_le_of_ne hs.1 (Ne.symm hst)
      dsimp only [greenKernel]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hgt))]; ring
  have hi1 : IntervalIntegrable (fun s ↦ greenKernel t s * v s) volume 0 t := by
    refine ((hv1.const_mul (1 - t)).mono_set (uIcc_subset_uIcc_left ht_u)).congr ?_
    intro s hs
    rw [uIoc_of_le ht.1] at hs
    dsimp only [greenKernel]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs.2 h)]; ring
  have hi2 : IntervalIntegrable (fun s ↦ greenKernel t s * v s) volume t 1 := by
    refine ((hv2.const_mul t).mono_set (uIcc_subset_uIcc_right ht_u)).congr ?_
    intro s hs
    rw [uIoc_of_le ht.2] at hs
    dsimp only [greenKernel]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hs.1))]; ring
  dsimp only [greenRaw]
  rw [h1, h2, intervalIntegral.integral_add_adjacent_intervals hi1 hi2]

lemma greenRaw_eq_integral_greenRawDeriv {v : ℝ → ℝ} (hv : IntegrableOn v (Ioo (0 : ℝ) 1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    greenRaw v t = ∫ s in (0 : ℝ)..t, greenRawDeriv v s := by
  have hv_int : IntervalIntegrable v volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hv
  have hv1 : IntervalIntegrable (fun s ↦ s * v s) volume 0 1 :=
    intervalIntegrable_mul_of_continuousOn zero_le_one continuous_id.continuousOn hv_int
  have ht_u : t ∈ uIcc (0 : ℝ) 1 := by rwa [uIcc_of_le zero_le_one]
  have hv_on : IntegrableOn v (Ioo 0 t) := hv.mono_set (Ioo_subset_Ioo le_rfl ht.2)
  have hfub := TauCeti.intervalIntegral.integral_deriv_smul_primitive_eq_sub_of_le ht.1
    (contDiff_id : ContDiff ℝ 1 (fun s : ℝ ↦ s)) (hv_int.mono_set (uIcc_subset_uIcc_left ht_u))
  simp only [deriv_id', id_eq, smul_eq_mul, one_mul] at hfub
  have hsplit_v : ∫ s in (0 : ℝ)..1, v s = (∫ s in (0 : ℝ)..t, v s) + ∫ s in t..1, v s :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hv_int.mono_set (uIcc_subset_uIcc_left ht_u))
      (hv_int.mono_set (uIcc_subset_uIcc_right ht_u))).symm
  have hsplit_sv : ∫ s in (0 : ℝ)..1, s * v s =
      (∫ s in (0 : ℝ)..t, s * v s) + ∫ s in t..1, s * v s :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hv1.mono_set (uIcc_subset_uIcc_left ht_u))
      (hv1.mono_set (uIcc_subset_uIcc_right ht_u))).symm
  have hcont_prim : ContinuousOn (fun s ↦ ∫ r in (0 : ℝ)..s, v r) (Icc 0 t) :=
    TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hv_on
      ⟨le_rfl, ht.1⟩
  have hlin_int : ∫ s in (0 : ℝ)..t, greenRawDeriv v s =
      (∫ s in (0 : ℝ)..t, ((∫ r in (0 : ℝ)..1, v r) - ∫ r in (0 : ℝ)..1, r * v r)) -
        ∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..s, v r := by
    have heq_fn : ∀ s ∈ uIcc 0 t, greenRawDeriv v s =
        ((∫ r in (0 : ℝ)..1, v r) - ∫ r in (0 : ℝ)..1, r * v r) - ∫ r in (0 : ℝ)..s, v r := by
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      have hs_u : s ∈ uIcc (0 : ℝ) 1 := by
        rw [uIcc_of_le zero_le_one]; exact ⟨hs.1, hs.2.trans ht.2⟩
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        (hv_int.mono_set (uIcc_subset_uIcc_left hs_u))
        (hv_int.mono_set (uIcc_subset_uIcc_right hs_u))
      dsimp only [greenRawDeriv]
      linarith
    rw [intervalIntegral.integral_congr heq_fn,
      intervalIntegral.integral_sub intervalIntegrable_const
        (hcont_prim.intervalIntegrable_of_Icc ht.1)]
  rw [hlin_int, intervalIntegral.integral_const, smul_eq_mul, sub_zero, hfub]
  have h1s : ∫ s in t..1, (1 - s) * v s = (∫ s in t..1, v s) - ∫ s in t..1, s * v s := by
    have hfun : (fun s ↦ (1 - s) * v s) = fun s ↦ v s - s * v s := funext fun s ↦ by ring
    rw [hfun, intervalIntegral.integral_sub
      (hv_int.mono_set (uIcc_subset_uIcc_right ht_u))
      (hv1.mono_set (uIcc_subset_uIcc_right ht_u))]
  dsimp only [greenRaw]
  rw [h1s, hsplit_v, hsplit_sv]
  ring

lemma greenRawDeriv_continuousOn {v : ℝ → ℝ} (hv : IntegrableOn v (Ioo (0 : ℝ) 1)) :
    ContinuousOn (greenRawDeriv v) (Icc (0 : ℝ) 1) := by
  have h1 : ContinuousOn (fun t ↦ ∫ s in t..1, v s) (Icc (0 : ℝ) 1) := by
    have h := (TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hv
      ⟨zero_le_one, le_rfl⟩).neg
    refine h.congr fun t _ ↦ ?_
    simp only [Pi.neg_apply, intervalIntegral.integral_symm t 1, neg_neg]
  exact h1.sub continuousOn_const

lemma greenRaw_hasDerivAt {v : ℝ → ℝ} (hv : IntegrableOn v (Ioo (0 : ℝ) 1))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (greenRaw v) (greenRawDeriv v t) t := by
  have hcont := greenRawDeriv_continuousOn hv
  have hint : IntervalIntegrable (greenRawDeriv v) volume 0 1 :=
    hcont.intervalIntegrable_of_Icc zero_le_one
  have ht_u : t ∈ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self ht
  have hd : HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..x, greenRawDeriv v s) (greenRawDeriv v t) t :=
    intervalIntegral.integral_hasDerivAt_right (hint.mono_set (uIcc_subset_uIcc_left ht_u))
      ((hcont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hcont.continuousAt (Icc_mem_nhds ht.1 ht.2))
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
  exact greenRaw_eq_integral_greenRawDeriv hv ⟨hx.1.le, hx.2.le⟩

/-- Underlying map `L²(0, 1) → DirH01` sending `v` to the weak Dirichlet solution of
`-u'' = v`. -/
def greenPre (v : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) : DirH01 := by
  have hv_int : IntegrableOn (v : ℝ → ℝ) (Ioo (0 : ℝ) 1) :=
    (Lp.memLp v).integrable (by norm_num)
  have hcd := greenRawDeriv_continuousOn hv_int
  have hcd_mem := memLp_two_Ioo_of_continuousOn hcd
  have hc_raw : ContinuousOn (greenRaw v) (Icc (0 : ℝ) 1) := by
    refine (TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
      ((hcd.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self)
      ⟨le_rfl, zero_le_one⟩).congr fun t ht ↦ ?_
    exact greenRaw_eq_integral_greenRawDeriv hv_int ht
  have hc_mem := memLp_two_Ioo_of_continuousOn hc_raw
  have hweak : TauCeti.HasWeakFDerivOn volume unitIoo (greenRaw v)
      (fun t ↦ innerSL ℝ (greenRawDeriv v t)) := by
    apply TauCeti.hasWeakFDerivOn_iff.2
    intro c
    have hline : TauCeti.HasWeakLineDerivOn volume unitIoo (greenRaw v) (greenRawDeriv v) 1 :=
      TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
        ((hc_raw.locallyIntegrableOn measurableSet_Icc).mono_set Ioo_subset_Icc_self)
        ((hcd.locallyIntegrableOn measurableSet_Icc).mono_set Ioo_subset_Icc_self)
        (fun t ht ↦ by
          have hd : HasDerivAt (fun s : ℝ ↦ greenRaw v (t + s)) (greenRawDeriv v (t + 0)) 0 :=
            (greenRaw_hasDerivAt hv_int (by simpa using ht)).comp_const_add t
          simpa [HasLineDerivAt] using hd)
    simpa [Pi.smul_def, smul_eq_mul, real_inner_comm, mul_comm] using hline.smul_direction c
  let w : TauCeti.W1p volume unitIoo 2 :=
    TauCeti.W1p.mk (hc_mem.toLp (greenRaw v)) (hcd_mem.toLp (greenRawDeriv v))
      ((hweak.congr_ae hc_mem.coeFn_toLp.symm).congr_ae_deriv ?_)
  · have hw0 : w ∈ TauCeti.w1p0Submodule volume unitIoo 2 := by
      rw [TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) zero_lt_one,
        TauCeti.W1p.intervalTraceL_apply]
      let wC : C(Icc (0 : ℝ) 1, ℝ) :=
        ⟨fun x ↦ greenRaw v x.1, hc_raw.comp_continuous continuous_subtype_val fun x ↦ x.2⟩
      have hrep : TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one w = wC := by
        rw [TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one]
        have hval : TauCeti.W1p.value w =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] greenRaw v := by
          dsimp only [w]
          rw [TauCeti.W1p.value_mk (mu := volume) (Omega := unitIoo) (p := 2)]
          exact MemLp.coeFn_toLp _
        filter_upwards [hval, ae_restrict_mem measurableSet_Ioo] with x hx hmem
        rw [hx, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hmem)]; rfl
      rw [hrep]
      ext <;> simp [wC, greenRaw]
    exact ⟨⟨w, hw0⟩⟩
  · filter_upwards [hcd_mem.coeFn_toLp] with t ht
    rw [ht]

lemma val_greenPre (v : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) (t : Icc (0 : ℝ) 1) :
    (greenPre v).val t = ∫ s in (0 : ℝ)..1, greenKernel t.1 s * v s := by
  have hv_int : IntegrableOn (v : ℝ → ℝ) (Ioo (0 : ℝ) 1) :=
    (Lp.memLp v).integrable (by norm_num)
  have hcd := greenRawDeriv_continuousOn hv_int
  have hc_raw : ContinuousOn (greenRaw v) (Icc (0 : ℝ) 1) := by
    refine (TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
      ((hcd.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self)
      ⟨le_rfl, zero_le_one⟩).congr fun x hx ↦ ?_
    exact greenRaw_eq_integral_greenRawDeriv hv_int hx
  let wC : C(Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun x ↦ greenRaw v x.1, hc_raw.comp_continuous continuous_subtype_val fun x ↦ x.2⟩
  have hw_eq : (greenPre v).val = wC := by
    rw [DirH01.val_def, TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one]
    have hval : (greenPre v).valueLp =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] greenRaw v := by
      rw [DirH01.valueLp_def, DirH01.toW1p_def]
      dsimp only [greenPre]
      rw [TauCeti.W1p.value_mk (mu := volume) (Omega := unitIoo) (p := 2)]
      exact MemLp.coeFn_toLp _
    filter_upwards [hval, ae_restrict_mem measurableSet_Ioo] with x hx hmem
    rw [hx, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hmem)]
    rfl
  rw [hw_eq]
  exact greenRaw_eq_integral_greenKernel hv_int t.2

lemma derivLp_greenPre_ae (v : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    (greenPre v).derivLp =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] greenRawDeriv v := by
  have hv_int : IntegrableOn (v : ℝ → ℝ) (Ioo (0 : ℝ) 1) :=
    (Lp.memLp v).integrable (by norm_num)
  have hcd_mem := memLp_two_Ioo_of_continuousOn (greenRawDeriv_continuousOn hv_int)
  have hgrad : (greenPre v).derivLp = hcd_mem.toLp (greenRawDeriv v) := by
    rw [DirH01.derivLp_def, DirH01.toW1p_def]
    dsimp only [greenPre]
    exact TauCeti.W1p.gradient_mk (mu := volume) (Omega := unitIoo) (p := 2) _ _ _
  rw [hgrad]
  exact hcd_mem.coeFn_toLp

lemma inner_greenPre_eq_integral (v : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (φ : DirH01) :
    ⟪greenPre v, φ⟫_ℝ = ∫ s in Ioo (0 : ℝ) 1, v s * φ.val (projIcc 0 1 zero_le_one s) := by
  have hv_int : IntegrableOn (v : ℝ → ℝ) (Ioo (0 : ℝ) 1) :=
    (Lp.memLp v).integrable (by norm_num)
  have hv_int_01 : IntervalIntegrable (v : ℝ → ℝ) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hv_int
  have hcd := greenRawDeriv_continuousOn hv_int
  have hcd_mem := memLp_two_Ioo_of_continuousOn hcd
  have hweak_d : TauCeti.HasWeakFDerivOn volume unitIoo (greenRawDeriv v)
      (fun t ↦ innerSL ℝ (-v t)) := by
    apply TauCeti.hasWeakFDerivOn_iff.2
    intro c
    have hp0 : TauCeti.HasWeakLineDerivOn volume unitIoo (fun t ↦ ∫ s in (0 : ℝ)..t, v s)
        (v : ℝ → ℝ) 1 :=
      TauCeti.hasWeakLineDerivOn_intervalIntegral_left hv_int
    have hconst := TauCeti.hasWeakLineDerivOn_const
      ((∫ s in (0 : ℝ)..1, v s) - ∫ s in (0 : ℝ)..1, s * v s) (μ := volume) (Ω := unitIoo)
      (v := (1 : ℝ))
    have hline : TauCeti.HasWeakLineDerivOn volume unitIoo (greenRawDeriv v)
        (fun t ↦ -(v t)) 1 := by
      refine ((hconst.sub hp0).congr_ae ?_).congr_ae_deriv ?_
      · apply (ae_restrict_iff' measurableSet_Ioo).2
        refine Eventually.of_forall fun t ht ↦ ?_
        have ht_u : t ∈ uIcc (0 : ℝ) 1 := by
          rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self ht
        have hsp := intervalIntegral.integral_add_adjacent_intervals
          (hv_int_01.mono_set (uIcc_subset_uIcc_left ht_u))
          (hv_int_01.mono_set (uIcc_subset_uIcc_right ht_u))
        dsimp only [Pi.sub_apply, greenRawDeriv]
        linarith
      · apply (ae_restrict_iff' measurableSet_Ioo).2
        exact Eventually.of_forall fun t _ ↦ by simp
    have hsm := hline.smul_direction c
    simpa only [smul_eq_mul, mul_one] using hsm.congr_ae_deriv
      ((ae_restrict_iff' measurableSet_Ioo).2
        (Eventually.of_forall fun t _ ↦ by
          simp only [Pi.smul_def, smul_eq_mul, innerSL_apply_apply,
            RCLike.inner_apply, conj_trivial]))
  let u' : TauCeti.W1p volume unitIoo 2 :=
    TauCeti.W1p.mk (hcd_mem.toLp (greenRawDeriv v)) (-v)
      ((hweak_d.congr_ae hcd_mem.coeFn_toLp.symm).congr_ae_deriv ?_)
  · have hu'_rep : TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one u' =
        ⟨fun t ↦ greenRawDeriv v t.1, hcd.comp_continuous continuous_subtype_val fun t ↦ t.2⟩ := by
      rw [TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one]
      have hval : TauCeti.W1p.value u' =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] greenRawDeriv v := by
        dsimp only [u']
        rw [TauCeti.W1p.value_mk (mu := volume) (Omega := unitIoo) (p := 2)]
        exact MemLp.coeFn_toLp _
      filter_upwards [hval, ae_restrict_mem measurableSet_Ioo] with t ht hmem
      rw [ht, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hmem)]; rfl
    have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub zero_lt_one u'
      φ.toW1p
    have htr : TauCeti.W1p.intervalTraceL (p := 2) zero_lt_one φ.toW1p = 0 :=
      TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule zero_lt_one φ.toW1p0.2
    rw [htr, Prod.snd_zero, Prod.fst_zero, mul_zero, mul_zero, sub_zero, zero_sub] at hibp
    have hlhs : ∫ t in (0 : ℝ)..1, TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one u'
        (projIcc 0 1 zero_le_one t) * TauCeti.W1p.gradient φ.toW1p t = ⟪greenPre v, φ⟫_ℝ := by
      rw [DirH01.inner_eq_integral, integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp (derivLp_greenPre_ae v)]
        with t ht hmem
      rw [hu'_rep, ht hmem]
      change greenRawDeriv v (projIcc 0 1 zero_le_one t : ℝ) * φ.derivLp t = _
      rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hmem)]
    have hrhs : -∫ t in (0 : ℝ)..1, TauCeti.W1p.gradient u' t *
        TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one φ.toW1p
          (projIcc 0 1 zero_le_one t) =
        ∫ s in Ioo (0 : ℝ) 1, v s * φ.val (projIcc 0 1 zero_le_one s) := by
      rw [integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_neg]
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      have hg_ae : TauCeti.W1p.gradient u' =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun s ↦ -v s := by
        dsimp only [u']
        rw [TauCeti.W1p.gradient_mk (mu := volume) (Omega := unitIoo) (p := 2) _ _ _]
        exact Lp.coeFn_neg v
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hg_ae] with s hs hmem
      rw [hs hmem, ← DirH01.val_def]
      ring
    rw [← hlhs, hibp, hrhs]
  · filter_upwards [Lp.coeFn_neg v] with t ht
    rw [ht, Pi.neg_apply]

private lemma dirH01_ext_of_forall_inner_eq {u₁ u₂ : DirH01}
    (h : ∀ φ : DirH01, ⟪u₁, φ⟫_ℝ = ⟪u₂, φ⟫_ℝ) : u₁ = u₂ := by
  have h0 : ⟪u₁ - u₂, u₁ - u₂⟫_ℝ = 0 := by
    rw [inner_sub_left, h (u₁ - u₂), sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

/-- Inverse Dirichlet operator `J⁻¹ : L²(0, 1) →L[ℝ] H_0^1(0, 1)` given by
`(greenOp v)(t) = ∫_0^1 G(t, s) v(s) ds`. -/
def greenOp : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) →L[ℝ] DirH01 :=
  LinearMap.mkContinuous
    { toFun := greenPre
      map_add' := fun v₁ v₂ ↦ by
        apply dirH01_ext_of_forall_inner_eq
        intro φ
        rw [inner_add_left, inner_greenPre_eq_integral, inner_greenPre_eq_integral,
          inner_greenPre_eq_integral, ← MeasureTheory.integral_add]
        · refine setIntegral_congr_ae measurableSet_Ioo ?_
          filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp (Lp.coeFn_add v₁ v₂)]
            with s hs hmem
          rw [hs hmem, Pi.add_apply]; ring
        · exact ((Lp.memLp v₁).integrable (by norm_num)).mul_bdd
            (φ.val.continuous.comp continuous_projIcc).aestronglyMeasurable
            (Eventually.of_forall fun s ↦ DirH01.abs_val_le φ _)
        · exact ((Lp.memLp v₂).integrable (by norm_num)).mul_bdd
            (φ.val.continuous.comp continuous_projIcc).aestronglyMeasurable
            (Eventually.of_forall fun s ↦ DirH01.abs_val_le φ _)
      map_smul' := fun c v ↦ by
        apply dirH01_ext_of_forall_inner_eq
        intro φ
        rw [RingHom.id_apply, inner_smul_left, RCLike.conj_to_real, inner_greenPre_eq_integral,
          inner_greenPre_eq_integral, ← MeasureTheory.integral_const_mul]
        refine setIntegral_congr_ae measurableSet_Ioo ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp (Lp.coeFn_smul c v)]
          with s hs hmem
        rw [hs hmem, Pi.smul_apply, smul_eq_mul]; ring }
    1 fun v ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul]
      rcases eq_or_lt_of_le (norm_nonneg (greenPre v)) with h0 | hpos
      · rw [← h0]; exact norm_nonneg v
      · refine le_of_mul_le_mul_left ?_ hpos
        have hsq : ‖greenPre v‖ * ‖greenPre v‖ = ⟪greenPre v, greenPre v⟫_ℝ := by
          rw [real_inner_self_eq_norm_sq, sq]
        rw [hsq, inner_greenPre_eq_integral]
        have hcs : ∫ s in Ioo (0 : ℝ) 1, v s * (greenPre v).val (projIcc 0 1 zero_le_one s) ≤
            ‖v‖ * ‖(greenPre v).valueLp‖ := by
          have h1 : ⟪v, (greenPre v).valueLp⟫_ℝ ≤ ‖v‖ * ‖(greenPre v).valueLp‖ :=
            real_inner_le_norm _ _
          have h2 : ⟪v, (greenPre v).valueLp⟫_ℝ =
              ∫ s in Ioo (0 : ℝ) 1, v s * (greenPre v).val (projIcc 0 1 zero_le_one s) := by
            rw [L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [DirH01.valueLp_ae_eq_val (greenPre v)] with s hs
            rw [hs, RCLike.inner_apply, conj_trivial]; ring
          rwa [h2] at h1
        have hval_le : ‖(greenPre v).valueLp‖ ≤ ‖greenPre v‖ := by
          rw [DirH01.norm_def]
          exact DirH01.norm_valueLp_le_norm_derivLp (greenPre v)
        rw [mul_comm ‖greenPre v‖ ‖v‖]
        exact hcs.trans (mul_le_mul_of_nonneg_left hval_le (norm_nonneg v))

theorem greenOp_apply (v : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    greenOp v = greenPre v := rfl

/-- Pointwise Green's-kernel representation `(greenOp v)(t) = ∫_0^1 G(t, s) v(s) ds`. -/
theorem val_greenOp (v : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) (t : Icc (0 : ℝ) 1) :
    (greenOp v).val t = ∫ s in (0 : ℝ)..1, greenKernel t.1 s * v s :=
  val_greenPre v t

/-- Weak Dirichlet PDE characterization `⟪greenOp v, φ⟫_ℝ = ∫_0^1 v(s) φ(s) ds`. -/
theorem inner_greenOp_eq_integral (v : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) (φ : DirH01) :
    ⟪greenOp v, φ⟫_ℝ =
      ∫ s in Ioo (0 : ℝ) 1, v s * φ.val (projIcc 0 1 zero_le_one s) :=
  inner_greenPre_eq_integral v φ

/-- Almost-everywhere weak derivative formula for `greenOp v`. -/
theorem derivLp_greenOp_ae (v : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    (greenOp v).derivLp =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun t ↦ (∫ s in t..1, v s) - ∫ s in (0 : ℝ)..1, s * v s :=
  derivLp_greenPre_ae v

end

end GreenOperator

/-! ### Conical set $K$ and Harnack-type inequality (`\label{lema Harnack}`) -/

section DirichletConeAndHarnack

noncomputable section

/-- Harnack weight function $\phi(t) = t(1 - 2t)$ on $[0, 1/2]$. -/
def harnackWeight (t : ℝ) : ℝ := t * (1 - 2 * t)

theorem harnackWeight_def (t : ℝ) : harnackWeight t = t * (1 - 2 * t) := rfl

@[simp, grind =] theorem harnackWeight_apply (t : ℝ) : harnackWeight t = t * (1 - 2 * t) := rfl

/-- Nonnegativity of `harnackWeight t` on `[0, 1 / 2]`. -/
theorem harnackWeight_nonneg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) : 0 ≤ harnackWeight t := by
  dsimp only [harnackWeight]
  nlinarith [ht.1, ht.2]

/-- Strict positivity of `harnackWeight t` on `(0, 1 / 2)`. -/
theorem harnackWeight_pos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) : 0 < harnackWeight t := by
  dsimp only [harnackWeight]
  nlinarith [ht.1, ht.2]

/-- The cone $K \subseteq H_0^1(0, 1)$ of symmetric functions nondecreasing on $[0, 1/2]$ and
satisfying the Harnack lower bound $u(t) \ge \phi(t)|u|_{H_0^1}$ on $[0, 1/2]$. -/
def dirichletCone : Set DirH01 :=
  {u : DirH01 |
    MonotoneOn (fun t ↦ u.val (projIcc 0 1 zero_le_one t)) (Icc 0 (1 / 2)) ∧
    ∀ t ∈ Icc (0 : ℝ) (1 / 2),
      u.val (projIcc 0 1 zero_le_one t) = u.val (projIcc 0 1 zero_le_one (1 - t)) ∧
      harnackWeight t * ‖u‖ ≤ u.val (projIcc 0 1 zero_le_one t)}

theorem dirichletCone_def :
    dirichletCone = {u : DirH01 |
      MonotoneOn (fun t ↦ u.val (projIcc 0 1 zero_le_one t)) (Icc 0 (1 / 2)) ∧
      ∀ t ∈ Icc (0 : ℝ) (1 / 2),
        u.val (projIcc 0 1 zero_le_one t) = u.val (projIcc 0 1 zero_le_one (1 - t)) ∧
        harnackWeight t * ‖u‖ ≤ u.val (projIcc 0 1 zero_le_one t)} := rfl

@[simp, grind =] theorem mem_dirichletCone_iff {u : DirH01} :
    u ∈ dirichletCone ↔
      MonotoneOn (fun t ↦ u.val (projIcc 0 1 zero_le_one t)) (Icc 0 (1 / 2)) ∧
      ∀ t ∈ Icc (0 : ℝ) (1 / 2),
        u.val (projIcc 0 1 zero_le_one t) = u.val (projIcc 0 1 zero_le_one (1 - t)) ∧
        harnackWeight t * ‖u‖ ≤ u.val (projIcc 0 1 zero_le_one t) := Iff.rfl

/-- Pointwise symmetry `u.val ⟨t, _⟩ = u.val ⟨1 - t, _⟩` for `u ∈ dirichletCone` and
`t ∈ [0, 1 / 2]`. -/
theorem val_symm_of_mem_dirichletCone {u : DirH01} (hu : u ∈ dirichletCone)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    u.val ⟨t, ⟨ht.1, ht.2.trans (by norm_num)⟩⟩ =
      u.val ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩ := by
  have h := (hu.2 t ht).1
  rwa [projIcc_of_mem zero_le_one ⟨ht.1, ht.2.trans (by norm_num)⟩,
    projIcc_of_mem zero_le_one ⟨by linarith [ht.2], by linarith [ht.1]⟩] at h

/-- Pointwise Harnack lower bound `harnackWeight t * ‖u‖ ≤ u.val ⟨t, _⟩` for `u ∈ dirichletCone`
and `t ∈ [0, 1 / 2]`. -/
theorem harnack_le_val_of_mem_dirichletCone {u : DirH01} (hu : u ∈ dirichletCone)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    harnackWeight t * ‖u‖ ≤ u.val ⟨t, ⟨ht.1, ht.2.trans (by norm_num)⟩⟩ := by
  have h := (hu.2 t ht).2
  rwa [projIcc_of_mem zero_le_one ⟨ht.1, ht.2.trans (by norm_num)⟩] at h

/-- Every element `u ∈ dirichletCone` satisfies `0 ≤ u.val t` for all `t : Icc 0 1`. -/
theorem val_nonneg_of_mem_dirichletCone {u : DirH01} (hu : u ∈ dirichletCone) (t : Icc (0 : ℝ) 1) :
    0 ≤ u.val t := by
  by_cases ht : t.1 ≤ 1 / 2
  · exact (mul_nonneg (harnackWeight_nonneg ⟨t.2.1, ht⟩) (norm_nonneg u)).trans
      (harnack_le_val_of_mem_dirichletCone hu ⟨t.2.1, ht⟩)
  · push Not at ht
    have h1t : 1 - t.1 ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith [t.2.2], by linarith⟩
    have hsym := val_symm_of_mem_dirichletCone hu h1t
    have hsub : (⟨1 - (1 - t.1), ⟨by linarith [h1t.2], by linarith [h1t.1]⟩⟩ : Icc (0 : ℝ) 1) =
        t := by
      ext; ring
    rw [hsub] at hsym
    rw [← hsym]
    exact (mul_nonneg (harnackWeight_nonneg h1t) (norm_nonneg u)).trans
      (harnack_le_val_of_mem_dirichletCone hu h1t)

/-- Every nonzero element `u ∈ dirichletCone \ {0}` is strictly positive on `(0, 1)`. -/
theorem val_pos_of_mem_dirichletCone_diff_zero {u : DirH01} (hu : u ∈ dirichletCone \ {0})
    {t : Icc (0 : ℝ) 1} (ht0 : 0 < t.1) (ht1 : t.1 < 1) : 0 < u.val t := by
  have hunorm : 0 < ‖u‖ := norm_pos_iff.mpr hu.2
  by_cases ht : t.1 ≤ 1 / 2
  · by_cases hhalf : t.1 < 1 / 2
    · exact lt_of_lt_of_le (mul_pos (harnackWeight_pos ⟨ht0, hhalf⟩) hunorm)
        (harnack_le_val_of_mem_dirichletCone hu.1 ⟨ht0.le, ht⟩)
    · have h14 : (1 / 4 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
      have hpos14 : 0 < u.val ⟨1 / 4, ⟨by norm_num, by norm_num⟩⟩ :=
        lt_of_lt_of_le (mul_pos (harnackWeight_pos ⟨by norm_num, by norm_num⟩) hunorm)
          (harnack_le_val_of_mem_dirichletCone hu.1 h14)
      have hmono := hu.1.1 h14 ⟨ht0.le, ht⟩ (by linarith)
      simp only [projIcc_of_mem zero_le_one (⟨by norm_num, by norm_num⟩ : (1 / 4 : ℝ) ∈ Icc 0 1),
        projIcc_of_mem zero_le_one t.2] at hmono
      exact hpos14.trans_le hmono
  · push Not at ht
    have h1t : 1 - t.1 ∈ Ioo (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
    have hsym := val_symm_of_mem_dirichletCone hu.1 ⟨h1t.1.le, h1t.2.le⟩
    have hsub : (⟨1 - (1 - t.1), ⟨by linarith [h1t.2], by linarith [h1t.1]⟩⟩ : Icc (0 : ℝ) 1) =
        t := by
      ext; ring
    rw [hsub] at hsym
    rw [← hsym]
    exact lt_of_lt_of_le (mul_pos (harnackWeight_pos h1t) hunorm)
      (harnack_le_val_of_mem_dirichletCone hu.1 ⟨h1t.1.le, h1t.2.le⟩)

/-- **Harnack-type inequality (`\label{lema Harnack}`) for symmetric, nonnegative,
nondecreasing-on-$[0, 1/2]$ sources**: if $u = \mathrm{greenOp}(v)$ where $v$ is represented on
$(0, 1)$ by an integrable function $h$ that is nonnegative on $[0, 1]$, symmetric on $[0, 1/2]$,
and nondecreasing on $[0, 1/2]$, then $u \in \mathrm{dirichletCone}$ and
$u(t) \ge \phi(t)|u|_{H_0^1}$ for all $t \in [0, 1/2]$. -/
theorem harnack_ineq_of_nondecreasing_source
    {v : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))} {h : ℝ → ℝ}
    (hv_eq : v =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] h)
    (hh_int : IntegrableOn h (Ioo (0 : ℝ) 1))
    (hh_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ h t)
    (hh_sym : ∀ t ∈ Icc (0 : ℝ) (1 / 2), h t = h (1 - t))
    (hh_mono : MonotoneOn h (Icc (0 : ℝ) (1 / 2))) :
    greenOp v ∈ dirichletCone ∧
      ∀ t (ht : t ∈ Icc (0 : ℝ) (1 / 2)),
        harnackWeight t * ‖greenOp v‖ ≤ (greenOp v).val ⟨t, ⟨ht.1, ht.2.trans (by norm_num)⟩⟩ := by
  let w : ℝ → ℝ := greenRawDeriv h
  have hw_cont : ContinuousOn w (Icc (0 : ℝ) 1) := greenRawDeriv_continuousOn hh_int
  have hv_int_01 : IntervalIntegrable h volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hh_int
  have hv1_int : IntervalIntegrable (fun s ↦ s * h s) volume 0 1 :=
    intervalIntegrable_mul_of_continuousOn zero_le_one continuous_id.continuousOn hv_int_01
  have hval_h (t : Icc (0 : ℝ) 1) : (greenOp v).val t = greenRaw h t.1 := by
    rw [val_greenOp, greenRaw_eq_integral_greenKernel hh_int t.2,
      integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hv_eq] with s hs hmem
    rw [hs hmem]
  have hderiv_ae : (greenOp v).derivLp =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] w := by
    filter_upwards [derivLp_greenOp_ae v, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    rw [ht]
    dsimp only [w, greenRawDeriv]
    have h1 : ∫ s in t..1, v s = ∫ s in t..1, h s := by
      rw [integral_of_le hmem.2.le, integral_Ioc_eq_integral_Ioo,
        integral_of_le hmem.2.le, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hv_eq] with s hs hs_mem
      rw [hs ⟨hmem.1.trans hs_mem.1, hs_mem.2⟩]
    have h2 : ∫ s in (0 : ℝ)..1, s * v s = ∫ s in (0 : ℝ)..1, s * h s := by
      rw [integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hv_eq] with s hs hs_mem
      rw [hs hs_mem]
    rw [h1, h2]
  have hval_ftc (t : Icc (0 : ℝ) 1) : (greenOp v).val t = ∫ s in (0 : ℝ)..t.1, w s := by
    rw [DirH01.val_eq_integral_deriv, integral_of_le t.2.1, integral_Ioc_eq_integral_Ioo,
      integral_of_le t.2.1, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hderiv_ae] with s hs hs_mem
    rw [hs ⟨hs_mem.1, hs_mem.2.trans_le t.2.2⟩]
  have hsym_val : ∀ t (ht : t ∈ Icc (0 : ℝ) (1 / 2)),
      (greenOp v).val ⟨t, ⟨ht.1, ht.2.trans (by norm_num)⟩⟩ =
        (greenOp v).val ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩ := by
    intro t ht
    rw [hval_h, hval_h,
      greenRaw_eq_integral_greenKernel hh_int ⟨ht.1, ht.2.trans (by norm_num)⟩,
      greenRaw_eq_integral_greenKernel hh_int ⟨by linarith [ht.2], by linarith [ht.1]⟩]
    have hsub_int := intervalIntegral.integral_comp_sub_left
      (fun s ↦ greenKernel (1 - t) s * h s) (1 : ℝ) (a := 0) (b := 1)
    simp only [sub_self, sub_zero] at hsub_int
    rw [← hsub_int]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le zero_le_one] at hs
    rw [greenKernel_one_sub_one_sub]
    by_cases hs_half : s ≤ 1 / 2
    · rw [hh_sym s ⟨hs.1, hs_half⟩]
    · push Not at hs_half
      have h1s : 1 - s ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hs.2], by linarith⟩
      have hsym_s := hh_sym (1 - s) h1s
      have hsub_s : 1 - (1 - s) = s := by ring
      rw [hsub_s] at hsym_s
      rw [hsym_s]
  have hw_anti : AntitoneOn w (Icc (0 : ℝ) 1) := by
    intro t₁ ht₁ t₂ ht₂ hle
    have hsub : w t₁ - w t₂ = ∫ s in t₁..t₂, h s := by
      have ht₁_u : t₁ ∈ uIcc (0 : ℝ) 1 := by rwa [uIcc_of_le zero_le_one]
      have ht₂_u : t₂ ∈ uIcc (0 : ℝ) 1 := by rwa [uIcc_of_le zero_le_one]
      have hsub1 : uIcc (0 : ℝ) t₁ ⊆ uIcc (0 : ℝ) 1 := by
        rw [uIcc_of_le zero_le_one, uIcc_of_le ht₁.1]; exact Icc_subset_Icc_right ht₁.2
      have hsub2 : uIcc t₁ t₂ ⊆ uIcc (0 : ℝ) 1 := by
        rw [uIcc_of_le zero_le_one, uIcc_of_le hle]; exact Icc_subset_Icc ht₁.1 ht₂.2
      have hsp1 := intervalIntegral.integral_add_adjacent_intervals
        (hv_int_01.mono_set (uIcc_subset_uIcc_left ht₁_u))
        (hv_int_01.mono_set (uIcc_subset_uIcc_right ht₁_u))
      have hsp2 := intervalIntegral.integral_add_adjacent_intervals
        (hv_int_01.mono_set (uIcc_subset_uIcc_left ht₂_u))
        (hv_int_01.mono_set (uIcc_subset_uIcc_right ht₂_u))
      have hsp12 := intervalIntegral.integral_add_adjacent_intervals
        (hv_int_01.mono_set hsub1) (hv_int_01.mono_set hsub2)
      dsimp only [w, greenRawDeriv]
      linarith
    have hint_nn : 0 ≤ ∫ s in t₁..t₂, h s :=
      intervalIntegral.integral_nonneg hle fun s hs ↦
        hh_nonneg s ⟨ht₁.1.trans hs.1, hs.2.trans ht₂.2⟩
    linarith
  have hw_sym_sum : ∀ t ∈ Icc (0 : ℝ) 1, w t + w (1 - t) = 0 := by
    intro t ht
    have ht_u : t ∈ uIcc (0 : ℝ) 1 := by rwa [uIcc_of_le zero_le_one]
    have h_int_h : ∫ s in (0 : ℝ)..1, h (1 - s) = ∫ s in (0 : ℝ)..1, h s := by
      have hsub := intervalIntegral.integral_comp_sub_left h (1 : ℝ) (a := 0) (b := 1)
      simpa only [sub_self, sub_zero] using hsub
    have h_int_sh : ∫ s in (0 : ℝ)..1, s * h s = (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1, h s := by
      have hsub := intervalIntegral.integral_comp_sub_left (fun s ↦ s * h s) (1 : ℝ)
        (a := 0) (b := 1)
      simp only [sub_self, sub_zero] at hsub
      have hlin : ∫ s in (0 : ℝ)..1, (1 - s) * h (1 - s) =
          (∫ s in (0 : ℝ)..1, h (1 - s)) - ∫ s in (0 : ℝ)..1, s * h (1 - s) := by
        have hfn : (fun s ↦ (1 - s) * h (1 - s)) = fun s ↦ h (1 - s) - s * h (1 - s) :=
          funext fun s ↦ by ring
        have hi_h : IntervalIntegrable (fun s ↦ h (1 - s)) volume 0 1 := by
          simpa using (hv_int_01.comp_sub_left 1).symm
        have hi_sh : IntervalIntegrable (fun s ↦ s * h (1 - s)) volume 0 1 :=
          intervalIntegrable_mul_of_continuousOn zero_le_one continuous_id.continuousOn hi_h
        rw [hfn, intervalIntegral.integral_sub hi_h hi_sh]
      have h_sh_eq : ∫ s in (0 : ℝ)..1, s * h (1 - s) = ∫ s in (0 : ℝ)..1, s * h s := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le zero_le_one] at hs
        by_cases hs_half : s ≤ 1 / 2
        · rw [hh_sym s ⟨hs.1, hs_half⟩]
        · push Not at hs_half
          have h1s : 1 - s ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hs.2], by linarith⟩
          have hsym_s := hh_sym (1 - s) h1s
          have hsub_s : 1 - (1 - s) = s := by ring
          rw [hsub_s] at hsym_s
          rw [hsym_s]
      linarith
    have h_split_t : (∫ s in t..1, h s) + ∫ s in (1 - t)..1, h s = ∫ s in (0 : ℝ)..1, h s := by
      have hsub := intervalIntegral.integral_comp_sub_left h (1 : ℝ) (a := 0) (b := t)
      simp only [sub_zero] at hsub
      have hcongr : ∫ s in (0 : ℝ)..t, h (1 - s) = ∫ s in (0 : ℝ)..t, h s := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le ht.1] at hs
        by_cases hs_half : s ≤ 1 / 2
        · rw [hh_sym s ⟨hs.1, hs_half⟩]
        · push Not at hs_half
          have h1s : 1 - s ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hs.2.trans ht.2], by linarith⟩
          have hsym_s := hh_sym (1 - s) h1s
          have hsub_s : 1 - (1 - s) = s := by ring
          rw [hsub_s] at hsym_s
          rw [hsym_s]
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        (hv_int_01.mono_set (uIcc_subset_uIcc_left ht_u))
        (hv_int_01.mono_set (uIcc_subset_uIcc_right ht_u))
      linarith
    dsimp only [w, greenRawDeriv]
    linarith
  have hw_half : w (1 / 2) = 0 := by
    have h := hw_sym_sum (1 / 2) ⟨by norm_num, by norm_num⟩
    norm_num at h
    linarith
  have hw_nonneg_half : ∀ t ∈ Icc (0 : ℝ) (1 / 2), 0 ≤ w t := fun t ht ↦ by
    rw [← hw_half]
    exact hw_anti ⟨ht.1, ht.2.trans (by norm_num)⟩ ⟨by norm_num, by norm_num⟩ ht.2
  have hmono_val : MonotoneOn (fun t ↦ (greenOp v).val (projIcc 0 1 zero_le_one t))
      (Icc 0 (1 / 2)) := by
    intro t₁ ht₁ t₂ ht₂ hle
    have ht₁' : t₁ ∈ Icc (0 : ℝ) 1 := ⟨ht₁.1, ht₁.2.trans (by norm_num)⟩
    have ht₂' : t₂ ∈ Icc (0 : ℝ) 1 := ⟨ht₂.1, ht₂.2.trans (by norm_num)⟩
    dsimp only
    rw [projIcc_of_mem zero_le_one ht₁', projIcc_of_mem zero_le_one ht₂',
      hval_ftc ⟨t₁, ht₁'⟩, hval_ftc ⟨t₂, ht₂'⟩]
    have hw_int_01 := hw_cont.intervalIntegrable_of_Icc (μ := volume) zero_le_one
    have hsub1 : uIcc (0 : ℝ) t₁ ⊆ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le zero_le_one, uIcc_of_le ht₁.1]; exact Icc_subset_Icc_right ht₁'.2
    have hsub2 : uIcc t₁ t₂ ⊆ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le zero_le_one, uIcc_of_le hle]; exact Icc_subset_Icc ht₁.1 ht₂'.2
    have hsp12 := intervalIntegral.integral_add_adjacent_intervals
      (hw_int_01.mono_set hsub1) (hw_int_01.mono_set hsub2)
    have h_nn : 0 ≤ ∫ s in t₁..t₂, w s :=
      intervalIntegral.integral_nonneg hle fun s hs ↦
        hw_nonneg_half s ⟨ht₁.1.trans hs.1, hs.2.trans ht₂.2⟩
    linarith
  have hw_concave : ∀ t ∈ Icc (0 : ℝ) (1 / 2), (1 - 2 * t) * w 0 ≤ w t := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · norm_num
    rcases eq_or_lt_of_le ht.2 with rfl | hthalf
    · norm_num [hw_half]
    have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (by norm_num)⟩
    have ht_u : t ∈ uIcc (0 : ℝ) 1 := by rwa [uIcc_of_le zero_le_one]
    have hsub_th : uIcc t (1 / 2 : ℝ) ⊆ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le zero_le_one, uIcc_of_le ht.2]; exact Icc_subset_Icc ht.1 (by norm_num)
    have h0t : w 0 - w t = ∫ s in (0 : ℝ)..t, h s := by
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        (hv_int_01.mono_set (uIcc_subset_uIcc_left ht_u))
        (hv_int_01.mono_set (uIcc_subset_uIcc_right ht_u))
      dsimp only [w, greenRawDeriv]; linarith
    have hth : w t - w (1 / 2) = ∫ s in t..(1 / 2), h s := by
      have hh_u : (1 / 2 : ℝ) ∈ uIcc (0 : ℝ) 1 := by
        rw [uIcc_of_le zero_le_one]; exact ⟨by norm_num, by norm_num⟩
      have hsp1 := intervalIntegral.integral_add_adjacent_intervals
        (hv_int_01.mono_set (uIcc_subset_uIcc_left ht_u))
        (hv_int_01.mono_set (uIcc_subset_uIcc_right ht_u))
      have hsp2 := intervalIntegral.integral_add_adjacent_intervals
        (hv_int_01.mono_set (uIcc_subset_uIcc_left hh_u))
        (hv_int_01.mono_set (uIcc_subset_uIcc_right hh_u))
      have hsp12 := intervalIntegral.integral_add_adjacent_intervals
        (hv_int_01.mono_set (uIcc_subset_uIcc_left ht_u))
        (hv_int_01.mono_set hsub_th)
      dsimp only [w, greenRawDeriv]; linarith
    have h_le_t : ∫ s in (0 : ℝ)..t, h s ≤ t * h t := by
      calc
        ∫ s in (0 : ℝ)..t, h s ≤ ∫ _ in (0 : ℝ)..t, h t :=
          intervalIntegral.integral_mono_on ht.1
            (hv_int_01.mono_set (uIcc_subset_uIcc_left ht_u)) intervalIntegrable_const
            fun s hs ↦ hh_mono ⟨hs.1, hs.2.trans ht.2⟩ ht hs.2
        _ = t * h t := by simp [smul_eq_mul]
    have h_ge_t : (1 / 2 - t) * h t ≤ ∫ s in t..(1 / 2), h s := by
      calc
        (1 / 2 - t) * h t = ∫ _ in t..(1 / 2), h t := by simp [smul_eq_mul]
        _ ≤ ∫ s in t..(1 / 2), h s :=
          intervalIntegral.integral_mono_on ht.2 intervalIntegrable_const
            (hv_int_01.mono_set hsub_th)
            fun s hs ↦ hh_mono ht ⟨ht.1.trans hs.1, hs.2⟩ hs.1
    rw [hw_half, sub_zero] at hth
    have h1 : w 0 - w t ≤ t * h t := by linarith
    have h2 : (1 / 2 - t) * h t ≤ w t := by linarith
    have hmul1 : (1 / 2 - t) * (w 0 - w t) ≤ (1 / 2 - t) * (t * h t) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    have hmul2 : t * ((1 / 2 - t) * h t) ≤ t * w t :=
      mul_le_mul_of_nonneg_left h2 ht.1
    nlinarith
  have hw0_nonneg : 0 ≤ w 0 := hw_nonneg_half 0 ⟨le_rfl, by norm_num⟩
  have hnorm_le_w0 : ‖greenOp v‖ ≤ w 0 := by
    refine sq_le_sq₀ (norm_nonneg _) hw0_nonneg |>.mp ?_
    rw [DirH01.norm_sq_eq_integral]
    have h_eq_w2 : ∫ t in Ioo (0 : ℝ) 1, ((greenOp v).derivLp t) ^ 2 =
        ∫ t in (0 : ℝ)..1, (w t) ^ 2 := by
      rw [integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hderiv_ae] with t ht hmem
      rw [ht hmem]
    have hw2_int : IntervalIntegrable (fun t ↦ (w t) ^ 2) volume 0 1 :=
      (hw_cont.pow 2).intervalIntegrable_of_Icc zero_le_one
    have hh_u : (1 / 2 : ℝ) ∈ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le zero_le_one]; exact ⟨by norm_num, by norm_num⟩
    have h_split : ∫ t in (0 : ℝ)..1, (w t) ^ 2 =
        (∫ t in (0 : ℝ)..(1 / 2), (w t) ^ 2) + ∫ t in (1 / 2 : ℝ)..1, (w t) ^ 2 :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hw2_int.mono_set (uIcc_subset_uIcc_left hh_u))
        (hw2_int.mono_set (uIcc_subset_uIcc_right hh_u))).symm
    have h_second_half : ∫ t in (1 / 2 : ℝ)..1, (w t) ^ 2 =
        ∫ t in (0 : ℝ)..(1 / 2), (w t) ^ 2 := by
      have hsub := intervalIntegral.integral_comp_sub_left (fun t ↦ (w t) ^ 2) (1 : ℝ)
        (a := 0) (b := 1 / 2)
      norm_num at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
      have hsym := hw_sym_sum t ⟨ht.1, ht.2.trans (by norm_num)⟩
      have hwt : w (1 - t) = -w t := by linarith
      rw [hwt, neg_sq]
    have h_half_le : ∫ t in (0 : ℝ)..(1 / 2), (w t) ^ 2 ≤ (1 / 2 : ℝ) * (w 0) ^ 2 := by
      calc
        ∫ t in (0 : ℝ)..(1 / 2), (w t) ^ 2 ≤ ∫ _ in (0 : ℝ)..(1 / 2), (w 0) ^ 2 :=
          intervalIntegral.integral_mono_on (by norm_num)
            (hw2_int.mono_set (uIcc_subset_uIcc_left hh_u))
            intervalIntegrable_const fun t ht ↦ by
              have hwt_nn := hw_nonneg_half t ht
              have hwt_le := hw_anti ⟨le_rfl, zero_le_one⟩ ⟨ht.1, ht.2.trans (by norm_num)⟩ ht.1
              nlinarith
        _ = (1 / 2 : ℝ) * (w 0) ^ 2 := by simp [smul_eq_mul]
    linarith
  have hharnack : ∀ t (ht : t ∈ Icc (0 : ℝ) (1 / 2)),
      harnackWeight t * ‖greenOp v‖ ≤ (greenOp v).val ⟨t, ⟨ht.1, ht.2.trans (by norm_num)⟩⟩ := by
    intro t ht
    have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (by norm_num)⟩
    have hsub_0t : uIcc (0 : ℝ) t ⊆ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le zero_le_one, uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht01.2
    rw [hval_ftc ⟨t, ht01⟩]
    have h_ge_tw : t * w t ≤ ∫ s in (0 : ℝ)..t, w s := by
      calc
        t * w t = ∫ _ in (0 : ℝ)..t, w t := by simp [smul_eq_mul]
        _ ≤ ∫ s in (0 : ℝ)..t, w s :=
          intervalIntegral.integral_mono_on ht.1 intervalIntegrable_const
            ((hw_cont.intervalIntegrable_of_Icc zero_le_one).mono_set hsub_0t)
            fun s hs ↦ hw_anti ⟨hs.1, hs.2.trans ht01.2⟩ ht01 hs.2
    have h_conc := hw_concave t ht
    have h_step1 : t * ((1 - 2 * t) * w 0) ≤ t * w t := mul_le_mul_of_nonneg_left h_conc ht.1
    have h_step2 : harnackWeight t * ‖greenOp v‖ ≤ harnackWeight t * w 0 :=
      mul_le_mul_of_nonneg_left hnorm_le_w0 (harnackWeight_nonneg ht)
    dsimp only [harnackWeight] at h_step2 ⊢
    linarith
  refine ⟨⟨hmono_val, fun t ht ↦ ?_⟩, hharnack⟩
  rw [projIcc_of_mem zero_le_one ⟨ht.1, ht.2.trans (by norm_num)⟩,
    projIcc_of_mem zero_le_one ⟨by linarith [ht.2], by linarith [ht.1]⟩]
  exact ⟨hsym_val t ht, hharnack t ht⟩

/-- **Harnack-type inequality (`\label{lema Harnack}`, continuous-source statement)**: if
`u : DirH01` solves `-u'' = h` weakly for a continuous nonnegative function `h : C([0, 1], ℝ)`
that is nondecreasing on `[0, 1 / 2]` and symmetric on `[0, 1 / 2]`, then
`harnackWeight t * ‖u‖ ≤ u.val ⟨t, _⟩` for all `t ∈ [0, 1 / 2]`. -/
theorem harnack_ineq_of_continuous_source {u : DirH01} {h : C(Icc (0 : ℝ) 1, ℝ)}
    (hh_nonneg : ∀ t : Icc (0 : ℝ) 1, 0 ≤ h t)
    (hh_sym : ∀ t (ht : t ∈ Icc (0 : ℝ) (1 / 2)),
      h ⟨t, ⟨ht.1, ht.2.trans (by norm_num)⟩⟩ =
        h ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩)
    (hh_mono : MonotoneOn (fun t ↦ h (projIcc 0 1 zero_le_one t)) (Icc 0 (1 / 2)))
    (hu_weak : ∀ φ : DirH01,
      ⟪u, φ⟫_ℝ = ∫ s in Ioo (0 : ℝ) 1,
        h (projIcc 0 1 zero_le_one s) * φ.val (projIcc 0 1 zero_le_one s)) :
    ∀ t (ht : t ∈ Icc (0 : ℝ) (1 / 2)),
      harnackWeight t * ‖u‖ ≤ u.val ⟨t, ⟨ht.1, ht.2.trans (by norm_num)⟩⟩ := by
  let hExt : ℝ → ℝ := fun s ↦ h (projIcc 0 1 zero_le_one s)
  have hhExt_cont : Continuous hExt := h.continuous.comp continuous_projIcc
  have hhExt_mem := memLp_two_Ioo_of_continuous hhExt_cont
  let v : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) := hhExt_mem.toLp hExt
  have hu_eq : u = greenOp v := by
    apply dirH01_ext_of_forall_inner_eq
    intro φ
    rw [hu_weak φ, inner_greenOp_eq_integral]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hhExt_mem.coeFn_toLp] with s hs hmem
    rw [hs hmem]
  rw [hu_eq]
  refine (harnack_ineq_of_nondecreasing_source hhExt_mem.coeFn_toLp
    (hhExt_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self) (fun t ht ↦ by
      dsimp only [hExt]
      rw [projIcc_of_mem zero_le_one ht]
      exact hh_nonneg ⟨t, ht⟩) (fun t ht ↦ by
      dsimp only [hExt]
      rw [projIcc_of_mem zero_le_one ⟨ht.1, ht.2.trans (by norm_num)⟩,
        projIcc_of_mem zero_le_one ⟨by linarith [ht.2], by linarith [ht.1]⟩]
      exact hh_sym t ht) hh_mono).2

/-- `sinPiDirH01` belongs to `dirichletCone \ {0}`. -/
theorem sinPiDirH01_mem_dirichletCone_diff_zero : sinPiDirH01 ∈ dirichletCone \ {0} := by
  let hC : C(Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun t ↦ Real.pi ^ 2 * Real.sin (Real.pi * t.1),
      continuous_const.mul ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).comp
        continuous_subtype_val)⟩
  have hg_cont : Continuous (fun t : ℝ ↦ Real.pi * Real.cos (Real.pi * t)) :=
    continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hneg_cont : Continuous (fun t : ℝ ↦ -(Real.pi ^ 2 * Real.sin (Real.pi * t))) :=
    (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).neg
  have hg_mem := memLp_two_Ioo_of_continuous hg_cont
  have hneg_mem := memLp_two_Ioo_of_continuous hneg_cont
  have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.pi * Real.cos (Real.pi * s))
      (-(Real.pi ^ 2 * Real.sin (Real.pi * t))) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ Real.pi * s) Real.pi t := by
      simpa using (hasDerivAt_id' t).const_mul Real.pi
    refine ((Real.hasDerivAt_cos (Real.pi * t)).comp t hlin |>.const_mul Real.pi).congr_deriv ?_
    ring
  have hweak_d : TauCeti.HasWeakFDerivOn volume unitIoo
      (fun t : ℝ ↦ Real.pi * Real.cos (Real.pi * t))
      (fun t ↦ innerSL ℝ (-(Real.pi ^ 2 * Real.sin (Real.pi * t)))) := by
    apply TauCeti.hasWeakFDerivOn_iff.2
    intro c
    have hline : TauCeti.HasWeakLineDerivOn volume unitIoo
        (fun t : ℝ ↦ Real.pi * Real.cos (Real.pi * t))
        (fun t : ℝ ↦ -(Real.pi ^ 2 * Real.sin (Real.pi * t))) 1 :=
      TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
        (hg_cont.locallyIntegrable.locallyIntegrableOn (s := unitIoo))
        (hneg_cont.locallyIntegrable.locallyIntegrableOn (s := unitIoo))
        (fun t _ ↦ hasLineDerivAt_one_of_hasDerivAt hd t)
    simpa [Pi.smul_def, smul_eq_mul, real_inner_comm, mul_comm] using hline.smul_direction c
  let u' : TauCeti.W1p volume unitIoo 2 :=
    TauCeti.W1p.mk (hg_mem.toLp _) (hneg_mem.toLp _)
      ((hweak_d.congr_ae hg_mem.coeFn_toLp.symm).congr_ae_deriv
        (by filter_upwards [hneg_mem.coeFn_toLp] with t ht; rw [ht]))
  have hu'_rep : TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one u' =
      ⟨fun t ↦ Real.pi * Real.cos (Real.pi * t.1), hg_cont.comp continuous_subtype_val⟩ := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one]
    have hval : TauCeti.W1p.value u' =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun t : ℝ ↦ Real.pi * Real.cos (Real.pi * t) := by
      dsimp only [u']
      rw [TauCeti.W1p.value_mk (mu := volume) (Omega := unitIoo) (p := 2)]
      exact MemLp.coeFn_toLp _
    filter_upwards [hval, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    rw [ht, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hmem)]; rfl
  have hweak_sin : ∀ φ : DirH01,
      ⟪sinPiDirH01, φ⟫_ℝ = ∫ s in Ioo (0 : ℝ) 1,
        hC (projIcc 0 1 zero_le_one s) * φ.val (projIcc 0 1 zero_le_one s) := by
    intro φ
    have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub zero_lt_one
      u' φ.toW1p
    have htr : TauCeti.W1p.intervalTraceL (p := 2) zero_lt_one φ.toW1p = 0 :=
      TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule zero_lt_one φ.toW1p0.2
    rw [htr, Prod.snd_zero, Prod.fst_zero, mul_zero, mul_zero, sub_zero, zero_sub] at hibp
    have hlhs : ∫ t in (0 : ℝ)..1, TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one u'
        (projIcc 0 1 zero_le_one t) * TauCeti.W1p.gradient φ.toW1p t = ⟪sinPiDirH01, φ⟫_ℝ := by
      rw [DirH01.inner_eq_integral, integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp derivLp_sinPiDirH01_ae] with t ht hmem
      rw [hu'_rep, ht hmem]
      change Real.pi * Real.cos (Real.pi * (projIcc 0 1 zero_le_one t : ℝ)) * _ = _
      rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hmem)]
    have hrhs : -∫ t in (0 : ℝ)..1, TauCeti.W1p.gradient u' t *
        TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one φ.toW1p
          (projIcc 0 1 zero_le_one t) =
        ∫ s in Ioo (0 : ℝ) 1,
          hC (projIcc 0 1 zero_le_one s) * φ.val (projIcc 0 1 zero_le_one s) := by
      rw [integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_neg]
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      have hg_ae : TauCeti.W1p.gradient u' =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
          fun s ↦ -(Real.pi ^ 2 * Real.sin (Real.pi * s)) := by
        dsimp only [u']
        rw [TauCeti.W1p.gradient_mk (mu := volume) (Omega := unitIoo) (p := 2) _ _ _]
        exact MemLp.coeFn_toLp _
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hg_ae] with s hs hmem
      rw [hs hmem, ← DirH01.val_def, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hmem)]
      change -(-(Real.pi ^ 2 * Real.sin (Real.pi * s)) * φ.val _) =
        (Real.pi ^ 2 * Real.sin (Real.pi * s)) * φ.val _
      ring
    rw [← hlhs, hibp, hrhs]
  have hharnack := harnack_ineq_of_continuous_source
    (fun t ↦ mul_nonneg (sq_nonneg Real.pi)
      (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le t.2.1)
        (mul_le_of_le_one_right Real.pi_pos.le t.2.2)))
    (fun t _ ↦ by
      change Real.pi ^ 2 * Real.sin (Real.pi * t) = Real.pi ^ 2 * Real.sin (Real.pi * (1 - t))
      have harg : Real.pi * (1 - t) = Real.pi - Real.pi * t := by ring
      rw [harg, Real.sin_pi_sub])
    (fun t₁ ht₁ t₂ ht₂ hle ↦ by
      dsimp only [hC]
      rw [projIcc_of_mem zero_le_one ⟨ht₁.1, ht₁.2.trans (by norm_num)⟩,
        projIcc_of_mem zero_le_one ⟨ht₂.1, ht₂.2.trans (by norm_num)⟩]
      exact mul_le_mul_of_nonneg_left
        (Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [mul_nonneg Real.pi_pos.le ht₁.1, Real.pi_pos])
          (by nlinarith [Real.pi_pos, ht₂.2])
          (mul_le_mul_of_nonneg_left hle Real.pi_pos.le))
        (sq_nonneg Real.pi))
    hweak_sin
  have hcone : sinPiDirH01 ∈ dirichletCone := by
    refine ⟨fun t₁ ht₁ t₂ ht₂ hle ↦ ?_, fun t ht ↦ ?_⟩
    · dsimp only
      rw [projIcc_of_mem zero_le_one ⟨ht₁.1, ht₁.2.trans (by norm_num)⟩,
        projIcc_of_mem zero_le_one ⟨ht₂.1, ht₂.2.trans (by norm_num)⟩,
        val_sinPiDirH01, val_sinPiDirH01]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [mul_nonneg Real.pi_pos.le ht₁.1, Real.pi_pos])
        (by nlinarith [Real.pi_pos, ht₂.2])
        (mul_le_mul_of_nonneg_left hle Real.pi_pos.le)
    · rw [projIcc_of_mem zero_le_one ⟨ht.1, ht.2.trans (by norm_num)⟩,
        projIcc_of_mem zero_le_one ⟨by linarith [ht.2], by linarith [ht.1]⟩]
      refine ⟨?_, hharnack t ht⟩
      rw [val_sinPiDirH01, val_sinPiDirH01]
      have harg : Real.pi * (1 - t) = Real.pi - Real.pi * t := by ring
      rw [harg, Real.sin_pi_sub]
  refine ⟨hcone, fun hzero ↦ ?_⟩
  have hv := congrArg (fun u : DirH01 ↦ u.val ⟨1 / 2, by norm_num, by norm_num⟩) hzero
  rw [val_sinPiDirH01, DirH01.val_zero_func, ContinuousMap.zero_apply] at hv
  have hpi2 : Real.pi * (1 / 2 : ℝ) = Real.pi / 2 := by ring
  rw [hpi2, Real.sin_pi_div_two] at hv
  exact one_ne_zero hv

/-- The cone `dirichletCone` is a closed nondegenerate cone in `DirH01`. -/
theorem isNondegenerateCone_dirichletCone : IsNondegenerateCone dirichletCone := by
  refine ⟨?_, ⟨sinPiDirH01, sinPiDirH01_mem_dirichletCone_diff_zero⟩, ?_, ?_⟩
  · -- Closedness of `dirichletCone`
    have h1 : IsClosed {u : DirH01 |
        MonotoneOn (fun t ↦ u.val (projIcc 0 1 zero_le_one t)) (Icc 0 (1 / 2))} := by
      have heq : {u : DirH01 |
          MonotoneOn (fun t ↦ u.val (projIcc 0 1 zero_le_one t)) (Icc 0 (1 / 2))} =
          ⋂ (t₁ : ℝ) (_ : t₁ ∈ Icc (0 : ℝ) (1 / 2)) (t₂ : ℝ) (_ : t₂ ∈ Icc (0 : ℝ) (1 / 2))
            (_ : t₁ ≤ t₂),
            {u : DirH01 | u.val (projIcc 0 1 zero_le_one t₁) ≤
              u.val (projIcc 0 1 zero_le_one t₂)} := by
        ext u
        simp only [mem_ofPred_eq, mem_iInter]
        exact ⟨fun h t₁ ht₁ t₂ ht₂ hle ↦ h ht₁ ht₂ hle,
          fun h t₁ ht₁ t₂ ht₂ hle ↦ h t₁ ht₁ t₂ ht₂ hle⟩
      rw [heq]
      refine isClosed_iInter fun t₁ ↦ isClosed_iInter fun _ ↦
        isClosed_iInter fun t₂ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ ?_
      exact isClosed_le ((ContinuousMap.evalCLM ℝ (projIcc 0 1 zero_le_one t₁)).continuous.comp
          DirH01.valCLM.continuous)
        ((ContinuousMap.evalCLM ℝ (projIcc 0 1 zero_le_one t₂)).continuous.comp
          DirH01.valCLM.continuous)
    have h2 : IsClosed {u : DirH01 | ∀ t ∈ Icc (0 : ℝ) (1 / 2),
        u.val (projIcc 0 1 zero_le_one t) = u.val (projIcc 0 1 zero_le_one (1 - t)) ∧
        harnackWeight t * ‖u‖ ≤ u.val (projIcc 0 1 zero_le_one t)} := by
      have heq : {u : DirH01 | ∀ t ∈ Icc (0 : ℝ) (1 / 2),
          u.val (projIcc 0 1 zero_le_one t) = u.val (projIcc 0 1 zero_le_one (1 - t)) ∧
          harnackWeight t * ‖u‖ ≤ u.val (projIcc 0 1 zero_le_one t)} =
          ⋂ (t : ℝ) (_ : t ∈ Icc (0 : ℝ) (1 / 2)),
            {u : DirH01 | u.val (projIcc 0 1 zero_le_one t) =
              u.val (projIcc 0 1 zero_le_one (1 - t))} ∩
            {u : DirH01 | harnackWeight t * ‖u‖ ≤ u.val (projIcc 0 1 zero_le_one t)} := by
        ext u; simp
      rw [heq]
      refine isClosed_iInter fun t ↦ isClosed_iInter fun _ ↦ IsClosed.inter ?_ ?_
      · exact isClosed_eq
          ((ContinuousMap.evalCLM ℝ (projIcc 0 1 zero_le_one t)).continuous.comp
            DirH01.valCLM.continuous)
          ((ContinuousMap.evalCLM ℝ (projIcc 0 1 zero_le_one (1 - t))).continuous.comp
            DirH01.valCLM.continuous)
      · exact isClosed_le (continuous_const.mul continuous_norm)
          ((ContinuousMap.evalCLM ℝ (projIcc 0 1 zero_le_one t)).continuous.comp
            DirH01.valCLM.continuous)
    exact h1.inter h2
  · -- Nonnegative scalar multiplication `c • dirichletCone ⊆ dirichletCone`
    rintro c hc _ ⟨u, hu, rfl⟩
    refine ⟨fun t₁ ht₁ t₂ ht₂ hle ↦ ?_, fun t ht ↦ ?_⟩
    · simp only [DirH01.val_smul, ContinuousMap.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hu.1 ht₁ ht₂ hle) hc
    · simp only [DirH01.val_smul, ContinuousMap.smul_apply, smul_eq_mul]
      rw [norm_smul, Real.norm_of_nonneg hc]
      refine ⟨by rw [(hu.2 t ht).1], ?_⟩
      calc
        harnackWeight t * (c * ‖u‖) = c * (harnackWeight t * ‖u‖) := by ring
        _ ≤ c * u.val (projIcc 0 1 zero_le_one t) :=
            mul_le_mul_of_nonneg_left (hu.2 t ht).2 hc
  · -- Addition `dirichletCone + dirichletCone ⊆ dirichletCone`
    rintro _ ⟨u, hu, v, hv, rfl⟩
    refine ⟨fun t₁ ht₁ t₂ ht₂ hle ↦ ?_, fun t ht ↦ ?_⟩
    · simp only [DirH01.val_add, ContinuousMap.add_apply]
      exact add_le_add (hu.1 ht₁ ht₂ hle) (hv.1 ht₁ ht₂ hle)
    · simp only [DirH01.val_add, ContinuousMap.add_apply]
      refine ⟨by rw [(hu.2 t ht).1, (hv.2 t ht).1], ?_⟩
      exact (mul_le_mul_of_nonneg_left (norm_add_le u v) (harnackWeight_nonneg ht)).trans
        (by linarith [(hu.2 t ht).2, (hv.2 t ht).2])

end

end DirichletConeAndHarnack

end Papers.arxiv_2503_12371
