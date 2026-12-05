module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hind El Baggari, Ilham Ouelddris,
   "Logarithmic Convexity and impulse Approximate Controllability for Degenerate Parabolic
   Equations with Robin Boundary Conditions", arXiv:2505.03663v1,
   https://arxiv.org/abs/2505.03663v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_03663.CarlemanCommutator

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Carleman Conjugation PDE, Commutator Integration by Parts, and Energy-Dirichlet ODIs

Formalization of Section 3.2 (Steps 1, 2, 3, and 4, lines 226–492) of `arXiv:2505.03663` from
classical solutions `IsClassicalDegenerateRobinSol` of `\eqref{1.2}`:
1. **Domain membership & conjugated PDE (`Step 1`, `\eqref{Robine}`, `\eqref{eqqq1}`)**:
   `memDegenerateRobinDomain_carlemanConjState` proves that $w(t, x) = e^{\phi(x, t)/2} u(t, x)$
   belongs to $D(\mathcal{A})$ whenever $u(t) \in D(\mathcal{A})$, and `deriv_carlemanConjState_eq`
   proves $\partial_t w(t, x) = \mathcal{S} w(t, x) + \mathcal{A} w(t, x)$ on
   $(0, 1) \times (0, T)$.
2. **Energy derivative & Cauchy–Schwarz (`Step 2`, `\eqref{eqqq3}`)**:
   `hasDerivAt_carlemanConjEnergy` proves $E_w'(t) = -2 D_w(t)$ for
   $E_w(t) = \int_0^1 w(t, x)^2\,dx$ and $D_w(t) = \int_0^1 (-\mathcal{S} w(t, x)) w(t, x)\,dx$,
   and `carlemanConjDirichlet_sq_le` proves $D_w(t)^2 \le S_w^2(t) E_w(t)$.
3. **Carleman commutator integration by parts & boundary cancellations (`Steps 3–4`,
   `\eqref{eqqq9}`–`\eqref{eq28}`)**:
   `carlemanCommutator_boundary_ge_neg_quadBound` and `deriv_carlemanConjDirichlet_le` prove
   $D_w'(t) \le -2 S_w^2(t) + \mathcal{Q} w(t)$ directly from the boundary conditions at $x = 0$
   and $x = 1$.

## Main declarations

* `Papers.«arxiv-2505.03663».carlemanConjEnergy`,
  `Papers.«arxiv-2505.03663».carlemanConjDirichlet`, and
  `Papers.«arxiv-2505.03663».carlemanSymOpNormSq`: conjugated energy $E_w(t)$, Dirichlet form
  $D_w(t) = \langle -\mathcal{S} w, w \rangle$, and $\|\mathcal{S} w\|_{L^2(0, 1)}^2$.
* `Papers.«arxiv-2505.03663».memDegenerateRobinDomain_carlemanConjState` and
  `Papers.«arxiv-2505.03663».deriv_carlemanConjState_eq`: conjugated domain membership and PDE
  $\partial_t w = \mathcal{S} w + \mathcal{A} w$ (`Step 1`).
* `Papers.«arxiv-2505.03663».hasDerivAt_carlemanConjEnergy`,
  `Papers.«arxiv-2505.03663».carlemanConjDirichlet_sq_le`, and
  `Papers.«arxiv-2505.03663».deriv_carlemanConjDirichlet_le`: conjugated energy derivative,
  Cauchy–Schwarz bound, and Carleman commutator differential inequality (`Steps 2–4`).

## Source correspondence

- `main.tex`:
  - Section 3.2 Step 1 (`\eqref{Robine}`, `\eqref{eqqq1}`, lines 226–290) —
    `memDegenerateRobinDomain_carlemanConjState`, `deriv_carlemanConjState_eq`.
  - Section 3.2 Steps 2–4 (`\eqref{eqqq3}`–`\eqref{eq28}`, lines 292–492) —
    `hasDerivAt_carlemanConjEnergy`, `carlemanConjDirichlet_sq_le`,
    `carlemanCommutator_boundary_ge_neg_quadBound`, `deriv_carlemanConjDirichlet_le`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Interval InnerProductSpace

namespace Papers.arxiv_2505_03663

/-! ### Conjugated Energy, Dirichlet Form, and Spatial Operator Norm -/

/-- Conjugated $L^2(0, 1)$ energy $E_w(t) = \int_0^1 w(t, x)^2\,dx$ for $w = e^{\phi/2} u$. -/
def carlemanConjEnergy (α T s h : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, carlemanConjState α T s h u t x ^ 2

/-- Unfolding lemma for `carlemanConjEnergy`. -/
theorem carlemanConjEnergy_def (α T s h : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    carlemanConjEnergy α T s h u t = ∫ x in (0 : ℝ)..1, carlemanConjState α T s h u t x ^ 2 :=
  rfl

/-- Conjugated Dirichlet quadratic form $D_w(t) = \int_0^1 (-\mathcal{S} w(t, x)) w(t, x)\,dx$. -/
def carlemanConjDirichlet (α T s h : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1,
    (-carlemanSymOp α T s h t (carlemanConjState α T s h u t) x) *
      carlemanConjState α T s h u t x

/-- Unfolding lemma for `carlemanConjDirichlet`. -/
theorem carlemanConjDirichlet_def (α T s h : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    carlemanConjDirichlet α T s h u t =
      ∫ x in (0 : ℝ)..1,
        (-carlemanSymOp α T s h t (carlemanConjState α T s h u t) x) *
          carlemanConjState α T s h u t x :=
  rfl

/-- Squared $L^2(0, 1)$ norm $S_w^2(t) = \int_0^1 (\mathcal{S} w(t, x))^2\,dx$. -/
def carlemanSymOpNormSq (α T s h : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, carlemanSymOp α T s h t (carlemanConjState α T s h u t) x ^ 2

/-- Unfolding lemma for `carlemanSymOpNormSq`. -/
theorem carlemanSymOpNormSq_def (α T s h : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    carlemanSymOpNormSq α T s h u t =
      ∫ x in (0 : ℝ)..1, carlemanSymOp α T s h t (carlemanConjState α T s h u t) x ^ 2 :=
  rfl

/-! ### Exponential Weight Multiplication Preserves $D(\mathcal{A})$ (`Step 1`) -/

/-- Spatial derivative of the half-weight $\phi(x, t)/2$ for $x > 0$. -/
theorem hasDerivAt_halfWeight_space {α T s h x t : ℝ}
    (hα : IsDegeneracyRate α) (hx : 0 < x) (hθ : carlemanTheta T h t ≠ 0) :
    HasDerivAt (fun y ↦ carlemanWeight α T s h y t / 2)
      (-(s / (4 * (2 - α) * carlemanTheta T h t)) * x ^ (1 - α)) x := by
  have h2α : 2 - α ≠ 0 := by linarith [hα.2]
  have hd : HasDerivAt (fun y ↦ carlemanWeight α T s h y t / 2)
      (s * ((-(1 / (2 * (2 - α))) * x ^ (1 - α)) / carlemanTheta T h t) / 2) x := by
    simp only [carlemanWeight_apply]
    exact (((hasDerivAt_carlemanPhiSpace hα hx).div_const _).const_mul s).div_const 2
  refine hd.congr_deriv ?_
  field_simp [h2α, hθ]
  ring

/-- Spatial derivative of $x \mapsto e^{\phi(x, t)/2}$ for $x > 0$. -/
theorem hasDerivAt_expHalfWeight_space {α T s h x t : ℝ}
    (hα : IsDegeneracyRate α) (hx : 0 < x) (hθ : carlemanTheta T h t ≠ 0) :
    HasDerivAt (fun y ↦ Real.exp (carlemanWeight α T s h y t / 2))
      (-(s / (4 * (2 - α) * carlemanTheta T h t)) * x ^ (1 - α) *
        Real.exp (carlemanWeight α T s h x t / 2)) x := by
  have hd := (hasDerivAt_halfWeight_space (s := s) hα hx hθ).exp
  refine hd.congr_deriv ?_
  ring

/-- Continuity of $x \mapsto e^{\phi(x, t)/2}$ on $[0, 1]$. -/
theorem continuousOn_expHalfWeight {α : ℝ} (T s h t : ℝ)
    (hα : IsDegeneracyRate α) :
    ContinuousOn (fun x ↦ Real.exp (carlemanWeight α T s h x t / 2)) (Icc 0 1) := by
  have h2α : 0 < 2 - α := by linarith [hα.2]
  refine Real.continuous_exp.continuousOn.comp ?_ (mapsTo_univ _ _)
  simp_rw [carlemanWeight_apply, carlemanPhiSpace_apply]
  exact ((continuousOn_const.mul
    ((continuousOn_const.mul
      (continuous_id.rpow_const fun _ ↦ Or.inr h2α.le).continuousOn).div_const _)).div_const _)

private lemma absCont_expHalfWeight {α T s h t : ℝ}
    (hα : IsDegeneracyRate α) (hθ : carlemanTheta T h t ≠ 0) :
    AbsolutelyContinuousOnInterval (fun x ↦ Real.exp (carlemanWeight α T s h x t / 2)) 0 1 := by
  have h1α : 0 < 1 - α := by linarith [hα.2]
  have hcont := continuousOn_expHalfWeight T s h t hα
  set k : ℝ := -(s / (4 * (2 - α) * carlemanTheta T h t))
  let d : ℝ → ℝ := fun x ↦ k * x ^ (1 - α) * Real.exp (carlemanWeight α T s h x t / 2)
  have hd_cont : ContinuousOn d (Icc 0 1) := by
    refine (continuousOn_const.mul ?_).mul hcont
    exact (continuous_id.rpow_const fun _ ↦ Or.inr h1α.le).continuousOn
  have hd_int : IntervalIntegrable d volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    exact hd_cont.integrableOn_Icc
  have hac_int := hd_int.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  have hac_const : AbsolutelyContinuousOnInterval
      (fun _ : ℝ ↦ Real.exp (carlemanWeight α T s h 0 t / 2)) 0 1 :=
    ((contDiff_const (c := _)).contDiffOn (n := 1)).absolutelyContinuousOnInterval
  refine (hac_int.add hac_const).congr fun x hx ↦ ?_
  rw [uIcc_of_le zero_le_one] at hx
  dsimp only [Pi.add_apply]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
    (hcont.mono (Icc_subset_Icc le_rfl hx.2))
    (fun y hy ↦ hasDerivAt_expHalfWeight_space hα hy.1 hθ)
    (hd_int.mono_set (uIcc_subset_uIcc_left (by rwa [uIcc_of_le zero_le_one])))
  linarith

private lemma memLp_continuousOn_mul_of_memLp {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hg : MemLp g 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    MemLp (fun x ↦ f x * g x) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hM_nn : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  refine (hg.norm.const_mul M).mono'
    (((hf.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).mul
      hg.aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hM x (Ioo_subset_Icc_self hx)) (abs_nonneg _)

private lemma memLp_of_continuousOn_Icc {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  (memLp_two_iff_integrable_sq_norm
    ((hf.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)).mpr
    ((hf.norm.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self)

/-- Classical differentiability of $H^2_\alpha(0, 1)$ functions on $(0, 1)$. -/
theorem hasDerivAt_of_memH2Alpha {α : ℝ} {v : ℝ → ℝ} (hv : MemH2Alpha α v)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ v x ∧ x ^ α * deriv v x = hv.2.choose x := by
  set g := hv.2.choose
  obtain ⟨hg_ac, hg_eq, _⟩ := hv.2.choose_spec
  have hg_cont : ContinuousOn g (Icc 0 1) := by
    have h := hg_ac.continuousOn
    rwa [uIcc_of_le zero_le_one] at h
  set a : ℝ := x / 2
  set b : ℝ := (x + 1) / 2
  have ha0 : 0 < a := by dsimp only [a]; linarith [hx.1]
  have hax : a < x := by dsimp only [a]; linarith [hx.1]
  have hxb : x < b := by dsimp only [b]; linarith [hx.2]
  have hb1 : b < 1 := by dsimp only [b]; linarith [hx.2]
  have hab : a ≤ b := (hax.trans hxb).le
  have hsub_ioo : Icc a b ⊆ Ioo 0 1 := fun y hy ↦ ⟨ha0.trans_le hy.1, hy.2.trans_lt hb1⟩
  have hsub_icc : Icc a b ⊆ Icc 0 1 := Icc_subset_Icc ha0.le hb1.le
  let f : ℝ → ℝ := fun y ↦ y ^ (-α) * g y
  have hf_cont : ContinuousOn f (Icc a b) := by
    refine ContinuousOn.mul ?_ (hg_cont.mono hsub_icc)
    exact ContinuousOn.rpow_const continuousOn_id fun y hy ↦
      Or.inl (ha0.trans_le hy.1).ne'
  have hderiv_v_eq : EqOn (deriv v) f (Icc a b) := by
    intro y hy
    have hy_ioo : y ∈ Ioo 0 1 := hsub_ioo hy
    have hy_pos : 0 < y := hy_ioo.1
    have h1 := hg_eq y hy_ioo
    dsimp only [f]
    calc deriv v y = y ^ (-α) * (y ^ α * deriv v y) := by
          rw [← mul_assoc, ← Real.rpow_add hy_pos, neg_add_cancel, Real.rpow_zero, one_mul]
      _ = y ^ (-α) * g y := by rw [← h1]
  have hv_ac_ab : AbsolutelyContinuousOnInterval v a b := by
    refine hv.1.2.1.mono ?_
    rw [uIcc_of_le hab, uIcc_of_le zero_le_one]
    exact hsub_icc
  have hv_rep : ∀ y ∈ Icc a b, v y = v a + ∫ z in a..y, f z := by
    intro y hy
    have hy_ac : AbsolutelyContinuousOnInterval v a y := by
      refine hv_ac_ab.mono ?_
      rw [uIcc_of_le hy.1, uIcc_of_le hab]
      exact Icc_subset_Icc le_rfl hy.2
    have hftc := hy_ac.integral_deriv_eq_sub
    have hint_eq : (∫ z in a..y, deriv v z) = ∫ z in a..y, f z := by
      refine intervalIntegral.integral_congr fun z hz ↦ ?_
      rw [uIcc_of_le hy.1] at hz
      exact hderiv_v_eq ⟨hz.1, hz.2.trans hy.2⟩
    linarith
  have hf_int : IntervalIntegrable f volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact hf_cont.integrableOn_Icc
  have hf_int_ax : IntervalIntegrable f volume a x :=
    hf_int.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hab]; exact ⟨hax.le, hxb.le⟩))
  have hftc_right := intervalIntegral.integral_hasStrictDerivAt_right hf_int_ax
    ((hf_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo (x := x) ⟨hax, hxb⟩)
    (hf_cont.continuousAt (Icc_mem_nhds hax hxb))
  have hd_v : HasDerivAt v (f x) x := by
    have h1 := hftc_right.hasDerivAt.const_add (v a)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds hax hxb] with y hy
    exact hv_rep y hy
  exact ⟨hd_v.differentiableAt, (hg_eq x hx).symm⟩

/-- Multiplication by the half-weight $e^{\phi(\cdot, t)/2}$ preserves membership in
$D(\mathcal{A})$ (`Step 1`, line 239): if $v \in D(\mathcal{A})$, then
$x \mapsto e^{\phi(x, t)/2} v(x)$ belongs to $D(\mathcal{A})$. -/
theorem memDegenerateRobinDomain_expHalfWeight_mul {α β₀ β₁ T s h t : ℝ}
    (hα : IsDegeneracyRate α) (hθ : carlemanTheta T h t ≠ 0)
    {v : ℝ → ℝ} (hv : MemDegenerateRobinDomain α β₀ β₁ v) :
    MemDegenerateRobinDomain α β₀ β₁
      (fun x ↦ Real.exp (carlemanWeight α T s h x t / 2) * v x) := by
  have h1α : 0 < 1 - α := by linarith [hα.2]
  have h2α : 0 < 2 - α := by linarith [hα.2]
  have h1α_half : 0 < 1 - α / 2 := by linarith [hα.1, hα.2]
  set E : ℝ → ℝ := fun x ↦ Real.exp (carlemanWeight α T s h x t / 2)
  set c : ℝ := -(s / (4 * (2 - α) * carlemanTheta T h t))
  have hE_cont : ContinuousOn E (Icc 0 1) := continuousOn_expHalfWeight T s h t hα
  have hE_ac : AbsolutelyContinuousOnInterval E 0 1 := absCont_expHalfWeight hα hθ
  have hv_cont : ContinuousOn v (Icc 0 1) := by
    have h := hv.1.1.2.1.continuousOn
    rwa [uIcc_of_le zero_le_one] at h
  have hE0 : E 0 = 1 := by
    dsimp only [E]
    rw [carlemanWeight_apply, carlemanPhiSpace_apply, Real.zero_rpow h2α.ne']
    simp
  have hw_lp : MemLp (fun x ↦ E x * v x) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    memLp_continuousOn_mul_of_memLp hE_cont hv.1.1.1
  have hw_ac : AbsolutelyContinuousOnInterval (fun x ↦ E x * v x) 0 1 :=
    hE_ac.mul hv.1.1.2.1
  have hderiv_w : ∀ᵐ x, x ∈ uIoc (0 : ℝ) 1 →
      deriv (fun y ↦ E y * v y) x = E x * deriv v x + c * x ^ (1 - α) * E x * v x := by
    filter_upwards [hv.1.1.2.1.ae_differentiableAt] with x hx hmem
    rw [uIoc_of_le zero_le_one] at hmem
    have hdiff_v := hx (by rw [uIcc_of_le zero_le_one]; exact ⟨hmem.1.le, hmem.2⟩)
    have hdiff_E := hasDerivAt_expHalfWeight_space (s := s) hα hmem.1 hθ
    exact ((hdiff_E.mul hdiff_v.hasDerivAt).congr_deriv (by ring)).deriv
  have hxw_lp : MemLp (fun x ↦ x ^ (α / 2) * deriv (fun y ↦ E y * v y) x) 2
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have hterm1 : MemLp (fun x ↦ E x * (x ^ (α / 2) * deriv v x)) 2
        (volume.restrict (Ioo (0 : ℝ) 1)) :=
      memLp_continuousOn_mul_of_memLp hE_cont hv.1.1.2.2.1
    have hterm2 : MemLp (fun x ↦ c * x ^ (1 - α / 2) * E x * v x) 2
        (volume.restrict (Ioo (0 : ℝ) 1)) :=
      memLp_of_continuousOn_Icc
        (((continuousOn_const.mul
          (continuous_id.rpow_const fun _ ↦ Or.inr h1α_half.le).continuousOn).mul
          hE_cont).mul hv_cont)
    refine (hterm1.add hterm2).ae_eq ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hderiv_w] with x hx hmem
    have hmem_u : x ∈ uIoc (0 : ℝ) 1 := by
      rw [uIoc_of_le zero_le_one]; exact ⟨hmem.1, hmem.2.le⟩
    rw [Pi.add_apply, hx hmem_u]
    have hrpow : x ^ (α / 2) * x ^ (1 - α) = x ^ (1 - α / 2) := by
      rw [← Real.rpow_add hmem.1]; congr 1; ring
    calc E x * (x ^ (α / 2) * deriv v x) + c * x ^ (1 - α / 2) * E x * v x
        = x ^ (α / 2) * E x * deriv v x + c * (x ^ (α / 2) * x ^ (1 - α)) * E x * v x := by
          rw [hrpow]; ring
      _ = x ^ (α / 2) * (E x * deriv v x + c * x ^ (1 - α) * E x * v x) := by ring
  have hw1 : E 1 * v 1 = 0 := by rw [hv.1.1.2.2.2, mul_zero]
  have hmem1 : MemH1Alpha α (fun x ↦ E x * v x) := ⟨hw_lp, hw_ac, hxw_lp, hw1⟩
  set gu := hv.1.2.choose
  obtain ⟨hgu_ac, hgu_eq, hdgu_lp⟩ := hv.1.2.choose_spec
  have hgu_cont : ContinuousOn gu (Icc 0 1) := by
    have h := hgu_ac.continuousOn
    rwa [uIcc_of_le zero_le_one] at h
  let gw : ℝ → ℝ := fun x ↦ E x * (gu x + c * x * v x)
  have hlin_ac : AbsolutelyContinuousOnInterval (fun x ↦ c * x * v x) 0 1 := by
    have h1 : AbsolutelyContinuousOnInterval (fun x ↦ c * x) 0 1 :=
      ((contDiff_const.mul contDiff_id).contDiffOn (n := 1)).absolutelyContinuousOnInterval
    exact h1.mul hv.1.1.2.1
  have hgw_ac : AbsolutelyContinuousOnInterval gw 0 1 :=
    hE_ac.mul (hgu_ac.add hlin_ac)
  have hgw_eq : ∀ x ∈ Ioo (0 : ℝ) 1, gw x = x ^ α * deriv (fun y ↦ E y * v y) x := by
    intro x hx
    obtain ⟨hdiff_v, hgu_x⟩ := hasDerivAt_of_memH2Alpha hv.1 hx
    have hdiff_E := hasDerivAt_expHalfWeight_space (s := s) hα hx.1 hθ
    have hderiv_at : deriv (fun y ↦ E y * v y) x =
        E x * deriv v x + c * x ^ (1 - α) * E x * v x :=
      ((hdiff_E.mul hdiff_v.hasDerivAt).congr_deriv (by ring)).deriv
    have hrpow : x ^ α * x ^ (1 - α) = x := by
      rw [← Real.rpow_add hx.1, add_sub_cancel, Real.rpow_one]
    have hgu_x' : gu x = x ^ α * deriv v x := hgu_eq x hx
    dsimp only [gw]
    rw [hderiv_at, hgu_x']
    calc E x * (x ^ α * deriv v x + c * x * v x)
        = x ^ α * E x * deriv v x + c * (x ^ α * x ^ (1 - α)) * E x * v x := by
          rw [hrpow]; ring
      _ = x ^ α * (E x * deriv v x + c * x ^ (1 - α) * E x * v x) := by ring
  have hdgw_lp : MemLp (deriv gw) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have hdgw_ae : ∀ᵐ x, x ∈ Ioo (0 : ℝ) 1 →
        deriv gw x = E x * deriv gu x +
          (c * x ^ (1 - α) * E x * (gu x + c * x * v x) +
            E x * (c * v x + c * x ^ (1 - α) * gu x)) := by
      filter_upwards [hgu_ac.ae_differentiableAt,
        hv.1.1.2.1.ae_differentiableAt] with x hx1 hx2 hmem
      have hmem_icc : x ∈ uIcc (0 : ℝ) 1 := by
        rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self hmem
      have hd_E := hasDerivAt_expHalfWeight_space (s := s) hα hmem.1 hθ
      have hd_gu := (hx1 hmem_icc).hasDerivAt
      have hd_v := (hx2 hmem_icc).hasDerivAt
      have hd_lin : HasDerivAt (fun y ↦ c * y * v y) (c * v x + c * x * deriv v x) x := by
        have h1 : HasDerivAt (fun y ↦ c * y) c x := by simpa using (hasDerivAt_id x).const_mul c
        exact (h1.mul hd_v).congr_deriv (by ring)
      have hd_gw : deriv (fun y ↦ E y * (gu y + c * y * v y)) x =
          (-(s / (4 * (2 - α) * carlemanTheta T h t)) * x ^ (1 - α) * E x) *
              (gu x + c * x * v x) +
            E x * (deriv gu x + (c * v x + c * x * deriv v x)) :=
        (hd_E.mul (hd_gu.add hd_lin)).deriv
      have hgu_x' : gu x = x ^ α * deriv v x := hgu_eq x hmem
      have hxv : x * deriv v x = x ^ (1 - α) * gu x := by
        rw [hgu_x', ← mul_assoc, ← Real.rpow_add hmem.1, sub_add_cancel, Real.rpow_one]
      change deriv (fun y ↦ E y * (gu y + c * y * v y)) x = _
      rw [hd_gw, mul_assoc c x (deriv v x), hxv]
      dsimp only [c]
      ring
    have hterm_a : MemLp (fun x ↦ E x * deriv gu x) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
      memLp_continuousOn_mul_of_memLp hE_cont hdgu_lp
    have hterm_b : MemLp (fun x ↦ c * x ^ (1 - α) * E x * (gu x + c * x * v x) +
        E x * (c * v x + c * x ^ (1 - α) * gu x)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
      refine memLp_of_continuousOn_Icc ?_
      have hx1α : ContinuousOn (fun x : ℝ ↦ x ^ (1 - α)) (Icc 0 1) :=
        (continuous_id.rpow_const fun _ ↦ Or.inr h1α.le).continuousOn
      have hcxv : ContinuousOn (fun x ↦ c * x * v x) (Icc 0 1) :=
        (continuousOn_const.mul continuousOn_id).mul hv_cont
      refine (((continuousOn_const.mul hx1α).mul hE_cont).mul (hgu_cont.add hcxv)).add ?_
      exact hE_cont.mul ((continuousOn_const.mul hv_cont).add
        ((continuousOn_const.mul hx1α).mul hgu_cont))
    refine (hterm_a.add hterm_b).ae_eq ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hdgw_ae] with x hx hmem
    rw [Pi.add_apply, hx hmem]
  have hgw_cont : ContinuousOn gw (Icc 0 1) := by
    have h := hgw_ac.continuousOn
    rwa [uIcc_of_le zero_le_one] at h
  have hflux : robinBoundaryFlux α (fun x ↦ E x * v x) = gw 0 :=
    robinBoundaryFlux_eq_of_eqOn hgw_cont hgw_eq
  have hflux_v : robinBoundaryFlux α v = gu 0 :=
    robinBoundaryFlux_eq_of_eqOn hgu_cont hgu_eq
  have hgw0 : gw 0 = gu 0 := by
    dsimp only [gw]; rw [hE0]; ring
  refine ⟨⟨hmem1, gw, hgw_ac, hgw_eq, hdgw_lp⟩, ?_⟩
  change β₀ * (E 0 * v 0) - β₁ * robinBoundaryFlux α (fun x ↦ E x * v x) = 0
  rw [hflux, hE0, hgw0, ← hflux_v, one_mul]
  exact hv.2

/-- Conjugated state $w(t, \cdot) = e^{\phi(\cdot, t)/2} u(t, \cdot)$ belongs to $D(\mathcal{A})$
for every $t \in (0, T]$ (`Step 1`, line 239). -/
theorem memDegenerateRobinDomain_carlemanConjState {α β₀ β₁ T s h t : ℝ}
    (hα : IsDegeneracyRate α) (hθ : carlemanTheta T h t ≠ 0)
    {u : ℝ → ℝ → ℝ} (hu : MemDegenerateRobinDomain α β₀ β₁ (u t)) :
    MemDegenerateRobinDomain α β₀ β₁ (carlemanConjState α T s h u t) :=
  memDegenerateRobinDomain_expHalfWeight_mul hα hθ hu

private lemma memDegenerateRobinDomain_rpow_two_sub_alpha_mul {α β₀ β₁ c : ℝ}
    (hα : IsDegeneracyRate α)
    {v : ℝ → ℝ} (hv : MemDegenerateRobinDomain α β₀ β₁ v) :
    MemDegenerateRobinDomain α β₀ β₁ (fun x ↦ c * x ^ (2 - α) * v x) := by
  have h1α : 0 < 1 - α := by linarith [hα.2]
  have h2α : 0 < 2 - α := by linarith [hα.2]
  have h1α_half : 0 < 1 - α / 2 := by linarith [hα.1, hα.2]
  have h2α_half : 0 < 2 - α / 2 := by linarith [hα.1, hα.2]
  set P : ℝ → ℝ := fun x ↦ c * x ^ (2 - α)
  have hP_cont : ContinuousOn P (Icc 0 1) :=
    continuousOn_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr h2α.le).continuousOn
  have hP_deriv : ∀ x > (0 : ℝ), HasDerivAt P (c * (2 - α) * x ^ (1 - α)) x := by
    intro x hx
    have hd := (Real.hasDerivAt_rpow_const (Or.inl hx.ne') (p := 2 - α)).const_mul c
    refine hd.congr_deriv ?_
    have hexp : 2 - α - 1 = 1 - α := by ring
    rw [hexp]; ring
  have hP_ac : AbsolutelyContinuousOnInterval P 0 1 := by
    let d : ℝ → ℝ := fun x ↦ c * (2 - α) * x ^ (1 - α)
    have hd_cont : ContinuousOn d (Icc 0 1) :=
      continuousOn_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr h1α.le).continuousOn
    have hd_int : IntervalIntegrable d volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
      exact hd_cont.integrableOn_Icc
    have hac_int := hd_int.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
    refine hac_int.congr fun x hx ↦ ?_
    rw [uIcc_of_le zero_le_one] at hx
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
      (hP_cont.mono (Icc_subset_Icc le_rfl hx.2))
      (fun y hy ↦ hP_deriv y hy.1)
      (hd_int.mono_set (uIcc_subset_uIcc_left (by rwa [uIcc_of_le zero_le_one])))
    have hP0 : P 0 = 0 := by dsimp only [P]; rw [Real.zero_rpow h2α.ne', mul_zero]
    linarith
  have hv_cont : ContinuousOn v (Icc 0 1) := by
    have h := hv.1.1.2.1.continuousOn
    rwa [uIcc_of_le zero_le_one] at h
  have hw_lp : MemLp (fun x ↦ P x * v x) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    memLp_continuousOn_mul_of_memLp hP_cont hv.1.1.1
  have hw_ac : AbsolutelyContinuousOnInterval (fun x ↦ P x * v x) 0 1 := hP_ac.mul hv.1.1.2.1
  have hxw_lp : MemLp (fun x ↦ x ^ (α / 2) * deriv (fun y ↦ P y * v y) x) 2
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have hterm1 : MemLp (fun x ↦ P x * (x ^ (α / 2) * deriv v x)) 2
        (volume.restrict (Ioo (0 : ℝ) 1)) :=
      memLp_continuousOn_mul_of_memLp hP_cont hv.1.1.2.2.1
    have hterm2 : MemLp (fun x ↦ c * (2 - α) * x ^ (1 - α / 2) * v x) 2
        (volume.restrict (Ioo (0 : ℝ) 1)) :=
      memLp_of_continuousOn_Icc
        ((continuousOn_const.mul
          (continuous_id.rpow_const fun _ ↦ Or.inr h1α_half.le).continuousOn).mul hv_cont)
    refine (hterm1.add hterm2).ae_eq ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hv.1.1.2.1.ae_differentiableAt] with x hx hmem
    have hmem_icc : x ∈ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self hmem
    have hd_mul : deriv (fun y ↦ P y * v y) x = c * (2 - α) * x ^ (1 - α) * v x + P x * deriv v x :=
      ((hP_deriv x hmem.1).mul (hx hmem_icc).hasDerivAt).deriv
    have hrpow : x ^ (α / 2) * x ^ (1 - α) = x ^ (1 - α / 2) := by
      rw [← Real.rpow_add hmem.1]; congr 1; ring
    rw [Pi.add_apply, hd_mul]
    calc P x * (x ^ (α / 2) * deriv v x) + c * (2 - α) * x ^ (1 - α / 2) * v x
        = x ^ (α / 2) * P x * deriv v x +
            c * (2 - α) * (x ^ (α / 2) * x ^ (1 - α)) * v x := by rw [hrpow]; ring
      _ = x ^ (α / 2) * (c * (2 - α) * x ^ (1 - α) * v x + P x * deriv v x) := by ring
  have hw1 : P 1 * v 1 = 0 := by rw [hv.1.1.2.2.2, mul_zero]
  set gv := hv.1.2.choose
  obtain ⟨hgv_ac, hgv_eq, hdgv_lp⟩ := hv.1.2.choose_spec
  have hgv_cont : ContinuousOn gv (Icc 0 1) := by
    have h := hgv_ac.continuousOn; rwa [uIcc_of_le zero_le_one] at h
  let gw : ℝ → ℝ := fun x ↦ c * (2 - α) * x * v x + P x * gv x
  have hlin_ac : AbsolutelyContinuousOnInterval (fun x ↦ c * (2 - α) * x * v x) 0 1 :=
    (((contDiff_const.mul contDiff_id).contDiffOn (n := 1)).absolutelyContinuousOnInterval).mul
      hv.1.1.2.1
  have hgw_ac : AbsolutelyContinuousOnInterval gw 0 1 := hlin_ac.add (hP_ac.mul hgv_ac)
  have hgw_eq : ∀ x ∈ Ioo (0 : ℝ) 1, gw x = x ^ α * deriv (fun y ↦ P y * v y) x := by
    intro x hx
    obtain ⟨hdiff_v, hgv_x⟩ := hasDerivAt_of_memH2Alpha hv.1 hx
    have hd_mul : deriv (fun y ↦ P y * v y) x = c * (2 - α) * x ^ (1 - α) * v x + P x * deriv v x :=
      ((hP_deriv x hx.1).mul hdiff_v.hasDerivAt).deriv
    have hrpow : x ^ α * x ^ (1 - α) = x := by
      rw [← Real.rpow_add hx.1, add_sub_cancel, Real.rpow_one]
    have hgv_x' : gv x = x ^ α * deriv v x := hgv_eq x hx
    dsimp only [gw]
    rw [hd_mul, hgv_x']
    calc c * (2 - α) * x * v x + P x * (x ^ α * deriv v x)
        = c * (2 - α) * (x ^ α * x ^ (1 - α)) * v x + x ^ α * P x * deriv v x := by
          rw [hrpow]; ring
      _ = x ^ α * (c * (2 - α) * x ^ (1 - α) * v x + P x * deriv v x) := by ring
  have hdgw_lp : MemLp (deriv gw) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have hdgw_ae : ∀ᵐ x, x ∈ Ioo (0 : ℝ) 1 →
        deriv gw x = P x * deriv gv x +
          (c * (2 - α) * v x + c * (2 - α) * x ^ (1 - α) * gv x +
            c * (2 - α) * x ^ (1 - α) * gv x) := by
      filter_upwards [hv.1.1.2.1.ae_differentiableAt,
        hgv_ac.ae_differentiableAt] with x hx1 hx2 hmem
      have hmem_icc : x ∈ uIcc (0 : ℝ) 1 := by
        rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self hmem
      have hd_v := (hx1 hmem_icc).hasDerivAt
      have hd_gv := (hx2 hmem_icc).hasDerivAt
      have hd_lin : HasDerivAt (fun y ↦ c * (2 - α) * y * v y)
          (c * (2 - α) * v x + c * (2 - α) * x * deriv v x) x := by
        have h1 : HasDerivAt (fun y ↦ c * (2 - α) * y) (c * (2 - α)) x := by
          simpa using (hasDerivAt_id x).const_mul (c * (2 - α))
        exact (h1.mul hd_v).congr_deriv (by ring)
      have hd_mul := (hP_deriv x hmem.1).mul hd_gv
      have hgv_x : gv x = x ^ α * deriv v x := hgv_eq x hmem
      have hxv : x * deriv v x = x ^ (1 - α) * gv x := by
        rw [hgv_x, ← mul_assoc, ← Real.rpow_add hmem.1, sub_add_cancel, Real.rpow_one]
      change deriv ((fun y ↦ c * (2 - α) * y * v y) + P * gv) x =
        P x * deriv gv x +
          (c * (2 - α) * v x + c * (2 - α) * x ^ (1 - α) * gv x +
            c * (2 - α) * x ^ (1 - α) * gv x)
      rw [(hd_lin.add hd_mul).deriv]
      rw [mul_assoc (c * (2 - α)) x (deriv v x), hxv]
      ring
    have hterm_a : MemLp (fun x ↦ P x * deriv gv x) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
      memLp_continuousOn_mul_of_memLp hP_cont hdgv_lp
    have hterm_b : MemLp (fun x ↦ c * (2 - α) * v x + c * (2 - α) * x ^ (1 - α) * gv x +
        c * (2 - α) * x ^ (1 - α) * gv x) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
      refine memLp_of_continuousOn_Icc ?_
      have hx1α : ContinuousOn (fun x : ℝ ↦ x ^ (1 - α)) (Icc 0 1) :=
        (continuous_id.rpow_const fun _ ↦ Or.inr h1α.le).continuousOn
      exact ((continuousOn_const.mul hv_cont).add
        ((continuousOn_const.mul hx1α).mul hgv_cont)).add
        ((continuousOn_const.mul hx1α).mul hgv_cont)
    refine (hterm_a.add hterm_b).ae_eq ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hdgw_ae] with x hx hmem
    rw [Pi.add_apply, hx hmem]
  have hgw_cont : ContinuousOn gw (Icc 0 1) := by
    have h := hgw_ac.continuousOn; rwa [uIcc_of_le zero_le_one] at h
  have hP0 : P 0 = 0 := by dsimp only [P]; rw [Real.zero_rpow h2α.ne', mul_zero]
  have hgw0 : gw 0 = 0 := by dsimp only [gw]; rw [hP0]; ring
  have hflux := robinBoundaryFlux_eq_of_eqOn hgw_cont hgw_eq
  refine ⟨⟨⟨hw_lp, hw_ac, hxw_lp, hw1⟩, gw, hgw_ac, hgw_eq, hdgw_lp⟩, ?_⟩
  change β₀ * (P 0 * v 0) - β₁ * robinBoundaryFlux α (fun y ↦ P y * v y) = 0
  rw [hflux, hP0, hgw0]; ring

private lemma memDegenerateRobinDomain_add {α β₀ β₁ : ℝ} {v₁ v₂ : ℝ → ℝ}
    (hv₁ : MemDegenerateRobinDomain α β₀ β₁ v₁) (hv₂ : MemDegenerateRobinDomain α β₀ β₁ v₂) :
    MemDegenerateRobinDomain α β₀ β₁ (fun x ↦ v₁ x + v₂ x) := by
  have hw_lp : MemLp (fun x ↦ v₁ x + v₂ x) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hv₁.1.1.1.add hv₂.1.1.1
  have hw_ac : AbsolutelyContinuousOnInterval (fun x ↦ v₁ x + v₂ x) 0 1 :=
    hv₁.1.1.2.1.add hv₂.1.1.2.1
  have hxw_lp : MemLp (fun x ↦ x ^ (α / 2) * deriv (fun y ↦ v₁ y + v₂ y) x) 2
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine (hv₁.1.1.2.2.1.add hv₂.1.1.2.2.1).ae_eq ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hv₁.1.1.2.1.ae_differentiableAt,
      hv₂.1.1.2.1.ae_differentiableAt] with x hx1 hx2 hmem
    have hmem_icc : x ∈ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self hmem
    have hd := ((hx1 hmem_icc).hasDerivAt.add (hx2 hmem_icc).hasDerivAt).deriv
    change x ^ (α / 2) * deriv v₁ x + x ^ (α / 2) * deriv v₂ x =
      x ^ (α / 2) * deriv (v₁ + v₂) x
    rw [hd]; ring
  have hw1 : v₁ 1 + v₂ 1 = 0 := by rw [hv₁.1.1.2.2.2, hv₂.1.1.2.2.2, add_zero]
  set g₁ := hv₁.1.2.choose
  obtain ⟨hg₁_ac, hg₁_eq, hdg₁_lp⟩ := hv₁.1.2.choose_spec
  set g₂ := hv₂.1.2.choose
  obtain ⟨hg₂_ac, hg₂_eq, hdg₂_lp⟩ := hv₂.1.2.choose_spec
  let gw : ℝ → ℝ := fun x ↦ g₁ x + g₂ x
  have hgw_ac : AbsolutelyContinuousOnInterval gw 0 1 := hg₁_ac.add hg₂_ac
  have hgw_eq : ∀ x ∈ Ioo (0 : ℝ) 1, gw x = x ^ α * deriv (fun y ↦ v₁ y + v₂ y) x := by
    intro x hx
    obtain ⟨hd1, _⟩ := hasDerivAt_of_memH2Alpha hv₁.1 hx
    obtain ⟨hd2, _⟩ := hasDerivAt_of_memH2Alpha hv₂.1 hx
    have hsum_d : deriv (fun y ↦ v₁ y + v₂ y) x = deriv v₁ x + deriv v₂ x :=
      (hd1.hasDerivAt.add hd2.hasDerivAt).deriv
    change hv₁.1.2.choose x + hv₂.1.2.choose x = x ^ α * deriv (fun y ↦ v₁ y + v₂ y) x
    rw [hsum_d, mul_add, hg₁_eq x hx, hg₂_eq x hx]
  have hdgw_lp : MemLp (deriv gw) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine (hdg₁_lp.add hdg₂_lp).ae_eq ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hg₁_ac.ae_differentiableAt, hg₂_ac.ae_differentiableAt] with x hx1 hx2 hmem
    have hmem_icc : x ∈ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self hmem
    exact ((hx1 hmem_icc).hasDerivAt.add (hx2 hmem_icc).hasDerivAt).deriv.symm
  have hg₁_cont : ContinuousOn g₁ (Icc 0 1) := by
    have h := hg₁_ac.continuousOn; rwa [uIcc_of_le zero_le_one] at h
  have hg₂_cont : ContinuousOn g₂ (Icc 0 1) := by
    have h := hg₂_ac.continuousOn; rwa [uIcc_of_le zero_le_one] at h
  have hgw_cont : ContinuousOn gw (Icc 0 1) := hg₁_cont.add hg₂_cont
  have hflux := robinBoundaryFlux_eq_of_eqOn hgw_cont hgw_eq
  have hflux₁ := robinBoundaryFlux_eq_of_eqOn hg₁_cont hg₁_eq
  have hflux₂ := robinBoundaryFlux_eq_of_eqOn hg₂_cont hg₂_eq
  refine ⟨⟨⟨hw_lp, hw_ac, hxw_lp, hw1⟩, gw, hgw_ac, hgw_eq, hdgw_lp⟩, ?_⟩
  have hrob₁ := hv₁.2
  have hrob₂ := hv₂.2
  rw [hflux₁] at hrob₁
  rw [hflux₂] at hrob₂
  dsimp only
  rw [hflux]
  dsimp only [gw]
  linarith

/-! ### Boundary Decay at $x = 0$ and Conjugated PDE (`Step 1`, `\eqref{eqqq1}`) -/

/-- Boundary decay at $x = 0^+$ for the conjugated state $w(t, x) = e^{\phi(x, t)/2} u(t, x)$
(`Step 4`, line 484): $\lim_{x \to 0^+} x^{3-\alpha} w(t, x)^2 = 0$ and
$\lim_{x \to 0^+} x^{1-\alpha} w(t, x)^2 = 0$. -/
theorem carlemanConjState_tendsto_zero {α β₀ β₁ T s h t : ℝ}
    (hα : IsDegeneracyRate α)
    {u₀ : L2Unit} {u : ℝ → ℝ → ℝ} (hsol : IsClassicalDegenerateRobinSol α β₀ β₁ T u₀ u)
    (ht : t ∈ Ioc 0 T) :
    Tendsto (fun x ↦ x ^ (3 - α) * carlemanConjState α T s h u t x ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) ∧
    Tendsto (fun x ↦ x ^ (1 - α) * carlemanConjState α T s h u t x ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have h2α : 0 < 2 - α := by linarith [hα.2]
  obtain ⟨_, _, _, _, _, _, _, hlim, _⟩ := hsol
  obtain ⟨hlim3, hlim1⟩ := hlim t ht
  set E : ℝ → ℝ := fun x ↦ Real.exp (carlemanWeight α T s h x t / 2)
  have hE_cont := continuousOn_expHalfWeight T s h t hα
  have hE_tend : Tendsto (fun x ↦ E x ^ 2) (nhdsWithin 0 (Ioi 0)) (nhds (E 0 ^ 2)) := by
    have h1 := (hE_cont.continuousWithinAt ⟨le_rfl, zero_le_one⟩).pow 2
    have hsub : nhdsWithin (0 : ℝ) (Ioi 0) ≤ nhdsWithin 0 (Icc 0 1) :=
      nhdsWithin_le_iff.mpr
        (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self)
    exact h1.mono_left hsub
  refine ⟨?_, ?_⟩
  · have hmul := hE_tend.mul hlim3
    rw [mul_zero] at hmul
    refine hmul.congr fun x ↦ ?_
    dsimp only [E]; simp only [carlemanConjState_apply]; ring
  · have hmul := hE_tend.mul hlim1
    rw [mul_zero] at hmul
    refine hmul.congr fun x ↦ ?_
    dsimp only [E]; simp only [carlemanConjState_apply]; ring

/-- Time derivative of the half-weight $\phi(x, t)/2$. -/
theorem hasDerivAt_halfWeight_time {α T s h x t : ℝ} (hθ : carlemanTheta T h t ≠ 0) :
    HasDerivAt (fun r ↦ carlemanWeight α T s h x r / 2)
      ((1 / 2) * (s * carlemanPhiSpace α x / carlemanTheta T h t ^ 2)) t := by
  have hd_inv : HasDerivAt (fun r ↦ (carlemanTheta T h r)⁻¹)
      (-(-1) / carlemanTheta T h t ^ 2) t :=
    (hasDerivAt_carlemanTheta T h t).inv hθ
  have hd : HasDerivAt (fun r ↦ s * (carlemanPhiSpace α x * (carlemanTheta T h r)⁻¹) / 2)
      (s * (carlemanPhiSpace α x * (-(-1) / carlemanTheta T h t ^ 2)) / 2) t :=
    ((hd_inv.const_mul (carlemanPhiSpace α x)).const_mul s).div_const 2
  refine hd.congr_deriv ?_
  field_simp [hθ]

/-- Time derivative of the conjugated state $r \mapsto e^{\phi(x, r)/2} u(r, x)$
at $t \in (0, T)$. -/
theorem hasDerivAt_carlemanConjState_time {α β₀ β₁ T s h t x : ℝ}
    (hθ : carlemanTheta T h t ≠ 0)
    {u₀ : L2Unit} {u : ℝ → ℝ → ℝ} (hsol : IsClassicalDegenerateRobinSol α β₀ β₁ T u₀ u)
    (ht : t ∈ Ioo 0 T) (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun r ↦ carlemanConjState α T s h u r x)
      ((1 / 2) * (s * carlemanPhiSpace α x / carlemanTheta T h t ^ 2) *
          carlemanConjState α T s h u t x +
        Real.exp (carlemanWeight α T s h x t / 2) * deriv (fun r ↦ u r x) t) t := by
  obtain ⟨_, _, _, _, _, _, _, _, hreg, _⟩ := hsol
  have hd_u := ((hreg t ht).2.2.1 x hx).hasDerivAt
  have hd_E := (hasDerivAt_halfWeight_time (α := α) (s := s) (x := x) hθ).exp
  have hmul := hd_E.mul hd_u
  refine hmul.congr_deriv ?_
  simp only [carlemanConjState_apply]; ring

/-- Conjugated evolution equation (`Step 1`, equation `\eqref{eqqq1}`, line 289):
$\partial_t w(t, x) = \mathcal{S} w(t, x) + \mathcal{A} w(t, x)$ for all
$(t, x) \in (0, T) \times (0, 1)$. -/
theorem deriv_carlemanConjState_eq {α β₀ β₁ T s h t x : ℝ}
    (hα : IsDegeneracyRate α) (hθ : carlemanTheta T h t ≠ 0)
    {u₀ : L2Unit} {u : ℝ → ℝ → ℝ} (hsol : IsClassicalDegenerateRobinSol α β₀ β₁ T u₀ u)
    (ht : t ∈ Ioo 0 T) (hx : x ∈ Ioo (0 : ℝ) 1) :
    deriv (fun r ↦ carlemanConjState α T s h u r x) t =
      carlemanSymOp α T s h t (carlemanConjState α T s h u t) x +
        carlemanSkewOp α T s h t (carlemanConjState α T s h u t) x := by
  have h2α : 2 - α ≠ 0 := by linarith [hα.2]
  have hx_pos : 0 < x := hx.1
  have ⟨_, _, _, _, _, hpde, hdom, _, hreg, _⟩ := hsol
  have ht_ioc : t ∈ Ioc 0 T := ⟨ht.1, ht.2.le⟩
  have hd_t :=
    (hasDerivAt_carlemanConjState_time (s := s) hθ hsol ht (Ioo_subset_Icc_self hx)).deriv
  have hpde_tx : deriv (fun r ↦ u r x) t = degenerateRobinOp α (u t) x :=
    sub_eq_zero.mp (hpde t ht_ioc x hx)
  set E : ℝ → ℝ := fun y ↦ Real.exp (carlemanWeight α T s h y t / 2)
  set c : ℝ := -(s / (4 * (2 - α) * carlemanTheta T h t))
  set w : ℝ → ℝ := carlemanConjState α T s h u t
  have hc3 : ContDiffOn ℝ 3 (u t) (Ioo 0 1) := (hreg t ht).1
  have hu_diff : DifferentiableAt ℝ (u t) x :=
    (hc3.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hx)
  have hdc3 : ContDiffOn ℝ 1 (deriv (u t)) (Ioo 0 1) :=
    hc3.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hdu_diff : DifferentiableAt ℝ (deriv (u t)) x :=
    (hdc3.differentiableOn one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds hx)
  have hrpow_α : HasDerivAt (fun y : ℝ ↦ y ^ α) (α * x ^ (α - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne') (p := α)
  have hAu_eq : degenerateRobinOp α (u t) x =
      α * x ^ (α - 1) * deriv (u t) x + x ^ α * deriv (deriv (u t)) x := by
    have heq_on : EqOn (fun y ↦ y ^ α * deriv (u t) y)
        (fun y ↦ y ^ α * deriv (u t) y) (Ioo 0 1) := fun _ _ ↦ rfl
    rw [degenerateRobinOp_eq_deriv_of_eqOn heq_on hx]
    exact (hrpow_α.mul hdu_diff.hasDerivAt).deriv
  have hdw_on : EqOn (deriv w)
      (fun y ↦ E y * deriv (u t) y + c * y ^ (1 - α) * E y * u t y) (Ioo 0 1) := by
    intro y hy
    have hdu_y := ((hc3.differentiableOn (by norm_num)).differentiableAt
      (isOpen_Ioo.mem_nhds hy)).hasDerivAt
    have hdE_y := hasDerivAt_expHalfWeight_space (s := s) hα hy.1 hθ
    change deriv (fun z ↦ E z * u t z) y = _
    exact ((hdE_y.mul hdu_y).congr_deriv (by ring)).deriv
  have hflux_w_on : EqOn (fun y ↦ y ^ α * deriv w y)
      (fun y ↦ E y * (y ^ α * deriv (u t) y) + c * y * (E y * u t y)) (Ioo 0 1) := by
    intro y hy
    dsimp only
    rw [hdw_on hy]
    have hrpow : y ^ α * y ^ (1 - α) = y := by
      rw [← Real.rpow_add hy.1, add_sub_cancel, Real.rpow_one]
    calc y ^ α * (E y * deriv (u t) y + c * y ^ (1 - α) * E y * u t y)
        = E y * (y ^ α * deriv (u t) y) + c * (y ^ α * y ^ (1 - α)) * (E y * u t y) := by ring
      _ = E y * (y ^ α * deriv (u t) y) + c * y * (E y * u t y) := by rw [hrpow]
  have hdE_x := hasDerivAt_expHalfWeight_space (s := s) hα hx_pos hθ
  have hd_xflux_u : HasDerivAt (fun y ↦ y ^ α * deriv (u t) y)
      (α * x ^ (α - 1) * deriv (u t) x + x ^ α * deriv (deriv (u t)) x) x :=
    hrpow_α.mul hdu_diff.hasDerivAt
  have hd_lin_w : HasDerivAt (fun y ↦ c * y * (E y * u t y))
      (c * (E x * u t x) + c * x * (c * x ^ (1 - α) * E x * u t x + E x * deriv (u t) x)) x := by
    have h1 : HasDerivAt (fun y ↦ c * y) c x := by simpa using (hasDerivAt_id x).const_mul c
    have h2 : HasDerivAt (fun y ↦ E y * u t y)
        (c * x ^ (1 - α) * E x * u t x + E x * deriv (u t) x) x :=
      (hdE_x.mul hu_diff.hasDerivAt).congr_deriv (by ring)
    exact (h1.mul h2).congr_deriv (by ring)
  have hAw_eq : degenerateRobinOp α w x =
      (c * x ^ (1 - α) * E x * (x ^ α * deriv (u t) x) +
        E x * (α * x ^ (α - 1) * deriv (u t) x + x ^ α * deriv (deriv (u t)) x)) +
      (c * (E x * u t x) + c * x * (c * x ^ (1 - α) * E x * u t x + E x * deriv (u t) x)) := by
    rw [degenerateRobinOp_eq_deriv_of_eqOn hflux_w_on.symm hx]
    exact ((hdE_x.mul hd_xflux_u).add hd_lin_w).deriv
  have hφx_deriv : deriv (fun y ↦ carlemanWeight α T s h y t) x = 2 * c * x ^ (1 - α) := by
    have hd := (hasDerivAt_halfWeight_space (s := s) hα hx_pos hθ).const_mul 2
    have h2 : (fun y ↦ 2 * (carlemanWeight α T s h y t / 2)) =
        fun y ↦ carlemanWeight α T s h y t := by ext y; ring
    rw [h2] at hd
    refine hd.deriv.trans ?_
    dsimp only [c]; ring
  have hφx_flux_on : EqOn (fun y ↦ y ^ α * deriv (fun z ↦ carlemanWeight α T s h z t) y)
      (fun y ↦ 2 * c * y) (Ioi 0) := by
    intro y hy
    dsimp only
    have hd := (hasDerivAt_halfWeight_space (s := s) hα hy hθ).const_mul 2
    have h2 : (fun z ↦ 2 * (carlemanWeight α T s h z t / 2)) =
        fun z ↦ carlemanWeight α T s h z t := by ext z; ring
    rw [h2] at hd
    rw [hd.deriv]
    have hrpow : y ^ α * y ^ (1 - α) = y := by
      rw [← Real.rpow_add hy, add_sub_cancel, Real.rpow_one]
    calc y ^ α * (2 * (-(s / (4 * (2 - α) * carlemanTheta T h t)) * y ^ (1 - α)))
        = 2 * -(s / (4 * (2 - α) * carlemanTheta T h t)) * (y ^ α * y ^ (1 - α)) := by ring
      _ = 2 * c * y := by rw [hrpow]
  have hφx_flux_deriv : deriv (fun y ↦ y ^ α * deriv (fun z ↦ carlemanWeight α T s h z t) y) x =
      2 * c := by
    have hd : HasDerivAt (fun y ↦ 2 * c * y) (2 * c) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * c)
    exact (hd.congr_of_eventuallyEq (hφx_flux_on.eventuallyEq_of_mem (Ioi_mem_nhds hx_pos))).deriv
  have hpot_eq : carlemanPot α T s h x t =
      (1 / 2) * (s * carlemanPhiSpace α x / carlemanTheta T h t ^ 2) +
        c ^ 2 * x ^ α * (x ^ (1 - α)) ^ 2 := by
    simp only [carlemanPot_apply]; dsimp only [c]
    field_simp [h2α, hθ]
    ring
  have hrpow_x : x ^ α * x ^ (1 - α) = x := by
    rw [← Real.rpow_add hx_pos, add_sub_cancel, Real.rpow_one]
  have hrpow_x2 : c ^ 2 * x ^ α * (x ^ (1 - α)) ^ 2 = c ^ 2 * x ^ (1 - α) * x := by
    calc c ^ 2 * x ^ α * (x ^ (1 - α)) ^ 2 = c ^ 2 * (x ^ α * x ^ (1 - α)) * x ^ (1 - α) := by ring
      _ = c ^ 2 * x ^ (1 - α) * x := by rw [hrpow_x]; ring
  have hrpow_x3 : x ^ α * (2 * c * x ^ (1 - α)) = 2 * c * x := by
    calc x ^ α * (2 * c * x ^ (1 - α)) = 2 * c * (x ^ α * x ^ (1 - α)) := by ring
      _ = 2 * c * x := by rw [hrpow_x]
  have hrpow_x4 : c * x ^ (1 - α) * Real.exp (carlemanWeight α T s h x t / 2) *
      (x ^ α * deriv (u t) x) =
      c * x * Real.exp (carlemanWeight α T s h x t / 2) * deriv (u t) x := by
    calc c * x ^ (1 - α) * Real.exp (carlemanWeight α T s h x t / 2) * (x ^ α * deriv (u t) x)
        = c * (x ^ α * x ^ (1 - α)) * Real.exp (carlemanWeight α T s h x t / 2) *
            deriv (u t) x := by ring
      _ = c * x * Real.exp (carlemanWeight α T s h x t / 2) * deriv (u t) x := by rw [hrpow_x]
  simp only [carlemanSymOp_apply, carlemanSkewOp_apply]
  rw [hd_t, hpde_tx, hAu_eq, hAw_eq, hdw_on hx, hφx_deriv, hφx_flux_deriv, hpot_eq]
  dsimp only [w, E]
  simp only [carlemanConjState_apply]
  rw [hrpow_x2, hrpow_x3, hrpow_x4]
  ring

private lemma memDegenerateRobinDomain_of_eqOn {α β₀ β₁ : ℝ} {v₁ v₂ : ℝ → ℝ}
    (heq : EqOn v₁ v₂ (Icc 0 1)) (hv₁ : MemDegenerateRobinDomain α β₀ β₁ v₁) :
    MemDegenerateRobinDomain α β₀ β₁ v₂ := by
  have hw_lp : MemLp v₂ 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine hv₁.1.1.1.ae_eq ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun x hx ↦ heq (Ioo_subset_Icc_self hx)
  have hw_ac : AbsolutelyContinuousOnInterval v₂ 0 1 :=
    hv₁.1.1.2.1.congr (by rwa [uIcc_of_le zero_le_one])
  have hderiv_eq : ∀ x ∈ Ioo (0 : ℝ) 1, deriv v₁ x = deriv v₂ x := fun x hx ↦
    (Filter.EventuallyEq.deriv (heq.eventuallyEq_of_mem (Icc_mem_nhds hx.1 hx.2))).eq_of_nhds
  have hxw_lp : MemLp (fun x ↦ x ^ (α / 2) * deriv v₂ x) 2
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine hv₁.1.1.2.2.1.ae_eq ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun x hx ↦ by rw [hderiv_eq x hx]
  have hw1 : v₂ 1 = 0 := by rw [← heq ⟨zero_le_one, le_rfl⟩, hv₁.1.1.2.2.2]
  set g := hv₁.1.2.choose
  obtain ⟨hg_ac, hg_eq, hdg_lp⟩ := hv₁.1.2.choose_spec
  have hg_eq₂ : ∀ x ∈ Ioo (0 : ℝ) 1, g x = x ^ α * deriv v₂ x := fun x hx ↦ by
    rw [← hderiv_eq x hx, ← hg_eq x hx]
  have hg_cont : ContinuousOn g (Icc 0 1) := by
    have h := hg_ac.continuousOn; rwa [uIcc_of_le zero_le_one] at h
  have hflux₂ := robinBoundaryFlux_eq_of_eqOn hg_cont hg_eq₂
  have hflux₁ := robinBoundaryFlux_eq_of_eqOn hg_cont hg_eq
  refine ⟨⟨⟨hw_lp, hw_ac, hxw_lp, hw1⟩, g, hg_ac, hg_eq₂, hdg_lp⟩, ?_⟩
  rw [hflux₂, ← heq ⟨le_rfl, zero_le_one⟩, ← hflux₁, hv₁.2]

/-- Time derivative $x \mapsto \partial_t w(t, x)$ belongs to $D(\mathcal{A})$ for every
$t \in (0, T)$ (`Step 2`, line 324). -/
theorem memDegenerateRobinDomain_deriv_carlemanConjState {α β₀ β₁ T s h t : ℝ}
    (hα : IsDegeneracyRate α) (hθ : carlemanTheta T h t ≠ 0)
    {u₀ : L2Unit} {u : ℝ → ℝ → ℝ} (hsol : IsClassicalDegenerateRobinSol α β₀ β₁ T u₀ u)
    (ht : t ∈ Ioo 0 T) :
    MemDegenerateRobinDomain α β₀ β₁
      (fun x ↦ deriv (fun r ↦ carlemanConjState α T s h u r x) t) := by
  have ⟨_, _, _, _, _, _, hdom, _, hreg, _⟩ := hsol
  have hw_dom : MemDegenerateRobinDomain α β₀ β₁ (carlemanConjState α T s h u t) :=
    memDegenerateRobinDomain_carlemanConjState hα hθ (hdom t ⟨ht.1, ht.2.le⟩)
  have hut_dom : MemDegenerateRobinDomain α β₀ β₁ (fun x ↦ deriv (fun r ↦ u r x) t) :=
    (hreg t ht).2.2.2.2
  have hEut_dom := memDegenerateRobinDomain_expHalfWeight_mul (s := s) hα hθ hut_dom
  set c_t : ℝ := (1 / 2) * (s * (-(1 / (2 * (2 - α) ^ 2))) / carlemanTheta T h t ^ 2)
  have hxw_dom := memDegenerateRobinDomain_rpow_two_sub_alpha_mul (c := c_t) hα hw_dom
  have hsum_dom := memDegenerateRobinDomain_add hxw_dom hEut_dom
  refine memDegenerateRobinDomain_of_eqOn ?_ hsum_dom
  intro x hx
  dsimp only
  rw [(hasDerivAt_carlemanConjState_time (s := s) hθ hsol ht hx).deriv]
  dsimp only [c_t]; simp only [carlemanPhiSpace_apply]
  ring

/-! ### Conjugated Energy Derivative and Cauchy–Schwarz (`Step 2`, `\eqref{eqqq3}`) -/

private lemma carlemanConjEnergy_eq_exp_mul (α T s h : ℝ) (u : ℝ → ℝ → ℝ) (r : ℝ) :
    carlemanConjEnergy α T s h u r =
      ∫ x in (0 : ℝ)..1,
        Real.exp (s * (-(1 / (2 * (2 - α) ^ 2)) * x ^ (2 - α) / (T - r + h))) * u r x ^ 2 := by
  dsimp only [carlemanConjEnergy]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  simp only [carlemanConjState_apply, carlemanWeight_apply, carlemanPhiSpace_apply,
    carlemanTheta_apply]
  rw [mul_pow, ← Real.exp_nat_mul]
  congr 2; push_cast; ring

/-- Continuous dependence of $E_w(t)$ on $[0, T]$ (`Step 5`). -/
theorem continuousOn_carlemanConjEnergy {α β₀ β₁ T s h : ℝ}
    (hs : s ∈ Ioo 0 1) (hh : h ∈ Ioc 0 1)
    {u₀ : L2Unit} {u : ℝ → ℝ → ℝ} (hsol : IsClassicalDegenerateRobinSol α β₀ β₁ T u₀ u) :
    ContinuousOn (carlemanConjEnergy α T s h u) (Icc 0 T) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hint_reg⟩ := hsol
  have hcont := (hint_reg s hs h hh).1
  refine hcont.congr fun r _ ↦ carlemanConjEnergy_eq_exp_mul α T s h u r

/-- Continuous dependence of $D_w(t)$ on $[0, T]$ (`Step 5`). -/
theorem continuousOn_carlemanConjDirichlet {α β₀ β₁ T s h : ℝ}
    (hs : s ∈ Ioo 0 1) (hh : h ∈ Ioc 0 1)
    {u₀ : L2Unit} {u : ℝ → ℝ → ℝ} (hsol : IsClassicalDegenerateRobinSol α β₀ β₁ T u₀ u) :
    ContinuousOn (carlemanConjDirichlet α T s h u) (Icc 0 T) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hint_reg⟩ := hsol
  refine (hint_reg s hs h hh).2.1.congr fun r _ ↦ rfl

/-- $L^2(0, 1)$ membership of $w(t, \cdot) = e^{\phi(\cdot, t)/2} u(t, \cdot)$. -/
theorem memLp_carlemanConjState {α T s h t : ℝ}
    (hα : IsDegeneracyRate α)
    {u : ℝ → ℝ → ℝ} (hu : MemLp (u t) 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    MemLp (carlemanConjState α T s h u t) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  memLp_continuousOn_mul_of_memLp (continuousOn_expHalfWeight T s h t hα) hu

/-- $L^2(0, 1)$ membership of $\mathcal{S} w(t, \cdot)$. -/
theorem memLp_carlemanSymOp_conjState {α β₀ β₁ T s h t : ℝ}
    (hα : IsDegeneracyRate α) (hθ : carlemanTheta T h t ≠ 0)
    {u : ℝ → ℝ → ℝ} (hdom_u : MemDegenerateRobinDomain α β₀ β₁ (u t)) :
    MemLp (fun x ↦ carlemanSymOp α T s h t (carlemanConjState α T s h u t) x) 2
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have h2α : 0 < 2 - α := by linarith [hα.2]
  have h1α : 0 < 1 - α := by linarith [hα.2]
  obtain ⟨gu, hgu_ac, hgu_eq, hdgu_lp⟩ := hdom_u.1.2
  set E : ℝ → ℝ := fun x ↦ Real.exp (carlemanWeight α T s h x t / 2)
  set c : ℝ := -(s / (4 * (2 - α) * carlemanTheta T h t))
  have hE_cont : ContinuousOn E (Icc 0 1) := continuousOn_expHalfWeight T s h t hα
  have hu_cont : ContinuousOn (u t) (Icc 0 1) := by
    have h := hdom_u.1.1.2.1.continuousOn; rwa [uIcc_of_le zero_le_one] at h
  have hgu_cont : ContinuousOn gu (Icc 0 1) := by
    have h := hgu_ac.continuousOn; rwa [uIcc_of_le zero_le_one] at h
  have hw_lp := memLp_carlemanConjState (T := T) (s := s) (h := h) hα hdom_u.1.1.1
  have hAw_lp : MemLp (degenerateRobinOp α (carlemanConjState α T s h u t)) 2
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have hterm1 := memLp_continuousOn_mul_of_memLp hE_cont hdgu_lp
    have hterm2 := memLp_of_continuousOn_Icc (f := fun x ↦
      c * x ^ (1 - α) * E x * (gu x + c * x * u t x) +
        E x * (c * u t x + c * x ^ (1 - α) * gu x)) (by
      have hx1α : ContinuousOn (fun x : ℝ ↦ x ^ (1 - α)) (Icc 0 1) :=
        (continuous_id.rpow_const fun _ ↦ Or.inr h1α.le).continuousOn
      have hcxu : ContinuousOn (fun x ↦ c * x * u t x) (Icc 0 1) :=
        (continuousOn_const.mul continuousOn_id).mul hu_cont
      refine (((continuousOn_const.mul hx1α).mul hE_cont).mul (hgu_cont.add hcxu)).add ?_
      exact hE_cont.mul ((continuousOn_const.mul hu_cont).add
        ((continuousOn_const.mul hx1α).mul hgu_cont)))
    refine (hterm1.add hterm2).ae_eq ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hgu_ac.ae_differentiableAt,
      hdom_u.1.1.2.1.ae_differentiableAt] with x hx1 hx2 hmem
    have hmem_icc : x ∈ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self hmem
    let gw : ℝ → ℝ := fun y ↦ E y * (gu y + c * y * u t y)
    have hgw_eq : ∀ y ∈ Ioo (0 : ℝ) 1, gw y = y ^ α * deriv (carlemanConjState α T s h u t) y := by
      intro y hy
      obtain ⟨hd_u, _⟩ := hasDerivAt_of_memH2Alpha hdom_u.1 hy
      have hd_E := hasDerivAt_expHalfWeight_space (s := s) hα hy.1 hθ
      have hdw : deriv (carlemanConjState α T s h u t) y =
          E y * deriv (u t) y + c * y ^ (1 - α) * E y * u t y :=
        ((hd_E.mul hd_u.hasDerivAt).congr_deriv (by ring)).deriv
      have hrpow : y ^ α * y ^ (1 - α) = y := by
        rw [← Real.rpow_add hy.1, add_sub_cancel, Real.rpow_one]
      dsimp only [gw]
      rw [hdw, hgu_eq y hy]
      calc E y * (y ^ α * deriv (u t) y + c * y * u t y)
          = y ^ α * E y * deriv (u t) y + c * (y ^ α * y ^ (1 - α)) * (E y * u t y) := by
            rw [hrpow]; ring
        _ = y ^ α * (E y * deriv (u t) y + c * y ^ (1 - α) * E y * u t y) := by ring
    rw [Pi.add_apply, degenerateRobinOp_eq_deriv_of_eqOn hgw_eq hmem]
    have hd_E := hasDerivAt_expHalfWeight_space (s := s) hα hmem.1 hθ
    have hd_gu := (hx1 hmem_icc).hasDerivAt
    have hd_u := (hx2 hmem_icc).hasDerivAt
    have hd_lin : HasDerivAt (fun y ↦ c * y * u t y) (c * u t x + c * x * deriv (u t) x) x := by
      have h1 : HasDerivAt (fun y ↦ c * y) c x := by
        simpa using (hasDerivAt_id x).const_mul c
      exact (h1.mul hd_u).congr_deriv (by ring)
    have hd_gw := (hd_E.mul (hd_gu.add hd_lin)).deriv
    have hxu : x * deriv (u t) x = x ^ (1 - α) * gu x := by
      rw [hgu_eq x hmem, ← mul_assoc, ← Real.rpow_add hmem.1, sub_add_cancel, Real.rpow_one]
    change E x * deriv gu x + _ =
      deriv ((fun y ↦ Real.exp (carlemanWeight α T s h y t / 2)) *
        (gu + fun y ↦ c * y * u t y)) x
    rw [hd_gw]; simp only [Pi.add_apply]; rw [mul_assoc c x (deriv (u t) x), hxu]
    dsimp only [E, c]; ring
  have hpot_lp : MemLp (fun x ↦ carlemanPot α T s h x t * carlemanConjState α T s h u t x) 2
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have hpot_cont : ContinuousOn (fun x ↦ carlemanPot α T s h x t) (Icc 0 1) := by
      have heq : EqOn (fun x ↦ carlemanPot α T s h x t)
          (fun x ↦ -(s * (4 - s) / (16 * (2 - α) ^ 2 * carlemanTheta T h t ^ 2)) *
            x ^ (2 - α)) (Icc 0 1) := by
        intro x hx
        rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
        · simp only [carlemanPot_apply, carlemanPhiSpace_apply]
          rw [Real.zero_rpow h2α.ne', Real.zero_rpow h1α.ne']; ring
        · exact carlemanPot_eq hα hx_pos hθ
      exact ContinuousOn.congr
        (continuousOn_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr h2α.le).continuousOn)
        heq
    exact memLp_continuousOn_mul_of_memLp hpot_cont hw_lp
  exact hAw_lp.add hpot_lp

/-- $L^2(0, 1)$ membership of $\mathcal{A} w(t, \cdot)$. -/
theorem memLp_carlemanSkewOp_conjState {α β₀ β₁ T s h t : ℝ}
    (hα : IsDegeneracyRate α) (hθ : carlemanTheta T h t ≠ 0)
    {u : ℝ → ℝ → ℝ} (hdom_u : MemDegenerateRobinDomain α β₀ β₁ (u t)) :
    MemLp (fun x ↦ carlemanSkewOp α T s h t (carlemanConjState α T s h u t) x) 2
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have h1α : 0 < 1 - α := by linarith [hα.2]
  obtain ⟨gu, hgu_ac, hgu_eq, _⟩ := hdom_u.1.2
  have hgu_cont : ContinuousOn gu (Icc 0 1) := by
    have h := hgu_ac.continuousOn; rwa [uIcc_of_le zero_le_one] at h
  have hu_cont : ContinuousOn (u t) (Icc 0 1) := by
    have h := hdom_u.1.1.2.1.continuousOn; rwa [uIcc_of_le zero_le_one] at h
  have hE_cont := continuousOn_expHalfWeight T s h t hα
  set c₁ : ℝ := -(s / (2 * (2 - α) * carlemanTheta T h t))
  set c : ℝ := -(s / (4 * (2 - α) * carlemanTheta T h t))
  have hcont_rhs : ContinuousOn (fun x ↦
      -c₁ * x ^ (1 - α) * Real.exp (carlemanWeight α T s h x t / 2) *
          (gu x + c * x * u t x) -
        (1 / 2) * c₁ * (Real.exp (carlemanWeight α T s h x t / 2) * u t x)) (Icc 0 1) := by
    have hx1α : ContinuousOn (fun x : ℝ ↦ x ^ (1 - α)) (Icc 0 1) :=
      (continuous_id.rpow_const fun _ ↦ Or.inr h1α.le).continuousOn
    have hcxu : ContinuousOn (fun x ↦ c * x * u t x) (Icc 0 1) :=
      (continuousOn_const.mul continuousOn_id).mul hu_cont
    have hw_c : ContinuousOn (fun x ↦ Real.exp (carlemanWeight α T s h x t / 2) * u t x)
        (Icc 0 1) := hE_cont.mul hu_cont
    exact (((continuousOn_const.mul hx1α).mul hE_cont).mul (hgu_cont.add hcxu)).sub
      (continuousOn_const.mul hw_c)
  refine (memLp_of_continuousOn_Icc hcont_rhs).ae_eq ?_
  rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
  refine Eventually.of_forall fun x hx ↦ ?_
  have hd_φx : deriv (fun y ↦ carlemanWeight α T s h y t) x = 2 * c * x ^ (1 - α) := by
    have hd := (hasDerivAt_halfWeight_space (s := s) hα hx.1 hθ).const_mul 2
    have h2 : (fun y ↦ 2 * (carlemanWeight α T s h y t / 2)) =
        fun y ↦ carlemanWeight α T s h y t := by ext y; ring
    rw [h2] at hd
    refine hd.deriv.trans ?_
    dsimp only [c]; ring
  have hφx_flux_on : EqOn (fun y ↦ y ^ α * deriv (fun z ↦ carlemanWeight α T s h z t) y)
      (fun y ↦ 2 * c * y) (Ioi 0) := by
    intro y hy
    dsimp only
    have hd := (hasDerivAt_halfWeight_space (s := s) hα hy hθ).const_mul 2
    have h2 : (fun z ↦ 2 * (carlemanWeight α T s h z t / 2)) =
        fun z ↦ carlemanWeight α T s h z t := by ext z; ring
    rw [h2] at hd
    rw [hd.deriv]
    have hrpow : y ^ α * y ^ (1 - α) = y := by
      rw [← Real.rpow_add hy, add_sub_cancel, Real.rpow_one]
    calc y ^ α * (2 * (-(s / (4 * (2 - α) * carlemanTheta T h t)) * y ^ (1 - α)))
        = 2 * -(s / (4 * (2 - α) * carlemanTheta T h t)) * (y ^ α * y ^ (1 - α)) := by ring
      _ = 2 * c * y := by rw [hrpow]
  have hd_φx_flux : deriv (fun y ↦ y ^ α * deriv (fun z ↦ carlemanWeight α T s h z t) y) x =
      2 * c := by
    have hd : HasDerivAt (fun y ↦ 2 * c * y) (2 * c) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * c)
    exact (hd.congr_of_eventuallyEq (hφx_flux_on.eventuallyEq_of_mem (Ioi_mem_nhds hx.1))).deriv
  obtain ⟨hd_u, _⟩ := hasDerivAt_of_memH2Alpha hdom_u.1 hx
  have hd_E := hasDerivAt_expHalfWeight_space (s := s) hα hx.1 hθ
  have hdw : deriv (carlemanConjState α T s h u t) x =
      Real.exp (carlemanWeight α T s h x t / 2) * deriv (u t) x +
        c * x ^ (1 - α) * Real.exp (carlemanWeight α T s h x t / 2) * u t x :=
    ((hd_E.mul hd_u.hasDerivAt).congr_deriv (by ring)).deriv
  have hrpow1 : x ^ α * x ^ (1 - α) = x := by
    rw [← Real.rpow_add hx.1, add_sub_cancel, Real.rpow_one]
  have hrpow2 : x * x ^ (1 - α) = x ^ (2 - α) := by
    calc x * x ^ (1 - α) = x ^ (1 : ℝ) * x ^ (1 - α) := by rw [Real.rpow_one]
      _ = x ^ (1 + (1 - α)) := (Real.rpow_add hx.1 1 (1 - α)).symm
      _ = x ^ (2 - α) := by ring_nf
  have hrpow3 : x ^ α * (x ^ (1 - α)) ^ 2 = x ^ (2 - α) := by
    calc x ^ α * (x ^ (1 - α)) ^ 2 = (x ^ α * x ^ (1 - α)) * x ^ (1 - α) := by ring
      _ = x * x ^ (1 - α) := by rw [hrpow1]
      _ = x ^ (2 - α) := hrpow2
  have h2α_ne : 2 - α ≠ 0 := by linarith [hα.2]
  simp only [carlemanSkewOp_apply]
  rw [hd_φx, hd_φx_flux, hdw]
  have hc1_eq : c₁ = 2 * c := by dsimp only [c₁, c]; field_simp [h2α_ne, hθ]; ring
  rw [hc1_eq]
  calc -(2 * c) * x ^ (1 - α) * Real.exp (carlemanWeight α T s h x t / 2) *
          (gu x + c * x * u t x) -
        1 / 2 * (2 * c) * (Real.exp (carlemanWeight α T s h x t / 2) * u t x)
      = -(2 * c) * x ^ (1 - α) * Real.exp (carlemanWeight α T s h x t / 2) *
          (x ^ α * deriv (u t) x + c * x * u t x) -
        1 / 2 * (2 * c) *
          (Real.exp (carlemanWeight α T s h x t / 2) * u t x) := by rw [← hgu_eq x hx]
    _ = -(2 * c * (x ^ α * x ^ (1 - α)) * Real.exp (carlemanWeight α T s h x t / 2) *
            deriv (u t) x +
          2 * c ^ 2 * (x * x ^ (1 - α)) * Real.exp (carlemanWeight α T s h x t / 2) * u t x +
          1 / 2 * (2 * c) * (Real.exp (carlemanWeight α T s h x t / 2) * u t x)) := by ring
    _ = -(2 * c * x * Real.exp (carlemanWeight α T s h x t / 2) * deriv (u t) x +
          2 * c ^ 2 * x ^ (2 - α) * Real.exp (carlemanWeight α T s h x t / 2) * u t x +
          1 / 2 * (2 * c) * (Real.exp (carlemanWeight α T s h x t / 2) * u t x)) := by
        rw [hrpow1, hrpow2]
    _ = -(x ^ α * (2 * c * x ^ (1 - α)) *
            (Real.exp (carlemanWeight α T s h x t / 2) * deriv (u t) x +
              c * x ^ (1 - α) * Real.exp (carlemanWeight α T s h x t / 2) * u t x)) -
          1 / 2 * (2 * c) * (Real.exp (carlemanWeight α T s h x t / 2) * u t x) := by
        calc -(2 * c * x * Real.exp (carlemanWeight α T s h x t / 2) * deriv (u t) x +
              2 * c ^ 2 * x ^ (2 - α) * Real.exp (carlemanWeight α T s h x t / 2) * u t x +
              1 / 2 * (2 * c) * (Real.exp (carlemanWeight α T s h x t / 2) * u t x))
            = -(2 * c * (x ^ α * x ^ (1 - α)) * Real.exp (carlemanWeight α T s h x t / 2) *
                  deriv (u t) x +
                2 * c ^ 2 * (x ^ α * (x ^ (1 - α)) ^ 2) *
                  Real.exp (carlemanWeight α T s h x t / 2) * u t x +
                1 / 2 * (2 * c) * (Real.exp (carlemanWeight α T s h x t / 2) * u t x)) := by
              rw [hrpow1, hrpow3]
          _ = -(x ^ α * (2 * c * x ^ (1 - α)) *
                  (Real.exp (carlemanWeight α T s h x t / 2) * deriv (u t) x +
                    c * x ^ (1 - α) * Real.exp (carlemanWeight α T s h x t / 2) * u t x)) -
                1 / 2 * (2 * c) * (Real.exp (carlemanWeight α T s h x t / 2) * u t x) := by ring

/-- Energy derivative identity (`Step 2`, equation `\eqref{eqqq3}`, line 295):
$E_w'(t) = -2 D_w(t)$ for all $t \in (0, T)$. -/
theorem hasDerivAt_carlemanConjEnergy {α β₀ β₁ T s h t : ℝ}
    (hα : IsDegeneracyRate α) (hs : s ∈ Ioo 0 1) (hh : h ∈ Ioc 0 1)
    {u₀ : L2Unit} {u : ℝ → ℝ → ℝ} (hsol : IsClassicalDegenerateRobinSol α β₀ β₁ T u₀ u)
    (ht : t ∈ Ioo 0 T) :
    HasDerivAt (carlemanConjEnergy α T s h u) (-2 * carlemanConjDirichlet α T s h u t) t := by
  have hθ : carlemanTheta T h t ≠ 0 := (carlemanTheta_pos hh.1 ht.2.le).ne'
  have ⟨_, _, _, _, _, _, hdom, _, _, hint_reg⟩ := hsol
  have hd_raw := ((hint_reg s hs h hh).2.2 t ht).1
  have hfun_eq : (fun r ↦ ∫ x in (0 : ℝ)..1,
      Real.exp (s * (-(1 / (2 * (2 - α) ^ 2)) * x ^ (2 - α) / (T - r + h))) * u r x ^ 2) =
      carlemanConjEnergy α T s h u := by
    ext r; exact (carlemanConjEnergy_eq_exp_mul α T s h u r).symm
  rw [hfun_eq] at hd_raw
  refine hd_raw.congr_deriv ?_
  have hdom_u := hdom t ⟨ht.1, ht.2.le⟩
  have hw_ac : AbsolutelyContinuousOnInterval (carlemanConjState α T s h u t) 0 1 :=
    (absCont_expHalfWeight hα hθ).mul hdom_u.1.1.2.1
  have hw1 : carlemanConjState α T s h u t 1 = 0 := by
    simp only [carlemanConjState_apply]
    rw [hdom_u.1.1.2.2.2, mul_zero]
  have hskew := integral_carlemanSkewOp_mul_self (T := T) (s := s) (h := h) hα hθ hw_ac hw1
  have hw_lp := memLp_carlemanConjState (T := T) (s := s) (h := h) hα hdom_u.1.1.1
  have hSw_lp := memLp_carlemanSymOp_conjState (s := s) hα hθ hdom_u
  have hAw_lp := memLp_carlemanSkewOp_conjState (s := s) hα hθ hdom_u
  have hint_sym : IntervalIntegrable (fun x ↦
      2 * carlemanSymOp α T s h t (carlemanConjState α T s h u t) x *
        carlemanConjState α T s h u t x) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    refine IntegrableOn.congr_fun ((hSw_lp.integrable_mul hw_lp).const_mul 2)
      (fun x _ ↦ by dsimp only [Pi.mul_apply]; ring) measurableSet_Ioo
  have hint_skew : IntervalIntegrable (fun x ↦
      2 * carlemanSkewOp α T s h t (carlemanConjState α T s h u t) x *
        carlemanConjState α T s h u t x) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    refine IntegrableOn.congr_fun ((hAw_lp.integrable_mul hw_lp).const_mul 2)
      (fun x _ ↦ by dsimp only [Pi.mul_apply]; ring) measurableSet_Ioo
  have hint_congr : (∫ x in (0 : ℝ)..1, deriv (fun r ↦
      Real.exp (s * (-(1 / (2 * (2 - α) ^ 2)) * x ^ (2 - α) / (T - r + h))) * u r x ^ 2) t) =
      ∫ x in (0 : ℝ)..1,
        (2 * carlemanSymOp α T s h t (carlemanConjState α T s h u t) x *
            carlemanConjState α T s h u t x +
          2 * carlemanSkewOp α T s h t (carlemanConjState α T s h u t) x *
            carlemanConjState α T s h u t x) := by
    refine intervalIntegral.integral_congr_uIoo ?_
    rw [uIoo_of_le zero_le_one]
    intro x hx
    dsimp only
    have hfun_x : (fun r ↦
        Real.exp (s * (-(1 / (2 * (2 - α) ^ 2)) * x ^ (2 - α) / (T - r + h))) * u r x ^ 2) =
        fun r ↦ carlemanConjState α T s h u r x ^ 2 := by
      ext r
      simp only [carlemanConjState_apply, carlemanWeight_apply, carlemanPhiSpace_apply,
        carlemanTheta_apply]
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2; push_cast; ring
    rw [hfun_x]
    have hd_w := hasDerivAt_carlemanConjState_time (s := s) hθ hsol ht (Ioo_subset_Icc_self hx)
    have hsq_fn : (fun r ↦ carlemanConjState α T s h u r x ^ 2) =
        (fun r ↦ carlemanConjState α T s h u r x) *
          (fun r ↦ carlemanConjState α T s h u r x) := by
      ext r; dsimp only [Pi.mul_apply]; ring
    have hd_sq : deriv (fun r ↦ carlemanConjState α T s h u r x ^ 2) t =
        2 * deriv (fun r ↦ carlemanConjState α T s h u r x) t *
          carlemanConjState α T s h u t x := by
      rw [hsq_fn, (hd_w.mul hd_w).deriv, hd_w.deriv]
      ring
    rw [hd_sq, deriv_carlemanConjState_eq hα hθ hsol ht hx]
    ring
  rw [hint_congr, intervalIntegral.integral_add hint_sym hint_skew]
  have hskew2 : (∫ x in (0 : ℝ)..1,
      2 * carlemanSkewOp α T s h t (carlemanConjState α T s h u t) x *
        carlemanConjState α T s h u t x) = 0 := by
    have h1 : (fun x ↦
        2 * carlemanSkewOp α T s h t (carlemanConjState α T s h u t) x *
          carlemanConjState α T s h u t x) =
        fun x ↦ 2 * (carlemanSkewOp α T s h t (carlemanConjState α T s h u t) x *
          carlemanConjState α T s h u t x) := by ext x; ring
    rw [h1, intervalIntegral.integral_const_mul, hskew, mul_zero]
  have hsym2 : (∫ x in (0 : ℝ)..1,
      2 * carlemanSymOp α T s h t (carlemanConjState α T s h u t) x *
        carlemanConjState α T s h u t x) = -2 * carlemanConjDirichlet α T s h u t := by
    dsimp only [carlemanConjDirichlet]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ by ring
  linarith

/-- Cauchy–Schwarz bound (`Step 2`, equation `\eqref{eqqq9}`, line 338):
$D_w(t)^2 \le S_w^2(t) E_w(t)$ for all $t \in (0, T)$. -/
theorem carlemanConjDirichlet_sq_le {α β₀ β₁ T s h t : ℝ}
    (hα : IsDegeneracyRate α) (hθ : carlemanTheta T h t ≠ 0)
    {u₀ : L2Unit} {u : ℝ → ℝ → ℝ} (hsol : IsClassicalDegenerateRobinSol α β₀ β₁ T u₀ u)
    (ht : t ∈ Ioo 0 T) :
    carlemanConjDirichlet α T s h u t ^ 2 ≤
      carlemanSymOpNormSq α T s h u t * carlemanConjEnergy α T s h u t := by
  obtain ⟨_, _, _, _, _, _, hdom, _⟩ := hsol
  have hdom_u := hdom t ⟨ht.1, ht.2.le⟩
  have hw_lp := memLp_carlemanConjState (T := T) (s := s) (h := h) hα hdom_u.1.1.1
  have hSw_lp := memLp_carlemanSymOp_conjState (s := s) hα hθ hdom_u
  set f : ℝ → ℝ := fun x ↦ -carlemanSymOp α T s h t (carlemanConjState α T s h u t) x
  set g : ℝ → ℝ := carlemanConjState α T s h u t
  have hf_lp : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)) := hSw_lp.neg
  have hff : IntervalIntegrable (fun x ↦ f x ^ 2) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact IntegrableOn.congr_fun (hf_lp.integrable_mul hf_lp)
      (fun x _ ↦ by dsimp only [Pi.mul_apply]; ring) measurableSet_Ioo
  have hfg : IntervalIntegrable (fun x ↦ f x * g x) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact hf_lp.integrable_mul hw_lp
  have hgg : IntervalIntegrable (fun x ↦ g x ^ 2) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact IntegrableOn.congr_fun (hw_lp.integrable_mul hw_lp)
      (fun x _ ↦ by dsimp only [Pi.mul_apply]; ring) measurableSet_Ioo
  have hquad : ∀ lam : ℝ, 0 ≤
      lam ^ 2 * (∫ x in (0 : ℝ)..1, f x ^ 2) +
        2 * lam * (∫ x in (0 : ℝ)..1, f x * g x) +
        (∫ x in (0 : ℝ)..1, g x ^ 2) := by
    intro lam
    have hnonneg : 0 ≤ ∫ x in (0 : ℝ)..1, (lam * f x + g x) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ sq_nonneg _
    have hexp : (∫ x in (0 : ℝ)..1, (lam * f x + g x) ^ 2) =
        lam ^ 2 * (∫ x in (0 : ℝ)..1, f x ^ 2) +
          2 * lam * (∫ x in (0 : ℝ)..1, f x * g x) +
          (∫ x in (0 : ℝ)..1, g x ^ 2) := by
      have h1 : (fun x ↦ (lam * f x + g x) ^ 2) =
          fun x ↦ (lam ^ 2 * f x ^ 2 + 2 * lam * (f x * g x)) + g x ^ 2 := by ext x; ring
      rw [h1,
        intervalIntegral.integral_add
          ((hff.const_mul (lam ^ 2)).add (hfg.const_mul (2 * lam))) hgg,
        intervalIntegral.integral_add (hff.const_mul (lam ^ 2)) (hfg.const_mul (2 * lam)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    linarith
  set A := ∫ x in (0 : ℝ)..1, f x ^ 2
  set B := ∫ x in (0 : ℝ)..1, f x * g x
  set C := ∫ x in (0 : ℝ)..1, g x ^ 2
  have hA_eq : A = carlemanSymOpNormSq α T s h u t := by
    dsimp only [A, f, carlemanSymOpNormSq]
    refine intervalIntegral.integral_congr fun x _ ↦ by ring
  have hB_eq : B = carlemanConjDirichlet α T s h u t := rfl
  have hC_eq : C = carlemanConjEnergy α T s h u t := rfl
  rw [← hA_eq, ← hB_eq, ← hC_eq]
  have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · by_contra! hlt
    rw [← hA0, zero_mul] at hlt
    have hB_ne : B ≠ 0 := by
      intro h0; rw [h0, sq, mul_zero] at hlt; exact lt_irrefl (0 : ℝ) hlt
    have h1 := hquad (-(C + 1) / (2 * B))
    rw [← hA0, mul_zero, zero_add] at h1
    have hcalc : 2 * (-(C + 1) / (2 * B)) * B + C = -1 := by
      field_simp [hB_ne]; ring
    linarith
  · have hq := hquad (-B / A)
    have hcalc : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = (A * C - B ^ 2) / A := by
      field_simp [hA_pos.ne']; ring
    rw [hcalc, div_nonneg_iff] at hq
    rcases hq with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith

end Papers.arxiv_2505_03663



