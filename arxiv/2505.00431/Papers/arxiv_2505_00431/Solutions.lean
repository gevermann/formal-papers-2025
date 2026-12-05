module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julián López-Gómez, Eduardo
   Muñoz-Hernández, Fabio Zanolin, "Global multiplicity results in a Moore–Nehari type problem
   with a spectral parameter", arXiv:2505.00431, https://arxiv.org/abs/2505.00431, DOI:
   https://doi.org/10.1016/j.jde.2025.113628. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PiecewiseGluing
public import Papers.arxiv_2505_00431.Basic

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive
import TauCeti.Topology.Order.ProjIcc

/-!
# Solutions, 3-Piece `C²` Bridge, Strong Positivity, and Spectral Bounds for the Moore–Nehari BVP

Weak, Dirichlet-Green, and 3-piece `C²` solution equivalences, Cauchy uniqueness, strong
positivity `(1.2)`, Green–Lagrange integration by parts, the spectral upper bound `λ < π²`, linear
Dirichlet rigidity at `(λ, h) = (π², 1)`, and bifurcation solution predicates for the 1D
Moore–Nehari Dirichlet problem.

## Main declarations

* **Weak, Green, and piecewise `C²` solutions**: `superlinearPow`,
  `IsMooreNehariSol`, `isMooreNehariSol_iff_dirichletGreen01`,
  `isMooreNehariSol_iff_piecewiseC2`,
  `isMooreNehariSol_glueThreePiece`,
  `isMooreNehariSol_comp_one_sub`.
* **Strong positivity `(1.2)` and Green–Lagrange identity**:
  `IsPosMooreNehariSol`,
  `eq_zero_on_Icc_of_isMooreNehariSol_of_derivWithin_eq_zero`,
  `isPosMooreNehariSol_iff_strong`,
  `integral_rhs_mul_eq_integral_derivWithin_mul`.
* **Spectral bound `λ < π²` and linear shadow rigidity**:
  `integral_mooreNehariWeight_wronskian_eq_zero`,
  `lt_pi_sq_of_isPosMooreNehariSol`,
  `not_forall_lt_of_linear_dirichletGreen01`,
* **Symmetry & bifurcation components**: `IsSymmetricIcc01`,
  `IsSymmPosMooreNehariSol`, `IsAsymmPosMooreNehariSol`,
  `IsPosMooreNehariSolC0`, `IsSymmPosMooreNehariSolC0`,
  `IsSymmPosMooreNehariSolC0`.

## Source correspondence

Source: `LGMHZ_25.tex`:
- `\label{1.1}`, `\label{1.6}`: `IsMooreNehariSol`,
  `IsPosMooreNehariSol`, `isMooreNehariSol_iff_piecewiseC2`.
- `\label{1.2}`: `isPosMooreNehariSol_iff_strong`.
- `\label{sec2.2}`: `lt_pi_sq_of_isPosMooreNehariSol`,
  `integral_mooreNehariWeight_wronskian_eq_zero`,
  `not_forall_lt_of_linear_dirichletGreen01`.
- `\label{3.3}`: `isMooreNehariSol_iff_dirichletGreen01`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff

namespace Papers.arxiv_2505_00431

/-! ### 1. Solution Predicate, 3-Piece `C²` Gluing Bridge, and Reflection Symmetry -/

section SolutionsAndGluing

/-- Signed superlinear power nonlinearity `|u| ^ (p - 1) * u`, agreeing with `u ^ p` for `u ≥ 0`. -/
def superlinearPow (p u : ℝ) : ℝ := |u| ^ (p - 1) * u

/-- Definitional unfolding of `superlinearPow`. -/
theorem superlinearPow_def (p u : ℝ) : superlinearPow p u = |u| ^ (p - 1) * u := rfl

@[simp, grind =]
theorem superlinearPow_zero (p : ℝ) : superlinearPow p 0 = 0 := by
  simp [superlinearPow_def]

@[simp, grind =]
theorem superlinearPow_of_nonneg {p u : ℝ} (hp : 1 < p) (hu : 0 ≤ u) :
    superlinearPow p u = u ^ p := by
  rw [superlinearPow_def, abs_of_nonneg hu]
  rcases hu.eq_or_lt with rfl | hpos
  · rw [mul_zero, Real.zero_rpow (by linarith)]
  · conv_rhs => rw [show p = (p - 1) + 1 by ring]
    rw [Real.rpow_add hpos, Real.rpow_one]

theorem superlinearPow_neg (p u : ℝ) : superlinearPow p (-u) = -superlinearPow p u := by
  simp [superlinearPow_def, abs_neg]

theorem abs_superlinearPow (p u : ℝ) : |superlinearPow p u| = |u| ^ (p - 1) * |u| := by
  rw [superlinearPow_def, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg u) _)]

theorem continuous_superlinearPow {p : ℝ} (hp : 1 ≤ p) : Continuous (superlinearPow p) := by
  unfold superlinearPow
  exact (continuous_abs.rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr hp)).mul continuous_id

/-- Weak `C¹([0, 1])` integral formulation of the Moore–Nehari BVP `(1.1)`:
`u ∈ C¹([0, 1]; ℝ)`, `u(0) = u(1) = 0`, and
`u'(x) - u'(0) = -∫₀ˣ (λ u(t) + a_h(t) superlinearPow p (u(t))) dt` for all `x ∈ [0, 1]`. -/
def IsMooreNehariSol (p lam h : ℝ) (u : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 u (Set.Icc 0 1) ∧ u 0 = 0 ∧ u 1 = 0 ∧
    ∀ x ∈ Set.Icc (0 : ℝ) 1,
      derivWithin u (Set.Icc 0 1) x - derivWithin u (Set.Icc 0 1) 0 =
        -∫ t in (0 : ℝ)..x, (lam * u t + mooreNehariWeight h t * superlinearPow p (u t))

/-- Definitional unfolding of `IsMooreNehariSol`. -/
theorem isMooreNehariSol_def (p lam h : ℝ) (u : ℝ → ℝ) :
    IsMooreNehariSol p lam h u =
      (ContDiffOn ℝ 1 u (Set.Icc 0 1) ∧ u 0 = 0 ∧ u 1 = 0 ∧
        ∀ x ∈ Set.Icc (0 : ℝ) 1,
          derivWithin u (Set.Icc 0 1) x - derivWithin u (Set.Icc 0 1) 0 =
            -∫ t in (0 : ℝ)..x,
              (lam * u t + mooreNehariWeight h t * superlinearPow p (u t))) := rfl

lemma IsMooreNehariSol.contDiffOn {p lam h : ℝ} {u : ℝ → ℝ}
    (hu : IsMooreNehariSol p lam h u) : ContDiffOn ℝ 1 u (Set.Icc 0 1) := hu.1

lemma IsMooreNehariSol.eq_zero_left {p lam h : ℝ} {u : ℝ → ℝ}
    (hu : IsMooreNehariSol p lam h u) : u 0 = 0 := hu.2.1

lemma IsMooreNehariSol.eq_zero_right {p lam h : ℝ} {u : ℝ → ℝ}
    (hu : IsMooreNehariSol p lam h u) : u 1 = 0 := hu.2.2.1

lemma IsMooreNehariSol.derivWithin_sub {p lam h : ℝ} {u : ℝ → ℝ}
    (hu : IsMooreNehariSol p lam h u) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    derivWithin u (Set.Icc 0 1) x - derivWithin u (Set.Icc 0 1) 0 =
      -∫ t in (0 : ℝ)..x, (lam * u t + mooreNehariWeight h t * superlinearPow p (u t)) :=
  hu.2.2.2 x hx

lemma IsMooreNehariSol.intervalIntegrable_rhs {p lam h : ℝ} (hp : 1 ≤ p) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc 0 1)) :
    IntervalIntegrable (fun t ↦ lam * u t + mooreNehariWeight h t * superlinearPow p (u t))
      volume 0 1 := by
  have h1 : IntervalIntegrable (fun t ↦ lam * u t) volume 0 1 :=
    ((continuousOn_const.mul hu).mono (by simp)).intervalIntegrable
  have hs : ContinuousOn (fun t ↦ superlinearPow p (u t)) (Set.Icc 0 1) :=
    (continuous_superlinearPow hp).comp_continuousOn hu
  have hs_int : IntervalIntegrable (fun t ↦ superlinearPow p (u t)) volume 0 1 :=
    (hs.mono (by simp)).intervalIntegrable
  have h2 : IntervalIntegrable (fun t ↦ mooreNehariWeight h t * superlinearPow p (u t))
      volume 0 1 :=
    intervalIntegrable_mooreNehariWeight_mul hs_int
  exact h1.add h2

/-- Equivalence between `IsMooreNehariSol` and the Green-operator fixed point equation `(3.3)`. -/
theorem isMooreNehariSol_iff_dirichletGreen01 {p lam h : ℝ} (hp : 1 ≤ p) {u : ℝ → ℝ} :
    IsMooreNehariSol p lam h u ↔ ContinuousOn u (Set.Icc 0 1) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1,
        u x = dirichletGreen01
          (fun y ↦ lam * u y + mooreNehariWeight h y * superlinearPow p (u y)) x := by
  let f : ℝ → ℝ := fun y ↦ lam * u y + mooreNehariWeight h y * superlinearPow p (u y)
  constructor
  · intro hu
    have hf : IntervalIntegrable f volume 0 1 :=
      IsMooreNehariSol.intervalIntegrable_rhs hp hu.contDiffOn.continuousOn
    let g : ℝ → ℝ := dirichletGreen01 f
    have hg : ContDiffOn ℝ 1 g (Set.Icc 0 1) := contDiffOn_one_dirichletGreen01 hf
    let d : ℝ → ℝ := fun x ↦ u x - g x
    have hd : ContDiffOn ℝ 1 d (Set.Icc 0 1) := hu.contDiffOn.sub hg
    have hd_deriv : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        derivWithin d (Set.Icc 0 1) x = derivWithin u (Set.Icc 0 1) 0 +
          ∫ y in (0 : ℝ)..1, (y - 1) * f y := by
      intro x hx
      have hu_d := ((hu.contDiffOn.differentiableOn one_ne_zero) x hx).hasDerivWithinAt
      have hg_d := hasDerivWithinAt_dirichletGreen01 hf hx
      have hd_d : HasDerivWithinAt d (derivWithin u (Set.Icc 0 1) x -
          (-(∫ y in (0 : ℝ)..x, f y) - ∫ y in (0 : ℝ)..1, (y - 1) * f y)) (Set.Icc 0 1) x :=
        hu_d.sub hg_d
      rw [hd_d.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)]
      have heq := hu.derivWithin_sub hx
      have hud : derivWithin u (Set.Icc 0 1) x =
          derivWithin u (Set.Icc 0 1) 0 - ∫ y in (0 : ℝ)..x, f y := by linarith
      rw [hud]; ring
    let c : ℝ := derivWithin u (Set.Icc 0 1) 0 + ∫ y in (0 : ℝ)..1, (y - 1) * f y
    have hc_const : ∀ x ∈ Set.Icc (0 : ℝ) 1, d x = c * x := by
      intro x hx
      have hint_eq : ∫ t in (0 : ℝ)..x, derivWithin d (Set.Icc 0 1) t =
          ∫ _ in (0 : ℝ)..x, c :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [uIcc_of_le hx.1] at ht
          exact hd_deriv t ⟨ht.1, ht.2.trans hx.2⟩
      have hsub : d x - d 0 = ∫ t in (0 : ℝ)..x, derivWithin d (Set.Icc 0 1) t := by
        refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
          (hd.continuousOn.mono (Icc_subset_Icc_right hx.2))
          (fun t ht ↦ ((hd.differentiableOn one_ne_zero t
            ⟨ht.1.le, ht.2.le.trans hx.2⟩).hasDerivWithinAt).hasDerivAt
            (Icc_mem_nhds ht.1 (ht.2.trans_le hx.2)))
          ((ContDiffOn.continuousOn_derivWithin hd (uniqueDiffOn_Icc zero_lt_one) le_rfl).mono
            (uIcc_of_le hx.1 ▸ Icc_subset_Icc_right hx.2)).intervalIntegrable).symm
      rw [hint_eq, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hsub
      have hd0 : d 0 = 0 := by simp [d, g, hu.eq_zero_left]
      linarith
    have hc0 : c = 0 := by
      have hd1 : d 1 = 0 := by simp [d, g, hu.eq_zero_right]
      have hc1 := hc_const 1 ⟨zero_le_one, le_rfl⟩
      linarith
    refine ⟨hu.contDiffOn.continuousOn, fun x hx ↦ ?_⟩
    have hdx := hc_const x hx
    rw [hc0, zero_mul] at hdx
    linarith [show d x = u x - g x from rfl]
  · rintro ⟨hu_cont, hu_eq⟩
    have hf : IntervalIntegrable f volume 0 1 := IsMooreNehariSol.intervalIntegrable_rhs hp hu_cont
    have hg_c1 : ContDiffOn ℝ 1 (dirichletGreen01 f) (Set.Icc 0 1) :=
      contDiffOn_one_dirichletGreen01 hf
    have hu_c1 : ContDiffOn ℝ 1 u (Set.Icc 0 1) := hg_c1.congr hu_eq
    have hu0 : u 0 = 0 := by rw [hu_eq 0 zero_mem_Icc01, dirichletGreen01_at_zero]
    have hu1 : u 1 = 0 := by rw [hu_eq 1 ⟨zero_le_one, le_rfl⟩, dirichletGreen01_at_one]
    refine ⟨hu_c1, hu0, hu1, fun x hx ↦ ?_⟩
    have hdu : ∀ z ∈ Set.Icc (0 : ℝ) 1,
        derivWithin u (Set.Icc 0 1) z = derivWithin (dirichletGreen01 f) (Set.Icc 0 1) z :=
      fun z hz ↦ derivWithin_congr hu_eq (hu_eq z hz)
    rw [hdu x hx, hdu 0 zero_mem_Icc01, derivWithin_dirichletGreen01 hf hx,
      derivWithin_dirichletGreen01 hf zero_mem_Icc01]
    simp [f]

/-- Three-piece `C²` ODE equivalence for nonnegative solutions when `h ∈ (0, 1)` and `1 < p`:
`IsMooreNehariSol p lam h u` holds iff `u ∈ C¹([0, 1])`, `u(0) = u(1) = 0`, `u` is `C²` on each
subinterval `(0, (1 - h)/2)`, `((1 - h)/2, (1 + h)/2)`, `((1 + h)/2, 1)`, and satisfies
`-u'' = λ u + u^p` on the outer pieces and `-u'' = λ u` on the middle piece. -/
theorem isMooreNehariSol_iff_piecewiseC2 {p lam h : ℝ} (hp : 1 < p)
    (hh : h ∈ Set.Ioo (0 : ℝ) 1) {u : ℝ → ℝ} (hu_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ u x) :
    IsMooreNehariSol p lam h u ↔
      ContDiffOn ℝ 1 u (Set.Icc 0 1) ∧ u 0 = 0 ∧ u 1 = 0 ∧
      ContDiffOn ℝ 2 u (Set.Ioo 0 ((1 - h) / 2)) ∧
      ContDiffOn ℝ 2 u (Set.Ioo ((1 - h) / 2) ((1 + h) / 2)) ∧
      ContDiffOn ℝ 2 u (Set.Ioo ((1 + h) / 2) 1) ∧
      (∀ x ∈ Set.Ioo 0 ((1 - h) / 2), -deriv (deriv u) x = lam * u x + u x ^ p) ∧
      (∀ x ∈ Set.Ioo ((1 - h) / 2) ((1 + h) / 2), -deriv (deriv u) x = lam * u x) ∧
      (∀ x ∈ Set.Ioo ((1 + h) / 2) 1, -deriv (deriv u) x = lam * u x + u x ^ p) := by
  let f : ℝ → ℝ := fun t ↦ lam * u t + mooreNehariWeight h t * superlinearPow p (u t)
  constructor
  · intro hu
    have hf_int : IntervalIntegrable f volume 0 1 :=
      IsMooreNehariSol.intervalIntegrable_rhs hp.le hu.contDiffOn.continuousOn
    have hdu_eq : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        derivWithin u (Set.Icc 0 1) x =
          derivWithin u (Set.Icc 0 1) 0 - ∫ t in (0 : ℝ)..x, f t := fun x hx ↦ by
      linarith [hu.derivWithin_sub hx]
    have h_deriv_Ioo : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        deriv u x = derivWithin u (Set.Icc 0 1) 0 - ∫ t in (0 : ℝ)..x, f t := fun x hx ↦ by
      rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
      exact hdu_eq x (Ioo_subset_Icc_self hx)
    have h_f_cont_left : ContinuousOn f (Set.Ioo 0 ((1 - h) / 2)) := by
      have heq : EqOn f (fun t ↦ lam * u t + superlinearPow p (u t))
          (Set.Ioo 0 ((1 - h) / 2)) := fun t ht ↦ by
        simp [f, mooreNehariWeight_of_mem_left (Ioo_subset_Icc_self ht)]
      refine ((continuousOn_const.mul (hu.contDiffOn.continuousOn.mono
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (by linarith [hh.1, hh.2]))))).add
        ((continuous_superlinearPow hp.le).comp_continuousOn
          (hu.contDiffOn.continuousOn.mono
            (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (by linarith [hh.1, hh.2])))))
        ).congr heq
    have h_f_cont_mid : ContinuousOn f (Set.Ioo ((1 - h) / 2) ((1 + h) / 2)) := by
      have heq : EqOn f (fun t ↦ lam * u t) (Set.Ioo ((1 - h) / 2) ((1 + h) / 2)) :=
        fun t ht ↦ by simp [f, mooreNehariWeight_of_mem_mid ht]
      refine (continuousOn_const.mul (hu.contDiffOn.continuousOn.mono
        (Ioo_subset_Icc_self.trans
          (Icc_subset_Icc (by linarith [hh.1, hh.2]) (by linarith [hh.1, hh.2]))))).congr heq
    have h_f_cont_right : ContinuousOn f (Set.Ioo ((1 + h) / 2) 1) := by
      have heq : EqOn f (fun t ↦ lam * u t + superlinearPow p (u t))
          (Set.Ioo ((1 + h) / 2) 1) := fun t ht ↦ by
        simp [f, mooreNehariWeight_of_mem_right (Ioo_subset_Icc_self ht)]
      refine ((continuousOn_const.mul (hu.contDiffOn.continuousOn.mono
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left (by linarith [hh.1, hh.2]))))).add
        ((continuous_superlinearPow hp.le).comp_continuousOn
          (hu.contDiffOn.continuousOn.mono
            (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left (by linarith [hh.1, hh.2])))))
        ).congr heq
    have h_hasDeriv_of_cont : ∀ {a b : ℝ}, 0 ≤ a → b ≤ 1 → ContinuousOn f (Set.Ioo a b) →
        ∀ x ∈ Set.Ioo a b, HasDerivAt (deriv u) (-f x) x := by
      intro a b ha' hb' hfc x hx
      have hx01 : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha'.trans_lt hx.1, hx.2.trans_le hb'⟩
      have hx01_icc : x ∈ Set.Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx01
      have h_prim : HasDerivAt (fun z ↦ derivWithin u (Set.Icc 0 1) 0 - ∫ t in (0 : ℝ)..z, f t)
          (-f x) x := by
        have hsm : StronglyMeasurableAtFilter f (𝓝 x) volume :=
          hfc.stronglyMeasurableAtFilter (μ := volume) isOpen_Ioo x hx
        have hprim0 := intervalIntegral.integral_hasDerivAt_right
          (hf_int.mono_set (uIcc_subset_Icc (by simp) (by simpa using hx01_icc) :
            uIcc (0 : ℝ) x ⊆ uIcc 0 1))
          hsm (hfc.continuousAt (isOpen_Ioo.mem_nhds hx))
        exact hprim0.const_sub _
      refine h_prim.congr_of_eventuallyEq (Eventually.mono (isOpen_Ioo.mem_nhds hx01) fun z hz ↦ ?_)
      exact h_deriv_Ioo z hz
    have h_c2_of_ode : ∀ {a b : ℝ}, 0 ≤ a → b ≤ 1 → ContinuousOn f (Set.Ioo a b) →
        ContDiffOn ℝ 2 u (Set.Ioo a b) := by
      intro a b ha' hb' hfc
      have hsub : Set.Ioo a b ⊆ Set.Icc 0 1 := Ioo_subset_Icc_self.trans (Icc_subset_Icc ha' hb')
      have hc1 : ContDiffOn ℝ 1 u (Set.Ioo a b) := hu.contDiffOn.mono hsub
      have hd1 : ContDiffOn ℝ 1 (deriv u) (Set.Ioo a b) := by
        refine (contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn).mpr ⟨?_, ?_⟩
        · intro x hx
          exact (h_hasDeriv_of_cont ha' hb' hfc x hx).differentiableAt.differentiableWithinAt
        · refine hfc.neg.congr fun x hx ↦ ?_
          rw [derivWithin_of_isOpen isOpen_Ioo hx]
          exact (h_hasDeriv_of_cont ha' hb' hfc x hx).deriv
      rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl,
        contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      exact ⟨hc1.differentiableOn one_ne_zero, by simp, hd1⟩
    refine ⟨hu.contDiffOn, hu.eq_zero_left, hu.eq_zero_right,
      h_c2_of_ode le_rfl (by linarith [hh.1, hh.2]) h_f_cont_left,
      h_c2_of_ode (by linarith [hh.1, hh.2]) (by linarith [hh.1, hh.2]) h_f_cont_mid,
      h_c2_of_ode (by linarith [hh.1, hh.2]) le_rfl h_f_cont_right,
      fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, by linarith [hx.2, hh.1]⟩
      rw [(h_hasDeriv_of_cont le_rfl (by linarith [hh.1, hh.2]) h_f_cont_left x hx).deriv, neg_neg]
      simp [f, mooreNehariWeight_of_mem_left (Ioo_subset_Icc_self hx),
        superlinearPow_of_nonneg hp (hu_nn x hx01)]
    · rw [(h_hasDeriv_of_cont (by linarith [hh.1, hh.2]) (by linarith [hh.1, hh.2])
        h_f_cont_mid x hx).deriv, neg_neg]
      simp [f, mooreNehariWeight_of_mem_mid hx]
    · have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.1, hh.1], hx.2.le⟩
      rw [(h_hasDeriv_of_cont (by linarith [hh.1, hh.2]) le_rfl
        h_f_cont_right x hx).deriv, neg_neg]
      simp [f, mooreNehariWeight_of_mem_right (Ioo_subset_Icc_self hx),
        superlinearPow_of_nonneg hp (hu_nn x hx01)]
  · rintro ⟨hc1, hu0, hu1, hc2L, hc2M, hc2R, hodeL, hodeM, hodeR⟩
    have hdu_c : ContinuousOn (derivWithin u (Set.Icc 0 1)) (Set.Icc 0 1) :=
      ContDiffOn.continuousOn_derivWithin hc1 (uniqueDiffOn_Icc zero_lt_one) le_rfl
    have hf_int : IntervalIntegrable f volume 0 1 :=
      IsMooreNehariSol.intervalIntegrable_rhs hp.le hc1.continuousOn
    refine ⟨hc1, hu0, hu1, fun x hx ↦ ?_⟩
    have hB : ∀ t ∈ Set.Ioo (0 : ℝ) x,
        t ∉ ({(1 - h) / 2, (1 + h) / 2} : Finset ℝ) →
        HasDerivAt (derivWithin u (Set.Icc 0 1)) (-f t) t := by
      intro t ht htB
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at htB
      have ht01 : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_le hx.2⟩
      have hev_d : derivWithin u (Set.Icc 0 1) =ᶠ[𝓝 t] deriv u :=
        Eventually.mono (isOpen_Ioo.mem_nhds ht01) fun z hz ↦
          derivWithin_of_mem_nhds (Icc_mem_nhds hz.1 hz.2)
      rcases lt_or_gt_of_ne htB.1 with hlt | hgt
      · have hd2 : DifferentiableAt ℝ (deriv u) t :=
          ((hc2L.deriv_of_isOpen isOpen_Ioo (by norm_num)).differentiableOn
            one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds ⟨ht.1, hlt⟩)
        have hode := hodeL t ⟨ht.1, hlt⟩
        have hft : -f t = deriv (deriv u) t := by
          simp only [f, mooreNehariWeight_of_mem_left ⟨ht.1.le, hlt.le⟩, one_mul,
            superlinearPow_of_nonneg hp (hu_nn t (Ioo_subset_Icc_self ht01))]
          linarith
        rw [hft]
        exact hd2.hasDerivAt.congr_of_eventuallyEq hev_d
      · rcases lt_or_gt_of_ne htB.2 with hltb | hgtb
        · have hd2 : DifferentiableAt ℝ (deriv u) t :=
            ((hc2M.deriv_of_isOpen isOpen_Ioo (by norm_num)).differentiableOn
              one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds ⟨hgt, hltb⟩)
          have hode := hodeM t ⟨hgt, hltb⟩
          have hft : -f t = deriv (deriv u) t := by
            simp only [f, mooreNehariWeight_of_mem_mid ⟨hgt, hltb⟩, zero_mul, add_zero]
            linarith
          rw [hft]
          exact hd2.hasDerivAt.congr_of_eventuallyEq hev_d
        · have hd2 : DifferentiableAt ℝ (deriv u) t :=
            ((hc2R.deriv_of_isOpen isOpen_Ioo (by norm_num)).differentiableOn
              one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds ⟨hgtb, ht01.2⟩)
          have hode := hodeR t ⟨hgtb, ht01.2⟩
          have hft : -f t = deriv (deriv u) t := by
            simp only [f, mooreNehariWeight_of_mem_right ⟨hgtb.le, ht01.2.le⟩, one_mul,
              superlinearPow_of_nonneg hp (hu_nn t (Ioo_subset_Icc_self ht01))]
            linarith
          rw [hft]
          exact hd2.hasDerivAt.congr_of_eventuallyEq hev_d
    have hftc := ODE.integral_eq_sub_of_piecewise_hasDerivAt
      ({(1 - h) / 2, (1 + h) / 2} : Finset ℝ) hx.1
      (hdu_c.mono (Icc_subset_Icc_right hx.2))
      (hf_int.neg.mono_set (uIcc_subset_Icc (by simp) (by simpa using hx)))
      hB
    change ∫ t in (0 : ℝ)..x, -(f t) = _ at hftc
    rw [intervalIntegral.integral_neg] at hftc
    exact hftc.symm

/-- Gluing constructor for Moore–Nehari solutions from three global `C¹` pieces `uL, uM, uR`
matched in `C¹` at `(1 - h)/2` and `(1 + h)/2` via `ODE.glueThreePiece`. -/
theorem isMooreNehariSol_glueThreePiece {p lam h : ℝ} (hp : 1 < p)
    (hh : h ∈ Set.Icc (0 : ℝ) 1) {uL uM uR : ℝ → ℝ}
    (hL : ContDiff ℝ 1 uL) (hM : ContDiff ℝ 1 uM) (hR : ContDiff ℝ 1 uR)
    (hL0 : uL 0 = 0) (hR1 : uR 1 = 0)
    (ha : uL ((1 - h) / 2) = uM ((1 - h) / 2))
    (hb : uM ((1 + h) / 2) = uR ((1 + h) / 2))
    (hda : deriv uL ((1 - h) / 2) = deriv uM ((1 - h) / 2))
    (hdb : deriv uM ((1 + h) / 2) = deriv uR ((1 + h) / 2))
    (hodeL : ∀ x ∈ Set.Ioo 0 ((1 - h) / 2),
      HasDerivAt (deriv uL) (-(lam * uL x + superlinearPow p (uL x))) x)
    (hodeM : ∀ x ∈ Set.Ioo ((1 - h) / 2) ((1 + h) / 2),
      HasDerivAt (deriv uM) (-(lam * uM x)) x)
    (hodeR : ∀ x ∈ Set.Ioo ((1 + h) / 2) 1,
      HasDerivAt (deriv uR) (-(lam * uR x + superlinearPow p (uR x))) x) :
    IsMooreNehariSol p lam h (ODE.glueThreePiece ((1 - h) / 2) ((1 + h) / 2) uL uM uR) := by
  have hab : (1 - h) / 2 ≤ (1 + h) / 2 := by linarith [hh.1]
  have ha0 : 0 ≤ (1 - h) / 2 := by linarith [hh.2]
  have hb1 : (1 + h) / 2 ≤ 1 := by linarith [hh.2]
  let u : ℝ → ℝ := ODE.glueThreePiece ((1 - h) / 2) ((1 + h) / 2) uL uM uR
  have hu_c1 : ContDiff ℝ 1 u :=
    ODE.contDiff_one_glueThreePiece hab hL hM hR ha hb hda hdb
  have hdu : deriv u = ODE.glueThreePiece ((1 - h) / 2) ((1 + h) / 2)
      (deriv uL) (deriv uM) (deriv uR) :=
    ODE.deriv_glueThreePiece hab hL hM hR ha hb hda hdb
  have hu0 : u 0 = 0 := by
    rw [show u = ODE.glueThreePiece ((1 - h) / 2) ((1 + h) / 2) uL uM uR from rfl,
      ODE.glueThreePiece_of_le_left hab ha ha0, hL0]
  have hu1 : u 1 = 0 := by
    rw [show u = ODE.glueThreePiece ((1 - h) / 2) ((1 + h) / 2) uL uM uR from rfl,
      ODE.glueThreePiece_of_ge_right hab hb hb1, hR1]
  let f : ℝ → ℝ := fun t ↦ lam * u t + mooreNehariWeight h t * superlinearPow p (u t)
  have hf_int : IntervalIntegrable f volume 0 1 :=
    IsMooreNehariSol.intervalIntegrable_rhs hp.le hu_c1.continuous.continuousOn
  refine ⟨hu_c1.contDiffOn, hu0, hu1, fun x hx ↦ ?_⟩
  have hdu_within : ∀ z ∈ Set.Icc (0 : ℝ) 1,
      derivWithin u (Set.Icc 0 1) z = deriv u z := fun z hz ↦
    (hu_c1.differentiable one_ne_zero z).hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one z hz)
  rw [hdu_within x hx, hdu_within 0 zero_mem_Icc01]
  have hftc := ODE.integral_eq_sub_of_piecewise_hasDerivAt
    ({(1 - h) / 2, (1 + h) / 2} : Finset ℝ) hx.1
    (hu_c1.continuous_deriv le_rfl).continuousOn
    (hf_int.neg.mono_set (uIcc_subset_Icc (by simp) (by simpa using hx)))
    fun t ht htB ↦ ?_
  · change ∫ s in (0 : ℝ)..x, -(f s) = _ at hftc
    rw [intervalIntegral.integral_neg] at hftc
    exact hftc.symm
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at htB
    have ht01 : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_le hx.2⟩
    rcases lt_or_gt_of_ne htB.1 with hlt | hgt
    · have hev_u : u =ᶠ[𝓝 t] uL := Eventually.mono (Iio_mem_nhds hlt) fun z hz ↦
        ODE.glueThreePiece_of_lt_left hz uL uM uR
      have hev_du : deriv u =ᶠ[𝓝 t] deriv uL := Eventually.mono (Iio_mem_nhds hlt) fun z hz ↦ by
        rw [hdu]; exact ODE.glueThreePiece_of_lt_left hz _ _ _
      have hft : (-f) t = -(lam * uL t + superlinearPow p (uL t)) := by
        simp [f, hev_u.eq_of_nhds, mooreNehariWeight_of_mem_left ⟨ht.1.le, hlt.le⟩]
      rw [hft]
      exact (hodeL t ⟨ht.1, hlt⟩).congr_of_eventuallyEq hev_du
    · rcases lt_or_gt_of_ne htB.2 with hltb | hgtb
      · have hev_du : deriv u =ᶠ[𝓝 t] deriv uM :=
          Eventually.mono (Ioo_mem_nhds hgt hltb) fun z hz ↦ by
            rw [hdu]; exact ODE.glueThreePiece_of_mem_Icc ⟨hz.1.le, hz.2.le⟩ _ _ _
        have hft : (-f) t = -(lam * uM t) := by
          simp [f, u, ODE.glueThreePiece_of_mem_Icc ⟨hgt.le, hltb.le⟩,
            mooreNehariWeight_of_mem_mid ⟨hgt, hltb⟩]
        rw [hft]
        exact (hodeM t ⟨hgt, hltb⟩).congr_of_eventuallyEq hev_du
      · have hev_du : deriv u =ᶠ[𝓝 t] deriv uR :=
          Eventually.mono (Ioi_mem_nhds hgtb) fun z hz ↦ by
            rw [hdu]; exact ODE.glueThreePiece_of_gt_right hab hz _ _ _
        have hft : (-f) t = -(lam * uR t + superlinearPow p (uR t)) := by
          simp [f, u, ODE.glueThreePiece_of_gt_right hab hgtb,
            mooreNehariWeight_of_mem_right ⟨hgtb.le, ht01.2.le⟩]
        rw [hft]
        exact (hodeR t ⟨hgtb, ht01.2⟩).congr_of_eventuallyEq hev_du

/-- Reflection symmetry: `x ↦ u (1 - x)` solves `(1.1)` iff `u` does. -/
theorem isMooreNehariSol_comp_one_sub {p lam h : ℝ} (hp : 1 ≤ p) {u : ℝ → ℝ} :
    IsMooreNehariSol p lam h (fun x ↦ u (1 - x)) ↔ IsMooreNehariSol p lam h u := by
  suffices hfwd : ∀ v : ℝ → ℝ, IsMooreNehariSol p lam h v →
      IsMooreNehariSol p lam h (fun x ↦ v (1 - x)) by
    refine ⟨fun h1 ↦ ?_, hfwd u⟩
    simpa [sub_sub_cancel] using hfwd (fun x ↦ u (1 - x)) h1
  intro v hv
  rw [isMooreNehariSol_iff_dirichletGreen01 hp] at hv ⊢
  have hmaps : MapsTo (fun x : ℝ ↦ 1 - x) (Set.Icc 0 1) (Set.Icc 0 1) :=
    fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩
  refine ⟨hv.1.comp (continuous_const.sub continuous_id).continuousOn hmaps, fun x hx ↦ ?_⟩
  let g : ℝ → ℝ := fun y ↦ lam * v y + mooreNehariWeight h y * superlinearPow p (v y)
  have hg_int : IntervalIntegrable g volume 0 1 := IsMooreNehariSol.intervalIntegrable_rhs hp hv.1
  have h1x : 1 - x ∈ Set.Icc (0 : ℝ) 1 := hmaps hx
  rw [hv.2 (1 - x) h1x]
  have h_comp : (fun y ↦ lam * v (1 - y) + mooreNehariWeight h y * superlinearPow p (v (1 - y))) =
      fun y ↦ g (1 - y) := funext fun y ↦ by simp [g]
  rw [h_comp]
  have hL : ∫ y in (0 : ℝ)..x, (y - x) * g (1 - y) =
      ∫ z in (1 - x)..1, ((1 - z) - x) * g z := by
    have h := intervalIntegral.integral_comp_sub_left (fun z ↦ ((1 - z) - x) * g z) (1 : ℝ)
      (a := (0 : ℝ)) (b := x)
    simpa [sub_sub_cancel] using h
  have hR : ∫ y in (0 : ℝ)..1, (y - 1) * g (1 - y) = -∫ z in (0 : ℝ)..1, z * g z := by
    have h := intervalIntegral.integral_comp_sub_left (fun z ↦ (-z) * g z) (1 : ℝ)
      (a := (0 : ℝ)) (b := (1 : ℝ))
    simp only [sub_zero, sub_self] at h
    have heq1 : (fun y ↦ (y - 1) * g (1 - y)) = fun y ↦ -(1 - y) * g (1 - y) :=
      funext fun y ↦ by ring
    have heq2 : (fun z ↦ (-z) * g z) = fun z ↦ -(z * g z) := funext fun z ↦ by ring
    rw [heq2, intervalIntegral.integral_neg] at h
    rw [heq1, h]
  have hz01 : IntervalIntegrable (fun z ↦ z * g z) volume 0 1 := by
    simpa using intervalIntegrable_mul_sub_const hg_int 0 0 1 zero_mem_Icc01
      ⟨zero_le_one, le_rfl⟩
  have hg01x : IntervalIntegrable g volume 0 (1 - x) :=
    hg_int.mono_set (uIcc_subset_Icc (by simp) (by simpa using h1x))
  have hg1x1 : IntervalIntegrable g volume (1 - x) 1 :=
    hg_int.mono_set (uIcc_subset_Icc (by simpa using h1x) (by simp))
  have hzg1x1 : IntervalIntegrable (fun z ↦ z * g z) volume (1 - x) 1 :=
    hz01.mono_set (uIcc_subset_Icc (by simpa using h1x) (by simp))
  have hzg01x : IntervalIntegrable (fun z ↦ z * g z) volume 0 (1 - x) :=
    hz01.mono_set (uIcc_subset_Icc (by simp) (by simpa using h1x))
  have hsplit_z : ∫ z in (0 : ℝ)..1, z * g z =
      (∫ z in (0 : ℝ)..(1 - x), z * g z) + ∫ z in (1 - x)..1, z * g z :=
    (intervalIntegral.integral_add_adjacent_intervals hzg01x hzg1x1).symm
  have hsplit_g : ∫ z in (0 : ℝ)..1, g z =
      (∫ z in (0 : ℝ)..(1 - x), g z) + ∫ z in (1 - x)..1, g z :=
    (intervalIntegral.integral_add_adjacent_intervals hg01x hg1x1).symm
  have heqL : (fun z ↦ ((1 - z) - x) * g z) = fun z ↦ (1 - x) * g z - z * g z :=
    funext fun _ ↦ by ring
  have heq1 : (fun z ↦ (z - (1 - x)) * g z) = fun z ↦ z * g z - (1 - x) * g z :=
    funext fun _ ↦ by ring
  have heq2 : (fun z ↦ (z - 1) * g z) = fun z ↦ z * g z - g z :=
    funext fun _ ↦ by ring
  rw [dirichletGreen01_def, dirichletGreen01_def, hL, hR, heqL, heq1, heq2,
    intervalIntegral.integral_sub (hg1x1.const_mul (1 - x)) hzg1x1,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hzg01x (hg01x.const_mul (1 - x)),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hz01 hg_int, hsplit_z, hsplit_g]
  ring

end SolutionsAndGluing

/-! ### 2. Strong Positivity `(1.2)`, Spectral Bound `λ < π²`, and Linear Rigidity -/

section PositivityAndSpectral

/-- Positive solution predicate for `(1.1)`: a nonnegative Moore–Nehari solution that is strictly
positive at some point of `[0, 1]`. -/
def IsPosMooreNehariSol (p lam h : ℝ) (u : ℝ → ℝ) : Prop :=
  IsMooreNehariSol p lam h u ∧ (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ u x) ∧
    ∃ x ∈ Set.Icc (0 : ℝ) 1, 0 < u x

/-- Definitional unfolding of `IsPosMooreNehariSol`. -/
theorem isPosMooreNehariSol_def (p lam h : ℝ) (u : ℝ → ℝ) :
    IsPosMooreNehariSol p lam h u =
      (IsMooreNehariSol p lam h u ∧ (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ u x) ∧
        ∃ x ∈ Set.Icc (0 : ℝ) 1, 0 < u x) := rfl

lemma IsPosMooreNehariSol.isSol {p lam h : ℝ} {u : ℝ → ℝ} (hu : IsPosMooreNehariSol p lam h u) :
    IsMooreNehariSol p lam h u := hu.1

lemma IsPosMooreNehariSol.nonneg {p lam h : ℝ} {u : ℝ → ℝ} (hu : IsPosMooreNehariSol p lam h u)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ u x := hu.2.1 x hx

lemma IsPosMooreNehariSol.exists_pos {p lam h : ℝ} {u : ℝ → ℝ}
    (hu : IsPosMooreNehariSol p lam h u) : ∃ x ∈ Set.Icc (0 : ℝ) 1, 0 < u x := hu.2.2

/-- **Cauchy uniqueness from a vanishing jet `(u(x₀), u'(x₀)) = (0, 0)`**: if `p ≥ 1` and
`IsMooreNehariSol p lam h u` vanishes together with its derivative at some `x₀ ∈ [0, 1]`, then
`u ≡ 0` on `[0, 1]`. -/
theorem eq_zero_on_Icc_of_isMooreNehariSol_of_derivWithin_eq_zero {p lam h x₀ : ℝ} (hp : 1 ≤ p)
    {u : ℝ → ℝ} (hu : IsMooreNehariSol p lam h u) (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1)
    (hux₀ : u x₀ = 0) (hudx₀ : derivWithin u (Set.Icc 0 1) x₀ = 0) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, u x = 0 := by
  have huc : ContinuousOn u (Set.Icc 0 1) := hu.contDiffOn.continuousOn
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn huc
  have hM_nn : 0 ≤ M := (norm_nonneg (u 0)).trans (hM 0 zero_mem_Icc01)
  let K₀ : ℝ := |lam| + (M + 1) ^ (p - 1)
  have hK₀_nn : 0 ≤ K₀ := add_nonneg (abs_nonneg _) (Real.rpow_nonneg (by linarith) _)
  let K : ℝ := 1 + K₀
  have hK_nn : 0 ≤ K := by linarith
  let v : ℝ → ℝ := derivWithin u (Set.Icc 0 1)
  have hvc : ContinuousOn v (Set.Icc 0 1) :=
    ContDiffOn.continuousOn_derivWithin hu.contDiffOn (uniqueDiffOn_Icc zero_lt_one) le_rfl
  let rhs : ℝ → ℝ := fun t ↦ lam * u t + mooreNehariWeight h t * superlinearPow p (u t)
  have hrhs_int : IntervalIntegrable rhs volume 0 1 :=
    IsMooreNehariSol.intervalIntegrable_rhs hp huc
  have hrhs_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |rhs t| ≤ K₀ * |u t| := by
    intro t ht
    have hut : |u t| ≤ M := by simpa [Real.norm_eq_abs] using hM t ht
    have hpow : |mooreNehariWeight h t * superlinearPow p (u t)| ≤ (M + 1) ^ (p - 1) * |u t| := by
      rw [abs_mul, abs_superlinearPow, abs_of_nonneg (mooreNehariWeight_nonneg h t)]
      calc mooreNehariWeight h t * (|u t| ^ (p - 1) * |u t|)
          ≤ 1 * (|u t| ^ (p - 1) * |u t|) :=
            mul_le_mul_of_nonneg_right (mooreNehariWeight_le_one h t)
              (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _))
        _ = |u t| ^ (p - 1) * |u t| := one_mul _
        _ ≤ (M + 1) ^ (p - 1) * |u t| := by
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            exact Real.rpow_le_rpow (abs_nonneg _) (by linarith) (sub_nonneg.mpr hp)
    calc |rhs t| ≤ |lam * u t| + |mooreNehariWeight h t * superlinearPow p (u t)| :=
          abs_add_le _ _
      _ = |lam| * |u t| + |mooreNehariWeight h t * superlinearPow p (u t)| := by rw [abs_mul]
      _ ≤ |lam| * |u t| + (M + 1) ^ (p - 1) * |u t| := add_le_add_right hpow (|lam| * |u t|)
      _ = K₀ * |u t| := by dsimp [K₀]; ring
  let Φ : ℝ → ℝ := fun x ↦ |u x| + |v x|
  have hΦ_c : ContinuousOn Φ (Set.Icc 0 1) :=
    (continuous_abs.comp_continuousOn huc).add (continuous_abs.comp_continuousOn hvc)
  have hu_inc : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, a ≤ b →
      |u b - u a| ≤ ∫ s in a..b, |v s| := by
    intro a ha b hb hab
    have hftc : u b - u a = ∫ s in a..b, v s := by
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
        (huc.mono (Icc_subset_Icc ha.1 hb.2))
        (fun s hs ↦ ((hu.contDiffOn.differentiableOn one_ne_zero s
          ⟨ha.1.trans hs.1.le, hs.2.le.trans hb.2⟩).hasDerivWithinAt).hasDerivAt
          (Icc_mem_nhds (ha.1.trans_lt hs.1) (hs.2.trans_le hb.2)))
        (hvc.mono (uIcc_of_le hab ▸ Icc_subset_Icc ha.1 hb.2)).intervalIntegrable).symm
    rw [hftc]
    exact intervalIntegral.norm_integral_le_integral_norm (E := ℝ) hab
  have hv_inc : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, a ≤ b →
      |v b - v a| ≤ K₀ * ∫ s in a..b, |u s| := by
    intro a ha b hb hab
    have hftc : v b - v a = -∫ s in a..b, rhs s := by
      have ha0 := hu.derivWithin_sub ha
      have hb0 := hu.derivWithin_sub hb
      have h0a : IntervalIntegrable rhs volume 0 a :=
        hrhs_int.mono_set (uIcc_subset_Icc (by simp) (by simpa using ha))
      have hab' : IntervalIntegrable rhs volume a b :=
        hrhs_int.mono_set (uIcc_subset_Icc (by simpa using ha) (by simpa using hb))
      linarith [intervalIntegral.integral_add_adjacent_intervals h0a hab']
    rw [hftc, abs_neg]
    calc |∫ s in a..b, rhs s|
        ≤ ∫ s in a..b, |rhs s| :=
          intervalIntegral.norm_integral_le_integral_norm (E := ℝ) hab
      _ ≤ ∫ s in a..b, K₀ * |u s| :=
          intervalIntegral.integral_mono_on hab
            (hrhs_int.mono_set (uIcc_subset_Icc (by simpa using ha) (by simpa using hb))).abs
            ((continuousOn_const.mul (continuous_abs.comp_continuousOn huc)).mono
              (uIcc_of_le hab ▸ Icc_subset_Icc ha.1 hb.2)).intervalIntegrable
            fun s hs ↦ hrhs_bound s ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩
      _ = K₀ * ∫ s in a..b, |u s| := intervalIntegral.integral_const_mul _ _
  have hΦ_le_fwd : ∀ x ∈ Set.Icc x₀ 1, Φ x ≤ 0 + K * ∫ s in x₀..x, Φ s := by
    intro x hx
    have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx₀.1.trans hx.1, hx.2⟩
    have h1 := hu_inc x₀ hx₀ x hx01 hx.1
    have h2 := hv_inc x₀ hx₀ x hx01 hx.1
    rw [hux₀, sub_zero] at h1
    change |v x - v x₀| ≤ K₀ * ∫ s in x₀..x, |u s| at h2
    rw [show v x₀ = 0 from hudx₀, sub_zero] at h2
    have hvi : IntervalIntegrable (fun s ↦ |v s|) volume x₀ x :=
      ((continuous_abs.comp_continuousOn hvc).mono
        (uIcc_of_le hx.1 ▸ Icc_subset_Icc hx₀.1 hx.2)).intervalIntegrable
    have hui : IntervalIntegrable (fun s ↦ |u s|) volume x₀ x :=
      ((continuous_abs.comp_continuousOn huc).mono
        (uIcc_of_le hx.1 ▸ Icc_subset_Icc hx₀.1 hx.2)).intervalIntegrable
    have h_int_u : ∫ s in x₀..x, |u s| ≤ ∫ s in x₀..x, Φ s :=
      intervalIntegral.integral_mono_on hx.1 hui (hui.add hvi) fun s _ ↦
        le_add_of_nonneg_right (abs_nonneg _)
    have h_int_v : ∫ s in x₀..x, |v s| ≤ ∫ s in x₀..x, Φ s :=
      intervalIntegral.integral_mono_on hx.1 hvi (hui.add hvi) fun s _ ↦
        le_add_of_nonneg_left (abs_nonneg _)
    calc Φ x = |u x| + |v x| := rfl
      _ ≤ (∫ s in x₀..x, |v s|) + K₀ * ∫ s in x₀..x, |u s| := add_le_add h1 h2
      _ ≤ (∫ s in x₀..x, Φ s) + K₀ * ∫ s in x₀..x, Φ s :=
          add_le_add h_int_v (mul_le_mul_of_nonneg_left h_int_u hK₀_nn)
      _ = 0 + K * ∫ s in x₀..x, Φ s := by dsimp [K]; ring
  have hgr_fwd := TauCeti.le_mul_exp_of_le_add_mul_integral
    (hΦ_c.mono (Icc_subset_Icc_left hx₀.1)) hK_nn hΦ_le_fwd
  let Ψ : ℝ → ℝ := fun y ↦ Φ (-y)
  have hΨ_c : ContinuousOn Ψ (Set.Icc (-x₀) 0) :=
    hΦ_c.comp continuous_neg.continuousOn fun y hy ↦
      ⟨by linarith [hy.2], by linarith [hy.1, hx₀.2]⟩
  have hΨ_le_bwd : ∀ y ∈ Set.Icc (-x₀) 0, Ψ y ≤ 0 + K * ∫ s in (-x₀)..y, Ψ s := by
    intro y hy
    have hny01 : -y ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1, hx₀.2]⟩
    have hny_le : -y ≤ x₀ := by linarith [hy.1]
    have h1 := hu_inc (-y) hny01 x₀ hx₀ hny_le
    have h2 := hv_inc (-y) hny01 x₀ hx₀ hny_le
    rw [hux₀, zero_sub, abs_neg] at h1
    change |v x₀ - v (-y)| ≤ K₀ * ∫ s in (-y)..x₀, |u s| at h2
    rw [show v x₀ = 0 from hudx₀, zero_sub, abs_neg] at h2
    have hvi : IntervalIntegrable (fun s ↦ |v s|) volume (-y) x₀ :=
      ((continuous_abs.comp_continuousOn hvc).mono
        (uIcc_of_le hny_le ▸ Icc_subset_Icc hny01.1 hx₀.2)).intervalIntegrable
    have hui : IntervalIntegrable (fun s ↦ |u s|) volume (-y) x₀ :=
      ((continuous_abs.comp_continuousOn huc).mono
        (uIcc_of_le hny_le ▸ Icc_subset_Icc hny01.1 hx₀.2)).intervalIntegrable
    have h_int_swap : ∫ s in (-y)..x₀, Φ s = ∫ s in (-x₀)..y, Ψ s := by
      have h := intervalIntegral.integral_comp_neg Φ (a := -x₀) (b := y)
      simp [Ψ]
    have h_int_u : ∫ s in (-y)..x₀, |u s| ≤ ∫ s in (-x₀)..y, Ψ s := by
      rw [← h_int_swap]
      exact intervalIntegral.integral_mono_on hny_le hui (hui.add hvi) fun s _ ↦
        le_add_of_nonneg_right (abs_nonneg _)
    have h_int_v : ∫ s in (-y)..x₀, |v s| ≤ ∫ s in (-x₀)..y, Ψ s := by
      rw [← h_int_swap]
      exact intervalIntegral.integral_mono_on hny_le hvi (hui.add hvi) fun s _ ↦
        le_add_of_nonneg_left (abs_nonneg _)
    calc Ψ y = |u (-y)| + |v (-y)| := rfl
      _ ≤ (∫ s in (-y)..x₀, |v s|) + K₀ * ∫ s in (-y)..x₀, |u s| := add_le_add h1 h2
      _ ≤ (∫ s in (-x₀)..y, Ψ s) + K₀ * ∫ s in (-x₀)..y, Ψ s :=
          add_le_add h_int_v (mul_le_mul_of_nonneg_left h_int_u hK₀_nn)
      _ = 0 + K * ∫ s in (-x₀)..y, Ψ s := by dsimp [K]; ring
  have hgr_bwd := TauCeti.le_mul_exp_of_le_add_mul_integral hΨ_c hK_nn hΨ_le_bwd
  intro x hx
  have hΦ_zero : Φ x = 0 := by
    rcases le_total x₀ x with hle | hle
    · have hle0 := hgr_fwd x ⟨hle, hx.2⟩
      rw [zero_mul] at hle0
      exact le_antisymm hle0 (add_nonneg (abs_nonneg _) (abs_nonneg _))
    · have hle0 := hgr_bwd (-x) ⟨by linarith, by linarith [hx.1]⟩
      rw [zero_mul] at hle0
      have hle0' : Φ x ≤ 0 := by simpa [Ψ] using hle0
      exact le_antisymm hle0' (add_nonneg (abs_nonneg _) (abs_nonneg _))
  have hux_abs : |u x| = 0 :=
    le_antisymm (by linarith [show 0 ≤ |v x| from abs_nonneg _]) (abs_nonneg _)
  exact abs_eq_zero.mp hux_abs

/-- **Strong positivity `(1.2)`**: any nonnegative nontrivial solution
`IsPosMooreNehariSol p lam h u` (for `1 < p`) satisfies `u(x) > 0` for all `x ∈ (0, 1)`,
`u'(0) > 0`, and `u'(1) < 0`. -/
theorem isPosMooreNehariSol_iff_strong {p lam h : ℝ} (hp : 1 < p) {u : ℝ → ℝ} :
    IsPosMooreNehariSol p lam h u ↔
      IsMooreNehariSol p lam h u ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < u x) ∧
      0 < derivWithin u (Set.Icc 0 1) 0 ∧
      derivWithin u (Set.Icc 0 1) 1 < 0 := by
  constructor
  · intro hu
    have hnn := hu.2.1
    have hnotzero : ¬(∀ x ∈ Set.Icc (0 : ℝ) 1, u x = 0) := by
      intro hz
      obtain ⟨x₁, hx₁, hpos⟩ := hu.exists_pos
      linarith [hz x₁ hx₁]
    have hioo : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < u x := by
      intro x hx
      rcases (hnn x (Ioo_subset_Icc_self hx)).eq_or_lt with heq | hlt
      · exfalso
        have hmin : IsLocalMin u x := by
          refine Filter.eventually_of_mem (Icc_mem_nhds hx.1 hx.2) fun y hy ↦ ?_
          rw [← heq]; exact hnn y hy
        have hd : HasDerivAt u (derivWithin u (Set.Icc 0 1) x) x :=
          ((hu.isSol.contDiffOn.differentiableOn one_ne_zero x
            (Ioo_subset_Icc_self hx)).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
        have hdz : derivWithin u (Set.Icc 0 1) x = 0 :=
          IsLocalMin.hasDerivAt_eq_zero hmin hd
        exact hnotzero (eq_zero_on_Icc_of_isMooreNehariSol_of_derivWithin_eq_zero hp.le hu.isSol
          (Ioo_subset_Icc_self hx) heq.symm hdz)
      · exact hlt
    have hd0_nn : 0 ≤ derivWithin u (Set.Icc 0 1) 0 := by
      have hd := (hasDerivWithinAt_iff_tendsto_slope).1
        ((hu.isSol.contDiffOn.differentiableOn one_ne_zero 0 zero_mem_Icc01).hasDerivWithinAt)
      have hsub : 𝓝[Set.Ioo (0 : ℝ) 1] 0 ≤ 𝓝[Set.Icc (0 : ℝ) 1 \ {0}] 0 :=
        nhdsWithin_mono 0 fun y hy ↦ ⟨Ioo_subset_Icc_self hy, hy.1.ne'⟩
      have hne : (𝓝[Set.Ioo (0 : ℝ) 1] (0 : ℝ)).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioo zero_ne_one]; exact zero_mem_Icc01)
      refine ge_of_tendsto (hd.mono_left hsub) ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [slope_def_field, hu.isSol.eq_zero_left, sub_zero, sub_zero]
      exact div_nonneg (hnn y (Ioo_subset_Icc_self hy)) hy.1.le
    have hd0_ne : derivWithin u (Set.Icc 0 1) 0 ≠ 0 := fun hdz ↦
      hnotzero (eq_zero_on_Icc_of_isMooreNehariSol_of_derivWithin_eq_zero hp.le hu.isSol
        zero_mem_Icc01 hu.isSol.eq_zero_left hdz)
    have hd1_np : derivWithin u (Set.Icc 0 1) 1 ≤ 0 := by
      have hd := (hasDerivWithinAt_iff_tendsto_slope).1
        ((hu.isSol.contDiffOn.differentiableOn one_ne_zero 1
          ⟨zero_le_one, le_rfl⟩).hasDerivWithinAt)
      have hsub : 𝓝[Set.Ioo (0 : ℝ) 1] 1 ≤ 𝓝[Set.Icc (0 : ℝ) 1 \ {1}] 1 :=
        nhdsWithin_mono 1 fun y hy ↦ ⟨Ioo_subset_Icc_self hy, hy.2.ne⟩
      have hne : (𝓝[Set.Ioo (0 : ℝ) 1] (1 : ℝ)).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.1
          (by rw [closure_Ioo zero_ne_one]; exact ⟨zero_le_one, le_rfl⟩)
      refine le_of_tendsto (hd.mono_left hsub) ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [slope_def_field, hu.isSol.eq_zero_right, sub_zero]
      exact div_nonpos_of_nonneg_of_nonpos (hnn y (Ioo_subset_Icc_self hy)) (by linarith [hy.2])
    have hd1_ne : derivWithin u (Set.Icc 0 1) 1 ≠ 0 := fun hdz ↦
      hnotzero (eq_zero_on_Icc_of_isMooreNehariSol_of_derivWithin_eq_zero hp.le hu.isSol
        ⟨zero_le_one, le_rfl⟩ hu.isSol.eq_zero_right hdz)
    exact ⟨hu.isSol, hioo, lt_of_le_of_ne hd0_nn hd0_ne.symm, lt_of_le_of_ne hd1_np hd1_ne⟩
  · rintro ⟨hsol, hioo, hd0, _⟩
    refine ⟨hsol, fun x hx ↦ ?_, ⟨1 / 2, ⟨by norm_num, by norm_num⟩,
      hioo (1 / 2) ⟨by norm_num, by norm_num⟩⟩⟩
    rcases eq_or_lt_of_le hx.1 with rfl | hx0
    · rw [hsol.eq_zero_left]
    · rcases eq_or_lt_of_le hx.2 with rfl | hx1
      · rw [hsol.eq_zero_right]
      · exact (hioo x ⟨hx0, hx1⟩).le

private lemma exists_contDiff_eqOn_Icc {v : ℝ → ℝ} (hv : ContDiffOn ℝ 1 v (Set.Icc 0 1)) :
    ∃ vg : ℝ → ℝ, ContDiff ℝ 1 vg ∧ EqOn vg v (Set.Icc 0 1) := by
  have hdu := ContDiffOn.continuousOn_derivWithin hv (uniqueDiffOn_Icc zero_lt_one) le_rfl
  obtain ⟨dg, hdg_c, hdg_eq⟩ := ContinuousOn.exists_continuous_eqOn_Icc hdu
  refine ⟨fun x ↦ v 0 + ∫ t in (0 : ℝ)..x, dg t, ?_, fun x hx ↦ ?_⟩
  · rw [contDiff_one_iff_deriv]
    refine ⟨Differentiable.const_add _
      (intervalIntegral.differentiable_integral_of_continuous hdg_c), ?_⟩
    have hderiv : deriv (fun x ↦ v 0 + ∫ t in (0 : ℝ)..x, dg t) = dg := funext fun x ↦
      (intervalIntegral.integral_hasDerivAt_right (hdg_c.intervalIntegrable 0 x)
        hdg_c.aestronglyMeasurable.stronglyMeasurableAtFilter hdg_c.continuousAt).const_add _
        |>.deriv
    rwa [hderiv]
  · have hint : ∫ t in (0 : ℝ)..x, dg t = ∫ t in (0 : ℝ)..x, derivWithin v (Set.Icc 0 1) t :=
      intervalIntegral.integral_congr (hdg_eq.mono (uIcc_of_le hx.1 ▸ Icc_subset_Icc_right hx.2))
    have hftc : v x - v 0 = ∫ t in (0 : ℝ)..x, derivWithin v (Set.Icc 0 1) t :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
        (hv.continuousOn.mono (Icc_subset_Icc_right hx.2))
        (fun t ht ↦ ((hv.differentiableOn one_ne_zero t
          ⟨ht.1.le, ht.2.le.trans hx.2⟩).hasDerivWithinAt).hasDerivAt
          (Icc_mem_nhds ht.1 (ht.2.trans_le hx.2)))
        (hdu.mono (uIcc_of_le hx.1 ▸ Icc_subset_Icc_right hx.2)).intervalIntegrable).symm
    linarith

/-- **Green–Lagrange integration by parts identity** for any `u` solving `(1.1)` and any
`v ∈ C¹([0, 1])` with `v(0) = v(1) = 0`:
`∫₀¹ (λ u + a_h superlinearPow p u) v = ∫₀¹ u' v'`. -/
theorem integral_rhs_mul_eq_integral_derivWithin_mul {p lam h : ℝ} (hp : 1 ≤ p) {u v : ℝ → ℝ}
    (hu : IsMooreNehariSol p lam h u) (hv : ContDiffOn ℝ 1 v (Set.Icc 0 1))
    (hv0 : v 0 = 0) (hv1 : v 1 = 0) :
    ∫ x in (0 : ℝ)..1, (lam * u x + mooreNehariWeight h x * superlinearPow p (u x)) * v x =
      ∫ x in (0 : ℝ)..1, derivWithin u (Set.Icc 0 1) x * derivWithin v (Set.Icc 0 1) x := by
  let f : ℝ → ℝ := fun x ↦ lam * u x + mooreNehariWeight h x * superlinearPow p (u x)
  have hf_int : IntervalIntegrable f volume 0 1 :=
    IsMooreNehariSol.intervalIntegrable_rhs hp hu.contDiffOn.continuousOn
  obtain ⟨vg, hvg_c1, hvg_eq⟩ := exists_contDiff_eqOn_Icc hv
  have hdvg_eq : EqOn (deriv vg) (derivWithin v (Set.Icc 0 1)) (Set.Icc 0 1) := fun x hx ↦ by
    rw [← (hvg_c1.differentiable one_ne_zero x).hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one x hx)]
    exact derivWithin_congr hvg_eq (hvg_eq hx)
  have h_ibp := TauCeti.intervalIntegral.integral_deriv_smul_primitive_eq_sub_of_le
    zero_le_one hvg_c1 hf_int
  simp only [smul_eq_mul] at h_ibp
  have hvg1 : vg 1 = 0 := by rw [hvg_eq ⟨zero_le_one, le_rfl⟩, hv1]
  have hvg0 : vg 0 = 0 := by rw [hvg_eq zero_mem_Icc01, hv0]
  rw [hvg1, zero_mul, zero_sub] at h_ibp
  have h_lhs : ∫ x in (0 : ℝ)..1, f x * v x = ∫ x in (0 : ℝ)..1, vg x * f x :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [uIcc_of_le zero_le_one] at hx
      rw [hvg_eq hx, mul_comm]
  have h_rhs : ∫ x in (0 : ℝ)..1, derivWithin u (Set.Icc 0 1) x * derivWithin v (Set.Icc 0 1) x =
      ∫ x in (0 : ℝ)..1, deriv vg x * (-∫ t in (0 : ℝ)..x, f t) := by
    have hdu0 : (∫ x in (0 : ℝ)..1, deriv vg x * derivWithin u (Set.Icc 0 1) 0) = 0 := by
      rw [intervalIntegral.integral_mul_const,
        intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ hvg_c1.differentiable one_ne_zero x)
          ((hvg_c1.continuous_deriv le_rfl).intervalIntegrable 0 1), hvg1, hvg0, sub_self, zero_mul]
    have hdu_c : ContinuousOn (derivWithin u (Set.Icc 0 1)) (Set.Icc 0 1) :=
      ContDiffOn.continuousOn_derivWithin hu.contDiffOn (uniqueDiffOn_Icc zero_lt_one) le_rfl
    have h1 : IntervalIntegrable (fun x ↦ deriv vg x * derivWithin u (Set.Icc 0 1) x) volume 0 1 :=
      ((hvg_c1.continuous_deriv le_rfl).continuousOn.mul hdu_c).mono (by simp) |>.intervalIntegrable
    have h2 : IntervalIntegrable (fun x ↦ deriv vg x * derivWithin u (Set.Icc 0 1) 0) volume 0 1 :=
      ((hvg_c1.continuous_deriv le_rfl).mul_const _).intervalIntegrable 0 1
    have h_eq1 : ∫ x in (0 : ℝ)..1, derivWithin u (Set.Icc 0 1) x * derivWithin v (Set.Icc 0 1) x =
        ∫ x in (0 : ℝ)..1, deriv vg x * derivWithin u (Set.Icc 0 1) x :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le zero_le_one] at hx
        rw [hdvg_eq hx, mul_comm]
    have h_eq2 : ∫ x in (0 : ℝ)..1, deriv vg x * (-∫ t in (0 : ℝ)..x, f t) =
        ∫ x in (0 : ℝ)..1, (deriv vg x * derivWithin u (Set.Icc 0 1) x -
          deriv vg x * derivWithin u (Set.Icc 0 1) 0) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le zero_le_one] at hx
        rw [← hu.derivWithin_sub hx]; ring
    rw [h_eq1, h_eq2, intervalIntegral.integral_sub h1 h2, hdu0, sub_zero]
  rw [h_lhs, h_rhs]
  have hneg : ∫ x in (0 : ℝ)..1, deriv vg x * (-∫ t in (0 : ℝ)..x, f t) =
      -(∫ x in (0 : ℝ)..1, deriv vg x * ∫ t in (0 : ℝ)..x, f t) := by
    have : (fun x ↦ deriv vg x * (-∫ t in (0 : ℝ)..x, f t)) =
        fun x ↦ -(deriv vg x * ∫ t in (0 : ℝ)..x, f t) := funext fun _ ↦ by ring
    rw [this, intervalIntegral.integral_neg]
  rw [hneg, h_ibp, neg_neg]

/-- **Spectral identity against `sin (π x)`**: for any `IsMooreNehariSol p lam h u`,
`(π² - λ) ∫₀¹ u(x) sin(π x) dx = ∫₀¹ a_h(x) superlinearPow p (u(x)) sin(π x) dx`. -/
theorem integral_mooreNehariWeight_wronskian_eq_zero {p lam h : ℝ} (hp : 1 ≤ p) {u : ℝ → ℝ}
    (hu : IsMooreNehariSol p lam h u) :
    (Real.pi ^ 2 - lam) * ∫ x in (0 : ℝ)..1, u x * Real.sin (Real.pi * x) =
      ∫ x in (0 : ℝ)..1,
        mooreNehariWeight h x * superlinearPow p (u x) * Real.sin (Real.pi * x) := by
  let v : ℝ → ℝ := fun x ↦ Real.sin (Real.pi * x)
  have hv_cinf : ContDiff ℝ 1 v := Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hibp := integral_rhs_mul_eq_integral_derivWithin_mul hp hu hv_cinf.contDiffOn
    (by simp [v]) (by simp [v])
  have hdv : ∀ x, deriv v x = Real.pi * Real.cos (Real.pi * x) := fun x ↦ by
    have h := (Real.hasDerivAt_sin (Real.pi * x)).comp x ((hasDerivAt_id x).const_mul Real.pi)
    change HasDerivAt v (Real.cos (Real.pi * x) * (Real.pi * 1)) x at h
    rw [h.deriv]; ring
  have hddv : ∀ x, HasDerivAt (deriv v) (-(Real.pi ^ 2 * v x)) x := fun x ↦ by
    have heq : deriv v = fun t ↦ Real.pi * Real.cos (Real.pi * t) := funext hdv
    rw [heq]
    have h := ((Real.hasDerivAt_cos (Real.pi * x)).comp x
      ((hasDerivAt_id x).const_mul Real.pi)).const_mul Real.pi
    refine h.congr_deriv ?_
    simp only [v]; ring
  let dv : ℝ → ℝ := deriv v
  have hdv_c1 : ContDiff ℝ 1 dv := by
    have heq : dv = fun t ↦ Real.pi * Real.cos (Real.pi * t) := funext hdv
    rw [heq]
    exact contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  obtain ⟨ug, hug_c1, hug_eq⟩ := exists_contDiff_eqOn_Icc hu.contDiffOn
  have hug0 : ug 0 = 0 := by rw [hug_eq zero_mem_Icc01, hu.eq_zero_left]
  have hug1 : ug 1 = 0 := by rw [hug_eq ⟨zero_le_one, le_rfl⟩, hu.eq_zero_right]
  have h_ibp2 : ∫ x in (0 : ℝ)..1, derivWithin u (Set.Icc 0 1) x * derivWithin v (Set.Icc 0 1) x =
      Real.pi ^ 2 * ∫ x in (0 : ℝ)..1, u x * v x := by
    have hdug_eq : EqOn (deriv ug) (derivWithin u (Set.Icc 0 1)) (Set.Icc 0 1) := fun x hx ↦ by
      rw [← (hug_c1.differentiable one_ne_zero x).hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc zero_lt_one x hx)]
      exact derivWithin_congr hug_eq (hug_eq hx)
    have hdv_eq : EqOn dv (derivWithin v (Set.Icc 0 1)) (Set.Icc 0 1) := fun x hx ↦
      ((hv_cinf.differentiable one_ne_zero x).hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc zero_lt_one x hx)).symm
    have heq_lhs :
        ∫ x in (0 : ℝ)..1, derivWithin u (Set.Icc 0 1) x * derivWithin v (Set.Icc 0 1) x =
        ∫ x in (0 : ℝ)..1, deriv ug x * dv x :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le zero_le_one] at hx
        rw [hdug_eq hx, hdv_eq hx]
    have heq_mul : ∫ x in (0 : ℝ)..1, (deriv ug x * dv x + ug x * deriv dv x) = 0 := by
      have hprod : ∀ x, HasDerivAt (fun t ↦ ug t * dv t)
          (deriv ug x * dv x + ug x * deriv dv x) x := fun x ↦
        (hug_c1.differentiable one_ne_zero x).hasDerivAt.mul
          (hdv_c1.differentiable one_ne_zero x).hasDerivAt
      have hint_p : IntervalIntegrable (fun x ↦ deriv ug x * dv x + ug x * deriv dv x)
          volume 0 1 :=
        (((hug_c1.continuous_deriv le_rfl).mul hdv_c1.continuous).add
          (hug_c1.continuous.mul (hdv_c1.continuous_deriv le_rfl))).intervalIntegrable 0 1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hprod x) hint_p,
        hug1, hug0, zero_mul, zero_mul, sub_zero]
    have h1 : IntervalIntegrable (fun x ↦ deriv ug x * dv x) volume 0 1 :=
      ((hug_c1.continuous_deriv le_rfl).mul hdv_c1.continuous).intervalIntegrable 0 1
    have h2 : IntervalIntegrable (fun x ↦ ug x * deriv dv x) volume 0 1 :=
      (hug_c1.continuous.mul (hdv_c1.continuous_deriv le_rfl)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add h1 h2] at heq_mul
    have h_ddv : ∫ x in (0 : ℝ)..1, ug x * deriv dv x =
        -(Real.pi ^ 2 * ∫ x in (0 : ℝ)..1, u x * v x) := by
      have hcongr : EqOn (fun x ↦ ug x * deriv dv x) (fun x ↦ -(Real.pi ^ 2 * (u x * v x)))
          (uIcc 0 1) := fun x hx ↦ by
        rw [uIcc_of_le zero_le_one] at hx
        dsimp only
        rw [(hddv x).deriv, hug_eq hx]; ring
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_neg,
        intervalIntegral.integral_const_mul]
    rw [heq_lhs]
    linarith
  have h1 : IntervalIntegrable (fun x ↦ lam * u x * v x) volume 0 1 :=
    ((continuousOn_const.mul hu.contDiffOn.continuousOn).mul
      hv_cinf.continuous.continuousOn).mono (by simp) |>.intervalIntegrable
  have h2 : IntervalIntegrable (fun x ↦ mooreNehariWeight h x * superlinearPow p (u x) * v x)
      volume 0 1 := by
    have hs : IntervalIntegrable (fun x ↦ superlinearPow p (u x) * v x) volume 0 1 :=
      (((continuous_superlinearPow hp).comp_continuousOn hu.contDiffOn.continuousOn).mul
        hv_cinf.continuous.continuousOn).mono (by simp) |>.intervalIntegrable
    have hmul := intervalIntegrable_mooreNehariWeight_mul (h := h) hs
    have heq : (fun y ↦ mooreNehariWeight h y * (superlinearPow p (u y) * v y)) =
        fun y ↦ mooreNehariWeight h y * superlinearPow p (u y) * v y := funext fun _ ↦ by ring
    rwa [heq] at hmul
  have hsplit :
      ∫ x in (0 : ℝ)..1, (lam * u x + mooreNehariWeight h x * superlinearPow p (u x)) * v x =
      lam * (∫ x in (0 : ℝ)..1, u x * v x) +
        ∫ x in (0 : ℝ)..1, mooreNehariWeight h x * superlinearPow p (u x) * v x := by
    have heq : (fun x ↦ (lam * u x + mooreNehariWeight h x * superlinearPow p (u x)) * v x) =
        fun x ↦ lam * u x * v x + mooreNehariWeight h x * superlinearPow p (u x) * v x :=
      funext fun _ ↦ by ring
    have heq2 : (fun x ↦ lam * u x * v x) = fun x ↦ lam * (u x * v x) := funext fun _ ↦ by ring
    rw [heq, intervalIntegral.integral_add h1 h2, heq2, intervalIntegral.integral_const_mul]
  rw [hibp, h_ibp2] at hsplit
  linarith

/-- **No-positive-solution lemma above `π²`**: if `p > 1`, `h ∈ [0, 1)`, and `u` is a positive
solution of `(1.1)`, then `lam < π²`. -/
theorem lt_pi_sq_of_isPosMooreNehariSol {p lam h : ℝ} (hp : 1 < p) (hh : h ∈ Set.Ico (0 : ℝ) 1)
    {u : ℝ → ℝ} (hu : IsPosMooreNehariSol p lam h u) : lam < Real.pi ^ 2 := by
  have hstr := (isPosMooreNehariSol_iff_strong hp).mp hu
  have h_id := integral_mooreNehariWeight_wronskian_eq_zero hp.le hu.isSol
  have h_sin_pos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < Real.sin (Real.pi * x) := fun x hx ↦
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1) (by nlinarith [Real.pi_pos, hx.2])
  have h_uv_pos : 0 < ∫ x in (0 : ℝ)..1, u x * Real.sin (Real.pi * x) := by
    refine intervalIntegral.integral_pos zero_lt_one ?_ ?_ ?_
    · exact (hu.isSol.contDiffOn.continuousOn.mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn).mono
        (by simp)
    · intro x hx
      rcases eq_or_lt_of_le hx.1.le with hx0 | _
      · simp [← hx0]
      · exact mul_nonneg (hu.nonneg (Ioc_subset_Icc_self hx)) (Real.sin_nonneg_of_nonneg_of_le_pi
          (mul_nonneg Real.pi_pos.le hx.1.le) (by nlinarith [Real.pi_pos, hx.2]))
    · exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩,
        mul_pos (hstr.2.1 (1 / 2) ⟨by norm_num, by norm_num⟩)
        (h_sin_pos (1 / 2) ⟨by norm_num, by norm_num⟩)⟩
  have h_nl_pos : 0 < ∫ x in (0 : ℝ)..1,
      mooreNehariWeight h x * superlinearPow p (u x) * Real.sin (Real.pi * x) := by
    have ha_pos : 0 < (1 - h) / 2 := by linarith [hh.2]
    have ha_lt1 : (1 - h) / 2 < 1 := by linarith [hh.1]
    have h_part1_pos : 0 < ∫ x in (0 : ℝ)..((1 - h) / 2),
        mooreNehariWeight h x * superlinearPow p (u x) * Real.sin (Real.pi * x) := by
      have hc : ContinuousOn
          (fun x ↦ mooreNehariWeight h x * superlinearPow p (u x) * Real.sin (Real.pi * x))
          (Set.Icc 0 ((1 - h) / 2)) := by
        have heq : EqOn
            (fun x ↦ mooreNehariWeight h x * superlinearPow p (u x) * Real.sin (Real.pi * x))
            (fun x ↦ superlinearPow p (u x) * Real.sin (Real.pi * x))
            (Set.Icc 0 ((1 - h) / 2)) := fun x hx ↦ by
          simp [mooreNehariWeight_of_mem_left hx]
        refine (((continuous_superlinearPow hp.le).comp_continuousOn
          (hu.isSol.contDiffOn.continuousOn.mono (Icc_subset_Icc_right ha_lt1.le))).mul
          (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn).congr heq
      refine intervalIntegral.integral_pos ha_pos (hc.mono (by simp)) ?_ ?_
      · intro x hx
        have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.trans ha_lt1.le⟩
        exact mul_nonneg (mul_nonneg (mooreNehariWeight_nonneg h x)
          (by rw [superlinearPow_of_nonneg hp (hu.nonneg hx01)]
              exact Real.rpow_nonneg (hu.nonneg hx01) p))
          (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hx.1.le)
            (by nlinarith [Real.pi_pos, hx01.2]))
      · let x₀ : ℝ := (1 - h) / 4
        have hx₀ : x₀ ∈ Set.Ioo (0 : ℝ) ((1 - h) / 2) :=
          ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
        have hx₀01 : x₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx₀.1, hx₀.2.trans ha_lt1⟩
        refine ⟨x₀, Ioo_subset_Icc_self hx₀, ?_⟩
        rw [mooreNehariWeight_of_mem_left (Ioo_subset_Icc_self hx₀), one_mul,
          superlinearPow_of_nonneg hp (hu.nonneg (Ioo_subset_Icc_self hx₀01))]
        exact mul_pos (Real.rpow_pos_of_pos (hstr.2.1 x₀ hx₀01) p) (h_sin_pos x₀ hx₀01)
    have h_part2 : 0 ≤ ∫ x in ((1 - h) / 2)..1,
        mooreNehariWeight h x * superlinearPow p (u x) * Real.sin (Real.pi * x) := by
      refine intervalIntegral.integral_nonneg ha_lt1.le fun x hx ↦ ?_
      have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨ha_pos.le.trans hx.1, hx.2⟩
      exact mul_nonneg (mul_nonneg (mooreNehariWeight_nonneg h x)
        (by rw [superlinearPow_of_nonneg hp (hu.nonneg hx01)]
            exact Real.rpow_nonneg (hu.nonneg hx01) p))
        (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hx01.1)
          (by nlinarith [Real.pi_pos, hx.2]))
    have hs : IntervalIntegrable (fun x ↦ superlinearPow p (u x) * Real.sin (Real.pi * x))
        volume 0 1 :=
      ((((continuous_superlinearPow hp.le).comp_continuousOn hu.isSol.contDiffOn.continuousOn).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn).mono
        (by simp)).intervalIntegrable
    have h_int : IntervalIntegrable
        (fun x ↦ mooreNehariWeight h x * superlinearPow p (u x) * Real.sin (Real.pi * x))
        volume 0 1 := by
      have hmul := intervalIntegrable_mooreNehariWeight_mul (h := h) hs
      have heq : (fun y ↦ mooreNehariWeight h y *
          (superlinearPow p (u y) * Real.sin (Real.pi * y))) =
          fun y ↦ mooreNehariWeight h y * superlinearPow p (u y) * Real.sin (Real.pi * y) :=
        funext fun _ ↦ by ring
      rwa [heq] at hmul
    have ha_mem : (1 - h) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨ha_pos.le, ha_lt1.le⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (h_int.mono_set (uIcc_subset_Icc (by simp) (by simpa using ha_mem)))
      (h_int.mono_set (uIcc_subset_Icc (by simpa using ha_mem) (by simp)))]
    linarith
  have hprod_pos : 0 < (Real.pi ^ 2 - lam) * ∫ x in (0 : ℝ)..1, u x * Real.sin (Real.pi * x) := by
    linarith
  have hdiff_pos : 0 < Real.pi ^ 2 - lam :=
    (mul_pos_iff_of_pos_right h_uv_pos).mp hprod_pos
  linarith

lemma integral_mooreNehariWeight_one_zero {f : ℝ → ℝ} {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (g : ℝ → ℝ) :
    ∫ y in (0 : ℝ)..x, (y - x) * (f y + mooreNehariWeight 1 y * g y) =
      ∫ y in (0 : ℝ)..x, (y - x) * f y := by
  refine intervalIntegral.integral_congr_ae ?_
  rw [MeasureTheory.ae_iff]
  have hsub : {y | ¬(y ∈ uIoc 0 x → (y - x) * (f y + mooreNehariWeight 1 y * g y) =
      (y - x) * f y)} ⊆ ({0, 1} : Set ℝ) := by
    intro y hy
    simp only [mem_ofPred_eq, not_forall, mem_uIoc] at hy
    obtain ⟨hyI, hne⟩ := hy
    have hy01 : y ∈ Set.Icc (0 : ℝ) 1 := by
      rcases hyI with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1.le, h2.trans hx.2⟩
      · exact ⟨hx.1.trans h1.le, h2.trans zero_le_one⟩
    by_contra hnot
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot
    have hy_oo : y ∈ Set.Ioo ((1 - (1 : ℝ)) / 2) ((1 + 1) / 2) :=
      ⟨by linarith [lt_of_le_of_ne hy01.1 (Ne.symm hnot.1)],
        by linarith [lt_of_le_of_ne hy01.2 hnot.2]⟩
    apply hne
    rw [mooreNehariWeight_of_mem_mid hy_oo]
    ring
  exact measure_mono_null hsub
    ((Set.Finite.measure_zero (by simp : ({0, 1} : Set ℝ).Finite) volume))

lemma integral_mooreNehariWeight_one_mul_zero (F : ℝ → ℝ) :
    ∫ x in (0 : ℝ)..1, mooreNehariWeight 1 x * F x = 0 := by
  have hae : ∀ᵐ x ∂volume.restrict (Ioc 0 1), mooreNehariWeight 1 x * F x = 0 := by
    rw [MeasureTheory.ae_iff]
    have hsub : {x | ¬mooreNehariWeight 1 x * F x = 0} ∩ Ioc 0 1 ⊆ {1} := by
      rintro x ⟨hxne, hxI⟩
      by_contra h1
      have hx_oo : x ∈ Set.Ioo ((1 - (1 : ℝ)) / 2) ((1 + 1) / 2) :=
        ⟨by linarith [hxI.1], by linarith [lt_of_le_of_ne hxI.2 h1]⟩
      apply hxne
      rw [mooreNehariWeight_of_mem_mid hx_oo, zero_mul]
    have hm : volume (({x | ¬mooreNehariWeight 1 x * F x = 0} ∩ Ioc 0 1) : Set ℝ) = 0 :=
      measure_mono_null hsub (by simp)
    simpa [Measure.restrict_apply'] using hm
  rw [intervalIntegral.integral_of_le zero_le_one]
  exact integral_eq_zero_of_ae hae

lemma integral_mooreNehariWeight_one_add_eq {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (A B : ℝ → ℝ) :
    ∫ t in (0 : ℝ)..x, -(A t) =
      ∫ t in (0 : ℝ)..x, -(A t + mooreNehariWeight 1 t * B t) := by
  refine intervalIntegral.integral_congr_ae ?_
  rw [MeasureTheory.ae_iff]
  have hsub : {t | ¬(t ∈ uIoc 0 x → -(A t) = -(A t + mooreNehariWeight 1 t * B t))} ⊆ {0, 1} := by
    intro t ht
    simp only [mem_ofPred_eq, not_forall, mem_uIoc] at ht
    obtain ⟨htI, hne⟩ := ht
    have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := by
      rcases htI with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1.le, h2.trans hx.2⟩
      · exact ⟨hx.1.trans h1.le, h2.trans zero_le_one⟩
    by_contra hnot
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot
    have ht_oo : t ∈ Set.Ioo ((1 - (1 : ℝ)) / 2) ((1 + 1) / 2) :=
      ⟨by linarith [lt_of_le_of_ne ht01.1 (Ne.symm hnot.1)],
        by linarith [lt_of_le_of_ne ht01.2 hnot.2]⟩
    apply hne
    rw [mooreNehariWeight_of_mem_mid ht_oo]
    ring
  exact measure_mono_null hsub
    (Set.Finite.measure_zero (by simp : ({0, 1} : Set ℝ).Finite) volume)

lemma integral_pos_mul_sin_pi {p lam h : ℝ} (hp : 1 < p) {u : ℝ → ℝ}
    (hu : IsPosMooreNehariSol p lam h u) :
    0 < ∫ x in (0 : ℝ)..1, u x * Real.sin (Real.pi * x) := by
  have hstr := (isPosMooreNehariSol_iff_strong hp).mp hu
  refine intervalIntegral.integral_pos zero_lt_one ?_ ?_ ?_
  · exact (hu.isSol.contDiffOn.continuousOn.mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn).mono
      (by simp)
  · intro x hx
    rcases eq_or_lt_of_le hx.1.le with hx0 | _
    · simp [← hx0]
    · exact mul_nonneg (hu.nonneg (Ioc_subset_Icc_self hx)) (Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg Real.pi_pos.le hx.1.le) (by nlinarith [Real.pi_pos, hx.2]))
  · exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩,
      mul_pos (hstr.2.1 (1 / 2) ⟨by norm_num, by norm_num⟩)
        (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos]))⟩

/-- Contradiction helper: no nonnegative nontrivial solution of `-ψ'' = λ ψ` on `(0, 1)` with
`ψ(0) = ψ(1) = 0` exists when `λ < π²`. -/
theorem not_forall_lt_of_linear_dirichletGreen01 {lam : ℝ} (hlam : lam < Real.pi ^ 2)
    {ψ : ℝ → ℝ} (hψ_c : ContinuousOn ψ (Set.Icc 0 1))
    (hψ_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ψ x)
    (hψ_pos : ∃ x ∈ Set.Icc (0 : ℝ) 1, 0 < ψ x)
    (hψ_eq : ∀ x ∈ Set.Icc (0 : ℝ) 1, ψ x = dirichletGreen01 (fun y ↦ lam * ψ y) x) :
    False := by
  have hsol : IsMooreNehariSol 2 lam 1 ψ := by
    rw [isMooreNehariSol_iff_dirichletGreen01 (by norm_num)]
    refine ⟨hψ_c, fun x hx ↦ ?_⟩
    rw [hψ_eq x hx, dirichletGreen01_def, dirichletGreen01_def,
      integral_mooreNehariWeight_one_zero hx,
      integral_mooreNehariWeight_one_zero ⟨zero_le_one, le_rfl⟩]
  have h_id := integral_mooreNehariWeight_wronskian_eq_zero (by norm_num) hsol
  have hrhs_zero : ∫ x in (0 : ℝ)..1,
      mooreNehariWeight 1 x * superlinearPow 2 (ψ x) * Real.sin (Real.pi * x) = 0 := by
    have heq : (fun x ↦ mooreNehariWeight 1 x * superlinearPow 2 (ψ x) * Real.sin (Real.pi * x)) =
        fun x ↦ mooreNehariWeight 1 x * (superlinearPow 2 (ψ x) * Real.sin (Real.pi * x)) :=
      funext fun _ ↦ by ring
    rw [heq, integral_mooreNehariWeight_one_mul_zero]
  rw [hrhs_zero] at h_id
  have h_uv_pos := integral_pos_mul_sin_pi (by norm_num) ⟨hsol, hψ_nn, hψ_pos⟩
  have hdiff_ne : Real.pi ^ 2 - lam ≠ 0 := by linarith
  rcases mul_eq_zero.mp h_id with h0 | h0
  · exact hdiff_ne h0
  · linarith


/-- Reflection symmetry predicate `u(1 - x) = u(x)` for `x ∈ [0, 1]`. -/
def IsSymmetricIcc01 (u : ℝ → ℝ) : Prop :=
  ∀ x ∈ Set.Icc (0 : ℝ) 1, u (1 - x) = u x

theorem isSymmetricIcc01_def (u : ℝ → ℝ) :
    IsSymmetricIcc01 u = (∀ x ∈ Set.Icc (0 : ℝ) 1, u (1 - x) = u x) := rfl

@[simp, grind =]
theorem isSymmetricIcc01_iff {u : ℝ → ℝ} :
    IsSymmetricIcc01 u ↔ ∀ x ∈ Set.Icc (0 : ℝ) 1, u (1 - x) = u x := Iff.rfl

/-- Symmetric positive solution predicate for `(1.1)`. -/
def IsSymmPosMooreNehariSol (p lam h : ℝ) (u : ℝ → ℝ) : Prop :=
  IsPosMooreNehariSol p lam h u ∧ IsSymmetricIcc01 u

theorem isSymmPosMooreNehariSol_def (p lam h : ℝ) (u : ℝ → ℝ) :
    IsSymmPosMooreNehariSol p lam h u =
      (IsPosMooreNehariSol p lam h u ∧ IsSymmetricIcc01 u) := rfl

@[simp, grind =]
theorem isSymmPosMooreNehariSol_iff {p lam h : ℝ} {u : ℝ → ℝ} :
    IsSymmPosMooreNehariSol p lam h u ↔ IsPosMooreNehariSol p lam h u ∧ IsSymmetricIcc01 u :=
  Iff.rfl

/-- Asymmetric positive solution predicate for `(1.1)`. -/
def IsAsymmPosMooreNehariSol (p lam h : ℝ) (u : ℝ → ℝ) : Prop :=
  IsPosMooreNehariSol p lam h u ∧ ¬IsSymmetricIcc01 u

theorem isAsymmPosMooreNehariSol_def (p lam h : ℝ) (u : ℝ → ℝ) :
    IsAsymmPosMooreNehariSol p lam h u =
      (IsPosMooreNehariSol p lam h u ∧ ¬IsSymmetricIcc01 u) := rfl

@[simp, grind =]
theorem isAsymmPosMooreNehariSol_iff {p lam h : ℝ} {u : ℝ → ℝ} :
    IsAsymmPosMooreNehariSol p lam h u ↔ IsPosMooreNehariSol p lam h u ∧ ¬IsSymmetricIcc01 u :=
  Iff.rfl

/-- Bundle-level positive solution predicate on `C([0, 1], ℝ)`. -/
def IsPosMooreNehariSolC0 (p lam h : ℝ) (u : C(Set.Icc (0 : ℝ) 1, ℝ)) : Prop :=
  IsPosMooreNehariSol p lam h (fun x ↦ u (Set.projIcc 0 1 zero_le_one x))

theorem isPosMooreNehariSolC0_def (p lam h : ℝ) (u : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    IsPosMooreNehariSolC0 p lam h u =
      IsPosMooreNehariSol p lam h (fun x ↦ u (Set.projIcc 0 1 zero_le_one x)) := rfl

/-- Bundle-level symmetric positive solution predicate on `C([0, 1], ℝ)`. -/
def IsSymmPosMooreNehariSolC0 (p lam h : ℝ) (u : C(Set.Icc (0 : ℝ) 1, ℝ)) : Prop :=
  IsSymmPosMooreNehariSol p lam h (fun x ↦ u (Set.projIcc 0 1 zero_le_one x))

theorem isSymmPosMooreNehariSolC0_def (p lam h : ℝ) (u : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    IsSymmPosMooreNehariSolC0 p lam h u =
      IsSymmPosMooreNehariSol p lam h (fun x ↦ u (Set.projIcc 0 1 zero_le_one x)) := rfl


end PositivityAndSpectral

end Papers.arxiv_2505_00431
