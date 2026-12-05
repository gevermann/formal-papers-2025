module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu. Sachkov, "Families of Lorentzian
   problems on the Heisenberg group", arXiv:2511.19140, https://arxiv.org/abs/2511.19140.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.Arcosh
public import PaperLib.Topology.Covering.ProperHomeomorph
public import Papers.arxiv_2511_19140.FirstExtremals

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.Analysis.Calculus.InverseFunctionTheorem

/-!
# Global Diffeomorphism `N → D₊` for the First Lorentzian Family (Proposition 4)

Formalization of Section 2.5 (`Proposition 4`, `prop:diff`) of
`lor_heis2.tex` (`arXiv:2511.19140`):

- Forward inclusion `firstExpTau_mapsTo_posTarget` (`Exp(N) ⊆ D₊`),
- Properness `isProperMap_firstExpTau` of `firstExpTauRestrict hε : firstExpDomain →
  firstExpPosTarget ε`,
- Global homeomorphism `firstExpHomeomorph` via Ho's proper local homeomorphism theorem
  (`IsLocalHomeomorph.toHomeomorphOfIsProperMap`),
- Bijectivity `firstExpTau_bijective_posTarget`, and
- Real-analytic (`ContDiffOn ℝ ω`) regularity `contDiffOn_firstExpTau_domain` and
  `contDiffOn_firstExpHomeomorph_symm` of both the forward exponential map and its inverse.

## Source correspondence

- `lor_heis2.tex` (`arXiv:2511.19140`, Section 2.5, Proposition 4).

## Formalization Notes

- In `lor_heis2.tex` (Section 2.5, line 370), the proof of `Exp(N) ⊂ D_+` writes
  `Exp(N) ∩ ∂D ≠ 0` for the contradiction hypothesis `Exp(N) ∩ ∂D ≠ ∅`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff

noncomputable section

namespace Papers.arxiv_2511_19140

/-- Domain `N = {(θ, φ, τ) | θ > 0, φ ∈ (0, π), τ > 0}` of the exponential mapping in
`lor_heis2.tex` (Section 2.5). -/
def firstExpDomain : Set HeisVec :=
  {p | 0 < p.1 ∧ p.2.1 ∈ Ioo 0 Real.pi ∧ 0 < p.2.2}

/-- Target domain `D_+` in `lor_heis2.tex` (Section 2.5):
`{(x, y, z) ∈ M | |y| < x, 0 < z < (ε² / 2) (sinh τ + τ), τ = arcosh((x² - y²) / (2 ε²) + 1)}`. -/
def firstExpPosTarget (ε : ℝ) : Set HeisVec :=
  {q | |q.2.1| < q.1 ∧ 0 < q.2.2 ∧
    q.2.2 < (ε ^ 2 / 2) *
      (Real.sinh (Real.arcosh ((q.1 ^ 2 - q.2.1 ^ 2) / (2 * ε ^ 2) + 1)) +
        Real.arcosh ((q.1 ^ 2 - q.2.1 ^ 2) / (2 * ε ^ 2) + 1))}

@[simp] lemma mem_firstExpDomain_iff {p : HeisVec} :
    p ∈ firstExpDomain ↔ 0 < p.1 ∧ p.2.1 ∈ Ioo 0 Real.pi ∧ 0 < p.2.2 := by
  unfold firstExpDomain; rfl

@[simp] lemma mem_firstExpPosTarget_iff {ε : ℝ} {q : HeisVec} :
    q ∈ firstExpPosTarget ε ↔ |q.2.1| < q.1 ∧ 0 < q.2.2 ∧
      q.2.2 < (ε ^ 2 / 2) *
        (Real.sinh (Real.arcosh ((q.1 ^ 2 - q.2.1 ^ 2) / (2 * ε ^ 2) + 1)) +
          Real.arcosh ((q.1 ^ 2 - q.2.1 ^ 2) / (2 * ε ^ 2) + 1)) := by
  unfold firstExpPosTarget; rfl

private lemma firstExpDomain_b_pos {ν : HeisVec} (hν : ν ∈ firstExpDomain) :
    0 < Real.sinh ν.1 * Real.sin ν.2.1 :=
  mul_pos (Real.sinh_pos_iff.mpr hν.1) (Real.sin_pos_of_pos_of_lt_pi hν.2.1.1 hν.2.1.2)

private lemma firstExpTau_x_sq_sub_y_sq {ε θ φ τ : ℝ} (hε : ε ≠ 0)
    (hb : Real.sinh θ * Real.sin φ ≠ 0) :
    ((firstExpTau ε θ φ τ).1 ^ 2 - (firstExpTau ε θ φ τ).2.1 ^ 2) / (2 * ε ^ 2) =
      (1 + 1 / (Real.sinh θ * Real.sin φ) ^ 2) * (Real.cosh τ - 1) := by
  have hsh : Real.sinh θ ≠ 0 := left_ne_zero_of_mul hb
  have hsin : Real.sin φ ≠ 0 := right_ne_zero_of_mul hb
  have h1 : Real.cosh θ ^ 2 - Real.sinh θ ^ 2 * Real.cos φ ^ 2 =
      1 + Real.sinh θ ^ 2 * Real.sin φ ^ 2 := by
    linear_combination Real.cosh_sq_sub_sinh_sq θ -
      Real.sinh θ ^ 2 * Real.sin_sq_add_cos_sq φ
  have h2 : Real.sinh τ ^ 2 - (Real.cosh τ - 1) ^ 2 = 2 * (Real.cosh τ - 1) := by
    linear_combination -Real.cosh_sq_sub_sinh_sq τ
  rw [firstExpTau_eq hε hb]
  dsimp only
  field_simp [hε, hsh, hsin]
  linear_combination 2 * (Real.cosh τ - 1) * h1 +
    (Real.cosh θ ^ 2 - Real.sinh θ ^ 2 * Real.cos φ ^ 2) * h2

private lemma firstExpTau_x_add_y {ε θ φ τ : ℝ} (hε : ε ≠ 0)
    (hb : Real.sinh θ * Real.sin φ ≠ 0) :
    (firstExpTau ε θ φ τ).1 + (firstExpTau ε θ φ τ).2.1 =
      (ε / (Real.sinh θ * Real.sin φ)) * (Real.cosh θ + Real.sinh θ * Real.cos φ) *
        (Real.sinh τ + Real.cosh τ - 1) := by
  rw [firstExpTau_eq hε hb]; dsimp only; field_simp [hb]; ring

private lemma firstExpTau_x_sub_y {ε θ φ τ : ℝ} (hε : ε ≠ 0)
    (hb : Real.sinh θ * Real.sin φ ≠ 0) :
    (firstExpTau ε θ φ τ).1 - (firstExpTau ε θ φ τ).2.1 =
      (ε / (Real.sinh θ * Real.sin φ)) * (Real.cosh θ - Real.sinh θ * Real.cos φ) *
        (Real.sinh τ - Real.cosh τ + 1) := by
  rw [firstExpTau_eq hε hb]; dsimp only; field_simp [hb]; ring

private lemma sinh_sub_self_pos {τ : ℝ} (hτ : 0 < τ) : 0 < Real.sinh τ - τ := by
  let g : ℝ → ℝ := fun x ↦ Real.sinh x - x
  have hg_mono : StrictMonoOn g (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) (by dsimp [g]; fun_prop) fun x hx ↦ by
      rw [interior_Ici] at hx
      have hd : HasDerivAt g (Real.cosh x - 1) x := (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
      rw [hd.deriv]
      exact sub_pos.mpr (Real.one_lt_cosh.mpr hx.ne')
  have hg0 : g 0 = 0 := by simp [g]
  change 0 < g τ
  simpa [hg0] using hg_mono (by simp : (0 : ℝ) ∈ Ici 0) hτ.le hτ

private lemma sinh_sub_self_le_cosh_sub_one_mul {τ : ℝ} (hτ : 0 ≤ τ) :
    Real.sinh τ - τ ≤ (Real.cosh τ - 1) * τ := by
  let g : ℝ → ℝ := fun x ↦ (Real.cosh x - 1) * x - (Real.sinh x - x)
  have hg_mono : MonotoneOn g (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (by dsimp [g]; fun_prop)
      (by dsimp [g]; fun_prop) fun x hx ↦ by
        rw [interior_Ici] at hx
        have h1 : HasDerivAt (fun y ↦ (Real.cosh y - 1) * y)
            (Real.sinh x * x + (Real.cosh x - 1) * 1) x :=
          ((Real.hasDerivAt_cosh x).sub_const 1).mul (hasDerivAt_id x)
        have h2 : HasDerivAt (fun y ↦ Real.sinh y - y) (Real.cosh x - 1) x :=
          (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
        have hd : HasDerivAt g (x * Real.sinh x) x := (h1.sub h2).congr_deriv (by ring)
        rw [hd.deriv]; exact mul_nonneg hx.le (Real.sinh_pos_iff.mpr hx).le
  have hg0 : g 0 = 0 := by simp [g]
  have hle := hg_mono (by simp : (0 : ℝ) ∈ Ici 0) hτ hτ
  dsimp [g] at hle; linarith

private lemma sinh_sub_self_lt_cosh_sub_one {τ : ℝ} (hτ : 0 < τ) :
    Real.sinh τ - τ < Real.cosh τ - 1 := by
  let g : ℝ → ℝ := fun x ↦ (Real.cosh x - 1) - (Real.sinh x - x)
  have hg_mono : StrictMonoOn g (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) (by dsimp [g]; fun_prop) fun x hx ↦ by
      rw [interior_Ici] at hx
      have h1 : HasDerivAt (fun y ↦ Real.cosh y - 1) (Real.sinh x) x :=
        (Real.hasDerivAt_cosh x).sub_const 1
      have h2 : HasDerivAt (fun y ↦ Real.sinh y - y) (Real.cosh x - 1) x :=
        (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
      have hd : HasDerivAt g (Real.sinh x - Real.cosh x + 1) x := (h1.sub h2).congr_deriv (by ring)
      rw [hd.deriv, Real.sinh_eq, Real.cosh_eq]
      have := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx); linarith
  have hg0 : g 0 = 0 := by simp [g]
  have hlt := hg_mono (by simp : (0 : ℝ) ∈ Ici 0) hτ.le hτ
  dsimp [g] at hlt; linarith

private lemma sin_le_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x := by
  let g : ℝ → ℝ := fun t ↦ t - Real.sin t
  have hg : MonotoneOn g (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (by dsimp [g]; fun_prop)
      (by dsimp [g]; fun_prop) fun t _ ↦ by
        have hd : HasDerivAt g (1 - Real.cos t) t := (hasDerivAt_id t).sub (Real.hasDerivAt_sin t)
        rw [hd.deriv]; linarith [Real.cos_le_one t]
  have hle := hg (by simp : (0 : ℝ) ∈ Ici 0) hx hx
  dsimp [g] at hle; simp only [Real.sin_zero, sub_zero] at hle; linarith

private def posTargetUpper (ε x y : ℝ) : ℝ :=
  (ε ^ 2 / 2) *
    (Real.sinh (Real.arcosh ((x ^ 2 - y ^ 2) / (2 * ε ^ 2) + 1)) +
      Real.arcosh ((x ^ 2 - y ^ 2) / (2 * ε ^ 2) + 1))

private lemma posTargetUpper_pos {ε x y : ℝ} (hε : 0 < ε) (hxy : |y| < x) :
    0 < posTargetUpper ε x y := by
  have h1 : 0 < x - y := by linarith [(abs_lt.mp hxy).2]
  have h2 : 0 < x + y := by linarith [(abs_lt.mp hxy).1]
  have hquad : 1 < (x ^ 2 - y ^ 2) / (2 * ε ^ 2) + 1 := by
    have : 0 < (x ^ 2 - y ^ 2) / (2 * ε ^ 2) :=
      div_pos (by nlinarith) (mul_pos two_pos (sq_pos_of_pos hε))
    linarith
  have harc : 0 < Real.arcosh ((x ^ 2 - y ^ 2) / (2 * ε ^ 2) + 1) := Real.arcosh_pos hquad
  exact mul_pos (div_pos (sq_pos_of_pos hε) two_pos) (add_pos (Real.sinh_pos_iff.mpr harc) harc)

private lemma continuousOn_posTargetUpper (ε : ℝ) :
    ContinuousOn (fun q : HeisVec ↦ posTargetUpper ε q.1 q.2.1) {q : HeisVec | |q.2.1| < q.1} := by
  have harg_ge : ∀ q ∈ ({q : HeisVec | |q.2.1| < q.1}),
      1 ≤ (q.1 ^ 2 - q.2.1 ^ 2) / (2 * ε ^ 2) + 1 := by
    intro q hq
    dsimp only [mem_ofPred_eq] at hq
    have h1 : 0 < q.1 - q.2.1 := by linarith [(abs_lt.mp hq).2]
    have h2 : 0 < q.1 + q.2.1 := by linarith [(abs_lt.mp hq).1]
    have hnonneg : 0 ≤ (q.1 ^ 2 - q.2.1 ^ 2) / (2 * ε ^ 2) :=
      div_nonneg (by nlinarith) (mul_nonneg two_pos.le (sq_nonneg ε))
    linarith
  have harc : ContinuousOn
      (fun q : HeisVec ↦ Real.arcosh ((q.1 ^ 2 - q.2.1 ^ 2) / (2 * ε ^ 2) + 1))
      {q : HeisVec | |q.2.1| < q.1} :=
    Real.continuousOn_arcosh.comp (by fun_prop : Continuous fun q : HeisVec ↦ _).continuousOn
      harg_ge
  exact continuousOn_const.mul ((Real.continuous_sinh.comp_continuousOn harc).add harc)

/-- **Proposition 4(1) (`prop:diff`)**: for `0 < ε`, the exponential map sends `N` into `D_+`. -/
theorem firstExpTau_mapsTo_posTarget {ε : ℝ} (hε : 0 < ε) {ν : HeisVec} (hν : ν ∈ firstExpDomain) :
    firstExpTau ε ν.1 ν.2.1 ν.2.2 ∈ firstExpPosTarget ε := by
  obtain ⟨hθ, hφ, hτ⟩ := hν
  have hb_pos : 0 < Real.sinh ν.1 * Real.sin ν.2.1 := firstExpDomain_b_pos ⟨hθ, hφ, hτ⟩
  have hb_ne : Real.sinh ν.1 * Real.sin ν.2.1 ≠ 0 := hb_pos.ne'
  set q := firstExpTau ε ν.1 ν.2.1 ν.2.2
  have habs_y_lt_x : |q.2.1| < q.1 := by
    have hcosh_gt_sinh : Real.sinh ν.1 < Real.cosh ν.1 := by
      rw [Real.sinh_eq, Real.cosh_eq]; have := Real.exp_pos (-ν.1); linarith
    have hprod_lt : |Real.sinh ν.1 * Real.cos ν.2.1| < Real.cosh ν.1 := by
      rw [abs_mul, abs_of_pos (Real.sinh_pos_iff.mpr hθ)]
      calc Real.sinh ν.1 * |Real.cos ν.2.1|
          ≤ Real.sinh ν.1 * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one ν.2.1) (Real.sinh_pos_iff.mpr hθ).le
        _ < Real.cosh ν.1 := by linarith
    have hc1 : 0 < Real.cosh ν.1 + Real.sinh ν.1 * Real.cos ν.2.1 := by
      linarith [(abs_lt.mp hprod_lt).1]
    have hc2 : 0 < Real.cosh ν.1 - Real.sinh ν.1 * Real.cos ν.2.1 := by
      linarith [(abs_lt.mp hprod_lt).2]
    have ht1 : 0 < Real.sinh ν.2.2 + Real.cosh ν.2.2 - 1 := by
      rw [Real.sinh_eq, Real.cosh_eq]; have := Real.one_lt_exp_iff.mpr hτ; linarith
    have ht2 : 0 < Real.sinh ν.2.2 - Real.cosh ν.2.2 + 1 := by
      rw [Real.sinh_eq, Real.cosh_eq]
      have := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hτ); linarith
    have hadd : 0 < q.1 + q.2.1 := by
      dsimp only [q]; rw [firstExpTau_x_add_y hε.ne' hb_ne]
      exact mul_pos (mul_pos (div_pos hε hb_pos) hc1) ht1
    have hsub : 0 < q.1 - q.2.1 := by
      dsimp only [q]; rw [firstExpTau_x_sub_y hε.ne' hb_ne]
      exact mul_pos (mul_pos (div_pos hε hb_pos) hc2) ht2
    rw [abs_lt]; constructor <;> linarith
  have hz_pos : 0 < q.2.2 := by
    dsimp only [q]; rw [firstExpTau_eq hε.ne' hb_ne]; dsimp only
    have h1 : 0 < (ε ^ 2 / (2 * (Real.sinh ν.1 * Real.sin ν.2.1) ^ 2)) *
        (Real.sinh ν.2.2 - ν.2.2) :=
      mul_pos (div_pos (sq_pos_of_pos hε) (mul_pos two_pos (sq_pos_of_pos hb_pos)))
        (sinh_sub_self_pos hτ)
    have h2 : 0 < (ε ^ 2 / 2) * (Real.sinh ν.2.2 + ν.2.2) :=
      mul_pos (div_pos (sq_pos_of_pos hε) two_pos) (add_pos (Real.sinh_pos_iff.mpr hτ) hτ)
    linarith
  have hz_lt : q.2.2 < (ε ^ 2 / 2) *
      (Real.sinh (Real.arcosh ((q.1 ^ 2 - q.2.1 ^ 2) / (2 * ε ^ 2) + 1)) +
        Real.arcosh ((q.1 ^ 2 - q.2.1 ^ 2) / (2 * ε ^ 2) + 1)) := by
    set r₀ := 1 / (Real.sinh ν.1 * Real.sin ν.2.1) ^ 2
    have hr₀ : 0 < r₀ := one_div_pos.mpr (sq_pos_of_pos hb_pos)
    have hquad : (q.1 ^ 2 - q.2.1 ^ 2) / (2 * ε ^ 2) + 1 =
        Real.cosh ν.2.2 + r₀ * (Real.cosh ν.2.2 - 1) := by
      dsimp only [q]; rw [firstExpTau_x_sq_sub_y_sq hε.ne' hb_ne]; dsimp only [r₀]; ring
    have hz_rewrite : q.2.2 =
        (ε ^ 2 / 2) * (r₀ * (Real.sinh ν.2.2 - ν.2.2) + (Real.sinh ν.2.2 + ν.2.2)) := by
      dsimp only [q]; rw [firstExpTau_eq hε.ne' hb_ne]; dsimp only [r₀]; field_simp [hb_ne]
    rw [hquad, hz_rewrite]
    refine mul_lt_mul_of_pos_left ?_ (div_pos (sq_pos_of_pos hε) two_pos)
    let u : ℝ → ℝ := fun r ↦ Real.cosh ν.2.2 + r * (Real.cosh ν.2.2 - 1)
    let ψ : ℝ → ℝ := fun r ↦
      (Real.sinh (Real.arcosh (u r)) + Real.arcosh (u r)) -
        (r * (Real.sinh ν.2.2 - ν.2.2) + (Real.sinh ν.2.2 + ν.2.2))
    have hu_gt_one : ∀ r ∈ Ici (0 : ℝ), 1 < u r := fun r hr ↦ by
      have hcosh_gt : 1 < Real.cosh ν.2.2 := Real.one_lt_cosh.mpr hτ.ne'
      have := mul_nonneg hr (sub_pos.mpr hcosh_gt).le; dsimp [u]; linarith
    have hψ_mono : StrictMonoOn ψ (Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
      · have harc_cont : ContinuousOn (fun r ↦ Real.arcosh (u r)) (Ici 0) :=
          Real.continuousOn_arcosh.comp (by unfold u; fun_prop : Continuous u).continuousOn
            (fun r hr ↦ (hu_gt_one r hr).le)
        exact ((Real.continuous_sinh.comp_continuousOn harc_cont).add harc_cont).sub (by fun_prop)
      · intro r hr
        rw [interior_Ici] at hr
        have hur : 1 < u r := hu_gt_one r hr.le
        have hu_deriv : HasDerivAt u (Real.cosh ν.2.2 - 1) r := by
          simpa [u] using ((hasDerivAt_id r).mul_const (Real.cosh ν.2.2 - 1)).const_add
            (Real.cosh ν.2.2)
        have harc_deriv := hu_deriv.arcosh hur
        have hψ_deriv : HasDerivAt ψ
            ((Real.cosh (Real.arcosh (u r)) + 1) *
                ((√(u r ^ 2 - 1))⁻¹ * (Real.cosh ν.2.2 - 1)) -
              (Real.sinh ν.2.2 - ν.2.2)) r := by
          have h1 := HasDerivAt.comp (h₂ := Real.sinh) r
            (Real.hasDerivAt_sinh (Real.arcosh (u r))) harc_deriv
          have h2 : HasDerivAt (fun x ↦ x * (Real.sinh ν.2.2 - ν.2.2) +
              (Real.sinh ν.2.2 + ν.2.2)) (1 * (Real.sinh ν.2.2 - ν.2.2)) r :=
            ((hasDerivAt_id r).mul_const (Real.sinh ν.2.2 - ν.2.2)).add_const
              (Real.sinh ν.2.2 + ν.2.2)
          exact ((h1.add harc_deriv).sub h2).congr_deriv (by ring)
        rw [hψ_deriv.deriv, Real.cosh_arcosh hur.le]
        have hsqrt_pos : 0 < √(u r ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
        have hratio_gt_one : 1 < (u r + 1) / √(u r ^ 2 - 1) := by
          rw [one_lt_div hsqrt_pos]
          have hlt_sq : √(u r ^ 2 - 1) ^ 2 < (u r + 1) ^ 2 := by
            rw [Real.sq_sqrt (by nlinarith)]; nlinarith
          nlinarith [Real.sqrt_nonneg (u r ^ 2 - 1)]
        have hcosh_gt_one : 1 < Real.cosh ν.2.2 := Real.one_lt_cosh.mpr hτ.ne'
        have hprod_gt : Real.sinh ν.2.2 - ν.2.2 <
            ((u r + 1) / √(u r ^ 2 - 1)) * (Real.cosh ν.2.2 - 1) := by
          calc Real.sinh ν.2.2 - ν.2.2
              < Real.cosh ν.2.2 - 1 := sinh_sub_self_lt_cosh_sub_one hτ
            _ = 1 * (Real.cosh ν.2.2 - 1) := by ring
            _ < ((u r + 1) / √(u r ^ 2 - 1)) * (Real.cosh ν.2.2 - 1) :=
                mul_lt_mul_of_pos_right hratio_gt_one (by linarith)
        have hrew : (u r + 1) * ((√(u r ^ 2 - 1))⁻¹ * (Real.cosh ν.2.2 - 1)) =
            ((u r + 1) / √(u r ^ 2 - 1)) * (Real.cosh ν.2.2 - 1) := by ring
        linarith
    have hψ0 : ψ 0 = 0 := by
      dsimp [ψ, u]
      have hu0 : Real.cosh ν.2.2 + 0 * (Real.cosh ν.2.2 - 1) = Real.cosh ν.2.2 := by ring
      rw [hu0, Real.arcosh_cosh hτ.le]; ring
    have hψr := hψ_mono (by simp : (0 : ℝ) ∈ Ici 0) hr₀.le hr₀
    rw [hψ0] at hψr; dsimp [ψ] at hψr; linarith
  exact ⟨habs_y_lt_x, hz_pos, hz_lt⟩

/-- Restriction of `(θ, φ, τ) ↦ firstExpTau ε θ φ τ` to `firstExpDomain → firstExpPosTarget ε`
for `0 < ε`. -/
def firstExpTauRestrict {ε : ℝ} (hε : 0 < ε) (ν : firstExpDomain) : firstExpPosTarget ε :=
  ⟨firstExpTau ε ν.1.1 ν.1.2.1 ν.1.2.2, firstExpTau_mapsTo_posTarget hε ν.2⟩

/-- Pointwise evaluation of `firstExpTauRestrict`. -/
@[simp] lemma firstExpTauRestrict_apply {ε : ℝ} (hε : 0 < ε) (ν : firstExpDomain) :
    (firstExpTauRestrict hε ν : HeisVec) = firstExpTau ε ν.1.1 ν.1.2.1 ν.1.2.2 := by
  unfold firstExpTauRestrict; rfl

private lemma isOpen_firstExpDomain : IsOpen firstExpDomain := by
  unfold firstExpDomain
  have heq : {p : HeisVec | 0 < p.1 ∧ p.2.1 ∈ Ioo 0 Real.pi ∧ 0 < p.2.2} =
      {p : HeisVec | 0 < p.1} ∩ {p : HeisVec | p.2.1 ∈ Ioo 0 Real.pi} ∩
        {p : HeisVec | 0 < p.2.2} := by
    ext p; simp [and_assoc]
  rw [heq]
  exact ((isOpen_lt continuous_const continuous_fst).inter
    (isOpen_Ioo.preimage (continuous_fst.comp continuous_snd))).inter
    (isOpen_lt continuous_const (continuous_snd.comp continuous_snd))

private lemma isOpen_firstExpPosTarget {ε : ℝ} : IsOpen (firstExpPosTarget ε) := by
  unfold firstExpPosTarget
  let A : Set HeisVec := {q | |q.2.1| < q.1}
  have hA : IsOpen A :=
    isOpen_lt (continuous_abs.comp (continuous_fst.comp continuous_snd)) continuous_fst
  have hdiff_contOn : ContinuousOn (fun q : HeisVec ↦ posTargetUpper ε q.1 q.2.1 - q.2.2) A :=
    (continuousOn_posTargetUpper ε).sub (continuous_snd.comp continuous_snd).continuousOn
  have h3 : IsOpen (A ∩ (fun q : HeisVec ↦ posTargetUpper ε q.1 q.2.1 - q.2.2) ⁻¹' Ioi 0) :=
    (continuousOn_open_iff hA).1 hdiff_contOn (Ioi 0) isOpen_Ioi
  have heq :
      {q : HeisVec | |q.2.1| < q.1 ∧ 0 < q.2.2 ∧ q.2.2 < posTargetUpper ε q.1 q.2.1} =
        (A ∩ (fun q : HeisVec ↦ posTargetUpper ε q.1 q.2.1 - q.2.2) ⁻¹' Ioi 0) ∩
          {q : HeisVec | 0 < q.2.2} := by
    ext q; simp only [A, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioi, sub_pos]; tauto
  change IsOpen {q : HeisVec | |q.2.1| < q.1 ∧ 0 < q.2.2 ∧ q.2.2 < posTargetUpper ε q.1 q.2.1}
  rw [heq]
  exact h3.inter (isOpen_lt continuous_const (continuous_snd.comp continuous_snd))

private noncomputable def liftFirstExpDom (ν₀ : firstExpDomain) (p : HeisVec) : firstExpDomain := by
  classical
  exact if hp : p ∈ firstExpDomain then ⟨p, hp⟩ else ν₀

private lemma liftFirstExpDom_eq {ν₀ : firstExpDomain} {p : HeisVec} (hp : p ∈ firstExpDomain) :
    liftFirstExpDom ν₀ p = ⟨p, hp⟩ := by
  classical
  unfold liftFirstExpDom
  split_ifs; rfl

private lemma isLocalHomeomorph_firstExpTauRestrict {ε : ℝ} (hε : 0 < ε) :
    IsLocalHomeomorph (firstExpTauRestrict hε) := by
  refine IsLocalHomeomorph.mk (firstExpTauRestrict hε) fun ν ↦ ?_
  have hb : Real.sinh ν.1.1 * Real.sin ν.1.2.1 ≠ 0 := (firstExpDomain_b_pos ν.2).ne'
  obtain ⟨_, hstrict⟩ := contDiffAt_and_hasStrictFDerivAt_firstExpTau hε.ne' hb
  have hdet_ne : (jacMatrix3 (firstExpTauFDeriv ε ν.1.1 ν.1.2.1 ν.1.2.2)).det ≠ 0 := by
    rw [jacMatrix3_firstExpTauFDeriv_det ε ν.1.1 ν.1.2.1 ν.1.2.2 hb]
    exact firstExpTauJacobian_ne_zero hε hb ν.2.2.2.ne'
  let L_equiv := continuousLinearEquivOfJacMatrix3DetNeZero
    (firstExpTauFDeriv ε ν.1.1 ν.1.2.1 ν.1.2.2) hdet_ne
  have hstrict' : HasStrictFDerivAt (fun p : HeisVec ↦ firstExpTau ε p.1 p.2.1 p.2.2)
      (L_equiv : HeisVec →L[ℝ] HeisVec) ν.1 := by
    convert hstrict
    exact continuousLinearEquivOfJacMatrix3DetNeZero_coe _ hdet_ne
  let e₀ := hstrict'.toOpenPartialHomeomorph (fun p : HeisVec ↦ firstExpTau ε p.1 p.2.1 p.2.2)
  let U : Set firstExpDomain := Subtype.val ⁻¹' (e₀.source ∩ firstExpDomain)
  have hU_open : IsOpen U :=
    (e₀.open_source.inter isOpen_firstExpDomain).preimage continuous_subtype_val
  let V : Set (firstExpPosTarget ε) := Subtype.val ⁻¹' (e₀ '' (e₀.source ∩ firstExpDomain))
  have hV_open : IsOpen V :=
    (e₀.isOpen_image_of_subset_source (e₀.open_source.inter isOpen_firstExpDomain)
      inter_subset_left).preimage continuous_subtype_val
  let e : OpenPartialHomeomorph firstExpDomain (firstExpPosTarget ε) :=
    { toFun := firstExpTauRestrict hε
      invFun := fun y ↦ liftFirstExpDom ν (e₀.symm y.1)
      source := U
      target := V
      map_source' := fun x hx ↦ ⟨x.1, hx, rfl⟩
      map_target' := fun y ⟨x, hx, hxy⟩ ↦ by
        have hsymm_eq : e₀.symm y.1 = x := hxy ▸ e₀.left_inv hx.1
        have hmem_dom : e₀.symm y.1 ∈ firstExpDomain := hsymm_eq ▸ hx.2
        change (liftFirstExpDom ν (e₀.symm y.1)).1 ∈ e₀.source ∩ firstExpDomain
        rw [liftFirstExpDom_eq hmem_dom]; exact hsymm_eq ▸ hx
      left_inv' := fun x hx ↦ by
        have hsymm_eq : e₀.symm (firstExpTauRestrict hε x).1 = x.1 := e₀.left_inv hx.1
        rw [liftFirstExpDom_eq (hsymm_eq ▸ x.2)]
        exact Subtype.ext hsymm_eq
      right_inv' := fun y ⟨x, hx, hxy⟩ ↦ by
        have hsymm_eq : e₀.symm y.1 = x := hxy ▸ e₀.left_inv hx.1
        rw [liftFirstExpDom_eq (hsymm_eq ▸ hx.2)]
        apply Subtype.ext
        rw [firstExpTauRestrict_apply]
        dsimp only
        rw [hsymm_eq]
        exact hxy
      open_source := hU_open
      open_target := hV_open
      continuousOn_toFun := continuousOn_iff_continuous_domRestrict.mpr <|
        continuous_induced_rng.mpr <| continuousOn_iff_continuous_domRestrict.mp <|
          (e₀.continuousOn.mono inter_subset_left).comp continuous_subtype_val.continuousOn
            fun _ hx ↦ hx
      continuousOn_invFun := by
        have hV_sub_tgt : Subtype.val '' V ⊆ e₀.target := by
          rintro _ ⟨y, ⟨x, hx, hxy⟩, rfl⟩
          exact hxy ▸ e₀.map_source hx.1
        have hcont_val : ContinuousOn (fun y : firstExpPosTarget ε ↦ e₀.symm y.1) V :=
          e₀.continuousOn_symm.comp continuous_subtype_val.continuousOn
            (fun y hy ↦ hV_sub_tgt ⟨y, hy, rfl⟩)
        have hcongr : EqOn (fun y : firstExpPosTarget ε ↦ (liftFirstExpDom ν (e₀.symm y.1)).1)
            (fun y : firstExpPosTarget ε ↦ e₀.symm y.1) V := by
          rintro y ⟨x, hx, hxy⟩
          have hmem : e₀.symm y.1 ∈ firstExpDomain := (hxy ▸ e₀.left_inv hx.1) ▸ hx.2
          dsimp only
          rw [liftFirstExpDom_eq hmem]
        exact continuousOn_iff_continuous_domRestrict.mpr <|
          continuous_induced_rng.mpr <| continuousOn_iff_continuous_domRestrict.mp <|
            hcont_val.congr hcongr }
  exact ⟨e, ⟨hstrict'.mem_toOpenPartialHomeomorph_source, ν.2⟩, fun _ _ ↦ rfl⟩

private lemma tau_le_of_W_lt {ε θ φ τ M : ℝ} (hε : 0 < ε) (hb : 0 < Real.sinh θ * Real.sin φ)
    (hτ : 0 < τ) (_hM : 0 ≤ M)
    (hW : ((firstExpTau ε θ φ τ).1 ^ 2 - (firstExpTau ε θ φ τ).2.1 ^ 2) / (2 * ε ^ 2) < M) :
    τ ≤ Real.arcosh (M + 1) := by
  have hWeq := firstExpTau_x_sq_sub_y_sq (τ := τ) hε.ne' hb.ne'
  have h1 : 1 < 1 + 1 / (Real.sinh θ * Real.sin φ) ^ 2 := by
    linarith [one_div_pos.mpr (sq_pos_of_pos hb)]
  have h2 : 0 < Real.cosh τ - 1 := sub_pos.mpr (Real.one_lt_cosh.mpr hτ.ne')
  have hcosh_lt : Real.cosh τ < M + 1 := by nlinarith
  have hcosh_ar : Real.cosh (Real.arcosh (M + 1)) = M + 1 := Real.cosh_arcosh (by linarith)
  by_contra hgt; push Not at hgt
  have hmono : Real.cosh (Real.arcosh (M + 1)) < Real.cosh τ :=
    Real.cosh_lt_cosh.mpr
      (by rw [abs_of_pos (Real.arcosh_pos (by linarith)), abs_of_pos hτ]; exact hgt)
  linarith

private lemma tau_ge_of_W_lt_z_gt {ε θ φ τ M τ_hi z_lo : ℝ} (hε : 0 < ε)
    (hb : 0 < Real.sinh θ * Real.sin φ) (hτ : 0 < τ) (hM : 0 < M)
    (hτ_hi : 0 < τ_hi) (hτ_le : τ ≤ τ_hi) (_hz_lo : 0 < z_lo)
    (hW : ((firstExpTau ε θ φ τ).1 ^ 2 - (firstExpTau ε θ φ τ).2.1 ^ 2) / (2 * ε ^ 2) < M)
    (hz : z_lo < (firstExpTau ε θ φ τ).2.2) :
    z_lo / (M * ε ^ 2 / 2 + ε ^ 2 * (Real.cosh τ_hi + 1)) ≤ τ := by
  set C_z := M * ε ^ 2 / 2 + ε ^ 2 * (Real.cosh τ_hi + 1)
  have hC_pos : 0 < C_z := by positivity
  have h_sh1 : Real.sinh τ - τ ≤ (Real.cosh τ - 1) * τ := sinh_sub_self_le_cosh_sub_one_mul hτ.le
  have h_sh2 : Real.sinh τ + τ ≤ (Real.cosh τ_hi + 1) * τ := by
    have hch_le : Real.cosh τ ≤ Real.cosh τ_hi :=
      Real.cosh_le_cosh.mpr (by rw [abs_of_pos hτ, abs_of_pos hτ_hi]; exact hτ_le)
    nlinarith
  have h_div_b : (Real.cosh τ - 1) / (Real.sinh θ * Real.sin φ) ^ 2 ≤ M := by
    have hnonneg : 0 ≤ Real.cosh τ - 1 := sub_nonneg.mpr (Real.one_le_cosh τ)
    have hinv_pos : 0 < 1 / (Real.sinh θ * Real.sin φ) ^ 2 := one_div_pos.mpr (sq_pos_of_pos hb)
    have h1 : (Real.cosh τ - 1) / (Real.sinh θ * Real.sin φ) ^ 2 ≤
        (1 + 1 / (Real.sinh θ * Real.sin φ) ^ 2) * (Real.cosh τ - 1) := by
      calc (Real.cosh τ - 1) / (Real.sinh θ * Real.sin φ) ^ 2
          = (1 / (Real.sinh θ * Real.sin φ) ^ 2) * (Real.cosh τ - 1) := by ring
        _ ≤ (1 + 1 / (Real.sinh θ * Real.sin φ) ^ 2) * (Real.cosh τ - 1) := by nlinarith
    rw [← firstExpTau_x_sq_sub_y_sq hε.ne' hb.ne'] at h1; linarith
  have hcoeff : ((Real.cosh τ - 1) / (Real.sinh θ * Real.sin φ) ^ 2) * ε ^ 2 / 2 +
      (ε ^ 2 / 2) * (Real.cosh τ_hi + 1) ≤ C_z := by
    have hε2 : 0 ≤ ε ^ 2 := sq_nonneg ε
    have hch_nonneg : 0 ≤ Real.cosh τ_hi + 1 := by positivity
    calc ((Real.cosh τ - 1) / (Real.sinh θ * Real.sin φ) ^ 2) * ε ^ 2 / 2 +
          (ε ^ 2 / 2) * (Real.cosh τ_hi + 1)
        ≤ M * ε ^ 2 / 2 + ε ^ 2 * (Real.cosh τ_hi + 1) := by nlinarith
      _ = C_z := rfl
  have hz_ub : (firstExpTau ε θ φ τ).2.2 ≤ C_z * τ := by
    rw [firstExpTau_eq hε.ne' hb.ne']; dsimp only
    have hb2_pos : 0 < 2 * (Real.sinh θ * Real.sin φ) ^ 2 := mul_pos two_pos (sq_pos_of_pos hb)
    calc (ε ^ 2 / (2 * (Real.sinh θ * Real.sin φ) ^ 2)) * (Real.sinh τ - τ) +
          (ε ^ 2 / 2) * (Real.sinh τ + τ)
        ≤ (ε ^ 2 / (2 * (Real.sinh θ * Real.sin φ) ^ 2)) * ((Real.cosh τ - 1) * τ) +
            (ε ^ 2 / 2) * ((Real.cosh τ_hi + 1) * τ) := by gcongr
      _ = (((Real.cosh τ - 1) / (Real.sinh θ * Real.sin φ) ^ 2) * ε ^ 2 / 2 +
            (ε ^ 2 / 2) * (Real.cosh τ_hi + 1)) * τ := by ring
      _ ≤ C_z * τ := mul_le_mul_of_nonneg_right hcoeff hτ.le
  rw [div_le_iff₀ hC_pos]; linarith

private lemma b_ge_of_W_lt_tau_ge {ε θ φ τ M τ_lo : ℝ} (hε : 0 < ε)
    (hb : 0 < Real.sinh θ * Real.sin φ) (hτ : 0 < τ) (hM : 0 < M)
    (hτ_lo : 0 < τ_lo) (hτ_ge : τ_lo ≤ τ)
    (hW : ((firstExpTau ε θ φ τ).1 ^ 2 - (firstExpTau ε θ φ τ).2.1 ^ 2) / (2 * ε ^ 2) < M) :
    √((Real.cosh τ_lo - 1) / M) ≤ Real.sinh θ * Real.sin φ := by
  have hcosh_ge : Real.cosh τ_lo - 1 ≤ Real.cosh τ - 1 :=
    sub_le_sub_right (Real.cosh_le_cosh.mpr (by
      rw [abs_of_pos hτ_lo, abs_of_pos hτ]; exact hτ_ge)) 1
  have hdiv_le : (Real.cosh τ_lo - 1) / (Real.sinh θ * Real.sin φ) ^ 2 ≤ M := by
    have hnonneg : 0 ≤ Real.cosh τ - 1 := sub_nonneg.mpr (Real.one_le_cosh τ)
    have hinv_pos : 0 < 1 / (Real.sinh θ * Real.sin φ) ^ 2 := one_div_pos.mpr (sq_pos_of_pos hb)
    have h1 : (Real.cosh τ - 1) / (Real.sinh θ * Real.sin φ) ^ 2 ≤
        (1 + 1 / (Real.sinh θ * Real.sin φ) ^ 2) * (Real.cosh τ - 1) := by
      calc (Real.cosh τ - 1) / (Real.sinh θ * Real.sin φ) ^ 2
          = (1 / (Real.sinh θ * Real.sin φ) ^ 2) * (Real.cosh τ - 1) := by ring
        _ ≤ (1 + 1 / (Real.sinh θ * Real.sin φ) ^ 2) * (Real.cosh τ - 1) := by nlinarith
    rw [← firstExpTau_x_sq_sub_y_sq hε.ne' hb.ne'] at h1
    have h2 : (Real.cosh τ_lo - 1) / (Real.sinh θ * Real.sin φ) ^ 2 ≤
        (Real.cosh τ - 1) / (Real.sinh θ * Real.sin φ) ^ 2 :=
      div_le_div_of_nonneg_right hcosh_ge (sq_nonneg _)
    linarith
  have hb2_pos : 0 < (Real.sinh θ * Real.sin φ) ^ 2 := sq_pos_of_pos hb
  have hsq_ge : (Real.cosh τ_lo - 1) / M ≤ (Real.sinh θ * Real.sin φ) ^ 2 := by
    rw [div_le_iff₀ hb2_pos] at hdiv_le
    rw [div_le_iff₀ hM]
    linarith
  calc √((Real.cosh τ_lo - 1) / M)
      ≤ √((Real.sinh θ * Real.sin φ) ^ 2) := Real.sqrt_le_sqrt hsq_ge
    _ = Real.sinh θ * Real.sin φ := Real.sqrt_sq hb.le

private lemma b_le_of_W_bounds_z_lt {ε θ φ τ W_s η τ_sub z_mid : ℝ} (hε : 0 < ε)
    (hb : 0 < Real.sinh θ * Real.sin φ) (hτ : 0 < τ) (hη : 0 < η)
    (hτ_sub : 0 < τ_sub) (hW_s : 0 < W_s)
    (hcosh_sub : Real.cosh τ_sub - 1 = W_s - 2 * η)
    (hgz_above : ∀ t > τ_sub, z_mid ≤ (ε ^ 2 / 2) * (Real.sinh t + t))
    (hW_gt : W_s - η / 2 < ((firstExpTau ε θ φ τ).1 ^ 2 - (firstExpTau ε θ φ τ).2.1 ^ 2) /
      (2 * ε ^ 2))
    (_hW_lt : ((firstExpTau ε θ φ τ).1 ^ 2 - (firstExpTau ε θ φ τ).2.1 ^ 2) /
      (2 * ε ^ 2) < W_s + 1)
    (hz_lt : (firstExpTau ε θ φ τ).2.2 < z_mid) :
    Real.sinh θ * Real.sin φ ≤ √((W_s + 1) / ((3 / 2) * η)) := by
  have hgz_lt : (ε ^ 2 / 2) * (Real.sinh τ + τ) < z_mid := by
    have h_extra : 0 < (ε ^ 2 / (2 * (Real.sinh θ * Real.sin φ) ^ 2)) * (Real.sinh τ - τ) :=
      mul_pos (div_pos (sq_pos_of_pos hε) (mul_pos two_pos (sq_pos_of_pos hb)))
        (sinh_sub_self_pos hτ)
    have hzq : (firstExpTau ε θ φ τ).2.2 =
        (ε ^ 2 / (2 * (Real.sinh θ * Real.sin φ) ^ 2)) * (Real.sinh τ - τ) +
          (ε ^ 2 / 2) * (Real.sinh τ + τ) := by rw [firstExpTau_eq hε.ne' hb.ne']
    linarith
  have hτ_le_sub : τ ≤ τ_sub := by
    by_contra hgt; push Not at hgt; linarith [hgz_above τ hgt]
  have hcosh_le_sub : Real.cosh τ - 1 ≤ W_s - 2 * η := by
    have hch_le : Real.cosh τ ≤ Real.cosh τ_sub :=
      Real.cosh_le_cosh.mpr (by rw [abs_of_pos hτ, abs_of_pos hτ_sub]; exact hτ_le_sub)
    linarith
  have hdiv_ge : (3 / 2) * η ≤ (1 / (Real.sinh θ * Real.sin φ) ^ 2) * (W_s + 1) := by
    have hnonneg_inv : 0 ≤ 1 / (Real.sinh θ * Real.sin φ) ^ 2 := one_div_nonneg.mpr (sq_nonneg _)
    have hnonneg_ch : 0 ≤ Real.cosh τ - 1 := sub_nonneg.mpr (Real.one_le_cosh τ)
    have hprod1 : (1 + 1 / (Real.sinh θ * Real.sin φ) ^ 2) * (Real.cosh τ - 1) ≤
        (1 + 1 / (Real.sinh θ * Real.sin φ) ^ 2) * (W_s - 2 * η) :=
      mul_le_mul_of_nonneg_left hcosh_le_sub (by linarith)
    rw [← firstExpTau_x_sq_sub_y_sq hε.ne' hb.ne'] at hprod1; nlinarith
  have hsq_le : (Real.sinh θ * Real.sin φ) ^ 2 ≤ (W_s + 1) / ((3 / 2) * η) := by
    rw [le_div_iff₀ (by linarith)]
    have hb2 : 0 < (Real.sinh θ * Real.sin φ) ^ 2 := sq_pos_of_pos hb
    have hmul := mul_le_mul_of_nonneg_right hdiv_ge hb2.le
    have hsimp : (1 / (Real.sinh θ * Real.sin φ) ^ 2) * (W_s + 1) *
        (Real.sinh θ * Real.sin φ) ^ 2 = W_s + 1 := by
      field_simp [hb.ne']; exact div_self hb.ne'
    linarith
  calc Real.sinh θ * Real.sin φ = √((Real.sinh θ * Real.sin φ) ^ 2) := (Real.sqrt_sq hb.le).symm
    _ ≤ √((W_s + 1) / ((3 / 2) * η)) := Real.sqrt_le_sqrt hsq_le

private lemma theta_phi_box_of_b_bounds {ε θ φ τ b_lo b_hi τ_lo M_q : ℝ} (hε : 0 < ε)
    (hθ : 0 < θ) (hφ : φ ∈ Ioo 0 Real.pi) (hτ : 0 < τ)
    (hb_lo_pos : 0 < b_lo) (hb_ge : b_lo ≤ Real.sinh θ * Real.sin φ)
    (hb_le : Real.sinh θ * Real.sin φ ≤ b_hi) (hτ_lo : 0 < τ_lo) (hτ_ge : τ_lo ≤ τ)
    (hM_q : 0 < M_q) (hq_norm : ‖firstExpTau ε θ φ τ‖ ≤ M_q) :
    let θ_lo := min 1 (b_lo / Real.cosh 1)
    let C_cosh := (b_hi / (2 * ε)) *
      ((2 * M_q) / (Real.exp τ_lo - 1) + (2 * M_q) / (1 - Real.exp (-τ_lo)))
    let θ_hi := Real.log (2 * C_cosh + 1)
    let δ_φ := min (1 / 2) (b_lo / Real.sinh θ_hi)
    θ ∈ Icc θ_lo θ_hi ∧ φ ∈ Icc δ_φ (Real.pi - δ_φ) := by
  intro θ_lo C_cosh θ_hi δ_φ
  have hb_pos : 0 < Real.sinh θ * Real.sin φ := lt_of_lt_of_le hb_lo_pos hb_ge
  have hb_hi_pos : 0 < b_hi := lt_of_lt_of_le hb_pos hb_le
  have hθ_ge : θ_lo ≤ θ := by
    by_cases h1 : 1 ≤ θ
    · exact (min_le_left _ _).trans h1
    · push Not at h1
      have hsinh_ge : b_lo ≤ Real.sinh θ := by
        calc b_lo ≤ Real.sinh θ * Real.sin φ := hb_ge
          _ ≤ Real.sinh θ * 1 :=
              mul_le_mul_of_nonneg_left (Real.sin_le_one _) (Real.sinh_pos_iff.mpr hθ).le
          _ = Real.sinh θ := mul_one _
      have hsinh_le_lin : Real.sinh θ ≤ Real.cosh 1 * θ := by
        let g_lin : ℝ → ℝ := fun x ↦ Real.cosh 1 * x - Real.sinh x
        have hg_mono : MonotoneOn g_lin (Icc 0 1) :=
          monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by dsimp [g_lin]; fun_prop)
            (by dsimp [g_lin]; fun_prop) fun x hx ↦ by
              rw [interior_Icc] at hx
              have hd : HasDerivAt g_lin (Real.cosh 1 - Real.cosh x) x :=
                (((hasDerivAt_id x).const_mul (Real.cosh 1)).sub
                  (Real.hasDerivAt_sinh x)).congr_deriv (by ring)
              rw [hd.deriv]
              have hle_ch : Real.cosh x ≤ Real.cosh 1 :=
                Real.cosh_le_cosh.mpr (by rw [abs_of_pos hx.1, abs_one]; exact hx.2.le)
              linarith
        have hge := hg_mono ⟨le_rfl, zero_le_one⟩ ⟨hθ.le, h1.le⟩ hθ.le
        dsimp [g_lin] at hge
        have hg0 : Real.cosh 1 * 0 - Real.sinh 0 = 0 := by simp
        linarith
      exact (min_le_right _ _).trans ((div_le_iff₀ (Real.cosh_pos 1)).mpr (by linarith))
  set d₁ := Real.exp τ_lo - 1
  set d₂ := 1 - Real.exp (-τ_lo)
  have hd₁_pos : 0 < d₁ := sub_pos.mpr (Real.one_lt_exp_iff.mpr hτ_lo)
  have hd₂_pos : 0 < d₂ := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hτ_lo))
  have hC_pos : 0 < C_cosh := by positivity
  have hθ_hi_pos : 0 < θ_hi := Real.log_pos (by linarith)
  have hθ_le : θ ≤ θ_hi := by
    have hx_le : |(firstExpTau ε θ φ τ).1| ≤ M_q :=
      (Real.norm_eq_abs _ ▸ norm_fst_le _).trans hq_norm
    have hy_le : |(firstExpTau ε θ φ τ).2.1| ≤ M_q :=
      (Real.norm_eq_abs _ ▸ norm_fst_le _).trans ((norm_snd_le _).trans hq_norm)
    have hsum_eq :
        ((firstExpTau ε θ φ τ).1 + (firstExpTau ε θ φ τ).2.1) /
            (Real.sinh τ + Real.cosh τ - 1) +
          ((firstExpTau ε θ φ τ).1 - (firstExpTau ε θ φ τ).2.1) /
            (Real.sinh τ - Real.cosh τ + 1) =
          (2 * ε / (Real.sinh θ * Real.sin φ)) * Real.cosh θ := by
      have ht1 : Real.sinh τ + Real.cosh τ - 1 ≠ 0 := by
        rw [Real.sinh_eq, Real.cosh_eq]; have := Real.one_lt_exp_iff.mpr hτ; linarith
      have ht2 : Real.sinh τ - Real.cosh τ + 1 ≠ 0 := by
        rw [Real.sinh_eq, Real.cosh_eq]
        have := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hτ); linarith
      rw [firstExpTau_x_add_y hε.ne' hb_pos.ne', firstExpTau_x_sub_y hε.ne' hb_pos.ne']
      field_simp [hb_pos.ne', ht1, ht2]; ring
    have hden1 : d₁ ≤ Real.sinh τ + Real.cosh τ - 1 := by
      rw [Real.sinh_eq, Real.cosh_eq]; have := Real.exp_le_exp.mpr hτ_ge; dsimp [d₁]; linarith
    have hden2 : d₂ ≤ Real.sinh τ - Real.cosh τ + 1 := by
      rw [Real.sinh_eq, Real.cosh_eq]
      have := Real.exp_le_exp.mpr (neg_le_neg hτ_ge); dsimp [d₂]; linarith
    have hnum1 : (firstExpTau ε θ φ τ).1 + (firstExpTau ε θ φ τ).2.1 ≤ 2 * M_q := by
      linarith [(abs_le.mp hx_le).2, (abs_le.mp hy_le).2]
    have hnum2 : (firstExpTau ε θ φ τ).1 - (firstExpTau ε θ φ τ).2.1 ≤ 2 * M_q := by
      linarith [(abs_le.mp hx_le).2, (abs_le.mp hy_le).1]
    have ht1_le := div_le_div₀ (by positivity) hnum1 hd₁_pos hden1
    have ht2_le := div_le_div₀ (by positivity) hnum2 hd₂_pos hden2
    have hlhs : (2 * ε / b_hi) * Real.cosh θ ≤
        (2 * ε / (Real.sinh θ * Real.sin φ)) * Real.cosh θ :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) hb_pos hb_le)
        (Real.cosh_pos _).le
    have hcosh_le : Real.cosh θ ≤ C_cosh := by
      have hmul : (2 * ε / b_hi) * Real.cosh θ ≤ (2 * M_q) / d₁ + (2 * M_q) / d₂ := by linarith
      calc Real.cosh θ ≤ ((2 * M_q) / d₁ + (2 * M_q) / d₂) / (2 * ε / b_hi) :=
            (le_div_iff₀' (div_pos (by positivity) hb_hi_pos)).mpr hmul
        _ = C_cosh := by dsimp [C_cosh, d₁, d₂]; field_simp [hε.ne', hb_hi_pos.ne']
    have hexp_le : Real.exp θ ≤ 2 * C_cosh + 1 := by
      rw [Real.cosh_eq] at hcosh_le; have := Real.exp_pos (-θ); linarith
    exact (Real.le_log_iff_exp_le (by positivity)).mpr hexp_le
  have hsin_ge : δ_φ ≤ Real.sin φ := by
    have hsh_le : Real.sinh θ ≤ Real.sinh θ_hi := Real.sinh_le_sinh.mpr hθ_le
    have hsh_pos : 0 < Real.sinh θ := Real.sinh_pos_iff.mpr hθ
    have h1 : b_lo / Real.sinh θ_hi ≤ (Real.sinh θ * Real.sin φ) / Real.sinh θ :=
      div_le_div₀ (by positivity) hb_ge hsh_pos hsh_le
    have h2 : (Real.sinh θ * Real.sin φ) / Real.sinh θ = Real.sin φ := by field_simp [hsh_pos.ne']
    exact (min_le_right _ _).trans (h1.trans h2.le)
  refine ⟨⟨hθ_ge, hθ_le⟩, ?_, ?_⟩
  · by_contra hlt; push Not at hlt; linarith [sin_le_of_nonneg hφ.1.le]
  · by_contra hgt; push Not at hgt
    have hle := sin_le_of_nonneg (sub_nonneg.mpr hφ.2.le); rw [Real.sin_pi_sub] at hle; linarith

/-- **Proposition 4(2) (properness)**: for `0 < ε`, the restricted exponential map
`firstExpTauRestrict hε : firstExpDomain → firstExpPosTarget ε` is a proper map. -/
theorem isProperMap_firstExpTau {ε : ℝ} (hε : 0 < ε) :
    IsProperMap (firstExpTauRestrict hε) := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨(isLocalHomeomorph_firstExpTauRestrict hε).continuous, fun K hK ↦ ?_⟩
  rw [isCompact_iff_isSeqCompact]
  intro u hu
  have hK_im : IsCompact (Subtype.val '' K : Set HeisVec) := hK.image continuous_subtype_val
  obtain ⟨_, ⟨q_star_sub, hq_star_K, rfl⟩, φ_sub, hφ_mono, hq_tendsto⟩ :=
    hK_im.isSeqCompact fun n ↦ mem_image_of_mem _ (hu n)
  set x_s := q_star_sub.1.1
  set y_s := q_star_sub.1.2.1
  set z_s := q_star_sub.1.2.2
  obtain ⟨habs_ys, hz_s_pos, hz_s_lt⟩ := q_star_sub.2
  have hx_s_sub_y_s_pos : 0 < x_s ^ 2 - y_s ^ 2 := by
    have h1 : 0 < x_s - y_s := by linarith [(abs_lt.mp habs_ys).2]
    have h2 : 0 < x_s + y_s := by linarith [(abs_lt.mp habs_ys).1]
    nlinarith
  set W_s := (x_s ^ 2 - y_s ^ 2) / (2 * ε ^ 2)
  have hW_s_pos : 0 < W_s := div_pos hx_s_sub_y_s_pos (mul_pos two_pos (sq_pos_of_pos hε))
  set τ_s := Real.arcosh (W_s + 1)
  have hτ_s_pos : 0 < τ_s := Real.arcosh_pos (by linarith)
  have hcosh_τ_s : Real.cosh τ_s = W_s + 1 := Real.cosh_arcosh (by linarith)
  set z_ub := (ε ^ 2 / 2) * (Real.sinh τ_s + τ_s)
  set z_mid := (z_s + z_ub) / 2
  have hz_mid_gt : z_s < z_mid := by dsimp [z_mid]; linarith
  have hz_mid_lt : z_mid < z_ub := by dsimp [z_mid]; linarith
  have hgz_nhd : {τ | z_mid < (ε ^ 2 / 2) * (Real.sinh τ + τ)} ∈ 𝓝 τ_s :=
    (isOpen_lt continuous_const (by fun_prop)).mem_nhds hz_mid_lt
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.mem_nhds_iff.mp hgz_nhd
  set δ := min (δ₀ / 2) (τ_s / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (half_pos hτ_s_pos)
  have hτ_sub_pos : 0 < τ_s - δ := by have : δ ≤ τ_s / 2 := min_le_right _ _; linarith
  have hcosh_sub_lt : Real.cosh (τ_s - δ) < W_s + 1 := by
    have hlt : Real.cosh (τ_s - δ) < Real.cosh τ_s :=
      Real.cosh_lt_cosh.mpr (by rw [abs_of_pos hτ_sub_pos, abs_of_pos hτ_s_pos]; linarith)
    linarith
  set η := (W_s + 1 - Real.cosh (τ_s - δ)) / 2
  have hη_pos : 0 < η := half_pos (sub_pos.mpr hcosh_sub_lt)
  let q_seq : ℕ → HeisVec := fun n ↦ (firstExpTauRestrict hε (u (φ_sub n))).1
  let W_seq : ℕ → ℝ := fun n ↦ ((q_seq n).1 ^ 2 - (q_seq n).2.1 ^ 2) / (2 * ε ^ 2)
  have hW_tendsto : Tendsto W_seq atTop (𝓝 W_s) := by
    have hx := continuous_fst.continuousAt.tendsto.comp hq_tendsto
    have hy := (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hq_tendsto
    exact ((hx.pow 2).sub (hy.pow 2)).div_const (2 * ε ^ 2)
  have hz_tendsto : Tendsto (fun n ↦ (q_seq n).2.2) atTop (𝓝 z_s) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hq_tendsto
  have hev : ∀ᶠ n in atTop, W_seq n < W_s + 1 ∧ W_s - η / 2 < W_seq n ∧
      z_s / 2 < (q_seq n).2.2 ∧ (q_seq n).2.2 < z_mid ∧ dist (q_seq n) q_star_sub.1 < 1 :=
    (hW_tendsto.eventually (Iio_mem_nhds (by linarith))).and
      ((hW_tendsto.eventually (Ioi_mem_nhds (by linarith))).and
        ((hz_tendsto.eventually (Ioi_mem_nhds (by linarith))).and
          ((hz_tendsto.eventually (Iio_mem_nhds hz_mid_gt)).and
            (hq_tendsto.eventually (Metric.ball_mem_nhds _ zero_lt_one)))))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  set τ_hi := Real.arcosh (W_s + 2)
  have hτ_hi_pos : 0 < τ_hi := Real.arcosh_pos (by linarith)
  set C_z := (W_s + 1) * ε ^ 2 / 2 + ε ^ 2 * (Real.cosh τ_hi + 1)
  set τ_lo := (z_s / 2) / C_z
  have hτ_lo_pos : 0 < τ_lo := div_pos (by linarith) (by positivity)
  set b_lo := √((Real.cosh τ_lo - 1) / (W_s + 1))
  have hb_lo_pos : 0 < b_lo :=
    Real.sqrt_pos.mpr (div_pos (sub_pos.mpr (Real.one_lt_cosh.mpr hτ_lo_pos.ne')) (by linarith))
  set b_hi := √((W_s + 1) / ((3 / 2) * η))
  set M_q := ‖q_star_sub.1‖ + 1
  have hM_q_pos : 0 < M_q := by positivity
  set θ_lo := min 1 (b_lo / Real.cosh 1)
  set C_cosh := (b_hi / (2 * ε)) *
    ((2 * M_q) / (Real.exp τ_lo - 1) + (2 * M_q) / (1 - Real.exp (-τ_lo)))
  set θ_hi := Real.log (2 * C_cosh + 1)
  set δ_φ := min (1 / 2) (b_lo / Real.sinh θ_hi)
  let B : Set HeisVec := Icc θ_lo θ_hi ×ˢ (Icc δ_φ (Real.pi - δ_φ) ×ˢ Icc τ_lo τ_hi)
  have hB_sub : B ⊆ firstExpDomain := by
    have hθ_lo_pos : 0 < θ_lo := lt_min zero_lt_one (div_pos hb_lo_pos (Real.cosh_pos 1))
    have hδ_φ_pos : 0 < δ_φ := lt_min (by norm_num)
      (div_pos hb_lo_pos (Real.sinh_pos_iff.mpr (Real.log_pos (by
        have hb_hi_pos : 0 < b_hi := Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))
        have hd1 : 0 < Real.exp τ_lo - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hτ_lo_pos)
        have hd2 : 0 < 1 - Real.exp (-τ_lo) :=
          sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hτ_lo_pos))
        have : 0 < C_cosh := by positivity
        linarith))))
    rintro ⟨θ, φ, τ⟩ ⟨hθB, hφB, hτB⟩
    exact ⟨lt_of_lt_of_le hθ_lo_pos hθB.1,
      ⟨lt_of_lt_of_le hδ_φ_pos hφB.1, by linarith [hφB.2]⟩, lt_of_lt_of_le hτ_lo_pos hτB.1⟩
  have hgz_above : ∀ t > τ_s - δ, z_mid ≤ (ε ^ 2 / 2) * (Real.sinh t + t) := by
    intro t ht
    have hmem_ball : τ_s - δ ∈ Metric.ball τ_s δ₀ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
      have : δ ≤ δ₀ / 2 := min_le_left _ _; linarith
    have hsh : Real.sinh (τ_s - δ) ≤ Real.sinh t := Real.sinh_le_sinh.mpr ht.le
    have hmono : (ε ^ 2 / 2) * (Real.sinh (τ_s - δ) + (τ_s - δ)) ≤
        (ε ^ 2 / 2) * (Real.sinh t + t) :=
      mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (sq_nonneg ε) two_pos.le)
    have hsub_gt := hδ₀_sub hmem_ball
    dsimp at hsub_gt; linarith
  have hu_mem_B : ∀ k, (u (φ_sub (N + k))).1 ∈ B := by
    intro k
    obtain ⟨hWn_lt, hWn_gt, hzn_gt, hzn_lt, hdist⟩ := hN (N + k) (Nat.le_add_right N k)
    set ν := u (φ_sub (N + k))
    have hb := firstExpDomain_b_pos ν.2
    have hτ_le : ν.1.2.2 ≤ τ_hi := by
      have h1 := tau_le_of_W_lt hε hb ν.2.2.2 (by linarith) hWn_lt
      simpa only [τ_hi, show W_s + 1 + 1 = W_s + 2 by ring] using h1
    have hτ_ge := tau_ge_of_W_lt_z_gt hε hb ν.2.2.2 (by linarith) hτ_hi_pos hτ_le
      (by linarith) hWn_lt hzn_gt
    have hb_ge := b_ge_of_W_lt_tau_ge hε hb ν.2.2.2 (by linarith) hτ_lo_pos hτ_ge hWn_lt
    have hb_le := b_le_of_W_bounds_z_lt hε hb ν.2.2.2 hη_pos hτ_sub_pos hW_s_pos
      (by dsimp [η]; ring) hgz_above hWn_gt hWn_lt hzn_lt
    have hq_norm : ‖firstExpTau ε ν.1.1 ν.1.2.1 ν.1.2.2‖ ≤ M_q := by
      rw [dist_eq_norm] at hdist
      calc ‖q_seq (N + k)‖ = ‖(q_seq (N + k) - q_star_sub.1) + q_star_sub.1‖ := by ring_nf
        _ ≤ ‖q_seq (N + k) - q_star_sub.1‖ + ‖q_star_sub.1‖ := norm_add_le _ _
        _ ≤ M_q := by dsimp [M_q]; linarith
    obtain ⟨hθB, hφB⟩ := theta_phi_box_of_b_bounds hε ν.2.1 ν.2.2.1 ν.2.2.2
      hb_lo_pos hb_ge hb_le hτ_lo_pos hτ_ge hM_q_pos hq_norm
    exact ⟨hθB, hφB, hτ_ge, hτ_le⟩
  have hB_compact : IsCompact B := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨ν_star, hν_star_B, ψ, hψ_mono, hν_tendsto⟩ := hB_compact.isSeqCompact hu_mem_B
  let ν_sub : firstExpDomain := ⟨ν_star, hB_sub hν_star_B⟩
  let φ_final : ℕ → ℕ := fun k ↦ φ_sub (N + ψ k)
  have hφ_final_mono : StrictMono φ_final := fun a b hab ↦
    hφ_mono (Nat.add_lt_add_left (hψ_mono hab) N)
  have hsub_tendsto : Tendsto (fun k ↦ u (φ_final k)) atTop (𝓝 ν_sub) :=
    tendsto_subtype_rng.mpr hν_tendsto
  have him_tendsto : Tendsto (fun k ↦ (firstExpTauRestrict hε (u (φ_final k)) : HeisVec))
      atTop (𝓝 (firstExpTauRestrict hε ν_sub : HeisVec)) :=
    (continuous_subtype_val.comp
      (isLocalHomeomorph_firstExpTauRestrict hε).continuous).continuousAt.tendsto.comp
      hsub_tendsto
  have hshift_mono : StrictMono (fun k ↦ N + ψ k) := fun a b hab ↦
    Nat.add_lt_add_left (hψ_mono hab) N
  have him_tendsto' : Tendsto (fun k ↦ (firstExpTauRestrict hε (u (φ_final k)) : HeisVec))
      atTop (𝓝 q_star_sub.1) :=
    hq_tendsto.comp hshift_mono.tendsto_atTop
  have heq_val : (firstExpTauRestrict hε ν_sub : HeisVec) = q_star_sub.1 :=
    tendsto_nhds_unique him_tendsto him_tendsto'
  have hν_pre : ν_sub ∈ firstExpTauRestrict hε ⁻¹' K := by
    change firstExpTauRestrict hε ν_sub ∈ K
    have : firstExpTauRestrict hε ν_sub = q_star_sub := Subtype.ext heq_val
    rwa [this]
  exact ⟨ν_sub, hν_pre, φ_final, hφ_final_mono, hsub_tendsto⟩

private lemma pathConnectedSpace_firstExpDomain : PathConnectedSpace firstExpDomain := by
  have hconv : Convex ℝ firstExpDomain := by
    intro x hx y hy a b ha hb hab
    simp only [firstExpDomain, mem_ofPred_eq] at hx hy ⊢
    change 0 < a * x.1 + b * y.1 ∧
      (0 < a * x.2.1 + b * y.2.1 ∧ a * x.2.1 + b * y.2.1 < Real.pi) ∧
      0 < a * x.2.2 + b * y.2.2
    refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
    · rcases eq_or_lt_of_le ha with rfl | ha'
      · simp only [zero_add] at hab; subst hab; simpa using hy.1
      · nlinarith [hx.1, hy.1]
    · rcases eq_or_lt_of_le ha with rfl | ha'
      · simp only [zero_add] at hab; subst hab; simpa using hy.2.1.1
      · nlinarith [hx.2.1.1, hy.2.1.1]
    · calc a * x.2.1 + b * y.2.1 < a * Real.pi + b * Real.pi := by
            rcases eq_or_lt_of_le ha with rfl | ha'
            · simp only [zero_add] at hab; subst hab; simpa using hy.2.1.2
            · rcases eq_or_lt_of_le hb with rfl | hb'
              · simp only [add_zero] at hab; subst hab; simpa using hx.2.1.2
              · exact add_lt_add (mul_lt_mul_of_pos_left hx.2.1.2 ha')
                  (mul_lt_mul_of_pos_left hy.2.1.2 hb')
        _ = Real.pi := by rw [← add_mul, hab, one_mul]
    · rcases eq_or_lt_of_le ha with rfl | ha'
      · simp only [zero_add] at hab; subst hab; simpa using hy.2.2
      · nlinarith [hx.2.2, hy.2.2]
  exact isPathConnected_iff_pathConnectedSpace.mp (hconv.isPathConnected
    ⟨(1, Real.pi / 2, 1), zero_lt_one, ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩,
      zero_lt_one⟩)

private noncomputable def prodToPosTargetVal (ε : ℝ) (w : HeisVec) : HeisVec :=
  ((Real.exp w.1 + Real.exp w.2.1) / 2,
   (Real.exp w.1 - Real.exp w.2.1) / 2,
   posTargetUpper ε ((Real.exp w.1 + Real.exp w.2.1) / 2)
     ((Real.exp w.1 - Real.exp w.2.1) / 2) *
     (Real.exp w.2.2 / (1 + Real.exp w.2.2)))

private lemma prodToPosTargetVal_mem {ε : ℝ} (hε : 0 < ε) (w : HeisVec) :
    prodToPosTargetVal ε w ∈ firstExpPosTarget ε := by
  dsimp only [prodToPosTargetVal]
  have he1 : 0 < Real.exp w.1 := Real.exp_pos _
  have he2 : 0 < Real.exp w.2.1 := Real.exp_pos _
  have he3 : 0 < Real.exp w.2.2 := Real.exp_pos _
  have habs : |(Real.exp w.1 - Real.exp w.2.1) / 2| < (Real.exp w.1 + Real.exp w.2.1) / 2 := by
    rw [abs_lt]; constructor <;> linarith
  refine ⟨habs, mul_pos (posTargetUpper_pos hε habs) (div_pos he3 (by linarith)), ?_⟩
  have hfrac : Real.exp w.2.2 / (1 + Real.exp w.2.2) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  change posTargetUpper ε ((Real.exp w.1 + Real.exp w.2.1) / 2)
      ((Real.exp w.1 - Real.exp w.2.1) / 2) *
      (Real.exp w.2.2 / (1 + Real.exp w.2.2)) <
    posTargetUpper ε ((Real.exp w.1 + Real.exp w.2.1) / 2)
      ((Real.exp w.1 - Real.exp w.2.1) / 2)
  nlinarith [posTargetUpper_pos hε habs]

private noncomputable def prodToPosTarget {ε : ℝ} (hε : 0 < ε) (w : HeisVec) :
    firstExpPosTarget ε :=
  ⟨prodToPosTargetVal ε w, prodToPosTargetVal_mem hε w⟩

private lemma continuousOn_posTargetUpper2D (ε : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ posTargetUpper ε p.1 p.2) {p : ℝ × ℝ | |p.2| < p.1} := by
  have harg_ge : ∀ p ∈ ({p : ℝ × ℝ | |p.2| < p.1}),
      1 ≤ (p.1 ^ 2 - p.2 ^ 2) / (2 * ε ^ 2) + 1 := by
    intro p hp
    dsimp only [mem_ofPred_eq] at hp
    have h1 : 0 < p.1 - p.2 := by linarith [(abs_lt.mp hp).2]
    have h2 : 0 < p.1 + p.2 := by linarith [(abs_lt.mp hp).1]
    have hnonneg : 0 ≤ (p.1 ^ 2 - p.2 ^ 2) / (2 * ε ^ 2) :=
      div_nonneg (by nlinarith) (mul_nonneg two_pos.le (sq_nonneg ε))
    linarith
  have harc : ContinuousOn
      (fun p : ℝ × ℝ ↦ Real.arcosh ((p.1 ^ 2 - p.2 ^ 2) / (2 * ε ^ 2) + 1))
      {p : ℝ × ℝ | |p.2| < p.1} :=
    Real.continuousOn_arcosh.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦ _).continuousOn
      harg_ge
  exact continuousOn_const.mul ((Real.continuous_sinh.comp_continuousOn harc).add harc)

private lemma continuous_prodToPosTargetVal (ε : ℝ) :
    Continuous (prodToPosTargetVal ε) := by
  have hw1 : Continuous (fun w : HeisVec ↦ w.1) := continuous_fst
  have hw2 : Continuous (fun w : HeisVec ↦ w.2.1) := continuous_fst.comp continuous_snd
  have hw3 : Continuous (fun w : HeisVec ↦ w.2.2) := continuous_snd.comp continuous_snd
  let fx : HeisVec → ℝ := fun w ↦ (Real.exp w.1 + Real.exp w.2.1) / 2
  let fy : HeisVec → ℝ := fun w ↦ (Real.exp w.1 - Real.exp w.2.1) / 2
  have hx : Continuous fx :=
    ((Real.continuous_exp.comp hw1).add (Real.continuous_exp.comp hw2)).div_const 2
  have hy : Continuous fy :=
    ((Real.continuous_exp.comp hw1).sub (Real.continuous_exp.comp hw2)).div_const 2
  let farg : HeisVec → ℝ := fun w ↦ (fx w ^ 2 - fy w ^ 2) / (2 * ε ^ 2) + 1
  have hfarg_cont : Continuous farg :=
    (((hx.pow 2).sub (hy.pow 2)).div_const (2 * ε ^ 2)).add continuous_const
  have hfarg_ge : ∀ w : HeisVec, 1 ≤ farg w := by
    intro w
    have hdiff : fx w ^ 2 - fy w ^ 2 = Real.exp w.1 * Real.exp w.2.1 := by
      dsimp only [fx, fy]; ring
    have hpos : 0 ≤ (fx w ^ 2 - fy w ^ 2) / (2 * ε ^ 2) := by
      rw [hdiff]
      exact div_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        (mul_nonneg two_pos.le (sq_nonneg ε))
    change 1 ≤ (fx w ^ 2 - fy w ^ 2) / (2 * ε ^ 2) + 1
    linarith [hpos]
  have harc : Continuous (fun w : HeisVec ↦ Real.arcosh (farg w)) :=
    Real.continuousOn_arcosh.comp_continuous hfarg_cont hfarg_ge
  let fH : HeisVec → ℝ := fun w ↦ posTargetUpper ε (fx w) (fy w)
  have hHw : Continuous fH :=
    continuous_const.mul ((Real.continuous_sinh.comp harc).add harc)
  have he3 : Continuous (fun w : HeisVec ↦ Real.exp w.2.2) := Real.continuous_exp.comp hw3
  let fsig : HeisVec → ℝ := fun w ↦ Real.exp w.2.2 / (1 + Real.exp w.2.2)
  have hsig : Continuous fsig :=
    he3.div (continuous_const.add he3) fun w ↦ (add_pos zero_lt_one (Real.exp_pos w.2.2)).ne'
  change Continuous (fun w : HeisVec ↦ (fx w, fy w, fH w * fsig w))
  exact hx.prodMk (hy.prodMk (hHw.mul hsig))

private lemma continuous_prodToPosTarget {ε : ℝ} (hε : 0 < ε) :
    Continuous (prodToPosTarget hε) :=
  Continuous.subtype_mk (continuous_prodToPosTargetVal ε) (prodToPosTargetVal_mem hε)

private noncomputable def posTargetHomeomorphProd {ε : ℝ} (hε : 0 < ε) :
    firstExpPosTarget ε ≃ₜ HeisVec where
  toFun q :=
    (Real.log (q.1.1 + q.1.2.1), Real.log (q.1.1 - q.1.2.1),
     Real.log (q.1.2.2 / (posTargetUpper ε q.1.1 q.1.2.1 - q.1.2.2)))
  invFun := prodToPosTarget hε
  left_inv q := by
    obtain ⟨habs, hz1, hz2⟩ := q.2
    have hsum : 0 < q.1.1 + q.1.2.1 := by linarith [(abs_lt.mp habs).1]
    have hdiff : 0 < q.1.1 - q.1.2.1 := by linarith [(abs_lt.mp habs).2]
    have hHdiff : 0 < posTargetUpper ε q.1.1 q.1.2.1 - q.1.2.2 := sub_pos.mpr hz2
    apply Subtype.ext; dsimp only [prodToPosTarget, prodToPosTargetVal]
    rw [Real.exp_log hsum, Real.exp_log hdiff]
    have hx_eq : (q.1.1 + q.1.2.1 + (q.1.1 - q.1.2.1)) / 2 = q.1.1 := by ring
    have hy_eq : (q.1.1 + q.1.2.1 - (q.1.1 - q.1.2.1)) / 2 = q.1.2.1 := by ring
    rw [hx_eq, hy_eq, Real.exp_log (div_pos hz1 hHdiff)]
    ext <;> [rfl; rfl; (field_simp [hHdiff.ne']; ring)]
  right_inv w := by
    have he1 : 0 < Real.exp w.1 := Real.exp_pos _
    have he2 : 0 < Real.exp w.2.1 := Real.exp_pos _
    have he3 : 0 < Real.exp w.2.2 := Real.exp_pos _
    dsimp only [prodToPosTarget, prodToPosTargetVal]
    have hsum : (Real.exp w.1 + Real.exp w.2.1) / 2 + (Real.exp w.1 - Real.exp w.2.1) / 2 =
        Real.exp w.1 := by ring
    have hdiff : (Real.exp w.1 + Real.exp w.2.1) / 2 - (Real.exp w.1 - Real.exp w.2.1) / 2 =
        Real.exp w.2.1 := by ring
    rw [hsum, hdiff, Real.log_exp, Real.log_exp]
    have habs : |(Real.exp w.1 - Real.exp w.2.1) / 2| <
        (Real.exp w.1 + Real.exp w.2.1) / 2 := by
      rw [abs_lt]; constructor <;> linarith
    have hHne := (posTargetUpper_pos hε habs).ne'
    set Hv := posTargetUpper ε ((Real.exp w.1 + Real.exp w.2.1) / 2)
      ((Real.exp w.1 - Real.exp w.2.1) / 2)
    have hfrac : (Hv * (Real.exp w.2.2 / (1 + Real.exp w.2.2))) /
        (Hv - Hv * (Real.exp w.2.2 / (1 + Real.exp w.2.2))) = Real.exp w.2.2 := by
      field_simp [hHne, (show 1 + Real.exp w.2.2 ≠ 0 by linarith)]; ring
    rw [hfrac, Real.log_exp]
  continuous_toFun := by
    have hH_cont : Continuous (fun q : firstExpPosTarget ε ↦ posTargetUpper ε q.1.1 q.1.2.1) :=
      (continuousOn_posTargetUpper ε).comp_continuous continuous_subtype_val fun q ↦ q.2.1
    have hc1 : Continuous (fun q : firstExpPosTarget ε ↦ Real.log (q.1.1 + q.1.2.1)) :=
      Continuous.log (by fun_prop) fun q ↦ by linarith [(abs_lt.mp q.2.1).1]
    have hc2 : Continuous (fun q : firstExpPosTarget ε ↦ Real.log (q.1.1 - q.1.2.1)) :=
      Continuous.log (by fun_prop) fun q ↦ by linarith [(abs_lt.mp q.2.1).2]
    have hc3 : Continuous (fun q : firstExpPosTarget ε ↦
        Real.log (q.1.2.2 / (posTargetUpper ε q.1.1 q.1.2.1 - q.1.2.2))) := by
      have hnum : Continuous (fun q : firstExpPosTarget ε ↦ q.1.2.2) := by fun_prop
      refine Continuous.log (hnum.div (hH_cont.sub hnum) fun q ↦
        (sub_pos.mpr q.2.2.2).ne') fun q ↦ (div_pos q.2.2.1 (sub_pos.mpr q.2.2.2)).ne'
    exact hc1.prodMk (hc2.prodMk hc3)
  continuous_invFun := continuous_prodToPosTarget hε

private lemma simplyConnectedSpace_firstExpPosTarget {ε : ℝ} (hε : 0 < ε) :
    SimplyConnectedSpace (firstExpPosTarget ε) :=
  (posTargetHomeomorphProd hε).toHomotopyEquiv.simplyConnectedSpace

/-- **Proposition 4(2) (`prop:diff`, global homeomorphism)**: for `0 < ε`, the exponential mapping
`(θ, φ, τ) ↦ firstExpTau ε θ φ τ` defines a global homeomorphism `firstExpDomain ≃ₜ
firstExpPosTarget ε` (`N ≃ₜ D_+`). -/
def firstExpHomeomorph {ε : ℝ} (hε : 0 < ε) : firstExpDomain ≃ₜ firstExpPosTarget ε :=
  have : PathConnectedSpace firstExpDomain := pathConnectedSpace_firstExpDomain
  have : SimplyConnectedSpace (firstExpPosTarget ε) := simplyConnectedSpace_firstExpPosTarget hε
  (isLocalHomeomorph_firstExpTauRestrict hε).toHomeomorphOfIsProperMap (isProperMap_firstExpTau hε)

/-- Pointwise evaluation of `firstExpHomeomorph`. -/
@[simp] lemma firstExpHomeomorph_apply {ε : ℝ} (hε : 0 < ε) (ν : firstExpDomain) :
    (firstExpHomeomorph hε ν : HeisVec) = firstExpTau ε ν.1.1 ν.1.2.1 ν.1.2.2 := by
  unfold firstExpHomeomorph; rfl

/-- **Proposition 4(2) (`prop:diff`, bijectivity)**: for `0 < ε`, `(θ, φ, τ) ↦ firstExpTau ε θ φ τ`
is a bijection from `firstExpDomain` (`N`) onto `firstExpPosTarget ε` (`D_+`). -/
theorem firstExpTau_bijective_posTarget {ε : ℝ} (hε : 0 < ε) :
    BijOn (fun ν : HeisVec ↦ firstExpTau ε ν.1 ν.2.1 ν.2.2)
      firstExpDomain (firstExpPosTarget ε) := by
  refine ⟨fun ν hν ↦ firstExpTau_mapsTo_posTarget hε hν, ?_, ?_⟩
  · intro ν₁ hν₁ ν₂ hν₂ heq
    have hsub : firstExpHomeomorph hε ⟨ν₁, hν₁⟩ = firstExpHomeomorph hε ⟨ν₂, hν₂⟩ :=
      Subtype.ext heq
    exact congrArg Subtype.val ((firstExpHomeomorph hε).injective hsub)
  · intro q hq
    obtain ⟨ν, hν⟩ := (firstExpHomeomorph hε).surjective ⟨q, hq⟩
    exact ⟨ν.1, ν.2, congrArg Subtype.val hν⟩

/-- Real-analytic (`ContDiffOn ℝ ω`) regularity of `(θ, φ, τ) ↦ firstExpTau ε θ φ τ` on
`firstExpDomain` for `0 < ε`. -/
theorem contDiffOn_firstExpTau_domain {ε : ℝ} (hε : 0 < ε) :
    ContDiffOn ℝ ω (fun ν : HeisVec ↦ firstExpTau ε ν.1 ν.2.1 ν.2.2) firstExpDomain := by
  intro ν hν
  have hb : Real.sinh ν.1 * Real.sin ν.2.1 ≠ 0 := (firstExpDomain_b_pos hν).ne'
  exact (contDiffAt_and_hasStrictFDerivAt_firstExpTau hε.ne' hb).1.contDiffWithinAt

/-- Real-analytic (`ContDiffOn ℝ ω`) regularity of the inverse exponential map
`q ↦ ((firstExpHomeomorph hε).symm ⟨q, _⟩).1` on `firstExpPosTarget ε` for `0 < ε`. -/
theorem contDiffOn_firstExpHomeomorph_symm {ε : ℝ} (hε : 0 < ε) :
    ∀ q ∈ firstExpPosTarget ε,
      ∃ U ∈ 𝓝 q, ∃ g : HeisVec → HeisVec,
        ContDiffAt ℝ ω g q ∧
        ∀ y (hy : y ∈ firstExpPosTarget ε), y ∈ U →
          g y = ((firstExpHomeomorph hε).symm ⟨y, hy⟩).1 := by
  intro q hq
  let ν : firstExpDomain := (firstExpHomeomorph hε).symm ⟨q, hq⟩
  have hν_eq : firstExpTau ε ν.1.1 ν.1.2.1 ν.1.2.2 = q :=
    congrArg Subtype.val ((firstExpHomeomorph hε).apply_symm_apply ⟨q, hq⟩)
  have hb : Real.sinh ν.1.1 * Real.sin ν.1.2.1 ≠ 0 := (firstExpDomain_b_pos ν.2).ne'
  obtain ⟨_, hstrict⟩ := contDiffAt_and_hasStrictFDerivAt_firstExpTau hε.ne' hb
  have hdet_ne : (jacMatrix3 (firstExpTauFDeriv ε ν.1.1 ν.1.2.1 ν.1.2.2)).det ≠ 0 := by
    rw [jacMatrix3_firstExpTauFDeriv_det ε ν.1.1 ν.1.2.1 ν.1.2.2 hb]
    exact firstExpTauJacobian_ne_zero hε hb ν.2.2.2.ne'
  let L_equiv := continuousLinearEquivOfJacMatrix3DetNeZero
    (firstExpTauFDeriv ε ν.1.1 ν.1.2.1 ν.1.2.2) hdet_ne
  have hstrict' : HasStrictFDerivAt (fun p : HeisVec ↦ firstExpTau ε p.1 p.2.1 p.2.2)
      (L_equiv : HeisVec →L[ℝ] HeisVec) ν.1 := by
    convert hstrict
    exact continuousLinearEquivOfJacMatrix3DetNeZero_coe _ hdet_ne
  let e₀ := hstrict'.toOpenPartialHomeomorph (fun p : HeisVec ↦ firstExpTau ε p.1 p.2.1 p.2.2)
  have hν_src : ν.1 ∈ e₀.source := hstrict'.mem_toOpenPartialHomeomorph_source
  have hν_eq' : e₀ ν.1 = q := hν_eq
  have hq_tgt : q ∈ e₀.target := hν_eq' ▸ e₀.map_source hν_src
  have he₀_q : e₀.symm q = ν.1 := hν_eq' ▸ e₀.left_inv hν_src
  have hcd_at_ν : ContDiffAt ℝ ω (fun p : HeisVec ↦ firstExpTau ε p.1 p.2.1 p.2.2) ν.1 :=
    (contDiffOn_firstExpTau_domain hε).contDiffAt (isOpen_firstExpDomain.mem_nhds ν.2)
  have hsymm_cd : ContDiffAt ℝ ω e₀.symm q :=
    hstrict'.contDiffAt_toOpenPartialHomeomorph_symm hq_tgt (by rwa [he₀_q])
  let V_sub : Set (firstExpPosTarget ε) :=
    (firstExpHomeomorph hε).symm ⁻¹' (Subtype.val ⁻¹' e₀.source)
  have hV_sub_open : IsOpen V_sub :=
    (e₀.open_source.preimage continuous_subtype_val).preimage
      (firstExpHomeomorph hε).symm.continuous
  obtain ⟨W, hW_open, hVW⟩ := isOpen_induced_iff.mp hV_sub_open
  refine ⟨e₀.target ∩ W, (e₀.open_target.inter hW_open).mem_nhds ⟨hq_tgt, ?_⟩, e₀.symm,
    hsymm_cd, fun y hy hyU ↦ ?_⟩
  · have hqV : (⟨q, hq⟩ : firstExpPosTarget ε) ∈ V_sub := hν_src
    rwa [← hVW] at hqV
  · have hyV : (⟨y, hy⟩ : firstExpPosTarget ε) ∈ V_sub := by
      rw [← hVW]; exact hyU.2
    let μ : firstExpDomain := (firstExpHomeomorph hε).symm ⟨y, hy⟩
    have hμ_src : μ.1 ∈ e₀.source := hyV
    have hμ_eq : e₀ μ.1 = y :=
      congrArg Subtype.val ((firstExpHomeomorph hε).apply_symm_apply ⟨y, hy⟩)
    calc e₀.symm y = e₀.symm (e₀ μ.1) := by rw [hμ_eq]
      _ = μ.1 := e₀.left_inv hμ_src

end Papers.arxiv_2511_19140
