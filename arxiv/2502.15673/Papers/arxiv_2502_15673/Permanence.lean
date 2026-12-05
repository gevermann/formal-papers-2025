module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Blanc, Alice Contat, "Blow-up
   rate of solution to generalised Blasius equation", arXiv:2502.15673,
   https://arxiv.org/abs/2502.15673. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15673.LotkaVolterra

import Mathlib.Analysis.ODE.Gronwall

/-!
# Permanence, Hofbauer–Jansen Theory, and Cesàro Convergence (`arxiv-2502.15673`)

Formalization of Hofbauer's average Lyapunov function method (`prop:hofbauer`, lines 816–849),
Jansen's permanence theorem (lines 851–914), and `prop:lessbasic` part 2 (all-dimension
permanence and Cesàro convergence $t^{-1} \int_0^t w(s)\,ds \to w^*$, lines 659–663 and 716–756)
for the generalized Blasius Lotka–Volterra system of Guillaume Blanc and Alice Contat,
*Blow-up rate of solution to generalised Blasius equation*
(`blasiusVbis.tex`).

## Main declarations

- **Compact coordinate boxes and continuous dependence**:
  - `ODE.lvBox`, `ODE.lvBox_def`, `ODE.mem_lvBox_iff`, `ODE.lvBox_subset_lvNonnegOrthant`,
    `ODE.isCompact_lvBox`, `ODE.isClosed_lvBox`, `ODE.lipschitzOnWith_lvField_lvBox`,
    `ODE.isGlobalForwardODESol_mem_lvBox`, `ODE.continuousDependence_lvField`,
    `ODE.exists_delta_integral_lvPsi_gt`, `ODE.exists_delta_integral_lvPsi_pos`.
- **Hofbauer's average Lyapunov function theorem (`prop:hofbauer`)**:
  - `ODE.mem_sdiff_lvPosOrthant_iff`, `ODE.lv_hofbauer_permanence`.
- **Jansen's permanence theorem**:
  - `ODE.lv_jansen_permanence`.
- **All-dimension permanence and Cesàro limit (`prop:lessbasic` part 2)**:
  - `ODE.prop_lessbasic_permanence`, `ODE.prop_lessbasic_cesaro`,
    `ODE.prop_lessbasic_cesaro_coord`, `ODE.prop_lessbasic`.
- **Beyond Goh's `d ≤ 10` barrier witness**:
  - `ODE.lv_cesaro_d11_witness`.

## Source correspondence

- Lines 801–849 (`prop:hofbauer`): `ODE.lvBox`, `ODE.continuousDependence_lvField`,
  `ODE.exists_delta_integral_lvPsi_pos`, `ODE.lv_hofbauer_permanence`.
- Lines 851–914 (Jansen's theorem): `ODE.exists_delta_integral_lvPsi_gt`,
  `ODE.lv_jansen_permanence`.
- Lines 655–664 & 716–756 (`prop:lessbasic` part 2): `ODE.prop_lessbasic_permanence`,
  `ODE.prop_lessbasic_cesaro`, `ODE.prop_lessbasic_cesaro_coord`, `ODE.prop_lessbasic`.
-/

@[expose] public section

open Filter Matrix MeasureTheory Set ODE
open scoped Matrix NNReal Topology

namespace Papers.arxiv_2502_15673.ODE

/-! ## 1. Compact Boxes, Lipschitz Bounds, and Continuous Dependence -/

/-- Closed coordinate box `[0, C]^d` inside `Fin d → ℝ`. -/
def lvBox (d : ℕ) (C : ℝ) : Set (Fin d → ℝ) :=
  {w | ∀ i, 0 ≤ w i ∧ w i ≤ C}

/-- Definitional equation for `ODE.lvBox`. -/
lemma lvBox_def (d : ℕ) (C : ℝ) : lvBox d C = {w | ∀ i, 0 ≤ w i ∧ w i ≤ C} := rfl

/-- Membership characterization for `ODE.lvBox`. -/
@[simp, grind =]
theorem mem_lvBox_iff {d : ℕ} {C : ℝ} {w : Fin d → ℝ} :
    w ∈ lvBox d C ↔ ∀ i, 0 ≤ w i ∧ w i ≤ C :=
  Iff.rfl

/-- Every coordinate box `ODE.lvBox d C` is contained in `ODE.lvNonnegOrthant d`. -/
theorem lvBox_subset_lvNonnegOrthant (d : ℕ) (C : ℝ) :
    lvBox d C ⊆ lvNonnegOrthant d := by
  intro w hw
  rw [mem_lvNonnegOrthant_iff]
  intro i
  exact (mem_lvBox_iff.mp hw i).1

/-- Every coordinate box `ODE.lvBox d C` is compact. -/
theorem isCompact_lvBox (d : ℕ) (C : ℝ) : IsCompact (lvBox d C) := by
  have heq : lvBox d C = Set.univ.pi (fun _ : Fin d ↦ Icc (0 : ℝ) C) := by
    ext w
    simp only [mem_lvBox_iff, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc]
  rw [heq]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Every coordinate box `ODE.lvBox d C` is closed. -/
theorem isClosed_lvBox (d : ℕ) (C : ℝ) : IsClosed (lvBox d C) :=
  (isCompact_lvBox d C).isClosed

/-- Explicit quadratic Lipschitz constant for `ODE.lvField d` on `ODE.lvBox d C`. -/
theorem lipschitzOnWith_lvField_lvBox (d : ℕ) (C : ℝ) :
    LipschitzOnWith (6 * max C 0 + 1).toNNReal (lvField d) (lvBox d C) := by
  let L : ℝ≥0 := (6 * max C 0 + 1).toNNReal
  have hL_coe : (L : ℝ) = 6 * max C 0 + 1 := Real.coe_toNNReal _ (by positivity)
  refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, hL_coe]
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity) (norm_nonneg (u - v)))]
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs]
  have hC0 : 0 ≤ C := (mem_lvBox_iff.mp hu i).1.trans (mem_lvBox_iff.mp hu i).2
  have hmaxC : max C 0 = C := max_eq_left hC0
  have hub : ∀ k : Fin d, |u k| ≤ C := fun k ↦
    abs_le.mpr ⟨by linarith [(mem_lvBox_iff.mp hu k).1], (mem_lvBox_iff.mp hu k).2⟩
  have hdiff : ∀ k : Fin d, |u k - v k| ≤ ‖u - v‖ := fun k ↦ by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (u - v) k
  have hvb : ∀ k : Fin d, |v k| ≤ C := fun k ↦
    abs_le.mpr ⟨by linarith [(mem_lvBox_iff.mp hv k).1], (mem_lvBox_iff.mp hv k).2⟩
  let j0 : Fin d := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
  by_cases hlt : i.1 + 1 < d
  · let j1 : Fin d := ⟨i.1 + 1, hlt⟩
    rw [lvField_apply_of_lt u hlt, lvField_apply_of_lt v hlt]
    have hsplit : u i * (u j1 - u j0 - u i) - v i * (v j1 - v j0 - v i) =
        (u i - v i) * (u j1 - u j0 - u i) +
          v i * ((u j1 - v j1) - (u j0 - v j0) - (u i - v i)) := by
      ring
    have ha1 : |u j1 - u j0 - u i| ≤ |u j1| + |u j0| + |u i| := by
      linarith [abs_sub (u j1 - u j0) (u i), abs_sub (u j1) (u j0)]
    have ha2 : |(u j1 - v j1) - (u j0 - v j0) - (u i - v i)| ≤
        |u j1 - v j1| + |u j0 - v j0| + |u i - v i| := by
      linarith [abs_sub ((u j1 - v j1) - (u j0 - v j0)) (u i - v i),
        abs_sub (u j1 - v j1) (u j0 - v j0)]
    rw [hsplit]
    calc
      |(u i - v i) * (u j1 - u j0 - u i) +
          v i * ((u j1 - v j1) - (u j0 - v j0) - (u i - v i))|
        ≤ |(u i - v i) * (u j1 - u j0 - u i)| +
            |v i * ((u j1 - v j1) - (u j0 - v j0) - (u i - v i))| := abs_add_le _ _
      _ = |u i - v i| * |u j1 - u j0 - u i| +
            |v i| * |(u j1 - v j1) - (u j0 - v j0) - (u i - v i)| := by
          rw [abs_mul, abs_mul]
      _ ≤ ‖u - v‖ * (|u j1| + |u j0| + |u i|) +
            C * (|u j1 - v j1| + |u j0 - v j0| + |u i - v i|) := by
          gcongr
          · exact hdiff i
          · exact hvb i
      _ ≤ ‖u - v‖ * (C + C + C) + C * (‖u - v‖ + ‖u - v‖ + ‖u - v‖) := by
          gcongr
          · exact hub j1
          · exact hub j0
          · exact hub i
          · exact hdiff j1
          · exact hdiff j0
          · exact hdiff i
      _ ≤ (6 * max C 0 + 1) * ‖u - v‖ := by
          rw [hmaxC]
          linarith [norm_nonneg (u - v)]
  · rw [lvField_apply_of_not_lt u hlt, lvField_apply_of_not_lt v hlt]
    have hsplit : u i * (1 - u j0 - u i) - v i * (1 - v j0 - v i) =
        (u i - v i) * (1 - u j0 - u i) + v i * (-(u j0 - v j0) - (u i - v i)) := by
      ring
    have ha1 : |1 - u j0 - u i| ≤ 1 + |u j0| + |u i| := by
      linarith [abs_sub (1 - u j0) (u i), abs_sub (1 : ℝ) (u j0),
        show |(1 : ℝ)| = 1 from abs_one]
    have ha2 : |-(u j0 - v j0) - (u i - v i)| ≤ |u j0 - v j0| + |u i - v i| := by
      have heq : -(u j0 - v j0) - (u i - v i) = -((u j0 - v j0) + (u i - v i)) := by ring
      rw [heq, abs_neg]
      exact abs_add_le _ _
    rw [hsplit]
    calc
      |(u i - v i) * (1 - u j0 - u i) + v i * (-(u j0 - v j0) - (u i - v i))|
        ≤ |(u i - v i) * (1 - u j0 - u i)| +
            |v i * (-(u j0 - v j0) - (u i - v i))| := abs_add_le _ _
      _ = |u i - v i| * |1 - u j0 - u i| +
            |v i| * |-(u j0 - v j0) - (u i - v i)| := by
          rw [abs_mul, abs_mul]
      _ ≤ ‖u - v‖ * (1 + |u j0| + |u i|) +
            C * (|u j0 - v j0| + |u i - v i|) := by
          gcongr
          · exact hdiff i
          · exact hvb i
      _ ≤ ‖u - v‖ * (1 + C + C) + C * (‖u - v‖ + ‖u - v‖) := by
          gcongr
          · exact hub j0
          · exact hub i
          · exact hdiff j0
          · exact hdiff i
      _ ≤ (6 * max C 0 + 1) * ‖u - v‖ := by
          rw [hmaxC]
          nlinarith [norm_nonneg (u - v)]

/-- Any global forward solution of `ODE.lvField d` starting in `ODE.lvBox d C` (with `1 ≤ C`)
remains in `ODE.lvBox d C` for all `t ≥ 0`. -/
theorem isGlobalForwardODESol_mem_lvBox {d : ℕ} (hd : 1 ≤ d) {C : ℝ} (hC : 1 ≤ C)
    {x₀ : Fin d → ℝ} (hx₀ : x₀ ∈ lvBox d C) {x : ℝ → Fin d → ℝ}
    (hx : IsGlobalForwardODESol (lvField d) univ x₀ x) :
    ∀ t ∈ Ici 0, x t ∈ lvBox d C := by
  have hprop := (isGlobalForwardODESol_lvField_properties hd
    (lvBox_subset_lvNonnegOrthant d C hx₀) hx).2
  intro t ht
  rw [mem_lvBox_iff]
  intro i
  obtain ⟨hnn, hle, _⟩ := hprop t ht i
  have hsup : Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ x₀ ≤ C :=
    Finset.sup'_le _ _ fun j _ ↦ (mem_lvBox_iff.mp hx₀ j).2
  exact ⟨hnn, hle.trans (max_le hsup hC)⟩

/-- **Continuous dependence on initial conditions**: for any `x₀ ∈ lvBox d C`, horizon `τ : ℝ`,
and tolerance `ε > 0`, there exists `δ > 0` such that any two global forward solutions `x` (from
`x₀`) and `y` (from `y₀ ∈ lvNonnegOrthant d` with `‖y₀ - x₀‖ < δ`) satisfy `‖y t - x t‖ ≤ ε` for
all `t ∈ [0, τ]`. -/
theorem continuousDependence_lvField {d : ℕ} (hd : 1 ≤ d) {C : ℝ} {x₀ : Fin d → ℝ}
    (hx₀ : x₀ ∈ lvBox d C) {τ ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {y₀ : Fin d → ℝ}, y₀ ∈ lvNonnegOrthant d → ‖y₀ - x₀‖ < δ →
      ∀ {x y : ℝ → Fin d → ℝ},
        IsGlobalForwardODESol (lvField d) univ x₀ x →
        IsGlobalForwardODESol (lvField d) univ y₀ y →
        ∀ t ∈ Icc 0 τ, ‖y t - x t‖ ≤ ε := by
  let B : ℝ := max C (‖x₀‖ + 1) + 1
  have hB1 : 1 ≤ B := by
    have : 0 ≤ ‖x₀‖ := norm_nonneg x₀
    dsimp [B]
    linarith [le_max_right C (‖x₀‖ + 1)]
  have hx₀_B : x₀ ∈ lvBox d B := by
    rw [mem_lvBox_iff]
    intro i
    have hxi := mem_lvBox_iff.mp hx₀ i
    refine ⟨hxi.1, hxi.2.trans ?_⟩
    dsimp [B]
    linarith [le_max_left C (‖x₀‖ + 1)]
  let L : ℝ≥0 := (6 * max B 0 + 1).toNNReal
  have hL_lip : LipschitzOnWith L (lvField d) (lvBox d B) := lipschitzOnWith_lvField_lvBox d B
  have hexp_pos : 0 < Real.exp ((L : ℝ) * τ) := Real.exp_pos _
  refine ⟨min 1 (ε / Real.exp ((L : ℝ) * τ)), lt_min zero_lt_one (div_pos hε hexp_pos),
    fun {y₀} hy₀ hy₀_lt {x y} hx hy t ht ↦ ?_⟩
  have hy₀_lt1 : ‖y₀ - x₀‖ < 1 := hy₀_lt.trans_le (min_le_left _ _)
  have hy₀_B : y₀ ∈ lvBox d B := by
    rw [mem_lvBox_iff]
    intro i
    refine ⟨mem_lvNonnegOrthant_iff.mp hy₀ i, ?_⟩
    have hx_norm : x₀ i ≤ ‖x₀‖ := by
      have h1 := norm_le_pi_norm x₀ i
      rw [Real.norm_eq_abs] at h1
      exact (le_abs_self _).trans h1
    have hdiff_norm : y₀ i - x₀ i ≤ ‖y₀ - x₀‖ := by
      have h1 := norm_le_pi_norm (y₀ - x₀) i
      rw [Pi.sub_apply, Real.norm_eq_abs] at h1
      exact (le_abs_self _).trans h1
    have hleB : ‖x₀‖ + 1 ≤ B := by
      dsimp [B]
      linarith [le_max_right C (‖x₀‖ + 1)]
    linarith
  have hx_box : ∀ s ∈ Ico 0 τ, x s ∈ lvBox d B := fun s hs ↦
    isGlobalForwardODESol_mem_lvBox hd hB1 hx₀_B hx s hs.1
  have hy_box : ∀ s ∈ Ico 0 τ, y s ∈ lvBox d B := fun s hs ↦
    isGlobalForwardODESol_mem_lvBox hd hB1 hy₀_B hy s hs.1
  have hgron := dist_le_of_trajectories_ODE_of_mem
    (v := fun _ ↦ lvField d) (s := fun _ ↦ lvBox d B) (K := L)
    (fun _ _ ↦ hL_lip)
    (hy.continuousOn.mono Icc_subset_Ici_self)
    (fun s hs ↦ hy.hasDerivWithinAt_Ici hs.1)
    hy_box
    (hx.continuousOn.mono Icc_subset_Ici_self)
    (fun s hs ↦ hx.hasDerivWithinAt_Ici hs.1)
    hx_box
    (by rw [hy.apply_zero, hx.apply_zero, dist_eq_norm])
    t ht
  rw [dist_eq_norm, sub_zero] at hgron
  have hexp_le : Real.exp ((L : ℝ) * t) ≤ Real.exp ((L : ℝ) * τ) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 L.coe_nonneg)
  have hmul_le : ‖y₀ - x₀‖ * Real.exp ((L : ℝ) * t) ≤
      (ε / Real.exp ((L : ℝ) * τ)) * Real.exp ((L : ℝ) * τ) := by
    refine mul_le_mul (hy₀_lt.le.trans (min_le_right _ _)) hexp_le (Real.exp_pos _).le ?_
    exact (div_pos hε hexp_pos).le
  rw [div_mul_cancel₀ _ hexp_pos.ne'] at hmul_le
  exact hgron.trans hmul_le

private lemma continuous_lvProd (d : ℕ) : Continuous (lvProd d) := by
  have heq : lvProd d = fun w ↦ ∏ i : Fin d, w i := funext (lvProd_def d)
  rw [heq]
  exact continuous_finsetProd Finset.univ fun i _ ↦ continuous_apply i

private lemma continuous_lvPsi {d : ℕ} (hd : 1 ≤ d) : Continuous (lvPsi d) := by
  have heq : lvPsi d = fun w ↦ 1 - (d + 1 : ℝ) * w ⟨0, hd⟩ := funext (lvPsi_apply_pos hd)
  rw [heq]
  exact continuous_const.sub (continuous_const.mul (continuous_apply (ι := Fin d) ⟨0, hd⟩))

private lemma intervalIntegrable_lvPsi {d : ℕ} (hd : 1 ≤ d) {x₀ : Fin d → ℝ}
    {x : ℝ → Fin d → ℝ} (hx : IsGlobalForwardODESol (lvField d) univ x₀ x)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun s ↦ lvPsi d (x s)) volume a b := by
  have hcont : ContinuousOn (fun s ↦ lvPsi d (x s)) (Ici 0) :=
    (continuous_lvPsi hd).comp_continuousOn hx.continuousOn
  have hsub : uIcc a b ⊆ Ici 0 := fun _ hmem ↦ (le_min ha hb).trans hmem.1
  exact (hcont.mono hsub).intervalIntegrable

/-- **Openness of the lower integral bound on `lvPsi`**: if a global forward solution `x` from
`x₀ ∈ ODE.lvNonnegOrthant d` satisfies `α < ∫ s in (0 : ℝ)..τ, ODE.lvPsi d (x s)` (`τ ≥ 0`), then
there exists `δ > 0` such that every global forward solution `y` starting in
`ODE.lvNonnegOrthant d ∩ Metric.ball x₀ δ` also satisfies `α < ∫ s in (0 : ℝ)..τ, lvPsi d (y s)`. -/
theorem exists_delta_integral_lvPsi_gt {d : ℕ} (hd : 1 ≤ d) {x₀ : Fin d → ℝ}
    (hx₀ : x₀ ∈ lvNonnegOrthant d) {x : ℝ → Fin d → ℝ}
    (hx : IsGlobalForwardODESol (lvField d) univ x₀ x) {τ α : ℝ} (hτ : 0 ≤ τ)
    (hα : α < ∫ s in (0 : ℝ)..τ, lvPsi d (x s)) :
    ∃ δ > 0, ∀ {y₀ : Fin d → ℝ}, y₀ ∈ lvNonnegOrthant d ∩ Metric.ball x₀ δ →
      ∀ {y : ℝ → Fin d → ℝ}, IsGlobalForwardODESol (lvField d) univ y₀ y →
        α < ∫ s in (0 : ℝ)..τ, lvPsi d (y s) := by
  let C : ℝ := Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ x₀
  have hx₀_box : x₀ ∈ lvBox d C := fun i ↦
    ⟨mem_lvNonnegOrthant_iff.mp hx₀ i, Finset.le_sup' x₀ (Finset.mem_univ i)⟩
  let gap : ℝ := (∫ s in (0 : ℝ)..τ, lvPsi d (x s)) - α
  have hgap : 0 < gap := sub_pos.mpr hα
  let η : ℝ := gap / (2 * ((d : ℝ) + 1) * (τ + 1))
  have hη : 0 < η := by positivity
  obtain ⟨δ, hδ, hdep⟩ := continuousDependence_lvField hd hx₀_box hη
  refine ⟨δ, hδ, fun {y₀} hy₀ {y} hy ↦ ?_⟩
  have hy_close := hdep hy₀.1 (by simpa [Metric.mem_ball, dist_eq_norm] using hy₀.2) hx hy
  have hpt : ∀ s ∈ Icc 0 τ, lvPsi d (x s) - ((d : ℝ) + 1) * η ≤ lvPsi d (y s) := by
    intro s hs
    rw [lvPsi_apply_pos hd, lvPsi_apply_pos hd]
    have hcoord : |y s ⟨0, hd⟩ - x s ⟨0, hd⟩| ≤ η := by
      have h1 := norm_le_pi_norm (y s - x s) ⟨0, hd⟩
      rw [Pi.sub_apply, Real.norm_eq_abs] at h1
      exact h1.trans (hy_close s hs)
    have hle : y s ⟨0, hd⟩ - x s ⟨0, hd⟩ ≤ η := (le_abs_self _).trans hcoord
    nlinarith [show (0 : ℝ) < (d : ℝ) + 1 by positivity]
  have hint_x := intervalIntegrable_lvPsi hd hx le_rfl hτ
  have hint_y := intervalIntegrable_lvPsi hd hy le_rfl hτ
  have hint_const : IntervalIntegrable (fun _ : ℝ ↦ ((d : ℝ) + 1) * η) volume 0 τ :=
    intervalIntegrable_const
  have hmono := intervalIntegral.integral_mono_on hτ (hint_x.sub hint_const) hint_y hpt
  rw [intervalIntegral.integral_sub hint_x hint_const, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul] at hmono
  have htau_lt : τ * (((d : ℝ) + 1) * η) < gap := by
    have hden : 2 * ((d : ℝ) + 1) * (τ + 1) ≠ 0 := by positivity
    have heq : τ * (((d : ℝ) + 1) * η) = (τ / (2 * (τ + 1))) * gap := by
      dsimp [η]
      field_simp [hden]
    rw [heq]
    have hfrac : τ / (2 * (τ + 1)) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    nlinarith
  linarith

/-- Specialization of `ODE.exists_delta_integral_lvPsi_gt` at `α = 0`: if `0 < ∫_0^τ ψ(x(s)) ds`,
then the same strict positivity holds on `ODE.lvNonnegOrthant d ∩ Metric.ball x₀ δ`. -/
theorem exists_delta_integral_lvPsi_pos {d : ℕ} (hd : 1 ≤ d) {x₀ : Fin d → ℝ}
    (hx₀ : x₀ ∈ lvNonnegOrthant d) {x : ℝ → Fin d → ℝ}
    (hx : IsGlobalForwardODESol (lvField d) univ x₀ x) {τ : ℝ} (hτ : 0 ≤ τ)
    (hpos : 0 < ∫ s in (0 : ℝ)..τ, lvPsi d (x s)) :
    ∃ δ > 0, ∀ {y₀ : Fin d → ℝ}, y₀ ∈ lvNonnegOrthant d ∩ Metric.ball x₀ δ →
      ∀ {y : ℝ → Fin d → ℝ}, IsGlobalForwardODESol (lvField d) univ y₀ y →
        0 < ∫ s in (0 : ℝ)..τ, lvPsi d (y s) :=
  exists_delta_integral_lvPsi_gt hd hx₀ hx hτ hpos

/-! ## 2. Hofbauer's Average Lyapunov Function Theorem (`prop:hofbauer`) -/

/-- A point in `ODE.lvNonnegOrthant d` lies on the boundary `∂(ℝ₊^d)` iff at least one coordinate
vanishes. -/
theorem mem_sdiff_lvPosOrthant_iff {d : ℕ} {w : Fin d → ℝ} :
    w ∈ lvNonnegOrthant d \ lvPosOrthant d ↔ w ∈ lvNonnegOrthant d ∧ ∃ i, w i = 0 := by
  simp only [Set.mem_sdiff, mem_lvNonnegOrthant_iff, mem_lvPosOrthant_iff, not_forall, not_lt]
  refine ⟨fun ⟨hnn, i, hi⟩ ↦ ⟨hnn, i, le_antisymm hi (hnn i)⟩,
    fun ⟨hnn, i, hi⟩ ↦ ⟨hnn, i, hi.le⟩⟩

private lemma hofbauer_finite_cover {d : ℕ} (hd : 1 ≤ d)
    (hhof : ∀ w₀ ∈ lvNonnegOrthant d \ lvPosOrthant d,
      ∀ w : ℝ → Fin d → ℝ, IsGlobalForwardODESol (lvField d) univ w₀ w →
        ∃ τ > 0, 0 < ∫ s in (0 : ℝ)..τ, lvPsi d (w s))
    (C : ℝ) (hC : 1 ≤ C) (P0 : ℝ) (hP0 : 0 < P0) :
    ∃ (s : Finset (Fin d → ℝ)) (τ : (Fin d → ℝ) → ℝ) (δ : (Fin d → ℝ) → ℝ),
      s.Nonempty ∧
      (∀ z ∈ s, 0 < τ z ∧ 0 < δ z ∧
        ∀ {y₀ : Fin d → ℝ}, y₀ ∈ lvNonnegOrthant d ∩ Metric.ball z (δ z) →
          ∀ {y : ℝ → Fin d → ℝ}, IsGlobalForwardODESol (lvField d) univ y₀ y →
            0 < ∫ r in (0 : ℝ)..τ z, lvPsi d (y r)) ∧
      ∃ ε ∈ Ioo 0 P0,
        {x ∈ lvBox d C | lvProd d x ≤ ε} ⊆ ⋃ z ∈ s, Metric.ball z (δ z) := by
  classical
  let K : Set (Fin d → ℝ) := (lvNonnegOrthant d \ lvPosOrthant d) ∩ lvBox d C
  have hK_cl_bdy : IsClosed (lvNonnegOrthant d \ lvPosOrthant d) :=
    (isClosed_lvNonnegOrthant d).inter (isOpen_lvPosOrthant d).isClosed_compl
  have hK_comp : IsCompact K := (isCompact_lvBox d C).inter_left hK_cl_bdy
  have h0K : (0 : Fin d → ℝ) ∈ K := by
    refine ⟨mem_sdiff_lvPosOrthant_iff.mpr ⟨fun _ ↦ le_rfl, ⟨0, hd⟩, rfl⟩, ?_⟩
    rw [mem_lvBox_iff]
    exact fun _ ↦ ⟨le_rfl, zero_le_one.trans hC⟩
  have hlocal : ∀ z : K, ∃ τ > 0, ∃ δ > 0,
      ∀ {y₀ : Fin d → ℝ}, y₀ ∈ lvNonnegOrthant d ∩ Metric.ball z.1 δ →
        ∀ {y : ℝ → Fin d → ℝ}, IsGlobalForwardODESol (lvField d) univ y₀ y →
          0 < ∫ r in (0 : ℝ)..τ, lvPsi d (y r) := fun z ↦ by
    obtain ⟨x, hx, _, _⟩ := existsUnique_globalForwardODESol_lvField_of_nonneg hd z.2.1.1
    obtain ⟨τ, hτ, hpos⟩ := hhof z.1 z.2.1 x hx
    obtain ⟨δ, hδ, hball⟩ := exists_delta_integral_lvPsi_pos hd z.2.1.1 hx hτ.le hpos
    exact ⟨τ, hτ, δ, hδ, hball⟩
  choose τ0 hτ0 δ0 hδ0 hprop0 using hlocal
  obtain ⟨t, ht_cov⟩ := hK_comp.elim_finite_subcover (fun z : K ↦ Metric.ball z.1 (δ0 z))
    (fun _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hδ0 ⟨x, hx⟩)⟩)
  have ht_ne : t.Nonempty := by
    obtain ⟨z, hz, _⟩ := mem_iUnion₂.mp (ht_cov h0K)
    exact ⟨z, hz⟩
  let s : Finset (Fin d → ℝ) := t.image Subtype.val
  have hs_ne : s.Nonempty := ht_ne.image _
  let τ : (Fin d → ℝ) → ℝ := fun z ↦
    if hz : z ∈ K then τ0 ⟨z, hz⟩ else 1
  let δ : (Fin d → ℝ) → ℝ := fun z ↦
    if hz : z ∈ K then δ0 ⟨z, hz⟩ else 1
  have hcov_s : K ⊆ ⋃ z ∈ s, Metric.ball z (δ z) := by
    intro x hx
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp (ht_cov hx)
    refine mem_iUnion₂.mpr ⟨z.1, Finset.mem_image_of_mem _ hz, ?_⟩
    simpa [δ, z.2] using hxz
  let U : Set (Fin d → ℝ) := ⋃ z ∈ s, Metric.ball z (δ z)
  have hU_open : IsOpen U := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have h_eps : ∃ ε ∈ Ioo 0 P0, {x ∈ lvBox d C | lvProd d x ≤ ε} ⊆ U := by
    by_contra hno
    push Not at hno
    have hex : ∀ n : ℕ, ∃ x ∈ lvBox d C \ U, lvProd d x ≤ P0 / (n + 2 : ℝ) := fun n ↦ by
      have hn_pos : (0 : ℝ) < (n + 2 : ℝ) := by positivity
      have heps_mem : P0 / (n + 2 : ℝ) ∈ Ioo 0 P0 := by
        refine ⟨div_pos hP0 hn_pos, ?_⟩
        rw [div_lt_iff₀ hn_pos]
        nlinarith
      have hnsub : ¬ ({x ∈ lvBox d C | lvProd d x ≤ P0 / (n + 2 : ℝ)} ⊆ U) :=
        hno (P0 / (n + 2 : ℝ)) heps_mem
      rw [Set.not_subset] at hnsub
      obtain ⟨x, ⟨hxbox, hxle⟩, hxU⟩ := hnsub
      exact ⟨x, ⟨hxbox, hxU⟩, hxle⟩
    choose x hx_mem hx_le using hex
    have hcomp_diff : IsCompact (lvBox d C \ U) := (isCompact_lvBox d C).diff hU_open
    obtain ⟨xbar, hxbar, φ, hφ, hx_lim⟩ := hcomp_diff.tendsto_subseq hx_mem
    have hprod_lim : Tendsto (fun n ↦ lvProd d (x (φ n))) atTop (𝓝 (lvProd d xbar)) :=
      ((continuous_lvProd d).tendsto xbar).comp hx_lim
    have hzero_lim : Tendsto (fun n ↦ P0 / (φ n + 2 : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ ((φ n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right atTop (2 : ℝ)
            (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop))
      simpa [div_eq_mul_inv] using h1.const_mul P0
    have hprod_zero : lvProd d xbar = 0 := by
      refine tendsto_nhds_unique hprod_lim ?_
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero_lim ?_ ?_
      · exact fun n ↦ lvProd_nonneg fun i ↦ (mem_lvBox_iff.mp (hx_mem (φ n)).1 i).1
      · exact fun n ↦ hx_le (φ n)
    have hxbar_bdy : xbar ∈ lvNonnegOrthant d \ lvPosOrthant d := by
      refine ⟨lvBox_subset_lvNonnegOrthant d C hxbar.1, fun hpos ↦ ?_⟩
      have hp_pos : 0 < lvProd d xbar :=
        (lvProd_pos_iff (lvBox_subset_lvNonnegOrthant d C hxbar.1)).mpr hpos
      linarith
    exact hxbar.2 (hcov_s ⟨hxbar_bdy, hxbar.1⟩)
  refine ⟨s, τ, δ, hs_ne, fun z hzs ↦ ?_, h_eps⟩
  obtain ⟨zsub, _, rfl⟩ := Finset.mem_image.mp hzs
  refine ⟨by simpa [τ, zsub.2] using hτ0 zsub, by simpa [δ, zsub.2] using hδ0 zsub, ?_⟩
  intro y₀ hy₀ y hy
  simpa [τ, δ, zsub.2] using hprop0 zsub (by simpa [δ, zsub.2] using hy₀) hy

/-- **Hofbauer's average Lyapunov function theorem (`prop:hofbauer`, lines 816–849)**:
if every global forward solution `w` of `ODE.lvField d` starting on the boundary
`∂(ℝ₊^d) = lvNonnegOrthant d \ lvPosOrthant d` admits `τ > 0` with `0 < ∫_0^τ lvPsi d (w s) ds`,
then every global forward solution starting in the interior `ODE.lvPosOrthant d` is permanent
(bounded away from zero uniformly in `t ≥ 0` and coordinate `i : Fin d`). -/
theorem lv_hofbauer_permanence {d : ℕ} (hd : 1 ≤ d)
    (hhof : ∀ w₀ ∈ lvNonnegOrthant d \ lvPosOrthant d,
      ∀ w : ℝ → Fin d → ℝ, IsGlobalForwardODESol (lvField d) univ w₀ w →
        ∃ τ > 0, 0 < ∫ s in (0 : ℝ)..τ, lvPsi d (w s))
    {w₀ : Fin d → ℝ} (hw₀ : w₀ ∈ lvPosOrthant d) {w : ℝ → Fin d → ℝ}
    (hw : IsGlobalForwardODESol (lvField d) univ w₀ w) :
    ∃ c > 0, ∀ t ∈ Ici 0, ∀ i : Fin d, c ≤ w t i := by
  let C : ℝ := max (Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ w₀) 1
  have hC : 1 ≤ C := le_max_right _ _
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hw₀_nn : w₀ ∈ lvNonnegOrthant d := lvPosOrthant_subset_lvNonnegOrthant d hw₀
  have hw_prop := (isGlobalForwardODESol_lvField_properties hd hw₀_nn hw).2
  have hw_box : ∀ t ∈ Ici 0, w t ∈ lvBox d C := fun t ht ↦ by
    rw [mem_lvBox_iff]
    exact fun i ↦ ⟨(hw_prop t ht i).1, (hw_prop t ht i).2.1⟩
  have hP0 : 0 < lvProd d w₀ := (lvProd_pos_iff hw₀_nn).mpr hw₀
  obtain ⟨s, τ, δ, hs_ne, hs_prop, ε, hε_mem, hε_sub⟩ :=
    hofbauer_finite_cover hd hhof C hC (lvProd d w₀) hP0
  let τmax : ℝ := s.sup' hs_ne τ
  have hτmax_pos : 0 < τmax := by
    obtain ⟨z, hz⟩ := hs_ne
    exact (hs_prop z hz).1.trans_le (Finset.le_sup' τ hz)
  let m : ℝ := 1 - ((d : ℝ) + 1) * C
  have hm_neg : m < 0 := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp [m]
    nlinarith
  have hm_le : ∀ x ∈ lvBox d C, m ≤ lvPsi d x := fun x hx ↦ by
    rw [lvPsi_apply_pos hd]
    have hx0 : x ⟨0, hd⟩ ≤ C := (mem_lvBox_iff.mp hx ⟨0, hd⟩).2
    dsimp [m]
    nlinarith [show (0 : ℝ) < (d : ℝ) + 1 by positivity]
  let η : ℝ := ε * Real.exp (-τmax * |m|)
  have hη_pos : 0 < η := mul_pos hε_mem.1 (Real.exp_pos _)
  have hη_lt_ε : η < ε := by
    have hexp_lt : Real.exp (-τmax * |m|) < 1 := by
      rw [Real.exp_lt_one_iff]
      have habs_m : 0 < |m| := abs_pos.mpr hm_neg.ne
      nlinarith
    calc
      η = ε * Real.exp (-τmax * |m|) := rfl
      _ < ε * 1 := mul_lt_mul_of_pos_left hexp_lt hε_mem.1
      _ = ε := mul_one ε
  have hprod_gt : ∀ t ∈ Ici 0, η < lvProd d (w t) := by
    by_contra hbad
    push Not at hbad
    obtain ⟨tbad, htbad, htbad_le⟩ := hbad
    let S : Set ℝ := {r ∈ Icc 0 tbad | ε ≤ lvProd d (w r)}
    have hP_cont : ContinuousOn (fun r ↦ lvProd d (w r)) (Icc 0 tbad) :=
      (continuous_lvProd d).comp_continuousOn (hw.continuousOn.mono Icc_subset_Ici_self)
    have hS_closed : IsClosed S := hP_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, htbad⟩, by rw [hw.apply_zero]; exact hε_mem.2.le⟩
    have ht0_mem : sSup S ∈ S := hS_closed.csSup_mem ⟨0, h0S⟩ ⟨tbad, fun _ hr ↦ hr.1.2⟩
    set t0 : ℝ := sSup S
    have ht0_lt : t0 < tbad := lt_of_le_of_ne ht0_mem.1.2 fun heq ↦ by
      have : ε ≤ η := ht0_mem.2.trans (heq ▸ htbad_le)
      linarith
    have hlt_after : ∀ r ∈ Ioc t0 tbad, lvProd d (w r) < ε := fun r hr ↦ by
      by_contra hge
      have hrS : r ∈ S := ⟨⟨ht0_mem.1.1.trans hr.1.le, hr.2⟩, not_lt.mp hge⟩
      exact hr.1.not_ge (le_csSup ⟨tbad, fun _ h ↦ h.1.2⟩ hrS)
    have ht0_le : lvProd d (w t0) ≤ ε := by
      have hcont_t0 : ContinuousWithinAt (fun r ↦ lvProd d (w r)) (Ioi t0) t0 :=
        ((continuous_lvProd d).continuousAt.comp_continuousWithinAt
          (hw.continuousOn.continuousWithinAt ht0_mem.1.1)).mono_left
          (nhdsWithin_mono t0 (Ioi_subset_Ici ht0_mem.1.1))
      have hev : ∀ᶠ r in 𝓝[>] t0, lvProd d (w r) ≤ ε :=
        Filter.mem_of_superset (Ioo_mem_nhdsGT ht0_lt) fun r hr ↦
          (hlt_after r ⟨hr.1, hr.2.le⟩).le
      have : (𝓝[>] t0).NeBot := nhdsWithin_Ioi_neBot le_rfl
      exact le_of_tendsto hcont_t0 hev
    have ht0_eq : lvProd d (w t0) = ε := le_antisymm ht0_le ht0_mem.2
    have hw_t0_mem : w t0 ∈ ⋃ z ∈ s, Metric.ball z (δ z) :=
      hε_sub ⟨hw_box t0 ht0_mem.1.1, ht0_eq.le⟩
    obtain ⟨z, hzs, hball⟩ := mem_iUnion₂.mp hw_t0_mem
    obtain ⟨hτz, hδz, hpos_int⟩ := hs_prop z hzs
    have hshift := hw.shift ht0_mem.1.1
    have hint_pos : 0 < ∫ r in (0 : ℝ)..τ z, lvPsi d (w (r + t0)) :=
      hpos_int ⟨lvBox_subset_lvNonnegOrthant d C (hw_box t0 ht0_mem.1.1), hball⟩ hshift
    rcases le_or_gt (t0 + τ z) tbad with hle_bad | hgt_bad
    · have hprod_tau : ε < lvProd d (w (t0 + τ z)) := by
        have hid := lvProd_eq_mul_exp_of_isGlobalForwardODESol hd hshift hτz.le
        rw [add_comm (τ z) t0] at hid
        rw [hid, ht0_eq]
        have hexp_gt : 1 < Real.exp (∫ r in (0 : ℝ)..τ z, lvPsi d (w (r + t0))) :=
          Real.one_lt_exp_iff.mpr hint_pos
        calc
          ε = ε * 1 := (mul_one ε).symm
          _ < ε * Real.exp (∫ r in (0 : ℝ)..τ z, lvPsi d (w (r + t0))) :=
            mul_lt_mul_of_pos_left hexp_gt hε_mem.1
      have hlt_tau : lvProd d (w (t0 + τ z)) < ε :=
        hlt_after (t0 + τ z) ⟨by linarith, hle_bad⟩
      linarith
    · let u : ℝ := tbad - t0
      have hu_pos : 0 < u := sub_pos.mpr ht0_lt
      have hu_lt : u < τmax := by
        have h1 : u < τ z := by dsimp [u]; linarith
        exact h1.trans_le (Finset.le_sup' τ hzs)
      have hid := lvProd_eq_mul_exp_of_isGlobalForwardODESol hd hshift hu_pos.le
      have hut : u + t0 = tbad := sub_add_cancel tbad t0
      rw [hut] at hid
      have hint_psi := intervalIntegrable_lvPsi hd hshift le_rfl hu_pos.le
      have hm_mono : u * m ≤ ∫ r in (0 : ℝ)..u, lvPsi d (w (r + t0)) := by
        have h1 := intervalIntegral.integral_mono_on hu_pos.le intervalIntegrable_const hint_psi
          fun r hr ↦ hm_le (w (r + t0)) (hw_box (r + t0) (add_nonneg hr.1 ht0_mem.1.1))
        simpa [intervalIntegral.integral_const, smul_eq_mul] using h1
      have hm_strict : -τmax * |m| < u * m := by
        rw [abs_of_neg hm_neg]
        have heq : -τmax * -m = τmax * m := by ring
        rw [heq]
        exact mul_lt_mul_of_neg_right hu_lt hm_neg
      have hexp_strict : Real.exp (-τmax * |m|) <
          Real.exp (∫ r in (0 : ℝ)..u, lvPsi d (w (r + t0))) :=
        Real.exp_lt_exp.mpr (hm_strict.trans_le hm_mono)
      have hbad_gt : η < lvProd d (w tbad) := by
        rw [hid, ht0_eq]
        exact mul_lt_mul_of_pos_left hexp_strict hε_mem.1
      linarith
  refine ⟨η / C ^ (d - 1), by positivity, fun t ht i ↦ ?_⟩
  have hprod_le : lvProd d (w t) ≤ w t i * C ^ (d - 1) := by
    rw [lvProd_def, ← Finset.mul_prod_erase Finset.univ (fun j ↦ w t j) (Finset.mem_univ i)]
    refine mul_le_mul_of_nonneg_left ?_ (hw_prop t ht i).1
    have hcard : (Finset.univ.erase i).card = d - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
    calc
      ∏ j ∈ Finset.univ.erase i, w t j ≤ ∏ _j ∈ Finset.univ.erase i, C :=
        Finset.prod_le_prod₀ (fun j _ ↦ (hw_prop t ht j).1) fun j _ ↦ (hw_prop t ht j).2.1
      _ = C ^ (Finset.univ.erase i).card := Finset.prod_const _
      _ = C ^ (d - 1) := by rw [hcard]
  rw [div_le_iff₀ (pow_pos hC_pos _)]
  exact (hprod_gt t ht).le.trans hprod_le

/-! ## 3. Jansen's Permanence Theorem -/

private lemma isClosed_zero_outside (d : ℕ) (I : Finset (Fin d)) :
    IsClosed {x : Fin d → ℝ | ∀ i ∉ I, x i = 0} := by
  have heq : {x : Fin d → ℝ | ∀ i ∉ I, x i = 0} =
      ⋂ i ∈ Finset.univ \ I, {x : Fin d → ℝ | x i = 0} := by
    ext x
    simp
  rw [heq]
  exact isClosed_biInter fun i _ ↦ isClosed_eq (continuous_apply i) continuous_const

private lemma continuous_sub_mulVec (d : ℕ) (v : Fin d → ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (fun u : Fin d → ℝ ↦ v - M *ᵥ u) := by
  refine continuous_const.sub (continuous_pi fun i ↦ ?_)
  exact continuous_finsetSum Finset.univ fun j _ ↦
    continuous_const.mul (continuous_apply j)

private lemma cesaro_log_eq_mulVec {d : ℕ} {w₀ : Fin d → ℝ} {w : ℝ → Fin d → ℝ}
    (hw : IsGlobalForwardODESol (lvField d) univ w₀ w) {i : Fin d} (hi : 0 < w₀ i)
    {t : ℝ} (ht : 0 < t) :
    t⁻¹ * (Real.log (w t i) - Real.log (w₀ i)) =
      lvVec d i - (lvMatrix d).mulVec (fun j ↦ t⁻¹ * ∫ s in (0 : ℝ)..t, w s j) i := by
  have hlog := log_sub_log_eq_integral_of_pos hw hi ht.le
  have hcont_w : ContinuousOn w (Icc 0 t) := hw.continuousOn.mono Icc_subset_Ici_self
  have hint_mv : IntervalIntegrable (fun s ↦ (lvMatrix d).mulVec (w s) i) volume 0 t := by
    have hsum : ContinuousOn (fun s ↦ ∑ j : Fin d, lvMatrix d i j * w s j) (Icc 0 t) :=
      continuousOn_finsetSum Finset.univ fun j _ ↦
        continuousOn_const.mul ((continuous_apply j).comp_continuousOn hcont_w)
    exact (hsum.congr fun s _ ↦ rfl).intervalIntegrable_of_Icc ht.le
  have hint_j : ∀ j ∈ (Finset.univ : Finset (Fin d)),
      IntervalIntegrable (fun s ↦ lvMatrix d i j * w s j) volume 0 t := fun j _ ↦
    (continuousOn_const.mul
      ((continuous_apply j).comp_continuousOn hcont_w)).intervalIntegrable_of_Icc ht.le
  rw [intervalIntegral.integral_sub intervalIntegrable_const hint_mv,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hlog
  have hmv_int : ∫ s in (0 : ℝ)..t, (lvMatrix d).mulVec (w s) i =
      ∑ j : Fin d, lvMatrix d i j * ∫ s in (0 : ℝ)..t, w s j := by
    change ∫ s in (0 : ℝ)..t, ∑ j : Fin d, lvMatrix d i j * w s j = _
    rw [intervalIntegral.integral_finsetSum hint_j]
    exact Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_const_mul _ _
  rw [hmv_int] at hlog
  rw [hlog, mul_sub, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
  change lvVec d i - t⁻¹ * ∑ j : Fin d, lvMatrix d i j * ∫ s in (0 : ℝ)..t, w s j =
    lvVec d i - ∑ j : Fin d, lvMatrix d i j * (t⁻¹ * ∫ s in (0 : ℝ)..t, w s j)
  rw [Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma abs_log_sub_log_le {c C x y : ℝ} (hc : 0 < c) (hx : c ≤ x) (hxC : x ≤ C) :
    |Real.log x - Real.log y| ≤ max |Real.log c - Real.log y| |Real.log C - Real.log y| := by
  have hlo : Real.log c ≤ Real.log x := Real.log_le_log hc hx
  have hhi : Real.log x ≤ Real.log C := Real.log_le_log (lt_of_lt_of_le hc hx) hxC
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h1 := neg_le_neg (le_max_left |Real.log c - Real.log y| |Real.log C - Real.log y|)
    have h2 := neg_abs_le (Real.log c - Real.log y)
    linarith
  · have h1 := le_max_right |Real.log c - Real.log y| |Real.log C - Real.log y|
    have h2 := le_abs_self (Real.log C - Real.log y)
    linarith

private lemma tendsto_inv_mul_bounded_zero {α : Type*} {l : Filter α} {t f : α → ℝ}
    (ht : Tendsto t l atTop) {M : ℝ} (hf : ∀ᶠ a in l, |f a| ≤ M) :
    Tendsto (fun a ↦ (t a)⁻¹ * f a) l (𝓝 0) := by
  have hinv : Tendsto (fun a ↦ (t a)⁻¹) l (𝓝 0) := tendsto_inv_atTop_zero.comp ht
  have hM : Tendsto (fun a ↦ (t a)⁻¹ * M) l (𝓝 0) := by simpa using hinv.mul_const M
  have hnegM : Tendsto (fun a ↦ -((t a)⁻¹ * M)) l (𝓝 0) := by simpa using hM.neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hnegM hM ?_ ?_
  · filter_upwards [hf, ht.eventually (eventually_gt_atTop (0 : ℝ))] with a ha htpos
    have h1 := (abs_le.mp ha).1
    have ht0 : 0 ≤ (t a)⁻¹ := inv_nonneg.mpr htpos.le
    nlinarith
  · filter_upwards [hf, ht.eventually (eventually_gt_atTop (0 : ℝ))] with a ha htpos
    have h1 := (abs_le.mp ha).2
    have ht0 : 0 ≤ (t a)⁻¹ := inv_nonneg.mpr htpos.le
    nlinarith

private lemma jansen_case_posBound {d : ℕ} (hd : 1 ≤ d)
    (hjan : ∀ w ∈ lvNonnegOrthant d \ lvPosOrthant d, lvField d w = 0 → 0 < lvPsi d w)
    {w₀ : Fin d → ℝ} (hw₀ : w₀ ∈ lvNonnegOrthant d \ lvPosOrthant d)
    {w : ℝ → Fin d → ℝ} (hw : IsGlobalForwardODESol (lvField d) univ w₀ w)
    {C : ℝ} (hw_box : ∀ t ∈ Ici 0, w t ∈ lvBox d C)
    (I : Finset (Fin d)) (hI : I = Finset.univ.filter fun i ↦ 0 < w₀ i)
    (hpos_bd : ∃ ε > 0, ∃ t : ℕ → ℝ,
      (∀ n, 0 < t n) ∧ Tendsto t atTop atTop ∧ ∀ n, ∀ i ∈ I, ε ≤ w (t n) i) :
    ∃ τ > 0, 0 < ∫ s in (0 : ℝ)..τ, lvPsi d (w s) := by
  obtain ⟨ε, hε, t, ht_pos, ht_top, hw_ge⟩ := hpos_bd
  let a : ℕ → Fin d → ℝ := fun n i ↦ (t n)⁻¹ * ∫ s in (0 : ℝ)..t n, w s i
  let S_I : Set (Fin d → ℝ) := {x ∈ lvBox d C | ∀ i ∉ I, x i = 0}
  have hS_comp : IsCompact S_I :=
    (isCompact_lvBox d C).inter_right (isClosed_zero_outside d I)
  have ha_mem : ∀ n, a n ∈ S_I := fun n ↦ by
    have ht_le : 0 ≤ t n := (ht_pos n).le
    have hcont : ∀ i : Fin d, ContinuousOn (fun s ↦ w s i) (Icc 0 (t n)) := fun i ↦
      (continuous_apply i).comp_continuousOn (hw.continuousOn.mono Icc_subset_Ici_self)
    refine ⟨?_, fun i hi ↦ ?_⟩
    · rw [mem_lvBox_iff]
      intro i
      have hint : IntervalIntegrable (fun s ↦ w s i) volume 0 (t n) :=
        (hcont i).intervalIntegrable_of_Icc ht_le
      have h0_le := intervalIntegral.integral_mono_on ht_le intervalIntegrable_const hint
        fun s hs ↦ (mem_lvBox_iff.mp (hw_box s hs.1) i).1
      have h_le_C := intervalIntegral.integral_mono_on ht_le hint intervalIntegrable_const
        fun s hs ↦ (mem_lvBox_iff.mp (hw_box s hs.1) i).2
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_zero] at h0_le
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h_le_C
      refine ⟨mul_nonneg (inv_nonneg.mpr ht_le) h0_le, ?_⟩
      calc
        a n i = (t n)⁻¹ * ∫ s in (0 : ℝ)..t n, w s i := rfl
        _ ≤ (t n)⁻¹ * (t n * C) := mul_le_mul_of_nonneg_left h_le_C (inv_nonneg.mpr ht_le)
        _ = C := by rw [← mul_assoc, inv_mul_cancel₀ (ht_pos n).ne', one_mul]
    · have hi0 : w₀ i = 0 := by
        rw [hI, Finset.mem_filter] at hi
        push Not at hi
        exact le_antisymm (hi (Finset.mem_univ i)) (hw₀.1 i)
      have hzero_on : EqOn (fun s ↦ w s i) 0 (Icc 0 (t n)) := fun s hs ↦
        ((isGlobalForwardODESol_lvField_properties hd hw₀.1 hw).2 s hs.1 i).2.2.2.mpr hi0
      have hint0 : ∫ s in (0 : ℝ)..t n, w s i = 0 := by
        have hcongr : ∫ s in (0 : ℝ)..t n, w s i = ∫ _s in (0 : ℝ)..t n, (0 : ℝ) :=
          intervalIntegral.integral_congr fun s hs ↦ by
            rw [uIcc_of_le ht_le] at hs; exact hzero_on hs
        rw [hcongr, intervalIntegral.integral_zero]
      dsimp [a]
      rw [hint0, mul_zero]
  obtain ⟨wbar, hwbar_mem, φ, hφ, ha_lim⟩ := hS_comp.tendsto_subseq ha_mem
  have hwbar_bdy : wbar ∈ lvNonnegOrthant d \ lvPosOrthant d := by
    refine mem_sdiff_lvPosOrthant_iff.mpr ⟨lvBox_subset_lvNonnegOrthant d C hwbar_mem.1, ?_⟩
    obtain ⟨_, i0, hi0⟩ := mem_sdiff_lvPosOrthant_iff.mp hw₀
    have hi0_not : i0 ∉ I := by
      rw [hI, Finset.mem_filter]
      intro ⟨_, hpos⟩
      linarith
    exact ⟨i0, hwbar_mem.2 i0 hi0_not⟩
  have hwbar_zero : lvField d wbar = 0 := by
    ext i
    rw [Pi.zero_apply, lvField_eq_mulVec wbar i]
    by_cases hi : i ∈ I
    · have hi_pos : 0 < w₀ i := by
        rw [hI, Finset.mem_filter] at hi
        exact hi.2
      have hlhs_lim : Tendsto
          (fun n ↦ (t (φ n))⁻¹ * (Real.log (w (t (φ n)) i) - Real.log (w₀ i))) atTop (𝓝 0) :=
        tendsto_inv_mul_bounded_zero (ht_top.comp hφ.tendsto_atTop)
          (Eventually.of_forall fun n ↦ abs_log_sub_log_le hε (hw_ge (φ n) i hi)
            (mem_lvBox_iff.mp (hw_box (t (φ n)) (ht_pos (φ n)).le) i).2)
      have hrhs_lim : Tendsto (fun n ↦ lvVec d i - (lvMatrix d).mulVec (a (φ n)) i) atTop
          (𝓝 (lvVec d i - (lvMatrix d).mulVec wbar i)) :=
        (((continuous_apply i).comp (continuous_sub_mulVec d (lvVec d) (lvMatrix d))).tendsto
          wbar).comp ha_lim
      have hrhs_lim' : Tendsto
          (fun n ↦ (t (φ n))⁻¹ * (Real.log (w (t (φ n)) i) - Real.log (w₀ i))) atTop
          (𝓝 (lvVec d i - (lvMatrix d).mulVec wbar i)) :=
        hrhs_lim.congr fun n ↦ (cesaro_log_eq_mulVec hw hi_pos (ht_pos (φ n))).symm
      rw [tendsto_nhds_unique hrhs_lim' hlhs_lim, mul_zero]
    · rw [hwbar_mem.2 i hi, zero_mul]
  have hpsi_pos : 0 < lvPsi d wbar := hjan wbar hwbar_bdy hwbar_zero
  have hpsi_eq : ∀ n, (t n)⁻¹ * ∫ s in (0 : ℝ)..t n, lvPsi d (w s) = lvPsi d (a n) := fun n ↦ by
    have hint_w : IntervalIntegrable (fun s ↦ ((d : ℝ) + 1) * w s ⟨0, hd⟩) volume 0 (t n) :=
      (continuousOn_const.mul ((continuous_apply ⟨0, hd⟩).comp_continuousOn
        (hw.continuousOn.mono Icc_subset_Ici_self))).intervalIntegrable_of_Icc (ht_pos n).le
    have hcongr : ∫ s in (0 : ℝ)..t n, lvPsi d (w s) =
        ∫ s in (0 : ℝ)..t n, (1 - ((d : ℝ) + 1) * w s ⟨0, hd⟩) :=
      intervalIntegral.integral_congr fun s _ ↦ lvPsi_apply_pos hd (w s)
    have hrew : ∫ s in (0 : ℝ)..t n, lvPsi d (w s) =
        t n - ((d : ℝ) + 1) * ∫ s in (0 : ℝ)..t n, w s ⟨0, hd⟩ := by
      rw [hcongr, intervalIntegral.integral_sub intervalIntegrable_const hint_w,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
        intervalIntegral.integral_const_mul]
    rw [hrew, lvPsi_apply_pos hd]
    dsimp [a]
    rw [mul_sub, inv_mul_cancel₀ (ht_pos n).ne']
    ring
  have hpsi_lim : Tendsto (fun n ↦ lvPsi d (a (φ n))) atTop (𝓝 (lvPsi d wbar)) :=
    ((continuous_lvPsi hd).tendsto wbar).comp ha_lim
  obtain ⟨n, hn⟩ := (hpsi_lim.eventually (lt_mem_nhds hpsi_pos)).exists
  rw [← hpsi_eq (φ n)] at hn
  refine ⟨t (φ n), ht_pos (φ n), ?_⟩
  have hmul := mul_pos (ht_pos (φ n)) hn
  rwa [← mul_assoc, mul_inv_cancel₀ (ht_pos (φ n)).ne', one_mul] at hmul

private lemma jansen_tendsto_infDist_zero_of_not_posBound {d : ℕ} (hd : 1 ≤ d)
    {w₀ : Fin d → ℝ} (hw₀ : w₀ ∈ lvNonnegOrthant d \ lvPosOrthant d)
    {w : ℝ → Fin d → ℝ} (hw : IsGlobalForwardODESol (lvField d) univ w₀ w)
    {C : ℝ} (hC : 1 ≤ C) (hw_box : ∀ t ∈ Ici 0, w t ∈ lvBox d C)
    (I : Finset (Fin d)) (hI : I = Finset.univ.filter fun i ↦ 0 < w₀ i)
    (hnot : ¬ ∃ ε > 0, ∃ t : ℕ → ℝ,
      (∀ n, 0 < t n) ∧ Tendsto t atTop atTop ∧ ∀ n, ∀ i ∈ I, ε ≤ w (t n) i) :
    Tendsto (fun t ↦ Metric.infDist (w t)
        {x ∈ lvBox d C | (∀ i ∉ I, x i = 0) ∧ ∃ i ∈ I, x i = 0})
      atTop (𝓝 0) := by
  let K : Set (Fin d → ℝ) := {x ∈ lvBox d C | (∀ i ∉ I, x i = 0) ∧ ∃ i ∈ I, x i = 0}
  by_contra hlim
  rw [Metric.tendsto_atTop] at hlim
  push Not at hlim
  obtain ⟨δ, hδ, hfreq⟩ := hlim
  have hex : ∀ n : ℕ, ∃ t ≥ (n : ℝ) + 1, δ ≤ Metric.infDist (w t) K := fun n ↦ by
    obtain ⟨t, ht_ge, ht_dist⟩ := hfreq ((n : ℝ) + 1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at ht_dist
    exact ⟨t, ht_ge, ht_dist⟩
  choose t ht_ge ht_dist using hex
  have ht_pos : ∀ n, 0 < t n := fun n ↦ lt_of_lt_of_le (by positivity) (ht_ge n)
  have ht_top : Tendsto t atTop atTop :=
    tendsto_atTop_mono ht_ge (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  let S_I : Set (Fin d → ℝ) := {x ∈ lvBox d C | ∀ i ∉ I, x i = 0}
  let Kδ : Set (Fin d → ℝ) := S_I ∩ {x : Fin d → ℝ | δ ≤ Metric.infDist x K}
  have hKδ_comp : IsCompact Kδ :=
    ((isCompact_lvBox d C).inter_right (isClosed_zero_outside d I)).inter_right
      (isClosed_le continuous_const (Metric.continuous_infDist_pt K))
  have hprod_cont : ContinuousOn (fun x : Fin d → ℝ ↦ ∏ i ∈ I, x i) Kδ :=
    (continuous_finsetProd I fun i _ ↦ continuous_apply i).continuousOn
  have hprod_pos : ∀ x ∈ Kδ, 0 < ∏ i ∈ I, x i := fun x hx ↦ by
    refine Finset.prod_pos fun i hi ↦ ?_
    have hx_nn := (mem_lvBox_iff.mp hx.1.1 i).1
    refine lt_of_le_of_ne hx_nn (fun heq ↦ ?_)
    have hxK : x ∈ K := ⟨hx.1.1, hx.1.2, i, hi, heq.symm⟩
    have hinf0 : Metric.infDist x K = 0 := Metric.infDist_zero_of_mem hxK
    have hge : δ ≤ Metric.infDist x K := hx.2
    linarith
  obtain ⟨pmin, hpmin_pos, hpmin_le⟩ := hKδ_comp.exists_forall_le' hprod_cont hprod_pos
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hw_Kδ : ∀ n, w (t n) ∈ Kδ := fun n ↦ by
    refine ⟨⟨hw_box (t n) (ht_pos n).le, fun i hi ↦ ?_⟩, ht_dist n⟩
    have hi0 : w₀ i = 0 := by
      rw [hI, Finset.mem_filter] at hi
      push Not at hi
      exact le_antisymm (hi (Finset.mem_univ i)) (hw₀.1 i)
    exact ((isGlobalForwardODESol_lvField_properties hd hw₀.1 hw).2 (t n)
      (ht_pos n).le i).2.2.2.mpr hi0
  apply hnot
  refine ⟨pmin / C ^ I.card, div_pos hpmin_pos (pow_pos hC_pos _),
    t, ht_pos, ht_top, fun n i hi ↦ ?_⟩
  have hprod_le : ∏ j ∈ I, w (t n) j ≤ w (t n) i * C ^ I.card := by
    rw [← Finset.mul_prod_erase I (fun j ↦ w (t n) j) hi]
    refine mul_le_mul_of_nonneg_left ?_ (mem_lvBox_iff.mp (hw_box (t n) (ht_pos n).le) i).1
    calc
      ∏ j ∈ I.erase i, w (t n) j ≤ ∏ _j ∈ I.erase i, C :=
        Finset.prod_le_prod₀
          (fun j _ ↦ (mem_lvBox_iff.mp (hw_box (t n) (ht_pos n).le) j).1)
          fun j _ ↦ (mem_lvBox_iff.mp (hw_box (t n) (ht_pos n).le) j).2
      _ = C ^ (I.erase i).card := Finset.prod_const _
      _ ≤ C ^ I.card := pow_le_pow_right₀ hC Finset.card_erase_le
  rw [div_le_iff₀ (pow_pos hC_pos _)]
  exact (hpmin_le (w (t n)) (hw_Kδ n)).trans hprod_le

private lemma jansen_case_boundaryAttr {d : ℕ} (hd : 1 ≤ d) {k : ℕ}
    (ih : ∀ w₀ ∈ lvNonnegOrthant d \ lvPosOrthant d,
      (Finset.univ.filter fun i ↦ 0 < w₀ i).card ≤ k →
      ∀ w : ℝ → Fin d → ℝ, IsGlobalForwardODESol (lvField d) univ w₀ w →
        ∃ τ > 0, 0 < ∫ s in (0 : ℝ)..τ, lvPsi d (w s))
    {w₀ : Fin d → ℝ} (hw₀ : w₀ ∈ lvNonnegOrthant d \ lvPosOrthant d)
    {w : ℝ → Fin d → ℝ} (hw : IsGlobalForwardODESol (lvField d) univ w₀ w)
    {C : ℝ} (hC : 1 ≤ C) (hw_box : ∀ t ∈ Ici 0, w t ∈ lvBox d C)
    (I : Finset (Fin d)) (hI : I = Finset.univ.filter fun i ↦ 0 < w₀ i)
    (hI_card : I.card = k + 1)
    (hnot : ¬ ∃ ε > 0, ∃ t : ℕ → ℝ,
      (∀ n, 0 < t n) ∧ Tendsto t atTop atTop ∧ ∀ n, ∀ i ∈ I, ε ≤ w (t n) i) :
    ∃ τ > 0, 0 < ∫ s in (0 : ℝ)..τ, lvPsi d (w s) := by
  classical
  let K : Set (Fin d → ℝ) := {x ∈ lvBox d C | (∀ i ∉ I, x i = 0) ∧ ∃ i ∈ I, x i = 0}
  have hK_cl : IsClosed K := by
    have h2 : IsClosed {x : Fin d → ℝ | ∃ i ∈ I, x i = 0} := by
      have heq : {x : Fin d → ℝ | ∃ i ∈ I, x i = 0} =
          {x : Fin d → ℝ | ∏ i ∈ I, x i = 0} := by
        ext x
        simp [Finset.prod_eq_zero_iff]
      rw [heq]
      exact isClosed_eq (continuous_finsetProd I fun i _ ↦ continuous_apply i) continuous_const
    have heqK : K = lvBox d C ∩ ({x : Fin d → ℝ | ∀ i ∉ I, x i = 0} ∩
        {x : Fin d → ℝ | ∃ i ∈ I, x i = 0}) := by
      ext x
      simp only [K, Set.mem_inter_iff, Set.mem_ofPred_eq]
    rw [heqK]
    exact (isClosed_lvBox d C).inter ((isClosed_zero_outside d I).inter h2)
  have hK_comp : IsCompact K := (isCompact_lvBox d C).of_isClosed_subset hK_cl fun _ hx ↦ hx.1
  have hI_ne : I.Nonempty := Finset.card_pos.mp (by omega)
  have h0K : (0 : Fin d → ℝ) ∈ K := by
    refine ⟨?_, fun _ _ ↦ rfl, hI_ne.choose, hI_ne.choose_spec, rfl⟩
    rw [mem_lvBox_iff]
    exact fun _ ↦ ⟨le_rfl, zero_le_one.trans hC⟩
  have hK_bdy : ∀ x ∈ K,
      x ∈ lvNonnegOrthant d \ lvPosOrthant d ∧ (Finset.univ.filter fun i ↦ 0 < x i).card ≤ k := by
    intro x hx
    obtain ⟨hbox, hzero_out, i1, hi1, hxi1⟩ := hx
    refine ⟨mem_sdiff_lvPosOrthant_iff.mpr ⟨lvBox_subset_lvNonnegOrthant d C hbox, i1, hxi1⟩, ?_⟩
    have hsub : (Finset.univ.filter fun i ↦ 0 < x i) ⊂ I := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨i1, hi1, ?_⟩
        simp [hxi1]
      · intro i hi
        rw [Finset.mem_filter] at hi
        by_contra hni
        linarith [hzero_out i hni]
    have hlt := Finset.card_lt_card hsub
    omega
  have hlocal : ∀ z : K, ∃ τ > 0, ∃ ε > 0, ∃ δ > 0,
      ∀ {y₀ : Fin d → ℝ}, y₀ ∈ lvNonnegOrthant d ∩ Metric.ball z.1 δ →
        ∀ {y : ℝ → Fin d → ℝ}, IsGlobalForwardODESol (lvField d) univ y₀ y →
          ε < ∫ s in (0 : ℝ)..τ, lvPsi d (y s) := fun z ↦ by
    obtain ⟨hz_bdy, hz_card⟩ := hK_bdy z.1 z.2
    obtain ⟨x, hx, _, _⟩ := existsUnique_globalForwardODESol_lvField_of_nonneg hd hz_bdy.1
    obtain ⟨τ, hτ, hpos⟩ := ih z.1 hz_bdy hz_card x hx
    let ε : ℝ := (∫ s in (0 : ℝ)..τ, lvPsi d (x s)) / 2
    have hε : 0 < ε := half_pos hpos
    have hlt_int : ε < ∫ s in (0 : ℝ)..τ, lvPsi d (x s) := half_lt_self hpos
    obtain ⟨δ, hδ, hball⟩ := exists_delta_integral_lvPsi_gt hd hz_bdy.1 hx hτ.le hlt_int
    exact ⟨τ, hτ, ε, hε, δ, hδ, hball⟩
  choose τ0 hτ0 ε0 hε0 δ0 hδ0 hprop0 using hlocal
  obtain ⟨s, hs_cov⟩ := hK_comp.elim_finite_subcover (fun z : K ↦ Metric.ball z.1 (δ0 z))
    (fun _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hδ0 ⟨x, hx⟩)⟩)
  have hs_ne : s.Nonempty := by
    obtain ⟨z, hz, _⟩ := mem_iUnion₂.mp (hs_cov h0K)
    exact ⟨z, hz⟩
  let εmin : ℝ := s.inf' hs_ne ε0
  have hεmin_pos : 0 < εmin := (Finset.lt_inf'_iff hs_ne).mpr fun z _ ↦ hε0 z
  let U : Set (Fin d → ℝ) := ⋃ z ∈ s, Metric.ball z.1 (δ0 z)
  have hU_open : IsOpen U := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  obtain ⟨r, hr_pos, hr_sub⟩ := hK_comp.exists_thickening_subset_open hU_open hs_cov
  have hdist_lim := jansen_tendsto_infDist_zero_of_not_posBound hd hw₀ hw hC hw_box I hI hnot
  obtain ⟨t0', ht0'⟩ := eventually_atTop.mp (hdist_lim.eventually (gt_mem_nhds hr_pos))
  let t0 : ℝ := max t0' 1
  have ht0_pos : 0 < t0 := by positivity
  have hstep : ∀ t ≥ t0, ∃ u > t,
      (∫ s in (0 : ℝ)..t, lvPsi d (w s)) + εmin ≤ ∫ s in (0 : ℝ)..u, lvPsi d (w s) := by
    intro t ht
    have hinf_lt : Metric.infDist (w t) K < r := ht0' t ((le_max_left t0' 1).trans ht)
    have hwt_U : w t ∈ U := hr_sub ((Metric.mem_thickening_iff_infDist_lt ⟨0, h0K⟩).mpr hinf_lt)
    obtain ⟨z, hzs, hball⟩ := mem_iUnion₂.mp hwt_U
    have ht_nn : 0 ≤ t := (ht0_pos.trans_le ht).le
    have hshift := hw.shift ht_nn
    have hint_ge : εmin ≤ ∫ r in (0 : ℝ)..τ0 z, lvPsi d (w (r + t)) :=
      (Finset.inf'_le ε0 hzs).trans
        (hprop0 z ⟨lvBox_subset_lvNonnegOrthant d C (hw_box t ht_nn), hball⟩ hshift).le
    have hcomp_eq : ∫ r in (0 : ℝ)..τ0 z, lvPsi d (w (r + t)) =
        ∫ r in t..(t + τ0 z), lvPsi d (w r) := by
      rw [intervalIntegral.integral_comp_add_right (fun r ↦ lvPsi d (w r)) t, zero_add, add_comm]
    have hadd_int : (∫ r in (0 : ℝ)..t, lvPsi d (w r)) +
        ∫ r in t..(t + τ0 z), lvPsi d (w r) =
        ∫ r in (0 : ℝ)..(t + τ0 z), lvPsi d (w r) :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_lvPsi hd hw le_rfl ht_nn)
        (intervalIntegrable_lvPsi hd hw ht_nn (by linarith [hτ0 z]))
    refine ⟨t + τ0 z, by linarith [hτ0 z], ?_⟩
    linarith [hcomp_eq, hadd_int]
  have hiter : ∀ n : ℕ, ∃ t ≥ t0,
      (∫ s in (0 : ℝ)..t0, lvPsi d (w s)) + (n : ℝ) * εmin ≤
        ∫ s in (0 : ℝ)..t, lvPsi d (w s) := by
    intro n
    induction n with
    | zero => exact ⟨t0, le_rfl, by simp⟩
    | succ n ihn =>
      obtain ⟨tn, htn_ge, htn_int⟩ := ihn
      obtain ⟨tn1, htn1_gt, htn1_int⟩ := hstep tn htn_ge
      refine ⟨tn1, htn_ge.trans htn1_gt.le, ?_⟩
      push_cast
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (-(∫ s in (0 : ℝ)..t0, lvPsi d (w s)) / εmin)
  obtain ⟨tn, htn_ge, htn_int⟩ := hiter n
  have hpos_rhs : 0 < (∫ s in (0 : ℝ)..t0, lvPsi d (w s)) + (n : ℝ) * εmin := by
    have h1 := (div_lt_iff₀ hεmin_pos).mp hn
    linarith
  exact ⟨tn, ht0_pos.trans_le htn_ge, hpos_rhs.trans_le htn_int⟩

private lemma jansen_induction {d : ℕ} (hd : 1 ≤ d)
    (hjan : ∀ w ∈ lvNonnegOrthant d \ lvPosOrthant d, lvField d w = 0 → 0 < lvPsi d w) :
    ∀ k : ℕ, ∀ w₀ ∈ lvNonnegOrthant d \ lvPosOrthant d,
      (Finset.univ.filter fun i ↦ 0 < w₀ i).card ≤ k →
      ∀ w : ℝ → Fin d → ℝ, IsGlobalForwardODESol (lvField d) univ w₀ w →
        ∃ τ > 0, 0 < ∫ s in (0 : ℝ)..τ, lvPsi d (w s) := by
  intro k
  induction k with
  | zero =>
    intro w₀ hw₀ hcard w hw
    have hw₀_zero : ∀ i : Fin d, w₀ i = 0 := fun i ↦ by
      have hfilt0 : (Finset.univ.filter fun j ↦ 0 < w₀ j) = ∅ :=
        Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      have hnot : i ∉ Finset.univ.filter fun j ↦ 0 < w₀ j := by
        rw [hfilt0]
        exact Finset.notMem_empty i
      rw [Finset.mem_filter] at hnot
      push Not at hnot
      exact le_antisymm (hnot (Finset.mem_univ i)) (hw₀.1 i)
    have hw_zero : ∀ s ∈ Ici 0, w s = 0 := fun s hs ↦ funext fun i ↦
      ((isGlobalForwardODESol_lvField_properties hd hw₀.1 hw).2 s hs i).2.2.2.mpr (hw₀_zero i)
    refine ⟨1, zero_lt_one, ?_⟩
    have hcongr : ∫ s in (0 : ℝ)..1, lvPsi d (w s) = ∫ _s in (0 : ℝ)..1, (1 : ℝ) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le zero_le_one] at hs
        rw [hw_zero s hs.1, lvPsi_apply_pos hd, Pi.zero_apply, mul_zero, sub_zero]
    rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    exact zero_lt_one
  | succ k ih =>
    intro w₀ hw₀ hcard w hw
    rcases Nat.lt_or_eq_of_le hcard with hlt | hcard_eq
    · exact ih w₀ hw₀ (Nat.lt_succ_iff.mp hlt) w hw
    · let C : ℝ := max (Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ w₀) 1
      have hC : 1 ≤ C := le_max_right _ _
      have hw_prop := (isGlobalForwardODESol_lvField_properties hd hw₀.1 hw).2
      have hw_box : ∀ t ∈ Ici 0, w t ∈ lvBox d C := fun t ht ↦ by
        rw [mem_lvBox_iff]
        exact fun i ↦ ⟨(hw_prop t ht i).1, (hw_prop t ht i).2.1⟩
      let I : Finset (Fin d) := Finset.univ.filter fun i ↦ 0 < w₀ i
      by_cases hpos_bd : ∃ ε > 0, ∃ t : ℕ → ℝ,
          (∀ n, 0 < t n) ∧ Tendsto t atTop atTop ∧ ∀ n, ∀ i ∈ I, ε ≤ w (t n) i
      · exact jansen_case_posBound hd hjan hw₀ hw hw_box I rfl hpos_bd
      · exact jansen_case_boundaryAttr hd ih hw₀ hw hC hw_box I rfl hcard_eq hpos_bd

/-- **Jansen's permanence theorem (lines 853–914)**: if every boundary equilibrium
`w ∈ lvNonnegOrthant d \ lvPosOrthant d` (`lvField d w = 0`) satisfies `0 < lvPsi d w`, then every
global forward solution `w` of `ODE.lvField d` starting in `ODE.lvPosOrthant d` is permanent. -/
theorem lv_jansen_permanence {d : ℕ} (hd : 1 ≤ d)
    (hjan : ∀ w ∈ lvNonnegOrthant d \ lvPosOrthant d, lvField d w = 0 → 0 < lvPsi d w)
    {w₀ : Fin d → ℝ} (hw₀ : w₀ ∈ lvPosOrthant d) {w : ℝ → Fin d → ℝ}
    (hw : IsGlobalForwardODESol (lvField d) univ w₀ w) :
    ∃ c > 0, ∀ t ∈ Ici 0, ∀ i : Fin d, c ≤ w t i := by
  refine lv_hofbauer_permanence hd (fun w₀' hw₀' w' hw' ↦ ?_) hw₀ hw
  have hcard : (Finset.univ.filter fun i ↦ 0 < w₀' i).card ≤ d :=
    (Finset.card_filter_le _ _).trans_eq (Finset.card_fin d)
  exact jansen_induction hd hjan d w₀' hw₀' hcard w' hw'

/-! ## 4. All-Dimension Permanence and Cesàro Convergence (`prop:lessbasic` part 2) -/

/-- **Proposition `prop:lessbasic` part 2a (permanence in all dimensions `d ≥ 1`)**: for every
`w₀ ∈ ODE.lvPosOrthant d` and every global forward solution `w` of `ODE.lvField d`, there exists
`c > 0` such that `c ≤ w t i` for all `t ≥ 0` and all `i : Fin d`. -/
theorem prop_lessbasic_permanence {d : ℕ} (hd : 1 ≤ d) {w₀ : Fin d → ℝ}
    (hw₀ : w₀ ∈ lvPosOrthant d) {w : ℝ → Fin d → ℝ}
    (hw : IsGlobalForwardODESol (lvField d) univ w₀ w) :
    ∃ c > 0, ∀ t ∈ Ici 0, ∀ i : Fin d, c ≤ w t i := by
  refine lv_jansen_permanence hd (fun w' hw' hF ↦ ?_) hw₀ hw
  exact (lvPsi_eq_one_of_lvField_eq_zero_boundary hd hF
    (mem_sdiff_lvPosOrthant_iff.mp hw').2).2.2

/-- **Proposition `prop:lessbasic` part 2b (Cesàro convergence in vector form, lines 661–662 &
745–756)**: for every `d ≥ 1`, `w₀ ∈ ODE.lvPosOrthant d`, and global forward solution `w`, the
Cesàro averages `t ↦ fun i ↦ t⁻¹ * ∫_0^t w(s) i ds` converge to `ODE.lvEqPt d` as `t → +∞`. -/
theorem prop_lessbasic_cesaro {d : ℕ} (hd : 1 ≤ d) {w₀ : Fin d → ℝ}
    (hw₀ : w₀ ∈ lvPosOrthant d) {w : ℝ → Fin d → ℝ}
    (hw : IsGlobalForwardODESol (lvField d) univ w₀ w) :
    Tendsto (fun t : ℝ ↦ fun i ↦ t⁻¹ * ∫ s in (0 : ℝ)..t, w s i) atTop (𝓝 (lvEqPt d)) := by
  obtain ⟨c, hc, hlo⟩ := prop_lessbasic_permanence hd hw₀ hw
  let C : ℝ := max (Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ w₀) 1
  have hw_prop := (isGlobalForwardODESol_lvField_properties hd
    (lvPosOrthant_subset_lvNonnegOrthant d hw₀) hw).2
  let wbar : ℝ → Fin d → ℝ := fun t i ↦ t⁻¹ * ∫ s in (0 : ℝ)..t, w s i
  let err : ℝ → Fin d → ℝ := fun t i ↦ t⁻¹ * (Real.log (w t i) - Real.log (w₀ i))
  have hinv_mat : (lvMatrix d)⁻¹ * lvMatrix d = 1 :=
    Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp (isUnit_lvMatrix d))
  have hmat_id : ∀ t : ℝ, 0 < t → wbar t = lvEqPt d - (lvMatrix d)⁻¹ *ᵥ err t := by
    intro t ht
    have hmulVec_eq : (lvMatrix d).mulVec (wbar t) = lvVec d - err t := by
      ext i
      rw [Pi.sub_apply]
      linarith [cesaro_log_eq_mulVec hw (hw₀ i) ht]
    calc
      wbar t = (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ wbar t := (Matrix.one_mulVec _).symm
      _ = ((lvMatrix d)⁻¹ * lvMatrix d) *ᵥ wbar t := by rw [hinv_mat]
      _ = (lvMatrix d)⁻¹ *ᵥ ((lvMatrix d).mulVec (wbar t)) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = (lvMatrix d)⁻¹ *ᵥ (lvVec d - err t) := by rw [hmulVec_eq]
      _ = (lvMatrix d)⁻¹ *ᵥ lvVec d - (lvMatrix d)⁻¹ *ᵥ err t := Matrix.mulVec_sub _ _ _
      _ = lvEqPt d - (lvMatrix d)⁻¹ *ᵥ err t := by rw [lvMatrix_inv_mulVec_lvVec]
  have herr_lim : Tendsto err atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro i
    have hC_bd : ∀ t ∈ Ici 0, w t i ≤ C := fun t ht ↦ (hw_prop t ht i).2.1
    exact tendsto_inv_mul_bounded_zero tendsto_id
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
        abs_log_sub_log_le hc (hlo t ht i) (hC_bd t ht))
  have hlim_rhs : Tendsto (fun t : ℝ ↦ lvEqPt d - (lvMatrix d)⁻¹ *ᵥ err t) atTop
      (𝓝 (lvEqPt d)) := by
    have h1 := ((continuous_sub_mulVec d (lvEqPt d) (lvMatrix d)⁻¹).tendsto 0).comp herr_lim
    simpa [Function.comp_def, Matrix.mulVec_zero, sub_zero] using h1
  refine hlim_rhs.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact (hmat_id t ht).symm

/-- **Proposition `prop:lessbasic` part 2b (coordinate-wise Cesàro convergence, lines 661–662)**:
for every `d ≥ 1`, `w₀ ∈ ODE.lvPosOrthant d`, global forward solution `w`, and coordinate
`i : Fin d`, `t⁻¹ * ∫_0^t w(s) i ds → ODE.lvEqPt d i` as `t → +∞`. -/
theorem prop_lessbasic_cesaro_coord {d : ℕ} (hd : 1 ≤ d) {w₀ : Fin d → ℝ}
    (hw₀ : w₀ ∈ lvPosOrthant d) {w : ℝ → Fin d → ℝ}
    (hw : IsGlobalForwardODESol (lvField d) univ w₀ w) (i : Fin d) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * ∫ s in (0 : ℝ)..t, w s i) atTop (𝓝 (lvEqPt d i)) :=
  (tendsto_pi_nhds.mp (prop_lessbasic_cesaro hd hw₀ hw)) i

/-- **Full Proposition `prop:lessbasic` (lines 655–664)**: combines `1 ≤ d ≤ 10` convergence to
`ODE.lvEqPt d` with all-dimension (`d ≥ 1`) permanence and coordinate/vector Cesàro convergence. -/
theorem prop_lessbasic {d : ℕ} (hd : 1 ≤ d) {w₀ : Fin d → ℝ}
    (hw₀ : w₀ ∈ lvPosOrthant d) {w : ℝ → Fin d → ℝ}
    (hw : IsGlobalForwardODESol (lvField d) univ w₀ w) :
    (d ≤ 10 → Tendsto w atTop (𝓝 (lvEqPt d))) ∧
    (∃ c > 0, ∀ t ∈ Ici 0, ∀ i : Fin d, c ≤ w t i) ∧
    Tendsto (fun t : ℝ ↦ fun i ↦ t⁻¹ * ∫ s in (0 : ℝ)..t, w s i) atTop (𝓝 (lvEqPt d)) :=
  ⟨fun hd10 ↦ lv_tendsto_eqPt_of_le_ten hd hd10 hw₀ hw,
   prop_lessbasic_permanence hd hw₀ hw,
   prop_lessbasic_cesaro hd hw₀ hw⟩

/-! ## 5. Non-Vacuity Witness Beyond Goh's `d ≤ 10` Barrier -/

/-- **Non-vacuity witness at `d = 11`**: the first dimension beyond Goh's `d ≤ 10` diagonal
Lyapunov barrier admits a unique global forward solution from `w₀ = fun _ ↦ 1` that is permanent
and satisfies Cesàro convergence to `ODE.lvEqPt 11` both coordinate-wise and as a vector. -/
theorem lv_cesaro_d11_witness :
    ∃ w : ℝ → Fin 11 → ℝ,
      IsGlobalForwardODESol (lvField 11) univ (fun _ ↦ 1) w ∧
      (∃ c > 0, ∀ t ∈ Ici 0, ∀ i : Fin 11, c ≤ w t i) ∧
      (∀ i : Fin 11,
        Tendsto (fun t : ℝ ↦ t⁻¹ * ∫ s in (0 : ℝ)..t, w s i) atTop (𝓝 (lvEqPt 11 i))) ∧
      Tendsto (fun t : ℝ ↦ fun i ↦ t⁻¹ * ∫ s in (0 : ℝ)..t, w s i) atTop (𝓝 (lvEqPt 11)) := by
  have hw₀ : (fun _ : Fin 11 ↦ (1 : ℝ)) ∈ lvPosOrthant 11 := fun _ ↦ zero_lt_one
  obtain ⟨w, hw, _, _⟩ := existsUnique_globalForwardODESol_lvField_of_nonneg (d := 11)
    (by omega) (lvPosOrthant_subset_lvNonnegOrthant 11 hw₀)
  exact ⟨w, hw, prop_lessbasic_permanence (by omega) hw₀ hw,
    prop_lessbasic_cesaro_coord (by omega) hw₀ hw,
    prop_lessbasic_cesaro (by omega) hw₀ hw⟩

end Papers.arxiv_2502_15673.ODE
