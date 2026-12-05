module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nico Tauchnitz, "Optimal control problems
   with free right end point", arXiv:2503.07134, https://arxiv.org/abs/2503.07134. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.07134/README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
public import Papers.arxiv_2503_07134.HalfLineSpaces
public import Papers.arxiv_2503_07134.PiecewiseSpaces
public import Papers.arxiv_2503_07134.VolterraControlDefs

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Floor
import Papers.arxiv_2503_07134.LinearIntegralEquations
import Papers.arxiv_2503_07134.NonlinearIntegralEquations
import Papers.arxiv_2503_07134.VolterraControlGradients
import Papers.arxiv_2503_07134.VolterraStieltjes

/-!
# Volterra Integral Optimal Control: Adjoint Equation Existence and Uniqueness

This module formalizes existence and uniqueness of the piecewise-continuous and piecewise-`C¹`
adjoint multipliers (`q ∈ PC([t₀, t₁], E)`, `p₀ ∈ PC₁([t₀, t₁], E)`, `p ∈ PC₁([t₀, t₁), E)`)
for the Volterra integral optimal control problem under strip regularity `𝒜^ℐ_Lip` in
Section 5 (`5-4-Beweis.tex`) of Nico Tauchnitz's monograph *Optimal control problems with free
right end point* (`arXiv:2503.07134v1`) under standard Lean axioms.

## Main declarations

* `existsUnique_pc_adjoint_volterra`: existence and uniqueness in `PC([t₀, t₁], E)` of the
  solution `q` to the backward linear Volterra adjoint integral equation.
* `existsUnique_volterra_adjoint`: existence of the Stieltjes and continuous-adjoint multipliers
  `p ∈ PC₁([t₀, t₁), E)` and `p₀ ∈ PC₁([t₀, t₁], E)` satisfying the adjoint differential
  equation, transversality conditions `p₀(t₁) = p(t₁⁻) = -∇S(x_*(t₁))` and `p(t₁) = 0`, and
  the terminal derivative identity.

## Source correspondence

* `5-4-Beweis.tex` (lines 17–32): `existsUnique_pc_adjoint_volterra`,
  `existsUnique_volterra_adjoint`.

## Formalization notes

None.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2503_07134

/-! ### Backward Volterra Adjoint Integral Equation and Multiplier Construction -/

section AdjointEquation

private lemma exists_mem_Ico_of_mem_Ico_sorted {a b : ℝ} {N : ℕ} {s : Fin (N + 2) → ℝ}
    (hs0 : s 0 = a) (hslast : s (Fin.last (N + 1)) = b) {t : ℝ} (ht : t ∈ Ico a b) :
    ∃ i : Fin (N + 1), t ∈ Ico (s i.castSucc) (s i.succ) := by
  classical
  let S : Finset (Fin (N + 2)) := Finset.univ.filter fun j ↦ s j ≤ t
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs0 ▸ ht.1⟩⟩
  set j := S.max' hS
  have hj : s j ≤ t := (Finset.mem_filter.mp (S.max'_mem hS)).2
  have hjlast : j ≠ Fin.last (N + 1) := fun h ↦ by rw [h, hslast] at hj; exact hj.not_gt ht.2
  refine ⟨j.castPred hjlast, by simpa only [Fin.castSucc_castPred] using hj, ?_⟩
  by_contra! hle
  have hlt : j < (j.castPred hjlast).succ := by
    simpa only [Fin.castSucc_castPred] using @Fin.castSucc_lt_succ (N + 1) (j.castPred hjlast)
  exact (S.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)).not_gt hlt

private lemma continuousOn_fixedIntegral_clm_of_pc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : ℝ → ℝ → E →L[ℝ] E} {q : ℝ → E} {c d a b : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn (fun p : ℝ × ℝ ↦ K p.1 p.2) (Icc c d ×ˢ Icc a b))
    (hq : IsPiecewiseContinuousOn q a b) :
    ContinuousOn (fun t ↦ ∫ τ in a..b, K t τ (q τ)) (Icc c d) := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · simpa using continuousOn_const (c := (0 : E))
  obtain ⟨B₀, hB₀⟩ := hq.bddAbove_norm
  let B : ℝ := max B₀ 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hq_bd : ∀ τ ∈ Icc a b, ‖q τ‖ ≤ B := fun τ hτ ↦ (hB₀ ⟨τ, hτ, rfl⟩).trans (le_max_left _ _)
  have hint : ∀ t ∈ Icc c d, IntervalIntegrable (fun τ ↦ K t τ (q τ)) volume a b := by
    intro t ht
    have hK_t : ContinuousOn (K t) (Icc a b) :=
      hK.comp (continuous_const.prodMk continuous_id).continuousOn fun τ hτ ↦ ⟨ht, hτ⟩
    exact (((isPiecewiseContinuousOn_of_continuousOn hK_t).clm_apply hq).intervalIntegrable
      hab_lt.le)
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  have hlen : 0 < b - a := sub_pos.mpr hab_lt
  obtain ⟨δ, hδ, hosc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hK)
    (ε / (2 * B * (b - a))) (by positivity)
  refine ⟨δ, hδ, fun t' ht' hdist ↦ ?_⟩
  rw [dist_eq_norm, ← intervalIntegral.integral_sub (hint t' ht') (hint t ht)]
  have hbd : ‖∫ τ in a..b, (K t' τ (q τ) - K t τ (q τ))‖ ≤
      ((ε / (2 * B * (b - a))) * B) * |b - a| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
    rw [uIoc_of_le hab_lt.le] at hτ
    have hτ_cc : τ ∈ Icc a b := ⟨hτ.1.le, hτ.2⟩
    have hprod : dist (t', τ) (t, τ) < δ := by simpa [Prod.dist_eq] using hdist
    have hK_diff : ‖K t' τ - K t τ‖ < ε / (2 * B * (b - a)) := by
      rw [← dist_eq_norm]
      exact hosc (t', τ) ⟨ht', hτ_cc⟩ (t, τ) ⟨ht, hτ_cc⟩ hprod
    rw [← sub_apply]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hK_diff.le (hq_bd τ hτ_cc) (norm_nonneg _) (by positivity))
  refine hbd.trans_lt ?_
  rw [abs_of_pos hlen]
  calc ((ε / (2 * B * (b - a))) * B) * (b - a) = ε / 2 := by
        field_simp [hB.ne', hlen.ne']
    _ < ε := half_lt_self hε

private lemma eq_zero_of_backward_volterra_gronwall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : ℝ → ℝ → E →L[ℝ] E} {a b M : ℝ} (hab : a ≤ b)
    (hM : 0 ≤ M) (hK : ∀ t ∈ Icc a b, ∀ τ ∈ Icc a b, ‖K t τ‖ ≤ M)
    {w : ℝ → E} (hw_pc : IsPiecewiseContinuousOn w a b)
    (hw_eq : ∀ t ∈ Icc a b, w t = ∫ τ in t..b, K t τ (w τ)) :
    ∀ t ∈ Icc a b, w t = 0 := by
  let u : ℝ → ℝ := fun t ↦ ‖w t‖
  have hu_pc : IsPiecewiseContinuousOn u a b := hw_pc.comp_continuous continuous_norm
  obtain ⟨C₀, hC₀⟩ := hu_pc.bddAbove_norm
  let C : ℝ := max C₀ 0
  have hC : 0 ≤ C := le_max_right _ _
  have hC_bd : ∀ t ∈ Icc a b, u t ≤ C := fun t ht ↦
    ((Real.norm_of_nonneg (norm_nonneg (w t))).symm.trans_le
      (hC₀ ⟨t, ht, rfl⟩)).trans (le_max_left _ _)
  have hint_u : IntervalIntegrable u volume a b := hu_pc.intervalIntegrable hab
  have hstep : ∀ k : ℕ, ∀ t ∈ Icc a b, u t ≤ C * (M * (b - t)) ^ k / (k.factorial : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro t ht
      simpa using hC_bd t ht
    | succ k ih =>
      intro t ht
      have hlen_pos : 0 ≤ b - t := sub_nonneg.mpr ht.2
      have h_rhs_int : IntervalIntegrable
          (fun τ ↦ M * (C * (M * (b - τ)) ^ k / (k.factorial : ℝ))) volume t b := by
        refine (Continuous.intervalIntegrable ?_ t b)
        exact continuous_const.mul ((continuous_const.mul ((continuous_const.mul
          (continuous_const.sub continuous_id)).pow k)).div_const _)
      have hbd : u t ≤ ∫ τ in t..b, M * (C * (M * (b - τ)) ^ k / (k.factorial : ℝ)) := by
        rw [show u t = ‖w t‖ from rfl, hw_eq t ht]
        refine intervalIntegral.norm_integral_le_of_norm_le ht.2 ?_ h_rhs_int
        filter_upwards with τ hτ
        have hτ_cc : τ ∈ Icc a b := ⟨ht.1.trans hτ.1.le, hτ.2⟩
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul (hK t ht τ hτ_cc) (ih τ hτ_cc) (norm_nonneg _) hM)
      have heval : (∫ τ in t..b, M * (C * (M * (b - τ)) ^ k / (k.factorial : ℝ))) =
          C * (M * (b - t)) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
        let F : ℝ → ℝ := fun τ ↦ -C * (M * (b - τ)) ^ (k + 1) / ((k + 1).factorial : ℝ)
        have hderiv : ∀ τ ∈ uIcc t b,
            HasDerivAt F (M * (C * (M * (b - τ)) ^ k / (k.factorial : ℝ))) τ := by
          intro τ _
          have h1 : HasDerivAt (fun s : ℝ ↦ M * (b - s)) (-M) τ := by
            simpa using (((hasDerivAt_id τ).const_sub b).const_mul M)
          have h2 := ((h1.pow (k + 1)).const_mul (-C)).div_const ((k + 1).factorial : ℝ)
          convert h2 using 1
          rw [Nat.factorial_succ]
          have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
          have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
          push_cast
          field_simp [hkf, hk1]
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv h_rhs_int]
        dsimp [F]
        simp [sub_self, zero_pow (Nat.succ_ne_zero k)]
        ring
      exact hbd.trans_eq heval
  intro t ht
  have htend : Tendsto (fun k : ℕ ↦ C * (M * (b - t)) ^ k / (k.factorial : ℝ)) atTop (𝓝 0) := by
    have := (FloorSemiring.tendsto_pow_div_factorial_atTop (M * (b - t))).const_mul C
    simpa [mul_div_assoc] using this
  have hle0 : u t ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds htend (fun k ↦ hstep k t ht)
  exact norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _))

/-- **Existence and uniqueness of `q ∈ PC([t₀, t₁], E)` solving the Volterra adjoint integral
equation** (`LemmaDGL2`, `5-4-Beweis.tex:17-24`):
`q(t) = ∫_t^{t₁} φ_x^T(τ, t, x_*(t), u_*(t)) q(τ) dτ + φ_x^T(t₁, t, x_*(t), u_*(t)) ∇S(x_*(t₁)) +`
`∇_x f(t, x_*(t), u_*(t))`. -/
theorem existsUnique_pc_adjoint_volterra {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [TopologicalSpace X]
    {P : VolterraControlProblem E X} {x_star : ℝ → E} {u_star : ℝ → X} {γ : ℝ}
    (ht01 : P.t₀ < P.t₁) (hx_cont : ContinuousOn x_star (Icc P.t₀ P.t₁))
    (hu_pc : IsPiecewiseContinuousOn u_star P.t₀ P.t₁) (hreg : P.IsLipRegularWith x_star γ) :
    ∃ q : ℝ → E,
      IsPiecewiseContinuousOn q P.t₀ P.t₁ ∧
      (∀ t ∈ Icc P.t₀ P.t₁,
        q t = (∫ τ in t..P.t₁,
            ContinuousLinearMap.adjoint
              (fderiv ℝ (fun y ↦ P.φ τ t y (u_star t)) (x_star t)) (q τ)) +
          ContinuousLinearMap.adjoint
            (fderiv ℝ (fun y ↦ P.φ P.t₁ t y (u_star t)) (x_star t))
            (gradient P.S (x_star P.t₁)) +
          gradient (fun y ↦ P.f t y (u_star t)) (x_star t)) ∧
      (∀ q' : ℝ → E, IsPiecewiseContinuousOn q' P.t₀ P.t₁ →
        (∀ t ∈ Icc P.t₀ P.t₁,
          q' t = (∫ τ in t..P.t₁,
              ContinuousLinearMap.adjoint
                (fderiv ℝ (fun y ↦ P.φ τ t y (u_star t)) (x_star t)) (q' τ)) +
            ContinuousLinearMap.adjoint
              (fderiv ℝ (fun y ↦ P.φ P.t₁ t y (u_star t)) (x_star t))
              (gradient P.S (x_star P.t₁)) +
            gradient (fun y ↦ P.f t y (u_star t)) (x_star t)) →
        EqOn q' q (Icc P.t₀ P.t₁)) := by
  obtain ⟨hγ, _, _, hdiff, hfx_cont, hφx_cont, _⟩ :=
    (VolterraControlProblem.isLipRegularWith_iff P x_star γ).mp hreg
  obtain ⟨N, s, g, hs_mono, hs0, hslast, hg_cont, hg_eq, hgb⟩ :=
    hu_pc.exists_continuousExtension_pieces ht01
  let K_raw : ℝ → ℝ → X → (E →L[ℝ] E) := fun t τ u ↦
    ContinuousLinearMap.adjoint (fderiv ℝ (fun y ↦ P.φ τ t y u) (x_star t))
  let ζ_raw : ℝ → X → E := fun t u ↦
    ContinuousLinearMap.adjoint (fderiv ℝ (fun y ↦ P.φ P.t₁ t y u) (x_star t))
      (gradient P.S (x_star P.t₁)) +
      (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun y ↦ P.f t y u) (x_star t))
  have hs_sub : ∀ i : Fin (N + 1), Icc (s i.castSucc) (s i.succ) ⊆ Icc P.t₀ P.t₁ :=
    fun i _ hr ↦ ⟨hs0 ▸ (hs_mono.monotone (Fin.zero_le _) |>.trans hr.1),
      hr.2.trans (hslast ▸ hs_mono.monotone (Fin.le_last _))⟩
  have hK_cont : ∀ i : Fin (N + 1), ContinuousOn (fun p : ℝ × ℝ ↦ K_raw p.1 p.2 (g i p.1))
      (Icc (s i.castSucc) (s i.succ) ×ˢ Icc P.t₀ P.t₁) := by
    intro i
    have hfst : ContinuousOn (fun p : ℝ × ℝ ↦ p.1)
        (Icc (s i.castSucc) (s i.succ) ×ˢ Icc P.t₀ P.t₁) := continuous_fst.continuousOn
    have hsnd : ContinuousOn (fun p : ℝ × ℝ ↦ p.2)
        (Icc (s i.castSucc) (s i.succ) ×ˢ Icc P.t₀ P.t₁) := continuous_snd.continuousOn
    have hmap : ContinuousOn (fun p : ℝ × ℝ ↦ (p.2, p.1, x_star p.1, g i p.1))
        (Icc (s i.castSucc) (s i.succ) ×ˢ Icc P.t₀ P.t₁) :=
      hsnd.prodMk (hfst.prodMk
        ((hx_cont.comp hfst fun _ hp ↦ hs_sub i hp.1).prodMk
          ((hg_cont i).comp hfst fun _ hp ↦ hp.1)))
    exact ContinuousLinearMap.adjoint.continuous.comp_continuousOn
      (hφx_cont.comp hmap fun p hp ↦ ⟨hp.2, hs_sub i hp.1, by simpa using hγ⟩)
  have hζ_cont : ∀ i : Fin (N + 1), ContinuousOn (fun t ↦ ζ_raw t (g i t))
      (Icc (s i.castSucc) (s i.succ)) := by
    intro i
    have h1 : ContinuousOn (fun t ↦ ContinuousLinearMap.adjoint
        (fderiv ℝ (fun y ↦ P.φ P.t₁ t y (g i t)) (x_star t)) (gradient P.S (x_star P.t₁)))
        (Icc (s i.castSucc) (s i.succ)) :=
      (ContinuousLinearMap.apply ℝ E (gradient P.S (x_star P.t₁))).continuous.comp_continuousOn
        ((hK_cont i).comp (continuous_id.prodMk continuous_const).continuousOn
          fun t ht ↦ ⟨ht, right_mem_Icc.mpr ht01.le⟩)
    have hmap_f : ContinuousOn (fun t : ℝ ↦ (t, x_star t, g i t))
        (Icc (s i.castSucc) (s i.succ)) :=
      continuous_id.continuousOn.prodMk ((hx_cont.mono (hs_sub i)).prodMk (hg_cont i))
    have h2 : ContinuousOn (fun t ↦ (InnerProductSpace.toDual ℝ E).symm
        (fderiv ℝ (fun y ↦ P.f t y (g i t)) (x_star t))) (Icc (s i.castSucc) (s i.succ)) :=
      (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
        (hfx_cont.comp hmap_f fun t ht ↦ ⟨hs_sub i ht, by simpa using hγ⟩)
    exact h1.add h2
  have hζ_eq : ∀ t ∈ Icc P.t₀ P.t₁,
      ζ_raw t (u_star t) =
        ContinuousLinearMap.adjoint (fderiv ℝ (fun y ↦ P.φ P.t₁ t y (u_star t)) (x_star t))
          (gradient P.S (x_star P.t₁)) + gradient (fun y ↦ P.f t y (u_star t)) (x_star t) := by
    intro t ht
    have hdf := (hdiff t ht (x_star t) (by simpa using hγ) (u_star t)).1
    have hgrad : (InnerProductSpace.toDual ℝ E).symm
        (fderiv ℝ (fun y ↦ P.f t y (u_star t)) (x_star t)) =
        gradient (fun y ↦ P.f t y (u_star t)) (x_star t) := by
      apply (InnerProductSpace.toDual ℝ E).injective
      rw [LinearIsometryEquiv.apply_symm_apply]
      exact ((hasGradientAt_iff_hasFDerivAt.mp hdf.hasGradientAt).unique hdf.hasFDerivAt).symm
    dsimp [ζ_raw]
    rw [hgrad]
  have hback : ∀ m : ℕ, m ≤ N + 1 →
      ∃ q : ℝ → E,
        IsPiecewiseContinuousOn q (s ⟨N + 1 - m, by omega⟩) P.t₁ ∧
        ∀ t ∈ Icc (s ⟨N + 1 - m, by omega⟩) P.t₁,
          q t = (∫ τ in t..P.t₁, K_raw t τ (u_star t) (q τ)) + ζ_raw t (u_star t) := by
    intro m
    induction m with
    | zero =>
      intro _
      have hidx : (⟨N + 1 - 0, by omega⟩ : Fin (N + 2)) = Fin.last (N + 1) := by ext; simp
      rw [hidx, hslast]
      refine ⟨fun _ ↦ ζ_raw P.t₁ (u_star P.t₁),
        isPiecewiseContinuousOn_of_continuousOn continuousOn_const, fun t ht ↦ ?_⟩
      obtain rfl := le_antisymm ht.2 ht.1
      simp
    | succ m ih =>
      intro hm
      obtain ⟨q_tail, hq_tail_pc, hq_tail_eq⟩ := ih (Nat.le_of_succ_le hm)
      let i : Fin (N + 1) := ⟨N - m, by omega⟩
      have hi_cast : i.castSucc = ⟨N + 1 - (m + 1), by omega⟩ := by ext; dsimp [i]; omega
      have hi_succ : i.succ = ⟨N + 1 - m, by omega⟩ := by ext; dsimp [i]; omega
      rw [← hi_succ] at hq_tail_pc hq_tail_eq
      rw [← hi_cast]
      have hsi_lt : s i.castSucc < s i.succ := hs_mono Fin.castSucc_lt_succ
      have hsi_sub : s i.succ ≤ P.t₁ := hslast ▸ hs_mono.monotone (Fin.le_last _)
      have htail_cont : ContinuousOn
          (fun t ↦ ∫ τ in s i.succ..P.t₁, K_raw t τ (g i t) (q_tail τ))
          (Icc (s i.castSucc) (s i.succ)) :=
        continuousOn_fixedIntegral_clm_of_pc hsi_sub
          ((hK_cont i).mono (Set.prod_mono Subset.rfl
            (Icc_subset_Icc_left (hs0 ▸ hs_mono.monotone (Fin.zero_le i.succ)))))
          hq_tail_pc
      let F : ℝ → E := fun t ↦
        ζ_raw t (g i t) + ∫ τ in s i.succ..P.t₁, K_raw t τ (g i t) (q_tail τ)
      have hF_cont : ContinuousOn F (Icc (s i.castSucc) (s i.succ)) :=
        (hζ_cont i).add htail_cont
      have hK_neg_cont : IsContInTPiecewiseContInS (fun t τ ↦ -K_raw t τ (g i t))
          (s i.castSucc) (s i.succ) := by
        refine isContInTPiecewiseContInS_of_continuousOn hsi_lt ?_
        exact ((hK_cont i).mono (Set.prod_mono Subset.rfl (hs_sub i))).neg
      have hzero_pc : IsPiecewiseContinuousOn (0 : ℝ → E) (s i.castSucc) (s i.succ) :=
        isPiecewiseContinuousOn_of_continuousOn continuousOn_const
      obtain ⟨q_i, hqi_cont, hqi_eq, _⟩ := existsUnique_continuousOn_volterra hK_neg_cont
        hzero_pc hF_cont (right_mem_Icc.mpr hsi_lt.le)
      have hqi_sol : ∀ t ∈ Icc (s i.castSucc) (s i.succ),
          q_i t = (∫ τ in t..s i.succ, K_raw t τ (g i t) (q_i τ)) +
            (∫ τ in s i.succ..P.t₁, K_raw t τ (g i t) (q_tail τ)) + ζ_raw t (g i t) := by
        intro t ht
        have h1 := hqi_eq t ht
        simp only [Pi.zero_apply, add_zero, neg_apply, intervalIntegral.integral_neg,
          sub_neg_eq_add] at h1
        have h2 : q_i t = F t - ∫ τ in s i.succ..t, K_raw t τ (g i t) (q_i τ) := by
          rw [h1]; abel
        rw [h2, intervalIntegral.integral_symm t (s i.succ), sub_neg_eq_add]
        dsimp [F]; abel
      rcases eq_or_ne m 0 with rfl | hm0
      · have hi_last : i = Fin.last N := Fin.ext (Nat.sub_zero N)
        have hsi_t1 : s i.succ = P.t₁ := by rw [hi_last, Fin.succ_last, hslast]
        refine ⟨q_i, ?_, fun t ht ↦ ?_⟩
        · rw [← hsi_t1]; exact isPiecewiseContinuousOn_of_continuousOn hqi_cont
        · have ht' : t ∈ Icc (s i.castSucc) (s i.succ) := hsi_t1 ▸ ht
          have hsol_t := hqi_sol t ht'
          rw [hsi_t1, intervalIntegral.integral_same, add_zero] at hsol_t
          rcases ht'.2.eq_or_lt with hteq | htlt
          · have hteq' : t = P.t₁ := hteq.trans hsi_t1
            rw [hteq'] at hsol_t ⊢
            have hgb_eq : g i P.t₁ = u_star P.t₁ := by rw [hi_last]; exact hgb
            rw [hgb_eq] at hsol_t
            exact hsol_t
          · rw [hg_eq i ⟨ht'.1, htlt⟩] at hsol_t
            simpa [hsi_t1] using hsol_t
      · have hsi_lt_t1 : s i.succ < P.t₁ := by
          rw [← hslast]
          refine hs_mono (Fin.lt_def.mpr ?_)
          change i.succ.1 < N + 1
          dsimp [i]
          omega
        let q_new : ℝ → E := fun t ↦ if t < s i.succ then q_i t else q_tail t
        have hq_new_pc : IsPiecewiseContinuousOn q_new (s i.castSucc) P.t₁ :=
          (isPiecewiseContinuousOn_of_continuousOn hqi_cont).piecewise_lt_split hq_tail_pc
            ⟨hsi_lt, hsi_lt_t1⟩
        refine ⟨q_new, hq_new_pc, fun t ht ↦ ?_⟩
        rcases lt_or_ge t (s i.succ) with hlt | hge
        · have ht_i : t ∈ Ico (s i.castSucc) (s i.succ) := ⟨ht.1, hlt⟩
          have hsol_t := hqi_sol t (Ico_subset_Icc_self ht_i)
          rw [hg_eq i ht_i] at hsol_t
          have hK_g : ContinuousOn (fun τ ↦ K_raw t τ (u_star t)) (Icc P.t₀ P.t₁) := by
            rw [← hg_eq i ht_i]
            exact (hK_cont i).comp (continuous_const.prodMk continuous_id).continuousOn
              fun τ hτ ↦ ⟨Ico_subset_Icc_self ht_i, hτ⟩
          have hpc_1 : IsPiecewiseContinuousOn (fun τ ↦ K_raw t τ (u_star t) (q_i τ))
              (s i.castSucc) (s i.succ) :=
            ((isPiecewiseContinuousOn_of_continuousOn
              (hK_g.mono (hs_sub i))).clm_apply (isPiecewiseContinuousOn_of_continuousOn hqi_cont))
          have hpc_2 : IsPiecewiseContinuousOn (fun τ ↦ K_raw t τ (u_star t) (q_tail τ))
              (s i.succ) P.t₁ :=
            ((isPiecewiseContinuousOn_of_continuousOn (hK_g.mono (Icc_subset_Icc_left
              (hs0 ▸ hs_mono.monotone (Fin.zero_le i.succ))))).clm_apply hq_tail_pc)
          have hint_1 : IntervalIntegrable (fun τ ↦ K_raw t τ (u_star t) (q_new τ))
              volume t (s i.succ) := by
            refine (hpc_1.intervalIntegrable hsi_lt.le |>.mono_set
              (uIcc_subset_uIcc (uIcc_of_le hsi_lt.le ▸ Ico_subset_Icc_self ht_i)
                (uIcc_of_le hsi_lt.le ▸ right_mem_Icc.mpr hsi_lt.le))).congr_uIoo fun τ hτ ↦ ?_
            rw [uIoo_of_le hlt.le] at hτ
            simp [q_new, hτ.2]
          have hint_2 : IntervalIntegrable (fun τ ↦ K_raw t τ (u_star t) (q_new τ))
              volume (s i.succ) P.t₁ := by
            refine (hpc_2.intervalIntegrable hsi_lt_t1.le).congr_uIoo fun τ hτ ↦ ?_
            rw [uIoo_of_le hsi_lt_t1.le] at hτ
            simp [q_new, not_lt.mpr hτ.1.le]
          have hi1 : ∫ τ in t..s i.succ, K_raw t τ (u_star t) (q_new τ) =
              ∫ τ in t..s i.succ, K_raw t τ (u_star t) (q_i τ) := by
            refine intervalIntegral.integral_congr_uIoo fun τ hτ ↦ ?_
            rw [uIoo_of_le hlt.le] at hτ
            simp [q_new, hτ.2]
          have hi2 : ∫ τ in s i.succ..P.t₁, K_raw t τ (u_star t) (q_new τ) =
              ∫ τ in s i.succ..P.t₁, K_raw t τ (u_star t) (q_tail τ) := by
            refine intervalIntegral.integral_congr_uIoo fun τ hτ ↦ ?_
            rw [uIoo_of_le hsi_lt_t1.le] at hτ
            simp [q_new, not_lt.mpr hτ.1.le]
          rw [show q_new t = q_i t from ite_eq_left hlt, hsol_t, ← hi1, ← hi2,
            intervalIntegral.integral_add_adjacent_intervals hint_1 hint_2]
        · have ht_tail : t ∈ Icc (s i.succ) P.t₁ := ⟨hge, ht.2⟩
          have hi_eq : ∫ τ in t..P.t₁, K_raw t τ (u_star t) (q_new τ) =
              ∫ τ in t..P.t₁, K_raw t τ (u_star t) (q_tail τ) := by
            refine intervalIntegral.integral_congr_uIoo fun τ hτ ↦ ?_
            rw [uIoo_of_le ht.2] at hτ
            simp [q_new, not_lt.mpr (hge.trans hτ.1.le)]
          rw [show q_new t = q_tail t from ite_eq_right (not_lt.mpr hge), hi_eq,
            hq_tail_eq t ht_tail]
  obtain ⟨q, hq_pc, hq_eq⟩ := hback (N + 1) le_rfl
  have hidx0 : (⟨N + 1 - (N + 1), by omega⟩ : Fin (N + 2)) = 0 := Fin.ext (Nat.sub_self _)
  rw [hidx0, hs0] at hq_pc hq_eq
  have hK_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc P.t₀ P.t₁, ∀ τ ∈ Icc P.t₀ P.t₁,
      ‖K_raw t τ (u_star t)‖ ≤ M := by
    have hM_i : ∀ i : Fin (N + 1), ∃ M_i : ℝ, 0 ≤ M_i ∧
        ∀ p ∈ Icc (s i.castSucc) (s i.succ) ×ˢ Icc P.t₀ P.t₁,
          ‖K_raw p.1 p.2 (g i p.1)‖ ≤ M_i := fun i ↦ by
      obtain ⟨B, hB⟩ := ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
        (continuous_norm.comp_continuousOn (hK_cont i))).bddAbove
      exact ⟨max 0 B, le_max_left _ _, fun p hp ↦ (hB ⟨p, hp, rfl⟩).trans (le_max_right _ _)⟩
    choose M_i hM0 hM_bd using hM_i
    refine ⟨Finset.univ.sup' Finset.univ_nonempty M_i,
      (hM0 0).trans (Finset.le_sup' M_i (Finset.mem_univ 0)), fun t ht τ hτ ↦ ?_⟩
    rcases ht.2.eq_or_lt with rfl | htb
    · have hm : P.t₁ ∈ Icc (s (Fin.last N).castSucc) (s (Fin.last N).succ) := by
        simpa [Fin.succ_last, hslast] using
          right_mem_Icc.mpr (hs_mono (Fin.castSucc_lt_succ (i := Fin.last N))).le
      have h1 := (hM_bd (Fin.last N) (P.t₁, τ) ⟨hm, hτ⟩).trans
        (Finset.le_sup' M_i (Finset.mem_univ _))
      dsimp only [K_raw] at h1 ⊢
      rw [← hgb]
      exact h1
    · obtain ⟨i, hi⟩ := exists_mem_Ico_of_mem_Ico_sorted hs0 hslast ⟨ht.1, htb⟩
      have h1 := (hM_bd i (t, τ) ⟨Ico_subset_Icc_self hi, hτ⟩).trans
        (Finset.le_sup' M_i (Finset.mem_univ i))
      dsimp only [K_raw] at h1 ⊢
      rw [← hg_eq i hi]
      exact h1
  obtain ⟨M, hM0, hM⟩ := hK_bdd
  refine ⟨q, hq_pc, fun t ht ↦ ?_, fun q' hq'_pc hq'_eq t ht ↦ ?_⟩
  · have hq_t := hq_eq t ht
    rw [hζ_eq t ht] at hq_t
    dsimp only [K_raw] at hq_t
    rw [hq_t, add_assoc]
  · let w : ℝ → E := fun r ↦ q' r - q r
    have hw_pc : IsPiecewiseContinuousOn w P.t₀ P.t₁ := hq'_pc.sub hq_pc
    have hw_eq : ∀ r ∈ Icc P.t₀ P.t₁, w r = ∫ τ in r..P.t₁, K_raw r τ (u_star r) (w τ) := by
      intro r hr
      have hK_r : ContinuousOn (fun τ ↦ K_raw r τ (u_star r)) (Icc P.t₀ P.t₁) := by
        have hmap : ContinuousOn (fun τ : ℝ ↦ (τ, r, x_star r, u_star r)) (Icc P.t₀ P.t₁) :=
          continuous_id.continuousOn.prodMk
            (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_const))
        exact ContinuousLinearMap.adjoint.continuous.comp_continuousOn
          (hφx_cont.comp hmap fun τ hτ ↦ ⟨hτ, hr, by simpa using hγ⟩)
      have h1 : IntervalIntegrable (fun τ ↦ K_raw r τ (u_star r) (q' τ)) volume r P.t₁ :=
        (((isPiecewiseContinuousOn_of_continuousOn hK_r).clm_apply hq'_pc).intervalIntegrable
          ht01.le).mono_set (uIcc_subset_uIcc (uIcc_of_le ht01.le ▸ hr)
            (uIcc_of_le ht01.le ▸ right_mem_Icc.mpr ht01.le))
      have h2 : IntervalIntegrable (fun τ ↦ K_raw r τ (u_star r) (q τ)) volume r P.t₁ :=
        (((isPiecewiseContinuousOn_of_continuousOn hK_r).clm_apply hq_pc).intervalIntegrable
          ht01.le).mono_set (uIcc_subset_uIcc (uIcc_of_le ht01.le ▸ hr)
            (uIcc_of_le ht01.le ▸ right_mem_Icc.mpr ht01.le))
      have hq'r := hq'_eq r hr
      have hqr := hq_eq r hr
      rw [hζ_eq r hr] at hqr
      dsimp only [K_raw] at hqr ⊢
      dsimp [w]
      rw [hq'r, hqr]
      have halg : (∫ τ in r..P.t₁, K_raw r τ (u_star r) (q' τ)) +
            K_raw r P.t₁ (u_star r) (gradient P.S (x_star P.t₁)) +
            gradient (fun y ↦ P.f r y (u_star r)) (x_star r) -
          ((∫ τ in r..P.t₁, K_raw r τ (u_star r) (q τ)) +
            (K_raw r P.t₁ (u_star r) (gradient P.S (x_star P.t₁)) +
            gradient (fun y ↦ P.f r y (u_star r)) (x_star r))) =
          (∫ τ in r..P.t₁, K_raw r τ (u_star r) (q' τ)) -
            ∫ τ in r..P.t₁, K_raw r τ (u_star r) (q τ) := by abel
      rw [halg, ← intervalIntegral.integral_sub h1 h2]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      exact ((K_raw r τ (u_star r)).map_sub _ _).symm
    exact sub_eq_zero.mp (eq_zero_of_backward_volterra_gronwall ht01.le hM0 hM hw_pc hw_eq t ht)

/-- **Existence of the Stieltjes and continuous-adjoint multipliers** (`p ∈ PC₁([t₀, t₁), E)` and
`p₀ ∈ PC₁([t₀, t₁], E)`): constructs `q` from `existsUnique_pc_adjoint_volterra`, sets
`p₀(t) = -∇S(x_*(t₁)) - ∫_t^{t₁} q(τ) dτ` and `p(t) = if t < t₁ then p₀(t) else 0`, and verifies
both adjoint integral/differential equations, transversality conditions, and the terminal derivative
formula `ṗ₀(t₁) = φ_x^T(t₁, t₁, x_*(t₁), u_*(t₁)) ∇S(x_*(t₁)) + ∇_x f(t₁, x_*(t₁), u_*(t₁))`. -/
theorem existsUnique_volterra_adjoint {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [TopologicalSpace X]
    {P : VolterraControlProblem E X} {x_star : ℝ → E} {u_star : ℝ → X} {γ : ℝ}
    (ht01 : P.t₀ < P.t₁) (hx_cont : ContinuousOn x_star (Icc P.t₀ P.t₁))
    (hu_pc : IsPiecewiseContinuousOn u_star P.t₀ P.t₁) (hreg : P.IsLipRegularWith x_star γ) :
    ∃ (p p₀ q : ℝ → E),
      IsPiecewiseContinuousOn q P.t₀ P.t₁ ∧
      TauCeti.IsPiecewiseC1On p₀ P.t₀ P.t₁ ∧
      IsPiecewiseC1HalfOpen p P.t₀ P.t₁ ∧
      EqOn p p₀ (Ico P.t₀ P.t₁) ∧
      (∀ t ∈ Icc P.t₀ P.t₁, pwDeriv p₀ P.t₁ t = q t) ∧
      (∀ t ∈ Ico P.t₀ P.t₁, pwDeriv p P.t₁ t = q t) ∧
      p₀ P.t₁ = -gradient P.S (x_star P.t₁) ∧
      p P.t₁ = 0 ∧
      Function.leftLim p P.t₁ = -gradient P.S (x_star P.t₁) ∧
      (∀ t ∈ Ico P.t₀ P.t₁,
        pwDeriv p P.t₁ t = -gradient (fun y ↦ volterraPontryagin P t y (u_star t) p) (x_star t) ∧
        pwDeriv p P.t₁ t =
          (∫ᵛ τ in Ioc t P.t₁,
            ContinuousLinearMap.adjoint
              (fderiv ℝ (fun y ↦ P.φ τ t y (u_star t)) (x_star t))
              ∂[ContinuousLinearMap.id ℝ (E →L[ℝ] E); volterraStieltjesMeasure p P.t₀ P.t₁]) +
            gradient (fun y ↦ P.f t y (u_star t)) (x_star t)) ∧
      (∀ t ∈ Icc P.t₀ P.t₁,
        pwDeriv p₀ P.t₁ t =
          -gradient (fun y ↦ volterraContinuousPontryagin P t y (u_star t) p₀) (x_star t)) ∧
      pwDeriv p₀ P.t₁ P.t₁ =
        ContinuousLinearMap.adjoint
          (fderiv ℝ (fun y ↦ P.φ P.t₁ P.t₁ y (u_star P.t₁)) (x_star P.t₁))
          (gradient P.S (x_star P.t₁)) +
          gradient (fun y ↦ P.f P.t₁ y (u_star P.t₁)) (x_star P.t₁) := by
  obtain ⟨q, hq_pc, hq_eq, _⟩ := existsUnique_pc_adjoint_volterra ht01 hx_cont hu_pc hreg
  let C : E := -gradient P.S (x_star P.t₁) - ∫ τ in P.t₀..P.t₁, q τ
  let p₀ : ℝ → E := fun t ↦ C + ∫ τ in P.t₀..t, q τ
  let p : ℝ → E := fun t ↦ if t < P.t₁ then p₀ t else 0
  have hint_q : IntervalIntegrable q volume P.t₀ P.t₁ := hq_pc.intervalIntegrable ht01.le
  have hp₀_pc1 : TauCeti.IsPiecewiseC1On p₀ P.t₀ P.t₁ :=
    (TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_const).add
      (intervalIntegral_isPiecewiseContinuousOn_isPiecewiseC1On hq_pc ht01.le)
  have heq_p : EqOn p p₀ (Ico P.t₀ P.t₁) := fun t ht ↦ ite_eq_left ht.2
  have hp_ho : IsPiecewiseC1HalfOpen p P.t₀ P.t₁ := ⟨p₀, hp₀_pc1, heq_p⟩
  have hp₀_end : p₀ P.t₁ = -gradient P.S (x_star P.t₁) := by
    dsimp [p₀, C]; abel
  have hp_end : p P.t₁ = 0 := ite_eq_right (lt_irrefl P.t₁)
  have hp_lim : Function.leftLim p P.t₁ = -gradient P.S (x_star P.t₁) := by
    rw [IsPiecewiseC1HalfOpen.leftLim_eq_of_witness ht01 hp₀_pc1 heq_p, hp₀_end]
  have hp₀_pw : ∀ t ∈ Icc P.t₀ P.t₁, pwDeriv p₀ P.t₁ t = q t := by
    intro t ht
    have hpw := pwDeriv_intervalIntegral_eq_of_mem_Icc hq_pc ht01 ht
    have hF_pc1 : TauCeti.IsPiecewiseC1On (fun u ↦ ∫ τ in P.t₀..u, q τ) P.t₀ P.t₁ :=
      intervalIntegral_isPiecewiseContinuousOn_isPiecewiseC1On hq_pc ht01.le
    obtain ⟨_, hF_R, hF_L, _⟩ := (tauCeti_isPiecewiseC1On_iff_pwDeriv ht01.le).mp hF_pc1
    rcases ht.2.eq_or_lt with rfl | htb
    · rw [pwDeriv_of_ge le_rfl] at hpw ⊢
      rw [← hpw]
      exact (HasDerivWithinAt.const_add C (hF_L ht01).hasDerivWithinAt).derivWithin
        (uniqueDiffWithinAt_Iic P.t₁)
    · rw [pwDeriv_of_lt htb] at hpw ⊢
      rw [← hpw]
      exact (HasDerivWithinAt.const_add C (hF_R t ⟨ht.1, htb⟩).hasDerivWithinAt).derivWithin
        (uniqueDiffWithinAt_Ici t)
  have hp_pw : ∀ t ∈ Ico P.t₀ P.t₁, pwDeriv p P.t₁ t = q t := by
    intro t ht
    rw [← hp₀_pw t (Ico_subset_Icc_self ht), pwDeriv_of_lt ht.2, pwDeriv_of_lt ht.2,
      ← derivWithin_inter (Iio_mem_nhds ht.2) (f := p),
      ← derivWithin_inter (Iio_mem_nhds ht.2) (f := p₀)]
    refine derivWithin_congr (fun u hu ↦ ?_) (heq_p ht)
    exact heq_p ⟨ht.1.trans hu.1, hu.2⟩
  have hγ : 0 < γ := ((VolterraControlProblem.isLipRegularWith_iff P x_star γ).mp hreg).1
  have hp_adj : ∀ t ∈ Ico P.t₀ P.t₁,
      pwDeriv p P.t₁ t = -gradient (fun y ↦ volterraPontryagin P t y (u_star t) p) (x_star t) ∧
      pwDeriv p P.t₁ t =
        (∫ᵛ τ in Ioc t P.t₁,
          ContinuousLinearMap.adjoint
            (fderiv ℝ (fun y ↦ P.φ τ t y (u_star t)) (x_star t))
            ∂[ContinuousLinearMap.id ℝ (E →L[ℝ] E); volterraStieltjesMeasure p P.t₀ P.t₁]) +
          gradient (fun y ↦ P.f t y (u_star t)) (x_star t) := by
    intro t ht
    have hst := neg_gradient_volterraPontryagin_eq_stieltjes (u := u_star t) ht01 hreg hp_ho ht
    have hint_pw : ∫ τ in t..P.t₁,
        ContinuousLinearMap.adjoint (fderiv ℝ (fun y ↦ P.φ τ t y (u_star t)) (x_star t))
          (pwDeriv p P.t₁ τ) =
        ∫ τ in t..P.t₁,
          ContinuousLinearMap.adjoint (fderiv ℝ (fun y ↦ P.φ τ t y (u_star t)) (x_star t))
            (q τ) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae := IsPiecewiseC1HalfOpen.pwDeriv_ae_eq heq_p
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc] at hae
      filter_upwards [hae] with τ hτ hmem
      have hτ_Ioc : τ ∈ Ioc P.t₀ P.t₁ := by
        rw [uIoc_of_le ht.2.le] at hmem
        exact ⟨ht.1.trans_lt hmem.1, hmem.2⟩
      rw [hτ hτ_Ioc, hp₀_pw τ (Ioc_subset_Icc_self hτ_Ioc)]
    have hx_t : ‖x_star t - x_star t‖ < γ := by simpa using hγ
    have hgrad_val : -gradient (fun y ↦ volterraPontryagin P t y (u_star t) p) (x_star t) =
        q t := by
      rw [gradient_volterraPontryagin ht01 hreg hp_ho ht hx_t, hint_pw, hp_end, hp_lim,
        zero_sub, neg_neg, hq_eq t (Ico_subset_Icc_self ht)]
      abel
    rw [hp_pw t ht]
    exact ⟨hgrad_val.symm, hgrad_val ▸ hst⟩
  have hp₀_adj : ∀ t ∈ Icc P.t₀ P.t₁,
      pwDeriv p₀ P.t₁ t =
        -gradient (fun y ↦ volterraContinuousPontryagin P t y (u_star t) p₀) (x_star t) := by
    intro t ht
    have hx_t : ‖x_star t - x_star t‖ < γ := by simpa using hγ
    rw [hp₀_pw t ht, gradient_volterraContinuousPontryagin ht01 hreg hp₀_pc1 ht hx_t,
      hp₀_end, map_neg]
    have hint_p₀ : ∫ τ in t..P.t₁,
        ContinuousLinearMap.adjoint (fderiv ℝ (fun y ↦ P.φ τ t y (u_star t)) (x_star t))
          (pwDeriv p₀ P.t₁ τ) =
        ∫ τ in t..P.t₁,
          ContinuousLinearMap.adjoint (fderiv ℝ (fun y ↦ P.φ τ t y (u_star t)) (x_star t))
            (q τ) := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      have hτ_cc : τ ∈ Icc P.t₀ P.t₁ :=
        (uIcc_of_le ht01.le ▸ uIcc_subset_uIcc (uIcc_of_le ht01.le ▸ ht)
          (uIcc_of_le ht01.le ▸ right_mem_Icc.mpr ht01.le)) hτ
      rw [hp₀_pw τ hτ_cc]
    rw [hint_p₀, hq_eq t ht]
    abel
  have hterm_deriv : pwDeriv p₀ P.t₁ P.t₁ =
      ContinuousLinearMap.adjoint
        (fderiv ℝ (fun y ↦ P.φ P.t₁ P.t₁ y (u_star P.t₁)) (x_star P.t₁))
        (gradient P.S (x_star P.t₁)) +
        gradient (fun y ↦ P.f P.t₁ y (u_star P.t₁)) (x_star P.t₁) := by
    rw [hp₀_pw P.t₁ (right_mem_Icc.mpr ht01.le), hq_eq P.t₁ (right_mem_Icc.mpr ht01.le)]
    simp
  exact ⟨p, p₀, q, hq_pc, hp₀_pc1, hp_ho, heq_p, hp₀_pw, hp_pw, hp₀_end, hp_end, hp_lim,
    hp_adj, hp₀_adj, hterm_deriv⟩

end AdjointEquation

end Papers.arxiv_2503_07134
