module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyang Huang, Dante Kalise, Hicham
   Kouhkouh, "Non-Convex Global Optimization as an Optimal Stabilization Problem: Convergence
   Rates", arXiv:2511.11122, https://arxiv.org/abs/2511.11122. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Dynamics.AubryMather.ViscosityCell
public import Papers.arxiv_2511_11122.Defs

import PaperLib.Optimization.Control.TrajectoryCompactness
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.LineDeriv.Measurable
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Papers.arxiv_2511_11122.BellmanProps
import Papers.arxiv_2511_11122.CostAndLipschitz
import Papers.arxiv_2511_11122.ViscositySubdiff
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Sobolev.Mollification.Lipschitz
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Optimal Control Existence, HJB Viscosity Solutions, and Bounded-Control Equivalence

Existence of optimal bounded controls, Hamilton--Jacobi--Bellman viscosity sub- and supersolution
characterizations (`\eqref{eq: HJB}`, `\eqref{hjb rem B}`), classical HJB gradient identities at
differentiability points, and equivalence of bounded and unbounded control value functions under
standard Lean axioms (`arXiv:2511.11122`). The closed-loop
optimal feedback law and Section 3.1 Lyapunov stability results are
formalized downstream in `Papers/arxiv_2511_11122/FeedbackAndLyapunov.lean`.

## Source correspondence
- Section 2 (`main.tex:317-380, 443-458`): HJB equations `\eqref{eq: HJB}` and `\eqref{hjb rem B}`,
  Remark `\ref{rem: bounded controls}`, and existence of optimal controls (`main.tex:2358`).

## Formalization notes
None in the existence, HJB viscosity, and bounded/unbounded equivalence theorems proved here.
-/

public section
noncomputable section

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set
open scoped Convolution NNReal ENNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2511_11122
variable {n : ℕ}

/-! ### 1. Shifted-Problem Equivalence and Existence of Optimal Controls -/

section Existence

/-- The shifted problem `\eqref{OCP shift}` and original problem `\eqref{OCP}` have identical
optimal controls (`main.tex:456`). -/
theorem isOptimalCtrl_shiftedObj_iff {lam M fLow fHigh : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh) {x : EuclideanSpace ℝ (Fin n)}
    {α : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsOptimalCtrl lam M (shiftedObj f) x α ↔ IsOptimalCtrl lam M f x α := by
  simp only [isOptimalCtrl_iff]
  refine and_congr_right fun hα ↦ ?_
  rw [← shiftedCostFunctional_def, shiftedCostFunctional_eq_costFunctional_sub hlam hf x hα,
    ← shiftedValueFun_def, shiftedValueFun_eq_valueFun_sub hlam hα.nonneg_bound hf x]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma exists_diagonal_subseq (P : ℕ → (ℕ → ℕ) → Prop)
    (hstep : ∀ (N : ℕ) (φ : ℕ → ℕ), StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ P N (φ ∘ ψ))
    (hsub : ∀ (N : ℕ) (φ ψ : ℕ → ℕ), StrictMono ψ → P N φ → P N (φ ∘ ψ))
    (hshift : ∀ (N : ℕ) (φ : ℕ → ℕ), P N (fun k ↦ φ (k + N)) → P N φ) :
    ∃ diag : ℕ → ℕ, StrictMono diag ∧ ∀ N, P N diag := by
  let next (N : ℕ) (p : {φ : ℕ → ℕ // StrictMono φ}) : {φ : ℕ → ℕ // StrictMono φ} :=
    let h := hstep (N + 1) p.1 p.2
    ⟨p.1 ∘ Classical.choose h, p.2.comp (Classical.choose_spec h).1⟩
  let h0 := hstep 0 id strictMono_id
  let Φ : ℕ → {φ : ℕ → ℕ // StrictMono φ} :=
    Nat.rec ⟨Classical.choose h0, (Classical.choose_spec h0).1⟩ next
  have hPΦ : ∀ N, P N (Φ N).1 := by
    intro N; cases N with
    | zero => simpa [Φ] using (Classical.choose_spec h0).2
    | succ k => exact (Classical.choose_spec (hstep (k + 1) (Φ k).1 (Φ k).2)).2
  let ψ (k : ℕ) : ℕ → ℕ := Classical.choose (hstep (k + 1) (Φ k).1 (Φ k).2)
  have hψ_mono : ∀ k, StrictMono (ψ k) := fun k ↦
    (Classical.choose_spec (hstep (k + 1) (Φ k).1 (Φ k).2)).1
  have hΦ_succ : ∀ k, (Φ (k + 1)).1 = (Φ k).1 ∘ ψ k := fun _ ↦ rfl
  let τ (N : ℕ) : ℕ → (ℕ → ℕ) := Nat.rec id fun d acc ↦ acc ∘ ψ (N + d)
  have hτ_mono : ∀ N d, StrictMono (τ N d) := by
    intro N d; induction d with
    | zero => exact strictMono_id
    | succ d ih => exact ih.comp (hψ_mono (N + d))
  have hΦ_add : ∀ N d, (Φ (N + d)).1 = (Φ N).1 ∘ τ N d := by
    intro N d; induction d with
    | zero => rfl
    | succ d ih => rw [Nat.add_succ, hΦ_succ, ih]; rfl
  let diag (k : ℕ) : ℕ := (Φ k).1 k
  have hdiag_mono : StrictMono diag := strictMono_nat_of_lt_succ fun k ↦ by
    dsimp [diag]; rw [hΦ_succ]
    exact (Φ k).2 (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) ((hψ_mono k).id_le (k + 1)))
  refine ⟨diag, hdiag_mono, fun N ↦ hshift N diag ?_⟩
  let σ (d : ℕ) : ℕ := τ N d (N + d)
  have hσ_mono : StrictMono σ := strictMono_nat_of_lt_succ fun d ↦ by
    dsimp [σ]
    have hlt : N + d < ψ (N + d) (N + (d + 1)) := by
      have hid := (hψ_mono (N + d)).id_le (N + (d + 1))
      dsimp only [id_eq] at hid
      exact lt_of_lt_of_le (Nat.lt_succ_self (N + d)) hid
    exact hτ_mono N d hlt
  have heq : (fun d ↦ diag (d + N)) = (Φ N).1 ∘ σ := by
    ext d; dsimp [diag, σ]; rw [Nat.add_comm d N, hΦ_add N d]; rfl
  rw [heq]; exact hsub N (Φ N).1 σ hσ_mono (hPΦ N)

private lemma measurable_piecewise_nat {E : Type*} [MeasurableSpace E] [Zero E]
    (w : ℕ → ℝ → E) (hw : ∀ k, Measurable (w k)) :
    Measurable (fun t : ℝ ↦ if 0 ≤ t then w ⌊t⌋₊ t else 0) := by
  intro s hs
  have hpre : (fun t : ℝ ↦ if 0 ≤ t then w ⌊t⌋₊ t else 0) ⁻¹' s =
      (Iio (0 : ℝ) ∩ (fun _ : ℝ ↦ (0 : E)) ⁻¹' s) ∪
        ⋃ k : ℕ, (Ico (k : ℝ) ((k : ℝ) + 1) ∩ w k ⁻¹' s) := by
    ext t; simp only [mem_preimage, mem_union, mem_inter_iff, mem_Iio, mem_iUnion, mem_Ico]
    by_cases ht : 0 ≤ t
    · simp only [ht, ↓reduceIte, not_lt.2 ht, false_and, false_or]
      constructor
      · intro h
        exact ⟨⌊t⌋₊, ⟨Nat.floor_le ht, Nat.lt_floor_add_one t⟩, h⟩
      · rintro ⟨k, ⟨hk1, hk2⟩, h⟩
        rwa [Nat.floor_eq_iff ht |>.2 ⟨hk1, hk2⟩]
    · have hlt : t < 0 := not_le.1 ht
      simp only [ht, ↓reduceIte, hlt, true_and]
      exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨k, hk, _⟩ ↦
        False.elim (not_le.2 hlt ((Nat.cast_nonneg k).trans hk.1))⟩
  rw [hpre]
  exact (measurableSet_Iio.inter (measurable_const hs)).union
    (MeasurableSet.iUnion fun k ↦ measurableSet_Ico.inter (hw k hs))

private lemma exists_admissible_weak_subseq {M : ℝ} (hM : 0 ≤ M)
    (αs : ℕ → ℝ → EuclideanSpace ℝ (Fin n)) (hαs : ∀ j, IsAdmissibleCtrl M (αs j)) :
    ∃ (φ : ℕ → ℕ) (αStar : ℝ → EuclideanSpace ℝ (Fin n)),
      StrictMono φ ∧ IsAdmissibleCtrl M αStar ∧
      ∀ (N : ℕ) (i : Fin n) (ψ : ℝ → ℝ), IntegrableOn ψ (Icc 0 (N : ℝ)) →
        Tendsto (fun r ↦ ∫ t in (0 : ℝ)..(N : ℝ), αs (φ r) t i * ψ t) atTop
          (𝓝 (∫ t in (0 : ℝ)..(N : ℝ), αStar t i * ψ t)) := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  let U : Set (Fin n → ℝ) := e '' closedBall (0 : EuclideanSpace ℝ (Fin n)) M
  have hU_comp : IsCompact U := (isCompact_closedBall 0 M).image e.continuous
  have hU_conv : Convex ℝ U := (convex_closedBall 0 M).linear_image e.toLinearMap
  let u (j : ℕ) (t : ℝ) : Fin n → ℝ := e (αs j t)
  let P (k : ℕ) (φ : ℕ → ℕ) : Prop :=
    ∃ u_lim : ℝ → (Fin n → ℝ),
      AEStronglyMeasurable u_lim (volume.restrict (Icc (k : ℝ) ((k : ℝ) + 1))) ∧
      (∀ᵐ t ∂volume.restrict (Icc (k : ℝ) ((k : ℝ) + 1)), u_lim t ∈ U) ∧
      ∀ (i : Fin n) (ψ : ℝ → ℝ), IntegrableOn ψ (Icc (k : ℝ) ((k : ℝ) + 1)) →
        Tendsto (fun r ↦ ∫ t in (k : ℝ)..((k : ℝ) + 1), u (φ r) t i * ψ t) atTop
          (𝓝 (∫ t in (k : ℝ)..((k : ℝ) + 1), u_lim t i * ψ t))
  have hstep : ∀ (k : ℕ) (φ : ℕ → ℕ), StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ P k (φ ∘ ψ) := by
    intro k φ _
    obtain ⟨ψ, u_lim, hψ_mono, hm, hmem, hweak⟩ :=
      Dynamics.exists_subseq_weak_tendsto_mem_convex (by linarith : (k : ℝ) ≤ (k : ℝ) + 1)
        hU_comp hU_conv (u := fun j ↦ u (φ j))
        (fun j ↦ (e.continuous.measurable.comp (hαs (φ j)).measurable).aestronglyMeasurable)
        (fun j ↦ by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          exact ⟨αs (φ j) t, mem_closedBall_zero_iff.2
            ((hαs (φ j)).norm_le ((Nat.cast_nonneg k).trans ht.1)), rfl⟩)
    exact ⟨ψ, hψ_mono, u_lim, hm, hmem, hweak⟩
  have hsub : ∀ (k : ℕ) (φ ψ : ℕ → ℕ), StrictMono ψ → P k φ → P k (φ ∘ ψ) := by
    rintro k φ ψ hψ ⟨u_lim, hm, hmem, hweak⟩
    exact ⟨u_lim, hm, hmem, fun i f hf ↦ (hweak i f hf).comp hψ.tendsto_atTop⟩
  have hshift : ∀ (k : ℕ) (φ : ℕ → ℕ), P k (fun r ↦ φ (r + k)) → P k φ := by
    rintro k φ ⟨u_lim, hm, hmem, hweak⟩
    exact ⟨u_lim, hm, hmem, fun i f hf ↦ (tendsto_add_atTop_iff_nat k).1 (hweak i f hf)⟩
  obtain ⟨φ, hφ_mono, hP⟩ := exists_diagonal_subseq P hstep hsub hshift
  choose u_lim hu_meas hu_mem hu_weak using hP
  let v (k : ℕ) : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun t ↦ e.symm ((hu_meas k).mk (u_lim k) t)
  have hv_meas : ∀ k, Measurable (v k) := fun k ↦
    e.symm.continuous.measurable.comp (hu_meas k).stronglyMeasurable_mk.measurable
  let w (k : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin n) := if ‖v k t‖ ≤ M then v k t else 0
  have hw_meas : ∀ k, Measurable (w k) := fun k ↦
    Measurable.ite (measurableSet_Iic.preimage (hv_meas k).norm) (hv_meas k) measurable_const
  have hw_norm : ∀ k t, ‖w k t‖ ≤ M := fun k t ↦ by
    dsimp [w]; split_ifs with h
    · exact h
    · simpa using hM
  have hw_ae : ∀ k, ∀ᵐ t ∂volume.restrict (Icc (k : ℝ) ((k : ℝ) + 1)),
      w k t = e.symm (u_lim k t) := fun k ↦ by
    filter_upwards [(hu_meas k).ae_eq_mk, hu_mem k] with t ht hmem
    rcases hmem with ⟨y, hy, hy_eq⟩
    have hv_eq : v k t = y := by
      dsimp [v]; rw [← ht, ← hy_eq]; exact e.symm_apply_apply y
    have hy_norm : ‖y‖ ≤ M := mem_closedBall_zero_iff.1 hy
    dsimp only [w]
    rw [hv_eq, ite_eq_left_iff.2 (fun h ↦ False.elim (h hy_norm)), ← hy_eq, e.symm_apply_apply]
  let αStar (t : ℝ) : EuclideanSpace ℝ (Fin n) := if 0 ≤ t then w ⌊t⌋₊ t else 0
  have hαStar_adm : IsAdmissibleCtrl M αStar := isAdmissibleCtrl_iff.2
    ⟨measurable_piecewise_nat w hw_meas, fun s hs ↦ by
      simp only [αStar, hs, ↓reduceIte]; exact hw_norm ⌊s⌋₊ s⟩
  have hαStar_ae : ∀ k, ∀ᵐ t ∂volume.restrict (Icc (k : ℝ) ((k : ℝ) + 1)),
      αStar t = e.symm (u_lim k t) := fun k ↦ by
    have hne : ∀ᵐ t : ℝ, t ≠ (k : ℝ) + 1 := volume.ae_ne ((k : ℝ) + 1)
    have hne_r : ∀ᵐ t ∂volume.restrict (Icc (k : ℝ) ((k : ℝ) + 1)), t ≠ (k : ℝ) + 1 :=
      ae_restrict_of_ae hne
    filter_upwards [hw_ae k, ae_restrict_mem measurableSet_Icc, hne_r] with t hwt ht hne1
    have ht0 : 0 ≤ t := (Nat.cast_nonneg k).trans ht.1
    have hfl : ⌊t⌋₊ = k := (Nat.floor_eq_iff ht0).2 ⟨ht.1, lt_of_le_of_ne ht.2 hne1⟩
    simp only [αStar, ht0, ↓reduceIte, hfl, hwt]
  refine ⟨φ, αStar, hφ_mono, hαStar_adm, fun N i ψ hψ ↦ ?_⟩
  have hcoord_meas : ∀ (g : ℝ → EuclideanSpace ℝ (Fin n)), IsAdmissibleCtrl M g →
      Measurable (fun t ↦ g t i) := fun g hg ↦
    (EuclideanSpace.proj i).continuous.measurable.comp hg.measurable
  have hsplit : ∀ (g : ℝ → EuclideanSpace ℝ (Fin n)), IsAdmissibleCtrl M g →
      ∫ t in (0 : ℝ)..(N : ℝ), g t i * ψ t =
        ∑ k ∈ Finset.range N, ∫ t in (k : ℝ)..((k : ℝ) + 1), g t i * ψ t := by
    intro g hg
    have hint : ∀ k ∈ Finset.range N,
        IntervalIntegrable (fun t ↦ g t i * ψ t) volume (k : ℝ) ((k : ℝ) + 1) := fun k hk ↦ by
      have hsubIcc : Icc (k : ℝ) ((k : ℝ) + 1) ⊆ Icc (0 : ℝ) (N : ℝ) := fun t ht ↦
        ⟨(Nat.cast_nonneg k).trans ht.1,
          ht.2.trans (by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.1 hk))⟩
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
      have hpsi_k := hψ.mono_set hsubIcc
      refine (hpsi_k.norm.const_mul M).mono'
        ((hcoord_meas g hg).aestronglyMeasurable.mul hpsi_k.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      have hci : |g t i| ≤ M :=
        (PiLp.norm_apply_le (g t) i).trans (hg.norm_le ((Nat.cast_nonneg k).trans ht.1))
      exact mul_le_mul_of_nonneg_right hci (abs_nonneg _)
    induction N with
    | zero => simp
    | succ m ih =>
      have hψ_m : IntegrableOn ψ (Icc 0 (m : ℝ)) :=
        hψ.mono_set (Icc_subset_Icc_right (by exact_mod_cast Nat.le_succ m))
      have hint_0m : IntervalIntegrable (fun t ↦ g t i * ψ t) volume (0 : ℝ) (m : ℝ) := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le (Nat.cast_nonneg m)]
        refine (hψ_m.norm.const_mul M).mono'
          ((hcoord_meas g hg).aestronglyMeasurable.mul hψ_m.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right
          ((PiLp.norm_apply_le (g t) i).trans (hg.norm_le ht.1)) (abs_nonneg _)
      rw [Finset.sum_range_succ, Nat.cast_succ,
        ← intervalIntegral.integral_add_adjacent_intervals hint_0m
          (hint m (Finset.mem_range.2 (Nat.lt_succ_self m)))]
      congr 1
      exact ih hψ_m fun k hk ↦
        hint k (Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 hk)))
  simp_rw [hsplit (αs (φ _)) (hαs _), hsplit αStar hαStar_adm]
  refine tendsto_finsetSum _ fun k hk ↦ ?_
  have hsubIcc : Icc (k : ℝ) ((k : ℝ) + 1) ⊆ Icc (0 : ℝ) (N : ℝ) := fun t ht ↦
    ⟨(Nat.cast_nonneg k).trans ht.1,
      ht.2.trans (by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.1 hk))⟩
  have heq_lim : ∫ t in (k : ℝ)..((k : ℝ) + 1), αStar t i * ψ t =
      ∫ t in (k : ℝ)..((k : ℝ) + 1), u_lim k t i * ψ t := by
    rw [intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith),
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
    refine integral_congr_ae ?_
    filter_upwards [hαStar_ae k] with t ht
    rw [ht]; rfl
  rw [heq_lim]
  exact hu_weak k i ψ (hψ.mono_set hsubIcc)

/-- Existence of an optimal `M`-admissible control for every initial state `x`
(`main.tex:2358`, citing `[huang2025control, Theorem 2.5]`). -/
theorem exists_isOptimalCtrl {lam M fLow fHigh : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hlam : 0 < lam) (hM : 0 ≤ M) (hf : IsNiceObj f fLow fHigh) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ α, IsOptimalCtrl lam M f x α := by
  have hmin : ∀ j : ℕ, ∃ α, IsAdmissibleCtrl M α ∧
      costFunctional lam f x α < valueFun lam M f x + 1 / ((j : ℝ) + 1) := fun j ↦ by
    obtain ⟨_, ⟨α, hα, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt
      (valueFun_nonempty (lam := lam) (f := f) hM x)
      (by
        rw [← valueFun_def]
        exact lt_add_of_pos_right (valueFun lam M f x)
          (by positivity : (0 : ℝ) < 1 / ((j : ℝ) + 1)))
    exact ⟨α, hα, hlt⟩
  choose αs hαs_adm hαs_cost using hmin
  obtain ⟨φ, αStar, hφ_mono, hαStar_adm, hweak⟩ := exists_admissible_weak_subseq hM αs hαs_adm
  refine ⟨αStar, (isOptimalCtrl_shiftedObj_iff hlam hf).1 ?_⟩
  rw [isOptimalCtrl_iff]
  refine ⟨hαStar_adm, le_antisymm ?_
    (valueFun_le_costFunctional hlam hf.shiftedObj hαStar_adm)⟩
  rw [← shiftedCostFunctional_def, ← shiftedValueFun_def]
  have htraj_tendsto : ∀ s ≥ 0,
      Tendsto (fun r ↦ ctrlTrajectory x (αs (φ r)) s) atTop (𝓝 (ctrlTrajectory x αStar s)) := by
    intro s hs
    obtain ⟨N, hN⟩ := exists_nat_ge s
    have hcoord : ∀ i : Fin n, Tendsto (fun r ↦ (ctrlTrajectory x (αs (φ r)) s) i) atTop
        (𝓝 ((ctrlTrajectory x αStar s) i)) := fun i ↦ by
      let projI : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
      have h_eq : ∀ g : ℝ → EuclideanSpace ℝ (Fin n), IsAdmissibleCtrl M g →
          (ctrlTrajectory x g s) i =
            x i + ∫ t in (0 : ℝ)..(N : ℝ), g t i * (Ioc 0 s).indicator (fun _ ↦ (1 : ℝ)) t := by
        intro g hg
        rw [ctrlTrajectory_apply, PiLp.add_apply]
        congr 1
        rw [intervalIntegral.integral_of_le (Nat.cast_nonneg N),
          show (fun t ↦ g t i * (Ioc 0 s).indicator (fun _ ↦ (1 : ℝ)) t) =
            (Ioc 0 s).indicator (fun t ↦ g t i) by
              ext t; by_cases ht : t ∈ Ioc 0 s <;> simp [ht],
          setIntegral_indicator measurableSet_Ioc,
          inter_eq_right.2 (Ioc_subset_Ioc_right hN), ← intervalIntegral.integral_of_le hs]
        exact projI.intervalIntegral_comp_comm (hg.intervalIntegrable le_rfl hs) |>.symm
      simp_rw [h_eq (αs (φ _)) (hαs_adm _), h_eq αStar hαStar_adm]
      have hψ_int : IntegrableOn ((Ioc 0 s).indicator (fun _ : ℝ ↦ (1 : ℝ))) (Icc 0 (N : ℝ)) :=
        (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := (1 : ℝ))).indicator
          measurableSet_Ioc
      exact tendsto_const_nhds.add (hweak N i _ hψ_int)
    have h_pi := tendsto_pi_nhds.2 hcoord
    exact (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.tendsto _ |>.comp h_pi
  have htrunc_le : ∀ N : ℕ,
      ∫ t in (0 : ℝ)..(N : ℝ),
        ((1 / 2 : ℝ) * ‖αStar t‖ ^ 2 + shiftedObj f (ctrlTrajectory x αStar t)) *
          Real.exp (-lam * t) ≤ shiftedValueFun lam M f x := by
    intro N
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hcoord_meas : ∀ (g : ℝ → EuclideanSpace ℝ (Fin n)) (i : Fin n), IsAdmissibleCtrl M g →
        Measurable (fun t ↦ g t i) := fun g i hg ↦
      (EuclideanSpace.proj i).continuous.measurable.comp hg.measurable
    -- Cross-term weak convergence on `[0, N]`
    have hcross : Tendsto
        (fun r ↦ ∫ t in (0 : ℝ)..(N : ℝ), ⟪αs (φ r) t, αStar t⟫_ℝ * Real.exp (-lam * t)) atTop
        (𝓝 (∫ t in (0 : ℝ)..(N : ℝ), ‖αStar t‖ ^ 2 * Real.exp (-lam * t))) := by
      have hinner_eq : ∀ g : ℝ → EuclideanSpace ℝ (Fin n), IsAdmissibleCtrl M g →
          ∫ t in (0 : ℝ)..(N : ℝ), ⟪g t, αStar t⟫_ℝ * Real.exp (-lam * t) =
            ∑ i : Fin n, ∫ t in (0 : ℝ)..(N : ℝ),
              g t i * (αStar t i * Real.exp (-lam * t)) := fun g hg ↦ by
        have hfun : (fun t ↦ ⟪g t, αStar t⟫_ℝ * Real.exp (-lam * t)) =
            fun t ↦ ∑ i : Fin n, g t i * (αStar t i * Real.exp (-lam * t)) := by
          ext t; rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [star_trivial]; ring
        rw [hfun, intervalIntegral.integral_finsetSum]
        intro i _
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hN0]
        refine (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := M * M)).mono'
          (((hcoord_meas g i hg).mul ((hcoord_meas αStar i hαStar_adm).mul
            (Continuous.measurable (by fun_prop)))).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        have h1 : |g t i| ≤ M := (PiLp.norm_apply_le (g t) i).trans (hg.norm_le ht.1)
        have h2 : |αStar t i| ≤ M :=
          (PiLp.norm_apply_le (αStar t) i).trans (hαStar_adm.norm_le ht.1)
        have h3 : Real.exp (-lam * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [ht.1])
        have h23 : |αStar t i| * Real.exp (-lam * t) ≤ M :=
          (mul_le_mul_of_nonneg_left h3 (abs_nonneg _)).trans (by simpa using h2)
        exact mul_le_mul h1 h23 (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) hM
      have hnorm_eq : ∫ t in (0 : ℝ)..(N : ℝ), ‖αStar t‖ ^ 2 * Real.exp (-lam * t) =
          ∫ t in (0 : ℝ)..(N : ℝ), ⟪αStar t, αStar t⟫_ℝ * Real.exp (-lam * t) := by
        simp_rw [real_inner_self_eq_norm_sq]
      rw [hnorm_eq, hinner_eq αStar hαStar_adm]
      simp_rw [hinner_eq (αs (φ _)) (hαs_adm _)]
      refine tendsto_finsetSum _ fun i _ ↦ hweak N i (fun t ↦ αStar t i * Real.exp (-lam * t)) ?_
      refine (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := M)).mono'
        (((hcoord_meas αStar i hαStar_adm).mul
          (Continuous.measurable (by fun_prop))).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h2 : |αStar t i| ≤ M :=
        (PiLp.norm_apply_le (αStar t) i).trans (hαStar_adm.norm_le ht.1)
      have h3 : Real.exp (-lam * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [ht.1])
      nlinarith [abs_nonneg (αStar t i), Real.exp_pos (-lam * t)]
    -- Objective term dominated convergence on `[0, N]`
    have hobj : Tendsto
        (fun r ↦ ∫ t in (0 : ℝ)..(N : ℝ),
          shiftedObj f (ctrlTrajectory x (αs (φ r)) t) * Real.exp (-lam * t)) atTop
        (𝓝 (∫ t in (0 : ℝ)..(N : ℝ),
          shiftedObj f (ctrlTrajectory x αStar t) * Real.exp (-lam * t))) := by
      simp_rw [intervalIntegral.integral_of_le hN0]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ fHigh - fLow)
        (fun r ↦ ((hf.shiftedObj.continuous.comp_continuousOn
          ((ctrlTrajectory_continuousOn x (hαs_adm (φ r))).mono
            (Ioc_subset_Ioi_self.trans Ioi_subset_Ici_self))).mul
          (Continuous.continuousOn (by fun_prop))).aestronglyMeasurable measurableSet_Ioc)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (fun r ↦ by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          rw [Real.norm_of_nonneg (mul_nonneg (hf.shiftedObj.le_apply _) (Real.exp_pos _).le)]
          nlinarith [hf.shiftedObj.apply_le (ctrlTrajectory x (αs (φ r)) t),
            hf.shiftedObj.le_apply (ctrlTrajectory x (αs (φ r)) t),
            Real.exp_le_one_iff.2 (by nlinarith [ht.1] : -lam * t ≤ 0), Real.exp_pos (-lam * t)])
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact ((hf.shiftedObj.continuous.tendsto _).comp
            (htraj_tendsto t ht.1.le)).mul tendsto_const_nhds)
    have hcost_ev : ∀ᶠ r in atTop,
        shiftedCostFunctional lam f x (αs (φ r)) < shiftedValueFun lam M f x + ε / 3 := by
      obtain ⟨K, hK⟩ := exists_nat_gt (3 / ε)
      filter_upwards [eventually_ge_atTop K] with r hr
      rw [shiftedCostFunctional_eq_costFunctional_sub hlam hf x (hαs_adm (φ r)),
        shiftedValueFun_eq_valueFun_sub hlam hM hf x]
      have h1 : 1 / (((φ r : ℕ) : ℝ) + 1) < ε / 3 := by
        have hKr : (K : ℝ) ≤ (φ r : ℝ) := by exact_mod_cast hr.trans (hφ_mono.id_le r)
        rw [div_lt_div_iff₀ (by positivity) three_pos]
        have h3 := (div_lt_iff₀ hε).1 hK
        nlinarith
      linarith [hαs_cost (φ r)]
    have hcross_ev : ∀ᶠ r in atTop,
        |(∫ t in (0 : ℝ)..(N : ℝ), ⟪αs (φ r) t, αStar t⟫_ℝ * Real.exp (-lam * t)) -
          (∫ t in (0 : ℝ)..(N : ℝ), ‖αStar t‖ ^ 2 * Real.exp (-lam * t))| < ε / 3 :=
      (eventually_atTop.2 (Metric.tendsto_atTop.1 hcross (ε / 3) (by positivity))).mono
        fun _ h ↦ by simpa [Real.dist_eq] using h
    have hobj_ev : ∀ᶠ r in atTop,
        |(∫ t in (0 : ℝ)..(N : ℝ),
            shiftedObj f (ctrlTrajectory x (αs (φ r)) t) * Real.exp (-lam * t)) -
          (∫ t in (0 : ℝ)..(N : ℝ),
            shiftedObj f (ctrlTrajectory x αStar t) * Real.exp (-lam * t))| < ε / 3 :=
      (eventually_atTop.2 (Metric.tendsto_atTop.1 hobj (ε / 3) (by positivity))).mono fun _ h ↦ by
        simpa [Real.dist_eq] using h
    obtain ⟨r, hr_cost, hr_cross, hr_obj⟩ := (hcost_ev.and (hcross_ev.and hobj_ev)).exists
    have hsq_int : ∀ g : ℝ → EuclideanSpace ℝ (Fin n), IsAdmissibleCtrl M g →
        IntervalIntegrable (fun t ↦ ‖g t‖ ^ 2 * Real.exp (-lam * t)) volume (0 : ℝ) (N : ℝ) :=
      fun g hg ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hN0).2
        ((hg.isUnboundedCtrl hlam).integrableOn_sq_mul_exp.mono_set Ioc_subset_Ioi_self)
    have hobj_int : ∀ g : ℝ → EuclideanSpace ℝ (Fin n), IsAdmissibleCtrl M g →
        IntervalIntegrable (fun t ↦ shiftedObj f (ctrlTrajectory x g t) * Real.exp (-lam * t))
          volume (0 : ℝ) (N : ℝ) := fun g hg ↦ by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hN0]
      exact ((hf.shiftedObj.continuous.comp_continuousOn
        ((ctrlTrajectory_continuousOn x hg).mono
          (fun _ (ht : _ ∈ Icc (0 : ℝ) (N : ℝ)) ↦ ht.1))).mul
        (Continuous.continuousOn (by fun_prop))).integrableOn_Icc
    have hcross_int : IntervalIntegrable
        (fun t ↦ ⟪αs (φ r) t, αStar t⟫_ℝ * Real.exp (-lam * t)) volume (0 : ℝ) (N : ℝ) := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hN0]
      have hmeas : Measurable (fun t ↦ ⟪αs (φ r) t, αStar t⟫_ℝ * Real.exp (-lam * t)) :=
        (continuous_inner.measurable.comp
          ((hαs_adm (φ r)).measurable.prodMk hαStar_adm.measurable)).mul
          (Continuous.measurable (by fun_prop))
      refine (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := M * M)).mono'
        hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hcs := (abs_real_inner_le_norm (αs (φ r) t) (αStar t)).trans
        (mul_le_mul ((hαs_adm (φ r)).norm_le ht.1) (hαStar_adm.norm_le ht.1) (norm_nonneg _) hM)
      have h3 : Real.exp (-lam * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [ht.1])
      nlinarith [abs_nonneg ⟪αs (φ r) t, αStar t⟫_ℝ, Real.exp_pos (-lam * t)]
    have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..(N : ℝ),
        ‖αs (φ r) t - αStar t‖ ^ 2 * Real.exp (-lam * t) :=
      intervalIntegral.integral_nonneg hN0 fun t _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    have hexpand : ∫ t in (0 : ℝ)..(N : ℝ), ‖αs (φ r) t - αStar t‖ ^ 2 * Real.exp (-lam * t) =
        (∫ t in (0 : ℝ)..(N : ℝ), ‖αs (φ r) t‖ ^ 2 * Real.exp (-lam * t)) -
        2 * (∫ t in (0 : ℝ)..(N : ℝ), ⟪αs (φ r) t, αStar t⟫_ℝ * Real.exp (-lam * t)) +
        (∫ t in (0 : ℝ)..(N : ℝ), ‖αStar t‖ ^ 2 * Real.exp (-lam * t)) := by
      have hfun : (fun t ↦ ‖αs (φ r) t - αStar t‖ ^ 2 * Real.exp (-lam * t)) =
          fun t ↦ (‖αs (φ r) t‖ ^ 2 * Real.exp (-lam * t) -
            2 * (⟪αs (φ r) t, αStar t⟫_ℝ * Real.exp (-lam * t))) +
            ‖αStar t‖ ^ 2 * Real.exp (-lam * t) := by
        ext t; rw [norm_sub_sq_real]; ring
      rw [hfun,
        intervalIntegral.integral_add ((hsq_int _ (hαs_adm _)).sub (hcross_int.const_mul 2))
          (hsq_int _ hαStar_adm),
        intervalIntegral.integral_sub (hsq_int _ (hαs_adm _)) (hcross_int.const_mul 2),
        intervalIntegral.integral_const_mul]
    have htrunc_r : ∫ t in (0 : ℝ)..(N : ℝ),
        ((1 / 2 : ℝ) * ‖αs (φ r) t‖ ^ 2 + shiftedObj f (ctrlTrajectory x (αs (φ r)) t)) *
          Real.exp (-lam * t) ≤ shiftedCostFunctional lam f x (αs (φ r)) := by
      rw [shiftedCostFunctional_def,
        costFunctional_split hlam hN0 hf.shiftedObj x (hαs_adm (φ r))]
      have htail : 0 ≤ costFunctional lam (shiftedObj f) (ctrlTrajectory x (αs (φ r)) N)
          (fun s ↦ αs (φ r) (s + N)) := by
        simpa [zero_div] using le_costFunctional hlam hf.shiftedObj _ ((hαs_adm (φ r)).shift hN0)
      nlinarith [Real.exp_pos (-lam * (N : ℝ))]
    have hsplit_sum : ∀ g : ℝ → EuclideanSpace ℝ (Fin n), IsAdmissibleCtrl M g →
        ∫ t in (0 : ℝ)..(N : ℝ),
          ((1 / 2 : ℝ) * ‖g t‖ ^ 2 + shiftedObj f (ctrlTrajectory x g t)) * Real.exp (-lam * t) =
        (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..(N : ℝ), ‖g t‖ ^ 2 * Real.exp (-lam * t)) +
          ∫ t in (0 : ℝ)..(N : ℝ), shiftedObj f (ctrlTrajectory x g t) * Real.exp (-lam * t) :=
      fun g hg ↦ by
        have hfun : (fun t ↦ ((1 / 2 : ℝ) * ‖g t‖ ^ 2 + shiftedObj f (ctrlTrajectory x g t)) *
            Real.exp (-lam * t)) = fun t ↦ (1 / 2 : ℝ) * (‖g t‖ ^ 2 * Real.exp (-lam * t)) +
            shiftedObj f (ctrlTrajectory x g t) * Real.exp (-lam * t) := by
          ext t; ring
        rw [hfun, intervalIntegral.integral_add ((hsq_int g hg).const_mul _) (hobj_int g hg),
          intervalIntegral.integral_const_mul]
    rw [hsplit_sum αStar hαStar_adm]
    rw [hsplit_sum (αs (φ r)) (hαs_adm (φ r))] at htrunc_r
    linarith [(abs_lt.1 hr_cross).1, (abs_lt.1 hr_obj).1]
  have hlim : Tendsto
      (fun N : ℕ ↦ ∫ t in (0 : ℝ)..(N : ℝ),
        ((1 / 2 : ℝ) * ‖αStar t‖ ^ 2 + shiftedObj f (ctrlTrajectory x αStar t)) *
          Real.exp (-lam * t))
      atTop (𝓝 (shiftedCostFunctional lam f x αStar)) := by
    rw [shiftedCostFunctional_def, costFunctional_apply]
    exact intervalIntegral_tendsto_integral_Ioi 0
      (hαStar_adm.costFunctional_integrableOn hlam hf.shiftedObj x) tendsto_natCast_atTop_atTop
  exact le_of_tendsto hlim (.of_forall htrunc_le)

end Existence

/-! ### 2. Hamilton--Jacobi--Bellman Viscosity Sub- and Supersolutions -/

section HJB

/-- Bounded-control Hamiltonian `H_M(x, p) = (1/2) ‖p‖^2 - (1/2) max (‖p‖ - M) 0 ^ 2`
matching `\eqref{hjb rem B}` and `\eqref{ball_sup_formula}`. -/
def boundedCtrlHam (M : ℝ) (xp : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖xp.2‖ ^ 2 - (1 / 2 : ℝ) * max (‖xp.2‖ - M) 0 ^ 2

lemma boundedCtrlHam_def (M : ℝ) :
    boundedCtrlHam (n := n) M = fun xp ↦
      (1 / 2 : ℝ) * ‖xp.2‖ ^ 2 - (1 / 2 : ℝ) * max (‖xp.2‖ - M) 0 ^ 2 := by rfl

@[simp, grind =]
lemma boundedCtrlHam_apply (M : ℝ) (xp : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    boundedCtrlHam M xp = (1 / 2 : ℝ) * ‖xp.2‖ ^ 2 - (1 / 2 : ℝ) * max (‖xp.2‖ - M) 0 ^ 2 := by
  rfl

/-- Unbounded-control Hamiltonian `H_\infty(x, p) = (1/2) ‖p‖^2` matching `\eqref{eq: HJB}`. -/
def unboundedCtrlHam (xp : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖xp.2‖ ^ 2

lemma unboundedCtrlHam_def :
    unboundedCtrlHam (n := n) = fun xp ↦ (1 / 2 : ℝ) * ‖xp.2‖ ^ 2 := by rfl

@[simp, grind =]
lemma unboundedCtrlHam_apply (xp : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    unboundedCtrlHam xp = (1 / 2 : ℝ) * ‖xp.2‖ ^ 2 := by rfl

lemma boundedCtrlHam_eq_unboundedCtrlHam_of_norm_le {M : ℝ}
    {x p : EuclideanSpace ℝ (Fin n)} (hp : ‖p‖ ≤ M) :
    boundedCtrlHam M (x, p) = unboundedCtrlHam (x, p) := by
  simp only [boundedCtrlHam_apply, unboundedCtrlHam_apply, max_eq_right (sub_nonpos.2 hp)]
  ring

private lemma neg_inner_sub_half_sq_le_boundedCtrlHam {M : ℝ} (hM : 0 ≤ M)
    {v p : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ ≤ M) :
    -⟪v, p⟫_ℝ - (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ boundedCtrlHam M (0, p) := by
  rw [boundedCtrlHam_apply, ← sSup_closedBall_neg_inner_sub_half_sq hM p]
  have hbdd : BddAbove ((fun α : EuclideanSpace ℝ (Fin n) ↦
      -⟪α, p⟫_ℝ - (1 / 2 : ℝ) * ‖α‖ ^ 2) '' closedBall 0 M) := by
    refine ⟨(1 / 2 : ℝ) * ‖p‖ ^ 2, ?_⟩
    rintro _ ⟨α, _, rfl⟩
    have hsq : 0 ≤ ‖α + p‖ ^ 2 := sq_nonneg _
    rw [norm_add_sq_real] at hsq
    linarith
  exact le_csSup hbdd ⟨v, mem_closedBall_zero_iff.2 hv, rfl⟩

/-- Viscosity subsolution property of `valueFun lam M f` for the bounded-control HJB equation
`\eqref{hjb rem B}`. -/
theorem valueFun_isDiscountedHJSubsolution {lam M fLow fHigh : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hlam : 0 < lam) (hM : 0 ≤ M)
    (hf : IsNiceObj f fLow fHigh) :
    Dynamics.IsDiscountedHJSubsolution (boundedCtrlHam M) lam f (valueFun lam M f) := by
  rw [Dynamics.isDiscountedHJSubsolution_iff]
  intro x₀ φ hφ hmax
  rw [boundedCtrlHam_apply, ← sSup_closedBall_neg_inner_sub_half_sq hM (gradient φ x₀)]
  have hne : ((fun v : EuclideanSpace ℝ (Fin n) ↦
      -⟪v, gradient φ x₀⟫_ℝ - (1 / 2 : ℝ) * ‖v‖ ^ 2) '' closedBall 0 M).Nonempty :=
    ⟨_, 0, mem_closedBall_self hM, rfl⟩
  suffices hforall : ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) M,
      lam * valueFun lam M f x₀ + (-⟪v, gradient φ x₀⟫_ℝ - (1 / 2 : ℝ) * ‖v‖ ^ 2) ≤ f x₀ by
    have hsup : sSup ((fun v : EuclideanSpace ℝ (Fin n) ↦
        -⟪v, gradient φ x₀⟫_ℝ - (1 / 2 : ℝ) * ‖v‖ ^ 2) '' closedBall 0 M) ≤
        f x₀ - lam * valueFun lam M f x₀ := by
      refine csSup_le hne ?_
      rintro _ ⟨v, hv, rfl⟩
      linarith [hforall v hv]
    linarith
  intro v hv
  have hv_norm : ‖v‖ ≤ M := mem_closedBall_zero_iff.1 hv
  have hpath : Tendsto (fun t : ℝ ↦ x₀ + t • v) (𝓝[>] 0) (𝓝 x₀) := by
    have hcont : Continuous (fun t : ℝ ↦ x₀ + t • v) := by fun_prop
    have h0 : Tendsto (fun t : ℝ ↦ x₀ + t • v) (𝓝 (0 : ℝ)) (𝓝 x₀) := by
      simpa only [zero_smul, add_zero] using hcont.tendsto 0
    exact h0.mono_left nhdsWithin_le_nhds
  have hmax_ev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      valueFun lam M f (x₀ + t • v) - φ (x₀ + t • v) ≤ valueFun lam M f x₀ - φ x₀ :=
    hpath.eventually hmax
  have hquot_le : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ((φ (x₀ + t • v) - φ x₀) / t) * Real.exp (-lam * t) -
        ((1 - Real.exp (-lam * t)) / t) * valueFun lam M f x₀ +
        (1 / t) * (∫ s in (0 : ℝ)..t,
          ((1 / 2 : ℝ) * ‖v‖ ^ 2 + f (x₀ + s • v)) * Real.exp (-lam * s)) ≥ 0 := by
    filter_upwards [hmax_ev, self_mem_nhdsWithin] with t hmt (ht : 0 < t)
    have hmono := bellmanMonotoneFun_monotoneOn hlam hf x₀ (IsAdmissibleCtrl.const hv_norm)
      le_rfl ht.le ht.le
    rw [bellmanMonotoneFun_zero, bellmanMonotoneFun_apply] at hmono
    simp only [ctrlTrajectory_const] at hmono
    have hcomb : 0 ≤ (φ (x₀ + t • v) - φ x₀) * Real.exp (-lam * t) -
        (1 - Real.exp (-lam * t)) * valueFun lam M f x₀ +
        ∫ s in Ioo (0 : ℝ) t,
          ((1 / 2 : ℝ) * ‖v‖ ^ 2 + f (x₀ + s • v)) * Real.exp (-lam * s) := by
      have hexp_pos : 0 < Real.exp (-lam * t) := Real.exp_pos _
      nlinarith
    have hdiv := div_nonneg hcomb ht.le
    rw [intervalIntegral.integral_of_le ht.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    calc (0 : ℝ) ≤ ((φ (x₀ + t • v) - φ x₀) * Real.exp (-lam * t) -
            (1 - Real.exp (-lam * t)) * valueFun lam M f x₀ +
            ∫ s in Ioo (0 : ℝ) t,
              ((1 / 2 : ℝ) * ‖v‖ ^ 2 + f (x₀ + s • v)) * Real.exp (-lam * s)) / t := hdiv
      _ = ((φ (x₀ + t • v) - φ x₀) / t) * Real.exp (-lam * t) -
            ((1 - Real.exp (-lam * t)) / t) * valueFun lam M f x₀ +
            (1 / t) * (∫ s in Ioo (0 : ℝ) t,
              ((1 / 2 : ℝ) * ‖v‖ ^ 2 + f (x₀ + s • v)) * Real.exp (-lam * s)) := by
          field_simp [ht.ne']
  have h1 : Tendsto (fun t : ℝ ↦ ((φ (x₀ + t • v) - φ x₀) / t) * Real.exp (-lam * t)) (𝓝[>] 0)
      (𝓝 ⟪gradient φ x₀, v⟫_ℝ) := by
    have hd : HasDerivAt (fun t : ℝ ↦ φ (x₀ + t • v)) ⟪gradient φ x₀, v⟫_ℝ 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ x₀ + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x₀
      have hfd : HasFDerivAt φ (fderiv ℝ φ x₀) ((fun t : ℝ ↦ x₀ + t • v) 0) := by
        simpa only [zero_smul, add_zero] using hφ.hasFDerivAt
      have hcomp := HasFDerivAt.comp_hasDerivAt (0 : ℝ) hfd hlin
      simpa only [Function.comp_def, ← inner_gradient_left] using hcomp
    have hs : Tendsto (fun t : ℝ ↦ (φ (x₀ + t • v) - φ x₀) / t) (𝓝[>] 0)
        (𝓝 ⟪gradient φ x₀, v⟫_ℝ) := by
      simpa [smul_eq_mul, div_eq_inv_mul] using hd.tendsto_slope_zero_right
    have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-lam * t)) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun t : ℝ ↦ Real.exp (-lam * t)) := by fun_prop
      have h0 : Tendsto (fun t : ℝ ↦ Real.exp (-lam * t)) (𝓝 (0 : ℝ)) (𝓝 1) := by
        simpa only [mul_zero, Real.exp_zero] using hc.tendsto 0
      exact h0.mono_left nhdsWithin_le_nhds
    simpa only [mul_one] using hs.mul hexp0
  have h2 : Tendsto (fun t : ℝ ↦ ((1 - Real.exp (-lam * t)) / t) *
      valueFun lam M f x₀) (𝓝[>] 0) (𝓝 (lam * valueFun lam M f x₀)) := by
    have hexp_d : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-lam * t)) lam 0 := by
      have h0 : HasDerivAt (fun t : ℝ ↦ Real.exp (-lam * t)) (-lam) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-lam)).exp
      simpa only [zero_sub, neg_neg] using h0.const_sub (1 : ℝ)
    have hq : Tendsto (fun t : ℝ ↦ (1 - Real.exp (-lam * t)) / t) (𝓝[>] 0) (𝓝 lam) := by
      simpa [smul_eq_mul, div_eq_inv_mul] using hexp_d.tendsto_slope_zero_right
    exact hq.mul_const _
  have h3 : Tendsto (fun t : ℝ ↦ (1 / t) * ∫ s in (0 : ℝ)..t,
      ((1 / 2 : ℝ) * ‖v‖ ^ 2 + f (x₀ + s • v)) * Real.exp (-lam * s)) (𝓝[>] 0)
      (𝓝 ((1 / 2 : ℝ) * ‖v‖ ^ 2 + f x₀)) := by
    let g : ℝ → ℝ := fun s ↦ ((1 / 2 : ℝ) * ‖v‖ ^ 2 + f (x₀ + s • v)) * Real.exp (-lam * s)
    have hg_cont : Continuous g := by
      have hc : Continuous (fun s : ℝ ↦ x₀ + s • v) := by fun_prop
      exact (continuous_const.add (hf.continuous.comp hc)).mul (by fun_prop)
    have hd : HasDerivAt (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, g s) (g 0) 0 :=
      intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 0)
        (hg_cont.stronglyMeasurableAtFilter volume (𝓝 0)) hg_cont.continuousAt
    have hs := hd.tendsto_slope_zero_right
    simpa [g, smul_eq_mul, one_div] using hs
  have hlim : 0 ≤ ⟪gradient φ x₀, v⟫_ℝ - lam * valueFun lam M f x₀ +
      ((1 / 2 : ℝ) * ‖v‖ ^ 2 + f x₀) :=
    ge_of_tendsto ((h1.sub h2).add h3) hquot_le
  rw [real_inner_comm] at hlim
  linarith

/-- Viscosity supersolution property of `valueFun lam M f` for the bounded-control HJB equation
`\eqref{hjb rem B}`. -/
theorem valueFun_isDiscountedHJSupersolution {lam M fLow fHigh : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hlam : 0 < lam) (hM : 0 ≤ M)
    (hf : IsNiceObj f fLow fHigh) :
    Dynamics.IsDiscountedHJSupersolution (boundedCtrlHam M) lam f (valueFun lam M f) := by
  rw [Dynamics.isDiscountedHJSupersolution_iff]
  intro x₀ ψ hψ hmin
  obtain ⟨α, hopt⟩ := exists_isOptimalCtrl hlam hM hf x₀
  have hα := hopt.admissible
  let y := ctrlTrajectory x₀ α
  have hy0 : y 0 = x₀ := ctrlTrajectory_zero x₀ α
  have hy_cont : Tendsto y (𝓝[>] 0) (𝓝 x₀) := by
    have hc : Tendsto y (𝓝[≥] 0) (𝓝 (y 0)) := (ctrlTrajectory_continuousOn x₀ hα 0 le_rfl).tendsto
    rw [hy0] at hc
    exact hc.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  refine le_of_forall_pos_le_add fun ε₀ hε₀ ↦ ?_
  set ε := ε₀ / 2
  have hε : 0 < ε := half_pos hε₀
  have hψ_diff : ∀ᶠ z in 𝓝 x₀,
      |ψ z - ψ x₀ - ⟪gradient ψ x₀, z - x₀⟫_ℝ| ≤ (ε / (3 * (M + 1))) * ‖z - x₀‖ := by
    have ho := (hasFDerivAt_iff_isLittleO.1 hψ.hasFDerivAt)
    filter_upwards [Asymptotics.isLittleO_iff.1 ho (div_pos hε (by positivity) :
      0 < ε / (3 * (M + 1)))] with z hz
    simpa [Real.norm_eq_abs, inner_gradient_left] using hz
  have hf_cont : ∀ᶠ z in 𝓝 x₀, |f z - f x₀| ≤ ε / 3 := by
    filter_upwards [Metric.tendsto_nhds.1 (hf.continuous.tendsto x₀) (ε / 3) (by positivity)]
      with z hz
    simpa [Real.dist_eq] using hz.le
  have hmin_ev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      valueFun lam M f x₀ - ψ x₀ ≤ valueFun lam M f (y t) - ψ (y t) :=
    hy_cont.eventually hmin
  have hψ_ev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      |ψ (y t) - ψ x₀ - ⟪gradient ψ x₀, y t - x₀⟫_ℝ| ≤ (ε / (3 * (M + 1))) * ‖y t - x₀‖ :=
    hy_cont.eventually hψ_diff
  have hf_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ s ∈ Icc (0 : ℝ) t, |f (y s) - f x₀| ≤ ε / 3 := by
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hf_cont
    filter_upwards [Ioo_mem_nhdsGT (div_pos hδ (by positivity) : 0 < δ / (M + 1))] with t ht s hs
    have hdist : dist (y s) x₀ < δ := by
      rw [dist_eq_norm]
      have hnb := norm_ctrlTrajectory_sub_le x₀ hα le_rfl hs.1
      rw [ctrlTrajectory_zero, sub_zero, abs_of_nonneg hs.1] at hnb
      calc ‖y s - x₀‖ ≤ M * s := hnb
        _ ≤ M * t := mul_le_mul_of_nonneg_left hs.2 hM
        _ ≤ (M + 1) * t := mul_le_mul_of_nonneg_right (by linarith) ht.1.le
        _ < (M + 1) * (δ / (M + 1)) := mul_lt_mul_of_pos_left ht.2 (by positivity)
        _ = δ := mul_div_cancel₀ δ (by positivity)
    exact hball hdist
  have hexp_ev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      |(1 - Real.exp (-lam * t)) / t - lam| * |valueFun lam M f (y t)| ≤ ε / 6 ∧
        lam * |valueFun lam M f (y t) - valueFun lam M f x₀| ≤ ε / 6 ∧
        ∀ s ∈ Icc (0 : ℝ) t,
          (1 - Real.exp (-lam * s)) * ((1 / 2 : ℝ) * M ^ 2 + max |fLow| |fHigh|) ≤ ε / 3 := by
    have hq : Tendsto (fun t : ℝ ↦ (1 - Real.exp (-lam * t)) / t) (𝓝[>] 0) (𝓝 lam) := by
      have hexp_d : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-lam * t)) lam 0 := by
        have h0 : HasDerivAt (fun t : ℝ ↦ Real.exp (-lam * t)) (-lam) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-lam)).exp
        simpa only [zero_sub, neg_neg] using h0.const_sub (1 : ℝ)
      simpa [smul_eq_mul, div_eq_inv_mul] using hexp_d.tendsto_slope_zero_right
    let Bv := max |fLow / lam| |fHigh / lam| + 1
    have hBv : 0 < Bv := by positivity
    have hq_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, |(1 - Real.exp (-lam * t)) / t - lam| ≤ ε / (6 * Bv) :=
      (Metric.tendsto_nhds.1 hq (ε / (6 * Bv)) (by positivity)).mono fun _ h ↦ by
        simpa [Real.dist_eq] using h.le
    have hu_ev : ∀ᶠ t : ℝ in 𝓝[>] 0,
        |valueFun lam M f (y t) - valueFun lam M f x₀| ≤ ε / (6 * lam) :=
      (Metric.tendsto_nhds.1 (((continuous_valueFun hlam hM hf).tendsto x₀).comp hy_cont)
        (ε / (6 * lam)) (by positivity)).mono fun _ h ↦ by
          simpa [Real.dist_eq] using h.le
    let C := (1 / 2 : ℝ) * M ^ 2 + max |fLow| |fHigh| + 1
    have hC : 0 < C := by positivity
    have he0 : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-lam * t)) (𝓝[>] 0) (𝓝 0) := by
      have hcont : Continuous (fun t : ℝ ↦ 1 - Real.exp (-lam * t)) := by fun_prop
      have h0 : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-lam * t)) (𝓝 (0 : ℝ)) (𝓝 0) := by
        simpa only [mul_zero, Real.exp_zero, sub_self] using hcont.tendsto 0
      exact h0.mono_left nhdsWithin_le_nhds
    have he_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, 1 - Real.exp (-lam * t) ≤ ε / (3 * C) :=
      (Metric.tendsto_nhds.1 he0 (ε / (3 * C)) (by positivity)).mono fun t h ↦ by
        rw [Real.dist_eq, sub_zero] at h
        exact (le_abs_self _).trans h.le
    filter_upwards [hq_ev, hu_ev, he_ev, self_mem_nhdsWithin] with t hqt hut het (ht : 0 < t)
    have hvy_le : |valueFun lam M f (y t)| ≤ Bv := by
      have h1 := abs_le_max_abs_abs (le_valueFun hlam hM hf (y t))
        (valueFun_le_high_div hlam hM hf (y t))
      dsimp only [Bv]; linarith
    refine ⟨?_, ?_, fun s hs ↦ ?_⟩
    · calc |(1 - Real.exp (-lam * t)) / t - lam| * |valueFun lam M f (y t)|
          ≤ (ε / (6 * Bv)) * Bv := mul_le_mul hqt hvy_le (abs_nonneg _) (by positivity)
        _ = ε / 6 := by field_simp [hBv.ne']
    · calc lam * |valueFun lam M f (y t) - valueFun lam M f x₀|
          ≤ lam * (ε / (6 * lam)) := mul_le_mul_of_nonneg_left hut hlam.le
        _ = ε / 6 := by field_simp [hlam.ne']
    · have hexp_mono : 1 - Real.exp (-lam * s) ≤ 1 - Real.exp (-lam * t) := by
        have hle : -lam * t ≤ -lam * s := by nlinarith [hs.2]
        linarith [Real.exp_le_exp.2 hle]
      have h1nn : 0 ≤ 1 - Real.exp (-lam * s) :=
        sub_nonneg.2 (Real.exp_le_one_iff.2 (by nlinarith [hs.1]))
      calc (1 - Real.exp (-lam * s)) * ((1 / 2 : ℝ) * M ^ 2 + max |fLow| |fHigh|)
          ≤ (ε / (3 * C)) * C :=
            mul_le_mul (hexp_mono.trans het) (by dsimp only [C]; linarith) (by positivity)
              (by positivity)
        _ = ε / 3 := by field_simp [hC.ne']
  obtain ⟨t, ht_min, ht_ψ, ht_f, ht_exp, ht_pos⟩ :=
    (hmin_ev.and (hψ_ev.and (hf_ev.and (hexp_ev.and self_mem_nhdsWithin)))).exists
  have hconst := (bellmanMonotoneFun_const_iff_isOptimalCtrl hlam hf x₀ hα).2 hopt 0 le_rfl t
    ht_pos.le
  rw [bellmanMonotoneFun_zero, bellmanMonotoneFun_apply, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le ht_pos.le] at hconst
  have hdiff_u : ψ (y t) - ψ x₀ ≤
      (1 - Real.exp (-lam * t)) * valueFun lam M f (y t) -
        ∫ s in (0 : ℝ)..t, ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (y s)) * Real.exp (-lam * s) := by
    dsimp only [y] at ht_min ⊢
    linarith
  have hinner_yt : ⟪gradient ψ x₀, y t - x₀⟫_ℝ =
      ∫ s in (0 : ℝ)..t, ⟪gradient ψ x₀, α s⟫_ℝ := by
    have hsub : y t - x₀ = ∫ s in (0 : ℝ)..t, α s := by simp [y, ctrlTrajectory_apply]
    rw [hsub, ← toDual_apply_apply (𝕜 := ℝ)]
    exact ((toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient ψ x₀)).intervalIntegral_comp_comm
      (hα.intervalIntegrable le_rfl ht_pos.le)).symm
  have hψ_lb : ⟪gradient ψ x₀, y t - x₀⟫_ℝ - (ε / 3) * t ≤ ψ (y t) - ψ x₀ := by
    have hnb := norm_ctrlTrajectory_sub_le x₀ hα le_rfl ht_pos.le
    rw [ctrlTrajectory_zero, sub_zero, abs_of_nonneg ht_pos.le] at hnb
    have h1 : (ε / (3 * (M + 1))) * ‖y t - x₀‖ ≤ (ε / 3) * t := by
      calc (ε / (3 * (M + 1))) * ‖y t - x₀‖
          ≤ (ε / (3 * (M + 1))) * (M * t) :=
            mul_le_mul_of_nonneg_left hnb (by positivity)
        _ ≤ (ε / (3 * (M + 1))) * ((M + 1) * t) :=
            mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
        _ = (ε / 3) * t := by field_simp [show M + 1 ≠ 0 by positivity]
    linarith [(abs_le.1 ht_ψ).1]
  have hI_inner : IntervalIntegrable (fun s ↦ ⟪gradient ψ x₀, α s⟫_ℝ) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht_pos.le]
    exact (toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient ψ x₀)).integrable_comp
      (hα.integrableOn_Ioc le_rfl)
  have hI_run : IntervalIntegrable
      (fun s ↦ ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (y s)) * Real.exp (-lam * s)) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht_pos.le).2
      ((hα.costFunctional_integrableOn hlam hf x₀).mono_set Ioc_subset_Ioi_self)
  have hint_lb : (f x₀ - boundedCtrlHam M (x₀, gradient ψ x₀) - 2 * ε / 3) * t ≤
      ∫ s in (0 : ℝ)..t, (⟪gradient ψ x₀, α s⟫_ℝ +
        ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (y s)) * Real.exp (-lam * s)) := by
    have hc : ∫ _ in (0 : ℝ)..t, (f x₀ - boundedCtrlHam M (x₀, gradient ψ x₀) - 2 * ε / 3) =
        (f x₀ - boundedCtrlHam M (x₀, gradient ψ x₀) - 2 * ε / 3) * t := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
    rw [← hc]
    refine intervalIntegral.integral_mono_on ht_pos.le intervalIntegrable_const
      (hI_inner.add hI_run) fun s hs ↦ ?_
    have hham : -⟪α s, gradient ψ x₀⟫_ℝ - (1 / 2 : ℝ) * ‖α s‖ ^ 2 ≤
        boundedCtrlHam M (x₀, gradient ψ x₀) := by
      simpa only [boundedCtrlHam_apply] using
        neg_inner_sub_half_sq_le_boundedCtrlHam hM (hα.norm_le hs.1) (p := gradient ψ x₀)
    rw [real_inner_comm] at hham
    have hfs : f x₀ - ε / 3 ≤ f (y s) := by linarith [(abs_le.1 (ht_f s hs)).1]
    have hrun_abs : |(1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (y s)| ≤
        (1 / 2 : ℝ) * M ^ 2 + max |fLow| |fHigh| := by
      have h1 : ‖α s‖ ^ 2 ≤ M ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (α s), hM]) (hα.norm_le hs.1)
      have h2 := abs_le_max_abs_abs (hf.le_apply (y s)) (hf.apply_le (y s))
      exact (abs_add_le _ _).trans (add_le_add
        (by rw [abs_of_nonneg (by positivity)]; linarith) h2)
    have h1nn : 0 ≤ 1 - Real.exp (-lam * s) :=
      sub_nonneg.2 (Real.exp_le_one_iff.2 (by nlinarith [hs.1]))
    have hdiff_exp : ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (y s)) -
        ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (y s)) * Real.exp (-lam * s) ≤ ε / 3 := by
      have heq : ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (y s)) -
          ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (y s)) * Real.exp (-lam * s) =
          (1 - Real.exp (-lam * s)) * ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (y s)) := by ring
      rw [heq]
      exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hrun_abs) h1nn).trans
        (ht_exp.2.2 s hs)
    linarith
  rw [intervalIntegral.integral_add hI_inner hI_run, ← hinner_yt] at hint_lb
  have hmul : (f x₀ - boundedCtrlHam M (x₀, gradient ψ x₀) - ε) * t ≤
      (1 - Real.exp (-lam * t)) * valueFun lam M f (y t) := by linarith
  have hdiv : f x₀ - boundedCtrlHam M (x₀, gradient ψ x₀) - ε ≤
      ((1 - Real.exp (-lam * t)) / t) * valueFun lam M f (y t) := by
    have h1 := (div_le_div_iff_of_pos_right ht_pos).2 hmul
    rw [mul_div_cancel_right₀ _ ht_pos.ne'] at h1
    simpa [mul_div_assoc, div_mul_eq_mul_div] using h1
  have hu_err : ((1 - Real.exp (-lam * t)) / t) * valueFun lam M f (y t) -
      lam * valueFun lam M f x₀ ≤ ε / 3 := by
    have hsplit : ((1 - Real.exp (-lam * t)) / t) * valueFun lam M f (y t) -
        lam * valueFun lam M f x₀ =
        ((1 - Real.exp (-lam * t)) / t - lam) * valueFun lam M f (y t) +
          lam * (valueFun lam M f (y t) - valueFun lam M f x₀) := by ring
    rw [hsplit]
    have h1 : ((1 - Real.exp (-lam * t)) / t - lam) * valueFun lam M f (y t) ≤ ε / 6 :=
      (le_abs_self _).trans ((abs_mul _ _).le.trans ht_exp.1)
    have h2 : lam * (valueFun lam M f (y t) - valueFun lam M f x₀) ≤ ε / 6 :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) hlam.le).trans ht_exp.2.1
    linarith
  have hε_eq : ε = ε₀ / 2 := rfl
  linarith

/-- Classical HJB equality at every differentiability point of `valueFun lam M f`. -/
theorem lam_mul_valueFun_add_boundedCtrlHam_eq {lam M fLow fHigh : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hlam : 0 < lam) (hM : 0 ≤ M)
    (hf : IsNiceObj f fLow fHigh) {x : EuclideanSpace ℝ (Fin n)}
    (hdiff : DifferentiableAt ℝ (valueFun lam M f) x) :
    lam * valueFun lam M f x + boundedCtrlHam M (x, gradient (valueFun lam M f) x) = f x := by
  have hsub := valueFun_isDiscountedHJSubsolution hlam hM hf x (valueFun lam M f) hdiff
    (Eventually.of_forall fun _ ↦ by simp)
  have hsup := valueFun_isDiscountedHJSupersolution hlam hM hf x (valueFun lam M f) hdiff
    (Eventually.of_forall fun _ ↦ by simp)
  exact le_antisymm hsub hsup

/-- Gradient norm bound at any differentiability point of `valueFun lam M f` when
`√(2 * (fHigh - fLow)) ≤ M`. -/
theorem norm_gradient_valueFun_le {lam M fLow fHigh : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh) (hM : √(2 * (fHigh - fLow)) ≤ M)
    {x : EuclideanSpace ℝ (Fin n)} :
    ‖gradient (valueFun lam M f) x‖ ≤ √(2 * (fHigh - fLow)) := by
  have hlip := lipschitzWith_valueFun hlam hf hM
  have h1 := norm_fderiv_le_of_lipschitz ℝ hlip (x₀ := x)
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _)] at h1
  simpa only [gradient, LinearIsometryEquiv.norm_map] using h1

/-- Classical unbounded HJB equation `\eqref{eq: HJB}` at every differentiability point of
`valueFun lam M f` when `√(2 * (fHigh - fLow)) ≤ M`. -/
theorem lam_mul_valueFun_add_half_sq_gradient_eq {lam M fLow fHigh : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh)
    (hM : √(2 * (fHigh - fLow)) ≤ M) {x : EuclideanSpace ℝ (Fin n)}
    (hdiff : DifferentiableAt ℝ (valueFun lam M f) x) :
    lam * valueFun lam M f x + (1 / 2 : ℝ) * ‖gradient (valueFun lam M f) x‖ ^ 2 = f x := by
  have hM0 : 0 ≤ M := (Real.sqrt_nonneg _).trans hM
  have hEq := lam_mul_valueFun_add_boundedCtrlHam_eq hlam hM0 hf hdiff
  rw [boundedCtrlHam_eq_unboundedCtrlHam_of_norm_le
    ((norm_gradient_valueFun_le hlam hf hM).trans hM), unboundedCtrlHam_apply] at hEq
  exact hEq

/-- Viscosity subsolution property of `valueFun lam M f` for the unbounded HJB equation
`\eqref{eq: HJB}` when `√(2 * (fHigh - fLow)) ≤ M`. -/
theorem valueFun_isDiscountedHJSubsolution_unbounded {lam M fLow fHigh : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh)
    (hM : √(2 * (fHigh - fLow)) ≤ M) :
    Dynamics.IsDiscountedHJSubsolution unboundedCtrlHam lam f (valueFun lam M f) := by
  have hM0 : 0 ≤ M := (Real.sqrt_nonneg _).trans hM
  rw [Dynamics.isDiscountedHJSubsolution_iff]
  intro x₀ φ hφ hmax
  have hsub := valueFun_isDiscountedHJSubsolution hlam hM0 hf x₀ φ hφ hmax
  set L := √(2 * (fHigh - fLow))
  have hgrad_le : ‖gradient φ x₀‖ ≤ L := by
    by_cases h0 : gradient φ x₀ = 0
    · rw [h0, norm_zero]; exact Real.sqrt_nonneg _
    set p := gradient φ x₀
    have hp_pos : 0 < ‖p‖ := norm_pos_iff.2 h0
    have hpath : Tendsto (fun t : ℝ ↦ x₀ - t • p) (𝓝[>] (0 : ℝ)) (𝓝 x₀) := by
      have hcont : Continuous (fun t : ℝ ↦ x₀ - t • p) :=
        continuous_const.sub (continuous_id.smul continuous_const)
      have hc : Tendsto (fun t : ℝ ↦ x₀ - t • p) (𝓝 (0 : ℝ)) (𝓝 x₀) := by
        simpa using hcont.tendsto 0
      exact hc.mono_left nhdsWithin_le_nhds
    have hq_ge : ∀ᶠ t : ℝ in 𝓝[>] 0, -L * ‖p‖ ≤ (φ (x₀ - t • p) - φ x₀) / t := by
      filter_upwards [hpath.eventually hmax, self_mem_nhdsWithin] with t hmt (ht : 0 < t)
      have hlip := abs_valueFun_sub_le hlam hf hM (x₀ - t • p) x₀
      rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht.le] at hlip
      have hu_ge : -L * (t * ‖p‖) ≤ valueFun lam M f (x₀ - t • p) - valueFun lam M f x₀ := by
        linarith [(abs_le.1 hlip).1]
      have hφ_ge : -L * (t * ‖p‖) ≤ φ (x₀ - t • p) - φ x₀ := by linarith
      rw [le_div_iff₀ ht]; linarith
    have hd : HasDerivAt (fun t : ℝ ↦ φ (x₀ - t • p)) (-‖p‖ ^ 2) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ x₀ + t • (-p)) (-p) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (-p)).const_add x₀
      have hlin' : HasDerivAt (fun t : ℝ ↦ x₀ - t • p) (-p) 0 := by
        simpa only [smul_neg, sub_eq_add_neg] using hlin
      have hfd : HasFDerivAt φ (fderiv ℝ φ x₀) ((fun t : ℝ ↦ x₀ - t • p) 0) := by
        simpa only [zero_smul, sub_zero] using hφ.hasFDerivAt
      have hcomp := HasFDerivAt.comp_hasDerivAt (0 : ℝ) hfd hlin'
      simpa only [Function.comp_def, map_neg, ← inner_gradient_left,
        real_inner_self_eq_norm_sq, p] using hcomp
    have hlim : Tendsto (fun t : ℝ ↦ (φ (x₀ - t • p) - φ x₀) / t) (𝓝[>] 0) (𝓝 (-‖p‖ ^ 2)) := by
      simpa [smul_eq_mul, div_eq_inv_mul] using hd.tendsto_slope_zero_right
    have hle := ge_of_tendsto hlim hq_ge
    nlinarith
  rw [boundedCtrlHam_eq_unboundedCtrlHam_of_norm_le (hgrad_le.trans hM)] at hsub
  exact hsub

/-- Viscosity supersolution property of `valueFun lam M f` for the unbounded HJB equation
`\eqref{eq: HJB}` when `√(2 * (fHigh - fLow)) ≤ M`. -/
theorem valueFun_isDiscountedHJSupersolution_unbounded {lam M fLow fHigh : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh)
    (hM : √(2 * (fHigh - fLow)) ≤ M) :
    Dynamics.IsDiscountedHJSupersolution unboundedCtrlHam lam f (valueFun lam M f) := by
  have hM0 : 0 ≤ M := (Real.sqrt_nonneg _).trans hM
  rw [Dynamics.isDiscountedHJSupersolution_iff]
  intro x₀ ψ hψ hmin
  have hsup := valueFun_isDiscountedHJSupersolution hlam hM0 hf x₀ ψ hψ hmin
  simp only [boundedCtrlHam_apply, unboundedCtrlHam_apply] at hsup ⊢
  nlinarith [sq_nonneg (max (‖gradient ψ x₀‖ - M) 0)]

end HJB

/-! ### 3. Bounded vs. Unbounded Control Equivalence -/

section BoundedUnboundedEquiv

private lemma sqrt_two_sub_le_sqrt_six_max {fLow fHigh : ℝ} (hle : fLow ≤ fHigh) :
    √(2 * (fHigh - fLow)) ≤ √(6 * max |fLow| |fHigh|) := by
  apply Real.sqrt_le_sqrt
  have h1 : fHigh ≤ max |fLow| |fHigh| := (le_abs_self fHigh).trans (le_max_right _ _)
  have h2 : -fLow ≤ max |fLow| |fHigh| := (neg_le_abs fLow).trans (le_max_left _ _)
  linarith

/-- Equivalence of bounded-control and unbounded-control value functions (`\label{rem: bounded
controls}`, `main.tex:333-380`) whenever `√(2 * (fHigh - fLow)) ≤ M`. -/
theorem valueFun_eq_unboundedValueFun {lam M fLow fHigh : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh)
    (hM : √(2 * (fHigh - fLow)) ≤ M) (x : EuclideanSpace ℝ (Fin n)) :
    valueFun lam M f x = unboundedValueFun lam f x := by
  have hM0 : 0 ≤ M := (Real.sqrt_nonneg _).trans hM
  refine le_antisymm ?_ (unboundedValueFun_le_valueFun hlam hM0 hf x)
  have hmain : ∀ α, IsUnboundedCtrl lam α →
      valueFun lam M f x ≤ costFunctional lam f x α := by
    intro α hα
    let u := shiftedValueFun lam M f
    let g := shiftedObj f
    let K : ℝ≥0 := Real.toNNReal √(2 * (fHigh - fLow))
    have hu_lip : LipschitzWith K u := by
      have hEq : u = fun z ↦ valueFun lam M f z - globalMinVal f / lam :=
        funext fun z ↦ shiftedValueFun_eq_valueFun_sub hlam hM0 hf z
      rw [hEq]
      exact LipschitzWith.of_dist_le_mul fun a b ↦ by
        rw [Real.dist_eq, sub_sub_sub_cancel_right, ← Real.dist_eq]
        exact (lipschitzWith_valueFun hlam hf hM).dist_le_mul a b
    have hae_diff : ∀ᵐ z : EuclideanSpace ℝ (Fin n) ∂volume, DifferentiableAt ℝ u z :=
      hu_lip.ae_differentiableAt
    have hae_hjb : ∀ᵐ z : EuclideanSpace ℝ (Fin n) ∂volume,
        lam * u z + (1 / 2 : ℝ) * ‖gradient u z‖ ^ 2 = g z := by
      filter_upwards [hae_diff] with z hz
      have hEq_u : u = fun w ↦ valueFun lam M f w - globalMinVal f / lam :=
        funext fun w ↦ shiftedValueFun_eq_valueFun_sub hlam hM0 hf w
      have hdz : DifferentiableAt ℝ (valueFun lam M f) z := by
        have h1 : valueFun lam M f = fun w ↦ u w + globalMinVal f / lam := by
          ext w; simp [hEq_u]
        rw [h1]; exact hz.add_const _
      have hgz : gradient u z = gradient (valueFun lam M f) z := by
        rw [hEq_u]
        have hfd : HasFDerivAt (fun w ↦ valueFun lam M f w - globalMinVal f / lam)
            (fderiv ℝ (valueFun lam M f) z) z :=
          hdz.hasFDerivAt.sub_const _
        simp [gradient, hfd.fderiv]
      rw [hgz, show u z = valueFun lam M f z - globalMinVal f / lam from
        shiftedValueFun_eq_valueFun_sub hlam hM0 hf z,
        show g z = f z - globalMinVal f from shiftedObj_apply f z]
      have hcl := lam_mul_valueFun_add_half_sq_gradient_eq hlam hf hM hdz
      have hlm : lam * (globalMinVal f / lam) = globalMinVal f := mul_div_cancel₀ _ hlam.ne'
      linarith
    have hnorm_grad : ∀ᵐ z : EuclideanSpace ℝ (Fin n) ∂volume, ‖gradient u z‖ ≤ (K : ℝ) :=
      hae_diff.mono fun z _ ↦ by
        simpa only [gradient, LinearIsometryEquiv.norm_map] using
          norm_fderiv_le_of_lipschitz ℝ hu_lip (x₀ := z)
    have hgrad_meas : AEStronglyMeasurable (gradient u) volume := by
      let b := EuclideanSpace.basisFun (Fin n) ℝ
      have hae_sum : gradient u =ᵐ[volume] fun z ↦ ∑ i : Fin n, lineDeriv ℝ u z (b i) • b i :=
        hae_diff.mono fun z hz ↦ ext_inner_right ℝ fun w ↦ by
          rw [inner_gradient_left, sum_inner]; conv_lhs => rw [← b.sum_repr' w, map_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [map_smul, real_inner_smul_left, hz.lineDeriv_eq_fderiv, smul_eq_mul, mul_comm]
      exact (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
        (measurable_lineDeriv hu_lip.continuous).aestronglyMeasurable.smul
          aestronglyMeasurable_const).congr hae_sum.symm
    have hfin : ∀ T ≥ 0, u x ≤
        (∫ s in (0 : ℝ)..T, ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + g (ctrlTrajectory x α s)) *
          Real.exp (-lam * s)) + Real.exp (-lam * T) * u (ctrlTrajectory x α T) := by
      intro T hT
      let y := ctrlTrajectory x α
      have hy_ac : AbsolutelyContinuousOnInterval y 0 T :=
        hα.ctrlTrajectory_absolutelyContinuousOnInterval x le_rfl hT
      have hK_comp : IsCompact (y '' Icc 0 T) :=
        isCompact_Icc.image_of_continuousOn
          ((hα.ctrlTrajectory_continuousOn x).mono fun _ hs ↦ hs.1)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨R_y, hRy⟩ := hK_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
      set R_b : ℝ := max R_y 0 + 1
      have hball_comp : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin n)) R_b) :=
        isCompact_closedBall 0 R_b
      have hg_uc :=
        hball_comp.uniformContinuousOn_of_continuous hf.shiftedObj.continuous.continuousOn
      obtain ⟨δ₁, hδ₁, hgd⟩ := Metric.uniformContinuousOn_iff.1 hg_uc
        (ε * lam / 4) (by positivity)
      set r : ℝ := min (min (δ₁ / 2) (1 / 2)) (ε / (4 * ((K : ℝ) + 1) * (2 + T)))
      have hr : 0 < r := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
      let ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ContDiffBump.shrinking hr 0
      have hrOut : ρ.rOut = r := by simp [ρ]
      let v : EuclideanSpace ℝ (Fin n) → ℝ := ρ.normed volume ⋆[lsmul ℝ ℝ, volume] u
      have hv_cd : ContDiff ℝ 1 v :=
        ρ.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
          ρ.contDiff_normed hu_lip.continuous.locallyIntegrable
      have hv_close : ∀ z, |v z - u z| ≤ (K : ℝ) * r := fun z ↦ by
        rw [← Real.dist_eq]
        exact ρ.dist_normed_convolution_le (μ := volume) hu_lip.continuous.aestronglyMeasurable
          fun w hw ↦ by
            rw [mem_ball, hrOut] at hw
            exact (hu_lip.dist_le_mul w z).trans (mul_le_mul_of_nonneg_left hw.le K.coe_nonneg)
      have hv_pde : ∀ z, lam * v z + (1 / 2 : ℝ) * ‖gradient v z‖ ^ 2 ≤
          (ρ.normed volume ⋆[lsmul ℝ ℝ, volume] g) z := fun z ↦ by
        let ν : Measure (EuclideanSpace ℝ (Fin n)) :=
          volume.withDensity (fun w ↦ ENNReal.ofReal (ρ.normed volume w))
        have hν_prob : IsProbabilityMeasure ν := ⟨by
          rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
            ← ofReal_integral_eq_lintegral_ofReal ρ.integrable_normed
              (Eventually.of_forall ρ.nonneg_normed), ρ.integral_normed, ENNReal.ofReal_one]⟩
        have hmp := Measure.measurePreserving_sub_left
          (volume : Measure (EuclideanSpace ℝ (Fin n))) z
        have hν_ac : ν ≪ volume := withDensity_absolutelyContinuous _ _
        have hsn := hmp.quasiMeasurePreserving.ae hnorm_grad
        have hgm := hgrad_meas.comp_measurePreserving hmp
        have hsn_ν := hsn.filter_mono (Measure.ae_le_iff_absolutelyContinuous.mpr hν_ac)
        have hdm : Measurable (fun w : EuclideanSpace ℝ (Fin n) ↦
            ENNReal.ofReal (ρ.normed volume w)) :=
          ENNReal.measurable_ofReal.comp ρ.continuous_normed.measurable
        have hν_int : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
            (φ : EuclideanSpace ℝ (Fin n) → F),
            ∫ w, φ w ∂ν = ∫ w, ρ.normed volume w • φ w ∂volume := fun φ ↦ by
          dsimp only [ν]
          rw [integral_withDensity_eq_integral_toReal_smul hdm
            (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
          exact integral_congr_ae (Eventually.of_forall fun w ↦ by
            dsimp only; rw [ENNReal.toReal_ofReal (ρ.nonneg_normed w)])
        have hint : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
            (φ : EuclideanSpace ℝ (Fin n) → F) (B : ℝ),
            AEStronglyMeasurable φ volume → (∀ᵐ w ∂volume, ‖φ w‖ ≤ B) →
            Integrable (fun w ↦ ρ.normed volume w • φ w) volume := fun φ B hφm hB ↦
          (ρ.integrable_normed.mul_const B).mono'
            (ρ.continuous_normed.aestronglyMeasurable.smul hφm)
            (hB.mono fun w hw ↦ by
              rw [norm_smul, Real.norm_of_nonneg (ρ.nonneg_normed w)]
              exact mul_le_mul_of_nonneg_left hw (ρ.nonneg_normed w))
        have hgv : gradient v z = ∫ w, gradient u (z - w) ∂ν := by
          rw [hν_int (fun w ↦ gradient u (z - w))]
          refine ext_inner_right ℝ fun q ↦ ?_
          rw [inner_gradient_left, hu_lip.fderiv_normed_convolution_apply ρ z q, convolution_def,
            real_inner_comm, ← toDual_apply_apply (𝕜 := ℝ),
            ← (toDual ℝ (EuclideanSpace ℝ (Fin n)) q).integral_comp_comm
              (hint (fun w ↦ gradient u (z - w)) (K : ℝ) hgm hsn)]
          exact integral_congr_ae ((hmp.quasiMeasurePreserving.ae hae_diff).mono fun w hw ↦ by
            simp only [lsmul_apply, smul_eq_mul, toDual_apply_apply, inner_smul_right,
              hw.lineDeriv_eq_fderiv]
            rw [real_inner_comm, inner_gradient_left])
        have hconv : ConvexOn ℝ Set.univ
            (fun p : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2) := by
          refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
          have htri : ‖a • p + b • q‖ ≤ a * ‖p‖ + b * ‖q‖ :=
            (norm_add_le _ _).trans (by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
          have hsq : (a * ‖p‖ + b * ‖q‖) ^ 2 ≤ a * ‖p‖ ^ 2 + b * ‖q‖ ^ 2 := by
            have h1 : 0 ≤ a * b * (‖p‖ - ‖q‖) ^ 2 := by positivity
            have h2 : a * ‖p‖ ^ 2 + b * ‖q‖ ^ 2 - (a * ‖p‖ + b * ‖q‖) ^ 2 =
                a * b * (‖p‖ - ‖q‖) ^ 2 := by
              have h3 : a = 1 - b := by linarith
              rw [h3]; ring
            linarith
          have hpow : ‖a • p + b • q‖ ^ 2 ≤ (a * ‖p‖ + b * ‖q‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
          simp only [smul_eq_mul]; linarith
        have hHs : Continuous (fun p : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2) := by
          fun_prop
        have hjen := hconv.map_integral_le hHs.continuousOn isClosed_univ
          (Eventually.of_forall fun _ ↦ mem_univ _)
          ((integrable_const (K : ℝ)).mono' (hgm.mono_ac hν_ac) hsn_ν)
          ((integrable_const ((1 / 2 : ℝ) * (K : ℝ) ^ 2)).mono'
            (hHs.comp_aestronglyMeasurable (hgm.mono_ac hν_ac))
            (hsn_ν.mono fun w hw ↦ by
              dsimp only [Function.comp_apply]
              rw [Real.norm_of_nonneg (by positivity)]
              exact mul_le_mul_of_nonneg_left
                (sq_le_sq' (by linarith [norm_nonneg (gradient u (z - w)), K.coe_nonneg]) hw)
                (by positivity)))
        dsimp only [Function.comp_def] at hjen
        rw [← hgv, hν_int] at hjen
        simp only [smul_eq_mul] at hjen
        have hu_int : Integrable (fun w ↦ ρ.normed volume w * (lam * u (z - w))) volume := by
          let Bu := (fHigh - fLow) / lam
          refine (ρ.integrable_normed.mul_const (lam * Bu)).mono'
            (ρ.continuous_normed.aestronglyMeasurable.mul
              (continuous_const.mul (hu_lip.continuous.comp
                (continuous_const.sub continuous_id))).aestronglyMeasurable)
            (Eventually.of_forall fun w ↦ ?_)
          have hu0 : 0 ≤ u (z - w) := shiftedValueFun_nonneg hlam hM0 hf (z - w)
          have hu1 : u (z - w) ≤ Bu :=
            (shiftedValueFun_le_div hlam hM0 hf (z - w)).trans
              (div_le_div_of_nonneg_right (sub_le_sub_right (hf.apply_le _) fLow) hlam.le)
          rw [Real.norm_of_nonneg (mul_nonneg (ρ.nonneg_normed w) (mul_nonneg hlam.le hu0))]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hu1 hlam.le) (ρ.nonneg_normed w)
        have hH_int : Integrable
            (fun w ↦ ρ.normed volume w * ((1 / 2 : ℝ) * ‖gradient u (z - w)‖ ^ 2)) volume := by
          simpa only [smul_eq_mul] using hint (fun w ↦ (1 / 2 : ℝ) * ‖gradient u (z - w)‖ ^ 2)
            ((1 / 2 : ℝ) * (K : ℝ) ^ 2) (hHs.comp_aestronglyMeasurable hgm)
            (hsn.mono fun w hw ↦ by
              rw [Real.norm_of_nonneg (by positivity)]
              exact mul_le_mul_of_nonneg_left
                (sq_le_sq' (by linarith [norm_nonneg (gradient u (z - w)), K.coe_nonneg]) hw)
                (by positivity))
        have hg_int : Integrable (fun w ↦ ρ.normed volume w * g (z - w)) volume := by
          simpa only [smul_eq_mul] using hint (fun w ↦ g (z - w)) (fHigh - fLow)
            (hf.shiftedObj.continuous.comp
              (continuous_const.sub continuous_id)).aestronglyMeasurable
            (Eventually.of_forall fun w ↦ by
              rw [Real.norm_of_nonneg (hf.shiftedObj.le_apply _)]
              exact hf.shiftedObj.apply_le _)
        have hsum_eq : (∫ w, ρ.normed volume w * (lam * u (z - w)) ∂volume) +
            (∫ w, ρ.normed volume w * ((1 / 2 : ℝ) * ‖gradient u (z - w)‖ ^ 2) ∂volume) =
            ∫ w, ρ.normed volume w * g (z - w) ∂volume := by
          rw [← integral_add hu_int hH_int]
          refine integral_congr_ae ((hmp.quasiMeasurePreserving.ae hae_hjb).mono fun w hw ↦ ?_)
          dsimp only
          rw [← mul_add, hw]
        have hv_eq : lam * v z = ∫ w, ρ.normed volume w * (lam * u (z - w)) ∂volume := by
          simp only [v, convolution_def, lsmul_apply, smul_eq_mul, ← integral_const_mul]
          exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
        simp only [convolution_def, lsmul_apply, smul_eq_mul]
        linarith
      -- Differentiate `s ↦ v (y s) * exp (-lam * s)` on `[0, T]`
      have hvy_ac : AbsolutelyContinuousOnInterval (fun s ↦ v (y s)) 0 T :=
        hy_ac.comp_of_contDiffAt fun _ _ ↦ hv_cd.contDiffAt
      have hexp_ac : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ Real.exp (-lam * s)) 0 T :=
        (LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval (a := (0 : ℝ)) (b := T))
          |>.comp_of_contDiffAt fun _ _ ↦
            ((contDiff_const (c := -lam)).mul contDiff_id).exp.contDiffAt
      have hprod_ac : AbsolutelyContinuousOnInterval
          (fun s ↦ v (y s) * Real.exp (-lam * s)) 0 T :=
        hvy_ac.mul hexp_ac
      have hftc := hprod_ac.integral_deriv_eq_sub
      have hae_deriv : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) T),
          deriv (fun t ↦ v (y t) * Real.exp (-lam * t)) s =
            (⟪gradient v (y s), α s⟫_ℝ - lam * v (y s)) * Real.exp (-lam * s) := by
        have hy_d := hα.ctrlTrajectory_ae_hasDerivAt x
        rw [ae_restrict_iff' measurableSet_Ici] at hy_d
        rw [ae_restrict_iff' measurableSet_Icc]
        filter_upwards [hy_d] with s hs hmem
        have h1 : HasDerivAt (fun t ↦ v (y t)) ⟪gradient v (y s), α s⟫_ℝ s := by
          have hfd := (hv_cd.differentiable one_ne_zero (y s)).hasFDerivAt
          have hc := HasFDerivAt.comp_hasDerivAt s hfd (hs hmem.1)
          simpa [Function.comp_def, inner_gradient_left] using hc
        have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-lam * t))
            (-lam * Real.exp (-lam * s)) s := by
          simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-lam)).exp
        have h3 : HasDerivAt (fun t ↦ v (y t) * Real.exp (-lam * t))
            (⟪gradient v (y s), α s⟫_ℝ * Real.exp (-lam * s) +
              v (y s) * (-lam * Real.exp (-lam * s))) s := h1.mul h2
        rw [h3.deriv]; ring
      have hg_conv_close : ∀ s ∈ Icc (0 : ℝ) T,
          (ρ.normed volume ⋆[lsmul ℝ ℝ, volume] g) (y s) ≤ g (y s) + ε * lam / 4 := fun s hs ↦ by
        have hdist : dist ((ρ.normed volume ⋆[lsmul ℝ ℝ, volume] g) (y s)) (g (y s)) ≤
            ε * lam / 4 := by
          refine ρ.dist_normed_convolution_le (μ := volume)
            hf.shiftedObj.continuous.aestronglyMeasurable fun w hw ↦ ?_
          rw [mem_ball, hrOut] at hw
          have hys_norm : ‖y s‖ ≤ R_y := by
            simpa [mem_closedBall, dist_zero_right] using hRy ⟨s, hs, rfl⟩
          have hys_mem : y s ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R_b := by
            rw [mem_closedBall, dist_zero_right]; linarith [le_max_left R_y 0]
          have hw_mem : w ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R_b := by
            rw [mem_closedBall, dist_zero_right]
            have htri := norm_le_norm_add_norm_sub' w (y s)
            rw [← dist_eq_norm] at htri
            have hr1 : r ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
            linarith [le_max_left R_y 0]
          have hlt : dist w (y s) < δ₁ :=
            hw.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (by linarith)))
          exact (hgd w hw_mem (y s) hys_mem hlt).le
        rw [Real.dist_eq] at hdist
        linarith [(abs_le.1 hdist).2]
      have hI_rhs : IntervalIntegrable
          (fun s ↦ -(((1 / 2 : ℝ) * ‖α s‖ ^ 2 + g (y s) + ε * lam / 4) * Real.exp (-lam * s)))
          volume 0 T := by
        have h1 : IntervalIntegrable
            (fun s ↦ ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + g (y s)) * Real.exp (-lam * s)) volume 0 T :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2
            ((hα.costFunctional_integrableOn hlam hf.shiftedObj x).mono_set Ioc_subset_Ioi_self)
        have h2 : IntervalIntegrable (fun s ↦ (ε * lam / 4) * Real.exp (-lam * s)) volume 0 T :=
          Continuous.intervalIntegrable (by fun_prop) 0 T
        have heq : (fun s ↦ -(((1 / 2 : ℝ) * ‖α s‖ ^ 2 + g (y s) + ε * lam / 4) *
            Real.exp (-lam * s))) = fun s ↦
            -(((1 / 2 : ℝ) * ‖α s‖ ^ 2 + g (y s)) * Real.exp (-lam * s) +
              (ε * lam / 4) * Real.exp (-lam * s)) := by ext s; ring
        rw [heq]; exact (h1.add h2).neg
      have hmono := intervalIntegral.integral_mono_ae_restrict hT hI_rhs
        hprod_ac.intervalIntegrable_deriv (by
          filter_upwards [hae_deriv, ae_restrict_mem measurableSet_Icc] with s hds hsIcc
          rw [hds]
          have hcs : -((1 / 2 : ℝ) * ‖α s‖ ^ 2 + (1 / 2 : ℝ) * ‖gradient v (y s)‖ ^ 2) ≤
              ⟪gradient v (y s), α s⟫_ℝ := by
            have hsq : 0 ≤ ‖gradient v (y s) + α s‖ ^ 2 := sq_nonneg _
            rw [norm_add_sq_real] at hsq; linarith
          have hpde := hv_pde (y s)
          have hgc := hg_conv_close s hsIcc
          have hexp_nn : 0 ≤ Real.exp (-lam * s) := (Real.exp_pos _).le
          nlinarith)
      rw [hftc, show y 0 = x from ctrlTrajectory_zero x α, mul_zero, Real.exp_zero,
        mul_one] at hmono
      have hrhs_eq : ∫ s in (0 : ℝ)..T,
            -(((1 / 2 : ℝ) * ‖α s‖ ^ 2 + g (y s) + ε * lam / 4) * Real.exp (-lam * s)) =
          -(∫ s in (0 : ℝ)..T, ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + g (y s)) * Real.exp (-lam * s)) -
            (ε / 4) * (1 - Real.exp (-lam * T)) := by
        have h1 : IntervalIntegrable
            (fun s ↦ ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + g (y s)) * Real.exp (-lam * s)) volume 0 T :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2
            ((hα.costFunctional_integrableOn hlam hf.shiftedObj x).mono_set Ioc_subset_Ioi_self)
        have h2 : IntervalIntegrable (fun s ↦ (ε * lam / 4) * Real.exp (-lam * s)) volume 0 T :=
          Continuous.intervalIntegrable (by fun_prop) 0 T
        have hfun : (fun s ↦ -(((1 / 2 : ℝ) * ‖α s‖ ^ 2 + g (y s) + ε * lam / 4) *
            Real.exp (-lam * s))) = fun s ↦
            -(((1 / 2 : ℝ) * ‖α s‖ ^ 2 + g (y s)) * Real.exp (-lam * s) +
              (ε * lam / 4) * Real.exp (-lam * s)) := by ext s; ring
        rw [hfun, intervalIntegral.integral_neg, intervalIntegral.integral_add h1 h2,
          intervalIntegral.integral_const_mul]
        have hexp_int :
            ∫ s in (0 : ℝ)..T, Real.exp (-lam * s) = (1 - Real.exp (-lam * T)) / lam := by
          have hd : ∀ s ∈ uIcc (0 : ℝ) T, HasDerivAt
              (fun t ↦ Real.exp (-lam * t) / (-lam)) (Real.exp (-lam * s)) s := fun s _ ↦ by
            have h := ((hasDerivAt_id s).const_mul (-lam)).exp.div_const (-lam)
            simpa only [id_eq, mul_one, mul_div_cancel_right₀ _ (neg_ne_zero.2 hlam.ne')] using h
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            (Continuous.intervalIntegrable (by fun_prop) 0 T), mul_zero, Real.exp_zero]
          field_simp [hlam.ne']; ring
        rw [hexp_int]; field_simp [hlam.ne']; ring
      rw [hrhs_eq] at hmono
      have hKr_le : (K : ℝ) * r ≤ ε / 4 := by
        have h1 : r ≤ ε / (4 * ((K : ℝ) + 1) * (2 + T)) := min_le_right _ _
        calc (K : ℝ) * r ≤ ((K : ℝ) + 1) * r := mul_le_mul_of_nonneg_right (by linarith) hr.le
          _ ≤ ((K : ℝ) + 1) * (ε / (4 * ((K : ℝ) + 1) * (2 + T))) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = ε / (4 * (2 + T)) := by field_simp [show (K : ℝ) + 1 ≠ 0 by positivity]
          _ ≤ ε / 4 := div_le_div_of_nonneg_left hε.le four_pos (by linarith)
      have hcl_x := (abs_le.1 (hv_close x)).1
      have hcl_T := (abs_le.1 (hv_close (y T))).2
      have hexpT_le : Real.exp (-lam * T) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      have hexpT_nn : 0 ≤ Real.exp (-lam * T) := (Real.exp_pos _).le
      nlinarith
    -- Pass `T → ∞` using boundedness of `u`
    have hlim_int : Tendsto (fun T : ℝ ↦ ∫ s in (0 : ℝ)..T,
        ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + g (ctrlTrajectory x α s)) * Real.exp (-lam * s))
        atTop (𝓝 (shiftedCostFunctional lam f x α)) := by
      rw [shiftedCostFunctional_def, costFunctional_apply]
      exact intervalIntegral_tendsto_integral_Ioi 0
        (hα.costFunctional_integrableOn hlam hf.shiftedObj x) tendsto_id
    have hlim_tail : Tendsto (fun T : ℝ ↦ Real.exp (-lam * T) * u (ctrlTrajectory x α T))
        atTop (𝓝 0) := by
      let B := (fHigh - fLow) / lam
      have hB : ∀ T : ℝ, ‖Real.exp (-lam * T) * u (ctrlTrajectory x α T)‖ ≤
          B * Real.exp (-lam * T) := fun T ↦ by
        have hu0 := shiftedValueFun_nonneg hlam hM0 hf (ctrlTrajectory x α T)
        have hu1 := (shiftedValueFun_le_div hlam hM0 hf (ctrlTrajectory x α T)).trans
          (div_le_div_of_nonneg_right (sub_le_sub_right (hf.apply_le _) fLow) hlam.le)
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hu0)]
        nlinarith [Real.exp_pos (-lam * T)]
      have h1 : Tendsto (fun T : ℝ ↦ Real.exp (-lam * T)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (tendsto_const_nhds.neg_mul_atTop (neg_neg_of_pos hlam) tendsto_id)
      exact tendsto_zero_iff_norm_tendsto_zero.2
        (squeeze_zero (fun _ ↦ norm_nonneg _) hB (by simpa only [mul_zero] using h1.const_mul B))
    have hsh : u x ≤ shiftedCostFunctional lam f x α := by
      have hlim := hlim_int.add hlim_tail
      rw [add_zero] at hlim
      exact ge_of_tendsto hlim (eventually_ge_atTop (0 : ℝ) |>.mono fun T hT ↦ hfin T hT)
    rw [show u x = valueFun lam M f x - globalMinVal f / lam from
      shiftedValueFun_eq_valueFun_sub hlam hM0 hf x,
      hα.shiftedCostFunctional_eq_costFunctional_sub hlam hf x] at hsh
    linarith
  exact le_unboundedValueFun_of_forall hlam hmain

/-- Remark 2.1 form (`M ≥ √(6 * max |fLow| |fHigh|)`): bounded and unbounded control value
functions coincide (`main.tex:367-379`). -/
theorem valueFun_eq_unboundedValueFun_of_six_max {lam M fLow fHigh : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh)
    (hM : √(6 * max |fLow| |fHigh|) ≤ M) (x : EuclideanSpace ℝ (Fin n)) :
    valueFun lam M f x = unboundedValueFun lam f x :=
  valueFun_eq_unboundedValueFun hlam hf ((sqrt_two_sub_le_sqrt_six_max hf.low_le_high).trans hM) x

end BoundedUnboundedEquiv

end Papers.arxiv_2511_11122
end
