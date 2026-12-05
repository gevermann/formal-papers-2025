module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diana Al Zareef, Ahmad El Hajj, Hassan
   Ibrahim, Antoine Zurek, "Convergence of a semi-explicit scheme for a one dimensional periodic
   nonlocal eikonal equation modeling dislocation dynamics", arXiv:2501.18428,
   https://arxiv.org/abs/2501.18428. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_18428.DiscreteEntropy
public import Papers.arxiv_2501_18428.ModulusOfContinuity
public import Papers.arxiv_2501_18428.ReconstructionBounds

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Uniform `(H4)` Gradient Entropy, `L log L` Bounds, and Space-Time Equicontinuity

Formalizes `(M, N, NT)`-uniform gradient entropy, `L log L(I_P)` bounds, and space-time
equicontinuity for `(H4)` periodic initial data `u₀` under standard Lean axioms:

1. `llogLNorm_abs`, `memLlogL_of_abs`, `memLlogL_abs`, and `q1ExtDx_add_LP_nonneg`.
2. General `(H4)` bounds (uniform in `M, N, NT`): `h4EntropyBoundC2`,
   `q1ExtDx_entropy_le_of_h4`, `q1ExtDt_entropy_le_of_h4`, `h4GEBoundDx`, `h4GEBoundDt`,
   `h4GEBoundC`, `q1Ext_abs_add_entropyF_bounds_of_h4`, `prop_unif_of_h4`,
   `q1Ext_modulus_of_h4`, and `q1Ext_modulus_signed_of_h4`.

## Source correspondence

`main.tex` (`arXiv:2501.18428`):
* `\label{uepsilonx + L}`, `\label{bound.ftau}`: `q1ExtDx_entropy_le_of_h4`,
  `q1ExtDt_entropy_le_of_h4`.
* `\label{prop.unif}`, `\label{estimationLlogLGE}`, `\label{aux.conv}`: `prop_unif_of_h4`.
* `\label{mod.cont.dis}`: `q1Ext_modulus_of_h4`, `q1Ext_modulus_signed_of_h4`.

## Formalization notes

* For `2 * P < h`, the general periodic modulus bound `\label{mod.cont.dis}` includes a
  `linftyAlpha / (6 * P)` contribution from `self_le_logModulus`, recorded explicitly in
  `h4GEBoundC`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2501_18428

/-! ### Zygmund Absolute-Value Helpers and Nonnegativity of `q1ExtDx + LP` -/

/-- Exact equality `llogLNorm (fun x ↦ |f x|) μ = llogLNorm f μ` for any `f : α → ℝ`. -/
theorem llogLNorm_abs {α : Type*} [MeasurableSpace α] (f : α → ℝ) (μ : Measure α) :
    llogLNorm (fun x ↦ |f x|) μ = llogLNorm f μ := by
  rw [llogLNorm_def, llogLNorm_def]
  exact congrArg ENNReal.toReal
    (eLuxemburgNorm_congr_nnnorm_ae (Eventually.of_forall fun x ↦ by simp [Real.nnNorm_abs]))

/-- Membership `MemLlogL (fun x ↦ |f x|) μ` implies `MemLlogL f μ` once `f` is
`AEStronglyMeasurable`. -/
theorem memLlogL_of_abs {α : Type*} [MeasurableSpace α] {f : α → ℝ} {μ : Measure α}
    (hf_meas : AEStronglyMeasurable f μ) (habs : MemLlogL (fun x ↦ |f x|) μ) :
    MemLlogL f μ := by
  rw [memLlogL_iff_integrable_zygmund] at habs ⊢
  refine ⟨hf_meas, ?_⟩
  simpa only [abs_abs] using habs.2

/-- Membership `MemLlogL f μ` implies `MemLlogL (fun x ↦ |f x|) μ`. -/
theorem memLlogL_abs {α : Type*} [MeasurableSpace α] {f : α → ℝ} {μ : Measure α}
    (hf : MemLlogL f μ) : MemLlogL (fun x ↦ |f x|) μ := by
  rw [memLlogL_iff_integrable_zygmund] at hf ⊢
  refine ⟨hf.1.norm, ?_⟩
  simpa only [abs_abs] using hf.2

private lemma sum_range_zmod_ue {n : ℕ} [NeZero n] {α : Type*} [AddCommMonoid α]
    (f : ZMod n → α) : ∑ j ∈ Finset.range n, f (j : ZMod n) = ∑ j : ZMod n, f j := by
  refine Finset.sum_bij (fun k _ ↦ (k : ZMod n)) (fun _ _ ↦ Finset.mem_univ _) ?_
    (fun b _ ↦ ⟨b.val, Finset.mem_range.mpr (ZMod.val_lt b), ZMod.natCast_zmod_val b⟩)
    (fun _ _ ↦ rfl)
  intro a ha b hb h; rw [Finset.mem_range] at ha hb
  have hv := congrArg ZMod.val h; rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv

private lemma q1ExtDx_rt_bounds {T : ℝ} (hT : 0 < T) {NT : ℕ} (hNT : 0 < NT) (t : ℝ) :
    let s := min (max t 0) T
    let n := min (NT - 1) (Int.toNat ⌊s / gridDt T NT⌋)
    let rt := (s - (n : ℝ) * gridDt T NT) / gridDt T NT
    0 ≤ rt ∧ rt ≤ 1 := by
  have hdt := gridDt_pos hT hNT
  have hNTne : (NT : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNT.ne'
  set s : ℝ := min (max t 0) T
  have hs : s ∈ Icc 0 T := ⟨le_min (le_max_right _ _) hT.le, min_le_right _ _⟩
  rcases eq_or_lt_of_le hs.2 with heq | hlt
  · dsimp only
    rw [heq]
    have hfl : ⌊T / gridDt T NT⌋ = (NT : ℤ) := by
      rw [gridDt_def, show T / (T / (NT : ℝ)) = ((NT : ℤ) : ℝ) by
        push_cast; field_simp [hT.ne', hNTne], Int.floor_intCast]
    have hm : min (NT - 1) (Int.toNat ⌊T / gridDt T NT⌋) = NT - 1 := by
      rw [hfl, Int.toNat_natCast]; exact min_eq_left (Nat.sub_le NT 1)
    have hNT1 : ((NT - 1 : ℕ) : ℝ) + 1 = (NT : ℝ) := by exact_mod_cast Nat.sub_add_cancel hNT
    have hrt1 : (T - ((NT - 1 : ℕ) : ℝ) * gridDt T NT) / gridDt T NT = 1 := by
      rw [gridDt_def, show ((NT - 1 : ℕ) : ℝ) = (NT : ℝ) - 1 by linarith]
      field_simp [hT.ne', hNTne]; ring
    rw [hm, hrt1]; exact ⟨zero_le_one, le_rfl⟩
  · dsimp only
    have hfl_nn : 0 ≤ ⌊s / gridDt T NT⌋ := Int.floor_nonneg.2 (div_nonneg hs.1 hdt.le)
    have hfl_lt : ⌊s / gridDt T NT⌋ < (NT : ℤ) := Int.floor_lt.2 <| by
      simpa using (div_lt_iff₀ hdt).2 (by
        rw [gridDt_def]; field_simp [hNTne]; exact hlt)
    rw [show ((min (NT - 1) (Int.toNat ⌊s / gridDt T NT⌋) : ℕ) : ℝ) = (⌊s / gridDt T NT⌋ : ℝ) by
      rw [min_eq_right (by omega)]; exact_mod_cast Int.toNat_of_nonneg hfl_nn]
    exact ⟨div_nonneg (sub_nonneg.2 ((le_div_iff₀ hdt).1 (Int.floor_le (s / gridDt T NT)))) hdt.le,
      (div_le_one hdt).2 <| by
        linarith [(div_lt_iff₀ hdt).1 (Int.lt_floor_add_one (s / gridDt T NT))]⟩

/-- Pointwise nonnegativity `0 ≤ q1ExtDx P T N NT u x t + LP` everywhere on `ℝ × ℝ` whenever
`0 ≤ LP` and `0 ≤ θ_{i + 1/2}^{P, n} + LP` for all `n, i`. -/
theorem q1ExtDx_add_LP_nonneg (P T LP : ℝ) (N NT : ℕ)
    (u : Fin (NT + 1) → ZMod (2 * N) → ℝ) (hLP : 0 ≤ LP)
    (hgrad : ∀ n i, 0 ≤ discreteGrad P N (u n) i + LP) (x t : ℝ) :
    0 ≤ q1ExtDx P T N NT u x t + LP := by
  by_cases h : 0 < P ∧ 0 < T ∧ 0 < N ∧ 0 < NT
  · have hcond := h
    obtain ⟨_, hT, _, hNT⟩ := h
    obtain ⟨hrt0, hrt1⟩ := q1ExtDx_rt_bounds hT hNT t
    rw [q1ExtDx_def, dite_eq_left hcond]
    dsimp only
    set s := min (max t 0) T
    set n := min (NT - 1) (Int.toNat ⌊s / gridDt T NT⌋)
    set rt := (s - (n : ℝ) * gridDt T NT) / gridDt T NT
    have hn_lt : n < NT := Nat.lt_of_le_pred hNT (Nat.min_le_left _ _)
    have hcomb : rt * discreteGrad P N (u ⟨n + 1, Nat.succ_lt_succ hn_lt⟩)
          (⌊x / gridDx P N⌋ : ZMod (2 * N)) +
        (1 - rt) * discreteGrad P N (u ⟨n, Nat.lt_succ_of_lt hn_lt⟩)
          (⌊x / gridDx P N⌋ : ZMod (2 * N)) + LP =
        rt * (discreteGrad P N (u ⟨n + 1, Nat.succ_lt_succ hn_lt⟩)
          (⌊x / gridDx P N⌋ : ZMod (2 * N)) + LP) +
        (1 - rt) * (discreteGrad P N (u ⟨n, Nat.lt_succ_of_lt hn_lt⟩)
          (⌊x / gridDx P N⌋ : ZMod (2 * N)) + LP) := by ring
    rw [hcomb]
    exact add_nonneg (mul_nonneg hrt0 (hgrad _ _))
      (mul_nonneg (sub_nonneg.2 hrt1) (hgrad _ _))
  · rw [q1ExtDx_def, dite_eq_right h, zero_add]
    exact hLP

private lemma l1Norm_q1Ext_bound {P B : ℝ}
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_bd : ∀ x, |f x| ≤ B) :
    IntegrableOn f (Ico (-P) P) volume := by
  have hfin : IsFiniteMeasure (volume.restrict (Ico (-P) P)) := ⟨by simp⟩
  have hB : 0 ≤ B := (abs_nonneg (f 0)).trans (hf_bd 0)
  exact (integrable_const B).mono' hf_meas.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hf_bd x)

private lemma intervalIntegrable_entropyF_q1ExtDx {P T LP : ℝ} (N NT : ℕ)
    (u : Fin (NT + 1) → ZMod (2 * N) → ℝ) (t a b : ℝ) :
    IntervalIntegrable (fun x ↦ entropyF (q1ExtDx P T N NT u x t + LP)) volume a b := by
  have hmeas : Measurable (fun x ↦ entropyF (q1ExtDx P T N NT u x t + LP)) :=
    continuous_entropyF.measurable.comp
      (((measurable_q1ExtDx P T N NT u).comp (measurable_id.prodMk measurable_const)).add_const LP)
  have hbd : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |q1ExtDx P T N NT u x t| ≤ B := by
    by_cases h : 0 < P ∧ 0 < T ∧ 0 < N ∧ 0 < NT
    · have : NeZero (2 * N) := ⟨by omega⟩
      let S : Finset (Fin (NT + 1) × ZMod (2 * N)) := Finset.univ
      have hne : S.Nonempty := ⟨(0, 0), Finset.mem_univ _⟩
      set M₀ : ℝ := S.sup' hne fun p ↦ |discreteGrad P N (u p.1) p.2|
      have hM₀ : 0 ≤ M₀ := (abs_nonneg _).trans (Finset.le_sup' (f := fun p : Fin (NT + 1) ×
        ZMod (2 * N) ↦ |discreteGrad P N (u p.1) p.2|) (Finset.mem_univ (0, 0)))
      exact ⟨M₀, hM₀, fun x ↦ abs_q1ExtDx_le P T N NT u hM₀
        (fun n i ↦ Finset.le_sup' (f := fun p : Fin (NT + 1) × ZMod (2 * N) ↦
          |discreteGrad P N (u p.1) p.2|) (Finset.mem_univ (n, i))) x t⟩
    · exact ⟨0, le_rfl, fun x ↦ by rw [q1ExtDx_def, dite_eq_right h, abs_zero]⟩
  obtain ⟨B, _, hB⟩ := hbd
  have hfin : IsFiniteMeasure (volume.restrict (uIcc a b)) := ⟨by simp [uIcc]⟩
  have hint : IntegrableOn (fun x ↦ entropyF (q1ExtDx P T N NT u x t + LP)) (uIcc a b) volume := by
    refine (integrable_const (entropyF (B + |LP|))).mono' hmeas.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (entropyF_nonneg _)]
    exact monotone_entropyF
      (by linarith [le_abs_self (q1ExtDx P T N NT u x t), hB x, le_abs_self LP])
  exact hint.intervalIntegrable

private lemma intervalIntegrable_entropyF_abs_q1ExtDt {P T : ℝ} (N NT : ℕ)
    (u : Fin (NT + 1) → ZMod (2 * N) → ℝ) (t a b : ℝ) :
    IntervalIntegrable (fun x ↦ entropyF |q1ExtDt P T N NT u x t|) volume a b := by
  have hmeas : Measurable (fun x ↦ entropyF |q1ExtDt P T N NT u x t|) :=
    continuous_entropyF.measurable.comp
      ((continuous_abs.measurable).comp
        ((measurable_q1ExtDt P T N NT u).comp (measurable_id.prodMk measurable_const)))
  have hbd : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |q1ExtDt P T N NT u x t| ≤ B := by
    by_cases h : 0 < P ∧ 0 < T ∧ 0 < N ∧ 0 < NT
    · have : NeZero (2 * N) := ⟨by omega⟩
      let S : Finset (Fin NT × ZMod (2 * N)) := Finset.univ
      have hn0 : 0 < NT := h.2.2.2
      have hne : S.Nonempty := ⟨(⟨0, hn0⟩, 0), Finset.mem_univ _⟩
      set M₀ : ℝ := S.sup' hne fun p ↦ |discreteTimeSlope T N NT u p.1.1 p.2|
      have hM₀ : 0 ≤ M₀ := (abs_nonneg _).trans (Finset.le_sup' (f := fun p : Fin NT ×
        ZMod (2 * N) ↦ |discreteTimeSlope T N NT u p.1.1 p.2|) (Finset.mem_univ (⟨0, hn0⟩, 0)))
      exact ⟨M₀, hM₀, fun x ↦ abs_q1ExtDt_le P T N NT u hM₀
        (fun n i ↦ Finset.le_sup' (f := fun p : Fin NT × ZMod (2 * N) ↦
          |discreteTimeSlope T N NT u p.1.1 p.2|) (Finset.mem_univ (n, i))) x t⟩
    · exact ⟨0, le_rfl, fun x ↦ by
        rw [q1ExtDt_def, ite_eq_right_iff.mpr fun hc ↦ (h hc).elim, abs_zero]⟩
  obtain ⟨B, _, hB⟩ := hbd
  have hfin : IsFiniteMeasure (volume.restrict (uIcc a b)) := ⟨by simp [uIcc]⟩
  have hint : IntegrableOn (fun x ↦ entropyF |q1ExtDt P T N NT u x t|) (uIcc a b) volume := by
    refine (integrable_const (entropyF B)).mono' hmeas.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (entropyF_nonneg _)]
    exact monotone_entropyF (hB x)
  exact hint.intervalIntegrable

private lemma q1ExtDx_entropy_le_of_bound {T P LP Cdx : ℝ} {N NT : ℕ}
    (hP : 0 < P) (hT : 0 < T) (hN : 0 < N) (hNT : 0 < NT)
    {u : Fin (NT + 1) → ZMod (2 * N) → ℝ}
    (hgrad : ∀ n i, 0 ≤ discreteGrad P N (u n) i + LP)
    (h_ent : ∀ n : Fin (NT + 1), discreteGradientEntropy (P := P) LP (u n) ≤ Cdx)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ x in Ico (-P) P, entropyF (q1ExtDx P T N NT u x t + LP) ≤ Cdx := by
  have hdx := gridDx_pos hP hN
  have hdt := gridDt_pos hT hNT
  obtain ⟨n, hn, ht_mem, _⟩ := exists_cell_time_of_mem_Icc hT hNT ht
  set rt : ℝ := (t - (n : ℝ) * gridDt T NT) / gridDt T NT
  have hrt0 : 0 ≤ rt := div_nonneg (sub_nonneg.2 ht_mem.1) hdt.le
  have hrt1 : rt ≤ 1 := (div_le_one hdt).2 (by linarith [ht_mem.2])
  have hper : Function.Periodic (fun x ↦ entropyF (q1ExtDx P T N NT u x t + LP)) (2 * P) :=
    fun x ↦ by dsimp only; rw [q1ExtDx_per hP hN u x t]
  rw [setIntegral_Ico_eq_sum_cells hP hN _ hper
    (fun a b ↦ intervalIntegrable_entropyF_q1ExtDx N NT u t a b)]
  have hcell : ∀ j ∈ Finset.range (2 * N),
      ∫ x in ((j : ℝ) * gridDx P N)..(((j + 1 : ℕ) : ℝ) * gridDx P N),
          entropyF (q1ExtDx P T N NT u x t + LP) ≤
        rt * (gridDx P N * entropyF (discreteGrad P N (u ⟨n + 1, Nat.succ_lt_succ hn⟩)
          (j : ZMod (2 * N)) + LP)) +
        (1 - rt) * (gridDx P N * entropyF (discreteGrad P N (u ⟨n, Nat.lt_succ_of_lt hn⟩)
          (j : ZMod (2 * N)) + LP)) := fun j _ ↦ by
    set xj : ℝ := (j : ℝ) * gridDx P N
    rw [show ((j + 1 : ℕ) : ℝ) * gridDx P N = xj + gridDx P N by dsimp only [xj]; push_cast; ring]
    set θ1 : ℝ := discreteGrad P N (u ⟨n + 1, Nat.succ_lt_succ hn⟩) (j : ZMod (2 * N)) + LP
    set θ0 : ℝ := discreteGrad P N (u ⟨n, Nat.lt_succ_of_lt hn⟩) (j : ZMod (2 * N)) + LP
    set c : ℝ := entropyF (rt * θ1 + (1 - rt) * θ0)
    have hcongr_ae : ∀ᵐ x ∂volume, x ∈ Ioc xj (xj + gridDx P N) →
        entropyF (q1ExtDx P T N NT u x t + LP) = c := by
      filter_upwards [ae_iff.2 (by simp : volume {x : ℝ | ¬ x ≠ xj + gridDx P N} = 0)]
        with x hx_ne hx_ioc
      have hx_ico : x ∈ Ico (((j : ℤ) : ℝ) * gridDx P N)
          ((((j : ℤ) : ℝ) + 1) * gridDx P N) := by
        rw [Int.cast_natCast, show ((j : ℝ) + 1) * gridDx P N = xj + gridDx P N by
          dsimp only [xj]; ring]
        exact ⟨hx_ioc.1.le, lt_of_le_of_ne hx_ioc.2 hx_ne⟩
      rw [q1ExtDx_cell_eq hP hT hN hNT u hn hx_ico ht_mem, Int.cast_natCast]
      dsimp only [c, rt, θ1, θ0]
      congr 1; ring
    have hint_eq : ∫ x in xj..(xj + gridDx P N), entropyF (q1ExtDx P T N NT u x t + LP) =
        gridDx P N * c := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      calc ∫ x in Ioc xj (xj + gridDx P N), entropyF (q1ExtDx P T N NT u x t + LP)
          = ∫ _ in Ioc xj (xj + gridDx P N), c :=
            setIntegral_congr_ae measurableSet_Ioc hcongr_ae
        _ = gridDx P N * c := by
            rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc,
              ENNReal.toReal_ofReal (by linarith), show xj + gridDx P N - xj = gridDx P N by ring]
    have hconv := convexOn_entropyF.2 (hgrad ⟨n + 1, Nat.succ_lt_succ hn⟩ (j : ZMod (2 * N)))
      (hgrad ⟨n, Nat.lt_succ_of_lt hn⟩ (j : ZMod (2 * N))) hrt0 (sub_nonneg.2 hrt1) (by ring)
    simp only [smul_eq_mul] at hconv
    have hmul := mul_le_mul_of_nonneg_left hconv hdx.le
    rw [hint_eq]
    linarith
  refine (Finset.sum_le_sum hcell).trans ?_
  have hsum1 : ∑ j ∈ Finset.range (2 * N),
      rt * (gridDx P N * entropyF (discreteGrad P N (u ⟨n + 1, Nat.succ_lt_succ hn⟩)
        (j : ZMod (2 * N)) + LP)) =
      rt * discreteGradientEntropy (P := P) LP (u ⟨n + 1, Nat.succ_lt_succ hn⟩) := by
    rw [← Finset.mul_sum, discreteGradientEntropy_def]
  have hsum0 : ∑ j ∈ Finset.range (2 * N),
      (1 - rt) * (gridDx P N * entropyF (discreteGrad P N (u ⟨n, Nat.lt_succ_of_lt hn⟩)
        (j : ZMod (2 * N)) + LP)) =
      (1 - rt) * discreteGradientEntropy (P := P) LP (u ⟨n, Nat.lt_succ_of_lt hn⟩) := by
    rw [← Finset.mul_sum, discreteGradientEntropy_def]
  rw [Finset.sum_add_distrib, hsum1, hsum0]
  have h1 := mul_le_mul_of_nonneg_left (h_ent ⟨n + 1, Nat.succ_lt_succ hn⟩) hrt0
  have h0 := mul_le_mul_of_nonneg_left (h_ent ⟨n, Nat.lt_succ_of_lt hn⟩) (sub_nonneg.2 hrt1)
  linarith

private lemma q1ExtDt_entropy_le_of_step {T P LP B : ℝ} {K u₀ : ℝ → ℝ} {M N NT : ℕ}
    (hK : Integrable K volume) (hP : 0 < P) (hM : 0 < M) (hMN : M ≤ N) (hT : 0 < T)
    (hNT : 0 < NT) [NeZero (2 * N)] (_hLP : 0 ≤ LP)
    {u : Fin (NT + 1) → ZMod (2 * N) → ℝ}
    (hu_sol : IsSchemeSolution T P LP K u₀ M N NT u)
    (hu_bd : ∀ n i, |u n i| ≤ B) (hgrad : ∀ n i, 0 ≤ discreteGrad P N (u n) i + LP)
    {Cdx : ℝ} (h_ent : ∀ n : Fin (NT + 1), discreteGradientEntropy (P := P) LP (u n) ≤ Cdx)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ x in Ico (-P) P, entropyF |q1ExtDt P T N NT u x t| ≤
      4 * max 1 (5 * B * l1NormReal K) * Cdx +
        8 * P * LP * entropyF (max 1 (5 * B * l1NormReal K)) := by
  have hN : 0 < N := lt_of_lt_of_le hM hMN
  have hdx := gridDx_pos hP hN
  have hB : 0 ≤ B := (abs_nonneg (u 0 0)).trans (hu_bd 0 0)
  set Λ : ℝ := max 1 (5 * B * l1NormReal K)
  have hΛ_ge1 : 1 ≤ Λ := le_max_left _ _
  have hΛ_ge_vel : 5 * l1NormReal K * B ≤ Λ := (le_max_right _ _).trans_eq' (by ring)
  obtain ⟨n, hn, s, hs_co, hs_eq⟩ := exists_cell_q1ExtDt_eq (P := P) hT hNT u ht
  rw [show (fun x ↦ entropyF |q1ExtDt P T N NT u x t|) = fun x ↦ entropyF |q1ExtDt P T N NT u x s|
    from funext fun x ↦ congrArg (fun z ↦ entropyF |z|) (hs_eq x)]
  have hper : Function.Periodic (fun x ↦ entropyF |q1ExtDt P T N NT u x s|) (2 * P) :=
    fun x ↦ by dsimp only; rw [q1ExtDt_per hP hN u x s]
  rw [setIntegral_Ico_eq_sum_cells hP hN _ hper
    (fun a b ↦ intervalIntegrable_entropyF_abs_q1ExtDt N NT u s a b)]
  set τ : ZMod (2 * N) → ℝ := discreteTimeSlope T N NT u n
  have hcell : ∀ j ∈ Finset.range (2 * N),
      ∫ x in ((j : ℝ) * gridDx P N)..(((j + 1 : ℕ) : ℝ) * gridDx P N),
          entropyF |q1ExtDt P T N NT u x s| ≤
        gridDx P N * entropyF |τ ((j : ZMod (2 * N)) + 1)| +
          gridDx P N * entropyF |τ (j : ZMod (2 * N))| := fun j _ ↦ by
    set xj : ℝ := (j : ℝ) * gridDx P N
    rw [show ((j + 1 : ℕ) : ℝ) * gridDx P N = xj + gridDx P N by dsimp only [xj]; push_cast; ring]
    set boundC : ℝ := entropyF |τ ((j : ZMod (2 * N)) + 1)| + entropyF |τ (j : ZMod (2 * N))|
    have hle_on : ∀ x ∈ Icc xj (xj + gridDx P N),
        entropyF |q1ExtDt P T N NT u x s| ≤ boundC := fun x hx ↦ by
      have hx' : x ∈ Icc (((j : ℤ) : ℝ) * gridDx P N)
          ((((j : ℤ) : ℝ) + 1) * gridDx P N) := by
        simp only [Int.cast_natCast]; exact ⟨hx.1, by dsimp only [xj] at hx; linarith [hx.2]⟩
      rw [q1ExtDt_cell_eq hP hT hN hNT u hn hx' hs_co]
      simp only [Int.cast_natCast, Int.cast_add, Int.cast_one]
      set rx : ℝ := (x - xj) / gridDx P N
      have hrx0 : 0 ≤ rx := div_nonneg (sub_nonneg.2 hx.1) hdx.le
      have hrx1 : rx ≤ 1 := (div_le_one hdx).2 (by linarith [hx.2])
      have habs_le : |rx * discreteTimeSlope T N NT u n ((j : ZMod (2 * N)) + 1) +
          (1 - rx) * discreteTimeSlope T N NT u n (j : ZMod (2 * N))| ≤
          rx * |discreteTimeSlope T N NT u n ((j : ZMod (2 * N)) + 1)| +
            (1 - rx) * |discreteTimeSlope T N NT u n (j : ZMod (2 * N))| := by
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_of_nonneg hrx0, abs_mul, abs_of_nonneg (sub_nonneg.2 hrx1)]
      have hconv := convexOn_entropyF.2
        (abs_nonneg (discreteTimeSlope T N NT u n ((j : ZMod (2 * N)) + 1)))
        (abs_nonneg (discreteTimeSlope T N NT u n (j : ZMod (2 * N))))
        hrx0 (sub_nonneg.2 hrx1) (by ring)
      simp only [smul_eq_mul] at hconv
      have h1 := mul_le_of_le_one_left
        (entropyF_nonneg |discreteTimeSlope T N NT u n ((j : ZMod (2 * N)) + 1)|) hrx1
      have h0 := mul_le_of_le_one_left
        (entropyF_nonneg |discreteTimeSlope T N NT u n (j : ZMod (2 * N))|)
        (by linarith : 1 - rx ≤ 1)
      have hb : boundC = entropyF |discreteTimeSlope T N NT u n ((j : ZMod (2 * N)) + 1)| +
          entropyF |discreteTimeSlope T N NT u n (j : ZMod (2 * N))| := rfl
      exact (monotone_entropyF habs_le).trans (hconv.trans (by linarith))
    refine (intervalIntegral.integral_mono_on (by linarith)
      (intervalIntegrable_entropyF_abs_q1ExtDt N NT u s xj (xj + gridDx P N))
      intervalIntegrable_const hle_on).trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show xj + gridDx P N - xj = gridDx P N by ring]
    dsimp only [boundC]; ring
  have hsum_step : ∑ j ∈ Finset.range (2 * N),
      (gridDx P N * entropyF |τ ((j : ZMod (2 * N)) + 1)| +
        gridDx P N * entropyF |τ (j : ZMod (2 * N))|) =
      2 * ∑ j : ZMod (2 * N), gridDx P N * entropyF |τ j| := by
    rw [Finset.sum_add_distrib,
      sum_range_zmod_ue (fun j ↦ gridDx P N * entropyF |τ (j + 1)|),
      sum_range_zmod_ue (fun j ↦ gridDx P N * entropyF |τ j|),
      Fintype.sum_equiv (Equiv.addRight (1 : ZMod (2 * N)))
        (fun j ↦ gridDx P N * entropyF |τ (j + 1)|)
        (fun j ↦ gridDx P N * entropyF |τ j|) (fun _ ↦ rfl)]
    ring
  have hu_step := ((isSchemeSolution_iff T P LP K u₀ M N NT u).1 hu_sol).2 ⟨n, hn⟩
  set idx : Fin NT := ⟨n, hn⟩
  have htau_bound : ∀ j : ZMod (2 * N), entropyF |τ j| ≤
      Λ * (entropyF (discreteGrad P N (u idx.castSucc) j + LP) +
          entropyF (discreteGrad P N (u idx.castSucc) (j - 1) + LP)) +
        ((discreteGrad P N (u idx.castSucc) j + LP) +
          (discreteGrad P N (u idx.castSucc) (j - 1) + LP)) * entropyF Λ := fun j ↦ by
    set vel : ℝ := discreteVelocity P K M N (u idx.succ) j
    set θ0 : ℝ := discreteGrad P N (u idx.castSucc) j + LP
    set θ1 : ℝ := discreteGrad P N (u idx.castSucc) (j - 1) + LP
    have hθ0 : 0 ≤ θ0 := hgrad idx.castSucc j
    have hθ1 : 0 ≤ θ1 := hgrad idx.castSucc (j - 1)
    have hvel_le : |vel| ≤ Λ :=
      (abs_discreteVelocity_le hK hP hM hMN (hu_bd idx.succ) j).trans hΛ_ge_vel
    have hτ_eq := discreteTimeSlope_eq_of_schemeStep idx hu_step j
    change τ j = _ at hτ_eq
    by_cases hv : 0 ≤ vel
    · have hτ_abs : |τ j| ≤ Λ * θ0 := by
        rw [hτ_eq, posPart_of_nonneg hv, negPart_of_nonneg hv, zero_mul, sub_zero,
          abs_mul, abs_of_nonneg hv, abs_of_nonneg hθ0]
        have hvp : vel ≤ Λ := by rwa [← abs_of_nonneg hv]
        exact mul_le_mul_of_nonneg_right hvp hθ0
      have hmul := (monotone_entropyF hτ_abs).trans (entropyF_mul_le hΛ_ge1 hθ0)
      have h1 : 0 ≤ Λ * entropyF θ1 := mul_nonneg (zero_le_one.trans hΛ_ge1) (entropyF_nonneg _)
      have h2 : 0 ≤ θ1 * entropyF Λ := mul_nonneg hθ1 (entropyF_nonneg _)
      linarith
    · have hv_lt : vel ≤ 0 := (not_le.1 hv).le
      have hτ_abs : |τ j| ≤ Λ * θ1 := by
        rw [hτ_eq, posPart_of_nonpos hv_lt, negPart_of_nonpos hv_lt, zero_mul, zero_sub,
          abs_neg, abs_mul, abs_of_nonneg (neg_nonneg.2 hv_lt), abs_of_nonneg hθ1]
        have hnv : -vel ≤ Λ := by rwa [← abs_of_nonpos hv_lt]
        exact mul_le_mul_of_nonneg_right hnv hθ1
      have hmul := (monotone_entropyF hτ_abs).trans (entropyF_mul_le hΛ_ge1 hθ1)
      have h1 : 0 ≤ Λ * entropyF θ0 := mul_nonneg (zero_le_one.trans hΛ_ge1) (entropyF_nonneg _)
      have h2 : 0 ≤ θ0 * entropyF Λ := mul_nonneg hθ0 (entropyF_nonneg _)
      linarith
  have hsum_ent0 : ∑ j : ZMod (2 * N),
      gridDx P N * entropyF (discreteGrad P N (u idx.castSucc) j + LP) ≤ Cdx := by
    rw [← discreteGradientEntropy_eq_sum]; exact h_ent idx.castSucc
  have hsum_ent1 : ∑ j : ZMod (2 * N),
      gridDx P N * entropyF (discreteGrad P N (u idx.castSucc) (j - 1) + LP) ≤ Cdx := by
    rw [Fintype.sum_equiv (Equiv.subRight (1 : ZMod (2 * N)))
      (fun j ↦ gridDx P N * entropyF (discreteGrad P N (u idx.castSucc) (j - 1) + LP))
      (fun j ↦ gridDx P N * entropyF (discreteGrad P N (u idx.castSucc) j + LP))
      (fun _ ↦ rfl)]
    exact hsum_ent0
  have hsum_grad0 := sum_dx_discreteGrad_add_LP hP hN (LP := LP) (u idx.castSucc)
  have hsum_grad1 : ∑ j : ZMod (2 * N),
      gridDx P N * (discreteGrad P N (u idx.castSucc) (j - 1) + LP) = 2 * P * LP := by
    rw [Fintype.sum_equiv (Equiv.subRight (1 : ZMod (2 * N)))
      (fun j ↦ gridDx P N * (discreteGrad P N (u idx.castSucc) (j - 1) + LP))
      (fun j ↦ gridDx P N * (discreteGrad P N (u idx.castSucc) j + LP))
      (fun _ ↦ rfl)]
    exact hsum_grad0
  have hsum_eq : ∑ j : ZMod (2 * N), gridDx P N *
      (Λ * (entropyF (discreteGrad P N (u idx.castSucc) j + LP) +
          entropyF (discreteGrad P N (u idx.castSucc) (j - 1) + LP)) +
        ((discreteGrad P N (u idx.castSucc) j + LP) +
          (discreteGrad P N (u idx.castSucc) (j - 1) + LP)) * entropyF Λ) =
      Λ * ((∑ j : ZMod (2 * N),
          gridDx P N * entropyF (discreteGrad P N (u idx.castSucc) j + LP)) +
        ∑ j : ZMod (2 * N),
          gridDx P N * entropyF (discreteGrad P N (u idx.castSucc) (j - 1) + LP)) +
      ((∑ j : ZMod (2 * N), gridDx P N * (discreteGrad P N (u idx.castSucc) j + LP)) +
        ∑ j : ZMod (2 * N),
          gridDx P N * (discreteGrad P N (u idx.castSucc) (j - 1) + LP)) * entropyF Λ := by
    rw [Finset.sum_congr rfl (fun j _ ↦ show gridDx P N *
          (Λ * (entropyF (discreteGrad P N (u idx.castSucc) j + LP) +
              entropyF (discreteGrad P N (u idx.castSucc) (j - 1) + LP)) +
            ((discreteGrad P N (u idx.castSucc) j + LP) +
              (discreteGrad P N (u idx.castSucc) (j - 1) + LP)) * entropyF Λ) =
          Λ * (gridDx P N * entropyF (discreteGrad P N (u idx.castSucc) j + LP)) +
            Λ * (gridDx P N * entropyF (discreteGrad P N (u idx.castSucc) (j - 1) + LP)) +
            ((gridDx P N * (discreteGrad P N (u idx.castSucc) j + LP)) * entropyF Λ +
              (gridDx P N * (discreteGrad P N (u idx.castSucc) (j - 1) + LP)) * entropyF Λ) by
          ring)]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hsum_tot : ∑ j : ZMod (2 * N), gridDx P N * entropyF |τ j| ≤
      2 * Λ * Cdx + 2 * P * LP * (2 * entropyF Λ) := by
    have hΛ_nn : 0 ≤ Λ := zero_le_one.trans hΛ_ge1
    calc ∑ j : ZMod (2 * N), gridDx P N * entropyF |τ j|
        ≤ ∑ j : ZMod (2 * N), gridDx P N *
            (Λ * (entropyF (discreteGrad P N (u idx.castSucc) j + LP) +
                entropyF (discreteGrad P N (u idx.castSucc) (j - 1) + LP)) +
              ((discreteGrad P N (u idx.castSucc) j + LP) +
                (discreteGrad P N (u idx.castSucc) (j - 1) + LP)) * entropyF Λ) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (htau_bound j) hdx.le
      _ = Λ * ((∑ j : ZMod (2 * N),
              gridDx P N * entropyF (discreteGrad P N (u idx.castSucc) j + LP)) +
            ∑ j : ZMod (2 * N),
              gridDx P N * entropyF (discreteGrad P N (u idx.castSucc) (j - 1) + LP)) +
          ((∑ j : ZMod (2 * N), gridDx P N * (discreteGrad P N (u idx.castSucc) j + LP)) +
            ∑ j : ZMod (2 * N),
              gridDx P N * (discreteGrad P N (u idx.castSucc) (j - 1) + LP)) * entropyF Λ :=
          hsum_eq
      _ ≤ Λ * (Cdx + Cdx) + (2 * P * LP + 2 * P * LP) * entropyF Λ :=
          add_le_add (mul_le_mul_of_nonneg_left (add_le_add hsum_ent0 hsum_ent1) hΛ_nn)
            (mul_le_mul_of_nonneg_right (by rw [hsum_grad0, hsum_grad1]) (entropyF_nonneg Λ))
      _ = 2 * Λ * Cdx + 2 * P * LP * (2 * entropyF Λ) := by ring
  refine (Finset.sum_le_sum hcell).trans ?_
  rw [hsum_step]
  linarith

/-! ### General `(H4)` Gradient Entropy, `L log L`, and Modulus Bounds (Uniform in `M, N, NT`) -/

/-- `(M, N, NT)`-uniform gradient entropy bound for `(H4)` periodic initial data `u₀` with
derivative `du₀`. -/
noncomputable def h4EntropyBoundC2 (P LP T : ℝ) (K u₀ du₀ : ℝ → ℝ) : ℝ :=
  let Cdx := (∫ x in Ico (-P) P, entropyF (du₀ x + LP)) +
    discreteEntropyZeta T LP K * periodicTV P u₀
  let Λ := max 1 (5 * linftyAlpha P LP T K u₀ * l1NormReal K)
  max (Cdx + (4 * Λ * Cdx + 8 * P * LP * entropyF Λ)) 1

theorem h4EntropyBoundC2_def (P LP T : ℝ) (K u₀ du₀ : ℝ → ℝ) :
    h4EntropyBoundC2 P LP T K u₀ du₀ =
      let Cdx := (∫ x in Ico (-P) P, entropyF (du₀ x + LP)) +
        discreteEntropyZeta T LP K * periodicTV P u₀
      let Λ := max 1 (5 * linftyAlpha P LP T K u₀ * l1NormReal K)
      max (Cdx + (4 * Λ * Cdx + 8 * P * LP * entropyF Λ)) 1 := by rfl

theorem h4EntropyBoundC2_pos (P LP T : ℝ) (K u₀ du₀ : ℝ → ℝ) :
    0 < h4EntropyBoundC2 P LP T K u₀ du₀ := lt_max_of_lt_right zero_lt_one

/-- Gradient entropy bound on `q1ExtDx + LP` for `(H4)` data, uniform in `M, N, NT`. -/
theorem q1ExtDx_entropy_le_of_h4 {T P LP : ℝ} {K u₀ du₀ : ℝ → ℝ} {M N NT : ℕ}
    (hK : IsKernelH2 K) (h3 : IsPeriodicParamsH3 P M)
    (h4 : IsPeriodicInitialDataH4 P LP u₀ du₀) (hMN : M ≤ N) (hT : 0 < T) (hNT : 0 < NT)
    (hcflT : SatisfiesCFLTime T P LP K u₀ NT) (hcflR : SatisfiesCFLRatio T P LP K u₀ N NT)
    {u : Fin (NT + 1) → ZMod (2 * N) → ℝ} (hu_sol : IsSchemeSolution T P LP K u₀ M N NT u)
    (hu_linf : ∀ n i, |u n i| ≤ linftyAlpha P LP T K u₀) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ x in Ico (-P) P, entropyF (q1ExtDx P T N NT u x t + LP) ≤
      (∫ x in Ico (-P) P, entropyF (du₀ x + LP)) +
        discreteEntropyZeta T LP K * periodicTV P u₀ := by
  obtain ⟨hP, hM⟩ := (isPeriodicParamsH3_iff P M).1 h3
  have hN : 0 < N := lt_of_lt_of_le hM hMN
  have : NeZero (2 * N) := ⟨by omega⟩
  obtain ⟨hgrad, htv⟩ := schemeSolution_properties_of_linfty hK h3 h4 hMN hT hNT hcflT hcflR
    hu_sol hu_linf
  have h_traj : ∀ n : Fin (NT + 1), discreteGradientEntropy (P := P) LP (u n) ≤
      (∫ x in Ico (-P) P, entropyF (du₀ x + LP)) +
        discreteEntropyZeta T LP K * periodicTV P u₀ := fun n ↦ by
    have htr := discrete_entropy_trajectory_le hK hP hM hMN hT hNT h4.LP_nonneg hcflR hu_sol
      hu_linf hgrad htv n
    have hic : discreteGradientEntropy (P := P) LP (u 0) ≤
        ∫ x in Ico (-P) P, entropyF (du₀ x + LP) := by
      rw [((isSchemeSolution_iff T P LP K u₀ M N NT u).1 hu_sol).1, discreteGradientEntropy_eq_sum]
      exact sum_dx_entropyF_schemeIC_le_integral h4 hN
    linarith
  exact q1ExtDx_entropy_le_of_bound hP hT hN hNT hgrad h_traj ht

/-- Gradient entropy bound on `|q1ExtDt|` for `(H4)` data, uniform in `M, N, NT`. -/
theorem q1ExtDt_entropy_le_of_h4 {T P LP : ℝ} {K u₀ du₀ : ℝ → ℝ} {M N NT : ℕ}
    (hK : IsKernelH2 K) (h3 : IsPeriodicParamsH3 P M)
    (h4 : IsPeriodicInitialDataH4 P LP u₀ du₀) (hMN : M ≤ N) (hT : 0 < T) (hNT : 0 < NT)
    (hcflT : SatisfiesCFLTime T P LP K u₀ NT) (hcflR : SatisfiesCFLRatio T P LP K u₀ N NT)
    {u : Fin (NT + 1) → ZMod (2 * N) → ℝ} (hu_sol : IsSchemeSolution T P LP K u₀ M N NT u)
    (hu_linf : ∀ n i, |u n i| ≤ linftyAlpha P LP T K u₀) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ x in Ico (-P) P, entropyF |q1ExtDt P T N NT u x t| ≤
      4 * max 1 (5 * linftyAlpha P LP T K u₀ * l1NormReal K) *
          ((∫ x in Ico (-P) P, entropyF (du₀ x + LP)) +
            discreteEntropyZeta T LP K * periodicTV P u₀) +
        8 * P * LP * entropyF (max 1 (5 * linftyAlpha P LP T K u₀ * l1NormReal K)) := by
  obtain ⟨hP, hM⟩ := (isPeriodicParamsH3_iff P M).1 h3
  have hN : 0 < N := lt_of_lt_of_le hM hMN
  have : NeZero (2 * N) := ⟨by omega⟩
  obtain ⟨hgrad, htv⟩ := schemeSolution_properties_of_linfty hK h3 h4 hMN hT hNT hcflT hcflR
    hu_sol hu_linf
  have h_traj : ∀ n : Fin (NT + 1), discreteGradientEntropy (P := P) LP (u n) ≤
      (∫ x in Ico (-P) P, entropyF (du₀ x + LP)) +
        discreteEntropyZeta T LP K * periodicTV P u₀ := fun n ↦ by
    have htr := discrete_entropy_trajectory_le hK hP hM hMN hT hNT h4.LP_nonneg hcflR hu_sol
      hu_linf hgrad htv n
    have hic : discreteGradientEntropy (P := P) LP (u 0) ≤
        ∫ x in Ico (-P) P, entropyF (du₀ x + LP) := by
      rw [((isSchemeSolution_iff T P LP K u₀ M N NT u).1 hu_sol).1, discreteGradientEntropy_eq_sum]
      exact sum_dx_entropyF_schemeIC_le_integral h4 hN
    linarith
  exact q1ExtDt_entropy_le_of_step hK.integrable hP hM hMN hT hNT h4.LP_nonneg hu_sol hu_linf
    hgrad h_traj ht

private lemma one_le_log_one_add_exp_two : 1 ≤ Real.log (1 + Real.exp 2) := by
  have hle : Real.exp 1 ≤ 1 + Real.exp 2 := by
    have := Real.exp_le_exp.2 (by norm_num : (1 : ℝ) ≤ 2); linarith
  have := Real.log_le_log (Real.exp_pos 1) hle
  rwa [Real.log_exp] at this

private lemma q1ExtDx_integrableOn {P T : ℝ} (_hP : 0 < P) (N NT : ℕ)
    (u : Fin (NT + 1) → ZMod (2 * N) → ℝ) (t : ℝ) :
    IntegrableOn (fun x ↦ q1ExtDx P T N NT u x t) (Ico (-P) P) volume := by
  have hmeas : Measurable (fun x ↦ q1ExtDx P T N NT u x t) :=
    (measurable_q1ExtDx P T N NT u).comp (measurable_id.prodMk measurable_const)
  by_cases h : 0 < P ∧ 0 < T ∧ 0 < N ∧ 0 < NT
  · have : NeZero (2 * N) := ⟨by omega⟩
    let S : Finset (Fin (NT + 1) × ZMod (2 * N)) := Finset.univ
    let f : Fin (NT + 1) × ZMod (2 * N) → ℝ := fun p ↦ |discreteGrad P N (u p.1) p.2|
    set M₀ : ℝ := S.sup' ⟨(0, 0), Finset.mem_univ _⟩ f
    have hM₀ : 0 ≤ M₀ := (abs_nonneg _).trans (Finset.le_sup' f (Finset.mem_univ (0, 0)))
    exact l1Norm_q1Ext_bound (P := P) hmeas fun x ↦
      abs_q1ExtDx_le P T N NT u hM₀ (fun n i ↦ Finset.le_sup' f (Finset.mem_univ (n, i))) x t
  · exact l1Norm_q1Ext_bound (P := P) hmeas fun x ↦ by
      rw [q1ExtDx_def, dite_eq_right h, abs_zero]

private lemma q1ExtDt_integrableOn {P T : ℝ} (_hP : 0 < P) (N NT : ℕ)
    (u : Fin (NT + 1) → ZMod (2 * N) → ℝ) (t : ℝ) :
    IntegrableOn (fun x ↦ q1ExtDt P T N NT u x t) (Ico (-P) P) volume := by
  have hmeas : Measurable (fun x ↦ q1ExtDt P T N NT u x t) :=
    (measurable_q1ExtDt P T N NT u).comp (measurable_id.prodMk measurable_const)
  by_cases h : 0 < P ∧ 0 < T ∧ 0 < N ∧ 0 < NT
  · have : NeZero (2 * N) := ⟨by omega⟩
    let S : Finset (Fin NT × ZMod (2 * N)) := Finset.univ
    let f : Fin NT × ZMod (2 * N) → ℝ := fun p ↦ |discreteTimeSlope T N NT u p.1.1 p.2|
    have hne : S.Nonempty := ⟨(⟨0, h.2.2.2⟩, 0), Finset.mem_univ _⟩
    set M₀ : ℝ := S.sup' hne f
    have hM₀ : 0 ≤ M₀ :=
      (abs_nonneg _).trans (Finset.le_sup' f (Finset.mem_univ (⟨0, h.2.2.2⟩, 0)))
    exact l1Norm_q1Ext_bound (P := P) hmeas fun x ↦
      abs_q1ExtDt_le P T N NT u hM₀ (fun n i ↦ Finset.le_sup' f (Finset.mem_univ (n, i))) x t
  · exact l1Norm_q1Ext_bound (P := P) hmeas fun x ↦ by
      rw [q1ExtDt_def, ite_eq_right_iff.mpr fun hc ↦ (h hc).elim, abs_zero]

private lemma entropyF_q1ExtDx_integrableOn {P T LP : ℝ} (hP : 0 < P) (N NT : ℕ)
    (u : Fin (NT + 1) → ZMod (2 * N) → ℝ) (t : ℝ) :
    IntegrableOn (fun x ↦ entropyF (q1ExtDx P T N NT u x t + LP)) (Ico (-P) P) volume := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : -P ≤ P)).1
    (intervalIntegrable_entropyF_q1ExtDx (P := P) (T := T) (LP := LP) N NT u t (-P) P)
  dsimp only [IntegrableOn] at hi ⊢
  rwa [Measure.restrict_congr_set Ico_ae_eq_Ioc]

private lemma entropyF_abs_q1ExtDt_integrableOn {P T : ℝ} (hP : 0 < P) (N NT : ℕ)
    (u : Fin (NT + 1) → ZMod (2 * N) → ℝ) (t : ℝ) :
    IntegrableOn (fun x ↦ entropyF |q1ExtDt P T N NT u x t|) (Ico (-P) P) volume := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : -P ≤ P)).1
    (intervalIntegrable_entropyF_abs_q1ExtDt (P := P) (T := T) N NT u t (-P) P)
  dsimp only [IntegrableOn] at hi ⊢
  rwa [Measure.restrict_congr_set Ico_ae_eq_Ioc]

/-- `(M, N, NT)`-uniform `L log L(I_P)` bound for `q1ExtDx` under `(H4)`. -/
noncomputable def h4GEBoundDx (P LP T : ℝ) (K u₀ du₀ : ℝ → ℝ) : ℝ :=
  let Cdx := (∫ x in Ico (-P) P, entropyF (du₀ x + LP)) +
    discreteEntropyZeta T LP K * periodicTV P u₀
  let L1dx := 2 * periodicTV P u₀ * Real.exp (10 * LP * T * l1NormReal K)
  let cLP := LP * (1 + 2 * P * Real.log (1 + Real.exp 2) + 2 * P * (Real.exp 1)⁻¹)
  1 + (L1dx + 2 * P * LP + Cdx) * Real.log (1 + Real.exp 2) + cLP

theorem h4GEBoundDx_def (P LP T : ℝ) (K u₀ du₀ : ℝ → ℝ) :
    h4GEBoundDx P LP T K u₀ du₀ =
      let Cdx := (∫ x in Ico (-P) P, entropyF (du₀ x + LP)) +
        discreteEntropyZeta T LP K * periodicTV P u₀
      let L1dx := 2 * periodicTV P u₀ * Real.exp (10 * LP * T * l1NormReal K)
      let cLP := LP * (1 + 2 * P * Real.log (1 + Real.exp 2) + 2 * P * (Real.exp 1)⁻¹)
      1 + (L1dx + 2 * P * LP + Cdx) * Real.log (1 + Real.exp 2) + cLP := by rfl

theorem h4GEBoundDx_nonneg {P LP T : ℝ} (hP : 0 ≤ P) (hLP : 0 ≤ LP) (hT : 0 ≤ T)
    (K u₀ du₀ : ℝ → ℝ) : 0 ≤ h4GEBoundDx P LP T K u₀ du₀ := by
  rw [h4GEBoundDx_def]
  have hCdx : 0 ≤ (∫ x in Ico (-P) P, entropyF (du₀ x + LP)) +
      discreteEntropyZeta T LP K * periodicTV P u₀ :=
    add_nonneg (setIntegral_nonneg measurableSet_Ico fun _ _ ↦ entropyF_nonneg _)
      (mul_nonneg (discreteEntropyZeta_nonneg hT hLP K) (periodicTV_nonneg P u₀))
  have hL1 : 0 ≤ 2 * periodicTV P u₀ * Real.exp (10 * LP * T * l1NormReal K) :=
    mul_nonneg (mul_nonneg zero_le_two (periodicTV_nonneg P u₀)) (Real.exp_pos _).le
  have hlog : 0 ≤ Real.log (1 + Real.exp 2) := Real.log_nonneg (by linarith [Real.exp_pos 2])
  have heinv : 0 ≤ (Real.exp 1)⁻¹ := inv_nonneg.2 (Real.exp_pos 1).le
  positivity

/-- `(M, N, NT)`-uniform `L log L(I_P)` bound for `q1ExtDt` under `(H4)`. -/
noncomputable def h4GEBoundDt (P LP T : ℝ) (K u₀ du₀ : ℝ → ℝ) : ℝ :=
  let Cdx := (∫ x in Ico (-P) P, entropyF (du₀ x + LP)) +
    discreteEntropyZeta T LP K * periodicTV P u₀
  let Λ := max 1 (5 * linftyAlpha P LP T K u₀ * l1NormReal K)
  let Cdt := 4 * Λ * Cdx + 8 * P * LP * entropyF Λ
  let L1dt := 10 * linftyAlpha P LP T K u₀ * l1NormReal K *
    (2 * P * LP + periodicTV P u₀ * Real.exp (10 * LP * T * l1NormReal K))
  1 + (L1dt + Cdt) * Real.log (1 + Real.exp 2)

theorem h4GEBoundDt_def (P LP T : ℝ) (K u₀ du₀ : ℝ → ℝ) :
    h4GEBoundDt P LP T K u₀ du₀ =
      let Cdx := (∫ x in Ico (-P) P, entropyF (du₀ x + LP)) +
        discreteEntropyZeta T LP K * periodicTV P u₀
      let Λ := max 1 (5 * linftyAlpha P LP T K u₀ * l1NormReal K)
      let Cdt := 4 * Λ * Cdx + 8 * P * LP * entropyF Λ
      let L1dt := 10 * linftyAlpha P LP T K u₀ * l1NormReal K *
        (2 * P * LP + periodicTV P u₀ * Real.exp (10 * LP * T * l1NormReal K))
      1 + (L1dt + Cdt) * Real.log (1 + Real.exp 2) := by rfl

theorem h4GEBoundDt_nonneg {P LP T : ℝ} (hP : 0 ≤ P) (hLP : 0 ≤ LP) (hT : 0 ≤ T)
    (K u₀ du₀ : ℝ → ℝ) : 0 ≤ h4GEBoundDt P LP T K u₀ du₀ := by
  rw [h4GEBoundDt_def]
  set Cdx := (∫ x in Ico (-P) P, entropyF (du₀ x + LP)) +
    discreteEntropyZeta T LP K * periodicTV P u₀
  have hCdx : 0 ≤ Cdx :=
    add_nonneg (setIntegral_nonneg measurableSet_Ico fun _ _ ↦ entropyF_nonneg _)
      (mul_nonneg (discreteEntropyZeta_nonneg hT hLP K) (periodicTV_nonneg P u₀))
  have hΛ : 0 ≤ max 1 (5 * linftyAlpha P LP T K u₀ * l1NormReal K) := by positivity
  have hCdt : 0 ≤ 4 * max 1 (5 * linftyAlpha P LP T K u₀ * l1NormReal K) * Cdx +
      8 * P * LP * entropyF (max 1 (5 * linftyAlpha P LP T K u₀ * l1NormReal K)) :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hΛ) hCdx)
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hP) hLP) (entropyF_nonneg _))
  have hL1dt : 0 ≤ 10 * linftyAlpha P LP T K u₀ * l1NormReal K *
      (2 * P * LP + periodicTV P u₀ * Real.exp (10 * LP * T * l1NormReal K)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (linftyAlpha_nonneg P LP T K u₀))
      (l1NormReal_nonneg K))
      (add_nonneg (mul_nonneg (mul_nonneg zero_le_two hP) hLP)
        (mul_nonneg (periodicTV_nonneg P u₀) (Real.exp_pos _).le))
  have hlog : 0 ≤ Real.log (1 + Real.exp 2) := Real.log_nonneg (by linarith [Real.exp_pos 2])
  positivity

/-- `(M, N, NT)`-uniform `L^∞(0, T; L log L(I_P))` and modulus constant for `(H4)` initial data. -/
noncomputable def h4GEBoundC (P LP T : ℝ) (K u₀ du₀ : ℝ → ℝ) : ℝ :=
  max (max (h4GEBoundDx P LP T K u₀ du₀ + h4GEBoundDt P LP T K u₀ du₀)
    (linftyAlpha P LP T K u₀ / (6 * P))) 1

theorem h4GEBoundC_def (P LP T : ℝ) (K u₀ du₀ : ℝ → ℝ) :
    h4GEBoundC P LP T K u₀ du₀ =
      max (max (h4GEBoundDx P LP T K u₀ du₀ + h4GEBoundDt P LP T K u₀ du₀)
        (linftyAlpha P LP T K u₀ / (6 * P))) 1 := by rfl

theorem h4GEBoundC_pos (P LP T : ℝ) (K u₀ du₀ : ℝ → ℝ) :
    0 < h4GEBoundC P LP T K u₀ du₀ := lt_max_of_lt_right zero_lt_one

/-- Uniform-in-`(M, N, NT)` slicewise `L¹ + entropyF` bounds for `q1ExtDx + LP` and `q1ExtDt`
under `(H4)`, directly matching the hypotheses of `exists_subseq_weak_l1_compactness`. -/
theorem q1Ext_abs_add_entropyF_bounds_of_h4 {T P LP : ℝ} {K u₀ du₀ : ℝ → ℝ} {M N NT : ℕ}
    (hK : IsKernelH2 K) (h3 : IsPeriodicParamsH3 P M)
    (h4 : IsPeriodicInitialDataH4 P LP u₀ du₀) (hMN : M ≤ N) (hT : 0 < T) (hNT : 0 < NT)
    (hcflT : SatisfiesCFLTime T P LP K u₀ NT) (hcflR : SatisfiesCFLRatio T P LP K u₀ N NT)
    {u : Fin (NT + 1) → ZMod (2 * N) → ℝ} (hu_sol : IsSchemeSolution T P LP K u₀ M N NT u)
    (hu_linf : ∀ n i, |u n i| ≤ linftyAlpha P LP T K u₀) {t : ℝ} (ht : t ∈ Icc 0 T) :
    let Cdx := (∫ x in Ico (-P) P, entropyF (du₀ x + LP)) +
      discreteEntropyZeta T LP K * periodicTV P u₀
    let Λ := max 1 (5 * linftyAlpha P LP T K u₀ * l1NormReal K)
    let Cdt := 4 * Λ * Cdx + 8 * P * LP * entropyF Λ
    let L1dx := 2 * periodicTV P u₀ * Real.exp (10 * LP * T * l1NormReal K)
    let L1dt := 10 * linftyAlpha P LP T K u₀ * l1NormReal K *
      (2 * P * LP + periodicTV P u₀ * Real.exp (10 * LP * T * l1NormReal K))
    (IntegrableOn (fun x ↦ q1ExtDx P T N NT u x t + LP) (Ico (-P) P) volume ∧
      IntegrableOn (fun x ↦ entropyF |q1ExtDx P T N NT u x t + LP|) (Ico (-P) P) volume ∧
      (∫ x in Ico (-P) P, |q1ExtDx P T N NT u x t + LP|) +
        (∫ x in Ico (-P) P, entropyF |q1ExtDx P T N NT u x t + LP|) ≤
          L1dx + 2 * P * LP + Cdx) ∧
    (IntegrableOn (fun x ↦ q1ExtDt P T N NT u x t) (Ico (-P) P) volume ∧
      IntegrableOn (fun x ↦ entropyF |q1ExtDt P T N NT u x t|) (Ico (-P) P) volume ∧
      (∫ x in Ico (-P) P, |q1ExtDt P T N NT u x t|) +
        (∫ x in Ico (-P) P, entropyF |q1ExtDt P T N NT u x t|) ≤ L1dt + Cdt) := by
  obtain ⟨hP, _⟩ := (isPeriodicParamsH3_iff P M).1 h3
  have hLP := h4.LP_nonneg
  obtain ⟨hgrad, _⟩ := schemeSolution_properties_of_linfty hK h3 h4 hMN hT hNT hcflT hcflR
    hu_sol hu_linf
  have hdx_int := q1ExtDx_integrableOn (T := T) hP N NT u t
  have hdt_int := q1ExtDt_integrableOn (T := T) hP N NT u t
  have hdx_ent_int := entropyF_q1ExtDx_integrableOn (T := T) (LP := LP) hP N NT u t
  have hdt_ent_int := entropyF_abs_q1ExtDt_integrableOn (T := T) hP N NT u t
  have hdx_nn : ∀ x, |q1ExtDx P T N NT u x t + LP| = q1ExtDx P T N NT u x t + LP := fun x ↦
    abs_of_nonneg (q1ExtDx_add_LP_nonneg P T LP N NT u hLP hgrad x t)
  have hdx_ent_eq : (fun x ↦ entropyF |q1ExtDx P T N NT u x t + LP|) =
      fun x ↦ entropyF (q1ExtDx P T N NT u x t + LP) := funext fun x ↦ by rw [hdx_nn x]
  have hLP_int : IntegrableOn (fun _ : ℝ ↦ LP) (Ico (-P) P) volume :=
    integrableOn_const (by simp [Real.volume_Ico])
  have hLP_val : ∫ _ in Ico (-P) P, LP = 2 * P * LP := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ico,
      ENNReal.toReal_ofReal (by linarith)]; ring
  have hdx_l1_add : ∫ x in Ico (-P) P, |q1ExtDx P T N NT u x t + LP| ≤
      2 * periodicTV P u₀ * Real.exp (10 * LP * T * l1NormReal K) + 2 * P * LP := by
    calc ∫ x in Ico (-P) P, |q1ExtDx P T N NT u x t + LP|
        ≤ ∫ x in Ico (-P) P, (|q1ExtDx P T N NT u x t| + LP) :=
          setIntegral_mono (hdx_int.add hLP_int).abs (hdx_int.abs.add hLP_int) fun x ↦ by
            simpa [abs_of_nonneg hLP] using abs_add_le (q1ExtDx P T N NT u x t) LP
      _ = (∫ x in Ico (-P) P, |q1ExtDx P T N NT u x t|) + 2 * P * LP := by
          rw [integral_add hdx_int.abs hLP_int, hLP_val]
      _ ≤ _ := by
          linarith [q1ExtDx_l1_bound_of_h4 hK h3 h4 hMN hT hNT hcflT hcflR hu_sol hu_linf ht]
  have hdx_ent_bd := q1ExtDx_entropy_le_of_h4 hK h3 h4 hMN hT hNT hcflT hcflR hu_sol hu_linf ht
  have hdt_l1_bd := q1ExtDt_l1_bound_of_h4 hK h3 h4 hMN hT hNT hcflT hcflR hu_sol hu_linf ht
  have hdt_ent_bd := q1ExtDt_entropy_le_of_h4 hK h3 h4 hMN hT hNT hcflT hcflR hu_sol hu_linf ht
  rw [hdx_ent_eq]
  exact ⟨⟨hdx_int.add hLP_int, hdx_ent_int, by linarith⟩,
    ⟨hdt_int, hdt_ent_int, by linarith⟩⟩

/-- General `(H4)` `L log L(I_P)` bound on `q1ExtDx` and `q1ExtDt` for all `t ∈ [0, T]`,
independent of `M, N, NT`. -/
theorem prop_unif_of_h4 {T P LP : ℝ} {K u₀ du₀ : ℝ → ℝ} {M N NT : ℕ}
    (hK : IsKernelH2 K) (h3 : IsPeriodicParamsH3 P M)
    (h4 : IsPeriodicInitialDataH4 P LP u₀ du₀) (hMN : M ≤ N) (hT : 0 < T) (hNT : 0 < NT)
    (hcflT : SatisfiesCFLTime T P LP K u₀ NT) (hcflR : SatisfiesCFLRatio T P LP K u₀ N NT)
    {u : Fin (NT + 1) → ZMod (2 * N) → ℝ} (hu_sol : IsSchemeSolution T P LP K u₀ M N NT u)
    (hu_linf : ∀ n i, |u n i| ≤ linftyAlpha P LP T K u₀) {t : ℝ} (ht : t ∈ Icc 0 T) :
    MemLlogL (fun x ↦ q1ExtDx P T N NT u x t) (volume.restrict (Ico (-P) P)) ∧
    MemLlogL (fun x ↦ q1ExtDt P T N NT u x t) (volume.restrict (Ico (-P) P)) ∧
    llogLNorm (fun x ↦ q1ExtDx P T N NT u x t) (volume.restrict (Ico (-P) P)) ≤
      h4GEBoundDx P LP T K u₀ du₀ ∧
    llogLNorm (fun x ↦ q1ExtDt P T N NT u x t) (volume.restrict (Ico (-P) P)) ≤
      h4GEBoundDt P LP T K u₀ du₀ ∧
    llogLNorm (fun x ↦ q1ExtDx P T N NT u x t) (volume.restrict (Ico (-P) P)) +
      llogLNorm (fun x ↦ q1ExtDt P T N NT u x t) (volume.restrict (Ico (-P) P)) ≤
        h4GEBoundC P LP T K u₀ du₀ := by
  obtain ⟨hP, _⟩ := (isPeriodicParamsH3_iff P M).1 h3
  have hLP := h4.LP_nonneg
  obtain ⟨hgrad, _⟩ := schemeSolution_properties_of_linfty hK h3 h4 hMN hT hNT hcflT hcflR
    hu_sol hu_linf
  let μP : Measure ℝ := volume.restrict (Ico (-P) P)
  have hdx_meas : AEStronglyMeasurable (fun x ↦ q1ExtDx P T N NT u x t) μP :=
    ((measurable_q1ExtDx P T N NT u).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hdt_meas : AEStronglyMeasurable (fun x ↦ q1ExtDt P T N NT u x t) μP :=
    ((measurable_q1ExtDt P T N NT u).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  obtain ⟨⟨hw_int, hw_ent_int, hw_sum_le⟩, ⟨hdt_int, hdt_ent_int, hv_sum_le⟩⟩ :=
    q1Ext_abs_add_entropyF_bounds_of_h4 hK h3 h4 hMN hT hNT hcflT hcflR hu_sol hu_linf ht
  let w : ℝ → ℝ := fun x ↦ q1ExtDx P T N NT u x t + LP
  have hw_nn : ∀ᵐ x ∂μP, 0 ≤ w x :=
    Eventually.of_forall fun x ↦ q1ExtDx_add_LP_nonneg P T LP N NT u hLP hgrad x t
  have hw_ent_int' : Integrable (fun x ↦ entropyF (w x)) μP := by
    have heq : (fun x ↦ entropyF (w x)) = fun x ↦ entropyF |q1ExtDx P T N NT u x t + LP| :=
      funext fun x ↦ congrArg entropyF
        (abs_of_nonneg (q1ExtDx_add_LP_nonneg P T LP N NT u hLP hgrad x t)).symm
    rwa [heq]
  have hw_mem : MemLlogL w μP := (integrable_entropyF_iff_memLlogL hw_int hw_nn).1 hw_ent_int'
  have hLP_mem : MemLlogL (fun _ : ℝ ↦ -LP) μP := memLlogL_const_Ico P (-LP)
  have hdx_eq : (fun x ↦ q1ExtDx P T N NT u x t) = w + (fun _ ↦ -LP) := by ext x; simp [w]
  have hdx_mem : MemLlogL (fun x ↦ q1ExtDx P T N NT u x t) μP := by
    rw [hdx_eq]
    exact memLlogL_iff.2 (MemOrlicz.add isYoungFunction_zygmundYoung
      (memLlogL_iff.1 hw_mem) (memLlogL_iff.1 hLP_mem))
  have hlog2_ge1 : 1 ≤ Real.log (1 + Real.exp 2) := one_le_log_one_add_exp_two
  have hlog2_nn : 0 ≤ Real.log (1 + Real.exp 2) := zero_le_one.trans hlog2_ge1
  have hw_int_nn : 0 ≤ ∫ x, w x ∂μP := integral_nonneg_of_ae hw_nn
  have hw_ent_nn : 0 ≤ ∫ x, entropyF (w x) ∂μP :=
    integral_nonneg_of_ae (Eventually.of_forall fun _ ↦ entropyF_nonneg _)
  have hw_sum_eq : (∫ x, w x ∂μP) + ∫ x, entropyF (w x) ∂μP =
      (∫ x in Ico (-P) P, |w x|) + ∫ x in Ico (-P) P, entropyF |w x| := by
    congr 1 <;> refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    · exact (abs_of_nonneg (q1ExtDx_add_LP_nonneg P T LP N NT u hLP hgrad x t)).symm
    · exact congrArg entropyF
        (abs_of_nonneg (q1ExtDx_add_LP_nonneg P T LP N NT u hLP hgrad x t)).symm
  have hw_norm_le : llogLNorm w μP ≤
      1 + (∫ x, w x ∂μP) * Real.log (1 + Real.exp 2) + ∫ x, entropyF (w x) ∂μP :=
    llogLNorm_le_integral_entropyF hw_int hw_nn hw_ent_int'
  have hLP_norm_le : llogLNorm (fun _ : ℝ ↦ -LP) μP ≤
      LP * (1 + 2 * P * Real.log (1 + Real.exp 2) + 2 * P * (Real.exp 1)⁻¹) := by
    rw [show (fun _ : ℝ ↦ -LP) = (-LP) • (fun _ : ℝ ↦ (1 : ℝ)) from funext fun _ ↦ by simp,
      llogLNorm_const_smul, abs_neg, abs_of_nonneg hLP]
    exact mul_le_mul_of_nonneg_left (llogLNorm_const_one_Ico_le hP.le) hLP
  have hdx_norm_le : llogLNorm (fun x ↦ q1ExtDx P T N NT u x t) μP ≤
      h4GEBoundDx P LP T K u₀ du₀ := by
    have htri := llogLNorm_add_le hw_mem hLP_mem
    rw [← hdx_eq] at htri
    have hcomb : (∫ x, w x ∂μP) * Real.log (1 + Real.exp 2) + ∫ x, entropyF (w x) ∂μP ≤
        ((∫ x, w x ∂μP) + ∫ x, entropyF (w x) ∂μP) * Real.log (1 + Real.exp 2) := by
      nlinarith [hw_ent_nn, hlog2_ge1]
    have hsum_le' : (∫ x, w x ∂μP) + ∫ x, entropyF (w x) ∂μP ≤
        (2 * periodicTV P u₀ * Real.exp (10 * LP * T * l1NormReal K) + 2 * P * LP +
          ((∫ x in Ico (-P) P, entropyF (du₀ x + LP)) +
            discreteEntropyZeta T LP K * periodicTV P u₀)) := by
      rw [hw_sum_eq]; linarith
    have hmul_log := mul_le_mul_of_nonneg_right hsum_le' hlog2_nn
    rw [h4GEBoundDx_def]
    linarith
  let v : ℝ → ℝ := fun x ↦ |q1ExtDt P T N NT u x t|
  have hv_nn : ∀ᵐ x ∂μP, 0 ≤ v x := Eventually.of_forall fun _ ↦ abs_nonneg _
  have hv_mem : MemLlogL v μP :=
    (integrable_entropyF_iff_memLlogL hdt_int.abs hv_nn).1 hdt_ent_int
  have hdt_mem : MemLlogL (fun x ↦ q1ExtDt P T N NT u x t) μP :=
    memLlogL_of_abs hdt_meas hv_mem
  have hv_int_nn : 0 ≤ ∫ x, v x ∂μP := integral_nonneg_of_ae hv_nn
  have hv_ent_nn : 0 ≤ ∫ x, entropyF (v x) ∂μP :=
    integral_nonneg_of_ae (Eventually.of_forall fun _ ↦ entropyF_nonneg _)
  have hdt_norm_le : llogLNorm (fun x ↦ q1ExtDt P T N NT u x t) μP ≤
      h4GEBoundDt P LP T K u₀ du₀ := by
    rw [← llogLNorm_abs]
    have hv_norm := llogLNorm_le_integral_entropyF hdt_int.abs hv_nn hdt_ent_int
    have hcomb : (∫ x, v x ∂μP) * Real.log (1 + Real.exp 2) + ∫ x, entropyF (v x) ∂μP ≤
        ((∫ x, v x ∂μP) + ∫ x, entropyF (v x) ∂μP) * Real.log (1 + Real.exp 2) := by
      nlinarith [hv_ent_nn, hlog2_ge1]
    have hmul_log := mul_le_mul_of_nonneg_right hv_sum_le hlog2_nn
    rw [h4GEBoundDt_def]
    change llogLNorm v μP ≤ _
    linarith
  refine ⟨hdx_mem, hdt_mem, hdx_norm_le, hdt_norm_le, ?_⟩
  rw [h4GEBoundC_def]
  exact (add_le_add hdx_norm_le hdt_norm_le).trans ((le_max_left _ _).trans (le_max_left _ _))

private lemma q1Ext_modulus_open_of_h4 {T P LP : ℝ} {K u₀ du₀ : ℝ → ℝ} {M N NT : ℕ}
    (hK : IsKernelH2 K) (h3 : IsPeriodicParamsH3 P M)
    (h4 : IsPeriodicInitialDataH4 P LP u₀ du₀) (hMN : M ≤ N) (hT : 0 < T) (hNT : 0 < NT)
    (hcflT : SatisfiesCFLTime T P LP K u₀ NT) (hcflR : SatisfiesCFLRatio T P LP K u₀ N NT)
    {u : Fin (NT + 1) → ZMod (2 * N) → ℝ} (hu_sol : IsSchemeSolution T P LP K u₀ M N NT u)
    (hu_linf : ∀ n i, |u n i| ≤ linftyAlpha P LP T K u₀)
    {x γ t h : ℝ} (hγ : 0 ≤ γ) (hh : 0 ≤ h) (ht0 : 0 < t) (hth : t + h < T) :
    |q1Ext P T N NT u (x + γ) (t + h) - q1Ext P T N NT u x t| ≤
      6 * h4GEBoundC P LP T K u₀ du₀ * (logModulus γ + logModulus h) := by
  obtain ⟨hP, hM⟩ := (isPeriodicParamsH3_iff P M).1 h3
  have hN : 0 < N := lt_of_lt_of_le hM hMN
  have hLP := h4.LP_nonneg
  by_cases hh_len : h ≤ 2 * P
  · have hCx_nn := h4GEBoundDx_nonneg hP.le hLP hT.le K u₀ du₀
    have hCt_nn := h4GEBoundDt_nonneg hP.le hLP hT.le K u₀ du₀
    have hC_sum : h4GEBoundDx P LP T K u₀ du₀ + h4GEBoundDt P LP T K u₀ du₀ ≤
        h4GEBoundC P LP T K u₀ du₀ := by
      rw [h4GEBoundC_def]; exact (le_max_left _ _).trans (le_max_left _ _)
    refine abs_sub_le_six_mul_logModulus_periodic_all_gamma hP
      (fun ξ s _ ↦ q1Ext_per hP hN u ξ s)
      (fun ξ s ↦ q1ExtDx_per hP hN u ξ s)
      (fun ξ s ↦ q1ExtDt_per hP hN u ξ s)
      (fun s hs p q hpq ↦ by
        rw [q1Ext_sub_eq_integral_q1ExtDx hP hT hN hNT u (Ioo_subset_Icc_self hs) p q,
          intervalIntegral.integral_of_le hpq, setIntegral_congr_set Ioc_ae_eq_Icc]
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun ξ ↦ q1ExtDx P T N NT u ξ s) (μ := volume.restrict (Icc p q)))
      (fun ξ t₁ ht₁ t₂ ht₂ hle ↦ by
        rw [q1Ext_sub_eq_integral_q1ExtDt hP hT hN hNT u ξ (Ioo_subset_Icc_self ht₁)
            (Ioo_subset_Icc_self ht₂),
          intervalIntegral.integral_of_le hle, setIntegral_congr_set Ioc_ae_eq_Icc]
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun s ↦ q1ExtDt P T N NT u ξ s) (μ := volume.restrict (Icc t₁ t₂)))
      ((measurable_q1ExtDt P T N NT u).aestronglyMeasurable.mono_measure
        (Measure.prod_mono le_rfl Measure.restrict_le_self))
      hCx_nn hCt_nn hC_sum
      (fun s hs ↦ by
        obtain ⟨hmx, _, hnx, _⟩ := prop_unif_of_h4 hK h3 h4 hMN hT hNT hcflT hcflR hu_sol
          hu_linf (Ioo_subset_Icc_self hs)
        exact ⟨hmx, hnx⟩)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ by
        obtain ⟨_, hmt, _, hnt, _⟩ := prop_unif_of_h4 hK h3 h4 hMN hT hNT hcflT hcflR hu_sol
          hu_linf (Ioo_subset_Icc_self hs)
        exact ⟨hmt, hnt⟩)
      hγ hh hh_len ht0 hth
  · have h2P_lt : 2 * P < h := not_le.1 hh_len
    have htri : |q1Ext P T N NT u (x + γ) (t + h) - q1Ext P T N NT u x t| ≤
        2 * linftyAlpha P LP T K u₀ := by
      have h1 := abs_q1Ext_le P T N NT u hu_linf (x + γ) (t + h)
      have h2 := abs_q1Ext_le P T N NT u hu_linf x t
      linarith [abs_sub (q1Ext P T N NT u (x + γ) (t + h)) (q1Ext P T N NT u x t)]
    have hα_nn := linftyAlpha_nonneg P LP T K u₀
    have hdiv_le : linftyAlpha P LP T K u₀ / (6 * P) ≤ h4GEBoundC P LP T K u₀ du₀ := by
      rw [h4GEBoundC_def]; exact (le_max_right _ _).trans (le_max_left _ _)
    have h2α_le : 2 * linftyAlpha P LP T K u₀ ≤
        6 * (linftyAlpha P LP T K u₀ / (6 * P)) * logModulus h := by
      have hself : 2 * P ≤ logModulus h := h2P_lt.le.trans (self_le_logModulus hh)
      have hmul := mul_le_mul_of_nonneg_left hself
        (by positivity : 0 ≤ 6 * (linftyAlpha P LP T K u₀ / (6 * P)))
      have heq : 6 * (linftyAlpha P LP T K u₀ / (6 * P)) * (2 * P) =
          2 * linftyAlpha P LP T K u₀ := by
        field_simp [hP.ne']
      linarith
    have hlog_le : logModulus h ≤ logModulus γ + logModulus h :=
      le_add_of_nonneg_left (logModulus_nonneg γ)
    have hC_pos := h4GEBoundC_pos P LP T K u₀ du₀
    have h6_le : 6 * (linftyAlpha P LP T K u₀ / (6 * P)) * logModulus h ≤
        6 * h4GEBoundC P LP T K u₀ du₀ * (logModulus γ + logModulus h) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hdiv_le (by norm_num)) hlog_le
        (logModulus_nonneg h) (by positivity)
    linarith

/-- Uniform-in-`(M, N, NT)` closed-interval space-time modulus of continuity for `q1Ext` under
`(H4)`, valid for all `x : ℝ`, `γ ≥ 0`, `h ≥ 0`, and `0 ≤ t` with `t + h ≤ T`. -/
theorem q1Ext_modulus_of_h4 {T P LP : ℝ} {K u₀ du₀ : ℝ → ℝ} {M N NT : ℕ}
    (hK : IsKernelH2 K) (h3 : IsPeriodicParamsH3 P M)
    (h4 : IsPeriodicInitialDataH4 P LP u₀ du₀) (hMN : M ≤ N) (hT : 0 < T) (hNT : 0 < NT)
    (hcflT : SatisfiesCFLTime T P LP K u₀ NT) (hcflR : SatisfiesCFLRatio T P LP K u₀ N NT)
    {u : Fin (NT + 1) → ZMod (2 * N) → ℝ} (hu_sol : IsSchemeSolution T P LP K u₀ M N NT u)
    (hu_linf : ∀ n i, |u n i| ≤ linftyAlpha P LP T K u₀)
    {x γ t h : ℝ} (hγ : 0 ≤ γ) (hh : 0 ≤ h) (ht0 : 0 ≤ t) (hth : t + h ≤ T) :
    |q1Ext P T N NT u (x + γ) (t + h) - q1Ext P T N NT u x t| ≤
      6 * h4GEBoundC P LP T K u₀ du₀ * (logModulus γ + logModulus h) := by
  let ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 3)
  let tSeq : ℕ → ℝ := fun k ↦ (1 - ε k) * t + ε k * (T / 2)
  let hSeq : ℕ → ℝ := fun k ↦ (1 - ε k) * h
  have hε_tend : Tendsto ε atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2) |>.congr fun k ↦ by
      simp [ε, add_assoc]; norm_num
  have ht_tend : Tendsto tSeq atTop (𝓝 t) := by
    have ht1 : Tendsto (fun k ↦ (1 - ε k) * t) atTop (𝓝 ((1 - 0) * t)) :=
      (tendsto_const_nhds.sub hε_tend).mul_const t
    have ht2 : Tendsto (fun k ↦ ε k * (T / 2)) atTop (𝓝 (0 * (T / 2))) :=
      hε_tend.mul_const (T / 2)
    simpa [tSeq] using ht1.add ht2
  have hh_tend : Tendsto hSeq atTop (𝓝 h) := by
    have ht1 : Tendsto (fun k ↦ (1 - ε k) * h) atTop (𝓝 ((1 - 0) * h)) :=
      (tendsto_const_nhds.sub hε_tend).mul_const h
    simpa [hSeq] using ht1
  have hbd : ∀ k : ℕ, |q1Ext P T N NT u (x + γ) (tSeq k + hSeq k) -
      q1Ext P T N NT u x (tSeq k)| ≤
      6 * h4GEBoundC P LP T K u₀ du₀ * (logModulus γ + logModulus (hSeq k)) := fun k ↦ by
    have hε_pos : 0 < ε k := one_div_pos.2 (by positivity)
    have hε_lt1 : ε k < 1 := (one_div_lt (by positivity) zero_lt_one).2 (by linarith)
    have htSeq0 : 0 < tSeq k :=
      add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hε_lt1.le) ht0) (by positivity)
    have hthSeq : tSeq k + hSeq k < T := by
      have h1 : tSeq k + hSeq k = (1 - ε k) * (t + h) + ε k * (T / 2) := by
        dsimp only [tSeq, hSeq]; ring
      have h2 : (1 - ε k) * (t + h) ≤ (1 - ε k) * T :=
        mul_le_mul_of_nonneg_left hth (sub_nonneg.2 hε_lt1.le)
      have h3 : ε k * (T / 2) < ε k * T := by nlinarith
      linarith
    exact q1Ext_modulus_open_of_h4 hK h3 h4 hMN hT hNT hcflT hcflR hu_sol hu_linf
      hγ (mul_nonneg (sub_nonneg.2 hε_lt1.le) hh) htSeq0 hthSeq
  have hcont := continuous_q1Ext P T N NT u
  have hlhs : Tendsto (fun k ↦ |q1Ext P T N NT u (x + γ) (tSeq k + hSeq k) -
      q1Ext P T N NT u x (tSeq k)|) atTop
      (𝓝 |q1Ext P T N NT u (x + γ) (t + h) - q1Ext P T N NT u x t|) :=
    (((hcont.comp (continuous_const.prodMk continuous_id)).tendsto (t + h)).comp
        (ht_tend.add hh_tend) |>.sub
      (((hcont.comp (continuous_const.prodMk continuous_id)).tendsto t).comp ht_tend)).abs
  have hrhs : Tendsto (fun k ↦ 6 * h4GEBoundC P LP T K u₀ du₀ *
      (logModulus γ + logModulus (hSeq k))) atTop
      (𝓝 (6 * h4GEBoundC P LP T K u₀ du₀ * (logModulus γ + logModulus h))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.add ((continuous_logModulus.tendsto h).comp hh_tend))
  exact le_of_tendsto_of_tendsto' hlhs hrhs hbd

/-- Signed two-point space-time modulus of continuity for `q1Ext` under `(H4)`:
`|q1Ext x₂ t₂ - q1Ext x₁ t₁| ≤ 6 * h4GEBoundC * (logModulus |x₂ - x₁| + logModulus |t₂ - t₁|)`
for all `x₁, x₂ ∈ ℝ` and `t₁, t₂ ∈ [0, T]`. -/
theorem q1Ext_modulus_signed_of_h4 {T P LP : ℝ} {K u₀ du₀ : ℝ → ℝ} {M N NT : ℕ}
    (hK : IsKernelH2 K) (h3 : IsPeriodicParamsH3 P M)
    (h4 : IsPeriodicInitialDataH4 P LP u₀ du₀) (hMN : M ≤ N) (hT : 0 < T) (hNT : 0 < NT)
    (hcflT : SatisfiesCFLTime T P LP K u₀ NT) (hcflR : SatisfiesCFLRatio T P LP K u₀ N NT)
    {u : Fin (NT + 1) → ZMod (2 * N) → ℝ} (hu_sol : IsSchemeSolution T P LP K u₀ M N NT u)
    (hu_linf : ∀ n i, |u n i| ≤ linftyAlpha P LP T K u₀)
    {x₁ x₂ t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) :
    |q1Ext P T N NT u x₂ t₂ - q1Ext P T N NT u x₁ t₁| ≤
      6 * h4GEBoundC P LP T K u₀ du₀ * (logModulus |x₂ - x₁| + logModulus |t₂ - t₁|) := by
  have hx_diff : |q1Ext P T N NT u x₂ t₂ - q1Ext P T N NT u x₁ t₂| ≤
      6 * h4GEBoundC P LP T K u₀ du₀ * logModulus |x₂ - x₁| := by
    rcases le_total x₁ x₂ with h12 | h21
    · have hmod := q1Ext_modulus_of_h4 hK h3 h4 hMN hT hNT hcflT hcflR hu_sol hu_linf
        (x := x₁) (γ := x₂ - x₁) (t := t₂) (h := 0) (sub_nonneg.2 h12) le_rfl ht₂.1
        (by linarith [ht₂.2])
      simpa [add_sub_cancel, add_zero, logModulus_zero, abs_of_nonneg (sub_nonneg.2 h12)] using hmod
    · have hmod := q1Ext_modulus_of_h4 hK h3 h4 hMN hT hNT hcflT hcflR hu_sol hu_linf
        (x := x₂) (γ := x₁ - x₂) (t := t₂) (h := 0) (sub_nonneg.2 h21) le_rfl ht₂.1
        (by linarith [ht₂.2])
      have hmod' : |q1Ext P T N NT u x₂ t₂ - q1Ext P T N NT u x₁ t₂| ≤
          6 * h4GEBoundC P LP T K u₀ du₀ * (logModulus (x₁ - x₂) + logModulus 0) := by
        rw [abs_sub_comm]
        simpa [add_sub_cancel, add_zero] using hmod
      simpa [logModulus_zero, abs_of_nonneg (sub_nonneg.2 h21), abs_sub_comm x₂ x₁] using hmod'
  have ht_diff : |q1Ext P T N NT u x₁ t₂ - q1Ext P T N NT u x₁ t₁| ≤
      6 * h4GEBoundC P LP T K u₀ du₀ * logModulus |t₂ - t₁| := by
    rcases le_total t₁ t₂ with h12 | h21
    · have hmod := q1Ext_modulus_of_h4 hK h3 h4 hMN hT hNT hcflT hcflR hu_sol hu_linf
        (x := x₁) (γ := 0) (t := t₁) (h := t₂ - t₁) le_rfl (sub_nonneg.2 h12) ht₁.1
        (by linarith [ht₂.2])
      simpa [add_zero, add_sub_cancel, logModulus_zero, zero_add,
        abs_of_nonneg (sub_nonneg.2 h12)] using hmod
    · have hmod := q1Ext_modulus_of_h4 hK h3 h4 hMN hT hNT hcflT hcflR hu_sol hu_linf
        (x := x₁) (γ := 0) (t := t₂) (h := t₁ - t₂) le_rfl (sub_nonneg.2 h21) ht₂.1
        (by linarith [ht₁.2])
      have hmod' : |q1Ext P T N NT u x₁ t₂ - q1Ext P T N NT u x₁ t₁| ≤
          6 * h4GEBoundC P LP T K u₀ du₀ * (logModulus 0 + logModulus (t₁ - t₂)) := by
        rw [abs_sub_comm]
        simpa [add_zero, add_sub_cancel] using hmod
      simpa [logModulus_zero, zero_add, abs_of_nonneg (sub_nonneg.2 h21),
        abs_sub_comm t₂ t₁] using hmod'
  have htri := abs_sub_le (q1Ext P T N NT u x₂ t₂) (q1Ext P T N NT u x₁ t₂) (q1Ext P T N NT u x₁ t₁)
  linarith [show 6 * h4GEBoundC P LP T K u₀ du₀ * (logModulus |x₂ - x₁| + logModulus |t₂ - t₁|) =
    6 * h4GEBoundC P LP T K u₀ du₀ * logModulus |x₂ - x₁| +
      6 * h4GEBoundC P LP T K u₀ du₀ * logModulus |t₂ - t₁| by ring]

end Papers.arxiv_2501_18428
