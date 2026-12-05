module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Ahlberg, Maria Deijfen, Tiffany Y.
   Y. Lo, "Gaussian and non-Gaussian fluctuations in mean field stable matchings",
   arXiv:2510.22701v2, https://arxiv.org/abs/2510.22701. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_22701.Defs
public import Papers.arxiv_2510_22701.ExpConcentration

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.CDF
import Papers.arxiv_2510_22701.StableMatching
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Weibull.Basic

/-!
# Exponential Memoryless Greedy Law and Weibull Greedy Bridge

Unconditional formalization of the Weibull$(d, \lambda)$ density and pseudo-dimension bridge,
the memoryless exponential greedy trajectory recursion (equations (1.10)–(1.11)), and the
Weibull$(d)$ power-pushforward greedy law bridge (equation (1.9)) under standard Lean axioms
(`arXiv:2510.22701v2`).

## Main declarations

* `Papers.arxiv_2510_22701.nullSingletonClass_weibullMeasure`,
  `Papers.arxiv_2510_22701.isNonnegProbDensity_weibullPDFReal`,
  `Papers.arxiv_2510_22701.costMeasure_weibullPDFReal_eq`,
  `Papers.arxiv_2510_22701.hasPseudoDim_weibullPDFReal`,
  `Papers.arxiv_2510_22701.map_rpow_expMeasure_one`: Weibull$(d, \lambda)$ density, atomless
  measure, pseudo-dimension $d$, and power-pushforward bridge from $\mathrm{Exp}(1)$.
* `Papers.arxiv_2510_22701.map_sortedMatchedCost_expMeasure_eq`: exact joint law of the
  exponential greedy matched edge costs $(Y_1, \dots, Y_n)$ as cumulative sums of independent
  increments $X_i \sim \mathrm{Exp}((n - i + 1)^2)$.
* `Papers.arxiv_2510_22701.sum_Icc_one_eq_sum_fin`,
  `Papers.arxiv_2510_22701.map_sortedMatchedCost_weibullMeasure_eq`,
  `Papers.arxiv_2510_22701.map_totalMatchingCost_weibullMeasure_eq`,
  `Papers.arxiv_2510_22701.identDistrib_totalMatchingCost_weibullMeasure`: joint law of the
  Weibull$(d)$ greedy matched edge costs $(\widetilde{Y}_1, \dots, \widetilde{Y}_n)$ and equality
  in distribution $C_{n,n}^{\mathrm{Wei}} \stackrel{d}{=} \sum_{k=1}^n \widetilde{Y}_k$.

## Source correspondence

Corresponds to `matching_rev_11092026.tex` (`arXiv:2510.22701v2`),
Subsection 1.3: equations `\label{YY}`, and `\label{Yk}`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_22701
open scoped Papers.arxiv_2510_22701

/-! ### Section 1: Weibull$(d, \lambda)$ Density, Measure, and Power Pushforward Bridge -/

/-- For any parameters $d, \lambda \in \mathbb{R}$, `weibullMeasure d lam` has no atoms
(`NullSingletonClass`). -/
theorem nullSingletonClass_weibullMeasure (d lam : ℝ) :
    NullSingletonClass (TauCeti.Probability.weibullMeasure d lam) := ⟨fun x ↦ by
  rw [TauCeti.Probability.weibullMeasure_def, withDensity_apply _ (measurableSet_singleton x),
    Measure.restrict_singleton', lintegral_zero_measure]⟩

/-- For shape $d > 0$ and scale $\lambda > 0$, `weibullPDFReal d lam` is a measurable non-negative
probability density supported on $[0, \infty)$. -/
theorem isNonnegProbDensity_weibullPDFReal {d lam : ℝ} (hd : 0 < d) (hlam : 0 < lam) :
    IsNonnegProbDensity (TauCeti.Probability.weibullPDFReal d lam) :=
  isNonnegProbDensity_iff.mpr
    ⟨TauCeti.Probability.measurable_weibullPDFReal d lam,
     TauCeti.Probability.weibullPDFReal_nonneg d lam,
     fun _ hx ↦ TauCeti.Probability.weibullPDFReal_of_nonpos hx.le d lam,
     TauCeti.Probability.integrable_weibullPDFReal d lam,
     TauCeti.Probability.integral_weibullPDFReal hd hlam⟩

/-- The edge-cost measure `costMeasure` associated with `weibullPDFReal d lam` coincides with
`weibullMeasure d lam`. -/
theorem costMeasure_weibullPDFReal_eq (d lam : ℝ) :
    costMeasure (TauCeti.Probability.weibullPDFReal d lam) =
      TauCeti.Probability.weibullMeasure d lam := by
  rw [costMeasure_def, TauCeti.Probability.weibullMeasure_def]
  congr 1; ext x
  exact (TauCeti.Probability.weibullPDF_eq_ofReal d lam x).symm

/-- Standard Weibull$(d)$ density (`lam = 1`) has pseudo-dimension $d > 0$. -/
theorem hasPseudoDim_weibullPDFReal {d : ℝ} (hd : 0 < d) :
    HasPseudoDim (TauCeti.Probability.weibullPDFReal d 1) d := by
  rw [hasPseudoDim_iff]
  refine ⟨hd, ?_⟩
  have hcont : ContinuousAt (fun x : ℝ ↦ Real.exp (-(x ^ d))) 0 := by
    have hrpow : ContinuousAt (fun x : ℝ ↦ x ^ d) 0 :=
      Real.continuousAt_rpow_const 0 d (Or.inr hd.le)
    exact Real.continuous_exp.continuousAt.comp hrpow.neg
  have hval : Real.exp (-((0 : ℝ) ^ d)) = 1 := by simp [Real.zero_rpow hd.ne']
  have htend : Tendsto (fun x : ℝ ↦ Real.exp (-(x ^ d))) (𝓝[>] 0) (𝓝 1) :=
    hval ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [TauCeti.Probability.weibullPDFReal_of_pos hd one_pos hx, div_one, div_one]
  have hpos : 0 < d * x ^ (d - 1) := mul_pos hd (Real.rpow_pos_of_pos hx _)
  exact (mul_div_cancel_left₀ (Real.exp (-(x ^ d))) hpos.ne').symm

/-- Pushing forward $\mathrm{Exp}(1)$ under $x \mapsto x^{1/d}$ ($d > 0$) yields
`weibullMeasure d 1`. -/
theorem map_rpow_expMeasure_one {d : ℝ} (hd : 0 < d) :
    (expMeasure 1).map (fun x : ℝ ↦ x ^ (1 / d)) = TauCeti.Probability.weibullMeasure d 1 := by
  have hexp : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hwei : IsProbabilityMeasure (TauCeti.Probability.weibullMeasure d 1) :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure hd one_pos
  have hm : Measurable (fun x : ℝ ↦ x ^ (1 / d)) := measurable_id.pow_const (1 / d)
  have hmap : IsProbabilityMeasure ((expMeasure 1).map (fun x : ℝ ↦ x ^ (1 / d))) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr hexp
  apply Measure.eq_of_cdf
  ext t
  rw [cdf_eq_real, map_measureReal_apply hm measurableSet_Iic,
    TauCeti.Probability.cdf_weibullMeasure_eq hd one_pos t]
  by_cases ht : t ≤ 0
  · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h ht)]
    have hzero : (expMeasure 1) ((fun x : ℝ ↦ x ^ (1 / d)) ⁻¹' Iic t) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with x hx hmem
      have hpos : 0 < x ^ (1 / d) := Real.rpow_pos_of_pos hx (1 / d)
      linarith [mem_Iic.mp hmem]
    rw [Measure.real, hzero, ENNReal.toReal_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (ht h)]
    have ht_pos : 0 < t := lt_of_not_ge ht
    have hae : ((fun x : ℝ ↦ x ^ (1 / d)) ⁻¹' Iic t : Set ℝ) =ᵐ[expMeasure 1] Iic (t ^ d) := by
      filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with x hx
      simp only [mem_preimage, mem_Iic]
      refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
      · calc x = (x ^ (1 / d)) ^ d := by
              rw [← Real.rpow_mul hx.le, one_div_mul_cancel hd.ne', Real.rpow_one]
          _ ≤ t ^ d := Real.rpow_le_rpow (Real.rpow_nonneg hx.le _) hle hd.le
      · calc x ^ (1 / d) ≤ (t ^ d) ^ (1 / d) := Real.rpow_le_rpow hx.le hle (one_div_pos.mpr hd).le
          _ = t := by rw [← Real.rpow_mul ht_pos.le, mul_one_div_cancel hd.ne', Real.rpow_one]
    have htd_nonneg : 0 ≤ t ^ d := Real.rpow_nonneg ht_pos.le d
    rw [measureReal_congr hae, ← cdf_eq_real, cdf_expMeasure_eq one_pos (t ^ d),
      ite_eq_left_iff.mpr fun h ↦ False.elim (h htd_nonneg), div_one, one_mul]

/-! ### Section 2: Exponential Memoryless Greedy Trajectory Law -/

private noncomputable def sortedVec (n : ℕ) (ω : Fin n × Fin n → ℝ) (k : Fin n) : ℝ :=
  sortedMatchedCost ω (k.1 + 1)

private lemma measurable_sortedVec (n : ℕ) : Measurable (sortedVec n) :=
  Measurable.of_eval fun k ↦ measurable_sortedMatchedCost (k.1 + 1)

private def expCumSum {n : ℕ} (z : ExpSample n) (k : Fin n) : ℝ :=
  ∑ i : Fin n, if i.1 ≤ k.1 then z i else 0

private lemma measurable_expCumSum (n : ℕ) : Measurable (expCumSum (n := n)) :=
  Measurable.of_eval fun k ↦ Finset.measurable_sum Finset.univ fun i _ ↦ by
    by_cases h : i.1 ≤ k.1
    · simpa [h] using measurable_pi_apply i
    · simp [h]

private def consAdd {n : ℕ} (x : ℝ) (y : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cons x (fun j ↦ x + y j)

private lemma measurable_consAdd (n : ℕ) :
    Measurable (fun p : ℝ × (Fin n → ℝ) ↦ consAdd p.1 p.2) := by
  refine Measurable.of_eval fun k ↦ ?_
  refine Fin.cases ?_ (fun j ↦ ?_) k
  · simpa [consAdd] using measurable_fst
  · have hm_j : Measurable (fun y : Fin n → ℝ ↦ y j) := measurable_pi_apply j
    change Measurable fun p : ℝ × (Fin n → ℝ) ↦ p.1 + p.2 j
    exact measurable_fst.add (hm_j.comp measurable_snd)

private lemma expMatchedCost_eq_expCumSum {n : ℕ} (ω' : ExpResampleSample n) (k : Fin n) :
    expMatchedCost (k.1 + 1) ω' = expCumSum ω'.1 k := by
  have hk2 := k.2
  have hmap : Finset.Icc 1 (k.1 + 1) =
      (Finset.range (k.1 + 1)).map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨m - 1, by omega, by omega⟩, fun ⟨_, _, _⟩ ↦ by omega⟩
  rw [expMatchedCost_def, expCumSum, hmap, Finset.sum_map, ← Finset.sum_filter]; symm
  refine Finset.sum_bij (fun i _ ↦ i.1)
    (fun i hi ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hi).2; omega))
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun j hj ↦ ⟨⟨j, by have := Finset.mem_range.mp hj; omega⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by dsimp only; have := Finset.mem_range.mp hj; omega⟩, rfl⟩)
    fun i hi ↦ ?_
  have hik : i.1 ≤ k.1 := (Finset.mem_filter.mp hi).2
  have h1 : 1 ≤ i.1 + 1 ∧ i.1 + 1 ≤ n := ⟨by omega, by omega⟩
  simp [expStep_def, h1]

private lemma map_expResample_eq_map_expIncrement (n : ℕ) :
    (expResampleMeasure n).map (fun ω' (k : Fin n) ↦ expMatchedCost (k.1 + 1) ω') =
      (expIncrementMeasure n).map expCumSum := by
  have hmp : MeasurePreserving Prod.fst (expResampleMeasure n) (expIncrementMeasure n) := by
    rw [expResampleMeasure_def]; exact measurePreserving_fst
  rw [show (fun ω' : ExpResampleSample n ↦ fun k : Fin n ↦ expMatchedCost (k.1 + 1) ω') =
      expCumSum ∘ Prod.fst from funext fun ω' ↦ funext (expMatchedCost_eq_expCumSum ω'),
    ← Measure.map_map (measurable_expCumSum n) hmp.measurable, hmp.map_eq]

private lemma map_expIncrement_succ (n : ℕ) :
    (expIncrementMeasure (n + 1)).map expCumSum =
      ((expMeasure (((n + 1 : ℕ) : ℝ) ^ 2)).prod
        ((expIncrementMeasure n).map expCumSum)).map (fun p ↦ consAdd p.1 p.2) := by
  let μ : Fin (n + 1) → Measure ℝ := fun i ↦ expMeasure ((((n + 1 : ℕ) : ℝ) - (i.1 : ℝ)) ^ 2)
  have hprob : ∀ i : Fin (n + 1), IsProbabilityMeasure (μ i) := fun i ↦
    isProbabilityMeasure_expMeasure (by have := Nat.cast_lt (α := ℝ).mpr i.2; positivity)
  have hmp := measurePreserving_piFinSuccAbove μ 0
  have htail : (Measure.pi fun j : Fin n ↦ μ (Fin.succAbove 0 j)) = expIncrementMeasure n := by
    rw [expIncrementMeasure_def]; congr 1; funext j
    simp only [μ, Fin.succAbove_zero, Fin.val_succ]; congr 1; push_cast; ring
  have hcum : expCumSum (n := n + 1) = (fun p : ℝ × (Fin n → ℝ) ↦ consAdd p.1 p.2) ∘
      Prod.map id expCumSum ∘ MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0 := by
    funext z; ext k; refine Fin.cases ?_ (fun j ↦ ?_) k
    · simp [expCumSum, consAdd, MeasurableEquiv.piFinSuccAbove]
    · simp [expCumSum, consAdd, MeasurableEquiv.piFinSuccAbove, Fin.tail, Fin.sum_univ_succ]
  have hm_prod : Measurable (Prod.map (id : ℝ → ℝ) (expCumSum (n := n))) :=
    measurable_id.prodMap (measurable_expCumSum n)
  rw [expIncrementMeasure_def, hcum,
    ← Measure.map_map (measurable_consAdd n)
      (hm_prod.comp (MeasurableEquiv.piFinSuccAbove _ 0).measurable),
    ← Measure.map_map hm_prod (MeasurableEquiv.piFinSuccAbove _ 0).measurable, hmp.map_eq,
    show μ 0 = expMeasure (((n + 1 : ℕ) : ℝ) ^ 2) by simp [μ], htail,
    ← Measure.map_prod_map _ _ measurable_id (measurable_expCumSum n), Measure.map_id]

private def succAboveEdge {n : ℕ} (e₀ : Fin (n + 1) × Fin (n + 1))
    (p : Fin n × Fin n) : Fin (n + 1) × Fin (n + 1) :=
  (e₀.1.succAbove p.1, e₀.2.succAbove p.2)

private lemma succAboveEdge_injective {n : ℕ} (e₀ : Fin (n + 1) × Fin (n + 1)) :
    Function.Injective (succAboveEdge e₀) := fun _ _ h ↦
  Prod.ext (Fin.succAbove_right_injective (congrArg Prod.fst h))
    (Fin.succAbove_right_injective (congrArg Prod.snd h))

private lemma succAboveEdge_ne {n : ℕ} (e₀ : Fin (n + 1) × Fin (n + 1)) (p : Fin n × Fin n) :
    succAboveEdge e₀ p ≠ e₀ := fun h ↦ Fin.succAbove_ne e₀.1 p.1 (congrArg Prod.fst h)

private lemma finProdFinEquiv_succAboveEdge_le_iff {n : ℕ} (e₀ : Fin (n + 1) × Fin (n + 1))
    (p₁ p₂ : Fin n × Fin n) :
    finProdFinEquiv (succAboveEdge e₀ p₁) ≤ finProdFinEquiv (succAboveEdge e₀ p₂) ↔
      finProdFinEquiv p₁ ≤ finProdFinEquiv p₂ := by
  simp only [Fin.le_iff_val_le_val, finProdFinEquiv_apply_val, succAboveEdge]
  have hb1 := p₁.2.2; have hb2 := p₂.2.2
  have hs1 := (e₀.2.succAbove p₁.2).2; have hs2 := (e₀.2.succAbove p₂.2).2
  rcases lt_trichotomy p₁.1 p₂.1 with hlt | heq | hgt
  · have := Fin.lt_def.mp hlt; have := Fin.lt_def.mp (Fin.strictMono_succAbove e₀.1 hlt)
    exact iff_of_true (by nlinarith) (by nlinarith)
  · rw [heq]; have := (Fin.strictMono_succAbove e₀.2).le_iff_le (a := p₁.2) (b := p₂.2); omega
  · have := Fin.lt_def.mp hgt; have := Fin.lt_def.mp (Fin.strictMono_succAbove e₀.1 hgt)
    exact iff_of_false (by nlinarith) (by nlinarith)

private lemma greedyBetter_succAboveEdge {n : ℕ} (e₀ : Fin (n + 1) × Fin (n + 1))
    (ω : Fin (n + 1) × Fin (n + 1) → ℝ) (x : ℝ) (p₁ p₂ : Fin n × Fin n) :
    greedyBetter ω (succAboveEdge e₀ p₁) (succAboveEdge e₀ p₂) =
      greedyBetter (fun p ↦ ω (succAboveEdge e₀ p) - x) p₁ p₂ := by
  rw [Bool.eq_iff_iff, greedyBetter_eq_true_iff, greedyBetter_eq_true_iff,
    finProdFinEquiv_succAboveEdge_le_iff]
  constructor <;> rintro (h | ⟨h, hle⟩) <;> [exact Or.inl (by linarith);
    exact Or.inr ⟨by linarith, hle⟩; exact Or.inl (by linarith); exact Or.inr ⟨by linarith, hle⟩]

private lemma pickMinEdge_eq_none_iff' {m : ℕ} {ω : Fin m × Fin m → ℝ}
    {l : List (Fin m × Fin m)} : pickMinEdge ω l = none ↔ l = [] := by
  induction l with
  | nil => simp
  | cons e es =>
    rw [pickMinEdge_cons]
    cases pickMinEdge ω es with
    | none => simp
    | some _ => dsimp only; split_ifs <;> simp

private lemma pickMinEdge_mem_and_min' {m : ℕ} {ω : Fin m × Fin m → ℝ}
    {l : List (Fin m × Fin m)} {b : Fin m × Fin m} (h : pickMinEdge ω l = some b) :
    b ∈ l ∧ ∀ y ∈ l, greedyBetter ω b y = true := by
  have hrefl : ∀ e, greedyBetter ω e e = true :=
    fun _ ↦ greedyBetter_eq_true_iff.mpr (Or.inr ⟨rfl, le_rfl⟩)
  have htrans : ∀ {e₁ e₂ e₃}, greedyBetter ω e₁ e₂ = true → greedyBetter ω e₂ e₃ = true →
      greedyBetter ω e₁ e₃ = true := fun h₁₂ h₂₃ ↦ by
    rw [greedyBetter_eq_true_iff] at h₁₂ h₂₃ ⊢
    rcases h₁₂ with h₁₂ | ⟨h₁₂, hi₁₂⟩ <;> rcases h₂₃ with h₂₃ | ⟨h₂₃, hi₂₃⟩
    exacts [Or.inl (h₁₂.trans h₂₃), Or.inl (h₁₂.trans_eq h₂₃), Or.inl (h₁₂.symm ▸ h₂₃),
      Or.inr ⟨h₁₂.trans h₂₃, hi₁₂.trans hi₂₃⟩]
  have htot : ∀ e₁ e₂, greedyBetter ω e₁ e₂ = true ∨ greedyBetter ω e₂ e₁ = true := fun e₁ e₂ ↦ by
    simp only [greedyBetter_eq_true_iff]; rcases lt_trichotomy (ω e₁) (ω e₂) with hlt | heq | hgt
    exacts [Or.inl (Or.inl hlt), (le_total (finProdFinEquiv e₁) (finProdFinEquiv e₂)).imp
      (fun hi ↦ Or.inr ⟨heq, hi⟩) (fun hi ↦ Or.inr ⟨heq.symm, hi⟩), Or.inr (Or.inl hgt)]
  induction l generalizing b with
  | nil => simp at h
  | cons e es ih =>
    rw [pickMinEdge_cons] at h; cases hes : pickMinEdge ω es with
    | none =>
      rw [hes] at h; dsimp only at h; rw [← Option.some.inj h, pickMinEdge_eq_none_iff'.mp hes]
      exact ⟨List.mem_cons_self, fun y hy ↦ List.mem_singleton.mp hy ▸ hrefl e⟩
    | some c =>
      rw [hes] at h; dsimp only at h; obtain ⟨hc_mem, hc_min⟩ := ih hes
      split_ifs at h with hgb <;> rw [← Option.some.inj h]
      · exact ⟨List.mem_cons_self, fun y hy ↦ (List.mem_cons.mp hy).elim
          (fun hye ↦ hye ▸ hrefl e) (fun hyes ↦ htrans hgb (hc_min y hyes))⟩
      · exact ⟨List.mem_cons_of_mem e hc_mem, fun y hy ↦ (List.mem_cons.mp hy).elim
          (fun hye ↦ hye ▸ (htot e c).resolve_left hgb) (hc_min y)⟩

private lemma pickMinEdge_eq_some_iff' {m : ℕ} {ω : Fin m × Fin m → ℝ}
    {l : List (Fin m × Fin m)} {b : Fin m × Fin m} :
    pickMinEdge ω l = some b ↔ b ∈ l ∧ ∀ y ∈ l, greedyBetter ω b y = true := by
  refine ⟨pickMinEdge_mem_and_min', fun ⟨hb, hmin⟩ ↦ ?_⟩
  cases h : pickMinEdge ω l with
  | none => cases pickMinEdge_eq_none_iff'.mp h ▸ hb
  | some b' =>
    obtain ⟨hb', hmin'⟩ := pickMinEdge_mem_and_min' h
    rcases greedyBetter_eq_true_iff.mp (hmin' b hb) with h1 | ⟨h1, hi1⟩ <;>
      rcases greedyBetter_eq_true_iff.mp (hmin b' hb') with h2 | ⟨h2, hi2⟩
    exacts [(h1.trans h2).false.elim, (h1.trans_eq h2).false.elim, (h1 ▸ h2).false.elim,
      congrArg some (finProdFinEquiv.injective (le_antisymm hi1 hi2))]

private lemma mem_residualEdges_iff' {m : ℕ} {acc : List (Fin m × Fin m)} {e : Fin m × Fin m} :
    e ∈ residualEdges acc ↔ e.1 ∉ acc.map Prod.fst ∧ e.2 ∉ acc.map Prod.snd := by
  rw [residualEdges_def, List.mem_filter, decide_eq_true_eq, allBipartiteEdges_def, List.mem_map]
  exact ⟨fun h ↦ h.2,
    fun h ↦ ⟨⟨finProdFinEquiv e, List.mem_finRange _, finProdFinEquiv.symm_apply_apply e⟩, h⟩⟩

private lemma mem_residualEdges_succAboveEdge_iff {n : ℕ} (e₀ : Fin (n + 1) × Fin (n + 1))
    (acc : List (Fin n × Fin n)) (e : Fin (n + 1) × Fin (n + 1)) :
    e ∈ residualEdges (acc.map (succAboveEdge e₀) ++ [e₀]) ↔
      ∃ p ∈ residualEdges acc, succAboveEdge e₀ p = e := by
  rw [mem_residualEdges_iff']
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, List.mem_append,
    List.mem_singleton, not_or]
  refine ⟨fun ⟨⟨h1_acc, h1_ne⟩, ⟨h2_acc, h2_ne⟩⟩ ↦ ?_, fun ⟨p, hp, hpe⟩ ↦ ?_⟩
  · obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq h1_ne
    obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq h2_ne
    refine ⟨(a, b), mem_residualEdges_iff'.mpr ⟨fun h ↦ h1_acc ?_, fun h ↦ h2_acc ?_⟩,
      Prod.ext ha hb⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h; exact List.mem_map.mpr ⟨q, hq, ha⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h; exact List.mem_map.mpr ⟨q, hq, hb⟩
  · subst hpe; rcases mem_residualEdges_iff'.mp hp with ⟨hp1, hp2⟩
    refine ⟨⟨fun h1 ↦ hp1 ?_, Fin.succAbove_ne e₀.1 p.1⟩,
      ⟨fun h2 ↦ hp2 ?_, Fin.succAbove_ne e₀.2 p.2⟩⟩
    · obtain ⟨q, hq, heq⟩ := List.mem_map.mp h1
      exact List.mem_map.mpr ⟨q, hq, Fin.succAbove_right_injective heq⟩
    · obtain ⟨q, hq, heq⟩ := List.mem_map.mp h2
      exact List.mem_map.mpr ⟨q, hq, Fin.succAbove_right_injective heq⟩

private lemma greedySteps_succAboveEdge {n : ℕ} (e₀ : Fin (n + 1) × Fin (n + 1))
    (ω : Fin (n + 1) × Fin (n + 1) → ℝ) (x : ℝ) :
    ∀ (k : ℕ) (acc : List (Fin n × Fin n)),
      greedySteps ω k (acc.map (succAboveEdge e₀) ++ [e₀]) =
        e₀ :: (greedySteps (fun p ↦ ω (succAboveEdge e₀ p) - x) k acc).map (succAboveEdge e₀)
  | 0, acc => by simp [List.reverse_append, List.map_reverse]
  | k + 1, acc => by
    let ω' : Fin n × Fin n → ℝ := fun p ↦ ω (succAboveEdge e₀ p) - x
    rw [greedySteps_succ, greedySteps_succ]
    cases hpick : pickMinEdge ω' (residualEdges acc) with
    | none =>
      have hres_nil : residualEdges acc = [] := pickMinEdge_eq_none_iff'.mp hpick
      have hres_big : residualEdges (acc.map (succAboveEdge e₀) ++ [e₀]) = [] :=
        List.eq_nil_iff_forall_not_mem.mpr fun e he ↦ by
          obtain ⟨p, hp, -⟩ := (mem_residualEdges_succAboveEdge_iff e₀ acc e).mp he
          rw [hres_nil] at hp; cases hp
      rw [hres_big, pickMinEdge_nil]; simp [List.reverse_append, List.map_reverse]
    | some p =>
      obtain ⟨hp_mem, hp_min⟩ := pickMinEdge_mem_and_min' hpick
      have hpick_big : pickMinEdge ω (residualEdges (acc.map (succAboveEdge e₀) ++ [e₀])) =
          some (succAboveEdge e₀ p) := pickMinEdge_eq_some_iff'.mpr
        ⟨(mem_residualEdges_succAboveEdge_iff e₀ acc _).mpr ⟨p, hp_mem, rfl⟩, fun y hy ↦ by
          obtain ⟨q, hq, rfl⟩ := (mem_residualEdges_succAboveEdge_iff e₀ acc y).mp hy
          rw [greedyBetter_succAboveEdge e₀ ω x]; exact hp_min q hq⟩
      rw [hpick_big]; dsimp only
      exact greedySteps_succAboveEdge e₀ ω x k (p :: acc)

private lemma sortedVec_eq_consAdd_of_strictMin {n : ℕ} (e₀ : Fin (n + 1) × Fin (n + 1))
    {ω : Fin (n + 1) × Fin (n + 1) → ℝ} (hmin : ∀ e, e ≠ e₀ → ω e₀ < ω e) :
    sortedVec (n + 1) ω = consAdd (ω e₀) (sortedVec n (fun p ↦ ω (succAboveEdge e₀ p) - ω e₀)) := by
  let ω' : Fin n × Fin n → ℝ := fun p ↦ ω (succAboveEdge e₀ p) - ω e₀
  have hpick0 : pickMinEdge ω (residualEdges []) = some e₀ := pickMinEdge_eq_some_iff'.mpr
    ⟨mem_residualEdges_iff'.mpr ⟨by simp, by simp⟩, fun e _ ↦ by
      by_cases he : e = e₀
      · subst he; exact greedyBetter_eq_true_iff.mpr (Or.inr ⟨rfl, le_rfl⟩)
      · exact greedyBetter_eq_true_iff.mpr (Or.inl (hmin e he))⟩
  have hlist : greedyEdgeList ω = e₀ :: (greedyEdgeList ω').map (succAboveEdge e₀) := by
    rw [greedyEdgeList_def, greedySteps_succ, hpick0]; dsimp only
    simpa [greedyEdgeList_def] using greedySteps_succAboveEdge e₀ ω (ω e₀) n []
  ext k
  refine Fin.cases (by simp [sortedVec, sortedMatchedCost_def, hlist, consAdd]) (fun j ↦ ?_) k
  have hj_len : j.1 < (greedyEdgeList ω').length := by rw [length_greedyEdgeList]; exact j.2
  simp only [sortedVec, Fin.val_succ, consAdd, Fin.cons_succ]
  rw [sortedMatchedCost_def, sortedMatchedCost_def,
    ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨by omega, by omega⟩),
    ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨by omega, by omega⟩),
    show j.1 + 2 - 1 = j.1 + 1 by omega, show j.1 + 1 - 1 = j.1 by omega, hlist,
    List.getElem?_cons_succ, List.getElem?_eq_getElem (by rw [List.length_map]; exact hj_len),
    List.getElem?_eq_getElem hj_len, List.getElem_map]
  dsimp [ω']; ring

private lemma lintegral_expMeasure_eq {r : ℝ} {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂expMeasure r =
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (r * Real.exp (-(r * x))) * g x := by
  have hm_pdf : Measurable (exponentialPDF r) :=
    ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal r)
  rw [TauCeti.Probability.expMeasure_eq_withDensity_restrict_Ioi r,
    lintegral_withDensity_eq_lintegral_mul _ hm_pdf hg]
  exact setLIntegral_congr_fun measurableSet_Ioi fun _ (hx : 0 < _) ↦ by
    simp [exponentialPDF_of_nonneg hx.le]

private lemma restrict_Ioi_map_sub_expMeasure_one {x : ℝ} (hx : 0 ≤ x) :
    ((expMeasure 1).restrict (Ioi x)).map (fun y : ℝ ↦ y - x) =
      ENNReal.ofReal (Real.exp (-x)) • expMeasure 1 := by
  have hexp : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hcond := TauCeti.Probability.map_sub_cond_expMeasure (r := 1) one_pos hx
  have hmeas : expMeasure 1 (Ioi x) = ENNReal.ofReal (Real.exp (-x)) := by
    rw [TauCeti.Probability.measure_Ioi_expMeasure one_pos x,
      ite_eq_left_iff.mpr fun h ↦ False.elim (h hx), one_mul]
  have hc0 : ENNReal.ofReal (Real.exp (-x)) ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hf : Measurable (fun y : ℝ ↦ y - x) := measurable_id.sub measurable_const
  have hsmul : (((ENNReal.ofReal (Real.exp (-x)))⁻¹ • (expMeasure 1).restrict (Ioi x))).map
      (fun y : ℝ ↦ y - x) =
      (ENNReal.ofReal (Real.exp (-x)))⁻¹ • (((expMeasure 1).restrict (Ioi x)).map
        (fun y : ℝ ↦ y - x)) := by
    ext B hB; rw [Measure.map_apply hf hB, smul_apply, smul_apply, Measure.map_apply hf hB]
  change ((cond (expMeasure 1) (Ioi x)).map (fun y : ℝ ↦ y - x)) = expMeasure 1 at hcond
  rw [ProbabilityTheory.cond, hmeas, hsmul] at hcond
  rw [← one_smul ℝ≥0∞ (((expMeasure 1).restrict (Ioi x)).map _),
    ← ENNReal.mul_inv_cancel hc0 ENNReal.ofReal_ne_top, mul_smul, hcond]

private lemma restrict_pi_Ioi_map_sub_expMeasure_one {J : Type*} [Fintype J] {x : ℝ} (hx : 0 ≤ x) :
    ((Measure.pi fun _ : J ↦ expMeasure 1).restrict (Set.univ.pi fun _ : J ↦ Ioi x)).map
        (fun (η : J → ℝ) (j : J) ↦ η j - x) =
      ENNReal.ofReal (Real.exp (-((Fintype.card J : ℝ) * x))) •
        Measure.pi (fun _ : J ↦ expMeasure 1) := by
  have hexp : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  set c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-((Fintype.card J : ℝ) * x)))
  have hc_prod : ∏ _ : J, ENNReal.ofReal (Real.exp (-x)) = c := by
    rw [Finset.prod_const, Finset.card_univ, ← ENNReal.ofReal_pow (Real.exp_pos _).le,
      ← Real.exp_nat_mul]; congr 2; ring
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  set ν := ((Measure.pi fun _ : J ↦ expMeasure 1).restrict (Set.univ.pi fun _ : J ↦ Ioi x)).map
      (fun (η : J → ℝ) (j : J) ↦ η j - x)
  have hhm : Measurable (fun (η : J → ℝ) (j : J) ↦ η j - x) :=
    Measurable.of_eval fun j ↦ (measurable_pi_apply j).sub measurable_const
  have hpi : c⁻¹ • ν = Measure.pi (fun _ : J ↦ expMeasure 1) := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [smul_apply, smul_eq_mul, Measure.map_apply hhm (MeasurableSet.univ_pi hs),
      Measure.restrict_pi_pi, show (fun (η : J → ℝ) (j : J) ↦ η j - x) ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun j : J ↦ (fun y : ℝ ↦ y - x) ⁻¹' s j) by ext η; simp, Measure.pi_pi]
    have h1d : ∀ j : J, ((expMeasure 1).restrict (Ioi x)) ((fun y : ℝ ↦ y - x) ⁻¹' s j) =
        ENNReal.ofReal (Real.exp (-x)) * expMeasure 1 (s j) := fun j ↦ by
      rw [← Measure.map_apply (f := fun y : ℝ ↦ y - x) (measurable_id.sub measurable_const) (hs j),
        restrict_Ioi_map_sub_expMeasure_one hx, smul_apply, smul_eq_mul]
    simp_rw [h1d, Finset.prod_mul_distrib, hc_prod, ← mul_assoc,
      ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top, one_mul]
  rw [← one_smul ℝ≥0∞ ν, ← ENNReal.mul_inv_cancel hc0 ENNReal.ofReal_ne_top, mul_smul, hpi]

private lemma measurePreserving_pi_comp_injective {J K : Type*} [Fintype J] [Fintype K]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {f : K → J} (hf : Function.Injective f) :
    MeasurePreserving (fun (ζ : J → ℝ) (k : K) ↦ ζ (f k))
      (Measure.pi fun _ : J ↦ μ) (Measure.pi fun _ : K ↦ μ) := by
  classical
  have hm : Measurable (fun (ζ : J → ℝ) (k : K) ↦ ζ (f k)) :=
    Measurable.of_eval fun k ↦ measurable_pi_apply (f k)
  refine ⟨hm, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  let s' : J → Set ℝ := fun j ↦ if h : ∃ k : K, f k = j then s h.choose else Set.univ
  have hpre : (fun (ζ : J → ℝ) (k : K) ↦ ζ (f k)) ⁻¹' Set.univ.pi s = Set.univ.pi s' := by
    ext ζ; simp only [mem_preimage, Set.mem_pi, mem_univ, forall_true_left]
    refine ⟨fun h j ↦ ?_, fun h k ↦ ?_⟩
    · dsimp only [s']; split_ifs with hex
      · have hk := h hex.choose; rwa [hex.choose_spec] at hk
      · trivial
    · have hex : ∃ k' : K, f k' = f k := ⟨k, rfl⟩
      simpa [s', hex, hf hex.choose_spec] using h (f k)
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi,
    ← Finset.prod_subset (Finset.subset_univ (Finset.univ.image f)) (fun j _ hj ↦ by
      simp [s', show ¬ ∃ k : K, f k = j from fun ⟨k, hk⟩ ↦
        hj (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩)]),
    Finset.prod_image (fun _ _ _ _ h ↦ hf h)]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hex : ∃ k' : K, f k' = f k := ⟨k, rfl⟩
  simp [s', hex, hf hex.choose_spec]

private def splitAtEquiv {E : Type*} [DecidableEq E] (e₀ : E) :
    (E → ℝ) ≃ᵐ ℝ × ({e : E // e ≠ e₀} → ℝ) where
  toFun ω := (ω e₀, fun j ↦ ω j.1)
  invFun q e := if h : e = e₀ then q.1 else q.2 ⟨e, h⟩
  left_inv ω := funext fun e ↦ by by_cases h : e = e₀ <;> simp [h]
  right_inv := fun ⟨x, η⟩ ↦ Prod.ext (by simp) (funext fun j ↦ by simp [j.2])
  measurable_toFun := (measurable_pi_apply e₀).prodMk
    (Measurable.of_eval fun j ↦ measurable_pi_apply j.1)
  measurable_invFun := Measurable.of_eval fun e ↦ by
    dsimp only [Equiv.coe_fn_symm_mk]
    by_cases h : e = e₀
    · simpa [h] using measurable_fst
    · simpa [h, Function.comp_def] using
        (measurable_pi_apply (⟨e, h⟩ : {x : E // x ≠ e₀})).comp measurable_snd

private lemma measurePreserving_splitAtEquiv {E : Type*} [Fintype E] [DecidableEq E]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (e₀ : E) :
    MeasurePreserving (splitAtEquiv e₀) (Measure.pi fun _ : E ↦ μ)
      (μ.prod (Measure.pi fun _ : {e : E // e ≠ e₀} ↦ μ)) := by
  let e := (splitAtEquiv e₀).symm
  refine MeasurePreserving.symm e ⟨e.measurable, (Measure.pi_eq fun s _ ↦ ?_).symm⟩
  have hpre : e ⁻¹' Set.univ.pi s = (s e₀) ×ˢ (Set.univ.pi fun j : {x : E // x ≠ e₀} ↦ s j.1) := by
    ext ⟨x, η⟩; simp only [mem_preimage, Set.mem_pi, mem_univ, forall_true_left, mem_prod]
    change (∀ i : E, (if h : i = e₀ then x else η ⟨i, h⟩) ∈ s i) ↔
      x ∈ s e₀ ∧ ∀ j : {x : E // x ≠ e₀}, η j ∈ s j.1
    refine ⟨fun h ↦ ⟨by simpa using h e₀, fun j ↦ by simpa [j.2] using h j.1⟩, fun ⟨hx, hη⟩ a ↦ ?_⟩
    by_cases ha : a = e₀ <;> [subst ha; skip] <;> [simpa using hx; simpa [ha] using hη ⟨a, ha⟩]
  rw [e.map_apply, hpre, Measure.prod_prod, Measure.pi_pi,
    ← Finset.mul_prod_erase Finset.univ (fun a ↦ μ (s a)) (Finset.mem_univ e₀)]
  exact congrArg _ (Finset.prod_bij (fun j _ ↦ j.1)
    (fun j _ ↦ Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun a ha ↦ ⟨⟨a, (Finset.mem_erase.mp ha).1⟩, Finset.mem_univ _, rfl⟩) fun _ _ ↦ rfl)

private lemma measure_strictMin_inter_preimage (n : ℕ) (e₀ : Fin (n + 1) × Fin (n + 1))
    {S : Set (Fin (n + 1) → ℝ)} (hS : MeasurableSet S) :
    (bipartiteCostMeasure (expMeasure 1) (n + 1))
        ({ω | 0 < ω e₀ ∧ ∀ e, e ≠ e₀ → ω e₀ < ω e} ∩ sortedVec (n + 1) ⁻¹' S) =
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(((n + 1 : ℕ) : ℝ) ^ 2 * x))) *
        ((bipartiteCostMeasure (expMeasure 1) n).map (sortedVec n)) {y | consAdd x y ∈ S} := by
  have hexp : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let E := Fin (n + 1) × Fin (n + 1); let J := {e : E // e ≠ e₀}
  let split : (E → ℝ) ≃ᵐ ℝ × (J → ℝ) := splitAtEquiv e₀
  have hmp_split : MeasurePreserving split (bipartiteCostMeasure (expMeasure 1) (n + 1))
      ((expMeasure 1).prod (Measure.pi fun _ : J ↦ expMeasure 1)) := by
    rw [bipartiteCostMeasure_def]; exact measurePreserving_splitAtEquiv (expMeasure 1) e₀
  let emb : Fin n × Fin n → J := fun p ↦ ⟨succAboveEdge e₀ p, succAboveEdge_ne e₀ p⟩
  let proj : (J → ℝ) → (Fin n × Fin n → ℝ) := fun ζ p ↦ ζ (emb p)
  have hmp_proj : MeasurePreserving proj (Measure.pi fun _ : J ↦ expMeasure 1)
      (bipartiteCostMeasure (expMeasure 1) n) := by
    rw [bipartiteCostMeasure_def]
    exact measurePreserving_pi_comp_injective (expMeasure 1) fun _ _ h ↦
      succAboveEdge_injective e₀ (congrArg Subtype.val h)
  let T : Set (ℝ × (J → ℝ)) := {q | 0 < q.1 ∧ (∀ j : J, q.1 < q.2 j) ∧
    consAdd q.1 (sortedVec n (fun p ↦ q.2 (emb p) - q.1)) ∈ S}
  have hT_meas : MeasurableSet T := by
    change MeasurableSet ({q : ℝ × (J → ℝ) | (0 : ℝ) < q.1} ∩
      ({q : ℝ × (J → ℝ) | ∀ j : J, q.1 < q.2 j} ∩
        ((fun q : ℝ × (J → ℝ) ↦ consAdd q.1 (sortedVec n (fun p ↦ q.2 (emb p) - q.1))) ⁻¹' S)))
    have hm1 : MeasurableSet {q : ℝ × (J → ℝ) | ∀ j : J, q.1 < q.2 j} := by
      rw [show {q : ℝ × (J → ℝ) | ∀ j : J, q.1 < q.2 j} =
        ⋂ j : J, {q : ℝ × (J → ℝ) | q.1 < q.2 j} by ext q; simp]
      exact MeasurableSet.iInter fun j ↦
        measurableSet_lt measurable_fst ((measurable_pi_apply j).comp measurable_snd)
    have hm2 : Measurable (fun q : ℝ × (J → ℝ) ↦
        consAdd q.1 (sortedVec n (fun p ↦ q.2 (emb p) - q.1))) :=
      (measurable_consAdd n).comp (measurable_fst.prodMk ((measurable_sortedVec n).comp
        (Measurable.of_eval fun p ↦ by
          change Measurable ((fun q : ℝ × (J → ℝ) ↦ q.2 (emb p)) - Prod.fst)
          exact ((measurable_pi_apply (emb p)).comp measurable_snd).sub measurable_fst)))
    exact (measurableSet_lt measurable_const measurable_fst).inter (hm1.inter (hS.preimage hm2))
  have hpre : ({ω : E → ℝ | 0 < ω e₀ ∧ ∀ e, e ≠ e₀ → ω e₀ < ω e} ∩ sortedVec (n + 1) ⁻¹' S) =
      split ⁻¹' T := by
    ext ω; change (0 < ω e₀ ∧ (∀ e, e ≠ e₀ → ω e₀ < ω e)) ∧ sortedVec (n + 1) ω ∈ S ↔
      0 < ω e₀ ∧ (∀ j : J, ω e₀ < ω j.1) ∧
        consAdd (ω e₀) (sortedVec n (fun p ↦ ω (succAboveEdge e₀ p) - ω e₀)) ∈ S
    refine ⟨fun ⟨⟨hpos, hmin⟩, hSω⟩ ↦ ⟨hpos, fun j ↦ hmin j.1 j.2, ?_⟩,
      fun ⟨hpos, hmin, hSω⟩ ↦ ⟨⟨hpos, fun e he ↦ hmin ⟨e, he⟩⟩, ?_⟩⟩
    · rwa [sortedVec_eq_consAdd_of_strictMin e₀ hmin] at hSω
    · rwa [sortedVec_eq_consAdd_of_strictMin e₀ (fun e he ↦ hmin ⟨e, he⟩)]
  rw [hpre, hmp_split.measure_preimage hT_meas.nullMeasurableSet, Measure.prod_apply hT_meas,
    lintegral_expMeasure_eq (measurable_measure_prodMk_left hT_meas)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  rw [one_mul, one_mul]
  have hslice : Prod.mk x ⁻¹' T = (Set.univ.pi fun _ : J ↦ Ioi x) ∩
      ((fun (η : J → ℝ) (j : J) ↦ η j - x) ⁻¹'
        (proj ⁻¹' (sortedVec n ⁻¹' {y | consAdd x y ∈ S}))) := by
    ext η; change (0 < x ∧ (∀ j : J, x < η j) ∧
      consAdd x (sortedVec n (fun p ↦ η (emb p) - x)) ∈ S) ↔
      (η ∈ Set.univ.pi fun _ : J ↦ Ioi x) ∧ consAdd x (sortedVec n (fun p ↦ η (emb p) - x)) ∈ S
    simp [Set.mem_pi, hx]
  have hm_cy : MeasurableSet {y : Fin n → ℝ | consAdd x y ∈ S} :=
    hS.preimage ((measurable_consAdd n).comp (measurable_const.prodMk measurable_id))
  have hm_target : MeasurableSet (proj ⁻¹' (sortedVec n ⁻¹' {y | consAdd x y ∈ S})) :=
    (hm_cy.preimage (measurable_sortedVec n)).preimage hmp_proj.measurable
  have hm_shift : Measurable (fun (η : J → ℝ) (j : J) ↦ η j - x) :=
    Measurable.of_eval fun j ↦ (measurable_pi_apply j).sub measurable_const
  rw [hslice, inter_comm, ← Measure.restrict_apply (hm_target.preimage hm_shift),
    ← Measure.map_apply hm_shift hm_target, restrict_pi_Ioi_map_sub_expMeasure_one hx.le,
    smul_apply, smul_eq_mul, ← Measure.map_apply hmp_proj.measurable
      (hm_cy.preimage (measurable_sortedVec n)),
    hmp_proj.map_eq, ← Measure.map_apply (measurable_sortedVec n) hm_cy, ← mul_assoc]
  congr 1
  have hcard : Fintype.card J = (n + 1) * (n + 1) - 1 := by
    rw [← Finset.card_univ, Finset.card_bij (fun (j : J) _ ↦ j.1)
      (fun j _ ↦ Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun a ha ↦ ⟨⟨a, (Finset.mem_erase.mp ha).1⟩, Finset.mem_univ _, rfl⟩),
      Finset.card_erase_of_mem (Finset.mem_univ e₀), Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hcard,
    Nat.cast_sub (by nlinarith : 1 ≤ (n + 1) * (n + 1))]
  congr 2; push_cast; ring

private lemma map_sortedVec_expMeasure_succ (n : ℕ) :
    (bipartiteCostMeasure (expMeasure 1) (n + 1)).map (sortedVec (n + 1)) =
      ((expMeasure (((n + 1 : ℕ) : ℝ) ^ 2)).prod
        ((bipartiteCostMeasure (expMeasure 1) n).map (sortedVec n))).map
          (fun p ↦ consAdd p.1 p.2) := by
  have hexp : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hexp_r : IsProbabilityMeasure (expMeasure (((n + 1 : ℕ) : ℝ) ^ 2)) :=
    isProbabilityMeasure_expMeasure (by positivity)
  let μn := (bipartiteCostMeasure (expMeasure 1) n).map (sortedVec n)
  have hμn : IsProbabilityMeasure μn :=
    (Measure.isProbabilityMeasure_map_iff (measurable_sortedVec n).aemeasurable).mpr inferInstance
  let P := bipartiteCostMeasure (expMeasure 1) (n + 1); let E := Fin (n + 1) × Fin (n + 1)
  let A : E → Set (E → ℝ) := fun e₀ ↦ {ω | 0 < ω e₀ ∧ ∀ e, e ≠ e₀ → ω e₀ < ω e}
  have hA_meas : ∀ e₀ : E, MeasurableSet (A e₀) := fun e₀ ↦ by
    change MeasurableSet ({ω : E → ℝ | (0 : ℝ) < ω e₀} ∩ {ω : E → ℝ | ∀ e, e ≠ e₀ → ω e₀ < ω e})
    refine (measurableSet_lt measurable_const (measurable_pi_apply e₀)).inter ?_
    rw [show {ω : E → ℝ | ∀ e, e ≠ e₀ → ω e₀ < ω e} =
      ⋂ (e : E) (_ : e ≠ e₀), {ω : E → ℝ | ω e₀ < ω e} by ext ω; simp]
    exact MeasurableSet.iInter fun e ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt (measurable_pi_apply e₀) (measurable_pi_apply e)
  have hA_disj : Pairwise fun e₁ e₂ : E ↦ Disjoint (A e₁) (A e₂) := fun e₁ e₂ hne ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm (h1.2 e₂ hne.symm) (h2.2 e₁ hne)
  have hae_pos : ∀ᵐ ω ∂P, ∀ e : E, 0 < ω e := by
    dsimp only [P]; rw [bipartiteCostMeasure_def, ae_all_iff]; intro e
    exact (measurePreserving_eval (fun _ : E ↦ expMeasure 1) e).quasiMeasurePreserving.ae
      (TauCeti.Probability.ae_pos_expMeasure 1)
  have hae_union : ∀ᵐ ω ∂P, ω ∈ ⋃ e₀ : E, A e₀ := by
    filter_upwards [ae_injective_bipartiteCostMeasure (expMeasure 1) (n + 1), hae_pos]
      with ω hinj hpos
    obtain ⟨e₀, -, hmin⟩ := Finset.exists_min_image Finset.univ ω ⟨(0, 0), Finset.mem_univ _⟩
    exact mem_iUnion.mpr ⟨e₀, hpos e₀, fun e hne ↦
      lt_of_le_of_ne (hmin e (Finset.mem_univ e)) (fun heq ↦ hne (hinj heq.symm))⟩
  ext S hS
  rw [Measure.map_apply (measurable_sortedVec (n + 1)) hS,
    Measure.map_apply (measurable_consAdd n) hS]
  have hae_eq : (sortedVec (n + 1) ⁻¹' S : Set (E → ℝ)) =ᵐ[P]
      ⋃ e₀ ∈ (Finset.univ : Finset E), A e₀ ∩ sortedVec (n + 1) ⁻¹' S := by
    filter_upwards [hae_union] with ω hω
    simp only [mem_iUnion, Finset.mem_univ, exists_prop, true_and, mem_inter_iff]
    exact ⟨fun hs ↦ let ⟨e₀, he₀⟩ := mem_iUnion.mp hω; ⟨e₀, he₀, hs⟩, fun ⟨_, _, hs⟩ ↦ hs⟩
  rw [measure_congr hae_eq, measure_biUnion_finset
      (fun _ _ _ _ hne ↦ (hA_disj hne).mono inter_subset_left inter_subset_left)
      (fun e₀ _ ↦ (hA_meas e₀).inter (hS.preimage (measurable_sortedVec (n + 1)))),
    Finset.sum_congr rfl (fun e₀ _ ↦ measure_strictMin_inter_preimage n e₀ hS),
    Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  have hm_pre : MeasurableSet ((fun p : ℝ × (Fin n → ℝ) ↦ consAdd p.1 p.2) ⁻¹' S) :=
    hS.preimage (measurable_consAdd n)
  have hm_slice : Measurable (fun x : ℝ ↦
      μn (Prod.mk x ⁻¹' ((fun p : ℝ × (Fin n → ℝ) ↦ consAdd p.1 p.2) ⁻¹' S))) :=
    measurable_measure_prodMk_left hm_pre
  rw [Measure.prod_apply hm_pre, lintegral_expMeasure_eq hm_slice]
  change (((n + 1) * (n + 1) : ℕ) : ℝ≥0∞) * ∫⁻ x in Ioi (0 : ℝ), _ = _
  rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [← mul_assoc]; congr 1
  rw [← ENNReal.ofReal_natCast ((n + 1) * (n + 1)), ← ENNReal.ofReal_mul (by positivity)]
  congr 1; push_cast; ring

/-- Joint law of the $n$ greedy matched edge costs $(Y_1, \dots, Y_n)$ in $K_{n,n}^{\mathrm{Exp}}$
equals the law of cumulative sums of independent exponential increments $X_i \sim
\mathrm{Exp}((n - i + 1)^2)$ (equations (1.10)–(1.11)). -/
theorem map_sortedMatchedCost_expMeasure_eq (n : ℕ) :
    (bipartiteCostMeasure (expMeasure 1) n).map
        (fun ω (k : Fin n) ↦ sortedMatchedCost ω (k.1 + 1)) =
      (expResampleMeasure n).map (fun ω' (k : Fin n) ↦ expMatchedCost (k.1 + 1) ω') := by
  rw [map_expResample_eq_map_expIncrement]
  change (bipartiteCostMeasure (expMeasure 1) n).map (sortedVec n) =
    (expIncrementMeasure n).map expCumSum
  induction n with
  | zero =>
    have hexp : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    have hp1 : IsProbabilityMeasure ((bipartiteCostMeasure (expMeasure 1) 0).map (sortedVec 0)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_sortedVec 0).aemeasurable).mpr inferInstance
    have hp2 : IsProbabilityMeasure ((expIncrementMeasure 0).map expCumSum) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_expCumSum 0).aemeasurable).mpr inferInstance
    ext s _; by_cases hs : (Fin.elim0 : Fin 0 → ℝ) ∈ s
    · rw [Set.eq_univ_of_forall (s := s) fun f ↦ (funext fun i ↦ i.elim0 : f = Fin.elim0) ▸ hs,
        measure_univ, measure_univ]
    · rw [Set.eq_empty_of_forall_notMem (s := s) fun f hf ↦
        hs ((funext fun i ↦ i.elim0 : f = Fin.elim0) ▸ hf), measure_empty, measure_empty]
  | succ m ih => rw [map_sortedVec_expMeasure_succ m, ih, map_expIncrement_succ m]

/-! ### Section 3: Weibull$(d)$ Greedy Law Bridge -/

private lemma strictMonoOn_rpow_one_div {d : ℝ} (hd : 0 < d) :
    StrictMonoOn (fun x : ℝ ↦ x ^ (1 / d)) (Ici 0) := fun _ hx _ _ hxy ↦
  Real.rpow_lt_rpow hx hxy (one_div_pos.mpr hd)

/-- Joint law of the $n$ greedy matched edge costs $(\widetilde{Y}_1, \dots, \widetilde{Y}_n)$ in
$K_{n,n}^{\mathrm{Wei}}$ equals the law of $(Y_1^{1/d}, \dots, Y_n^{1/d})$ under
`expResampleMeasure n` (equation (1.9)). -/
theorem map_sortedMatchedCost_weibullMeasure_eq {d : ℝ} (hd : 0 < d) (n : ℕ) :
    (bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) n).map
        (fun ω (k : Fin n) ↦ sortedMatchedCost ω (k.1 + 1)) =
      (expResampleMeasure n).map (fun ω' (k : Fin n) ↦ weibullMatchedCost d (k.1 + 1) ω') := by
  have hexp : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hwei : IsProbabilityMeasure (TauCeti.Probability.weibullMeasure d 1) :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure hd one_pos
  let g : ℝ → ℝ := fun x ↦ x ^ (1 / d)
  have hg_m : Measurable g := measurable_id.pow_const (1 / d)
  have hmap_g : (expMeasure 1).map g = TauCeti.Probability.weibullMeasure d 1 :=
    map_rpow_expMeasure_one hd
  have hsigma : SigmaFinite ((expMeasure 1).map g) := by rw [hmap_g]; infer_instance
  have hbipart : bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) n =
      (bipartiteCostMeasure (expMeasure 1) n).map (fun ω e ↦ g (ω e)) := by
    rw [bipartiteCostMeasure_def, bipartiteCostMeasure_def, ← hmap_g,
      Measure.pi_map_pi fun _ ↦ hg_m.aemeasurable]
  have hm_coord : Measurable (fun (ω : Fin n × Fin n → ℝ) e ↦ g (ω e)) :=
    Measurable.of_eval fun e ↦ hg_m.comp (measurable_pi_apply e)
  have hm_vec : Measurable (fun (y : Fin n → ℝ) (k : Fin n) ↦ g (y k)) :=
    Measurable.of_eval fun k ↦ hg_m.comp (measurable_pi_apply k)
  change (bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) n).map (sortedVec n) = _
  rw [hbipart, Measure.map_map (measurable_sortedVec n) hm_coord]
  have hae_pos : ∀ᵐ ω ∂bipartiteCostMeasure (expMeasure 1) n,
      ∀ e : Fin n × Fin n, ω e ∈ Ici (0 : ℝ) := by
    rw [bipartiteCostMeasure_def, ae_all_iff]
    intro e
    filter_upwards [(measurePreserving_eval (fun _ : Fin n × Fin n ↦ expMeasure 1)
      e).quasiMeasurePreserving.ae (TauCeti.Probability.ae_pos_expMeasure 1)] with ω hω using hω.le
  have hae_congr : ((sortedVec n) ∘ (fun (ω : Fin n × Fin n → ℝ) e ↦ g (ω e))) =ᵐ[
      bipartiteCostMeasure (expMeasure 1) n]
      ((fun (y : Fin n → ℝ) (k : Fin n) ↦ g (y k)) ∘ sortedVec n) := by
    filter_upwards [hae_pos] with ω hω
    ext k
    exact sortedMatchedCost_comp_of_strictMonoOn (strictMonoOn_rpow_one_div hd) hω
      (by omega) (by omega)
  rw [Measure.map_congr hae_congr, ← Measure.map_map hm_vec (measurable_sortedVec n),
    show sortedVec n = fun ω (k : Fin n) ↦ sortedMatchedCost ω (k.1 + 1) from rfl,
    map_sortedMatchedCost_expMeasure_eq n,
    Measure.map_map hm_vec (Measurable.of_eval fun k ↦ measurable_expMatchedCost (k.1 + 1))]
  congr 1; funext ω' k
  exact (weibullMatchedCost_def d (k.1 + 1) ω').symm

/-- Rewrites a sum over `Finset.Icc 1 n` as a sum over `Fin n` shifted by `+ 1`. -/
theorem sum_Icc_one_eq_sum_fin {n : ℕ} (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 n, f k = ∑ i : Fin n, f (i.1 + 1) := by
  refine Finset.sum_bij (fun k hk ↦ ⟨k - 1, by rw [Finset.mem_Icc] at hk; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun k₁ hk₁ k₂ hk₂ h ↦ by
      rw [Finset.mem_Icc] at hk₁ hk₂
      have hv := congrArg Fin.val h; dsimp at hv; omega)
    (fun i _ ↦ ⟨i.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ext; simp⟩)
    (fun k hk ↦ by rw [Finset.mem_Icc] at hk; dsimp; congr 1; omega)

/-- Law of the Weibull$(d)$ total matching cost $C_{n,n}^{\mathrm{Wei}}$ equals the law of
$\sum_{k=1}^n \widetilde{Y}_k$ under `expResampleMeasure n`. -/
theorem map_totalMatchingCost_weibullMeasure_eq {d : ℝ} (hd : 0 < d) (n : ℕ) :
    (bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) n).map totalMatchingCost =
      (expResampleMeasure n).map (fun ω' ↦ ∑ k ∈ Finset.Icc 1 n, weibullMatchedCost d k ω') := by
  let sumFin : (Fin n → ℝ) → ℝ := fun y ↦ ∑ i : Fin n, y i
  have hm_sum : Measurable sumFin :=
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i
  have h1 : totalMatchingCost (n := n) = sumFin ∘ sortedVec n := by
    funext ω; rw [totalMatchingCost_def, sum_Icc_one_eq_sum_fin]; rfl
  have h2 : (fun ω' : ExpResampleSample n ↦ ∑ k ∈ Finset.Icc 1 n, weibullMatchedCost d k ω') =
      sumFin ∘ (fun ω' (k : Fin n) ↦ weibullMatchedCost d (k.1 + 1) ω') := by
    funext ω'; rw [sum_Icc_one_eq_sum_fin]; rfl
  rw [h1, h2, ← Measure.map_map hm_sum (measurable_sortedVec n),
    show sortedVec n = fun ω (k : Fin n) ↦ sortedMatchedCost ω (k.1 + 1) from rfl,
    map_sortedMatchedCost_weibullMeasure_eq hd n,
    Measure.map_map hm_sum (Measurable.of_eval fun k ↦ measurable_weibullMatchedCost d (k.1 + 1))]

/-- Equality in distribution $C_{n,n}^{\mathrm{Wei}} \stackrel{d}{=} \sum_{k=1}^n \widetilde{Y}_k$
for $d > 0$ and all $n \in \mathbb{N}$. -/
theorem identDistrib_totalMatchingCost_weibullMeasure {d : ℝ} (hd : 0 < d) (n : ℕ) :
    IdentDistrib totalMatchingCost
      (fun ω' ↦ ∑ k ∈ Finset.Icc 1 n, weibullMatchedCost d k ω')
      (bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) n)
      (expResampleMeasure n) :=
  ⟨measurable_totalMatchingCost.aemeasurable,
   (Finset.measurable_sum _ fun k _ ↦ measurable_weibullMatchedCost d k).aemeasurable,
   map_totalMatchingCost_weibullMeasure_eq hd n⟩

end Papers.arxiv_2510_22701
