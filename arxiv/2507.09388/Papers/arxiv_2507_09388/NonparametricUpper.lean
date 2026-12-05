module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Tony Cai, Abhinav Chakraborty, Yichen
   Wang, "Optimal Differentially Private Ranking from Pairwise Comparisons", arXiv:2507.09388v1,
   https://arxiv.org/abs/2507.09388v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2507_09388.Defs

import PaperLib.Probability.Concentration.Bennett
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Tail

/-!
# Nonparametric Ranking Upper Bounds under Edge and Individual Differential Privacy

Proves high-probability accuracy guarantees for the noisy win-count ranking algorithms under edge
DP (Theorem 2.3, Corollary 2.2 exact recovery, non-vacuity, and full-ranking separation
impossibility) and individual DP (Theorem 3.3, exact recovery, and full-ranking union bound) for
*Optimal Differentially Private Ranking from Pairwise Comparisons* (`arXiv:2507.09388v1`).

## Main declarations

- `Papers.arxiv_2507_09388.laplacePiMeasure_coord_tail`,
  `Papers.arxiv_2507_09388.laplacePiMeasure_max_tail`: Laplace coordinate and max-norm tails.
- `Papers.arxiv_2507_09388.integral_edgeWinCount`, `edgeWinCount_concentration_coord`,
  `edgeWinCount_concentration_all`, `edge_nonparam_upper_bound`, `edge_nonparam_exact_recovery`,
  `edge_nonparam_exact_recovery_nonvacuous`, `edge_nonparam_full_ranking_sep_unsatisfiable`,
  `edge_nonparam_full_ranking_sep_unsatisfiable_eventually`: edge-DP win-count concentration,
  Theorem 2.3, Corollary 2.2, and all-cuts separation impossibility.
- `Papers.arxiv_2507_09388.integral_drawWinIndicator`, `integral_indivWinCount`,
  `indivWinCount_concentration_coord`, `indivWinCount_concentration_all`,
  `indiv_nonparam_upper_bound_of_scale`, `indiv_nonparam_upper_bound`,
  `indiv_nonparam_exact_recovery`, `indiv_nonparam_full_ranking`: individual-DP win-count
  concentration and Theorem 3.3 (for any noise scale `0 < b ≤ 2 * L / ε`).

## Source correspondence

From `arXiv:2507.09388v1`:
- `2_Edge_Privacy.tex` & `6_Proofs_Edge_Privacy.tex`: Theorem 2.3, Corollary 2.2
  (`2_Edge_Privacy.tex:232-238`, exact top-$k$ recovery for `m = 0`), and the full-ranking
  all-cuts separation remark (`2_Edge_Privacy.tex:239-240`).
- `3_Individual_Privacy.tex` & `7_Proofs_Individual_Privacy.tex`: Theorem 3.3
  (`\label{thm: individual ranking nonparametric upper bound}`, tolerance `u` and exact recovery
  `u = 0`) and full-ranking union bound (`3_Individual_Privacy.tex`, lines 197–199).

## Formalization notes

- In `2_Edge_Privacy.tex:239-240`, requiring the edge-DP exact-recovery separation
  $\tau_{(k)} - \tau_{(k+1)} \ge C (\sqrt{\log n / (n p)} + \log n / (n p \varepsilon))$ at
  every cut $k \in \{1, \dots, n - 1\}$ is unsatisfiable for every $C \ge 1$ and $n \ge 2$
  (`edge_nonparam_full_ranking_sep_unsatisfiable`), and for every $C > 0$ and all sufficiently
  large $n$ (`edge_nonparam_full_ranking_sep_unsatisfiable_eventually`), whereas Corollary 2.2
  for a single cut is non-vacuous (`edge_nonparam_exact_recovery_nonvacuous`).
- Algorithm 3 (`3_Individual_Privacy.tex`, line 163) specifies Laplace scale `L / ε`, whereas
  individual-DP sensitivity of the win-count vector is `2 * L`. Theorem 3.3 is proved for any
  scale `0 < b ≤ 2 * L / ε` in `indiv_nonparam_upper_bound_of_scale` and specialized to
  `2 * L / ε` in `indiv_nonparam_upper_bound`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set Finset
open scoped BigOperators ENNReal

namespace Papers.arxiv_2507_09388

/-! ### Shared elementary and concentration helpers -/

private lemma exp_neg_six_mul_log {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (-6 * Real.log n) = (n : ℝ) ^ (-6 : ℤ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [show (-6 : ℝ) * Real.log n = -((6 : ℕ) * Real.log n) by norm_num, Real.exp_neg,
    Real.exp_nat_mul, Real.exp_log hn_pos, show (-6 : ℤ) = -(6 : ℕ) by rfl, zpow_neg, zpow_natCast]

private lemma mul_zpow_pred {n : ℕ} (hn : 1 ≤ n) (z : ℤ) :
    (n : ℝ) * (n : ℝ) ^ (z - 1) = (n : ℝ) ^ z := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [show z - 1 = -1 + z by ring, zpow_add₀ hn0, zpow_neg_one, ← mul_assoc,
    mul_inv_cancel₀ hn0, one_mul]

private lemma mul_sqrt_div_eq_sqrt_mul {a b : ℝ} (ha : 0 < a) :
    a * Real.sqrt (b / a) = Real.sqrt (a * b) := by
  calc a * Real.sqrt (b / a) = Real.sqrt (a ^ 2) * Real.sqrt (b / a) := by rw [Real.sqrt_sq ha.le]
    _ = Real.sqrt (a ^ 2 * (b / a)) := (Real.sqrt_mul (sq_nonneg a) _).symm
    _ = Real.sqrt (a * b) := by congr 1; field_simp [ha.ne']

private lemma log_le_sqrt_of_mul_sqrt_div_le_one {a b c : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hc : c * Real.sqrt (b / a) ≤ 1) : c * b ≤ Real.sqrt (a * b) := by
  have hprod : Real.sqrt (b / a) * Real.sqrt (a * b) = b := by
    rw [← Real.sqrt_mul (div_nonneg hb ha.le),
      show b / a * (a * b) = b ^ 2 by field_simp [ha.ne'], Real.sqrt_sq hb]
  have hmul := mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg (a * b))
  rwa [mul_assoc, hprod, one_mul] at hmul

private lemma measureReal_exists_fin_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} (hn : 1 ≤ n) {P : Fin n → Ω → Prop} {c : ℝ}
    (h : ∀ i : Fin n, μ.real { ω | P i ω } ≤ c * (n : ℝ) ^ (-6 : ℤ)) :
    μ.real { ω | ∃ i : Fin n, P i ω } ≤ c * (n : ℝ) ^ (-5 : ℤ) := by
  rw [show { ω | ∃ i : Fin n, P i ω } = ⋃ i : Fin n, { ω | P i ω } by ext; simp]
  calc μ.real (⋃ i : Fin n, { ω | P i ω })
      ≤ ∑ i : Fin n, μ.real { ω | P i ω } := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : Fin n, c * (n : ℝ) ^ (-6 : ℤ) := Finset.sum_le_sum fun i _ ↦ h i
    _ = c * ((n : ℝ) * (n : ℝ) ^ ((-5 : ℤ) - 1)) := by norm_num; ring
    _ = c * (n : ℝ) ^ (-5 : ℤ) := by rw [mul_zpow_pred hn (-5)]

private lemma gapAt_le_sub_of_mem_not_mem {n k m : ℕ} {v : Fin n → ℝ}
    (hk : m < k) (hkn : k + m < n) {a b : Fin n}
    (ha : a ∈ topKSet v (k - m)) (hb : b ∉ topKSet v (k + m)) :
    gapAt v k m hk hkn ≤ v a - v b := by
  have ha' := orderStat_le_of_mem_topKSet v (by omega) (by omega) ha
  have hb' := le_orderStat_of_not_mem_topKSet v hkn hb
  rw [show (⟨k - m - 1, by omega⟩ : Fin n) = ⟨k - 1 - m, by omega⟩ from Fin.ext (by dsimp; omega)]
    at ha'
  rw [gapAt_def]; linarith

private lemma sum_pair_incident {n : ℕ} (ρ : Fin n → Fin n → ℝ) (i : Fin n) :
    ∑ e : Pair n, (if e.fst = i then ρ i e.snd else if e.snd = i then ρ i e.fst else 0) =
      ∑ j ∈ Finset.univ.erase i, ρ i j := by
  have hsplit : ∀ e : Pair n,
      (if e.fst = i then ρ i e.snd else if e.snd = i then ρ i e.fst else 0) =
        (if e.fst = i then ρ i e.snd else 0) + (if e.snd = i then ρ i e.fst else 0) := fun e ↦ by
    by_cases h1 : e.fst = i
    · simp only [h1, h1 ▸ e.ne.symm, ↓reduceIte, add_zero]
    · simp only [h1, ↓reduceIte, zero_add]
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_filter]
  have hgt : ∑ e ∈ Finset.univ.filter (fun e : Pair n ↦ e.fst = i), ρ i e.snd =
      ∑ j ∈ Finset.univ.filter (i < ·), ρ i j :=
    Finset.sum_bij (fun e _ ↦ e.snd)
      (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2 ▸ e.lt⟩)
      (fun _ h1 _ h2 hq ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pair.fst_def, Pair.snd_def] at *
        exact Subtype.ext (Prod.ext (h1.trans h2.symm) hq))
      (fun j hj ↦ ⟨⟨(i, j), (Finset.mem_filter.mp hj).2⟩, by simp, by simp⟩) (fun _ _ ↦ rfl)
  have hlt : ∑ e ∈ Finset.univ.filter (fun e : Pair n ↦ e.snd = i), ρ i e.fst =
      ∑ j ∈ Finset.univ.filter (· < i), ρ i j :=
    Finset.sum_bij (fun e _ ↦ e.fst)
      (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2 ▸ e.lt⟩)
      (fun _ h1 _ h2 hq ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pair.fst_def, Pair.snd_def] at *
        exact Subtype.ext (Prod.ext hq (h1.trans h2.symm)))
      (fun j hj ↦ ⟨⟨(j, i), (Finset.mem_filter.mp hj).2⟩, by simp, by simp⟩) (fun _ _ ↦ rfl)
  have hdisj : Disjoint (Finset.univ.filter (i < ·)) (Finset.univ.filter (· < i)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have hunion : Finset.univ.filter (i < ·) ∪ Finset.univ.filter (· < i) = Finset.univ.erase i := by
    ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, and_true]
    exact ⟨fun h ↦ h.elim ne_of_gt ne_of_lt, fun h ↦ (lt_or_gt_of_ne h).symm⟩
  rw [hgt, hlt, ← Finset.sum_union hdisj, hunion]

private lemma sum_erase_eq_mul_avgWinProb_sub {n : ℕ} {ρ : Fin n → Fin n → ℝ}
    (hn : 1 ≤ n) (hρ : IsPairwiseProbMatrix ρ) (i : Fin n) :
    ∑ j ∈ Finset.univ.erase i, ρ i j = (n : ℝ) * avgWinProb ρ i - 1 / 2 := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hsum := Finset.sum_erase_add Finset.univ (fun j ↦ ρ i j) (Finset.mem_univ i)
  rw [avgWinProb_def, ← mul_assoc, mul_inv_cancel₀ hn0, one_mul, ← hsum, hρ.diag i]; ring

private lemma sum_erase_le_sub_one {n : ℕ} {ρ : Fin n → Fin n → ℝ}
    (hn : 1 ≤ n) (hρ : IsPairwiseProbMatrix ρ) (i : Fin n) :
    ∑ j ∈ Finset.univ.erase i, ρ i j ≤ (n : ℝ) - 1 :=
  (Finset.sum_le_sum fun j _ ↦ hρ.le_one i j).trans_eq <| by
    simp [Finset.card_erase_of_mem (Finset.mem_univ i), Nat.cast_sub hn]

private lemma integral_pi_eval {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ e, MeasurableSpace (α e)] [∀ e, DiscreteMeasurableSpace (α e)]
    (μ : ∀ e, Measure (α e)) [∀ e, IsProbabilityMeasure (μ e)] (e : ι) (f : α e → ℝ) :
    ∫ ω, f (ω e) ∂(Measure.pi μ) = ∫ x, f x ∂(μ e) := by
  rw [← (measurePreserving_eval μ e).map_eq,
    integral_map (measurable_pi_apply e).aemeasurable Measurable.of_discrete.aestronglyMeasurable]

private lemma isFiniteMeasure_ofReal_smul_dirac {α : Type*} [MeasurableSpace α] (c : ℝ) (x : α) :
    IsFiniteMeasure (ENNReal.ofReal c • Measure.dirac x) :=
  ⟨by simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]; exact ENNReal.ofReal_lt_top⟩

private lemma bernstein_pi_indicator_tail {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ e, MeasurableSpace (α e)] [∀ e, DiscreteMeasurableSpace (α e)]
    (μ : ∀ e, Measure (α e)) [∀ e, IsProbabilityMeasure (μ e)]
    (f : ∀ e, α e → ℝ) (h01 : ∀ e x, f e x = 0 ∨ f e x = 1)
    {M V : ℝ} (hM : ∑ e, ∫ x, f e x ∂(μ e) = M) (hV : M ≤ V)
    {n : ℕ} (hn : 2 ≤ n) :
    (Measure.pi μ).real { ω | 4 * Real.sqrt (V * Real.log n) + 4 * Real.log n ≤
      |(∑ e, f e (ω e)) - M| } ≤ 2 * (n : ℝ) ^ (-6 : ℤ) := by
  let P := Measure.pi μ
  let X : ι → (∀ e, α e) → ℝ := fun e ↦ f e ∘ Function.eval e
  let Z : ι → (∀ e, α e) → ℝ := fun e ↦ (fun y ↦ y - P[X e]) ∘ X e
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hX01 : ∀ e ω, 0 ≤ X e ω ∧ X e ω ≤ 1 := fun e ω ↦ by
    rcases h01 e (ω e) with h | h <;> simp [X, h]
  have hXm : ∀ e, Measurable (X e) := fun e ↦ Measurable.of_discrete.comp (measurable_pi_apply e)
  have hIntX : ∀ e, Integrable (X e) P := fun e ↦
    Integrable.of_bound (hXm e).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hX01 e ω).1]; exact (hX01 e ω).2)
  have hmean_eq : ∀ e, P[X e] = ∫ x, f e x ∂(μ e) := fun e ↦ integral_pi_eval μ e (f e)
  have hmean_bd : ∀ e, 0 ≤ P[X e] ∧ P[X e] ≤ 1 := fun e ↦
    ⟨integral_nonneg fun ω ↦ (hX01 e ω).1,
      (integral_mono (hIntX e) (integrable_const 1) fun ω ↦ (hX01 e ω).2).trans_eq (by simp)⟩
  have hZ_indep : iIndepFun Z P :=
    (iIndepFun_pi fun _ ↦ Measurable.of_discrete.aemeasurable).comp
      (fun e y ↦ y - P[X e]) fun _ ↦ measurable_id.sub_const _
  have hZ_meas : ∀ e, AEMeasurable (Z e) P := fun e ↦ ((hXm e).sub_const _).aemeasurable
  have hZ_mean : ∀ e, P[Z e] = 0 := fun e ↦ by
    change ∫ ω, (X e ω - P[X e]) ∂P = 0
    rw [integral_sub (hIntX e) (integrable_const _), integral_const]; simp
  have hZ_bd : ∀ e, ∀ᵐ ω ∂P, |Z e ω| ≤ 1 := fun e ↦ ae_of_all _ fun ω ↦ abs_le.mpr
    ⟨by dsimp only [Z, Function.comp_apply]; linarith [(hX01 e ω).1, (hmean_bd e).2],
      by dsimp only [Z, Function.comp_apply]; linarith [(hX01 e ω).2, (hmean_bd e).1]⟩
  have hZ_L2 : ∀ e ∈ (Finset.univ : Finset ι), MemLp (Z e) 2 P := fun e _ ↦
    MemLp.of_bound (hZ_meas e).aestronglyMeasurable 1 (by simpa using hZ_bd e)
  set v : ℝ := ∑ e, ∫ ω, Z e ω ^ 2 ∂P
  set t : ℝ := 4 * Real.sqrt (V * Real.log n) + 4 * Real.log n
  have hv_le : v ≤ V := by
    have hvar : ∀ e, ∫ ω, Z e ω ^ 2 ∂P ≤ P[X e] := fun e ↦ by
      have hrew : ∀ ω, Z e ω ^ 2 = (X e ω - 2 * P[X e] * X e ω) + P[X e] ^ 2 := fun ω ↦ by
        dsimp only [Z, Function.comp_apply]
        have hsq : X e ω ^ 2 = X e ω := by rcases h01 e (ω e) with h | h <;> simp [X, h]
        nlinarith
      simp_rw [hrew]
      rw [integral_add (f := fun ω ↦ X e ω - 2 * P[X e] * X e ω) (g := fun _ ↦ P[X e] ^ 2)
          ((hIntX e).sub ((hIntX e).const_mul _)) (integrable_const _),
        integral_sub (hIntX e) ((hIntX e).const_mul _), integral_const_mul, integral_const]
      simp only [probReal_univ, smul_eq_mul, one_mul]; nlinarith [sq_nonneg (P[X e])]
    exact ((Finset.sum_le_sum fun e _ ↦ hvar e).trans_eq (by simp_rw [hmean_eq]; exact hM)).trans hV
  have hsum_eq : ∀ ω, ∑ e, Z e ω = (∑ e, f e (ω e)) - M := fun ω ↦ by
    change ∑ e, (X e ω - P[X e]) = (∑ e, f e (ω e)) - M
    rw [Finset.sum_sub_distrib]; simp_rw [hmean_eq]; rw [hM]; rfl
  simp_rw [← hsum_eq]
  have hv_nn : 0 ≤ v := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hV_nn : 0 ≤ V := hv_nn.trans hv_le
  have ht_pos : 0 < t := by positivity
  rcases hv_nn.eq_or_lt with hv0 | hv_pos
  · have hpos_z := hZ_indep.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero hZ_L2
      hv0.symm ht_pos
    have hneg_ind : iIndepFun (fun e ↦ Neg.neg ∘ Z e) P :=
      hZ_indep.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg
    have hneg_z := hneg_ind.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero
      (fun e he ↦ (hZ_L2 e he).neg) (by simpa only [Function.comp_apply, neg_sq] using hv0.symm)
      ht_pos
    simp only [Function.comp_apply, Finset.sum_neg_distrib] at hneg_z
    exact ((TauCeti.measureReal_le_abs_le_add).trans (by linarith)).trans
      (mul_nonneg (by norm_num) (zpow_nonneg (Nat.cast_nonneg n) _))
  · have hben := hZ_indep.measureReal_abs_sum_ge_le_two_mul_exp_bennettRate (s := Finset.univ)
      (b := 1) (ε := t) (fun e _ ↦ hZ_meas e) (fun e _ ↦ hZ_mean e) (fun e _ ↦ hZ_bd e)
      zero_lt_one hv_pos ht_pos.le
    have hbern := exp_neg_bennettRate_le_exp_neg_bernstein (b := 1) (v := v) (ε := t)
      zero_lt_one hv_pos ht_pos.le
    have hexp1 : -t ^ 2 / (2 * (v + 1 * t / 3)) ≤ -t ^ 2 / (2 * (V + t / 3)) := by
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by linarith)
    have hexp2 : -t ^ 2 / (2 * (V + t / 3)) ≤ -6 * Real.log n := by
      rw [neg_div, neg_mul, neg_le_neg_iff, le_div_iff₀ (by positivity : 0 < 2 * (V + t / 3))]
      have hsq := Real.sq_sqrt (mul_nonneg hV_nn hlog_pos.le)
      have hsn := mul_nonneg (Real.sqrt_nonneg (V * Real.log n)) hlog_pos.le
      dsimp only [t]; nlinarith [mul_nonneg hV_nn hlog_pos.le]
    calc P.real { ω | t ≤ |∑ e, Z e ω| }
        ≤ 2 * Real.exp (-(v / 1 ^ 2) * bennettRate (1 * t / v)) := hben
      _ ≤ 2 * Real.exp (-t ^ 2 / (2 * (v + 1 * t / 3))) := by gcongr
      _ ≤ 2 * Real.exp (-t ^ 2 / (2 * (V + t / 3))) := by gcongr
      _ ≤ 2 * Real.exp (-6 * Real.log n) := by gcongr
      _ = 2 * (n : ℝ) ^ (-6 : ℤ) := by rw [exp_neg_six_mul_log (by omega : 1 ≤ n)]

/-! ### Shared Laplace max-deviation tail bounds -/

/-- Coordinatewise two-sided tail bound for zero-mean product Laplace noise:
for `b > 0` and `t ≥ 0`, $\mathbb{P}(|W_i| > t) \le e^{-t / b}$. -/
theorem laplacePiMeasure_coord_tail {n : ℕ} {b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) (i : Fin n) :
    (laplacePiMeasure (0 : Fin n → ℝ) b).real { W | t < |W i| } ≤ Real.exp (-t / b) := by
  set ν := TauCeti.Probability.laplaceMeasure (0 : ℝ) b
  have _ := TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb 0
  have _ := isProbabilityMeasure_laplacePiMeasure hb (0 : Fin n → ℝ)
  have heval := laplacePiMeasure_map_eval hb (0 : Fin n → ℝ) i
  simp only [Pi.zero_apply] at heval
  have hmap : (laplacePiMeasure (0 : Fin n → ℝ) b).real { W | t < |W i| } =
      ν.real { x : ℝ | t < |x| } := by
    dsimp only [ν]
    rw [← heval, map_measureReal_apply (measurable_pi_apply i)
      (measurableSet_lt measurable_const continuous_abs.measurable)]; rfl
  have hsub : { x : ℝ | t < |x| } ⊆ Set.Iic (-t) ∪ Set.Ioi t := fun x hx ↦ by
    simp only [Set.mem_ofPred_eq, lt_abs] at hx
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioi]
    exact hx.elim Or.inr fun h ↦ Or.inl (by linarith)
  rw [hmap]
  calc ν.real { x : ℝ | t < |x| }
      ≤ ν.real (Set.Iic (-t) ∪ Set.Ioi t) := measureReal_mono hsub
    _ ≤ ν.real (Set.Iic (-t)) + ν.real (Set.Ioi t) := measureReal_union_le _ _
    _ = Real.exp ((-t - 0) / b) / 2 + Real.exp (-(t - 0) / b) / 2 := by
        rw [TauCeti.Probability.measureReal_Iic_laplaceMeasure_of_le hb (by linarith),
          TauCeti.Probability.measureReal_Ioi_laplaceMeasure hb ht]
    _ = Real.exp (-t / b) := by ring_nf

/-- Union-bound max-norm tail for i.i.d. zero-mean `Laplace(b)` noise:
for `n ≥ 2` and `b > 0`, $\mathbb{P}(\max_i |W_i| > 6 b \log n) \le n^{-5}$. -/
theorem laplacePiMeasure_max_tail {n : ℕ} {b : ℝ} (hn : 2 ≤ n) (hb : 0 < b) :
    (laplacePiMeasure (0 : Fin n → ℝ) b).real
      { W | ∃ i : Fin n, 6 * b * Real.log n < |W i| } ≤ (n : ℝ) ^ (-5 : ℤ) := by
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  simpa only [one_mul] using measureReal_exists_fin_le (μ := laplacePiMeasure (0 : Fin n → ℝ) b)
    (by omega : 1 ≤ n) (c := 1) (P := fun i W ↦ 6 * b * Real.log n < |W i|) fun i ↦
    (laplacePiMeasure_coord_tail hb (by positivity) i).trans_eq <| by
      rw [show -(6 * b * Real.log n) / b = -6 * Real.log n by field_simp [hb.ne'],
        exp_neg_six_mul_log (by omega : 1 ≤ n), one_mul]

private lemma noisy_topK_hamming_tail {D : Type*} [MeasurableSpace D] {n k u : ℕ}
    {μD : Measure D} [IsProbabilityMeasure μD] {N : D → Fin n → ℝ}
    {mean τ : Fin n → ℝ} {b scale gap devN : ℝ}
    (hn : 2 ≤ n) (hb : 0 < b) (hk : u < k) (hkn : k + u < n)
    (hscale : 0 ≤ scale) (hdiff : ∀ a j, mean a - mean j = scale * (τ a - τ j))
    (hgap : gap ≤ gapAt τ k u hk hkn) (hdom : 2 * devN + 12 * b * Real.log n ≤ scale * gap)
    (hconc : μD.real { d | ∃ i : Fin n, devN ≤ |N d i - mean i| } ≤ 2 * (n : ℝ) ^ (-5 : ℤ)) :
    (μD.prod (laplacePiMeasure (0 : Fin n → ℝ) b)).real
      { p | 2 * u < setHammingDist (topKSet (N p.1 + p.2) k) (topKSet τ k) } ≤
      3 * (n : ℝ) ^ (-5 : ℤ) := by
  have _ := isProbabilityMeasure_laplacePiMeasure hb (0 : Fin n → ℝ)
  let B_D : Set D := { d | ∃ i : Fin n, devN ≤ |N d i - mean i| }
  let B_W : Set (Fin n → ℝ) := { W | ∃ i : Fin n, 6 * b * Real.log n < |W i| }
  have hsub : { p : D × (Fin n → ℝ) | 2 * u < setHammingDist (topKSet (N p.1 + p.2) k)
      (topKSet τ k) } ⊆ (B_D ×ˢ Set.univ) ∪ (Set.univ ×ˢ B_W) := fun ⟨d, W⟩ hbad ↦ by
    by_contra hgood
    simp only [Set.mem_union, Set.mem_prod, Set.mem_univ, and_true, true_and, not_or] at hgood
    have hD : ∀ i, |N d i - mean i| < devN := fun i ↦ by_contra fun h ↦ hgood.1 ⟨i, not_lt.mp h⟩
    have hW : ∀ i, |W i| ≤ 6 * b * Real.log n := fun i ↦ by_contra fun h ↦ hgood.2 ⟨i, not_le.mp h⟩
    have hsep : ∀ a ∈ topKSet τ (k - u), ∀ j ∉ topKSet τ (k + u),
        (N d + W) j < (N d + W) a := fun a ha j hj ↦ by
      have hE : scale * gap ≤ mean a - mean j := by
        rw [hdiff a j]; exact mul_le_mul_of_nonneg_left
          (hgap.trans (gapAt_le_sub_of_mem_not_mem hk hkn ha hj)) hscale
      have := abs_lt.mp (hD a); have := abs_lt.mp (hD j)
      have := abs_le.mp (hW a); have := abs_le.mp (hW j)
      simp only [Pi.add_apply]; linarith
    exact not_lt_of_ge (setHammingDist_le_two_mul_of_strict_sep (by omega) (by omega)
      (isTopKSet_topKSet (N d + W) (by omega)) hsep) hbad
  calc (μD.prod (laplacePiMeasure (0 : Fin n → ℝ) b)).real
        { p | 2 * u < setHammingDist (topKSet (N p.1 + p.2) k) (topKSet τ k) }
      ≤ (μD.prod (laplacePiMeasure (0 : Fin n → ℝ) b)).real
          ((B_D ×ˢ Set.univ) ∪ (Set.univ ×ˢ B_W)) := measureReal_mono hsub
    _ ≤ (μD.prod (laplacePiMeasure (0 : Fin n → ℝ) b)).real (B_D ×ˢ Set.univ) +
          (μD.prod (laplacePiMeasure (0 : Fin n → ℝ) b)).real (Set.univ ×ˢ B_W) :=
        measureReal_union_le _ _
    _ = μD.real B_D + (laplacePiMeasure (0 : Fin n → ℝ) b).real B_W := by
        simp [measureReal_prod_prod]
    _ ≤ 2 * (n : ℝ) ^ (-5 : ℤ) + (n : ℝ) ^ (-5 : ℤ) :=
        add_le_add hconc (laplacePiMeasure_max_tail hn hb)
    _ = 3 * (n : ℝ) ^ (-5 : ℤ) := by ring

private lemma set_ne_eq_two_mul_zero_lt_hamming {Ω : Type*} {n k : ℕ}
    (score : Ω → Fin n → ℝ) (τ : Fin n → ℝ) :
    { ω : Ω | topKSet (score ω) k ≠ topKSet τ k } =
      { ω | 2 * 0 < setHammingDist (topKSet (score ω) k) (topKSet τ k) } := by
  ext ω
  simp only [Set.mem_ofPred_eq, mul_zero, Nat.pos_iff_ne_zero, ne_eq, setHammingDist_eq_zero_iff]

private lemma full_ranking_of_exact_recovery {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} (hn : 1 ≤ n) {score : Ω → Fin n → ℝ} {τ : Fin n → ℝ}
    (h : ∀ k, 1 ≤ k → k < n →
      μ.real { ω | topKSet (score ω) k ≠ topKSet τ k } ≤ 3 * (n : ℝ) ^ (-5 : ℤ)) :
    μ.real { ω | ∃ k, 1 ≤ k ∧ k < n ∧ topKSet (score ω) k ≠ topKSet τ k } ≤
      3 * (n : ℝ) ^ (-4 : ℤ) := by
  rw [show { ω | ∃ k, 1 ≤ k ∧ k < n ∧ topKSet (score ω) k ≠ topKSet τ k } =
      ⋃ k ∈ Finset.Ico 1 n, { ω | topKSet (score ω) k ≠ topKSet τ k } by
    ext ω; simp [Finset.mem_Ico, and_assoc]]
  calc μ.real (⋃ k ∈ Finset.Ico 1 n, { ω | topKSet (score ω) k ≠ topKSet τ k })
      ≤ ∑ k ∈ Finset.Ico 1 n, μ.real { ω | topKSet (score ω) k ≠ topKSet τ k } :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _k ∈ Finset.Ico 1 n, 3 * (n : ℝ) ^ (-5 : ℤ) :=
        Finset.sum_le_sum fun k hk ↦ h k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2
    _ ≤ (n : ℝ) * (3 * (n : ℝ) ^ (-5 : ℤ)) := by
        simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
        gcongr; exact_mod_cast Nat.sub_le n 1
    _ = 3 * ((n : ℝ) * (n : ℝ) ^ ((-4 : ℤ) - 1)) := by norm_num; ring
    _ = 3 * (n : ℝ) ^ (-4 : ℤ) := by rw [mul_zpow_pred hn (-4)]

/-! ### Edge-DP win-count concentration and Theorem 2.3 -/

private def edgeObsWin {n : ℕ} (i : Fin n) (e : Pair n) (o : EdgeObs) : ℝ :=
  if e.fst = i ∧ o = .firstWins then 1
  else if e.snd = i ∧ o = .secondWins then 1
  else 0

private def edgeWinProb {n : ℕ} (p : ℝ) (ρ : Fin n → Fin n → ℝ) (i : Fin n) (e : Pair n) : ℝ :=
  if e.fst = i then p * ρ i e.snd else if e.snd = i then p * ρ i e.fst else 0

private lemma integral_edgeObsWin {n : ℕ} {p : ℝ} {ρ : Fin n → Fin n → ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hρ : IsPairwiseProbMatrix ρ) (i : Fin n) (e : Pair n) :
    ∫ o, edgeObsWin i e o ∂(edgePairLaw p (ρ e.fst e.snd)) = edgeWinProb p ρ i e := by
  have _ := isFiniteMeasure_ofReal_smul_dirac (1 - p) EdgeObs.unobserved
  have _ := isFiniteMeasure_ofReal_smul_dirac (p * ρ e.fst e.snd) EdgeObs.firstWins
  have _ := isFiniteMeasure_ofReal_smul_dirac (p * (1 - ρ e.fst e.snd)) EdgeObs.secondWins
  rw [edgePairLaw_def, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_add_measure Integrable.of_finite Integrable.of_finite]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul,
    ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - p),
    ENNReal.toReal_ofReal (mul_nonneg hp0 (hρ.nonneg _ _)),
    ENNReal.toReal_ofReal (mul_nonneg hp0 (sub_nonneg.mpr (hρ.le_one _ _)))]
  by_cases h1 : e.fst = i
  · have h2 : e.snd ≠ i := h1 ▸ e.ne.symm
    simp only [edgeObsWin, edgeWinProb, h1, h2, ↓reduceIte, reduceCtorEq, and_false, and_true,
      mul_zero, add_zero, zero_add, mul_one]
  · by_cases h2 : e.snd = i
    · have hsym : 1 - ρ e.fst i = ρ i e.fst := by linarith [hρ.symm e.fst i]
      simp only [edgeObsWin, edgeWinProb, h1, h2, ↓reduceIte, reduceCtorEq, and_false, and_true,
        mul_zero, add_zero, zero_add, mul_one, hsym]
    · simp only [edgeObsWin, edgeWinProb, h1, h2, false_and, ↓reduceIte, mul_zero, add_zero]

private lemma sum_edgeWinProb {n : ℕ} {p : ℝ} {ρ : Fin n → Fin n → ℝ}
    (hn : 1 ≤ n) (hρ : IsPairwiseProbMatrix ρ) (i : Fin n) :
    ∑ e : Pair n, edgeWinProb p ρ i e = p * ((n : ℝ) * avgWinProb ρ i - 1 / 2) := by
  have hrew : ∀ e : Pair n, edgeWinProb p ρ i e =
      p * (if e.fst = i then ρ i e.snd else if e.snd = i then ρ i e.fst else 0) := fun e ↦ by
    simp only [edgeWinProb]; split_ifs <;> ring
  simp_rw [hrew, ← Finset.mul_sum, sum_pair_incident, sum_erase_eq_mul_avgWinProb_sub hn hρ i]

private lemma edgeWinCount_eq_sum_obs {n : ℕ} (Y : EdgeDataset n) (i : Fin n) :
    edgeWinCount Y i = ∑ e : Pair n, edgeObsWin i e (Y e) := by
  rw [edgeWinCount_def]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [edgeWinIndicator_def]; rfl

/-- Exact expected win count of item `i` under `edgeDataMeasure p ρ`:
$\mathbb{E}[N_i] = p (n \tau_i - 1/2)$. -/
theorem integral_edgeWinCount {n : ℕ} {p : ℝ} {ρ : Fin n → Fin n → ℝ}
    (hn : 1 ≤ n) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hρ : IsPairwiseProbMatrix ρ) (i : Fin n) :
    ∫ Y, edgeWinCount Y i ∂(edgeDataMeasure p ρ) = p * ((n : ℝ) * avgWinProb ρ i - 1 / 2) := by
  have _ : ∀ e : Pair n, IsProbabilityMeasure (edgePairLaw p (ρ e.fst e.snd)) :=
    fun e ↦ isProbabilityMeasure_edgePairLaw hp0 hp1 (hρ.nonneg _ _) (hρ.le_one _ _)
  have _ := isProbabilityMeasure_edgeDataMeasure hp0 hp1 hρ
  simp_rw [edgeWinCount_eq_sum_obs]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite, edgeDataMeasure_def]
  simp_rw [integral_pi_eval, integral_edgeObsWin hp0 hp1 hρ i]
  exact sum_edgeWinProb hn hρ i

/-- Coordinatewise Bernstein concentration for `edgeWinCount Y i` around its expectation. -/
theorem edgeWinCount_concentration_coord {n : ℕ} {p : ℝ} {ρ : Fin n → Fin n → ℝ}
    (hn : 2 ≤ n) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hρ : IsPairwiseProbMatrix ρ) (i : Fin n) :
    (edgeDataMeasure p ρ).real
      { Y | 4 * Real.sqrt ((n : ℝ) * p * Real.log n) + 4 * Real.log n ≤
        |edgeWinCount Y i - p * ((n : ℝ) * avgWinProb ρ i - 1 / 2)| } ≤
      2 * (n : ℝ) ^ (-6 : ℤ) := by
  have _ : ∀ e : Pair n, IsProbabilityMeasure (edgePairLaw p (ρ e.fst e.snd)) :=
    fun e ↦ isProbabilityMeasure_edgePairLaw hp0 hp1 (hρ.nonneg _ _) (hρ.le_one _ _)
  have hM : ∑ e : Pair n, ∫ o, edgeObsWin i e o ∂(edgePairLaw p (ρ e.fst e.snd)) =
      p * ((n : ℝ) * avgWinProb ρ i - 1 / 2) := by
    simp_rw [integral_edgeObsWin hp0 hp1 hρ i]; exact sum_edgeWinProb (by omega) hρ i
  have hV : p * ((n : ℝ) * avgWinProb ρ i - 1 / 2) ≤ (n : ℝ) * p := by
    have : (n : ℝ) * avgWinProb ρ i - 1 / 2 ≤ n := by
      nlinarith [(avgWinProb_mem_Icc hρ i).2, Nat.cast_nonneg (α := ℝ) n]
    nlinarith
  rw [edgeDataMeasure_def]
  simpa only [edgeWinCount_eq_sum_obs] using
    bernstein_pi_indicator_tail (fun e : Pair n ↦ edgePairLaw p (ρ e.fst e.snd))
      (edgeObsWin i) (fun _ _ ↦ by simp only [edgeObsWin]; split_ifs <;> simp) hM hV hn

/-- Simultaneous Bernstein concentration across all `n` items under `edgeDataMeasure p ρ`. -/
theorem edgeWinCount_concentration_all {n : ℕ} {p : ℝ} {ρ : Fin n → Fin n → ℝ}
    (hn : 2 ≤ n) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hρ : IsPairwiseProbMatrix ρ) :
    (edgeDataMeasure p ρ).real
      { Y | ∃ i : Fin n, 4 * Real.sqrt ((n : ℝ) * p * Real.log n) + 4 * Real.log n ≤
        |edgeWinCount Y i - p * ((n : ℝ) * avgWinProb ρ i - 1 / 2)| } ≤
      2 * (n : ℝ) ^ (-5 : ℤ) :=
  measureReal_exists_fin_le (by omega) fun i ↦ edgeWinCount_concentration_coord hn hp0 hp1 hρ i

/-- **Theorem 2.3 (Edge-DP nonparametric top-$k$ recovery upper bound)**:
under `NonparamClass` separation `C * (√(log n / (n * p)) + log n / (n * p * ε))` with `C ≥ 24`,
Algorithm 2 recovers `topKSet (avgWinProb ρ) k` within Hamming distance `2 * m` with failure
probability at most `3 * n ^ (-5 : ℤ)`. -/
theorem edge_nonparam_upper_bound {n k m : ℕ} {p ε C : ℝ} {ρ : Fin n → Fin n → ℝ}
    (hn : 2 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1) (hε : 0 < ε) (hC : 24 ≤ C)
    (hk : m < k) (hkn : k + m < n)
    (hρ : ρ ∈ NonparamClass n k m hk hkn
      (C * (Real.sqrt (Real.log n / ((n : ℝ) * p)) + Real.log n / ((n : ℝ) * p * ε)))) :
    ((edgeDataMeasure p ρ).prod (laplacePiMeasure (0 : Fin n → ℝ) (2 / ε))).real
      { pYW | 2 * m < setHammingDist (topKSet (edgeWinCount pYW.1 + pYW.2) k)
        (topKSet (avgWinProb ρ) k) } ≤ 3 * (n : ℝ) ^ (-5 : ℤ) := by
  rcases mem_nonparamClass_iff.mp hρ with ⟨hmat, hgap⟩
  have hgap_le_one := gap_le_one_of_mem_nonparamClass hρ
  have _ := isProbabilityMeasure_edgeDataMeasure hp0.le hp1 hmat
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnp_pos : 0 < (n : ℝ) * p := mul_pos hn_pos hp0
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hlog_le : 24 * Real.log n ≤ Real.sqrt ((n : ℝ) * p * Real.log n) :=
    log_le_sqrt_of_mul_sqrt_div_le_one hnp_pos hlog_nn <| by
      have : 0 ≤ Real.log n / ((n : ℝ) * p * ε) := by positivity
      nlinarith [Real.sqrt_nonneg (Real.log n / ((n : ℝ) * p))]
  have hdom : 2 * (4 * Real.sqrt ((n : ℝ) * p * Real.log n) + 4 * Real.log n) +
      12 * (2 / ε) * Real.log n ≤ ((n : ℝ) * p) *
        (C * (Real.sqrt (Real.log n / ((n : ℝ) * p)) + Real.log n / ((n : ℝ) * p * ε))) := by
    have hdiv : (n : ℝ) * p * (Real.log n / ((n : ℝ) * p * ε)) = Real.log n / ε := by
      field_simp [hnp_pos.ne', hε.ne']
    have hW : 12 * (2 / ε) * Real.log n = 24 * (Real.log n / ε) := by ring
    calc 2 * (4 * Real.sqrt ((n : ℝ) * p * Real.log n) + 4 * Real.log n) +
            12 * (2 / ε) * Real.log n
        ≤ C * (Real.sqrt ((n : ℝ) * p * Real.log n) + Real.log n / ε) := by
          nlinarith [Real.sqrt_nonneg ((n : ℝ) * p * Real.log n), div_nonneg hlog_nn hε.le]
      _ = ((n : ℝ) * p) *
          (C * (Real.sqrt (Real.log n / ((n : ℝ) * p)) + Real.log n / ((n : ℝ) * p * ε))) := by
          rw [← mul_sqrt_div_eq_sqrt_mul hnp_pos, ← hdiv]; ring
  exact noisy_topK_hamming_tail hn (div_pos (by norm_num) hε) hk hkn hnp_pos.le
    (fun _ _ ↦ by ring) hgap hdom (edgeWinCount_concentration_all hn hp0.le hp1 hmat)

/-- **Corollary 2.2 (`2_Edge_Privacy.tex:232-238`, exact top-$k$ recovery for $m = 0$)**:
specializes Theorem 2.3 to $m = 0$, recovering `topKSet (avgWinProb ρ) k` exactly with failure
probability at most `3 * n ^ (-5 : ℤ)` for `C ≥ 24`. -/
theorem edge_nonparam_exact_recovery {n k : ℕ} {p ε C : ℝ} {ρ : Fin n → Fin n → ℝ}
    (hn : 2 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1) (hε : 0 < ε) (hC : 24 ≤ C)
    (hk : 0 < k) (hkn : k < n)
    (hρ : ρ ∈ NonparamClass n k 0 hk hkn
      (C * (Real.sqrt (Real.log n / ((n : ℝ) * p)) + Real.log n / ((n : ℝ) * p * ε)))) :
    ((edgeDataMeasure p ρ).prod (laplacePiMeasure (0 : Fin n → ℝ) (2 / ε))).real
      { pYW | topKSet (edgeWinCount pYW.1 + pYW.2) k ≠ topKSet (avgWinProb ρ) k } ≤
      3 * (n : ℝ) ^ (-5 : ℤ) := by
  rw [set_ne_eq_two_mul_zero_lt_hamming (fun pYW : EdgeDataset n × (Fin n → ℝ) ↦
    edgeWinCount pYW.1 + pYW.2)]
  exact edge_nonparam_upper_bound hn hp0 hp1 hε hC hk hkn hρ

private lemma one_half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have h1 : (1 / 2 : ℝ) < Real.exp (-1 / 2 : ℝ) := by
    have hlt := Real.add_one_lt_exp (show (-1 / 2 : ℝ) ≠ 0 by norm_num)
    linarith
  have h2 : Real.exp (1 / 2 : ℝ) < 2 := by
    have hmul := mul_lt_mul_of_pos_right h1 (Real.exp_pos (1 / 2 : ℝ))
    rw [← Real.exp_add, show (-1 / 2 : ℝ) + (1 / 2 : ℝ) = 0 by ring, Real.exp_zero] at hmul
    linarith
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr h2

private lemma sum_range_sub_rev (f : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ Finset.range m, (f j - f (j + 1)) = f 0 - f m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; ring

private lemma avgWinProb_bounds {n : ℕ} {ρ : Fin n → Fin n → ℝ}
    (hn : 1 ≤ n) (hρ : IsPairwiseProbMatrix ρ) (i : Fin n) :
    1 / (2 * (n : ℝ)) ≤ avgWinProb ρ i ∧ avgWinProb ρ i ≤ 1 - 1 / (2 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have heq := sum_erase_eq_mul_avgWinProb_sub hn hρ i
  have hlo : 0 ≤ ∑ j ∈ Finset.univ.erase i, ρ i j :=
    Finset.sum_nonneg fun j _ ↦ hρ.nonneg i j
  have hhi : ∑ j ∈ Finset.univ.erase i, ρ i j ≤ (n : ℝ) - 1 :=
    sum_erase_le_sub_one hn hρ i
  constructor
  · have h1 : 1 / 2 ≤ (n : ℝ) * avgWinProb ρ i := by linarith
    calc 1 / (2 * (n : ℝ)) = (1 / 2) / (n : ℝ) := by ring
      _ ≤ ((n : ℝ) * avgWinProb ρ i) / (n : ℝ) := div_le_div_of_nonneg_right h1 hn_pos.le
      _ = avgWinProb ρ i := mul_div_cancel_left₀ _ hn_pos.ne'
  · have h2 : (n : ℝ) * avgWinProb ρ i ≤ (n : ℝ) - 1 / 2 := by linarith
    calc avgWinProb ρ i = ((n : ℝ) * avgWinProb ρ i) / (n : ℝ) :=
          (mul_div_cancel_left₀ _ hn_pos.ne').symm
      _ ≤ ((n : ℝ) - 1 / 2) / (n : ℝ) := div_le_div_of_nonneg_right h2 hn_pos.le
      _ = 1 - 1 / (2 * (n : ℝ)) := by field_simp [hn_pos.ne']

private lemma gap_le_inv_of_all_cuts {n : ℕ} {gap : ℝ} {ρ : Fin n → Fin n → ℝ} (hn : 2 ≤ n)
    (hρ : ∀ (k : ℕ) (hk : 0 < k) (hkn : k < n), ρ ∈ NonparamClass n k 0 hk hkn gap) :
    gap ≤ 1 / (n : ℝ) := by
  have hmat : IsPairwiseProbMatrix ρ := (mem_nonparamClass_iff.mp (hρ 1 zero_lt_one (by omega))).1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast (by omega : 0 < n - 1)
  let f : ℕ → ℝ := fun j ↦ if hj : j < n then orderStat (avgWinProb ρ) ⟨j, hj⟩ else 0
  have hterm : ∀ j ∈ Finset.range (n - 1), gap ≤ f j - f (j + 1) := fun j hj ↦ by
    have hjlt : j < n - 1 := Finset.mem_range.mp hj
    have hgap := (mem_nonparamClass_iff.mp (hρ (j + 1) (Nat.succ_pos j) (by omega))).2
    rw [gapAt_def] at hgap
    have h1 : f j = orderStat (avgWinProb ρ) ⟨j + 1 - 1 - 0, by omega⟩ := by
      simp only [f, show j < n by omega, ↓reduceDIte]
      exact congrArg (orderStat (avgWinProb ρ)) (Fin.ext (by dsimp))
    have h2 : f (j + 1) = orderStat (avgWinProb ρ) ⟨j + 1 + 0, by omega⟩ := by
      simp only [f, show j + 1 < n by omega, ↓reduceDIte]
    rw [h1, h2]
    exact hgap
  have hsum_lo : ((n - 1 : ℕ) : ℝ) * gap ≤ ∑ j ∈ Finset.range (n - 1), (f j - f (j + 1)) := by
    calc ((n - 1 : ℕ) : ℝ) * gap = ∑ _j ∈ Finset.range (n - 1), gap := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range (n - 1), (f j - f (j + 1)) := Finset.sum_le_sum hterm
  have htele : ∑ j ∈ Finset.range (n - 1), (f j - f (j + 1)) = f 0 - f (n - 1) :=
    sum_range_sub_rev f (n - 1)
  have hf0 : f 0 ≤ 1 - 1 / (2 * (n : ℝ)) := by
    simp only [f, show 0 < n by omega, ↓reduceDIte, orderStat_def]
    exact (avgWinProb_bounds (by omega) hmat _).2
  have hfn1 : 1 / (2 * (n : ℝ)) ≤ f (n - 1) := by
    simp only [f, show n - 1 < n by omega, ↓reduceDIte, orderStat_def]
    exact (avgWinProb_bounds (by omega) hmat _).1
  have hbound : ((n - 1 : ℕ) : ℝ) * gap ≤ ((n - 1 : ℕ) : ℝ) * (1 / (n : ℝ)) := by
    have hsub_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hrhs : (1 - 1 / (2 * (n : ℝ))) - 1 / (2 * (n : ℝ)) =
        ((n - 1 : ℕ) : ℝ) * (1 / (n : ℝ)) := by
      rw [hsub_cast]; field_simp [hn_pos.ne']; ring
    linarith [hsum_lo, htele, hf0, hfn1]
  exact le_of_mul_le_mul_left hbound hn1_pos

/-- **Edge-DP nonparametric full-ranking separation impossibility (`2_Edge_Privacy.tex:239-240`)**:
for every $n \ge 2$, $0 < p \le 1$, $\varepsilon > 0$, and $C \ge 1$, no pairwise probability
matrix $\rho$ satisfies the all-cuts separation condition
$\tau_{(k)} - \tau_{(k+1)} \ge C (\sqrt{\log n / (n p)} + \log n / (n p \varepsilon))$
for all $k \in \{1, \dots, n - 1\}$, because telescoping the $n - 1$ gaps is bounded by
$(n - 1) / n$ whereas $(n - 1) C \sqrt{\log n / n} > (n - 1) / n$ for all $n \ge 2$. -/
theorem edge_nonparam_full_ranking_sep_unsatisfiable {n : ℕ} {p ε C : ℝ}
    (hn : 2 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1) (hε : 0 < ε) (hC : 1 ≤ C) :
    ¬ ∃ ρ : Fin n → Fin n → ℝ,
      ∀ (k : ℕ) (hk : 0 < k) (hkn : k < n),
        ρ ∈ NonparamClass n k 0 hk hkn
          (C * (Real.sqrt (Real.log n / ((n : ℝ) * p)) + Real.log n / ((n : ℝ) * p * ε))) := by
  rintro ⟨ρ, hρ⟩
  have hgap_le := gap_le_inv_of_all_cuts hn hρ
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hlog2_le : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn_ge2
  have hlog_pos : 0 < Real.log n := lt_of_lt_of_le (by linarith [one_half_lt_log_two]) hlog2_le
  have hdiv_le : Real.log n / (n : ℝ) ≤ Real.log n / ((n : ℝ) * p) :=
    div_le_div_of_nonneg_left hlog_pos.le (mul_pos hn_pos hp0) (by nlinarith)
  have hrt_le : Real.sqrt (Real.log n / (n : ℝ)) ≤ Real.sqrt (Real.log n / ((n : ℝ) * p)) :=
    Real.sqrt_le_sqrt hdiv_le
  have hterm_pos : 0 < Real.log n / ((n : ℝ) * p * ε) := by positivity
  have hlt : Real.sqrt (Real.log n / (n : ℝ)) < 1 / (n : ℝ) := by
    have h1 : Real.sqrt (Real.log n / (n : ℝ)) <
        C * (Real.sqrt (Real.log n / ((n : ℝ) * p)) + Real.log n / ((n : ℝ) * p * ε)) := by
      nlinarith [Real.sqrt_nonneg (Real.log n / (n : ℝ))]
    exact h1.trans_le hgap_le
  have hsq : Real.log n / (n : ℝ) < (1 / (n : ℝ)) ^ 2 :=
    (Real.sqrt_lt' (by positivity)).mp hlt
  have hnlog : (n : ℝ) * Real.log n < 1 := by
    have hmul := mul_lt_mul_of_pos_left hsq (sq_pos_of_pos hn_pos)
    have hL : (n : ℝ) ^ 2 * (Real.log n / (n : ℝ)) = (n : ℝ) * Real.log n := by
      field_simp [hn_pos.ne']
    have hR : (n : ℝ) ^ 2 * (1 / (n : ℝ)) ^ 2 = 1 := by
      field_simp [hn_pos.ne']
    linarith
  have hge1 : (1 : ℝ) < (n : ℝ) * Real.log n := by
    nlinarith [one_half_lt_log_two, hlog2_le]
  linarith

/-- **Asymptotic edge-DP full-ranking separation impossibility (`2_Edge_Privacy.tex:239-240`)**:
for every $C > 0$, there exists $N_0 \ge 2$ such that for all $n \ge N_0$, $0 < p \le 1$, and
$\varepsilon > 0$, no pairwise probability matrix $\rho$ satisfies the all-cuts separation
condition $\tau_{(k)} - \tau_{(k+1)} \ge C (\sqrt{\log n / (n p)} + \log n / (n p \varepsilon))$
for every $k \in \{1, \dots, n - 1\}$. -/
theorem edge_nonparam_full_ranking_sep_unsatisfiable_eventually {C : ℝ} (hC : 0 < C) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ {n : ℕ}, N₀ ≤ n → ∀ {p ε : ℝ}, 0 < p → p ≤ 1 → 0 < ε →
      ¬ ∃ ρ : Fin n → Fin n → ℝ,
        ∀ (k : ℕ) (hk : 0 < k) (hkn : k < n),
          ρ ∈ NonparamClass n k 0 hk hkn
            (C * (Real.sqrt (Real.log n / ((n : ℝ) * p)) +
              Real.log n / ((n : ℝ) * p * ε))) := by
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / C ^ 2)
  refine ⟨max 2 M, le_max_left 2 M, fun {n} hn {p ε} hp0 hp1 hε ↦ ?_⟩
  rintro ⟨ρ, hρ⟩
  have hn2 : 2 ≤ n := (le_max_left 2 M).trans hn
  have hgap_le := gap_le_inv_of_all_cuts hn2 hρ
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hn_pos : (0 : ℝ) < n := by linarith
  have hlog2_le : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn_ge2
  have hlog_pos : 0 < Real.log n := lt_of_lt_of_le (by linarith [one_half_lt_log_two]) hlog2_le
  have hdiv_le : Real.log n / (n : ℝ) ≤ Real.log n / ((n : ℝ) * p) :=
    div_le_div_of_nonneg_left hlog_pos.le (mul_pos hn_pos hp0) (by nlinarith)
  have hrt_le : Real.sqrt (Real.log n / (n : ℝ)) ≤ Real.sqrt (Real.log n / ((n : ℝ) * p)) :=
    Real.sqrt_le_sqrt hdiv_le
  have hterm_pos : 0 < Real.log n / ((n : ℝ) * p * ε) := by positivity
  have hlt : C * Real.sqrt (Real.log n / (n : ℝ)) < 1 / (n : ℝ) := by
    have h1 : C * Real.sqrt (Real.log n / (n : ℝ)) <
        C * (Real.sqrt (Real.log n / ((n : ℝ) * p)) + Real.log n / ((n : ℝ) * p * ε)) :=
      mul_lt_mul_of_pos_left (by linarith) hC
    exact h1.trans_le hgap_le
  have hlt_rt : Real.sqrt (Real.log n / (n : ℝ)) < 1 / (C * (n : ℝ)) := by
    rw [lt_div_iff₀ (mul_pos hC hn_pos)]
    have hmul := mul_lt_mul_of_pos_right hlt hn_pos
    rw [one_div_mul_cancel hn_pos.ne'] at hmul
    calc Real.sqrt (Real.log n / (n : ℝ)) * (C * (n : ℝ))
        = C * Real.sqrt (Real.log n / (n : ℝ)) * (n : ℝ) := by ring
      _ < 1 := hmul
  have hsq : Real.log n / (n : ℝ) < (1 / (C * (n : ℝ))) ^ 2 :=
    (Real.sqrt_lt' (by positivity)).mp hlt_rt
  have hCn_pos : 0 < C ^ 2 * (n : ℝ) ^ 2 := by positivity
  have hmul := mul_lt_mul_of_pos_left hsq hCn_pos
  have hL : C ^ 2 * (n : ℝ) ^ 2 * (Real.log n / (n : ℝ)) = C ^ 2 * (n : ℝ) * Real.log n := by
    field_simp [hn_pos.ne']
  have hR : C ^ 2 * (n : ℝ) ^ 2 * (1 / (C * (n : ℝ))) ^ 2 = 1 := by
    field_simp [hC.ne', hn_pos.ne']
  have hupper : C ^ 2 * (n : ℝ) * Real.log n < 1 := by linarith
  have hM_le_n : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right 2 M).trans hn
  have hC2n : 2 < C ^ 2 * (n : ℝ) := by
    have h2 : 2 / C ^ 2 < (n : ℝ) := hM.trans_le hM_le_n
    rwa [div_lt_iff₀ (sq_pos_of_pos hC), mul_comm] at h2
  have hlower : 1 < C ^ 2 * (n : ℝ) * Real.log n := by
    nlinarith [one_half_lt_log_two, hlog2_le]
  linarith

/-- Non-vacuity witness for Corollary 2.2 (`edge_nonparam_exact_recovery`): for sufficiently
large $n$ (and $k = 1$, $p = 1$, $\varepsilon = 1$, $C = 24$), there exists a pairwise
probability matrix $\rho$ in the exact-recovery class `NonparamClass n 1 0`. -/
theorem edge_nonparam_exact_recovery_nonvacuous :
    ∃ (n : ℕ) (_ : 2 ≤ n) (hk : 0 < 1) (hkn : 1 < n) (p ε C : ℝ),
      0 < p ∧ p ≤ 1 ∧ 0 < ε ∧ 24 ≤ C ∧
      ∃ ρ : Fin n → Fin n → ℝ,
        ρ ∈ NonparamClass n 1 0 hk hkn
          (C * (Real.sqrt (Real.log n / ((n : ℝ) * p)) + Real.log n / ((n : ℝ) * p * ε))) := by
  let K : ℕ := 10000
  let n : ℕ := K ^ 2
  have hn2 : 2 ≤ n := by norm_num [n, K]
  have hn1 : 1 < n := by omega
  let i₀ : Fin n := ⟨0, by omega⟩
  let ρ : Fin n → Fin n → ℝ := fun i j ↦
    if i = j then 1 / 2 else if i = i₀ then 1 else if j = i₀ then 0 else 1 / 2
  have hdiag : ∀ i, ρ i i = 1 / 2 := fun i ↦
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hwin0 : ∀ j, j ≠ i₀ → ρ i₀ j = 1 := fun j hj ↦ by
    dsimp only [ρ]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hj]
    exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hlose0 : ∀ i, i ≠ i₀ → ρ i i₀ = 0 := fun i hi ↦ by
    dsimp only [ρ]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi,
      ite_eq_right_iff.mpr fun h ↦ absurd h hi]
    exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hmid : ∀ i j, i ≠ i₀ → j ≠ i₀ → ρ i j = 1 / 2 := fun i j hi hj ↦ by
    dsimp only [ρ]
    by_cases hij : i = j
    · exact ite_eq_left_iff.mpr fun h ↦ absurd hij h
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij,
        ite_eq_right_iff.mpr fun h ↦ absurd h hi,
        ite_eq_right_iff.mpr fun h ↦ absurd h hj]
  have hmat : IsPairwiseProbMatrix ρ :=
    { nonneg := fun i j ↦ by dsimp only [ρ]; split_ifs <;> norm_num
      le_one := fun i j ↦ by dsimp only [ρ]; split_ifs <;> norm_num
      symm := fun i j ↦ by
        by_cases hij : i = j
        · subst hij; rw [hdiag]; norm_num
        · by_cases hi0 : i = i₀
          · subst hi0
            have hj0 : j ≠ i₀ := Ne.symm hij
            rw [hwin0 j hj0, hlose0 j hj0]; norm_num
          · by_cases hj0 : j = i₀
            · subst hj0
              rw [hlose0 i hi0, hwin0 i hi0]; norm_num
            · rw [hmid i j hi0 hj0, hmid j i hj0 hi0]; norm_num
      diag := hdiag }
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hτ0 : avgWinProb ρ i₀ = 1 - 1 / (2 * (n : ℝ)) := by
    have heq := sum_erase_eq_mul_avgWinProb_sub (by omega : 1 ≤ n) hmat i₀
    have hoff : ∑ j ∈ Finset.univ.erase i₀, ρ i₀ j = (n : ℝ) - 1 := by
      have hcongr : ∑ j ∈ Finset.univ.erase i₀, ρ i₀ j =
          ∑ _j ∈ Finset.univ.erase i₀, (1 : ℝ) :=
        Finset.sum_congr rfl fun j hj ↦ hwin0 j (Finset.ne_of_mem_erase hj)
      rw [hcongr]
      simp [Finset.card_erase_of_mem (Finset.mem_univ i₀), Nat.cast_sub (by omega : 1 ≤ n)]
    have hmul : (n : ℝ) * avgWinProb ρ i₀ = (n : ℝ) - 1 / 2 := by rw [hoff] at heq; linarith
    calc avgWinProb ρ i₀ = ((n : ℝ) * avgWinProb ρ i₀) / (n : ℝ) :=
          (mul_div_cancel_left₀ _ hn_pos.ne').symm
      _ = ((n : ℝ) - 1 / 2) / (n : ℝ) := by rw [hmul]
      _ = 1 - 1 / (2 * (n : ℝ)) := by field_simp [hn_pos.ne']
  have hτ_other : ∀ i : Fin n, i ≠ i₀ → avgWinProb ρ i = 1 / 2 - 1 / (2 * (n : ℝ)) := by
    intro i hi
    have hsum := Finset.sum_erase_add Finset.univ (fun j ↦ ρ i j) (Finset.mem_univ i₀)
    have hoff : ∑ j ∈ Finset.univ.erase i₀, ρ i j = ((n : ℝ) - 1) / 2 := by
      have hcongr : ∑ j ∈ Finset.univ.erase i₀, ρ i j =
          ∑ _j ∈ Finset.univ.erase i₀, (1 / 2 : ℝ) :=
        Finset.sum_congr rfl fun j hj ↦ hmid i j hi (Finset.ne_of_mem_erase hj)
      rw [hcongr, Finset.sum_const, nsmul_eq_mul,
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      ring
    rw [avgWinProb_def, ← hsum, hlose0 i hi, add_zero, hoff]
    field_simp [hn_pos.ne']
  have hord0 : orderStat (avgWinProb ρ) ⟨0, by omega⟩ = 1 - 1 / (2 * (n : ℝ)) := by
    have hge : avgWinProb ρ i₀ ≤ orderStat (avgWinProb ρ) ⟨0, by omega⟩ := by
      have h0le : (⟨0, by omega⟩ : Fin n) ≤ (Tuple.sortDesc (avgWinProb ρ)).symm i₀ :=
        Nat.zero_le _
      have hanti := antitone_orderStat (avgWinProb ρ) h0le
      simpa only [orderStat_def, Equiv.apply_symm_apply] using hanti
    have hle : orderStat (avgWinProb ρ) ⟨0, by omega⟩ ≤ 1 - 1 / (2 * (n : ℝ)) := by
      rw [orderStat_def]
      by_cases hEq : Tuple.sortDesc (avgWinProb ρ) ⟨0, by omega⟩ = i₀
      · rw [hEq, hτ0]
      · rw [hτ_other _ hEq]; linarith
    linarith [hτ0]
  have hord1 : orderStat (avgWinProb ρ) ⟨1, hn1⟩ = 1 / 2 - 1 / (2 * (n : ℝ)) := by
    have hne : Tuple.sortDesc (avgWinProb ρ) ⟨1, hn1⟩ ≠ i₀ := by
      intro hEq
      have h0ne : Tuple.sortDesc (avgWinProb ρ) ⟨0, by omega⟩ ≠ i₀ := by
        intro h0
        have hinj := (Tuple.sortDesc (avgWinProb ρ)).injective (h0.trans hEq.symm)
        have : (0 : ℕ) = 1 := congrArg Fin.val hinj
        omega
      have hanti : orderStat (avgWinProb ρ) ⟨1, hn1⟩ ≤ orderStat (avgWinProb ρ) ⟨0, by omega⟩ :=
        antitone_orderStat (avgWinProb ρ) (show (⟨0, by omega⟩ : Fin n) ≤ ⟨1, hn1⟩ from
          Nat.zero_le 1)
      rw [orderStat_def, orderStat_def, hEq, hτ0, hτ_other _ h0ne] at hanti
      linarith
    rw [orderStat_def, hτ_other _ hne]
  have hgap_eq : gapAt (avgWinProb ρ) 1 0 zero_lt_one hn1 = 1 / 2 := by
    rw [gapAt_def]
    have h0 : orderStat (avgWinProb ρ) ⟨1 - 1 - 0, by omega⟩ = 1 - 1 / (2 * (n : ℝ)) := hord0
    have h1 : orderStat (avgWinProb ρ) ⟨1 + 0, hn1⟩ = 1 / 2 - 1 / (2 * (n : ℝ)) := hord1
    linarith
  have hlog_lt : Real.log n / ((n : ℝ) * 1) < (1 / 64 : ℝ) ^ 2 := by
    have hK_pos : (0 : ℝ) < (K : ℝ) := by norm_num [K]
    have hn_eq : (n : ℝ) = (K : ℝ) ^ (2 : ℕ) := by push_cast [n]; rfl
    have hlogK : Real.log n < 2 * (K : ℝ) := by
      rw [hn_eq, Real.log_pow]; push_cast
      linarith [Real.log_le_sub_one_of_pos hK_pos]
    calc Real.log n / ((n : ℝ) * 1) = Real.log n / (n : ℝ) := by rw [mul_one]
      _ < (2 * (K : ℝ)) / (n : ℝ) := div_lt_div_of_pos_right hlogK hn_pos
      _ < (1 / 64 : ℝ) ^ 2 := by norm_num [n, K]
  have hrt_lt : Real.sqrt (Real.log n / ((n : ℝ) * 1)) < 1 / 64 :=
    (Real.sqrt_lt' (by norm_num)).mpr hlog_lt
  have hsep : 24 * (Real.sqrt (Real.log n / ((n : ℝ) * 1)) +
      Real.log n / ((n : ℝ) * 1 * 1)) ≤ gapAt (avgWinProb ρ) 1 0 zero_lt_one hn1 := by
    rw [hgap_eq, show (n : ℝ) * 1 * 1 = (n : ℝ) * 1 by ring]
    linarith
  exact ⟨n, hn2, zero_lt_one, hn1, 1, 1, 24, zero_lt_one, le_rfl, zero_lt_one, le_rfl, ρ,
    mem_nonparamClass_iff.mpr ⟨hmat, hsep⟩⟩

/-! ### Individual-DP win-count concentration and Theorem 3.3 -/

private lemma integral_finset_sum_measure {α ι : Type*} [MeasurableSpace α] [Finite α]
    [DiscreteMeasurableSpace α] (s : Finset ι) (ν : ι → Measure α)
    (hfin : ∀ e ∈ s, IsFiniteMeasure (ν e)) (f : α → ℝ) :
    IsFiniteMeasure (∑ e ∈ s, ν e) ∧ ∫ x, f x ∂(∑ e ∈ s, ν e) = ∑ e ∈ s, ∫ x, f x ∂(ν e) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp only [Finset.sum_empty]; infer_instance, by simp⟩
  | insert a s ha ih =>
    have _ := hfin a (Finset.mem_insert_self a s)
    obtain ⟨_, hsum⟩ := ih fun e he ↦ hfin e (Finset.mem_insert_of_mem he)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    refine ⟨inferInstance, ?_⟩
    rw [integral_add_measure Integrable.of_finite Integrable.of_finite, hsum]

/-- Exact expected win indicator of item `i` on a single comparison draw under `indivSingleLaw ρ`:
$\mathbb{E}[\mathbf{1}_{i\text{ wins}}] = \frac{2}{n(n-1)}(n\tau_i - 1/2)$. -/
theorem integral_drawWinIndicator {n : ℕ} {ρ : Fin n → Fin n → ℝ}
    (hn : 2 ≤ n) (hρ : IsPairwiseProbMatrix ρ) (i : Fin n) :
    ∫ c, drawWinIndicator i c ∂(indivSingleLaw ρ) =
      (2 / ((n : ℝ) * ((n : ℝ) - 1))) * ((n : ℝ) * avgWinProb ρ i - 1 / 2) := by
  let q : ℝ := (Fintype.card (Pair n) : ℝ)⁻¹
  have hq : 0 ≤ q := inv_nonneg.mpr (Nat.cast_nonneg _)
  let ν : Pair n → Measure (Pair n × Bool) := fun e ↦
    ENNReal.ofReal (q * ρ e.fst e.snd) • Measure.dirac (e, true) +
    ENNReal.ofReal (q * (1 - ρ e.fst e.snd)) • Measure.dirac (e, false)
  have hterm : ∀ e : Pair n, IsFiniteMeasure (ν e) ∧
      ∫ c, drawWinIndicator i c ∂(ν e) =
        q * (if e.fst = i then ρ i e.snd else if e.snd = i then ρ i e.fst else 0) := fun e ↦ by
    have _ := isFiniteMeasure_ofReal_smul_dirac (q * ρ e.fst e.snd) (e, true)
    have _ := isFiniteMeasure_ofReal_smul_dirac (q * (1 - ρ e.fst e.snd)) (e, false)
    refine ⟨inferInstance, ?_⟩
    rw [show ν e = _ from rfl, integral_add_measure Integrable.of_finite Integrable.of_finite]
    simp only [integral_smul_measure, integral_dirac, smul_eq_mul,
      ENNReal.toReal_ofReal (mul_nonneg hq (hρ.nonneg _ _)),
      ENNReal.toReal_ofReal (mul_nonneg hq (sub_nonneg.mpr (hρ.le_one _ _)))]
    by_cases h1 : e.fst = i
    · have h2 : e.snd ≠ i := h1 ▸ e.ne.symm
      simp only [drawWinIndicator_def, h1, h2, true_and, false_and, or_false, ↓reduceIte,
        Bool.false_eq_true, mul_one, mul_zero, add_zero]
    · by_cases h2 : e.snd = i
      · have hsym : 1 - ρ e.fst i = ρ i e.fst := by linarith [hρ.symm e.fst i]
        simp only [drawWinIndicator_def, h1, h2, true_and, false_and, or_false, false_or,
          ↓reduceIte, Bool.true_eq_false, mul_one, mul_zero, zero_add, hsym]
      · simp only [drawWinIndicator_def, h1, h2, false_and, or_self, ↓reduceIte, mul_zero, add_zero]
  rw [indivSingleLaw_def, (integral_finset_sum_measure _ ν (fun e _ ↦ (hterm e).1) _).2]
  simp_rw [fun e ↦ (hterm e).2, ← Finset.mul_sum, sum_pair_incident,
    sum_erase_eq_mul_avgWinProb_sub (by omega : 1 ≤ n) hρ i, q, card_pair_real]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn]
  field_simp [hn_pos.ne', hn1_pos.ne']

private lemma measurePreserving_indivFlat {n m L : ℕ} {ρ : Fin n → Fin n → ℝ}
    (hn : 2 ≤ n) (hρ : IsPairwiseProbMatrix ρ) :
    MeasurePreserving (MeasurableEquiv.piCurry fun (_ : Fin m) (_ : Fin L) ↦ Pair n × Bool)
      (Measure.pi fun _ : (_ : Fin m) × Fin L ↦ indivSingleLaw ρ) (indivDataMeasure m L ρ) := by
  have _ := isProbabilityMeasure_indivSingleLaw hn hρ
  rw [indivDataMeasure_def]; simp_rw [indivUserLaw_def]
  exact TauCeti.measurePreserving_piCurry fun (_ : Fin m) (_ : Fin L) ↦ indivSingleLaw ρ

private lemma sum_integral_drawWinIndicator {n m L : ℕ} {ρ : Fin n → Fin n → ℝ}
    (hn : 2 ≤ n) (hρ : IsPairwiseProbMatrix ρ) (i : Fin n) :
    ∑ _p : (_ : Fin m) × Fin L, ∫ c, drawWinIndicator i c ∂(indivSingleLaw ρ) =
      (2 * (m : ℝ) * (L : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) *
        ((n : ℝ) * avgWinProb ρ i - 1 / 2) := by
  simp_rw [integral_drawWinIndicator hn hρ i, Finset.sum_const, Finset.card_univ,
    Fintype.card_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_mul]; ring

/-- Exact expected win count of item `i` under `indivDataMeasure m L ρ`:
$\mathbb{E}[N_i] = \frac{2 m L}{n (n - 1)} (n \tau_i - 1/2)$. -/
theorem integral_indivWinCount {n m L : ℕ} {ρ : Fin n → Fin n → ℝ}
    (hn : 2 ≤ n) (hρ : IsPairwiseProbMatrix ρ) (i : Fin n) :
    ∫ D, indivWinCount D i ∂(indivDataMeasure m L ρ) =
      (2 * (m : ℝ) * (L : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) *
        ((n : ℝ) * avgWinProb ρ i - 1 / 2) := by
  have _ := isProbabilityMeasure_indivSingleLaw hn hρ
  let eCurry := MeasurableEquiv.piCurry fun (_ : Fin m) (_ : Fin L) ↦ Pair n × Bool
  rw [← (measurePreserving_indivFlat (m := m) (L := L) hn hρ).integral_comp'
    (g := fun D ↦ indivWinCount D i)]
  have hrew : (fun ω : (_ : (_ : Fin m) × Fin L) → Pair n × Bool ↦ indivWinCount (eCurry ω) i) =
      fun ω ↦ ∑ p : (_ : Fin m) × Fin L, drawWinIndicator i (ω p) :=
    funext fun _ ↦ by rw [indivWinCount_def, Fintype.sum_sigma]; rfl
  rw [hrew, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  simp_rw [integral_pi_eval]
  exact sum_integral_drawWinIndicator hn hρ i

/-- Coordinatewise Bernstein concentration for `indivWinCount D i` around its expectation. -/
theorem indivWinCount_concentration_coord {n m L : ℕ} {ρ : Fin n → Fin n → ℝ}
    (hn : 2 ≤ n) (hρ : IsPairwiseProbMatrix ρ) (i : Fin n) :
    (indivDataMeasure m L ρ).real
      { D | 4 * Real.sqrt ((2 * (m : ℝ) * (L : ℝ) / (n : ℝ)) * Real.log n) + 4 * Real.log n ≤
        |indivWinCount D i - (2 * (m : ℝ) * (L : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) *
          ((n : ℝ) * avgWinProb ρ i - 1 / 2)| } ≤ 2 * (n : ℝ) ^ (-6 : ℤ) := by
  have _ := isProbabilityMeasure_indivSingleLaw hn hρ
  let eCurry := MeasurableEquiv.piCurry fun (_ : Fin m) (_ : Fin L) ↦ Pair n × Bool
  have hV : (2 * (m : ℝ) * (L : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) *
      ((n : ℝ) * avgWinProb ρ i - 1 / 2) ≤ 2 * (m : ℝ) * (L : ℝ) / (n : ℝ) := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn]
    rw [← sum_erase_eq_mul_avgWinProb_sub (by omega) hρ i]
    calc (2 * (m : ℝ) * (L : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) * ∑ j ∈ Finset.univ.erase i, ρ i j
        ≤ (2 * (m : ℝ) * (L : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) * ((n : ℝ) - 1) :=
          mul_le_mul_of_nonneg_left (sum_erase_le_sub_one (by omega) hρ i) (by positivity)
      _ = 2 * (m : ℝ) * (L : ℝ) / (n : ℝ) := by field_simp [hn_pos.ne', hn1_pos.ne']
  have hrew : ∀ ω : (_ : (_ : Fin m) × Fin L) → Pair n × Bool,
      indivWinCount (eCurry ω) i = ∑ p : (_ : Fin m) × Fin L, drawWinIndicator i (ω p) :=
    fun _ ↦ by rw [indivWinCount_def, Fintype.sum_sigma]; rfl
  rw [← (measurePreserving_indivFlat (m := m) (L := L) hn hρ).map_eq, measureReal_def,
    eCurry.map_apply, ← measureReal_def]
  simpa only [Set.preimage_ofPred_eq, hrew] using bernstein_pi_indicator_tail
    (fun _ : (_ : Fin m) × Fin L ↦ indivSingleLaw ρ) (fun _ ↦ drawWinIndicator i)
    (fun _ c ↦ by simp only [drawWinIndicator_def]; split_ifs <;> simp)
    (sum_integral_drawWinIndicator hn hρ i) hV hn

/-- Simultaneous Bernstein concentration across all `n` items under `indivDataMeasure m L ρ`. -/
theorem indivWinCount_concentration_all {n m L : ℕ} {ρ : Fin n → Fin n → ℝ}
    (hn : 2 ≤ n) (hρ : IsPairwiseProbMatrix ρ) :
    (indivDataMeasure m L ρ).real
      { D | ∃ i : Fin n,
        4 * Real.sqrt ((2 * (m : ℝ) * (L : ℝ) / (n : ℝ)) * Real.log n) + 4 * Real.log n ≤
          |indivWinCount D i - (2 * (m : ℝ) * (L : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) *
            ((n : ℝ) * avgWinProb ρ i - 1 / 2)| } ≤ 2 * (n : ℝ) ^ (-5 : ℤ) :=
  measureReal_exists_fin_le (by omega) fun i ↦ indivWinCount_concentration_coord hn hρ i

/-- **Theorem 3.3 (Individual-DP nonparametric top-$k$ recovery upper bound, general scale)**:
for any positive Laplace noise scale `0 < b ≤ 2 * L / ε` (covering both the individually private
scale `2 * L / ε` and the paper's stated scale `L / ε`), under `NonparamClass` separation
`C * (√(n * log n / m) + n * log n / (m * ε))` with `C ≥ 24`, Algorithm 3 recovers
`topKSet (avgWinProb ρ) k` within Hamming distance `2 * u` with failure probability at most
`3 * n ^ (-5 : ℤ)`. -/
theorem indiv_nonparam_upper_bound_of_scale {n m L k u : ℕ} {ε b C : ℝ} {ρ : Fin n → Fin n → ℝ}
    (hn : 2 ≤ n) (hm : 1 ≤ m) (hL : 1 ≤ L) (hε : 0 < ε) (hb0 : 0 < b)
    (hb1 : b ≤ 2 * (L : ℝ) / ε) (hC : 24 ≤ C) (hk : u < k) (hkn : k + u < n)
    (hρ : ρ ∈ NonparamClass n k u hk hkn
      (C * (Real.sqrt ((n : ℝ) * Real.log n / (m : ℝ)) +
        (n : ℝ) * Real.log n / ((m : ℝ) * ε)))) :
    ((indivDataMeasure m L ρ).prod (laplacePiMeasure (0 : Fin n → ℝ) b)).real
      { pDW | 2 * u < setHammingDist (topKSet (indivWinCount pDW.1 + pDW.2) k)
        (topKSet (avgWinProb ρ) k) } ≤ 3 * (n : ℝ) ^ (-5 : ℤ) := by
  rcases mem_nonparamClass_iff.mp hρ with ⟨hmat, hgap⟩
  have hgap_le_one := gap_le_one_of_mem_nonparamClass hρ
  have _ := isProbabilityMeasure_indivDataMeasure (m := m) (L := L) hn hmat
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn]
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hL_ge : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hmn_pos : 0 < (m : ℝ) / (n : ℝ) := div_pos hm_pos hn_pos
  set S : ℝ := Real.sqrt ((m : ℝ) * Real.log n / (n : ℝ))
  set A : ℝ := Real.sqrt ((n : ℝ) * Real.log n / (m : ℝ))
  set B : ℝ := (n : ℝ) * Real.log n / ((m : ℝ) * ε)
  have hdiv_mn : Real.log n / ((m : ℝ) / (n : ℝ)) = (n : ℝ) * Real.log n / (m : ℝ) := by
    field_simp [hm_pos.ne', hn_pos.ne']
  have hmul_mn : ((m : ℝ) / (n : ℝ)) * Real.log n = (m : ℝ) * Real.log n / (n : ℝ) := by ring
  have hsqrt_2L : Real.sqrt ((2 * (m : ℝ) * (L : ℝ) / (n : ℝ)) * Real.log n) ≤ 2 * (L : ℝ) * S := by
    rw [show (2 * (m : ℝ) * (L : ℝ) / (n : ℝ)) * Real.log n =
        (2 * (L : ℝ)) * ((m : ℝ) * Real.log n / (n : ℝ)) by ring, Real.sqrt_mul (by positivity)]
    exact mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt
      (by nlinarith : 2 * (L : ℝ) ≤ (2 * (L : ℝ)) ^ 2)).trans_eq (Real.sqrt_sq (by positivity)))
      (Real.sqrt_nonneg _)
  have hlog_le : 24 * Real.log n ≤ S := by
    rw [show S = Real.sqrt (((m : ℝ) / (n : ℝ)) * Real.log n) by rw [hmul_mn]]
    refine log_le_sqrt_of_mul_sqrt_div_le_one hmn_pos hlog_nn ?_; rw [hdiv_mn]
    have : 0 ≤ B := by positivity
    nlinarith [Real.sqrt_nonneg ((n : ℝ) * Real.log n / (m : ℝ))]
  have hdom : 2 * (4 * Real.sqrt ((2 * (m : ℝ) * (L : ℝ) / (n : ℝ)) * Real.log n) +
      4 * Real.log n) + 12 * b * Real.log n ≤
      (2 * (m : ℝ) * (L : ℝ) / ((n : ℝ) - 1)) * (C * (A + B)) := by
    have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
    have hlogε_nn : 0 ≤ Real.log n / ε := div_nonneg hlog_nn hε.le
    have hb_log : 12 * b * Real.log n ≤ 24 * (L : ℝ) * (Real.log n / ε) := by
      have := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hb1 (by norm_num : (0 : ℝ) ≤ 12)) hlog_nn
      linarith [show 12 * (2 * (L : ℝ) / ε) * Real.log n = 24 * (L : ℝ) * (Real.log n / ε) by ring]
    have hsqrt_s : (2 * (m : ℝ) * (L : ℝ) / (n : ℝ)) * A = 2 * (L : ℝ) * S := by
      rw [show 2 * (m : ℝ) * (L : ℝ) / (n : ℝ) = 2 * (L : ℝ) * ((m : ℝ) / (n : ℝ)) by ring,
        mul_assoc, show A = Real.sqrt (Real.log n / ((m : ℝ) / (n : ℝ))) by rw [hdiv_mn],
        mul_sqrt_div_eq_sqrt_mul hmn_pos, hmul_mn]
    have hdiv_s : (2 * (m : ℝ) * (L : ℝ) / (n : ℝ)) * B = 2 * (L : ℝ) * (Real.log n / ε) := by
      dsimp only [B]; field_simp [hm_pos.ne', hn_pos.ne', hε.ne']
    calc 2 * (4 * Real.sqrt ((2 * (m : ℝ) * (L : ℝ) / (n : ℝ)) * Real.log n) + 4 * Real.log n) +
            12 * b * Real.log n
        ≤ 48 * (L : ℝ) * (S + Real.log n / ε) := by nlinarith
      _ ≤ 2 * C * (L : ℝ) * (S + Real.log n / ε) :=
          mul_le_mul_of_nonneg_right (by nlinarith) (add_nonneg hS_nn hlogε_nn)
      _ = (2 * (m : ℝ) * (L : ℝ) / (n : ℝ)) * (C * (A + B)) := by
          have : (2 * (m : ℝ) * (L : ℝ) / (n : ℝ)) * (C * (A + B)) =
              C * ((2 * (m : ℝ) * (L : ℝ) / (n : ℝ)) * A +
                (2 * (m : ℝ) * (L : ℝ) / (n : ℝ)) * B) := by ring
          rw [this, hsqrt_s, hdiv_s]; ring
      _ ≤ (2 * (m : ℝ) * (L : ℝ) / ((n : ℝ) - 1)) * (C * (A + B)) :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left (by positivity) hn1_pos (by linarith)) (by positivity)
  exact noisy_topK_hamming_tail hn hb0 hk hkn (by positivity)
    (fun _ _ ↦ by field_simp [hn_pos.ne', hn1_pos.ne']; ring)
    hgap hdom (indivWinCount_concentration_all hn hmat)

/-- **Theorem 3.3 (Individual-DP nonparametric top-$k$ recovery upper bound at scale `2 * L / ε`)**:
specializes `indiv_nonparam_upper_bound_of_scale` to the individually private scale `2 * L / ε`. -/
theorem indiv_nonparam_upper_bound {n m L k u : ℕ} {ε C : ℝ} {ρ : Fin n → Fin n → ℝ}
    (hn : 2 ≤ n) (hm : 1 ≤ m) (hL : 1 ≤ L) (hε : 0 < ε) (hC : 24 ≤ C)
    (hk : u < k) (hkn : k + u < n)
    (hρ : ρ ∈ NonparamClass n k u hk hkn
      (C * (Real.sqrt ((n : ℝ) * Real.log n / (m : ℝ)) +
        (n : ℝ) * Real.log n / ((m : ℝ) * ε)))) :
    ((indivDataMeasure m L ρ).prod (laplacePiMeasure (0 : Fin n → ℝ) (2 * (L : ℝ) / ε))).real
      { pDW | 2 * u < setHammingDist (topKSet (indivWinCount pDW.1 + pDW.2) k)
        (topKSet (avgWinProb ρ) k) } ≤ 3 * (n : ℝ) ^ (-5 : ℤ) :=
  indiv_nonparam_upper_bound_of_scale hn hm hL hε
    (div_pos (mul_pos (by norm_num) (by exact_mod_cast (by omega : 0 < L))) hε)
    le_rfl hC hk hkn hρ

/-- **Exact-recovery corollary of Theorem 3.3 (`u = 0`)**: recovers `topKSet (avgWinProb ρ) k`
exactly at scale `2 * L / ε` with failure probability at most `3 * n ^ (-5 : ℤ)` for `C ≥ 24`. -/
theorem indiv_nonparam_exact_recovery {n m L k : ℕ} {ε C : ℝ} {ρ : Fin n → Fin n → ℝ}
    (hn : 2 ≤ n) (hm : 1 ≤ m) (hL : 1 ≤ L) (hε : 0 < ε) (hC : 24 ≤ C)
    (hk : 0 < k) (hkn : k < n)
    (hρ : ρ ∈ NonparamClass n k 0 hk hkn
      (C * (Real.sqrt ((n : ℝ) * Real.log n / (m : ℝ)) +
        (n : ℝ) * Real.log n / ((m : ℝ) * ε)))) :
    ((indivDataMeasure m L ρ).prod (laplacePiMeasure (0 : Fin n → ℝ) (2 * (L : ℝ) / ε))).real
      { pDW | topKSet (indivWinCount pDW.1 + pDW.2) k ≠ topKSet (avgWinProb ρ) k } ≤
      3 * (n : ℝ) ^ (-5 : ℤ) := by
  rw [set_ne_eq_two_mul_zero_lt_hamming (fun pDW : IndivDataset n m L × (Fin n → ℝ) ↦
    indivWinCount pDW.1 + pDW.2)]
  exact indiv_nonparam_upper_bound hn hm hL hε hC hk hkn hρ

/-- **Full-ranking union bound under individual DP**: if exact-recovery separation holds at every
cut $k \in \{1, \dots, n - 1\}$, Algorithm 3 at scale `2 * L / ε` recovers all top-$k$ sets
simultaneously with failure probability at most `3 * n ^ (-4 : ℤ)`. -/
theorem indiv_nonparam_full_ranking {n m L : ℕ} {ε C : ℝ} {ρ : Fin n → Fin n → ℝ}
    (hn : 2 ≤ n) (hm : 1 ≤ m) (hL : 1 ≤ L) (hε : 0 < ε) (hC : 24 ≤ C)
    (hρ : ∀ (k : ℕ) (hk : 0 < k) (hkn : k < n),
      ρ ∈ NonparamClass n k 0 hk hkn
        (C * (Real.sqrt ((n : ℝ) * Real.log n / (m : ℝ)) +
          (n : ℝ) * Real.log n / ((m : ℝ) * ε)))) :
    ((indivDataMeasure m L ρ).prod (laplacePiMeasure (0 : Fin n → ℝ) (2 * (L : ℝ) / ε))).real
      { pDW | ∃ k, 1 ≤ k ∧ k < n ∧
        topKSet (indivWinCount pDW.1 + pDW.2) k ≠ topKSet (avgWinProb ρ) k } ≤
      3 * (n : ℝ) ^ (-4 : ℤ) :=
  full_ranking_of_exact_recovery (by omega) fun k hk hkn ↦
    indiv_nonparam_exact_recovery hn hm hL hε hC hk hkn (hρ k hk hkn)

end Papers.arxiv_2507_09388
