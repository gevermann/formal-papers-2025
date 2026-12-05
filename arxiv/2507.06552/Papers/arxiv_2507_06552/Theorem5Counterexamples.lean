module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyi Dong, Zixuan Liu, Yongyi Mao, "On the
   Hardness of Unsupervised Domain Adaptation: Optimal Learners and Information-Theoretic
   Perspective", arXiv:2507.06552 (v1), https://arxiv.org/abs/2507.06552. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_06552.PosteriorConcentration
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.PSeries

/-!
# Literal Counterexamples to Theorem 5 Eq. (87) and Appendix H Target Coverage

This module constructs explicit finite-domain counterexamples from Section 5.2 and Appendix H of
Dong, Liu, and Mao (`arXiv:2507.06552v1`) under standard Lean axioms, verifying that all
assumptions `(A1)`, `(A2)`, and `(A3)` hold while the literal unconditioned statements fail.

## Main declarations

- `exists_thm5_literal_sq_counterexample`: counterexample on `X = Fin 2`, `Y = Fin 2`, `α = Unit`
  with canonical power-law rate $\varepsilon_i = i^{-1/4}$ satisfying `(A1)`–`(A3)` where Eq. (87)
  (`sec/5EPTLU.tex:87`) fails with probability `1` without `max 0` before squaring.
- `exists_target_cover_eptlu_ne_ptlu`: explicit `X = Fin 2`, `n = 2` sample visiting every point
  of `q.support` where `eptlu π s ≠ ptlu π s q`, refuting the literal equality in
  `sec/Apdx.tex:735`.

## Source correspondence

- Section 5.2 (`sec/5EPTLU.tex:53-91`), Theorem 5 Eq. (87):
  `exists_thm5_literal_sq_counterexample`.
- Appendix H (`sec/Apdx.tex:735`): `exists_target_cover_eptlu_ne_ptlu`.

## Formalization Notes

- Theorem 5 (`sec/5EPTLU.tex:87`) omits `max 0` before squaring `(eptlu - A * ε)^2 / 4` when
  $|\mathcal{Y}| = 2$ (`exists_thm5_literal_sq_counterexample`).
- `sec/Apdx.tex:735` asserts that target support coverage $\Omega(q) \subseteq \mathbf{x}_{\rm t}$
  gives $\widetilde{U}(s_{m,n}) = U(s_{m,n}, q)$ (`exists_target_cover_eptlu_ne_ptlu`);
  repaired via `abs_ptlu_sub_eptlu_le` and Weissman's bound in
  `Papers.arxiv_2507_06552.FiniteToInfinite`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2507_06552

/-! ### 1. Literal Counterexamples to Eq. (87) and Appendix H Target Coverage -/

section LiteralCounterexamples

private lemma ce5_pi_vecProb_pos_real_eq_one {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (p : PMF X) (k : ℕ) :
    (Measure.pi fun _ : Fin k ↦ p.toMeasure).real {xs : Fin k → X | 0 < vecProb p xs} = 1 := by
  classical
  let P := Measure.pi fun _ : Fin k ↦ p.toMeasure
  have hsub0 : {xs : Fin k → X | ¬ 0 < vecProb p xs} ⊆
      ⋃ i : Fin k, {xs : Fin k → X | xs i ∉ p.support} := by
    intro xs hxs; rw [Set.mem_ofPred_eq, vecProb_pos_iff, not_forall] at hxs
    exact Set.mem_iUnion.mpr hxs
  have hnull0 : ∀ i : Fin k, P {xs : Fin k → X | xs i ∉ p.support} = 0 := fun i ↦ by
    have hpre : {xs : Fin k → X | xs i ∉ p.support} =
        (fun xs : Fin k → X ↦ xs i) ⁻¹' p.supportᶜ := rfl
    rw [hpre, (measurePreserving_eval (fun _ : Fin k ↦ p.toMeasure) i).measure_preimage
        (Set.Finite.measurableSet (Set.toFinite _)).nullMeasurableSet,
      PMF.toMeasure_apply p (Set.Finite.measurableSet (Set.toFinite _))]
    refine tsum_eq_zero_iff.mpr fun x ↦ ?_
    by_cases hx : x ∈ p.support
    · simp [hx]
    · rw [PMF.mem_support_iff, not_not] at hx; simp [hx]
  have hcompl : {xs : Fin k → X | 0 < vecProb p xs} =
      {xs : Fin k → X | ¬ 0 < vecProb p xs}ᶜ := by ext; simp
  rw [hcompl, Measure.real, measure_compl (Set.Finite.measurableSet (Set.toFinite _))
    (measure_ne_top _ _), measure_mono_null hsub0 (measure_iUnion_null hnull0), measure_univ,
    tsub_zero, ENNReal.toReal_one]

private def ce5F0 : Fin 2 → Fin 2 := ![0, 0]
private def ce5F1 : Fin 2 → Fin 2 := ![0, 1]

private lemma ce5_f_ne : ce5F0 ≠ ce5F1 := fun h ↦ by
  have h1 := congr_fun h 1; revert h1; decide

private lemma ce5_two_weights_sum {w₀ w₁ : ℝ} (w : (Fin 2 → Fin 2) → ℝ)
    (hw : ∀ g, w g = if g = ce5F0 then w₀ else if g = ce5F1 then w₁ else 0)
    (hsum : w₀ + w₁ = 1) : ∑ g : Fin 2 → Fin 2, w g = 1 := by
  have hsplit : ∀ g : Fin 2 → Fin 2,
      w g = (if g = ce5F0 then w₀ else 0) + (if g = ce5F1 then w₁ else 0) := fun g ↦ by
    rw [hw g]; by_cases h0 : g = ce5F0
    · subst h0; simp [ce5_f_ne]
    · by_cases h1 : g = ce5F1
      · subst h1; simp [ce5_f_ne.symm]
      · simp [h0, h1]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true, hsum]

private def ce5PriorW (z : Unit × (Fin 2 → Fin 2)) : ℝ :=
  if z.2 = ce5F0 then 99 / 100 else if z.2 = ce5F1 then 1 / 100 else 0

private lemma ce5PriorW_nonneg (z : Unit × (Fin 2 → Fin 2)) : 0 ≤ ce5PriorW z := by
  dsimp [ce5PriorW]; split_ifs <;> norm_num

private lemma ce5PriorW_sum : ∑ z : Unit × (Fin 2 → Fin 2), ce5PriorW z = 1 := by
  rw [Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit]
  exact ce5_two_weights_sum (fun g ↦ ce5PriorW ((), g)) (fun _ ↦ rfl) (by norm_num)

private def ce5UDAClass : UDAClass Unit (Fin 2) (Fin 2) where
  sourceDist := fun _ ↦ PMF.pure 0
  targetDist := fun _ ↦ PMF.pure 1
  prior := pmfOfRealWeights ce5PriorW ce5PriorW_nonneg ce5PriorW_sum

private lemma ce5_priorPairWeight : priorPairWeight ce5UDAClass () = 1 := by
  have heq : priorPairWeight ce5UDAClass () = ∑ a : Unit, priorPairWeight ce5UDAClass a := by
    rw [Finset.univ_unique, Finset.sum_singleton]
  rw [heq, sum_priorPairWeight]

private lemma ce5_source_support (x : Fin 2) :
    x ∈ (ce5UDAClass.sourceDist ()).support ↔ x = 0 := by
  change x ∈ (PMF.pure (0 : Fin 2)).support ↔ x = 0; simp

private lemma ce5_target_support (x : Fin 2) :
    x ∈ (ce5UDAClass.targetDist ()).support ↔ x = 1 := by
  change x ∈ (PMF.pure (1 : Fin 2)).support ↔ x = 1; simp

private lemma ce5_supportCard_one {p : PMF (Fin 2)} {x₀ : Fin 2}
    (hsupp : ∀ x, x ∈ p.support ↔ x = x₀) : supportCard p = 1 := by
  rw [supportCard_def]
  have hfe : supportFinset p = {x₀} := by
    ext x; rw [mem_supportFinset, hsupp, Finset.mem_singleton]
  rw [hfe, Finset.card_singleton]

private lemma ce5_minSupportProb_one {p : PMF (Fin 2)} {x₀ : Fin 2} (hp : p = PMF.pure x₀) :
    minSupportProb p = 1 := by
  have hsupp : ∀ x, x ∈ p.support ↔ x = x₀ := by simp [hp]
  rw [minSupportProb_def]
  refine le_antisymm ((Finset.inf'_le (fun x ↦ (p x).toReal)
      (mem_supportFinset.mpr ((hsupp x₀).mpr rfl))).trans_eq (by simp [hp])) ?_
  exact (Finset.le_inf'_iff (supportFinset_nonempty p) _).mpr fun z hz ↦ by
    rw [(hsupp z).mp (mem_supportFinset.mp hz), hp]; simp

private lemma ce5_supportConsistent (f : Fin 2 → Fin 2) (hf0 : f 0 = 0) :
    supportConsistentClassifiers (ce5UDAClass.sourceDist ()) f = {ce5F0, ce5F1} := by
  ext g; simp only [mem_supportConsistentClassifiers, ce5_source_support, forall_eq,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hg; have hg0 : g 0 = 0 := hg.trans hf0
    have hg1 : g 1 = 0 ∨ g 1 = 1 := by omega
    rcases hg1 with h1 | h1
    · left; ext i; fin_cases i <;> simp [ce5F0, hg0, h1]
    · right; ext i; fin_cases i <;> simp [ce5F1, hg0, h1]
  · rintro (rfl | rfl) <;> simp [ce5F0, ce5F1, hf0]

private lemma ce5_infPost (f : Fin 2 → Fin 2) (hf0 : f 0 = 0) (g : Fin 2 → Fin 2) :
    (infinitePosteriorClassifier ce5UDAClass ()
      (restrictToSupport (ce5UDAClass.sourceDist ()) f) g).toReal =
      if g = ce5F0 then 99 / 100 else if g = ce5F1 then 1 / 100 else 0 := by
  have hS : ∑ g' ∈ supportConsistentClassifiers (ce5UDAClass.sourceDist ()) f,
      condPriorClassifierWeight ce5UDAClass () g' = 1 := by
    rw [ce5_supportConsistent f hf0, Finset.sum_pair ce5_f_ne]
    simp only [condPriorClassifierWeight_def, ce5_priorPairWeight, div_one]
    change (ce5UDAClass.prior ((), ce5F0)).toReal + (ce5UDAClass.prior ((), ce5F1)).toReal = 1
    simp [ce5UDAClass, ce5PriorW, ce5_f_ne.symm]; norm_num
  rw [infinitePosteriorClassifier_toReal_eq_condPrior_div ce5UDAClass () f
    (by rw [hS]; norm_num) g, hS, div_one, ce5_supportConsistent f hf0,
    condPriorClassifierWeight_def, ce5_priorPairWeight, div_one]
  change (if g ∈ ({ce5F0, ce5F1} : Finset _) then
    (ce5UDAClass.prior ((), g)).toReal else 0) = _
  simp only [ce5UDAClass, pmfOfRealWeights_toReal, ce5PriorW]
  by_cases h0 : g = ce5F0
  · subst h0; simp
  · by_cases h1 : g = ce5F1
    · subst h1; simp [ce5_f_ne.symm]
    · simp [h0, h1]

private lemma ce5_agg_eval {μ : PMF (Fin 2 → Fin 2)} {w₀ w₁ : ℝ}
    (hμ : ∀ g, (μ g).toReal = if g = ce5F0 then w₀ else if g = ce5F1 then w₁ else 0)
    (x y : Fin 2) :
    (aggregateClassifier μ x y).toReal =
      (if ce5F0 x = y then w₀ else 0) + (if ce5F1 x = y then w₁ else 0) := by
  rw [aggregateClassifier_toReal_apply]; simp_rw [hμ]
  have hpt (g : Fin 2 → Fin 2) :
      (if g x = y then (if g = ce5F0 then w₀ else if g = ce5F1 then w₁ else 0) else 0) =
      (if g = ce5F0 then (if ce5F0 x = y then w₀ else 0) else 0) +
        (if g = ce5F1 then (if ce5F1 x = y then w₁ else 0) else 0) := by
    by_cases h0 : g = ce5F0
    · subst h0; simp [ce5_f_ne]
    · by_cases h1 : g = ce5F1
      · subst h1; simp [ce5_f_ne.symm]
      · simp [h0, h1]
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]

private lemma ce5_agg_one (f : Fin 2 → Fin 2) (hf0 : f 0 = 0) :
    (aggregateClassifier (infinitePosteriorClassifier ce5UDAClass ()
        (restrictToSupport (ce5UDAClass.sourceDist ()) f)) 1 0).toReal = 99 / 100 ∧
    (aggregateClassifier (infinitePosteriorClassifier ce5UDAClass ()
        (restrictToSupport (ce5UDAClass.sourceDist ()) f)) 1 1).toReal = 1 / 100 :=
  ⟨by rw [ce5_agg_eval (ce5_infPost f hf0) 1 0]; norm_num [ce5F0, ce5F1],
    by rw [ce5_agg_eval (ce5_infPost f hf0) 1 1]; norm_num [ce5F0, ce5F1]⟩

private lemma ce5_infRisk_opt :
    infiniteSampleWiseRisk ce5UDAClass (optimalInfiniteLearner ce5UDAClass) ()
      (restrictToSupport (ce5UDAClass.sourceDist ()) ce5F0) = 1 / 100 := by
  have h1 : optimalInfiniteSampleWiseRisk ce5UDAClass ()
      (restrictToSupport (ce5UDAClass.sourceDist ()) ce5F0) = 1 / 100 := by
    rw [optimalInfiniteSampleWiseRisk_eq]
    change 1 - ∑ x : Fin 2, ((PMF.pure (1 : Fin 2)) x).toReal *
      Finset.univ.sup' Finset.univ_nonempty (fun y : Fin 2 ↦
        (aggregateClassifier (infinitePosteriorClassifier ce5UDAClass ()
          (restrictToSupport (ce5UDAClass.sourceDist ()) ce5F0)) x y).toReal) = 1 / 100
    rw [Finset.sum_eq_single 1 (fun x _ hx ↦ by simp [PMF.pure_apply, hx])
      (fun h ↦ (h (Finset.mem_univ 1)).elim)]
    simp only [PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
    obtain ⟨h0, h1⟩ := ce5_agg_one ce5F0 rfl
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun y : Fin 2 ↦
        (aggregateClassifier (infinitePosteriorClassifier ce5UDAClass ()
          (restrictToSupport (ce5UDAClass.sourceDist ()) ce5F0)) 1 y).toReal) = 99 / 100 := by
      refine le_antisymm (Finset.sup'_le _ _ fun y _ ↦ ?_) ?_
      · fin_cases y; exacts [h0.le, h1.le.trans (by norm_num)]
      · exact le_trans h0.ge (Finset.le_sup' (fun y : Fin 2 ↦
          (aggregateClassifier (infinitePosteriorClassifier ce5UDAClass ()
            (restrictToSupport (ce5UDAClass.sourceDist ()) ce5F0)) 1 y).toReal)
          (Finset.mem_univ 0))
    rw [hsup]; norm_num
  rwa [← optimalInfiniteSampleWiseRisk_def]

private lemma ce5_rpow_quarter_props :
    let ε : ℕ → ℝ := fun i ↦ if i = 0 then 1 else (i : ℝ) ^ (-(1 / 4 : ℝ))
    Filter.Tendsto ε Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun i : ℕ ↦ (i : ℝ) * (ε i) ^ 2) Filter.atTop Filter.atTop ∧
    (∀ B : ℝ, 0 < B → Summable fun j : ℕ ↦ Real.exp (-B * (j : ℝ) * (ε j) ^ 2)) := by
  intro ε
  have h_ev : ε =ᶠ[Filter.atTop] fun i : ℕ ↦ (i : ℝ) ^ (-(1 / 4 : ℝ)) :=
    Filter.eventually_atTop.mpr ⟨1, fun i hi ↦ ite_eq_right (by omega)⟩
  have h1 : Filter.Tendsto ε Filter.atTop (nhds 0) := by
    rw [Filter.tendsto_congr' h_ev]
    exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      tendsto_natCast_atTop_atTop
  have h2_ev : (fun i : ℕ ↦ (i : ℝ) * (ε i) ^ 2) =ᶠ[Filter.atTop]
      fun i : ℕ ↦ (i : ℝ) ^ (1 / 2 : ℝ) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun i hi ↦ ?_⟩
    have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr hi
    have hεi : ε i = (i : ℝ) ^ (-(1 / 4 : ℝ)) := ite_eq_right (by omega)
    dsimp only; rw [hεi, ← Real.rpow_two, ← Real.rpow_mul hi_pos.le]
    conv_lhs => lhs; rw [← Real.rpow_one (i : ℝ)]
    rw [← Real.rpow_add hi_pos]; norm_num
  have h2 : Filter.Tendsto (fun i : ℕ ↦ (i : ℝ) * (ε i) ^ 2) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_congr' h2_ev]
    exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  refine ⟨h1, h2, fun B hB ↦ ?_⟩
  have hsum_p : Summable fun j : ℕ ↦ (1 : ℝ) / (j : ℝ) ^ (2 : ℕ) :=
    (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
  have h_bd : ∃ N : ℕ, ∀ j ≥ N,
      Real.exp (-B * (j : ℝ) * (ε j) ^ 2) ≤ (24 / B ^ 4) * ((1 : ℝ) / (j : ℝ) ^ (2 : ℕ)) := by
    have h4 : ∀ t : ℝ, 0 < t → Real.exp (-t) ≤ 24 / t ^ 4 := fun t ht ↦ by
      have hpos := Real.sum_le_exp_of_nonneg ht.le 5
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one] at hpos
      have ht0 : 0 ≤ t ^ 0 / (Nat.factorial 0 : ℝ) + t ^ 1 / (Nat.factorial 1 : ℝ) +
          t ^ 2 / (Nat.factorial 2 : ℝ) + t ^ 3 / (Nat.factorial 3 : ℝ) := by positivity
      have hterm : t ^ 4 / 24 ≤ Real.exp t := by
        have hfac : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
        linarith
      rw [Real.exp_neg]
      calc (Real.exp t)⁻¹ ≤ (t ^ 4 / 24)⁻¹ :=
            inv_anti₀ (div_pos (pow_pos ht 4) (by norm_num)) hterm
        _ = 24 / t ^ 4 := by ring
    refine ⟨1, fun j hj ↦ ?_⟩
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
    have hεj : ε j = (j : ℝ) ^ (-(1 / 4 : ℝ)) := ite_eq_right (by omega)
    have hj_half : (j : ℝ) * (ε j) ^ 2 = (j : ℝ) ^ (1 / 2 : ℝ) := by
      rw [hεj, ← Real.rpow_two, ← Real.rpow_mul hj_pos.le]
      conv_lhs => lhs; rw [← Real.rpow_one (j : ℝ)]
      rw [← Real.rpow_add hj_pos]; norm_num
    have hexp_eq : -B * (j : ℝ) * (ε j) ^ 2 = -(B * (j : ℝ) ^ (1 / 2 : ℝ)) := by
      rw [mul_assoc (-B), hj_half]; ring
    rw [hexp_eq]
    have hle := h4 (B * (j : ℝ) ^ (1 / 2 : ℝ)) (mul_pos hB (Real.rpow_pos_of_pos hj_pos _))
    have hj4 : ((j : ℝ) ^ (1 / 2 : ℝ)) ^ 4 = (j : ℝ) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast ((j : ℝ) ^ (1 / 2 : ℝ)) 4, ← Real.rpow_mul hj_pos.le]; norm_num
    rw [mul_pow, hj4] at hle
    exact hle.trans_eq (by ring)
  obtain ⟨N, hN⟩ := h_bd
  rw [← summable_nat_add_iff N]
  exact Summable.of_nonneg_of_le (fun j ↦ (Real.exp_pos _).le)
    (fun j ↦ hN (j + N) (Nat.le_add_left N j))
    (((summable_nat_add_iff N).mpr hsum_p).mul_left _)

/-- Counterexample satisfying **all** assumptions `(A1)`, `(A2)`, and `(A3)` that refutes literal
Eq. (87) (`sec/5EPTLU.tex:87`) without `max 0`: on `X = Fin 2`, `Y = Fin 2`, `α = Unit`,
`p = δ₀`, `q = δ₁`, prior `(99/100) δ_{![0,0]} + (1/100) δ_{![0,1]}` (`N_p = N_q = 1`,
`α_p = α_q = 1`, `K = 2`, `S = 1`, `β = 1/100 > 0`), `m = n = 16 > 1`, and canonical sequence
`ε_i = i^(-1/4)`, for every constant `A ≥ 2` (in particular `A = L K^3 log_2(1/β) / S^2`),
`((eptlu - A * ε_{16})^2 / 4 + e^*(s, q)^2 > e(A^*_∞; p, q, f_p))` with `p^16 ⊗ q^16`
probability `1`, while the literal Theorem 5 probability lower bound is strictly positive. -/
theorem exists_thm5_literal_sq_counterexample :
    ∃ (π : UDAClass Unit (Fin 2) (Fin 2)) (f₀ : Fin 2 → Fin 2) (ε : ℕ → ℝ)
      (E_set : ℕ → Set (PairTVSpace (Fin 2))) (C L : ℝ),
      0 < C ∧ 0 ≤ L ∧
      (∀ i : ℕ, 0 < ε i) ∧
      Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun i : ℕ ↦ (i : ℝ) * (ε i) ^ 2) Filter.atTop Filter.atTop ∧
      (∀ B : ℝ, 0 < B → Summable fun j : ℕ ↦ Real.exp (-B * (j : ℝ) * (ε j) ^ 2)) ∧
      (∀ (i : ℕ) (hε : 0 ≤ ε i),
        (1 : ℕ∞) ≤ Metric.packingNumber ⟨ε i, hε⟩ (E_set i) ∧
        Real.log ((Metric.packingNumber ⟨ε i, hε⟩ (E_set i)).toNat : ℝ) ≤
          (i : ℝ) * (ε i) ^ 2) ∧
      (∀ i : ℕ,
        Real.exp (-C * (i : ℝ) * (ε i) ^ 2) ≤
          ∑ a' ∈ ggvdvNeighborhood π (π.sourceDist ()) (π.targetDist ()) (ε i),
            priorPairWeight π a') ∧
      (∀ (a₁ a₂ : Unit) (f' : Fin 2 → Fin 2),
        |condPriorClassifierWeight π a₁ f' - condPriorClassifierWeight π a₂ f'| ≤
          L * pmfTVDist (pmfProd (π.sourceDist a₁) (π.targetDist a₁))
            (pmfProd (π.sourceDist a₂) (π.targetDist a₂))) ∧
      let m : ℕ := 16
      let n : ℕ := 16
      let p := π.sourceDist ()
      let q := π.targetDist ()
      let K : ℝ := (supportConsistentClassifiers p f₀).card
      let β := minInfiniteAggregatedProb π () (restrictToSupport p f₀)
      supportCard p < m ∧ supportCard q < n ∧ 0 < β ∧
      0 < 1 - (supportCard q : ℝ) * K ^ 2 * Real.exp (-((min m n : ℝ)) * (ε (min m n)) ^ 2) -
        (supportCard p : ℝ) * Real.exp (-(m : ℝ) * minSupportProb p) -
        (supportCard q : ℝ) * Real.exp (-(n : ℝ) * minSupportProb q) ∧
      let P := (Measure.pi fun _ : Fin m ↦ p.toMeasure).prod
        (Measure.pi fun _ : Fin n ↦ q.toMeasure)
      ∀ A : ℝ, 2 ≤ A →
        P.real {ω |
          infiniteSampleWiseRisk π (optimalInfiniteLearner π) () (restrictToSupport p f₀) <
            (eptlu π (ω.1, ω.2, labelVec f₀ ω.1) - A * ε (min m n)) ^ 2 / 4 +
              (optimalSampleWiseRisk π (ω.1, ω.2, labelVec f₀ ω.1) q) ^ 2} = 1 := by
  let ε : ℕ → ℝ := fun i ↦ if i = 0 then 1 else (i : ℝ) ^ (-(1 / 4 : ℝ))
  let pt0 : PairTVSpace (Fin 2) := ⟨ce5UDAClass.sourceDist (), ce5UDAClass.targetDist ()⟩
  let E_set : ℕ → Set (PairTVSpace (Fin 2)) := fun _ ↦ {pt0}
  have hε16 : ε 16 = 1 / 2 := by
    have h16 : ε 16 = (16 : ℝ) ^ (-(1 / 4 : ℝ)) := ite_eq_right (by norm_num)
    rw [h16, show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  have hs_p : supportCard (ce5UDAClass.sourceDist ()) = 1 :=
    ce5_supportCard_one ce5_source_support
  have hs_q : supportCard (ce5UDAClass.targetDist ()) = 1 :=
    ce5_supportCard_one ce5_target_support
  have hα_p : minSupportProb (ce5UDAClass.sourceDist ()) = 1 :=
    ce5_minSupportProb_one rfl
  have hα_q : minSupportProb (ce5UDAClass.targetDist ()) = 1 :=
    ce5_minSupportProb_one rfl
  refine ⟨ce5UDAClass, ce5F0, ε, E_set, 1, 1, by norm_num, by norm_num, ?_,
    ce5_rpow_quarter_props.1, ce5_rpow_quarter_props.2.1, ce5_rpow_quarter_props.2.2, ?_, ?_, ?_,
    by omega, by omega, ?_, ?_, ?_⟩
  · intro i; by_cases hi : i = 0
    · simp [ε, hi]
    · rw [show ε i = (i : ℝ) ^ (-(1 / 4 : ℝ)) from ite_eq_right hi]
      exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi)) _
  · intro i hεi
    rw [Metric.packingNumber_singleton ⟨ε i, hεi⟩ pt0]
    refine ⟨le_rfl, ?_⟩; simp only [ENat.toNat_one, Nat.cast_one, Real.log_one]; positivity
  · intro i
    have hmem : () ∈ ggvdvNeighborhood ce5UDAClass (ce5UDAClass.sourceDist ())
        (ce5UDAClass.targetDist ()) (ε i) := by
      rw [mem_ggvdvNeighborhood, pmfHellingerSq_self, zero_mul]
      exact ⟨Set.Subset.rfl, sq_nonneg _⟩
    rw [Finset.sum_eq_single () (fun b _ hb ↦ (hb (Subsingleton.elim b ())).elim)
      (fun h ↦ (h hmem).elim), ce5_priorPairWeight, Real.exp_le_one_iff]
    nlinarith [sq_nonneg (ε i)]
  · intro a₁ a₂ f'; rw [Subsingleton.elim a₁ a₂, sub_self, abs_zero, pmfTVDist_self, mul_zero]
  · rw [minInfiniteAggregatedProb_def]
    refine (Finset.lt_inf'_iff (supportFinset_nonempty _)).mpr fun x hx ↦ ?_
    rw [mem_supportFinset, ce5_target_support] at hx; subst hx
    refine (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun y _ ↦ ?_
    obtain ⟨h0, h1⟩ := ce5_agg_one ce5F0 rfl
    fin_cases y
    · exact (by norm_num : (0 : ℝ) < 99 / 100).trans_eq h0.symm
    · exact (by norm_num : (0 : ℝ) < 1 / 100).trans_eq h1.symm
  · have hK : (supportConsistentClassifiers (ce5UDAClass.sourceDist ()) ce5F0).card = 2 := by
      rw [ce5_supportConsistent ce5F0 rfl, Finset.card_pair ce5_f_ne]
    rw [hs_p, hs_q, hK, hα_p, hα_q, min_self]
    change 0 < 1 - ((1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) ^ 2 *
        Real.exp (-((16 : ℕ) : ℝ) * (ε 16) ^ 2) -
      ((1 : ℕ) : ℝ) * Real.exp (-((16 : ℕ) : ℝ) * 1) -
      ((1 : ℕ) : ℝ) * Real.exp (-((16 : ℕ) : ℝ) * 1)
    rw [hε16]
    have hexp4 : Real.exp (-4 : ℝ) < 1 / 16 := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) 4
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one] at hsum
      have hfac2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
      have hfac3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
      rw [Real.exp_neg, one_div]
      exact (inv_lt_inv₀ (Real.exp_pos (4 : ℝ)) (by norm_num)).mpr (by linarith)
    have hexp16 : Real.exp (-16 : ℝ) < 1 / 16 :=
      (Real.exp_le_exp.mpr (by norm_num : (-16 : ℝ) ≤ -4)).trans_lt hexp4
    norm_num at hexp4 hexp16 ⊢; linarith
  · intro P A hA
    have h_ae : {ω : (Fin 16 → Fin 2) × (Fin 16 → Fin 2) |
        0 < vecProb (ce5UDAClass.sourceDist ()) ω.1 ∧
        0 < vecProb (ce5UDAClass.targetDist ()) ω.2} ⊆
        {ω : (Fin 16 → Fin 2) × (Fin 16 → Fin 2) |
          infiniteSampleWiseRisk ce5UDAClass (optimalInfiniteLearner ce5UDAClass) ()
            (restrictToSupport (ce5UDAClass.sourceDist ()) ce5F0) <
          (eptlu ce5UDAClass (ω.1, ω.2, labelVec ce5F0 ω.1) - A * ε (min 16 16)) ^ 2 / 4 +
            (optimalSampleWiseRisk ce5UDAClass (ω.1, ω.2, labelVec ce5F0 ω.1)
              (ce5UDAClass.targetDist ())) ^ 2} := by
      intro ω ⟨hω1, hω2⟩; rw [Set.mem_ofPred_eq]
      have hxs0 : ω.1 = fun _ ↦ 0 := by
        funext i; exact (ce5_source_support (ω.1 i)).mp ((vecProb_pos_iff _ _).mp hω1 i)
      have hxt1 : ω.2 = fun _ ↦ 1 := by
        funext i; exact (ce5_target_support (ω.2 i)).mp ((vecProb_pos_iff _ _).mp hω2 i)
      have hpost : ∀ g : Fin 2 → Fin 2,
          (posteriorClassifier ce5UDAClass (ω.1, ω.2, labelVec ce5F0 ω.1) g).toReal =
            if g = ce5F0 then 99 / 100 else if g = ce5F1 then 1 / 100 else 0 := fun g ↦ by
        have hcons : consistentClassifiers ω.1 (labelVec ce5F0 ω.1) =
            supportConsistentClassifiers (ce5UDAClass.sourceDist ()) ce5F0 :=
          consistentClassifiers_eq_supportConsistentClassifiers _ _ _
            (fun i ↦ (vecProb_pos_iff _ _).mp hω1 i) fun x hx ↦ ⟨0, by
              rw [ce5_source_support] at hx; rw [hx, hxs0]⟩
        have hm_pos : 0 < pairSampleMarginalWeight ce5UDAClass ω.1 ω.2 := by
          rw [pairSampleMarginalWeight_def]
          have hp0 : 0 < priorPairWeight ce5UDAClass () := ce5_priorPairWeight.symm ▸ one_pos
          exact Finset.single_le_sum (fun a' _ ↦
              mul_nonneg (mul_nonneg (priorPairWeight_nonneg _ _) (vecProb_nonneg _ _))
                (vecProb_nonneg _ _)) (Finset.mem_univ ()) |>.trans_lt'
            (mul_pos (mul_pos hp0 hω1) hω2)
        have hpost1 : pairPosteriorWeight ce5UDAClass ω.1 ω.2 () = 1 := by
          have hs := sum_pairPosteriorWeight ce5UDAClass hm_pos
          rwa [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit] at hs
        have hunl (g' : Fin 2 → Fin 2) :
            unlabeledClassifierPosteriorWeight ce5UDAClass ω.1 ω.2 g' =
              condPriorClassifierWeight ce5UDAClass () g' := by
          rw [unlabeledClassifierPosteriorWeight_def, Finset.univ_unique, Finset.sum_singleton,
            PUnit.default_eq_unit, hpost1, mul_one]
        have hsum_unl : ∑ g' ∈ supportConsistentClassifiers (ce5UDAClass.sourceDist ()) ce5F0,
            unlabeledClassifierPosteriorWeight ce5UDAClass ω.1 ω.2 g' = 1 := by
          simp_rw [hunl]
          rw [ce5_supportConsistent ce5F0 rfl, Finset.sum_pair ce5_f_ne]
          simp only [condPriorClassifierWeight_def, ce5_priorPairWeight, div_one]
          change (ce5UDAClass.prior ((), ce5F0)).toReal +
            (ce5UDAClass.prior ((), ce5F1)).toReal = 1
          simp [ce5UDAClass, ce5PriorW, ce5_f_ne.symm]; norm_num
        rw [posteriorClassifier_toReal_eq_unlabeled_div_supportConsistent ce5UDAClass () ce5F0
          hcons hm_pos (by rw [hsum_unl]; norm_num) g, hsum_unl, div_one,
          ce5_supportConsistent _ rfl, hunl, condPriorClassifierWeight_def,
          ce5_priorPairWeight, div_one]
        change (if g ∈ ({ce5F0, ce5F1} : Finset _) then
          (ce5UDAClass.prior ((), g)).toReal else 0) = _
        simp only [ce5UDAClass, pmfOfRealWeights_toReal, ce5PriorW]
        by_cases h0 : g = ce5F0
        · subst h0; simp
        · by_cases h1 : g = ce5F1
          · subst h1; simp [ce5_f_ne.symm]
          · simp [h0, h1]
      have hpost_eq : posteriorClassifier ce5UDAClass (ω.1, ω.2, labelVec ce5F0 ω.1) =
          infinitePosteriorClassifier ce5UDAClass ()
            (restrictToSupport (ce5UDAClass.sourceDist ()) ce5F0) := by
        ext g
        exact (ENNReal.toReal_eq_toReal_iff' ((posteriorClassifier _ _).apply_ne_top g)
          ((infinitePosteriorClassifier _ _ _).apply_ne_top g)).mp
            ((hpost g).trans (ce5_infPost ce5F0 rfl g).symm)
      have hept_le : eptlu ce5UDAClass (ω.1, ω.2, labelVec ce5F0 ω.1) ≤ 1 / 2 := by
        rw [eptlu_def]
        have hval (i : Fin 16) : shannonEntropyBits
            (aggregateClassifier
              (posteriorClassifier ce5UDAClass (ω.1, ω.2, labelVec ce5F0 ω.1)) (ω.2 i)) ≤
            1 / 2 := by
          rw [hpost_eq, show ω.2 i = 1 from congr_fun hxt1 i]
          obtain ⟨h0, h1⟩ := ce5_agg_one ce5F0 rfl
          let agg := aggregateClassifier (infinitePosteriorClassifier ce5UDAClass ()
            (restrictToSupport (ce5UDAClass.sourceDist ()) ce5F0)) 1
          have hbin : shannonEntropyBits agg = binEntropyBits (99 / 100) := by
            rw [shannonEntropyBits_def, binEntropyBits_def,
              InformationTheory.pmfShannonEntropyReal_def, Fin.sum_univ_two, h0, h1,
              Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
            norm_num
          rw [hbin]
          have hbin_le := binEntropyBits_le_two_mul_sqrt
            (show (99 / 100 : ℝ) ∈ Set.Icc 0 1 by norm_num)
          refine hbin_le.trans ?_
          rw [show (2 : ℝ) * Real.sqrt ((99 / 100) * (1 - 99 / 100)) =
              Real.sqrt (396 / 10000) by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (by norm_num)]
            congr 1; norm_num]
          rw [Real.sqrt_le_iff]; constructor <;> norm_num
        have hsum_le : ∑ i : Fin 16, shannonEntropyBits (aggregateClassifier
            (posteriorClassifier ce5UDAClass (ω.1, ω.2, labelVec ce5F0 ω.1)) (ω.2 i)) ≤
            ∑ _i : Fin 16, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ ↦ hval i
        have hmul := mul_le_mul_of_nonneg_left hsum_le (by norm_num : (0 : ℝ) ≤ (16 : ℝ)⁻¹)
        simpa using hmul.trans_eq (by norm_num)
      have hsq_gt : 1 / 16 ≤ (eptlu ce5UDAClass (ω.1, ω.2, labelVec ce5F0 ω.1) -
          A * ε (min 16 16)) ^ 2 / 4 := by
        rw [min_self, hε16]
        have hdiff : eptlu ce5UDAClass (ω.1, ω.2, labelVec ce5F0 ω.1) -
            A * (1 / 2) ≤ -(1 / 2) := by linarith
        have hsq : (1 / 2 : ℝ) ^ 2 ≤
            (eptlu ce5UDAClass (ω.1, ω.2, labelVec ce5F0 ω.1) - A * (1 / 2)) ^ 2 := by nlinarith
        linarith
      have hopt_nn : 0 ≤ (optimalSampleWiseRisk ce5UDAClass (ω.1, ω.2, labelVec ce5F0 ω.1)
          (ce5UDAClass.targetDist ())) ^ 2 := sq_nonneg _
      rw [ce5_infRisk_opt]; linarith
    have hpos_m : P.real {ω | 0 < vecProb (ce5UDAClass.sourceDist ()) ω.1 ∧
        0 < vecProb (ce5UDAClass.targetDist ()) ω.2} = 1 := by
      have hprod : {ω : (Fin 16 → Fin 2) × (Fin 16 → Fin 2) |
          0 < vecProb (ce5UDAClass.sourceDist ()) ω.1 ∧
          0 < vecProb (ce5UDAClass.targetDist ()) ω.2} =
          {xs | 0 < vecProb (ce5UDAClass.sourceDist ()) xs} ×ˢ
          {xt | 0 < vecProb (ce5UDAClass.targetDist ()) xt} := by ext ω; simp
      rw [hprod, Measure.real, Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real,
        ← Measure.real, ce5_pi_vecProb_pos_real_eq_one _ 16,
        ce5_pi_vecProb_pos_real_eq_one _ 16, mul_one]
    exact le_antisymm ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
      (hpos_m ▸ measureReal_mono h_ae (measure_ne_top _ _))

/-- Counterexample refuting the literal target-coverage claim in `sec/Apdx.tex:735`: on
`X = Fin 2`, `Y = Fin 2`, `α = Unit`, `q = (1/4) δ₀ + (3/4) δ₁`, and `n = 2`, the sample
`xt = ![0, 1]` visits every point of `q.support`, yet
`eptlu π (xs, xt, ys) ≠ ptlu π (xs, xt, ys) q`
because empirical frequencies `(1/2, 1/2)` differ from `(1/4, 3/4)`. -/
theorem exists_target_cover_eptlu_ne_ptlu :
    ∃ (π : UDAClass Unit (Fin 2) (Fin 2)) (s : UDASample (Fin 2) (Fin 2) 1 2),
      (∀ x ∈ (π.targetDist ()).support, ∃ i : Fin 2, s.2.1 i = x) ∧
      eptlu π s ≠ ptlu π s (π.targetDist ()) := by
  let qW : Fin 2 → ℝ := ![1 / 4, 3 / 4]
  let q : PMF (Fin 2) := pmfOfRealWeights qW (fun i ↦ by fin_cases i <;> norm_num [qW])
    (by simp [Fin.sum_univ_two, qW]; norm_num)
  let priorW : Unit × (Fin 2 → Fin 2) → ℝ :=
    fun z ↦ if z.2 = ce5F0 then 1 / 2 else if z.2 = ce5F1 then 1 / 2 else 0
  have hprior_nn : ∀ z, 0 ≤ priorW z := fun z ↦ by dsimp [priorW]; split_ifs <;> norm_num
  have hprior_sum : ∑ z : Unit × (Fin 2 → Fin 2), priorW z = 1 := by
    rw [Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit]
    exact ce5_two_weights_sum (fun g ↦ priorW ((), g)) (fun _ ↦ rfl) (by norm_num)
  let π : UDAClass Unit (Fin 2) (Fin 2) :=
    { sourceDist := fun _ ↦ PMF.pure 0
      targetDist := fun _ ↦ q
      prior := pmfOfRealWeights priorW hprior_nn hprior_sum }
  let s : UDASample (Fin 2) (Fin 2) 1 2 := (![0], ![0, 1], ![0])
  have hcover : ∀ x ∈ (π.targetDist ()).support, ∃ i : Fin 2, s.2.1 i = x := fun x _ ↦ by
    fin_cases x; exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  have hpost : ∀ g : Fin 2 → Fin 2,
      (posteriorClassifier π s g).toReal =
        if g = ce5F0 then 1 / 2 else if g = ce5F1 then 1 / 2 else 0 := fun g ↦ by
    have hsprob : ∀ f' : Fin 2 → Fin 2, (if f' 0 = 0 then (3 / 16 : ℝ) else 0) =
        sampleProb (π.sourceDist ()) (π.targetDist ()) f' s := fun f' ↦ by
      rw [sampleProb_def]
      have hvec_s : vecProb (π.sourceDist ()) s.1 = 1 := by simp [π, vecProb_def, s]
      have hvec_t : vecProb (π.targetDist ()) s.2.1 = 3 / 16 := by
        change vecProb q ![0, 1] = 3 / 16
        rw [vecProb_def, Fin.prod_univ_two]; simp [q, qW]; norm_num
      by_cases hf' : f' 0 = 0
      · have hlbl : s.2.2 = labelVec f' s.1 := by
          funext i; rw [Subsingleton.elim i 0]; simp [s, labelVec_apply, hf']
        rw [ite_eq_left hlbl, hvec_s, hvec_t, ite_eq_left hf']; norm_num
      · have hlbl : s.2.2 ≠ labelVec f' s.1 := fun h ↦ by
          have := congr_fun h 0; simp [s, labelVec_apply] at this; exact hf' this.symm
        rw [ite_eq_right hlbl, ite_eq_right hf']
    have hjw : ∀ f' : Fin 2 → Fin 2,
        jointSampleWeight π () f' s = (3 / 16 : ℝ) * priorW ((), f') := fun f' ↦ by
      rw [jointSampleWeight_def, ← hsprob f']
      by_cases h0 : f' = ce5F0
      · subst h0; simp [π, priorW, show ce5F0 0 = 0 by decide, mul_comm]
      · by_cases h1 : f' = ce5F1
        · subst h1; simp [π, priorW, ce5_f_ne.symm, show ce5F1 0 = 0 by decide, mul_comm]
        · simp [π, priorW, h0, h1]
    have hm : sampleMarginalWeight π s = 3 / 16 := by
      rw [sampleMarginalWeight_def, Finset.univ_unique, Finset.sum_singleton,
        PUnit.default_eq_unit]
      simp_rw [hjw, ← Finset.mul_sum]
      have hsum1 : ∑ f' : Fin 2 → Fin 2, priorW ((), f') = 1 := by
        simpa [Fintype.sum_prod_type] using hprior_sum
      rw [hsum1, mul_one]
    rw [posteriorClassifier_toReal_of_pos π (by rw [hm]; norm_num), posteriorWeight_def,
      Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit, hjw, hm]
    by_cases h0 : g = ce5F0
    · subst h0; simp [priorW]
    · by_cases h1 : g = ce5F1
      · subst h1; simp [priorW, ce5_f_ne.symm]
      · simp [priorW, h0, h1]
  have hagg0 : aggregateClassifier (posteriorClassifier π s) 0 = PMF.pure 0 := by
    ext y
    rw [← ENNReal.toReal_eq_toReal_iff' ((aggregateClassifier _ 0).apply_ne_top y)
      ((PMF.pure (0 : Fin 2)).apply_ne_top y), ce5_agg_eval hpost 0 y]
    fin_cases y
    · simp [ce5F0, ce5F1]; norm_num
    · simp [ce5F0, ce5F1]
  have hagg1 : ∀ y : Fin 2, (aggregateClassifier (posteriorClassifier π s) 1 y).toReal = 1 / 2 :=
    fun y ↦ by rw [ce5_agg_eval hpost 1 y]; fin_cases y <;> norm_num [ce5F0, ce5F1]
  have hH0 : shannonEntropyBits (aggregateClassifier (posteriorClassifier π s) 0) = 0 := by
    rw [hagg0, shannonEntropyBits_def, InformationTheory.pmfShannonEntropyReal_def,
      Fin.sum_univ_two]; simp
  have hH1 : shannonEntropyBits (aggregateClassifier (posteriorClassifier π s) 1) = 1 := by
    rw [shannonEntropyBits_def, InformationTheory.pmfShannonEntropyReal_def, Fin.sum_univ_two,
      hagg1 0, hagg1 1]
    simp only [Real.negMulLog]
    rw [show -(1 / 2 : ℝ) * Real.log (1 / 2) + -(1 / 2) * Real.log (1 / 2) = Real.log 2 by
      rw [one_div, Real.log_inv]; ring]
    exact div_self (Real.log_pos one_lt_two).ne'
  have hept : eptlu π s = 1 / 2 := by
    rw [eptlu_def, Fin.sum_univ_two]; change (2 : ℝ)⁻¹ * (shannonEntropyBits
      (aggregateClassifier (posteriorClassifier π s) (s.2.1 0)) +
      shannonEntropyBits (aggregateClassifier (posteriorClassifier π s) (s.2.1 1))) = 1 / 2
    dsimp [s]; rw [hH0, hH1]; norm_num
  have hptl : ptlu π s (π.targetDist ()) = 3 / 4 := by
    rw [ptlu_def, Fin.sum_univ_two, hH0, hH1]
    change (q 0).toReal * 0 + (q 1).toReal * 1 = 3 / 4
    simp [q, qW]
  exact ⟨π, s, hcover, by rw [hept, hptl]; norm_num⟩

end LiteralCounterexamples

end Papers.arxiv_2507_06552

end
