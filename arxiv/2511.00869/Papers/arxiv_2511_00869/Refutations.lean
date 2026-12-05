module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hue T. Nguyen, Tan D. Tran, Nguyen Long
   Giang, Canh V. Pham, "Fast Stochastic Greedy Algorithm for $k$-Submodular Cover Problem",
   arXiv:2511.00869v1, https://arxiv.org/abs/2511.00869v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.PMF.Event
public import CslibFrontier.Probability.PMF.Expect
public import Papers.arxiv_2511_00869.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Standing-Hypothesis Non-Vacuity and Formal Refutations of Theorems 1 and 2

This module provides:

1. **Standing-hypothesis non-vacuity witness** (`standing_hypotheses_nonvacuous`): a concrete,
   non-degenerate, strictly non-modular `KSCInstance (Fin 4) 2` built from the paper's extended
   Product Revenue objective (`revenueFn`, `main.tex:496–498`) with $k = 2$, $T = 6$, and
   $\mathsf{opt} = 2$.
2. **Formal refutations of Theorem 1 (`\label{theo:fba-opt}`, `main.tex:395–437`)**:
   - `theorem1_refutation_approx`: a concrete instance on `Fin 1000` (`k = 2`, `opt = 50`,
     `v = 1000`, `δ = 19/20`, `ε = 1/4`, `T = 50`) satisfying all standing and local hypotheses
     where **both** $t = \lceil \frac{v}{2}\ln(1/\delta) \rceil = 26$ and $t + 1 = 27$
     (`for j = 0 to ceil(...)`), under **any** valid argmax tie-breaking rule and on **both**
     untruncated $f$ and truncated $\min\{f, T/2\}$, satisfy
     $\Pr[f(\mathbf{s}) \ge (1 - e^{-\frac{v}{\mathsf{opt}}\ln(1/\delta)}) T/2] < 1 - \delta$;
   - `theorem1_refutation_small_exact`: a tiny 2-step exact rational counterexample on `Fin 20`
     (`k = 2`, `v = 17`, `opt = 3`, `δ = 4/5`, `T = 3`, `t = 2`) with success probability
     $\le 638/3249 < 1/5 = 1 - \delta$;
   - `theorem1_refutation_support_size`: disproof of the claimed equality
     $|\mathrm{supp}(\mathbf{s})| = (1 + \ln(1/\delta)) v$ whenever $v = n$;
   - `theorem1_refutation_step_eq14`: direct counterexample on `Fin 2` (`k = 2`, `opt = 2`)
     refuting proof step compiled Equation (24) (`\label{ine-1}`, `main.tex:421`) under
     $R^1 \cap X^1 \neq \emptyset$;
   - `theorem1_refutation_sample_size_breakdown`: shows that for every $\delta \in (0, e^{-2})$
     (witnessed by $\delta = 1/10$ from Section 4), `sgOptIters v δ > v`, so the denominator
     $v - j + 1$ in Lemma 1 (`main.tex:349`) vanishes at iteration $j = v + 1$.
3. **Formal refutations of Theorem 2 (`\label{theo:fb}`, `main.tex:459–489`)**:
   - `theorem2_refutation_bicriteria_impossible`: algorithm-independent impossibility showing
     that for $\epsilon = 1/4 \in (0, 1/2)$ and $\delta = 1/2 \in (0, 1)$, on a concrete
     2-element instance (`k = 2`, `T = 1`, `opt = 1`), **no** $k$-set satisfies the claimed
     $((1+\epsilon)\ln(1/\delta), (1-\delta)/2)$-bicriteria approximation (probability $0 < 1/2$);
   - `theorem2_refutation_argmax_rule`: direct refutation of Algorithm 2's literal `argmax`
     selection rule (`main.tex:451`) in the regime $\epsilon = 1/4, \delta = 1/5$, violating both
     Theorem 2's $(1+\epsilon)\ln(1/\delta)$ and Table 1's $(1+\epsilon)(1 + \ln(1/\delta))$.

## Main results

- `Papers.arxiv_2511_00869.standing_hypotheses_nonvacuous`
- `Papers.arxiv_2511_00869.theorem1_refutation_approx`
- `Papers.arxiv_2511_00869.theorem1_refutation_small_exact`
- `Papers.arxiv_2511_00869.theorem1_refutation_support_size`
- `Papers.arxiv_2511_00869.theorem1_refutation_step_eq14`
- `Papers.arxiv_2511_00869.theorem1_refutation_sample_size_breakdown`
- `Papers.arxiv_2511_00869.theorem2_refutation_bicriteria_impossible`
- `Papers.arxiv_2511_00869.theorem2_refutation_argmax_rule`
-/

public section

namespace Papers.arxiv_2511_00869

/-! ## Standing-Hypothesis Non-Vacuity Witness -/

section NonVacuity

/-- Concrete non-degenerate `KSCInstance (Fin 4) 2` using the extended Product Revenue function
(`main.tex:496–498`) with unit weights $w_{uv} = 1$, exponents $\alpha_{u,i} = 1/2$, and
threshold $T = 6$. -/
noncomputable def revenueWitnessInstance : KSCInstance (Fin 4) 2 where
  hk := le_rfl
  f := revenueFn (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ (1 / 2 : ℝ))
  nonneg := revenueFn_nonneg (fun _ _ ↦ by norm_num) _
  normalized := revenueFn_empty _ (fun _ _ ↦ by norm_num)
  ksubmodular := isKSubmodular_revenueFn (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
    (fun _ _ ↦ by norm_num)
  monotone := isMonotoneK_revenueFn (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
  T := 6
  T_nonneg := by norm_num
  feasible := by
    let x : KSet (Fin 4) 2 :=
      ((KSet.empty : KSet (Fin 4) 2).addElem 0 0).addElem 1 1
    refine ⟨x, ?_⟩
    have h0 : x.suppAt 0 = {0} := by
      ext e
      simp only [KSet.mem_suppAt, Finset.mem_singleton, x]
      fin_cases e <;> simp
    have h1 : x.suppAt 1 = {1} := by
      ext e
      simp only [KSet.mem_suppAt, Finset.mem_singleton, x]
      fin_cases e <;> simp
    rw [revenueFn_eq]
    simp only [Fin.sum_univ_two, h0, h1, Finset.sum_singleton, Real.one_rpow]
    norm_num

/-- **Standing-hypothesis non-vacuity**: there exists a concrete non-degenerate `KSCInstance`
with $k = 2$, $T > 0$, $\mathsf{opt} = 2$, and a strictly non-modular $k$-submodular objective
(realized by the paper's Product Revenue function `revenueFn`). -/
theorem standing_hypotheses_nonvacuous :
    ∃ inst : KSCInstance (Fin 4) 2,
      0 < inst.T ∧ inst.optSize = 2 ∧
        ∃ x y : KSet (Fin 4) 2,
          inst.f (KSet.kInf x y) + inst.f (KSet.kSup x y) < inst.f x + inst.f y := by
  refine ⟨revenueWitnessInstance, by norm_num [revenueWitnessInstance], ?_, ?_⟩
  · -- Prove optSize = 2
    let x2 : KSet (Fin 4) 2 :=
      ((KSet.empty : KSet (Fin 4) 2).addElem 0 0).addElem 1 1
    have hfeas2 : revenueWitnessInstance.IsFeasible x2 := by
      rw [KSCInstance.isFeasible_iff]
      have h0 : x2.suppAt 0 = {0} := by
        ext e; simp only [KSet.mem_suppAt, Finset.mem_singleton, x2]; fin_cases e <;> simp
      have h1 : x2.suppAt 1 = {1} := by
        ext e; simp only [KSet.mem_suppAt, Finset.mem_singleton, x2]; fin_cases e <;> simp
      change (6 : ℝ) ≤ revenueFn (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ (1 / 2 : ℝ)) x2
      rw [revenueFn_eq]
      simp only [Fin.sum_univ_two, h0, h1, Finset.sum_singleton, Real.one_rpow]
      norm_num
    have hsz2 : x2.size = 2 := by
      rw [KSet.size_eq_card_supp]
      have hs : x2.supp = {0, 1} := by
        ext e; simp only [KSet.mem_supp, Finset.mem_insert, Finset.mem_singleton, x2]
        fin_cases e <;> simp
      rw [hs]
      decide
    have hle2 : revenueWitnessInstance.optSize ≤ 2 :=
      (revenueWitnessInstance.optSize_le_of_isFeasible hfeas2).trans (le_of_eq hsz2)
    have hge2 : 2 ≤ revenueWitnessInstance.optSize := by
      rcases revenueWitnessInstance.exists_optimal with ⟨o, ho, hsz⟩
      rw [← hsz]
      by_contra hlt
      have ho_le1 : o.size ≤ 1 := by omega
      have hsum_card : (o.suppAt 0).card + (o.suppAt 1).card ≤ 1 := by
        have h := o.size_eq_sum_card_suppAt
        simp only [Fin.sum_univ_two] at h
        omega
      have hval_le : revenueWitnessInstance.f o ≤ 4 := by
        change revenueFn (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ (1 / 2 : ℝ)) o ≤ 4
        rw [revenueFn_eq]
        simp only [Fin.sum_univ_two, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hterm : ((o.suppAt 0).card : ℝ) ^ (1 / 2 : ℝ) +
            ((o.suppAt 1).card : ℝ) ^ (1 / 2 : ℝ) ≤ 1 := by
          rcases (by omega : (o.suppAt 0).card = 0 ∨ (o.suppAt 1).card = 0) with h0 | h1
          · have h1le : (o.suppAt 1).card ≤ 1 := by omega
            have h1r : ((o.suppAt 1).card : ℝ) ≤ 1 := by exact_mod_cast h1le
            have hrp : ((o.suppAt 1).card : ℝ) ^ (1 / 2 : ℝ) ≤ 1 := by
              calc ((o.suppAt 1).card : ℝ) ^ (1 / 2 : ℝ)
                  ≤ (1 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg _) h1r (by norm_num)
                _ = 1 := Real.one_rpow _
            rw [h0, Nat.cast_zero, Real.zero_rpow (by norm_num), zero_add]
            exact hrp
          · have h0le : (o.suppAt 0).card ≤ 1 := by omega
            have h0r : ((o.suppAt 0).card : ℝ) ≤ 1 := by exact_mod_cast h0le
            have hrp : ((o.suppAt 0).card : ℝ) ^ (1 / 2 : ℝ) ≤ 1 := by
              calc ((o.suppAt 0).card : ℝ) ^ (1 / 2 : ℝ)
                  ≤ (1 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg _) h0r (by norm_num)
                _ = 1 := Real.one_rpow _
            rw [h1, Nat.cast_zero, Real.zero_rpow (by norm_num), add_zero]
            exact hrp
        simp only [Finset.card_univ, Fintype.card_fin]
        norm_num
        linarith
      have hfeas_o : (6 : ℝ) ≤ revenueWitnessInstance.f o :=
        (revenueWitnessInstance.isFeasible_iff o).mp
          ((revenueWitnessInstance.isOptimal_iff o).mp ho).1
      linarith
    omega
  · -- Strict $k$-submodularity witness: x = ({0}, ∅), y = ({1}, ∅)
    let x : KSet (Fin 4) 2 := (KSet.empty : KSet (Fin 4) 2).addElem 0 0
    let y : KSet (Fin 4) 2 := (KSet.empty : KSet (Fin 4) 2).addElem 1 0
    refine ⟨x, y, ?_⟩
    have hinf0 : (KSet.kInf x y).suppAt 0 = ∅ := by
      ext e; simp only [KSet.mem_suppAt, KSet.kInf_pos, Finset.notMem_empty, iff_false, x, y]
      fin_cases e <;> simp
    have hinf1 : (KSet.kInf x y).suppAt 1 = ∅ := by
      ext e; simp only [KSet.mem_suppAt, KSet.kInf_pos, Finset.notMem_empty, iff_false, x, y]
      fin_cases e <;> simp
    have hsup0 : (KSet.kSup x y).suppAt 0 = {0, 1} := by
      ext e
      simp only [KSet.mem_suppAt, KSet.kSup_pos, Finset.mem_insert, Finset.mem_singleton, x, y]
      fin_cases e <;> simp
    have hsup1 : (KSet.kSup x y).suppAt 1 = ∅ := by
      ext e; simp only [KSet.mem_suppAt, KSet.kSup_pos, Finset.notMem_empty, iff_false, x, y]
      fin_cases e <;> simp
    have hx0 : x.suppAt 0 = {0} := by
      ext e; simp only [KSet.mem_suppAt, Finset.mem_singleton, x]; fin_cases e <;> simp
    have hx1 : x.suppAt 1 = ∅ := by
      ext e; simp only [KSet.mem_suppAt, Finset.notMem_empty, iff_false, x]; fin_cases e <;> simp
    have hy0 : y.suppAt 0 = {1} := by
      ext e; simp only [KSet.mem_suppAt, Finset.mem_singleton, y]; fin_cases e <;> simp
    have hy1 : y.suppAt 1 = ∅ := by
      ext e; simp only [KSet.mem_suppAt, Finset.notMem_empty, iff_false, y]; fin_cases e <;> simp
    change revenueFn (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ (1 / 2 : ℝ)) (KSet.kInf x y) +
        revenueFn (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ (1 / 2 : ℝ)) (KSet.kSup x y) <
      revenueFn (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ (1 / 2 : ℝ)) x +
        revenueFn (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ (1 / 2 : ℝ)) y
    have hcard01 : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
    rw [revenueFn_eq, revenueFn_eq, revenueFn_eq, revenueFn_eq]
    simp only [Fin.sum_univ_two, hinf0, hinf1, hsup0, hsup1, hx0, hx1, hy0, hy1,
      Finset.sum_const, hcard01, Finset.card_empty, Finset.card_singleton, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
      Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.one_rpow]
    have h2lt : (2 : ℝ) ^ (1 / 2 : ℝ) < 2 := by
      have hsq : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (1 / 2 : ℝ)]
    linarith

end NonVacuity

/-! ## Rational Exponential-Moment (Chernoff) Upper Bound for `SGOpt` -/

section ChernoffBound

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}

/-- Number of elements of a target subset `S` present in `supp(s)`. -/
def targetHits (S : Finset V) (s : KSet V k) : ℕ :=
  (s.supp ∩ S).card

theorem targetHits_empty (S : Finset V) : targetHits (k := k) S KSet.empty = 0 := by
  simp [targetHits]

/-- Helper bound: adding an element from `R` increases `targetHits S s` by at most `1`, and by
`0` if `R` is disjoint from `S`. -/
private theorem pow_targetHits_step_le {f : KSet V k → ℝ}
    {pick : KSet V k → Finset V → KSet V k} (hpick : IsValidGreedyRule f pick)
    (S : Finset V) {c : ℝ} (hc : 1 ≤ c) (s : KSet V k) (R : Finset V) :
    c ^ targetHits S (pick s R) ≤
      c ^ targetHits S s * (1 + (c - 1) * if (R ∩ S).Nonempty then (1 : ℝ) else 0) := by
  have hc0 : 0 ≤ c := by linarith
  by_cases hne : R.Nonempty
  · rcases ((isValidGreedyRule_iff f pick).mp hpick s R).1 hne with ⟨e, i, hg, heq⟩
    rw [heq]
    have heR : e ∈ R := ((isGreedyPick_iff f s R e i).mp hg).1
    by_cases hRS : (R ∩ S).Nonempty
    · simp only [hRS, ↓reduceIte, mul_one, add_sub_cancel]
      have hle : targetHits S (s.addElem e i) ≤ targetHits S s + 1 := by
        rw [targetHits, targetHits, KSet.supp_addElem]
        have hsub : insert e s.supp ∩ S ⊆ insert e (s.supp ∩ S) := by
          intro u hu
          simp only [Finset.mem_inter, Finset.mem_insert] at hu ⊢
          tauto
        exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      calc c ^ targetHits S (s.addElem e i)
          ≤ c ^ (targetHits S s + 1) := pow_le_pow_right₀ hc hle
        _ = c ^ targetHits S s * c := pow_succ c _
    · simp only [hRS, ↓reduceIte, mul_zero, add_zero, mul_one]
      have henotS : e ∉ S := fun heS ↦ hRS ⟨e, Finset.mem_inter.mpr ⟨heR, heS⟩⟩
      have heq_hits : targetHits S (s.addElem e i) = targetHits S s := by
        rw [targetHits, targetHits, KSet.supp_addElem]
        congr 1
        ext u
        simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hu, hS⟩
          · exact absurd hS henotS
          · exact ⟨hu, hS⟩
        · rintro ⟨hu, hS⟩
          exact ⟨Or.inr hu, hS⟩
      rw [heq_hits]
  · have hemp : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [((isValidGreedyRule_iff f pick).mp hpick s R).2 hemp]
    have hRS : ¬ (R ∩ S).Nonempty := by simp [hemp]
    simp [hRS]

/-- **Exponential-moment (rational Chernoff) bound for `sgOptLoopPMF`**: if at every iteration
`j < t`, the uniform sample size `upsSchedule (j + 1)` satisfies
`(|S| * upsSchedule (j + 1)) / (|V| - j) ≤ p`, then for any `c ≥ 1` and any valid greedy
tie-breaking rule `pick`,
$\mathbb{E}[c^{|\mathrm{supp}(\mathbf{s}^t) \cap S|}] \le (1 + (c - 1) p)^t$. -/
theorem mgf_targetHits_sgOptLoopPMF_le {f : KSet V k → ℝ}
    {pick : KSet V k → Finset V → KSet V k} (hpick : IsValidGreedyRule f pick)
    (upsSchedule : ℕ → ℕ) (S : Finset V) {c p : ℝ} (hc : 1 ≤ c) (hp : 0 ≤ p) (t : ℕ)
    (ht_lt : t ≤ Fintype.card V)
    (hp_bound : ∀ j : ℕ, j < t →
      (S.card : ℝ) * (upsSchedule (j + 1) : ℝ) / ((Fintype.card V - j : ℕ) : ℝ) ≤ p) :
    ∑ s : KSet V k, ((sgOptLoopPMF pick upsSchedule t) s).toReal * c ^ targetHits S s ≤
      (1 + (c - 1) * p) ^ t := by
  induction t with
  | zero =>
    rw [sgOptLoopPMF_zero, pow_zero]
    have hsum : ∑ s : KSet V k, ((PMF.pure (KSet.empty : KSet V k)) s).toReal *
        c ^ targetHits S s = c ^ targetHits S (KSet.empty : KSet V k) := by
      rw [Finset.sum_eq_single KSet.empty]
      · simp
      · intro s _ hs
        simp [PMF.pure_apply_of_ne _ _ hs]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, targetHits_empty, pow_zero]
  | succ j ih =>
    have hj_lt : j < Fintype.card V := by omega
    have hih := ih (by omega) (fun i hi ↦ hp_bound i (by omega))
    rw [sgOptLoopPMF_succ, Cslib.Probability.PMF.sum_bind_mul]
    have hstep_le : ∀ s : KSet V k,
        ((sgOptLoopPMF pick upsSchedule j) s).toReal *
          ∑ s' : KSet V k, ((sgOptStepPMF pick (upsSchedule (j + 1)) s) s').toReal *
            c ^ targetHits S s' ≤
        ((sgOptLoopPMF pick upsSchedule j) s).toReal *
          (c ^ targetHits S s * (1 + (c - 1) * p)) := by
      intro s
      by_cases hs : (sgOptLoopPMF pick upsSchedule j) s = 0
      · simp [hs]
      · have hsmem : s ∈ (sgOptLoopPMF pick upsSchedule j).support :=
          (PMF.mem_support_iff _ _).mpr hs
        have hsize : s.size ≤ j := size_le_of_mem_support_sgOptLoopPMF hpick upsSchedule j s hsmem
        set U : Finset V := Finset.univ \ s.supp
        have hU_card : U.card = Fintype.card V - s.size := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, KSet.size_eq_card_supp]
        have hU_ge : Fintype.card V - j ≤ U.card := by omega
        have hU_pos : 0 < U.card := by omega
        have hUne : U.Nonempty := Finset.card_pos.mp hU_pos
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        rw [sgOptStepPMF_eq, Cslib.Probability.PMF.sum_map_mul]
        have h1 : ∑ R : Finset V, ((uniformSubsetPMF U (upsSchedule (j + 1))) R).toReal *
              c ^ targetHits S (pick s R) ≤
            ∑ R : Finset V, ((uniformSubsetPMF U (upsSchedule (j + 1))) R).toReal *
              (c ^ targetHits S s * (1 + (c - 1) * if (R ∩ S).Nonempty then (1 : ℝ) else 0)) := by
          refine Finset.sum_le_sum fun R _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (pow_targetHits_step_le hpick S hc s R)
            ENNReal.toReal_nonneg
        have h2 : ∑ R : Finset V, ((uniformSubsetPMF U (upsSchedule (j + 1))) R).toReal *
              (c ^ targetHits S s * (1 + (c - 1) * if (R ∩ S).Nonempty then (1 : ℝ) else 0)) =
            c ^ targetHits S s * (1 + (c - 1) *
              ((uniformSubsetPMF U (upsSchedule (j + 1))).toOuterMeasure
                {R : Finset V | (R ∩ S).Nonempty}).toReal) := by
          have hfactor : ∀ R : Finset V,
              ((uniformSubsetPMF U (upsSchedule (j + 1))) R).toReal *
                (c ^ targetHits S s * (1 + (c - 1) * if (R ∩ S).Nonempty then (1 : ℝ) else 0)) =
              c ^ targetHits S s *
                (((uniformSubsetPMF U (upsSchedule (j + 1))) R).toReal *
                  (1 + (c - 1) * if (R ∩ S).Nonempty then (1 : ℝ) else 0)) := fun _ ↦ by ring
          simp_rw [hfactor, ← Finset.mul_sum]
          congr 1
          rw [Cslib.Probability.PMF.sum_affine,
            Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
          simp only [Set.mem_ofPred_eq]
        have hprob_le : ((uniformSubsetPMF U (upsSchedule (j + 1))).toOuterMeasure
              {R : Finset V | (R ∩ S).Nonempty}).toReal ≤ p := by
          have hsub := uniformSubsetPMF_prob_inter_nonempty_le U S (upsSchedule (j + 1)) hUne
          have hnum : ((U ∩ S).card * min (upsSchedule (j + 1)) U.card : ℝ) ≤
              (S.card : ℝ) * (upsSchedule (j + 1) : ℝ) := by
            have hUS : ((U ∩ S).card : ℝ) ≤ (S.card : ℝ) :=
              Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
            have hmin : ((min (upsSchedule (j + 1)) U.card : ℕ) : ℝ) ≤
                (upsSchedule (j + 1) : ℝ) := Nat.cast_le.mpr (min_le_left _ _)
            exact mul_le_mul hUS hmin (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          have hden_pos : (0 : ℝ) < ((Fintype.card V - j : ℕ) : ℝ) :=
            Nat.cast_pos.mpr (by omega)
          have hden_le : ((Fintype.card V - j : ℕ) : ℝ) ≤ (U.card : ℝ) :=
            Nat.cast_le.mpr hU_ge
          have hdiv : ((U ∩ S).card * min (upsSchedule (j + 1)) U.card : ℝ) / (U.card : ℝ) ≤
              (S.card : ℝ) * (upsSchedule (j + 1) : ℝ) / ((Fintype.card V - j : ℕ) : ℝ) :=
            div_le_div₀ (by positivity) hnum hden_pos hden_le
          exact (hsub.trans hdiv).trans (hp_bound j (Nat.lt_succ_self j))
        have h3 : c ^ targetHits S s * (1 + (c - 1) *
              ((uniformSubsetPMF U (upsSchedule (j + 1))).toOuterMeasure
                {R : Finset V | (R ∩ S).Nonempty}).toReal) ≤
            c ^ targetHits S s * (1 + (c - 1) * p) := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by linarith) _)
          have hc1 : 0 ≤ c - 1 := by linarith
          linarith [mul_le_mul_of_nonneg_left hprob_le hc1]
        exact (h1.trans (le_of_eq h2)).trans h3
    calc ∑ s : KSet V k, ((sgOptLoopPMF pick upsSchedule j) s).toReal *
            ∑ s' : KSet V k, ((sgOptStepPMF pick (upsSchedule (j + 1)) s) s').toReal *
              c ^ targetHits S s'
        ≤ ∑ s : KSet V k, ((sgOptLoopPMF pick upsSchedule j) s).toReal *
            (c ^ targetHits S s * (1 + (c - 1) * p)) := Finset.sum_le_sum fun s _ ↦ hstep_le s
      _ = (∑ s : KSet V k, ((sgOptLoopPMF pick upsSchedule j) s).toReal *
            c ^ targetHits S s) * (1 + (c - 1) * p) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (1 + (c - 1) * p) ^ j * (1 + (c - 1) * p) := by
          refine mul_le_mul_of_nonneg_right hih ?_
          have : 0 ≤ (c - 1) * p := mul_nonneg (by linarith) hp
          linarith
      _ = (1 + (c - 1) * p) ^ (j + 1) := (pow_succ _ _).symm

/-- Markov tail bound from the rational Chernoff MGF bound:
$\Pr[|\mathrm{supp}(\mathbf{s}^t) \cap S| \ge r] \le (1 + (c - 1) p)^t / c^r$. -/
theorem prob_targetHits_ge_le_chernoff {f : KSet V k → ℝ}
    {pick : KSet V k → Finset V → KSet V k} (hpick : IsValidGreedyRule f pick)
    (upsSchedule : ℕ → ℕ) (S : Finset V) {c p : ℝ} (hc : 1 ≤ c) (hp : 0 ≤ p) (t r : ℕ)
    (ht_lt : t ≤ Fintype.card V)
    (hp_bound : ∀ j : ℕ, j < t →
      (S.card : ℝ) * (upsSchedule (j + 1) : ℝ) / ((Fintype.card V - j : ℕ) : ℝ) ≤ p) :
    ((sgOptLoopPMF pick upsSchedule t).toOuterMeasure
      {s : KSet V k | r ≤ targetHits S s}).toReal ≤
      (1 + (c - 1) * p) ^ t / c ^ r := by
  have hc_pos : 0 < c := by linarith
  have hcr_pos : 0 < c ^ r := pow_pos hc_pos r
  rw [le_div_iff₀ hcr_pos, Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite, Finset.sum_mul]
  have hterm : ∀ s : KSet V k,
      ((sgOptLoopPMF pick upsSchedule t) s).toReal *
        (if s ∈ {s : KSet V k | r ≤ targetHits S s} then (1 : ℝ) else 0) * c ^ r ≤
      ((sgOptLoopPMF pick upsSchedule t) s).toReal * c ^ targetHits S s := by
    intro s
    by_cases hs : r ≤ targetHits S s
    · simp only [Set.mem_ofPred_eq, hs, ↓reduceIte, mul_one]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc hs) ENNReal.toReal_nonneg
    · simp only [Set.mem_ofPred_eq, hs, ↓reduceIte, mul_zero, zero_mul]
      exact mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hc_pos.le _)
  exact (Finset.sum_le_sum fun s _ ↦ hterm s).trans
    (mgf_targetHits_sgOptLoopPMF_le hpick upsSchedule S hc hp t ht_lt hp_bound)

end ChernoffBound

/-! ## Formal Refutations of Theorem 1 (`\label{theo:fba-opt}`, `main.tex:395–437`) -/

section Theorem1Refutations

/-- Modular `KSCInstance (Fin 1000) 2` with 50 unit-weight target elements (`optSize = 50`,
`T = 50`), used to refute Theorem 1 (`main.tex:395–398`). -/
def thm1TargetSet : Finset (Fin 1000) :=
  Finset.univ.filter fun i : Fin 1000 ↦ i.val < 50

theorem card_thm1TargetSet : thm1TargetSet.card = 50 := by
  have hbij : thm1TargetSet.card = (Finset.univ : Finset (Fin 50)).card := by
    refine Finset.card_bij (fun (i : Fin 1000) hi ↦
      ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro j _
      exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
  rw [hbij, Finset.card_univ, Fintype.card_fin]

/-- Weight function for `thm1Instance`: `1` on `thm1TargetSet`, `0` elsewhere. -/
def thm1Weight (e : Fin 1000) : ℝ :=
  if e ∈ thm1TargetSet then 1 else 0

theorem modularSupportFn_thm1Weight (s : KSet (Fin 1000) 2) :
    modularSupportFn thm1Weight s = (targetHits thm1TargetSet s : ℝ) := by
  rw [modularSupportFn_eq, targetHits]
  simp only [thm1Weight, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Concrete `KSCInstance (Fin 1000) 2` satisfying every standing hypothesis of Sections 1–2
(`k = 2 ≥ 2`, finite `V`, nonnegative normalized monotone `2`-submodular `f`, `T = 50`,
`optSize = 50`). -/
def thm1Instance : KSCInstance (Fin 1000) 2 where
  hk := le_rfl
  f := modularSupportFn thm1Weight
  nonneg := modularSupportFn_nonneg fun e ↦ by
    dsimp only [thm1Weight]; split_ifs <;> norm_num
  normalized := modularSupportFn_empty thm1Weight
  ksubmodular := isKSubmodular_modularSupportFn fun e ↦ by
    dsimp only [thm1Weight]; split_ifs <;> norm_num
  monotone := isMonotoneK_modularSupportFn fun e ↦ by
    dsimp only [thm1Weight]; split_ifs <;> norm_num
  T := 50
  T_nonneg := by norm_num
  feasible := by
    let o : KSet (Fin 1000) 2 := ⟨fun e ↦ if e ∈ thm1TargetSet then some 0 else none⟩
    refine ⟨o, ?_⟩
    rw [modularSupportFn_thm1Weight, targetHits]
    have hsupp : o.supp = thm1TargetSet := by
      ext e; simp [o]
    rw [hsupp, Finset.inter_self, card_thm1TargetSet]
    norm_num

theorem thm1Instance_optSize : thm1Instance.optSize = 50 := by
  let o : KSet (Fin 1000) 2 := ⟨fun e ↦ if e ∈ thm1TargetSet then some 0 else none⟩
  have hsupp : o.supp = thm1TargetSet := by
    ext e; simp [o]
  have hopt : thm1Instance.IsOptimal o := by
    rw [KSCInstance.isOptimal_iff]
    refine ⟨?_, ?_⟩
    · rw [KSCInstance.isFeasible_iff]
      change (50 : ℝ) ≤ modularSupportFn thm1Weight o
      rw [modularSupportFn_thm1Weight, targetHits, hsupp, Finset.inter_self, card_thm1TargetSet]
      norm_num
    · intro x hx
      rw [KSCInstance.isFeasible_iff] at hx
      change (50 : ℝ) ≤ modularSupportFn thm1Weight x at hx
      rw [modularSupportFn_thm1Weight, targetHits] at hx
      have hcard : 50 ≤ (x.supp ∩ thm1TargetSet).card := by exact_mod_cast hx
      have hle : (x.supp ∩ thm1TargetSet).card ≤ x.size := by
        rw [KSet.size_eq_card_supp]
        exact Finset.card_le_card Finset.inter_subset_left
      rw [KSet.size_eq_card_supp, hsupp, card_thm1TargetSet]
      omega
  rw [thm1Instance.optSize_eq_of_isOptimal hopt, KSet.size_eq_card_supp, hsupp, card_thm1TargetSet]

/-- Auxiliary log bound: `sgOptIters 1000 (19 / 20) = 26`. -/
theorem sgOptIters_thm1_eq : sgOptIters 1000 (19 / 20 : ℝ) = 26 := by
  rw [sgOptIters_eq]
  have hlt : (25 : ℝ) < ((1000 : ℕ) : ℝ) / 2 * Real.log (1 / (19 / 20 : ℝ)) := by
    have h1 : (19 / 20 : ℝ) < Real.exp (-1 / 20 : ℝ) := by
      have h := Real.add_one_lt_exp (by norm_num : (-1 / 20 : ℝ) ≠ 0)
      linarith
    have h2 : Real.exp (1 / 20 : ℝ) < 20 / 19 := by
      rw [show (1 / 20 : ℝ) = -(-1 / 20 : ℝ) by ring, Real.exp_neg]
      have h3 : (Real.exp (-1 / 20 : ℝ))⁻¹ < (19 / 20 : ℝ)⁻¹ :=
        inv_strictAnti₀ (by norm_num) h1
      linarith
    have h3 : (1 / 20 : ℝ) < Real.log (20 / 19 : ℝ) :=
      (Real.lt_log_iff_exp_lt (by norm_num)).mpr h2
    have hdiv : (1 : ℝ) / (19 / 20 : ℝ) = 20 / 19 := by norm_num
    rw [hdiv]
    norm_num
    linarith
  have hle : ((1000 : ℕ) : ℝ) / 2 * Real.log (1 / (19 / 20 : ℝ)) ≤ 26 := by
    have hexp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 13 / 250) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Nat.factorial, Nat.cast_one, Nat.cast_mul, div_one] at hexp
    have h20 : (20 / 19 : ℝ) ≤ Real.exp (13 / 250 : ℝ) := by linarith
    have hlog : Real.log (20 / 19 : ℝ) ≤ 13 / 250 :=
      (Real.log_le_iff_le_exp (by norm_num)).mpr h20
    have hdiv : (1 : ℝ) / (19 / 20 : ℝ) = 20 / 19 := by norm_num
    rw [hdiv]
    norm_num
    linarith
  exact le_antisymm (Nat.ceil_le.mpr hle)
    (Nat.lt_ceil.mpr (by exact_mod_cast hlt))

/-- Auxiliary sample-size bound: for `1 ≤ j ≤ 27`, `sgOptSampleSize 1000 1000 (19 / 20) j ≤ 7`. -/
theorem sgOptSampleSize_thm1_le {j : ℕ} (hj : j ≤ 27) :
    sgOptSampleSize 1000 1000 (19 / 20 : ℝ) j ≤ 7 := by
  rw [sgOptSampleSize_eq]
  refine (min_le_right _ _).trans (Nat.ceil_le.mpr ?_)
  rw [sgOptRawSampleSize_eq]
  push_cast
  have hpos : (0 : ℝ) < (1000 : ℝ) - (j : ℝ) + 1 := by
    have : (j : ℝ) ≤ 27 := Nat.cast_le.mpr hj
    linarith
  rw [div_self hpos.ne', one_mul]
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have he : (2.718 : ℝ) < Real.exp 1 := by
    have h := Real.exp_one_gt_d9
    linarith
  have h7 : (2.718 : ℝ) ^ 7 < Real.exp 7 := by
    calc (2.718 : ℝ) ^ 7 < (Real.exp 1) ^ 7 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
      _ = Real.exp ((7 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 7).symm
      _ = Real.exp 7 := by norm_num
  have hnum : (1000 : ℝ) / (19 / 20 : ℝ) ≤ (2.718 : ℝ) ^ 7 := by norm_num
  linarith

/-- **Formal Refutation of Theorem 1 (`\label{theo:fba-opt}`, `main.tex:395–398`)**:
On `thm1Instance` (`V = Fin 1000`, `k = 2`, `opt = 50`, `T = 50`), with `v = 1000 ≤ n`,
`ε = 1/4 ∈ (0, 1/2)`, and `δ = 19/20 ∈ (0, 1)`, under **any** valid greedy tie-breaking rule
`pick` (for either the original objective `f` or the truncated objective `truncatedObj f T`),
for **both** `t = sgOptIters 1000 (19/20) = 26` and `t = sgOptIters 1000 (19/20) + 1 = 27`,
Algorithm 1 (`SGOpt`) achieves the claimed value
`(1 - exp (-(v / opt) * log (1 / δ))) * (T / 2)` with probability strictly less than `1 - δ`. -/
theorem theorem1_refutation_approx
    {g : KSet (Fin 1000) 2 → ℝ} {pick : KSet (Fin 1000) 2 → Finset (Fin 1000) → KSet (Fin 1000) 2}
    (hpick : IsValidGreedyRule g pick)
    {t : ℕ} (ht : t = sgOptIters 1000 (19 / 20 : ℝ) ∨ t = sgOptIters 1000 (19 / 20 : ℝ) + 1) :
    ((sgOptPMF pick 1000 (19 / 20 : ℝ) t).toOuterMeasure
      {s : KSet (Fin 1000) 2 |
        (1 - Real.exp (-((1000 : ℝ) / (thm1Instance.optSize : ℝ)) *
          Real.log (1 / (19 / 20 : ℝ)))) * (thm1Instance.T / 2) ≤ thm1Instance.f s}).toReal <
      1 - (19 / 20 : ℝ) := by
  have ht_le : t ≤ 27 := by
    rw [sgOptIters_thm1_eq] at ht
    omega
  have htarget_gt16 :
      (16 : ℝ) < (1 - Real.exp (-((1000 : ℝ) / (thm1Instance.optSize : ℝ)) *
        Real.log (1 / (19 / 20 : ℝ)))) * (thm1Instance.T / 2) := by
    rw [thm1Instance_optSize]
    change (16 : ℝ) < (1 - Real.exp (-((1000 : ℝ) / (50 : ℕ)) * Real.log (1 / (19 / 20 : ℝ)))) *
      ((50 : ℝ) / 2)
    have hexp : Real.exp (-((1000 : ℝ) / (50 : ℕ)) * Real.log (1 / (19 / 20 : ℝ))) =
        (19 / 20 : ℝ) ^ 20 := by
      have harg : -((1000 : ℝ) / (50 : ℕ)) * Real.log (1 / (19 / 20 : ℝ)) =
          -((20 : ℕ) * Real.log (20 / 19 : ℝ)) := by norm_num
      rw [harg, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]
      norm_num
    rw [hexp]
    norm_num
  have hsub : {s : KSet (Fin 1000) 2 |
        (1 - Real.exp (-((1000 : ℝ) / (thm1Instance.optSize : ℝ)) *
          Real.log (1 / (19 / 20 : ℝ)))) * (thm1Instance.T / 2) ≤ thm1Instance.f s} ⊆
      {s : KSet (Fin 1000) 2 | 17 ≤ targetHits thm1TargetSet s} := by
    intro s hs
    rw [Set.mem_ofPred_eq] at hs ⊢
    change _ ≤ modularSupportFn thm1Weight s at hs
    rw [modularSupportFn_thm1Weight] at hs
    have hgt : (16 : ℝ) < (targetHits thm1TargetSet s : ℝ) := lt_of_lt_of_le htarget_gt16 hs
    have hnat : 16 < targetHits thm1TargetSet s := by exact_mod_cast hgt
    omega
  have hmono_prob :
      ((sgOptPMF pick 1000 (19 / 20 : ℝ) t).toOuterMeasure
        {s : KSet (Fin 1000) 2 |
          (1 - Real.exp (-((1000 : ℝ) / (thm1Instance.optSize : ℝ)) *
            Real.log (1 / (19 / 20 : ℝ)))) * (thm1Instance.T / 2) ≤ thm1Instance.f s}).toReal ≤
      ((sgOptPMF pick 1000 (19 / 20 : ℝ) t).toOuterMeasure
        {s : KSet (Fin 1000) 2 | 17 ≤ targetHits thm1TargetSet s}).toReal := by
    exact ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      ((sgOptPMF pick 1000 (19 / 20 : ℝ) t).toOuterMeasure.mono hsub)
  have hch := prob_targetHits_ge_le_chernoff hpick
    (sgOptSampleSize (Fintype.card (Fin 1000)) 1000 (19 / 20 : ℝ))
    thm1TargetSet (c := 3) (p := 175 / 487) (by norm_num) (by norm_num) t 17
    (by simp; omega)
    (fun j hj ↦ by
      rw [Fintype.card_fin, card_thm1TargetSet]
      have hups : (sgOptSampleSize 1000 1000 (19 / 20 : ℝ) (j + 1) : ℝ) ≤ 7 :=
        Nat.cast_le.mpr (sgOptSampleSize_thm1_le (by omega))
      have hden_ge : (974 : ℝ) ≤ ((1000 - j : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 974 ≤ 1000 - j)
      calc (50 : ℝ) * (sgOptSampleSize 1000 1000 (19 / 20 : ℝ) (j + 1) : ℝ) /
              ((1000 - j : ℕ) : ℝ)
          ≤ (50 : ℝ) * 7 / 974 := div_le_div₀ (by norm_num)
              (mul_le_mul_of_nonneg_left hups (by norm_num)) (by norm_num) hden_ge
        _ = 175 / 487 := by norm_num)
  rw [← sgOptPMF_eq] at hch
  have hpow : (1 + (3 - 1) * (175 / 487 : ℝ)) ^ t / (3 : ℝ) ^ 17 ≤
      (1 + (3 - 1) * (175 / 487 : ℝ)) ^ 27 / (3 : ℝ) ^ 17 := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact pow_le_pow_right₀ (by norm_num) ht_le
  have hnum : (1 + (3 - 1) * (175 / 487 : ℝ)) ^ 27 / (3 : ℝ) ^ 17 < 1 - (19 / 20 : ℝ) := by
    norm_num
  linarith

/-- Corollary of `theorem1_refutation_approx` for the truncated objective
`truncatedObj thm1Instance.f thm1Instance.T` (`main.tex:307, 319`). -/
theorem theorem1_refutation_approx_truncated
    {pick : KSet (Fin 1000) 2 → Finset (Fin 1000) → KSet (Fin 1000) 2}
    (hpick : IsValidGreedyRule (truncatedObj thm1Instance.f thm1Instance.T) pick)
    {t : ℕ} (ht : t = sgOptIters 1000 (19 / 20 : ℝ) ∨ t = sgOptIters 1000 (19 / 20 : ℝ) + 1) :
    ((sgOptPMF pick 1000 (19 / 20 : ℝ) t).toOuterMeasure
      {s : KSet (Fin 1000) 2 |
        (1 - Real.exp (-((1000 : ℝ) / (thm1Instance.optSize : ℝ)) *
          Real.log (1 / (19 / 20 : ℝ)))) * (thm1Instance.T / 2) ≤
        truncatedObj thm1Instance.f thm1Instance.T s}).toReal <
      1 - (19 / 20 : ℝ) := by
  have hsub : {s : KSet (Fin 1000) 2 |
        (1 - Real.exp (-((1000 : ℝ) / (thm1Instance.optSize : ℝ)) *
          Real.log (1 / (19 / 20 : ℝ)))) * (thm1Instance.T / 2) ≤
        truncatedObj thm1Instance.f thm1Instance.T s} ⊆
      {s : KSet (Fin 1000) 2 |
        (1 - Real.exp (-((1000 : ℝ) / (thm1Instance.optSize : ℝ)) *
          Real.log (1 / (19 / 20 : ℝ)))) * (thm1Instance.T / 2) ≤ thm1Instance.f s} := by
    intro s hs
    rw [Set.mem_ofPred_eq, truncatedObj_eq] at hs
    rw [Set.mem_ofPred_eq]
    exact hs.trans (min_le_left _ _)
  have hmono := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    ((sgOptPMF pick 1000 (19 / 20 : ℝ) t).toOuterMeasure.mono hsub)
  exact lt_of_le_of_lt hmono (theorem1_refutation_approx hpick ht)

/-- Small 20-element modular instance (`n = 20`, `k = 2`, `opt = 3`, `T = 3`) for the exact
2-step rational refutation of Theorem 1. -/
def smallTargetSet : Finset (Fin 20) :=
  Finset.univ.filter fun i : Fin 20 ↦ i.val < 3

theorem card_smallTargetSet : smallTargetSet.card = 3 := by decide

/-- Weight function for `smallInstance`: `1` on `smallTargetSet`, `0` elsewhere. -/
def smallWeight (e : Fin 20) : ℝ :=
  if e ∈ smallTargetSet then 1 else 0

theorem modularSupportFn_smallWeight (s : KSet (Fin 20) 2) :
    modularSupportFn smallWeight s = (targetHits smallTargetSet s : ℝ) := by
  rw [modularSupportFn_eq, targetHits]
  simp only [smallWeight, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Concrete 20-element `KSCInstance (Fin 20) 2` with `T = 3` and `optSize = 3`. -/
def smallInstance : KSCInstance (Fin 20) 2 where
  hk := le_rfl
  f := modularSupportFn smallWeight
  nonneg := modularSupportFn_nonneg fun e ↦ by dsimp only [smallWeight]; split_ifs <;> norm_num
  normalized := modularSupportFn_empty smallWeight
  ksubmodular := isKSubmodular_modularSupportFn fun e ↦ by
    dsimp only [smallWeight]; split_ifs <;> norm_num
  monotone := isMonotoneK_modularSupportFn fun e ↦ by
    dsimp only [smallWeight]; split_ifs <;> norm_num
  T := 3
  T_nonneg := by norm_num
  feasible := by
    let o : KSet (Fin 20) 2 := ⟨fun e ↦ if e ∈ smallTargetSet then some 0 else none⟩
    refine ⟨o, ?_⟩
    rw [modularSupportFn_smallWeight, targetHits]
    have hsupp : o.supp = smallTargetSet := by ext e; simp [o]
    rw [hsupp, Finset.inter_self, card_smallTargetSet]
    norm_num

theorem smallInstance_optSize : smallInstance.optSize = 3 := by
  let o : KSet (Fin 20) 2 := ⟨fun e ↦ if e ∈ smallTargetSet then some 0 else none⟩
  have hsupp : o.supp = smallTargetSet := by ext e; simp [o]
  have hopt : smallInstance.IsOptimal o := by
    rw [KSCInstance.isOptimal_iff]
    refine ⟨?_, ?_⟩
    · rw [KSCInstance.isFeasible_iff]
      change (3 : ℝ) ≤ modularSupportFn smallWeight o
      rw [modularSupportFn_smallWeight, targetHits, hsupp, Finset.inter_self, card_smallTargetSet]
      norm_num
    · intro x hx
      rw [KSCInstance.isFeasible_iff] at hx
      change (3 : ℝ) ≤ modularSupportFn smallWeight x at hx
      rw [modularSupportFn_smallWeight, targetHits] at hx
      have hcard : 3 ≤ (x.supp ∩ smallTargetSet).card := by exact_mod_cast hx
      have hle : (x.supp ∩ smallTargetSet).card ≤ x.size := by
        rw [KSet.size_eq_card_supp]
        exact Finset.card_le_card Finset.inter_subset_left
      rw [KSet.size_eq_card_supp, hsupp, card_smallTargetSet]
      omega
  rw [smallInstance.optSize_eq_of_isOptimal hopt, KSet.size_eq_card_supp, hsupp,
    card_smallTargetSet]

/-- Auxiliary calculation: `sgOptIters 17 (4 / 5) = 2`. -/
theorem sgOptIters_small_eq : sgOptIters 17 (4 / 5 : ℝ) = 2 := by
  rw [sgOptIters_eq]
  have hlt : (1 : ℝ) < ((17 : ℕ) : ℝ) / 2 * Real.log (1 / (4 / 5 : ℝ)) := by
    have h1 : (4 / 5 : ℝ) < Real.exp (-1 / 5 : ℝ) := by
      have h := Real.add_one_lt_exp (by norm_num : (-1 / 5 : ℝ) ≠ 0)
      linarith
    have h2 : Real.exp (1 / 5 : ℝ) < 5 / 4 := by
      rw [show (1 / 5 : ℝ) = -(-1 / 5 : ℝ) by ring, Real.exp_neg]
      have h3 : (Real.exp (-1 / 5 : ℝ))⁻¹ < (4 / 5 : ℝ)⁻¹ :=
        inv_strictAnti₀ (by norm_num) h1
      linarith
    have h3 : (1 / 5 : ℝ) < Real.log (5 / 4 : ℝ) :=
      (Real.lt_log_iff_exp_lt (by norm_num)).mpr h2
    have hdiv : (1 : ℝ) / (4 / 5 : ℝ) = 5 / 4 := by norm_num
    rw [hdiv]
    norm_num
    linarith
  have hle : ((17 : ℕ) : ℝ) / 2 * Real.log (1 / (4 / 5 : ℝ)) ≤ 2 := by
    have hexp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 17) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Nat.factorial, Nat.cast_one, Nat.cast_mul, div_one] at hexp
    have h54 : (5 / 4 : ℝ) ≤ Real.exp (4 / 17 : ℝ) := by linarith
    have hlog : Real.log (5 / 4 : ℝ) ≤ 4 / 17 :=
      (Real.log_le_iff_le_exp (by norm_num)).mpr h54
    have hdiv : (1 : ℝ) / (4 / 5 : ℝ) = 5 / 4 := by norm_num
    rw [hdiv]
    norm_num
    linarith
  exact le_antisymm (Nat.ceil_le.mpr hle) (Nat.lt_ceil.mpr (by exact_mod_cast hlt))

private theorem log_25_le_ten_thirds : Real.log (25 : ℝ) ≤ 10 / 3 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have he : (2.718 : ℝ) < Real.exp 1 := by
    have h := Real.exp_one_gt_d9
    linarith
  have he3 : (2.718 : ℝ) ^ 3 < Real.exp 3 := by
    calc (2.718 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
      _ = Real.exp ((3 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 3).symm
      _ = Real.exp 3 := by norm_num
  have he13 : (4 / 3 : ℝ) ≤ Real.exp (1 / 3 : ℝ) := by
    have h := Real.add_one_le_exp (1 / 3 : ℝ)
    linarith
  have hprod : Real.exp 3 * Real.exp (1 / 3 : ℝ) = Real.exp (10 / 3 : ℝ) := by
    rw [← Real.exp_add]; norm_num
  have h25 : (25 : ℝ) ≤ (2.718 : ℝ) ^ 3 * (4 / 3 : ℝ) := by norm_num
  nlinarith [Real.exp_pos (3 : ℝ), Real.exp_pos (1 / 3 : ℝ)]

/-- Exact 2-step rational refutation of Theorem 1 on `smallInstance` (`V = Fin 20`, `k = 2`,
`v = 17`, `opt = 3`, `δ = 4/5`, `T = 3`, `t = sgOptIters 17 (4/5) = 2`):
under any valid greedy tie-breaking rule, the probability of achieving the Theorem 1 value
is at most `638 / 3249 < 1 / 5 = 1 - δ`. -/
theorem theorem1_refutation_small_exact
    {g : KSet (Fin 20) 2 → ℝ} {pick : KSet (Fin 20) 2 → Finset (Fin 20) → KSet (Fin 20) 2}
    (hpick : IsValidGreedyRule g pick) :
    ((sgOptPMF pick 17 (4 / 5 : ℝ) (sgOptIters 17 (4 / 5 : ℝ))).toOuterMeasure
      {s : KSet (Fin 20) 2 |
        (1 - Real.exp (-((17 : ℝ) / (smallInstance.optSize : ℝ)) *
          Real.log (1 / (4 / 5 : ℝ)))) * (smallInstance.T / 2) ≤ smallInstance.f s}).toReal ≤
      (638 : ℝ) / 3249 ∧ (638 : ℝ) / 3249 < 1 - (4 / 5 : ℝ) := by
  refine ⟨?_, by norm_num⟩
  have hups1 : sgOptSampleSize 20 17 (4 / 5 : ℝ) 1 ≤ 4 := by
    rw [sgOptSampleSize_eq]
    refine (min_le_right _ _).trans (Nat.ceil_le.mpr ?_)
    rw [sgOptRawSampleSize_eq]
    push_cast
    have h25 : (20 : ℝ) / (4 / 5 : ℝ) = 25 := by norm_num
    rw [h25]
    have hlog := log_25_le_ten_thirds
    norm_num
    linarith
  have hups2 : sgOptSampleSize 20 17 (4 / 5 : ℝ) 2 ≤ 4 := by
    rw [sgOptSampleSize_eq]
    refine (min_le_right _ _).trans (Nat.ceil_le.mpr ?_)
    rw [sgOptRawSampleSize_eq]
    push_cast
    have h25 : (20 : ℝ) / (4 / 5 : ℝ) = 25 := by norm_num
    rw [h25]
    have hlog := log_25_le_ten_thirds
    norm_num
    linarith
  have htarget_gt1 :
      (1 : ℝ) < (1 - Real.exp (-((17 : ℝ) / (smallInstance.optSize : ℝ)) *
        Real.log (1 / (4 / 5 : ℝ)))) * (smallInstance.T / 2) := by
    rw [smallInstance_optSize]
    change (1 : ℝ) < (1 - Real.exp (-((17 : ℝ) / (3 : ℕ)) * Real.log (1 / (4 / 5 : ℝ)))) *
      ((3 : ℝ) / 2)
    have hlt3 : Real.exp (-((17 : ℝ) / (3 : ℕ)) * Real.log (1 / (4 / 5 : ℝ))) < 1 / 3 := by
      have hpow : (Real.exp (-((17 : ℝ) / (3 : ℕ)) * Real.log (1 / (4 / 5 : ℝ)))) ^ 3 =
          (4 / 5 : ℝ) ^ 17 := by
        rw [← Real.exp_nat_mul]
        have harg : (3 : ℕ) * (-((17 : ℝ) / (3 : ℕ)) * Real.log (1 / (4 / 5 : ℝ))) =
            -((17 : ℕ) * Real.log (5 / 4 : ℝ)) := by
          have h54 : (1 : ℝ) / (4 / 5 : ℝ) = 5 / 4 := by norm_num
          rw [h54]
          push_cast
          ring
        rw [harg, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]
        norm_num
      have hlt_pow : (Real.exp (-((17 : ℝ) / (3 : ℕ)) * Real.log (1 / (4 / 5 : ℝ)))) ^ 3 <
          (1 / 3 : ℝ) ^ 3 := by
        rw [hpow]; norm_num
      by_contra hge
      push Not at hge
      have hge_pow : (1 / 3 : ℝ) ^ 3 ≤
          (Real.exp (-((17 : ℝ) / (3 : ℕ)) * Real.log (1 / (4 / 5 : ℝ)))) ^ 3 :=
        pow_le_pow_left₀ (by norm_num) hge 3
      linarith
    linarith
  have hsub : {s : KSet (Fin 20) 2 |
        (1 - Real.exp (-((17 : ℝ) / (smallInstance.optSize : ℝ)) *
          Real.log (1 / (4 / 5 : ℝ)))) * (smallInstance.T / 2) ≤ smallInstance.f s} ⊆
      {s : KSet (Fin 20) 2 | 2 ≤ targetHits smallTargetSet s} := by
    intro s hs
    rw [Set.mem_ofPred_eq] at hs ⊢
    change _ ≤ modularSupportFn smallWeight s at hs
    rw [modularSupportFn_smallWeight] at hs
    have hgt : (1 : ℝ) < (targetHits smallTargetSet s : ℝ) := lt_of_lt_of_le htarget_gt1 hs
    have hnat : 1 < targetHits smallTargetSet s := by exact_mod_cast hgt
    omega
  have hmono_prob := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    ((sgOptPMF pick 17 (4 / 5 : ℝ) (sgOptIters 17 (4 / 5 : ℝ))).toOuterMeasure.mono hsub)
  refine hmono_prob.trans ?_
  rw [sgOptIters_small_eq, sgOptPMF_eq, sgOptLoopPMF_succ, sgOptLoopPMF_succ, sgOptLoopPMF_zero,
    PMF.pure_bind, Fintype.card_fin]
  rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite, Cslib.Probability.PMF.sum_bind_mul]
  set ups1 := sgOptSampleSize 20 17 (4 / 5 : ℝ) 1
  set ups2 := sgOptSampleSize 20 17 (4 / 5 : ℝ) 2
  -- Helper: prob(R ∩ X ≠ ∅) for uniformSubsetPMF U r via complement of Disjoint
  have hprob_inter : ∀ (U X : Finset (Fin 20)) (r : ℕ),
      ((uniformSubsetPMF U r).toOuterMeasure {R : Finset (Fin 20) | (R ∩ X).Nonempty}).toReal =
        1 - ((U \ X).card.choose (min r U.card) : ℝ) / (U.card.choose (min r U.card) : ℝ) := by
    intro U X r
    have hcompl : {R : Finset (Fin 20) | Disjoint R X}ᶜ =
        {R : Finset (Fin 20) | (R ∩ X).Nonempty} := by
      ext R
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Finset.disjoint_iff_inter_eq_empty,
        Finset.nonempty_iff_ne_empty]
    have hsum1 := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (uniformSubsetPMF U r)
      {R : Finset (Fin 20) | Disjoint R X}
    rw [hcompl, uniformSubsetPMF_prob_disjoint] at hsum1
    linarith
  -- Step 2 conditional bound given s₁
  have hstep2 : ∀ s₁ : KSet (Fin 20) 2,
      ((sgOptStepPMF pick ups1 KSet.empty) s₁).toReal *
        ∑ s₂ : KSet (Fin 20) 2, ((sgOptStepPMF pick ups2 s₁) s₂).toReal *
          (if s₂ ∈ {s : KSet (Fin 20) 2 | 2 ≤ targetHits smallTargetSet s} then (1 : ℝ) else 0) ≤
      ((sgOptStepPMF pick ups1 KSet.empty) s₁).toReal *
        (if 1 ≤ targetHits smallTargetSet s₁ then (22 : ℝ) / 57 else 0) := by
    intro s₁
    by_cases hs₁ : (sgOptStepPMF pick ups1 KSet.empty) s₁ = 0
    · simp [hs₁]
    · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      rw [sgOptStepPMF_eq, Cslib.Probability.PMF.sum_map_mul]
      have hs₁_mem : s₁ ∈ (sgOptStepPMF pick ups1 KSet.empty).support :=
        (PMF.mem_support_iff _ _).mpr hs₁
      rw [sgOptStepPMF_eq, PMF.mem_support_map_iff] at hs₁_mem
      rcases hs₁_mem with ⟨R₁, hR₁, rfl⟩
      have hs₁_sz : (pick KSet.empty R₁).size ≤ 1 := by
        by_cases hne : R₁.Nonempty
        · rcases ((isValidGreedyRule_iff g pick).mp hpick KSet.empty R₁).1 hne with ⟨e, i, _, heq⟩
          rw [heq, KSet.size_addElem_of_notMem (by simp) i, KSet.size_empty]
        · rw [((isValidGreedyRule_iff g pick).mp hpick KSet.empty R₁).2
            (Finset.not_nonempty_iff_eq_empty.mp hne), KSet.size_empty]
          omega
      by_cases hhit1 : 1 ≤ targetHits smallTargetSet (pick KSet.empty R₁)
      · simp only [hhit1, ↓reduceIte]
        have hhit1_le : targetHits smallTargetSet (pick KSet.empty R₁) ≤
            (pick KSet.empty R₁).size := by
          rw [targetHits, KSet.size_eq_card_supp]
          exact Finset.card_le_card Finset.inter_subset_left
        have hhit1_eq : targetHits smallTargetSet (pick KSet.empty R₁) = 1 := by omega
        have hs₁_eq1 : (pick KSet.empty R₁).size = 1 := by omega
        set s1 := pick KSet.empty R₁
        set U2 := Finset.univ \ s1.supp
        have hU2_card : U2.card = 19 := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
            ← KSet.size_eq_card_supp, hs₁_eq1]
        have hU2S_card : (U2 \ smallTargetSet).card = 17 := by
          have h1 : (U2 ∩ smallTargetSet).card = 2 := by
            have heq_set : U2 ∩ smallTargetSet = smallTargetSet \ (s1.supp ∩ smallTargetSet) := by
              ext e; simp only [U2, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
              tauto
            rw [heq_set, Finset.card_sdiff, Finset.inter_eq_left.mpr Finset.inter_subset_right,
              card_smallTargetSet, ← targetHits, hhit1_eq]
          rw [Finset.card_sdiff, Finset.inter_comm, h1, hU2_card]
        have hpt : ∀ R₂ : Finset (Fin 20),
            (if pick s1 R₂ ∈ {s : KSet (Fin 20) 2 | 2 ≤ targetHits smallTargetSet s} then (1 : ℝ)
              else 0) ≤
            (if (R₂ ∩ smallTargetSet).Nonempty then (1 : ℝ) else 0) := by
          intro R₂
          by_cases h2 : (R₂ ∩ smallTargetSet).Nonempty
          · simp only [h2, ↓reduceIte]; split_ifs <;> norm_num
          · simp only [h2, ↓reduceIte]
            have hnot2 : ¬ (2 ≤ targetHits smallTargetSet (pick s1 R₂)) := by
              have hb := pow_targetHits_step_le hpick smallTargetSet (c := 2) (by norm_num) s1 R₂
              simp only [h2, ↓reduceIte, mul_zero, add_zero, mul_one, hhit1_eq, pow_one] at hb
              intro hge
              have h4 : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ targetHits smallTargetSet (pick s1 R₂) :=
                pow_le_pow_right₀ (by norm_num) hge
              linarith
            simp [Set.mem_ofPred_eq, hnot2]
        have hsum_le : ∑ R₂ : Finset (Fin 20), ((uniformSubsetPMF U2 ups2) R₂).toReal *
              (if pick s1 R₂ ∈ {s : KSet (Fin 20) 2 | 2 ≤ targetHits smallTargetSet s} then (1 : ℝ)
                else 0) ≤
            ((uniformSubsetPMF U2 ups2).toOuterMeasure
              {R : Finset (Fin 20) | (R ∩ smallTargetSet).Nonempty}).toReal := by
          rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
          refine Finset.sum_le_sum fun R₂ _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (hpt R₂) ENNReal.toReal_nonneg
        refine hsum_le.trans ?_
        rw [hprob_inter, hU2_card, hU2S_card]
        have hmin : min ups2 19 = ups2 := min_eq_left (by omega)
        rw [hmin]
        -- Monotone in ups2 ≤ 4: check all 5 values ups2 ∈ {0,1,2,3,4}
        have h5 : ups2 = 0 ∨ ups2 = 1 ∨ ups2 = 2 ∨ ups2 = 3 ∨ ups2 = 4 := by omega
        rcases h5 with h | h | h | h | h <;> rw [h] <;> norm_num [Nat.choose]
      · simp only [hhit1, ↓reduceIte]
        have hhit0 : targetHits smallTargetSet (pick KSet.empty R₁) = 0 := by omega
        refine le_of_eq (Finset.sum_eq_zero fun R₂ _ ↦ ?_)
        have hnot2 : ¬ (2 ≤ targetHits smallTargetSet (pick (pick KSet.empty R₁) R₂)) := by
          have hb := pow_targetHits_step_le hpick smallTargetSet (c := 2) (by norm_num)
            (pick KSet.empty R₁) R₂
          rw [hhit0, pow_zero, one_mul] at hb
          intro hge
          have h4 : (2 : ℝ) ^ 2 ≤
              (2 : ℝ) ^ targetHits smallTargetSet (pick (pick KSet.empty R₁) R₂) :=
            pow_le_pow_right₀ (by norm_num) hge
          split_ifs at hb <;> linarith
        simp [Set.mem_ofPred_eq, hnot2]
  refine (Finset.sum_le_sum fun s₁ _ ↦ hstep2 s₁).trans ?_
  rw [sgOptStepPMF_eq, Cslib.Probability.PMF.sum_map_mul]
  have hpt1 : ∀ R₁ : Finset (Fin 20),
      (if 1 ≤ targetHits smallTargetSet (pick KSet.empty R₁) then (22 : ℝ) / 57 else 0) ≤
      ((22 : ℝ) / 57) * (if (R₁ ∩ smallTargetSet).Nonempty then (1 : ℝ) else 0) := by
    intro R₁
    by_cases h1r : (R₁ ∩ smallTargetSet).Nonempty
    · simp only [h1r, ↓reduceIte, mul_one]; split_ifs <;> norm_num
    · simp only [h1r, ↓reduceIte, mul_zero]
      have hnot1 : ¬ (1 ≤ targetHits smallTargetSet (pick KSet.empty R₁)) := by
        have hb := pow_targetHits_step_le hpick smallTargetSet (c := 2) (by norm_num)
          KSet.empty R₁
        simp only [h1r, ↓reduceIte, mul_zero, add_zero, mul_one, targetHits_empty, pow_zero] at hb
        intro hge
        have h2 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ targetHits smallTargetSet (pick KSet.empty R₁) :=
          pow_le_pow_right₀ (by norm_num) hge
        linarith
      simp [hnot1]
  have h2 : ∑ R₁ : Finset (Fin 20),
        ((uniformSubsetPMF (Finset.univ \ (KSet.empty : KSet (Fin 20) 2).supp) ups1) R₁).toReal *
          (if 1 ≤ targetHits smallTargetSet (pick KSet.empty R₁) then (22 : ℝ) / 57 else 0) ≤
      ((22 : ℝ) / 57) *
        ((uniformSubsetPMF (Finset.univ \ (KSet.empty : KSet (Fin 20) 2).supp) ups1).toOuterMeasure
          {R : Finset (Fin 20) | (R ∩ smallTargetSet).Nonempty}).toReal := by
    rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite, Finset.mul_sum]
    refine Finset.sum_le_sum fun R₁ _ ↦ ?_
    simp only [Set.mem_ofPred_eq]
    have hm := mul_le_mul_of_nonneg_left (hpt1 R₁)
      (ENNReal.toReal_nonneg (a :=
        (uniformSubsetPMF (Finset.univ \ (KSet.empty : KSet (Fin 20) 2).supp) ups1) R₁))
    linarith
  refine h2.trans ?_
  rw [KSet.supp_empty, Finset.sdiff_empty, hprob_inter]
  have hU1_card : (Finset.univ : Finset (Fin 20)).card = 20 := by
    rw [Finset.card_univ, Fintype.card_fin]
  have hU1S_card : ((Finset.univ : Finset (Fin 20)) \ smallTargetSet).card = 17 := by
    rw [Finset.card_sdiff, Finset.inter_univ, hU1_card, card_smallTargetSet]
  rw [hU1_card, hU1S_card]
  have hmin1 : min ups1 20 = ups1 := min_eq_left (by omega)
  rw [hmin1]
  have h5 : ups1 = 0 ∨ ups1 = 1 ∨ ups1 = 2 ∨ ups1 = 3 ∨ ups1 = 4 := by omega
  rcases h5 with h | h | h | h | h <;> rw [h] <;> norm_num [Nat.choose]

/-- **Refutation of Theorem 1's support-size claim (`main.tex:396`)**: for `v = n = |V| ≥ 1`
and any `δ ∈ (0, 1)`, `(1 + log(1/δ)) * v > n ≥ |supp(s)|`, so no $k$-set `s` can satisfy
`|supp(s)| = (1 + log(1/δ)) * v`. -/
theorem theorem1_refutation_support_size {V : Type*} [Fintype V] {k : ℕ}
    (hV : 0 < Fintype.card V) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (s : KSet V k) :
    (s.size : ℝ) ≠ (1 + Real.log (1 / δ)) * (Fintype.card V : ℝ) := by
  have hlog : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hV
  have hle : (s.size : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_le.mpr s.size_le_card
  have hlt : (Fintype.card V : ℝ) < (1 + Real.log (1 / δ)) * (Fintype.card V : ℝ) := by
    nlinarith
  linarith

/-- **Refutation of Theorem 1 proof step, compiled Equation (24) (`\label{ine-1}`,
`main.tex:421`)**: on a 2-element modular
instance (`V = Fin 2`, `k = 2`, `opt = 2`) with weights `w(0) = 1`, `w(1) = 1/4`, the sample
`R = {1}` satisfies `R ∩ X¹ ≠ ∅`, yet
`∑ e ∈ X¹, Δ_{(e, o(e))} f(0) = 5/4 > 1/2 = opt * (f(s¹) - f(0))`. -/
theorem theorem1_refutation_step_eq14 :
    ∃ (inst : KSCInstance (Fin 2) 2) (o : KSet (Fin 2) 2) (R : Finset (Fin 2))
      (e : Fin 2) (i : Fin 2),
      inst.IsOptimal o ∧
      (R ∩ remainingOpt o KSet.empty).Nonempty ∧
      IsGreedyPick inst.f KSet.empty R e i ∧
      (inst.optSize : ℝ) * (inst.f (KSet.empty.addElem e i) - inst.f KSet.empty) <
        ∑ u ∈ remainingOpt o KSet.empty, marginalGainAt inst.f KSet.empty o u := by
  let w : Fin 2 → ℝ := fun u ↦ if u = 0 then 1 else 1 / 4
  have hw : ∀ u, 0 ≤ w u := fun u ↦ by dsimp only [w]; split_ifs <;> norm_num
  let inst : KSCInstance (Fin 2) 2 := {
    hk := le_rfl
    f := modularSupportFn w
    nonneg := modularSupportFn_nonneg hw
    normalized := modularSupportFn_empty w
    ksubmodular := isKSubmodular_modularSupportFn hw
    monotone := isMonotoneK_modularSupportFn hw
    T := 5 / 4
    T_nonneg := by norm_num
    feasible := by
      let o : KSet (Fin 2) 2 := ⟨fun _ ↦ some 0⟩
      refine ⟨o, ?_⟩
      have hs : o.supp = Finset.univ := by ext u; simp [o]
      rw [modularSupportFn_eq, hs, Fin.sum_univ_two]
      norm_num [w]
  }
  let o : KSet (Fin 2) 2 := ⟨fun _ ↦ some 0⟩
  have hosupp : o.supp = Finset.univ := by ext u; simp [o]
  have hopt : inst.IsOptimal o := by
    rw [KSCInstance.isOptimal_iff]
    refine ⟨?_, ?_⟩
    · rw [KSCInstance.isFeasible_iff]
      change (5 / 4 : ℝ) ≤ modularSupportFn w o
      rw [modularSupportFn_eq, hosupp, Fin.sum_univ_two]; norm_num [w]
    · intro x hx
      rw [KSCInstance.isFeasible_iff] at hx
      change (5 / 4 : ℝ) ≤ modularSupportFn w x at hx
      rw [KSet.size_eq_card_supp, KSet.size_eq_card_supp, hosupp,
        Finset.card_univ, Fintype.card_fin]
      by_contra hlt
      have hsub : x.supp ≠ Finset.univ := fun h ↦ by
        rw [h, Finset.card_univ, Fintype.card_fin] at hlt; omega
      have hle1 : modularSupportFn w x ≤ 1 := by
        rw [modularSupportFn_eq]
        have hne : ∃ u : Fin 2, u ∉ x.supp := by
          by_contra hall
          push Not at hall
          exact hsub (Finset.eq_univ_iff_forall.mpr hall)
        rcases hne with ⟨u, hu⟩
        have hsub' : x.supp ⊆ Finset.univ.erase u :=
          Finset.subset_erase.mpr ⟨Finset.subset_univ _, hu⟩
        have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub' (fun v _ _ ↦ hw v)
        fin_cases u
        · have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
          dsimp only at hsum
          change ∑ i ∈ x.supp, w i ≤ ∑ i ∈ (Finset.univ : Finset (Fin 2)).erase 0, w i at hsum
          rw [he0, Finset.sum_singleton] at hsum; norm_num [w] at hsum; linarith
        · have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
          dsimp only at hsum
          change ∑ i ∈ x.supp, w i ≤ ∑ i ∈ (Finset.univ : Finset (Fin 2)).erase 1, w i at hsum
          rw [he1, Finset.sum_singleton] at hsum; norm_num [w] at hsum; linarith
      linarith
  refine ⟨inst, o, {1}, 1, 0, hopt, ?_, ?_, ?_⟩
  · refine ⟨1, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self 1, ?_⟩⟩
    rw [remainingOpt_eq_sdiff, hosupp, KSet.supp_empty, Finset.sdiff_empty]
    exact Finset.mem_univ 1
  · rw [isGreedyPick_iff]
    refine ⟨Finset.mem_singleton_self 1, fun e' he' i' ↦ ?_⟩
    rw [Finset.mem_singleton.mp he']
    change marginalGain (modularSupportFn w) KSet.empty 1 i' ≤
      marginalGain (modularSupportFn w) KSet.empty 1 0
    rw [marginalGain_modularSupportFn (by simp) i', marginalGain_modularSupportFn (by simp) 0]
  · have hopt_sz : inst.optSize = 2 := by
      rw [inst.optSize_eq_of_isOptimal hopt, KSet.size_eq_card_supp, hosupp,
        Finset.card_univ, Fintype.card_fin]
    rw [hopt_sz, remainingOpt_eq_sdiff, hosupp, KSet.supp_empty, Finset.sdiff_empty,
      Fin.sum_univ_two]
    change (2 : ℝ) * (modularSupportFn w (KSet.empty.addElem 1 0) - modularSupportFn w KSet.empty) <
      marginalGainAt (modularSupportFn w) KSet.empty o 0 +
      marginalGainAt (modularSupportFn w) KSet.empty o 1
    rw [modularSupportFn_empty, modularSupportFn_addElem (by simp) 0, modularSupportFn_empty,
      marginalGainAt_eq_of_pos _ _ _ (rfl : o.pos 0 = some 0),
      marginalGainAt_eq_of_pos _ _ _ (rfl : o.pos 1 = some 0),
      marginalGain_modularSupportFn (by simp) 0, marginalGain_modularSupportFn (by simp) 0]
    norm_num [w]

/-- **Breakdown of Lemma 1 / Algorithm 1 sample size for $\delta < e^{-2}$ (`main.tex:321, 349`)**:
whenever $v \ge 1$ and $0 < \delta < e^{-2}$ (in particular $\delta = 1/10$, as used in
Section 4 `main.tex:499`), the loop executes strictly more than $v$ iterations
(`v < sgOptIters v δ`), so iteration `j = v + 1` occurs within the loop while the denominator
`v - j + 1` in `sgOptRawSampleSize` vanishes. -/
theorem theorem1_refutation_sample_size_breakdown {v : ℕ} (hv : 1 ≤ v) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ < Real.exp (-2)) :
    v < sgOptIters v δ ∧ ((v : ℝ) - ((v + 1 : ℕ) : ℝ) + 1 = 0) := by
  constructor
  · rw [sgOptIters_eq]
    have hlog : (2 : ℝ) < Real.log (1 / δ) := by
      rw [Real.lt_log_iff_exp_lt (one_div_pos.mpr hδ0), one_div]
      rw [Real.exp_neg] at hδ
      have hinv := inv_strictAnti₀ hδ0 hδ
      rwa [inv_inv] at hinv
    have hv_pos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr (by omega)
    have hgt : (v : ℝ) < ((v : ℝ) / 2) * Real.log (1 / δ) := by nlinarith
    exact Nat.lt_ceil.mpr hgt
  · push_cast
    ring

/-- Concrete instantiation of `theorem1_refutation_sample_size_breakdown` at the paper's
experimental parameter $\delta = 1/10$ (`main.tex:499`). -/
theorem theorem1_sample_size_breakdown_at_tenth {v : ℕ} (hv : 1 ≤ v) :
    v < sgOptIters v (1 / 10 : ℝ) := by
  refine (theorem1_refutation_sample_size_breakdown hv (by norm_num) ?_).1
  have he : Real.exp 1 < 3 := by
    have h := Real.exp_one_lt_d9
    linarith
  have he2 : Real.exp 2 < 10 := by
    have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hsq]
    nlinarith [Real.exp_pos (1 : ℝ)]
  rw [Real.exp_neg]
  have hinv := inv_strictAnti₀ (Real.exp_pos 2) he2
  linarith

end Theorem1Refutations

/-! ## Formal Refutations of Theorem 2 (`\label{theo:fb}`, `main.tex:459–489`) -/

section Theorem2Refutations

/-- Concrete 2-element `KSCInstance (Fin 2) 2` (`w(0) = 1, w(1) = 0, T = 1, opt = 1`) for the
algorithm-independent impossibility refutation of Theorem 2 (`main.tex:459–466`). -/
def thm2Instance : KSCInstance (Fin 2) 2 where
  hk := le_rfl
  f := modularSupportFn (fun e : Fin 2 ↦ if e = 0 then (1 : ℝ) else 0)
  nonneg := modularSupportFn_nonneg fun e ↦ by split_ifs <;> norm_num
  normalized := modularSupportFn_empty _
  ksubmodular := isKSubmodular_modularSupportFn fun e ↦ by split_ifs <;> norm_num
  monotone := isMonotoneK_modularSupportFn fun e ↦ by split_ifs <;> norm_num
  T := 1
  T_nonneg := by norm_num
  feasible := by
    let o : KSet (Fin 2) 2 := (KSet.empty : KSet (Fin 2) 2).addElem 0 0
    refine ⟨o, ?_⟩
    rw [modularSupportFn_addElem (by simp) 0, modularSupportFn_empty]
    norm_num

theorem thm2Instance_optSize : thm2Instance.optSize = 1 := by
  let o : KSet (Fin 2) 2 := (KSet.empty : KSet (Fin 2) 2).addElem 0 0
  have hfeas : thm2Instance.IsFeasible o := by
    rw [KSCInstance.isFeasible_iff]
    change (1 : ℝ) ≤ modularSupportFn _ o
    rw [modularSupportFn_addElem (by simp) 0, modularSupportFn_empty]
    norm_num
  have hsz : o.size = 1 := by
    rw [KSet.size_addElem_of_notMem (by simp) 0, KSet.size_empty]
  have hle : thm2Instance.optSize ≤ 1 := hsz ▸ thm2Instance.optSize_le_of_isFeasible hfeas
  have hge : 1 ≤ thm2Instance.optSize :=
    thm2Instance.optSize_pos_of_T_pos (by norm_num [thm2Instance])
  omega

/-- **Algorithm-independent Refutation of Theorem 2 (`\label{theo:fb}`, `main.tex:459–466`)**:
For inputs `ε = 1/4 ∈ (0, 1/2)` and `δ = 1/2 ∈ (0, 1)`, on `thm2Instance` (`V = Fin 2`,
`k = 2`, `T = 1`, `opt = 1`), **no** $k$-set `s` satisfies the claimed
$((1 + \epsilon)\ln(1/\delta), (1 - \delta)/2)$-bicriteria approximation (since
$\frac{5}{4}\ln 2 < 1$). Consequently, every randomized algorithm (and in particular
Algorithm 2 `FastSG`) succeeds with probability `0 < 1 - δ = 1/2`. -/
theorem theorem2_refutation_bicriteria_impossible :
    (∀ s : KSet (Fin 2) 2,
      ¬ thm2Instance.IsBicriteriaApprox
          ((1 + (1 / 4 : ℝ)) * Real.log (1 / (1 / 2 : ℝ))) ((1 - (1 / 2 : ℝ)) / 2) s) ∧
    (∀ μ : PMF (KSet (Fin 2) 2),
      (μ.toOuterMeasure {s : KSet (Fin 2) 2 |
        thm2Instance.IsBicriteriaApprox
          ((1 + (1 / 4 : ℝ)) * Real.log (1 / (1 / 2 : ℝ))) ((1 - (1 / 2 : ℝ)) / 2) s}).toReal <
        1 - (1 / 2 : ℝ)) := by
  have hlog2 : Real.log (2 : ℝ) < 4 / 5 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hexp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Nat.factorial, Nat.cast_one, Nat.cast_mul, div_one] at hexp
    linarith
  have hnone : ∀ s : KSet (Fin 2) 2,
      ¬ thm2Instance.IsBicriteriaApprox
          ((1 + (1 / 4 : ℝ)) * Real.log (1 / (1 / 2 : ℝ))) ((1 - (1 / 2 : ℝ)) / 2) s := by
    intro s hs
    rw [KSCInstance.isBicriteriaApprox_iff, thm2Instance_optSize] at hs
    have hdiv : (1 : ℝ) / (1 / 2 : ℝ) = 2 := by norm_num
    rw [hdiv] at hs
    have hsz_lt1 : (s.size : ℝ) < 1 := by
      have h1 := hs.1
      rw [Nat.cast_one, mul_one] at h1
      linarith
    have hsz0 : s.size = 0 := by
      have : s.size < 1 := by exact_mod_cast hsz_lt1
      omega
    have hemp : s = KSet.empty := by
      apply KSet.ext
      funext e
      rw [KSet.empty_pos, ← KSet.notMem_supp_iff]
      rw [KSet.size_eq_card_supp, Finset.card_eq_zero] at hsz0
      rw [hsz0]
      exact Finset.notMem_empty e
    have hval := hs.2
    rw [hemp, thm2Instance.normalized] at hval
    change ((1 - (1 / 2 : ℝ)) / 2) * (1 : ℝ) ≤ 0 at hval
    linarith
  refine ⟨hnone, fun μ ↦ ?_⟩
  have hemp_set : {s : KSet (Fin 2) 2 |
      thm2Instance.IsBicriteriaApprox
        ((1 + (1 / 4 : ℝ)) * Real.log (1 / (1 / 2 : ℝ))) ((1 - (1 / 2 : ℝ)) / 2) s} = ∅ := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact hnone s
  rw [hemp_set, Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
  simp only [Set.mem_empty_iff_false, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  norm_num

/-- **Refutation of Algorithm 2's literal `argmax` selection rule (`main.tex:451`)**:
Even in the parameter window `ε = 1/4 ∈ (0, 1/2)`, `δ = 1/5 ∈ [e⁻², e^{-1/(1+ε)}]` where
`(1 + ε) ln(1/δ) > 1` and `sgOptIters v δ ≤ v`, on a 10-element modular instance (`k = 2`,
`w(0) = 1`, `w(e) = 1/10` for `e ≠ 0`, `T = 1`, `opt = 1`), any candidate family `cand` with
`cand 1` of size `1` (value `1`) and `cand 8` of size `7` (value `16/10`) forces every
`vStar ∈ {1, 8}` satisfying `IsFastSGArgmaxChoice f (1/4) {1, 8} cand vStar` to select
`vStar = 8`, whose solution violates **both** Theorem 2's `(1 + ε) ln(1/δ) · opt` bound and
Table 1's `(1 + ε)(1 + ln(1/δ)) · opt` bound. -/
theorem theorem2_refutation_argmax_rule :
    ∃ (inst : KSCInstance (Fin 10) 2) (cand : ℕ → KSet (Fin 10) 2),
      inst.optSize = 1 ∧
      (cand 1).size = 1 ∧ (cand 8).size = 7 ∧
      ∀ vStar : ℕ, IsFastSGArgmaxChoice inst.f (1 / 4 : ℝ) {1, 8} cand vStar →
        ¬ inst.IsBicriteriaApprox
            ((1 + (1 / 4 : ℝ)) * Real.log (1 / (1 / 5 : ℝ))) ((1 - (1 / 5 : ℝ)) / 2)
            (cand vStar) ∧
        ¬ inst.IsBicriteriaApprox
            ((1 + (1 / 4 : ℝ)) * (1 + Real.log (1 / (1 / 5 : ℝ)))) ((1 - (1 / 5 : ℝ)) / 2)
            (cand vStar) := by
  let w : Fin 10 → ℝ := fun e ↦ if e = 0 then 1 else 1 / 10
  have hw : ∀ e, 0 ≤ w e := fun e ↦ by dsimp only [w]; split_ifs <;> norm_num
  let s1 : KSet (Fin 10) 2 := ⟨fun e ↦ if e.val < 1 then some 0 else none⟩
  let s8 : KSet (Fin 10) 2 := ⟨fun e ↦ if e.val < 7 then some 0 else none⟩
  let inst : KSCInstance (Fin 10) 2 := {
    hk := le_rfl
    f := modularSupportFn w
    nonneg := modularSupportFn_nonneg hw
    normalized := modularSupportFn_empty w
    ksubmodular := isKSubmodular_modularSupportFn hw
    monotone := isMonotoneK_modularSupportFn hw
    T := 1
    T_nonneg := by norm_num
    feasible := by
      refine ⟨s1, ?_⟩
      have hs1 : s1.supp = {0} := by
        ext e; simp only [KSet.mem_supp, Finset.mem_singleton, s1]; fin_cases e <;> simp
      rw [modularSupportFn_eq, hs1, Finset.sum_singleton]
      norm_num [w]
  }
  have hs1_supp : s1.supp = {0} := by
    ext e; simp only [KSet.mem_supp, Finset.mem_singleton, s1]; fin_cases e <;> simp
  have hs1_sz : s1.size = 1 := by rw [KSet.size_eq_card_supp, hs1_supp]; decide
  have hs8_supp : s8.supp = Finset.univ.filter (fun e : Fin 10 ↦ e.val < 7) := by
    ext e; simp [s8]
  have hs8_sz : s8.size = 7 := by rw [KSet.size_eq_card_supp, hs8_supp]; decide
  have hopt1 : inst.optSize = 1 := by
    have hfeas : inst.IsFeasible s1 := by
      rw [KSCInstance.isFeasible_iff]
      change (1 : ℝ) ≤ modularSupportFn w s1
      rw [modularSupportFn_eq, hs1_supp, Finset.sum_singleton]; norm_num [w]
    have hle := hs1_sz ▸ inst.optSize_le_of_isFeasible hfeas
    have hge := inst.optSize_pos_of_T_pos (by norm_num [inst])
    omega
  let cand : ℕ → KSet (Fin 10) 2 := fun v ↦ if v = 8 then s8 else s1
  refine ⟨inst, cand, hopt1, by simp [cand, hs1_sz], by simp [cand, hs8_sz], fun vStar hv ↦ ?_⟩
  rw [isFastSGArgmaxChoice_iff] at hv
  have hlog4 : (1 : ℝ) < Real.log (4 : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have he := Real.exp_one_lt_d9
    linarith
  have hfeas8 : ((cand 8).size : ℝ) ≤ (8 : ℝ) * Real.log (1 / (1 / 4 : ℝ)) := by
    simp only [cand, ↓reduceIte, hs8_sz]
    have h4 : (1 : ℝ) / (1 / 4 : ℝ) = 4 := by norm_num
    rw [h4]
    norm_num
    linarith
  have hval1 : inst.f s1 = 1 := by
    change modularSupportFn w s1 = 1
    rw [modularSupportFn_eq, hs1_supp, Finset.sum_singleton]; norm_num [w]
  have hval8 : inst.f s8 = 16 / 10 := by
    change modularSupportFn w s8 = 16 / 10
    rw [modularSupportFn_eq, hs8_supp]
    have hset : Finset.univ.filter (fun e : Fin 10 ↦ e.val < 7) = {0, 1, 2, 3, 4, 5, 6} := by
      decide
    rw [hset]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true]
    norm_num [w]
  have hv8 : vStar = 8 := by
    rcases Finset.mem_insert.mp hv.1 with h1 | h8
    · exfalso
      have hle := hv.2.2 8 (by decide) hfeas8
      simp only [cand, h1, ↓reduceIte, OfNat.one_ne_ofNat] at hle
      rw [hval1, hval8] at hle
      linarith
    · exact Finset.mem_singleton.mp h8
  have hlog5 : Real.log (5 : ℝ) < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he : (2.7 : ℝ) < Real.exp 1 := by
      have h := Real.exp_one_gt_d9
      linarith
    have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hsq]
    nlinarith [Real.exp_pos (1 : ℝ)]
  have h5 : (1 : ℝ) / (1 / 5 : ℝ) = 5 := by norm_num
  subst hv8
  constructor
  · intro hbi
    rw [KSCInstance.isBicriteriaApprox_iff, hopt1, h5] at hbi
    have hsz : ((cand 8).size : ℝ) = 7 := by simp [cand, hs8_sz]
    rw [hsz, Nat.cast_one, mul_one] at hbi
    linarith [hbi.1]
  · intro hbi
    rw [KSCInstance.isBicriteriaApprox_iff, hopt1, h5] at hbi
    have hsz : ((cand 8).size : ℝ) = 7 := by simp [cand, hs8_sz]
    rw [hsz, Nat.cast_one, mul_one] at hbi
    linarith [hbi.1]

end Theorem2Refutations

end Papers.arxiv_2511_00869
