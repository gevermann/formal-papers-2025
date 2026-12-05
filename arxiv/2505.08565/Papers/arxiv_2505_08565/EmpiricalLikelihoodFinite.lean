module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganesh Vishnu Avhad, Ananya Lahiri,
   Sudheesh K. Kattumannil, "On testing the class of symmetry using entropy characterization and
   empirical likelihood approach", arXiv:2505.08565, https://arxiv.org/abs/2505.08565. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2505.08565/README.md.
-/

public import Papers.arxiv_2505_08565.Defs
public import Papers.arxiv_2505_08565.UStatAndOrderStat
public import PaperLib.Statistics.Asymptotic.JackknifeUStatistic

/-!
# Finite-Sample JEL Duality, Lagrange Multiplier Criterion, and AJEL Feasibility

Finite-sample convex duality for jackknife empirical likelihood (`JEL`), sharp convex-hull
interior and empty-set conditions with a counterexample to the printed Lagrange multiplier
criterion, and unconditional feasibility of adjusted jackknife empirical likelihood (`AJEL`) for
Avhad, Lahiri, and Kattumannil (`arXiv:2505.08565`), proved under standard Lean axioms.

## Main declarations

- `jelRatio_le_one_of_jelFeasible`, `jelFeasible_uniform_of_empLikMean_eq_zero`,
  `jelFeasible_empLikWeight`, `jelRatio_eq_prod_empLikWeight`: finite-sample upper bound at
  uniform weights, vanishing-mean uniform feasibility, positivity and feasibility of dual weights,
  and global Gibbs duality for the jackknife empirical likelihood ratio.
- `exists_isEmpLikMultiplier_of_min_lt_zero_lt_max`,
  `exists_jelFeasible_pos_of_min_lt_zero_lt_max`: sharp sufficient condition
  $\min_i \widehat{\mathcal{V}}_i < 0 < \max_i \widehat{\mathcal{V}}_i$ guaranteeing a unique
  Lagrange multiplier and strictly positive feasible weights.
- `eq_zero_of_jelFeasible_of_nonneg`, `eq_zero_of_jelFeasible_of_nonpos`,
  `not_exists_jelFeasible_of_pos`, `not_exists_jelFeasible_of_neg`: boundary zero-weight
  degeneracy for sign-definite pseudo-values and the JEL empty-set phenomenon when all
  pseudo-values are strictly positive or strictly negative.
- `counterexample_jel_LM_paper_condition`: explicit $4$-point sample $(0, 0, 0, 4)$ demonstrating
  that $\min_k \widehat{\mathcal{V}}_k < \widehat{\Delta}_{\mathrm{jack}} <
  \max_k \widehat{\mathcal{V}}_k$ holds while no Lagrange multiplier and no strictly positive
  feasible weights exist.
- `ajelWeightFactor_ge_one`, `ajelPseudoValue_last_eq_neg_mul_empLikMean`,
  `exists_isEmpLikMultiplier_ajelPseudoValue`, `exists_jelFeasible_pos_ajelPseudoValue`,
  `ajelRatio_duality`: AJEL adjustment scale bound, jackknife-mean identity
  $\widehat{\mathcal{W}}_{n+1} = -k_{n+1} \widehat{\Delta}_{\mathrm{jack}}$, unconditional
  convex-hull feasibility, Lagrange multiplier existence, and finite-sample duality for every
  sample of size $n + 1 \ge 4$.

## Source correspondence

- `jelRatio_le_one_of_jelFeasible`, `jelFeasible_uniform_of_empLikMean_eq_zero`,
  `jelFeasible_empLikWeight`, `jelRatio_eq_prod_empLikWeight`: Section 3.1 (`\label{eq.13}`,
  `\label{R}`, lines 458–477).
- `exists_isEmpLikMultiplier_of_min_lt_zero_lt_max`,
  `exists_jelFeasible_pos_of_min_lt_zero_lt_max`: convex-hull interior Lagrange multiplier
  criterion corresponding to Section 3.1 (`\label{LM}`, lines 468–472).
- `eq_zero_of_jelFeasible_of_nonneg`, `eq_zero_of_jelFeasible_of_nonpos`,
  `not_exists_jelFeasible_of_pos`, `not_exists_jelFeasible_of_neg`: Section 1 (line 63) and
  Section 3.2 (line 515) on the JEL empty-set problem and convex-hull restrictions.
- `ajelWeightFactor_ge_one`, `ajelPseudoValue_last_eq_neg_mul_empLikMean`,
  `exists_isEmpLikMultiplier_ajelPseudoValue`, `exists_jelFeasible_pos_ajelPseudoValue`,
  `ajelRatio_duality`: Section 3.2 (`\label{wi}`, lines 515–544; lines 517 and 526 for
  $-k_n \widehat{\Delta}_{\mathrm{jack}}$).

## Formalization notes

- In Section 3.1 (`\label{LM}`, line 470), the paper writes
  $\min_{1 \le k \le n} \widehat{\mathcal{V}}_k < \widehat{\Delta}_{\mathrm{jack}} <
  \max_{1 \le k \le n} \widehat{\mathcal{V}}_k$ in place of the convex-hull interior condition
  $\min_{1 \le k \le n} \widehat{\mathcal{V}}_k < 0 <
  \max_{1 \le k \le n} \widehat{\mathcal{V}}_k$. On the sample $(0, 0, 0, 4)$, the pseudo-values
  are $(0, 0, 0, 2)$ with mean $1 / 2 \in (0, 2)$, yet no Lagrange multiplier exists and every
  feasible weight vector satisfies $p_3 = 0$. The formalization establishes the sharp condition
  $\min_i \widehat{\mathcal{V}}_i < 0 < \max_i \widehat{\mathcal{V}}_i$ alongside the explicit
  witness `counterexample_jel_LM_paper_condition`; see `Papers/arxiv-2505.08565/README.md`
  (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2505_08565

open MeasureTheory ProbabilityTheory

/-! ### 1. Finite-Sample JEL Convex Duality -/

/-- Any feasible probability vector for the empirical likelihood problem satisfies the uniform
scaled product upper bound $\prod_{i=1}^m m p_i \le 1$. -/
theorem jelRatio_le_one_of_jelFeasible {m : ℕ} {v p : Fin m → ℝ}
    (hp : jelFeasible v p) : ∏ i : Fin m, (m : ℝ) * p i ≤ 1 := by
  rw [jelFeasible_iff] at hp
  simpa only [Fintype.card_fin] using prod_card_mul_le_one_of_sum_eq_one hp.1 hp.2.1

/-- When the empirical mean of the pseudo-values vanishes, uniform weights are feasible and both
the JEL ratio and the Wilks statistic attain their null values $1$ and $0$. -/
theorem jelFeasible_uniform_of_empLikMean_eq_zero {m : ℕ} [NeZero m] {v : Fin m → ℝ}
    (h : empLikMean v = 0) :
    jelFeasible v (fun _ ↦ (m : ℝ)⁻¹) ∧ jelRatio v = 1 ∧ jelWilksStat v = 0 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  refine ⟨jelFeasible_iff.mpr ⟨fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg m), ?_, ?_⟩, ?_, ?_⟩
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hm_ne]
  · rw [← Finset.mul_sum]
    simpa only [empLikMean_def, Fintype.card_fin] using h
  · rw [jelRatio_def, empLikRatio_def, empLikLogRatio_def,
      empLikLambda_of_empLikMean_eq_zero h]
    simp
  · rw [jelWilksStat_def, empLikWilksStat_def, empLikLogRatio_def,
      empLikLambda_of_empLikMean_eq_zero h]
    simp

/-- Dual weights associated with any empirical likelihood Lagrange multiplier are strictly
positive and feasible for the empirical likelihood moment constraint. -/
theorem jelFeasible_empLikWeight {m : ℕ} [NeZero m] {v : Fin m → ℝ} {t : ℝ}
    (ht : IsEmpLikMultiplier v t) :
    jelFeasible v (empLikWeight v t) ∧ ∀ i : Fin m, 0 < empLikWeight v t i :=
  ⟨jelFeasible_iff.mpr ⟨fun i ↦ (ht.empLikWeight_pos i).le, ht.sum_empLikWeight_eq_one,
    ht.sum_empLikWeight_mul_eq_zero⟩, ht.empLikWeight_pos⟩

private lemma jelRatio_duality_of_empLikLambda {m : ℕ} [NeZero m] {v : Fin m → ℝ}
    (hmult : IsEmpLikMultiplier v (empLikLambda v)) :
    jelRatio v = ∏ i : Fin m, (m : ℝ) * empLikWeight v (empLikLambda v) i ∧
      0 < jelRatio v ∧
      jelRatio v ≤ 1 ∧
      0 ≤ jelWilksStat v ∧
      ∀ p : Fin m → ℝ, jelFeasible v p → ∏ i : Fin m, (m : ℝ) * p i ≤ jelRatio v := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hmult_iff := (isEmpLikMultiplier_iff v (empLikLambda v)).mp hmult
  have hlog :
      Real.exp (-∑ i : Fin m, Real.log (1 + empLikLambda v * v i)) =
        (∏ i : Fin m, (1 + empLikLambda v * v i))⁻¹ := by
    rw [Real.exp_neg, Real.exp_sum]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact Real.exp_log (hmult_iff.1 i)
  have hratio : jelRatio v = ∏ i : Fin m, (m : ℝ) * empLikWeight v (empLikLambda v) i := by
    rw [jelRatio_def, empLikRatio_def, empLikLogRatio_def, hlog, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [empLikWeight_apply, Fintype.card_fin, mul_inv, ← mul_assoc, mul_inv_cancel₀ hm_ne,
      one_mul]
  have hpos : 0 < jelRatio v := by
    rw [jelRatio_def, empLikRatio_def]
    exact Real.exp_pos _
  have hfeas : jelFeasible v (empLikWeight v (empLikLambda v)) :=
    (jelFeasible_empLikWeight hmult).1
  have hle_one : jelRatio v ≤ 1 := by
    rw [hratio]
    exact jelRatio_le_one_of_jelFeasible hfeas
  have hwilks : 0 ≤ jelWilksStat v := by
    have hexp_le : Real.exp (empLikLogRatio v) ≤ 1 := by
      simpa only [jelRatio_def, empLikRatio_def] using hle_one
    have hlog_le : empLikLogRatio v ≤ 0 := Real.exp_le_one_iff.mp hexp_le
    rw [jelWilksStat_def, empLikWilksStat_def]
    linarith
  have hmax :
      ∀ p : Fin m → ℝ, jelFeasible v p → ∏ i : Fin m, (m : ℝ) * p i ≤ jelRatio v := by
    intro p hp
    rw [jelFeasible_iff] at hp
    have hle := hmult.prod_card_mul_le hp.1 hp.2.1 hp.2.2
    simpa only [Fintype.card_fin, ← hratio] using hle
  exact ⟨hratio, hpos, hle_one, hwilks, hmax⟩

/-- Global Gibbs duality for the jackknife empirical likelihood ratio: whenever a Lagrange
multiplier exists and the empirical second moment is strictly positive, the dual weights at
`empLikLambda v` attain `jelRatio v`, satisfy `0 < jelRatio v ≤ 1` and `0 ≤ jelWilksStat v`, and
globally maximize $\prod_{i=1}^m m p_i$ over all feasible weights. -/
theorem jelRatio_eq_prod_empLikWeight {m : ℕ} [NeZero m] {v : Fin m → ℝ} {t : ℝ}
    (ht : IsEmpLikMultiplier v t) (hS : 0 < empLikSecondMoment v) :
    jelRatio v = ∏ i : Fin m, (m : ℝ) * empLikWeight v (empLikLambda v) i ∧
      0 < jelRatio v ∧
      jelRatio v ≤ 1 ∧
      0 ≤ jelWilksStat v ∧
      ∀ p : Fin m → ℝ, jelFeasible v p → ∏ i : Fin m, (m : ℝ) * p i ≤ jelRatio v :=
  jelRatio_duality_of_empLikLambda ((ht.empLikLambda_eq hS) ▸ ht)

/-! ### 2. Repaired Lagrange Multiplier Criterion and Counterexample -/

/-- **Repaired finite-sample Lagrange multiplier existence**: if `v` takes both a strictly
negative and a strictly positive value, then its empirical second moment is strictly positive and
there exists a unique empirical likelihood Lagrange multiplier `t` for `v`. -/
theorem exists_isEmpLikMultiplier_of_min_lt_zero_lt_max {m : ℕ} [NeZero m] {v : Fin m → ℝ}
    (hneg : ∃ i₀ : Fin m, v i₀ < 0) (hpos : ∃ i₁ : Fin m, 0 < v i₁) :
    0 < empLikSecondMoment v ∧ ∃! t : ℝ, IsEmpLikMultiplier v t := by
  rcases hneg with ⟨i₀, hi₀⟩
  rcases hpos with ⟨i₁, hi₁⟩
  have hm_pos : (0 : ℝ) < (m : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos m))
  have hsum_pos : 0 < ∑ i : Fin m, (v i) ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ sq_nonneg (v i)) ⟨i₁, Finset.mem_univ i₁, sq_pos_of_pos hi₁⟩
  have hS_pos : 0 < empLikSecondMoment v := by
    rw [empLikSecondMoment_def, Fintype.card_fin]
    exact mul_pos hm_pos hsum_pos
  let vmin : ℝ := Finset.univ.inf' Finset.univ_nonempty v
  let vmax : ℝ := Finset.univ.sup' Finset.univ_nonempty v
  obtain ⟨i_min, -, himin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty v
  obtain ⟨i_max, -, himax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty v
  have hv_ge : ∀ i : Fin m, vmin ≤ v i := fun i ↦ Finset.inf'_le v (Finset.mem_univ i)
  have hv_le : ∀ i : Fin m, v i ≤ vmax := fun i ↦ Finset.le_sup' v (Finset.mem_univ i)
  have hvmin_neg : vmin < 0 := (hv_ge i₀).trans_lt hi₀
  have hvmax_pos : 0 < vmax := hi₁.trans_le (hv_le i₁)
  let B : ℝ := ∑ i : Fin m, |v i|
  let B₁ : ℝ := B + 1
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ abs_nonneg (v i)
  have hB₁_pos : 0 < B₁ := by dsimp [B₁]; linarith
  let a : ℝ := -vmin
  have ha_pos : 0 < a := neg_pos.mpr hvmin_neg
  let ε_hi : ℝ := min (1 / 2) (a / B₁)
  have hε_hi_pos : 0 < ε_hi := lt_min (by norm_num) (div_pos ha_pos hB₁_pos)
  have hε_hi_half : ε_hi ≤ 1 / 2 := min_le_left _ _
  have hε_hi_div : ε_hi ≤ a / B₁ := min_le_right _ _
  let t_hi : ℝ := (1 - ε_hi) / a
  have ht_hi_pos : 0 < t_hi := div_pos (by linarith) ha_pos
  have ht_hi_denom_min : 1 + t_hi * vmin = ε_hi := by
    dsimp [t_hi]
    rw [show vmin = -a by dsimp [a]; ring]
    field_simp [ha_pos.ne']
    ring
  have ht_hi_lt : t_hi < a⁻¹ := by
    dsimp [t_hi]
    rw [inv_eq_one_div, div_lt_div_iff_of_pos_right ha_pos]
    linarith
  let ε_lo : ℝ := min (1 / 2) (vmax / B₁)
  have hε_lo_pos : 0 < ε_lo := lt_min (by norm_num) (div_pos hvmax_pos hB₁_pos)
  have hε_lo_half : ε_lo ≤ 1 / 2 := min_le_left _ _
  have hε_lo_div : ε_lo ≤ vmax / B₁ := min_le_right _ _
  let t_lo : ℝ := -(1 - ε_lo) / vmax
  have ht_lo_neg : t_lo < 0 := div_neg_of_neg_of_pos (by linarith) hvmax_pos
  have ht_lo_denom_max : 1 + t_lo * vmax = ε_lo := by
    dsimp [t_lo]
    field_simp [hvmax_pos.ne']
    ring
  have ht_lo_gt : -vmax⁻¹ < t_lo := by
    dsimp [t_lo]
    rw [neg_div, neg_lt_neg_iff, inv_eq_one_div, div_lt_div_iff_of_pos_right hvmax_pos]
    linarith
  have hden_pos : ∀ t ∈ Set.Icc t_lo t_hi, ∀ i : Fin m, 0 < 1 + t * v i := by
    intro t ht i
    rcases le_total 0 t with ht0 | ht0
    · have h1 : 1 + t * vmin ≤ 1 + t * v i := by
        linarith [mul_le_mul_of_nonneg_left (hv_ge i) ht0]
      have hta : t * a < 1 := by
        have hlt : t < 1 / a := by simpa only [one_div] using ht.2.trans_lt ht_hi_lt
        exact (lt_div_iff₀ ha_pos).mp hlt
      have hmin_pos : 0 < 1 + t * vmin := by
        have : -(t * vmin) < 1 := by simpa only [a, mul_neg] using hta
        linarith
      exact hmin_pos.trans_le h1
    · have h1 : 1 + t * vmax ≤ 1 + t * v i := by
        linarith [mul_le_mul_of_nonpos_left (hv_le i) ht0]
      have htb : (-t) * vmax < 1 := by
        have hlt : -t < 1 / vmax := by
          have hgt : -vmax⁻¹ < t := ht_lo_gt.trans_le ht.1
          rw [← one_div] at hgt
          linarith
        exact (lt_div_iff₀ hvmax_pos).mp hlt
      have hmax_pos : 0 < 1 + t * vmax := by linarith
      exact hmax_pos.trans_le h1
  have ht_hi_mem : t_hi ∈ Set.Icc t_lo t_hi := ⟨ht_lo_neg.le.trans ht_hi_pos.le, le_rfl⟩
  have ht_lo_mem : t_lo ∈ Set.Icc t_lo t_hi := ⟨le_rfl, ht_lo_neg.le.trans ht_hi_pos.le⟩
  have hterm_hi : ∀ j : Fin m, v j / (1 + t_hi * v j) ≤ |v j| := fun j ↦ by
    rcases le_or_gt 0 (v j) with hvj | hvj
    · have hge1 : 1 ≤ 1 + t_hi * v j := by linarith [mul_nonneg ht_hi_pos.le hvj]
      exact (div_le_self hvj hge1).trans (le_abs_self (v j))
    · exact (div_nonpos_of_nonpos_of_nonneg hvj.le (hden_pos t_hi ht_hi_mem j).le).trans
        (abs_nonneg (v j))
  have himin_term : v i_min / (1 + t_hi * v i_min) ≤ -B₁ := by
    have hvi : v i_min = vmin := himin.symm
    have hBε : B₁ ≤ a / ε_hi := (le_div_iff₀ hε_hi_pos).mpr <|
      (mul_le_mul_of_nonneg_left hε_hi_div hB₁_pos.le).trans_eq (mul_div_cancel₀ a hB₁_pos.ne')
    rw [hvi, ht_hi_denom_min, show vmin = -a by dsimp [a]; ring, neg_div]
    linarith
  have hscore_hi : empLikScore v t_hi < 0 := by
    have hsum_hi : ∑ j : Fin m, v j / (1 + t_hi * v j) ≤ -1 := by
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ v j / (1 + t_hi * v j))
        (Finset.mem_univ i_min)]
      have hrest : ∑ j ∈ Finset.univ.erase i_min, v j / (1 + t_hi * v j) ≤ B :=
        (Finset.sum_le_sum fun j _ ↦ hterm_hi j).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            fun j _ _ ↦ abs_nonneg (v j))
      linarith
    rw [empLikScore_def, Fintype.card_fin]
    exact mul_neg_of_pos_of_neg hm_pos (by linarith)
  have hterm_lo : ∀ j : Fin m, -|v j| ≤ v j / (1 + t_lo * v j) := fun j ↦ by
    rcases le_or_gt (v j) 0 with hvj | hvj
    · have hge1 : 1 ≤ 1 + t_lo * v j := by
        linarith [mul_nonneg_of_nonpos_of_nonpos ht_lo_neg.le hvj]
      have hdiv : |v j| / (1 + t_lo * v j) ≤ |v j| := div_le_self (abs_nonneg (v j)) hge1
      have habs : -|v j| = v j := by rw [abs_of_nonpos hvj, neg_neg]
      calc
        -|v j| ≤ -(|v j| / (1 + t_lo * v j)) := neg_le_neg hdiv
        _ = (-|v j|) / (1 + t_lo * v j) := (neg_div (1 + t_lo * v j) |v j|).symm
        _ = v j / (1 + t_lo * v j) := by rw [habs]
    · exact (neg_nonpos.mpr (abs_nonneg (v j))).trans
        (div_nonneg hvj.le (hden_pos t_lo ht_lo_mem j).le)
  have himax_term : B₁ ≤ v i_max / (1 + t_lo * v i_max) := by
    have hBε : B₁ ≤ vmax / ε_lo := (le_div_iff₀ hε_lo_pos).mpr <|
      (mul_le_mul_of_nonneg_left hε_lo_div hB₁_pos.le).trans_eq
        (mul_div_cancel₀ vmax hB₁_pos.ne')
    rwa [himax.symm, ht_lo_denom_max]
  have hscore_lo : 0 < empLikScore v t_lo := by
    have hsum_lo : 1 ≤ ∑ j : Fin m, v j / (1 + t_lo * v j) := by
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ v j / (1 + t_lo * v j))
        (Finset.mem_univ i_max)]
      have hsub : ∑ j ∈ Finset.univ.erase i_max, |v j| ≤ B :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          fun j _ _ ↦ abs_nonneg (v j)
      have hle : ∑ j ∈ Finset.univ.erase i_max, -|v j| ≤
          ∑ j ∈ Finset.univ.erase i_max, v j / (1 + t_lo * v j) :=
        Finset.sum_le_sum fun j _ ↦ hterm_lo j
      rw [Finset.sum_neg_distrib] at hle
      linarith
    rw [empLikScore_def, Fintype.card_fin]
    exact mul_pos hm_pos (by linarith)
  have hcont : ContinuousOn (empLikScore v) (Set.Icc t_lo t_hi) := by
    have hfun : empLikScore v =
        fun t ↦ ((m : ℝ)⁻¹) * ∑ i : Fin m, v i / (1 + t * v i) := by
      ext t
      rw [empLikScore_def, Fintype.card_fin]
    rw [hfun]
    refine continuousOn_const.mul ?_
    classical
    refine Finset.induction_on Finset.univ (by simp [continuousOn_const]) fun i s hi hs ↦ ?_
    simp_rw [Finset.sum_insert hi]
    exact (continuousOn_const.div
      (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
      fun t ht ↦ (hden_pos t ht i).ne').add hs
  obtain ⟨t, ht_mem, ht_score⟩ :=
    intermediate_value_Icc' (ht_lo_neg.le.trans ht_hi_pos.le) hcont
      ⟨hscore_hi.le, hscore_lo.le⟩
  have ht_mult : IsEmpLikMultiplier v t :=
    (isEmpLikMultiplier_iff v t).mpr ⟨hden_pos t ht_mem, ht_score⟩
  exact ⟨hS_pos, t, ht_mult, fun t' ht' ↦ ht'.eq_of_empLikSecondMoment_pos ht_mult hS_pos⟩

/-- Whenever `v` takes both a strictly negative and a strictly positive value, there exists a
strictly positive feasible empirical likelihood weight vector for `v`. -/
theorem exists_jelFeasible_pos_of_min_lt_zero_lt_max {m : ℕ} [NeZero m] {v : Fin m → ℝ}
    (hneg : ∃ i₀ : Fin m, v i₀ < 0) (hpos : ∃ i₁ : Fin m, 0 < v i₁) :
    ∃ p : Fin m → ℝ, jelFeasible v p ∧ ∀ i : Fin m, 0 < p i := by
  obtain ⟨_, t, ht, _⟩ := exists_isEmpLikMultiplier_of_min_lt_zero_lt_max hneg hpos
  exact ⟨empLikWeight v t, jelFeasible_empLikWeight ht⟩

/-- If every pseudo-value is nonnegative and `p` is JEL-feasible, then every coordinate with
strictly positive pseudo-value receives zero probability weight. -/
theorem eq_zero_of_jelFeasible_of_nonneg {m : ℕ} {v p : Fin m → ℝ}
    (hv : ∀ j : Fin m, 0 ≤ v j) (hp : jelFeasible v p) {i : Fin m} (hi : 0 < v i) :
    p i = 0 := by
  rw [jelFeasible_iff] at hp
  have hprod : p i * v i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (hp.1 j) (hv j)).mp
      hp.2.2 i (Finset.mem_univ i)
  exact (mul_eq_zero.mp hprod).resolve_right hi.ne'

/-- If every pseudo-value is nonpositive and `p` is JEL-feasible, then every coordinate with
strictly negative pseudo-value receives zero probability weight. -/
theorem eq_zero_of_jelFeasible_of_nonpos {m : ℕ} {v p : Fin m → ℝ}
    (hv : ∀ j : Fin m, v j ≤ 0) (hp : jelFeasible v p) {i : Fin m} (hi : v i < 0) :
    p i = 0 := by
  rw [jelFeasible_iff] at hp
  have hneg_sum : ∑ j : Fin m, p j * (-v j) = 0 := by
    simp only [mul_neg, Finset.sum_neg_distrib, hp.2.2, neg_zero]
  have hprod : p i * (-v i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (hp.1 j) (neg_nonneg.mpr (hv j))).mp hneg_sum i (Finset.mem_univ i)
  exact (mul_eq_zero.mp hprod).resolve_right (neg_pos.mpr hi).ne'

/-- **JEL empty-set phenomenon (positive case)**: if every pseudo-value is strictly positive,
then no feasible empirical likelihood probability vector exists. -/
theorem not_exists_jelFeasible_of_pos {m : ℕ} {v : Fin m → ℝ} (hv : ∀ i : Fin m, 0 < v i) :
    ¬ ∃ p : Fin m → ℝ, jelFeasible v p := by
  rintro ⟨p, hp⟩
  have hp0 : ∀ i : Fin m, p i = 0 := fun i ↦
    eq_zero_of_jelFeasible_of_nonneg (fun j ↦ (hv j).le) hp (hv i)
  have hsum := (jelFeasible_iff.mp hp).2.1
  simp [hp0] at hsum

/-- **JEL empty-set phenomenon (negative case)**: if every pseudo-value is strictly negative,
then no feasible empirical likelihood probability vector exists. -/
theorem not_exists_jelFeasible_of_neg {m : ℕ} {v : Fin m → ℝ} (hv : ∀ i : Fin m, v i < 0) :
    ¬ ∃ p : Fin m → ℝ, jelFeasible v p := by
  rintro ⟨p, hp⟩
  have hp0 : ∀ i : Fin m, p i = 0 := fun i ↦
    eq_zero_of_jelFeasible_of_nonpos (fun j ↦ (hv j).le) hp (hv i)
  have hsum := (jelFeasible_iff.mp hp).2.1
  simp [hp0] at hsum

private lemma monotone_removeNth {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : Monotone x)
    (i : Fin (n + 1)) : Monotone (i.removeNth x) :=
  fun _ _ hab ↦ hx ((Fin.strictMono_succAbove i).monotone hab)

private lemma monotone_skewed4 : Monotone (![0, 0, 0, 4] : Fin 4 → ℝ) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all

private lemma symmetryUStat_fin4_skewed :
    symmetryUStat (![0, 0, 0, 4] : Fin 4 → ℝ) = 1 / 2 := by
  rw [symmetryUStat_eq_orderStatFormula (by decide : 3 ≤ 4), symmetryOrderStatFormula_def]
  simp_rw [orderStatistic_eq_of_monotone monotone_skewed4]
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one]
  norm_num

/-- Counterexample refuting the paper's Lagrange multiplier condition: on the $4$-point sample
$(0, 0, 0, 4)$, the jackknife pseudo-values are $(0, 0, 0, 2)$ with empirical mean $1 / 2$
strictly between $\min_k v_k = 0$ and $\max_k v_k = 2$, yet no Lagrange multiplier exists and
every feasible probability vector assigns weight $0$ to the last coordinate. -/
theorem counterexample_jel_LM_paper_condition :
    symmetryJackknifePseudoValue (![0, 0, 0, 4] : Fin 4 → ℝ) = ![0, 0, 0, 2] ∧
      empLikMean (symmetryJackknifePseudoValue (![0, 0, 0, 4] : Fin 4 → ℝ)) = 1 / 2 ∧
      (Finset.univ.inf' Finset.univ_nonempty
          (symmetryJackknifePseudoValue (![0, 0, 0, 4] : Fin 4 → ℝ)) <
        empLikMean (symmetryJackknifePseudoValue (![0, 0, 0, 4] : Fin 4 → ℝ)) ∧
      empLikMean (symmetryJackknifePseudoValue (![0, 0, 0, 4] : Fin 4 → ℝ)) <
        Finset.univ.sup' Finset.univ_nonempty
          (symmetryJackknifePseudoValue (![0, 0, 0, 4] : Fin 4 → ℝ))) ∧
      (¬ ∃ t : ℝ, IsEmpLikMultiplier
        (symmetryJackknifePseudoValue (![0, 0, 0, 4] : Fin 4 → ℝ)) t) ∧
      ∀ p : Fin 4 → ℝ,
        jelFeasible (symmetryJackknifePseudoValue (![0, 0, 0, 4] : Fin 4 → ℝ)) p → p 3 = 0 := by
  let x : Fin 4 → ℝ := ![0, 0, 0, 4]
  let v : Fin 4 → ℝ := symmetryJackknifePseudoValue x
  have hrep : ∀ i : Fin 4, symmetryUStat (i.removeNth x) = if i = 3 then 0 else 2 / 3 := by
    intro i
    have hmi : Monotone (i.removeNth x) := monotone_removeNth monotone_skewed4 i
    rw [symmetryUStat_eq_orderStatFormula (by decide : 3 ≤ 3), symmetryOrderStatFormula_def]
    simp_rw [orderStatistic_eq_of_monotone hmi, Fin.sum_univ_three]
    fin_cases i <;>
      simp only [Fin.removeNth, Fin.succAbove, Fin.val_zero, Fin.val_one, Fin.val_two,
        Fin.castSucc_zero, Fin.castSucc_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, x] <;>
      norm_num
  have hv_eq : v = ![0, 0, 0, 2] := by
    ext i
    rw [show v i = jackknifePseudoValue symmetryUStat symmetryUStat x i from
        symmetryJackknifePseudoValue_apply x i,
      jackknifePseudoValue_def, jackknifeReplicate_apply, smul_eq_mul, smul_eq_mul,
      symmetryUStat_fin4_skewed, hrep i]
    fin_cases i <;> norm_num
  have hmean : empLikMean v = 1 / 2 := by
    rw [hv_eq, empLikMean_def, Fintype.card_fin, Fin.sum_univ_four]
    norm_num
  have hinf : Finset.univ.inf' Finset.univ_nonempty v = 0 := by
    rw [hv_eq]
    refine le_antisymm ((Finset.inf'_le (![0, 0, 0, 2] : Fin 4 → ℝ)
        (Finset.mem_univ (0 : Fin 4))).trans_eq (by norm_num)) ?_
    refine Finset.le_inf' _ _ fun i _ ↦ ?_
    fin_cases i <;> norm_num
  have hsup : Finset.univ.sup' Finset.univ_nonempty v = 2 := by
    rw [hv_eq]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      fin_cases i <;> norm_num
    · calc
        (2 : ℝ) = (![0, 0, 0, 2] : Fin 4 → ℝ) 3 := by norm_num
        _ ≤ Finset.univ.sup' Finset.univ_nonempty (![0, 0, 0, 2] : Fin 4 → ℝ) :=
          Finset.le_sup' _ (Finset.mem_univ (3 : Fin 4))
  have hbounds : Finset.univ.inf' Finset.univ_nonempty v < empLikMean v ∧
      empLikMean v < Finset.univ.sup' Finset.univ_nonempty v := by
    rw [hinf, hsup, hmean]
    norm_num
  have hno_mult : ¬ ∃ t : ℝ, IsEmpLikMultiplier v t := by
    rintro ⟨t, ht⟩
    have ht_iff := (isEmpLikMultiplier_iff v t).mp ht
    have hpos3 : 0 < 1 + t * v 3 := ht_iff.1 3
    rw [hv_eq] at hpos3
    have hscore := ht_iff.2
    rw [hv_eq, empLikScore_def, Fintype.card_fin, Fin.sum_univ_four] at hscore
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hpos3 hscore
    norm_num at hscore
    have hgt : 0 < (4 : ℝ)⁻¹ * (2 / (1 + t * 2)) := by positivity
    linarith
  have hp3 : ∀ p : Fin 4 → ℝ, jelFeasible v p → p 3 = 0 := by
    intro p hp
    rw [jelFeasible_iff, hv_eq] at hp
    have hcon := hp.2.2
    rw [Fin.sum_univ_four] at hcon
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hcon
    linarith
  exact ⟨hv_eq, hmean, hbounds, hno_mult, hp3⟩

/-! ### 3. Unconditional AJEL Convex-Hull Feasibility and Duality -/

/-- The AJEL adjustment factor satisfies $1 \le k_n$ for every $n \in \mathbb{N}$. -/
theorem ajelWeightFactor_ge_one (n : ℕ) : 1 ≤ ajelWeightFactor n := by
  rw [ajelWeightFactor_def]
  exact le_max_left 1 _

private lemma sum_symmetryJackknifePseudoValue {n : ℕ} (hn : 3 ≤ n) (x : Fin (n + 1) → ℝ) :
    ∑ i : Fin (n + 1), symmetryJackknifePseudoValue x i =
      ((n + 1 : ℕ) : ℝ) * symmetryUStat x := by
  have hn_pos : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have havg : ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), symmetryJackknifePseudoValue x i =
      symmetryUStat x := by
    simpa only [symmetryJackknifePseudoValue_apply, symmetryUStat_def, symmetryUStat_apply] using
      avg_jackknifePseudoValue_orderedUStatistic (r := 2) hn symmetryKernel x
  calc
    ∑ i : Fin (n + 1), symmetryJackknifePseudoValue x i
        = ((n + 1 : ℕ) : ℝ) *
            (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), symmetryJackknifePseudoValue x i) := by
          rw [← mul_assoc, mul_inv_cancel₀ hn_pos, one_mul]
    _ = ((n + 1 : ℕ) : ℝ) * symmetryUStat x := by rw [havg]

/-- For every sample size $n + 1 \ge 4$, the appended AJEL pseudo-value equals
$-k_{n+1} \widehat{\Delta}_{\mathrm{jack}}$, matching the formulation via the sample mean of
the jackknife pseudo-values (`\label{wi}`). -/
theorem ajelPseudoValue_last_eq_neg_mul_empLikMean {n : ℕ} (hn : 3 ≤ n)
    (x : Fin (n + 1) → ℝ) :
    ajelPseudoValue x (Fin.last (n + 1)) =
      -ajelWeightFactor (n + 1) * empLikMean (symmetryJackknifePseudoValue x) := by
  have havg : empLikMean (symmetryJackknifePseudoValue x) = symmetryUStat x := by
    rw [empLikMean_def, Fintype.card_fin]
    simpa only [symmetryJackknifePseudoValue_apply, symmetryUStat_def, symmetryUStat_apply] using
      avg_jackknifePseudoValue_orderedUStatistic (r := 2) hn symmetryKernel x
  rw [ajelPseudoValue_last, havg]

/-- **Unconditional AJEL Lagrange multiplier existence**: for any sample size $n + 1 \ge 4$ and
any observation vector $x : \mathrm{Fin}\,(n + 1) \to \mathbb{R}$, there exists an empirical
likelihood Lagrange multiplier `t` for `ajelPseudoValue x`. -/
theorem exists_isEmpLikMultiplier_ajelPseudoValue {n : ℕ} (hn : 3 ≤ n)
    (x : Fin (n + 1) → ℝ) :
    ∃ t : ℝ, IsEmpLikMultiplier (ajelPseudoValue x) t := by
  have hk_pos : 0 < ajelWeightFactor (n + 1) :=
    lt_of_lt_of_le zero_lt_one (ajelWeightFactor_ge_one (n + 1))
  have hsum := sum_symmetryJackknifePseudoValue hn x
  rcases lt_trichotomy (symmetryUStat x) 0 with hlt | heq | hgt
  · have hpos_last : 0 < ajelPseudoValue x (Fin.last (n + 1)) := by
      rw [ajelPseudoValue_last]
      nlinarith [hk_pos, hlt]
    have hsum_neg : ∑ i : Fin (n + 1), symmetryJackknifePseudoValue x i < 0 := by
      rw [hsum]
      exact mul_neg_of_pos_of_neg (Nat.cast_pos.mpr (Nat.succ_pos n)) hlt
    have hex_neg : ∃ i₀ : Fin (n + 1), symmetryJackknifePseudoValue x i₀ < 0 := by
      by_contra! hall
      have h0 : 0 ≤ ∑ i : Fin (n + 1), symmetryJackknifePseudoValue x i :=
        Finset.sum_nonneg fun i _ ↦ hall i
      linarith
    rcases hex_neg with ⟨i₀, hi₀⟩
    have hneg_w : ∃ j₀ : Fin (n + 2), ajelPseudoValue x j₀ < 0 :=
      ⟨i₀.castSucc, by rwa [ajelPseudoValue_castSucc]⟩
    have hpos_w : ∃ j₁ : Fin (n + 2), 0 < ajelPseudoValue x j₁ :=
      ⟨Fin.last (n + 1), hpos_last⟩
    obtain ⟨_, t, ht, _⟩ := exists_isEmpLikMultiplier_of_min_lt_zero_lt_max hneg_w hpos_w
    exact ⟨t, ht⟩
  · have hmean : empLikMean (ajelPseudoValue x) = 0 := by
      rw [empLikMean_def, Fin.sum_univ_castSucc]
      simp only [ajelPseudoValue_castSucc, ajelPseudoValue_last, hsum, heq, mul_zero, add_zero]
    exact ⟨0, isEmpLikMultiplier_zero_of_empLikMean_eq_zero hmean⟩
  · have hneg_last : ajelPseudoValue x (Fin.last (n + 1)) < 0 := by
      rw [ajelPseudoValue_last]
      nlinarith [hk_pos, hgt]
    have hsum_pos : 0 < ∑ i : Fin (n + 1), symmetryJackknifePseudoValue x i := by
      rw [hsum]
      exact mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) hgt
    have hex_pos : ∃ i₁ : Fin (n + 1), 0 < symmetryJackknifePseudoValue x i₁ := by
      by_contra! hall
      have h0 : ∑ i : Fin (n + 1), symmetryJackknifePseudoValue x i ≤ 0 :=
        Finset.sum_nonpos fun i _ ↦ hall i
      linarith
    rcases hex_pos with ⟨i₁, hi₁⟩
    have hneg_w : ∃ j₀ : Fin (n + 2), ajelPseudoValue x j₀ < 0 :=
      ⟨Fin.last (n + 1), hneg_last⟩
    have hpos_w : ∃ j₁ : Fin (n + 2), 0 < ajelPseudoValue x j₁ :=
      ⟨i₁.castSucc, by rwa [ajelPseudoValue_castSucc]⟩
    obtain ⟨_, t, ht, _⟩ := exists_isEmpLikMultiplier_of_min_lt_zero_lt_max hneg_w hpos_w
    exact ⟨t, ht⟩

/-- **Unconditional AJEL convex-hull feasibility**: for any sample size $n + 1 \ge 4$ and any
observation vector $x : \mathrm{Fin}\,(n + 1) \to \mathbb{R}$, there exists a strictly positive
probability weight vector feasible for the AJEL moment constraint. -/
theorem exists_jelFeasible_pos_ajelPseudoValue {n : ℕ} (hn : 3 ≤ n) (x : Fin (n + 1) → ℝ) :
    ∃ p : Fin (n + 2) → ℝ, jelFeasible (ajelPseudoValue x) p ∧ ∀ j : Fin (n + 2), 0 < p j := by
  obtain ⟨t, ht⟩ := exists_isEmpLikMultiplier_ajelPseudoValue hn x
  exact ⟨empLikWeight (ajelPseudoValue x) t, jelFeasible_empLikWeight ht⟩

private lemma isEmpLikMultiplier_empLikLambda_of_exists {m : ℕ} [NeZero m]
    {v : Fin m → ℝ} (hex : ∃ t : ℝ, IsEmpLikMultiplier v t) :
    IsEmpLikMultiplier v (empLikLambda v) := by
  by_cases hS : empLikSecondMoment v = 0
  · have hsum_sq : ∑ i : Fin m, (v i) ^ 2 = 0 := by
      rw [empLikSecondMoment_def, Fintype.card_fin] at hS
      have hm_inv : ((m : ℝ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne m))
      exact (mul_eq_zero.mp hS).resolve_left hm_inv
    have hv0 : ∀ i : Fin m, v i = 0 := fun i ↦ by
      have hi : (v i) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (v j)).mp hsum_sq i
          (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hi
    have hmean0 : empLikMean v = 0 := by
      rw [empLikMean_def]
      simp [hv0]
    rw [empLikLambda_of_empLikMean_eq_zero hmean0]
    exact isEmpLikMultiplier_zero_of_empLikMean_eq_zero hmean0
  · exact isEmpLikMultiplier_empLikLambda
      (lt_of_le_of_ne (empLikSecondMoment_nonneg v) (Ne.symm hS)) hex

/-- Unconditional finite-sample duality for the AJEL ratio: for any sample size $n + 1 \ge 4$
and any observation vector $x : \mathrm{Fin}\,(n + 1) \to \mathbb{R}$, `ajelRatio x` is attained
by the dual weights at `empLikLambda (ajelPseudoValue x)`, satisfies `0 < ajelRatio x ≤ 1` and
`0 ≤ ajelWilksStat x`, and globally maximizes $\prod_{j=0}^{n+1} (n + 2) p_j$ over all feasible
weights. -/
theorem ajelRatio_duality {n : ℕ} (hn : 3 ≤ n) (x : Fin (n + 1) → ℝ) :
    ajelRatio x = ∏ j : Fin (n + 2),
        ((n + 2 : ℕ) : ℝ) *
          empLikWeight (ajelPseudoValue x) (empLikLambda (ajelPseudoValue x)) j ∧
      0 < ajelRatio x ∧
      ajelRatio x ≤ 1 ∧
      0 ≤ ajelWilksStat x ∧
      ∀ p : Fin (n + 2) → ℝ, jelFeasible (ajelPseudoValue x) p →
        ∏ j : Fin (n + 2), ((n + 2 : ℕ) : ℝ) * p j ≤ ajelRatio x := by
  have hmult : IsEmpLikMultiplier (ajelPseudoValue x) (empLikLambda (ajelPseudoValue x)) :=
    isEmpLikMultiplier_empLikLambda_of_exists (exists_isEmpLikMultiplier_ajelPseudoValue hn x)
  simpa only [ajelRatio_def, ← jelRatio_def, ajelWilksStat_def, ← jelWilksStat_def] using
    jelRatio_duality_of_empLikLambda hmult

end Papers.arxiv_2505_08565
