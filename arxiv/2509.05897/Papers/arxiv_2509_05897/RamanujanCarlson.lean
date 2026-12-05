module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "$q$-analogues of
   $\pi$-formulas due to Ramanujan and Guillera", arXiv:2509.05897,
   https://arxiv.org/abs/2509.05897v1. Original paper copyright (c) 2025 John M. Campbell, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05897.RamanujanSeries

/-!
# Carlson Specialization and Series Summands for Ramanujan's $q$-Analogues (Section 3)

Series summand definitions, uniform right-half-plane bounds, Carlson specialization, and
real-interval $(0, 1)$ reductions for Section 3 (`\label{sectionqRamanujan}`, lines 708--897) of
John M. Campbell's paper *$q$-analogues of $\pi$-formulas due to Ramanujan and Guillera*
(`arXiv:2509.05897`):

1. **Series and polynomial definitions (`RamanujanSeriesDefs`)**:
   `ramanujanNegQuartPoly`, `ramanujanNegQuartTerm`, `ramanujan64NumPoly`, `ramanujan64DenPoly`,
   and `ramanujan64Term`, together with their `*_def` expansion theorems.
2. **Uniform right-half-plane bounds and Carlson specialization (`RamanujanCarlson`)**:
   uniform bounds on `{k : ℂ | 0 ≤ k.re}` for `ramanujanF n k ((q ^ 2 : ℝ) : ℂ)` and
   `ramanujanG n k ((q ^ 2 : ℝ) : ℂ)` when `0 < q < 1`, `tendsto_ramanujanF_atTop`,
   `tendsto_sum_ramanujanF_atTop`, `differentiableOn_ramanujanG`, `hasSum_ramanujanG_zero` (via
   `hasSum_G_zero_eq_G_zero_one_half_of_wz` and `ramanujanG_succ_one_half`), and
   `hasSum_ramanujanH_zero` (via `hasSum_wzCompanionH_of_hasSum_G`).
3. **Specializations at $k = 1/2$ and $k = 0$ (`RamanujanZeroHalfSpecializations`)**:
   `ramanujanG_zero_one_half_eq`, `ramanujanG_zero_one_half_eq_thm2`, and
   `ramanujanNegQuartTerm_eq_G_zero` relating the series summands and right-hand side products on
   the real interval $(0, 1)$.

## Main declarations

* `Papers.arxiv_2509_05897.ramanujanNegQuartPoly`,
  `Papers.arxiv_2509_05897.ramanujanNegQuartTerm`,
  `Papers.arxiv_2509_05897.ramanujan64NumPoly`,
  `Papers.arxiv_2509_05897.ramanujan64DenPoly`,
  `Papers.arxiv_2509_05897.ramanujan64Term`: polynomial and summand definitions for Section 3.
* `Papers.arxiv_2509_05897.tendsto_ramanujanF_atTop`,
  `Papers.arxiv_2509_05897.tendsto_sum_ramanujanF_atTop`,
  `Papers.arxiv_2509_05897.differentiableOn_ramanujanG`,
  `Papers.arxiv_2509_05897.hasSum_ramanujanG_zero`,
  `Papers.arxiv_2509_05897.hasSum_ramanujanH_zero`: right-half-plane asymptotics, holomorphy, and
  Carlson WZ series evaluations on `(0, 1)`.
* `Papers.arxiv_2509_05897.ramanujanG_zero_one_half_eq`,
  `Papers.arxiv_2509_05897.ramanujanG_zero_one_half_eq_thm2`,
  `Papers.arxiv_2509_05897.ramanujanNegQuartTerm_eq_G_zero`: exact $k = 1/2$ and $k = 0$
  identities on `(0, 1)`.

## Source correspondence

* Section 3 (`\label{qnegquarttheorem}`, lines 708--846): `ramanujanNegQuartPoly`,
  `ramanujanNegQuartTerm`, `tendsto_ramanujanF_atTop`, `hasSum_ramanujanG_zero`,
  `ramanujanG_zero_one_half_eq`, `ramanujanNegQuartTerm_eq_G_zero`.
* Section 3 (`\label{q64theorem}`, lines 858--897): `ramanujan64NumPoly`,
  `ramanujan64DenPoly`, `ramanujan64Term`, `tendsto_sum_ramanujanF_atTop`,
  `hasSum_ramanujanH_zero`, `ramanujanG_zero_one_half_eq_thm2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_05897

open Filter Finset Metric Set Topology

/-! ### Series and Polynomial Definitions for Section 3 -/

section RamanujanSeriesDefs

/-- The 7-term $q$-polynomial $\rho(n, q)$ in `\label{qnegquarttheorem}` (Section 3, line 710). -/
noncomputable def ramanujanNegQuartPoly (n : ℕ) (q : ℂ) : ℂ :=
  -2 * q ^ (2 * n + 1) + q ^ (4 * n + 1) - q ^ (4 * n + 2) + q ^ (6 * n + 1) +
    q ^ (8 * n + 2) + q ^ (10 * n + 3) - 1

/-- Definitional expansion of `ramanujanNegQuartPoly`. -/
theorem ramanujanNegQuartPoly_def (n : ℕ) (q : ℂ) :
    ramanujanNegQuartPoly n q =
      -2 * q ^ (2 * n + 1) + q ^ (4 * n + 1) - q ^ (4 * n + 2) + q ^ (6 * n + 1) +
        q ^ (8 * n + 2) + q ^ (10 * n + 3) - 1 := by
  rfl

/-- The $n$-th series summand in `\label{qnegquarttheorem}` (Section 3, lines 713--717). -/
noncomputable def ramanujanNegQuartTerm (n : ℕ) (q : ℂ) : ℂ :=
  (-1 : ℂ) ^ n * q ^ (3 * ((n : ℤ) - 1) * ((n : ℤ) + 1)) *
    (TauCeti.qPochhammer q (q ^ 2) n /
      (TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n ^ 2 *
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ^ 3 *
        TauCeti.qPochhammer (-q ^ 3) (q ^ 2) n ^ 2)) *
    (TauCeti.qPochhammer q (q ^ 4) n * TauCeti.qPochhammer (q ^ 3) (q ^ 4) n) *
    ramanujanNegQuartPoly n q

/-- Definitional expansion of `ramanujanNegQuartTerm`. -/
theorem ramanujanNegQuartTerm_def (n : ℕ) (q : ℂ) :
    ramanujanNegQuartTerm n q =
      (-1 : ℂ) ^ n * q ^ (3 * ((n : ℤ) - 1) * ((n : ℤ) + 1)) *
        (TauCeti.qPochhammer q (q ^ 2) n /
          (TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n ^ 2 *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ^ 3 *
            TauCeti.qPochhammer (-q ^ 3) (q ^ 2) n ^ 2)) *
        (TauCeti.qPochhammer q (q ^ 4) n * TauCeti.qPochhammer (q ^ 3) (q ^ 4) n) *
        ramanujanNegQuartPoly n q := by
  rfl

/-- The numerator $q$-polynomial $\rho_1(n, q)$ in `\label{q64theorem}` (Section 3, line 861). -/
noncomputable def ramanujan64NumPoly (n : ℕ) (q : ℂ) : ℂ :=
  (1 - q ^ (2 * (n : ℤ) - 1)) *
    (3 * q ^ (10 * n + 3) + 3 * q ^ (8 * n + 2) - q ^ (6 * n + 3) + 2 * q ^ (6 * n + 1) -
      3 * q ^ (4 * n + 2) - 3 * q ^ (2 * n + 1) - 1)

/-- Definitional expansion of `ramanujan64NumPoly`. -/
theorem ramanujan64NumPoly_def (n : ℕ) (q : ℂ) :
    ramanujan64NumPoly n q =
      (1 - q ^ (2 * (n : ℤ) - 1)) *
        (3 * q ^ (10 * n + 3) + 3 * q ^ (8 * n + 2) - q ^ (6 * n + 3) + 2 * q ^ (6 * n + 1) -
          3 * q ^ (4 * n + 2) - 3 * q ^ (2 * n + 1) - 1) := by
  rfl

/-- The denominator polynomial $\rho_2(n, q) = (1 + q^{2n + 1})^2$ in `\label{q64theorem}`
(Section 3, line 862). -/
noncomputable def ramanujan64DenPoly (n : ℕ) (q : ℂ) : ℂ :=
  (1 + q ^ (2 * n + 1)) ^ 2

/-- Definitional expansion of `ramanujan64DenPoly`. -/
theorem ramanujan64DenPoly_def (n : ℕ) (q : ℂ) :
    ramanujan64DenPoly n q = (1 + q ^ (2 * n + 1)) ^ 2 := by
  rfl

/-- The $n$-th series summand in `\label{q64theorem}` (Section 3, lines 864--872). -/
noncomputable def ramanujan64Term (n : ℕ) (q : ℂ) : ℂ :=
  (-1 : ℂ) ^ n * q ^ (((n : ℤ) - 1) * (3 * (n : ℤ) + 5)) *
    (TauCeti.qPochhammer q (q ^ 2) n ^ 4 * TauCeti.qPochhammer (q ^ 3) (q ^ 2) n /
      (TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n ^ 2 *
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ^ 3 *
        TauCeti.qPochhammer (q ^ (3 - 4 * (n : ℤ))) (q ^ 2) n *
        TauCeti.qPochhammer (q ^ (2 * n + 2)) (q ^ 2) n)) *
    (TauCeti.qPochhammer q⁻¹ (q ^ 4) n * TauCeti.qPochhammer q (q ^ 4) n /
      (TauCeti.qPochhammer (q ^ 2) (q ^ 4) n * TauCeti.qPochhammer (q ^ 6) (q ^ 4) n)) *
    (ramanujan64NumPoly n q / ramanujan64DenPoly n q)

/-- Definitional expansion of `ramanujan64Term`. -/
theorem ramanujan64Term_def (n : ℕ) (q : ℂ) :
    ramanujan64Term n q =
      (-1 : ℂ) ^ n * q ^ (((n : ℤ) - 1) * (3 * (n : ℤ) + 5)) *
        (TauCeti.qPochhammer q (q ^ 2) n ^ 4 * TauCeti.qPochhammer (q ^ 3) (q ^ 2) n /
          (TauCeti.qPochhammer (-q ^ 2) (q ^ 2) n ^ 2 *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) n ^ 3 *
            TauCeti.qPochhammer (q ^ (3 - 4 * (n : ℤ))) (q ^ 2) n *
            TauCeti.qPochhammer (q ^ (2 * n + 2)) (q ^ 2) n)) *
        (TauCeti.qPochhammer q⁻¹ (q ^ 4) n * TauCeti.qPochhammer q (q ^ 4) n /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 4) n * TauCeti.qPochhammer (q ^ 6) (q ^ 4) n)) *
        (ramanujan64NumPoly n q / ramanujan64DenPoly n q) := by
  rfl

end RamanujanSeriesDefs

/-! ### Uniform Right-Half-Plane Bounds and Carlson Specialization -/

section RamanujanCarlson

private lemma sq_cpow_half_ofReal {q : ℝ} (hq0 : 0 < q) :
    (((q ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) = (q : ℂ) := by
  rw [Complex.ofReal_pow, sq_cpow_one_half_of_re_pos (by simpa using hq0)]

private lemma ofReal_sq_setup {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ‖(q : ℂ)‖ = q ∧ 0 < q ^ 2 ∧ q ^ 2 < 1 ∧ ‖((q ^ 2 : ℝ) : ℂ)‖ = q ^ 2 ∧
      ‖((q ^ 2 : ℝ) : ℂ)‖ < 1 ∧ (((q ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) = (q : ℂ) := by
  have hqc_norm : ‖(q : ℂ)‖ = q := Complex.norm_of_nonneg hq0.le
  have hs0 : 0 < q ^ 2 := sq_pos_of_pos hq0
  have hs1 : q ^ 2 < 1 := by nlinarith
  have hsc_norm : ‖((q ^ 2 : ℝ) : ℂ)‖ = q ^ 2 := Complex.norm_of_nonneg hs0.le
  exact ⟨hqc_norm, hs0, hs1, hsc_norm, by rwa [hsc_norm], sq_cpow_half_ofReal hq0⟩

private lemma norm_sc_cpow_le_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {k : ℂ} (hk : 0 ≤ k.re) :
    ‖(((q ^ 2 : ℝ) : ℂ) ^ k)‖ ≤ 1 := by
  have hs0 : 0 < q ^ 2 := sq_pos_of_pos hq0
  have hs1 : q ^ 2 < 1 := by nlinarith
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hs0]
  exact Real.rpow_le_one hs0.le hs1.le hk

private lemma exists_pos_le_of_tendsto {d : ℕ → ℝ} (hd_pos : ∀ n, 0 < d n) {L : ℝ} (hL : 0 < L)
    (htend : Tendsto d atTop (nhds L)) : ∃ δ > 0, ∀ n, δ ≤ d n := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (L / 2) (half_pos hL)
  have hge : ∀ n, N ≤ n → L / 2 ≤ d n := by
    intro n hn
    have hdist := hN n hn
    rw [Real.dist_eq, abs_lt] at hdist
    linarith
  by_cases hN0 : N = 0
  · subst hN0
    exact ⟨L / 2, half_pos hL, fun n ↦ hge n (Nat.zero_le n)⟩
  · have hne : (Finset.range N).Nonempty := Finset.nonempty_range_iff.mpr hN0
    let m : ℝ := (Finset.range N).inf' hne d
    have hm_pos : 0 < m := (Finset.lt_inf'_iff hne).mpr fun n _ ↦ hd_pos n
    refine ⟨min (L / 2) m, lt_min (half_pos hL) hm_pos, fun n ↦ ?_⟩
    by_cases hn : N ≤ n
    · exact (min_le_left _ _).trans (hge n hn)
    · push Not at hn
      exact (min_le_right _ _).trans (Finset.inf'_le d (Finset.mem_range.mpr hn))

/-- Norm of a finite complex $q$-Pochhammer symbol as the product of the norms of its factors. -/
theorem norm_qPochhammer_eq_prod (a q : ℂ) (m : ℕ) :
    ‖TauCeti.qPochhammer a q m‖ = ∏ j ∈ Finset.range m, ‖1 - a * q ^ j‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [TauCeti.qPochhammer_succ, norm_mul, Finset.prod_range_succ, ih]

private lemma finset_prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma norm_qPochhammerInf_ge_real {a q : ℂ} {r₀ r₁ : ℝ} (hr₀_nonneg : 0 ≤ r₀)
    (hr₁_nonneg : 0 ≤ r₁) (hr₀ : r₀ < 1) (hr₁ : r₁ < 1) (ha : ‖a‖ ≤ r₀) (hq : ‖q‖ ≤ r₁) :
    TauCeti.qPochhammerInf r₀ r₁ ≤ ‖TauCeti.qPochhammerInf a q‖ := by
  have hr₁_norm : ‖r₁‖ < 1 := by rwa [Real.norm_of_nonneg hr₁_nonneg]
  have hq_norm : ‖q‖ < 1 := lt_of_le_of_lt hq hr₁
  refine le_of_tendsto_of_tendsto'
    (TauCeti.tendsto_qPochhammer hr₁_norm r₀)
    ((TauCeti.tendsto_qPochhammer hq_norm a).norm) fun m ↦ ?_
  rw [TauCeti.qPochhammer_def, norm_qPochhammer_eq_prod]
  refine finset_prod_le_prod_of_nonneg (Finset.range m) (fun j _ ↦ ?_) (fun j _ ↦ ?_)
  · have hle : r₀ * r₁ ^ j ≤ 1 := by
      calc r₀ * r₁ ^ j ≤ 1 * 1 :=
            mul_le_mul hr₀.le (pow_le_one₀ hr₁_nonneg hr₁.le) (pow_nonneg hr₁_nonneg j) zero_le_one
        _ = 1 := mul_one 1
    linarith
  · have hmul : ‖a * q ^ j‖ ≤ r₀ * r₁ ^ j := by
      rw [norm_mul, norm_pow]
      exact mul_le_mul ha (pow_le_pow_left₀ (norm_nonneg q) hq j)
        (pow_nonneg (norm_nonneg q) j) hr₀_nonneg
    have hrev := norm_sub_norm_le (1 : ℂ) (a * q ^ j)
    rw [norm_one] at hrev
    linarith

/-- Strict positivity of the real infinite $q$-Pochhammer symbol `(r₀; r₁)_∞` when `0 ≤ r₀ < 1`
and `0 ≤ r₁ < 1`. -/
theorem qPochhammerInf_real_pos {r₀ r₁ : ℝ} (hr₀_nonneg : 0 ≤ r₀) (hr₁_nonneg : 0 ≤ r₁)
    (hr₀ : r₀ < 1) (hr₁ : r₁ < 1) : 0 < TauCeti.qPochhammerInf r₀ r₁ := by
  have hr₀_norm : ‖r₀‖ < 1 := by rwa [Real.norm_of_nonneg hr₀_nonneg]
  have hr₁_norm : ‖r₁‖ < 1 := by rwa [Real.norm_of_nonneg hr₁_nonneg]
  have hne : TauCeti.qPochhammerInf r₀ r₁ ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hr₁_norm hr₀_norm
  have hnonneg : 0 ≤ TauCeti.qPochhammerInf r₀ r₁ :=
    ge_of_tendsto' (TauCeti.tendsto_qPochhammer hr₁_norm r₀) fun m ↦
      (TauCeti.qPochhammer_pos hr₀ hr₁_nonneg hr₁.le m).le
  exact lt_of_le_of_ne hnonneg hne.symm

/-- Uniform positive lower bound `(r₀; r₁)_∞ ≤ ‖(a; q)_n‖` for all `n : ℕ` whenever `‖a‖ ≤ r₀ < 1`
and `‖q‖ ≤ r₁ < 1`. -/
theorem norm_qPochhammer_ge_qPochhammerInf_real {a q : ℂ} {r₀ r₁ : ℝ}
    (hr₀_nonneg : 0 ≤ r₀) (hr₁_nonneg : 0 ≤ r₁) (hr₀ : r₀ < 1) (hr₁ : r₁ < 1)
    (ha : ‖a‖ ≤ r₀) (hq : ‖q‖ ≤ r₁) (n : ℕ) :
    TauCeti.qPochhammerInf r₀ r₁ ≤ ‖TauCeti.qPochhammer a q n‖ := by
  have hr₁_norm : ‖r₁‖ < 1 := by rwa [Real.norm_of_nonneg hr₁_nonneg]
  have hinf_eq : TauCeti.qPochhammerInf r₀ r₁ =
      TauCeti.qPochhammer r₀ r₁ n * TauCeti.qPochhammerInf (r₀ * r₁ ^ n) r₁ :=
    TauCeti.qPochhammerInf_eq_qPochhammer_mul hr₁_norm r₀ n
  have htail_le : TauCeti.qPochhammerInf (r₀ * r₁ ^ n) r₁ ≤ 1 := by
    refine le_of_tendsto' (TauCeti.tendsto_qPochhammer hr₁_norm _) fun m ↦ ?_
    rw [TauCeti.qPochhammer_def]
    refine (finset_prod_le_prod_of_nonneg (Finset.range m) (fun j _ ↦ ?_)
      (fun j _ ↦ ?_)).trans_eq Finset.prod_const_one
    · have hle : r₀ * r₁ ^ n * r₁ ^ j ≤ 1 := by
        calc r₀ * r₁ ^ n * r₁ ^ j ≤ 1 * 1 * 1 :=
              mul_le_mul (mul_le_mul hr₀.le (pow_le_one₀ hr₁_nonneg hr₁.le)
                (by positivity) zero_le_one) (pow_le_one₀ hr₁_nonneg hr₁.le)
                (by positivity) (by positivity)
          _ = 1 := by norm_num
      linarith
    · have hpos : 0 ≤ r₀ * r₁ ^ n * r₁ ^ j := by positivity
      linarith
  have hfin_nonneg : 0 ≤ TauCeti.qPochhammer r₀ r₁ n :=
    (TauCeti.qPochhammer_pos hr₀ hr₁_nonneg hr₁.le n).le
  have hfin_le : TauCeti.qPochhammer r₀ r₁ n ≤ ‖TauCeti.qPochhammer a q n‖ := by
    rw [TauCeti.qPochhammer_def, norm_qPochhammer_eq_prod]
    refine finset_prod_le_prod_of_nonneg (Finset.range n) (fun j _ ↦ ?_) (fun j _ ↦ ?_)
    · have hle : r₀ * r₁ ^ j ≤ 1 := by
        calc r₀ * r₁ ^ j ≤ 1 * 1 :=
              mul_le_mul hr₀.le (pow_le_one₀ hr₁_nonneg hr₁.le)
                (pow_nonneg hr₁_nonneg j) zero_le_one
          _ = 1 := mul_one 1
      linarith
    · have hmul : ‖a * q ^ j‖ ≤ r₀ * r₁ ^ j := by
        rw [norm_mul, norm_pow]
        exact mul_le_mul ha (pow_le_pow_left₀ (norm_nonneg q) hq j)
          (pow_nonneg (norm_nonneg q) j) hr₀_nonneg
      have hrev := norm_sub_norm_le (1 : ℂ) (a * q ^ j)
      rw [norm_one] at hrev
      linarith
  have hinf_le : TauCeti.qPochhammerInf r₀ r₁ ≤ TauCeti.qPochhammer r₀ r₁ n := by
    rw [hinf_eq]
    exact mul_le_of_le_one_right hfin_nonneg htail_le
  exact hinf_le.trans hfin_le

private lemma norm_ramanujanBaseCoeff_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ C > 0, ∀ n : ℕ, ‖ramanujanBaseCoeff n ((q ^ 2 : ℝ) : ℂ)‖ ≤ C * q ^ (3 * n ^ 2) := by
  let qc : ℂ := (q : ℂ)
  let sc : ℂ := ((q ^ 2 : ℝ) : ℂ)
  obtain ⟨hqc_norm, hs0, hs1, hsc_norm, hsc1, hu⟩ := ofReal_sq_setup hq0 hq1
  have hsc2 : ‖sc ^ 2‖ < 1 := norm_sq_lt_one_of_norm_lt_one hsc1
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq1
  have h1q_le : 1 - q ≤ ‖1 - qc‖ := by
    have hrev := norm_sub_norm_le (1 : ℂ) qc
    rw [norm_one, hqc_norm] at hrev
    linarith
  have h1pq_le : ‖1 + qc‖ ≤ 1 + q := by
    calc ‖1 + qc‖ ≤ ‖(1 : ℂ)‖ + ‖qc‖ := norm_add_le _ _
      _ = 1 + q := by rw [norm_one, hqc_norm]
  have hnum1 : ∀ n, ‖TauCeti.qPochhammer qc⁻¹ (sc ^ 2) n‖ ≤
      Real.exp (‖qc⁻¹‖ / (1 - ‖sc ^ 2‖)) :=
    fun n ↦ QCalculus.norm_qPochhammer_le_exp qc⁻¹ hsc2 n
  have hnum2 : ∀ n, ‖TauCeti.qPochhammer qc (sc ^ 2) n‖ ≤
      Real.exp (‖qc‖ / (1 - ‖sc ^ 2‖)) :=
    fun n ↦ QCalculus.norm_qPochhammer_le_exp qc hsc2 n
  have hnum3 : ∀ n, ‖TauCeti.qPochhammer qc sc n‖ ≤
      Real.exp (‖qc‖ / (1 - ‖sc‖)) :=
    fun n ↦ QCalculus.norm_qPochhammer_le_exp qc hsc1 n
  have hd1_ne : TauCeti.qPochhammerInf (-1) sc ≠ 0 := by
    refine TauCeti.qPochhammerInf_ne_zero hsc1 fun j h ↦ ?_
    cases j with
    | zero => simp at h; norm_num at h
    | succ j =>
      have hlt : ‖(-1 : ℂ) * sc ^ (j + 1)‖ < 1 := by
        rw [norm_mul, norm_neg, norm_one, one_mul, norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) hsc1 (by omega)
      rw [h, norm_one] at hlt; exact lt_irrefl 1 hlt
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := exists_pos_le_of_tendsto
    (fun n ↦ norm_pos_iff.mpr <| TauCeti.qPochhammer_ne_zero_iff.mpr fun j _ h ↦ by
      cases j with
      | zero => simp at h; norm_num at h
      | succ j =>
        have hlt : ‖(-1 : ℂ) * sc ^ (j + 1)‖ < 1 := by
          rw [norm_mul, norm_neg, norm_one, one_mul, norm_pow]
          exact pow_lt_one₀ (norm_nonneg _) hsc1 (by omega)
        rw [h, norm_one] at hlt; exact lt_irrefl 1 hlt)
    (norm_pos_iff.mpr hd1_ne)
    (TauCeti.tendsto_qPochhammer hsc1 (-1)).norm
  let δ₂ : ℝ := TauCeti.qPochhammerInf q (q ^ 2)
  let δ₃ : ℝ := TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)
  have hδ₂_pos : 0 < δ₂ := qPochhammerInf_real_pos hq0.le hs0.le hq1 hs1
  have hδ₃_pos : 0 < δ₃ := qPochhammerInf_real_pos hs0.le hs0.le hs1 hs1
  have hδ₂ : ∀ n, δ₂ ≤ ‖TauCeti.qPochhammer (-qc) sc n‖ := fun n ↦
    norm_qPochhammer_ge_qPochhammerInf_real hq0.le hs0.le hq1 hs1
      (by rw [norm_neg, hqc_norm]) (by rw [hsc_norm]) n
  have hδ₃ : ∀ n, δ₃ ≤ ‖TauCeti.qPochhammer sc sc n‖ := fun n ↦
    norm_qPochhammer_ge_qPochhammerInf_real hs0.le hs0.le hs1 hs1
      (by rw [hsc_norm]) (by rw [hsc_norm]) n
  let E1 : ℝ := Real.exp (‖qc⁻¹‖ / (1 - ‖sc ^ 2‖))
  let E2 : ℝ := Real.exp (‖qc‖ / (1 - ‖sc ^ 2‖))
  let E3 : ℝ := Real.exp (‖qc‖ / (1 - ‖sc‖))
  let C : ℝ := (4 / q ^ 2) * ((1 + q) ^ 3 / (1 - q) ^ 2) *
    (E1 * E2 * E3 / (δ₁ ^ 2 * δ₂ ^ 2 * δ₃ ^ 3))
  refine ⟨C, by positivity, fun n ↦ ?_⟩
  change ‖ramanujanBaseCoeff n sc‖ ≤ C * q ^ (3 * n ^ 2)
  rw [ramanujanBaseCoeff_def]
  dsimp only
  rw [hu, norm_mul, norm_mul, norm_mul, norm_mul, norm_div, norm_pow, norm_neg, norm_one,
    one_pow, mul_one, norm_zpow, hqc_norm, norm_div, norm_pow, norm_pow, norm_mul, norm_mul,
    norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
  have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
  rw [h4]
  have hq_exp : q ^ (3 * (n : ℤ) ^ 2 - 2) = q ^ (3 * n ^ 2) / q ^ 2 := by
    have he : (3 * (n : ℤ) ^ 2 - 2 : ℤ) = ((3 * n ^ 2 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) := by
      push_cast; ring
    have hsub := zpow_sub₀ hq0.ne' ((3 * n ^ 2 : ℕ) : ℤ) ((2 : ℕ) : ℤ)
    rw [zpow_natCast, zpow_natCast] at hsub
    rw [he]; exact hsub
  have hrat_le : ‖1 + qc‖ ^ 3 / ‖1 - qc‖ ^ 2 ≤ (1 + q) ^ 3 / (1 - q) ^ 2 :=
    div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) h1pq_le 3)
      (by positivity) (pow_le_pow_left₀ h1q_pos.le h1q_le 2)
  have hpoch_num :
      ‖TauCeti.qPochhammer qc⁻¹ (sc ^ 2) n‖ * ‖TauCeti.qPochhammer qc (sc ^ 2) n‖ *
        ‖TauCeti.qPochhammer qc sc n‖ ≤ E1 * E2 * E3 :=
    mul_le_mul (mul_le_mul (hnum1 n) (hnum2 n) (norm_nonneg _) (by positivity))
      (hnum3 n) (norm_nonneg _) (by positivity)
  have hpoch_den :
      δ₁ ^ 2 * δ₂ ^ 2 * δ₃ ^ 3 ≤
        ‖TauCeti.qPochhammer (-1) sc n‖ ^ 2 * ‖TauCeti.qPochhammer (-qc) sc n‖ ^ 2 *
          ‖TauCeti.qPochhammer sc sc n‖ ^ 3 :=
    mul_le_mul
      (mul_le_mul (pow_le_pow_left₀ hδ₁_pos.le (hδ₁ n) 2)
        (pow_le_pow_left₀ hδ₂_pos.le (hδ₂ n) 2) (by positivity) (by positivity))
      (pow_le_pow_left₀ hδ₃_pos.le (hδ₃ n) 3) (by positivity) (by positivity)
  have hpoch_le :
      ‖TauCeti.qPochhammer qc⁻¹ (sc ^ 2) n‖ * ‖TauCeti.qPochhammer qc (sc ^ 2) n‖ *
        ‖TauCeti.qPochhammer qc sc n‖ /
        (‖TauCeti.qPochhammer (-1) sc n‖ ^ 2 * ‖TauCeti.qPochhammer (-qc) sc n‖ ^ 2 *
          ‖TauCeti.qPochhammer sc sc n‖ ^ 3) ≤
      E1 * E2 * E3 / (δ₁ ^ 2 * δ₂ ^ 2 * δ₃ ^ 3) :=
    div_le_div₀ (by positivity) hpoch_num (by positivity) hpoch_den
  rw [hq_exp]
  calc
    4 * (q ^ (3 * n ^ 2) / q ^ 2) * (‖1 + qc‖ ^ 3 / ‖1 - qc‖ ^ 2) *
        (‖TauCeti.qPochhammer qc⁻¹ (sc ^ 2) n‖ * ‖TauCeti.qPochhammer qc (sc ^ 2) n‖ *
          ‖TauCeti.qPochhammer qc sc n‖ /
          (‖TauCeti.qPochhammer (-1) sc n‖ ^ 2 * ‖TauCeti.qPochhammer (-qc) sc n‖ ^ 2 *
            ‖TauCeti.qPochhammer sc sc n‖ ^ 3))
      ≤ 4 * (q ^ (3 * n ^ 2) / q ^ 2) * ((1 + q) ^ 3 / (1 - q) ^ 2) *
          (E1 * E2 * E3 / (δ₁ ^ 2 * δ₂ ^ 2 * δ₃ ^ 3)) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left hrat_le (by positivity))
          hpoch_le (by positivity) (by positivity)
    _ = C * q ^ (3 * n ^ 2) := by dsimp only [C]; ring

private lemma norm_ramanujanKRatio_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ C > 0, ∀ (n : ℕ) {w : ℂ}, ‖w‖ ≤ 1 →
      ‖ramanujanKRatio n w ((q ^ 2 : ℝ) : ℂ)‖ ≤ C := by
  let qc : ℂ := (q : ℂ)
  let sc : ℂ := ((q ^ 2 : ℝ) : ℂ)
  obtain ⟨hqc_norm, hs0, hs1, hsc_norm, hsc1, hu⟩ := ofReal_sq_setup hq0 hq1
  let δ₁ : ℝ := TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)
  let δ₂ : ℝ := TauCeti.qPochhammerInf q (q ^ 2)
  have hδ₁_pos : 0 < δ₁ := qPochhammerInf_real_pos hs0.le hs0.le hs1 hs1
  have hδ₂_pos : 0 < δ₂ := qPochhammerInf_real_pos hq0.le hs0.le hq1 hs1
  let N1 : ℝ := ‖TauCeti.qPochhammerInf qc sc‖
  let N2 : ℝ := 2 * Real.exp (q ^ 4 / (1 - q ^ 2))
  have hN1_pos : 0 < N1 := norm_pos_iff.mpr <|
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hsc1 (by rwa [hqc_norm])
  refine ⟨(N1 / δ₁) * (N2 / δ₂), by positivity, fun n w hw ↦ ?_⟩
  change ‖ramanujanKRatio n w sc‖ ≤ (N1 / δ₁) * (N2 / δ₂)
  rw [ramanujanKRatio_def]
  dsimp only
  rw [hu, norm_mul, norm_div, norm_div]
  have hd1 : δ₁ ≤ ‖TauCeti.qPochhammerInf (sc ^ (n + 1)) sc‖ := by
    refine norm_qPochhammerInf_ge_real hs0.le hs0.le hs1 hs1 ?_ (by rw [hsc_norm])
    rw [norm_pow, hsc_norm]
    exact (pow_le_pow_of_le_one hs0.le hs1.le (by omega : 1 ≤ n + 1)).trans_eq (pow_one _)
  have hn2 : ‖TauCeti.qPochhammerInf (sc ^ (n + 1) * w) sc‖ ≤ N2 := by
    have hle := TauCeti.norm_qPochhammerInf_le hsc1 (sc ^ (n + 1) * w)
    have hsnw : ‖sc ^ (n + 1) * w‖ ≤ q ^ 2 := by
      rw [norm_mul, norm_pow, hsc_norm]
      exact (mul_le_of_le_one_right (by positivity) hw).trans
        ((pow_le_pow_of_le_one hs0.le hs1.le (by omega : 1 ≤ n + 1)).trans_eq (pow_one _))
    have h1 : ‖1 - sc ^ (n + 1) * w‖ ≤ 2 := by
      calc ‖1 - sc ^ (n + 1) * w‖ ≤ ‖(1 : ℂ)‖ + ‖sc ^ (n + 1) * w‖ := norm_sub_le _ _
        _ ≤ 1 + q ^ 2 := by rw [norm_one]; linarith
        _ ≤ 2 := by linarith
    have h2 : ‖sc‖ * ‖sc ^ (n + 1) * w‖ / (1 - ‖sc‖) ≤ q ^ 4 / (1 - q ^ 2) := by
      rw [hsc_norm]
      refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr hs1).le
      calc q ^ 2 * ‖sc ^ (n + 1) * w‖ ≤ q ^ 2 * q ^ 2 :=
            mul_le_mul_of_nonneg_left hsnw (by positivity)
        _ = q ^ 4 := by ring
    exact hle.trans (mul_le_mul h1 (Real.exp_le_exp.mpr h2) (Real.exp_nonneg _) zero_le_two)
  have hd2 : δ₂ ≤ ‖TauCeti.qPochhammerInf (qc * w) sc‖ := by
    refine norm_qPochhammerInf_ge_real hq0.le hs0.le hq1 hs1 ?_ (by rw [hsc_norm])
    rw [norm_mul, hqc_norm]
    exact mul_le_of_le_one_right hq0.le hw
  exact mul_le_mul
    (div_le_div_of_nonneg_left (norm_nonneg _) hδ₁_pos hd1)
    (div_le_div₀ (by positivity) hn2 hδ₂_pos hd2)
    (by positivity) (by positivity)

private lemma norm_ramanujanMiddlePoch_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (m : ℕ)
    {w : ℂ} (hw : ‖w‖ ≤ 1) :
    let sc : ℂ := ((q ^ 2 : ℝ) : ℂ)
    let u : ℂ := sc ^ (1 / 2 : ℂ)
    ‖TauCeti.qPochhammer (u ^ (3 - 4 * ((m + 1 : ℕ) : ℤ)) * w) sc (2 * m + 1) /
        TauCeti.qPochhammer (u ^ (3 - 4 * ((m + 1 : ℕ) : ℤ))) sc (2 * m + 1)‖ ≤
      (2 / (1 - q)) * ((2 / (1 - q)) ^ 2) ^ (m + 1) := by
  intro sc u
  let qc : ℂ := (q : ℂ)
  have hqc_ne : qc ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hqc_norm : ‖qc‖ = q := Complex.norm_of_nonneg hq0.le
  have hu_eq : u = qc := sq_cpow_half_ofReal hq0
  have hsc_eq : sc = qc ^ 2 := by dsimp only [sc, qc]; rw [Complex.ofReal_pow]
  rw [norm_div, norm_qPochhammer_eq_prod, norm_qPochhammer_eq_prod, ← Finset.prod_div_distrib]
  have hterm : ∀ j ∈ Finset.range (2 * m + 1),
      ‖1 - u ^ (3 - 4 * ((m + 1 : ℕ) : ℤ)) * w * sc ^ j‖ /
        ‖1 - u ^ (3 - 4 * ((m + 1 : ℕ) : ℤ)) * sc ^ j‖ ≤ 2 / (1 - q) := by
    intro j hj
    have hj_lt : j < 2 * m + 1 := Finset.mem_range.mp hj
    let e : ℤ := 3 - 4 * ((m + 1 : ℕ) : ℤ) + 2 * (j : ℤ)
    have he_neg : e ≤ -1 := by dsimp only [e]; push_cast; omega
    have he_pow : u ^ (3 - 4 * ((m + 1 : ℕ) : ℤ)) * sc ^ j = qc ^ e := by
      rw [hu_eq, hsc_eq, ← pow_mul, ← zpow_natCast qc (2 * j), ← zpow_add₀ hqc_ne]
      congr 1
    have he_norm : ‖qc ^ e‖ = q ^ e := by rw [norm_zpow, hqc_norm]
    rw [show u ^ (3 - 4 * ((m + 1 : ℕ) : ℤ)) * w * sc ^ j = qc ^ e * w by rw [← he_pow]; ring,
      he_pow]
    have hq_ge_inv : q⁻¹ ≤ q ^ e := by
      rw [← zpow_neg_one]
      exact zpow_le_zpow_right_of_le_one₀ hq0 hq1.le he_neg
    have hqe_pos : 0 < q ^ e := zpow_pos hq0 e
    have h1_le_qe : 1 ≤ q ^ e := (one_le_inv₀ hq0 |>.mpr hq1.le).trans hq_ge_inv
    have h1_le_qqe : 1 ≤ q * q ^ e := by
      calc (1 : ℝ) = q * q⁻¹ := (mul_inv_cancel₀ hq0.ne').symm
        _ ≤ q * q ^ e := mul_le_mul_of_nonneg_left hq_ge_inv hq0.le
    have hn1 : ‖1 - qc ^ e * w‖ ≤ 2 * q ^ e := by
      calc ‖1 - qc ^ e * w‖ ≤ ‖(1 : ℂ)‖ + ‖qc ^ e * w‖ := norm_sub_le _ _
        _ ≤ 1 + q ^ e := by
            rw [norm_one, norm_mul, he_norm]
            linarith [mul_le_of_le_one_right hqe_pos.le hw]
        _ ≤ 2 * q ^ e := by linarith
    have hn2 : (1 - q) * q ^ e ≤ ‖1 - qc ^ e‖ := by
      have hrev := norm_sub_norm_le (qc ^ e) (1 : ℂ)
      rw [norm_one, norm_sub_rev, he_norm] at hrev
      linarith
    calc ‖1 - qc ^ e * w‖ / ‖1 - qc ^ e‖
        ≤ (2 * q ^ e) / ((1 - q) * q ^ e) :=
          div_le_div₀ (by positivity) hn1 (mul_pos (sub_pos.mpr hq1) hqe_pos) hn2
      _ = 2 / (1 - q) := mul_div_mul_right 2 (1 - q) hqe_pos.ne'
  have h1q_pos : 0 < 2 / (1 - q) := div_pos zero_lt_two (sub_pos.mpr hq1)
  have h1q_ge1 : 1 ≤ 2 / (1 - q) := by
    rw [le_div_iff₀ (sub_pos.mpr hq1)]; linarith [sub_pos.mpr hq1]
  calc ∏ j ∈ Finset.range (2 * m + 1),
        ‖1 - u ^ (3 - 4 * ((m + 1 : ℕ) : ℤ)) * w * sc ^ j‖ /
          ‖1 - u ^ (3 - 4 * ((m + 1 : ℕ) : ℤ)) * sc ^ j‖
      ≤ ∏ _j ∈ Finset.range (2 * m + 1), (2 / (1 - q)) :=
        finset_prod_le_prod_of_nonneg (Finset.range (2 * m + 1)) (fun _ _ ↦ by positivity) hterm
    _ = (2 / (1 - q)) ^ (2 * m + 1) := by rw [Finset.prod_const, Finset.card_range]
    _ = (2 / (1 - q)) * ((2 / (1 - q)) ^ 2) ^ m := by
        rw [pow_succ', ← pow_mul]
    _ ≤ (2 / (1 - q)) * ((2 / (1 - q)) ^ 2) ^ (m + 1) := by
        refine mul_le_mul_of_nonneg_left ?_ h1q_pos.le
        exact pow_le_pow_right₀ (one_le_pow₀ h1q_ge1) (Nat.le_succ m)

private lemma norm_add_unit_le {x y : ℂ} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ 1) :
    ‖x + y‖ ≤ r + 1 :=
  (norm_add_le x y).trans (add_le_add hx hy)

private lemma norm_sub_unit_le {x y : ℂ} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ 1) :
    ‖x - y‖ ≤ r + 1 :=
  (norm_sub_le x y).trans (add_le_add hx hy)

private lemma norm_sub_nat_mul_le {x y : ℂ} (c : ℕ) {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ 1) :
    ‖x - (c : ℂ) * y‖ ≤ r + c := by
  calc ‖x - (c : ℂ) * y‖ ≤ ‖x‖ + ‖(c : ℂ) * y‖ := norm_sub_le _ _
    _ = ‖x‖ + (c : ℝ) * ‖y‖ := by rw [norm_mul, Complex.norm_natCast]
    _ ≤ r + (c : ℝ) * 1 := add_le_add hx (mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg c))
    _ = r + c := by ring

private lemma norm_ramanujanRCofactor_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ)
    {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖ramanujanRCofactor n w ((q ^ 2 : ℝ) : ℂ)‖ ≤
      (2 / (1 - q ^ 2) ^ 2) * (8 / (q * (1 - q) ^ 2)) := by
  let qc : ℂ := (q : ℂ)
  let sc : ℂ := ((q ^ 2 : ℝ) : ℂ)
  obtain ⟨hqc_norm, hs0, hs1, hsc_norm, _, hu⟩ := ofReal_sq_setup hq0 hq1
  have hu2 : qc ^ 2 = sc := by dsimp only [sc, qc]; rw [Complex.ofReal_pow]
  have hsn_le : ∀ m : ℕ, ‖sc ^ m‖ ≤ 1 := fun m ↦ by
    rw [norm_pow, hsc_norm]; exact pow_le_one₀ hs0.le hs1.le
  have huw_le : ‖qc * w‖ ≤ 1 := by
    rw [norm_mul, hqc_norm]; exact (mul_le_of_le_one_right hq0.le hw).trans hq1.le
  have hnum1 : ‖sc ^ (2 * n) - qc * w‖ ≤ 2 := by
    calc ‖sc ^ (2 * n) - qc * w‖ ≤ ‖sc ^ (2 * n)‖ + ‖qc * w‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (hsn_le _) huw_le
      _ = 2 := by norm_num
  have hden1 : 1 - q ^ 2 ≤ ‖1 + sc ^ n‖ := by
    cases n with
    | zero =>
      simp only [pow_zero]
      have h2 : ‖(1 : ℂ) + 1‖ = 2 := by norm_num
      rw [h2]; nlinarith
    | succ m =>
      have hrev := norm_sub_norm_le (1 : ℂ) (-sc ^ (m + 1))
      rw [sub_neg_eq_add, norm_one, norm_neg, norm_pow, hsc_norm] at hrev
      have hle : (q ^ 2) ^ (m + 1) ≤ q ^ 2 :=
        (pow_le_pow_of_le_one hs0.le hs1.le (by omega : 1 ≤ m + 1)).trans_eq (pow_one _)
      linarith
  have hm0 : ‖qc * sc ^ (2 * n) * w‖ ≤ 1 := by
    rw [mul_right_comm, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hsn_le _)).trans huw_le
  have hm1 : ‖qc * sc ^ n‖ ≤ 1 := by
    rw [norm_mul, hqc_norm]
    exact (mul_le_of_le_one_right hq0.le (hsn_le _)).trans hq1.le
  have hm3 : ‖qc * sc ^ (3 * n)‖ ≤ 1 := by
    rw [norm_mul, hqc_norm]
    exact (mul_le_of_le_one_right hq0.le (hsn_le _)).trans hq1.le
  have hm5 : ‖qc * sc ^ (5 * n + 1)‖ ≤ 1 := by
    rw [norm_mul, hqc_norm]
    exact (mul_le_of_le_one_right hq0.le (hsn_le _)).trans hq1.le
  have hnum2 :
      ‖qc * sc ^ (2 * n) * w - 2 * qc * sc ^ n - sc ^ (2 * n + 1) + qc * sc ^ (3 * n) +
        sc ^ (4 * n + 1) + qc * sc ^ (5 * n + 1) - 1‖ ≤ 8 := by
    have ha1 : ‖qc * sc ^ (2 * n) * w - (2 : ℕ) * (qc * sc ^ n)‖ ≤ 1 + 2 :=
      norm_sub_nat_mul_le 2 hm0 hm1
    have ha2 := norm_sub_unit_le ha1 (hsn_le (2 * n + 1))
    have ha3 := norm_add_unit_le ha2 hm3
    have ha4 := norm_add_unit_le ha3 (hsn_le (4 * n + 1))
    have ha5 := norm_add_unit_le ha4 hm5
    have ha6 := norm_sub_unit_le ha5 (by rw [norm_one])
    have ha6' :
        ‖qc * sc ^ (2 * n) * w - 2 * qc * sc ^ n - sc ^ (2 * n + 1) + qc * sc ^ (3 * n) +
          sc ^ (4 * n + 1) + qc * sc ^ (5 * n + 1) - 1‖ ≤
        1 + 2 + 1 + 1 + 1 + 1 + 1 := by
      simpa only [Nat.cast_ofNat, mul_assoc] using ha6
    linarith
  have hden2_fac : 2 * sc ^ (n + 1) + qc * sc ^ (2 * n + 1) + qc = qc * (1 + qc * sc ^ n) ^ 2 := by
    calc 2 * sc ^ (n + 1) + qc * sc ^ (2 * n + 1) + qc
        = 2 * (sc * sc ^ n) + qc * (sc * (sc ^ n) ^ 2) + qc := by
            rw [pow_succ', pow_succ', mul_comm 2 n, pow_mul]
      _ = qc * (1 + qc * sc ^ n) ^ 2 := by rw [← hu2]; ring
  have hden2 : q * (1 - q) ^ 2 ≤ ‖2 * sc ^ (n + 1) + qc * sc ^ (2 * n + 1) + qc‖ := by
    rw [hden2_fac, norm_mul, norm_pow, hqc_norm]
    have h1 : 1 - q ≤ ‖1 + qc * sc ^ n‖ := by
      have hrev := norm_sub_norm_le (1 : ℂ) (-qc * sc ^ n)
      have hneg : 1 - (-qc * sc ^ n) = 1 + qc * sc ^ n := by ring
      rw [hneg, norm_one, norm_mul, norm_neg, hqc_norm] at hrev
      have hle : q * ‖sc ^ n‖ ≤ q := mul_le_of_le_one_right hq0.le (hsn_le n)
      linarith
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_pos.mpr hq1).le h1 2) hq0.le
  change ‖ramanujanRCofactor n w sc‖ ≤ _
  rw [ramanujanRCofactor_def]
  dsimp only
  rw [hu, norm_mul, norm_div, norm_div, norm_pow]
  exact mul_le_mul
    (div_le_div₀ zero_le_two hnum1 (by positivity)
      (pow_le_pow_left₀ (sub_pos.mpr hs1).le hden1 2))
    (div_le_div₀ (by positivity) hnum2 (by positivity) hden2)
    (by positivity) (by positivity)

private lemma norm_ramanujanF_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ (C B : ℝ), 0 < C ∧ 1 ≤ B ∧
      ∀ (n : ℕ) {k : ℂ}, 0 ≤ k.re →
        ‖ramanujanF n k ((q ^ 2 : ℝ) : ℂ)‖ ≤ C * B ^ n * q ^ (3 * n ^ 2) := by
  let sc : ℂ := ((q ^ 2 : ℝ) : ℂ)
  obtain ⟨_, hs0, hs1, hsc_norm, _, _⟩ := ofReal_sq_setup hq0 hq1
  obtain ⟨CB, hCB_pos, hCB⟩ := norm_ramanujanBaseCoeff_le hq0 hq1
  obtain ⟨CK, hCK_pos, hCK⟩ := norm_ramanujanKRatio_le hq0 hq1
  let B : ℝ := (2 / (1 - q)) ^ 2
  have hB : 1 ≤ B := by
    have h1 : 1 ≤ 2 / (1 - q) := by
      rw [le_div_iff₀ (sub_pos.mpr hq1)]; linarith [sub_pos.mpr hq1]
    exact one_le_pow₀ h1
  let C : ℝ := CB * 4 * (2 / (1 - q)) * CK
  refine ⟨C, B, by positivity, hB, fun n k hk ↦ ?_⟩
  cases n with
  | zero =>
    rw [ramanujanF_zero, norm_zero]
    positivity
  | succ m =>
    have hw : ‖sc ^ k‖ ≤ 1 := norm_sc_cpow_le_one hq0 hq1 hk
    have h1s : ‖1 - sc ^ (m + 1)‖ ^ 2 ≤ 4 := by
      have h1 : ‖1 - sc ^ (m + 1)‖ ≤ 2 := by
        calc ‖1 - sc ^ (m + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖sc ^ (m + 1)‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := by
              rw [norm_one, norm_pow, hsc_norm]
              linarith [pow_le_one₀ hs0.le hs1.le (n := m + 1)]
          _ = 2 := by norm_num
      nlinarith [norm_nonneg (1 - sc ^ (m + 1))]
    have hmid := norm_ramanujanMiddlePoch_le hq0 hq1 m hw
    change ‖ramanujanF (m + 1) k sc‖ ≤ C * B ^ (m + 1) * q ^ (3 * (m + 1) ^ 2)
    rw [ramanujanF_succ]
    dsimp only
    simp only [norm_mul, norm_pow]
    calc
      ‖ramanujanBaseCoeff (m + 1) sc‖ * ‖1 - sc ^ (m + 1)‖ ^ 2 * ‖sc ^ k‖ *
          ‖TauCeti.qPochhammer ((sc ^ (1 / 2 : ℂ)) ^ (3 - 4 * ((m + 1 : ℕ) : ℤ)) * sc ^ k)
              sc (2 * m + 1) /
            TauCeti.qPochhammer ((sc ^ (1 / 2 : ℂ)) ^ (3 - 4 * ((m + 1 : ℕ) : ℤ)))
              sc (2 * m + 1)‖ *
          ‖ramanujanKRatio (m + 1) (sc ^ k) sc‖
        ≤ (CB * q ^ (3 * (m + 1) ^ 2)) * 4 * 1 *
            ((2 / (1 - q)) * B ^ (m + 1)) * CK :=
          mul_le_mul
            (mul_le_mul
              (mul_le_mul (mul_le_mul (hCB (m + 1)) h1s (by positivity) (by positivity))
                hw (norm_nonneg _) (by positivity))
              hmid (norm_nonneg _) (by positivity))
            (hCK (m + 1) hw) (norm_nonneg _) (by positivity)
      _ = C * B ^ (m + 1) * q ^ (3 * (m + 1) ^ 2) := by dsimp only [C]; ring

private lemma norm_ramanujanG_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ (C B : ℝ), 0 < C ∧ 1 ≤ B ∧
      ∀ (n : ℕ) {k : ℂ}, 0 ≤ k.re →
        ‖ramanujanG n k ((q ^ 2 : ℝ) : ℂ)‖ ≤ C * B ^ n * q ^ (3 * n ^ 2) := by
  let qc : ℂ := (q : ℂ)
  let sc : ℂ := ((q ^ 2 : ℝ) : ℂ)
  obtain ⟨hqc_norm, _, hs1, hsc_norm, _, hu⟩ := ofReal_sq_setup hq0 hq1
  have hu2 : qc ^ 2 = sc := by dsimp only [sc, qc]; rw [Complex.ofReal_pow]
  obtain ⟨CB, hCB_pos, hCB⟩ := norm_ramanujanBaseCoeff_le hq0 hq1
  obtain ⟨CK, hCK_pos, hCK⟩ := norm_ramanujanKRatio_le hq0 hq1
  let B : ℝ := (2 / (1 - q)) ^ 2
  have hB : 1 ≤ B := by
    have h1 : 1 ≤ 2 / (1 - q) := by
      rw [le_div_iff₀ (sub_pos.mpr hq1)]; linarith [sub_pos.mpr hq1]
    exact one_le_pow₀ h1
  let CR : ℝ := (2 / (1 - q ^ 2) ^ 2) * (8 / (q * (1 - q) ^ 2))
  let C0 : ℝ := CB * ((1 + q) / 4) * (8 / (q * (1 - q) ^ 2)) * CK
  let C1 : ℝ := CB * ((2 / (1 - q)) * CK) * CR
  refine ⟨max C0 C1, B, by positivity, hB, fun n k hk ↦ ?_⟩
  have hw : ‖sc ^ k‖ ≤ 1 := norm_sc_cpow_le_one hq0 hq1 hk
  cases n with
  | zero =>
    change ‖ramanujanG 0 k sc‖ ≤ max C0 C1 * B ^ 0 * q ^ (3 * 0 ^ 2)
    rw [ramanujanG_zero]
    dsimp only
    simp only [zero_pow two_ne_zero, mul_zero, pow_zero, mul_one]
    rw [hu, norm_mul, norm_mul, norm_mul, norm_div, norm_div]
    have h1u : ‖1 - qc‖ / ‖(4 : ℂ)‖ ≤ (1 + q) / 4 := by
      have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
      have h1 : ‖1 - qc‖ ≤ 1 + q := by
        calc ‖1 - qc‖ ≤ ‖(1 : ℂ)‖ + ‖qc‖ := norm_sub_le _ _
          _ = 1 + q := by rw [norm_one, hqc_norm]
      rw [h4]; exact div_le_div_of_nonneg_right h1 (by norm_num)
    have hnum0 :
        ‖qc * sc ^ k - 2 * qc - sc + qc + sc + qc * sc - 1‖ ≤ 8 := by
      have hqw : ‖qc * sc ^ k‖ ≤ 1 := by
        rw [norm_mul, hqc_norm]; exact (mul_le_of_le_one_right hq0.le hw).trans hq1.le
      have hqs : ‖qc * sc‖ ≤ 1 := by
        rw [norm_mul, hqc_norm, hsc_norm]; nlinarith
      have ha1 := norm_sub_nat_mul_le 2 hqw (by rw [hqc_norm]; exact hq1.le)
      have ha2 := norm_sub_unit_le ha1 (by rw [hsc_norm]; exact hs1.le)
      have ha3 := norm_add_unit_le ha2 (by rw [hqc_norm]; exact hq1.le)
      have ha4 := norm_add_unit_le ha3 (by rw [hsc_norm]; exact hs1.le)
      have ha5 := norm_add_unit_le ha4 hqs
      have ha6 := norm_sub_unit_le ha5 (by rw [norm_one])
      have ha6' : ‖qc * sc ^ k - 2 * qc - sc + qc + sc + qc * sc - 1‖ ≤
          1 + 2 + 1 + 1 + 1 + 1 + 1 := by
        simpa only [Nat.cast_ofNat, mul_assoc] using ha6
      linarith
    have hden0 : q * (1 - q) ^ 2 ≤ ‖2 * sc + qc * sc + qc‖ := by
      have hfac : 2 * sc + qc * sc + qc = qc * (1 + qc) ^ 2 := by rw [← hu2]; ring
      rw [hfac, norm_mul, norm_pow, hqc_norm]
      have h1 : 1 - q ≤ ‖1 + qc‖ := by
        have hrev := norm_sub_norm_le (1 : ℂ) (-qc)
        rw [sub_neg_eq_add, norm_one, norm_neg, hqc_norm] at hrev
        linarith
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_pos.mpr hq1).le h1 2) hq0.le
    have h0_le :
        ‖ramanujanBaseCoeff 0 sc‖ * (‖1 - qc‖ / ‖(4 : ℂ)‖) *
          (‖qc * sc ^ k - 2 * qc - sc + qc + sc + qc * sc - 1‖ /
            ‖2 * sc + qc * sc + qc‖) *
          ‖ramanujanKRatio 0 (sc ^ k) sc‖ ≤ C0 := by
      have hb0 : ‖ramanujanBaseCoeff 0 sc‖ ≤ CB := by
        dsimp only [sc]; simpa using hCB 0
      exact mul_le_mul
        (mul_le_mul (mul_le_mul hb0 h1u (by positivity) (by positivity))
          (div_le_div₀ (by positivity) hnum0 (by positivity) hden0)
          (by positivity) (by positivity))
        (hCK 0 hw) (norm_nonneg _) (by positivity)
    exact h0_le.trans (le_max_left _ _)
  | succ m =>
    have hmid := norm_ramanujanMiddlePoch_le hq0 hq1 m hw
    have hrc := norm_ramanujanRCofactor_le hq0 hq1 (m + 1) hw
    change ‖ramanujanG (m + 1) k sc‖ ≤ max C0 C1 * B ^ (m + 1) * q ^ (3 * (m + 1) ^ 2)
    rw [ramanujanG_succ]
    dsimp only
    simp only [norm_mul]
    have hsucc_le :
        ‖ramanujanBaseCoeff (m + 1) sc‖ *
          ‖TauCeti.qPochhammer ((sc ^ (1 / 2 : ℂ)) ^ (3 - 4 * ((m + 1 : ℕ) : ℤ)) * sc ^ k)
              sc (2 * m + 1) /
            TauCeti.qPochhammer ((sc ^ (1 / 2 : ℂ)) ^ (3 - 4 * ((m + 1 : ℕ) : ℤ)))
              sc (2 * m + 1)‖ *
          ‖ramanujanKRatio (m + 1) (sc ^ k) sc‖ *
          ‖ramanujanRCofactor (m + 1) (sc ^ k) sc‖ ≤
        C1 * B ^ (m + 1) * q ^ (3 * (m + 1) ^ 2) := by
      calc
        ‖ramanujanBaseCoeff (m + 1) sc‖ *
            ‖TauCeti.qPochhammer ((sc ^ (1 / 2 : ℂ)) ^ (3 - 4 * ((m + 1 : ℕ) : ℤ)) * sc ^ k)
                sc (2 * m + 1) /
              TauCeti.qPochhammer ((sc ^ (1 / 2 : ℂ)) ^ (3 - 4 * ((m + 1 : ℕ) : ℤ)))
                sc (2 * m + 1)‖ *
            ‖ramanujanKRatio (m + 1) (sc ^ k) sc‖ *
            ‖ramanujanRCofactor (m + 1) (sc ^ k) sc‖
          ≤ (CB * q ^ (3 * (m + 1) ^ 2)) * ((2 / (1 - q)) * B ^ (m + 1)) * CK * CR :=
            mul_le_mul
              (mul_le_mul (mul_le_mul (hCB (m + 1)) hmid (norm_nonneg _) (by positivity))
                (hCK (m + 1) hw) (norm_nonneg _) (by positivity))
              hrc (norm_nonneg _) (by positivity)
        _ = C1 * B ^ (m + 1) * q ^ (3 * (m + 1) ^ 2) := by dsimp only [C1]; ring
    exact hsucc_le.trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity))

private lemma eventually_pow_mul_rpow_three_sq_le {q B : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hB : 1 ≤ B) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → B ^ n * q ^ (3 * n ^ 2) ≤ (1 / 2 : ℝ) ^ n := by
  have hq3_nonneg : 0 ≤ q ^ 3 := by positivity
  have hq3_lt : q ^ 3 < 1 := pow_lt_one₀ hq0.le hq1 (by norm_num)
  have htend : Tendsto (fun n : ℕ ↦ B * (q ^ 3) ^ n) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := B)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq3_nonneg hq3_lt)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htend (1 / 2) (by norm_num)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hle_half : B * (q ^ 3) ^ n ≤ 1 / 2 := by
    have hd := hN₀ n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
    exact hd.le
  have hexp : q ^ (3 * n ^ 2) = ((q ^ 3) ^ n) ^ n := by
    rw [← pow_mul, ← pow_mul]
    congr 1; ring
  rw [hexp, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hle_half n

/-- Summability of the Gaussian-damped sequence `n ↦ B ^ n * q ^ (3 * n ^ 2)` for `0 < q < 1` and
`1 ≤ B`. -/
theorem summable_pow_mul_rpow_three_sq {q B : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hB : 1 ≤ B) :
    Summable (fun n : ℕ ↦ B ^ n * q ^ (3 * n ^ 2)) := by
  obtain ⟨N₀, hN₀⟩ := eventually_pow_mul_rpow_three_sq_le hq0 hq1 hB
  rw [← summable_nat_add_iff N₀]
  have hgeom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + N₀)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      (add_left_injective N₀)
  exact hgeom.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ hN₀ (n + N₀) (Nat.le_add_left N₀ n)

/-- Asymptotic vanishing `ramanujanF n k ((q ^ 2 : ℝ) : ℂ) → 0` as `n → ∞` for `q ∈ (0, 1)`
and `0 ≤ k.re`. -/
theorem tendsto_ramanujanF_atTop {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {k : ℂ} (hk : 0 ≤ k.re) :
    Tendsto (fun n : ℕ ↦ ramanujanF n k ((q ^ 2 : ℝ) : ℂ)) atTop (nhds 0) := by
  obtain ⟨C, B, hC, hB, hbound⟩ := norm_ramanujanF_le hq0 hq1
  have hsum : Summable (fun n : ℕ ↦ C * (B ^ n * q ^ (3 * n ^ 2))) :=
    (summable_pow_mul_rpow_three_sq hq0 hq1 hB).mul_left C
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsum.tendsto_atTop_zero
  calc ‖ramanujanF n k ((q ^ 2 : ℝ) : ℂ)‖ ≤ C * B ^ n * q ^ (3 * n ^ 2) := hbound n hk
    _ = C * (B ^ n * q ^ (3 * n ^ 2)) := by ring

/-- Boundary row sum vanishing
`∑ k ∈ Finset.range N, ramanujanF N (k : ℂ) ((q ^ 2 : ℝ) : ℂ) → 0` as `N → ∞`. -/
theorem tendsto_sum_ramanujanF_atTop {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, ramanujanF N (k : ℂ) ((q ^ 2 : ℝ) : ℂ))
      atTop (nhds 0) := by
  obtain ⟨C, B, hC, hB, hbound⟩ := norm_ramanujanF_le hq0 hq1
  obtain ⟨N₀, hN₀⟩ := eventually_pow_mul_rpow_three_sq_le hq0 hq1 hB
  have hbase : Tendsto (fun N : ℕ ↦ C * ((N : ℝ) ^ 1 / (2 : ℝ) ^ N)) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul
      (tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2))
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine squeeze_zero_norm' ?_ hbase
  filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  calc ‖∑ k ∈ Finset.range N, ramanujanF N (k : ℂ) ((q ^ 2 : ℝ) : ℂ)‖
      ≤ ∑ _k ∈ Finset.range N, (C * B ^ N * q ^ (3 * N ^ 2)) :=
        norm_sum_le_of_le _ fun k _ ↦ hbound N (show (0 : ℝ) ≤ ((k : ℂ)).re by simp)
    _ = C * (N : ℝ) * (B ^ N * q ^ (3 * N ^ 2)) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ C * (N : ℝ) * (1 / 2 : ℝ) ^ N :=
        mul_le_mul_of_nonneg_left (hN₀ N hN) (by positivity)
    _ = C * ((N : ℝ) ^ 1 / (2 : ℝ) ^ N) := by rw [pow_one, one_div, inv_pow, div_eq_mul_inv]; ring

/-- Holomorphy of `k ↦ ramanujanG n k ((q ^ 2 : ℝ) : ℂ)` on the closed right half-plane
`{k : ℂ | 0 ≤ k.re}` for `0 < q < 1`. -/
theorem differentiableOn_ramanujanG {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    DifferentiableOn ℂ (fun k : ℂ ↦ ramanujanG n k ((q ^ 2 : ℝ) : ℂ)) {k : ℂ | 0 ≤ k.re} := by
  let qc : ℂ := (q : ℂ)
  let sc : ℂ := ((q ^ 2 : ℝ) : ℂ)
  obtain ⟨hqc_norm, hs0, _, _, hsc1, hu⟩ := ofReal_sq_setup hq0 hq1
  have hsc_ne : sc ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
  have hw_diff : Differentiable ℂ (fun k : ℂ ↦ sc ^ k) :=
    differentiable_id.const_cpow (Or.inl hsc_ne)
  have hp_inf : Differentiable ℂ (fun z : ℂ ↦ TauCeti.qPochhammerInf z sc) :=
    TauCeti.differentiable_qPochhammerInf_left hsc1
  have hK_diff : DifferentiableOn ℂ (fun k : ℂ ↦ ramanujanKRatio n (sc ^ k) sc)
      {k : ℂ | 0 ≤ k.re} := by
    have hnum : Differentiable ℂ (fun k : ℂ ↦
        TauCeti.qPochhammerInf (sc ^ (1 / 2 : ℂ)) sc *
          TauCeti.qPochhammerInf (sc ^ (n + 1) * sc ^ k) sc) :=
      (differentiable_const _).mul (hp_inf.comp ((differentiable_const _).mul hw_diff))
    have hden : Differentiable ℂ (fun k : ℂ ↦
        TauCeti.qPochhammerInf (sc ^ (n + 1)) sc *
          TauCeti.qPochhammerInf (sc ^ (1 / 2 : ℂ) * sc ^ k) sc) :=
      (differentiable_const _).mul (hp_inf.comp ((differentiable_const _).mul hw_diff))
    refine (hnum.differentiableOn.div hden.differentiableOn
      fun (k : ℂ) (hk : 0 ≤ k.re) ↦ ?_).congr fun k _ ↦ ?_
    · refine mul_ne_zero ?_ ?_
      · refine TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hsc1 ?_
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hsc1 (by omega)
      · refine TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hsc1 ?_
        rw [hu, norm_mul, hqc_norm]
        exact (mul_le_of_le_one_right hq0.le (norm_sc_cpow_le_one hq0 hq1 hk)).trans_lt hq1
    · rw [ramanujanKRatio_def, Pi.div_apply]
      dsimp only
      rw [div_mul_div_comm]
  cases n with
  | zero =>
    have hfac1 : Differentiable ℂ (fun k : ℂ ↦
        ramanujanBaseCoeff 0 sc * ((1 - sc ^ (1 / 2 : ℂ)) / 4) *
          ((sc ^ (1 / 2 : ℂ) * sc ^ k - 2 * sc ^ (1 / 2 : ℂ) - sc +
              sc ^ (1 / 2 : ℂ) + sc + sc ^ (1 / 2 : ℂ) * sc - 1) /
            (2 * sc + sc ^ (1 / 2 : ℂ) * sc + sc ^ (1 / 2 : ℂ)))) :=
      ((differentiable_const _).mul
        (((((((((differentiable_const _).mul hw_diff).sub (differentiable_const _)).sub
          (differentiable_const _)).add (differentiable_const _)).add
          (differentiable_const _)).add (differentiable_const _)).sub
          (differentiable_const _)).div_const _))
    exact (hfac1.differentiableOn.mul hK_diff).congr fun k _ ↦ ramanujanG_zero k sc
  | succ m =>
    have hpoch_num : Differentiable ℂ (fun k : ℂ ↦
        TauCeti.qPochhammer ((sc ^ (1 / 2 : ℂ)) ^ (3 - 4 * ((m + 1 : ℕ) : ℤ)) * sc ^ k)
          sc (2 * m + 1)) := by
      have hprod : ∀ N : ℕ, Differentiable ℂ (fun k : ℂ ↦
          TauCeti.qPochhammer ((sc ^ (1 / 2 : ℂ)) ^ (3 - 4 * ((m + 1 : ℕ) : ℤ)) * sc ^ k)
            sc N) := by
        intro N
        induction N with
        | zero => simp
        | succ N ih =>
          simp only [TauCeti.qPochhammer_succ]
          exact ih.mul ((differentiable_const _).sub
            (((differentiable_const _).mul hw_diff).mul (differentiable_const _)))
      exact hprod (2 * m + 1)
    have hrcof : Differentiable ℂ (fun k : ℂ ↦ ramanujanRCofactor (m + 1) (sc ^ k) sc) := by
      have heq_rc : (fun k : ℂ ↦ ramanujanRCofactor (m + 1) (sc ^ k) sc) = fun k : ℂ ↦
          ((sc ^ (2 * (m + 1)) - sc ^ (1 / 2 : ℂ) * sc ^ k) / (1 + sc ^ (m + 1)) ^ 2) *
            ((sc ^ (1 / 2 : ℂ) * sc ^ (2 * (m + 1)) * sc ^ k -
                2 * sc ^ (1 / 2 : ℂ) * sc ^ (m + 1) - sc ^ (2 * (m + 1) + 1) +
                sc ^ (1 / 2 : ℂ) * sc ^ (3 * (m + 1)) + sc ^ (4 * (m + 1) + 1) +
                sc ^ (1 / 2 : ℂ) * sc ^ (5 * (m + 1) + 1) - 1) /
              (2 * sc ^ (m + 1 + 1) + sc ^ (1 / 2 : ℂ) * sc ^ (2 * (m + 1) + 1) +
                sc ^ (1 / 2 : ℂ))) :=
        funext fun k ↦ ramanujanRCofactor_def (m + 1) (sc ^ k) sc
      rw [heq_rc]
      have hp1 : Differentiable ℂ (fun k : ℂ ↦
          (sc ^ (2 * (m + 1)) - sc ^ (1 / 2 : ℂ) * sc ^ k) / (1 + sc ^ (m + 1)) ^ 2) :=
        ((differentiable_const _).sub ((differentiable_const _).mul hw_diff)).div_const _
      have hp2 : Differentiable ℂ (fun k : ℂ ↦
          (sc ^ (1 / 2 : ℂ) * sc ^ (2 * (m + 1)) * sc ^ k - 2 * sc ^ (1 / 2 : ℂ) * sc ^ (m + 1) -
            sc ^ (2 * (m + 1) + 1) + sc ^ (1 / 2 : ℂ) * sc ^ (3 * (m + 1)) +
            sc ^ (4 * (m + 1) + 1) + sc ^ (1 / 2 : ℂ) * sc ^ (5 * (m + 1) + 1) - 1) /
          (2 * sc ^ (m + 1 + 1) + sc ^ (1 / 2 : ℂ) * sc ^ (2 * (m + 1) + 1) +
            sc ^ (1 / 2 : ℂ))) :=
        ((((((((differentiable_const _).mul hw_diff).sub (differentiable_const _)).sub
          (differentiable_const _)).add (differentiable_const _)).add
          (differentiable_const _)).add (differentiable_const _)).sub
          (differentiable_const _)).div_const _
      exact hp1.mul hp2
    have hleft : DifferentiableOn ℂ (fun k : ℂ ↦
        ramanujanBaseCoeff (m + 1) sc *
          (TauCeti.qPochhammer ((sc ^ (1 / 2 : ℂ)) ^ (3 - 4 * ((m + 1 : ℕ) : ℤ)) * sc ^ k)
              sc (2 * m + 1) /
            TauCeti.qPochhammer ((sc ^ (1 / 2 : ℂ)) ^ (3 - 4 * ((m + 1 : ℕ) : ℤ)))
              sc (2 * m + 1)) *
          ramanujanKRatio (m + 1) (sc ^ k) sc) {k : ℂ | 0 ≤ k.re} :=
      ((differentiable_const _).mul (hpoch_num.div_const _)).differentiableOn.mul hK_diff
    exact (hleft.mul hrcof.differentiableOn).congr fun k _ ↦ ramanujanG_succ m k sc

/-- Carlson right-half-plane specialization
`HasSum (fun n ↦ ramanujanG n 0 ((q ^ 2 : ℝ) : ℂ)) (ramanujanG 0 (1 / 2) ((q ^ 2 : ℝ) : ℂ))`
for `q ∈ (0, 1)`. -/
theorem hasSum_ramanujanG_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    HasSum (fun n : ℕ ↦ ramanujanG n 0 ((q ^ 2 : ℝ) : ℂ))
      (ramanujanG 0 (1 / 2) ((q ^ 2 : ℝ) : ℂ)) := by
  have hs0 : 0 < q ^ 2 := sq_pos_of_pos hq0
  have hs1 : q ^ 2 < 1 := by nlinarith
  have hsc_ne : ((q ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
  obtain ⟨C, B, hC, hB, hbound⟩ := norm_ramanujanG_le hq0 hq1
  let M : ℕ → ℝ := fun n ↦ C * (B ^ n * q ^ (3 * n ^ 2))
  have hM : Summable M := (summable_pow_mul_rpow_three_sq hq0 hq1 hB).mul_left C
  refine hasSum_G_zero_eq_G_zero_one_half_of_wz
    (F := fun n k ↦ ramanujanF n k ((q ^ 2 : ℝ) : ℂ))
    (G := fun n k ↦ ramanujanG n k ((q ^ 2 : ℝ) : ℂ))
    (fun n _ hk ↦ ramanujanF_wz_diff_ofReal hs0 hs1 n hk)
    (fun _ ↦ ramanujanF_zero _ _)
    (fun hk ↦ tendsto_ramanujanF_atTop hq0 hq1 hk)
    hM
    (fun n _ hk ↦ (hbound n hk).trans_eq (by dsimp only [M]; ring))
    (fun n ↦ (differentiableOn_ramanujanG hq0 hq1 n).mono fun (_ : ℂ) (hk : 0 < _) ↦ le_of_lt hk)
    (fun n ↦ (differentiableOn_ramanujanG hq0 hq1 n).continuousOn)
    (ramanujanG_succ_one_half hsc_ne)

/-- Diagonal companion series evaluation
`HasSum (fun n ↦ ramanujanH n 0 ((q ^ 2 : ℝ) : ℂ)) (ramanujanG 0 (1 / 2) ((q ^ 2 : ℝ) : ℂ))`
for `q ∈ (0, 1)`. -/
theorem hasSum_ramanujanH_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    HasSum (fun n : ℕ ↦ ramanujanH n 0 ((q ^ 2 : ℝ) : ℂ))
      (ramanujanG 0 (1 / 2) ((q ^ 2 : ℝ) : ℂ)) := by
  obtain ⟨_, hs0, _, hsc_norm, hsc1, _⟩ := ofReal_sq_setup hq0 hq1
  have hsc0 : 0 < ‖((q ^ 2 : ℝ) : ℂ)‖ := by rwa [hsc_norm]
  obtain ⟨CF, BF, hCF, hBF, hboundF⟩ := norm_ramanujanF_le hq0 hq1
  obtain ⟨CG, BG, hCG, hBG, hboundG⟩ := norm_ramanujanG_le hq0 hq1
  have hsumF : Summable (fun n : ℕ ↦ CF * (BF ^ (n + 1) * q ^ (3 * (n + 1) ^ 2))) :=
    ((summable_pow_mul_rpow_three_sq hq0 hq1 hBF).comp_injective
      (add_left_injective 1)).mul_left CF
  have hsumG : Summable (fun n : ℕ ↦ CG * (BG ^ n * q ^ (3 * n ^ 2))) :=
    (summable_pow_mul_rpow_three_sq hq0 hq1 hBG).mul_left CG
  have hH_sum : Summable (fun n : ℕ ↦
      wzCompanionH (fun i j : ℕ ↦ ramanujanF i (j : ℂ) ((q ^ 2 : ℝ) : ℂ))
        (fun i j : ℕ ↦ ramanujanG i (j : ℂ) ((q ^ 2 : ℝ) : ℂ)) n 0) := by
    refine (hsumF.add hsumG).of_norm_bounded fun n ↦ ?_
    simp only [wzCompanionH_def, add_zero]
    have h1 := hboundF (n + 1) (show (0 : ℝ) ≤ ((n : ℂ)).re by simp)
    have h2 := hboundG n (show (0 : ℝ) ≤ ((n : ℂ)).re by simp)
    calc ‖ramanujanF (n + 1) (n : ℂ) ((q ^ 2 : ℝ) : ℂ) +
            ramanujanG n (n : ℂ) ((q ^ 2 : ℝ) : ℂ)‖
        ≤ ‖ramanujanF (n + 1) (n : ℂ) ((q ^ 2 : ℝ) : ℂ)‖ +
            ‖ramanujanG n (n : ℂ) ((q ^ 2 : ℝ) : ℂ)‖ := norm_add_le _ _
      _ ≤ CF * (BF ^ (n + 1) * q ^ (3 * (n + 1) ^ 2)) + CG * (BG ^ n * q ^ (3 * n ^ 2)) :=
          add_le_add (h1.trans_eq (by ring)) (h2.trans_eq (by ring))
  have hG0 : HasSum (fun n : ℕ ↦ ramanujanG n ((0 : ℕ) : ℂ) ((q ^ 2 : ℝ) : ℂ))
      (ramanujanG 0 (1 / 2) ((q ^ 2 : ℝ) : ℂ)) := by
    simpa only [Nat.cast_zero] using hasSum_ramanujanG_zero hq0 hq1
  have hres := hasSum_wzCompanionH_of_hasSum_G
    (isWZPair_ramanujan hsc0 hsc1)
    hG0
    hH_sum
    (tendsto_sum_ramanujanF_atTop hq0 hq1)
  refine hres.congr_fun fun n ↦ ?_
  simp only [wzCompanionH_def, ramanujanH_def, add_zero]

end RamanujanCarlson

/-! ### Specializations at $k = 1/2$ and $k = 0$ on $(0, 1)$ -/

section RamanujanZeroHalfSpecializations

/-- Any odd integer power `q ^ (2 * m + 1)` of `q` in the punctured open unit disk
`0 < ‖q‖ < 1` differs from `1`. -/
theorem odd_zpow_ne_one_disk {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (m : ℤ) :
    q ^ (2 * m + 1) ≠ 1 := by
  intro h
  have hnorm : ‖q ^ (2 * m + 1)‖ = 1 := by rw [h, norm_one]
  rw [norm_zpow] at hnorm
  rcases lt_trichotomy (2 * m + 1) 0 with hneg | hzero | hpos
  · have hp : 0 < -(2 * m + 1) := by omega
    have h1 : ‖q‖ ^ (2 * m + 1) = (‖q‖ ^ (-(2 * m + 1)).toNat)⁻¹ := by
      rw [← zpow_natCast, Int.toNat_of_nonneg hp.le, ← zpow_neg]; congr 1; omega
    rw [h1] at hnorm
    exact inv_ne_one.mpr (pow_lt_one₀ hq0.le hq1 (by omega)).ne hnorm
  · omega
  · have h1 : ‖q‖ ^ (2 * m + 1) = ‖q‖ ^ (2 * m + 1).toNat := by
      rw [← zpow_natCast, Int.toNat_of_nonneg hpos.le]
    rw [h1] at hnorm
    exact (pow_lt_one₀ hq0.le hq1 (by omega)).ne hnorm

/-- Specialization `ramanujanKRatio n 1 s = 1` at `w = 1` (`k = 0`) for `0 < ‖s‖ < 1`. -/
theorem ramanujanKRatio_one_right {s : ℂ} (hs0 : 0 < ‖s‖) (hs1 : ‖s‖ < 1) (n : ℕ) :
    ramanujanKRatio n 1 s = 1 := by
  have hu_lt : ‖s ^ (1 / 2 : ℂ)‖ < 1 := by
    have h2 : ‖s ^ (1 / 2 : ℂ)‖ ^ 2 < 1 := by
      rw [← norm_pow, ← Complex.cpow_nat_mul]; norm_num; exact hs1
    nlinarith [norm_nonneg (s ^ (1 / 2 : ℂ))]
  have h1 : TauCeti.qPochhammerInf (s ^ (1 / 2 : ℂ)) s ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hs1 hu_lt
  have h2 : TauCeti.qPochhammerInf (s ^ (n + 1)) s ≠ 0 := by
    refine TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hs1 ?_
    rw [norm_pow]; exact pow_lt_one₀ hs0.le hs1 (by omega)
  rw [ramanujanKRatio_def]
  dsimp only
  simp only [mul_one]
  field_simp [h1, h2]

/-- Integer-order specialization of `ramanujanKRatio r (s ^ (n : ℂ)) s` to finite $q$-Pochhammer
symbols for `0 < ‖s‖ < 1`. -/
theorem ramanujanKRatio_natCast {s : ℂ} (hs0 : 0 < ‖s‖) (hs1 : ‖s‖ < 1) (r n : ℕ) :
    ramanujanKRatio r (s ^ (n : ℂ)) s =
      TauCeti.qPochhammer (s ^ (1 / 2 : ℂ)) s n / TauCeti.qPochhammer (s ^ (r + 1)) s n := by
  have hu_lt : ‖s ^ (1 / 2 : ℂ)‖ < 1 := by
    have h2 : ‖s ^ (1 / 2 : ℂ)‖ ^ 2 < 1 := by
      rw [← norm_pow, ← Complex.cpow_nat_mul]; norm_num; exact hs1
    nlinarith [norm_nonneg (s ^ (1 / 2 : ℂ))]
  have h1 := TauCeti.qPochhammerInf_eq_qPochhammer_mul hs1 (s ^ (1 / 2 : ℂ)) n
  have h2 := TauCeti.qPochhammerInf_eq_qPochhammer_mul hs1 (s ^ (r + 1)) n
  have hd1 : TauCeti.qPochhammerInf (s ^ (1 / 2 : ℂ) * s ^ n) s ≠ 0 := by
    refine TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hs1 ?_
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hs0.le hs1.le)).trans_lt hu_lt
  have hd2 : TauCeti.qPochhammerInf (s ^ (r + 1) * s ^ n) s ≠ 0 := by
    refine TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hs1 ?_
    rw [norm_mul, norm_pow, norm_pow]
    have hsr : ‖s‖ ^ (r + 1) < 1 := pow_lt_one₀ hs0.le hs1 (by omega)
    exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hs0.le hs1.le)).trans_lt hsr
  have hd3 : TauCeti.qPochhammer (s ^ (r + 1)) s n ≠ 0 := by
    rw [TauCeti.qPochhammer_ne_zero_iff]
    intro j _ hj
    have hlt : ‖s ^ (r + 1) * s ^ j‖ < 1 := by
      rw [norm_mul, norm_pow, norm_pow]
      have hsr : ‖s‖ ^ (r + 1) < 1 := pow_lt_one₀ hs0.le hs1 (by omega)
      exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hs0.le hs1.le)).trans_lt hsr
    rw [hj, norm_one] at hlt; exact lt_irrefl 1 hlt
  rw [ramanujanKRatio_def, Complex.cpow_natCast]
  dsimp only
  rw [h1, h2]
  field_simp [hd1, hd2, hd3]
  rw [mul_comm (s ^ n)]
  exact mul_div_cancel_right₀ _ hd2

/-- Exact evaluation of `(-((q : ℂ) - 1) / ((q : ℂ) + 1)) * ramanujanG 0 (1 / 2) ((q ^ 2 : ℝ) : ℂ)`
in terms of `rhsRatioTwo (q : ℂ)` for `q ∈ (0, 1)`. -/
theorem ramanujanG_zero_one_half_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (-((q : ℂ) - 1) / ((q : ℂ) + 1)) * ramanujanG 0 (1 / 2) ((q ^ 2 : ℝ) : ℂ) =
      ((q : ℂ) - 1) * ((q : ℂ) + 1) ^ 3 / (q : ℂ) ^ 3 * rhsRatioTwo (q : ℂ) := by
  let qc : ℂ := (q : ℂ)
  let sc : ℂ := ((q ^ 2 : ℝ) : ℂ)
  have hqc_ne : qc ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hqc_norm : ‖qc‖ = q := Complex.norm_of_nonneg hq0.le
  have hqc1 : ‖qc‖ < 1 := by rwa [hqc_norm]
  have hsc2 : ‖qc ^ 2‖ < 1 := norm_sq_lt_one_of_norm_lt_one hqc1
  have hu : sc ^ (1 / 2 : ℂ) = qc := sq_cpow_half_ofReal hq0
  have hsc_eq : sc = qc ^ 2 := by dsimp only [sc, qc]; rw [Complex.ofReal_pow]
  have h1q : 1 - qc ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [← h, norm_one] at hqc1; exact lt_irrefl 1 hqc1
  have h1pq : 1 + qc ≠ 0 := fun h ↦ by
    have heq : qc = -1 := by linear_combination h
    rw [heq, norm_neg, norm_one] at hqc1; exact lt_irrefl 1 hqc1
  have hqcp1 : qc + 1 ≠ 0 := by rw [add_comm]; exact h1pq
  have hp1 : TauCeti.qPochhammerInf qc (qc ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hsc2 hqc1
  have hp2 : TauCeti.qPochhammerInf (qc ^ 2) (qc ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hsc2 hsc2
  have hshift1 : TauCeti.qPochhammerInf qc (qc ^ 2) =
      (1 - qc) * TauCeti.qPochhammerInf (qc ^ 3) (qc ^ 2) := by
    rw [TauCeti.qPochhammerInf_eq_mul_shift hsc2 qc]; congr 2; ring
  have hK : ramanujanKRatio 0 qc (qc ^ 2) =
      TauCeti.qPochhammerInf qc (qc ^ 2) ^ 2 /
        ((1 - qc) * TauCeti.qPochhammerInf (qc ^ 2) (qc ^ 2) ^ 2) := by
    rw [ramanujanKRatio_def]
    dsimp only
    have hu2 : (qc ^ 2) ^ (1 / 2 : ℂ) = qc := by rw [← hsc_eq, hu]
    have hq2q : qc ^ 2 * qc = qc ^ 3 := by ring
    have hqq : qc * qc = qc ^ 2 := by ring
    rw [hu2, pow_one, hq2q, hqq, hshift1]
    field_simp [hp1, hp2, h1q]
  change (-(qc - 1) / (qc + 1)) * ramanujanG 0 (1 / 2) sc =
    (qc - 1) * (qc + 1) ^ 3 / qc ^ 3 * rhsRatioTwo qc
  rw [ramanujanG_zero]
  dsimp only
  rw [ramanujanBaseCoeff_def]
  dsimp only
  simp only [Nat.cast_zero, TauCeti.qPochhammer_zero, pow_zero]
  rw [hu, hsc_eq, hK, rhsRatioTwo_eq_qPochhammerInf hqc1]
  have hexp : qc ^ (3 * (0 : ℤ) ^ 2 - 2) = (qc ^ 2)⁻¹ := by
    have he : (3 * (0 : ℤ) ^ 2 - 2 : ℤ) = -((2 : ℕ) : ℤ) := by norm_num
    rw [he, zpow_neg, zpow_natCast]
  have hsq : 1 - qc ^ 2 = (1 - qc) * (1 + qc) := by ring
  have hden0 : 2 * qc ^ 2 + qc * qc ^ 2 + qc = qc * (1 + qc) ^ 2 := by ring
  rw [hexp, hsq, hden0]
  field_simp [hqc_ne, h1q, h1pq, hqcp1, hp2]
  ring

/-- Rescaled $k = 1/2$ specialization matching the right-hand side of `\label{q64theorem}` for
`q ∈ (0, 1)`. -/
theorem ramanujanG_zero_one_half_eq_thm2 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (-((q : ℂ) - 1) ^ 2 / ((q : ℂ) ^ 3 * ((q : ℂ) + 1) ^ 2)) *
        ramanujanG 0 (1 / 2) ((q ^ 2 : ℝ) : ℂ) =
      ((q : ℂ) - 1) ^ 2 * ((q : ℂ) + 1) ^ 2 / (q : ℂ) ^ 6 * rhsRatioTwo (q : ℂ) := by
  let qc : ℂ := (q : ℂ)
  have hqc_ne : qc ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hqc_norm : ‖qc‖ = q := Complex.norm_of_nonneg hq0.le
  have hqc1 : ‖qc‖ < 1 := by rwa [hqc_norm]
  have hqcp1 : qc + 1 ≠ 0 := fun h ↦ by
    have heq : qc = -1 := by linear_combination h
    rw [heq, norm_neg, norm_one] at hqc1; exact lt_irrefl 1 hqc1
  have h1 := ramanujanG_zero_one_half_eq hq0 hq1
  calc (-(qc - 1) ^ 2 / (qc ^ 3 * (qc + 1) ^ 2)) *
          ramanujanG 0 (1 / 2) ((q ^ 2 : ℝ) : ℂ)
      = ((qc - 1) / (qc ^ 3 * (qc + 1))) *
          ((-(qc - 1) / (qc + 1)) * ramanujanG 0 (1 / 2) ((q ^ 2 : ℝ) : ℂ)) := by
          field_simp [hqc_ne, hqcp1]
    _ = ((qc - 1) / (qc ^ 3 * (qc + 1))) *
          ((qc - 1) * (qc + 1) ^ 3 / qc ^ 3 * rhsRatioTwo qc) := by rw [h1]
    _ = (qc - 1) ^ 2 * (qc + 1) ^ 2 / qc ^ 6 * rhsRatioTwo qc := by
          field_simp [hqc_ne, hqcp1]

/-- Exact term-by-term identity between `ramanujanNegQuartTerm n (q : ℂ)` and the $k = 0$ WZ
companion `ramanujanG n 0 ((q ^ 2 : ℝ) : ℂ)` for `q ∈ (0, 1)`. -/
theorem ramanujanNegQuartTerm_eq_G_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    ramanujanNegQuartTerm n (q : ℂ) =
      (-((q : ℂ) - 1) / ((q : ℂ) + 1)) * ramanujanG n 0 ((q ^ 2 : ℝ) : ℂ) := by
  let qc : ℂ := (q : ℂ)
  let sc : ℂ := ((q ^ 2 : ℝ) : ℂ)
  have hqc_ne : qc ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  obtain ⟨hqc_norm, hs0, _, hsc_norm, hsc1, hu⟩ := ofReal_sq_setup hq0 hq1
  have hu' : sc ^ (1 / 2 : ℂ) = qc := hu
  have hqc1 : ‖qc‖ < 1 := by rwa [hqc_norm]
  have hsc0 : 0 < ‖sc‖ := by rwa [hsc_norm]
  have hsc_eq : sc = qc ^ 2 := by dsimp only [sc, qc]; rw [Complex.ofReal_pow]
  have h1q : 1 - qc ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [← h, norm_one] at hqc1; exact lt_irrefl 1 hqc1
  have h1pq : 1 + qc ≠ 0 := fun h ↦ by
    have heq : qc = -1 := by linear_combination h
    rw [heq, norm_neg, norm_one] at hqc1; exact lt_irrefl 1 hqc1
  have hqcp1 : qc + 1 ≠ 0 := by rw [add_comm]; exact h1pq
  have hK1 : ramanujanKRatio n 1 sc = 1 := ramanujanKRatio_one_right hsc0 hsc1 n
  cases n with
  | zero =>
    change ramanujanNegQuartTerm 0 qc = (-(qc - 1) / (qc + 1)) * ramanujanG 0 0 sc
    rw [ramanujanNegQuartTerm_def, ramanujanNegQuartPoly_def, ramanujanG_zero]
    dsimp only
    rw [ramanujanBaseCoeff_def]
    dsimp only
    simp only [Nat.cast_zero, mul_zero, zero_sub, zero_add, pow_zero, pow_one,
      TauCeti.qPochhammer_zero, Complex.cpow_zero]
    rw [hu', hK1, hsc_eq]
    have hexp3 : qc ^ (3 * (-1 : ℤ) * 1) = (qc ^ 3)⁻¹ := by
      have he : (3 * (-1 : ℤ) * 1 : ℤ) = -((3 : ℕ) : ℤ) := by norm_num
      rw [he, zpow_neg, zpow_natCast]
    have hexp2 : qc ^ (3 * (0 : ℤ) ^ 2 - 2) = (qc ^ 2)⁻¹ := by
      have he : (3 * (0 : ℤ) ^ 2 - 2 : ℤ) = -((2 : ℕ) : ℤ) := by norm_num
      rw [he, zpow_neg, zpow_natCast]
    have hden0 : 2 * qc ^ 2 + qc * qc ^ 2 + qc = qc * (1 + qc) ^ 2 := by ring
    rw [hexp3, hexp2, hden0]
    field_simp [hqc_ne, h1q, h1pq, hqcp1]
    ring
  | succ m =>
    let k : ℕ := m + 1
    have hpoch_q4 :
        TauCeti.qPochhammer qc⁻¹ (qc ^ 4) k * (1 - qc ^ (4 * m + 3)) =
          (1 - qc⁻¹) * TauCeti.qPochhammer (qc ^ 3) (qc ^ 4) k := by
      have hL : (1 - qc⁻¹) * TauCeti.qPochhammer (qc⁻¹ * qc ^ 4) (qc ^ 4) k =
          TauCeti.qPochhammer qc⁻¹ (qc ^ 4) k * (1 - qc⁻¹ * (qc ^ 4) ^ k) := by
        rw [← TauCeti.qPochhammer_succ_left, TauCeti.qPochhammer_succ]
      have ha1 : qc⁻¹ * qc ^ 4 = qc ^ 3 := by field_simp [hqc_ne]
      have ha2 : qc⁻¹ * (qc ^ 4) ^ k = qc ^ (4 * m + 3) := by
        rw [← pow_mul]
        have hk4 : 4 * k = (4 * m + 3) + 1 := by dsimp only [k]; omega
        rw [hk4, pow_succ']; field_simp [hqc_ne]
      rw [ha1, ha2] at hL
      exact hL.symm
    have hpoch_neg1 :
        TauCeti.qPochhammer (-1) (qc ^ 2) k * (1 + qc ^ (2 * k)) =
          2 * TauCeti.qPochhammer (-qc ^ 2) (qc ^ 2) k := by
      have hL : (1 - (-1 : ℂ)) * TauCeti.qPochhammer ((-1 : ℂ) * qc ^ 2) (qc ^ 2) k =
          TauCeti.qPochhammer (-1) (qc ^ 2) k * (1 - (-1 : ℂ) * (qc ^ 2) ^ k) := by
        rw [← TauCeti.qPochhammer_succ_left, TauCeti.qPochhammer_succ]
      have ha1 : 1 - (-1 : ℂ) = 2 := by norm_num
      have ha2 : (-1 : ℂ) * qc ^ 2 = -qc ^ 2 := by ring
      have ha3 : 1 - (-1 : ℂ) * (qc ^ 2) ^ k = 1 + qc ^ (2 * k) := by rw [← pow_mul]; ring
      rw [ha1, ha2, ha3] at hL
      exact hL.symm
    have hpoch_negq :
        TauCeti.qPochhammer (-qc) (qc ^ 2) k * (1 + qc ^ (2 * k + 1)) =
          (1 + qc) * TauCeti.qPochhammer (-qc ^ 3) (qc ^ 2) k := by
      have hL : (1 - (-qc)) * TauCeti.qPochhammer ((-qc) * qc ^ 2) (qc ^ 2) k =
          TauCeti.qPochhammer (-qc) (qc ^ 2) k * (1 - (-qc) * (qc ^ 2) ^ k) := by
        rw [← TauCeti.qPochhammer_succ_left, TauCeti.qPochhammer_succ]
      have ha1 : 1 - (-qc) = 1 + qc := by ring
      have ha2 : (-qc) * qc ^ 2 = -qc ^ 3 := by ring
      have ha3 : 1 - (-qc) * (qc ^ 2) ^ k = 1 + qc ^ (2 * k + 1) := by
        rw [← pow_mul, pow_succ']; ring
      rw [ha1, ha2, ha3] at hL
      exact hL.symm
    have h4m3 : 1 - qc ^ (4 * m + 3) ≠ 0 := by
      refine sub_ne_zero.mpr fun h ↦ ?_
      have hlt : ‖qc ^ (4 * m + 3)‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg qc) hqc1 (by omega)
      rw [← h, norm_one] at hlt; exact lt_irrefl 1 hlt
    have h1p2k : 1 + qc ^ (2 * k) ≠ 0 := by
      intro h; have heq : qc ^ (2 * k) = -1 := by linear_combination h
      have hlt : ‖qc ^ (2 * k)‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg qc) hqc1 (by omega)
      rw [heq, norm_neg, norm_one] at hlt; exact lt_irrefl 1 hlt
    have h1p2k1 : 1 + qc ^ (2 * k + 1) ≠ 0 := by
      intro h; have heq : qc ^ (2 * k + 1) = -1 := by linear_combination h
      have hlt : ‖qc ^ (2 * k + 1)‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg qc) hqc1 (by omega)
      rw [heq, norm_neg, norm_one] at hlt; exact lt_irrefl 1 hlt
    have hq4_eq : TauCeti.qPochhammer qc⁻¹ (qc ^ 4) k =
        ((1 - qc⁻¹) / (1 - qc ^ (4 * m + 3))) * TauCeti.qPochhammer (qc ^ 3) (qc ^ 4) k := by
      rw [div_mul_eq_mul_div]; exact eq_div_of_mul_eq h4m3 hpoch_q4
    have hneg1_eq : TauCeti.qPochhammer (-1) (qc ^ 2) k =
        (2 / (1 + qc ^ (2 * k))) * TauCeti.qPochhammer (-qc ^ 2) (qc ^ 2) k := by
      rw [div_mul_eq_mul_div]; exact eq_div_of_mul_eq h1p2k hpoch_neg1
    have hnegq_eq : TauCeti.qPochhammer (-qc) (qc ^ 2) k =
        ((1 + qc) / (1 + qc ^ (2 * k + 1))) * TauCeti.qPochhammer (-qc ^ 3) (qc ^ 2) k := by
      rw [div_mul_eq_mul_div]; exact eq_div_of_mul_eq h1p2k1 hpoch_negq
    have hden2 : 2 * sc ^ (k + 1) + qc * sc ^ (2 * k + 1) + qc =
        qc * (1 + qc ^ (2 * k + 1)) ^ 2 := by
      have he1 : 2 * (k + 1) = 2 * k + 2 := by omega
      have he2 : 2 * (2 * k + 1) = 4 * k + 2 := by omega
      have he3 : qc ^ (4 * k) = (qc ^ (2 * k)) ^ 2 := by rw [← pow_mul]; congr 1; omega
      rw [hsc_eq, ← pow_mul, ← pow_mul, he1, he2, pow_add qc (2 * k) 2, pow_add qc (4 * k) 2,
        pow_succ' qc (2 * k), he3]
      ring
    have hnum2 :
        qc * sc ^ (2 * k) * 1 - 2 * qc * sc ^ k - sc ^ (2 * k + 1) + qc * sc ^ (3 * k) +
          sc ^ (4 * k + 1) + qc * sc ^ (5 * k + 1) - 1 = ramanujanNegQuartPoly k qc := by
      rw [ramanujanNegQuartPoly_def, hsc_eq, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
        ← pow_mul]
      have e1 : qc * qc ^ (2 * (2 * k)) * 1 = qc ^ (4 * k + 1) := by
        rw [mul_one, ← pow_succ']; congr 1; omega
      have e2 : 2 * qc * qc ^ (2 * k) = 2 * qc ^ (2 * k + 1) := by
        rw [mul_assoc, ← pow_succ']
      have e3 : qc ^ (2 * (2 * k + 1)) = qc ^ (4 * k + 2) := by congr 1; omega
      have e4 : qc * qc ^ (2 * (3 * k)) = qc ^ (6 * k + 1) := by
        rw [← pow_succ']; congr 1; omega
      have e5 : qc ^ (2 * (4 * k + 1)) = qc ^ (8 * k + 2) := by congr 1; omega
      have e6 : qc * qc ^ (2 * (5 * k + 1)) = qc ^ (10 * k + 3) := by
        rw [← pow_succ']; congr 1; omega
      rw [e1, e2, e3, e4, e5, e6]; ring
    have hpow_q : qc ^ (3 * ((k : ℤ) - 1) * ((k : ℤ) + 1)) =
        qc ^ (3 * (k : ℤ) ^ 2 - 2) / qc := by
      rw [eq_div_iff hqc_ne, ← zpow_add_one₀ hqc_ne]
      congr 1; ring
    have hnum1 : sc ^ (2 * k) - qc * 1 = -qc * (1 - qc ^ (4 * m + 3)) := by
      rw [hsc_eq, ← pow_mul]
      have e1 : 2 * (2 * k) = (4 * m + 3) + 1 := by dsimp only [k]; omega
      rw [e1, pow_succ']; ring
    have hp4_ne : TauCeti.qPochhammer (-qc ^ 2) (qc ^ 2) k ≠ 0 := by
      rw [TauCeti.qPochhammer_ne_zero_iff]; intro j _ hj
      have hlt : ‖(-qc ^ 2) * (qc ^ 2) ^ j‖ < 1 := by
        rw [neg_mul, norm_neg, ← pow_mul, ← pow_add, norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) hqc1 (by omega)
      rw [hj, norm_one] at hlt; exact lt_irrefl 1 hlt
    have hp5_ne : TauCeti.qPochhammer (qc ^ 2) (qc ^ 2) k ≠ 0 := by
      rw [TauCeti.qPochhammer_ne_zero_iff]; intro j _ hj
      have hlt : ‖(qc ^ 2) * (qc ^ 2) ^ j‖ < 1 := by
        rw [← pow_mul, ← pow_add, norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) hqc1 (by omega)
      rw [hj, norm_one] at hlt; exact lt_irrefl 1 hlt
    have hp6_ne : TauCeti.qPochhammer (-qc ^ 3) (qc ^ 2) k ≠ 0 := by
      rw [TauCeti.qPochhammer_ne_zero_iff]; intro j _ hj
      have hlt : ‖(-qc ^ 3) * (qc ^ 2) ^ j‖ < 1 := by
        rw [neg_mul, norm_neg, ← pow_mul, ← pow_add, norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) hqc1 (by omega)
      rw [hj, norm_one] at hlt; exact lt_irrefl 1 hlt
    change ramanujanNegQuartTerm k qc = (-(qc - 1) / (qc + 1)) * ramanujanG (m + 1) 0 sc
    rw [ramanujanNegQuartTerm_def, ramanujanG_succ]
    dsimp only
    rw [ramanujanBaseCoeff_def, ramanujanRCofactor_def]
    dsimp only
    simp only [Complex.cpow_zero]
    have hk_eq : (m + 1 : ℕ) = k := rfl
    have hq22 : (qc ^ 2) ^ 2 = qc ^ 4 := by ring
    have hsc_pow_k : (qc ^ 2) ^ k = qc ^ (2 * k) := by rw [← pow_mul]
    rw [hk_eq, hu', hK1, hden2, hnum2, hnum1, mul_one (qc ^ (3 - 4 * (k : ℤ))), hsc_eq,
      div_self (TauCeti.qPochhammer_ne_zero_iff.mpr fun j _ hj ↦ by
        have ha : qc ^ (3 - 4 * (k : ℤ)) * (qc ^ 2) ^ j =
            qc ^ (2 * (1 - 2 * (k : ℤ) + (j : ℤ)) + 1) := by
          rw [← pow_mul, ← zpow_natCast qc (2 * j), ← zpow_add₀ hqc_ne]
          congr 1; push_cast; ring
        rw [ha] at hj
        exact odd_zpow_ne_one_disk (by rwa [hqc_norm]) hqc1 _ hj),
      hsc_pow_k, hq22, hq4_eq, hneg1_eq, hnegq_eq, hpow_q]
    have h1qinv : 1 - qc⁻¹ = -(1 - qc) / qc := by field_simp [hqc_ne]; ring
    rw [h1qinv]
    generalize TauCeti.qPochhammer qc (qc ^ 2) k = p1,
      TauCeti.qPochhammer (qc ^ 3) (qc ^ 4) k = p2,
      TauCeti.qPochhammer qc (qc ^ 4) k = p3,
      TauCeti.qPochhammer (-qc ^ 2) (qc ^ 2) k = p4,
      TauCeti.qPochhammer (qc ^ 2) (qc ^ 2) k = p5,
      TauCeti.qPochhammer (-qc ^ 3) (qc ^ 2) k = p6 at hp4_ne hp5_ne hp6_ne ⊢
    field_simp [hqc_ne, h1q, h1pq, hqcp1, h4m3, h1p2k, h1p2k1, hp4_ne, hp5_ne, hp6_ne]
    ring

end RamanujanZeroHalfSpecializations

end Papers.arxiv_2509_05897
