module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artem M. Ponomarenko, "Generalization of
   Jamet's test for convergence of number series and its new modifications", arXiv:2502.15753
   (v1), https://arxiv.org/abs/2502.15753. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15753.ComparisonBridges

/-!
# Section 1: Generalized Logarithmic and Schlömilch Convergence Tests (`arXiv:2502.15753`)

Formalizes the three foundational Section 1 tests of `arXiv:2502.15753v1`:
- Theorem 1 (Generalized Logarithmic test): `theorem1_converges`, `theorem1_diverges`.
- Theorem 2 (Generalized Schlömilch's test): `theorem2_converges`, `theorem2_diverges`.
- Theorem 2* (Second version of generalized Schlömilch's test): `theorem2Star_converges`,
  `theorem2Star_diverges`.

## Main declarations

* `Papers.arxiv_2502_15753.logTestExpr`, `Papers.arxiv_2502_15753.schlomilchLogRatio`,
  `Papers.arxiv_2502_15753.schlomilchTestExpr`, `Papers.arxiv_2502_15753.schlomilchAltExpr`:
  the test quantities $L_{k,n}$, $S_{k,n}$, and $\Omega_{k,n}$.
* `Papers.arxiv_2502_15753.theorem1_converges`, `Papers.arxiv_2502_15753.theorem1_diverges`,
  `Papers.arxiv_2502_15753.theorem1_converges_eventually`,
  `Papers.arxiv_2502_15753.theorem1_diverges_eventually`.
* `Papers.arxiv_2502_15753.theorem2_converges`, `Papers.arxiv_2502_15753.theorem2_diverges`,
  `Papers.arxiv_2502_15753.theorem2_converges_eventually`,
  `Papers.arxiv_2502_15753.theorem2_diverges_eventually`.
* `Papers.arxiv_2502_15753.theorem2Star_converges`,
  `Papers.arxiv_2502_15753.theorem2Star_diverges`,
  `Papers.arxiv_2502_15753.theorem2Star_converges_eventually`,
  `Papers.arxiv_2502_15753.theorem2Star_diverges_eventually`.

## Source correspondence

* `aaaa.tex` (`arXiv:2502.15753v1`, Section 1, lines 118–171,
  `\label{eq1}`–`\label{eq4second}`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset Set
open scoped Topology

namespace Papers.arxiv_2502_15753

/-! ### Test quantities $L_{k,n}$, $S_{k,n}$, and $\Omega_{k,n}$ -/

/-- The generalized logarithmic test expression
`L_{k,n} = log (1 / (a n * ∏_{i=0}^k λ_i(n))) / λ_{k+2}(n)`. -/
def logTestExpr (a : ℕ → ℝ) (k n : ℕ) : ℝ :=
  Real.log (1 / (a n * iterLogProd k n)) / Real.iteratedLog (k + 1) n

/-- Definitional expansion of `logTestExpr`. -/
theorem logTestExpr_def (a : ℕ → ℝ) (k : ℕ) :
    logTestExpr a k = fun n ↦
      Real.log (1 / (a n * iterLogProd k n)) / Real.iteratedLog (k + 1) n := by rfl

/-- Pointwise evaluation of `logTestExpr`. -/
@[simp, grind =]
theorem logTestExpr_apply (a : ℕ → ℝ) (k n : ℕ) :
    logTestExpr a k n = Real.log (1 / (a n * iterLogProd k n)) / Real.iteratedLog (k + 1) n := by
  rfl

/-- Logarithmic ratio `log ((a n / a (n + 1)) * ∏_{i=0}^k (λ_i(n) / λ_i(n + 1)))` entering
Schlömilch's tests. -/
def schlomilchLogRatio (a : ℕ → ℝ) (k n : ℕ) : ℝ :=
  Real.log ((a n / a (n + 1)) * (iterLogProd k n / iterLogProd k (n + 1 : ℕ)))

/-- Definitional expansion of `schlomilchLogRatio`. -/
theorem schlomilchLogRatio_def (a : ℕ → ℝ) (k : ℕ) :
    schlomilchLogRatio a k = fun n ↦
      Real.log ((a n / a (n + 1)) * (iterLogProd k n / iterLogProd k (n + 1 : ℕ))) := by rfl

/-- Pointwise evaluation of `schlomilchLogRatio`. -/
@[simp, grind =]
theorem schlomilchLogRatio_apply (a : ℕ → ℝ) (k n : ℕ) :
    schlomilchLogRatio a k n =
      Real.log ((a n / a (n + 1)) * (iterLogProd k n / iterLogProd k (n + 1 : ℕ))) := by rfl

/-- The generalized Schlömilch test expression
`S_{k,n} = schlomilchLogRatio a k n / (λ_{k+2}(n+1) - λ_{k+2}(n))`. -/
def schlomilchTestExpr (a : ℕ → ℝ) (k n : ℕ) : ℝ :=
  schlomilchLogRatio a k n /
    (Real.iteratedLog (k + 1) (n + 1 : ℕ) - Real.iteratedLog (k + 1) n)

/-- Definitional expansion of `schlomilchTestExpr`. -/
theorem schlomilchTestExpr_def (a : ℕ → ℝ) (k : ℕ) :
    schlomilchTestExpr a k = fun n ↦
      schlomilchLogRatio a k n /
        (Real.iteratedLog (k + 1) (n + 1 : ℕ) - Real.iteratedLog (k + 1) n) := by rfl

/-- Pointwise evaluation of `schlomilchTestExpr`. -/
@[simp, grind =]
theorem schlomilchTestExpr_apply (a : ℕ → ℝ) (k n : ℕ) :
    schlomilchTestExpr a k n =
      schlomilchLogRatio a k n /
        (Real.iteratedLog (k + 1) (n + 1 : ℕ) - Real.iteratedLog (k + 1) n) := by rfl

/-- The second generalized Schlömilch test expression
`Ω_{k,n} = schlomilchLogRatio a k n * ∏_{i=0}^{k+1} λ_i(n)`. -/
def schlomilchAltExpr (a : ℕ → ℝ) (k n : ℕ) : ℝ :=
  schlomilchLogRatio a k n * iterLogProd (k + 1) n

/-- Definitional expansion of `schlomilchAltExpr`. -/
theorem schlomilchAltExpr_def (a : ℕ → ℝ) (k : ℕ) :
    schlomilchAltExpr a k = fun n ↦ schlomilchLogRatio a k n * iterLogProd (k + 1) n := by rfl

/-- Pointwise evaluation of `schlomilchAltExpr`. -/
@[simp, grind =]
theorem schlomilchAltExpr_apply (a : ℕ → ℝ) (k n : ℕ) :
    schlomilchAltExpr a k n = schlomilchLogRatio a k n * iterLogProd (k + 1) n := by rfl

/-! ### Theorem 1 (Generalized Logarithmic test) -/

/-- Eventual form of Theorem 1(1): if `a` is positive on `ℕ \ {0}` and eventually
`1 + δ ≤ logTestExpr a k n` for some `δ > 0`, then `Summable a`. -/
theorem theorem1_converges_eventually {a : ℕ → ℝ} (ha : IsPosSeq a) {k : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hL : ∀ᶠ n : ℕ in atTop, 1 + δ ≤ logTestExpr a k n) : Summable a := by
  let b : ℕ → ℝ := fun n ↦ 1 / (iterLogProd k n * (Real.iteratedLog k n) ^ (1 + δ))
  have hb_sum : Summable b := summable_iteratedLog_bertrand_of_one_lt k hδ
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ n : ℕ in atTop, a n ≤ b n ∧ 1 ≤ n := by
    filter_upwards [hL, eventually_ge_atTop 1,
      hnat.eventually_gt_atTop (Real.iteratedExp (k + 1) 0)] with n hnL hn1 hnx
    refine ⟨?_, hn1⟩
    have hnx_k : Real.iteratedExp k 0 < (n : ℝ) :=
      (Real.iteratedExp_lt_iteratedExp_succ k 0).trans hnx
    have hlog_pos : 0 < Real.iteratedLog (k + 1) n :=
      Real.iteratedLog_pos_of_iteratedExp_lt le_rfl hnx
    have hwk_pos : 0 < Real.iteratedLog k n :=
      Real.iteratedLog_pos_of_iteratedExp_lt le_rfl hnx_k
    have hprod_pos : 0 < iterLogProd k n := iterLogProd_pos k hnx_k
    have ha_pos : 0 < a n := isPosSeq_iff.mp ha n hn1
    have hL' : (1 + δ) * Real.iteratedLog (k + 1) n ≤ Real.log (1 / (a n * iterLogProd k n)) := by
      simpa only [logTestExpr_apply, le_div_iff₀ hlog_pos] using hnL
    have hexp := Real.exp_le_exp.mpr hL'
    rw [Real.exp_log (div_pos one_pos (mul_pos ha_pos hprod_pos)), Real.iteratedLog_succ,
      mul_comm (1 + δ), ← Real.rpow_def_of_pos hwk_pos (1 + δ)] at hexp
    have hden_pos : 0 < iterLogProd k n * (Real.iteratedLog k n) ^ (1 + δ) :=
      mul_pos hprod_pos (Real.rpow_pos_of_pos hwk_pos (1 + δ))
    rw [le_div_iff₀ (mul_pos ha_pos hprod_pos)] at hexp
    change a n ≤ 1 / (iterLogProd k n * (Real.iteratedLog k n) ^ (1 + δ))
    rw [le_div_iff₀ hden_pos]
    nlinarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  rw [← _root_.summable_nat_add_iff N]
  refine (hb_sum.comp_injective (add_left_injective N)).of_nonneg_of_le
    (fun m ↦ (isPosSeq_iff.mp ha (m + N) (hN (m + N) (Nat.le_add_left N m)).2).le)
    (fun m ↦ (hN (m + N) (Nat.le_add_left N m)).1)

/-- **Theorem 1(1) (Generalized Logarithmic test, convergence)**: if `a` is positive on `ℕ \ {0}`
and `∃ N, ∀ n > N, 1 + δ ≤ logTestExpr a k n` for some `k : ℕ` and `δ > 0`, then `Summable a`. -/
theorem theorem1_converges {a : ℕ → ℝ} (ha : IsPosSeq a) {k N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hL : ∀ n : ℕ, N < n → 1 + δ ≤ logTestExpr a k n) : Summable a :=
  theorem1_converges_eventually ha hδ (eventually_atTop.mpr ⟨N + 1, fun n hn ↦ hL n hn⟩)

/-- Eventual form of Theorem 1(2): if `a` is positive on `ℕ \ {0}` and eventually
`logTestExpr a k n ≤ 1 - δ` for some `δ > 0`, then `¬ Summable a`. -/
theorem theorem1_diverges_eventually {a : ℕ → ℝ} (ha : IsPosSeq a) {k : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hL : ∀ᶠ n : ℕ in atTop, logTestExpr a k n ≤ 1 - δ) : ¬ Summable a := by
  let b : ℕ → ℝ := fun n ↦ 1 / (iterLogProd k n * (Real.iteratedLog k n) ^ (1 - δ))
  have hb_div : ¬ Summable b := not_summable_iteratedLog_bertrand_of_le_one k (by linarith)
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ n : ℕ in atTop, b n ≤ a n ∧ 0 ≤ b n := by
    filter_upwards [hL, eventually_ge_atTop 1,
      hnat.eventually_gt_atTop (Real.iteratedExp (k + 1) 0)] with n hnL hn1 hnx
    have hnx_k : Real.iteratedExp k 0 < (n : ℝ) :=
      (Real.iteratedExp_lt_iteratedExp_succ k 0).trans hnx
    have hlog_pos : 0 < Real.iteratedLog (k + 1) n :=
      Real.iteratedLog_pos_of_iteratedExp_lt le_rfl hnx
    have hwk_pos : 0 < Real.iteratedLog k n :=
      Real.iteratedLog_pos_of_iteratedExp_lt le_rfl hnx_k
    have hprod_pos : 0 < iterLogProd k n := iterLogProd_pos k hnx_k
    have ha_pos : 0 < a n := isPosSeq_iff.mp ha n hn1
    have hden_pos : 0 < iterLogProd k n * (Real.iteratedLog k n) ^ (1 - δ) :=
      mul_pos hprod_pos (Real.rpow_pos_of_pos hwk_pos (1 - δ))
    refine ⟨?_, (div_pos one_pos hden_pos).le⟩
    have hL' : Real.log (1 / (a n * iterLogProd k n)) ≤ (1 - δ) * Real.iteratedLog (k + 1) n := by
      simpa only [logTestExpr_apply, div_le_iff₀ hlog_pos] using hnL
    have hexp := Real.exp_le_exp.mpr hL'
    rw [Real.exp_log (div_pos one_pos (mul_pos ha_pos hprod_pos)), Real.iteratedLog_succ,
      mul_comm (1 - δ), ← Real.rpow_def_of_pos hwk_pos (1 - δ)] at hexp
    rw [div_le_iff₀ (mul_pos ha_pos hprod_pos)] at hexp
    change 1 / (iterLogProd k n * (Real.iteratedLog k n) ^ (1 - δ)) ≤ a n
    rw [div_le_iff₀ hden_pos]
    nlinarith
  intro hsa
  apply hb_div
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  rw [← _root_.summable_nat_add_iff N]
  exact ((hsa.comp_injective (add_left_injective N)).of_nonneg_of_le
    (fun m ↦ (hN (m + N) (Nat.le_add_left N m)).2)
    (fun m ↦ (hN (m + N) (Nat.le_add_left N m)).1))

/-- **Theorem 1(2) (Generalized Logarithmic test, divergence)**: if `a` is positive on `ℕ \ {0}`
and `∃ N, ∀ n > N, logTestExpr a k n ≤ 1 - δ` for some `k : ℕ` and `δ > 0`, then `¬ Summable a`. -/
theorem theorem1_diverges {a : ℕ → ℝ} (ha : IsPosSeq a) {k N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hL : ∀ n : ℕ, N < n → logTestExpr a k n ≤ 1 - δ) : ¬ Summable a :=
  theorem1_diverges_eventually ha hδ (eventually_atTop.mpr ⟨N + 1, fun n hn ↦ hL n hn⟩)

/-! ### Theorem 2 (Generalized Schlömilch's test) -/

private lemma schlomilch_ratio_ineq_iff {a : ℕ → ℝ} {k n : ℕ} {p : ℝ}
    (ha0 : 0 < a n) (ha1 : 0 < a (n + 1)) (hnx : Real.iteratedExp (k + 1) 0 < (n : ℝ)) :
    (p ≤ schlomilchTestExpr a k n ↔
      (iterLogProd k n * (Real.iteratedLog k n) ^ p)⁻¹ /
        (iterLogProd k (n + 1 : ℕ) * (Real.iteratedLog k (n + 1 : ℕ)) ^ p)⁻¹ ≤
        a n / a (n + 1)) ∧
    (schlomilchTestExpr a k n ≤ p ↔
      a n / a (n + 1) ≤
        (iterLogProd k n * (Real.iteratedLog k n) ^ p)⁻¹ /
          (iterLogProd k (n + 1 : ℕ) * (Real.iteratedLog k (n + 1 : ℕ)) ^ p)⁻¹) := by
  have hnx_k : Real.iteratedExp k 0 < (n : ℝ) :=
    (Real.iteratedExp_lt_iteratedExp_succ k 0).trans hnx
  have hnx1 : Real.iteratedExp (k + 1) 0 < ((n + 1 : ℕ) : ℝ) :=
    hnx.trans (by exact_mod_cast Nat.lt_succ_self n)
  have hnx1_k : Real.iteratedExp k 0 < ((n + 1 : ℕ) : ℝ) :=
    (Real.iteratedExp_lt_iteratedExp_succ k 0).trans hnx1
  have hw0 : 0 < Real.iteratedLog k n := Real.iteratedLog_pos_of_iteratedExp_lt le_rfl hnx_k
  have hw1 : 0 < Real.iteratedLog k (n + 1 : ℕ) :=
    Real.iteratedLog_pos_of_iteratedExp_lt le_rfl hnx1_k
  have hp0 : 0 < iterLogProd k n := iterLogProd_pos k hnx_k
  have hp1 : 0 < iterLogProd k (n + 1 : ℕ) := iterLogProd_pos k hnx1_k
  have hdiff_pos : 0 < Real.iteratedLog (k + 1) (n + 1 : ℕ) - Real.iteratedLog (k + 1) n :=
    sub_pos.mpr
      (Real.strictMonoOn_iteratedLog (k + 1) hnx hnx1 (by exact_mod_cast Nat.lt_succ_self n))
  have harg_pos : 0 < (a n / a (n + 1)) * (iterLogProd k n / iterLogProd k (n + 1 : ℕ)) :=
    mul_pos (div_pos ha0 ha1) (div_pos hp0 hp1)
  have hexp_eq :
      Real.exp (p * (Real.iteratedLog (k + 1) (n + 1 : ℕ) - Real.iteratedLog (k + 1) n)) =
      (Real.iteratedLog k (n + 1 : ℕ) / Real.iteratedLog k n) ^ p := by
    rw [Real.iteratedLog_succ, Real.iteratedLog_succ, ← Real.log_div hw1.ne' hw0.ne',
      mul_comm, ← Real.rpow_def_of_pos (div_pos hw1 hw0) p]
  have hrat_eq :
      (iterLogProd k n * (Real.iteratedLog k n) ^ p)⁻¹ /
        (iterLogProd k (n + 1 : ℕ) * (Real.iteratedLog k (n + 1 : ℕ)) ^ p)⁻¹ =
      (iterLogProd k (n + 1 : ℕ) / iterLogProd k n) *
        (Real.iteratedLog k (n + 1 : ℕ) / Real.iteratedLog k n) ^ p := by
    rw [Real.div_rpow hw1.le hw0.le]
    field_simp [hp0.ne', hp1.ne', (Real.rpow_pos_of_pos hw0 p).ne',
      (Real.rpow_pos_of_pos hw1 p).ne']
  have hprod_rat : 0 < iterLogProd k n / iterLogProd k (n + 1 : ℕ) := div_pos hp0 hp1
  have hinv_eq :
      (iterLogProd k (n + 1 : ℕ) / iterLogProd k n) *
          (Real.iteratedLog k (n + 1 : ℕ) / Real.iteratedLog k n) ^ p =
        (Real.iteratedLog k (n + 1 : ℕ) / Real.iteratedLog k n) ^ p /
          (iterLogProd k n / iterLogProd k (n + 1 : ℕ)) := by
    field_simp [hp0.ne', hp1.ne']
  constructor
  · rw [schlomilchTestExpr_apply, schlomilchLogRatio_apply, le_div_iff₀ hdiff_pos,
      ← Real.exp_le_exp, Real.exp_log harg_pos, hexp_eq, hrat_eq, hinv_eq, div_le_iff₀ hprod_rat]
  · rw [schlomilchTestExpr_apply, schlomilchLogRatio_apply, div_le_iff₀ hdiff_pos,
      ← Real.exp_le_exp, Real.exp_log harg_pos, hexp_eq, hrat_eq, hinv_eq, le_div_iff₀ hprod_rat]

/-- Eventual form of Theorem 2(1): if `a` is positive on `ℕ \ {0}` and eventually
`1 + δ₁ ≤ schlomilchTestExpr a k n` for some `δ₁ > 0`, then `Summable a`. -/
theorem theorem2_converges_eventually {a : ℕ → ℝ} (ha : IsPosSeq a) {k : ℕ} {δ₁ : ℝ}
    (hδ : 0 < δ₁) (hS : ∀ᶠ n : ℕ in atTop, 1 + δ₁ ≤ schlomilchTestExpr a k n) :
    Summable a := by
  let b : ℕ → ℝ := fun n ↦ (iterLogProd k n * (Real.iteratedLog k n) ^ (1 + δ₁))⁻¹
  have hb_sum : Summable b := by
    simpa only [b, one_div] using summable_iteratedLog_bertrand_of_one_lt k hδ
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ n : ℕ in atTop,
      0 < a n ∧ 0 < b n ∧ b n / b (n + 1) ≤ a n / a (n + 1) := by
    filter_upwards [hS, eventually_ge_atTop 1,
      hnat.eventually_gt_atTop (Real.iteratedExp (k + 1) 0)] with n hnS hn1 hnx
    have ha0 : 0 < a n := isPosSeq_iff.mp ha n hn1
    have ha1 : 0 < a (n + 1) := isPosSeq_iff.mp ha (n + 1) (by omega)
    have hnx_k : Real.iteratedExp k 0 < (n : ℝ) :=
      (Real.iteratedExp_lt_iteratedExp_succ k 0).trans hnx
    have hb0 : 0 < b n := inv_pos.mpr (mul_pos (iterLogProd_pos k hnx_k)
      (Real.rpow_pos_of_pos (Real.iteratedLog_pos_of_iteratedExp_lt le_rfl hnx_k) _))
    have hinv_le := (schlomilch_ratio_ineq_iff ha0 ha1 hnx (p := 1 + δ₁)).1.mp hnS
    refine ⟨ha0, hb0, ?_⟩
    simpa only [b] using hinv_le
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  exact summable_of_eventually_div_le_succ (fun n hn ↦ (hN n hn).1) (fun n hn ↦ (hN n hn).2.1)
    hb_sum (fun n hn ↦ (hN n hn).2.2)

/-- **Theorem 2(1) (Generalized Schlömilch's test, convergence)**: if `a` is positive on `ℕ \ {0}`
and `∃ N, ∀ n > N, 1 + δ₁ ≤ schlomilchTestExpr a k n` for some `k : ℕ` and `δ₁ > 0`, then
`Summable a`. -/
theorem theorem2_converges {a : ℕ → ℝ} (ha : IsPosSeq a) {k N : ℕ} {δ₁ : ℝ} (hδ : 0 < δ₁)
    (hS : ∀ n : ℕ, N < n → 1 + δ₁ ≤ schlomilchTestExpr a k n) : Summable a :=
  theorem2_converges_eventually ha hδ (eventually_atTop.mpr ⟨N + 1, fun n hn ↦ hS n hn⟩)

/-- Eventual form of Theorem 2(2): if `a` is positive on `ℕ \ {0}` and eventually
`schlomilchTestExpr a k n ≤ 1 - δ₁` for some `δ₁ > 0`, then `¬ Summable a`. -/
theorem theorem2_diverges_eventually {a : ℕ → ℝ} (ha : IsPosSeq a) {k : ℕ} {δ₁ : ℝ}
    (hδ : 0 < δ₁) (hS : ∀ᶠ n : ℕ in atTop, schlomilchTestExpr a k n ≤ 1 - δ₁) :
    ¬ Summable a := by
  let b : ℕ → ℝ := fun n ↦ (iterLogProd k n * (Real.iteratedLog k n) ^ (1 - δ₁))⁻¹
  have hb_div : ¬ Summable b := by
    simpa only [b, one_div] using not_summable_iteratedLog_bertrand_of_le_one k (by linarith)
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ n : ℕ in atTop,
      0 < a n ∧ 0 < b n ∧ a n / a (n + 1) ≤ b n / b (n + 1) := by
    filter_upwards [hS, eventually_ge_atTop 1,
      hnat.eventually_gt_atTop (Real.iteratedExp (k + 1) 0)] with n hnS hn1 hnx
    have ha0 : 0 < a n := isPosSeq_iff.mp ha n hn1
    have ha1 : 0 < a (n + 1) := isPosSeq_iff.mp ha (n + 1) (by omega)
    have hnx_k : Real.iteratedExp k 0 < (n : ℝ) :=
      (Real.iteratedExp_lt_iteratedExp_succ k 0).trans hnx
    have hb0 : 0 < b n := inv_pos.mpr (mul_pos (iterLogProd_pos k hnx_k)
      (Real.rpow_pos_of_pos (Real.iteratedLog_pos_of_iteratedExp_lt le_rfl hnx_k) _))
    have hinv_le := (schlomilch_ratio_ineq_iff ha0 ha1 hnx (p := 1 - δ₁)).2.mp hnS
    refine ⟨ha0, hb0, ?_⟩
    simpa only [b] using hinv_le
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  exact not_summable_of_eventually_div_ge_succ (fun n hn ↦ (hN n hn).1)
    (fun n hn ↦ (hN n hn).2.1) hb_div (fun n hn ↦ (hN n hn).2.2)

/-- **Theorem 2(2) (Generalized Schlömilch's test, divergence)**: if `a` is positive on `ℕ \ {0}`
and `∃ N, ∀ n > N, schlomilchTestExpr a k n ≤ 1 - δ₁` for some `k : ℕ` and `δ₁ > 0`, then
`¬ Summable a`. -/
theorem theorem2_diverges {a : ℕ → ℝ} (ha : IsPosSeq a) {k N : ℕ} {δ₁ : ℝ} (hδ : 0 < δ₁)
    (hS : ∀ n : ℕ, N < n → schlomilchTestExpr a k n ≤ 1 - δ₁) : ¬ Summable a :=
  theorem2_diverges_eventually ha hδ (eventually_atTop.mpr ⟨N + 1, fun n hn ↦ hS n hn⟩)

/-! ### Theorem 2* (Second version of generalized Schlömilch's test) -/

private lemma schlomilchTestExpr_eq_div (a : ℕ → ℝ) {k n : ℕ}
    (hnx : Real.iteratedExp (k + 1) 0 < (n : ℝ)) :
    0 < (Real.iteratedLog (k + 1) (n + 1 : ℕ) - Real.iteratedLog (k + 1) n) *
        iterLogProd (k + 1) n ∧
      schlomilchTestExpr a k n = schlomilchAltExpr a k n /
        ((Real.iteratedLog (k + 1) (n + 1 : ℕ) - Real.iteratedLog (k + 1) n) *
          iterLogProd (k + 1) n) := by
  have hnx1 : Real.iteratedExp (k + 1) 0 < ((n + 1 : ℕ) : ℝ) :=
    hnx.trans (by exact_mod_cast Nat.lt_succ_self n)
  have hdiff_pos : 0 < Real.iteratedLog (k + 1) (n + 1 : ℕ) - Real.iteratedLog (k + 1) n :=
    sub_pos.mpr
      (Real.strictMonoOn_iteratedLog (k + 1) hnx hnx1 (by exact_mod_cast Nat.lt_succ_self n))
  have hprod_pos : 0 < iterLogProd (k + 1) n := iterLogProd_pos (k + 1) hnx
  refine ⟨mul_pos hdiff_pos hprod_pos, ?_⟩
  simp only [schlomilchTestExpr_apply, schlomilchAltExpr_apply]
  field_simp [hprod_pos.ne']

/-- Eventual form of Theorem 2*(1): if `a` is positive on `ℕ \ {0}` and eventually
`1 + δ₂ ≤ schlomilchAltExpr a k n` for some `δ₂ > 0`, then `Summable a`. -/
theorem theorem2Star_converges_eventually {a : ℕ → ℝ} (ha : IsPosSeq a) {k : ℕ} {δ₂ : ℝ}
    (hδ : 0 < δ₂) (hΩ : ∀ᶠ n : ℕ in atTop, 1 + δ₂ ≤ schlomilchAltExpr a k n) :
    Summable a := by
  let r : ℕ → ℝ := fun n ↦
    (Real.iteratedLog (k + 1) (n + 1 : ℕ) - Real.iteratedLog (k + 1) n) * iterLogProd (k + 1) n
  have hr : Tendsto r atTop (𝓝 1) := tendsto_iteratedLog_sub_mul_iterLogProd_id k
  have hdiv : Tendsto (fun n ↦ (1 + δ₂) / r n) atTop (𝓝 (1 + δ₂)) := by
    have h := (tendsto_const_nhds (x := 1 + δ₂)).div hr one_ne_zero
    rw [div_one] at h
    exact h.congr fun _ ↦ rfl
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine theorem2_converges_eventually ha (k := k) (half_pos hδ) ?_
  filter_upwards [hΩ, hdiv.eventually (Ici_mem_nhds (a := 1 + δ₂ / 2) (by linarith)),
    hnat.eventually_gt_atTop (Real.iteratedExp (k + 1) 0)] with n hnΩ hdiv_n hnx
  obtain ⟨hr_pos, heq⟩ := schlomilchTestExpr_eq_div a hnx
  rw [heq]
  exact hdiv_n.trans (div_le_div_of_nonneg_right hnΩ hr_pos.le)

/-- **Theorem 2*(1) (Second generalized Schlömilch test, convergence)**: if `a` is positive on
`ℕ \ {0}` and `∃ N, ∀ n > N, 1 + δ₂ ≤ schlomilchAltExpr a k n` for some `k : ℕ` and `δ₂ > 0`,
then `Summable a`. -/
theorem theorem2Star_converges {a : ℕ → ℝ} (ha : IsPosSeq a) {k N : ℕ} {δ₂ : ℝ} (hδ : 0 < δ₂)
    (hΩ : ∀ n : ℕ, N < n → 1 + δ₂ ≤ schlomilchAltExpr a k n) : Summable a :=
  theorem2Star_converges_eventually ha hδ (eventually_atTop.mpr ⟨N + 1, fun n hn ↦ hΩ n hn⟩)

/-- Eventual form of Theorem 2*(2): if `a` is positive on `ℕ \ {0}` and eventually
`schlomilchAltExpr a k n ≤ 1 - δ₂` for some `δ₂ > 0`, then `¬ Summable a`. -/
theorem theorem2Star_diverges_eventually {a : ℕ → ℝ} (ha : IsPosSeq a) {k : ℕ} {δ₂ : ℝ}
    (hδ : 0 < δ₂) (hΩ : ∀ᶠ n : ℕ in atTop, schlomilchAltExpr a k n ≤ 1 - δ₂) :
    ¬ Summable a := by
  let r : ℕ → ℝ := fun n ↦
    (Real.iteratedLog (k + 1) (n + 1 : ℕ) - Real.iteratedLog (k + 1) n) * iterLogProd (k + 1) n
  have hr : Tendsto r atTop (𝓝 1) := tendsto_iteratedLog_sub_mul_iterLogProd_id k
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  rcases le_or_gt (1 - δ₂) 0 with hle0 | hgt0
  · refine theorem2_diverges_eventually ha (k := k) (by norm_num : (0 : ℝ) < 1 / 2) ?_
    filter_upwards [hΩ, hnat.eventually_gt_atTop (Real.iteratedExp (k + 1) 0)] with n hnΩ hnx
    obtain ⟨hr_pos, heq⟩ := schlomilchTestExpr_eq_div a hnx
    rw [heq]
    have hneg : schlomilchAltExpr a k n / r n ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (hnΩ.trans hle0) hr_pos.le
    linarith
  · have hdiv : Tendsto (fun n ↦ (1 - δ₂) / r n) atTop (𝓝 (1 - δ₂)) := by
      have h := (tendsto_const_nhds (x := 1 - δ₂)).div hr one_ne_zero
      rw [div_one] at h
      exact h.congr fun _ ↦ rfl
    have hlt : 1 - δ₂ < 1 - δ₂ / 2 := by linarith
    refine theorem2_diverges_eventually ha (k := k) (half_pos hδ) ?_
    filter_upwards [hΩ, hdiv.eventually (Iic_mem_nhds hlt),
      hnat.eventually_gt_atTop (Real.iteratedExp (k + 1) 0)] with n hnΩ hdiv_n hnx
    obtain ⟨hr_pos, heq⟩ := schlomilchTestExpr_eq_div a hnx
    rw [heq]
    exact (div_le_div_of_nonneg_right hnΩ hr_pos.le).trans hdiv_n

/-- **Theorem 2*(2) (Second generalized Schlömilch test, divergence)**: if `a` is positive on
`ℕ \ {0}` and `∃ N, ∀ n > N, schlomilchAltExpr a k n ≤ 1 - δ₂` for some `k : ℕ` and `δ₂ > 0`,
then `¬ Summable a`. -/
theorem theorem2Star_diverges {a : ℕ → ℝ} (ha : IsPosSeq a) {k N : ℕ} {δ₂ : ℝ} (hδ : 0 < δ₂)
    (hΩ : ∀ n : ℕ, N < n → schlomilchAltExpr a k n ≤ 1 - δ₂) : ¬ Summable a :=
  theorem2Star_diverges_eventually ha hδ (eventually_atTop.mpr ⟨N + 1, fun n hn ↦ hΩ n hn⟩)

end Papers.arxiv_2502_15753
