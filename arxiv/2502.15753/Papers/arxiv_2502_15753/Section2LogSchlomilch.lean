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
# Section 2: Weighted Generalized Logarithmic and Schlömilch Tests (`arXiv:2502.15753`)

Formalizes the repaired weighted Section 2 tests (`Theorem 6`, `Theorem 7`, `Theorem 7*`) of
`arXiv:2502.15753v1` using the class `IsClassPhi ψ` equipped with the missing discrete
derivative-to-increment regularity conditions `HasPhiUpperDeriv ψ` (for convergence) and
`HasPhiLowerDeriv ψ` (for divergence).

## Main declarations

* `Papers.arxiv_2502_15753.phiLogTestExpr`, `Papers.arxiv_2502_15753.phiSchlomilchLogRatio`,
  `Papers.arxiv_2502_15753.phiSchlomilchTestExpr`,
  `Papers.arxiv_2502_15753.phiSchlomilchAltExpr`: the weighted test expressions
  $L_{k,n;\psi}$, $S_{k,n;\psi}$, and $\Omega_{k,n;\psi}$.
* `Papers.arxiv_2502_15753.theorem6_converges`, `Papers.arxiv_2502_15753.theorem6_diverges`,
  `Papers.arxiv_2502_15753.theorem6_converges_eventually`,
  `Papers.arxiv_2502_15753.theorem6_diverges_eventually`.
* `Papers.arxiv_2502_15753.theorem7_converges`, `Papers.arxiv_2502_15753.theorem7_diverges`,
  `Papers.arxiv_2502_15753.theorem7_converges_eventually`,
  `Papers.arxiv_2502_15753.theorem7_diverges_eventually`.
* `Papers.arxiv_2502_15753.theorem7Star_converges`,
  `Papers.arxiv_2502_15753.theorem7Star_diverges`,
  `Papers.arxiv_2502_15753.theorem7Star_converges_eventually`,
  `Papers.arxiv_2502_15753.theorem7Star_diverges_eventually`.

## Source correspondence

* `aaaa.tex` (`arXiv:2502.15753v1`, Section 2, lines 577–629,
  `\label{eq1d}`–`\label{eq4second11}`).

## Formalization Notes

See `README.md#formalization-notes` for counterexamples showing that `IsClassPhi ψ` alone is
insufficient for `Theorem 6`, `Theorem 7`, and `Theorem 7*`, and why `HasPhiUpperDeriv ψ` /
`HasPhiLowerDeriv ψ` are required.
-/

public section

noncomputable section

open Filter Finset Set
open scoped Topology

namespace Papers.arxiv_2502_15753

/-! ### Weighted test quantities $L_{k,n;\psi}$, $S_{k,n;\psi}$, and $\Omega_{k,n;\psi}$ -/

/-- Weighted generalized logarithmic test expression
`L_{k,n;ψ} = log (ψ'(n) / (a n * ∏_{i=0}^k λ_i(ψ(n)))) / λ_{k+2}(ψ(n))`. -/
def phiLogTestExpr (a : ℕ → ℝ) (ψ : ℝ → ℝ) (k n : ℕ) : ℝ :=
  Real.log (deriv ψ n / (a n * iterLogProd k (ψ n))) / Real.iteratedLog (k + 1) (ψ n)

/-- Definitional expansion of `phiLogTestExpr`. -/
theorem phiLogTestExpr_def (a : ℕ → ℝ) (ψ : ℝ → ℝ) (k : ℕ) :
    phiLogTestExpr a ψ k = fun n : ℕ ↦
      Real.log (deriv ψ n / (a n * iterLogProd k (ψ n))) / Real.iteratedLog (k + 1) (ψ n) := by
  rfl

/-- Pointwise evaluation of `phiLogTestExpr`. -/
@[simp, grind =]
theorem phiLogTestExpr_apply (a : ℕ → ℝ) (ψ : ℝ → ℝ) (k n : ℕ) :
    phiLogTestExpr a ψ k n =
      Real.log (deriv ψ n / (a n * iterLogProd k (ψ n))) / Real.iteratedLog (k + 1) (ψ n) := by
  rfl

/-- Weighted Schlömilch logarithmic ratio
`log ((a n / a (n + 1)) * (ψ'(n + 1) / ψ'(n)) * ∏_{i=0}^k (λ_i(ψ(n)) / λ_i(ψ(n + 1))))`. -/
def phiSchlomilchLogRatio (a : ℕ → ℝ) (ψ : ℝ → ℝ) (k n : ℕ) : ℝ :=
  Real.log ((a n / a (n + 1)) * (deriv ψ (n + 1 : ℕ) / deriv ψ n) *
    (iterLogProd k (ψ n) / iterLogProd k (ψ (n + 1 : ℕ))))

/-- Definitional expansion of `phiSchlomilchLogRatio`. -/
theorem phiSchlomilchLogRatio_def (a : ℕ → ℝ) (ψ : ℝ → ℝ) (k : ℕ) :
    phiSchlomilchLogRatio a ψ k = fun n ↦
      Real.log ((a n / a (n + 1)) * (deriv ψ (n + 1 : ℕ) / deriv ψ n) *
        (iterLogProd k (ψ n) / iterLogProd k (ψ (n + 1 : ℕ)))) := by rfl

/-- Pointwise evaluation of `phiSchlomilchLogRatio`. -/
@[simp, grind =]
theorem phiSchlomilchLogRatio_apply (a : ℕ → ℝ) (ψ : ℝ → ℝ) (k n : ℕ) :
    phiSchlomilchLogRatio a ψ k n =
      Real.log ((a n / a (n + 1)) * (deriv ψ (n + 1 : ℕ) / deriv ψ n) *
        (iterLogProd k (ψ n) / iterLogProd k (ψ (n + 1 : ℕ)))) := by rfl

/-- Weighted generalized Schlömilch test expression
`S_{k,n;ψ} = phiSchlomilchLogRatio a ψ k n / (λ_{k+2}(ψ(n+1)) - λ_{k+2}(ψ(n)))`. -/
def phiSchlomilchTestExpr (a : ℕ → ℝ) (ψ : ℝ → ℝ) (k n : ℕ) : ℝ :=
  phiSchlomilchLogRatio a ψ k n /
    (Real.iteratedLog (k + 1) (ψ (n + 1 : ℕ)) - Real.iteratedLog (k + 1) (ψ n))

/-- Definitional expansion of `phiSchlomilchTestExpr`. -/
theorem phiSchlomilchTestExpr_def (a : ℕ → ℝ) (ψ : ℝ → ℝ) (k : ℕ) :
    phiSchlomilchTestExpr a ψ k = fun n ↦
      phiSchlomilchLogRatio a ψ k n /
        (Real.iteratedLog (k + 1) (ψ (n + 1 : ℕ)) - Real.iteratedLog (k + 1) (ψ n)) := by rfl

/-- Pointwise evaluation of `phiSchlomilchTestExpr`. -/
@[simp, grind =]
theorem phiSchlomilchTestExpr_apply (a : ℕ → ℝ) (ψ : ℝ → ℝ) (k n : ℕ) :
    phiSchlomilchTestExpr a ψ k n =
      phiSchlomilchLogRatio a ψ k n /
        (Real.iteratedLog (k + 1) (ψ (n + 1 : ℕ)) - Real.iteratedLog (k + 1) (ψ n)) := by rfl

/-- Second weighted generalized Schlömilch test expression
`Ω_{k,n;ψ} = phiSchlomilchLogRatio a ψ k n * (∏_{i=0}^{k+1} λ_i(ψ(n))) / (ψ(n+1) - ψ(n))`. -/
def phiSchlomilchAltExpr (a : ℕ → ℝ) (ψ : ℝ → ℝ) (k n : ℕ) : ℝ :=
  phiSchlomilchLogRatio a ψ k n * (iterLogProd (k + 1) (ψ n) / (ψ (n + 1 : ℕ) - ψ n))

/-- Definitional expansion of `phiSchlomilchAltExpr`. -/
theorem phiSchlomilchAltExpr_def (a : ℕ → ℝ) (ψ : ℝ → ℝ) (k : ℕ) :
    phiSchlomilchAltExpr a ψ k = fun n ↦
      phiSchlomilchLogRatio a ψ k n *
        (iterLogProd (k + 1) (ψ n) / (ψ (n + 1 : ℕ) - ψ n)) := by rfl

/-- Pointwise evaluation of `phiSchlomilchAltExpr`. -/
@[simp, grind =]
theorem phiSchlomilchAltExpr_apply (a : ℕ → ℝ) (ψ : ℝ → ℝ) (k n : ℕ) :
    phiSchlomilchAltExpr a ψ k n =
      phiSchlomilchLogRatio a ψ k n *
        (iterLogProd (k + 1) (ψ n) / (ψ (n + 1 : ℕ) - ψ n)) := by rfl

/-! ### Repaired Theorem 6 (Weighted Generalized Logarithmic test) -/

/-- Repaired eventual Theorem 6(1): under `IsClassPhi ψ` and `HasPhiUpperDeriv ψ`, if eventually
`1 + δ₅ ≤ phiLogTestExpr a ψ k n` for some `δ₅ > 0`, then `Summable a`. -/
theorem theorem6_converges_eventually {a : ℕ → ℝ} {ψ : ℝ → ℝ} (ha : IsPosSeq a)
    (hψ : IsClassPhi ψ) (hup : HasPhiUpperDeriv ψ) {k : ℕ} {δ₅ : ℝ} (hδ : 0 < δ₅)
    (hL : ∀ᶠ n : ℕ in atTop, 1 + δ₅ ≤ phiLogTestExpr a ψ k n) : Summable a := by
  let b : ℕ → ℝ := fun n ↦
    deriv ψ n / (iterLogProd k (ψ n) * (Real.iteratedLog k (ψ n)) ^ (1 + δ₅))
  have hb_sum : Summable b := summable_inv_iterLogProd_mul_rpow_of_hasPhiUpperDeriv hψ hup k hδ
  obtain ⟨σ, _, _, _, hderiv, htop⟩ := hψ.exists_tail_deriv
  have hσ_ev : ∀ᶠ n : ℕ in atTop, σ < (n : ℝ) := tendsto_natCast_atTop_atTop.eventually_gt_atTop σ
  have hψ_top : Tendsto (fun n : ℕ ↦ ψ n) atTop atTop := htop.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ n : ℕ in atTop, a n ≤ b n ∧ 1 ≤ n := by
    filter_upwards [hL, eventually_ge_atTop 1, hσ_ev,
      hψ_top.eventually_gt_atTop (Real.iteratedExp (k + 1) 0)] with n hnL hn1 hσn hnx
    refine ⟨?_, hn1⟩
    have hnx_k : Real.iteratedExp k 0 < ψ n :=
      (Real.iteratedExp_lt_iteratedExp_succ k 0).trans hnx
    have hlog_pos : 0 < Real.iteratedLog (k + 1) (ψ n) :=
      Real.iteratedLog_pos_of_iteratedExp_lt le_rfl hnx
    have hwk_pos : 0 < Real.iteratedLog k (ψ n) :=
      Real.iteratedLog_pos_of_iteratedExp_lt le_rfl hnx_k
    have hprod_pos : 0 < iterLogProd k (ψ n) := iterLogProd_pos k hnx_k
    have hd_pos : 0 < deriv ψ n := (hderiv n hσn).2
    have ha_pos : 0 < a n := isPosSeq_iff.mp ha n hn1
    have hL' : (1 + δ₅) * Real.iteratedLog (k + 1) (ψ n) ≤
        Real.log (deriv ψ n / (a n * iterLogProd k (ψ n))) := by
      simpa only [phiLogTestExpr_apply, le_div_iff₀ hlog_pos] using hnL
    have hexp := Real.exp_le_exp.mpr hL'
    rw [Real.exp_log (div_pos hd_pos (mul_pos ha_pos hprod_pos)), Real.iteratedLog_succ,
      mul_comm (1 + δ₅), ← Real.rpow_def_of_pos hwk_pos (1 + δ₅)] at hexp
    have hden_pos : 0 < iterLogProd k (ψ n) * (Real.iteratedLog k (ψ n)) ^ (1 + δ₅) :=
      mul_pos hprod_pos (Real.rpow_pos_of_pos hwk_pos (1 + δ₅))
    rw [le_div_iff₀ (mul_pos ha_pos hprod_pos)] at hexp
    change a n ≤ deriv ψ n / (iterLogProd k (ψ n) * (Real.iteratedLog k (ψ n)) ^ (1 + δ₅))
    rw [le_div_iff₀ hden_pos]
    nlinarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  rw [← _root_.summable_nat_add_iff N]
  refine (hb_sum.comp_injective (add_left_injective N)).of_nonneg_of_le
    (fun m ↦ (isPosSeq_iff.mp ha (m + N) (hN (m + N) (Nat.le_add_left N m)).2).le)
    (fun m ↦ (hN (m + N) (Nat.le_add_left N m)).1)

/-- **Repaired Theorem 6(1)**: under `IsClassPhi ψ` and `HasPhiUpperDeriv ψ`, if
`∃ N, ∀ n > N, 1 + δ₅ ≤ phiLogTestExpr a ψ k n` for some `k : ℕ` and `δ₅ > 0`, then `Summable a`. -/
theorem theorem6_converges {a : ℕ → ℝ} {ψ : ℝ → ℝ} (ha : IsPosSeq a)
    (hψ : IsClassPhi ψ) (hup : HasPhiUpperDeriv ψ) {k N : ℕ} {δ₅ : ℝ} (hδ : 0 < δ₅)
    (hL : ∀ n : ℕ, N < n → 1 + δ₅ ≤ phiLogTestExpr a ψ k n) : Summable a :=
  theorem6_converges_eventually ha hψ hup hδ (eventually_atTop.mpr ⟨N + 1, fun n hn ↦ hL n hn⟩)

/-- Repaired eventual Theorem 6(2): under `IsClassPhi ψ` and `HasPhiLowerDeriv ψ`, if eventually
`phiLogTestExpr a ψ k n ≤ 1 - δ₅` for some `δ₅ > 0`, then `¬ Summable a`. -/
theorem theorem6_diverges_eventually {a : ℕ → ℝ} {ψ : ℝ → ℝ} (ha : IsPosSeq a)
    (hψ : IsClassPhi ψ) (hlow : HasPhiLowerDeriv ψ) {k : ℕ} {δ₅ : ℝ} (hδ : 0 < δ₅)
    (hL : ∀ᶠ n : ℕ in atTop, phiLogTestExpr a ψ k n ≤ 1 - δ₅) : ¬ Summable a := by
  let b : ℕ → ℝ := fun n ↦
    deriv ψ n / (iterLogProd k (ψ n) * (Real.iteratedLog k (ψ n)) ^ (1 - δ₅))
  have hb_div : ¬ Summable b :=
    not_summable_inv_iterLogProd_mul_rpow_of_hasPhiLowerDeriv hψ hlow k (by linarith)
  obtain ⟨σ, _, _, _, hderiv, htop⟩ := hψ.exists_tail_deriv
  have hσ_ev : ∀ᶠ n : ℕ in atTop, σ < (n : ℝ) := tendsto_natCast_atTop_atTop.eventually_gt_atTop σ
  have hψ_top : Tendsto (fun n : ℕ ↦ ψ n) atTop atTop := htop.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ n : ℕ in atTop, b n ≤ a n ∧ 0 ≤ b n := by
    filter_upwards [hL, eventually_ge_atTop 1, hσ_ev,
      hψ_top.eventually_gt_atTop (Real.iteratedExp (k + 1) 0)] with n hnL hn1 hσn hnx
    have hnx_k : Real.iteratedExp k 0 < ψ n :=
      (Real.iteratedExp_lt_iteratedExp_succ k 0).trans hnx
    have hlog_pos : 0 < Real.iteratedLog (k + 1) (ψ n) :=
      Real.iteratedLog_pos_of_iteratedExp_lt le_rfl hnx
    have hwk_pos : 0 < Real.iteratedLog k (ψ n) :=
      Real.iteratedLog_pos_of_iteratedExp_lt le_rfl hnx_k
    have hprod_pos : 0 < iterLogProd k (ψ n) := iterLogProd_pos k hnx_k
    have hd_pos : 0 < deriv ψ n := (hderiv n hσn).2
    have ha_pos : 0 < a n := isPosSeq_iff.mp ha n hn1
    have hden_pos : 0 < iterLogProd k (ψ n) * (Real.iteratedLog k (ψ n)) ^ (1 - δ₅) :=
      mul_pos hprod_pos (Real.rpow_pos_of_pos hwk_pos (1 - δ₅))
    refine ⟨?_, (div_pos hd_pos hden_pos).le⟩
    have hL' : Real.log (deriv ψ n / (a n * iterLogProd k (ψ n))) ≤
        (1 - δ₅) * Real.iteratedLog (k + 1) (ψ n) := by
      simpa only [phiLogTestExpr_apply, div_le_iff₀ hlog_pos] using hnL
    have hexp := Real.exp_le_exp.mpr hL'
    rw [Real.exp_log (div_pos hd_pos (mul_pos ha_pos hprod_pos)), Real.iteratedLog_succ,
      mul_comm (1 - δ₅), ← Real.rpow_def_of_pos hwk_pos (1 - δ₅)] at hexp
    rw [div_le_iff₀ (mul_pos ha_pos hprod_pos)] at hexp
    change deriv ψ n / (iterLogProd k (ψ n) * (Real.iteratedLog k (ψ n)) ^ (1 - δ₅)) ≤ a n
    rw [div_le_iff₀ hden_pos]
    nlinarith
  intro hsa
  apply hb_div
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  rw [← _root_.summable_nat_add_iff N]
  exact ((hsa.comp_injective (add_left_injective N)).of_nonneg_of_le
    (fun m ↦ (hN (m + N) (Nat.le_add_left N m)).2)
    (fun m ↦ (hN (m + N) (Nat.le_add_left N m)).1))

/-- **Repaired Theorem 6(2)**: under `IsClassPhi ψ` and `HasPhiLowerDeriv ψ`, if
`∃ N, ∀ n > N, phiLogTestExpr a ψ k n ≤ 1 - δ₅` for some `k : ℕ` and `δ₅ > 0`, then
`¬ Summable a`. -/
theorem theorem6_diverges {a : ℕ → ℝ} {ψ : ℝ → ℝ} (ha : IsPosSeq a)
    (hψ : IsClassPhi ψ) (hlow : HasPhiLowerDeriv ψ) {k N : ℕ} {δ₅ : ℝ} (hδ : 0 < δ₅)
    (hL : ∀ n : ℕ, N < n → phiLogTestExpr a ψ k n ≤ 1 - δ₅) : ¬ Summable a :=
  theorem6_diverges_eventually ha hψ hlow hδ (eventually_atTop.mpr ⟨N + 1, fun n hn ↦ hL n hn⟩)

/-! ### Repaired Theorem 7 (Weighted Generalized Schlömilch's test) -/

private lemma phiSchlomilch_ratio_ineq_iff {a : ℕ → ℝ} {ψ : ℝ → ℝ} {k n : ℕ} {p : ℝ}
    (ha0 : 0 < a n) (ha1 : 0 < a (n + 1)) (hd0 : 0 < deriv ψ n)
    (hd1 : 0 < deriv ψ (n + 1 : ℕ)) (hinc : ψ n < ψ (n + 1 : ℕ))
    (hnx : Real.iteratedExp (k + 1) 0 < ψ n) :
    (p ≤ phiSchlomilchTestExpr a ψ k n ↔
      (deriv ψ n / (iterLogProd k (ψ n) * (Real.iteratedLog k (ψ n)) ^ p)) /
        (deriv ψ (n + 1 : ℕ) /
          (iterLogProd k (ψ (n + 1 : ℕ)) * (Real.iteratedLog k (ψ (n + 1 : ℕ))) ^ p)) ≤
        a n / a (n + 1)) ∧
    (phiSchlomilchTestExpr a ψ k n ≤ p ↔
      a n / a (n + 1) ≤
        (deriv ψ n / (iterLogProd k (ψ n) * (Real.iteratedLog k (ψ n)) ^ p)) /
          (deriv ψ (n + 1 : ℕ) /
            (iterLogProd k (ψ (n + 1 : ℕ)) * (Real.iteratedLog k (ψ (n + 1 : ℕ))) ^ p))) := by
  have hnx_k : Real.iteratedExp k 0 < ψ n := (Real.iteratedExp_lt_iteratedExp_succ k 0).trans hnx
  have hnx1 : Real.iteratedExp (k + 1) 0 < ψ (n + 1 : ℕ) := hnx.trans hinc
  have hnx1_k : Real.iteratedExp k 0 < ψ (n + 1 : ℕ) :=
    (Real.iteratedExp_lt_iteratedExp_succ k 0).trans hnx1
  have hw0 : 0 < Real.iteratedLog k (ψ n) := Real.iteratedLog_pos_of_iteratedExp_lt le_rfl hnx_k
  have hw1 : 0 < Real.iteratedLog k (ψ (n + 1 : ℕ)) :=
    Real.iteratedLog_pos_of_iteratedExp_lt le_rfl hnx1_k
  have hp0 : 0 < iterLogProd k (ψ n) := iterLogProd_pos k hnx_k
  have hp1 : 0 < iterLogProd k (ψ (n + 1 : ℕ)) := iterLogProd_pos k hnx1_k
  have hdiff_pos :
      0 < Real.iteratedLog (k + 1) (ψ (n + 1 : ℕ)) - Real.iteratedLog (k + 1) (ψ n) :=
    sub_pos.mpr (Real.strictMonoOn_iteratedLog (k + 1) hnx hnx1 hinc)
  have harg_pos : 0 < (a n / a (n + 1)) * (deriv ψ (n + 1 : ℕ) / deriv ψ n) *
      (iterLogProd k (ψ n) / iterLogProd k (ψ (n + 1 : ℕ))) :=
    mul_pos (mul_pos (div_pos ha0 ha1) (div_pos hd1 hd0)) (div_pos hp0 hp1)
  have hexp_eq :
      Real.exp (p * (Real.iteratedLog (k + 1) (ψ (n + 1 : ℕ)) - Real.iteratedLog (k + 1) (ψ n))) =
      (Real.iteratedLog k (ψ (n + 1 : ℕ)) / Real.iteratedLog k (ψ n)) ^ p := by
    rw [Real.iteratedLog_succ, Real.iteratedLog_succ, ← Real.log_div hw1.ne' hw0.ne',
      mul_comm, ← Real.rpow_def_of_pos (div_pos hw1 hw0) p]
  have hrat_eq :
      (deriv ψ n / (iterLogProd k (ψ n) * (Real.iteratedLog k (ψ n)) ^ p)) /
        (deriv ψ (n + 1 : ℕ) /
          (iterLogProd k (ψ (n + 1 : ℕ)) * (Real.iteratedLog k (ψ (n + 1 : ℕ))) ^ p)) =
      (deriv ψ n / deriv ψ (n + 1 : ℕ)) *
        (iterLogProd k (ψ (n + 1 : ℕ)) / iterLogProd k (ψ n)) *
        (Real.iteratedLog k (ψ (n + 1 : ℕ)) / Real.iteratedLog k (ψ n)) ^ p := by
    rw [Real.div_rpow hw1.le hw0.le]
    field_simp [hd0.ne', hd1.ne', hp0.ne', hp1.ne', (Real.rpow_pos_of_pos hw0 p).ne',
      (Real.rpow_pos_of_pos hw1 p).ne']
  have hfactor_pos : 0 < (deriv ψ (n + 1 : ℕ) / deriv ψ n) *
      (iterLogProd k (ψ n) / iterLogProd k (ψ (n + 1 : ℕ))) :=
    mul_pos (div_pos hd1 hd0) (div_pos hp0 hp1)
  have hinv_eq :
      (deriv ψ n / deriv ψ (n + 1 : ℕ)) *
          (iterLogProd k (ψ (n + 1 : ℕ)) / iterLogProd k (ψ n)) *
          (Real.iteratedLog k (ψ (n + 1 : ℕ)) / Real.iteratedLog k (ψ n)) ^ p =
        (Real.iteratedLog k (ψ (n + 1 : ℕ)) / Real.iteratedLog k (ψ n)) ^ p /
          ((deriv ψ (n + 1 : ℕ) / deriv ψ n) *
            (iterLogProd k (ψ n) / iterLogProd k (ψ (n + 1 : ℕ)))) := by
    field_simp [hd0.ne', hd1.ne', hp0.ne', hp1.ne']
  constructor
  · rw [phiSchlomilchTestExpr_apply, phiSchlomilchLogRatio_apply, le_div_iff₀ hdiff_pos,
      ← Real.exp_le_exp, Real.exp_log harg_pos, hexp_eq, hrat_eq, hinv_eq, div_le_iff₀ hfactor_pos]
    rw [mul_assoc (a n / a (n + 1)), mul_comm (a n / a (n + 1))]
  · rw [phiSchlomilchTestExpr_apply, phiSchlomilchLogRatio_apply, div_le_iff₀ hdiff_pos,
      ← Real.exp_le_exp, Real.exp_log harg_pos, hexp_eq, hrat_eq, hinv_eq, le_div_iff₀ hfactor_pos]
    rw [mul_assoc (a n / a (n + 1)), mul_comm (a n / a (n + 1))]

/-- Repaired eventual Theorem 7(1): under `IsClassPhi ψ` and `HasPhiUpperDeriv ψ`, if eventually
`1 + δ₆ ≤ phiSchlomilchTestExpr a ψ k n` for some `δ₆ > 0`, then `Summable a`. -/
theorem theorem7_converges_eventually {a : ℕ → ℝ} {ψ : ℝ → ℝ} (ha : IsPosSeq a)
    (hψ : IsClassPhi ψ) (hup : HasPhiUpperDeriv ψ) {k : ℕ} {δ₆ : ℝ} (hδ : 0 < δ₆)
    (hS : ∀ᶠ n : ℕ in atTop, 1 + δ₆ ≤ phiSchlomilchTestExpr a ψ k n) : Summable a := by
  let b : ℕ → ℝ := fun n ↦
    deriv ψ n / (iterLogProd k (ψ n) * (Real.iteratedLog k (ψ n)) ^ (1 + δ₆))
  have hb_sum : Summable b := summable_inv_iterLogProd_mul_rpow_of_hasPhiUpperDeriv hψ hup k hδ
  obtain ⟨σ, _, _, hstrict, hderiv, htop⟩ := hψ.exists_tail_deriv
  have hσ_ev : ∀ᶠ n : ℕ in atTop, σ < (n : ℝ) := tendsto_natCast_atTop_atTop.eventually_gt_atTop σ
  have hψ_top : Tendsto (fun n : ℕ ↦ ψ n) atTop atTop := htop.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ n : ℕ in atTop,
      0 < a n ∧ 0 < b n ∧ b n / b (n + 1) ≤ a n / a (n + 1) := by
    filter_upwards [hS, eventually_ge_atTop 1, hσ_ev,
      hψ_top.eventually_gt_atTop (Real.iteratedExp (k + 1) 0)] with n hnS hn1 hσn hnx
    have ha0 : 0 < a n := isPosSeq_iff.mp ha n hn1
    have ha1 : 0 < a (n + 1) := isPosSeq_iff.mp ha (n + 1) (by omega)
    have hd0 : 0 < deriv ψ n := (hderiv n hσn).2
    have hσn1 : σ < ((n + 1 : ℕ) : ℝ) := hσn.trans (by exact_mod_cast Nat.lt_succ_self n)
    have hd1 : 0 < deriv ψ (n + 1 : ℕ) := (hderiv (n + 1 : ℕ) hσn1).2
    have hinc : ψ n < ψ (n + 1 : ℕ) :=
      hstrict hσn.le hσn1.le (by exact_mod_cast Nat.lt_succ_self n)
    have hnx_k : Real.iteratedExp k 0 < ψ n := (Real.iteratedExp_lt_iteratedExp_succ k 0).trans hnx
    have hb0 : 0 < b n := div_pos hd0 (mul_pos (iterLogProd_pos k hnx_k)
      (Real.rpow_pos_of_pos (Real.iteratedLog_pos_of_iteratedExp_lt le_rfl hnx_k) _))
    have hinv_le :=
      (phiSchlomilch_ratio_ineq_iff ha0 ha1 hd0 hd1 hinc hnx (p := 1 + δ₆)).1.mp hnS
    refine ⟨ha0, hb0, ?_⟩
    simpa only [b, Nat.cast_add, Nat.cast_one] using hinv_le
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  exact summable_of_eventually_div_le_succ (fun n hn ↦ (hN n hn).1) (fun n hn ↦ (hN n hn).2.1)
    hb_sum (fun n hn ↦ (hN n hn).2.2)

/-- **Repaired Theorem 7(1)**: under `IsClassPhi ψ` and `HasPhiUpperDeriv ψ`, if
`∃ N, ∀ n > N, 1 + δ₆ ≤ phiSchlomilchTestExpr a ψ k n` for some `k : ℕ` and `δ₆ > 0`, then
`Summable a`. -/
theorem theorem7_converges {a : ℕ → ℝ} {ψ : ℝ → ℝ} (ha : IsPosSeq a)
    (hψ : IsClassPhi ψ) (hup : HasPhiUpperDeriv ψ) {k N : ℕ} {δ₆ : ℝ} (hδ : 0 < δ₆)
    (hS : ∀ n : ℕ, N < n → 1 + δ₆ ≤ phiSchlomilchTestExpr a ψ k n) : Summable a :=
  theorem7_converges_eventually ha hψ hup hδ (eventually_atTop.mpr ⟨N + 1, fun n hn ↦ hS n hn⟩)

/-- Repaired eventual Theorem 7(2): under `IsClassPhi ψ` and `HasPhiLowerDeriv ψ`, if eventually
`phiSchlomilchTestExpr a ψ k n ≤ 1 - δ₆` for some `δ₆ > 0`, then `¬ Summable a`. -/
theorem theorem7_diverges_eventually {a : ℕ → ℝ} {ψ : ℝ → ℝ} (ha : IsPosSeq a)
    (hψ : IsClassPhi ψ) (hlow : HasPhiLowerDeriv ψ) {k : ℕ} {δ₆ : ℝ} (hδ : 0 < δ₆)
    (hS : ∀ᶠ n : ℕ in atTop, phiSchlomilchTestExpr a ψ k n ≤ 1 - δ₆) : ¬ Summable a := by
  let b : ℕ → ℝ := fun n ↦
    deriv ψ n / (iterLogProd k (ψ n) * (Real.iteratedLog k (ψ n)) ^ (1 - δ₆))
  have hb_div : ¬ Summable b :=
    not_summable_inv_iterLogProd_mul_rpow_of_hasPhiLowerDeriv hψ hlow k (by linarith)
  obtain ⟨σ, _, _, hstrict, hderiv, htop⟩ := hψ.exists_tail_deriv
  have hσ_ev : ∀ᶠ n : ℕ in atTop, σ < (n : ℝ) := tendsto_natCast_atTop_atTop.eventually_gt_atTop σ
  have hψ_top : Tendsto (fun n : ℕ ↦ ψ n) atTop atTop := htop.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ n : ℕ in atTop,
      0 < a n ∧ 0 < b n ∧ a n / a (n + 1) ≤ b n / b (n + 1) := by
    filter_upwards [hS, eventually_ge_atTop 1, hσ_ev,
      hψ_top.eventually_gt_atTop (Real.iteratedExp (k + 1) 0)] with n hnS hn1 hσn hnx
    have ha0 : 0 < a n := isPosSeq_iff.mp ha n hn1
    have ha1 : 0 < a (n + 1) := isPosSeq_iff.mp ha (n + 1) (by omega)
    have hd0 : 0 < deriv ψ n := (hderiv n hσn).2
    have hσn1 : σ < ((n + 1 : ℕ) : ℝ) := hσn.trans (by exact_mod_cast Nat.lt_succ_self n)
    have hd1 : 0 < deriv ψ (n + 1 : ℕ) := (hderiv (n + 1 : ℕ) hσn1).2
    have hinc : ψ n < ψ (n + 1 : ℕ) :=
      hstrict hσn.le hσn1.le (by exact_mod_cast Nat.lt_succ_self n)
    have hnx_k : Real.iteratedExp k 0 < ψ n := (Real.iteratedExp_lt_iteratedExp_succ k 0).trans hnx
    have hb0 : 0 < b n := div_pos hd0 (mul_pos (iterLogProd_pos k hnx_k)
      (Real.rpow_pos_of_pos (Real.iteratedLog_pos_of_iteratedExp_lt le_rfl hnx_k) _))
    have hinv_le :=
      (phiSchlomilch_ratio_ineq_iff ha0 ha1 hd0 hd1 hinc hnx (p := 1 - δ₆)).2.mp hnS
    refine ⟨ha0, hb0, ?_⟩
    simpa only [b, Nat.cast_add, Nat.cast_one] using hinv_le
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  exact not_summable_of_eventually_div_ge_succ (fun n hn ↦ (hN n hn).1)
    (fun n hn ↦ (hN n hn).2.1) hb_div (fun n hn ↦ (hN n hn).2.2)

/-- **Repaired Theorem 7(2)**: under `IsClassPhi ψ` and `HasPhiLowerDeriv ψ`, if
`∃ N, ∀ n > N, phiSchlomilchTestExpr a ψ k n ≤ 1 - δ₆` for some `k : ℕ` and `δ₆ > 0`, then
`¬ Summable a`. -/
theorem theorem7_diverges {a : ℕ → ℝ} {ψ : ℝ → ℝ} (ha : IsPosSeq a)
    (hψ : IsClassPhi ψ) (hlow : HasPhiLowerDeriv ψ) {k N : ℕ} {δ₆ : ℝ} (hδ : 0 < δ₆)
    (hS : ∀ n : ℕ, N < n → phiSchlomilchTestExpr a ψ k n ≤ 1 - δ₆) : ¬ Summable a :=
  theorem7_diverges_eventually ha hψ hlow hδ (eventually_atTop.mpr ⟨N + 1, fun n hn ↦ hS n hn⟩)

/-! ### Repaired Theorem 7* (Second weighted generalized Schlömilch test) -/

private lemma phiSchlomilchTestExpr_eq_div (a : ℕ → ℝ) {ψ : ℝ → ℝ} {k n : ℕ}
    (hinc : ψ n < ψ (n + 1 : ℕ)) (hnx : Real.iteratedExp (k + 1) 0 < ψ n) :
    0 < (Real.iteratedLog (k + 1) (ψ (n + 1 : ℕ)) - Real.iteratedLog (k + 1) (ψ n)) *
        (iterLogProd (k + 1) (ψ n) / (ψ (n + 1 : ℕ) - ψ n)) ∧
      phiSchlomilchTestExpr a ψ k n = phiSchlomilchAltExpr a ψ k n /
        ((Real.iteratedLog (k + 1) (ψ (n + 1 : ℕ)) - Real.iteratedLog (k + 1) (ψ n)) *
          (iterLogProd (k + 1) (ψ n) / (ψ (n + 1 : ℕ) - ψ n))) := by
  have hnx1 : Real.iteratedExp (k + 1) 0 < ψ (n + 1 : ℕ) := hnx.trans hinc
  have hdiff_log :
      0 < Real.iteratedLog (k + 1) (ψ (n + 1 : ℕ)) - Real.iteratedLog (k + 1) (ψ n) :=
    sub_pos.mpr (Real.strictMonoOn_iteratedLog (k + 1) hnx hnx1 hinc)
  have hdiff_psi : 0 < ψ (n + 1 : ℕ) - ψ n := sub_pos.mpr hinc
  have hprod_pos : 0 < iterLogProd (k + 1) (ψ n) := iterLogProd_pos (k + 1) hnx
  have hrat_pos : 0 < iterLogProd (k + 1) (ψ n) / (ψ (n + 1 : ℕ) - ψ n) :=
    div_pos hprod_pos hdiff_psi
  refine ⟨mul_pos hdiff_log hrat_pos, ?_⟩
  simp only [phiSchlomilchTestExpr_apply, phiSchlomilchAltExpr_apply]
  field_simp [hprod_pos.ne', hdiff_psi.ne']

/-- Repaired eventual Theorem 7*(1): under `IsClassPhi ψ`, `HasPhiUpperDeriv ψ`, and
`ψ n / (ψ (n + 1) - ψ n) → +∞`, if eventually `1 + δ₇ ≤ phiSchlomilchAltExpr a ψ k n` for some
`δ₇ > 0`, then `Summable a`. -/
theorem theorem7Star_converges_eventually {a : ℕ → ℝ} {ψ : ℝ → ℝ} (ha : IsPosSeq a)
    (hψ : IsClassPhi ψ) (hup : HasPhiUpperDeriv ψ)
    (hrat : Tendsto (fun n : ℕ ↦ ψ n / (ψ (n + 1) - ψ n)) atTop atTop)
    {k : ℕ} {δ₇ : ℝ} (hδ : 0 < δ₇)
    (hΩ : ∀ᶠ n : ℕ in atTop, 1 + δ₇ ≤ phiSchlomilchAltExpr a ψ k n) : Summable a := by
  let r : ℕ → ℝ := fun n ↦
    (Real.iteratedLog (k + 1) (ψ (n + 1)) - Real.iteratedLog (k + 1) (ψ n)) *
      (iterLogProd (k + 1) (ψ n) / (ψ (n + 1) - ψ n))
  have hr : Tendsto r atTop (𝓝 1) := tendsto_iteratedLog_sub_mul_iterLogProd_div hψ k hrat
  have hdiv : Tendsto (fun n ↦ (1 + δ₇) / r n) atTop (𝓝 (1 + δ₇)) := by
    have h := (tendsto_const_nhds (x := 1 + δ₇)).div hr one_ne_zero
    rw [div_one] at h
    exact h.congr fun _ ↦ rfl
  obtain ⟨σ, _, _, hstrict, _, htop⟩ := hψ.exists_tail_deriv
  have hσ_ev : ∀ᶠ n : ℕ in atTop, σ < (n : ℝ) := tendsto_natCast_atTop_atTop.eventually_gt_atTop σ
  have hψ_top : Tendsto (fun n : ℕ ↦ ψ n) atTop atTop := htop.comp tendsto_natCast_atTop_atTop
  refine theorem7_converges_eventually ha hψ hup (k := k) (half_pos hδ) ?_
  filter_upwards [hΩ, hdiv.eventually (Ici_mem_nhds (a := 1 + δ₇ / 2) (by linarith)), hσ_ev,
    hψ_top.eventually_gt_atTop (Real.iteratedExp (k + 1) 0)] with n hnΩ hdiv_n hσn hnx
  have hinc : ψ n < ψ (n + 1 : ℕ) :=
    hstrict hσn.le (hσn.le.trans (by exact_mod_cast Nat.le_succ n))
      (by exact_mod_cast Nat.lt_succ_self n)
  obtain ⟨hr_pos, heq⟩ := phiSchlomilchTestExpr_eq_div a hinc hnx
  have hdiv_n' : 1 + δ₇ / 2 ≤ (1 + δ₇) /
      ((Real.iteratedLog (k + 1) (ψ (n + 1 : ℕ)) - Real.iteratedLog (k + 1) (ψ n)) *
        (iterLogProd (k + 1) (ψ n) / (ψ (n + 1 : ℕ) - ψ n))) := by
    simpa only [r, Nat.cast_add, Nat.cast_one] using hdiv_n
  rw [heq]
  exact hdiv_n'.trans (div_le_div_of_nonneg_right hnΩ hr_pos.le)

/-- **Repaired Theorem 7*(1)**: under `IsClassPhi ψ`, `HasPhiUpperDeriv ψ`, and
`ψ n / (ψ (n + 1) - ψ n) → +∞`, if `∃ N, ∀ n > N, 1 + δ₇ ≤ phiSchlomilchAltExpr a ψ k n` for
some `k : ℕ` and `δ₇ > 0`, then `Summable a`. -/
theorem theorem7Star_converges {a : ℕ → ℝ} {ψ : ℝ → ℝ} (ha : IsPosSeq a)
    (hψ : IsClassPhi ψ) (hup : HasPhiUpperDeriv ψ)
    (hrat : Tendsto (fun n : ℕ ↦ ψ n / (ψ (n + 1) - ψ n)) atTop atTop)
    {k N : ℕ} {δ₇ : ℝ} (hδ : 0 < δ₇)
    (hΩ : ∀ n : ℕ, N < n → 1 + δ₇ ≤ phiSchlomilchAltExpr a ψ k n) : Summable a :=
  theorem7Star_converges_eventually ha hψ hup hrat hδ
    (eventually_atTop.mpr ⟨N + 1, fun n hn ↦ hΩ n hn⟩)

/-- Repaired eventual Theorem 7*(2): under `IsClassPhi ψ`, `HasPhiLowerDeriv ψ`, and
`ψ n / (ψ (n + 1) - ψ n) → +∞`, if eventually `phiSchlomilchAltExpr a ψ k n ≤ 1 - δ₇` for some
`δ₇ > 0`, then `¬ Summable a`. -/
theorem theorem7Star_diverges_eventually {a : ℕ → ℝ} {ψ : ℝ → ℝ} (ha : IsPosSeq a)
    (hψ : IsClassPhi ψ) (hlow : HasPhiLowerDeriv ψ)
    (hrat : Tendsto (fun n : ℕ ↦ ψ n / (ψ (n + 1) - ψ n)) atTop atTop)
    {k : ℕ} {δ₇ : ℝ} (hδ : 0 < δ₇)
    (hΩ : ∀ᶠ n : ℕ in atTop, phiSchlomilchAltExpr a ψ k n ≤ 1 - δ₇) : ¬ Summable a := by
  let r : ℕ → ℝ := fun n ↦
    (Real.iteratedLog (k + 1) (ψ (n + 1)) - Real.iteratedLog (k + 1) (ψ n)) *
      (iterLogProd (k + 1) (ψ n) / (ψ (n + 1) - ψ n))
  have hr : Tendsto r atTop (𝓝 1) := tendsto_iteratedLog_sub_mul_iterLogProd_div hψ k hrat
  obtain ⟨σ, _, _, hstrict, _, htop⟩ := hψ.exists_tail_deriv
  have hσ_ev : ∀ᶠ n : ℕ in atTop, σ < (n : ℝ) := tendsto_natCast_atTop_atTop.eventually_gt_atTop σ
  have hψ_top : Tendsto (fun n : ℕ ↦ ψ n) atTop atTop := htop.comp tendsto_natCast_atTop_atTop
  rcases le_or_gt (1 - δ₇) 0 with hle0 | hgt0
  · refine theorem7_diverges_eventually ha hψ hlow (k := k) (by norm_num : (0 : ℝ) < 1 / 2) ?_
    filter_upwards [hΩ, hσ_ev, hψ_top.eventually_gt_atTop (Real.iteratedExp (k + 1) 0)] with
      n hnΩ hσn hnx
    have hinc : ψ n < ψ (n + 1 : ℕ) :=
      hstrict hσn.le (hσn.le.trans (by exact_mod_cast Nat.le_succ n))
        (by exact_mod_cast Nat.lt_succ_self n)
    obtain ⟨hr_pos, heq⟩ := phiSchlomilchTestExpr_eq_div a hinc hnx
    rw [heq]
    have hneg : phiSchlomilchAltExpr a ψ k n /
        ((Real.iteratedLog (k + 1) (ψ (n + 1 : ℕ)) - Real.iteratedLog (k + 1) (ψ n)) *
          (iterLogProd (k + 1) (ψ n) / (ψ (n + 1 : ℕ) - ψ n))) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (hnΩ.trans hle0) hr_pos.le
    linarith
  · have hdiv : Tendsto (fun n ↦ (1 - δ₇) / r n) atTop (𝓝 (1 - δ₇)) := by
      have h := (tendsto_const_nhds (x := 1 - δ₇)).div hr one_ne_zero
      rw [div_one] at h
      exact h.congr fun _ ↦ rfl
    have hlt : 1 - δ₇ < 1 - δ₇ / 2 := by linarith
    refine theorem7_diverges_eventually ha hψ hlow (k := k) (half_pos hδ) ?_
    filter_upwards [hΩ, hdiv.eventually (Iic_mem_nhds hlt), hσ_ev,
      hψ_top.eventually_gt_atTop (Real.iteratedExp (k + 1) 0)] with n hnΩ hdiv_n hσn hnx
    have hinc : ψ n < ψ (n + 1 : ℕ) :=
      hstrict hσn.le (hσn.le.trans (by exact_mod_cast Nat.le_succ n))
        (by exact_mod_cast Nat.lt_succ_self n)
    obtain ⟨hr_pos, heq⟩ := phiSchlomilchTestExpr_eq_div a hinc hnx
    have hdiv_n' : (1 - δ₇) /
        ((Real.iteratedLog (k + 1) (ψ (n + 1 : ℕ)) - Real.iteratedLog (k + 1) (ψ n)) *
          (iterLogProd (k + 1) (ψ n) / (ψ (n + 1 : ℕ) - ψ n))) ≤ 1 - δ₇ / 2 := by
      simpa only [r, Nat.cast_add, Nat.cast_one] using hdiv_n
    rw [heq]
    exact (div_le_div_of_nonneg_right hnΩ hr_pos.le).trans hdiv_n'

/-- **Repaired Theorem 7*(2)**: under `IsClassPhi ψ`, `HasPhiLowerDeriv ψ`, and
`ψ n / (ψ (n + 1) - ψ n) → +∞`, if `∃ N, ∀ n > N, phiSchlomilchAltExpr a ψ k n ≤ 1 - δ₇` for
some `k : ℕ` and `δ₇ > 0`, then `¬ Summable a`. -/
theorem theorem7Star_diverges {a : ℕ → ℝ} {ψ : ℝ → ℝ} (ha : IsPosSeq a)
    (hψ : IsClassPhi ψ) (hlow : HasPhiLowerDeriv ψ)
    (hrat : Tendsto (fun n : ℕ ↦ ψ n / (ψ (n + 1) - ψ n)) atTop atTop)
    {k N : ℕ} {δ₇ : ℝ} (hδ : 0 < δ₇)
    (hΩ : ∀ n : ℕ, N < n → phiSchlomilchAltExpr a ψ k n ≤ 1 - δ₇) : ¬ Summable a :=
  theorem7Star_diverges_eventually ha hψ hlow hrat hδ
    (eventually_atTop.mpr ⟨N + 1, fun n hn ↦ hΩ n hn⟩)

end Papers.arxiv_2502_15753
