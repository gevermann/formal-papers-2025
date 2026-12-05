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

public import Papers.arxiv_2502_15753.IteratedLogSeries

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Ratio Comparisons, Asymptotic Log-Differences, and Jamet Bridges (`arXiv:2502.15753`)

Reusable ratio-comparison tests, asymptotic step-difference equivalences for iterated logarithms,
and logarithmic squeeze bridges connecting Jamet-type and modification inequalities to the
generalized logarithmic and Schlömilch tests.

## Main declarations

* `Papers.arxiv_2502_15753.summable_of_eventually_div_le_succ`,
  `Papers.arxiv_2502_15753.not_summable_of_eventually_div_ge_succ`: consecutive-ratio
  comparison criteria for eventually positive sequences.
* `Papers.arxiv_2502_15753.tendsto_iteratedLog_sub_mul_iterLogProd_div`,
  `Papers.arxiv_2502_15753.tendsto_iteratedLog_sub_mul_iterLogProd_id`: asymptotic difference
  equivalence $(\lambda_{k+2}(\psi(n+1)) - \lambda_{k+2}(\psi(n))) \approx (\psi(n+1) -
  \psi(n)) / \prod_{i=0}^{k+1} \lambda_i(\psi(n))$.
* `Papers.arxiv_2502_15753.eventually_one_add_le_log_inv_div_of_limit`,
  `Papers.arxiv_2502_15753.eventually_one_add_le_log_inv_div_of_atTop`,
  `Papers.arxiv_2502_15753.eventually_log_inv_div_le_one_sub_of_lt_zero`,
  `Papers.arxiv_2502_15753.eventually_log_inv_div_le_one_sub_of_limit`: unified logarithmic
  comparison bridges for Jamet-type and modification convergence/divergence tests.

## Source correspondence

* `aaaa.tex` (`arXiv:2502.15753v1`, Sections 1–2 comparison steps
  and asymptotic equivalences in `Theorem 2*`, `Remark 1`, `Theorem 7*`, and `Remark 2`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset Set
open scoped Topology

namespace Papers.arxiv_2502_15753

/-! ### Consecutive-ratio comparison criteria -/

/-- If `a` and `b` are eventually positive, `Summable b`, and eventually
`b n / b (n + 1) ≤ a n / a (n + 1)`, then `Summable a`. -/
theorem summable_of_eventually_div_le_succ {a b : ℕ → ℝ} {N : ℕ}
    (ha : ∀ n ≥ N, 0 < a n) (hb : ∀ n ≥ N, 0 < b n) (hsb : Summable b)
    (hdiv : ∀ n ≥ N, b n / b (n + 1) ≤ a n / a (n + 1)) : Summable a := by
  have hmono : ∀ n ≥ N, a n / b n ≤ a N / b N := by
    intro n hn
    induction hn with
    | refl => exact le_rfl
    | @step m hm ih =>
      have h1 : a (m + 1) / b (m + 1) ≤ a m / b m := by
        have hdm := hdiv m (Nat.le_of_lt_succ (Nat.lt_succ_of_le hm))
        have ham : 0 < a m := ha m hm
        have ham1 : 0 < a (m + 1) := ha (m + 1) (Nat.le_trans hm (Nat.le_succ m))
        have hbm : 0 < b m := hb m hm
        have hbm1 : 0 < b (m + 1) := hb (m + 1) (Nat.le_trans hm (Nat.le_succ m))
        rw [div_le_div_iff₀ hbm1 ham1] at hdm
        rw [div_le_div_iff₀ hbm1 hbm]
        nlinarith
      exact h1.trans ih
  rw [← _root_.summable_nat_add_iff N]
  refine ((hsb.comp_injective (add_left_injective N)).mul_left (a N / b N)).of_nonneg_of_le
    (fun m ↦ (ha (m + N) (Nat.le_add_left N m)).le) fun m ↦ ?_
  have hle := hmono (m + N) (Nat.le_add_left N m)
  rw [div_le_iff₀ (hb (m + N) (Nat.le_add_left N m))] at hle
  simpa [mul_comm] using hle

/-- If `a` and `b` are eventually positive, `¬ Summable b`, and eventually
`a n / a (n + 1) ≤ b n / b (n + 1)`, then `¬ Summable a`. -/
theorem not_summable_of_eventually_div_ge_succ {a b : ℕ → ℝ} {N : ℕ}
    (ha : ∀ n ≥ N, 0 < a n) (hb : ∀ n ≥ N, 0 < b n) (hnb : ¬ Summable b)
    (hdiv : ∀ n ≥ N, a n / a (n + 1) ≤ b n / b (n + 1)) : ¬ Summable a := by
  intro hsa
  exact hnb (summable_of_eventually_div_le_succ hb ha hsa hdiv)

/-! ### Asymptotic difference equivalence for iterated logarithms -/

private lemma tendsto_iteratedLog_div_of_tendsto_div {u v : ℕ → ℝ}
    (huv : ∀ᶠ n in atTop, u n ≤ v n) (hu : Tendsto u atTop atTop)
    (hrat : Tendsto (fun n ↦ u n / v n) atTop (𝓝 1)) (i : ℕ) :
    Tendsto (fun n ↦ Real.iteratedLog i (u n) / Real.iteratedLog i (v n)) atTop (𝓝 1) := by
  induction i with
  | zero => simpa using hrat
  | succ i ih =>
    have hu_top : Tendsto (fun n ↦ Real.iteratedLog i (u n)) atTop atTop :=
      (Real.tendsto_iteratedLog_atTop i).comp hu
    have hvu : Tendsto (fun n ↦ Real.iteratedLog i (v n) / Real.iteratedLog i (u n))
        atTop (𝓝 1) := by
      simpa only [inv_div, inv_one] using ih.inv₀ one_ne_zero
    have hlog_vu :
        Tendsto (fun n ↦ Real.log (Real.iteratedLog i (v n) / Real.iteratedLog i (u n)))
          atTop (𝓝 0) := by
      have h0 : Real.log 1 = 0 := Real.log_one
      simpa only [Function.comp_def, h0] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp hvu
    have hinv_log : Tendsto (fun n ↦ (Real.log (Real.iteratedLog i (u n)))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp hu_top)
    have hden : Tendsto (fun n ↦ 1 + Real.log (Real.iteratedLog i (v n) /
        Real.iteratedLog i (u n)) * (Real.log (Real.iteratedLog i (u n)))⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (hlog_vu.mul hinv_log)
    have hinv : Tendsto (fun n ↦ (1 + Real.log (Real.iteratedLog i (v n) /
        Real.iteratedLog i (u n)) * (Real.log (Real.iteratedLog i (u n)))⁻¹)⁻¹) atTop (𝓝 1) := by
      simpa only [inv_one] using hden.inv₀ one_ne_zero
    refine hinv.congr' ?_
    filter_upwards [huv, hu_top.eventually_gt_atTop (Real.exp 1),
      hu.eventually_gt_atTop (Real.iteratedExp i 0)] with n hn_le hn_gt hn_exp
    have hux_pos : 0 < Real.iteratedLog i (u n) :=
      Real.iteratedLog_pos_of_iteratedExp_lt le_rfl hn_exp
    have huy : Real.iteratedLog i (u n) ≤ Real.iteratedLog i (v n) :=
      Real.monotoneOn_iteratedLog i hn_exp (hn_exp.trans_le hn_le) hn_le
    have hvy_pos : 0 < Real.iteratedLog i (v n) := hux_pos.trans_le huy
    have hlog_u : Real.log (Real.iteratedLog i (u n)) ≠ 0 := by
      have h1 : 1 < Real.iteratedLog i (u n) := by linarith [Real.add_one_lt_exp one_ne_zero]
      exact (Real.log_pos h1).ne'
    have hmul_log :
        Real.log (Real.iteratedLog i (v n)) =
          Real.log (Real.iteratedLog i (u n)) *
            (1 + Real.log (Real.iteratedLog i (v n) / Real.iteratedLog i (u n)) *
              (Real.log (Real.iteratedLog i (u n)))⁻¹) := by
      rw [Real.log_div hvy_pos.ne' hux_pos.ne']
      field_simp [hlog_u]
      ring
    simp only [Real.iteratedLog_succ, hmul_log, mul_inv, div_eq_mul_inv]
    rw [mul_inv_cancel_left₀ hlog_u]

private lemma tendsto_iterLogProd_div_of_tendsto_div {u v : ℕ → ℝ}
    (huv : ∀ᶠ n in atTop, u n ≤ v n) (hu : Tendsto u atTop atTop)
    (hrat : Tendsto (fun n ↦ u n / v n) atTop (𝓝 1)) (k : ℕ) :
    Tendsto (fun n ↦ iterLogProd k (u n) / iterLogProd k (v n)) atTop (𝓝 1) := by
  induction k with
  | zero => simpa only [iterLogProd_zero, div_one] using tendsto_const_nhds
  | succ m ih =>
    have heq : (fun n ↦ iterLogProd (m + 1) (u n) / iterLogProd (m + 1) (v n)) =
        fun n ↦ (iterLogProd m (u n) / iterLogProd m (v n)) *
          (Real.iteratedLog m (u n) / Real.iteratedLog m (v n)) := by
      ext n
      rw [iterLogProd_succ, iterLogProd_succ, mul_div_mul_comm]
    rw [heq]
    simpa only [mul_one] using ih.mul (tendsto_iteratedLog_div_of_tendsto_div huv hu hrat m)

/-- Asymptotic difference equivalence for `λ_{k+2}(ψ(n+1)) - λ_{k+2}(ψ(n))`: whenever `ψ ∈ Φ`
satisfies `ψ(n) / (ψ(n+1) - ψ(n)) → +∞`, we have
`(λ_{k+2}(ψ(n+1)) - λ_{k+2}(ψ(n))) * (∏_{i=0}^{k+1} λ_i(ψ(n)) / (ψ(n+1) - ψ(n))) → 1`. -/
theorem tendsto_iteratedLog_sub_mul_iterLogProd_div {ψ : ℝ → ℝ} (hψ : IsClassPhi ψ) (k : ℕ)
    (hrat : Tendsto (fun n : ℕ ↦ ψ n / (ψ (n + 1) - ψ n)) atTop atTop) :
    Tendsto (fun n : ℕ ↦
      (Real.iteratedLog (k + 1) (ψ (n + 1)) - Real.iteratedLog (k + 1) (ψ n)) *
        (iterLogProd (k + 1) (ψ n) / (ψ (n + 1) - ψ n))) atTop (𝓝 1) := by
  obtain ⟨σ, _, _, hstrict, _, htop⟩ := hψ.exists_tail_deriv
  have hψ_top : Tendsto (fun n : ℕ ↦ ψ n) atTop atTop := htop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ ↦ (ψ (n + 1) - ψ n) / ψ n) atTop (𝓝 0) := by
    simpa only [Function.comp_def, inv_div] using tendsto_inv_atTop_zero.comp hrat
  have hdiv_succ : Tendsto (fun n : ℕ ↦ ψ (n + 1) / ψ n) atTop (𝓝 1) := by
    have h1 := tendsto_const_nhds (x := (1 : ℝ)) |>.add hinv
    simp only [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hψ_top.eventually_gt_atTop 0] with n hn
    field_simp [hn.ne']
    ring
  have hdiv : Tendsto (fun n : ℕ ↦ ψ n / ψ (n + 1)) atTop (𝓝 1) := by
    simpa only [inv_div, inv_one] using hdiv_succ.inv₀ one_ne_zero
  have hσ_ev : ∀ᶠ n : ℕ in atTop, σ ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop σ
  have huv : ∀ᶠ n : ℕ in atTop, ψ n ≤ ψ (n + 1) := by
    filter_upwards [hσ_ev] with n hn
    exact hstrict.monotoneOn hn (hn.trans (by linarith)) (by linarith)
  have hprod_lim := tendsto_iterLogProd_div_of_tendsto_div huv hψ_top hdiv (k + 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hprod_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [hσ_ev, hψ_top.eventually_gt_atTop (Real.iteratedExp (k + 1) 0)] with n hn hxp
    have hlt : ψ n < ψ (n + 1) := hstrict hn (hn.trans (by linarith)) (by linarith)
    have hcont : ContinuousOn (Real.iteratedLog (k + 1)) (Set.Icc (ψ n) (ψ (n + 1))) :=
      (continuousOn_iteratedLog_Ioi (k + 1)).mono fun _ hu ↦ hxp.trans_le hu.1
    have hdiff : ∀ x ∈ Set.Ioo (ψ n) (ψ (n + 1)),
        HasDerivAt (Real.iteratedLog (k + 1)) (iterLogProd (k + 1) x)⁻¹ x :=
      fun x hx ↦ hasDerivAt_iteratedLog_all (k + 1) (hxp.trans hx.1)
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (Real.iteratedLog (k + 1))
      (fun x ↦ (iterLogProd (k + 1) x)⁻¹) hlt hcont hdiff
    have hprod_le : iterLogProd (k + 1) ξ ≤ iterLogProd (k + 1) (ψ (n + 1)) :=
      monotoneOn_iterLogProd (k + 1) (hxp.trans hξ.1) (hxp.trans hlt) hξ.2.le
    have hprod_pos : 0 < iterLogProd (k + 1) ξ := iterLogProd_pos (k + 1) (hxp.trans hξ.1)
    have hprod_n_pos : 0 < iterLogProd (k + 1) (ψ n) := iterLogProd_pos (k + 1) hxp
    have heq :
        (Real.iteratedLog (k + 1) (ψ (n + 1)) - Real.iteratedLog (k + 1) (ψ n)) *
            (iterLogProd (k + 1) (ψ n) / (ψ (n + 1) - ψ n)) =
          ((Real.iteratedLog (k + 1) (ψ (n + 1)) - Real.iteratedLog (k + 1) (ψ n)) /
            (ψ (n + 1) - ψ n)) * iterLogProd (k + 1) (ψ n) := by ring
    rw [heq, ← hslope, inv_mul_eq_div]
    exact div_le_div_of_nonneg_left hprod_n_pos.le hprod_pos hprod_le
  · filter_upwards [hσ_ev, hψ_top.eventually_gt_atTop (Real.iteratedExp (k + 1) 0)] with n hn hxp
    have hlt : ψ n < ψ (n + 1) := hstrict hn (hn.trans (by linarith)) (by linarith)
    have hcont : ContinuousOn (Real.iteratedLog (k + 1)) (Set.Icc (ψ n) (ψ (n + 1))) :=
      (continuousOn_iteratedLog_Ioi (k + 1)).mono fun _ hu ↦ hxp.trans_le hu.1
    have hdiff : ∀ x ∈ Set.Ioo (ψ n) (ψ (n + 1)),
        HasDerivAt (Real.iteratedLog (k + 1)) (iterLogProd (k + 1) x)⁻¹ x :=
      fun x hx ↦ hasDerivAt_iteratedLog_all (k + 1) (hxp.trans hx.1)
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (Real.iteratedLog (k + 1))
      (fun x ↦ (iterLogProd (k + 1) x)⁻¹) hlt hcont hdiff
    have hprod_le : iterLogProd (k + 1) (ψ n) ≤ iterLogProd (k + 1) ξ :=
      monotoneOn_iterLogProd (k + 1) hxp (hxp.trans hξ.1) hξ.1.le
    have hprod_n_pos : 0 < iterLogProd (k + 1) (ψ n) := iterLogProd_pos (k + 1) hxp
    have heq :
        (Real.iteratedLog (k + 1) (ψ (n + 1)) - Real.iteratedLog (k + 1) (ψ n)) *
            (iterLogProd (k + 1) (ψ n) / (ψ (n + 1) - ψ n)) =
          ((Real.iteratedLog (k + 1) (ψ (n + 1)) - Real.iteratedLog (k + 1) (ψ n)) /
            (ψ (n + 1) - ψ n)) * iterLogProd (k + 1) (ψ n) := by ring
    rw [heq, ← hslope, inv_mul_eq_div]
    exact (div_le_one (hprod_n_pos.trans_le hprod_le)).mpr hprod_le

/-- Specialization of `tendsto_iteratedLog_sub_mul_iterLogProd_div` to `ψ = id`. -/
theorem tendsto_iteratedLog_sub_mul_iterLogProd_id (k : ℕ) :
    Tendsto (fun n : ℕ ↦
      (Real.iteratedLog (k + 1) (n + 1 : ℕ) - Real.iteratedLog (k + 1) n) *
        iterLogProd (k + 1) n) atTop (𝓝 1) := by
  have hrat : Tendsto (fun n : ℕ ↦ (id (n : ℝ)) / (id ((n : ℝ) + 1) - id (n : ℝ)))
      atTop atTop := by
    have heq : (fun n : ℕ ↦ (id (n : ℝ)) / (id ((n : ℝ) + 1) - id (n : ℝ))) =
        fun n : ℕ ↦ (n : ℝ) := by
      ext n
      simp only [id_eq, add_sub_cancel_left, div_one]
    rw [heq]
    exact tendsto_natCast_atTop_atTop
  simpa only [id_eq, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, div_one, mul_one] using
    tendsto_iteratedLog_sub_mul_iterLogProd_div isClassPhi_id k hrat

/-! ### Unified logarithmic bridges for Jamet-type and modification tests -/

private lemma eventually_mul_le_log_inv_of_one_sub_rpow_ge {X Z r : ℕ → ℝ} {p : ℝ}
    (hX : ∀ᶠ n in atTop, 0 < X n) (hZ : ∀ᶠ n in atTop, 0 < Z n)
    (hr : ∀ᶠ n in atTop, 0 < r n) (hr0 : Tendsto r atTop (𝓝 0))
    (hineq : ∀ᶠ n in atTop, p ≤ (1 - (X n) ^ (1 / Z n)) / r n) :
    ∀ᶠ n in atTop, p * (Z n * r n) ≤ Real.log (X n)⁻¹ := by
  have hpr : Tendsto (fun n ↦ p * r n) atTop (𝓝 0) := by
    simpa using hr0.const_mul p
  filter_upwards [hX, hZ, hr, hineq, hpr.eventually_lt_const one_pos] with n hnX hnZ hnr hle hlt1
  have hpos_rhs : 0 < 1 - p * r n := sub_pos.mpr hlt1
  have hle' : (X n) ^ (1 / Z n) ≤ 1 - p * r n := by
    rw [le_div_iff₀ hnr] at hle
    linarith
  have hpow_pos : 0 < (X n) ^ (1 / Z n) := Real.rpow_pos_of_pos hnX _
  have hlog_le : Real.log ((X n) ^ (1 / Z n)) ≤ Real.log (1 - p * r n) :=
    Real.log_le_log hpow_pos hle'
  rw [Real.log_rpow hnX] at hlog_le
  have hlog_ub : Real.log (1 - p * r n) ≤ -(p * r n) := by
    have := Real.log_le_sub_one_of_pos hpos_rhs
    linarith
  have h1 : (1 / Z n) * Real.log (X n) ≤ -(p * r n) := hlog_le.trans hlog_ub
  have h2 : p * r n ≤ -(1 / Z n) * Real.log (X n) := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 hnZ.le
  rw [Real.log_inv]
  have h4 : Z n * (-(1 / Z n) * Real.log (X n)) = -Real.log (X n) := by
    field_simp [hnZ.ne']
  linarith

/-- Convergence bridge when `Z n * r n / D n → q` with `p > 1 / q` (`q > 0`): yields `∃ δ > 0`
such that eventually `1 + δ ≤ Real.log (X n)⁻¹ / D n`. -/
theorem eventually_one_add_le_log_inv_div_of_limit {X Z r D : ℕ → ℝ} {p q : ℝ}
    (hq : 0 < q) (hpq : 1 / q < p) (hX : ∀ᶠ n in atTop, 0 < X n) (hZ : ∀ᶠ n in atTop, 0 < Z n)
    (hr : ∀ᶠ n in atTop, 0 < r n) (hD : ∀ᶠ n in atTop, 0 < D n)
    (hr0 : Tendsto r atTop (𝓝 0)) (hlim : Tendsto (fun n ↦ Z n * r n / D n) atTop (𝓝 q))
    (hineq : ∀ᶠ n in atTop, p ≤ (1 - (X n) ^ (1 / Z n)) / r n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, 1 + δ ≤ Real.log (X n)⁻¹ / D n := by
  have hpq_gt : 1 < p * q := (div_lt_iff₀ hq).mp hpq |>.trans_eq (by ring)
  let δ : ℝ := (p * q - 1) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  refine ⟨δ, hδ, ?_⟩
  have hbase := eventually_mul_le_log_inv_of_one_sub_rpow_ge hX hZ hr hr0 hineq
  have hplim : Tendsto (fun n ↦ p * (Z n * r n / D n)) atTop (𝓝 (p * q)) := hlim.const_mul p
  have hlt : 1 + δ < p * q := by
    change 1 + (p * q - 1) / 2 < p * q
    linarith
  have hev_p := hplim.eventually (Ici_mem_nhds hlt)
  filter_upwards [hbase, hD, hev_p] with n hn_base hnD hn_p
  have hdiv : p * (Z n * r n / D n) ≤ Real.log (X n)⁻¹ / D n := by
    have h := div_le_div_of_nonneg_right hn_base hnD.le
    simpa only [mul_div_assoc] using h
  exact hn_p.trans hdiv

/-- Convergence bridge when `Z n * r n / D n → +∞` and `0 < p`: yields `∃ δ > 0` such that
eventually `1 + δ ≤ Real.log (X n)⁻¹ / D n`. -/
theorem eventually_one_add_le_log_inv_div_of_atTop {X Z r D : ℕ → ℝ} {p : ℝ}
    (hp : 0 < p) (hX : ∀ᶠ n in atTop, 0 < X n) (hZ : ∀ᶠ n in atTop, 0 < Z n)
    (hr : ∀ᶠ n in atTop, 0 < r n) (hD : ∀ᶠ n in atTop, 0 < D n)
    (hr0 : Tendsto r atTop (𝓝 0)) (hlim : Tendsto (fun n ↦ Z n * r n / D n) atTop atTop)
    (hineq : ∀ᶠ n in atTop, p ≤ (1 - (X n) ^ (1 / Z n)) / r n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, 1 + δ ≤ Real.log (X n)⁻¹ / D n := by
  refine ⟨1, one_pos, ?_⟩
  have hbase := eventually_mul_le_log_inv_of_one_sub_rpow_ge hX hZ hr hr0 hineq
  have hplim : Tendsto (fun n ↦ p * (Z n * r n / D n)) atTop atTop := hlim.const_mul_atTop hp
  filter_upwards [hbase, hD, hplim.eventually_ge_atTop 2] with n hn_base hnD hn_p
  have hdiv : p * (Z n * r n / D n) ≤ Real.log (X n)⁻¹ / D n := by
    have h := div_le_div_of_nonneg_right hn_base hnD.le
    simpa only [mul_div_assoc] using h
  linarith

/-- Divergence bridge when `(1 - X n ^ (1 / Z n)) / r n ≤ 0`: yields `∃ δ > 0` such that
eventually `Real.log (X n)⁻¹ / D n ≤ 1 - δ`. -/
theorem eventually_log_inv_div_le_one_sub_of_lt_zero {X Z r D : ℕ → ℝ}
    (hX : ∀ᶠ n in atTop, 0 < X n) (hZ : ∀ᶠ n in atTop, 0 < Z n)
    (hr : ∀ᶠ n in atTop, 0 < r n) (hD : ∀ᶠ n in atTop, 0 < D n)
    (hineq : ∀ᶠ n in atTop, (1 - (X n) ^ (1 / Z n)) / r n ≤ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, Real.log (X n)⁻¹ / D n ≤ 1 - δ := by
  refine ⟨1 / 2, by norm_num, ?_⟩
  filter_upwards [hX, hZ, hr, hD, hineq] with n hnX hnZ hnr hnD hle
  have hpow : 1 ≤ (X n) ^ (1 / Z n) := by
    have h1 := div_nonpos_iff.mp hle
    rcases h1 with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith
  have hlog : 0 ≤ Real.log (X n) := by
    have h0 := Real.log_nonneg hpow
    rw [Real.log_rpow hnX] at h0
    exact (mul_nonneg_iff_of_pos_left (one_div_pos.mpr hnZ)).mp h0
  rw [Real.log_inv]
  have hneg : -Real.log (X n) / D n ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlog) hnD.le
  linarith

/-- Divergence bridge when `Z n * r n / D n → q` (`0 ≤ q`) with `p * q < 1`: yields `∃ δ > 0`
such that eventually `Real.log (X n)⁻¹ / D n ≤ 1 - δ`. -/
theorem eventually_log_inv_div_le_one_sub_of_limit {X Z r D : ℕ → ℝ} {p q : ℝ}
    (hpq : p * q < 1) (hX : ∀ᶠ n in atTop, 0 < X n) (hZ : ∀ᶠ n in atTop, 0 < Z n)
    (hr : ∀ᶠ n in atTop, 0 < r n) (hD : ∀ᶠ n in atTop, 0 < D n)
    (hr0 : Tendsto r atTop (𝓝 0)) (hlim : Tendsto (fun n ↦ Z n * r n / D n) atTop (𝓝 q))
    (hineq : ∀ᶠ n in atTop, (1 - (X n) ^ (1 / Z n)) / r n ≤ p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, Real.log (X n)⁻¹ / D n ≤ 1 - δ := by
  rcases le_or_gt p 0 with hp0 | hp0
  · refine eventually_log_inv_div_le_one_sub_of_lt_zero hX hZ hr hD ?_
    filter_upwards [hineq] with n hn
    exact hn.trans hp0
  · let δ : ℝ := (1 - p * q) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    refine ⟨δ, hδ, ?_⟩
    have hpr : Tendsto (fun n ↦ 1 - p * r n) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (hr0.const_mul p)
    have hpr_inv : Tendsto (fun n ↦ (1 - p * r n)⁻¹) atTop (𝓝 1) := by
      simpa only [inv_one] using hpr.inv₀ one_ne_zero
    have hprod :
        Tendsto (fun n ↦ (1 - p * r n)⁻¹ * (p * (Z n * r n / D n))) atTop (𝓝 (p * q)) := by
      simpa only [one_mul] using hpr_inv.mul (hlim.const_mul p)
    have hlt : p * q < 1 - δ := by
      change p * q < 1 - (1 - p * q) / 2
      linarith
    have hev_ub := hprod.eventually (Iic_mem_nhds hlt)
    have hev_pos := hpr.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    filter_upwards [hX, hZ, hr, hD, hineq, hev_pos, hev_ub] with
      n hnX hnZ hnr hnD hle hpos_one_sub hub
    have hpos_rhs : 0 < 1 - p * r n := by linarith
    have hle' : 1 - p * r n ≤ (X n) ^ (1 / Z n) := by
      rw [div_le_iff₀ hnr] at hle
      linarith
    have hlog_ge : Real.log (1 - p * r n) ≤ (1 / Z n) * Real.log (X n) := by
      have := Real.log_le_log hpos_rhs hle'
      rwa [Real.log_rpow hnX] at this
    have hlog_inv_ub : -Real.log (1 - p * r n) ≤ p * r n / (1 - p * r n) := by
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos_rhs)
      rw [Real.log_inv] at h1
      have h2 : (1 - p * r n)⁻¹ - 1 = p * r n / (1 - p * r n) := by
        field_simp [hpos_rhs.ne']
        ring
      linarith
    have hneg_log : -Real.log (X n) ≤ Z n * (p * r n / (1 - p * r n)) := by
      have h1 : -(1 / Z n) * Real.log (X n) ≤ -Real.log (1 - p * r n) := by linarith
      have h2 := mul_le_mul_of_nonneg_left (h1.trans hlog_inv_ub) hnZ.le
      have h3 : Z n * (-(1 / Z n) * Real.log (X n)) = -Real.log (X n) := by
        field_simp [hnZ.ne']
      linarith
    have hdiv : Real.log (X n)⁻¹ / D n ≤ (1 - p * r n)⁻¹ * (p * (Z n * r n / D n)) := by
      rw [Real.log_inv]
      have h1 := div_le_div_of_nonneg_right hneg_log hnD.le
      refine h1.trans_eq ?_
      ring
    exact hdiv.trans hub

end Papers.arxiv_2502_15753
