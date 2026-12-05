module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahar Hod, "Sisyphus random walks in the
   presence of moving traps", arXiv:2503.08171 (v1), https://arxiv.org/abs/2503.08171. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Papers.arxiv_2503_08171.CharEq
public import Papers.arxiv_2503_08171.DelayRecurrence
public import Papers.arxiv_2503_08171.Model
public import Papers.arxiv_2503_08171.MovingTrapBounds
public import Papers.arxiv_2503_08171.Recurrence
public import Papers.arxiv_2503_08171.SupercriticalRegime

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Subcritical Moving-Trap Regime for Sisyphus Random Walks

This module formalizes the subcritical logarithmic trap regime `0 < a < 1 / log (1 / q)` for both
the discrete Sisyphus random walk and the unfloored continuous-delay recurrence in
`arXiv:2503.08171v1`, under standard Lean axioms.

When the logarithmic trap amplitude `a` is strictly smaller than `hodCritCoeff q`, setting
`η = a * log (1 / q) ∈ (0, 1)` gives `∑_{s ≤ t} q ^ xT(s) ~ t ^ (1 - η)`, while at most
`O(log t)` steps fail to be stationary. Consequently, both `survivalProb q (logFloorTrap a b) t`
and any solution `S` of `IsUnflooredDelaySol q a b` decay at least stretched-exponentially like
`C * exp (-c * t ^ (1 - η))` (`c > 0`), so `t ^ β * S t → 0` for every real exponent `β`,
showing that the critical power-law behavior is not universal across `a`.

## Main declarations

* `survivalProb_le_exp_of_subcritical`: stretched-exponential upper bound on
  `survivalProb q (logFloorTrap a b) t` when `0 < a < hodCritCoeff q`.
* `tendsto_rpow_mul_survivalProb_subcritical`: rapid decay `(t : ℝ) ^ β * survivalProb → 0` for
  every `β : ℝ` in the subcritical regime.
* `unflooredDelaySol_le_exp_of_subcritical`, `tendsto_rpow_mul_unflooredDelaySol_subcritical`:
  stretched-exponential upper bound and rapid decay for every solution of
  `IsUnflooredDelaySol q a b` when `0 < a < hodCritCoeff q`.
* `exists_unflooredDelaySol_subcritical`: existence of a subcritical unfloored delay
  solution exhibiting stretched-exponential decay.

## Source correspondence

* Section 5, Eq. (20) `\label{Eq20}` (subcritical `0 < a < 1 / log (1 / q)` counterexample to
  `a`-universality): `survivalProb_le_exp_of_subcritical`,
  `tendsto_rpow_mul_survivalProb_subcritical`, `tendsto_rpow_mul_unflooredDelaySol_subcritical`,
  `exists_unflooredDelaySol_subcritical`.
-/

public section

namespace Papers.arxiv_2503_08171

open Filter Topology

/-! ### Mean-value p-series lower bound and stretched-exponential tail helper -/

private lemma rpow_succ_sub_le_mul_neg {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) {s : ℕ}
    (hs : 1 ≤ s) :
    ((s + 1 : ℕ) : ℝ) ^ (1 - η) - (s : ℝ) ^ (1 - η) ≤ (1 - η) * (s : ℝ) ^ (-η) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hs1 : (s : ℝ) < (s : ℝ) + 1 := by linarith
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (1 - η)) (Set.Icc (s : ℝ) ((s : ℝ) + 1)) := by
    refine ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl ?_
    linarith [hx.1]
  have hderiv : ∀ x ∈ Set.Ioo (s : ℝ) ((s : ℝ) + 1),
      HasDerivAt (fun y : ℝ ↦ y ^ (1 - η)) ((1 - η) * x ^ (-η)) x := by
    intro x hx
    have hx_pos : 0 < x := lt_trans hs_pos hx.1
    have hd := (Real.hasStrictDerivAt_rpow_const_of_ne hx_pos.ne' (1 - η)).hasDerivAt
    simpa only [show (1 - η) - 1 = -η by ring] using hd
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ (1 - η))
    (fun x : ℝ ↦ (1 - η) * x ^ (-η)) hs1 hcont hderiv
  have hdiff : ((s + 1 : ℕ) : ℝ) ^ (1 - η) - (s : ℝ) ^ (1 - η) = (1 - η) * ξ ^ (-η) := by
    have hcast : ((s + 1 : ℕ) : ℝ) = (s : ℝ) + 1 := by push_cast; ring
    have hsub1 : (s : ℝ) + 1 - (s : ℝ) = 1 := by ring
    rw [hcast, show ((s : ℝ) + 1) ^ (1 - η) - (s : ℝ) ^ (1 - η) =
        (((s : ℝ) + 1) ^ (1 - η) - (s : ℝ) ^ (1 - η)) / ((s : ℝ) + 1 - (s : ℝ)) by
        rw [hsub1, div_one], ← hslope]
  rw [hdiff]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hs_pos hξ.1.le (neg_nonpos.mpr hη0)) (sub_pos.mpr hη1).le

private lemma sum_Ico_rpow_neg_ge {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) {M t : ℕ}
    (hM : 1 ≤ M) (hMt : M ≤ t) :
    ((t : ℝ) ^ (1 - η) - (M : ℝ) ^ (1 - η)) / (1 - η) ≤
      ∑ s ∈ Finset.Ico M t, (s : ℝ) ^ (-η) := by
  have hp : 0 < 1 - η := sub_pos.mpr hη1
  rw [div_le_iff₀ hp]
  have htele : (t : ℝ) ^ (1 - η) - (M : ℝ) ^ (1 - η) =
      ∑ s ∈ Finset.Ico M t, (((s + 1 : ℕ) : ℝ) ^ (1 - η) - (s : ℝ) ^ (1 - η)) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMt
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right M d),
        ← ih (Nat.le_add_right M d)]
      ring
  rw [htele, Finset.sum_mul]
  refine Finset.sum_le_sum fun s hs ↦ ?_
  have hs1 : 1 ≤ s := hM.trans (Finset.mem_Ico.mp hs).1
  exact (rpow_succ_sub_le_mul_neg hη0 hη1 hs1).trans_eq (mul_comm _ _)

private lemma tendsto_rpow_mul_exp_neg_rpow_zero {p c : ℝ} (hp : 0 < p) (hc : 0 < c) (β : ℝ) :
    Tendsto (fun t : ℕ ↦ (t : ℝ) ^ β * Real.exp (-c * (t : ℝ) ^ p)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun u : ℝ ↦ u ^ (β / p) * Real.exp (-c * u)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (β / p) c hc
  have hp_atTop : Tendsto (fun t : ℕ ↦ (t : ℝ) ^ p) atTop atTop :=
    (tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop
  refine (hlim.comp hp_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  have ht0 : 0 ≤ (t : ℝ) := by positivity
  dsimp only [Function.comp_def]
  rw [← Real.rpow_mul ht0, mul_div_cancel₀ β hp.ne']

private lemma prod_step_exp_bound {S w : ℕ → ℝ} {T₁ t : ℕ} (ht : T₁ ≤ t)
    (hstep : ∀ s : ℕ, T₁ < s → S s ≤ Real.exp (-w s) * S (s - 1)) :
    S t ≤ Real.exp (-∑ s ∈ Finset.Ioc T₁ t, w s) * S T₁ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc]
    have ih' := ih (Nat.le_add_right T₁ d)
    have hst : S (T₁ + d + 1) ≤ Real.exp (-w (T₁ + d + 1)) * S (T₁ + d) := by
      simpa only [Nat.add_sub_cancel] using hstep (T₁ + d + 1) (by omega)
    have hIoc : Finset.Ioc T₁ (T₁ + d + 1) = insert (T₁ + d + 1) (Finset.Ioc T₁ (T₁ + d)) := by
      ext s
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hnot : T₁ + d + 1 ∉ Finset.Ioc T₁ (T₁ + d) := by simp [Finset.mem_Ioc]
    calc S (T₁ + d + 1)
        ≤ Real.exp (-w (T₁ + d + 1)) * S (T₁ + d) := hst
      _ ≤ Real.exp (-w (T₁ + d + 1)) *
            (Real.exp (-∑ s ∈ Finset.Ioc T₁ (T₁ + d), w s) * S T₁) :=
          mul_le_mul_of_nonneg_left ih' (Real.exp_pos _).le
      _ = (Real.exp (-w (T₁ + d + 1)) * Real.exp (-∑ s ∈ Finset.Ioc T₁ (T₁ + d), w s)) *
            S T₁ := by ring
      _ = Real.exp (-(w (T₁ + d + 1) + ∑ s ∈ Finset.Ioc T₁ (T₁ + d), w s)) * S T₁ := by
          rw [← Real.exp_add]
          ring_nf
      _ = Real.exp (-∑ s ∈ Finset.Ioc T₁ (T₁ + d + 1), w s) * S T₁ := by
          rw [hIoc, Finset.sum_insert hnot]

private lemma sum_Ioc_sub_nat (f : ℕ → ℕ) (hf : Monotone f) {a b : ℕ} (hab : a ≤ b) :
    ∑ s ∈ Finset.Ioc a b, (f s - f (s - 1)) = f b - f a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc]
    have hIoc : Finset.Ioc a (a + d + 1) = insert (a + d + 1) (Finset.Ioc a (a + d)) := by
      ext s; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnot : a + d + 1 ∉ Finset.Ioc a (a + d) := by simp [Finset.mem_Ioc]
    rw [hIoc, Finset.sum_insert hnot, Nat.add_sub_cancel, ih (Nat.le_add_right a d)]
    have hm1 : f a ≤ f (a + d) := hf (Nat.le_add_right a d)
    have hm2 : f (a + d) ≤ f (a + d + 1) := hf (Nat.le_succ _)
    omega

/-! ### Discrete walk in the subcritical regime -/

/-- In the subcritical regime `0 < a < hodCritCoeff q`, the survival probability for
`logFloorTrap a b` satisfies a stretched-exponential upper bound
`C * exp (-c * t ^ (1 - a * log (1 / q)))` with `C > 0` and `c > 0`. -/
theorem survivalProb_le_exp_of_subcritical (q : unitInterval) (hq0 : 0 < (q : ℝ))
    (hq1 : (q : ℝ) < 1) {a : ℝ} (ha0 : 0 < a) (ha1 : a < hodCritCoeff (q : ℝ)) (b : ℝ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ t : ℕ, survivalProb q (logFloorTrap a b) t ≤
        C * Real.exp (-c * (t : ℝ) ^ (1 - a * Real.log (1 / (q : ℝ)))) := by
  let xT := logFloorTrap a b
  let η := a * Real.log (1 / (q : ℝ))
  let p := 1 - η
  let β := hodBeta (q : ℝ) b
  have hlogq : 0 < Real.log (1 / (q : ℝ)) := Real.log_pos ((one_lt_div hq0).mpr hq1)
  have hη0 : 0 < η := mul_pos ha0 hlogq
  have hη1 : η < 1 := by
    rw [hodCritCoeff_def, lt_div_iff₀ hlogq] at ha1
    exact ha1
  have hp : 0 < p := sub_pos.mpr hη1
  have hβ : 0 < β := hodBeta_pos hq0 hq1
  have hx0 : 0 < xT 0 := logFloorTrap_pos ha0 0
  have hm : Monotone xT := monotone_logFloorTrap ha0
  have hstep1 : ∀ s, 1 ≤ s → xT s - xT (s - 1) ≤ 1 := logFloorTrap_step_le_one ha0
  have hlog_p : Tendsto (fun x : ℝ ↦ Real.log x / x ^ p) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero
  have hxp_atTop : Tendsto (fun t : ℕ ↦ (t : ℝ) ^ p) atTop atTop :=
    (tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop
  have hlog_div_t : Tendsto (fun t : ℕ ↦ (a * Real.log (t : ℝ) + b) / (t : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ a * (Real.log x / x) + b / x) atTop (𝓝 0) := by
      have hbx : Tendsto (fun x : ℝ ↦ b / x) atTop (𝓝 0) := by
        simpa only [div_eq_mul_inv, mul_zero] using (tendsto_const_nhds (x := b)).mul
          tendsto_inv_atTop_zero
      simpa only [mul_zero, add_zero] using (tendsto_const_nhds.mul tendsto_log_div_id).add hbx
    have h2 : Tendsto (fun t : ℕ ↦ a * (Real.log (t : ℝ) / (t : ℝ)) + b / (t : ℝ))
        atTop (𝓝 0) := h1.comp tendsto_natCast_atTop_atTop
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    have ht0 : (t : ℝ) ≠ 0 := by positivity
    field_simp [ht0]
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp ((eventually_ge_atTop (logFloorThreshold a b)).and
    ((eventually_ge_atTop 2).and
      (hlog_div_t.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))))
  let w : ℕ → ℝ := fun s ↦ if xT s = xT (s - 1) then β * (s : ℝ) ^ (-η) else 0
  have hstep_exp : ∀ s : ℕ, T₁ < s →
      survivalProb q xT s ≤ Real.exp (-w s) * survivalProb q xT (s - 1) := by
    intro s hs
    have hs1 : 1 ≤ s := by omega
    have hs_ge : T₁ ≤ s := hs.le
    have hT_ge : logFloorThreshold a b ≤ s := (hT₁ s hs_ge).1
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs1
    have hbd := (logFloorTrap_bounds ha0 hT_ge).2
    have hlt_s : xT s < s := by
      have hdiv := (hT₁ s hs_ge).2.2
      have hmul : a * Real.log (s : ℝ) + b < (1 / 2 : ℝ) * (s : ℝ) := (div_lt_iff₀ hs_pos).mp hdiv
      have hcast_lt : (xT s : ℝ) < (s : ℝ) := hbd.trans_lt (by linarith)
      exact_mod_cast hcast_lt
    by_cases hstay : xT s = xT (s - 1)
    · have hw : w s = β * (s : ℝ) ^ (-η) := ite_eq_left hstay
      have hrec := survivalProb_recurrence q xT s hx0 hm hstep1 hs1 hstay hlt_s
      have hanti : survivalProb q xT (s - 1) ≤ survivalProb q xT (s - xT s - 1) :=
        antitone_survivalProb q xT (by omega)
      have hrpow_ge : β * (s : ℝ) ^ (-η) ≤ (q : ℝ) ^ (xT s) * (1 - (q : ℝ)) := by
        rw [← rpow_hodTrapProfile_mul_one_sub hq0 a b hs_pos, ← Real.rpow_natCast (q : ℝ) (xT s)]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le hbd) (sub_pos.mpr hq1).le
      have hsub_le :
          survivalProb q xT s ≤ (1 - β * (s : ℝ) ^ (-η)) * survivalProb q xT (s - 1) := by
        have h1 : (q : ℝ) ^ (xT s) * (1 - (q : ℝ)) * survivalProb q xT (s - 1) ≤
            (q : ℝ) ^ (xT s) * (1 - (q : ℝ)) * survivalProb q xT (s - xT s - 1) :=
          mul_le_mul_of_nonneg_left hanti (mul_nonneg (pow_nonneg q.2.1 _) (sub_pos.mpr hq1).le)
        have h2 : β * (s : ℝ) ^ (-η) * survivalProb q xT (s - 1) ≤
            (q : ℝ) ^ (xT s) * (1 - (q : ℝ)) * survivalProb q xT (s - 1) :=
          mul_le_mul_of_nonneg_right hrpow_ge (survivalProb_nonneg q xT (s - 1))
        linarith
      have hexp : 1 - β * (s : ℝ) ^ (-η) ≤ Real.exp (-(β * (s : ℝ) ^ (-η))) := by
        linarith [Real.add_one_le_exp (-(β * (s : ℝ) ^ (-η)))]
      rw [hw]
      exact hsub_le.trans (mul_le_mul_of_nonneg_right hexp (survivalProb_nonneg q xT (s - 1)))
    · have hw : w s = 0 := ite_eq_right hstay
      rw [hw, neg_zero, Real.exp_zero, one_mul]
      exact antitone_survivalProb q xT (Nat.sub_le s 1)
  have hprod_main : ∀ t : ℕ, T₁ ≤ t →
      survivalProb q xT t ≤ Real.exp (-∑ s ∈ Finset.Ioc T₁ t, w s) := fun t ht ↦ by
    have h1 := prod_step_exp_bound ht hstep_exp
    have hle1 : survivalProb q xT T₁ ≤ 1 := survivalProb_le_one q xT T₁
    calc survivalProb q xT t
        ≤ Real.exp (-∑ s ∈ Finset.Ioc T₁ t, w s) * survivalProb q xT T₁ := h1
      _ ≤ Real.exp (-∑ s ∈ Finset.Ioc T₁ t, w s) * 1 :=
          mul_le_mul_of_nonneg_left hle1 (Real.exp_pos _).le
      _ = Real.exp (-∑ s ∈ Finset.Ioc T₁ t, w s) := mul_one _
  have hsum_lb : ∀ t : ℕ, T₁ ≤ t →
      (β / p) * ((t : ℝ) ^ p - ((T₁ + 1 : ℕ) : ℝ) ^ p) -
          β * (a * Real.log (t : ℝ) + b) ≤
        ∑ s ∈ Finset.Ioc T₁ t, w s := by
    intro t ht
    have hsplit : ∑ s ∈ Finset.Ioc T₁ t, w s =
        ∑ s ∈ Finset.Ioc T₁ t, β * (s : ℝ) ^ (-η) -
          ∑ s ∈ (Finset.Ioc T₁ t).filter (fun s ↦ xT s ≠ xT (s - 1)), β * (s : ℝ) ^ (-η) := by
      have hite : ∀ s, w s = (β * (s : ℝ) ^ (-η)) -
          (if xT s ≠ xT (s - 1) then β * (s : ℝ) ^ (-η) else 0) := fun s ↦ by
        dsimp only [w]
        by_cases h : xT s = xT (s - 1)
        · simp [h]
        · simp [h]
      rw [Finset.sum_congr rfl fun s _ ↦ hite s, Finset.sum_sub_distrib, ← Finset.sum_filter]
    have hIoc_eq : Finset.Ioc T₁ t = Finset.Ico (T₁ + 1) (t + 1) := by
      ext s; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
    have hmain_ge : (β / p) * ((t : ℝ) ^ p - ((T₁ + 1 : ℕ) : ℝ) ^ p) ≤
        ∑ s ∈ Finset.Ioc T₁ t, β * (s : ℝ) ^ (-η) := by
      rw [hIoc_eq, ← Finset.mul_sum]
      have h1 := sum_Ico_rpow_neg_ge hη0.le hη1 (by omega : 1 ≤ T₁ + 1) (by omega : T₁ + 1 ≤ t + 1)
      have htp : (t : ℝ) ^ p ≤ ((t + 1 : ℕ) : ℝ) ^ p :=
        Real.rpow_le_rpow (Nat.cast_nonneg t) (by push_cast; linarith) hp.le
      calc (β / p) * ((t : ℝ) ^ p - ((T₁ + 1 : ℕ) : ℝ) ^ p)
          = β * (((t : ℝ) ^ p - ((T₁ + 1 : ℕ) : ℝ) ^ p) / p) := by ring
        _ ≤ β * ((((t + 1 : ℕ) : ℝ) ^ p - ((T₁ + 1 : ℕ) : ℝ) ^ p) / p) := by
            gcongr
        _ ≤ β * ∑ s ∈ Finset.Ico (T₁ + 1) (t + 1), (s : ℝ) ^ (-η) :=
            mul_le_mul_of_nonneg_left h1 hβ.le
    have hjump_le : ∑ s ∈ (Finset.Ioc T₁ t).filter (fun s ↦ xT s ≠ xT (s - 1)),
          β * (s : ℝ) ^ (-η) ≤ β * (a * Real.log (t : ℝ) + b) := by
      let J := (Finset.Ioc T₁ t).filter (fun s ↦ xT s ≠ xT (s - 1))
      have hterm : ∑ s ∈ J, β * (s : ℝ) ^ (-η) ≤ (J.card : ℝ) * β := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun s hs ↦ ?_
        have hs1 : (1 : ℝ) ≤ (s : ℝ) := by
          have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hs).1).1
          exact_mod_cast (by omega : 1 ≤ s)
        have hr1 : (s : ℝ) ^ (-η) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hs1 (neg_nonpos.mpr hη0.le)
        linarith [mul_le_mul_of_nonneg_left hr1 hβ.le]
      have hcard : J.card ≤ xT t - xT T₁ := by
        have h1 : J.card ≤ ∑ s ∈ J, (xT s - xT (s - 1)) := by
          rw [Finset.card_eq_sum_ones]
          refine Finset.sum_le_sum fun s hs ↦ ?_
          have hmem := Finset.mem_filter.mp hs
          have hmono : xT (s - 1) ≤ xT s := hm (Nat.sub_le s 1)
          omega
        have h2 : ∑ s ∈ J, (xT s - xT (s - 1)) ≤
            ∑ s ∈ Finset.Ioc T₁ t, (xT s - xT (s - 1)) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        exact h1.trans (h2.trans_eq (sum_Ioc_sub_nat xT hm ht))
      have hxt_le : (xT t : ℝ) ≤ a * Real.log (t : ℝ) + b :=
        (logFloorTrap_bounds ha0 ((hT₁ t ht).1)).2
      have hcard_real : (J.card : ℝ) ≤ a * Real.log (t : ℝ) + b := by
        have hle_nat : (J.card : ℝ) ≤ (xT t : ℝ) := by exact_mod_cast hcard.trans (Nat.sub_le _ _)
        exact hle_nat.trans hxt_le
      exact hterm.trans ((mul_le_mul_of_nonneg_right hcard_real hβ.le).trans_eq (mul_comm _ _))
    linarith
  let c : ℝ := β / (2 * p)
  have hc : 0 < c := by positivity
  have herr_ratio : Tendsto (fun t : ℕ ↦
      ((β / p) * ((T₁ + 1 : ℕ) : ℝ) ^ p + β * (a * Real.log (t : ℝ) + b)) / (t : ℝ) ^ p)
      atTop (𝓝 0) := by
    have hlogt : Tendsto (fun t : ℕ ↦ Real.log (t : ℝ) / (t : ℝ) ^ p) atTop (𝓝 0) :=
      hlog_p.comp tendsto_natCast_atTop_atTop
    have hinv : Tendsto (fun t : ℕ ↦ ((t : ℝ) ^ p)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hxp_atTop
    let K₀ : ℝ := (β / p) * ((T₁ + 1 : ℕ) : ℝ) ^ p + β * b
    have hlim : Tendsto (fun t : ℕ ↦ (β * a) * (Real.log (t : ℝ) / (t : ℝ) ^ p) +
        K₀ * ((t : ℝ) ^ p)⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using
        (tendsto_const_nhds.mul hlogt).add (tendsto_const_nhds.mul hinv)
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    have htp_pos : (t : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by exact_mod_cast ht) p).ne'
    dsimp only [K₀]
    field_simp [htp_pos]
    ring
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp ((eventually_ge_atTop (max T₁ 1)).and
    (herr_ratio.eventually (ge_mem_nhds hc)))
  let C : ℝ := Real.exp (c * (T₂ : ℝ) ^ p)
  have hC : 0 < C := Real.exp_pos _
  have hC1 : 1 ≤ C := Real.one_le_exp (by positivity)
  refine ⟨C, c, hC, hc, fun t ↦ ?_⟩
  by_cases ht : T₂ ≤ t
  · have ht1 : T₁ ≤ t := (le_max_left T₁ 1).trans ((hT₂ t ht).1)
    have ht_pos : 0 < (t : ℝ) := by
      have : 1 ≤ t := (le_max_right T₁ 1).trans ((hT₂ t ht).1)
      exact_mod_cast this
    have htp_pos : 0 < (t : ℝ) ^ p := Real.rpow_pos_of_pos ht_pos p
    have hratio := (div_le_iff₀ htp_pos).mp ((hT₂ t ht).2)
    have hsum_ge : c * (t : ℝ) ^ p ≤ ∑ s ∈ Finset.Ioc T₁ t, w s := by
      have h1 := hsum_lb t ht1
      have hid : (β / p) * (t : ℝ) ^ p - c * (t : ℝ) ^ p = c * (t : ℝ) ^ p := by
        dsimp only [c]; ring
      linarith
    have hexp_le : Real.exp (-∑ s ∈ Finset.Ioc T₁ t, w s) ≤ Real.exp (-c * (t : ℝ) ^ p) :=
      Real.exp_le_exp.mpr (by linarith)
    calc survivalProb q xT t
        ≤ Real.exp (-∑ s ∈ Finset.Ioc T₁ t, w s) := hprod_main t ht1
      _ ≤ Real.exp (-c * (t : ℝ) ^ p) := hexp_le
      _ = 1 * Real.exp (-c * (t : ℝ) ^ p) := (one_mul _).symm
      _ ≤ C * Real.exp (-c * (t : ℝ) ^ p) :=
          mul_le_mul_of_nonneg_right hC1 (Real.exp_pos _).le
  · have hlt : (t : ℝ) ≤ (T₂ : ℝ) := by exact_mod_cast (by omega : t ≤ T₂)
    have htp : (t : ℝ) ^ p ≤ (T₂ : ℝ) ^ p := Real.rpow_le_rpow (Nat.cast_nonneg t) hlt hp.le
    have h1 : 1 ≤ C * Real.exp (-c * (t : ℝ) ^ p) := by
      dsimp only [C]
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    exact (survivalProb_le_one q xT t).trans h1

/-- In the subcritical regime `0 < a < hodCritCoeff q`,
`(t : ℝ) ^ β * survivalProb q (logFloorTrap a b) t` decays to `0` for every real exponent
`β : ℝ`. -/
theorem tendsto_rpow_mul_survivalProb_subcritical (q : unitInterval) (hq0 : 0 < (q : ℝ))
    (hq1 : (q : ℝ) < 1) {a : ℝ} (ha0 : 0 < a) (ha1 : a < hodCritCoeff (q : ℝ)) (b β : ℝ) :
    Tendsto (fun t : ℕ ↦ (t : ℝ) ^ β * survivalProb q (logFloorTrap a b) t) atTop (𝓝 0) := by
  obtain ⟨C, c, _, hc, hbound⟩ := survivalProb_le_exp_of_subcritical q hq0 hq1 ha0 ha1 b
  have hlogq : 0 < Real.log (1 / (q : ℝ)) := Real.log_pos ((one_lt_div hq0).mpr hq1)
  have hp : 0 < 1 - a * Real.log (1 / (q : ℝ)) := by
    rw [hodCritCoeff_def, lt_div_iff₀ hlogq] at ha1
    linarith
  have hlim : Tendsto (fun t : ℕ ↦
      C * ((t : ℝ) ^ β * Real.exp (-c * (t : ℝ) ^ (1 - a * Real.log (1 / (q : ℝ))))))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := C)).mul (tendsto_rpow_mul_exp_neg_rpow_zero hp hc β)
  refine squeeze_zero' (Eventually.of_forall fun t ↦ ?_) (Eventually.of_forall fun t ↦ ?_) hlim
  · exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg t) β) (survivalProb_nonneg q _ t)
  · rw [← mul_assoc, mul_comm C ((t : ℝ) ^ β), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbound t) (Real.rpow_nonneg (Nat.cast_nonneg t) β)

/-! ### Unfloored continuous-delay recurrence in the subcritical regime -/

/-- In the subcritical regime `0 < a < hodCritCoeff q`, every solution `S` of
`IsUnflooredDelaySol q a b` satisfies a stretched-exponential upper bound
`C * exp (-c * t ^ (1 - a * log (1 / q)))` with `C > 0` and `c > 0`. -/
theorem unflooredDelaySol_le_exp_of_subcritical (q : unitInterval) (hq0 : 0 < (q : ℝ))
    (hq1 : (q : ℝ) < 1) {a : ℝ} (ha0 : 0 < a) (ha1 : a < hodCritCoeff (q : ℝ)) (b : ℝ)
    {S : ℕ → ℝ} (hS : IsUnflooredDelaySol q a b S) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ t : ℕ, S t ≤ C * Real.exp (-c * (t : ℝ) ^ (1 - a * Real.log (1 / (q : ℝ)))) := by
  let η := a * Real.log (1 / (q : ℝ))
  let p := 1 - η
  let β := hodBeta (q : ℝ) b
  have hlogq : 0 < Real.log (1 / (q : ℝ)) := Real.log_pos ((one_lt_div hq0).mpr hq1)
  have hη0 : 0 < η := mul_pos ha0 hlogq
  have hη1 : η < 1 := by
    rw [hodCritCoeff_def, lt_div_iff₀ hlogq] at ha1
    exact ha1
  have hp : 0 < p := sub_pos.mpr hη1
  have hβ : 0 < β := hodBeta_pos hq0 hq1
  have hlog_atTop : Tendsto (fun t : ℕ ↦ a * Real.log ((t : ℝ) + 1) + b) atTop atTop := by
    have hnat : Tendsto (fun t : ℕ ↦ (t : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact ((Real.tendsto_log_atTop.comp hnat).const_mul_atTop ha0).atTop_add tendsto_const_nhds
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp ((hS.2.2.2).and
    ((hlog_atTop.eventually_ge_atTop 0).and (eventually_ge_atTop 1)))
  let w : ℕ → ℝ := fun s ↦ β * (s : ℝ) ^ (-η)
  have hstep_exp : ∀ s : ℕ, T₁ < s → S s ≤ Real.exp (-w s) * S (s - 1) := by
    intro s hs
    have hs1 : 1 ≤ s := by omega
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hs1
    rw [Nat.add_sub_cancel]
    have ht_ge : T₁ ≤ t := by omega
    obtain ⟨hrec, hx0, _⟩ := hT₁ t ht_ge
    let u := (t : ℝ) + 1 - (a * Real.log ((t : ℝ) + 1) + b) - 1
    have hu_le : u ≤ (t : ℝ) := by dsimp only [u]; linarith
    have hlin_ge : S t ≤ linInterp S u := linInterp_ge_of_antitone_le hS.2.2.1 hu_le
    have hrpow : (q : ℝ) ^ (a * Real.log ((t : ℝ) + 1) + b) * (1 - (q : ℝ)) =
        β * ((t : ℝ) + 1) ^ (-η) :=
      rpow_hodTrapProfile_mul_one_sub hq0 a b (by positivity)
    have hS_le : S (t + 1) ≤ (1 - β * ((t : ℝ) + 1) ^ (-η)) * S t := by
      have h1 : β * ((t : ℝ) + 1) ^ (-η) * S t ≤
          β * ((t : ℝ) + 1) ^ (-η) * linInterp S u :=
        mul_le_mul_of_nonneg_left hlin_ge (mul_nonneg hβ.le (by positivity))
      rw [hrec, hrpow]
      linarith
    have hexp : 1 - β * ((t : ℝ) + 1) ^ (-η) ≤ Real.exp (-w (t + 1)) := by
      dsimp only [w]; push_cast
      linarith [Real.add_one_le_exp (-(β * ((t : ℝ) + 1) ^ (-η)))]
    exact hS_le.trans (mul_le_mul_of_nonneg_right hexp (hS.2.1 t).le)
  have hprod_main : ∀ t : ℕ, T₁ ≤ t → S t ≤ Real.exp (-∑ s ∈ Finset.Ioc T₁ t, w s) := by
    intro t ht
    have h1 := prod_step_exp_bound ht hstep_exp
    have hST₁ : S T₁ ≤ 1 := by simpa only [hS.1] using hS.2.2.1 (Nat.zero_le T₁)
    calc S t
        ≤ Real.exp (-∑ s ∈ Finset.Ioc T₁ t, w s) * S T₁ := h1
      _ ≤ Real.exp (-∑ s ∈ Finset.Ioc T₁ t, w s) * 1 :=
          mul_le_mul_of_nonneg_left hST₁ (Real.exp_pos _).le
      _ = Real.exp (-∑ s ∈ Finset.Ioc T₁ t, w s) := mul_one _
  let c : ℝ := β / (2 * p)
  have hc : 0 < c := by positivity
  have hinv_zero : Tendsto (fun t : ℕ ↦ ((β / p) * ((T₁ + 1 : ℕ) : ℝ) ^ p) / (t : ℝ) ^ p)
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun t : ℕ ↦ ((β / p) * ((T₁ + 1 : ℕ) : ℝ) ^ p) * ((t : ℝ) ^ p)⁻¹)
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hp).comp
          tendsto_natCast_atTop_atTop))
    exact hlim.congr fun t ↦ div_eq_mul_inv _ _
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp ((eventually_ge_atTop (max T₁ 1)).and
    (hinv_zero.eventually (ge_mem_nhds hc)))
  let C : ℝ := Real.exp (c * (T₂ : ℝ) ^ p)
  have hC : 0 < C := Real.exp_pos _
  have hC1 : 1 ≤ C := Real.one_le_exp (by positivity)
  refine ⟨C, c, hC, hc, fun t ↦ ?_⟩
  by_cases ht : T₂ ≤ t
  · have ht1 : T₁ ≤ t := (le_max_left T₁ 1).trans ((hT₂ t ht).1)
    have ht_pos : 0 < (t : ℝ) := by
      have : 1 ≤ t := (le_max_right T₁ 1).trans ((hT₂ t ht).1)
      exact_mod_cast this
    have htp_pos : 0 < (t : ℝ) ^ p := Real.rpow_pos_of_pos ht_pos p
    have hratio := (div_le_iff₀ htp_pos).mp ((hT₂ t ht).2)
    have hIoc_eq : Finset.Ioc T₁ t = Finset.Ico (T₁ + 1) (t + 1) := by
      ext s; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
    have hsum_ge : c * (t : ℝ) ^ p ≤ ∑ s ∈ Finset.Ioc T₁ t, w s := by
      rw [hIoc_eq]
      have h1 := sum_Ico_rpow_neg_ge hη0.le hη1 (by omega : 1 ≤ T₁ + 1) (by omega : T₁ + 1 ≤ t + 1)
      have htp : (t : ℝ) ^ p ≤ ((t + 1 : ℕ) : ℝ) ^ p :=
        Real.rpow_le_rpow (Nat.cast_nonneg t) (by push_cast; linarith) hp.le
      have hmain : (β / p) * ((t : ℝ) ^ p - ((T₁ + 1 : ℕ) : ℝ) ^ p) ≤
          ∑ s ∈ Finset.Ico (T₁ + 1) (t + 1), w s := by
        calc (β / p) * ((t : ℝ) ^ p - ((T₁ + 1 : ℕ) : ℝ) ^ p)
            = β * (((t : ℝ) ^ p - ((T₁ + 1 : ℕ) : ℝ) ^ p) / p) := by ring
          _ ≤ β * ((((t + 1 : ℕ) : ℝ) ^ p - ((T₁ + 1 : ℕ) : ℝ) ^ p) / p) := by gcongr
          _ ≤ β * ∑ s ∈ Finset.Ico (T₁ + 1) (t + 1), (s : ℝ) ^ (-η) :=
              mul_le_mul_of_nonneg_left h1 hβ.le
          _ = ∑ s ∈ Finset.Ico (T₁ + 1) (t + 1), w s := Finset.mul_sum _ _ _
      have hid : (β / p) * (t : ℝ) ^ p - c * (t : ℝ) ^ p = c * (t : ℝ) ^ p := by
        dsimp only [c]; ring
      linarith
    have hexp_le : Real.exp (-∑ s ∈ Finset.Ioc T₁ t, w s) ≤ Real.exp (-c * (t : ℝ) ^ p) :=
      Real.exp_le_exp.mpr (by linarith)
    calc S t
        ≤ Real.exp (-∑ s ∈ Finset.Ioc T₁ t, w s) := hprod_main t ht1
      _ ≤ Real.exp (-c * (t : ℝ) ^ p) := hexp_le
      _ = 1 * Real.exp (-c * (t : ℝ) ^ p) := (one_mul _).symm
      _ ≤ C * Real.exp (-c * (t : ℝ) ^ p) :=
          mul_le_mul_of_nonneg_right hC1 (Real.exp_pos _).le
  · have hlt : (t : ℝ) ≤ (T₂ : ℝ) := by exact_mod_cast (by omega : t ≤ T₂)
    have htp : (t : ℝ) ^ p ≤ (T₂ : ℝ) ^ p := Real.rpow_le_rpow (Nat.cast_nonneg t) hlt hp.le
    have h1 : 1 ≤ C * Real.exp (-c * (t : ℝ) ^ p) := by
      dsimp only [C]
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    have hSt1 : S t ≤ 1 := by simpa only [hS.1] using hS.2.2.1 (Nat.zero_le t)
    exact hSt1.trans h1

/-- In the subcritical regime `0 < a < hodCritCoeff q`, `(t : ℝ) ^ β * S t → 0` for every real
exponent `β : ℝ` and every solution `S` of `IsUnflooredDelaySol q a b`. -/
theorem tendsto_rpow_mul_unflooredDelaySol_subcritical (q : unitInterval) (hq0 : 0 < (q : ℝ))
    (hq1 : (q : ℝ) < 1) {a : ℝ} (ha0 : 0 < a) (ha1 : a < hodCritCoeff (q : ℝ)) (b β : ℝ)
    {S : ℕ → ℝ} (hS : IsUnflooredDelaySol q a b S) :
    Tendsto (fun t : ℕ ↦ (t : ℝ) ^ β * S t) atTop (𝓝 0) := by
  obtain ⟨C, c, _, hc, hbound⟩ := unflooredDelaySol_le_exp_of_subcritical q hq0 hq1 ha0 ha1 b hS
  have hlogq : 0 < Real.log (1 / (q : ℝ)) := Real.log_pos ((one_lt_div hq0).mpr hq1)
  have hp : 0 < 1 - a * Real.log (1 / (q : ℝ)) := by
    rw [hodCritCoeff_def, lt_div_iff₀ hlogq] at ha1
    linarith
  have hlim : Tendsto (fun t : ℕ ↦
      C * ((t : ℝ) ^ β * Real.exp (-c * (t : ℝ) ^ (1 - a * Real.log (1 / (q : ℝ))))))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := C)).mul (tendsto_rpow_mul_exp_neg_rpow_zero hp hc β)
  refine squeeze_zero' (Eventually.of_forall fun t ↦ ?_) (Eventually.of_forall fun t ↦ ?_) hlim
  · exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg t) β) (hS.2.1 t).le
  · rw [← mul_assoc, mul_comm C ((t : ℝ) ^ β), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbound t) (Real.rpow_nonneg (Nat.cast_nonneg t) β)

/-- Existence of a solution `S` of `IsUnflooredDelaySol q a b` in the subcritical regime
`0 < a < hodCritCoeff q` exhibiting stretched-exponential decay and rapid decay relative to every
power `t ^ (-β)`. -/
theorem exists_unflooredDelaySol_subcritical (q : unitInterval) (hq0 : 0 < (q : ℝ))
    (hq1 : (q : ℝ) < 1) {a : ℝ} (ha0 : 0 < a) (ha1 : a < hodCritCoeff (q : ℝ)) (b : ℝ) :
    ∃ S : ℕ → ℝ, IsUnflooredDelaySol q a b S ∧
      (∃ C c : ℝ, 0 < C ∧ 0 < c ∧
        ∀ t : ℕ, S t ≤ C * Real.exp (-c * (t : ℝ) ^ (1 - a * Real.log (1 / (q : ℝ))))) ∧
      ∀ β : ℝ, Tendsto (fun t : ℕ ↦ (t : ℝ) ^ β * S t) atTop (𝓝 0) := by
  obtain ⟨S, _, _, hsol, _⟩ := exists_unflooredDelaySol_of_pos q hq0 hq1 ha0 b
  exact ⟨S, hsol, unflooredDelaySol_le_exp_of_subcritical q hq0 hq1 ha0 ha1 b hsol,
    fun β ↦ tendsto_rpow_mul_unflooredDelaySol_subcritical q hq0 hq1 ha0 ha1 b β hsol⟩

end Papers.arxiv_2503_08171
