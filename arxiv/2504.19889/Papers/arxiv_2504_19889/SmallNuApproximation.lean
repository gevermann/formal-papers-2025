module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riya Sultana, Khushboo Agarwal, and
   Veeraruna Kavitha, "Queue or lounge: strategic design for strategic customers",
   arXiv:2504.19889 (v1, 2025-04-28), https://arxiv.org/abs/2504.19889. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2504_19889.SmallNuChain

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small-$\nu$ Approximating System and Stationary Distribution

Formalization of Section 4.3 of Riya Sultana, Khushboo Agarwal, and Veeraruna Kavitha,
*Queue or lounge: strategic design for strategic customers* (`arXiv:2504.19889v1`):

* Small-`ν` threshold scaling (`\eqref{eqn_cond_nu0}`, `\eqref{eqn_threshold_nu0}`): holding
  `β = ν * η` fixed as `ν → 0⁺`, `queueThreshold` stays constant at `η * μ / α`,
  `loungeThreshold` diverges to `+∞` when `λ < μ`, and `customerAction` eventually reduces to
  `if η * μ / α < Q then 2 else 1` (equivalently `⌊η * μ / α⌋ < Q`).
* Closed-form stationary distribution `approxStationaryDist` (`\eqref{eqn_stn_prob_approx}`),
  `M/M/1` level-sum identity (`approxStationaryDist_level_sum`), invariance via global balance
  (`approxStationaryDist_invariant`, `stationaryApproxMeasure_eq`), balance equations
  `\eqref{eqn_approx1}`–`\eqref{eqn_approx4}` (plus `A = 0` in `approx_balance_A0`), layer
  formulas `\eqref{eqn_approx_l0}`–`\eqref{eq_pi_11_l1}`, and `approx_lounge_entry_prob`.
* Statement of Conjecture 1 (`\label{conj}`): `SmallNuConvergenceConjecture`, together with the
  uniform `ℓ^∞` boundedness check `bddAbove_abs_stateProb_sub_approx`.

## Main declarations

* `Papers.arxiv_2504_19889.queueThreshold_scaling`,
  `Papers.arxiv_2504_19889.loungeThreshold_tendsto_atTop`,
  `Papers.arxiv_2504_19889.eventually_one_le_sharpIntLoungeThreshold`,
  `Papers.arxiv_2504_19889.eventually_customerAction_scaling_eq`,
  `Papers.arxiv_2504_19889.eventually_customerAction_scaling_eq_floor`,
  `Papers.arxiv_2504_19889.eventually_customerAction_scaling_eq_nat`: small-`ν` threshold scaling.
* `Papers.arxiv_2504_19889.approxStationaryDist`,
  `Papers.arxiv_2504_19889.approxStationaryDist_nonneg`,
  `Papers.arxiv_2504_19889.approxStationaryDist_level_sum`,
  `Papers.arxiv_2504_19889.approxStationaryDist_summable`,
  `Papers.arxiv_2504_19889.approxStationaryDist_tsum_eq_one`,
  `Papers.arxiv_2504_19889.approxStationaryDistPMF`,
  `Papers.arxiv_2504_19889.approxStationaryDist_invariant`,
  `Papers.arxiv_2504_19889.stationaryApproxMeasure_eq`:
  closed-form stationary law `\eqref{eqn_stn_prob_approx}` and invariance.
* `approxStateProb`, `approxStateProb_stationary_eq`,
  `Papers.arxiv_2504_19889.approx_balance_zero`, `Papers.arxiv_2504_19889.approx_balance_one`,
  `Papers.arxiv_2504_19889.approx_balance_interior`,
  `Papers.arxiv_2504_19889.approx_balance_boundary`, `Papers.arxiv_2504_19889.approx_balance_A0`,
  `Papers.arxiv_2504_19889.exists_counterexample_approxBalance_A0`,
  `Papers.arxiv_2504_19889.approx_layer0_sum_formula`,
  `approx_pi_Aplus1_zero_eq`, `approx_pi_one_one_eq`,
  `Papers.arxiv_2504_19889.approx_layer_succ_sum_formula`,
  `Papers.arxiv_2504_19889.approx_lounge_entry_prob`: state probabilities, balance equations,
  and layer formulas.
* `Papers.arxiv_2504_19889.stateProb_le_one`, `Papers.arxiv_2504_19889.approxStateProb_le_one`,
  `Papers.arxiv_2504_19889.bddAbove_abs_stateProb_sub_approx`,
  `Papers.arxiv_2504_19889.SmallNuConvergenceConjecture`,
  `Papers.arxiv_2504_19889.SmallNuConvergenceConjecture_def`: Conjecture 1 (`\label{conj}`).

## Source correspondence

* `main.tex` (2025-04-28), Section 4.3:
  * `\eqref{eqn_cond_nu0}`, `\eqref{eqn_threshold_nu0}`: `queueThreshold_scaling`,
    `loungeThreshold_tendsto_atTop`, `eventually_customerAction_scaling_eq`.
  * `\label{conj}`: `SmallNuConvergenceConjecture`, `bddAbove_abs_stateProb_sub_approx`.
  * `\eqref{eqn_approx1}`–`\eqref{eqn_approx4}`: `approx_balance_zero`, `approx_balance_one`,
    `approx_balance_interior`, `approx_balance_boundary`, `approx_balance_A0`.
  * `\eqref{eqn_approx_l0}`–`\eqref{eq_pi_11_l1}`: `approx_layer0_sum_formula`,
    `approx_pi_Aplus1_zero_eq`, `approx_pi_one_one_eq`, `approx_layer_succ_sum_formula`.
  * `\eqref{eqn_stn_prob_approx}`: `approxStationaryDist`, `approxStateProb_stationary_eq`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace Papers.arxiv_2504_19889

/-! ### 1. Small-ν threshold scaling -/

section SmallNuScaling

/-- Under `β = ν * η` (`ν ≠ 0`), `queueThreshold` simplifies to `η * μ / α`. -/
theorem queueThreshold_scaling (mu nu alpha eta : ℝ) (hnu : nu ≠ 0) :
    queueThreshold mu nu alpha (nu * eta) = eta * mu / alpha := by
  rw [queueThreshold_eq]
  have hnum : mu * (nu * eta) = (eta * mu) * nu := by ring
  rw [hnum, mul_div_mul_right (eta * mu) alpha hnu]

/-- Under `λ < μ` and `β = ν * η`, `loungeThreshold` diverges to `+∞` as `ν → 0⁺`. -/
theorem loungeThreshold_tendsto_atTop (lam mu alpha eta : ℝ) (hlt : lam < mu) :
    Tendsto (fun nu ↦ loungeThreshold lam mu nu alpha (nu * eta)) (𝓝[>] (0 : ℝ)) atTop := by
  have hlim : Tendsto (fun nu : ℝ ↦ (mu - lam) * nu⁻¹ + -(eta * mu / alpha))
      (𝓝[>] (0 : ℝ)) atTop :=
    (tendsto_inv_nhdsGT_zero.const_mul_atTop (sub_pos.mpr hlt)).atTop_add tendsto_const_nhds
  refine hlim.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with nu hnu
  rw [loungeThreshold_eq, queueThreshold_scaling mu nu alpha eta (ne_of_gt hnu)]
  ring

/-- For `λ < μ`, `⌈B(ν)⌉ ≥ 1` for all sufficiently small `ν > 0`. -/
theorem eventually_one_le_sharpIntLoungeThreshold (lam mu alpha eta : ℝ) (hlt : lam < mu) :
    ∀ᶠ nu in 𝓝[>] (0 : ℝ), (1 : ℤ) ≤ sharpIntLoungeThreshold lam mu nu alpha (nu * eta) := by
  filter_upwards [(loungeThreshold_tendsto_atTop lam mu alpha eta hlt).eventually_ge_atTop 1]
    with nu hnu
  rw [sharpIntLoungeThreshold_def]
  exact Int.le_ceil_iff.mpr (by push_cast; linarith)

/-- Under `0 < μ`, `λ < μ`, `0 < α`, and `β = ν * η`, `customerAction` eventually reduces to
`if η * μ / α < Q then 2 else 1` as `ν → 0⁺`. -/
theorem eventually_customerAction_scaling_eq (lam mu alpha eta : ℝ)
    (hmu : 0 < mu) (hlt : lam < mu) (halpha : 0 < alpha) (Q L : ℕ) :
    ∀ᶠ nu in 𝓝[>] (0 : ℝ),
      customerAction lam mu nu alpha (nu * eta) Q L =
        if eta * mu / alpha < (Q : ℝ) then 2 else 1 := by
  have hB := (loungeThreshold_tendsto_atTop lam mu alpha eta hlt).eventually_ge_atTop ((L : ℝ) + 1)
  filter_upwards [eventually_mem_nhdsWithin, hB] with nu hnu hL
  have hLlt : (L : ℝ) < loungeThreshold lam mu nu alpha (nu * eta) := by linarith
  rw [customerAction_eq hmu hnu halpha Q L, queueThreshold_scaling mu nu alpha eta (ne_of_gt hnu)]
  by_cases hQ : eta * mu / alpha < (Q : ℝ)
  · rw [ite_eq_left ⟨hQ, hLlt⟩, ite_eq_left hQ]
  · rw [ite_eq_right (fun h ↦ hQ h.1), ite_eq_right hQ]

/-- Floor form of `eventually_customerAction_scaling_eq`: `customerAction` eventually agrees
with `if ⌊η * μ / α⌋ < Q then 2 else 1` as `ν → 0⁺`. -/
theorem eventually_customerAction_scaling_eq_floor (lam mu alpha eta : ℝ)
    (hmu : 0 < mu) (hlt : lam < mu) (halpha : 0 < alpha) (Q L : ℕ) :
    ∀ᶠ nu in 𝓝[>] (0 : ℝ),
      customerAction lam mu nu alpha (nu * eta) Q L =
        if ⌊eta * mu / alpha⌋ < (Q : ℤ) then 2 else 1 := by
  have hiff : ⌊eta * mu / alpha⌋ < (Q : ℤ) ↔ eta * mu / alpha < (Q : ℝ) := by
    rw [← Int.cast_natCast (R := ℝ) Q, Int.floor_lt]
  filter_upwards [eventually_customerAction_scaling_eq lam mu alpha eta hmu hlt halpha Q L]
    with nu hnu
  rw [hnu]
  by_cases hQ : ⌊eta * mu / alpha⌋ < (Q : ℤ)
  · rw [ite_eq_left (hiff.mp hQ), ite_eq_left hQ]
  · rw [ite_eq_right (fun h ↦ hQ (hiff.mpr h)), ite_eq_right hQ]

/-- Natural-number form of `eventually_customerAction_scaling_eq` when `0 ≤ η`, using
`A = Int.toNat ⌊η * μ / α⌋`. -/
theorem eventually_customerAction_scaling_eq_nat (lam mu alpha eta : ℝ)
    (hmu : 0 < mu) (hlt : lam < mu) (halpha : 0 < alpha) (heta : 0 ≤ eta) (Q L : ℕ) :
    ∀ᶠ nu in 𝓝[>] (0 : ℝ),
      customerAction lam mu nu alpha (nu * eta) Q L =
        if Int.toNat ⌊eta * mu / alpha⌋ < Q then 2 else 1 := by
  have hcoe : (Int.toNat ⌊eta * mu / alpha⌋ : ℤ) = ⌊eta * mu / alpha⌋ :=
    Int.toNat_of_nonneg (Int.floor_nonneg.mpr (div_nonneg (mul_nonneg heta hmu.le) halpha.le))
  have hiff : Int.toNat ⌊eta * mu / alpha⌋ < Q ↔ ⌊eta * mu / alpha⌋ < (Q : ℤ) := by omega
  filter_upwards [eventually_customerAction_scaling_eq_floor lam mu alpha eta hmu hlt halpha Q L]
    with nu hnu
  rw [hnu]
  by_cases hQ : Int.toNat ⌊eta * mu / alpha⌋ < Q
  · rw [ite_eq_left (hiff.mp hQ), ite_eq_left hQ]
  · rw [ite_eq_right (fun h ↦ hQ (hiff.mpr h)), ite_eq_right hQ]

end SmallNuScaling

/-! ### 2. Closed-form stationary distribution, balance equations, and layer identities -/

section StationaryDistribution

/-- Closed-form stationary probability `\widetilde{\pi}_{q, l}` on `ApproxState A`. -/
noncomputable def approxStationaryDist (A : ℕ) (lam mu : ℝ) (s : ApproxState A) : ℝ :=
  let rho := loadFactor lam mu
  if s.1.1 = 0 then 1 - rho
  else if s.1.2 = 0 then
    (1 - rho) * rho ^ s.1.1 * (1 - rho ^ (A + 2 - s.1.1)) / (1 - rho ^ (A + 1))
  else
    rho ^ (A + s.1.2 + 1) * (1 - rho) ^ 2 / (1 - rho ^ (A + 1))

/-- Definitional expansion of `QueueLounge.approxStationaryDist`. -/
theorem approxStationaryDist_def (A : ℕ) (lam mu : ℝ) (s : ApproxState A) :
    approxStationaryDist A lam mu s =
      if s.1.1 = 0 then 1 - loadFactor lam mu
      else if s.1.2 = 0 then
        (1 - loadFactor lam mu) * (loadFactor lam mu) ^ s.1.1 *
          (1 - (loadFactor lam mu) ^ (A + 2 - s.1.1)) / (1 - (loadFactor lam mu) ^ (A + 1))
      else
        (loadFactor lam mu) ^ (A + s.1.2 + 1) * (1 - loadFactor lam mu) ^ 2 /
          (1 - (loadFactor lam mu) ^ (A + 1)) := rfl

private lemma rho_mem_Ioo {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hlt : lam < mu) :
    0 < loadFactor lam mu ∧ loadFactor lam mu < 1 := by
  rw [loadFactor_eq]
  exact ⟨div_pos hlam hmu, (div_lt_one hmu).mpr hlt⟩

private lemma one_sub_div_pow_ne_zero (A : ℕ) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hlt : lam < mu) :
    1 - (lam / mu) ^ (A + 1) ≠ 0 :=
  (sub_pos.mpr (pow_lt_one₀ (div_pos hlam hmu).le ((div_lt_one hmu).mpr hlt)
    (Nat.succ_ne_zero A))).ne'

@[simp]
theorem approxStationaryDist_zero (A : ℕ) (lam mu : ℝ) :
    approxStationaryDist A lam mu (ApproxState.zero A) = 1 - loadFactor lam mu := by
  rw [approxStationaryDist_def, ApproxState.zero_val, ite_eq_left rfl]

/-- Closed-form stationary probability at `(q + 1, 0)` (`q ≤ A`). -/
theorem approxStationaryDist_mkSucc_zero {A : ℕ} (lam mu : ℝ) (q : ℕ) (hq : q ≤ A) :
    approxStationaryDist A lam mu (ApproxState.mkSucc q 0 hq) =
      (1 - loadFactor lam mu) * (loadFactor lam mu) ^ (q + 1) *
        (1 - (loadFactor lam mu) ^ (A + 1 - q)) / (1 - (loadFactor lam mu) ^ (A + 1)) := by
  rw [approxStationaryDist_def, ApproxState.mkSucc_val, ite_eq_right (Nat.succ_ne_zero q),
    ite_eq_left rfl, show A + 2 - (q + 1) = A + 1 - q by omega]

/-- Closed-form stationary probability at `(q + 1, l + 1)` (`q ≤ A`). -/
theorem approxStationaryDist_mkSucc_succ {A : ℕ} (lam mu : ℝ) (q l : ℕ) (hq : q ≤ A) :
    approxStationaryDist A lam mu (ApproxState.mkSucc q (l + 1) hq) =
      (loadFactor lam mu) ^ (A + l + 2) * (1 - loadFactor lam mu) ^ 2 /
        (1 - (loadFactor lam mu) ^ (A + 1)) := by
  rw [approxStationaryDist_def, ApproxState.mkSucc_val, ite_eq_right (Nat.succ_ne_zero q),
    ite_eq_right (Nat.succ_ne_zero l), show A + (l + 1) + 1 = A + l + 2 by omega]

/-- Closed-form stationary probability along the boundary `q = A + 1`. -/
theorem approxStationaryDist_boundary {A : ℕ} (lam mu : ℝ) (l : ℕ) :
    approxStationaryDist A lam mu (ApproxState.mkSucc A l le_rfl) =
      (loadFactor lam mu) ^ (A + l + 1) * (1 - loadFactor lam mu) ^ 2 /
        (1 - (loadFactor lam mu) ^ (A + 1)) := by
  cases l with
  | zero =>
    rw [approxStationaryDist_mkSucc_zero, show A + 1 - A = 1 by omega, pow_one, add_zero]; ring
  | succ k =>
    rw [approxStationaryDist_mkSucc_succ, show A + (k + 1) + 1 = A + k + 2 by omega]

/-- Nonnegativity of `approxStationaryDist` under `0 < λ < μ`. -/
theorem approxStationaryDist_nonneg (A : ℕ) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hlt : lam < mu) (s : ApproxState A) :
    0 ≤ approxStationaryDist A lam mu s := by
  obtain ⟨hr0, hr1⟩ := rho_mem_Ioo hlam hmu hlt
  have hden : 0 < 1 - (loadFactor lam mu) ^ (A + 1) :=
    sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (Nat.succ_ne_zero A))
  rw [approxStationaryDist_def]
  split_ifs
  · exact sub_nonneg.mpr hr1.le
  · exact div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hr1.le) (pow_nonneg hr0.le _))
      (sub_nonneg.mpr (pow_le_one₀ hr0.le hr1.le))) hden.le
  · exact div_nonneg (mul_nonneg (pow_nonneg hr0.le _) (sq_nonneg _)) hden.le

private lemma sum_Icc_geom_shift (r : ℝ) (a b : ℕ) :
    (∑ q ∈ Finset.Icc 1 b, r ^ (a + (b - q))) * (1 - r) = r ^ a * (1 - r ^ b) := by
  have hreidx : ∑ q ∈ Finset.Icc 1 b, r ^ (a + (b - q)) =
      ∑ i ∈ Finset.range b, r ^ (a + i) := by
    refine Finset.sum_bij' (fun q _ ↦ b - q) (fun i _ ↦ b - i)
      (fun q hq ↦ by rw [Finset.mem_Icc] at hq; rw [Finset.mem_range]; omega)
      (fun i hi ↦ by rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega)
      (fun q hq ↦ by rw [Finset.mem_Icc] at hq; omega)
      (fun i hi ↦ by rw [Finset.mem_range] at hi; omega)
      (fun _ _ ↦ rfl)
  rw [hreidx]
  simp_rw [pow_add]
  rw [← Finset.mul_sum, mul_assoc, geom_sum_mul_neg]

/-- `M/M/1` total-occupancy level sum identity for `approxStationaryDist`: for every `n : ℕ`,
the sum of `approxStationaryDist` over states with `q + l = n` equals `ρ ^ n * (1 - ρ)`. -/
theorem approxStationaryDist_level_sum (A : ℕ) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hlt : lam < mu) (n : ℕ) :
    ∑' s : ApproxState A, (if s.total = n then approxStationaryDist A lam mu s else 0) =
      (loadFactor lam mu) ^ n * (1 - loadFactor lam mu) := by
  classical
  have hden : 1 - (loadFactor lam mu) ^ (A + 1) ≠ 0 := by
    have h := one_sub_div_pow_ne_zero A hlam hmu hlt
    rwa [← loadFactor_eq] at h
  cases n with
  | zero =>
    rw [tsum_eq_single (ApproxState.zero A)]
    · rw [ite_eq_left (by simp [ApproxState.total_eq]), approxStationaryDist_zero,
        pow_zero, one_mul]
    · intro s hs; exact ite_eq_right fun ht ↦ hs (s.eq_zero_of_total_eq_zero ht)
  | succ k =>
    let lvlSet : Finset (ApproxState A) :=
      (ApproxState.mem_total_finite A (k + 1)).toFinset.filter (fun s ↦ s.total = k + 1)
    have hmem : ∀ s : ApproxState A, s ∈ lvlSet ↔ s.total = k + 1 := fun s ↦ by
      simp only [lvlSet, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.le, h⟩⟩
    rw [tsum_eq_sum (s := lvlSet) fun s hs ↦ ite_eq_right ((hmem s).not.mp hs)]
    set m : ℕ := min (k + 1) (A + 1)
    let stateOfQ (q : ℕ) : ApproxState A :=
      if hq : 1 ≤ q ∧ q ≤ A + 1 then
        ⟨(q, k + 1 - q), ⟨hq.2, fun h0 ↦ absurd h0 (by omega)⟩⟩
      else ApproxState.zero A
    have hstateOfQ : ∀ q, 1 ≤ q → q ≤ A + 1 →
        (stateOfQ q).1 = (q, k + 1 - q) := fun q hq1 hqA ↦ by
      dsimp only [stateOfQ]
      rw [dite_eq_left ⟨hq1, hqA⟩]
    have hbij : ∑ s ∈ lvlSet, (if s.total = k + 1 then approxStationaryDist A lam mu s else 0) =
        ∑ q ∈ Finset.Icc 1 m, approxStationaryDist A lam mu (stateOfQ q) := by
      refine Finset.sum_bij'
        (fun s _ ↦ s.1.1)
        (fun q _ ↦ stateOfQ q)
        (fun s hs ↦ by
          rw [hmem, ApproxState.total_eq] at hs
          have hq1 : 1 ≤ s.1.1 := by
            by_contra h0
            have hq0 : s.1.1 = 0 := by omega
            have hl0 := s.lounge_eq_zero_of_queue_zero hq0
            omega
          exact Finset.mem_Icc.mpr ⟨hq1, le_min (by omega) s.2.1⟩)
        (fun q hq ↦ by
          rw [Finset.mem_Icc] at hq
          have hq1 : 1 ≤ q := hq.1
          have hqA : q ≤ A + 1 := le_trans hq.2 (min_le_right _ _)
          have hqk : q ≤ k + 1 := le_trans hq.2 (min_le_left _ _)
          rw [hmem, ApproxState.total_eq, hstateOfQ q hq1 hqA]
          omega)
        (fun s hs ↦ by
          rw [hmem, ApproxState.total_eq] at hs
          have hq1 : 1 ≤ s.1.1 := by
            by_contra h0
            have hq0 : s.1.1 = 0 := by omega
            have hl0 := s.lounge_eq_zero_of_queue_zero hq0
            omega
          refine Subtype.ext (Prod.ext ?_ ?_)
          · rw [hstateOfQ s.1.1 hq1 s.2.1]
          · rw [hstateOfQ s.1.1 hq1 s.2.1]; omega)
        (fun q hq ↦ by
          rw [Finset.mem_Icc] at hq
          rw [hstateOfQ q hq.1 (le_trans hq.2 (min_le_right _ _))])
        (fun s hs ↦ by
          rw [ite_eq_left ((hmem s).mp hs)]
          rw [hmem, ApproxState.total_eq] at hs
          have hq1 : 1 ≤ s.1.1 := by
            by_contra h0
            have hq0 : s.1.1 = 0 := by omega
            have hl0 := s.lounge_eq_zero_of_queue_zero hq0
            omega
          congr 1
          refine (Subtype.ext (Prod.ext ?_ ?_)).symm
          · rw [hstateOfQ s.1.1 hq1 s.2.1]
          · rw [hstateOfQ s.1.1 hq1 s.2.1]; omega)
    rw [hbij]
    have hmk_term : ∀ (b : ℕ) (hb : b ≤ k) (hbA : b ≤ A + 1),
        ∑ q ∈ Finset.Icc 1 b, approxStationaryDist A lam mu (stateOfQ q) =
          (1 - loadFactor lam mu) / (1 - (loadFactor lam mu) ^ (A + 1)) *
            (loadFactor lam mu) ^ (A + k + 2 - b) * (1 - (loadFactor lam mu) ^ b) := by
      intro b hb hbA
      have hterm : ∀ q ∈ Finset.Icc 1 b, approxStationaryDist A lam mu (stateOfQ q) =
          (1 - loadFactor lam mu) ^ 2 / (1 - (loadFactor lam mu) ^ (A + 1)) *
            (loadFactor lam mu) ^ (A + k + 2 - b + (b - q)) := by
        intro q hq
        rw [Finset.mem_Icc] at hq
        obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k + 1 - q ≠ 0)
        have heq : stateOfQ q = ApproxState.mkSucc (q - 1) (l + 1) (by omega) := by
          refine Subtype.ext (Prod.ext ?_ ?_)
          · rw [hstateOfQ q hq.1 (by omega), ApproxState.mkSucc_val]; omega
          · rw [hstateOfQ q hq.1 (by omega), ApproxState.mkSucc_val]; omega
        rw [heq, approxStationaryDist_mkSucc_succ,
          show A + l + 2 = A + k + 2 - b + (b - q) by omega]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      calc (1 - loadFactor lam mu) ^ 2 / (1 - (loadFactor lam mu) ^ (A + 1)) *
            ∑ q ∈ Finset.Icc 1 b, (loadFactor lam mu) ^ (A + k + 2 - b + (b - q))
          = (1 - loadFactor lam mu) / (1 - (loadFactor lam mu) ^ (A + 1)) *
              ((∑ q ∈ Finset.Icc 1 b, (loadFactor lam mu) ^ (A + k + 2 - b + (b - q))) *
                (1 - loadFactor lam mu)) := by ring
        _ = (1 - loadFactor lam mu) / (1 - (loadFactor lam mu) ^ (A + 1)) *
              ((loadFactor lam mu) ^ (A + k + 2 - b) * (1 - (loadFactor lam mu) ^ b)) := by
              rw [sum_Icc_geom_shift]
        _ = (1 - loadFactor lam mu) / (1 - (loadFactor lam mu) ^ (A + 1)) *
              (loadFactor lam mu) ^ (A + k + 2 - b) * (1 - (loadFactor lam mu) ^ b) := by ring
    by_cases hkA : k + 1 ≤ A + 1
    · rw [show m = k + 1 from min_eq_left hkA]
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext q; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have heq_last : stateOfQ (k + 1) = ApproxState.mkSucc k 0 (by omega) := by
        refine Subtype.ext (Prod.ext ?_ ?_)
        · rw [hstateOfQ (k + 1) (by omega) hkA, ApproxState.mkSucc_val]
        · rw [hstateOfQ (k + 1) (by omega) hkA, ApproxState.mkSucc_val]; omega
      rw [heq_last, approxStationaryDist_mkSucc_zero, hmk_term k le_rfl (by omega),
        show A + k + 2 - k = A + 2 by omega]
      have hp1 : (loadFactor lam mu) ^ (A + 2) * (loadFactor lam mu) ^ k =
          (loadFactor lam mu) ^ (k + 1) * (loadFactor lam mu) ^ (A + 1) := by
        rw [← pow_add, ← pow_add, show A + 2 + k = k + 1 + (A + 1) by omega]
      have hp2 : (loadFactor lam mu) ^ (k + 1) * (loadFactor lam mu) ^ (A + 1 - k) =
          (loadFactor lam mu) ^ (A + 2) := by
        rw [← pow_add, show k + 1 + (A + 1 - k) = A + 2 by omega]
      have h1 : (1 - loadFactor lam mu) * (loadFactor lam mu) ^ (k + 1) *
            (1 - (loadFactor lam mu) ^ (A + 1 - k)) =
          (1 - loadFactor lam mu) *
            ((loadFactor lam mu) ^ (k + 1) - (loadFactor lam mu) ^ (A + 2)) := by
        rw [mul_assoc, mul_sub, mul_one, hp2]
      have h2 : (1 - loadFactor lam mu) / (1 - (loadFactor lam mu) ^ (A + 1)) *
            (loadFactor lam mu) ^ (A + 2) * (1 - (loadFactor lam mu) ^ k) =
          (1 - loadFactor lam mu) * ((loadFactor lam mu) ^ (A + 2) -
            (loadFactor lam mu) ^ (k + 1) * (loadFactor lam mu) ^ (A + 1)) /
            (1 - (loadFactor lam mu) ^ (A + 1)) := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_assoc (1 - loadFactor lam mu),
          mul_sub, mul_one, hp1]
      rw [h1, h2]
      field_simp [hden]
      ring
    · rw [show m = A + 1 from min_eq_right (by omega), hmk_term (A + 1) (by omega) le_rfl,
        show A + k + 2 - (A + 1) = k + 1 by omega]
      field_simp [hden]

/-- Extended-nonnegative total mass `1` of `approxStationaryDist`. -/
theorem approxStationaryDist_ennreal_tsum_eq_one (A : ℕ) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hlt : lam < mu) :
    ∑' s : ApproxState A, ENNReal.ofReal (approxStationaryDist A lam mu s) = 1 := by
  let f : ApproxState A → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (approxStationaryDist A lam mu s)
  have hpart : ∑' s : ApproxState A, f s =
      ∑' p : (n : ℕ) × {s : ApproxState A // s.total = n}, f p.2.1 :=
    ((Equiv.sigmaFiberEquiv (fun s : ApproxState A ↦ s.total)).tsum_eq f).symm
  rw [hpart, tsum_sigma']
  have hlvl : ∀ n : ℕ, ∑' s : {s : ApproxState A // s.total = n}, f s.1 =
      ENNReal.ofReal ((loadFactor lam mu) ^ n * (1 - loadFactor lam mu)) := fun n ↦ by
    have hsub_fin : {s : ApproxState A | s.total = n}.Finite :=
      (ApproxState.mem_total_finite A n).subset fun _ (hs : _ = n) ↦ le_of_eq hs
    have : Finite {s : ApproxState A // s.total = n} := hsub_fin.to_subtype
    dsimp only [f]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (f := fun s : {s : ApproxState A // s.total = n} ↦ approxStationaryDist A lam mu s.1)
      (fun s ↦ approxStationaryDist_nonneg A hlam hmu hlt s.1) Summable.of_finite]
    have hsub : (∑' s : {s : ApproxState A // s.total = n}, approxStationaryDist A lam mu s.1) =
        ∑' s : ApproxState A, (if s.total = n then approxStationaryDist A lam mu s else 0) := by
      refine (tsum_subtype {s : ApproxState A | s.total = n}
        (approxStationaryDist A lam mu)).trans ?_
      refine tsum_congr fun s ↦ ?_
      by_cases hs : s.total = n
      · rw [Set.indicator_of_mem hs, ite_eq_left hs]
      · rw [Set.indicator_of_notMem hs, ite_eq_right hs]
    rw [hsub, approxStationaryDist_level_sum A hlam hmu hlt n]
  simp_rw [hlvl]
  obtain ⟨hr0, hr1⟩ := rho_mem_Ioo hlam hmu hlt
  have hgeom := (summable_geometric_of_lt_one hr0.le hr1).mul_right (1 - loadFactor lam mu)
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun n ↦ mul_nonneg (pow_nonneg hr0.le n) (sub_nonneg.mpr hr1.le)) hgeom,
    tsum_mul_right, tsum_geometric_of_lt_one hr0.le hr1,
    inv_mul_cancel₀ (sub_ne_zero.mpr hr1.ne'), ENNReal.ofReal_one]

/-- Summability of `approxStationaryDist` on `ApproxState A` under `0 < λ < μ`. -/
theorem approxStationaryDist_summable (A : ℕ) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hlt : lam < mu) :
    Summable (approxStationaryDist A lam mu) := by
  have hne : ∑' s : ApproxState A, ENNReal.ofReal (approxStationaryDist A lam mu s) ≠ ∞ :=
    (approxStationaryDist_ennreal_tsum_eq_one A hlam hmu hlt) ▸ ENNReal.one_ne_top
  exact (ENNReal.summable_toReal hne).congr fun s ↦
    ENNReal.toReal_ofReal (approxStationaryDist_nonneg A hlam hmu hlt s)

/-- Real normalization: `approxStationaryDist` sums to `1` over `ApproxState A`. -/
theorem approxStationaryDist_tsum_eq_one (A : ℕ) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hlt : lam < mu) :
    ∑' s : ApproxState A, approxStationaryDist A lam mu s = 1 := by
  rw [← ENNReal.ofReal_eq_one, ENNReal.ofReal_tsum_of_nonneg
    (approxStationaryDist_nonneg A hlam hmu hlt) (approxStationaryDist_summable A hlam hmu hlt)]
  exact approxStationaryDist_ennreal_tsum_eq_one A hlam hmu hlt

/-- Closed-form stationary `PMF` of the approximating Markov chain on `ApproxState A`. -/
noncomputable def approxStationaryDistPMF (A : ℕ) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hlt : lam < mu) : PMF (ApproxState A) :=
  ⟨fun s ↦ ENNReal.ofReal (approxStationaryDist A lam mu s),
    CompleteLattice.summable.hasSum_iff.mpr
      (approxStationaryDist_ennreal_tsum_eq_one A hlam hmu hlt)⟩

@[simp, grind =]
theorem approxStationaryDistPMF_apply (A : ℕ) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hlt : lam < mu) (s : ApproxState A) :
    approxStationaryDistPMF A hlam hmu hlt s =
      ENNReal.ofReal (approxStationaryDist A lam mu s) := rfl

private noncomputable def approxPredFinset (A : ℕ) (t : ApproxState A) :
    Finset (ApproxState A) :=
  (ApproxState.mem_total_finite A (t.total + 1)).toFinset

private lemma mem_approxPredFinset_self {A : ℕ} (t : ApproxState A) :
    t ∈ approxPredFinset A t := by
  simpa only [approxPredFinset, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using
    Nat.le_succ t.total

private lemma mem_approxPredFinset_of_total_le {A : ℕ} {s t : ApproxState A}
    (h : s.total ≤ t.total + 1) : s ∈ approxPredFinset A t := by
  simpa only [approxPredFinset, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using h

private lemma approxStepWeight_pred_eq_zero {A : ℕ} (lam mu : ℝ) {s t : ApproxState A}
    (hs : s ∉ approxPredFinset A t) : approxStepWeight A lam mu s t = 0 := by
  have hgt : t.total + 1 < s.total := by
    simpa only [approxPredFinset, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] using hs
  refine approxStepWeight_eq_zero_of_notMem lam mu ?_
  simp only [approxNeighborFinset_def, Finset.mem_insert, Finset.mem_singleton, not_or]
  refine ⟨fun h ↦ by subst h; omega, fun h ↦ ?_, fun h ↦ ?_⟩
  · have ht := congrArg ApproxState.total h; rw [approxArrivalTarget_total] at ht; omega
  · have hs0 : s ≠ ApproxState.zero A := fun hz ↦ by
      rw [hz] at hgt; simp [ApproxState.total_eq] at hgt
    have ht := congrArg ApproxState.total h
    have h2 := approxServiceTarget_total_of_ne_zero hs0
    omega

private lemma approxArrivalTarget_eq_iff {A : ℕ} {s t : ApproxState A} :
    approxArrivalTarget A s = t ↔
      (A < s.1.1 ∧ s.1.1 = t.1.1 ∧ s.1.2 + 1 = t.1.2) ∨
        (s.1.1 ≤ A ∧ s.1.1 + 1 = t.1.1 ∧ s.1.2 = t.1.2) := by
  rw [Subtype.ext_iff, Prod.ext_iff, approxArrivalTarget_eq]
  split_ifs with h
  · constructor
    · rintro ⟨h1, h2⟩; exact Or.inl ⟨h, h1, h2⟩
    · rintro (⟨_, h1, h2⟩ | ⟨hle, _⟩)
      · exact ⟨h1, h2⟩
      · omega
  · constructor
    · rintro ⟨h1, h2⟩; exact Or.inr ⟨Nat.le_of_not_lt h, h1, h2⟩
    · rintro (⟨hgt, _⟩ | ⟨_, h1, h2⟩)
      · omega
      · exact ⟨h1, h2⟩

private lemma approxServiceTarget_eq_iff {A : ℕ} {s t : ApproxState A} :
    (s ≠ ApproxState.zero A ∧ approxServiceTarget A s = t) ↔
      (s.1.1 = 1 ∧ t.1.1 = 1 ∧ s.1.2 = t.1.2 + 1) ∨
        (s.1.1 = t.1.1 + 1 ∧ s.1.2 = t.1.2) := by
  constructor
  · rintro ⟨hs0, hsrv⟩
    have hq0 : s.1.1 ≠ 0 :=
      fun hq ↦ hs0 (Subtype.ext (Prod.ext hq (s.lounge_eq_zero_of_queue_zero hq)))
    rw [Subtype.ext_iff, Prod.ext_iff, approxServiceTarget_eq, ite_eq_right hq0] at hsrv
    by_cases h1 : 0 < s.1.2 ∧ s.1.1 = 1
    · rw [ite_eq_left h1] at hsrv
      exact Or.inl ⟨h1.2, hsrv.1.symm, by omega⟩
    · rw [ite_eq_right h1] at hsrv
      exact Or.inr ⟨by omega, hsrv.2⟩
  · rintro (⟨hq1, ht1, hl⟩ | ⟨hq, hl⟩)
    · refine ⟨fun h ↦ by have := congrArg (fun x : ApproxState A ↦ x.1.1) h; simp at this; omega,
        ?_⟩
      rw [Subtype.ext_iff, Prod.ext_iff, approxServiceTarget_eq,
        ite_eq_right (by omega : s.1.1 ≠ 0), ite_eq_left ⟨by omega, hq1⟩]
      omega
    · refine ⟨fun h ↦ by have := congrArg (fun x : ApproxState A ↦ x.1.1) h; simp at this; omega,
        ?_⟩
      have hnot : ¬ (0 < s.1.2 ∧ s.1.1 = 1) := fun ⟨hlpos, hq1⟩ ↦ by
        have ht0 : t.1.1 = 0 := by omega
        have := t.lounge_eq_zero_of_queue_zero ht0
        omega
      rw [Subtype.ext_iff, Prod.ext_iff, approxServiceTarget_eq,
        ite_eq_right (by omega : s.1.1 ≠ 0), ite_eq_right hnot]
      exact ⟨by omega, hl⟩

private lemma sum_erase_approxRate_split {A : ℕ} (lam mu : ℝ) (f : ApproxState A → ℝ)
    (t : ApproxState A) :
    ∑ s ∈ (approxPredFinset A t).erase t, f s * approxRate A lam mu s t =
      (∑ s ∈ (approxPredFinset A t).erase t,
        if approxArrivalTarget A s = t then f s * lam else 0) +
      (∑ s ∈ (approxPredFinset A t).erase t,
        if s ≠ ApproxState.zero A ∧ approxServiceTarget A s = t then f s * mu else 0) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [approxRate_def, ite_eq_right (Finset.ne_of_mem_erase hs)]
  simp_rw [eq_comm (a := t)]
  split_ifs <;> ring

private lemma sum_eq_add_of_two {α : Type*} {S : Finset α}
    (g : α → ℝ) {a b : α} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (h0 : ∀ x ∈ S, x ≠ a → x ≠ b → g x = 0) :
    ∑ x ∈ S, g x = g a + g b := by
  classical
  rw [← Finset.add_sum_erase S g ha, Finset.sum_eq_single b]
  · intro x hx hxb
    exact h0 x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx) hxb
  · intro h; exact absurd (Finset.mem_erase.mpr ⟨hab.symm, hb⟩) h

private lemma sum_ite_pred_single {A : ℕ} (t : ApproxState A) (P : ApproxState A → Prop)
    [DecidablePred P] (w : ApproxState A → ℝ) {a : ApproxState A}
    (ha_ne : a ≠ t) (ha_tot : a.total ≤ t.total + 1) (haP : P a)
    (huniq : ∀ s : ApproxState A, P s → s = a) :
    ∑ s ∈ (approxPredFinset A t).erase t, (if P s then w s else 0) = w a := by
  have ha_mem : a ∈ (approxPredFinset A t).erase t :=
    Finset.mem_erase.mpr ⟨ha_ne, mem_approxPredFinset_of_total_le ha_tot⟩
  rw [Finset.sum_eq_single a]
  · exact ite_eq_left haP
  · intro s _ hne; exact ite_eq_right fun hs ↦ hne (huniq s hs)
  · intro h; exact absurd ha_mem h

private lemma sum_erase_approxRate_zero {A : ℕ} (lam mu : ℝ) (f : ApproxState A → ℝ) :
    ∑ s ∈ (approxPredFinset A (ApproxState.zero A)).erase (ApproxState.zero A),
      f s * approxRate A lam mu s (ApproxState.zero A) =
      mu * f (ApproxState.mkSucc 0 0 (Nat.zero_le A)) := by
  classical
  rw [sum_erase_approxRate_split]
  have s1_arr : (∑ s ∈ (approxPredFinset A (ApproxState.zero A)).erase (ApproxState.zero A),
      if approxArrivalTarget A s = ApproxState.zero A then f s * lam else 0) = 0 :=
    Finset.sum_eq_zero fun s _ ↦ ite_eq_right fun h ↦ by
      rw [approxArrivalTarget_eq_iff, ApproxState.zero_val] at h; omega
  have s2_srv := sum_ite_pred_single (ApproxState.zero A)
    (fun s ↦ s ≠ ApproxState.zero A ∧ approxServiceTarget A s = ApproxState.zero A)
    (fun s ↦ f s * mu) (a := ApproxState.mkSucc 0 0 (Nat.zero_le A))
    (fun h ↦ by have := congrArg (fun x : ApproxState A ↦ x.1.1) h; simp at this)
    (by simp [ApproxState.total_eq])
    (approxServiceTarget_eq_iff.mpr (Or.inr ⟨rfl, rfl⟩))
    (fun s hs ↦ by
      rw [approxServiceTarget_eq_iff, ApproxState.zero_val] at hs
      ext <;> simp <;> omega)
  rw [s1_arr, s2_srv, zero_add, mul_comm]

private lemma sum_erase_approxRate_A0 (lam mu : ℝ) (f : ApproxState 0 → ℝ) (l : ℕ) :
    ∑ s ∈ (approxPredFinset 0 (ApproxState.mkSucc 0 l (le_refl 0))).erase
        (ApproxState.mkSucc 0 l (le_refl 0)), f s * approxRate 0 lam mu s
          (ApproxState.mkSucc 0 l (le_refl 0)) =
      mu * f (ApproxState.mkSucc 0 (l + 1) (le_refl 0)) +
        if l = 0 then lam * f (ApproxState.zero 0)
        else lam * f (ApproxState.mkSucc 0 (l - 1) (le_refl 0)) := by
  classical
  set t : ApproxState 0 := ApproxState.mkSucc 0 l (le_refl 0)
  rw [sum_erase_approxRate_split]
  have hs_srv := sum_ite_pred_single t
    (fun s ↦ s ≠ ApproxState.zero 0 ∧ approxServiceTarget 0 s = t) (fun s ↦ f s * mu)
    (a := ApproxState.mkSucc 0 (l + 1) (le_refl 0))
    (fun h ↦ by
      have := congrArg (fun x : ApproxState 0 ↦ x.1.2) h
      dsimp only [t] at this; simp only [ApproxState.mkSucc_val] at this; omega)
    (by dsimp only [t]; simp only [ApproxState.total_eq, ApproxState.mkSucc_val]; omega)
    (approxServiceTarget_eq_iff.mpr (Or.inl ⟨rfl, rfl, rfl⟩))
    (fun s hs ↦ by
      have hs1 := s.2.1
      rw [approxServiceTarget_eq_iff] at hs
      dsimp only [t] at hs
      simp only [ApproxState.mkSucc_val] at hs
      ext <;> simp only [ApproxState.mkSucc_val] <;> omega)
  have hs_arr : (∑ s ∈ (approxPredFinset 0 t).erase t,
      if approxArrivalTarget 0 s = t then f s * lam else 0) =
      if l = 0 then lam * f (ApproxState.zero 0)
      else lam * f (ApproxState.mkSucc 0 (l - 1) (le_refl 0)) := by
    by_cases hl0 : l = 0
    · subst hl0
      rw [ite_eq_left rfl, mul_comm lam (f (ApproxState.zero 0))]
      exact sum_ite_pred_single t (fun s ↦ approxArrivalTarget 0 s = t) (fun s ↦ f s * lam)
        (a := ApproxState.zero 0)
        (fun h ↦ by
          have := congrArg (fun x : ApproxState 0 ↦ x.1.1) h
          dsimp only [t] at this; simp only [ApproxState.zero_val, ApproxState.mkSucc_val] at this
          omega)
        (by dsimp only [t]; simp only [ApproxState.total_eq, ApproxState.zero_val,
          ApproxState.mkSucc_val]; omega)
        (approxArrivalTarget_eq_iff.mpr (Or.inr ⟨le_rfl, rfl, rfl⟩))
        (fun s hs ↦ by
          have hs1 := s.2.1
          rw [approxArrivalTarget_eq_iff] at hs
          dsimp only [t] at hs
          simp only [ApproxState.mkSucc_val] at hs
          have h0 : s.1.1 = 0 := by omega
          ext <;> simp [h0, s.lounge_eq_zero_of_queue_zero h0])
    · rw [ite_eq_right hl0, mul_comm lam]
      exact sum_ite_pred_single t (fun s ↦ approxArrivalTarget 0 s = t) (fun s ↦ f s * lam)
        (a := ApproxState.mkSucc 0 (l - 1) (le_refl 0))
        (fun h ↦ by
          have := congrArg (fun x : ApproxState 0 ↦ x.1.2) h
          dsimp only [t] at this; simp only [ApproxState.mkSucc_val] at this; omega)
        (by dsimp only [t]; simp only [ApproxState.total_eq, ApproxState.mkSucc_val]; omega)
        (approxArrivalTarget_eq_iff.mpr
          (Or.inl ⟨Nat.zero_lt_one, rfl, by
            dsimp only [t]; simp only [ApproxState.mkSucc_val]; omega⟩))
        (fun s hs ↦ by
          have hs1 := s.2.1
          rw [approxArrivalTarget_eq_iff] at hs
          dsimp only [t] at hs
          simp only [ApproxState.mkSucc_val] at hs
          ext <;> simp only [ApproxState.mkSucc_val] <;> omega)
  rw [hs_srv, hs_arr, add_comm, mul_comm _ mu]

private lemma sum_erase_approxRate_one {A : ℕ} (hA : 1 ≤ A) (lam mu : ℝ)
    (f : ApproxState A → ℝ) (l : ℕ) :
    ∑ s ∈ (approxPredFinset A (ApproxState.mkSucc 0 l (Nat.zero_le A))).erase
        (ApproxState.mkSucc 0 l (Nat.zero_le A)),
      f s * approxRate A lam mu s (ApproxState.mkSucc 0 l (Nat.zero_le A)) =
      mu * (f (ApproxState.mkSucc 1 l hA) + f (ApproxState.mkSucc 0 (l + 1) (Nat.zero_le A))) +
        if l = 0 then lam * f (ApproxState.zero A) else 0 := by
  classical
  set t : ApproxState A := ApproxState.mkSucc 0 l (Nat.zero_le A)
  rw [sum_erase_approxRate_split]
  have hs_arr : (∑ s ∈ (approxPredFinset A t).erase t,
      if approxArrivalTarget A s = t then f s * lam else 0) =
      if l = 0 then lam * f (ApproxState.zero A) else 0 := by
    by_cases hl0 : l = 0
    · subst hl0
      rw [ite_eq_left rfl, mul_comm lam]
      exact sum_ite_pred_single t (fun s ↦ approxArrivalTarget A s = t) (fun s ↦ f s * lam)
        (a := ApproxState.zero A)
        (fun h ↦ by
          have := congrArg (fun x : ApproxState A ↦ x.1.1) h
          dsimp only [t] at this; simp only [ApproxState.zero_val, ApproxState.mkSucc_val] at this
          omega)
        (by dsimp only [t]; simp only [ApproxState.total_eq, ApproxState.zero_val,
          ApproxState.mkSucc_val]; omega)
        (approxArrivalTarget_eq_iff.mpr (Or.inr ⟨Nat.zero_le A, rfl, rfl⟩))
        (fun s hs ↦ by
          rw [approxArrivalTarget_eq_iff] at hs
          dsimp only [t] at hs; simp only [ApproxState.mkSucc_val] at hs
          have h0 : s.1.1 = 0 := by omega
          ext <;> simp [h0, s.lounge_eq_zero_of_queue_zero h0])
    · rw [ite_eq_right hl0]
      exact Finset.sum_eq_zero fun s _ ↦ ite_eq_right fun hs ↦ by
        rw [approxArrivalTarget_eq_iff] at hs
        dsimp only [t] at hs; simp only [ApproxState.mkSucc_val] at hs
        rcases hs with ⟨_, _, _⟩ | ⟨_, h1, _⟩
        · omega
        · have hs0 : s.1.1 = 0 := by omega
          have := s.lounge_eq_zero_of_queue_zero hs0
          omega
  set s_right : ApproxState A := ApproxState.mkSucc 1 l hA
  set s_up : ApproxState A := ApproxState.mkSucc 0 (l + 1) (Nat.zero_le A)
  have hs_srv : (∑ s ∈ (approxPredFinset A t).erase t,
      if s ≠ ApproxState.zero A ∧ approxServiceTarget A s = t then f s * mu else 0) =
      f s_right * mu + f s_up * mu := by
    refine (sum_eq_add_of_two (S := (approxPredFinset A t).erase t)
      (a := s_right) (b := s_up)
      (fun s ↦ if s ≠ ApproxState.zero A ∧ approxServiceTarget A s = t then f s * mu else 0)
      (Finset.mem_erase.mpr ⟨fun h ↦ by
        have := congrArg (fun x : ApproxState A ↦ x.1.1) h
        dsimp only [s_right, t] at this; simp only [ApproxState.mkSucc_val] at this; omega,
        mem_approxPredFinset_of_total_le
          (by dsimp only [s_right, t]; simp only [ApproxState.total_eq, ApproxState.mkSucc_val]
              omega)⟩)
      (Finset.mem_erase.mpr ⟨fun h ↦ by
        have := congrArg (fun x : ApproxState A ↦ x.1.2) h
        dsimp only [s_up, t] at this; simp only [ApproxState.mkSucc_val] at this; omega,
        mem_approxPredFinset_of_total_le
          (by dsimp only [s_up, t]; simp only [ApproxState.total_eq, ApproxState.mkSucc_val]
              omega)⟩)
      (fun h ↦ by
        have := congrArg (fun x : ApproxState A ↦ x.1.1) h
        dsimp only [s_right, s_up] at this; simp only [ApproxState.mkSucc_val] at this; omega)
      fun s _ hnr hnu ↦ ite_eq_right fun hc ↦ ?_).trans ?_
    · rw [approxServiceTarget_eq_iff] at hc
      dsimp only [t] at hc; simp only [ApproxState.mkSucc_val] at hc
      rcases hc with ⟨h1, _, h2⟩ | ⟨h1, h2⟩
      · exact hnu (Subtype.ext (Prod.ext
          (by dsimp only [s_up]; rw [ApproxState.mkSucc_val]; exact h1)
          (by dsimp only [s_up]; rw [ApproxState.mkSucc_val]; exact h2)))
      · exact hnr (Subtype.ext (Prod.ext
          (by dsimp only [s_right]; rw [ApproxState.mkSucc_val]; omega)
          (by dsimp only [s_right]; rw [ApproxState.mkSucc_val]; exact h2)))
    · have hcr : s_right ≠ ApproxState.zero A ∧ approxServiceTarget A s_right = t :=
        approxServiceTarget_eq_iff.mpr (Or.inr ⟨by
          dsimp only [s_right, t]; simp only [ApproxState.mkSucc_val], rfl⟩)
      have hcu : s_up ≠ ApproxState.zero A ∧ approxServiceTarget A s_up = t :=
        approxServiceTarget_eq_iff.mpr (Or.inl ⟨rfl, rfl, rfl⟩)
      rw [ite_eq_left hcr, ite_eq_left hcu]
  rw [hs_arr, hs_srv]; ring

private lemma sum_erase_approxRate_interior {A q l : ℕ} (hq2 : 2 ≤ q) (hqA : q ≤ A)
    (lam mu : ℝ) (f : ApproxState A → ℝ) :
    ∑ s ∈ (approxPredFinset A (ApproxState.mkSucc (q - 1) l (by omega))).erase
        (ApproxState.mkSucc (q - 1) l (by omega)),
      f s * approxRate A lam mu s (ApproxState.mkSucc (q - 1) l (by omega)) =
      lam * f (ApproxState.mkSucc (q - 2) l (by omega)) +
        mu * f (ApproxState.mkSucc q l hqA) := by
  classical
  set t : ApproxState A := ApproxState.mkSucc (q - 1) l (by omega)
  rw [sum_erase_approxRate_split]
  have hs_arr := sum_ite_pred_single t (fun s ↦ approxArrivalTarget A s = t) (fun s ↦ f s * lam)
    (a := ApproxState.mkSucc (q - 2) l (by omega))
    (fun h ↦ by
      have := congrArg (fun x : ApproxState A ↦ x.1.1) h
      dsimp only [t] at this; simp only [ApproxState.mkSucc_val] at this; omega)
    (by dsimp only [t]; simp only [ApproxState.total_eq, ApproxState.mkSucc_val]; omega)
    (approxArrivalTarget_eq_iff.mpr
      (Or.inr ⟨by simp only [ApproxState.mkSucc_val]; omega,
        by dsimp only [t]; simp only [ApproxState.mkSucc_val]; omega, rfl⟩))
    (fun s hs ↦ by
      rw [approxArrivalTarget_eq_iff] at hs
      dsimp only [t] at hs; simp only [ApproxState.mkSucc_val] at hs
      ext <;> simp only [ApproxState.mkSucc_val] <;> omega)
  have hs_srv := sum_ite_pred_single t
    (fun s ↦ s ≠ ApproxState.zero A ∧ approxServiceTarget A s = t) (fun s ↦ f s * mu)
    (a := ApproxState.mkSucc q l hqA)
    (fun h ↦ by
      have := congrArg (fun x : ApproxState A ↦ x.1.1) h
      dsimp only [t] at this; simp only [ApproxState.mkSucc_val] at this; omega)
    (by dsimp only [t]; simp only [ApproxState.total_eq, ApproxState.mkSucc_val]; omega)
    (approxServiceTarget_eq_iff.mpr
      (Or.inr ⟨by dsimp only [t]; simp only [ApproxState.mkSucc_val]; omega, rfl⟩))
    (fun s hs ↦ by
      rw [approxServiceTarget_eq_iff] at hs
      dsimp only [t] at hs; simp only [ApproxState.mkSucc_val] at hs
      ext <;> simp only [ApproxState.mkSucc_val] <;> omega)
  rw [hs_arr, hs_srv]; ring

private lemma sum_erase_approxRate_boundary {A : ℕ} (hA : 1 ≤ A) (lam mu : ℝ)
    (f : ApproxState A → ℝ) (l : ℕ) :
    ∑ s ∈ (approxPredFinset A (ApproxState.mkSucc A l le_rfl)).erase
        (ApproxState.mkSucc A l le_rfl),
      f s * approxRate A lam mu s (ApproxState.mkSucc A l le_rfl) =
      lam * f (ApproxState.mkSucc (A - 1) l (Nat.sub_le A 1)) +
        if 0 < l then lam * f (ApproxState.mkSucc A (l - 1) le_rfl) else 0 := by
  classical
  set t : ApproxState A := ApproxState.mkSucc A l le_rfl
  rw [sum_erase_approxRate_split]
  have hs_srv : (∑ s ∈ (approxPredFinset A t).erase t,
      if s ≠ ApproxState.zero A ∧ approxServiceTarget A s = t then f s * mu else 0) = 0 :=
    Finset.sum_eq_zero fun s _ ↦ ite_eq_right fun hs ↦ by
      have hsA := s.2.1
      rw [approxServiceTarget_eq_iff] at hs
      dsimp only [t] at hs; simp only [ApproxState.mkSucc_val] at hs
      omega
  set s_left : ApproxState A := ApproxState.mkSucc (A - 1) l (Nat.sub_le A 1)
  have hs_arr : (∑ s ∈ (approxPredFinset A t).erase t,
      if approxArrivalTarget A s = t then f s * lam else 0) =
      lam * f s_left +
        if 0 < l then lam * f (ApproxState.mkSucc A (l - 1) le_rfl) else 0 := by
    by_cases hl0 : 0 < l
    · set s_dn : ApproxState A := ApproxState.mkSucc A (l - 1) le_rfl
      rw [ite_eq_left hl0]
      refine (sum_eq_add_of_two (S := (approxPredFinset A t).erase t)
        (a := s_left) (b := s_dn)
        (fun s ↦ if approxArrivalTarget A s = t then f s * lam else 0)
        (Finset.mem_erase.mpr ⟨fun h ↦ by
          have := congrArg (fun x : ApproxState A ↦ x.1.1) h
          dsimp only [s_left, t] at this; simp only [ApproxState.mkSucc_val] at this; omega,
          mem_approxPredFinset_of_total_le
            (by dsimp only [s_left, t]; simp only [ApproxState.total_eq, ApproxState.mkSucc_val]
                omega)⟩)
        (Finset.mem_erase.mpr ⟨fun h ↦ by
          have := congrArg (fun x : ApproxState A ↦ x.1.2) h
          dsimp only [s_dn, t] at this; simp only [ApproxState.mkSucc_val] at this; omega,
          mem_approxPredFinset_of_total_le
            (by dsimp only [s_dn, t]; simp only [ApproxState.total_eq, ApproxState.mkSucc_val]
                omega)⟩)
        (fun h ↦ by
          have := congrArg (fun x : ApproxState A ↦ x.1.1) h
          dsimp only [s_left, s_dn] at this; simp only [ApproxState.mkSucc_val] at this; omega)
        fun s _ hnl hnd ↦ ite_eq_right fun hs ↦ ?_).trans ?_
      · rw [approxArrivalTarget_eq_iff] at hs
        dsimp only [t] at hs; simp only [ApproxState.mkSucc_val] at hs
        rcases hs with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
        · exact hnd (Subtype.ext (Prod.ext
            (by dsimp only [s_dn]; rw [ApproxState.mkSucc_val]; exact h1)
            (by dsimp only [s_dn]; rw [ApproxState.mkSucc_val]; omega)))
        · exact hnl (Subtype.ext (Prod.ext
            (by dsimp only [s_left]; rw [ApproxState.mkSucc_val]; omega)
            (by dsimp only [s_left]; rw [ApproxState.mkSucc_val]; exact h2)))
      · have hcl : approxArrivalTarget A s_left = t := approxArrivalTarget_eq_iff.mpr
          (Or.inr ⟨by dsimp only [s_left]; rw [ApproxState.mkSucc_val]; omega,
            by dsimp only [s_left, t]; simp only [ApproxState.mkSucc_val]; omega, rfl⟩)
        have hcd : approxArrivalTarget A s_dn = t := approxArrivalTarget_eq_iff.mpr
          (Or.inl ⟨by dsimp only [s_dn]; rw [ApproxState.mkSucc_val]; omega, rfl,
            by dsimp only [s_dn, t]; simp only [ApproxState.mkSucc_val]; omega⟩)
        rw [ite_eq_left hcl, ite_eq_left hcd]
        ring
    · rw [ite_eq_right hl0, add_zero, mul_comm lam]
      exact sum_ite_pred_single t (fun s ↦ approxArrivalTarget A s = t) (fun s ↦ f s * lam)
        (a := s_left)
        (fun h ↦ by
          have := congrArg (fun x : ApproxState A ↦ x.1.1) h
          dsimp only [s_left, t] at this; simp only [ApproxState.mkSucc_val] at this; omega)
        (by dsimp only [s_left, t]; simp only [ApproxState.total_eq, ApproxState.mkSucc_val]; omega)
        (approxArrivalTarget_eq_iff.mpr
          (Or.inr ⟨by dsimp only [s_left]; rw [ApproxState.mkSucc_val]; omega,
            by dsimp only [s_left, t]; simp only [ApproxState.mkSucc_val]; omega, rfl⟩))
        (fun s hs ↦ by
          rw [approxArrivalTarget_eq_iff] at hs
          dsimp only [t] at hs; simp only [ApproxState.mkSucc_val] at hs
          ext <;> simp only [s_left, ApproxState.mkSucc_val] <;> omega)
  rw [hs_arr, hs_srv, add_zero]

private lemma alg_bal_zero (A : ℕ) (r mu : ℝ) (hden : 1 - r ^ (A + 1) ≠ 0) :
    r * mu * (1 - r) = mu * ((1 - r) * r ^ 1 * (1 - r ^ (A + 1)) / (1 - r ^ (A + 1))) := by
  field_simp [hden]

private lemma alg_bal_A0 (r mu : ℝ) (l : ℕ) :
    (r * mu + mu) * (r ^ (l + 1) * (1 - r)) =
      mu * (r ^ (l + 2) * (1 - r)) +
        if l = 0 then r * mu * (1 - r) else r * mu * (r ^ l * (1 - r)) := by
  cases l with
  | zero => rw [ite_eq_left rfl]; ring
  | succ k => rw [ite_eq_right (Nat.succ_ne_zero k)]; ring

private lemma alg_bal_one {A : ℕ} (hA : 1 ≤ A) (r mu : ℝ) (hden : 1 - r ^ (A + 1) ≠ 0) (l : ℕ) :
    (r * mu + mu) *
      (if l = 0 then (1 - r) * r ^ 1 * (1 - r ^ (A + 1)) / (1 - r ^ (A + 1))
       else r ^ (A + l + 1) * (1 - r) ^ 2 / (1 - r ^ (A + 1))) =
      mu * ((if l = 0 then (1 - r) * r ^ 2 * (1 - r ^ A) / (1 - r ^ (A + 1))
             else r ^ (A + l + 1) * (1 - r) ^ 2 / (1 - r ^ (A + 1))) +
            r ^ (A + l + 2) * (1 - r) ^ 2 / (1 - r ^ (A + 1))) +
        if l = 0 then r * mu * (1 - r) else 0 := by
  cases l with
  | zero =>
    obtain ⟨A', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : A ≠ 0)
    simp only [↓reduceIte, add_zero]
    field_simp [hden]; ring
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero]
    field_simp [hden]; ring

private lemma alg_bal_interior_zero (k m : ℕ) (r mu : ℝ) (hden : 1 - r ^ (m + k + 3) ≠ 0) :
    (r * mu + mu) * ((1 - r) * r ^ (k + 2) * (1 - r ^ (m + 2)) / (1 - r ^ (m + k + 3))) =
      r * mu * ((1 - r) * r ^ (k + 1) * (1 - r ^ (m + 3)) / (1 - r ^ (m + k + 3))) +
      mu * ((1 - r) * r ^ (k + 3) * (1 - r ^ (m + 1)) / (1 - r ^ (m + k + 3))) := by
  field_simp [hden]; ring

private lemma alg_bal_boundary {A : ℕ} (hA : 1 ≤ A) (r mu : ℝ) (hden : 1 - r ^ (A + 1) ≠ 0)
    (l : ℕ) :
    (r * mu + mu) * (r ^ (A + l + 1) * (1 - r) ^ 2 / (1 - r ^ (A + 1))) =
      r * mu * (if l = 0 then (1 - r) * r ^ A * (1 - r ^ 2) / (1 - r ^ (A + 1))
                else r ^ (A + l + 1) * (1 - r) ^ 2 / (1 - r ^ (A + 1))) +
        if 0 < l then r * mu * (r ^ (A + l) * (1 - r) ^ 2 / (1 - r ^ (A + 1))) else 0 := by
  cases l with
  | zero =>
    obtain ⟨A', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : A ≠ 0)
    simp only [↓reduceIte, lt_irrefl, add_zero]
    field_simp [hden]; ring
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_pos]
    field_simp [hden]; ring

private lemma approxDist_bal_zero (A : ℕ) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hlt : lam < mu) :
    lam * approxStationaryDist A lam mu (ApproxState.zero A) =
      mu * approxStationaryDist A lam mu (ApproxState.mkSucc 0 0 (Nat.zero_le A)) := by
  simpa [approxStationaryDist_zero, approxStationaryDist_mkSucc_zero, loadFactor_eq,
    div_mul_cancel₀ lam hmu.ne'] using
    alg_bal_zero A (lam / mu) mu (one_sub_div_pow_ne_zero A hlam hmu hlt)

private lemma approxDist_bal_A0 {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hlt : lam < mu)
    (l : ℕ) :
    (lam + mu) * approxStationaryDist 0 lam mu (ApproxState.mkSucc 0 l (le_refl 0)) =
      mu * approxStationaryDist 0 lam mu (ApproxState.mkSucc 0 (l + 1) (le_refl 0)) +
        if l = 0 then lam * approxStationaryDist 0 lam mu (ApproxState.zero 0)
        else lam * approxStationaryDist 0 lam mu (ApproxState.mkSucc 0 (l - 1) (le_refl 0)) := by
  have hd : ∀ k : ℕ, approxStationaryDist 0 lam mu (ApproxState.mkSucc 0 k (le_refl 0)) =
      (lam / mu) ^ (k + 1) * (1 - lam / mu) := fun k ↦ by
    rw [approxStationaryDist_boundary, zero_add, pow_one, loadFactor_eq]
    field_simp [(sub_pos.mpr ((div_lt_one hmu).mpr hlt)).ne']
  rw [hd l, hd (l + 1), approxStationaryDist_zero, loadFactor_eq]
  cases l with
  | zero =>
    simpa [div_mul_cancel₀ lam hmu.ne'] using alg_bal_A0 (lam / mu) mu 0
  | succ k =>
    simpa [div_mul_cancel₀ lam hmu.ne', hd k] using alg_bal_A0 (lam / mu) mu (k + 1)

private lemma approxDist_bal_one {A : ℕ} (hA : 1 ≤ A) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hlt : lam < mu) (l : ℕ) :
    (lam + mu) * approxStationaryDist A lam mu (ApproxState.mkSucc 0 l (Nat.zero_le A)) =
      mu * (approxStationaryDist A lam mu (ApproxState.mkSucc 1 l hA) +
        approxStationaryDist A lam mu (ApproxState.mkSucc 0 (l + 1) (Nat.zero_le A))) +
        if l = 0 then lam * approxStationaryDist A lam mu (ApproxState.zero A) else 0 := by
  have hden := one_sub_div_pow_ne_zero A hlam hmu hlt
  cases l with
  | zero =>
    simpa [approxStationaryDist_zero, approxStationaryDist_mkSucc_zero,
      approxStationaryDist_mkSucc_succ, loadFactor_eq, div_mul_cancel₀ lam hmu.ne',
      show A + 1 - 1 = A by omega] using alg_bal_one hA (lam / mu) mu hden 0
  | succ k =>
    simpa [approxStationaryDist_mkSucc_succ, loadFactor_eq, div_mul_cancel₀ lam hmu.ne',
      show A + (k + 1) + 1 = A + k + 2 by omega,
      show A + (k + 1) + 2 = A + (k + 1) + 2 by omega] using
      alg_bal_one hA (lam / mu) mu hden (k + 1)

private lemma approxDist_bal_interior {A q : ℕ} (hq2 : 2 ≤ q) (hqA : q ≤ A) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hlt : lam < mu) (l : ℕ) :
    (lam + mu) * approxStationaryDist A lam mu (ApproxState.mkSucc (q - 1) l (by omega)) =
      lam * approxStationaryDist A lam mu (ApproxState.mkSucc (q - 2) l (by omega)) +
      mu * approxStationaryDist A lam mu (ApproxState.mkSucc q l hqA) := by
  cases l with
  | zero =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hq2
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hqA
    have hden : 1 - (lam / mu) ^ (m + k + 3) ≠ 0 := by
      have h := one_sub_div_pow_ne_zero A hlam hmu hlt
      rwa [show A + 1 = m + k + 3 by omega] at h
    rw [approxStationaryDist_mkSucc_zero, approxStationaryDist_mkSucc_zero,
      approxStationaryDist_mkSucc_zero, loadFactor_eq,
      show k + 2 - 1 + 1 = k + 2 by omega, show k + 2 - 2 + 1 = k + 1 by omega,
      show k + 2 + 1 = k + 3 by omega,
      show A + 1 - (k + 2 - 1) = m + 2 by omega, show A + 1 - (k + 2 - 2) = m + 3 by omega,
      show A + 1 - (k + 2) = m + 1 by omega, show A + 1 = m + k + 3 by omega]
    simpa [div_mul_cancel₀ lam hmu.ne'] using alg_bal_interior_zero k m (lam / mu) mu hden
  | succ k =>
    rw [approxStationaryDist_mkSucc_succ, approxStationaryDist_mkSucc_succ,
      approxStationaryDist_mkSucc_succ, loadFactor_eq,
      show lam = (lam / mu) * mu from (div_mul_cancel₀ lam hmu.ne').symm]
    ring

private lemma approxDist_bal_boundary {A : ℕ} (hA : 1 ≤ A) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hlt : lam < mu) (l : ℕ) :
    (lam + mu) * approxStationaryDist A lam mu (ApproxState.mkSucc A l le_rfl) =
      lam * approxStationaryDist A lam mu (ApproxState.mkSucc (A - 1) l (Nat.sub_le A 1)) +
        if 0 < l then
          lam * approxStationaryDist A lam mu (ApproxState.mkSucc A (l - 1) le_rfl)
        else 0 := by
  have hden := one_sub_div_pow_ne_zero A hlam hmu hlt
  cases l with
  | zero =>
    simpa [approxStationaryDist_boundary, approxStationaryDist_mkSucc_zero, loadFactor_eq,
      div_mul_cancel₀ lam hmu.ne', show A - 1 + 1 = A by omega,
      show A + 1 - (A - 1) = 2 by omega] using alg_bal_boundary hA (lam / mu) mu hden 0
  | succ k =>
    rw [ite_eq_left (Nat.succ_pos k), Nat.succ_sub_one, approxStationaryDist_boundary,
      approxStationaryDist_mkSucc_succ, approxStationaryDist_boundary, loadFactor_eq,
      show A + (k + 1) + 1 = A + k + 2 by omega]
    simpa [div_mul_cancel₀ lam hmu.ne', show A + (k + 1) = A + k + 1 by omega] using
      alg_bal_boundary hA (lam / mu) mu hden (k + 1)

private lemma approxStationaryDist_global_balance (A : ℕ) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hlt : lam < mu) (t : ApproxState A) :
    approxExitRate lam mu t * approxStationaryDist A lam mu t =
      ∑ s ∈ (approxPredFinset A t).erase t,
        approxStationaryDist A lam mu s * approxRate A lam mu s t := by
  rcases Nat.eq_zero_or_pos t.1.1 with hq0 | hqpos
  · have ht : t = ApproxState.zero A :=
      Subtype.ext (Prod.ext hq0 (t.lounge_eq_zero_of_queue_zero hq0))
    subst ht
    rw [sum_erase_approxRate_zero, approxExitRate_eq, ite_eq_right (fun h ↦ h rfl), add_zero]
    exact approxDist_bal_zero A hlam hmu hlt
  · have htne : t ≠ ApproxState.zero A := fun h ↦ by rw [h, ApproxState.zero_val] at hqpos; omega
    rw [approxExitRate_eq, ite_eq_left htne]
    rcases Nat.eq_zero_or_pos A with rfl | hA
    · have ht1 : t.1.1 = 1 := by have := t.2.1; omega
      have hteq : t = ApproxState.mkSucc 0 t.1.2 (le_refl 0) := by
        ext <;> simp [ApproxState.mkSucc_val, ht1]
      rw [hteq, sum_erase_approxRate_A0]
      exact approxDist_bal_A0 hlam hmu hlt t.1.2
    · by_cases hq1 : t.1.1 = 1
      · have hteq : t = ApproxState.mkSucc 0 t.1.2 (Nat.zero_le A) := by
          ext <;> simp [ApproxState.mkSucc_val, hq1]
        rw [hteq, sum_erase_approxRate_one hA]
        exact approxDist_bal_one hA hlam hmu hlt t.1.2
      · by_cases hqA : t.1.1 ≤ A
        · have hq2 : 2 ≤ t.1.1 := by omega
          have hteq : t = ApproxState.mkSucc (t.1.1 - 1) t.1.2 (by omega) :=
            Subtype.ext (Prod.ext (by simp only [ApproxState.mkSucc_val]; omega) rfl)
          rw [hteq, sum_erase_approxRate_interior hq2 hqA]
          exact approxDist_bal_interior hq2 hqA hlam hmu hlt t.1.2
        · have hqA1 : t.1.1 = A + 1 := by have := t.2.1; omega
          have hteq : t = ApproxState.mkSucc A t.1.2 le_rfl := by
            ext <;> simp [ApproxState.mkSucc_val, hqA1]
          rw [hteq, sum_erase_approxRate_boundary hA]
          exact approxDist_bal_boundary hA hlam hmu hlt t.1.2

/-- The closed-form `approxStationaryDistPMF` is invariant under `approxKernel A` when
`0 < λ < μ`. -/
theorem approxStationaryDist_invariant (A : ℕ) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hlt : lam < mu) :
    (approxKernel A hlam.le hmu.le).Invariant
      (approxStationaryDistPMF A hlam hmu hlt).toMeasure := by
  rw [approxKernel_invariant_iff]
  intro t
  have hsup : ∀ s ∉ approxPredFinset A t,
      approxStationaryDistPMF A hlam hmu hlt s * approxRowPMF hlam.le hmu.le s t = 0 :=
    fun s hs ↦ by
      rw [approxStationaryDistPMF_apply, approxRowPMF_apply,
        approxStepWeight_pred_eq_zero lam mu hs, ENNReal.ofReal_zero, mul_zero]
  rw [tsum_eq_sum hsup, approxStationaryDistPMF_apply]
  have hprod : ∀ s ∈ approxPredFinset A t,
      approxStationaryDistPMF A hlam hmu hlt s * approxRowPMF hlam.le hmu.le s t =
        ENNReal.ofReal (approxStationaryDist A lam mu s * approxStepWeight A lam mu s t) :=
    fun s _ ↦ by
      rw [approxStationaryDistPMF_apply, approxRowPMF_apply,
        ← ENNReal.ofReal_mul (approxStationaryDist_nonneg A hlam hmu hlt s)]
  rw [Finset.sum_congr rfl hprod, ← ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ mul_nonneg
    (approxStationaryDist_nonneg A hlam hmu hlt s) (approxStepWeight_nonneg hlam.le hmu.le s t))]
  congr 1
  rw [← Finset.add_sum_erase _ _ (mem_approxPredFinset_self t), approxStepWeight_def,
    ite_eq_left rfl]
  have hrest : ∑ s ∈ (approxPredFinset A t).erase t,
        approxStationaryDist A lam mu s * approxStepWeight A lam mu s t =
      (∑ s ∈ (approxPredFinset A t).erase t,
        approxStationaryDist A lam mu s * approxRate A lam mu s t) / approxUnifRate lam mu := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [approxStepWeight_def, ite_eq_right (Finset.ne_of_mem_erase hs).symm]; ring
  rw [hrest, ← approxStationaryDist_global_balance A hlam hmu hlt t]
  have hγ : approxUnifRate lam mu ≠ 0 := (approxUnifRate_pos hlam.le hmu.le).ne'
  field_simp [hγ]
  ring

/-- The unique stationary measure `stationaryApproxMeasure` equals the measure of the explicit
`PMF` `approxStationaryDistPMF`. -/
theorem stationaryApproxMeasure_eq (A : ℕ) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hlt : lam < mu) :
    (approxStationaryDistPMF A hlam hmu hlt).toMeasure =
      stationaryApproxMeasure A hlam hmu hlt :=
  stationaryApproxMeasure_unique A hlam hmu hlt inferInstance
    (approxStationaryDist_invariant A hlam hmu hlt)

/-- Stationary probability `\widetilde{\pi}_{q, l}` for `q, l : ℕ` (returning `0` if
`(q, l) ∉ ApproxState A`). -/
noncomputable def approxStateProb {A : ℕ} (π : Measure (ApproxState A)) (q l : ℕ) : ℝ :=
  if h : q ≤ A + 1 ∧ (q = 0 → l = 0) then π.real {⟨(q, l), h⟩} else 0

/-- Definitional expansion of `QueueLounge.approxStateProb`. -/
theorem approxStateProb_def {A : ℕ} (π : Measure (ApproxState A)) (q l : ℕ) :
    approxStateProb π q l =
      if h : q ≤ A + 1 ∧ (q = 0 → l = 0) then π.real {⟨(q, l), h⟩} else 0 := rfl

/-- Evaluation of `approxStateProb` on valid coordinates `(q, l)`. -/
theorem approxStateProb_of_valid {A : ℕ} (π : Measure (ApproxState A)) {q l : ℕ}
    (h : q ≤ A + 1 ∧ (q = 0 → l = 0)) :
    approxStateProb π q l = π.real {⟨(q, l), h⟩} := by
  rw [approxStateProb_def, dite_eq_left h]

@[simp, grind =]
theorem approxStateProb_of_invalid {A : ℕ} (π : Measure (ApproxState A)) {q l : ℕ}
    (h : ¬ (q ≤ A + 1 ∧ (q = 0 → l = 0))) :
    approxStateProb π q l = 0 := by
  rw [approxStateProb_def, dite_eq_right h]

/-- Nonnegativity of `approxStateProb`. -/
theorem approxStateProb_nonneg {A : ℕ} (π : Measure (ApproxState A)) (q l : ℕ) :
    0 ≤ approxStateProb π q l := by
  rw [approxStateProb_def]; split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

/-- Evaluates `approxStateProb` of `stationaryApproxMeasure` in terms of `approxStationaryDist`. -/
theorem approxStateProb_stationary_eq (A : ℕ) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hlt : lam < mu) (q l : ℕ) :
    approxStateProb (stationaryApproxMeasure A hlam hmu hlt) q l =
      if h : q ≤ A + 1 ∧ (q = 0 → l = 0) then
        approxStationaryDist A lam mu ⟨(q, l), h⟩
      else 0 := by
  rw [approxStateProb_def, ← stationaryApproxMeasure_eq A hlam hmu hlt]
  split_ifs with h
  · rw [Measure.real_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      approxStationaryDistPMF_apply,
      ENNReal.toReal_ofReal (approxStationaryDist_nonneg A hlam hmu hlt _)]
  · rfl

private lemma approxStateProb_stationary_zero_zero (A : ℕ) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hlt : lam < mu) :
    approxStateProb (stationaryApproxMeasure A hlam hmu hlt) 0 0 =
      approxStationaryDist A lam mu (ApproxState.zero A) := by
  rw [approxStateProb_stationary_eq, dite_eq_left ⟨Nat.zero_le (A + 1), fun _ ↦ rfl⟩]; rfl

private lemma approxStateProb_stationary_mkSucc (A : ℕ) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hlt : lam < mu) {q : ℕ} (hq : q ≤ A) (l : ℕ) :
    approxStateProb (stationaryApproxMeasure A hlam hmu hlt) (q + 1) l =
      approxStationaryDist A lam mu (ApproxState.mkSucc q l hq) := by
  rw [approxStateProb_stationary_eq,
    dite_eq_left ⟨Nat.succ_le_succ hq, fun h ↦ absurd h (Nat.succ_ne_zero q)⟩]
  rfl

/-- Boundary global balance equation at `(0, 0)`: `λ * π̃_{0,0} = μ * π̃_{1,0}` for `0 < λ < μ`. -/
theorem approx_balance_zero (A : ℕ) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hlt : lam < mu) :
    lam * approxStateProb (stationaryApproxMeasure A hlam hmu hlt) 0 0 =
      mu * approxStateProb (stationaryApproxMeasure A hlam hmu hlt) 1 0 := by
  rw [approxStateProb_stationary_zero_zero,
    approxStateProb_stationary_mkSucc A hlam hmu hlt (Nat.zero_le A) 0]
  exact approxDist_bal_zero A hlam hmu hlt

/-- Global balance equation at `(1, l)` for `1 ≤ A` and `0 < λ < μ`. -/
theorem approx_balance_one {A : ℕ} (hA : 1 ≤ A) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hlt : lam < mu) (l : ℕ) :
    (lam + mu) * approxStateProb (stationaryApproxMeasure A hlam hmu hlt) 1 l =
      mu * (approxStateProb (stationaryApproxMeasure A hlam hmu hlt) 2 l +
        approxStateProb (stationaryApproxMeasure A hlam hmu hlt) 1 (l + 1)) +
        if l = 0 then lam * approxStateProb (stationaryApproxMeasure A hlam hmu hlt) 0 0
        else 0 := by
  rw [approxStateProb_stationary_zero_zero,
    approxStateProb_stationary_mkSucc A hlam hmu hlt (Nat.zero_le A) l,
    approxStateProb_stationary_mkSucc A hlam hmu hlt hA l,
    approxStateProb_stationary_mkSucc A hlam hmu hlt (Nat.zero_le A) (l + 1)]
  exact approxDist_bal_one hA hlam hmu hlt l

/-- Interior global balance equation at `(q, l)` for `2 ≤ q ≤ A` and `0 < λ < μ`. -/
theorem approx_balance_interior {A q : ℕ} (hq2 : 2 ≤ q) (hqA : q ≤ A) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hlt : lam < mu) (l : ℕ) :
    (lam + mu) * approxStateProb (stationaryApproxMeasure A hlam hmu hlt) q l =
      lam * approxStateProb (stationaryApproxMeasure A hlam hmu hlt) (q - 1) l +
      mu * approxStateProb (stationaryApproxMeasure A hlam hmu hlt) (q + 1) l := by
  rw [show q = (q - 1) + 1 by omega, show (q - 1 + 1) - 1 = (q - 2) + 1 by omega,
    show (q - 1 + 1) + 1 = q + 1 by omega,
    approxStateProb_stationary_mkSucc A hlam hmu hlt (by omega) l,
    approxStateProb_stationary_mkSucc A hlam hmu hlt (by omega) l,
    approxStateProb_stationary_mkSucc A hlam hmu hlt hqA l]
  exact approxDist_bal_interior hq2 hqA hlam hmu hlt l

/-- Boundary global balance equation at `(A + 1, l)` for `1 ≤ A` and `0 < λ < μ`. -/
theorem approx_balance_boundary {A : ℕ} (hA : 1 ≤ A) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hlt : lam < mu) (l : ℕ) :
    (lam + mu) * approxStateProb (stationaryApproxMeasure A hlam hmu hlt) (A + 1) l =
      lam * approxStateProb (stationaryApproxMeasure A hlam hmu hlt) A l +
        if 0 < l then
          lam * approxStateProb (stationaryApproxMeasure A hlam hmu hlt) (A + 1) (l - 1)
        else 0 := by
  obtain ⟨A', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : A ≠ 0)
  rw [approxStateProb_stationary_mkSucc (A' + 1) hlam hmu hlt le_rfl l,
    approxStateProb_stationary_mkSucc (A' + 1) hlam hmu hlt (Nat.le_succ A') l,
    approxStateProb_stationary_mkSucc (A' + 1) hlam hmu hlt le_rfl (l - 1)]
  exact approxDist_bal_boundary hA hlam hmu hlt l

/-- Exact `A = 0` boundary balance equation at `(1, l)` (accounting for vertical arrivals and
vertical services when `q = 1 = A + 1`). -/
theorem approx_balance_A0 {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (hlt : lam < mu) (l : ℕ) :
    (lam + mu) * approxStateProb (stationaryApproxMeasure 0 hlam hmu hlt) 1 l =
      mu * approxStateProb (stationaryApproxMeasure 0 hlam hmu hlt) 1 (l + 1) +
        if l = 0 then lam * approxStateProb (stationaryApproxMeasure 0 hlam hmu hlt) 0 0
        else lam * approxStateProb (stationaryApproxMeasure 0 hlam hmu hlt) 1 (l - 1) := by
  rw [approxStateProb_stationary_zero_zero,
    approxStateProb_stationary_mkSucc 0 hlam hmu hlt (le_refl 0) l,
    approxStateProb_stationary_mkSucc 0 hlam hmu hlt (le_refl 0) (l + 1),
    approxStateProb_stationary_mkSucc 0 hlam hmu hlt (le_refl 0) (l - 1)]
  exact approxDist_bal_A0 hlam hmu hlt l

/-- Witness showing that at `A = 0` the `1 ≤ A` balance formulas at `(1, 0)` (missing vertical
service) and `(1, 1)` (with `(2, 1)` outside the state space) fail for some `0 < λ < μ`. -/
theorem exists_counterexample_approxBalance_A0 :
    ∃ (lam mu : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (hlt : lam < mu),
      let π := stationaryApproxMeasure 0 hlam hmu hlt
      (lam + mu) * approxStateProb π 1 0 ≠ lam * approxStateProb π 0 0 ∧
      (lam + mu) * approxStateProb π 1 1 ≠
        mu * (approxStateProb π 2 1 + approxStateProb π 1 2) := by
  refine ⟨1, 2, zero_lt_one, two_pos, one_lt_two, ?_⟩
  have h10 : approxStateProb
      (stationaryApproxMeasure 0 zero_lt_one two_pos one_lt_two) 1 0 = 1 / 4 := by
    rw [approxStateProb_stationary_mkSucc 0 zero_lt_one two_pos one_lt_two (le_refl 0) 0,
      approxStationaryDist_boundary, loadFactor_eq]
    norm_num
  have h00 : approxStateProb
      (stationaryApproxMeasure 0 zero_lt_one two_pos one_lt_two) 0 0 = 1 / 2 := by
    rw [approxStateProb_stationary_zero_zero 0 zero_lt_one two_pos one_lt_two,
      approxStationaryDist_zero, loadFactor_eq]
    norm_num
  have h11 : approxStateProb
      (stationaryApproxMeasure 0 zero_lt_one two_pos one_lt_two) 1 1 = 1 / 8 := by
    rw [approxStateProb_stationary_mkSucc 0 zero_lt_one two_pos one_lt_two (le_refl 0) 1,
      approxStationaryDist_boundary, loadFactor_eq]
    norm_num
  have h12 : approxStateProb
      (stationaryApproxMeasure 0 zero_lt_one two_pos one_lt_two) 1 2 = 1 / 16 := by
    rw [approxStateProb_stationary_mkSucc 0 zero_lt_one two_pos one_lt_two (le_refl 0) 2,
      approxStationaryDist_boundary, loadFactor_eq]
    norm_num
  have h21 : approxStateProb
      (stationaryApproxMeasure 0 zero_lt_one two_pos one_lt_two) 2 1 = 0 :=
    approxStateProb_of_invalid _ (by omega)
  dsimp only
  rw [h10, h00, h11, h12, h21]
  constructor <;> norm_num

private lemma sum_inv_pow_mul_one_sub {r : ℝ} (hr : r ≠ 0) (m : ℕ) :
    (∑ i ∈ Finset.range (m + 1), 1 / r ^ i) * (1 - r) = (1 - r ^ (m + 1)) / r ^ m := by
  induction m with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, add_mul, ih]; field_simp [hr]; ring

/-- Layer-0 boundary recursion formula for `1 ≤ q ≤ A` and `0 < λ < μ`:
`π̃_{q, 0} = ∑_{i=0}^{A - q + 1} ρ⁻ⁱ π̃_{A+1, 0}`. -/
theorem approx_layer0_sum_formula (A : ℕ) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hlt : lam < mu) {q : ℕ} (hq1 : 1 ≤ q) (hqA : q ≤ A) :
    approxStateProb (stationaryApproxMeasure A hlam hmu hlt) q 0 =
      ∑ i ∈ Finset.range (A - q + 2),
        (1 / (loadFactor lam mu) ^ i) *
          approxStateProb (stationaryApproxMeasure A hlam hmu hlt) (A + 1) 0 := by
  obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  rw [approxStateProb_stationary_mkSucc A hlam hmu hlt (by omega) 0,
    approxStateProb_stationary_mkSucc A hlam hmu hlt le_rfl 0,
    approxStationaryDist_mkSucc_zero, approxStationaryDist_boundary, ← Finset.sum_mul, add_zero]
  have hr0 : loadFactor lam mu ≠ 0 := (rho_mem_Ioo hlam hmu hlt).1.ne'
  have hden := one_sub_div_pow_ne_zero A hlam hmu hlt
  rw [← loadFactor_eq] at hden
  have hgeom := sum_inv_pow_mul_one_sub hr0 (A - (q' + 1) + 1)
  rw [show A - (q' + 1) + 1 + 1 = A - (q' + 1) + 2 by omega] at hgeom
  have hp : (loadFactor lam mu) ^ (A + 1) =
      (loadFactor lam mu) ^ (q' + 1) * (loadFactor lam mu) ^ (A - (q' + 1) + 1) := by
    rw [← pow_add, show q' + 1 + (A - (q' + 1) + 1) = A + 1 by omega]
  calc (1 - loadFactor lam mu) * (loadFactor lam mu) ^ (q' + 1) *
          (1 - (loadFactor lam mu) ^ (A + 1 - q')) / (1 - (loadFactor lam mu) ^ (A + 1))
      = ((1 - (loadFactor lam mu) ^ (A - (q' + 1) + 2)) /
            (loadFactor lam mu) ^ (A - (q' + 1) + 1)) *
          ((loadFactor lam mu) ^ (A + 1) * (1 - loadFactor lam mu) /
            (1 - (loadFactor lam mu) ^ (A + 1))) := by
          rw [hp, show A + 1 - q' = A - (q' + 1) + 2 by omega]; field_simp [hr0, hden]
    _ = (∑ i ∈ Finset.range (A - (q' + 1) + 2), 1 / (loadFactor lam mu) ^ i) *
          ((loadFactor lam mu) ^ (A + 1) * (1 - loadFactor lam mu) ^ 2 /
            (1 - (loadFactor lam mu) ^ (A + 1))) := by rw [← hgeom]; ring

/-- Explicit stationary formula for `π̃_{A+1, 0}` under `0 < λ < μ`. -/
theorem approx_pi_Aplus1_zero_eq (A : ℕ) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hlt : lam < mu) :
    approxStateProb (stationaryApproxMeasure A hlam hmu hlt) (A + 1) 0 =
      (loadFactor lam mu) ^ (A + 1) * (1 - loadFactor lam mu) ^ 2 /
        (1 - (loadFactor lam mu) ^ (A + 1)) := by
  rw [approxStateProb_stationary_mkSucc A hlam hmu hlt le_rfl 0,
    approxStationaryDist_boundary, add_zero]

/-- Explicit stationary formula for `π̃_{1, 1}` under `0 < λ < μ`. -/
theorem approx_pi_one_one_eq (A : ℕ) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hlt : lam < mu) :
    approxStateProb (stationaryApproxMeasure A hlam hmu hlt) 1 1 =
      (loadFactor lam mu) ^ (A + 2) * (1 - loadFactor lam mu) ^ 2 /
        (1 - (loadFactor lam mu) ^ (A + 1)) := by
  rw [approxStateProb_stationary_mkSucc A hlam hmu hlt (Nat.zero_le A) 1,
    approxStationaryDist_mkSucc_succ, add_zero]

/-- General layer recursion formula for `1 ≤ q ≤ A`, `1 ≤ l`, and `0 < λ < μ`:
`π̃_{q, l} = ∑_{i=0}^{A-q+1} ρ⁻ⁱ π̃_{A+1, l} - ∑_{i=0}^{A-q} ρ⁻ⁱ π̃_{A+1, l-1}`. -/
theorem approx_layer_succ_sum_formula (A : ℕ) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hlt : lam < mu) {q l : ℕ}
    (hq1 : 1 ≤ q) (hqA : q ≤ A) (hl : 1 ≤ l) :
    approxStateProb (stationaryApproxMeasure A hlam hmu hlt) q l =
      (∑ i ∈ Finset.range (A - q + 2),
        (1 / (loadFactor lam mu) ^ i) *
          approxStateProb (stationaryApproxMeasure A hlam hmu hlt) (A + 1) l) -
      (∑ i ∈ Finset.range (A - q + 1),
        (1 / (loadFactor lam mu) ^ i) *
          approxStateProb (stationaryApproxMeasure A hlam hmu hlt) (A + 1) (l - 1)) := by
  have hr0 : loadFactor lam mu ≠ 0 := (rho_mem_Ioo hlam hmu hlt).1.ne'
  obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  rw [Nat.succ_sub_one, approxStateProb_stationary_mkSucc A hlam hmu hlt (by omega) (l' + 1),
    approxStateProb_stationary_mkSucc A hlam hmu hlt le_rfl (l' + 1),
    approxStateProb_stationary_mkSucc A hlam hmu hlt le_rfl l',
    approxStationaryDist_mkSucc_succ, approxStationaryDist_boundary, approxStationaryDist_boundary]
  rw [show A - (q' + 1) + 2 = A - (q' + 1) + 1 + 1 by omega, Finset.sum_range_succ',
    pow_zero, div_one, one_mul]
  have hmatch : ∀ i ∈ Finset.range (A - (q' + 1) + 1),
      (1 / (loadFactor lam mu) ^ (i + 1)) *
          ((loadFactor lam mu) ^ (A + (l' + 1) + 1) * (1 - loadFactor lam mu) ^ 2 /
            (1 - (loadFactor lam mu) ^ (A + 1))) =
        (1 / (loadFactor lam mu) ^ i) *
          ((loadFactor lam mu) ^ (A + l' + 1) * (1 - loadFactor lam mu) ^ 2 /
            (1 - (loadFactor lam mu) ^ (A + 1))) := fun i _ ↦ by
    rw [show A + (l' + 1) + 1 = (A + l' + 1) + 1 by omega,
      pow_succ (loadFactor lam mu) i, pow_succ (loadFactor lam mu) (A + l' + 1)]
    field_simp [hr0]
  rw [Finset.sum_congr rfl hmatch, show A + (l' + 1) + 1 = A + l' + 2 by omega]
  ring

/-- Fraction of customers entering the lounge in the approximating system:
`∑' l : ℕ, π̃_{A+1, l} = (1 - ρ) * ρ ^ (A + 1) / (1 - ρ ^ (A + 1))`. -/
theorem approx_lounge_entry_prob (A : ℕ) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hlt : lam < mu) :
    ∑' l : ℕ, approxStateProb (stationaryApproxMeasure A hlam hmu hlt) (A + 1) l =
      (1 - loadFactor lam mu) * (loadFactor lam mu) ^ (A + 1) /
        (1 - (loadFactor lam mu) ^ (A + 1)) := by
  obtain ⟨hr0, hr1⟩ := rho_mem_Ioo hlam hmu hlt
  have h1 : ∀ l : ℕ, approxStateProb (stationaryApproxMeasure A hlam hmu hlt) (A + 1) l =
      ((loadFactor lam mu) ^ (A + 1) * (1 - loadFactor lam mu) ^ 2 /
        (1 - (loadFactor lam mu) ^ (A + 1))) * (loadFactor lam mu) ^ l := fun l ↦ by
    rw [approxStateProb_stationary_mkSucc A hlam hmu hlt le_rfl l, approxStationaryDist_boundary,
      show A + l + 1 = (A + 1) + l by omega, pow_add]
    ring
  simp_rw [h1]
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0.le hr1]
  field_simp [sub_ne_zero.mpr hr1.ne']

end StationaryDistribution

/-! ### 3. Small-ν convergence conjecture (`Conjecture 1`) -/

section ConvergenceConjecture

private lemma probMeasure_singleton_real_le_one {S : Type*} [MeasurableSpace S]
    (π : Measure S) [IsProbabilityMeasure π] (s : S) : π.real {s} ≤ 1 := by
  rw [Measure.real_def]
  have hle : π {s} ≤ 1 := (measure_mono (Set.subset_univ {s})).trans_eq measure_univ
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (hle.trans_eq ENNReal.ofReal_one.symm)

/-- Every individual state probability `stateProb π q l` of a probability measure `π` on
`ActiveState B` is at most `1`. -/
theorem stateProb_le_one {B : ℕ} (π : Measure (ActiveState B)) [IsProbabilityMeasure π]
    (q l : ℕ) : stateProb π q l ≤ 1 := by
  rw [stateProb_def]; split_ifs <;> [exact probMeasure_singleton_real_le_one π _; exact zero_le_one]

/-- Every individual state probability `approxStateProb pi0 q l` of a probability measure `pi0` on
`ApproxState A` is at most `1`. -/
theorem approxStateProb_le_one {A : ℕ} (pi0 : Measure (ApproxState A)) [IsProbabilityMeasure pi0]
    (q l : ℕ) : approxStateProb pi0 q l ≤ 1 := by
  rw [approxStateProb_def]
  split_ifs <;> [exact probMeasure_singleton_real_le_one pi0 _; exact zero_le_one]

/-- The pointwise absolute discrepancy `|π_{q, l} - π̃_{q, l}|` over `(q, l) : ℕ × ℕ` is bounded
above by `1`, ensuring that its `ℓ^∞` supremum over `ℕ × ℕ` is well-defined. -/
theorem bddAbove_abs_stateProb_sub_approx {A B : ℕ}
    (π : Measure (ActiveState B)) [IsProbabilityMeasure π]
    (pi0 : Measure (ApproxState A)) [IsProbabilityMeasure pi0] :
    BddAbove (Set.range fun s : ℕ × ℕ ↦ |stateProb π s.1 s.2 - approxStateProb pi0 s.1 s.2|) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨s, rfl⟩
  have h1 := stateProb_nonneg π s.1 s.2
  have h2 := stateProb_le_one π s.1 s.2
  have h3 := approxStateProb_nonneg pi0 s.1 s.2
  have h4 := approxStateProb_le_one pi0 s.1 s.2
  rw [abs_le]
  constructor <;> linarith

/-- Uniform `ℓ^∞` convergence of the queue–lounge stationary law as `ν → 0⁺`: under `0 < λ < μ`,
`α > 0`, and `η > 0`, setting `β = ν * η`, `A = Int.toNat ⌊η * μ / α⌋`, and
`B(ν) = Int.toNat ⌈(μ - λ) / ν - μ * β / (α * ν)⌉`, the stationary distribution `π^{(ν)}`
converges uniformly over `ℕ × ℕ` to the stationary distribution `π̃` of the `ν = 0`
approximating chain as `ν → 0⁺`. -/
def SmallNuConvergenceConjecture (lam mu alpha eta : ℝ) : Prop :=
  ∀ (hlam : 0 < lam) (hlt : lam < mu), 0 < alpha → 0 < eta →
    let hmu : 0 < mu := hlam.trans hlt
    let A : ℕ := Int.toNat ⌊eta * mu / alpha⌋
    Tendsto
      (fun nu : ℝ ↦
        if hnu : 0 < nu then
          ⨆ s : ℕ × ℕ,
            |stateProb
                (stationaryMeasure A
                  (Int.toNat (sharpIntLoungeThreshold lam mu nu alpha (nu * eta)))
                  hlam hmu hnu hlt) s.1 s.2 -
              approxStateProb (stationaryApproxMeasure A hlam hmu hlt) s.1 s.2|
        else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ))

/-- Definitional expansion of `QueueLounge.SmallNuConvergenceConjecture`. -/
theorem SmallNuConvergenceConjecture_def (lam mu alpha eta : ℝ) :
    SmallNuConvergenceConjecture lam mu alpha eta ↔
      ∀ (hlam : 0 < lam) (hlt : lam < mu), 0 < alpha → 0 < eta →
        let hmu : 0 < mu := hlam.trans hlt
        let A : ℕ := Int.toNat ⌊eta * mu / alpha⌋
        Tendsto
          (fun nu : ℝ ↦
            if hnu : 0 < nu then
              ⨆ s : ℕ × ℕ,
                |stateProb
                    (stationaryMeasure A
                      (Int.toNat (sharpIntLoungeThreshold lam mu nu alpha (nu * eta)))
                      hlam hmu hnu hlt) s.1 s.2 -
                  approxStateProb (stationaryApproxMeasure A hlam hmu hlt) s.1 s.2|
            else 0)
          (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
  Iff.rfl

end ConvergenceConjecture

end Papers.arxiv_2504_19889

end
