module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Gottesbüren, Nikolai Maas, Dominik
   Rosch, Peter Sanders, Daniel Seemaier, "Linear-Time Multilevel Graph Partitioning via Edge
   Sparsification", arXiv:2504.17615, https://arxiv.org/abs/2504.17615. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2504_17615.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Edge Sparsification, Erdős–Rényi Density Growth, and Linear-Time Multilevel Work

This module formalizes Sections 4, 4.2, and 4.3 (`sec:linear-time`, `sec:sparsification`,
`sec:complete-algorithm`, `main.tex:306-318, 386-490`) of *Linear-Time Multilevel Graph
Partitioning via Edge Sparsification* (`arXiv:2504.17615`):

## Main definitions

* `sparsificationTarget`: target coarse edge count
  `m̂ = min { τ_e * m_i, τ_d * (m_i / n_i) * n'_{i+1} }` from Algorithm 1 (`main.tex:395, 434`).
* `subsetBernoulliPMF`, `uniformSamplePMF`: exact `PMF (Finset α)` for independent edge sampling
  (`main.tex:444-447`).
* `edgesLt`, `edgesEq`, `edgesGt`, `thresholdSampleProb`, `weightedThresholdSamplePMF`: three-way
  weight partition and exact `PMF (Finset α)` for weighted threshold sampling (`main.tex:449-456`).
* `erNodes`, `erProb`, `erExpectedEdges`: the Erdős–Rényi coarsening hierarchy model
  (`main.tex:416-428`).

## Main results

* `multilevel_linear_work_bound`, `algorithm1_expected_edge_bound`,
  `algorithm1_expected_linear_work`, `complete_algorithm_linear_work`: geometric series and
  Algorithm 1 `O(n + m)` expected total work bounds (`main.tex:226, 315-317, 388-406, 483-484`).
* `multilevel_log_depth_bound`, `multilevel_n_add_m_log_n_bound`: logarithmic hierarchy depth and
  `O(n + m log n)` work bound under geometric node reduction alone (`main.tex:315-316`).
* `uniformSample_expected_card`: exact expected edge count `𝔼[|E_{i+1}|] = m̂` for uniform edge
  sampling (`main.tex:446`).
* `exists_weight_threshold`, `weightedThresholdSample_expected_card`,
  `weightedThresholdSample_support_subset`: threshold existence, exact expected edge count `m̂`,
  and heavy-edge retention guarantee for weighted threshold sampling (`main.tex:451-455`).
* `erNodes_succ`, `erProb_succ`, `er_expectedEdges_ratio_eq`, `erProb_tendsto_zero`,
  `erNodes_tendsto_atTop`, `er_expectedEdges_ratio_tendsto_one`: exact recurrence and asymptotic
  convergence `𝔼[m_{i+1}] / 𝔼[m_i] → 1` across `Θ(log n₀)` levels (`main.tex:418-427`).
* `contraction_density_increase_witness`: concrete 5-vertex witness (analogous to Figure 2,
  `main.tex:408-415`) showing that cluster contraction can strictly increase average degree.
-/

public section

open Finset Filter SimpleGraph

namespace Papers.arxiv_2504_17615

/-! ### Geometric Series and Multilevel Work Bounds -/

section RuntimeBounds

/-- Target edge count `m̂ := min { τ_e * m_i, τ_d * (m_i / n_i) * n'_{i+1} }` in Algorithm 1
(`main.tex:395, 434`). -/
noncomputable def sparsificationTarget (τ_e τ_d n_i m_i n_next : ℝ) : ℝ :=
  min (τ_e * m_i) (τ_d * (m_i / n_i) * n_next)

/-- Geometric decay upper bound on a finite sum: if `0 ≤ a_0`, `0 ≤ r < 1`, and
`a (i + 1) ≤ r * a i` for all `i + 1 < ℓ`, then `∑_{i < ℓ} a i ≤ a 0 / (1 - r)`. -/
theorem sum_le_div_one_sub_of_geom_decay {ℓ : ℕ} {a : ℕ → ℝ} {r : ℝ}
    (ha0 : 0 ≤ a 0) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hstep : ∀ i : ℕ, i + 1 < ℓ → a (i + 1) ≤ r * a i) :
    ∑ i ∈ Finset.range ℓ, a i ≤ a 0 / (1 - r) := by
  have hpoint : ∀ i : ℕ, i < ℓ → a i ≤ r ^ i * a 0 := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hprev := ih (Nat.lt_of_succ_lt hk)
      calc
        a (k + 1) ≤ r * a k := hstep k hk
        _ ≤ r * (r ^ k * a 0) := mul_le_mul_of_nonneg_left hprev hr0
        _ = r ^ (k + 1) * a 0 := by rw [pow_succ']; ring
  have hsum_le : ∑ i ∈ Finset.range ℓ, a i ≤ (∑ i ∈ Finset.range ℓ, r ^ i) * a 0 := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi ↦ hpoint i (Finset.mem_range.mp hi)
  have hgeom : ∑ i ∈ Finset.range ℓ, r ^ i ≤ 1 / (1 - r) := by
    rw [geom_sum_eq (ne_of_lt hr1)]
    have h1r : 0 < 1 - r := by linarith
    have hr1' : r - 1 ≠ 0 := by linarith
    have hrpow : 0 ≤ r ^ ℓ := pow_nonneg hr0 ℓ
    have heq : (r ^ ℓ - 1) / (r - 1) = (1 - r ^ ℓ) / (1 - r) := by
      field_simp
      ring
    rw [heq]
    exact div_le_div_of_nonneg_right (by linarith) h1r.le
  calc
    ∑ i ∈ Finset.range ℓ, a i ≤ (∑ i ∈ Finset.range ℓ, r ^ i) * a 0 := hsum_le
    _ ≤ (1 / (1 - r)) * a 0 := mul_le_mul_of_nonneg_right hgeom ha0
    _ = a 0 / (1 - r) := by ring

/-- Linear total work bound for a multilevel hierarchy with geometric node and edge reduction
(`main.tex:311-317`): if `V_{i+1} ≤ γ V_i` and `E_{i+1} ≤ β E_i` with `0 ≤ γ, β < 1`, then
`∑_{i < ℓ} (V_i + E_i) ≤ V_0 / (1 - γ) + E_0 / (1 - β)`. -/
theorem multilevel_linear_work_bound {ℓ : ℕ} {V_sz E_sz : ℕ → ℝ} {γ β : ℝ}
    (hV0 : 0 ≤ V_sz 0) (hE0 : 0 ≤ E_sz 0)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hVstep : ∀ i : ℕ, i + 1 < ℓ → V_sz (i + 1) ≤ γ * V_sz i)
    (hEstep : ∀ i : ℕ, i + 1 < ℓ → E_sz (i + 1) ≤ β * E_sz i) :
    ∑ i ∈ Finset.range ℓ, (V_sz i + E_sz i) ≤ V_sz 0 / (1 - γ) + E_sz 0 / (1 - β) := by
  rw [Finset.sum_add_distrib]
  exact add_le_add
    (sum_le_div_one_sub_of_geom_decay hV0 hγ0 hγ1 hVstep)
    (sum_le_div_one_sub_of_geom_decay hE0 hβ0 hβ1 hEstep)

/-- Logarithmic hierarchy depth bound under geometric node reduction (`main.tex:315-316`):
if `0 < γ < 1`, `1 ≤ V_sz (ℓ - 1)`, `V_sz 0 ≥ 1`, and `V_sz (i + 1) ≤ γ * V_sz i`, then
`ℓ - 1 ≤ log(V_sz 0) / log(1 / γ)`. -/
theorem multilevel_log_depth_bound {ℓ : ℕ} {V_sz : ℕ → ℝ} {γ : ℝ}
    (hℓ : 1 ≤ ℓ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hVlast : 1 ≤ V_sz (ℓ - 1))
    (hVstep : ∀ i : ℕ, i + 1 < ℓ → V_sz (i + 1) ≤ γ * V_sz i) :
    ((ℓ - 1 : ℕ) : ℝ) ≤ Real.log (V_sz 0) / Real.log (1 / γ) := by
  have hpoint : ∀ i : ℕ, i < ℓ → V_sz i ≤ γ ^ i * V_sz 0 := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      calc
        V_sz (k + 1) ≤ γ * V_sz k := hVstep k hk
        _ ≤ γ * (γ ^ k * V_sz 0) := mul_le_mul_of_nonneg_left (ih (Nat.lt_of_succ_lt hk)) hγ0.le
        _ = γ ^ (k + 1) * V_sz 0 := by rw [pow_succ']; ring
  have hlast_le : 1 ≤ γ ^ (ℓ - 1) * V_sz 0 := le_trans hVlast (hpoint (ℓ - 1) (by omega))
  have hpow_pos : 0 < γ ^ (ℓ - 1) := pow_pos hγ0 (ℓ - 1)
  have hV0_pos : 0 < V_sz 0 := by
    by_contra hle
    have h0 : V_sz 0 ≤ 0 := not_lt.mp hle
    have : γ ^ (ℓ - 1) * V_sz 0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hpow_pos.le h0
    linarith
  have hinv_le : (1 / γ) ^ (ℓ - 1) ≤ V_sz 0 := by
    rw [one_div, inv_pow, inv_le_comm₀ hpow_pos hV0_pos]
    rw [← div_le_iff₀ hV0_pos] at hlast_le
    simpa [one_div] using hlast_le
  have hlog_inv_pos : 0 < Real.log (1 / γ) := Real.log_pos ((one_lt_div hγ0).mpr hγ1)
  have hlog_le : Real.log ((1 / γ) ^ (ℓ - 1)) ≤ Real.log (V_sz 0) :=
    Real.log_le_log (pow_pos (one_div_pos.mpr hγ0) _) hinv_le
  rw [Real.log_pow] at hlog_le
  exact (le_div_iff₀ hlog_inv_pos).mpr hlog_le

/-- `O(n + m log n)` total work bound under geometric node reduction without edge sparsification
(`main.tex:315-316`): when `V_{i+1} ≤ γ V_i` and `E_i ≤ E_0`, the hierarchy sum satisfies
`∑_{i < ℓ} (V_i + E_i) ≤ V_0 / (1 - γ) + (1 + log(V_0) / log(1 / γ)) * E_0`. -/
theorem multilevel_n_add_m_log_n_bound {ℓ : ℕ} {V_sz E_sz : ℕ → ℝ} {γ : ℝ}
    (hℓ : 1 ≤ ℓ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hV0 : 0 ≤ V_sz 0) (hE0 : 0 ≤ E_sz 0)
    (hVlast : 1 ≤ V_sz (ℓ - 1))
    (hVstep : ∀ i : ℕ, i + 1 < ℓ → V_sz (i + 1) ≤ γ * V_sz i)
    (hEle : ∀ i : ℕ, i < ℓ → E_sz i ≤ E_sz 0) :
    ∑ i ∈ Finset.range ℓ, (V_sz i + E_sz i) ≤
      V_sz 0 / (1 - γ) + (1 + Real.log (V_sz 0) / Real.log (1 / γ)) * E_sz 0 := by
  rw [Finset.sum_add_distrib]
  have hVsum := sum_le_div_one_sub_of_geom_decay hV0 hγ0.le hγ1 hVstep
  have hdepth := multilevel_log_depth_bound hℓ hγ0 hγ1 hVlast hVstep
  have hEsum : ∑ i ∈ Finset.range ℓ, E_sz i ≤ (ℓ : ℝ) * E_sz 0 := by
    calc
      ∑ i ∈ Finset.range ℓ, E_sz i ≤ ∑ _i ∈ Finset.range ℓ, E_sz 0 :=
        Finset.sum_le_sum fun i hi ↦ hEle i (Finset.mem_range.mp hi)
      _ = (ℓ : ℝ) * E_sz 0 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hℓ_eq : (ℓ : ℝ) = 1 + ((ℓ - 1 : ℕ) : ℝ) := by
    have : ℓ = 1 + (ℓ - 1) := by omega
    exact_mod_cast this
  have hEbound : (ℓ : ℝ) * E_sz 0 ≤
      (1 + Real.log (V_sz 0) / Real.log (1 / γ)) * E_sz 0 := by
    rw [hℓ_eq]
    exact mul_le_mul_of_nonneg_right (by linarith) hE0
  linarith

/-- Single-step expected edge count bound for Algorithm 1 (`alg:coarsening`, `main.tex:388-406`):
whether sparsification triggers (`m'_{i+1} > ρ m̂`, yielding expected edge count `m̂`) or not
(`m'_{i+1} ≤ ρ m̂`), the resulting expected edge count is at most
`min (ρ * τ_e) (ρ * τ_d * γ) * m_i`. -/
theorem algorithm1_expected_edge_bound
    {τ_e τ_d ρ γ n_i m_i n_next m_next_pre m_next_exp : ℝ}
    (hρ : 1 ≤ ρ) (hτe : 0 ≤ τ_e) (hτd : 0 ≤ τ_d)
    (hn : 0 < n_i) (hm : 0 ≤ m_i) (hn_next : 0 ≤ n_next)
    (hnode : n_next ≤ γ * n_i)
    (hAlg : (ρ * sparsificationTarget τ_e τ_d n_i m_i n_next < m_next_pre ∧
        m_next_exp ≤ sparsificationTarget τ_e τ_d n_i m_i n_next) ∨
      (m_next_pre ≤ ρ * sparsificationTarget τ_e τ_d n_i m_i n_next ∧
        m_next_exp ≤ m_next_pre)) :
    m_next_exp ≤ min (ρ * τ_e) (ρ * τ_d * γ) * m_i := by
  set mHat := sparsificationTarget τ_e τ_d n_i m_i n_next
  have hmHat_nonneg : 0 ≤ mHat := le_min (mul_nonneg hτe hm) (by positivity)
  have hmHat_le_e : mHat ≤ τ_e * m_i := min_le_left _ _
  have hmHat_le_d : mHat ≤ τ_d * γ * m_i := by
    have h1 : mHat ≤ τ_d * (m_i / n_i) * n_next := min_le_right _ _
    have h2 : τ_d * (m_i / n_i) * n_next ≤ τ_d * (m_i / n_i) * (γ * n_i) :=
      mul_le_mul_of_nonneg_left hnode (by positivity)
    have h3 : τ_d * (m_i / n_i) * (γ * n_i) = τ_d * γ * m_i := by
      field_simp
    linarith
  have hmHat_bound : m_next_exp ≤ ρ * mHat := by
    rcases hAlg with ⟨_, hle⟩ | ⟨hpre, hle⟩
    · exact le_trans hle (le_mul_of_one_le_left hmHat_nonneg hρ)
    · exact le_trans hle hpre
  have hρ0 : 0 ≤ ρ := by linarith
  have hle1 : ρ * mHat ≤ ρ * τ_e * m_i := by
    calc ρ * mHat ≤ ρ * (τ_e * m_i) := mul_le_mul_of_nonneg_left hmHat_le_e hρ0
    _ = ρ * τ_e * m_i := by ring
  have hle2 : ρ * mHat ≤ ρ * τ_d * γ * m_i := by
    calc ρ * mHat ≤ ρ * (τ_d * γ * m_i) := mul_le_mul_of_nonneg_left hmHat_le_d hρ0
    _ = ρ * τ_d * γ * m_i := by ring
  rw [min_mul_of_nonneg _ _ hm]
  exact le_trans hmHat_bound (le_min hle1 hle2)

/-- Expected linear total work across an `ℓ`-level Algorithm 1 hierarchy (`main.tex:226, 388-406`):
when `0 ≤ γ < 1` and `β := min (ρ * τ_e) (ρ * τ_d * γ) < 1`, the sum of expected node and edge
counts across all levels is bounded linearly in `n + m`:
`∑_{i < ℓ} (V_i + E_i) ≤ V_0 / (1 - γ) + E_0 / (1 - β)`. -/
theorem algorithm1_expected_linear_work
    {ℓ : ℕ} {V_sz E_sz E_pre : ℕ → ℝ} {τ_e τ_d ρ γ : ℝ}
    (hℓ : 1 ≤ ℓ) (hρ : 1 ≤ ρ) (hτe : 0 ≤ τ_e) (hτd : 0 ≤ τ_d)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hβ1 : min (ρ * τ_e) (ρ * τ_d * γ) < 1)
    (hVpos : ∀ i : ℕ, i < ℓ → 0 < V_sz i)
    (hE0 : ∀ i : ℕ, i < ℓ → 0 ≤ E_sz i)
    (hVstep : ∀ i : ℕ, i + 1 < ℓ → V_sz (i + 1) ≤ γ * V_sz i)
    (hAlg : ∀ i : ℕ, i + 1 < ℓ →
      (ρ * sparsificationTarget τ_e τ_d (V_sz i) (E_sz i) (V_sz (i + 1)) < E_pre (i + 1) ∧
          E_sz (i + 1) ≤ sparsificationTarget τ_e τ_d (V_sz i) (E_sz i) (V_sz (i + 1))) ∨
        (E_pre (i + 1) ≤ ρ * sparsificationTarget τ_e τ_d (V_sz i) (E_sz i) (V_sz (i + 1)) ∧
          E_sz (i + 1) ≤ E_pre (i + 1))) :
    ∑ i ∈ Finset.range ℓ, (V_sz i + E_sz i) ≤
      V_sz 0 / (1 - γ) + E_sz 0 / (1 - min (ρ * τ_e) (ρ * τ_d * γ)) := by
  have hℓpos : 0 < ℓ := by omega
  have hβ0 : 0 ≤ min (ρ * τ_e) (ρ * τ_d * γ) :=
    le_min (by positivity) (by positivity)
  refine multilevel_linear_work_bound (hVpos 0 hℓpos).le (hE0 0 hℓpos) hγ0 hγ1 hβ0 hβ1
    hVstep fun i hi ↦ ?_
  exact algorithm1_expected_edge_bound hρ hτe hτd (hVpos i (Nat.lt_of_succ_lt hi))
    (hE0 i (Nat.lt_of_succ_lt hi)) (hVpos (i + 1) hi).le (hVstep i hi) (hAlg i hi)

/-- Complete algorithm linear work including initial partitioning (`main.tex:483-484`):
if coarsening and refinement work is bounded by `C₁ * (V_0 / (1 - γ) + E_0 / (1 - β))` and
initial recursive bipartitioning takes `C₂ * k * log k` with `k * log k ≤ C₃ * (V_0 + E_0)`, then
total expected work is linear in `V_0 + E_0`. -/
theorem complete_algorithm_linear_work
    {ℓ : ℕ} {V_sz E_sz : ℕ → ℝ} {γ β k C₁ C₂ C₃ : ℝ}
    (hV0 : 0 ≤ V_sz 0) (hE0 : 0 ≤ E_sz 0)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hC1 : 0 ≤ C₁) (hC2 : 0 ≤ C₂)
    (hklog : k * Real.log k ≤ C₃ * (V_sz 0 + E_sz 0))
    (hVstep : ∀ i : ℕ, i + 1 < ℓ → V_sz (i + 1) ≤ γ * V_sz i)
    (hEstep : ∀ i : ℕ, i + 1 < ℓ → E_sz (i + 1) ≤ β * E_sz i) :
    C₁ * (∑ i ∈ Finset.range ℓ, (V_sz i + E_sz i)) + C₂ * (k * Real.log k) ≤
      (C₁ * max (1 / (1 - γ)) (1 / (1 - β)) + C₂ * C₃) * (V_sz 0 + E_sz 0) := by
  have hml := multilevel_linear_work_bound hV0 hE0 hγ0 hγ1 hβ0 hβ1 hVstep hEstep
  set M := max (1 / (1 - γ)) (1 / (1 - β))
  have h1 : V_sz 0 / (1 - γ) ≤ M * V_sz 0 := by
    rw [div_eq_mul_inv, ← one_div, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_max_left (1 / (1 - γ)) (1 / (1 - β))) hV0
  have h2 : E_sz 0 / (1 - β) ≤ M * E_sz 0 := by
    rw [div_eq_mul_inv, ← one_div, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_max_right (1 / (1 - γ)) (1 / (1 - β))) hE0
  have h3 : ∑ i ∈ Finset.range ℓ, (V_sz i + E_sz i) ≤ M * (V_sz 0 + E_sz 0) := by linarith
  have h4 : C₁ * (∑ i ∈ Finset.range ℓ, (V_sz i + E_sz i)) ≤ C₁ * (M * (V_sz 0 + E_sz 0)) :=
    mul_le_mul_of_nonneg_left h3 hC1
  have h5 : C₂ * (k * Real.log k) ≤ C₂ * (C₃ * (V_sz 0 + E_sz 0)) :=
    mul_le_mul_of_nonneg_left hklog hC2
  linarith

end RuntimeBounds

/-! ### Uniform Edge Sampling and Weighted Threshold Sampling (`PMF`) -/

section Sampling

variable {α : Type*} [DecidableEq α]

/-- Independent Bernoulli weight `p^|S| (1 - p)^|E \ S|` for `S ⊆ E`, and `0` otherwise. -/
noncomputable def subsetBernoulliWeight (E : Finset α) (p : ℝ) (S : Finset α) : ℝ :=
  if S ⊆ E then p ^ S.card * (1 - p) ^ (E \ S).card else 0

/-- `subsetBernoulliWeight` is nonnegative when `p ∈ [0, 1]`. -/
theorem subsetBernoulliWeight_nonneg (E : Finset α) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset α) : 0 ≤ subsetBernoulliWeight E p S := by
  unfold subsetBernoulliWeight
  split_ifs
  · exact mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)
  · exact le_rfl

/-- Total mass of `subsetBernoulliWeight` over `E.powerset` equals `1`. -/
theorem sum_subsetBernoulliWeight_eq_one (E : Finset α) (p : ℝ) :
    ∑ S ∈ E.powerset, subsetBernoulliWeight E p S = 1 := by
  induction E using Finset.induction with
  | empty =>
    simp [subsetBernoulliWeight]
  | @insert a E ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 : ∑ S ∈ E.powerset, subsetBernoulliWeight (insert a E) p S =
          (1 - p) * ∑ S ∈ E.powerset, subsetBernoulliWeight E p S := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        have hSE : S ⊆ E := Finset.mem_powerset.mp hS
        have haS : a ∉ S := fun h ↦ ha (hSE h)
        have hsub : S ⊆ insert a E := hSE.trans (Finset.subset_insert a E)
        have hsdiff : insert a E \ S = insert a (E \ S) := Finset.insert_sdiff_of_notMem E haS
        have ha_sdiff : a ∉ E \ S := fun h ↦ ha (Finset.mem_sdiff.mp h).1
        simp only [subsetBernoulliWeight, hsub, hSE, ↓reduceIte, hsdiff,
          Finset.card_insert_of_notMem ha_sdiff, pow_succ']
        ring
      have h2 : ∑ S ∈ E.powerset.image (insert a), subsetBernoulliWeight (insert a E) p S =
          p * ∑ S ∈ E.powerset, subsetBernoulliWeight E p S := by
        rw [Finset.sum_image]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S hS ↦ ?_
          have hSE : S ⊆ E := Finset.mem_powerset.mp hS
          have haS : a ∉ S := fun h ↦ ha (hSE h)
          have hsub : insert a S ⊆ insert a E := Finset.insert_subset_insert a hSE
          have hsdiff : insert a E \ insert a S = E \ S := by
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hxE, hnot⟩
              · exact (hnot (Or.inl rfl)).elim
              · exact ⟨hxE, fun hxS ↦ hnot (Or.inr hxS)⟩
            · rintro ⟨hxE, hxS⟩
              refine ⟨Or.inr hxE, ?_⟩
              rintro (rfl | h)
              · exact ha hxE
              · exact hxS h
          simp only [subsetBernoulliWeight, hsub, hSE, ↓reduceIte, hsdiff,
            Finset.card_insert_of_notMem haS, pow_succ']
          ring
        · intro S₁ hS₁ S₂ hS₂ hEq
          have ha1 : a ∉ S₁ := fun h ↦ ha (Finset.mem_powerset.mp hS₁ h)
          have ha2 : a ∉ S₂ := fun h ↦ ha (Finset.mem_powerset.mp hS₂ h)
          have := congrArg (fun T ↦ T.erase a) hEq
          simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
      rw [h1, h2, ih]
      ring
    · rw [Finset.disjoint_left]
      intro S hS₁ hS₂
      obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hS₂
      exact ha (Finset.mem_powerset.mp hS₁ (Finset.mem_insert_self a T))

/-- Expected cardinality of a Bernoulli-sampled subset of `E` equals `|E| * p`. -/
theorem sum_card_mul_subsetBernoulliWeight (E : Finset α) (p : ℝ) :
    ∑ S ∈ E.powerset, (S.card : ℝ) * subsetBernoulliWeight E p S = (E.card : ℝ) * p := by
  induction E using Finset.induction with
  | empty =>
    simp [subsetBernoulliWeight]
  | @insert a E ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 : ∑ S ∈ E.powerset, (S.card : ℝ) * subsetBernoulliWeight (insert a E) p S =
          (1 - p) * ∑ S ∈ E.powerset, (S.card : ℝ) * subsetBernoulliWeight E p S := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        have hSE : S ⊆ E := Finset.mem_powerset.mp hS
        have haS : a ∉ S := fun h ↦ ha (hSE h)
        have hsub : S ⊆ insert a E := hSE.trans (Finset.subset_insert a E)
        have hsdiff : insert a E \ S = insert a (E \ S) := Finset.insert_sdiff_of_notMem E haS
        have ha_sdiff : a ∉ E \ S := fun h ↦ ha (Finset.mem_sdiff.mp h).1
        simp only [subsetBernoulliWeight, hsub, hSE, ↓reduceIte, hsdiff,
          Finset.card_insert_of_notMem ha_sdiff, pow_succ']
        ring
      have h2 : ∑ S ∈ E.powerset.image (insert a),
            (S.card : ℝ) * subsetBernoulliWeight (insert a E) p S =
          p * ((∑ S ∈ E.powerset, (S.card : ℝ) * subsetBernoulliWeight E p S) +
            ∑ S ∈ E.powerset, subsetBernoulliWeight E p S) := by
        rw [Finset.sum_image]
        · rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun S hS ↦ ?_
          have hSE : S ⊆ E := Finset.mem_powerset.mp hS
          have haS : a ∉ S := fun h ↦ ha (hSE h)
          have hsub : insert a S ⊆ insert a E := Finset.insert_subset_insert a hSE
          have hsdiff : insert a E \ insert a S = E \ S := by
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hxE, hnot⟩
              · exact (hnot (Or.inl rfl)).elim
              · exact ⟨hxE, fun hxS ↦ hnot (Or.inr hxS)⟩
            · rintro ⟨hxE, hxS⟩
              refine ⟨Or.inr hxE, ?_⟩
              rintro (rfl | h)
              · exact ha hxE
              · exact hxS h
          simp only [subsetBernoulliWeight, hsub, hSE, ↓reduceIte, hsdiff,
            Finset.card_insert_of_notMem haS, Nat.cast_add, Nat.cast_one, pow_succ']
          ring
        · intro S₁ hS₁ S₂ hS₂ hEq
          have ha1 : a ∉ S₁ := fun h ↦ ha (Finset.mem_powerset.mp hS₁ h)
          have ha2 : a ∉ S₂ := fun h ↦ ha (Finset.mem_powerset.mp hS₂ h)
          have := congrArg (fun T ↦ T.erase a) hEq
          simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
      rw [h1, h2, ih, sum_subsetBernoulliWeight_eq_one, Finset.card_insert_of_notMem ha,
        Nat.cast_add, Nat.cast_one]
      ring
    · rw [Finset.disjoint_left]
      intro S hS₁ hS₂
      obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hS₂
      exact ha (Finset.mem_powerset.mp hS₁ (Finset.mem_insert_self a T))

/-- Probability mass function on `Finset α` sampling each element of `E` independently with
probability `p ∈ [0, 1]`. -/
noncomputable def subsetBernoulliPMF (E : Finset α) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    PMF (Finset α) :=
  ⟨fun S ↦ ENNReal.ofReal (subsetBernoulliWeight E p S), by
    have hfin : ∀ S ∉ E.powerset, ENNReal.ofReal (subsetBernoulliWeight E p S) = 0 := by
      intro S hS
      have hnot : ¬ S ⊆ E := fun h ↦ hS (Finset.mem_powerset.mpr h)
      simp [subsetBernoulliWeight, hnot]
    have hsum_eq : ∑ S ∈ E.powerset, ENNReal.ofReal (subsetBernoulliWeight E p S) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun S _ ↦ subsetBernoulliWeight_nonneg E hp0 hp1 S),
        sum_subsetBernoulliWeight_eq_one, ENNReal.ofReal_one]
    rw [← hsum_eq]
    exact hasSum_sum_of_ne_finset_zero hfin⟩

/-- Real probability mass evaluation for `subsetBernoulliPMF`. -/
theorem subsetBernoulliPMF_toReal (E : Finset α) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset α) :
    (subsetBernoulliPMF E p hp0 hp1 S).toReal = subsetBernoulliWeight E p S := by
  exact ENNReal.toReal_ofReal (subsetBernoulliWeight_nonneg E hp0 hp1 S)

/-- Uniform random edge sampling (`main.tex:444-447`): each edge in `E` is kept independently with
probability `p = m̂ / |E|`. -/
noncomputable def uniformSamplePMF (E : Finset α) (mHat : ℝ) (h0 : 0 ≤ mHat)
    (hle : mHat ≤ (E.card : ℝ)) : PMF (Finset α) :=
  subsetBernoulliPMF E (mHat / (E.card : ℝ))
    (div_nonneg h0 (Nat.cast_nonneg _))
    (by
      rcases eq_or_lt_of_le (Nat.zero_le E.card) with hE0 | hEpos
      · have h0' : (E.card : ℝ) = 0 := by rw [← hE0]; simp
        rw [h0', div_zero]; norm_num
      · exact (div_le_one (Nat.cast_pos.mpr hEpos)).mpr hle)

/-- Uniform sampling yields expected edge count `𝔼[|S|] = m̂` (`main.tex:446`). -/
theorem uniformSample_expected_card (E : Finset α) (hE : E.Nonempty) (mHat : ℝ)
    (h0 : 0 ≤ mHat) (hle : mHat ≤ (E.card : ℝ)) :
    ∑ S ∈ E.powerset, (S.card : ℝ) * (uniformSamplePMF E mHat h0 hle S).toReal = mHat := by
  have hne : (E.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hE.card_pos.ne'
  have hcongr : ∑ S ∈ E.powerset, (S.card : ℝ) * (uniformSamplePMF E mHat h0 hle S).toReal =
      ∑ S ∈ E.powerset, (S.card : ℝ) * subsetBernoulliWeight E (mHat / (E.card : ℝ)) S := by
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [uniformSamplePMF, subsetBernoulliPMF_toReal]
  rw [hcongr, sum_card_mul_subsetBernoulliWeight, mul_div_cancel₀ _ hne]

end Sampling

/-! ### Weighted Threshold Sampling -/

section ThresholdBuckets

variable {α : Type*}

/-- Edges with weight strictly below threshold `ω_t` (`E^{'<}`, `main.tex:453`). -/
def edgesLt (E : Finset α) (ω : α → ℕ) (ω_t : ℕ) : Finset α :=
  E.filter fun e ↦ ω e < ω_t

/-- Edges with weight equal to threshold `ω_t` (`E^{'=}`, `main.tex:453`). -/
def edgesEq (E : Finset α) (ω : α → ℕ) (ω_t : ℕ) : Finset α :=
  E.filter fun e ↦ ω e = ω_t

/-- Edges with weight strictly above threshold `ω_t` (`E^{'>}`, `main.tex:453`). -/
def edgesGt (E : Finset α) (ω : α → ℕ) (ω_t : ℕ) : Finset α :=
  E.filter fun e ↦ ω_t < ω e

/-- The three weight-threshold buckets `E^{'<}, E^{'=}, E^{'>}` are pairwise disjoint. -/
theorem edgesLt_eq_gt_pairwiseDisjoint (E : Finset α) (ω : α → ℕ) (ω_t : ℕ) :
    Disjoint (edgesLt E ω ω_t) (edgesEq E ω ω_t) ∧
    Disjoint (edgesLt E ω ω_t) (edgesGt E ω ω_t) ∧
    Disjoint (edgesEq E ω ω_t) (edgesGt E ω ω_t) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [Finset.disjoint_left] <;>
    intro e h1 h2 <;> simp only [edgesLt, edgesEq, edgesGt, Finset.mem_filter] at h1 h2 <;> omega

/-- The union of `E^{'<}, E^{'=}, E^{'>}` is `E` (`main.tex:453`). -/
theorem edgesLt_union_edgesEq_union_edgesGt [DecidableEq α] (E : Finset α) (ω : α → ℕ) (ω_t : ℕ) :
    edgesLt E ω ω_t ∪ edgesEq E ω ω_t ∪ edgesGt E ω ω_t = E := by
  ext e
  simp only [Finset.mem_union, edgesLt, edgesEq, edgesGt, Finset.mem_filter]
  constructor
  · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  · intro he
    rcases lt_trichotomy (ω e) ω_t with hlt | heq | hgt
    · exact Or.inl (Or.inl ⟨he, hlt⟩)
    · exact Or.inl (Or.inr ⟨he, heq⟩)
    · exact Or.inr ⟨he, hgt⟩

/-- Existence of a weight threshold `ω_t` (`main.tex:451`): for every finite edge set `E` and target
`0 < m̂ ≤ |E|`, there exists a weight `ω_t` achieved in `E` with
`|E^{'>}| ≤ m̂ ≤ |E^{'>}| + |E^{'=}|`. -/
theorem exists_weight_threshold (E : Finset α) (ω : α → ℕ) {mHat : ℝ}
    (h0 : 0 < mHat) (hle : mHat ≤ (E.card : ℝ)) :
    ∃ ω_t : ℕ,
      ((edgesGt E ω ω_t).card : ℝ) ≤ mHat ∧
      mHat ≤ ((edgesGt E ω ω_t).card : ℝ) + ((edgesEq E ω ω_t).card : ℝ) ∧
      (edgesEq E ω ω_t).Nonempty := by
  classical
  have hE : E.Nonempty := Finset.card_pos.mp (by
    by_contra h
    have h0' : E.card = 0 := by omega
    rw [h0', Nat.cast_zero] at hle
    linarith)
  let W : Finset ℕ := E.image ω
  have hW : W.Nonempty := hE.image ω
  let S : Finset ℕ := W.filter fun w ↦ ((edgesGt E ω w).card : ℝ) < mHat
  have hS : S.Nonempty := by
    let wmax := W.max' hW
    refine ⟨wmax, Finset.mem_filter.mpr ⟨W.max'_mem hW, ?_⟩⟩
    have hempty : edgesGt E ω wmax = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      have hmem := (Finset.mem_filter.mp he).1
      have hgt := (Finset.mem_filter.mp he).2
      have hle_max : ω e ≤ wmax := W.le_max' (ω e) (Finset.mem_image_of_mem ω hmem)
      omega
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    exact h0
  let wt := S.min' hS
  have hwt_mem_S : wt ∈ S := S.min'_mem hS
  have hwt_mem_W : wt ∈ W := (Finset.mem_filter.mp hwt_mem_S).1
  have hwt_lt : ((edgesGt E ω wt).card : ℝ) < mHat := (Finset.mem_filter.mp hwt_mem_S).2
  have hEq_ne : (edgesEq E ω wt).Nonempty := by
    obtain ⟨e, he, hwe⟩ := Finset.mem_image.mp hwt_mem_W
    exact ⟨e, Finset.mem_filter.mpr ⟨he, hwe⟩⟩
  refine ⟨wt, le_of_lt hwt_lt, ?_, hEq_ne⟩
  let Wlt : Finset ℕ := W.filter fun w ↦ w < wt
  by_cases hWlt : Wlt.Nonempty
  · let w' := Wlt.max' hWlt
    have hw'_mem_Wlt : w' ∈ Wlt := Wlt.max'_mem hWlt
    have hw'_mem_W : w' ∈ W := (Finset.mem_filter.mp hw'_mem_Wlt).1
    have hw'_lt : w' < wt := (Finset.mem_filter.mp hw'_mem_Wlt).2
    have hw'_not_S : w' ∉ S := fun h ↦ not_le_of_gt hw'_lt (S.min'_le w' h)
    have hmHat_le : mHat ≤ ((edgesGt E ω w').card : ℝ) := by
      by_contra hlt
      exact hw'_not_S (Finset.mem_filter.mpr ⟨hw'_mem_W, not_le.mp hlt⟩)
    have hsub : edgesGt E ω w' ⊆ edgesGt E ω wt ∪ edgesEq E ω wt := by
      intro e he
      obtain ⟨heE, hgt⟩ := Finset.mem_filter.mp he
      by_cases hge : wt ≤ ω e
      · rcases lt_or_eq_of_le hge with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heE, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heE, h2.symm⟩)
      · exfalso
        have hlt_wt : ω e < wt := not_le.mp hge
        have hmem_Wlt : ω e ∈ Wlt :=
          Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem ω heE, hlt_wt⟩
        have hle_w' : ω e ≤ w' := Wlt.le_max' (ω e) hmem_Wlt
        omega
    have hcard_le : (edgesGt E ω w').card ≤ (edgesGt E ω wt).card + (edgesEq E ω wt).card := by
      calc
        (edgesGt E ω w').card ≤ (edgesGt E ω wt ∪ edgesEq E ω wt).card := Finset.card_le_card hsub
        _ = (edgesGt E ω wt).card + (edgesEq E ω wt).card :=
          Finset.card_union_of_disjoint (edgesLt_eq_gt_pairwiseDisjoint E ω wt).2.2.symm
    have hcard_leR : ((edgesGt E ω w').card : ℝ) ≤
        ((edgesGt E ω wt).card : ℝ) + ((edgesEq E ω wt).card : ℝ) := by exact_mod_cast hcard_le
    linarith
  · have hsub : E ⊆ edgesGt E ω wt ∪ edgesEq E ω wt := by
      intro e he
      by_cases hlt : ω e < wt
      · exfalso
        exact hWlt ⟨ω e, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem ω he, hlt⟩⟩
      · have hge : wt ≤ ω e := not_lt.mp hlt
        rcases lt_or_eq_of_le hge with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, h2.symm⟩)
    have hcard_le : E.card ≤ (edgesGt E ω wt).card + (edgesEq E ω wt).card := by
      calc
        E.card ≤ (edgesGt E ω wt ∪ edgesEq E ω wt).card := Finset.card_le_card hsub
        _ = (edgesGt E ω wt).card + (edgesEq E ω wt).card :=
          Finset.card_union_of_disjoint (edgesLt_eq_gt_pairwiseDisjoint E ω wt).2.2.symm
    have hcard_leR : (E.card : ℝ) ≤
        ((edgesGt E ω wt).card : ℝ) + ((edgesEq E ω wt).card : ℝ) := by exact_mod_cast hcard_le
    linarith

/-- Tie-breaking sampling probability `p := (m̂ - |E^{'>}|) / |E^{'=}|` for weighted threshold
sampling (`main.tex:455`). -/
noncomputable def thresholdSampleProb (E : Finset α) (ω : α → ℕ) (ω_t : ℕ) (mHat : ℝ) : ℝ :=
  (mHat - ((edgesGt E ω ω_t).card : ℝ)) / ((edgesEq E ω ω_t).card : ℝ)

/-- `thresholdSampleProb` lies in `[0, 1]` whenever `|E^{'>}| ≤ m̂ ≤ |E^{'>}| + |E^{'=}|`. -/
theorem thresholdSampleProb_mem_Icc (E : Finset α) (ω : α → ℕ) (ω_t : ℕ) {mHat : ℝ}
    (hlo : ((edgesGt E ω ω_t).card : ℝ) ≤ mHat)
    (hhi : mHat ≤ ((edgesGt E ω ω_t).card : ℝ) + ((edgesEq E ω ω_t).card : ℝ)) :
    0 ≤ thresholdSampleProb E ω ω_t mHat ∧ thresholdSampleProb E ω ω_t mHat ≤ 1 := by
  unfold thresholdSampleProb
  constructor
  · exact div_nonneg (by linarith) (Nat.cast_nonneg _)
  · rcases eq_or_lt_of_le (Nat.zero_le (edgesEq E ω ω_t).card) with h0 | hpos
    · have : ((edgesEq E ω ω_t).card : ℝ) = 0 := by rw [← h0]; simp
      rw [this, div_zero]; norm_num
    · exact (div_le_one (Nat.cast_pos.mpr hpos)).mpr (by linarith)

end ThresholdBuckets

section ThresholdSampling

variable {α : Type*} [DecidableEq α]

/-- Exact `PMF (Finset α)` of weighted threshold sampling (`main.tex:449-456`): deterministically
keeps `E^{'>}`, discards `E^{'<}`, and independently samples `E^{'=}` with probability
`p = (m̂ - |E^{'>}|) / |E^{'=}|`. -/
noncomputable def weightedThresholdSamplePMF (E : Finset α) (ω : α → ℕ) (ω_t : ℕ) (mHat : ℝ)
    (hlo : ((edgesGt E ω ω_t).card : ℝ) ≤ mHat)
    (hhi : mHat ≤ ((edgesGt E ω ω_t).card : ℝ) + ((edgesEq E ω ω_t).card : ℝ)) :
    PMF (Finset α) :=
  PMF.map (fun T ↦ edgesGt E ω ω_t ∪ T)
    (subsetBernoulliPMF (edgesEq E ω ω_t) (thresholdSampleProb E ω ω_t mHat)
      (thresholdSampleProb_mem_Icc E ω ω_t hlo hhi).1
      (thresholdSampleProb_mem_Icc E ω ω_t hlo hhi).2)

/-- Every sampled edge set in the support of `weightedThresholdSamplePMF` keeps all edges heavier
than `ω_t` and discards all edges lighter than `ω_t` (`main.tex:454`). -/
theorem weightedThresholdSample_support_subset (E : Finset α) (ω : α → ℕ) (ω_t : ℕ) {mHat : ℝ}
    (hlo : ((edgesGt E ω ω_t).card : ℝ) ≤ mHat)
    (hhi : mHat ≤ ((edgesGt E ω ω_t).card : ℝ) + ((edgesEq E ω ω_t).card : ℝ))
    {S : Finset α}
    (hS : S ∈ (weightedThresholdSamplePMF E ω ω_t mHat hlo hhi).support) :
    edgesGt E ω ω_t ⊆ S ∧ S ⊆ edgesGt E ω ω_t ∪ edgesEq E ω ω_t := by
  rw [weightedThresholdSamplePMF, PMF.support_map] at hS
  obtain ⟨T, hT, rfl⟩ := hS
  have hT_sub : T ⊆ edgesEq E ω ω_t := by
    by_contra hnot
    have hzero : subsetBernoulliPMF (edgesEq E ω ω_t) (thresholdSampleProb E ω ω_t mHat)
        (thresholdSampleProb_mem_Icc E ω ω_t hlo hhi).1
        (thresholdSampleProb_mem_Icc E ω ω_t hlo hhi).2 T = 0 := by
      change ENNReal.ofReal (subsetBernoulliWeight (edgesEq E ω ω_t)
        (thresholdSampleProb E ω ω_t mHat) T) = 0
      simp [subsetBernoulliWeight, hnot]
    exact hT hzero
  exact ⟨Finset.subset_union_left, Finset.union_subset_union_right hT_sub⟩

/-- Weighted threshold sampling achieves exact expected edge count `𝔼[|S|] = m̂`
(`main.tex:455`). -/
theorem weightedThresholdSample_expected_card (E : Finset α) (ω : α → ℕ) (ω_t : ℕ) {mHat : ℝ}
    (hlo : ((edgesGt E ω ω_t).card : ℝ) ≤ mHat)
    (hhi : mHat ≤ ((edgesGt E ω ω_t).card : ℝ) + ((edgesEq E ω ω_t).card : ℝ))
    (hEq_ne : (edgesEq E ω ω_t).Nonempty) :
    ∑ T ∈ (edgesEq E ω ω_t).powerset,
      ((edgesGt E ω ω_t ∪ T).card : ℝ) *
        (subsetBernoulliPMF (edgesEq E ω ω_t) (thresholdSampleProb E ω ω_t mHat)
          (thresholdSampleProb_mem_Icc E ω ω_t hlo hhi).1
          (thresholdSampleProb_mem_Icc E ω ω_t hlo hhi).2 T).toReal = mHat := by
  set p := thresholdSampleProb E ω ω_t mHat
  have hp := thresholdSampleProb_mem_Icc E ω ω_t hlo hhi
  have hdisj_gt_eq : Disjoint (edgesGt E ω ω_t) (edgesEq E ω ω_t) :=
    (edgesLt_eq_gt_pairwiseDisjoint E ω ω_t).2.2.symm
  have hrew : ∀ T ∈ (edgesEq E ω ω_t).powerset,
      ((edgesGt E ω ω_t ∪ T).card : ℝ) * (subsetBernoulliPMF (edgesEq E ω ω_t) p hp.1 hp.2 T).toReal
        = ((edgesGt E ω ω_t).card : ℝ) * subsetBernoulliWeight (edgesEq E ω ω_t) p T +
          (T.card : ℝ) * subsetBernoulliWeight (edgesEq E ω ω_t) p T := by
    intro T hT
    have hTsub : T ⊆ edgesEq E ω ω_t := Finset.mem_powerset.mp hT
    have hdisj : Disjoint (edgesGt E ω ω_t) T := hdisj_gt_eq.mono_right hTsub
    rw [subsetBernoulliPMF_toReal, Finset.card_union_of_disjoint hdisj, Nat.cast_add, add_mul]
  rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_subsetBernoulliWeight_eq_one, mul_one, sum_card_mul_subsetBernoulliWeight]
  have hne : ((edgesEq E ω ω_t).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hEq_ne.card_pos.ne'
  dsimp only [p, thresholdSampleProb]
  field_simp
  ring

end ThresholdSampling

/-! ### Erdős–Rényi Coarsening Density Analysis (`main.tex:416-428`) -/

section ErdosRenyi

/-- Number of nodes `n_i = n_0 / 2^i` at level `i` of halving coarsening (`main.tex:419`). -/
noncomputable def erNodes (n₀ : ℝ) (i : ℕ) : ℝ :=
  n₀ / (2 : ℝ) ^ i

/-- Coarse edge probability `p_i = 1 - (1 - p_0)^{4^i}` at level `i` (`main.tex:419`). -/
noncomputable def erProb (p₀ : ℝ) (i : ℕ) : ℝ :=
  1 - (1 - p₀) ^ (4 ^ i)

/-- Expected edge count `𝔼[m] = n (n - 1) / 2 * p` of an Erdős–Rényi graph `G(n, p)`
(`main.tex:423`). -/
noncomputable def erExpectedEdges (n p : ℝ) : ℝ :=
  n * (n - 1) / 2 * p

/-- Recurrence `n_0 = n_0` and `n_{i+1} = n_i / 2` (`main.tex:418`). -/
theorem erNodes_succ (n₀ : ℝ) (i : ℕ) : erNodes n₀ (i + 1) = erNodes n₀ i / 2 := by
  simp only [erNodes, pow_succ]
  ring

/-- Base case `p_0 = p_0`. -/
@[simp]
theorem erProb_zero (p₀ : ℝ) : erProb p₀ 0 = p₀ := by
  simp [erProb]

/-- Recurrence `p_{i+1} = 1 - (1 - p_i)^4` (`main.tex:418-419`). -/
theorem erProb_succ (p₀ : ℝ) (i : ℕ) : erProb p₀ (i + 1) = 1 - (1 - erProb p₀ i) ^ 4 := by
  unfold erProb
  rw [sub_sub_cancel, ← pow_mul, pow_succ]

/-- Exact expected edge count ratio formula (`main.tex:423`):
`𝔼[m_{i+1}] / 𝔼[m_i] = ((1 - (1 - p)^4) / p) * ((n (n - 2) / 8) / (n (n - 1) / 2))`. -/
theorem er_expectedEdges_ratio_eq {n p : ℝ} (hn0 : n ≠ 0) (hn1 : n ≠ 1) (hp : p ≠ 0) :
    erExpectedEdges (n / 2) (1 - (1 - p) ^ 4) / erExpectedEdges n p =
      ((1 - (1 - p) ^ 4) / p) * ((n * (n - 2) / 8) / (n * (n - 1) / 2)) := by
  have hn1' : n - 1 ≠ 0 := sub_ne_zero.mpr hn1
  unfold erExpectedEdges
  field_simp
  ring

/-- Simplified factored ratio `((1 - (1 - p)^4) / (4 p)) * ((n - 2) / (n - 1))`. -/
theorem er_expectedEdges_ratio_simplified {n p : ℝ} (hn0 : n ≠ 0) (hn1 : n ≠ 1) (hp : p ≠ 0) :
    erExpectedEdges (n / 2) (1 - (1 - p) ^ 4) / erExpectedEdges n p =
      (1 - (3 / 2 : ℝ) * p + p ^ 2 - (1 / 4 : ℝ) * p ^ 3) * ((n - 2) / (n - 1)) := by
  have hn1' : n - 1 ≠ 0 := sub_ne_zero.mpr hn1
  unfold erExpectedEdges
  field_simp
  ring

/-- Bernoulli lower bound `1 - k * x ≤ (1 - x) ^ k` for `x ≤ 1`. -/
private theorem one_sub_mul_le_one_sub_pow {x : ℝ} (hx1 : x ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * x ≤ (1 - x) ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    have h1x : 0 ≤ 1 - x := by linarith
    have hmul : (1 - (m : ℝ) * x) * (1 - x) ≤ (1 - x) ^ m * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h1x
    have hsq : 0 ≤ (m : ℝ) * x ^ 2 := by positivity
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    nlinarith

/-- For `c > 0` and `0 ≤ α < 1/2`, at level `i(n₀) = ⌊α log₂ n₀⌋`, the coarse edge probability
`p_{i(n₀)} → 0` as `n₀ → ∞` (`main.tex:420`). -/
theorem erProb_tendsto_zero {c α : ℝ} (hc : 0 < c) (hα0 : 0 ≤ α) (hα1 : α < 1 / 2) :
    Tendsto (fun n₀ : ℝ ↦ erProb (c / n₀) ⌊α * Real.logb 2 n₀⌋₊) atTop (nhds 0) := by
  have hupper : Tendsto (fun n₀ : ℝ ↦ c * n₀ ^ (2 * α - 1)) atTop (nhds 0) := by
    have h1 : Tendsto (fun n₀ : ℝ ↦ n₀ ^ (2 * α - 1)) atTop (nhds 0) :=
      tendsto_rpow_neg_atTop (by linarith : 0 < -(2 * α - 1)) |> fun h ↦ by
        simpa only [neg_neg] using h
    simpa only [mul_zero] using h1.const_mul c
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop (max 1 c)] with n₀ hn₀
    have h1 : 1 ≤ n₀ := le_trans (le_max_left 1 c) hn₀
    have hc_le : c ≤ n₀ := le_trans (le_max_right 1 c) hn₀
    have h0_le : 0 ≤ c / n₀ := div_nonneg hc.le (by linarith)
    have hle1 : c / n₀ ≤ 1 := (div_le_one (by linarith)).mpr hc_le
    unfold erProb
    have : (1 - c / n₀) ^ (4 ^ ⌊α * Real.logb 2 n₀⌋₊) ≤ 1 :=
      pow_le_one₀ (by linarith) (by linarith)
    linarith
  · filter_upwards [eventually_ge_atTop (max 1 c)] with n₀ hn₀
    have h1 : 1 ≤ n₀ := le_trans (le_max_left 1 c) hn₀
    have hn0_pos : 0 < n₀ := by linarith
    have hc_le : c ≤ n₀ := le_trans (le_max_right 1 c) hn₀
    have h0_le : 0 ≤ c / n₀ := div_nonneg hc.le hn0_pos.le
    have hle1 : c / n₀ ≤ 1 := (div_le_one hn0_pos).mpr hc_le
    set i := ⌊α * Real.logb 2 n₀⌋₊
    have hbern := one_sub_mul_le_one_sub_pow hle1 (4 ^ i)
    have hlog_nonneg : 0 ≤ α * Real.logb 2 n₀ :=
      mul_nonneg hα0 (Real.logb_nonneg (by norm_num) h1)
    have hi_le : (i : ℝ) ≤ α * Real.logb 2 n₀ := Nat.floor_le hlog_nonneg
    have h2i_le : (2 : ℝ) ^ i ≤ n₀ ^ α := by
      have hpow : (2 : ℝ) ^ (i : ℝ) ≤ (2 : ℝ) ^ (α * Real.logb 2 n₀) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hi_le
      rw [Real.rpow_natCast] at hpow
      have h2log : (2 : ℝ) ^ (α * Real.logb 2 n₀) = n₀ ^ α := by
        rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_logb (by norm_num) (by norm_num) hn0_pos]
      rwa [h2log] at hpow
    have h4i_le : ((4 ^ i : ℕ) : ℝ) ≤ n₀ ^ (2 * α) := by
      have h4eq : ((4 ^ i : ℕ) : ℝ) = ((2 : ℝ) ^ i) ^ 2 := by
        push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [h4eq]
      calc
        ((2 : ℝ) ^ i) ^ 2 ≤ (n₀ ^ α) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h2i_le 2
        _ = n₀ ^ (2 * α) := by
          rw [← Real.rpow_natCast (n₀ ^ α) 2, ← Real.rpow_mul hn0_pos.le]
          ring_nf
    have hdiv_eq : n₀ ^ (2 * α) * (c / n₀) = c * n₀ ^ (2 * α - 1) := by
      rw [Real.rpow_sub hn0_pos, Real.rpow_one]
      ring
    unfold erProb
    calc
      1 - (1 - c / n₀) ^ (4 ^ i) ≤ ((4 ^ i : ℕ) : ℝ) * (c / n₀) := by linarith
      _ ≤ n₀ ^ (2 * α) * (c / n₀) := mul_le_mul_of_nonneg_right h4i_le h0_le
      _ = c * n₀ ^ (2 * α - 1) := hdiv_eq

/-- For `0 ≤ α < 1/2`, at level `i(n₀) = ⌊α log₂ n₀⌋`, the coarse node count `n_{i(n₀)} → ∞` as
`n₀ → ∞` (`main.tex:427`). -/
theorem erNodes_tendsto_atTop {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1 / 2) :
    Tendsto (fun n₀ : ℝ ↦ erNodes n₀ ⌊α * Real.logb 2 n₀⌋₊) atTop atTop := by
  have hpos : 0 < 1 - α := by linarith
  have hlower : Tendsto (fun n₀ : ℝ ↦ n₀ ^ (1 - α)) atTop atTop :=
    tendsto_rpow_atTop hpos
  refine tendsto_atTop_mono' atTop ?_ hlower
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with n₀ h1
  have hn0_pos : 0 < n₀ := by linarith
  set i := ⌊α * Real.logb 2 n₀⌋₊
  have hlog_nonneg : 0 ≤ α * Real.logb 2 n₀ :=
    mul_nonneg hα0 (Real.logb_nonneg (by norm_num) h1)
  have hi_le : (i : ℝ) ≤ α * Real.logb 2 n₀ := Nat.floor_le hlog_nonneg
  have h2i_le : (2 : ℝ) ^ i ≤ n₀ ^ α := by
    have hpow : (2 : ℝ) ^ (i : ℝ) ≤ (2 : ℝ) ^ (α * Real.logb 2 n₀) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hi_le
    rw [Real.rpow_natCast] at hpow
    have h2log : (2 : ℝ) ^ (α * Real.logb 2 n₀) = n₀ ^ α := by
      rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) hn0_pos]
    rwa [h2log] at hpow
  unfold erNodes
  have hrew : n₀ ^ (1 - α) = n₀ / n₀ ^ α := by
    rw [Real.rpow_sub hn0_pos, Real.rpow_one]
  rw [hrew]
  exact div_le_div_of_nonneg_left hn0_pos.le (by positivity) h2i_le

/-- Asymptotic edge preservation on sparse Erdős–Rényi graphs (`main.tex:421-428`):
for any constant `c > 0` and `0 ≤ α < 1/2`, letting `i(n₀) = ⌊α log₂ n₀⌋`, the ratio of expected
edges across a halving coarsening step satisfies `𝔼[m_{i+1}] / 𝔼[m_i] → 1` as `n₀ → ∞`. -/
theorem er_expectedEdges_ratio_tendsto_one {c α : ℝ} (hc : 0 < c) (hα0 : 0 ≤ α) (hα1 : α < 1 / 2) :
    Tendsto
      (fun n₀ : ℝ ↦
        erExpectedEdges (erNodes n₀ (⌊α * Real.logb 2 n₀⌋₊ + 1))
          (erProb (c / n₀) (⌊α * Real.logb 2 n₀⌋₊ + 1)) /
        erExpectedEdges (erNodes n₀ ⌊α * Real.logb 2 n₀⌋₊)
          (erProb (c / n₀) ⌊α * Real.logb 2 n₀⌋₊))
      atTop (nhds 1) := by
  have hp_lim := erProb_tendsto_zero hc hα0 hα1
  have hn_lim := erNodes_tendsto_atTop hα0 hα1
  have hpoly : Tendsto
      (fun n₀ : ℝ ↦
        1 - (3 / 2 : ℝ) * erProb (c / n₀) ⌊α * Real.logb 2 n₀⌋₊ +
          (erProb (c / n₀) ⌊α * Real.logb 2 n₀⌋₊) ^ 2 -
          (1 / 4 : ℝ) * (erProb (c / n₀) ⌊α * Real.logb 2 n₀⌋₊) ^ 3)
      atTop (nhds 1) := by
    have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).sub (hp_lim.const_mul (3 / 2 : ℝ))).add
      (hp_lim.pow 2)).sub ((hp_lim.pow 3).const_mul (1 / 4 : ℝ))
    simpa only [mul_zero, zero_pow two_ne_zero, zero_pow (by decide : 3 ≠ 0), sub_zero,
      add_zero] using h1
  have hfrac : Tendsto
      (fun n₀ : ℝ ↦
        (erNodes n₀ ⌊α * Real.logb 2 n₀⌋₊ - 2) / (erNodes n₀ ⌊α * Real.logb 2 n₀⌋₊ - 1))
      atTop (nhds 1) := by
    have hinv : Tendsto (fun n₀ : ℝ ↦ (1 : ℝ) / (erNodes n₀ ⌊α * Real.logb 2 n₀⌋₊ - 1))
        atTop (nhds 0) := by
      have hsub : Tendsto (fun n₀ : ℝ ↦ erNodes n₀ ⌊α * Real.logb 2 n₀⌋₊ - 1) atTop atTop :=
        hn_lim.atTop_add tendsto_const_nhds
      exact tendsto_const_nhds.div_atTop hsub
    have h1sub : Tendsto (fun n₀ : ℝ ↦ 1 - 1 / (erNodes n₀ ⌊α * Real.logb 2 n₀⌋₊ - 1))
        atTop (nhds 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hinv
    refine h1sub.congr' ?_
    filter_upwards [hn_lim.eventually_gt_atTop (2 : ℝ)] with n₀ hn2
    have hne : erNodes n₀ ⌊α * Real.logb 2 n₀⌋₊ - 1 ≠ 0 := by linarith
    field_simp
    ring
  have hprod : Tendsto
      (fun n₀ : ℝ ↦
        (1 - (3 / 2 : ℝ) * erProb (c / n₀) ⌊α * Real.logb 2 n₀⌋₊ +
          (erProb (c / n₀) ⌊α * Real.logb 2 n₀⌋₊) ^ 2 -
          (1 / 4 : ℝ) * (erProb (c / n₀) ⌊α * Real.logb 2 n₀⌋₊) ^ 3) *
        ((erNodes n₀ ⌊α * Real.logb 2 n₀⌋₊ - 2) / (erNodes n₀ ⌊α * Real.logb 2 n₀⌋₊ - 1)))
      atTop (nhds 1) := by
    simpa only [mul_one] using hpoly.mul hfrac
  refine hprod.congr' ?_
  filter_upwards [hn_lim.eventually_gt_atTop (2 : ℝ),
    eventually_gt_atTop (max 1 c)] with n₀ hn2 hn₀
  have hc_lt : c < n₀ := lt_of_le_of_lt (le_max_right 1 c) hn₀
  have hn0_pos : 0 < n₀ := lt_trans hc hc_lt
  have hp_pos : 0 < erProb (c / n₀) ⌊α * Real.logb 2 n₀⌋₊ := by
    unfold erProb
    have hlt1 : 1 - c / n₀ < 1 := by
      have : 0 < c / n₀ := div_pos hc hn0_pos
      linarith
    have hnonneg : 0 ≤ 1 - c / n₀ := by
      have : c / n₀ ≤ 1 := (div_le_one hn0_pos).mpr hc_lt.le
      linarith
    have hpow_lt : (1 - c / n₀) ^ (4 ^ ⌊α * Real.logb 2 n₀⌋₊) < 1 :=
      pow_lt_one₀ hnonneg hlt1 (by positivity)
    linarith
  rw [erNodes_succ, erProb_succ,
    er_expectedEdges_ratio_simplified (by linarith) (by linarith) hp_pos.ne']

end ErdosRenyi

/-! ### Density Increase Under Contraction Witness (Figure 2, `main.tex:408-415`) -/

section DensityWitness

/-- 5-vertex graph obtained by splitting one vertex of `K_4` into an adjacent pair `{0, 1}`:
edges are `{0,1}, {0,2}, {0,3}, {1,4}, {2,3}, {2,4}, {3,4}` (`|V| = 5, |E| = 7`, average edge
density `7 / 5 = 1.4`). Contracting `{0, 1}` yields `K_4` (`|V'| = 4, |E'| = 6`, average edge
density `6 / 4 = 1.5 > 1.4`). -/
private def fig2Graph : SimpleGraph (Fin 5) :=
  SimpleGraph.fromEdgeSet
    {s(0, 1), s(0, 2), s(0, 3), s(1, 4), s(2, 3), s(2, 4), s(3, 4)}

private def fig2Clustering : Finpartition (Finset.univ : Finset (Fin 5)) where
  parts := {{0, 1}, {2}, {3}, {4}}
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro X hX Y hY hXY
    change Disjoint X Y
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hX hY
    rcases hX with rfl | rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl | rfl <;>
      first | exact (hXY rfl).elim | decide
  sup_parts := by decide
  bot_notMem := by decide

/-- Concrete witness (analogous to Figure 2, `main.tex:408-415`) that contracting a clustering can
strictly increase edge density `|E(G')| / |V(G')| > |E(G)| / |V(G)|`. -/
theorem contraction_density_increase_witness :
    ∃ (G : SimpleGraph (Fin 5)) (𝒞 : Finpartition (Finset.univ : Finset (Fin 5))),
      ((edgeSetFinset G).card : ℝ) / (Fintype.card (Fin 5) : ℝ) <
        ((edgeSetFinset (contractSimpleGraph G 𝒞)).card : ℝ) / (𝒞.parts.card : ℝ) := by
  refine ⟨fig2Graph, fig2Clustering, ?_⟩
  have hE : (edgeSetFinset fig2Graph).card = 7 := by
    have hEq : edgeSetFinset fig2Graph =
        {s(0, 1), s(0, 2), s(0, 3), s(1, 4), s(2, 3), s(2, 4), s(3, 4)} := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        rw [mem_edgeSetFinset, SimpleGraph.mem_edgeSet]
        fin_cases u <;> fin_cases v <;> simp [fig2Graph]
    rw [hEq]; decide
  have hE' : (edgeSetFinset (contractSimpleGraph fig2Graph fig2Clustering)).card = 6 := by
    have htop : contractSimpleGraph fig2Graph fig2Clustering = ⊤ := by
      ext C₁ C₂
      rw [contractSimpleGraph_adj_iff, SimpleGraph.top_adj]
      constructor
      · exact fun h ↦ h.1
      · intro hne
        refine ⟨hne, ?_⟩
        rcases C₁ with ⟨S₁, hS₁⟩
        rcases C₂ with ⟨S₂, hS₂⟩
        have hS1' : S₁ ∈ ({{0, 1}, {2}, {3}, {4}} : Finset (Finset (Fin 5))) := hS₁
        have hS2' : S₂ ∈ ({{0, 1}, {2}, {3}, {4}} : Finset (Finset (Fin 5))) := hS₂
        simp only [Finset.mem_insert, Finset.mem_singleton] at hS1' hS2'
        rcases hS1' with rfl | rfl | rfl | rfl <;> rcases hS2' with rfl | rfl | rfl | rfl
        · exact (hne rfl).elim
        · exact ⟨0, by simp, 2, by simp, by simp [fig2Graph]⟩
        · exact ⟨0, by simp, 3, by simp, by simp [fig2Graph]⟩
        · exact ⟨1, by simp, 4, by simp, by simp [fig2Graph]⟩
        · exact ⟨2, by simp, 0, by simp, by simp [fig2Graph]⟩
        · exact (hne rfl).elim
        · exact ⟨2, by simp, 3, by simp, by simp [fig2Graph]⟩
        · exact ⟨2, by simp, 4, by simp, by simp [fig2Graph]⟩
        · exact ⟨3, by simp, 0, by simp, by simp [fig2Graph]⟩
        · exact ⟨3, by simp, 2, by simp, by simp [fig2Graph]⟩
        · exact (hne rfl).elim
        · exact ⟨3, by simp, 4, by simp, by simp [fig2Graph]⟩
        · exact ⟨4, by simp, 1, by simp, by simp [fig2Graph]⟩
        · exact ⟨4, by simp, 2, by simp, by simp [fig2Graph]⟩
        · exact ⟨4, by simp, 3, by simp, by simp [fig2Graph]⟩
        · exact (hne rfl).elim
    rw [htop, edgeSetFinset_eq_edgeFinset, SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
    have hcard : Fintype.card fig2Clustering.parts = 4 := by
      rw [Fintype.card_coe]; decide
    rw [hcard]; decide
  have hCcard : fig2Clustering.parts.card = 4 := by decide
  rw [hE, hE', hCcard, Fintype.card_fin]
  norm_num

end DensityWitness

end Papers.arxiv_2504_17615
