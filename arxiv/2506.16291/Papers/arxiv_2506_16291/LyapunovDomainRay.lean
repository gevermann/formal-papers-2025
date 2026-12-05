module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lulu Fang, Carlos Gustavo Moreira, Zhichao
   Wang, Yiwei Zhang, "On fast Lyapunov spectra for Markov-Rényi maps", arXiv:2506.16291v1,
   https://arxiv.org/abs/2506.16291v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_16291.ClassicalSpectrumDefs
public import Papers.arxiv_2506_16291.CodingDistribution
public import Papers.arxiv_2506_16291.Cylinders
public import Papers.arxiv_2506_16291.Defs
public import Papers.arxiv_2506_16291.LyapunovDomain

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Unbounded Ray in the Classical Lyapunov Spectrum Domain

Formalization of the unbounded ray `[α₀, ∞) ⊆ dom(L)` and unboundedness of the classical
Lyapunov spectrum domain for a Markov–Rényi map with tempered distortion (`arXiv:2506.16291v1`,
Theorem 1.5 / Iommi 2010, Theorem 4.1).

## Main declarations

* `MarkovRenyiMap.exists_Ici_subset_lyapunovSpectrumDomain`: under `HasTemperedDistortion`,
  there exists `α₀ ≥ 0` such that `[α₀, ∞) ⊆ M.lyapunovSpectrumDomain`.
* `MarkovRenyiMap.unbounded_lyapunovSpectrumDomain`: under `HasTemperedDistortion`,
  `M.lyapunovSpectrumDomain` is not bounded above.
-/

@[expose] public section

namespace Papers.arxiv_2506_16291.MarkovRenyiMap

open Set Filter Topology
open scoped ENNReal

/-- Under `HasTemperedDistortion`, the domain `M.lyapunovSpectrumDomain` contains an unbounded
ray `[α₀, ∞)` for some `α₀ ≥ 0`. -/
theorem exists_Ici_subset_lyapunovSpectrumDomain (M : MarkovRenyiMap)
    (htemp : M.HasTemperedDistortion) :
    ∃ α₀ : ℝ, 0 ≤ α₀ ∧ Ici α₀ ⊆ M.lyapunovSpectrumDomain := by
  obtain ⟨x₀, hx₀_int, hx₀_fix, hα₀_nn, hx₀_lvl⟩ := M.fixedPt_interval_two_mem_levelSet
  set α₀ : ℝ := Real.log |deriv M.toFun x₀|
  refine ⟨α₀, hα₀_nn, fun β hβ ↦ ?_⟩
  rcases eq_or_lt_of_le hβ with rfl | hlt
  · exact ⟨hα₀_nn, ⟨x₀, hx₀_lvl⟩⟩
  · obtain ⟨ρ, hρ_pos, hρ_anti, hρ_tend, hρ_dist⟩ := htemp
    have hγ_pos : 0 < M.γ := zero_lt_one.trans M.hγ
    have hC_pos : 0 < M.C := zero_lt_one.trans M.hC
    set Δ : ℝ := β - α₀
    have hΔ_pos : 0 < Δ := sub_pos.mpr hlt
    let N : ℕ → ℕ := fun k ↦ Nat.ceil (Real.exp (Δ * ((k : ℝ) + 1) / M.γ))
    have hN_pos : ∀ k : ℕ, 0 < N k := fun k ↦ Nat.ceil_pos.mpr (Real.exp_pos _)
    let N_pnat : ℕ → ℕ+ := fun k ↦ ⟨N k, hN_pos k⟩
    let L : ℕ → ℕ := fun k ↦ k + 4
    have hL_lo : ∀ k : ℕ, k + 3 ≤ L k := fun k ↦ by dsimp [L]; omega
    have hL_hi : ∀ k : ℕ, L k ≤ k + 5 := fun k ↦ by dsimp [L]; omega
    have hL2 : ∀ k : ℕ, 2 ≤ L k := fun k ↦ by dsimp [L]; omega
    let block : ∀ k : ℕ, Fin (L k) → ℕ+ := fun k i ↦ if i.1 = k + 1 then N_pnat k else 2
    have hbuf : ∀ k : ℕ,
        block k ⟨L k - 2, by have := hL2 k; omega⟩ = 2 ∧
        block k ⟨L k - 1, by have := hL2 k; omega⟩ = 2 := fun k ↦ by
      have h1 : L k - 2 ≠ k + 1 := by dsimp [L]; omega
      have h2 : L k - 1 ≠ k + 1 := by dsimp [L]; omega
      exact ⟨by simp [block, h1], by simp [block, h2]⟩
    obtain ⟨x, hx_rep, hx_cod⟩ := M.exists_repeller_coding_eq_concatBlocks L hL2 block hbuf
    let S := blockStart L
    let y : ℕ → ℝ := fun k ↦ (M.toFun^[S k]) x
    let z : ℕ → ℝ := fun k ↦ (M.toFun^[k + 1]) (y k)
    let w : ℕ → ℝ := fun k ↦ (M.toFun^[1]) (z k)
    have hy_rep : ∀ k : ℕ, y k ∈ M.repeller := fun k ↦ M.repeller_iterate hx_rep (S k)
    have hz_rep : ∀ k : ℕ, z k ∈ M.repeller := fun k ↦ M.repeller_iterate (hy_rep k) (k + 1)
    have hw_rep : ∀ k : ℕ, w k ∈ M.repeller := fun k ↦ M.repeller_iterate (hz_rep k) 1
    have hx₀_iter : ∀ j : ℕ, (M.toFun^[j]) x₀ = x₀ := fun j ↦ by
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', ih]; exact hx₀_fix
    have hx₀_rep : x₀ ∈ M.repeller :=
      (mem_repeller_iff M).mpr fun j ↦ (mem_openUnion_iff M).mpr ⟨2,
        by rw [hx₀_iter j]; exact hx₀_int⟩
    have hy_cyl : ∀ k : ℕ, ∀ r ≤ k + 1,
        y k ∈ M.cylinder (fun _ : Fin r ↦ (2 : ℕ+)) := fun k r hr ↦ by
      rw [mem_cylinder_iff]; intro i
      have hi_lt : i.1 < L k := by dsimp [L]; omega
      have hne : i.1 ≠ k + 1 := by omega
      have hcod_eq : M.coding (y k) i.1 = 2 := by
        rw [M.coding_iterate hx_rep (S k) i.1, add_comm i.1 (S k), hx_cod k ⟨i.1, hi_lt⟩]
        simp [block, hne]
      rw [← hcod_eq]; exact M.mem_interval_coding (hy_rep k) i.1
    have hz_int : ∀ k : ℕ, z k ∈ M.interval (N_pnat k) := fun k ↦ by
      have hk_lt : k + 1 < L k := by dsimp [L]; omega
      have hcod_eq : M.coding (z k) 0 = N_pnat k := by
        rw [M.coding_iterate (hy_rep k) (k + 1) 0, M.coding_iterate hx_rep (S k) (0 + (k + 1)),
          show 0 + (k + 1) + S k = S k + (k + 1) by ring, hx_cod k ⟨k + 1, hk_lt⟩]
        simp [block]
      simpa only [Function.iterate_zero_apply, hcod_eq] using M.mem_interval_coding (hz_rep k) 0
    have hw_cod : ∀ k : ℕ, ∀ j < 2, M.coding (w k) j = 2 := fun k j hj ↦ by
      have hj_lt : k + 2 + j < L k := by dsimp [L]; omega
      have hne : k + 2 + j ≠ k + 1 := by omega
      rw [M.coding_iterate (hz_rep k) 1 j, M.coding_iterate (hy_rep k) (k + 1) (j + 1),
        M.coding_iterate hx_rep (S k) (j + 1 + (k + 1)),
        show j + 1 + (k + 1) + S k = S k + (k + 2 + j) by ring,
        hx_cod k ⟨k + 2 + j, hj_lt⟩]
      simp [block, hne]
    let C_buf : ℝ := 2 * Real.log M.C + 2 * M.γ * Real.log 2
    have hbuf_le : ∀ k : ℕ, ∀ r ≤ 2, |(Real.log |deriv (M.toFun^[r]) (w k)|)| ≤ C_buf :=
      fun k r hr ↦ M.log_abs_deriv_buffer_le (hw_rep k) (hw_cod k 0 (by decide))
        (hw_cod k 1 (by decide)) hr
    have hz_log : ∀ k : ℕ,
        Δ * ((k : ℝ) + 1) - Real.log M.C ≤ Real.log |deriv (M.toFun^[1]) (z k)| ∧
        Real.log |deriv (M.toFun^[1]) (z k)| ≤
          Δ * ((k : ℝ) + 1) + Real.log M.C + M.γ * Real.log 2 := fun k ↦ by
      have hN_rpos : (0 : ℝ) < (N k : ℝ) := Nat.cast_pos.mpr (hN_pos k)
      have hNp_pos : (0 : ℝ) < (N k : ℝ) ^ M.γ := Real.rpow_pos_of_pos hN_rpos M.γ
      obtain ⟨hlo, hhi⟩ := M.deriv_toFun_bounds (hz_int k)
      have hd_pos : 0 < |deriv M.toFun (z k)| :=
        lt_of_lt_of_le (mul_pos (inv_pos.mpr hC_pos) hNp_pos) hlo
      have hlog_lo : M.γ * Real.log (N k : ℝ) - Real.log M.C ≤ Real.log |deriv M.toFun (z k)| := by
        have h1 := Real.log_le_log (mul_pos (inv_pos.mpr hC_pos) hNp_pos) hlo
        rw [Real.log_mul (inv_pos.mpr hC_pos).ne' hNp_pos.ne', Real.log_inv,
          Real.log_rpow hN_rpos] at h1
        linarith
      have hlog_hi : Real.log |deriv M.toFun (z k)| ≤ M.γ * Real.log (N k : ℝ) + Real.log M.C := by
        have h2 := Real.log_le_log hd_pos hhi
        change Real.log |deriv M.toFun (z k)| ≤ Real.log (M.C * (N k : ℝ) ^ M.γ) at h2
        rw [Real.log_mul hC_pos.ne' hNp_pos.ne', Real.log_rpow hN_rpos] at h2
        linarith
      have hexp_pos : 0 < Real.exp (Δ * ((k : ℝ) + 1) / M.γ) := Real.exp_pos _
      have hexp_ge1 : 1 ≤ Real.exp (Δ * ((k : ℝ) + 1) / M.γ) := Real.one_le_exp (by positivity)
      have hN_lo : Δ * ((k : ℝ) + 1) / M.γ ≤ Real.log (N k : ℝ) := by
        rw [← Real.log_exp (Δ * ((k : ℝ) + 1) / M.γ)]
        exact Real.log_le_log hexp_pos (Nat.le_ceil _)
      have hN_hi : Real.log (N k : ℝ) ≤ Δ * ((k : ℝ) + 1) / M.γ + Real.log 2 := by
        have hlt_add : (N k : ℝ) < Real.exp (Δ * ((k : ℝ) + 1) / M.γ) + 1 :=
          Nat.ceil_lt_add_one hexp_pos.le
        have h2 := Real.log_le_log hN_rpos (by linarith : (N k : ℝ) ≤ 2 * Real.exp _)
        rw [Real.log_mul (by norm_num) hexp_pos.ne', Real.log_exp] at h2
        linarith
      have hγ_lo : Δ * ((k : ℝ) + 1) ≤ M.γ * Real.log (N k : ℝ) := by
        have := mul_le_mul_of_nonneg_left hN_lo hγ_pos.le
        rwa [mul_div_cancel₀ _ hγ_pos.ne'] at this
      have hγ_hi : M.γ * Real.log (N k : ℝ) ≤ Δ * ((k : ℝ) + 1) + M.γ * Real.log 2 := by
        have := mul_le_mul_of_nonneg_left hN_hi hγ_pos.le
        rw [mul_add, mul_div_cancel₀ _ hγ_pos.ne'] at this
        exact this
      simp only [Function.iterate_one]
      exact ⟨by linarith, by linarith⟩
    have hx₀_log : ∀ r : ℕ, Real.log |deriv (M.toFun^[r]) x₀| = (r : ℝ) * α₀ := fun r ↦ by
      rw [M.log_abs_deriv_iterate hx₀_rep r]
      simp only [hx₀_iter, Finset.sum_const, Finset.card_range, nsmul_eq_mul, α₀]
    have hx₀_cyl : ∀ r : ℕ, x₀ ∈ M.cylinder (fun _ : Fin r ↦ (2 : ℕ+)) := fun r ↦
      (mem_cylinder_iff M).mpr fun j ↦ by rw [hx₀_iter j.1]; exact hx₀_int
    have hblk_tend : Tendsto (fun k : ℕ ↦
        Real.log |deriv (M.toFun^[L k]) (y k)| / (L k : ℝ)) atTop (𝓝 β) := by
      have h1 : Tendsto (fun k : ℕ ↦ (((k : ℝ) + 1) / ((k : ℝ) + 4)) * β) atTop (𝓝 β) := by
        simpa only [one_mul] using (tendsto_add_const_div_add_const 1 4).mul_const β
      have h2 : Tendsto (fun k : ℕ ↦
          (((k : ℝ) + 1) * ρ (k + 1) + (3 * Real.log M.C + 3 * M.γ * Real.log 2)) /
            ((k : ℝ) + 4)) atTop (𝓝 0) := by
        have hdiv_le : Tendsto (fun k : ℕ ↦
            1 * ρ (k + 1) + (3 * Real.log M.C + 3 * M.γ * Real.log 2) / ((k : ℝ) + 4))
            atTop (𝓝 (1 * 0 + 0)) := by
          have hdiv0 : Tendsto (fun k : ℕ ↦
              (3 * Real.log M.C + 3 * M.γ * Real.log 2) / ((k : ℝ) + 4)) atTop (𝓝 0) := by
            simpa only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using
              (tendsto_const_div_atTop_nhds_zero_nat _).comp (tendsto_add_atTop_nat 4)
          exact ((hρ_tend.comp (tendsto_add_atTop_nat 1)).const_mul 1).add hdiv0
        rw [mul_zero, add_zero] at hdiv_le
        refine squeeze_zero' (Eventually.of_forall fun k ↦ by
          have := (hρ_pos (k + 1)).le; have := (Real.log_pos M.hC).le
          have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2); positivity)
          (Eventually.of_forall fun k ↦ ?_) hdiv_le
        have hk4_pos : (0 : ℝ) < (k : ℝ) + 4 := by positivity
        rw [add_div, mul_div_right_comm]
        have hle1 : ((k : ℝ) + 1) / ((k : ℝ) + 4) ≤ 1 := (div_le_one hk4_pos).mpr (by linarith)
        linarith [mul_le_mul_of_nonneg_right hle1 (hρ_pos (k + 1)).le]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using h1.sub h2)
        (by simpa using h1.add h2) (fun k ↦ ?_) (fun k ↦ ?_)
      · have hdist := abs_sub_log_deriv_le_of_tempered hρ_dist
          (hy_cyl k (k + 1) le_rfl) (hx₀_cyl (k + 1))
        rw [hx₀_log (k + 1)] at hdist
        have hL_eq : L k = (k + 1) + 1 + 2 := rfl
        have hw_eq : (M.toFun^[(k + 1) + 1]) (y k) = w k := by
          rw [add_comm (k + 1) 1, Function.iterate_add_apply]
        have hcast : (((k + 1) + 1 + 2 : ℕ) : ℝ) = (k : ℝ) + 4 := by push_cast; ring
        rw [hL_eq, M.log_abs_deriv_iterate_add (hy_rep k) ((k + 1) + 1) 2,
          M.log_abs_deriv_iterate_add (hy_rep k) (k + 1) 1, hw_eq, hcast]
        change _ ≤ (Real.log |deriv (M.toFun^[k + 1]) (y k)| +
            Real.log |deriv (M.toFun^[1]) (z k)| +
            Real.log |deriv (M.toFun^[2]) (w k)|) / ((k : ℝ) + 4)
        have h1' : ((k : ℝ) + 1) * α₀ - ((k : ℝ) + 1) * ρ (k + 1) ≤
            Real.log |deriv (M.toFun^[k + 1]) (y k)| := by
          push_cast at hdist; linarith [(abs_sub_le_iff.mp hdist).2]
        have h2' := (hz_log k).1
        have h3' := (abs_le.mp (hbuf_le k 2 le_rfl)).1
        have hk4_pos : (0 : ℝ) < (k : ℝ) + 4 := by positivity
        rw [div_mul_eq_mul_div, ← sub_div, div_le_div_iff_of_pos_right hk4_pos]
        have hβ_eq : ((k : ℝ) + 1) * β = ((k : ℝ) + 1) * α₀ + Δ * ((k : ℝ) + 1) := by
          dsimp [Δ]; ring
        change -(2 * Real.log M.C + 2 * M.γ * Real.log 2) ≤
          Real.log |deriv (M.toFun^[2]) (w k)| at h3'
        have hγlog2 : 0 ≤ M.γ * Real.log 2 :=
          mul_nonneg hγ_pos.le (Real.log_nonneg (by norm_num))
        linarith
      · have hdist := abs_sub_log_deriv_le_of_tempered hρ_dist
          (hy_cyl k (k + 1) le_rfl) (hx₀_cyl (k + 1))
        rw [hx₀_log (k + 1)] at hdist
        have hL_eq : L k = (k + 1) + 1 + 2 := rfl
        have hw_eq : (M.toFun^[(k + 1) + 1]) (y k) = w k := by
          rw [add_comm (k + 1) 1, Function.iterate_add_apply]
        have hcast : (((k + 1) + 1 + 2 : ℕ) : ℝ) = (k : ℝ) + 4 := by push_cast; ring
        rw [hL_eq, M.log_abs_deriv_iterate_add (hy_rep k) ((k + 1) + 1) 2,
          M.log_abs_deriv_iterate_add (hy_rep k) (k + 1) 1, hw_eq, hcast]
        change (Real.log |deriv (M.toFun^[k + 1]) (y k)| +
            Real.log |deriv (M.toFun^[1]) (z k)| +
            Real.log |deriv (M.toFun^[2]) (w k)|) / ((k : ℝ) + 4) ≤ _
        have h1' : Real.log |deriv (M.toFun^[k + 1]) (y k)| ≤
            ((k : ℝ) + 1) * α₀ + ((k : ℝ) + 1) * ρ (k + 1) := by
          push_cast at hdist; linarith [(abs_sub_le_iff.mp hdist).1]
        have h2' := (hz_log k).2
        have h3' := (abs_le.mp (hbuf_le k 2 le_rfl)).2
        have hk4_pos : (0 : ℝ) < (k : ℝ) + 4 := by positivity
        rw [div_mul_eq_mul_div, ← add_div, div_le_div_iff_of_pos_right hk4_pos]
        have hβ_eq : ((k : ℝ) + 1) * β = ((k : ℝ) + 1) * α₀ + Δ * ((k : ℝ) + 1) := by
          dsimp [Δ]; ring
        change Real.log |deriv (M.toFun^[2]) (w k)| ≤
          2 * Real.log M.C + 2 * M.γ * Real.log 2 at h3'
        linarith
    have hCbuf_nn : 0 ≤ C_buf := (abs_nonneg _).trans (hbuf_le 0 0 (by decide))
    have hρ0_nn : 0 ≤ ρ 0 := (hρ_pos 0).le
    have hrem_le : ∀ k : ℕ, ∀ r : ℕ, r < L k →
        |(Real.log |deriv (M.toFun^[r]) (y k)|)| ≤ (α₀ + ρ 0 + Δ) * (L k : ℝ) + 2 * C_buf := by
      intro k r hr
      have hL_eq : (L k : ℝ) = (k : ℝ) + 4 := by dsimp [L]; push_cast; ring
      have hprefix : ∀ r' ≤ k + 1,
          |(Real.log |deriv (M.toFun^[r']) (y k)|)| ≤ (α₀ + ρ 0) * ((k : ℝ) + 4) := fun r' hr' ↦ by
        have hdist := abs_sub_log_deriv_le_of_tempered hρ_dist (hy_cyl k r' hr') (hx₀_cyl r')
        rw [hx₀_log r'] at hdist
        have hr'_le : (r' : ℝ) ≤ (k : ℝ) + 4 := by exact_mod_cast (by omega : r' ≤ k + 4)
        have h_abs := abs_sub_le
          (Real.log |deriv (M.toFun^[r']) (y k)|) ((r' : ℝ) * α₀) 0
        simp only [sub_zero] at h_abs
        rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hα₀_nn)] at h_abs
        have h_rho : (r' : ℝ) * ρ r' ≤ ((k : ℝ) + 4) * ρ 0 :=
          mul_le_mul hr'_le (hρ_anti (Nat.zero_le r')) (hρ_pos r').le (by positivity)
        have h_alp : (r' : ℝ) * α₀ ≤ ((k : ℝ) + 4) * α₀ :=
          mul_le_mul_of_nonneg_right hr'_le hα₀_nn
        linarith
      by_cases hr1 : r ≤ k + 1
      · exact (hprefix r hr1).trans (by rw [hL_eq]; nlinarith)
      · push Not at hr1
        have hz_abs : |(Real.log |deriv (M.toFun^[1]) (z k)|)| ≤ Δ * ((k : ℝ) + 1) + C_buf := by
          have hlogC_nn : 0 ≤ Real.log M.C := (Real.log_pos M.hC).le
          have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
          have hγlog2 : 0 ≤ M.γ * Real.log 2 := mul_nonneg hγ_pos.le hlog2_nn
          have hΔk : 0 ≤ Δ * ((k : ℝ) + 1) := by positivity
          have hzk := hz_log k
          simp only [Function.iterate_one] at hzk
          rw [abs_le]; dsimp [C_buf]
          exact ⟨by linarith [hzk.1], by linarith [hzk.2]⟩
        rcases (by dsimp [L] at hr; omega : r = k + 2 ∨ r = k + 3) with rfl | rfl
        · rw [show k + 2 = (k + 1) + 1 by omega, M.log_abs_deriv_iterate_add (hy_rep k) (k + 1) 1]
          have h_abs := abs_add_le (Real.log |deriv (M.toFun^[k + 1]) (y k)|)
            (Real.log |deriv (M.toFun^[1]) (z k)|)
          have hp := hprefix (k + 1) le_rfl
          rw [hL_eq]; nlinarith
        · have hw_eq : (M.toFun^[(k + 1) + 1]) (y k) = w k := by
            rw [add_comm (k + 1) 1, Function.iterate_add_apply]
          rw [show k + 3 = ((k + 1) + 1) + 1 by omega,
            M.log_abs_deriv_iterate_add (hy_rep k) ((k + 1) + 1) 1,
            M.log_abs_deriv_iterate_add (hy_rep k) (k + 1) 1, hw_eq]
          have h_abs1 := abs_add_le (Real.log |deriv (M.toFun^[k + 1]) (y k)| +
            Real.log |deriv (M.toFun^[1]) (z k)|) (Real.log |deriv (M.toFun^[1]) (w k)|)
          have h_abs2 := abs_add_le (Real.log |deriv (M.toFun^[k + 1]) (y k)|)
            (Real.log |deriv (M.toFun^[1]) (z k)|)
          have hp := hprefix (k + 1) le_rfl
          have hw1 := hbuf_le k 1 (by decide)
          rw [hL_eq]; nlinarith
    have htend := M.tendsto_log_deriv_div_of_blocks hx_rep hL_lo hL_hi hblk_tend
      (by positivity) (by positivity) hrem_le
    have hβ_nn : 0 ≤ β := hα₀_nn.trans hlt.le
    refine ⟨hβ_nn, x, hx_rep, ?_⟩
    rw [EReal.coe_ennreal_ofReal, max_eq_left hβ_nn]
    exact EReal.tendsto_coe.mpr htend

/-- Under `HasTemperedDistortion`, `M.lyapunovSpectrumDomain` is not bounded above. -/
theorem unbounded_lyapunovSpectrumDomain (M : MarkovRenyiMap)
    (htemp : M.HasTemperedDistortion) :
    ¬ BddAbove M.lyapunovSpectrumDomain := by
  obtain ⟨α₀, _, hsub⟩ := M.exists_Ici_subset_lyapunovSpectrumDomain htemp
  exact fun hbdd ↦ not_bddAbove_Ici α₀ (hbdd.mono hsub)

end Papers.arxiv_2506_16291.MarkovRenyiMap
