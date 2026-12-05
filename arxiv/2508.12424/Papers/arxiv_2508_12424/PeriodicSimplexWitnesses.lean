module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nolbert Morales and Edward A. Turner, "Generalized Quasispecies Model with Time Delays and Periodic
Fluctuations in Replication", arXiv:2508.12424 (arXiv:2508.12424v1),
https://arxiv.org/abs/2508.12424. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2508_12424/README.md. -/

public import Papers.arxiv_2508_12424.SimplexInvariance

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.ODE.ScalarComparison
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Periodic Positive Solutions, Witnesses, and Unrestricted-History Counterexamples

Formalization of the periodic positive solution invariance, explicit witnesses, and
unrestricted-history counterexamples in Section 2 (`\label{sec:model}`) of Nolbert Morales and
Edward A. Turner, *Generalized Quasispecies Model with Time Delays and Periodic Fluctuations in
Replication* (`arXiv:2508.12424v1`):

1. Membership in the canonical standard probability simplex
   `Set.range fun s : Convexity.StdSimplex ℝ (Fin (n + 1)) ↦ ⇑s.weights` for any `T`-periodic
   global solution taking values in `(0, 1)^{n+1}` on `[0, T]`
   (`periodic_mem_stdSimplex_of_mem_Ioo`, `\label{SolPe}`).
2. Concrete `2π`-periodic witness for `n = 1` (`periodic_witness_fin_two`) and negative benchmark
   witnesses (`exists_not_rowStochastic_and_not_isQuasispeciesSol`).
3. Formal counterexamples for the unrestricted-history hypothesis in Proposition `\label{vari_inva}`
   (see `Formalization notes` in `Papers/arxiv_2508_12424/README.md`): a global `[0, +∞)` logistic
   counterexample plus heterogeneous-delay stepping witness
   (`exists_not_stdSimplex_invariant_of_unrestricted_history`), and a global linear-rate
   counterexample valid on all of `ℝ`
   (`exists_global_not_stdSimplex_invariant_of_unrestricted_history`).
-/

public section

namespace Papers.arxiv_2508_12424

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Periodic positive solutions lie in `Σ_{n+1}` (`\label{SolPe}`) -/

private lemma periodic_mem_Icc_of_Icc {g : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hg_per : Function.Periodic g T) (t : ℝ) :
    ∃ r ∈ Icc 0 T, g t = g r := by
  let r : ℝ := Int.fract (t / T) * T
  refine ⟨r, mem_Icc_of_Ico (Int.fract_div_mul_self_mem_Ico T t hT), ?_⟩
  conv_lhs => rw [← Int.fract_div_mul_self_add_zsmul_eq T t hT.ne']
  exact hg_per.zsmul ⌊t / T⌋ r

private lemma periodic_mem_Ioo_of_Icc {g : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hg_per : Function.Periodic g T) (hg_Ioo : ∀ t ∈ Icc 0 T, g t ∈ Ioo 0 1) (t : ℝ) :
    g t ∈ Ioo 0 1 := by
  obtain ⟨r, hr, htr⟩ := periodic_mem_Icc_of_Icc hT hg_per t
  rw [htr]
  exact hg_Ioo r hr

/-- Proposition `\label{SolPe}`: any `T`-periodic global solution (`0 < T`) of the generalized
delayed quasispecies system taking values in `(0, 1)^{n+1}` on `[0, T]` lies in the standard
simplex `Σ_{n+1}` for all `t ∈ ℝ`, provided `f > 0` is continuous, `τ` is continuous, `Q` is
row-stochastic, and `ψ` is continuous on `[0, 1]` and positive on `(0, 1)`. -/
theorem periodic_mem_stdSimplex_of_mem_Ioo {n : ℕ}
    {f τ : Fin (n + 1) → ℝ → ℝ} {Q : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {ψ : ℝ → ℝ} {x : Fin (n + 1) → ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hf_pos : ∀ j t, 0 < f j t) (hf_cont : ∀ j, Continuous (f j))
    (htau_cont : ∀ j, Continuous (τ j))
    (hQ : ∀ t, Q t ∈ Matrix.rowStochastic ℝ (Fin (n + 1)))
    (hpsi_cont : ContinuousOn ψ (Icc 0 1)) (hpsi_pos : ∀ u ∈ Ioo 0 1, 0 < ψ u)
    (hx_sol : IsQuasispeciesSol n f τ Q ψ x) (hx_per : ∀ i, Function.Periodic (x i) T)
    (hx_Ioo : ∀ t ∈ Icc 0 T, ∀ i, x i t ∈ Ioo 0 1) :
    ∀ t : ℝ,
      (fun i ↦ x i t) ∈ Set.range fun s : Convexity.StdSimplex ℝ (Fin (n + 1)) ↦ ⇑s.weights := by
  have hx_cont : ∀ i, Continuous (x i) := fun i ↦
    continuous_iff_continuousAt.mpr fun t ↦ (hx_sol t i).continuousAt
  have hx_all_Ioo : ∀ t i, x i t ∈ Ioo 0 1 := fun t i ↦
    periodic_mem_Ioo_of_Icc hT (hx_per i) (fun s hs ↦ hx_Ioo s hs i) t
  have hphi : Continuous (outflowPhi n f τ ψ x) := by
    refine continuous_finsetSum Finset.univ fun j _ ↦ (hf_cont j).mul ?_
    exact hpsi_cont.comp_continuous ((hx_cont j).comp (continuous_id.sub (htau_cont j)))
      fun t ↦ Ioo_subset_Icc_self (hx_all_Ioo (t - τ j t) j)
  let z : ℝ → ℝ := fun t ↦ ∑ i, x i t
  have hz_deriv : ∀ t : ℝ, HasDerivAt z ((1 - z t) * outflowPhi n f τ ψ x t) t := fun t ↦ by
    refine (HasDerivAt.fun_sum fun i _ ↦ hx_sol t i).congr_deriv ?_
    exact sum_quasispeciesRhs_eq hQ t
  have hz_cont : ContinuousOn z (Icc 0 T) :=
    continuousOn_finsetSum Finset.univ fun i _ ↦ (hx_cont i).continuousOn
  have hz_per : z 0 = z T := by
    simp only [z]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simpa only [zero_add] using (hx_per i 0).symm
  obtain ⟨t₀, _, ht₀_zero⟩ := exists_hasDerivAt_eq_zero hT hz_cont hz_per fun t _ ↦ hz_deriv t
  have hphi_pos : 0 < outflowPhi n f τ ψ x t₀ := by
    rw [outflowPhi_apply]
    refine Finset.sum_pos (fun j _ ↦ ?_) Finset.univ_nonempty
    exact mul_pos (hf_pos j t₀) (hpsi_pos _ (hx_all_Ioo (t₀ - τ j t₀) j))
  have hsum₀ : ∑ i, x i t₀ = 1 := by
    rcases mul_eq_zero.mp ht₀_zero with h1 | h2
    · linarith
    · linarith
  have hsum_all : ∀ t : ℝ, ∑ i, x i t = 1 := fun t ↦
    sum_eq_one_on_of_isQuasispeciesSolOn ordConnected_univ (mem_univ t₀) hQ hphi.continuousOn
      (hx_sol.on univ) hsum₀ t (mem_univ t)
  exact fun t ↦ Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr
    ⟨fun i ↦ (hx_all_Ioo t i).1.le, hsum_all t⟩

/-! ### 2. Time-varying `2π`-periodic witness and negative benchmark witnesses -/

/-- Concrete intended-domain witness for `n = 1` and period `T = 2π` with time-varying positive
periodic replication rates `f₀(t) = 2 + sin t`, `f₁(t) = 2 + cos t`, time-varying delays
`τ₀(t) = 1 + sin t`, `τ₁(t) = 1 + cos t`, row-stochastic mutation matrix `Q_{ji}(t) = 1/2`,
logistic nonlinearity `ψ(u) = u * (1 - u)`, and periodic solution `x₀(t) = x₁(t) = 1/2`. -/
theorem periodic_witness_fin_two :
    let T : ℝ := 2 * Real.pi
    let f : Fin 2 → ℝ → ℝ := fun j t ↦ if j = 0 then 2 + Real.sin t else 2 + Real.cos t
    let τ : Fin 2 → ℝ → ℝ := fun j t ↦ if j = 0 then 1 + Real.sin t else 1 + Real.cos t
    let Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ 1 / 2
    let ψ : ℝ → ℝ := fun u ↦ u * (1 - u)
    let x : Fin 2 → ℝ → ℝ := fun _ _ ↦ 1 / 2
    0 < T ∧ (∀ j t, 0 < f j t) ∧ (∀ j, Function.Periodic (f j) T) ∧
      (∀ j t, 0 ≤ τ j t ∧ τ j t ≤ 2) ∧ (∀ j, Function.Periodic (τ j) T) ∧
      (∀ t, Q t ∈ Matrix.rowStochastic ℝ (Fin 2)) ∧ IsQuasispeciesSol 1 f τ Q ψ x ∧
      (∀ i, Function.Periodic (x i) T) ∧
      ∀ t : ℝ,
        (fun i ↦ x i t) ∈ Set.range fun s : Convexity.StdSimplex ℝ (Fin 2) ↦ ⇑s.weights := by
  intro T f τ Q ψ x
  refine ⟨by dsimp only [T]; positivity, fun j t ↦ ?_, fun j t ↦ ?_, fun j t ↦ ?_,
    fun j t ↦ ?_, ?_, ?_, fun _ _ ↦ rfl,
    fun _ ↦ Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr
      ⟨fun _ ↦ by norm_num, by simp [x]⟩⟩
  · dsimp only [f]
    split_ifs
    · linarith [Real.neg_one_le_sin t]
    · linarith [Real.neg_one_le_cos t]
  · fin_cases j <;> simp [f, T]
  · dsimp only [τ]
    split_ifs
    · exact ⟨by linarith [Real.neg_one_le_sin t], by linarith [Real.sin_le_one t]⟩
    · exact ⟨by linarith [Real.neg_one_le_cos t], by linarith [Real.cos_le_one t]⟩
  · fin_cases j <;> simp [τ, T]
  · intro _
    refine Matrix.mem_rowStochastic.mpr ⟨fun _ _ ↦ by dsimp only [Q, Matrix.of_apply]; norm_num, ?_⟩
    ext i
    fin_cases i <;> simp [Q, Matrix.mulVec, dotProduct]
  · intro t i
    have hrhs : quasispeciesRhs 1 f τ Q ψ x t i = 0 := by
      simp only [quasispeciesRhs_apply, outflowPhi_apply, Fin.sum_univ_succ,
        Fin.succ_zero_eq_one, Q, Matrix.of_apply, ψ, x]
      ring
    rw [hrhs]
    exact hasDerivAt_const t (1 / 2 : ℝ)

/-- Negative benchmark witnesses confirming that neither `Matrix.rowStochastic` nor
`IsQuasispeciesSol` holds vacuously. -/
theorem exists_not_rowStochastic_and_not_isQuasispeciesSol :
    (∃ Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ,
      ¬ ∀ t, Q t ∈ Matrix.rowStochastic ℝ (Fin 2)) ∧
    (∃ (f τ : Fin 2 → ℝ → ℝ) (Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (ψ : ℝ → ℝ)
      (x : Fin 2 → ℝ → ℝ),
        (∀ t, Q t ∈ Matrix.rowStochastic ℝ (Fin 2)) ∧
        ¬ IsQuasispeciesSol 1 f τ Q ψ x) := by
  refine ⟨⟨fun _ ↦ Matrix.of fun _ _ ↦ 1, fun hQ ↦ ?_⟩,
    ⟨fun _ _ ↦ 1, fun _ _ ↦ 0, fun _ ↦ Matrix.of fun _ _ ↦ 1 / 2, id,
      fun i _ ↦ if i = 0 then 1 else 0, fun _ ↦ ?_, fun hsol ↦ ?_⟩⟩
  · have hsum := Matrix.sum_row_of_mem_rowStochastic (hQ 0) 0
    simp [Matrix.of_apply] at hsum
  · refine Matrix.mem_rowStochastic.mpr ⟨fun _ _ ↦ by norm_num, ?_⟩
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct]
  · have h0 := (hsol 0 0).unique (hasDerivAt_const (0 : ℝ) (1 : ℝ))
    simp only [quasispeciesRhs_apply, outflowPhi_apply, Fin.sum_univ_succ,
      Fin.succ_zero_eq_one, Matrix.of_apply, id_eq] at h0
    norm_num at h0

/-! ### 3. Counterexamples to unrestricted-history invariance (Formalization notes) -/

private lemma one_mem_rowStochastic_fin_two :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.rowStochastic ℝ (Fin 2) := by
  refine Matrix.mem_rowStochastic.mpr ⟨fun i j ↦ ?_, by simp⟩
  fin_cases i <;> fin_cases j <;> simp

private lemma maxDelay_const_one :
    maxDelay 1 1 (fun (_ : Fin 2) (_ : ℝ) ↦ (1 : ℝ)) = 1 := by
  simp [maxDelay_def]

private noncomputable def counterexPoly (t : ℝ) : ℝ :=
  t ^ 3 / 3 - 3 * t ^ 2 / 2 + 2 * t

private lemma hasDerivAt_counterexPoly (t : ℝ) :
    HasDerivAt counterexPoly (t ^ 2 - 3 * t + 2) t := by
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
    have h := (hasDerivAt_id t).mul (hasDerivAt_id t)
    have heq : (fun s : ℝ ↦ s ^ 2) = fun s : ℝ ↦ s * s := by funext s; ring
    rw [heq]
    exact h.congr_deriv (by dsimp only [id_eq]; ring)
  have hcube : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * t ^ 2) t := by
    have h := hsq.mul (hasDerivAt_id t)
    have heq : (fun s : ℝ ↦ s ^ 3) = fun s : ℝ ↦ s ^ 2 * s := by funext s; ring
    rw [heq]
    exact h.congr_deriv (by dsimp only [id_eq]; ring)
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (t ^ 2) t :=
    (hcube.div_const (3 : ℝ)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 2 / 2) (3 * t) t :=
    ((hsq.const_mul (3 : ℝ)).div_const (2 : ℝ)).congr_deriv (by ring)
  have h3 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  exact (h1.sub h2).add h3

private noncomputable def counterexPsi (u : ℝ) : ℝ :=
  u * (1 - u)

private lemma counterexPsi_one_sub (u : ℝ) : counterexPsi (1 - u) = counterexPsi u := by
  simp only [counterexPsi]
  ring

private noncomputable def stepBranch (k : ℕ) (prev : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 - (1 - 2 * prev k) *
    Real.exp (-2 * ∫ s in (k : ℝ)..t, counterexPsi (prev (s - 1)))) / 2

private noncomputable def stepSol₀ : ℕ → ℝ → ℝ
  | 0, t => t
  | k + 1, t => if t ≤ (k : ℝ) then stepSol₀ k t else stepBranch k (stepSol₀ k) t

private lemma stepSol₀_eq_of_le {m n : ℕ} (hmn : m ≤ n) {t : ℝ} (ht : t ≤ (m : ℝ)) :
    stepSol₀ n t = stepSol₀ m t := by
  induction n with
  | zero =>
      obtain rfl : m = 0 := Nat.le_zero.mp hmn
      rfl
  | succ k ih =>
      rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
      · rfl
      · have hmk : m ≤ k := Nat.lt_succ_iff.mp hlt
        have htk : t ≤ (k : ℝ) := ht.trans (Nat.cast_le.mpr hmk)
        simp only [stepSol₀, htk, ↓reduceIte]
        exact ih hmk

private lemma continuous_stepSol₀ (k : ℕ) : Continuous (stepSol₀ k) := by
  induction k with
  | zero => exact continuous_id
  | succ k ih =>
      have hg : Continuous (fun s ↦ counterexPsi (stepSol₀ k (s - 1))) := by
        have hcomp : Continuous (fun s ↦ stepSol₀ k (s - 1)) :=
          ih.comp (continuous_id.sub continuous_const)
        exact hcomp.mul (continuous_const.sub hcomp)
      have hprim : Continuous (fun t ↦ ∫ s in (k : ℝ)..t, counterexPsi (stepSol₀ k (s - 1))) :=
        intervalIntegral.continuous_primitive (fun a b ↦ hg.intervalIntegrable a b) (k : ℝ)
      have hbr : Continuous (stepBranch k (stepSol₀ k)) := by
        unfold stepBranch
        exact (continuous_const.sub
          (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul hprim)))).div_const
          2
      refine continuous_if_le continuous_id continuous_const ih.continuousOn hbr.continuousOn
        fun t ht ↦ ?_
      simp [ht, stepBranch]

private lemma hasDerivAt_stepBranch (k : ℕ) (t : ℝ) :
    HasDerivAt (stepBranch k (stepSol₀ k))
      ((1 - 2 * stepBranch k (stepSol₀ k) t) * counterexPsi (stepSol₀ k (t - 1))) t := by
  let g : ℝ → ℝ := fun s ↦ counterexPsi (stepSol₀ k (s - 1))
  have hg : Continuous g := by
    have hcomp : Continuous (fun s ↦ stepSol₀ k (s - 1)) :=
      (continuous_stepSol₀ k).comp (continuous_id.sub continuous_const)
    exact hcomp.mul (continuous_const.sub hcomp)
  have hint : HasDerivAt (fun u ↦ ∫ s in (k : ℝ)..u, g s) (g t) t :=
    (hg.integral_hasStrictDerivAt (k : ℝ) t).hasDerivAt
  have hexp : HasDerivAt (fun u ↦ Real.exp (-2 * ∫ s in (k : ℝ)..u, g s))
      (Real.exp (-2 * ∫ s in (k : ℝ)..t, g s) * (-2 * g t)) t :=
    (hint.const_mul (-2 : ℝ)).exp
  have hbr : HasDerivAt (stepBranch k (stepSol₀ k))
      ((0 - (1 - 2 * stepSol₀ k k) *
        (Real.exp (-2 * ∫ s in (k : ℝ)..t, g s) * (-2 * g t))) / 2) t := by
    unfold stepBranch
    exact ((hasDerivAt_const t (1 : ℝ)).sub (hexp.const_mul (1 - 2 * stepSol₀ k k))).div_const 2
  refine hbr.congr_deriv ?_
  dsimp only [stepBranch, g]
  ring

private noncomputable def counterexExt₀ (t : ℝ) : ℝ :=
  stepSol₀ (Nat.floor (max t 0) + 1) t

private noncomputable def counterexExtSol (i : Fin 2) (t : ℝ) : ℝ :=
  if i = 0 then counterexExt₀ t else 1 - counterexExt₀ t

private lemma counterexExt₀_eq_stepSol₀ {k : ℕ} {t : ℝ} (ht : t ≤ (k : ℝ)) :
    counterexExt₀ t = stepSol₀ k t := by
  let n : ℕ := Nat.floor (max t 0) + 1
  have htn : t ≤ (n : ℝ) := by
    have hlt : max t 0 < (Nat.floor (max t 0) : ℝ) + 1 := Nat.lt_floor_add_one (max t 0)
    have hle : t ≤ max t 0 := le_max_left t 0
    have hcast : (n : ℝ) = (Nat.floor (max t 0) : ℝ) + 1 := by simp [n]
    linarith
  rcases le_total n k with hnk | hkn
  · exact (stepSol₀_eq_of_le hnk htn).symm
  · exact stepSol₀_eq_of_le hkn ht

private lemma continuous_counterexExt₀ : Continuous counterexExt₀ := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  let k : ℕ := Nat.floor (max t 0) + 1
  have htk : t < (k : ℝ) := by
    have hlt : max t 0 < (Nat.floor (max t 0) : ℝ) + 1 := Nat.lt_floor_add_one (max t 0)
    have hle : t ≤ max t 0 := le_max_left t 0
    have hcast : (k : ℝ) = (Nat.floor (max t 0) : ℝ) + 1 := by simp [k]
    linarith
  have hev : counterexExt₀ =ᶠ[𝓝 t] stepSol₀ k :=
    Filter.eventually_of_mem (Iio_mem_nhds htk) fun s hs ↦ counterexExt₀_eq_stepSol₀ hs.le
  exact (continuous_stepSol₀ k).continuousAt.congr_of_eventuallyEq hev

private lemma counterexExt₀_of_nonpos {t : ℝ} (ht : t ≤ 0) : counterexExt₀ t = t := by
  rw [counterexExt₀_eq_stepSol₀ (k := 0) (by simpa using ht)]
  rfl

private lemma counterexExt₀_eq_stepBranch_on_Ico (k : ℕ) {s : ℝ}
    (hs : s ∈ Ico (k : ℝ) ((k + 1 : ℕ) : ℝ)) :
    counterexExt₀ s = stepBranch k (stepSol₀ k) s := by
  rw [counterexExt₀_eq_stepSol₀ hs.2.le]
  rcases eq_or_lt_of_le hs.1 with rfl | hlt
  · simp [stepSol₀, stepBranch]
  · simp [stepSol₀, not_le.mpr hlt]

private lemma counterexExt₀_one_lt_zero : counterexExt₀ 1 < 0 := by
  have h1 : counterexExt₀ 1 = stepBranch 0 (stepSol₀ 0) 1 := by
    rw [counterexExt₀_eq_stepSol₀ (k := 1) (by norm_num)]
    have hnot : ¬ ((1 : ℝ) ≤ ((0 : ℕ) : ℝ)) := by norm_num
    simp only [stepSol₀, hnot, ↓reduceIte]
  rw [h1]
  unfold stepBranch
  have h0 : stepSol₀ 0 (0 : ℕ) = 0 := by simp [stepSol₀]
  rw [h0]
  have hint : ∫ s in ((0 : ℕ) : ℝ)..1, counterexPsi (stepSol₀ 0 (s - 1)) = -5 / 6 := by
    have hderiv : ∀ s ∈ Set.uIcc ((0 : ℕ) : ℝ) 1,
        HasDerivAt (fun u ↦ -counterexPoly u) (counterexPsi (stepSol₀ 0 (s - 1))) s := by
      intro s _
      refine (hasDerivAt_counterexPoly s).neg.congr_deriv ?_
      simp only [stepSol₀, counterexPsi]
      ring
    have hcont : Continuous (fun s : ℝ ↦ counterexPsi (stepSol₀ 0 (s - 1))) := by
      simp only [stepSol₀, counterexPsi]
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ 1)]
    norm_num [counterexPoly]
  rw [hint]
  have hexp : 1 < Real.exp (-2 * (-5 / 6 : ℝ)) := Real.one_lt_exp_iff.mpr (by norm_num)
  linarith

private lemma hasDerivWithinAt_counterexExt₀_zero :
    HasDerivWithinAt counterexExt₀
      ((1 - 2 * counterexExt₀ 0) * counterexPsi (counterexExt₀ (0 - 1))) (Ici 0) 0 := by
  have hev : counterexExt₀ =ᶠ[𝓝[Ici (0 : ℝ)] 0] stepBranch 0 (stepSol₀ 0) :=
    Filter.eventually_of_mem (Ico_mem_nhdsGE (by norm_num : (0 : ℝ) < ((0 + 1 : ℕ) : ℝ)))
      fun s hs ↦ counterexExt₀_eq_stepBranch_on_Ico 0 (by simpa using hs)
  have h0 : counterexExt₀ 0 = stepBranch 0 (stepSol₀ 0) 0 :=
    counterexExt₀_eq_stepBranch_on_Ico 0 (by simp)
  have hm1 : counterexExt₀ (0 - 1) = stepSol₀ 0 (0 - 1) :=
    counterexExt₀_eq_stepSol₀ (k := 0) (by norm_num)
  rw [h0, hm1]
  exact (hasDerivAt_stepBranch 0 0).hasDerivWithinAt.congr_of_eventuallyEq hev h0

private lemma hasDerivAt_counterexExt₀_succ (m : ℕ) :
    HasDerivAt counterexExt₀
      ((1 - 2 * counterexExt₀ ((m + 1 : ℕ) : ℝ)) *
        counterexPsi (counterexExt₀ (((m + 1 : ℕ) : ℝ) - 1)))
      ((m + 1 : ℕ) : ℝ) := by
  have hm_lt : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by
    simp only [Nat.cast_add, Nat.cast_one]
    linarith
  have hm1_lt : ((m + 1 : ℕ) : ℝ) < ((m + 2 : ℕ) : ℝ) := by
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    linarith
  have htm1 : counterexExt₀ (((m + 1 : ℕ) : ℝ) - 1) = stepSol₀ m (((m + 1 : ℕ) : ℝ) - 1) := by
    refine counterexExt₀_eq_stepSol₀ ?_
    simp only [Nat.cast_add, Nat.cast_one]
    linarith
  have htm1' : counterexExt₀ (((m + 1 : ℕ) : ℝ) - 1) =
      stepSol₀ (m + 1) (((m + 1 : ℕ) : ℝ) - 1) := by
    refine counterexExt₀_eq_stepSol₀ ?_
    simp only [Nat.cast_add, Nat.cast_one]
    linarith
  have hright_ev :
      counterexExt₀ =ᶠ[𝓝[Ici ((m + 1 : ℕ) : ℝ)] ((m + 1 : ℕ) : ℝ)]
        stepBranch (m + 1) (stepSol₀ (m + 1)) :=
    Filter.eventually_of_mem (Ico_mem_nhdsGE hm1_lt) fun s hs ↦
      counterexExt₀_eq_stepBranch_on_Ico (m + 1) hs
  have hright_t :
      counterexExt₀ ((m + 1 : ℕ) : ℝ) = stepBranch (m + 1) (stepSol₀ (m + 1)) ((m + 1 : ℕ) : ℝ) :=
    counterexExt₀_eq_stepBranch_on_Ico (m + 1) ⟨le_rfl, hm1_lt⟩
  have hright : HasDerivWithinAt counterexExt₀
      ((1 - 2 * counterexExt₀ ((m + 1 : ℕ) : ℝ)) *
        counterexPsi (counterexExt₀ (((m + 1 : ℕ) : ℝ) - 1)))
      (Ici ((m + 1 : ℕ) : ℝ)) ((m + 1 : ℕ) : ℝ) := by
    rw [hright_t, htm1']
    exact (hasDerivAt_stepBranch (m + 1) ((m + 1 : ℕ) : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq
      hright_ev hright_t
  have hleft_ev :
      counterexExt₀ =ᶠ[𝓝[Iic ((m + 1 : ℕ) : ℝ)] ((m + 1 : ℕ) : ℝ)]
        stepBranch m (stepSol₀ m) := by
    refine Filter.eventually_of_mem (Ioc_mem_nhdsLE hm_lt) fun s hs ↦ ?_
    rw [counterexExt₀_eq_stepSol₀ hs.2]
    simp [stepSol₀, not_le.mpr hs.1]
  have hleft_t :
      counterexExt₀ ((m + 1 : ℕ) : ℝ) = stepBranch m (stepSol₀ m) ((m + 1 : ℕ) : ℝ) := by
    rw [counterexExt₀_eq_stepSol₀ (k := m + 1) le_rfl]
    simp [stepSol₀]
  have hleft : HasDerivWithinAt counterexExt₀
      ((1 - 2 * counterexExt₀ ((m + 1 : ℕ) : ℝ)) *
        counterexPsi (counterexExt₀ (((m + 1 : ℕ) : ℝ) - 1)))
      (Iic ((m + 1 : ℕ) : ℝ)) ((m + 1 : ℕ) : ℝ) := by
    rw [hleft_t, htm1]
    exact (hasDerivAt_stepBranch m ((m + 1 : ℕ) : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq
      hleft_ev hleft_t
  exact hasDerivWithinAt_univ.mp (by rw [← Set.Iic_union_Ici]; exact hleft.union hright)

private lemma hasDerivWithinAt_counterexExt₀_Ici {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt counterexExt₀
      ((1 - 2 * counterexExt₀ t) * counterexPsi (counterexExt₀ (t - 1))) (Ici 0) t := by
  obtain ⟨k, hk_le, hlt_k1⟩ : ∃ k : ℕ, (k : ℝ) ≤ t ∧ t < ((k + 1 : ℕ) : ℝ) :=
    ⟨Nat.floor t, Nat.floor_le ht, by
      simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one t⟩
  rcases lt_or_eq_of_le hk_le with hkt | rfl
  · have htm1_le : t - 1 ≤ (k : ℝ) := by
      have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by simp
      linarith
    have htm1_eq : counterexExt₀ (t - 1) = stepSol₀ k (t - 1) :=
      counterexExt₀_eq_stepSol₀ htm1_le
    have ht_eq : counterexExt₀ t = stepBranch k (stepSol₀ k) t :=
      counterexExt₀_eq_stepBranch_on_Ico k ⟨hk_le, hlt_k1⟩
    have hev : counterexExt₀ =ᶠ[𝓝 t] stepBranch k (stepSol₀ k) :=
      Filter.eventually_of_mem (Ioo_mem_nhds hkt hlt_k1) fun s hs ↦
        counterexExt₀_eq_stepBranch_on_Ico k ⟨hs.1.le, hs.2⟩
    have hd : HasDerivAt counterexExt₀
        ((1 - 2 * counterexExt₀ t) * counterexPsi (counterexExt₀ (t - 1))) t := by
      rw [ht_eq, htm1_eq]
      exact (hasDerivAt_stepBranch k t).congr_of_eventuallyEq hev
    exact hd.hasDerivWithinAt
  · cases k with
    | zero => simpa using hasDerivWithinAt_counterexExt₀_zero
    | succ m => exact (hasDerivAt_counterexExt₀_succ m).hasDerivWithinAt

/-- Formal counterexample to the unguarded statement of Proposition `\label{vari_inva}` in
`arXiv:2508.12424v1` (see `Formalization notes` in `Papers/arxiv_2508_12424/README.md`):
1. Without restricting the initial history `φ` to `[0, 1]^{n+1}` on `[t₀ - γ, t₀)`, a continuous
   solution on `[0, +∞)` starting at `φ(0) = (0, 1) ∈ Σ₂` with logistic rate
   `ψ(u) = u * (1 - u)` (satisfying `ψ ∈ C([0, 1], [0, 1])` and `ψ(u) = 0 ↔ u = 0 ∨ u = 1`),
   constant `1`-periodic replication `f ≡ 1`, `1`-periodic row-stochastic mutation `Q ≡ 1`, and
   constant `1`-periodic delay `τ ≡ 1` exits `Σ₂` at `t = 1`.
2. With heterogeneous delays `τ₀ ≡ 0` and `τ₁ ≡ 1`, `maxDelay 1 1 τ = 1` while
   `(1/2) - τ₀(1/2) = 1/2 > 0`, so `t - τ₀(t)` enters `(t₀, t₀ + γ]` inside `(t₀, t₀ + γ]`. -/
theorem exists_not_stdSimplex_invariant_of_unrestricted_history :
    (∃ (f τ : Fin 2 → ℝ → ℝ) (Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (ψ : ℝ → ℝ)
      (x : Fin 2 → ℝ → ℝ),
        (∀ j t, 0 < f j t) ∧ (∀ j, Continuous (f j)) ∧
        (∀ j, Function.Periodic (f j) 1) ∧
        (∀ j t, 0 ≤ τ j t ∧ τ j t ≤ 1) ∧ (∀ j, Continuous (τ j)) ∧
        (∀ j, Function.Periodic (τ j) 1) ∧ maxDelay 1 1 τ = 1 ∧
        (∀ t, Q t ∈ Matrix.rowStochastic ℝ (Fin 2)) ∧
        Continuous Q ∧ Function.Periodic Q 1 ∧
        Continuous ψ ∧ (∀ u ∈ Icc 0 1, ψ u ∈ Icc 0 1) ∧
        (∀ u ∈ Icc 0 1, ψ u = 0 ↔ u = 0 ∨ u = 1) ∧
        (∀ u ∈ Ioo 0 1, 0 < ψ u) ∧
        (∀ i, Continuous (x i)) ∧
        IsQuasispeciesSolOn 1 f τ Q ψ x (Ici 0) ∧
        ((fun i ↦ x i 0) ∈
          Set.range fun s : Convexity.StdSimplex ℝ (Fin 2) ↦ ⇑s.weights) ∧
        (1 ∈ Ici (0 : ℝ) ∧ (fun i ↦ x i 1) ∉
          Set.range fun s : Convexity.StdSimplex ℝ (Fin 2) ↦ ⇑s.weights)) ∧
    (∃ τ : Fin 2 → ℝ → ℝ,
      (∀ j t, 0 ≤ τ j t ∧ τ j t ≤ 1) ∧ (∀ j, Continuous (τ j)) ∧
      (∀ j, Function.Periodic (τ j) 1) ∧ maxDelay 1 1 τ = 1 ∧
      (1 / 2 : ℝ) ∈ Ioc 0 (0 + maxDelay 1 1 τ) ∧ 0 < (1 / 2 : ℝ) - τ 0 (1 / 2)) := by
  have hmd_het : maxDelay 1 1 (fun j _ ↦ if j = 0 then (0 : ℝ) else 1) = 1 := by
    rw [maxDelay_def]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
      fin_cases j <;> simp
    · simp
  refine ⟨⟨fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ),
    counterexPsi, counterexExtSol, fun _ _ ↦ zero_lt_one, fun _ ↦ continuous_const,
    fun _ _ ↦ rfl, fun _ _ ↦ ⟨zero_le_one, le_rfl⟩, fun _ ↦ continuous_const, fun _ _ ↦ rfl,
    maxDelay_const_one, fun _ ↦ one_mem_rowStochastic_fin_two, continuous_const, fun _ ↦ rfl,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨zero_le_one, ?_⟩⟩,
    ⟨fun j _ ↦ if j = 0 then 0 else 1, ?_, ?_, fun _ _ ↦ rfl, hmd_het, ?_, by norm_num⟩⟩
  · exact continuous_id.mul (continuous_const.sub continuous_id)
  · intro u hu
    simp only [counterexPsi, mem_Icc]
    exact ⟨mul_nonneg hu.1 (sub_nonneg.mpr hu.2), by nlinarith [hu.1, hu.2]⟩
  · intro u _
    simp only [counterexPsi, mul_eq_zero, sub_eq_zero]
    constructor <;> rintro (h | h) <;> [exact Or.inl h; exact Or.inr (by linarith);
      exact Or.inl h; exact Or.inr (by linarith)]
  · intro u hu
    exact mul_pos hu.1 (sub_pos.mpr hu.2)
  · intro i
    fin_cases i
    · change Continuous (counterexExtSol 0)
      have hx0 : counterexExtSol 0 = counterexExt₀ := funext fun _ ↦ rfl
      rw [hx0]
      exact continuous_counterexExt₀
    · change Continuous (counterexExtSol 1)
      have hx1 : counterexExtSol 1 = fun t ↦ 1 - counterexExt₀ t := funext fun _ ↦ rfl
      rw [hx1]
      exact continuous_const.sub continuous_counterexExt₀
  · intro t ht i
    have hphi : outflowPhi 1 (fun _ _ ↦ 1) (fun _ _ ↦ 1) counterexPsi counterexExtSol t =
        2 * counterexPsi (counterexExt₀ (t - 1)) := by
      simp only [outflowPhi_apply, Fin.sum_univ_succ, Fin.succ_zero_eq_one,
        counterexExtSol, ↓reduceIte, Fin.isValue, one_ne_zero, one_mul]
      rw [counterexPsi_one_sub]
      ring
    fin_cases i
    · change HasDerivWithinAt (fun s ↦ counterexExtSol 0 s)
        (quasispeciesRhs 1 (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ ↦ 1) counterexPsi
          counterexExtSol t 0) (Ici 0) t
      have heq : (fun s ↦ counterexExtSol 0 s) = counterexExt₀ := by
        funext s
        simp [counterexExtSol]
      rw [heq]
      refine (hasDerivWithinAt_counterexExt₀_Ici ht).congr_deriv ?_
      rw [quasispeciesRhs_apply, hphi]
      simp only [Fin.sum_univ_succ, Fin.succ_zero_eq_one, Matrix.one_apply,
        ↓reduceIte, Fin.isValue, one_ne_zero, counterexExtSol]
      ring
    · change HasDerivWithinAt (fun s ↦ counterexExtSol 1 s)
        (quasispeciesRhs 1 (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ ↦ 1) counterexPsi
          counterexExtSol t 1) (Ici 0) t
      have heq : (fun s ↦ counterexExtSol 1 s) = fun s ↦ 1 - counterexExt₀ s := by
        funext s
        simp [counterexExtSol]
      rw [heq]
      refine ((hasDerivWithinAt_const t (Ici 0) (1 : ℝ)).sub
        (hasDerivWithinAt_counterexExt₀_Ici ht)).congr_deriv ?_
      rw [quasispeciesRhs_apply, hphi]
      simp only [Fin.sum_univ_succ, Fin.succ_zero_eq_one, Matrix.one_apply,
        ↓reduceIte, Fin.isValue, one_ne_zero, zero_ne_one, counterexExtSol]
      rw [counterexPsi_one_sub]
      ring
  · refine Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i
      · simp [counterexExtSol, counterexExt₀_of_nonpos le_rfl]
      · simp [counterexExtSol, counterexExt₀_of_nonpos le_rfl]
    · simp [Fin.sum_univ_two, counterexExtSol]
  · intro hmem
    have hnn := (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hmem).1 0
    simp only [counterexExtSol, ↓reduceIte] at hnn
    linarith [counterexExt₀_one_lt_zero]
  · intro j _
    fin_cases j <;> simp
  · intro j
    fin_cases j <;> exact continuous_const
  · simp only [mem_Ioc, zero_add, hmd_het]
    norm_num

private lemma exists_globalCounterex_rate :
    ∃ c ∈ Ioo (0 : ℝ) 2, c * Real.exp c = 3 * Real.pi / 2 := by
  let g : ℝ → ℝ := fun c ↦ c * Real.exp c
  have hg_cont : ContinuousOn g (Icc (0 : ℝ) 2) :=
    (continuous_id.mul Real.continuous_exp).continuousOn
  have hmem : 3 * Real.pi / 2 ∈ Ioo (g 0) (g 2) := by
    have h0 : g 0 = 0 := by simp [g]
    have h2 : 6 < g 2 := by
      have hexp2 : (3 : ℝ) < Real.exp 2 := by
        linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
      dsimp only [g]
      linarith
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hpi_le : Real.pi ≤ 4 := Real.pi_le_four
    exact ⟨by linarith, by linarith⟩
  exact intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 2) hg_cont hmem

private lemma sin_sub_three_halves_pi (u : ℝ) :
    Real.sin (u - 3 * Real.pi / 2) = Real.cos u := by
  have h1 : u - 3 * Real.pi / 2 = u + Real.pi / 2 - 2 * Real.pi := by ring
  rw [h1, Real.sin_sub_two_pi, Real.sin_add_pi_div_two]

/-- Global counterexample to the unrestricted-history hypothesis in Proposition `\label{vari_inva}`
of `arXiv:2508.12424v1` (see `Formalization notes` in `Papers/arxiv_2508_12424/README.md`):
for the unique rate `c ∈ (0, 2)` satisfying `c * exp c = 3π/2`, with constant `1`-periodic
replication `f ≡ c`, constant `1`-periodic delay `τ ≡ 1`, `1`-periodic identity mutation `Q ≡ 1`,
and linear rate `ψ = id`, the global smooth solution `x₀(t) = exp (-c * t) * sin (3π/2 * t)`,
`x₁(t) = 1 - x₀(t)` solves the delayed quasispecies system on all of `ℝ` (hence on `[0, ∞)`),
starts at `x(0) = (0, 1) ∈ Σ₂`, and exits `Σ₂` at `t = 1` with `x₀(1) = -exp (-c) < 0`. -/
theorem exists_global_not_stdSimplex_invariant_of_unrestricted_history :
    ∃ c : ℝ,
      let f : Fin 2 → ℝ → ℝ := fun _ _ ↦ c
      let τ : Fin 2 → ℝ → ℝ := fun _ _ ↦ 1
      let Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
      let ψ : ℝ → ℝ := id
      let x₀ : ℝ → ℝ := fun t ↦ Real.exp (-c * t) * Real.sin (3 * Real.pi / 2 * t)
      let x₁ : ℝ → ℝ := fun t ↦ 1 - x₀ t
      0 < c ∧ (∀ j t, 0 < f j t) ∧ (∀ j, Continuous (f j)) ∧
      (∀ j, Function.Periodic (f j) 1) ∧
      (∀ j t, 0 ≤ τ j t ∧ τ j t ≤ 1) ∧ (∀ j, Continuous (τ j)) ∧
      (∀ j, Function.Periodic (τ j) 1) ∧
      (∀ t, Q t ∈ Matrix.rowStochastic ℝ (Fin 2)) ∧
      Continuous Q ∧ Function.Periodic Q 1 ∧
      maxDelay 1 1 τ = 1 ∧ IsQuasispeciesSol 1 f τ Q ψ ![x₀, x₁] ∧
      ((fun i ↦ ![x₀, x₁] i 0) ∈
        Set.range fun s : Convexity.StdSimplex ℝ (Fin 2) ↦ ⇑s.weights) ∧
      ((fun i ↦ ![x₀, x₁] i 1) ∉
        Set.range fun s : Convexity.StdSimplex ℝ (Fin 2) ↦ ⇑s.weights) := by
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_globalCounterex_rate
  refine ⟨c, ?_⟩
  intro f τ Q ψ x₀ x₁
  refine ⟨hc_mem.1, fun _ _ ↦ hc_mem.1, fun _ ↦ continuous_const, fun _ _ ↦ rfl,
    fun _ _ ↦ ⟨zero_le_one, le_rfl⟩, fun _ ↦ continuous_const, fun _ _ ↦ rfl,
    fun _ ↦ one_mem_rowStochastic_fin_two, continuous_const, fun _ ↦ rfl,
    maxDelay_const_one, ?_, ?_, ?_⟩
  · intro t i
    have hphi : outflowPhi 1 f τ ψ ![x₀, x₁] t = c := by
      simp only [outflowPhi_apply, Fin.sum_univ_succ, Fin.succ_zero_eq_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, f, τ, ψ, id_eq, x₁]
      ring
    have hx₀_deriv : HasDerivAt x₀
        (-c * x₀ t + (3 * Real.pi / 2) * Real.exp (-c * t) * Real.cos (3 * Real.pi / 2 * t)) t := by
      have h1 : HasDerivAt (fun s ↦ Real.exp (-c * s)) (Real.exp (-c * t) * (-c)) t := by
        simpa using ((hasDerivAt_id t).const_mul (-c)).exp
      have h2 : HasDerivAt (fun s ↦ Real.sin (3 * Real.pi / 2 * s))
          (Real.cos (3 * Real.pi / 2 * t) * (3 * Real.pi / 2)) t := by
        simpa using ((hasDerivAt_id t).const_mul (3 * Real.pi / 2)).sin
      refine (h1.mul h2).congr_deriv ?_
      dsimp only [x₀]
      ring
    have hdelay : c * x₀ (t - 1) =
        (3 * Real.pi / 2) * Real.exp (-c * t) * Real.cos (3 * Real.pi / 2 * t) := by
      have hexp : Real.exp (-c * (t - 1)) = Real.exp (-c * t) * Real.exp c := by
        rw [← Real.exp_add]
        congr 1
        ring
      have hsin : Real.sin (3 * Real.pi / 2 * (t - 1)) = Real.cos (3 * Real.pi / 2 * t) := by
        have harg : 3 * Real.pi / 2 * (t - 1) = 3 * Real.pi / 2 * t - 3 * Real.pi / 2 := by ring
        rw [harg, sin_sub_three_halves_pi]
      dsimp only [x₀]
      rw [hexp, hsin, ← hc_eq]
      ring
    fin_cases i
    · change HasDerivAt x₀ (quasispeciesRhs 1 f τ Q ψ ![x₀, x₁] t 0) t
      refine hx₀_deriv.congr_deriv ?_
      rw [quasispeciesRhs_apply, hphi]
      simp only [Fin.sum_univ_succ, Fin.succ_zero_eq_one, Matrix.one_apply,
        ↓reduceIte, Fin.isValue, one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one, f, τ, Q,
        ψ, id_eq]
      linarith
    · change HasDerivAt x₁ (quasispeciesRhs 1 f τ Q ψ ![x₀, x₁] t 1) t
      refine ((hasDerivAt_const t (1 : ℝ)).sub hx₀_deriv).congr_deriv ?_
      rw [quasispeciesRhs_apply, hphi]
      simp only [Fin.sum_univ_succ, Fin.succ_zero_eq_one, Matrix.one_apply, ↓reduceIte,
        Fin.isValue, zero_ne_one, Matrix.cons_val_zero, Matrix.cons_val_one, f, τ, Q, ψ, id_eq,
        x₁]
      linarith
  · refine Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp [x₀, x₁]
    · simp [Fin.sum_univ_two, x₀, x₁]
  · intro hmem
    have hnn := (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hmem).1 0
    have hsin3 : Real.sin (3 * Real.pi / 2) = -1 := by
      have h := sin_sub_three_halves_pi 0
      simp only [zero_sub, Real.sin_neg, Real.cos_zero] at h
      linarith
    simp only [Matrix.cons_val_zero, x₀, mul_one, hsin3] at hnn
    linarith [Real.exp_pos (-c)]

end Papers.arxiv_2508_12424
