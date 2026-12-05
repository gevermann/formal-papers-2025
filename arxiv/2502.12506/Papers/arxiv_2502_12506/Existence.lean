module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuang-liang Zhang, Yun-cheng Liu, Nan-jing
   Huang, "Approximate solutions in multiobjective interval-valued optimization problems:
   Existence theorems and optimality conditions", arXiv:2502.12506 (v1),
   https://arxiv.org/abs/2502.12506v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_12506.Defs

import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Existence Theorems and Multiobjective Interval Ekeland Variational Principles

This module formalizes Lemma 2.1 and all existence results of Section 3 of Zhang, Liu, and Huang
(`arXiv:2502.12506v1`):

1. **Dancs–Hegedűs–Medvegyev ordering fixed-point lemma**:
   `dancs_hegedus_medvegyev_fixedPoint`.
2. **Existence of weak `ε`-minimal solutions**: `weakEpsMinimalSet_nonempty`.
3. **Multiobjective interval-valued Ekeland variational principles**:
   `multiobjective_ivf_ekeland_sum_on`, `multiobjective_ivf_ekeland_sum`,
   `multiobjective_ivf_ekeland_componentwise_on`, `multiobjective_ivf_ekeland_componentwise`,
   and `single_ivf_ekeland`.
4. **Existence of weak `ε`-quasi-minimal and local weak `ε`-minimal solutions**:
   `weakEpsQuasiMinimalSet_nonempty_of_lsc`, `mem_weakEpsQuasiMinimalSet_of_sum_ineq`,
   `weakEpsQuasiMinimalSet_nonempty_of_sum_ineq`, and
   `exists_weakEpsMinimalSet_closedBall_nonempty`.

## Main declarations

* `dancs_hegedus_medvegyev_fixedPoint`.
* `weakEpsMinimalSet_nonempty`.
* `multiobjective_ivf_ekeland_sum_on`, `multiobjective_ivf_ekeland_sum`,
  `multiobjective_ivf_ekeland_componentwise_on`, `multiobjective_ivf_ekeland_componentwise`,
  `single_ivf_ekeland`.
* `weakEpsQuasiMinimalSet_nonempty_of_lsc`, `mem_weakEpsQuasiMinimalSet_of_sum_ineq`,
  `weakEpsQuasiMinimalSet_nonempty_of_sum_ineq`,
  `exists_weakEpsMinimalSet_closedBall_nonempty`.

## Source correspondence

Anchored to `main.tex`:

* `\label{le2.1}` (Lemma 2.1) -> `dancs_hegedus_medvegyev_fixedPoint`.
* `\label{th3.1}` (Theorem 3.1) -> `weakEpsMinimalSet_nonempty`.
* `\label{p3.1}`, `\label{re3.1}` (Proposition 3.1, Remark 3.1) ->
  `multiobjective_ivf_ekeland_sum_on`, `multiobjective_ivf_ekeland_sum`.
* `\label{p3.2}` (Proposition 3.2) -> `multiobjective_ivf_ekeland_componentwise_on`,
  `multiobjective_ivf_ekeland_componentwise`.
* `\label{co3.1}`, `\label{re3.2}` (Corollary 3.1, Remark 3.2) -> `single_ivf_ekeland`.
* `\label{th3.2}` (Theorem 3.2) -> `weakEpsQuasiMinimalSet_nonempty_of_lsc`.
* `\label{th3.3}` (Theorem 3.3) -> `mem_weakEpsQuasiMinimalSet_of_sum_ineq`,
  `weakEpsQuasiMinimalSet_nonempty_of_sum_ineq`.
* `\label{th3.4}` (Theorem 3.4) -> `exists_weakEpsMinimalSet_closedBall_nonempty`.

## Formalization Notes

None.

All results are proved unconditionally under standard Lean axioms.
-/

@[expose] public section

open Filter Set
open scoped Topology Pointwise IntervalCalculus

namespace Papers.arxiv_2502_12506

/-! ### Dancs–Hegedűs–Medvegyev Fixed-Point Lemma (Lemma 2.1) -/

section DHM

private lemma exists_lt_of_lt_sSup_real {s : Set ℝ} (hne : s.Nonempty) {a : ℝ} (ha : a < sSup s) :
    ∃ x ∈ s, a < x := by
  by_contra hall
  push Not at hall
  exact not_le_of_gt ha (csSup_le hne hall)

private lemma dhmWitness_spec {Z : Type*} [MetricSpace Z] {T : Z → Set Z} {z : Z}
    (hbig : ¬ ∃ y ∈ T z, (1 : ℝ) ≤ dist z y) (hne : ∃ y ∈ T z, y ≠ z) :
    ∃ y ∈ T z, sSup (dist z '' T z) / 2 < dist z y := by
  obtain ⟨y, hy, hyz⟩ := hne
  have hb : BddAbove (dist z '' T z) := ⟨1, by
    rintro _ ⟨w, hw, rfl⟩; exact le_of_not_ge fun hge ↦ hbig ⟨w, hw, hge⟩⟩
  have hne_img : (dist z '' T z).Nonempty := ⟨dist z y, y, hy, rfl⟩
  have hs_pos : 0 < sSup (dist z '' T z) :=
    lt_of_lt_of_le (dist_pos.2 hyz.symm) (le_csSup hb ⟨y, hy, rfl⟩)
  obtain ⟨r, ⟨w, hw, rfl⟩, hr⟩ := exists_lt_of_lt_sSup_real hne_img (half_lt_self hs_pos)
  exact ⟨w, hw, hr⟩

private noncomputable def dhmStep {Z : Type*} [MetricSpace Z] (T : Z → Set Z) (z : Z) : Z × ℝ :=
  by
    classical
    by_cases hbig : ∃ y ∈ T z, (1 : ℝ) ≤ dist z y
    · exact (Classical.choose hbig, 1)
    · by_cases hne : ∃ y ∈ T z, y ≠ z
      · exact (Classical.choose (dhmWitness_spec hbig hne), sSup (dist z '' T z))
      · exact (z, 0)

private lemma dhmStep_mem {Z : Type*} [MetricSpace Z] {T : Z → Set Z}
    (hself : ∀ z : Z, z ∈ T z) (z : Z) : (dhmStep T z).1 ∈ T z := by
  classical
  dsimp only [dhmStep]
  split_ifs with hbig hne
  · exact (Classical.choose_spec hbig).1
  · exact (Classical.choose_spec (dhmWitness_spec hbig hne)).1
  · exact hself z

private lemma dhmStep_rad_nonneg {Z : Type*} [MetricSpace Z] (T : Z → Set Z) (z : Z) :
    0 ≤ (dhmStep T z).2 := by
  classical
  dsimp only [dhmStep]
  split_ifs with hbig hne
  · exact zero_le_one
  · obtain ⟨y, hy, hyz⟩ := hne
    have hb : BddAbove (dist z '' T z) := ⟨1, by
      rintro _ ⟨w, hw, rfl⟩; exact le_of_not_ge fun hge ↦ hbig ⟨w, hw, hge⟩⟩
    exact le_trans dist_nonneg (le_csSup hb ⟨y, hy, rfl⟩)
  · exact le_rfl

private lemma dhmStep_rad_le_two_mul_dist {Z : Type*} [MetricSpace Z] (T : Z → Set Z) (z : Z) :
    (dhmStep T z).2 ≤ 2 * dist z (dhmStep T z).1 := by
  classical
  dsimp only [dhmStep]
  split_ifs with hbig hne
  · have h1 : (1 : ℝ) ≤ dist z (Classical.choose hbig) := (Classical.choose_spec hbig).2
    linarith
  · have hspec := (Classical.choose_spec (dhmWitness_spec hbig hne)).2
    linarith
  · simp

private lemma dhmStep_dist_le_rad {Z : Type*} [MetricSpace Z] (T : Z → Set Z) (z : Z)
    (hrad : (dhmStep T z).2 < 1) :
    ∀ y ∈ T z, dist z y ≤ (dhmStep T z).2 := by
  classical
  intro y hy
  dsimp only [dhmStep] at hrad ⊢
  split_ifs at hrad ⊢ with hbig hne
  · simp at hrad
  · have hb : BddAbove (dist z '' T z) := ⟨1, by
      rintro _ ⟨w, hw, rfl⟩; exact le_of_not_ge fun hge ↦ hbig ⟨w, hw, hge⟩⟩
    exact le_csSup hb ⟨y, hy, rfl⟩
  · have hyz : y = z := by by_contra hne'; exact hne ⟨y, hy, hne'⟩
    subst hyz; simp

/-- Dancs–Hegedűs–Medvegyev fixed-point lemma (Lemma 2.1): on a nonempty complete metric space
`(Z, d)`, any set-valued map `T : Z → Set Z` with `z ∈ T z`, `T z` closed, `y ∈ T z → T y ⊆ T z`,
and `dist (u n) (u (n + 1)) → 0` for every sequence with `u (n + 1) ∈ T (u n)` admits a point
`u_hat ∈ Z` with `T u_hat = {u_hat}`. -/
theorem dancs_hegedus_medvegyev_fixedPoint {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    [Nonempty Z] (T : Z → Set Z)
    (h1 : ∀ z : Z, z ∈ T z ∧ IsClosed (T z))
    (h2 : ∀ z : Z, ∀ y ∈ T z, T y ⊆ T z)
    (h3 : ∀ u : ℕ → Z, (∀ n, u (n + 1) ∈ T (u n)) →
      Tendsto (fun n ↦ dist (u n) (u (n + 1))) atTop (𝓝 0)) :
    ∃ u_hat : Z, T u_hat = {u_hat} := by
  let u : ℕ → Z := Nat.rec (Classical.arbitrary Z) (fun _ prev ↦ (dhmStep T prev).1)
  have hu_step : ∀ n, u (n + 1) ∈ T (u n) := fun n ↦ dhmStep_mem (fun z ↦ (h1 z).1) (u n)
  have hsub : ∀ n k, T (u (n + k)) ⊆ T (u n) := by
    intro n k
    induction k with
    | zero => exact Subset.rfl
    | succ k ih =>
      exact (h2 (u (n + k)) (u (n + k + 1)) (hu_step (n + k))).trans ih
  have hmem_ge : ∀ n m, n ≤ m → u m ∈ T (u n) := by
    intro n m hnm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    exact hsub n k (h1 (u (n + k))).1
  have hrad_tendsto : Tendsto (fun n ↦ (dhmStep T (u n)).2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (h3 u hu_step).const_mul 2)
      (fun n ↦ dhmStep_rad_nonneg T (u n))
      (fun n ↦ dhmStep_rad_le_two_mul_dist T (u n))
  have hrad_lt_one : ∃ N₀, ∀ n ≥ N₀, (dhmStep T (u n)).2 < 1 := by
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.1 hrad_tendsto) 1 zero_lt_one
    refine ⟨N₀, fun n hn ↦ ?_⟩
    have habs : |(dhmStep T (u n)).2 - 0| < 1 := by simpa [Real.dist_eq] using hN₀ n hn
    rwa [sub_zero, abs_of_nonneg (dhmStep_rad_nonneg T (u n))] at habs
  obtain ⟨N₀, hN₀_lt⟩ := hrad_lt_one
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.1 hrad_tendsto) (ε / 2) (half_pos hε)
    let N := max N₀ N₁
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hradN_one : (dhmStep T (u N)).2 < 1 := hN₀_lt N (le_max_left _ _)
    have hradN : (dhmStep T (u N)).2 < ε / 2 := by
      have habs : |(dhmStep T (u N)).2 - 0| < ε / 2 := by
        simpa [Real.dist_eq] using hN₁ N (le_max_right _ _)
      rw [sub_zero, abs_of_nonneg (dhmStep_rad_nonneg T (u N))] at habs
      exact habs
    have hmN : dist (u m) (u N) < ε / 2 := by
      rw [dist_comm]
      exact (dhmStep_dist_le_rad T (u N) hradN_one (u m) (hmem_ge N m hm)).trans_lt hradN
    have hnN : dist (u N) (u n) < ε / 2 :=
      (dhmStep_dist_le_rad T (u N) hradN_one (u n) (hmem_ge N n hn)).trans_lt hradN
    calc dist (u m) (u n) ≤ dist (u m) (u N) + dist (u N) (u n) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hmN hnN
      _ = ε := add_halves ε
  obtain ⟨u_hat, hu_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hu_hat_mem : ∀ n, u_hat ∈ T (u n) := fun n ↦
    (h1 (u n)).2.mem_of_tendsto hu_lim
      (eventually_atTop.2 ⟨n, fun m hm ↦ hmem_ge n m hm⟩)
  refine ⟨u_hat, Set.Subset.antisymm (fun y hy ↦ ?_) (Set.singleton_subset_iff.2 (h1 u_hat).1)⟩
  rw [Set.mem_singleton_iff]
  have hy_lim : Tendsto u atTop (𝓝 y) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.1 hrad_tendsto) ε hε
    refine ⟨max N₀ N₁, fun n hn ↦ ?_⟩
    have hy_in : y ∈ T (u n) := h2 (u n) u_hat (hu_hat_mem n) hy
    have hradn_one : (dhmStep T (u n)).2 < 1 := hN₀_lt n (le_of_max_le_left hn)
    have hradn : (dhmStep T (u n)).2 < ε := by
      have habs : |(dhmStep T (u n)).2 - 0| < ε := by
        simpa [Real.dist_eq] using hN₁ n (le_of_max_le_right hn)
      rw [sub_zero, abs_of_nonneg (dhmStep_rad_nonneg T (u n))] at habs
      exact habs
    exact (dhmStep_dist_le_rad T (u n) hradn_one y hy_in).trans_lt hradn
  exact tendsto_nhds_unique hy_lim hu_lim

end DHM

/-! ### Existence of Weak `ε`-Minimal Solutions (Theorem 3.1) -/

section Theorem3_1

/-- Theorem 3.1: For any nonempty feasible set `S` and any `ε ∈ ℝ^K_+ \ {0}`, the set
`M(F, S, ε)` of weak `ε`-minimal solutions is nonempty. -/
theorem weakEpsMinimalSet_nonempty {E K : Type*} [Finite K] [Nonempty K]
    (F : K → E → NonemptyInterval ℝ) {S : Set E} (hS : S.Nonempty)
    {ε : K → ℝ} (hε_nonneg : ∀ k, 0 ≤ ε k) (hε_pos : ∃ k, 0 < ε k) :
    (weakEpsMinimalSet F S ε hε_nonneg).Nonempty := by
  let := Fintype.ofFinite K
  classical
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hstep : ∀ u ∈ S, ∃ z ∈ S,
      NonemptyInterval.ltCW
        ((∑ k : K, F k z) +
          NonemptyInterval.ofZeroRight (∑ k : K, ε k)
            (Finset.sum_nonneg fun k _ ↦ hε_nonneg k))
        (∑ k : K, F k u) := by
    intro u hu
    have hu_not : u ∉ weakEpsMinimalSet F S ε hε_nonneg := by simp [hemp]
    rw [mem_weakEpsMinimalSet_iff, not_and, Classical.not_not] at hu_not
    obtain ⟨z, hzS, hlt⟩ := hu_not hu
    refine ⟨z, hzS, ?_⟩
    have hsum := NonemptyInterval.ltCW_sum (Finset.univ_nonempty (α := K)) fun k _ ↦ hlt k
    have heq : (∑ k : K, (F k z + NonemptyInterval.ofZeroRight (ε k) (hε_nonneg k))) =
        (∑ k : K, F k z) +
          NonemptyInterval.ofZeroRight (∑ k : K, ε k)
            (Finset.sum_nonneg fun k _ ↦ hε_nonneg k) := by
      rw [Finset.sum_add_distrib]
      congr 1
      apply NonemptyInterval.ext_center_width <;>
        simp [NonemptyInterval.center_sum, NonemptyInterval.width_sum, Finset.sum_div]
    rwa [heq] at hsum
  choose next hnextS hnextLt using fun p : {u : E // u ∈ S} ↦ hstep p.1 p.2
  let seq : ℕ → {u : E // u ∈ S} :=
    Nat.rec ⟨hS.some, hS.some_mem⟩ (fun _ prev ↦ ⟨next prev, hnextS prev⟩)
  have hwidth_dec : ∀ n : ℕ,
      (∑ k : K, (F k (seq (n + 1)).1).width) + (∑ k : K, ε k) / 2 <
        ∑ k : K, (F k (seq n).1).width := by
    intro n
    have hlt := (hnextLt (seq n)).2
    simp only [NonemptyInterval.width_add, NonemptyInterval.width_sum,
      NonemptyInterval.width_ofZeroRight] at hlt
    exact hlt
  have hwidth_iter : ∀ n : ℕ,
      (∑ k : K, (F k (seq n).1).width) + (n : ℝ) * ((∑ k : K, ε k) / 2) ≤
        ∑ k : K, (F k (seq 0).1).width := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := (hwidth_dec n).le
      push_cast
      linarith
  have hsum_pos : 0 < (∑ k : K, ε k) / 2 := by
    obtain ⟨k₀, hk₀⟩ := hε_pos
    have hpos : 0 < ∑ k : K, ε k :=
      Finset.sum_pos' (fun k _ ↦ hε_nonneg k) ⟨k₀, Finset.mem_univ k₀, hk₀⟩
    linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((∑ k : K, (F k (seq 0).1).width) / ((∑ k : K, ε k) / 2))
  have hmul : ∑ k : K, (F k (seq 0).1).width < (n : ℝ) * ((∑ k : K, ε k) / 2) :=
    (div_lt_iff₀ hsum_pos).1 hn
  have hwn_nonneg : 0 ≤ ∑ k : K, (F k (seq n).1).width :=
    Finset.sum_nonneg fun k _ ↦ (F k (seq n).1).width_nonneg
  linarith [hwidth_iter n]

end Theorem3_1

/-! ### Multiobjective Interval-Valued Ekeland Variational Principles (Propositions 3.1–3.2) -/

section IntervalEkeland

private lemma isClosed_leCW_add_norm {X : Type*} [NormedAddCommGroup X]
    {f : X → NonemptyInterval ℝ} (hf : NonemptyInterval.IsCWLowerSemicontinuous f)
    {c : ℝ} (hc : 0 ≤ c) (x₀ : X) (Q : NonemptyInterval ℝ) :
    IsClosed
      {u : X | NonemptyInterval.leCW
        (f u + NonemptyInterval.ofZeroRight (c * ‖u - x₀‖) (mul_nonneg hc (norm_nonneg _))) Q} := by
  have hcont : Continuous (fun u : X ↦ (c * ‖u - x₀‖) / 2) :=
    (continuous_const.mul (continuous_norm.comp (continuous_id.sub continuous_const))).div_const 2
  have hlsc_c : LowerSemicontinuous (fun u : X ↦ (f u).center + (c * ‖u - x₀‖) / 2) :=
    hf.1.add hcont.lowerSemicontinuous
  have hlsc_w : LowerSemicontinuous (fun u : X ↦ (f u).width + (c * ‖u - x₀‖) / 2) :=
    hf.2.add hcont.lowerSemicontinuous
  have heq :
      {u : X | NonemptyInterval.leCW
        (f u + NonemptyInterval.ofZeroRight (c * ‖u - x₀‖) (mul_nonneg hc (norm_nonneg _))) Q} =
        {u : X | (f u).center + (c * ‖u - x₀‖) / 2 ≤ Q.center} ∩
          {u : X | (f u).width + (c * ‖u - x₀‖) / 2 ≤ Q.width} := by
    ext u
    simp [NonemptyInterval.leCW_def, NonemptyInterval.center_add, NonemptyInterval.width_add,
      NonemptyInterval.center_ofZeroRight, NonemptyInterval.width_ofZeroRight]
  rw [heq]
  exact (hlsc_c.isClosed_preimage Q.center).inter (hlsc_w.isClosed_preimage Q.width)

private lemma tendsto_dist_succ_of_antitone_nonneg {Z : Type*} [MetricSpace Z]
    {u : ℕ → Z} {w : Z → ℝ} (hw_nonneg : ∀ z, 0 ≤ w z) {γ : ℝ} (hγ : 0 < γ)
    (hstep : ∀ n : ℕ, w (u (n + 1)) + γ * dist (u n) (u (n + 1)) ≤ w (u n)) :
    Tendsto (fun n ↦ dist (u n) (u (n + 1))) atTop (𝓝 0) := by
  have hanti : Antitone (fun n ↦ w (u n)) :=
    antitone_nat_of_succ_le fun n ↦ by
      have h1 := hstep n
      have h2 : 0 ≤ γ * dist (u n) (u (n + 1)) := mul_nonneg hγ.le dist_nonneg
      linarith
  have hbdd : BddBelow (range fun n ↦ w (u n)) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hw_nonneg (u n)⟩
  have hconv : Tendsto (fun n ↦ w (u n)) atTop (𝓝 (⨅ n, w (u n))) :=
    tendsto_atTop_ciInf hanti hbdd
  have hdiff : Tendsto (fun n ↦ w (u n) - w (u (n + 1))) atTop (𝓝 0) := by
    simpa using hconv.sub (hconv.comp (tendsto_add_atTop_nat 1))
  have hprod : Tendsto (fun n ↦ γ * dist (u n) (u (n + 1))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff
      (fun n ↦ mul_nonneg hγ.le dist_nonneg)
      (fun n ↦ by linarith [hstep n])
  simpa [inv_mul_cancel_left₀ hγ.ne'] using hprod.const_mul γ⁻¹

/-- Proposition 3.1 (restricted to a closed subset `C` of a complete normed additive group `X`,
e.g. a real Banach space): multiobjective interval-valued Ekeland variational principle for the
scalarized sum `∑ k, F k u`. -/
theorem multiobjective_ivf_ekeland_sum_on {X K : Type*} [NormedAddCommGroup X]
    [CompleteSpace X] [Fintype K] {C : Set X} (hC : IsClosed C)
    {F : K → X → NonemptyInterval ℝ} (hF : ∀ k, NonemptyInterval.IsCWLowerSemicontinuous (F k))
    {ε : K → ℝ} (hε_nonneg : ∀ k, 0 ≤ ε k) (hε_pos : ∃ k, 0 < ε k)
    {x₀ : X} (hx₀C : x₀ ∈ C)
    (happrox : ∀ u ∈ C, ¬ NonemptyInterval.ltCW
      ((∑ k : K, F k u) +
        NonemptyInterval.ofZeroRight (∑ k : K, ε k) (Finset.sum_nonneg fun k _ ↦ hε_nonneg k))
      (∑ k : K, F k x₀)) :
    ∃ u_bar ∈ C,
      (∀ u ∈ C, ¬ NonemptyInterval.ltCW
        ((∑ k : K, F k u) +
          NonemptyInterval.ofZeroRight (∑ k : K, ε k) (Finset.sum_nonneg fun k _ ↦ hε_nonneg k))
        (∑ k : K, F k u_bar)) ∧
      ‖x₀ - u_bar‖ ≤ (∑ k : K, ε k) / (∑ k : K, Real.sqrt (ε k)) ∧
      (∀ u ∈ C, ¬ NonemptyInterval.ltCW
        ((∑ k : K, F k u) +
          NonemptyInterval.ofZeroRight
            ((∑ k : K, Real.sqrt (ε k)) * ‖u - u_bar‖)
            (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _) (norm_nonneg _)))
        (∑ k : K, F k u_bar)) := by
  let c : ℝ := ∑ k : K, Real.sqrt (ε k)
  have hc_nonneg : 0 ≤ c := Finset.sum_nonneg fun k _ ↦ Real.sqrt_nonneg _
  have hc_pos : 0 < c := by
    obtain ⟨k₀, hk₀⟩ := hε_pos
    exact Finset.sum_pos' (fun k _ ↦ Real.sqrt_nonneg _)
      ⟨k₀, Finset.mem_univ k₀, Real.sqrt_pos.2 hk₀⟩
  let G : X → NonemptyInterval ℝ := fun u ↦ ∑ k : K, F k u
  have hG_lsc : NonemptyInterval.IsCWLowerSemicontinuous G :=
    NonemptyInterval.IsCWLowerSemicontinuous.sum fun k _ ↦ hF k
  let T₀ : Set X :=
    {u ∈ C | NonemptyInterval.leCW
      (G u + NonemptyInterval.ofZeroRight (c * ‖u - x₀‖) (mul_nonneg hc_nonneg (norm_nonneg _)))
      (G x₀)}
  have hx₀_T₀ : x₀ ∈ T₀ := ⟨hx₀C, by simp [NonemptyInterval.ofZeroRight_zero]⟩
  have hT₀_closed : IsClosed T₀ :=
    hC.inter (isClosed_leCW_add_norm hG_lsc hc_nonneg x₀ (G x₀))
  let Z := {u : X // u ∈ T₀}
  have : CompleteSpace Z := hT₀_closed.completeSpace_coe
  have : Nonempty Z := ⟨⟨x₀, hx₀_T₀⟩⟩
  let T : Z → Set Z := fun z ↦
    {v : Z | NonemptyInterval.leCW
      (G v.1 + NonemptyInterval.ofZeroRight (c * ‖v.1 - z.1‖)
        (mul_nonneg hc_nonneg (norm_nonneg _)))
      (G z.1)}
  have hT_self_closed : ∀ z : Z, z ∈ T z ∧ IsClosed (T z) := by
    intro z
    refine ⟨by simp [T, NonemptyInterval.ofZeroRight_zero], ?_⟩
    exact (isClosed_leCW_add_norm hG_lsc hc_nonneg z.1 (G z.1)).preimage continuous_subtype_val
  have hT_trans : ∀ z : Z, ∀ y ∈ T z, T y ⊆ T z := by
    intro z y hy w hw
    change NonemptyInterval.leCW
      (G w.1 + NonemptyInterval.ofZeroRight (c * ‖w.1 - z.1‖) _) (G z.1)
    have h1 : NonemptyInterval.leCW
        (G w.1 + NonemptyInterval.ofZeroRight (c * (‖w.1 - y.1‖ + ‖y.1 - z.1‖))
          (mul_nonneg hc_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))))
        (G z.1) := by
      have htri_int :
          (G w.1 + NonemptyInterval.ofZeroRight (c * (‖w.1 - y.1‖ + ‖y.1 - z.1‖))
            (mul_nonneg hc_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)))) =
          (G w.1 + NonemptyInterval.ofZeroRight (c * ‖w.1 - y.1‖)
            (mul_nonneg hc_nonneg (norm_nonneg _))) +
          NonemptyInterval.ofZeroRight (c * ‖y.1 - z.1‖)
            (mul_nonneg hc_nonneg (norm_nonneg _)) := by
        ext <;> simp [mul_add, add_assoc]
      rw [htri_int]
      have hstep1 := NonemptyInterval.leCW_add_iff_right
        (p := NonemptyInterval.ofZeroRight (c * ‖y.1 - z.1‖)
          (mul_nonneg hc_nonneg (norm_nonneg _))).2 hw
      have hstep2 : NonemptyInterval.leCW
          (G y.1 + NonemptyInterval.ofZeroRight (c * ‖y.1 - z.1‖)
            (mul_nonneg hc_nonneg (norm_nonneg _))) (G z.1) := hy
      exact NonemptyInterval.leCW_trans hstep1 hstep2
    have h2 : NonemptyInterval.leCW
        (G w.1 + NonemptyInterval.ofZeroRight (c * ‖w.1 - z.1‖)
          (mul_nonneg hc_nonneg (norm_nonneg _)))
        (G w.1 + NonemptyInterval.ofZeroRight (c * (‖w.1 - y.1‖ + ‖y.1 - z.1‖))
          (mul_nonneg hc_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)))) := by
      rw [NonemptyInterval.leCW_add_iff_left, NonemptyInterval.leCW_ofZeroRight_iff]
      exact mul_le_mul_of_nonneg_left
        (by simpa [sub_add_sub_cancel] using norm_add_le (w.1 - y.1) (y.1 - z.1)) hc_nonneg
    exact NonemptyInterval.leCW_trans h2 h1
  have hT_seq : ∀ u : ℕ → Z, (∀ n, u (n + 1) ∈ T (u n)) →
      Tendsto (fun n ↦ dist (u n) (u (n + 1))) atTop (𝓝 0) := by
    intro u hu
    refine tendsto_dist_succ_of_antitone_nonneg (w := fun z : Z ↦ (G z.1).width)
      (fun z ↦ (G z.1).width_nonneg) (half_pos hc_pos) fun n ↦ ?_
    have hwn := (hu n).2
    simp only [NonemptyInterval.width_add, NonemptyInterval.width_ofZeroRight] at hwn
    rw [Subtype.dist_eq, dist_eq_norm, norm_sub_rev]
    linarith
  obtain ⟨u_hat, hu_hat_eq⟩ := dancs_hegedus_medvegyev_fixedPoint T hT_self_closed hT_trans hT_seq
  refine ⟨u_hat.1, u_hat.2.1, ?_, ?_, ?_⟩
  · -- Part (a)
    intro u huC hlt
    apply happrox u huC
    have h1 := u_hat.2.2
    rw [NonemptyInterval.ltCW_def, NonemptyInterval.center_add, NonemptyInterval.width_add,
      NonemptyInterval.center_ofZeroRight, NonemptyInterval.width_ofZeroRight] at hlt ⊢
    rw [NonemptyInterval.leCW_def, NonemptyInterval.center_add, NonemptyInterval.width_add,
      NonemptyInterval.center_ofZeroRight, NonemptyInterval.width_ofZeroRight] at h1
    have hnonneg : 0 ≤ (c * ‖u_hat.1 - x₀‖) / 2 := by positivity
    exact ⟨by linarith [hlt.1, h1.1], by linarith [hlt.2, h1.2]⟩
  · -- Part (b)
    by_contra hgt
    push Not at hgt
    have hmul : ∑ k : K, ε k < c * ‖u_hat.1 - x₀‖ := by
      have hmul' := (div_lt_iff₀ hc_pos).1 hgt
      rw [mul_comm, norm_sub_rev] at hmul'
      exact hmul'
    apply happrox u_hat.1 u_hat.2.1
    have h1 := u_hat.2.2
    rw [NonemptyInterval.ltCW_def, NonemptyInterval.center_add, NonemptyInterval.width_add,
      NonemptyInterval.center_ofZeroRight, NonemptyInterval.width_ofZeroRight]
    rw [NonemptyInterval.leCW_def, NonemptyInterval.center_add, NonemptyInterval.width_add,
      NonemptyInterval.center_ofZeroRight, NonemptyInterval.width_ofZeroRight] at h1
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  · -- Part (c)
    intro u huC hlt
    by_cases heq_u : u = u_hat.1
    · subst heq_u
      simp [NonemptyInterval.ofZeroRight_zero, NonemptyInterval.ltCW_irrefl] at hlt
    · have hu_not_T₀ : u ∉ T₀ := by
        intro huT₀
        have hmem_T : (⟨u, huT₀⟩ : Z) ∈ T u_hat := by
          change NonemptyInterval.leCW
            (G u + NonemptyInterval.ofZeroRight (c * ‖u - u_hat.1‖) _) (G u_hat.1)
          exact hlt.leCW
        rw [hu_hat_eq, Set.mem_singleton_iff] at hmem_T
        exact heq_u (congrArg Subtype.val hmem_T)
      apply hu_not_T₀
      refine ⟨huC, ?_⟩
      have h1 := u_hat.2.2
      rw [NonemptyInterval.ltCW_def, NonemptyInterval.center_add, NonemptyInterval.width_add,
        NonemptyInterval.center_ofZeroRight, NonemptyInterval.width_ofZeroRight] at hlt
      rw [NonemptyInterval.leCW_def, NonemptyInterval.center_add, NonemptyInterval.width_add,
        NonemptyInterval.center_ofZeroRight, NonemptyInterval.width_ofZeroRight] at h1 ⊢
      have htri : ‖u - x₀‖ ≤ ‖u - u_hat.1‖ + ‖u_hat.1 - x₀‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (u - u_hat.1) (u_hat.1 - x₀)
      have hcmul : c * ‖u - x₀‖ ≤ c * ‖u - u_hat.1‖ + c * ‖u_hat.1 - x₀‖ := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left htri hc_nonneg
      exact ⟨by linarith [hlt.1, h1.1], by linarith [hlt.2, h1.2]⟩

/-- Proposition 3.1 (global form on a complete normed additive group `X`, e.g. a real Banach
space). -/
theorem multiobjective_ivf_ekeland_sum {X K : Type*} [NormedAddCommGroup X]
    [CompleteSpace X] [Fintype K]
    {F : K → X → NonemptyInterval ℝ} (hF : ∀ k, NonemptyInterval.IsCWLowerSemicontinuous (F k))
    {ε : K → ℝ} (hε_nonneg : ∀ k, 0 ≤ ε k) (hε_pos : ∃ k, 0 < ε k) (x₀ : X)
    (happrox : ∀ u : X, ¬ NonemptyInterval.ltCW
      ((∑ k : K, F k u) +
        NonemptyInterval.ofZeroRight (∑ k : K, ε k) (Finset.sum_nonneg fun k _ ↦ hε_nonneg k))
      (∑ k : K, F k x₀)) :
    ∃ u_bar : X,
      (∀ u : X, ¬ NonemptyInterval.ltCW
        ((∑ k : K, F k u) +
          NonemptyInterval.ofZeroRight (∑ k : K, ε k) (Finset.sum_nonneg fun k _ ↦ hε_nonneg k))
        (∑ k : K, F k u_bar)) ∧
      ‖x₀ - u_bar‖ ≤ (∑ k : K, ε k) / (∑ k : K, Real.sqrt (ε k)) ∧
      (∀ u : X, ¬ NonemptyInterval.ltCW
        ((∑ k : K, F k u) +
          NonemptyInterval.ofZeroRight
            ((∑ k : K, Real.sqrt (ε k)) * ‖u - u_bar‖)
            (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _) (norm_nonneg _)))
        (∑ k : K, F k u_bar)) := by
  obtain ⟨u_bar, _, ha, hb, hc⟩ :=
    multiobjective_ivf_ekeland_sum_on isClosed_univ hF hε_nonneg hε_pos (mem_univ x₀)
      (fun u _ ↦ happrox u)
  exact ⟨u_bar, fun u ↦ ha u (mem_univ u), hb, fun u ↦ hc u (mem_univ u)⟩

/-- Proposition 3.2 (restricted to a closed subset `C` of a complete normed additive group `X`,
e.g. a real Banach space): componentwise multiobjective interval-valued Ekeland variational
principle. -/
theorem multiobjective_ivf_ekeland_componentwise_on {X K : Type*} [NormedAddCommGroup X]
    [CompleteSpace X] {C : Set X} (hC : IsClosed C)
    {F : K → X → NonemptyInterval ℝ} (hF : ∀ k, NonemptyInterval.IsCWLowerSemicontinuous (F k))
    {eps : ℝ} (heps : 0 < eps) {x₀ : X}
    (hx₀ : x₀ ∈ weakEpsMinimalSet F C (fun _ ↦ eps) (fun _ ↦ heps.le)) :
    ∃ u_bar : X,
      u_bar ∈ weakEpsMinimalSet F C (fun _ ↦ eps) (fun _ ↦ heps.le) ∧
      ‖x₀ - u_bar‖ ≤ Real.sqrt eps ∧
      u_bar ∈ weakEpsQuasiMinimalSet F C (fun _ ↦ Real.sqrt eps) (fun _ ↦ Real.sqrt_nonneg _) := by
  have hK_ne : Nonempty K := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    exact hx₀.2 ⟨x₀, hx₀.1, fun k ↦ False.elim (hemp.false k)⟩
  let r : ℝ := Real.sqrt eps
  have hr_pos : 0 < r := Real.sqrt_pos.2 heps
  let Γ₀ : Set X :=
    {v ∈ C | ∀ k : K, NonemptyInterval.leCW
      (F k v + NonemptyInterval.ofZeroRight (r * ‖v - x₀‖) (mul_nonneg hr_pos.le (norm_nonneg _)))
      (F k x₀)}
  have hx₀_Γ₀ : x₀ ∈ Γ₀ := ⟨hx₀.1, fun k ↦ by simp [NonemptyInterval.ofZeroRight_zero]⟩
  have hΓ₀_closed : IsClosed Γ₀ := by
    have heq : Γ₀ = C ∩ ⋂ k : K,
        {v : X | NonemptyInterval.leCW
          (F k v + NonemptyInterval.ofZeroRight (r * ‖v - x₀‖)
            (mul_nonneg hr_pos.le (norm_nonneg _)))
          (F k x₀)} := by
      ext v; simp [Γ₀]
    rw [heq]
    exact hC.inter (isClosed_iInter fun k ↦
      isClosed_leCW_add_norm (hF k) hr_pos.le x₀ (F k x₀))
  let Z := {v : X // v ∈ Γ₀}
  have : CompleteSpace Z := hΓ₀_closed.completeSpace_coe
  have : Nonempty Z := ⟨⟨x₀, hx₀_Γ₀⟩⟩
  let T : Z → Set Z := fun z ↦
    {v : Z | ∀ k : K, NonemptyInterval.leCW
      (F k v.1 + NonemptyInterval.ofZeroRight (r * ‖v.1 - z.1‖)
        (mul_nonneg hr_pos.le (norm_nonneg _)))
      (F k z.1)}
  have hT_self_closed : ∀ z : Z, z ∈ T z ∧ IsClosed (T z) := by
    intro z
    refine ⟨fun k ↦ by simp [NonemptyInterval.ofZeroRight_zero], ?_⟩
    have heq : T z = ⋂ k : K,
        {v : Z | NonemptyInterval.leCW
          (F k v.1 + NonemptyInterval.ofZeroRight (r * ‖v.1 - z.1‖)
            (mul_nonneg hr_pos.le (norm_nonneg _)))
          (F k z.1)} := by
      ext v; simp [T]
    rw [heq]
    exact isClosed_iInter fun k ↦
      (isClosed_leCW_add_norm (hF k) hr_pos.le z.1 (F k z.1)).preimage continuous_subtype_val
  have hT_trans : ∀ z : Z, ∀ y ∈ T z, T y ⊆ T z := by
    intro z y hy w hw k
    have h1 : NonemptyInterval.leCW
        (F k w.1 + NonemptyInterval.ofZeroRight (r * (‖w.1 - y.1‖ + ‖y.1 - z.1‖))
          (mul_nonneg hr_pos.le (add_nonneg (norm_nonneg _) (norm_nonneg _))))
        (F k z.1) := by
      have htri_int :
          (F k w.1 + NonemptyInterval.ofZeroRight (r * (‖w.1 - y.1‖ + ‖y.1 - z.1‖))
            (mul_nonneg hr_pos.le (add_nonneg (norm_nonneg _) (norm_nonneg _)))) =
          (F k w.1 + NonemptyInterval.ofZeroRight (r * ‖w.1 - y.1‖)
            (mul_nonneg hr_pos.le (norm_nonneg _))) +
          NonemptyInterval.ofZeroRight (r * ‖y.1 - z.1‖)
            (mul_nonneg hr_pos.le (norm_nonneg _)) := by
        ext <;> simp [mul_add, add_assoc]
      rw [htri_int]
      have hstep1 := NonemptyInterval.leCW_add_iff_right
        (p := NonemptyInterval.ofZeroRight (r * ‖y.1 - z.1‖)
          (mul_nonneg hr_pos.le (norm_nonneg _))).2 (hw k)
      exact NonemptyInterval.leCW_trans hstep1 (hy k)
    have h2 : NonemptyInterval.leCW
        (F k w.1 + NonemptyInterval.ofZeroRight (r * ‖w.1 - z.1‖)
          (mul_nonneg hr_pos.le (norm_nonneg _)))
        (F k w.1 + NonemptyInterval.ofZeroRight (r * (‖w.1 - y.1‖ + ‖y.1 - z.1‖))
          (mul_nonneg hr_pos.le (add_nonneg (norm_nonneg _) (norm_nonneg _)))) := by
      rw [NonemptyInterval.leCW_add_iff_left, NonemptyInterval.leCW_ofZeroRight_iff]
      exact mul_le_mul_of_nonneg_left (by
        simpa [sub_add_sub_cancel] using norm_add_le (w.1 - y.1) (y.1 - z.1)) hr_pos.le
    exact NonemptyInterval.leCW_trans h2 h1
  have hT_seq : ∀ u : ℕ → Z, (∀ n, u (n + 1) ∈ T (u n)) →
      Tendsto (fun n ↦ dist (u n) (u (n + 1))) atTop (𝓝 0) := by
    intro u hu
    let k₀ : K := hK_ne.some
    refine tendsto_dist_succ_of_antitone_nonneg (w := fun z : Z ↦ (F k₀ z.1).width)
      (fun z ↦ (F k₀ z.1).width_nonneg) (half_pos hr_pos) fun n ↦ ?_
    have hwn := (hu n k₀).2
    simp only [NonemptyInterval.width_add, NonemptyInterval.width_ofZeroRight] at hwn
    rw [Subtype.dist_eq, dist_eq_norm, norm_sub_rev]
    linarith
  obtain ⟨u_hat, hu_hat_eq⟩ := dancs_hegedus_medvegyev_fixedPoint T hT_self_closed hT_trans hT_seq
  refine ⟨u_hat.1, ⟨u_hat.2.1, ?_⟩, ?_, ⟨u_hat.2.1, ?_⟩⟩
  · -- Part (a)
    rintro ⟨u, huC, hlt⟩
    apply hx₀.2 ⟨u, huC, fun k ↦ ?_⟩
    have hk := hlt k
    have h1 := u_hat.2.2 k
    rw [NonemptyInterval.ltCW_def, NonemptyInterval.center_add, NonemptyInterval.width_add,
      NonemptyInterval.center_ofZeroRight, NonemptyInterval.width_ofZeroRight] at hk ⊢
    rw [NonemptyInterval.leCW_def, NonemptyInterval.center_add, NonemptyInterval.width_add,
      NonemptyInterval.center_ofZeroRight, NonemptyInterval.width_ofZeroRight] at h1
    have hnonneg : 0 ≤ (r * ‖u_hat.1 - x₀‖) / 2 := by positivity
    exact ⟨by linarith [hk.1, h1.1], by linarith [hk.2, h1.2]⟩
  · -- Part (b)
    by_contra hgt
    push Not at hgt
    have hmul : eps < r * ‖u_hat.1 - x₀‖ := by
      calc eps = r * r := (Real.mul_self_sqrt heps.le).symm
        _ < r * ‖x₀ - u_hat.1‖ := mul_lt_mul_of_pos_left hgt hr_pos
        _ = r * ‖u_hat.1 - x₀‖ := by rw [norm_sub_rev]
    apply hx₀.2 ⟨u_hat.1, u_hat.2.1, fun k ↦ ?_⟩
    have h1 := u_hat.2.2 k
    rw [NonemptyInterval.ltCW_def, NonemptyInterval.center_add, NonemptyInterval.width_add,
      NonemptyInterval.center_ofZeroRight, NonemptyInterval.width_ofZeroRight]
    rw [NonemptyInterval.leCW_def, NonemptyInterval.center_add, NonemptyInterval.width_add,
      NonemptyInterval.center_ofZeroRight, NonemptyInterval.width_ofZeroRight] at h1
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  · -- Part (c)
    rintro ⟨u, huC, hlt⟩
    by_cases heq_u : u = u_hat.1
    · subst heq_u
      obtain ⟨k₀⟩ := hK_ne
      have hk := hlt k₀
      simp [NonemptyInterval.ofZeroRight_zero, NonemptyInterval.ltCW_irrefl] at hk
    · have hu_not_Γ₀ : u ∉ Γ₀ := by
        intro huΓ₀
        have hmem_T : (⟨u, huΓ₀⟩ : Z) ∈ T u_hat := fun k ↦ by
          have hk := hlt k
          rw [NonemptyInterval.ltCW_def, NonemptyInterval.center_add, NonemptyInterval.width_add,
            NonemptyInterval.center_ofZeroRight, NonemptyInterval.width_ofZeroRight,
            dist_eq_norm] at hk
          rw [NonemptyInterval.leCW_def, NonemptyInterval.center_add, NonemptyInterval.width_add,
            NonemptyInterval.center_ofZeroRight, NonemptyInterval.width_ofZeroRight]
          exact ⟨hk.1.le, hk.2.le⟩
        rw [hu_hat_eq, Set.mem_singleton_iff] at hmem_T
        exact heq_u (congrArg Subtype.val hmem_T)
      apply hu_not_Γ₀
      refine ⟨huC, fun k ↦ ?_⟩
      have hk := hlt k
      have h1 := u_hat.2.2 k
      rw [NonemptyInterval.ltCW_def, NonemptyInterval.center_add,
        NonemptyInterval.width_add, NonemptyInterval.center_ofZeroRight,
        NonemptyInterval.width_ofZeroRight, dist_eq_norm] at hk
      rw [NonemptyInterval.leCW_def, NonemptyInterval.center_add, NonemptyInterval.width_add,
        NonemptyInterval.center_ofZeroRight, NonemptyInterval.width_ofZeroRight] at h1 ⊢
      have htri : ‖u - x₀‖ ≤ ‖u - u_hat.1‖ + ‖u_hat.1 - x₀‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (u - u_hat.1) (u_hat.1 - x₀)
      have hrmul : r * ‖u - x₀‖ ≤ r * ‖u - u_hat.1‖ + r * ‖u_hat.1 - x₀‖ := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left htri hr_pos.le
      exact ⟨by linarith [hk.1, h1.1], by linarith [hk.2, h1.2]⟩

/-- Proposition 3.2 (global form on a complete normed additive group `X`, e.g. a real Banach
space). -/
theorem multiobjective_ivf_ekeland_componentwise {X K : Type*} [NormedAddCommGroup X]
    [CompleteSpace X]
    {F : K → X → NonemptyInterval ℝ} (hF : ∀ k, NonemptyInterval.IsCWLowerSemicontinuous (F k))
    {eps : ℝ} (heps : 0 < eps) {x₀ : X}
    (hx₀ : x₀ ∈ weakEpsMinimalSet F Set.univ (fun _ ↦ eps) (fun _ ↦ heps.le)) :
    ∃ u_bar : X,
      u_bar ∈ weakEpsMinimalSet F Set.univ (fun _ ↦ eps) (fun _ ↦ heps.le) ∧
      ‖x₀ - u_bar‖ ≤ Real.sqrt eps ∧
      u_bar ∈ weakEpsQuasiMinimalSet F Set.univ (fun _ ↦ Real.sqrt eps)
        (fun _ ↦ Real.sqrt_nonneg _) :=
  multiobjective_ivf_ekeland_componentwise_on isClosed_univ hF heps hx₀

/-- Corollary 3.1: Single-objective (`K = Unit`) interval-valued Ekeland variational principle on
a complete normed additive group `X` (e.g. a real Banach space). -/
theorem single_ivf_ekeland {X : Type*} [NormedAddCommGroup X] [CompleteSpace X]
    {F : X → NonemptyInterval ℝ} (hF : NonemptyInterval.IsCWLowerSemicontinuous F)
    {eps : ℝ} (heps : 0 < eps) (x₀ : X)
    (happrox : ∀ u : X, ¬ NonemptyInterval.ltCW
      (F u + NonemptyInterval.ofZeroRight eps heps.le) (F x₀)) :
    ∃ u_bar : X,
      (∀ u : X, ¬ NonemptyInterval.ltCW
        (F u + NonemptyInterval.ofZeroRight eps heps.le) (F u_bar)) ∧
      ‖x₀ - u_bar‖ ≤ Real.sqrt eps ∧
      (∀ u : X, ¬ NonemptyInterval.ltCW
        (F u + NonemptyInterval.ofZeroRight (Real.sqrt eps * ‖u - u_bar‖)
          (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))
        (F u_bar)) := by
  obtain ⟨u_bar, ha, hb, hc⟩ :=
    multiobjective_ivf_ekeland_sum (K := Unit) (fun _ ↦ hF)
      (ε := fun _ ↦ eps) (fun _ ↦ heps.le) ⟨(), heps⟩ x₀ (fun u ↦ by simpa using happrox u)
  refine ⟨u_bar, fun u ↦ by simpa using ha u, ?_, fun u ↦ by simpa using hc u⟩
  have hdiv : eps / Real.sqrt eps = Real.sqrt eps := by
    rw [div_eq_iff (Real.sqrt_pos.2 heps).ne']
    exact (Real.mul_self_sqrt heps.le).symm
  simpa [hdiv] using hb

end IntervalEkeland

/-! ### Existence of Weak `ε`-Quasi-Minimal and Local Approximate Solutions (Theorems 3.2–3.4) -/

section Theorems3_2_to_3_4

/-- Theorem 3.2: If `F k` is `≼cw`-lsc for all `k : K`, `g j` is lsc for all `j : J`, and the
feasible set `S = feasibleSet g` is nonempty, then for every `ε ∈ ℝ^K_+ \ {0}`, the weak
`ε'`-quasi-minimal solution set `QM(F, S, ε')` is nonempty where `ε' k = √(ε k)`. -/
theorem weakEpsQuasiMinimalSet_nonempty_of_lsc {X K J : Type*} [NormedAddCommGroup X]
    [CompleteSpace X] [Finite K] [Nonempty K]
    {F : K → X → NonemptyInterval ℝ} (hF : ∀ k, NonemptyInterval.IsCWLowerSemicontinuous (F k))
    {g : J → X → ℝ} (hg : ∀ j, LowerSemicontinuous (g j))
    (hS : (feasibleSet g).Nonempty)
    {ε : K → ℝ} (hε_nonneg : ∀ k, 0 ≤ ε k) (hε_pos : ∃ k, 0 < ε k) :
    (weakEpsQuasiMinimalSet F (feasibleSet g)
      (fun k ↦ Real.sqrt (ε k)) (fun _ ↦ Real.sqrt_nonneg _)).Nonempty := by
  let := Fintype.ofFinite K
  have hsum_nonneg : 0 ≤ ∑ k : K, ε k := Finset.sum_nonneg fun k _ ↦ hε_nonneg k
  have hsum_pos : 0 < ∑ k : K, ε k := by
    obtain ⟨k₀, hk₀⟩ := hε_pos
    exact Finset.sum_pos' (fun k _ ↦ hε_nonneg k) ⟨k₀, Finset.mem_univ k₀, hk₀⟩
  obtain ⟨x₀, hx₀S, hx₀_min⟩ :=
    weakEpsMinimalSet_nonempty (K := Unit) (fun _ u ↦ ∑ k : K, F k u) hS
      (ε := fun _ ↦ ∑ k : K, ε k) (fun _ ↦ hsum_nonneg) ⟨(), hsum_pos⟩
  obtain ⟨u_bar, hu_barS, _, _, hc⟩ :=
    multiobjective_ivf_ekeland_sum_on (isClosed_feasibleSet hg) hF hε_nonneg hε_pos hx₀S
      (fun u huS hlt ↦ hx₀_min ⟨u, huS, fun _ ↦ hlt⟩)
  refine ⟨u_bar, hu_barS, ?_⟩
  rintro ⟨v, hvS, hlt⟩
  apply hc v hvS
  have hsum := NonemptyInterval.ltCW_sum (Finset.univ_nonempty (α := K)) fun k _ ↦ hlt k
  have heq : (∑ k : K, (F k v + NonemptyInterval.ofZeroRight (Real.sqrt (ε k) * dist v u_bar)
        (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg))) =
      (∑ k : K, F k v) +
        NonemptyInterval.ofZeroRight
          ((∑ k : K, Real.sqrt (ε k)) * ‖v - u_bar‖)
          (mul_nonneg (Finset.sum_nonneg fun k _ ↦ Real.sqrt_nonneg (ε k)) (norm_nonneg _)) := by
    rw [Finset.sum_add_distrib]
    congr 1
    apply NonemptyInterval.ext_center_width <;>
      simp [NonemptyInterval.center_sum, NonemptyInterval.width_sum, dist_eq_norm, Finset.sum_mul,
        Finset.sum_div]
  rwa [heq] at hsum

/-- Theorem 3.3 (pointwise form): if `u_bar ∈ S` satisfies the scalarized center-plus-width
growth inequality on `S`, then `u_bar ∈ QM(F, S, ε)`. -/
theorem mem_weakEpsQuasiMinimalSet_of_sum_ineq {E K : Type*} [PseudoMetricSpace E]
    [Fintype K] [Nonempty K]
    {F : K → E → NonemptyInterval ℝ} {S : Set E}
    {ε : K → ℝ} (hε_nonneg : ∀ k, 0 ≤ ε k) {u_bar : E} (hu_bar : u_bar ∈ S)
    (hineq : ∀ u ∈ S,
      (∑ k : K, ((F k u_bar).center + (F k u_bar).width)) ≤
        (∑ k : K, ((F k u).center + (F k u).width)) + ∑ k : K, ε k * dist u u_bar) :
    u_bar ∈ weakEpsQuasiMinimalSet F S ε hε_nonneg := by
  refine ⟨hu_bar, ?_⟩
  rintro ⟨v, hvS, hlt⟩
  have hsum := NonemptyInterval.ltCW_sum (Finset.univ_nonempty (α := K)) fun k _ ↦ hlt k
  have heq : (∑ k : K, (F k v + NonemptyInterval.ofZeroRight (ε k * dist v u_bar)
        (mul_nonneg (hε_nonneg k) dist_nonneg))) =
      (∑ k : K, F k v) +
        NonemptyInterval.ofZeroRight (∑ k : K, ε k * dist v u_bar)
          (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hε_nonneg k) dist_nonneg) := by
    rw [Finset.sum_add_distrib]
    congr 1
    apply NonemptyInterval.ext_center_width <;>
      simp [NonemptyInterval.center_sum, NonemptyInterval.width_sum, Finset.sum_div]
  simp only [heq, NonemptyInterval.ltCW_def, NonemptyInterval.center_add,
    NonemptyInterval.width_add, NonemptyInterval.center_sum, NonemptyInterval.width_sum,
    NonemptyInterval.center_ofZeroRight, NonemptyInterval.width_ofZeroRight] at hsum
  have h1 := hsum.1
  have h2 := hsum.2
  have hineq_v := hineq v hvS
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hineq_v
  linarith

/-- Theorem 3.3: Under the scalarized center-plus-width growth inequality at `u_bar ∈ S`,
`QM(F, S, ε)` is nonempty. -/
theorem weakEpsQuasiMinimalSet_nonempty_of_sum_ineq {E K : Type*} [PseudoMetricSpace E]
    [Fintype K] [Nonempty K]
    {F : K → E → NonemptyInterval ℝ} {S : Set E}
    {ε : K → ℝ} (hε_nonneg : ∀ k, 0 ≤ ε k) {u_bar : E} (hu_bar : u_bar ∈ S)
    (hineq : ∀ u ∈ S,
      (∑ k : K, ((F k u_bar).center + (F k u_bar).width)) ≤
        (∑ k : K, ((F k u).center + (F k u).width)) + ∑ k : K, ε k * dist u u_bar) :
    (weakEpsQuasiMinimalSet F S ε hε_nonneg).Nonempty :=
  ⟨u_bar, mem_weakEpsQuasiMinimalSet_of_sum_ineq hε_nonneg hu_bar hineq⟩

/-- Theorem 3.4: For any `ε₀ > 0`, under `≼cw`-lower semicontinuity of `F k`, lower
semicontinuity of `g j`, and nonemptiness of `S = feasibleSet g`, there exists `u_bar ∈ S` such
that `M(F, {z ∈ S | dist z u_bar ≤ √ε₀}, (ε₀, ..., ε₀))` is nonempty. -/
theorem exists_weakEpsMinimalSet_closedBall_nonempty {X K J : Type*} [NormedAddCommGroup X]
    [CompleteSpace X] [Finite K] [Nonempty K]
    {F : K → X → NonemptyInterval ℝ} (hF : ∀ k, NonemptyInterval.IsCWLowerSemicontinuous (F k))
    {g : J → X → ℝ} (hg : ∀ j, LowerSemicontinuous (g j))
    (hS : (feasibleSet g).Nonempty) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ u_bar ∈ feasibleSet g,
      (weakEpsMinimalSet F {z ∈ feasibleSet g | dist z u_bar ≤ Real.sqrt ε₀}
        (fun _ ↦ ε₀) (fun _ ↦ hε₀.le)).Nonempty := by
  obtain ⟨u_bar, hu_bar⟩ :=
    weakEpsQuasiMinimalSet_nonempty_of_lsc hF hg hS (ε := fun _ ↦ ε₀) (fun _ ↦ hε₀.le)
      ⟨Classical.arbitrary K, hε₀⟩
  exact ⟨u_bar, hu_bar.1, u_bar,
    mem_weakEpsMinimalSet_closedBall_of_mem_weakEpsQuasiMinimalSet hε₀ hu_bar⟩

end Theorems3_2_to_3_4

end Papers.arxiv_2502_12506
