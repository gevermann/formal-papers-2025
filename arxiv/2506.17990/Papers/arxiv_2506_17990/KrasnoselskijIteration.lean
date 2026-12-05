module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Deplano, Sergio Grammatico, Mauro
   Franceschelli, "Non-Euclidean Enriched Contraction Theory for Monotone Operators and Monotone
   Dynamical Systems", arXiv:2506.17990 (v1), https://arxiv.org/abs/2506.17990v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2506_17990.NormsAndMajorants

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Sequences

/-!
# Krasnoselskij Iteration for Enriched Weakly Contractive Operators

This module formalizes Section 3.A (Main convergence result) of Deplano, Grammatico, and
Franceschelli, *Non-Euclidean Enriched Contraction Theory for Monotone Operators and Monotone
Dynamical Systems* (`arXiv:2506.17990v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), reusing the canonical `krasnoselskiiAvg` and
`Function.fixedPoints`.

## Main declarations

- **Lemma 1**:
  `krasnoselskiiAvg_eq_krasnoselskiiAvg_div`,
  `isEnrichedWeaklyContractive_iff_isOpLipschitz_krasnoselskiiAvg`,
  `isWeightedInfEnrichedWeaklyContractive_iff_isWeightedInfLipschitz_krasnoselskiiAvg`.
- **Ishikawa's fixed-point convergence theorem in finite-dimensional real normed spaces**:
  `tendsto_sub_krasnoselskiiAvg_iterate_zero`,
  `tendsto_krasnoselskiiAvg_iterate_of_isOpWeaklyContractive`.
- **Theorem 4**:
  `thm_nonlin_bene_part_a`, `thm_nonlin_bene_part_b`,
  `thm_nonlin_bene_part_a_nonvacuous_fin_two`, `thm_nonlin_bene_part_b_nonvacuous_fin_two`.

## Source correspondence

- Section 3.A:
  - Eq. (24): `krasnoselskiiAvg`
  - Lemma 1:
    `isEnrichedWeaklyContractive_iff_isOpLipschitz_krasnoselskiiAvg`,
    `isWeightedInfEnrichedWeaklyContractive_iff_isWeightedInfLipschitz_krasnoselskiiAvg`
  - Ishikawa's theorem (`[ishikawa76, Theorem 1]`):
    `tendsto_sub_krasnoselskiiAvg_iterate_zero`,
    `tendsto_krasnoselskiiAvg_iterate_of_isOpWeaklyContractive`
  - Theorem 4: `thm_nonlin_bene_part_a`, `thm_nonlin_bene_part_b`
-/

public section

noncomputable section

open Filter Matrix Metric Set
open scoped Matrix NNReal Topology

namespace Papers.arxiv_2506_17990

/-! ### 1. Reparametrization and Lemma 1 -/

/-- Reparametrization $\mathsf{T}_\theta = (\mathsf{T}_{1/(b+1)})_{\theta(b+1)}$ for $b + 1 \ne
0$. -/
theorem krasnoselskiiAvg_eq_krasnoselskiiAvg_div {E : Type*} [AddCommGroup E] [Module ℝ E]
    {θ b : ℝ} (hb : b + 1 ≠ 0) (T : E → E) :
    krasnoselskiiAvg θ T =
      krasnoselskiiAvg (θ * (b + 1)) (krasnoselskiiAvg (1 / (b + 1)) T) := by
  rw [krasnoselskiiAvg_krasnoselskiiAvg, mul_assoc, mul_one_div_cancel hb, mul_one]

/-- **Lemma 1** in general real normed spaces: for $b \ge 0$ and $c \in
[0, b + 1]$, an operator $\mathsf{T}$ is $(b, c)$-enriched weakly contractive if and only if
$\mathsf{T}_{1/(b+1)}$ is $(1 - c/(b + 1))$-Lipschitz. -/
theorem isEnrichedWeaklyContractive_iff_isOpLipschitz_krasnoselskiiAvg {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {b c : ℝ} (hb : 0 ≤ b) (hc : c ∈ Set.Icc 0 (b + 1))
    (T : E → E) :
    IsEnrichedWeaklyContractive b c T ↔
      IsOpLipschitz (1 - c / (b + 1)) (krasnoselskiiAvg (1 / (b + 1)) T) := by
  have hb1 : 0 < b + 1 := by linarith
  have hℓ : 0 ≤ 1 - c / (b + 1) := sub_nonneg.mpr ((div_le_one hb1).mpr hc.2)
  have hdiff : ∀ x y : E,
      krasnoselskiiAvg (1 / (b + 1)) T x - krasnoselskiiAvg (1 / (b + 1)) T y =
        (1 / (b + 1)) • (b • (x - y) + (T x - T y)) := by
    intro x y
    simp only [krasnoselskiiAvg_apply, smul_add, smul_smul, smul_sub]
    have hcoeff : 1 - 1 / (b + 1) = 1 / (b + 1) * b := by field_simp [hb1.ne']; ring
    rw [hcoeff]
    abel
  have hconst : 1 - c / (b + 1) = (1 / (b + 1)) * (b - c + 1) := by
    field_simp [hb1.ne']; ring
  simp only [isEnrichedWeaklyContractive_def, isOpLipschitz_def, hb, hc, hℓ, true_and]
  refine forall₂_congr fun x y ↦ ?_
  rw [hdiff x y, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hb1), hconst, mul_assoc]
  exact (mul_le_mul_iff_of_pos_left (one_div_pos.mpr hb1)).symm

/-- **Lemma 1** for the diagonally weighted $\ell_\infty$ norm: for $b \ge
0$ and $c \in [0, b + 1]$, $\mathsf{T}$ is $(b, c)$-enriched weakly contractive with respect to
`Matrix.weightedInfNorm η` if and only if $\mathsf{T}_{1/(b+1)}$ is $(1 - c/(b + 1))$-Lipschitz
with respect to `Matrix.weightedInfNorm η`. -/
theorem isWeightedInfEnrichedWeaklyContractive_iff_isWeightedInfLipschitz_krasnoselskiiAvg
    {n : Type*} [Fintype n] (η : n → ℝ) {b c : ℝ} (hb : 0 ≤ b) (hc : c ∈ Set.Icc 0 (b + 1))
    (T : (n → ℝ) → (n → ℝ)) :
    IsWeightedInfEnrichedWeaklyContractive η b c T ↔
      IsWeightedInfLipschitz η (1 - c / (b + 1)) (krasnoselskiiAvg (1 / (b + 1)) T) := by
  have hb1 : 0 < b + 1 := by linarith
  have hℓ : 0 ≤ 1 - c / (b + 1) := sub_nonneg.mpr ((div_le_one hb1).mpr hc.2)
  have hdiff : ∀ x y : n → ℝ,
      krasnoselskiiAvg (1 / (b + 1)) T x - krasnoselskiiAvg (1 / (b + 1)) T y =
        (1 / (b + 1)) • (b • (x - y) + (T x - T y)) := by
    intro x y
    simp only [krasnoselskiiAvg_apply, smul_add, smul_smul, smul_sub]
    have hcoeff : 1 - 1 / (b + 1) = 1 / (b + 1) * b := by field_simp [hb1.ne']; ring
    rw [hcoeff]
    abel
  have hconst : 1 - c / (b + 1) = (1 / (b + 1)) * (b - c + 1) := by
    field_simp [hb1.ne']; ring
  simp only [isWeightedInfEnrichedWeaklyContractive_def, isWeightedInfLipschitz_def,
    hb, hc, hℓ, true_and]
  refine forall₂_congr fun x y ↦ ?_
  rw [hdiff x y, Matrix.weightedInfNorm_smul, abs_of_pos (one_div_pos.mpr hb1), hconst, mul_assoc]
  exact (mul_le_mul_iff_of_pos_left (one_div_pos.mpr hb1)).symm

/-! ### 2. Ishikawa's Fixed-Point Convergence Theorem in Finite-Dimensional Normed Spaces -/

private theorem one_sub_pow_add_sum_eq_one (α : ℝ) (m : ℕ) :
    (1 - α) ^ m + ∑ j ∈ Finset.range m, (1 - α) ^ (m - 1 - j) * α = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    have hshift : ∑ j ∈ Finset.range m, (1 - α) ^ (m - j) * α =
        (1 - α) * ∑ j ∈ Finset.range m, (1 - α) ^ (m - 1 - j) * α := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j < m := Finset.mem_range.mp hj
      have hexp : m - j = m - 1 - j + 1 := by omega
      rw [hexp, pow_succ']; ring
    rw [hshift, ← add_assoc]
    calc
      (1 - α) ^ (m + 1) + (1 - α) * ∑ j ∈ Finset.range m, (1 - α) ^ (m - 1 - j) * α + α
        = (1 - α) * ((1 - α) ^ m + ∑ j ∈ Finset.range m, (1 - α) ^ (m - 1 - j) * α) + α := by
          rw [pow_succ']; ring
      _ = (1 - α) * 1 + α := by rw [ih]
      _ = 1 := by ring

private theorem residual_add_eq_sum {E : Type*} [AddCommGroup E] [Module ℝ E]
    (α : ℝ) (S : E → E) (x₀ : E) (i m : ℕ) :
    let u : ℕ → E := fun k ↦ (krasnoselskiiAvg α S)^[k] x₀
    let v : ℕ → E := fun k ↦ S (u k)
    let w : ℕ → E := fun k ↦ v k - u k
    w (i + m) = (1 - α) ^ m • w i +
      ∑ j ∈ Finset.range m, (1 - α) ^ (m - 1 - j) • (v (i + j + 1) - v (i + j)) := by
  intro u v w
  have hu_succ : ∀ k, u (k + 1) = krasnoselskiiAvg α S (u k) :=
    fun k ↦ Function.iterate_succ_apply' (krasnoselskiiAvg α S) k x₀
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : w (i + m + 1) = (1 - α) • w (i + m) + (v (i + m + 1) - v (i + m)) := by
      have hu : u (i + m + 1) = u (i + m) + α • w (i + m) := by
        rw [hu_succ (i + m), krasnoselskiiAvg_apply]
        dsimp [w, v]; module
      dsimp [w]
      rw [hu]; module
    rw [← Nat.add_assoc, hstep, ih, smul_add, smul_smul, ← pow_succ', Finset.sum_range_succ,
      Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_smul, ← add_assoc]
    congr 2
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j < m := Finset.mem_range.mp hj
    have hexp : m - j = m - 1 - j + 1 := by omega
    rw [smul_smul, ← pow_succ', ← hexp]

/-- **Ishikawa's asymptotic regularity lemma** (`[ishikawa76, Theorem 1]`): in any real normed
space, if $\mathsf{S}$ is weakly contractive with $\mathrm{fix}(\mathsf{S}) \ne \emptyset$ and
$\alpha \in (0, 1)$, then $\|\mathsf{S}(\mathsf{S}_\alpha^k x_0) - \mathsf{S}_\alpha^k x_0\| \to
0$ as $k \to \infty$. -/
theorem tendsto_sub_krasnoselskiiAvg_iterate_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : E → E} (hS : IsOpWeaklyContractive S)
    (hfix : (Function.fixedPoints S).Nonempty) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (x₀ : E) :
    Tendsto (fun k ↦ ‖S ((krasnoselskiiAvg α S)^[k] x₀) - (krasnoselskiiAvg α S)^[k] x₀‖)
      atTop (nhds 0) := by
  have hS_lip : ∀ x y : E, ‖S x - S y‖ ≤ 1 * ‖x - y‖ :=
    ((isOpLipschitz_def 1 S).mp ((isOpWeaklyContractive_def S).mp hS)).2
  obtain ⟨p, hp⟩ := hfix
  rw [Function.mem_fixedPoints_iff] at hp
  have hα0 : 0 < α := hα.1
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  let u : ℕ → E := fun k ↦ (krasnoselskiiAvg α S)^[k] x₀
  let v : ℕ → E := fun k ↦ S (u k)
  let w : ℕ → E := fun k ↦ v k - u k
  let d : ℕ → ℝ := fun k ↦ ‖w k‖
  have hu_succ : ∀ k, u (k + 1) = krasnoselskiiAvg α S (u k) :=
    fun k ↦ Function.iterate_succ_apply' (krasnoselskiiAvg α S) k x₀
  have hu_step : ∀ k, u (k + 1) - u k = α • w k := by
    intro k
    rw [hu_succ k, krasnoselskiiAvg_apply]
    dsimp [w, v]; module
  have hu_p_anti : Antitone (fun k ↦ ‖u k - p‖) := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    have hdiff : u (k + 1) - p = (1 - α) • (u k - p) + α • (S (u k) - S p) := by
      rw [hu_succ k, krasnoselskiiAvg_apply, hp]; module
    calc
      ‖u (k + 1) - p‖ ≤ ‖(1 - α) • (u k - p)‖ + ‖α • (S (u k) - S p)‖ :=
        hdiff ▸ norm_add_le _ _
      _ = (1 - α) * ‖u k - p‖ + α * ‖S (u k) - S p‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos h1α, abs_of_pos hα0]
      _ ≤ (1 - α) * ‖u k - p‖ + α * (1 * ‖u k - p‖) := by
        gcongr; exact hS_lip (u k) p
      _ = ‖u k - p‖ := by ring
  have hu_p_le : ∀ k, ‖u k - p‖ ≤ ‖x₀ - p‖ := fun k ↦ hu_p_anti (Nat.zero_le k)
  have hu_diff_le : ∀ i m, ‖u (i + m) - u i‖ ≤ 2 * ‖x₀ - p‖ := by
    intro i m
    calc
      ‖u (i + m) - u i‖ = ‖(u (i + m) - p) - (u i - p)‖ := by congr 1; abel
      _ ≤ ‖u (i + m) - p‖ + ‖u i - p‖ := norm_sub_le _ _
      _ ≤ ‖x₀ - p‖ + ‖x₀ - p‖ := add_le_add (hu_p_le (i + m)) (hu_p_le i)
      _ = 2 * ‖x₀ - p‖ := by ring
  have hd_anti : Antitone d := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    have hw_step : w (k + 1) = (1 - α) • w k + (v (k + 1) - v k) := by
      have huk : u (k + 1) = u k + α • w k := by
        calc
          u (k + 1) = (u (k + 1) - u k) + u k := (sub_add_cancel _ _).symm
          _ = u k + α • w k := by rw [hu_step k, add_comm]
      dsimp [w]
      rw [huk]; module
    have hv_le : ‖v (k + 1) - v k‖ ≤ α * d k := by
      calc
        ‖v (k + 1) - v k‖ ≤ 1 * ‖u (k + 1) - u k‖ := hS_lip (u (k + 1)) (u k)
        _ = α * d k := by
          rw [one_mul, hu_step k, norm_smul, Real.norm_eq_abs, abs_of_pos hα0]
    calc
      d (k + 1) = ‖w (k + 1)‖ := rfl
      _ = ‖(1 - α) • w k + (v (k + 1) - v k)‖ := by rw [hw_step]
      _ ≤ ‖(1 - α) • w k‖ + ‖v (k + 1) - v k‖ := norm_add_le _ _
      _ = (1 - α) * d k + ‖v (k + 1) - v k‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos h1α]
      _ ≤ (1 - α) * d k + α * d k := add_le_add_right hv_le _
      _ = d k := by ring
  have hd_bdd : BddBelow (Set.range d) := ⟨0, by rintro _ ⟨k, rfl⟩; exact norm_nonneg _⟩
  set δ := ⨅ k, d k
  have hd_tendsto : Tendsto d atTop (nhds δ) := tendsto_atTop_ciInf hd_anti hd_bdd
  have hδ_nonneg : 0 ≤ δ := le_ciInf fun k ↦ norm_nonneg _
  suffices hδ_zero : δ = 0 by simpa [d, w, v, u, hδ_zero] using hd_tendsto
  by_contra hδ_ne
  have hδ_pos : 0 < δ := lt_of_le_of_ne hδ_nonneg (Ne.symm hδ_ne)
  have h_key : ∀ m i : ℕ, (m : ℝ) * (α * d i) ≤ 2 * ‖x₀ - p‖ +
      (d i - d (i + m)) * ∑ j ∈ Finset.range m, ((1 - α) ^ (m - 1 - j))⁻¹ := by
    intro m i
    have hdim_pos : 0 < d (i + m) := hδ_pos.trans_le (ciInf_le hd_bdd (i + m))
    obtain ⟨g, hg_norm, hg_eval⟩ := exists_dual_vector ℝ (w (i + m)) hdim_pos.ne'
    have hg_le : ∀ z : E, g z ≤ ‖z‖ := fun z ↦
      (Real.le_norm_self (g z)).trans ((g.le_opNorm z).trans (by rw [hg_norm, one_mul]))
    have hgw_i : g (w i) ≤ d i := hg_le (w i)
    have hgv_step : ∀ j ∈ Finset.range m, g (v (i + j + 1) - v (i + j)) ≤ α * d i := by
      intro j _
      calc
        g (v (i + j + 1) - v (i + j)) ≤ ‖v (i + j + 1) - v (i + j)‖ := hg_le _
        _ ≤ 1 * ‖u (i + j + 1) - u (i + j)‖ := hS_lip _ _
        _ = α * d (i + j) := by
          rw [one_mul, hu_step (i + j), norm_smul, Real.norm_eq_abs, abs_of_pos hα0]
        _ ≤ α * d i := mul_le_mul_of_nonneg_left (hd_anti (Nat.le_add_right i j)) hα0.le
    have hw_exp : d (i + m) = (1 - α) ^ m * g (w i) +
        ∑ j ∈ Finset.range m, (1 - α) ^ (m - 1 - j) * g (v (i + j + 1) - v (i + j)) := by
      have hexp := congr_arg g (residual_add_eq_sum α S x₀ i m)
      change g (w (i + m)) = g ((1 - α) ^ m • w i +
        ∑ j ∈ Finset.range m, (1 - α) ^ (m - 1 - j) • (v (i + j + 1) - v (i + j))) at hexp
      rw [hg_eval, map_add, map_smul, smul_eq_mul, map_sum] at hexp
      dsimp only [d]
      simpa only [RCLike.ofReal_real_eq_id, id_eq, map_smul, smul_eq_mul] using hexp
    have hterm_le : ∀ j₀ ∈ Finset.range m,
        α * d i - g (v (i + j₀ + 1) - v (i + j₀)) ≤
          (d i - d (i + m)) * ((1 - α) ^ (m - 1 - j₀))⁻¹ := by
      intro j₀ hj₀
      have hpow_pos : 0 < (1 - α) ^ (m - 1 - j₀) := pow_pos h1α _
      have herase_sum : (∑ j ∈ (Finset.range m).erase j₀,
          (1 - α) ^ (m - 1 - j) * g (v (i + j + 1) - v (i + j))) ≤
          (∑ j ∈ (Finset.range m).erase j₀, (1 - α) ^ (m - 1 - j) * (α * d i)) :=
        Finset.sum_le_sum fun j hj ↦
          mul_le_mul_of_nonneg_left (hgv_step j (Finset.mem_of_mem_erase hj))
            (pow_nonneg h1α.le _)
      have hsplit := Finset.add_sum_erase (Finset.range m)
        (fun j ↦ (1 - α) ^ (m - 1 - j) * g (v (i + j + 1) - v (i + j))) hj₀
      have hsplit_const := Finset.add_sum_erase (Finset.range m)
        (fun j ↦ (1 - α) ^ (m - 1 - j) * α) hj₀
      have hgeom : (1 - α) ^ m + ∑ j ∈ (Finset.range m).erase j₀, (1 - α) ^ (m - 1 - j) * α =
          1 - (1 - α) ^ (m - 1 - j₀) * α := by
        linarith [one_sub_pow_add_sum_eq_one α m]
      have hub : d (i + m) ≤ d i - (1 - α) ^ (m - 1 - j₀) * (α * d i) +
          (1 - α) ^ (m - 1 - j₀) * g (v (i + j₀ + 1) - v (i + j₀)) := by
        have h1 : (1 - α) ^ m * g (w i) ≤ (1 - α) ^ m * d i :=
          mul_le_mul_of_nonneg_left hgw_i (pow_nonneg h1α.le _)
        have h2 : ((1 - α) ^ m + ∑ j ∈ (Finset.range m).erase j₀, (1 - α) ^ (m - 1 - j) * α) *
            d i = d i - (1 - α) ^ (m - 1 - j₀) * (α * d i) := by
          rw [hgeom]; ring
        have h3 : ∑ j ∈ (Finset.range m).erase j₀, (1 - α) ^ (m - 1 - j) * (α * d i) =
            (∑ j ∈ (Finset.range m).erase j₀, (1 - α) ^ (m - 1 - j) * α) * d i := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        linarith
      have hmul : (1 - α) ^ (m - 1 - j₀) * (α * d i - g (v (i + j₀ + 1) - v (i + j₀))) ≤
          d i - d (i + m) := by linarith
      rw [← div_eq_mul_inv, le_div_iff₀' hpow_pos]
      exact hmul
    have hsum_terms := Finset.sum_le_sum hterm_le
    have htele : ∀ r : ℕ,
        ∑ j₀ ∈ Finset.range r, (v (i + j₀ + 1) - v (i + j₀)) = v (i + r) - v i := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Finset.sum_range_succ, ih, ← Nat.add_assoc]; abel
    have hlhs : ∑ j₀ ∈ Finset.range m, (α * d i - g (v (i + j₀ + 1) - v (i + j₀))) =
        (m : ℝ) * (α * d i) - g (v (i + m) - v i) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← map_sum,
        htele m]
    have hrhs : ∑ j₀ ∈ Finset.range m, (d i - d (i + m)) * ((1 - α) ^ (m - 1 - j₀))⁻¹ =
        (d i - d (i + m)) * ∑ j₀ ∈ Finset.range m, ((1 - α) ^ (m - 1 - j₀))⁻¹ := by
      rw [Finset.mul_sum]
    have hgv_diff : g (v (i + m) - v i) ≤ 2 * ‖x₀ - p‖ := by
      calc
        g (v (i + m) - v i) ≤ ‖v (i + m) - v i‖ := hg_le _
        _ ≤ 1 * ‖u (i + m) - u i‖ := hS_lip _ _
        _ ≤ 2 * ‖x₀ - p‖ := by rw [one_mul]; exact hu_diff_le i m
    rw [hlhs, hrhs] at hsum_terms
    linarith
  obtain ⟨m, hm⟩ := exists_nat_ge ((2 * ‖x₀ - p‖ + 1) / (α * δ))
  have hm_bound : 2 * ‖x₀ - p‖ + 1 ≤ (m : ℝ) * (α * δ) := by
    rwa [div_le_iff₀ (mul_pos hα0 hδ_pos)] at hm
  set C_m : ℝ := ∑ j ∈ Finset.range m, ((1 - α) ^ (m - 1 - j))⁻¹
  have hC_pos : 0 < C_m + 1 := by
    have : 0 ≤ C_m := Finset.sum_nonneg fun j _ ↦ inv_nonneg.mpr (pow_nonneg h1α.le _)
    linarith
  have hdiff_tendsto : Tendsto (fun i ↦ (d i - d (i + m)) * C_m) atTop (nhds 0) := by
    have h1 : Tendsto (fun i ↦ d i - d (i + m)) atTop (nhds (δ - δ)) :=
      hd_tendsto.sub (hd_tendsto.comp (tendsto_add_atTop_nat m))
    rw [sub_self] at h1
    simpa using h1.mul_const C_m
  have hev : ∀ᶠ i in atTop, (d i - d (i + m)) * C_m < 1 :=
    hdiff_tendsto (Iio_mem_nhds zero_lt_one)
  obtain ⟨i, hi⟩ := hev.exists
  have hdi_ge : δ ≤ d i := ciInf_le hd_bdd i
  have h_lower : 2 * ‖x₀ - p‖ + 1 ≤ (m : ℝ) * (α * d i) :=
    hm_bound.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hdi_ge hα0.le) (Nat.cast_nonneg m))
  have h_upper := h_key m i
  linarith

/-- **Ishikawa's fixed-point convergence theorem** (`[ishikawa76, Theorem 1]`) in
finite-dimensional real normed spaces: if $\mathsf{S} : E \to E$ is weakly contractive with
$\mathrm{fix}(\mathsf{S}) \ne \emptyset$ and $\alpha \in (0, 1)$, then for every $x_0 \in E$ the
Krasnoselskij iteration $\mathsf{S}_\alpha^k(x_0)$ converges to a fixed point $\bar{x} \in
\mathrm{fix}(\mathsf{S})$. -/
theorem tendsto_krasnoselskiiAvg_iterate_of_isOpWeaklyContractive {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {S : E → E}
    (hS : IsOpWeaklyContractive S) (hfix : (Function.fixedPoints S).Nonempty)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (x₀ : E) :
    ∃ xBar ∈ Function.fixedPoints S,
      Tendsto (fun k ↦ (krasnoselskiiAvg α S)^[k] x₀) atTop (nhds xBar) := by
  have hS_lip : ∀ x y : E, ‖S x - S y‖ ≤ 1 * ‖x - y‖ :=
    ((isOpLipschitz_def 1 S).mp ((isOpWeaklyContractive_def S).mp hS)).2
  obtain ⟨p, hp⟩ := hfix
  rw [Function.mem_fixedPoints_iff] at hp
  have hα0 : 0 < α := hα.1
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  let u : ℕ → E := fun k ↦ (krasnoselskiiAvg α S)^[k] x₀
  have hu_anti_fix : ∀ q ∈ Function.fixedPoints S, Antitone (fun k ↦ ‖u k - q‖) := by
    intro q hq
    rw [Function.mem_fixedPoints_iff] at hq
    refine antitone_nat_of_succ_le fun k ↦ ?_
    have hdiff : u (k + 1) - q = (1 - α) • (u k - q) + α • (S (u k) - S q) := by
      have hu_succ : u (k + 1) = krasnoselskiiAvg α S (u k) :=
        Function.iterate_succ_apply' (krasnoselskiiAvg α S) k x₀
      rw [hu_succ, krasnoselskiiAvg_apply, hq]; module
    calc
      ‖u (k + 1) - q‖ ≤ ‖(1 - α) • (u k - q)‖ + ‖α • (S (u k) - S q)‖ :=
        hdiff ▸ norm_add_le _ _
      _ = (1 - α) * ‖u k - q‖ + α * ‖S (u k) - S q‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos h1α, abs_of_pos hα0]
      _ ≤ (1 - α) * ‖u k - q‖ + α * (1 * ‖u k - q‖) := by
        gcongr; exact hS_lip (u k) q
      _ = ‖u k - q‖ := by ring
  have hu_mem : ∀ k, u k ∈ Metric.closedBall p ‖x₀ - p‖ := by
    intro k
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hu_anti_fix p hp (Nat.zero_le k)
  obtain ⟨xBar, _, φ, hφ_mono, hφ_tendsto⟩ :=
    (isCompact_closedBall p ‖x₀ - p‖).tendsto_subseq hu_mem
  have hS_cont : Continuous S :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
      simpa [dist_eq_norm] using hS_lip x y).continuous
  have h_res_zero : Tendsto (fun k ↦ ‖S (u k) - u k‖) atTop (nhds 0) :=
    tendsto_sub_krasnoselskiiAvg_iterate_zero hS ⟨p, hp⟩ hα x₀
  have hxBar_fix : xBar ∈ Function.fixedPoints S := by
    rw [Function.mem_fixedPoints_iff]
    have h1 : Tendsto (fun k ↦ S (u (φ k)) - u (φ k)) atTop (nhds (S xBar - xBar)) :=
      (hS_cont.tendsto xBar |>.comp hφ_tendsto).sub hφ_tendsto
    have h2 : Tendsto (fun k ↦ S (u (φ k)) - u (φ k)) atTop (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (h_res_zero.comp hφ_mono.tendsto_atTop)
    exact sub_eq_zero.mp (tendsto_nhds_unique h1 h2)
  refine ⟨xBar, hxBar_fix, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h_sub_norm : Tendsto (fun k ↦ ‖u (φ k) - xBar‖) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hφ_tendsto)
  exact (tendsto_iff_tendsto_subseq_of_antitone (hu_anti_fix xBar hxBar_fix)
    hφ_mono.tendsto_atTop).mpr h_sub_norm

/-! ### 3. Theorem 4: Main Convergence Theorem in Weighted $\ell_\infty$ Norms -/

private def scaleVec {n : Type*} (η : n → ℝ) (x : n → ℝ) : n → ℝ := fun i ↦ (η i)⁻¹ * x i

private def unscaleVec {n : Type*} (η : n → ℝ) (y : n → ℝ) : n → ℝ := fun i ↦ η i * y i

private theorem weightedInfNorm_eq_norm_scaleVec {n : Type*} [Fintype n] (η x : n → ℝ) :
    Matrix.weightedInfNorm η x = ‖scaleVec η x‖ :=
  weightedInfNorm_eq_pi_norm_inv_mul η x

private theorem unscaleVec_scaleVec {n : Type*} {η : n → ℝ} (hη : IsPositiveVec η)
    (x : n → ℝ) : unscaleVec η (scaleVec η x) = x := by
  ext i; simp [unscaleVec, scaleVec, mul_inv_cancel_left₀ (hη.pos i).ne']

private theorem scaleVec_unscaleVec {n : Type*} {η : n → ℝ} (hη : IsPositiveVec η)
    (y : n → ℝ) : scaleVec η (unscaleVec η y) = y := by
  ext i; simp [unscaleVec, scaleVec, inv_mul_cancel_left₀ (hη.pos i).ne']

private theorem scaleVec_sub {n : Type*} (η : n → ℝ) (x y : n → ℝ) :
    scaleVec η (x - y) = scaleVec η x - scaleVec η y := by
  ext i; simp [scaleVec, mul_sub]

private theorem scaleVec_krasnoselskiiAvg {n : Type*} {η : n → ℝ} (hη : IsPositiveVec η)
    (α : ℝ) (S : (n → ℝ) → (n → ℝ)) (y : n → ℝ) :
    scaleVec η (krasnoselskiiAvg α S (unscaleVec η y)) =
      krasnoselskiiAvg α (fun z ↦ scaleVec η (S (unscaleVec η z))) y := by
  ext i
  simp only [scaleVec, krasnoselskiiAvg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    unscaleVec]
  field_simp [(hη.pos i).ne']

private theorem iterate_conj_scaleVec {n : Type*} {η : n → ℝ} (hη : IsPositiveVec η)
    (F : (n → ℝ) → (n → ℝ)) (x₀ : n → ℝ) (k : ℕ) :
    (fun z ↦ scaleVec η (F (unscaleVec η z)))^[k] (scaleVec η x₀) =
      scaleVec η (F^[k] x₀) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      unscaleVec_scaleVec hη]

private theorem continuous_scaleVec {n : Type*} (η : n → ℝ) :
    Continuous (scaleVec η) :=
  continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)

private theorem continuous_unscaleVec {n : Type*} (η : n → ℝ) :
    Continuous (unscaleVec η) :=
  continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)

/-- **Theorem 4(a)**: if $\mathsf{T} : \mathbb{R}^n \to \mathbb{R}^n$
is $(b, 0)$-enriched weakly contractive with respect to `Matrix.weightedInfNorm η`
($\boldsymbol{\eta} \in \mathbb{R}^n_+$, $b \ge 0$) and $\mathrm{fix}(\mathsf{T}) \ne \emptyset$,
then for every $\theta \in (0, 1/(b + 1))$ and every $\boldsymbol{x}(0) \in \mathbb{R}^n$, the
Krasnoselskij iteration $\mathsf{T}_\theta^k(\boldsymbol{x}(0))$ converges to a fixed point
$\bar{\boldsymbol{x}} \in \mathrm{fix}(\mathsf{T})$. -/
theorem thm_nonlin_bene_part_a {n : ℕ} {η : Fin n → ℝ} (hη : IsPositiveVec η) {b : ℝ}
    {T : (Fin n → ℝ) → (Fin n → ℝ)} (hT : IsWeightedInfEnrichedWeaklyContractive η b 0 T)
    (hfix : (Function.fixedPoints T).Nonempty) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (1 / (b + 1)))
    (x₀ : Fin n → ℝ) :
    ∃ xBar ∈ Function.fixedPoints T,
      Tendsto (fun k ↦ (krasnoselskiiAvg θ T)^[k] x₀) atTop (nhds xBar) := by
  have hb : 0 ≤ b := ((isWeightedInfEnrichedWeaklyContractive_def η b 0 T).mp hT).1
  have hb1 : 0 < b + 1 := by linarith
  have hc0 : (0 : ℝ) ∈ Set.Icc 0 (b + 1) := ⟨le_refl 0, hb1.le⟩
  have hS_lip : IsWeightedInfWeaklyContractive η (krasnoselskiiAvg (1 / (b + 1)) T) := by
    have h := (isWeightedInfEnrichedWeaklyContractive_iff_isWeightedInfLipschitz_krasnoselskiiAvg
      η hb hc0 T).mp hT
    rw [isWeightedInfWeaklyContractive_def]
    simpa using h
  have hS_lip' := ((isWeightedInfLipschitz_def η 1 _).mp
    ((isWeightedInfWeaklyContractive_def η _).mp hS_lip)).2
  let S : (Fin n → ℝ) → (Fin n → ℝ) := krasnoselskiiAvg (1 / (b + 1)) T
  let S_tilde : (Fin n → ℝ) → (Fin n → ℝ) := fun y ↦ scaleVec η (S (unscaleVec η y))
  have hS_tilde_lip : IsOpWeaklyContractive S_tilde := by
    refine (isOpWeaklyContractive_def S_tilde).mpr
      ((isOpLipschitz_def 1 S_tilde).mpr ⟨zero_le_one, fun y₁ y₂ ↦ ?_⟩)
    rw [one_mul]
    have hsub : S_tilde y₁ - S_tilde y₂ =
        scaleVec η (S (unscaleVec η y₁) - S (unscaleVec η y₂)) :=
      (scaleVec_sub η _ _).symm
    rw [hsub]
    change ‖scaleVec η (S (unscaleVec η y₁) - S (unscaleVec η y₂))‖ ≤ ‖y₁ - y₂‖
    rw [← weightedInfNorm_eq_norm_scaleVec]
    have h1 := hS_lip' (unscaleVec η y₁) (unscaleVec η y₂)
    rw [one_mul] at h1
    have h2 : Matrix.weightedInfNorm η (unscaleVec η y₁ - unscaleVec η y₂) = ‖y₁ - y₂‖ := by
      rw [weightedInfNorm_eq_norm_scaleVec, scaleVec_sub, scaleVec_unscaleVec hη,
        scaleVec_unscaleVec hη]
    rwa [h2] at h1
  have hS_fix : (Function.fixedPoints S).Nonempty := by
    rwa [fixedPoints_krasnoselskiiAvg (one_div_pos.mpr hb1).ne' T]
  have hS_tilde_fix : (Function.fixedPoints S_tilde).Nonempty := by
    obtain ⟨p, hp⟩ := hS_fix
    refine ⟨scaleVec η p, ?_⟩
    rw [Function.mem_fixedPoints_iff] at hp ⊢
    dsimp only [S_tilde]
    rw [unscaleVec_scaleVec hη, hp]
  set α : ℝ := θ * (b + 1)
  have hα : α ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨mul_pos hθ.1 hb1, (lt_div_iff₀ hb1).mp hθ.2⟩
  obtain ⟨yBar, hyBar, h_tendsto_y⟩ :=
    tendsto_krasnoselskiiAvg_iterate_of_isOpWeaklyContractive hS_tilde_lip hS_tilde_fix hα
      (scaleVec η x₀)
  refine ⟨unscaleVec η yBar, ?_, ?_⟩
  · have hS_yBar : S (unscaleVec η yBar) = unscaleVec η yBar := by
      have h1 := congr_arg (unscaleVec η) (Function.mem_fixedPoints_iff.mp hyBar)
      dsimp only [S_tilde] at h1
      rwa [unscaleVec_scaleVec hη] at h1
    have hmem : unscaleVec η yBar ∈ Function.fixedPoints S := hS_yBar
    rwa [fixedPoints_krasnoselskiiAvg (one_div_pos.mpr hb1).ne' T] at hmem
  · have h_conj : krasnoselskiiAvg α S_tilde =
        fun y ↦ scaleVec η (krasnoselskiiAvg α S (unscaleVec η y)) :=
      funext fun y ↦ (scaleVec_krasnoselskiiAvg hη α S y).symm
    have h_iter : ∀ k, (krasnoselskiiAvg α S_tilde)^[k] (scaleVec η x₀) =
        scaleVec η ((krasnoselskiiAvg θ T)^[k] x₀) := by
      intro k
      rw [h_conj, iterate_conj_scaleVec hη, ← krasnoselskiiAvg_eq_krasnoselskiiAvg_div hb1.ne' T]
    simp_rw [h_iter] at h_tendsto_y
    have h_unscale := (continuous_unscaleVec η).continuousAt.tendsto.comp h_tendsto_y
    simpa only [Function.comp_def, unscaleVec_scaleVec hη] using h_unscale

/-- **Theorem 4(b)**: if $\mathsf{T} : \mathbb{R}^n \to \mathbb{R}^n$
is $(b, c)$-enriched weakly contractive with respect to `Matrix.weightedInfNorm η`
($\boldsymbol{\eta} \in \mathbb{R}^n_+$, $b \ge 0$, $c > 0$), then for every $\theta \in (0,
1/(b + 1)]$, $\mathsf{T}$ admits a unique fixed point $\boldsymbol{x}^\star$ and every
Krasnoselskij trajectory satisfies $\|\boldsymbol{x}(k + 1) - \boldsymbol{x}^\star\|_{\infty,
[\boldsymbol{\eta}]^{-1}} \le (1 - \theta c)\|\boldsymbol{x}(k) -
\boldsymbol{x}^\star\|_{\infty, [\boldsymbol{\eta}]^{-1}}$ and converges to
$\boldsymbol{x}^\star$. -/
theorem thm_nonlin_bene_part_b {n : ℕ} {η : Fin n → ℝ} (hη : IsPositiveVec η) {b c : ℝ}
    {T : (Fin n → ℝ) → (Fin n → ℝ)} (hT : IsWeightedInfEnrichedWeaklyContractive η b c T)
    (hc_pos : 0 < c) {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) (1 / (b + 1))) :
    (∃! xStar : Fin n → ℝ, xStar ∈ Function.fixedPoints T) ∧
      ∀ (xStar : Fin n → ℝ), xStar ∈ Function.fixedPoints T → ∀ (x₀ : Fin n → ℝ),
        (∀ k : ℕ, Matrix.weightedInfNorm η ((krasnoselskiiAvg θ T)^[k + 1] x₀ - xStar) ≤
          (1 - θ * c) * Matrix.weightedInfNorm η ((krasnoselskiiAvg θ T)^[k] x₀ - xStar)) ∧
        Tendsto (fun k ↦ (krasnoselskiiAvg θ T)^[k] x₀) atTop (nhds xStar) := by
  have hT' := (isWeightedInfEnrichedWeaklyContractive_def η b c T).mp hT
  have hb : 0 ≤ b := hT'.1
  have hb1 : 0 < b + 1 := by linarith
  have hS_lip :=
    ((isWeightedInfLipschitz_def η (1 - c / (b + 1)) _).mp
      ((isWeightedInfEnrichedWeaklyContractive_iff_isWeightedInfLipschitz_krasnoselskiiAvg
        η hb hT'.2.1 T).mp hT)).2
  let S : (Fin n → ℝ) → (Fin n → ℝ) := krasnoselskiiAvg (1 / (b + 1)) T
  set α : ℝ := θ * (b + 1)
  have hα_pos : 0 < α := mul_pos hθ.1 hb1
  have hα_le_one : α ≤ 1 := (le_div_iff₀ hb1).mp hθ.2
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα_le_one
  have hθc_pos : 0 < θ * c := mul_pos hθ.1 hc_pos
  have hθc_le_one : θ * c ≤ 1 := by
    calc
      θ * c ≤ (1 / (b + 1)) * (b + 1) :=
        mul_le_mul hθ.2 hT'.2.1.2 hc_pos.le (one_div_nonneg.mpr hb1.le)
      _ = 1 := one_div_mul_cancel hb1.ne'
  have hrate_nonneg : 0 ≤ 1 - θ * c := sub_nonneg.mpr hθc_le_one
  have hrate_lt_one : 1 - θ * c < 1 := sub_lt_self 1 hθc_pos
  have hTθ_lip : IsWeightedInfLipschitz η (1 - θ * c) (krasnoselskiiAvg θ T) := by
    refine (isWeightedInfLipschitz_def η (1 - θ * c) (krasnoselskiiAvg θ T)).mpr
      ⟨hrate_nonneg, fun x y ↦ ?_⟩
    rw [krasnoselskiiAvg_eq_krasnoselskiiAvg_div hb1.ne' T]
    have hdiff : krasnoselskiiAvg α S x - krasnoselskiiAvg α S y =
        (1 - α) • (x - y) + α • (S x - S y) := by
      simp only [krasnoselskiiAvg_apply, smul_sub]; abel
    have hcoeff : (1 - α) + α * (1 - c / (b + 1)) = 1 - θ * c := by
      dsimp [α]; field_simp [hb1.ne']; ring
    calc
      Matrix.weightedInfNorm η (krasnoselskiiAvg α S x - krasnoselskiiAvg α S y)
        ≤ Matrix.weightedInfNorm η ((1 - α) • (x - y)) +
            Matrix.weightedInfNorm η (α • (S x - S y)) :=
          hdiff ▸ Matrix.weightedInfNorm_add_le η _ _
      _ = (1 - α) * Matrix.weightedInfNorm η (x - y) +
            α * Matrix.weightedInfNorm η (S x - S y) := by
          rw [Matrix.weightedInfNorm_smul, Matrix.weightedInfNorm_smul,
            abs_of_nonneg h1α, abs_of_pos hα_pos]
      _ ≤ (1 - α) * Matrix.weightedInfNorm η (x - y) +
            α * ((1 - c / (b + 1)) * Matrix.weightedInfNorm η (x - y)) := by
          gcongr; exact hS_lip x y
      _ = (1 - θ * c) * Matrix.weightedInfNorm η (x - y) := by rw [← hcoeff]; ring
  have hTθ_lip' := ((isWeightedInfLipschitz_def η (1 - θ * c) (krasnoselskiiAvg θ T)).mp hTθ_lip).2
  let K : ℝ≥0 := ⟨1 - θ * c, hrate_nonneg⟩
  let F_tilde : (Fin n → ℝ) → (Fin n → ℝ) :=
    fun y ↦ scaleVec η (krasnoselskiiAvg θ T (unscaleVec η y))
  have hF_contr : ContractingWith K F_tilde := by
    refine ⟨hrate_lt_one, LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : F_tilde y₁ - F_tilde y₂ =
        scaleVec η
          (krasnoselskiiAvg θ T (unscaleVec η y₁) - krasnoselskiiAvg θ T (unscaleVec η y₂)) :=
      (scaleVec_sub η _ _).symm
    rw [hsub]
    change ‖scaleVec η (krasnoselskiiAvg θ T (unscaleVec η y₁) -
      krasnoselskiiAvg θ T (unscaleVec η y₂))‖ ≤ (1 - θ * c) * ‖y₁ - y₂‖
    rw [← weightedInfNorm_eq_norm_scaleVec]
    have h1 := hTθ_lip' (unscaleVec η y₁) (unscaleVec η y₂)
    have h2 : Matrix.weightedInfNorm η (unscaleVec η y₁ - unscaleVec η y₂) = ‖y₁ - y₂‖ := by
      rw [weightedInfNorm_eq_norm_scaleVec, scaleVec_sub, scaleVec_unscaleVec hη,
        scaleVec_unscaleVec hη]
    rwa [h2] at h1
  obtain ⟨yStar, hyStar_fix, _, _⟩ := hF_contr.exists_fixedPoint 0 (edist_ne_top _ _)
  let xStar0 : Fin n → ℝ := unscaleVec η yStar
  have hxStar0_fix : xStar0 ∈ Function.fixedPoints T := by
    rw [← fixedPoints_krasnoselskiiAvg hθ.1.ne' T, Function.mem_fixedPoints_iff]
    have h1 := congr_arg (unscaleVec η) hyStar_fix
    dsimp only [F_tilde, xStar0] at h1
    rwa [unscaleVec_scaleVec hη] at h1
  have h_unique : ∃! xStar : Fin n → ℝ, xStar ∈ Function.fixedPoints T := by
    refine ⟨xStar0, hxStar0_fix, fun x' hx' ↦ ?_⟩
    have hx'_θ : krasnoselskiiAvg θ T x' = x' := by
      rw [← Function.mem_fixedPoints_iff, fixedPoints_krasnoselskiiAvg hθ.1.ne' T]; exact hx'
    have hxStar_θ : krasnoselskiiAvg θ T xStar0 = xStar0 := by
      rw [← Function.mem_fixedPoints_iff, fixedPoints_krasnoselskiiAvg hθ.1.ne' T]
      exact hxStar0_fix
    have hle : Matrix.weightedInfNorm η (x' - xStar0) ≤
        (1 - θ * c) * Matrix.weightedInfNorm η (x' - xStar0) := by
      have h1 := hTθ_lip' x' xStar0
      rwa [hx'_θ, hxStar_θ] at h1
    have hzero : Matrix.weightedInfNorm η (x' - xStar0) = 0 := by
      have : (θ * c) * Matrix.weightedInfNorm η (x' - xStar0) ≤ 0 := by linarith
      exact le_antisymm (nonpos_of_mul_nonpos_right this hθc_pos)
        (Matrix.weightedInfNorm_nonneg η _)
    exact sub_eq_zero.mp ((Matrix.weightedInfNorm_eq_zero_iff hη.ne_zero).mp hzero)
  refine ⟨h_unique, fun xStar hxStar x₀ ↦ ?_⟩
  have hxStar_θ : krasnoselskiiAvg θ T xStar = xStar := by
    rw [← Function.mem_fixedPoints_iff, fixedPoints_krasnoselskiiAvg hθ.1.ne' T]; exact hxStar
  have hstep : ∀ k : ℕ,
      Matrix.weightedInfNorm η ((krasnoselskiiAvg θ T)^[k + 1] x₀ - xStar) ≤
        (1 - θ * c) * Matrix.weightedInfNorm η ((krasnoselskiiAvg θ T)^[k] x₀ - xStar) := by
    intro k
    conv_lhs => rw [Function.iterate_succ_apply', ← hxStar_θ]
    exact hTθ_lip' ((krasnoselskiiAvg θ T)^[k] x₀) xStar
  refine ⟨hstep, ?_⟩
  have hpow : ∀ k : ℕ, Matrix.weightedInfNorm η ((krasnoselskiiAvg θ T)^[k] x₀ - xStar) ≤
      (1 - θ * c) ^ k * Matrix.weightedInfNorm η (x₀ - xStar) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        Matrix.weightedInfNorm η ((krasnoselskiiAvg θ T)^[k + 1] x₀ - xStar)
          ≤ (1 - θ * c) *
              Matrix.weightedInfNorm η ((krasnoselskiiAvg θ T)^[k] x₀ - xStar) := hstep k
        _ ≤ (1 - θ * c) * ((1 - θ * c) ^ k * Matrix.weightedInfNorm η (x₀ - xStar)) :=
          mul_le_mul_of_nonneg_left ih hrate_nonneg
        _ = (1 - θ * c) ^ (k + 1) * Matrix.weightedInfNorm η (x₀ - xStar) := by
          rw [pow_succ']; ring
  have hnorm_tendsto :
      Tendsto (fun k ↦ Matrix.weightedInfNorm η ((krasnoselskiiAvg θ T)^[k] x₀ - xStar))
        atTop (nhds 0) := by
    refine squeeze_zero (fun k ↦ Matrix.weightedInfNorm_nonneg η _) hpow ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hrate_nonneg hrate_lt_one).mul_const
      (Matrix.weightedInfNorm η (x₀ - xStar))
  have hscale_tendsto : Tendsto (fun k ↦ scaleVec η ((krasnoselskiiAvg θ T)^[k] x₀))
      atTop (nhds (scaleVec η xStar)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp_rw [← scaleVec_sub, ← weightedInfNorm_eq_norm_scaleVec]
    exact hnorm_tendsto
  have h_unscale := (continuous_unscaleVec η).continuousAt.tendsto.comp hscale_tendsto
  simpa only [Function.comp_def, unscaleVec_scaleVec hη] using h_unscale

/-- Joint `Fin 2` non-vacuity check for `thm_nonlin_bene_part_a` with $b = 1 > 0$ on a non-weakly
contractive coupled linear operator with fixed point $\boldsymbol{0}$. -/
theorem thm_nonlin_bene_part_a_nonvacuous_fin_two :
    let η : Fin 2 → ℝ := ![2, 2]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 2], ![0, 1]]
    let T : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ A *ᵥ x
    IsPositiveVec η ∧ IsWeightedInfEnrichedWeaklyContractive η 1 0 T ∧
      (Function.fixedPoints T).Nonempty ∧
      ¬ IsWeightedInfWeaklyContractive η T ∧
      ∀ (x₀ : Fin 2 → ℝ), ∃ xBar ∈ Function.fixedPoints T,
        Tendsto (fun k ↦ (krasnoselskiiAvg (1 / 4) T)^[k] x₀) atTop (nhds xBar) := by
  intro η A T
  have hη : IsPositiveVec η := isPositiveVec_iff.mpr fun i ↦ by fin_cases i <;> norm_num [η]
  have hT : IsWeightedInfEnrichedWeaklyContractive η 1 0 T := by
    refine (isWeightedInfEnrichedWeaklyContractive_def η 1 0 T).mpr
      ⟨by norm_num, ⟨le_refl 0, by norm_num⟩, fun x y ↦ ?_⟩
    rw [weightedInfNorm_le_iff_mul hη (mul_nonneg (by norm_num)
      (Matrix.weightedInfNorm_nonneg η (x - y)))]
    intro i
    have hx0 := Matrix.abs_le_weightedInfNorm_mul hη.pos (x - y) 0
    have hx1 := Matrix.abs_le_weightedInfNorm_mul hη.pos (x - y) 1
    rw [Pi.sub_apply] at hx0 hx1
    fin_cases i
    · have h_lhs : 1 * (x 0 - y 0) + (T x 0 - T y 0) = 2 * (x 1 - y 1) := by
        simp only [T, Matrix.mulVec, dotProduct, Fin.sum_univ_two, A, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      change |1 * (x 0 - y 0) + (T x 0 - T y 0)| ≤
        (1 - 0 + 1) * Matrix.weightedInfNorm η (x - y) * η 0
      rw [h_lhs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hη0 : η 0 = 2 := rfl
      have hη1 : η 1 = 2 := rfl
      rw [hη1] at hx1
      rw [hη0]
      linarith
    · have h_lhs : 1 * (x 1 - y 1) + (T x 1 - T y 1) = 2 * (x 1 - y 1) := by
        simp only [T, Matrix.mulVec, dotProduct, Fin.sum_univ_two, A, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      change |1 * (x 1 - y 1) + (T x 1 - T y 1)| ≤
        (1 - 0 + 1) * Matrix.weightedInfNorm η (x - y) * η 1
      rw [h_lhs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hη1 : η 1 = 2 := rfl
      rw [hη1] at hx1 ⊢
      linarith
  have hfix : (Function.fixedPoints T).Nonempty :=
    ⟨0, by simp [Function.IsFixedPt, T]⟩
  have hNotWeak : ¬ IsWeightedInfWeaklyContractive η T := by
    intro hW
    let v : Fin 2 → ℝ := ![0, 2]
    have h1 := ((isWeightedInfLipschitz_def η 1 T).mp
      ((isWeightedInfWeaklyContractive_def η T).mp hW)).2 v 0
    have hn1 : Matrix.weightedInfNorm η (v - (0 : Fin 2 → ℝ)) = 1 := by
      apply le_antisymm
      · rw [weightedInfNorm_le_iff_mul hη zero_le_one]
        intro i; fin_cases i <;> norm_num [v, η]
      · have h := Matrix.abs_div_le_weightedInfNorm η (v - (0 : Fin 2 → ℝ)) 1
        have h_val : |(v - (0 : Fin 2 → ℝ)) 1 / η 1| = 1 := by norm_num [v, η]
        linarith
    have h0 := Matrix.abs_le_weightedInfNorm_mul hη.pos (T v - T 0) 0
    have hT0 : (T v - T 0) 0 = 4 := by
      simp [T, v, dotProduct, Fin.sum_univ_two, A]
      norm_num
    rw [hT0] at h0
    have hη0 : η 0 = 2 := rfl
    rw [hη0] at h0
    have habs4 : |(4 : ℝ)| = 4 := by norm_num
    rw [habs4] at h0
    linarith [h1, hn1]
  refine ⟨hη, hT, hfix, hNotWeak, fun x₀ ↦ ?_⟩
  exact thm_nonlin_bene_part_a hη hT hfix ⟨by norm_num, by norm_num⟩ x₀

/-- Joint `Fin 2` non-vacuity check for `thm_nonlin_bene_part_b` with $b = 1 > 0$, $c = 1 > 0$ on
a non-weakly-contractive operator. -/
theorem thm_nonlin_bene_part_b_nonvacuous_fin_two :
    let η : Fin 2 → ℝ := ![1, 2]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-3 / 2, 1 / 4], ![1, -3 / 2]]
    let T : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ A *ᵥ x
    IsPositiveVec η ∧ IsWeightedInfEnrichedWeaklyContractive η 1 1 T ∧
      ¬ IsWeightedInfWeaklyContractive η T ∧
      (∃! xStar : Fin 2 → ℝ, xStar ∈ Function.fixedPoints T) := by
  intro η A T
  have hη : IsPositiveVec η := isPositiveVec_iff.mpr fun i ↦ by fin_cases i <;> norm_num [η]
  have hT : IsWeightedInfEnrichedWeaklyContractive η 1 1 T := by
    refine (isWeightedInfEnrichedWeaklyContractive_def η 1 1 T).mpr
      ⟨by norm_num, ⟨by norm_num, by norm_num⟩, fun x y ↦ ?_⟩
    rw [weightedInfNorm_le_iff_mul hη (mul_nonneg (by norm_num)
      (Matrix.weightedInfNorm_nonneg η (x - y)))]
    intro i
    have hx0 := Matrix.abs_le_weightedInfNorm_mul hη.pos (x - y) 0
    have hx1 := Matrix.abs_le_weightedInfNorm_mul hη.pos (x - y) 1
    rw [Pi.sub_apply] at hx0 hx1
    have hη0 : η 0 = 1 := rfl
    have hη1 : η 1 = 2 := rfl
    rw [hη0] at hx0
    rw [hη1] at hx1
    fin_cases i
    · have h_lhs : 1 * (x 0 - y 0) + (T x 0 - T y 0) =
          (-1 / 2) * (x 0 - y 0) + (1 / 4) * (x 1 - y 1) := by
        simp only [T, Matrix.mulVec, dotProduct, Fin.sum_univ_two, A, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      change |1 * (x 0 - y 0) + (T x 0 - T y 0)| ≤
        (1 - 1 + 1) * Matrix.weightedInfNorm η (x - y) * η 0
      rw [h_lhs, hη0]
      calc
        |(-1 / 2) * (x 0 - y 0) + (1 / 4) * (x 1 - y 1)|
          ≤ |(-1 / 2) * (x 0 - y 0)| + |(1 / 4) * (x 1 - y 1)| := abs_add_le _ _
        _ = (1 / 2) * |x 0 - y 0| + (1 / 4) * |x 1 - y 1| := by
            rw [abs_mul, abs_mul]; norm_num
        _ ≤ (1 - 1 + 1) * Matrix.weightedInfNorm η (x - y) * 1 := by linarith
    · have h_lhs : 1 * (x 1 - y 1) + (T x 1 - T y 1) =
          (x 0 - y 0) + (-1 / 2) * (x 1 - y 1) := by
        simp only [T, Matrix.mulVec, dotProduct, Fin.sum_univ_two, A, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      change |1 * (x 1 - y 1) + (T x 1 - T y 1)| ≤
        (1 - 1 + 1) * Matrix.weightedInfNorm η (x - y) * η 1
      rw [h_lhs, hη1]
      calc
        |(x 0 - y 0) + (-1 / 2) * (x 1 - y 1)|
          ≤ |x 0 - y 0| + |(-1 / 2) * (x 1 - y 1)| := abs_add_le _ _
        _ = |x 0 - y 0| + (1 / 2) * |x 1 - y 1| := by rw [abs_mul]; norm_num
        _ ≤ (1 - 1 + 1) * Matrix.weightedInfNorm η (x - y) * 2 := by linarith
  have hNotWeak : ¬ IsWeightedInfWeaklyContractive η T := by
    intro hW
    let v : Fin 2 → ℝ := ![-1, 2]
    have h1 := ((isWeightedInfLipschitz_def η 1 T).mp
      ((isWeightedInfWeaklyContractive_def η T).mp hW)).2 v 0
    have hn1 : Matrix.weightedInfNorm η (v - (0 : Fin 2 → ℝ)) = 1 := by
      apply le_antisymm
      · rw [weightedInfNorm_le_iff_mul hη zero_le_one]
        intro i; fin_cases i <;> norm_num [v, η]
      · have h := Matrix.abs_div_le_weightedInfNorm η (v - (0 : Fin 2 → ℝ)) 0
        have h_val : |(v - (0 : Fin 2 → ℝ)) 0 / η 0| = 1 := by norm_num [v, η]
        linarith
    have h0 := Matrix.abs_le_weightedInfNorm_mul hη.pos (T v - T 0) 0
    have hT0 : (T v - T 0) 0 = 2 := by
      simp [T, v, dotProduct, Fin.sum_univ_two, A]; norm_num
    rw [hT0] at h0
    have hη0 : η 0 = 1 := rfl
    rw [hη0] at h0
    have habs2 : |(2 : ℝ)| = 2 := by norm_num
    rw [habs2] at h0
    linarith [h1, hn1]
  refine ⟨hη, hT, hNotWeak, ?_⟩
  exact (thm_nonlin_bene_part_b hη hT (by norm_num) (θ := 1 / 2)
    ⟨by norm_num, by norm_num⟩).1

end Papers.arxiv_2506_17990
