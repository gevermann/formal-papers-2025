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
public import Papers.arxiv_2506_16291.Cylinders
public import Papers.arxiv_2506_16291.Defs
public import Papers.arxiv_2506_16291.GeometricPressure

import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Sion

/-!
# Finite-Scale Boltzmann Distribution and Minimax Cylinder Block Extraction

Finite-scale variational principle, Sion minimax saddle-point extraction, and Chebyshev typical-set
concentration for Markov-Rényi maps with tempered distortion (`arXiv:2506.16291v1`,
Theorem 1.5).

## Main declarations

* `MarkovRenyiMap.exists_good_cylinder_block`: extracts a finite family `B` of order-`L` cylinders
  (`L ≥ max N₀ 1`, `B.card ≥ 2`) whose logarithmic diameters are uniformly within `ε` of `α` and
  whose cardinality satisfies `log B.card ≥ (s * α + η / 2) * L`.
-/

@[expose] public section

namespace Papers.arxiv_2506_16291.MarkovRenyiMap

open Set Filter Topology
open scoped ENNReal

/-! ### Section 1: Uniform exponential diameter-sum bound and Gibbs entropy inequality -/

private lemma summable_pnat_rpow_inv {p : ℝ} (hp : 1 < p) :
    Summable fun k : ℕ+ ↦ ((k : ℕ) : ℝ) ^ (-p) :=
  ((Real.summable_nat_rpow_inv.mpr hp).comp_injective PNat.coe_injective).congr fun _ ↦
    (Real.rpow_neg (Nat.cast_nonneg _) p).symm

private lemma tsum_fin_pnat_prod_rpow_ennreal_eq (n : ℕ) (p : ℝ) :
    (∑' w : Fin n → ℕ+, ENNReal.ofReal ((∏ j : Fin n, ((w j : ℕ) : ℝ)) ^ (-p))) =
      (∑' k : ℕ+, ENNReal.ofReal (((k : ℕ) : ℝ) ^ (-p))) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e : (Fin n → ℕ+) × ℕ+ ≃ (Fin (n + 1) → ℕ+) :=
      { toFun := fun q ↦ Fin.snoc q.1 q.2, invFun := fun w ↦ (Fin.init w, w (Fin.last n)),
        left_inv := fun ⟨_, _⟩ ↦ Prod.ext (by simp) (by simp),
        right_inv := fun w ↦ Fin.snoc_init_self w }
    rw [← e.tsum_eq, tsum_prod']
    have hterm : ∀ (w : Fin n → ℕ+) (k : ℕ+),
        ENNReal.ofReal ((∏ j : Fin (n + 1), (((e (w, k)) j : ℕ) : ℝ)) ^ (-p)) =
          ENNReal.ofReal ((∏ j : Fin n, ((w j : ℕ) : ℝ)) ^ (-p)) *
            ENNReal.ofReal (((k : ℕ) : ℝ) ^ (-p)) := fun w k ↦ by
      have hP : 0 ≤ ∏ j : Fin n, ((w j : ℕ) : ℝ) :=
        Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
      have hprod : (∏ j : Fin (n + 1), (((e (w, k)) j : ℕ) : ℝ)) =
          (∏ j : Fin n, ((w j : ℕ) : ℝ)) * ((k : ℕ) : ℝ) := by
        rw [Fin.prod_univ_castSucc]; simp [e, Fin.snoc_castSucc, Fin.snoc_last]
      rw [hprod, Real.mul_rpow hP (Nat.cast_nonneg _), ENNReal.ofReal_mul (Real.rpow_nonneg hP _)]
    simp_rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ih, pow_succ]

private lemma exists_diam_rpow_tsum_le (M : MarkovRenyiMap) :
    ∃ (t₁ A : ℝ), 0 < t₁ ∧ 1 ≤ A ∧
      ∀ N : ℕ, 1 ≤ N →
        (∑' w : Fin N → ℕ+, ENNReal.ofReal ((Metric.diam (M.cylinder w)) ^ t₁)) ≤
          ENNReal.ofReal (A ^ N) := by
  have hγ_pos : 0 < M.γ := zero_lt_one.trans M.hγ
  have hC_pos : 0 < M.C := zero_lt_one.trans M.hC
  set t₁ : ℝ := (1 / M.γ + 1) / 2
  have ht₁_pos : 0 < t₁ := by positivity
  have ht₁γ_gt1 : 1 < t₁ * M.γ := by
    have h1 : (1 / M.γ) * M.γ = 1 := one_div_mul_cancel hγ_pos.ne'
    dsimp only [t₁]; linarith [M.hγ]
  set S₁ : ℝ := ∑' k : ℕ+, ((k : ℕ) : ℝ) ^ (-(t₁ * M.γ))
  have hS₁_nn : 0 ≤ S₁ := tsum_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  set A : ℝ := max 1 (M.C ^ t₁ * S₁)
  refine ⟨t₁, A, ht₁_pos, le_max_left _ _, fun N hN ↦ ?_⟩
  have hterm : ∀ w : Fin N → ℕ+,
      ENNReal.ofReal ((Metric.diam (M.cylinder w)) ^ t₁) ≤
        ENNReal.ofReal ((M.C ^ t₁) ^ N) *
          ENNReal.ofReal ((∏ j : Fin N, ((w j : ℕ) : ℝ)) ^ (-(t₁ * M.γ))) := fun w ↦ by
    have hP_pos : 0 < ∏ j : Fin N, ((w j : ℕ) : ℝ) :=
      Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (w j).pos
    have h1 := Real.rpow_le_rpow (M.diam_cylinder_pos hN w).le
      (M.cylinder_diam_bounds hN w).2 ht₁_pos.le
    rw [Real.div_rpow (pow_pos hC_pos N).le (Real.rpow_nonneg hP_pos.le _),
      ← Real.rpow_natCast M.C N, ← Real.rpow_mul hC_pos.le, mul_comm (N : ℝ) t₁,
      Real.rpow_mul hC_pos.le, Real.rpow_natCast, ← Real.rpow_mul hP_pos.le, div_eq_mul_inv,
      ← Real.rpow_neg hP_pos.le, mul_comm M.γ t₁] at h1
    rw [← ENNReal.ofReal_mul (pow_pos (Real.rpow_pos_of_pos hC_pos t₁) N).le]
    exact ENNReal.ofReal_le_ofReal h1
  calc ∑' w : Fin N → ℕ+, ENNReal.ofReal ((Metric.diam (M.cylinder w)) ^ t₁)
      ≤ ∑' w : Fin N → ℕ+, ENNReal.ofReal ((M.C ^ t₁) ^ N) *
          ENNReal.ofReal ((∏ j : Fin N, ((w j : ℕ) : ℝ)) ^ (-(t₁ * M.γ))) := tsum_le_tsum hterm
    _ = ENNReal.ofReal ((M.C ^ t₁) ^ N) * (ENNReal.ofReal S₁) ^ N := by
        rw [ENNReal.tsum_mul_left, tsum_fin_pnat_prod_rpow_ennreal_eq,
          ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
            (summable_pnat_rpow_inv ht₁γ_gt1)]
    _ = ENNReal.ofReal ((M.C ^ t₁ * S₁) ^ N) := by
        rw [← ENNReal.ofReal_pow hS₁_nn N,
          ← ENNReal.ofReal_mul (pow_pos (Real.rpow_pos_of_pos hC_pos t₁) N).le, ← mul_pow]
    _ ≤ ENNReal.ofReal (A ^ N) :=
        ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
          (mul_nonneg (Real.rpow_pos_of_pos hC_pos t₁).le hS₁_nn) (le_max_right _ _) N)

private lemma gibbs_entropy_le {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (hq : ∀ i, 0 < q i) :
    ∑ i, Real.negMulLog (p i) + ∑ i, p i * Real.log (q i) ≤ Real.log (∑ i, q i) := by
  have hne : (Finset.univ : Finset ι).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0 : (∑ i : ι, p i) = 0 := by simp [hempty]
    linarith
  set Z : ℝ := ∑ i, q i
  have hZ_pos : 0 < Z := Finset.sum_pos (fun i _ ↦ hq i) hne
  have hpoint : ∀ i : ι,
      Real.negMulLog (p i) ≤ -p i * Real.log (q i) + p i * Real.log Z + q i / Z - p i := by
    intro i
    set r : ℝ := q i / Z
    have hr_pos : 0 < r := div_pos (hq i) hZ_pos
    set x : ℝ := p i / r
    have hx_nn : 0 ≤ x := div_nonneg (hp0 i) hr_pos.le
    have hrx : r * x = p i := mul_div_cancel₀ (p i) hr_pos.ne'
    have hmul := Real.negMulLog_mul r x
    rw [hrx] at hmul
    have h1 : x * Real.negMulLog r = -p i * Real.log (q i) + p i * Real.log Z := by
      rw [Real.negMulLog_def]; dsimp only [r]
      rw [Real.log_div (hq i).ne' hZ_pos.ne']
      calc x * (-(q i / Z) * (Real.log (q i) - Real.log Z))
          = -(r * x) * (Real.log (q i) - Real.log Z) := by dsimp only [r]; ring
        _ = -p i * Real.log (q i) + p i * Real.log Z := by rw [hrx]; ring
    have h2 : r * Real.negMulLog x ≤ q i / Z - p i := by
      have hle := mul_le_mul_of_nonneg_left (Real.negMulLog_le_one_sub_self hx_nn) hr_pos.le
      rwa [mul_sub, mul_one, hrx] at hle
    linarith
  have hsum : ∑ i, Real.negMulLog (p i) ≤
      ∑ i, (-p i * Real.log (q i) + p i * Real.log Z + q i / Z - p i) :=
    Finset.sum_le_sum fun i _ ↦ hpoint i
  simp only [neg_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    ← Finset.sum_mul, ← Finset.sum_div, hp1, one_mul] at hsum
  rw [div_self hZ_pos.ne'] at hsum
  linarith

private lemma entropy_le_of_diam_rpow_tsum_le {M : MarkovRenyiMap} {t₁ A : ℝ} (hA : 0 < A)
    (hZ : ∀ N : ℕ, 1 ≤ N →
      (∑' w : Fin N → ℕ+, ENNReal.ofReal ((Metric.diam (M.cylinder w)) ^ t₁)) ≤
        ENNReal.ofReal (A ^ N))
    {N : ℕ} (hN : 1 ≤ N) (W : Finset (Fin N → ℕ+)) {p : ↥W → ℝ}
    (hp0 : ∀ w, 0 ≤ p w) (hp1 : ∑ w, p w = 1) :
    (N : ℝ)⁻¹ * ∑ w, Real.negMulLog (p w) ≤
      Real.log A + t₁ * ((N : ℝ)⁻¹ * ∑ w, p w * (-Real.log (Metric.diam (M.cylinder w.1)))) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let q : ↥W → ℝ := fun w ↦ (Metric.diam (M.cylinder w.1)) ^ t₁
  have hq_pos : ∀ w : ↥W, 0 < q w := fun w ↦ Real.rpow_pos_of_pos (M.diam_cylinder_pos hN w.1) t₁
  have hgibbs := gibbs_entropy_le hp0 hp1 hq_pos
  have hlog_q : ∑ w : ↥W, p w * Real.log (q w) =
      -t₁ * ∑ w : ↥W, p w * (-Real.log (Metric.diam (M.cylinder w.1))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Real.log_rpow (M.diam_cylinder_pos hN w.1)]; ring
  have hne : (Finset.univ : Finset (↥W)).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0 : (∑ w : ↥W, p w) = 0 := by simp [hempty]
    linarith
  have hsum_q_pos : 0 < ∑ w : ↥W, q w := Finset.sum_pos (fun w _ ↦ hq_pos w) hne
  have hsum_q_le : ∑ w : ↥W, q w ≤ A ^ N := by
    rw [← ENNReal.ofReal_le_ofReal_iff (pow_pos hA N).le,
      ENNReal.ofReal_sum_of_nonneg (fun w _ ↦ (hq_pos w).le)]
    dsimp only [q]
    rw [Finset.sum_coe_sort W (fun w ↦ ENNReal.ofReal ((Metric.diam (M.cylinder w)) ^ t₁))]
    exact (sum_le_tsum W).trans (hZ N hN)
  have hlog_sum_le : Real.log (∑ w : ↥W, q w) ≤ (N : ℝ) * Real.log A :=
    (Real.log_le_log hsum_q_pos hsum_q_le).trans_eq (Real.log_pow A N)
  have hH_le : ∑ w : ↥W, Real.negMulLog (p w) ≤
      (N : ℝ) * Real.log A + t₁ * ∑ w : ↥W, p w * (-Real.log (Metric.diam (M.cylinder w.1))) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hH_le (inv_nonneg.mpr hN_pos.le)
  have hcancel : (N : ℝ)⁻¹ * ((N : ℝ) * Real.log A) = Real.log A := by
    rw [← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
  rw [mul_add, hcancel] at hmul
  linarith

/-! ### Section 2: Uniform finite-grid approximation on `[-B, B]` -/

private lemma diam_cylinder_le_one {M : MarkovRenyiMap} {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ+) :
    Metric.diam (M.cylinder w) ≤ 1 := by
  rw [M.diam_cylinder_eq hn w]
  linarith [M.cylLeft_nonneg hn w, M.cylRight_le_one hn w]

private lemma exists_finset_diam_sum_gt {M : MarkovRenyiMap} (htemp : M.HasTemperedDistortion)
    {α s η : ℝ} (hη : 0 < η)
    (hinf : ∀ t : ℝ, ((s * α + 2 * η : ℝ) : EReal) ≤ M.geometricPressure t + ((t * α : ℝ) : EReal))
    (t : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∃ F : Finset (Fin N → ℕ+), F.Nonempty ∧
      (s - t) * α + (3 / 2) * η <
        (N : ℝ)⁻¹ * Real.log (∑ w ∈ F, (Metric.diam (M.cylinder w)) ^ t) := by
  set c : ℝ := (s - t) * α + (3 / 2) * η
  have hlt_P : (c : EReal) < M.geometricPressure t := by
    have hnbot := M.geometricPressure_ne_bot t
    have hinf_t := hinf t
    induction hP : M.geometricPressure t using EReal.rec with
    | bot => exact absurd hP hnbot
    | top => exact EReal.coe_lt_top c
    | coe r =>
      rw [hP, ← EReal.coe_add, EReal.coe_le_coe_iff] at hinf_t
      rw [EReal.coe_lt_coe_iff]; dsimp only [c]; linarith
  have hev := (M.tendsto_diam_partitionSum_log_div htemp t).eventually (lt_mem_nhds hlt_P)
  filter_upwards [hev, eventually_ge_atTop 1] with N hN_lt hN_ge
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_ge
  set Z : ℝ≥0∞ := ∑' w : Fin N → ℕ+, ENNReal.ofReal ((Metric.diam (M.cylinder w)) ^ t)
  have hlt_Z : ENNReal.ofReal (Real.exp ((N : ℝ) * c)) < Z := by
    by_contra hle; push Not at hle
    have hlog := ENNReal.log_le_log hle
    rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp] at hlog
    have hdiv := EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr hN_pos.le) hlog
    rw [← EReal.coe_div, mul_div_cancel_left₀ c hN_pos.ne'] at hdiv
    exact hN_lt.not_ge hdiv
  dsimp only [Z] at hlt_Z
  rw [tsum_eq_iSup_sum] at hlt_Z
  obtain ⟨F, hF_lt⟩ := lt_iSup_iff.mp hlt_Z
  have hF_ne : F.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    simp [hempty] at hF_lt
  have hsum_pos : 0 < ∑ w ∈ F, (Metric.diam (M.cylinder w)) ^ t :=
    Finset.sum_pos (fun w _ ↦ Real.rpow_pos_of_pos (M.diam_cylinder_pos hN_ge w) t) hF_ne
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Real.rpow_nonneg Metric.diam_nonneg _),
    ENNReal.ofReal_lt_ofReal_iff hsum_pos] at hF_lt
  have hlog_lt : (N : ℝ) * c < Real.log (∑ w ∈ F, (Metric.diam (M.cylinder w)) ^ t) := by
    calc (N : ℝ) * c = Real.log (Real.exp ((N : ℝ) * c)) := (Real.log_exp _).symm
      _ < Real.log (∑ w ∈ F, (Metric.diam (M.cylinder w)) ^ t) :=
        Real.log_lt_log (Real.exp_pos _) hF_lt
  refine ⟨F, hF_ne, ?_⟩
  rw [lt_inv_mul_iff₀ hN_pos]; linarith

private lemma exists_uniform_finset_on_Icc (M : MarkovRenyiMap) (htemp : M.HasTemperedDistortion)
    {α s η B : ℝ} (hα : 0 < α) (hη : 0 < η) (hB : 0 < B)
    (hinf : ∀ t : ℝ, ((s * α + 2 * η : ℝ) : EReal) ≤ M.geometricPressure t + ((t * α : ℝ) : EReal))
    (N₁ : ℕ) :
    ∃ (N : ℕ) (W : Finset (Fin N → ℕ+)),
      N₁ ≤ N ∧ 1 ≤ N ∧ W.Nonempty ∧
      ∀ t ∈ Icc (-B) B,
        (s - t) * α + η ≤ (N : ℝ)⁻¹ * Real.log (∑ w ∈ W, (Metric.diam (M.cylinder w)) ^ t) := by
  set δ_grid : ℝ := η / (2 * α)
  have hδ_pos : 0 < δ_grid := div_pos hη (mul_pos two_pos hα)
  set m : ℕ := Nat.ceil (2 * B / δ_grid) + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  set step : ℝ := (2 * B) / (m : ℝ)
  have hstep_pos : 0 < step := div_pos (mul_pos two_pos hB) hm_pos
  have hstep_le : step ≤ δ_grid := by
    have hceil : 2 * B / δ_grid ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    rw [div_le_iff₀ hm_pos]
    calc 2 * B = (2 * B / δ_grid) * δ_grid := (div_mul_cancel₀ _ hδ_pos.ne').symm
      _ ≤ (m : ℝ) * δ_grid := mul_le_mul_of_nonneg_right hceil hδ_pos.le
      _ = δ_grid * (m : ℝ) := mul_comm (m : ℝ) δ_grid
  let tGrid : Fin (m + 1) → ℝ := fun j ↦ -B + (j : ℝ) * step
  have hev_all : ∀ᶠ N : ℕ in atTop, ∀ j : Fin (m + 1),
      ∃ F : Finset (Fin N → ℕ+), F.Nonempty ∧
        (s - tGrid j) * α + (3 / 2) * η <
          (N : ℝ)⁻¹ * Real.log (∑ w ∈ F, (Metric.diam (M.cylinder w)) ^ tGrid j) :=
    eventually_all.mpr fun j ↦ exists_finset_diam_sum_gt htemp hη hinf (tGrid j)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hev_all
  set N : ℕ := max (max N₁ N₂) 1
  have hN₁ : N₁ ≤ N := (le_max_left N₁ N₂).trans (le_max_left _ 1)
  have hN₂_le : N₂ ≤ N := (le_max_right N₁ N₂).trans (le_max_left _ 1)
  have hN_ge1 : 1 ≤ N := le_max_right _ 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_ge1
  choose F hF_ne hF_gt using hN₂ N hN₂_le
  set W : Finset (Fin N → ℕ+) := Finset.univ.biUnion F
  have hW_ne : W.Nonempty := by
    obtain ⟨w₀, hw₀⟩ := hF_ne ⟨0, Nat.succ_pos m⟩
    exact ⟨w₀, Finset.mem_biUnion.mpr ⟨⟨0, Nat.succ_pos m⟩, Finset.mem_univ _, hw₀⟩⟩
  refine ⟨N, W, hN₁, hN_ge1, hW_ne, fun t ht ↦ ?_⟩
  set x : ℝ := (t + B) / step
  have hx_nn : 0 ≤ x := div_nonneg (by linarith [ht.1]) hstep_pos.le
  set k : ℕ := Nat.ceil x
  have hk_le_m : k ≤ m := by
    refine Nat.ceil_le.mpr ?_
    calc x = (t + B) / ((2 * B) / (m : ℝ)) := rfl
      _ ≤ (2 * B) / ((2 * B) / (m : ℝ)) :=
        div_le_div_of_nonneg_right (by linarith [ht.2]) hstep_pos.le
      _ = (m : ℝ) := by field_simp
  let j : Fin (m + 1) := ⟨k, Nat.lt_succ_of_le hk_le_m⟩
  have ht_le : t ≤ tGrid j := by
    have hmul := mul_le_mul_of_nonneg_right (Nat.le_ceil x) hstep_pos.le
    rw [div_mul_cancel₀ _ hstep_pos.ne'] at hmul
    dsimp only [tGrid, j]; linarith
  have ht_diff : tGrid j - t ≤ δ_grid := by
    have hmul := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one hx_nn) hstep_pos
    rw [add_mul, one_mul, div_mul_cancel₀ _ hstep_pos.ne'] at hmul
    dsimp only [tGrid, j]; linarith
  have hsum_Fj_pos : 0 < ∑ w ∈ F j, (Metric.diam (M.cylinder w)) ^ tGrid j :=
    Finset.sum_pos (fun w _ ↦ Real.rpow_pos_of_pos (M.diam_cylinder_pos hN_ge1 w) (tGrid j))
      (hF_ne j)
  have hsum_le : ∑ w ∈ F j, (Metric.diam (M.cylinder w)) ^ tGrid j ≤
      ∑ w ∈ W, (Metric.diam (M.cylinder w)) ^ t := by
    calc ∑ w ∈ F j, (Metric.diam (M.cylinder w)) ^ tGrid j
        ≤ ∑ w ∈ W, (Metric.diam (M.cylinder w)) ^ tGrid j :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_biUnion_of_mem F (Finset.mem_univ j))
            fun w _ _ ↦ Real.rpow_nonneg Metric.diam_nonneg _
      _ ≤ ∑ w ∈ W, (Metric.diam (M.cylinder w)) ^ t :=
          Finset.sum_le_sum fun w _ ↦ Real.rpow_le_rpow_of_exponent_ge
            (M.diam_cylinder_pos hN_ge1 w) (diam_cylinder_le_one hN_ge1 w) ht_le
  have hlog_le : (N : ℝ)⁻¹ * Real.log (∑ w ∈ F j, (Metric.diam (M.cylinder w)) ^ tGrid j) ≤
      (N : ℝ)⁻¹ * Real.log (∑ w ∈ W, (Metric.diam (M.cylinder w)) ^ t) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log hsum_Fj_pos hsum_le) (inv_nonneg.mpr hN_pos.le)
  have hlin : (s - t) * α + η ≤ (s - tGrid j) * α + (3 / 2) * η := by
    have hmul : (tGrid j - t) * α ≤ δ_grid * α := mul_le_mul_of_nonneg_right ht_diff hα.le
    have hδα : δ_grid * α = η / 2 := by dsimp only [δ_grid]; field_simp
    linarith
  linarith [hF_gt j]

/-! ### Section 3: Minimax saddle point extraction -/

private lemma exists_saddle_prob (M : MarkovRenyiMap) {N : ℕ} (hN : 1 ≤ N)
    {W : Finset (Fin N → ℕ+)} (hW : W.Nonempty) {α s η B : ℝ} (hB : 0 < B)
    (hW_grid : ∀ t ∈ Icc (-B) B,
      (s - t) * α + η ≤ (N : ℝ)⁻¹ * Real.log (∑ w ∈ W, (Metric.diam (M.cylinder w)) ^ t)) :
    ∃ p : ↥W → ℝ, (∀ w, 0 ≤ p w) ∧ (∑ w, p w = 1) ∧
      ∀ t ∈ Icc (-B) B,
        η ≤ (N : ℝ)⁻¹ * (∑ w, Real.negMulLog (p w)) - s * α -
          t * (∑ w, p w * ((-Real.log (Metric.diam (M.cylinder w.1))) / (N : ℝ) - α)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let X : Set ℝ := Icc (-B) B
  have ne_X : X.Nonempty := ⟨0, by linarith, by linarith⟩
  have cX : Convex ℝ X := convex_Icc (-B) B
  have kX : IsCompact X := isCompact_Icc
  let Y : Set (↥W → ℝ) := {p | (∀ w, 0 ≤ p w) ∧ ∑ w, p w = 1}
  have ne_Y : Y.Nonempty := by
    obtain ⟨w₀, hw₀⟩ := hW
    let w₀' : ↥W := ⟨w₀, hw₀⟩
    refine ⟨fun w ↦ if w = w₀' then 1 else 0, fun w ↦ ?_, by simp⟩
    dsimp only; split_ifs <;> norm_num
  have cY : Convex ℝ Y := by
    intro p hp q hq a b ha hb hab
    refine ⟨fun w ↦ add_nonneg (mul_nonneg ha (hp.1 w)) (mul_nonneg hb (hq.1 w)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hp.2, hq.2, mul_one, hab]
  have kY : IsCompact Y := by
    have hclosed : IsClosed Y := by
      have h1 : Y = (⋂ w : ↥W, {p : ↥W → ℝ | 0 ≤ p w}) ∩ {p : ↥W → ℝ | ∑ w, p w = 1} := by
        ext p; simp [Y]
      rw [h1]
      exact (isClosed_iInter fun w ↦ isClosed_le continuous_const (continuous_apply w)).inter
        (isClosed_eq (by fun_prop : Continuous fun p : ↥W → ℝ ↦ ∑ w, p w) continuous_const)
    have hsub : Y ⊆ Set.pi Set.univ (fun _ : ↥W ↦ Icc (0 : ℝ) 1) := fun p hp w _ ↦
      ⟨hp.1 w, hp.2 ▸ Finset.single_le_sum (fun u _ ↦ hp.1 u) (Finset.mem_univ w)⟩
    exact IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ ↦ isCompact_Icc) hclosed hsub
  let c : ↥W → ℝ := fun w ↦ (-Real.log (Metric.diam (M.cylinder w.1))) / (N : ℝ) - α
  let g : ℝ → (↥W → ℝ) → ℝ := fun t p ↦
    (N : ℝ)⁻¹ * (∑ w : ↥W, Real.negMulLog (p w)) - s * α - t * (∑ w : ↥W, p w * c w)
  have hfy : ∀ p ∈ Y, LowerSemicontinuousOn (fun t ↦ g t p) X := fun p _ ↦
    (by fun_prop : Continuous fun t ↦ g t p).continuousOn.lowerSemicontinuousOn
  have hfy' : ∀ p ∈ Y, QuasiconvexOn ℝ X (fun t ↦ g t p) := by
    intro p _
    refine ConvexOn.quasiconvexOn ⟨cX, fun t₁ _ t₂ _ a b _ _ hab ↦ ?_⟩
    simp only [g, smul_eq_mul]
    set C₀ : ℝ := (N : ℝ)⁻¹ * (∑ w : ↥W, Real.negMulLog (p w)) - s * α
    set L₀ : ℝ := ∑ w : ↥W, p w * c w
    calc C₀ - (a * t₁ + b * t₂) * L₀
        = (a + b) * C₀ - (a * t₁ + b * t₂) * L₀ := by rw [hab, one_mul]
      _ ≤ a * (C₀ - t₁ * L₀) + b * (C₀ - t₂ * L₀) := by linarith
  have hfx : ∀ t ∈ X, UpperSemicontinuousOn (fun p ↦ g t p) Y := fun t _ ↦
    (by fun_prop : Continuous fun p ↦ g t p).continuousOn.upperSemicontinuousOn
  have hfx' : ∀ t ∈ X, QuasiconcaveOn ℝ Y (fun p ↦ g t p) := by
    intro t _
    refine ConcaveOn.quasiconcaveOn ⟨cY, fun p hp q hq a b ha hb hab ↦ ?_⟩
    simp only [g, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hconc_sum : a * (∑ w : ↥W, Real.negMulLog (p w)) +
        b * (∑ w : ↥W, Real.negMulLog (q w)) ≤
        ∑ w : ↥W, Real.negMulLog (a * p w + b * q w) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun w _ ↦
        Real.concaveOn_negMulLog.2 (hp.1 w) (hq.1 w) ha hb hab
    have hconc_scaled :
        a * ((N : ℝ)⁻¹ * ∑ w : ↥W, Real.negMulLog (p w)) +
          b * ((N : ℝ)⁻¹ * ∑ w : ↥W, Real.negMulLog (q w)) ≤
          (N : ℝ)⁻¹ * ∑ w : ↥W, Real.negMulLog (a * p w + b * q w) := by
      have hmul := mul_le_mul_of_nonneg_left hconc_sum (inv_nonneg.mpr hN_pos.le)
      linarith
    have hlin : a * (∑ w : ↥W, p w * c w) + b * (∑ w : ↥W, q w * c w) =
        ∑ w : ↥W, (a * p w + b * q w) * c w := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ by ring
    have hs_eq : a * (s * α) + b * (s * α) = s * α := by rw [← add_mul, hab, one_mul]
    calc a * ((N : ℝ)⁻¹ * ∑ w : ↥W, Real.negMulLog (p w) - s * α - t * ∑ w : ↥W, p w * c w) +
          b * ((N : ℝ)⁻¹ * ∑ w : ↥W, Real.negMulLog (q w) - s * α - t * ∑ w : ↥W, q w * c w)
        = (a * ((N : ℝ)⁻¹ * ∑ w : ↥W, Real.negMulLog (p w)) +
            b * ((N : ℝ)⁻¹ * ∑ w : ↥W, Real.negMulLog (q w))) -
            (a * (s * α) + b * (s * α)) -
            t * (a * (∑ w : ↥W, p w * c w) + b * (∑ w : ↥W, q w * c w)) := by ring
      _ ≤ (N : ℝ)⁻¹ * ∑ w : ↥W, Real.negMulLog (a * p w + b * q w) - s * α -
            t * ∑ w : ↥W, (a * p w + b * q w) * c w := by
          rw [hlin, hs_eq]; linarith
  obtain ⟨t_star, ht_star, p_star, hp_star, hsaddle⟩ :=
    Sion.exists_isSaddlePointOn ne_X cX kX hfy hfy' cY ne_Y kY hfx hfx'
  obtain ⟨w₀, hw₀⟩ := hW
  set u : ↥W → ℝ := fun w ↦ (Metric.diam (M.cylinder w.1)) ^ t_star
  have hu_pos : ∀ w : ↥W, 0 < u w := fun w ↦
    Real.rpow_pos_of_pos (M.diam_cylinder_pos hN w.1) t_star
  set Z : ℝ := ∑ w : ↥W, u w
  have hZ_pos : 0 < Z :=
    Finset.sum_pos (fun w _ ↦ hu_pos w) ⟨⟨w₀, hw₀⟩, Finset.mem_univ _⟩
  let p_boltz : ↥W → ℝ := fun w ↦ u w / Z
  have hp_boltz_mem : p_boltz ∈ Y :=
    ⟨fun w ↦ div_nonneg (hu_pos w).le hZ_pos.le, by
      dsimp only [p_boltz]
      rw [← Finset.sum_div, show ∑ w : ↥W, u w = Z from rfl, div_self hZ_pos.ne']⟩
  have hg_boltz : g t_star p_boltz = (N : ℝ)⁻¹ * Real.log Z - (s - t_star) * α := by
    have hH : ∑ w : ↥W, Real.negMulLog (p_boltz w) =
        t_star * (∑ w : ↥W, p_boltz w * (-Real.log (Metric.diam (M.cylinder w.1)))) +
          Real.log Z := by
      have hterm : ∀ w : ↥W, Real.negMulLog (p_boltz w) =
          t_star * (p_boltz w * (-Real.log (Metric.diam (M.cylinder w.1)))) +
            p_boltz w * Real.log Z := fun w ↦ by
        rw [Real.negMulLog_def]; dsimp only [p_boltz]
        rw [Real.log_div (hu_pos w).ne' hZ_pos.ne',
          Real.log_rpow (M.diam_cylinder_pos hN w.1)]
        ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hp_boltz_mem.2, one_mul]
    have hL : ∑ w : ↥W, p_boltz w * c w =
        (∑ w : ↥W, p_boltz w * ((-Real.log (Metric.diam (M.cylinder w.1))) / (N : ℝ))) - α := by
      simp only [c, mul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_mul, hp_boltz_mem.2, one_mul]
    have hdiv_eq : ∑ w : ↥W, p_boltz w * ((-Real.log (Metric.diam (M.cylinder w.1))) / (N : ℝ)) =
        (N : ℝ)⁻¹ * ∑ w : ↥W, p_boltz w * (-Real.log (Metric.diam (M.cylinder w.1))) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ by ring
    dsimp only [g]; rw [hH, hL, hdiv_eq]; ring
  have hZ_eq : Z = ∑ w ∈ W, (Metric.diam (M.cylinder w)) ^ t_star := by
    rw [← Finset.sum_coe_sort W (fun w ↦ (Metric.diam (M.cylinder w)) ^ t_star)]
  refine ⟨p_star, hp_star.1, hp_star.2, fun t ht ↦ ?_⟩
  have h1 := hW_grid t_star ht_star
  rw [← hZ_eq] at h1
  exact (show η ≤ g t_star p_boltz by linarith).trans (hsaddle t ht p_boltz hp_boltz_mem)

/-! ### Section 4: Word concatenation, Chebyshev typical set, and main extraction theorem -/

private def concatWords {k N : ℕ} (u : Fin k → (Fin N → ℕ+)) : Fin (k * N) → ℕ+ :=
  fun i ↦ u (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

private lemma concatWords_apply {k N : ℕ} (u : Fin k → (Fin N → ℕ+)) (j : Fin k) (r : Fin N) :
    concatWords u (finProdFinEquiv (j, r)) = u j r := by
  simp [concatWords]

private lemma concatWords_injective (k N : ℕ) :
    Function.Injective (concatWords (k := k) (N := N)) := by
  intro u v h; ext j r
  have hij := congrFun h (finProdFinEquiv (j, r))
  simpa [concatWords] using hij

private lemma diam_concatWords_log_div_sub_le {M : MarkovRenyiMap} {ρ : ℕ → ℝ}
    (hdist : ∀ (n : ℕ) (w : Fin n → ℕ+) (x y : ℝ),
      x ∈ M.cylinder w → y ∈ M.cylinder w →
      |deriv (M.toFun^[n]) x| / |deriv (M.toFun^[n]) y| ≤ Real.exp ((n : ℝ) * ρ n))
    {k N : ℕ} (hk : 1 ≤ k) (hN : 1 ≤ N) (u : Fin k → (Fin N → ℕ+)) :
    |(-Real.log (Metric.diam (M.cylinder (concatWords u)))) / ((k * N : ℕ) : ℝ) -
        (k : ℝ)⁻¹ * ∑ j : Fin k, (-Real.log (Metric.diam (M.cylinder (u j)))) / (N : ℝ)| ≤
      ρ N := by
  have hkN : 1 ≤ k * N := Nat.mul_pos hk hN
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  obtain ⟨ξ, hξ_cyl, hξ_deriv⟩ := M.exists_deriv_eq_inv_diam_cylinder hkN (concatWords u)
  have hlog_neg_diam : -Real.log (Metric.diam (M.cylinder (concatWords u))) =
      Real.log |deriv (M.toFun^[k * N]) ξ| := by
    rw [← Real.log_inv, ← hξ_deriv]
  have hy_cyl : ∀ j : Fin k, (M.toFun^[N * j.1]) ξ ∈ M.cylinder (u j) := fun j ↦ by
    refine (mem_cylinder_iff M).mpr fun r ↦ ?_
    rw [← Function.iterate_add_apply]
    have hmem := (mem_cylinder_iff M).mp hξ_cyl (finProdFinEquiv (j, r))
    have hval : (finProdFinEquiv (j, r)).1 = r.1 + N * j.1 := rfl
    rwa [hval, concatWords_apply] at hmem
  have hlog_split : Real.log |deriv (M.toFun^[k * N]) ξ| =
      ∑ j : Fin k, Real.log |deriv (M.toFun^[N]) ((M.toFun^[N * j.1]) ξ)| := by
    rw [M.deriv_iterate_eq_prod_of_mem_cylinder hξ_cyl, Finset.abs_prod, Real.log_prod]
    · rw [← Fintype.sum_equiv (finProdFinEquiv (m := k) (n := N))
        (fun p : Fin k × Fin N ↦ Real.log |deriv (M.branchExt (concatWords u (finProdFinEquiv p)))
          ((M.toFun^[(finProdFinEquiv p).1]) ξ)|)
        (fun i : Fin (k * N) ↦ Real.log |deriv (M.branchExt (concatWords u i))
          ((M.toFun^[i.1]) ξ)|)
        (fun _ ↦ rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [M.deriv_iterate_eq_prod_of_mem_cylinder (hy_cyl j), Finset.abs_prod, Real.log_prod]
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hval : (finProdFinEquiv (j, r)).1 = r.1 + N * j.1 := rfl
        rw [concatWords_apply, ← Function.iterate_add_apply, hval]
      · intro r _
        exact abs_ne_zero.mpr (M.hext_deriv_ne _ _
          (M.hnbhd_sub _ (Ioo_subset_Icc_self ((mem_cylinder_iff M).mp (hy_cyl j) r))))
    · intro i _
      exact abs_ne_zero.mpr (M.hext_deriv_ne _ _
        (M.hnbhd_sub _ (Ioo_subset_Icc_self ((mem_cylinder_iff M).mp hξ_cyl i))))
  have habs_sum :
      |-Real.log (Metric.diam (M.cylinder (concatWords u))) -
          ∑ j : Fin k, (-Real.log (Metric.diam (M.cylinder (u j))))| ≤
        (k : ℝ) * ((N : ℝ) * ρ N) := by
    rw [hlog_neg_diam, hlog_split, ← Finset.sum_sub_distrib]
    calc |∑ j : Fin k, (Real.log |deriv (M.toFun^[N]) ((M.toFun^[N * j.1]) ξ)| -
            (-Real.log (Metric.diam (M.cylinder (u j)))))|
        ≤ ∑ j : Fin k, |Real.log |deriv (M.toFun^[N]) ((M.toFun^[N * j.1]) ξ)| +
            Real.log (Metric.diam (M.cylinder (u j)))| := by
          simpa only [sub_neg_eq_add] using Finset.abs_sum_le_sum_abs
            (fun j : Fin k ↦ Real.log |deriv (M.toFun^[N]) ((M.toFun^[N * j.1]) ξ)| -
              (-Real.log (Metric.diam (M.cylinder (u j))))) Finset.univ
      _ ≤ ∑ _j : Fin k, (N : ℝ) * ρ N :=
          Finset.sum_le_sum fun j _ ↦ M.abs_log_deriv_add_log_diam_le hdist hN (hy_cyl j)
      _ = (k : ℝ) * ((N : ℝ) * ρ N) := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hdiff_eq : (-Real.log (Metric.diam (M.cylinder (concatWords u)))) / ((k * N : ℕ) : ℝ) -
      (k : ℝ)⁻¹ * ∑ j : Fin k, (-Real.log (Metric.diam (M.cylinder (u j)))) / (N : ℝ) =
      (-Real.log (Metric.diam (M.cylinder (concatWords u))) -
        ∑ j : Fin k, (-Real.log (Metric.diam (M.cylinder (u j))))) / ((k : ℝ) * (N : ℝ)) := by
    rw [Nat.cast_mul, ← Finset.sum_div]; field_simp
  rw [hdiff_eq, abs_div, abs_of_pos (mul_pos hk_pos hN_pos)]
  calc |-Real.log (Metric.diam (M.cylinder (concatWords u))) -
          ∑ j : Fin k, (-Real.log (Metric.diam (M.cylinder (u j))))| / ((k : ℝ) * (N : ℝ))
      ≤ ((k : ℝ) * ((N : ℝ) * ρ N)) / ((k : ℝ) * (N : ℝ)) :=
        div_le_div_of_nonneg_right habs_sum (mul_pos hk_pos hN_pos).le
    _ = ρ N := by field_simp

private lemma sum_prod_mul_sq_le {α : Type*} [Fintype α] {q ψ : α → ℝ}
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∑ x, q x = 1) (hmean : ∑ x, q x * ψ x = 0)
    {M : ℝ} (hM : ∀ x, (ψ x) ^ 2 ≤ M) (m : ℕ) :
    (∑ u : Fin (m + 1) → α,
        (∏ j : Fin (m + 1), q (u j)) * ((m + 1 : ℝ)⁻¹ * ∑ j : Fin (m + 1), ψ (u j)) ^ 2) ≤
      M / (m + 1 : ℝ) := by
  let P : (Fin (m + 1) → α) → ℝ := fun u ↦ ∏ j : Fin (m + 1), q (u j)
  have hP_sum : ∀ r : ℕ, (∑ v : Fin r → α, ∏ i : Fin r, q (v i)) = 1 := fun r ↦ by
    rw [← Fintype.sum_pow q r, hq1, one_pow]
  have hdiag : ∀ j₁ : Fin (m + 1),
      (∑ u : Fin (m + 1) → α, P u * (ψ (u j₁) * ψ (u j₁))) = ∑ x : α, q x * (ψ x) ^ 2 := by
    intro j₁
    let e := Fin.insertNthEquiv (fun _ : Fin (m + 1) ↦ α) j₁
    rw [← Fintype.sum_equiv e (fun z : α × (Fin m → α) ↦ P (e z) * (ψ (e z j₁) * ψ (e z j₁)))
      (fun u ↦ P u * (ψ (u j₁) * ψ (u j₁))) (fun _ ↦ rfl), Fintype.sum_prod_type]
    have hterm : ∀ (x : α) (v : Fin m → α), P (e (x, v)) * (ψ (e (x, v) j₁) * ψ (e (x, v) j₁)) =
        (q x * (ψ x) ^ 2) * (∏ i : Fin m, q (v i)) := fun x v ↦ by
      dsimp only [P, e]
      rw [Fin.insertNthEquiv_apply, Fin.prod_univ_succAbove _ j₁, Fin.insertNth_apply_same]
      simp_rw [Fin.insertNth_apply_succAbove]; ring
    simp_rw [hterm, ← Finset.mul_sum, hP_sum m, mul_one]
  have hoff : ∀ j₁ j₂ : Fin (m + 1), j₂ ≠ j₁ →
      (∑ u : Fin (m + 1) → α, P u * (ψ (u j₁) * ψ (u j₂))) = 0 := by
    intro j₁ j₂ hj₂
    obtain ⟨i₀, rfl⟩ := (Fin.range_succAbove j₁).symm.subset hj₂
    let e := Fin.insertNthEquiv (fun _ : Fin (m + 1) ↦ α) j₁
    rw [← Fintype.sum_equiv e
      (fun z : α × (Fin m → α) ↦ P (e z) * (ψ (e z j₁) * ψ (e z (j₁.succAbove i₀))))
      (fun u ↦ P u * (ψ (u j₁) * ψ (u (j₁.succAbove i₀))))
      (fun _ ↦ rfl), Fintype.sum_prod_type]
    have hterm : ∀ (x : α) (v : Fin m → α),
        P (e (x, v)) * (ψ (e (x, v) j₁) * ψ (e (x, v) (j₁.succAbove i₀))) =
        (q x * ψ x) * ((∏ i : Fin m, q (v i)) * ψ (v i₀)) := fun x v ↦ by
      dsimp only [P, e]
      rw [Fin.insertNthEquiv_apply, Fin.prod_univ_succAbove _ j₁, Fin.insertNth_apply_same]
      simp_rw [Fin.insertNth_apply_succAbove]; ring
    simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, hmean, zero_mul]
  have hsum_sq : (∑ u : Fin (m + 1) → α, P u * (∑ j : Fin (m + 1), ψ (u j)) ^ 2) =
      (m + 1 : ℝ) * (∑ x : α, q x * (ψ x) ^ 2) := by
    have hexp : ∀ u : Fin (m + 1) → α, P u * (∑ j : Fin (m + 1), ψ (u j)) ^ 2 =
        ∑ j₁ : Fin (m + 1), ∑ j₂ : Fin (m + 1), P u * (ψ (u j₁) * ψ (u j₂)) := fun u ↦ by
      rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    simp_rw [hexp]; rw [Finset.sum_comm]
    have hinner : ∀ j₁ : Fin (m + 1),
        (∑ u : Fin (m + 1) → α, ∑ j₂ : Fin (m + 1), P u * (ψ (u j₁) * ψ (u j₂))) =
          ∑ x : α, q x * (ψ x) ^ 2 := fun j₁ ↦ by
      rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₁), hdiag j₁]
      have hzero : (∑ j₂ ∈ Finset.univ.erase j₁,
          ∑ u : Fin (m + 1) → α, P u * (ψ (u j₁) * ψ (u j₂))) = 0 :=
        Finset.sum_eq_zero fun j₂ hj₂ ↦ hoff j₁ j₂ (Finset.ne_of_mem_erase hj₂)
      rw [hzero, add_zero]
    simp_rw [hinner, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; norm_cast
  have hvar_le : (∑ x : α, q x * (ψ x) ^ 2) ≤ M := by
    calc (∑ x : α, q x * (ψ x) ^ 2) ≤ ∑ x : α, q x * M :=
          Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hM x) (hq0 x)
      _ = M := by rw [← Finset.sum_mul, hq1, one_mul]
  have hm_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  calc (∑ u : Fin (m + 1) → α, P u * ((m + 1 : ℝ)⁻¹ * ∑ j : Fin (m + 1), ψ (u j)) ^ 2)
      = ((m + 1 : ℝ)⁻¹) ^ 2 * (∑ u : Fin (m + 1) → α, P u * (∑ j : Fin (m + 1), ψ (u j)) ^ 2) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ by ring
    _ = ((m + 1 : ℝ)⁻¹) ^ 2 * ((m + 1 : ℝ) * (∑ x : α, q x * (ψ x) ^ 2)) := by rw [hsum_sq]
    _ ≤ ((m + 1 : ℝ)⁻¹) ^ 2 * ((m + 1 : ℝ) * M) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvar_le hm_pos.le) (sq_nonneg _)
    _ = M / (m + 1 : ℝ) := by field_simp

private lemma sum_filter_abs_ge_le {α : Type*} [Fintype α] {q φ : α → ℝ}
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∑ x, q x = 1) {R : ℝ} (hR : ∀ x, |φ x| ≤ R)
    (m : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    (∑ u ∈ (Finset.univ : Finset (Fin (m + 1) → α)).filter
        (fun u ↦ τ ≤ |((m + 1 : ℝ)⁻¹ * ∑ j : Fin (m + 1), φ (u j)) - ∑ x, q x * φ x|),
        ∏ j : Fin (m + 1), q (u j)) ≤
      (4 * R ^ 2) / ((m + 1 : ℝ) * τ ^ 2) := by
  set μ : ℝ := ∑ x : α, q x * φ x
  have hμ_abs : |μ| ≤ R := by
    calc |μ| ≤ ∑ x : α, |q x * φ x| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x : α, q x * |φ x| :=
          Finset.sum_congr rfl fun x _ ↦ by rw [abs_mul, abs_of_nonneg (hq0 x)]
      _ ≤ ∑ x : α, q x * R := Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hR x) (hq0 x)
      _ = R := by rw [← Finset.sum_mul, hq1, one_mul]
  let ψ : α → ℝ := fun x ↦ φ x - μ
  have hmean : ∑ x : α, q x * ψ x = 0 := by
    simp only [ψ, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq1, one_mul]
    dsimp only [μ]; rw [sub_self]
  have hM : ∀ x : α, (ψ x) ^ 2 ≤ 4 * R ^ 2 := fun x ↦ by
    have habs : |ψ x| ≤ 2 * R := (abs_sub _ _).trans (by linarith [hR x, hμ_abs])
    calc (ψ x) ^ 2 = |ψ x| ^ 2 := (sq_abs _).symm
      _ ≤ (2 * R) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = 4 * R ^ 2 := by ring
  have hm_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  have havg_eq : ∀ u : Fin (m + 1) → α,
      ((m + 1 : ℝ)⁻¹ * ∑ j : Fin (m + 1), φ (u j)) - μ =
        (m + 1 : ℝ)⁻¹ * ∑ j : Fin (m + 1), ψ (u j) := fun u ↦ by
    simp only [ψ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    field_simp
  let P : (Fin (m + 1) → α) → ℝ := fun u ↦ ∏ j : Fin (m + 1), q (u j)
  have hP0 : ∀ u, 0 ≤ P u := fun u ↦ Finset.prod_nonneg fun j _ ↦ hq0 (u j)
  set S := (Finset.univ : Finset (Fin (m + 1) → α)).filter
    (fun u ↦ τ ≤ |((m + 1 : ℝ)⁻¹ * ∑ j : Fin (m + 1), φ (u j)) - μ|)
  have hcheb : (∑ u ∈ S, P u) * τ ^ 2 ≤ (4 * R ^ 2) / (m + 1 : ℝ) := by
    calc (∑ u ∈ S, P u) * τ ^ 2
        = ∑ u ∈ S, P u * τ ^ 2 := Finset.sum_mul S P (τ ^ 2)
      _ ≤ ∑ u ∈ S, P u * ((m + 1 : ℝ)⁻¹ * ∑ j : Fin (m + 1), ψ (u j)) ^ 2 := by
          refine Finset.sum_le_sum fun u hu ↦ mul_le_mul_of_nonneg_left ?_ (hP0 u)
          have hτ_le : τ ≤ |(m + 1 : ℝ)⁻¹ * ∑ j : Fin (m + 1), ψ (u j)| := by
            simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and, havg_eq] using hu
          calc τ ^ 2 ≤ |(m + 1 : ℝ)⁻¹ * ∑ j : Fin (m + 1), ψ (u j)| ^ 2 :=
                pow_le_pow_left₀ hτ.le hτ_le 2
            _ = ((m + 1 : ℝ)⁻¹ * ∑ j : Fin (m + 1), ψ (u j)) ^ 2 := sq_abs _
      _ ≤ ∑ u : Fin (m + 1) → α, P u * ((m + 1 : ℝ)⁻¹ * ∑ j : Fin (m + 1), ψ (u j)) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun u ↦ mul_nonneg (hP0 u) (sq_nonneg _)
      _ ≤ (4 * R ^ 2) / (m + 1 : ℝ) := sum_prod_mul_sq_le hq0 hq1 hmean hM m
  rw [le_div_iff₀ (mul_pos hm_pos (sq_pos_of_pos hτ))]
  have hmul := mul_le_mul_of_nonneg_right hcheb hm_pos.le
  rw [div_mul_cancel₀ _ hm_pos.ne'] at hmul
  linarith

/-- Finite-scale Boltzmann / minimax / Chebyshev cylinder block extraction for Theorem 1.5
(`MR_FMWZ.tex:184-217`). Given `α, s, η, ε > 0` and `N₀ : ℕ` such that
`s * α + 2 * η ≤ P(t) + t * α` for all `t : ℝ`, extracts `L ≥ max N₀ 1` and
`B : Finset (Fin L → ℕ+)` with `B.card ≥ 2`, `|(-log diam I_L(w)) / L - α| ≤ ε` for all
`w ∈ B`, and `log B.card ≥ (s * α + η / 2) * L`. -/
theorem exists_good_cylinder_block (M : MarkovRenyiMap) (htemp : M.HasTemperedDistortion)
    {α s η : ℝ} (hα : 0 < α) (hs : 0 < s) (hη : 0 < η)
    (hinf : ∀ t : ℝ, ((s * α + 2 * η : ℝ) : EReal) ≤ M.geometricPressure t + ((t * α : ℝ) : EReal))
    {ε : ℝ} (hε : 0 < ε) (N₀ : ℕ) :
    ∃ (L : ℕ) (B : Finset (Fin L → ℕ+)),
      N₀ ≤ L ∧ 1 ≤ L ∧ 2 ≤ B.card ∧
      (∀ w ∈ B, |(-Real.log (Metric.diam (M.cylinder w))) / (L : ℝ) - α| ≤ ε) ∧
      (s * α + η / 2) * (L : ℝ) ≤ Real.log (B.card : ℝ) := by
  obtain ⟨t₁, A, ht₁_pos, hA_ge1, hZ_le⟩ := M.exists_diam_rpow_tsum_le
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one hA_ge1
  have hlogA_nn : 0 ≤ Real.log A := Real.log_nonneg hA_ge1
  have ⟨ρ, hρ_pos, _, hρ_tend, hdist⟩ := htemp
  have hτ₁_pos : 0 < ε / 3 := div_pos hε three_pos
  obtain ⟨N_ρ, hN_ρ⟩ := eventually_atTop.mp (hρ_tend.eventually (Metric.ball_mem_nhds 0 hτ₁_pos))
  set B_rad : ℝ := t₁ + (Real.log A + t₁ * α + 1) / (ε / 3)
  have hB_sub_pos : 0 < B_rad - t₁ := by
    have hdiv : 0 < (Real.log A + t₁ * α + 1) / (ε / 3) := by positivity
    dsimp only [B_rad]; linarith
  have hB_pos : 0 < B_rad := by linarith
  obtain ⟨N, W, hN_ge, hN_ge1, hW_ne, hW_grid⟩ :=
    M.exists_uniform_finset_on_Icc htemp hα hη hB_pos hinf (max N₀ (max N_ρ 1))
  have hN₀ : N₀ ≤ N := (le_max_left _ _).trans hN_ge
  have hρ_N : ρ N ≤ ε / 3 := by
    have hmem := hN_ρ N ((le_max_left N_ρ 1).trans ((le_max_right _ _).trans hN_ge))
    rw [Real.dist_eq, sub_zero, abs_of_pos (hρ_pos N)] at hmem
    exact hmem.le
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_ge1
  obtain ⟨p, hp0, hp1, hp_saddle⟩ := M.exists_saddle_prob hN_ge1 hW_ne hB_pos hW_grid
  set lamBar : ℝ := ∑ w : ↥W, p w * ((-Real.log (Metric.diam (M.cylinder w.1))) / (N : ℝ))
  set H_ent : ℝ := ∑ w : ↥W, Real.negMulLog (p w)
  have hsum_eq : (∑ w : ↥W, p w * ((-Real.log (Metric.diam (M.cylinder w.1))) / (N : ℝ) - α)) =
      lamBar - α := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul]; rfl
  have hEnt_ge : s * α + η ≤ (N : ℝ)⁻¹ * H_ent := by
    have h0 := hp_saddle 0 ⟨by linarith, by linarith⟩
    simp only [zero_mul, sub_zero] at h0; linarith
  have hEnt_ub : (N : ℝ)⁻¹ * H_ent ≤ Real.log A + t₁ * lamBar := by
    have h1 := entropy_le_of_diam_rpow_tsum_le hA_pos hZ_le hN_ge1 W hp0 hp1
    have h2 : (N : ℝ)⁻¹ * ∑ w : ↥W, p w * (-Real.log (Metric.diam (M.cylinder w.1))) = lamBar := by
      dsimp only [lamBar]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ by ring
    rwa [h2] at h1
  have hLam_abs : |lamBar - α| ≤ ε / 3 := by
    have hnum_nn : 0 ≤ Real.log A + t₁ * α := by positivity
    have hfrac_le : (Real.log A + t₁ * α) / (B_rad - t₁) ≤ ε / 3 := by
      have h1 : (Real.log A + t₁ * α) / (B_rad - t₁) ≤
          (Real.log A + t₁ * α + 1) / (B_rad - t₁) :=
        div_le_div_of_nonneg_right (by linarith) hB_sub_pos.le
      have h2 : (Real.log A + t₁ * α + 1) / (B_rad - t₁) = ε / 3 := by
        have hsub : B_rad - t₁ = (Real.log A + t₁ * α + 1) / (ε / 3) := by
          dsimp only [B_rad]; ring
        rw [hsub]; field_simp
      linarith
    have hsα_pos : 0 < s * α := mul_pos hs hα
    refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
    · have hpos_b := hp_saddle B_rad ⟨by linarith, le_rfl⟩
      rw [hsum_eq] at hpos_b
      have hring : (B_rad - t₁) * (lamBar - α) = B_rad * (lamBar - α) - t₁ * (lamBar - α) := by
        ring
      have hmul_le : (B_rad - t₁) * (lamBar - α) ≤ Real.log A + t₁ * α := by linarith
      rcases le_total lamBar α with hle | hge
      · linarith
      · linarith [(le_div_iff₀' hB_sub_pos).mpr hmul_le]
    · have hneg_b := hp_saddle (-B_rad) ⟨le_rfl, by linarith⟩
      rw [hsum_eq, neg_mul, sub_neg_eq_add] at hneg_b
      rcases le_total α lamBar with hle | hge
      · linarith
      · have ht₁_lam : t₁ * lamBar ≤ t₁ * α := mul_le_mul_of_nonneg_left hge ht₁_pos.le
        have hring : B_rad * (α - lamBar) = -(B_rad * (lamBar - α)) := by ring
        have hmul_le : B_rad * (α - lamBar) ≤ Real.log A + t₁ * α := by linarith
        have hdiv : α - lamBar ≤ (Real.log A + t₁ * α) / B_rad :=
          (le_div_iff₀' hB_pos).mpr hmul_le
        have hdiv2 : (Real.log A + t₁ * α) / B_rad ≤ (Real.log A + t₁ * α) / (B_rad - t₁) :=
          div_le_div_of_nonneg_left hnum_nn hB_sub_pos (by linarith)
        linarith
  set W_pos : Finset (↥W) := Finset.univ.filter (fun w : ↥W ↦ 0 < p w)
  have hW_pos_ne : W_pos.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hp_zero : ∀ w : ↥W, p w = 0 := fun w ↦ le_antisymm (not_lt.mp fun hpos ↦ by
      have hmem : w ∈ W_pos := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hpos⟩
      rw [hempty] at hmem; exact Finset.notMem_empty w hmem) (hp0 w)
    have hsum0 : ∑ w : ↥W, p w = 0 := Finset.sum_eq_zero fun w _ ↦ hp_zero w
    linarith
  let q : ↥W_pos → ℝ := fun x ↦ p x.1
  have hq_pos : ∀ x : ↥W_pos, 0 < q x := fun x ↦ (Finset.mem_filter.mp x.2).2
  have hq0 : ∀ x : ↥W_pos, 0 ≤ q x := fun x ↦ (hq_pos x).le
  have hq1 : ∑ x : ↥W_pos, q x = 1 := by
    dsimp only [q]; rw [Finset.sum_coe_sort W_pos p]
    exact (Finset.sum_filter_of_ne fun w _ hne ↦ lt_of_le_of_ne (hp0 w) hne.symm).trans hp1
  let φ₁ : ↥W_pos → ℝ := fun x ↦ (-Real.log (Metric.diam (M.cylinder x.1.1))) / (N : ℝ)
  let φ₂ : ↥W_pos → ℝ := fun x ↦ -Real.log (q x)
  have hμ₁ : (∑ x : ↥W_pos, q x * φ₁ x) = lamBar := by
    dsimp only [q, φ₁, lamBar]
    rw [Finset.sum_coe_sort W_pos
      (fun w : ↥W ↦ p w * ((-Real.log (Metric.diam (M.cylinder w.1))) / (N : ℝ)))]
    exact Finset.sum_filter_of_ne fun w _ hne ↦
      lt_of_le_of_ne (hp0 w) (fun h0 ↦ hne (by simp [← h0]))
  have hμ₂ : (∑ x : ↥W_pos, q x * φ₂ x) = H_ent := by
    have hneg : ∀ x : ↥W_pos, q x * φ₂ x = Real.negMulLog (p x.1) := fun x ↦ by
      simp [q, φ₂, Real.negMulLog]
    simp_rw [hneg]; dsimp only [H_ent]
    rw [Finset.sum_coe_sort W_pos (fun w : ↥W ↦ Real.negMulLog (p w))]
    exact Finset.sum_filter_of_ne fun w _ hne ↦
      lt_of_le_of_ne (hp0 w) (fun h0 ↦ hne (by simp [← h0]))
  obtain ⟨x₀, hx₀⟩ := hW_pos_ne
  let x₀' : ↥W_pos := ⟨x₀, hx₀⟩
  have : Nonempty ↥W_pos := ⟨x₀'⟩
  set R : ℝ := max (Finset.univ.sup' ⟨x₀', Finset.mem_univ _⟩ (fun x ↦ |φ₁ x|))
    (Finset.univ.sup' ⟨x₀', Finset.mem_univ _⟩ (fun x ↦ |φ₂ x|)) + 1
  have hR₁ : ∀ x : ↥W_pos, |φ₁ x| ≤ R := fun x ↦ by
    have hle := Finset.le_sup' (fun x ↦ |φ₁ x|) (Finset.mem_univ x)
    linarith [le_max_left (Finset.univ.sup' ⟨x₀', Finset.mem_univ _⟩ (fun x ↦ |φ₁ x|))
      (Finset.univ.sup' ⟨x₀', Finset.mem_univ _⟩ (fun x ↦ |φ₂ x|))]
  have hR₂ : ∀ x : ↥W_pos, |φ₂ x| ≤ R := fun x ↦ by
    have hle := Finset.le_sup' (fun x ↦ |φ₂ x|) (Finset.mem_univ x)
    linarith [le_max_right (Finset.univ.sup' ⟨x₀', Finset.mem_univ _⟩ (fun x ↦ |φ₁ x|))
      (Finset.univ.sup' ⟨x₀', Finset.mem_univ _⟩ (fun x ↦ |φ₂ x|))]
  set τ₂ : ℝ := (η / 4) * (N : ℝ)
  have hτ₂_pos : 0 < τ₂ := mul_pos (by positivity) hN_pos
  set m_bound : ℝ := max (16 * R ^ 2 / (ε / 3) ^ 2)
    (max (16 * R ^ 2 / τ₂ ^ 2) (Real.log 4 / τ₂))
  set m : ℕ := Nat.ceil m_bound
  set k : ℕ := m + 1
  have hk_ge1 : 1 ≤ k := Nat.succ_pos m
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_ge1
  have hk_cast : (m + 1 : ℝ) = (k : ℝ) := by dsimp only [k]; push_cast; rfl
  have hm_ge : m_bound ≤ (k : ℝ) :=
    (Nat.le_ceil m_bound).trans (by exact_mod_cast Nat.le_succ m)
  have hbad₁_bound : (4 * R ^ 2) / ((k : ℝ) * (ε / 3) ^ 2) ≤ 1 / 4 := by
    have h2 := (div_le_iff₀ (sq_pos_of_pos hτ₁_pos)).mp ((le_max_left _ _).trans hm_ge)
    rw [div_le_iff₀ (mul_pos hk_pos (sq_pos_of_pos hτ₁_pos))]; linarith
  have hbad₂_bound : (4 * R ^ 2) / ((k : ℝ) * τ₂ ^ 2) ≤ 1 / 4 := by
    have h2 := (div_le_iff₀ (sq_pos_of_pos hτ₂_pos)).mp
      (((le_max_left _ _).trans (le_max_right _ _)).trans hm_ge)
    rw [div_le_iff₀ (mul_pos hk_pos (sq_pos_of_pos hτ₂_pos))]; linarith
  have hexp_ge4 : (4 : ℝ) ≤ Real.exp ((k : ℝ) * τ₂) := by
    have h2 := (div_le_iff₀ hτ₂_pos).mp (((le_max_right _ _).trans (le_max_right _ _)).trans hm_ge)
    calc (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp ((k : ℝ) * τ₂) := Real.exp_le_exp.mpr h2
  let avg₁ : (Fin k → ↥W_pos) → ℝ := fun u ↦ (k : ℝ)⁻¹ * ∑ j : Fin k, φ₁ (u j)
  let avg₂ : (Fin k → ↥W_pos) → ℝ := fun u ↦ (k : ℝ)⁻¹ * ∑ j : Fin k, φ₂ (u j)
  let G : Finset (Fin k → ↥W_pos) :=
    Finset.univ.filter (fun u ↦ |avg₁ u - lamBar| < ε / 3 ∧ |avg₂ u - H_ent| < τ₂)
  let Bad₁ : Finset (Fin k → ↥W_pos) := Finset.univ.filter (fun u ↦ ε / 3 ≤ |avg₁ u - lamBar|)
  let Bad₂ : Finset (Fin k → ↥W_pos) := Finset.univ.filter (fun u ↦ τ₂ ≤ |avg₂ u - H_ent|)
  let P : (Fin k → ↥W_pos) → ℝ := fun u ↦ ∏ j : Fin k, q (u j)
  have hP_pos : ∀ u, 0 < P u := fun u ↦ Finset.prod_pos fun j _ ↦ hq_pos (u j)
  have hP0 : ∀ u, 0 ≤ P u := fun u ↦ (hP_pos u).le
  have hP_sum1 : ∑ u : Fin k → ↥W_pos, P u = 1 := by rw [← Fintype.sum_pow q k, hq1, one_pow]
  have hsum_Bad₁ : ∑ u ∈ Bad₁, P u ≤ 1 / 4 := by
    have h := sum_filter_abs_ge_le hq0 hq1 hR₁ m hτ₁_pos
    rw [hμ₁, hk_cast] at h; exact h.trans hbad₁_bound
  have hsum_Bad₂ : ∑ u ∈ Bad₂, P u ≤ 1 / 4 := by
    have h := sum_filter_abs_ge_le hq0 hq1 hR₂ m hτ₂_pos
    rw [hμ₂, hk_cast] at h; exact h.trans hbad₂_bound
  have huniv_sub : (Finset.univ : Finset (Fin k → ↥W_pos)) ⊆ G ∪ (Bad₁ ∪ Bad₂) := by
    intro u _
    by_cases h1 : |avg₁ u - lamBar| < ε / 3
    · by_cases h2 : |avg₂ u - H_ent| < τ₂
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h1, h2⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, not_lt.mp h2⟩))
    · exact Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, not_lt.mp h1⟩))
  have hunion_le : ∀ A B : Finset (Fin k → ↥W_pos),
      ∑ u ∈ A ∪ B, P u ≤ (∑ u ∈ A, P u) + ∑ u ∈ B, P u := fun A B ↦ by
    have hinter := Finset.sum_union_inter (f := P) (s₁ := A) (s₂ := B)
    have hnn : 0 ≤ ∑ u ∈ A ∩ B, P u := Finset.sum_nonneg fun u _ ↦ hP0 u
    linarith
  have hG_weight : 1 / 2 ≤ ∑ u ∈ G, P u := by
    have h1 : (1 : ℝ) ≤ (∑ u ∈ G, P u) + ((∑ u ∈ Bad₁, P u) + (∑ u ∈ Bad₂, P u)) := by
      calc (1 : ℝ) = ∑ u : Fin k → ↥W_pos, P u := hP_sum1.symm
        _ ≤ ∑ u ∈ G ∪ (Bad₁ ∪ Bad₂), P u :=
            Finset.sum_le_sum_of_subset_of_nonneg huniv_sub fun u _ _ ↦ hP0 u
        _ ≤ (∑ u ∈ G, P u) + ∑ u ∈ Bad₁ ∪ Bad₂, P u := hunion_le G (Bad₁ ∪ Bad₂)
        _ ≤ (∑ u ∈ G, P u) + ((∑ u ∈ Bad₁, P u) + (∑ u ∈ Bad₂, P u)) := by
            gcongr; exact hunion_le Bad₁ Bad₂
    linarith
  have hH_mul_ge : (s * α + η) * (N : ℝ) ≤ H_ent := by
    have h := (le_inv_mul_iff₀ hN_pos).mp hEnt_ge; linarith
  have hPu_le : ∀ u ∈ G, P u ≤ Real.exp (-(((k * N : ℕ) : ℝ) * (s * α + (3 / 4) * η))) := by
    intro u hu
    have hsub := (abs_sub_lt_iff.mp (Finset.mem_filter.mp hu).2.2).2
    dsimp only [avg₂] at hsub
    have hsum_gt : (k : ℝ) * (H_ent - τ₂) < ∑ j : Fin k, φ₂ (u j) :=
      (lt_inv_mul_iff₀ hk_pos).mp (by linarith)
    have hsum_ge : ((k * N : ℕ) : ℝ) * (s * α + (3 / 4) * η) ≤ ∑ j : Fin k, φ₂ (u j) := by
      have h1 : ((k * N : ℕ) : ℝ) * (s * α + (3 / 4) * η) =
          (k : ℝ) * ((s * α + η) * (N : ℝ) - τ₂) := by
        rw [Nat.cast_mul]; dsimp only [τ₂]; ring
      have h2 : (k : ℝ) * ((s * α + η) * (N : ℝ) - τ₂) ≤ (k : ℝ) * (H_ent - τ₂) :=
        mul_le_mul_of_nonneg_left (by linarith) hk_pos.le
      linarith
    have hlog_Pu : Real.log (P u) ≤ -(((k * N : ℕ) : ℝ) * (s * α + (3 / 4) * η)) := by
      dsimp only [P]
      rw [Real.log_prod fun j _ ↦ (hq_pos (u j)).ne']
      have hneg_sum : ∑ j : Fin k, Real.log (q (u j)) = -∑ j : Fin k, φ₂ (u j) := by
        simp [φ₂, Finset.sum_neg_distrib]
      linarith
    calc P u = Real.exp (Real.log (P u)) := (Real.exp_log (hP_pos u)).symm
      _ ≤ Real.exp (-(((k * N : ℕ) : ℝ) * (s * α + (3 / 4) * η))) :=
        Real.exp_le_exp.mpr hlog_Pu
  have hG_card_real :
      2 * Real.exp (((k * N : ℕ) : ℝ) * (s * α + η / 2)) ≤ (G.card : ℝ) := by
    have hsum_ub : ∑ u ∈ G, P u ≤
        (G.card : ℝ) * Real.exp (-(((k * N : ℕ) : ℝ) * (s * α + (3 / 4) * η))) :=
      (Finset.sum_le_sum hPu_le).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    have hmul : (1 / 2 : ℝ) * Real.exp (((k * N : ℕ) : ℝ) * (s * α + (3 / 4) * η)) ≤
        (G.card : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right (hG_weight.trans hsum_ub)
        (Real.exp_pos (((k * N : ℕ) : ℝ) * (s * α + (3 / 4) * η))).le
      rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h1
    have hsplit : ((k * N : ℕ) : ℝ) * (s * α + (3 / 4) * η) =
        ((k * N : ℕ) : ℝ) * (s * α + η / 2) + (k : ℝ) * τ₂ := by
      rw [Nat.cast_mul]; dsimp only [τ₂]; ring
    rw [hsplit, Real.exp_add] at hmul
    have hexp_pos : 0 < Real.exp (((k * N : ℕ) : ℝ) * (s * α + η / 2)) := Real.exp_pos _
    calc 2 * Real.exp (((k * N : ℕ) : ℝ) * (s * α + η / 2))
        = (1 / 2 : ℝ) * 4 * Real.exp (((k * N : ℕ) : ℝ) * (s * α + η / 2)) := by ring
      _ ≤ (1 / 2 : ℝ) * Real.exp ((k : ℝ) * τ₂) *
            Real.exp (((k * N : ℕ) : ℝ) * (s * α + η / 2)) := by gcongr
      _ = (1 / 2 : ℝ) * (Real.exp (((k * N : ℕ) : ℝ) * (s * α + η / 2)) *
            Real.exp ((k : ℝ) * τ₂)) := by ring
      _ ≤ (G.card : ℝ) := hmul
  have hG_card_ge2 : 2 ≤ G.card := by
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp (((k * N : ℕ) : ℝ) * (s * α + η / 2)) :=
      Real.one_le_exp (by positivity)
    exact_mod_cast (show (2 : ℝ) ≤ (G.card : ℝ) by linarith)
  let embed : (Fin k → ↥W_pos) → (Fin (k * N) → ℕ+) :=
    fun u ↦ concatWords (fun j ↦ (u j).1.1)
  have hembed_inj : Function.Injective embed := fun u v h ↦ by
    ext j x; exact congrFun (congrFun (concatWords_injective k N h) j) x
  refine ⟨k * N, G.image embed, hN₀.trans (Nat.le_mul_of_pos_left N hk_ge1),
    Nat.mul_pos hk_ge1 hN_ge1, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective G hembed_inj]; exact hG_card_ge2
  · intro w hw
    obtain ⟨u, huG, rfl⟩ := Finset.mem_image.mp hw
    have hu1 : |avg₁ u - lamBar| < ε / 3 := (Finset.mem_filter.mp huG).2.1
    have hconcat := diam_concatWords_log_div_sub_le hdist hk_ge1 hN_ge1 (fun j ↦ (u j).1.1)
    have havg1_eq : (k : ℝ)⁻¹ * ∑ j : Fin k,
        (-Real.log (Metric.diam (M.cylinder (u j).1.1))) / (N : ℝ) = avg₁ u := rfl
    rw [havg1_eq] at hconcat
    calc |(-Real.log (Metric.diam (M.cylinder (embed u)))) / ((k * N : ℕ) : ℝ) - α|
        ≤ |(-Real.log (Metric.diam (M.cylinder (embed u)))) / ((k * N : ℕ) : ℝ) - avg₁ u| +
            |avg₁ u - α| := abs_sub_le _ _ _
      _ ≤ |(-Real.log (Metric.diam (M.cylinder (embed u)))) / ((k * N : ℕ) : ℝ) - avg₁ u| +
            (|avg₁ u - lamBar| + |lamBar - α|) := by
          gcongr; exact abs_sub_le (avg₁ u) lamBar α
      _ ≤ ρ N + (ε / 3 + ε / 3) := by linarith
      _ ≤ ε / 3 + (ε / 3 + ε / 3) := by linarith
      _ = ε := by ring
  · rw [Finset.card_image_of_injective G hembed_inj]
    have hexp_le : Real.exp ((s * α + η / 2) * ((k * N : ℕ) : ℝ)) ≤ (G.card : ℝ) := by
      have hexp_pos : 0 < Real.exp (((k * N : ℕ) : ℝ) * (s * α + η / 2)) := Real.exp_pos _
      rw [mul_comm (s * α + η / 2)]; linarith
    calc (s * α + η / 2) * ((k * N : ℕ) : ℝ)
        = Real.log (Real.exp ((s * α + η / 2) * ((k * N : ℕ) : ℝ))) := (Real.log_exp _).symm
      _ ≤ Real.log (G.card : ℝ) := Real.log_le_log (Real.exp_pos _) hexp_le

end Papers.arxiv_2506_16291.MarkovRenyiMap
