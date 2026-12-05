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
public import Papers.arxiv_2506_16291.FiniteScaleBoltzmann
public import Papers.arxiv_2506_16291.GeometricPressure
public import Papers.arxiv_2506_16291.LyapunovUpperBound

import PaperLib.MeasureTheory.Geometric.CantorGap
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import Papers.arxiv_2506_16291.LyapunovDomain

/-!
# Legendre–Fenchel Lower Bound for the Classical Lyapunov Spectrum

Formalization of the Legendre–Fenchel lower bound for the classical Lyapunov spectrum
`L(α) = dim_H J(α)` at `α > 0` for a Markov–Rényi map with tempered distortion
(`arXiv:2506.16291v1`, Theorem 1.5 / Iommi 2010, Theorem 4.1).

## Main declarations

* `MarkovRenyiMap.lyapunovSpectrum_ge_legendre_of_pos`:
  for `α > 0` in `lyapunovSpectrumDomain` under tempered distortion,
  `α⁻¹ inf_{t ∈ ℝ} (P(t) + t α) ≤ L(α)`.
-/

@[expose] public section

namespace Papers.arxiv_2506_16291.MarkovRenyiMap

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

/-! ### Helper lemmas for derivatives, Cantor-tree asymptotics, and cylinder separation -/

private lemma neg_log_C_le_log_abs_deriv_toFun (M : MarkovRenyiMap) {y : ℝ}
    (hy : y ∈ M.repeller) :
    -Real.log M.C ≤ Real.log |deriv M.toFun y| := by
  have hC_pos : 0 < M.C := zero_lt_one.trans M.hC
  have hp_ge1 : (1 : ℝ) ≤ ((M.coding y 0 : ℕ) : ℝ) ^ M.γ :=
    Real.one_le_rpow (Nat.one_le_cast.mpr (M.coding y 0).pos) (zero_lt_one.trans M.hγ).le
  obtain ⟨hlo, _⟩ := M.deriv_toFun_bounds (M.mem_interval_coding hy 0)
  have hinv_le : M.C⁻¹ ≤ |deriv M.toFun y| :=
    (mul_one M.C⁻¹).symm.trans_le
      ((mul_le_mul_of_nonneg_left hp_ge1 (inv_pos.mpr hC_pos).le).trans hlo)
  rw [← Real.log_inv]
  exact Real.log_le_log (inv_pos.mpr hC_pos) hinv_le

private lemma neg_mul_log_C_le_log_abs_deriv_iterate (M : MarkovRenyiMap) {y : ℝ}
    (hy : y ∈ M.repeller) (r : ℕ) :
    -((r : ℝ) * Real.log M.C) ≤ Real.log |deriv (M.toFun^[r]) y| := by
  rw [M.log_abs_deriv_iterate hy r]
  calc -((r : ℝ) * Real.log M.C)
      = ∑ _j ∈ Finset.range r, -Real.log M.C := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ ∑ j ∈ Finset.range r, Real.log |deriv M.toFun ((M.toFun^[j]) y)| :=
        Finset.sum_le_sum fun j _ ↦ M.neg_log_C_le_log_abs_deriv_toFun (M.repeller_iterate hy j)

private lemma sup_range_div_tendsto_zero {S : ℕ → ℕ} (hS_mono : Monotone S)
    (hS_atTop : Tendsto (fun k : ℕ ↦ (S k : ℝ)) atTop atTop)
    {g : ℕ → ℝ} (hg_nn : ∀ k, 0 ≤ g k)
    (hg_tend : Tendsto (fun k : ℕ ↦ g k / (S k : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ ↦
      (Finset.sup' (Finset.range (k + 1)) Finset.nonempty_range_add_one g) / (S k : ℝ))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hg_tend (ε / 2) (by linarith)
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (hS_atTop.eventually_ge_atTop 1)
  set K := max K₀ K₁
  set C₀ : ℝ := Finset.sup' (Finset.range (K + 1)) Finset.nonempty_range_add_one g
  have hC₀_nn : 0 ≤ C₀ :=
    (hg_nn 0).trans (Finset.le_sup' g (Finset.mem_range.mpr (Nat.succ_pos K)))
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp
    ((tendsto_const_nhds (x := C₀)).div_atTop hS_atTop) (ε / 2) (by linarith)
  refine ⟨max K K₂, fun k hk ↦ ?_⟩
  have hkK : K ≤ k := (le_max_left K K₂).trans hk
  have hkK₁ : K₁ ≤ k := (le_max_right K₀ K₁).trans hkK
  have hkK₂ : K₂ ≤ k := (le_max_right K K₂).trans hk
  have hSk_pos : (0 : ℝ) < (S k : ℝ) := lt_of_lt_of_le zero_lt_one (hK₁ k hkK₁)
  have hsup_le : Finset.sup' (Finset.range (k + 1)) Finset.nonempty_range_add_one g ≤
      C₀ + (ε / 2) * (S k : ℝ) := by
    refine Finset.sup'_le _ _ fun j hj ↦ ?_
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases hjK : j ≤ K
    · have h1 : g j ≤ C₀ := Finset.le_sup' g (Finset.mem_range.mpr (Nat.lt_succ_of_le hjK))
      linarith [show 0 ≤ (ε / 2) * (S k : ℝ) by positivity]
    · push Not at hjK
      have hjK₀ : K₀ ≤ j := (le_max_left K₀ K₁).trans hjK.le
      have hjK₁ : K₁ ≤ j := (le_max_right K₀ K₁).trans hjK.le
      have hSj_pos : (0 : ℝ) < (S j : ℝ) := lt_of_lt_of_le zero_lt_one (hK₁ j hjK₁)
      have hgj_div : g j / (S j : ℝ) < ε / 2 := by
        have h1 := hK₀ j hjK₀
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hg_nn j) hSj_pos.le)] at h1
      have hgj_le : g j ≤ (ε / 2) * (S j : ℝ) := ((div_lt_iff₀ hSj_pos).mp hgj_div).le
      have hSj_le_Sk : (S j : ℝ) ≤ (S k : ℝ) := by exact_mod_cast hS_mono hj_le
      have hle2 : (ε / 2) * (S j : ℝ) ≤ (ε / 2) * (S k : ℝ) :=
        mul_le_mul_of_nonneg_left hSj_le_Sk (by positivity)
      linarith
  have hsup_nn : 0 ≤ Finset.sup' (Finset.range (k + 1)) Finset.nonempty_range_add_one g :=
    (hg_nn 0).trans (Finset.le_sup' g (Finset.mem_range.mpr (Nat.succ_pos k)))
  have hC₀_lt : C₀ / (S k : ℝ) < ε / 2 := by
    have h1 := hK₂ k hkK₂
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hC₀_nn hSk_pos.le)] using h1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hsup_nn hSk_pos.le)]
  calc Finset.sup' (Finset.range (k + 1)) Finset.nonempty_range_add_one g / (S k : ℝ)
      ≤ (C₀ + (ε / 2) * (S k : ℝ)) / (S k : ℝ) :=
        div_le_div_of_nonneg_right hsup_le hSk_pos.le
    _ = C₀ / (S k : ℝ) + ε / 2 := by field_simp [hSk_pos.ne']
    _ < ε := by linarith

private lemma weighted_sum_div_tendsto_zero {L : ℕ → ℕ}
    (hLS_tend : Tendsto (fun k : ℕ ↦ (L k : ℝ) / (blockStart L k : ℝ)) atTop (𝓝 0))
    (hS_atTop : Tendsto (fun k : ℕ ↦ (blockStart L k : ℝ)) atTop atTop)
    {a : ℕ → ℝ} (ha_nn : ∀ j, 0 ≤ a j) (ha_tend : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun k : ℕ ↦
      (∑ j ∈ Finset.range (k + 1), (L j : ℝ) * a j) / (blockStart L k : ℝ)) atTop (𝓝 0) := by
  let S := blockStart L
  have hS_sum : ∀ k : ℕ, (S k : ℝ) = ∑ j ∈ Finset.range k, (L j : ℝ) := fun k ↦ by
    induction k with
    | zero => simp [S, blockStart]
    | succ k ih =>
      change (S k + L k : ℕ) = ∑ j ∈ Finset.range (k + 1), (L j : ℝ)
      rw [Finset.sum_range_succ, ← ih]; push_cast; ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp ha_tend (ε / 3) (by linarith)
  set C₀ : ℝ := ∑ j ∈ Finset.range J, (L j : ℝ) * a j
  have hC₀_nn : 0 ≤ C₀ := Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (ha_nn j)
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (hS_atTop.eventually_ge_atTop 1)
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp
    ((tendsto_const_nhds (x := C₀)).div_atTop hS_atTop) (ε / 3) (by linarith)
  obtain ⟨K₃, hK₃⟩ := Metric.tendsto_atTop.mp hLS_tend 1 zero_lt_one
  refine ⟨max (max J K₁) (max K₂ K₃), fun k hk ↦ ?_⟩
  have hkJ : J ≤ k := (le_max_left J K₁).trans ((le_max_left _ _).trans hk)
  have hkK₁ : K₁ ≤ k := (le_max_right J K₁).trans ((le_max_left _ _).trans hk)
  have hkK₂ : K₂ ≤ k := (le_max_left K₂ K₃).trans ((le_max_right _ _).trans hk)
  have hkK₃ : K₃ ≤ k := (le_max_right K₂ K₃).trans ((le_max_right _ _).trans hk)
  have hSk_pos : (0 : ℝ) < (S k : ℝ) := lt_of_lt_of_le zero_lt_one (hK₁ k hkK₁)
  have hsum_le : ∑ j ∈ Finset.range (k + 1), (L j : ℝ) * a j ≤
      C₀ + (ε / 3) * ((S k : ℝ) + (L k : ℝ)) := by
    rw [← Finset.sum_range_add_sum_Ico _ (hkJ.trans (Nat.le_succ k))]
    refine add_le_add le_rfl ?_
    calc ∑ j ∈ Finset.Ico J (k + 1), (L j : ℝ) * a j
        ≤ ∑ j ∈ Finset.Ico J (k + 1), (L j : ℝ) * (ε / 3) := by
          refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have h1 := hJ j (Finset.mem_Ico.mp hj).1
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha_nn j)] at h1
          exact h1.le
      _ ≤ ∑ j ∈ Finset.range (k + 1), (L j : ℝ) * (ε / 3) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun _ hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
            fun _ _ _ ↦ by positivity
      _ = (ε / 3) * ∑ j ∈ Finset.range (k + 1), (L j : ℝ) := by
          rw [← Finset.sum_mul, mul_comm]
      _ = (ε / 3) * ((S k : ℝ) + (L k : ℝ)) := by
          rw [Finset.sum_range_succ, ← hS_sum k]
  have hC₀_lt : C₀ / (S k : ℝ) < ε / 3 := by
    have h1 := hK₂ k hkK₂
    simpa only [S, Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hC₀_nn hSk_pos.le)] using h1
  have hLS_lt : (L k : ℝ) / (S k : ℝ) < 1 := by
    have h1 := hK₃ k hkK₃
    simpa only [S, Real.dist_eq, sub_zero,
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hSk_pos.le)]
      using h1
  have hnum_nn : 0 ≤ ∑ j ∈ Finset.range (k + 1), (L j : ℝ) * a j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (ha_nn j)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hnum_nn hSk_pos.le)]
  calc (∑ j ∈ Finset.range (k + 1), (L j : ℝ) * a j) / (S k : ℝ)
      ≤ (C₀ + (ε / 3) * ((S k : ℝ) + (L k : ℝ))) / (S k : ℝ) :=
        div_le_div_of_nonneg_right hsum_le hSk_pos.le
    _ = C₀ / (S k : ℝ) + (ε / 3) * (1 + (L k : ℝ) / (S k : ℝ)) := by
        field_simp [hSk_pos.ne']
    _ < ε / 3 + (ε / 3) * 2 := by nlinarith
    _ = ε := by ring

private lemma dist_to_cylinder_endpoints_ge_of_snoc_two (M : MarkovRenyiMap) {ρ : ℕ → ℝ}
    (hdist : ∀ (m : ℕ) (w : Fin m → ℕ+) (x y : ℝ),
      x ∈ M.cylinder w → y ∈ M.cylinder w →
      |deriv (M.toFun^[m]) x| / |deriv (M.toFun^[m]) y| ≤ Real.exp ((m : ℝ) * ρ m))
    {n : ℕ} (hn : 1 ≤ n) (u : Fin n → ℕ+)
    {x : ℝ} (hx : x ∈ Icc (M.cylLeft (Fin.snoc u 2)) (M.cylRight (Fin.snoc u 2))) :
    min (M.l 2) (1 - M.r 2) * Real.exp (-((n : ℝ) * ρ n)) * Metric.diam (M.cylinder u) ≤
        x - M.cylLeft u ∧
      min (M.l 2) (1 - M.r 2) * Real.exp (-((n : ℝ) * ρ n)) * Metric.diam (M.cylinder u) ≤
        M.cylRight u - x := by
  set δ₂ : ℝ := min (M.l 2) (1 - M.r 2)
  have h01 := M.zero_lt_l_two_and_r_two_lt_one
  have hδ₂_pos : 0 < δ₂ := lt_min h01.1 (sub_pos.mpr h01.2)
  have hsub_icc :
      Icc (M.cylLeft (Fin.snoc u 2)) (M.cylRight (Fin.snoc u 2)) ⊆
        Icc (M.cylLeft u) (M.cylRight u) := by
    rw [← M.closure_cylinder_eq_Icc (Nat.succ_pos n), ← M.closure_cylinder_eq_Icc hn]
    exact M.closure_cylinder_snoc_subset u 2
  have hx_u : x ∈ Icc (M.cylLeft u) (M.cylRight u) := hsub_icc hx
  have hfx_mem : M.branchComp u x ∈ Icc (M.l 2) (M.r 2) := by
    rw [← M.image_branchComp_snoc_Icc hn u 2]
    exact mem_image_of_mem _ hx
  have hfx_lo : δ₂ ≤ M.branchComp u x := (min_le_left _ _).trans hfx_mem.1
  have hfx_hi : M.branchComp u x ≤ 1 - δ₂ := by
    linarith [min_le_right (M.l 2) (1 - M.r 2), hfx_mem.2]
  have hab : M.cylLeft u < M.cylRight u := M.cylLeft_lt_cylRight hn u
  obtain ⟨U, _, hIcc_sub, hc1⟩ := M.exists_isOpen_contDiffOn_branchComp hn u
  have hcont : ContinuousOn (M.branchComp u) (Icc (M.cylLeft u) (M.cylRight u)) :=
    hc1.continuousOn.mono hIcc_sub
  have hend_vals :
      (M.branchComp u (M.cylLeft u) = 0 ∧ M.branchComp u (M.cylRight u) = 1) ∨
        (M.branchComp u (M.cylLeft u) = 1 ∧ M.branchComp u (M.cylRight u) = 0) := by
    have h0 : (0 : ℝ) ∈ M.branchComp u '' Icc (M.cylLeft u) (M.cylRight u) :=
      (M.image_branchComp_Icc hn u).symm ▸ left_mem_Icc.mpr zero_le_one
    have h1 : (1 : ℝ) ∈ M.branchComp u '' Icc (M.cylLeft u) (M.cylRight u) :=
      (M.image_branchComp_Icc hn u).symm ▸ right_mem_Icc.mpr zero_le_one
    rcases M.branchComp_strictMonoOn_or_strictAntiOn hn u with hinc | hdec
    · have hle_all : ∀ z ∈ Icc (M.cylLeft u) (M.cylRight u),
          M.branchComp u (M.cylLeft u) ≤ M.branchComp u z ∧
            M.branchComp u z ≤ M.branchComp u (M.cylRight u) := fun z hz ↦
        ⟨hinc.monotoneOn (left_mem_Icc.mpr hab.le) hz hz.1,
         hinc.monotoneOn hz (right_mem_Icc.mpr hab.le) hz.2⟩
      obtain ⟨p, hp, hp0⟩ := h0; obtain ⟨q, hq, hq1⟩ := h1
      refine Or.inl ⟨le_antisymm ((hle_all p hp).1.trans_eq hp0)
          ((M.image_branchComp_Icc hn u ▸
            mem_image_of_mem _ (left_mem_Icc.mpr hab.le)).1),
        le_antisymm
          ((M.image_branchComp_Icc hn u ▸ mem_image_of_mem _ (right_mem_Icc.mpr hab.le)).2)
          (hq1 ▸ (hle_all q hq).2)⟩
    · have hle_all : ∀ z ∈ Icc (M.cylLeft u) (M.cylRight u),
          M.branchComp u (M.cylRight u) ≤ M.branchComp u z ∧
            M.branchComp u z ≤ M.branchComp u (M.cylLeft u) := fun z hz ↦
        ⟨hdec.antitoneOn hz (right_mem_Icc.mpr hab.le) hz.2,
         hdec.antitoneOn (left_mem_Icc.mpr hab.le) hz hz.1⟩
      obtain ⟨p, hp, hp0⟩ := h0; obtain ⟨q, hq, hq1⟩ := h1
      refine Or.inr ⟨le_antisymm
          ((M.image_branchComp_Icc hn u ▸ mem_image_of_mem _ (left_mem_Icc.mpr hab.le)).2)
          (hq1 ▸ (hle_all q hq).2),
        le_antisymm ((hle_all p hp).1.trans_eq hp0)
          ((M.image_branchComp_Icc hn u ▸
            mem_image_of_mem _ (right_mem_Icc.mpr hab.le)).1)⟩
  have hgap_f : ∀ e : ℝ, e = M.cylLeft u ∨ e = M.cylRight u →
      δ₂ ≤ |M.branchComp u x - M.branchComp u e| := fun e he ↦ by
    rcases he with rfl | rfl <;> rcases hend_vals with ⟨hl0, hr1⟩ | ⟨hl1, hr0⟩
    · rw [hl0, sub_zero, abs_of_nonneg (by linarith)]; exact hfx_lo
    · rw [hl1, abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    · rw [hr1, abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    · rw [hr0, sub_zero, abs_of_nonneg (by linarith)]; exact hfx_lo
  have hdiam_pos := M.diam_cylinder_pos hn u
  have hbound_pair : ∀ {p q : ℝ}, p ∈ Icc (M.cylLeft u) (M.cylRight u) →
      q ∈ Icc (M.cylLeft u) (M.cylRight u) → p < q →
      δ₂ ≤ |M.branchComp u q - M.branchComp u p| →
      δ₂ * Real.exp (-((n : ℝ) * ρ n)) * Metric.diam (M.cylinder u) ≤ q - p := by
    intro p q hp hq hpq hδ_pq
    have hpq_sub : Icc p q ⊆ Icc (M.cylLeft u) (M.cylRight u) := Icc_subset_Icc hp.1 hq.2
    have hdiff_pq : DifferentiableOn ℝ (M.branchComp u) (Ioo p q) :=
      (hc1.differentiableOn one_ne_zero).mono ((Ioo_subset_Icc_self.trans hpq_sub).trans hIcc_sub)
    obtain ⟨c, hc_ioo, hslope⟩ :=
      exists_deriv_eq_slope (M.branchComp u) hpq (hcont.mono hpq_sub) hdiff_pq
    have hc_cyl : c ∈ M.cylinder u := by
      rw [M.cylinder_eq_Ioo hn u]
      exact ⟨lt_of_le_of_lt hp.1 hc_ioo.1, lt_of_lt_of_le hc_ioo.2 hq.2⟩
    have hderiv_eq : deriv (M.toFun^[n]) c = deriv (M.branchComp u) c :=
      (Filter.eventuallyEq_of_mem ((M.isOpen_cylinder u).mem_nhds hc_cyl)
        (M.iterate_eqOn_branchComp u)).deriv_eq
    have hdc_pos : 0 < |deriv (M.toFun^[n]) c| := by
      rw [M.deriv_iterate_eq_prod_of_mem_cylinder hc_cyl, abs_pos]
      exact Finset.prod_ne_zero_iff.mpr fun j _ ↦
        M.hext_deriv_ne (u j) _ (M.hnbhd_sub (u j)
          (Ioo_subset_Icc_self ((mem_cylinder_iff M).mp hc_cyl j)))
    have hlog_le := (abs_le.mp (M.abs_log_deriv_add_log_diam_le hdist hn hc_cyl)).2
    have hexp_le : |deriv (M.toFun^[n]) c| * Metric.diam (M.cylinder u) ≤
        Real.exp ((n : ℝ) * ρ n) := by
      rw [← Real.exp_log hdc_pos, ← Real.exp_log hdiam_pos, ← Real.exp_add]
      exact Real.exp_le_exp.mpr hlog_le
    have hslope_abs : |M.branchComp u q - M.branchComp u p| =
        |deriv (M.toFun^[n]) c| * (q - p) := by
      rw [hderiv_eq, hslope, abs_div, abs_of_pos (sub_pos.mpr hpq),
        div_mul_cancel₀ _ (sub_pos.mpr hpq).ne']
    have h1 : δ₂ * Metric.diam (M.cylinder u) ≤
        Real.exp ((n : ℝ) * ρ n) * (q - p) := by
      calc δ₂ * Metric.diam (M.cylinder u)
          ≤ (|deriv (M.toFun^[n]) c| * (q - p)) * Metric.diam (M.cylinder u) :=
            mul_le_mul_of_nonneg_right (hslope_abs ▸ hδ_pq) hdiam_pos.le
        _ = (|deriv (M.toFun^[n]) c| * Metric.diam (M.cylinder u)) * (q - p) := by ring
        _ ≤ Real.exp ((n : ℝ) * ρ n) * (q - p) :=
            mul_le_mul_of_nonneg_right hexp_le (sub_pos.mpr hpq).le
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-((n : ℝ) * ρ n))).le
    have hexp_inv : Real.exp ((n : ℝ) * ρ n) * Real.exp (-((n : ℝ) * ρ n)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc δ₂ * Real.exp (-((n : ℝ) * ρ n)) * Metric.diam (M.cylinder u)
        = δ₂ * Metric.diam (M.cylinder u) * Real.exp (-((n : ℝ) * ρ n)) := by ring
      _ ≤ (Real.exp ((n : ℝ) * ρ n) * (q - p)) * Real.exp (-((n : ℝ) * ρ n)) := h2
      _ = (Real.exp ((n : ℝ) * ρ n) * Real.exp (-((n : ℝ) * ρ n))) * (q - p) := by ring
      _ = q - p := by rw [hexp_inv, one_mul]
  constructor
  · have hlt : M.cylLeft u < x := by
      refine lt_of_le_of_ne hx_u.1 fun heq ↦ ?_
      have hg := hgap_f (M.cylLeft u) (Or.inl rfl)
      rw [← heq, sub_self, abs_zero] at hg
      linarith
    exact hbound_pair (left_mem_Icc.mpr hab.le) hx_u hlt (hgap_f (M.cylLeft u) (Or.inl rfl))
  · have hlt : x < M.cylRight u := by
      refine lt_of_le_of_ne hx_u.2 fun heq ↦ ?_
      have hg := hgap_f (M.cylRight u) (Or.inr rfl)
      rw [heq, sub_self, abs_zero] at hg
      linarith
    exact hbound_pair hx_u (right_mem_Icc.mpr hab.le) hlt
      (by rw [abs_sub_comm]; exact hgap_f (M.cylRight u) (Or.inr rfl))

private lemma cylRight_le_cylLeft_or_of_ne (M : MarkovRenyiMap) {n : ℕ} (hn : 1 ≤ n)
    {u₁ u₂ : Fin n → ℕ+} (hne : u₁ ≠ u₂) :
    M.cylRight u₁ ≤ M.cylLeft u₂ ∨ M.cylRight u₂ ≤ M.cylLeft u₁ := by
  have hdisj := M.pairwise_disjoint_cylinder n hne
  dsimp only at hdisj
  rw [M.cylinder_eq_Ioo hn u₁, M.cylinder_eq_Ioo hn u₂, Set.disjoint_iff_forall_ne] at hdisj
  by_contra hnot; push Not at hnot
  have h1 : M.cylLeft u₂ < M.cylRight u₁ := hnot.1
  have h2 : M.cylLeft u₁ < M.cylRight u₂ := hnot.2
  set L := max (M.cylLeft u₁) (M.cylLeft u₂)
  set R := min (M.cylRight u₁) (M.cylRight u₂)
  have hlt : L < R := lt_min (max_lt (M.cylLeft_lt_cylRight hn u₁) h1)
    (max_lt h2 (M.cylLeft_lt_cylRight hn u₂))
  set z := (L + R) / 2
  have hLz : L < z := by dsimp [z]; linarith
  have hzR : z < R := by dsimp [z]; linarith
  have hz1 : z ∈ Ioo (M.cylLeft u₁) (M.cylRight u₁) :=
    ⟨(le_max_left _ _).trans_lt hLz, hzR.trans_le (min_le_left _ _)⟩
  have hz2 : z ∈ Ioo (M.cylLeft u₂) (M.cylRight u₂) :=
    ⟨(le_max_right _ _).trans_lt hLz, hzR.trans_le (min_le_right _ _)⟩
  exact hdisj hz1 hz2 rfl

private lemma cylinder_prefix_subset (M : MarkovRenyiMap) {m n : ℕ} (hmn : n ≤ m)
    (u : Fin m → ℕ+) (v : Fin n → ℕ+) (huv : ∀ j : Fin n, u ⟨j.1, by omega⟩ = v j) :
    M.cylinder u ⊆ M.cylinder v := by
  intro x hx
  rw [mem_cylinder_iff] at hx ⊢
  intro j
  rw [← huv j]
  exact hx ⟨j.1, by omega⟩

private lemma prod_volume_le_one_of_finset (M : MarkovRenyiMap) {n : ℕ} (hn : 1 ≤ n)
    (B : Finset (Fin n → ℕ+)) :
    ∑ w ∈ B, Metric.diam (M.cylinder w) ≤ 1 := by
  have hle : ∑ w ∈ B, ENNReal.ofReal (Metric.diam (M.cylinder w)) ≤ 1 := by
    simp_rw [← M.volume_cylinder_eq hn]
    rw [← MeasureTheory.measure_biUnion_finset (fun w₁ _ w₂ _ hne ↦
        M.pairwise_disjoint_cylinder n hne) (fun w _ ↦ (M.isOpen_cylinder w).measurableSet)]
    have hsub : (⋃ w ∈ B, M.cylinder w) ⊆ Ioo (0 : ℝ) 1 :=
      iUnion₂_subset fun w _ x hx ↦
        M.interval_subset_Ioo_zero_one (w ⟨0, hn⟩)
          (by simpa using (mem_cylinder_iff M).mp hx ⟨0, hn⟩)
    exact (measure_mono hsub).trans_eq (by rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_one])
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Metric.diam_nonneg), ← ENNReal.ofReal_one] at hle
  exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hle

private lemma legendre_lower_of_lt (M : MarkovRenyiMap) (htemp : M.HasTemperedDistortion)
    {α s η : ℝ} (hα_pos : 0 < α) (hs_pos : 0 < s) (hη_pos : 0 < η)
    (hinf : ∀ t : ℝ, ((s * α + 2 * η : ℝ) : EReal) ≤
      M.geometricPressure t + ((t * α : ℝ) : EReal)) :
    ENNReal.ofReal s ≤ M.lyapunovSpectrum (ENNReal.ofReal α) := by
  classical
  have ⟨ρ, hρ_pos, _, hρ_tend, hρ_dist⟩ := htemp
  set N₀ : ℕ := Nat.ceil (8 * (s * α + η / 4) / η) + 1
  have hN₀_ge : ∀ ℓ : ℕ, N₀ ≤ ℓ →
      (s * α + η / 4) * ((ℓ : ℝ) + 2) ≤ (s * α + η / 2) * (ℓ : ℝ) := by
    intro ℓ hℓ
    have hceil : 8 * (s * α + η / 4) / η ≤ (ℓ : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hℓ)
    have hmul := mul_le_mul_of_nonneg_left hceil (by positivity : 0 ≤ η / 4)
    have hsimp : (η / 4) * (8 * (s * α + η / 4) / η) = 2 * (s * α + η / 4) := by
      field_simp [hη_pos.ne']; ring
    rw [hsimp] at hmul
    linarith
  have h_stage : ∀ r : ℕ, ∃ (ℓ : ℕ) (B : Finset (Fin ℓ → ℕ+)),
      max N₀ (r + 1) ≤ ℓ ∧ 1 ≤ ℓ ∧ 2 ≤ B.card ∧
      (∀ w ∈ B, |(-Real.log (Metric.diam (M.cylinder w))) / (ℓ : ℝ) - α| ≤ 1 / ((r : ℝ) + 1)) ∧
      (s * α + η / 2) * (ℓ : ℝ) ≤ Real.log (B.card : ℝ) :=
    fun r ↦ M.exists_good_cylinder_block htemp hα_pos hs_pos hη_pos hinf
      (by positivity : (0 : ℝ) < 1 / ((r : ℝ) + 1)) (max N₀ (r + 1))
  choose ℓ_st B_st h_stage_spec using h_stage
  have hℓ_N₀ : ∀ r, N₀ ≤ ℓ_st r := fun r ↦ (le_max_left _ _).trans (h_stage_spec r).1
  have hℓ_r : ∀ r, r + 1 ≤ ℓ_st r := fun r ↦ (le_max_right _ _).trans (h_stage_spec r).1
  have hℓ_pos : ∀ r, 1 ≤ ℓ_st r := fun r ↦ (h_stage_spec r).2.1
  have hB_card : ∀ r, 2 ≤ (B_st r).card := fun r ↦ (h_stage_spec r).2.2.1
  have hB_diam : ∀ r, ∀ w ∈ B_st r,
      |(-Real.log (Metric.diam (M.cylinder w))) / (ℓ_st r : ℝ) - α| ≤ 1 / ((r : ℝ) + 1) :=
    fun r ↦ (h_stage_spec r).2.2.2.1
  have hB_ent : ∀ r, (s * α + η / 2) * (ℓ_st r : ℝ) ≤ Real.log ((B_st r).card : ℝ) :=
    fun r ↦ (h_stage_spec r).2.2.2.2
  let M_st : ℕ → ℕ := fun r ↦ (r + 2) * (ℓ_st (r + 1) + 2) + 1
  have hM_pos : ∀ r, 1 ≤ M_st r := fun r ↦ Nat.le_add_left 1 _
  let stageStart : ℕ → ℕ := Nat.rec 0 (fun r ih ↦ ih + M_st r)
  have hstage_mono : Monotone stageStart :=
    monotone_nat_of_le_succ fun r ↦ Nat.le_add_right _ _
  have hid_le_stage : ∀ r, r ≤ stageStart r := fun r ↦ by
    induction r with
    | zero => simp [stageStart]
    | succ r ih => exact Nat.add_le_add ih (hM_pos r)
  have hex_st : ∀ k : ℕ, ∃ r : ℕ, k < stageStart (r + 1) := fun k ↦
    ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (hid_le_stage (k + 1))⟩
  let stageOf : ℕ → ℕ := fun k ↦ Nat.find (hex_st k)
  have h_stage_ge : ∀ k, stageStart (stageOf k) ≤ k := fun k ↦ by
    cases hk : stageOf k with
    | zero => simp [stageStart]
    | succ r =>
      have hnot : ¬ (k < stageStart (r + 1)) :=
        Nat.find_min (hex_st k) (by change r < stageOf k; rw [hk]; exact Nat.lt_succ_self r)
      omega
  have h_stage_lt : ∀ k, k < stageStart (stageOf k + 1) := fun k ↦ Nat.find_spec (hex_st k)
  have h_stageOf_ge : ∀ {r k : ℕ}, stageStart r ≤ k → r ≤ stageOf k := fun {r k} hrk ↦ by
    by_contra hnot; push Not at hnot
    exact (h_stage_lt k).not_ge ((hstage_mono (Nat.succ_le_of_lt hnot)).trans hrk)
  have h_stageOf_tend : Tendsto stageOf atTop atTop :=
    tendsto_atTop_atTop.mpr fun R ↦ ⟨stageStart R, fun _ hk ↦ h_stageOf_ge hk⟩
  let ε_st : ℕ → ℝ := fun j ↦ 1 / ((stageOf j : ℝ) + 1)
  have hε_st_tend : Tendsto ε_st atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 1
    simpa only [ε_st, Function.comp_def, Nat.cast_add, Nat.cast_one] using
      ht.comp (tendsto_atTop_mono (fun k ↦ Nat.le_add_right (stageOf k) 1) h_stageOf_tend)
  let ℓ : ℕ → ℕ := fun k ↦ ℓ_st (stageOf k)
  let L : ℕ → ℕ := fun k ↦ ℓ k + 2
  let S : ℕ → ℕ := blockStart L
  have hS_sum_all : ∀ q : ℕ, (S q : ℝ) = ∑ j ∈ Finset.range q, (L j : ℝ) := fun q ↦ by
    induction q with
    | zero =>
      change ((0 : ℕ) : ℝ) = ∑ j ∈ Finset.range 0, (L j : ℝ)
      simp
    | succ p ih =>
      change (S p + L p : ℕ) = ∑ j ∈ Finset.range (p + 1), (L j : ℝ)
      rw [Finset.sum_range_succ, ← ih]; push_cast; ring
  let m : ℕ → ℕ := fun k ↦ (B_st (stageOf k)).card
  have hℓ1 : ∀ k, 1 ≤ ℓ k := fun k ↦ hℓ_pos (stageOf k)
  have hL1 : ∀ k, 1 ≤ L k := fun k ↦ by dsimp [L]; omega
  have hm : ∀ k, 2 ≤ m k := fun k ↦ hB_card (stageOf k)
  have hℓ_tend : Tendsto ℓ atTop atTop :=
    tendsto_atTop_mono (fun k ↦ (Nat.le_succ (stageOf k)).trans (hℓ_r (stageOf k))) h_stageOf_tend
  have hL_tend : Tendsto L atTop atTop :=
    tendsto_atTop_mono (fun k ↦ Nat.le_add_right (ℓ k) 2) hℓ_tend
  have hS_atTop : Tendsto (fun k : ℕ ↦ (S k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (id_le_blockStart hL1) tendsto_id)
  have hS_pos_succ : ∀ k, 1 ≤ S (k + 1) := fun k ↦
    (hL1 k).trans (Nat.le_add_left (L k) (S k))
  have hLS_tend : Tendsto (fun k : ℕ ↦ (L k : ℝ) / (S k : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun k ↦ by positivity) ?_ hε_st_tend
    filter_upwards [eventually_ge_atTop (stageStart 1)] with k hk
    have hr1 : 1 ≤ stageOf k := h_stageOf_ge hk
    set r := stageOf k
    have hM_le_stage : M_st (r - 1) ≤ stageStart r := by
      have hr_eq : r = r - 1 + 1 := (Nat.sub_add_cancel hr1).symm
      conv_rhs => rw [hr_eq]
      exact Nat.le_add_left _ _
    have hM_le_S : M_st (r - 1) ≤ S k :=
      hM_le_stage.trans
        ((id_le_blockStart hL1 (stageStart r)).trans (blockStart_mono (h_stage_ge k)))
    have hM_eq : (r + 1) * L k ≤ M_st (r - 1) := by
      have hr_eq : r - 1 + 1 = r := Nat.sub_add_cancel hr1
      have hr2_eq : r - 1 + 2 = r + 1 := by omega
      change (r + 1) * (ℓ_st r + 2) ≤ (r - 1 + 2) * (ℓ_st (r - 1 + 1) + 2) + 1
      rw [hr_eq, hr2_eq]; exact Nat.le_succ _
    have hSk_pos : (0 : ℝ) < (S k : ℝ) :=
      Nat.cast_pos.mpr
        (lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos r) (hL1 k)) (hM_eq.trans hM_le_S))
    have hr_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    rw [div_le_div_iff₀ hSk_pos hr_pos, one_mul]
    have hmul : ((r : ℝ) + 1) * (L k : ℝ) ≤ (S k : ℝ) := by
      exact_mod_cast hM_eq.trans hM_le_S
    linarith
  let enum : ∀ k : ℕ, Fin (m k) ≃ ↥(B_st (stageOf k)) := fun k ↦
    (Fintype.equivFinOfCardEq (Fintype.card_coe (B_st (stageOf k)))).symm
  let word : ∀ k : ℕ, Fin (m k) → (Fin (ℓ k) → ℕ+) := fun k i ↦ (enum k i).1
  have hword_inj : ∀ k : ℕ, Function.Injective (word k) := fun k i j hij ↦
    (enum k).injective (Subtype.ext hij)
  have hword_mem : ∀ k i, word k i ∈ B_st (stageOf k) := fun k i ↦ (enum k i).2
  let blk : ∀ k : ℕ, Fin (m k) → (Fin (L k) → ℕ+) := fun k i ↦
    Fin.append (word k i) (fun _ : Fin 2 ↦ 2)
  let prefixWord : ∀ k : ℕ, (∀ j : ℕ, Fin (m j)) → (Fin (S k) → ℕ+) :=
    Nat.rec (fun _ ↦ Fin.elim0) (fun k ih ω ↦ Fin.append (ih ω) (blk k (ω k)))
  have hprefix_dep : ∀ k ω ω', (∀ j < k, ω j = ω' j) → prefixWord k ω = prefixWord k ω' := by
    intro k
    induction k with
    | zero => intro ω ω' _; rfl
    | succ k ih =>
      intro ω ω' h
      have h1 : prefixWord k ω = prefixWord k ω' := ih ω ω' fun j hj ↦ h j (Nat.lt_succ_of_lt hj)
      have h2 : ω k = ω' k := h k (Nat.lt_succ_self k)
      change Fin.append (prefixWord k ω) (blk k (ω k)) =
        Fin.append (prefixWord k ω') (blk k (ω' k))
      rw [h1, h2]
  have hprefix_apply : ∀ (k : ℕ) (ω : ∀ j : ℕ, Fin (m j)) {p : ℕ} (hp : p < k)
      (i : Fin (L p)) (hlt : S p + i.1 < S k),
      prefixWord k ω ⟨S p + i.1, hlt⟩ = blk p (ω p) i := by
    intro k
    induction k with
    | zero => intro _ _ hp; omega
    | succ k ih =>
      intro ω p hp i hlt
      change (Fin.append (prefixWord k ω) (blk k (ω k))) ⟨S p + i.1, hlt⟩ = blk p (ω p) i
      rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt_k | rfl
      · have hlt_Sk : S p + i.1 < S k := by
          have h1 : S (p + 1) ≤ S k := blockStart_mono hlt_k
          change S p + L p ≤ S k at h1; omega
        have heq : (⟨S p + i.1, hlt⟩ : Fin (S k + L k)) = Fin.castAdd (L k) ⟨S p + i.1, hlt_Sk⟩ :=
          rfl
        rw [heq, Fin.append_left]
        exact ih ω hlt_k i hlt_Sk
      · have heq : (⟨S p + i.1, hlt⟩ : Fin (S p + L p)) = Fin.natAdd (S p) i := rfl
        rw [heq, Fin.append_right]
  let a : ℕ → (∀ j : ℕ, Fin (m j)) → ℝ
    | 0, _ => 0
    | k + 1, ω => M.cylLeft (prefixWord (k + 1) ω)
  let b : ℕ → (∀ j : ℕ, Fin (m j)) → ℝ
    | 0, _ => 1
    | k + 1, ω => M.cylRight (prefixWord (k + 1) ω)
  have hle : ∀ k ω, a k ω ≤ b k ω := fun k ω ↦ by
    cases k with
    | zero => exact zero_le_one
    | succ k => exact (M.cylLeft_lt_cylRight (hS_pos_succ k) _).le
  have hsub_icc : ∀ k ω, Icc (a (k + 1) ω) (b (k + 1) ω) ⊆ Icc (a k ω) (b k ω) := fun k ω ↦ by
    cases k with
    | zero =>
      intro x hx
      exact ⟨(M.cylLeft_nonneg (hS_pos_succ 0) _).trans hx.1,
        hx.2.trans (M.cylRight_le_one (hS_pos_succ 0) _)⟩
    | succ k =>
      have hlen : 1 ≤ S (k + 1) + L (k + 1) := hS_pos_succ (k + 1)
      change Icc (M.cylLeft (Fin.append (prefixWord (k + 1) ω) (blk (k + 1) (ω (k + 1)))))
          (M.cylRight (Fin.append (prefixWord (k + 1) ω) (blk (k + 1) (ω (k + 1))))) ⊆
        Icc (M.cylLeft (prefixWord (k + 1) ω)) (M.cylRight (prefixWord (k + 1) ω))
      rw [← M.closure_cylinder_eq_Icc hlen, ← M.closure_cylinder_eq_Icc (hS_pos_succ k)]
      refine closure_mono ?_
      rw [M.cylinder_append_eq]
      exact inter_subset_left
  have ha_mono : ∀ k ω, a k ω ≤ a (k + 1) ω := fun k ω ↦
    (hsub_icc k ω (left_mem_Icc.mpr (hle (k + 1) ω))).1
  have hb_anti : ∀ k ω, b (k + 1) ω ≤ b k ω := fun k ω ↦
    (hsub_icc k ω (right_mem_Icc.mpr (hle (k + 1) ω))).2
  have ha_dep : ∀ k ω ω', (∀ j < k, ω j = ω' j) → a k ω = a k ω' := fun k ω ω' h ↦ by
    cases k with
    | zero => rfl
    | succ k => exact congrArg M.cylLeft (hprefix_dep (k + 1) ω ω' h)
  have hb_dep : ∀ k ω ω', (∀ j < k, ω j = ω' j) → b k ω = b k ω' := fun k ω ω' h ↦ by
    cases k with
    | zero => rfl
    | succ k => exact congrArg M.cylRight (hprefix_dep (k + 1) ω ω' h)
  set δ₂ : ℝ := min (M.l 2) (1 - M.r 2)
  have hδ₂_pos : 0 < δ₂ :=
    lt_min M.zero_lt_l_two_and_r_two_lt_one.1 (sub_pos.mpr M.zero_lt_l_two_and_r_two_lt_one.2)
  set C_buf : ℝ := 2 * Real.log M.C + 2 * M.γ * Real.log 2
  have hC_buf_nn : 0 ≤ C_buf := by
    have h1 := Real.log_pos M.hC
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h3 : 0 ≤ M.γ := (zero_lt_one.trans M.hγ).le
    positivity
  let g_err : ℕ → ℝ := fun j ↦ α * (ℓ j : ℝ) + 2 * ((S j + ℓ j : ℕ) : ℝ) * ρ (S j + ℓ j)
  let M_err : ℕ → ℝ :=
    fun k ↦ Finset.sup' (Finset.range (k + 1)) Finset.nonempty_range_add_one g_err
  let A_sum : ℕ → ℝ := fun k ↦
    (∑ j ∈ Finset.range (k + 1), (ℓ j : ℝ) * (ε_st j + ρ (ℓ j))) + (k : ℝ) * C_buf
  let F_gap : ℕ → ℝ := fun k ↦ α * (S k : ℝ) + M_err k + A_sum k
  let ε_gap : ℕ → ℝ := fun k ↦ δ₂ * Real.exp (-F_gap k)
  have hε_pos : ∀ k, 0 < ε_gap k := fun k ↦ mul_pos hδ₂_pos (Real.exp_pos _)
  have hM_err_mono : Monotone M_err := monotone_nat_of_le_succ fun k ↦
    Finset.sup'_le _ _ fun j hj ↦
      Finset.le_sup' g_err (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))
  have hA_sum_mono : Monotone A_sum := monotone_nat_of_le_succ fun k ↦ by
    dsimp [A_sum]
    conv_rhs => rw [Finset.sum_range_succ, Nat.cast_succ]
    have hterm : 0 ≤ (ℓ (k + 1) : ℝ) * (ε_st (k + 1) + ρ (ℓ (k + 1))) :=
      mul_nonneg (Nat.cast_nonneg _) (add_nonneg (by positivity) (hρ_pos _).le)
    linarith
  have hF_mono : Monotone F_gap := fun i j hij ↦ by
    have hS_ij : (S i : ℝ) ≤ (S j : ℝ) := by exact_mod_cast blockStart_mono hij
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hS_ij hα_pos.le) (hM_err_mono hij))
      (hA_sum_mono hij)
  have hε_anti : ∀ k, ε_gap (k + 1) ≤ ε_gap k := fun k ↦
    mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (hF_mono (Nat.le_succ k)))) hδ₂_pos.le
  have hsep : ∀ k ω ω', (∀ j < k, ω j = ω' j) → ω k ≠ ω' k →
      ∀ x ∈ Icc (a (k + 1) ω) (b (k + 1) ω),
      ∀ y ∈ Icc (a (k + 1) ω') (b (k + 1) ω'), ε_gap k ≤ |x - y| := by
    intro k ω ω' hpre hne x hx y hy
    let u₁ : Fin (S k + ℓ k) → ℕ+ := Fin.append (prefixWord k ω) (word k (ω k))
    let u₂ : Fin (S k + ℓ k) → ℕ+ := Fin.append (prefixWord k ω') (word k (ω' k))
    have hu_len : 1 ≤ S k + ℓ k := (hℓ1 k).trans (Nat.le_add_left (ℓ k) (S k))
    have hu_ne : u₁ ≠ u₂ := fun heq ↦ hne (hword_inj k (funext fun r ↦ by
      have := congrFun heq (Fin.natAdd (S k) r)
      simpa only [u₁, u₂, Fin.append_right] using this))
    have hsnoc_sub : M.cylinder (prefixWord (k + 1) ω) ⊆ M.cylinder (Fin.snoc u₁ 2) := by
      refine M.cylinder_prefix_subset (show S k + ℓ k + 1 ≤ S (k + 1) by
        change S k + ℓ k + 1 ≤ S k + (ℓ k + 2); omega)
        (prefixWord (k + 1) ω) (Fin.snoc u₁ 2) fun j ↦ ?_
      change Fin.append (prefixWord k ω) (blk k (ω k)) ⟨j.1, _⟩ = _
      cases j using Fin.lastCases with
      | last =>
        have heq : (⟨(Fin.last (S k + ℓ k)).1, by change S k + ℓ k < S k + (ℓ k + 2); omega⟩ :
            Fin (S k + L k)) = Fin.natAdd (S k) ⟨ℓ k, by dsimp [L]; omega⟩ := by
          ext; simp
        rw [heq, Fin.append_right, Fin.snoc_last]
        have heq2 : (⟨ℓ k, by omega⟩ : Fin (ℓ k + 2)) = Fin.natAdd (ℓ k) 0 := by ext; simp
        dsimp [blk]; rw [heq2, Fin.append_right]
      | cast i =>
        rw [Fin.snoc_castSucc]
        by_cases hi : i.1 < S k
        · have heq1 : (⟨(i.castSucc).1, by change i.1 < S k + (ℓ k + 2); omega⟩ :
              Fin (S k + L k)) = Fin.castAdd (L k) ⟨i.1, hi⟩ := rfl
          have heq2 : i = Fin.castAdd (ℓ k) ⟨i.1, hi⟩ := rfl
          rw [heq1, Fin.append_left]
          conv_rhs => rw [show u₁ = Fin.append (prefixWord k ω) (word k (ω k)) from rfl,
            heq2, Fin.append_left]
        · have hi_ge : S k ≤ i.1 := not_lt.mp hi
          have heq1 : (⟨(i.castSucc).1, by change i.1 < S k + (ℓ k + 2); omega⟩ :
              Fin (S k + L k)) = Fin.natAdd (S k) ⟨i.1 - S k, by dsimp [L]; omega⟩ := by
            ext; simp; omega
          have heq2 : i = Fin.natAdd (S k) ⟨i.1 - S k, by omega⟩ := by
            ext; simp; omega
          have heq3 : (⟨i.1 - S k, by omega⟩ : Fin (ℓ k + 2)) =
              Fin.castAdd 2 ⟨i.1 - S k, by omega⟩ := rfl
          rw [heq1, Fin.append_right]; dsimp [blk, u₁]
          conv_lhs => rw [heq3, Fin.append_left]
          conv_rhs => rw [heq2, Fin.append_right]
    have hu₂_sub : M.cylinder (prefixWord (k + 1) ω') ⊆ M.cylinder u₂ := by
      refine M.cylinder_prefix_subset (show S k + ℓ k ≤ S (k + 1) by
        change S k + ℓ k ≤ S k + (ℓ k + 2); omega)
        (prefixWord (k + 1) ω') u₂ fun j ↦ ?_
      change Fin.append (prefixWord k ω') (blk k (ω' k)) ⟨j.1, _⟩ = u₂ j
      by_cases hj : j.1 < S k
      · have heq1 : (⟨j.1, by change j.1 < S k + (ℓ k + 2); omega⟩ :
            Fin (S k + L k)) = Fin.castAdd (L k) ⟨j.1, hj⟩ := rfl
        have heq2 : j = Fin.castAdd (ℓ k) ⟨j.1, hj⟩ := rfl
        rw [heq1, Fin.append_left]
        conv_rhs => rw [show u₂ = Fin.append (prefixWord k ω') (word k (ω' k)) from rfl,
          heq2, Fin.append_left]
      · have hj_ge : S k ≤ j.1 := not_lt.mp hj
        have heq1 : (⟨j.1, by change j.1 < S k + (ℓ k + 2); omega⟩ :
            Fin (S k + L k)) = Fin.natAdd (S k) ⟨j.1 - S k, by dsimp [L]; omega⟩ := by
          ext; simp; omega
        have heq2 : j = Fin.natAdd (S k) ⟨j.1 - S k, by omega⟩ := by
          ext; simp; omega
        have heq3 : (⟨j.1 - S k, by omega⟩ : Fin (ℓ k + 2)) =
            Fin.castAdd 2 ⟨j.1 - S k, by omega⟩ := rfl
        rw [heq1, Fin.append_right]; dsimp [blk, u₂]
        conv_lhs => rw [heq3, Fin.append_left]
        conv_rhs => rw [heq2, Fin.append_right]
    have hx_snoc : x ∈ Icc (M.cylLeft (Fin.snoc u₁ 2)) (M.cylRight (Fin.snoc u₁ 2)) := by
      rw [← M.closure_cylinder_eq_Icc (Nat.succ_pos _)]
      refine closure_mono hsnoc_sub ?_
      rw [M.closure_cylinder_eq_Icc (hS_pos_succ k)]; exact hx
    have hy_u₂ : y ∈ Icc (M.cylLeft u₂) (M.cylRight u₂) := by
      rw [← M.closure_cylinder_eq_Icc hu_len]
      refine closure_mono hu₂_sub ?_
      rw [M.closure_cylinder_eq_Icc (hS_pos_succ k)]; exact hy
    obtain ⟨hx_l, hx_r⟩ := M.dist_to_cylinder_endpoints_ge_of_snoc_two hρ_dist hu_len u₁ hx_snoc
    have hxy_diam : δ₂ * Real.exp (-(((S k + ℓ k : ℕ) : ℝ) * ρ (S k + ℓ k))) *
        Metric.diam (M.cylinder u₁) ≤ |x - y| := by
      rcases M.cylRight_le_cylLeft_or_of_ne hu_len hu_ne with h12 | h21
      · have hle_sub : M.cylRight u₁ - x ≤ y - x := by linarith [hy_u₂.1]
        exact hx_r.trans (hle_sub.trans (by rw [abs_sub_comm]; exact le_abs_self _))
      · have hle_sub : x - M.cylLeft u₁ ≤ x - y := by linarith [hy_u₂.2]
        exact hx_l.trans (hle_sub.trans (le_abs_self _))
    obtain ⟨ξ, hξ_rep, hξ_cyl⟩ := M.exists_mem_repeller_cylinder u₁
    have hξ_blk : ∀ j < k, (M.toFun^[S j]) ξ ∈ M.cylinder (word j (ω j)) := fun j hj ↦ by
      rw [mem_cylinder_iff]; intro r
      rw [← Function.iterate_add_apply, add_comm r.1 (S j)]
      have hlt_Sk : S j + r.1 < S k := by
        have h1 : S (j + 1) ≤ S k := blockStart_mono hj
        change S j + L j ≤ S k at h1; dsimp [L] at h1; omega
      have hmem := (mem_cylinder_iff M).mp hξ_cyl (Fin.castAdd (ℓ k) ⟨S j + r.1, hlt_Sk⟩)
      have hval : (Fin.castAdd (ℓ k) (⟨S j + r.1, hlt_Sk⟩ : Fin (S k))).1 = S j + r.1 := rfl
      rw [hval] at hmem
      have happ : u₁ (Fin.castAdd (ℓ k) ⟨S j + r.1, hlt_Sk⟩) = word j (ω j) r := by
        rw [show u₁ = Fin.append (prefixWord k ω) (word k (ω k)) from rfl, Fin.append_left]
        have hpa : prefixWord k ω ⟨S j + r.1, hlt_Sk⟩ = blk j (ω j) (Fin.castAdd 2 r) :=
          hprefix_apply k ω hj (Fin.castAdd 2 r) hlt_Sk
        rw [hpa]; dsimp [blk]; rw [Fin.append_left]
      rwa [happ] at hmem
    have hξ_buf : ∀ j < k, ∀ t : Fin 2,
        M.coding ((M.toFun^[S j + ℓ j]) ξ) t.1 = 2 := fun j hj t ↦ by
      have hy_rep := M.repeller_iterate hξ_rep (S j + ℓ j)
      have hlt_Sk : S j + (ℓ j + t.1) < S k := by
        have h1 : S (j + 1) ≤ S k := blockStart_mono hj
        change S j + L j ≤ S k at h1; dsimp [L] at h1; omega
      have hmem := (mem_cylinder_iff M).mp hξ_cyl
        (Fin.castAdd (ℓ k) ⟨S j + (ℓ j + t.1), hlt_Sk⟩)
      have hval : (Fin.castAdd (ℓ k) (⟨S j + (ℓ j + t.1), hlt_Sk⟩ : Fin (S k))).1 =
          S j + (ℓ j + t.1) := rfl
      have happ : u₁ (Fin.castAdd (ℓ k) ⟨S j + (ℓ j + t.1), hlt_Sk⟩) = 2 := by
        rw [show u₁ = Fin.append (prefixWord k ω) (word k (ω k)) from rfl, Fin.append_left]
        have heq_idx : S j + (ℓ j + t.1) = S j + (Fin.natAdd (ℓ j) t : Fin (L j)).1 := rfl
        have hlt2 : S j + (Fin.natAdd (ℓ j) t : Fin (L j)).1 < S k := hlt_Sk
        have := hprefix_apply k ω hj (Fin.natAdd (ℓ j) t) hlt2
        simpa [blk, heq_idx] using this
      rw [hval, happ, ← add_assoc, add_comm (S j + ℓ j) t.1, Function.iterate_add_apply] at hmem
      exact M.coding_eq_of_mem_interval hmem
    have hξ_k : (M.toFun^[S k]) ξ ∈ M.cylinder (word k (ω k)) := by
      rw [mem_cylinder_iff]; intro r
      rw [← Function.iterate_add_apply, add_comm r.1 (S k)]
      have hmem := (mem_cylinder_iff M).mp hξ_cyl (Fin.natAdd (S k) r)
      have hval : (Fin.natAdd (S k) r).1 = S k + r.1 := rfl
      rw [hval] at hmem
      simpa only [u₁, Fin.append_right] using hmem
    have hlog_block : ∀ j : ℕ, (M.toFun^[S j]) ξ ∈ M.cylinder (word j (ω j)) →
        Real.log |deriv (M.toFun^[ℓ j]) ((M.toFun^[S j]) ξ)| ≤
          (α + ε_st j + ρ (ℓ j)) * (ℓ j : ℝ) := fun j hj_cyl ↦ by
      have h1 := (abs_le.mp (M.abs_log_deriv_add_log_diam_le hρ_dist (hℓ1 j) hj_cyl)).2
      have h2 := (abs_le.mp (hB_diam (stageOf j) (word j (ω j)) (hword_mem j (ω j)))).2
      have hℓ_pos' : (0 : ℝ) < (ℓ j : ℝ) := Nat.cast_pos.mpr (hℓ1 j)
      have h3 : -Real.log (Metric.diam (M.cylinder (word j (ω j)))) ≤
          (α + ε_st j) * (ℓ j : ℝ) := by
        have h2' : -Real.log (Metric.diam (M.cylinder (word j (ω j)))) / (ℓ j : ℝ) ≤
            α + ε_st j := (sub_le_iff_le_add.mp h2).trans_eq (add_comm _ α)
        exact (div_le_iff₀ hℓ_pos').mp h2'
      linarith
    have hlog_Sk : Real.log |deriv (M.toFun^[S k]) ξ| ≤
        ∑ j ∈ Finset.range k, ((α + ε_st j + ρ (ℓ j)) * (ℓ j : ℝ) + C_buf) := by
      have hsplit : ∀ p ≤ k, Real.log |deriv (M.toFun^[S p]) ξ| =
          ∑ j ∈ Finset.range p,
            (Real.log |deriv (M.toFun^[ℓ j]) ((M.toFun^[S j]) ξ)| +
              Real.log |deriv (M.toFun^[2]) ((M.toFun^[S j + ℓ j]) ξ)|) := by
        intro p hp
        induction p with
        | zero =>
          change Real.log |deriv (M.toFun^[0]) ξ| = ∑ j ∈ Finset.range 0, _
          simp
        | succ p ih =>
          have hSp : S (p + 1) = S p + (ℓ p + 2) := rfl
          rw [hSp, M.log_abs_deriv_iterate_add hξ_rep (S p) (ℓ p + 2),
            M.log_abs_deriv_iterate_add (M.repeller_iterate hξ_rep (S p)) (ℓ p) 2,
            ← Function.iterate_add_apply, add_comm (ℓ p) (S p),
            ih (Nat.le_of_succ_le hp), Finset.sum_range_succ]
      rw [hsplit k le_rfl]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj_lt := Finset.mem_range.mp hj
      have h1 := hlog_block j (hξ_blk j hj_lt)
      have h2 := (abs_le.mp (M.log_abs_deriv_buffer_le (M.repeller_iterate hξ_rep (S j + ℓ j))
        (hξ_buf j hj_lt 0) (hξ_buf j hj_lt 1) le_rfl)).2
      linarith
    have hlog_u₁ : Real.log |deriv (M.toFun^[S k + ℓ k]) ξ| ≤
        α * (S k : ℝ) + α * (ℓ k : ℝ) +
          (∑ j ∈ Finset.range (k + 1), (ℓ j : ℝ) * (ε_st j + ρ (ℓ j))) + (k : ℝ) * C_buf := by
      rw [M.log_abs_deriv_iterate_add hξ_rep (S k) (ℓ k)]
      have hsum_ℓ : ∑ j ∈ Finset.range k, (ℓ j : ℝ) ≤ (S k : ℝ) := by
        rw [hS_sum_all k]
        exact Finset.sum_le_sum fun j _ ↦ by exact_mod_cast Nat.le_add_right (ℓ j) 2
      have hsplit_sum : ∑ j ∈ Finset.range k, ((α + ε_st j + ρ (ℓ j)) * (ℓ j : ℝ) + C_buf) =
          α * (∑ j ∈ Finset.range k, (ℓ j : ℝ)) +
            (∑ j ∈ Finset.range k, (ℓ j : ℝ) * (ε_st j + ρ (ℓ j))) + (k : ℝ) * C_buf := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          Finset.mul_sum, ← Finset.sum_add_distrib]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
      have h1 := hlog_Sk
      rw [hsplit_sum] at h1
      have h2 := hlog_block k hξ_k
      have h3 : α * (∑ j ∈ Finset.range k, (ℓ j : ℝ)) ≤ α * (S k : ℝ) :=
        mul_le_mul_of_nonneg_left hsum_ℓ hα_pos.le
      rw [Finset.sum_range_succ]
      linarith
    have hdiam_log := (abs_le.mp (M.abs_log_deriv_add_log_diam_le hρ_dist hu_len hξ_cyl)).1
    have hneg_log_diam : -Real.log (Metric.diam (M.cylinder u₁)) ≤
        Real.log |deriv (M.toFun^[S k + ℓ k]) ξ| + ((S k + ℓ k : ℕ) : ℝ) * ρ (S k + ℓ k) := by
      linarith
    have hF_ge : α * (S k : ℝ) + α * (ℓ k : ℝ) +
        2 * ((S k + ℓ k : ℕ) : ℝ) * ρ (S k + ℓ k) + A_sum k ≤ F_gap k := by
      have hg_le : g_err k ≤ M_err k :=
        Finset.le_sup' g_err (Finset.mem_range.mpr (Nat.lt_succ_self k))
      dsimp [F_gap, g_err] at hg_le ⊢
      linarith
    have hdiam_ge : Real.exp (-F_gap k) ≤
        Real.exp (-(((S k + ℓ k : ℕ) : ℝ) * ρ (S k + ℓ k))) * Metric.diam (M.cylinder u₁) := by
      rw [← Real.exp_log (M.diam_cylinder_pos hu_len u₁), ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      dsimp [A_sum] at hF_ge
      linarith
    calc ε_gap k = δ₂ * Real.exp (-F_gap k) := rfl
      _ ≤ δ₂ * (Real.exp (-(((S k + ℓ k : ℕ) : ℝ) * ρ (S k + ℓ k))) *
            Metric.diam (M.cylinder u₁)) := mul_le_mul_of_nonneg_left hdiam_ge hδ₂_pos.le
      _ = δ₂ * Real.exp (-(((S k + ℓ k : ℕ) : ℝ) * ρ (S k + ℓ k))) *
            Metric.diam (M.cylinder u₁) := by ring
      _ ≤ |x - y| := hxy_diam
  have hmem : ∀ ω x, (∀ k, x ∈ Icc (a k ω) (b k ω)) →
    x ∈ M.lyapunovLevelSet (ENNReal.ofReal α) := by
    intro ω x hx_icc
    let seq : ℕ → ℕ+ := concatBlocks L hL1 (fun k ↦ blk k (ω k))
    have hseq_at : ∀ k (i : Fin (L k)), seq (S k + i.1) = blk k (ω k) i :=
      fun k i ↦ concatBlocks_spec L hL1 (fun q ↦ blk q (ω q)) k i
    have hprefix_seq : ∀ k : ℕ, ∀ j : Fin (S k), seq j.1 = prefixWord k ω j := by
      intro k
      induction k with
      | zero => intro j; exact Fin.elim0 j
      | succ k ih =>
        intro j
        by_cases hj : j.1 < S k
        · have heq : j = Fin.castAdd (L k) ⟨j.1, hj⟩ := rfl
          change seq j.1 = (Fin.append (prefixWord k ω) (blk k (ω k))) j
          rw [heq, Fin.append_left]
          exact ih ⟨j.1, hj⟩
        · have hj_ge : S k ≤ j.1 := not_lt.mp hj
          have hj_lt : j.1 < S k + L k := j.2
          have hj_sub : j.1 - S k < L k := by omega
          let i : Fin (L k) := ⟨j.1 - S k, hj_sub⟩
          have heq1 : j.1 = S k + i.1 := by dsimp [i]; omega
          have heq2 : j = Fin.natAdd (S k) i := by ext; simp [i]; omega
          change seq j.1 = (Fin.append (prefixWord k ω) (blk k (ω k))) j
          rw [heq1, heq2, Fin.append_right]
          exact hseq_at k i
    have h2 : ∀ N : ℕ, ∃ p ≥ N + 2, seq (p - 2) = 2 ∧ seq (p - 1) = 2 := by
      intro N
      have h2k : ∀ k : ℕ, 2 * k ≤ S k := fun k ↦ by
        induction k with
        | zero => exact le_refl 0
        | succ k ih => change 2 * (k + 1) ≤ S k + L k; have := hL1 k; dsimp [L] at *; omega
      refine ⟨S (N + 1), by have := h2k (N + 1); omega, ?_, ?_⟩
      · have hL_ge : 2 ≤ L N := by dsimp [L]; omega
        have hSN : S (N + 1) = S N + L N := rfl
        have heq : S (N + 1) - 2 = S N + (L N - 2) := by rw [hSN]; omega
        rw [heq, hseq_at N ⟨L N - 2, by dsimp [L]; omega⟩]
        have heq2 : (⟨L N - 2, by dsimp [L]; omega⟩ : Fin (L N)) = Fin.natAdd (ℓ N) 0 :=
          Fin.ext (by dsimp [L]; omega)
        dsimp [blk]; rw [heq2, Fin.append_right]
      · have hL_ge := hL1 N
        have hSN : S (N + 1) = S N + L N := rfl
        have heq : S (N + 1) - 1 = S N + (L N - 1) := by rw [hSN]; omega
        rw [heq, hseq_at N ⟨L N - 1, by dsimp [L]; omega⟩]
        have heq2 : (⟨L N - 1, by dsimp [L]; omega⟩ : Fin (L N)) = Fin.natAdd (ℓ N) 1 :=
          Fin.ext (by dsimp [L])
        dsimp [blk]; rw [heq2, Fin.append_right]
    have hx_cyl : ∀ n : ℕ, x ∈ closure (M.cylinder (fun j : Fin n ↦ seq j.1)) := fun n ↦ by
      have hn_le : n ≤ S (n + 1) := (Nat.le_succ n).trans (id_le_blockStart hL1 (n + 1))
      have hsub := M.cylinder_prefix_subset hn_le (prefixWord (n + 1) ω)
        (fun j : Fin n ↦ seq j.1) fun j ↦ (hprefix_seq (n + 1) ⟨j.1, by omega⟩).symm
      refine closure_mono hsub ?_
      rw [M.closure_cylinder_eq_Icc (hS_pos_succ n)]
      exact hx_icc (n + 1)
    obtain ⟨hx_rep, hx_cod⟩ := M.mem_repeller_of_nested_closure_cylinder_two seq h2 hx_cyl
    let y : ℕ → ℝ := fun k ↦ (M.toFun^[S k]) x
    let z : ℕ → ℝ := fun k ↦ (M.toFun^[ℓ k]) (y k)
    have hy_rep : ∀ k, y k ∈ M.repeller := fun k ↦ M.repeller_iterate hx_rep (S k)
    have hz_rep : ∀ k, z k ∈ M.repeller := fun k ↦ M.repeller_iterate (hy_rep k) (ℓ k)
    have hy_cyl : ∀ k, y k ∈ M.cylinder (word k (ω k)) := fun k ↦ by
      rw [mem_cylinder_iff]; intro r
      have hmem_int := M.mem_interval_coding (hy_rep k) r.1
      have hcod : M.coding (y k) r.1 = word k (ω k) r := by
        rw [M.coding_iterate hx_rep (S k) r.1, add_comm r.1 (S k), hx_cod (S k + r.1),
          show (r : ℕ) = (Fin.castAdd 2 r : Fin (L k)).1 from rfl,
          hseq_at k (Fin.castAdd 2 r)]
        dsimp [blk]; rw [Fin.append_left]
      rwa [hcod] at hmem_int
    have hz_cod : ∀ k (t : Fin 2), M.coding (z k) t.1 = 2 := fun k t ↦ by
      rw [M.coding_iterate (hy_rep k) (ℓ k) t.1, M.coding_iterate hx_rep (S k) (t.1 + ℓ k),
        show t.1 + ℓ k + S k = S k + (Fin.natAdd (ℓ k) t : Fin (L k)).1 by simp; omega,
        hx_cod, hseq_at k (Fin.natAdd (ℓ k) t)]
      dsimp [blk]; rw [Fin.append_right]
    have hblk_tend : Tendsto (fun k : ℕ ↦
        Real.log |deriv (M.toFun^[L k]) (y k)| / (L k : ℝ)) atTop (𝓝 α) := by
      have herr_bound : Tendsto (fun k : ℕ ↦
          (ℓ k : ℝ) / (L k : ℝ) * (ρ (ℓ k) + ε_st k) + (C_buf + 2 * α) / (L k : ℝ))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun k ↦ (1 : ℝ) * (ρ (ℓ k) + ε_st k)) atTop (𝓝 (1 * (0 + 0))) :=
          tendsto_const_nhds.mul ((hρ_tend.comp hℓ_tend).add hε_st_tend)
        have h2 : Tendsto (fun k ↦ (C_buf + 2 * α) / (L k : ℝ)) atTop (𝓝 0) :=
          (tendsto_const_div_atTop_nhds_zero_nat _).comp hL_tend
        have hsum : Tendsto (fun k ↦ (1 : ℝ) * (ρ (ℓ k) + ε_st k) + (C_buf + 2 * α) / (L k : ℝ))
            atTop (𝓝 0) := by
          simpa only [add_zero, mul_zero] using h1.add h2
        refine squeeze_zero' (Eventually.of_forall fun k ↦
          add_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
              (add_nonneg (hρ_pos _).le (by dsimp [ε_st]; positivity)))
            (div_nonneg (add_nonneg hC_buf_nn (mul_nonneg zero_le_two hα_pos.le))
              (Nat.cast_nonneg _)))
          (Eventually.of_forall fun k ↦ ?_) hsum
        have hL_pos : (0 : ℝ) < (L k : ℝ) := Nat.cast_pos.mpr (hL1 k)
        have hle1 : (ℓ k : ℝ) / (L k : ℝ) ≤ 1 := by
          rw [div_le_one hL_pos]; exact_mod_cast Nat.le_add_right (ℓ k) 2
        gcongr
        exact add_nonneg (hρ_pos _).le (by dsimp [ε_st]; positivity)
      rw [← tendsto_sub_nhds_zero_iff]
      refine squeeze_zero_norm' (Eventually.of_forall fun k ↦ ?_) herr_bound
      have hL_pos : (0 : ℝ) < (L k : ℝ) := Nat.cast_pos.mpr (hL1 k)
      have hℓ_pos' : (0 : ℝ) < (ℓ k : ℝ) := Nat.cast_pos.mpr (hℓ1 k)
      have hL_eq : (L k : ℝ) = (ℓ k : ℝ) + 2 := by dsimp [L]; push_cast; ring
      have hsplit : Real.log |deriv (M.toFun^[L k]) (y k)| / (L k : ℝ) - α =
          (ℓ k : ℝ) / (L k : ℝ) * (Real.log |deriv (M.toFun^[ℓ k]) (y k)| / (ℓ k : ℝ) - α) +
            (Real.log |deriv (M.toFun^[2]) (z k)| - 2 * α) / (L k : ℝ) := by
        change Real.log |deriv (M.toFun^[ℓ k + 2]) (y k)| / (L k : ℝ) - α = _
        rw [M.log_abs_deriv_iterate_add (hy_rep k) (ℓ k) 2]
        change (Real.log |deriv (M.toFun^[ℓ k]) (y k)| +
            Real.log |deriv (M.toFun^[2]) (z k)|) / (L k : ℝ) - α = _
        field_simp [hL_pos.ne', hℓ_pos'.ne']; rw [hL_eq]; ring
      have hdist1 : |Real.log |deriv (M.toFun^[ℓ k]) (y k)| / (ℓ k : ℝ) - α| ≤
          ρ (ℓ k) + ε_st k := by
        have ha := M.abs_log_deriv_add_log_diam_le hρ_dist (hℓ1 k) (hy_cyl k)
        have hb := hB_diam (stageOf k) (word k (ω k)) (hword_mem k (ω k))
        have hdiv : |Real.log |deriv (M.toFun^[ℓ k]) (y k)| / (ℓ k : ℝ) -
            (-Real.log (Metric.diam (M.cylinder (word k (ω k))))) / (ℓ k : ℝ)| ≤ ρ (ℓ k) := by
          rw [show Real.log |deriv (M.toFun^[ℓ k]) (y k)| / (ℓ k : ℝ) -
              (-Real.log (Metric.diam (M.cylinder (word k (ω k))))) / (ℓ k : ℝ) =
              (Real.log |deriv (M.toFun^[ℓ k]) (y k)| +
                Real.log (Metric.diam (M.cylinder (word k (ω k))))) / (ℓ k : ℝ) by ring,
            abs_div, abs_of_pos hℓ_pos', div_le_iff₀ hℓ_pos', mul_comm]
          exact ha
        exact (abs_sub_le _ _ _).trans (add_le_add hdiv hb)
      have hdist2 : |Real.log |deriv (M.toFun^[2]) (z k)| - 2 * α| ≤ C_buf + 2 * α := by
        have hbuf := M.log_abs_deriv_buffer_le (hz_rep k) (hz_cod k 0) (hz_cod k 1) le_rfl
        have h2a : |2 * α| = 2 * α := abs_of_pos (by positivity)
        exact (abs_sub _ _).trans (by linarith)
      rw [Real.norm_eq_abs, hsplit]
      calc |((ℓ k : ℝ) / (L k : ℝ)) * (Real.log |deriv (M.toFun^[ℓ k]) (y k)| / (ℓ k : ℝ) - α) +
              (Real.log |deriv (M.toFun^[2]) (z k)| - 2 * α) / (L k : ℝ)|
          ≤ |((ℓ k : ℝ) / (L k : ℝ)) * (Real.log |deriv (M.toFun^[ℓ k]) (y k)| / (ℓ k : ℝ) - α)| +
              |(Real.log |deriv (M.toFun^[2]) (z k)| - 2 * α) / (L k : ℝ)| := abs_add_le _ _
        _ = ((ℓ k : ℝ) / (L k : ℝ)) * |Real.log |deriv (M.toFun^[ℓ k]) (y k)| / (ℓ k : ℝ) - α| +
              |Real.log |deriv (M.toFun^[2]) (z k)| - 2 * α| / (L k : ℝ) := by
            rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (ℓ k : ℝ) / (L k : ℝ)),
              abs_div, abs_of_pos hL_pos]
        _ ≤ (ℓ k : ℝ) / (L k : ℝ) * (ρ (ℓ k) + ε_st k) + (C_buf + 2 * α) / (L k : ℝ) := by
            gcongr
    obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hblk_tend 1 zero_lt_one
    let B₀ : ℝ := ∑ j ∈ Finset.range K₀, |(Real.log |deriv (M.toFun^[L j]) (y j)|)|
    have hB₀_nn : 0 ≤ B₀ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hblk_lin : ∀ k : ℕ, |(Real.log |deriv (M.toFun^[L k]) (y k)|)| ≤
        (α + 1) * (L k : ℝ) + B₀ := fun k ↦ by
      by_cases hk : k < K₀
      · have h1 := Finset.single_le_sum (f := fun j ↦ |(Real.log |deriv (M.toFun^[L j]) (y j)|)|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr hk)
        have h2 : 0 ≤ (α + 1) * (L k : ℝ) := by positivity
        linarith
      · have hk_ge : K₀ ≤ k := not_lt.mp hk
        have hL_pos : (0 : ℝ) < (L k : ℝ) := Nat.cast_pos.mpr (hL1 k)
        have hdist : |Real.log |deriv (M.toFun^[L k]) (y k)| / (L k : ℝ) - α| < 1 :=
          hK₀ k hk_ge
        have h1 : |Real.log |deriv (M.toFun^[L k]) (y k)| / (L k : ℝ)| ≤ α + 1 := by
          have := abs_sub_le (Real.log |deriv (M.toFun^[L k]) (y k)| / (L k : ℝ)) α 0
          simp only [sub_zero, abs_of_pos hα_pos] at this
          linarith
        rw [abs_div, abs_of_pos hL_pos, div_le_iff₀ hL_pos] at h1
        linarith
    have hrem_le : ∀ k : ℕ, ∀ r : ℕ, r < L k →
        |(Real.log |deriv (M.toFun^[r]) (y k)|)| ≤ (α + 1 + Real.log M.C) * (L k : ℝ) + B₀ := by
      intro k r hr
      have hlo : -((L k : ℝ) * Real.log M.C) ≤ Real.log |deriv (M.toFun^[r]) (y k)| := by
        have h1 := M.neg_mul_log_C_le_log_abs_deriv_iterate (hy_rep k) r
        have h2 : (r : ℝ) * Real.log M.C ≤ (L k : ℝ) * Real.log M.C :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hr.le) (Real.log_pos M.hC).le
        linarith
      have hhi : Real.log |deriv (M.toFun^[r]) (y k)| ≤
          Real.log |deriv (M.toFun^[L k]) (y k)| + (L k : ℝ) * Real.log M.C := by
        have hLk_eq : L k = r + (L k - r) := (Nat.add_sub_of_le hr.le).symm
        have hadd : Real.log |deriv (M.toFun^[L k]) (y k)| =
            Real.log |deriv (M.toFun^[r]) (y k)| +
              Real.log |deriv (M.toFun^[L k - r]) ((M.toFun^[r]) (y k))| := by
          conv_lhs => rw [hLk_eq]
          exact M.log_abs_deriv_iterate_add (hy_rep k) r (L k - r)
        have hrem_lo := M.neg_mul_log_C_le_log_abs_deriv_iterate
          (M.repeller_iterate (hy_rep k) r) (L k - r)
        have h2 : ((L k - r : ℕ) : ℝ) * Real.log M.C ≤ (L k : ℝ) * Real.log M.C :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (L k) r) (Real.log_pos M.hC).le
        linarith
      have habs_lk := (abs_le.mp (hblk_lin k)).2
      rw [abs_le]
      constructor
      · linarith [show 0 ≤ (α + 1) * (L k : ℝ) + B₀ by positivity]
      · linarith
    have htend := M.tendsto_log_deriv_div_of_blocks_of_tendsto hx_rep hL1 hLS_tend hS_atTop
      hblk_tend (add_nonneg (add_nonneg hα_pos.le zero_le_one) (Real.log_pos M.hC).le)
      hB₀_nn hrem_le
    refine ⟨hx_rep, ?_⟩
    rw [EReal.coe_ennreal_ofReal, max_eq_left hα_pos.le]
    exact EReal.tendsto_coe.mpr htend
  have hlog_m_tend : Tendsto (fun k : ℕ ↦ Real.log (m k : ℝ) / (S k : ℝ)) atTop (𝓝 0) := by
    have hbound : Tendsto (fun k : ℕ ↦ (α + ε_st k) * ((L k : ℝ) / (S k : ℝ)))
        atTop (𝓝 ((α + 0) * 0)) :=
      ((tendsto_const_nhds (x := α)).add hε_st_tend).mul hLS_tend
    rw [add_zero, mul_zero] at hbound
    refine squeeze_zero' (Eventually.of_forall fun k ↦ div_nonneg (Real.log_nonneg (by
      exact_mod_cast (by have := hm k; omega : 1 ≤ m k))) (Nat.cast_nonneg _)) ?_ hbound
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hSk_pos : (0 : ℝ) < (S k : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le hk (id_le_blockStart hL1 k))
    have hsum_le : (m k : ℝ) * Real.exp (-(α + ε_st k) * (ℓ k : ℝ)) ≤ 1 := by
      have hterm : ∀ w ∈ B_st (stageOf k),
          Real.exp (-(α + ε_st k) * (ℓ k : ℝ)) ≤ Metric.diam (M.cylinder w) := fun w hw ↦ by
        have h1 := (abs_le.mp (hB_diam (stageOf k) w hw)).2
        have hℓ_pos' : (0 : ℝ) < (ℓ k : ℝ) := Nat.cast_pos.mpr (hℓ1 k)
        have h2 : -Real.log (Metric.diam (M.cylinder w)) ≤ (α + ε_st k) * (ℓ k : ℝ) := by
          have h1' : -Real.log (Metric.diam (M.cylinder w)) / (ℓ k : ℝ) ≤ α + ε_st k :=
            (sub_le_iff_le_add.mp h1).trans_eq (add_comm _ α)
          exact (div_le_iff₀ hℓ_pos').mp h1'
        have h3 : -(α + ε_st k) * (ℓ k : ℝ) ≤ Real.log (Metric.diam (M.cylinder w)) := by linarith
        calc Real.exp (-(α + ε_st k) * (ℓ k : ℝ))
            ≤ Real.exp (Real.log (Metric.diam (M.cylinder w))) := Real.exp_le_exp.mpr h3
          _ = Metric.diam (M.cylinder w) := Real.exp_log (M.diam_cylinder_pos (hℓ1 k) w)
      have hsum := (Finset.sum_le_sum hterm).trans (M.prod_volume_le_one_of_finset (hℓ1 k) _)
      simpa only [Finset.sum_const, nsmul_eq_mul] using hsum
    have hm_pos : (0 : ℝ) < (m k : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) (hm k)
    have hm_le_exp : (m k : ℝ) ≤ Real.exp ((α + ε_st k) * (ℓ k : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_right hsum_le (Real.exp_pos ((α + ε_st k) * (ℓ k : ℝ))).le
      rwa [mul_assoc, ← Real.exp_add, show -(α + ε_st k) * (ℓ k : ℝ) + (α + ε_st k) * (ℓ k : ℝ) =
        0 by ring, Real.exp_zero, mul_one, one_mul] at h1
    have hlog_le : Real.log (m k : ℝ) ≤ (α + ε_st k) * (ℓ k : ℝ) :=
      (Real.log_le_log hm_pos hm_le_exp).trans_eq (Real.log_exp _)
    have hℓ_le_L : (ℓ k : ℝ) ≤ (L k : ℝ) := by exact_mod_cast Nat.le_add_right (ℓ k) 2
    calc Real.log (m k : ℝ) / (S k : ℝ)
        ≤ ((α + ε_st k) * (ℓ k : ℝ)) / (S k : ℝ) := div_le_div_of_nonneg_right hlog_le hSk_pos.le
      _ ≤ ((α + ε_st k) * (L k : ℝ)) / (S k : ℝ) := by gcongr
      _ = (α + ε_st k) * ((L k : ℝ) / (S k : ℝ)) := by ring
  have hg_err_tend : Tendsto (fun k : ℕ ↦ g_err k / (S k : ℝ)) atTop (𝓝 0) := by
    have heq : (fun k : ℕ ↦ g_err k / (S k : ℝ)) =ᶠ[atTop]
        fun k : ℕ ↦ α * ((ℓ k : ℝ) / (S k : ℝ)) +
          2 * (1 + (ℓ k : ℝ) / (S k : ℝ)) * ρ (S k + ℓ k) := by
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hSk_ne : (S k : ℝ) ≠ 0 :=
        (Nat.cast_pos.mpr (lt_of_lt_of_le hk (id_le_blockStart hL1 k))).ne'
      dsimp [g_err]; push_cast; field_simp [hSk_ne]
    have hℓS_tend : Tendsto (fun k : ℕ ↦ (ℓ k : ℝ) / (S k : ℝ)) atTop (𝓝 0) :=
      squeeze_zero (fun k ↦ by positivity) (fun k ↦ div_le_div_of_nonneg_right
        (by exact_mod_cast Nat.le_add_right (ℓ k) 2) (Nat.cast_nonneg _)) hLS_tend
    have hSℓ_tend : Tendsto (fun k ↦ S k + ℓ k) atTop atTop :=
      tendsto_atTop_mono (fun k ↦ Nat.le_add_left (ℓ k) (S k)) hℓ_tend
    have hlim : Tendsto (fun k : ℕ ↦ α * ((ℓ k : ℝ) / (S k : ℝ)) +
        2 * (1 + (ℓ k : ℝ) / (S k : ℝ)) * ρ (S k + ℓ k)) atTop
        (𝓝 (α * 0 + 2 * (1 + 0) * 0)) :=
      (hℓS_tend.const_mul α).add
        ((((hℓS_tend.const_add 1).const_mul 2).mul (hρ_tend.comp hSℓ_tend)))
    rw [mul_zero, add_zero, mul_zero, add_zero] at hlim
    exact hlim.congr' heq.symm
  have hM_err_tend : Tendsto (fun k : ℕ ↦ M_err k / (S k : ℝ)) atTop (𝓝 0) :=
    sup_range_div_tendsto_zero blockStart_mono hS_atTop
      (fun k ↦ add_nonneg (mul_nonneg hα_pos.le (Nat.cast_nonneg _))
        (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) (hρ_pos _).le))
      hg_err_tend
  have hA_sum_tend : Tendsto (fun k : ℕ ↦ A_sum k / (S k : ℝ)) atTop (𝓝 0) := by
    have ha1_tend : Tendsto (fun j : ℕ ↦ ε_st j + ρ (ℓ j)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, add_zero] using hε_st_tend.add (hρ_tend.comp hℓ_tend)
    have h1 := weighted_sum_div_tendsto_zero hLS_tend hS_atTop
      (fun j ↦ add_nonneg (by positivity) (hρ_pos _).le) ha1_tend
    have ha2_tend : Tendsto (fun j : ℕ ↦ (1 : ℝ) / (L j : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat 1).comp hL_tend
    have h2 := (weighted_sum_div_tendsto_zero hLS_tend hS_atTop
      (fun j ↦ by positivity) ha2_tend).const_mul C_buf
    rw [mul_zero] at h2
    refine squeeze_zero (fun k ↦ div_nonneg (by
      dsimp [A_sum]
      exact add_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _)
        (add_nonneg (by positivity) (hρ_pos _).le)) (mul_nonneg (Nat.cast_nonneg _) hC_buf_nn))
      (Nat.cast_nonneg _)) (fun k ↦ ?_) (by simpa only [add_zero] using h1.add h2)
    have hsum1 : ∑ j ∈ Finset.range (k + 1), (ℓ j : ℝ) * (ε_st j + ρ (ℓ j)) ≤
        ∑ j ∈ Finset.range (k + 1), (L j : ℝ) * (ε_st j + ρ (ℓ j)) :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.le_add_right (ℓ j) 2) (add_nonneg (by positivity) (hρ_pos _).le)
    have hsum2 : (k : ℝ) ≤ ∑ j ∈ Finset.range (k + 1), (L j : ℝ) * (1 / (L j : ℝ)) := by
      have h1_eq : ∑ j ∈ Finset.range (k + 1), (L j : ℝ) * (1 / (L j : ℝ)) = (k : ℝ) + 1 := by
        calc ∑ j ∈ Finset.range (k + 1), (L j : ℝ) * (1 / (L j : ℝ))
            = ∑ _j ∈ Finset.range (k + 1), (1 : ℝ) :=
              Finset.sum_congr rfl fun j _ ↦ by
                have hLj_ne : (L j : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hL1 j)).ne'
                field_simp [hLj_ne]
          _ = (k : ℝ) + 1 := by simp
      linarith
    have hA_le : A_sum k ≤ ∑ j ∈ Finset.range (k + 1), (L j : ℝ) * (ε_st j + ρ (ℓ j)) +
        C_buf * ∑ j ∈ Finset.range (k + 1), (L j : ℝ) * (1 / (L j : ℝ)) := by
      dsimp [A_sum]
      nlinarith [mul_le_mul_of_nonneg_left hsum2 hC_buf_nn]
    calc A_sum k / (S k : ℝ)
        ≤ (∑ j ∈ Finset.range (k + 1), (L j : ℝ) * (ε_st j + ρ (ℓ j)) +
            C_buf * ∑ j ∈ Finset.range (k + 1), (L j : ℝ) * (1 / (L j : ℝ))) / (S k : ℝ) :=
          div_le_div_of_nonneg_right hA_le (Nat.cast_nonneg _)
      _ = (∑ j ∈ Finset.range (k + 1), (L j : ℝ) * (ε_st j + ρ (ℓ j))) / (S k : ℝ) +
            C_buf * ((∑ j ∈ Finset.range (k + 1), (L j : ℝ) * (1 / (L j : ℝ))) / (S k : ℝ)) := by
          ring
  have hden_tend : Tendsto (fun k : ℕ ↦
      (-Real.log ((m k : ℝ) * ε_gap k)) / (S k : ℝ)) atTop (𝓝 α) := by
    have heq : (fun k : ℕ ↦ (-Real.log ((m k : ℝ) * ε_gap k)) / (S k : ℝ)) =ᶠ[atTop]
        fun k : ℕ ↦ α - Real.log (m k : ℝ) / (S k : ℝ) - Real.log δ₂ / (S k : ℝ) +
          M_err k / (S k : ℝ) + A_sum k / (S k : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hSk_ne : (S k : ℝ) ≠ 0 :=
        (Nat.cast_pos.mpr (lt_of_lt_of_le hk (id_le_blockStart hL1 k))).ne'
      have hm_pos : (0 : ℝ) < (m k : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) (hm k)
      dsimp [ε_gap]
      rw [Real.log_mul hm_pos.ne' (mul_pos hδ₂_pos (Real.exp_pos _)).ne',
        Real.log_mul hδ₂_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
      dsimp [F_gap]; field_simp [hSk_ne]; ring
    have hlim : Tendsto (fun k : ℕ ↦ α - Real.log (m k : ℝ) / (S k : ℝ) -
        Real.log δ₂ / (S k : ℝ) + M_err k / (S k : ℝ) + A_sum k / (S k : ℝ))
        atTop (𝓝 (α - 0 - 0 + 0 + 0)) :=
      (((tendsto_const_nhds.sub hlog_m_tend).sub
        ((tendsto_const_nhds (x := Real.log δ₂)).div_atTop hS_atTop)).add hM_err_tend).add
        hA_sum_tend
    rw [sub_zero, sub_zero, add_zero, add_zero] at hlim
    exact hlim.congr' heq.symm
  have hnum_ge : ∀ k : ℕ, 1 ≤ k →
      s * α + η / 4 ≤ Real.log (∏ j ∈ Finset.range k, (m j : ℝ)) / (S k : ℝ) := by
    intro k hk
    have hSk_pos : (0 : ℝ) < (S k : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le hk (id_le_blockStart hL1 k))
    have hm_pos : ∀ j, (m j : ℝ) ≠ 0 := fun j ↦ by
      exact_mod_cast (by have := hm j; omega : m j ≠ 0)
    have hprod_log : (s * α + η / 4) * (S k : ℝ) ≤ Real.log (∏ j ∈ Finset.range k, (m j : ℝ)) := by
      rw [Real.log_prod (fun j _ ↦ hm_pos j), hS_sum_all k, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have h1 : (s * α + η / 4) * (L j : ℝ) ≤ (s * α + η / 2) * (ℓ j : ℝ) := by
        rw [show (L j : ℝ) = (ℓ j : ℝ) + 2 by dsimp [L]; push_cast; ring]
        exact hN₀_ge (ℓ j) (hℓ_N₀ (stageOf j))
      exact h1.trans (hB_ent (stageOf j))
    exact (le_div_iff₀ hSk_pos).mpr hprod_log
  have hs_ev : ∀ᶠ k : ℕ in atTop,
      (1 : ℝ) ≤ (∏ j ∈ Finset.range k, (m j : ℝ)) * ((m k : ℝ) * ε_gap k) ^ s := by
    have htend_s : Tendsto (fun k : ℕ ↦ s * ((-Real.log ((m k : ℝ) * ε_gap k)) / (S k : ℝ)))
        atTop (𝓝 (s * α)) := hden_tend.const_mul s
    have hlt_tgt : s * α < s * α + η / 4 := by linarith
    filter_upwards [eventually_ge_atTop 1, htend_s.eventually (gt_mem_nhds hlt_tgt)] with k hk hlt
    have hSk_pos : (0 : ℝ) < (S k : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le hk (id_le_blockStart hL1 k))
    have hme_pos : 0 < (m k : ℝ) * ε_gap k :=
      mul_pos (by exact_mod_cast lt_of_lt_of_le (by norm_num) (hm k)) (hε_pos k)
    have hP_pos : 0 < ∏ j ∈ Finset.range k, (m j : ℝ) :=
      Finset.prod_pos fun j _ ↦ by exact_mod_cast lt_of_lt_of_le (by norm_num) (hm j)
    have h1 : s * (-Real.log ((m k : ℝ) * ε_gap k)) ≤ (s * α + η / 4) * (S k : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hlt.le hSk_pos.le
      have hmul_eq : s * (-Real.log ((m k : ℝ) * ε_gap k) / (S k : ℝ)) * (S k : ℝ) =
          s * (-Real.log ((m k : ℝ) * ε_gap k)) := by field_simp [hSk_pos.ne']
      rwa [hmul_eq] at hmul
    have h2 : (s * α + η / 4) * (S k : ℝ) ≤ Real.log (∏ j ∈ Finset.range k, (m j : ℝ)) :=
      (le_div_iff₀ hSk_pos).mp (hnum_ge k hk)
    have hlog_nn : 0 ≤ Real.log (∏ j ∈ Finset.range k, (m j : ℝ)) +
        Real.log ((m k : ℝ) * ε_gap k) * s := by linarith
    calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
      _ ≤ Real.exp (Real.log (∏ j ∈ Finset.range k, (m j : ℝ)) +
            Real.log ((m k : ℝ) * ε_gap k) * s) := Real.exp_le_exp.mpr hlog_nn
      _ = (∏ j ∈ Finset.range k, (m j : ℝ)) * ((m k : ℝ) * ε_gap k) ^ s := by
          rw [Real.exp_add, Real.exp_log hP_pos, Real.rpow_def_of_pos hme_pos]
  exact MeasureTheory.ofReal_le_dimH_of_cantor_tree_gaps
    hm hle ha_mono hb_anti ha_dep hb_dep hε_pos hε_anti hsep hmem hs_ev

/-- Legendre–Fenchel lower bound for the classical Lyapunov spectrum `L(α)` at `α > 0`. -/
theorem lyapunovSpectrum_ge_legendre_of_pos (M : MarkovRenyiMap)
    (htemp : M.HasTemperedDistortion) {α : ℝ} (hα : α ∈ M.lyapunovSpectrumDomain)
    (hα_pos : 0 < α) :
    ENNReal.ofReal
      (α⁻¹ * (⨅ t : ℝ, (M.geometricPressure t + ((t * α : ℝ) : EReal))).toReal) ≤
      M.lyapunovSpectrum (ENNReal.ofReal α) := by
  classical
  let P_inf : EReal := ⨅ t : ℝ, (M.geometricPressure t + ((t * α : ℝ) : EReal))
  have hP_nonneg : (0 : EReal) ≤ P_inf :=
    le_iInf fun t ↦ M.geometricPressure_add_mul_nonneg_of_mem_domain hα t
  have hP_le_alpha : P_inf ≤ (α : EReal) := by
    calc P_inf ≤ M.geometricPressure 1 + ((1 * α : ℝ) : EReal) := iInf_le _ 1
      _ = M.geometricPressure 1 + (α : EReal) := by rw [one_mul]
      _ ≤ 0 + (α : EReal) := add_le_add_left (M.geometricPressure_le_one_nonpos htemp) (α : EReal)
      _ = (α : EReal) := zero_add _
  have hP_ne_bot : P_inf ≠ ⊥ := (lt_of_lt_of_le (EReal.bot_lt_coe 0) hP_nonneg).ne'
  have hP_ne_top : P_inf ≠ ⊤ := (lt_of_le_of_lt hP_le_alpha (EReal.coe_lt_top α)).ne
  have hP_coe : ((P_inf.toReal : ℝ) : EReal) = P_inf := EReal.coe_toReal hP_ne_top hP_ne_bot
  set s₀ : ℝ := α⁻¹ * P_inf.toReal
  rcases le_or_gt s₀ 0 with hs₀ | hs₀_pos
  · rw [ENNReal.ofReal_of_nonpos hs₀]; exact zero_le
  · refine le_of_forall_lt_imp_le_of_dense fun x hx ↦ ?_
    rcases eq_or_lt_of_le (zero_le : 0 ≤ x) with rfl | hx_pos
    · exact zero_le
    · have hx_ne : x ≠ ⊤ := (hx.trans ENNReal.ofReal_lt_top).ne
      have hs_pos : 0 < x.toReal := ENNReal.toReal_pos hx_pos.ne' hx_ne
      have hs_lt : x.toReal < s₀ := by
        rw [← ENNReal.ofReal_toReal hx_ne] at hx
        exact (ENNReal.ofReal_lt_ofReal_iff hs₀_pos).mp hx
      have hxa : x.toReal * α < P_inf.toReal := by
        have h1 : x.toReal * α < s₀ * α := mul_lt_mul_of_pos_right hs_lt hα_pos
        dsimp [s₀] at h1
        rwa [mul_comm α⁻¹, mul_assoc, inv_mul_cancel₀ hα_pos.ne', mul_one] at h1
      set η : ℝ := (P_inf.toReal - x.toReal * α) / 3
      have hη_pos : 0 < η := by dsimp [η]; linarith
      have hinf : ∀ t : ℝ, ((x.toReal * α + 2 * η : ℝ) : EReal) ≤
          M.geometricPressure t + ((t * α : ℝ) : EReal) := fun t ↦ by
        have hle_P : ((x.toReal * α + 2 * η : ℝ) : EReal) ≤ P_inf := by
          rw [← hP_coe, EReal.coe_le_coe_iff]
          dsimp [η]; linarith
        exact hle_P.trans (iInf_le _ t)
      have hle := M.legendre_lower_of_lt htemp hα_pos hs_pos hη_pos hinf
      rwa [ENNReal.ofReal_toReal hx_ne] at hle

end Papers.arxiv_2506_16291.MarkovRenyiMap
