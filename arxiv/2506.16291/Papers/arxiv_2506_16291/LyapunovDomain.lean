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

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Domain Nonemptiness and Convexity for the Classical Lyapunov Spectrum

Formalization of the domain nonemptiness and convexity results for the classical Lyapunov
spectrum `L(α) = dim_H J(α)` of a Markov–Rényi map (`arXiv:2506.16291v1`, Theorem 1.5 /
Iommi 2010, Theorem 4.1), together with the symbolic block-concatenation and block-averaging
criteria used for convexity, unboundedness, and lower bounds.

## Main declarations

* `MarkovRenyiMap.exists_fixedPt_interval_two`,
  `MarkovRenyiMap.mem_repeller_of_nested_closure_cylinder_two`:
  existence of a fixed point in `I_2` and repeller membership from nested cylinder closures
  with `(2, 2)` buffers.
* `MarkovRenyiMap.zero_le_liminf_log_deriv_div_of_mem_repeller`,
  `MarkovRenyiMap.lyapunovSpectrumDomain_nonempty`: nonnegativity of lower Lyapunov exponents on
  `Λ` and nonemptiness of the classical Lyapunov spectrum domain.
* `MarkovRenyiMap.blockStart`, `MarkovRenyiMap.concatBlocks`,
  `MarkovRenyiMap.exists_repeller_coding_eq_concatBlocks`,
  `MarkovRenyiMap.tendsto_log_deriv_div_of_blocks_of_tendsto`,
  `MarkovRenyiMap.tendsto_log_deriv_div_of_blocks`: block concatenation with `(2, 2)` buffers and
  block-averaging Lyapunov convergence criteria.
* `MarkovRenyiMap.convex_lyapunovSpectrumDomain`: convexity of the classical Lyapunov spectrum
  domain under `HasTemperedDistortion`.
-/

@[expose] public section

namespace Papers.arxiv_2506_16291.MarkovRenyiMap

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

/-! ### Section 1: Branch-2 fixed point, nested cylinder intersection, and domain nonemptiness -/

/-- For every Markov–Rényi map `M`, the branch-2 interval `[l 2, r 2]` lies strictly in `(0, 1)`. -/
lemma zero_lt_l_two_and_r_two_lt_one (M : MarkovRenyiMap) :
    0 < M.l 2 ∧ M.r 2 < 1 := by
  rcases M.leftToRight_or_rightToLeft with hlr | hrl
  · exact ⟨(M.l_nonneg 1).trans_lt ((M.l_lt_r 1).trans_eq (hlr 1)),
      ((hlr 2).trans_lt (M.l_lt_r 3)).trans_le (M.r_le_one 3)⟩
  · exact ⟨((M.l_nonneg 3).trans_lt (M.l_lt_r 3)).trans_eq (hrl 2).symm,
      ((hrl 1).symm.trans_lt (M.l_lt_r 1)).trans_le (M.r_le_one 1)⟩

/-- Neither `0` nor `1` lies in the closed branch-2 interval `[l 2, r 2]`. -/
theorem zero_notMem_Icc_two_and_one_notMem_Icc_two (M : MarkovRenyiMap) :
    (0 : ℝ) ∉ Icc (M.l 2) (M.r 2) ∧ (1 : ℝ) ∉ Icc (M.l 2) (M.r 2) := by
  obtain ⟨h0, h1⟩ := M.zero_lt_l_two_and_r_two_lt_one
  exact ⟨fun h ↦ by linarith [h.1], fun h ↦ by linarith [h.2]⟩

/-- Every Markov–Rényi map admits a fixed point strictly inside its second open branch `I_2`. -/
theorem exists_fixedPt_interval_two (M : MarkovRenyiMap) :
    ∃ x : ℝ, x ∈ M.interval 2 ∧ M.toFun x = x := by
  have himg := M.image_interval_eq_Ioo 2
  obtain ⟨u, hu_icc, hu_eq⟩ : (0 : ℝ) ∈ M.branchExt 2 '' Icc (M.l 2) (M.r 2) :=
    himg.2.2.symm ▸ left_mem_Icc.mpr zero_le_one
  obtain ⟨v, hv_icc, hv_eq⟩ : (1 : ℝ) ∈ M.branchExt 2 '' Icc (M.l 2) (M.r 2) :=
    himg.2.2.symm ▸ right_mem_Icc.mpr zero_le_one
  have hg_cont : ContinuousOn (fun y : ℝ ↦ M.branchExt 2 y - y) (Icc (M.l 2) (M.r 2)) :=
    (M.branchExt_continuousOn 2).sub continuousOn_id
  have hgu : M.branchExt 2 u - u ≤ 0 := by rw [hu_eq]; linarith [M.l_nonneg 2, hu_icc.1]
  have hgv : 0 ≤ M.branchExt 2 v - v := by rw [hv_eq]; linarith [hv_icc.2, M.r_le_one 2]
  obtain ⟨x, hx_icc, hgx⟩ : ∃ x ∈ Icc (M.l 2) (M.r 2), M.branchExt 2 x - x = 0 := by
    rcases le_total u v with huv | hvu
    · obtain ⟨x, hx, h0⟩ := intermediate_value_Icc huv
        (hg_cont.mono (Icc_subset_Icc hu_icc.1 hv_icc.2)) ⟨hgu, hgv⟩
      exact ⟨x, Icc_subset_Icc hu_icc.1 hv_icc.2 hx, h0⟩
    · obtain ⟨x, hx, h0⟩ := intermediate_value_Icc' hvu
        (hg_cont.mono (Icc_subset_Icc hv_icc.1 hu_icc.2)) ⟨hgu, hgv⟩
      exact ⟨x, Icc_subset_Icc hv_icc.1 hu_icc.2 hx, h0⟩
  have hfix : M.branchExt 2 x = x := sub_eq_zero.mp hgx
  have hu_end : u = M.l 2 ∨ u = M.r 2 := by
    by_contra h; push Not at h
    exact (himg.2.1 ▸ ⟨u, ⟨lt_of_le_of_ne hu_icc.1 (Ne.symm h.1),
      lt_of_le_of_ne hu_icc.2 h.2⟩, hu_eq⟩ : (0 : ℝ) ∈ Ioo (0 : ℝ) 1).1.ne rfl
  have hv_end : v = M.l 2 ∨ v = M.r 2 := by
    by_contra h; push Not at h
    exact (himg.2.1 ▸ ⟨v, ⟨lt_of_le_of_ne hv_icc.1 (Ne.symm h.1),
      lt_of_le_of_ne hv_icc.2 h.2⟩, hv_eq⟩ : (1 : ℝ) ∈ Ioo (0 : ℝ) 1).2.ne rfl
  have huv_ne : u ≠ v := fun h ↦ by rw [h, hv_eq] at hu_eq; norm_num at hu_eq
  have hx_uv : x = M.l 2 ∨ x = M.r 2 → x = u ∨ x = v := by
    rcases hu_end with rfl | rfl <;> rcases hv_end with rfl | rfl
    · exact absurd rfl huv_ne
    · exact id
    · exact Or.symm
    · exact absurd rfl huv_ne
  obtain ⟨h0_not, h1_not⟩ := M.zero_notMem_Icc_two_and_one_notMem_Icc_two
  have hx_not : x ≠ M.l 2 ∧ x ≠ M.r 2 := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases hx_uv (Or.inl h) with rfl | rfl
      · exact h0_not (by rw [← hu_eq, hfix]; exact hx_icc)
      · exact h1_not (by rw [← hv_eq, hfix]; exact hx_icc)
    · rcases hx_uv (Or.inr h) with rfl | rfl
      · exact h0_not (by rw [← hu_eq, hfix]; exact hx_icc)
      · exact h1_not (by rw [← hv_eq, hfix]; exact hx_icc)
  have hx_int : x ∈ M.interval 2 :=
    ⟨lt_of_le_of_ne hx_icc.1 (Ne.symm hx_not.1), lt_of_le_of_ne hx_icc.2 hx_not.2⟩
  exact ⟨x, hx_int, (M.hext_eq 2 hx_int).trans hfix⟩

/-- Any point in the nested intersection of closures of cylinders along a sequence `a : ℕ → ℕ+`
with infinitely many `(2, 2)` buffers lies in `M.repeller` and has symbolic coding `a`. -/
theorem mem_repeller_of_nested_closure_cylinder_two (M : MarkovRenyiMap) (a : ℕ → ℕ+)
    (h2 : ∀ N : ℕ, ∃ k ≥ N + 2, a (k - 2) = 2 ∧ a (k - 1) = 2) {x : ℝ}
    (hx : ∀ k : ℕ, x ∈ closure (M.cylinder (fun j : Fin k ↦ a j.1))) :
    x ∈ M.repeller ∧ ∀ j : ℕ, M.coding x j = a j := by
  have hstep : ∀ p : ℕ, 1 ≤ p → a p = 2 → x ∈ M.cylinder (fun j : Fin p ↦ a j.1) := by
    intro p hp hap
    let u : Fin p → ℕ+ := fun j ↦ a j.1
    have hsnoc : (fun j : Fin (p + 1) ↦ a j.1) = Fin.snoc u 2 := by
      ext j; cases j using Fin.lastCases <;> simp [u, hap]
    have hx_snoc : x ∈ Icc (M.cylLeft (Fin.snoc u 2)) (M.cylRight (Fin.snoc u 2)) := by
      rw [← M.closure_cylinder_eq_Icc (Nat.succ_pos p), ← hsnoc]; exact hx (p + 1)
    have hx_u : x ∈ Icc (M.cylLeft u) (M.cylRight u) := by
      rw [← M.closure_cylinder_eq_Icc hp u]; exact hx p
    have himg_mem : M.branchComp u x ∈ Icc (M.l 2) (M.r 2) := by
      rw [← M.image_branchComp_snoc_Icc hp u 2]; exact mem_image_of_mem _ hx_snoc
    obtain ⟨h0_lt, h1_lt⟩ := M.zero_lt_l_two_and_r_two_lt_one
    have himg_ioo : M.branchComp u x ∈ Ioo (0 : ℝ) 1 :=
      ⟨h0_lt.trans_le himg_mem.1, himg_mem.2.trans_lt h1_lt⟩
    rw [← M.image_branchComp_Ioo hp u] at himg_ioo
    obtain ⟨y, hy_ioo, hy_eq⟩ := himg_ioo
    have hy_eq_x : y = x :=
      (M.branchComp_bijOn_Icc hp u).injOn (Ioo_subset_Icc_self hy_ioo) hx_u hy_eq
    rw [M.cylinder_eq_Ioo hp u]
    exact hy_eq_x ▸ hy_ioo
  have hmem : ∀ j : ℕ, (M.toFun^[j]) x ∈ M.interval (a j) := fun j ↦ by
    obtain ⟨k, hk, _, hk1⟩ := h2 j
    exact (mem_cylinder_iff M).mp (hstep (k - 1) (by omega) hk1) ⟨j, by omega⟩
  exact ⟨(mem_repeller_iff M).mpr fun j ↦ (mem_openUnion_iff M).mpr ⟨a j, hmem j⟩,
    fun j ↦ M.coding_eq_of_mem_interval (hmem j)⟩

private lemma exists_repeller_coding_eq_of_two_buffers (M : MarkovRenyiMap) (a : ℕ → ℕ+)
    (h2 : ∀ N : ℕ, ∃ k ≥ N + 2, a (k - 2) = 2 ∧ a (k - 1) = 2) :
    ∃ x ∈ M.repeller, ∀ j : ℕ, M.coding x j = a j := by
  let u : ∀ k : ℕ, Fin k → ℕ+ := fun k j ↦ a j.1
  let F : ℕ → Set ℝ := fun k ↦ closure (M.cylinder (u (k + 1)))
  have hF_anti : ∀ k : ℕ, F (k + 1) ⊆ F k := fun k ↦ by
    have hsnoc : u (k + 2) = Fin.snoc (u (k + 1)) (a (k + 1)) := by
      ext j; cases j using Fin.lastCases <;> simp [u]
    dsimp [F]; rw [hsnoc]; exact M.closure_cylinder_snoc_subset (u (k + 1)) (a (k + 1))
  have hF_comp : IsCompact (F 0) := by
    dsimp [F]; rw [M.closure_cylinder_eq_Icc (Nat.succ_pos 0)]; exact isCompact_Icc
  obtain ⟨x, hx_inter⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    F hF_anti (fun k ↦ (M.cylinder_nonempty (u (k + 1))).mono subset_closure) hF_comp
    (fun _ ↦ isClosed_closure)
  refine ⟨x, M.mem_repeller_of_nested_closure_cylinder_two a h2 fun k ↦ ?_⟩
  cases k with
  | zero => rw [cylinder_zero, closure_univ]; exact mem_univ x
  | succ m => exact mem_iInter.mp hx_inter m

/-! ### Section 2: Lower bound on Lyapunov exponents and domain nonemptiness -/

private lemma one_le_abs_deriv_iterate_openUnion (M : MarkovRenyiMap) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ y : ℝ, (∀ k < m, (M.toFun^[k]) y ∈ M.openUnion) →
      1 ≤ |deriv (M.toFun^[m]) y| := by
  obtain ⟨p, m, hm, _, hp_fix, ⟨n, hp_icc, _, hp_deriv⟩, hexp⟩ := M.hexp
  refine ⟨m, hm, fun y hy ↦ ?_⟩
  by_cases hyp : y = p
  · subst hyp
    obtain ⟨n₀, hp_int0⟩ := (mem_openUnion_iff M).mp (hy 0 hm)
    have hn_eq : n₀ = n := by
      by_contra hne
      have hdisj := (M.hdisj hne).closure_right (M.isOpen_interval n₀)
      rw [closure_Ioo (M.l_lt_r n).ne] at hdisj
      exact Set.disjoint_left.mp hdisj hp_int0 hp_icc
    rcases hn_eq.symm with rfl
    have hp_iter : ∀ k : ℕ, (M.toFun^[k]) y = y := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih]; exact hp_fix
    have hp_cyl : y ∈ M.cylinder (fun _ : Fin m ↦ n) :=
      (mem_cylinder_iff M).mpr fun j ↦ by rw [hp_iter j.1]; exact hp_int0
    rw [M.deriv_iterate_eq_prod_of_mem_cylinder hp_cyl]
    simp only [hp_iter, Finset.prod_const, Finset.card_fin, abs_pow]
    exact one_le_pow₀ hp_deriv
  · exact (hexp y hy hyp).le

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

/-- Every point `x ∈ M.repeller` has nonnegative lower Lyapunov exponent. -/
theorem zero_le_liminf_log_deriv_div_of_mem_repeller (M : MarkovRenyiMap) {x : ℝ}
    (hx : x ∈ M.repeller) :
    (0 : EReal) ≤
      liminf (fun n : ℕ ↦ ((Real.log |deriv (M.toFun^[n]) x| / (n : ℝ) : ℝ) : EReal)) atTop := by
  obtain ⟨m, hm, hm_ge⟩ := M.one_le_abs_deriv_iterate_openUnion
  have hblk : ∀ q : ℕ,
      0 ≤ ∑ j ∈ Finset.range (q * m), Real.log |deriv M.toFun ((M.toFun^[j]) x)| := fun q ↦ by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, Finset.sum_range_add]
      refine add_nonneg ih ?_
      have hsub : ∑ k ∈ Finset.range m, Real.log |deriv M.toFun ((M.toFun^[q * m + k]) x)| =
          Real.log |deriv (M.toFun^[m]) ((M.toFun^[q * m]) x)| := by
        rw [M.log_abs_deriv_iterate (M.repeller_iterate hx (q * m)) m]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [add_comm (q * m) k, Function.iterate_add_apply]
      rw [hsub]
      exact Real.log_nonneg (hm_ge _ fun k _ ↦
        (mem_repeller_iff M).mp (M.repeller_iterate hx (q * m)) k)
  have hbound : ∀ n : ℕ, -((m : ℝ) * Real.log M.C) ≤ Real.log |deriv (M.toFun^[n]) x| := by
    intro n
    have hdiv : (n / m) * m + n % m = n := Nat.div_add_mod' n m
    rw [M.log_abs_deriv_iterate hx n, ← hdiv, Finset.sum_range_add]
    have hrem : -((n % m : ℕ) : ℝ) * Real.log M.C ≤
        ∑ k ∈ Finset.range (n % m), Real.log |deriv M.toFun ((M.toFun^[(n / m) * m + k]) x)| := by
      calc -((n % m : ℕ) : ℝ) * Real.log M.C
        _ = ∑ _k ∈ Finset.range (n % m), -Real.log M.C := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        _ ≤ ∑ k ∈ Finset.range (n % m), Real.log |deriv M.toFun ((M.toFun^[(n / m) * m + k]) x)| :=
            Finset.sum_le_sum fun k _ ↦
              M.neg_log_C_le_log_abs_deriv_toFun (M.repeller_iterate hx ((n / m) * m + k))
    have hmod_lt : ((n % m : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Nat.mod_lt n hm).le
    have hlogC_pos : 0 < Real.log M.C := Real.log_pos M.hC
    nlinarith [hblk (n / m)]
  by_contra hnot; push Not at hnot
  obtain ⟨r, hlim_lt, hr_neg⟩ := EReal.exists_between_coe_real hnot
  have hr_pos : 0 < -r := neg_pos.mpr (EReal.coe_lt_coe_iff.mp hr_neg)
  have htend : Tendsto (fun n : ℕ ↦ ((m : ℝ) * Real.log M.C) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hev : ∀ᶠ n : ℕ in atTop,
      (r : EReal) ≤ ((Real.log |deriv (M.toFun^[n]) x| / (n : ℝ) : ℝ) : EReal) := by
    filter_upwards [htend.eventually (Iic_mem_nhds hr_pos), eventually_ge_atTop 1] with n hn h1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr h1
    have hle1 : r ≤ -(((m : ℝ) * Real.log M.C) / (n : ℝ)) := by
      have : ((m : ℝ) * Real.log M.C) / (n : ℝ) ≤ -r := hn; linarith
    have hle2 : -(((m : ℝ) * Real.log M.C) / (n : ℝ)) ≤
        Real.log |deriv (M.toFun^[n]) x| / (n : ℝ) := by
      rw [← neg_div]; exact div_le_div_of_nonneg_right (hbound n) hn_pos.le
    exact EReal.coe_le_coe_iff.mpr (hle1.trans hle2)
  exact hlim_lt.not_ge (le_liminf_of_le (by isBoundedDefault) hev)

/-- The branch-2 fixed point of `M` has nonnegative Lyapunov exponent and lies in its own
classical Lyapunov level set. -/
lemma fixedPt_interval_two_mem_levelSet (M : MarkovRenyiMap) :
    ∃ x : ℝ, x ∈ M.interval 2 ∧ M.toFun x = x ∧
      0 ≤ Real.log |deriv M.toFun x| ∧
      x ∈ M.lyapunovLevelSet (ENNReal.ofReal (Real.log |deriv M.toFun x|)) := by
  obtain ⟨x, hx_int, hx_fix⟩ := M.exists_fixedPt_interval_two
  have hx_iter : ∀ k : ℕ, (M.toFun^[k]) x = x := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih]; exact hx_fix
  have hx_rep : x ∈ M.repeller :=
    (mem_repeller_iff M).mpr fun k ↦ (mem_openUnion_iff M).mpr ⟨2, by rw [hx_iter k]; exact hx_int⟩
  set α : ℝ := Real.log |deriv M.toFun x|
  have htend :
      Tendsto (fun n : ℕ ↦ ((Real.log |deriv (M.toFun^[n]) x| / (n : ℝ) : ℝ) : EReal))
        atTop (𝓝 (α : EReal)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [M.log_abs_deriv_iterate hx_rep n]
    simp only [hx_iter, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_div_cancel_left₀ _ hn_ne, α]
  have hα_nonneg : 0 ≤ α := by
    have hle := M.zero_le_liminf_log_deriv_div_of_mem_repeller hx_rep
    rw [htend.liminf_eq] at hle
    exact EReal.coe_le_coe_iff.mp hle
  have hcoe : ((ENNReal.ofReal α : ℝ≥0∞) : EReal) = (α : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left hα_nonneg]
  exact ⟨x, hx_int, hx_fix, hα_nonneg, hx_rep, hcoe ▸ htend⟩

/-- The domain `M.lyapunovSpectrumDomain` of the classical Lyapunov spectrum is nonempty. -/
theorem lyapunovSpectrumDomain_nonempty (M : MarkovRenyiMap) :
    M.lyapunovSpectrumDomain.Nonempty := by
  obtain ⟨x, _, _, hα_nonneg, hx_lvl⟩ := M.fixedPt_interval_two_mem_levelSet
  exact ⟨Real.log |deriv M.toFun x|, hα_nonneg, ⟨x, hx_lvl⟩⟩

/-! ### Section 3: Tempered distortion block gluing and domain convexity -/

/-- Logarithmic tempered distortion bound on an order-`n` cylinder `M.cylinder w`. -/
lemma abs_sub_log_deriv_le_of_tempered {M : MarkovRenyiMap} {ρ : ℕ → ℝ}
    (hρ : ∀ (n : ℕ) (w : Fin n → ℕ+) (x y : ℝ),
      x ∈ M.cylinder w → y ∈ M.cylinder w →
      |deriv (M.toFun^[n]) x| / |deriv (M.toFun^[n]) y| ≤ Real.exp ((n : ℝ) * ρ n))
    {n : ℕ} {w : Fin n → ℕ+} {x y : ℝ} (hx : x ∈ M.cylinder w) (hy : y ∈ M.cylinder w) :
    |(Real.log |deriv (M.toFun^[n]) x| - Real.log |deriv (M.toFun^[n]) y|)| ≤
      (n : ℝ) * ρ n := by
  have hpos : ∀ z ∈ M.cylinder w, 0 < |deriv (M.toFun^[n]) z| := fun z hz ↦ by
    rw [M.deriv_iterate_eq_prod_of_mem_cylinder hz, abs_pos]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦
      M.hext_deriv_ne (w j) _
        (M.hnbhd_sub (w j) (Ioo_subset_Icc_self ((mem_cylinder_iff M).mp hz j)))
  have hdx := hpos x hx
  have hdy := hpos y hy
  have h1 : Real.log |deriv (M.toFun^[n]) x| - Real.log |deriv (M.toFun^[n]) y| ≤
    (n : ℝ) * ρ n := by
    rw [← Real.log_div hdx.ne' hdy.ne', ← Real.log_exp ((n : ℝ) * ρ n)]
    exact Real.log_le_log (div_pos hdx hdy) (hρ n w x y hx hy)
  have h2 : Real.log |deriv (M.toFun^[n]) y| - Real.log |deriv (M.toFun^[n]) x| ≤
    (n : ℝ) * ρ n := by
    rw [← Real.log_div hdy.ne' hdx.ne', ← Real.log_exp ((n : ℝ) * ρ n)]
    exact Real.log_le_log (div_pos hdy hdx) (hρ n w y x hy hx)
  exact abs_sub_le_iff.mpr ⟨h1, h2⟩

private lemma tendsto_sub_mul_div_blockLen_zero (M : MarkovRenyiMap) {ρ : ℕ → ℝ}
    (hρ_tend : Tendsto ρ atTop (𝓝 0))
    (hρ_dist : ∀ (n : ℕ) (w : Fin n → ℕ+) (x y : ℝ),
      x ∈ M.cylinder w → y ∈ M.cylinder w →
      |deriv (M.toFun^[n]) x| / |deriv (M.toFun^[n]) y| ≤ Real.exp ((n : ℝ) * ρ n))
    {x₀ : ℝ} (hx₀ : x₀ ∈ M.repeller) {α₀ θ : ℝ}
    (hx₀_tend : Tendsto (fun n : ℕ ↦ Real.log |deriv (M.toFun^[n]) x₀| / (n : ℝ)) atTop (𝓝 α₀))
    {p L : ℕ → ℕ} (hp_pos : ∀ k, 1 ≤ p k) (hL_pos : ∀ k, 1 ≤ L k)
    (hp_tend : Tendsto p atTop atTop)
    (hpL_tend : Tendsto (fun k ↦ (p k : ℝ) / (L k : ℝ)) atTop (𝓝 θ))
    {y : ℕ → ℝ}
    (hy_cyl : ∀ k, y k ∈ M.cylinder (fun i : Fin (p k) ↦ M.coding x₀ i.1)) :
    Tendsto (fun k : ℕ ↦
      (Real.log |deriv (M.toFun^[p k]) (y k)| - (p k : ℝ) * α₀) / (L k : ℝ)) atTop (𝓝 0) := by
  have hbound : Tendsto (fun k : ℕ ↦ ((p k : ℝ) / (L k : ℝ)) *
      (ρ (p k) + |(Real.log |deriv (M.toFun^[p k]) x₀| / (p k : ℝ) - α₀)|))
      atTop (𝓝 (θ * (0 + 0))) :=
    hpL_tend.mul ((hρ_tend.comp hp_tend).add (by
      simpa only [Function.comp_def, abs_zero] using
        (tendsto_sub_nhds_zero_iff.mpr (hx₀_tend.comp hp_tend)).abs))
  rw [add_zero, mul_zero] at hbound
  refine squeeze_zero_norm' (Eventually.of_forall fun k ↦ ?_) hbound
  have hLk : (0 : ℝ) < (L k : ℝ) := Nat.cast_pos.mpr (hL_pos k)
  have hpk : (0 : ℝ) < (p k : ℝ) := Nat.cast_pos.mpr (hp_pos k)
  have hdist := abs_sub_log_deriv_le_of_tempered hρ_dist (hy_cyl k)
    (M.mem_cylinder_coding hx₀ (p k))
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hLk, div_le_iff₀ hLk, div_mul_eq_mul_div,
    div_mul_cancel₀ _ hLk.ne']
  have hsub := abs_sub_le
    (Real.log |deriv (M.toFun^[p k]) (y k)|) (Real.log |deriv (M.toFun^[p k]) x₀|)
    ((p k : ℝ) * α₀)
  have hterm2 : |(Real.log |deriv (M.toFun^[p k]) x₀| - (p k : ℝ) * α₀)| =
      (p k : ℝ) * |(Real.log |deriv (M.toFun^[p k]) x₀| / (p k : ℝ) - α₀)| := by
    rw [show Real.log |deriv (M.toFun^[p k]) x₀| - (p k : ℝ) * α₀ =
      (p k : ℝ) * (Real.log |deriv (M.toFun^[p k]) x₀| / (p k : ℝ) - α₀) by
      field_simp [hpk.ne'], abs_mul, abs_of_pos hpk]
  linarith

private lemma abs_log_deriv_prefix_le (M : MarkovRenyiMap) {ρ : ℕ → ℝ}
    (hρ_pos : ∀ n, 0 < ρ n) (hρ_anti : Antitone ρ)
    (hρ_dist : ∀ (n : ℕ) (w : Fin n → ℕ+) (x y : ℝ),
      x ∈ M.cylinder w → y ∈ M.cylinder w →
      |deriv (M.toFun^[n]) x| / |deriv (M.toFun^[n]) y| ≤ Real.exp ((n : ℝ) * ρ n))
    {x₀ y : ℝ} (hx₀ : x₀ ∈ M.repeller) {A B : ℝ} (hA : 0 ≤ A)
    (hlin : ∀ n, |(Real.log |deriv (M.toFun^[n]) x₀|)| ≤ A * (n : ℝ) + B)
    {r m : ℕ} (hrm : r ≤ m) (hy : y ∈ M.cylinder (fun i : Fin r ↦ M.coding x₀ i.1)) :
    |(Real.log |deriv (M.toFun^[r]) y|)| ≤ (A + ρ 0) * (m : ℝ) + B := by
  have hdist := abs_sub_log_deriv_le_of_tempered hρ_dist hy (M.mem_cylinder_coding hx₀ r)
  have h1 := abs_sub_le
    (Real.log |deriv (M.toFun^[r]) y|) (Real.log |deriv (M.toFun^[r]) x₀|) 0
  simp only [sub_zero] at h1
  have h2 : (r : ℝ) * ρ r ≤ (m : ℝ) * ρ 0 :=
    mul_le_mul (by exact_mod_cast hrm) (hρ_anti (Nat.zero_le r)) (hρ_pos r).le (Nat.cast_nonneg _)
  have h3 : A * (r : ℝ) + B ≤ A * (m : ℝ) + B :=
    add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hrm : (r : ℝ) ≤ (m : ℝ)) hA) le_rfl
  linarith [hlin r]

/-- Additive cocycle identity for `log |(T^n)'|` along iterates of a repeller point. -/
lemma log_abs_deriv_iterate_add (M : MarkovRenyiMap) {y : ℝ} (hy : y ∈ M.repeller)
    (p q : ℕ) :
    Real.log |deriv (M.toFun^[p + q]) y| =
      Real.log |deriv (M.toFun^[p]) y| + Real.log |deriv (M.toFun^[q]) ((M.toFun^[p]) y)| := by
  rw [M.log_abs_deriv_iterate hy (p + q), Finset.sum_range_add,
    ← M.log_abs_deriv_iterate hy p, M.log_abs_deriv_iterate (M.repeller_iterate hy p) q]
  refine congrArg (Real.log |deriv (M.toFun^[p]) y| + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [add_comm p j, Function.iterate_add_apply]

/-- Cumulative starting index `∑_{j < k} L j` of the `k`-th concatenated symbolic block. -/
def blockStart (L : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => blockStart L k + L k

/-- `blockStart L` is monotone nondecreasing. -/
lemma blockStart_mono {L : ℕ → ℕ} : Monotone (blockStart L) :=
  monotone_nat_of_le_succ fun _ ↦ Nat.le_add_right _ _

/-- If every block has length `L k ≥ 1`, then `k ≤ blockStart L k` for all `k : ℕ`. -/
lemma id_le_blockStart {L : ℕ → ℕ} (hL : ∀ k, 1 ≤ L k) (k : ℕ) : k ≤ blockStart L k := by
  induction k with
  | zero => simp [blockStart]
  | succ k ih => exact Nat.add_le_add ih (hL k)

/-- Concatenation of finite symbolic blocks `block k : Fin (L k) → ℕ+` into an infinite sequence
`ℕ → ℕ+` when every block has length `L k ≥ 1`. -/
noncomputable def concatBlocks (L : ℕ → ℕ) (hL : ∀ k, 1 ≤ L k)
    (block : ∀ k : ℕ, Fin (L k) → ℕ+) (n : ℕ) : ℕ+ := by
  classical
  have hex : ∃ k : ℕ, n < blockStart L (k + 1) :=
    ⟨n, Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (id_le_blockStart hL (n + 1))⟩
  let k := Nat.find hex
  have hk_ge : blockStart L k ≤ n := by
    cases hk : k with
    | zero => simp [blockStart]
    | succ m =>
      have hnot : ¬ (n < blockStart L (m + 1)) := Nat.find_min hex (by omega)
      omega
  have hk_lt : n < blockStart L k + L k := Nat.find_spec hex
  exact block k ⟨n - blockStart L k, by omega⟩

/-- Evaluation of `concatBlocks L hL block` at index `blockStart L k + i.1` recovers `block k i`. -/
lemma concatBlocks_spec (L : ℕ → ℕ) (hL : ∀ k, 1 ≤ L k)
    (block : ∀ k : ℕ, Fin (L k) → ℕ+) (k : ℕ) (i : Fin (L k)) :
    concatBlocks L hL block (blockStart L k + i.1) = block k i := by
  classical
  set n := blockStart L k + i.1
  have hex : ∃ m : ℕ, n < blockStart L (m + 1) :=
    ⟨n, Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (id_le_blockStart hL (n + 1))⟩
  obtain ⟨m, hm⟩ : ∃ m, m = Nat.find hex := ⟨_, rfl⟩
  have hm_eq : m = k := by
    have hm_le : m ≤ k := hm ▸ Nat.find_le (show n < blockStart L (k + 1) by
      change blockStart L k + i.1 < blockStart L k + L k; omega)
    by_contra hne
    have hle : blockStart L (m + 1) ≤ n :=
      (blockStart_mono (by omega : m + 1 ≤ k)).trans (Nat.le_add_right _ _)
    exact (hm ▸ Nat.find_spec hex).not_ge hle
  change block (Nat.find hex) ⟨n - blockStart L (Nat.find hex), _⟩ = block k i
  have hgen : ∀ q : ℕ, q = k → ∀ hq : n - blockStart L q < L q,
      block q ⟨n - blockStart L q, hq⟩ = block k i := by
    rintro q rfl hq
    congr 1; ext; dsimp [n]; omega
  exact hgen (Nat.find hex) (hm.symm.trans hm_eq) _

/-- Realization of any sequence of finite blocks ending with `(2, 2)` buffers as the symbolic
coding of a point `x ∈ M.repeller`. -/
lemma exists_repeller_coding_eq_concatBlocks (M : MarkovRenyiMap) (L : ℕ → ℕ)
    (hL : ∀ k, 2 ≤ L k) (block : ∀ k : ℕ, Fin (L k) → ℕ+)
    (hbuf : ∀ k : ℕ,
      block k ⟨L k - 2, by have := hL k; omega⟩ = 2 ∧
      block k ⟨L k - 1, by have := hL k; omega⟩ = 2) :
    ∃ x ∈ M.repeller, ∀ (k : ℕ) (i : Fin (L k)),
      M.coding x (blockStart L k + i.1) = block k i := by
  have hL1 : ∀ k, 1 ≤ L k := fun k ↦ by have := hL k; omega
  let a := concatBlocks L hL1 block
  have h2_mul : ∀ k : ℕ, 2 * k ≤ blockStart L k := fun k ↦ by
    induction k with
    | zero => simp [blockStart]
    | succ k ih => rw [blockStart, Nat.mul_succ]; exact Nat.add_le_add ih (hL k)
  have h2 : ∀ N : ℕ, ∃ m ≥ N + 2, a (m - 2) = 2 ∧ a (m - 1) = 2 := by
    intro N
    refine ⟨blockStart L (N + 1), by have := h2_mul (N + 1); omega, ?_, ?_⟩
    · have hL_ge := hL N
      rw [show blockStart L (N + 1) - 2 = blockStart L N + (L N - 2) by rw [blockStart]; omega]
      exact (concatBlocks_spec L hL1 block N ⟨L N - 2, by omega⟩).trans (hbuf N).1
    · have hL_ge := hL N
      rw [show blockStart L (N + 1) - 1 = blockStart L N + (L N - 1) by rw [blockStart]; omega]
      exact (concatBlocks_spec L hL1 block N ⟨L N - 1, by omega⟩).trans (hbuf N).2
  obtain ⟨x, hx_rep, hx_cod⟩ := M.exists_repeller_coding_eq_of_two_buffers a h2
  exact ⟨x, hx_rep, fun k i ↦ (hx_cod _).trans (concatBlocks_spec L hL1 block k i)⟩

/-- Ratio limit `((k : ℝ) + a) / ((k : ℝ) + b) → 1` as `k → ∞`. -/
lemma tendsto_add_const_div_add_const (a b : ℝ) :
    Tendsto (fun k : ℕ ↦ ((k : ℝ) + a) / ((k : ℝ) + b)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun k : ℕ ↦ 1 + a / (k : ℝ)) atTop (𝓝 (1 + 0)) :=
    (tendsto_const_div_atTop_nhds_zero_nat a).const_add 1
  have h2 : Tendsto (fun k : ℕ ↦ 1 + b / (k : ℝ)) atTop (𝓝 (1 + 0)) :=
    (tendsto_const_div_atTop_nhds_zero_nat b).const_add 1
  refine Tendsto.congr' ?_ (by
    simpa only [Pi.div_apply, add_zero, div_one] using h1.div h2 (by norm_num))
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [Pi.div_apply]
  field_simp [hk']

/-- Uniform bound on `|log |(T^r)'(w)||` for `r ≤ 2` when `w ∈ M.repeller` starts with `(2, 2)`. -/
lemma log_abs_deriv_buffer_le (M : MarkovRenyiMap) {w : ℝ} (hw : w ∈ M.repeller)
    (hw0 : M.coding w 0 = 2) (hw1 : M.coding w 1 = 2) {r : ℕ} (hr : r ≤ 2) :
    |(Real.log |deriv (M.toFun^[r]) w|)| ≤ 2 * Real.log M.C + 2 * M.γ * Real.log 2 := by
  have habs := M.abs_gamma_mul_logCodingSum_sub_log_deriv_le hw r
  rw [abs_sub_comm] at habs
  have hsum_le : M.logCodingSum w r ≤ 2 * Real.log 2 := by
    change ∑ j ∈ Finset.range r, Real.log ((M.coding w j : ℕ) : ℝ) ≤ 2 * Real.log 2
    calc ∑ j ∈ Finset.range r, Real.log ((M.coding w j : ℕ) : ℝ)
      _ = ∑ _j ∈ Finset.range r, Real.log 2 :=
          Finset.sum_congr rfl fun j hj ↦ by
            rcases Nat.lt_succ_iff_lt_or_eq.mp (lt_of_lt_of_le (Finset.mem_range.mp hj) hr) with
              hj1 | rfl
            · rw [Nat.lt_one_iff.mp hj1, hw0]; norm_num
            · rw [hw1]; norm_num
      _ = (r : ℝ) * Real.log 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ 2 * Real.log 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hr)
          (Real.log_nonneg (by norm_num))
  have h1 := abs_sub_le
    (Real.log |deriv (M.toFun^[r]) w|) (M.γ * M.logCodingSum w r) 0
  simp only [sub_zero] at h1
  have hγ_nn : 0 ≤ M.γ := (zero_lt_one.trans M.hγ).le
  have h2 : |M.γ * M.logCodingSum w r| ≤ 2 * M.γ * Real.log 2 := by
    rw [abs_of_nonneg (mul_nonneg hγ_nn (M.logCodingSum_nonneg _ _))]
    linarith [mul_le_mul_of_nonneg_left hsum_le hγ_nn]
  have h3 : (r : ℝ) * Real.log M.C ≤ 2 * Real.log M.C :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (Real.log_pos M.hC).le
  linarith

/-- Generalized block-averaging criterion for Lyapunov limits: if `L k ≥ 1`,
`L k / blockStart L k → 0`, `blockStart L k → ∞`, block averages converge to `α`, and intra-block
remainders are bounded by `A * L k + B`, then `log |(T^n)'(x)| / n → α`. -/
lemma tendsto_log_deriv_div_of_blocks_of_tendsto (M : MarkovRenyiMap) {x : ℝ}
    (hx : x ∈ M.repeller) {L : ℕ → ℕ} (hL1 : ∀ k, 1 ≤ L k)
    (hLS_tend : Tendsto (fun k : ℕ ↦ (L k : ℝ) / (blockStart L k : ℝ)) atTop (𝓝 0))
    (hS_atTop : Tendsto (fun k : ℕ ↦ (blockStart L k : ℝ)) atTop atTop) {α : ℝ}
    (hblk : Tendsto (fun k : ℕ ↦
      Real.log |deriv (M.toFun^[L k]) ((M.toFun^[blockStart L k]) x)| / (L k : ℝ))
      atTop (𝓝 α))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hrem_le : ∀ k : ℕ, ∀ r : ℕ, r < L k →
      |(Real.log |deriv (M.toFun^[r]) ((M.toFun^[blockStart L k]) x)|)| ≤ A * (L k : ℝ) + B) :
    Tendsto (fun n : ℕ ↦ Real.log |deriv (M.toFun^[n]) x| / (n : ℝ)) atTop (𝓝 α) := by
  classical
  let S := blockStart L
  let R : ℕ → ℝ := fun k ↦ A * (L k : ℝ) + B
  have hrem_tend : Tendsto (fun k : ℕ ↦ R k / (S k : ℝ)) atTop (𝓝 0) := by
    have heq : (fun k : ℕ ↦ R k / (S k : ℝ)) =
        fun k : ℕ ↦ A * ((L k : ℝ) / (S k : ℝ)) + B / (S k : ℝ) := by ext k; dsimp [R]; ring
    rw [heq]
    simpa using (hLS_tend.const_mul A).add ((tendsto_const_nhds (x := B)).div_atTop hS_atTop)
  have hS_sum : ∀ k : ℕ, (S k : ℝ) = ∑ j ∈ Finset.range k, (L j : ℝ) := fun k ↦ by
    induction k with
    | zero => simp [S, blockStart]
    | succ k ih =>
      change (S k + L k : ℕ) = ∑ j ∈ Finset.range (k + 1), (L j : ℝ)
      rw [Finset.sum_range_succ, ← ih]; push_cast; ring
  have hlog_sum : ∀ k : ℕ, Real.log |deriv (M.toFun^[S k]) x| =
      ∑ j ∈ Finset.range k, Real.log |deriv (M.toFun^[L j]) ((M.toFun^[S j]) x)| := fun k ↦ by
    induction k with
    | zero => simp [S, blockStart]
    | succ k ih =>
      change Real.log |deriv (M.toFun^[S k + L k]) x| = _
      rw [M.log_abs_deriv_iterate_add hx (S k) (L k), ih, Finset.sum_range_succ]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hblk (ε / 4) (by linarith)
  let d : ℕ → ℝ := fun j ↦ Real.log |deriv (M.toFun^[L j]) ((M.toFun^[S j]) x)|
  let C₀ : ℝ := ∑ j ∈ Finset.range K₁, |d j - α * (L j : ℝ)|
  obtain ⟨K_C, hK_C⟩ := Metric.tendsto_atTop.mp
    ((tendsto_const_nhds (x := C₀)).div_atTop hS_atTop) (ε / 4) (by linarith)
  obtain ⟨K_R, hK_R⟩ := Metric.tendsto_atTop.mp hrem_tend (ε / 4) (by linarith)
  obtain ⟨K_L, hK_L⟩ := Metric.tendsto_atTop.mp (hLS_tend.const_mul |α|) (ε / 4) (by linarith)
  set K₂ := max (max K₁ 1) (max K_C (max K_R K_L))
  refine ⟨S K₂ + 1, fun n hn ↦ ?_⟩
  have hex_blk : ∃ k : ℕ, S k ≤ n ∧ n < S (k + 1) := by
    have hex : ∃ m : ℕ, n < S (m + 1) :=
      ⟨n, Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (id_le_blockStart hL1 (n + 1))⟩
    refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
    cases hk : Nat.find hex with
    | zero => simp [S, blockStart]
    | succ m => have hnot := Nat.find_min hex (by omega : m < Nat.find hex); omega
  obtain ⟨k, hk_le, hk_lt⟩ := hex_blk
  have hk_ge : K₂ ≤ k := by
    by_contra hnot; push Not at hnot
    have hle_S : S (k + 1) ≤ S K₂ := blockStart_mono (by omega : k + 1 ≤ K₂)
    omega
  have hk1 : K₁ ≤ k := (le_max_left K₁ 1).trans ((le_max_left _ _).trans hk_ge)
  have hk_pos_nat : 1 ≤ k := (le_max_right K₁ 1).trans ((le_max_left _ _).trans hk_ge)
  have hS_pos : (0 : ℝ) < (S k : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le hk_pos_nat (id_le_blockStart hL1 k))
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hS_pos (by exact_mod_cast hk_le)
  have hinv_le : (n : ℝ)⁻¹ ≤ (S k : ℝ)⁻¹ := inv_anti₀ hS_pos (by exact_mod_cast hk_le)
  set r := n - S k
  have hr_lt : r < L k := by change n - S k < L k; change n < S k + L k at hk_lt; omega
  have hnr : S k + r = n := Nat.add_sub_of_le hk_le
  have hprefix_le : |(Real.log |deriv (M.toFun^[S k]) x| - α * (S k : ℝ))| ≤
      C₀ + (ε / 4) * (S k : ℝ) := by
    rw [hlog_sum k, hS_sum k, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc |∑ j ∈ Finset.range k, (d j - α * (L j : ℝ))|
      _ ≤ ∑ j ∈ Finset.range k, |d j - α * (L j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ = C₀ + ∑ j ∈ Finset.Ico K₁ k, |d j - α * (L j : ℝ)| := by
          rw [← Finset.sum_range_add_sum_Ico _ hk1]
      _ ≤ C₀ + ∑ j ∈ Finset.Ico K₁ k, (ε / 4) * (L j : ℝ) := by
          refine add_le_add le_rfl (Finset.sum_le_sum fun j hj ↦ ?_)
          have hLj_pos : (0 : ℝ) < (L j : ℝ) := Nat.cast_pos.mpr (hL1 j)
          have hdist : |d j / (L j : ℝ) - α| < ε / 4 := by
            simpa only [Real.dist_eq] using hK₁ j (Finset.mem_Ico.mp hj).1
          rw [show d j - α * (L j : ℝ) = (d j / (L j : ℝ) - α) * (L j : ℝ) by
            field_simp [hLj_pos.ne'], abs_mul, abs_of_pos hLj_pos]
          exact mul_le_mul_of_nonneg_right hdist.le hLj_pos.le
      _ ≤ C₀ + ∑ j ∈ Finset.range k, (ε / 4) * (L j : ℝ) :=
          add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg
            (fun _ hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
            fun _ _ _ ↦ by positivity)
      _ = C₀ + (ε / 4) * ∑ j ∈ Finset.range k, (L j : ℝ) := by rw [← Finset.mul_sum]
  have hrem_bound : |(Real.log |deriv (M.toFun^[r]) ((M.toFun^[S k]) x)| - α * (r : ℝ))| ≤
      R k + |α| * (L k : ℝ) := by
    have hr_le : (r : ℝ) ≤ (L k : ℝ) := by exact_mod_cast hr_lt.le
    calc |(Real.log |deriv (M.toFun^[r]) ((M.toFun^[S k]) x)| - α * (r : ℝ))|
      _ ≤ |(Real.log |deriv (M.toFun^[r]) ((M.toFun^[S k]) x)|)| + |α * (r : ℝ)| := abs_sub _ _
      _ ≤ R k + |α| * (L k : ℝ) := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r)]
          exact add_le_add (hrem_le k r hr_lt) (mul_le_mul_of_nonneg_left hr_le (abs_nonneg α))
  have htot : |(Real.log |deriv (M.toFun^[n]) x| - α * (n : ℝ))| ≤
      C₀ + (ε / 4) * (S k : ℝ) + R k + |α| * (L k : ℝ) := by
    rw [← hnr, M.log_abs_deriv_iterate_add hx (S k) r, Nat.cast_add, mul_add,
      show Real.log |deriv (M.toFun^[S k]) x| +
          Real.log |deriv (M.toFun^[r]) ((M.toFun^[S k]) x)| -
          (α * (S k : ℝ) + α * (r : ℝ)) =
        (Real.log |deriv (M.toFun^[S k]) x| - α * (S k : ℝ)) +
          (Real.log |deriv (M.toFun^[r]) ((M.toFun^[S k]) x)| - α * (r : ℝ)) by ring]
    exact (abs_add_le _ _).trans (by linarith [hprefix_le, hrem_bound])
  have hC_lt : C₀ / (S k : ℝ) < ε / 4 := by
    have h := hK_C k ((le_max_left K_C _).trans ((le_max_right _ _).trans hk_ge))
    have hC_nn : 0 ≤ C₀ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    change dist (C₀ / (S k : ℝ)) 0 < ε / 4 at h
    simpa only [Real.dist_eq, sub_zero,
      abs_of_nonneg (div_nonneg hC_nn hS_pos.le)] using h
  have hR_lt : R k / (S k : ℝ) < ε / 4 := by
    have h := hK_R k ((le_max_left K_R K_L).trans
      ((le_max_right K_C _).trans ((le_max_right _ _).trans hk_ge)))
    have hR_nn : 0 ≤ R k := by positivity
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hR_nn hS_pos.le)] using h
  have hL_lt : |α| * ((L k : ℝ) / (S k : ℝ)) < ε / 4 := by
    have h := hK_L k ((le_max_right K_R K_L).trans
      ((le_max_right K_C _).trans ((le_max_right _ _).trans hk_ge)))
    change dist (|α| * ((L k : ℝ) / (S k : ℝ))) (|α| * 0) < ε / 4 at h
    simpa only [Real.dist_eq, mul_zero, sub_zero, abs_of_nonneg (by positivity :
      0 ≤ |α| * ((L k : ℝ) / (S k : ℝ)))] using h
  rw [Real.dist_eq,
    show Real.log |deriv (M.toFun^[n]) x| / (n : ℝ) - α =
      (Real.log |deriv (M.toFun^[n]) x| - α * (n : ℝ)) * (n : ℝ)⁻¹ by field_simp [hn_pos.ne'],
    abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
  calc |(Real.log |deriv (M.toFun^[n]) x| - α * (n : ℝ))| * (n : ℝ)⁻¹
    _ ≤ (C₀ + (ε / 4) * (S k : ℝ) + R k + |α| * (L k : ℝ)) * (S k : ℝ)⁻¹ :=
        mul_le_mul htot hinv_le (inv_nonneg.mpr hn_pos.le) (by positivity)
    _ = C₀ / (S k : ℝ) + ε / 4 + R k / (S k : ℝ) + |α| * ((L k : ℝ) / (S k : ℝ)) := by
        field_simp [hS_pos.ne']
    _ < ε := by linarith

/-- Block-averaging criterion for Lyapunov limits along linearly growing blocks
`k + 3 ≤ L k ≤ k + 5`. -/
lemma tendsto_log_deriv_div_of_blocks (M : MarkovRenyiMap) {x : ℝ} (hx : x ∈ M.repeller)
    {L : ℕ → ℕ} (hL_lo : ∀ k : ℕ, k + 3 ≤ L k) (hL_hi : ∀ k : ℕ, L k ≤ k + 5) {α : ℝ}
    (hblk : Tendsto (fun k : ℕ ↦
      Real.log |deriv (M.toFun^[L k]) ((M.toFun^[blockStart L k]) x)| / (L k : ℝ))
      atTop (𝓝 α))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hrem_le : ∀ k : ℕ, ∀ r : ℕ, r < L k →
      |(Real.log |deriv (M.toFun^[r]) ((M.toFun^[blockStart L k]) x)|)| ≤ A * (L k : ℝ) + B) :
    Tendsto (fun n : ℕ ↦ Real.log |deriv (M.toFun^[n]) x| / (n : ℝ)) atTop (𝓝 α) := by
  have hL1 : ∀ k, 1 ≤ L k := fun k ↦ by have := hL_lo k; omega
  have hS_quad : ∀ k : ℕ, k * (k + 5) ≤ 2 * blockStart L k := fun k ↦ by
    induction k with
    | zero => simp [blockStart]
    | succ k ih =>
      have hk := hL_lo k
      change (k + 1) * (k + 1 + 5) ≤ 2 * (blockStart L k + L k)
      nlinarith
  have hLS_tend : Tendsto (fun k : ℕ ↦ (L k : ℝ) / (blockStart L k : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun k ↦ by positivity) ?_
      (tendsto_const_div_atTop_nhds_zero_nat 2)
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hS_pos : (0 : ℝ) < (blockStart L k : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le hk (id_le_blockStart hL1 k))
    rw [div_le_div_iff₀ hS_pos hk_pos]
    have h1 : (L k : ℝ) ≤ (k : ℝ) + 5 := by exact_mod_cast hL_hi k
    have h2 : (k : ℝ) * ((k : ℝ) + 5) ≤ 2 * (blockStart L k : ℝ) := by exact_mod_cast hS_quad k
    nlinarith
  have hS_atTop : Tendsto (fun k : ℕ ↦ (blockStart L k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (id_le_blockStart hL1) tendsto_id)
  exact M.tendsto_log_deriv_div_of_blocks_of_tendsto hx hL1 hLS_tend hS_atTop hblk hA hB hrem_le

private lemma linear_bound_of_tendsto_div {g : ℕ → ℝ} {α : ℝ}
    (htend : Tendsto (fun n : ℕ ↦ g n / (n : ℝ)) atTop (𝓝 α)) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ n : ℕ, |g n| ≤ A * (n : ℝ) + B := by
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
  let N := max N₀ 1
  refine ⟨|α| + 1, ∑ j ∈ Finset.range N, |g j|, by positivity,
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun n ↦ ?_⟩
  by_cases hn : n < N
  · have h1 : |g n| ≤ ∑ j ∈ Finset.range N, |g j| :=
      Finset.single_le_sum (f := fun j ↦ |g j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr hn)
    linarith [show (0 : ℝ) ≤ (|α| + 1) * (n : ℝ) by positivity]
  · have hn_ge : N ≤ n := not_lt.mp hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (le_max_right N₀ 1) hn_ge)
    have hdist : |g n / (n : ℝ) - α| < 1 := by
      simpa only [Real.dist_eq] using hN₀ n ((le_max_left N₀ 1).trans hn_ge)
    have hgn : |g n| ≤ (|α| + 1) * (n : ℝ) := by
      have hsub : |g n / (n : ℝ)| ≤ |α| + 1 := by
        calc |g n / (n : ℝ)| = |(g n / (n : ℝ) - α) + α| := by ring_nf
          _ ≤ |g n / (n : ℝ) - α| + |α| := abs_add_le _ _
          _ ≤ 1 + |α| := by linarith
          _ = |α| + 1 := add_comm 1 |α|
      rwa [abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos] at hsub
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.range N) ↦ abs_nonneg (g j)]

private lemma tendsto_floor_mul_add_one_atTop {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun k : ℕ ↦ Nat.floor (θ * ((k : ℝ) + 1)) + 1) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨K, hK⟩ := exists_nat_ge ((B : ℝ) / θ)
  refine ⟨K, fun k hk ↦ (Nat.le_floor ?_).trans (Nat.le_add_right _ 1)⟩
  have hK' : (B : ℝ) / θ ≤ (K : ℝ) := hK
  calc (B : ℝ) ≤ θ * (K : ℝ) := (div_le_iff₀' hθ).mp hK'
    _ ≤ θ * ((k : ℝ) + 1) := mul_le_mul_of_nonneg_left
        (by exact_mod_cast (show K ≤ k + 1 by omega)) hθ.le

/-- Under `HasTemperedDistortion`, the domain `M.lyapunovSpectrumDomain` is convex. -/
theorem convex_lyapunovSpectrumDomain (M : MarkovRenyiMap) (htemp : M.HasTemperedDistortion) :
    Convex ℝ M.lyapunovSpectrumDomain := by
  rw [convex_iff_forall_pos]
  rintro α₁ ⟨hα₁_nn, x₁, hx₁_rep, hx₁_tend⟩ α₂ ⟨hα₂_nn, x₂, hx₂_rep, hx₂_tend⟩ θ₁ θ₂ hθ₁ hθ₂ hsum
  simp only [smul_eq_mul]
  have hx₁_real : Tendsto (fun n : ℕ ↦ Real.log |deriv (M.toFun^[n]) x₁| / (n : ℝ))
      atTop (𝓝 α₁) := by
    rw [EReal.coe_ennreal_ofReal,
      max_eq_left hα₁_nn] at hx₁_tend; exact EReal.tendsto_coe.mp hx₁_tend
  have hx₂_real : Tendsto (fun n : ℕ ↦ Real.log |deriv (M.toFun^[n]) x₂| / (n : ℝ))
      atTop (𝓝 α₂) := by
    rw [EReal.coe_ennreal_ofReal,
      max_eq_left hα₂_nn] at hx₂_tend; exact EReal.tendsto_coe.mp hx₂_tend
  obtain ⟨ρ, hρ_pos, hρ_anti, hρ_tend, hρ_dist⟩ := htemp
  let p : ℕ → ℕ := fun k ↦ Nat.floor (θ₁ * ((k : ℝ) + 1)) + 1
  let q : ℕ → ℕ := fun k ↦ Nat.floor (θ₂ * ((k : ℝ) + 1)) + 1
  let L : ℕ → ℕ := fun k ↦ p k + q k + 2
  have hL_lo : ∀ k : ℕ, k + 4 ≤ L k := fun k ↦ by
    have h1 : θ₁ * ((k : ℝ) + 1) < (p k : ℝ) := by push_cast [p]; exact Nat.lt_floor_add_one _
    have h2 : θ₂ * ((k : ℝ) + 1) < (q k : ℝ) := by push_cast [q]; exact Nat.lt_floor_add_one _
    have h3 : (k : ℝ) + 1 < (p k : ℝ) + (q k : ℝ) := by
      calc (k : ℝ) + 1 = θ₁ * ((k : ℝ) + 1) + θ₂ * ((k : ℝ) + 1) := by
            rw [← add_mul, hsum, one_mul]
        _ < (p k : ℝ) + (q k : ℝ) := add_lt_add h1 h2
    have h4 : k + 1 < p k + q k := by exact_mod_cast h3
    dsimp [L]; omega
  have hL_hi : ∀ k : ℕ, L k ≤ k + 5 := fun k ↦ by
    have h1 := Nat.floor_le (by positivity : 0 ≤ θ₁ * ((k : ℝ) + 1))
    have h2 := Nat.floor_le (by positivity : 0 ≤ θ₂ * ((k : ℝ) + 1))
    have h3 : ((Nat.floor (θ₁ * ((k : ℝ) + 1)) + Nat.floor (θ₂ * ((k : ℝ) + 1)) : ℕ) : ℝ) ≤
        ((k + 1 : ℕ) : ℝ) := by
      push_cast; linarith [show θ₁ * ((k : ℝ) + 1) + θ₂ * ((k : ℝ) + 1) = (k : ℝ) + 1 by
        rw [← add_mul, hsum, one_mul]]
    have h4 : Nat.floor (θ₁ * ((k : ℝ) + 1)) + Nat.floor (θ₂ * ((k : ℝ) + 1)) ≤ k + 1 := by
      exact_mod_cast h3
    dsimp [L, p, q]; omega
  have hL2 : ∀ k : ℕ, 2 ≤ L k := fun k ↦ by have := hL_lo k; omega
  let block : ∀ k : ℕ, Fin (L k) → ℕ+ := fun k i ↦
    if h1 : i.1 < p k then M.coding x₁ i.1
    else if h2 : i.1 < p k + q k then M.coding x₂ (i.1 - p k)
    else 2
  have hbuf : ∀ k : ℕ,
      block k ⟨L k - 2, by have := hL2 k; omega⟩ = 2 ∧
      block k ⟨L k - 1, by have := hL2 k; omega⟩ = 2 := fun k ↦ by
    have h1 : ¬ (L k - 2 < p k) := by dsimp [L]; omega
    have h2 : ¬ (L k - 2 < p k + q k) := by dsimp [L]; omega
    have h3 : ¬ (L k - 1 < p k) := by dsimp [L]; omega
    have h4 : ¬ (L k - 1 < p k + q k) := by dsimp [L]; omega
    exact ⟨by simp [block, h1, h2], by simp [block, h3, h4]⟩
  obtain ⟨x, hx_rep, hx_cod⟩ := M.exists_repeller_coding_eq_concatBlocks L hL2 block hbuf
  let S := blockStart L
  let y : ℕ → ℝ := fun k ↦ (M.toFun^[S k]) x
  let z : ℕ → ℝ := fun k ↦ (M.toFun^[p k]) (y k)
  let w : ℕ → ℝ := fun k ↦ (M.toFun^[q k]) (z k)
  have hy_rep : ∀ k : ℕ, y k ∈ M.repeller := fun k ↦ M.repeller_iterate hx_rep (S k)
  have hz_rep : ∀ k : ℕ, z k ∈ M.repeller := fun k ↦ M.repeller_iterate (hy_rep k) (p k)
  have hw_rep : ∀ k : ℕ, w k ∈ M.repeller := fun k ↦ M.repeller_iterate (hz_rep k) (q k)
  have hy_cyl : ∀ k : ℕ, ∀ r ≤ p k,
      y k ∈ M.cylinder (fun i : Fin r ↦ M.coding x₁ i.1) := fun k r hr ↦ by
    rw [mem_cylinder_iff]; intro i
    have hi_lt : i.1 < L k := by dsimp [L]; omega
    have hcod_eq : M.coding (y k) i.1 = M.coding x₁ i.1 := by
      rw [M.coding_iterate hx_rep (S k) i.1, add_comm i.1 (S k), hx_cod k ⟨i.1, hi_lt⟩]
      simp [block, lt_of_lt_of_le i.2 hr]
    rw [← hcod_eq]; exact M.mem_interval_coding (hy_rep k) i.1
  have hz_cyl : ∀ k : ℕ, ∀ r ≤ q k,
      z k ∈ M.cylinder (fun j : Fin r ↦ M.coding x₂ j.1) := fun k r hr ↦ by
    rw [mem_cylinder_iff]; intro j
    have hj_lt : p k + j.1 < L k := by dsimp [L]; omega
    have hnot1 : ¬ (p k + j.1 < p k) := by omega
    have hlt2 : p k + j.1 < p k + q k := by omega
    have hcod_eq : M.coding (z k) j.1 = M.coding x₂ j.1 := by
      rw [M.coding_iterate (hy_rep k) (p k) j.1, M.coding_iterate hx_rep (S k) (j.1 + p k),
        show j.1 + p k + S k = S k + (p k + j.1) by ring, hx_cod k ⟨p k + j.1, hj_lt⟩]
      simp [block, hnot1, hlt2]
    rw [← hcod_eq]; exact M.mem_interval_coding (hz_rep k) j.1
  have hw_cod : ∀ k : ℕ, ∀ j < 2, M.coding (w k) j = 2 := fun k j hj ↦ by
    have hj_lt : p k + q k + j < L k := by dsimp [L]; omega
    have hnot1 : ¬ (p k + q k + j < p k) := by omega
    have hnot2 : ¬ (p k + q k + j < p k + q k) := by omega
    rw [M.coding_iterate (hz_rep k) (q k) j, M.coding_iterate (hy_rep k) (p k) (j + q k),
      M.coding_iterate hx_rep (S k) (j + q k + p k),
      show j + q k + p k + S k = S k + (p k + q k + j) by ring,
      hx_cod k ⟨p k + q k + j, hj_lt⟩]
    simp [block, hnot1, hnot2]
  have hpL_tend : Tendsto (fun k : ℕ ↦ (p k : ℝ) / (L k : ℝ)) atTop (𝓝 θ₁) := by
    have hlo_t : Tendsto (fun k : ℕ ↦ θ₁ * (((k : ℝ) + 1) / ((k : ℝ) + 5))) atTop (𝓝 θ₁) := by
      simpa only [mul_one] using (tendsto_add_const_div_add_const 1 5).const_mul θ₁
    have hhi_t : Tendsto (fun k : ℕ ↦ (θ₁ * ((k : ℝ) + 1) + 1) / ((k : ℝ) + 4)) atTop (𝓝 θ₁) := by
      have heq : (fun k : ℕ ↦ (θ₁ * ((k : ℝ) + 1) + 1) / ((k : ℝ) + 4)) =
          fun k : ℕ ↦ θ₁ * (((k : ℝ) + 1) / ((k : ℝ) + 4)) + 1 / ((k : ℝ) + 4) := by ext k; ring
      rw [heq]
      have hdiv0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 4)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using
          (tendsto_const_div_atTop_nhds_zero_nat 1).comp (tendsto_add_atTop_nat 4)
      simpa only [mul_one, add_zero] using
        ((tendsto_add_const_div_add_const 1 4).const_mul θ₁).add hdiv0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_t hhi_t (fun k ↦ ?_) (fun k ↦ ?_)
    · have hL_pos : (0 : ℝ) < (L k : ℝ) := by positivity
      have hk5_pos : (0 : ℝ) < (k : ℝ) + 5 := by positivity
      rw [mul_div_assoc', div_le_div_iff₀ hk5_pos hL_pos]
      have h1 : θ₁ * ((k : ℝ) + 1) ≤ (p k : ℝ) := by
        push_cast [p]; exact (Nat.lt_floor_add_one _).le
      have h2 : (L k : ℝ) ≤ (k : ℝ) + 5 := by exact_mod_cast hL_hi k
      nlinarith
    · have hL_pos : (0 : ℝ) < (L k : ℝ) := by positivity
      have hk4_pos : (0 : ℝ) < (k : ℝ) + 4 := by positivity
      rw [div_le_div_iff₀ hL_pos hk4_pos]
      have h1 : (p k : ℝ) ≤ θ₁ * ((k : ℝ) + 1) + 1 := by
        push_cast [p]; linarith [Nat.floor_le (by positivity : 0 ≤ θ₁ * ((k : ℝ) + 1))]
      have h2 : (k : ℝ) + 4 ≤ (L k : ℝ) := by exact_mod_cast hL_lo k
      nlinarith [show 0 ≤ θ₁ * ((k : ℝ) + 1) + 1 by positivity]
  have hqL_tend : Tendsto (fun k : ℕ ↦ (q k : ℝ) / (L k : ℝ)) atTop (𝓝 θ₂) := by
    have heq : (fun k : ℕ ↦ (q k : ℝ) / (L k : ℝ)) =
        fun k : ℕ ↦ 1 - (p k : ℝ) / (L k : ℝ) - 2 / (L k : ℝ) := by
      ext k
      have hL_pos : (0 : ℝ) < (L k : ℝ) := by positivity
      have hL_eq : (L k : ℝ) = (p k : ℝ) + (q k : ℝ) + 2 := by dsimp [L]; push_cast; ring
      field_simp [hL_pos.ne']; linarith
    rw [heq]
    have h2L : Tendsto (fun k : ℕ ↦ (2 : ℝ) / (L k : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat 2).comp
        (tendsto_atTop_mono (fun k ↦ show k ≤ L k by have := hL_lo k; omega) tendsto_id)
    simpa only [sub_zero, show 1 - θ₁ = θ₂ by linarith] using
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hpL_tend).sub h2L)
  let C_buf : ℝ := 2 * Real.log M.C + 2 * M.γ * Real.log 2
  have hbuf_le : ∀ k : ℕ, ∀ r ≤ 2, |(Real.log |deriv (M.toFun^[r]) (w k)|)| ≤ C_buf :=
    fun k r hr ↦ M.log_abs_deriv_buffer_le (hw_rep k) (hw_cod k 0 (by decide))
      (hw_cod k 1 (by decide)) hr
  have hblk_tend : Tendsto (fun k : ℕ ↦ Real.log |deriv (M.toFun^[L k]) (y k)| / (L k : ℝ))
      atTop (𝓝 (θ₁ * α₁ + θ₂ * α₂)) := by
    have hp_err := M.tendsto_sub_mul_div_blockLen_zero hρ_tend hρ_dist hx₁_rep hx₁_real
      (fun k ↦ Nat.le_add_left 1 _) (fun k ↦ by have := hL_lo k; omega)
      (tendsto_floor_mul_add_one_atTop hθ₁) hpL_tend (fun k ↦ hy_cyl k (p k) le_rfl)
    have hq_err := M.tendsto_sub_mul_div_blockLen_zero hρ_tend hρ_dist hx₂_rep hx₂_real
      (fun k ↦ Nat.le_add_left 1 _) (fun k ↦ by have := hL_lo k; omega)
      (tendsto_floor_mul_add_one_atTop hθ₂) hqL_tend (fun k ↦ hz_cyl k (q k) le_rfl)
    have hw_err : Tendsto (fun k : ℕ ↦ Real.log |deriv (M.toFun^[2]) (w k)| / (L k : ℝ))
        atTop (𝓝 0) := by
      have hbound : Tendsto (fun k : ℕ ↦ C_buf / (L k : ℝ)) atTop (𝓝 0) :=
        (tendsto_const_div_atTop_nhds_zero_nat C_buf).comp
          (tendsto_atTop_mono (fun k ↦ show k ≤ L k by have := hL_lo k; omega) tendsto_id)
      refine squeeze_zero_norm' (Eventually.of_forall fun k ↦ ?_) hbound
      have hL_pos : (0 : ℝ) < (L k : ℝ) := by positivity
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hL_pos]
      exact div_le_div_of_nonneg_right (hbuf_le k 2 le_rfl) hL_pos.le
    have hdecomp : (fun k : ℕ ↦ Real.log |deriv (M.toFun^[L k]) (y k)| / (L k : ℝ)) =
        fun k : ℕ ↦ ((p k : ℝ) / (L k : ℝ) * α₁ + (q k : ℝ) / (L k : ℝ) * α₂) +
          ((Real.log |deriv (M.toFun^[p k]) (y k)| - (p k : ℝ) * α₁) / (L k : ℝ) +
           (Real.log |deriv (M.toFun^[q k]) (z k)| - (q k : ℝ) * α₂) / (L k : ℝ) +
           Real.log |deriv (M.toFun^[2]) (w k)| / (L k : ℝ)) := by
      ext k
      have hL_eq : L k = p k + q k + 2 := rfl
      have hw_eq : (M.toFun^[p k + q k]) (y k) = w k := by
        rw [add_comm (p k) (q k), Function.iterate_add_apply]
      rw [hL_eq, M.log_abs_deriv_iterate_add (hy_rep k) (p k + q k) 2,
        M.log_abs_deriv_iterate_add (hy_rep k) (p k) (q k), hw_eq]
      change (Real.log |deriv (M.toFun^[p k]) (y k)| +
          Real.log |deriv (M.toFun^[q k]) (z k)| +
          Real.log |deriv (M.toFun^[2]) (w k)|) / (L k : ℝ) = _
      ring
    rw [hdecomp]
    simpa only [Pi.add_apply, add_zero] using
      ((hpL_tend.mul_const α₁).add (hqL_tend.mul_const α₂)).add ((hp_err.add hq_err).add hw_err)
  obtain ⟨A₁, B₁, hA₁, hB₁, hg₁⟩ := linear_bound_of_tendsto_div hx₁_real
  obtain ⟨A₂, B₂, hA₂, hB₂, hg₂⟩ := linear_bound_of_tendsto_div hx₂_real
  have hCbuf_nn : 0 ≤ C_buf := (abs_nonneg _).trans (hbuf_le 0 0 (by decide))
  have hρ0_nn : 0 ≤ ρ 0 := (hρ_pos 0).le
  have hrem_le : ∀ k : ℕ, ∀ r : ℕ, r < L k →
      |(Real.log |deriv (M.toFun^[r]) (y k)|)| ≤
        (A₁ + A₂ + 2 * ρ 0) * (L k : ℝ) + (B₁ + B₂ + C_buf) := by
    intro k r hr
    have hpL : p k ≤ L k := by dsimp [L]; omega
    have hqL : q k ≤ L k := by dsimp [L]; omega
    have h1 := fun r' hr' ↦ M.abs_log_deriv_prefix_le hρ_pos hρ_anti hρ_dist hx₁_rep hA₁ hg₁
      (Nat.le_trans hr' hpL) (hy_cyl k r' hr')
    have h2 := fun r' hr' ↦ M.abs_log_deriv_prefix_le hρ_pos hρ_anti hρ_dist hx₂_rep hA₂ hg₂
      (Nat.le_trans hr' hqL) (hz_cyl k r' hr')
    by_cases hrp : r ≤ p k
    · exact (h1 r hrp).trans (by nlinarith [show (0 : ℝ) ≤ (L k : ℝ) from Nat.cast_nonneg _])
    · push Not at hrp
      by_cases hrpq : r ≤ p k + q k
      · rw [show r = p k + (r - p k) by omega,
          M.log_abs_deriv_iterate_add (hy_rep k) (p k) (r - p k)]
        have h_abs := abs_add_le (Real.log |deriv (M.toFun^[p k]) (y k)|)
          (Real.log |deriv (M.toFun^[r - p k]) (z k)|)
        linarith [h1 (p k) le_rfl, h2 (r - p k) (by omega)]
      · push Not at hrpq
        have hw_eq : (M.toFun^[p k + q k]) (y k) = w k := by
          rw [add_comm (p k) (q k), Function.iterate_add_apply]
        rw [show r = (p k + q k) + (r - (p k + q k)) by omega,
          M.log_abs_deriv_iterate_add (hy_rep k) (p k + q k) (r - (p k + q k)),
          M.log_abs_deriv_iterate_add (hy_rep k) (p k) (q k), hw_eq]
        have h_abs1 := abs_add_le (Real.log |deriv (M.toFun^[p k]) (y k)| +
          Real.log |deriv (M.toFun^[q k]) (z k)|)
          (Real.log |deriv (M.toFun^[r - (p k + q k)]) (w k)|)
        have h_abs2 := abs_add_le (Real.log |deriv (M.toFun^[p k]) (y k)|)
          (Real.log |deriv (M.toFun^[q k]) (z k)|)
        linarith [h1 (p k) le_rfl, h2 (q k) le_rfl,
          hbuf_le k (r - (p k + q k)) (by dsimp [L] at hr; omega)]
  have htend := M.tendsto_log_deriv_div_of_blocks hx_rep (fun k ↦ by have := hL_lo k; omega)
    hL_hi hblk_tend (by positivity) (by positivity) hrem_le
  have hnonneg : 0 ≤ θ₁ * α₁ + θ₂ * α₂ := by positivity
  refine ⟨hnonneg, x, hx_rep, ?_⟩
  rw [EReal.coe_ennreal_ofReal, max_eq_left hnonneg]
  exact EReal.tendsto_coe.mpr htend

end Papers.arxiv_2506_16291.MarkovRenyiMap
