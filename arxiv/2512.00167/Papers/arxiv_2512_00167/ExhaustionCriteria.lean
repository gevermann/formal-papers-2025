module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian, "Residual-Weighted
   Decomposition of Positive Operators", arXiv:2512.00167, https://arxiv.org/abs/2512.00167v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_00167.FramesAndKernels

/-!
# Sphere-Dense and Weak-Greedy Trace-Class Exhaustion Criteria

This module formalizes sufficient geometric (unit-sphere density) and greedy convergence criteria
for the iterated residual-weighted rank-one decomposition on the positive trace-class cone under
standard Lean axioms, together with a finite-dimensional non-vacuity witness on
`EuclideanSpace ℂ (Fin 2)`. All operator results are proved over an arbitrary `RCLike` scalar
field `𝕜` (`ℝ` or `ℂ`).

## Main declarations

- **Sphere-dense trace-class exhaustion** (`\label{subsec:3-2}`, Proposition 3.8):
  `denseRange_sphere_iff_sphere_subset_closure`, `summable_re_inner_residualLimit_unit`,
  `residualLimit_eq_zero_of_sphere_dense`, `residualLimit_eq_zero_of_denseRange_sphere`.
- **Weak-greedy and infinitely-often weak-greedy norm convergence** (`\label{cor:c-9}`,
  Remark 3.10): `tendsto_opNorm_residualSeq_zero_of_frequently_weak_greedy`,
  `tendsto_residualSeq_norm_zero_of_frequently_weak_greedy`,
  `residualLimit_eq_zero_of_frequently_weak_greedy`,
  `tendsto_residualSeq_norm_zero_of_weak_greedy_pos`,
  `tendsto_residualSeq_norm_zero_of_weak_greedy`,
  `residualLimit_eq_zero_of_weak_greedy_pos`, `residualLimit_eq_zero_of_weak_greedy`,
  `one_mem_traceClass_of_finiteDimensional`, `exists_weak_greedy_traceClass_witness`.
-/

public section

namespace Papers.arxiv_2512_00167

open Filter Topology
open scoped ENNReal NNReal InnerProductSpace lp ComplexOrder

/-! ### 1. Sphere-dense trace-class exhaustion -/

section SphereDenseExhaustion

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma eq_zero_of_isPositive_of_forall_re_inner_eq_zero {T : H →L[𝕜] H}
    (hT : T.IsPositive) (hzero : ∀ x : H, RCLike.re ⟪x, T x⟫_𝕜 = 0) : T = 0 := by
  refine norm_le_zero_iff.mp (hT.opNorm_le_of_re_inner_le le_rfl fun y ↦ ?_)
  rw [hT.inner_left_eq_inner_right y y, hzero y, zero_mul]

omit [CompleteSpace H] in
/-- Equivalence between subtype `DenseRange` in the unit sphere `Metric.sphere (0 : H) 1` and
inclusion `Metric.sphere (0 : H) 1 ⊆ closure (Set.range u)` in `H` for a sequence of unit vectors.
-/
theorem denseRange_sphere_iff_sphere_subset_closure {u : ℕ → H} (hu : ∀ n, ‖u n‖ = 1) :
    DenseRange
        (fun n : ℕ ↦ (⟨u n, mem_sphere_zero_iff_norm.mpr (hu n)⟩ : Metric.sphere (0 : H) 1)) ↔
      Metric.sphere (0 : H) 1 ⊆ closure (Set.range u) := by
  let f : ℕ → Metric.sphere (0 : H) 1 := fun n ↦ ⟨u n, mem_sphere_zero_iff_norm.mpr (hu n)⟩
  have himg : Subtype.val '' Set.range f = Set.range u := by rw [← Set.range_comp]; rfl
  change DenseRange f ↔ Metric.sphere (0 : H) 1 ⊆ closure (Set.range u)
  rw [DenseRange, Dense]
  refine ⟨fun hd y hy ↦ ?_, fun hsub ⟨y, hy⟩ ↦ ?_⟩
  · have hmem : (⟨y, hy⟩ : Metric.sphere (0 : H) 1) ∈ closure (Set.range f) := hd ⟨y, hy⟩
    rwa [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, himg] at hmem
  · rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, himg]
    exact hsub hy

/-- For positive trace-class `R₀` and unit vectors `u n`, the limit quadratic evaluations
`n ↦ RCLike.re ⟪u n, residualLimit R₀ u (u n)⟫_𝕜` are summable. -/
theorem summable_re_inner_residualLimit_unit {R₀ : H →L[𝕜] H} {u : ℕ → H}
    (hR₀ : 0 ≤ R₀)
    (htr : R₀ ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule)
    (hu : ∀ n, ‖u n‖ = 1) :
    Summable (fun n ↦ RCLike.re ⟪u n, residualLimit R₀ u (u n)⟫_𝕜) := by
  refine Summable.of_nonneg_of_le
    (fun n ↦ (isPositive_residualLimit R₀ u).re_inner_nonneg_right (u n)) (fun n ↦ ?_)
    (summable_norm_residualVec_sq hR₀ hu htr)
  rw [norm_residualVec_sq hR₀ hu n]
  have hle : 0 ≤ RCLike.re ⟪(residualSeq R₀ u n - residualLimit R₀ u) (u n), u n⟫_𝕜 :=
    (ContinuousLinearMap.le_def.mp (residualLimit_le_residualSeq hR₀ hu n)).re_inner_nonneg_left
      (u n)
  simp only [sub_apply, inner_sub_left, map_sub, inner_re_symm] at hle
  linarith

omit [CompleteSpace H] in
private lemma norm_real_smul_add_sq {v w : H} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hvw : RCLike.re ⟪v, w⟫_𝕜 = 0) (p q : ℝ) :
    ‖(p : 𝕜) • v + (q : 𝕜) • w‖ ^ 2 = p ^ 2 + q ^ 2 := by
  rw [norm_add_sq (𝕜 := 𝕜)]
  have hp : ‖(p : 𝕜) • v‖ ^ 2 = p ^ 2 := by rw [norm_smul, hv, mul_one, RCLike.norm_ofReal, sq_abs]
  have hq : ‖(q : 𝕜) • w‖ ^ 2 = q ^ 2 := by rw [norm_smul, hw, mul_one, RCLike.norm_ofReal, sq_abs]
  have hcross : RCLike.re ⟪(p : 𝕜) • v, (q : 𝕜) • w⟫_𝕜 = 0 := by
    rw [inner_smul_left, inner_smul_right, RCLike.conj_ofReal, ← mul_assoc,
      ← RCLike.ofReal_mul, RCLike.re_ofReal_mul, hvw, mul_zero]
  rw [hp, hq, hcross]
  ring

omit [CompleteSpace H] in
private lemma re_inner_real_smul_add {v w : H} (hv : ‖v‖ = 1) (hvw : RCLike.re ⟪v, w⟫_𝕜 = 0)
    (p q : ℝ) :
    RCLike.re ⟪v, (p : 𝕜) • v + (q : 𝕜) • w⟫_𝕜 = p := by
  rw [inner_add_right, inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hv,
    RCLike.ofReal_one, one_pow, mul_one, map_add, RCLike.ofReal_re, RCLike.re_ofReal_mul, hvw,
    mul_zero, add_zero]

/-- If `0 ≤ R₀` is trace-class and the unit-vector sequence `(u_n)_{n ≥ 0}` is dense in the unit
sphere of `H`, then complete exhaustion holds: `residualLimit R₀ u = 0`. -/
theorem residualLimit_eq_zero_of_sphere_dense {R₀ : H →L[𝕜] H} {u : ℕ → H}
    (hR₀ : 0 ≤ R₀)
    (htr : R₀ ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule)
    (hu : ∀ n, ‖u n‖ = 1)
    (hdense : Metric.sphere (0 : H) 1 ⊆ closure (Set.range u)) :
    residualLimit R₀ u = 0 := by
  set R_inf := residualLimit R₀ u
  by_contra hne
  have hRinf_pos : R_inf.IsPositive := isPositive_residualLimit R₀ u
  obtain ⟨x₀, hx₀_pos⟩ : ∃ x₀ : H, 0 < RCLike.re ⟪x₀, R_inf x₀⟫_𝕜 := by
    by_contra! hall_le
    exact hne (eq_zero_of_isPositive_of_forall_re_inner_eq_zero hRinf_pos fun x ↦
      le_antisymm (hall_le x) (hRinf_pos.re_inner_nonneg_right x))
  have hx₀_norm_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr (by rintro rfl; simp at hx₀_pos)
  let v : H := ((‖x₀‖⁻¹ : ℝ) : 𝕜) • x₀
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm, inv_mul_cancel₀ hx₀_norm_pos.ne']
  set δ : ℝ := RCLike.re ⟪v, R_inf v⟫_𝕜
  have hδ_pos : 0 < δ := by
    change 0 < RCLike.re ⟪v, R_inf v⟫_𝕜
    rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_ofReal, ← mul_assoc,
      ← RCLike.ofReal_mul, RCLike.re_ofReal_mul]
    positivity
  by_cases hall : ∀ y : H, y = (RCLike.re ⟪v, y⟫_𝕜 : 𝕜) • v
  · let α : ℝ := RCLike.re ⟪v, u 0⟫_𝕜
    have hu0 : u 0 = (α : 𝕜) • v := hall (u 0)
    have hα_sq : α ^ 2 = 1 := by
      have h1 : ‖(α : 𝕜) • v‖ = 1 := hu0 ▸ hu 0
      rw [norm_smul, hv_norm, mul_one, RCLike.norm_ofReal] at h1
      rw [← sq_abs, h1, one_pow]
    have hv_u0 : v = (α : 𝕜) • u 0 := by
      rw [hu0, smul_smul, ← RCLike.ofReal_mul, ← sq, hα_sq, RCLike.ofReal_one, one_smul]
    have hproj0 : 1 - InnerProductSpace.rankOne 𝕜 (u 0) (u 0) = (0 : H →L[𝕜] H) := by
      ext z
      have hz : z = ((RCLike.re ⟪v, z⟫_𝕜 * α : ℝ) : 𝕜) • u 0 := by
        calc
          z = (RCLike.re ⟪v, z⟫_𝕜 : 𝕜) • v := hall z
          _ = (RCLike.re ⟪v, z⟫_𝕜 : 𝕜) • ((α : 𝕜) • u 0) := by rw [hv_u0]
          _ = ((RCLike.re ⟪v, z⟫_𝕜 * α : ℝ) : 𝕜) • u 0 := by rw [smul_smul, ← RCLike.ofReal_mul]
      rw [sub_apply, one_apply_eq_self, zero_apply, sub_eq_zero, InnerProductSpace.rankOne_apply]
      conv_rhs => rw [hz]
      conv_lhs => rw [hz]
      rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hu 0, RCLike.ofReal_one, one_pow, mul_one]
    have hR1 : residualSeq R₀ u 1 = 0 := by
      rw [residualSeq_succ, residualSeq_zero, residualUpdate_def, hproj0,
        ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
    exact hne (le_antisymm ((residualLimit_le_residualSeq hR₀ hu 1).trans_eq hR1)
      (residualLimit_nonneg R₀ u))
  · push Not at hall
    obtain ⟨y₀, hy₀⟩ := hall
    let z : H := y₀ - (RCLike.re ⟪v, y₀⟫_𝕜 : 𝕜) • v
    have hz_norm_pos : 0 < ‖z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy₀)
    have hvz : RCLike.re ⟪v, z⟫_𝕜 = 0 := by
      rw [show z = y₀ - (RCLike.re ⟪v, y₀⟫_𝕜 : 𝕜) • v from rfl, inner_sub_right, inner_smul_right,
        inner_self_eq_norm_sq_to_K, hv_norm, RCLike.ofReal_one, one_pow, mul_one, map_sub,
        RCLike.ofReal_re, sub_self]
    let w : H := ((‖z‖⁻¹ : ℝ) : 𝕜) • z
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm, inv_mul_cancel₀ hz_norm_pos.ne']
    have hvw : RCLike.re ⟪v, w⟫_𝕜 = 0 := by
      simp only [w, inner_smul_right, RCLike.re_ofReal_mul, hvz, mul_zero]
    let φ : H → ℝ := fun x ↦ RCLike.re ⟪x, R_inf x⟫_𝕜
    have hφ_cont : Continuous φ :=
      RCLike.reCLM.continuous.comp (continuous_id.inner R_inf.continuous)
    obtain ⟨ε, hε_pos, hε_ball⟩ :=
      Metric.continuousAt_iff.mp hφ_cont.continuousAt (δ / 2) (by positivity)
    have hφ_ge : ∀ x ∈ Metric.ball v ε, δ / 2 ≤ φ x := fun x hx ↦ by
      have hlt : |φ x - δ| < δ / 2 := by
        simpa only [Real.dist_eq, show φ v = δ from rfl] using hε_ball hx
      linarith [(abs_lt.mp hlt).1]
    let ε₀ : ℝ := min ε 1
    have hε₀_pos : 0 < ε₀ := lt_min hε_pos zero_lt_one
    have hε₀_le : ε₀ ≤ ε := min_le_left ε 1
    let t : ℕ → ℝ := fun k ↦ ε₀ / (4 * ((k : ℝ) + 1))
    have ht_pos : ∀ k, 0 < t k := fun k ↦ by positivity
    have ht_lt : ∀ k, 2 * t k < ε := fun k ↦ by
      have hle : 2 * t k ≤ ε₀ / 2 := by
        rw [show 2 * t k = (2 * ε₀) / (4 * ((k : ℝ) + 1)) by dsimp [t]; ring,
          show ε₀ / 2 = (2 * ε₀) / 4 by ring]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (by linarith [Nat.cast_nonneg (α := ℝ) k])
      linarith
    let a : ℝ → ℝ := fun r ↦ (1 - r ^ 2) / (1 + r ^ 2)
    let b : ℝ → ℝ := fun r ↦ (2 * r) / (1 + r ^ 2)
    let γ : ℕ → H := fun k ↦ (a (t k) : 𝕜) • v + (b (t k) : 𝕜) • w
    have hγ_sphere : ∀ k, γ k ∈ Metric.sphere (0 : H) 1 := fun k ↦ by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖γ k‖ ^ 2 = 1 := by
        rw [norm_real_smul_add_sq hv_norm hw_norm hvw]
        dsimp only [a, b]
        have hden : (1 + t k ^ 2) ≠ 0 := by positivity
        field_simp; ring
      nlinarith [norm_nonneg (γ k)]
    have hγ_ball : ∀ k, γ k ∈ Metric.ball v ε := fun k ↦ by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : γ k - v = ((a (t k) - 1 : ℝ) : 𝕜) • v + (b (t k) : 𝕜) • w := by
        dsimp only [γ]; rw [RCLike.ofReal_sub, sub_smul, RCLike.ofReal_one, one_smul]; abel
      have hsq : ‖γ k - v‖ ^ 2 < ε ^ 2 := by
        rw [hsub, norm_real_smul_add_sq hv_norm hw_norm hvw]
        have hident : (a (t k) - 1) ^ 2 + b (t k) ^ 2 = (4 * t k ^ 2) / (1 + t k ^ 2) := by
          dsimp only [a, b]
          have hden : (1 + t k ^ 2) ≠ 0 := by positivity
          field_simp; ring
        have hle4 : (4 * t k ^ 2) / (1 + t k ^ 2) ≤ (2 * t k) ^ 2 := by
          have h1 : (1 : ℝ) ≤ 1 + t k ^ 2 := by linarith [sq_nonneg (t k)]
          calc
            (4 * t k ^ 2) / (1 + t k ^ 2) ≤ (4 * t k ^ 2) / 1 :=
              div_le_div_of_nonneg_left (by positivity) zero_lt_one h1
            _ = (2 * t k) ^ 2 := by ring
        calc
          (a (t k) - 1) ^ 2 + b (t k) ^ 2 = (4 * t k ^ 2) / (1 + t k ^ 2) := hident
          _ ≤ (2 * t k) ^ 2 := hle4
          _ < ε ^ 2 := (sq_lt_sq₀ (by linarith [ht_pos k]) hε_pos.le).mpr (ht_lt k)
      exact (sq_lt_sq₀ (norm_nonneg _) hε_pos.le).mp hsq
    have hγ_inj : Function.Injective γ := by
      intro j k hjk
      have ha_eq : a (t j) = a (t k) := by
        simpa only [γ, re_inner_real_smul_add hv_norm hvw] using
          congrArg (fun z ↦ RCLike.re ⟪v, z⟫_𝕜) hjk
      dsimp only [a] at ha_eq
      rw [div_eq_div_iff (by positivity) (by positivity)] at ha_eq
      have hteq : t j = t k :=
        (sq_eq_sq₀ (ht_pos j).le (ht_pos k).le).mp (by linarith : t j ^ 2 = t k ^ 2)
      dsimp only [t] at hteq
      rw [div_eq_div_iff (by positivity) (by positivity)] at hteq
      exact Nat.cast_injective (by nlinarith : (j : ℝ) = (k : ℝ))
    let s : Set ℕ := {n : ℕ | u n ∈ Metric.ball v ε}
    have hs_inf : s.Infinite := by
      by_contra hs_fin
      rw [Set.not_infinite] at hs_fin
      obtain ⟨z₀, ⟨k₀, rfl⟩, hz₀_not⟩ :=
        ((Set.infinite_range_of_injective hγ_inj).sdiff (hs_fin.image u)).nonempty
      obtain ⟨_, ⟨hmem_ball, hnot_img⟩, n₀, rfl⟩ := mem_closure_iff.mp (hdense (hγ_sphere k₀))
        (Metric.ball v ε \ (u '' s)) (Metric.isOpen_ball.sdiff (hs_fin.image u).isClosed)
        ⟨hγ_ball k₀, hz₀_not⟩
      exact hnot_img ⟨n₀, hmem_ball, rfl⟩
    have hlim0 : Tendsto (fun n ↦ φ (u n)) atTop (𝓝 0) :=
      (summable_re_inner_residualLimit_unit hR₀ htr hu).tendsto_atTop_zero
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim0 (δ / 2) (by positivity)
    obtain ⟨n, hn_mem, hn_gt⟩ := hs_inf.exists_gt N
    have hd := hN n hn_gt.le
    rw [Real.dist_eq, sub_zero] at hd
    linarith [(abs_lt.mp hd).2, hφ_ge (u n) hn_mem]

/-- Subtype `DenseRange` formulation of sphere-dense trace-class exhaustion. -/
theorem residualLimit_eq_zero_of_denseRange_sphere {R₀ : H →L[𝕜] H} {u : ℕ → H}
    (hR₀ : 0 ≤ R₀)
    (htr : R₀ ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule)
    (hu : ∀ n, ‖u n‖ = 1)
    (hdense : DenseRange
      (fun n : ℕ ↦ (⟨u n, mem_sphere_zero_iff_norm.mpr (hu n)⟩ : Metric.sphere (0 : H) 1))) :
    residualLimit R₀ u = 0 :=
  residualLimit_eq_zero_of_sphere_dense hR₀ htr hu
    ((denseRange_sphere_iff_sphere_subset_closure hu).mp hdense)

end SphereDenseExhaustion

/-! ### 2. Weak-greedy and infinitely-often weak-greedy norm convergence -/

section GreedyConvergence

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- If `0 ≤ R₀` is trace-class and the weak-greedy inequality `c * ‖R_n‖ ≤ re ⟪u_n, R_n u_n⟫`
holds infinitely often with `0 < c`, then `‖R_n‖ → 0`. -/
theorem tendsto_opNorm_residualSeq_zero_of_frequently_weak_greedy
    {R₀ : H →L[𝕜] H} {u : ℕ → H} {c : ℝ}
    (hR₀ : 0 ≤ R₀)
    (htr : R₀ ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule)
    (hu : ∀ n, ‖u n‖ = 1)
    (hc : 0 < c)
    (hgreedy : ∃ᶠ n in atTop, c * ‖residualSeq R₀ u n‖ ≤
      RCLike.re ⟪u n, residualSeq R₀ u n (u n)⟫_𝕜) :
    Tendsto (fun n ↦ ‖residualSeq R₀ u n‖) atTop (𝓝 0) := by
  have hlim_re : Tendsto (fun n ↦ RCLike.re ⟪u n, residualSeq R₀ u n (u n)⟫_𝕜) atTop (𝓝 0) :=
    (summable_norm_residualVec_sq hR₀ hu htr).tendsto_atTop_zero.congr
      (norm_residualVec_sq hR₀ hu)
  rw [Metric.tendsto_atTop] at hlim_re ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hlim_re (c * ε) (mul_pos hc hε)
  obtain ⟨N, hN_ge, hN_gr⟩ := Filter.frequently_atTop.mp hgreedy N₁
  have hN_lt : ‖residualSeq R₀ u N‖ < ε := by
    have hd := hN₁ N hN_ge
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg ((isPositive_residualSeq hR₀ hu N).re_inner_nonneg_right (u N))] at hd
    exact lt_of_mul_lt_mul_left (hN_gr.trans_lt hd) hc.le
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_norm]
  exact (antitone_norm_residualSeq hR₀ hu hn).trans_lt hN_lt

/-- Operator-norm convergence `R_n → 0` under infinitely-often weak-greedy unit updates on a
positive trace-class operator `R₀`. -/
theorem tendsto_residualSeq_norm_zero_of_frequently_weak_greedy
    {R₀ : H →L[𝕜] H} {u : ℕ → H} {c : ℝ} (hR₀ : 0 ≤ R₀)
    (htr : R₀ ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule)
    (hu : ∀ n, ‖u n‖ = 1) (hc : 0 < c)
    (hgreedy : ∃ᶠ n in atTop, c * ‖residualSeq R₀ u n‖ ≤
      RCLike.re ⟪u n, residualSeq R₀ u n (u n)⟫_𝕜) :
    Tendsto (residualSeq R₀ u) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_opNorm_residualSeq_zero_of_frequently_weak_greedy hR₀ htr hu hc hgreedy)

/-- Complete exhaustion `residualLimit R₀ u = 0` under infinitely-often weak-greedy unit updates on
a positive trace-class operator `R₀`. -/
theorem residualLimit_eq_zero_of_frequently_weak_greedy
    {R₀ : H →L[𝕜] H} {u : ℕ → H} {c : ℝ} (hR₀ : 0 ≤ R₀)
    (htr : R₀ ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule)
    (hu : ∀ n, ‖u n‖ = 1) (hc : 0 < c)
    (hgreedy : ∃ᶠ n in atTop, c * ‖residualSeq R₀ u n‖ ≤
      RCLike.re ⟪u n, residualSeq R₀ u n (u n)⟫_𝕜) :
    residualLimit R₀ u = 0 := by
  have hnorm := tendsto_residualSeq_norm_zero_of_frequently_weak_greedy hR₀ htr hu hc hgreedy
  refine (eq_residualLimit_of_tendsto_sot hR₀ hu fun x ↦ ?_).symm
  simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, zero_apply] using
    ((ContinuousLinearMap.apply 𝕜 H x).continuous.tendsto (0 : H →L[𝕜] H)).comp hnorm

/-- Operator-norm convergence `R_n → 0` under weak-greedy unit updates (`0 < c`) at every step on a
positive trace-class operator `R₀`. -/
theorem tendsto_residualSeq_norm_zero_of_weak_greedy_pos
    {R₀ : H →L[𝕜] H} {u : ℕ → H} {c : ℝ} (hR₀ : 0 ≤ R₀)
    (htr : R₀ ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule)
    (hu : ∀ n, ‖u n‖ = 1) (hc : 0 < c)
    (hgreedy : ∀ n, c * ‖residualSeq R₀ u n‖ ≤ RCLike.re ⟪u n, residualSeq R₀ u n (u n)⟫_𝕜) :
    Tendsto (residualSeq R₀ u) atTop (𝓝 0) :=
  tendsto_residualSeq_norm_zero_of_frequently_weak_greedy hR₀ htr hu hc
    (Eventually.frequently (Eventually.of_forall hgreedy))

/-- Operator-norm convergence `R_n → 0` under weak-greedy unit updates with `c ∈ (0, 1]` on a
positive trace-class operator `R₀`. -/
theorem tendsto_residualSeq_norm_zero_of_weak_greedy
    {R₀ : H →L[𝕜] H} {u : ℕ → H} {c : ℝ} (hR₀ : 0 ≤ R₀)
    (htr : R₀ ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule)
    (hu : ∀ n, ‖u n‖ = 1) (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    (hgreedy : ∀ n, c * ‖residualSeq R₀ u n‖ ≤ RCLike.re ⟪u n, residualSeq R₀ u n (u n)⟫_𝕜) :
    Tendsto (residualSeq R₀ u) atTop (𝓝 0) :=
  tendsto_residualSeq_norm_zero_of_weak_greedy_pos hR₀ htr hu hc.1 hgreedy

/-- Complete exhaustion `residualLimit R₀ u = 0` under weak-greedy unit updates (`0 < c`) on a
positive trace-class operator `R₀`. -/
theorem residualLimit_eq_zero_of_weak_greedy_pos
    {R₀ : H →L[𝕜] H} {u : ℕ → H} {c : ℝ} (hR₀ : 0 ≤ R₀)
    (htr : R₀ ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule)
    (hu : ∀ n, ‖u n‖ = 1) (hc : 0 < c)
    (hgreedy : ∀ n, c * ‖residualSeq R₀ u n‖ ≤ RCLike.re ⟪u n, residualSeq R₀ u n (u n)⟫_𝕜) :
    residualLimit R₀ u = 0 :=
  residualLimit_eq_zero_of_frequently_weak_greedy hR₀ htr hu hc
    (Eventually.frequently (Eventually.of_forall hgreedy))

/-- Complete exhaustion `residualLimit R₀ u = 0` under weak-greedy unit updates with `c ∈ (0, 1]`
on a positive trace-class operator `R₀`. -/
theorem residualLimit_eq_zero_of_weak_greedy
    {R₀ : H →L[𝕜] H} {u : ℕ → H} {c : ℝ} (hR₀ : 0 ≤ R₀)
    (htr : R₀ ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule)
    (hu : ∀ n, ‖u n‖ = 1) (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    (hgreedy : ∀ n, c * ‖residualSeq R₀ u n‖ ≤ RCLike.re ⟪u n, residualSeq R₀ u n (u n)⟫_𝕜) :
    residualLimit R₀ u = 0 :=
  residualLimit_eq_zero_of_weak_greedy_pos hR₀ htr hu hc.1 hgreedy

/-- On a finite-dimensional Hilbert space `H`, the identity operator `(1 : H →L[𝕜] H)` belongs to
the trace-class ideal. -/
theorem one_mem_traceClass_of_finiteDimensional [FiniteDimensional 𝕜 H] :
    (1 : H →L[𝕜] H) ∈
      ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule := by
  let b := (stdOrthonormalBasis 𝕜 H).toHilbertBasis
  exact (ContinuousLinearMap.isPositive_one.summable_re_inner_iff_mem_traceClass b).mp
    Summable.of_finite

/-- Non-vacuity witness on `EuclideanSpace ℂ (Fin 2)`: initializing at `R₀ = 1` (nonzero positive
trace-class) with alternating standard basis unit vectors `u n` and `c = 1` satisfies the
weak-greedy inequality at every step and yields `R_n → 0` and `R_∞ = 0`. -/
theorem exists_weak_greedy_traceClass_witness :
    ∃ (R₀ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (u : ℕ → EuclideanSpace ℂ (Fin 2)) (c : ℝ),
      R₀ ≠ 0 ∧ 0 ≤ R₀ ∧
      R₀ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2))).finiteSubmodule ∧
      (∀ n, ‖u n‖ = 1) ∧ c ∈ Set.Ioc (0 : ℝ) 1 ∧
      (∀ n, c * ‖residualSeq R₀ u n‖ ≤ Complex.re ⟪u n, residualSeq R₀ u n (u n)⟫_ℂ) ∧
      Tendsto (residualSeq R₀ u) atTop (𝓝 0) ∧ residualLimit R₀ u = 0 := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have he₀_inner : ⟪e₀, e₀⟫_ℂ = 1 := by simp [e₀]
  have he₁_inner : ⟪e₁, e₁⟫_ℂ = 1 := by simp [e₁]
  let u : ℕ → EuclideanSpace ℂ (Fin 2) := fun n ↦ if n % 2 = 0 then e₀ else e₁
  have hu : ∀ n, ‖u n‖ = 1 := fun n ↦ by dsimp [u]; split_ifs <;> simp [he₀, he₁]
  have h1_nonneg : (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ≤ 1 :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_one
  have htr := one_mem_traceClass_of_finiteDimensional (𝕜 := ℂ) (H := EuclideanSpace ℂ (Fin 2))
  have hc : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  have h1_ne : (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ≠ 0 := fun h ↦
    (one_ne_zero (α := ℝ)) (by simpa [he₀] using congrArg (fun T ↦ ‖T e₀‖) h)
  have h1_eq : (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      InnerProductSpace.rankOne ℂ e₀ e₀ + InnerProductSpace.rankOne ℂ e₁ e₁ := by
    ext x i; fin_cases i <;>
      simp [e₀, e₁, InnerProductSpace.rankOne_apply, EuclideanSpace.inner_single_left]
  let R := residualSeq (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) u
  have hR1 : R 1 = InnerProductSpace.rankOne ℂ e₁ e₁ := by
    rw [show R 1 = residualSeq 1 u 1 from rfl, residualSeq_succ, residualSeq_zero,
      show u 0 = e₀ from rfl, residualUpdate_eq_sub_rankOne h1_nonneg e₀,
      ContinuousLinearMap.posSqrt_one, one_apply_eq_self, h1_eq, add_sub_cancel_left]
  have hR2 : R 2 = 0 := by
    have hP₁ := InnerProductSpace.isStarProjection_rankOne_self (𝕜 := ℂ) he₁
    have hpos₁ : (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ≤
        InnerProductSpace.rankOne ℂ e₁ e₁ := ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (ContinuousLinearMap.IsPositive.of_isStarProjection hP₁)
    rw [show R 2 = residualSeq 1 u 2 from rfl, residualSeq_succ, ← show R 1 = residualSeq 1 u 1
      from rfl, hR1, show u 1 = e₁ from rfl, residualUpdate_eq_sub_rankOne hpos₁ e₁,
      ContinuousLinearMap.posSqrt_of_isStarProjection hP₁, InnerProductSpace.rankOne_apply,
      he₁_inner, one_smul, sub_self]
  have h1_le : ‖R 0‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [show R 0 = (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) from
      residualSeq_zero 1 u, one_apply_eq_self, one_mul]
  have hgreedy : ∀ n, (1 : ℝ) * ‖R n‖ ≤ Complex.re ⟪u n, R n (u n)⟫_ℂ := fun n ↦ by
    rcases n with _ | _ | n
    · rw [one_mul]; refine h1_le.trans ?_
      rw [show R 0 = 1 from residualSeq_zero 1 u, show u 0 = e₀ from rfl, one_apply_eq_self,
        he₀_inner, Complex.one_re]
    · have hR1_le : ‖R 1‖ ≤ 1 :=
        (antitone_norm_residualSeq h1_nonneg hu (by decide : 0 ≤ 1)).trans h1_le
      rw [one_mul]; refine hR1_le.trans ?_
      rw [hR1, show u 1 = e₁ from rfl, InnerProductSpace.rankOne_apply, he₁_inner, one_smul,
        he₁_inner, Complex.one_re]
    · have h0 : R (n + 1 + 1) = 0 :=
        (residualSeq_eq_zero_of_eq_zero hR2 (n + 1 + 1) (by omega)).1
      rw [h0]; simp
  exact ⟨1, u, 1, h1_ne, h1_nonneg, htr, hu, hc, hgreedy,
    tendsto_residualSeq_norm_zero_of_weak_greedy h1_nonneg htr hu hc hgreedy,
    residualLimit_eq_zero_of_weak_greedy h1_nonneg htr hu hc hgreedy⟩

end GreedyConvergence

end Papers.arxiv_2512_00167
