module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. O. Ariyo, M. E. Egwe, "Equivalence of
   Quaternionic Heisenberg Homogeneous Quasi-norms", arXiv:2509.06961v1,
   https://arxiv.org/abs/2509.06961v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_06961.QuasiNorms

/-!
# Global Equivalence of Homogeneous Quasi-Norms, Box Norm, and Section 2 Errata

This module formalizes Section 2 (Theorems 1 and 2, pairwise equivalences across Examples 1–6,
and verified proof errata with sharp repairs) of Ariyo and Egwe's preprint on homogeneous
quasi-norms on the $(4n + 3)$-dimensional quaternionic Heisenberg group `QuaternionicHeisenberg n`
under standard Lean axioms.

## Main declarations

- **Theorem 1 (Global equivalence of continuous dilation-invariant quasi-norms)**:
  - `Papers.«arxiv-2509.06961».equivalence_of_continuous_dilationInvariantQuasiNorms`:
    bridge proof via `isQuasiNorm_of_continuous_isDilationInvariant` and
    `areEquivalent_of_isQuasiNorm`.
  - `Papers.«arxiv-2509.06961».equivalence_direct_sphere_proof`: direct unit-sphere compactness
    proof on `HomogeneousGroup.unitSphere N₁` using `IsCompact.exists_isMinOn` and
    `IsCompact.exists_isMaxOn`, normalizing `ν ≠ 1` via `dilation (N₁ ν)⁻¹ ν ∈ unitSphere N₁`.
- **Pairwise equivalences across Examples 1, 2, 3, 5, and 6**: constructive and Theorem 1 proofs
  of `AreEquivalent` among `koranyiNorm`, `follandSteinGauge`, `alphaNorm α` (`α > 0`),
  `maxNorm`, and (for `[NeZero n]`) `fun p ↦ subRiemannianDist 1 p`.
- **Theorem 2 (Euclidean properties and non-homogeneity of `boxNorm`)**:
  `boxNorm_euclidean_properties`, `boxNorm_dilation_exact`, `boxNorm_dilation_ne_of_vert_ne_zero`,
  `boxNorm_dilation_eq_iff`, `boxNorm_not_homogeneous`,
  `boxNorm_not_dilationInvariantQuasiNorm`, and `boxNorm_not_equivalent_koranyiNorm`.
- **Verified Section 2 Theorem 1 proof errata and sharp repairs**:
  - `not_dilation_mem_unitSphere` and `not_dilation_norm_eq_self` (witness `N₁ = koranyiNorm`,
    `koranyiNorm ν = 2`, `koranyiNorm (dilation 2 ν) = 4 ∉ {1, 2}`) and sharp repair
    `dilation_inv_mem_unitSphere`;
  - `not_max_on_S2_upper_bound` (witness `N₁ = koranyiNorm`, `N₂ = (2 : ℝ) • koranyiNorm`,
    `M = 1` on `S₂`) and sharp repair `max_on_S1_upper_bound`.
-/

public section

namespace Papers.arxiv_2509_06961

open Filter Function MeasureTheory Metric Set Topology QuaternionicHeisenberg

/-! ### 1. Theorem 1: Global Equivalence of Continuous Dilation-Invariant Quasi-Norms -/

section TheoremOne

/-- Every continuous dilation-invariant quasi-norm `N` on `QuaternionicHeisenberg n` has a
compact, nonempty unit sphere `HomogeneousGroup.unitSphere N`. -/
theorem unitSphere_isCompact_nonempty {n : ℕ} {N : QuaternionicHeisenberg n → ℝ}
    (hcont : Continuous N) (hN : IsDilationInvariantQuasiNorm n N) :
    IsCompact (HomogeneousGroup.unitSphere N) ∧ (HomogeneousGroup.unitSphere N).Nonempty := by
  have _ : HomogeneousGroup.IsQuasiNorm N :=
    isQuasiNorm_of_continuous_isDilationInvariant hcont hN
  exact ⟨HomogeneousGroup.isCompact_unitSphere N, HomogeneousGroup.unitSphere_nonempty N⟩

private theorem apply_one_eq_zero {n : ℕ} {N : QuaternionicHeisenberg n → ℝ}
    (hN : IsDilationInvariantQuasiNorm n N) : N 1 = 0 :=
  ((isDilationInvariantQuasiNorm_iff n N).mp hN).2.1.2 1 |>.mpr rfl

/-- **Sharp repair of the radial projection direction**: for any dilation-invariant quasi-norm
`N₁` and any `ν ≠ 1`, `dilation (N₁ ν)⁻¹ ν` belongs to `HomogeneousGroup.unitSphere N₁`. -/
theorem dilation_inv_mem_unitSphere {n : ℕ} {N₁ : QuaternionicHeisenberg n → ℝ}
    (hN₁ : IsDilationInvariantQuasiNorm n N₁) {ν : QuaternionicHeisenberg n} (hν : ν ≠ 1) :
    dilation (N₁ ν)⁻¹ ν ∈ HomogeneousGroup.unitSphere N₁ := by
  obtain ⟨hdil, ⟨hnn, hzero⟩, _, _⟩ := (isDilationInvariantQuasiNorm_iff n N₁).mp hN₁
  have hpos : 0 < N₁ ν := lt_of_le_of_ne (hnn ν) (Ne.symm (mt (hzero ν).mp hν))
  rw [HomogeneousGroup.mem_unitSphere_iff, hdil (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']

private theorem radial_unitSphere_factor {n : ℕ} {N₁ N₂ : QuaternionicHeisenberg n → ℝ}
    (hN₁ : IsDilationInvariantQuasiNorm n N₁) (hN₂ : IsDilationInvariantQuasiNorm n N₂)
    {ν : QuaternionicHeisenberg n} (hν : ν ≠ 1) :
    0 < N₁ ν ∧ dilation (N₁ ν)⁻¹ ν ∈ HomogeneousGroup.unitSphere N₁ ∧
      N₂ ν = N₁ ν * N₂ (dilation (N₁ ν)⁻¹ ν) := by
  obtain ⟨_, ⟨hnn₁, hzero₁⟩, _, _⟩ := (isDilationInvariantQuasiNorm_iff n N₁).mp hN₁
  obtain ⟨hdil₂, _, _, _⟩ := (isDilationInvariantQuasiNorm_iff n N₂).mp hN₂
  have hpos : 0 < N₁ ν := lt_of_le_of_ne (hnn₁ ν) (Ne.symm (mt (hzero₁ ν).mp hν))
  have hwS : dilation (N₁ ν)⁻¹ ν ∈ HomogeneousGroup.unitSphere N₁ :=
    dilation_inv_mem_unitSphere hN₁ hν
  have hν_eq : ν = dilation (N₁ ν) (dilation (N₁ ν)⁻¹ ν) := by
    rw [dilation_dilation, mul_inv_cancel₀ hpos.ne', dilation_one, MonoidHom.id_apply]
  have hN₂_eq : N₂ ν = N₁ ν * N₂ (dilation (N₁ ν)⁻¹ ν) := by
    conv_lhs => rw [hν_eq]
    exact hdil₂ hpos (dilation (N₁ ν)⁻¹ ν)
  exact ⟨hpos, hwS, hN₂_eq⟩

/-- **Sharp repair of the lower bound from unit-sphere minimization**: if `w₁` minimizes `N₂` on
`S₁ = HomogeneousGroup.unitSphere N₁`, then `N₂ w₁ * N₁ ν ≤ N₂ ν` for all `ν`. -/
theorem min_on_S1_lower_bound {n : ℕ} {N₁ N₂ : QuaternionicHeisenberg n → ℝ}
    (hN₁ : IsDilationInvariantQuasiNorm n N₁) (hN₂ : IsDilationInvariantQuasiNorm n N₂)
    {w₁ : QuaternionicHeisenberg n}
    (hw₁ : IsMinOn N₂ (HomogeneousGroup.unitSphere N₁) w₁)
    (ν : QuaternionicHeisenberg n) :
    N₂ w₁ * N₁ ν ≤ N₂ ν := by
  by_cases hν : ν = 1
  · simp [hν, apply_one_eq_zero hN₁, apply_one_eq_zero hN₂]
  · obtain ⟨hpos, hwS, hN₂_eq⟩ := radial_unitSphere_factor hN₁ hN₂ hν
    rw [hN₂_eq, mul_comm (N₂ w₁) (N₁ ν)]
    exact mul_le_mul_of_nonneg_left (hw₁ hwS) hpos.le

/-- **Sharp repair of the upper bound from unit-sphere maximization**: if `w₂` maximizes `N₂` on
`S₁ = HomogeneousGroup.unitSphere N₁` (not on `S₂`), then `N₂ ν ≤ N₂ w₂ * N₁ ν` for all `ν`. -/
theorem max_on_S1_upper_bound {n : ℕ} {N₁ N₂ : QuaternionicHeisenberg n → ℝ}
    (hN₁ : IsDilationInvariantQuasiNorm n N₁) (hN₂ : IsDilationInvariantQuasiNorm n N₂)
    {w₂ : QuaternionicHeisenberg n}
    (hw₂ : IsMaxOn N₂ (HomogeneousGroup.unitSphere N₁) w₂)
    (ν : QuaternionicHeisenberg n) :
    N₂ ν ≤ N₂ w₂ * N₁ ν := by
  by_cases hν : ν = 1
  · simp [hν, apply_one_eq_zero hN₁, apply_one_eq_zero hN₂]
  · obtain ⟨hpos, hwS, hN₂_eq⟩ := radial_unitSphere_factor hN₁ hN₂ hν
    rw [hN₂_eq, mul_comm (N₂ w₂) (N₁ ν)]
    exact mul_le_mul_of_nonneg_left (hw₂ hwS) hpos.le

/-- **Theorem 1 (Bridge proof via `HomogeneousGroup.IsQuasiNorm.equiv`)**: any two continuous
dilation-invariant quasi-norms `N₁` and `N₂` on `QuaternionicHeisenberg n` are equivalent. -/
theorem equivalence_of_continuous_dilationInvariantQuasiNorms {n : ℕ}
    {N₁ N₂ : QuaternionicHeisenberg n → ℝ}
    (hcont₁ : Continuous N₁) (hcont₂ : Continuous N₂)
    (hN₁ : IsDilationInvariantQuasiNorm n N₁)
    (hN₂ : IsDilationInvariantQuasiNorm n N₂) :
    AreEquivalent n N₁ N₂ := by
  have _ : HomogeneousGroup.IsQuasiNorm N₁ :=
    isQuasiNorm_of_continuous_isDilationInvariant hcont₁ hN₁
  have _ : HomogeneousGroup.IsQuasiNorm N₂ :=
    isQuasiNorm_of_continuous_isDilationInvariant hcont₂ hN₂
  exact areEquivalent_of_isQuasiNorm N₁ N₂

/-- **Theorem 1 (Direct unit-sphere compactness proof)**: direct formalization of the repaired
unit-sphere argument showing `AreEquivalent n N₁ N₂` by minimizing and maximizing `N₂` on
`S₁ = HomogeneousGroup.unitSphere N₁` and normalizing `ν ≠ 1` via `dilation (N₁ ν)⁻¹ ν ∈ S₁`. -/
theorem equivalence_direct_sphere_proof {n : ℕ}
    {N₁ N₂ : QuaternionicHeisenberg n → ℝ}
    (hcont₁ : Continuous N₁) (hcont₂ : Continuous N₂)
    (hN₁ : IsDilationInvariantQuasiNorm n N₁)
    (hN₂ : IsDilationInvariantQuasiNorm n N₂) :
    AreEquivalent n N₁ N₂ := by
  have _ : HomogeneousGroup.IsQuasiNorm N₁ :=
    isQuasiNorm_of_continuous_isDilationInvariant hcont₁ hN₁
  have hS₁_comp : IsCompact (HomogeneousGroup.unitSphere N₁) :=
    HomogeneousGroup.isCompact_unitSphere N₁
  have hS₁_ne : (HomogeneousGroup.unitSphere N₁).Nonempty :=
    HomogeneousGroup.unitSphere_nonempty N₁
  obtain ⟨w₁, hw₁S, hw₁_min⟩ := hS₁_comp.exists_isMinOn hS₁_ne hcont₂.continuousOn
  obtain ⟨w₂, hw₂S, hw₂_max⟩ := hS₁_comp.exists_isMaxOn hS₁_ne hcont₂.continuousOn
  obtain ⟨_, ⟨_, hzero₁⟩, _, _⟩ := (isDilationInvariantQuasiNorm_iff n N₁).mp hN₁
  obtain ⟨_, ⟨hnn₂, hzero₂⟩, _, _⟩ := (isDilationInvariantQuasiNorm_iff n N₂).mp hN₂
  have hw₁_ne : w₁ ≠ 1 := by
    intro hw1
    have h1 : N₁ w₁ = 1 := HomogeneousGroup.mem_unitSphere_iff.mp hw₁S
    rw [hw1, (hzero₁ 1).mpr rfl] at h1
    norm_num at h1
  have hm_pos : 0 < N₂ w₁ := lt_of_le_of_ne (hnn₂ w₁) (Ne.symm (mt (hzero₂ w₁).mp hw₁_ne))
  have hM_pos : 0 < N₂ w₂ := lt_of_lt_of_le hm_pos (hw₁_min hw₂S)
  refine (areEquivalent_iff n N₁ N₂).mpr ⟨N₂ w₁, N₂ w₂, hm_pos, hM_pos, fun ν ↦ ?_⟩
  exact ⟨min_on_S1_lower_bound hN₁ hN₂ hw₁_min ν, max_on_S1_upper_bound hN₁ hN₂ hw₂_max ν⟩

end TheoremOne

/-! ### 2. Pairwise Equivalences Across Examples 1, 2, 3, 5, and 6 -/

section PairwiseEquivalences

variable {n : ℕ}

/-- Explicit two-sided comparison `maxNorm p ≤ follandSteinGauge p ≤ √2 * maxNorm p`. -/
theorem equiv_maxNorm_follandSteinGauge (p : QuaternionicHeisenberg n) :
    1 * maxNorm p ≤ follandSteinGauge p ∧
      follandSteinGauge p ≤ Real.sqrt 2 * maxNorm p := by
  constructor
  · rw [one_mul, maxNorm_def]
    refine max_le ?_ ?_
    · rw [← Real.sqrt_sq (norm_nonneg p.horiz), follandSteinGauge_def]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (norm_nonneg _))
    · rw [follandSteinGauge_def]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  · have hm_nn : 0 ≤ maxNorm p := maxNorm_nonneg p
    have h1 : ‖p.horiz‖ ^ 2 ≤ maxNorm p ^ 2 := by
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [maxNorm_def]
      exact le_max_left _ _
    have h2 : ‖p.vert‖ ≤ maxNorm p ^ 2 := by
      have hrt : Real.sqrt ‖p.vert‖ ≤ maxNorm p := by
        rw [maxNorm_def]
        exact le_max_right _ _
      have hp2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt 2
      rwa [Real.sq_sqrt (norm_nonneg _)] at hp2
    rw [follandSteinGauge_def]
    calc Real.sqrt (‖p.horiz‖ ^ 2 + ‖p.vert‖)
        ≤ Real.sqrt (2 * maxNorm p ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = Real.sqrt 2 * Real.sqrt (maxNorm p ^ 2) := Real.sqrt_mul zero_le_two _
      _ = Real.sqrt 2 * maxNorm p := by rw [Real.sqrt_sq hm_nn]

/-- **Examples 1 & 5**: `koranyiNorm` and `maxNorm` satisfy `AreEquivalent`. -/
theorem areEquivalent_koranyiNorm_maxNorm :
    AreEquivalent n koranyiNorm maxNorm :=
  areEquivalent_symm areEquivalent_maxNorm_koranyiNorm

/-- **Examples 2 & 5**: `follandSteinGauge` and `maxNorm` satisfy `AreEquivalent`. -/
theorem areEquivalent_follandSteinGauge_maxNorm :
    AreEquivalent n follandSteinGauge maxNorm :=
  areEquivalent_symm ((areEquivalent_iff n maxNorm follandSteinGauge).mpr
    ⟨1, Real.sqrt 2, zero_lt_one, Real.sqrt_pos.mpr zero_lt_two,
      equiv_maxNorm_follandSteinGauge⟩)

/-- **Examples 3 & 5**: for `α > 0`, `maxNorm` and `alphaNorm α` satisfy `AreEquivalent`
with explicit constants `1` and `2 ^ (1 / α)`. -/
theorem areEquivalent_maxNorm_alphaNorm {α : ℝ} (hα : 0 < α) :
    AreEquivalent n maxNorm (alphaNorm α) :=
  (areEquivalent_iff n maxNorm (alphaNorm α)).mpr
    ⟨1, (2 : ℝ) ^ (1 / α), zero_lt_one, Real.rpow_pos_of_pos zero_lt_two _, fun p ↦
      ⟨by rw [one_mul]; exact maxNorm_le_alphaNorm hα p,
        alphaNorm_le_rpow_two_mul_maxNorm hα p⟩⟩

/-- **Examples 3 & 5**: for `α > 0`, `alphaNorm α` and `maxNorm` satisfy `AreEquivalent`. -/
theorem areEquivalent_alphaNorm_maxNorm {α : ℝ} (hα : 0 < α) :
    AreEquivalent n (alphaNorm α) maxNorm :=
  areEquivalent_symm (areEquivalent_maxNorm_alphaNorm hα)

/-- **Example 3 (family equivalence)**: for `α > 0` and `β > 0`, `alphaNorm α` and
`alphaNorm β` satisfy `AreEquivalent`. -/
theorem areEquivalent_alphaNorm_alphaNorm {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    AreEquivalent n (alphaNorm α) (alphaNorm β) :=
  areEquivalent_trans (areEquivalent_alphaNorm_maxNorm hα) (areEquivalent_maxNorm_alphaNorm hβ)

/-- **Examples 2 & 3**: for `α > 0`, `follandSteinGauge` and `alphaNorm α` satisfy
`AreEquivalent`. -/
theorem areEquivalent_follandSteinGauge_alphaNorm {α : ℝ} (hα : 0 < α) :
    AreEquivalent n follandSteinGauge (alphaNorm α) :=
  areEquivalent_trans (areEquivalent_symm areEquivalent_koranyiNorm_follandSteinGauge)
    (areEquivalent_koranyiNorm_alphaNorm hα)

/-- **Examples 1 & 6**: for `n ≥ 1` (`[NeZero n]`), `fun p ↦ subRiemannianDist 1 p` and
`koranyiNorm` satisfy `AreEquivalent`. -/
theorem areEquivalent_subRiemannianDist_koranyiNorm [NeZero n] :
    AreEquivalent n (fun p ↦ subRiemannianDist 1 p) koranyiNorm :=
  areEquivalent_symm areEquivalent_koranyiNorm_subRiemannianDist

/-- **Examples 2 & 6**: for `n ≥ 1`, `fun p ↦ subRiemannianDist 1 p` and `follandSteinGauge`
satisfy `AreEquivalent`. -/
theorem areEquivalent_subRiemannianDist_follandSteinGauge [NeZero n] :
    AreEquivalent n (fun p ↦ subRiemannianDist 1 p) follandSteinGauge :=
  areEquivalent_trans areEquivalent_subRiemannianDist_koranyiNorm
    areEquivalent_koranyiNorm_follandSteinGauge

/-- **Examples 5 & 6**: for `n ≥ 1`, `fun p ↦ subRiemannianDist 1 p` and `maxNorm` satisfy
`AreEquivalent`. -/
theorem areEquivalent_subRiemannianDist_maxNorm [NeZero n] :
    AreEquivalent n (fun p ↦ subRiemannianDist 1 p) maxNorm :=
  areEquivalent_trans areEquivalent_subRiemannianDist_koranyiNorm
    areEquivalent_koranyiNorm_maxNorm

/-- **Examples 3 & 6**: for `n ≥ 1` and `α > 0`, `fun p ↦ subRiemannianDist 1 p` and
`alphaNorm α` satisfy `AreEquivalent`. -/
theorem areEquivalent_subRiemannianDist_alphaNorm [NeZero n] {α : ℝ} (hα : 0 < α) :
    AreEquivalent n (fun p ↦ subRiemannianDist 1 p) (alphaNorm α) :=
  areEquivalent_trans areEquivalent_subRiemannianDist_koranyiNorm
    (areEquivalent_koranyiNorm_alphaNorm hα)

/-- Uniform Theorem 1 verification of pairwise equivalences across Examples 1, 2, 3, and 5 for
all `n : ℕ` and `α, β > 0`. -/
theorem pairwise_equivalence_via_theorem1 (n : ℕ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    AreEquivalent n koranyiNorm follandSteinGauge ∧
    AreEquivalent n koranyiNorm maxNorm ∧
    AreEquivalent n koranyiNorm (alphaNorm α) ∧
    AreEquivalent n follandSteinGauge maxNorm ∧
    AreEquivalent n (alphaNorm α) maxNorm ∧
    AreEquivalent n (alphaNorm α) (alphaNorm β) ∧
    AreEquivalent n follandSteinGauge (alphaNorm α) := by
  have hk_cont : Continuous (koranyiNorm : QuaternionicHeisenberg n → ℝ) :=
    QuaternionicHeisenberg.instIsQuasiNormKoranyiNorm.continuous_norm
  have hfs_cont : Continuous (follandSteinGauge : QuaternionicHeisenberg n → ℝ) :=
    continuous_follandSteinGauge
  have hmax_cont : Continuous (maxNorm : QuaternionicHeisenberg n → ℝ) :=
    continuous_maxNorm
  have hα_cont : Continuous (alphaNorm (n := n) α) := continuous_alphaNorm hα
  have hβ_cont : Continuous (alphaNorm (n := n) β) := continuous_alphaNorm hβ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact equivalence_of_continuous_dilationInvariantQuasiNorms hk_cont hfs_cont
      isDilationInvariant_koranyiNorm isDilationInvariant_follandSteinGauge
  · exact equivalence_of_continuous_dilationInvariantQuasiNorms hk_cont hmax_cont
      isDilationInvariant_koranyiNorm isDilationInvariant_maxNorm
  · exact equivalence_of_continuous_dilationInvariantQuasiNorms hk_cont hα_cont
      isDilationInvariant_koranyiNorm (isDilationInvariant_alphaNorm hα)
  · exact equivalence_of_continuous_dilationInvariantQuasiNorms hfs_cont hmax_cont
      isDilationInvariant_follandSteinGauge isDilationInvariant_maxNorm
  · exact equivalence_of_continuous_dilationInvariantQuasiNorms hα_cont hmax_cont
      (isDilationInvariant_alphaNorm hα) isDilationInvariant_maxNorm
  · exact equivalence_of_continuous_dilationInvariantQuasiNorms hα_cont hβ_cont
      (isDilationInvariant_alphaNorm hα) (isDilationInvariant_alphaNorm hβ)
  · exact equivalence_of_continuous_dilationInvariantQuasiNorms hfs_cont hα_cont
      isDilationInvariant_follandSteinGauge (isDilationInvariant_alphaNorm hα)

/-- Uniform Theorem 1 verification of equivalence between `fun p ↦ subRiemannianDist 1 p`
(Example 6) and Examples 1, 2, 3, and 5 for `[NeZero n]` and `α > 0`. -/
theorem subRiemannianDist_equivalence_via_theorem1 (n : ℕ) [NeZero n]
    {α : ℝ} (hα : 0 < α) :
    AreEquivalent n (fun p ↦ subRiemannianDist 1 p) koranyiNorm ∧
    AreEquivalent n (fun p ↦ subRiemannianDist 1 p) follandSteinGauge ∧
    AreEquivalent n (fun p ↦ subRiemannianDist 1 p) maxNorm ∧
    AreEquivalent n (fun p ↦ subRiemannianDist 1 p) (alphaNorm α) := by
  have hcc_cont : Continuous (fun p : QuaternionicHeisenberg n ↦ subRiemannianDist 1 p) :=
    lipschitzWith_subRiemannianDist_one.continuous
  have hk_cont : Continuous (koranyiNorm : QuaternionicHeisenberg n → ℝ) :=
    QuaternionicHeisenberg.instIsQuasiNormKoranyiNorm.continuous_norm
  have hfs_cont : Continuous (follandSteinGauge : QuaternionicHeisenberg n → ℝ) :=
    continuous_follandSteinGauge
  have hmax_cont : Continuous (maxNorm : QuaternionicHeisenberg n → ℝ) :=
    continuous_maxNorm
  have hα_cont : Continuous (alphaNorm (n := n) α) := continuous_alphaNorm hα
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact equivalence_of_continuous_dilationInvariantQuasiNorms hcc_cont hk_cont
      isDilationInvariant_subRiemannianDist isDilationInvariant_koranyiNorm
  · exact equivalence_of_continuous_dilationInvariantQuasiNorms hcc_cont hfs_cont
      isDilationInvariant_subRiemannianDist isDilationInvariant_follandSteinGauge
  · exact equivalence_of_continuous_dilationInvariantQuasiNorms hcc_cont hmax_cont
      isDilationInvariant_subRiemannianDist isDilationInvariant_maxNorm
  · exact equivalence_of_continuous_dilationInvariantQuasiNorms hcc_cont hα_cont
      isDilationInvariant_subRiemannianDist (isDilationInvariant_alphaNorm hα)

end PairwiseEquivalences

/-! ### 3. Theorem 2: Euclidean Properties and Non-Homogeneity of the Box Norm -/

section TheoremTwo

/-- **Theorem 2 (Part I — Euclidean norm properties)**: `boxNorm` is nonnegative, vanishes
precisely at `1`, and satisfies the vector-space triangle inequality and scalar homogeneity on
`QuaternionicHeisenberg n` viewed as `ℍⁿ × ℝ³`. -/
theorem boxNorm_euclidean_properties (n : ℕ) :
    (∀ p : QuaternionicHeisenberg n, 0 ≤ boxNorm p) ∧
    (∀ p : QuaternionicHeisenberg n, boxNorm p = 0 ↔ p = 1) ∧
    (∀ p q : QuaternionicHeisenberg n,
      boxNorm ⟨p.horiz + q.horiz, p.vert + q.vert⟩ ≤ boxNorm p + boxNorm q) ∧
    (∀ (r : ℝ) (p : QuaternionicHeisenberg n),
      boxNorm ⟨r • p.horiz, r • p.vert⟩ = |r| * boxNorm p) :=
  ⟨boxNorm_nonneg, fun _ ↦ boxNorm_eq_zero_iff, boxNorm_add_le, boxNorm_smul⟩

/-- **Theorem 2 (Part II — Exact parabolic dilation formula)**: for `0 ≤ ρ`,
`boxNorm (dilation ρ p) = ρ * √(‖p.horiz‖ ^ 2 + ρ ^ 2 * ‖p.vert‖ ^ 2)`. -/
theorem boxNorm_dilation_exact {n : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (p : QuaternionicHeisenberg n) :
    boxNorm (dilation ρ p) = ρ * Real.sqrt (‖p.horiz‖ ^ 2 + ρ ^ 2 * ‖p.vert‖ ^ 2) := by
  rw [boxNorm_dilation, abs_of_nonneg hρ]

/-- **Theorem 2 (Sharp non-homogeneity criterion)**: whenever `0 < ρ`, `ρ ≠ 1`, and
`p.vert ≠ 0`, `boxNorm (dilation ρ p) ≠ ρ * boxNorm p`. -/
theorem boxNorm_dilation_ne_of_vert_ne_zero {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≠ 1)
    {p : QuaternionicHeisenberg n} (hpv : p.vert ≠ 0) :
    boxNorm (dilation ρ p) ≠ ρ * boxNorm p := by
  intro heq
  rw [boxNorm_dilation_exact hρ.le p, boxNorm_def] at heq
  have hsqrt : Real.sqrt (‖p.horiz‖ ^ 2 + ρ ^ 2 * ‖p.vert‖ ^ 2) =
      Real.sqrt (‖p.horiz‖ ^ 2 + ‖p.vert‖ ^ 2) :=
    mul_left_cancel₀ hρ.ne' heq
  have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hsqrt
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
  have hvert_pos : 0 < ‖p.vert‖ := norm_pos_iff.mpr hpv
  have hfac : (ρ ^ 2 - 1) * ‖p.vert‖ ^ 2 = 0 := by linarith
  have hρsq : ρ ^ 2 = 1 := by
    rcases mul_eq_zero.mp hfac with h | h
    · linarith
    · exfalso; exact (pow_pos hvert_pos 2).ne' h
  have hprod : (ρ - 1) * (ρ + 1) = 0 := by linarith
  rcases mul_eq_zero.mp hprod with h | h
  · exact hρ1 (sub_eq_zero.mp h)
  · linarith

/-- **Theorem 2 (Exact characterization of `boxNorm` scaling equality)**: for `0 < ρ`,
`boxNorm (dilation ρ p) = ρ * boxNorm p` holds if and only if `ρ = 1` or `p.vert = 0`. -/
theorem boxNorm_dilation_eq_iff {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (p : QuaternionicHeisenberg n) :
    boxNorm (dilation ρ p) = ρ * boxNorm p ↔ ρ = 1 ∨ p.vert = 0 := by
  constructor
  · intro heq
    by_contra hnot
    rw [not_or] at hnot
    exact boxNorm_dilation_ne_of_vert_ne_zero hρ hnot.1 hnot.2 heq
  · rintro (rfl | hpv)
    · simp [dilation_one]
    · rw [boxNorm_dilation_exact hρ.le p, boxNorm_def, hpv, norm_zero]
      simp

/-- **Theorem 2 (Failure of parabolic dilation homogeneity)**: `boxNorm` fails degree-`1`
homogeneity under parabolic dilations `dilation ρ` (`ρ > 0`). -/
theorem boxNorm_not_homogeneous (n : ℕ) :
    ¬ (∀ (ρ : ℝ), 0 < ρ → ∀ p : QuaternionicHeisenberg n,
      boxNorm (dilation ρ p) = ρ * boxNorm p) := by
  intro h
  let p : QuaternionicHeisenberg n := ⟨0, WithLp.toLp 2 ![0, 0, 1]⟩
  have hpv : p.vert ≠ 0 := by
    intro hp0
    have h2 := congrFun (congrArg WithLp.ofLp hp0) 2
    simp [p] at h2
  exact boxNorm_dilation_ne_of_vert_ne_zero (by norm_num : (0 : ℝ) < 2) (by norm_num) hpv
    (h 2 (by norm_num) p)

/-- **Theorem 2 (Corollary)**: `boxNorm` is not a dilation-invariant quasi-norm on
`QuaternionicHeisenberg n`. -/
theorem boxNorm_not_dilationInvariantQuasiNorm (n : ℕ) :
    ¬ IsDilationInvariantQuasiNorm n boxNorm :=
  not_isDilationInvariant_boxNorm

/-- **Theorem 2 (Corollary)**: `boxNorm` is not equivalent to `koranyiNorm` on
`QuaternionicHeisenberg n`. -/
theorem boxNorm_not_equivalent_koranyiNorm (n : ℕ) :
    ¬ AreEquivalent n boxNorm koranyiNorm :=
  not_areEquivalent_boxNorm_koranyiNorm

/-- **Theorem 2 (General non-equivalence)**: `boxNorm` is not equivalent to any continuous
dilation-invariant quasi-norm on `QuaternionicHeisenberg n`. -/
theorem boxNorm_not_equivalent_of_continuous_dilationInvariant {n : ℕ}
    {N : QuaternionicHeisenberg n → ℝ} (hcont : Continuous N)
    (hN : IsDilationInvariantQuasiNorm n N) :
    ¬ AreEquivalent n boxNorm N := by
  intro h
  have hNk := equivalence_of_continuous_dilationInvariantQuasiNorms
    hcont QuaternionicHeisenberg.instIsQuasiNormKoranyiNorm.continuous_norm
    hN isDilationInvariant_koranyiNorm
  exact boxNorm_not_equivalent_koranyiNorm n (areEquivalent_trans h hNk)

end TheoremTwo

/-! ### 4. Verified Section 2 Theorem 1 Proof Errata -/

section TheoremOneErrata

/-- Explicit `koranyiNorm` witness for the line 193 radial normalization erratum: taking
`ν = ⟨0, ![0, 0, 4]⟩` gives `koranyiNorm ν = 2`, `koranyiNorm (dilation 2 ν) = 4 ≠ 1`, while
`koranyiNorm (dilation 2⁻¹ ν) = 1`. -/
theorem exists_koranyiNorm_dilation_not_mem_unitSphere (n : ℕ) :
    ∃ ν : QuaternionicHeisenberg n, ν ≠ 1 ∧ koranyiNorm ν = 2 ∧
      koranyiNorm (dilation (koranyiNorm ν) ν) = 4 ∧
      dilation (koranyiNorm ν) ν ∉ HomogeneousGroup.unitSphere koranyiNorm ∧
      koranyiNorm (dilation (koranyiNorm ν)⁻¹ ν) = 1 ∧
      dilation (koranyiNorm ν)⁻¹ ν ∈ HomogeneousGroup.unitSphere koranyiNorm := by
  let ν : QuaternionicHeisenberg n := ⟨0, WithLp.toLp 2 ![0, 0, 4]⟩
  have hvert : ‖ν.vert‖ = 4 := by
    rw [← Real.sqrt_sq (norm_nonneg ν.vert), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [ν]
  have hν_norm : koranyiNorm ν = 2 := by
    rw [koranyiNorm_def, show ν.horiz = 0 from rfl, norm_zero, hvert]
    rw [zero_pow (by norm_num), zero_add,
      show (4 : ℝ) ^ 2 = 16 by norm_num,
      show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hν_ne : ν ≠ 1 := by
    intro h1
    rw [h1, koranyiNorm_one] at hν_norm
    norm_num at hν_norm
  have hdil_bad : koranyiNorm (dilation (koranyiNorm ν) ν) = 4 := by
    rw [hν_norm, koranyiNorm_dilation, abs_of_pos (by norm_num : (0 : ℝ) < 2), hν_norm]
    norm_num
  have hdil_good : koranyiNorm (dilation (koranyiNorm ν)⁻¹ ν) = 1 := by
    rw [hν_norm, koranyiNorm_dilation, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), hν_norm]
    norm_num
  refine ⟨ν, hν_ne, hν_norm, hdil_bad, ?_, hdil_good, hdil_good⟩
  rw [HomogeneousGroup.mem_unitSphere_iff, hdil_bad]
  norm_num

/-- **Verified Section 2 proof erratum (line 193, `δ_ρ` vs. `δ_{ρ⁻¹}`)**: for every `n : ℕ`,
`dilation (N₁ ν) ν` does not generally lie on `HomogeneousGroup.unitSphere N₁` (contrast
`dilation_inv_mem_unitSphere`). -/
theorem not_dilation_mem_unitSphere (n : ℕ) :
    ¬ (∀ (N₁ : QuaternionicHeisenberg n → ℝ),
      Continuous N₁ → IsDilationInvariantQuasiNorm n N₁ →
      ∀ ν : QuaternionicHeisenberg n, ν ≠ 1 →
        dilation (N₁ ν) ν ∈ HomogeneousGroup.unitSphere N₁) := by
  intro h
  obtain ⟨ν, hν_ne, _, _, hnot, _, _⟩ := exists_koranyiNorm_dilation_not_mem_unitSphere n
  exact hnot (h koranyiNorm QuaternionicHeisenberg.instIsQuasiNormKoranyiNorm.continuous_norm
    isDilationInvariant_koranyiNorm ν hν_ne)

/-- **Verified Section 2 proof erratum (line 193, `N₂ (dilation (N₁ ν) ν) = N₂ ν`)**: for every
`n : ℕ`, `N₂ (dilation (N₁ ν) ν)` equals `N₁ ν * N₂ ν` rather than `N₂ ν` when `N₁ ν ≠ 1`. -/
theorem not_dilation_norm_eq_self (n : ℕ) :
    ¬ (∀ (N₁ N₂ : QuaternionicHeisenberg n → ℝ),
      Continuous N₁ → Continuous N₂ →
      IsDilationInvariantQuasiNorm n N₁ → IsDilationInvariantQuasiNorm n N₂ →
      ∀ ν : QuaternionicHeisenberg n, ν ≠ 1 → N₂ (dilation (N₁ ν) ν) = N₂ ν) := by
  intro h
  obtain ⟨ν, hν_ne, hν_norm, hbad, _, _, _⟩ := exists_koranyiNorm_dilation_not_mem_unitSphere n
  have hcont : Continuous (koranyiNorm : QuaternionicHeisenberg n → ℝ) :=
    QuaternionicHeisenberg.instIsQuasiNormKoranyiNorm.continuous_norm
  have heq := h koranyiNorm koranyiNorm hcont hcont
    isDilationInvariant_koranyiNorm isDilationInvariant_koranyiNorm ν hν_ne
  linarith

/-- Scaling any dilation-invariant quasi-norm `N` by a positive constant `c > 0` yields another
dilation-invariant quasi-norm `c • N`. -/
theorem isDilationInvariantQuasiNorm_smul {n : ℕ} {c : ℝ} (hc : 0 < c)
    {N : QuaternionicHeisenberg n → ℝ} (hN : IsDilationInvariantQuasiNorm n N) :
    IsDilationInvariantQuasiNorm n (c • N) := by
  obtain ⟨hdil, ⟨hnn, hzero⟩, hinv, ⟨K, hK, htri⟩⟩ :=
    (isDilationInvariantQuasiNorm_iff n N).mp hN
  refine (isDilationInvariantQuasiNorm_iff n (c • N)).mpr ⟨?_, ⟨?_, ?_⟩, ?_, ⟨K, hK, ?_⟩⟩
  · intro ρ hρ ν
    simp only [Pi.smul_apply, smul_eq_mul, hdil hρ ν]
    ring
  · intro ν
    exact mul_nonneg hc.le (hnn ν)
  · intro ν
    simp only [Pi.smul_apply, smul_eq_mul, mul_eq_zero, hc.ne', false_or, hzero ν]
  · intro ν
    simp only [Pi.smul_apply, smul_eq_mul, hinv ν]
  · intro ν₁ ν₂
    simp only [Pi.smul_apply, smul_eq_mul]
    calc c * N (ν₁ * ν₂)
        ≤ c * (K * (N ν₁ + N ν₂)) := mul_le_mul_of_nonneg_left (htri ν₁ ν₂) hc.le
      _ = K * (c * N ν₁ + c * N ν₂) := by ring

/-- Explicit counterexample for the line 193 `max_{S₂} N₂` erratum: for `N₁ = koranyiNorm` and
`N₂ = (2 : ℝ) • koranyiNorm`, `S₂ = unitSphere N₂` is nonempty, every `w₂ ∈ S₂` maximizes `N₂`
on `S₂` with `N₂ w₂ = 1`, yet `N₂ ν ≤ 1 * N₁ ν` fails for every `ν ≠ 1`. -/
theorem two_mul_koranyiNorm_S2_counterexample (n : ℕ) :
    let N₁ : QuaternionicHeisenberg n → ℝ := koranyiNorm
    let N₂ : QuaternionicHeisenberg n → ℝ := (2 : ℝ) • koranyiNorm
    Continuous N₁ ∧ Continuous N₂ ∧
      IsDilationInvariantQuasiNorm n N₁ ∧ IsDilationInvariantQuasiNorm n N₂ ∧
      (HomogeneousGroup.unitSphere N₂).Nonempty ∧
      (∀ w₂ ∈ HomogeneousGroup.unitSphere N₂,
        IsMaxOn N₂ (HomogeneousGroup.unitSphere N₂) w₂ ∧ N₂ w₂ = 1) ∧
      (∀ ν : QuaternionicHeisenberg n, ν ≠ 1 → ¬ (N₂ ν ≤ 1 * N₁ ν)) := by
  let N₁ : QuaternionicHeisenberg n → ℝ := koranyiNorm
  let N₂ : QuaternionicHeisenberg n → ℝ := (2 : ℝ) • koranyiNorm
  have hcont₁ : Continuous N₁ := QuaternionicHeisenberg.instIsQuasiNormKoranyiNorm.continuous_norm
  have hcont₂ : Continuous N₂ := continuous_const.mul hcont₁
  have hN₁ : IsDilationInvariantQuasiNorm n N₁ := isDilationInvariant_koranyiNorm
  have hN₂ : IsDilationInvariantQuasiNorm n N₂ :=
    isDilationInvariantQuasiNorm_smul (by norm_num : (0 : ℝ) < 2) hN₁
  have hne₂ : (HomogeneousGroup.unitSphere N₂).Nonempty :=
    (unitSphere_isCompact_nonempty hcont₂ hN₂).2
  refine ⟨hcont₁, hcont₂, hN₁, hN₂, hne₂, ?_, ?_⟩
  · intro w₂ hw₂
    have hw₂_eq : N₂ w₂ = 1 := HomogeneousGroup.mem_unitSphere_iff.mp hw₂
    refine ⟨fun w hw ↦ ?_, hw₂_eq⟩
    have hw_eq : N₂ w = 1 := HomogeneousGroup.mem_unitSphere_iff.mp hw
    change N₂ w ≤ N₂ w₂
    rw [hw_eq, hw₂_eq]
  · intro ν hν hle
    have hpos : 0 < koranyiNorm ν :=
      lt_of_le_of_ne (koranyiNorm_nonneg ν) (Ne.symm (mt koranyiNorm_eq_zero_iff.mp hν))
    change 2 * koranyiNorm ν ≤ 1 * koranyiNorm ν at hle
    linarith

/-- **Verified Section 2 proof erratum (line 193, taking `M = max_{S₂} N₂ = 1` instead of
`max_{S₁} N₂`)**: for every `n : ℕ`, maximizing `N₂` on `S₂ = unitSphere N₂` yields `M = 1`, which
fails to bound `N₂ ν ≤ M * N₁ ν` (contrast `max_on_S1_upper_bound`). -/
theorem not_max_on_S2_upper_bound (n : ℕ) :
    ¬ (∀ (N₁ N₂ : QuaternionicHeisenberg n → ℝ),
      Continuous N₁ → Continuous N₂ →
      IsDilationInvariantQuasiNorm n N₁ → IsDilationInvariantQuasiNorm n N₂ →
      ∀ w₂ ∈ HomogeneousGroup.unitSphere N₂,
        IsMaxOn N₂ (HomogeneousGroup.unitSphere N₂) w₂ →
        ∀ ν : QuaternionicHeisenberg n, ν ≠ 1 → N₂ ν ≤ N₂ w₂ * N₁ ν) := by
  intro h
  obtain ⟨hcont₁, hcont₂, hN₁, hN₂, ⟨w₂, hw₂⟩, hmax, hfail⟩ :=
    two_mul_koranyiNorm_S2_counterexample n
  obtain ⟨hw₂_max, hw₂_eq⟩ := hmax w₂ hw₂
  let ν : QuaternionicHeisenberg n := ⟨0, WithLp.toLp 2 ![0, 0, 1]⟩
  have hν_ne : ν ≠ 1 := by
    intro h1
    have h2 := congrFun (congrArg WithLp.ofLp (congrArg QuaternionicHeisenberg.vert h1)) 2
    simp [ν] at h2
  have hbound := h koranyiNorm ((2 : ℝ) • koranyiNorm)
    hcont₁ hcont₂ hN₁ hN₂ w₂ hw₂ hw₂_max ν hν_ne
  rw [hw₂_eq] at hbound
  exact hfail ν hν_ne hbound

end TheoremOneErrata

end Papers.arxiv_2509_06961
