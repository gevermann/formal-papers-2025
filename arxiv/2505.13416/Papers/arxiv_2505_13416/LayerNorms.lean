module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artem Riabinin, Egor Shulgin, Kaja
   Gruntkowska, Peter Richtárik, "Gluon: Making Muon & Scion Great Again! (Bridging Theory and
   Practice of LMO-based Optimizers for LLMs)", arXiv:2505.13416 (v1),
   https://arxiv.org/abs/2505.13416. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.SubmultiplicativeRay
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Layer Norms, Dual Norms, and Product Max-Norm Duality

This module develops the finite-dimensional non-Euclidean norm and dual-norm geometry underlying
`Gluon` (`arXiv:2505.13416v1`):

1. **Dual norms on finite-dimensional inner product spaces**: for a definite seminorm
   `N : Seminorm ℝ E` alongside a fixed inner product `⟪·, ·⟫_ℝ`, `dualNorm N y` models
   `‖y‖_⋆ = sup_{N z ≤ 1} ⟪y, z⟫_ℝ`, together with attainment, generalized Cauchy–Schwarz,
   continuity, measurability, Euclidean specialization, and sharp norm-equivalence ratios
   `dualNormEquivRatio`.
2. **Product max-norm and dual sum-norm**: `layerMaxSeminorm` on `PiLp 2 S` (`eq:max_norm`) and
   its dual-norm identity `dualNorm (layerMaxSeminorm N) Y = ∑ i, dualNorm (N i) (Y i)`.

## Main declarations

* `Papers.arxiv_2505_13416.seminormBall`: closed `N`-norm ball `{z : E | N (z - x) ≤ t}`.
* `Papers.arxiv_2505_13416.dualNorm`: dual norm `sup_{N z ≤ 1} ⟪y, z⟫_ℝ` associated with a
  layer norm `N` (`arXiv:2505.13416v1`, Assumption 1).
* `Papers.arxiv_2505_13416.dualNormEquivRatio`: sharp finite-dimensional norm-equivalence
  factor between `dualNorm N` and the Euclidean norm on `E`.
* `Papers.arxiv_2505_13416.layerMaxSeminorm`,
  `Papers.arxiv_2505_13416.dualNorm_layerMaxSeminorm`: product max-norm (`eq:max_norm`) and
  its dual sum-norm.

## Source correspondence

* `arxiv.tex` (`arXiv:2505.13416v1`):
  - Lines 121–126: product space `PiLp 2 S` and arbitrary layer norms `N i`.
  - Line 194: dual norm definition `dualNorm`.
  - Lines 333–334: finite-dimensional norm equivalence `dualNormEquivRatio`.
  - Lines 580–588: `layerMaxSeminorm` and `dualNorm_layerMaxSeminorm`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_13416

open Set
open scoped InnerProductSpace NNReal

section DualNormBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Closed norm ball `{z : E | N (z - x) ≤ t}` of radius `t` centered at `x` with respect to
seminorm `N`. -/
def seminormBall (N : Seminorm ℝ E) (x : E) (t : ℝ) : Set E :=
  {z : E | N (z - x) ≤ t}

lemma seminormBall_def (N : Seminorm ℝ E) (x : E) (t : ℝ) :
    seminormBall N x t = {z : E | N (z - x) ≤ t} := by
  rfl

@[simp, grind =]
lemma mem_seminormBall_iff {N : Seminorm ℝ E} {x z : E} {t : ℝ} :
    z ∈ seminormBall N x t ↔ N (z - x) ≤ t := by
  rfl

lemma mem_seminormBall_zero_iff {N : Seminorm ℝ E} {z : E} {t : ℝ} :
    z ∈ seminormBall N 0 t ↔ N z ≤ t := by
  simp [seminormBall]

lemma center_mem_seminormBall (N : Seminorm ℝ E) (x : E) {t : ℝ} (ht : 0 ≤ t) :
    x ∈ seminormBall N x t := by
  simp [ht]

lemma convex_seminormBall (N : Seminorm ℝ E) (x : E) (t : ℝ) :
    Convex ℝ (seminormBall N x t) := by
  intro u hu v hv a b ha hb hab
  rw [mem_seminormBall_iff] at hu hv ⊢
  have hsub : a • u + b • v - x = a • (u - x) + b • (v - x) := by
    rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]
  rw [hsub]
  calc
    N (a • (u - x) + b • (v - x)) ≤ N (a • (u - x)) + N (b • (v - x)) := map_add_le_add N _ _
    _ = |a| * N (u - x) + |b| * N (v - x) := by simp [map_smul_eq_mul]
    _ = a * N (u - x) + b * N (v - x) := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * t + b * t := add_le_add (mul_le_mul_of_nonneg_left hu ha)
      (mul_le_mul_of_nonneg_left hv hb)
    _ = (a + b) * t := (add_mul a b t).symm
    _ = t := by rw [hab, one_mul]

/-- Dual norm `‖y‖_⋆ = sup_{N z ≤ 1} ⟪y, z⟫_ℝ` associated with a seminorm `N` and inner product
`⟪·, ·⟫_ℝ` (`arXiv:2505.13416v1`, Assumption 1). -/
noncomputable def dualNorm (N : Seminorm ℝ E) (y : E) : ℝ :=
  sSup ((fun z : E ↦ ⟪y, z⟫_ℝ) '' seminormBall N 0 1)

lemma dualNorm_def (N : Seminorm ℝ E) (y : E) :
    dualNorm N y = sSup ((fun z : E ↦ ⟪y, z⟫_ℝ) '' seminormBall N 0 1) := by
  rfl

@[simp]
theorem dualNorm_zero (N : Seminorm ℝ E) : dualNorm N (0 : E) = 0 := by
  have himg : ((fun z : E ↦ ⟪(0 : E), z⟫_ℝ) '' seminormBall N 0 1) = {0} := by
    ext r
    simp only [mem_image, inner_zero_left, mem_singleton_iff]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun hr ↦ ⟨0, center_mem_seminormBall N 0 zero_le_one, hr.symm⟩⟩
  rw [dualNorm_def, himg, csSup_singleton]

@[simp]
theorem dualNorm_neg {N : Seminorm ℝ E} (y : E) : dualNorm N (-y) = dualNorm N y := by
  rw [dualNorm_def, dualNorm_def]
  congr 1
  ext r
  simp only [mem_image, mem_seminormBall_zero_iff, inner_neg_left]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨-z, by rwa [map_neg_eq_map], by simp⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨-z, by rwa [map_neg_eq_map], by simp⟩

/-- Optimal constant `sup_{‖z‖ ≤ 1} N z` bounding `N` on the Euclidean unit ball. -/
noncomputable def primalSupOnEuclidUnit (N : Seminorm ℝ E) : ℝ :=
  sSup (N '' Metric.closedBall (0 : E) 1)

/-- Optimal constant `sup_{N z ≤ 1} ‖z‖` bounding the Euclidean norm on the `N`-unit ball. -/
noncomputable def euclidSupOnPrimalUnit (N : Seminorm ℝ E) : ℝ :=
  sSup ((fun z : E ↦ ‖z‖) '' seminormBall N 0 1)

/-- Sharp finite-dimensional norm-equivalence product
`κ_N = (sup_{‖z‖ ≤ 1} N z) * (sup_{N z ≤ 1} ‖z‖)` controlling both directions between
`dualNorm N` and the Euclidean norm `‖·‖`. -/
noncomputable def dualNormEquivRatio (N : Seminorm ℝ E) : ℝ :=
  primalSupOnEuclidUnit N * euclidSupOnPrimalUnit N

lemma primalSupOnEuclidUnit_def (N : Seminorm ℝ E) :
    primalSupOnEuclidUnit N = sSup (N '' Metric.closedBall (0 : E) 1) := by
  rfl

lemma euclidSupOnPrimalUnit_def (N : Seminorm ℝ E) :
    euclidSupOnPrimalUnit N = sSup ((fun z : E ↦ ‖z‖) '' seminormBall N 0 1) := by
  rfl

lemma dualNormEquivRatio_def (N : Seminorm ℝ E) :
    dualNormEquivRatio N = primalSupOnEuclidUnit N * euclidSupOnPrimalUnit N := by
  rfl

theorem primalSupOnEuclidUnit_normSeminorm_le_one :
    primalSupOnEuclidUnit (normSeminorm ℝ E) ≤ 1 := by
  refine csSup_le ⟨0, 0, Metric.mem_closedBall_self zero_le_one, by simp⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  simpa [Metric.mem_closedBall, dist_zero_right] using hz

theorem euclidSupOnPrimalUnit_normSeminorm_le_one :
    euclidSupOnPrimalUnit (normSeminorm ℝ E) ≤ 1 := by
  refine csSup_le ⟨0, 0, center_mem_seminormBall _ 0 zero_le_one, by simp⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  simpa [mem_seminormBall_zero_iff] using hz

end DualNormBasic

section DualNormFiniteDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every definite seminorm on a finite-dimensional real inner product space is continuous. -/
theorem continuous_of_isDefinite {N : Seminorm ℝ E} (hN : N.IsDefinite) : Continuous N := by
  obtain ⟨_, C, _, hC, hle⟩ :=
    Seminorm.exists_pos_le_le (Seminorm.isDefinite_normSeminorm ℝ E) hN
  refine (LipschitzWith.of_dist_le_mul (K := C.toNNReal) fun x y ↦ ?_).continuous
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal C hC.le]
  have habs : |N x - N y| ≤ N (x - y) := by
    refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
    · have h1 := map_add_le_add N (x - y) y
      rw [sub_add_cancel] at h1; linarith
    · have h2 := map_add_le_add N (y - x) x
      rw [sub_add_cancel, ← neg_sub x y, map_neg_eq_map] at h2; linarith
  exact habs.trans ((hle (x - y)).2.trans_eq (by simp))

/-- Closed `N`-balls of a definite seminorm on a finite-dimensional space are compact. -/
theorem isCompact_seminormBall {N : Seminorm ℝ E} (hN : N.IsDefinite) (x : E) (t : ℝ) :
    IsCompact (seminormBall N x t) := by
  obtain ⟨c, _, hc, _, hle⟩ :=
    Seminorm.exists_pos_le_le (Seminorm.isDefinite_normSeminorm ℝ E) hN
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact isClosed_le ((continuous_of_isDefinite hN).comp (continuous_id.sub continuous_const))
      continuous_const
  · refine isBounded_iff_forall_norm_le.mpr ⟨‖x‖ + max 0 t / c, fun z hz ↦ ?_⟩
    have hcz : c * ‖z - x‖ ≤ max 0 t :=
      ((hle (z - x)).1.trans_eq (by simp)).trans (hz.trans (le_max_right 0 t))
    have hnorm : ‖z - x‖ ≤ max 0 t / c := (le_div_iff₀ hc).mpr (by linarith)
    calc
      ‖z‖ = ‖x + (z - x)‖ := by abel_nf
      _ ≤ ‖x‖ + ‖z - x‖ := norm_add_le _ _
      _ ≤ ‖x‖ + max 0 t / c := by linarith

private lemma bddAbove_inner_image_seminormBall {N : Seminorm ℝ E} (hN : N.IsDefinite) (y : E) :
    BddAbove ((fun z : E ↦ ⟪y, z⟫_ℝ) '' seminormBall N 0 1) :=
  ((isCompact_seminormBall hN 0 1).image (continuous_const.inner continuous_id)).bddAbove

/-- Attainment of the dual norm on the unit `N`-ball. -/
theorem exists_mem_unitBall_inner_eq_dualNorm {N : Seminorm ℝ E} (hN : N.IsDefinite) (y : E) :
    ∃ z ∈ seminormBall N 0 1, ⟪y, z⟫_ℝ = dualNorm N y := by
  have hcomp : IsCompact (((fun z : E ↦ ⟪y, z⟫_ℝ) '' seminormBall N 0 1)) :=
    (isCompact_seminormBall hN 0 1).image (continuous_const.inner continuous_id)
  have hne : (((fun z : E ↦ ⟪y, z⟫_ℝ) '' seminormBall N 0 1)).Nonempty :=
    ⟨⟪y, 0⟫_ℝ, 0, center_mem_seminormBall N 0 zero_le_one, rfl⟩
  exact hcomp.sSup_mem hne

/-- Symmetrized attainment `⟪y, u⟫_ℝ = -dualNorm N y` on the unit `N`-ball. -/
theorem exists_mem_unitBall_inner_eq_neg_dualNorm {N : Seminorm ℝ E} (hN : N.IsDefinite) (y : E) :
    ∃ u ∈ seminormBall N 0 1, ⟪y, u⟫_ℝ = -dualNorm N y := by
  obtain ⟨z, hz, hzy⟩ := exists_mem_unitBall_inner_eq_dualNorm hN y
  refine ⟨-z, ?_, ?_⟩
  · rw [mem_seminormBall_zero_iff] at hz ⊢
    rwa [map_neg_eq_map]
  · rw [inner_neg_right, hzy]

theorem inner_le_dualNorm_of_mem_unitBall {N : Seminorm ℝ E} (hN : N.IsDefinite) (y : E)
    {z : E} (hz : z ∈ seminormBall N 0 1) : ⟪y, z⟫_ℝ ≤ dualNorm N y :=
  le_csSup (bddAbove_inner_image_seminormBall hN y) ⟨z, hz, rfl⟩

theorem dualNorm_nonneg (N : Seminorm ℝ E) (hN : N.IsDefinite) (y : E) :
    0 ≤ dualNorm N y := by
  have h0 : (0 : E) ∈ seminormBall N 0 1 := center_mem_seminormBall N 0 zero_le_one
  simpa using inner_le_dualNorm_of_mem_unitBall hN y h0

/-- Generalized Cauchy–Schwarz inequality `⟪y, z⟫_ℝ ≤ dualNorm N y * N z`. -/
theorem inner_le_dualNorm_mul {N : Seminorm ℝ E} (hN : N.IsDefinite) (y z : E) :
    ⟪y, z⟫_ℝ ≤ dualNorm N y * N z := by
  by_cases hz : z = 0
  · subst hz; simp
  · have hpos : 0 < N z := hN.pos_of_ne_zero hz
    have hmem : (N z)⁻¹ • z ∈ seminormBall N 0 1 := by
      rw [mem_seminormBall_zero_iff, map_smul_eq_mul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
    have hle := inner_le_dualNorm_of_mem_unitBall hN y hmem
    rw [inner_smul_right] at hle
    exact (div_le_iff₀ hpos).mp (by simpa [div_eq_inv_mul] using hle)

/-- Absolute generalized Cauchy–Schwarz inequality `|⟪y, z⟫_ℝ| ≤ dualNorm N y * N z`. -/
theorem abs_inner_le_dualNorm_mul {N : Seminorm ℝ E} (hN : N.IsDefinite) (y z : E) :
    |⟪y, z⟫_ℝ| ≤ dualNorm N y * N z := by
  refine abs_le.mpr ⟨?_, inner_le_dualNorm_mul hN y z⟩
  have h := inner_le_dualNorm_mul hN (-y) z
  rw [inner_neg_left, dualNorm_neg] at h
  linarith

theorem dualNorm_le_iff {N : Seminorm ℝ E} (hN : N.IsDefinite) {y : E} {c : ℝ} :
    dualNorm N y ≤ c ↔ ∀ z ∈ seminormBall N 0 1, ⟪y, z⟫_ℝ ≤ c := by
  constructor
  · intro h z hz
    exact (inner_le_dualNorm_of_mem_unitBall hN y hz).trans h
  · intro h
    refine csSup_le ⟨0, 0, center_mem_seminormBall N 0 zero_le_one, by simp⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    exact h z hz

theorem dualNorm_add_le {N : Seminorm ℝ E} (hN : N.IsDefinite) (x y : E) :
    dualNorm N (x + y) ≤ dualNorm N x + dualNorm N y := by
  rw [dualNorm_le_iff hN]
  intro z hz
  rw [inner_add_left]
  exact add_le_add (inner_le_dualNorm_of_mem_unitBall hN x hz)
    (inner_le_dualNorm_of_mem_unitBall hN y hz)

theorem dualNorm_sub_le {N : Seminorm ℝ E} (hN : N.IsDefinite) (x y : E) :
    dualNorm N (x - y) ≤ dualNorm N x + dualNorm N y := by
  simpa [sub_eq_add_neg] using dualNorm_add_le hN x (-y)

theorem abs_dualNorm_sub_dualNorm_le {N : Seminorm ℝ E} (hN : N.IsDefinite) (x y : E) :
    |dualNorm N x - dualNorm N y| ≤ dualNorm N (x - y) := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · have h := dualNorm_add_le hN (x - y) y
    simpa [sub_add_cancel] using sub_le_iff_le_add.mpr h
  · have h := dualNorm_add_le hN (y - x) x
    rw [sub_add_cancel] at h
    have hsymm : dualNorm N (y - x) = dualNorm N (x - y) := by
      rw [← neg_sub, dualNorm_neg]
    linarith

theorem dualNorm_smul {N : Seminorm ℝ E} (hN : N.IsDefinite) (r : ℝ) (y : E) :
    dualNorm N (r • y) = |r| * dualNorm N y := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have hneg : r • y = -((-r) • y) := by simp
    have hpos : 0 < -r := neg_pos.mpr hr
    rw [hneg, dualNorm_neg, abs_of_neg hr]
    apply le_antisymm
    · rw [dualNorm_le_iff hN]
      intro z hz
      rw [inner_smul_left, RCLike.conj_to_real]
      exact mul_le_mul_of_nonneg_left (inner_le_dualNorm_of_mem_unitBall hN y hz) hpos.le
    · obtain ⟨z, hz, hzy⟩ := exists_mem_unitBall_inner_eq_dualNorm hN y
      have hle := inner_le_dualNorm_of_mem_unitBall hN ((-r) • y) hz
      rwa [inner_smul_left, RCLike.conj_to_real, hzy] at hle
  · simp
  · rw [abs_of_pos hr]
    apply le_antisymm
    · rw [dualNorm_le_iff hN]
      intro z hz
      rw [inner_smul_left, RCLike.conj_to_real]
      exact mul_le_mul_of_nonneg_left (inner_le_dualNorm_of_mem_unitBall hN y hz) hr.le
    · obtain ⟨z, hz, hzy⟩ := exists_mem_unitBall_inner_eq_dualNorm hN y
      have hle := inner_le_dualNorm_of_mem_unitBall hN (r • y) hz
      rwa [inner_smul_left, RCLike.conj_to_real, hzy] at hle

theorem dualNorm_eq_zero_iff {N : Seminorm ℝ E} (hN : N.IsDefinite) {y : E} :
    dualNorm N y = 0 ↔ y = 0 := by
  constructor
  · intro hy
    by_contra hne
    have hle := inner_le_dualNorm_mul hN y y
    rw [hy, zero_mul, real_inner_self_eq_norm_sq] at hle
    have hnorm : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    linarith
  · rintro rfl
    exact dualNorm_zero N

theorem dualNorm_pos_of_ne_zero {N : Seminorm ℝ E} (hN : N.IsDefinite) {y : E} (hy : y ≠ 0) :
    0 < dualNorm N y :=
  lt_of_le_of_ne (dualNorm_nonneg N hN y) fun h ↦ hy ((dualNorm_eq_zero_iff hN).mp h.symm)

/-- Scaling law `(c • N)_⋆ = c⁻¹ • N_⋆` for positive scalar `c : ℝ≥0`. -/
theorem dualNorm_smul_seminorm {N : Seminorm ℝ E} (hN : N.IsDefinite) {c : ℝ≥0} (hc : 0 < c)
    (y : E) : dualNorm (c • N) y = (c : ℝ)⁻¹ * dualNorm N y := by
  have hcR : (0 : ℝ) < c := hc
  have hNc : (c • N).IsDefinite := hN.smul_of_pos hc
  apply le_antisymm
  · rw [dualNorm_le_iff hNc]
    intro z hz
    rw [mem_seminormBall_zero_iff, smul_apply, NNReal.smul_def, smul_eq_mul] at hz
    have hcz : (c : ℝ) • z ∈ seminormBall N 0 1 := by
      rw [mem_seminormBall_zero_iff, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hcR]
      exact hz
    have hle := inner_le_dualNorm_of_mem_unitBall hN y hcz
    rw [inner_smul_right] at hle
    exact (le_inv_mul_iff₀ hcR).mpr hle
  · obtain ⟨u, hu, huy⟩ := exists_mem_unitBall_inner_eq_dualNorm hN y
    have hmem : (c : ℝ)⁻¹ • u ∈ seminormBall (c • N) 0 1 := by
      rw [mem_seminormBall_zero_iff] at hu ⊢
      rw [smul_apply, NNReal.smul_def, smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs,
        abs_inv, abs_of_pos hcR, ← mul_assoc, mul_inv_cancel₀ hcR.ne', one_mul]
      exact hu
    have hle := inner_le_dualNorm_of_mem_unitBall hNc y hmem
    rwa [inner_smul_right, huy] at hle

/-- The dual norm of the Euclidean norm `normSeminorm ℝ E` is the Euclidean norm `‖·‖`. -/
@[simp]
theorem dualNorm_normSeminorm (y : E) : dualNorm (normSeminorm ℝ E) y = ‖y‖ := by
  have hN := Seminorm.isDefinite_normSeminorm ℝ E
  apply le_antisymm
  · rw [dualNorm_le_iff hN]
    intro z hz
    rw [mem_seminormBall_zero_iff, coe_normSeminorm] at hz
    exact (real_inner_le_norm y z).trans (mul_le_of_le_one_right (norm_nonneg y) hz)
  · by_cases hy : y = 0
    · subst hy; simp
    · have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hmem : ‖y‖⁻¹ • y ∈ seminormBall (normSeminorm ℝ E) 0 1 := by
        rw [mem_seminormBall_zero_iff, coe_normSeminorm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hypos.ne']
      have hle := inner_le_dualNorm_of_mem_unitBall hN y hmem
      rw [inner_smul_right, real_inner_self_eq_norm_sq] at hle
      have hsq : ‖y‖⁻¹ * ‖y‖ ^ 2 = ‖y‖ := by field_simp
      linarith

theorem primalSupOnEuclidUnit_nonneg {N : Seminorm ℝ E} (hN : N.IsDefinite) :
    0 ≤ primalSupOnEuclidUnit N := by
  have hcomp : IsCompact (N '' Metric.closedBall (0 : E) 1) :=
    (isCompact_closedBall (0 : E) 1).image (continuous_of_isDefinite hN)
  have h0 : (0 : ℝ) ∈ N '' Metric.closedBall (0 : E) 1 :=
    ⟨0, Metric.mem_closedBall_self zero_le_one, map_zero N⟩
  exact le_csSup hcomp.bddAbove h0

theorem euclidSupOnPrimalUnit_nonneg {N : Seminorm ℝ E} (hN : N.IsDefinite) :
    0 ≤ euclidSupOnPrimalUnit N := by
  have hcomp : IsCompact (((fun z : E ↦ ‖z‖) '' seminormBall N 0 1)) :=
    (isCompact_seminormBall hN 0 1).image continuous_norm
  have h0 : (0 : ℝ) ∈ ((fun z : E ↦ ‖z‖) '' seminormBall N 0 1) :=
    ⟨0, center_mem_seminormBall N 0 zero_le_one, norm_zero⟩
  exact le_csSup hcomp.bddAbove h0

theorem dualNormEquivRatio_nonneg {N : Seminorm ℝ E} (hN : N.IsDefinite) :
    0 ≤ dualNormEquivRatio N :=
  mul_nonneg (primalSupOnEuclidUnit_nonneg hN) (euclidSupOnPrimalUnit_nonneg hN)

theorem seminorm_le_primalSupOnEuclidUnit_mul_norm {N : Seminorm ℝ E} (hN : N.IsDefinite)
    (z : E) : N z ≤ primalSupOnEuclidUnit N * ‖z‖ := by
  by_cases hz : z = 0
  · subst hz; simp
  · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hcomp : IsCompact (N '' Metric.closedBall (0 : E) 1) :=
      (isCompact_closedBall (0 : E) 1).image (continuous_of_isDefinite hN)
    have hmem : ‖z‖⁻¹ • z ∈ Metric.closedBall (0 : E) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hpos.ne']
    have hle : N (‖z‖⁻¹ • z) ≤ primalSupOnEuclidUnit N :=
      le_csSup hcomp.bddAbove ⟨‖z‖⁻¹ • z, hmem, rfl⟩
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos] at hle
    exact (div_le_iff₀ hpos).mp (by simpa [div_eq_inv_mul] using hle)

theorem norm_le_euclidSupOnPrimalUnit_mul_seminorm {N : Seminorm ℝ E} (hN : N.IsDefinite)
    (z : E) : ‖z‖ ≤ euclidSupOnPrimalUnit N * N z := by
  by_cases hz : z = 0
  · subst hz; simp
  · have hpos : 0 < N z := hN.pos_of_ne_zero hz
    have hcomp : IsCompact (((fun u : E ↦ ‖u‖) '' seminormBall N 0 1)) :=
      (isCompact_seminormBall hN 0 1).image continuous_norm
    have hmem : (N z)⁻¹ • z ∈ seminormBall N 0 1 := by
      rw [mem_seminormBall_zero_iff, map_smul_eq_mul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
    have hle : ‖(N z)⁻¹ • z‖ ≤ euclidSupOnPrimalUnit N :=
      le_csSup hcomp.bddAbove ⟨(N z)⁻¹ • z, hmem, rfl⟩
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hpos.le] at hle
    exact (div_le_iff₀ hpos).mp (by simpa [div_eq_inv_mul] using hle)

/-- Upper bound `dualNorm N y ≤ euclidSupOnPrimalUnit N * ‖y‖`. -/
theorem dualNorm_le_euclidSupOnPrimalUnit_mul_norm {N : Seminorm ℝ E} (hN : N.IsDefinite)
    (y : E) : dualNorm N y ≤ euclidSupOnPrimalUnit N * ‖y‖ := by
  rw [dualNorm_le_iff hN]
  intro z hz
  have hcomp : IsCompact (((fun u : E ↦ ‖u‖) '' seminormBall N 0 1)) :=
    (isCompact_seminormBall hN 0 1).image continuous_norm
  have hznorm : ‖z‖ ≤ euclidSupOnPrimalUnit N := le_csSup hcomp.bddAbove ⟨z, hz, rfl⟩
  calc
    ⟪y, z⟫_ℝ ≤ ‖y‖ * ‖z‖ := real_inner_le_norm y z
    _ ≤ ‖y‖ * euclidSupOnPrimalUnit N := mul_le_mul_of_nonneg_left hznorm (norm_nonneg y)
    _ = euclidSupOnPrimalUnit N * ‖y‖ := mul_comm _ _

/-- Upper bound `‖y‖ ≤ primalSupOnEuclidUnit N * dualNorm N y`. -/
theorem norm_le_primalSupOnEuclidUnit_mul_dualNorm {N : Seminorm ℝ E} (hN : N.IsDefinite)
    (y : E) : ‖y‖ ≤ primalSupOnEuclidUnit N * dualNorm N y := by
  by_cases hy : y = 0
  · subst hy; simp
  · have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hNy : N y ≤ primalSupOnEuclidUnit N * ‖y‖ :=
      seminorm_le_primalSupOnEuclidUnit_mul_norm hN y
    have hcs : ‖y‖ ^ 2 ≤ dualNorm N y * N y := by
      simpa [real_inner_self_eq_norm_sq] using inner_le_dualNorm_mul hN y y
    have hmul : ‖y‖ ^ 2 ≤ dualNorm N y * (primalSupOnEuclidUnit N * ‖y‖) :=
      hcs.trans (mul_le_mul_of_nonneg_left hNy (dualNorm_nonneg N hN y))
    have hcancel : ‖y‖ * ‖y‖ ≤ (primalSupOnEuclidUnit N * dualNorm N y) * ‖y‖ := by
      linarith [sq ‖y‖]
    exact le_of_mul_le_mul_right hcancel hypos

theorem dualNormEquivRatio_normSeminorm_le_one :
    dualNormEquivRatio (normSeminorm ℝ E) ≤ 1 := by
  have h1 := primalSupOnEuclidUnit_normSeminorm_le_one (E := E)
  have h2 := euclidSupOnPrimalUnit_normSeminorm_le_one (E := E)
  have hp : 0 ≤ primalSupOnEuclidUnit (normSeminorm ℝ E) :=
    primalSupOnEuclidUnit_nonneg (Seminorm.isDefinite_normSeminorm ℝ E)
  calc
    dualNormEquivRatio (normSeminorm ℝ E)
        ≤ 1 * euclidSupOnPrimalUnit (normSeminorm ℝ E) :=
      mul_le_mul_of_nonneg_right h1
        (euclidSupOnPrimalUnit_nonneg (Seminorm.isDefinite_normSeminorm ℝ E))
    _ ≤ 1 * 1 := by linarith
    _ = 1 := one_mul 1

@[simp]
theorem dualNormEquivRatio_normSeminorm_eq_one [Nontrivial E] :
    dualNormEquivRatio (normSeminorm ℝ E) = 1 := by
  apply le_antisymm dualNormEquivRatio_normSeminorm_le_one
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have h1 := norm_le_primalSupOnEuclidUnit_mul_dualNorm
    (Seminorm.isDefinite_normSeminorm ℝ E) v
  have h2 := dualNorm_le_euclidSupOnPrimalUnit_mul_norm
    (Seminorm.isDefinite_normSeminorm ℝ E) v
  rw [dualNorm_normSeminorm] at h1 h2
  have hge1 : 1 ≤ primalSupOnEuclidUnit (normSeminorm ℝ E) :=
    le_of_mul_le_mul_right (by linarith) hvpos
  have hge2 : 1 ≤ euclidSupOnPrimalUnit (normSeminorm ℝ E) :=
    le_of_mul_le_mul_right (by linarith) hvpos
  calc
    (1 : ℝ) = 1 * 1 := (one_mul 1).symm
    _ ≤ primalSupOnEuclidUnit (normSeminorm ℝ E) * euclidSupOnPrimalUnit (normSeminorm ℝ E) :=
      mul_le_mul hge1 hge2 zero_le_one (zero_le_one.trans hge1)

/-- `dualNorm N` is continuous on finite-dimensional `E` when `N` is definite. -/
theorem continuous_dualNorm {N : Seminorm ℝ E} (hN : N.IsDefinite) :
    Continuous (dualNorm N) := by
  let K := euclidSupOnPrimalUnit N
  have hK : 0 ≤ K := euclidSupOnPrimalUnit_nonneg hN
  refine (LipschitzWith.of_dist_le_mul (K := K.toNNReal) fun x y ↦ ?_).continuous
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal K hK]
  exact (abs_dualNorm_sub_dualNorm_le hN x y).trans
    (dualNorm_le_euclidSupOnPrimalUnit_mul_norm hN (x - y))

/-- `dualNorm N` is Borel-measurable on finite-dimensional `E` when `N` is definite. -/
theorem measurable_dualNorm [MeasurableSpace E] [OpensMeasurableSpace E]
    {N : Seminorm ℝ E} (hN : N.IsDefinite) : Measurable (dualNorm N) :=
  (continuous_dualNorm hN).measurable

end DualNormFiniteDim

/-! ### Product Max-Norm and Dual Sum-Norm (`sec:prior_analyses`, `eq:max_norm`) -/

section LayerMaxNorm

variable {ι : Type*} [Fintype ι]
variable {S : ι → Type*} [∀ i, NormedAddCommGroup (S i)] [∀ i, InnerProductSpace ℝ (S i)]

private def layerProjₗ (i : ι) : PiLp 2 S →ₗ[ℝ] S i where
  toFun X := X i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Product max-norm `‖X‖_max = max_i N_i(X_i)` on `PiLp 2 S` (`arXiv:2505.13416v1`, eq.
`eq:max_norm`). -/
noncomputable def layerMaxSeminorm (N : ∀ i, Seminorm ℝ (S i)) : Seminorm ℝ (PiLp 2 S) :=
  Finset.univ.sup fun i ↦ (N i).comp (layerProjₗ i)

lemma layerMaxSeminorm_def (N : ∀ i, Seminorm ℝ (S i)) :
    layerMaxSeminorm N =
      Finset.univ.sup fun i ↦ (N i).comp
        ({ toFun := fun X ↦ X i, map_add' := fun _ _ ↦ rfl,
           map_smul' := fun _ _ ↦ rfl } : PiLp 2 S →ₗ[ℝ] S i) := by
  rfl

lemma layerMaxSeminorm_le_iff {N : ∀ i, Seminorm ℝ (S i)} {X : PiLp 2 S} {r : ℝ} (hr : 0 ≤ r) :
    layerMaxSeminorm N X ≤ r ↔ ∀ i : ι, N i (X i) ≤ r := by
  rw [layerMaxSeminorm, Seminorm.finset_sup_apply]
  nth_rw 1 [← Real.coe_toNNReal r hr]
  rw [NNReal.coe_le_coe, Finset.sup_le_iff]
  simp only [Finset.mem_univ, Seminorm.comp_apply, Real.le_toNNReal_iff_coe_le hr,
    NNReal.coe_mk, forall_const]
  rfl

lemma le_layerMaxSeminorm (N : ∀ i, Seminorm ℝ (S i)) (X : PiLp 2 S) (i : ι) :
    N i (X i) ≤ layerMaxSeminorm N X :=
  (layerMaxSeminorm_le_iff (apply_nonneg (layerMaxSeminorm N) X)).mp le_rfl i

theorem isDefinite_layerMaxSeminorm {N : ∀ i, Seminorm ℝ (S i)}
    (hN : ∀ i, (N i).IsDefinite) : (layerMaxSeminorm N).IsDefinite := by
  rw [Seminorm.isDefinite_iff]
  intro X hX
  ext i
  have hi : N i (X i) ≤ 0 := (le_layerMaxSeminorm N X i).trans_eq hX
  exact (hN i).eq_zero_iff.mp (le_antisymm hi (apply_nonneg (N i) (X i)))

/-- **Dual norm of the product max-norm** (`arXiv:2505.13416v1`, Section B.2, line 586):
`‖Y‖_{max ⋆} = sup_{‖X‖_max ≤ 1} ⟪X, Y⟫ = ∑ i, ‖Y_i‖_{(i) ⋆}`. -/
theorem dualNorm_layerMaxSeminorm [∀ i, FiniteDimensional ℝ (S i)]
    {N : ∀ i, Seminorm ℝ (S i)} (hN : ∀ i, (N i).IsDefinite) (Y : PiLp 2 S) :
    dualNorm (layerMaxSeminorm N) Y = ∑ i : ι, dualNorm (N i) (Y i) := by
  have hmax_def : (layerMaxSeminorm N).IsDefinite := isDefinite_layerMaxSeminorm hN
  apply le_antisymm
  · rw [dualNorm_le_iff hmax_def]
    intro X hX
    rw [mem_seminormBall_zero_iff, layerMaxSeminorm_le_iff zero_le_one] at hX
    rw [PiLp.inner_apply]
    exact Finset.sum_le_sum fun i _ ↦
      inner_le_dualNorm_of_mem_unitBall (hN i) (Y i) (mem_seminormBall_zero_iff.mpr (hX i))
  · choose Z hZ_mem hZ_eq using fun i ↦ exists_mem_unitBall_inner_eq_dualNorm (hN i) (Y i)
    let X : PiLp 2 S := WithLp.toLp 2 Z
    have hX_mem : X ∈ seminormBall (layerMaxSeminorm N) 0 1 := by
      rw [mem_seminormBall_zero_iff, layerMaxSeminorm_le_iff zero_le_one]
      intro i
      exact mem_seminormBall_zero_iff.mp (hZ_mem i)
    have hle := inner_le_dualNorm_of_mem_unitBall hmax_def Y hX_mem
    rw [PiLp.inner_apply] at hle
    refine le_trans ?_ hle
    exact le_of_eq (Finset.sum_congr rfl fun i _ ↦ (hZ_eq i).symm)

end LayerMaxNorm

end Papers.arxiv_2505_13416
