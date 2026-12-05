module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Averboukh, "Proximal aiming in weak
   KAM theory with nonsmooth Lagrangian", arXiv:2506.21373, https://arxiv.org/abs/2506.21373v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21373.MoreauYosida

/-!
# Upper Moreau–Yosida Transform and Viscosity Subsolution Lower Estimate

This module formalizes the upper Moreau–Yosida sup-convolution on `UnitAddTorus (Fin d)` and the
global lower action estimate for viscosity subsolutions of the stationary Hamilton–Jacobi equation
along admissible controlled processes, under standard Lean axioms:

- **Upper Moreau–Yosida sup-convolution and negation duality**: `upperMoreauYosida`, exact duality
  `upperMoreauYosida φ κ x = -moreauYosida (-φ) κ x`, maximizer predicate `IsUpperMoreauMaximizer`
  and canonical selector `upperMoreauMaximizer`, proximal supergradient `upperMoreauSupergrad`,
  preservation of the torus Lipschitz constant, `O(κ)` maximizer displacement bound, `O(κ)` uniform
  approximation, proximal superdifferential inclusion and operator norm bound, and sharp quadratic
  lower Taylor inequalities.
- **Viscosity subsolution lower action estimate**: both the totalization-free extended-real lower
  estimate `subsolution_lower_estimate_ereal` (requiring zero extra integrability assumptions on
  `t ↦ L (x t, v t)`) and the real interval-integral lower estimate `subsolution_lower_estimate`,
  together with automatic-Lipschitz corollaries for continuous viscosity subsolutions.

## Main declarations

- `Papers.arxiv_2506_21373.upperMoreauYosida`,
  `Papers.arxiv_2506_21373.upperMoreauYosida_eq_neg_moreauYosida_neg`,
  `Papers.arxiv_2506_21373.IsUpperMoreauMaximizer`,
  `Papers.arxiv_2506_21373.IsUpperMoreauMaximizer.bddAbove_range`,
  `Papers.arxiv_2506_21373.IsUpperMoreauMaximizer.upperMoreauYosida_eq`,
  `Papers.arxiv_2506_21373.isUpperMoreauMaximizer_iff_eq_upperMoreauYosida`,
  `Papers.arxiv_2506_21373.upperMoreauMaximizer`,
  `Papers.arxiv_2506_21373.upperMoreauSupergrad`
- `Papers.arxiv_2506_21373.isTorusLipschitz_upperMoreauYosida`,
  `Papers.arxiv_2506_21373.norm_le_moreauDispConst_mul_of_isUpperMoreauMaximizer`,
  `Papers.arxiv_2506_21373.norm_upperMoreauMaximizer_le_mul`,
  `Papers.arxiv_2506_21373.abs_upperMoreauYosida_sub_le`,
  `Papers.arxiv_2506_21373.supNorm_upperMoreauYosida_sub_le`,
  `Papers.arxiv_2506_21373.upperMoreauSupergrad_mem_proximalSuperdiff`,
  `Papers.arxiv_2506_21373.norm_upperMoreauSupergrad_le`,
  `Papers.arxiv_2506_21373.upperMoreauYosida_torusShift_ge`,
  `Papers.arxiv_2506_21373.upperMoreauYosida_torusShift_sub_self_ge`
- `Papers.arxiv_2506_21373.subsolution_lower_estimate_ereal`,
  `Papers.arxiv_2506_21373.subsolution_lower_estimate`,
  `Papers.arxiv_2506_21373.subsolution_lower_estimate_ereal_of_continuous`,
  `Papers.arxiv_2506_21373.subsolution_lower_estimate_of_continuous`

## Source correspondence

From `th49_aiming_weak_KAM_en_ba.tex`:
- Upper Moreau–Yosida transform and negation duality: `upperMoreauYosida`,
  `upperMoreauYosida_eq_neg_moreauYosida_neg`, `IsUpperMoreauMaximizer`,
  `IsUpperMoreauMaximizer.upperMoreauYosida_eq`, `isUpperMoreauMaximizer_iff_eq_upperMoreauYosida`,
  `upperMoreauMaximizer`, `upperMoreauSupergrad`
- `\label{lower:prop:lip}` `(K1)`: `isTorusLipschitz_upperMoreauYosida`
- `\label{lower:prop:b_bound}` `(K2)`: `norm_le_moreauDispConst_mul_of_isUpperMoreauMaximizer`,
  `norm_upperMoreauMaximizer_le_mul`
- `\label{lower:prop:dist}` `(K3)`: `abs_upperMoreauYosida_sub_le`,
  `supNorm_upperMoreauYosida_sub_le`
- `\label{lower:prop:superdiff}` `(K4)`: `upperMoreauSupergrad_mem_proximalSuperdiff`,
  `upperMoreauSupergrad_upperMoreauMaximizer_mem_proximalSuperdiff`
- `\label{lower:prop:p_bound}` `(K5)`: `norm_upperMoreauSupergrad_le`,
  `norm_upperMoreauSupergrad_upperMoreauMaximizer_le`
- `\label{lower:prop:taylor}` and `\label{lower:ineq:phi_kappa_sup}` `(K6)`:
  `upperMoreauYosida_torusShift_ge`, `upperMoreauYosida_torusShift_sub_self_ge`
- `\label{lower:th:main}`: `subsolution_lower_estimate_ereal`, `subsolution_lower_estimate`,
  `subsolution_lower_estimate_ereal_of_continuous`, `subsolution_lower_estimate_of_continuous`

## Formalization notes

- In `(K4)` (`\label{lower:prop:superdiff}`, line 261 of `th49_aiming_weak_KAM_en_ba.tex`,
  `arXiv:2506.21373v2`), the proximal supergradient formula prints `\varkappa^{-2}` from v1,
  whereas the corrected `1/(2\varkappa)` penalty requires `\varkappa^{-1}`
  (`upperMoreauSupergrad`).
-/

@[expose] public section

namespace Papers.arxiv_2506_21373

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

private local instance : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

/-! ### Upper Moreau–Yosida transform and properties (K1)–(K6) -/

section UpperMoreauYosida

variable {d : ℕ}

/-- Upper Moreau–Yosida sup-convolution `φ^κ(x) = sup_{v ∈ ℝ^d} (φ(x + v) - ‖v‖² / (2 κ))` on
`UnitAddTorus (Fin d)`. -/
noncomputable def upperMoreauYosida (φ : UnitAddTorus (Fin d) → ℝ) (κ : ℝ)
    (x : UnitAddTorus (Fin d)) : ℝ :=
  sSup (Set.range fun v : EuclideanSpace ℝ (Fin d) ↦ φ (torusShift x v) - ‖v‖ ^ 2 / (2 * κ))

lemma upperMoreauYosida_def (φ : UnitAddTorus (Fin d) → ℝ) (κ : ℝ) :
    upperMoreauYosida φ κ =
      fun x ↦ sSup (Set.range fun v : EuclideanSpace ℝ (Fin d) ↦
        φ (torusShift x v) - ‖v‖ ^ 2 / (2 * κ)) := rfl

@[simp, grind =]
lemma upperMoreauYosida_apply (φ : UnitAddTorus (Fin d) → ℝ) (κ : ℝ) (x : UnitAddTorus (Fin d)) :
    upperMoreauYosida φ κ x =
      sSup (Set.range fun v : EuclideanSpace ℝ (Fin d) ↦
        φ (torusShift x v) - ‖v‖ ^ 2 / (2 * κ)) := rfl

/-- Exact negation duality `upperMoreauYosida φ κ x = -moreauYosida (-φ) κ x`. -/
theorem upperMoreauYosida_eq_neg_moreauYosida_neg (φ : UnitAddTorus (Fin d) → ℝ) (κ : ℝ)
    (x : UnitAddTorus (Fin d)) :
    upperMoreauYosida φ κ x = -moreauYosida (-φ) κ x := by
  rw [upperMoreauYosida_apply, moreauYosida_apply, Real.sInf_def, neg_neg]
  congr 1
  ext r
  simp only [Set.mem_range, Set.mem_neg, Pi.neg_apply]
  refine ⟨fun ⟨v, hv⟩ ↦ ⟨v, by linarith⟩, fun ⟨v, hv⟩ ↦ ⟨v, by linarith⟩⟩

private lemma bddBelow_neg_range_of_bddAbove {φ : UnitAddTorus (Fin d) → ℝ}
    (hbdd : BddAbove (Set.range φ)) : BddBelow (Set.range (-φ)) := by
  obtain ⟨M, hM⟩ := hbdd
  exact ⟨-M, by rintro _ ⟨y, rfl⟩; exact neg_le_neg (hM ⟨y, rfl⟩)⟩

private lemma bddAbove_range_of_usc {φ : UnitAddTorus (Fin d) → ℝ}
    (hφ : UpperSemicontinuous φ) : BddAbove (Set.range φ) := by
  obtain ⟨x₀, _, hx₀⟩ := (hφ.upperSemicontinuousOn univ).exists_isMaxOn
    (univ_nonempty (α := UnitAddTorus (Fin d))) isCompact_univ
  exact ⟨φ x₀, by rintro _ ⟨x, rfl⟩; exact hx₀ (mem_univ x)⟩

/-- Lower bound `φ (torusShift x v) - ‖v‖² / (2 κ) ≤ upperMoreauYosida φ κ x` for bounded-above
`φ` and `0 < κ`. -/
theorem sub_div_le_upperMoreauYosida {φ : UnitAddTorus (Fin d) → ℝ}
    (hbdd : BddAbove (Set.range φ)) {κ : ℝ} (hκ : 0 < κ) (x : UnitAddTorus (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) :
    φ (torusShift x v) - ‖v‖ ^ 2 / (2 * κ) ≤ upperMoreauYosida φ κ x := by
  have hle := moreauYosida_le_add_div (bddBelow_neg_range_of_bddAbove hbdd) hκ x v
  rw [upperMoreauYosida_eq_neg_moreauYosida_neg]
  simp only [Pi.neg_apply] at hle
  linarith

/-- Pointwise inequality `φ x ≤ upperMoreauYosida φ κ x` whenever `φ` is bounded above and
`0 < κ`. -/
theorem self_le_upperMoreauYosida {φ : UnitAddTorus (Fin d) → ℝ}
    (hbdd : BddAbove (Set.range φ)) {κ : ℝ} (hκ : 0 < κ) (x : UnitAddTorus (Fin d)) :
    φ x ≤ upperMoreauYosida φ κ x := by
  simpa using sub_div_le_upperMoreauYosida hbdd hκ x 0

/-- Equivalence of `upperMoreauYosida φ κ x` with `sup_{y ∈ 𝕋^d} (φ y - torusDist x y ^ 2 / (2 κ))`
for bounded-above `φ` and `0 < κ`. -/
theorem upperMoreauYosida_eq_sSup_torusDist {φ : UnitAddTorus (Fin d) → ℝ}
    (hbdd : BddAbove (Set.range φ)) {κ : ℝ} (hκ : 0 < κ) (x : UnitAddTorus (Fin d)) :
    upperMoreauYosida φ κ x =
      sSup (Set.range fun y : UnitAddTorus (Fin d) ↦
        φ y - torusDist x y ^ 2 / (2 * κ)) := by
  rw [upperMoreauYosida_eq_neg_moreauYosida_neg,
    moreauYosida_eq_sInf_torusDist (bddBelow_neg_range_of_bddAbove hbdd) hκ, Real.sInf_def, neg_neg]
  congr 1
  ext r
  simp only [Set.mem_range, Set.mem_neg, Pi.neg_apply]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨y, by linarith⟩, fun ⟨y, hy⟩ ↦ ⟨y, by linarith⟩⟩

/-- Predicate stating that `b : ℝ^d` maximizes `v ↦ φ (torusShift x v) - ‖v‖² / (2 κ)`. -/
def IsUpperMoreauMaximizer (φ : UnitAddTorus (Fin d) → ℝ) (κ : ℝ) (x : UnitAddTorus (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ v : EuclideanSpace ℝ (Fin d),
    φ (torusShift x v) - ‖v‖ ^ 2 / (2 * κ) ≤ φ (torusShift x b) - ‖b‖ ^ 2 / (2 * κ)

lemma isUpperMoreauMaximizer_def (φ : UnitAddTorus (Fin d) → ℝ) (κ : ℝ)
    (x : UnitAddTorus (Fin d)) (b : EuclideanSpace ℝ (Fin d)) :
    IsUpperMoreauMaximizer φ κ x b =
      (∀ v : EuclideanSpace ℝ (Fin d),
        φ (torusShift x v) - ‖v‖ ^ 2 / (2 * κ) ≤
          φ (torusShift x b) - ‖b‖ ^ 2 / (2 * κ)) := rfl

@[simp, grind =]
lemma isUpperMoreauMaximizer_iff {φ : UnitAddTorus (Fin d) → ℝ} {κ : ℝ}
    {x : UnitAddTorus (Fin d)} {b : EuclideanSpace ℝ (Fin d)} :
    IsUpperMoreauMaximizer φ κ x b ↔
      ∀ v : EuclideanSpace ℝ (Fin d),
        φ (torusShift x v) - ‖v‖ ^ 2 / (2 * κ) ≤
          φ (torusShift x b) - ‖b‖ ^ 2 / (2 * κ) := Iff.rfl

/-- Negation equivalence `IsUpperMoreauMaximizer φ κ x b ↔ IsMoreauMinimizer (-φ) κ x b`. -/
theorem isUpperMoreauMaximizer_iff_neg {φ : UnitAddTorus (Fin d) → ℝ} {κ : ℝ}
    {x : UnitAddTorus (Fin d)} {b : EuclideanSpace ℝ (Fin d)} :
    IsUpperMoreauMaximizer φ κ x b ↔ IsMoreauMinimizer (-φ) κ x b := by
  rw [isUpperMoreauMaximizer_iff, isMoreauMinimizer_iff]
  refine forall_congr' fun v ↦ ?_
  simp only [Pi.neg_apply]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Any function admitting an upper Moreau–Yosida maximizer is automatically bounded above on
`UnitAddTorus (Fin d)`. -/
theorem IsUpperMoreauMaximizer.bddAbove_range {φ : UnitAddTorus (Fin d) → ℝ} {κ : ℝ}
    {x : UnitAddTorus (Fin d)} {b : EuclideanSpace ℝ (Fin d)}
    (hb : IsUpperMoreauMaximizer φ κ x b) : BddAbove (Set.range φ) := by
  obtain ⟨m, hm⟩ := (isUpperMoreauMaximizer_iff_neg.mp hb).bddBelow_range
  exact ⟨-m, by rintro _ ⟨y, rfl⟩; have h := hm ⟨y, rfl⟩; rw [Pi.neg_apply] at h; linarith⟩

/-- An upper Moreau–Yosida maximizer attains `upperMoreauYosida φ κ x` without prior boundedness
assumptions. -/
theorem IsUpperMoreauMaximizer.upperMoreauYosida_eq {φ : UnitAddTorus (Fin d) → ℝ} {κ : ℝ}
    {x : UnitAddTorus (Fin d)} {b : EuclideanSpace ℝ (Fin d)}
    (hb : IsUpperMoreauMaximizer φ κ x b) :
    φ (torusShift x b) - ‖b‖ ^ 2 / (2 * κ) = upperMoreauYosida φ κ x := by
  have h := (isUpperMoreauMaximizer_iff_neg.mp hb).moreauYosida_eq
  rw [upperMoreauYosida_eq_neg_moreauYosida_neg, ← h, Pi.neg_apply]
  ring

/-- Characterization of `IsUpperMoreauMaximizer` via attainment of `upperMoreauYosida φ κ x` when
`φ` is bounded above and `0 < κ`. -/
theorem isUpperMoreauMaximizer_iff_eq_upperMoreauYosida {φ : UnitAddTorus (Fin d) → ℝ} {κ : ℝ}
    {x : UnitAddTorus (Fin d)} {b : EuclideanSpace ℝ (Fin d)}
    (hbdd : BddAbove (Set.range φ)) (hκ : 0 < κ) :
    IsUpperMoreauMaximizer φ κ x b ↔
      φ (torusShift x b) - ‖b‖ ^ 2 / (2 * κ) = upperMoreauYosida φ κ x :=
  ⟨fun hb ↦ hb.upperMoreauYosida_eq,
    fun heq v ↦ (sub_div_le_upperMoreauYosida hbdd hκ x v).trans heq.symm.le⟩

/-- Canonical selector `b^κ[x]` choosing an upper Moreau–Yosida maximizer when one exists
(else `0`). -/
noncomputable def upperMoreauMaximizer (φ : UnitAddTorus (Fin d) → ℝ) (κ : ℝ)
    (x : UnitAddTorus (Fin d)) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : ∃ b : EuclideanSpace ℝ (Fin d), IsUpperMoreauMaximizer φ κ x b then h.choose else 0

/-- Existence of an upper Moreau–Yosida maximizer `b` for any upper semicontinuous `φ` and
`κ > 0`. -/
theorem exists_isUpperMoreauMaximizer_of_usc {φ : UnitAddTorus (Fin d) → ℝ} {κ : ℝ}
    (hφ : UpperSemicontinuous φ) (hκ : 0 < κ) (x : UnitAddTorus (Fin d)) :
    ∃ b : EuclideanSpace ℝ (Fin d), IsUpperMoreauMaximizer φ κ x b := by
  obtain ⟨b, hb⟩ := exists_isMoreauMinimizer_of_lsc hφ.neg hκ x
  exact ⟨b, isUpperMoreauMaximizer_iff_neg.mpr hb⟩

/-- For upper semicontinuous `φ` and `κ > 0`, `upperMoreauMaximizer φ κ x` is an upper Moreau
maximizer. -/
theorem isUpperMoreauMaximizer_upperMoreauMaximizer_of_usc {φ : UnitAddTorus (Fin d) → ℝ} {κ : ℝ}
    (hφ : UpperSemicontinuous φ) (hκ : 0 < κ) (x : UnitAddTorus (Fin d)) :
    IsUpperMoreauMaximizer φ κ x (upperMoreauMaximizer φ κ x) := by
  classical
  have hex := exists_isUpperMoreauMaximizer_of_usc hφ hκ x
  dsimp only [upperMoreauMaximizer]
  split_ifs
  exact hex.choose_spec

/-- Proximal supergradient `p^κ = κ⁻¹ b^⊤` associated to an upper Moreau–Yosida displacement `b`. -/
noncomputable def upperMoreauSupergrad (b : EuclideanSpace ℝ (Fin d)) (κ : ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  (1 / κ) • rowVec b

lemma upperMoreauSupergrad_def (b : EuclideanSpace ℝ (Fin d)) (κ : ℝ) :
    upperMoreauSupergrad b κ = (1 / κ) • rowVec b := rfl

@[simp, grind =]
lemma upperMoreauSupergrad_apply (b : EuclideanSpace ℝ (Fin d)) (κ : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    upperMoreauSupergrad b κ w = ⟪b, w⟫_ℝ / κ := by
  simp only [upperMoreauSupergrad_def, smul_apply, rowVec_apply, smul_eq_mul]
  ring

/-- Negation duality `upperMoreauSupergrad b κ = -moreauSubgrad b κ`. -/
theorem upperMoreauSupergrad_eq_neg_moreauSubgrad (b : EuclideanSpace ℝ (Fin d)) (κ : ℝ) :
    upperMoreauSupergrad b κ = -moreauSubgrad b κ := by
  rw [upperMoreauSupergrad_def, moreauSubgrad_def, rowVec_neg, smul_neg, neg_neg]

/-- Negation invariance of `supNorm` on `UnitAddTorus (Fin d)`. -/
@[simp]
theorem supNorm_neg (φ : UnitAddTorus (Fin d) → ℝ) : supNorm (-φ) = supNorm φ := by
  simp only [supNorm_def, Pi.neg_apply, abs_neg]

/-- If `φ` is `K`-Lipschitz on `UnitAddTorus (Fin d)` and `κ > 0`, then `upperMoreauYosida φ κ` is
also `K`-Lipschitz on `UnitAddTorus (Fin d)`. -/
theorem isTorusLipschitz_upperMoreauYosida {φ : UnitAddTorus (Fin d) → ℝ} {K κ : ℝ}
    (hφ : IsTorusLipschitz K φ) (hκ : 0 < κ) :
    IsTorusLipschitz K (upperMoreauYosida φ κ) := by
  have heq : upperMoreauYosida φ κ = -moreauYosida (-φ) κ :=
    funext fun x ↦ upperMoreauYosida_eq_neg_moreauYosida_neg φ κ x
  rw [heq]
  exact (isTorusLipschitz_moreauYosida hφ.neg hκ).neg

/-- Quantitative `O(κ)` displacement bound `‖b‖ ≤ moreauDispConst K * κ` for upper Moreau–Yosida
maximizers of `K`-Lipschitz `φ`. -/
theorem norm_le_moreauDispConst_mul_of_isUpperMoreauMaximizer
    {φ : UnitAddTorus (Fin d) → ℝ} {K κ : ℝ}
    {x : UnitAddTorus (Fin d)} {b : EuclideanSpace ℝ (Fin d)}
    (hφ : IsTorusLipschitz K φ) (hκ : 0 < κ)
    (hb : IsUpperMoreauMaximizer φ κ x b) :
    ‖b‖ ≤ moreauDispConst K * κ :=
  norm_le_moreauDispConst_mul hφ.neg hκ (isUpperMoreauMaximizer_iff_neg.mp hb)

/-- Specialization of `norm_le_moreauDispConst_mul_of_isUpperMoreauMaximizer` to
`upperMoreauMaximizer φ κ x`. -/
theorem norm_upperMoreauMaximizer_le_mul {φ : UnitAddTorus (Fin d) → ℝ} {K κ : ℝ}
    (hφ : IsTorusLipschitz K φ) (hκ : 0 < κ) (x : UnitAddTorus (Fin d)) :
    ‖upperMoreauMaximizer φ κ x‖ ≤ moreauDispConst K * κ :=
  norm_le_moreauDispConst_mul_of_isUpperMoreauMaximizer hφ hκ
    (isUpperMoreauMaximizer_upperMoreauMaximizer_of_usc hφ.continuous.upperSemicontinuous hκ x)

/-- Pointwise `O(κ)` approximation
`|upperMoreauYosida φ κ x - φ x| ≤ moreauApproxConst K * κ`. -/
theorem abs_upperMoreauYosida_sub_le {φ : UnitAddTorus (Fin d) → ℝ} {K κ : ℝ}
    (hφ : IsTorusLipschitz K φ) (hκ : 0 < κ) (x : UnitAddTorus (Fin d)) :
    |upperMoreauYosida φ κ x - φ x| ≤ moreauApproxConst K * κ := by
  have h := abs_sub_moreauYosida_le hφ.neg hκ x
  rw [Pi.neg_apply,
    show -φ x - moreauYosida (-φ) κ x = upperMoreauYosida φ κ x - φ x by
      rw [upperMoreauYosida_eq_neg_moreauYosida_neg]; ring] at h
  exact h

/-- Uniform supremum norm bound
`supNorm (fun x ↦ upperMoreauYosida φ κ x - φ x) ≤ moreauApproxConst K * κ`. -/
theorem supNorm_upperMoreauYosida_sub_le {φ : UnitAddTorus (Fin d) → ℝ} {K κ : ℝ}
    (hφ : IsTorusLipschitz K φ) (hκ : 0 < κ) :
    supNorm (fun x ↦ upperMoreauYosida φ κ x - φ x) ≤ moreauApproxConst K * κ := by
  rw [supNorm_def]
  refine csSup_le ⟨|upperMoreauYosida φ κ 0 - φ 0|, 0, rfl⟩ ?_
  rintro _ ⟨x, rfl⟩
  exact abs_upperMoreauYosida_sub_le hφ hκ x

/-- Proximal supergradient inclusion:
`upperMoreauSupergrad b κ ∈ proximalSuperdiff φ (torusShift x b)` whenever `0 < κ` and
`IsUpperMoreauMaximizer φ κ x b`. -/
theorem upperMoreauSupergrad_mem_proximalSuperdiff
    {φ : UnitAddTorus (Fin d) → ℝ} {κ : ℝ}
    {x : UnitAddTorus (Fin d)} {b : EuclideanSpace ℝ (Fin d)}
    (hκ : 0 < κ) (hb : IsUpperMoreauMaximizer φ κ x b) :
    upperMoreauSupergrad b κ ∈ proximalSuperdiff φ (torusShift x b) := by
  rw [mem_proximalSuperdiff_iff_neg, upperMoreauSupergrad_eq_neg_moreauSubgrad, neg_neg]
  exact moreauSubgrad_mem_proximalSubdiff hκ (isUpperMoreauMaximizer_iff_neg.mp hb)

/-- Specialization of `upperMoreauSupergrad_mem_proximalSuperdiff` to
`upperMoreauMaximizer φ κ x`. -/
theorem upperMoreauSupergrad_upperMoreauMaximizer_mem_proximalSuperdiff
    {φ : UnitAddTorus (Fin d) → ℝ} {κ : ℝ}
    (hφ : UpperSemicontinuous φ) (hκ : 0 < κ) (x : UnitAddTorus (Fin d)) :
    upperMoreauSupergrad (upperMoreauMaximizer φ κ x) κ ∈
      proximalSuperdiff φ (torusShift x (upperMoreauMaximizer φ κ x)) :=
  upperMoreauSupergrad_mem_proximalSuperdiff hκ
    (isUpperMoreauMaximizer_upperMoreauMaximizer_of_usc hφ hκ x)

/-- Norm bound `‖upperMoreauSupergrad b κ‖ ≤ K` for any upper Moreau–Yosida maximizer `b` of
`K`-Lipschitz `φ`. -/
theorem norm_upperMoreauSupergrad_le {φ : UnitAddTorus (Fin d) → ℝ} {K κ : ℝ}
    {x : UnitAddTorus (Fin d)} {b : EuclideanSpace ℝ (Fin d)}
    (hφ : IsTorusLipschitz K φ) (hκ : 0 < κ)
    (hb : IsUpperMoreauMaximizer φ κ x b) :
    ‖upperMoreauSupergrad b κ‖ ≤ K := by
  rw [upperMoreauSupergrad_eq_neg_moreauSubgrad, norm_neg]
  exact norm_moreauSubgrad_le hφ.neg hκ (isUpperMoreauMaximizer_iff_neg.mp hb)

/-- Specialization of `norm_upperMoreauSupergrad_le` to `upperMoreauMaximizer φ κ x`. -/
theorem norm_upperMoreauSupergrad_upperMoreauMaximizer_le
    {φ : UnitAddTorus (Fin d) → ℝ} {K κ : ℝ}
    (hφ : IsTorusLipschitz K φ) (hκ : 0 < κ) (x : UnitAddTorus (Fin d)) :
    ‖upperMoreauSupergrad (upperMoreauMaximizer φ κ x) κ‖ ≤ K :=
  norm_upperMoreauSupergrad_le hφ hκ
    (isUpperMoreauMaximizer_upperMoreauMaximizer_of_usc hφ.continuous.upperSemicontinuous hκ x)

/-- Sharp quadratic lower Taylor inequality for `upperMoreauYosida φ κ` at any upper Moreau–Yosida
maximizer `b`. -/
theorem upperMoreauYosida_torusShift_ge {φ : UnitAddTorus (Fin d) → ℝ} {κ : ℝ}
    {x : UnitAddTorus (Fin d)} {b : EuclideanSpace ℝ (Fin d)}
    (hκ : 0 < κ) (hb : IsUpperMoreauMaximizer φ κ x b) (w : EuclideanSpace ℝ (Fin d)) :
    upperMoreauYosida φ κ (torusShift x w) - upperMoreauYosida φ κ x ≥
      upperMoreauSupergrad b κ w - ‖w‖ ^ 2 / (2 * κ) := by
  have hle := moreauYosida_torusShift_le hκ (isUpperMoreauMaximizer_iff_neg.mp hb) w
  rw [upperMoreauYosida_eq_neg_moreauYosida_neg, upperMoreauYosida_eq_neg_moreauYosida_neg,
    upperMoreauSupergrad_eq_neg_moreauSubgrad, neg_apply]
  linarith

/-- Specialization of `upperMoreauYosida_torusShift_ge` to `upperMoreauMaximizer φ κ x`. -/
theorem upperMoreauYosida_torusShift_ge_upperMoreauMaximizer
    {φ : UnitAddTorus (Fin d) → ℝ} {κ : ℝ}
    (hφ : UpperSemicontinuous φ) (hκ : 0 < κ) (x : UnitAddTorus (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) :
    upperMoreauYosida φ κ (torusShift x w) - upperMoreauYosida φ κ x ≥
      upperMoreauSupergrad (upperMoreauMaximizer φ κ x) κ w - ‖w‖ ^ 2 / (2 * κ) :=
  upperMoreauYosida_torusShift_ge hκ
    (isUpperMoreauMaximizer_upperMoreauMaximizer_of_usc hφ hκ x) w

/-- Lower quadratic comparison `upperMoreauYosida φ κ (torusShift x w) - φ x ≥
upperMoreauSupergrad b κ w - ‖w‖² / (2 κ)` against `φ x`. -/
theorem upperMoreauYosida_torusShift_sub_self_ge {φ : UnitAddTorus (Fin d) → ℝ} {κ : ℝ}
    {x : UnitAddTorus (Fin d)} {b : EuclideanSpace ℝ (Fin d)}
    (hκ : 0 < κ) (hb : IsUpperMoreauMaximizer φ κ x b) (w : EuclideanSpace ℝ (Fin d)) :
    upperMoreauYosida φ κ (torusShift x w) - φ x ≥
      upperMoreauSupergrad b κ w - ‖w‖ ^ 2 / (2 * κ) := by
  have h1 := upperMoreauYosida_torusShift_ge hκ hb w
  have h2 := self_le_upperMoreauYosida hb.bddAbove_range hκ x
  linarith

/-- Specialization of `upperMoreauYosida_torusShift_sub_self_ge` to `upperMoreauMaximizer φ κ x`. -/
theorem upperMoreauYosida_torusShift_sub_self_ge_upperMoreauMaximizer
    {φ : UnitAddTorus (Fin d) → ℝ} {κ : ℝ}
    (hφ : UpperSemicontinuous φ) (hκ : 0 < κ) (x : UnitAddTorus (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) :
    upperMoreauYosida φ κ (torusShift x w) - φ x ≥
      upperMoreauSupergrad (upperMoreauMaximizer φ κ x) κ w - ‖w‖ ^ 2 / (2 * κ) :=
  upperMoreauYosida_torusShift_sub_self_ge hκ
    (isUpperMoreauMaximizer_upperMoreauMaximizer_of_usc hφ hκ x) w

end UpperMoreauYosida

/-! ### Viscosity subsolution lower action estimate along controlled processes -/

section SubsolutionLowerEstimate

variable {d : ℕ}

private lemma dist_le_torusDist (x y : UnitAddTorus (Fin d)) : dist x y ≤ torusDist x y := by
  refine (dist_pi_le_iff (torusDist_nonneg x y)).mpr fun i ↦ ?_
  have hsq : dist (x i) (y i) ^ 2 ≤ torusDist x y ^ 2 := by
    rw [torusDist_sq_eq_sum_dist_sq]
    exact Finset.single_le_sum (f := fun j : Fin d ↦ dist (x j) (y j) ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (torusDist_nonneg x y)] at hsqrt

private lemma exists_torusDist_modulus_of_continuous
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hL_cont : Continuous L) (A : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ (y₁ y₂ : UnitAddTorus (Fin d)) (u : EuclideanSpace ℝ (Fin d)),
      ‖u‖ ≤ A → torusDist y₁ y₂ ≤ δ → |L (y₁, u) - L (y₂, u)| ≤ η := by
  have hK : IsCompact (Set.univ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) A) :=
    (isCompact_univ (X := UnitAddTorus (Fin d))).prod
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) A)
  obtain ⟨δ₀, hδ₀, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hL_cont.continuousOn) η hη
  refine ⟨δ₀ / 2, half_pos hδ₀, fun y₁ y₂ u hu htd ↦ ?_⟩
  have hm₁ : (y₁, u) ∈ Set.univ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) A :=
    ⟨mem_univ y₁, by simpa [mem_closedBall] using hu⟩
  have hm₂ : (y₂, u) ∈ Set.univ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) A :=
    ⟨mem_univ y₂, by simpa [mem_closedBall] using hu⟩
  have hd : dist (y₁, u) (y₂, u) < δ₀ := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact ((dist_le_torusDist y₁ y₂).trans htd).trans_lt (half_lt_self hδ₀)
  exact (Real.dist_eq _ _ ▸ huc (y₁, u) hm₁ (y₂, u) hm₂ hd).le

private lemma exists_superlinear_cutoff_sub
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hL_sup : IsSuperlinearLagrangian L) (K H_bar : ℝ) :
    ∃ A : ℝ, 0 < A ∧
      ∀ (y : UnitAddTorus (Fin d)) (u : EuclideanSpace ℝ (Fin d)),
        A ≤ ‖u‖ → K * ‖u‖ - H_bar ≤ L (y, u) := by
  obtain ⟨R_A, _, hR_A⟩ := hL_sup (K + max (-H_bar) 0)
  refine ⟨max R_A 1, by positivity, fun y u hu ↦ ?_⟩
  have hu_R : R_A ≤ ‖u‖ := (le_max_left R_A 1).trans hu
  have hu_one : 1 ≤ ‖u‖ := (le_max_right R_A 1).trans hu
  have hH_le : -H_bar ≤ max (-H_bar) 0 * ‖u‖ := by
    calc
      -H_bar ≤ max (-H_bar) 0 := le_max_left _ _
      _ = max (-H_bar) 0 * 1 := (mul_one _).symm
      _ ≤ max (-H_bar) 0 * ‖u‖ := mul_le_mul_of_nonneg_left hu_one (le_max_right _ _)
  linarith [hR_A y u hu_R]

private noncomputable def highVelExcess (K B : ℝ) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if B ≤ ‖u‖ then ‖u‖ else -K * ‖u‖

private lemma measurable_highVelExcess (K B : ℝ) :
    Measurable (highVelExcess K B : EuclideanSpace ℝ (Fin d) → ℝ) :=
  Measurable.ite (measurableSet_le measurable_const continuous_norm.measurable)
    continuous_norm.measurable (continuous_const.mul continuous_norm).measurable

private lemma abs_highVelExcess_le {K B : ℝ} (hK : 0 ≤ K) (u : EuclideanSpace ℝ (Fin d)) :
    |highVelExcess K B u| ≤ (K + 1) * ‖u‖ := by
  dsimp only [highVelExcess]
  split_ifs
  · rw [abs_of_nonneg (norm_nonneg u)]; nlinarith [norm_nonneg u]
  · rw [abs_mul, abs_neg, abs_of_nonneg hK, abs_of_nonneg (norm_nonneg u)]
    nlinarith [norm_nonneg u]

private lemma integrableOn_highVelExcess_comp {K B r : ℝ} (hK : 0 ≤ K)
    {v : ℝ → EuclideanSpace ℝ (Fin d)} (hv : IntegrableOn v (Set.Icc 0 r) volume) :
    IntegrableOn (fun t ↦ highVelExcess K B (v t)) (Set.Icc 0 r) volume := by
  refine Integrable.mono' (hv.norm.const_mul (K + 1))
    ((measurable_highVelExcess K B).comp_aemeasurable hv.aemeasurable).aestronglyMeasurable
    (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_highVelExcess_le hK (v t)

private lemma highVelExcess_add_lower_le
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {K B C₂' : ℝ} (hC₂'_nonpos : C₂' ≤ 0)
    (hC₂'_le : ∀ y u, C₂' ≤ L (y, u))
    (hB : ∀ y u, B ≤ ‖u‖ → (K + 1) * ‖u‖ ≤ L (y, u))
    (y : UnitAddTorus (Fin d)) (u : EuclideanSpace ℝ (Fin d)) :
    highVelExcess K B u + C₂' ≤ -K * ‖u‖ + L (y, u) := by
  dsimp only [highVelExcess]
  split_ifs with hu
  · linarith [hB y u hu]
  · linarith [hC₂'_le y u]

private lemma norm_le_highVelExcess_add {K B : ℝ} (hK : 0 ≤ K) (hB_pos : 0 < B)
    (u : EuclideanSpace ℝ (Fin d)) :
    ‖u‖ ≤ highVelExcess K B u + (K + 1) * B := by
  dsimp only [highVelExcess]
  split_ifs with hu
  · have : 0 ≤ (K + 1) * B := by positivity
    linarith
  · have hu_lt : ‖u‖ < B := not_le.mp hu
    nlinarith

private lemma sSup_mem_progressSet
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : UnitAddTorus (Fin d) → ℝ} {H_bar K r ε κ C₂' : ℝ}
    {x : ℝ → UnitAddTorus (Fin d)} {v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hφ_lip : IsTorusLipschitz K φ) (hκ : 0 < κ) (hr : 0 < r)
    (hproc : IsControlledProcess r x v)
    (hint : IntegrableOn (fun t ↦ L (x t, v t)) (Set.Icc 0 r) volume)
    (hC₂'_le : ∀ y u, C₂' ≤ L (y, u)) :
    let S : Set ℝ := {s ∈ Set.Icc 0 r |
      upperMoreauYosida φ κ (x 0) - (H_bar + ε) * s ≤
        upperMoreauYosida φ κ (x s) + ∫ t in (0 : ℝ)..s, L (x t, v t)}
    sSup S ∈ S := by
  intro S
  have h0_mem : (0 : ℝ) ∈ S := ⟨⟨le_rfl, hr.le⟩, by simp⟩
  have hS_ne : S.Nonempty := ⟨0, h0_mem⟩
  have hS_bdd : BddAbove S := ⟨r, fun s hs ↦ hs.1.2⟩
  set s_star : ℝ := sSup S
  have hs_star_Icc : s_star ∈ Set.Icc 0 r :=
    ⟨le_csSup hS_bdd h0_mem, csSup_le hS_ne fun s hs ↦ hs.1.2⟩
  refine ⟨hs_star_Icc, le_of_forall_pos_le_add fun η hη ↦ ?_⟩
  have hint_ivl : ∀ a ∈ Set.Icc 0 r, ∀ b ∈ Set.Icc 0 r,
      IntervalIntegrable (fun t ↦ L (x t, v t)) volume a b := fun a ha b hb ↦
    intervalIntegrable_iff.mpr (hint.mono_set (Ioc_subset_Icc_self.trans (uIcc_subset_Icc ha hb)))
  have hφκ_cont : ContinuousOn (fun s ↦ upperMoreauYosida φ κ (x s)) (Set.Icc 0 r) :=
    (isTorusLipschitz_upperMoreauYosida hφ_lip hκ).continuous.comp_continuousOn hproc.2.1
  obtain ⟨δ₁, hδ₁, hcont_s⟩ := Metric.continuousOn_iff.mp hφκ_cont s_star hs_star_Icc
    (η / 2) (half_pos hη)
  set M_lin : ℝ := |H_bar + ε| + |C₂'| + 1
  have hM_pos : 0 < M_lin := by positivity
  set δ : ℝ := min δ₁ (η / (2 * M_lin))
  have hδ : 0 < δ := lt_min hδ₁ (div_pos hη (by positivity))
  obtain ⟨s, hs_mem, hs_gt⟩ := exists_lt_of_lt_csSup hS_ne (by linarith : s_star - δ < s_star)
  have hs_le : s ≤ s_star := le_csSup hS_bdd hs_mem
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hint_ivl 0 ⟨le_rfl, hr.le⟩ s hs_mem.1) (hint_ivl s hs_mem.1 s_star hs_star_Icc)
  have htail : C₂' * (s_star - s) ≤ ∫ t in s..s_star, L (x t, v t) := by
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm (s_star - s)] using
      intervalIntegral.integral_mono_on hs_le intervalIntegrable_const
        (hint_ivl s hs_mem.1 s_star hs_star_Icc) (fun t _ ↦ hC₂'_le (x t) (v t))
  have hφ_diff : |upperMoreauYosida φ κ (x s) - upperMoreauYosida φ κ (x s_star)| < η / 2 := by
    have hd : dist s s_star < δ₁ := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith [min_le_left δ₁ (η / (2 * M_lin))]
    simpa only [Real.dist_eq] using hcont_s s hs_mem.1 hd
  have hlin_diff : |-(H_bar + ε) * (s_star - s) - C₂' * (s_star - s)| ≤ η / 2 := by
    have hsub_nonneg : 0 ≤ s_star - s := sub_nonneg.mpr hs_le
    have hsub_le : s_star - s ≤ η / (2 * M_lin) := by linarith [min_le_right δ₁ (η / (2 * M_lin))]
    calc
      |-(H_bar + ε) * (s_star - s) - C₂' * (s_star - s)|
        = |-(H_bar + ε) - C₂'| * (s_star - s) := by
          rw [← sub_mul, abs_mul, abs_of_nonneg hsub_nonneg]
      _ ≤ M_lin * (s_star - s) := by
          refine mul_le_mul_of_nonneg_right ?_ hsub_nonneg
          have htri := abs_add_le (-(H_bar + ε)) (-C₂')
          rw [abs_neg, abs_neg, ← sub_eq_add_neg] at htri
          linarith [show M_lin = |H_bar + ε| + |C₂'| + 1 from rfl]
      _ ≤ M_lin * (η / (2 * M_lin)) := mul_le_mul_of_nonneg_left hsub_le hM_pos.le
      _ = η / 2 := by field_simp [hM_pos.ne']
  have h1 := (abs_lt.mp hφ_diff).2
  have h2 := (abs_le.mp hlin_diff).2
  have hs_ineq : upperMoreauYosida φ κ (x 0) - (H_bar + ε) * s ≤
      upperMoreauYosida φ κ (x s) + ∫ t in (0 : ℝ)..s, L (x t, v t) := hs_mem.2
  have hmul_sub : -(H_bar + ε) * (s_star - s) = -(H_bar + ε) * s_star + (H_bar + ε) * s := by ring
  linarith [hs_ineq, hsplit, htail, hmul_sub]

private lemma step_forward_case_high_vel
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : UnitAddTorus (Fin d) → ℝ} {H_bar K B r ε κ C₂' s τ : ℝ}
    {x : ℝ → UnitAddTorus (Fin d)} {v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hφ_lip : IsTorusLipschitz K φ) (hε : 0 < ε) (hκ : 0 < κ)
    (hproc : IsControlledProcess r x v)
    (hint : IntegrableOn (fun t ↦ L (x t, v t)) (Set.Icc 0 r) volume)
    (hC₂'_nonpos : C₂' ≤ 0) (hC₂'_le : ∀ y u, C₂' ≤ L (y, u))
    (hB : ∀ y u, B ≤ ‖u‖ → (K + 1) * ‖u‖ ≤ L (y, u))
    (hs_Icc : s ∈ Set.Icc 0 r)
    (hs_ineq : upperMoreauYosida φ κ (x 0) - (H_bar + ε) * s ≤
      upperMoreauYosida φ κ (x s) + ∫ t in (0 : ℝ)..s, L (x t, v t))
    (hτ_mem : τ ∈ Set.Ioc 0 (r - s))
    (hprenorm : (-H_bar - C₂') * τ ≤ ∫ t in s..(s + τ), highVelExcess K B (v t)) :
    (s + τ) ∈ Set.Ioc s r ∧ (s + τ) ∈ Set.Icc 0 r ∧
      upperMoreauYosida φ κ (x 0) - (H_bar + ε) * (s + τ) ≤
        upperMoreauYosida φ κ (x (s + τ)) + ∫ t in (0 : ℝ)..(s + τ), L (x t, v t) := by
  set s_plus : ℝ := s + τ
  have hs_plus_Ioc : s_plus ∈ Set.Ioc s r := ⟨by linarith [hτ_mem.1], by linarith [hτ_mem.2]⟩
  have hs_plus_Icc : s_plus ∈ Set.Icc 0 r := ⟨by linarith [hs_Icc.1, hτ_mem.1], hs_plus_Ioc.2⟩
  refine ⟨hs_plus_Ioc, hs_plus_Icc, ?_⟩
  have hs_le : s ≤ s_plus := hs_plus_Ioc.1.le
  have hsub_sub : Set.Ioc s s_plus ⊆ Set.Icc 0 r :=
    Ioc_subset_Icc_self.trans (Icc_subset_Icc hs_Icc.1 hs_plus_Icc.2)
  have hv_norm_ivl : IntervalIntegrable (fun t ↦ ‖v t‖) volume s s_plus :=
    (intervalIntegrable_iff.mpr (by rw [uIoc_of_le hs_le]; exact hproc.1.mono_set hsub_sub)).norm
  have hL_0s : IntervalIntegrable (fun t ↦ L (x t, v t)) volume 0 s := by
    rw [intervalIntegrable_iff, uIoc_of_le hs_Icc.1]
    exact hint.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs_Icc.2))
  have hL_ssplus : IntervalIntegrable (fun t ↦ L (x t, v t)) volume s s_plus := by
    rw [intervalIntegrable_iff, uIoc_of_le hs_le]; exact hint.mono_set hsub_sub
  have hexc_ivl : IntervalIntegrable (fun t ↦ highVelExcess K B (v t)) volume s s_plus := by
    rw [intervalIntegrable_iff, uIoc_of_le hs_le]
    exact (integrableOn_highVelExcess_comp hφ_lip.1 hproc.1).mono_set hsub_sub
  have hφκ_lip := isTorusLipschitz_upperMoreauYosida hφ_lip hκ
  have hφ_diff : -K * (∫ t in s..s_plus, ‖v t‖) ≤
      upperMoreauYosida φ κ (x s_plus) - upperMoreauYosida φ κ (x s) := by
    have hdist : torusDist (x s) (x s_plus) ≤ ∫ t in s..s_plus, ‖v t‖ := by
      rw [hproc.x_eq_torusShift_interval hs_Icc hs_plus_Icc]
      exact (torusDist_torusShift_le (x s) _).trans
        (intervalIntegral.norm_integral_le_integral_norm hs_le)
    have hle : upperMoreauYosida φ κ (x s) - upperMoreauYosida φ κ (x s_plus) ≤
        K * (∫ t in s..s_plus, ‖v t‖) :=
      ((le_abs_self _).trans (hφκ_lip.2 (x s) (x s_plus))).trans
        (mul_le_mul_of_nonneg_left hdist hφ_lip.1)
    linarith
  have hint_cmp : (∫ t in s..s_plus, highVelExcess K B (v t)) + C₂' * τ ≤
      -K * (∫ t in s..s_plus, ‖v t‖) + ∫ t in s..s_plus, L (x t, v t) := by
    have hm := intervalIntegral.integral_mono_on hs_le
      (hexc_ivl.add intervalIntegrable_const) ((hv_norm_ivl.const_mul (-K)).add hL_ssplus)
      (fun t _ ↦ highVelExcess_add_lower_le hC₂'_nonpos hC₂'_le hB (x t) (v t))
    rw [intervalIntegral.integral_add hexc_ivl intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, show s_plus - s = τ by ring,
      mul_comm τ C₂', intervalIntegral.integral_add (hv_norm_ivl.const_mul (-K)) hL_ssplus,
      intervalIntegral.integral_const_mul] at hm
    exact hm
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hL_0s hL_ssplus
  have hετ : 0 ≤ ε * τ := mul_nonneg hε.le hτ_mem.1.le
  linarith

private lemma step_forward_case_bounded_l1
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : UnitAddTorus (Fin d) → ℝ} {H_bar K A r ε κ δ_A C₃' s : ℝ}
    {x : ℝ → UnitAddTorus (Fin d)} {v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L)
    (hsub : IsSubsolution L φ H_bar) (hφ_lip : IsTorusLipschitz K φ)
    (hε : 0 < ε) (hκ : 0 < κ) (hδ_A : 0 < δ_A)
    (hmod : ∀ (y₁ y₂ : UnitAddTorus (Fin d)) (u : EuclideanSpace ℝ (Fin d)),
      ‖u‖ ≤ A → torusDist y₁ y₂ ≤ δ_A → |L (y₁, u) - L (y₂, u)| ≤ ε / 3)
    (hA : ∀ y u, A ≤ ‖u‖ → K * ‖u‖ - H_bar ≤ L (y, u))
    (hκ_disp : moreauDispConst K * κ ≤ δ_A)
    (hproc : IsControlledProcess r x v)
    (hint : IntegrableOn (fun t ↦ L (x t, v t)) (Set.Icc 0 r) volume)
    (hs_Icc : s ∈ Set.Icc 0 r) (hs_lt : s < r)
    (hs_ineq : upperMoreauYosida φ κ (x 0) - (H_bar + ε) * s ≤
      upperMoreauYosida φ κ (x s) + ∫ t in (0 : ℝ)..s, L (x t, v t))
    (hl1_bound : ∀ τ ∈ Set.Ioc 0 (r - s), (∫ t in s..(s + τ), ‖v t‖) ≤ C₃' * τ) :
    ∃ s_plus ∈ Set.Ioc s r, s_plus ∈ Set.Icc 0 r ∧
      upperMoreauYosida φ κ (x 0) - (H_bar + ε) * s_plus ≤
        upperMoreauYosida φ κ (x s_plus) + ∫ t in (0 : ℝ)..s_plus, L (x t, v t) := by
  set τ₁ : ℝ := (2 * κ * (ε / 3)) / (C₃' ^ 2 + 1)
  set τ₂ : ℝ := δ_A / (|C₃'| + 1)
  set τ : ℝ := min (r - s) (min τ₁ τ₂)
  have hτ_pos : 0 < τ :=
    lt_min (sub_pos.mpr hs_lt)
      (lt_min (div_pos (by positivity) (by positivity)) (div_pos hδ_A (by positivity)))
  have hτ_mem : τ ∈ Set.Ioc 0 (r - s) := ⟨hτ_pos, min_le_left _ _⟩
  have hτ_quad : (C₃' ^ 2 * τ) / (2 * κ) ≤ ε / 3 := by
    have hle₁ : τ ≤ τ₁ := (min_le_right _ _).trans (min_le_left _ _)
    rw [div_le_iff₀ (by positivity)]
    calc
      C₃' ^ 2 * τ ≤ (C₃' ^ 2 + 1) * τ := by nlinarith [hτ_pos.le]
      _ ≤ (C₃' ^ 2 + 1) * τ₁ := mul_le_mul_of_nonneg_left hle₁ (by positivity)
      _ = (ε / 3) * (2 * κ) := by
        dsimp only [τ₁]; field_simp [show (C₃' ^ 2 + 1 : ℝ) ≠ 0 by positivity]
  have hτ_mod : C₃' * τ ≤ δ_A := by
    have hle₂ : τ ≤ τ₂ := (min_le_right _ _).trans (min_le_right _ _)
    calc
      C₃' * τ ≤ |C₃'| * τ := mul_le_mul_of_nonneg_right (le_abs_self C₃') hτ_pos.le
      _ ≤ (|C₃'| + 1) * τ := by nlinarith [hτ_pos.le]
      _ ≤ (|C₃'| + 1) * τ₂ := mul_le_mul_of_nonneg_left hle₂ (by positivity)
      _ = δ_A := mul_div_cancel₀ δ_A (by positivity)
  set s_plus : ℝ := s + τ
  have hs_plus_Ioc : s_plus ∈ Set.Ioc s r := ⟨by linarith [hτ_mem.1], by linarith [hτ_mem.2]⟩
  have hs_plus_Icc : s_plus ∈ Set.Icc 0 r := ⟨by linarith [hs_Icc.1], hs_plus_Ioc.2⟩
  refine ⟨s_plus, hs_plus_Ioc, hs_plus_Icc, ?_⟩
  have hs_le : s ≤ s_plus := hs_plus_Ioc.1.le
  set b_hat : EuclideanSpace ℝ (Fin d) := upperMoreauMaximizer φ κ (x s)
  set y_hat : UnitAddTorus (Fin d) := torusShift (x s) b_hat
  set p_hat : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := upperMoreauSupergrad b_hat κ
  have hb_max : IsUpperMoreauMaximizer φ κ (x s) b_hat :=
    isUpperMoreauMaximizer_upperMoreauMaximizer_of_usc hφ_lip.continuous.upperSemicontinuous hκ
      (x s)
  have hb_norm : ‖b_hat‖ ≤ δ_A :=
    (norm_le_moreauDispConst_mul_of_isUpperMoreauMaximizer hφ_lip hκ hb_max).trans hκ_disp
  have hp_norm : ‖p_hat‖ ≤ K := norm_upperMoreauSupergrad_le hφ_lip hκ hb_max
  have hp_had : p_hat ∈ hadamardSuperdiff φ y_hat :=
    proximalSuperdiff_subset_hadamardSuperdiff φ y_hat
      (upperMoreauSupergrad_mem_proximalSuperdiff hκ hb_max)
  have hH_le : legendreHamiltonian L y_hat (-p_hat) ≤ H_bar := hsub.2 y_hat p_hat hp_had
  have hsub_sub : Set.Ioc s s_plus ⊆ Set.Icc 0 r :=
    Ioc_subset_Icc_self.trans (Icc_subset_Icc hs_Icc.1 hs_plus_Icc.2)
  have hv_ioc : IntegrableOn v (Set.Ioc s s_plus) volume := hproc.1.mono_set hsub_sub
  have hpv_ivl : IntervalIntegrable (fun t ↦ p_hat (v t)) volume s s_plus := by
    rw [intervalIntegrable_iff, uIoc_of_le hs_le]; exact p_hat.integrable_comp hv_ioc
  have hL_0s : IntervalIntegrable (fun t ↦ L (x t, v t)) volume 0 s := by
    rw [intervalIntegrable_iff, uIoc_of_le hs_Icc.1]
    exact hint.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs_Icc.2))
  have hL_ssplus : IntervalIntegrable (fun t ↦ L (x t, v t)) volume s s_plus := by
    rw [intervalIntegrable_iff, uIoc_of_le hs_le]; exact hint.mono_set hsub_sub
  have hp_comm : p_hat (∫ t in s..s_plus, v t) = ∫ t in s..s_plus, p_hat (v t) := by
    rw [intervalIntegral.integral_of_le hs_le, intervalIntegral.integral_of_le hs_le]
    exact (p_hat.integral_comp_comm hv_ioc).symm
  have hw_norm : ‖∫ t in s..s_plus, v t‖ ≤ C₃' * τ :=
    (intervalIntegral.norm_integral_le_integral_norm hs_le).trans (hl1_bound τ hτ_mem)
  have hw_sq : ‖∫ t in s..s_plus, v t‖ ^ 2 / (2 * κ) ≤ (C₃' ^ 2 * τ ^ 2) / (2 * κ) :=
    div_le_div_of_nonneg_right
      (by simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hw_norm 2) (by positivity)
  have htaylor : (∫ t in s..s_plus, p_hat (v t)) - (C₃' ^ 2 * τ ^ 2) / (2 * κ) ≤
      upperMoreauYosida φ κ (x s_plus) - upperMoreauYosida φ κ (x s) := by
    have ht := upperMoreauYosida_torusShift_ge hκ hb_max (∫ t in s..s_plus, v t)
    rw [← hproc.x_eq_torusShift_interval hs_Icc hs_plus_Icc, hp_comm] at ht; linarith
  have hpointwise : ∀ t ∈ Set.Icc s s_plus,
      -H_bar - (2 / 3 : ℝ) * ε ≤ p_hat (v t) + L (x t, v t) := by
    intro t ht
    by_cases hvA : ‖v t‖ ≤ A
    · have ht_Icc : t ∈ Set.Icc 0 r := ⟨hs_Icc.1.trans ht.1, ht.2.trans hs_plus_Icc.2⟩
      have hv_st : IntervalIntegrable (fun ξ ↦ ‖v ξ‖) volume s t := by
        rw [intervalIntegrable_iff, uIoc_of_le ht.1]
        exact (hproc.1.mono_set
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc hs_Icc.1 ht_Icc.2))).norm
      have hv_ts : IntervalIntegrable (fun ξ ↦ ‖v ξ‖) volume t s_plus := by
        rw [intervalIntegrable_iff, uIoc_of_le ht.2]
        exact (hproc.1.mono_set
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc ht_Icc.1 hs_plus_Icc.2))).norm
      have hts_nonneg : 0 ≤ ∫ ξ in t..s_plus, ‖v ξ‖ :=
        intervalIntegral.integral_nonneg ht.2 fun ξ _ ↦ norm_nonneg (v ξ)
      have hst_le : (∫ ξ in s..t, ‖v ξ‖) ≤ C₃' * τ := by
        have hadj := intervalIntegral.integral_add_adjacent_intervals hv_st hv_ts
        linarith [hl1_bound τ hτ_mem]
      have hdist_xt : torusDist (x t) (x s) ≤ δ_A := by
        rw [torusDist_comm, hproc.x_eq_torusShift_interval hs_Icc ht_Icc]
        exact ((torusDist_torusShift_le (x s) _).trans
          (intervalIntegral.norm_integral_le_integral_norm ht.1)).trans (hst_le.trans hτ_mod)
      have hdist_yhat : torusDist (x s) y_hat ≤ δ_A :=
        (torusDist_torusShift_le (x s) b_hat).trans hb_norm
      have hL1 := (abs_le.mp (hmod (x t) (x s) (v t) hvA hdist_xt)).1
      have hL2 := (abs_le.mp (hmod (x s) y_hat (v t) hvA hdist_yhat)).1
      have hyoung := (le_legendreHamiltonian hL_cont hL_sup y_hat (-p_hat) (v t)).trans hH_le
      rw [neg_apply] at hyoung; linarith
    · have hvA_ge : A ≤ ‖v t‖ := le_of_not_ge hvA
      have habs : |p_hat (v t)| ≤ K * ‖v t‖ := by
        rw [← Real.norm_eq_abs]
        exact (p_hat.le_opNorm (v t)).trans
          (mul_le_mul_of_nonneg_right hp_norm (norm_nonneg (v t)))
      linarith [(abs_le.mp habs).1, hA (x t) (v t) hvA_ge]
  have hint_lower : (-H_bar - (2 / 3 : ℝ) * ε) * τ ≤
      (∫ t in s..s_plus, p_hat (v t)) + ∫ t in s..s_plus, L (x t, v t) := by
    have hm := intervalIntegral.integral_mono_on hs_le intervalIntegrable_const
      (hpv_ivl.add hL_ssplus) hpointwise
    rw [intervalIntegral.integral_const, smul_eq_mul, show s_plus - s = τ by ring,
      mul_comm τ, intervalIntegral.integral_add hpv_ivl hL_ssplus] at hm
    exact hm
  have hquad_mul : (C₃' ^ 2 * τ ^ 2) / (2 * κ) ≤ (ε / 3) * τ := by
    rw [show (C₃' ^ 2 * τ ^ 2) / (2 * κ) = ((C₃' ^ 2 * τ) / (2 * κ)) * τ by ring]
    exact mul_le_mul_of_nonneg_right hτ_quad hτ_pos.le
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hL_0s hL_ssplus
  linarith

/-- Real interval-integral lower action estimate for a Lipschitz viscosity subsolution `(φ, H_bar)`
along any admissible controlled process `(x, v)` on `[0, r]` with integrable Lagrangian action. -/
theorem subsolution_lower_estimate
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : UnitAddTorus (Fin d) → ℝ} {H_bar K r : ℝ}
    {x : ℝ → UnitAddTorus (Fin d)} {v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L)
    (hsub : IsSubsolution L φ H_bar) (hφ_lip : IsTorusLipschitz K φ)
    (hr : 0 ≤ r) (hproc : IsControlledProcess r x v)
    (hint : IntegrableOn (fun t ↦ L (x t, v t)) (Set.Icc 0 r) volume) :
    φ (x 0) - H_bar * r ≤ φ (x r) + ∫ t in (0 : ℝ)..r, L (x t, v t) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  set ε : ℝ := η / (r + 1)
  have hε : 0 < ε := div_pos hη (by positivity)
  have hε_sum : ε * r + ε = η := by
    dsimp only [ε]
    field_simp [show (r + 1 : ℝ) ≠ 0 by positivity]
  obtain ⟨A, _, hA⟩ := exists_superlinear_cutoff_sub hL_sup K H_bar
  obtain ⟨B, hB_pos, hB⟩ := hL_sup (K + 1)
  obtain ⟨C₂', hC₂'_nonpos, hC₂'_le⟩ := hL_sup.exists_lower_bound hL_cont
  obtain ⟨δ_A, hδ_A, hmod⟩ :=
    exists_torusDist_modulus_of_continuous hL_cont A (by positivity : 0 < ε / 3)
  set C₁ : ℝ := moreauDispConst K
  set C₂ : ℝ := moreauApproxConst K
  have hC₁_nonneg : 0 ≤ C₁ := by
    dsimp only [C₁]; rw [moreauDispConst_def]; have := hφ_lip.1; positivity
  have hC₂_nonneg : 0 ≤ C₂ := by
    dsimp only [C₂]; rw [moreauApproxConst_def]; have := hφ_lip.1; positivity
  set κ : ℝ := min (ε / (2 * (C₂ + 1))) (δ_A / (C₁ + 1))
  have hκ : 0 < κ := lt_min (div_pos hε (by positivity)) (div_pos hδ_A (by positivity))
  have hκ_approx : C₂ * κ ≤ ε := by
    have hle : κ ≤ ε / (2 * (C₂ + 1)) := min_le_left _ _
    calc
      C₂ * κ ≤ (C₂ + 1) * κ := by nlinarith [hκ.le]
      _ ≤ (C₂ + 1) * (ε / (2 * (C₂ + 1))) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ε / 2 := by field_simp [show (C₂ + 1 : ℝ) ≠ 0 by positivity]
      _ ≤ ε := by linarith
  have hκ_disp : C₁ * κ ≤ δ_A := by
    have hle : κ ≤ δ_A / (C₁ + 1) := min_le_right _ _
    calc
      C₁ * κ ≤ (C₁ + 1) * κ := by nlinarith [hκ.le]
      _ ≤ (C₁ + 1) * (δ_A / (C₁ + 1)) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = δ_A := mul_div_cancel₀ δ_A (by positivity)
  set S : Set ℝ :=
    {s ∈ Set.Icc 0 r |
      upperMoreauYosida φ κ (x 0) - (H_bar + ε) * s ≤
        upperMoreauYosida φ κ (x s) + ∫ t in (0 : ℝ)..s, L (x t, v t)}
  have hS_bdd : BddAbove S := ⟨r, fun s hs ↦ hs.1.2⟩
  set s_star : ℝ := sSup S
  have hs_star_mem : s_star ∈ S :=
    sSup_mem_progressSet hφ_lip hκ hr_pos hproc hint hC₂'_le
  have hs_star_eq_r : s_star = r := by
    refine le_antisymm hs_star_mem.1.2 ?_
    by_contra hlt_not
    have hs_lt : s_star < r := lt_of_not_ge hlt_not
    have hex_next : ∃ s_plus ∈ Set.Ioc s_star r, s_plus ∈ S := by
      by_cases hcase :
          ∃ τ ∈ Set.Ioc 0 (r - s_star),
            (-H_bar - C₂') * τ ≤ ∫ t in s_star..(s_star + τ), highVelExcess K B (v t)
      · obtain ⟨τ, hτ_mem, hprenorm⟩ := hcase
        obtain ⟨hIoc, hIcc, hineq⟩ := step_forward_case_high_vel hφ_lip hε hκ hproc hint
          hC₂'_nonpos hC₂'_le hB hs_star_mem.1 hs_star_mem.2 hτ_mem hprenorm
        exact ⟨s_star + τ, hIoc, hIcc, hineq⟩
      · push Not at hcase
        set C₃' : ℝ := -H_bar - C₂' + (K + 1) * B
        have hl1_bound :
            ∀ τ ∈ Set.Ioc 0 (r - s_star),
              (∫ t in s_star..(s_star + τ), ‖v t‖) ≤ C₃' * τ := by
          intro τ hτ_mem
          have hs_le : s_star ≤ s_star + τ := by linarith [hτ_mem.1]
          have hsub_sub : Set.Ioc s_star (s_star + τ) ⊆ Set.Icc 0 r :=
            Ioc_subset_Icc_self.trans
              (Icc_subset_Icc hs_star_mem.1.1 (by linarith [hτ_mem.2]))
          have hv_norm_ivl : IntervalIntegrable (fun t ↦ ‖v t‖) volume s_star (s_star + τ) := by
            rw [intervalIntegrable_iff, uIoc_of_le hs_le]
            exact (hproc.1.mono_set hsub_sub).norm
          have hexc_ivl :
              IntervalIntegrable (fun t ↦ highVelExcess K B (v t)) volume s_star (s_star + τ) := by
            rw [intervalIntegrable_iff, uIoc_of_le hs_le]
            exact (integrableOn_highVelExcess_comp hφ_lip.1 hproc.1).mono_set hsub_sub
          have hm := intervalIntegral.integral_mono_on hs_le hv_norm_ivl
            (hexc_ivl.add intervalIntegrable_const)
            (fun t _ ↦ norm_le_highVelExcess_add hφ_lip.1 hB_pos (v t))
          rw [intervalIntegral.integral_add hexc_ivl intervalIntegrable_const,
            intervalIntegral.integral_const, smul_eq_mul,
            show s_star + τ - s_star = τ by ring] at hm
          have hlt_exc := hcase τ hτ_mem
          dsimp only [C₃']
          linarith
        obtain ⟨s_plus, hIoc, hIcc, hineq⟩ := step_forward_case_bounded_l1 hL_cont hL_sup hsub
          hφ_lip hε hκ hδ_A hmod hA hκ_disp hproc hint hs_star_mem.1 hs_lt hs_star_mem.2 hl1_bound
        exact ⟨s_plus, hIoc, hIcc, hineq⟩
    obtain ⟨s_plus, hs_plus_Ioc, hs_plus_S⟩ := hex_next
    linarith [hs_plus_Ioc.1, le_csSup hS_bdd hs_plus_S]
  have hr_mem : r ∈ S := hs_star_eq_r ▸ hs_star_mem
  have hbdd_φ : BddAbove (Set.range φ) :=
    bddAbove_range_of_usc hφ_lip.continuous.upperSemicontinuous
  have h0_le : φ (x 0) ≤ upperMoreauYosida φ κ (x 0) :=
    self_le_upperMoreauYosida hbdd_φ hκ (x 0)
  have hr_approx : upperMoreauYosida φ κ (x r) - φ (x r) ≤ ε :=
    ((le_abs_self _).trans (abs_upperMoreauYosida_sub_le hφ_lip hκ (x r))).trans hκ_approx
  linarith [hr_mem.2, hε_sum]

/-- Extended-real lower action estimate for a Lipschitz viscosity subsolution `(φ, H_bar)` along
any admissible controlled process `(x, v)` on `[0, r]` (`r > 0`). -/
theorem subsolution_lower_estimate_ereal
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : UnitAddTorus (Fin d) → ℝ} {H_bar K r : ℝ}
    {x : ℝ → UnitAddTorus (Fin d)} {v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L)
    (hsub : IsSubsolution L φ H_bar) (hφ_lip : IsTorusLipschitz K φ)
    (hr : 0 < r) (hproc : IsControlledProcess r x v) :
    ((φ (x 0) - H_bar * r : ℝ) : EReal) ≤
      (φ (x r) : EReal) + curveActionEReal L r x v := by
  by_cases hint : IntegrableOn (fun t ↦ L (x t, v t)) (Set.Icc 0 r) volume
  · rw [curveActionEReal_eq_intervalIntegral hr.le hint, ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact subsolution_lower_estimate hL_cont hL_sup hsub hφ_lip hr.le hproc hint
  · obtain ⟨m, _, hm⟩ := hL_sup.exists_lower_bound hL_cont
    have htop := curveActionEReal_eq_top_of_not_integrableOn hL_cont
      ⟨m, fun z ↦ hm z.1 z.2⟩ hproc hint
    rw [htop, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
    exact le_top

/-- Automatic-Lipschitz corollary of `subsolution_lower_estimate` for any continuous viscosity
subsolution `(φ, H_bar)`. -/
theorem subsolution_lower_estimate_of_continuous
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : UnitAddTorus (Fin d) → ℝ} {H_bar r : ℝ}
    {x : ℝ → UnitAddTorus (Fin d)} {v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L)
    (hφ_cont : Continuous φ) (hsub : IsSubsolution L φ H_bar)
    (hr : 0 ≤ r) (hproc : IsControlledProcess r x v)
    (hint : IntegrableOn (fun t ↦ L (x t, v t)) (Set.Icc 0 r) volume) :
    φ (x 0) - H_bar * r ≤ φ (x r) + ∫ t in (0 : ℝ)..r, L (x t, v t) := by
  obtain ⟨K, _, hφ_lip⟩ := exists_isTorusLipschitz_of_isSubsolution hL_cont hL_sup hφ_cont hsub
  exact subsolution_lower_estimate hL_cont hL_sup hsub hφ_lip hr hproc hint

/-- Automatic-Lipschitz corollary of `subsolution_lower_estimate_ereal` for any continuous
viscosity subsolution `(φ, H_bar)`. -/
theorem subsolution_lower_estimate_ereal_of_continuous
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : UnitAddTorus (Fin d) → ℝ} {H_bar r : ℝ}
    {x : ℝ → UnitAddTorus (Fin d)} {v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hL_cont : Continuous L) (hL_sup : IsSuperlinearLagrangian L)
    (hφ_cont : Continuous φ) (hsub : IsSubsolution L φ H_bar)
    (hr : 0 < r) (hproc : IsControlledProcess r x v) :
    ((φ (x 0) - H_bar * r : ℝ) : EReal) ≤
      (φ (x r) : EReal) + curveActionEReal L r x v := by
  obtain ⟨K, _, hφ_lip⟩ := exists_isTorusLipschitz_of_isSubsolution hL_cont hL_sup hφ_cont hsub
  exact subsolution_lower_estimate_ereal hL_cont hL_sup hsub hφ_lip hr hproc

end SubsolutionLowerEstimate

end Papers.arxiv_2506_21373
