module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Blank, "Inheritance of shadowing
   for dynamical semigroups", arXiv:2501.00834, https://arxiv.org/abs/2501.00834. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00834.ParallelGluing
public import Papers.arxiv_2501_00834.Conjugacy

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Continuous Piecewise-Linear Maps on ℝ: Definitions, Same-Side Regimes & Unit Slopes

Formalization of the first half of Section 6.2 (the 4-parameter family `Ψ` and the contracting,
expanding, and unit-slope regimes of Proposition `\ref{p:p-lin}`) of Michael Blank, *Inheritance
of shadowing for dynamical semigroups* (`arXiv:2501.00834v1`). The opposite-slope regimes and full
classification appear in `Papers.arxiv_2501_00834.PiecewiseLinearClassification`.

## Main declarations

- `piecewiseAffine` and `piecewiseLinear`: the 4-parameter family `ψ_{a,b,c,d}` and its
  continuous subfamily `ψ_{a,b,c,c}` on `ℝ`.
- `piecewiseLinearEquiv` and `piecewiseLinear_biLipschitz`: bijective and two-sided
  bi-Lipschitz structure for `a, b > 0`.
- `piecewiseLinear_shadowing_of_lt_one` and `piecewiseLinear_shadowing_of_gt_one`: `(U, U)`- and
  `(A, A)`-shadowing when `0 < a, b < 1` or `1 < a, b`.
- `not_piecewiseLinear_shadowing_of_b_eq_one` and `not_piecewiseLinear_shadowing_of_a_eq_one`:
  failure of `(U, U)`- and `(A, A)`-shadowing when `b = 1` or `a = 1`.

## Source correspondence

- Section 6.2 (lines 868–913): family `Ψ` (`ψ_{a,b,c,d}`) and Proposition `\ref{p:p-lin}`
  (basic properties, same-side slope regimes, and unit-slope regimes).
-/

public section

namespace Papers.arxiv_2501_00834

open Filter Set
open scoped Topology

section PiecewiseLinear

/-- Four-parameter family `ψ_{a,b,c,d}(x)` equal to `a * x + c` for `x ≤ 0` and `b * x + d`
for `x > 0`. -/
noncomputable def piecewiseAffine (a b c d x : ℝ) : ℝ :=
  if x ≤ 0 then a * x + c else b * x + d

lemma piecewiseAffine_def (a b c d x : ℝ) :
    piecewiseAffine a b c d x = if x ≤ 0 then a * x + c else b * x + d := by rfl

@[simp] lemma piecewiseAffine_of_nonpos {a b c d x : ℝ} (hx : x ≤ 0) :
    piecewiseAffine a b c d x = a * x + c := ite_eq_left hx

@[simp] lemma piecewiseAffine_of_pos {a b c d x : ℝ} (hx : 0 < x) :
    piecewiseAffine a b c d x = b * x + d := ite_eq_right hx.not_ge

/-- Continuous two-slope piecewise-linear map `ψ_{a,b,c,c}(x)` on `ℝ`. -/
noncomputable def piecewiseLinear (a b c x : ℝ) : ℝ := piecewiseAffine a b c c x

lemma piecewiseLinear_def (a b c x : ℝ) :
    piecewiseLinear a b c x = if x ≤ 0 then a * x + c else b * x + c := by rfl

@[simp] lemma piecewiseLinear_of_nonpos {a b c x : ℝ} (hx : x ≤ 0) :
    piecewiseLinear a b c x = a * x + c := piecewiseAffine_of_nonpos hx

@[simp] lemma piecewiseLinear_of_pos {a b c x : ℝ} (hx : 0 < x) :
    piecewiseLinear a b c x = b * x + c := piecewiseAffine_of_pos hx

lemma piecewiseLinear_zero (a b c : ℝ) : piecewiseLinear a b c 0 = c := by simp

/-- Reflection `x ↦ -x` conjugates `piecewiseLinear a b c` to `piecewiseLinear b a (-c)`. -/
theorem piecewiseLinear_neg_conj (a b c x : ℝ) :
    -(piecewiseLinear a b c (-x)) = piecewiseLinear b a (-c) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [piecewiseLinear_of_pos (neg_pos.mpr hx), piecewiseLinear_of_nonpos hx.le]; ring
  · simp
  · rw [piecewiseLinear_of_nonpos (neg_nonpos.mpr hx.le), piecewiseLinear_of_pos hx]; ring

/-- For `a, b > 0`, `piecewiseLinear a b c` is strictly increasing on `ℝ`. -/
theorem piecewiseLinear_strictMono {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    StrictMono (piecewiseLinear a b c) := fun x y hxy ↦ by
  by_cases hy : y ≤ 0
  · rw [piecewiseLinear_of_nonpos (hxy.le.trans hy), piecewiseLinear_of_nonpos hy]; nlinarith
  · push Not at hy
    by_cases hx : x ≤ 0
    · rw [piecewiseLinear_of_nonpos hx, piecewiseLinear_of_pos hy]; nlinarith
    · push Not at hx
      rw [piecewiseLinear_of_pos hx, piecewiseLinear_of_pos hy]; nlinarith

/-- Two-sided bi-Lipschitz bound for `piecewiseLinear a b c` when `a, b > 0`. -/
theorem piecewiseLinear_biLipschitz {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    let C := max (max a b) (max a⁻¹ b⁻¹)
    0 < C ∧ ∀ x y : ℝ,
      C⁻¹ * dist x y ≤ dist (piecewiseLinear a b c x) (piecewiseLinear a b c y) ∧
        dist (piecewiseLinear a b c x) (piecewiseLinear a b c y) ≤ C * dist x y := by
  intro C
  have hCpos : 0 < C := lt_of_lt_of_le (lt_max_of_lt_left ha) (le_max_left _ _)
  have haC : a ≤ C := (le_max_left a b).trans (le_max_left _ _)
  have hbC : b ≤ C := (le_max_right a b).trans (le_max_left _ _)
  have hCa : C⁻¹ ≤ a :=
    (inv_le_comm₀ hCpos ha).mpr ((le_max_left a⁻¹ b⁻¹).trans (le_max_right _ _))
  have hCb : C⁻¹ ≤ b :=
    (inv_le_comm₀ hCpos hb).mpr ((le_max_right a⁻¹ b⁻¹).trans (le_max_right _ _))
  have hordered : ∀ {u v : ℝ}, u ≤ v →
      C⁻¹ * (v - u) ≤ piecewiseLinear a b c v - piecewiseLinear a b c u ∧
        piecewiseLinear a b c v - piecewiseLinear a b c u ≤ C * (v - u) := by
    intro u v huv
    by_cases hv : v ≤ 0
    · rw [piecewiseLinear_of_nonpos (huv.trans hv), piecewiseLinear_of_nonpos hv]
      have hvu : 0 ≤ v - u := sub_nonneg.mpr huv
      have hdiff : a * v + c - (a * u + c) = a * (v - u) := by ring
      rw [hdiff]
      exact ⟨mul_le_mul_of_nonneg_right hCa hvu, mul_le_mul_of_nonneg_right haC hvu⟩
    · push Not at hv
      by_cases hu : u ≤ 0
      · rw [piecewiseLinear_of_nonpos hu, piecewiseLinear_of_pos hv]
        have hdiff : b * v + c - (a * u + c) = b * v + a * (-u) := by ring
        rw [hdiff]
        constructor <;> nlinarith
      · push Not at hu
        rw [piecewiseLinear_of_pos hu, piecewiseLinear_of_pos hv]
        have hvu : 0 ≤ v - u := sub_nonneg.mpr huv
        have hdiff : b * v + c - (b * u + c) = b * (v - u) := by ring
        rw [hdiff]
        exact ⟨mul_le_mul_of_nonneg_right hCb hvu, mul_le_mul_of_nonneg_right hbC hvu⟩
  refine ⟨hCpos, fun x y ↦ ?_⟩
  rcases le_total x y with hxy | hyx
  · have hmono := (piecewiseLinear_strictMono ha hb c).monotone hxy
    rw [Real.dist_eq, Real.dist_eq, abs_sub_comm x y,
      abs_sub_comm (piecewiseLinear a b c x) (piecewiseLinear a b c y),
      abs_of_nonneg (sub_nonneg.mpr hxy), abs_of_nonneg (sub_nonneg.mpr hmono)]
    exact hordered hxy
  · have hmono := (piecewiseLinear_strictMono ha hb c).monotone hyx
    rw [dist_comm x y, dist_comm (piecewiseLinear a b c x) (piecewiseLinear a b c y),
      Real.dist_eq, Real.dist_eq, abs_sub_comm y x,
      abs_sub_comm (piecewiseLinear a b c y) (piecewiseLinear a b c x),
      abs_of_nonneg (sub_nonneg.mpr hyx), abs_of_nonneg (sub_nonneg.mpr hmono)]
    exact hordered hyx

/-- Bijection `ℝ ≃ ℝ` induced by `piecewiseLinear a b c` when `a, b > 0`. -/
@[expose] noncomputable def piecewiseLinearEquiv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    ℝ ≃ ℝ where
  toFun := piecewiseLinear a b c
  invFun y := if y ≤ c then a⁻¹ * (y - c) else b⁻¹ * (y - c)
  left_inv x := by
    by_cases hx : x ≤ 0
    · rw [piecewiseLinear_of_nonpos hx]
      dsimp only
      rw [ite_eq_left (by nlinarith), add_sub_cancel_right, inv_mul_cancel_left₀ ha.ne']
    · push Not at hx
      rw [piecewiseLinear_of_pos hx]
      dsimp only
      rw [ite_eq_right (by nlinarith), add_sub_cancel_right, inv_mul_cancel_left₀ hb.ne']
  right_inv y := by
    dsimp only
    by_cases hy : y ≤ c
    · have hle : a⁻¹ * (y - c) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ha.le)
        (sub_nonpos.mpr hy)
      rw [ite_eq_left hy, piecewiseLinear_of_nonpos hle, mul_inv_cancel_left₀ ha.ne',
        sub_add_cancel]
    · push Not at hy
      have hpos : 0 < b⁻¹ * (y - c) := mul_pos (inv_pos.mpr hb) (sub_pos.mpr hy)
      rw [ite_eq_right hy.not_ge, piecewiseLinear_of_pos hpos, mul_inv_cancel_left₀ hb.ne',
        sub_add_cancel]

lemma piecewiseLinearEquiv_apply {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c x : ℝ) :
    piecewiseLinearEquiv ha hb c x = piecewiseLinear a b c x := rfl

lemma piecewiseLinearEquiv_symm_apply {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c y : ℝ) :
    (piecewiseLinearEquiv ha hb c).symm y =
      if y ≤ c then a⁻¹ * (y - c) else b⁻¹ * (y - c) := rfl

private lemma piecewiseLinear_lipschitzWith_of_lt_one {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (_hb1 : b < 1) (c : ℝ) :
    LipschitzWith (Real.toNNReal (max a b)) (piecewiseLinear a b c) := by
  set r := max a b
  have hr0 : 0 ≤ r := le_max_of_le_left ha0.le
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal r hr0]
  have hord : ∀ {u v : ℝ}, u ≤ v →
      piecewiseLinear a b c v - piecewiseLinear a b c u ≤ r * (v - u) := by
    intro u v huv
    by_cases hv : v ≤ 0
    · rw [piecewiseLinear_of_nonpos (huv.trans hv), piecewiseLinear_of_nonpos hv]
      have hdiff : a * v + c - (a * u + c) = a * (v - u) := by ring
      rw [hdiff]; exact mul_le_mul_of_nonneg_right (le_max_left a b) (sub_nonneg.mpr huv)
    · push Not at hv
      by_cases hu : u ≤ 0
      · rw [piecewiseLinear_of_nonpos hu, piecewiseLinear_of_pos hv]
        have hdiff : b * v + c - (a * u + c) = b * v + a * (-u) := by ring
        rw [hdiff]; nlinarith [le_max_left a b, le_max_right a b]
      · push Not at hu
        rw [piecewiseLinear_of_pos hu, piecewiseLinear_of_pos hv]
        have hdiff : b * v + c - (b * u + c) = b * (v - u) := by ring
        rw [hdiff]; exact mul_le_mul_of_nonneg_right (le_max_right a b) (sub_nonneg.mpr huv)
  rcases le_total x y with hxy | hyx
  · rw [Real.dist_eq, Real.dist_eq, abs_sub_comm x y,
      abs_sub_comm (piecewiseLinear a b c x) (piecewiseLinear a b c y),
      abs_of_nonneg (sub_nonneg.mpr ((piecewiseLinear_strictMono ha0 hb0 c).monotone hxy)),
      abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hord hxy
  · rw [dist_comm x y, dist_comm (piecewiseLinear a b c x) (piecewiseLinear a b c y),
      Real.dist_eq, Real.dist_eq, abs_sub_comm y x,
      abs_sub_comm (piecewiseLinear a b c y) (piecewiseLinear a b c x),
      abs_of_nonneg (sub_nonneg.mpr ((piecewiseLinear_strictMono ha0 hb0 c).monotone hyx)),
      abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hord hyx

private lemma hasShadowingProp_of_contraction_equiv (e : ℝ ≃ ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hlip : LipschitzWith (Real.toNNReal r) e) :
    HasShadowingProp ({(e : ℝ → ℝ)} : Set (ℝ → ℝ)) .uniform .uniform ∧
      HasShadowingProp ({(e : ℝ → ℝ)} : Set (ℝ → ℝ)) .average .average := by
  let φ : ℤ → ℝ := fun k ↦ if k < 0 then 0 else r ^ k.toNat
  have hφ0 : ∀ k, 0 ≤ φ k := fun k ↦ by dsimp [φ]; split_ifs <;> positivity
  have hφsum : Summable φ := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨(summable_geometric_of_lt_one hr0 hr1).congr fun n ↦ ?_,
      (summable_of_ne_finset_zero (s := {0}) (f := fun n : ℕ ↦ φ (-(n : ℤ))) fun n hn ↦ by
        simp only [Finset.mem_singleton] at hn
        dsimp [φ]; exact ite_eq_left (by omega : -((n : ℤ)) < 0)).congr fun _ ↦ rfl⟩
    · dsimp [φ]; rw [ite_eq_right (not_lt.mpr (Nat.cast_nonneg n))]
  have hA : HasStrongSinglePerturbation ({(e : ℝ → ℝ)} : Set (ℝ → ℝ)) φ := by
    rw [hasStrongSinglePerturbation_iff]
    refine ⟨hφ0, fun t₀ y hy ↦ ?_⟩
    let x : ℤ → ℝ := fun k ↦
      if k < t₀ then y k else (e : ℝ → ℝ)^[((k - t₀).toNat)] (e (y (t₀ - 1)))
    refine ⟨x, isTrajectory_singleton_iff.mpr fun k ↦ ?_,
      approximatesStrongly_iff.mpr fun k ↦ ?_⟩
    · by_cases hk : k + 1 < t₀
      · have hk0 : k < t₀ := by omega
        dsimp [x]; rw [ite_eq_left hk, ite_eq_left hk0]
        have hnot : k ∉ perturbationSet ({(e : ℝ → ℝ)} : Set (ℝ → ℝ)) y := by
          simp [hy, show k ≠ t₀ - 1 by omega]
        rw [notMem_perturbationSet_iff, stepGap_singleton, dist_eq_zero] at hnot
        exact hnot.symm
      · push Not at hk
        by_cases hk0 : k < t₀
        · have heq : k = t₀ - 1 := by omega
          subst heq
          dsimp [x]; rw [ite_eq_right (show ¬ t₀ - 1 + 1 < t₀ by omega),
            ite_eq_left (show t₀ - 1 < t₀ by omega),
            show t₀ - 1 + 1 - t₀ = 0 by omega, Int.toNat_zero, Function.iterate_zero, id_eq]
        · push Not at hk0
          dsimp [x]; rw [ite_eq_right (not_lt.mpr (by omega)), ite_eq_right (not_lt.mpr hk0)]
          have htoNat : (k + 1 - t₀).toNat = (k - t₀).toNat + 1 := by omega
          rw [htoNat, Function.iterate_succ_apply']
    · by_cases hk : k < t₀
      · dsimp [x, φ]; rw [ite_eq_left hk, dist_self, ite_eq_left (by omega), zero_mul]
      · push Not at hk
        have hy_iter : ∀ m : ℕ, y (t₀ + m) = (e : ℝ → ℝ)^[m] (y t₀) := by
          intro m; induction m with
          | zero => simp
          | succ m ih =>
            have hnot : t₀ + (m : ℤ) ∉ perturbationSet ({(e : ℝ → ℝ)} : Set (ℝ → ℝ)) y := by
              simp [hy, show t₀ + (m : ℤ) ≠ t₀ - 1 by omega]
            rw [notMem_perturbationSet_iff, stepGap_singleton, dist_eq_zero] at hnot
            rw [show t₀ + ((m + 1 : ℕ) : ℤ) = t₀ + (m : ℤ) + 1 by push_cast; ring,
              ← hnot, ih, Function.iterate_succ_apply']
        have hk_eq : t₀ + ((k - t₀).toNat : ℤ) = k := by omega
        have hyk : y k = (e : ℝ → ℝ)^[((k - t₀).toNat)] (y t₀) := by
          calc y k = y (t₀ + ((k - t₀).toNat : ℤ)) := congrArg y hk_eq.symm
            _ = (e : ℝ → ℝ)^[((k - t₀).toNat)] (y t₀) := hy_iter (k - t₀).toNat
        dsimp [x, φ]; rw [ite_eq_right (not_lt.mpr hk), ite_eq_right (not_lt.mpr (by omega)),
          hyk, stepGap_singleton]
        have hiter := (hlip.iterate (k - t₀).toNat).dist_le_mul (e (y (t₀ - 1))) (y t₀)
        rwa [NNReal.coe_pow, Real.coe_toNNReal r hr0] at hiter
  exact hA.hasShadowingProp_uniform_and_average (singleton_nonempty _)
    (fun z ↦ ⟨e.symm z, mem_stepSet_iff.mpr ⟨(e : ℝ → ℝ), mem_singleton _, e.apply_symm_apply z⟩⟩)
    (isClosed_stepRel_of_finite_continuous (finite_singleton _)
      fun g hg ↦ by rw [mem_singleton_iff.mp hg]; exact hlip.continuous)
    hφsum

/-- Contracting regime of Proposition `\ref{p:p-lin}`: if `0 < a < 1` and `0 < b < 1`, then
`{piecewiseLinear a b c}` satisfies both `(U, U)`- and `(A, A)`-shadowing. -/
theorem piecewiseLinear_shadowing_of_lt_one {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) (c : ℝ) :
    HasShadowingProp ({piecewiseLinear a b c} : Set (ℝ → ℝ)) .uniform .uniform ∧
      HasShadowingProp ({piecewiseLinear a b c} : Set (ℝ → ℝ)) .average .average :=
  hasShadowingProp_of_contraction_equiv (piecewiseLinearEquiv ha0 hb0 c)
    (le_max_of_le_left ha0.le) (max_lt ha1 hb1)
    (piecewiseLinear_lipschitzWith_of_lt_one ha0 ha1 hb0 hb1 c)

/-- Expanding regime of Proposition `\ref{p:p-lin}`: if `1 < a` and `1 < b`, then
`{piecewiseLinear a b c}` satisfies both `(U, U)`- and `(A, A)`-shadowing. -/
theorem piecewiseLinear_shadowing_of_gt_one {a b : ℝ} (ha : 1 < a) (hb : 1 < b) (c : ℝ) :
    HasShadowingProp ({piecewiseLinear a b c} : Set (ℝ → ℝ)) .uniform .uniform ∧
      HasShadowingProp ({piecewiseLinear a b c} : Set (ℝ → ℝ)) .average .average := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hb0 : 0 < b := zero_lt_one.trans hb
  let e := piecewiseLinearEquiv ha0 hb0 c
  let r := max a⁻¹ b⁻¹
  have hr0 : 0 ≤ r := le_max_of_le_left (inv_nonneg.mpr ha0.le)
  have hr1 : r < 1 := max_lt (inv_lt_one_of_one_lt₀ ha) (inv_lt_one_of_one_lt₀ hb)
  have hsymm_lip : LipschitzWith (Real.toNNReal r) (e.symm : ℝ → ℝ) := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [Real.coe_toNNReal r hr0]
    have hord : ∀ {w₁ w₂ : ℝ}, w₁ ≤ w₂ →
        e.symm w₁ ≤ e.symm w₂ ∧ e.symm w₂ - e.symm w₁ ≤ r * (w₂ - w₁) := by
      intro w₁ w₂ hw
      dsimp only [e, piecewiseLinearEquiv, Equiv.coe_fn_symm_mk]
      by_cases hw₂ : w₂ ≤ c
      · have hw₁ : w₁ ≤ c := hw.trans hw₂
        rw [ite_eq_left hw₁, ite_eq_left hw₂]
        have ha_le_r : a⁻¹ ≤ r := le_max_left _ _
        have hdiff : a⁻¹ * (w₂ - c) - a⁻¹ * (w₁ - c) = a⁻¹ * (w₂ - w₁) := by ring
        rw [hdiff]
        exact ⟨mul_le_mul_of_nonneg_left (sub_le_sub_right hw c) (inv_nonneg.mpr ha0.le),
          mul_le_mul_of_nonneg_right ha_le_r (sub_nonneg.mpr hw)⟩
      · push Not at hw₂
        by_cases hw₁ : w₁ ≤ c
        · rw [ite_eq_left hw₁, ite_eq_right hw₂.not_ge]
          have h1 : a⁻¹ * (w₁ - c) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ha0.le) (sub_nonpos.mpr hw₁)
          have h2 : 0 ≤ b⁻¹ * (w₂ - c) :=
            mul_nonneg (inv_nonneg.mpr hb0.le) (sub_nonneg.mpr hw₂.le)
          have ha_le_r : a⁻¹ ≤ r := le_max_left _ _
          have hb_le_r : b⁻¹ ≤ r := le_max_right _ _
          have hdiff : b⁻¹ * (w₂ - c) - a⁻¹ * (w₁ - c) = b⁻¹ * (w₂ - c) + a⁻¹ * (c - w₁) := by ring
          refine ⟨h1.trans h2, ?_⟩
          rw [hdiff]; nlinarith
        · push Not at hw₁
          rw [ite_eq_right hw₁.not_ge, ite_eq_right hw₂.not_ge]
          have hb_le_r : b⁻¹ ≤ r := le_max_right _ _
          have hdiff : b⁻¹ * (w₂ - c) - b⁻¹ * (w₁ - c) = b⁻¹ * (w₂ - w₁) := by ring
          rw [hdiff]
          exact ⟨mul_le_mul_of_nonneg_left (sub_le_sub_right hw c) (inv_nonneg.mpr hb0.le),
            mul_le_mul_of_nonneg_right hb_le_r (sub_nonneg.mpr hw)⟩
    rcases le_total u v with huv | hvu
    · obtain ⟨hmono, hle⟩ := hord huv
      rw [Real.dist_eq, Real.dist_eq, abs_sub_comm u v, abs_sub_comm (e.symm u) (e.symm v),
        abs_of_nonneg (sub_nonneg.mpr hmono), abs_of_nonneg (sub_nonneg.mpr huv)]
      exact hle
    · obtain ⟨hmono, hle⟩ := hord hvu
      rw [dist_comm u v, dist_comm (e.symm u) (e.symm v), Real.dist_eq, Real.dist_eq,
        abs_sub_comm v u, abs_sub_comm (e.symm v) (e.symm u),
        abs_of_nonneg (sub_nonneg.mpr hmono), abs_of_nonneg (sub_nonneg.mpr hvu)]
      exact hle
  have hinv_shad := hasShadowingProp_of_contraction_equiv e.symm hr0 hr1 hsymm_lip
  obtain ⟨hCpos, hbi⟩ := piecewiseLinear_biLipschitz ha0 hb0 c
  exact ⟨(hasShadowingProp_inv_iff_of_biLipschitz hCpos hbi .uniform .uniform).mpr hinv_shad.1,
    (hasShadowingProp_inv_iff_of_biLipschitz hCpos hbi .average .average).mpr hinv_shad.2⟩

lemma pseudo_uniform_and_average_of_single_le {f : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) {y : ℤ → ℝ}
    {t₀ : ℤ} (ht₀ : perturbationSet ({f} : Set (ℝ → ℝ)) y = {t₀})
    (hgap : stepGap ({f} : Set (ℝ → ℝ)) (y t₀) (y (t₀ + 1)) ≤ ε) :
    IsPseudoTrajectory ({f} : Set (ℝ → ℝ)) .uniform ε y ∧
      IsPseudoTrajectory ({f} : Set (ℝ → ℝ)) .average ε y := by
  have hS : IsPseudoTrajectory ({f} : Set (ℝ → ℝ)) .single ε y :=
    isPseudoTrajectory_single_iff.mpr ⟨t₀, ht₀⟩
  refine ⟨isPseudoTrajectory_uniform_iff.mpr fun k ↦ ?_, hS.average_of_single hε.le⟩
  by_cases hk : k = t₀
  · subst hk; exact hgap
  · have hnot : k ∉ perturbationSet ({f} : Set (ℝ → ℝ)) y := by simp [ht₀, hk]
    rw [notMem_perturbationSet_iff] at hnot
    linarith [stepGap_nonneg ({f} : Set (ℝ → ℝ)) (y k) (y (k + 1))]

lemma not_shadows_of_tendsto_atTop {x y : ℤ → ℝ}
    (hdiv : Tendsto (fun n : ℕ ↦ dist (x n) (y n)) atTop atTop ∨
      Tendsto (fun n : ℕ ↦ dist (x (-(n : ℤ))) (y (-(n : ℤ)))) atTop atTop) :
    ¬ Shadows .uniform 1 x y ∧ ¬ Shadows .average 1 x y := by
  refine ⟨fun hu ↦ ?_, fun ha ↦ ?_⟩
  · rw [shadows_uniform_iff] at hu
    rcases hdiv with hpos | hneg
    · rcases eventually_atTop.mp (tendsto_atTop.mp hpos 2) with ⟨N, hN⟩
      linarith [hN N le_rfl, hu N]
    · rcases eventually_atTop.mp (tendsto_atTop.mp hneg 2) with ⟨N, hN⟩
      linarith [hN N le_rfl, hu (-(N : ℤ))]
  · have htwo : ∀ᶠ N : ℕ in atTop, 2 ≤ twoSidedWindowAvg (fun k ↦ dist (x k) (y k)) N := by
      rw [eventually_atTop]
      rcases hdiv with hpos | hneg
      · rcases eventually_atTop.mp (tendsto_atTop.mp hpos 10) with ⟨M, hM⟩
        refine ⟨2 * M + 2, fun N hN ↦ ?_⟩
        let S : Finset ℤ := Finset.Icc (M : ℤ) (N : ℤ)
        have hcard : ((S.card : ℕ) : ℝ) = (N : ℝ) - (M : ℝ) + 1 := by
          have hc : S.card = N - M + 1 := by dsimp [S]; rw [Int.card_Icc]; omega
          rw [hc]; push_cast [show M ≤ N by omega]; ring
        have hsum : (10 : ℝ) * ((N : ℝ) - (M : ℝ) + 1) ≤
            ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), dist (x k) (y k) := by
          calc (10 : ℝ) * ((N : ℝ) - (M : ℝ) + 1)
              = ∑ _ ∈ S, (10 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
            _ ≤ ∑ k ∈ S, dist (x k) (y k) := Finset.sum_le_sum fun k hk ↦ by
                simp only [S, Finset.mem_Icc] at hk
                have hk_eq : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg (by omega)
                rw [← hk_eq]; exact hM k.toNat (by omega)
            _ ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), dist (x k) (y k) :=
                Finset.sum_le_sum_of_subset_of_nonneg
                  (fun k hk ↦ by simp only [S, Finset.mem_Icc] at hk ⊢; omega)
                  (fun _ _ _ ↦ dist_nonneg)
        rw [twoSidedWindowAvg_def, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (N : ℝ) + 1)]
        have hMN : (M : ℝ) ≤ ((N : ℝ) - 2) / 2 := by
          have : 2 * (M : ℝ) + 2 ≤ (N : ℝ) := by exact_mod_cast hN
          linarith
        linarith
      · rcases eventually_atTop.mp (tendsto_atTop.mp hneg 10) with ⟨M, hM⟩
        refine ⟨2 * M + 2, fun N hN ↦ ?_⟩
        let S : Finset ℤ := Finset.Icc (-(N : ℤ)) (-(M : ℤ))
        have hcard : ((S.card : ℕ) : ℝ) = (N : ℝ) - (M : ℝ) + 1 := by
          have hc : S.card = N - M + 1 := by dsimp [S]; rw [Int.card_Icc]; omega
          rw [hc]; push_cast [show M ≤ N by omega]; ring
        have hsum : (10 : ℝ) * ((N : ℝ) - (M : ℝ) + 1) ≤
            ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), dist (x k) (y k) := by
          calc (10 : ℝ) * ((N : ℝ) - (M : ℝ) + 1)
              = ∑ _ ∈ S, (10 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
            _ ≤ ∑ k ∈ S, dist (x k) (y k) := Finset.sum_le_sum fun k hk ↦ by
                simp only [S, Finset.mem_Icc] at hk
                have hk_eq : -(((-k).toNat : ℕ) : ℤ) = k := by
                  rw [Int.toNat_of_nonneg (by omega), neg_neg]
                rw [← hk_eq]; exact hM (-k).toNat (by omega)
            _ ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), dist (x k) (y k) :=
                Finset.sum_le_sum_of_subset_of_nonneg
                  (fun k hk ↦ by simp only [S, Finset.mem_Icc] at hk ⊢; omega)
                  (fun _ _ _ ↦ dist_nonneg)
        rw [twoSidedWindowAvg_def, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (N : ℝ) + 1)]
        have hMN : (M : ℝ) ≤ ((N : ℝ) - 2) / 2 := by
          have : 2 * (M : ℝ) + 2 ≤ (N : ℝ) := by exact_mod_cast hN
          linarith
        linarith
    rcases ((shadows_average_iff.mp ha).eventually_le_of_gt (by norm_num : (1 : ℝ) < 3 / 2)
      |>.and htwo).exists with ⟨N, hle, hge⟩
    linarith

lemma tendsto_const_add_natCast_mul_atTop {d : ℝ} (hd : 0 < d) (u : ℝ) :
    Tendsto (fun n : ℕ ↦ u + (n : ℝ) * d) atTop atTop :=
  tendsto_atTop_add_const_left atTop u ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hd)

lemma tendsto_const_add_mul_pow_atTop {r : ℝ} (hr : 1 < r) {d : ℝ} (hd : 0 < d) (u : ℝ) :
    Tendsto (fun n : ℕ ↦ u + d * r ^ n) atTop atTop :=
  tendsto_atTop_add_const_left atTop u
    ((tendsto_pow_atTop_atTop_of_one_lt hr).const_mul_atTop hd)

lemma tendsto_abs_const_add_natCast_mul_atTop {d : ℝ} (hd : 0 < d) (u : ℝ) :
    Tendsto (fun n : ℕ ↦ |u + (n : ℝ) * d|) atTop atTop :=
  tendsto_atTop_mono (fun _ ↦ le_abs_self _) (tendsto_const_add_natCast_mul_atTop hd u)

lemma tendsto_abs_const_add_mul_pow_atTop {r : ℝ} (hr : 1 < r) {d : ℝ} (hd : 0 < d)
    (u : ℝ) : Tendsto (fun n : ℕ ↦ |u + d * r ^ n|) atTop atTop :=
  tendsto_atTop_mono (fun _ ↦ le_abs_self _) (tendsto_const_add_mul_pow_atTop hr hd u)

/-- Non-shadowable unit-right-slope case (`b = 1`) of Proposition `\ref{p:p-lin}`. -/
theorem not_piecewiseLinear_shadowing_of_b_eq_one {a c : ℝ} (ha : 0 < a) :
    ¬ HasShadowingProp ({piecewiseLinear a 1 c} : Set (ℝ → ℝ)) .uniform .uniform ∧
      ¬ HasShadowingProp ({piecewiseLinear a 1 c} : Set (ℝ → ℝ)) .average .average := by
  let e := piecewiseLinearEquiv ha zero_lt_one c
  by_cases hc : 0 ≤ c
  · have hex : ∀ ε > 0, ∃ y : ℤ → ℝ,
        IsPseudoTrajectory ({piecewiseLinear a 1 c} : Set (ℝ → ℝ)) .uniform ε y ∧
        IsPseudoTrajectory ({piecewiseLinear a 1 c} : Set (ℝ → ℝ)) .average ε y ∧
        ∀ x : ℤ → ℝ, IsTrajectory ({piecewiseLinear a 1 c} : Set (ℝ → ℝ)) x →
          ¬ Shadows .uniform 1 x y ∧ ¬ Shadows .average 1 x y := by
      intro ε hε
      let y : ℤ → ℝ := fun k ↦
        if 0 ≤ k then 1 + (k.toNat : ℝ) * (c + ε) else (e.symm)^[(-k).toNat] 1
      have hy_nonneg : ∀ n : ℕ, y (n : ℤ) = 1 + (n : ℝ) * (c + ε) := fun n ↦ by
        simp [y]
      have hy_pos : ∀ n : ℕ, 0 < y (n : ℤ) := fun n ↦ by
        rw [hy_nonneg]
        have : 0 ≤ (n : ℝ) * (c + ε) := by positivity
        linarith
      have hy_u : IsPseudoTrajectory ({piecewiseLinear a 1 c} : Set (ℝ → ℝ)) .uniform ε y := by
        rw [isPseudoTrajectory_uniform_iff]; intro k; rw [stepGap_singleton]
        by_cases hk : 0 ≤ k
        · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
          have h1 : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [h1, hy_nonneg n, hy_nonneg (n + 1), piecewiseLinear_of_pos (by
            have : 0 ≤ (n : ℝ) * (c + ε) := by positivity
            linarith), Real.dist_eq]
          have hdiff : 1 * (1 + (n : ℝ) * (c + ε)) + c - (1 + ((n + 1 : ℕ) : ℝ) * (c + ε)) =
              -ε := by push_cast; ring
          rw [hdiff, abs_neg, abs_of_pos hε]
        · push Not at hk
          have hk1 : (-k).toNat = (-(k + 1)).toNat + 1 := by omega
          have hyk : y k = e.symm (y (k + 1)) := by
            by_cases hk0 : k + 1 = 0
            · have heq : k = -1 := by omega
              subst heq; simp [y]
            · dsimp [y]; rw [ite_eq_right (not_le.mpr hk),
                ite_eq_right (show ¬ 0 ≤ k + 1 by omega), hk1, Function.iterate_succ_apply']
          have heq : piecewiseLinear a 1 c (e.symm (y (k + 1))) = e (e.symm (y (k + 1))) := rfl
          rw [hyk, heq, e.apply_symm_apply, dist_self]
          exact hε.le
      refine ⟨y, hy_u, hy_u.average_of_uniform hε.le, fun x hx ↦ ?_⟩
      rw [isTrajectory_singleton_iff] at hx
      refine not_shadows_of_tendsto_atTop (Or.inl ?_)
      have hpos_tail : ∀ K : ℕ, 0 < x (K : ℤ) →
          Tendsto (fun n : ℕ ↦ dist (x (n : ℤ)) (y (n : ℤ))) atTop atTop := by
        intro K hK
        have hx_eq : ∀ k : ℕ, x ((k + K : ℕ) : ℤ) = x (K : ℤ) + (k : ℝ) * c := by
          intro k; induction k with
          | zero => simp
          | succ k ih =>
            have hxk_pos : 0 < x ((k + K : ℕ) : ℤ) := by rw [ih]; positivity
            rw [show ((k + 1 + K : ℕ) : ℤ) = ((k + K : ℕ) : ℤ) + 1 by push_cast; ring, hx,
              piecewiseLinear_of_pos hxk_pos, ih]
            push_cast; ring
        rw [← tendsto_add_atTop_iff_nat K]
        refine (tendsto_abs_const_add_natCast_mul_atTop hε
          (1 + (K : ℝ) * (c + ε) - x (K : ℤ))).congr fun k ↦ ?_
        rw [Real.dist_eq, hx_eq k, hy_nonneg (k + K)]
        have hdiff : x (K : ℤ) + (k : ℝ) * c - (1 + ((k + K : ℕ) : ℝ) * (c + ε)) =
            -(1 + (K : ℝ) * (c + ε) - x (K : ℤ) + (k : ℝ) * ε) := by push_cast; ring
        rw [hdiff, abs_neg]
      by_cases hex_pos : ∃ K : ℕ, 0 < x (K : ℤ)
      · rcases hex_pos with ⟨K, hK⟩
        exact hpos_tail K hK
      · push Not at hex_pos
        refine tendsto_atTop_mono (fun n ↦ ?_)
          (tendsto_const_add_natCast_mul_atTop (by positivity : 0 < c + ε) 1)
        rw [Real.dist_eq, abs_of_nonpos (by linarith [hex_pos n, hy_pos n]), hy_nonneg]
        linarith [hex_pos n]
    refine ⟨fun hu ↦ ?_, fun ha ↦ ?_⟩
    · rcases hasShadowingProp_iff.mp hu 1 zero_lt_one with ⟨ε, hε, H⟩
      rcases hex ε hε with ⟨y, hy_u, _, hcontra⟩
      rcases H y hy_u with ⟨x, hx, hshad⟩
      exact (hcontra x hx).1 hshad
    · rcases hasShadowingProp_iff.mp ha 1 zero_lt_one with ⟨ε, hε, H⟩
      rcases hex ε hε with ⟨y, _, hy_a, hcontra⟩
      rcases H y hy_a with ⟨x, hx, hshad⟩
      exact (hcontra x hx).2 hshad
  · push Not at hc
    have hc_pos : 0 < -c := neg_pos.mpr hc
    have hex : ∀ ε > 0, ∃ y : ℤ → ℝ,
        IsPseudoTrajectory ({piecewiseLinear a 1 c} : Set (ℝ → ℝ)) .uniform ε y ∧
        IsPseudoTrajectory ({piecewiseLinear a 1 c} : Set (ℝ → ℝ)) .average ε y ∧
        ∀ x : ℤ → ℝ, IsTrajectory ({piecewiseLinear a 1 c} : Set (ℝ → ℝ)) x →
          ¬ Shadows .uniform 1 x y ∧ ¬ Shadows .average 1 x y := by
      intro ε hε
      let y : ℤ → ℝ := fun k ↦
        if 0 ≤ k then (piecewiseLinear a 1 c)^[k.toNat] 1 else 1 + ((-k).toNat : ℝ) * (-c + ε)
      have hy_neg : ∀ m : ℕ, 1 ≤ m → y (-(m : ℤ)) = 1 + (m : ℝ) * (-c + ε) := fun m hm ↦ by
        dsimp [y]; rw [ite_eq_right (by omega), show (-(-(m : ℤ))).toNat = m by omega]
      have hy_pos_neg : ∀ m : ℕ, 0 < y (-(m : ℤ)) := fun m ↦ by
        rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm1
        · simp [y]
        · rw [hy_neg m hm1]; positivity
      have hy_u : IsPseudoTrajectory ({piecewiseLinear a 1 c} : Set (ℝ → ℝ)) .uniform ε y := by
        rw [isPseudoTrajectory_uniform_iff]; intro k; rw [stepGap_singleton]
        by_cases hk : 0 ≤ k
        · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
          have h1 : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
          have hyn : y (n : ℤ) = (piecewiseLinear a 1 c)^[n] 1 := by simp [y]
          have hyn1 : y ((n + 1 : ℕ) : ℤ) = (piecewiseLinear a 1 c)^[n + 1] 1 := by
            dsimp [y]; split_ifs
            · rfl
            · omega
          rw [h1, hyn, hyn1, Function.iterate_succ_apply', dist_self]
          exact hε.le
        · push Not at hk
          obtain ⟨m, rfl⟩ := Int.eq_negSucc_of_lt_zero hk
          have hpos : 0 < y (Int.negSucc m) := by
            have heq : Int.negSucc m = -((m + 1 : ℕ) : ℤ) := by omega
            rw [heq]; exact hy_pos_neg (m + 1)
          rw [piecewiseLinear_of_pos hpos, Real.dist_eq]
          cases m with
          | zero =>
            have h0 : (Int.negSucc 0 : ℤ) + 1 = 0 := rfl
            have hym1 : y (Int.negSucc 0) = 1 + 1 * (-c + ε) := by
              simpa using hy_neg 1 le_rfl
            have hy0 : y 0 = 1 := by simp [y]
            rw [h0, hym1, hy0]
            have hdiff : 1 * (1 + 1 * (-c + ε)) + c - 1 = ε := by ring
            rw [hdiff, abs_of_pos hε]
          | succ m =>
            have h1 : Int.negSucc (m + 1) = -((m + 2 : ℕ) : ℤ) := by omega
            have h2 : (-((m + 2 : ℕ) : ℤ)) + 1 = -((m + 1 : ℕ) : ℤ) := by push_cast; ring
            rw [h1, h2, hy_neg (m + 2) (by omega), hy_neg (m + 1) (by omega)]
            have hdiff : 1 * (1 + ((m + 2 : ℕ) : ℝ) * (-c + ε)) + c -
                (1 + ((m + 1 : ℕ) : ℝ) * (-c + ε)) = ε := by push_cast; ring
            rw [hdiff, abs_of_pos hε]
      refine ⟨y, hy_u, hy_u.average_of_uniform hε.le, fun x hx ↦ ?_⟩
      rw [isTrajectory_singleton_iff] at hx
      refine not_shadows_of_tendsto_atTop (Or.inr ?_)
      have hpos_tail : ∀ K : ℕ, (∀ k : ℕ, 0 < x (-((K + k : ℕ) : ℤ))) →
          Tendsto (fun m : ℕ ↦ dist (x (-(m : ℤ))) (y (-(m : ℤ)))) atTop atTop := by
        intro K hK
        have hx_eq : ∀ k : ℕ, x (-((K + k : ℕ) : ℤ)) = x (-(K : ℤ)) + (k : ℝ) * (-c) := by
          intro k; induction k with
          | zero => simp
          | succ k ih =>
            have hstep := hx (-((K + (k + 1) : ℕ) : ℤ))
            rw [show -((K + (k + 1) : ℕ) : ℤ) + 1 = -((K + k : ℕ) : ℤ) by push_cast; ring,
              piecewiseLinear_of_pos (hK (k + 1)), ih] at hstep
            push_cast at hstep ⊢; linarith
        rw [← tendsto_add_atTop_iff_nat (K + 1)]
        refine (tendsto_abs_const_add_natCast_mul_atTop hε
          (1 - x (-(K : ℤ)) + ((K + 1 : ℕ) : ℝ) * (-c + ε) + c)).congr fun k ↦ ?_
        have hidx : k + (K + 1) = K + (k + 1) := by omega
        have hidx2 : K + 1 + k = K + (k + 1) := by omega
        rw [hidx, Real.dist_eq, hx_eq (k + 1), ← hidx2, hy_neg (K + 1 + k) (by omega)]
        have hdiff : x (-(K : ℤ)) + ((k + 1 : ℕ) : ℝ) * (-c) -
            (1 + ((K + 1 + k : ℕ) : ℝ) * (-c + ε)) =
            -(1 - x (-(K : ℤ)) + ((K + 1 : ℕ) : ℝ) * (-c + ε) + c + (k : ℝ) * ε) := by
          push_cast; ring
        rw [hdiff, abs_neg]
      by_cases hex_pos : ∃ K : ℕ, 0 < x (-(K : ℤ))
      · rcases hex_pos with ⟨K, hK⟩
        refine hpos_tail K fun k ↦ ?_
        induction k with
        | zero => simpa using hK
        | succ k ih =>
          by_contra hle; push Not at hle
          have hstep := hx (-((K + (k + 1) : ℕ) : ℤ))
          rw [show -((K + (k + 1) : ℕ) : ℤ) + 1 = -((K + k : ℕ) : ℤ) by push_cast; ring,
            piecewiseLinear_of_nonpos hle] at hstep
          have hax : a * x (-((K + (k + 1) : ℕ) : ℤ)) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos ha.le hle
          linarith
      · push Not at hex_pos
        rw [← tendsto_add_atTop_iff_nat 1]
        refine tendsto_atTop_mono (fun k ↦ ?_)
          (tendsto_const_add_natCast_mul_atTop (by positivity : 0 < -c + ε)
            (1 + (1 : ℝ) * (-c + ε)))
        rw [Real.dist_eq,
          abs_of_nonpos (by linarith [hex_pos (k + 1), hy_pos_neg (k + 1)]),
          hy_neg (k + 1) (by omega)]
        have hlin : 1 + (1 : ℝ) * (-c + ε) + (k : ℝ) * (-c + ε) =
            1 + ((k + 1 : ℕ) : ℝ) * (-c + ε) := by push_cast; ring
        linarith [hex_pos (k + 1)]
    refine ⟨fun hu ↦ ?_, fun ha ↦ ?_⟩
    · rcases hasShadowingProp_iff.mp hu 1 zero_lt_one with ⟨ε, hε, H⟩
      rcases hex ε hε with ⟨y, hy_u, _, hcontra⟩
      rcases H y hy_u with ⟨x, hx, hshad⟩
      exact (hcontra x hx).1 hshad
    · rcases hasShadowingProp_iff.mp ha 1 zero_lt_one with ⟨ε, hε, H⟩
      rcases hex ε hε with ⟨y, _, hy_a, hcontra⟩
      rcases H y hy_a with ⟨x, hx, hshad⟩
      exact (hcontra x hx).2 hshad

lemma hasShadowingProp_piecewiseLinear_swap_iff (a b c : ℝ) (α : PseudoType)
    (β : ShadowType) :
    HasShadowingProp ({piecewiseLinear a b c} : Set (ℝ → ℝ)) α β ↔
      HasShadowingProp ({piecewiseLinear b a (-c)} : Set (ℝ → ℝ)) α β :=
  hasShadowingProp_iff_of_commonUniformConjugacy (singleton_nonempty _) (singleton_nonempty _)
    (Homeomorph.neg ℝ)
    (fun g hg ↦ ⟨piecewiseLinear b a (-c), mem_singleton _, fun x ↦ by
      rw [mem_singleton_iff.mp hg]; simp only [Homeomorph.coe_neg]
      have h := piecewiseLinear_neg_conj a b c (-x); rwa [neg_neg] at h⟩)
    (fun f hf ↦ ⟨piecewiseLinear a b c, mem_singleton _, fun x ↦ by
      rw [mem_singleton_iff.mp hf]; simp only [Homeomorph.coe_neg]
      have h := piecewiseLinear_neg_conj a b c (-x); rwa [neg_neg] at h⟩)
    one_pos
    (fun x x' ↦ by
      simp only [inv_one, one_mul, Homeomorph.coe_neg, dist_neg_neg]; exact ⟨le_rfl, le_rfl⟩)
    α β

/-- Non-shadowable unit-left-slope case (`a = 1`) of Proposition `\ref{p:p-lin}`. -/
theorem not_piecewiseLinear_shadowing_of_a_eq_one {b c : ℝ} (hb : 0 < b) :
    ¬ HasShadowingProp ({piecewiseLinear 1 b c} : Set (ℝ → ℝ)) .uniform .uniform ∧
      ¬ HasShadowingProp ({piecewiseLinear 1 b c} : Set (ℝ → ℝ)) .average .average := by
  have h := not_piecewiseLinear_shadowing_of_b_eq_one (c := -c) hb
  exact ⟨fun hu ↦ h.1 ((hasShadowingProp_piecewiseLinear_swap_iff 1 b c .uniform .uniform).mp hu),
    fun ha ↦ h.2 ((hasShadowingProp_piecewiseLinear_swap_iff 1 b c .average .average).mp ha)⟩

end PiecewiseLinear

end Papers.arxiv_2501_00834
