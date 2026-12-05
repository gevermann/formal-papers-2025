module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ellen H. Fukuda, Satoru Iwata, Itsuki
   Nakagawa, "Biobjective optimization with M-convex functions", arXiv:2507.23423,
   https://arxiv.org/abs/2507.23423, DOI: https://doi.org/10.1007/s10107-026-02393-7. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_23423.Defs

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Biobjective Optimization with M-Convex and Binary Linear Functions (`MBB`)

Formalizes Section 4 of Ellen H. Fukuda, Satoru Iwata, and Itsuki Nakagawa,
*"Biobjective optimization with M-convex functions"* (`arXiv:2507.23423`):
- Dummy transition symbol elimination (`mConvex_no_none_transition`,
  `IsTransition.exists_some_of_isMConvex`).
- Restricted minimum transitions (`prop_MBB`, `IsRestrictedTransition`,
  `IsRestrictedMinTransition`, `exists_isRestrictedMinTransition`, `mbb_restricted_min_cost_eq`).
- Algorithm `MBB` (`MBBTraj`, `MBBTraj.mem_optSliceSet`,
  `MBBTraj.isSupportedBiobjEfficient_of_mem_emittedPoints`,
  `MBBTraj.emittedValues_eq_paretoOptimalValues`, `MBBTraj.card_posSupp_add_steps_eq`).
- Erratum witness (`algorithm_MBB_loop_incomplete_erratum`).

## Source correspondence

Anchored to `main_paper.tex` (`arXiv:2507.23423`), Section 4: Proposition 4.1 and Algorithm 2.

## Formalization Notes

Algorithm 2 (`\label{alg:MBB}`, lines 814–825) omits the post-loop emission `(h(x), \underline{k})`
after `while k > \underline{k}`; see `README.md#formalization-notes` and
`algorithm_MBB_loop_incomplete_erratum`.
-/

public section

namespace Papers.arxiv_2507_23423

open DiscreteConvex Multiobjective

/-! ### Elimination of the dummy transition symbol for M-convex functions -/

section DummyElimination

variable {E : Type*}

/-- For an M-convex function `h`, no transition `(u, none)` (using the dummy symbol `z`) exists
from any `x ∈ effDom h`. -/
theorem mConvex_no_none_transition [Finite E] [DecidableEq E] {h : (E → ℤ) → WithTop ℝ}
    (hh : IsMConvex h) {b : E → ℤ} {x : E → ℤ} (hx : x ∈ effDom h) (u : E) :
    ¬ IsTransition h b x u none := by
  cases nonempty_fintype E
  intro ht
  have hsum := hh.isMConvexSet_effDom.sum_eq hx ht.mem_effDom
  simp only [transVec_none, add_zero, Pi.sub_apply, Finset.sum_sub_distrib,
    singleVec_def, Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte] at hsum
  omega

/-- Every transition `(u, v)` from `x ∈ effDom h` for an M-convex function `h` uses a genuine
zero-weight element `v = some e` with `e ∈ zeroIndexSet b`. -/
theorem IsTransition.exists_some_of_isMConvex [Finite E] [DecidableEq E]
    {h : (E → ℤ) → WithTop ℝ} (hh : IsMConvex h) {b : E → ℤ} {x : E → ℤ} (hx : x ∈ effDom h)
    {u : E} {v : Option E} (ht : IsTransition h b x u v) :
    ∃ e : E, v = some e ∧ e ∈ zeroIndexSet b := by
  cases v with
  | none => exact (mConvex_no_none_transition hh hx u ht).elim
  | some e => exact ⟨e, rfl, ht.mem_zeroIndexSet⟩

end DummyElimination

/-! ### Internal M-convex slice and minimum-transition helpers -/

section InternalHelpers

variable {E : Type*} [DecidableEq E]

private theorem transVec_some_add_eq (x : E → ℤ) (u v : E) :
    x - singleVec u + transVec (some v) = x - singleVec u + singleVec v := by rw [transVec_some]

private theorem intDot_sub_add_eq [Fintype E] (b x : E → ℤ) (u v : E) :
    intDot b (x - singleVec u + singleVec v) = intDot b x - b u + b v := by
  rw [intDot_add_right, intDot_sub_right, intDot_singleVec, intDot_singleVec]

private theorem intDot_add_sub_eq [Fintype E] (b x : E → ℤ) (u v : E) :
    intDot b (x + singleVec u - singleVec v) = intDot b x + b u - b v := by
  rw [intDot_sub_right, intDot_add_right, intDot_singleVec, intDot_singleVec]

omit [DecidableEq E] in
private theorem exists_one_posSupp_of_intDot_lt [Fintype E] {b x y : E → ℤ}
    (hb : IsBinaryWeight b) (hlt : intDot b y < intDot b x) :
    ∃ u : E, u ∈ oneIndexSet b ∧ u ∈ posSupp (x - y) := by
  by_contra hall; push Not at hall
  have hle : intDot b x ≤ intDot b y := by
    simp only [intDot_apply]; refine Finset.sum_le_sum fun e _ ↦ ?_
    rcases isBinaryWeight_iff.mp hb e with hb0 | hb1
    · simp [hb0]
    · have hnot : y e ≥ x e :=
        not_lt.mp (posSupp_sub_iff.not.mp (hall e (mem_oneIndexSet_iff.mpr hb1)))
      simp [hb1, hnot]
  omega

omit [DecidableEq E] in
private theorem mem_effDom_both_of_add_le {h : (E → ℤ) → WithTop ℝ} {a c x y : E → ℤ}
    (hx : x ∈ effDom h) (hy : y ∈ effDom h) (hle : h a + h c ≤ h x + h y) :
    a ∈ effDom h ∧ c ∈ effDom h := by
  have hxy : h x + h y ≠ ⊤ := WithTop.add_ne_top.mpr ⟨hx, hy⟩
  refine ⟨fun ha ↦ hxy ?_, fun hc ↦ hxy ?_⟩
  · rw [ha, WithTop.top_add] at hle; exact top_unique hle
  · rw [hc, WithTop.add_top] at hle; exact top_unique hle

omit [DecidableEq E] in
private theorem le_fst_of_add_le_of_le {h : (E → ℤ) → WithTop ℝ} {a c x y : E → ℤ}
    (hx : x ∈ effDom h) (hy : y ∈ effDom h) (hle : h a + h c ≤ h x + h y) (hcy : h y ≤ h c) :
    h a ≤ h x := by
  have ⟨ha, hc⟩ := mem_effDom_both_of_add_le hx hy hle
  obtain ⟨rx, hrx⟩ := exists_coe_of_mem_effDom hx; obtain ⟨ry, hry⟩ := exists_coe_of_mem_effDom hy
  obtain ⟨ra, hra⟩ := exists_coe_of_mem_effDom ha; obtain ⟨rc, hrc⟩ := exists_coe_of_mem_effDom hc
  rw [hra, hrc, hrx, hry, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe] at hle
  rw [hry, hrc, WithTop.coe_le_coe] at hcy
  rw [hra, hrx, WithTop.coe_le_coe]; linarith

omit [DecidableEq E] in
private theorem le_snd_of_add_le_of_le {h : (E → ℤ) → WithTop ℝ} {a c x y : E → ℤ}
    (hx : x ∈ effDom h) (hy : y ∈ effDom h) (hle : h a + h c ≤ h x + h y) (hax : h x ≤ h a) :
    h c ≤ h y :=
  le_fst_of_add_le_of_le hy hx (by rw [add_comm (h c), add_comm (h y)]; exact hle) hax

omit [DecidableEq E] in
private theorem untopD_le_of_mem_effDom {h : (E → ℤ) → WithTop ℝ} {x y : E → ℤ}
    (hx : x ∈ effDom h) (hy : y ∈ effDom h) (hle : h x ≤ h y) :
    (h x).untopD 0 ≤ (h y).untopD 0 := by
  obtain ⟨rx, hrx⟩ := exists_coe_of_mem_effDom hx; obtain ⟨ry, hry⟩ := exists_coe_of_mem_effDom hy
  rw [hrx, hry, WithTop.untopD_coe, WithTop.untopD_coe]
  rw [hrx, hry, WithTop.coe_le_coe] at hle; exact hle

omit [DecidableEq E] in
private theorem argMinSet_mem_optSliceSet [Fintype E] {h : (E → ℤ) → WithTop ℝ}
    {b : E → ℤ} {x₀ : E → ℤ} (hx₀ : x₀ ∈ argMinSet h) :
    x₀ ∈ optSliceSet h b (intDot b x₀) :=
  mem_optSliceSet_iff.mpr
    ⟨mem_sliceSet_iff.mpr ⟨hx₀.1, rfl⟩, fun y hy ↦ hx₀.2 y (mem_sliceSet_iff.mp hy).1⟩

omit [DecidableEq E] in
private theorem l1Norm_eq_zero_imp [Fintype E] {x y : E → ℤ} (h : (l1Norm (x - y)).toNat = 0) :
    x = y := by
  have h0 : l1Norm (x - y) = 0 := by have := l1Norm_nonneg (x - y); omega
  exact sub_eq_zero.mp (l1Norm_eq_zero_iff.mp h0)

private theorem exists_transition_of_sliceSet_lt [Fintype E] {h : (E → ℤ) → WithTop ℝ}
    (hh : IsMConvex h) {b : E → ℤ} (hb : IsBinaryWeight b) {k k' : ℤ} (hkk' : k' < k)
    {x : E → ℤ} (hx : x ∈ sliceSet h b k) (hy : (sliceSet h b k').Nonempty) :
    ∃ u v : E, IsTransition h b x u (some v) := by
  obtain ⟨hx_dom, hx_dot⟩ := mem_sliceSet_iff.mp hx; obtain ⟨y₀, hy₀⟩ := hy
  have haux : ∀ (n : ℕ) (y : E → ℤ), y ∈ sliceSet h b k' → (l1Norm (x - y)).toNat ≤ n →
      ∃ u v : E, IsTransition h b x u (some v) := by
    intro n; induction n with
    | zero =>
      intro y hy hn; obtain ⟨_, hy_dot⟩ := mem_sliceSet_iff.mp hy
      obtain rfl := l1Norm_eq_zero_imp (by omega : (l1Norm (x - y)).toNat = 0); omega
    | succ m ih =>
      intro y hy _; obtain ⟨hy_dom, hy_dot⟩ := mem_sliceSet_iff.mp hy
      obtain ⟨u, hu1, husupp⟩ :=
        exists_one_posSupp_of_intDot_lt (x := x) (y := y) hb (by rw [hy_dot, hx_dot]; exact hkk')
      obtain ⟨v, hvsupp, hexch⟩ := hh.2 x hx_dom y hy_dom u husupp
      have ⟨hxa_dom, hyc_dom⟩ := mem_effDom_both_of_add_le hx_dom hy_dom hexch
      rcases isBinaryWeight_iff.mp hb v with hv0 | hv1
      · exact ⟨u, v, isTransition_iff.mpr
          ⟨hu1, fun _ e ↦ Option.some.inj e ▸ mem_zeroIndexSet_iff.mpr hv0,
            (transVec_some_add_eq x u v).symm ▸ hxa_dom⟩⟩
      · let y' := y + singleVec u - singleVec v
        have hdist : l1Norm (x - y') = l1Norm (x - y) - 2 := by
          rw [l1Norm_sub_symm x y', l1Norm_sub_step_two husupp hvsupp, l1Norm_sub_symm y x]
        exact ih y' (mem_sliceSet_iff.mpr ⟨hyc_dom, by
          rw [intDot_add_sub_eq, hy_dot, mem_oneIndexSet_iff.mp hu1, hv1]; ring⟩)
          (by have := l1Norm_nonneg (x - y'); omega)
  exact haux (l1Norm (x - y₀)).toNat y₀ hy₀ le_rfl

private theorem sliceSet_kUnder_sub_one_eq_empty [Fintype E] {h : (E → ℤ) → WithTop ℝ}
    (hh : IsMConvex h) {b : E → ℤ} (hb : IsBinaryWeight b) {kUnder kOver : ℤ}
    (hbounds : IsSliceIndexBounds h b kUnder kOver) :
    sliceSet h b (kUnder - 1) = ∅ := by
  classical
  by_contra hne
  have hnonempty : (sliceSet h b (kUnder - 1)).Nonempty := Set.nonempty_iff_ne_empty.mpr hne
  obtain ⟨xUnder, hxUnder⟩ := (isSliceIndexBounds_iff.mp hbounds).1
  obtain ⟨hxU_slice, hxU_min⟩ := mem_optSliceSet_iff.mp hxUnder
  obtain ⟨hxU_dom, hxU_dot⟩ := mem_sliceSet_iff.mp hxU_slice
  obtain ⟨u, v, ht⟩ := exists_transition_of_sliceSet_lt hh hb (by omega) hxU_slice hnonempty
  let P : Finset (E × E) := Finset.univ.filter fun p : E × E ↦
    IsTransition h b xUnder p.1 (some p.2)
  have hmemP : ∀ a c : E, IsTransition h b xUnder a (some c) → (a, c) ∈ P := fun a c htc ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, htc⟩
  obtain ⟨⟨uS, vS⟩, hpS, hmin⟩ := Finset.exists_min_image P
    (fun p : E × E ↦ h (xUnder - singleVec p.1 + singleVec p.2)) ⟨(u, v), hmemP u v ht⟩
  have hstep : ∀ (n : ℕ) (w : E → ℤ), w ∈ sliceSet h b (kUnder - 1) →
      (l1Norm (w - xUnder)).toNat ≤ n →
      ∃ p ∈ P, h (xUnder - singleVec p.1 + singleVec p.2) ≤ h w := by
    intro n; induction n with
    | zero =>
      intro w hw hn; obtain ⟨_, hw_dot⟩ := mem_sliceSet_iff.mp hw
      obtain rfl := l1Norm_eq_zero_imp (by omega : (l1Norm (w - xUnder)).toNat = 0); omega
    | succ m ihm =>
      intro w hw _; obtain ⟨hw_dom, hw_dot⟩ := mem_sliceSet_iff.mp hw
      obtain ⟨u₁, hu₁1, hu₁supp⟩ := exists_one_posSupp_of_intDot_lt (x := xUnder) (y := w) hb
        (by rw [hw_dot, hxU_dot]; omega)
      obtain ⟨v₁, hv₁supp, hexch₁⟩ := hh.2 xUnder hxU_dom w hw_dom u₁ hu₁supp
      have ⟨ha₁_dom, hw₁_dom⟩ := mem_effDom_both_of_add_le hxU_dom hw_dom hexch₁
      rcases isBinaryWeight_iff.mp hb v₁ with hv₁0 | hv₁1
      · have hw₁_slice : w + singleVec u₁ - singleVec v₁ ∈ sliceSet h b kUnder :=
          mem_sliceSet_iff.mpr ⟨hw₁_dom, by
            rw [intDot_add_sub_eq, hw_dot, mem_oneIndexSet_iff.mp hu₁1, hv₁0]; ring⟩
        have ht₁ : IsTransition h b xUnder u₁ (some v₁) := isTransition_iff.mpr
          ⟨hu₁1, fun _ e ↦ Option.some.inj e ▸ mem_zeroIndexSet_iff.mpr hv₁0,
            (transVec_some_add_eq xUnder u₁ v₁).symm ▸ ha₁_dom⟩
        exact ⟨(u₁, v₁), hmemP u₁ v₁ ht₁, le_fst_of_add_le_of_le hw_dom hxU_dom
          (add_comm (h xUnder) (h w) ▸ hexch₁) (hxU_min _ hw₁_slice)⟩
      · let w' := w + singleVec u₁ - singleVec v₁
        have hhw' : h w' ≤ h w := le_snd_of_add_le_of_le hxU_dom hw_dom hexch₁
          (hxU_min _ (mem_sliceSet_sub_add_of_one_one hxU_slice hu₁1
            (mem_oneIndexSet_iff.mpr hv₁1) ha₁_dom))
        have hdist : l1Norm (w' - xUnder) = l1Norm (w - xUnder) - 2 :=
          l1Norm_sub_step_two hu₁supp hv₁supp
        obtain ⟨p, hp, hlep⟩ := ihm w' (mem_sliceSet_iff.mpr ⟨hw₁_dom, by
          rw [intDot_add_sub_eq, hw_dot, mem_oneIndexSet_iff.mp hu₁1, hv₁1]; ring⟩)
          (by have := l1Norm_nonneg (w' - xUnder); omega)
        exact ⟨p, hp, hlep.trans hhw'⟩
  have hopt_prev : (optSliceSet h b (kUnder - 1)).Nonempty := by
    refine ⟨xUnder - singleVec uS + singleVec vS, mem_optSliceSet_iff.mpr
      ⟨transVec_some_add_eq xUnder uS vS ▸
        IsTransition.mem_sliceSet hxU_slice (Finset.mem_filter.mp hpS).2, fun z hz ↦ ?_⟩⟩
    obtain ⟨p, hp, hlep⟩ := hstep (l1Norm (z - xUnder)).toNat z hz le_rfl
    exact (hmin p hp).trans hlep
  have hle := ((isSliceIndexBounds_iff.mp hbounds).2.2 (kUnder - 1) hopt_prev).1
  omega

private theorem exists_upper_step_of_optSliceSet_aux [Fintype E] {h : (E → ℤ) → WithTop ℝ}
    (hh : IsMConvex h) {b : E → ℤ} (hb : IsBinaryWeight b) {r : ℤ} {xPrev : E → ℤ}
    (hxPrev : xPrev ∈ optSliceSet h b r) (n : ℕ) :
    ∀ z ∈ sliceSet h b (r + 1), (l1Norm (z - xPrev)).toNat ≤ n →
      ∃ u v : E, u ∈ zeroIndexSet b ∧ v ∈ oneIndexSet b ∧
        xPrev - singleVec u + singleVec v ∈ sliceSet h b (r + 1) ∧
        h (xPrev - singleVec u + singleVec v) ≤ h z := by
  obtain ⟨hxP_slice, hxP_min⟩ := mem_optSliceSet_iff.mp hxPrev
  obtain ⟨hxP_dom, hxP_dot⟩ := mem_sliceSet_iff.mp hxP_slice
  induction n with
  | zero =>
    intro z hz hn; obtain ⟨_, hz_dot⟩ := mem_sliceSet_iff.mp hz
    obtain rfl := l1Norm_eq_zero_imp (by omega : (l1Norm (z - xPrev)).toNat = 0); omega
  | succ m ih =>
    intro z hz _; obtain ⟨hz_dom, hz_dot⟩ := mem_sliceSet_iff.mp hz
    obtain ⟨v, hv1, hvsupp⟩ := exists_one_posSupp_of_intDot_lt (x := z) (y := xPrev) hb
      (by rw [hxP_dot, hz_dot]; omega)
    obtain ⟨u, husupp, hexch⟩ := hh.2 z hz_dom xPrev hxP_dom v hvsupp
    have ⟨hz'_dom, ha_dom⟩ := mem_effDom_both_of_add_le hz_dom hxP_dom hexch
    rw [add_sub_right_comm xPrev (singleVec v) (singleVec u)] at hexch ha_dom
    rcases isBinaryWeight_iff.mp hb u with hu0 | hu1
    · exact ⟨u, v, mem_zeroIndexSet_iff.mpr hu0, hv1, mem_sliceSet_iff.mpr ⟨ha_dom, by
          rw [intDot_sub_add_eq, hxP_dot, hu0, mem_oneIndexSet_iff.mp hv1]; ring⟩,
        le_snd_of_add_le_of_le hxP_dom hz_dom
          (by rw [add_comm (h z) (h xPrev)] at hexch; exact hexch)
          (hxP_min _ (mem_sliceSet_iff.mpr ⟨hz'_dom, by
            rw [intDot_sub_add_eq, hz_dot, mem_oneIndexSet_iff.mp hv1, hu0]; ring⟩))⟩
    · let z' := z - singleVec v + singleVec u
      have hhz' : h z' ≤ h z := le_fst_of_add_le_of_le hz_dom hxP_dom hexch
        (hxP_min _
          (mem_sliceSet_sub_add_of_one_one hxP_slice (mem_oneIndexSet_iff.mpr hu1) hv1 ha_dom))
      have hdist : l1Norm (z' - xPrev) = l1Norm (z - xPrev) - 2 := by
        have h1 := l1Norm_sub_step_two (x := xPrev) (y := z) husupp hvsupp
        rwa [add_sub_right_comm z (singleVec u) (singleVec v)] at h1
      obtain ⟨u₀, v₀, hu₀, hv₀, ha₀, hle₀⟩ := ih z' (mem_sliceSet_iff.mpr ⟨hz'_dom, by
        rw [intDot_sub_add_eq, hz_dot, mem_oneIndexSet_iff.mp hv1, hu1]; ring⟩)
        (by have := l1Norm_nonneg (z' - xPrev); omega)
      exact ⟨u₀, v₀, hu₀, hv₀, ha₀, hle₀.trans hhz'⟩

private theorem sliceSet_nonempty_of_bounds_aux [Fintype E] {h : (E → ℤ) → WithTop ℝ}
    (hh : IsMConvex h) {b : E → ℤ} (hb : IsBinaryWeight b) {kLow m : ℤ} {xLow : E → ℤ}
    (hxLow : xLow ∈ sliceSet h b kLow) (hkm : kLow ≤ m) (n : ℕ) :
    ∀ z ∈ sliceSet h b (intDot b z), m ≤ intDot b z →
      (l1Norm (z - xLow)).toNat ≤ n → (sliceSet h b m).Nonempty := by
  obtain ⟨hxL_dom, hxL_dot⟩ := mem_sliceSet_iff.mp hxLow
  induction n with
  | zero =>
    intro z _ hm hn
    obtain hzx := l1Norm_eq_zero_imp (by omega : (l1Norm (z - xLow)).toNat = 0)
    subst hzx
    have heq : m = kLow := by omega
    rw [heq]; exact ⟨z, hxLow⟩
  | succ d ih =>
    intro z hz hm _; obtain ⟨hz_dom, _⟩ := mem_sliceSet_iff.mp hz
    by_cases hzm : intDot b z = m
    · exact ⟨z, hzm ▸ hz⟩
    · obtain ⟨u, hu1, husupp⟩ := exists_one_posSupp_of_intDot_lt (x := z) (y := xLow) hb
        (by rw [hxL_dot]; omega)
      obtain ⟨v, hvsupp, hexch⟩ := hh.2 z hz_dom xLow hxL_dom u husupp
      have ⟨hz'_dom, _⟩ := mem_effDom_both_of_add_le hz_dom hxL_dom hexch
      let z' := z - singleVec u + singleVec v
      have hdot : intDot b z' = intDot b z - 1 + b v := by
        rw [intDot_sub_add_eq, mem_oneIndexSet_iff.mp hu1]
      have hdist : l1Norm (z' - xLow) = l1Norm (z - xLow) - 2 := by
        have h1 := l1Norm_sub_step_two (x := xLow) (y := z) hvsupp husupp
        rwa [add_sub_right_comm z (singleVec v) (singleVec u)] at h1
      rcases isBinaryWeight_iff.mp hb v with hv0 | hv1 <;>
        exact ih z' (mem_sliceSet_iff.mpr ⟨hz'_dom, rfl⟩) (by omega)
          (by have := l1Norm_nonneg (z' - xLow); omega)

private theorem sliceSet_eq_empty_of_lt [Fintype E] {h : (E → ℤ) → WithTop ℝ} (hh : IsMConvex h)
    {b : E → ℤ} (hb : IsBinaryWeight b) {kUnder kOver k : ℤ}
    (hbounds : IsSliceIndexBounds h b kUnder kOver) (hk : k < kUnder) :
    sliceSet h b k = ∅ := by
  by_contra hne
  obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hne
  obtain ⟨_, hy_dot⟩ := mem_sliceSet_iff.mp hy
  obtain ⟨xOver, hxOver⟩ := (isSliceIndexBounds_iff.mp hbounds).2.1
  obtain ⟨hxO_dom, _⟩ := mem_sliceSet_iff.mp (mem_optSliceSet_iff.mp hxOver).1
  have hkOver_ge : kUnder ≤ kOver :=
    ((isSliceIndexBounds_iff.mp hbounds).2.2 kOver ⟨xOver, hxOver⟩).1
  have hnonempty := sliceSet_nonempty_of_bounds_aux (m := kUnder - 1) hh hb
    (hy_dot.symm ▸ hy) (by rw [hy_dot]; omega)
    (l1Norm (xOver - y)).toNat xOver (mem_sliceSet_iff.mpr ⟨hxO_dom, rfl⟩) (by omega) le_rfl
  rw [sliceSet_kUnder_sub_one_eq_empty hh hb hbounds] at hnonempty
  exact Set.not_nonempty_empty hnonempty

private theorem optSliceSet_nonempty_of_bounds [Fintype E] {h : (E → ℤ) → WithTop ℝ}
    (hh : IsMConvex h) {b : E → ℤ} (hb : IsBinaryWeight b) {kUnder kOver m : ℤ}
    (hbounds : IsSliceIndexBounds h b kUnder kOver) (hk1 : kUnder ≤ m) (hk2 : m ≤ kOver) :
    (optSliceSet h b m).Nonempty := by
  classical
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hk1)
  have hm_eq : m = kUnder + (d : ℤ) := by omega
  clear hd; subst hm_eq
  induction d with
  | zero => simpa using (isSliceIndexBounds_iff.mp hbounds).1
  | succ d ih =>
    obtain ⟨xPrev, hxPrev⟩ := ih (by omega) (by omega)
    obtain ⟨xUnder, hxUnder⟩ := (isSliceIndexBounds_iff.mp hbounds).1
    obtain ⟨xOver, hxOver⟩ := (isSliceIndexBounds_iff.mp hbounds).2.1
    obtain ⟨hxO_dom, _⟩ := mem_sliceSet_iff.mp (mem_optSliceSet_iff.mp hxOver).1
    have hsucc := sliceSet_nonempty_of_bounds_aux hh hb (mem_optSliceSet_iff.mp hxUnder).1
      (by omega : kUnder ≤ kUnder + (d : ℤ) + 1) (l1Norm (xOver - xUnder)).toNat
      xOver (mem_sliceSet_iff.mpr ⟨hxO_dom, rfl⟩) (by omega) le_rfl
    let P : Finset (E × E) := Finset.univ.filter fun p : E × E ↦
      p.1 ∈ zeroIndexSet b ∧ p.2 ∈ oneIndexSet b ∧
        xPrev - singleVec p.1 + singleVec p.2 ∈ sliceSet h b (kUnder + (d : ℤ) + 1)
    have hmemP : ∀ u v : E, u ∈ zeroIndexSet b → v ∈ oneIndexSet b →
        xPrev - singleVec u + singleVec v ∈ sliceSet h b (kUnder + (d : ℤ) + 1) →
        (u, v) ∈ P := fun u v hu hv ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hv, ha⟩
    obtain ⟨z₀, hz₀⟩ := hsucc
    obtain ⟨u₀, v₀, hu₀, hv₀, ha₀, _⟩ :=
      exists_upper_step_of_optSliceSet_aux hh hb hxPrev (l1Norm (z₀ - xPrev)).toNat z₀ hz₀ le_rfl
    obtain ⟨⟨uS, vS⟩, hpS, hmin⟩ := Finset.exists_min_image P
      (fun p : E × E ↦ h (xPrev - singleVec p.1 + singleVec p.2))
      ⟨(u₀, v₀), hmemP u₀ v₀ hu₀ hv₀ ha₀⟩
    have hpS_sl : xPrev - singleVec uS + singleVec vS ∈ sliceSet h b (kUnder + ↑(d + 1)) := by
      have h1 := (Finset.mem_filter.mp hpS).2.2.2
      have hidx : kUnder + (d : ℤ) + 1 = kUnder + ↑(d + 1) := by push_cast; ring
      rwa [hidx] at h1
    refine ⟨xPrev - singleVec uS + singleVec vS, mem_optSliceSet_iff.mpr ⟨hpS_sl, fun z hz ↦ ?_⟩⟩
    have hz' : z ∈ sliceSet h b (kUnder + (d : ℤ) + 1) := by
      have hidx : kUnder + ↑(d + 1) = kUnder + (d : ℤ) + 1 := by push_cast; ring
      rwa [hidx] at hz
    obtain ⟨u, v, hu, hv, ha, hle⟩ :=
      exists_upper_step_of_optSliceSet_aux hh hb hxPrev (l1Norm (z - xPrev)).toNat z hz' le_rfl
    exact (hmin (u, v) (hmemP u v hu hv ha)).trans hle

private theorem prop_min_trans_mconvex [Fintype E] {h : (E → ℤ) → WithTop ℝ} (hh : IsMConvex h)
    {b : E → ℤ} (hb : IsBinaryWeight b) {kUnder kOver k : ℤ}
    (hbounds : IsSliceIndexBounds h b kUnder kOver) (hk1 : kUnder + 1 ≤ k) (hk2 : k ≤ kOver)
    {xk : E → ℤ} (hxk : xk ∈ optSliceSet h b k) {uStar vStar : E}
    (hmin : IsMinTransition h b xk uStar (some vStar)) :
    xk - singleVec uStar + singleVec vStar ∈ optSliceSet h b (k - 1) := by
  classical
  obtain ⟨hxk_slice, hxk_min⟩ := mem_optSliceSet_iff.mp hxk
  obtain ⟨hxk_dom, hxk_dot⟩ := mem_sliceSet_iff.mp hxk_slice
  obtain ⟨y₀, hy₀⟩ :=
    optSliceSet_nonempty_of_bounds hh hb hbounds (by omega) (by omega : k - 1 ≤ kOver)
  have hP_ex : ∃ d : ℕ, ∃ y ∈ optSliceSet h b (k - 1), (l1Norm (y - xk)).toNat = d :=
    ⟨(l1Norm (y₀ - xk)).toNat, y₀, hy₀, rfl⟩
  obtain ⟨x', hx', _⟩ := Nat.find_spec hP_ex
  obtain ⟨hx'_slice, _⟩ := mem_optSliceSet_iff.mp hx'
  obtain ⟨hx'_dom, hx'_dot⟩ := mem_sliceSet_iff.mp hx'_slice
  obtain ⟨u, hu1, husupp⟩ := exists_one_posSupp_of_intDot_lt (x := xk) (y := x') hb
    (by rw [hx'_dot, hxk_dot]; omega)
  obtain ⟨v, hvsupp, hexch⟩ := hh.2 xk hxk_dom x' hx'_dom u husupp
  have ⟨ha_dom, hc_dom⟩ := mem_effDom_both_of_add_le hxk_dom hx'_dom hexch
  let a := xk - singleVec u + singleVec v; let c := x' + singleVec u - singleVec v
  have hv0 : b v = 0 := by
    by_contra hv_ne0
    have hv1 : b v = 1 := (hb.ne_zero_iff_eq_one v).mp hv_ne0
    have hc_slice : c ∈ sliceSet h b (k - 1) := mem_sliceSet_iff.mpr ⟨hc_dom, by
      rw [intDot_add_sub_eq, hx'_dot, mem_oneIndexSet_iff.mp hu1, hv1]; ring⟩
    have hc_le : h c ≤ h x' := le_snd_of_add_le_of_le hxk_dom hx'_dom hexch
      (hxk_min a (mem_sliceSet_sub_add_of_one_one hxk_slice hu1
        (mem_oneIndexSet_iff.mpr hv1) ha_dom))
    have hdist : l1Norm (c - xk) = l1Norm (x' - xk) - 2 := l1Norm_sub_step_two husupp hvsupp
    exact Nat.find_min hP_ex (by have := l1Norm_nonneg (c - xk); omega)
      ⟨c, mem_optSliceSet_of_mem_sliceSet_of_le hx' hc_slice hc_le, rfl⟩
  have hv0' := mem_zeroIndexSet_iff.mpr hv0
  have ha_le : h a ≤ h x' := le_fst_of_add_le_of_le hx'_dom hxk_dom
    (by rw [add_comm (h x') (h xk)]; exact hexch)
    (hxk_min c (mem_sliceSet_add_sub_of_zero_one hx'_slice hu1 hv0' hc_dom))
  have ht_uv : IsTransition h b xk u (some v) := isTransition_iff.mpr
    ⟨hu1, fun _ e ↦ Option.some.inj e ▸ hv0', (transVec_some_add_eq xk u v).symm ▸ ha_dom⟩
  have hmin_data := isMinTransition_iff.mp hmin
  have hval_le := (transCost_le_transCost_iff (g := h) (x := xk)
    hxk_dom hmin_data.1.mem_effDom ((transVec_some_add_eq xk u v).symm ▸ ha_dom)).mp
    (hmin_data.2 u (some v) ht_uv)
  rw [transVec_some_add_eq, transVec_some_add_eq] at hval_le
  exact mem_optSliceSet_of_mem_sliceSet_of_le hx'
    (transVec_some_add_eq xk uStar vStar ▸ hmin_data.1.mem_sliceSet hxk_slice)
    (hval_le.trans ha_le)

private theorem prop_min_trans_ineq_mconvex [Fintype E] {h : (E → ℤ) → WithTop ℝ} (hh : IsMConvex h)
    {b : E → ℤ} (hb : IsBinaryWeight b) {kUnder kOver k : ℤ}
    (hbounds : IsSliceIndexBounds h b kUnder kOver) (hk1 : kUnder + 2 ≤ k) (hk2 : k ≤ kOver)
    {xk : E → ℤ} (hxk : xk ∈ optSliceSet h b k) {uk vk ukm1 vkm1 : E}
    (hmink : IsMinTransition h b xk uk (some vk))
    (hminkm1 : IsMinTransition h b (xk - singleVec uk + singleVec vk) ukm1 (some vkm1)) :
    transCost h xk uk (some vk) ≤
      transCost h (xk - singleVec uk + singleVec vk) ukm1 (some vkm1) := by
  let xkm1 := xk - singleVec uk + singleVec vk; let xkm2 := xkm1 - singleVec ukm1 + singleVec vkm1
  obtain ⟨hxk_slice, _⟩ := mem_optSliceSet_iff.mp hxk
  obtain ⟨hxk_dom, _⟩ := mem_sliceSet_iff.mp hxk_slice
  have hxkm1 := prop_min_trans_mconvex hh hb hbounds (by omega) hk2 hxk hmink
  obtain ⟨hxkm1_slice, hxkm1_min⟩ := mem_optSliceSet_iff.mp hxkm1
  obtain ⟨hxkm1_dom, _⟩ := mem_sliceSet_iff.mp hxkm1_slice
  have hxkm2 := prop_min_trans_mconvex hh hb hbounds (by omega) (by omega) hxkm1 hminkm1
  obtain ⟨hxkm2_slice, _⟩ := mem_optSliceSet_iff.mp hxkm2
  obtain ⟨hxkm2_dom, hxkm2_dot⟩ := mem_sliceSet_iff.mp hxkm2_slice
  have hk_data := isMinTransition_iff.mp hmink; have hkm1_data := isMinTransition_iff.mp hminkm1
  have hukm1_supp : ukm1 ∈ posSupp (xk - xkm2) := by
    rw [posSupp_sub_iff]
    have hne1 : ukm1 ≠ vk := fun h ↦ by
      have h1 := mem_oneIndexSet_iff.mp hkm1_data.1.mem_oneIndexSet
      have h0 := mem_zeroIndexSet_iff.mp hk_data.1.mem_zeroIndexSet
      subst h; omega
    have hne2 : ukm1 ≠ vkm1 := hkm1_data.1.ne_of_some
    simp only [xkm2, xkm1, Pi.sub_apply, Pi.add_apply, singleVec_apply_self,
      singleVec_apply_of_ne hne1, singleVec_apply_of_ne hne2]
    by_cases heq : ukm1 = uk
    · subst heq; simp; omega
    · simp [singleVec_apply_of_ne heq]
  obtain ⟨w, hwsupp, hexch⟩ := hh.2 xk hxk_dom xkm2 hxkm2_dom ukm1 hukm1_supp
  have hw0 : w ∈ zeroIndexSet b := by
    rw [posSupp_sub_iff] at hwsupp
    by_cases h1 : w = vk
    · subst h1; exact hk_data.1.mem_zeroIndexSet
    · by_cases h2 : w = vkm1
      · subst h2; exact hkm1_data.1.mem_zeroIndexSet
      · exfalso
        have hu1 : w ≠ uk := fun h ↦ by
          have := hk_data.1.mem_oneIndexSet; subst h
          simp only [xkm2, xkm1, Pi.sub_apply, Pi.add_apply, singleVec_apply_self,
            singleVec_apply_of_ne h1, singleVec_apply_of_ne h2] at hwsupp
          by_cases heq : w = ukm1
          · subst heq; simp at hwsupp; omega
          · simp [singleVec_apply_of_ne heq] at hwsupp; omega
        have hu2 : w ≠ ukm1 := fun h ↦ by
          have := hkm1_data.1.mem_oneIndexSet; subst h
          simp only [xkm2, xkm1, Pi.sub_apply, Pi.add_apply, singleVec_apply_self,
            singleVec_apply_of_ne h1, singleVec_apply_of_ne h2, singleVec_apply_of_ne hu1] at hwsupp
          omega
        simp only [xkm2, xkm1, Pi.sub_apply, Pi.add_apply, singleVec_apply_of_ne hu1,
          singleVec_apply_of_ne hu2, singleVec_apply_of_ne h1, singleVec_apply_of_ne h2] at hwsupp
        omega
  have ⟨ha_dom, hc_dom⟩ := mem_effDom_both_of_add_le hxk_dom hxkm2_dom hexch
  have hle_sum : h xkm1 + h xkm1 ≤ h xk + h xkm2 := (add_le_add
    (hxkm1_min _
      (mem_sliceSet_sub_add_of_zero_one hxk_slice hkm1_data.1.mem_oneIndexSet hw0 ha_dom))
    (hxkm1_min _ (mem_sliceSet_iff.mpr ⟨hc_dom, by
      rw [intDot_add_sub_eq, hxkm2_dot, mem_oneIndexSet_iff.mp hkm1_data.1.mem_oneIndexSet,
        mem_zeroIndexSet_iff.mp hw0]; ring⟩))).trans hexch
  obtain ⟨rxk, hrxk⟩ := exists_coe_of_mem_effDom hxk_dom
  obtain ⟨rxkm1, hrxkm1⟩ := exists_coe_of_mem_effDom hxkm1_dom
  obtain ⟨rxkm2, hrxkm2⟩ := exists_coe_of_mem_effDom hxkm2_dom
  rw [transCost_def, transCost_def, transVec_some, transVec_some]
  change (h xkm1).untopD 0 - (h xk).untopD 0 ≤ (h xkm2).untopD 0 - (h xkm1).untopD 0
  rw [hrxk, hrxkm1, hrxkm2, WithTop.untopD_coe, WithTop.untopD_coe, WithTop.untopD_coe]
  rw [hrxkm1, hrxk, hrxkm2, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe] at hle_sum
  linarith

end InternalHelpers

/-! ### Proposition 4.1: Restricted minimum transitions -/

section PropMBB

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Proposition 4.1: For any `x ∈ optSliceSet h b i` and
`x' ∈ optSliceSet h b kUnder` with `kUnder + 1 ≤ kOver` and `kUnder + 1 ≤ i ≤ kOver`, there exists
a minimum transition `(u, some v)` with respect to `x` such that
`u ∈ oneIndexSet b ∩ posSupp (x - x')` and `v ∈ zeroIndexSet b ∩ posSupp (x' - x)`. -/
theorem prop_MBB {h : (E → ℤ) → WithTop ℝ} (hh : IsMConvex h)
    {b : E → ℤ} (hb : IsBinaryWeight b) {kUnder kOver i : ℤ}
    (hbounds : IsSliceIndexBounds h b kUnder kOver)
    (_hk : kUnder + 1 ≤ kOver) (hi1 : kUnder + 1 ≤ i) (_hi2 : i ≤ kOver)
    {x x' : E → ℤ} (hx : x ∈ optSliceSet h b i) (hx' : x' ∈ optSliceSet h b kUnder) :
    ∃ u ∈ oneIndexSet b ∩ posSupp (x - x'), ∃ v ∈ zeroIndexSet b ∩ posSupp (x' - x),
      IsMinTransition h b x u (some v) := by
  have hempty := sliceSet_kUnder_sub_one_eq_empty hh hb hbounds
  obtain ⟨hx_slice, _⟩ := mem_optSliceSet_iff.mp hx
  obtain ⟨hx_dom, _⟩ := mem_sliceSet_iff.mp hx_slice
  obtain ⟨hx'_slice, hx'_min⟩ := mem_optSliceSet_iff.mp hx'
  obtain ⟨hx'_dom, hx'_dot⟩ := mem_sliceSet_iff.mp hx'_slice
  obtain ⟨u₀, v₀, ht₀⟩ := exists_transition_of_sliceSet_lt hh hb (by omega) hx_slice ⟨x', hx'_slice⟩
  obtain ⟨s, t_opt, hmin₀⟩ := exists_isMinTransition h b x ⟨u₀, some v₀, ht₀⟩
  have hmin₀_data := isMinTransition_iff.mp hmin₀
  obtain ⟨t, rfl, ht0⟩ := hmin₀_data.1.exists_some_of_isMConvex hh hx_dom
  have hs1 : s ∈ oneIndexSet b := hmin₀_data.1.mem_oneIndexSet
  have hsv_step : ∃ v ∈ zeroIndexSet b ∩ posSupp (x' - x), IsMinTransition h b x s (some v) := by
    by_cases htsupp : t ∈ posSupp (x' - x)
    · exact ⟨t, ⟨ht0, htsupp⟩, hmin₀⟩
    · have hst_dom : x - singleVec s + singleVec t ∈ effDom h :=
        transVec_some_add_eq x s t ▸ hmin₀_data.1.mem_effDom
      have htsupp' : t ∈ posSupp ((x - singleVec s + singleVec t) - x') := by
        rw [posSupp_sub_iff] at htsupp ⊢
        simp only [Pi.sub_apply, Pi.add_apply, singleVec_apply_self,
          singleVec_apply_of_ne hmin₀_data.1.ne_of_some.symm]; omega
      obtain ⟨v, hvsupp, hexch⟩ := hh.2 (x - singleVec s + singleVec t) hst_dom x' hx'_dom t htsupp'
      have ⟨ha_dom, hc_dom⟩ := mem_effDom_both_of_add_le hst_dom hx'_dom hexch
      have ha_eq : (x - singleVec s + singleVec t) - singleVec t + singleVec v =
          x - singleVec s + singleVec v := by ext e; simp [Pi.sub_apply, Pi.add_apply]
      rw [ha_eq] at hexch ha_dom
      rw [add_sub_right_comm x' (singleVec t) (singleVec v)] at hexch hc_dom
      have hv0 : b v = 0 := by
        by_contra hv_ne0
        have hc := mem_sliceSet_sub_add_of_zero_one hx'_slice
          (mem_oneIndexSet_iff.mpr ((hb.ne_zero_iff_eq_one v).mp hv_ne0)) ht0 hc_dom
        rw [hempty] at hc; exact hc
      have hv0' := mem_zeroIndexSet_iff.mpr hv0
      have hvs : v ≠ s := fun h ↦ by subst h; rw [mem_oneIndexSet_iff] at hs1; omega
      have hvsupp_x : v ∈ posSupp (x' - x) := by
        rw [posSupp_sub_iff] at hvsupp ⊢
        simp only [Pi.sub_apply, Pi.add_apply, singleVec_apply_of_ne hvs] at hvsupp
        have htv : 0 ≤ singleVec t v := by by_cases h : v = t <;> simp [h]
        omega
      have hc_slice : x' - singleVec v + singleVec t ∈ sliceSet h b kUnder :=
        mem_sliceSet_iff.mpr ⟨hc_dom, by
          rw [intDot_sub_add_eq, hx'_dot, hv0, mem_zeroIndexSet_iff.mp ht0]; ring⟩
      have hcost_le := (transCost_le_transCost_iff hx_dom
        ((transVec_some_add_eq x s v).symm ▸ ha_dom) hmin₀_data.1.mem_effDom).mpr (by
          rw [transVec_some_add_eq, transVec_some_add_eq]
          exact le_fst_of_add_le_of_le hst_dom hx'_dom hexch (hx'_min _ hc_slice))
      exact ⟨v, ⟨hv0', hvsupp_x⟩, isMinTransition_iff.mpr
        ⟨isTransition_iff.mpr ⟨hs1, fun _ e ↦ Option.some.inj e ▸ hv0',
          (transVec_some_add_eq x s v).symm ▸ ha_dom⟩,
          fun u' v' ht' ↦ hcost_le.trans (hmin₀_data.2 u' v' ht')⟩⟩
  obtain ⟨v, ⟨hv0, hvsupp⟩, hmin_sv⟩ := hsv_step
  have hmin_sv_data := isMinTransition_iff.mp hmin_sv
  by_cases hssupp : s ∈ posSupp (x - x')
  · exact ⟨s, ⟨hs1, hssupp⟩, v, ⟨hv0, hvsupp⟩, hmin_sv⟩
  · have hsv_dom : x - singleVec s + singleVec v ∈ effDom h :=
      transVec_some_add_eq x s v ▸ hmin_sv_data.1.mem_effDom
    have hssupp' : s ∈ posSupp (x' - (x - singleVec s + singleVec v)) := by
      rw [posSupp_sub_iff] at hssupp ⊢
      simp only [Pi.sub_apply, Pi.add_apply, singleVec_apply_self,
        singleVec_apply_of_ne hmin_sv_data.1.ne_of_some]; omega
    obtain ⟨u, husupp, hexch⟩ := hh.2 x' hx'_dom (x - singleVec s + singleVec v) hsv_dom s hssupp'
    have ⟨hc_dom, ha_dom⟩ := mem_effDom_both_of_add_le hx'_dom hsv_dom hexch
    have ha_eq : (x - singleVec s + singleVec v) + singleVec s - singleVec u =
        x - singleVec u + singleVec v := by ext e; simp [Pi.sub_apply, Pi.add_apply]; omega
    rw [ha_eq] at hexch ha_dom
    have hu1 : b u = 1 := by
      by_contra hu_ne1
      have hc := mem_sliceSet_sub_add_of_zero_one hx'_slice hs1
        (mem_zeroIndexSet_iff.mpr ((hb.ne_one_iff_eq_zero u).mp hu_ne1)) hc_dom
      rw [hempty] at hc; exact hc
    have hu1' := mem_oneIndexSet_iff.mpr hu1
    have huv : u ≠ v := fun h ↦ by subst h; rw [mem_zeroIndexSet_iff] at hv0; omega
    have husupp_x : u ∈ posSupp (x - x') := by
      rw [posSupp_sub_iff] at husupp ⊢
      simp only [Pi.sub_apply, Pi.add_apply, singleVec_apply_of_ne huv] at husupp
      have hsu : 0 ≤ singleVec s u := by by_cases h : u = s <;> simp [h]
      omega
    have hc_slice : x' - singleVec s + singleVec u ∈ sliceSet h b kUnder :=
      mem_sliceSet_iff.mpr ⟨hc_dom, by
        rw [intDot_sub_add_eq, hx'_dot, mem_oneIndexSet_iff.mp hs1, hu1]; ring⟩
    have hcost_le := (transCost_le_transCost_iff hx_dom ((transVec_some_add_eq x u v).symm ▸ ha_dom)
      hmin_sv_data.1.mem_effDom).mpr (by
        rw [transVec_some_add_eq, transVec_some_add_eq]
        exact le_snd_of_add_le_of_le hx'_dom hsv_dom hexch (hx'_min _ hc_slice))
    exact ⟨u, ⟨hu1', husupp_x⟩, v, ⟨hv0, hvsupp⟩, isMinTransition_iff.mpr
      ⟨isTransition_iff.mpr ⟨hu1', fun _ e ↦ Option.some.inj e ▸ hv0,
        (transVec_some_add_eq x u v).symm ▸ ha_dom⟩,
        fun u' v' ht' ↦ hcost_le.trans (hmin_sv_data.2 u' v' ht')⟩⟩

end PropMBB

/-! ### Restricted transitions and minimum restricted transitions -/

section RestrictedTransitions

variable {E : Type*}

/-- A restricted transition `(u, v)` from `x` toward `x'` (Algorithm `MBB`, lines 6–7). -/
def IsRestrictedTransition [DecidableEq E] (h : (E → ℤ) → WithTop ℝ) (b : E → ℤ)
    (x x' : E → ℤ) (u v : E) : Prop :=
  u ∈ oneIndexSet b ∩ posSupp (x - x') ∧ v ∈ zeroIndexSet b ∩ posSupp (x' - x) ∧
    x - singleVec u + singleVec v ∈ effDom h

/-- Definitional equality for `IsRestrictedTransition`. -/
theorem isRestrictedTransition_def [DecidableEq E] (h : (E → ℤ) → WithTop ℝ) (b : E → ℤ)
    (x x' : E → ℤ) (u v : E) :
    IsRestrictedTransition h b x x' u v ↔
      u ∈ oneIndexSet b ∩ posSupp (x - x') ∧ v ∈ zeroIndexSet b ∩ posSupp (x' - x) ∧
        x - singleVec u + singleVec v ∈ effDom h := Iff.rfl

/-- Characterization of `IsRestrictedTransition`. -/
@[simp, grind =]
theorem isRestrictedTransition_iff [DecidableEq E] {h : (E → ℤ) → WithTop ℝ} {b : E → ℤ}
    {x x' : E → ℤ} {u v : E} :
    IsRestrictedTransition h b x x' u v ↔
      u ∈ oneIndexSet b ∩ posSupp (x - x') ∧ v ∈ zeroIndexSet b ∩ posSupp (x' - x) ∧
        x - singleVec u + singleVec v ∈ effDom h := Iff.rfl

/-- Every restricted transition `(u, v)` from `x` toward `x'` induces
`IsTransition h b x u (some v)`. -/
theorem IsRestrictedTransition.isTransition [DecidableEq E] {h : (E → ℤ) → WithTop ℝ}
    {b : E → ℤ} {x x' : E → ℤ} {u v : E} (hr : IsRestrictedTransition h b x x' u v) :
    IsTransition h b x u (some v) :=
  isTransition_iff.mpr ⟨hr.1.1, fun _ heq ↦ Option.some.inj heq ▸ hr.2.1.1,
    (transVec_some_add_eq x u v).symm ▸ hr.2.2⟩

/-- A minimum restricted transition `(u, v)` from `x` toward `x'` (Algorithm `MBB`, line 7). -/
def IsRestrictedMinTransition [DecidableEq E] (h : (E → ℤ) → WithTop ℝ) (b : E → ℤ)
    (x x' : E → ℤ) (u v : E) : Prop :=
  IsRestrictedTransition h b x x' u v ∧
    ∀ u' v' : E, IsRestrictedTransition h b x x' u' v' →
      transCost h x u (some v) ≤ transCost h x u' (some v')

/-- Definitional equality for `IsRestrictedMinTransition`. -/
theorem isRestrictedMinTransition_def [DecidableEq E] (h : (E → ℤ) → WithTop ℝ) (b : E → ℤ)
    (x x' : E → ℤ) (u v : E) :
    IsRestrictedMinTransition h b x x' u v ↔
      IsRestrictedTransition h b x x' u v ∧
        ∀ u' v' : E, IsRestrictedTransition h b x x' u' v' →
          transCost h x u (some v) ≤ transCost h x u' (some v') := Iff.rfl

/-- Characterization of `IsRestrictedMinTransition`. -/
@[simp, grind =]
theorem isRestrictedMinTransition_iff [DecidableEq E] {h : (E → ℤ) → WithTop ℝ} {b : E → ℤ}
    {x x' : E → ℤ} {u v : E} :
    IsRestrictedMinTransition h b x x' u v ↔
      IsRestrictedTransition h b x x' u v ∧
        ∀ u' v' : E, IsRestrictedTransition h b x x' u' v' →
          transCost h x u (some v) ≤ transCost h x u' (some v') := Iff.rfl

/-- Existence of a minimum restricted transition on a finite ground set `E`. -/
theorem exists_isRestrictedMinTransition [Finite E] [DecidableEq E]
    (h : (E → ℤ) → WithTop ℝ) (b : E → ℤ) (x x' : E → ℤ)
    (hex : ∃ u v : E, IsRestrictedTransition h b x x' u v) :
    ∃ u v : E, IsRestrictedMinTransition h b x x' u v := by
  classical
  cases nonempty_fintype E
  let R : Finset (E × E) :=
    Finset.univ.filter (fun p : E × E ↦ IsRestrictedTransition h b x x' p.1 p.2)
  have hRne : R.Nonempty := by
    obtain ⟨u, v, huv⟩ := hex; exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩
  obtain ⟨⟨u, v⟩, huvR, hmin⟩ :=
    Finset.exists_min_image R (fun p : E × E ↦ transCost h x p.1 (some p.2)) hRne
  exact ⟨u, v, (Finset.mem_filter.mp huvR).2,
    fun u' v' huv' ↦ hmin (u', v') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv'⟩)⟩

/-- Every minimum restricted transition from `x ∈ optSliceSet h b i` (`kUnder + 1 ≤ i ≤ kOver`)
toward `x' ∈ optSliceSet h b kUnder` is a global minimum transition
`IsMinTransition h b x u (some v)`. -/
theorem mbb_restricted_min_cost_eq [Fintype E] [DecidableEq E] {h : (E → ℤ) → WithTop ℝ}
    (hh : IsMConvex h) {b : E → ℤ} (hb : IsBinaryWeight b) {kUnder kOver i : ℤ}
    (hbounds : IsSliceIndexBounds h b kUnder kOver)
    (hk : kUnder + 1 ≤ kOver) (hi1 : kUnder + 1 ≤ i) (hi2 : i ≤ kOver)
    {x x' : E → ℤ} (hx : x ∈ optSliceSet h b i) (hx' : x' ∈ optSliceSet h b kUnder)
    {u v : E} (hmin : IsRestrictedMinTransition h b x x' u v) :
    IsMinTransition h b x u (some v) := by
  obtain ⟨u₀, hu₀, v₀, hv₀, hmin₀⟩ := prop_MBB hh hb hbounds hk hi1 hi2 hx hx'
  have hmin₀_data := isMinTransition_iff.mp hmin₀
  have hr₀ : IsRestrictedTransition h b x x' u₀ v₀ :=
    ⟨hu₀, hv₀, transVec_some_add_eq x u₀ v₀ ▸ hmin₀_data.1.mem_effDom⟩
  exact isMinTransition_iff.mpr
    ⟨hmin.1.isTransition, fun u' v' ht' ↦ (hmin.2 u₀ v₀ hr₀).trans (hmin₀_data.2 u' v' ht')⟩

end RestrictedTransitions

/-! ### Algorithm `MBB` (`Algorithm \ref{alg:MBB}`): trajectory, optimality, and complexity -/

section MBBAlgorithm

variable {E : Type*} [DecidableEq E]

/-- An `n`-step restricted-transition trajectory for Algorithm `MBB` starting at `x₀` toward
target `x'`. -/
structure MBBTraj (h : (E → ℤ) → WithTop ℝ) (b : E → ℤ) (x₀ x' : E → ℤ) (n : ℕ) where
  /-- Sequence of iterates `x_0, x_1, ..., x_n`. -/
  iter : ℕ → E → ℤ
  /-- First coordinate `u_m ∈ E₁ ∩ posSupp (x_m - x')` selected at step `m < n`. -/
  stepU : (m : ℕ) → m < n → E
  /-- Second coordinate `v_m ∈ E₀ ∩ posSupp (x' - x_m)` selected at step `m < n`. -/
  stepV : (m : ℕ) → m < n → E
  /-- Initial iterate `x_0 = x₀`. -/
  iter_zero : iter 0 = x₀
  /-- Minimum restricted transition property at each step `m < n`. -/
  step_min : ∀ (m : ℕ) (hm : m < n),
    IsRestrictedMinTransition h b (iter m) x' (stepU m hm) (stepV m hm)
  /-- Step update `x_{m+1} = x_m - singleVec u_m + singleVec v_m` for `m < n`. -/
  iter_succ : ∀ (m : ℕ) (hm : m < n),
    iter (m + 1) = iter m - singleVec (stepU m hm) + singleVec (stepV m hm)

/-- Terminal iterate `x_n` of an `n`-step `MBBTraj`. -/
def MBBTraj.curr {h : (E → ℤ) → WithTop ℝ} {b : E → ℤ} {x₀ x' : E → ℤ}
    {n : ℕ} (traj : MBBTraj h b x₀ x' n) : E → ℤ := traj.iter n

/-- Extend an `m`-step `MBBTraj` by one minimum restricted transition `(u, v)`. -/
def MBBTraj.extend {h : (E → ℤ) → WithTop ℝ} {b : E → ℤ} {x₀ x' : E → ℤ}
    {m : ℕ} (traj : MBBTraj h b x₀ x' m) (u v : E)
    (hmin : IsRestrictedMinTransition h b (traj.iter m) x' u v) :
    MBBTraj h b x₀ x' (m + 1) where
  iter k := if k = m + 1 then traj.iter m - singleVec u + singleVec v else traj.iter k
  stepU k hk := if hlt : k < m then traj.stepU k hlt else u
  stepV k hk := if hlt : k < m then traj.stepV k hlt else v
  iter_zero := by simp [traj.iter_zero]
  step_min k hk := by
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
    · have hkm : k ≠ m + 1 := by omega
      simp only [hlt, ↓reduceDIte, hkm, ↓reduceIte]
      exact traj.step_min k hlt
    · have hnot : ¬ k < k := Nat.lt_irrefl k
      have hkm : k ≠ k + 1 := by omega
      simp only [hnot, ↓reduceDIte, hkm, ↓reduceIte]
      exact hmin
  iter_succ k hk := by
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
    · have hkm : k ≠ m + 1 := by omega
      have hk1 : k + 1 ≠ m + 1 := by omega
      simp only [hlt, ↓reduceDIte, hkm, hk1, ↓reduceIte]
      exact traj.iter_succ k hlt
    · have hnot : ¬ k < k := Nat.lt_irrefl k
      have hkm : k ≠ k + 1 := by omega
      simp only [hnot, ↓reduceDIte, hkm, ↓reduceIte]

/-- Every `m`-th iterate (`m ≤ n`) lies in `optSliceSet h b (intDot b x₀ - m)`. -/
theorem MBBTraj.mem_optSliceSet_iter [Fintype E] {h : (E → ℤ) → WithTop ℝ} (hh : IsMConvex h)
    {b : E → ℤ} (hb : IsBinaryWeight b) {kUnder kOver : ℤ}
    (hbounds : IsSliceIndexBounds h b kUnder kOver) {x₀ x' : E → ℤ}
    (hx₀ : x₀ ∈ argMinSet h) (hx' : x' ∈ optSliceSet h b kUnder)
    {n : ℕ} (hn : (n : ℤ) ≤ intDot b x₀ - kUnder) (traj : MBBTraj h b x₀ x' n) :
    ∀ m ≤ n, traj.iter m ∈ optSliceSet h b (intDot b x₀ - (m : ℤ)) := by
  have hx₀_opt := argMinSet_mem_optSliceSet (b := b) hx₀
  have hk₀_le : intDot b x₀ ≤ kOver :=
    ((isSliceIndexBounds_iff.mp hbounds).2.2 (intDot b x₀) ⟨x₀, hx₀_opt⟩).2
  intro m; induction m with
  | zero => intro _; simpa [traj.iter_zero] using hx₀_opt
  | succ m ih =>
    intro hm; have hprev := ih (by omega)
    have hglobal := mbb_restricted_min_cost_eq hh hb hbounds (by omega) (by omega) (by omega)
      hprev hx' (traj.step_min m hm)
    have hstep := prop_min_trans_mconvex hh hb hbounds (by omega) (by omega) hprev hglobal
    have heq : intDot b x₀ - (m : ℤ) - 1 = intDot b x₀ - ((m + 1 : ℕ) : ℤ) := by omega
    rw [traj.iter_succ m hm, ← heq]; exact hstep

/-- Every terminal iterate `traj.curr` lies in `optSliceSet h b (intDot b x₀ - n)`. -/
theorem MBBTraj.mem_optSliceSet [Fintype E] {h : (E → ℤ) → WithTop ℝ} (hh : IsMConvex h)
    {b : E → ℤ} (hb : IsBinaryWeight b) {kUnder kOver : ℤ}
    (hbounds : IsSliceIndexBounds h b kUnder kOver) {x₀ x' : E → ℤ}
    (hx₀ : x₀ ∈ argMinSet h) (hx' : x' ∈ optSliceSet h b kUnder)
    {n : ℕ} (hn : (n : ℤ) ≤ intDot b x₀ - kUnder) (traj : MBBTraj h b x₀ x' n) :
    traj.curr ∈ optSliceSet h b (intDot b x₀ - (n : ℤ)) :=
  traj.mem_optSliceSet_iter hh hb hbounds hx₀ hx' hn n le_rfl

/-- Existence of an `n`-step `MBBTraj` from `x₀ ∈ argMinSet h` toward `x' ∈ optSliceSet h b kUnder`
for every `0 ≤ n ≤ intDot b x₀ - kUnder`. -/
theorem MBBTraj.exists_of_le [Fintype E] {h : (E → ℤ) → WithTop ℝ} (hh : IsMConvex h)
    {b : E → ℤ} (hb : IsBinaryWeight b) {kUnder kOver : ℤ}
    (hbounds : IsSliceIndexBounds h b kUnder kOver) {x₀ x' : E → ℤ}
    (hx₀ : x₀ ∈ argMinSet h) (hx' : x' ∈ optSliceSet h b kUnder) :
    ∀ n : ℕ, (n : ℤ) ≤ intDot b x₀ - kUnder → Nonempty (MBBTraj h b x₀ x' n)
  | 0, _ => ⟨{
      iter := fun _ ↦ x₀
      stepU := fun _ hm ↦ (Nat.not_lt_zero _ hm).elim
      stepV := fun _ hm ↦ (Nat.not_lt_zero _ hm).elim
      iter_zero := rfl
      step_min := fun _ hm ↦ (Nat.not_lt_zero _ hm).elim
      iter_succ := fun _ hm ↦ (Nat.not_lt_zero _ hm).elim }⟩
  | m + 1, hm => by
    obtain ⟨prev⟩ := MBBTraj.exists_of_le hh hb hbounds hx₀ hx' m (by omega)
    have hprev := prev.mem_optSliceSet hh hb hbounds hx₀ hx' (by omega)
    have hk₀_le : intDot b x₀ ≤ kOver :=
      ((isSliceIndexBounds_iff.mp hbounds).2.2 (intDot b x₀)
        ⟨x₀, argMinSet_mem_optSliceSet hx₀⟩).2
    obtain ⟨u, hu, v, hv, hmin₀⟩ := prop_MBB hh hb hbounds (by omega) (by omega) (by omega)
      hprev hx'
    obtain ⟨u', v', hmin'⟩ := exists_isRestrictedMinTransition h b (prev.iter m) x'
      ⟨u, v, hu, hv,
        transVec_some_add_eq (prev.iter m) u v ▸ (isMinTransition_iff.mp hmin₀).1.mem_effDom⟩
    exact ⟨prev.extend u' v' hmin'⟩

/-- Transition cost `h(x_m; u_m, v_m)` at step `m < n`. -/
noncomputable def MBBTraj.stepCost {h : (E → ℤ) → WithTop ℝ} {b : E → ℤ} {x₀ x' : E → ℤ}
    {n : ℕ} (traj : MBBTraj h b x₀ x' n) (m : ℕ) (hm : m < n) : ℝ :=
  transCost h (traj.iter m) (traj.stepU m hm) (some (traj.stepV m hm))

/-- Step costs are nonnegative and non-decreasing along `MBBTraj` starting at `x₀ ∈ argMinSet h`. -/
theorem MBBTraj.stepCost_nonneg_and_mono [Fintype E] {h : (E → ℤ) → WithTop ℝ} (hh : IsMConvex h)
    {b : E → ℤ} (hb : IsBinaryWeight b) {kUnder kOver : ℤ}
    (hbounds : IsSliceIndexBounds h b kUnder kOver) {x₀ x' : E → ℤ}
    (hx₀ : x₀ ∈ argMinSet h) (hx' : x' ∈ optSliceSet h b kUnder)
    {n : ℕ} (hn : (n : ℤ) ≤ intDot b x₀ - kUnder) (traj : MBBTraj h b x₀ x' n) :
    (∀ (m : ℕ) (hm : m < n), 0 ≤ traj.stepCost m hm) ∧
      (∀ (m : ℕ) (hm : m + 1 < n), traj.stepCost m (by omega) ≤ traj.stepCost (m + 1) hm) := by
  have hx₀_opt := argMinSet_mem_optSliceSet (b := b) hx₀
  have hk₀_le : intDot b x₀ ≤ kOver :=
    ((isSliceIndexBounds_iff.mp hbounds).2.2 (intDot b x₀) ⟨x₀, hx₀_opt⟩).2
  have hmono : ∀ (m : ℕ) (hm : m + 1 < n),
      traj.stepCost m (by omega) ≤ traj.stepCost (m + 1) hm := by
    intro m hm
    have hm_opt := traj.mem_optSliceSet_iter hh hb hbounds hx₀ hx' hn m (by omega)
    have hm_glob := mbb_restricted_min_cost_eq hh hb hbounds (by omega) (by omega) (by omega)
      hm_opt hx' (traj.step_min m (by omega))
    have hm1_opt := traj.mem_optSliceSet_iter hh hb hbounds hx₀ hx' hn (m + 1) hm.le
    have hm1_glob := mbb_restricted_min_cost_eq hh hb hbounds (by omega) (by omega) (by omega)
      hm1_opt hx' (traj.step_min (m + 1) hm)
    simp only [MBBTraj.stepCost, traj.iter_succ m (by omega)] at hm1_glob ⊢
    exact prop_min_trans_ineq_mconvex hh hb hbounds (by omega) (by omega) hm_opt hm_glob hm1_glob
  refine ⟨fun m hm ↦ ?_, hmono⟩
  induction m with
  | zero =>
    have h0_glob := mbb_restricted_min_cost_eq hh hb hbounds (by omega) (by omega) hk₀_le
      hx₀_opt hx' (by simpa [traj.iter_zero] using traj.step_min 0 hm)
    have hx₁_dom := (isMinTransition_iff.mp h0_glob).1.mem_effDom
    have hle0 := hx₀.2 _ hx₁_dom
    obtain ⟨r₀, hr₀⟩ := exists_coe_of_mem_effDom hx₀.1
    obtain ⟨r₁, hr₁⟩ := exists_coe_of_mem_effDom hx₁_dom
    simp only [MBBTraj.stepCost, traj.iter_zero, transCost_def, hr₀, hr₁, WithTop.untopD_coe]
    rw [hr₀, hr₁, WithTop.coe_le_coe] at hle0; linarith
  | succ m ih => exact (ih (by omega)).trans (hmono m hm)

/-- Points emitted inside the `while k > \underline{k}` loop of Algorithm `MBB`. -/
def MBBTraj.loopEmittedPoints {h : (E → ℤ) → WithTop ℝ} {b : E → ℤ} {x₀ x' : E → ℤ}
    {n : ℕ} (traj : MBBTraj h b x₀ x' n) : Set (E → ℤ) :=
  {x | ∃ (m : ℕ) (hm : m < n), x = traj.iter m ∧ 0 < traj.stepCost m hm}

/-- Complete set of Pareto points produced by `MBBTraj`: the loop-emitted points together with
the terminal iterate `traj.curr` at `k = kUnder`. -/
def MBBTraj.emittedPoints {h : (E → ℤ) → WithTop ℝ} {b : E → ℤ} {x₀ x' : E → ℤ}
    {n : ℕ} (traj : MBBTraj h b x₀ x' n) : Set (E → ℤ) :=
  traj.loopEmittedPoints ∪ {traj.curr}

/-- Complete set of biobjective values `((h x).untopD 0, ⟨b, x⟩)` of `traj.emittedPoints`. -/
noncomputable def MBBTraj.emittedValues [Fintype E] {h : (E → ℤ) → WithTop ℝ} {b : E → ℤ}
    {x₀ x' : E → ℤ} {n : ℕ} (traj : MBBTraj h b x₀ x' n) : Set (ℝ × ℤ) :=
  {p | ∃ x ∈ traj.emittedPoints, p = ((h x).untopD 0, intDot b x)}

private theorem MBBTraj.realVal_iter_succ {h : (E → ℤ) → WithTop ℝ} {b : E → ℤ} {x₀ x' : E → ℤ}
    {n : ℕ} (traj : MBBTraj h b x₀ x' n) {m : ℕ} (hm : m < n) :
    (h (traj.iter (m + 1))).untopD 0 - (h (traj.iter m)).untopD 0 = traj.stepCost m hm := by
  simp only [MBBTraj.stepCost, transCost_def, transVec_some, traj.iter_succ m hm]

private theorem MBBTraj.realVal_iter_sub_bounds {h : (E → ℤ) → WithTop ℝ} {b : E → ℤ}
    {x₀ x' : E → ℤ} {n : ℕ} (traj : MBBTraj h b x₀ x' n) {a c : ℕ} (hac : a ≤ c) (hc : c ≤ n)
    (w₁ w₂ : ℝ)
    (hw : ∀ (r : ℕ), a ≤ r → ∀ (hr : r < c),
      w₁ ≤ traj.stepCost r (lt_of_lt_of_le hr hc) ∧ traj.stepCost r (lt_of_lt_of_le hr hc) ≤ w₂) :
    w₁ * ((c - a : ℕ) : ℝ) ≤ (h (traj.iter c)).untopD 0 - (h (traj.iter a)).untopD 0 ∧
      (h (traj.iter c)).untopD 0 - (h (traj.iter a)).untopD 0 ≤ w₂ * ((c - a : ℕ) : ℝ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hac
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep := traj.realVal_iter_succ (m := a + d) (by omega)
    obtain ⟨hc1, hc2⟩ := hw (a + d) (by omega) (by omega)
    obtain ⟨hih1, hih2⟩ := ih (by omega) (by omega) (fun r hr hr' ↦ hw r hr (by omega))
    have hcast : ((a + (d + 1) - a : ℕ) : ℝ) = ((a + d - a : ℕ) : ℝ) + 1 := by
      have : a + (d + 1) - a = (a + d - a) + 1 := by omega
      rw [this, Nat.cast_add, Nat.cast_one]
    rw [hcast, ← Nat.add_assoc]; exact ⟨by linarith, by linarith⟩

private theorem kUnder_le_of_mem_effDom [Fintype E] {h : (E → ℤ) → WithTop ℝ} (hh : IsMConvex h)
    {b : E → ℤ} (hb : IsBinaryWeight b) {kUnder kOver : ℤ}
    (hbounds : IsSliceIndexBounds h b kUnder kOver) {y : E → ℤ} (hy : y ∈ effDom h) :
    kUnder ≤ intDot b y := by
  by_contra hlt
  have hemp := sliceSet_eq_empty_of_lt hh hb hbounds (not_le.mp hlt)
  have hmem : y ∈ sliceSet h b (intDot b y) := mem_sliceSet_iff.mpr ⟨hy, rfl⟩
  rw [hemp] at hmem; exact hmem

/-- Every point in `traj.emittedPoints` for a full trajectory `n = (intDot b x₀ - kUnder).toNat`
is supported Pareto optimal (`IsSupportedBiobjEfficient h b x`). -/
theorem MBBTraj.isSupportedBiobjEfficient_of_mem_emittedPoints [Fintype E]
    {h : (E → ℤ) → WithTop ℝ} (hh : IsMConvex h) {b : E → ℤ} (hb : IsBinaryWeight b)
    {kUnder kOver : ℤ} (hbounds : IsSliceIndexBounds h b kUnder kOver) {x₀ x' : E → ℤ}
    (hx₀ : x₀ ∈ argMinSet h) (hx' : x' ∈ optSliceSet h b kUnder)
    {n : ℕ} (hn : (n : ℤ) = intDot b x₀ - kUnder) (traj : MBBTraj h b x₀ x' n)
    {x : E → ℤ} (hx : x ∈ traj.emittedPoints) :
    IsSupportedBiobjEfficient h b x := by
  obtain ⟨hnonneg, hmono⟩ := traj.stepCost_nonneg_and_mono hh hb hbounds hx₀ hx' (by omega)
  have hmono_le : ∀ (a c : ℕ) (hac : a ≤ c) (hc : c < n),
      traj.stepCost a (lt_of_le_of_lt hac hc) ≤ traj.stepCost c hc := by
    intro a c hac; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hac
    induction d with
    | zero => intro _; exact le_rfl
    | succ d ih => intro hc; exact (ih (by omega) (by omega)).trans (hmono (a + d) (by omega))
  have hmem_idx : ∃ m ≤ n, x = traj.iter m ∧ (∀ hlt : m < n, 0 < traj.stepCost m hlt) := by
    rcases hx with ⟨m, hm, rfl, hpos⟩ | hcur
    · exact ⟨m, hm.le, rfl, fun _ ↦ hpos⟩
    · rw [Set.mem_singleton_iff] at hcur; subst hcur
      exact ⟨n, le_rfl, rfl, fun hlt ↦ (lt_irrefl n hlt).elim⟩
  obtain ⟨m, hm, rfl, hm_pos⟩ := hmem_idx
  obtain ⟨hm_slice, _⟩ := mem_optSliceSet_iff.mp
    (traj.mem_optSliceSet_iter hh hb hbounds hx₀ hx' (by omega) m hm)
  obtain ⟨hm_dom, hm_dot⟩ := mem_sliceSet_iff.mp hm_slice
  rw [isSupportedBiobjEfficient_iff]; refine ⟨hm_dom, ?_⟩
  have hdot_m : (intDot b (traj.iter m) : ℝ) = (intDot b x₀ : ℝ) - (m : ℝ) := by
    rw [hm_dot, Int.cast_sub, Int.cast_natCast]
  have hslice_bound : ∀ {w : ℝ} {y : E → ℤ} (hy : y ∈ effDom h),
      (∀ c ≤ n, intDot b y = intDot b x₀ - (c : ℤ) →
        (h (traj.iter m)).untopD 0 + w * ((intDot b x₀ : ℝ) - (m : ℝ)) ≤
          (h (traj.iter c)).untopD 0 + w * ((intDot b x₀ : ℝ) - (c : ℝ))) →
      (intDot b x₀ < intDot b y →
        (h (traj.iter m)).untopD 0 + w * ((intDot b x₀ : ℝ) - (m : ℝ)) ≤
          (h x₀).untopD 0 + w * (intDot b x₀ : ℝ)) →
      0 < w →
      1 * (h (traj.iter m)).untopD 0 + w * (intDot b (traj.iter m) : ℝ) ≤
        1 * (h y).untopD 0 + w * (intDot b y : ℝ) := by
    intro w y hy hle_slice hgt_slice hw
    have hy_ge := kUnder_le_of_mem_effDom hh hb hbounds hy
    rw [one_mul, one_mul, hdot_m]
    by_cases hy_le : intDot b y ≤ intDot b x₀
    · obtain ⟨c, hc_eq⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hy_le)
      have hc_le : c ≤ n := by omega
      obtain ⟨hc_slice, hc_min⟩ := mem_optSliceSet_iff.mp
        (traj.mem_optSliceSet_iter hh hb hbounds hx₀ hx' (by omega) c hc_le)
      have hcy := untopD_le_of_mem_effDom (mem_sliceSet_iff.mp hc_slice).1 hy
        (hc_min y (mem_sliceSet_iff.mpr ⟨hy, by omega⟩))
      have hdot_y : (intDot b y : ℝ) = (intDot b x₀ : ℝ) - (c : ℝ) := by
        have : intDot b y = intDot b x₀ - (c : ℤ) := by omega
        rw [this, Int.cast_sub, Int.cast_natCast]
      rw [hdot_y]; nlinarith [hle_slice c hc_le (by omega)]
    · have h0y := untopD_le_of_mem_effDom hx₀.1 hy (hx₀.2 y hy)
      have hdot_y : (intDot b x₀ : ℝ) ≤ (intDot b y : ℝ) := Int.cast_le.mpr (by omega)
      nlinarith [hgt_slice (by omega)]
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos'
  · by_cases hn0 : n = 0
    · subst hn0
      refine ⟨1, 1, zero_lt_one, zero_lt_one, fun y hy ↦ hslice_bound hy ?_ ?_ zero_lt_one⟩
      · intro c hc _
        obtain rfl : c = 0 := by omega
        simp
      · intro _; simp [traj.iter_zero]
    · let w := traj.stepCost 0 (Nat.pos_of_ne_zero hn0)
      refine ⟨1, w, zero_lt_one, hm_pos (Nat.pos_of_ne_zero hn0),
        fun y hy ↦ hslice_bound hy ?_ ?_ (hm_pos (Nat.pos_of_ne_zero hn0))⟩
      · intro c hc _
        have hdiff := (traj.realVal_iter_sub_bounds (Nat.zero_le c) hc w
          (traj.stepCost (n - 1) (by omega))
          (fun r _ hr' ↦ ⟨hmono_le 0 r (Nat.zero_le r) (by omega),
            hmono_le r (n - 1) (by omega) (by omega)⟩)).1
        rw [Nat.sub_zero] at hdiff; simp only [Nat.cast_zero, sub_zero]; linarith
      · intro _; simp [traj.iter_zero]
  · by_cases hm_eq_n : m = n
    · subst hm_eq_n
      by_cases hlast_pos : 0 < traj.stepCost (m - 1) (by omega)
      · let w := traj.stepCost (m - 1) (by omega)
        refine ⟨1, w, zero_lt_one, hlast_pos, fun y hy ↦ hslice_bound hy ?_ ?_ hlast_pos⟩
        · intro c hc _
          have hdiff := (traj.realVal_iter_sub_bounds hc le_rfl 0 w (fun r _ hr' ↦
            ⟨hnonneg r (by omega), hmono_le r (m - 1) (by omega) (by omega)⟩)).2
          rw [Nat.cast_sub hc] at hdiff; linarith
        · intro _
          have hdiff := (traj.realVal_iter_sub_bounds (Nat.zero_le m) le_rfl 0 w (fun r _ hr' ↦
            ⟨hnonneg r (by omega), hmono_le r (m - 1) (by omega) (by omega)⟩)).2
          rw [traj.iter_zero, Nat.sub_zero] at hdiff; linarith
      · have hdiff := (traj.realVal_iter_sub_bounds (Nat.zero_le m) le_rfl 0 0 (fun r _ hr' ↦
          ⟨hnonneg r (by omega),
            (hmono_le r (m - 1) (by omega) (by omega)).trans (not_lt.mp hlast_pos)⟩)).2
        rw [traj.iter_zero, zero_mul] at hdiff
        refine ⟨1, 1, zero_lt_one, zero_lt_one, fun y hy ↦ hslice_bound hy ?_ ?_ zero_lt_one⟩
        · intro c hc _
          obtain ⟨hc_slice, _⟩ := mem_optSliceSet_iff.mp
            (traj.mem_optSliceSet_iter hh hb hbounds hx₀ hx' (by omega) c hc)
          have h0c := untopD_le_of_mem_effDom hx₀.1 (mem_sliceSet_iff.mp hc_slice).1
            (hx₀.2 _ (mem_sliceSet_iff.mp hc_slice).1)
          have hcast : (c : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hc
          linarith
        · intro _; linarith
    · have hm_lt : m < n := Nat.lt_of_le_of_ne hm hm_eq_n
      let w := traj.stepCost m hm_lt
      refine ⟨1, w, zero_lt_one, hm_pos hm_lt, fun y hy ↦ hslice_bound hy ?_ ?_ (hm_pos hm_lt)⟩
      · intro c hc _
        by_cases hmc : m ≤ c
        · have hdiff := (traj.realVal_iter_sub_bounds hmc hc w (traj.stepCost (n - 1) (by omega))
            (fun r hr hr' ↦ ⟨hmono_le m r hr (by omega),
              hmono_le r (n - 1) (by omega) (by omega)⟩)).1
          rw [Nat.cast_sub hmc] at hdiff; linarith
        · have hcm : c ≤ m := Nat.le_of_not_ge hmc
          have hdiff := (traj.realVal_iter_sub_bounds hcm hm 0 w (fun r _ hr' ↦
            ⟨hnonneg r (by omega), hmono_le r m hr'.le hm_lt⟩)).2
          rw [Nat.cast_sub hcm] at hdiff; linarith
      · intro _
        have hdiff := (traj.realVal_iter_sub_bounds (Nat.zero_le m) hm 0 w (fun r _ hr' ↦
          ⟨hnonneg r (by omega), hmono_le r m hr'.le hm_lt⟩)).2
        rw [traj.iter_zero, Nat.sub_zero] at hdiff; linarith

/-- For a full trajectory `n = (intDot b x₀ - kUnder).toNat`, `traj.emittedValues` equals the
complete Pareto optimal value set of `(MBB)`. -/
theorem MBBTraj.emittedValues_eq_paretoOptimalValues [Fintype E] {h : (E → ℤ) → WithTop ℝ}
    (hh : IsMConvex h) {b : E → ℤ} (hb : IsBinaryWeight b) {kUnder kOver : ℤ}
    (hbounds : IsSliceIndexBounds h b kUnder kOver) {x₀ x' : E → ℤ}
    (hx₀ : x₀ ∈ argMinSet h) (hx' : x' ∈ optSliceSet h b kUnder)
    {n : ℕ} (hn : (n : ℤ) = intDot b x₀ - kUnder) (traj : MBBTraj h b x₀ x' n) :
    traj.emittedValues =
      {p : ℝ × ℤ | ∃ y : E → ℤ,
        IsBiobjEfficient (effDom h) h (fun z ↦ intDot b z) y ∧
          p = ((h y).untopD 0, intDot b y)} := by
  obtain ⟨hnonneg, _⟩ := traj.stepCost_nonneg_and_mono hh hb hbounds hx₀ hx' (by omega)
  ext p; constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, (traj.isSupportedBiobjEfficient_of_mem_emittedPoints
      hh hb hbounds hx₀ hx' hn hx).isBiobjEfficient, rfl⟩
  · rintro ⟨y, hy_eff, rfl⟩
    have hy_dom : y ∈ effDom h := hy_eff.1
    have hy_ge := kUnder_le_of_mem_effDom hh hb hbounds hy_dom
    have hy_le : intDot b y ≤ intDot b x₀ := by
      by_contra hgt
      have heq := (hy_eff.2 x₀ hx₀.1 (hx₀.2 y hy_dom) (by dsimp only; omega)).2
      dsimp only at heq; omega
    obtain ⟨c, hc_eq⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hy_le)
    have hc_le : c ≤ n := by omega
    obtain ⟨hc_slice, hc_min⟩ := mem_optSliceSet_iff.mp
      (traj.mem_optSliceSet_iter hh hb hbounds hx₀ hx' (by omega) c hc_le)
    obtain ⟨hc_dom, hc_dot⟩ := mem_sliceSet_iff.mp hc_slice
    have hval_eq : h (traj.iter c) = h y :=
      (hy_eff.2 (traj.iter c) hc_dom
        (hc_min y (mem_sliceSet_iff.mpr ⟨hy_dom, by omega⟩)) (by dsimp only; omega)).1
    refine ⟨traj.iter c, ?_, by rw [hval_eq, hc_dot]; congr 1; omega⟩
    by_cases hc_n : c = n
    · subst hc_n; right; rfl
    · left
      have hc_lt : c < n := Nat.lt_of_le_of_ne hc_le hc_n
      refine ⟨c, hc_lt, rfl, ?_⟩
      by_contra hnot_pos
      have hcost0 := le_antisymm (not_lt.mp hnot_pos) (hnonneg c hc_lt)
      obtain ⟨hc1_slice, _⟩ := mem_optSliceSet_iff.mp
        (traj.mem_optSliceSet_iter hh hb hbounds hx₀ hx' (by omega) (c + 1) hc_lt)
      obtain ⟨hc1_dom, hc1_dot⟩ := mem_sliceSet_iff.mp hc1_slice
      have hreal_eq := traj.realVal_iter_succ hc_lt
      rw [hcost0] at hreal_eq
      obtain ⟨r₁, hr₁⟩ := exists_coe_of_mem_effDom hc1_dom
      obtain ⟨r₀, hr₀⟩ := exists_coe_of_mem_effDom hc_dom
      rw [hr₁, hr₀, WithTop.untopD_coe, WithTop.untopD_coe] at hreal_eq
      have hh_eq : h (traj.iter (c + 1)) = h y := by
        rw [← hval_eq, hr₁, hr₀]; congr 1; linarith
      have hdot_eq' := (hy_eff.2 (traj.iter (c + 1)) hc1_dom (by rw [hh_eq])
        (by dsimp only; omega)).2
      dsimp only at hdot_eq'; rw [hc1_dot] at hdot_eq'; omega

/-- On a `{0, 1}` effective domain, a restricted transition `(u, v)` from `x` toward `x'`
deletes `u` from `posSupp (x - x')` and `v` from `posSupp (x' - x)`. -/
theorem posSupp_step_sdiff_of_zero_one {h : (E → ℤ) → WithTop ℝ} {b : E → ℤ}
    (h01 : ∀ x ∈ effDom h, ∀ e : E, x e = 0 ∨ x e = 1)
    {x x' : E → ℤ} (hx : x ∈ effDom h) (hx' : x' ∈ effDom h) {u v : E}
    (hr : IsRestrictedTransition h b x x' u v) :
    posSupp ((x - singleVec u + singleVec v) - x') = posSupp (x - x') \ {u} ∧
      posSupp (x' - (x - singleVec u + singleVec v)) = posSupp (x' - x) \ {v} := by
  have huv : u ≠ v := hr.isTransition.ne_of_some
  have hu_supp : x' u < x u := posSupp_sub_iff.mp hr.1.2
  have hv_supp : x v < x' v := posSupp_sub_iff.mp hr.2.1.2
  have hxu : x u = 1 := by
    rcases h01 x hx u with h0 | h1 <;> rcases h01 x' hx' u with h0' | h1' <;> omega
  have hx'u : x' u = 0 := by
    rcases h01 x hx u with h0 | h1 <;> rcases h01 x' hx' u with h0' | h1' <;> omega
  have hxv : x v = 0 := by
    rcases h01 x hx v with h0 | h1 <;> rcases h01 x' hx' v with h0' | h1' <;> omega
  have hx'v : x' v = 1 := by
    rcases h01 x hx v with h0 | h1 <;> rcases h01 x' hx' v with h0' | h1' <;> omega
  refine ⟨Set.ext fun e ↦ ?_, Set.ext fun e ↦ ?_⟩
  · simp only [posSupp_sub_iff, Set.mem_sdiff, Set.mem_singleton_iff, Pi.sub_apply, Pi.add_apply]
    by_cases heu : e = u
    · subst heu; simp [singleVec_apply_of_ne huv, hxu, hx'u]
    · by_cases hev : e = v
      · subst hev; simp [huv.symm, hxv, hx'v]
      · simp [singleVec_apply_of_ne hev, heu]
  · simp only [posSupp_sub_iff, Set.mem_sdiff, Set.mem_singleton_iff, Pi.sub_apply, Pi.add_apply]
    by_cases hev : e = v
    · subst hev; simp [singleVec_apply_of_ne huv.symm, hxv, hx'v]
    · by_cases heu : e = u
      · subst heu; simp [huv, hxu, hx'u]
      · simp [singleVec_apply_of_ne heu, hev]

omit [DecidableEq E] in
private theorem card_filter_posSupp_step [Fintype E] {n : ℕ} (iter : ℕ → E → ℤ)
    (step : (m : ℕ) → m < n → E) (x₀ y : E → ℤ) (h0 : iter 0 = x₀)
    (hstep : ∀ (m : ℕ) (hm : m < n),
      posSupp (iter (m + 1) - y) = posSupp (iter m - y) \ {step m hm} ∧
        step m hm ∈ posSupp (iter m - y)) :
    (Finset.univ.filter (fun e : E ↦ 0 < (iter n - y) e)).card + n =
      (Finset.univ.filter (fun e : E ↦ 0 < (x₀ - y) e)).card := by
  classical
  have hrec : ∀ m ≤ n,
      (Finset.univ.filter (fun e : E ↦ 0 < (iter m - y) e)).card + m =
        (Finset.univ.filter (fun e : E ↦ 0 < (x₀ - y) e)).card := by
    intro m; induction m with
    | zero => intro _; simp [h0]
    | succ m ih =>
      intro hm
      obtain ⟨hsdiff, hmem⟩ := hstep m hm
      have hfilt : Finset.univ.filter (fun e : E ↦ 0 < (iter (m + 1) - y) e) =
          (Finset.univ.filter (fun e : E ↦ 0 < (iter m - y) e)).erase (step m hm) := by
        ext e; have := Set.ext_iff.mp hsdiff e
        simp only [posSupp_sub_iff, Set.mem_sdiff, Set.mem_singleton_iff] at this
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Pi.sub_apply,
          sub_pos]; tauto
      have hmem' : step m hm ∈ Finset.univ.filter (fun e : E ↦ 0 < (iter m - y) e) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, sub_pos.mpr (posSupp_sub_iff.mp hmem)⟩
      rw [hfilt, Finset.card_erase_of_mem hmem']
      have hpos := Finset.card_pos.mpr ⟨step m hm, hmem'⟩
      have hih := ih (by omega); omega
  exact hrec n le_rfl

/-- On a `{0, 1}` effective domain, `posSupp (traj.curr - x')` and `posSupp (x' - traj.curr)`
are finite and shrink by `1` at every step of `MBBTraj`. -/
theorem MBBTraj.card_posSupp_add_steps_eq [Fintype E] {h : (E → ℤ) → WithTop ℝ} {b : E → ℤ}
    (h01 : ∀ x ∈ effDom h, ∀ e : E, x e = 0 ∨ x e = 1)
    {x₀ x' : E → ℤ} (hx₀ : x₀ ∈ effDom h) (hx' : x' ∈ effDom h)
    {n : ℕ} (traj : MBBTraj h b x₀ x' n) :
    (posSupp (traj.curr - x')).Finite ∧ (posSupp (x' - traj.curr)).Finite ∧
      (Finset.univ.filter (fun e : E ↦ 0 < (traj.curr - x') e)).card + n =
        (Finset.univ.filter (fun e : E ↦ 0 < (x₀ - x') e)).card ∧
      (Finset.univ.filter (fun e : E ↦ 0 < (x' - traj.curr) e)).card + n =
        (Finset.univ.filter (fun e : E ↦ 0 < (x' - x₀) e)).card := by
  have hdom : ∀ m ≤ n, traj.iter m ∈ effDom h := by
    intro m; induction m with
    | zero => intro _; simpa [traj.iter_zero] using hx₀
    | succ m ih => intro hm; rw [traj.iter_succ m hm]; exact (traj.step_min m hm).1.2.2
  have hneg : ∀ a c : E → ℤ, -a - -c = c - a := fun a c ↦ by ext e; simp; ring
  refine ⟨Set.toFinite _, Set.toFinite _,
    card_filter_posSupp_step traj.iter traj.stepU x₀ x' traj.iter_zero fun m hm ↦ ?_,
    ?_⟩
  · have hmin := traj.step_min m hm
    rw [traj.iter_succ m hm]
    exact ⟨(posSupp_step_sdiff_of_zero_one h01 (hdom m (by omega)) hx' hmin.1).1, hmin.1.1.2⟩
  · convert card_filter_posSupp_step (fun m ↦ -traj.iter m) traj.stepV (-x₀) (-x')
      (by simp [traj.iter_zero]) fun m hm ↦ by
        have hmin := traj.step_min m hm
        rw [traj.iter_succ m hm, hneg, hneg]
        exact ⟨(posSupp_step_sdiff_of_zero_one h01 (hdom m (by omega)) hx' hmin.1).2, hmin.1.2.1.2⟩
      using 2 <;> simp [MBBTraj.curr]

/-- Counterexample showing that omitting the post-loop emission `(h(x), \underline{k})` in
Algorithm 2 (`\label{alg:MBB}`, lines 814–825) misses the Pareto optimal point at level
`\underline{k}`: for `h = indicatorTop {singleVec 0}` on `Fin 1 → ℤ` and `b = 1`, the unique
feasible point `singleVec 0` is Pareto optimal at level `\underline{k} = 1`, yet the `0`-step
trajectory's `loopEmittedPoints` is empty (`loopEmittedPoints ≠ emittedPoints`). -/
theorem algorithm_MBB_loop_incomplete_erratum :
    let h : (Fin 1 → ℤ) → WithTop ℝ := indicatorTop {singleVec (0 : Fin 1)}
    let b : Fin 1 → ℤ := fun _ ↦ 1
    let x₀ : Fin 1 → ℤ := singleVec (0 : Fin 1)
    ∃ traj : MBBTraj h b x₀ x₀ 0,
      IsMConvex h ∧ IsBinaryWeight b ∧ IsSliceIndexBounds h b 1 1 ∧
      x₀ ∈ argMinSet h ∧ x₀ ∈ optSliceSet h b 1 ∧
      IsBiobjEfficient (effDom h) h (fun z ↦ intDot b z) x₀ ∧
      traj.loopEmittedPoints = ∅ ∧ x₀ ∈ traj.emittedPoints := by
  intro h b x₀
  have hM : IsMConvex h := by
    rw [isMConvex_iff, effDom_indicatorTop]
    refine ⟨⟨x₀, Set.mem_singleton _⟩, fun x hx y hy u hu ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hx hy; subst hx hy
    simp at hu
  have hb : IsBinaryWeight b := isBinaryWeight_iff.mpr fun _ ↦ Or.inr rfl
  have hx₀_dom : x₀ ∈ effDom h := by rw [effDom_indicatorTop]; rfl
  have hx₀_min : x₀ ∈ argMinSet h := by
    rw [mem_argMinSet_iff]; refine ⟨hx₀_dom, fun y hy ↦ ?_⟩
    rw [effDom_indicatorTop, Set.mem_singleton_iff] at hy; subst hy; exact le_rfl
  have hx₀_sl : x₀ ∈ sliceSet h b 1 := mem_sliceSet_iff.mpr ⟨hx₀_dom, by simp [b, x₀]⟩
  have hx₀_opt : x₀ ∈ optSliceSet h b 1 := by
    rw [mem_optSliceSet_iff]; refine ⟨hx₀_sl, fun y hy ↦ ?_⟩
    have hy' := (mem_sliceSet_iff.mp hy).1
    rw [effDom_indicatorTop, Set.mem_singleton_iff] at hy'; subst hy'; exact le_rfl
  have hbounds : IsSliceIndexBounds h b 1 1 := by
    rw [isSliceIndexBounds_iff]; refine ⟨⟨x₀, hx₀_opt⟩, ⟨x₀, hx₀_opt⟩, fun k ⟨y, hy⟩ ↦ ?_⟩
    have hy_sl := (mem_optSliceSet_iff.mp hy).1
    have hy_dom := (mem_sliceSet_iff.mp hy_sl).1
    rw [effDom_indicatorTop, Set.mem_singleton_iff] at hy_dom; subst hy_dom
    have hk := (mem_sliceSet_iff.mp hy_sl).2; simp [b] at hk; omega
  obtain ⟨traj⟩ := MBBTraj.exists_of_le hM hb hbounds hx₀_min hx₀_opt 0 (by simp [b, x₀])
  refine ⟨traj, hM, hb, hbounds, hx₀_min, hx₀_opt, ?_, ?_,
    Or.inr (Set.mem_singleton_iff.mpr traj.iter_zero.symm)⟩
  · refine ⟨hx₀_dom, fun y hy _ _ ↦ ?_⟩
    rw [effDom_indicatorTop, Set.mem_singleton_iff] at hy; subst hy; exact ⟨rfl, rfl⟩
  · ext z; simp [MBBTraj.loopEmittedPoints]

end MBBAlgorithm

end Papers.arxiv_2507_23423
