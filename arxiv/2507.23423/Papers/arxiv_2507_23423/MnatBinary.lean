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

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Biobjective Optimization with M$^\natural$-Convex and Binary Linear Functions (`M^\natural BB`)

This module formalizes Section 3 of Ellen H. Fukuda, Satoru Iwata, and
Itsuki Nakagawa, *"Biobjective optimization with M-convex functions"* (`arXiv:2507.23423`),
treating $\min_{x \in \mathrm{dom}\,g} (g(x), \langle b, x \rangle)$ for an M$^\natural$-convex
function $g \colon \mathbb{Z}^E \to \overline{\mathbb{R}}$ and binary weights $b \colon E \to
\{0, 1\}$.

## Main declarations

- `Papers.arxiv_2507_23423.sliceSet_nonempty_of_between`,
  `Papers.arxiv_2507_23423.lemma_T_k_nonempty`,
  `Papers.arxiv_2507_23423.lemma_T_k_nonempty_of_finite`: interval nonemptiness of slices
  $\mathcal{P}_k$ and optimal slices $\mathcal{T}_k$ for $\underline{k} \le k \le \bar{k}$.
- `Papers.arxiv_2507_23423.intDot_le_of_no_transition`,
  `Papers.arxiv_2507_23423.lemma_no_transition`: points admitting no transition minimize
  $\langle b, \cdot \rangle$ at level $\underline{k}$.
- `Papers.arxiv_2507_23423.prop_min_trans`, `Papers.arxiv_2507_23423.prop_min_trans_ineq`:
  minimum transitions preserve slice optimality and have non-increasing costs along descent.
- `Papers.arxiv_2507_23423.theorem_Pareto_g`, `Papers.arxiv_2507_23423.theorem_Pareto`:
  strict increase of $g$ and supported Pareto optimality along minimum-transition chains.
- `Papers.arxiv_2507_23423.MnatBBTraj`, `Papers.arxiv_2507_23423.exists_mnatBBTraj`,
  `Papers.arxiv_2507_23423.MnatBBTraj.steps_eq`,
  `Papers.arxiv_2507_23423.MnatBBTraj.emitted_isSupportedBiobjEfficient`,
  `Papers.arxiv_2507_23423.MnatBBTraj.emittedValues_eq_paretoValues`: existence, iteration
  count, soundness, and completeness of Algorithm 1.

## Source correspondence

Anchored to `main_paper.tex` (`arXiv:2507.23423`, Section 3):

- Lemma 1: `sliceSet_nonempty_of_between`, `lemma_T_k_nonempty`.
- Lemma 2: `intDot_le_of_no_transition`, `lemma_no_transition`.
- Proposition 1: `prop_min_trans`.
- Proposition 2: `prop_min_trans_ineq`.
- Theorem 1: `theorem_Pareto_g`.
- Theorem 2: `theorem_Pareto`.
- Algorithm 1: `MnatBBTraj`, `exists_mnatBBTraj`, `MnatBBTraj.steps_eq`,
  `MnatBBTraj.emitted_isSupportedBiobjEfficient`, `MnatBBTraj.emittedValues_eq_paretoValues`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_23423

open DiscreteConvex Multiobjective

/-! ### Private auxiliary lemmas -/

section Helpers

variable {E : Type*}

private theorem mem_effDom_both_of_add_le {g : (E → ℤ) → WithTop ℝ} {a b x y : E → ℤ}
    (hx : x ∈ effDom g) (hy : y ∈ effDom g) (hle : g a + g b ≤ g x + g y) :
    a ∈ effDom g ∧ b ∈ effDom g := by
  have hxy : g x + g y ≠ ⊤ := WithTop.add_ne_top.mpr ⟨hx, hy⟩
  refine ⟨fun ha ↦ hxy ?_, fun hb ↦ hxy ?_⟩
  · rw [ha, WithTop.top_add] at hle; exact top_unique hle
  · rw [hb, WithTop.add_top] at hle; exact top_unique hle

private theorem exists_oneIndex_posSupp_of_intDot_lt [Fintype E] {b : E → ℤ}
    (hb : IsBinaryWeight b) {x y : E → ℤ} (hlt : intDot b x < intDot b y) :
    ∃ u ∈ oneIndexSet b, u ∈ posSupp (y - x) := by
  by_contra hall; push Not at hall
  have hle : intDot b y ≤ intDot b x := by
    rw [← sub_nonpos, ← intDot_sub_right, intDot_def]
    refine Finset.sum_nonpos fun e _ ↦ ?_
    rcases isBinaryWeight_iff.mp hb e with hb0 | hb1
    · simp [hb0]
    · have hnot := hall e (mem_oneIndexSet_iff.mpr hb1); rw [posSupp_sub_iff, not_lt] at hnot
      rw [hb1, one_mul]; exact sub_nonpos.mpr hnot
  omega

private theorem exists_min_l1Norm_on {S : Set (E → ℤ)} [Fintype E] (hne : S.Nonempty)
    (x₀ : E → ℤ) : ∃ y ∈ S, ∀ z ∈ S, l1Norm (y - x₀) ≤ l1Norm (z - x₀) := by
  classical
  have hex : ∃ n : ℕ, ∃ y ∈ S, l1Norm (y - x₀) = (n : ℤ) := by
    obtain ⟨y, hy⟩ := hne; have hnn := l1Norm_nonneg (y - x₀)
    exact ⟨(l1Norm (y - x₀)).toNat, y, hy, by omega⟩
  obtain ⟨y, hy, _⟩ := Nat.find_spec hex
  refine ⟨y, hy, fun z hz ↦ ?_⟩
  by_contra hlt; push Not at hlt; have hnn := l1Norm_nonneg (z - x₀)
  exact Nat.find_min hex (by omega : (l1Norm (z - x₀)).toNat < Nat.find hex) ⟨z, hz, by omega⟩

private theorem sliceSet_nonempty_between_aux [Fintype E] [DecidableEq E]
    {g : (E → ℤ) → WithTop ℝ} (hg : IsMNatConvex g) {b : E → ℤ} (hb : IsBinaryWeight b)
    (k : ℤ) (n : ℕ) : ∀ x ∈ effDom g, ∀ y ∈ effDom g,
      intDot b x ≤ k → k ≤ intDot b y → l1Norm (x - y) ≤ (n : ℤ) →
      (sliceSet g b k).Nonempty := by
  induction n with
  | zero =>
    intro x hx y _ hxk hky hle
    have hxy : x = y := sub_eq_zero.mp (l1Norm_eq_zero_iff.mp (le_antisymm hle (l1Norm_nonneg _)))
    subst hxy; exact ⟨x, mem_sliceSet_iff.mpr ⟨hx, le_antisymm hxk hky⟩⟩
  | succ m ih =>
    intro x hx y hy hxk hky hle
    rcases eq_or_lt_of_le hxk with hxeq | hxlt
    · exact ⟨x, mem_sliceSet_iff.mpr ⟨hx, hxeq⟩⟩
    · rcases eq_or_lt_of_le hky with hyeq | hylt
      · exact ⟨y, mem_sliceSet_iff.mpr ⟨hy, hyeq.symm⟩⟩
      · obtain ⟨u, hu1, hu⟩ := exists_oneIndex_posSupp_of_intDot_lt hb (hxlt.trans hylt)
        rcases hg.2 y hy x hx u hu with hleft | ⟨v, hv, hright⟩
        · have hy' := (mem_effDom_both_of_add_le hy hx hleft).1
          have hdot' : k ≤ intDot b (y - singleVec u) := by
            rw [intDot_sub_right, intDot_singleVec, mem_oneIndexSet_iff.mp hu1]; omega
          have hnorm' : l1Norm (x - (y - singleVec u)) ≤ (m : ℤ) := by
            rw [l1Norm_sub_symm, l1Norm_sub_step_one_sub hu, l1Norm_sub_symm]; omega
          exact ih x hx (y - singleVec u) hy' hxk hdot' hnorm'
        · obtain ⟨hy', hx'⟩ := mem_effDom_both_of_add_le hy hx hright
          rcases isBinaryWeight_iff.mp hb v with hv0 | hv1
          · have hdot' : k ≤ intDot b (y - singleVec u + singleVec v) := by
              rw [intDot_add_right, intDot_sub_right, intDot_singleVec, intDot_singleVec,
                mem_oneIndexSet_iff.mp hu1, hv0]; omega
            have hnorm' : l1Norm (x - (y - singleVec u + singleVec v)) ≤ (m : ℤ) := by
              have hrew : y - singleVec u + singleVec v = y + singleVec v - singleVec u := by
                ext e; simp; ring
              rw [l1Norm_sub_symm, hrew, l1Norm_sub_step_two hv hu, l1Norm_sub_symm]; omega
            exact ih x hx (y - singleVec u + singleVec v) hy' hxk hdot' hnorm'
          · have hdot' : intDot b (x + singleVec u - singleVec v) ≤ k := by
              rw [intDot_sub_right, intDot_add_right, intDot_singleVec, intDot_singleVec,
                mem_oneIndexSet_iff.mp hu1, hv1]; omega
            have hnorm' : l1Norm ((x + singleVec u - singleVec v) - y) ≤ (m : ℤ) := by
              rw [l1Norm_sub_step_two hu hv]; omega
            exact ih (x + singleVec u - singleVec v) hx' y hy hdot' hky hnorm'

end Helpers

/-! ### Nonemptiness of intermediate slices -/

section SliceNonempty

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- If `sliceSet g b k₁` and `sliceSet g b k₂` are nonempty for an M$^\natural$-convex function `g`
and binary weights `b`, then `sliceSet g b k` is nonempty for every `k₁ ≤ k ≤ k₂`. -/
theorem sliceSet_nonempty_of_between {g : (E → ℤ) → WithTop ℝ} (hg : IsMNatConvex g)
    {b : E → ℤ} (hb : IsBinaryWeight b) {k₁ k₂ k : ℤ}
    (hne₁ : (sliceSet g b k₁).Nonempty) (hne₂ : (sliceSet g b k₂).Nonempty)
    (hk₁ : k₁ ≤ k) (hk₂ : k ≤ k₂) : (sliceSet g b k).Nonempty := by
  obtain ⟨x₁, hx₁⟩ := hne₁; obtain ⟨x₂, hx₂⟩ := hne₂
  rw [mem_sliceSet_iff] at hx₁ hx₂; have hnn := l1Norm_nonneg (x₁ - x₂)
  exact sliceSet_nonempty_between_aux hg hb k (l1Norm (x₁ - x₂)).toNat
    x₁ hx₁.1 x₂ hx₂.1 (hx₁.2 ▸ hk₁) (hx₂.2 ▸ hk₂) (by omega)

/-- Lemma: for an M$^\natural$-convex function `g` whose nonempty
slices attain their minima and binary weights `b`, `optSliceSet g b k` is nonempty for all
`kUnder ≤ k ≤ kOver`. -/
theorem lemma_T_k_nonempty {g : (E → ℤ) → WithTop ℝ} (hg : IsMNatConvex g)
    {b : E → ℤ} (hb : IsBinaryWeight b)
    (hatt : ∀ i : ℤ, (sliceSet g b i).Nonempty → (optSliceSet g b i).Nonempty)
    {kUnder kOver k : ℤ} (hbnds : IsSliceIndexBounds g b kUnder kOver)
    (hk₁ : kUnder ≤ k) (hk₂ : k ≤ kOver) : (optSliceSet g b k).Nonempty := by
  rw [isSliceIndexBounds_iff] at hbnds
  exact hatt k (sliceSet_nonempty_of_between hg hb
    (hbnds.1.mono (optSliceSet_subset_sliceSet g b kUnder))
    (hbnds.2.1.mono (optSliceSet_subset_sliceSet g b kOver)) hk₁ hk₂)

/-- Specialization of `lemma_T_k_nonempty` when `effDom g` is finite. -/
theorem lemma_T_k_nonempty_of_finite {g : (E → ℤ) → WithTop ℝ} (hg : IsMNatConvex g)
    {b : E → ℤ} (hb : IsBinaryWeight b) (hfin : (effDom g).Finite)
    {kUnder kOver k : ℤ} (hbnds : IsSliceIndexBounds g b kUnder kOver)
    (hk₁ : kUnder ≤ k) (hk₂ : k ≤ kOver) : (optSliceSet g b k).Nonempty :=
  lemma_T_k_nonempty hg hb (exists_isSliceIndexBounds_of_finite b hg.effDom_nonempty hfin).1
    hbnds hk₁ hk₂

end SliceNonempty

/-! ### No-transition lemma -/

section NoTransition

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- If `x ∈ effDom g` admits no transition `(u, v)`, then `intDot b x ≤ intDot b y` for every
`y ∈ effDom g`. -/
theorem intDot_le_of_no_transition {g : (E → ℤ) → WithTop ℝ} (hg : IsMNatConvex g)
    {b : E → ℤ} (hb : IsBinaryWeight b) {x : E → ℤ} (hx : x ∈ effDom g)
    (hno : ¬ ∃ u : E, ∃ v : Option E, IsTransition g b x u v)
    {y : E → ℤ} (hy : y ∈ effDom g) : intDot b x ≤ intDot b y := by
  by_contra hlt; push Not at hlt
  have hslice_ne : (sliceSet g b (intDot b x - 1)).Nonempty :=
    sliceSet_nonempty_of_between hg hb
      ⟨y, mem_sliceSet_iff.mpr ⟨hy, rfl⟩⟩ ⟨x, mem_sliceSet_iff.mpr ⟨hx, rfl⟩⟩
      (by omega) (by omega)
  obtain ⟨y₀, hy₀, hy₀_min⟩ := exists_min_l1Norm_on hslice_ne x
  rw [mem_sliceSet_iff] at hy₀
  obtain ⟨u, hu1, hu⟩ :=
    exists_oneIndex_posSupp_of_intDot_lt hb (x := y₀) (y := x) (by rw [hy₀.2]; omega)
  rcases hg.2 x hx y₀ hy₀.1 u hu with hleft | ⟨v, hv, hright⟩
  · have hx' := (mem_effDom_both_of_add_le hx hy₀.1 hleft).1
    refine hno ⟨u, none, isTransition_iff.mpr ⟨hu1, (fun _ h ↦ by cases h), ?_⟩⟩
    simpa only [transVec_none, add_zero] using hx'
  · obtain ⟨hx', hy'⟩ := mem_effDom_both_of_add_le hx hy₀.1 hright
    rcases isBinaryWeight_iff.mp hb v with hv0 | hv1
    · exact hno ⟨u, some v, isTransition_iff.mpr
        ⟨hu1, fun e he ↦ mem_zeroIndexSet_iff.mpr (Option.some.inj he ▸ hv0),
          by simpa only [transVec_some] using hx'⟩⟩
    · have hy'_slice : y₀ + singleVec u - singleVec v ∈ sliceSet g b (intDot b x - 1) := by
        rw [mem_sliceSet_iff]; refine ⟨hy', ?_⟩
        rw [intDot_sub_right, intDot_add_right, intDot_singleVec, intDot_singleVec,
          hy₀.2, mem_oneIndexSet_iff.mp hu1, hv1]; ring
      have hnorm : l1Norm ((y₀ + singleVec u - singleVec v) - x) < l1Norm (y₀ - x) := by
        rw [l1Norm_sub_step_two hu hv]; omega
      exact not_lt_of_ge (hy₀_min _ hy'_slice) hnorm

/-- Lemma: if `x ∈ effDom g` admits no transition, then
`intDot b x = kUnder`. -/
theorem lemma_no_transition {g : (E → ℤ) → WithTop ℝ} (hg : IsMNatConvex g)
    {b : E → ℤ} (hb : IsBinaryWeight b)
    (hatt : ∀ i : ℤ, (sliceSet g b i).Nonempty → (optSliceSet g b i).Nonempty)
    {kUnder kOver : ℤ} (hbnds : IsSliceIndexBounds g b kUnder kOver)
    {x : E → ℤ} (hx : x ∈ effDom g)
    (hno : ¬ ∃ u : E, ∃ v : Option E, IsTransition g b x u v) : intDot b x = kUnder := by
  rw [isSliceIndexBounds_iff] at hbnds
  obtain ⟨xUnder, hxUnder⟩ := hbnds.1; rw [mem_optSliceSet_iff, mem_sliceSet_iff] at hxUnder
  exact le_antisymm (hxUnder.1.2 ▸ intDot_le_of_no_transition hg hb hx hno hxUnder.1.1)
    (hbnds.2.2 (intDot b x) (hatt (intDot b x) ⟨x, mem_sliceSet_iff.mpr ⟨hx, rfl⟩⟩)).1

end NoTransition

/-! ### Minimum transitions (`\label{prop:min_trans}` and `\label{prop:min_trans_ineq}`) -/

section MinimumTransitions

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Proposition: for `kUnder + 1 ≤ k ≤ kOver` and
`x_k ∈ optSliceSet g b k`, applying any minimum transition `(uStar, vStar)` produces a point in
`optSliceSet g b (k - 1)`. -/
theorem prop_min_trans {g : (E → ℤ) → WithTop ℝ} (hg : IsMNatConvex g)
    {b : E → ℤ} (hb : IsBinaryWeight b)
    (hatt : ∀ i : ℤ, (sliceSet g b i).Nonempty → (optSliceSet g b i).Nonempty)
    {kUnder kOver k : ℤ} (hbnds : IsSliceIndexBounds g b kUnder kOver)
    (hk₁ : kUnder + 1 ≤ k) (hk₂ : k ≤ kOver)
    {x_k : E → ℤ} (hxk : x_k ∈ optSliceSet g b k)
    {uStar : E} {vStar : Option E} (hmin : IsMinTransition g b x_k uStar vStar) :
    x_k - singleVec uStar + transVec vStar ∈ optSliceSet g b (k - 1) := by
  have hTkm1 := lemma_T_k_nonempty hg hb hatt hbnds (k := k - 1) (by omega) (by omega)
  obtain ⟨x', hx', hx'_min⟩ := exists_min_l1Norm_on hTkm1 x_k
  rw [mem_optSliceSet_iff, mem_sliceSet_iff] at hxk hx'
  obtain ⟨u, hu1, hu⟩ :=
    exists_oneIndex_posSupp_of_intDot_lt hb (x := x') (y := x_k) (by rw [hx'.1.2, hxk.1.2]; omega)
  have hex_opt : ∃ u₀ : E, ∃ v₀ : Option E,
      IsTransition g b x_k u₀ v₀ ∧ x_k - singleVec u₀ + transVec v₀ ∈ optSliceSet g b (k - 1) := by
    rcases hg.2 x_k hxk.1.1 x' hx'.1.1 u hu with hleft | ⟨v, hv, hright⟩
    · obtain ⟨hx_sub_dom, hx'_add_dom⟩ := mem_effDom_both_of_add_le hxk.1.1 hx'.1.1 hleft
      have hx_sub_sl := mem_sliceSet_sub_singleVec_of_mem_oneIndexSet
        (mem_sliceSet_iff.mpr hxk.1) hu1 hx_sub_dom
      have hx'_add_sl := mem_sliceSet_add_singleVec_of_mem_oneIndexSet
        (mem_sliceSet_iff.mpr hx'.1) hu1 hx'_add_dom
      have hg1 := hx'.2 _ hx_sub_sl; have hg2 := hxk.2 _ hx'_add_sl
      obtain ⟨rx, hrx⟩ := exists_coe_of_mem_effDom hxk.1.1
      obtain ⟨rx', hrx'⟩ := exists_coe_of_mem_effDom hx'.1.1
      obtain ⟨r1, hr1⟩ := exists_coe_of_mem_effDom hx_sub_dom
      obtain ⟨r2, hr2⟩ := exists_coe_of_mem_effDom hx'_add_dom
      simp only [hrx, hrx', hr1, hr2, ← WithTop.coe_add, WithTop.coe_le_coe] at hleft hg1 hg2
      have hge1 : g (x_k - singleVec u) ≤ g x' := by rw [hr1, hrx', WithTop.coe_le_coe]; linarith
      have hopt_sub := mem_optSliceSet_of_mem_sliceSet_of_le
        (mem_optSliceSet_iff.mpr ⟨mem_sliceSet_iff.mpr hx'.1, hx'.2⟩) hx_sub_sl hge1
      refine ⟨u, none, isTransition_iff.mpr ⟨hu1, (fun _ h ↦ by cases h), ?_⟩, ?_⟩
      · simpa only [transVec_none, add_zero] using hx_sub_dom
      · simpa only [transVec_none, add_zero] using hopt_sub
    · obtain ⟨hx_sw_dom, hx'_sw_dom⟩ := mem_effDom_both_of_add_le hxk.1.1 hx'.1.1 hright
      obtain ⟨rx, hrx⟩ := exists_coe_of_mem_effDom hxk.1.1
      obtain ⟨rx', hrx'⟩ := exists_coe_of_mem_effDom hx'.1.1
      obtain ⟨r1, hr1⟩ := exists_coe_of_mem_effDom hx_sw_dom
      obtain ⟨r2, hr2⟩ := exists_coe_of_mem_effDom hx'_sw_dom
      rcases isBinaryWeight_iff.mp hb v with hv0 | hv1
      · have hx_sw_sl := mem_sliceSet_sub_add_of_zero_one
          (mem_sliceSet_iff.mpr hxk.1) hu1 (mem_zeroIndexSet_iff.mpr hv0) hx_sw_dom
        have hx'_sw_sl := mem_sliceSet_add_sub_of_zero_one
          (mem_sliceSet_iff.mpr hx'.1) hu1 (mem_zeroIndexSet_iff.mpr hv0) hx'_sw_dom
        have hg1 := hx'.2 _ hx_sw_sl; have hg2 := hxk.2 _ hx'_sw_sl
        simp only [hrx, hrx', hr1, hr2, ← WithTop.coe_add, WithTop.coe_le_coe] at hright hg1 hg2
        have hge1 : g (x_k - singleVec u + singleVec v) ≤ g x' := by
          rw [hr1, hrx', WithTop.coe_le_coe]; linarith
        have hopt_sw := mem_optSliceSet_of_mem_sliceSet_of_le
          (mem_optSliceSet_iff.mpr ⟨mem_sliceSet_iff.mpr hx'.1, hx'.2⟩) hx_sw_sl hge1
        refine ⟨u, some v, isTransition_iff.mpr
          ⟨hu1, fun e he ↦ mem_zeroIndexSet_iff.mpr (Option.some.inj he ▸ hv0),
            by simpa only [transVec_some] using hx_sw_dom⟩, ?_⟩
        simpa only [transVec_some] using hopt_sw
      · exfalso
        have hx_sw_sl := mem_sliceSet_sub_add_of_one_one
          (mem_sliceSet_iff.mpr hxk.1) hu1 (mem_oneIndexSet_iff.mpr hv1) hx_sw_dom
        have hx'_sw_sl : x' + singleVec u - singleVec v ∈ sliceSet g b (k - 1) := by
          rw [mem_sliceSet_iff]; refine ⟨hx'_sw_dom, ?_⟩
          rw [intDot_sub_right, intDot_add_right, intDot_singleVec, intDot_singleVec,
            hx'.1.2, mem_oneIndexSet_iff.mp hu1, hv1]; ring
        have hg1 := hxk.2 _ hx_sw_sl; have hg2 := hx'.2 _ hx'_sw_sl
        simp only [hrx, hrx', hr1, hr2, ← WithTop.coe_add, WithTop.coe_le_coe] at hright hg1 hg2
        have hge2 : g (x' + singleVec u - singleVec v) ≤ g x' := by
          rw [hr2, hrx', WithTop.coe_le_coe]; linarith
        have hx'_sw_opt := mem_optSliceSet_of_mem_sliceSet_of_le
          (mem_optSliceSet_iff.mpr ⟨mem_sliceSet_iff.mpr hx'.1, hx'.2⟩) hx'_sw_sl hge2
        have hnorm : l1Norm ((x' + singleVec u - singleVec v) - x_k) < l1Norm (x' - x_k) := by
          rw [l1Norm_sub_step_two hu hv]; omega
        exact not_lt_of_ge (hx'_min _ hx'_sw_opt) hnorm
  obtain ⟨u₀, v₀, ht₀, hy₀⟩ := hex_opt
  rw [isMinTransition_iff] at hmin
  have hyStar_sl := hmin.1.mem_sliceSet (mem_sliceSet_iff.mpr hxk.1)
  have hcost_le := hmin.2 u₀ v₀ ht₀
  rw [transCost_le_transCost_iff hxk.1.1 (mem_sliceSet_iff.mp hyStar_sl).1
    (mem_sliceSet_iff.mp (mem_optSliceSet_iff.mp hy₀).1).1] at hcost_le
  exact mem_optSliceSet_of_mem_sliceSet_of_le hy₀ hyStar_sl hcost_le

/-- Proposition: along two consecutive minimum transitions
`x_k ↦ x_{k-1} ↦ x_{k-2}`, `transCost g x_k u_k v_k ≤ transCost g x_{k-1} u_{k-1} v_{k-1}`. -/
theorem prop_min_trans_ineq {g : (E → ℤ) → WithTop ℝ} (hg : IsMNatConvex g)
    {b : E → ℤ} (hb : IsBinaryWeight b)
    (hatt : ∀ i : ℤ, (sliceSet g b i).Nonempty → (optSliceSet g b i).Nonempty)
    {kUnder kOver k : ℤ} (hbnds : IsSliceIndexBounds g b kUnder kOver)
    (hk₁ : kUnder + 2 ≤ k) (hk₂ : k ≤ kOver)
    {x_k x_km1 : E → ℤ} (hxk : x_k ∈ optSliceSet g b k)
    {u_k : E} {v_k : Option E} (hmin_k : IsMinTransition g b x_k u_k v_k)
    (hxkm1_eq : x_km1 = x_k - singleVec u_k + transVec v_k)
    {u_km1 : E} {v_km1 : Option E} (hmin_km1 : IsMinTransition g b x_km1 u_km1 v_km1) :
    transCost g x_k u_k v_k ≤ transCost g x_km1 u_km1 v_km1 := by
  have hxkm1 : x_km1 ∈ optSliceSet g b (k - 1) :=
    hxkm1_eq ▸ prop_min_trans hg hb hatt hbnds (by omega) hk₂ hxk hmin_k
  let x_km2 := x_km1 - singleVec u_km1 + transVec v_km1
  have hxkm2 : x_km2 ∈ optSliceSet g b (k - 2) := by
    have h := prop_min_trans hg hb hatt hbnds (k := k - 1) (by omega) (by omega) hxkm1 hmin_km1
    have hsub : k - 1 - 1 = k - 2 := by ring
    rwa [hsub] at h
  rw [isMinTransition_iff] at hmin_k hmin_km1
  rw [mem_optSliceSet_iff, mem_sliceSet_iff] at hxk hxkm1 hxkm2
  have hu_pos : u_km1 ∈ posSupp (x_k - x_km2) := by
    rw [posSupp_sub_iff]
    have hdiff : x_km2 u_km1 =
        x_k u_km1 - singleVec u_k u_km1 + transVec v_k u_km1 - 1 + transVec v_km1 u_km1 := by
      simp [x_km2, hxkm1_eq]
    have hu_le : 0 ≤ singleVec u_k u_km1 := by by_cases h : u_km1 = u_k <;> simp [h]
    have hv_k_le : transVec v_k u_km1 ≤ 0 := by
      cases v_k with
      | none => simp
      | some e =>
        have hne : u_km1 ≠ e := by
          intro heq; subst heq
          have h1 : b u_km1 = 1 := mem_oneIndexSet_iff.mp hmin_km1.1.mem_oneIndexSet
          have h0 : b u_km1 = 0 := mem_zeroIndexSet_iff.mp hmin_k.1.mem_zeroIndexSet
          omega
        simp [hne]
    have hv_km1_le : transVec v_km1 u_km1 ≤ 0 := by
      cases v_km1 with | none => simp | some _ => simp [hmin_km1.1.ne_of_some]
    omega
  have hv_zero : ∀ v ∈ posSupp (x_km2 - x_k), v ∈ zeroIndexSet b := by
    intro v hv; rw [posSupp_sub_iff] at hv
    have hdiff : x_km2 v =
        x_k v - singleVec u_k v + transVec v_k v - singleVec u_km1 v + transVec v_km1 v := by
      simp [x_km2, hxkm1_eq]
    have hu1_le : 0 ≤ singleVec u_k v := by by_cases h : v = u_k <;> simp [h]
    have hu2_le : 0 ≤ singleVec u_km1 v := by by_cases h : v = u_km1 <;> simp [h]
    have hpos : 0 < transVec v_k v + transVec v_km1 v := by omega
    cases v_k with
    | none =>
      cases v_km1 with
      | none => simp at hpos
      | some e =>
        by_cases hve : v = e
        · subst hve; exact hmin_km1.1.mem_zeroIndexSet
        · simp [hve] at hpos
    | some e₁ =>
      by_cases hve₁ : v = e₁
      · subst hve₁; exact hmin_k.1.mem_zeroIndexSet
      · cases v_km1 with
        | none => simp [hve₁] at hpos
        | some e₂ =>
          by_cases hve₂ : v = e₂
          · subst hve₂; exact hmin_km1.1.mem_zeroIndexSet
          · simp [hve₁, hve₂] at hpos
  have hxkm2_sl : x_km2 ∈ sliceSet g b (k - 1 - 1) := mem_sliceSet_iff.mpr ⟨hxkm2.1.1, by omega⟩
  have h2g : g x_km1 + g x_km1 ≤ g x_k + g x_km2 := by
    rcases hg.2 x_k hxk.1.1 x_km2 hxkm2.1.1 u_km1 hu_pos with hleft | ⟨v, hv, hright⟩
    · obtain ⟨hd1, hd2⟩ := mem_effDom_both_of_add_le hxk.1.1 hxkm2.1.1 hleft
      have hsl1 := mem_sliceSet_sub_singleVec_of_mem_oneIndexSet
        (mem_sliceSet_iff.mpr hxk.1) hmin_km1.1.mem_oneIndexSet hd1
      have hsl2 := mem_sliceSet_add_singleVec_of_mem_oneIndexSet (k := k - 1)
        hxkm2_sl hmin_km1.1.mem_oneIndexSet hd2
      exact (add_le_add (hxkm1.2 _ hsl1) (hxkm1.2 _ hsl2)).trans hleft
    · obtain ⟨hd1, hd2⟩ := mem_effDom_both_of_add_le hxk.1.1 hxkm2.1.1 hright
      have hv0 := hv_zero v hv
      have hsl1 := mem_sliceSet_sub_add_of_zero_one
        (mem_sliceSet_iff.mpr hxk.1) hmin_km1.1.mem_oneIndexSet hv0 hd1
      have hsl2 := mem_sliceSet_add_sub_of_zero_one (k := k - 1)
        hxkm2_sl hmin_km1.1.mem_oneIndexSet hv0 hd2
      exact (add_le_add (hxkm1.2 _ hsl1) (hxkm1.2 _ hsl2)).trans hright
  obtain ⟨rk, hrk⟩ := exists_coe_of_mem_effDom hxk.1.1
  obtain ⟨rkm1, hrkm1⟩ := exists_coe_of_mem_effDom hxkm1.1.1
  obtain ⟨rkm2, hrkm2⟩ := exists_coe_of_mem_effDom hxkm2.1.1
  simp only [hrkm1, hrk, hrkm2, ← WithTop.coe_add, WithTop.coe_le_coe] at h2g
  rw [transCost_def, transCost_def, ← hxkm1_eq]
  dsimp only [x_km2] at hrkm2
  simp only [hrk, hrkm1, hrkm2, WithTop.untopD_coe]
  linarith

end MinimumTransitions

/-! ### Pareto optimality along chains -/

section ParetoChains

variable {E : Type*} [Fintype E] [DecidableEq E]

private theorem chain_cost_mono {g : (E → ℤ) → WithTop ℝ} (hg : IsMNatConvex g)
    {b : E → ℤ} (hb : IsBinaryWeight b)
    (hatt : ∀ i : ℤ, (sliceSet g b i).Nonempty → (optSliceSet g b i).Nonempty)
    {kUnder kOver kTop p q : ℤ} (hbnds : IsSliceIndexBounds g b kUnder kOver)
    (hkTop : kTop ≤ kOver) {x : ℤ → (E → ℤ)} {u : ℤ → E} {v : ℤ → Option E}
    (hx : ∀ i : ℤ, kUnder ≤ i → i ≤ kTop → x i ∈ optSliceSet g b i)
    (hstep : ∀ i : ℤ, kUnder + 1 ≤ i → i ≤ kTop →
      IsMinTransition g b (x i) (u i) (v i) ∧ x (i - 1) = x i - singleVec (u i) + transVec (v i))
    (hp₁ : kUnder + 1 ≤ p) (hp₂ : p ≤ q) (hq₂ : q ≤ kTop) :
    (g (x (q - 1))).untopD 0 - (g (x q)).untopD 0 ≤
      (g (x (p - 1))).untopD 0 - (g (x p)).untopD 0 := by
  have haux : ∀ d : ℕ, ∀ m : ℤ, kUnder + 1 ≤ m → m ≤ q → q - m = (d : ℤ) →
      (g (x (q - 1))).untopD 0 - (g (x q)).untopD 0 ≤
        (g (x (m - 1))).untopD 0 - (g (x m)).untopD 0 := by
    intro d; induction d with
    | zero => intro m _ _ hdiff; have hmq : m = q := (by omega); rw [hmq]
    | succ d' ih =>
      intro m hm₁ hm₂ hdiff
      have h1 := ih (m + 1) (by omega) (by omega) (by omega)
      have h2 := prop_min_trans_ineq hg hb hatt hbnds (k := m + 1)
        (by omega) (by omega) (hx (m + 1) (by omega) (by omega))
        (hstep (m + 1) (by omega) (by omega)).1
        (by simpa only [add_sub_cancel_right] using (hstep (m + 1) (by omega) (by omega)).2)
        (hstep m hm₁ (by omega)).1
      simp only [transCost_def, ← (hstep (m + 1) (by omega) (by omega)).2,
        add_sub_cancel_right, ← (hstep m hm₁ (by omega)).2] at h2
      simp only [add_sub_cancel_right] at h1; linarith
  exact haux (q - p).toNat p hp₁ hp₂ (by omega)

private theorem chain_slope_lower {g : (E → ℤ) → WithTop ℝ} (hg : IsMNatConvex g)
    {b : E → ℤ} (hb : IsBinaryWeight b)
    (hatt : ∀ i : ℤ, (sliceSet g b i).Nonempty → (optSliceSet g b i).Nonempty)
    {kUnder kOver kTop k m : ℤ} (hbnds : IsSliceIndexBounds g b kUnder kOver)
    (hkTop : kTop ≤ kOver) {x : ℤ → (E → ℤ)} {u : ℤ → E} {v : ℤ → Option E}
    (hx : ∀ i : ℤ, kUnder ≤ i → i ≤ kTop → x i ∈ optSliceSet g b i)
    (hstep : ∀ i : ℤ, kUnder + 1 ≤ i → i ≤ kTop →
      IsMinTransition g b (x i) (u i) (v i) ∧ x (i - 1) = x i - singleVec (u i) + transVec (v i))
    (hk₂ : k ≤ kTop) (hm₁ : kUnder ≤ m) (hm₂ : m ≤ k) :
    ((k - m : ℤ) : ℝ) * ((g (x (k - 1))).untopD 0 - (g (x k)).untopD 0) ≤
      (g (x m)).untopD 0 - (g (x k)).untopD 0 := by
  have haux : ∀ d : ℕ, ∀ i : ℤ, kUnder ≤ i → i ≤ k → k - i = (d : ℤ) →
      ((d : ℤ) : ℝ) * ((g (x (k - 1))).untopD 0 - (g (x k)).untopD 0) ≤
        (g (x i)).untopD 0 - (g (x k)).untopD 0 := by
    intro d; induction d with
    | zero => intro i _ _ hdiff; have hik : i = k := (by omega); rw [hik]; simp
    | succ d' ih =>
      intro i hi₁ hi₂ hdiff
      have hih := ih (i + 1) (by omega) (by omega) (by omega)
      have hinc := chain_cost_mono hg hb hatt hbnds hkTop hx hstep (p := i + 1) (q := k)
        (by omega) (by omega) hk₂
      simp only [add_sub_cancel_right] at hinc
      have hcast : ((Nat.succ d' : ℤ) : ℝ) = ((d' : ℤ) : ℝ) + 1 := by push_cast; ring
      rw [hcast]; nlinarith
  simpa only [Int.toNat_of_nonneg (by omega : 0 ≤ k - m)] using
    haux (k - m).toNat m hm₁ hm₂ (by omega)

private theorem chain_slope_upper {g : (E → ℤ) → WithTop ℝ} (hg : IsMNatConvex g)
    {b : E → ℤ} (hb : IsBinaryWeight b)
    (hatt : ∀ i : ℤ, (sliceSet g b i).Nonempty → (optSliceSet g b i).Nonempty)
    {kUnder kOver kTop k m : ℤ} (hbnds : IsSliceIndexBounds g b kUnder kOver)
    (hkTop : kTop ≤ kOver) {x : ℤ → (E → ℤ)} {u : ℤ → E} {v : ℤ → Option E}
    (hx : ∀ i : ℤ, kUnder ≤ i → i ≤ kTop → x i ∈ optSliceSet g b i)
    (hstep : ∀ i : ℤ, kUnder + 1 ≤ i → i ≤ kTop →
      IsMinTransition g b (x i) (u i) (v i) ∧ x (i - 1) = x i - singleVec (u i) + transVec (v i))
    (hk₁ : kUnder ≤ k) (hm₁ : k ≤ m) (hm₂ : m ≤ kTop) :
    (g (x k)).untopD 0 - (g (x m)).untopD 0 ≤
      ((m - k : ℤ) : ℝ) * ((g (x k)).untopD 0 - (g (x (k + 1))).untopD 0) := by
  have haux : ∀ d : ℕ, ∀ i : ℤ, k ≤ i → i ≤ kTop → i - k = (d : ℤ) →
      (g (x k)).untopD 0 - (g (x i)).untopD 0 ≤
        ((d : ℤ) : ℝ) * ((g (x k)).untopD 0 - (g (x (k + 1))).untopD 0) := by
    intro d; induction d with
    | zero => intro i _ _ hdiff; have hik : i = k := (by omega); rw [hik]; simp
    | succ d' ih =>
      intro i hi₁ hi₂ hdiff
      have hih := ih (i - 1) (by omega) (by omega) (by omega)
      have hdec := chain_cost_mono hg hb hatt hbnds hkTop hx hstep (p := k + 1) (q := i)
        (by omega) (by omega) hi₂
      simp only [add_sub_cancel_right] at hdec
      have hcast : ((Nat.succ d' : ℤ) : ℝ) = ((d' : ℤ) : ℝ) + 1 := by push_cast; ring
      rw [hcast]; nlinarith
  simpa only [Int.toNat_of_nonneg (by omega : 0 ≤ m - k)] using
    haux (m - k).toNat m hm₁ hm₂ (by omega)

/-- Theorem: along a minimum-transition chain `x` with
`x k ∈ optSliceSet g b k`, if `g (x j) < g (x (j - 1))` for some `j ∈ {kUnder + 1, ..., kOver}`,
then `g (x i) < g (x (i - 1))` for all `i ∈ {kUnder + 1, ..., j}`. -/
theorem theorem_Pareto_g {g : (E → ℤ) → WithTop ℝ} (hg : IsMNatConvex g)
    {b : E → ℤ} (hb : IsBinaryWeight b)
    (hatt : ∀ i : ℤ, (sliceSet g b i).Nonempty → (optSliceSet g b i).Nonempty)
    {kUnder kOver j i : ℤ} (hbnds : IsSliceIndexBounds g b kUnder kOver)
    {x : ℤ → (E → ℤ)} {u : ℤ → E} {v : ℤ → Option E}
    (hx : ∀ k : ℤ, kUnder ≤ k → k ≤ kOver → x k ∈ optSliceSet g b k)
    (hstep : ∀ k : ℤ, kUnder + 1 ≤ k → k ≤ kOver →
      IsMinTransition g b (x k) (u k) (v k) ∧ x (k - 1) = x k - singleVec (u k) + transVec (v k))
    (hj₁ : kUnder + 1 ≤ j) (hj₂ : j ≤ kOver) (hgj : g (x j) < g (x (j - 1)))
    (hi₁ : kUnder + 1 ≤ i) (hi₂ : i ≤ j) : g (x i) < g (x (i - 1)) := by
  have hmono := chain_cost_mono hg hb hatt hbnds le_rfl hx hstep hi₁ hi₂ hj₂
  obtain ⟨rj, hrj⟩ := exists_coe_of_mem_effDom
    (mem_sliceSet_iff.mp (mem_optSliceSet_iff.mp (hx j (by omega) hj₂)).1).1
  obtain ⟨rjm1, hrjm1⟩ := exists_coe_of_mem_effDom
    (mem_sliceSet_iff.mp (mem_optSliceSet_iff.mp (hx (j - 1) (by omega) (by omega))).1).1
  obtain ⟨ri, hri⟩ := exists_coe_of_mem_effDom
    (mem_sliceSet_iff.mp (mem_optSliceSet_iff.mp (hx i (by omega) (by omega))).1).1
  obtain ⟨rim1, hrim1⟩ := exists_coe_of_mem_effDom
    (mem_sliceSet_iff.mp (mem_optSliceSet_iff.mp (hx (i - 1) (by omega) (by omega))).1).1
  rw [hrj, hrjm1, WithTop.coe_lt_coe] at hgj
  simp only [hrj, hrjm1, hri, hrim1, WithTop.untopD_coe] at hmono
  rw [hri, hrim1, WithTop.coe_lt_coe]; linarith

private theorem supported_of_subchain {g : (E → ℤ) → WithTop ℝ} (hg : IsMNatConvex g)
    {b : E → ℤ} (hb : IsBinaryWeight b)
    (hatt : ∀ i : ℤ, (sliceSet g b i).Nonempty → (optSliceSet g b i).Nonempty)
    {kUnder kOver kTop j k : ℤ} (hbnds : IsSliceIndexBounds g b kUnder kOver)
    (hkTop : kTop ≤ kOver) {x : ℤ → (E → ℤ)} {u : ℤ → E} {v : ℤ → Option E}
    (hx : ∀ i : ℤ, kUnder ≤ i → i ≤ kTop → x i ∈ optSliceSet g b i)
    (hstep : ∀ i : ℤ, kUnder + 1 ≤ i → i ≤ kTop →
      IsMinTransition g b (x i) (u i) (v i) ∧ x (i - 1) = x i - singleVec (u i) + transVec (v i))
    (htop_dom : ∀ y ∈ effDom g, kTop < intDot b y → g (x kTop) ≤ g y)
    (hj₁ : kUnder + 1 ≤ j) (hj₂ : j ≤ kTop) (hgj : g (x j) < g (x (j - 1)))
    (hk₁ : kUnder ≤ k) (hk₂ : k ≤ j) : IsSupportedBiobjEfficient g b (x k) := by
  classical
  have hex_max : ∃ d : ℕ, ∃ m : ℤ, kUnder + 1 ≤ m ∧ m ≤ kTop ∧
      g (x m) < g (x (m - 1)) ∧ d = (kTop - m).toNat :=
    ⟨(kTop - j).toNat, j, hj₁, hj₂, hgj, rfl⟩
  obtain ⟨jMax, hjMax₁, hjMax₂, hgjMax, _⟩ := Nat.find_spec hex_max
  have hj_le_jMax : j ≤ jMax := by
    by_contra hlt; push Not at hlt
    exact Nat.find_min hex_max (by omega : (kTop - j).toNat < Nat.find hex_max)
      ⟨j, hj₁, hj₂, hgj, rfl⟩
  have hjMax_top : jMax = kTop ∨ g (x jMax) ≤ g (x (jMax + 1)) := by
    by_cases htop : jMax = kTop
    · exact Or.inl htop
    · right; by_contra hlt; push Not at hlt
      exact Nat.find_min hex_max (by omega : (kTop - (jMax + 1)).toNat < Nat.find hex_max)
        ⟨jMax + 1, by omega, by omega, by simpa only [add_sub_cancel_right] using hlt, rfl⟩
  let r : ℤ → ℝ := fun i ↦ (g (x i)).untopD 0
  have hr_eq : ∀ i : ℤ, kUnder ≤ i → i ≤ kTop → g (x i) = (r i : WithTop ℝ) := by
    intro i hi₁ hi₂
    obtain ⟨ri, hri⟩ := exists_coe_of_mem_effDom
      (mem_sliceSet_iff.mp (mem_optSliceSet_iff.mp (hx i hi₁ hi₂)).1).1
    simp [r, hri]
  have hr_strict : ∀ i : ℤ, kUnder + 1 ≤ i → i ≤ jMax → r i < r (i - 1) := by
    intro i hi₁ hi₂
    have hmono := chain_cost_mono hg hb hatt hbnds hkTop hx hstep hi₁ hi₂ hjMax₂
    have hlt := hgjMax
    rw [hr_eq jMax (by omega) hjMax₂, hr_eq (jMax - 1) (by omega) (by omega),
      WithTop.coe_lt_coe] at hlt
    change r (jMax - 1) - r jMax ≤ r (i - 1) - r i at hmono; linarith
  let sLeft : ℝ := if kUnder < k then r (k - 1) - r k else r kUnder - r (kUnder + 1) + 1
  let sRight : ℝ := if k < jMax then r k - r (k + 1) else 0
  have hs_bnds : 0 < sLeft ∧ 0 ≤ sRight ∧ sRight ≤ sLeft := by
    dsimp only [sLeft, sRight]; split_ifs with hk_gt hk_lt
    · have hl : 0 < r (k - 1) - r k := by have := hr_strict k (by omega) (by omega); linarith
      have hr : 0 < r k - r (k + 1) := by
        have := hr_strict (k + 1) (by omega) (by omega)
        simp only [add_sub_cancel_right] at this; linarith
      have hmono := chain_cost_mono hg hb hatt hbnds hkTop hx hstep (p := k) (q := k + 1)
        (by omega) (by omega) (by omega)
      simp only [add_sub_cancel_right] at hmono; exact ⟨hl, hr.le, hmono⟩
    · have hl : 0 < r (k - 1) - r k := by have := hr_strict k (by omega) (by omega); linarith
      exact ⟨hl, le_rfl, hl.le⟩
    · have hkeq : k = kUnder := by omega
      have hr : 0 < r kUnder - r (kUnder + 1) := by
        have := hr_strict (kUnder + 1) (by omega) (by omega)
        simp only [add_sub_cancel_right] at this; linarith
      rw [hkeq]; exact ⟨by linarith, by linarith, by linarith⟩
    · omega
  let w₂ : ℝ := (sLeft + sRight) / 2
  have hw₂_pos : 0 < w₂ := by dsimp only [w₂]; linarith [hs_bnds.1, hs_bnds.2.1]
  have hslope : ∀ m : ℤ, kUnder ≤ m → m ≤ kTop → r k + w₂ * (k : ℝ) ≤ r m + w₂ * (m : ℝ) := by
    intro m hm₁ hm₂; rcases lt_trichotomy m k with hlt | rfl | hgt
    · have hk_gt : kUnder < k := by omega
      have hlo := chain_slope_lower hg hb hatt hbnds hkTop hx hstep (k := k) (m := m)
        (by omega) hm₁ (by omega)
      have hm_cast : ((k - m : ℤ) : ℝ) = (k : ℝ) - (m : ℝ) := by push_cast; ring
      rw [hm_cast] at hlo
      have hw_le : w₂ ≤ r (k - 1) - r k := by
        have h2 := hs_bnds.2.2; dsimp only [w₂, sLeft, sRight] at h2 ⊢
        simp only [hk_gt, ↓reduceIte] at h2 ⊢; split_ifs at h2 ⊢ <;> linarith
      have hkm_pos : (0 : ℝ) ≤ (k : ℝ) - (m : ℝ) := by
        have h1 : (0 : ℤ) ≤ k - m := by omega
        exact_mod_cast h1
      nlinarith
    · exact le_rfl
    · have hup := chain_slope_upper hg hb hatt hbnds hkTop hx hstep (k := k) (m := m)
        (by omega) (by omega) hm₂
      have hm_cast : ((m - k : ℤ) : ℝ) = (m : ℝ) - (k : ℝ) := by push_cast; ring
      rw [hm_cast] at hup
      have hmk_pos : (0 : ℝ) ≤ (m : ℝ) - (k : ℝ) := by
        have h1 : (0 : ℤ) ≤ m - k := by omega
        exact_mod_cast h1
      have hr_le_w₂ : r k - r (k + 1) ≤ w₂ := by
        by_cases hk_lt : k < jMax
        · have h2 := hs_bnds.2.2; dsimp only [w₂, sLeft, sRight] at h2 ⊢
          simp only [hk_lt, ↓reduceIte] at h2 ⊢; split_ifs at h2 ⊢ <;> linarith
        · have hkeq : k = jMax := by omega
          rcases hjMax_top with htop | hnoninc
          · omega
          · rw [← hkeq, hr_eq k (by omega) (by omega), hr_eq (k + 1) (by omega) (by omega),
              WithTop.coe_le_coe] at hnoninc
            linarith [hw₂_pos]
      nlinarith
  have hxk_sl := mem_sliceSet_iff.mp (mem_optSliceSet_iff.mp (hx k hk₁ (by omega))).1
  refine isSupportedBiobjEfficient_iff.mpr
    ⟨hxk_sl.1, 1, w₂, zero_lt_one, hw₂_pos, fun y hy ↦ ?_⟩
  let m := intDot b y
  have hm_bnds := (isSliceIndexBounds_iff.mp hbnds).2.2 m
    (hatt m ⟨y, mem_sliceSet_iff.mpr ⟨hy, rfl⟩⟩)
  obtain ⟨ry, hry⟩ := exists_coe_of_mem_effDom hy
  have hxk_dot : (intDot b (x k) : ℝ) = (k : ℝ) := by exact_mod_cast hxk_sl.2
  simp only [one_mul, hry, WithTop.untopD_coe, hxk_dot]
  have hm_cast : (intDot b y : ℝ) = (m : ℝ) := rfl; rw [hm_cast]
  by_cases hm_top : m ≤ kTop
  · have hgm_le : g (x m) ≤ g y :=
      (mem_optSliceSet_iff.mp (hx m hm_bnds.1 hm_top)).2 y (mem_sliceSet_iff.mpr ⟨hy, rfl⟩)
    rw [hr_eq m hm_bnds.1 hm_top, hry, WithTop.coe_le_coe] at hgm_le
    have hmain := hslope m hm_bnds.1 hm_top; nlinarith
  · push Not at hm_top
    have hmin_top : g (x kTop) ≤ g y := htop_dom y hy hm_top
    rw [hr_eq kTop (by omega) le_rfl, hry, WithTop.coe_le_coe] at hmin_top
    have hmain := hslope kTop (by omega) le_rfl
    have hm_gt : (kTop : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_top.le
    nlinarith

/-- Theorem: under the hypotheses of `theorem_Pareto_g`, every point
`x k` with `kUnder ≤ k ≤ j` is supported Pareto optimal (`IsSupportedBiobjEfficient g b (x k)`,
and hence Pareto optimal `IsBiobjEfficient`). -/
theorem theorem_Pareto {g : (E → ℤ) → WithTop ℝ} (hg : IsMNatConvex g)
    {b : E → ℤ} (hb : IsBinaryWeight b)
    (hatt : ∀ i : ℤ, (sliceSet g b i).Nonempty → (optSliceSet g b i).Nonempty)
    {kUnder kOver j k : ℤ} (hbnds : IsSliceIndexBounds g b kUnder kOver)
    {x : ℤ → (E → ℤ)} {u : ℤ → E} {v : ℤ → Option E}
    (hx : ∀ i : ℤ, kUnder ≤ i → i ≤ kOver → x i ∈ optSliceSet g b i)
    (hstep : ∀ i : ℤ, kUnder + 1 ≤ i → i ≤ kOver →
      IsMinTransition g b (x i) (u i) (v i) ∧ x (i - 1) = x i - singleVec (u i) + transVec (v i))
    (hj₁ : kUnder + 1 ≤ j) (hj₂ : j ≤ kOver) (hgj : g (x j) < g (x (j - 1)))
    (hk₁ : kUnder ≤ k) (hk₂ : k ≤ j) : IsSupportedBiobjEfficient g b (x k) :=
  supported_of_subchain hg hb hatt hbnds le_rfl hx hstep
    (fun y hy _ ↦ by
      have hm := (isSliceIndexBounds_iff.mp hbnds).2.2 (intDot b y)
        (hatt (intDot b y) ⟨y, mem_sliceSet_iff.mpr ⟨hy, rfl⟩⟩)
      omega)
    hj₁ hj₂ hgj hk₁ hk₂

end ParetoChains

/-! ### `M^\natural BB` algorithm trajectory and completeness -/

section MnatBBAlgorithm

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Execution trajectory of Algorithm 1 (`M^\natural BB`) starting from a
global minimizer `iter 0 ∈ argMinSet g`, applying minimum transitions `(outElem t, inElem t)`
for `t : Fin steps`, and terminating at `iter steps` where no transition exists. -/
structure MnatBBTraj (g : (E → ℤ) → WithTop ℝ) (b : E → ℤ) where
  /-- Number of minimum-transition steps executed before termination. -/
  steps : ℕ
  /-- Sequence of iterates `iter 0, ..., iter steps`. -/
  iter : ℕ → (E → ℤ)
  /-- Outgoing index `u_t ∈ E₁` chosen at step `t : Fin steps`. -/
  outElem : Fin steps → E
  /-- Incoming index `v_t ∈ E₀ ∪ {z}` chosen at step `t : Fin steps`. -/
  inElem : Fin steps → Option E
  /-- Initial point `iter 0` is a global minimizer of `g`. -/
  init_mem_argMinSet : iter 0 ∈ argMinSet g
  /-- Each step applies a minimum transition from `iter t`. -/
  step_minTrans : ∀ t : Fin steps, IsMinTransition g b (iter t) (outElem t) (inElem t)
  /-- Each step updates `iter (t + 1) = iter t - singleVec (outElem t) + transVec (inElem t)`. -/
  step_update : ∀ t : Fin steps,
    iter (t + 1) = iter t - singleVec (outElem t) + transVec (inElem t)
  /-- Termination: no transition exists from `iter steps`. -/
  term_noTrans : ¬ ∃ u : E, ∃ v : Option E, IsTransition g b (iter steps) u v

omit [Fintype E] in
/-- Points emitted by `traj`: iterates with `0 < transCost` plus `traj.iter traj.steps`. -/
@[expose] def MnatBBTraj.emittedPoints {g : (E → ℤ) → WithTop ℝ} {b : E → ℤ}
    (traj : MnatBBTraj g b) : Set (E → ℤ) :=
  {x | (∃ t : Fin traj.steps,
      0 < transCost g (traj.iter t) (traj.outElem t) (traj.inElem t) ∧ x = traj.iter t) ∨
    x = traj.iter traj.steps}

omit [Fintype E] in
/-- Definitional equality for `MnatBBTraj.emittedPoints`. -/
theorem MnatBBTraj.emittedPoints_def {g : (E → ℤ) → WithTop ℝ} {b : E → ℤ}
    (traj : MnatBBTraj g b) :
    traj.emittedPoints =
      {x | (∃ t : Fin traj.steps,
          0 < transCost g (traj.iter t) (traj.outElem t) (traj.inElem t) ∧ x = traj.iter t) ∨
        x = traj.iter traj.steps} := rfl

omit [Fintype E] in
/-- Membership characterization for `traj.emittedPoints`. -/
@[simp, grind =]
theorem MnatBBTraj.mem_emittedPoints_iff {g : (E → ℤ) → WithTop ℝ} {b : E → ℤ}
    {traj : MnatBBTraj g b} {x : E → ℤ} :
    x ∈ traj.emittedPoints ↔
      (∃ t : Fin traj.steps,
        0 < transCost g (traj.iter t) (traj.outElem t) (traj.inElem t) ∧ x = traj.iter t) ∨
      x = traj.iter traj.steps := Iff.rfl

/-- Objective pairs `{(g x, intDot b x) | x ∈ traj.emittedPoints}` returned by Algorithm 1. -/
@[expose] def MnatBBTraj.emittedValues {g : (E → ℤ) → WithTop ℝ} {b : E → ℤ}
    (traj : MnatBBTraj g b) : Set (WithTop ℝ × ℤ) :=
  {(g x, intDot b x) | x ∈ traj.emittedPoints}

/-- Definitional equality for `MnatBBTraj.emittedValues`. -/
theorem MnatBBTraj.emittedValues_def {g : (E → ℤ) → WithTop ℝ} {b : E → ℤ}
    (traj : MnatBBTraj g b) :
    traj.emittedValues = {(g x, intDot b x) | x ∈ traj.emittedPoints} := rfl

/-- Membership characterization for `traj.emittedValues`. -/
@[simp, grind =]
theorem MnatBBTraj.mem_emittedValues_iff {g : (E → ℤ) → WithTop ℝ} {b : E → ℤ}
    {traj : MnatBBTraj g b} {p : WithTop ℝ × ℤ} :
    p ∈ traj.emittedValues ↔ ∃ x ∈ traj.emittedPoints, (g x, intDot b x) = p := Iff.rfl

/-- Along `traj`, the `t`-th iterate belongs to `optSliceSet g b (intDot b (traj.iter 0) - t)`. -/
theorem MnatBBTraj.iter_mem_optSliceSet {g : (E → ℤ) → WithTop ℝ} (hg : IsMNatConvex g)
    {b : E → ℤ} (hb : IsBinaryWeight b)
    (hatt : ∀ i : ℤ, (sliceSet g b i).Nonempty → (optSliceSet g b i).Nonempty)
    {kUnder kOver : ℤ} (hbnds : IsSliceIndexBounds g b kUnder kOver)
    (traj : MnatBBTraj g b) {t : ℕ} (ht : t ≤ traj.steps) :
    traj.iter t ∈ optSliceSet g b (intDot b (traj.iter 0) - (t : ℤ)) := by
  induction t with
  | zero =>
    have h0 := mem_argMinSet_iff.mp traj.init_mem_argMinSet
    exact mem_optSliceSet_iff.mpr
      ⟨mem_sliceSet_iff.mpr ⟨h0.1, by simp⟩, fun y hy ↦ h0.2 y (mem_sliceSet_iff.mp hy).1⟩
  | succ t' ih =>
    have hprev := ih (Nat.le_of_succ_le ht)
    let tf : Fin traj.steps := ⟨t', Nat.lt_of_succ_le ht⟩
    have hstep := traj.step_minTrans tf; have hupd := traj.step_update tf
    have hnext_sl :
        traj.iter (t' + 1) ∈ sliceSet g b (intDot b (traj.iter 0) - (t' : ℤ) - 1) := by
      rw [hupd]
      exact (isMinTransition_iff.mp hstep).1.mem_sliceSet (mem_optSliceSet_iff.mp hprev).1
    have hlo_next :=
      ((isSliceIndexBounds_iff.mp hbnds).2.2 _ (hatt _ ⟨traj.iter (t' + 1), hnext_sl⟩)).1
    have hhi_prev := ((isSliceIndexBounds_iff.mp hbnds).2.2 _ ⟨traj.iter t', hprev⟩).2
    have hopt := prop_min_trans hg hb hatt hbnds (by omega) hhi_prev hprev hstep
    have heq_idx : intDot b (traj.iter 0) - ((t' + 1 : ℕ) : ℤ) =
        intDot b (traj.iter 0) - (t' : ℤ) - 1 := by push_cast; ring
    rw [heq_idx, hupd]; exact hopt

/-- Exact iteration count of Algorithm 1:
`traj.steps = intDot b (traj.iter 0) - kUnder ≤ kOver - kUnder`. -/
theorem MnatBBTraj.steps_eq {g : (E → ℤ) → WithTop ℝ} (hg : IsMNatConvex g)
    {b : E → ℤ} (hb : IsBinaryWeight b)
    (hatt : ∀ i : ℤ, (sliceSet g b i).Nonempty → (optSliceSet g b i).Nonempty)
    {kUnder kOver : ℤ} (hbnds : IsSliceIndexBounds g b kUnder kOver)
    (traj : MnatBBTraj g b) :
    (traj.steps : ℤ) = intDot b (traj.iter 0) - kUnder ∧
      intDot b (traj.iter 0) - kUnder ≤ kOver - kUnder := by
  have h0_opt := traj.iter_mem_optSliceSet hg hb hatt hbnds (Nat.zero_le _)
  simp only [Nat.cast_zero, sub_zero] at h0_opt
  rcases (isSliceIndexBounds_iff.mp hbnds).2.2 (intDot b (traj.iter 0)) ⟨traj.iter 0, h0_opt⟩ with
    ⟨h0_lo, h0_hi⟩
  have hterm_sl := mem_sliceSet_iff.mp
    (mem_optSliceSet_iff.mp (traj.iter_mem_optSliceSet hg hb hatt hbnds le_rfl)).1
  have hterm_dot : intDot b (traj.iter traj.steps) = kUnder :=
    lemma_no_transition hg hb hatt hbnds hterm_sl.1 traj.term_noTrans
  have hterm_dot' := hterm_sl.2; rw [hterm_dot] at hterm_dot'
  exact ⟨by omega, by omega⟩

/-- Existence of an `M^\natural BB` trajectory from any global minimizer `x₀ ∈ argMinSet g`. -/
theorem exists_mnatBBTraj {g : (E → ℤ) → WithTop ℝ} (hg : IsMNatConvex g)
    {b : E → ℤ} (hb : IsBinaryWeight b)
    (hatt : ∀ i : ℤ, (sliceSet g b i).Nonempty → (optSliceSet g b i).Nonempty)
    {kUnder kOver : ℤ} (hbnds : IsSliceIndexBounds g b kUnder kOver)
    {x₀ : E → ℤ} (hx₀ : x₀ ∈ argMinSet g) :
    ∃ traj : MnatBBTraj g b, traj.iter 0 = x₀ := by
  have haux : ∀ d : ℕ, ∀ x ∈ effDom g, intDot b x - kUnder = (d : ℤ) →
      ∃ (N : ℕ) (it : ℕ → E → ℤ) (uu : Fin N → E) (vv : Fin N → Option E),
        it 0 = x ∧ (∀ t : Fin N, IsMinTransition g b (it t) (uu t) (vv t)) ∧
        (∀ t : Fin N, it (t + 1) = it t - singleVec (uu t) + transVec (vv t)) ∧
        ¬ ∃ u : E, ∃ v : Option E, IsTransition g b (it N) u v := by
    intro d; induction d with
    | zero =>
      intro x hx hdiff
      refine ⟨0, fun _ ↦ x, fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t, rfl,
        fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t, ?_⟩
      rintro ⟨u, v, huv⟩
      have hbnd := (isSliceIndexBounds_iff.mp hbnds).2.2 _
        (hatt _ ⟨_, huv.mem_sliceSet (mem_sliceSet_iff.mpr ⟨hx, rfl⟩)⟩)
      omega
    | succ d' ih =>
      intro x hx hdiff
      by_cases hex : ∃ u : E, ∃ v : Option E, IsTransition g b x u v
      · obtain ⟨uStar, vStar, hmin⟩ := exists_isMinTransition g b x hex
        let x₁ := x - singleVec uStar + transVec vStar
        have hx₁_sl : x₁ ∈ sliceSet g b (intDot b x - 1) :=
          (isMinTransition_iff.mp hmin).1.mem_sliceSet (mem_sliceSet_iff.mpr ⟨hx, rfl⟩)
        have hbnd₁ := (isSliceIndexBounds_iff.mp hbnds).2.2 _ (hatt _ ⟨x₁, hx₁_sl⟩)
        obtain ⟨N', it', uu', vv', hit0, hst', hup', hterm'⟩ :=
          ih x₁ (mem_sliceSet_iff.mp hx₁_sl).1 (by rw [(mem_sliceSet_iff.mp hx₁_sl).2]; omega)
        refine ⟨N' + 1, fun t ↦ match t with | 0 => x | t' + 1 => it' t',
          Fin.cases uStar uu', Fin.cases vStar vv', rfl,
          fun t ↦ Fin.cases hmin (fun t' ↦ hst' t') t,
          fun t ↦ Fin.cases hit0 (fun t' ↦ hup' t') t, hterm'⟩
      · have hdot := lemma_no_transition hg hb hatt hbnds hx hex; omega
  have hx₀_dom := (mem_argMinSet_iff.mp hx₀).1
  have hbnd0 := (isSliceIndexBounds_iff.mp hbnds).2.2 (intDot b x₀)
    (hatt (intDot b x₀) ⟨x₀, mem_sliceSet_iff.mpr ⟨hx₀_dom, rfl⟩⟩)
  obtain ⟨N, it, uu, vv, hit0, hst, hup, hterm⟩ :=
    haux (intDot b x₀ - kUnder).toNat x₀ hx₀_dom (by omega)
  exact ⟨⟨N, it, uu, vv, hit0 ▸ hx₀, hst, hup, hterm⟩, hit0⟩

/-- Soundness of Algorithm 1: every point emitted by `traj` is supported
Pareto optimal (`IsSupportedBiobjEfficient g b x`). -/
theorem MnatBBTraj.emitted_isSupportedBiobjEfficient {g : (E → ℤ) → WithTop ℝ}
    (hg : IsMNatConvex g) {b : E → ℤ} (hb : IsBinaryWeight b)
    (hatt : ∀ i : ℤ, (sliceSet g b i).Nonempty → (optSliceSet g b i).Nonempty)
    {kUnder kOver : ℤ} (hbnds : IsSliceIndexBounds g b kUnder kOver)
    (traj : MnatBBTraj g b) {x : E → ℤ} (hx : x ∈ traj.emittedPoints) :
    IsSupportedBiobjEfficient g b x := by
  classical
  let k₀ := intDot b (traj.iter 0)
  obtain ⟨hsteps_eq, hk₀_le⟩ := traj.steps_eq hg hb hatt hbnds
  by_cases hex_pos : ∃ n : ℕ, ∃ t : Fin traj.steps, (t : ℕ) = n ∧
      0 < transCost g (traj.iter t) (traj.outElem t) (traj.inElem t)
  · obtain ⟨t₀, ht₀_eq, hcost₀⟩ := Nat.find_spec hex_pos
    let xc : ℤ → (E → ℤ) := fun k ↦ traj.iter (k₀ - k).toNat
    have hxc : ∀ i : ℤ, kUnder ≤ i → i ≤ k₀ → xc i ∈ optSliceSet g b i := by
      intro i hi₁ hi₂
      have hopt := traj.iter_mem_optSliceSet hg hb hatt hbnds (t := (k₀ - i).toNat) (by omega)
      have heq : k₀ - ((k₀ - i).toNat : ℤ) = i := by omega
      rwa [heq] at hopt
    have hxit : ∀ t : ℕ, t ≤ traj.steps → xc (k₀ - (t : ℤ)) = traj.iter t := by
      intro t _; simp only [xc]; congr 1; omega
    let uc : ℤ → E := fun k ↦
      if hk : kUnder + 1 ≤ k ∧ k ≤ k₀ then traj.outElem ⟨(k₀ - k).toNat, by omega⟩
      else traj.outElem t₀
    let vc : ℤ → Option E := fun k ↦
      if hk : kUnder + 1 ≤ k ∧ k ≤ k₀ then traj.inElem ⟨(k₀ - k).toNat, by omega⟩ else none
    have hstc : ∀ i : ℤ, kUnder + 1 ≤ i → i ≤ k₀ →
        IsMinTransition g b (xc i) (uc i) (vc i) ∧
        xc (i - 1) = xc i - singleVec (uc i) + transVec (vc i) := by
      intro i hi₁ hi₂; have hk : kUnder + 1 ≤ i ∧ i ≤ k₀ := ⟨hi₁, hi₂⟩
      let ti : Fin traj.steps := ⟨(k₀ - i).toNat, by omega⟩
      simp only [xc, uc, vc, hk, and_self, ↓reduceDIte]
      have hsucc : (k₀ - (i - 1)).toNat = (ti : ℕ) + 1 := by dsimp [ti]; omega
      rw [hsucc]; exact ⟨traj.step_minTrans ti, traj.step_update ti⟩
    let j := k₀ - (t₀ : ℤ)
    have hgj : g (xc j) < g (xc (j - 1)) := by
      rw [hxit t₀ (Nat.le_of_lt t₀.isLt)]
      have hjm1 : j - 1 = k₀ - (((t₀ : ℕ) + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hjm1, hxit ((t₀ : ℕ) + 1) t₀.isLt, traj.step_update t₀]
      have hdom1 := (mem_sliceSet_iff.mp (mem_optSliceSet_iff.mp
        (traj.iter_mem_optSliceSet hg hb hatt hbnds (Nat.le_of_lt t₀.isLt))).1).1
      have hdom2 := (mem_sliceSet_iff.mp (mem_optSliceSet_iff.mp
        (traj.iter_mem_optSliceSet hg hb hatt hbnds t₀.isLt)).1).1
      rw [← transCost_pos_iff hdom1 (by rw [← traj.step_update t₀]; exact hdom2)]
      exact hcost₀
    have htop_dom : ∀ y ∈ effDom g, k₀ < intDot b y → g (xc k₀) ≤ g y := by
      intro y hy _; have h0 : xc k₀ = traj.iter 0 := by
        simpa only [Nat.cast_zero, sub_zero] using hxit 0 (Nat.zero_le _)
      rw [h0]; exact (mem_argMinSet_iff.mp traj.init_mem_argMinSet).2 y hy
    rcases mem_emittedPoints_iff.mp hx with ⟨t, hcost_t, rfl⟩ | rfl
    · have ht₀_le_t : (t₀ : ℕ) ≤ (t : ℕ) := by
        by_contra hlt; push Not at hlt
        exact Nat.find_min hex_pos (by omega : (t : ℕ) < Nat.find hex_pos) ⟨t, rfl, hcost_t⟩
      rw [← hxit t (Nat.le_of_lt t.isLt)]
      exact supported_of_subchain hg hb hatt hbnds (by omega) hxc hstc htop_dom
        (by omega) (by omega) hgj (by omega) (by omega)
    · rw [← hxit traj.steps le_rfl]
      exact supported_of_subchain hg hb hatt hbnds (by omega) hxc hstc htop_dom
        (by omega) (by omega) hgj (by omega) (by omega)
  · have hno_pos : ∀ t : Fin traj.steps,
        transCost g (traj.iter t) (traj.outElem t) (traj.inElem t) ≤ 0 := by
      intro t; by_contra hgt; push Not at hgt; exact hex_pos ⟨t, t, rfl, hgt⟩
    have hnoninc : ∀ t ≤ traj.steps, g (traj.iter t) = g (traj.iter 0) := by
      intro t ht; induction t with
      | zero => rfl
      | succ t' ih =>
        have hprev := ih (Nat.le_of_succ_le ht)
        let tf : Fin traj.steps := ⟨t', Nat.lt_of_succ_le ht⟩
        have hopt1 := mem_optSliceSet_iff.mp
          (traj.iter_mem_optSliceSet hg hb hatt hbnds (Nat.le_of_lt tf.isLt))
        have hopt2 := mem_optSliceSet_iff.mp (traj.iter_mem_optSliceSet hg hb hatt hbnds ht)
        have hle1 : g (traj.iter (t' + 1)) ≤ g (traj.iter t') := by
          obtain ⟨r1, hr1⟩ := exists_coe_of_mem_effDom (mem_sliceSet_iff.mp hopt1.1).1
          obtain ⟨r2, hr2⟩ := exists_coe_of_mem_effDom (mem_sliceSet_iff.mp hopt2.1).1
          change g (traj.iter t') = ↑r1 at hr1; have hc := hno_pos tf
          change transCost g (traj.iter t') (traj.outElem tf) (traj.inElem tf) ≤ 0 at hc
          have hupd : traj.iter (t' + 1) =
              traj.iter t' - singleVec (traj.outElem tf) + transVec (traj.inElem tf) :=
            traj.step_update tf
          simp only [transCost_def, ← hupd, hr1, hr2, WithTop.untopD_coe] at hc
          rw [hr2, hr1, WithTop.coe_le_coe]; linarith
        exact le_antisymm (hle1.trans_eq hprev)
          ((mem_argMinSet_iff.mp traj.init_mem_argMinSet).2 _ (mem_sliceSet_iff.mp hopt2.1).1)
    have hx_term : x = traj.iter traj.steps := by
      rcases mem_emittedPoints_iff.mp hx with ⟨t, hpos, _⟩ | rfl
      · exact absurd hpos (not_lt_of_ge (hno_pos t))
      · rfl
    subst hx_term
    have hterm_sl := mem_sliceSet_iff.mp
      (mem_optSliceSet_iff.mp (traj.iter_mem_optSliceSet hg hb hatt hbnds le_rfl)).1
    refine isSupportedBiobjEfficient_iff.mpr
      ⟨hterm_sl.1, 1, 1, zero_lt_one, zero_lt_one, fun y hy ↦ ?_⟩
    have hg_le : g (traj.iter traj.steps) ≤ g y :=
      (hnoninc traj.steps le_rfl) ▸ (mem_argMinSet_iff.mp traj.init_mem_argMinSet).2 y hy
    have hb_le : intDot b (traj.iter traj.steps) ≤ intDot b y :=
      intDot_le_of_no_transition hg hb hterm_sl.1 traj.term_noTrans hy
    obtain ⟨rx, hrx⟩ := exists_coe_of_mem_effDom hterm_sl.1
    obtain ⟨ry, hry⟩ := exists_coe_of_mem_effDom hy
    rw [hrx, hry, WithTop.coe_le_coe] at hg_le
    simp only [one_mul, hrx, hry, WithTop.untopD_coe]
    have hb_real : (intDot b (traj.iter traj.steps) : ℝ) ≤ (intDot b y : ℝ) := Int.cast_le.mpr hb_le
    linarith

/-- Completeness of Algorithm 1: the set of objective pairs emitted by
`traj` equals the complete Pareto optimal value set of `(g, ⟨b, ·⟩)` over `effDom g`. -/
theorem MnatBBTraj.emittedValues_eq_paretoValues {g : (E → ℤ) → WithTop ℝ}
    (hg : IsMNatConvex g) {b : E → ℤ} (hb : IsBinaryWeight b)
    (hatt : ∀ i : ℤ, (sliceSet g b i).Nonempty → (optSliceSet g b i).Nonempty)
    {kUnder kOver : ℤ} (hbnds : IsSliceIndexBounds g b kUnder kOver)
    (traj : MnatBBTraj g b) :
    traj.emittedValues =
      {p : WithTop ℝ × ℤ | ∃ y ∈ effDom g,
        IsBiobjEfficient (effDom g) g (fun z ↦ intDot b z) y ∧ (g y, intDot b y) = p} := by
  ext ⟨val, k⟩; simp only [MnatBBTraj.mem_emittedValues_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, rfl, rfl⟩
    have hsupp := traj.emitted_isSupportedBiobjEfficient hg hb hatt hbnds hx
    exact ⟨x, (isSupportedBiobjEfficient_iff.mp hsupp).1, hsupp.isBiobjEfficient, rfl⟩
  · rintro ⟨y, hy_dom, hy_par, rfl, rfl⟩
    let m := intDot b y; let k₀ := intDot b (traj.iter 0)
    obtain ⟨hsteps_eq, _⟩ := traj.steps_eq hg hb hatt hbnds
    have hm_bnds := (isSliceIndexBounds_iff.mp hbnds).2.2 m
      (hatt m ⟨y, mem_sliceSet_iff.mpr ⟨hy_dom, rfl⟩⟩)
    have hm_le_k₀ : m ≤ k₀ := by
      by_contra hgt; push Not at hgt
      have h0_opt := mem_optSliceSet_iff.mp
        (traj.iter_mem_optSliceSet hg hb hatt hbnds (Nat.zero_le _))
      simp only [Nat.cast_zero, sub_zero] at h0_opt
      have heq := (isBiobjEfficient_iff.mp hy_par).2 (traj.iter 0)
        (mem_sliceSet_iff.mp h0_opt.1).1
        ((mem_argMinSet_iff.mp traj.init_mem_argMinSet).2 y hy_dom) (by omega)
      omega
    let t := (k₀ - m).toNat; have ht_le : t ≤ traj.steps := by omega
    have hxt_opt := mem_optSliceSet_iff.mp (traj.iter_mem_optSliceSet hg hb hatt hbnds ht_le)
    have hxt_sl := mem_sliceSet_iff.mp hxt_opt.1
    have hxt_dot : intDot b (traj.iter t) = m := by
      have hm_eq : k₀ - (t : ℤ) = m := by omega
      rw [hxt_sl.2, hm_eq]
    have hxt_g : g (traj.iter t) = g y :=
      ((isBiobjEfficient_iff.mp hy_par).2 (traj.iter t) hxt_sl.1
        (hxt_opt.2 y (mem_sliceSet_iff.mpr ⟨hy_dom, hxt_dot.symm.trans hxt_sl.2⟩))
        (le_of_eq hxt_dot)).1
    refine ⟨traj.iter t, ?_, Prod.ext hxt_g hxt_dot⟩
    by_cases ht_eq : t = traj.steps
    · exact mem_emittedPoints_iff.mpr (Or.inr (by rw [ht_eq]))
    · have ht_lt : t < traj.steps := Nat.lt_of_le_of_ne ht_le ht_eq
      let tf : Fin traj.steps := ⟨t, ht_lt⟩
      refine mem_emittedPoints_iff.mpr (Or.inl ⟨tf, ?_, rfl⟩)
      by_contra hle0; push Not at hle0
      have htp1_sl := mem_sliceSet_iff.mp
        (mem_optSliceSet_iff.mp (traj.iter_mem_optSliceSet hg hb hatt hbnds ht_lt)).1
      have htp1_dot : intDot b (traj.iter (t + 1)) = m - 1 := by
        have : k₀ - ((t + 1 : ℕ) : ℤ) = m - 1 := by push_cast; omega
        rw [htp1_sl.2, this]
      have htp1_g_le : g (traj.iter (t + 1)) ≤ g y := by
        rw [← hxt_g]
        obtain ⟨r1, hr1⟩ := exists_coe_of_mem_effDom hxt_sl.1
        obtain ⟨r2, hr2⟩ := exists_coe_of_mem_effDom htp1_sl.1
        change transCost g (traj.iter t) (traj.outElem tf) (traj.inElem tf) ≤ 0 at hle0
        have hupd : traj.iter (t + 1) =
            traj.iter t - singleVec (traj.outElem tf) + transVec (traj.inElem tf) :=
          traj.step_update tf
        simp only [transCost_def, ← hupd, hr1, hr2, WithTop.untopD_coe] at hle0
        rw [hr2, hr1, WithTop.coe_le_coe]; linarith
      have heq := (isBiobjEfficient_iff.mp hy_par).2 (traj.iter (t + 1))
        htp1_sl.1 htp1_g_le (by omega)
      omega

end MnatBBAlgorithm

end Papers.arxiv_2507_23423
