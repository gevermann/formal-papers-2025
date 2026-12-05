module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Philipp Neumann, "A Multi-Body
   Dobrushin-Sokal Criterion -- Part I", arXiv:2508.12078 (v1),
   https://arxiv.org/abs/2508.12078v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12078.DobrushinFactor

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Basic.ENNReal.Real
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.FinCases

/-!
# Conditional and Interpolation Stability of the Dobrushin--Sokal Criterion

This module formalizes Section 4.4 of Jan Philipp Neumann, *A Multi-Body Dobrushin--Sokal
Criterion -- Part I* (`arXiv:2508.12078v1`): conditional stability of Dobrushin--Sokal factors
and infinite products, repaired interpolation stability, and the `Fin 2` counterexample showing
why the
unguarded $y = x$ case fails.

## Main declarations

- `dobrushinFactor_cond_le_prod`, `dobrushinFactor_cond_le_prod_sdiff`: conditional stability for
  single target sets.
- `dobrushinFactor_cond_le_prod_dobrushinFactor`: same-factor upper bound at $Y \cup C$.
- `dobrushinProd_cond_le`: global conditional stability.
- `dobrushinProd_interp_le`: repaired interpolation stability
  (`\label{cor:criterion-interpolation-stability}`, holding whenever $y \neq x$, $X \preceq \{x\}$,
  or $1 \le \|W(\{x\})\|$).
- `criterion_interpolation_stability_counterexample`: `Fin 2` counterexample at $y = x$ when
  $\{x\} \prec X$ and $\|W(\{x\})\| < 1$.

## Source correspondence

- `multibody-dobrushin-i-arxiv.tex` (`arXiv:2508.12078v1`),
  Section 4.4 (lines 497–577): `dobrushinFactor_cond_le_prod`, `dobrushinProd_cond_le`,
  `dobrushinProd_interp_le`.

## Formalization Notes

- `\label{cor:criterion-interpolation-stability}` (Section 4.4, lines 549–555,
  `arXiv:2508.12078v1`): the inequality is stated for all $y \in \mathbb{X}$ without restriction,
  whereas at $y = x$ with $\{x\} \prec X$ and $\|W(\{x\})\| < 1$, the singleton factor
  $\|W(\{x\})\|$ on the right is replaced by $\|W_X(\{x\})\| = 1$ on the left
  (`criterion_interpolation_stability_counterexample` on `Fin 2`). The repaired inequality holds
  unconditionally whenever $y \neq x$, $X \preceq \{x\}$, or $1 \le \|W(\{x\})\|$
  (`dobrushinProd_interp_le`), and only the $y \neq x$ case is used in proving
  `thm:dobrushin-Z-non-zero-finite`.
-/

public section

open Finset

namespace Papers.arxiv_2508_12078

/-! ### Conditional and interpolation stability (Section 4.4) -/

section Stability

variable {𝕏 : Type*}

/-- Product-of-maxima form of Mayer's expansion trick: for any family `g : ι → ℂ`, finite index
set `P : Finset ι`, nonnegative multiplier `c : ℝ`, and pointwise upper bounds `‖g i‖ ≤ m i` and
`1 + ‖g i - 1‖ * c ≤ m i`, we have `1 + ‖∏ i ∈ P, g i - 1‖ * c ≤ ∏ i ∈ P, m i`. -/
private lemma one_add_norm_prod_sub_one_mul_le {ι : Type*} (P : Finset ι) (g : ι → ℂ)
    (m : ι → ℝ) {c : ℝ} (hc : 0 ≤ c) (hmW : ∀ i ∈ P, ‖g i‖ ≤ m i)
    (hmS : ∀ i ∈ P, 1 + ‖g i - 1‖ * c ≤ m i) :
    1 + ‖(∏ i ∈ P, g i) - 1‖ * c ≤ ∏ i ∈ P, m i := by
  classical
  have hm_nonneg : ∀ i ∈ P, 0 ≤ m i := fun i hi ↦ (norm_nonneg (g i)).trans (hmW i hi)
  induction P using Finset.induction with
  | empty => simp
  | @insert i P hiP ih =>
    have ih' := ih (fun j hj ↦ hmW j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hmS j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hm_nonneg j (Finset.mem_insert_of_mem hj))
    rw [Finset.prod_insert hiP, Finset.prod_insert hiP]
    have hid : g i * (∏ j ∈ P, g j) - 1 =
        (g i - 1) * (∏ j ∈ P, g j) + ((∏ j ∈ P, g j) - 1) := by ring
    have htri : ‖g i * (∏ j ∈ P, g j) - 1‖ ≤
        ‖g i - 1‖ * ‖∏ j ∈ P, g j‖ + ‖(∏ j ∈ P, g j) - 1‖ := by
      rw [hid]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
    have hprod_W : ‖∏ j ∈ P, g j‖ ≤ ∏ j ∈ P, m j := by
      rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun j _ ↦ norm_nonneg _) fun j hj ↦
        hmW j (Finset.mem_insert_of_mem hj)
    have hprod_nonneg : 0 ≤ ∏ j ∈ P, m j :=
      Finset.prod_nonneg fun j hj ↦ hm_nonneg j (Finset.mem_insert_of_mem hj)
    calc 1 + ‖g i * (∏ j ∈ P, g j) - 1‖ * c
        ≤ 1 + (‖g i - 1‖ * ‖∏ j ∈ P, g j‖ + ‖(∏ j ∈ P, g j) - 1‖) * c := by gcongr
      _ ≤ 1 + (‖g i - 1‖ * (∏ j ∈ P, m j) + ‖(∏ j ∈ P, g j) - 1‖) * c := by gcongr
      _ = ‖g i - 1‖ * c * (∏ j ∈ P, m j) + (1 + ‖(∏ j ∈ P, g j) - 1‖ * c) := by ring
      _ ≤ ‖g i - 1‖ * c * (∏ j ∈ P, m j) + ∏ j ∈ P, m j := by gcongr
      _ = (1 + ‖g i - 1‖ * c) * ∏ j ∈ P, m j := by ring
      _ ≤ m i * ∏ j ∈ P, m j :=
          mul_le_mul_of_nonneg_right (hmS i (Finset.mem_insert_self i P)) hprod_nonneg

/-- **Conditional stability of Dobrushin--Sokal factors**: for disjoint finite sets $Y, B
\Subset \mathbb{X}$
and any site $x \in \mathbb{X}$,
$$\mathrm{dobrushinFactor}(W(\cdot \mid B), \alpha, x, Y) \le
\prod_{C \subseteq B} \mathrm{dobrushinFactorOn}(W, \alpha, Y \cup C, (Y \cup C) \setminus
(\{x\} \cup B)).$$ -/
theorem dobrushinFactor_cond_le_prod [DecidableEq 𝕏] (W : Finset 𝕏 → ℂ) {α : 𝕏 → ℝ}
    (hα : ∀ y, 0 ≤ α y) (x : 𝕏) {B Y : Finset 𝕏} (hYB : Disjoint Y B) :
    dobrushinFactor (condInteraction W B) α x Y ≤
      ∏ C ∈ B.powerset, dobrushinFactorOn W α (Y ∪ C) ((Y ∪ C) \ insert x B) := by
  have hclean : ∀ C ∈ B.powerset, (Y ∪ C) \ insert x B = Y.erase x := by
    intro C hC
    have hCB : C ⊆ B := Finset.mem_powerset.mp hC
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase, not_or]
    constructor
    · rintro ⟨hyY | hyC, hyx, hyB⟩
      · exact ⟨hyx, hyY⟩
      · exact (hyB (hCB hyC)).elim
    · rintro ⟨hyx, hyY⟩
      exact ⟨Or.inl hyY, hyx, Finset.disjoint_left.mp hYB hyY⟩
  have hprod_eq :
      ∏ C ∈ B.powerset, dobrushinFactorOn W α (Y ∪ C) ((Y ∪ C) \ insert x B) =
        ∏ C ∈ B.powerset, dobrushinFactorOn W α (Y ∪ C) (Y.erase x) :=
    Finset.prod_congr rfl fun C hC ↦ by rw [hclean C hC]
  rw [hprod_eq, dobrushinFactor_def, dobrushinFactorOn_le_iff]
  constructor
  · rw [condInteraction_of_disjoint W hYB, norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun C _ ↦
      norm_le_dobrushinFactorOn W α (Y ∪ C) (Y.erase x)
  · intro S hSY hSne
    rw [condInteraction_of_disjoint W hYB]
    refine one_add_norm_prod_sub_one_mul_le B.powerset (fun C ↦ W (Y ∪ C))
      (fun C ↦ dobrushinFactorOn W α (Y ∪ C) (Y.erase x))
      (monomialWeight_nonneg fun y _ ↦ hα y)
      (fun C _ ↦ norm_le_dobrushinFactorOn W α (Y ∪ C) (Y.erase x))
      (fun C _ ↦ one_add_norm_sub_one_mul_le_dobrushinFactorOn W α (Y ∪ C) (Y.erase x)
        (by convert hSY) hSne)

/-- Literal $X \setminus B = Y$ indexed form of `\label{lem:criterion-conditional-stability}`:
for $Y \in \mathbf{F}(x)$ disjoint from $B$,
$$\mathrm{dobrushinFactor}(W(\cdot \mid B), \alpha, x, Y) \le
\prod_{\substack{X \subseteq Y \cup B \\ x \in X,\, X \setminus B = Y}}
\mathrm{dobrushinFactorOn}(W, \alpha, X, X \setminus (\{x\} \cup B)).$$ -/
theorem dobrushinFactor_cond_le_prod_sdiff [DecidableEq 𝕏] (W : Finset 𝕏 → ℂ) {α : 𝕏 → ℝ}
    (hα : ∀ y, 0 ≤ α y) {x : 𝕏} {B Y : Finset 𝕏} (hxY : x ∈ Y) (hYB : Disjoint Y B) :
    dobrushinFactor (condInteraction W B) α x Y ≤
      ∏ X ∈ (Y ∪ B).powerset with x ∈ X ∧ X \ B = Y,
        dobrushinFactorOn W α X (X \ insert x B) := by
  refine (dobrushinFactor_cond_le_prod W hα x hYB).trans_eq ?_
  refine Finset.prod_bij (fun C _ ↦ Y ∪ C) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro C hC
    have hCB : C ⊆ B := Finset.mem_powerset.mp hC
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset_union_right hCB),
      Finset.mem_union_left C hxY, ?_⟩
    rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint hYB,
      Finset.sdiff_eq_empty_iff_subset.mpr hCB, Finset.union_empty]
  · intro C₁ hC₁ C₂ hC₂ hEq
    have hdisj₁ : Disjoint Y C₁ := Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hC₁) hYB
    have hdisj₂ : Disjoint Y C₂ := Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hC₂) hYB
    have h := congrArg (fun S ↦ S \ Y) hEq
    simpa [Finset.union_sdiff_cancel_left hdisj₁, Finset.union_sdiff_cancel_left hdisj₂] using h
  · intro X hX
    obtain ⟨hXsub, -, hXsdiff⟩ := Finset.mem_filter.mp hX
    refine ⟨X ∩ B, Finset.mem_powerset.mpr Finset.inter_subset_right, ?_⟩
    rw [← hXsdiff, Finset.sdiff_union_inter]

/-- Same-factor upper bound in `dobrushinFactor_cond_le_prod` in terms of `dobrushinFactor` at
`Y ∪ C` (since `Y.erase x ⊆ (Y ∪ C).erase x`). -/
theorem dobrushinFactor_cond_le_prod_dobrushinFactor [DecidableEq 𝕏] (W : Finset 𝕏 → ℂ)
    {α : 𝕏 → ℝ} (hα : ∀ y, 0 ≤ α y) (x : 𝕏) {B Y : Finset 𝕏} (hYB : Disjoint Y B) :
    dobrushinFactor (condInteraction W B) α x Y ≤
      ∏ C ∈ B.powerset, dobrushinFactor W α x (Y ∪ C) := by
  refine (dobrushinFactor_cond_le_prod W hα x hYB).trans ?_
  refine Finset.prod_le_prod₀ (fun C _ ↦ dobrushinFactorOn_nonneg _ _ _ _) fun C _ ↦ ?_
  rw [dobrushinFactor_def]
  refine dobrushinFactorOn_mono W α (Y ∪ C) ?_
  intro y hy
  rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hy
  exact (@Finset.mem_erase 𝕏 (Classical.decEq 𝕏) y x (Y ∪ C)).mpr ⟨hy.2.1, hy.1⟩

/-- **Global conditional stability**: for any
boundary condition $B \Subset \mathbb{X}$ and site $x \in \mathbb{X}$,
$$\prod_{Y \in \mathbf{F}(x)} \mathrm{dobrushinFactor}(W(\cdot \mid B), \alpha, x, Y) \le
\mathbf{1}_{x \notin B} \prod_{X \in \mathbf{F}(x)} \mathrm{dobrushinFactor}(W, \alpha, x, X).$$ -/
theorem dobrushinProd_cond_le (W : Finset 𝕏 → ℂ) {α : 𝕏 → ℝ} (hα : ∀ y, 0 ≤ α y)
    (x : 𝕏) (B : Finset 𝕏) [DecidablePred (· ∈ B)] :
    dobrushinProd (condInteraction W B) α x ≤
      (if x ∈ B then 0 else 1) * dobrushinProd W α x := by
  classical
  let x0 : {S : Finset 𝕏 // x ∈ S} := ⟨{x}, Finset.mem_singleton_self x⟩
  by_cases hxB : x ∈ B
  · simp only [hxB, ↓reduceIte, zero_mul, le_zero_iff]
    rw [dobrushinProd_def, tprod_of_exists_eq_zero]
    refine ⟨x0, ?_⟩
    simp [x0, dobrushinFactor_singleton, condInteraction_singleton_of_mem W hxB]
  · simp only [hxB, ↓reduceIte, one_mul]
    let f : {S : Finset 𝕏 // x ∈ S} → ENNReal :=
      fun Y ↦ ENNReal.ofReal (dobrushinFactor (condInteraction W B) α x Y.1)
    let g : {S : Finset 𝕏 // x ∈ S} → ENNReal :=
      fun X ↦ ENNReal.ofReal (dobrushinFactor W α x X.1)
    have hf1 : ∀ Y ≠ x0, 1 ≤ f Y := fun Y hY ↦ by
      have hne : Y.1 ≠ {x} := fun hEq ↦ hY (Subtype.ext hEq)
      simpa [f] using ENNReal.ofReal_le_ofReal (one_le_dobrushinFactor_of_ne_singleton
        (condInteraction W B) hα hne)
    have hg1 : ∀ X ≠ x0, 1 ≤ g X := fun X hX ↦ by
      have hne : X.1 ≠ {x} := fun hEq ↦ hX (Subtype.ext hEq)
      simpa [g] using ENNReal.ofReal_le_ofReal (one_le_dobrushinFactor_of_ne_singleton W hα hne)
    have hfac_split : ∀ (Y : {S : Finset 𝕏 // x ∈ S}) (hYB : Disjoint Y.1 B),
        f Y ≤ ∏ C ∈ B.powerset, g ⟨Y.1 ∪ C, Finset.mem_union_left C Y.2⟩ := by
      intro Y hYB
      have hreal : dobrushinFactor (condInteraction W B) α x Y.1 ≤
          ∏ C ∈ B.powerset, dobrushinFactor W α x (Y.1 ∪ C) :=
        dobrushinFactor_cond_le_prod_dobrushinFactor W hα x hYB
      calc f Y = ENNReal.ofReal (dobrushinFactor (condInteraction W B) α x Y.1) := rfl
        _ ≤ ENNReal.ofReal (∏ C ∈ B.powerset, dobrushinFactor W α x (Y.1 ∪ C)) :=
            ENNReal.ofReal_le_ofReal hreal
        _ = ∏ C ∈ B.powerset, g ⟨Y.1 ∪ C, Finset.mem_union_left C Y.2⟩ :=
            ENNReal.ofReal_prod_of_nonneg fun C _ ↦ dobrushinFactor_nonneg W α x (Y.1 ∪ C)
    have h0 : f x0 ≤ ∏ C ∈ B.powerset, g ⟨{x} ∪ C, Finset.mem_union_left C
        (Finset.mem_singleton_self x)⟩ :=
      hfac_split x0 (Finset.disjoint_singleton_left.mpr hxB)
    have h0_le : f x0 ≤ g x0 * ∏ C ∈ B.powerset.erase ∅,
        g ⟨{x} ∪ C, Finset.mem_union_left C (Finset.mem_singleton_self x)⟩ := by
      refine h0.trans_eq ?_
      rw [← Finset.mul_prod_erase B.powerset _ (Finset.empty_mem_powerset B)]
      simp [x0]
    let gtail : {X : Finset 𝕏 // x ∈ X} → ENNReal := fun X ↦ if X = x0 then 1 else g X
    have hgtail1 : ∀ X, 1 ≤ gtail X := fun X ↦ by
      by_cases hX : X = x0
      · simp [gtail, hX]
      · simp [gtail, hX, hg1 X hX]
    have hgtail_prod : ∏' X, gtail X = ∏' X : {S : {T : Finset 𝕏 // x ∈ T} // S ≠ x0}, g X.1 := by
      rw [ennreal_tprod_split_isolated x0 (fun X hX ↦ hgtail1 X)]
      simp only [gtail, ↓reduceIte, one_mul]
      congr 1
      ext X
      simp [X.2]
    have htail_bound :
        (∏ C ∈ B.powerset.erase ∅,
            g ⟨{x} ∪ C, Finset.mem_union_left C (Finset.mem_singleton_self x)⟩) *
          ∏' Y : {S : {T : Finset 𝕏 // x ∈ T} // S ≠ x0}, f Y.1 ≤
            ∏' X : {S : {T : Finset 𝕏 // x ∈ T} // S ≠ x0}, g X.1 := by
      rw [← hgtail_prod]
      have hfin_bound : ∀ s : Finset {S : {T : Finset 𝕏 // x ∈ T} // S ≠ x0},
          (∏ C ∈ B.powerset.erase ∅,
              g ⟨{x} ∪ C, Finset.mem_union_left C (Finset.mem_singleton_self x)⟩) *
            ∏ Y ∈ s, f Y.1 ≤ ∏' X, gtail X := by
        intro s
        let s' := s.filter fun Y ↦ Disjoint Y.1.1 B
        have hs_eq : ∏ Y ∈ s, f Y.1 = ∏ Y ∈ s', f Y.1 := by
          rw [← Finset.prod_filter_mul_prod_filter_not s (fun Y ↦ Disjoint Y.1.1 B)]
          have hnot : ∏ Y ∈ s with ¬ Disjoint Y.1.1 B, f Y.1 = 1 := by
            refine Finset.prod_eq_one fun Y hY ↦ ?_
            have hmem := Finset.mem_filter.mp hY
            have hne : Y.1.1 ≠ {x} := fun hEq ↦ Y.2 (Subtype.ext hEq)
            have hcard : #Y.1.1 ≠ 1 := by
              intro hc
              obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hc
              have hx_in : x ∈ ({y} : Finset 𝕏) := hy ▸ Y.1.2
              have hyx : y = x := (Finset.mem_singleton.mp hx_in).symm
              exact hne (hy.trans (hyx ▸ rfl))
            have hW1 : condInteraction W B Y.1.1 = 1 :=
              condInteraction_of_not_disjoint_of_card_ne_one W hmem.2 hcard
            simp [f, dobrushinFactor_def, dobrushinFactorOn_of_eq_one hW1]
          rw [hnot, mul_one]
        rw [hs_eq]
        let t₀ : Finset {X : Finset 𝕏 // x ∈ X} :=
          (B.powerset.erase ∅).image fun C ↦
            ⟨{x} ∪ C, Finset.mem_union_left C (Finset.mem_singleton_self x)⟩
        let t₁ : Finset {X : Finset 𝕏 // x ∈ X} :=
          (s' ×ˢ B.powerset).image fun p ↦ ⟨p.1.1.1 ∪ p.2, Finset.mem_union_left p.2 p.1.1.2⟩
        let t : Finset {X : Finset 𝕏 // x ∈ X} := t₀ ∪ t₁
        have hgt_prod0 :
            ∏ C ∈ B.powerset.erase ∅,
                g ⟨{x} ∪ C, Finset.mem_union_left C (Finset.mem_singleton_self x)⟩ =
              ∏ X ∈ t₀, gtail X := by
          dsimp only [t₀]
          rw [Finset.prod_image]
          · refine Finset.prod_congr rfl fun C hC ↦ ?_
            have hCne : C ≠ ∅ := (Finset.mem_erase.mp hC).1
            have hCsub : C ⊆ B := Finset.mem_powerset.mp (Finset.mem_erase.mp hC).2
            have hXne : (⟨{x} ∪ C, Finset.mem_union_left C (Finset.mem_singleton_self x)⟩ :
                {X : Finset 𝕏 // x ∈ X}) ≠ x0 := by
              intro hEq
              have hv : {x} ∪ C = {x} := congrArg Subtype.val hEq
              obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr hCne
              have hcx : c ∈ ({x} : Finset 𝕏) := hv ▸ Finset.mem_union_right {x} hc
              exact hxB (hCsub (Finset.mem_singleton.mp hcx ▸ hc))
            dsimp only [gtail]
            rw [ite_eq_right hXne]
          · intro C₁ hC₁ C₂ hC₂ hEq
            have hv := congrArg Subtype.val hEq
            dsimp only at hv
            have hC₁B : C₁ ⊆ B :=
              Finset.mem_powerset.mp (Finset.mem_of_mem_erase (Finset.mem_coe.mp hC₁))
            have hC₂B : C₂ ⊆ B :=
              Finset.mem_powerset.mp (Finset.mem_of_mem_erase (Finset.mem_coe.mp hC₂))
            have hxC₁ : x ∉ C₁ := fun h ↦ hxB (hC₁B h)
            have hxC₂ : x ∉ C₂ := fun h ↦ hxB (hC₂B h)
            ext y
            have hmem : y ∈ {x} ∪ C₁ ↔ y ∈ {x} ∪ C₂ := by rw [hv]
            rw [Finset.mem_union, Finset.mem_singleton, Finset.mem_union,
              Finset.mem_singleton] at hmem
            constructor
            · intro hy
              have hyne : y ≠ x := fun hEq' ↦ hxC₁ (hEq' ▸ hy)
              exact (hmem.mp (Or.inr hy)).resolve_left hyne
            · intro hy
              have hyne : y ≠ x := fun hEq' ↦ hxC₂ (hEq' ▸ hy)
              exact (hmem.mpr (Or.inr hy)).resolve_left hyne
        have hf_prod :
            ∏ Y ∈ s', f Y.1 ≤
              ∏ Y ∈ s', ∏ C ∈ B.powerset,
                gtail ⟨Y.1.1 ∪ C, Finset.mem_union_left C Y.1.2⟩ := by
          refine Finset.prod_le_prod fun Y hY ↦ ?_
          have hYB : Disjoint Y.1.1 B := (Finset.mem_filter.mp hY).2
          refine (hfac_split Y.1 hYB).trans_eq ?_
          refine Finset.prod_congr rfl fun C hC ↦ ?_
          have hCB : C ⊆ B := Finset.mem_powerset.mp hC
          have hXne : (⟨Y.1.1 ∪ C, Finset.mem_union_left C Y.1.2⟩ :
              {X : Finset 𝕏 // x ∈ X}) ≠ x0 := by
            intro hEq
            have hv : Y.1.1 ∪ C = {x} := congrArg Subtype.val hEq
            have hsub : Y.1.1 ⊆ {x} := hv ▸ Finset.subset_union_left
            have hEq' : Y.1.1 = {x} := Finset.Subset.antisymm hsub
              (Finset.singleton_subset_iff.mpr Y.1.2)
            exact Y.2 (Subtype.ext hEq')
          simp only [gtail, hXne, ↓reduceIte]
        have hdisj_t : Disjoint t₀ t₁ := by
          rw [Finset.disjoint_left]
          intro X hX0 hX1
          simp only [t₀, Finset.mem_image] at hX0
          simp only [t₁, Finset.mem_image, Finset.mem_product, Prod.exists] at hX1
          obtain ⟨C, hCmem, hCX⟩ := hX0
          obtain ⟨Y, D, ⟨hYs', hDB⟩, hYX⟩ := hX1
          have hYB : Disjoint Y.1.1 B := (Finset.mem_filter.mp hYs').2
          have hCsub : C ⊆ B := Finset.mem_powerset.mp (Finset.mem_erase.mp hCmem).2
          have hDsub : D ⊆ B := Finset.mem_powerset.mp hDB
          have hval : {x} ∪ C = Y.1.1 ∪ D :=
            (congrArg Subtype.val hCX).trans (congrArg Subtype.val hYX).symm
          have hYsub : Y.1.1 ⊆ {x} := by
            intro y hy
            have hy' : y ∈ {x} ∪ C := hval ▸ Finset.mem_union_left D hy
            rcases Finset.mem_union.mp hy' with hyx | hyC
            · exact hyx
            · exact (Finset.disjoint_left.mp hYB hy (hCsub hyC)).elim
          have hYeq : Y.1.1 = {x} :=
            Finset.Subset.antisymm hYsub (Finset.singleton_subset_iff.mpr Y.1.2)
          exact Y.2 (Subtype.ext hYeq)
        have ht1_le :
            (∏ Y ∈ s', ∏ C ∈ B.powerset,
                gtail ⟨Y.1.1 ∪ C, Finset.mem_union_left C Y.1.2⟩) =
              ∏ X ∈ t₁, gtail X := by
          rw [← Finset.prod_product']
          refine (Finset.prod_image ?_).symm
          intro ⟨Y₁, C₁⟩ h1 ⟨Y₂, C₂⟩ h2 hEq
          simp only [Finset.mem_coe, Finset.mem_product] at h1 h2
          have hY₁B : Disjoint Y₁.1.1 B := (Finset.mem_filter.mp h1.1).2
          have hY₂B : Disjoint Y₂.1.1 B := (Finset.mem_filter.mp h2.1).2
          have hC₁B : C₁ ⊆ B := Finset.mem_powerset.mp h1.2
          have hC₂B : C₂ ⊆ B := Finset.mem_powerset.mp h2.2
          have hv : Y₁.1.1 ∪ C₁ = Y₂.1.1 ∪ C₂ := congrArg Subtype.val hEq
          have hYeq : Y₁.1.1 = Y₂.1.1 := by
            calc Y₁.1.1 = (Y₁.1.1 ∪ C₁) \ B := by
                  rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint hY₁B,
                    Finset.sdiff_eq_empty_iff_subset.mpr hC₁B, Finset.union_empty]
              _ = (Y₂.1.1 ∪ C₂) \ B := by rw [hv]
              _ = Y₂.1.1 := by
                  rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint hY₂B,
                    Finset.sdiff_eq_empty_iff_subset.mpr hC₂B, Finset.union_empty]
          have hCeq : C₁ = C₂ := by
            calc C₁ = (Y₁.1.1 ∪ C₁) ∩ B := by
                  rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hY₁B,
                    Finset.empty_union, Finset.inter_eq_left.mpr hC₁B]
              _ = (Y₂.1.1 ∪ C₂) ∩ B := by rw [hv]
              _ = C₂ := by
                  rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hY₂B,
                    Finset.empty_union, Finset.inter_eq_left.mpr hC₂B]
          ext1
          · exact Subtype.ext (Subtype.ext hYeq)
          · exact hCeq
        calc (∏ C ∈ B.powerset.erase ∅,
                g ⟨{x} ∪ C, Finset.mem_union_left C (Finset.mem_singleton_self x)⟩) *
              ∏ Y ∈ s', f Y.1
            ≤ (∏ X ∈ t₀, gtail X) * (∏ X ∈ t₁, gtail X) := by
              rw [hgt_prod0, ← ht1_le]
              exact mul_le_mul_right hf_prod _
          _ = ∏ X ∈ t, gtail X := (Finset.prod_union hdisj_t).symm
          _ ≤ ∏' X, gtail X := ennreal_finset_prod_le_tprod hgtail1 t
      rw [mul_comm, ennreal_tprod_eq_iSup_of_one_le
        (f := fun Y : {S : {T : Finset 𝕏 // x ∈ T} // S ≠ x0} ↦ f Y.1) (fun Y ↦ hf1 Y.1 Y.2)]
      calc (⨆ s : Finset {S : {T : Finset 𝕏 // x ∈ T} // S ≠ x0}, ∏ Y ∈ s, f Y.1) *
              (∏ C ∈ B.powerset.erase ∅,
                g ⟨{x} ∪ C, Finset.mem_union_left C (Finset.mem_singleton_self x)⟩)
          = ⨆ s : Finset {S : {T : Finset 𝕏 // x ∈ T} // S ≠ x0},
              (∏ Y ∈ s, f Y.1) *
                (∏ C ∈ B.powerset.erase ∅,
                  g ⟨{x} ∪ C, Finset.mem_union_left C (Finset.mem_singleton_self x)⟩) :=
            ENNReal.iSup_mul
              (fun s : Finset {S : {T : Finset 𝕏 // x ∈ T} // S ≠ x0} ↦ ∏ Y ∈ s, f Y.1) _
        _ ≤ ∏' X, gtail X := iSup_le fun s ↦ by rw [mul_comm]; exact hfin_bound s
    rw [dobrushinProd_def, dobrushinProd_def, ennreal_tprod_split_isolated x0 hf1,
      ennreal_tprod_split_isolated x0 hg1]
    calc f x0 * ∏' Y : {S : {T : Finset 𝕏 // x ∈ T} // S ≠ x0}, f Y.1
        ≤ (g x0 * ∏ C ∈ B.powerset.erase ∅,
              g ⟨{x} ∪ C, Finset.mem_union_left C (Finset.mem_singleton_self x)⟩) *
            ∏' Y : {S : {T : Finset 𝕏 // x ∈ T} // S ≠ x0}, f Y.1 :=
          mul_le_mul_left h0_le _
      _ = g x0 * ((∏ C ∈ B.powerset.erase ∅,
              g ⟨{x} ∪ C, Finset.mem_union_left C (Finset.mem_singleton_self x)⟩) *
            ∏' Y : {S : {T : Finset 𝕏 // x ∈ T} // S ≠ x0}, f Y.1) := mul_assoc _ _ _
      _ ≤ g x0 * ∏' X : {S : {T : Finset 𝕏 // x ∈ T} // S ≠ x0}, g X.1 :=
          mul_le_mul_right htail_bound _

/-- **Repaired interpolation stability**: for
any $x \in \mathbb{X}$, total order `ord` on $\mathbf{F}(x)$, bond $X \in \mathbf{F}(x)$, and
site $y \in \mathbb{X}$, provided that $y \neq x$, or $X \preceq \{x\}$, or $1 \le \|W(\{x\})\|$,
$$\prod_{Y \in \mathbf{F}(y)} \mathrm{dobrushinFactor}(W_X, \alpha, y, Y) \le
\prod_{\substack{Y \in \mathbf{F}(y) : \\ x \in Y \Rightarrow Y \preceq X}}
\mathrm{dobrushinFactor}(W, \alpha, y, Y).$$
The excluded case $y = x$, $\{x\} \prec X$, $\|W(\{x\})\| < 1$ fails in general because
$\|W_X(\{x\})\| = 1 > \|W(\{x\})\|$ (see `criterion_interpolation_stability_counterexample`). -/
theorem dobrushinProd_interp_le (W : Finset 𝕏 → ℂ) {α : 𝕏 → ℝ} (hα : ∀ u, 0 ≤ α u)
    {x : 𝕏} (ord : LinearOrder {S : Finset 𝕏 // x ∈ S}) (X : {S : Finset 𝕏 // x ∈ S})
    (y : 𝕏)
    (hguard : y ≠ x ∨ ord.le X ⟨{x}, Finset.mem_singleton_self x⟩ ∨ 1 ≤ ‖W {x}‖) :
    dobrushinProd (interpInteraction W x ord X) α y ≤
      ∏' Y : {Y : {S : Finset 𝕏 // y ∈ S} // ∀ hy : x ∈ Y.1, ord.le ⟨Y.1, hy⟩ X},
        ENNReal.ofReal (dobrushinFactor W α y Y.1.1) := by
  classical
  let Wx := interpInteraction W x ord X
  let y0 : {S : Finset 𝕏 // y ∈ S} := ⟨{y}, Finset.mem_singleton_self y⟩
  let SubType := {Y : {S : Finset 𝕏 // y ∈ S} // ∀ hy : x ∈ Y.1, ord.le ⟨Y.1, hy⟩ X}
  let f : {S : Finset 𝕏 // y ∈ S} → ENNReal :=
    fun Y ↦ ENNReal.ofReal (dobrushinFactor Wx α y Y.1)
  let g : SubType → ENNReal :=
    fun Y ↦ ENNReal.ofReal (dobrushinFactor W α y Y.1.1)
  have hf1 : ∀ Y ≠ y0, 1 ≤ f Y := fun Y hY ↦ by
    have hne : Y.1 ≠ {y} := fun hEq ↦ hY (Subtype.ext hEq)
    simpa [f] using ENNReal.ofReal_le_ofReal (one_le_dobrushinFactor_of_ne_singleton Wx hα hne)
  have hg1 : ∀ Y : SubType, Y.1 ≠ y0 → 1 ≤ g Y := fun Y hY ↦ by
    have hne : Y.1.1 ≠ {y} := fun hEq ↦ hY (Subtype.ext hEq)
    simpa [g] using ENNReal.ofReal_le_ofReal (one_le_dobrushinFactor_of_ne_singleton W hα hne)
  have hcond_step : ∀ (Y : {S : Finset 𝕏 // y ∈ S}) (hxY : x ∉ Y.1)
      (hlt : ord.lt ⟨insert x Y.1, Finset.mem_insert_self x Y.1⟩ X),
      f Y ≤ g ⟨Y, fun h ↦ (hxY h).elim⟩ *
        g ⟨⟨insert x Y.1, Finset.mem_insert_of_mem Y.2⟩,
          fun _ ↦ ((ord.lt_iff_le_not_ge _ _).mp hlt).1⟩ := by
    intro Y hxY hlt
    have hfac_eq : dobrushinFactor Wx α y Y.1 =
        dobrushinFactor (condInteraction W {x}) α y Y.1 := by
      rw [dobrushinFactor_def, dobrushinFactor_def, dobrushinFactorOn_def, dobrushinFactorOn_def]
      dsimp only [Wx]
      rw [interpInteraction_of_notMem_lt W ord X hxY hlt,
        condInteraction_singleton_boundary W hxY]
    have hreal : dobrushinFactor (condInteraction W {x}) α y Y.1 ≤
        dobrushinFactor W α y Y.1 * dobrushinFactor W α y (insert x Y.1) := by
      have hp : ({x} : Finset 𝕏).powerset = {∅, {x}} := by
        ext C
        simp [Finset.subset_singleton_iff]
      have hcond := dobrushinFactor_cond_le_prod_dobrushinFactor (B := {x}) (Y := Y.1) W hα y
        (Finset.disjoint_singleton_right.mpr hxY)
      rw [hp, Finset.prod_pair (Finset.singleton_ne_empty x).symm, Finset.union_empty,
        Finset.union_singleton] at hcond
      exact hcond
    calc f Y = ENNReal.ofReal (dobrushinFactor Wx α y Y.1) := rfl
      _ = ENNReal.ofReal (dobrushinFactor (condInteraction W {x}) α y Y.1) := by rw [hfac_eq]
      _ ≤ ENNReal.ofReal (dobrushinFactor W α y Y.1 * dobrushinFactor W α y (insert x Y.1)) :=
          ENNReal.ofReal_le_ofReal hreal
      _ = g ⟨Y, fun h ↦ (hxY h).elim⟩ *
            g ⟨⟨insert x Y.1, Finset.mem_insert_of_mem Y.2⟩,
              fun _ ↦ ((ord.lt_iff_le_not_ge _ _).mp hlt).1⟩ :=
          ENNReal.ofReal_mul (dobrushinFactor_nonneg W α y Y.1)
  have hsame_notMem : ∀ (Y : {S : Finset 𝕏 // y ∈ S}) (hxY : x ∉ Y.1)
      (hge : ¬ ord.lt ⟨insert x Y.1, Finset.mem_insert_self x Y.1⟩ X),
      f Y = g ⟨Y, fun h ↦ (hxY h).elim⟩ := by
    intro Y hxY hge
    simp only [f, g, dobrushinFactor_def, dobrushinFactorOn_def, Wx,
      interpInteraction_of_notMem_ge W ord X hxY hge]
  let gtail : SubType → ENNReal := fun Y ↦ if Y.1 = y0 then 1 else g Y
  have hgtail1 : ∀ Y : SubType, 1 ≤ gtail Y := fun Y ↦ by
    by_cases hY : Y.1 = y0
    · simp [gtail, hY]
    · simp [gtail, hY, hg1 Y hY]
  have htail_dom_into : ∀ (p : SubType → ENNReal) (hp1 : ∀ Z, 1 ≤ p Z)
      (hp_eq : ∀ (Z : SubType), Z.1 ≠ y0 →
        (y ≠ x → Z.1.1 ≠ insert x {y}) → p Z = g Z)
      (s : Finset {S : {T : Finset 𝕏 // y ∈ T} // S ≠ y0})
      (hp_pair : ∀ Y ∈ s, ∀ (hYX : Y.1.1 = X.1), y ≠ x → Y.1.1 = insert x {y} →
        p ⟨Y.1, fun h ↦ ((Subtype.ext hYX : (⟨Y.1.1, h⟩ : {S : Finset 𝕏 // x ∈ S}) = X) ▸
          ord.le_refl X)⟩ =
        g ⟨Y.1, fun h ↦ ((Subtype.ext hYX : (⟨Y.1.1, h⟩ : {S : Finset 𝕏 // x ∈ S}) = X) ▸
          ord.le_refl X)⟩),
      ∏ Y ∈ s, f Y.1 ≤ ∏' Z : SubType, p Z := by
    intro p hp1 hp_eq s hp_pair
    let sNotLt := s.filter fun Y ↦ x ∉ Y.1.1 ∧
      ord.lt ⟨insert x Y.1.1, Finset.mem_insert_self x Y.1.1⟩ X
    let sNotGe := s.filter fun Y ↦ x ∉ Y.1.1 ∧
      ¬ ord.lt ⟨insert x Y.1.1, Finset.mem_insert_self x Y.1.1⟩ X
    let sMemX := s.filter fun Y ↦ x ∈ Y.1.1 ∧ Y.1.1 = X.1
    let sMemOther := s.filter fun Y ↦ x ∈ Y.1.1 ∧ Y.1.1 ≠ X.1
    have hsplit1 : ∏ Y ∈ s, f Y.1 =
        (∏ Y ∈ s with x ∉ Y.1.1, f Y.1) * (∏ Y ∈ s with x ∈ Y.1.1, f Y.1) :=
      (Finset.prod_filter_mul_prod_filter_not s (fun Y ↦ x ∉ Y.1.1) (fun Y ↦ f Y.1)).symm.trans
        (by congr 1; refine Finset.prod_congr ?_ fun _ _ ↦ rfl; ext Y; simp)
    have hsplit2 : ∏ Y ∈ s with x ∉ Y.1.1, f Y.1 =
        (∏ Y ∈ sNotLt, f Y.1) * (∏ Y ∈ sNotGe, f Y.1) := by
      rw [← Finset.prod_filter_mul_prod_filter_not (s.filter fun Y ↦ x ∉ Y.1.1)
        (fun Y ↦ ord.lt ⟨insert x Y.1.1, Finset.mem_insert_self x Y.1.1⟩ X) (fun Y ↦ f Y.1)]
      simp only [sNotLt, sNotGe, Finset.filter_filter]
    have hsplit3 : ∏ Y ∈ s with x ∈ Y.1.1, f Y.1 =
        (∏ Y ∈ sMemX, f Y.1) * (∏ Y ∈ sMemOther, f Y.1) := by
      rw [← Finset.prod_filter_mul_prod_filter_not (s.filter fun Y ↦ x ∈ Y.1.1)
        (fun Y ↦ Y.1.1 = X.1) (fun Y ↦ f Y.1)]
      simp only [sMemX, sMemOther, Finset.filter_filter]
    have hMemOther_one : ∏ Y ∈ sMemOther, f Y.1 = 1 := by
      refine Finset.prod_eq_one fun Y hY ↦ ?_
      have hmem := (Finset.mem_filter.mp hY).2
      have hW1 : Wx Y.1.1 = 1 := by simp [Wx, interpInteraction_of_mem W ord X hmem.1, hmem.2]
      simp [f, dobrushinFactor_def, dobrushinFactorOn_of_eq_one hW1]
    let tA1 : Finset SubType := sNotLt.attach.map
      ⟨fun Y : {x // x ∈ sNotLt} ↦
          (⟨Y.1.1, fun h ↦ ((Finset.mem_filter.mp Y.2).2.1 h).elim⟩ : SubType),
        fun a b hEq ↦ Subtype.ext (Subtype.ext (Subtype.ext
          (congrArg (fun Z : SubType ↦ Z.1.1) hEq)))⟩
    let tA2 : Finset SubType := sNotLt.attach.map
      ⟨fun Y : {x // x ∈ sNotLt} ↦
          (⟨⟨insert x Y.1.1.1, Finset.mem_insert_of_mem Y.1.1.2⟩,
            fun _ ↦ ((ord.lt_iff_le_not_ge _ _).mp (Finset.mem_filter.mp Y.2).2.2).1⟩ : SubType),
        fun a b hEq ↦ Subtype.ext (Subtype.ext (Subtype.ext <| by
          have hv : insert x a.1.1.1 = insert x b.1.1.1 :=
            congrArg (fun Z : SubType ↦ Z.1.1) hEq
          have hxa : x ∉ a.1.1.1 := (Finset.mem_filter.mp a.2).2.1
          have hxb : x ∉ b.1.1.1 := (Finset.mem_filter.mp b.2).2.1
          calc a.1.1.1 = (insert x a.1.1.1).erase x := (Finset.erase_insert hxa).symm
            _ = (insert x b.1.1.1).erase x := by rw [hv]
            _ = b.1.1.1 := Finset.erase_insert hxb))⟩
    let tB : Finset SubType := sNotGe.attach.map
      ⟨fun Y : {x // x ∈ sNotGe} ↦
          (⟨Y.1.1, fun h ↦ ((Finset.mem_filter.mp Y.2).2.1 h).elim⟩ : SubType),
        fun a b hEq ↦ Subtype.ext (Subtype.ext (Subtype.ext
          (congrArg (fun Z : SubType ↦ Z.1.1) hEq)))⟩
    let tC : Finset SubType := sMemX.attach.map
      ⟨fun Y : {x // x ∈ sMemX} ↦
          (⟨Y.1.1, fun h ↦ by
            have hYX : Y.1.1.1 = X.1 := (Finset.mem_filter.mp Y.2).2.2
            exact ((Subtype.ext hYX : (⟨Y.1.1.1, h⟩ : {S : Finset 𝕏 // x ∈ S}) = X) ▸
              ord.le_refl X)⟩ : SubType),
        fun a b hEq ↦ Subtype.ext (Subtype.ext (Subtype.ext
          (congrArg (fun Z : SubType ↦ Z.1.1) hEq)))⟩
    have hdisj_A1_A2 : Disjoint tA1 tA2 := by
      rw [Finset.disjoint_left]
      intro Z h1 h2
      simp only [tA1, tA2, Finset.mem_map, Finset.mem_attach, true_and] at h1 h2
      obtain ⟨⟨Y₁, hY₁⟩, hEq1⟩ := h1
      obtain ⟨⟨Y₂, _⟩, hEq2⟩ := h2
      have hv : Y₁.1.1 = insert x Y₂.1.1 :=
        (congrArg (fun Z : SubType ↦ Z.1.1) hEq1).trans
          (congrArg (fun Z : SubType ↦ Z.1.1) hEq2).symm
      exact (Finset.mem_filter.mp hY₁).2.1 (hv ▸ Finset.mem_insert_self x Y₂.1.1)
    have hdisj_A1_B : Disjoint tA1 tB := by
      rw [Finset.disjoint_left]
      intro Z h1 h2
      simp only [tA1, tB, Finset.mem_map, Finset.mem_attach, true_and] at h1 h2
      obtain ⟨⟨Y₁, hY₁⟩, hEq1⟩ := h1
      obtain ⟨⟨Y₂, hY₂⟩, hEq2⟩ := h2
      have hYeq : Y₁ = Y₂ := Subtype.ext (Subtype.ext
        ((congrArg (fun Z : SubType ↦ Z.1.1) hEq1).trans
          (congrArg (fun Z : SubType ↦ Z.1.1) hEq2).symm))
      subst hYeq
      exact (Finset.mem_filter.mp hY₂).2.2 (Finset.mem_filter.mp hY₁).2.2
    have hdisj_A1_C : Disjoint tA1 tC := by
      rw [Finset.disjoint_left]
      intro Z h1 h2
      simp only [tA1, tC, Finset.mem_map, Finset.mem_attach, true_and] at h1 h2
      obtain ⟨⟨Y₁, hY₁⟩, hEq1⟩ := h1
      obtain ⟨⟨Y₂, hY₂⟩, hEq2⟩ := h2
      have hv : Y₁.1.1 = Y₂.1.1 :=
        (congrArg (fun Z : SubType ↦ Z.1.1) hEq1).trans
          (congrArg (fun Z : SubType ↦ Z.1.1) hEq2).symm
      exact (Finset.mem_filter.mp hY₁).2.1 (hv ▸ (Finset.mem_filter.mp hY₂).2.1)
    have hdisj_A2_B : Disjoint tA2 tB := by
      rw [Finset.disjoint_left]
      intro Z h1 h2
      simp only [tA2, tB, Finset.mem_map, Finset.mem_attach, true_and] at h1 h2
      obtain ⟨⟨Y₁, _⟩, hEq1⟩ := h1
      obtain ⟨⟨Y₂, hY₂⟩, hEq2⟩ := h2
      have hv : insert x Y₁.1.1 = Y₂.1.1 :=
        (congrArg (fun Z : SubType ↦ Z.1.1) hEq1).trans
          (congrArg (fun Z : SubType ↦ Z.1.1) hEq2).symm
      exact (Finset.mem_filter.mp hY₂).2.1 (hv ▸ Finset.mem_insert_self x Y₁.1.1)
    have hdisj_A2_C : Disjoint tA2 tC := by
      rw [Finset.disjoint_left]
      intro Z h1 h2
      simp only [tA2, tC, Finset.mem_map, Finset.mem_attach, true_and] at h1 h2
      obtain ⟨⟨Y₁, hY₁⟩, hEq1⟩ := h1
      obtain ⟨⟨Y₂, hY₂⟩, hEq2⟩ := h2
      have hv : insert x Y₁.1.1 = Y₂.1.1 :=
        (congrArg (fun Z : SubType ↦ Z.1.1) hEq1).trans
          (congrArg (fun Z : SubType ↦ Z.1.1) hEq2).symm
      have hYX : Y₂.1.1 = X.1 := (Finset.mem_filter.mp hY₂).2.2
      have hEqX : (⟨insert x Y₁.1.1, Finset.mem_insert_self x Y₁.1.1⟩ :
          {S : Finset 𝕏 // x ∈ S}) = X := Subtype.ext (hv.trans hYX)
      have hlt := (Finset.mem_filter.mp hY₁).2.2
      rw [hEqX] at hlt
      exact ((ord.lt_iff_le_not_ge X X).mp hlt).2 (ord.le_refl X)
    have hdisj_B_C : Disjoint tB tC := by
      rw [Finset.disjoint_left]
      intro Z h1 h2
      simp only [tB, tC, Finset.mem_map, Finset.mem_attach, true_and] at h1 h2
      obtain ⟨⟨Y₁, hY₁⟩, hEq1⟩ := h1
      obtain ⟨⟨Y₂, hY₂⟩, hEq2⟩ := h2
      have hv : Y₁.1.1 = Y₂.1.1 :=
        (congrArg (fun Z : SubType ↦ Z.1.1) hEq1).trans
          (congrArg (fun Z : SubType ↦ Z.1.1) hEq2).symm
      exact (Finset.mem_filter.mp hY₁).2.1 (hv ▸ (Finset.mem_filter.mp hY₂).2.1)
    let t : Finset SubType := ((tA1 ∪ tA2) ∪ tB) ∪ tC
    have hprod_t : ∏ Z ∈ t, p Z =
        ((∏ Z ∈ tA1, p Z) * (∏ Z ∈ tA2, p Z)) *
          ((∏ Z ∈ tB, p Z) * (∏ Z ∈ tC, p Z)) := by
      have h12 : Disjoint (tA1 ∪ tA2) tB := Finset.disjoint_union_left.mpr ⟨hdisj_A1_B, hdisj_A2_B⟩
      have h123 : Disjoint ((tA1 ∪ tA2) ∪ tB) tC :=
        Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdisj_A1_C, hdisj_A2_C⟩,
          hdisj_B_C⟩
      rw [Finset.prod_union h123, Finset.prod_union h12, Finset.prod_union hdisj_A1_A2]
      ring
    have hA_le : ∏ Y ∈ sNotLt, f Y.1 ≤ (∏ Z ∈ tA1, p Z) * (∏ Z ∈ tA2, p Z) := by
      rw [← Finset.prod_attach sNotLt _, Finset.prod_map, Finset.prod_map,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod fun Y _ ↦ ?_
      have hmem := Finset.mem_filter.mp Y.2
      have h1 := hcond_step Y.1.1 hmem.2.1 hmem.2.2
      have hne1 : Y.1.1 ≠ y0 := Y.1.2
      have hne1_pair : y ≠ x → Y.1.1.1 ≠ insert x {y} := fun _ hEq ↦
        hmem.2.1 (hEq ▸ Finset.mem_insert_self x {y})
      have hne2 : (⟨insert x Y.1.1.1, Finset.mem_insert_of_mem Y.1.1.2⟩ :
          {S : Finset 𝕏 // y ∈ S}) ≠ y0 := by
        intro hEq
        have hv : insert x Y.1.1.1 = {y} := congrArg Subtype.val hEq
        have hxy : x = y := Finset.mem_singleton.mp (hv ▸ Finset.mem_insert_self x Y.1.1.1)
        exact hmem.2.1 (hxy ▸ Y.1.1.2)
      have hne2_pair : y ≠ x → insert x Y.1.1.1 ≠ insert x {y} := by
        intro hyx' hEq
        have hxa : x ∉ Y.1.1.1 := hmem.2.1
        have hxy' : x ∉ ({y} : Finset 𝕏) := fun h ↦ hyx' (Finset.mem_singleton.mp h).symm
        have her : Y.1.1.1 = {y} := by
          calc Y.1.1.1 = (insert x Y.1.1.1).erase x := (Finset.erase_insert hxa).symm
            _ = (insert x ({y} : Finset 𝕏)).erase x := by rw [hEq]
            _ = {y} := Finset.erase_insert hxy'
        exact hne1 (Subtype.ext her)
      rw [hp_eq _ hne1 hne1_pair, hp_eq _ hne2 hne2_pair]
      exact h1
    have hB_le : ∏ Y ∈ sNotGe, f Y.1 ≤ ∏ Z ∈ tB, p Z := by
      rw [← Finset.prod_attach sNotGe _, Finset.prod_map]
      refine Finset.prod_le_prod fun Y _ ↦ ?_
      have hmem := Finset.mem_filter.mp Y.2
      have hne1_pair : y ≠ x → Y.1.1.1 ≠ insert x {y} := fun _ hEq ↦
        hmem.2.1 (hEq ▸ Finset.mem_insert_self x {y})
      rw [hp_eq _ Y.1.2 hne1_pair]
      exact (hsame_notMem Y.1.1 hmem.2.1 hmem.2.2).le
    have hC_le : ∏ Y ∈ sMemX, f Y.1 ≤ ∏ Z ∈ tC, p Z := by
      rw [← Finset.prod_attach sMemX _, Finset.prod_map]
      refine Finset.prod_le_prod fun Y _ ↦ ?_
      have hmem := Finset.mem_filter.mp Y.2
      have hfac : dobrushinFactor Wx α y Y.1.1.1 = dobrushinFactor W α y Y.1.1.1 := by
        rw [dobrushinFactor_def, dobrushinFactor_def, dobrushinFactorOn_def, dobrushinFactorOn_def]
        dsimp only [Wx]
        rw [interpInteraction_of_mem W ord X hmem.2.1, ite_eq_left hmem.2.2]
      have hp_eq_C :
          p ⟨Y.1.1, fun h ↦ by
            have hYX : Y.1.1.1 = X.1 := hmem.2.2
            exact ((Subtype.ext hYX : (⟨Y.1.1.1, h⟩ : {S : Finset 𝕏 // x ∈ S}) = X) ▸
              ord.le_refl X)⟩ =
          g ⟨Y.1.1, fun h ↦ by
            have hYX : Y.1.1.1 = X.1 := hmem.2.2
            exact ((Subtype.ext hYX : (⟨Y.1.1.1, h⟩ : {S : Finset 𝕏 // x ∈ S}) = X) ▸
              ord.le_refl X)⟩ := by
        by_cases hpair : y ≠ x ∧ Y.1.1.1 = insert x {y}
        · exact hp_pair Y.1 hmem.1 hmem.2.2 hpair.1 hpair.2
        · refine hp_eq _ Y.1.2 fun hyx' hEq ↦ hpair ⟨hyx', hEq⟩
      have hZ_eq : (⟨Y.1.1, fun h ↦ by
            have hYX : Y.1.1.1 = X.1 := hmem.2.2
            exact ((Subtype.ext hYX : (⟨Y.1.1.1, h⟩ : {S : Finset 𝕏 // x ∈ S}) = X) ▸
              ord.le_refl X)⟩ : SubType) =
          ⟨Y.1.1, fun h ↦ by
            have hYX : Y.1.1.1 = X.1 := (Finset.mem_filter.mp Y.2).2.2
            exact ((Subtype.ext hYX : (⟨Y.1.1.1, h⟩ : {S : Finset 𝕏 // x ∈ S}) = X) ▸
              ord.le_refl X)⟩ := Subtype.ext rfl
      change f Y.1.1 ≤ p ⟨Y.1.1, fun h ↦ by
            have hYX : Y.1.1.1 = X.1 := (Finset.mem_filter.mp Y.2).2.2
            exact ((Subtype.ext hYX : (⟨Y.1.1.1, h⟩ : {S : Finset 𝕏 // x ∈ S}) = X) ▸
              ord.le_refl X)⟩
      rw [← hZ_eq, hp_eq_C]
      simp only [f, g, hfac]
      exact le_rfl
    calc ∏ Y ∈ s, f Y.1
        = ((∏ Y ∈ sNotLt, f Y.1) * (∏ Y ∈ sNotGe, f Y.1)) *
            ((∏ Y ∈ sMemX, f Y.1) * 1) := by
          rw [hsplit1, hsplit2, hsplit3, hMemOther_one]
      _ = (∏ Y ∈ sNotLt, f Y.1) * ((∏ Y ∈ sNotGe, f Y.1) * (∏ Y ∈ sMemX, f Y.1)) := by ring
      _ ≤ ((∏ Z ∈ tA1, p Z) * (∏ Z ∈ tA2, p Z)) *
            ((∏ Z ∈ tB, p Z) * (∏ Z ∈ tC, p Z)) :=
          mul_le_mul' hA_le (mul_le_mul' hB_le hC_le)
      _ = ∏ Z ∈ t, p Z := hprod_t.symm
      _ ≤ ∏' Z : SubType, p Z := ennreal_finset_prod_le_tprod hp1 t
  have htail_iSup :
      ∏' Y : {S : {T : Finset 𝕏 // y ∈ T} // S ≠ y0}, f Y.1 ≤ ∏' Z : SubType, gtail Z := by
    rw [ennreal_tprod_eq_iSup_of_one_le
      (f := fun Y : {S : {T : Finset 𝕏 // y ∈ T} // S ≠ y0} ↦ f Y.1)
      (fun Y ↦ hf1 Y.1 Y.2)]
    refine iSup_le fun s ↦ htail_dom_into gtail hgtail1 (fun Z hZ _ ↦ by simp [gtail, hZ]) s ?_
    intro Y _ _ _ _
    simp [gtail, Y.2]
  by_cases hyx : y = x
  · subst hyx
    by_cases hle : ord.le ⟨{y}, Finset.mem_singleton_self y⟩ X
    · let y0Sub : SubType := ⟨y0, fun _ ↦ hle⟩
      have hgtail_eq : ∏' Z : SubType, gtail Z =
          ∏' Z : {Z : SubType // Z ≠ y0Sub}, g Z.1 := by
        rw [ennreal_tprod_split_isolated y0Sub (fun Z _ ↦ hgtail1 Z)]
        simp only [gtail, y0Sub, ↓reduceIte, one_mul]
        congr 1
        ext Z
        have hZne : Z.1.1 ≠ y0 := fun hEq ↦ Z.2 (Subtype.ext hEq)
        simp [hZne]
      have h0 : f y0 ≤ g y0Sub := by
        simp only [f, g, y0Sub, y0, dobrushinFactor_singleton, Wx,
          interpInteraction_singleton_self]
        split_ifs with hXeq
        · rfl
        · rw [norm_one, ENNReal.ofReal_one]
          rcases hguard with hne | hXle | hW1
          · exact (hne rfl).elim
          · exact False.elim (hXeq (congrArg Subtype.val (ord.le_antisymm X _ hXle hle)))
          · simpa using ENNReal.ofReal_le_ofReal hW1
      rw [dobrushinProd_def, ennreal_tprod_split_isolated y0 hf1,
        ennreal_tprod_split_isolated y0Sub (fun Z hZ ↦ hg1 Z fun hEq ↦ hZ (Subtype.ext hEq)),
        ← hgtail_eq]
      exact mul_le_mul' h0 htail_iSup
    · have hnoy0 : ∀ Z : SubType, Z.1 ≠ y0 := by
        intro Z hEq
        have hZeq : (⟨Z.1.1, Z.1.2⟩ : {S : Finset 𝕏 // y ∈ S}) =
            ⟨{y}, Finset.mem_singleton_self y⟩ := Subtype.ext (congrArg Subtype.val hEq)
        exact hle (hZeq ▸ Z.2 Z.1.2)
      have hgtail_eq : gtail = g := by
        ext Z
        simp [gtail, hnoy0 Z]
      have h0 : f y0 = 1 := by
        have hXne : X.1 ≠ {y} := fun hEq ↦ hle
          ((Subtype.ext hEq.symm : (⟨{y}, Finset.mem_singleton_self y⟩ :
            {S : Finset 𝕏 // y ∈ S}) = X) ▸ ord.le_refl X)
        simp [f, y0, dobrushinFactor_singleton, Wx, interpInteraction_singleton_self, hXne]
      rw [dobrushinProd_def]
      change ∏' Y : {S : Finset 𝕏 // y ∈ S}, f Y ≤ ∏' Z : SubType, g Z
      rw [ennreal_tprod_split_isolated y0 hf1, h0, one_mul, ← hgtail_eq]
      exact htail_iSup
  · have hx_notMem_y0 : x ∉ y0.1 := fun h ↦ hyx (Finset.mem_singleton.mp h).symm
    let y0Sub : SubType := ⟨y0, fun h ↦ (hx_notMem_y0 h).elim⟩
    have hgtail_eq : ∏' Z : SubType, gtail Z =
        ∏' Z : {Z : SubType // Z ≠ y0Sub}, g Z.1 := by
      rw [ennreal_tprod_split_isolated y0Sub (fun Z _ ↦ hgtail1 Z)]
      simp only [gtail, y0Sub, ↓reduceIte, one_mul]
      congr 1
      ext Z
      have hZne : Z.1.1 ≠ y0 := fun hEq ↦ Z.2 (Subtype.ext hEq)
      simp [hZne]
    by_cases hlt : ord.lt ⟨insert x y0.1, Finset.mem_insert_self x y0.1⟩ X
    · let y0xSub : SubType :=
        ⟨⟨insert x y0.1, Finset.mem_insert_of_mem y0.2⟩,
          fun _ ↦ ((ord.lt_iff_le_not_ge _ _).mp hlt).1⟩
      have hy0x_ne : y0xSub ≠ y0Sub := by
        intro hEq
        have hv : insert x y0.1 = y0.1 := congrArg (fun Z : SubType ↦ Z.1.1) hEq
        exact hx_notMem_y0 (hv ▸ Finset.mem_insert_self x y0.1)
      let gtail2 : SubType → ENNReal :=
        fun Z ↦ if Z = y0Sub ∨ Z = y0xSub then 1 else g Z
      have hgtail2_1 : ∀ Z : SubType, 1 ≤ gtail2 Z := fun Z ↦ by
        by_cases hZ : Z = y0Sub ∨ Z = y0xSub
        · simp [gtail2, hZ]
        · push Not at hZ
          have hZy0 : Z.1 ≠ y0 := fun hEq ↦ hZ.1 (Subtype.ext hEq)
          simp [gtail2, hZ.1, hZ.2, hg1 Z hZy0]
      have htail_iSup2 :
          ∏' Y : {S : {T : Finset 𝕏 // y ∈ T} // S ≠ y0}, f Y.1 ≤ ∏' Z : SubType, gtail2 Z := by
        rw [ennreal_tprod_eq_iSup_of_one_le
          (f := fun Y : {S : {T : Finset 𝕏 // y ∈ T} // S ≠ y0} ↦ f Y.1)
          (fun Y ↦ hf1 Y.1 Y.2)]
        refine iSup_le fun s ↦ htail_dom_into gtail2 hgtail2_1 (fun Z hZ1 hZ2 ↦ ?_) s ?_
        · have hZy0 : Z ≠ y0Sub := fun hEq ↦ hZ1 (congrArg Subtype.val hEq)
          have hZy0x : Z ≠ y0xSub := fun hEq ↦
            hZ2 hyx (congrArg (fun W : SubType ↦ W.1.1) hEq)
          simp [gtail2, hZy0, hZy0x]
        · intro Y _ hYX _ hEq
          have hXeq : (⟨insert x y0.1, Finset.mem_insert_self x y0.1⟩ :
              {S : Finset 𝕏 // x ∈ S}) = X :=
            Subtype.ext (hEq.symm.trans hYX)
          have hlt' := hlt
          rw [hXeq] at hlt'
          exact False.elim (((ord.lt_iff_le_not_ge X X).mp hlt').2 (ord.le_refl X))
      have hgtail2_eq :
          ∏' Z : SubType, g Z = g y0Sub * (g y0xSub * ∏' Z : SubType, gtail2 Z) := by
        let y0xIn : {Z : SubType // Z ≠ y0Sub} := ⟨y0xSub, hy0x_ne⟩
        have hg_sub1 : ∀ Z : {Z : SubType // Z ≠ y0Sub}, Z ≠ y0xIn → 1 ≤ g Z.1 := fun Z _ ↦
          hg1 Z.1 fun hEq ↦ Z.2 (Subtype.ext hEq)
        rw [ennreal_tprod_split_isolated y0Sub (fun Z hZ ↦ hg1 Z fun hEq ↦ hZ (Subtype.ext hEq)),
          ennreal_tprod_split_isolated y0xIn hg_sub1]
        congr 2
        rw [ennreal_tprod_split_isolated y0Sub (fun Z _ ↦ hgtail2_1 Z)]
        have h1 : gtail2 y0Sub = 1 := by simp [gtail2]
        rw [h1, one_mul, ennreal_tprod_split_isolated y0xIn (fun Z _ ↦ hgtail2_1 Z.1)]
        have h2 : gtail2 y0xIn.1 = 1 := by simp [gtail2, y0xIn]
        rw [h2, one_mul]
        congr 1
        funext Z
        have hZ1 : Z.1.1 ≠ y0Sub := Z.1.2
        have hZ2 : Z.1.1 ≠ y0xSub := fun hEq ↦ Z.2 (Subtype.ext hEq)
        simp [gtail2, hZ1, hZ2]
      have h0 : f y0 ≤ g y0Sub * g y0xSub := hcond_step y0 hx_notMem_y0 hlt
      rw [dobrushinProd_def, ennreal_tprod_split_isolated y0 hf1, hgtail2_eq, ← mul_assoc]
      exact mul_le_mul' h0 htail_iSup2
    · have h0 : f y0 ≤ g y0Sub := (hsame_notMem y0 hx_notMem_y0 hlt).le
      rw [dobrushinProd_def, ennreal_tprod_split_isolated y0 hf1,
        ennreal_tprod_split_isolated y0Sub (fun Z hZ ↦ hg1 Z fun hEq ↦ hZ (Subtype.ext hEq)),
        ← hgtail_eq]
      exact mul_le_mul' h0 htail_iSup

/-- Counterexample on `Fin 2` showing that `\label{cor:criterion-interpolation-stability}`
(lines 549–555 of `arXiv:2508.12078v1`) fails at $y = x$ when $\{x\} \prec X$ and
$\|W(\{x\})\| < 1$: taking $x = y = 0$, $X = \{0, 1\}$ with $\{0\} \prec \{0, 1\}$, $W(\{0\}) = 0$,
and $W(S) = 1$ otherwise, the left-hand side equals $1$ while the right-hand side equals $0$. -/
theorem criterion_interpolation_stability_counterexample :
    ∃ (W : Finset (Fin 2) → ℂ) (α : Fin 2 → ℝ) (x : Fin 2)
      (ord : LinearOrder {S : Finset (Fin 2) // x ∈ S}) (X : {S : Finset (Fin 2) // x ∈ S}),
      (∀ u, 0 ≤ α u) ∧
      ¬ (dobrushinProd (interpInteraction W x ord X) α x ≤
          ∏' Y : {Y : {S : Finset (Fin 2) // x ∈ S} // ∀ hy : x ∈ Y.1, ord.le ⟨Y.1, hy⟩ X},
            ENNReal.ofReal (dobrushinFactor W α x Y.1.1)) := by
  let W : Finset (Fin 2) → ℂ := fun S ↦ if S = {0} then 0 else 1
  let α : Fin 2 → ℝ := fun _ ↦ 0
  let ord : LinearOrder {S : Finset (Fin 2) // (0 : Fin 2) ∈ S} :=
    LinearOrder.lift' (fun S : {S : Finset (Fin 2) // (0 : Fin 2) ∈ S} ↦ #S.1) <| by
      intro a b hEq
      dsimp only at hEq
      apply Subtype.ext
      ext i
      fin_cases i
      · exact ⟨fun _ ↦ b.2, fun _ ↦ a.2⟩
      · have hiff : ∀ S : Finset (Fin 2), (0 : Fin 2) ∈ S → ((1 : Fin 2) ∈ S ↔ #S = 2) := by
          intro S h0S
          constructor
          · intro h1S
            have huniv : S = Finset.univ := by
              ext k
              fin_cases k <;> simp [h0S, h1S]
            rw [huniv]
            decide
          · intro hS2
            by_contra h1S
            have hsub : S ⊆ {0} := by
              intro k hk
              fin_cases k
              · simp
              · exact (h1S hk).elim
            have hle := Finset.card_le_card hsub
            simp at hle
            omega
        change (1 : Fin 2) ∈ a.1 ↔ (1 : Fin 2) ∈ b.1
        rw [hiff a.1 a.2, hiff b.1 b.2, hEq]
  let X : {S : Finset (Fin 2) // (0 : Fin 2) ∈ S} := ⟨{0, 1}, by simp⟩
  refine ⟨W, α, 0, ord, X, fun _ ↦ le_rfl, ?_⟩
  let x0 : {S : Finset (Fin 2) // (0 : Fin 2) ∈ S} := ⟨{0}, by simp⟩
  have hLHS_pos : 1 ≤ dobrushinProd (interpInteraction W 0 ord X) α 0 := by
    have hall1 : ∀ Y : {S : Finset (Fin 2) // (0 : Fin 2) ∈ S},
        1 ≤ ENNReal.ofReal (dobrushinFactor (interpInteraction W 0 ord X) α 0 Y.1) := by
      intro Y
      by_cases hY : Y = x0
      · subst hY
        have hXne : X.1 ≠ {0} := by decide
        simp [x0, dobrushinFactor_singleton, interpInteraction_singleton_self, hXne]
      · have hne : Y.1 ≠ {0} := fun hEq ↦ hY (Subtype.ext hEq)
        simpa using ENNReal.ofReal_le_ofReal
          (one_le_dobrushinFactor_of_ne_singleton _ (fun _ ↦ le_rfl) hne)
    rw [dobrushinProd_def]
    calc (1 : ENNReal) = ∏ Y ∈ (∅ : Finset {S : Finset (Fin 2) // (0 : Fin 2) ∈ S}),
            ENNReal.ofReal (dobrushinFactor (interpInteraction W 0 ord X) α 0 Y.1) := by simp
      _ ≤ ∏' Y : {S : Finset (Fin 2) // (0 : Fin 2) ∈ S},
            ENNReal.ofReal (dobrushinFactor (interpInteraction W 0 ord X) α 0 Y.1) :=
          ennreal_finset_prod_le_tprod hall1 ∅
  have hRHS_zero :
      (∏' Y : {Y : {S : Finset (Fin 2) // (0 : Fin 2) ∈ S} //
          ∀ hy : (0 : Fin 2) ∈ Y.1, ord.le ⟨Y.1, hy⟩ X},
        ENNReal.ofReal (dobrushinFactor W α 0 Y.1.1)) = 0 := by
    refine tprod_of_exists_eq_zero ?_
    have hle : ord.le x0 X := by
      change #({0} : Finset (Fin 2)) ≤ #({0, 1} : Finset (Fin 2))
      decide
    refine ⟨⟨x0, fun _ ↦ hle⟩, ?_⟩
    simp [x0, dobrushinFactor_singleton, W]
  rw [hRHS_zero]
  exact not_le_of_gt (zero_lt_one.trans_le hLHS_pos)

end Stability

end Papers.arxiv_2508_12078
