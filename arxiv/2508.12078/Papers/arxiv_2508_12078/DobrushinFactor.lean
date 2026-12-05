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

public import Papers.arxiv_2508_12078.EffectiveActivityRecursion

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Basic.ENNReal.Real
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Dobrushin--Sokal Factors and Multi-Body Criterion

This module formalizes Section 2.2 of Jan Philipp Neumann,
*A Multi-Body Dobrushin--Sokal Criterion -- Part I* (`arXiv:2508.12078v1`): the rescaled
activity radius $\alpha(x) = r(x)/(1 - r(x))$, the Dobrushin--Sokal factors, the
$\mathbb{R}_{\ge 0}^\infty$-valued infinite product over bonds containing $x$, and the
multi-body Dobrushin--Sokal criterion.

## Main declarations

- `ennreal_tprod_eq_iSup_of_one_le`, `ennreal_tprod_split_isolated`: `ℝ≥0∞` infinite-product
  identities for families bounded below by `1` outside at most one isolated index.
- `alphaOfRadius`: rescaled activity radius $\alpha(x) := r(x) / (1 - r(x))$.
- `dobrushinFactorOn`, `dobrushinFactor`: factor
  $\max(\{\|W(X)\|\} \cup \{1 + \|W(X) - 1\|\,\alpha^S \mid \varnothing \neq S \subseteq A\})$.
- `dobrushinProd`, `DobrushinSokalCriterion`: $\mathbb{R}_{\ge 0}^\infty$-valued product
  $\prod'_{X \in \mathbf{F}(x)} \mathrm{factor}(W, \alpha, x, X)$ and the criterion
  $\|z(x)\| \prod'_{X \in \mathbf{F}(x)} \mathrm{factor}(W, \alpha, x, X) \le r(x)$.

## Source correspondence

- `multibody-dobrushin-i-arxiv.tex` (`arXiv:2508.12078v1`),
  Section 2.2 (`subsec:results-pf-non-zero`, lines 129–142): `alphaOfRadius`,
  `dobrushinFactor`, `dobrushinProd`, `DobrushinSokalCriterion`.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2508_12078

/-! ### `ENNReal` infinite-product helpers -/

section ENNRealTprod

/-- For a family `f : ι → ℝ≥0∞` satisfying `1 ≤ f i` for all `i`, the infinite product equals
`⨆ s : Finset ι, ∏ i ∈ s, f i`. -/
theorem ennreal_tprod_eq_iSup_of_one_le {ι : Type*} {f : ι → ENNReal} (h1 : ∀ i, 1 ≤ f i) :
    ∏' i, f i = ⨆ s : Finset ι, ∏ i ∈ s, f i := by
  have hLUB : IsLUB (Set.range fun s : Finset ι ↦ ∏ i ∈ s, f i)
      (⨆ s : Finset ι, ∏ i ∈ s, f i) := isLUB_iSup
  exact (hasProd_of_isLUB_of_one_le _ h1 hLUB).tprod_eq

/-- Monotonicity of `ℝ≥0∞` infinite products for families `≥ 1` at every index. -/
theorem ennreal_tprod_le_tprod_of_one_le {ι₁ ι₂ : Type*} {f : ι₁ → ENNReal} {g : ι₂ → ENNReal}
    (hf1 : ∀ i, 1 ≤ f i) (hg1 : ∀ j, 1 ≤ g j)
    (hfin : ∀ s : Finset ι₁, ∃ t : Finset ι₂, ∏ i ∈ s, f i ≤ ∏ j ∈ t, g j) :
    ∏' i, f i ≤ ∏' j, g j := by
  rw [ennreal_tprod_eq_iSup_of_one_le hf1, ennreal_tprod_eq_iSup_of_one_le hg1]
  refine iSup_le fun s ↦ ?_
  obtain ⟨t, ht⟩ := hfin s
  exact ht.trans (le_iSup (fun t : Finset ι₂ ↦ ∏ j ∈ t, g j) t)

/-- Finite-product upper bound on `ℝ≥0∞` infinite products when all factors are `≥ 1`. -/
theorem ennreal_finset_prod_le_tprod {ι : Type*} {f : ι → ENNReal}
    (h1 : ∀ i, 1 ≤ f i) (s : Finset ι) :
    ∏ i ∈ s, f i ≤ ∏' i, f i := by
  rw [ennreal_tprod_eq_iSup_of_one_le h1]
  exact le_iSup (fun t : Finset ι ↦ ∏ i ∈ t, f i) s

/-- Splitting off an isolated index `i₀` from an `ℝ≥0∞` infinite product when all other factors
are `≥ 1` (valid unconditionally, including `f i₀ = 0` and `f i₀ = ⊤`). -/
theorem ennreal_tprod_split_isolated {ι : Type*} {f : ι → ENNReal} (i₀ : ι)
    (h1 : ∀ i ≠ i₀, 1 ≤ f i) :
    ∏' i, f i = f i₀ * ∏' j : {i : ι // i ≠ i₀}, f j.1 := by
  classical
  let g : {i : ι // i ≠ i₀} → ENNReal := fun j ↦ f j.1
  have hg1 : ∀ j, 1 ≤ g j := fun j ↦ h1 j.1 j.2
  have hg_hasProd : HasProd g (∏' j, g j) := by
    rw [ennreal_tprod_eq_iSup_of_one_le hg1]
    exact hasProd_of_isLUB_of_one_le _ hg1 isLUB_iSup
  by_cases hf0 : f i₀ = 0
  · rw [tprod_of_exists_eq_zero ⟨i₀, hf0⟩, hf0, zero_mul]
  · by_cases hftop : f i₀ = ⊤
    · have hg_one : 1 ≤ ∏' j, g j := by
        rw [ennreal_tprod_eq_iSup_of_one_le hg1]
        exact le_iSup_of_le ∅ (by simp)
      have hg_ne0 : ∏' j, g j ≠ 0 := (zero_lt_one.trans_le hg_one).ne'
      have htop_prod : HasProd f ⊤ := by
        change Filter.Tendsto (fun s : Finset ι ↦ ∏ i ∈ s, f i) Filter.atTop (nhds ⊤)
        rw [ENNReal.nhds_top', Filter.tendsto_iInf]
        intro r
        rw [Filter.tendsto_principal, Filter.eventually_atTop]
        refine ⟨{i₀}, fun s hs ↦ ?_⟩
        have hi₀ : i₀ ∈ s := hs (Finset.mem_singleton_self i₀)
        rw [← Finset.mul_prod_erase s f hi₀, hftop, ENNReal.top_mul]
        · exact ENNReal.coe_lt_top
        · have hge1 : 1 ≤ ∏ i ∈ s.erase i₀, f i :=
            Finset.one_le_prod fun i hi ↦ h1 i (Finset.ne_of_mem_erase hi)
          exact (zero_lt_one.trans_le hge1).ne'
      rw [htop_prod.tprod_eq, hftop, ENNReal.top_mul hg_ne0]
    · let h : ι → ENNReal := fun i ↦ if i = i₀ then 1 else f i
      have hh_hasProd : HasProd h (∏' j, g j) := by
        let emb : {i : ι // i ≠ i₀} ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
        have hsum : HasProd (fun j ↦ h (emb j)) (∏' j, g j) := by
          refine hg_hasProd.congr_fun fun j ↦ ?_
          simp [h, emb, j.2, g]
        change Filter.Tendsto (fun s : Finset {i : ι // i ≠ i₀} ↦ ∏ j ∈ s, h (emb j))
          Filter.atTop (nhds (∏' j, g j)) at hsum
        change Filter.Tendsto (fun s : Finset ι ↦ ∏ i ∈ s, h i) Filter.atTop (nhds (∏' j, g j))
        rw [Filter.tendsto_atTop'] at hsum ⊢
        intro U hU
        obtain ⟨t, ht⟩ := hsum U hU
        refine ⟨t.map emb, fun s hs ↦ ?_⟩
        let s' : Finset {i : ι // i ≠ i₀} := s.subtype fun i ↦ i ≠ i₀
        have ht_le : t ⊆ s' := by
          intro j hj
          rw [Finset.mem_subtype]
          exact hs (Finset.mem_map.mpr ⟨j, hj, rfl⟩)
        have hprod_eq : ∏ i ∈ s, h i = ∏ j ∈ s', h (emb j) := by
          have hfilter : s.filter (fun i ↦ i ≠ i₀) = s'.map emb := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_map, emb,
              Function.Embedding.coeFn_mk, Subtype.exists]
            constructor
            · rintro ⟨his, hne⟩
              refine ⟨i, hne, ?_, rfl⟩
              rw [Finset.mem_subtype]
              exact his
            · rintro ⟨a, ha, has, rfl⟩
              rw [Finset.mem_subtype] at has
              exact ⟨has, ha⟩
          rw [← Finset.prod_filter_mul_prod_filter_not s (fun i ↦ i ≠ i₀) h]
          have h2 : ∏ i ∈ s with ¬ i ≠ i₀, h i = 1 := by
            refine Finset.prod_eq_one fun i hi ↦ ?_
            have heq : i = i₀ := not_not.mp (Finset.mem_filter.mp hi).2
            simp [h, heq]
          rw [h2, mul_one, hfilter, Finset.prod_map]
        rw [hprod_eq]
        exact ht s' ht_le
      have hf_hasProd : HasProd f (f i₀ * ∏' j, g j) := by
        have hmul := ENNReal.Tendsto.const_mul hh_hasProd (a := f i₀) (Or.inr hftop)
        change Filter.Tendsto (fun s : Finset ι ↦ f i₀ * ∏ i ∈ s, h i) Filter.atTop
          (nhds (f i₀ * ∏' j, g j)) at hmul
        change Filter.Tendsto (fun s : Finset ι ↦ ∏ i ∈ s, f i) Filter.atTop
          (nhds (f i₀ * ∏' j, g j))
        rw [Filter.tendsto_atTop'] at hmul ⊢
        intro U hU
        obtain ⟨s, hs⟩ := hmul U hU
        refine ⟨insert i₀ s, fun t ht ↦ ?_⟩
        have hi₀t : i₀ ∈ t := ht (Finset.mem_insert_self i₀ s)
        have hprod : ∏ i ∈ t, f i = f i₀ * ∏ i ∈ t, h i := by
          rw [← Finset.mul_prod_erase t f hi₀t, ← Finset.mul_prod_erase t h hi₀t]
          have hi₀1 : h i₀ = 1 := by simp [h]
          rw [hi₀1, one_mul]
          congr 1
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
          simp [h, hne]
        rw [hprod]
        exact hs t ((Finset.subset_insert i₀ s).trans ht)
      exact hf_hasProd.tprod_eq

/-- Monotonicity for `dobrushinProd`-shaped `ENNReal` products where `i₀` is isolated and all
other factors are `≥ 1`. -/
theorem ennreal_tprod_le_tprod_split {ι₁ ι₂ : Type*}
    {f : ι₁ → ENNReal} {g : ι₂ → ENNReal} (i₀ : ι₁) (j₀ : ι₂)
    (hf1 : ∀ i ≠ i₀, 1 ≤ f i) (hg1 : ∀ j ≠ j₀, 1 ≤ g j)
    (h0 : f i₀ ≤ g j₀)
    (hrest : ∀ s : Finset {i : ι₁ // i ≠ i₀}, ∃ t : Finset {j : ι₂ // j ≠ j₀},
      ∏ i ∈ s, f i.1 ≤ ∏ j ∈ t, g j.1) :
    ∏' i, f i ≤ ∏' j, g j := by
  rw [ennreal_tprod_split_isolated i₀ hf1, ennreal_tprod_split_isolated j₀ hg1]
  refine mul_le_mul' h0 ?_
  exact ennreal_tprod_le_tprod_of_one_le (fun i ↦ hf1 i.1 i.2) (fun j ↦ hg1 j.1 j.2) hrest

/-- Every finite subset product is bounded by `∏' i, f i` when all terms except `i₀` are `≥ 1` and
`i₀ ∈ s`. -/
theorem ennreal_finset_prod_le_tprod_of_mem {ι : Type*} {f : ι → ENNReal}
    (i₀ : ι) (h1 : ∀ i ≠ i₀, 1 ≤ f i) {s : Finset ι} (hi₀ : i₀ ∈ s) :
    ∏ i ∈ s, f i ≤ ∏' i, f i := by
  classical
  rw [ennreal_tprod_split_isolated i₀ h1, ← Finset.mul_prod_erase s f hi₀]
  refine mul_le_mul_right ?_ (f i₀)
  let t : Finset {i : ι // i ≠ i₀} := (s.erase i₀).subtype fun i ↦ i ≠ i₀
  have ht : ∏ i ∈ s.erase i₀, f i = ∏ j ∈ t, f j.1 := by
    rw [Finset.prod_subtype_eq_prod_filter]
    refine (Finset.prod_filter_of_ne (p := fun i ↦ i ≠ i₀) ?_).symm
    intro i hi _
    exact Finset.ne_of_mem_erase hi
  rw [ht]
  exact ennreal_finset_prod_le_tprod (fun j ↦ h1 j.1 j.2) t

/-- Every finite subset product of non-`i₀` terms is bounded by the tail infinite product when all
non-`i₀` factors are `≥ 1`. -/
theorem ennreal_finset_prod_le_tprod_subtype {ι : Type*} {f : ι → ENNReal}
    (i₀ : ι) (h1 : ∀ i ≠ i₀, 1 ≤ f i) {s : Finset ι} (hi₀ : i₀ ∉ s) :
    ∏ i ∈ s, f i ≤ ∏' j : {i : ι // i ≠ i₀}, f j.1 := by
  classical
  let t : Finset {i : ι // i ≠ i₀} := s.subtype fun i ↦ i ≠ i₀
  have ht : ∏ i ∈ s, f i = ∏ j ∈ t, f j.1 := by
    rw [Finset.prod_subtype_eq_prod_filter]
    refine (Finset.prod_filter_of_ne (p := fun i ↦ i ≠ i₀) fun i hi _ hEq ↦ hi₀ ?_).symm
    rwa [← hEq]
  rw [ht]
  exact ennreal_finset_prod_le_tprod (fun j ↦ h1 j.1 j.2) t

end ENNRealTprod

/-! ### Dobrushin--Sokal factors and criterion -/

section Criterion

variable {𝕏 : Type*}

/-- Rescaled radius parameter $\alpha(x) := \frac{r(x)}{1 - r(x)}$ associated with
$r : \mathbb{X} \to [0, 1)$. -/
noncomputable def alphaOfRadius (r : 𝕏 → ℝ) (x : 𝕏) : ℝ :=
  r x / (1 - r x)

/-- Definitional unfolding of `alphaOfRadius`. -/
lemma alphaOfRadius_def (r : 𝕏 → ℝ) (x : 𝕏) :
    alphaOfRadius r x = r x / (1 - r x) := by
  unfold alphaOfRadius
  rfl

/-- Nonnegativity of `alphaOfRadius` when $0 \le r(x) < 1$. -/
theorem alphaOfRadius_nonneg {r : 𝕏 → ℝ} {x : 𝕏} (hr0 : 0 ≤ r x) (hr1 : r x < 1) :
    0 ≤ alphaOfRadius r x := by
  rw [alphaOfRadius_def]
  exact div_nonneg hr0 (sub_pos.mpr hr1).le

/-- Algebraic identity $\alpha(x) / (1 + \alpha(x)) = r(x)$ when $r(x) < 1$. -/
theorem alphaOfRadius_div_one_add {r : 𝕏 → ℝ} {x : 𝕏} (hr1 : r x < 1) :
    alphaOfRadius r x / (1 + alphaOfRadius r x) = r x := by
  have h1 : 1 - r x ≠ 0 := (sub_pos.mpr hr1).ne'
  rw [alphaOfRadius_def]
  field_simp [h1]
  ring

/-- Fractional bound $|\zeta / (1 + \zeta)| \le \alpha(x)$ for $|\zeta| \le r(x) < 1$. -/
theorem norm_div_one_add_le_alpha {r : 𝕏 → ℝ} {x : 𝕏} {ζ : ℂ}
    (hr1 : r x < 1) (hζ : ‖ζ‖ ≤ r x) :
    ‖ζ / (1 + ζ)‖ ≤ alphaOfRadius r x := by
  have hrpos : 0 < 1 - r x := sub_pos.mpr hr1
  have hr0 : 0 ≤ r x := (norm_nonneg ζ).trans hζ
  have hden : 1 - r x ≤ ‖1 + ζ‖ := by
    have htri : (1 : ℝ) - ‖ζ‖ ≤ ‖(1 : ℂ) + ζ‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-ζ)
      simpa [sub_neg_eq_add] using this
    linarith
  rw [norm_div, alphaOfRadius_def]
  exact div_le_div₀ hr0 hζ hrpos hden

/-- Real-valued Dobrushin--Sokal factor associated with a subset `A` of auxiliary sites:
$$\max\bigl(\{\|W(X)\|\} \cup \{1 + \|W(X) - 1\|\,\alpha^S \mid \varnothing \neq S \subseteq A\}
\bigr).$$ -/
noncomputable def dobrushinFactorOn (W : Finset 𝕏 → ℂ) (α : 𝕏 → ℝ) (X A : Finset 𝕏) : ℝ := by
  classical
  exact max ‖W X‖
    ((A.powerset.filter Finset.Nonempty).fold max ‖W X‖
      fun S ↦ 1 + ‖W X - 1‖ * monomialWeight α S)

/-- Definitional unfolding of `dobrushinFactorOn`. -/
lemma dobrushinFactorOn_def (W : Finset 𝕏 → ℂ) (α : 𝕏 → ℝ) (X A : Finset 𝕏) :
    dobrushinFactorOn W α X A =
      max ‖W X‖
        ((A.powerset.filter Finset.Nonempty).fold max ‖W X‖
          fun S ↦ 1 + ‖W X - 1‖ * monomialWeight α S) := by
  unfold dobrushinFactorOn
  convert rfl

/-- Lower bound `‖W X‖ ≤ dobrushinFactorOn W α X A`. -/
theorem norm_le_dobrushinFactorOn (W : Finset 𝕏 → ℂ) (α : 𝕏 → ℝ) (X A : Finset 𝕏) :
    ‖W X‖ ≤ dobrushinFactorOn W α X A := by
  rw [dobrushinFactorOn_def]
  exact le_max_left _ _

/-- Lower bound `1 + ‖W X - 1‖ * α^S ≤ dobrushinFactorOn W α X A` for nonempty `S ⊆ A`. -/
theorem one_add_norm_sub_one_mul_le_dobrushinFactorOn (W : Finset 𝕏 → ℂ) (α : 𝕏 → ℝ)
    (X A : Finset 𝕏) {S : Finset 𝕏} (hSA : S ⊆ A) (hSne : S.Nonempty) :
    1 + ‖W X - 1‖ * monomialWeight α S ≤ dobrushinFactorOn W α X A := by
  classical
  rw [dobrushinFactorOn_def]
  refine le_trans ?_ (le_max_right _ _)
  have hmem : S ∈ A.powerset.filter Finset.Nonempty :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSA, hSne⟩
  have hfold : ∀ (s : Finset (Finset 𝕏)), S ∈ s →
      1 + ‖W X - 1‖ * monomialWeight α S ≤
        s.fold max ‖W X‖ fun T ↦ 1 + ‖W X - 1‖ * monomialWeight α T := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => exact (Finset.notMem_empty S hs).elim
    | @insert a s ha ih =>
      rw [Finset.fold_insert ha]
      rcases Finset.mem_insert.mp hs with rfl | hmem'
      · exact le_max_left _ _
      · exact (ih hmem').trans (le_max_right _ _)
  exact hfold _ hmem

/-- Lower bound `1 ≤ dobrushinFactorOn W α X A` whenever `A.Nonempty` and `α ≥ 0`. -/
theorem one_le_dobrushinFactorOn_of_nonempty (W : Finset 𝕏 → ℂ) {α : 𝕏 → ℝ}
    (hα : ∀ y, 0 ≤ α y) (X : Finset 𝕏) {A : Finset 𝕏} (hA : A.Nonempty) :
    1 ≤ dobrushinFactorOn W α X A := by
  obtain ⟨y, hy⟩ := hA
  have h1 : 1 ≤ 1 + ‖W X - 1‖ * monomialWeight α {y} := by
    refine le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) ?_)
    rw [monomialWeight_singleton]
    exact hα y
  exact h1.trans (one_add_norm_sub_one_mul_le_dobrushinFactorOn W α X A
    (Finset.singleton_subset_iff.mpr hy) (Finset.singleton_nonempty y))

/-- Upper-bound universal property for `dobrushinFactorOn`: `m ≥ dobrushinFactorOn W α X A` iff
`‖W X‖ ≤ m` and `1 + ‖W X - 1‖ * α^S ≤ m` for every nonempty `S ⊆ A`. -/
theorem dobrushinFactorOn_le_iff {W : Finset 𝕏 → ℂ} {α : 𝕏 → ℝ} {X A : Finset 𝕏} {m : ℝ} :
    dobrushinFactorOn W α X A ≤ m ↔
      ‖W X‖ ≤ m ∧ ∀ S ⊆ A, S.Nonempty → 1 + ‖W X - 1‖ * monomialWeight α S ≤ m := by
  constructor
  · intro hm
    exact ⟨(norm_le_dobrushinFactorOn W α X A).trans hm, fun S hSA hSne ↦
      (one_add_norm_sub_one_mul_le_dobrushinFactorOn W α X A hSA hSne).trans hm⟩
  · rintro ⟨hmW, hmS⟩
    classical
    rw [dobrushinFactorOn_def]
    refine max_le hmW ?_
    rw [Finset.fold_max_le]
    refine ⟨hmW, fun S hS ↦ ?_⟩
    have hmem := Finset.mem_filter.mp hS
    exact hmS S (Finset.mem_powerset.mp hmem.1) hmem.2

/-- Nonnegativity of `dobrushinFactorOn`. -/
theorem dobrushinFactorOn_nonneg (W : Finset 𝕏 → ℂ) (α : 𝕏 → ℝ) (X A : Finset 𝕏) :
    0 ≤ dobrushinFactorOn W α X A :=
  (norm_nonneg (W X)).trans (norm_le_dobrushinFactorOn W α X A)

/-- Monotonicity of `dobrushinFactorOn` in the auxiliary site set `A`. -/
theorem dobrushinFactorOn_mono (W : Finset 𝕏 → ℂ) (α : 𝕏 → ℝ) (X : Finset 𝕏)
    {A₁ A₂ : Finset 𝕏} (hA : A₁ ⊆ A₂) :
    dobrushinFactorOn W α X A₁ ≤ dobrushinFactorOn W α X A₂ := by
  rw [dobrushinFactorOn_le_iff]
  refine ⟨norm_le_dobrushinFactorOn W α X A₂, fun S hS₁ hSne ↦ ?_⟩
  exact one_add_norm_sub_one_mul_le_dobrushinFactorOn W α X A₂ (hS₁.trans hA) hSne

/-- On the empty auxiliary set, `dobrushinFactorOn W α X ∅ = ‖W X‖`. -/
@[simp]
theorem dobrushinFactorOn_empty (W : Finset 𝕏 → ℂ) (α : 𝕏 → ℝ) (X : Finset 𝕏) :
    dobrushinFactorOn W α X ∅ = ‖W X‖ := by
  refine le_antisymm ?_ (norm_le_dobrushinFactorOn W α X ∅)
  rw [dobrushinFactorOn_le_iff]
  refine ⟨le_rfl, fun S hS hSne ↦ ?_⟩
  rw [Finset.subset_empty.mp hS] at hSne
  exact False.elim (Finset.not_nonempty_empty hSne)

/-- When `W X = 1`, `dobrushinFactorOn W α X A = 1`. -/
@[simp]
theorem dobrushinFactorOn_of_eq_one {W : Finset 𝕏 → ℂ} {X : Finset 𝕏} (hW : W X = 1)
    (α : 𝕏 → ℝ) (A : Finset 𝕏) :
    dobrushinFactorOn W α X A = 1 := by
  refine le_antisymm ?_ ?_
  · rw [dobrushinFactorOn_le_iff]
    simp [hW]
  · simpa [hW] using norm_le_dobrushinFactorOn W α X A

/-- Standard Dobrushin--Sokal factor attached to site $x$ and bond $X \in \mathbf{F}(x)$:
`dobrushinFactorOn W α X (X.erase x)`. -/
noncomputable def dobrushinFactor (W : Finset 𝕏 → ℂ) (α : 𝕏 → ℝ) (x : 𝕏)
    (X : Finset 𝕏) : ℝ := by
  classical
  exact dobrushinFactorOn W α X (X.erase x)

/-- Definitional unfolding of `dobrushinFactor`. -/
lemma dobrushinFactor_def (W : Finset 𝕏 → ℂ) (α : 𝕏 → ℝ) (x : 𝕏) (X : Finset 𝕏) :
    dobrushinFactor W α x X =
      @dobrushinFactorOn 𝕏 W α X (@Finset.erase 𝕏 (Classical.decEq 𝕏) X x) := by
  unfold dobrushinFactor
  convert rfl

/-- On the singleton bond `{x}`, `dobrushinFactor W α x {x} = ‖W {x}‖`. -/
@[simp]
theorem dobrushinFactor_singleton (W : Finset 𝕏 → ℂ) (α : 𝕏 → ℝ) (x : 𝕏) :
    dobrushinFactor W α x {x} = ‖W {x}‖ := by
  classical
  rw [dobrushinFactor_def, @Finset.erase_singleton 𝕏 (Classical.decEq 𝕏) x,
    dobrushinFactorOn_empty]

/-- For every non-singleton bond $X \in \mathbf{F}(x)$ ($X \neq \{x\}$) and $\alpha \ge 0$,
`1 ≤ dobrushinFactor W α x X`. -/
theorem one_le_dobrushinFactor_of_ne_singleton (W : Finset 𝕏 → ℂ) {α : 𝕏 → ℝ}
    (hα : ∀ y, 0 ≤ α y) {x : 𝕏} {X : {S : Finset 𝕏 // x ∈ S}} (hX : X.1 ≠ {x}) :
    1 ≤ dobrushinFactor W α x X.1 := by
  classical
  rw [dobrushinFactor_def]
  have hne : (@Finset.erase 𝕏 (Classical.decEq 𝕏) X.1 x).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have := @Finset.insert_erase 𝕏 (Classical.decEq 𝕏) X.1 x X.2
    rw [hemp] at this
    exact hX this.symm
  exact one_le_dobrushinFactorOn_of_nonempty W hα X.1 hne

/-- Nonnegativity of `dobrushinFactor`. -/
theorem dobrushinFactor_nonneg (W : Finset 𝕏 → ℂ) (α : 𝕏 → ℝ) (x : 𝕏) (X : Finset 𝕏) :
    0 ≤ dobrushinFactor W α x X := by
  rw [dobrushinFactor_def]
  exact dobrushinFactorOn_nonneg W α X _

/-- Upper-bound characterization of `dobrushinFactor W α x X`. -/
theorem dobrushinFactor_le_iff {W : Finset 𝕏 → ℂ} {α : 𝕏 → ℝ} {x : 𝕏} {X : Finset 𝕏} {m : ℝ} :
    dobrushinFactor W α x X ≤ m ↔
      ‖W X‖ ≤ m ∧
        ∀ S ⊆ @Finset.erase 𝕏 (Classical.decEq 𝕏) X x, S.Nonempty →
          1 + ‖W X - 1‖ * monomialWeight α S ≤ m := by
  rw [dobrushinFactor_def]
  exact dobrushinFactorOn_le_iff

/-- `ENNReal`-valued Dobrushin--Sokal infinite product at site $x$:
$$\prod_{X \in \mathbf{F}(x)} \max\bigl(\{\|W(X)\|\} \cup \{1 + \|W(X) - 1\|\,\alpha^S \mid
\varnothing \neq S \subseteq X \setminus \{x\}\}\bigr).$$ -/
noncomputable def dobrushinProd (W : Finset 𝕏 → ℂ) (α : 𝕏 → ℝ) (x : 𝕏) : ENNReal :=
  ∏' X : {S : Finset 𝕏 // x ∈ S}, ENNReal.ofReal (dobrushinFactor W α x X.1)

/-- Definitional unfolding of `dobrushinProd`. -/
lemma dobrushinProd_def (W : Finset 𝕏 → ℂ) (α : 𝕏 → ℝ) (x : 𝕏) :
    dobrushinProd W α x =
      ∏' X : {S : Finset 𝕏 // x ∈ S}, ENNReal.ofReal (dobrushinFactor W α x X.1) := by
  unfold dobrushinProd
  rfl

/-- Multi-body Dobrushin--Sokal zero-freeness criterion:
$r : \mathbb{X} \to [0, 1)$ and for every $x \in \mathbb{X}$,
$$\|z(x)\| \prod_{X \in \mathbf{F}(x)} \max\bigl(\{\|W(X)\|\} \cup \{1 + \|W(X) - 1\|\,\alpha^S
\mid \varnothing \neq S \subseteq X \setminus \{x\}\}\bigr) \le r(x),$$
where $\alpha(x) = r(x) / (1 - r(x))$. -/
def DobrushinSokalCriterion (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ) (r : 𝕏 → ℝ) : Prop :=
  (∀ x, 0 ≤ r x ∧ r x < 1) ∧
    ∀ x, ENNReal.ofReal ‖z x‖ * dobrushinProd W (alphaOfRadius r) x ≤ ENNReal.ofReal (r x)

/-- Definitional unfolding of `DobrushinSokalCriterion`. -/
lemma dobrushinSokalCriterion_def (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ) (r : 𝕏 → ℝ) :
    DobrushinSokalCriterion z W r ↔
      (∀ x, 0 ≤ r x ∧ r x < 1) ∧
        ∀ x, ENNReal.ofReal ‖z x‖ * dobrushinProd W (alphaOfRadius r) x ≤ ENNReal.ofReal (r x) :=
  Iff.rfl

end Criterion

end Papers.arxiv_2508_12078
