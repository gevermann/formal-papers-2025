module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vincent Schinina, "On the Sumset of Sets of Size k", arXiv:2505.07679 (v2),
https://arxiv.org/abs/2505.07679v2. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2505_07679/README.md. -/

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Order.Group.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel

/-!
# Ordered Abelian Groups, `h`-Fold Sumsets, and Trivial/Nontrivial Elements

This module formalizes the foundational definitions, characterizations, ordered-group properties,
and preliminary sumset invariance and prefix-monotonicity lemmas from Sections 1, 2, and 3.1–3.2 of
Vincent Schinina, *On the Sumset of Sets of Size `k`* (`arXiv:2505.07679v2`).

## Main declarations

All public declarations live in `namespace Papers.arxiv_2505_07679`:

- Torsion-free characterization and sumset-size set `ℛ_G(h, k)`:
  - `Papers.arxiv_2505_07679.isAddTorsionFree_iff_forall_nsmul_ne_zero`
  - `Papers.arxiv_2505_07679.sumsetSizes`, `Papers.arxiv_2505_07679.sumsetSizes_def`,
    `Papers.arxiv_2505_07679.mem_sumsetSizes_iff`,
    `Papers.arxiv_2505_07679.mem_sumsetSizes_iff_finset`,
    `Papers.arxiv_2505_07679.mem_sumsetSizes_iff_set`
- `h`-fold sumset element characterizations:
  - `Papers.arxiv_2505_07679.mem_nsmul_iff_exists_tuple`,
    `Papers.arxiv_2505_07679.mem_nsmul_iff_exists_coeff_sum`,
    `Papers.arxiv_2505_07679.mem_nsmul_iff_exists_finsum_coeff`
- Trivial and nontrivial elements of `h • A` in linearly ordered abelian groups:
  - `Papers.arxiv_2505_07679.trivialSumset`, `Papers.arxiv_2505_07679.nontrivialSumset`,
    `Papers.arxiv_2505_07679.trivialSumset_def`, `Papers.arxiv_2505_07679.nontrivialSumset_def`,
    `Papers.arxiv_2505_07679.mem_nontrivialSumset_iff`,
    `Papers.arxiv_2505_07679.nontrivialSumset_subset_nsmul`,
    `Papers.arxiv_2505_07679.trivialSumset_subset_nsmul`,
    `Papers.arxiv_2505_07679.disjoint_trivialSumset_nontrivialSumset`,
    `Papers.arxiv_2505_07679.trivialSumset_union_nontrivialSumset`,
    `Papers.arxiv_2505_07679.mem_trivialSumset_iff_consecutive`,
    `Papers.arxiv_2505_07679.mem_trivialSumset_iff_orderEmbOfFin`,
    `Papers.arxiv_2505_07679.card_trivialSumset`,
    `Papers.arxiv_2505_07679.card_nsmul_eq_add_card_nontrivialSumset`
- `k`-term arithmetic progressions and sumset cardinality:
  - `Papers.arxiv_2505_07679.IsArithProg`, `Papers.arxiv_2505_07679.isArithProg_def`,
    `Papers.arxiv_2505_07679.isArithProg_iff`, `Papers.arxiv_2505_07679.IsArithProg.card_eq`,
    `Papers.arxiv_2505_07679.IsArithProg.exists_pos_step`,
    `Papers.arxiv_2505_07679.IsArithProg.card_nsmul_eq`
- Ordered additive abelian group properties:
  - `Papers.arxiv_2505_07679.add_lt_add_of_le_of_lt_ordered`,
    `Papers.arxiv_2505_07679.lt_iff_existsUnique_pos_add_eq`,
    `Papers.arxiv_2505_07679.pos_iff_neg_lt_zero`,
    `Papers.arxiv_2505_07679.nsmul_pos_of_pos`, `Papers.arxiv_2505_07679.nsmul_neg_of_neg`,
    `Papers.arxiv_2505_07679.zsmul_pos_iff_pos`,
    `Papers.arxiv_2505_07679.isAddTorsionFree_of_ordered`,
    `Papers.arxiv_2505_07679.nsmul_ne_zero_of_ordered`,
    `Papers.arxiv_2505_07679.eq_zero_of_zsmul_eq_zero`,
    `Papers.arxiv_2505_07679.le_iff_zsmul_le_of_pos`,
    `Papers.arxiv_2505_07679.lt_iff_zsmul_lt_of_pos`,
    `Papers.arxiv_2505_07679.eq_iff_zsmul_eq_of_pos`
- Sumset translation invariance and order-prefix nontrivial-element monotonicity:
  - `Papers.arxiv_2505_07679.nsmul_image_add_right`,
    `Papers.arxiv_2505_07679.card_nsmul_image_add_right`,
    `Papers.arxiv_2505_07679.ncard_nsmul_image_add_right`
  - `Papers.arxiv_2505_07679.nontrivialSumset_subset_of_forall_le`,
    `Papers.arxiv_2505_07679.nsmul_and_nontrivialSumset_subset_prefix`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2505.07679v2`, L53–L282):
- Section 1 (`main.tex` L61–L151):
  - Definition 1.7 (`\thlabel{torsion-free}`, L126–L128):
    `Papers.arxiv_2505_07679.isAddTorsionFree_iff_forall_nsmul_ne_zero`.
  - Definition 1.8 (`\thlabel{sumset}`, L130–L135):
    `Papers.arxiv_2505_07679.mem_nsmul_iff_exists_tuple`,
    `Papers.arxiv_2505_07679.mem_nsmul_iff_exists_coeff_sum`,
    `Papers.arxiv_2505_07679.mem_nsmul_iff_exists_finsum_coeff`.
  - Notation for `\mathcal{R}_G(h, k)` (L138–L140):
    `Papers.arxiv_2505_07679.sumsetSizes`, `Papers.arxiv_2505_07679.sumsetSizes_def`,
    `Papers.arxiv_2505_07679.mem_sumsetSizes_iff`,
    `Papers.arxiv_2505_07679.mem_sumsetSizes_iff_finset`,
    `Papers.arxiv_2505_07679.mem_sumsetSizes_iff_set`.
  - Definition 1.9 (`\thlabel{trivial element}`, L142–L151):
    `Papers.arxiv_2505_07679.trivialSumset`, `Papers.arxiv_2505_07679.nontrivialSumset`,
    `Papers.arxiv_2505_07679.trivialSumset_def`, `Papers.arxiv_2505_07679.nontrivialSumset_def`,
    `Papers.arxiv_2505_07679.mem_nontrivialSumset_iff`,
    `Papers.arxiv_2505_07679.nontrivialSumset_subset_nsmul`,
    `Papers.arxiv_2505_07679.trivialSumset_subset_nsmul`,
    `Papers.arxiv_2505_07679.disjoint_trivialSumset_nontrivialSumset`,
    `Papers.arxiv_2505_07679.trivialSumset_union_nontrivialSumset`,
    `Papers.arxiv_2505_07679.mem_trivialSumset_iff_consecutive`,
    `Papers.arxiv_2505_07679.mem_trivialSumset_iff_orderEmbOfFin`,
    `Papers.arxiv_2505_07679.card_trivialSumset`,
    `Papers.arxiv_2505_07679.card_nsmul_eq_add_card_nontrivialSumset`.
  - Arithmetic progressions and Nathanson's Theorem 2 (`main.tex` L53, L337, L433, L443):
    `Papers.arxiv_2505_07679.IsArithProg`, `Papers.arxiv_2505_07679.isArithProg_def`,
    `Papers.arxiv_2505_07679.isArithProg_iff`, `Papers.arxiv_2505_07679.IsArithProg.card_eq`,
    `Papers.arxiv_2505_07679.IsArithProg.exists_pos_step`,
    `Papers.arxiv_2505_07679.IsArithProg.card_nsmul_eq`.
- Section 2 (`main.tex` L159–L232):
  - Lemma 2.1 (`\thlabel{a<b and c<d implies a+c<b+d}`, L159–L166):
    `Papers.arxiv_2505_07679.add_lt_add_of_le_of_lt_ordered`.
  - Lemma 2.2 (`\thlabel{a<b iff a+c=b}`, L168–L177):
    `Papers.arxiv_2505_07679.lt_iff_existsUnique_pos_add_eq`.
  - Lemma 2.3 (`\thlabel{g>0 iff -g<0}`, L179–L186):
    `Papers.arxiv_2505_07679.pos_iff_neg_lt_zero`.
  - Lemma 2.4 (`\thlabel{0<g implies 0<hg}`, L188–L193):
    `Papers.arxiv_2505_07679.nsmul_pos_of_pos`.
  - Lemma 2.5 (`\thlabel{g<0 implies hg<0}`, L195–L200):
    `Papers.arxiv_2505_07679.nsmul_neg_of_neg`.
  - Lemma 2.6 (`\thlabel{ha>0 iff h>0}`, L202–L209):
    `Papers.arxiv_2505_07679.zsmul_pos_iff_pos`.
  - Theorem 2.7 (`\thlabel{ordered implies torsion-free}`, L211–L216):
    `Papers.arxiv_2505_07679.isAddTorsionFree_of_ordered`,
    `Papers.arxiv_2505_07679.nsmul_ne_zero_of_ordered`.
  - Corollary 2.8 (`\thlabel{hg=0 implies h=0}`, L218–L223):
    `Papers.arxiv_2505_07679.eq_zero_of_zsmul_eq_zero`.
  - Lemma 2.9 (`\thlabel{h<=i iff ha<=ia}`, L225–L232):
    `Papers.arxiv_2505_07679.le_iff_zsmul_le_of_pos`,
    `Papers.arxiv_2505_07679.lt_iff_zsmul_lt_of_pos`,
    `Papers.arxiv_2505_07679.eq_iff_zsmul_eq_of_pos`.
- Section 3 preliminaries (`main.tex` L246–L282):
  - Lemma 3.1 (`\thlabel{sumset size is translation invariant}`, L246–L267):
    `Papers.arxiv_2505_07679.nsmul_image_add_right`,
    `Papers.arxiv_2505_07679.card_nsmul_image_add_right`,
    `Papers.arxiv_2505_07679.ncard_nsmul_image_add_right`.
  - Lemma 3.2 (`\thlabel{nontrivial in hB implies nontrivial in hA}`, L269–L282):
    `Papers.arxiv_2505_07679.nontrivialSumset_subset_of_forall_le`,
    `Papers.arxiv_2505_07679.nsmul_and_nontrivialSumset_subset_prefix`.
-/

@[expose] public section

open scoped Finset Pointwise

namespace Papers.arxiv_2505_07679

private lemma nsmul_neg_eq {G : Type*} [AddCommGroup G] (n : ℕ) (x : G) :
    n • (-x) = -(n • x) := by
  induction n with
  | zero => simp
  | succ r ih =>
    rw [succ_nsmul, ih, succ_nsmul]
    abel

/-! ### Section 1: Torsion-freeness and sumset-size sets -/

/-- An additive abelian group `G` is torsion-free if and only if for every nonzero element `g : G`
and every positive natural number `h`, the scalar multiple `h • g` is nonzero. -/
theorem isAddTorsionFree_iff_forall_nsmul_ne_zero {G : Type*} [AddCommGroup G] :
    IsAddTorsionFree G ↔ ∀ g : G, g ≠ 0 → ∀ h : ℕ, 0 < h → h • g ≠ 0 := by
  refine ⟨fun _ g hg h hh ↦ (nsmul_eq_zero_iff_right hh.ne').not.mpr hg,
    fun H ↦ ⟨fun n hn a b _ hab ↦ sub_eq_zero.mp ?_⟩⟩
  by_contra hne
  exact H (a - b) hne n (Nat.pos_of_ne_zero hn) (by rw [nsmul_sub, hab, sub_self])

/-- The set of `h`-fold sumset cardinalities `(h • (A : Set G)).ncard` as `A` ranges over all
`k`-element finite subsets of an additive abelian group `G`. -/
def sumsetSizes (G : Type*) [AddCommGroup G] (h k : ℕ) : Set ℕ :=
  {m : ℕ | ∃ A : Finset G, #A = k ∧ (h • (A : Set G)).ncard = m}

/-- Definitional unfolding of `Papers.arxiv_2505_07679.sumsetSizes`. -/
theorem sumsetSizes_def (G : Type*) [AddCommGroup G] (h k : ℕ) :
    sumsetSizes G h k = {m : ℕ | ∃ A : Finset G, #A = k ∧ (h • (A : Set G)).ncard = m} :=
  rfl

section SumsetSizesAPI

variable {G : Type*} [AddCommGroup G]

/-- Membership in `sumsetSizes G h k` holds if and only if there exists a finite set
`A : Finset G` of cardinality `k` whose `h`-fold sumset has `Set.ncard` equal to `m`. -/
@[simp, grind =]
theorem mem_sumsetSizes_iff {h k m : ℕ} :
    m ∈ sumsetSizes G h k ↔ ∃ A : Finset G, #A = k ∧ (h • (A : Set G)).ncard = m :=
  Iff.rfl

/-- Over a group with decidable equality, `m ∈ sumsetSizes G h k` holds if and only if
`m = #(h • A)` for some `A : Finset G` with `#A = k`. -/
theorem mem_sumsetSizes_iff_finset [DecidableEq G] {h k m : ℕ} :
    m ∈ sumsetSizes G h k ↔ ∃ A : Finset G, #A = k ∧ #(h • A) = m := by
  simp only [mem_sumsetSizes_iff, ← Finset.coe_nsmul, Set.ncard_coe_finset]

/-- Set-level characterization of `sumsetSizes`: `m ∈ sumsetSizes G h k` holds if and only if
there exists a finite subset `A : Set G` with `A.ncard = k` and `(h • A).ncard = m`. -/
theorem mem_sumsetSizes_iff_set {h k m : ℕ} :
    m ∈ sumsetSizes G h k ↔ ∃ A : Set G, A.Finite ∧ A.ncard = k ∧ (h • A).ncard = m := by
  rw [mem_sumsetSizes_iff]
  refine ⟨fun ⟨A, hcard, hsum⟩ ↦ ⟨(A : Set G), A.finite_toSet, by simpa using hcard, hsum⟩, ?_⟩
  rintro ⟨S, hfin, hcard, hsum⟩
  exact ⟨hfin.toFinset, (Set.ncard_eq_toFinset_card S hfin).symm.trans hcard,
    by simpa [Set.Finite.coe_toFinset] using hsum⟩

end SumsetSizesAPI

/-! ### Section 1: `h`-fold sumset characterizations -/

section FinsetSumsets

open Finset

section SumsetCharacterizations

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private lemma sum_nsmul_mem_nsmul {ι : Type*} (s : Finset ι) (b : ι → ℕ) (v : ι → G)
    {A : Finset G} (hv : ∀ i ∈ s, v i ∈ A) :
    (∑ i ∈ s, b i • v i) ∈ (∑ i ∈ s, b i) • A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i₀ t hi₀ ih =>
    rw [Finset.sum_insert hi₀, Finset.sum_insert hi₀, add_nsmul]
    exact add_mem_add (nsmul_mem_nsmul (hv i₀ (mem_insert_self i₀ t)))
      (ih fun i hi ↦ hv i (mem_insert_of_mem hi))

/-- An element `x` belongs to the `h`-fold sumset `h • A` of a nonempty finite subset `A` of an
additive abelian group `G` if and only if `x` is the sum of an `h`-tuple of elements of `A`. -/
theorem mem_nsmul_iff_exists_tuple {A : Finset G} (hA : A.Nonempty) {h : ℕ} {x : G} :
    x ∈ h • A ↔ ∃ f : Fin h → G, (∀ i, f i ∈ A) ∧ ∑ i, f i = x := by
  rw [Finset.mem_nsmul]
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨fun i ↦ (g i : G), fun i ↦ (g i).2, ?_⟩, fun ⟨f, hf, hsum⟩ ↦ ?_⟩
  · simpa [List.sum_ofFn] using hg
  · let proj : G → A := fun y ↦
      if hy : y ∈ A then ⟨y, hy⟩ else ⟨hA.choose, hA.choose_spec⟩
    refine ⟨fun i ↦ proj (f i), ?_⟩
    have hproj : ∀ i, ((proj (f i) : A) : G) = f i := fun i ↦ by simp [proj, hf i]
    simpa [List.sum_ofFn, hproj] using hsum

/-- For `0 < k` and `a : Fin k → G`, an element `x` belongs to `h • Finset.univ.image a` if and
only if `x = ∑ i, b i • a i` for natural-number coefficients `b : Fin k → ℕ` summing to `h`. -/
theorem mem_nsmul_iff_exists_coeff_sum {k : ℕ} (hk : 0 < k) (a : Fin k → G) (h : ℕ) (x : G) :
    x ∈ h • Finset.univ.image a ↔ ∃ b : Fin k → ℕ, (∑ i, b i = h) ∧ ∑ i, b i • a i = x := by
  have hAne : (Finset.univ.image a).Nonempty := ⟨a ⟨0, hk⟩, mem_image_of_mem a (mem_univ _)⟩
  refine ⟨fun hx ↦ ?_, fun ⟨b, hb, hsum⟩ ↦ ?_⟩
  · obtain ⟨f, hf, rfl⟩ := (mem_nsmul_iff_exists_tuple hAne).mp hx
    have hex : ∀ r : Fin h, ∃ i : Fin k, a i = f r := fun r ↦ by
      obtain ⟨i, _, hi⟩ := mem_image.mp (hf r)
      exact ⟨i, hi⟩
    let g : Fin h → Fin k := fun r ↦ (hex r).choose
    have hg : ∀ r : Fin h, a (g r) = f r := fun r ↦ (hex r).choose_spec
    refine ⟨fun i ↦ #{r : Fin h | g r = i}, ?_, ?_⟩
    · have hcard :=
        Finset.card_eq_sum_card_fiberwise (f := g) (s := Finset.univ) (t := Finset.univ)
          (fun r _ ↦ mem_univ (g r))
      simpa using hcard.symm
    · have hfib :=
        Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := g)
          (fun r _ ↦ mem_univ (g r)) f
      have hterm : ∀ i : Fin k, (#{r : Fin h | g r = i}) • a i = ∑ r ∈ {r : Fin h | g r = i}, f r :=
        fun i ↦ by
          calc
            (#{r : Fin h | g r = i}) • a i = ∑ _r ∈ {r : Fin h | g r = i}, a i := by
              rw [Finset.sum_const]
            _ = ∑ r ∈ {r : Fin h | g r = i}, f r := by
              refine Finset.sum_congr rfl fun r hr ↦ ?_
              rw [mem_filter] at hr
              rw [← hr.2, hg]
      simpa [hterm] using hfib
  · rw [← hsum, ← hb]
    exact sum_nsmul_mem_nsmul Finset.univ b a fun i _ ↦ mem_image_of_mem a (mem_univ i)

/-- For a nonempty finite set `A : Finset G`, an element `x` belongs to `h • A` if and only if
`x = ∑ g ∈ A, b g • g` for some natural-number multiplicity function `b : G → ℕ` with
`∑ g ∈ A, b g = h`. -/
theorem mem_nsmul_iff_exists_finsum_coeff {A : Finset G} (hA : A.Nonempty) {h : ℕ} {x : G} :
    x ∈ h • A ↔ ∃ b : G → ℕ, (∑ g ∈ A, b g = h) ∧ ∑ g ∈ A, b g • g = x := by
  refine ⟨fun hx ↦ ?_, fun ⟨b, hb, hsum⟩ ↦ ?_⟩
  · obtain ⟨f, hf, rfl⟩ := (mem_nsmul_iff_exists_tuple hA).mp hx
    refine ⟨fun g ↦ #{i : Fin h | f i = g}, ?_, ?_⟩
    · have hcard :=
        Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := A)
          (fun i _ ↦ hf i)
      simpa using hcard.symm
    · have hfib :=
        Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := A) (g := f)
          (fun i _ ↦ hf i) f
      have hterm : ∀ g ∈ A, (#{i : Fin h | f i = g}) • g = ∑ i ∈ {i : Fin h | f i = g}, f i :=
        fun g _ ↦ by
          calc
            (#{i : Fin h | f i = g}) • g = ∑ _i ∈ {i : Fin h | f i = g}, g := by
              rw [Finset.sum_const]
            _ = ∑ i ∈ {i : Fin h | f i = g}, f i := by
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              rw [mem_filter] at hi
              exact hi.2.symm
      rw [Finset.sum_congr rfl hterm]
      simpa using hfib
  · rw [← hsum, ← hb]
    exact sum_nsmul_mem_nsmul A b id fun g hg ↦ hg

end SumsetCharacterizations

/-! ### Section 1: Trivial and nontrivial elements of `h • A` -/

section TrivialAndNontrivial

variable {G : Type*} [AddCommGroup G] [LinearOrder G]

/-- The set of trivial elements of the `h`-fold sumset `h • A` of a finite subset `A` of a linearly
ordered additive abelian group `G`: `{0}` when `h = 0`, and when `h ≥ 1`, all multiples `h • a` for
`a ∈ A` together with `(h - i) • a + i • b` (`0 < i < h`) for consecutive elements `a < b` of
`A`. -/
def trivialSumset (h : ℕ) (A : Finset G) : Finset G :=
  if h = 0 then {0}
  else
    A.image (h • ·) ∪
      (A ×ˢ A).biUnion fun p ↦
        if p.1 < p.2 ∧ ∀ z ∈ A, ¬ (p.1 < z ∧ z < p.2) then
          (Finset.Ioo 0 h).image fun i ↦ (h - i) • p.1 + i • p.2
        else ∅

/-- The set of nontrivial elements of `h • A`, defined as `h • A \ trivialSumset h A`. -/
def nontrivialSumset (h : ℕ) (A : Finset G) : Finset G :=
  h • A \ trivialSumset h A

/-- Definitional unfolding of `Papers.arxiv_2505_07679.trivialSumset`. -/
theorem trivialSumset_def (h : ℕ) (A : Finset G) :
    trivialSumset h A =
      if h = 0 then {0}
      else
        A.image (h • ·) ∪
          (A ×ˢ A).biUnion fun p ↦
            if p.1 < p.2 ∧ ∀ z ∈ A, ¬ (p.1 < z ∧ z < p.2) then
              (Finset.Ioo 0 h).image fun i ↦ (h - i) • p.1 + i • p.2
            else ∅ :=
  rfl

/-- Definitional unfolding of `Papers.arxiv_2505_07679.nontrivialSumset`. -/
theorem nontrivialSumset_def (h : ℕ) (A : Finset G) :
    nontrivialSumset h A = h • A \ trivialSumset h A :=
  rfl

/-- An element `x` belongs to `nontrivialSumset h A` if and only if `x ∈ h • A` and
`x ∉ trivialSumset h A`. -/
@[simp, grind =]
theorem mem_nontrivialSumset_iff {h : ℕ} {A : Finset G} {x : G} :
    x ∈ nontrivialSumset h A ↔ x ∈ h • A ∧ x ∉ trivialSumset h A :=
  mem_sdiff

/-- Every nontrivial element of `h • A` belongs to `h • A`. -/
theorem nontrivialSumset_subset_nsmul {h : ℕ} {A : Finset G} :
    nontrivialSumset h A ⊆ h • A :=
  sdiff_subset

/-- Every trivial element of `h • A` belongs to `h • A`. -/
theorem trivialSumset_subset_nsmul {h : ℕ} {A : Finset G} :
    trivialSumset h A ⊆ h • A := by
  intro x hx
  rw [trivialSumset_def] at hx
  split_ifs at hx with hh
  · subst hh
    simpa [singleton_zero] using hx
  · rw [mem_union] at hx
    rcases hx with hx | hx
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      exact nsmul_mem_nsmul ha
    · obtain ⟨⟨a, b⟩, hab, hx⟩ := mem_biUnion.mp hx
      obtain ⟨ha, hb⟩ := mem_product.mp hab
      split_ifs at hx with hconsec
      · obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
        rw [mem_Ioo] at hi
        have hmem : (h - i) • a + i • b ∈ (h - i) • A + i • A :=
          add_mem_add (nsmul_mem_nsmul ha) (nsmul_mem_nsmul hb)
        rwa [← add_nsmul, Nat.sub_add_cancel hi.2.le] at hmem
      · simp at hx

/-- The trivial and nontrivial parts of `h • A` are disjoint. -/
theorem disjoint_trivialSumset_nontrivialSumset {h : ℕ} {A : Finset G} :
    Disjoint (trivialSumset h A) (nontrivialSumset h A) :=
  disjoint_sdiff

/-- The union of the trivial and nontrivial parts of `h • A` equals `h • A`. -/
theorem trivialSumset_union_nontrivialSumset {h : ℕ} {A : Finset G} :
    trivialSumset h A ∪ nontrivialSumset h A = h • A :=
  union_sdiff_of_subset trivialSumset_subset_nsmul

/-- For `1 ≤ h`, an element `x` belongs to `trivialSumset h A` if and only if either `x = h • a`
for some `a ∈ A` or `x = (h - i) • a + i • b` with `0 < i < h` for consecutive elements `a < b` of
`A`. -/
theorem mem_trivialSumset_iff_consecutive {h : ℕ} (hh : 1 ≤ h) {A : Finset G} {x : G} :
    x ∈ trivialSumset h A ↔
      (∃ a ∈ A, x = h • a) ∨
        ∃ a ∈ A, ∃ b ∈ A,
          (a < b ∧ ∀ z ∈ A, ¬ (a < z ∧ z < b)) ∧
            ∃ i ∈ Finset.Ioo 0 h, x = (h - i) • a + i • b := by
  have hne : h ≠ 0 := by omega
  simp only [trivialSumset_def, hne, ↓reduceIte, mem_union, mem_image, mem_biUnion]
  constructor
  · rintro (⟨a, ha, rfl⟩ | ⟨⟨a, b⟩, hab, hx⟩)
    · exact Or.inl ⟨a, ha, rfl⟩
    · obtain ⟨ha, hb⟩ := mem_product.mp hab
      split_ifs at hx with hconsec
      · obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
        exact Or.inr ⟨a, ha, b, hb, hconsec, i, hi, rfl⟩
      · simp at hx
  · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, hconsec, i, hi, rfl⟩)
    · exact Or.inl ⟨a, ha, rfl⟩
    · refine Or.inr ⟨(a, b), mem_product.mpr ⟨ha, hb⟩, ?_⟩
      split_ifs with hc
      · exact mem_image.mpr ⟨i, hi, rfl⟩
      · exact (hc hconsec).elim

end TrivialAndNontrivial

section ConsecutiveOrderEmb

private lemma consecutive_iff_orderEmbOfFin {G : Type*} [LinearOrder G] {A : Finset G} {a b : G}
    (ha : a ∈ A) (hb : b ∈ A) :
    (a < b ∧ ∀ z ∈ A, ¬ (a < z ∧ z < b)) ↔
      ∃ (j : ℕ) (hj : j + 1 < #A),
        a = A.orderEmbOfFin rfl ⟨j, by omega⟩ ∧ b = A.orderEmbOfFin rfl ⟨j + 1, hj⟩ := by
  let f := A.orderEmbOfFin rfl
  have hrange : Set.range f = (A : Set G) := Finset.range_orderEmbOfFin A rfl
  obtain ⟨r₁, rfl⟩ : ∃ r₁, f r₁ = a := by rwa [← Set.mem_range, hrange, Finset.mem_coe]
  obtain ⟨r₂, rfl⟩ : ∃ r₂, f r₂ = b := by rwa [← Set.mem_range, hrange, Finset.mem_coe]
  constructor
  · rintro ⟨hlt, hno⟩
    have hrlt : r₁.1 < r₂.1 := f.lt_iff_lt.mp hlt
    have hrsucc : r₂.1 = r₁.1 + 1 := by
      by_contra hne
      have hmid : r₁.1 + 1 < r₂.1 := by omega
      let mid : Fin #A := ⟨r₁.1 + 1, by omega⟩
      have hmid_mem : f mid ∈ A := Finset.orderEmbOfFin_mem A rfl mid
      have hlt_mid : r₁ < mid := Fin.lt_def.mpr (Nat.lt_succ_self r₁.1)
      exact hno (f mid) hmid_mem ⟨f.strictMono hlt_mid, f.strictMono hmid⟩
    refine ⟨r₁.1, by omega, rfl, ?_⟩
    exact congrArg f (Fin.ext hrsucc)
  · rintro ⟨j, hj, heq1, heq2⟩
    have hr1 : r₁ = ⟨j, by omega⟩ := f.injective heq1
    have hr2 : r₂ = ⟨j + 1, hj⟩ := f.injective heq2
    subst hr1 hr2
    refine ⟨f.strictMono (Fin.lt_def.mpr (Nat.lt_succ_self j)), fun z hz ⟨hz1, hz2⟩ ↦ ?_⟩
    obtain ⟨r, rfl⟩ : ∃ r, f r = z := by rwa [← Set.mem_range, hrange, Finset.mem_coe]
    have h1 : j < r.1 := f.lt_iff_lt.mp hz1
    have h2 : r.1 < j + 1 := f.lt_iff_lt.mp hz2
    omega

end ConsecutiveOrderEmb

section TrivialSumsetMap

variable {G : Type*} [AddCommGroup G] [LinearOrder G]

private def trivialSumsetMap (h : ℕ) (A : Finset G) (hA : A.Nonempty)
    (m : Fin (h * (#A - 1) + 1)) : G :=
  if hm : m.1 < h * (#A - 1) then
    let j := m.1 / h
    let i := m.1 % h
    have hh : 0 < h := by
      by_contra h0
      simp [Nat.eq_zero_of_not_pos h0] at hm
    have hj : j + 1 < #A := by
      have hjlt : j < #A - 1 := by
        rw [Nat.div_lt_iff_lt_mul hh]
        simpa [Nat.mul_comm] using hm
      have hpos : 0 < #A := Finset.card_pos.mpr hA
      omega
    (h - i) • A.orderEmbOfFin rfl ⟨j, by omega⟩ +
      i • A.orderEmbOfFin rfl ⟨j + 1, hj⟩
  else
    have hpos : 0 < #A := Finset.card_pos.mpr hA
    h • A.orderEmbOfFin rfl ⟨#A - 1, by omega⟩

private lemma trivialSumset_eq_image_trivialSumsetMap {h : ℕ} {A : Finset G} (hA : A.Nonempty) :
    trivialSumset h A = Finset.univ.image (trivialSumsetMap h A hA) := by
  have hposA : 0 < #A := Finset.card_pos.mpr hA
  let f := A.orderEmbOfFin rfl
  have hrange : Set.range f = (A : Set G) := Finset.range_orderEmbOfFin A rfl
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · ext x
    simp [trivialSumset_def, trivialSumsetMap, eq_comm]
  · ext x
    rw [mem_trivialSumset_iff_consecutive hh, mem_image]
    constructor
    · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, hconsec, i, hi, rfl⟩)
      · obtain ⟨r, rfl⟩ : ∃ r, f r = a := by rwa [← Set.mem_range, hrange, Finset.mem_coe]
        rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt r.2) with hr | hr
        · have hm : r.1 * h < h * (#A - 1) := by
            simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_right hr hh
          refine ⟨⟨r.1 * h, by omega⟩, mem_univ _, ?_⟩
          have hdiv : r.1 * h / h = r.1 := Nat.mul_div_cancel r.1 hh
          have hmod : r.1 * h % h = 0 := Nat.mul_mod_left r.1 h
          simp [trivialSumsetMap, hm, hdiv, hmod, f]
        · refine ⟨⟨h * (#A - 1), by omega⟩, mem_univ _, ?_⟩
          have hfin : (⟨#A - 1, by omega⟩ : Fin #A) = r := Fin.ext hr.symm
          simp [trivialSumsetMap, f, hfin]
      · obtain ⟨j, hj, rfl, rfl⟩ := (consecutive_iff_orderEmbOfFin ha hb).mp hconsec
        rw [mem_Ioo] at hi
        have hm : j * h + i < h * (#A - 1) := by
          have hjle : j + 1 ≤ #A - 1 := by omega
          calc
            j * h + i < j * h + h := by omega
            _ = (j + 1) * h := (Nat.succ_mul j h).symm
            _ ≤ (#A - 1) * h := Nat.mul_le_mul_right h hjle
            _ = h * (#A - 1) := Nat.mul_comm _ _
        refine ⟨⟨j * h + i, by omega⟩, mem_univ _, ?_⟩
        have hdiv : (j * h + i) / h = j := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hh, Nat.div_eq_of_lt hi.2, zero_add]
        have hmod : (j * h + i) % h = i := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi.2]
        simp [trivialSumsetMap, hm, hdiv, hmod]
    · rintro ⟨m, _, rfl⟩
      dsimp only [trivialSumsetMap]
      split_ifs with hm
      · set j := m.1 / h
        set i := m.1 % h
        have hi_lt : i < h := Nat.mod_lt m.1 hh
        have hj_lt : j < #A - 1 := by
          rw [Nat.div_lt_iff_lt_mul hh]
          simpa [Nat.mul_comm] using hm
        have hj1 : j + 1 < #A := by omega
        rcases Nat.eq_zero_or_pos i with hi0 | hipos
        · refine Or.inl ⟨f ⟨j, by omega⟩, Finset.orderEmbOfFin_mem A rfl _, ?_⟩
          simp [j, i, hi0, f]
        · refine Or.inr ⟨f ⟨j, by omega⟩, Finset.orderEmbOfFin_mem A rfl _,
            f ⟨j + 1, hj1⟩, Finset.orderEmbOfFin_mem A rfl _, ?_, i,
            mem_Ioo.mpr ⟨hipos, hi_lt⟩, rfl⟩
          exact (consecutive_iff_orderEmbOfFin (Finset.orderEmbOfFin_mem A rfl _)
            (Finset.orderEmbOfFin_mem A rfl _)).mpr ⟨j, hj1, rfl, rfl⟩
      · exact Or.inl ⟨f ⟨#A - 1, by omega⟩, Finset.orderEmbOfFin_mem A rfl _, rfl⟩

end TrivialSumsetMap

section OrderedTrivial

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

private lemma trivialSumsetMap_strictMono {h : ℕ} {A : Finset G} (hA : A.Nonempty) :
    StrictMono (trivialSumsetMap h A hA) := by
  suffices hstep : ∀ m : ℕ, (hm : m + 1 < h * (#A - 1) + 1) →
      trivialSumsetMap h A hA ⟨m, by omega⟩ < trivialSumsetMap h A hA ⟨m + 1, hm⟩ by
    intro u v huv
    obtain ⟨d, hdpos, hveq⟩ : ∃ d, 0 < d ∧ v.1 = u.1 + d := ⟨v.1 - u.1, by omega, by omega⟩
    have hnat : ∀ d : ℕ, 0 < d → (hud : u.1 + d < h * (#A - 1) + 1) →
        trivialSumsetMap h A hA u < trivialSumsetMap h A hA ⟨u.1 + d, hud⟩ := by
      intro d hd hud
      induction d with
      | zero => omega
      | succ d ih =>
        rcases eq_or_lt_of_le (Nat.zero_le d) with rfl | hd'
        · simpa using hstep u.1 hud
        · exact (ih hd' (by omega)).trans (hstep (u.1 + d) hud)
    have hvfin : v = ⟨u.1 + d, by omega⟩ := Fin.ext hveq
    rw [hvfin]
    exact hnat d hdpos (by omega)
  intro m hm
  have hm_lt : m < h * (#A - 1) := by omega
  have hh : 0 < h := by
    by_contra h0
    simp [Nat.eq_zero_of_not_pos h0] at hm_lt
  have hposA : 0 < #A := Finset.card_pos.mpr hA
  set j := m / h
  set i := m % h
  have hmod : i < h := Nat.mod_lt m hh
  have hdiv_lt : j < #A - 1 := by
    rw [Nat.div_lt_iff_lt_mul hh]
    simpa [Nat.mul_comm] using hm_lt
  have hj1 : j + 1 < #A := by omega
  have hm_eq : j * h + i = m := Nat.div_add_mod' m h
  let f := A.orderEmbOfFin rfl
  have hfj : f ⟨j, by omega⟩ < f ⟨j + 1, hj1⟩ := f.strictMono (by simp)
  have hlhs : trivialSumsetMap h A hA ⟨m, by omega⟩ =
      (h - i) • f ⟨j, by omega⟩ + i • f ⟨j + 1, hj1⟩ := by
    simp [trivialSumsetMap, hm_lt, j, i, f]
  rw [hlhs]
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hmod) with hi1 | hi1
  · have hm1_lt : m + 1 < h * (#A - 1) := by
      calc
        m + 1 = j * h + (i + 1) := by omega
        _ < j * h + h := by omega
        _ = (j + 1) * h := (Nat.succ_mul j h).symm
        _ ≤ (#A - 1) * h := Nat.mul_le_mul_right h hdiv_lt
        _ = h * (#A - 1) := Nat.mul_comm _ _
    have hdiv1 : (m + 1) / h = j := by
      have h1 : m + 1 = i + 1 + j * h := by omega
      rw [h1, Nat.add_mul_div_right _ _ hh, Nat.div_eq_of_lt hi1, zero_add]
    have hmod1 : (m + 1) % h = i + 1 := by
      have h1 : m + 1 = i + 1 + j * h := by omega
      rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi1]
    have hrhs : trivialSumsetMap h A hA ⟨m + 1, hm⟩ =
        (h - (i + 1)) • f ⟨j, by omega⟩ + (i + 1) • f ⟨j + 1, hj1⟩ := by
      simp [trivialSumsetMap, hm1_lt, hdiv1, hmod1, f]
    rw [hrhs]
    have hsub : h - i = h - (i + 1) + 1 := by omega
    rw [hsub, succ_nsmul, succ_nsmul]
    have h1 : (h - (i + 1)) • f ⟨j, by omega⟩ + f ⟨j, by omega⟩ + i • f ⟨j + 1, hj1⟩ =
        ((h - (i + 1)) • f ⟨j, by omega⟩ + i • f ⟨j + 1, hj1⟩) + f ⟨j, by omega⟩ := by abel
    have h2 : (h - (i + 1)) • f ⟨j, by omega⟩ + (i • f ⟨j + 1, hj1⟩ + f ⟨j + 1, hj1⟩) =
        ((h - (i + 1)) • f ⟨j, by omega⟩ + i • f ⟨j + 1, hj1⟩) + f ⟨j + 1, hj1⟩ := by abel
    rw [h1, h2]
    exact add_lt_add_right hfj _
  · have hm1_eq : m + 1 = (j + 1) * h := by
      calc
        m + 1 = j * h + (i + 1) := by omega
        _ = j * h + h := by omega
        _ = (j + 1) * h := (Nat.succ_mul j h).symm
    have hrhs : trivialSumsetMap h A hA ⟨m + 1, hm⟩ = h • f ⟨j + 1, hj1⟩ := by
      by_cases hm1_lt : m + 1 < h * (#A - 1)
      · have hdiv1 : (m + 1) / h = j + 1 := by
          rw [hm1_eq, Nat.mul_div_cancel _ hh]
        have hmod1 : (m + 1) % h = 0 := by
          rw [hm1_eq, Nat.mul_mod_left]
        simp [trivialSumsetMap, hm1_lt, hdiv1, hmod1, f]
      · have hj_end : j + 1 = #A - 1 := by
          have hle : (j + 1) * h ≤ (#A - 1) * h := Nat.mul_le_mul_right h hdiv_lt
          have hge : (#A - 1) * h ≤ (j + 1) * h := by
            rw [Nat.mul_comm, ← hm1_eq]
            omega
          have heq_mul : (j + 1) * h = (#A - 1) * h := le_antisymm hle hge
          exact Nat.eq_of_mul_eq_mul_right hh heq_mul
        have hfin_eq : (⟨#A - 1, by omega⟩ : Fin #A) = ⟨j + 1, hj1⟩ := Fin.ext hj_end.symm
        simp [trivialSumsetMap, hm1_lt, f, hfin_eq]
    rw [hrhs]
    have hsub1 : h - i = 1 := by omega
    have hhi : i + 1 = h := hi1
    conv_rhs => rw [← hhi, succ_nsmul']
    rw [hsub1, one_nsmul]
    exact add_lt_add_left hfj _

/-- For `1 ≤ h` and `2 ≤ #A` in an ordered additive abelian group, an element `x` belongs to
`trivialSumset h A` if and only if `x = (h - i) • a_j + i • a_{j+1}` for some `j` with
`j + 1 < #A` and `0 ≤ i ≤ h`, where `a = A.orderEmbOfFin rfl`. -/
theorem mem_trivialSumset_iff_orderEmbOfFin {h : ℕ} (hh : 1 ≤ h) {A : Finset G} (hA : 2 ≤ #A)
    {x : G} :
    x ∈ trivialSumset h A ↔
      ∃ (j : ℕ) (hj : j + 1 < #A) (i : ℕ),
        i ≤ h ∧
          x = (h - i) • A.orderEmbOfFin rfl ⟨j, by omega⟩ +
            i • A.orderEmbOfFin rfl ⟨j + 1, by omega⟩ := by
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  let emb : Fin (h * (#A - 1) + 1) ↪o G :=
    OrderEmbedding.ofStrictMono (trivialSumsetMap h A hAne) (trivialSumsetMap_strictMono hAne)
  have heq : trivialSumset h A = Finset.univ.image emb :=
    trivialSumset_eq_image_trivialSumsetMap hAne
  constructor
  · rw [heq, mem_image]
    rintro ⟨m, _, rfl⟩
    change ∃ (j : ℕ) (hj : j + 1 < #A) (i : ℕ), i ≤ h ∧
      trivialSumsetMap h A hAne m = _
    dsimp only [trivialSumsetMap]
    split_ifs with hm
    · set j := m.1 / h
      set i := m.1 % h
      have hj_lt : j < #A - 1 := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        simpa [Nat.mul_comm] using hm
      exact ⟨j, by omega, i, (Nat.mod_lt m.1 (by omega)).le, rfl⟩
    · refine ⟨#A - 2, by omega, h, le_rfl, ?_⟩
      have hfin : (⟨#A - 2 + 1, by omega⟩ : Fin #A) = ⟨#A - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      simp [hfin]
  · rintro ⟨j, hj, i, hi, rfl⟩
    let f := A.orderEmbOfFin rfl
    rcases Nat.eq_zero_or_pos i with hi0 | hipos
    · rw [hi0]
      refine (mem_trivialSumset_iff_consecutive hh).mpr
        (Or.inl ⟨f ⟨j, by omega⟩, Finset.orderEmbOfFin_mem A rfl _, ?_⟩)
      simp [f]
    · rcases lt_or_eq_of_le hi with hilt | hi_eq
      · refine (mem_trivialSumset_iff_consecutive hh).mpr
          (Or.inr ⟨f ⟨j, by omega⟩, Finset.orderEmbOfFin_mem A rfl _,
            f ⟨j + 1, hj⟩, Finset.orderEmbOfFin_mem A rfl _,
            (consecutive_iff_orderEmbOfFin (Finset.orderEmbOfFin_mem A rfl _)
              (Finset.orderEmbOfFin_mem A rfl _)).mpr ⟨j, hj, rfl, rfl⟩,
            i, mem_Ioo.mpr ⟨hipos, hilt⟩, rfl⟩)
      · rw [hi_eq]
        refine (mem_trivialSumset_iff_consecutive hh).mpr
          (Or.inl ⟨f ⟨j + 1, hj⟩, Finset.orderEmbOfFin_mem A rfl _, ?_⟩)
        simp [f]

/-- For every nonempty finite subset `A` of an ordered additive abelian group `G` and every
`h : ℕ`, the set `trivialSumset h A` has cardinality `h * #A - h + 1`. -/
theorem card_trivialSumset {h : ℕ} {A : Finset G} (hA : A.Nonempty) :
    #(trivialSumset h A) = h * #A - h + 1 := by
  rw [trivialSumset_eq_image_trivialSumsetMap hA,
    card_image_of_injective _ (trivialSumsetMap_strictMono hA).injective,
    card_univ, Fintype.card_fin, Nat.mul_sub_one]

/-- For every nonempty finite subset `A` of an ordered additive abelian group `G` and every
`h : ℕ`, `#(h • A) = (h * #A - h + 1) + #(nontrivialSumset h A)`. -/
theorem card_nsmul_eq_add_card_nontrivialSumset {h : ℕ} {A : Finset G} (hA : A.Nonempty) :
    #(h • A) = (h * #A - h + 1) + #(nontrivialSumset h A) := by
  rw [← trivialSumset_union_nontrivialSumset,
    card_union_of_disjoint disjoint_trivialSumset_nontrivialSumset, card_trivialSumset hA]

end OrderedTrivial

/-! ### Section 1: `k`-term arithmetic progressions -/

section ArithmeticProgressions

/-- A finite subset `A` of an additive abelian group `G` is a `k`-term arithmetic progression if
`#A = k` and `A` consists of the elements `a₀ + i • d` for `0 ≤ i < k`. -/
def IsArithProg {G : Type*} [AddCommGroup G] (k : ℕ) (A : Finset G) : Prop :=
  #A = k ∧ ∃ a₀ d : G, (A : Set G) = (fun i : ℕ ↦ a₀ + i • d) '' Set.Iio k

/-- Equivalence characterization of `Papers.arxiv_2505_07679.IsArithProg` via `Finset.range`. -/
@[simp, grind =]
theorem isArithProg_iff {G : Type*} [AddCommGroup G] [DecidableEq G] {k : ℕ} {A : Finset G} :
    IsArithProg k A ↔ #A = k ∧ ∃ a₀ d : G, A = (Finset.range k).image fun i ↦ a₀ + i • d := by
  simp only [IsArithProg, ← Finset.coe_inj, Finset.coe_image, Finset.coe_range]

/-- Propositional equality unfolding `Papers.arxiv_2505_07679.IsArithProg` via `Finset.range`. -/
theorem isArithProg_def {G : Type*} [AddCommGroup G] [DecidableEq G] (k : ℕ) (A : Finset G) :
    IsArithProg k A = (#A = k ∧ ∃ a₀ d : G, A = (Finset.range k).image fun i ↦ a₀ + i • d) :=
  propext isArithProg_iff

/-- A `k`-term arithmetic progression `A` has cardinality `k`. -/
theorem IsArithProg.card_eq {G : Type*} [AddCommGroup G] {k : ℕ} {A : Finset G}
    (hA : IsArithProg k A) : #A = k :=
  hA.1

private lemma step_ne_zero_of_card_ge_two {G : Type*} [AddCommGroup G] [DecidableEq G] {k : ℕ}
    (hk : 2 ≤ k) {A : Finset G} (hcard : #A = k) {a₀ d : G}
    (hAeq : A = (Finset.range k).image fun i ↦ a₀ + i • d) : d ≠ 0 := by
  rintro rfl
  have hsub : ((Finset.range k).image fun i : ℕ ↦ a₀ + i • (0 : G)) ⊆ {a₀} := by
    rintro x hx; obtain ⟨i, _, rfl⟩ := mem_image.mp hx; simp
  have hle : #A ≤ 1 := hAeq ▸ (card_le_card hsub).trans (by simp)
  omega

/-- Every `k`-term arithmetic progression with `2 ≤ k` in an ordered additive abelian group can be
written with a strictly positive common difference `0 < d`. -/
theorem IsArithProg.exists_pos_step {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] {k : ℕ} (hk : 2 ≤ k) {A : Finset G} (hA : IsArithProg k A) :
    ∃ a₀ d : G, 0 < d ∧ A = (Finset.range k).image fun i ↦ a₀ + i • d := by
  obtain ⟨hcard, a₀, d, hAeq⟩ := isArithProg_iff.mp hA
  have hd_ne : d ≠ 0 := step_ne_zero_of_card_ge_two hk hcard hAeq
  rcases lt_trichotomy 0 d with hd | rfl | hd
  · exact ⟨a₀, d, hd, hAeq⟩
  · exact (hd_ne rfl).elim
  · refine ⟨a₀ + (k - 1) • d, -d, neg_pos.mpr hd, ?_⟩
    rw [hAeq]; ext x; simp only [mem_image, mem_range]
    refine ⟨fun ⟨j, hj, hx⟩ ↦ ⟨k - 1 - j, by omega, ?_⟩,
      fun ⟨i, hi, hx⟩ ↦ ⟨k - 1 - i, by omega, ?_⟩⟩
    · subst hx; set m := k - 1 - j
      have hkm : k - 1 = m + j := by omega
      rw [hkm, add_nsmul, nsmul_neg_eq]; abel
    · subst hx; set m := k - 1 - i
      have hkm : k - 1 = i + m := by omega
      rw [hkm, add_nsmul, nsmul_neg_eq]; abel

private lemma nsmul_image_arithProg {G : Type*} [AddCommGroup G] [DecidableEq G] {h k : ℕ}
    (hh : 1 ≤ h) (hk : 1 ≤ k) (a₀ d : G) :
    h • ((Finset.range k).image fun i ↦ a₀ + i • d) =
      (Finset.range (h * (k - 1) + 1)).image fun m ↦ h • a₀ + m • d := by
  induction h, hh using Nat.le_induction with
  | base =>
    have hk_eq : 1 * (k - 1) + 1 = k := by omega
    rw [one_nsmul, hk_eq, one_nsmul]
  | succ n _ ih =>
    rw [succ_nsmul, ih]; ext x; simp only [mem_add, mem_image, mem_range]
    constructor
    · rintro ⟨_, ⟨m, hm, rfl⟩, _, ⟨i, hi, rfl⟩, rfl⟩
      refine ⟨m + i, ?_, by rw [succ_nsmul, add_nsmul]; abel⟩
      calc
        m + i ≤ n * (k - 1) + (k - 1) := by omega
        _ = (n + 1) * (k - 1) := (Nat.succ_mul n (k - 1)).symm
        _ < (n + 1) * (k - 1) + 1 := Nat.lt_succ_self _
    · rintro ⟨r, hr, rfl⟩
      have hr_le : r ≤ n * (k - 1) + (k - 1) := by
        have hmul : (n + 1) * (k - 1) = n * (k - 1) + (k - 1) := Nat.succ_mul n (k - 1); omega
      let m := min r (n * (k - 1))
      let i := r - m
      have hm_lt : m < n * (k - 1) + 1 := Nat.lt_succ_of_le (min_le_right _ _)
      have hi_lt : i < k := by
        rcases le_total r (n * (k - 1)) with hle | hge
        · have hi0 : i = 0 := by simp [i, m, min_eq_left hle]
          omega
        · have hm_eq : m = n * (k - 1) := min_eq_right hge; omega
      have hmi : m + i = r := Nat.add_sub_of_le (min_le_left _ _)
      refine ⟨n • a₀ + m • d, ⟨m, hm_lt, rfl⟩, a₀ + i • d, ⟨i, hi_lt, rfl⟩, ?_⟩
      rw [← hmi, succ_nsmul, add_nsmul]; abel

/-- For `1 ≤ h`, `1 ≤ k`, and any `k`-term arithmetic progression `A` in a torsion-free additive
abelian group `G`, the `h`-fold sumset `h • A` has cardinality `h * k - h + 1`. -/
theorem IsArithProg.card_nsmul_eq {G : Type*} [AddCommGroup G] [DecidableEq G]
    [IsAddTorsionFree G] {h k : ℕ} (hh : 1 ≤ h) (hk : 1 ≤ k) {A : Finset G}
    (hA : IsArithProg k A) :
    #(h • A) = h * k - h + 1 := by
  obtain ⟨hcard, a₀, d, hAeq⟩ := isArithProg_iff.mp hA
  rw [hAeq, nsmul_image_arithProg hh hk a₀ d]
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp
  · have hd_ne : d ≠ 0 := step_ne_zero_of_card_ge_two hk2 hcard hAeq
    have hinj : Function.Injective (fun m : ℕ ↦ h • a₀ + m • d) :=
      (add_right_injective (h • a₀)).comp (IsAddTorsionFree.nsmul_left_injective hd_ne)
    rw [card_image_of_injective _ hinj, card_range, Nat.mul_sub_one]

end ArithmeticProgressions

end FinsetSumsets

/-! ### Section 2: Theorems about ordered additive abelian groups -/

section OrderedGroupProperties

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- In an ordered additive abelian group, `a ≤ b` and `c < d` imply `a + c < b + d`. -/
theorem add_lt_add_of_le_of_lt_ordered {a b c d : G} (hab : a ≤ b) (hcd : c < d) :
    a + c < b + d :=
  add_lt_add_of_le_of_lt hab hcd

/-- In an ordered additive abelian group, `a < b` holds if and only if there exists a unique
strictly positive element `c` such that `a + c = b`. -/
theorem lt_iff_existsUnique_pos_add_eq {a b : G} :
    a < b ↔ ∃! c : G, 0 < c ∧ a + c = b := by
  constructor
  · intro hab
    refine ⟨-a + b, ⟨?_, add_neg_cancel_left a b⟩, ?_⟩
    · simpa using add_lt_add_left hab (-a)
    · rintro c ⟨_, h_eq⟩
      rw [← h_eq, neg_add_cancel_left]
  · rintro ⟨c, ⟨hc, rfl⟩, _⟩
    exact lt_add_of_pos_right a hc

/-- In an ordered additive abelian group, `0 < g` holds if and only if `-g < 0`. -/
theorem pos_iff_neg_lt_zero {g : G} : 0 < g ↔ -g < 0 :=
  neg_lt_zero.symm

/-- In an ordered additive abelian group, if `0 < g` and `0 < h` (`h : ℕ`), then `0 < h • g`. -/
theorem nsmul_pos_of_pos {g : G} (hg : 0 < g) {h : ℕ} (hh : 0 < h) : 0 < h • g :=
  nsmul_pos hg hh.ne'

/-- In an ordered additive abelian group, if `g < 0` and `0 < h` (`h : ℕ`), then `h • g < 0`. -/
theorem nsmul_neg_of_neg {g : G} (hg : g < 0) {h : ℕ} (hh : 0 < h) : h • g < 0 := by
  have hpos : 0 < h • (-g) := nsmul_pos_of_pos (neg_pos.mpr hg) hh
  rwa [nsmul_neg_eq, neg_pos] at hpos

/-- In an ordered additive abelian group, for `0 < a` and `h : ℤ`, `0 < h • a` holds if and only
if `0 < h`. -/
theorem zsmul_pos_iff_pos {a : G} (ha : 0 < a) {h : ℤ} : 0 < h • a ↔ 0 < h := by
  simpa using zsmul_lt_zsmul_iff_left ha (m := 0) (n := h)

/-- In an ordered additive abelian group, if `g ≠ 0` and `0 < h` (`h : ℕ`), then `h • g ≠ 0`. -/
theorem nsmul_ne_zero_of_ordered {g : G} (hg : g ≠ 0) {h : ℕ} (hh : 0 < h) : h • g ≠ 0 := by
  rcases lt_trichotomy g 0 with hlt | rfl | hgt
  · exact (nsmul_neg_of_neg hlt hh).ne
  · exact (hg rfl).elim
  · exact (nsmul_pos_of_pos hgt hh).ne'

variable (G) in
/-- Every ordered additive abelian group is torsion-free. -/
theorem isAddTorsionFree_of_ordered : IsAddTorsionFree G :=
  isAddTorsionFree_iff_forall_nsmul_ne_zero.mpr fun _ hg _ hh ↦ nsmul_ne_zero_of_ordered hg hh

/-- In an ordered additive abelian group, if `g ≠ 0` and `h • g = 0` for `h : ℤ`, then `h = 0`. -/
theorem eq_zero_of_zsmul_eq_zero {g : G} (hg : g ≠ 0) {h : ℤ} (hhg : h • g = 0) : h = 0 := by
  have htf : IsAddTorsionFree G := isAddTorsionFree_of_ordered G
  exact (IsAddTorsionFree.zsmul_eq_zero_iff_left hg).mp hhg

/-- In an ordered additive abelian group, for `0 < a` and `h, i : ℤ`, `h ≤ i` holds if and only
if `h • a ≤ i • a`. -/
theorem le_iff_zsmul_le_of_pos {a : G} (ha : 0 < a) {h i : ℤ} : h ≤ i ↔ h • a ≤ i • a :=
  (zsmul_le_zsmul_iff_left ha).symm

/-- In an ordered additive abelian group, for `0 < a` and `h, i : ℤ`, `h < i` holds if and only
if `h • a < i • a`. -/
theorem lt_iff_zsmul_lt_of_pos {a : G} (ha : 0 < a) {h i : ℤ} : h < i ↔ h • a < i • a :=
  (zsmul_lt_zsmul_iff_left ha).symm

/-- In an ordered additive abelian group, for `0 < a` and `h, i : ℤ`, `h = i` holds if and only
if `h • a = i • a`. -/
theorem eq_iff_zsmul_eq_of_pos {a : G} (ha : 0 < a) {h i : ℤ} : h = i ↔ h • a = i • a :=
  (zsmul_left_inj ha).symm

end OrderedGroupProperties

/-! ### Section 3: Sumset translation invariance and order-prefix nontriviality -/

section TranslationInvariance

open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Translating a finite subset `A` of an additive abelian group `G` by `b` translates its
`h`-fold sumset by `h • b`: `h • A.image (· + b) = (h • A).image (· + h • b)`. -/
theorem nsmul_image_add_right (A : Finset G) (b : G) (h : ℕ) :
    h • A.image (· + b) = (h • A).image (· + h • b) := by
  induction h with
  | zero =>
    ext x
    simp [singleton_zero]
  | succ n ih =>
    rw [succ_nsmul, ih, succ_nsmul, succ_nsmul]
    ext x
    simp only [mem_add, mem_image]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨a, ha, rfl⟩, rfl⟩
      refine ⟨u + a, ⟨u, hu, a, ha, rfl⟩, ?_⟩
      abel
    · rintro ⟨_, ⟨u, hu, a, ha, rfl⟩, rfl⟩
      refine ⟨u + n • b, ⟨u, hu, rfl⟩, a + b, ⟨a, ha, rfl⟩, ?_⟩
      abel

/-- Sumset cardinality is invariant under right translation: `#(h • A.image (· + b)) = #(h • A)`. -/
theorem card_nsmul_image_add_right (A : Finset G) (b : G) (h : ℕ) :
    #(h • A.image (· + b)) = #(h • A) := by
  rw [nsmul_image_add_right, card_image_of_injective _ (add_left_injective (h • b))]

end TranslationInvariance

/-- Set-level `ncard` sumset cardinality is invariant under translation of a finite subset `A` of
an additive abelian group `G`. -/
theorem ncard_nsmul_image_add_right {G : Type*} [AddCommGroup G] (A : Finset G) (b : G) (h : ℕ) :
    (h • ((A : Set G).image (· + b))).ncard = (h • (A : Set G)).ncard := by
  classical
  simpa only [← Finset.coe_image, ← Finset.coe_nsmul, Set.ncard_coe_finset] using
    card_nsmul_image_add_right A b h

section OrderPrefixNontrivial

open Finset

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- If `B ⊆ A` is downward-closed inside `A` (`∀ x ∈ B, ∀ y ∈ A, y ≤ x → y ∈ B`), then
`h • B ⊆ h • A` and every nontrivial element of `h • B` is also a nontrivial element of
`h • A`. -/
theorem nontrivialSumset_subset_of_forall_le {A B : Finset G} (hBA : B ⊆ A)
    (hlow : ∀ x ∈ B, ∀ y ∈ A, y ≤ x → y ∈ B) (h : ℕ) :
    h • B ⊆ h • A ∧ nontrivialSumset h B ⊆ nontrivialSumset h A := by
  have hsub : h • B ⊆ h • A := nsmul_subset_nsmul_left hBA
  refine ⟨hsub, fun x hx ↦ ?_⟩
  rw [mem_nontrivialSumset_iff] at hx ⊢
  obtain ⟨hxB, hx_notB⟩ := hx
  refine ⟨hsub hxB, fun hx_trivA ↦ hx_notB ?_⟩
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · simpa [trivialSumset_def] using hx_trivA
  · have hBne : B.Nonempty := by
      by_contra hBemp
      rw [Finset.not_nonempty_iff_eq_empty] at hBemp; subst hBemp; simp [hh.ne'] at hxB
    let M := B.max' hBne
    have hMB : M ∈ B := B.max'_mem hBne
    have hx_le_hM : x ≤ h • M := by
      obtain ⟨f, hf, rfl⟩ := (mem_nsmul_iff_exists_tuple hBne).mp hxB
      calc
        ∑ i, f i ≤ ∑ _i : Fin h, M := Finset.sum_le_sum fun i _ ↦ B.le_max' (f i) (hf i)
        _ = h • M := by simp
    rcases (mem_trivialSumset_iff_consecutive hh).mp hx_trivA with
      ⟨a, haA, rfl⟩ | ⟨a, haA, b, hbA, hconsec, i, hi, rfl⟩
    · rcases le_or_gt a M with haM | hMa
      · exact (mem_trivialSumset_iff_consecutive hh).mpr (Or.inl ⟨a, hlow M hMB a haA haM, rfl⟩)
      · have hpos : 0 < h • (a - M) := nsmul_pos_of_pos (sub_pos.mpr hMa) hh
        rw [nsmul_sub, sub_pos] at hpos
        exact (hpos.not_ge hx_le_hM).elim
    · rw [mem_Ioo] at hi
      rcases le_or_gt b M with hbM | hMb
      · have hbB : b ∈ B := hlow M hMB b hbA hbM
        have haB : a ∈ B := hlow M hMB a haA (hconsec.1.le.trans hbM)
        exact (mem_trivialSumset_iff_consecutive hh).mpr
          (Or.inr ⟨a, haB, b, hbB, ⟨hconsec.1, fun z hzB ↦ hconsec.2 z (hBA hzB)⟩,
            i, mem_Ioo.mpr hi, rfl⟩)
      · have hMa : M ≤ a := by
          by_contra haM; push Not at haM; exact hconsec.2 M (hBA hMB) ⟨haM, hMb⟩
        have hle1 : (h - i) • M ≤ (h - i) • a := nsmul_le_nsmul_right hMa (h - i)
        have hlt2 : i • M < i • b := by
          have hpos : 0 < i • (b - M) := nsmul_pos_of_pos (sub_pos.mpr hMb) hi.1
          rwa [nsmul_sub, sub_pos] at hpos
        have hlt : h • M < (h - i) • a + i • b := by
          calc
            h • M = (h - i + i) • M := by rw [Nat.sub_add_cancel hi.2.le]
            _ = (h - i) • M + i • M := add_nsmul M (h - i) i
            _ < (h - i) • a + i • b := add_lt_add_of_le_of_lt_ordered hle1 hlt2
        exact (hlt.not_ge hx_le_hM).elim

/-- For `1 < k` and a strictly increasing sequence `a : Fin k → G`, the `(k - 1)`-element prefix
`B = {a_0, ..., a_{k-2}}` inside `A = {a_0, ..., a_{k-1}}` satisfies `h • B ⊆ h • A` and
`nontrivialSumset h B ⊆ nontrivialSumset h A`. -/
theorem nsmul_and_nontrivialSumset_subset_prefix {k : ℕ} (hk : 1 < k) {a : Fin k → G}
    (ha : StrictMono a) {A B : Finset G} (hA : A = Finset.univ.image a)
    (hB : B = Finset.univ.image fun i : Fin (k - 1) ↦ a ⟨i.1, by omega⟩) (h : ℕ) :
    h • B ⊆ h • A ∧ nontrivialSumset h B ⊆ nontrivialSumset h A := by
  let lastIdx : Fin k := ⟨k - 1, Nat.sub_lt (Nat.zero_lt_of_lt hk) Nat.one_pos⟩
  have hB_filter : B = A.filter (· < a lastIdx) := by
    rw [hB, hA]; ext z; simp only [mem_filter, mem_image, mem_univ, true_and]
    refine ⟨fun ⟨i, hz⟩ ↦ ?_, fun ⟨⟨j, hz⟩, hlt⟩ ↦ ?_⟩
    · subst hz; exact ⟨⟨⟨i.1, by omega⟩, rfl⟩, ha (Fin.lt_def.mpr i.2)⟩
    · subst hz; exact ⟨⟨j.1, ha.lt_iff_lt.mp hlt⟩, rfl⟩
  refine nontrivialSumset_subset_of_forall_le (hB_filter ▸ filter_subset _ A)
    (fun x hxB y hyA hyx ↦ ?_) h
  rw [hB_filter, mem_filter] at hxB ⊢
  exact ⟨hyA, hyx.trans_lt hxB.2⟩

end OrderPrefixNontrivial

end Papers.arxiv_2505_07679
