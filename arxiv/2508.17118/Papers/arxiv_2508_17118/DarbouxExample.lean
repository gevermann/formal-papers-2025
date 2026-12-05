

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Péter Tóth, "Measurable solutions of an
   alternative functional equation", arXiv:2508.17118 (v1), https://arxiv.org/abs/2508.17118v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17118.Defs

import Mathlib.Analysis.Real.Cardinality

/-!
# Alternative Functional Equation: Irregular Darboux Solution

Construction of a global solution `(φ, ψ₁, ψ₂)` to the alternative functional equation
$$\varphi\!\left(\frac{x + y}{2}\right)(\psi_1(x) - \psi_2(y)) = 0$$
such that `φ`, `ψ₁`, and `ψ₂` all satisfy `Real.IsDarbouxOn` on `Set.univ` while failing
`ContinuousAt` at every point of `ℝ`, and such that the solution is nontrivial on every pair of
nonempty open intervals `I₁, I₂`.

Starting from a Hamel basis `H` of `ℝ` over `ℚ` containing `1`, we partition `H = H₁ ∪ H₂` with
`1 ∈ H₁` and `#H₁ = #H₂ = 𝔠`, form the `ℚ`-linear span `G₁` of `H₁`, construct `f` by pulling back
a bijection `(ℝ ⧸ G₁) ≃ ℝ`, and construct `φ` supported on `G₁` by pulling back a bijection
`(G₁ ⧸ Qsub) ≃ Set.Ioo 0 1` where `Qsub` consists of rational multiples of `1`.

## Main declarations

* `Papers.arxiv_2508_17118.thm_darboux_example`: existence of an everywhere-Darboux,
  nowhere-continuous solution `(φ, ψ₁, ψ₂)` of the alternative functional equation on `ℝ × ℝ`.
* `Papers.arxiv_2508_17118.thm_darboux_example_nontrivial`: strengthened version showing
  the same triple solves the equation and fails `Papers.arxiv_2508_17118.IsTrivialAltSolution`
  on every pair of nonempty open intervals.
* `Papers.arxiv_2508_17118.thm_darboux_example_not_constOn`: strengthened version showing in
  addition that none of `φ`, `ψ₁`, `ψ₂` is constant on any nonempty open interval
  (`Papers.arxiv_2508_17118.ConstOn`).

## Source correspondence

From `P-Toth_Measurable_solutions_of_an_alternative_func_eq.tex`
(Section 2, lines 318–321 and 380–672):
* `\label{thm-darboux_example}` (with internal proof claims `\label{clm-ekv1}`, and
  `\label{clm-Drbx2}`): `thm_darboux_example`,
  `Papers.arxiv_2508_17118.thm_darboux_example_nontrivial`,
  `Papers.arxiv_2508_17118.thm_darboux_example_not_constOn`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_17118

open Function Real Set
open scoped Cardinal

/-! ### 1. Hamel Basis Partition and Quotient `ℝ ⧸ G₁` -/

private noncomputable def hamelSet : Set ℝ :=
  Real.exists_hamelBasis_one_mem.choose

private lemma one_mem_hamelSet : (1 : ℝ) ∈ hamelSet :=
  Real.exists_hamelBasis_one_mem.choose_spec.1

private noncomputable def hamelBasis : Module.Basis hamelSet ℚ ℝ :=
  Real.exists_hamelBasis_one_mem.choose_spec.2.choose

private lemma hamelBasis_apply (x : hamelSet) : hamelBasis x = x :=
  Real.exists_hamelBasis_one_mem.choose_spec.2.choose_spec x

private lemma hamelBasis_repr_eq_one (x : hamelSet) : hamelBasis.repr (x : ℝ) x = 1 := by
  rw [← hamelBasis_apply x, hamelBasis.repr_self, Finsupp.single_eq_same]

private lemma hamelBasis_repr_eq_zero {x y : hamelSet} (hxy : (x : ℝ) ≠ y) :
    hamelBasis.repr (x : ℝ) y = 0 := by
  have hne : y ≠ x := fun h ↦ hxy (congrArg Subtype.val h).symm
  rw [← hamelBasis_apply x, hamelBasis.repr_self, Finsupp.single_eq_of_ne hne]

private lemma nonempty_equiv_Ioo_hamelSet : Nonempty (Set.Ioo (0 : ℝ) 2 ≃ hamelSet) := by
  rw [← Cardinal.eq, Cardinal.mk_Ioo_real (by norm_num),
    Real.cardinalMk_basis_rat_eq_continuum hamelBasis]

private noncomputable def basisIooEquiv : Set.Ioo (0 : ℝ) 2 ≃ hamelSet :=
  let e := nonempty_equiv_Ioo_hamelSet.some
  let a₁ : Set.Ioo (0 : ℝ) 2 := ⟨1, by norm_num⟩
  let h₁ : hamelSet := ⟨1, one_mem_hamelSet⟩
  e.trans (Equiv.swap (e a₁) h₁)

private lemma basisIooEquiv_one : (basisIooEquiv ⟨1, by norm_num⟩ : ℝ) = 1 := by
  simp [basisIooEquiv]

private def H₁ : Set ℝ :=
  {x : ℝ | ∃ t : Set.Ioo (0 : ℝ) 2, (t : ℝ) ≤ 1 ∧ (basisIooEquiv t : ℝ) = x}

private def H₂ : Set ℝ :=
  {x : ℝ | ∃ t : Set.Ioo (0 : ℝ) 2, 1 < (t : ℝ) ∧ (basisIooEquiv t : ℝ) = x}

private lemma H₁_subset_hamelSet : H₁ ⊆ hamelSet := by
  rintro x ⟨t, -, rfl⟩
  exact (basisIooEquiv t).2

private lemma H₂_subset_hamelSet : H₂ ⊆ hamelSet := by
  rintro x ⟨t, -, rfl⟩
  exact (basisIooEquiv t).2

private lemma one_mem_H₁ : (1 : ℝ) ∈ H₁ :=
  ⟨⟨1, by norm_num⟩, le_rfl, basisIooEquiv_one⟩

private lemma H₁_union_H₂ : H₁ ∪ H₂ = hamelSet := by
  ext x
  constructor
  · rintro (hx | hx)
    · exact H₁_subset_hamelSet hx
    · exact H₂_subset_hamelSet hx
  · intro hx
    let t := basisIooEquiv.symm ⟨x, hx⟩
    have hxt : (basisIooEquiv t : ℝ) = x := by
      simp [t]
    by_cases ht : (t : ℝ) ≤ 1
    · exact Or.inl ⟨t, ht, hxt⟩
    · exact Or.inr ⟨t, lt_of_not_ge ht, hxt⟩

private lemma disjoint_H₁_H₂ : Disjoint H₁ H₂ := by
  rw [Set.disjoint_left]
  rintro x ⟨t₁, ht₁, h₁⟩ ⟨t₂, ht₂, h₂⟩
  have hbeq : basisIooEquiv t₁ = basisIooEquiv t₂ := Subtype.ext (h₁.trans h₂.symm)
  have hteq : t₁ = t₂ := basisIooEquiv.injective hbeq
  subst hteq
  linarith

private lemma cardinalMk_H₁ : #H₁ = 𝔠 := by
  apply le_antisymm
  · exact (Cardinal.mk_set_le H₁).trans_eq Cardinal.mk_real
  · refine (Cardinal.mk_Ioo_real zero_lt_one).symm.trans_le ?_
    let g : Set.Ioo (0 : ℝ) 1 → H₁ := fun t ↦
      ⟨(basisIooEquiv ⟨t.1, ⟨t.2.1, t.2.2.trans one_lt_two⟩⟩ : ℝ),
        ⟨⟨t.1, ⟨t.2.1, t.2.2.trans one_lt_two⟩⟩, t.2.2.le, rfl⟩⟩
    refine Cardinal.mk_le_of_injective (f := g) fun t₁ t₂ ht ↦ ?_
    have hval : (g t₁ : ℝ) = (g t₂ : ℝ) := congrArg Subtype.val ht
    have hsub := basisIooEquiv.injective (Subtype.ext hval)
    exact Subtype.ext (congrArg (Subtype.val : Set.Ioo (0 : ℝ) 2 → ℝ) hsub)

private lemma cardinalMk_H₂ : #H₂ = 𝔠 := by
  apply le_antisymm
  · exact (Cardinal.mk_set_le H₂).trans_eq Cardinal.mk_real
  · refine (Cardinal.mk_Ioo_real one_lt_two).symm.trans_le ?_
    let g : Set.Ioo (1 : ℝ) 2 → H₂ := fun t ↦
      ⟨(basisIooEquiv ⟨t.1, ⟨zero_lt_one.trans t.2.1, t.2.2⟩⟩ : ℝ),
        ⟨⟨t.1, ⟨zero_lt_one.trans t.2.1, t.2.2⟩⟩, t.2.1, rfl⟩⟩
    refine Cardinal.mk_le_of_injective (f := g) fun t₁ t₂ ht ↦ ?_
    have hval : (g t₁ : ℝ) = (g t₂ : ℝ) := congrArg Subtype.val ht
    have hsub := basisIooEquiv.injective (Subtype.ext hval)
    exact Subtype.ext (congrArg (Subtype.val : Set.Ioo (0 : ℝ) 2 → ℝ) hsub)

private noncomputable def G₁ : AddSubgroup ℝ :=
  (Submodule.span ℚ H₁).toAddSubgroup

private lemma mem_G₁_iff_repr {x : ℝ} :
    x ∈ G₁ ↔ ∀ i : hamelSet, hamelBasis.repr x i ≠ 0 → (i : ℝ) ∈ H₁ := by
  have himg : hamelBasis '' (Subtype.val ⁻¹' H₁) = H₁ := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hamelBasis_apply]
      exact hy
    · intro hz
      exact ⟨⟨z, H₁_subset_hamelSet hz⟩, hz, hamelBasis_apply _⟩
  have hspan : Submodule.span ℚ H₁ = Submodule.span ℚ (hamelBasis '' (Subtype.val ⁻¹' H₁)) := by
    rw [himg]
  rw [G₁, Submodule.mem_toAddSubgroup, hspan, hamelBasis.mem_span_image, Set.subset_def]
  simp only [Finset.mem_coe, Finsupp.mem_support_iff, Set.mem_preimage]

private lemma rat_mem_G₁ (q : ℚ) : (q : ℝ) ∈ G₁ := by
  have h1 : (1 : ℝ) ∈ Submodule.span ℚ H₁ := Submodule.subset_span one_mem_H₁
  have hq : q • (1 : ℝ) ∈ Submodule.span ℚ H₁ := Submodule.smul_mem _ q h1
  simpa [G₁, Rat.smul_def] using hq

private lemma clm_ekv1_equiv : Equivalence (fun x y : ℝ ↦ x - y ∈ G₁) := by
  have heq : (fun x y : ℝ ↦ x - y ∈ G₁) = (QuotientAddGroup.leftRel G₁).r := by
    ext x y
    rw [QuotientAddGroup.leftRel_apply]
    have hneg : -x + y = -(x - y) := by ring
    rw [hneg, G₁.neg_mem_iff]
  rw [heq]
  exact (QuotientAddGroup.leftRel G₁).iseqv

private lemma clm_ekv1 {u v : ℝ} (hu : u ∈ H₂) (hv : v ∈ H₂)
    (hcos : (u : ℝ ⧸ G₁) = (v : ℝ ⧸ G₁)) : u = v := by
  by_contra hne
  have hmem : -u + v ∈ G₁ := QuotientAddGroup.eq.mp hcos
  have hsupp := mem_G₁_iff_repr.mp hmem
  let iu : hamelSet := ⟨u, H₂_subset_hamelSet hu⟩
  let iv : hamelSet := ⟨v, H₂_subset_hamelSet hv⟩
  have hiu_not_H₁ : (iu : ℝ) ∉ H₁ := Set.disjoint_right.mp disjoint_H₁_H₂ hu
  have hzero : hamelBasis.repr (-u + v) iu = 0 := by
    by_contra hnz
    exact hiu_not_H₁ (hsupp iu hnz)
  have hval : hamelBasis.repr (-u + v) iu = -1 := by
    rw [map_add, map_neg, Finsupp.add_apply, Finsupp.neg_apply,
      hamelBasis_repr_eq_one iu, hamelBasis_repr_eq_zero (x := iv) (Ne.symm hne)]
    norm_num
  rw [hval] at hzero
  norm_num at hzero

private lemma cardinalMk_quotient_G₁ : #(ℝ ⧸ G₁) = 𝔠 := by
  apply le_antisymm
  · exact (Cardinal.mk_le_of_surjective QuotientAddGroup.mk_surjective).trans_eq Cardinal.mk_real
  · refine cardinalMk_H₂.symm.trans_le
      (Cardinal.mk_le_of_injective (f := fun u : H₂ ↦ (u.1 : ℝ ⧸ G₁)) ?_)
    intro u v huv
    exact Subtype.ext (clm_ekv1 u.2 v.2 huv)

/-! ### 2. Nowhere Continuous Darboux Function `f` -/

private lemma nonempty_equiv_quotient_G₁_real : Nonempty ((ℝ ⧸ G₁) ≃ ℝ) := by
  rw [← Cardinal.eq, cardinalMk_quotient_G₁, Cardinal.mk_real]

private noncomputable def gammaEquiv : (ℝ ⧸ G₁) ≃ ℝ :=
  nonempty_equiv_quotient_G₁_real.some

private noncomputable def fFun (x : ℝ) : ℝ :=
  gammaEquiv (QuotientAddGroup.mk x)

private lemma exists_add_rat_mem_openInterval (w : ℝ) {I : Set ℝ} (hI : IsOpenInterval I) :
    ∃ q : ℚ, w + (q : ℝ) ∈ I := by
  let U : Set ℝ := (fun t : ℝ ↦ w + t) ⁻¹' I
  have hU_open : IsOpen U := hI.isOpen.preimage (continuous_const.add continuous_id)
  have hU_ne : U.Nonempty := by
    obtain ⟨a, ha⟩ := hI.nonempty
    exact ⟨a - w, by simp [U, ha]⟩
  exact Rat.denseRange_cast.exists_mem_open hU_open hU_ne

private lemma clm_drbx1_image_univ {I : Set ℝ} (hI : IsOpenInterval I) :
    fFun '' I = Set.univ := by
  ext y
  refine ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ?_⟩
  let w : ℝ := (gammaEquiv.symm y).out
  obtain ⟨q, hqI⟩ := exists_add_rat_mem_openInterval w hI
  refine ⟨w + (q : ℝ), hqI, ?_⟩
  have hmk : (QuotientAddGroup.mk (w + (q : ℝ)) : ℝ ⧸ G₁) = QuotientAddGroup.mk w := by
    rw [QuotientAddGroup.eq]
    have hdiff : -(w + (q : ℝ)) + w = -((q : ℝ)) := by ring
    rw [hdiff, G₁.neg_mem_iff]
    exact rat_mem_G₁ q
  calc
    fFun (w + (q : ℝ)) = gammaEquiv (QuotientAddGroup.mk (w + (q : ℝ))) := rfl
    _ = gammaEquiv (QuotientAddGroup.mk w) := congrArg gammaEquiv hmk
    _ = gammaEquiv (gammaEquiv.symm y) := by rw [QuotientAddGroup.out_eq']
    _ = y := gammaEquiv.apply_symm_apply y

private lemma clm_drbx1_darboux : IsDarbouxOn fFun Set.univ :=
  isDarbouxOn_of_forall_openInterval_image_univ (fun _ hI ↦ clm_drbx1_image_univ hI)

private lemma clm_drbx1_not_continuousAt (x : ℝ) : ¬ ContinuousAt fFun x :=
  not_continuousAt_of_forall_openInterval_image_univ (fun _ hI ↦ clm_drbx1_image_univ hI) x

private lemma isOpenInterval_neg_image {I : Set ℝ} (hI : IsOpenInterval I) :
    IsOpenInterval (Neg.neg '' I) := by
  refine ⟨hI.nonempty.image _, (Homeomorph.neg ℝ).isOpenMap _ hI.isOpen, ?_⟩
  refine Set.ordConnected_iff.mpr ?_
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ z hz
  refine ⟨-z, hI.ordConnected.out hb ha ⟨by linarith [hz.2], by linarith [hz.1]⟩, neg_neg z⟩

private lemma clm_drbx1_neg_image_univ {I : Set ℝ} (hI : IsOpenInterval I) :
    (fun x ↦ fFun (-x)) '' I = Set.univ := by
  have himg : (fun x ↦ fFun (-x)) '' I = fFun '' (Neg.neg '' I) := by
    ext y
    simp [Set.mem_image]
  rw [himg]
  exact clm_drbx1_image_univ (isOpenInterval_neg_image hI)

private lemma clm_drbx1_neg_darboux : IsDarbouxOn (fun x ↦ fFun (-x)) Set.univ :=
  isDarbouxOn_of_forall_openInterval_image_univ (fun _ hI ↦ clm_drbx1_neg_image_univ hI)

private lemma clm_drbx1_neg_not_continuousAt (x : ℝ) : ¬ ContinuousAt (fun t ↦ fFun (-t)) x :=
  not_continuousAt_of_forall_openInterval_image_univ
    (fun _ hI ↦ clm_drbx1_neg_image_univ hI) x

/-! ### 3. Quotient `G₁ ⧸ Qsub` and Supported Darboux Function `φ` -/

private noncomputable def Qsub : AddSubgroup G₁ :=
  (Submodule.span ℚ ({(1 : ℝ)} : Set ℝ)).toAddSubgroup.comap G₁.subtype

private lemma mem_Qsub_iff {x : G₁} : x ∈ Qsub ↔ ∃ q : ℚ, (q : ℝ) = (x : ℝ) := by
  simp only [Qsub, AddSubgroup.mem_comap, AddSubgroup.coe_subtype, Submodule.mem_toAddSubgroup,
    Submodule.mem_span_singleton, Rat.smul_def, mul_one]

private lemma mem_G₁_of_mem_H₁ {u : ℝ} (hu : u ∈ H₁) : u ∈ G₁ :=
  Submodule.subset_span hu

private lemma rat_repr_eq_zero {q : ℚ} {i : hamelSet} (h1 : (1 : ℝ) ≠ i) :
    hamelBasis.repr (q : ℝ) i = 0 := by
  have hq : (q : ℝ) = q • (1 : ℝ) := by rw [Rat.smul_def, mul_one]
  rw [hq, map_smul, Finsupp.smul_apply,
    hamelBasis_repr_eq_zero (x := ⟨1, one_mem_hamelSet⟩) h1, smul_zero]

private lemma clm_drbx2_cosets_distinct {u v : ℝ} (hu : u ∈ H₁) (hv : v ∈ H₁)
    (hcos : (QuotientAddGroup.mk (s := Qsub) ⟨u, mem_G₁_of_mem_H₁ hu⟩ : G₁ ⧸ Qsub) =
      QuotientAddGroup.mk ⟨v, mem_G₁_of_mem_H₁ hv⟩) : u = v := by
  by_contra hne
  obtain ⟨q, hq⟩ := mem_Qsub_iff.mp (QuotientAddGroup.eq.mp hcos)
  change (q : ℝ) = -u + v at hq
  by_cases hu1 : u = 1
  · have hv1 : v ≠ 1 := fun h ↦ hne (hu1.trans h.symm)
    let iv : hamelSet := ⟨v, H₁_subset_hamelSet hv⟩
    have hrepr := congrArg (fun x ↦ hamelBasis.repr x iv) hq
    have hlhs : hamelBasis.repr (q : ℝ) iv = 0 := rat_repr_eq_zero hv1.symm
    have hrhs : hamelBasis.repr (-u + v) iv = 1 := by
      rw [map_add, map_neg, Finsupp.add_apply, Finsupp.neg_apply,
        hamelBasis_repr_eq_zero (x := ⟨u, H₁_subset_hamelSet hu⟩) hne,
        hamelBasis_repr_eq_one iv]
      norm_num
    rw [hlhs, hrhs] at hrepr
    norm_num at hrepr
  · let iu : hamelSet := ⟨u, H₁_subset_hamelSet hu⟩
    have hrepr := congrArg (fun x ↦ hamelBasis.repr x iu) hq
    have hlhs : hamelBasis.repr (q : ℝ) iu = 0 := rat_repr_eq_zero (Ne.symm hu1)
    have hrhs : hamelBasis.repr (-u + v) iu = -1 := by
      rw [map_add, map_neg, Finsupp.add_apply, Finsupp.neg_apply,
        hamelBasis_repr_eq_one iu,
        hamelBasis_repr_eq_zero (x := ⟨v, H₁_subset_hamelSet hv⟩) (Ne.symm hne)]
      norm_num
    rw [hlhs, hrhs] at hrepr
    norm_num at hrepr

private lemma cardinalMk_quotient_Qsub : #(G₁ ⧸ Qsub) = 𝔠 := by
  apply le_antisymm
  · refine (Cardinal.mk_le_of_surjective QuotientAddGroup.mk_surjective).trans ?_
    exact (Cardinal.mk_le_of_injective Subtype.val_injective).trans_eq Cardinal.mk_real
  · refine cardinalMk_H₁.symm.trans_le
      (Cardinal.mk_le_of_injective (f := fun u : H₁ ↦
        (QuotientAddGroup.mk (s := Qsub) ⟨u.1, mem_G₁_of_mem_H₁ u.2⟩ : G₁ ⧸ Qsub)) ?_)
    intro u v huv
    exact Subtype.ext (clm_drbx2_cosets_distinct u.2 v.2 huv)

private lemma nonempty_equiv_quotient_Qsub_Ioo :
    Nonempty ((G₁ ⧸ Qsub) ≃ Set.Ioo (0 : ℝ) 1) := by
  rw [← Cardinal.eq, cardinalMk_quotient_Qsub, Cardinal.mk_Ioo_real zero_lt_one]

private noncomputable def deltaEquiv : (G₁ ⧸ Qsub) ≃ Set.Ioo (0 : ℝ) 1 :=
  nonempty_equiv_quotient_Qsub_Ioo.some

private noncomputable def phiFun : ℝ → ℝ := by
  classical
  exact fun x ↦ if hx : x ∈ G₁ then (deltaEquiv (QuotientAddGroup.mk ⟨x, hx⟩) : ℝ) else 0

private lemma phiFun_of_mem {x : ℝ} (hx : x ∈ G₁) :
    phiFun x = (deltaEquiv (QuotientAddGroup.mk ⟨x, hx⟩) : ℝ) := by
  classical
  simp [phiFun, hx]

private lemma phiFun_of_notMem {x : ℝ} (hx : x ∉ G₁) : phiFun x = 0 := by
  classical
  simp [phiFun, hx]

private lemma suppOn_phiFun : suppOn phiFun Set.univ = (G₁ : Set ℝ) := by
  ext x
  simp only [mem_suppOn, Set.mem_univ, true_and, SetLike.mem_coe]
  constructor
  · intro hne
    by_contra hnot
    exact hne (phiFun_of_notMem hnot)
  · intro hx
    rw [phiFun_of_mem hx]
    exact ((deltaEquiv (QuotientAddGroup.mk ⟨x, hx⟩)).2.1).ne'

private lemma phiFun_mem_Icc (x : ℝ) : phiFun x ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hx : x ∈ G₁
  · rw [phiFun_of_mem hx]
    exact Set.Ioo_subset_Icc_self (deltaEquiv _).2
  · rw [phiFun_of_notMem hx]
    exact ⟨le_rfl, zero_le_one⟩

private lemma phiFun_range_subset_Icc : Set.range phiFun ⊆ Set.Icc (0 : ℝ) 1 :=
  Set.range_subset_iff.mpr phiFun_mem_Icc

private lemma clm_drbx2_Ioo_subset_image {I : Set ℝ} (hI : IsOpenInterval I) :
    Set.Ioo (0 : ℝ) 1 ⊆ phiFun '' I := by
  intro y hy
  let w : G₁ := (deltaEquiv.symm ⟨y, hy⟩).out
  obtain ⟨q, hqI⟩ := exists_add_rat_mem_openInterval (w : ℝ) hI
  have hqG₁ : (q : ℝ) ∈ G₁ := rat_mem_G₁ q
  have hzG₁ : (w : ℝ) + (q : ℝ) ∈ G₁ := G₁.add_mem w.2 hqG₁
  refine ⟨(w : ℝ) + (q : ℝ), hqI, ?_⟩
  have hmk : (QuotientAddGroup.mk (s := Qsub) ⟨(w : ℝ) + (q : ℝ), hzG₁⟩ : G₁ ⧸ Qsub) =
      QuotientAddGroup.mk w := by
    rw [eq_comm, QuotientAddGroup.eq]
    refine mem_Qsub_iff.mpr ⟨q, ?_⟩
    change (q : ℝ) = ((-w + ⟨(w : ℝ) + (q : ℝ), hzG₁⟩ : G₁) : ℝ)
    simp only [AddSubgroup.coe_add, NegMemClass.coe_neg]
    ring
  rw [phiFun_of_mem hzG₁, hmk, QuotientAddGroup.out_eq', Equiv.apply_symm_apply]

private lemma clm_drbx2_darboux : IsDarbouxOn phiFun Set.univ :=
  isDarbouxOn_of_forall_openInterval_Ioo_subset_image phiFun_mem_Icc
    (fun _ hI ↦ clm_drbx2_Ioo_subset_image hI)

private lemma clm_drbx2_not_continuousAt (x : ℝ) : ¬ ContinuousAt phiFun x :=
  not_continuousAt_of_forall_openInterval_Ioo_subset_image zero_lt_one
    (fun _ hI ↦ clm_drbx2_Ioo_subset_image hI) x

/-! ### 4. Irregular Darboux Solution to the Alternative Functional Equation -/

private noncomputable def psi₁Fun (x : ℝ) : ℝ :=
  fFun x

private noncomputable def psi₂Fun (y : ℝ) : ℝ :=
  fFun (-y)

private lemma isAltFuncEqSolution_univ :
    IsAltFuncEqSolution Set.univ Set.univ phiFun psi₁Fun psi₂Fun := by
  rw [isAltFuncEqSolution_iff]
  intro x _ y _
  by_cases hmid : (x + y) / 2 ∈ G₁
  · have hsum : x + y ∈ G₁ := by
      have heq : x + y = (x + y) / 2 + (x + y) / 2 := by ring
      rw [heq]
      exact G₁.add_mem hmid hmid
    have hcos : (QuotientAddGroup.mk x : ℝ ⧸ G₁) = QuotientAddGroup.mk (-y) := by
      rw [QuotientAddGroup.eq]
      have hdiff : -x + -y = -(x + y) := by ring
      rw [hdiff, G₁.neg_mem_iff]
      exact hsum
    have hpsi : psi₁Fun x = psi₂Fun y := congrArg gammaEquiv hcos
    rw [hpsi, sub_self, mul_zero]
  · rw [phiFun_of_notMem hmid, zero_mul]

private lemma not_isTrivialAltSolution_openIntervals {I₁ I₂ : Set ℝ}
    (hI₁ : IsOpenInterval I₁) (hI₂ : IsOpenInterval I₂) :
    ¬ IsTrivialAltSolution I₁ I₂ phiFun psi₁Fun psi₂Fun := by
  rw [isTrivialAltSolution_iff]
  rintro (hphi | ⟨l, hpsi₁, -⟩)
  · have hmid : IsOpenInterval (midpointSet I₁ I₂) := hI₁.midpointSet hI₂
    have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
    obtain ⟨u, hu, hphu⟩ := clm_drbx2_Ioo_subset_image hmid hhalf
    have h0 : phiFun u = 0 := hphi u hu
    rw [h0] at hphu
    norm_num at hphu
  · have himg : l + 1 ∈ psi₁Fun '' I₁ := by
      rw [show psi₁Fun '' I₁ = fFun '' I₁ from rfl, clm_drbx1_image_univ hI₁]
      exact Set.mem_univ _
    obtain ⟨x, hx, hfx⟩ := himg
    linarith [hpsi₁ x hx]

private lemma not_constOn_openIntervals {I : Set ℝ} (hI : IsOpenInterval I) :
    ¬ ConstOn phiFun I ∧ ¬ ConstOn psi₁Fun I ∧ ¬ ConstOn psi₂Fun I := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨c, hc⟩
    have hq1 : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
    have hq2 : (3 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
    obtain ⟨x₁, hx₁, hφx₁⟩ := clm_drbx2_Ioo_subset_image hI hq1
    obtain ⟨x₂, hx₂, hφx₂⟩ := clm_drbx2_Ioo_subset_image hI hq2
    have h1 : phiFun x₁ = c := hc x₁ hx₁
    have h2 : phiFun x₂ = c := hc x₂ hx₂
    linarith
  · rintro ⟨c, hc⟩
    have himg : c + 1 ∈ psi₁Fun '' I := by
      rw [show psi₁Fun '' I = fFun '' I from rfl, clm_drbx1_image_univ hI]
      exact Set.mem_univ _
    obtain ⟨x, hx, hfx⟩ := himg
    linarith [hc x hx]
  · rintro ⟨c, hc⟩
    have himg : c + 1 ∈ psi₂Fun '' I := by
      rw [show psi₂Fun '' I = (fun t ↦ fFun (-t)) '' I from rfl, clm_drbx1_neg_image_univ hI]
      exact Set.mem_univ _
    obtain ⟨x, hx, hfx⟩ := himg
    linarith [hc x hx]

/-- Existence of a global solution `(φ, ψ₁, ψ₂)` to the alternative functional equation on
`ℝ × ℝ` such that `φ`, `ψ₁`, and `ψ₂` satisfy `Real.IsDarbouxOn` on `Set.univ` while failing
`ContinuousAt` at every point of `ℝ`. -/
theorem thm_darboux_example :
    ∃ φ ψ₁ ψ₂ : ℝ → ℝ,
      IsAltFuncEqSolution Set.univ Set.univ φ ψ₁ ψ₂ ∧
        IsDarbouxOn φ Set.univ ∧ IsDarbouxOn ψ₁ Set.univ ∧ IsDarbouxOn ψ₂ Set.univ ∧
        (∀ x, ¬ ContinuousAt φ x) ∧ (∀ x, ¬ ContinuousAt ψ₁ x) ∧ (∀ x, ¬ ContinuousAt ψ₂ x) :=
  ⟨phiFun, psi₁Fun, psi₂Fun, isAltFuncEqSolution_univ, clm_drbx2_darboux, clm_drbx1_darboux,
    clm_drbx1_neg_darboux, clm_drbx2_not_continuousAt, clm_drbx1_not_continuousAt,
    clm_drbx1_neg_not_continuousAt⟩

/-- Strengthened irregular Darboux solution showing that the constructed triple `(φ, ψ₁, ψ₂)`
satisfies the alternative functional equation globally and fails
`Papers.arxiv_2508_17118.IsTrivialAltSolution` on every pair of nonempty open intervals
`I₁, I₂`. -/
theorem thm_darboux_example_nontrivial :
    ∃ φ ψ₁ ψ₂ : ℝ → ℝ,
      IsAltFuncEqSolution Set.univ Set.univ φ ψ₁ ψ₂ ∧
        IsDarbouxOn φ Set.univ ∧ IsDarbouxOn ψ₁ Set.univ ∧ IsDarbouxOn ψ₂ Set.univ ∧
        (∀ x, ¬ ContinuousAt φ x) ∧ (∀ x, ¬ ContinuousAt ψ₁ x) ∧ (∀ x, ¬ ContinuousAt ψ₂ x) ∧
        ∀ {I₁ I₂ : Set ℝ}, IsOpenInterval I₁ → IsOpenInterval I₂ →
          IsAltFuncEqSolution I₁ I₂ φ ψ₁ ψ₂ ∧ ¬ IsTrivialAltSolution I₁ I₂ φ ψ₁ ψ₂ := by
  refine ⟨phiFun, psi₁Fun, psi₂Fun, isAltFuncEqSolution_univ, clm_drbx2_darboux,
    clm_drbx1_darboux, clm_drbx1_neg_darboux, clm_drbx2_not_continuousAt,
    clm_drbx1_not_continuousAt, clm_drbx1_neg_not_continuousAt, fun hI₁ hI₂ ↦ ⟨?_, ?_⟩⟩
  · exact fun x _ y _ ↦ isAltFuncEqSolution_iff.mp isAltFuncEqSolution_univ x trivial y trivial
  · exact not_isTrivialAltSolution_openIntervals hI₁ hI₂

/-- Strengthened irregular Darboux solution showing that the constructed triple `(φ, ψ₁, ψ₂)`
solves the alternative functional equation globally, fails
`Papers.arxiv_2508_17118.IsTrivialAltSolution` on every pair of nonempty open intervals, and has
none of `φ`, `ψ₁`, `ψ₂` constant on any nonempty open interval. -/
theorem thm_darboux_example_not_constOn :
    ∃ φ ψ₁ ψ₂ : ℝ → ℝ,
      IsAltFuncEqSolution Set.univ Set.univ φ ψ₁ ψ₂ ∧
        IsDarbouxOn φ Set.univ ∧ IsDarbouxOn ψ₁ Set.univ ∧ IsDarbouxOn ψ₂ Set.univ ∧
        (∀ x, ¬ ContinuousAt φ x) ∧ (∀ x, ¬ ContinuousAt ψ₁ x) ∧ (∀ x, ¬ ContinuousAt ψ₂ x) ∧
        (∀ {I₁ I₂ : Set ℝ}, IsOpenInterval I₁ → IsOpenInterval I₂ →
          IsAltFuncEqSolution I₁ I₂ φ ψ₁ ψ₂ ∧ ¬ IsTrivialAltSolution I₁ I₂ φ ψ₁ ψ₂) ∧
        ∀ {I : Set ℝ}, IsOpenInterval I → ¬ ConstOn φ I ∧ ¬ ConstOn ψ₁ I ∧ ¬ ConstOn ψ₂ I := by
  refine ⟨phiFun, psi₁Fun, psi₂Fun, isAltFuncEqSolution_univ, clm_drbx2_darboux,
    clm_drbx1_darboux, clm_drbx1_neg_darboux, clm_drbx2_not_continuousAt,
    clm_drbx1_not_continuousAt, clm_drbx1_neg_not_continuousAt,
    fun hI₁ hI₂ ↦ ⟨?_, not_isTrivialAltSolution_openIntervals hI₁ hI₂⟩,
    fun hI ↦ not_constOn_openIntervals hI⟩
  exact fun x _ y _ ↦ isAltFuncEqSolution_iff.mp isAltFuncEqSolution_univ x trivial y trivial

end Papers.arxiv_2508_17118
