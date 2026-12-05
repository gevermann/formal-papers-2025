module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saveliy V. Skresanov, "On finite groups
   with exactly one noncommutator", arXiv:2509.17587 (v1), https://arxiv.org/abs/2509.17587.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Conj
public import Mathlib.GroupTheory.Commutator.Basic
public import Papers.arxiv_2509_17587.Basic
public import Papers.arxiv_2509_17587.WreathCommutator

import Papers.arxiv_2509_17587.BaseCommutators
import Papers.arxiv_2509_17587.NonIdCommutators

/-!
# Main Theorems: Finite Groups with Exactly One Noncommutator

Assembles the complete formalization of Saveliy V. Skresanov,
*"On finite groups with exactly one noncommutator"* (`arXiv:2509.17587v1`,
*Sib. Electron. Mat. Izv.* 23:1 (2026) 603–607):

## Main declarations

* `mkGMacHale_mem_commutatorSet_iff`: an element of `GMacHale` is a commutator iff it differs from
  `tNoncomm`.
* `hasUniqueNoncommutator_GMacHale` and `noncommutator_GMacHale_eq`: `GMacHale` has `tNoncomm` as
  its unique noncommutator.
* `main_theorem_GMacHale`: `|GMacHale| = 16609443840` and `HasUniqueNoncommutator GMacHale`
  (Section 1 Main Theorem).
* `question_17_76`: affirmative answer to Kourovka Question 17.76 (`|G| > 2`).
* `exists_infinitely_many_finite_unique_noncommutator` and
  `exists_infinite_bounded_exponent_unique_noncommutator`: infinite series of finite examples and
  an infinite bounded-exponent example (Section 1 Corollary).
* `hasUniqueNoncommutator_G_perm44`, `natCard_center_G_perm44`, `coe_noncommutator_G_perm44`, and
  `forall_centerConjAct_ne_GMacHale`: Section 2 degree-44 permutation model and conjugacy-action
  criterion.

## Source correspondence

* `onenoncomm.tex:38-47` — Question 17.76 & introduction lemma.
* `onenoncomm.tex:58-64` — `WreathH`, `GMacHale`, and Main Theorem.
* `onenoncomm.tex:71-96` — Corollary and bounded-exponent group.
* `onenoncomm.tex:109-137` — Section 2 `G_perm44`, center, and
  conjugacy-class criterion.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_17587

/-! ### 1. Introduction complements and non-regularity of `M22` on `Fin 22` -/

/-- Any group with a unique noncommutator has at most one element outside its derived
subgroup `[G, G]`. -/
theorem HasUniqueNoncommutator.card_compl_commutator_le_one {G : Type*} [Group G]
    (h : HasUniqueNoncommutator G) :
    Nat.card { x : G // x ∉ (commutator G : Set G) } ≤ 1 := by
  have hsub : Subsingleton { x : G // x ∉ (commutator G : Set G) } :=
    ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ by
      have hxs : x ∉ commutatorSet G := fun hm ↦
        hx (commutator_eq_closure G ▸ Subgroup.subset_closure hm)
      have hys : y ∉ commutatorSet G := fun hm ↦
        hy (commutator_eq_closure G ▸ Subgroup.subset_closure hm)
      exact Subtype.ext ((noncommutator_unique h hxs).trans (noncommutator_unique h hys).symm)⟩
  exact Finite.card_le_one_iff_subsingleton.mpr hsub

/-- The transitive degree-22 action of `M22` (`M₁₁` on 22 points) is not regular: a
nonidentity element fixes `0`. -/
theorem exists_ne_one_fix_zero_M22 : ∃ m : M22, m ≠ 1 ∧ m • (0 : Fin 22) = 0 := by
  refine ⟨g8Elem ^ 2, ?_, ?_⟩
  · intro h
    have h4 : orderOf g8Elem ∣ 2 := orderOf_dvd_of_pow_eq_one h
    rw [orderOf_g8Elem] at h4
    revert h4
    decide
  · exact (g8Elem_sq_fix_iff 0).mpr (Or.inl rfl)

/-! ### 2. Main Theorem: `GMacHale` has order `16609443840` and a unique noncommutator -/

/-- `GMacHale` is finite (of order `16609443840`). -/
instance instFiniteGMacHale : Finite GMacHale :=
  Nat.finite_of_card_ne_zero (by rw [natCard_GMacHale]; decide)

/-- An element `mkGMacHale v hv m` of `GMacHale` is a commutator iff it is not `tNoncomm`. -/
theorem mkGMacHale_mem_commutatorSet_iff (v : Fin 22 → ZMod 2) (hv : IsEvenVec v) (m : M22) :
    mkGMacHale v hv m ∈ commutatorSet GMacHale ↔ mkGMacHale v hv m ≠ tNoncomm := by
  constructor
  · intro hmem heq
    rw [heq] at hmem
    exact tNoncomm_not_mem_commutatorSet hmem
  · intro hne
    by_cases hm : m = 1
    · subst hm
      have hvne : v ≠ allOnesVec := by
        intro hveq
        apply hne
        rw [tNoncomm_def, mkGMacHale_eq_iff]
        exact ⟨hveq, rfl⟩
      exact mkGMacHale_one_mem_commutatorSet_of_ne v hv hvne
    · exact mkGMacHale_mem_commutatorSet_of_ne_one v hv hm

/-- The derived subgroup `GMacHale = [C₂ ≀ M₂₂, C₂ ≀ M₂₂]` has a unique noncommutator. -/
theorem hasUniqueNoncommutator_GMacHale : HasUniqueNoncommutator GMacHale := by
  rw [hasUniqueNoncommutator_iff]
  refine ⟨tNoncomm, tNoncomm_not_mem_commutatorSet, fun x hx ↦ ?_⟩
  obtain ⟨v, hv, m, rfl⟩ := exists_mkGMacHale x
  by_contra hne
  exact hx ((mkGMacHale_mem_commutatorSet_iff v hv m).mpr hne)

/-- The unique noncommutator of `GMacHale` is `tNoncomm = (allOnesVec, 1)`. -/
theorem noncommutator_GMacHale_eq :
    noncommutator hasUniqueNoncommutator_GMacHale = tNoncomm :=
  (noncommutator_unique hasUniqueNoncommutator_GMacHale tNoncomm_not_mem_commutatorSet).symm

/-- `GMacHale` is perfect: `[GMacHale, GMacHale] = GMacHale`. -/
theorem commutator_GMacHale_eq_top : commutator GMacHale = ⊤ :=
  hasUniqueNoncommutator_GMacHale.commutator_eq_top_of_two_lt_card
    (by rw [natCard_GMacHale]; decide)

/-- Section 1 Main Theorem: `GMacHale` has order `16609443840` and contains exactly one
noncommutator. -/
theorem main_theorem_GMacHale :
    Nat.card GMacHale = 16609443840 ∧ HasUniqueNoncommutator GMacHale :=
  ⟨natCard_GMacHale, hasUniqueNoncommutator_GMacHale⟩

/-- Affirmative answer to Kourovka Question 17.76: there exists a finite group `G` with
`|G| > 2` and a unique noncommutator. -/
theorem question_17_76 :
    ∃ (G : Type) (_ : Group G) (_ : Finite G), 2 < Nat.card G ∧ HasUniqueNoncommutator G :=
  ⟨GMacHale, inferInstance, inferInstance, by rw [natCard_GMacHale]; decide,
    hasUniqueNoncommutator_GMacHale⟩

/-! ### 3. Corollary: infinite series and infinite bounded-exponent group -/

/-- Iterated doubling of `GMacHale` produces a sequence of finite groups with strictly
increasing orders, each having a unique noncommutator. -/
theorem exists_strictMono_unique_noncommutator :
    ∃ f : ℕ → Σ G : Type, Group G,
      (∀ n, let _ : Group (f n).1 := (f n).2
        Finite (f n).1 ∧ HasUniqueNoncommutator (f n).1) ∧
      StrictMono (fun n ↦ Nat.card (f n).1) :=
  exists_strictMono_unique_noncommutator_of_seed hasUniqueNoncommutator_GMacHale
    (by rw [natCard_GMacHale]; decide)

/-- Section 1 Corollary: there are infinitely many finite groups (of arbitrarily large order)
with exactly one noncommutator. -/
theorem exists_infinitely_many_finite_unique_noncommutator :
    ∀ N : ℕ, ∃ (G : Type) (_ : Group G) (_ : Finite G),
      N < Nat.card G ∧ HasUniqueNoncommutator G :=
  exists_infinitely_many_finite_unique_noncommutator_of_seed hasUniqueNoncommutator_GMacHale
    (by rw [natCard_GMacHale]; decide)

/-- Compactness corollary (Section 1): there exists an infinite group of bounded exponent
with exactly one noncommutator. -/
theorem exists_infinite_bounded_exponent_unique_noncommutator :
    ∃ (G : Type) (_ : Group G) (e : ℕ),
      Infinite G ∧ 0 < e ∧ (∀ g : G, g ^ e = 1) ∧ HasUniqueNoncommutator G :=
  exists_infinite_bounded_exponent_unique_noncommutator_of_seed hasUniqueNoncommutator_GMacHale
    (by rw [natCard_GMacHale]; decide)

/-! ### 4. Section 2 degree-44 permutation model and conjugacy-class action -/

/-- The 4-generator degree-44 permutation group `G_perm44` has a unique noncommutator. -/
theorem hasUniqueNoncommutator_G_perm44 : HasUniqueNoncommutator G_perm44 :=
  hasUniqueNoncommutator_GMacHale.of_mulEquiv gMacHaleEquivGPerm44

/-- The unique noncommutator of `G_perm44` is the image of `tNoncomm` under
`gMacHaleEquivGPerm44`. -/
theorem noncommutator_G_perm44_eq :
    noncommutator hasUniqueNoncommutator_G_perm44 = gMacHaleEquivGPerm44 tNoncomm := by
  rw [← noncommutator_GMacHale_eq]
  exact noncommutator_mulEquiv gMacHaleEquivGPerm44 hasUniqueNoncommutator_GMacHale

/-- The center of `G_perm44` has order `2`. -/
theorem natCard_center_G_perm44 : Nat.card (Subgroup.center G_perm44) = 2 := by
  let e := gMacHaleEquivGPerm44
  let ce : Subgroup.center GMacHale ≃ Subgroup.center G_perm44 :=
    { toFun := fun x ↦ ⟨e x.1, Subgroup.mem_center_iff.mpr fun h ↦ by
        have h1 := congrArg e (Subgroup.mem_center_iff.mp x.2 (e.symm h))
        simpa only [map_mul, e.apply_symm_apply] using h1⟩
      invFun := fun y ↦ ⟨e.symm y.1, Subgroup.mem_center_iff.mpr fun g ↦ by
        have h1 := congrArg e.symm (Subgroup.mem_center_iff.mp y.2 (e g))
        simpa only [map_mul, e.symm_apply_apply] using h1⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
  rw [← Nat.card_congr ce, natCard_center_GMacHale]

/-- In the degree-44 permutation representation `G_perm44`, the unique noncommutator acts as the
product of all 22 block-internal transpositions `(0, 1)(2, 3)⋯(42, 43)`. -/
theorem coe_noncommutator_G_perm44 (i : Fin 44) :
    (noncommutator hasUniqueNoncommutator_G_perm44).1 i =
      if h : i.1 % 2 = 0 then ⟨i.1 + 1, by omega⟩ else ⟨i.1 - 1, by omega⟩ := by
  rw [noncommutator_G_perm44_eq, gMacHaleEquivGPerm44_apply, tNoncomm_def]
  obtain ⟨⟨k, b⟩, rfl⟩ := blockEquiv.surjective i
  rw [wreathHToPerm44_apply]
  cases b <;>
    simp only [mkGMacHale_right, OneMemClass.coe_one, Equiv.Perm.one_apply, mkGMacHale_left,
      allOnesVec_apply, zmod2ToC2_one, c2Gen_def, Equiv.Perm.smul_def, Equiv.swap_apply_def,
      Bool.true_eq_false, ↓reduceIte, blockEquiv_apply, Bool.toNat_false, Bool.toNat_true, add_zero]
  · rw [dite_eq_left (by omega)]
  · rw [dite_eq_right (by omega)]
    exact Fin.ext (Nat.add_sub_cancel _ 1).symm

/-- Left multiplication by `tNoncomm` acts fixed-point-freely on `ConjClasses GMacHale`. -/
theorem forall_centerConjAct_ne_GMacHale (c : ConjClasses GMacHale) :
    centerConjAct tNoncomm tNoncomm_mem_center c ≠ c :=
  (not_mem_commutatorSet_iff_forall_centerConjAct_ne tNoncomm_mem_center).mp
    tNoncomm_not_mem_commutatorSet c

/-- Left multiplication by the unique noncommutator of `G_perm44` acts fixed-point-freely on
`ConjClasses G_perm44`. -/
theorem forall_centerConjAct_ne_G_perm44 (c : ConjClasses G_perm44) :
    centerConjAct (noncommutator hasUniqueNoncommutator_G_perm44)
      hasUniqueNoncommutator_G_perm44.mem_center c ≠ c :=
  (not_mem_commutatorSet_iff_forall_centerConjAct_ne
    hasUniqueNoncommutator_G_perm44.mem_center).mp
    (noncommutator_not_mem hasUniqueNoncommutator_G_perm44) c

end Papers.arxiv_2509_17587
