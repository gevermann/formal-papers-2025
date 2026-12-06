module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialiang He, Jintao Luo, Shuguo Zhang,
   "Ramsey regularity implies no MAD families without uniformization", arXiv:2510.17399v1,
   https://arxiv.org/abs/2510.17399. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17399.Defs

import Mathlib.Data.Finset.Card

/-!
# Nonexistence of Maximal Independent Families in Good Ramsey Pointclasses

This module formalizes Theorem 3(2) of `arXiv:2510.17399v1` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`): if `Γ` is a good pointclass satisfying
`PointclassHasRamseyProperty Γ`, then no maximal independent family in Cantor space `ℕ → Bool`
or in `Descriptive.InfSubNat` belongs to `Γ`.

## Main declarations

- `altIntervals`, `continuous_altIntervals`, `altIntervals_shiftMap`: continuous alternating
  interval map on `Descriptive.InfSubNat` whose tail parity flips under `Descriptive.shiftMap`.
- `boolAtomSeq`: elementary finite Boolean intersections on `ℕ` indexed by tuples in `ℕ → Bool`.
- `finite_of_pairwise_incompatible_pairs`: finiteness principle for pairwise cross-intersecting
  disjoint `(m, k)`-tuples.
- `no_maximalIndependentCantorFamily_of_ramsey`: no `IsMaximalIndependentCantorFamily` lies in `Γ`.
- `no_maximalIndependentFamily_of_ramsey`: no `IsMaximalIndependentFamily` lies in `Γ`
  (Theorem 3(2)).

## Source correspondence

- `mybibtex.tex`:
  - Section 3, Theorem 3(2): `no_maximalIndependentCantorFamily_of_ramsey`,
    `no_maximalIndependentFamily_of_ramsey`.
-/

public section

namespace Papers.arxiv_2510_17399

/-! ### 1. Alternating-interval characteristic map -/

/-- Alternating-interval characteristic function on `Descriptive.InfSubNat`: `altIntervals z k`
is `true` iff the number of elements of `z` at most `k` is odd. -/
noncomputable def altIntervals (z : Descriptive.InfSubNat) (k : ℕ) : Bool :=
  decide (Odd ({n ∈ Finset.range (k + 1) | z.toCantor n = true}).card)

lemma altIntervals_def :
    altIntervals =
      fun z k ↦ decide (Odd ({n ∈ Finset.range (k + 1) | z.toCantor n = true}).card) :=
  (rfl)

@[simp, grind =]
lemma altIntervals_apply (z : Descriptive.InfSubNat) (k : ℕ) :
    altIntervals z k = decide (Odd ({n ∈ Finset.range (k + 1) | z.toCantor n = true}).card) :=
  (rfl)

private lemma altIntervals_zero (z : Descriptive.InfSubNat) : altIntervals z 0 = z.toCantor 0 := by
  rw [altIntervals_apply, Finset.range_one, Finset.filter_singleton]; cases z.toCantor 0 <;> simp

private lemma altIntervals_succ (z : Descriptive.InfSubNat) (k : ℕ) :
    altIntervals z (k + 1) = xor (altIntervals z k) (z.toCantor (k + 1)) := by
  rw [altIntervals_apply, altIntervals_apply, Finset.range_add_one, Finset.filter_insert]
  have hnotMem : k + 1 ∉ {n ∈ Finset.range (k + 1) | z.toCantor n = true} := by simp
  cases z.toCantor (k + 1)
  · simp
  · simp only [↓reduceIte, Finset.card_insert_of_notMem hnotMem, Nat.odd_add_one]
    by_cases hodd : Odd {n ∈ Finset.range (k + 1) | z.toCantor n = true}.card <;> simp [hodd]

/-- Each coordinate evaluation `z ↦ altIntervals z k` is continuous on `Descriptive.InfSubNat`. -/
@[continuity, fun_prop]
theorem continuous_altIntervals_apply (k : ℕ) :
    Continuous (fun z : Descriptive.InfSubNat ↦ altIntervals z k) := by
  induction k with
  | zero => simpa only [altIntervals_zero] using Descriptive.InfSubNat.continuous_toCantor_apply 0
  | succ k ih =>
    have hEq : (fun z : Descriptive.InfSubNat ↦ altIntervals z (k + 1)) =
        (fun p : Bool × Bool ↦ xor p.1 p.2) ∘
          (fun z : Descriptive.InfSubNat ↦ (altIntervals z k, z.toCantor (k + 1))) :=
      funext fun z ↦ altIntervals_succ z k
    exact hEq ▸ continuous_of_discreteTopology.comp
      (ih.prodMk (Descriptive.InfSubNat.continuous_toCantor_apply (k + 1)))

/-- The alternating-interval map `altIntervals : Descriptive.InfSubNat → (ℕ → Bool)` is
continuous. -/
@[continuity, fun_prop]
theorem continuous_altIntervals : Continuous altIntervals :=
  continuous_pi continuous_altIntervals_apply

private lemma altIntervals_eq_false_of_lt_min {z : Descriptive.InfSubNat} {k : ℕ} (hk : k < z.min) :
    altIntervals z k = false := by
  have hempty : {n ∈ Finset.range (k + 1) | z.toCantor n = true} = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun n hn ↦ by
      rw [Finset.mem_filter, Finset.mem_range, Descriptive.InfSubNat.toCantor_eq_true_iff] at hn
      exact (z.min_le hn.2).not_gt (Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp hn.1) hk)
  simp [altIntervals_apply, hempty]

/-- Above `z.min`, applying `Descriptive.shiftMap` flips the Boolean value of `altIntervals`. -/
theorem altIntervals_shiftMap (z : Descriptive.InfSubNat) {k : ℕ} (hk : z.min ≤ k) :
    altIntervals (Descriptive.shiftMap z) k = !(altIntervals z k) := by
  let S := {n ∈ Finset.range (k + 1) | z.toCantor n = true}
  let S' := {n ∈ Finset.range (k + 1) | (Descriptive.shiftMap z).toCantor n = true}
  have hS_min : z.min ∈ S := by
    rw [Finset.mem_filter, Finset.mem_range, Descriptive.InfSubNat.toCantor_eq_true_iff]
    exact ⟨Nat.lt_succ_of_le hk, z.min_mem⟩
  have hS'_eq : S' = S.erase z.min := by
    ext n; simp only [S', S, Finset.mem_erase, Finset.mem_filter, Finset.mem_range,
      Descriptive.InfSubNat.toCantor_eq_true_iff, Descriptive.mem_shiftMap_iff]; tauto
  have hiff : Odd S.card ↔ ¬ Odd S'.card := by
    rw [show S.card = S'.card + 1 from hS'_eq ▸ (Finset.card_erase_add_one hS_min).symm,
      Nat.odd_add_one, Nat.not_odd_iff_even]
  rw [altIntervals_apply, altIntervals_apply]
  change decide (Odd S'.card) = !(decide (Odd S.card))
  by_cases hodd : Odd S'.card <;> simp [hodd, hiff]

/-! ### 2. Boolean atoms and the pointclass witness sets -/

/-- Elementary Boolean intersection associated with a positive tuple `I : Fin m → (ℕ → Bool)`
and a negative tuple `J : Fin k → (ℕ → Bool)`. -/
def boolAtomSeq {m k : ℕ} (I : Fin m → (ℕ → Bool)) (J : Fin k → (ℕ → Bool)) : Set ℕ :=
  (⋂ i : Fin m, cantorToSet (I i)) ∩ (⋂ j : Fin k, (cantorToSet (J j))ᶜ)

lemma boolAtomSeq_def {m k : ℕ} (I : Fin m → (ℕ → Bool)) (J : Fin k → (ℕ → Bool)) :
    boolAtomSeq I J = (⋂ i : Fin m, cantorToSet (I i)) ∩ (⋂ j : Fin k, (cantorToSet (J j))ᶜ) :=
  (rfl)

@[simp, grind =]
lemma mem_boolAtomSeq_iff {m k : ℕ} {I : Fin m → (ℕ → Bool)} {J : Fin k → (ℕ → Bool)} {n : ℕ} :
    n ∈ boolAtomSeq I J ↔ (∀ i : Fin m, I i n = true) ∧ (∀ j : Fin k, J j n = false) := by
  simp only [boolAtomSeq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
    mem_boolToSet_iff, Bool.not_eq_true]

private def indepPiece (ℱ : Set (ℕ → Bool)) (m k K : ℕ) : Set Descriptive.InfSubNat :=
  {z : Descriptive.InfSubNat |
    ∃ (I : Fin m → (ℕ → Bool)) (J : Fin k → (ℕ → Bool)),
      (∀ i, I i ∈ ℱ) ∧ (∀ j, J j ∈ ℱ) ∧ (∀ i j, I i ≠ J j) ∧
        boolAtomSeq I J ∩ cantorToSet (altIntervals z) ⊆ Finset.range K}

private def indepPosSet (ℱ : Set (ℕ → Bool)) : Set Descriptive.InfSubNat :=
  ⋃ m : ℕ, ⋃ k : ℕ, ⋃ K : ℕ, indepPiece ℱ m k K

private def indepNegSet (ℱ : Set (ℕ → Bool)) : Set Descriptive.InfSubNat :=
  {z : Descriptive.InfSubNat |
    ∃ (m k K : ℕ) (I : Fin m → (ℕ → Bool)) (J : Fin k → (ℕ → Bool)),
      (∀ i, I i ∈ ℱ) ∧ (∀ j, J j ∈ ℱ) ∧ (∀ i j, I i ≠ J j) ∧
        boolAtomSeq I J ∩ (cantorToSet (altIntervals z))ᶜ ⊆ Finset.range K}

private lemma isGoodPointclass_iInter_fin {Γ : Pointclass.{0}} (hΓ : IsGoodPointclass Γ)
    {X : Type} [TopologicalSpace X] [PolishSpace X] :
    ∀ {m : ℕ} {A : Fin m → Set X}, (∀ i, Γ (A i)) → Γ (⋂ i : Fin m, A i)
  | 0, _, _ => by simpa only [Set.iInter_of_empty] using hΓ.univ_mem
  | m + 1, A, hA => by
    have hEq : (⋂ i : Fin (m + 1), A i) = A 0 ∩ ⋂ i : Fin m, A i.succ := by
      ext x; simp only [Set.mem_iInter, Set.mem_inter_iff, Fin.forall_fin_succ]
    exact hEq ▸ hΓ.inter_mem (hA 0) (isGoodPointclass_iInter_fin hΓ fun i ↦ hA i.succ)

private lemma indepPiece_mem_pointclass {Γ : Pointclass.{0}} (hΓ : IsGoodPointclass Γ)
    {ℱ : Set (ℕ → Bool)} (hΓℱ : Γ ℱ) (m k K : ℕ) : Γ (indepPiece ℱ m k K) := by
  let X := Descriptive.InfSubNat × ((Fin m → (ℕ → Bool)) × (Fin k → (ℕ → Bool)))
  let A₁ : Set X := ⋂ i : Fin m, (fun p : X ↦ p.2.1 i) ⁻¹' ℱ
  let A₂ : Set X := ⋂ j : Fin k, (fun p : X ↦ p.2.2 j) ⁻¹' ℱ
  let A₃ : Set X := ⋂ i : Fin m, ⋂ j : Fin k,
    (fun p : X ↦ (p.2.1 i, p.2.2 j)) ⁻¹' (Set.diagonal (ℕ → Bool))ᶜ
  let E : ℕ → Set X := fun n ↦
    (⋂ i : Fin m, (fun p : X ↦ p.2.1 i n) ⁻¹' {true}) ∩
      (⋂ j : Fin k, (fun p : X ↦ p.2.2 j n) ⁻¹' {false}) ∩
      ((fun p : X ↦ altIntervals p.1 n) ⁻¹' {true})
  let A₄ : Set X := ⋂ n : {n : ℕ // K ≤ n}, (E n.1)ᶜ
  have hA₁ : Γ A₁ := isGoodPointclass_iInter_fin hΓ fun i ↦
    hΓ.preimage_mem ((continuous_apply i).comp (continuous_fst.comp continuous_snd)) hΓℱ
  have hA₂ : Γ A₂ := isGoodPointclass_iInter_fin hΓ fun j ↦
    hΓ.preimage_mem ((continuous_apply j).comp (continuous_snd.comp continuous_snd)) hΓℱ
  have hA₃ : Γ A₃ := hΓ.isOpen_mem <| isOpen_iInter_of_finite fun i ↦
    isOpen_iInter_of_finite fun j ↦ isClosed_diagonal.isOpen_compl.preimage <|
      ((continuous_apply i).comp (continuous_fst.comp continuous_snd)).prodMk
        ((continuous_apply j).comp (continuous_snd.comp continuous_snd))
  have hE_open : ∀ n : ℕ, IsOpen (E n) := fun n ↦
    ((isOpen_iInter_of_finite fun i ↦ (isOpen_discrete {true}).preimage
      ((continuous_apply n).comp
        ((continuous_apply i).comp (continuous_fst.comp continuous_snd)))).inter
      (isOpen_iInter_of_finite fun j ↦ (isOpen_discrete {false}).preimage
        ((continuous_apply n).comp
          ((continuous_apply j).comp (continuous_snd.comp continuous_snd))))).inter
      ((isOpen_discrete {true}).preimage ((continuous_altIntervals_apply n).comp continuous_fst))
  have hA₄ : Γ A₄ := hΓ.isClosed_mem (isClosed_iInter fun n ↦ (hE_open n.1).isClosed_compl)
  have himg : Prod.fst '' (A₁ ∩ A₂ ∩ A₃ ∩ A₄) = indepPiece ℱ m k K := by
    ext z
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
      Set.mem_compl_iff, Set.mem_diagonal_iff, Set.mem_singleton_iff, Subtype.forall,
      Prod.exists, indepPiece, A₁, A₂, A₃, A₄, E]
    refine ⟨?_, ?_⟩
    · rintro ⟨z', I, J, ⟨⟨⟨hI, hJ⟩, hne⟩, hsub⟩, rfl⟩
      refine ⟨I, J, hI, hJ, hne, fun n hn ↦ ?_⟩
      rw [Set.mem_inter_iff, mem_boolAtomSeq_iff] at hn
      rw [Finset.mem_coe, Finset.mem_range]; by_contra! hKn
      exact hsub n hKn ⟨hn.1, mem_boolToSet_iff.mp hn.2⟩
    · rintro ⟨I, J, hI, hJ, hne, hsub⟩
      refine ⟨z, I, J, ⟨⟨⟨hI, hJ⟩, hne⟩, fun n hKn hmem ↦ (Nat.not_lt_of_ge hKn) ?_⟩, rfl⟩
      simpa only [Finset.mem_coe, Finset.mem_range] using
        hsub ⟨mem_boolAtomSeq_iff.mpr hmem.1, mem_boolToSet_iff.mpr hmem.2⟩
  exact himg ▸ hΓ.image_mem continuous_fst
    (hΓ.inter_mem (hΓ.inter_mem (hΓ.inter_mem hA₁ hA₂) hA₃) hA₄)

private lemma indepPosSet_mem_pointclass {Γ : Pointclass.{0}} (hΓ : IsGoodPointclass Γ)
    {ℱ : Set (ℕ → Bool)} (hΓℱ : Γ ℱ) : Γ (indepPosSet ℱ) :=
  hΓ.iUnion_mem fun m ↦ hΓ.iUnion_mem fun k ↦ hΓ.iUnion_mem fun K ↦
    indepPiece_mem_pointclass hΓ hΓℱ m k K

private lemma finite_of_ncard_ne_nat {T : Set ℕ} (h : Cardinal.mk T ≠ Cardinal.mk ℕ) :
    T.Finite := by
  by_contra hinf; rw [Set.not_finite] at hinf
  exact h (le_antisymm (Cardinal.mk_set_le T)
    (Cardinal.mk_nat ▸ Cardinal.infinite_iff.mp (Set.infinite_coe_iff.mpr hinf)))

private lemma exists_finset_to_tuples {ℱ : Set (ℕ → Bool)} {A B : Finset (Set ℕ)}
    (hA : (A : Set (Set ℕ)) ⊆ cantorToSet '' ℱ) (hB : (B : Set (Set ℕ)) ⊆ cantorToSet '' ℱ)
    (hdisj : Disjoint A B) :
    ∃ (I : Fin A.card → (ℕ → Bool)) (J : Fin B.card → (ℕ → Bool)),
      (∀ i, I i ∈ ℱ) ∧ (∀ j, J j ∈ ℱ) ∧ (∀ i j, I i ≠ J j) ∧
        boolAtomSeq I J = (⋂ X ∈ A, X) ∩ (⋂ Y ∈ B, Yᶜ) := by
  classical
  let eA : A ≃ Fin A.card := Fintype.equivFinOfCardEq (Fintype.card_coe A)
  let eB : B ≃ Fin B.card := Fintype.equivFinOfCardEq (Fintype.card_coe B)
  choose f hfℱ hfc using fun a : A ↦ hA a.2
  choose g hgℱ hgc using fun b : B ↦ hB b.2
  refine ⟨fun i ↦ f (eA.symm i), fun j ↦ g (eB.symm j),
    fun i ↦ hfℱ _, fun j ↦ hgℱ _, fun i j hEq ↦ ?_, ?_⟩
  · have hset : (eA.symm i).1 = (eB.symm j).1 := by
      rw [← hfc (eA.symm i), ← hgc (eB.symm j)]; exact congrArg boolToSet hEq
    exact Finset.disjoint_left.mp hdisj (eA.symm i).2 (hset ▸ (eB.symm j).2)
  · ext n; simp only [boolAtomSeq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
    refine ⟨fun ⟨hI, hJ⟩ ↦ ⟨fun X hXA ↦ by simpa [hfc] using hI (eA ⟨X, hXA⟩),
        fun Y hYB ↦ by simpa [hgc] using hJ (eB ⟨Y, hYB⟩)⟩,
      fun ⟨hA', hB'⟩ ↦ ⟨fun i ↦ by rw [hfc]; exact hA' _ (eA.symm i).2,
        fun j ↦ by rw [hgc]; exact hB' _ (eB.symm j).2⟩⟩

private lemma indepPosSet_union_indepNegSet {ℱ : Set (ℕ → Bool)}
    (hℱ : IsMaximalIndependentCantorFamily ℱ) (z : Descriptive.InfSubNat) :
    z ∈ indepPosSet ℱ ∨ z ∈ indepNegSet ℱ := by
  have hmax : Maximal Set.IsIndependentFamily (cantorToSet '' ℱ) :=
    isMaximalIndependentCantorFamily_iff.mp hℱ
  let S : Set ℕ := cantorToSet (altIntervals z)
  by_cases hS : S ∈ cantorToSet '' ℱ
  · left; rcases hS with ⟨x, hxℱ, hxS⟩
    refine Set.mem_iUnion.mpr ⟨0, Set.mem_iUnion.mpr ⟨1, Set.mem_iUnion.mpr
      ⟨0, Fin.elim0, fun _ ↦ x, fun i ↦ i.elim0, fun _ ↦ hxℱ, fun i ↦ i.elim0, ?_⟩⟩⟩
    have hempty : boolAtomSeq Fin.elim0 (fun _ : Fin 1 ↦ x) ∩ S = ∅ := by
      ext n; simp [boolAtomSeq, hxS]
    exact hempty ▸ Set.empty_subset _
  · have hnotInd : ¬ Set.IsIndependentFamily (insert S (cantorToSet '' ℱ)) := fun hInd ↦
      hS (hmax.le_of_ge hInd (Set.subset_insert _ _) (Set.mem_insert _ _))
    rw [Set.isIndependentFamily_iff] at hnotInd; push Not at hnotInd
    obtain ⟨A, B, hAsub, hBsub, hdisj, hcard⟩ := hnotInd
    have hfin : ((⋂ X ∈ A, X) ∩ (⋂ Y ∈ B, Yᶜ) : Set ℕ).Finite := finite_of_ncard_ne_nat hcard
    have hsubK : (⋂ X ∈ A, X) ∩ (⋂ Y ∈ B, Yᶜ) ⊆ Finset.range (hfin.toFinset.sup id + 1) :=
      fun n hn ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hn))))
    classical
    have herase : ∀ C : Finset (Set ℕ), (C : Set (Set ℕ)) ⊆ insert S (cantorToSet '' ℱ) →
        ((C.erase S : Finset (Set ℕ)) : Set (Set ℕ)) ⊆ cantorToSet '' ℱ := fun C hC X hX ↦ by
      rw [Finset.mem_coe, Finset.mem_erase] at hX
      exact (Set.mem_insert_iff.mp (hC hX.2)).resolve_left hX.1
    have hA'sub := herase A hAsub; have hB'sub := herase B hBsub
    obtain ⟨I, J, hI, hJ, hne, hEq⟩ := exists_finset_to_tuples hA'sub hB'sub
      (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _))
    by_cases hSA : S ∈ A
    · have hinter : (⋂ X ∈ A, X) ∩ (⋂ Y ∈ B, Yᶜ) = boolAtomSeq I J ∩ S := by
        rw [hEq, Finset.erase_eq_of_notMem (Finset.disjoint_left.mp hdisj hSA)]
        ext n; simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_erase, ne_eq]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨fun X hX ↦ h1 X hX.2, h2⟩, h1 S hSA⟩,
          fun ⟨⟨h1, h2⟩, hS'⟩ ↦ ⟨fun X hX ↦ if h : X = S then h ▸ hS' else h1 X ⟨h, hX⟩, h2⟩⟩
      left; exact Set.mem_iUnion.mpr ⟨(A.erase S).card, Set.mem_iUnion.mpr
        ⟨(B.erase S).card, Set.mem_iUnion.mpr ⟨hfin.toFinset.sup id + 1, I, J, hI, hJ, hne,
          show boolAtomSeq I J ∩ S ⊆ Finset.range (hfin.toFinset.sup id + 1) from
            hinter ▸ hsubK⟩⟩⟩
    · by_cases hSB : S ∈ B
      · have hinter : (⋂ X ∈ A, X) ∩ (⋂ Y ∈ B, Yᶜ) = boolAtomSeq I J ∩ Sᶜ := by
          rw [hEq, Finset.erase_eq_of_notMem hSA]
          ext n; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
            Finset.mem_erase, ne_eq]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, fun Y hY ↦ h2 Y hY.2⟩, h2 S hSB⟩,
            fun ⟨⟨h1, h2⟩, hS'⟩ ↦ ⟨h1, fun Y hY ↦ if h : Y = S then h ▸ hS' else h2 Y ⟨h, hY⟩⟩⟩
        right; exact ⟨(A.erase S).card, (B.erase S).card, hfin.toFinset.sup id + 1,
          I, J, hI, hJ, hne,
          show boolAtomSeq I J ∩ Sᶜ ⊆ Finset.range (hfin.toFinset.sup id + 1) from hinter ▸ hsubK⟩
      · exact False.elim ((hmax.prop.infinite_inter_compl
          (Finset.erase_eq_of_notMem hSA ▸ hA'sub)
          (Finset.erase_eq_of_notMem hSB ▸ hB'sub) hdisj) hfin)

private lemma mem_indepNegSet_iff_shiftMap_mem_indepPosSet (ℱ : Set (ℕ → Bool))
    (z : Descriptive.InfSubNat) :
    z ∈ indepNegSet ℱ ↔ Descriptive.shiftMap z ∈ indepPosSet ℱ := by
  have hshift_iff : ∀ n : ℕ, n ∈ cantorToSet (altIntervals (Descriptive.shiftMap z)) ↔
      z.min ≤ n ∧ n ∉ cantorToSet (altIntervals z) := fun n ↦ by
    simp only [mem_boolToSet_iff, Bool.not_eq_true]
    by_cases hn : z.min ≤ n
    · rw [altIntervals_shiftMap z hn]; cases altIntervals z n <;> simp [hn]
    · rw [altIntervals_eq_false_of_lt_min ((Nat.lt_of_not_ge hn).trans
        (Descriptive.min_lt_min_shiftMap z))]
      simp [hn]
  simp only [indepNegSet, indepPosSet, indepPiece, Set.mem_iUnion, Set.mem_ofPred_eq]
  refine ⟨fun ⟨m, k, K, I, J, hI, hJ, hne, hsub⟩ ↦ ⟨m, k, max K z.min, I, J, hI, hJ, hne, ?_⟩,
      fun ⟨m, k, K, I, J, hI, hJ, hne, hsub⟩ ↦ ⟨m, k, max K z.min, I, J, hI, hJ, hne, ?_⟩⟩ <;>
    intro n ⟨hn1, hn2⟩ <;> rw [Finset.mem_coe, Finset.mem_range]
  · exact lt_of_lt_of_le (Finset.mem_range.mp (hsub ⟨hn1, ((hshift_iff n).mp hn2).2⟩))
      (le_max_left _ _)
  · by_cases hn : z.min ≤ n
    · exact lt_of_lt_of_le (Finset.mem_range.mp (hsub ⟨hn1, (hshift_iff n).mpr ⟨hn, hn2⟩⟩))
        (le_max_left _ _)
    · exact lt_of_lt_of_le (Nat.lt_of_not_ge hn) (le_max_right _ _)

/-! ### 3. Combinatorial elimination for incompatible `(m, k)`-tuples -/

private lemma not_infinite_of_pairwise_incompatible_pairs {α : Type*} :
    ∀ (n : ℕ) {β : Type*} [Infinite β] {m k : ℕ}, m + k = n →
      ∀ (I : β → Fin m → α) (J : β → Fin k → α), (∀ s i j, I s i ≠ J s j) →
        (∀ s t : β, s ≠ t → (∃ i j, I s i = J t j) ∨ (∃ i j, I t i = J s j)) → False
  | _, β, _, 0, _, _, _, _, _, hcross =>
    let ⟨s, t, hst⟩ := exists_pair_ne β
    (hcross s t hst).elim (fun ⟨i, _, _⟩ ↦ i.elim0) (fun ⟨i, _, _⟩ ↦ i.elim0)
  | _, β, _, _ + 1, 0, _, _, _, _, hcross =>
    let ⟨s, t, hst⟩ := exists_pair_ne β
    (hcross s t hst).elim (fun ⟨_, j, _⟩ ↦ j.elim0) (fun ⟨_, j, _⟩ ↦ j.elim0)
  | 0, _, _, _ + 1, _ + 1, hmk, _, _, _, _ => by omega
  | n + 1, β, _, m' + 1, k' + 1, hmk, I, J, hdisj, hcross => by
    classical
    let s₀ : β := Classical.arbitrary β
    let β' := {s : β // s ≠ s₀}
    have _ : Infinite β' := Set.infinite_coe_iff.mpr <|
      (show (Set.univ \ {s₀} : Set β) = {s : β | s ≠ s₀} by ext s; simp) ▸
        Set.infinite_univ.sdiff (Set.finite_singleton s₀)
    have htag : ∀ s : β', ∃ c : Fin (m' + 1) ⊕ Fin (k' + 1), match c with
        | Sum.inl i₀ => ∃ j, J s.1 j = I s₀ i₀
        | Sum.inr j₀ => ∃ i, I s.1 i = J s₀ j₀ := fun s ↦ by
      rcases hcross s.1 s₀ s.2 with ⟨i, j, hij⟩ | ⟨i, j, hij⟩
      · exact ⟨Sum.inr j, i, hij⟩
      · exact ⟨Sum.inl i, j, hij.symm⟩
    choose tag htag_spec using htag
    obtain ⟨c, _⟩ := Finite.exists_infinite_fiber tag
    let β'' := tag ⁻¹' {c}
    have hne_val : ∀ {u v : β''}, u ≠ v → u.1.1 ≠ v.1.1 := fun huv h ↦
      huv (Subtype.ext (Subtype.ext h))
    cases c with
    | inl i₀ =>
      choose j₀ hj₀ using fun u : β'' ↦ Set.mem_preimage.mp u.2 ▸ htag_spec u.1
      refine not_infinite_of_pairwise_incompatible_pairs n (β := β'') (by omega)
        (fun u ↦ I u.1.1) (fun u j ↦ J u.1.1 ((j₀ u).succAbove j))
        (fun u i j ↦ hdisj u.1.1 i _) (fun u v huv ↦ ?_)
      rcases hcross u.1.1 v.1.1 (hne_val huv) with ⟨i, j, hij⟩ | ⟨i, j, hij⟩
      · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq (x := j) (y := j₀ v) fun hEq ↦
          hdisj u.1.1 i (j₀ u) (by rw [hij, hEq, hj₀ v, ← hj₀ u])
        exact Or.inl ⟨i, j', hij⟩
      · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq (x := j) (y := j₀ u) fun hEq ↦
          hdisj v.1.1 i (j₀ v) (by rw [hij, hEq, hj₀ u, ← hj₀ v])
        exact Or.inr ⟨i, j', hij⟩
    | inr j₀ =>
      choose i₀ hi₀ using fun u : β'' ↦ Set.mem_preimage.mp u.2 ▸ htag_spec u.1
      refine not_infinite_of_pairwise_incompatible_pairs n (β := β'') (by omega)
        (fun u i ↦ I u.1.1 ((i₀ u).succAbove i)) (fun u ↦ J u.1.1)
        (fun u i j ↦ hdisj u.1.1 _ j) (fun u v huv ↦ ?_)
      rcases hcross u.1.1 v.1.1 (hne_val huv) with ⟨i, j, hij⟩ | ⟨i, j, hij⟩
      · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq (x := i) (y := i₀ u) fun hEq ↦
          hdisj v.1.1 (i₀ v) j (by rw [← hij, hEq, hi₀ u, hi₀ v])
        exact Or.inl ⟨i', j, hij⟩
      · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq (x := i) (y := i₀ v) fun hEq ↦
          hdisj u.1.1 (i₀ u) j (by rw [← hij, hEq, hi₀ v, hi₀ u])
        exact Or.inr ⟨i', j, hij⟩

/-- Any subset `S` admitting disjoint `(m, k)`-tuples `(I s, J s)` whose pairs cross-intersect
for all distinct `s ≠ t` in `S` must be finite. -/
theorem finite_of_pairwise_incompatible_pairs {α β : Type*} {m k : ℕ} {S : Set β}
    (I : S → Fin m → α) (J : S → Fin k → α)
    (hdisj : ∀ s i j, I s i ≠ J s j)
    (hcross : ∀ s t : S, s ≠ t → (∃ i j, I s i = J t j) ∨ (∃ i j, I t i = J s j)) :
    S.Finite := by_contra fun hinf ↦
  have _ : Infinite S := Set.infinite_coe_iff.mpr (Set.not_finite.mp hinf)
  not_infinite_of_pairwise_incompatible_pairs (m + k) rfl I J hdisj hcross

/-! ### 4. Dyadic interval blocks and Theorem 3(2) -/

private def dyadicBlock (r j : ℕ) : ℕ := (2 * j + 1) * 2 ^ r

private lemma dyadicBlock_injective :
    ∀ {r₁ r₂ j₁ j₂ : ℕ}, dyadicBlock r₁ j₁ = dyadicBlock r₂ j₂ → r₁ = r₂ ∧ j₁ = j₂
  | 0, 0, _, _, h => by simp only [dyadicBlock, pow_zero, mul_one] at h; exact ⟨rfl, by omega⟩
  | 0, _ + 1, _, _, h => by
    have hm := congrArg (· % 2) h; simp only [dyadicBlock, pow_zero, mul_one, pow_succ,
      ← mul_assoc, Nat.mul_mod_left] at hm; omega
  | _ + 1, 0, _, _, h => by
    have hm := congrArg (· % 2) h; simp only [dyadicBlock, pow_zero, mul_one, pow_succ,
      ← mul_assoc, Nat.mul_mod_left] at hm; omega
  | _ + 1, _ + 1, _, _, h => by
    simp only [dyadicBlock, pow_succ, ← mul_assoc] at h
    obtain ⟨hr, hj⟩ := dyadicBlock_injective (Nat.mul_right_cancel (by decide : 0 < 2) h)
    exact ⟨congrArg Nat.succ hr, hj⟩

private def pairBlockIdx (r n : ℕ) : ℕ := 2 * dyadicBlock r (n / 2) + n % 2

private lemma strictMono_pairBlockIdx (r : ℕ) : StrictMono (pairBlockIdx r) := by
  intro m n hmn; simp only [pairBlockIdx]
  by_cases hdiv : m / 2 = n / 2
  · rw [hdiv]; exact Nat.add_lt_add_left (by omega) _
  · set a := dyadicBlock r (m / 2); set b := dyadicBlock r (n / 2)
    have hlt : m / 2 < n / 2 := lt_of_le_of_ne (Nat.div_le_div_right hmn.le) hdiv
    have hmul : a + 1 ≤ b := by
      have hp : 0 < 2 ^ r := pow_pos (by decide) r
      have h2m : 2 * (m / 2) + 1 + 1 ≤ 2 * (n / 2) + 1 := by omega
      change (2 * (m / 2) + 1) * 2 ^ r + 1 ≤ (2 * (n / 2) + 1) * 2 ^ r; nlinarith
    have hm2 : m % 2 < 2 := Nat.mod_lt m (by decide)
    omega

private lemma downward_closed_finset_eq_range {I : Finset ℕ}
    (hdown : ∀ a ∈ I, ∀ b < a, b ∈ I) : I = Finset.range I.card := by
  have hcard : I.card ∉ I := fun hmem ↦ by
    have hle := Finset.card_le_card fun b hb ↦ (Nat.lt_succ_iff_lt_or_eq.mp
      (Finset.mem_range.mp hb)).elim (hdown _ hmem _) (fun h ↦ h ▸ hmem)
    rw [Finset.card_range] at hle; omega
  refine Finset.eq_of_subset_of_card_le (fun a ha ↦ Finset.mem_range.mpr ?_) (by simp)
  by_contra! hle
  exact hle.eq_or_lt.elim (fun h ↦ hcard (h ▸ ha)) (fun hlt ↦ hcard (hdown a ha _ hlt))

private lemma altIntervals_block_false_iff {w Z₀ : Descriptive.InfSubNat} {s₀ : Finset ℕ}
    (hs₀_odd : Odd s₀.card) (hs₀Z : Descriptive.FinsetLtInfSub s₀ Z₀) (r : ℕ) {k : ℕ}
    (hk : (s₀.image w.enum).sup id ≤ k) :
    let u := Descriptive.InfSubNat.ofStrictMono (fun n ↦ Z₀.enum (pairBlockIdx r n))
      (Z₀.strictMono_enum.comp (strictMono_pairBlockIdx r))
    let z := Descriptive.infSubCubeMap w (Descriptive.InfSubNat.appendFinset s₀ u)
    altIntervals z k = false →
      ∃ j : ℕ, w.enum (Z₀.enum (2 * dyadicBlock r j)) ≤ k ∧
        k < w.enum (Z₀.enum (2 * dyadicBlock r j + 1)) := by
  intro u z hfalse
  let s₀' := s₀.image w.enum
  let f : ℕ → ℕ := fun n ↦ w.enum (Z₀.enum (pairBlockIdx r n))
  have hf_strict : StrictMono f :=
    w.strictMono_enum.comp (Z₀.strictMono_enum.comp (strictMono_pairBlockIdx r))
  have hu_sub : (u : Set ℕ) ⊆ (Z₀ : Set ℕ) := by rintro _ ⟨i, rfl⟩; exact Z₀.enum_mem _
  let F := {n ∈ Finset.range (k + 1) | (Descriptive.infSubCubeMap w u).toCantor n = true}
  let S := {n ∈ Finset.range (k + 1) | z.toCantor n = true}
  have hS_eq : S = s₀' ∪ F := by
    ext n; simp only [S, s₀', F, Finset.mem_union, Finset.mem_filter, Finset.mem_range,
      Finset.mem_image, Descriptive.InfSubNat.toCantor_eq_true_iff,
      Descriptive.mem_infSubCubeMap_iff, z]
    refine ⟨fun ⟨hnk, a, ha, hEq⟩ ↦
        (Descriptive.InfSubNat.mem_appendFinset_iff.mp ha).elim
          (fun has ↦ Or.inl ⟨a, has, hEq⟩) (fun hau ↦ Or.inr ⟨hnk, a, hau, hEq⟩), ?_⟩
    rintro (⟨a, has, rfl⟩ | ⟨hnk, a, hau, rfl⟩)
    · exact ⟨Nat.lt_succ_of_le ((Finset.le_sup (f := id)
          (Finset.mem_image_of_mem _ has)).trans hk), a,
        Descriptive.InfSubNat.mem_appendFinset_iff.mpr (Or.inl has), rfl⟩
    · exact ⟨hnk, a, Descriptive.InfSubNat.mem_appendFinset_iff.mpr (Or.inr hau), rfl⟩
  have hdisj : Disjoint s₀' F := Finset.disjoint_left.mpr fun _ ha hb ↦ by
    obtain ⟨a, has, rfl⟩ := Finset.mem_image.mp ha
    rw [Finset.mem_filter, Descriptive.InfSubNat.toCantor_eq_true_iff,
      Descriptive.mem_infSubCubeMap_iff] at hb
    obtain ⟨b, hbu, hEq⟩ := hb.2
    exact (hs₀Z.mono_right hu_sub a has b hbu).ne (w.enum_injective hEq.symm)
  have hS_not_odd : ¬ Odd S.card := by
    rwa [altIntervals_apply, decide_eq_false_iff_not] at hfalse
  have hF_odd : Odd F.card := by
    rw [hS_eq, Finset.card_union_of_disjoint hdisj] at hS_not_odd
    have hs₀'_odd : Odd s₀'.card := by rwa [Finset.card_image_of_injective _ w.enum_injective]
    exact Nat.not_even_iff_odd.mp fun hFeven ↦ hS_not_odd (hs₀'_odd.add_even hFeven)
  let I := {i ∈ Finset.range (k + 1) | f i ≤ k}
  have hI_img : I.image f = F := by
    ext n; simp only [I, F, Finset.mem_image, Finset.mem_filter, Finset.mem_range,
      Descriptive.InfSubNat.toCantor_eq_true_iff, Descriptive.mem_infSubCubeMap_iff,
      Descriptive.InfSubNat.coe_ofStrictMono, u]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, ⟨_, hfi⟩, rfl⟩
      exact ⟨Nat.lt_succ_of_le hfi, Z₀.enum (pairBlockIdx r i), ⟨i, rfl⟩, rfl⟩
    · rintro ⟨hnk, _, ⟨i, rfl⟩, rfl⟩
      have hfi : f i ≤ k := Nat.lt_succ_iff.mp hnk
      exact ⟨i, ⟨Nat.lt_succ_of_le ((hf_strict.id_le i).trans hfi), hfi⟩, rfl⟩
  have hI_range : I = Finset.range I.card := downward_closed_finset_eq_range fun a ha b hba ↦ by
    rw [Finset.mem_filter, Finset.mem_range] at ha ⊢
    exact ⟨hba.trans ha.1, (hf_strict hba).le.trans ha.2⟩
  obtain ⟨j, hj⟩ := show Odd I.card by
    rwa [← hI_img, Finset.card_image_of_injective _ hf_strict.injective] at hF_odd
  have h2j_mem : 2 * j ∈ I := hI_range.symm ▸ Finset.mem_range.mpr (by omega)
  have hlo : f (2 * j) ≤ k := (Finset.mem_filter.mp h2j_mem).2
  have hhi : k < f (2 * j + 1) := by
    by_contra! hle
    have hmem : 2 * j + 1 ∈ I := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((hf_strict.id_le _).trans hle)), hle⟩
    rw [hI_range, Finset.mem_range] at hmem; omega
  exact ⟨j, by simpa [f, pairBlockIdx] using hlo,
    by simpa [f, pairBlockIdx, Nat.mul_add_div (by decide : 0 < 2)] using hhi⟩

private lemma exists_odd_ellentuck_extension {s : Finset ℕ} {Z : Descriptive.InfSubNat}
    (hsZ : Descriptive.FinsetLtInfSub s Z) :
    ∃ (s₀ : Finset ℕ) (Z₀ : Descriptive.InfSubNat), Odd s₀.card ∧
      Descriptive.FinsetLtInfSub s₀ Z₀ ∧
      Descriptive.ellentuckSet s₀ Z₀ ⊆ Descriptive.ellentuckSet s Z := by
  by_cases hodd : Odd s.card
  · exact ⟨s, Z, hodd, hsZ, Set.Subset.rfl⟩
  · have hnotMem : Z.enum 0 ∉ s := fun hmem ↦
      (hsZ (Z.enum 0) hmem (Z.enum 0) (Z.enum_mem 0)).false
    refine ⟨insert (Z.enum 0) s, Z.dropUpTo (Z.enum 0),
      Finset.card_insert_of_notMem hnotMem ▸ Nat.odd_add_one.mpr hodd, ?_, fun X hX ↦ ?_⟩
    · simp only [Descriptive.finsetLtInfSub_iff, Finset.mem_insert,
        Descriptive.InfSubNat.mem_dropUpTo_iff]
      rintro a (rfl | has) b ⟨hbZ, hlt⟩ <;> [exact hlt; exact hsZ a has b hbZ]
    · rw [Descriptive.mem_ellentuckSet_iff] at hX ⊢
      have hinit : Descriptive.IsNatInitialSegment s (insert (Z.enum 0) s : Finset ℕ) := by
        refine Or.inr ⟨Z.enum 0, Finset.mem_coe.mpr (Finset.mem_insert_self _ _),
          Set.ext fun n ↦ ?_⟩
        simp only [Finset.mem_coe, Finset.mem_insert, Set.mem_ofPred_eq]
        exact ⟨fun hn ↦ ⟨Or.inr hn, hsZ n hn (Z.enum 0) (Z.enum_mem 0)⟩,
          fun ⟨h, hlt⟩ ↦ h.elim (fun hEq ↦ False.elim (lt_irrefl _ (hEq ▸ hlt))) id⟩
      refine ⟨hinit.trans hX.1, fun n ⟨hnX, hns⟩ ↦ ?_⟩
      by_cases hn0 : n = Z.enum 0
      · exact hn0 ▸ Z.enum_mem 0
      · exact (hX.2 ⟨hnX, by simpa [hn0] using hns⟩).1

private lemma cross_of_finite_boolAtomSeq_inter {ℱ : Set (ℕ → Bool)}
    (hℱ : Set.IsIndependentFamily (cantorToSet '' ℱ)) {m k : ℕ}
    {I₁ I₂ : Fin m → (ℕ → Bool)} {J₁ J₂ : Fin k → (ℕ → Bool)}
    (hI₁ : ∀ i, I₁ i ∈ ℱ) (hJ₁ : ∀ j, J₁ j ∈ ℱ) (hIJ₁ : ∀ i j, I₁ i ≠ J₁ j)
    (hI₂ : ∀ i, I₂ i ∈ ℱ) (hJ₂ : ∀ j, J₂ j ∈ ℱ) (hIJ₂ : ∀ i j, I₂ i ≠ J₂ j)
    (hfin : (boolAtomSeq I₁ J₁ ∩ boolAtomSeq I₂ J₂).Finite) :
    (∃ i j, I₁ i = J₂ j) ∨ (∃ i j, I₂ i = J₁ j) := by
  classical
  let A : Finset (Set ℕ) := Finset.univ.image (fun i ↦ cantorToSet (I₁ i)) ∪
    Finset.univ.image (fun i ↦ cantorToSet (I₂ i))
  let B : Finset (Set ℕ) := Finset.univ.image (fun j ↦ cantorToSet (J₁ j)) ∪
    Finset.univ.image (fun j ↦ cantorToSet (J₂ j))
  have hA : (A : Set (Set ℕ)) ⊆ cantorToSet '' ℱ := fun X hX ↦ by
    simp only [A, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_union, Set.mem_range] at hX
    rcases hX with ⟨i, rfl⟩ | ⟨i, rfl⟩
    exacts [Set.mem_image_of_mem _ (hI₁ i), Set.mem_image_of_mem _ (hI₂ i)]
  have hB : (B : Set (Set ℕ)) ⊆ cantorToSet '' ℱ := fun Y hY ↦ by
    simp only [B, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_union, Set.mem_range] at hY
    rcases hY with ⟨j, rfl⟩ | ⟨j, rfl⟩
    exacts [Set.mem_image_of_mem _ (hJ₁ j), Set.mem_image_of_mem _ (hJ₂ j)]
  have hinter : (⋂ X ∈ A, X) ∩ (⋂ Y ∈ B, Yᶜ) = boolAtomSeq I₁ J₁ ∩ boolAtomSeq I₂ J₂ := by
    ext n; simp only [A, B, boolAtomSeq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
      Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hA', hB'⟩ ↦ ⟨⟨fun i ↦ hA' _ (Or.inl ⟨i, rfl⟩), fun j ↦ hB' _ (Or.inl ⟨j, rfl⟩)⟩,
        ⟨fun i ↦ hA' _ (Or.inr ⟨i, rfl⟩), fun j ↦ hB' _ (Or.inr ⟨j, rfl⟩)⟩⟩,
      fun ⟨⟨hI₁', hJ₁'⟩, ⟨hI₂', hJ₂'⟩⟩ ↦ ⟨?_, ?_⟩⟩
    · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> [exact hI₁' i; exact hI₂' i]
    · rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩) <;> [exact hJ₁' j; exact hJ₂' j]
  obtain ⟨S, hSA, hSB⟩ := Finset.not_disjoint_iff.mp fun hdisj ↦
    hfin.not_infinite (hinter ▸ hℱ.infinite_inter_compl hA hB hdisj)
  simp only [A, B, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hSA hSB
  rcases hSA with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases hSB with ⟨j, hEq⟩ | ⟨j, hEq⟩
  exacts [False.elim (hIJ₁ i j (boolToSet_injective hEq.symm)),
    Or.inl ⟨i, j, boolToSet_injective hEq.symm⟩,
    Or.inr ⟨i, j, boolToSet_injective hEq.symm⟩,
    False.elim (hIJ₂ i j (boolToSet_injective hEq.symm))]

/-- **Theorem 3(2) (Cantor-space form)**: If `Γ` is a good pointclass such that every set in
`Γ` on `Descriptive.InfSubNat` has the Ramsey property, then no maximal independent family in
Cantor space `ℕ → Bool` belongs to `Γ`. -/
theorem no_maximalIndependentCantorFamily_of_ramsey {Γ : Pointclass.{0}}
    (hΓ : IsGoodPointclass Γ) (hR : PointclassHasRamseyProperty Γ)
    (ℱ : Set (ℕ → Bool)) (hℱ : IsMaximalIndependentCantorFamily ℱ) : ¬ Γ ℱ := by
  intro hΓℱ
  have hmax : Maximal Set.IsIndependentFamily (cantorToSet '' ℱ) :=
    isMaximalIndependentCantorFamily_iff.mp hℱ
  obtain ⟨w, hw⟩ := hasRamseyProperty_iff.mp
    ((pointclassHasRamseyProperty_iff.mp hR) _ (indepPosSet_mem_pointclass hΓ hΓℱ))
  have hw_sub : Descriptive.infSubCube w ⊆ indepPosSet ℱ := hw.resolve_right fun hdisj ↦
    (indepPosSet_union_indepNegSet hℱ w).elim
      (Set.disjoint_left.mp hdisj (Descriptive.self_mem_infSubCube w))
      (fun hneg ↦ Set.disjoint_left.mp hdisj
        (Descriptive.mem_infSubCube_iff.mpr (Descriptive.shiftMap_subset w))
        ((mem_indepNegSet_iff_shiftMap_mem_indepPosSet ℱ w).mp hneg))
  let decode : ℕ → ℕ × ℕ × ℕ := fun n ↦ (n.unpair.1, n.unpair.2.unpair.1, n.unpair.2.unpair.2)
  let Q : ℕ → Set Descriptive.InfSubNat := fun n ↦
    Descriptive.infSubCubeMap w ⁻¹' indepPiece ℱ (decode n).1 (decode n).2.1 (decode n).2.2
  have hQ_cr : ∀ n, Descriptive.IsCompletelyRamsey (Q n) := fun n ↦
    hΓ.isCompletelyRamsey_of_pointclassHasRamseyProperty hR
      (hΓ.preimage_mem (Descriptive.continuous_infSubCubeMap w)
        (indepPiece_mem_pointclass hΓ hΓℱ _ _ _))
  have hQ_cover : (⋃ n : ℕ, Q n) = Set.univ := Set.eq_univ_of_forall fun X ↦ by
    have hmem := hw_sub (Descriptive.infSubCubeMap_mem_infSubCube w X)
    simp only [indepPosSet, Set.mem_iUnion] at hmem
    obtain ⟨m, k, K, hK⟩ := hmem
    exact Set.mem_iUnion.mpr ⟨Nat.pair m (Nat.pair k K), by simpa [Q, decode, Nat.unpair_pair]⟩
  have ⟨n₀, hn₀⟩ : ∃ n, ¬ Descriptive.IsRamseyNull (Q n) := by
    by_contra! hall
    exact Descriptive.not_isRamseyNull_univ (hQ_cover ▸ Descriptive.IsRamseyNull.iUnion hall)
  rw [Descriptive.isRamseyNull_iff] at hn₀; push Not at hn₀
  obtain ⟨s, Y, hsY, hY⟩ := hn₀; obtain ⟨Z, hZY, hZ⟩ := hQ_cr n₀ s Y hsY
  have hZ_sub : Descriptive.ellentuckSet s Z ⊆ Q n₀ := hZ.resolve_right (hY Z hZY)
  obtain ⟨s₀, Z₀, hs₀_odd, hs₀Z, hs₀_sub⟩ := exists_odd_ellentuck_extension (hsY.mono_right hZY)
  let u : ℕ → Descriptive.InfSubNat := fun r ↦ Descriptive.InfSubNat.ofStrictMono
    (fun i ↦ Z₀.enum (pairBlockIdx r i)) (Z₀.strictMono_enum.comp (strictMono_pairBlockIdx r))
  let y : ℕ → Descriptive.InfSubNat := fun r ↦ Descriptive.InfSubNat.appendFinset s₀ (u r)
  have hy_mem : ∀ r : ℕ, y r ∈ Descriptive.ellentuckSet s Z := fun r ↦ by
    have hu_sub : (u r : Set ℕ) ⊆ (Z₀ : Set ℕ) := by rintro _ ⟨i, rfl⟩; exact Z₀.enum_mem _
    exact hs₀_sub (Descriptive.ellentuckSet_mono_right s₀ hu_sub
      (Descriptive.appendFinset_mem_ellentuckSet (hs₀Z.mono_right hu_sub)))
  choose I J hIℱ hJℱ hIJ_ne hIJ_sub using fun r ↦ hZ_sub (hy_mem r)
  let M₀ := (s₀.image w.enum).sup id
  have hcover_alt : ∀ {r t : ℕ}, r ≠ t → ∀ n ≥ M₀,
      n ∈ cantorToSet (altIntervals (Descriptive.infSubCubeMap w (y r))) ∨
        n ∈ cantorToSet (altIntervals (Descriptive.infSubCubeMap w (y t))) := by
    intro r t hrt n hnM₀; by_contra! hnot
    obtain ⟨j₁, hj₁_lo, hj₁_hi⟩ := altIntervals_block_false_iff hs₀_odd hs₀Z r hnM₀
      (Bool.eq_false_iff.mpr (mem_boolToSet_iff.not.mp hnot.1))
    obtain ⟨j₂, hj₂_lo, hj₂_hi⟩ := altIntervals_block_false_iff hs₀_odd hs₀Z t hnM₀
      (Bool.eq_false_iff.mpr (mem_boolToSet_iff.not.mp hnot.2))
    have hp_ne : dyadicBlock r j₁ ≠ dyadicBlock t j₂ := fun hEq ↦ hrt (dyadicBlock_injective hEq).1
    rcases lt_or_gt_of_ne hp_ne with hlt | hgt
    · exact (hj₁_hi.trans_le ((w.enum_le_enum.mpr (Z₀.enum_le_enum.mpr (by omega))).trans
        hj₂_lo)).false
    · exact (hj₂_hi.trans_le ((w.enum_le_enum.mpr (Z₀.enum_le_enum.mpr (by omega))).trans
        hj₁_lo)).false
  have hcross : ∀ r t : ℕ, r ≠ t → (∃ i j, I r i = J t j) ∨ (∃ i j, I t i = J r j) := by
    intro r t hrt
    refine cross_of_finite_boolAtomSeq_inter hmax.prop (hIℱ r) (hJℱ r) (hIJ_ne r)
      (hIℱ t) (hJℱ t) (hIJ_ne t) ((Finset.range (max (decode n₀).2.2 M₀)).finite_toSet.subset
      fun n ⟨hnr, hnt⟩ ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr ?_))
    by_cases hnM₀ : M₀ ≤ n
    · exact (hcover_alt hrt n hnM₀).elim
        (fun h ↦ lt_of_lt_of_le (Finset.mem_range.mp (hIJ_sub r ⟨hnr, h⟩)) (le_max_left _ _))
        (fun h ↦ lt_of_lt_of_le (Finset.mem_range.mp (hIJ_sub t ⟨hnt, h⟩)) (le_max_left _ _))
    · exact lt_of_lt_of_le (Nat.lt_of_not_ge hnM₀) (le_max_right _ _)
  exact not_infinite_of_pairwise_incompatible_pairs ((decode n₀).1 + (decode n₀).2.1) rfl
    I J (fun r i j ↦ hIJ_ne r i j) hcross

/-- **Theorem 3(2)**: If `Γ` is a good pointclass such that every set in `Γ` on
`Descriptive.InfSubNat` has the Ramsey property, then no maximal independent family on
`Descriptive.InfSubNat` belongs to `Γ`. -/
theorem no_maximalIndependentFamily_of_ramsey {Γ : Pointclass.{0}}
    (hΓ : IsGoodPointclass Γ) (hR : PointclassHasRamseyProperty Γ)
    (ℱ : Set Descriptive.InfSubNat) (hℱ : IsMaximalIndependentFamily ℱ) : ¬ Γ ℱ :=
  fun hΓℱ ↦ let ⟨ℱ', hmax', hΓℱ'⟩ :=
    (exists_isMaximalIndependentFamily_in_pointclass_iff hΓ).mp ⟨ℱ, hℱ, hΓℱ⟩
  no_maximalIndependentCantorFamily_of_ramsey hΓ hR ℱ' hmax' hΓℱ'

attribute [nolint defsWithUnderscore] altIntervals boolAtomSeq

end Papers.arxiv_2510_17399
