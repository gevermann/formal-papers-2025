module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albin Jaldevik, Jan Snellman, "Poset
   probability in two-row partition posets", arXiv:2501.11073 (v5),
   https://arxiv.org/abs/2501.11073. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Lattice.JoinIrreducibleBirkhoff
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Papers.arxiv_2501_11073.Defs

import Mathlib.Data.SetLike.Fintype

/-!
# Linear Extensions, Blocking Ideals, and Chain Decomposition

Formalization of Sections 1.2, 2.1, 2.2, and 4.3 of Albin Jaldevik and Jan Snellman,
"Poset probability in two-row partition posets" (`arXiv:2501.11073v5`):

* **Section 1.2** (`blocking_ideals.tex:198-276`, Lemma `P(α < β)` and `(AP)`):
  `linExtBeforeEquivAddRel`, `linExtBeforeCount_eq_linExtCount_addRel`,
  `admissiblePartitionsEquivBlockingIdeals`, `linExtBeforeCount_eq_sum_admissiblePartitions`.
* **Section 2.1** (`blocking_ideals.tex:492-607`, Birkhoff's representation theorem,
  `thm-blocking-refines`, `cor-refine`): `lowerSet_distribLattice`,
  `birkhoff_representation`, `linExtEquivFlagLowerSet`, `linExtEquivFlagLowerSet_mem_iff`,
  `linExtCount_eq_satChainCount_lowerSet`, `linExtBeforeEquivChainsBefore`,
  `linExtBeforeCount_eq_card_chainsBefore`, `existsUnique_fourChain_subset_of_mem_chainsBefore`,
  `chainsRefiningBlockingEquiv`, `thm_blocking_refines_count`, `principalIdealOrderIsoLowerSet`,
  `principalFilterOrderIsoLowerSet`, `cor_refine`.
* **Section 2.2** (`blocking_ideals.tex:608-652`, `thm-blocking-structure`):
  `isLowerSet_completeIdeal`, `mem_blockingIdeals_iff_completeIdeal`,
  `blockingIdealsEquivLowerSetVariablePart`, `mem_blockingIdeals_iff_exists_variablePart`.
* **Section 4.3** (`blocking_ideals.tex:1412`): `linExtCount_eq_add_incomparable`, `cor_split`.

All declarations live inside `namespace Papers.arxiv_2501_11073` under standard Lean axioms.
-/

namespace Papers.arxiv_2501_11073

public section

/-! ### Section 1.2: Adjoining a relation (`AddRel`) -/

/-- Section 1.2 (`blocking_ideals.tex:198-203`, Lemma `P(α < β)`): when `¬ (β ≤ α)`, linear
extensions of `P` placing `α` before `β` are in canonical bijection with linear extensions of
`AddRel P α β`. -/
def linExtBeforeEquivAddRel {P : Type*} [PartialOrder P] [Fintype P] {α β : P}
    (h : ¬ β ≤ α) :
    LinExtBefore P α β ≃ @LinExt (AddRel P α β) (addRelPartialOrder h).toLE _ where
  toFun e := by
    let _ := addRelPartialOrder h
    refine ⟨(finCongr (card_addRel α β)).trans (e.1.1.trans (addRelEquiv P α β)),
      (Equiv.isLinearExtension_iff (e := _)).mpr fun i j hij ↦ ?_⟩
    have hij' : toAddRel (α := α) (β := β) (e.1.1 (finCongr (card_addRel α β) i)) ≤
        toAddRel (α := α) (β := β) (e.1.1 (finCongr (card_addRel α β) j)) := by
      simpa [addRelEquiv_apply] using hij
    rw [addRel_le_iff h, ofAddRel_toAddRel, ofAddRel_toAddRel] at hij'
    rcases hij' with hle | ⟨hiα, hβj⟩
    · exact Fin.le_def.mpr (Fin.le_def.mp (e.1.2.le_of_le hle))
    · have hi' : finCongr (card_addRel α β) i ≤ e.1.1.symm α := by
        simpa using e.1.2.symm_le_of_le hiα
      have hj' : e.1.1.symm β ≤ finCongr (card_addRel α β) j := by
        simpa using e.1.2.symm_le_of_le hβj
      exact Fin.le_def.mpr (Fin.le_def.mp (lt_of_lt_of_le (lt_of_le_of_lt hi' e.2) hj').le)
  invFun g := by
    let _ := addRelPartialOrder h
    let e : Fin (Fintype.card P) ≃ P :=
      (finCongr (card_addRel α β).symm).trans (g.1.trans (addRelEquiv P α β).symm)
    have he : e.IsLinearExtension := (Equiv.isLinearExtension_iff (e := e)).mpr fun i j hij ↦
      Fin.le_def.mpr (Fin.le_def.mp (g.2.le_of_le (by
        rw [addRel_le_iff h]
        exact Or.inl (by simpa [e, addRelEquiv_symm_apply] using hij))))
    have hαβ : e.symm α < e.symm β := by
      have hrel : toAddRel (α := α) (β := β) α ≤ toAddRel (α := α) (β := β) β :=
        (addRel_le_iff h _ _).mpr (by
          rw [ofAddRel_toAddRel, ofAddRel_toAddRel]
          exact Or.inr ⟨le_rfl, le_rfl⟩)
      have hne : g.1.symm (toAddRel (α := α) (β := β) α) ≠
          g.1.symm (toAddRel (α := α) (β := β) β) := fun heq ↦
        h ((by simpa using congrArg ofAddRel (g.1.symm.injective heq) : α = β) ▸ le_rfl)
      have hlt := lt_of_le_of_ne (g.2.symm_le_of_le hrel) hne
      have h1 : e.symm α = finCongr (card_addRel α β) (g.1.symm (toAddRel α)) := by simp [e]
      have h2 : e.symm β = finCongr (card_addRel α β) (g.1.symm (toAddRel β)) := by simp [e]
      rw [h1, h2]
      exact Fin.lt_def.mpr (Fin.lt_def.mp hlt)
    exact ⟨⟨e, he⟩, hαβ⟩
  left_inv _ := Subtype.ext (Subtype.ext (Equiv.ext fun _ ↦ by
    simp [addRelEquiv_apply, addRelEquiv_symm_apply]))
  right_inv _ := Subtype.ext (Equiv.ext fun _ ↦ by
    simp [addRelEquiv_apply, addRelEquiv_symm_apply])

@[simp] lemma linExtBeforeEquivAddRel_apply {P : Type*} [PartialOrder P] [Fintype P] {α β : P}
    (h : ¬ β ≤ α) (e : LinExtBefore P α β) (i : Fin (Fintype.card (AddRel P α β))) :
    (linExtBeforeEquivAddRel h e).1 i = toAddRel (e.1.1 (finCongr (card_addRel α β) i)) :=
  addRelEquiv_apply α β (e.1.1 (finCongr (card_addRel α β) i))

@[simp] lemma linExtBeforeEquivAddRel_symm_apply {P : Type*} [PartialOrder P] [Fintype P]
    {α β : P} (h : ¬ β ≤ α) (g : @LinExt (AddRel P α β) (addRelPartialOrder h).toLE _)
    (i : Fin (Fintype.card P)) :
    ((linExtBeforeEquivAddRel h).symm g).1.1 i =
      ofAddRel (g.1 (finCongr (card_addRel α β).symm i)) :=
  addRelEquiv_symm_apply α β (g.1 (finCongr (card_addRel α β).symm i))

/-- Section 1.2 (`blocking_ideals.tex:198-203`, Lemma `P(α < β)`): `e(P; α < β) = e(P(α < β))`
whenever `¬ (β ≤ α)`. -/
theorem linExtBeforeCount_eq_linExtCount_addRel {P : Type*} [PartialOrder P] [Fintype P]
    {α β : P} (h : ¬ β ≤ α) :
    linExtBeforeCount P α β =
      @linExtCount (AddRel P α β) (addRelPartialOrder h).toPreorder _ := by
  let _ : PartialOrder (AddRel P α β) := addRelPartialOrder h
  rw [linExtBeforeCount_def, linExtCount_eq_natCard]
  exact Nat.card_congr (linExtBeforeEquivAddRel h)

/-! ### Section 2.1: Birkhoff representation and saturated chains -/

/-- Section 2.1 (`blocking_ideals.tex:503-508`, `birk-repr`, forward): `LowerSet P` forms a
distributive lattice. -/
theorem lowerSet_distribLattice (P : Type*) [PartialOrder P] :
    Nonempty (DistribLattice (LowerSet P)) :=
  ⟨inferInstance⟩

section
universe u

/-- Section 2.1 (`blocking_ideals.tex:503-508`, `birk-repr`, converse): any finite distributive
lattice `L` with bottom is order-isomorphic to `LowerSet P` for a finite poset `P`. -/
theorem birkhoff_representation (L : Type u) [DistribLattice L] [OrderBot L] [Finite L] :
    ∃ (P : Type u) (_ : PartialOrder P) (_ : Finite P), Nonempty (L ≃o LowerSet P) :=
  ⟨{a : L // SupIrred a}, inferInstance, inferInstance, ⟨OrderIso.lowerSetSupIrredOfFinite L⟩⟩

end

/-- Section 2.1 (`blocking_ideals.tex:512-520`): canonical bijection between linear extensions of
`P` and saturated chains (`Flag`) in `LowerSet P`. -/
noncomputable def linExtEquivFlagLowerSet (P : Type*) [PartialOrder P] [Fintype P] :
    LinExt P ≃ Flag (LowerSet P) :=
  (Equiv.subtypeEquivRight fun _ ↦ Equiv.isLinearExtension_iff_monotone_symm).trans
    (linearExtensionEquivFlagLowerSet P)

@[simp] lemma linExtEquivFlagLowerSet_apply {P : Type*} [PartialOrder P] [Fintype P]
    (e : LinExt P) :
    (linExtEquivFlagLowerSet P e : Set (LowerSet P)) =
      Set.range (prefixLowerSet (Equiv.isLinearExtension_iff_monotone_symm.mp e.2)) := by
  rw [linExtEquivFlagLowerSet]; exact linearExtensionEquivFlagLowerSet_apply P _

@[simp] lemma linExtEquivFlagLowerSet_symm_apply {P : Type*} [PartialOrder P] [Fintype P]
    (C : Flag (LowerSet P)) (x : P) :
    ((linExtEquivFlagLowerSet P).symm C).1.symm x = flagLowerSetRank C x := by
  rw [linExtEquivFlagLowerSet]; exact linearExtensionEquivFlagLowerSet_symm_apply P C x

/-- Section 2.1 (`blocking_ideals.tex:512-520`): membership in `linExtEquivFlagLowerSet P e`. -/
theorem linExtEquivFlagLowerSet_mem_iff {P : Type*} [PartialOrder P] [Fintype P]
    (e : LinExt P) (U : LowerSet P) :
    U ∈ linExtEquivFlagLowerSet P e ↔
      ∃ k : Fin (Fintype.card P + 1),
        U = prefixLowerSet (Equiv.isLinearExtension_iff_monotone_symm.mp e.2) k := by
  rw [← Flag.mem_coe_iff, linExtEquivFlagLowerSet_apply, Set.mem_range]
  exact exists_congr fun _ ↦ eq_comm

/-- Section 2.1 (`blocking_ideals.tex:512-520`): `e(P) = ℓ(J(P))` for any finite poset `P`. -/
theorem linExtCount_eq_satChainCount_lowerSet (P : Type*) [PartialOrder P] [Finite P] :
    linExtCount P = satChainCount (LowerSet P) := by
  let _ := Fintype.ofFinite P
  rw [linExtCount_eq_natCard, satChainCount_def]
  exact Nat.card_congr (linExtEquivFlagLowerSet P)

/-- Section 2.1 (`blocking_ideals.tex:525-572`): canonical bijection
`LinExtBefore P α β ≃ ChainsBefore`. -/
noncomputable def linExtBeforeEquivChainsBefore {P : Type*} [PartialOrder P] [Fintype P]
    {α β : P} (_h : Incomparable α β) :
    LinExtBefore P α β ≃ ↥(ChainsBefore P α β) where
  toFun e := by
    refine ⟨linExtEquivFlagLowerSet P e.1, (mem_chainsBefore_iff).mpr ?_⟩
    let he := Equiv.isLinearExtension_iff_monotone_symm.mp e.1.2
    let k : Fin (Fintype.card P + 1) := (e.1.1.symm α).succ
    refine ⟨prefixLowerSet he k, (linExtEquivFlagLowerSet_mem_iff e.1 _).mpr ⟨k, rfl⟩,
      Nat.lt_succ_self _, ?_⟩
    rw [mem_prefixLowerSet_iff, not_lt]
    exact Nat.succ_le_of_lt (Fin.lt_def.mp e.2)
  invFun C := by
    refine ⟨(linExtEquivFlagLowerSet P).symm C.1, ?_⟩
    rw [Fin.lt_def, linExtEquivFlagLowerSet_symm_apply, linExtEquivFlagLowerSet_symm_apply,
      val_flagLowerSetRank, val_flagLowerSetRank]
    obtain ⟨U, hUC, hαU, hβU⟩ := (mem_chainsBefore_iff).mp C.2
    have hα_mem : α ∈ flagAvoidSup C.1 β :=
      (le_sSup (s := {I : LowerSet P | I ∈ C.1 ∧ β ∉ I}) ⟨hUC, hβU⟩) hαU
    have hα_not : α ∉ flagAvoidSup C.1 α := notMem_flagAvoidSup C.1 α
    have hlt : flagAvoidSup C.1 α < flagAvoidSup C.1 β := by
      rcases C.1.le_or_le (flagAvoidSup_mem_flag C.1 α) (flagAvoidSup_mem_flag C.1 β) with
          hle | hge
      · exact lt_of_le_of_ne hle fun heq ↦ hα_not (heq ▸ hα_mem)
      · exact (hα_not (hge hα_mem)).elim
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨(Set.Finite.toFinset_subset_toFinset).mpr hlt.le, fun heq ↦ hα_not ?_⟩)
    exact (Set.Finite.mem_toFinset _).mp (heq ▸ (Set.Finite.mem_toFinset _).mpr hα_mem)
  left_inv e := Subtype.ext ((linExtEquivFlagLowerSet P).left_inv e.1)
  right_inv C := Subtype.ext ((linExtEquivFlagLowerSet P).right_inv C.1)

/-- Section 2.1 (`blocking_ideals.tex:525-572`): `e(P; α < β) = |ChainsBefore P α β|`. -/
theorem linExtBeforeCount_eq_card_chainsBefore {P : Type*} [PartialOrder P] [Fintype P]
    {α β : P} (h : Incomparable α β) :
    linExtBeforeCount P α β = Nat.card ↥(ChainsBefore P α β) := by
  rw [linExtBeforeCount_def]
  exact Nat.card_congr (linExtBeforeEquivChainsBefore h)

/-! ### Section 2.1: Refinement by blocking ideals (`thm-blocking-refines`) -/

private lemma flagAvoidSup_eq_prefixLowerSet_of_flag {P : Type*} [PartialOrder P] [Fintype P]
    (C : Flag (LowerSet P)) (x : P) :
    flagAvoidSup C x =
      prefixLowerSet ((linearExtensionEquivFlagLowerSet P).symm C).2
        (((linearExtensionEquivFlagLowerSet P).symm C).1.symm x).castSucc := by
  set e := (linearExtensionEquivFlagLowerSet P).symm C
  have hrange : ∀ I : LowerSet P, I ∈ C ↔ ∃ k, prefixLowerSet e.2 k = I := by
    intro I
    rw [← Flag.mem_coe_iff, ← (linearExtensionEquivFlagLowerSet P).apply_symm_apply C,
      linearExtensionEquivFlagLowerSet_apply, Set.mem_range]
  refine le_antisymm (sSup_le ?_) ?_
  · rintro I ⟨hIC, hxI⟩
    obtain ⟨k, rfl⟩ := (hrange I).mp hIC
    exact (strictMono_prefixLowerSet e.2).monotone
      (Fin.le_def.mpr (not_lt.mp (by simpa using hxI)))
  · exact le_sSup (s := {I : LowerSet P | I ∈ C ∧ x ∉ I})
      ⟨(hrange _).mpr ⟨(e.1.symm x).castSucc, rfl⟩, by simp⟩

private lemma coe_prefixLowerSet_succ {P : Type*} [PartialOrder P] [Fintype P]
    (C : Flag (LowerSet P)) (x : P) :
    (prefixLowerSet ((linearExtensionEquivFlagLowerSet P).symm C).2
      (((linearExtensionEquivFlagLowerSet P).symm C).1.symm x).succ : Set P) =
      insert x (flagAvoidSup C x : Set P) := by
  rw [flagAvoidSup_eq_prefixLowerSet_of_flag C x]
  ext y
  simp only [SetLike.mem_coe, mem_prefixLowerSet_iff, Fin.val_succ, Fin.val_castSucc,
    Set.mem_insert_iff, Nat.lt_succ_iff, le_iff_lt_or_eq]
  exact or_comm.trans (or_congr_left
    (Fin.val_inj.trans ((linearExtensionEquivFlagLowerSet P).symm C).1.symm.injective.eq_iff))

private lemma isLowerSet_insert_flagAvoidSup {P : Type*} [PartialOrder P] [Finite P]
    (C : Flag (LowerSet P)) (x : P) :
    IsLowerSet (insert x (flagAvoidSup C x : Set P)) := by
  let _ := Fintype.ofFinite P
  rw [← coe_prefixLowerSet_succ C x]
  exact (prefixLowerSet _ _).lower'

private lemma insert_flagAvoidSup_mem_flag {P : Type*} [PartialOrder P] [Finite P]
    (C : Flag (LowerSet P)) (x : P) :
    (⟨insert x (flagAvoidSup C x : Set P), isLowerSet_insert_flagAvoidSup C x⟩ : LowerSet P) ∈
      C := by
  let _ := Fintype.ofFinite P
  set e := (linearExtensionEquivFlagLowerSet P).symm C
  have heq :
      (⟨insert x (flagAvoidSup C x : Set P), isLowerSet_insert_flagAvoidSup C x⟩ : LowerSet P) =
        prefixLowerSet e.2 (e.1.symm x).succ :=
    SetLike.ext' (coe_prefixLowerSet_succ C x).symm
  rw [heq, ← Flag.mem_coe_iff, ← (linearExtensionEquivFlagLowerSet P).apply_symm_apply C,
    linearExtensionEquivFlagLowerSet_apply]
  exact ⟨(e.1.symm x).succ, rfl⟩

/-- Section 2.1 (`thm-blocking-refines`): the unique blocking ideal `T = flagAvoidSup C α`
associated with `C ∈ ChainsBefore P α β`. -/
noncomputable def blockingIdealOfChain {P : Type*} [PartialOrder P] [Finite P] {α β : P}
    (_h : Incomparable α β) (C : Flag (LowerSet P)) (hC : C ∈ ChainsBefore P α β) :
    BlockingIdeals P α β := by
  refine ⟨flagAvoidSup C α, (mem_blockingIdeals_iff).mpr ⟨notMem_flagAvoidSup C α, ?_, ?_⟩⟩
  · obtain ⟨U, hUC, hαU, hβU⟩ := (mem_chainsBefore_iff).mp hC
    rcases C.le_or_le (flagAvoidSup_mem_flag C α) hUC with hle | hge
    · exact fun hβ ↦ hβU (hle hβ)
    · exact (notMem_flagAvoidSup C α (hge hαU)).elim
  · exact isLowerSet_insert_flagAvoidSup C α

@[simp] lemma coe_blockingIdealOfChain {P : Type*} [PartialOrder P] [Finite P] {α β : P}
    (h : Incomparable α β) (C : Flag (LowerSet P)) (hC : C ∈ ChainsBefore P α β) :
    (blockingIdealOfChain h C hC).1 = flagAvoidSup C α := by
  rw [blockingIdealOfChain]

private lemma fourChain_blockingIdealOfChain_subset {P : Type*} [PartialOrder P] [Finite P]
    {α β : P} (h : Incomparable α β) (C : Flag (LowerSet P)) (hC : C ∈ ChainsBefore P α β) :
    fourChain (blockingIdealOfChain h C hC) ⊆ (C : Set (LowerSet P)) := by
  rw [fourChain_subset_iff]
  refine ⟨C.bot_mem, coe_blockingIdealOfChain h C hC ▸ flagAvoidSup_mem_flag C α, ?_, C.top_mem⟩
  have hins : insertAlpha (blockingIdealOfChain h C hC) =
      ⟨insert α (flagAvoidSup C α : Set P), isLowerSet_insert_flagAvoidSup C α⟩ := by
    ext x; simp
  exact hins ▸ insert_flagAvoidSup_mem_flag C α

private lemma blockingIdeal_eq_of_fourChain_subset {P : Type*} [PartialOrder P] [Finite P]
    {α β : P} (h : Incomparable α β) {C : Flag (LowerSet P)} (hC : C ∈ ChainsBefore P α β)
    {T : BlockingIdeals P α β} (hsub : fourChain T ⊆ (C : Set (LowerSet P))) :
    T = blockingIdealOfChain h C hC := by
  obtain ⟨_, hTC, hinsC, _⟩ := (fourChain_subset_iff T (C : Set (LowerSet P))).mp hsub
  have hle : T.1 ≤ flagAvoidSup C α :=
    le_sSup (s := {I : LowerSet P | I ∈ C ∧ α ∉ I}) ⟨hTC, ((mem_blockingIdeals_iff).mp T.2).1⟩
  have hle_ins : flagAvoidSup C α ≤ insertAlpha T :=
    (C.le_or_le (flagAvoidSup_mem_flag C α) hinsC).elim id fun h2 ↦
      (notMem_flagAvoidSup C α (h2 ((mem_insertAlpha_iff T α).mpr (Or.inl rfl)))).elim
  have hlt_ins : flagAvoidSup C α < insertAlpha T := lt_of_le_of_ne hle_ins fun heq ↦
    notMem_flagAvoidSup C α (heq ▸ (mem_insertAlpha_iff T α).mpr (Or.inl rfl))
  exact Subtype.ext
    ((eq_of_le_of_not_lt hle fun hlt ↦ (covBy_insertAlpha T).2 hlt hlt_ins).trans
      (coe_blockingIdealOfChain h C hC).symm)

/-- Section 2.1 (`def-abchains`): injectivity of `T ↦ {⊥, T, T ∪ {α}, ⊤}` on
`BlockingIdeals P α β` when `α ≠ β`. -/
theorem fourChain_injective {P : Type*} [PartialOrder P] {α β : P} (h : α ≠ β) :
    Function.Injective (fourChain (P := P) (α := α) (β := β)) := by
  intro T₁ T₂ heq
  have hmem : insertAlpha T₁ ∈ fourChain T₂ :=
    heq ▸ ((fourChain_subset_iff T₁ (fourChain T₁)).mp Set.Subset.rfl).2.2.1
  have hins_eq : insertAlpha T₁ = insertAlpha T₂ := by
    rcases (mem_fourChain_iff T₂ (insertAlpha T₁)).mp hmem with hbot | hT₂ | hins | htop
    · exact (LowerSet.notMem_bot
        (hbot ▸ (mem_insertAlpha_iff T₁ α).mpr (Or.inl rfl))).elim
    · exact (((mem_blockingIdeals_iff).mp T₂.2).1
        (hT₂ ▸ (mem_insertAlpha_iff T₁ α).mpr (Or.inl rfl))).elim
    · exact hins
    · rcases (mem_insertAlpha_iff T₁ β).mp (htop ▸ LowerSet.mem_top) with hβα | hβT₁
      · exact (h hβα.symm).elim
      · exact (((mem_blockingIdeals_iff).mp T₁.2).2.1 hβT₁).elim
  refine Subtype.ext (SetLike.ext fun x ↦ ?_)
  have hx := Set.ext_iff.mp (congrArg SetLike.coe hins_eq) x
  simp only [coe_insertAlpha, Set.mem_insert_iff] at hx
  exact ⟨fun hx₁ ↦ (hx.mp (Or.inr hx₁)).elim
      (fun hxa ↦ (((mem_blockingIdeals_iff).mp T₁.2).1 (hxa ▸ hx₁)).elim) id,
    fun hx₂ ↦ (hx.mpr (Or.inr hx₂)).elim
      (fun hxa ↦ (((mem_blockingIdeals_iff).mp T₂.2).1 (hxa ▸ hx₂)).elim) id⟩

/-- Section 2.1 (`thm-blocking-refines`, `blocking_ideals.tex:576-592`): every saturated chain
`C ∈ ChainsBefore P α β` refines a unique blocking ideal `T ∈ BlockingIdeals P α β`. -/
theorem existsUnique_blockingIdeal_fourChain_subset {P : Type*} [PartialOrder P] [Finite P]
    {α β : P} (h : Incomparable α β) {C : Flag (LowerSet P)} (hC : C ∈ ChainsBefore P α β) :
    ∃! T : BlockingIdeals P α β, fourChain T ⊆ (C : Set (LowerSet P)) :=
  ⟨blockingIdealOfChain h C hC, fourChain_blockingIdealOfChain_subset h C hC,
    fun _ hsub ↦ blockingIdeal_eq_of_fourChain_subset h hC hsub⟩

/-- Section 2.1 (`thm-blocking-refines`, `blocking_ideals.tex:576-592`): every saturated chain
`C ∈ ChainsBefore P α β` is a refinement of a unique four-element chain in
`FourChains P α β`. -/
theorem existsUnique_fourChain_subset_of_mem_chainsBefore {P : Type*} [PartialOrder P]
    [Finite P] {α β : P} (h : Incomparable α β) {C : Flag (LowerSet P)}
    (hC : C ∈ ChainsBefore P α β) :
    ∃! S ∈ FourChains P α β, S ⊆ (C : Set (LowerSet P)) := by
  refine ⟨fourChain (blockingIdealOfChain h C hC),
    ⟨(mem_fourChains_iff).mpr ⟨_, rfl⟩, fourChain_blockingIdealOfChain_subset h C hC⟩, ?_⟩
  rintro S ⟨hS, hsub⟩
  obtain ⟨T, rfl⟩ := (mem_fourChains_iff).mp hS
  rw [blockingIdeal_eq_of_fourChain_subset h hC hsub]

private def flagCovBySplitEquiv {L : Type*} [PartialOrder L] {a b : L} (hab : a ⋖ b) :
    {C : Flag L // a ∈ C ∧ b ∈ C} ≃ Flag (Set.Iic a) × Flag (Set.Ici b) where
  toFun C :=
    ⟨{ carrier := {x : Set.Iic a | x.1 ∈ C.1}
       Chain' := fun _ hx _ hy _ ↦ C.1.le_or_le hx hy
       max_chain' := fun s hs hsub ↦ Set.Subset.antisymm hsub fun x hxs ↦
         C.1.mem_iff_forall_le_or_ge.mpr fun y hyC ↦ (C.1.le_or_le hyC C.2.1).elim
           (fun hya ↦ hs.total hxs (hsub (show (⟨y, hya⟩ : Set.Iic a) ∈ _ from hyC)))
           (fun hay ↦ Or.inl (x.2.trans hay)) },
     { carrier := {y : Set.Ici b | y.1 ∈ C.1}
       Chain' := fun _ hx _ hy _ ↦ C.1.le_or_le hx hy
       max_chain' := fun s hs hsub ↦ Set.Subset.antisymm hsub fun y hys ↦
         C.1.mem_iff_forall_le_or_ge.mpr fun x hxC ↦ (C.1.le_or_le hxC C.2.2).elim
           (fun hxb ↦ Or.inr (hxb.trans y.2))
           (fun hbx ↦ hs.total hys (hsub (show (⟨x, hbx⟩ : Set.Ici b) ∈ _ from hxC))) }⟩
  invFun p :=
    have ha_mem : (⟨a, le_rfl⟩ : Set.Iic a) ∈ p.1 :=
      p.1.mem_iff_forall_le_or_ge.mpr fun x _ ↦ Or.inr x.2
    have hb_mem : (⟨b, le_rfl⟩ : Set.Ici b) ∈ p.2 :=
      p.2.mem_iff_forall_le_or_ge.mpr fun y _ ↦ Or.inl y.2
    have hchain : IsChain (· ≤ ·)
        ((Subtype.val '' (p.1 : Set (Set.Iic a))) ∪ (Subtype.val '' (p.2 : Set (Set.Ici b)))) :=
      isChain_union.mpr ⟨p.1.chain_le.image_of_map_rel _ _ Subtype.val fun _ _ h ↦ h,
        p.2.chain_le.image_of_map_rel _ _ Subtype.val fun _ _ h ↦ h,
        fun u hu v hv _ ↦ by
          rcases hu with ⟨x, _, rfl⟩
          rcases hv with ⟨y, _, rfl⟩
          exact Or.inl (le_trans x.2 (hab.le.trans y.2))⟩
    have hmax : ∀ ⦃s⦄, IsChain (· ≤ ·) s →
        ((Subtype.val '' (p.1 : Set (Set.Iic a))) ∪ (Subtype.val '' (p.2 : Set (Set.Ici b)))) ⊆ s →
        ((Subtype.val '' (p.1 : Set (Set.Iic a))) ∪ (Subtype.val '' (p.2 : Set (Set.Ici b)))) =
          s := by
      intro s hs hsub
      refine Set.Subset.antisymm hsub fun z hzs ↦ ?_
      have has : a ∈ s := hsub (Or.inl ⟨⟨a, le_rfl⟩, ha_mem, rfl⟩)
      have hbs : b ∈ s := hsub (Or.inr ⟨⟨b, le_rfl⟩, hb_mem, rfl⟩)
      by_cases hza : z ≤ a
      · exact Or.inl ⟨⟨z, hza⟩, p.1.mem_iff_forall_le_or_ge.mpr
          fun x hx ↦ hs.total hzs (hsub (Or.inl ⟨x, hx, rfl⟩)), rfl⟩
      · have hbz : b ≤ z := by_contra fun hnbz ↦
          hab.2 (hs.lt_of_not_ge hzs has hza) (hs.lt_of_not_ge hbs hzs hnbz)
        exact Or.inr ⟨⟨z, hbz⟩, p.2.mem_iff_forall_le_or_ge.mpr
          fun y hy ↦ hs.total hzs (hsub (Or.inr ⟨y, hy, rfl⟩)), rfl⟩
    ⟨⟨_, hchain, hmax⟩, Or.inl ⟨⟨a, le_rfl⟩, ha_mem, rfl⟩, Or.inr ⟨⟨b, le_rfl⟩, hb_mem, rfl⟩⟩
  left_inv C := by
    ext z
    change z ∈ (Subtype.val '' {x : Set.Iic a | x.1 ∈ C.1}) ∪
      (Subtype.val '' {y : Set.Ici b | y.1 ∈ C.1}) ↔ z ∈ C.1
    rw [Set.mem_union, Set.mem_image, Set.mem_image]
    refine ⟨fun h ↦ h.elim (fun ⟨_, hx, hxz⟩ ↦ hxz ▸ hx) (fun ⟨_, hy, hyz⟩ ↦ hyz ▸ hy),
      fun hzC ↦ by_cases (fun hza : z ≤ a ↦ Or.inl ⟨⟨z, hza⟩, hzC, rfl⟩) fun hza ↦ ?_⟩
    have hbz : b ≤ z := by_contra fun hnbz ↦
      hab.2 (C.1.chain_le.lt_of_not_ge hzC C.2.1 hza) (C.1.chain_le.lt_of_not_ge C.2.2 hzC hnbz)
    exact Or.inr ⟨⟨z, hbz⟩, hzC, rfl⟩
  right_inv p := by
    ext x
    · change (x.1 ∈ (Subtype.val '' (p.1 : Set (Set.Iic a))) ∪
        (Subtype.val '' (p.2 : Set (Set.Ici b)))) ↔ x ∈ p.1
      rw [Set.mem_union, Subtype.val_injective.mem_set_image, Set.mem_image]
      exact or_iff_left fun ⟨y, _, hyx⟩ ↦ not_le_of_gt hab.lt ((hyx ▸ y.2).trans x.2)
    · change (x.1 ∈ (Subtype.val '' (p.1 : Set (Set.Iic a))) ∪
        (Subtype.val '' (p.2 : Set (Set.Ici b)))) ↔ x ∈ p.2
      rw [Set.mem_union, Set.mem_image, Subtype.val_injective.mem_set_image]
      exact or_iff_right fun ⟨y, _, hyx⟩ ↦ not_le_of_gt hab.lt (x.2.trans (hyx ▸ y.2))

/-- Section 2.1 (`thm-blocking-refines`, `blocking_ideals.tex:576-592`): splicing bijection
between saturated chains in `ChainsBefore P α β` refining `fourChain T` and pairs of saturated
chains in `Set.Iic T.1` and `Set.Ici (insertAlpha T)`. -/
def chainsRefiningBlockingEquiv {P : Type*} [PartialOrder P] {α β : P}
    (h : Incomparable α β) (T : BlockingIdeals P α β) :
    {C : Flag (LowerSet P) // C ∈ ChainsBefore P α β ∧ fourChain T ⊆ (C : Set (LowerSet P))} ≃
      Flag (Set.Iic T.1) × Flag (Set.Ici (insertAlpha T)) :=
  have hsub_iff : ∀ C : Flag (LowerSet P),
      (C ∈ ChainsBefore P α β ∧ fourChain T ⊆ (C : Set (LowerSet P))) ↔
        (T.1 ∈ C ∧ insertAlpha T ∈ C) := fun C ↦ by
    rw [fourChain_subset_iff]
    refine ⟨fun ⟨_, _, hT, hins, _⟩ ↦ ⟨hT, hins⟩, fun ⟨hT, hins⟩ ↦ ⟨?_, C.bot_mem, hT, hins,
      C.top_mem⟩⟩
    refine (mem_chainsBefore_iff).mpr ⟨insertAlpha T, hins,
      (mem_insertAlpha_iff T α).mpr (Or.inl rfl), fun hβ ↦ ?_⟩
    rcases (mem_insertAlpha_iff T β).mp hβ with hβα | hβT
    · exact h.ne hβα.symm
    · exact ((mem_blockingIdeals_iff).mp T.2).2.1 hβT
  (Equiv.subtypeEquivRight hsub_iff).trans (flagCovBySplitEquiv (covBy_insertAlpha T))

private lemma exists_flag_of_finite (Q : Type*) [PartialOrder Q] [Finite Q] :
    Nonempty (Flag Q) := by
  obtain ⟨c, hc, hmax⟩ :=
    ({c : Set Q | IsChain (· ≤ ·) c}).toFinite.exists_maximal ⟨∅, IsChain.empty⟩
  exact ⟨⟨c, hc, fun _ hs hsub ↦ Set.Subset.antisymm hsub (hmax hs hsub)⟩⟩

/-- Section 2.1 (`thm-blocking-refines`, `blocking_ideals.tex:576-592`, converse): every
`T ∈ BlockingIdeals P α β` is refined by at least one saturated chain
`C ∈ ChainsBefore P α β`. -/
theorem exists_mem_chainsBefore_refining {P : Type*} [PartialOrder P] [Finite P] {α β : P}
    (h : Incomparable α β) (T : BlockingIdeals P α β) :
    ∃ C ∈ ChainsBefore P α β, fourChain T ⊆ (C : Set (LowerSet P)) := by
  obtain ⟨C₁⟩ := exists_flag_of_finite (Set.Iic T.1)
  obtain ⟨C₂⟩ := exists_flag_of_finite (Set.Ici (insertAlpha T))
  obtain ⟨C, hC, hsub⟩ := (chainsRefiningBlockingEquiv h T).symm ⟨C₁, C₂⟩
  exact ⟨C, hC, hsub⟩

/-- Section 2.1 (`thm-blocking-refines`, `eq:block-count`, `blocking_ideals.tex:576-592`): the
number of saturated chains in `ChainsBefore P α β` equals
`∑ T ∈ B_P(α, β), ℓ([⊥, T]) * ℓ([T ∪ {α}, ⊤])`. -/
theorem thm_blocking_refines_count {P : Type*} [PartialOrder P] [Finite P] {α β : P}
    (h : Incomparable α β) :
    Nat.card ↥(ChainsBefore P α β) =
      ∑ T ∈ (finite_blockingIdeals α β).toFinset.attach,
        satChainCount (Set.Iic T.1) *
          satChainCount
            (Set.Ici (insertAlpha ⟨T.1, (finite_blockingIdeals α β).mem_toFinset.mp T.2⟩)) := by
  let _ := Fintype.ofFinite P
  let S := {T : LowerSet P // T ∈ (finite_blockingIdeals α β).toFinset}
  let toB : S → BlockingIdeals P α β :=
    fun T ↦ ⟨T.1, (finite_blockingIdeals α β).mem_toFinset.mp T.2⟩
  have hfiber :
      ↥(ChainsBefore P α β) ≃
        Σ T : S, Flag (Set.Iic T.1) × Flag (Set.Ici (insertAlpha (toB T))) :=
    Equiv.trans
      { toFun := fun C ↦
          ⟨⟨(blockingIdealOfChain h C.1 C.2).1,
              (finite_blockingIdeals α β).mem_toFinset.mpr (blockingIdealOfChain h C.1 C.2).2⟩,
            ⟨C.1, C.2, fourChain_blockingIdealOfChain_subset h C.1 C.2⟩⟩
        invFun := fun p ↦ ⟨p.2.1, p.2.2.1⟩
        left_inv := fun _ ↦ rfl
        right_inv := by
          rintro ⟨⟨T, hT⟩, ⟨C, hC, hsub⟩⟩
          rcases (blockingIdeal_eq_of_fourChain_subset h hC hsub).symm with ⟨rfl⟩
          rfl }
      (Equiv.sigmaCongrRight fun T ↦ chainsRefiningBlockingEquiv h (toB T))
  rw [Nat.card_congr hfiber, Nat.card_sigma, Finset.univ_eq_attach]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [Nat.card_prod, satChainCount_def, satChainCount_def]

/-! ### Section 2.1, Section 1.2 (`AP`), and Section 4.3: Expansions (`cor-refine`, `(AP)`) -/

/-- Section 2.1 (`cor-refine`, step 1, `blocking_ideals.tex:596-607`): `[⊥, T] ≃o LowerSet T`. -/
def principalIdealOrderIsoLowerSet {P : Type*} [PartialOrder P] (T : LowerSet P) :
    Set.Iic T ≃o LowerSet ↥(T : Set P) where
  toFun S := ⟨{x : ↥(T : Set P) | x.1 ∈ S.1}, fun _ _ hxy hy ↦ S.1.lower hxy hy⟩
  invFun I :=
    ⟨⟨Subtype.val '' (I : Set ↥(T : Set P)), fun {x y} hyx hx ↦ by
        rcases hx with ⟨z, hzI, rfl⟩; exact ⟨⟨y, T.lower hyx z.2⟩, I.lower hyx hzI, rfl⟩⟩,
      fun _ ⟨z, _, hzx⟩ ↦ hzx ▸ z.2⟩
  left_inv S := by
    ext x; change (∃ z : ↥(T : Set P), z.1 ∈ S.1 ∧ z.1 = x) ↔ x ∈ S.1
    exact ⟨fun ⟨_, hxS, hzx⟩ ↦ hzx ▸ hxS, fun hxS ↦ ⟨⟨x, S.2 hxS⟩, hxS, rfl⟩⟩
  right_inv I := by
    ext x; change (∃ z : ↥(T : Set P), z ∈ I ∧ z.1 = x.1) ↔ x ∈ I
    exact ⟨fun ⟨z, hzI, hzx⟩ ↦ Subtype.ext hzx ▸ hzI, fun hxI ↦ ⟨x, hxI, rfl⟩⟩
  map_rel_iff' {S₁ S₂} := by
    change (∀ x : ↥(T : Set P), x.1 ∈ S₁.1 → x.1 ∈ S₂.1) ↔ S₁ ≤ S₂
    exact ⟨fun h x hx ↦ h ⟨x, S₁.2 hx⟩ hx, fun h x hx ↦ h hx⟩

/-- Section 2.1 (`cor-refine`, step 2, `blocking_ideals.tex:596-607`):
`[U, ⊤] ≃o LowerSet (P \ U)`. -/
def principalFilterOrderIsoLowerSet {P : Type*} [PartialOrder P] (U : LowerSet P) :
    Set.Ici U ≃o LowerSet ↥((U : Set P)ᶜ) where
  toFun S := ⟨{x : ↥((U : Set P)ᶜ) | x.1 ∈ S.1}, fun _ _ hxy hy ↦ S.1.lower hxy hy⟩
  invFun R :=
    ⟨⟨(U : Set P) ∪ (Subtype.val '' (R : Set ↥((U : Set P)ᶜ))), fun {x y} hyx hx ↦ by
        rcases hx with hxU | ⟨z, hzR, rfl⟩
        · exact Or.inl (U.lower hyx hxU)
        · exact by_cases (fun hyU : y ∈ U ↦ Or.inl hyU) fun hyU ↦
            Or.inr ⟨⟨y, hyU⟩, R.lower hyx hzR, rfl⟩⟩,
      fun _ hxU ↦ Or.inl hxU⟩
  left_inv S := by
    ext x; change (x ∈ (U : Set P) ∪ Subtype.val '' {z : ↥((U : Set P)ᶜ) | z.1 ∈ S.1}) ↔ x ∈ S.1
    rw [Set.mem_union, Set.mem_image]
    exact ⟨fun h ↦ h.elim (fun hxU ↦ S.2 hxU) (fun ⟨_, hxS, hzx⟩ ↦ hzx ▸ hxS),
      fun hxS ↦ by_cases Or.inl fun hxU ↦ Or.inr ⟨⟨x, hxU⟩, hxS, rfl⟩⟩
  right_inv R := by
    ext x; change (x.1 ∈ (U : Set P) ∪ Subtype.val '' (R : Set ↥((U : Set P)ᶜ))) ↔ x ∈ R
    rw [Set.mem_union, Subtype.val_injective.mem_set_image]; exact or_iff_right x.2
  map_rel_iff' {S₁ S₂} := by
    change (∀ x : ↥((U : Set P)ᶜ), x.1 ∈ S₁.1 → x.1 ∈ S₂.1) ↔ S₁ ≤ S₂
    exact ⟨fun h x hx ↦ by_cases (fun hxU : x ∈ U ↦ S₂.2 hxU) fun hxU ↦ h ⟨x, hxU⟩ hx,
      fun h x hx ↦ h hx⟩

private def subtypeOrderIsoOfEq {P : Type*} [PartialOrder P] {s t : Set P} (h : s = t) :
    ↥s ≃o ↥t where
  toFun x := ⟨x.1, h ▸ x.2⟩
  invFun x := ⟨x.1, h.symm ▸ x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Section 2.1 (`cor-refine`, `eq:e-refine`, `(LINab)`, `blocking_ideals.tex:596-607`):
`e(P; α < β) = ∑ T ∈ B_P(α, β), e(T) * e(P \ (T ∪ {α}))`. -/
theorem cor_refine {P : Type*} [PartialOrder P] [Fintype P] {α β : P}
    (h : Incomparable α β) :
    linExtBeforeCount P α β =
      ∑ T ∈ (finite_blockingIdeals α β).toFinset,
        linExtCount ↥(T : Set P) * linExtCount ↥((insert α (T : Set P))ᶜ) := by
  rw [linExtBeforeCount_eq_card_chainsBefore h, thm_blocking_refines_count h,
    ← Finset.sum_attach (finite_blockingIdeals α β).toFinset
      (fun T ↦ linExtCount ↥(T : Set P) * linExtCount ↥((insert α (T : Set P))ᶜ))]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  let T' : BlockingIdeals P α β := ⟨T.1, (finite_blockingIdeals α β).mem_toFinset.mp T.2⟩
  have h1 : satChainCount (Set.Iic T.1) = linExtCount ↥(T.1 : Set P) := by
    rw [satChainCount_def, Nat.card_congr (Flag.map (principalIdealOrderIsoLowerSet T.1)),
      ← satChainCount_def, linExtCount_eq_satChainCount_lowerSet]
  have h2 : satChainCount (Set.Ici (insertAlpha T')) =
      linExtCount ↥((insert α (T.1 : Set P))ᶜ) := by
    rw [satChainCount_def,
      Nat.card_congr (Flag.map (principalFilterOrderIsoLowerSet (insertAlpha T'))),
      ← satChainCount_def, ← linExtCount_eq_satChainCount_lowerSet,
      linExtCount_def, linExtCount_def]
    exact OrderIso.linearExtensionCount_eq
      (subtypeOrderIsoOfEq (by rw [coe_insertAlpha] : ((insertAlpha T' : Set P)ᶜ) = _))
  rw [h1, h2]

/-- Section 1.2 (`eq:admissible-partition`, `blocking_ideals.tex:267-276`) and Section 2.1
(`blocking_ideals.tex:554-556`): canonical bijection between admissible partitions `(D, U)`
of `P \ {α}` and blocking ideals `T ∈ B_P(α, β)`, mapping `(D, U)` to `D` and `T` to
`(T, (T ∪ {α})ᶜ)`. -/
def admissiblePartitionsEquivBlockingIdeals {P : Type*} [PartialOrder P] {α β : P}
    (h : Incomparable α β) :
    AdmissiblePartitions P α β ≃ BlockingIdeals P α β where
  toFun p := by
    obtain ⟨hdisj, hun, hA, _, hβ⟩ := (mem_admissiblePartitions_iff).mp p.2
    refine ⟨p.1.1, (mem_blockingIdeals_iff).mpr ⟨?_, ?_, ?_⟩⟩
    · intro hα
      have hmem : α ∈ (p.1.1 : Set P) ∪ (p.1.2 : Set P) := Or.inl hα
      rw [hun] at hmem
      exact hmem rfl
    · exact fun hβD ↦ Set.disjoint_left.mp hdisj hβD hβ
    · intro y x hyx hx
      rcases hx with rfl | hxD
      · rcases lt_or_eq_of_le hyx with hlt | rfl
        · exact Or.inr (hA ((mem_constantIdeal_iff).mpr hlt))
        · exact Or.inl rfl
      · exact Or.inr (p.1.1.lower hyx hxD)
  invFun T := by
    refine ⟨(T.1, (insertAlpha T).compl), (mem_admissiblePartitions_iff).mpr ?_⟩
    obtain ⟨hα, hβ, _⟩ := (mem_blockingIdeals_iff).mp T.2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [LowerSet.coe_compl, Set.disjoint_compl_right_iff_subset]
      exact le_insertAlpha T
    · ext x
      simp only [LowerSet.coe_compl, coe_insertAlpha, Set.mem_union, SetLike.mem_coe,
        Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      constructor
      · rintro (hxT | ⟨hne, _⟩)
        · exact fun hxa ↦ hα (hxa ▸ hxT)
        · exact hne
      · intro hne
        by_cases hxT : x ∈ T.1
        · exact Or.inl hxT
        · exact Or.inr ⟨hne, hxT⟩
    · intro z hz
      rw [mem_constantIdeal_iff] at hz
      have hmem : z ∈ insertAlpha T := (insertAlpha T).lower hz.le
        ((mem_insertAlpha_iff T α).mpr (Or.inl rfl))
      exact ((mem_insertAlpha_iff T z).mp hmem).resolve_left hz.ne
    · intro z hz
      rw [SetLike.mem_coe, LowerSet.mem_compl_iff, mem_insertAlpha_iff, not_or]
      exact ⟨hz.ne.symm, fun hzT ↦ hα (T.1.lower hz.le hzT)⟩
    · rw [LowerSet.mem_compl_iff, mem_insertAlpha_iff, not_or]
      exact ⟨h.ne.symm, hβ⟩
  left_inv p := by
    obtain ⟨hdisj, hun, _, _, _⟩ := (mem_admissiblePartitions_iff).mp p.2
    refine Subtype.ext (Prod.ext rfl (UpperSet.ext ?_))
    ext x
    simp only [LowerSet.coe_compl, coe_insertAlpha, Set.mem_compl_iff, Set.mem_insert_iff,
      not_or]
    constructor
    · rintro ⟨hne, hxD⟩
      have hmem : x ∈ ({α} : Set P)ᶜ := hne
      rw [← hun] at hmem
      exact hmem.resolve_left hxD
    · intro hxU
      refine ⟨?_, Set.disjoint_right.mp hdisj hxU⟩
      intro hxa
      have hmem : x ∈ (p.1.1 : Set P) ∪ (p.1.2 : Set P) := Or.inr hxU
      rw [hun] at hmem
      exact hmem hxa
  right_inv T := Subtype.ext rfl

@[simp] lemma coe_admissiblePartitionsEquivBlockingIdeals {P : Type*} [PartialOrder P]
    {α β : P} (h : Incomparable α β) (p : AdmissiblePartitions P α β) :
    (admissiblePartitionsEquivBlockingIdeals h p).1 = p.1.1 := by
  rw [admissiblePartitionsEquivBlockingIdeals]
  rfl

@[simp] lemma coe_admissiblePartitionsEquivBlockingIdeals_symm {P : Type*} [PartialOrder P]
    {α β : P} (h : Incomparable α β) (T : BlockingIdeals P α β) :
    ((admissiblePartitionsEquivBlockingIdeals h).symm T).1 =
      (T.1, (insertAlpha T).compl) := by
  rw [admissiblePartitionsEquivBlockingIdeals]
  rfl

/-- Section 1.2 (`eq:admissible-partition`, `blocking_ideals.tex:267-276`):
`e(P; α < β) = ∑ (D, U) ∈ AdmissiblePartitions P α β, e(D) * e(U)`. -/
theorem linExtBeforeCount_eq_sum_admissiblePartitions {P : Type*} [PartialOrder P] [Fintype P]
    {α β : P} (h : Incomparable α β) :
    linExtBeforeCount P α β =
      ∑ p ∈ (finite_admissiblePartitions α β).toFinset,
        linExtCount ↥(p.1 : Set P) * linExtCount ↥(p.2 : Set P) := by
  classical
  let f : LowerSet P → LowerSet P × UpperSet P := fun T ↦
    if hT : T ∈ BlockingIdeals P α β then
      ((admissiblePartitionsEquivBlockingIdeals h).symm ⟨T, hT⟩).1
    else (T, ⊤)
  have hf_eq : ∀ {T} (hT : T ∈ BlockingIdeals P α β),
      f T = ((admissiblePartitionsEquivBlockingIdeals h).symm ⟨T, hT⟩).1 := fun hT ↦ by
    dsimp only [f]
    split_ifs
    rfl
  rw [cor_refine h]
  refine Finset.sum_nbij' f Prod.fst ?_ ?_ ?_ ?_ ?_
  · intro T hT
    have hT' : T ∈ BlockingIdeals P α β := (finite_blockingIdeals α β).mem_toFinset.mp hT
    rw [hf_eq hT', Set.Finite.mem_toFinset]
    exact ((admissiblePartitionsEquivBlockingIdeals h).symm ⟨T, hT'⟩).2
  · intro p hp
    have hp' : p ∈ AdmissiblePartitions P α β :=
      (finite_admissiblePartitions α β).mem_toFinset.mp hp
    rw [Set.Finite.mem_toFinset,
      ← coe_admissiblePartitionsEquivBlockingIdeals h ⟨p, hp'⟩]
    exact (admissiblePartitionsEquivBlockingIdeals h ⟨p, hp'⟩).2
  · intro T hT
    have hT' : T ∈ BlockingIdeals P α β := (finite_blockingIdeals α β).mem_toFinset.mp hT
    rw [hf_eq hT', coe_admissiblePartitionsEquivBlockingIdeals_symm]
  · intro p hp
    have hp' : p ∈ AdmissiblePartitions P α β :=
      (finite_admissiblePartitions α β).mem_toFinset.mp hp
    have hp1 : p.1 ∈ BlockingIdeals P α β := by
      rw [← coe_admissiblePartitionsEquivBlockingIdeals h ⟨p, hp'⟩]
      exact (admissiblePartitionsEquivBlockingIdeals h ⟨p, hp'⟩).2
    have heq : (⟨p.1, hp1⟩ : BlockingIdeals P α β) =
        admissiblePartitionsEquivBlockingIdeals h ⟨p, hp'⟩ :=
      Subtype.ext (coe_admissiblePartitionsEquivBlockingIdeals h ⟨p, hp'⟩).symm
    rw [hf_eq hp1, heq, Equiv.symm_apply_apply]
  · intro T hT
    have hT' : T ∈ BlockingIdeals P α β := (finite_blockingIdeals α β).mem_toFinset.mp hT
    rw [hf_eq hT', coe_admissiblePartitionsEquivBlockingIdeals_symm]
    congr 1
    rw [linExtCount_def, linExtCount_def]
    exact OrderIso.linearExtensionCount_eq
      (subtypeOrderIsoOfEq (Eq.symm (by rw [LowerSet.coe_compl, coe_insertAlpha])))

/-- Section 4.3 (`blocking_ideals.tex:1412`): `e(P) = e(P; α < β) + e(P; β < α)`. -/
theorem linExtCount_eq_add_incomparable {P : Type*} [PartialOrder P] [Fintype P] {α β : P}
    (h : Incomparable α β) :
    linExtCount P = linExtBeforeCount P α β + linExtBeforeCount P β α := by
  classical
  have : Finite (LinExtBefore P α β) := Subtype.finite
  have : Finite (LinExtBefore P β α) := Subtype.finite
  let f : LinExt P → LinExtBefore P α β ⊕ LinExtBefore P β α := fun e ↦
    if hab : e.1.symm α < e.1.symm β then Sum.inl ⟨e, hab⟩
    else Sum.inr ⟨e, lt_of_le_of_ne (not_lt.mp hab) (e.1.symm.injective.ne h.ne.symm)⟩
  have heq : LinExt P ≃ LinExtBefore P α β ⊕ LinExtBefore P β α :=
    { toFun := f
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun e ↦ by dsimp only [f]; split_ifs <;> rfl
      right_inv := by
        rintro (⟨e, hab⟩ | ⟨e, hba⟩)
        · change f e = Sum.inl ⟨e, hab⟩; simp [f, hab]
        · change f e = Sum.inr ⟨e, hba⟩; simp [f, lt_asymm hba] }
  rw [linExtCount_eq_natCard, linExtBeforeCount_def, linExtBeforeCount_def,
    Nat.card_congr heq, Nat.card_sum]

/-- Section 4.3 (`blocking_ideals.tex:1412`) and Section 2.1 (`cor-refine`):
`e(P) = ∑ T ∈ B_P(α, β), e(T) * e(P \ (T ∪ {α})) + ∑ S ∈ B_P(β, α), e(S) * e(P \ (S ∪ {β}))`. -/
theorem cor_split {P : Type*} [PartialOrder P] [Finite P] {α β : P} (h : Incomparable α β) :
    linExtCount P =
      (∑ T ∈ (finite_blockingIdeals α β).toFinset,
        linExtCount ↥(T : Set P) * linExtCount ↥((insert α (T : Set P))ᶜ)) +
      (∑ S ∈ (finite_blockingIdeals β α).toFinset,
        linExtCount ↥(S : Set P) * linExtCount ↥((insert β (S : Set P))ᶜ)) := by
  let _ := Fintype.ofFinite P
  rw [linExtCount_eq_add_incomparable h, cor_refine h, cor_refine h.symm]

/-! ### Section 2.2: Structure of blocking ideals (`thm-blocking-structure`) -/

/-- Section 2.2 (`thm-blocking-structure`, `blocking_ideals.tex:608-652`): `D_P(α, β)` is an
order ideal in `P`. -/
theorem isLowerSet_completeIdeal (P : Type*) [PartialOrder P] (α β : P) :
    IsLowerSet (completeIdeal P α β) := by
  intro y x hyx hx
  rw [mem_completeIdeal_iff] at hx ⊢
  exact ⟨fun hα ↦ hx.1 (hα.trans hyx), fun hβ ↦ hx.2 (hβ.trans hyx)⟩

/-- Section 2.2 (`thm-blocking-structure`, `blocking_ideals.tex:640-652`):
`T ∈ BlockingIdeals P α β ↔ A_P(α) ≤ T ≤ D_P(α, β)`. -/
theorem mem_blockingIdeals_iff_completeIdeal {P : Type*} [PartialOrder P] {α β : P}
    (_h : Incomparable α β) (T : LowerSet P) :
    T ∈ BlockingIdeals P α β ↔
      constantIdealLowerSet P α ≤ T ∧ T ≤ completeIdealLowerSet P α β := by
  rw [mem_blockingIdeals_iff]
  constructor
  · rintro ⟨hα, hβ, hins⟩
    refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · rw [SetLike.mem_coe, mem_constantIdealLowerSet_iff] at hz
      rcases hins hz.le (Set.mem_insert α (T : Set P)) with hza | hzT
      · subst hza; exact (lt_irrefl _ hz).elim
      · exact hzT
    · rw [SetLike.mem_coe, mem_completeIdealLowerSet_iff]
      exact ⟨fun hαz ↦ hα (T.lower hαz hz), fun hβz ↦ hβ (T.lower hβz hz)⟩
  · rintro ⟨hA, hD⟩
    refine ⟨fun hα ↦ ((mem_completeIdealLowerSet_iff).mp (hD hα)).1 le_rfl,
      fun hβ ↦ ((mem_completeIdealLowerSet_iff).mp (hD hβ)).2 le_rfl, fun y x hyx hx ↦ ?_⟩
    rcases hx with rfl | hxT
    · exact (lt_or_eq_of_le hyx).elim
        (fun hlt ↦ Or.inr (hA ((mem_constantIdealLowerSet_iff).mpr hlt)))
        (fun heq ↦ heq ▸ Or.inl rfl)
    · exact Or.inr (T.lower hyx hxT)

/-- Section 2.2 (`thm-blocking-structure`, `blocking_ideals.tex:640-652`): canonical bijection
`BlockingIdeals P α β ≃ LowerSet (variablePart P α β)`. -/
def blockingIdealsEquivLowerSetVariablePart {P : Type*} [PartialOrder P] {α β : P}
    (h : Incomparable α β) :
    BlockingIdeals P α β ≃ LowerSet ↥(variablePart P α β) where
  toFun T := ⟨{z : ↥(variablePart P α β) | z.1 ∈ T.1}, fun _ _ hxy hy ↦ T.1.lower hxy hy⟩
  invFun V :=
    have hlow : IsLowerSet
        (constantIdeal P α ∪ Subtype.val '' (V : Set ↥(variablePart P α β))) := by
      intro x y hyx hx
      rcases hx with hxA | ⟨z, hzV, hzy⟩
      · rw [mem_constantIdeal_iff] at hxA
        exact Or.inl ((mem_constantIdeal_iff).mpr (lt_of_le_of_lt hyx hxA))
      · obtain ⟨hnαz, hnβz, _⟩ := (mem_variablePart_iff).mp z.2
        have hyz : y ≤ z.1 := hzy ▸ hyx
        have hnαy : ¬ α ≤ y := fun hαy ↦ hnαz (hαy.trans hyz)
        by_cases hyα : y ≤ α
        · exact Or.inl ((mem_constantIdeal_iff).mpr (lt_of_le_not_ge hyα hnαy))
        · exact Or.inr ⟨⟨y, (mem_variablePart_iff).mpr
            ⟨hnαy, fun hβy ↦ hnβz (hβy.trans hyz), hyα⟩⟩, V.lower hyz hzV, rfl⟩
    let S : LowerSet P :=
      ⟨constantIdeal P α ∪ Subtype.val '' (V : Set ↥(variablePart P α β)), hlow⟩
    have hS : S ∈ BlockingIdeals P α β := by
      rw [mem_blockingIdeals_iff_completeIdeal h]
      refine ⟨fun z hz ↦ Or.inl ((mem_constantIdeal_iff).mpr
        ((mem_constantIdealLowerSet_iff).mp hz)), fun z hz ↦ ?_⟩
      rw [SetLike.mem_coe, mem_completeIdealLowerSet_iff]
      rcases hz with hzA | ⟨w, _, rfl⟩
      · rw [mem_constantIdeal_iff] at hzA
        exact ⟨not_le_of_gt hzA, fun hβz ↦ h.not_ge (hβz.trans hzA.le)⟩
      · obtain ⟨hnαw, hnβw, _⟩ := (mem_variablePart_iff).mp w.2
        exact ⟨hnαw, hnβw⟩
    ⟨S, hS⟩
  left_inv T := by
    obtain ⟨hA, hD⟩ := (mem_blockingIdeals_iff_completeIdeal h T.1).mp T.2
    refine Subtype.ext (SetLike.ext fun x ↦ ?_)
    change x ∈ constantIdeal P α ∪ Subtype.val '' {z : ↥(variablePart P α β) | z.1 ∈ T.1} ↔
      x ∈ T.1
    rw [Set.mem_union, Set.mem_image]
    refine ⟨fun hx ↦ hx.elim
      (fun hxA ↦ hA ((mem_constantIdealLowerSet_iff).mpr ((mem_constantIdeal_iff).mp hxA)))
      (fun ⟨_, hxT, hzx⟩ ↦ hzx ▸ hxT), fun hxT ↦ ?_⟩
    have hxD := hD hxT
    rw [SetLike.mem_coe, mem_completeIdealLowerSet_iff] at hxD
    by_cases hxα : x ≤ α
    · exact Or.inl ((mem_constantIdeal_iff).mpr (lt_of_le_not_ge hxα hxD.1))
    · exact Or.inr ⟨⟨x, (mem_variablePart_iff).mpr ⟨hxD.1, hxD.2, hxα⟩⟩, hxT, rfl⟩
  right_inv V := by
    ext z
    change z.1 ∈ constantIdeal P α ∪ Subtype.val '' (V : Set ↥(variablePart P α β)) ↔ z ∈ V
    rw [Set.mem_union, Subtype.val_injective.mem_set_image, mem_constantIdeal_iff]
    exact or_iff_right fun hzA ↦ ((mem_variablePart_iff).mp z.2).2.2 hzA.le

@[simp] lemma mem_blockingIdealsEquivLowerSetVariablePart_iff {P : Type*} [PartialOrder P]
    {α β : P} (h : Incomparable α β) (T : BlockingIdeals P α β) (z : ↥(variablePart P α β)) :
    z ∈ blockingIdealsEquivLowerSetVariablePart h T ↔ z.1 ∈ T.1 := by
  rw [blockingIdealsEquivLowerSetVariablePart]; rfl

@[simp] lemma coe_blockingIdealsEquivLowerSetVariablePart_symm {P : Type*} [PartialOrder P]
    {α β : P} (h : Incomparable α β) (V : LowerSet ↥(variablePart P α β)) :
    (((blockingIdealsEquivLowerSetVariablePart h).symm V).1 : Set P) =
      constantIdeal P α ∪ Subtype.val '' (V : Set ↥(variablePart P α β)) := by
  rw [blockingIdealsEquivLowerSetVariablePart]; rfl

/-- Section 2.2 (`thm-blocking-structure`, `blocking_ideals.tex:640-652`):
`T ∈ BlockingIdeals P α β` iff `T = A_P(α) ∪ V` for some order ideal `V` of `G_P(α, β)`. -/
theorem mem_blockingIdeals_iff_exists_variablePart {P : Type*} [PartialOrder P] {α β : P}
    (h : Incomparable α β) (T : LowerSet P) :
    T ∈ BlockingIdeals P α β ↔
      ∃ V : LowerSet ↥(variablePart P α β),
        (T : Set P) = constantIdeal P α ∪ Subtype.val '' (V : Set ↥(variablePart P α β)) := by
  constructor
  · intro hT
    refine ⟨blockingIdealsEquivLowerSetVariablePart h ⟨T, hT⟩, ?_⟩
    have heq := (blockingIdealsEquivLowerSetVariablePart h).left_inv ⟨T, hT⟩
    exact (congrArg (fun X : BlockingIdeals P α β ↦ (X.1 : Set P)) heq).symm.trans
      (coe_blockingIdealsEquivLowerSetVariablePart_symm h _)
  · rintro ⟨V, hV⟩
    have hT : T = ((blockingIdealsEquivLowerSetVariablePart h).symm V).1 :=
      SetLike.ext' (hV.trans (coe_blockingIdealsEquivLowerSetVariablePart_symm h V).symm)
    rw [hT]
    exact ((blockingIdealsEquivLowerSetVariablePart h).symm V).2

end

end Papers.arxiv_2501_11073
