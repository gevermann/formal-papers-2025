module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Adaricheva, A. Mata, S. Silberger, A.
   Zamojska-Dzienio, "Conjecture on Maximal Sublattices of Finite Semidistributive Lattices and
   Beyond", arXiv:2507.22682 (v3), https://arxiv.org/abs/2507.22682, DOI:
   https://doi.org/10.46298/dmtcs.16374. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Order.Lattice.OrdinalSum
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Irreducible
public import Mathlib.Order.LatticeIntervals
public import Papers.arxiv_2507_22682.Defs

import Mathlib.Order.Preorder.Finite

/-!
# General Observations on Complements of Maximal Sublattices

Formalization of Section 3 of `arXiv:2507.22682v3`, covering Observations 3.1–3.8
(`obs0`, `irreducible`, `maxmeetirreducible`, `Cconnected`, `obs1`, `1maxORmin`, `everywhere`,
and `maxm`), using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2507_22682

private theorem exists_le_minimal_finite {L : Type*} [Preorder L] [Finite L]
    {p : L → Prop} {a : L} (ha : p a) : ∃ b ≤ a, Minimal p b := by
  obtain ⟨b, hab, hb⟩ := Finite.exists_le_maximal (α := Lᵒᵈ)
    (p := fun x ↦ p (OrderDual.ofDual x)) (a := OrderDual.toDual a) ha
  exact ⟨OrderDual.ofDual b, hab, ⟨hb.1, fun _ hy hyb ↦ hb.2 hy hyb⟩⟩

/-! ### 1. Comparable Elements, Unique Atoms/Coatoms, and Indecomposable Components -/

section Indecomposability

/-- Adjoining a principal down-set of a globally comparable element to a sublattice gives a
sublattice. -/
theorem obs0_isSublattice_union_Iic {L : Type*} [Lattice L] (S : Sublattice L) {x : L}
    (hx : ∀ y : L, x ≤ y ∨ y ≤ x) : IsSublattice ((S : Set L) ∪ Set.Iic x) := by
  refine ⟨fun a ha b hb ↦ ?_, fun a ha b hb ↦ ?_⟩
  · rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact Or.inl (S.sup_mem ha hb)
    · rcases hx a with hxa | hax
      · exact Or.inl ((sup_eq_left.mpr (hb.trans hxa)).symm ▸ ha)
      · exact Or.inr (sup_le hax hb)
    · rcases hx b with hxb | hbx
      · exact Or.inl ((sup_eq_right.mpr (ha.trans hxb)).symm ▸ hb)
      · exact Or.inr (sup_le ha hbx)
    · exact Or.inr (sup_le ha hb)
  · rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact Or.inl (S.inf_mem ha hb)
    · exact Or.inr (inf_le_right.trans hb)
    · exact Or.inr (inf_le_left.trans ha)
    · exact Or.inr (inf_le_left.trans ha)

/-- Adjoining a principal up-set of a globally comparable element to a sublattice gives a
sublattice. -/
theorem obs0_isSublattice_union_Ici {L : Type*} [Lattice L] (S : Sublattice L) {x : L}
    (hx : ∀ y : L, x ≤ y ∨ y ≤ x) : IsSublattice ((S : Set L) ∪ Set.Ici x) := by
  have hdual : IsSublattice (OrderDual.ofDual ⁻¹' ((S : Set L) ∪ Set.Ici x)) := by
    have h := obs0_isSublattice_union_Iic (dualSublattice S)
      fun y ↦ (hx (OrderDual.ofDual y)).symm
    rwa [dualSublattice_def] at h
  exact isSublattice_preimage_ofDual.mp hdual

private theorem obs0_cases {L : Type*} [Lattice L] {M : Sublattice L}
    (hM : IsMaximalSublattice M) {x : L} (hx : ∀ y : L, x ≤ y ∨ y ≤ x) :
    complSet M = {x} ∨ (x ∈ M ∧ (complSet M ⊆ Set.Iio x ∨ complSet M ⊆ Set.Ioi x)) := by
  let S₁ : Sublattice L :=
    Sublattice.ofIsSublattice ((M : Set L) ∪ Set.Iic x) (obs0_isSublattice_union_Iic M hx)
  let S₂ : Sublattice L :=
    Sublattice.ofIsSublattice ((M : Set L) ∪ Set.Ici x) (obs0_isSublattice_union_Ici M hx)
  rcases (show M ≤ S₁ from Set.subset_union_left).eq_or_lt with h₁ | h₁
  · right
    have hxM : x ∈ M := (SetLike.ext_iff.mp h₁ x).mpr (Set.mem_union_right _ le_rfl)
    refine ⟨hxM, Or.inr fun y hy ↦ ?_⟩
    have hy_not : y ∉ Set.Iic x := fun hyx ↦ (mem_complSet_iff M y).mp hy
      ((SetLike.ext_iff.mp h₁ y).mpr (Set.mem_union_right _ hyx))
    exact lt_of_le_of_ne ((hx y).resolve_right hy_not) fun hxy ↦ hy_not (hxy ▸ le_rfl)
  · rcases (show M ≤ S₂ from Set.subset_union_left).eq_or_lt with h₂ | h₂
    · right
      have hxM : x ∈ M := (SetLike.ext_iff.mp h₂ x).mpr (Set.mem_union_right _ le_rfl)
      refine ⟨hxM, Or.inl fun y hy ↦ ?_⟩
      have hy_not : y ∉ Set.Ici x := fun hxy ↦ (mem_complSet_iff M y).mp hy
        ((SetLike.ext_iff.mp h₂ y).mpr (Set.mem_union_right _ hxy))
      exact lt_of_le_of_ne ((hx y).resolve_left hy_not) fun hxy ↦ hy_not (hxy ▸ le_rfl)
    · left
      have htop₁ : S₁ = ⊤ := hM.eq_top_of_lt h₁
      have htop₂ : S₂ = ⊤ := hM.eq_top_of_lt h₂
      have mem_of_top : ∀ y ∈ complSet M, y = x := fun y hy ↦ by
        have hy₁ : y ∈ Set.Iic x :=
          (htop₁ ▸ Sublattice.mem_top y : y ∈ S₁).resolve_left ((mem_complSet_iff M y).mp hy)
        have hy₂ : y ∈ Set.Ici x :=
          (htop₂ ▸ Sublattice.mem_top y : y ∈ S₂).resolve_left ((mem_complSet_iff M y).mp hy)
        exact le_antisymm hy₁ hy₂
      obtain ⟨c, hc⟩ := hM.complSet_nonempty
      exact Set.Subset.antisymm (fun y hy ↦ Set.mem_singleton_iff.mpr (mem_of_top y hy))
        (Set.singleton_subset_iff.mpr (mem_of_top c hc ▸ hc))

/-- If `x` is comparable to every element of `L`, then the complement of any maximal sublattice
is contained entirely in `Set.Iic x` or in `Set.Ici x`. -/
theorem obs0 {L : Type*} [Lattice L] {M : Sublattice L} (hM : IsMaximalSublattice M) {x : L}
    (hx : ∀ y : L, x ≤ y ∨ y ≤ x) : complSet M ⊆ Set.Iic x ∨ complSet M ⊆ Set.Ici x := by
  rcases obs0_cases hM hx with hsing | ⟨-, hio | hoi⟩
  · exact Or.inl fun y hy ↦ by rw [hsing] at hy; exact hy ▸ le_rfl
  · exact Or.inl (hio.trans Set.Iio_subset_Iic_self)
  · exact Or.inr (hoi.trans Set.Ioi_subset_Ici_self)

/-- When `1 < (complSet M).ncard`, a globally comparable element `x` belongs to `M` and
`complSet M` lies strictly below or strictly above `x`. -/
theorem obs0_of_one_lt_ncard {L : Type*} [Lattice L] {M : Sublattice L}
    (hM : IsMaximalSublattice M) {x : L} (hx : ∀ y : L, x ≤ y ∨ y ≤ x)
    (hcard : 1 < (complSet M).ncard) :
    x ∈ M ∧ (complSet M ⊆ Set.Iio x ∨ complSet M ⊆ Set.Ioi x) := by
  rcases obs0_cases hM hx with hsing | hmain
  · simp [hsing] at hcard
  · exact hmain

/-- In a finite bounded lattice, a unique atom is comparable to every element. -/
theorem comparable_of_unique_atom {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] {a : L}
    (ha : IsAtom a ∧ ∀ b : L, IsAtom b → b = a) : ∀ y : L, a ≤ y ∨ y ≤ a := by
  intro y
  by_cases hy : y = ⊥
  · exact Or.inr (hy ▸ bot_le)
  · obtain ⟨b, hby, hbmin⟩ := exists_le_minimal_finite (p := fun z : L ↦ z ≠ ⊥ ∧ z ≤ y)
      ⟨hy, le_rfl⟩
    have hb_atom : IsAtom b := ⟨hbmin.prop.1, fun c hcb ↦ by
      by_contra hc
      exact hbmin.not_prop_of_lt hcb ⟨hc, hcb.le.trans hbmin.prop.2⟩⟩
    exact Or.inl ((ha.2 b hb_atom) ▸ hby)

/-- In a finite bounded lattice, a unique coatom is comparable to every element. -/
theorem comparable_of_unique_coatom {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] {c : L}
    (hc : IsCoatom c ∧ ∀ b : L, IsCoatom b → b = c) : ∀ y : L, c ≤ y ∨ y ≤ c := by
  intro y
  have hcomp := comparable_of_unique_atom
    ⟨hc.1.dual, fun b hb ↦ OrderDual.ofDual.injective
      (hc.2 (OrderDual.ofDual b) (isAtom_dual_iff_isCoatom.mp hb))⟩
    (OrderDual.toDual y)
  exact hcomp.symm

/-- If a finite bounded lattice has a unique atom `a`, the complement of any maximal sublattice
lies in `Set.Iic a` or `Set.Ici a`. -/
theorem complSet_subset_Iic_or_Ici_of_unique_atom {L : Type*} [Lattice L] [BoundedOrder L]
    [Finite L] {M : Sublattice L} (hM : IsMaximalSublattice M) {a : L}
    (ha : IsAtom a ∧ ∀ b : L, IsAtom b → b = a) :
    complSet M ⊆ Set.Iic a ∨ complSet M ⊆ Set.Ici a :=
  obs0 hM (comparable_of_unique_atom ha)

/-- If a finite bounded lattice has a unique atom `a` and `1 < (complSet M).ncard`, then
`complSet M ⊆ Set.Ici a`. -/
theorem complSet_subset_Ici_of_unique_atom {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {M : Sublattice L} (hM : IsMaximalSublattice M) {a : L}
    (ha : IsAtom a ∧ ∀ b : L, IsAtom b → b = a) (hcard : 1 < (complSet M).ncard) :
    complSet M ⊆ Set.Ici a := by
  rcases (obs0_of_one_lt_ncard hM (comparable_of_unique_atom ha) hcard).2 with hio | hoi
  · exfalso
    obtain ⟨b, hbM, hbne⟩ := Set.exists_ne_of_one_lt_ncard hcard ⊥
    exact hbne (ha.1.lt_iff.mp (hio hbM))
  · exact hoi.trans Set.Ioi_subset_Ici_self

/-- If a finite bounded lattice has a unique coatom `c`, the complement of any maximal sublattice
lies in `Set.Iic c` or `Set.Ici c`. -/
theorem complSet_subset_Iic_or_Ici_of_unique_coatom {L : Type*} [Lattice L] [BoundedOrder L]
    [Finite L] {M : Sublattice L} (hM : IsMaximalSublattice M) {c : L}
    (hc : IsCoatom c ∧ ∀ b : L, IsCoatom b → b = c) :
    complSet M ⊆ Set.Iic c ∨ complSet M ⊆ Set.Ici c :=
  obs0 hM (comparable_of_unique_coatom hc)

/-- If a finite bounded lattice has a unique coatom `c` and `1 < (complSet M).ncard`, then
`complSet M ⊆ Set.Iic c`. -/
theorem complSet_subset_Iic_of_unique_coatom {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {M : Sublattice L} (hM : IsMaximalSublattice M) {c : L}
    (hc : IsCoatom c ∧ ∀ b : L, IsCoatom b → b = c) (hcard : 1 < (complSet M).ncard) :
    complSet M ⊆ Set.Iic c := by
  rcases (obs0_of_one_lt_ncard hM (comparable_of_unique_coatom hc) hcard).2 with hio | hoi
  · exact hio.trans Set.Iio_subset_Iic_self
  · exfalso
    obtain ⟨b, hbM, hbne⟩ := Set.exists_ne_of_one_lt_ncard hcard ⊤
    exact hbne (hc.1.dual.lt_iff.mp (hoi hbM))

/-- In a glued ordinal sum `OrdinalSum L₁ L₂`, the complement of any maximal sublattice lies
within one of the two summands. -/
theorem obs0_ordinalSum {L₁ L₂ : Type*} [Lattice L₁] [OrderTop L₁] [Lattice L₂] [OrderBot L₂]
    {M : Sublattice (OrdinalSum L₁ L₂)} (hM : IsMaximalSublattice M) :
    complSet M ⊆ Set.range OrdinalSum.inl ∨ complSet M ⊆ Set.range OrdinalSum.inr := by
  have hcomp : ∀ y : OrdinalSum L₁ L₂, OrdinalSum.inl ⊤ ≤ y ∨ y ≤ OrdinalSum.inl ⊤ := by
    intro y
    rcases OrdinalSum.eq_inl_or_eq_inr y with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact Or.inr (OrdinalSum.inl_le_inl.mpr le_top)
    · exact Or.inl (OrdinalSum.inl_le_inr ⊤ b)
  rcases obs0 hM hcomp with h | h
  · left
    intro y hy
    rcases OrdinalSum.eq_inl_or_eq_inr y with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact ⟨a, rfl⟩
    · obtain ⟨rfl, -⟩ := OrdinalSum.inr_le_inl_iff.mp (h hy)
      exact ⟨⊤, OrdinalSum.inl_top_eq_inr_bot⟩
  · right
    intro y hy
    rcases OrdinalSum.eq_inl_or_eq_inr y with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · have hle : (OrdinalSum.inl ⊤ : OrdinalSum L₁ L₂) ≤ OrdinalSum.inl a := h hy
      rw [OrdinalSum.inl_le_inl] at hle
      exact ⟨⊥, (top_le_iff.mp hle) ▸ OrdinalSum.inl_top_eq_inr_bot.symm⟩
    · exact ⟨b, rfl⟩

/-- If `L` decomposes as a glued ordinal sum via `e : L ≃o OrdinalSum L₁ L₂`, then `complSet M`
lies inside `Set.Iic x` or `Set.Ici x` around the gluing node `x = e.symm (OrdinalSum.inl ⊤)`. -/
theorem obs0_indecomposable_component {L L₁ L₂ : Type*} [Lattice L] [Lattice L₁] [OrderTop L₁]
    [Lattice L₂] [OrderBot L₂] (e : L ≃o OrdinalSum L₁ L₂) {M : Sublattice L}
    (hM : IsMaximalSublattice M) :
    let x := e.symm (OrdinalSum.inl ⊤)
    complSet M ⊆ Set.Iic x ∨ complSet M ⊆ Set.Ici x := by
  intro x
  refine obs0 hM fun y ↦ ?_
  have hcomp : OrdinalSum.inl ⊤ ≤ e y ∨ e y ≤ OrdinalSum.inl ⊤ := by
    rcases OrdinalSum.eq_inl_or_eq_inr (e y) with ⟨a, hy⟩ | ⟨b, hy⟩
    · exact Or.inr (hy ▸ OrdinalSum.inl_le_inl.mpr le_top)
    · exact Or.inl (hy ▸ OrdinalSum.inl_le_inr ⊤ b)
  exact hcomp.imp (fun h ↦ e.symm_apply_le.mpr h) (fun h ↦ e.le_symm_apply.mpr h)

/-- In any finite bounded lattice, the complement of a maximal sublattice lies entirely inside an
indecomposable closed interval component `[a, b]`. -/
theorem obs0_exists_indecomposable_interval {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {M : Sublattice L} (hM : IsMaximalSublattice M) :
    ∃ (a b : L) (hab : a ≤ b),
      (let _ : Fact (a ≤ b) := ⟨hab⟩; IsIndecomposable (Set.Icc a b)) ∧
        complSet M ⊆ Set.Icc a b := by
  let K : Set L := {z : L | ∀ y : L, z ≤ y ∨ y ≤ z}
  obtain ⟨c, hc⟩ := hM.complSet_nonempty
  obtain ⟨a, -, hamax⟩ := Finite.exists_le_maximal (p := fun z : L ↦ z ∈ K ∧ z ≤ c)
    ⟨fun y ↦ Or.inl bot_le, bot_le⟩
  obtain ⟨b, -, hbmin⟩ := exists_le_minimal_finite (p := fun z : L ↦ z ∈ K ∧ c ≤ z)
    ⟨fun y ↦ Or.inr le_top, le_top⟩
  have hac : a ≤ c := hamax.prop.2
  have hcb : c ≤ b := hbmin.prop.2
  have hab : a ≤ b := hac.trans hcb
  refine ⟨a, b, hab, ?_, fun d hd ↦ ⟨?_, ?_⟩⟩
  · let _ : Fact (a ≤ b) := ⟨hab⟩
    rw [isIndecomposable_iff]
    intro u hu
    have huK : u.1 ∈ K := fun y ↦ by
      rcases hamax.prop.1 y with hay | hya
      · rcases hbmin.prop.1 y with hby | hyb
        · exact Or.inl (u.2.2.trans hby)
        · exact hu ⟨y, hay, hyb⟩
      · exact Or.inr (hya.trans u.2.1)
    rcases huK c with huc | hcu
    · exact Or.inl (Subtype.ext (hamax.eq_of_le ⟨huK, huc⟩ u.2.1).symm)
    · exact Or.inr (Subtype.ext (hbmin.eq_of_le ⟨huK, hcu⟩ u.2.2))
  · rcases obs0_cases hM hamax.prop.1 with hsing | ⟨-, hio | hoi⟩
    · rw [hsing] at hd; exact (Set.mem_singleton_iff.mp hd).ge
    · exact False.elim ((hio hc).not_ge hac)
    · exact (hoi hd).le
  · rcases obs0_cases hM hbmin.prop.1 with hsing | ⟨-, hio | hoi⟩
    · rw [hsing] at hd; exact (Set.mem_singleton_iff.mp hd).le
    · exact (hio hd).le
    · exact False.elim ((hoi hc).not_ge hcb)

end Indecomposability

/-! ### 2. Doubly Irreducible Elements and Connectedness -/

section IrreducibilityAndConnectedness

/-- The complement of a doubly irreducible element is a sublattice. -/
theorem isSublattice_compl_singleton_of_supIrred_infIrred {L : Type*} [Lattice L] {a : L}
    (hsup : SupIrred a) (hinf : InfIrred a) : IsSublattice ({a}ᶜ : Set L) :=
  ⟨fun _ hx _ hy hxy ↦ (hsup.2 hxy).elim hx hy,
   fun _ hx _ hy hxy ↦ (hinf.2 hxy).elim hx hy⟩

/-- The complement of a doubly irreducible element forms a maximal sublattice. -/
theorem isMaximalSublattice_compl_singleton_of_supIrred_infIrred {L : Type*} [Lattice L] {a : L}
    (hsup : SupIrred a) (hinf : InfIrred a) :
    IsMaximalSublattice (Sublattice.ofIsSublattice ({a}ᶜ : Set L)
      (isSublattice_compl_singleton_of_supIrred_infIrred hsup hinf)) := by
  let S : Sublattice L := Sublattice.ofIsSublattice ({a}ᶜ : Set L)
    (isSublattice_compl_singleton_of_supIrred_infIrred hsup hinf)
  rw [isMaximalSublattice_iff_isCoatom]
  refine ⟨fun htop ↦ ?_, fun T hST ↦ ?_⟩
  · exact ((SetLike.ext_iff.mp htop a).mpr (Sublattice.mem_top a) : a ∈ S) rfl
  · obtain ⟨x, hxT, hxS⟩ := Set.not_subset.mp fun hsub ↦ hST.not_ge hsub
    have hxa : x = a := by by_contra hne; exact hxS hne
    refine Sublattice.ext fun y ↦ ⟨fun _ ↦ Sublattice.mem_top y, fun _ ↦ ?_⟩
    by_cases hy : y = a
    · exact hy ▸ hxa ▸ hxT
    · exact hST.le hy

/-- If `M` is a maximal sublattice with nontrivial complement, no element of `complSet M` is
doubly irreducible. -/
theorem not_supIrred_and_infIrred_of_nontrivial {L : Type*} [Lattice L] {M : Sublattice L}
    (hM : IsMaximalSublattice M) (hne : (complSet M).Nontrivial) :
    ∀ a ∈ complSet M, ¬ (SupIrred a ∧ InfIrred a) := by
  rintro a ha ⟨hsup, hinf⟩
  let S : Sublattice L := Sublattice.ofIsSublattice ({a}ᶜ : Set L)
    (isSublattice_compl_singleton_of_supIrred_infIrred hsup hinf)
  have hMS : M ≤ S := fun _ hxM hxa ↦ (mem_complSet_iff M a).mp ha (hxa ▸ hxM)
  obtain ⟨b, hbC, hba⟩ := hne.exists_ne a
  have hlt : M < S := lt_of_le_of_ne hMS fun heq ↦
    (mem_complSet_iff M b).mp hbC ((SetLike.ext_iff.mp heq b).mpr hba)
  exact (hM.eq_top_of_lt hlt ▸ Sublattice.mem_top a : a ∈ S) rfl

/-- If `M` is a maximal sublattice with `1 < (complSet M).ncard`, no element of `complSet M` is
doubly irreducible. -/
theorem not_supIrred_and_infIrred_of_one_lt_ncard {L : Type*} [Lattice L] {M : Sublattice L}
    (hM : IsMaximalSublattice M) (hcard : 1 < (complSet M).ncard) :
    ∀ a ∈ complSet M, ¬ (SupIrred a ∧ InfIrred a) :=
  not_supIrred_and_infIrred_of_nontrivial hM
    (Set.one_lt_ncard_iff_nontrivial_and_finite.mp hcard).1

/-- The complement of a maximal sublattice cannot be partitioned into two nonempty sets with no
comparability between them. -/
theorem Cconnected {L : Type*} [Lattice L] {M : Sublattice L} (hM : IsMaximalSublattice M)
    {C₁ C₂ : Set L} (hunion : complSet M = C₁ ∪ C₂) (hC₁ : C₁.Nonempty) (hC₂ : C₂.Nonempty) :
    ∃ x ∈ C₁, ∃ y ∈ C₂, x ≤ y ∨ y ≤ x := by
  by_contra hno
  push Not at hno
  have hsub : IsSublattice ((M : Set L) ∪ C₂) := by
    have hnotC₁ : ∀ z : L, z ∉ C₁ → z ∈ (M : Set L) ∪ C₂ := fun z hz ↦ by
      by_cases hzM : z ∈ M
      · exact Or.inl hzM
      · exact Or.inr ((hunion ▸ (mem_complSet_iff M z).mpr hzM).resolve_left hz)
    refine ⟨fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_⟩
    · rcases hx with hx | hx
      · rcases hy with hy | hy
        · exact Or.inl (M.sup_mem hx hy)
        · exact hnotC₁ (x ⊔ y) fun hxyC₁ ↦ (hno _ hxyC₁ _ hy).2 le_sup_right
      · exact hnotC₁ (x ⊔ y) fun hxyC₁ ↦ (hno _ hxyC₁ _ hx).2 le_sup_left
    · rcases hx with hx | hx
      · rcases hy with hy | hy
        · exact Or.inl (M.inf_mem hx hy)
        · exact hnotC₁ (x ⊓ y) fun hxyC₁ ↦ (hno _ hxyC₁ _ hy).1 inf_le_right
      · exact hnotC₁ (x ⊓ y) fun hxyC₁ ↦ (hno _ hxyC₁ _ hx).1 inf_le_left
  let T : Sublattice L := Sublattice.ofIsSublattice ((M : Set L) ∪ C₂) hsub
  obtain ⟨c₂, hc₂⟩ := hC₂
  have hlt : M < T := lt_of_le_of_ne Set.subset_union_left fun heq ↦
    (mem_complSet_iff M c₂).mp (hunion ▸ Or.inr hc₂)
      ((SetLike.ext_iff.mp heq c₂).mpr (Or.inr hc₂))
  obtain ⟨c₁, hc₁⟩ := hC₁
  have hc₁_not_T : c₁ ∉ T := fun hc₁T ↦
    hc₁T.elim ((mem_complSet_iff M c₁).mp (hunion ▸ Or.inl hc₁))
      fun hc₁₂ ↦ (hno _ hc₁ _ hc₁₂).1 le_rfl
  exact hc₁_not_T (hM.eq_top_of_lt hlt ▸ Sublattice.mem_top c₁)

/-- If `1 < (complSet M).ncard`, no element of `complSet M` is isolated. -/
theorem exists_comparable_ne_of_one_lt_ncard {L : Type*} [Lattice L] {M : Sublattice L}
    (hM : IsMaximalSublattice M) (hcard : 1 < (complSet M).ncard) :
    ∀ a ∈ complSet M, ∃ b ∈ complSet M, b ≠ a ∧ (a ≤ b ∨ b ≤ a) := by
  intro a ha
  have hunion : complSet M = {a} ∪ (complSet M \ {a}) := by
    ext x
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_sdiff, mem_complSet_iff]
    by_cases hxa : x = a
    · simp [hxa, (mem_complSet_iff M a).mp ha]
    · simp [hxa]
  obtain ⟨b₀, hb₀C, hb₀ne⟩ := Set.exists_ne_of_one_lt_ncard hcard a
  obtain ⟨x, hx, y, hy, hcomp⟩ := Cconnected hM hunion ⟨a, rfl⟩ ⟨b₀, hb₀C, hb₀ne⟩
  rw [Set.mem_singleton_iff] at hx
  subst hx
  exact ⟨y, hy.1, hy.2, hcomp⟩

end IrreducibilityAndConnectedness

/-! ### 3. `(0,1)`-Sublattices and Extremal Irreducibility -/

section ZeroOneAndExtremal

/-- If `M` is a maximal sublattice with nontrivial complement, then `⊥ ∈ M`. -/
theorem bot_mem_of_nontrivial {L : Type*} [Lattice L] [OrderBot L] {M : Sublattice L}
    (hM : IsMaximalSublattice M) (hne : (complSet M).Nontrivial) : (⊥ : L) ∈ M := by
  by_contra hbot
  have hsub : IsSublattice ((M : Set L) ∪ {⊥}) := by
    refine ⟨fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_⟩
    · rcases hx with hx | rfl <;> rcases hy with hy | rfl
      · exact Or.inl (M.sup_mem hx hy)
      · exact Or.inl (by simpa using hx)
      · exact Or.inl (by simpa using hy)
      · exact Or.inr (by simp)
    · rcases hx with hx | rfl <;> rcases hy with hy | rfl
      · exact Or.inl (M.inf_mem hx hy)
      · exact Or.inr (by simp)
      · exact Or.inr (by simp)
      · exact Or.inr (by simp)
  let T : Sublattice L := Sublattice.ofIsSublattice ((M : Set L) ∪ {⊥}) hsub
  have hlt : M < T := lt_of_le_of_ne Set.subset_union_left fun heq ↦
    hbot ((SetLike.ext_iff.mp heq ⊥).mpr (Or.inr rfl))
  obtain ⟨b, hbC, hbne⟩ := hne.exists_ne (⊥ : L)
  have hb_not_T : b ∉ T := fun hbT ↦ hbT.elim ((mem_complSet_iff M b).mp hbC) hbne
  exact hb_not_T (hM.eq_top_of_lt hlt ▸ Sublattice.mem_top b)

/-- If `M` is a maximal sublattice with nontrivial complement, then `⊤ ∈ M`. -/
theorem top_mem_of_nontrivial {L : Type*} [Lattice L] [OrderTop L] {M : Sublattice L}
    (hM : IsMaximalSublattice M) (hne : (complSet M).Nontrivial) : (⊤ : L) ∈ M := by
  have hdual : (complSet (dualSublattice M)).Nontrivial := by
    obtain ⟨a, ha, b, hb, hab⟩ := hne
    rw [complSet_dualSublattice]
    exact ⟨OrderDual.toDual a, ha, OrderDual.toDual b, hb,
      fun h ↦ hab (congrArg OrderDual.ofDual h)⟩
  exact (mem_dualSublattice_iff M (⊤ : L)).mp (bot_mem_of_nontrivial hM.dual hdual)

/-- If `M` is a maximal sublattice with `1 < (complSet M).ncard`, then `⊥ ∈ M`. -/
theorem bot_mem_of_one_lt_ncard {L : Type*} [Lattice L] [OrderBot L] {M : Sublattice L}
    (hM : IsMaximalSublattice M) (hcard : 1 < (complSet M).ncard) : (⊥ : L) ∈ M :=
  bot_mem_of_nontrivial hM (Set.one_lt_ncard_iff_nontrivial_and_finite.mp hcard).1

/-- If `M` is a maximal sublattice with `1 < (complSet M).ncard`, then `⊤ ∈ M`. -/
theorem top_mem_of_one_lt_ncard {L : Type*} [Lattice L] [OrderTop L] {M : Sublattice L}
    (hM : IsMaximalSublattice M) (hcard : 1 < (complSet M).ncard) : (⊤ : L) ∈ M :=
  top_mem_of_nontrivial hM (Set.one_lt_ncard_iff_nontrivial_and_finite.mp hcard).1

/-- If `M` is a maximal sublattice with `1 < (complSet M).ncard`, then `M` is a
`(0,1)`-sublattice. -/
theorem isZeroOneSublattice_of_one_lt_ncard {L : Type*} [Lattice L] [BoundedOrder L]
    {M : Sublattice L} (hM : IsMaximalSublattice M) (hcard : 1 < (complSet M).ncard) :
    IsZeroOneSublattice M :=
  (isZeroOneSublattice_iff M).mpr
    ⟨bot_mem_of_one_lt_ncard hM hcard, top_mem_of_one_lt_ncard hM hcard⟩

/-- If `L` has at least two distinct atoms, every maximal sublattice contains `⊥`. -/
theorem obs1_bot {L : Type*} [Lattice L] [OrderBot L] {M : Sublattice L}
    (hM : IsMaximalSublattice M) {a₁ a₂ : L} (ha₁ : IsAtom a₁) (ha₂ : IsAtom a₂)
    (hne : a₁ ≠ a₂) : (⊥ : L) ∈ M := by
  by_contra hbot
  by_cases ha₁M : a₁ ∈ M
  · by_cases ha₂M : a₂ ∈ M
    · exact hbot ((ha₁.inf_eq_bot_of_ne ha₂ hne) ▸ M.inf_mem ha₁M ha₂M)
    · exact hbot (bot_mem_of_nontrivial hM
        ⟨⊥, (mem_complSet_iff M _).mpr hbot, a₂, (mem_complSet_iff M _).mpr ha₂M,
          ha₂.ne_bot.symm⟩)
  · exact hbot (bot_mem_of_nontrivial hM
      ⟨⊥, (mem_complSet_iff M _).mpr hbot, a₁, (mem_complSet_iff M _).mpr ha₁M,
        ha₁.ne_bot.symm⟩)

/-- If `L` has at least two distinct coatoms, every maximal sublattice contains `⊤`. -/
theorem obs1_top {L : Type*} [Lattice L] [OrderTop L] {M : Sublattice L}
    (hM : IsMaximalSublattice M) {c₁ c₂ : L} (hc₁ : IsCoatom c₁) (hc₂ : IsCoatom c₂)
    (hne : c₁ ≠ c₂) : (⊤ : L) ∈ M :=
  (mem_dualSublattice_iff M (⊤ : L)).mp
    (obs1_bot hM.dual hc₁.dual hc₂.dual fun h ↦ hne (OrderDual.toDual.injective h))

/-- A maximal element of the complement of a `(0,1)`-sublattice is meet-irreducible. -/
theorem infIrred_of_maximal_complSet {L : Type*} [Lattice L] [BoundedOrder L] {S : Sublattice L}
    (hS : IsZeroOneSublattice S) {a : L} (ha : Maximal (· ∈ complSet S) a) : InfIrred a := by
  refine ⟨fun hmax ↦ (mem_complSet_iff S a).mp ha.prop ?_, fun b c hbc ↦ ?_⟩
  · rw [isMax_iff_eq_top.mp hmax]
    exact ((isZeroOneSublattice_iff S).mp hS).2
  · by_contra hne
    push Not at hne
    have hltb : a < b := lt_of_le_of_ne (hbc ▸ inf_le_left) hne.1.symm
    have hltc : a < c := lt_of_le_of_ne (hbc ▸ inf_le_right) hne.2.symm
    have hbS : b ∈ S := by
      by_contra hb; exact hltb.not_ge (ha.2 ((mem_complSet_iff S _).mpr hb) hltb.le)
    have hcS : c ∈ S := by
      by_contra hc; exact hltc.not_ge (ha.2 ((mem_complSet_iff S _).mpr hc) hltc.le)
    exact (mem_complSet_iff S a).mp ha.prop (hbc ▸ S.inf_mem hbS hcS)

/-- A minimal element of the complement of a `(0,1)`-sublattice is join-irreducible. -/
theorem supIrred_of_minimal_complSet {L : Type*} [Lattice L] [BoundedOrder L] {S : Sublattice L}
    (hS : IsZeroOneSublattice S) {c : L} (hc : Minimal (· ∈ complSet S) c) : SupIrred c := by
  have hS_dual : IsZeroOneSublattice (dualSublattice S) := by
    have h01 := (isZeroOneSublattice_iff S).mp hS
    exact (isZeroOneSublattice_iff (dualSublattice S)).mpr
      ⟨(mem_dualSublattice_iff S _).mpr h01.2, (mem_dualSublattice_iff S _).mpr h01.1⟩
  have hmax : Maximal (· ∈ complSet (dualSublattice S)) (OrderDual.toDual c) := by
    rw [complSet_dualSublattice]
    exact ⟨hc.1, fun _ hy hle ↦ hc.2 hy hle⟩
  exact infIrred_toDual.mp (infIrred_of_maximal_complSet hS_dual hmax)

/-- When `1 < (complSet M).ncard`, a maximal element of `complSet M` is meet-irreducible and not
join-irreducible. -/
theorem not_supIrred_of_maximal_complSet_of_one_lt_ncard {L : Type*} [Lattice L] [BoundedOrder L]
    {M : Sublattice L} (hM : IsMaximalSublattice M) (hcard : 1 < (complSet M).ncard) {a : L}
    (ha : Maximal (· ∈ complSet M) a) : InfIrred a ∧ ¬ SupIrred a := by
  have hinf : InfIrred a :=
    infIrred_of_maximal_complSet (isZeroOneSublattice_of_one_lt_ncard hM hcard) ha
  exact ⟨hinf, fun hsup ↦
    not_supIrred_and_infIrred_of_one_lt_ncard hM hcard a ha.prop ⟨hsup, hinf⟩⟩

/-- When `1 < (complSet M).ncard`, a minimal element of `complSet M` is join-irreducible and not
meet-irreducible. -/
theorem not_infIrred_of_minimal_complSet_of_one_lt_ncard {L : Type*} [Lattice L] [BoundedOrder L]
    {M : Sublattice L} (hM : IsMaximalSublattice M) (hcard : 1 < (complSet M).ncard) {c : L}
    (hc : Minimal (· ∈ complSet M) c) : SupIrred c ∧ ¬ InfIrred c := by
  have hsup : SupIrred c :=
    supIrred_of_minimal_complSet (isZeroOneSublattice_of_one_lt_ncard hM hcard) hc
  exact ⟨hsup, fun hinf ↦
    not_supIrred_and_infIrred_of_one_lt_ncard hM hcard c hc.prop ⟨hsup, hinf⟩⟩

end ZeroOneAndExtremal

/-! ### 4. Minimal and Maximal Element Dichotomies (`1maxORmin`) -/

section OneMaxOrMin

/-- Restriction of a sublattice `S` of `L` to the principal upset `Set.Ici a`. -/
@[expose] def sublatticeIci {L : Type*} [Lattice L] (S : Sublattice L) (a : L) :
    Sublattice (Set.Ici a) where
  carrier := {x : Set.Ici a | x.1 ∈ S}
  supClosed' _ hx _ hy := S.sup_mem hx hy
  infClosed' _ hx _ hy := S.inf_mem hx hy

theorem sublatticeIci_def {L : Type*} [Lattice L] (S : Sublattice L) (a : L) :
    (sublatticeIci S a : Set (Set.Ici a)) = {x : Set.Ici a | x.1 ∈ S} := by rfl

@[simp]
theorem mem_sublatticeIci_iff {L : Type*} [Lattice L] (S : Sublattice L) (a : L)
    (x : Set.Ici a) : x ∈ sublatticeIci S a ↔ x.1 ∈ S := by rfl

@[simp]
theorem complSet_sublatticeIci {L : Type*} [Lattice L] (S : Sublattice L) (a : L) :
    complSet (sublatticeIci S a) = {x : Set.Ici a | x.1 ∈ complSet S} := by
  rw [complSet_def, complSet_def, sublatticeIci_def]; rfl

/-- Restriction of a sublattice `S` of `L` to the principal downset `Set.Iic a`. -/
@[expose] def sublatticeIic {L : Type*} [Lattice L] (S : Sublattice L) (a : L) :
    Sublattice (Set.Iic a) where
  carrier := {x : Set.Iic a | x.1 ∈ S}
  supClosed' _ hx _ hy := S.sup_mem hx hy
  infClosed' _ hx _ hy := S.inf_mem hx hy

theorem sublatticeIic_def {L : Type*} [Lattice L] (S : Sublattice L) (a : L) :
    (sublatticeIic S a : Set (Set.Iic a)) = {x : Set.Iic a | x.1 ∈ S} := by rfl

@[simp]
theorem mem_sublatticeIic_iff {L : Type*} [Lattice L] (S : Sublattice L) (a : L)
    (x : Set.Iic a) : x ∈ sublatticeIic S a ↔ x.1 ∈ S := by rfl

@[simp]
theorem complSet_sublatticeIic {L : Type*} [Lattice L] (S : Sublattice L) (a : L) :
    complSet (sublatticeIic S a) = {x : Set.Iic a | x.1 ∈ complSet S} := by
  rw [complSet_def, complSet_def, sublatticeIic_def]; rfl

private theorem isMaximalSublattice_comap_orderIso {L₁ L₂ : Type*} [Lattice L₁] [Lattice L₂]
    (e : L₁ ≃o L₂) {M : Sublattice L₂} (hM : IsMaximalSublattice M) :
    IsMaximalSublattice (M.comap (e : LatticeHom L₁ L₂)) := by
  rw [isMaximalSublattice_iff_isCoatom]
  refine ⟨fun htop ↦ hM.ne_top ?_, fun S hS ↦ ?_⟩
  · exact Sublattice.ext fun y ↦ ⟨fun _ ↦ Sublattice.mem_top y, fun _ ↦ by
      simpa using (SetLike.ext_iff.mp htop (e.symm y)).mpr (Sublattice.mem_top (e.symm y))⟩
  · have he : M < S.comap (e.symm : LatticeHom L₂ L₁) := by
      refine lt_of_le_of_ne (fun y hy ↦ ?_) fun heq ↦ ?_
      · simpa using hS.le (show e.symm y ∈ M.comap (e : LatticeHom L₁ L₂) by simpa using hy)
      · exact hS.ne (Sublattice.ext fun x ↦ by simpa using congrArg (e x ∈ ·) heq)
    have htop := hM.eq_top_of_lt he
    exact Sublattice.ext fun x ↦ ⟨fun _ ↦ Sublattice.mem_top x, fun _ ↦ by
      simpa using (SetLike.ext_iff.mp htop (e x)).mpr (Sublattice.mem_top (e x))⟩

private theorem inf_mem_of_not_le_inf_mOver {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {M : Sublattice L} {u : L} (v : L) (hu : u ∈ M)
    (hnot : ¬ (Set.toFinite {c : L | Minimal (· ∈ complSet M) c}).toFinset.inf (mOver M) ≤ u) :
    u ⊓ v ∈ M := by
  by_contra huv
  obtain ⟨c, hcuv, hcmin⟩ := exists_le_minimal_finite ((mem_complSet_iff M _).mpr huv)
  have hcu : c < u := lt_of_le_of_ne (hcuv.trans inf_le_left) fun h ↦
    (mem_complSet_iff M c).mp hcmin.prop (h ▸ hu)
  have hmc : (Set.toFinite {c : L | Minimal (· ∈ complSet M) c}).toFinset.inf (mOver M) ≤
      mOver M c := Finset.inf_le ((Set.Finite.mem_toFinset _).mpr hcmin)
  exact hnot (hmc.trans (mOver_le hu hcu))

private theorem inf_mOver_dualSublattice_eq {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    (M : Sublattice L) :
    (Set.toFinite {c : Lᵒᵈ | Minimal (· ∈ complSet (dualSublattice M)) c}).toFinset.inf
      (mOver (dualSublattice M)) =
      OrderDual.toDual ((Set.toFinite {a : L | Maximal (· ∈ complSet M) a}).toFinset.sup
        (mUnder M)) := by
  classical
  let as_ := {a : L | Maximal (· ∈ complSet M) a}
  let cs := {c : Lᵒᵈ | Minimal (· ∈ complSet (dualSublattice M)) c}
  have hfin_eq :
      (Set.toFinite cs).toFinset = (Set.toFinite as_).toFinset.image OrderDual.toDual := by
    ext x
    simp only [Set.Finite.mem_toFinset, Finset.mem_image, cs, as_, complSet_dualSublattice,
      Set.mem_ofPred_eq, Set.mem_preimage]
    exact ⟨fun hx ↦ ⟨OrderDual.ofDual x, ⟨hx.1, fun _ hy hle ↦ hx.2 hy hle⟩, rfl⟩,
      fun ⟨a, ha, hax⟩ ↦ hax ▸ ⟨ha.1, fun _ hy hle ↦ ha.2 hy hle⟩⟩
  rw [hfin_eq, Finset.inf_image, Finset.toDual_sup]
  exact congrArg ((Set.toFinite as_).toFinset.inf) (funext fun a ↦ mOver_dualSublattice M a)

/-- Dichotomy for the infimum `m₀` of `mOver M c` over all minimal elements `c` of `complSet M`:
either `complSet M ⊆ Set.Ici m₀` or `Disjoint (complSet M) (Set.Ici m₀)` and `complSet M` is
order-connected. -/
theorem oneMaxOrMin_b {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] {M : Sublattice L}
    (hM : IsMaximalSublattice M) (htop : (⊤ : L) ∈ M) :
    let cs := {c : L | Minimal (· ∈ complSet M) c}
    let m₀ := (Set.toFinite cs).toFinset.inf (mOver M)
    m₀ ∈ M ∧ (complSet M ⊆ Set.Ici m₀ ∨
      (Disjoint (complSet M) (Set.Ici m₀) ∧ (complSet M).OrdConnected)) := by
  intro cs m₀
  have hm₀M : m₀ ∈ M := Finset.inf_mem (M : Set L) htop (fun _ hx _ hy ↦ M.inf_mem hx hy) _
    (mOver M) fun c _ ↦ mOver_mem_of_top_mem htop
  refine ⟨hm₀M, ?_⟩
  have hsub : IsSublattice ((M : Set L) ∪ Set.Ici m₀) := by
    refine ⟨fun u hu v hv ↦ ?_, fun u hu v hv ↦ ?_⟩
    · rcases hu with hu | hu <;> rcases hv with hv | hv
      · exact Or.inl (M.sup_mem hu hv)
      · exact Or.inr (hv.trans le_sup_right)
      · exact Or.inr (hu.trans le_sup_left)
      · exact Or.inr (hu.trans le_sup_left)
    · by_cases hmu : m₀ ≤ u
      · by_cases hmv : m₀ ≤ v
        · exact Or.inr (le_inf hmu hmv)
        · rw [inf_comm]; exact Or.inl (inf_mem_of_not_le_inf_mOver u (hv.resolve_right hmv) hmv)
      · exact Or.inl (inf_mem_of_not_le_inf_mOver v (hu.resolve_right hmu) hmu)
  let T : Sublattice L := Sublattice.ofIsSublattice ((M : Set L) ∪ Set.Ici m₀) hsub
  rcases (show M ≤ T from Set.subset_union_left).eq_or_lt with hMT | hMT
  · right
    have hdisj : Disjoint (complSet M) (Set.Ici m₀) := Set.disjoint_left.mpr fun x hxC hxI ↦
      (mem_complSet_iff M x).mp hxC ((SetLike.ext_iff.mp hMT x).mpr (Or.inr hxI))
    refine ⟨hdisj, Set.ordConnected_iff.mpr fun c hc c' hc' _ b hbc ↦ ?_⟩
    by_contra hbC
    have hbM : b ∈ M := by by_contra hb; exact hbC ((mem_complSet_iff M b).mpr hb)
    obtain ⟨cr, hcrc, hcrmin⟩ := exists_le_minimal_finite hc
    have hcrb : cr < b := lt_of_le_of_ne (hcrc.trans hbc.1) fun h ↦
      (mem_complSet_iff M cr).mp hcrmin.prop (h ▸ hbM)
    have hmc : m₀ ≤ mOver M cr := Finset.inf_le ((Set.Finite.mem_toFinset _).mpr hcrmin)
    exact Set.disjoint_left.mp hdisj hc' ((hmc.trans (mOver_le hbM hcrb)).trans hbc.2)
  · left
    intro x hxC
    exact ((hM.eq_top_of_lt hMT ▸ Sublattice.mem_top x : x ∈ T)).resolve_left
      ((mem_complSet_iff M x).mp hxC)

/-- Dual dichotomy for the supremum `m₀` of `mUnder M a` over all maximal elements `a` of
`complSet M`. -/
theorem oneMaxOrMin_b_dual {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {M : Sublattice L} (hM : IsMaximalSublattice M) (hbot : (⊥ : L) ∈ M) :
    let as_ := {a : L | Maximal (· ∈ complSet M) a}
    let m₀ := (Set.toFinite as_).toFinset.sup (mUnder M)
    m₀ ∈ M ∧ (complSet M ⊆ Set.Iic m₀ ∨
      (Disjoint (complSet M) (Set.Iic m₀) ∧ (complSet M).OrdConnected)) := by
  intro as_ m₀
  have hdual := oneMaxOrMin_b hM.dual ((mem_dualSublattice_iff M _).mpr hbot)
  dsimp only at hdual
  rw [inf_mOver_dualSublattice_eq M] at hdual
  refine ⟨(mem_dualSublattice_iff M _).mp hdual.1, hdual.2.imp ?_ ?_⟩
  · intro hsub x hx
    exact hsub (by rw [complSet_dualSublattice]; exact hx)
  · rintro ⟨hdisj, hconv⟩
    refine ⟨Set.disjoint_left.mpr fun x hxC hxI ↦ Set.disjoint_left.mp hdisj
      (by rw [complSet_dualSublattice]; exact hxC) hxI, ?_⟩
    exact Set.ordConnected_dual.mp (by simpa [complSet_dualSublattice] using hconv)

/-- If `complSet M` has a least element `c₀` and `⊤ ∈ M`, then `complSet M` is disjoint from
`Set.Ici (mOver M c₀)` and order-connected. -/
theorem oneMaxOrMin_a {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] {M : Sublattice L}
    (hM : IsMaximalSublattice M) (htop : (⊤ : L) ∈ M) {c₀ : L} (hc₀ : IsLeast (complSet M) c₀) :
    Disjoint (complSet M) (Set.Ici (mOver M c₀)) ∧ (complSet M).OrdConnected := by
  have hfin_eq : (Set.toFinite {c : L | Minimal (· ∈ complSet M) c}).toFinset = {c₀} := by
    ext x
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton]
    exact hc₀.minimal_iff
  have hm₀ : (Set.toFinite {c : L | Minimal (· ∈ complSet M) c}).toFinset.inf (mOver M) =
      mOver M c₀ := by rw [hfin_eq, Finset.inf_singleton]
  obtain ⟨-, hcases⟩ := oneMaxOrMin_b hM htop
  rw [hm₀] at hcases
  exact hcases.resolve_left fun hsub ↦
    (lt_mOver_of_top_mem htop ((mem_complSet_iff M c₀).mp hc₀.1)).not_ge (hsub hc₀.1)

/-- Dual of `oneMaxOrMin_a`: if `complSet M` has a greatest element `a₀` and `⊥ ∈ M`, then
`complSet M` is disjoint from `Set.Iic (mUnder M a₀)` and order-connected. -/
theorem oneMaxOrMin_a_dual {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {M : Sublattice L} (hM : IsMaximalSublattice M) (hbot : (⊥ : L) ∈ M) {a₀ : L}
    (ha₀ : IsGreatest (complSet M) a₀) :
    Disjoint (complSet M) (Set.Iic (mUnder M a₀)) ∧ (complSet M).OrdConnected := by
  have hc₀ : IsLeast (complSet (dualSublattice M)) (OrderDual.toDual a₀) := by
    rw [complSet_dualSublattice]; exact ⟨ha₀.1, fun x hx ↦ ha₀.2 hx⟩
  obtain ⟨hdisj, hconv⟩ := oneMaxOrMin_a hM.dual ((mem_dualSublattice_iff M _).mpr hbot) hc₀
  rw [mOver_dualSublattice] at hdisj
  refine ⟨Set.disjoint_left.mpr fun x hxC hxI ↦ Set.disjoint_left.mp hdisj
    (by rw [complSet_dualSublattice]; exact hxC) hxI, ?_⟩
  exact Set.ordConnected_dual.mp (by simpa [complSet_dualSublattice] using hconv)

/-- If `complSet M ⊆ Set.Ici m₀` in `oneMaxOrMin_b`, then the restriction of `M` to `Set.Ici m₀`
is a maximal sublattice of `Set.Ici m₀` whose complement is
`{x : Set.Ici m₀ | x.1 ∈ complSet M}`. -/
theorem oneMaxOrMin_c {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] {M : Sublattice L}
    (hM : IsMaximalSublattice M) (htop : (⊤ : L) ∈ M)
    (hsub : complSet M ⊆
      Set.Ici ((Set.toFinite {c : L | Minimal (· ∈ complSet M) c}).toFinset.inf (mOver M))) :
    let m₀ := (Set.toFinite {c : L | Minimal (· ∈ complSet M) c}).toFinset.inf (mOver M)
    IsMaximalSublattice (sublatticeIci M m₀) ∧
      complSet (sublatticeIci M m₀) = {x : Set.Ici m₀ | x.1 ∈ complSet M} := by
  intro m₀
  refine ⟨?_, complSet_sublatticeIci M m₀⟩
  rw [isMaximalSublattice_iff_isCoatom]
  refine ⟨fun htopStar ↦ ?_, fun Sstar hlt ↦ ?_⟩
  · obtain ⟨c, hcC⟩ := hM.complSet_nonempty
    exact (mem_complSet_iff M c).mp hcC
      ((SetLike.ext_iff.mp htopStar ⟨c, hsub hcC⟩).mpr (Sublattice.mem_top _))
  · have hm₀M : m₀ ∈ M := (oneMaxOrMin_b hM htop).1
    have hTsub : IsSublattice ((M : Set L) ∪ (Subtype.val '' (Sstar : Set (Set.Ici m₀)))) := by
      refine ⟨fun u hu v hv ↦ ?_, fun u hu v hv ↦ ?_⟩
      · rcases hu with hu | ⟨a, haS, rfl⟩ <;> rcases hv with hv | ⟨b, hbS, rfl⟩
        · exact Or.inl (M.sup_mem hu hv)
        · have hum₀ : (⟨u ⊔ m₀, le_sup_right⟩ : Set.Ici m₀) ∈ Sstar :=
            hlt.le (M.sup_mem hu hm₀M)
          refine Or.inr ⟨⟨u ⊔ m₀, le_sup_right⟩ ⊔ b, Sstar.sup_mem hum₀ hbS, ?_⟩
          change (u ⊔ m₀) ⊔ b.1 = u ⊔ b.1
          rw [sup_assoc, sup_eq_right.mpr b.2]
        · have hvm₀ : (⟨v ⊔ m₀, le_sup_right⟩ : Set.Ici m₀) ∈ Sstar :=
            hlt.le (M.sup_mem hv hm₀M)
          refine Or.inr ⟨a ⊔ ⟨v ⊔ m₀, le_sup_right⟩, Sstar.sup_mem haS hvm₀, ?_⟩
          change a.1 ⊔ (v ⊔ m₀) = a.1 ⊔ v
          rw [sup_comm a.1 (v ⊔ m₀), sup_assoc, sup_eq_right.mpr a.2, sup_comm]
        · exact Or.inr ⟨a ⊔ b, Sstar.sup_mem haS hbS, rfl⟩
      · by_cases hmu : m₀ ≤ u
        · by_cases hmv : m₀ ≤ v
          · rcases hu with hu | ⟨a, haS, rfl⟩ <;> rcases hv with hv | ⟨b, hbS, rfl⟩
            · exact Or.inl (M.inf_mem hu hv)
            · exact Or.inr ⟨⟨u, hmu⟩ ⊓ b, Sstar.inf_mem (hlt.le hu) hbS, rfl⟩
            · exact Or.inr ⟨a ⊓ ⟨v, hmv⟩, Sstar.inf_mem haS (hlt.le hv), rfl⟩
            · exact Or.inr ⟨a ⊓ b, Sstar.inf_mem haS hbS, rfl⟩
          · rw [inf_comm]
            exact Or.inl (inf_mem_of_not_le_inf_mOver u
              (hv.elim id fun ⟨b, _, hbv⟩ ↦ False.elim (hmv (hbv ▸ b.2))) hmv)
        · exact Or.inl (inf_mem_of_not_le_inf_mOver v
            (hu.elim id fun ⟨a, _, hau⟩ ↦ False.elim (hmu (hau ▸ a.2))) hmu)
    let T : Sublattice L := Sublattice.ofIsSublattice _ hTsub
    obtain ⟨y, hyS, hyM⟩ := Set.not_subset.mp fun hle ↦ hlt.not_ge hle
    have hMT : M < T := lt_of_le_of_ne Set.subset_union_left fun heq ↦
      hyM ((SetLike.ext_iff.mp heq y.1).mpr (Or.inr ⟨y, hyS, rfl⟩))
    have htopT : T = ⊤ := hM.eq_top_of_lt hMT
    refine Sublattice.ext fun x ↦ ⟨fun _ ↦ Sublattice.mem_top x, fun _ ↦ ?_⟩
    rcases (htopT ▸ Sublattice.mem_top x.1 : x.1 ∈ T) with hxM | ⟨a, haS, hax⟩
    · exact hlt.le hxM
    · exact Subtype.ext hax ▸ haS

/-- Dual of `oneMaxOrMin_c`: if `complSet M ⊆ Set.Iic m₀` in `oneMaxOrMin_b_dual`, then the
restriction of `M` to `Set.Iic m₀` is a maximal sublattice of `Set.Iic m₀` whose complement is
`{x : Set.Iic m₀ | x.1 ∈ complSet M}`. -/
theorem oneMaxOrMin_c_dual {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {M : Sublattice L} (hM : IsMaximalSublattice M) (hbot : (⊥ : L) ∈ M)
    (hsub : complSet M ⊆
      Set.Iic ((Set.toFinite {a : L | Maximal (· ∈ complSet M) a}).toFinset.sup (mUnder M))) :
    let m₀ := (Set.toFinite {a : L | Maximal (· ∈ complSet M) a}).toFinset.sup (mUnder M)
    IsMaximalSublattice (sublatticeIic M m₀) ∧
      complSet (sublatticeIic M m₀) = {x : Set.Iic m₀ | x.1 ∈ complSet M} := by
  intro m₀
  have hsub_dual : complSet (dualSublattice M) ⊆ Set.Ici
      ((Set.toFinite {c : Lᵒᵈ | Minimal (· ∈ complSet (dualSublattice M)) c}).toFinset.inf
        (mOver (dualSublattice M))) := by
    rw [inf_mOver_dualSublattice_eq M, complSet_dualSublattice]
    intro x hx
    exact hsub hx
  have hmax_dual := (oneMaxOrMin_c hM.dual ((mem_dualSublattice_iff M _).mpr hbot) hsub_dual).1
  rw [inf_mOver_dualSublattice_eq M] at hmax_dual
  let e : Set.Iic m₀ ≃o (Set.Ici (OrderDual.toDual m₀))ᵒᵈ :=
    { toFun := fun x ↦ OrderDual.toDual ⟨OrderDual.toDual x.1, x.2⟩
      invFun := fun y ↦ ⟨OrderDual.ofDual (OrderDual.ofDual y).1, (OrderDual.ofDual y).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {_ _} ↦ Iff.rfl }
  have he_eq : sublatticeIic M m₀ =
      (dualSublattice (sublatticeIci (dualSublattice M) (OrderDual.toDual m₀))).comap
        (e : LatticeHom (Set.Iic m₀) (Set.Ici (OrderDual.toDual m₀))ᵒᵈ) :=
    Sublattice.ext fun x ↦ by
      rw [mem_sublatticeIic_iff, Sublattice.mem_comap, mem_dualSublattice_iff,
        mem_sublatticeIci_iff, mem_dualSublattice_iff]
      rfl
  refine ⟨?_, complSet_sublatticeIic M m₀⟩
  rw [he_eq]
  exact isMaximalSublattice_comap_orderIso e hmax_dual.dual

end OneMaxOrMin

/-! ### 5. Submaximal Elements and Covering Greatest/Least Complement Elements -/

section EverywhereAndMaxm

/-- If `m_star` is maximal in `S \ {⊤}` and `c ∈ Set.Ioo m_star ⊤`, then any `m ∈ S` with
`¬ m ≤ m_star` satisfies `m ⊔ c = ⊤`. -/
theorem everywhere {L : Type*} [Lattice L] [OrderTop L] {S : Sublattice L} {m_star c m : L}
    (hm_star : Maximal (fun x ↦ x ∈ S ∧ x ≠ ⊤) m_star) (hc : c ∈ Set.Ioo m_star ⊤)
    (hm : m ∈ S) (hnot : ¬ m ≤ m_star) : m ⊔ c = ⊤ := by
  have hlt : m_star < m_star ⊔ m := lt_of_le_of_ne le_sup_left fun heq ↦
    hnot (le_sup_right.trans heq.symm.le)
  have htop : m_star ⊔ m = ⊤ := by
    by_contra hne
    exact hlt.not_ge (hm_star.2 ⟨S.sup_mem hm_star.prop.1 hm, hne⟩ hlt.le)
  exact top_le_iff.mp (htop ▸ sup_le (hc.1.le.trans le_sup_right) le_sup_left)

/-- Variant of `everywhere` assuming only `m_star < c`. -/
theorem everywhere_of_lt {L : Type*} [Lattice L] [OrderTop L] {S : Sublattice L}
    {m_star c m : L} (hm_star : Maximal (fun x ↦ x ∈ S ∧ x ≠ ⊤) m_star) (hc : m_star < c)
    (hm : m ∈ S) (hnot : ¬ m ≤ m_star) : m ⊔ c = ⊤ := by
  by_cases hctop : c = ⊤
  · simp [hctop]
  · exact everywhere hm_star ⟨hc, lt_top_iff_ne_top.mpr hctop⟩ hm hnot

/-- Dual of `everywhere`: if `m_star` is minimal in `S \ {⊥}` and `c ∈ Set.Ioo ⊥ m_star`, then
any `m ∈ S` with `¬ m_star ≤ m` satisfies `m ⊓ c = ⊥`. -/
theorem everywhere_dual {L : Type*} [Lattice L] [OrderBot L] {S : Sublattice L}
    {m_star c m : L} (hm_star : Minimal (fun x ↦ x ∈ S ∧ x ≠ ⊥) m_star)
    (hc : c ∈ Set.Ioo ⊥ m_star) (hm : m ∈ S) (hnot : ¬ m_star ≤ m) : m ⊓ c = ⊥ := by
  have hmax : Maximal (fun x : Lᵒᵈ ↦ x ∈ dualSublattice S ∧ x ≠ ⊤) (OrderDual.toDual m_star) :=
    ⟨⟨(mem_dualSublattice_iff S _).mpr hm_star.1.1, hm_star.1.2⟩,
      fun y hy hle ↦ hm_star.2 ⟨(mem_dualSublattice_iff S _).mp hy.1, hy.2⟩ hle⟩
  exact OrderDual.toDual.injective
    (everywhere hmax ⟨hc.2, hc.1⟩ ((mem_dualSublattice_iff S _).mpr hm) hnot)

/-- Variant of `everywhere_dual` assuming only `c < m_star`. -/
theorem everywhere_dual_of_lt {L : Type*} [Lattice L] [OrderBot L] {S : Sublattice L}
    {m_star c m : L} (hm_star : Minimal (fun x ↦ x ∈ S ∧ x ≠ ⊥) m_star) (hc : c < m_star)
    (hm : m ∈ S) (hnot : ¬ m_star ≤ m) : m ⊓ c = ⊥ := by
  by_cases hcbot : c = ⊥
  · simp [hcbot]
  · exact everywhere_dual hm_star ⟨bot_lt_iff_ne_bot.mpr hcbot, hc⟩ hm hnot

/-- If `a` is the greatest element of `complSet M` and some `m ∈ M` lies strictly below `a`, then
`mUnder M a ⋖ a`. -/
theorem maxm_of_exists_lt {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] {M : Sublattice L}
    (hM : IsMaximalSublattice M) {a : L} (ha : IsGreatest (complSet M) a)
    (hex : ∃ m ∈ M, m < a) : mUnder M a ⋖ a := by
  let _ : Fintype L := Fintype.ofFinite L
  let _ := Classical.decPred fun m : L ↦ m ∈ M ∧ m < a
  obtain ⟨m₀, hm₀M, hm₀a⟩ := hex
  have hmUnderM : mUnder M a ∈ M := by
    rw [mUnder_def]
    exact M.supClosed.finsetSup_mem ⟨m₀, Finset.mem_filter.mpr ⟨Finset.mem_univ m₀, hm₀M, hm₀a⟩⟩
      fun _ hm ↦ (Finset.mem_filter.mp hm).2.1
  have hmUnder_lt : mUnder M a < a :=
    lt_of_le_of_ne (mUnder_le_iff.mpr fun _ _ hma ↦ hma.le) fun heq ↦
      (mem_complSet_iff M a).mp ha.1 (heq ▸ hmUnderM)
  refine ⟨hmUnder_lt, fun b hmb hba ↦ ?_⟩
  have hb_not_M : b ∉ M := fun hbM ↦ hmb.not_ge (le_mUnder hbM hba)
  have hsub : IsSublattice ((M : Set L) ∪ Set.Iic b) := by
    refine ⟨fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_⟩
    · by_cases hxa : x ≤ a
      · by_cases hya : y ≤ a
        · have hx_le_b : x ≤ b := hx.elim (fun hxM ↦
            (le_mUnder hxM (lt_of_le_of_ne hxa fun h ↦
              (mem_complSet_iff M a).mp ha.1 (h ▸ hxM))).trans hmb.le) id
          have hy_le_b : y ≤ b := hy.elim (fun hyM ↦
            (le_mUnder hyM (lt_of_le_of_ne hya fun h ↦
              (mem_complSet_iff M a).mp ha.1 (h ▸ hyM))).trans hmb.le) id
          exact Or.inr (sup_le hx_le_b hy_le_b)
        · have hnot : ¬ x ⊔ y ≤ a := fun h ↦ hya (le_sup_right.trans h)
          exact Or.inl (by by_contra hM; exact hnot (ha.2 ((mem_complSet_iff M _).mpr hM)))
      · have hnot : ¬ x ⊔ y ≤ a := fun h ↦ hxa (le_sup_left.trans h)
        exact Or.inl (by by_contra hM; exact hnot (ha.2 ((mem_complSet_iff M _).mpr hM)))
    · rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact Or.inl (M.inf_mem hx hy)
      · exact Or.inr (inf_le_right.trans hy)
      · exact Or.inr (inf_le_left.trans hx)
      · exact Or.inr (inf_le_left.trans hx)
  let T : Sublattice L := Sublattice.ofIsSublattice ((M : Set L) ∪ Set.Iic b) hsub
  have hMT : M < T := lt_of_le_of_ne Set.subset_union_left fun heq ↦
    hb_not_M ((SetLike.ext_iff.mp heq b).mpr (Or.inr le_rfl))
  have ha_not_T : a ∉ T := fun haT ↦ haT.elim ((mem_complSet_iff M a).mp ha.1) hba.not_ge
  exact ha_not_T (hM.eq_top_of_lt hMT ▸ Sublattice.mem_top a)

/-- If `1 < (complSet M).ncard` and `complSet M` has greatest element `a`, then
`mUnder M a ⋖ a`. -/
theorem maxm {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] {M : Sublattice L}
    (hM : IsMaximalSublattice M) (hcard : 1 < (complSet M).ncard) {a : L}
    (ha : IsGreatest (complSet M) a) : mUnder M a ⋖ a := by
  have hbot : (⊥ : L) ∈ M := bot_mem_of_one_lt_ncard hM hcard
  have hne : a ≠ ⊥ := fun h ↦ (mem_complSet_iff M a).mp ha.1 (h ▸ hbot)
  exact maxm_of_exists_lt hM ha ⟨⊥, hbot, bot_lt_iff_ne_bot.mpr hne⟩

/-- Dual of `maxm_of_exists_lt`: if `a` is the least element of `complSet M` and some `m ∈ M` lies
strictly above `a`, then `a ⋖ mOver M a`. -/
theorem maxm_dual_of_exists_gt {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]
    {M : Sublattice L} (hM : IsMaximalSublattice M) {a : L} (ha : IsLeast (complSet M) a)
    (hex : ∃ m ∈ M, a < m) : a ⋖ mOver M a := by
  have ha' : IsGreatest (complSet (dualSublattice M)) (OrderDual.toDual a) := by
    rw [complSet_dualSublattice]; exact ⟨ha.1, fun _ hx ↦ ha.2 hx⟩
  obtain ⟨m, hm, ham⟩ := hex
  have hcov := maxm_of_exists_lt hM.dual ha'
    ⟨OrderDual.toDual m, (mem_dualSublattice_iff M _).mpr hm, ham⟩
  rw [mUnder_dualSublattice] at hcov
  exact toDual_covBy_toDual_iff.mp hcov

/-- Dual of `maxm`: if `1 < (complSet M).ncard` and `complSet M` has least element `a`, then
`a ⋖ mOver M a`. -/
theorem maxm_dual {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] {M : Sublattice L}
    (hM : IsMaximalSublattice M) (hcard : 1 < (complSet M).ncard) {a : L}
    (ha : IsLeast (complSet M) a) : a ⋖ mOver M a := by
  have htop : (⊤ : L) ∈ M := top_mem_of_one_lt_ncard hM hcard
  have hne : a ≠ ⊤ := fun h ↦ (mem_complSet_iff M a).mp ha.1 (h ▸ htop)
  exact maxm_dual_of_exists_gt hM ha ⟨⊤, htop, lt_top_iff_ne_top.mpr hne⟩

end EverywhereAndMaxm

end Papers.arxiv_2507_22682
