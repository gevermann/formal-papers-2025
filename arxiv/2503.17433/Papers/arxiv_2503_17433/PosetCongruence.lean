module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Helmut Länger, "Congruences
   on posets, relatively pseudocomplemented and Boolean posets", arXiv:2503.17433,
   https://arxiv.org/abs/2503.17433v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17433.Defs

/-!
# Congruences on Posets

This module formalizes Section 3 of Ivan Chajda and Helmut Länger, *"Congruences on posets,
relatively pseudocomplemented and Boolean posets"* (`arXiv:2503.17433v1`), establishing structural
properties of congruences on partial orders, interval classes under chain conditions, quotient
order embeddings, and strong filters as congruence kernels.

## Main declarations

- **Compatibility with cones**: `PosetCon.isCompatibleBinOp_lowerBounds` and
  `PosetCon.isCompatibleBinOp_upperBounds`.
- **Convexity and interval characterization**: `PosetCon.exists_mem_maxLowerBounds_minUpperBounds`,
  `PosetCon.ordConnected_eqClass`, `PosetCon.rel_iff_exists_mem_Icc`, `PosetCon.eq_iff_eq_of_le`,
  and `PosetCon.eqClass_eq_Icc_of_wellFounded`.
- **Quotient poset embedding**: `PosetCon.Icc_left_le_iff_right_le`, `PosetCon.classMin`,
  `PosetCon.classesPartialOrder`, `PosetCon.classesOrderEmbedding`, and
  `PosetCon.classesOrderIsoRange`.
- **Filters and congruence kernels**: `PosetCon.maxLowerBounds_inter_eqClass_nonempty`,
  `PosetCon.minUpperBounds_inter_eqClass_nonempty`, `IsPosetFilter`, `IsStrongPosetFilter`,
  `PosetCon.maxLowerBounds_inter_ker_nonempty`,
  `PosetCon.maxLowerBounds_inter_eqClass_of_mem_ker`,
  `PosetCon.minUpperBounds_inter_ker_nonempty`, and `PosetCon.isStrongPosetFilter_ker`.

## Source correspondence

- Section 3, observation after Definition 3.1: `PosetCon.isCompatibleBinOp_lowerBounds`,
  `PosetCon.isCompatibleBinOp_upperBounds` (see `PosetSixExamples.lean` for Example 3.4).
- Section 3, Theorem 3.2: `PosetCon.exists_mem_maxLowerBounds_minUpperBounds`,
  `PosetCon.ordConnected_eqClass`, `PosetCon.rel_iff_exists_mem_Icc`, `PosetCon.eq_iff_eq_of_le`.
- Section 3, Proposition 3.3: `PosetCon.eqClass_eq_Icc_of_wellFounded`.
- Section 3, Proposition 3.5: `PosetCon.Icc_left_le_iff_right_le`.
- Section 3, Corollary 3.6: `PosetCon.classMin`, `PosetCon.classesPartialOrder`,
  `PosetCon.classesOrderEmbedding`, `PosetCon.classesOrderIsoRange`.
- Section 3, Lemma 3.7: `PosetCon.maxLowerBounds_inter_eqClass_nonempty`,
  `PosetCon.minUpperBounds_inter_eqClass_nonempty`.
- Section 3, Definition 3.8: `IsPosetFilter`, `IsStrongPosetFilter`.
- Section 3, Corollary 3.9: `PosetCon.maxLowerBounds_inter_ker_nonempty`,
  `PosetCon.maxLowerBounds_inter_eqClass_of_mem_ker`,
  `PosetCon.minUpperBounds_inter_ker_nonempty`, `PosetCon.isStrongPosetFilter_ker`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_17433

/-! ### Compatibility with lower and upper cones, convexity, and interval structure -/

section General

variable {P : Type*} [PartialOrder P]

/-- Every poset congruence is compatible with the binary lower-cone operator `L(a, b)`. -/
theorem PosetCon.isCompatibleBinOp_lowerBounds (Θ : PosetCon P) :
    IsCompatibleBinOp Θ (fun a b ↦ lowerBounds {a, b}) := by
  intro a₁ b₁ a₂ b₂ h₁ h₂
  obtain ⟨u, hu, v, hv, huv⟩ := Θ.maxL h₁ h₂
  exact ⟨u, maxLowerBounds_subset_lowerBounds a₁ a₂ hu,
    v, maxLowerBounds_subset_lowerBounds b₁ b₂ hv, huv⟩

/-- Every poset congruence is compatible with the binary upper-cone operator `U(a, b)`. -/
theorem PosetCon.isCompatibleBinOp_upperBounds (Θ : PosetCon P) :
    IsCompatibleBinOp Θ (fun a b ↦ upperBounds {a, b}) := by
  intro a₁ b₁ a₂ b₂ h₁ h₂
  obtain ⟨u, hu, v, hv, huv⟩ := Θ.minU h₁ h₂
  exact ⟨u, minUpperBounds_subset_upperBounds a₁ a₂ hu,
    v, minUpperBounds_subset_upperBounds b₁ b₂ hv, huv⟩

/-- If `(a, b) ∈ Θ` for a poset congruence `Θ`, there exist `c ∈ Max L(a, b)` and
`d ∈ Min U(a, b)` with `c, d ∈ [a]Θ`. -/
theorem PosetCon.exists_mem_maxLowerBounds_minUpperBounds (Θ : PosetCon P) {a b : P}
    (hab : Θ a b) :
    ∃ c ∈ maxLowerBounds a b, ∃ d ∈ minUpperBounds a b, c ∈ Θ.eqClass a ∧ d ∈ Θ.eqClass a := by
  obtain ⟨u₁, hu₁, c, hc, huc⟩ := Θ.maxL (Θ.refl a) hab
  rw [maxLowerBounds_self, Set.mem_singleton_iff] at hu₁
  rw [hu₁] at huc
  obtain ⟨u₂, hu₂, d, hd, hud⟩ := Θ.minU (Θ.refl a) hab
  rw [minUpperBounds_self, Set.mem_singleton_iff] at hu₂
  rw [hu₂] at hud
  exact ⟨c, hc, d, hd, huc, hud⟩

/-- Every congruence class `[a]Θ` of a poset congruence `Θ` is order-convex. -/
theorem PosetCon.ordConnected_eqClass (Θ : PosetCon P) (a : P) :
    (Θ.eqClass a).OrdConnected where
  out' x hx y hy z hz := by
    obtain ⟨hxz, hzy⟩ := hz
    have hxy : Θ x y := Θ.trans (Θ.symm hx) hy
    obtain ⟨u, hu, v, hv, huv⟩ := Θ.maxL hxy (Θ.refl z)
    rw [maxLowerBounds_eq_singleton_of_le hxz, Set.mem_singleton_iff] at hu
    rw [maxLowerBounds_comm, maxLowerBounds_eq_singleton_of_le hzy, Set.mem_singleton_iff] at hv
    rw [hu, hv] at huv
    exact Θ.trans hx huv

/-- Two elements `c, d` are congruent modulo `Θ` if and only if there exists `(e, f) ∈ Θ`
with `c, d ∈ [e, f]`. -/
theorem PosetCon.rel_iff_exists_mem_Icc (Θ : PosetCon P) (c d : P) :
    Θ c d ↔ ∃ e f : P, Θ e f ∧ c ∈ Set.Icc e f ∧ d ∈ Set.Icc e f := by
  constructor
  · intro hcd
    obtain ⟨e, he, f, hf, hec, hfc⟩ := Θ.exists_mem_maxLowerBounds_minUpperBounds hcd
    have heL := maxLowerBounds_subset_lowerBounds c d he
    have hfU := minUpperBounds_subset_upperBounds c d hf
    refine ⟨e, f, Θ.trans (Θ.symm hec) hfc, ?_, ?_⟩
    · exact ⟨heL (Set.mem_insert c {d}), hfU (Set.mem_insert c {d})⟩
    · exact ⟨heL (Set.mem_insert_of_mem c rfl), hfU (Set.mem_insert_of_mem c rfl)⟩
  · rintro ⟨e, f, hef, hc, hd⟩
    have hconv := Θ.ordConnected_eqClass e
    have hf : f ∈ Θ.eqClass e := hef
    have he : e ∈ Θ.eqClass e := Θ.refl e
    have hc' : c ∈ Θ.eqClass e := hconv.out he hf hc
    have hd' : d ∈ Θ.eqClass e := hconv.out he hf hd
    exact Θ.trans (Θ.symm hc') hd'

/-- A poset congruence is uniquely determined by its comparable congruent pairs. -/
theorem PosetCon.eq_iff_eq_of_le (Θ Φ : PosetCon P) :
    Θ = Φ ↔ ∀ x y : P, x ≤ y → (Θ x y ↔ Φ x y) := by
  constructor
  · rintro rfl _ _ _
    exact Iff.rfl
  · intro h
    ext c d
    rw [Θ.rel_iff_exists_mem_Icc, Φ.rel_iff_exists_mem_Icc]
    refine exists₂_congr fun e f ↦ and_congr_left fun ⟨hc, _⟩ ↦ ?_
    exact h e f (hc.1.trans hc.2)

/-- In a poset satisfying both ACC (`WellFoundedGT`) and DCC (`WellFoundedLT`), every congruence
class `[a]Θ` is a closed interval `[b, c]`. -/
theorem PosetCon.eqClass_eq_Icc_of_wellFounded [WellFoundedGT P] [WellFoundedLT P]
    (Θ : PosetCon P) (a : P) :
    ∃ b c : P, b ≤ c ∧ Θ.eqClass a = Set.Icc b c := by
  have hne : (Θ.eqClass a).Nonempty := ⟨a, Θ.mem_eqClass_self a⟩
  obtain ⟨b, hb⟩ := exists_minimal_of_wellFoundedLT (· ∈ Θ.eqClass a) hne
  obtain ⟨c, hc⟩ := exists_maximal_of_wellFoundedGT (· ∈ Θ.eqClass a) hne
  have hab : Θ a b := hb.prop
  have hac : Θ a c := hc.prop
  have hbc : b ≤ c := by
    have hΘbc : Θ b c := Θ.trans (Θ.symm hab) hac
    obtain ⟨e, he, _, _, hea, _⟩ := Θ.exists_mem_maxLowerBounds_minUpperBounds hΘbc
    have heL := maxLowerBounds_subset_lowerBounds b c he
    have heb : e ≤ b := heL (Set.mem_insert b {c})
    have hec : e ≤ c := heL (Set.mem_insert_of_mem b rfl)
    have he_mem : e ∈ Θ.eqClass a := Θ.trans hab hea
    have heb_eq : e = b := hb.eq_of_le he_mem heb
    exact heb_eq ▸ hec
  refine ⟨b, c, hbc, Set.Subset.antisymm ?_ ?_⟩
  · intro d hd
    have had : Θ a d := hd
    have hΘbd : Θ b d := Θ.trans (Θ.symm hab) had
    obtain ⟨e, he, _, _, heb_mem, _⟩ := Θ.exists_mem_maxLowerBounds_minUpperBounds hΘbd
    have heL := maxLowerBounds_subset_lowerBounds b d he
    have heb : e ≤ b := heL (Set.mem_insert b {d})
    have hed : e ≤ d := heL (Set.mem_insert_of_mem b rfl)
    have he_mem : e ∈ Θ.eqClass a := Θ.trans hab heb_mem
    have hbd : b ≤ d := (hb.eq_of_le he_mem heb) ▸ hed
    have hΘdc : Θ d c := Θ.trans (Θ.symm had) hac
    obtain ⟨_, _, f, hf, _, hfd_mem⟩ := Θ.exists_mem_maxLowerBounds_minUpperBounds hΘdc
    have hfU := minUpperBounds_subset_upperBounds d c hf
    have hdf : d ≤ f := hfU (Set.mem_insert d {c})
    have hcf : c ≤ f := hfU (Set.mem_insert_of_mem d rfl)
    have hf_mem : f ∈ Θ.eqClass a := Θ.trans had hfd_mem
    have hdc : d ≤ c := (hc.eq_of_ge hf_mem hcf) ▸ hdf
    exact ⟨hbd, hdc⟩
  · exact (Θ.ordConnected_eqClass a).out hab hac

/-- If two classes of a poset congruence `Θ` are closed intervals `[a, b]` and `[c, d]`, then
`a ≤ c` if and only if `b ≤ d`. -/
theorem PosetCon.Icc_left_le_iff_right_le (Θ : PosetCon P) {a b c d : P}
    (hab : a ≤ b) (hcd : c ≤ d) (h₁ : Θ.eqClass a = Set.Icc a b)
    (h₂ : Θ.eqClass c = Set.Icc c d) :
    a ≤ c ↔ b ≤ d := by
  constructor
  · intro hac
    have hΘab : Θ a b := by
      change b ∈ Θ.eqClass a
      rw [h₁]
      exact ⟨hab, le_rfl⟩
    have hΘcd : Θ c d := by
      change d ∈ Θ.eqClass c
      rw [h₂]
      exact ⟨hcd, le_rfl⟩
    obtain ⟨u, hu, e, he, hue⟩ := Θ.minU hΘab hΘcd
    rw [minUpperBounds_eq_singleton_of_le hac, Set.mem_singleton_iff] at hu
    rw [hu] at hue
    have heU := minUpperBounds_subset_upperBounds b d he
    have hbe : b ≤ e := heU (Set.mem_insert b {d})
    have he_mem : e ∈ Θ.eqClass c := hue
    rw [h₂] at he_mem
    exact hbe.trans he_mem.2
  · intro hbd
    have hΘab : Θ a b := by
      change b ∈ Θ.eqClass a
      rw [h₁]
      exact ⟨hab, le_rfl⟩
    have hΘcd : Θ c d := by
      change d ∈ Θ.eqClass c
      rw [h₂]
      exact ⟨hcd, le_rfl⟩
    obtain ⟨e, he, u, hu, heu⟩ := Θ.maxL hΘab hΘcd
    rw [maxLowerBounds_eq_singleton_of_le hbd, Set.mem_singleton_iff] at hu
    rw [hu] at heu
    have heL := maxLowerBounds_subset_lowerBounds a c he
    have hec : e ≤ c := heL (Set.mem_insert_of_mem a rfl)
    have he_mem : e ∈ Θ.eqClass a := Θ.trans hΘab (Θ.symm heu)
    rw [h₁] at he_mem
    exact he_mem.1.trans hec

/-- Variant of `PosetCon.Icc_left_le_iff_right_le` where the intervals `[a, b]` and `[c, d]` are
presented as `[x]Θ` and `[y]Θ` for arbitrary representatives `x, y`. -/
theorem PosetCon.Icc_left_le_iff_right_le_of_exists (Θ : PosetCon P) {a b c d : P}
    (h₁ : ∃ x : P, Θ.eqClass x = Set.Icc a b)
    (h₂ : ∃ y : P, Θ.eqClass y = Set.Icc c d) :
    a ≤ c ↔ b ≤ d := by
  obtain ⟨x, hx⟩ := h₁
  obtain ⟨y, hy⟩ := h₂
  have hx_mem : x ∈ Set.Icc a b := hx ▸ Θ.mem_eqClass_self x
  have hy_mem : y ∈ Set.Icc c d := hy ▸ Θ.mem_eqClass_self y
  have ha_mem : a ∈ Θ.eqClass x := by
    rw [hx]
    exact ⟨le_rfl, hx_mem.1.trans hx_mem.2⟩
  have hc_mem : c ∈ Θ.eqClass y := by
    rw [hy]
    exact ⟨le_rfl, hy_mem.1.trans hy_mem.2⟩
  have ha_eq : Θ.eqClass a = Set.Icc a b :=
    ((Θ.eqClass_eq_iff).mpr ha_mem).symm.trans hx
  have hc_eq : Θ.eqClass c = Set.Icc c d :=
    ((Θ.eqClass_eq_iff).mpr hc_mem).symm.trans hy
  exact Θ.Icc_left_le_iff_right_le (hx_mem.1.trans hx_mem.2) (hy_mem.1.trans hy_mem.2) ha_eq hc_eq

end General

/-! ### Quotient order embedding under ACC and DCC -/

section QuotientOrder

variable {P : Type*} [PartialOrder P] [WellFoundedGT P] [WellFoundedLT P] (Θ : PosetCon P)

/-- Every congruence class `A ∈ P / Θ` under ACC and DCC is a closed interval `[b, c]`. -/
theorem PosetCon.exists_class_Icc (A : Θ.classes) :
    ∃ b c : P, b ≤ c ∧ A.1 = Set.Icc b c := by
  obtain ⟨a, ha⟩ := A.2
  obtain ⟨b, c, hbc, hIcc⟩ := Θ.eqClass_eq_Icc_of_wellFounded a
  exact ⟨b, c, hbc, ha.trans hIcc⟩

/-- The minimum element of a congruence class `A ∈ P / Θ` when `P` satisfies ACC and DCC. -/
noncomputable def PosetCon.classMin (A : Θ.classes) : P :=
  Classical.choose (Θ.exists_class_Icc A)

/-- Specification of `PosetCon.classMin`: `A` is `[classMin A, c]` for some `c ≥ classMin A`. -/
theorem PosetCon.classMin_spec (A : Θ.classes) :
    ∃ c : P, Θ.classMin A ≤ c ∧ A.1 = Set.Icc (Θ.classMin A) c :=
  Classical.choose_spec (Θ.exists_class_Icc A)

/-- Every congruence class `A ∈ P / Θ` contains its minimum element `Θ.classMin A`. -/
theorem PosetCon.classMin_mem (A : Θ.classes) :
    Θ.classMin A ∈ A.1 := by
  obtain ⟨c, hbc, hA⟩ := Θ.classMin_spec A
  rw [hA]
  exact ⟨le_rfl, hbc⟩

/-- `Θ.classMin A` is the least element of `A`. -/
theorem PosetCon.classMin_le_of_mem {A : Θ.classes} {x : P} (hx : x ∈ A.1) :
    Θ.classMin A ≤ x := by
  obtain ⟨c, _, hA⟩ := Θ.classMin_spec A
  rw [hA] at hx
  exact hx.1

/-- `Θ.classMin` is injective on `Θ.classes`. -/
theorem PosetCon.classMin_injective :
    Function.Injective Θ.classMin := by
  intro A B hAB
  apply Subtype.ext
  obtain ⟨a, ha⟩ := A.2
  obtain ⟨b, hb⟩ := B.2
  have ha' : Θ.classMin A ∈ Θ.eqClass a := ha ▸ Θ.classMin_mem A
  have hb' : Θ.classMin B ∈ Θ.eqClass b := hb ▸ Θ.classMin_mem B
  rw [hAB] at ha'
  have hΘab : Θ a b := Θ.trans ha' (Θ.symm hb')
  rw [ha, hb, Θ.eqClass_eq_iff]
  exact hΘab

/-- Partial order on the quotient set `P / Θ` defined by `A ≤ B ↔ ⋀ A ≤ ⋀ B`. -/
@[instance_reducible]
noncomputable def PosetCon.classesPartialOrder : PartialOrder Θ.classes :=
  PartialOrder.lift Θ.classMin Θ.classMin_injective

/-- Order embedding `A ↦ ⋀ A` from `(P / Θ, ≤)` into `P`. -/
noncomputable def PosetCon.classesOrderEmbedding :
    @OrderEmbedding Θ.classes P Θ.classesPartialOrder.toLE inferInstance where
  toFun := Θ.classMin
  inj' := Θ.classMin_injective
  map_rel_iff' := Iff.rfl

/-- Order isomorphism `A ↦ ⋀ A` from `(P / Θ, ≤)` onto `{⋀ A | A ∈ P / Θ}`. -/
noncomputable def PosetCon.classesOrderIsoRange :
    @OrderIso Θ.classes (Set.range Θ.classMin) Θ.classesPartialOrder.toLE inferInstance where
  toEquiv := Equiv.ofInjective Θ.classMin Θ.classMin_injective
  map_rel_iff' := Iff.rfl

end QuotientOrder

/-! ### Compatible intersection lemmas, filters, and kernels -/

section FiltersAndKernels

variable {P : Type*} [PartialOrder P]

/-- If `(a, c) ∈ Θ` and `[b]Θ ∩ U(c) ≠ ∅`, then `Max L(a, b) ∩ [c]Θ ≠ ∅`. -/
theorem PosetCon.maxLowerBounds_inter_eqClass_nonempty (Θ : PosetCon P) {a b c : P}
    (hac : Θ a c) (hne : (Θ.eqClass b ∩ upperBounds {c}).Nonempty) :
    (maxLowerBounds a b ∩ Θ.eqClass c).Nonempty := by
  obtain ⟨d, hbd, hdc⟩ := hne
  have hcd : c ≤ d := hdc (Set.mem_singleton c)
  obtain ⟨e, he, u, hu, heu⟩ := Θ.maxL hac hbd
  rw [maxLowerBounds_eq_singleton_of_le hcd, Set.mem_singleton_iff] at hu
  subst hu
  exact ⟨e, he, Θ.symm heu⟩

/-- If `(a, c) ∈ Θ` and `[b]Θ ∩ L(c) ≠ ∅`, then `Min U(a, b) ∩ [c]Θ ≠ ∅`. -/
theorem PosetCon.minUpperBounds_inter_eqClass_nonempty (Θ : PosetCon P) {a b c : P}
    (hac : Θ a c) (hne : (Θ.eqClass b ∩ lowerBounds {c}).Nonempty) :
    (minUpperBounds a b ∩ Θ.eqClass c).Nonempty := by
  obtain ⟨d, hbd, hdc⟩ := hne
  have hdc' : d ≤ c := hdc (Set.mem_singleton c)
  obtain ⟨e, he, u, hu, heu⟩ := Θ.minU hac hbd
  rw [minUpperBounds_eq_singleton_of_ge hdc', Set.mem_singleton_iff] at hu
  subst hu
  exact ⟨e, he, Θ.symm heu⟩

/-- A *filter* of a poset `(P, ≤)` is a nonempty upward-closed subset. -/
def IsPosetFilter (F : Set P) : Prop :=
  F.Nonempty ∧ ∀ ⦃x y : P⦄, x ∈ F → x ≤ y → y ∈ F

/-- Definitional unfolding of `IsPosetFilter`. -/
theorem isPosetFilter_def (F : Set P) :
    IsPosetFilter F = (F.Nonempty ∧ ∀ ⦃x y : P⦄, x ∈ F → x ≤ y → y ∈ F) :=
  rfl

/-- A *strong filter* of a poset `(P, ≤)` is a filter `F` such that `L(x, y) ∩ F ≠ ∅` for all
`x, y ∈ F`. -/
def IsStrongPosetFilter (F : Set P) : Prop :=
  IsPosetFilter F ∧ ∀ ⦃x y : P⦄, x ∈ F → y ∈ F → (lowerBounds {x, y} ∩ F).Nonempty

/-- Definitional unfolding of `IsStrongPosetFilter`. -/
theorem isStrongPosetFilter_def (F : Set P) :
    IsStrongPosetFilter F =
      (IsPosetFilter F ∧ ∀ ⦃x y : P⦄, x ∈ F → y ∈ F → (lowerBounds {x, y} ∩ F).Nonempty) :=
  rfl

/-- Every strong filter of a poset is a filter. -/
theorem IsStrongPosetFilter.isPosetFilter {F : Set P} (hF : IsStrongPosetFilter F) :
    IsPosetFilter F :=
  hF.1

section OrderTop

variable [OrderTop P]

/-- If `a, b ∈ [1]Θ`, then `Max L(a, b) ∩ [1]Θ ≠ ∅`. -/
theorem PosetCon.maxLowerBounds_inter_ker_nonempty (Θ : PosetCon P) {a b : P}
    (ha : a ∈ Θ.ker) (hb : b ∈ Θ.ker) :
    (maxLowerBounds a b ∩ Θ.ker).Nonempty := by
  refine Θ.maxLowerBounds_inter_eqClass_nonempty (Θ.symm ha) ?_
  exact ⟨⊤, Θ.symm hb, fun _ _ ↦ le_top⟩

/-- If `b ∈ [1]Θ`, then `Max L(a, b) ∩ [a]Θ ≠ ∅`. -/
theorem PosetCon.maxLowerBounds_inter_eqClass_of_mem_ker (Θ : PosetCon P) (a : P) {b : P}
    (hb : b ∈ Θ.ker) :
    (maxLowerBounds a b ∩ Θ.eqClass a).Nonempty := by
  refine Θ.maxLowerBounds_inter_eqClass_nonempty (Θ.refl a) ?_
  exact ⟨⊤, Θ.symm hb, fun _ _ ↦ le_top⟩

/-- If `a ∈ [1]Θ`, then `Min U(a, b) ∩ [1]Θ ≠ ∅`. -/
theorem PosetCon.minUpperBounds_inter_ker_nonempty (Θ : PosetCon P) {a : P} (b : P)
    (ha : a ∈ Θ.ker) :
    (minUpperBounds a b ∩ Θ.ker).Nonempty := by
  refine Θ.minUpperBounds_inter_eqClass_nonempty (Θ.symm ha) ?_
  exact ⟨b, Θ.mem_eqClass_self b, fun _ hx ↦ hx ▸ le_top⟩

/-- The kernel `[1]Θ` of any poset congruence on a poset with top element is a strong filter. -/
theorem PosetCon.isStrongPosetFilter_ker (Θ : PosetCon P) :
    IsStrongPosetFilter Θ.ker where
  left := by
    refine ⟨⟨⊤, Θ.top_mem_ker⟩, ?_⟩
    intro x y hx hxy
    have hconv := Θ.ordConnected_eqClass ⊤
    exact hconv.out hx Θ.top_mem_ker ⟨hxy, le_top⟩
  right x y hx hy := by
    obtain ⟨m, hmL, hmK⟩ := Θ.maxLowerBounds_inter_ker_nonempty hx hy
    exact ⟨m, maxLowerBounds_subset_lowerBounds x y hmL, hmK⟩

end OrderTop

end FiltersAndKernels

end Papers.arxiv_2503_17433
