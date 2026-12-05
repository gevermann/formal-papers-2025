module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karianne Calta, Timothy E. Goldberg, Lauren
   L. Rose, "How Many Cards Should You Lay Out in Quad-128: A Classification of Caps in
   AG(7,2)", arXiv:2501.11173, https://arxiv.org/abs/2501.11173v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2501_11173.AffineFoundations
public import Papers.arxiv_2501_11173.SetSystemTemplates
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Quads, Caps, First Quad Closure, and Small-Dimensional Caps in $\mathrm{AG}(n, 2)$

This module formalizes quads, caps, general-position characterizations, first quad closure,
completeness, ambient maximality, the classification of $6$-dimensional caps and caps with at most
one affine dependence relation, the minimum-dimension bound for $10$-caps, and the general
structural lemmas for $7$-dimensional caps in $\mathrm{AG}(n, 2)$, proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2501_11173.IsQuad`, `Papers.arxiv_2501_11173.IsCap`,
  `Papers.arxiv_2501_11173.IsKCap`: quads, quad-free subsets (caps), and $k$-caps in `AG2 n`,
  with affine-dependence and general-position characterizations
  `isCap_iff_forall_isAffineDepRel_card_ne_four` and `isCap_iff_forall_four_affineIndependent`.
* `Papers.arxiv_2501_11173.isCap_of_fitsTemplate_isCapTemplate`,
  `Papers.arxiv_2501_11173.not_isCap_of_fitsTemplate_not_isCapTemplate`,
  `Papers.arxiv_2501_11173.realizeTemplate_isCap`: bidirectional bridges between combinatorial
  cap templates and geometric caps, plus `capClassSetoid` quotient-counting helpers.
* `Papers.arxiv_2501_11173.firstQuadClosure`, `Papers.arxiv_2501_11173.IsCompleteCap`,
  `Papers.arxiv_2501_11173.IsMaximalCap`: first quad closure $\mathrm{QC}_1(S)$, intrinsic
  completeness in $\mathrm{aff}(C)$, ambient maximality in $\mathrm{AG}(n, 2)$, and cardinality
  obstruction `not_isCompleteCap_of_card_firstQuadClosure_lt_two_pow`.
* `Papers.arxiv_2501_11173.odd_and_five_le_card_basisSupport_of_isCap`,
  `Papers.arxiv_2501_11173.card_le_nine_of_isCap_of_affineDim_le_six`,
  `Papers.arxiv_2501_11173.natCard_quotient_dim6_7caps`,
  `Papers.arxiv_2501_11173.natCard_quotient_dim6_8caps`,
  `Papers.arxiv_2501_11173.natCard_quotient_dim6_9caps`,
  `Papers.arxiv_2501_11173.seven_le_affineDim_of_isCap_of_ten_le_card`: odd-support size bound,
  classification of $6$-dimensional caps and caps of size $m + 1$ and $m + 2$, and the dimension
  lower bound $\dim(C) \ge 7$ for caps of size at least $10$.
* `Papers.arxiv_2501_11173.eq_of_card_basisSupport_eq_seven`,
  `Papers.arxiv_2501_11173.card_inter_basisSupport_eq_two_or_three`,
  `Papers.arxiv_2501_11173.card_union_three_basisSupport_eq_eight`,
  `Papers.arxiv_2501_11173.card_inter_basisSupport_eq_four_of_seven_five`,
  `Papers.arxiv_2501_11173.hasBasisType_all_five_or_seven_five_of_dim7_cap`: general properties
  of basis supports for $7$-dimensional caps.

## Source correspondence

* `arXiv:2501.11173v1`, Section 3: Definition 3.1 (`IsQuad`, `IsCap`, `firstQuadClosure`,
  `IsCompleteCap`, `IsKCap`), Lemma 3.2, Proposition 3.3,
  Remark 3.4, and Proposition 3.5.
* `arXiv:2501.11173v1`, Section 4: Lemma 4.1, Lemma 4.2,
  Lemma 4.3, and Lemma 4.4.
* `arXiv:2501.11173v1`, Section 5: Lemma 5.1.

## Formalization Notes

* In `arXiv:2501.11173v1`, Proposition 3.5(2) (`\label{smallD-caps}`, summarizing Theorem 6.1 of
  Crager et al., *La Matematica* 2 (2023), 382–419) writes $k = m$ where Theorem 6.1 of Crager et
  al. has $k = m + 2$. Because every $m$-dimensional subset $C \subseteq \mathbb{Z}_2^n$ contains
  an affine basis of cardinality $m + 1$ (`HasAffineDim.card_ge_add_one`), no $m$-dimensional cap
  can have cardinality $k = m$ (`not_exists_dim7_cap_card_eq_seven`); we prove both this
  impossibility and the intended $k = m + 2$ classification
  (`exists_basis_and_odd_five_le_of_card_eq_dim_add_two` and its equivalence-class theorems).
-/

public section

open scoped symmDiff

namespace Papers.arxiv_2501_11173

/-! ### Quads, caps, general position, template bridges, and quotient counting -/

/-- A quad in `AG2 n` is a `4`-element subset whose elements sum to zero. -/
@[expose] def IsQuad {n : ℕ} (Q : Finset (AG2 n)) : Prop :=
  Q.card = 4 ∧ ∑ x ∈ Q, x = 0

theorem isQuad_def {n : ℕ} (Q : Finset (AG2 n)) :
    IsQuad Q = (Q.card = 4 ∧ ∑ x ∈ Q, x = 0) := rfl

@[simp, grind =] theorem isQuad_iff {n : ℕ} {Q : Finset (AG2 n)} :
    IsQuad Q ↔ Q.card = 4 ∧ ∑ x ∈ Q, x = 0 := Iff.rfl

instance instDecidableIsQuad {n : ℕ} (Q : Finset (AG2 n)) : Decidable (IsQuad Q) := by
  unfold IsQuad; infer_instance

/-- For any subset `Q ⊆ S`, `Q` is a quad if and only if `Q` is an affine dependence relation in
`S` of cardinality `4`. -/
theorem isQuad_iff_isAffineDepRel_and_card_eq_four {n : ℕ} {Q S : Finset (AG2 n)} (hQS : Q ⊆ S) :
    IsQuad Q ↔ IsAffineDepRel Q S ∧ Q.card = 4 := by
  rw [isQuad_iff, isAffineDepRel_def]
  refine ⟨fun ⟨hc, hs⟩ ↦ ⟨⟨hQS, Finset.card_pos.mp (by omega), ⟨2, by omega⟩, hs⟩, hc⟩,
    fun ⟨⟨_, _, _, hs⟩, hc⟩ ↦ ⟨hc, hs⟩⟩

/-- Four distinct points in `AG2 n` fail to form a quad if and only if they are affinely
independent (in general position). -/
theorem not_isQuad_iff_affineIndependent_of_card_eq_four {n : ℕ} {Q : Finset (AG2 n)}
    (hQ : Q.card = 4) : ¬IsQuad Q ↔ AffineIndependent (ZMod 2) ((↑) : Q → AG2 n) := by
  constructor
  · intro hnot; by_contra hdep
    obtain ⟨B, hB⟩ := exists_isSetBasis ((Finset.card_pos (s := Q)).mp (by omega))
    have hBS : B ⊆ Q := (isSetBasis_def B Q ▸ hB).1
    have hindB : AffineIndependent (ZMod 2) (Subtype.val : B → AG2 n) :=
      (isSetBasis_def B Q ▸ hB).2.2.1
    have hlt : B.card < Q.card := lt_of_le_of_ne (Finset.card_le_card hBS) fun heq ↦
      hdep ((Finset.eq_of_subset_of_card_le hBS heq.symm.le) ▸ hindB)
    obtain ⟨x, hxQ, hxB⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    let R : Finset (AG2 n) := depSymmDiff B {x} ∪ {x}
    have hR : IsAffineDepRel R Q := (isAffineDepRel_iff_exists_depSymmDiff hB).mpr
      ⟨{x}, Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨hxQ, hxB⟩),
        Finset.singleton_nonempty x, rfl⟩
    have hRQ : R ⊆ Q := (isAffineDepRel_def R Q ▸ hR).1
    have hR4 : 4 ≤ R.card := hR.four_le_card
    have hReq : R = Q := Finset.eq_of_subset_of_card_le hRQ (by omega)
    exact hnot ((isQuad_iff_isAffineDepRel_and_card_eq_four Finset.Subset.rfl).mpr
      ⟨hReq ▸ hR, hQ⟩)
  · intro hind ⟨hQ4, hsum⟩
    exact even_subset_sum_ne_zero_of_affineIndependent hind Finset.Subset.rfl
      ((Finset.card_pos (s := Q)).mp (by omega)) ⟨2, by omega⟩ hsum

/-- A cap in `AG2 n` is a finite quad-free subset. -/
@[expose] def IsCap {n : ℕ} (C : Finset (AG2 n)) : Prop :=
  ∀ Q ⊆ C, ¬IsQuad Q

theorem isCap_def {n : ℕ} (C : Finset (AG2 n)) :
    IsCap C = ∀ Q ⊆ C, ¬IsQuad Q := rfl

@[simp, grind =] theorem isCap_iff {n : ℕ} {C : Finset (AG2 n)} :
    IsCap C ↔ ∀ Q ⊆ C, ¬IsQuad Q := Iff.rfl

instance instDecidableIsCap {n : ℕ} (C : Finset (AG2 n)) : Decidable (IsCap C) :=
  decidable_of_iff (∀ Q ∈ C.powerset, ¬IsQuad Q) (by simp [IsCap, Finset.mem_powerset])

/-- Any subset of a cap is a cap. -/
theorem IsCap.mono {n : ℕ} {C₁ C₂ : Finset (AG2 n)} (h : C₁ ⊆ C₂) (hC₂ : IsCap C₂) :
    IsCap C₁ := fun Q hQ ↦ hC₂ Q (hQ.trans h)

/-- Image of a quad under an ambient affine equivalence is a quad. -/
private theorem IsQuad.image_affineEquiv {n : ℕ} {Q : Finset (AG2 n)} (hQ : IsQuad Q)
    (e : AG2 n ≃ᵃ[ZMod 2] AG2 n) : IsQuad (Q.image e) := by
  have hc := hQ.1
  refine ⟨by rw [Finset.card_image_of_injective Q e.injective, hc], ?_⟩
  rw [Finset.sum_image fun _ _ _ _ h ↦ e.injective h]
  exact (affineEquiv_even_finset_sum_eq_zero_iff e ⟨2, by omega⟩).mpr hQ.2

/-- Image of a cap under an ambient affine equivalence is a cap. -/
theorem IsCap.image_affineEquiv {n : ℕ} {C : Finset (AG2 n)} (hC : IsCap C)
    (e : AG2 n ≃ᵃ[ZMod 2] AG2 n) : IsCap (C.image e) := by
  intro Q hQ hQquad
  have hsub : Q.image e.symm ⊆ C := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨y, hyQ, rfl⟩
    rcases Finset.mem_image.mp (hQ hyQ) with ⟨z, hzC, rfl⟩
    simpa using hzC
  exact hC (Q.image e.symm) hsub (hQquad.image_affineEquiv e.symm)

/-- Affine equivalence preserves `IsCap`. -/
theorem AffinelyEquivalent.isCap_iff {n : ℕ} {C₁ C₂ : Finset (AG2 n)}
    (h : AffinelyEquivalent C₁ C₂) : IsCap C₁ ↔ IsCap C₂ := by
  refine ⟨fun h₁ ↦ ?_, fun h₂ ↦ ?_⟩
  · obtain ⟨e, rfl⟩ := affinelyEquivalent_def C₁ C₂ ▸ h; exact h₁.image_affineEquiv e
  · obtain ⟨e, rfl⟩ := affinelyEquivalent_def C₂ C₁ ▸ h.symm; exact h₂.image_affineEquiv e

/-- Every affinely independent finite set in `AG2 n` is a cap. -/
theorem isCap_of_affineIndependent {n : ℕ} {C : Finset (AG2 n)}
    (hind : AffineIndependent (ZMod 2) ((↑) : C → AG2 n)) : IsCap C := by
  intro Q hQC ⟨hcard, hsum⟩
  exact even_subset_sum_ne_zero_of_affineIndependent hind hQC
    (Finset.card_pos.mp (by omega)) ⟨2, by omega⟩ hsum

/-- A finite set `C` is a cap if and only if no affine dependence relation in `C` has size `4`. -/
theorem isCap_iff_forall_isAffineDepRel_card_ne_four {n : ℕ} {C : Finset (AG2 n)} :
    IsCap C ↔ ∀ R, IsAffineDepRel R C → R.card ≠ 4 := by
  constructor
  · intro hC R hR hc4
    have hRC : R ⊆ C := (isAffineDepRel_def R C ▸ hR).1
    exact hC R hRC ((isQuad_iff_isAffineDepRel_and_card_eq_four hRC).mpr ⟨hR, hc4⟩)
  · intro hR Q hQC hQ
    exact hR Q ((isQuad_iff_isAffineDepRel_and_card_eq_four hQC).mp hQ).1 hQ.1

/-- General-position characterization of caps: `C` is a cap if and only if every `4`-element
subset of `C` is affinely independent. -/
theorem isCap_iff_forall_four_affineIndependent {n : ℕ} {C : Finset (AG2 n)} :
    IsCap C ↔ ∀ Q ⊆ C, Q.card = 4 → AffineIndependent (ZMod 2) ((↑) : Q → AG2 n) := by
  constructor
  · intro hC Q hQC hQ
    exact (not_isQuad_iff_affineIndependent_of_card_eq_four hQ).mp (hC Q hQC)
  · intro h4 Q hQC hQ
    exact (not_isQuad_iff_affineIndependent_of_card_eq_four hQ.1).mpr (h4 Q hQC hQ.1) hQ

/-- A `$k$-cap` in `AG2 n` is a cap of cardinality `k`. -/
@[expose] def IsKCap {n : ℕ} (C : Finset (AG2 n)) (k : ℕ) : Prop :=
  IsCap C ∧ C.card = k

theorem isKCap_def {n : ℕ} (C : Finset (AG2 n)) (k : ℕ) :
    IsKCap C k = (IsCap C ∧ C.card = k) := rfl

@[simp, grind =] theorem isKCap_iff {n : ℕ} {C : Finset (AG2 n)} {k : ℕ} :
    IsKCap C k ↔ IsCap C ∧ C.card = k := Iff.rfl

/-- Affine equivalence preserves `IsKCap`. -/
theorem AffinelyEquivalent.isKCap_iff {n k : ℕ} {C₁ C₂ : Finset (AG2 n)}
    (h : AffinelyEquivalent C₁ C₂) : IsKCap C₁ k ↔ IsKCap C₂ k := by
  change (IsCap C₁ ∧ C₁.card = k) ↔ (IsCap C₂ ∧ C₂.card = k)
  rw [h.isCap_iff, h.card_eq]

/-- If `(B, C)` fits template `T` and no nonempty index subfamily `U` satisfies
`(familySymmDiff U T).card + U.card = 4`, then `C` is a cap. -/
theorem isCap_of_fitsTemplate {n b r : ℕ} {B C : Finset (AG2 n)} {T : Fin r → Finset (Fin b)}
    (hfit : FitsTemplate B C T)
    (hno4 : ∀ U : Finset (Fin r), U.Nonempty → (familySymmDiff U T).card + U.card ≠ 4) :
    IsCap C := by
  rw [isCap_iff_forall_isAffineDepRel_card_ne_four]
  exact (fitsTemplate_props hfit).2.2.2 fun U hU ↦ by rw [← familySymmDiff_def]; exact hno4 U hU

/-- If `(B, C)` fits a valid cap template `T`, then `C` is a cap. -/
theorem isCap_of_fitsTemplate_isCapTemplate {n b r : ℕ} {B C : Finset (AG2 n)}
    {T : Fin r → Finset (Fin b)} (hfit : FitsTemplate B C T) (hT : IsCapTemplate T) :
    IsCap C :=
  isCap_of_fitsTemplate hfit (isCapTemplate_def T |>.mp hT).2.2

/-- Converse template-to-cap bridge: if `(B, C)` fits an injective odd-sized (`≥ 5`) template `T`
that fails `IsCapTemplate T`, then `C` contains a quad and is not a cap. -/
theorem not_isCap_of_fitsTemplate_not_isCapTemplate {n b r : ℕ} {B C : Finset (AG2 n)}
    {T : Fin r → Finset (Fin b)} (hfit : FitsTemplate B C T) (hinj : Function.Injective T)
    (hodd5 : ∀ j, Odd (T j).card ∧ 5 ≤ (T j).card) (hnot : ¬IsCapTemplate T) : ¬IsCap C := by
  have hex : ∃ I : Finset (Fin r), I.Nonempty ∧ (familySymmDiff I T).card + I.card = 4 := by
    by_contra hall; push Not at hall
    exact hnot ((isCapTemplate_def T).mpr ⟨hinj, hodd5, hall⟩)
  obtain ⟨I, hIne, hI4⟩ := hex
  obtain ⟨hB, a, x, hsup⟩ := fitsTemplate_iff.mp hfit
  let emb : Fin b ↪ AG2 n := ⟨fun i ↦ (a i : AG2 n), fun _ _ h ↦ a.injective (Subtype.ext h)⟩
  let xemb : Fin r ↪ AG2 n := ⟨fun j ↦ (x j : AG2 n), fun _ _ h ↦ x.injective (Subtype.ext h)⟩
  let D₀ : Finset (AG2 n) := I.map xemb
  have hD₀sub : D₀ ⊆ C \ B := fun z hz ↦ by
    rcases Finset.mem_map.mp hz with ⟨j, _, rfl⟩; exact (x j).2
  have hD₀ne : D₀.Nonempty := hIne.map
  have hdep : depSymmDiff B D₀ = (familySymmDiff I T).map emb := by
    rw [depSymmDiff_def, Finset.fold_map]
    have hcg : I.fold symmDiff ∅ (basisSupport B ∘ ⇑xemb) =
        I.fold symmDiff ∅ (fun j ↦ (T j).map emb) := Finset.fold_congr fun j _ ↦ hsup j
    rw [hcg, ← familySymmDiff_def, familySymmDiff_map]
  let R : Finset (AG2 n) := depSymmDiff B D₀ ∪ D₀
  have hR : IsAffineDepRel R C :=
    (isAffineDepRel_iff_exists_depSymmDiff hB).mpr ⟨D₀, hD₀sub, hD₀ne, rfl⟩
  have hRcard : R.card = 4 := by
    rw [Finset.card_union_of_disjoint (disjoint_depSymmDiff_of_subset_sdiff hB hD₀sub),
      hdep, Finset.card_map, Finset.card_map, hI4]
  intro hC
  exact isCap_iff_forall_isAffineDepRel_card_ne_four.mp hC R hR hRcard

/-- Standard geometric realization `realizeTemplate n hb hbn T` of a cap template `T` is a cap. -/
theorem realizeTemplate_isCap {n b r : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n + 1)
    {T : Fin r → Finset (Fin b)} (hT : IsCapTemplate T) :
    IsCap (realizeTemplate n hb hbn T) := by
  obtain ⟨hinj, hodd5, _⟩ := (isCapTemplate_def T).mp hT
  exact isCap_of_fitsTemplate_isCapTemplate
    (fitsTemplate_realizeTemplate hb hbn hinj (fun j ↦ (hodd5 j).1)
      (fun j ↦ le_trans (by decide : 3 ≤ 5) (hodd5 j).2)) hT

/-- Cap-upgraded dimension-`8` counterexample: there exist two `8`-dimensional `12`-caps `C, C'` in
`AG2 8` sharing a `9`-element basis `B` of extended type `5-5-5-(3,3,3)` that are not affinely
equivalent. -/
theorem exists_dim8_12caps_same_extendedType_not_affinelyEquivalent :
    ∃ B C C' : Finset (AG2 8),
      B.card = 9 ∧ IsKCap C 12 ∧ IsKCap C' 12 ∧ HasAffineDim C 8 ∧ HasAffineDim C' 8 ∧
      HasBasisExtendedType B C [5, 5, 5] [3, 3, 3] ∧
      HasBasisExtendedType B C' [5, 5, 5] [3, 3, 3] ∧ ¬AffinelyEquivalent C C' := by
  obtain ⟨B, C, C', hB, hC, hC', hd, hd', hno4, hno4', hext, hext', hne⟩ :=
    exists_higherDim_same_extendedType_not_affinelyEquivalent
  exact ⟨B, C, C', hB, ⟨isCap_iff_forall_isAffineDepRel_card_ne_four.mpr hno4, hC⟩,
    ⟨isCap_iff_forall_isAffineDepRel_card_ne_four.mpr hno4', hC'⟩, hd, hd', hext, hext', hne⟩

/-- Setoid of subsets in `AG2 n` satisfying `P` modulo ambient affine equivalence. -/
@[expose] def capClassSetoid {n : ℕ} (P : Finset (AG2 n) → Prop) :
    Setoid {C : Finset (AG2 n) // P C} where
  r x y := AffinelyEquivalent x.1 y.1
  iseqv := ⟨fun x ↦ AffinelyEquivalent.refl x.1, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- If `P` is inhabited and any two subsets satisfying `P` are affinely equivalent, the quotient by
`capClassSetoid P` has cardinality `1`. -/
theorem natCard_quotient_capClass_eq_one {n : ℕ} {P : Finset (AG2 n) → Prop}
    (hex : ∃ C₀, P C₀) (huniq : ∀ C₁ C₂, P C₁ → P C₂ → AffinelyEquivalent C₁ C₂) :
    Nat.card (Quotient (capClassSetoid P)) = 1 := by
  obtain ⟨C₀, hP₀⟩ := hex
  let e : Unit ≃ Quotient (capClassSetoid P) :=
    { toFun := fun _ ↦ Quotient.mk (capClassSetoid P) ⟨C₀, hP₀⟩
      invFun := fun _ ↦ ()
      left_inv := fun _ ↦ rfl
      right_inv := Quotient.ind fun ⟨C, hP⟩ ↦ Quotient.sound (huniq C₀ C hP₀ hP) }
  exact (Nat.card_congr e.symm).trans Nat.card_unique

/-- If `C₁, C₂` satisfy `P`, are not affinely equivalent, and every subset satisfying `P` is
affinely equivalent to `C₁` or `C₂`, the quotient by `capClassSetoid P` has cardinality `2`. -/
theorem natCard_quotient_capClass_eq_two {n : ℕ} {P : Finset (AG2 n) → Prop}
    {C₁ C₂ : Finset (AG2 n)} (hP₁ : P C₁) (hP₂ : P C₂) (hne : ¬AffinelyEquivalent C₁ C₂)
    (hcov : ∀ C, P C → AffinelyEquivalent C C₁ ∨ AffinelyEquivalent C C₂) :
    Nat.card (Quotient (capClassSetoid P)) = 2 := by
  let q₁ : Quotient (capClassSetoid P) := Quotient.mk (capClassSetoid P) ⟨C₁, hP₁⟩
  let q₂ : Quotient (capClassSetoid P) := Quotient.mk (capClassSetoid P) ⟨C₂, hP₂⟩
  have hqne : q₁ ≠ q₂ := fun h ↦ hne (Quotient.exact h)
  have hbij : Function.Bijective (fun b : Bool ↦ if b then q₂ else q₁) := by
    refine ⟨fun b₁ b₂ h ↦ ?_, Quotient.ind fun ⟨C, hP⟩ ↦ ?_⟩
    · cases b₁ <;> cases b₂ <;> simp_all [hqne.symm]
    · rcases hcov C hP with h₁ | h₂
      · exact ⟨false, Quotient.sound h₁.symm⟩
      · exact ⟨true, Quotient.sound h₂.symm⟩
  exact (Nat.card_congr (Equiv.ofBijective _ hbij).symm).trans (by simp)

/-! ### First quad closure, complete caps, and maximal caps -/

/-- The first quad closure $\mathrm{QC}_1(S)$ of `S : Finset (AG2 n)`, uniting `S` with all sums of
three pairwise distinct elements of `S`. -/
@[expose] def firstQuadClosure {n : ℕ} (S : Finset (AG2 n)) : Finset (AG2 n) :=
  S ∪ (S.powersetCard 3).image (fun T ↦ ∑ x ∈ T, x)

theorem firstQuadClosure_def {n : ℕ} (S : Finset (AG2 n)) :
    firstQuadClosure S = S ∪ (S.powersetCard 3).image (fun T ↦ ∑ x ∈ T, x) := rfl

/-- Pointwise membership criterion for `firstQuadClosure S`. -/
theorem mem_firstQuadClosure {n : ℕ} {S : Finset (AG2 n)} {p : AG2 n} :
    p ∈ firstQuadClosure S ↔ p ∈ S ∨
      ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ p = x + y + z := by
  rw [firstQuadClosure_def, Finset.mem_union, Finset.mem_image]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨T, hT, rfl⟩
    obtain ⟨hTS, hTc⟩ := Finset.mem_powersetCard.mp hT
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hTc
    have hx : x ∈ S := hTS (by simp)
    have hy : y ∈ S := hTS (by simp)
    have hz : z ∈ S := hTS (by simp)
    refine ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz, ?_⟩
    rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz, add_assoc]
  · rintro ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz, rfl⟩
    refine ⟨{x, y, z}, Finset.mem_powersetCard.mpr ⟨?_, Finset.card_eq_three.mpr
      ⟨x, y, z, hxy, hxz, hyz, rfl⟩⟩, ?_⟩
    · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    · rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz, add_assoc]

/-- Every finite set is contained in its first quad closure. -/
theorem subset_firstQuadClosure {n : ℕ} (S : Finset (AG2 n)) : S ⊆ firstQuadClosure S :=
  Finset.subset_union_left

/-- The first quad closure of `S` lies inside `affineSpan (ZMod 2) S`. -/
theorem firstQuadClosure_subset_affineSpan {n : ℕ} (S : Finset (AG2 n)) :
    (firstQuadClosure S : Set (AG2 n)) ⊆ affineSpan (ZMod 2) (S : Set (AG2 n)) := by
  intro p hp
  rcases Finset.mem_union.mp hp with hpS | hp3
  · exact mem_affineSpan (ZMod 2) hpS
  · rcases Finset.mem_image.mp hp3 with ⟨T, hT, rfl⟩
    obtain ⟨hTS, hTc⟩ := Finset.mem_powersetCard.mp hT
    exact mem_affineSpan_finset_iff_odd_finset_sum.mpr ⟨T, hTS, ⟨1, by omega⟩, rfl⟩

/-- Upper bound `|QC₁(S)| ≤ |S| + (|S| choose 3)`. -/
theorem card_firstQuadClosure_le {n : ℕ} (S : Finset (AG2 n)) :
    (firstQuadClosure S).card ≤ S.card + S.card.choose 3 := by
  calc (firstQuadClosure S).card
      ≤ S.card + ((S.powersetCard 3).image (fun T ↦ ∑ x ∈ T, x)).card := Finset.card_union_le _ _
    _ ≤ S.card + (S.powersetCard 3).card := Nat.add_le_add_left Finset.card_image_le _
    _ = S.card + S.card.choose 3 := by rw [Finset.card_powersetCard]

/-- Covariance of `firstQuadClosure` under ambient affine equivalences. -/
private theorem firstQuadClosure_image_affineEquiv {n : ℕ} (S : Finset (AG2 n))
    (e : AG2 n ≃ᵃ[ZMod 2] AG2 n) :
    firstQuadClosure (S.image e) = (firstQuadClosure S).image e := by
  ext q; constructor
  · intro hq; rw [Finset.mem_image]
    rcases mem_firstQuadClosure.mp hq with hqS | ⟨x', hx', y', hy', z', hz', hxy', hxz', hyz', rfl⟩
    · rcases Finset.mem_image.mp hqS with ⟨x, hx, rfl⟩
      exact ⟨x, subset_firstQuadClosure S hx, rfl⟩
    · rcases Finset.mem_image.mp hx' with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hy' with ⟨y, hy, rfl⟩
      rcases Finset.mem_image.mp hz' with ⟨z, hz, rfl⟩
      have hxy : x ≠ y := fun h ↦ hxy' (congr_arg e h)
      have hxz : x ≠ z := fun h ↦ hxz' (congr_arg e h)
      have hyz : y ≠ z := fun h ↦ hyz' (congr_arg e h)
      refine ⟨x + y + z, mem_firstQuadClosure.mpr
        (Or.inr ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz, rfl⟩), ?_⟩
      have hmap := map_odd_tuple_sum e.toAffineMap (k := 1) ![x, y, z]
      simpa [Fin.sum_univ_three, add_assoc] using hmap
  · intro hq; rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    rw [mem_firstQuadClosure]
    rcases mem_firstQuadClosure.mp hp with hpS | ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz, rfl⟩
    · exact Or.inl (Finset.mem_image_of_mem e hpS)
    · refine Or.inr ⟨e x, Finset.mem_image_of_mem e hx, e y, Finset.mem_image_of_mem e hy,
        e z, Finset.mem_image_of_mem e hz, e.injective.ne hxy, e.injective.ne hxz,
        e.injective.ne hyz, ?_⟩
      have hmap := map_odd_tuple_sum e.toAffineMap (k := 1) ![x, y, z]
      simpa [Fin.sum_univ_three, add_assoc] using hmap

/-- Adjoining `p ∉ C` to a cap `C` preserves `IsCap` if and only if `p ∉ firstQuadClosure C`. -/
theorem isCap_insert_iff {n : ℕ} {C : Finset (AG2 n)} (hC : IsCap C) {p : AG2 n} (hp : p ∉ C) :
    IsCap (insert p C) ↔ p ∉ firstQuadClosure C := by
  constructor
  · intro hins hmem
    rcases mem_firstQuadClosure.mp hmem with hpC | ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz, rfl⟩
    · exact hp hpC
    · let Q : Finset (AG2 n) := insert (x + y + z) {x, y, z}
      have hnot3 : x + y + z ∉ ({x, y, z} : Finset (AG2 n)) := fun hm ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact hp (h.symm ▸ hx)
        · exact hp (h.symm ▸ hy)
        · exact hp (h.symm ▸ hz)
      have hQsub : Q ⊆ insert (x + y + z) C := Finset.insert_subset_insert _ fun w hw ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> assumption
      have hQcard : Q.card = 4 := by
        rw [Finset.card_insert_of_notMem hnot3,
          Finset.card_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩]
      have hQsum : ∑ w ∈ Q, w = 0 := by
        rw [Finset.sum_insert hnot3, Finset.sum_insert (by simp [hxy, hxz]),
          Finset.sum_pair hyz]
        calc x + y + z + (x + (y + z)) = (x + x) + (y + y) + (z + z) := by abel
          _ = 0 := by simp
      exact hins Q hQsub ⟨hQcard, hQsum⟩
  · intro hnot Q hQ ⟨hQcard, hQsum⟩
    by_cases hpQ : p ∈ Q
    · have hTC : Q.erase p ⊆ C := fun w hw ↦
        (Finset.mem_insert.mp (hQ (Finset.erase_subset p Q hw))).resolve_left
          (Finset.ne_of_mem_erase hw)
      have hTcard : (Q.erase p).card = 3 := by have := Finset.card_erase_add_one hpQ; omega
      have hsplit : p + ∑ w ∈ Q.erase p, w = 0 := (Finset.add_sum_erase Q id hpQ).trans hQsum
      have hp_eq : ∑ w ∈ Q.erase p, w = p := by
        rw [← zero_add (∑ w ∈ Q.erase p, w), ← add_self_eq_zero p, add_assoc, hsplit, add_zero]
      exact hnot (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨Q.erase p, Finset.mem_powersetCard.mpr ⟨hTC, hTcard⟩, hp_eq⟩))
    · exact hC Q (fun w hw ↦ (Finset.mem_insert.mp (hQ hw)).resolve_left fun hwp ↦ hpQ (hwp ▸ hw))
        ⟨hQcard, hQsum⟩

/-- A cap `C` is complete if it is maximal among quad-free subsets of its own affine span
`affineSpan (ZMod 2) C`. -/
@[expose] def IsCompleteCap {n : ℕ} (C : Finset (AG2 n)) : Prop :=
  IsCap C ∧ ∀ p ∈ affineSpan (ZMod 2) (C : Set (AG2 n)), p ∉ C → ¬IsCap (insert p C)

theorem isCompleteCap_def {n : ℕ} (C : Finset (AG2 n)) :
    IsCompleteCap C =
      (IsCap C ∧ ∀ p ∈ affineSpan (ZMod 2) (C : Set (AG2 n)), p ∉ C → ¬IsCap (insert p C)) := rfl

instance instDecidableIsCompleteCap {n : ℕ} (C : Finset (AG2 n)) : Decidable (IsCompleteCap C) :=
  decidable_of_iff
    (IsCap C ∧ ∀ p : AG2 n, p ∈ affineSpan (ZMod 2) (C : Set (AG2 n)) → p ∉ C →
      ¬IsCap (insert p C)) (by simp [IsCompleteCap])

/-- A cap `C` is complete if and only if its first quad closure equals its affine span. -/
theorem isCompleteCap_iff_firstQuadClosure_eq_affineSpan {n : ℕ} {C : Finset (AG2 n)}
    (hC : IsCap C) :
    IsCompleteCap C ↔
      (firstQuadClosure C : Set (AG2 n)) = affineSpan (ZMod 2) (C : Set (AG2 n)) := by
  rw [IsCompleteCap, and_iff_right hC]
  refine ⟨fun h ↦ Set.Subset.antisymm (firstQuadClosure_subset_affineSpan C) fun p hp ↦ ?_,
    fun heq p hp hpC ↦ ?_⟩
  · by_cases hpC : p ∈ C
    · exact subset_firstQuadClosure C hpC
    · exact not_not.mp ((isCap_insert_iff hC hpC).not.mp (h p hp hpC))
  · rw [isCap_insert_iff hC hpC]
    have hp' : p ∈ (firstQuadClosure C : Set (AG2 n)) := heq.symm ▸ hp
    exact not_not.mpr (Finset.mem_coe.mp hp')

/-- Affine equivalence preserves `IsCompleteCap`. -/
theorem AffinelyEquivalent.isCompleteCap_iff {n : ℕ} {C₁ C₂ : Finset (AG2 n)}
    (h : AffinelyEquivalent C₁ C₂) : IsCompleteCap C₁ ↔ IsCompleteCap C₂ := by
  suffices ∀ {A B : Finset (AG2 n)}, AffinelyEquivalent A B → IsCompleteCap A → IsCompleteCap B from
    ⟨this h, this h.symm⟩
  intro A B hAB hA
  obtain ⟨e, rfl⟩ := affinelyEquivalent_def A B ▸ hAB
  have hC' : IsCap (A.image e) := hA.1.image_affineEquiv e
  rw [isCompleteCap_iff_firstQuadClosure_eq_affineSpan hC', firstQuadClosure_image_affineEquiv,
    Finset.coe_image, Finset.coe_image, ← AffineEquiv.coe_toAffineMap, ← AffineSubspace.map_span,
    AffineSubspace.coe_map, AffineEquiv.coe_toAffineMap,
    ← (isCompleteCap_iff_firstQuadClosure_eq_affineSpan hA.1).mp hA]

/-- Cardinality obstruction to completeness: if `|C| + (|C| choose 3) < 2 ^ affineDim C` for a
nonempty set `C`, then `C` cannot be a complete cap. -/
theorem not_isCompleteCap_of_card_firstQuadClosure_lt_two_pow {n : ℕ} {C : Finset (AG2 n)}
    (hne : C.Nonempty) (hlt : C.card + C.card.choose 3 < 2 ^ affineDim C) :
    ¬IsCompleteCap C := by
  intro hcomp
  have heq := (isCompleteCap_iff_firstQuadClosure_eq_affineSpan hcomp.1).mp hcomp
  have hfin : firstQuadClosure C = (affineSpan (ZMod 2) (C : Set (AG2 n)) : Set (AG2 n)).toFinset :=
    by ext x; simp [← Finset.mem_coe, heq]
  have hcard_span := card_toFinset_affineSpan_eq_two_pow hne
  rw [← affineDim_def, ← hfin] at hcard_span
  have hle := card_firstQuadClosure_le C; omega

/-- A cap `C` is maximal in the ambient space `AG2 n` if no point `p ∉ C` can be adjoined without
creating a quad. -/
@[expose] def IsMaximalCap {n : ℕ} (C : Finset (AG2 n)) : Prop :=
  IsCap C ∧ ∀ p : AG2 n, p ∉ C → ¬IsCap (insert p C)

theorem isMaximalCap_def {n : ℕ} (C : Finset (AG2 n)) :
    IsMaximalCap C = (IsCap C ∧ ∀ p : AG2 n, p ∉ C → ¬IsCap (insert p C)) := rfl

instance instDecidableIsMaximalCap {n : ℕ} (C : Finset (AG2 n)) : Decidable (IsMaximalCap C) := by
  unfold IsMaximalCap; infer_instance

/-- A cap `C` is maximal in `AG2 n` if and only if `firstQuadClosure C = Finset.univ`. -/
theorem isMaximalCap_iff_firstQuadClosure_eq_univ {n : ℕ} {C : Finset (AG2 n)} (hC : IsCap C) :
    IsMaximalCap C ↔ firstQuadClosure C = Finset.univ := by
  rw [IsMaximalCap, and_iff_right hC, Finset.eq_univ_iff_forall]
  refine ⟨fun h p ↦ ?_, fun h p hpC ↦ ?_⟩
  · by_cases hpC : p ∈ C
    · exact subset_firstQuadClosure C hpC
    · exact not_not.mp ((isCap_insert_iff hC hpC).not.mp (h p hpC))
  · rw [isCap_insert_iff hC hpC]; exact not_not.mpr (h p)

/-- Affine equivalence preserves `IsMaximalCap`. -/
theorem AffinelyEquivalent.isMaximalCap_iff {n : ℕ} {C₁ C₂ : Finset (AG2 n)}
    (h : AffinelyEquivalent C₁ C₂) : IsMaximalCap C₁ ↔ IsMaximalCap C₂ := by
  suffices ∀ {A B : Finset (AG2 n)}, AffinelyEquivalent A B → IsMaximalCap A → IsMaximalCap B from
    ⟨this h, this h.symm⟩
  intro A B hAB hA
  obtain ⟨e, rfl⟩ := affinelyEquivalent_def A B ▸ hAB
  have hC' : IsCap (A.image e) := hA.1.image_affineEquiv e
  rw [isMaximalCap_iff_firstQuadClosure_eq_univ hC', firstQuadClosure_image_affineEquiv,
    (isMaximalCap_iff_firstQuadClosure_eq_univ hA.1).mp hA, Finset.eq_univ_iff_forall]
  intro y; exact Finset.mem_image.mpr ⟨e.symm y, Finset.mem_univ _, e.apply_symm_apply y⟩

/-- A cap `C` in `AG2 n` is maximal in the ambient space if and only if `C` spans `AG2 n` (has
affine dimension `n`) and is complete. -/
theorem isMaximalCap_iff_hasAffineDim_and_isCompleteCap {n : ℕ} {C : Finset (AG2 n)}
    (hC : IsCap C) : IsMaximalCap C ↔ HasAffineDim C n ∧ IsCompleteCap C := by
  rw [isMaximalCap_iff_firstQuadClosure_eq_univ hC,
    isCompleteCap_iff_firstQuadClosure_eq_affineSpan hC, hasAffineDim_iff]
  constructor
  · intro huniv
    have hne : C.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 : (0 : AG2 n) ∈ firstQuadClosure C := huniv ▸ Finset.mem_univ 0
      simp [hempty, firstQuadClosure_def] at h0
    have hspan_univ : (affineSpan (ZMod 2) (C : Set (AG2 n)) : Set (AG2 n)) = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun p ↦
        firstQuadClosure_subset_affineSpan C (huniv ▸ Finset.mem_univ p)
    have hfin : (affineSpan (ZMod 2) (C : Set (AG2 n)) : Set (AG2 n)).toFinset = Finset.univ := by
      ext x; simp [hspan_univ]
    have huniv_card : (Finset.univ : Finset (AG2 n)).card = 2 ^ n := by simp
    have hcard := card_toFinset_affineSpan_eq_two_pow hne
    rw [← affineDim_def, hfin, huniv_card] at hcard
    exact ⟨⟨hne, (Nat.pow_right_injective (by decide : 1 < 2) hcard).symm⟩,
      by rw [huniv, Finset.coe_univ, hspan_univ]⟩
  · rintro ⟨⟨hne, hdim⟩, heq⟩
    have hfin : firstQuadClosure C =
        (affineSpan (ZMod 2) (C : Set (AG2 n)) : Set (AG2 n)).toFinset := by
      ext x; simp [← Finset.mem_coe, heq]
    have hcard := card_toFinset_affineSpan_eq_two_pow hne
    rw [← affineDim_def, hdim, ← hfin] at hcard
    exact Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa using hcard.ge)

/-! ### Basis supports in caps, small-dependent-set caps, and $6$-dimensional caps -/

/-- Every dependent element `x ∈ C \ B` of a cap `C` with set basis `B` is the sum of an odd
number `≥ 5` of basis elements. -/
theorem odd_and_five_le_card_basisSupport_of_isCap {n : ℕ} {B C : Finset (AG2 n)}
    (hC : IsCap C) (hB : IsSetBasis B C) {x : AG2 n} (hx : x ∈ C \ B) :
    Odd (basisSupport B x).card ∧ 5 ≤ (basisSupport B x).card := by
  obtain ⟨_, _, hind, hspan⟩ := isSetBasis_def B C ▸ hB
  have hxsp : x ∈ affineSpan (ZMod 2) (B : Set (AG2 n)) :=
    hspan ▸ mem_affineSpan (ZMod 2) (Finset.mem_sdiff.mp hx).1
  have hodd : Odd (basisSupport B x).card := odd_card_basisSupport hind hxsp
  let R : Finset (AG2 n) := depSymmDiff B {x} ∪ {x}
  have hsub : ({x} : Finset (AG2 n)) ⊆ C \ B := Finset.singleton_subset_iff.mpr hx
  have hR : IsAffineDepRel R C :=
    (isAffineDepRel_iff_exists_depSymmDiff hB).mpr ⟨{x}, hsub, Finset.singleton_nonempty x, rfl⟩
  have hR4 : 4 ≤ R.card := hR.four_le_card
  have hRne4 : R.card ≠ 4 := isCap_iff_forall_isAffineDepRel_card_ne_four.mp hC R hR
  have hRcard : R.card = (basisSupport B x).card + 1 := by
    rw [Finset.card_union_of_disjoint (disjoint_depSymmDiff_of_subset_sdiff hB hsub),
      depSymmDiff_singleton, Finset.card_singleton]
  rcases hodd with ⟨k, hk⟩
  exact ⟨⟨k, hk⟩, by omega⟩

/-- Injectivity of `basisSupport B` on the dependent set `C \ B` (indeed on `C`). -/
theorem basisSupport_injOn_sdiff {n : ℕ} {B C : Finset (AG2 n)} (hB : IsSetBasis B C)
    {x₁ x₂ : AG2 n} (hx₁ : x₁ ∈ C \ B) (hx₂ : x₂ ∈ C \ B)
    (heq : basisSupport B x₁ = basisSupport B x₂) : x₁ = x₂ := by
  obtain ⟨_, _, hind, hspan⟩ := isSetBasis_def B C ▸ hB
  have hsp₁ : x₁ ∈ affineSpan (ZMod 2) (B : Set (AG2 n)) :=
    hspan ▸ mem_affineSpan (ZMod 2) (Finset.mem_sdiff.mp hx₁).1
  have hsp₂ : x₂ ∈ affineSpan (ZMod 2) (B : Set (AG2 n)) :=
    hspan ▸ mem_affineSpan (ZMod 2) (Finset.mem_sdiff.mp hx₂).1
  rw [← sum_basisSupport hind hsp₁, heq, sum_basisSupport hind hsp₂]

/-- For distinct dependent points `x₁ ≠ x₂` in a cap `C` with set basis `B`, the symmetric
difference of `basisSupport B x₁` and `basisSupport B x₂` never has cardinality `2`. -/
private theorem card_symmDiff_basisSupport_ne_two {n : ℕ} {B C : Finset (AG2 n)}
    (hC : IsCap C) (hB : IsSetBasis B C) {x₁ x₂ : AG2 n}
    (hx₁ : x₁ ∈ C \ B) (hx₂ : x₂ ∈ C \ B) (hne : x₁ ≠ x₂) :
    (basisSupport B x₁ ∆ basisSupport B x₂).card ≠ 2 := by
  intro hc2
  let D₀ : Finset (AG2 n) := {x₁, x₂}
  have hD₀sub : D₀ ⊆ C \ B := fun z hz ↦ by
    simp only [D₀, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hdep : depSymmDiff B D₀ = basisSupport B x₁ ∆ basisSupport B x₂ := by
    rw [depSymmDiff_insert B (Finset.notMem_singleton.mpr hne), depSymmDiff_singleton]
  let R : Finset (AG2 n) := depSymmDiff B D₀ ∪ D₀
  have hR : IsAffineDepRel R C := (isAffineDepRel_iff_exists_depSymmDiff hB).mpr
    ⟨D₀, hD₀sub, ⟨x₁, Finset.mem_insert_self _ _⟩, rfl⟩
  have hRcard : R.card = 4 := by
    rw [Finset.card_union_of_disjoint (disjoint_depSymmDiff_of_subset_sdiff hB hD₀sub),
      hdep, hc2, Finset.card_pair hne]
  exact isCap_iff_forall_isAffineDepRel_card_ne_four.mp hC R hR hRcard

/-- For three pairwise distinct dependent points `x₁, x₂, x₃ ∈ C \ B` in a cap `C`, the three-way
symmetric difference of their basis supports never has cardinality `1`. -/
private theorem card_symmDiff_three_basisSupport_ne_one {n : ℕ} {B C : Finset (AG2 n)}
    (hC : IsCap C) (hB : IsSetBasis B C) {x₁ x₂ x₃ : AG2 n}
    (hx₁ : x₁ ∈ C \ B) (hx₂ : x₂ ∈ C \ B) (hx₃ : x₃ ∈ C \ B)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) :
    ((basisSupport B x₁ ∆ basisSupport B x₂) ∆ basisSupport B x₃).card ≠ 1 := by
  intro hc1
  let D₀ : Finset (AG2 n) := {x₁, x₂, x₃}
  have hD₀sub : D₀ ⊆ C \ B := fun z hz ↦ by
    simp only [D₀, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hnot1 : x₁ ∉ ({x₂, x₃} : Finset (AG2 n)) := by simp [h12, h13]
  have hdep : depSymmDiff B D₀ = (basisSupport B x₁ ∆ basisSupport B x₂) ∆ basisSupport B x₃ := by
    rw [depSymmDiff_insert B hnot1, depSymmDiff_insert B (Finset.notMem_singleton.mpr h23),
      depSymmDiff_singleton, symmDiff_assoc]
  let R : Finset (AG2 n) := depSymmDiff B D₀ ∪ D₀
  have hR : IsAffineDepRel R C := (isAffineDepRel_iff_exists_depSymmDiff hB).mpr
    ⟨D₀, hD₀sub, ⟨x₁, Finset.mem_insert_self _ _⟩, rfl⟩
  have hRcard : R.card = 4 := by
    rw [Finset.card_union_of_disjoint (disjoint_depSymmDiff_of_subset_sdiff hB hD₀sub), hdep, hc1,
      Finset.card_insert_of_notMem hnot1, Finset.card_pair h23]
  exact isCap_iff_forall_isAffineDepRel_card_ne_four.mp hC R hR hRcard

/-- Every finite subset `S : Finset (AG2 n)` of affine dimension `m` has size at least `m + 1`. -/
theorem HasAffineDim.card_ge_add_one {n m : ℕ} {S : Finset (AG2 n)} (hS : HasAffineDim S m) :
    m + 1 ≤ S.card := by
  obtain ⟨B, hB⟩ := exists_isSetBasis (hasAffineDim_iff.mp hS).1
  have hc := hB.card_eq_dim_add_one hS
  have hle := Finset.card_le_card (isSetBasis_def B S ▸ hB).1
  omega

/-- No `m`-dimensional cap in `AG2 n` has cardinality `m` (disproving the literal `k = m` typo). -/
theorem not_exists_cap_card_eq_dim {n m : ℕ} :
    ¬∃ C : Finset (AG2 n), IsCap C ∧ HasAffineDim C m ∧ C.card = m := by
  rintro ⟨C, _, hdim, hc⟩; have := hdim.card_ge_add_one; omega

/-- Concrete disproof in `AG2 7`: no `7`-dimensional cap in `AG2 7` has cardinality `7`. -/
theorem not_exists_dim7_cap_card_eq_seven :
    ¬∃ C : Finset (AG2 7), IsCap C ∧ HasAffineDim C 7 ∧ C.card = 7 :=
  not_exists_cap_card_eq_dim

/-- Any `m`-dimensional subset `C` of cardinality `m + 1` in `AG2 n` is affinely independent. -/
theorem affineIndependent_of_hasAffineDim_of_card_eq_add_one {n m : ℕ} {C : Finset (AG2 n)}
    (hdim : HasAffineDim C m) (hcard : C.card = m + 1) :
    AffineIndependent (ZMod 2) ((↑) : C → AG2 n) := by
  obtain ⟨B, hB⟩ := exists_isSetBasis (hasAffineDim_iff.mp hdim).1
  have hBC : B ⊆ C := (isSetBasis_def B C ▸ hB).1
  have hindB : AffineIndependent (ZMod 2) (Subtype.val : B → AG2 n) :=
    (isSetBasis_def B C ▸ hB).2.2.1
  have hBcard : B.card = m + 1 := hB.card_eq_dim_add_one hdim
  have heq : B = C := Finset.eq_of_subset_of_card_le hBC (by omega)
  exact heq ▸ hindB

/-- Any two `m`-dimensional subsets of cardinality `m + 1` in `AG2 n` are affinely equivalent. -/
theorem affinelyEquivalent_of_hasAffineDim_of_card_eq_add_one {n m : ℕ} {C₁ C₂ : Finset (AG2 n)}
    (hd₁ : HasAffineDim C₁ m) (hc₁ : C₁.card = m + 1)
    (hd₂ : HasAffineDim C₂ m) (hc₂ : C₂.card = m + 1) :
    AffinelyEquivalent C₁ C₂ := by
  let T : Fin 0 → Finset (Fin (m + 1)) := Fin.elim0
  have fit_of {C : Finset (AG2 n)} (hd : HasAffineDim C m) (hc : C.card = m + 1) :
      FitsTemplate C C T := by
    have hind := affineIndependent_of_hasAffineDim_of_card_eq_add_one hd hc
    have hB : IsSetBasis C C :=
      (isSetBasis_def C C).symm ▸ ⟨Finset.Subset.rfl, (hasAffineDim_iff.mp hd).1, hind, rfl⟩
    let a : Fin (m + 1) ≃ ↑C := (Fintype.equivFinOfCardEq (by simp [hc])).symm
    let x : Fin 0 ≃ ↑(C \ C) := (Fintype.equivFinOfCardEq (by simp)).symm
    exact fitsTemplate_iff.mpr ⟨hB, a, x, fun j ↦ Fin.elim0 j⟩
  exact affinelyEquivalent_of_fitsTemplate (fit_of hd₁ hc₁) (fit_of hd₂ hc₂)

/-- For `m ≤ n`, the `m`-dimensional `(m + 1)`-caps in `AG2 n` form a single affine equivalence
class. -/
theorem natCard_quotient_caps_card_eq_dim_add_one {n m : ℕ} (hmn : m ≤ n) :
    Nat.card (Quotient (capClassSetoid
      (fun C : Finset (AG2 n) ↦ IsKCap C (m + 1) ∧ HasAffineDim C m))) = 1 := by
  refine natCard_quotient_capClass_eq_one ?_ fun C₁ C₂ h₁ h₂ ↦
    affinelyEquivalent_of_hasAffineDim_of_card_eq_add_one h₁.2 h₁.1.2 h₂.2 h₂.1.2
  let C₀ := stdAffineBasis n (m + 1) (by omega) (by omega)
  have hB₀ : IsSetBasis C₀ C₀ := isSetBasis_stdAffineBasis (by omega) (by omega)
  have hc₀ : C₀.card = m + 1 := card_stdAffineBasis (by omega) (by omega)
  have hd₀ : HasAffineDim C₀ m := by
    have := hB₀.hasAffineDim_card_sub_one; rwa [hc₀, Nat.add_sub_cancel] at this
  exact ⟨C₀, ⟨isCap_of_affineIndependent (isSetBasis_def C₀ C₀ ▸ hB₀).2.2.1, hc₀⟩, hd₀⟩

/-- Combinatorial template on `Fin (m + 1)` with a single dependent element of support size `r`. -/
private def singleSupportTemplate (m r : ℕ) (hr : r ≤ m + 1) : Fin 1 → Finset (Fin (m + 1)) :=
  fun _ ↦ (Finset.univ : Finset (Fin r)).map
    ⟨fun j ↦ ⟨j.val, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩

private theorem card_singleSupportTemplate (m r : ℕ) (hr : r ≤ m + 1) (j : Fin 1) :
    (singleSupportTemplate m r hr j).card = r := by
  simp [singleSupportTemplate]

private theorem isCapTemplate_singleSupportTemplate {m r : ℕ} (hr : r ≤ m + 1) (hodd : Odd r)
    (hr5 : 5 ≤ r) : IsCapTemplate (singleSupportTemplate m r hr) := by
  rw [isCapTemplate_def]
  refine ⟨fun i j _ ↦ Subsingleton.elim i j,
    fun j ↦ by rw [card_singleSupportTemplate]; exact ⟨hodd, hr5⟩, fun I hIne ↦ ?_⟩
  have hI : I = {0} := by
    rcases hIne with ⟨j, hj⟩
    rw [Subsingleton.elim j 0] at hj; ext k; rw [Subsingleton.elim k 0]; simp [hj]
  rw [hI, familySymmDiff_singleton, Finset.card_singleton, card_singleSupportTemplate]; omega

private theorem vennAtom_fin_one {α : Type} [DecidableEq α] (U S : Finset α) (hSU : S ⊆ U)
    (v : Fin 1 → Bool) : vennAtom U (fun _ : Fin 1 ↦ S) v = if v 0 then S else U \ S := by
  ext z; rw [mem_vennAtom]
  have hiff : (∀ j : Fin 1, decide (z ∈ S) = v j) ↔ decide (z ∈ S) = v 0 :=
    ⟨fun h ↦ h 0, fun h j ↦ Subsingleton.elim j 0 ▸ h⟩
  rw [hiff]; cases v 0
  · simp [Finset.mem_sdiff]
  · simp only [↓reduceIte, decide_eq_true_eq]
    exact ⟨fun h ↦ h.2, fun hz ↦ ⟨hSU hz, hz⟩⟩

private theorem fitsTemplate_singleSupportTemplate {n m r : ℕ} {B C : Finset (AG2 n)}
    (hB : IsSetBasis B C) (hBcard : B.card = m + 1) {x : AG2 n} (hsdiff : C \ B = {x})
    (hrcard : (basisSupport B x).card = r) (hr : r ≤ m + 1) :
    FitsTemplate B C (singleSupportTemplate m r hr) := by
  obtain ⟨_, _, hind, hspan⟩ := isSetBasis_def B C ▸ hB
  have hx : x ∈ C \ B := hsdiff ▸ Finset.mem_singleton_self x
  have hxsp : x ∈ affineSpan (ZMod 2) (B : Set (AG2 n)) :=
    hspan ▸ mem_affineSpan (ZMod 2) (Finset.mem_sdiff.mp hx).1
  have hsubB : basisSupport B x ⊆ B := basisSupport_subset hind hxsp
  let F : Fin 1 → Finset (AG2 n) := fun _ ↦ basisSupport B x
  let T := singleSupportTemplate m r hr
  have hvenn : ∀ v : Fin 1 → Bool, (vennAtom Finset.univ T v).card = (vennAtom B F v).card := by
    intro v
    change (vennAtom Finset.univ (fun _ ↦ T 0) v).card = (vennAtom B (fun _ ↦ F 0) v).card
    rw [vennAtom_fin_one Finset.univ (T 0) (Finset.subset_univ _) v,
      vennAtom_fin_one B (F 0) hsubB v]
    have ht : (T 0).card = r := card_singleSupportTemplate m r hr 0
    have hf : (F 0).card = r := hrcard
    cases v 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hc1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (T 0))
      have hc2 := Finset.card_sdiff_add_card_eq_card hsubB
      have hu : (Finset.univ : Finset (Fin (m + 1))).card = m + 1 := by simp
      change (B \ F 0).card + (F 0).card = B.card at hc2; omega
    · simp only [↓reduceIte, ht, hf]
  obtain ⟨a, ha⟩ := exists_equiv_forall_map_eq_of_vennAtom_card_eq T (fun _ ↦ hsubB) hvenn
  let xeq : Fin 1 ≃ ↑(C \ B) :=
    { toFun := fun _ ↦ ⟨x, hx⟩
      invFun := fun _ ↦ 0
      left_inv := fun j ↦ Subsingleton.elim 0 j
      right_inv := fun y ↦ Subtype.ext (by
        have hy : y.1 ∈ ({x} : Finset (AG2 n)) := hsdiff ▸ y.2
        exact (Finset.mem_singleton.mp hy).symm) }
  exact fitsTemplate_iff.mpr ⟨hB, a, xeq, fun j ↦ ha j⟩

/-- Every `m`-dimensional `(m + 2)`-cap `C` in `AG2 n` decomposes as `insert x B` for a set basis
`B` and dependent point `x ∉ B` whose unique odd basis support has cardinality `r` satisfying
`Odd r` and `5 ≤ r ≤ m + 1` (with `HasBasisType B C [r]`). -/
theorem exists_basis_and_odd_five_le_of_card_eq_dim_add_two {n m : ℕ} {C : Finset (AG2 n)}
    (hC : IsCap C) (hdim : HasAffineDim C m) (hcard : C.card = m + 2) :
    ∃ (B : Finset (AG2 n)) (x : AG2 n),
      IsSetBasis B C ∧ x ∉ B ∧ C = insert x B ∧ Odd (basisSupport B x).card ∧
      5 ≤ (basisSupport B x).card ∧ (basisSupport B x).card ≤ m + 1 ∧
      HasBasisType B C [(basisSupport B x).card] := by
  obtain ⟨B, hB⟩ := exists_isSetBasis (hasAffineDim_iff.mp hdim).1
  obtain ⟨hBC, _, hind, hspan⟩ := isSetBasis_def B C ▸ hB
  have hBcard : B.card = m + 1 := hB.card_eq_dim_add_one hdim
  have hsdiff_card : (C \ B).card = 1 := by
    have := Finset.card_sdiff_add_card_eq_card hBC; omega
  obtain ⟨x, hsdiff⟩ := Finset.card_eq_one.mp hsdiff_card
  have hx : x ∈ C \ B := hsdiff ▸ Finset.mem_singleton_self x
  obtain ⟨hodd, h5⟩ := odd_and_five_le_card_basisSupport_of_isCap hC hB hx
  have hxsp : x ∈ affineSpan (ZMod 2) (B : Set (AG2 n)) :=
    hspan ▸ mem_affineSpan (ZMod 2) (Finset.mem_sdiff.mp hx).1
  have hle : (basisSupport B x).card ≤ m + 1 :=
    hBcard ▸ Finset.card_le_card (basisSupport_subset hind hxsp)
  have hCeq : C = insert x B := by
    rw [← Finset.union_sdiff_of_subset hBC, hsdiff, Finset.union_comm, Finset.singleton_union]
  have hfit := fitsTemplate_singleSupportTemplate hB hBcard hsdiff rfl hle
  have htype : HasBasisType B C [(basisSupport B x).card] := by
    refine hasBasisType_iff.mpr ⟨[], ?_⟩
    exact hasBasisExtendedType_of_fitsTemplate hfit [(basisSupport B x).card] []
      (by simp [List.ofFn_succ, card_singleSupportTemplate]) (List.pairwise_singleton _ _)
      (by rw [(by decide : List.finRange 1 = [0])]; rfl)
  exact ⟨B, x, hB, (Finset.mem_sdiff.mp hx).2, hCeq, hodd, h5, hle, htype⟩

private theorem unpack_hasBasisType_singleton {n r : ℕ} {B S : Finset (AG2 n)}
    (htype : HasBasisType B S [r]) :
    IsSetBasis B S ∧ ∃ x₀ : AG2 n, S \ B = {x₀} ∧ (basisSupport B x₀).card = r := by
  obtain ⟨_, x, hot⟩ := hasBasisType_iff.mp htype
  obtain ⟨hB, hsizes, _, _⟩ := hasOrderedExtendedType_iff.mp hot
  let x1 : Fin 1 ≃ ↑(S \ B) := x
  refine ⟨hB, (x1 0 : AG2 n), ?_, by simpa [List.ofFn_succ, x1] using hsizes.symm⟩
  ext z; simp only [Finset.mem_singleton]
  refine ⟨fun hz ↦ ?_, fun h ↦ h ▸ (x1 0).2⟩
  have hj := congr_arg Subtype.val (x1.apply_symm_apply ⟨z, hz⟩)
  rw [Subsingleton.elim (x1.symm ⟨z, hz⟩) 0] at hj; exact hj.symm

/-- For any set `S` with set basis `B` and `HasBasisType B S [r]`, the active dependence set
`activeInDepRel S` has cardinality `r + 1`. -/
private theorem card_activeInDepRel_of_hasBasisType_singleton {n r : ℕ} {B S : Finset (AG2 n)}
    (htype : HasBasisType B S [r]) : (activeInDepRel S).card = r + 1 := by
  obtain ⟨hB, x₀, hsdiff, hrcard⟩ := unpack_hasBasisType_singleton htype
  obtain ⟨_, _, hind, hspan⟩ := isSetBasis_def B S ▸ hB
  have hx₀ : x₀ ∈ S \ B := hsdiff ▸ Finset.mem_singleton_self x₀
  have hxsp : x₀ ∈ affineSpan (ZMod 2) (B : Set (AG2 n)) :=
    hspan ▸ mem_affineSpan (ZMod 2) (Finset.mem_sdiff.mp hx₀).1
  have hsubB : basisSupport B x₀ ⊆ B := basisSupport_subset hind hxsp
  have hdisj : Disjoint (basisSupport B x₀) {x₀} :=
    Finset.disjoint_singleton_right.mpr fun hm ↦ (Finset.mem_sdiff.mp hx₀).2 (hsubB hm)
  rw [activeInDepRel_eq_biUnion_union hB, hsdiff, Finset.singleton_biUnion,
    Finset.card_union_of_disjoint hdisj, hrcard, Finset.card_singleton]

/-- Distinct singleton basis types `[r₁]` and `[r₂]` (`r₁ ≠ r₂`) yield non-affinely-equivalent
point sets. -/
theorem not_affinelyEquivalent_of_hasBasisType_singleton_ne {n r₁ r₂ : ℕ}
    {B₁ S₁ B₂ S₂ : Finset (AG2 n)} (h₁ : HasBasisType B₁ S₁ [r₁])
    (h₂ : HasBasisType B₂ S₂ [r₂]) (hne : r₁ ≠ r₂) : ¬AffinelyEquivalent S₁ S₂ := by
  intro heq
  have hc := card_activeInDepRel_eq_of_affinelyEquivalent heq
  rw [card_activeInDepRel_of_hasBasisType_singleton h₁,
    card_activeInDepRel_of_hasBasisType_singleton h₂] at hc
  omega

/-- Any two `m`-dimensional subsets of size `m + 2` possessing bases of type `[r]` are affinely
equivalent. -/
theorem affinelyEquivalent_of_hasBasisType_singleton {n m r : ℕ}
    {B₁ S₁ B₂ S₂ : Finset (AG2 n)} (hd₁ : HasAffineDim S₁ m) (hd₂ : HasAffineDim S₂ m)
    (h₁ : HasBasisType B₁ S₁ [r]) (h₂ : HasBasisType B₂ S₂ [r]) :
    AffinelyEquivalent S₁ S₂ := by
  have hr_of {B S : Finset (AG2 n)} (hd : HasAffineDim S m) (ht : HasBasisType B S [r]) :
      r ≤ m + 1 ∧ ∀ hr : r ≤ m + 1, FitsTemplate B S (singleSupportTemplate m r hr) := by
    obtain ⟨hB, x₀, hsdiff, hrcard⟩ := unpack_hasBasisType_singleton ht
    obtain ⟨_, _, hind, hspan⟩ := isSetBasis_def B S ▸ hB
    have hx₀ : x₀ ∈ S \ B := hsdiff ▸ Finset.mem_singleton_self x₀
    have hBcard : B.card = m + 1 := hB.card_eq_dim_add_one hd
    have hxsp : x₀ ∈ affineSpan (ZMod 2) (B : Set (AG2 n)) :=
      hspan ▸ mem_affineSpan (ZMod 2) (Finset.mem_sdiff.mp hx₀).1
    have hr : r ≤ m + 1 := hrcard ▸ hBcard ▸ Finset.card_le_card (basisSupport_subset hind hxsp)
    exact ⟨hr, fun hr' ↦ fitsTemplate_singleSupportTemplate hB hBcard hsdiff hrcard hr'⟩
  obtain ⟨hr, hfit₁⟩ := hr_of hd₁ h₁
  exact affinelyEquivalent_of_fitsTemplate (hfit₁ hr) ((hr_of hd₂ h₂).2 hr)

/-- For `m ≤ n` and any odd `r` with `5 ≤ r ≤ m + 1`, the `m`-dimensional `(m + 2)`-caps in `AG2 n`
possessing a basis of type `[r]` form a single affine equivalence class. -/
theorem natCard_quotient_caps_card_eq_dim_add_two_of_type {n m r : ℕ} (hmn : m ≤ n)
    (hodd : Odd r) (hr5 : 5 ≤ r) (hrm : r ≤ m + 1) :
    Nat.card (Quotient (capClassSetoid (fun C : Finset (AG2 n) ↦
      IsKCap C (m + 2) ∧ HasAffineDim C m ∧ ∃ B, HasBasisType B C [r]))) = 1 := by
  refine natCard_quotient_capClass_eq_one ?_ ?_
  · let T := singleSupportTemplate m r hrm
    have hT : IsCapTemplate T := isCapTemplate_singleSupportTemplate hrm hodd hr5
    obtain ⟨hinj, hodd5, _⟩ := (isCapTemplate_def T).mp hT
    have hfit := fitsTemplate_realizeTemplate (n := n) (b := m + 1) (by omega) (by omega)
      hinj (fun j ↦ (hodd5 j).1) (fun j ↦ le_trans (by decide : 3 ≤ 5) (hodd5 j).2)
    obtain ⟨_, hScard, hdim, _⟩ := fitsTemplate_props hfit
    rw [Nat.add_sub_cancel] at hdim
    have htype : HasBasisType (stdAffineBasis n (m + 1) (by omega) (by omega))
        (realizeTemplate n (by omega) (by omega) T) [r] := by
      refine hasBasisType_iff.mpr ⟨[], ?_⟩
      exact hasBasisExtendedType_of_fitsTemplate hfit [r] []
        (by simp [List.ofFn_succ, T, card_singleSupportTemplate]) (List.pairwise_singleton _ _)
        (by rw [(by decide : List.finRange 1 = [0])]; rfl)
    exact ⟨realizeTemplate n (by omega) (by omega) T,
      ⟨realizeTemplate_isCap (by omega) (by omega) hT, hScard⟩, hdim, ⟨_, htype⟩⟩
  · rintro C₁ C₂ ⟨_, hd₁, B₁, ht₁⟩ ⟨_, hd₂, B₂, ht₂⟩
    exact affinelyEquivalent_of_hasBasisType_singleton hd₁ hd₂ ht₁ ht₂

/-- Pairwise basis-support structure on a `7`-element basis `B` of a cap `C`: any two distinct
dependent elements `x₁ ≠ x₂` in `C \ B` have basis supports of size `5` intersecting in `3`
elements. -/
private theorem card_five_and_inter_three_of_card_basis_seven {n : ℕ} {B C : Finset (AG2 n)}
    (hC : IsCap C) (hB : IsSetBasis B C) (hB7 : B.card = 7)
    {x₁ x₂ : AG2 n} (hx₁ : x₁ ∈ C \ B) (hx₂ : x₂ ∈ C \ B) (hne : x₁ ≠ x₂) :
    (basisSupport B x₁).card = 5 ∧ (basisSupport B x₂).card = 5 ∧
      (basisSupport B x₁ ∩ basisSupport B x₂).card = 3 := by
  obtain ⟨_, _, hind, hspan⟩ := isSetBasis_def B C ▸ hB
  have support_five {u v : AG2 n} (hu : u ∈ C \ B) (hv : v ∈ C \ B) (huv : u ≠ v) :
      (basisSupport B u).card = 5 := by
    obtain ⟨hoddu, h5u⟩ := odd_and_five_le_card_basisSupport_of_isCap hC hB hu
    obtain ⟨hoddv, h5v⟩ := odd_and_five_le_card_basisSupport_of_isCap hC hB hv
    have hsubu : basisSupport B u ⊆ B :=
      basisSupport_subset hind (hspan ▸ mem_affineSpan _ (Finset.mem_sdiff.mp hu).1)
    have hsubv : basisSupport B v ⊆ B :=
      basisSupport_subset hind (hspan ▸ mem_affineSpan _ (Finset.mem_sdiff.mp hv).1)
    have hleu : (basisSupport B u).card ≤ 7 := hB7 ▸ Finset.card_le_card hsubu
    have hlev : (basisSupport B v).card ≤ 7 := hB7 ▸ Finset.card_le_card hsubv
    rcases hoddu with ⟨ku, hku⟩
    have hu57 : (basisSupport B u).card = 5 ∨ (basisSupport B u).card = 7 := by omega
    rcases hu57 with hu5 | hu7; · exact hu5
    have heqB : basisSupport B u = B := Finset.eq_of_subset_of_card_le hsubu (by omega)
    rcases hoddv with ⟨kv, hkv⟩
    have hv57 : (basisSupport B v).card = 5 ∨ (basisSupport B v).card = 7 := by omega
    rcases hv57 with hv5 | hv7
    · have hinter : basisSupport B u ∩ basisSupport B v = basisSupport B v := by
        rw [heqB, Finset.inter_eq_right.mpr hsubv]
      have hsym := card_symmDiff_two (basisSupport B u) (basisSupport B v)
      rw [hinter, hu7, hv5] at hsym
      exact absurd (by omega : (basisSupport B u ∆ basisSupport B v).card = 2)
        (card_symmDiff_basisSupport_ne_two hC hB hu hv huv)
    · have heqBv : basisSupport B v = B := Finset.eq_of_subset_of_card_le hsubv (by omega)
      exact absurd (basisSupport_injOn_sdiff hB hu hv (heqB.trans heqBv.symm)) huv
  have h1 : (basisSupport B x₁).card = 5 := support_five hx₁ hx₂ hne
  have h2 : (basisSupport B x₂).card = 5 := support_five hx₂ hx₁ hne.symm
  have hsub₁ : basisSupport B x₁ ⊆ B :=
    basisSupport_subset hind (hspan ▸ mem_affineSpan _ (Finset.mem_sdiff.mp hx₁).1)
  have hsub₂ : basisSupport B x₂ ⊆ B :=
    basisSupport_subset hind (hspan ▸ mem_affineSpan _ (Finset.mem_sdiff.mp hx₂).1)
  have hu_le : (basisSupport B x₁ ∪ basisSupport B x₂).card ≤ 7 :=
    hB7 ▸ Finset.card_le_card (Finset.union_subset hsub₁ hsub₂)
  have hie := card_union_two_add_inter (basisSupport B x₁) (basisSupport B x₂)
  have hi_le : (basisSupport B x₁ ∩ basisSupport B x₂).card ≤ 5 :=
    h1 ▸ Finset.card_le_card Finset.inter_subset_left
  have hi_ne5 : (basisSupport B x₁ ∩ basisSupport B x₂).card ≠ 5 := fun hi5 ↦ by
    have heq1 : basisSupport B x₁ ∩ basisSupport B x₂ = basisSupport B x₁ :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have heq2 : basisSupport B x₁ ∩ basisSupport B x₂ = basisSupport B x₂ :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact hne (basisSupport_injOn_sdiff hB hx₁ hx₂ (heq1.symm.trans heq2))
  have hi_ne4 : (basisSupport B x₁ ∩ basisSupport B x₂).card ≠ 4 := fun hi4 ↦ by
    have hsym := card_symmDiff_two (basisSupport B x₁) (basisSupport B x₂)
    exact card_symmDiff_basisSupport_ne_two hC hB hx₁ hx₂ hne (by omega)
  exact ⟨h1, h2, by omega⟩

/-- Every cap `C` in `AG2 n` with `affineDim C ≤ 6` has cardinality at most `9`. -/
theorem card_le_nine_of_isCap_of_affineDim_le_six {n : ℕ} {C : Finset (AG2 n)}
    (hC : IsCap C) (hdim : affineDim C ≤ 6) : C.card ≤ 9 := by
  by_cases hne : C.Nonempty
  · obtain ⟨B, hB⟩ := exists_isSetBasis hne
    obtain ⟨hBC, _, hind, hspan⟩ := isSetBasis_def B C ▸ hB
    have hBcard : B.card = affineDim C + 1 := hB.card_eq_affineDim_add_one
    have hCsplit : (C \ B).card + B.card = C.card := Finset.card_sdiff_add_card_eq_card hBC
    by_cases hD0 : (C \ B).card = 0
    · omega
    · obtain ⟨x₀, hx₀⟩ := (Finset.card_pos (s := C \ B)).mp (by omega)
      obtain ⟨_, h5₀⟩ := odd_and_five_le_card_basisSupport_of_isCap hC hB hx₀
      have h5B : 5 ≤ B.card := h5₀.trans (Finset.card_le_card
        (basisSupport_subset hind (hspan ▸ mem_affineSpan _ (Finset.mem_sdiff.mp hx₀).1)))
      have hBcases : B.card = 5 ∨ B.card = 6 ∨ B.card = 7 := by omega
      rcases hBcases with hB5 | hB6 | hB7
      · have hD1 : (C \ B).card ≤ 1 := Finset.card_le_one.mpr fun u hu v hv ↦ by
          have eqB {w : AG2 n} (hw : w ∈ C \ B) : basisSupport B w = B :=
            Finset.eq_of_subset_of_card_le
              (basisSupport_subset hind (hspan ▸ mem_affineSpan _ (Finset.mem_sdiff.mp hw).1))
              (hB5 ▸ (odd_and_five_le_card_basisSupport_of_isCap hC hB hw).2)
          exact basisSupport_injOn_sdiff hB hu hv ((eqB hu).trans (eqB hv).symm)
        omega
      · have hD1 : (C \ B).card ≤ 1 := Finset.card_le_one.mpr fun u hu v hv ↦ by
          by_contra huv
          obtain ⟨⟨ku, hku⟩, h5u⟩ := odd_and_five_le_card_basisSupport_of_isCap hC hB hu
          obtain ⟨⟨kv, hkv⟩, h5v⟩ := odd_and_five_le_card_basisSupport_of_isCap hC hB hv
          have hsubu :=
            basisSupport_subset hind (hspan ▸ mem_affineSpan _ (Finset.mem_sdiff.mp hu).1)
          have hsubv :=
            basisSupport_subset hind (hspan ▸ mem_affineSpan _ (Finset.mem_sdiff.mp hv).1)
          have hleu := Finset.card_le_card hsubu
          have hlev := Finset.card_le_card hsubv
          have hu5 : (basisSupport B u).card = 5 := by omega
          have hv5 : (basisSupport B v).card = 5 := by omega
          have hu_le : (basisSupport B u ∪ basisSupport B v).card ≤ 6 :=
            hB6 ▸ Finset.card_le_card (Finset.union_subset hsubu hsubv)
          have hie := card_union_two_add_inter (basisSupport B u) (basisSupport B v)
          have hi_le : (basisSupport B u ∩ basisSupport B v).card ≤ 5 :=
            hu5 ▸ Finset.card_le_card Finset.inter_subset_left
          have hi_ne5 : (basisSupport B u ∩ basisSupport B v).card ≠ 5 := fun hi5 ↦
            huv (basisSupport_injOn_sdiff hB hu hv
              ((Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)).symm.trans
                (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega))))
          have hsym := card_symmDiff_two (basisSupport B u) (basisSupport B v)
          exact card_symmDiff_basisSupport_ne_two hC hB hu hv huv (by omega)
        omega
      · by_contra hgt
        have hD3 : 3 ≤ (C \ B).card := by omega
        obtain ⟨D₃, hD₃sub, hD₃card⟩ := Finset.exists_subset_card_eq hD3
        obtain ⟨x₁, x₂, x₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hD₃card
        have hx₁ : x₁ ∈ C \ B := hD₃sub (by simp)
        have hx₂ : x₂ ∈ C \ B := hD₃sub (by simp)
        have hx₃ : x₃ ∈ C \ B := hD₃sub (by simp)
        obtain ⟨hc1, hc2, hi12⟩ :=
          card_five_and_inter_three_of_card_basis_seven hC hB hB7 hx₁ hx₂ h12
        obtain ⟨_, hc3, hi13⟩ :=
          card_five_and_inter_three_of_card_basis_seven hC hB hB7 hx₁ hx₃ h13
        obtain ⟨_, _, hi23⟩ :=
          card_five_and_inter_three_of_card_basis_seven hC hB hB7 hx₂ hx₃ h23
        have hsub₁ :=
          basisSupport_subset hind (hspan ▸ mem_affineSpan _ (Finset.mem_sdiff.mp hx₁).1)
        have hsub₂ :=
          basisSupport_subset hind (hspan ▸ mem_affineSpan _ (Finset.mem_sdiff.mp hx₂).1)
        have hsub₃ :=
          basisSupport_subset hind (hspan ▸ mem_affineSpan _ (Finset.mem_sdiff.mp hx₃).1)
        have hu12 : (basisSupport B x₁ ∪ basisSupport B x₂).card = 7 := by
          have := card_union_two_add_inter (basisSupport B x₁) (basisSupport B x₂); omega
        have hu123 : (basisSupport B x₁ ∪ basisSupport B x₂ ∪ basisSupport B x₃).card = 7 :=
          le_antisymm (hB7 ▸ Finset.card_le_card
              (Finset.union_subset (Finset.union_subset hsub₁ hsub₂) hsub₃))
            (hu12 ▸ Finset.card_le_card Finset.subset_union_left)
        have hie3 := card_union_three (basisSupport B x₁) (basisSupport B x₂) (basisSupport B x₃)
        have hsym3 := card_symmDiff_three (basisSupport B x₁) (basisSupport B x₂)
          (basisSupport B x₃)
        exact card_symmDiff_three_basisSupport_ne_one hC hB hx₁ hx₂ hx₃ h12 h13 h23 (by omega)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

/-- Every `6`-dimensional cap `C` in `AG2 n` satisfies `7 ≤ C.card ≤ 9`. -/
theorem seven_le_and_card_le_nine_of_dim6_cap {n : ℕ} {C : Finset (AG2 n)}
    (hC : IsCap C) (hdim : HasAffineDim C 6) : 7 ≤ C.card ∧ C.card ≤ 9 :=
  ⟨hdim.card_ge_add_one,
    card_le_nine_of_isCap_of_affineDim_le_six hC (hasAffineDim_iff.mp hdim).2.le⟩

/-- For any set basis `B` of a `6`-dimensional cap `C`, the dependent set `C \ B` has at most `2`
elements. -/
theorem card_sdiff_le_two_of_dim6_cap {n : ℕ} {B C : Finset (AG2 n)}
    (hC : IsCap C) (hdim : HasAffineDim C 6) (hB : IsSetBasis B C) : (C \ B).card ≤ 2 := by
  have hBcard : B.card = 7 := hB.card_eq_dim_add_one hdim
  have hC9 : C.card ≤ 9 := (seven_le_and_card_le_nine_of_dim6_cap hC hdim).2
  have hs := Finset.card_sdiff_add_card_eq_card (isSetBasis_def B C ▸ hB).1
  omega

/-- For `6 ≤ n`, the `6`-dimensional `7`-caps in `AG2 n` form `1` affine equivalence class. -/
theorem natCard_quotient_dim6_7caps {n : ℕ} (hn : 6 ≤ n) :
    Nat.card (Quotient (capClassSetoid
      (fun C : Finset (AG2 n) ↦ IsKCap C 7 ∧ HasAffineDim C 6))) = 1 :=
  natCard_quotient_caps_card_eq_dim_add_one hn

/-- In `AG2 6`, the `6`-dimensional `7`-caps form `1` affine equivalence class. -/
theorem natCard_quotient_dim6_7caps_ag2_6 :
    Nat.card (Quotient (capClassSetoid
      (fun C : Finset (AG2 6) ↦ IsKCap C 7 ∧ HasAffineDim C 6))) = 1 :=
  natCard_quotient_dim6_7caps le_rfl

/-- For `6 ≤ n`, the `6`-dimensional `8`-caps in `AG2 n` form `2` affine equivalence classes
(corresponding to basis types `[5]` and `[7]`). -/
theorem natCard_quotient_dim6_8caps {n : ℕ} (hn : 6 ≤ n) :
    Nat.card (Quotient (capClassSetoid
      (fun C : Finset (AG2 n) ↦ IsKCap C 8 ∧ HasAffineDim C 6))) = 2 := by
  let T₅ := singleSupportTemplate 6 5 (by decide)
  let T₇ := singleSupportTemplate 6 7 (by decide)
  have hT₅ : IsCapTemplate T₅ :=
    isCapTemplate_singleSupportTemplate (by decide) ⟨2, rfl⟩ (by decide)
  have hT₇ : IsCapTemplate T₇ :=
    isCapTemplate_singleSupportTemplate (by decide) ⟨3, rfl⟩ (by decide)
  let B₀ := stdAffineBasis n 7 (by omega) (by omega)
  let C₁ := realizeTemplate n (b := 7) (by omega) (by omega) T₅
  let C₂ := realizeTemplate n (b := 7) (by omega) (by omega) T₇
  have hfit₁ := fitsTemplate_realizeTemplate (n := n) (b := 7) (by omega) (by omega)
    (T := T₅) (fun i j _ ↦ Subsingleton.elim i j)
    (fun _ ↦ ⟨2, by simp [T₅, card_singleSupportTemplate]⟩)
    (fun _ ↦ by simp [T₅, card_singleSupportTemplate])
  have hfit₂ := fitsTemplate_realizeTemplate (n := n) (b := 7) (by omega) (by omega)
    (T := T₇) (fun i j _ ↦ Subsingleton.elim i j)
    (fun _ ↦ ⟨3, by simp [T₇, card_singleSupportTemplate]⟩)
    (fun _ ↦ by simp [T₇, card_singleSupportTemplate])
  obtain ⟨_, hc₁, hd₁, _⟩ := fitsTemplate_props hfit₁
  obtain ⟨_, hc₂, hd₂, _⟩ := fitsTemplate_props hfit₂
  have ht₁ : HasBasisType B₀ C₁ [5] := hasBasisType_iff.mpr ⟨[],
    hasBasisExtendedType_of_fitsTemplate hfit₁ [5] []
      (by simp [List.ofFn_succ, T₅, card_singleSupportTemplate]) (List.pairwise_singleton _ _)
      (by rw [(by decide : List.finRange 1 = [0])]; rfl)⟩
  have ht₂ : HasBasisType B₀ C₂ [7] := hasBasisType_iff.mpr ⟨[],
    hasBasisExtendedType_of_fitsTemplate hfit₂ [7] []
      (by simp [List.ofFn_succ, T₇, card_singleSupportTemplate]) (List.pairwise_singleton _ _)
      (by rw [(by decide : List.finRange 1 = [0])]; rfl)⟩
  refine natCard_quotient_capClass_eq_two
    ⟨⟨realizeTemplate_isCap (by omega) (by omega) hT₅, hc₁⟩, hd₁⟩
    ⟨⟨realizeTemplate_isCap (by omega) (by omega) hT₇, hc₂⟩, hd₂⟩
    (not_affinelyEquivalent_of_hasBasisType_singleton_ne ht₁ ht₂ (by decide)) ?_
  rintro C ⟨⟨hC, hcard⟩, hdim⟩
  obtain ⟨B, x, _, _, _, ⟨k, hk⟩, h5, hle, htype⟩ :=
    exists_basis_and_odd_five_le_of_card_eq_dim_add_two hC hdim hcard
  have h57 : (basisSupport B x).card = 5 ∨ (basisSupport B x).card = 7 := by omega
  rcases h57 with hr5 | hr7
  · exact Or.inl (affinelyEquivalent_of_hasBasisType_singleton hdim hd₁ (hr5 ▸ htype) ht₁)
  · exact Or.inr (affinelyEquivalent_of_hasBasisType_singleton hdim hd₂ (hr7 ▸ htype) ht₂)

/-- In `AG2 6`, the `6`-dimensional `8`-caps form `2` affine equivalence classes. -/
theorem natCard_quotient_dim6_8caps_ag2_6 :
    Nat.card (Quotient (capClassSetoid
      (fun C : Finset (AG2 6) ↦ IsKCap C 8 ∧ HasAffineDim C 6))) = 2 :=
  natCard_quotient_dim6_8caps le_rfl

/-- Every `6`-dimensional `9`-cap `C` fits `template9_dim6_553` with respect to any set basis. -/
private theorem fitsTemplate_template9_dim6_553_of_dim6_9cap {n : ℕ} {B C : Finset (AG2 n)}
    (hC : IsCap C) (hdim : HasAffineDim C 6) (hcard : C.card = 9) (hB : IsSetBasis B C) :
    FitsTemplate B C template9_dim6_553 := by
  obtain ⟨hBC, _, hind, hspan⟩ := isSetBasis_def B C ▸ hB
  have hB7 : B.card = 7 := hB.card_eq_dim_add_one hdim
  have hD2 : (C \ B).card = 2 := by
    have := Finset.card_sdiff_add_card_eq_card hBC; omega
  let x : Fin 2 ≃ ↑(C \ B) := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hD2])).symm
  let F : Fin 2 → Finset (AG2 n) := fun j ↦ basisSupport B (x j : AG2 n)
  have hFB : ∀ j, F j ⊆ B := fun j ↦
    basisSupport_subset hind (hspan ▸ mem_affineSpan _ (Finset.mem_sdiff.mp (x j).2).1)
  have hne01 : (x 0 : AG2 n) ≠ (x 1 : AG2 n) := fun h ↦
    (by decide : (0 : Fin 2) ≠ 1) (x.injective (Subtype.ext h))
  obtain ⟨h0, h1, h01⟩ :=
    card_five_and_inter_three_of_card_basis_seven hC hB hB7 (x 0).2 (x 1).2 hne01
  obtain ⟨a, ha⟩ := match_template9_dim6_553 hFB hB7 h0 h1 h01
  exact fitsTemplate_iff.mpr ⟨hB, a, x, ha⟩

/-- For `6 ≤ n`, the `6`-dimensional `9`-caps in `AG2 n` form `1` affine equivalence class. -/
theorem natCard_quotient_dim6_9caps {n : ℕ} (hn : 6 ≤ n) :
    Nat.card (Quotient (capClassSetoid
      (fun C : Finset (AG2 n) ↦ IsKCap C 9 ∧ HasAffineDim C 6))) = 1 := by
  have hT := isCapTemplate_template9_dim6_553
  obtain ⟨hinj, hodd5, _⟩ := (isCapTemplate_def template9_dim6_553).mp hT
  have hfit₀ := fitsTemplate_realizeTemplate (n := n) (b := 7) (by omega) (by omega)
    hinj (fun j ↦ (hodd5 j).1) (fun j ↦ le_trans (by decide : 3 ≤ 5) (hodd5 j).2)
  obtain ⟨_, hc₀, hd₀, _⟩ := fitsTemplate_props hfit₀
  refine natCard_quotient_capClass_eq_one
    ⟨realizeTemplate n (by omega) (by omega) template9_dim6_553,
      ⟨realizeTemplate_isCap (by omega) (by omega) hT, hc₀⟩, hd₀⟩ ?_
  rintro C₁ C₂ ⟨⟨hC₁, hc₁⟩, hd₁⟩ ⟨⟨hC₂, hc₂⟩, hd₂⟩
  obtain ⟨B₁, hB₁⟩ := exists_isSetBasis (hasAffineDim_iff.mp hd₁).1
  obtain ⟨B₂, hB₂⟩ := exists_isSetBasis (hasAffineDim_iff.mp hd₂).1
  exact affinelyEquivalent_of_fitsTemplate
    (fitsTemplate_template9_dim6_553_of_dim6_9cap hC₁ hd₁ hc₁ hB₁)
    (fitsTemplate_template9_dim6_553_of_dim6_9cap hC₂ hd₂ hc₂ hB₂)

/-- In `AG2 6`, the `6`-dimensional `9`-caps form `1` affine equivalence class. -/
theorem natCard_quotient_dim6_9caps_ag2_6 :
    Nat.card (Quotient (capClassSetoid
      (fun C : Finset (AG2 6) ↦ IsKCap C 9 ∧ HasAffineDim C 6))) = 1 :=
  natCard_quotient_dim6_9caps le_rfl

/-- Every cap `C` in `AG2 n` of cardinality `10 ≤ C.card` has affine dimension at least `7`. -/
theorem seven_le_affineDim_of_isCap_of_ten_le_card {n : ℕ} {C : Finset (AG2 n)}
    (hC : IsCap C) (hcard : 10 ≤ C.card) : 7 ≤ affineDim C := by
  by_contra hlt
  have h9 := card_le_nine_of_isCap_of_affineDim_le_six hC (by omega)
  omega

/-- Every `10`-cap in `AG2 n` has affine dimension at least `7`. -/
theorem seven_le_affineDim_of_ten_cap {n : ℕ} {C : Finset (AG2 n)}
    (hC : IsKCap C 10) : 7 ≤ affineDim C :=
  seven_le_affineDim_of_isCap_of_ten_le_card hC.1 (by have := hC.2; omega)

/-- Every cap in `AG2 7` of cardinality at least `10` spans `AG2 7` (has affine dimension `7`). -/
theorem hasAffineDim_seven_of_isCap_ag2_7 {C : Finset (AG2 7)}
    (hC : IsCap C) (hcard : 10 ≤ C.card) : HasAffineDim C 7 :=
  hasAffineDim_iff.mpr ⟨(Finset.card_pos (s := C)).mp (by omega),
    le_antisymm (affineDim_le_ambient C) (seven_le_affineDim_of_isCap_of_ten_le_card hC hcard)⟩

/-! ### General properties of $7$-dimensional caps -/

/-- Every dependent element `x ∈ C \ B` of a `7$-dimensional cap `C` with set basis `B` has basis
support of cardinality `5` or `7`. -/
theorem card_basisSupport_eq_five_or_seven_of_dim7_cap {n : ℕ} {B C : Finset (AG2 n)}
    (hC : IsCap C) (hdim : HasAffineDim C 7) (hB : IsSetBasis B C)
    {x : AG2 n} (hx : x ∈ C \ B) :
    (basisSupport B x).card = 5 ∨ (basisSupport B x).card = 7 := by
  obtain ⟨_, _, hind, hspan⟩ := isSetBasis_def B C ▸ hB
  obtain ⟨⟨k, hk⟩, h5⟩ := odd_and_five_le_card_basisSupport_of_isCap hC hB hx
  have hB8 : B.card = 8 := hB.card_eq_dim_add_one hdim
  have hle : (basisSupport B x).card ≤ 8 := hB8 ▸ Finset.card_le_card
    (basisSupport_subset hind (hspan ▸ mem_affineSpan _ (Finset.mem_sdiff.mp hx).1))
  omega

/-- At most one dependent element in `C \ B` of a `7`-dimensional cap `C` can have basis support of
cardinality `7`. -/
theorem eq_of_card_basisSupport_eq_seven {n : ℕ} {B C : Finset (AG2 n)}
    (hC : IsCap C) (hdim : HasAffineDim C 7) (hB : IsSetBasis B C)
    {x y : AG2 n} (hx : x ∈ C \ B) (hy : y ∈ C \ B)
    (hx7 : (basisSupport B x).card = 7) (hy7 : (basisSupport B y).card = 7) : x = y := by
  by_contra hne
  obtain ⟨_, _, hind, hspan⟩ := isSetBasis_def B C ▸ hB
  have hB8 : B.card = 8 := hB.card_eq_dim_add_one hdim
  have hsubx := basisSupport_subset hind (hspan ▸ mem_affineSpan _ (Finset.mem_sdiff.mp hx).1)
  have hsuby := basisSupport_subset hind (hspan ▸ mem_affineSpan _ (Finset.mem_sdiff.mp hy).1)
  have hu_le : (basisSupport B x ∪ basisSupport B y).card ≤ 8 :=
    hB8 ▸ Finset.card_le_card (Finset.union_subset hsubx hsuby)
  have hie := card_union_two_add_inter (basisSupport B x) (basisSupport B y)
  have hi_le : (basisSupport B x ∩ basisSupport B y).card ≤ 7 :=
    hx7 ▸ Finset.card_le_card Finset.inter_subset_left
  have hi_ne7 : (basisSupport B x ∩ basisSupport B y).card ≠ 7 := fun hi7 ↦
    hne (basisSupport_injOn_sdiff hB hx hy
      ((Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)).symm.trans
        (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega))))
  have hsym := card_symmDiff_two (basisSupport B x) (basisSupport B y)
  exact card_symmDiff_basisSupport_ne_two hC hB hx hy hne (by omega)

/-- Two distinct dependent elements of a `7`-dimensional cap `C` whose basis supports each have
cardinality `5` share either `2` or `3` basis elements. -/
theorem card_inter_basisSupport_eq_two_or_three {n : ℕ} {B C : Finset (AG2 n)}
    (hC : IsCap C) (hdim : HasAffineDim C 7) (hB : IsSetBasis B C)
    {x₁ x₂ : AG2 n} (hx₁ : x₁ ∈ C \ B) (hx₂ : x₂ ∈ C \ B) (hne : x₁ ≠ x₂)
    (h1 : (basisSupport B x₁).card = 5) (h2 : (basisSupport B x₂).card = 5) :
    (basisSupport B x₁ ∩ basisSupport B x₂).card = 2 ∨
      (basisSupport B x₁ ∩ basisSupport B x₂).card = 3 := by
  obtain ⟨_, _, hind, hspan⟩ := isSetBasis_def B C ▸ hB
  have hB8 : B.card = 8 := hB.card_eq_dim_add_one hdim
  have hsub₁ := basisSupport_subset hind (hspan ▸ mem_affineSpan _ (Finset.mem_sdiff.mp hx₁).1)
  have hsub₂ := basisSupport_subset hind (hspan ▸ mem_affineSpan _ (Finset.mem_sdiff.mp hx₂).1)
  have hu_le : (basisSupport B x₁ ∪ basisSupport B x₂).card ≤ 8 :=
    hB8 ▸ Finset.card_le_card (Finset.union_subset hsub₁ hsub₂)
  have hie := card_union_two_add_inter (basisSupport B x₁) (basisSupport B x₂)
  have hi_le : (basisSupport B x₁ ∩ basisSupport B x₂).card ≤ 5 :=
    h1 ▸ Finset.card_le_card Finset.inter_subset_left
  have hi_ne5 : (basisSupport B x₁ ∩ basisSupport B x₂).card ≠ 5 := fun hi5 ↦
    hne (basisSupport_injOn_sdiff hB hx₁ hx₂
      ((Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)).symm.trans
        (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega))))
  have hi_ne4 : (basisSupport B x₁ ∩ basisSupport B x₂).card ≠ 4 := fun hi4 ↦ by
    have hsym := card_symmDiff_two (basisSupport B x₁) (basisSupport B x₂)
    exact card_symmDiff_basisSupport_ne_two hC hB hx₁ hx₂ hne (by omega)
  omega

/-- No cap can contain a `7`-element subset `B' ⊆ B` of an affinely independent set `B` together
with `3` disjoint points each expressible as an odd sum of elements of `B'`. -/
private theorem not_isCap_union_of_card_seven_three_odd_sums {n : ℕ} {B B' D' : Finset (AG2 n)}
    (hcap : IsCap (B' ∪ D')) (hB'B : B' ⊆ B) (hdisj : Disjoint B' D')
    (hB'7 : B'.card = 7) (hD'3 : D'.card = 3)
    (hind : AffineIndependent (ZMod 2) ((↑) : B → AG2 n))
    (hodd_sum : ∀ z ∈ D', ∃ T ⊆ B', Odd T.card ∧ ∑ b ∈ T, b = z) : False := by
  let emb : B' ↪ B := ⟨fun x ↦ ⟨x.1, hB'B x.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  have hind' : AffineIndependent (ZMod 2) ((↑) : B' → AG2 n) := hind.comp_embedding emb
  have hB'span : affineSpan (ZMod 2) (B' : Set (AG2 n)) =
      affineSpan (ZMod 2) ((B' ∪ D' : Finset (AG2 n)) : Set (AG2 n)) := by
    refine le_antisymm (affineSpan_mono (ZMod 2) (Finset.coe_subset.mpr Finset.subset_union_left))
      (affineSpan_le.mpr fun z hz ↦ ?_)
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hz) with hzB | hzD
    · exact mem_affineSpan (ZMod 2) hzB
    · exact mem_affineSpan_finset_iff_odd_finset_sum.mpr (hodd_sum z hzD)
  have hB'basis : IsSetBasis B' (B' ∪ D') := (isSetBasis_def B' (B' ∪ D')).mpr
    ⟨Finset.subset_union_left, (Finset.card_pos (s := B')).mp (by omega), hind', hB'span⟩
  have hdim : affineDim (B' ∪ D') = 6 := by have := hB'basis.card_eq_affineDim_add_one; omega
  have hcard : (B' ∪ D').card = 10 := by rw [Finset.card_union_of_disjoint hdisj, hB'7, hD'3]
  have h7 := seven_le_affineDim_of_isCap_of_ten_le_card hcap (by omega)
  omega

/-- For any three pairwise distinct dependent elements `x₁, x₂, x₃ ∈ C \ B` of a `7`-dimensional
cap `C`, the union of their basis supports equals the entire `8`-element basis `B`. -/
theorem union_three_basisSupport_eq_basis {n : ℕ} {B C : Finset (AG2 n)}
    (hC : IsCap C) (hdim : HasAffineDim C 7) (hB : IsSetBasis B C)
    {x₁ x₂ x₃ : AG2 n} (hx₁ : x₁ ∈ C \ B) (hx₂ : x₂ ∈ C \ B) (hx₃ : x₃ ∈ C \ B)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) :
    basisSupport B x₁ ∪ basisSupport B x₂ ∪ basisSupport B x₃ = B := by
  obtain ⟨hBC, _, hind, hspan⟩ := (isSetBasis_def B C).mp hB
  have hB8 : B.card = 8 := hB.card_eq_dim_add_one hdim
  have sp {w : AG2 n} (hw : w ∈ C \ B) :
      basisSupport B w ⊆ B ∧ Odd (basisSupport B w).card ∧ ∑ b ∈ basisSupport B w, b = w := by
    have hsp : w ∈ affineSpan (ZMod 2) (B : Set (AG2 n)) := by
      rw [hspan]; exact mem_affineSpan (ZMod 2) (Finset.mem_sdiff.mp hw).1
    exact ⟨basisSupport_subset hind hsp, odd_card_basisSupport hind hsp, sum_basisSupport hind hsp⟩
  obtain ⟨h1B, ho1, hs1⟩ := sp hx₁
  obtain ⟨h2B, ho2, hs2⟩ := sp hx₂
  obtain ⟨h3B, ho3, hs3⟩ := sp hx₃
  refine Finset.Subset.antisymm (Finset.union_subset (Finset.union_subset h1B h2B) h3B)
    fun a haB ↦ ?_
  by_contra haU
  have hexB' : ∃ B' : Finset (AG2 n), B' ⊆ B ∧ B'.card = 7 ∧
      basisSupport B x₁ ⊆ B' ∧ basisSupport B x₂ ⊆ B' ∧ basisSupport B x₃ ⊆ B' := by
    refine ⟨B.erase a, Finset.erase_subset a B, ?_, ?_, ?_, ?_⟩
    · have := Finset.card_erase_add_one haB; omega
    · exact fun z hz ↦ Finset.mem_erase.mpr ⟨fun hza ↦ haU
        (Finset.mem_union_left _ (Finset.mem_union_left _ (hza ▸ hz))), h1B hz⟩
    · exact fun z hz ↦ Finset.mem_erase.mpr ⟨fun hza ↦ haU
        (Finset.mem_union_left _ (Finset.mem_union_right _ (hza ▸ hz))), h2B hz⟩
    · exact fun z hz ↦ Finset.mem_erase.mpr ⟨fun hza ↦ haU
        (Finset.mem_union_right _ (hza ▸ hz)), h3B hz⟩
  obtain ⟨B', hB'B, hB'7, hs1', hs2', hs3'⟩ := hexB'
  have hD'sub : ({x₁, x₂, x₃} : Finset (AG2 n)) ⊆ C \ B := fun z hz ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  refine not_isCap_union_of_card_seven_three_odd_sums
    (hC.mono (Finset.union_subset (hB'B.trans hBC) (hD'sub.trans Finset.sdiff_subset)))
    hB'B
    (Finset.disjoint_left.mpr fun z hzB' hzD' ↦ (Finset.mem_sdiff.mp (hD'sub hzD')).2 (hB'B hzB'))
    hB'7 (Finset.card_eq_three.mpr ⟨x₁, x₂, x₃, h12, h13, h23, rfl⟩) hind
    fun z hzD ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hzD
  rcases hzD with rfl | rfl | rfl
  · exact ⟨basisSupport B z, hs1', ho1, hs1⟩
  · exact ⟨basisSupport B z, hs2', ho2, hs2⟩
  · exact ⟨basisSupport B z, hs3', ho3, hs3⟩

/-- For any three pairwise distinct dependent elements `x₁, x₂, x₃ ∈ C \ B` of a `7`-dimensional
cap `C`, the union of their basis supports has cardinality `8`. -/
theorem card_union_three_basisSupport_eq_eight {n : ℕ} {B C : Finset (AG2 n)}
    (hC : IsCap C) (hdim : HasAffineDim C 7) (hB : IsSetBasis B C)
    {x₁ x₂ x₃ : AG2 n} (hx₁ : x₁ ∈ C \ B) (hx₂ : x₂ ∈ C \ B) (hx₃ : x₃ ∈ C \ B)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) :
    (basisSupport B x₁ ∪ basisSupport B x₂ ∪ basisSupport B x₃).card = 8 := by
  rw [union_three_basisSupport_eq_basis hC hdim hB hx₁ hx₂ hx₃ h12 h13 h23]
  exact hB.card_eq_dim_add_one hdim

/-- In a `7`-dimensional cap `C`, a dependent element with basis support of cardinality `7` and a
dependent element with basis support of cardinality `5` share `4` basis elements. -/
theorem card_inter_basisSupport_eq_four_of_seven_five {n : ℕ} {B C : Finset (AG2 n)}
    (hC : IsCap C) (hdim : HasAffineDim C 7) (hB : IsSetBasis B C)
    {x₁ x₂ : AG2 n} (hx₁ : x₁ ∈ C \ B) (hx₂ : x₂ ∈ C \ B)
    (h1 : (basisSupport B x₁).card = 7) (h2 : (basisSupport B x₂).card = 5) :
    (basisSupport B x₁ ∩ basisSupport B x₂).card = 4 := by
  have hne : x₁ ≠ x₂ := fun h ↦ by subst h; omega
  obtain ⟨_, _, hind, hspan⟩ := isSetBasis_def B C ▸ hB
  have hB8 : B.card = 8 := hB.card_eq_dim_add_one hdim
  have hsub₁ := basisSupport_subset hind (hspan ▸ mem_affineSpan _ (Finset.mem_sdiff.mp hx₁).1)
  have hsub₂ := basisSupport_subset hind (hspan ▸ mem_affineSpan _ (Finset.mem_sdiff.mp hx₂).1)
  have hu_le : (basisSupport B x₁ ∪ basisSupport B x₂).card ≤ 8 :=
    hB8 ▸ Finset.card_le_card (Finset.union_subset hsub₁ hsub₂)
  have hie := card_union_two_add_inter (basisSupport B x₁) (basisSupport B x₂)
  have hi_le : (basisSupport B x₁ ∩ basisSupport B x₂).card ≤ 5 :=
    h2 ▸ Finset.card_le_card Finset.inter_subset_right
  have hi_ne5 : (basisSupport B x₁ ∩ basisSupport B x₂).card ≠ 5 := fun hi5 ↦ by
    have hsym := card_symmDiff_two (basisSupport B x₁) (basisSupport B x₂)
    exact card_symmDiff_basisSupport_ne_two hC hB hx₁ hx₂ hne (by omega)
  omega

/-- Basis-type dichotomy for `7`-dimensional caps with nonempty dependent set: every set basis `B`
of `C` has either type `5-⋯-5` (`List.replicate (C \ B).card 5`) or type `7-5-⋯-5`
(`7 :: List.replicate ((C \ B).card - 1) 5`). -/
theorem hasBasisType_all_five_or_seven_five_of_dim7_cap {n : ℕ} {B C : Finset (AG2 n)}
    (hC : IsCap C) (hdim : HasAffineDim C 7) (hB : IsSetBasis B C) (hr : 1 ≤ (C \ B).card) :
    HasBasisType B C (List.replicate (C \ B).card 5) ∨
      HasBasisType B C (7 :: List.replicate ((C \ B).card - 1) 5) := by
  let r := (C \ B).card
  by_cases hex7 : ∃ x₀ ∈ C \ B, (basisSupport B x₀).card = 7
  · obtain ⟨x₀, hx₀, hx₀7⟩ := hex7
    refine Or.inr ?_
    let k := r - 1
    have hrk : r = k + 1 := by omega
    have herase_card : ((C \ B).erase x₀).card = k := by
      have := Finset.card_erase_add_one hx₀; omega
    let e_rest : Fin k ≃ ↑((C \ B).erase x₀) :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, herase_card])).symm
    let f : Fin (k + 1) → ↑(C \ B) :=
      Fin.cases ⟨x₀, hx₀⟩ fun j ↦ ⟨(e_rest j).1, Finset.erase_subset _ _ (e_rest j).2⟩
    have hfinj : Function.Injective f := by
      intro i₁ i₂ heq
      induction i₁ using Fin.cases with
      | zero =>
        induction i₂ using Fin.cases with
        | zero => rfl
        | succ j₂ =>
          have hval : x₀ = (e_rest j₂).1 := by simpa [f] using Subtype.ext_iff.mp heq
          exact absurd hval.symm (Finset.ne_of_mem_erase (e_rest j₂).2)
      | succ j₁ =>
        induction i₂ using Fin.cases with
        | zero =>
          have hval : (e_rest j₁).1 = x₀ := by simpa [f] using Subtype.ext_iff.mp heq
          exact absurd hval (Finset.ne_of_mem_erase (e_rest j₁).2)
        | succ j₂ =>
          have hval : (e_rest j₁).1 = (e_rest j₂).1 := by simpa [f] using Subtype.ext_iff.mp heq
          exact congr_arg Fin.succ (e_rest.injective (Subtype.ext hval))
    let e₀ : Fin (k + 1) ≃ ↑(C \ B) := Equiv.ofBijective f
      ((Fintype.bijective_iff_injective_and_card f).mpr
        ⟨hfinj, by rw [Fintype.card_fin, Fintype.card_coe, ← hrk]⟩)
    let sizes := 7 :: List.replicate k 5
    have hlen : sizes.length = k + 1 := by simp [sizes]
    let x : Fin sizes.length ≃ ↑(C \ B) := (finCongr hlen).trans e₀
    have hfive : ∀ j : Fin k, (basisSupport B (e_rest j : AG2 n)).card = 5 := fun j ↦ by
      have hjD : (e_rest j : AG2 n) ∈ C \ B := Finset.erase_subset _ _ (e_rest j).2
      have hjne : (e_rest j : AG2 n) ≠ x₀ := Finset.ne_of_mem_erase (e_rest j).2
      rcases card_basisSupport_eq_five_or_seven_of_dim7_cap hC hdim hB hjD with h5 | h7
      · exact h5
      · exact absurd (eq_of_card_basisSupport_eq_seven hC hdim hB hjD hx₀ h7 hx₀7) hjne
    have hofFn : sizes = List.ofFn (fun i ↦ (basisSupport B (x i : AG2 n)).card) := by
      have hcast : List.ofFn (fun i : Fin sizes.length ↦ (basisSupport B (x i : AG2 n)).card) =
          List.ofFn (fun i : Fin (k + 1) ↦ (basisSupport B (e₀ i : AG2 n)).card) :=
        (List.ofFn_congr hlen.symm (fun i ↦ (basisSupport B (e₀ i : AG2 n)).card)).symm
      rw [hcast, List.ofFn_succ]
      have h0 : (e₀ 0 : AG2 n) = x₀ := rfl
      have hsucc : (fun j : Fin k ↦ (basisSupport B (e₀ j.succ : AG2 n)).card) = fun _ ↦ 5 :=
        funext fun j ↦ hfive j
      rw [h0, hx₀7, hsucc, List.ofFn_const]
    have hpw : sizes.Pairwise (· ≥ ·) := List.pairwise_cons.mpr
      ⟨fun a ha ↦ by rw [(List.mem_replicate.mp ha).2]; decide,
        List.pairwise_replicate.mpr (Or.inr le_rfl)⟩
    exact hasBasisType_iff.mpr ⟨orderedPairInterCards B (fun i ↦ (x i : AG2 n)),
      ⟨x, hasOrderedExtendedType_iff.mpr ⟨hB, hofFn, hpw, rfl⟩⟩⟩
  · push Not at hex7
    refine Or.inl ?_
    let sizes := List.replicate r 5
    have hlen : sizes.length = r := List.length_replicate
    let e₀ : Fin r ≃ ↑(C \ B) := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
    let x : Fin sizes.length ≃ ↑(C \ B) := (finCongr hlen).trans e₀
    have hfive : ∀ i : Fin sizes.length, (basisSupport B (x i : AG2 n)).card = 5 := fun i ↦
      (card_basisSupport_eq_five_or_seven_of_dim7_cap hC hdim hB (x i).2).resolve_right
        (hex7 (x i : AG2 n) (x i).2)
    have hofFn : sizes = List.ofFn (fun i ↦ (basisSupport B (x i : AG2 n)).card) := by
      rw [(funext hfive : (fun i ↦ (basisSupport B (x i : AG2 n)).card) = fun _ ↦ 5),
        List.ofFn_const, hlen]
    have hpw : sizes.Pairwise (· ≥ ·) := List.pairwise_replicate.mpr (Or.inr le_rfl)
    exact hasBasisType_iff.mpr ⟨orderedPairInterCards B (fun i ↦ (x i : AG2 n)),
      ⟨x, hasOrderedExtendedType_iff.mpr ⟨hB, hofFn, hpw, rfl⟩⟩⟩

end Papers.arxiv_2501_11173
