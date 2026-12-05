module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian M. Musson, "Catalan numbers and a
   conjecture on the maximum composition length of a Kac module", arXiv:2509.10868,
   https://arxiv.org/abs/2509.10868. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10868.WeightCapDiagrams
public import TauCeti.Combinatorics.PlanarMatching.DyckWord

/-!
# Bounded Cap Diagrams and Bounded Catalan Counts

This module develops bounded cap diagrams and their enumerative correspondence with planar
matchings, following Section 1.2–1.3 of Ian M. Musson, *Catalan numbers and a conjecture on the
maximum composition length of a Kac module* (`arXiv:2509.10868`).

## Main declarations

* `CapDiagram.BoundedOn` and `CapDiagram.BoundedStrictly`: predicates requiring all caps of a cap
  diagram to lie in `[l, u]` or strictly inside `(b, a)`.
* `capDiagramOnIccEquiv` and `card_capDiagramOnIcc`: explicit equivalence between `m`-cap diagrams
  bounded on `[l, l + 2m - 1]` and `TauCeti.PlanarMatching (2 * m)`, giving count `catalan m`.
* `boundedCapDiagramEquiv`, `card_boundedCapDiagram`, and `card_strictlyBoundedCapDiagram`:
  bounded Catalan bijection removing the outer cap `(b, a)` to obtain count `catalan (m - 1)`.
* `card_le_catalan_of_boundedOn` and `card_le_catalan_of_boundedStrictly`: Catalan upper bounds
  for finite sets of rank-`m` weights with suitably bounded greedy cap diagrams.
* `exists_strictlyBounded_capDiagram_matches`: existence of a strictly bounded matching cap
  diagram on any balanced open interval `(b, a)`.
* `twoFourWeight`, `matchingSet_two_four_eq`, `card_matchingSet_two_four`, and
  `card_capDiagramOnIcc_three`: explicit verification of the `f = (2, 4)` matching set and
  `C_3 = 5`.

## Source correspondence

* Remark 1.2: `boundedCapDiagramEquiv`, `card_boundedCapDiagram`,
  `card_strictlyBoundedCapDiagram`.
* Equation `(1.8)`: `twoFourWeight`, `matchingSet_two_four_eq`,
  `card_matchingSet_two_four`.
* Bounded cap-diagram existence used in Section 2 (`Remark 2.14`):
  `exists_strictlyBounded_capDiagram_matches`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_10868

open Finset

/-! ### Bounded cap diagram predicates -/

namespace CapDiagram

/-- A cap diagram is bounded on `[l, u]` if every cap has `l ≤ c.b` and `c.e ≤ u`. -/
def BoundedOn (D : CapDiagram) (l u : ℤ) : Prop :=
  ∀ c ∈ D.caps, l ≤ c.b ∧ c.e ≤ u

@[simp]
theorem boundedOn_iff {D : CapDiagram} {l u : ℤ} :
    D.BoundedOn l u ↔ ∀ c ∈ D.caps, l ≤ c.b ∧ c.e ≤ u := Iff.rfl

/-- Translation shifts boundedness intervals by the same offset. -/
theorem boundedOn_shift (d : ℤ) (D : CapDiagram) (l u : ℤ) :
    (D.shift d).BoundedOn (l + d) (u + d) ↔ D.BoundedOn l u := by
  simp only [boundedOn_iff, mem_caps_shift]
  constructor
  · intro h c hc
    have h1 := h (c.shift d) ⟨c, hc, rfl⟩; simp only [Cap.shift_b, Cap.shift_e] at h1; omega
  · rintro h c' ⟨c, hc, rfl⟩
    have h1 := h c hc; simp only [Cap.shift_b, Cap.shift_e]; omega

/-- Monotonicity of `BoundedOn` with respect to interval inclusion. -/
theorem boundedOn_mono {D : CapDiagram} {l₁ l₂ u₁ u₂ : ℤ}
    (h : D.BoundedOn l₁ u₁) (hl : l₂ ≤ l₁) (hu : u₁ ≤ u₂) : D.BoundedOn l₂ u₂ :=
  fun c hc ↦ ⟨hl.trans (h c hc).1, (h c hc).2.trans hu⟩

/-- A cap diagram is strictly bounded on `(b, a)` if every cap satisfies `b < c.b` and
`c.e < a`. -/
def BoundedStrictly (D : CapDiagram) (b a : ℤ) : Prop :=
  ∀ c ∈ D.caps, b < c.b ∧ c.e < a

@[simp]
theorem boundedStrictly_iff {D : CapDiagram} {b a : ℤ} :
    D.BoundedStrictly b a ↔ ∀ c ∈ D.caps, b < c.b ∧ c.e < a := Iff.rfl

/-- Strict boundedness on `(b, a)` is equivalent to closed boundedness on `[b + 1, a - 1]`. -/
theorem boundedStrictly_iff_boundedOn {D : CapDiagram} {b a : ℤ} :
    D.BoundedStrictly b a ↔ D.BoundedOn (b + 1) (a - 1) := by
  simp only [boundedStrictly_iff, boundedOn_iff]
  constructor <;> intro h c hc <;> have hc' := h c hc <;> omega

/-- All endpoints of a cap diagram bounded on `[l, u]` lie in `Finset.Icc l u`. -/
theorem supportSet_subset_Icc_of_boundedOn {D : CapDiagram} {l u : ℤ} (h : D.BoundedOn l u) :
    D.supportSet ⊆ Finset.Icc l u := by
  intro x hx
  rw [mem_supportSet] at hx
  obtain ⟨c, hc, rfl | rfl⟩ := hx <;> have hbe := (boundedOn_iff.mp h) c hc <;>
    exact Finset.mem_Icc.mpr ⟨by have := c.lt; omega, by have := c.lt; omega⟩

/-- Twice the cap count of a diagram bounded on `[l, u]` is at most `(u - l + 1).toNat`. -/
theorem two_mul_card_caps_le_of_boundedOn {D : CapDiagram} {l u : ℤ} (h : D.BoundedOn l u) :
    2 * D.caps.card ≤ (u - l + 1).toNat := by
  rw [← D.card_supportSet]
  have hle := Finset.card_le_card (supportSet_subset_Icc_of_boundedOn h)
  rw [Int.card_Icc] at hle
  have heq : u + 1 - l = u - l + 1 := by omega
  rwa [heq] at hle

/-- An `m`-cap diagram bounded on `[l, l + 2m - 1]` has support equal to `Icc l (l + 2m - 1)`. -/
theorem supportSet_eq_Icc_of_boundedOn {D : CapDiagram} {l : ℤ} {m : ℕ}
    (hcard : D.caps.card = m) (h : D.BoundedOn l (l + 2 * (m : ℤ) - 1)) :
    D.supportSet = Finset.Icc l (l + 2 * (m : ℤ) - 1) := by
  refine Finset.eq_of_subset_of_card_le (supportSet_subset_Icc_of_boundedOn h) ?_
  rw [Int.card_Icc, D.card_supportSet, hcard]; omega

end CapDiagram

/-! ### Bijection with `TauCeti.PlanarMatching` and bounded Catalan enumeration -/

private noncomputable def capPartner (D : CapDiagram) (x : ℤ) : ℤ := by
  classical
  exact if h : ∃ c ∈ D.caps, x = c.b ∨ x = c.e then
    let c := h.choose; if x = c.b then c.e else c.b
  else x

private theorem capPartner_choose_eq {D : CapDiagram} {c : Cap} (hc : c ∈ D.caps) {x : ℤ}
    (hx : x = c.b ∨ x = c.e) (h : ∃ c' ∈ D.caps, x = c'.b ∨ x = c'.e) : h.choose = c := by
  by_contra hne
  exact Finset.disjoint_left.mp (D.disjoint_endpoints h.choose h.choose_spec.1 c hc hne)
    (Cap.mem_endpoints.mpr h.choose_spec.2) (Cap.mem_endpoints.mpr hx)

private theorem capPartner_b {D : CapDiagram} {c : Cap} (hc : c ∈ D.caps) :
    capPartner D c.b = c.e := by
  classical
  have h : ∃ c' ∈ D.caps, c.b = c'.b ∨ c.b = c'.e := ⟨c, hc, Or.inl rfl⟩
  simp only [capPartner, h, ↓reduceDIte, capPartner_choose_eq hc (Or.inl rfl) h, ↓reduceIte]

private theorem capPartner_e {D : CapDiagram} {c : Cap} (hc : c ∈ D.caps) :
    capPartner D c.e = c.b := by
  classical
  have h : ∃ c' ∈ D.caps, c.e = c'.b ∨ c.e = c'.e := ⟨c, hc, Or.inr rfl⟩
  have hne : c.e ≠ c.b := ne_of_gt c.lt
  simp only [capPartner, h, ↓reduceDIte, capPartner_choose_eq hc (Or.inr rfl) h, hne, ↓reduceIte]

private theorem capPartner_involutive_of_mem {D : CapDiagram} {x : ℤ} (hx : x ∈ D.supportSet) :
    capPartner D (capPartner D x) = x ∧ capPartner D x ≠ x ∧ capPartner D x ∈ D.supportSet := by
  rw [CapDiagram.mem_supportSet] at hx
  obtain ⟨c, hc, rfl | rfl⟩ := hx
  · rw [capPartner_b hc, capPartner_e hc]
    exact ⟨rfl, ne_of_gt c.lt, CapDiagram.mem_supportSet.mpr ⟨c, hc, Or.inr rfl⟩⟩
  · rw [capPartner_e hc, capPartner_b hc]
    exact ⟨rfl, ne_of_lt c.lt, CapDiagram.mem_supportSet.mpr ⟨c, hc, Or.inl rfl⟩⟩

private theorem cap_eq_of_lt_capPartner {D : CapDiagram} {c : Cap} (hc : c ∈ D.caps)
    {x : ℤ} (hx : x = c.b ∨ x = c.e) (hlt : x < capPartner D x) :
    c.b = x ∧ c.e = capPartner D x := by
  rcases hx with rfl | rfl
  · exact ⟨rfl, (capPartner_b hc).symm⟩
  · rw [capPartner_e hc] at hlt; have := c.lt; omega

private theorem mem_supportSet_add_fin {D : CapDiagram} {l : ℤ} {m : ℕ}
    (hcard : D.caps.card = m) (hbd : D.BoundedOn l (l + 2 * (m : ℤ) - 1))
    (i : Fin (2 * m)) : l + (i : ℤ) ∈ D.supportSet := by
  rw [CapDiagram.supportSet_eq_Icc_of_boundedOn hcard hbd, Finset.mem_Icc]
  have hi := i.isLt; omega

private noncomputable def capDiagramToPlanarFun (l : ℤ) (m : ℕ)
    (D : {D : CapDiagram // D.caps.card = m ∧ D.BoundedOn l (l + 2 * (m : ℤ) - 1)})
    (i : Fin (2 * m)) : Fin (2 * m) :=
  ⟨(capPartner D.1 (l + (i : ℤ)) - l).toNat, by
    have hp := (capPartner_involutive_of_mem (mem_supportSet_add_fin D.2.1 D.2.2 i)).2.2
    rw [CapDiagram.supportSet_eq_Icc_of_boundedOn D.2.1 D.2.2, Finset.mem_Icc] at hp; omega⟩

private theorem capDiagramToPlanarFun_spec (l : ℤ) (m : ℕ)
    (D : {D : CapDiagram // D.caps.card = m ∧ D.BoundedOn l (l + 2 * (m : ℤ) - 1)})
    (i : Fin (2 * m)) :
    l + (capDiagramToPlanarFun l m D i : ℤ) = capPartner D.1 (l + (i : ℤ)) := by
  have hp := (capPartner_involutive_of_mem (mem_supportSet_add_fin D.2.1 D.2.2 i)).2.2
  rw [CapDiagram.supportSet_eq_Icc_of_boundedOn D.2.1 D.2.2, Finset.mem_Icc] at hp
  dsimp only [capDiagramToPlanarFun]; omega

private noncomputable def capDiagramToPlanar (l : ℤ) (m : ℕ)
    (D : {D : CapDiagram // D.caps.card = m ∧ D.BoundedOn l (l + 2 * (m : ℤ) - 1)}) :
    TauCeti.PlanarMatching (2 * m) :=
  have hmem := fun i ↦ mem_supportSet_add_fin D.2.1 D.2.2 i
  have hinv : Function.Involutive (capDiagramToPlanarFun l m D) := fun i ↦ by
    ext
    have h1 := capDiagramToPlanarFun_spec l m D (capDiagramToPlanarFun l m D i)
    have h2 := capDiagramToPlanarFun_spec l m D i
    rw [h2, (capPartner_involutive_of_mem (hmem i)).1] at h1; omega
  have hne : ∀ i, capDiagramToPlanarFun l m D i ≠ i := fun i heq ↦ by
    have h1 := capDiagramToPlanarFun_spec l m D i
    rw [heq] at h1; exact (capPartner_involutive_of_mem (hmem i)).2.1 (by omega)
  let pm : TauCeti.PerfectMatching (Fin (2 * m)) := TauCeti.PerfectMatching.ofInvolutive hinv hne
  ⟨pm, by
    rw [Equiv.Perm.isNoncrossingMatching_iff]
    intro a b hab hba hbc
    simp only [pm, TauCeti.PerfectMatching.ofInvolutive_apply] at hba hbc
    obtain ⟨c₁, hc₁, hca⟩ := CapDiagram.mem_supportSet.mp (hmem a)
    obtain ⟨c₂, hc₂, hcb⟩ := CapDiagram.mem_supportSet.mp (hmem b)
    have ha_spec := capDiagramToPlanarFun_spec l m D a
    have hb_spec := capDiagramToPlanarFun_spec l m D b
    rw [Fin.lt_def] at hab hba hbc
    obtain ⟨hc₁b, hc₁e⟩ := cap_eq_of_lt_capPartner hc₁ hca (by omega)
    obtain ⟨hc₂b, hc₂e⟩ := cap_eq_of_lt_capPartner hc₂ hcb (by omega)
    exact D.1.noncrossing c₁ hc₁ c₂ hc₂ ⟨by omega, by omega, by omega⟩⟩

private theorem capDiagramToPlanar_val (l : ℤ) (m : ℕ)
    (D : {D : CapDiagram // D.caps.card = m ∧ D.BoundedOn l (l + 2 * (m : ℤ) - 1)})
    (i : Fin (2 * m)) :
    (capDiagramToPlanar l m D).1.val i = capDiagramToPlanarFun l m D i :=
  TauCeti.PerfectMatching.ofInvolutive_apply _ _ i

private def planarToCapFinset (l : ℤ) {m : ℕ} (M : TauCeti.PlanarMatching (2 * m)) :
    Finset Cap :=
  let s := Finset.univ.filter (fun i : Fin (2 * m) ↦ i < M.1.val i)
  s.attach.image fun i ↦
    ⟨l + (i.1 : ℤ), l + (M.1.val i.1 : ℤ), by
      have hi := (Finset.mem_filter.mp i.2).2; rw [Fin.lt_def] at hi; omega⟩

private theorem mem_planarToCapFinset {l : ℤ} {m : ℕ} {M : TauCeti.PlanarMatching (2 * m)}
    {c : Cap} :
    c ∈ planarToCapFinset l M ↔
      ∃ i : Fin (2 * m), i < M.1.val i ∧ c.b = l + (i : ℤ) ∧ c.e = l + (M.1.val i : ℤ) := by
  simp only [planarToCapFinset, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_filter, Finset.mem_univ]
  exact ⟨fun ⟨i, hi, h⟩ ↦ ⟨i, hi, congrArg Cap.b h.symm, congrArg Cap.e h.symm⟩,
    fun ⟨i, hi, hb, he⟩ ↦ ⟨i, hi, Cap.ext hb.symm he.symm⟩⟩

private theorem card_planarToCapFinset (l : ℤ) {m : ℕ} (M : TauCeti.PlanarMatching (2 * m)) :
    (planarToCapFinset l M).card = m := by
  set s := Finset.univ.filter (fun i : Fin (2 * m) ↦ i < M.1.val i)
  have hcard_img : (planarToCapFinset l M).card = s.card := by
    rw [planarToCapFinset, Finset.card_image_of_injective, Finset.card_attach]
    intro a b hab; have hcb := congrArg Cap.b hab; dsimp at hcb
    exact Subtype.ext (Fin.ext (by omega))
  have himg : s.image M.1.val = sᶜ := by
    ext j
    simp only [s, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_compl, not_lt]
    refine ⟨fun ⟨i, hi, h⟩ ↦ h ▸ by rw [M.1.apply_apply]; exact le_of_lt hi,
      fun hj ↦ ⟨M.1.val j, by rw [M.1.apply_apply]; exact lt_of_le_of_ne hj (M.1.apply_ne j),
        M.1.apply_apply j⟩⟩
  have hsum := Finset.card_add_card_compl s
  rw [← himg, Finset.card_image_of_injective s M.1.val.injective, Fintype.card_fin] at hsum; omega

private def planarToCapDiagram (l : ℤ) (m : ℕ) (M : TauCeti.PlanarMatching (2 * m)) :
    {D : CapDiagram // D.caps.card = m ∧ D.BoundedOn l (l + 2 * (m : ℤ) - 1)} :=
  let D : CapDiagram :=
    { caps := planarToCapFinset l M
      disjoint_endpoints := fun c₁ hc₁ c₂ hc₂ hne ↦ by
        obtain ⟨i₁, hi₁, h1b, h1e⟩ := mem_planarToCapFinset.mp hc₁
        obtain ⟨i₂, hi₂, h2b, h2e⟩ := mem_planarToCapFinset.mp hc₂
        have hine : i₁ ≠ i₂ := fun heq ↦ hne (Cap.ext (by rw [h1b, h2b, heq])
          (by rw [h1e, h2e, heq]))
        rw [Finset.disjoint_left]; intro x hx₁ hx₂
        simp only [Cap.mem_endpoints, h1b, h1e, h2b, h2e] at hx₁ hx₂
        rcases hx₁ with rfl | rfl <;> rcases hx₂ with hx | hx
        · exact hine (Fin.ext (by omega))
        · have heq : i₁ = M.1.val i₂ := Fin.ext (by omega)
          have h1 : M.1.val i₁ = i₂ := by rw [heq, M.1.apply_apply]
          rw [← h1, M.1.apply_apply] at hi₂; exact absurd (lt_trans hi₁ hi₂) (lt_irrefl i₁)
        · have heq : M.1.val i₁ = i₂ := Fin.ext (by omega)
          rw [← heq, M.1.apply_apply] at hi₂; exact absurd (lt_trans hi₁ hi₂) (lt_irrefl i₁)
        · exact hine (M.1.val.injective (Fin.ext (by omega)))
      noncrossing := fun c₁ hc₁ c₂ hc₂ ⟨h1, h2, h3⟩ ↦ by
        obtain ⟨i₁, _, h1b, h1e⟩ := mem_planarToCapFinset.mp hc₁
        obtain ⟨i₂, _, h2b, h2e⟩ := mem_planarToCapFinset.mp hc₂
        exact Equiv.Perm.isNoncrossingMatching_iff.mp M.2 (Fin.lt_def.mpr (by omega) : i₁ < i₂)
          (Fin.lt_def.mpr (by omega) : i₂ < M.1.val i₁)
          (Fin.lt_def.mpr (by omega) : M.1.val i₁ < M.1.val i₂)
      interior_covered := fun c hc x hbx hxe ↦ by
        obtain ⟨i, _, hcb, hce⟩ := mem_planarToCapFinset.mp hc
        have hlt2m : (x - l).toNat < 2 * m := by have := (M.1.val i).isLt; omega
        let j : Fin (2 * m) := ⟨(x - l).toNat, hlt2m⟩
        have hjl : l + (j : ℤ) = x := by dsimp [j]; omega
        rcases lt_trichotomy j (M.1.val j) with hj | hj | hj
        · exact ⟨⟨l + (j : ℤ), l + (M.1.val j : ℤ), by rw [Fin.lt_def] at hj; omega⟩,
            mem_planarToCapFinset.mpr ⟨j, hj, rfl, rfl⟩, Or.inl hjl.symm⟩
        · exact absurd hj (M.1.apply_ne j).symm
        · have hkj : M.1.val j < M.1.val (M.1.val j) := by rwa [M.1.apply_apply]
          refine ⟨⟨l + (M.1.val j : ℤ), l + (M.1.val (M.1.val j) : ℤ),
              by rw [Fin.lt_def] at hkj; omega⟩,
            mem_planarToCapFinset.mpr ⟨M.1.val j, hkj, rfl, rfl⟩, Or.inr ?_⟩
          dsimp; rw [M.1.apply_apply, hjl] }
  ⟨D, card_planarToCapFinset l M, fun c hc ↦ by
    obtain ⟨i, _, hcb, hce⟩ := mem_planarToCapFinset.mp hc
    have h1 := i.isLt; have h2 := (M.1.val i).isLt; omega⟩

/-- Explicit bijection between `m`-cap diagrams bounded on `[l, l + 2m - 1]` and planar
matchings on `2 * m` points. -/
noncomputable def capDiagramOnIccEquiv (l : ℤ) (m : ℕ) :
    {D : CapDiagram // D.caps.card = m ∧ D.BoundedOn l (l + 2 * (m : ℤ) - 1)} ≃
      TauCeti.PlanarMatching (2 * m) where
  toFun := capDiagramToPlanar l m
  invFun := planarToCapDiagram l m
  left_inv D := by
    apply Subtype.ext; apply CapDiagram.ext_startSet; ext x
    simp only [CapDiagram.mem_startSet, planarToCapDiagram, mem_planarToCapFinset]
    constructor
    · rintro ⟨c, ⟨i, hi, hcb, _⟩, rfl⟩
      have hx_mem : c.b ∈ D.1.supportSet := by
        rw [CapDiagram.supportSet_eq_Icc_of_boundedOn D.2.1 D.2.2, Finset.mem_Icc]
        have hi_lt := i.isLt; omega
      obtain ⟨c', hc', h1 | h1⟩ := CapDiagram.mem_supportSet.mp hx_mem
      · exact ⟨c', hc', h1.symm⟩
      · exfalso; have hlt := Fin.lt_def.mp hi; rw [capDiagramToPlanar_val, ← Int.ofNat_lt] at hlt
        have hspec := capDiagramToPlanarFun_spec l m D i
        have hpe : capPartner D.1 (l + (i : ℤ)) = c'.b := by rw [← hcb, h1, capPartner_e hc']
        have := c'.lt; omega
    · rintro ⟨c, hc, rfl⟩
      have hcb := (D.2.2 c hc).1; have hce := (D.2.2 c hc).2; have hlt_c := c.lt
      let i : Fin (2 * m) := ⟨(c.b - l).toNat, by omega⟩
      have hil : l + (i : ℤ) = c.b := by dsimp [i]; omega
      have hp : l + ((capDiagramToPlanar l m D).1.val i : ℤ) = c.e := by
        rw [capDiagramToPlanar_val, capDiagramToPlanarFun_spec, hil, capPartner_b hc]
      exact ⟨⟨c.b, c.e, c.lt⟩, ⟨i, Fin.lt_def.mpr (by omega), hil.symm, hp.symm⟩, rfl⟩
  right_inv M := by
    apply TauCeti.PlanarMatching.ext; intro i; ext
    have hspec := capDiagramToPlanarFun_spec l m (planarToCapDiagram l m M) i
    rw [capDiagramToPlanar_val]
    rcases lt_trichotomy i (M.1.val i) with hi | hi | hi
    · have hmem : (⟨l + (i : ℤ), l + (M.1.val i : ℤ), by rw [Fin.lt_def] at hi; omega⟩ : Cap) ∈
          (planarToCapDiagram l m M).1.caps :=
        mem_planarToCapFinset.mpr ⟨i, hi, rfl, rfl⟩
      have hp := capPartner_b hmem; dsimp at hp; omega
    · exact absurd hi (M.1.apply_ne i).symm
    · have hki : M.1.val i < M.1.val (M.1.val i) := by rwa [M.1.apply_apply]
      have hmem : (⟨l + (M.1.val i : ℤ), l + (M.1.val (M.1.val i) : ℤ),
            by rw [Fin.lt_def] at hki; omega⟩ : Cap) ∈ (planarToCapDiagram l m M).1.caps :=
        mem_planarToCapFinset.mpr ⟨M.1.val i, hki, rfl, rfl⟩
      have hp := capPartner_e hmem; dsimp at hp; rw [M.1.apply_apply] at hp; omega

/-- The number of `m`-cap diagrams bounded on `[l, l + 2m - 1]` equals `catalan m`. -/
theorem card_capDiagramOnIcc (l : ℤ) (m : ℕ) :
    Nat.card {D : CapDiagram // D.caps.card = m ∧ D.BoundedOn l (l + 2 * (m : ℤ) - 1)} =
      catalan m := by
  rw [Nat.card_congr (capDiagramOnIccEquiv l m), TauCeti.PlanarMatching.card_planarMatching]

/-- Bijection between `m`-cap diagrams bounded on `[b, a]` containing the outer cap `(b, a)`
and `(m - 1)`-cap diagrams strictly bounded inside `(b, a)`. -/
noncomputable def boundedCapDiagramEquiv (b a : ℤ) (m : ℕ) (hm : 1 ≤ m)
    (hba : a - b = 2 * (m : ℤ) - 1) :
    {D : CapDiagram // D.caps.card = m ∧ D.BoundedOn b a ∧ ⟨b, a, by omega⟩ ∈ D.caps} ≃
      {D' : CapDiagram // D'.caps.card = m - 1 ∧ D'.BoundedStrictly b a} where
  toFun D :=
    let c₀ : Cap := ⟨b, a, by omega⟩
    have hc₀ : c₀ ∈ D.1.caps := D.2.2.2
    have hsub : D.1.caps.erase c₀ ⊆ D.1.caps := Finset.erase_subset c₀ D.1.caps
    let D' : CapDiagram :=
      { caps := D.1.caps.erase c₀
        disjoint_endpoints := fun c₁ hc₁ c₂ hc₂ hne ↦
          D.1.disjoint_endpoints c₁ (hsub hc₁) c₂ (hsub hc₂) hne
        noncrossing := fun c₁ hc₁ c₂ hc₂ hcross ↦
          D.1.noncrossing c₁ (hsub hc₁) c₂ (hsub hc₂) hcross
        interior_covered := by
          intro c hc x hbx hxe
          have hbe := D.2.2.1 c (hsub hc)
          obtain ⟨c', hc', hcov⟩ := D.1.interior_covered c (hsub hc) x hbx hxe
          refine ⟨c', Finset.mem_erase.mpr ⟨fun heq ↦ ?_, hc'⟩, hcov⟩
          subst heq; rcases hcov with rfl | rfl <;> omega }
    ⟨D', by rw [Finset.card_erase_of_mem hc₀, D.2.1], by
      intro c hc; have hc' := hsub hc; have hbe := D.2.2.1 c hc'
      have hdisj := Finset.disjoint_left.mp
        (D.1.disjoint_endpoints c hc' c₀ hc₀ (Finset.mem_erase.mp hc).1)
      exact ⟨lt_of_le_of_ne hbe.1 (Ne.symm fun h ↦
          hdisj (Cap.mem_endpoints.mpr (Or.inl rfl)) (Cap.mem_endpoints.mpr (Or.inl h))),
        lt_of_le_of_ne hbe.2 fun h ↦
          hdisj (Cap.mem_endpoints.mpr (Or.inr rfl)) (Cap.mem_endpoints.mpr (Or.inr h))⟩⟩
  invFun D' :=
    let c₀ : Cap := ⟨b, a, by omega⟩
    have hc₀_not : c₀ ∉ D'.1.caps := fun h ↦ by
      have hlt := (D'.2.2 c₀ h).1; dsimp only [c₀] at hlt; omega
    have hdisj₀ : ∀ c ∈ D'.1.caps, Disjoint c₀.endpoints c.endpoints := by
      intro c hc; have hstrict := D'.2.2 c hc; have hclt := c.lt
      rw [Finset.disjoint_left]; intro x hx₀ hx; simp only [c₀, Cap.mem_endpoints] at hx₀ hx
      rcases hx₀ with rfl | rfl <;> rcases hx with rfl | rfl <;> omega
    let D : CapDiagram :=
      { caps := insert c₀ D'.1.caps
        disjoint_endpoints := fun c₁ hc₁ c₂ hc₂ hne ↦ by
          rcases Finset.mem_insert.mp hc₁ with rfl | hc₁' <;>
            rcases Finset.mem_insert.mp hc₂ with rfl | hc₂'
          · exact absurd rfl hne
          · exact hdisj₀ c₂ hc₂'
          · exact (hdisj₀ c₁ hc₁').symm
          · exact D'.1.disjoint_endpoints c₁ hc₁' c₂ hc₂' hne
        noncrossing := fun c₁ hc₁ c₂ hc₂ ⟨h1, h2, h3⟩ ↦ by
          rcases Finset.mem_insert.mp hc₁ with rfl | hc₁' <;>
            rcases Finset.mem_insert.mp hc₂ with rfl | hc₂'
          · omega
          · have := D'.2.2 c₂ hc₂'; dsimp [c₀] at h1 h3; omega
          · have := D'.2.2 c₁ hc₁'; dsimp [c₀] at h1 h2; omega
          · exact D'.1.noncrossing c₁ hc₁' c₂ hc₂' ⟨h1, h2, h3⟩
        interior_covered := fun c hc x hbx hxe ↦ by
          rcases Finset.mem_insert.mp hc with rfl | hc'
          · have hbd : D'.1.BoundedOn (b + 1) ((b + 1) + 2 * ((m - 1 : ℕ) : ℤ) - 1) := by
              have hstrict := CapDiagram.boundedStrictly_iff_boundedOn.mp D'.2.2
              have heq : a - 1 = (b + 1) + 2 * ((m - 1 : ℕ) : ℤ) - 1 := by omega
              rwa [← heq]
            have hx_mem : x ∈ D'.1.supportSet := by
              rw [CapDiagram.supportSet_eq_Icc_of_boundedOn D'.2.1 hbd, Finset.mem_Icc]
              dsimp [c₀] at hbx hxe; omega
            obtain ⟨c', hc', hcov⟩ := CapDiagram.mem_supportSet.mp hx_mem
            exact ⟨c', Finset.mem_insert_of_mem hc', hcov⟩
          · obtain ⟨c', hc'', hcov⟩ := D'.1.interior_covered c hc' x hbx hxe
            exact ⟨c', Finset.mem_insert_of_mem hc'', hcov⟩ }
    ⟨D, by rw [Finset.card_insert_of_notMem hc₀_not, D'.2.1]; omega,
      fun c hc ↦ by
        rcases Finset.mem_insert.mp hc with rfl | hc'
        · exact ⟨le_rfl, le_rfl⟩
        · exact ⟨le_of_lt (D'.2.2 c hc').1, le_of_lt (D'.2.2 c hc').2⟩,
      Finset.mem_insert_self c₀ D'.1.caps⟩
  left_inv D := Subtype.ext (CapDiagram.ext (Finset.insert_erase D.2.2.2))
  right_inv D' := by
    apply Subtype.ext; apply CapDiagram.ext
    have hc₀_not : (⟨b, a, by omega⟩ : Cap) ∉ D'.1.caps := fun h ↦ by
      have hlt : b < (⟨b, a, by omega⟩ : Cap).b := (D'.2.2 _ h).1; dsimp only at hlt; omega
    exact Finset.erase_insert hc₀_not

/-- The number of `k`-cap diagrams strictly bounded inside `(b, a)` equals `catalan k` when
`a - b - 1 = 2 * k`. -/
theorem card_strictlyBoundedCapDiagram (b a : ℤ) (k : ℕ) (hba : a - b - 1 = 2 * (k : ℤ)) :
    Nat.card {D : CapDiagram // D.caps.card = k ∧ D.BoundedStrictly b a} = catalan k := by
  let e : {D : CapDiagram // D.caps.card = k ∧ D.BoundedStrictly b a} ≃
      {D : CapDiagram // D.caps.card = k ∧ D.BoundedOn (b + 1) ((b + 1) + 2 * (k : ℤ) - 1)} :=
    Equiv.subtypeEquivRight fun D ↦ by
      have heq : a - 1 = (b + 1) + 2 * (k : ℤ) - 1 := by omega
      rw [CapDiagram.boundedStrictly_iff_boundedOn, heq]
  rw [Nat.card_congr e, card_capDiagramOnIcc]

/-- The number of `m`-cap diagrams bounded on `[b, a]` containing `(b, a)` equals
`catalan (m - 1)` when `a - b = 2 * m - 1`. -/
theorem card_boundedCapDiagram (b a : ℤ) (m : ℕ) (hm : 1 ≤ m) (hba : a - b = 2 * (m : ℤ) - 1) :
    Nat.card {D : CapDiagram // D.caps.card = m ∧ D.BoundedOn b a ∧ ⟨b, a, by omega⟩ ∈ D.caps} =
      catalan (m - 1) := by
  have hlen : a - b - 1 = 2 * ((m - 1 : ℕ) : ℤ) := by omega
  rw [Nat.card_congr (boundedCapDiagramEquiv b a m hm hba),
    card_strictlyBoundedCapDiagram b a (m - 1) hlen]

/-- Any finite set of rank-`m` weights whose greedy cap diagrams are bounded on `[l, l + 2m - 1]`
has cardinality at most `catalan m`. -/
theorem card_le_catalan_of_boundedOn {m : ℕ} (l : ℤ) (S : Finset (WeightFn.OfRank m))
    (hS : ∀ g ∈ S, (capDiagramOfWeight g.1).BoundedOn l (l + 2 * (m : ℤ) - 1)) :
    S.card ≤ catalan m := by
  let f : S → TauCeti.PlanarMatching (2 * m) := fun g ↦
    capDiagramOnIccEquiv l m ⟨capDiagramOfWeight g.1.1, by simp [g.1.2], hS g.1 g.2⟩
  have hf_inj : Function.Injective f := fun g₁ g₂ h ↦
    Subtype.ext (Subtype.ext (capDiagramOfWeight_injective
      (congrArg Subtype.val ((capDiagramOnIccEquiv l m).injective h))))
  calc
    S.card = Fintype.card S := (Fintype.card_coe S).symm
    _ ≤ Fintype.card (TauCeti.PlanarMatching (2 * m)) := Fintype.card_le_of_injective f hf_inj
    _ = Nat.card (TauCeti.PlanarMatching (2 * m)) := Nat.card_eq_fintype_card.symm
    _ = catalan m := TauCeti.PlanarMatching.card_planarMatching m

/-- Any finite set of rank-`m` weights whose greedy cap diagrams are strictly bounded inside
`(b, a)` with `a - b - 1 = 2 * m` has cardinality at most `catalan m`. -/
theorem card_le_catalan_of_boundedStrictly {m : ℕ} {b a : ℤ} (hba : a - b - 1 = 2 * (m : ℤ))
    (S : Finset (WeightFn.OfRank m))
    (hS : ∀ g ∈ S, (capDiagramOfWeight g.1).BoundedStrictly b a) :
    S.card ≤ catalan m := by
  refine card_le_catalan_of_boundedOn (b + 1) S fun g hg ↦ ?_
  have heq : a - 1 = (b + 1) + 2 * (m : ℤ) - 1 := by omega
  exact heq ▸ CapDiagram.boundedStrictly_iff_boundedOn.mp (hS g hg)

/-! ### Existence of strictly bounded matching cap diagrams -/

private theorem exists_adjacent_ne_of_Ioo_balanced {f : WeightFn} {b a : ℤ} {k : ℕ}
    (hlen : a - b - 1 = 2 * (k + 1 : ℕ)) (hbal : (Finset.Ioo b a ∩ f.supp).card = k + 1) :
    ∃ x : ℤ, b < x ∧ x + 1 < a ∧ f x ≠ f (x + 1) := by
  by_contra hconst; push Not at hconst
  have hconst_all : ∀ t : ℕ, b + 1 + (t : ℤ) < a → f (b + 1 + (t : ℤ)) = f (b + 1) := by
    intro t; induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht; have hadj := hconst (b + 1 + (t : ℤ)) (by omega) (by omega)
      have heq : b + 1 + ((t + 1 : ℕ) : ℤ) = b + 1 + (t : ℤ) + 1 := by omega
      rw [heq, ← hadj, ih (by omega)]
  have hIoo_card : (Finset.Ioo b a).card = 2 * (k + 1) := by rw [Int.card_Ioo]; omega
  have hsdiff_card : (Finset.Ioo b a \ f.supp).card = k + 1 := by
    have := Finset.card_sdiff_add_card_inter (Finset.Ioo b a) f.supp; omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.Ioo b a ∩ f.supp).card)
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.Ioo b a \ f.supp).card)
  rw [Finset.mem_inter, Finset.mem_Ioo, WeightFn.mem_supp] at hu
  rw [Finset.mem_sdiff, Finset.mem_Ioo, WeightFn.mem_supp] at hv
  have hfu := hconst_all (u - (b + 1)).toNat (by omega)
  have hfv := hconst_all (v - (b + 1)).toNat (by omega)
  have hu_eq : b + 1 + ((u - (b + 1)).toNat : ℤ) = u := by omega
  have hv_eq : b + 1 + ((v - (b + 1)).toNat : ℤ) = v := by omega
  rw [hu_eq] at hfu; rw [hv_eq] at hfv
  exact hv.2 (hfv.trans hfu.symm ▸ hu.2)

private def expandCoord (x y : ℤ) : ℤ := if y < x then y else y + 2

private theorem expandCoord_strictMono (x : ℤ) : StrictMono (expandCoord x) := fun _ _ _ ↦ by
  dsimp only [expandCoord]; split_ifs <;> omega

private theorem expandCoord_ne_left (x y : ℤ) : expandCoord x y ≠ x := by
  dsimp only [expandCoord]; split_ifs <;> omega

private theorem expandCoord_ne_right (x y : ℤ) : expandCoord x y ≠ x + 1 := by
  dsimp only [expandCoord]; split_ifs <;> omega

private def expandCap (x : ℤ) (c : Cap) : Cap :=
  ⟨expandCoord x c.b, expandCoord x c.e, expandCoord_strictMono x c.lt⟩

private theorem expandCap_inj (x : ℤ) : Function.Injective (expandCap x) := fun _ _ h ↦
  Cap.ext ((expandCoord_strictMono x).injective (congrArg Cap.b h))
    ((expandCoord_strictMono x).injective (congrArg Cap.e h))

private def contractWeight (f : WeightFn) (x : ℤ) : WeightFn where
  toFun y := f (expandCoord x y)
  finite_supp := by
    refine (f.finite_supp.union (f.finite_supp.image (fun z ↦ z - 2))).subset fun y hy ↦ ?_
    change f (expandCoord x y) = true at hy; dsimp only [expandCoord] at hy
    split_ifs at hy
    · exact Or.inl hy
    · exact Or.inr ⟨y + 2, hy, by dsimp; omega⟩

private theorem contractWeight_apply (f : WeightFn) (x y : ℤ) :
    contractWeight f x y = f (expandCoord x y) := by rfl

private theorem card_inter_contractWeight {f : WeightFn} {b a x : ℤ} {k : ℕ}
    (hbx : b < x) (hxa : x + 1 < a) (hfx : f x ≠ f (x + 1))
    (hbal : (Finset.Ioo b a ∩ f.supp).card = k + 1) :
    (Finset.Ioo b (a - 2) ∩ (contractWeight f x).supp).card = k := by
  have hbij : (Finset.Ioo b (a - 2) ∩ (contractWeight f x).supp).card =
      ((Finset.Ioo b a ∩ f.supp).erase x |>.erase (x + 1)).card := by
    refine Finset.card_bij (fun y _ ↦ expandCoord x y) ?_ (fun _ _ _ _ h ↦
      (expandCoord_strictMono x).injective h) ?_
    · intro y hy
      rw [Finset.mem_inter, Finset.mem_Ioo, WeightFn.mem_supp, contractWeight_apply] at hy
      rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_inter, Finset.mem_Ioo, WeightFn.mem_supp]
      refine ⟨expandCoord_ne_right x y, expandCoord_ne_left x y, ⟨?_, ?_⟩, hy.2⟩ <;>
        · dsimp only [expandCoord]; split_ifs <;> omega
    · intro z hz
      rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_inter, Finset.mem_Ioo,
        WeightFn.mem_supp] at hz
      rcases lt_or_gt_of_ne hz.2.1 with hzx | hxz
      · refine ⟨z, ?_, by simp [expandCoord, hzx]⟩
        rw [Finset.mem_inter, Finset.mem_Ioo, WeightFn.mem_supp, contractWeight_apply]
        exact ⟨⟨hz.2.2.1.1, by omega⟩, by simpa [expandCoord, hzx] using hz.2.2.2⟩
      · refine ⟨z - 2, ?_, by dsimp only [expandCoord]; split_ifs <;> omega⟩
        rw [Finset.mem_inter, Finset.mem_Ioo, WeightFn.mem_supp, contractWeight_apply]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        dsimp only [expandCoord]; split_ifs <;> first | omega | simpa using hz.2.2.2
  rw [hbij]
  have hx_Ioo : x ∈ Finset.Ioo b a := Finset.mem_Ioo.mpr ⟨hbx, by omega⟩
  have hx1_Ioo : x + 1 ∈ Finset.Ioo b a := Finset.mem_Ioo.mpr ⟨by omega, hxa⟩
  rcases Bool.dichotomy (f x) with hfx0 | hfx1
  · have hfx1' : f (x + 1) = true :=
      Bool.eq_true_of_not_eq_false (by rw [hfx0] at hfx; exact hfx.symm)
    have hnx : x ∉ Finset.Ioo b a ∩ f.supp := by simp [WeightFn.mem_supp, hfx0]
    have hx1 : x + 1 ∈ Finset.Ioo b a ∩ f.supp :=
      Finset.mem_inter.mpr ⟨hx1_Ioo, WeightFn.mem_supp.mpr hfx1'⟩
    rw [Finset.erase_eq_of_notMem hnx, Finset.card_erase_of_mem hx1, hbal]; omega
  · have hfx0' : f (x + 1) = false := Bool.eq_false_iff.mpr fun h ↦ hfx (hfx1.trans h.symm)
    have hx0 : x ∈ Finset.Ioo b a ∩ f.supp :=
      Finset.mem_inter.mpr ⟨hx_Ioo, WeightFn.mem_supp.mpr hfx1⟩
    have hnx1 : x + 1 ∉ (Finset.Ioo b a ∩ f.supp).erase x := by simp [WeightFn.mem_supp, hfx0']
    rw [Finset.erase_eq_of_notMem hnx1, Finset.card_erase_of_mem hx0, hbal]; omega

private theorem exists_strictlyBounded_diagram_matches (k : ℕ) :
    ∀ (f : WeightFn) (b a : ℤ), a - b - 1 = 2 * (k : ℤ) →
      (Finset.Ioo b a ∩ f.supp).card = k →
      ∃ D : CapDiagram, D.caps.card = k ∧ D.BoundedStrictly b a ∧ D.Matches f := by
  induction k with
  | zero =>
    intro f b a _ _
    refine ⟨⟨∅, by simp, by simp, by simp⟩, rfl, by simp, ?_⟩
    rw [CapDiagram.matches_iff]; simp
  | succ k ih =>
    intro f b a hlen hbal
    obtain ⟨x, hbx, hxa, hfx⟩ := exists_adjacent_ne_of_Ioo_balanced hlen hbal
    obtain ⟨D', hcard', hstrict', hmatch'⟩ :=
      ih (contractWeight f x) b (a - 2) (by omega) (card_inter_contractWeight hbx hxa hfx hbal)
    let c₀ : Cap := ⟨x, x + 1, by omega⟩
    have hc₀_not : c₀ ∉ D'.caps.image (expandCap x) := by
      rw [Finset.mem_image]; rintro ⟨c, _, heq⟩
      exact expandCoord_ne_left x c.b (congrArg Cap.b heq)
    have hdisj₀ : ∀ c ∈ D'.caps, Disjoint c₀.endpoints (expandCap x c).endpoints := by
      intro c _; rw [Finset.disjoint_left]; intro z hz₀ hzc
      simp only [c₀, expandCap, Cap.mem_endpoints] at hz₀ hzc
      have h1 := expandCoord_ne_left x c.b; have h2 := expandCoord_ne_right x c.b
      have h3 := expandCoord_ne_left x c.e; have h4 := expandCoord_ne_right x c.e; omega
    let D : CapDiagram :=
      { caps := insert c₀ (D'.caps.image (expandCap x))
        disjoint_endpoints := fun c₁ hc₁ c₂ hc₂ hne ↦ by
          rcases Finset.mem_insert.mp hc₁ with rfl | hc₁' <;>
            rcases Finset.mem_insert.mp hc₂ with rfl | hc₂'
          · exact absurd rfl hne
          · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc₂'; exact hdisj₀ c hc
          · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc₁'; exact (hdisj₀ c hc).symm
          · obtain ⟨d₁, hd₁, rfl⟩ := Finset.mem_image.mp hc₁'
            obtain ⟨d₂, hd₂, rfl⟩ := Finset.mem_image.mp hc₂'
            have hdisj := Finset.disjoint_left.mp
              (D'.disjoint_endpoints d₁ hd₁ d₂ hd₂ (fun heq ↦ hne (congrArg _ heq)))
            rw [Finset.disjoint_left]; intro z hz₁ hz₂
            simp only [expandCap, Cap.mem_endpoints] at hz₁ hz₂
            have hmem : ∀ {c : Cap} {z : ℤ}, z = expandCoord x c.b ∨ z = expandCoord x c.e →
                ∃ w ∈ c.endpoints, expandCoord x w = z := fun h ↦ by
              rcases h with rfl | rfl <;> simp
            obtain ⟨w₁, hw₁, rfl⟩ := hmem hz₁; obtain ⟨w₂, hw₂, hw₂eq⟩ := hmem hz₂
            rw [(expandCoord_strictMono x).injective hw₂eq] at hw₂; exact hdisj hw₁ hw₂
        noncrossing := fun c₁ hc₁ c₂ hc₂ ⟨h1, h2, h3⟩ ↦ by
          rcases Finset.mem_insert.mp hc₁ with rfl | hc₁' <;>
            rcases Finset.mem_insert.mp hc₂ with rfl | hc₂'
          · omega
          · dsimp only [c₀] at h1 h2; omega
          · dsimp only [c₀] at h2 h3; omega
          · obtain ⟨d₁, hd₁, rfl⟩ := Finset.mem_image.mp hc₁'
            obtain ⟨d₂, hd₂, rfl⟩ := Finset.mem_image.mp hc₂'
            simp only [expandCap] at h1 h2 h3; have hs := expandCoord_strictMono x
            exact D'.noncrossing d₁ hd₁ d₂ hd₂
              ⟨hs.lt_iff_lt.mp h1, hs.lt_iff_lt.mp h2, hs.lt_iff_lt.mp h3⟩
        interior_covered := fun c hc z hbz hze ↦ by
          rcases Finset.mem_insert.mp hc with rfl | hc'
          · dsimp only [c₀] at hbz hze; omega
          · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc'
            by_cases hzx : z = x
            · exact ⟨c₀, Finset.mem_insert_self _ _, Or.inl hzx⟩
            · by_cases hzx1 : z = x + 1
              · exact ⟨c₀, Finset.mem_insert_self _ _, Or.inr hzx1⟩
              · have hs := expandCoord_strictMono x
                obtain ⟨z', rfl⟩ : ∃ z', expandCoord x z' = z := by
                  rcases lt_or_gt_of_ne hzx with hlt | hgt
                  · exact ⟨z, by dsimp only [expandCoord]; simp [hlt]⟩
                  · exact ⟨z - 2, by dsimp only [expandCoord]; split_ifs <;> omega⟩
                simp only [expandCap] at hbz hze
                obtain ⟨d', hd', hcov⟩ := D'.interior_covered d hd z'
                  (hs.lt_iff_lt.mp hbz) (hs.lt_iff_lt.mp hze)
                refine ⟨expandCap x d',
                  Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hd'), ?_⟩
                rcases hcov with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl] }
    refine ⟨D, ?_, ?_, ?_⟩
    · change (insert c₀ (D'.caps.image (expandCap x))).card = k + 1
      rw [Finset.card_insert_of_notMem hc₀_not,
        Finset.card_image_of_injective _ (expandCap_inj x), hcard']
    · rw [CapDiagram.boundedStrictly_iff]; intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hc'
      · exact ⟨hbx, hxa⟩
      · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc'
        have hdb := (hstrict' d hd).1; have hde := (hstrict' d hd).2
        simp only [expandCap, expandCoord]; constructor <;> split_ifs <;> omega
    · rw [CapDiagram.matches_iff]; intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hc'
      · exact hfx
      · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc'
        simpa only [expandCap, contractWeight_apply] using CapDiagram.matches_iff.mp hmatch' d hd

/-- If `(b, a)` is a balanced open interval for `f` with `a - b - 1 = 2 * k`, then there exists
a rank-`k` weight `g` whose greedy cap diagram is strictly bounded inside `(b, a)` and matches
`f`. -/
theorem exists_strictlyBounded_capDiagram_matches (f : WeightFn) {b a : ℤ} {k : ℕ}
    (hba : b < a) (hlen : a - b - 1 = 2 * (k : ℤ))
    (hbal : (Finset.Ioo b a ∩ f.supp).card = k) :
    ∃ g : WeightFn.OfRank k,
      (capDiagramOfWeight g.1).BoundedStrictly b a ∧ (capDiagramOfWeight g.1).Matches f := by
  have _ := hba
  obtain ⟨D, hcard, hstrict, hmatch⟩ := exists_strictlyBounded_diagram_matches k f b a hlen hbal
  refine ⟨⟨WeightFn.ofFinset D.startSet, by simp [hcard]⟩, ?_⟩
  rw [capDiagramOfWeight_ofFinset_startSet]
  exact ⟨hstrict, hmatch⟩

/-! ### Explicit verification for `f = (2, 4)` and `C_3 = 5` -/

/-- The weight function `f = (2, 4)` with `×` at positions `2` and `4`. -/
def twoFourWeight : WeightFn :=
  WeightFn.ofFinset {2, 4}

/-- Definitional characterization of `twoFourWeight`. -/
theorem twoFourWeight_def : twoFourWeight = WeightFn.ofFinset {2, 4} := by rfl

private def twoCapDiagram (c₁ c₂ : Cap) (hdisj : Disjoint c₁.endpoints c₂.endpoints)
    (hnc : ¬ (c₁.b < c₂.b ∧ c₂.b < c₁.e ∧ c₁.e < c₂.e) ∧
      ¬ (c₂.b < c₁.b ∧ c₁.b < c₂.e ∧ c₂.e < c₁.e))
    (hcov : (∀ x : ℤ, c₁.b < x → x < c₁.e → x = c₂.b ∨ x = c₂.e) ∧
      (∀ x : ℤ, c₂.b < x → x < c₂.e → x = c₁.b ∨ x = c₁.e)) : CapDiagram where
  caps := {c₁, c₂}
  disjoint_endpoints d₁ hd₁ d₂ hd₂ hne := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd₁ hd₂
    rcases hd₁ with rfl | rfl <;> rcases hd₂ with rfl | rfl <;>
      first | exact absurd rfl hne | exact hdisj | exact hdisj.symm
  noncrossing d₁ hd₁ d₂ hd₂ hcross := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd₁ hd₂
    rcases hd₁ with rfl | rfl <;> rcases hd₂ with rfl | rfl <;> omega
  interior_covered d hd x hbx hxe := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact ⟨c₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hcov.1 x hbx hxe⟩
    · exact ⟨c₁, Finset.mem_insert_self _ _, hcov.2 x hbx hxe⟩

private theorem capDiagramOfWeight_twoCapDisjoint (a b : ℤ) (hab : a + 1 < b) :
    capDiagramOfWeight (WeightFn.ofFinset {a, b}) =
      twoCapDiagram ⟨a, a + 1, by omega⟩ ⟨b, b + 1, by omega⟩
        (by rw [Finset.disjoint_left]; intro x hx₁ hx₂
            simp only [Cap.mem_endpoints] at hx₁ hx₂; omega)
        ⟨by dsimp; omega, by dsimp; omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩ := by
  set D := twoCapDiagram ⟨a, a + 1, by omega⟩ ⟨b, b + 1, by omega⟩ _ _ _
  have hs : D.startSet = {a, b} := by
    ext x; simp [CapDiagram.mem_startSet, D, twoCapDiagram, eq_comm]
  conv_lhs => rw [← hs]; exact capDiagramOfWeight_ofFinset_startSet D

private theorem capDiagramOfWeight_twoCapNested (a : ℤ) :
    capDiagramOfWeight (WeightFn.ofFinset {a, a + 1}) =
      twoCapDiagram ⟨a, a + 3, by omega⟩ ⟨a + 1, a + 2, by omega⟩
        (by rw [Finset.disjoint_left]; intro x hx₁ hx₂
            simp only [Cap.mem_endpoints] at hx₁ hx₂; omega)
        ⟨by dsimp; omega, by dsimp; omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩ := by
  set D := twoCapDiagram ⟨a, a + 3, by omega⟩ ⟨a + 1, a + 2, by omega⟩ _ _ _
  have hs : D.startSet = {a, a + 1} := by
    ext x; simp [CapDiagram.mem_startSet, D, twoCapDiagram, eq_comm]
  conv_lhs => rw [← hs]; exact capDiagramOfWeight_ofFinset_startSet D

private theorem pair_eq_pair_iff_of_lt {a b c d : ℤ} (hab : a < b) (hcd : c < d) :
    ({a, b} : Finset ℤ) = {c, d} ↔ a = c ∧ b = d := by
  rw [Finset.ext_iff]
  refine ⟨fun h ↦ ?_, fun ⟨rfl, rfl⟩ _ ↦ Iff.rfl⟩
  have ha := (h a).mp (by simp); have hb := (h b).mp (by simp); have hc := (h c).mpr (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc; omega

private theorem matches_twoFour_iff_of_lt {a b : ℤ} (hab : a < b) :
    (capDiagramOfWeight (WeightFn.ofFinset {a, b})).Matches (WeightFn.ofFinset {2, 4}) ↔
      ({a, b} : Finset ℤ) ∈ ({{1, 3}, {1, 4}, {1, 2}, {2, 4}, {2, 3}} : Finset (Finset ℤ)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton,
    pair_eq_pair_iff_of_lt hab (by omega : (1 : ℤ) < 3),
    pair_eq_pair_iff_of_lt hab (by omega : (1 : ℤ) < 4),
    pair_eq_pair_iff_of_lt hab (by omega : (1 : ℤ) < 2),
    pair_eq_pair_iff_of_lt hab (by omega : (2 : ℤ) < 4),
    pair_eq_pair_iff_of_lt hab (by omega : (2 : ℤ) < 3)]
  by_cases hsucc : b = a + 1
  · subst hsucc; rw [capDiagramOfWeight_twoCapNested, CapDiagram.matches_iff]
    simp only [twoCapDiagram, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
      forall_eq, WeightFn.ofFinset_apply, ne_eq, decide_eq_decide]; omega
  · rw [capDiagramOfWeight_twoCapDisjoint a b (by omega), CapDiagram.matches_iff]
    simp only [twoCapDiagram, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
      forall_eq, WeightFn.ofFinset_apply, ne_eq, decide_eq_decide]; omega

/-- Characterization of the matching set `♭ f` for `f = (2, 4)`. -/
theorem matchingSet_two_four_eq :
    (matchingSet (WeightFn.ofFinset {2, 4})).image (fun g ↦ g.1.supp) =
      {{1, 3}, {1, 4}, {1, 2}, {2, 4}, {2, 3}} := by
  set f := WeightFn.ofFinset ({2, 4} : Finset ℤ)
  have hf_atyp : f.atypicality = 2 := by rw [WeightFn.atypicality_ofFinset]; decide
  ext s; simp only [Finset.mem_image, mem_matchingSet]
  constructor
  · rintro ⟨g, hmatch, rfl⟩
    have hcard : g.1.supp.card = 2 := by rw [← WeightFn.atypicality_def, g.2, hf_atyp]
    obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp hcard
    have hpair : g.1.supp = {min a b, max a b} := by
      rw [heq]; rcases le_total a b with h | h
      · simp [min_eq_left h, max_eq_right h]
      · simp [min_eq_right h, max_eq_left h, Finset.pair_comm]
    have hg_eq : g.1 = WeightFn.ofFinset {min a b, max a b} := by
      rw [← hpair, WeightFn.ofFinset_supp]
    rw [hg_eq] at hmatch
    exact hpair ▸ (matches_twoFour_iff_of_lt (by omega : min a b < max a b)).mp hmatch
  · intro hs
    have hs_card : s.card = 2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide
    refine ⟨⟨WeightFn.ofFinset s, by rw [WeightFn.atypicality_ofFinset, hs_card, hf_atyp]⟩,
      ?_, WeightFn.supp_ofFinset s⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl <;>
      exact (matches_twoFour_iff_of_lt (by omega)).mpr (by decide)

/-- The matching set `♭ (2, 4)` has cardinality `5`. -/
theorem card_matchingSet_two_four :
    (matchingSet (WeightFn.ofFinset {2, 4})).card = 5 := by
  rw [← Finset.card_image_of_injOn (f := fun g ↦ g.1.supp) (fun g₁ _ g₂ _ h ↦ by
    dsimp only at h
    exact Subtype.ext (by rw [← g₁.1.ofFinset_supp, ← g₂.1.ofFinset_supp, h])),
    matchingSet_two_four_eq]
  decide

/-- Concrete check of `C_3 = 5` for 3-cap diagrams bounded on `[0, 5]`. -/
theorem card_capDiagramOnIcc_three :
    Nat.card {D : CapDiagram // D.caps.card = 3 ∧ D.BoundedOn 0 5} = 5 := by
  have h := card_capDiagramOnIcc 0 3
  have heq : (0 : ℤ) + 2 * (3 : ℕ) - 1 = 5 := by norm_num
  have hc2 : catalan 2 = 2 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, catalan_succ, Fin.sum_univ_two]; simp
  rw [heq] at h
  rw [h, show (3 : ℕ) = 2 + 1 from rfl, catalan_succ, Fin.sum_univ_three]; simp [hc2]

end Papers.arxiv_2509_10868
