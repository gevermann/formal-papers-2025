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
public import Papers.arxiv_2509_10868.BoundedCaps
public import Papers.arxiv_2509_10868.TallyAndMoves

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Catalan-Type Recursion for Matching Sets

Formalizes the first half of Subsection 2.3 (Equations `(2.6)`–`(2.7)`, `Lemma 2.4`, and
`Lemma 2.5`) of Ian M. Musson, *Catalan numbers and a conjecture on the maximum composition length
of a Kac module* (`arXiv:2509.10868`).

## Source correspondence

* `Lemma 2.4`: `barWeight`, `matchingSetHalf`, `matchingSetBarEquivHalf`,
  `card_matchingSetHalf_eq`.
* Eqs `(2.6)`–`(2.7)`: `matchingSetAt`, `leftSplitWeight`,
  `rightSplitWeight`, `matchingSetStrictlyBounded`.
* `Lemma 2.5` (`\label{V9}`, repaired): `matchingSetAtEquivSplit`, `card_matchingSetAt_eq`,
  `matchingSetAt_nonempty`.

## Formalization Notes

* Equation `(2.7)` and `Lemma 2.5`: the right-hand split weight
  `f_{R,i}` is defined on the open interval `(b, a_r)` (excluding `a_r`), and the second factor in
  `Lemma 2.5` is restricted to matching diagrams strictly bounded inside `(b, a_r)`.
-/

public section

namespace Papers.arxiv_2509_10868

open Finset

/-! ### Private cap-diagram block splicing and contraction -/

private def expandBlk (l : ℤ) (k : ℕ) (y : ℤ) : ℤ :=
  if y < l then y else y + 2 * (k : ℤ)

private def contractBlk (l : ℤ) (k : ℕ) (y : ℤ) : ℤ :=
  if y < l then y else y - 2 * (k : ℤ)

private theorem expandBlk_strictMono (l : ℤ) (k : ℕ) : StrictMono (expandBlk l k) := by
  intro x y hxy; dsimp only [expandBlk]; split_ifs <;> omega

private theorem expandBlk_of_lt {l : ℤ} {k : ℕ} {y : ℤ} (h : y < l) :
    expandBlk l k y = y := by simp [expandBlk, h]

private theorem expandBlk_of_ge {l : ℤ} {k : ℕ} {y : ℤ} (h : l ≤ y) :
    expandBlk l k y = y + 2 * (k : ℤ) := by
  simp [expandBlk, not_lt.mpr h]

private theorem contractBlk_expandBlk (l : ℤ) (k : ℕ) (y : ℤ) :
    contractBlk l k (expandBlk l k y) = y := by
  dsimp only [expandBlk, contractBlk]; split_ifs <;> omega

private theorem expandBlk_contractBlk {l : ℤ} {k : ℕ} {y : ℤ}
    (hy : y < l ∨ l + 2 * (k : ℤ) ≤ y) :
    expandBlk l k (contractBlk l k y) = y := by
  dsimp only [expandBlk, contractBlk]; split_ifs <;> omega

private theorem expandBlk_not_mem_Icc (l : ℤ) (k : ℕ) (y : ℤ) :
    expandBlk l k y < l ∨ l + 2 * (k : ℤ) ≤ expandBlk l k y := by
  dsimp only [expandBlk]; split_ifs <;> omega

private def expandCapBlk (l : ℤ) (k : ℕ) (c : Cap) : Cap :=
  ⟨expandBlk l k c.b, expandBlk l k c.e, expandBlk_strictMono l k c.lt⟩

private def contractCapBlk (l : ℤ) (k : ℕ) (c : Cap)
    (hb : c.b < l) (he : c.e < l ∨ l + 2 * (k : ℤ) ≤ c.e) : Cap :=
  ⟨contractBlk l k c.b, contractBlk l k c.e, by
    have := c.lt; dsimp only [contractBlk]; split_ifs <;> omega⟩

private theorem expandCapBlk_inj (l : ℤ) (k : ℕ) : Function.Injective (expandCapBlk l k) := by
  intro c₁ c₂ h
  exact Cap.ext ((expandBlk_strictMono l k).injective (congrArg Cap.b h))
    ((expandBlk_strictMono l k).injective (congrArg Cap.e h))

/-- Splice a left cap diagram `DL` (all starts `< l`) with a middle cap diagram `DM` whose
support equals `Icc l (l + 2*k - 1)`, expanding coordinates `≥ l` of `DL` by `2 * k`. -/
private def spliceDiagram (l : ℤ) (k : ℕ) (DL DM : CapDiagram)
    (hL : ∀ c ∈ DL.caps, c.b < l)
    (hM : DM.supportSet = Finset.Icc l (l + 2 * (k : ℤ) - 1)) : CapDiagram where
  caps := DM.caps ∪ DL.caps.image (expandCapBlk l k)
  disjoint_endpoints := by
    intro c₁ hc₁ c₂ hc₂ hne
    have hdisj_LM : ∀ d₁ ∈ DM.caps, ∀ d₂ ∈ DL.caps,
        Disjoint d₁.endpoints (expandCapBlk l k d₂).endpoints := by
      intro d₁ hd₁ d₂ _
      have hb₁ : d₁.b ∈ Finset.Icc l (l + 2 * (k : ℤ) - 1) :=
        hM ▸ CapDiagram.mem_supportSet.mpr ⟨d₁, hd₁, Or.inl rfl⟩
      have he₁ : d₁.e ∈ Finset.Icc l (l + 2 * (k : ℤ) - 1) :=
        hM ▸ CapDiagram.mem_supportSet.mpr ⟨d₁, hd₁, Or.inr rfl⟩
      rw [Finset.mem_Icc] at hb₁ he₁
      rw [Finset.disjoint_left]; intro x hx₁ hx₂
      simp only [Cap.mem_endpoints, expandCapBlk] at hx₁ hx₂
      have hnb := expandBlk_not_mem_Icc l k d₂.b
      have hne' := expandBlk_not_mem_Icc l k d₂.e
      omega
    rcases Finset.mem_union.mp hc₁ with h₁ | h₁ <;>
      rcases Finset.mem_union.mp hc₂ with h₂ | h₂
    · exact DM.disjoint_endpoints c₁ h₁ c₂ h₂ hne
    · obtain ⟨d₂, hd₂, rfl⟩ := Finset.mem_image.mp h₂; exact hdisj_LM c₁ h₁ d₂ hd₂
    · obtain ⟨d₁, hd₁, rfl⟩ := Finset.mem_image.mp h₁; exact (hdisj_LM c₂ h₂ d₁ hd₁).symm
    · obtain ⟨d₁, hd₁, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨d₂, hd₂, rfl⟩ := Finset.mem_image.mp h₂
      have hdisj := Finset.disjoint_left.mp
        (DL.disjoint_endpoints d₁ hd₁ d₂ hd₂ fun h => hne (congrArg _ h))
      rw [Finset.disjoint_left]; intro x hx₁ hx₂
      simp only [expandCapBlk, Cap.mem_endpoints] at hx₁ hx₂
      rcases hx₁ with rfl | rfl <;> rcases hx₂ with hx | hx <;>
        have heq := (expandBlk_strictMono l k).injective hx
      · exact hdisj (Cap.mem_endpoints.mpr (Or.inl rfl)) (Cap.mem_endpoints.mpr (Or.inl heq))
      · exact hdisj (Cap.mem_endpoints.mpr (Or.inl rfl)) (Cap.mem_endpoints.mpr (Or.inr heq))
      · exact hdisj (Cap.mem_endpoints.mpr (Or.inr rfl)) (Cap.mem_endpoints.mpr (Or.inl heq))
      · exact hdisj (Cap.mem_endpoints.mpr (Or.inr rfl)) (Cap.mem_endpoints.mpr (Or.inr heq))
  noncrossing := by
    intro c₁ hc₁ c₂ hc₂ ⟨h1, h2, h3⟩
    rcases Finset.mem_union.mp hc₁ with h₁ | h₁ <;>
      rcases Finset.mem_union.mp hc₂ with h₂ | h₂
    · exact DM.noncrossing c₁ h₁ c₂ h₂ ⟨h1, h2, h3⟩
    · obtain ⟨d₂, hd₂, rfl⟩ := Finset.mem_image.mp h₂
      have hb₁ := Finset.mem_Icc.mp (hM ▸ CapDiagram.mem_supportSet.mpr ⟨c₁, h₁, Or.inl rfl⟩)
      have hb₂ := hL d₂ hd₂
      simp only [expandCapBlk, expandBlk_of_lt hb₂] at h1; omega
    · obtain ⟨d₁, hd₁, rfl⟩ := Finset.mem_image.mp h₁
      have hb₂ := Finset.mem_Icc.mp (hM ▸ CapDiagram.mem_supportSet.mpr ⟨c₂, h₂, Or.inl rfl⟩)
      have he₂ := Finset.mem_Icc.mp (hM ▸ CapDiagram.mem_supportSet.mpr ⟨c₂, h₂, Or.inr rfl⟩)
      have hne₁ := expandBlk_not_mem_Icc l k d₁.e
      simp only [expandCapBlk] at h2 h3; omega
    · obtain ⟨d₁, hd₁, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨d₂, hd₂, rfl⟩ := Finset.mem_image.mp h₂
      simp only [expandCapBlk] at h1 h2 h3
      have hs := expandBlk_strictMono l k
      exact DL.noncrossing d₁ hd₁ d₂ hd₂
        ⟨hs.lt_iff_lt.mp h1, hs.lt_iff_lt.mp h2, hs.lt_iff_lt.mp h3⟩
  interior_covered := by
    intro c hc x hbx hxe
    rcases Finset.mem_union.mp hc with hM_c | hL_c
    · obtain ⟨c', hc', hcov⟩ := DM.interior_covered c hM_c x hbx hxe
      exact ⟨c', Finset.mem_union_left _ hc', hcov⟩
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hL_c
      by_cases hxM : l ≤ x ∧ x ≤ l + 2 * (k : ℤ) - 1
      · have hx_sup : x ∈ DM.supportSet := hM ▸ Finset.mem_Icc.mpr hxM
        obtain ⟨c', hc', hcov⟩ := CapDiagram.mem_supportSet.mp hx_sup
        exact ⟨c', Finset.mem_union_left _ hc', hcov⟩
      · have hxout : x < l ∨ l + 2 * (k : ℤ) ≤ x := by omega
        have hx_eq : expandBlk l k (contractBlk l k x) = x := expandBlk_contractBlk hxout
        have hs := expandBlk_strictMono l k
        simp only [expandCapBlk] at hbx hxe
        rw [← hx_eq] at hbx hxe
        obtain ⟨d', hd', hcov⟩ := DL.interior_covered d hd (contractBlk l k x)
          (hs.lt_iff_lt.mp hbx) (hs.lt_iff_lt.mp hxe)
        refine ⟨expandCapBlk l k d', Finset.mem_union_right _ (Finset.mem_image_of_mem _ hd'), ?_⟩
        rcases hcov with h1 | h2
        · exact Or.inl (by rw [← hx_eq, h1]; rfl)
        · exact Or.inr (by rw [← hx_eq, h2]; rfl)

private theorem startSet_spliceDiagram (l : ℤ) (k : ℕ) (DL DM : CapDiagram)
    (hL : ∀ c ∈ DL.caps, c.b < l)
    (hM : DM.supportSet = Finset.Icc l (l + 2 * (k : ℤ) - 1)) :
    (spliceDiagram l k DL DM hL hM).startSet = DM.startSet ∪ DL.startSet := by
  ext x
  simp only [CapDiagram.mem_startSet, spliceDiagram, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨c, hc | ⟨d, hd, rfl⟩, rfl⟩
    · exact Or.inl ⟨c, hc, rfl⟩
    · exact Or.inr ⟨d, hd, (expandBlk_of_lt (hL d hd)).symm⟩
  · rintro (⟨c, hc, rfl⟩ | ⟨d, hd, rfl⟩)
    · exact ⟨c, Or.inl hc, rfl⟩
    · exact ⟨expandCapBlk l k d, Or.inr ⟨d, hd, rfl⟩, expandBlk_of_lt (hL d hd)⟩

/-- Extract the left and middle cap diagrams from a cap diagram `D` whose caps all start
strictly below `l` or lie inside `Icc l (l + 2*k - 1)`, with every point of that interval
covered by caps inside it. -/
private theorem splitDiagram (l : ℤ) (k : ℕ) (D : CapDiagram)
    (hsplit : ∀ c ∈ D.caps,
      (l ≤ c.b ∧ c.e ≤ l + 2 * (k : ℤ) - 1) ∨
        (c.b < l ∧ (c.e < l ∨ l + 2 * (k : ℤ) ≤ c.e)))
    (hcovM : ∀ x ∈ Finset.Icc l (l + 2 * (k : ℤ) - 1),
      ∃ c ∈ D.caps, l ≤ c.b ∧ c.e ≤ l + 2 * (k : ℤ) - 1 ∧ (x = c.b ∨ x = c.e)) :
    ∃ (DL DM : CapDiagram) (hL : ∀ c ∈ DL.caps, c.b < l)
      (hM : DM.supportSet = Finset.Icc l (l + 2 * (k : ℤ) - 1)),
      DM.caps = D.caps.filter (fun c => l ≤ c.b ∧ c.e ≤ l + 2 * (k : ℤ) - 1) ∧
      D = spliceDiagram l k DL DM hL hM := by
  set capsM := D.caps.filter (fun c => l ≤ c.b ∧ c.e ≤ l + 2 * (k : ℤ) - 1)
  set capsL0 := D.caps.filter (fun c => c.b < l)
  have hcapsL0 : ∀ c ∈ capsL0, c.b < l ∧ (c.e < l ∨ l + 2 * (k : ℤ) ≤ c.e) := by
    intro c hc
    rw [Finset.mem_filter] at hc
    rcases hsplit c hc.1 with h1 | h2
    · omega
    · exact h2
  let DM : CapDiagram :=
    { caps := capsM
      disjoint_endpoints := fun c₁ hc₁ c₂ hc₂ hne =>
        D.disjoint_endpoints c₁ (Finset.mem_filter.mp hc₁).1 c₂ (Finset.mem_filter.mp hc₂).1 hne
      noncrossing := fun c₁ hc₁ c₂ hc₂ hcr =>
        D.noncrossing c₁ (Finset.mem_filter.mp hc₁).1 c₂ (Finset.mem_filter.mp hc₂).1 hcr
      interior_covered := fun c hc x hbx hxe => by
        have hcb := (Finset.mem_filter.mp hc).2
        obtain ⟨c', hc', h1, h2, hcov⟩ := hcovM x (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        exact ⟨c', Finset.mem_filter.mpr ⟨hc', h1, h2⟩, hcov⟩ }
  have hM : DM.supportSet = Finset.Icc l (l + 2 * (k : ℤ) - 1) := by
    ext x; simp only [CapDiagram.mem_supportSet, DM, capsM, Finset.mem_filter]
    constructor
    · rintro ⟨c, ⟨_, hb, he⟩, rfl | rfl⟩ <;> exact Finset.mem_Icc.mpr ⟨by have := c.lt; omega,
        by have := c.lt; omega⟩
    · intro hx; obtain ⟨c, hc, h1, h2, hcov⟩ := hcovM x hx
      exact ⟨c, ⟨hc, h1, h2⟩, hcov⟩
  let fC : {c // c ∈ capsL0} → Cap := fun c =>
    contractCapBlk l k c.1 (hcapsL0 c.1 c.2).1 (hcapsL0 c.1 c.2).2
  have hfC_exp : ∀ c : {c // c ∈ capsL0}, expandCapBlk l k (fC c) = c.1 := fun c => by
    have hc := hcapsL0 c.1 c.2
    exact Cap.ext (expandBlk_contractBlk (Or.inl hc.1)) (expandBlk_contractBlk hc.2)
  set capsL := capsL0.attach.image fC
  have hmemL : ∀ d, d ∈ capsL ↔ ∃ c ∈ capsL0, expandCapBlk l k d = c := by
    intro d; simp only [capsL, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨c, hc, rfl⟩; exact ⟨c, hc, hfC_exp ⟨c, hc⟩⟩
    · rintro ⟨c, hc, hce⟩
      refine ⟨c, hc, expandCapBlk_inj l k ?_⟩
      rw [hfC_exp ⟨c, hc⟩, hce]
  have hL : ∀ d ∈ capsL, d.b < l := by
    intro d hd; obtain ⟨c, hc, hce⟩ := (hmemL d).mp hd
    have hcb : c.b < l := (hcapsL0 c hc).1
    have hdb : expandBlk l k d.b = c.b := congrArg Cap.b hce
    dsimp only [expandBlk] at hdb; split_ifs at hdb <;> omega
  let DL : CapDiagram :=
    { caps := capsL
      disjoint_endpoints := fun d₁ hd₁ d₂ hd₂ hne => by
        obtain ⟨c₁, hc₁, rfl⟩ := (hmemL d₁).mp hd₁
        obtain ⟨c₂, hc₂, rfl⟩ := (hmemL d₂).mp hd₂
        have hdisj := Finset.disjoint_left.mp
          (D.disjoint_endpoints _ (Finset.mem_filter.mp hc₁).1 _ (Finset.mem_filter.mp hc₂).1
            (fun h => hne (expandCapBlk_inj l k h)))
        rw [Finset.disjoint_left]; intro x hx₁ hx₂
        simp only [Cap.mem_endpoints] at hx₁ hx₂
        have h1 : expandBlk l k x ∈ (expandCapBlk l k d₁).endpoints := by
          simp only [Cap.mem_endpoints, expandCapBlk]; rcases hx₁ with rfl | rfl <;> simp
        have h2 : expandBlk l k x ∈ (expandCapBlk l k d₂).endpoints := by
          simp only [Cap.mem_endpoints, expandCapBlk]; rcases hx₂ with rfl | rfl <;> simp
        exact hdisj h1 h2
      noncrossing := fun d₁ hd₁ d₂ hd₂ ⟨h1, h2, h3⟩ => by
        obtain ⟨c₁, hc₁, rfl⟩ := (hmemL d₁).mp hd₁
        obtain ⟨c₂, hc₂, rfl⟩ := (hmemL d₂).mp hd₂
        have hs := expandBlk_strictMono l k
        exact D.noncrossing _ (Finset.mem_filter.mp hc₁).1 _ (Finset.mem_filter.mp hc₂).1
          ⟨hs h1, hs h2, hs h3⟩
      interior_covered := fun d hd x hbx hxe => by
        obtain ⟨c, hc, hce⟩ := (hmemL d).mp hd
        have hs := expandBlk_strictMono l k
        have hbx' : c.b < expandBlk l k x := hce ▸ hs hbx
        have hxe' : expandBlk l k x < c.e := hce ▸ hs hxe
        obtain ⟨c', hc', hcov⟩ := D.interior_covered c (Finset.mem_filter.mp hc).1
          (expandBlk l k x) hbx' hxe'
        have hc'L : c' ∈ capsL0 := by
          rw [Finset.mem_filter]; refine ⟨hc', ?_⟩
          rcases hsplit c' hc' with hM' | hL'
          · exfalso; have hnot := expandBlk_not_mem_Icc l k x
            rcases hcov with h1 | h1 <;> have := c'.lt <;> omega
          · exact hL'.1
        refine ⟨fC ⟨c', hc'L⟩, (hmemL _).mpr ⟨c', hc'L, hfC_exp ⟨c', hc'L⟩⟩, ?_⟩
        have hcb_eq : expandBlk l k (fC ⟨c', hc'L⟩).b = c'.b :=
          congrArg Cap.b (hfC_exp ⟨c', hc'L⟩)
        have hce_eq : expandBlk l k (fC ⟨c', hc'L⟩).e = c'.e :=
          congrArg Cap.e (hfC_exp ⟨c', hc'L⟩)
        rcases hcov with h1 | h2
        · exact Or.inl (hs.injective (h1.trans hcb_eq.symm))
        · exact Or.inr (hs.injective (h2.trans hce_eq.symm)) }
  refine ⟨DL, DM, hL, hM, rfl, ?_⟩
  apply CapDiagram.ext; ext c
  simp only [spliceDiagram, DM, DL, capsM, Finset.mem_union, Finset.mem_filter, Finset.mem_image]
  constructor
  · intro hc
    rcases hsplit c hc with h1 | h2
    · exact Or.inl ⟨hc, h1⟩
    · have hcL : c ∈ capsL0 := Finset.mem_filter.mpr ⟨hc, h2.1⟩
      exact Or.inr ⟨fC ⟨c, hcL⟩, (hmemL _).mpr ⟨c, hcL, hfC_exp ⟨c, hcL⟩⟩, hfC_exp ⟨c, hcL⟩⟩
  · rintro (⟨hc, _⟩ | ⟨d, hd, rfl⟩)
    · exact hc
    · obtain ⟨c', hc', hce⟩ := (hmemL d).mp hd
      exact hce ▸ (Finset.mem_filter.mp hc').1

/-! ### `barWeight`, `matchingSetHalf`, and `Lemma 2.4` -/

/-- The reduced weight `\bar f ∈ F_{r-1}` obtained by removing the rightmost `×`-coordinate `a_r`
of `f`. -/
noncomputable def barWeight (f : WeightFn) (hr : 0 < f.atypicality) : WeightFn :=
  deleteCross f (f.maxCross hr)

theorem barWeight_def (f : WeightFn) (hr : 0 < f.atypicality) :
    barWeight f hr = deleteCross f (f.maxCross hr) := by rfl

@[simp]
theorem barWeight_apply (f : WeightFn) (hr : 0 < f.atypicality) (x : ℤ) :
    barWeight f hr x = if x = f.maxCross hr then false else f x := by
  rw [barWeight_def, deleteCross_apply]

@[simp]
theorem supp_barWeight (f : WeightFn) (hr : 0 < f.atypicality) :
    (barWeight f hr).supp = f.supp.erase (f.maxCross hr) := by
  rw [barWeight_def, supp_deleteCross]

@[simp]
theorem atypicality_barWeight (f : WeightFn) (hr : 0 < f.atypicality) :
    (barWeight f hr).atypicality = f.atypicality - 1 := by
  rw [WeightFn.atypicality_def, supp_barWeight,
    Finset.card_erase_of_mem (f.maxCross_mem_supp hr), WeightFn.atypicality_def]

theorem barWeight_shift (c : ℤ) (f : WeightFn) (hr : 0 < f.atypicality)
    (hr' : 0 < (f.shift c).atypicality := by simpa using hr) :
    barWeight (f.shift c) hr' = (barWeight f hr).shift c := by
  ext x
  simp only [barWeight_apply, WeightFn.shift_apply, WeightFn.maxCross_shift c f hr hr']
  have hiff : x - c = f.maxCross hr ↔ x = f.maxCross hr + c := by omega
  by_cases hx : x = f.maxCross hr + c <;> simp [hx, hiff]

private theorem barWeight_eq_false_of_ge {f : WeightFn} (hr : 0 < f.atypicality) {x : ℤ}
    (hx : f.maxCross hr ≤ x) : barWeight f hr x = false := by
  rw [barWeight_apply]
  split_ifs with h
  · rfl
  · by_contra hne
    have hmem : x ∈ f.supp := WeightFn.mem_supp.mpr (Bool.eq_true_of_not_eq_false hne)
    have hle := WeightFn.le_maxCross_of_mem_supp hr hmem
    omega

private theorem eq_false_of_gt_maxCross {f : WeightFn} (hr : 0 < f.atypicality) {x : ℤ}
    (hx : f.maxCross hr < x) : f x = false := by
  by_contra hne
  have hle := WeightFn.le_maxCross_of_mem_supp hr
    (WeightFn.mem_supp.mpr (Bool.eq_true_of_not_eq_false hne))
  omega

/-- The subset `♭_{1/2} f ⊆ ♭ f` of matching weights whose greedy cap diagram contains the
unit cap `(a_r, a_r + 1)`. -/
noncomputable def matchingSetHalf (f : WeightFn) (hr : 0 < f.atypicality) :
    Finset (WeightFn.OfRank f.atypicality) := by
  classical
  exact (matchingSet f).filter fun g =>
    (⟨f.maxCross hr, f.maxCross hr + 1, by omega⟩ : Cap) ∈ (capDiagramOfWeight g.1).caps

theorem matchingSetHalf_def (f : WeightFn) (hr : 0 < f.atypicality) :
    matchingSetHalf f hr = by
      classical
      exact (matchingSet f).filter fun g =>
        (⟨f.maxCross hr, f.maxCross hr + 1, by omega⟩ : Cap) ∈ (capDiagramOfWeight g.1).caps := by
  rfl

@[simp]
theorem mem_matchingSetHalf {f : WeightFn} {hr : 0 < f.atypicality}
    {g : WeightFn.OfRank f.atypicality} :
    g ∈ matchingSetHalf f hr ↔
      g ∈ matchingSet f ∧
        (⟨f.maxCross hr, f.maxCross hr + 1, by omega⟩ : Cap) ∈ (capDiagramOfWeight g.1).caps := by
  classical
  simp [matchingSetHalf]

theorem matchingSetHalf_subset_matchingSet (f : WeightFn) (hr : 0 < f.atypicality) :
    matchingSetHalf f hr ⊆ matchingSet f :=
  fun _ hg => (mem_matchingSetHalf.mp hg).1

theorem mem_matchingSetHalf_iff_maxCross_mem_supp {f : WeightFn} {hr : 0 < f.atypicality}
    {g : WeightFn.OfRank f.atypicality} (hg : g ∈ matchingSet f) :
    g ∈ matchingSetHalf f hr ↔ f.maxCross hr ∈ g.1.supp := by
  rw [mem_matchingSetHalf]
  refine ⟨fun h => ?_, fun hmem => ⟨hg, ?_⟩⟩
  · rw [← startSet_capDiagramOfWeight g.1, CapDiagram.mem_startSet]
    exact ⟨⟨f.maxCross hr, f.maxCross hr + 1, by omega⟩, h.2, rfl⟩
  · rw [← startSet_capDiagramOfWeight g.1, CapDiagram.mem_startSet] at hmem
    obtain ⟨c, hc, hcb⟩ := hmem
    have hce : c.e = f.maxCross hr + 1 := by
      by_contra hne
      have hgt : f.maxCross hr + 1 < c.e := by have := c.lt; omega
      rcases (capDiagramOfWeight_end_minimal hc).2 (f.maxCross hr + 1) (by omega) hgt with
        hsupp | ⟨c', hc', hcb', _⟩
      · have := mem_supp_le_maxCross_of_mem_matchingSet hr hg hsupp; omega
      · have hmem' : c'.b ∈ g.1.supp :=
          startSet_capDiagramOfWeight g.1 ▸ CapDiagram.mem_startSet.mpr ⟨c', hc', rfl⟩
        have := mem_supp_le_maxCross_of_mem_matchingSet hr hg hmem'; omega
    have hceq : c = ⟨f.maxCross hr, f.maxCross hr + 1, by omega⟩ := Cap.ext hcb hce
    exact hceq ▸ hc

theorem matchingSetHalf_shift_card (c : ℤ) (f : WeightFn) (hr : 0 < f.atypicality)
    (hr' : 0 < (f.shift c).atypicality := by simpa using hr) :
    (matchingSetHalf (f.shift c) hr').card = (matchingSetHalf f hr).card := by
  refine Finset.card_bij (fun g _ =>
      ⟨g.1.shift (-c), by rw [WeightFn.atypicality_shift, g.2, WeightFn.atypicality_shift]⟩)
    ?_ ?_ ?_
  · intro g hg
    obtain ⟨hgm, hcap⟩ := mem_matchingSetHalf.mp hg
    have hg' : (⟨g.1.shift (-c), by
        rw [WeightFn.atypicality_shift, g.2, WeightFn.atypicality_shift]⟩ :
        WeightFn.OfRank f.atypicality) ∈ matchingSet f := by
      rw [mem_matchingSet, capDiagramOfWeight_shift]
      have hm := mem_matchingSet.mp hgm
      rwa [← CapDiagram.matches_shift_iff (-c), WeightFn.shift_shift, add_neg_cancel,
        WeightFn.shift_zero] at hm
    rw [mem_matchingSetHalf_iff_maxCross_mem_supp hg']
    have hmem : (f.shift c).maxCross hr' ∈ g.1.supp :=
      (mem_matchingSetHalf_iff_maxCross_mem_supp hgm).mp hg
    rw [WeightFn.maxCross_shift c f hr hr'] at hmem
    rw [WeightFn.supp_shift, Finset.mem_map]
    exact ⟨f.maxCross hr + c, hmem, by dsimp; omega⟩
  · intro g₁ _ g₂ _ h
    apply Subtype.ext; ext x
    have hx := congrArg (fun (w : WeightFn.OfRank f.atypicality) => w.1 (x - c)) h
    simpa [WeightFn.shift_apply] using hx
  · intro g hg
    have hgm := (mem_matchingSetHalf.mp hg).1
    have hmem : f.maxCross hr ∈ g.1.supp := (mem_matchingSetHalf_iff_maxCross_mem_supp hgm).mp hg
    let g' : WeightFn.OfRank (f.shift c).atypicality :=
      ⟨g.1.shift c, by rw [WeightFn.atypicality_shift, g.2, WeightFn.atypicality_shift]⟩
    have hg'm : g' ∈ matchingSet (f.shift c) := by
      rw [mem_matchingSet, capDiagramOfWeight_shift, CapDiagram.matches_shift_iff]
      exact mem_matchingSet.mp hgm
    refine ⟨g', (mem_matchingSetHalf_iff_maxCross_mem_supp hg'm).mpr ?_, ?_⟩
    · rw [WeightFn.maxCross_shift c f hr hr', WeightFn.supp_shift, Finset.mem_map]
      exact ⟨f.maxCross hr, hmem, rfl⟩
    · apply Subtype.ext; ext x; simp [g']

private def unitCapDiagram (a : ℤ) : CapDiagram where
  caps := {⟨a, a + 1, by omega⟩}
  disjoint_endpoints c₁ hc₁ c₂ hc₂ hne := by
    rw [Finset.mem_singleton] at hc₁ hc₂; exact absurd (hc₁.trans hc₂.symm) hne
  noncrossing c₁ hc₁ c₂ hc₂ h := by
    rw [Finset.mem_singleton] at hc₁ hc₂; subst hc₁; subst hc₂; omega
  interior_covered c hc x h1 h2 := by
    rw [Finset.mem_singleton] at hc; subst hc; dsimp at h1 h2; omega

private theorem supportSet_unitCapDiagram (a : ℤ) :
    (unitCapDiagram a).supportSet = Finset.Icc a (a + 2 * ((1 : ℕ) : ℤ) - 1) := by
  ext x; simp only [CapDiagram.mem_supportSet, unitCapDiagram, Finset.mem_singleton,
    exists_eq_left, Finset.mem_Icc]; omega

private theorem startSet_unitCapDiagram (a : ℤ) : (unitCapDiagram a).startSet = {a} := by
  ext x; simp [CapDiagram.mem_startSet, unitCapDiagram, eq_comm]

private theorem cap_b_lt_maxCross_of_mem_matchingSet_barWeight {f : WeightFn}
    (hr : 0 < f.atypicality) {g : WeightFn.OfRank (barWeight f hr).atypicality}
    (hg : g ∈ matchingSet (barWeight f hr)) {c : Cap}
    (hc : c ∈ (capDiagramOfWeight g.1).caps) : c.b < f.maxCross hr := by
  by_contra! hge
  have h1 := barWeight_eq_false_of_ge hr hge
  have h2 := barWeight_eq_false_of_ge hr (le_trans hge (le_of_lt c.lt))
  exact CapDiagram.matches_iff.mp (mem_matchingSet.mp hg) c hc (h1.trans h2.symm)

/-- `Lemma 2.4`: bijection `♭ \bar f ≃ ♭_{1/2} f` inserting/deleting `a_r`. -/
noncomputable def matchingSetBarEquivHalf (f : WeightFn) (hr : 0 < f.atypicality) :
    {g // g ∈ matchingSet (barWeight f hr)} ≃ {h // h ∈ matchingSetHalf f hr} where
  toFun g :=
    let a := f.maxCross hr
    let DL := capDiagramOfWeight g.1.1
    have hL : ∀ c ∈ DL.caps, c.b < a := fun c hc =>
      cap_b_lt_maxCross_of_mem_matchingSet_barWeight hr g.2 hc
    have ha_not : a ∉ g.1.1.supp := by
      intro hmem
      rw [← startSet_capDiagramOfWeight g.1.1, CapDiagram.mem_startSet] at hmem
      obtain ⟨c, hc, hcb⟩ := hmem; have := hL c hc; omega
    let D := spliceDiagram a 1 DL (unitCapDiagram a) hL (supportSet_unitCapDiagram a)
    have hD_start : D.startSet = (insertCross g.1.1 a).supp := by
      rw [startSet_spliceDiagram, startSet_unitCapDiagram, startSet_capDiagramOfWeight,
        supp_insertCross, Finset.singleton_union]
    have hcap_eq : capDiagramOfWeight (insertCross g.1.1 a) = D := by
      rw [← WeightFn.ofFinset_supp (insertCross g.1.1 a), ← hD_start,
        capDiagramOfWeight_ofFinset_startSet]
    have hrank : (insertCross g.1.1 a).atypicality = f.atypicality := by
      rw [WeightFn.atypicality_def, supp_insertCross, Finset.card_insert_of_notMem ha_not,
        ← WeightFn.atypicality_def, g.1.2, atypicality_barWeight]; omega
    have hmatch : D.Matches f := by
      rw [CapDiagram.matches_iff]; intro c hc
      rcases Finset.mem_union.mp hc with hM | hL'
      · simp only [unitCapDiagram, Finset.mem_singleton] at hM; subst hM
        dsimp only
        rw [WeightFn.maxCross_eq_true f hr, eq_false_of_gt_maxCross hr (x := a + 1) (by omega)]
        decide
      · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hL'
        have hdm := CapDiagram.matches_iff.mp (mem_matchingSet.mp g.2) d hd
        have hdb : d.b < a := hL d hd
        simp only [expandCapBlk, expandBlk_of_lt hdb]
        have hfb : f d.b = barWeight f hr d.b := by
          rw [barWeight_apply, ite_eq_right_iff.mpr (fun h => by omega)]
        rw [hfb]
        by_cases hde : d.e < a
        · rw [expandBlk_of_lt hde]
          have hfe : f d.e = barWeight f hr d.e := by
            rw [barWeight_apply, ite_eq_right_iff.mpr (fun h => by omega)]
          rwa [hfe]
        · have hge : a ≤ d.e := by omega
          rw [expandBlk_of_ge hge, eq_false_of_gt_maxCross hr (x := d.e + 2 * (1 : ℕ)) (by omega),
            ← barWeight_eq_false_of_ge hr hge]
          exact hdm
    ⟨⟨insertCross g.1.1 a, hrank⟩, mem_matchingSetHalf.mpr
      ⟨mem_matchingSet.mpr (hcap_eq ▸ hmatch), by
        rw [hcap_eq]; exact Finset.mem_union_left _ (Finset.mem_singleton_self _)⟩⟩
  invFun h :=
    let a := f.maxCross hr
    let D := capDiagramOfWeight h.1.1
    let c₀ : Cap := ⟨a, a + 1, by omega⟩
    have hcap0 : c₀ ∈ D.caps := (mem_matchingSetHalf.mp h.2).2
    have hle_a : ∀ c ∈ D.caps, c.b ≤ a := fun c hc =>
      mem_supp_le_maxCross_of_mem_matchingSet hr (mem_matchingSetHalf.mp h.2).1
        (startSet_capDiagramOfWeight h.1.1 ▸ CapDiagram.mem_startSet.mpr ⟨c, hc, rfl⟩)
    have hsplit : ∀ c ∈ D.caps,
        (a ≤ c.b ∧ c.e ≤ a + 2 * ((1 : ℕ) : ℤ) - 1) ∨
          (c.b < a ∧ (c.e < a ∨ a + 2 * ((1 : ℕ) : ℤ) ≤ c.e)) := by
      intro c hc
      by_cases hceq : c = c₀
      · subst hceq; exact Or.inl ⟨le_rfl, by dsimp [c₀]; omega⟩
      · right
        have hdisj := Finset.disjoint_left.mp (D.disjoint_endpoints c hc c₀ hcap0 hceq)
        have hcb_ne_a : c.b ≠ a := fun hb =>
          hdisj (Cap.mem_endpoints.mpr (Or.inl rfl)) (Cap.mem_endpoints.mpr (Or.inl hb))
        have hce_ne_a : c.e ≠ a := fun he =>
          hdisj (Cap.mem_endpoints.mpr (Or.inr rfl)) (Cap.mem_endpoints.mpr (Or.inl he))
        have hce_ne_a1 : c.e ≠ a + 1 := fun he =>
          hdisj (Cap.mem_endpoints.mpr (Or.inr rfl)) (Cap.mem_endpoints.mpr (Or.inr he))
        have hle := hle_a c hc
        omega
    have hcovM : ∀ x ∈ Finset.Icc a (a + 2 * ((1 : ℕ) : ℤ) - 1),
        ∃ c ∈ D.caps, a ≤ c.b ∧ c.e ≤ a + 2 * ((1 : ℕ) : ℤ) - 1 ∧ (x = c.b ∨ x = c.e) := by
      intro x hx; rw [Finset.mem_Icc] at hx
      exact ⟨c₀, hcap0, le_rfl, by dsimp [c₀]; omega, by dsimp [c₀]; omega⟩
    have hbar_match : (capDiagramOfWeight (deleteCross h.1.1 a)).Matches (barWeight f hr) := by
      obtain ⟨DL, DM, hL, hM, hDMcaps, hDeq⟩ := splitDiagram a 1 D hsplit hcovM
      have hDM_eq : DM.caps = {c₀} := by
        ext c; rw [hDMcaps, Finset.mem_filter, Finset.mem_singleton]
        refine ⟨fun ⟨hc, h1, h2⟩ => ?_, fun h => h ▸ ⟨hcap0, le_rfl, by dsimp [c₀]; omega⟩⟩
        have hle := hle_a c hc; have := c.lt; exact Cap.ext (by dsimp [c₀]; omega)
          (by dsimp [c₀]; omega)
      have hDM_start : DM.startSet = {a} := by
        ext x; simp [CapDiagram.mem_startSet, hDM_eq, c₀, eq_comm]
      have hDL_start : DL.startSet = (deleteCross h.1.1 a).supp := by
        have hst : D.startSet = insert a DL.startSet := by
          rw [hDeq, startSet_spliceDiagram, hDM_start, Finset.singleton_union]
        have ha_not_L : a ∉ DL.startSet := by
          rw [CapDiagram.mem_startSet]; rintro ⟨c, hc, hcb⟩; have := hL c hc; omega
        rw [supp_deleteCross, ← startSet_capDiagramOfWeight h.1.1, hst,
          Finset.erase_insert ha_not_L]
      have hcapL : capDiagramOfWeight (deleteCross h.1.1 a) = DL := by
        rw [← WeightFn.ofFinset_supp (deleteCross h.1.1 a), ← hDL_start,
          capDiagramOfWeight_ofFinset_startSet]
      rw [hcapL, CapDiagram.matches_iff]; intro d hd
      have hmem : expandCapBlk a 1 d ∈ D.caps := by
        rw [hDeq]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hd)
      have hm := CapDiagram.matches_iff.mp (mem_matchingSet.mp (mem_matchingSetHalf.mp h.2).1)
        _ hmem
      have hdb : d.b < a := hL d hd
      simp only [expandCapBlk, expandBlk_of_lt hdb] at hm
      rw [barWeight_apply, ite_eq_right_iff.mpr (fun he => by omega)]
      by_cases hde : d.e < a
      · rw [expandBlk_of_lt hde] at hm
        rwa [barWeight_apply, ite_eq_right_iff.mpr (fun he => by omega)]
      · have hge : a ≤ d.e := by omega
        rw [expandBlk_of_ge hge, eq_false_of_gt_maxCross hr (x := d.e + 2 * (1 : ℕ)) (by omega)]
          at hm
        rwa [barWeight_eq_false_of_ge hr hge]
    have ha_mem : a ∈ h.1.1.supp :=
      (mem_matchingSetHalf_iff_maxCross_mem_supp (mem_matchingSetHalf.mp h.2).1).mp h.2
    have hrank : (deleteCross h.1.1 a).atypicality = (barWeight f hr).atypicality := by
      rw [WeightFn.atypicality_def, supp_deleteCross, Finset.card_erase_of_mem ha_mem,
        ← WeightFn.atypicality_def, h.1.2, atypicality_barWeight]
    ⟨⟨deleteCross h.1.1 a, hrank⟩, mem_matchingSet.mpr hbar_match⟩
  left_inv g := by
    apply Subtype.ext; apply Subtype.ext; ext x
    simp only [deleteCross_apply, insertCross_apply]
    by_cases hx : x = f.maxCross hr
    · subst hx
      have ha_not : f.maxCross hr ∉ g.1.1.supp := by
        intro hmem
        rw [← startSet_capDiagramOfWeight g.1.1, CapDiagram.mem_startSet] at hmem
        obtain ⟨c, hc, hcb⟩ := hmem
        have := cap_b_lt_maxCross_of_mem_matchingSet_barWeight hr g.2 hc; omega
      simp [Bool.eq_false_iff.mpr (mt WeightFn.mem_supp.mpr ha_not)]
    · simp [hx]
  right_inv h := by
    apply Subtype.ext; apply Subtype.ext; ext x
    simp only [insertCross_apply, deleteCross_apply]
    by_cases hx : x = f.maxCross hr
    · subst hx
      have ha_mem : f.maxCross hr ∈ h.1.1.supp :=
        (mem_matchingSetHalf_iff_maxCross_mem_supp (mem_matchingSetHalf.mp h.2).1).mp h.2
      simp [WeightFn.mem_supp.mp ha_mem]
    · simp [hx]

/-- `Lemma 2.4`: `|♭_{1/2} f| = |♭ \bar f|`. -/
theorem card_matchingSetHalf_eq (f : WeightFn) (hr : 0 < f.atypicality) :
    (matchingSetHalf f hr).card = (matchingSet (barWeight f hr)).card := by
  simpa using Fintype.card_congr (matchingSetBarEquivHalf f hr).symm

/-! ### Private inner-cap extraction and matching balance -/

private theorem inner_caps_of_cap (D : CapDiagram) {c₀ : Cap} (hc₀ : c₀ ∈ D.caps) :
    ∃ DR : CapDiagram,
      DR.caps = D.caps.filter (fun c => c₀.b < c.b ∧ c.e < c₀.e) ∧
      DR.BoundedStrictly c₀.b c₀.e ∧
      DR.supportSet = Finset.Ioo c₀.b c₀.e := by
  have hmem_ioo : ∀ c ∈ D.caps, (c₀.b < c.b ∧ c.b < c₀.e) ∨ (c₀.b < c.e ∧ c.e < c₀.e) →
      c₀.b < c.b ∧ c.e < c₀.e := by
    intro c hc h
    have hne : c ≠ c₀ := by rintro rfl; omega
    have hdisj := Finset.disjoint_left.mp (D.disjoint_endpoints c hc c₀ hc₀ hne)
    have hb_ne_b : c.b ≠ c₀.b := fun he =>
      hdisj (Cap.mem_endpoints.mpr (Or.inl rfl)) (Cap.mem_endpoints.mpr (Or.inl he))
    have hb_ne_e : c.b ≠ c₀.e := fun he =>
      hdisj (Cap.mem_endpoints.mpr (Or.inl rfl)) (Cap.mem_endpoints.mpr (Or.inr he))
    have he_ne_b : c.e ≠ c₀.b := fun he =>
      hdisj (Cap.mem_endpoints.mpr (Or.inr rfl)) (Cap.mem_endpoints.mpr (Or.inl he))
    have he_ne_e : c.e ≠ c₀.e := fun he =>
      hdisj (Cap.mem_endpoints.mpr (Or.inr rfl)) (Cap.mem_endpoints.mpr (Or.inr he))
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨h1, ?_⟩
      by_contra! hge
      exact D.noncrossing c₀ hc₀ c hc ⟨h1, h2, lt_of_le_of_ne hge he_ne_e.symm⟩
    · refine ⟨?_, h2⟩
      by_contra! hle
      exact D.noncrossing c hc c₀ hc₀ ⟨lt_of_le_of_ne hle hb_ne_b, h1, h2⟩
  let DR : CapDiagram :=
    { caps := D.caps.filter (fun c => c₀.b < c.b ∧ c.e < c₀.e)
      disjoint_endpoints := fun c₁ hc₁ c₂ hc₂ hne =>
        D.disjoint_endpoints c₁ (Finset.mem_filter.mp hc₁).1 c₂ (Finset.mem_filter.mp hc₂).1 hne
      noncrossing := fun c₁ hc₁ c₂ hc₂ hcr =>
        D.noncrossing c₁ (Finset.mem_filter.mp hc₁).1 c₂ (Finset.mem_filter.mp hc₂).1 hcr
      interior_covered := fun c hc x hbx hxe => by
        have hcb := (Finset.mem_filter.mp hc).2
        obtain ⟨c', hc', hcov⟩ := D.interior_covered c (Finset.mem_filter.mp hc).1 x hbx hxe
        have hioo : c₀.b < c'.b ∧ c'.e < c₀.e := hmem_ioo c' hc' (by
          rcases hcov with rfl | rfl
          · exact Or.inl ⟨by omega, by omega⟩
          · exact Or.inr ⟨by omega, by omega⟩)
        exact ⟨c', Finset.mem_filter.mpr ⟨hc', hioo⟩, hcov⟩ }
  refine ⟨DR, rfl, CapDiagram.boundedStrictly_iff.mpr fun c hc => (Finset.mem_filter.mp hc).2, ?_⟩
  ext x; simp only [CapDiagram.mem_supportSet, DR, Finset.mem_filter, Finset.mem_Ioo]
  constructor
  · rintro ⟨c, ⟨_, hb, he⟩, rfl | rfl⟩ <;> have := c.lt <;> omega
  · rintro ⟨hbx, hxe⟩
    obtain ⟨c', hc', hcov⟩ := D.interior_covered c₀ hc₀ x hbx hxe
    have hioo : c₀.b < c'.b ∧ c'.e < c₀.e := hmem_ioo c' hc' (by
      rcases hcov with rfl | rfl
      · exact Or.inl ⟨hbx, hxe⟩
      · exact Or.inr ⟨hbx, hxe⟩)
    exact ⟨c', ⟨hc', hioo⟩, hcov⟩

private theorem card_filter_matches_eq (D : CapDiagram) (f : WeightFn) (hmatch : D.Matches f) :
    (D.supportSet.filter (fun x => f x = true)).card = D.caps.card ∧
      (D.supportSet.filter (fun x => f x = false)).card = D.caps.card := by
  have hcount : ∀ t : Bool, (D.supportSet.filter (fun x => f x = t)).card = D.caps.card := by
    intro t
    refine Finset.card_bij (fun x hx => by
        classical
        exact (CapDiagram.mem_supportSet.mp (Finset.mem_filter.mp hx).1).choose)
      (fun x hx => by
        classical
        exact (CapDiagram.mem_supportSet.mp (Finset.mem_filter.mp hx).1).choose_spec.1)
      ?_ ?_
    · intro x₁ hx₁ x₂ hx₂ heq
      classical
      set c₁ := (CapDiagram.mem_supportSet.mp (Finset.mem_filter.mp hx₁).1).choose
      set c₂ := (CapDiagram.mem_supportSet.mp (Finset.mem_filter.mp hx₂).1).choose
      have hc₁ : c₁ ∈ D.caps ∧ (x₁ = c₁.b ∨ x₁ = c₁.e) :=
        (CapDiagram.mem_supportSet.mp (Finset.mem_filter.mp hx₁).1).choose_spec
      have hc₂ : c₂ ∈ D.caps ∧ (x₂ = c₂.b ∨ x₂ = c₂.e) :=
        (CapDiagram.mem_supportSet.mp (Finset.mem_filter.mp hx₂).1).choose_spec
      have hf₁ := (Finset.mem_filter.mp hx₁).2
      have hf₂ := (Finset.mem_filter.mp hx₂).2
      have hce : c₁ = c₂ := heq
      rw [← hce] at hc₂
      have hm := CapDiagram.matches_iff.mp hmatch c₁ hc₁.1
      rcases hc₁.2 with h1 | h1 <;> rcases hc₂.2 with h2 | h2
      · exact h1.trans h2.symm
      · rw [h1] at hf₁; rw [h2] at hf₂; exact absurd (hf₁.trans hf₂.symm) hm
      · rw [h1] at hf₁; rw [h2] at hf₂; exact absurd (hf₂.trans hf₁.symm) hm
      · exact h1.trans h2.symm
    · intro c hc
      have hm := CapDiagram.matches_iff.mp hmatch c hc
      have hpick : ∃ x, (x = c.b ∨ x = c.e) ∧ f x = t := by
        by_cases h : f c.b = t
        · exact ⟨c.b, Or.inl rfl, h⟩
        · refine ⟨c.e, Or.inr rfl, ?_⟩
          cases ht : t <;> cases hfb : f c.b <;> cases hfe : f c.e <;> simp_all
      obtain ⟨x, hxep, hfx⟩ := hpick
      have hxsup : x ∈ D.supportSet := CapDiagram.mem_supportSet.mpr ⟨c, hc, hxep⟩
      refine ⟨x, Finset.mem_filter.mpr ⟨hxsup, hfx⟩, ?_⟩
      classical
      set c' := (CapDiagram.mem_supportSet.mp hxsup).choose
      have hc' : c' ∈ D.caps ∧ (x = c'.b ∨ x = c'.e) :=
        (CapDiagram.mem_supportSet.mp hxsup).choose_spec
      by_contra hne
      exact Finset.disjoint_left.mp (D.disjoint_endpoints c' hc'.1 c hc hne)
        (Cap.mem_endpoints.mpr hc'.2) (Cap.mem_endpoints.mpr hxep)
  exact ⟨hcount true, hcount false⟩

private theorem isBalanced_of_cap_mem_matches (D : CapDiagram) (f : WeightFn)
    (hmatch : D.Matches f) {c₀ : Cap} (hc₀ : c₀ ∈ D.caps) : IsBalanced f c₀.b c₀.e := by
  obtain ⟨DR, hDRcaps, _, hDRsup⟩ := inner_caps_of_cap D hc₀
  have hDRmatch : DR.Matches f := by
    rw [CapDiagram.matches_iff]; intro c hc
    exact CapDiagram.matches_iff.mp hmatch c (hDRcaps ▸ hc |> Finset.mem_filter.mp).1
  have hcnt := card_filter_matches_eq DR f hDRmatch
  rw [isBalanced_iff, ← hDRsup, hcnt.1, hcnt.2]

private theorem cap_endpoints_parity_ne (D : CapDiagram) {c : Cap} (hc : c ∈ D.caps) :
    c.b % 2 ≠ c.e % 2 := by
  obtain ⟨DR, _, _, hDRsup⟩ := inner_caps_of_cap D hc
  have hcard : (Finset.Ioo c.b c.e).card = 2 * DR.caps.card := by
    rw [← hDRsup, DR.card_supportSet]
  rw [Int.card_Ioo] at hcard
  have := c.lt; omega

/-! ### `matchingSetAt`, split weights, and `Lemma 2.5` -/

/-- Equation `(2.6)`: `♭_i f`, the subset of `♭ f` whose greedy cap diagram has
a cap joining `b = a_r + 1 - 2i` to `a_r`. -/
noncomputable def matchingSetAt (f : WeightFn) (hr : 0 < f.atypicality) (i : ℕ) :
    Finset (WeightFn.OfRank f.atypicality) := by
  classical
  exact (matchingSet f).filter fun g =>
    ∃ c ∈ (capDiagramOfWeight g.1).caps,
      c.b = f.maxCross hr + 1 - 2 * (i : ℤ) ∧ c.e = f.maxCross hr

theorem matchingSetAt_def (f : WeightFn) (hr : 0 < f.atypicality) (i : ℕ) :
    matchingSetAt f hr i = by
      classical
      exact (matchingSet f).filter fun g =>
        ∃ c ∈ (capDiagramOfWeight g.1).caps,
          c.b = f.maxCross hr + 1 - 2 * (i : ℤ) ∧ c.e = f.maxCross hr := by
  rfl

@[simp]
theorem mem_matchingSetAt {f : WeightFn} {hr : 0 < f.atypicality} {i : ℕ}
    {g : WeightFn.OfRank f.atypicality} :
    g ∈ matchingSetAt f hr i ↔
      g ∈ matchingSet f ∧
        ∃ c ∈ (capDiagramOfWeight g.1).caps,
          c.b = f.maxCross hr + 1 - 2 * (i : ℤ) ∧ c.e = f.maxCross hr := by
  classical
  simp [matchingSetAt]

theorem matchingSetAt_subset_matchingSet (f : WeightFn) (hr : 0 < f.atypicality) (i : ℕ) :
    matchingSetAt f hr i ⊆ matchingSet f :=
  fun _ hg => (mem_matchingSetAt.mp hg).1

theorem mem_potentialMoves_of_mem_matchingSetAt {f : WeightFn} {hr : 0 < f.atypicality} {i : ℕ}
    {g : WeightFn.OfRank f.atypicality} (hg : g ∈ matchingSetAt f hr i) :
    i ∈ potentialMoves f hr := by
  obtain ⟨hgm, c, hc, hcb, hce⟩ := mem_matchingSetAt.mp hg
  rw [mem_potentialMoves, isPotentialMove_iff]
  have hba : c.b < c.e := c.lt
  have hmatch := mem_matchingSet.mp hgm
  have hfa : f (f.maxCross hr) = true := WeightFn.maxCross_eq_true f hr
  have hfb : f c.b = false := by
    have hne := CapDiagram.matches_iff.mp hmatch c hc
    rw [hce, hfa] at hne
    exact Bool.eq_false_iff.mpr hne
  have hbal : IsBalanced f c.b c.e := isBalanced_of_cap_mem_matches _ f hmatch hc
  rw [hcb] at hba hfb hbal
  rw [hce] at hba hbal
  exact ⟨hba, hfb, hfa, hbal⟩

/-- Equation `(2.7)` left split weight `f_{L,i}` restricted to `(-∞, b)`. -/
noncomputable def leftSplitWeight (f : WeightFn) (b : ℤ) : WeightFn :=
  WeightFn.ofFinset (f.supp.filter (· < b))

theorem leftSplitWeight_def (f : WeightFn) (b : ℤ) :
    leftSplitWeight f b = WeightFn.ofFinset (f.supp.filter (· < b)) := by rfl

@[simp]
theorem leftSplitWeight_apply (f : WeightFn) (b x : ℤ) :
    leftSplitWeight f b x = if x < b then f x else false := by
  rw [leftSplitWeight_def, WeightFn.ofFinset_apply]
  by_cases h : x < b <;> cases hx : f x <;> simp [h, WeightFn.mem_supp, hx]

@[simp]
theorem supp_leftSplitWeight (f : WeightFn) (b : ℤ) :
    (leftSplitWeight f b).supp = f.supp.filter (· < b) := by
  rw [leftSplitWeight_def, WeightFn.supp_ofFinset]

theorem supp_leftSplitWeight_eq_inter_Ico (f : WeightFn) (hr : 0 < f.atypicality) (b : ℤ) :
    (leftSplitWeight f b).supp = f.supp ∩ Finset.Ico (f.minCross hr) b := by
  ext x; simp only [supp_leftSplitWeight, Finset.mem_filter, Finset.mem_inter, Finset.mem_Ico]
  exact ⟨fun ⟨hx, hxb⟩ => ⟨hx, WeightFn.minCross_le_of_mem_supp hr hx, hxb⟩,
    fun ⟨hx, _, hxb⟩ => ⟨hx, hxb⟩⟩

/-- Equation `(2.7)` (repaired) right split weight `f_{R,i}` restricted to the open interval
`(b, a)`. -/
noncomputable def rightSplitWeight (f : WeightFn) (b a : ℤ) : WeightFn :=
  WeightFn.ofFinset (f.supp.filter (fun x => b < x ∧ x < a))

theorem rightSplitWeight_def (f : WeightFn) (b a : ℤ) :
    rightSplitWeight f b a = WeightFn.ofFinset (f.supp.filter (fun x => b < x ∧ x < a)) := by rfl

@[simp]
theorem rightSplitWeight_apply (f : WeightFn) (b a x : ℤ) :
    rightSplitWeight f b a x = if b < x ∧ x < a then f x else false := by
  rw [rightSplitWeight_def, WeightFn.ofFinset_apply]
  by_cases h : b < x ∧ x < a <;> cases hx : f x <;> simp [h, WeightFn.mem_supp, hx]

@[simp]
theorem supp_rightSplitWeight (f : WeightFn) (b a : ℤ) :
    (rightSplitWeight f b a).supp = f.supp.filter (fun x => b < x ∧ x < a) := by
  rw [rightSplitWeight_def, WeightFn.supp_ofFinset]

theorem supp_rightSplitWeight_eq_inter_Ioo (f : WeightFn) (b a : ℤ) :
    (rightSplitWeight f b a).supp = f.supp ∩ Finset.Ioo b a := by
  ext x; simp [supp_rightSplitWeight, Finset.mem_Ioo]

theorem atypicality_rightSplitWeight {f : WeightFn} (hr : 0 < f.atypicality) {i : ℕ}
    (hi : i ∈ potentialMoves f hr) :
    (rightSplitWeight f (f.maxCross hr + 1 - 2 * (i : ℤ)) (f.maxCross hr)).atypicality =
      i - 1 := by
  have hm := (isPotentialMove_iff _ _ _).mp (mem_potentialMoves.mp hi)
  obtain ⟨j, _, hdiff, hcard⟩ := exists_index_of_isBalanced hm.1 hm.2.2.2
  have hij : j = i := by omega
  subst hij
  rw [WeightFn.atypicality_def, supp_rightSplitWeight]
  convert hcard using 2
  ext x; simp [Finset.mem_Ioo, WeightFn.mem_supp, and_comm]

theorem atypicality_leftSplitWeight {f : WeightFn} (hr : 0 < f.atypicality) {i : ℕ}
    (hi : i ∈ potentialMoves f hr) :
    (leftSplitWeight f (f.maxCross hr + 1 - 2 * (i : ℤ))).atypicality =
      f.atypicality - i := by
  set a := f.maxCross hr
  set b := a + 1 - 2 * (i : ℤ)
  have hm := (isPotentialMove_iff _ _ _).mp (mem_potentialMoves.mp hi)
  have hfb : b ∉ f.supp := by rw [WeightFn.mem_supp, hm.2.1]; decide
  have hpart :
      f.supp = insert a ((leftSplitWeight f b).supp ∪ (rightSplitWeight f b a).supp) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_union, supp_leftSplitWeight, supp_rightSplitWeight,
      Finset.mem_filter]
    constructor
    · intro hx
      have hle := WeightFn.le_maxCross_of_mem_supp hr hx
      have hne_b : x ≠ b := fun h => hfb (h ▸ hx)
      by_cases hxa : x = a
      · exact Or.inl hxa
      · rcases lt_or_gt_of_ne hne_b with hlt | hgt
        · exact Or.inr (Or.inl ⟨hx, hlt⟩)
        · exact Or.inr (Or.inr ⟨hx, hgt, lt_of_le_of_ne hle hxa⟩)
    · rintro (rfl | ⟨hx, _⟩ | ⟨hx, _⟩)
      · exact f.maxCross_mem_supp hr
      · exact hx
      · exact hx
  have hdisj : Disjoint (leftSplitWeight f b).supp (rightSplitWeight f b a).supp := by
    rw [Finset.disjoint_left]; intro x hxL hxR
    rw [supp_leftSplitWeight, Finset.mem_filter] at hxL
    rw [supp_rightSplitWeight, Finset.mem_filter] at hxR; omega
  have ha_not : a ∉ (leftSplitWeight f b).supp ∪ (rightSplitWeight f b a).supp := by
    simp only [Finset.mem_union, supp_leftSplitWeight, supp_rightSplitWeight, Finset.mem_filter]
    have := hm.1; omega
  have hcard : f.atypicality =
      1 + (leftSplitWeight f b).atypicality + (rightSplitWeight f b a).atypicality := by
    rw [WeightFn.atypicality_def, hpart, Finset.card_insert_of_notMem ha_not,
      Finset.card_union_of_disjoint hdisj, ← WeightFn.atypicality_def, ← WeightFn.atypicality_def]
    omega
  have hR := atypicality_rightSplitWeight hr hi
  have hi1 := one_le_of_mem_potentialMoves hi
  rw [hR] at hcard
  omega

/-- The subset `♭^{<D} f ⊆ ♭ f` of matching weights whose greedy cap diagram is strictly bounded
inside `(b, a)`. -/
noncomputable def matchingSetStrictlyBounded (f : WeightFn) (b a : ℤ) :
    Finset (WeightFn.OfRank f.atypicality) := by
  classical
  exact (matchingSet f).filter fun g => (capDiagramOfWeight g.1).BoundedStrictly b a

theorem matchingSetStrictlyBounded_def (f : WeightFn) (b a : ℤ) :
    matchingSetStrictlyBounded f b a = by
      classical
      exact (matchingSet f).filter fun g => (capDiagramOfWeight g.1).BoundedStrictly b a := by
  rfl

@[simp]
theorem mem_matchingSetStrictlyBounded {f : WeightFn} {b a : ℤ}
    {g : WeightFn.OfRank f.atypicality} :
    g ∈ matchingSetStrictlyBounded f b a ↔
      g ∈ matchingSet f ∧ (capDiagramOfWeight g.1).BoundedStrictly b a := by
  classical
  simp [matchingSetStrictlyBounded]

private theorem cap_b_lt_of_mem_matchingSet_leftSplit {f : WeightFn} {b : ℤ}
    {gL : WeightFn.OfRank (leftSplitWeight f b).atypicality}
    (hgL : gL ∈ matchingSet (leftSplitWeight f b)) {c : Cap}
    (hc : c ∈ (capDiagramOfWeight gL.1).caps) : c.b < b := by
  by_contra! hge
  have h1 : leftSplitWeight f b c.b = false := by
    rw [leftSplitWeight_apply, ite_eq_right_iff.mpr (by omega)]
  have h2 : leftSplitWeight f b c.e = false := by
    have := c.lt; rw [leftSplitWeight_apply, ite_eq_right_iff.mpr (by omega)]
  exact CapDiagram.matches_iff.mp (mem_matchingSet.mp hgL) c hc (h1.trans h2.symm)

private def addOuterCap (b a : ℤ) (hba : b < a) (DR : CapDiagram)
    (hstrict : DR.BoundedStrictly b a) (hsup : DR.supportSet = Finset.Ioo b a) : CapDiagram where
  caps := insert ⟨b, a, hba⟩ DR.caps
  disjoint_endpoints c₁ hc₁ c₂ hc₂ hne := by
    have hdisj0 : ∀ c ∈ DR.caps, Disjoint (⟨b, a, hba⟩ : Cap).endpoints c.endpoints := by
      intro c hc; have hs := (CapDiagram.boundedStrictly_iff.mp hstrict) c hc; have := c.lt
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Cap.mem_endpoints] at h1 h2; omega
    rcases Finset.mem_insert.mp hc₁ with rfl | hc₁' <;>
      rcases Finset.mem_insert.mp hc₂ with rfl | hc₂'
    · exact absurd rfl hne
    · exact hdisj0 c₂ hc₂'
    · exact (hdisj0 c₁ hc₁').symm
    · exact DR.disjoint_endpoints c₁ hc₁' c₂ hc₂' hne
  noncrossing := by
    intro c₁ hc₁ c₂ hc₂ ⟨h1, h2, h3⟩
    rcases Finset.mem_insert.mp hc₁ with rfl | hc₁' <;>
      rcases Finset.mem_insert.mp hc₂ with rfl | hc₂'
    · omega
    · have := (CapDiagram.boundedStrictly_iff.mp hstrict) c₂ hc₂'
      dsimp only at h1 h3; omega
    · have := (CapDiagram.boundedStrictly_iff.mp hstrict) c₁ hc₁'
      dsimp only at h1 h2; omega
    · exact DR.noncrossing c₁ hc₁' c₂ hc₂' ⟨h1, h2, h3⟩
  interior_covered c hc x hbx hxe := by
    rcases Finset.mem_insert.mp hc with rfl | hc'
    · have hx : x ∈ DR.supportSet := hsup ▸ Finset.mem_Ioo.mpr ⟨hbx, hxe⟩
      obtain ⟨c', hc', hcov⟩ := CapDiagram.mem_supportSet.mp hx
      exact ⟨c', Finset.mem_insert_of_mem hc', hcov⟩
    · obtain ⟨c', hc', hcov⟩ := DR.interior_covered c hc' x hbx hxe
      exact ⟨c', Finset.mem_insert_of_mem hc', hcov⟩

private theorem supportSet_addOuterCap (b a : ℤ) (hba : b < a) (DR : CapDiagram)
    (hstrict : DR.BoundedStrictly b a) (hsup : DR.supportSet = Finset.Ioo b a) :
    (addOuterCap b a hba DR hstrict hsup).supportSet = Finset.Icc b a := by
  ext x; simp only [CapDiagram.mem_supportSet, addOuterCap, Finset.mem_insert, Finset.mem_Icc]
  constructor
  · rintro ⟨c, rfl | hc, hcov⟩
    · dsimp only at hcov; omega
    · have := (CapDiagram.boundedStrictly_iff.mp hstrict) c hc; have := c.lt
      rcases hcov with rfl | rfl <;> omega
  · intro ⟨hbx, hxa⟩
    by_cases hxb : x = b
    · exact ⟨⟨b, a, hba⟩, Or.inl rfl, Or.inl hxb⟩
    · by_cases hxa' : x = a
      · exact ⟨⟨b, a, hba⟩, Or.inl rfl, Or.inr hxa'⟩
      · have hx : x ∈ DR.supportSet := hsup ▸ Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
        obtain ⟨c, hc, hcov⟩ := CapDiagram.mem_supportSet.mp hx
        exact ⟨c, Or.inr hc, hcov⟩

private theorem startSet_addOuterCap (b a : ℤ) (hba : b < a) (DR : CapDiagram)
    (hstrict : DR.BoundedStrictly b a) (hsup : DR.supportSet = Finset.Ioo b a) :
    (addOuterCap b a hba DR hstrict hsup).startSet = insert b DR.startSet := by
  ext x; simp only [CapDiagram.mem_startSet, addOuterCap, Finset.mem_insert]
  constructor
  · rintro ⟨c, rfl | hc, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨c, hc, rfl⟩
  · rintro (rfl | ⟨c, hc, rfl⟩)
    · exact ⟨⟨x, a, hba⟩, Or.inl rfl, rfl⟩
    · exact ⟨c, Or.inr hc, rfl⟩

private theorem matchingSetAt_split_props {f : WeightFn} (hr : 0 < f.atypicality) {i : ℕ}
    (hi : i ∈ potentialMoves f hr)
    {g : WeightFn.OfRank f.atypicality} (hg : g ∈ matchingSetAt f hr i) :
    let a := f.maxCross hr
    let b := a + 1 - 2 * (i : ℤ)
    b ∈ g.1.supp ∧ a ∉ g.1.supp ∧
      (leftSplitWeight g.1 b).atypicality = (leftSplitWeight f b).atypicality ∧
      (rightSplitWeight g.1 b a).atypicality = (rightSplitWeight f b a).atypicality ∧
      (capDiagramOfWeight (leftSplitWeight g.1 b)).Matches (leftSplitWeight f b) ∧
      (capDiagramOfWeight (rightSplitWeight g.1 b a)).Matches (rightSplitWeight f b a) ∧
      (capDiagramOfWeight (rightSplitWeight g.1 b a)).BoundedStrictly b a := by
  set a := f.maxCross hr
  set b := a + 1 - 2 * (i : ℤ)
  have hi1 : 1 ≤ i := one_le_of_mem_potentialMoves hi
  obtain ⟨hgm, c₀, hc₀, hc₀b, hc₀e⟩ := mem_matchingSetAt.mp hg
  have hc₀_eq : c₀ = ⟨b, a, by omega⟩ := Cap.ext hc₀b hc₀e
  rw [hc₀_eq] at hc₀
  set D := capDiagramOfWeight g.1
  have hb_mem : b ∈ g.1.supp :=
    startSet_capDiagramOfWeight g.1 ▸ CapDiagram.mem_startSet.mpr ⟨⟨b, a, by omega⟩, hc₀, rfl⟩
  have ha_not : a ∉ g.1.supp := (capDiagramOfWeight_end_minimal hc₀).1.1
  have hle_a : ∀ c ∈ D.caps, c.b ≤ a := fun c hc =>
    mem_supp_le_maxCross_of_mem_matchingSet hr hgm
      (startSet_capDiagramOfWeight g.1 ▸ CapDiagram.mem_startSet.mpr ⟨c, hc, rfl⟩)
  have hsplit : ∀ c ∈ D.caps,
      (b ≤ c.b ∧ c.e ≤ b + 2 * (i : ℤ) - 1) ∨
        (c.b < b ∧ (c.e < b ∨ b + 2 * (i : ℤ) ≤ c.e)) := by
    intro c hc
    by_cases hceq : c = ⟨b, a, by omega⟩
    · subst hceq; exact Or.inl ⟨le_rfl, by dsimp; omega⟩
    · have hdisj := Finset.disjoint_left.mp (D.disjoint_endpoints c hc ⟨b, a, by omega⟩ hc₀ hceq)
      have hb_ne_b : c.b ≠ b := fun h =>
        hdisj (Cap.mem_endpoints.mpr (Or.inl rfl)) (Cap.mem_endpoints.mpr (Or.inl h))
      have hb_ne_a : c.b ≠ a := fun h =>
        hdisj (Cap.mem_endpoints.mpr (Or.inl rfl)) (Cap.mem_endpoints.mpr (Or.inr h))
      have he_ne_b : c.e ≠ b := fun h =>
        hdisj (Cap.mem_endpoints.mpr (Or.inr rfl)) (Cap.mem_endpoints.mpr (Or.inl h))
      have he_ne_a : c.e ≠ a := fun h =>
        hdisj (Cap.mem_endpoints.mpr (Or.inr rfl)) (Cap.mem_endpoints.mpr (Or.inr h))
      have hle := hle_a c hc
      rcases lt_or_gt_of_ne hb_ne_b with hlt | hgt
      · right; refine ⟨hlt, ?_⟩
        by_contra hmid; push Not at hmid
        exact D.noncrossing c hc ⟨b, a, by omega⟩ hc₀ ⟨hlt, by dsimp; omega, by dsimp; omega⟩
      · left; refine ⟨le_of_lt hgt, ?_⟩
        by_contra! hgt_e
        exact D.noncrossing ⟨b, a, by omega⟩ hc₀ c hc ⟨hgt, by dsimp; omega, by dsimp; omega⟩
  have hcovM : ∀ x ∈ Finset.Icc b (b + 2 * (i : ℤ) - 1),
      ∃ c ∈ D.caps, b ≤ c.b ∧ c.e ≤ b + 2 * (i : ℤ) - 1 ∧ (x = c.b ∨ x = c.e) := by
    intro x hx; rw [Finset.mem_Icc] at hx
    by_cases hxba : x = b ∨ x = a
    · exact ⟨⟨b, a, by omega⟩, hc₀, le_rfl, by dsimp; omega, hxba⟩
    · obtain ⟨c', hc', hcov⟩ :=
        D.interior_covered ⟨b, a, by omega⟩ hc₀ x (by dsimp; omega) (by dsimp; omega)
      rcases hsplit c' hc' with hM | hL
      · exact ⟨c', hc', hM.1, hM.2, hcov⟩
      · exfalso; rcases hcov with rfl | rfl <;> omega
  obtain ⟨DL, DM, hL, hMsup, hDMcaps, hDeq⟩ := splitDiagram b i D hsplit hcovM
  obtain ⟨DR, hDRcaps, hDRstrict, hDRsup⟩ := inner_caps_of_cap D hc₀
  dsimp only at hDRcaps hDRstrict hDRsup
  have hDR_card : DR.caps.card = i - 1 := by
    have h2 := DR.card_supportSet; rw [hDRsup, Int.card_Ioo] at h2; omega
  have hDL_start : DL.startSet = (leftSplitWeight g.1 b).supp := by
    ext x
    rw [supp_leftSplitWeight, Finset.mem_filter, ← startSet_capDiagramOfWeight g.1]
    change x ∈ DL.startSet ↔ x ∈ D.startSet ∧ x < b
    rw [hDeq, startSet_spliceDiagram, Finset.mem_union]
    constructor
    · intro hx
      obtain ⟨c, hc, rfl⟩ := CapDiagram.mem_startSet.mp hx
      exact ⟨Or.inr hx, hL c hc⟩
    · rintro ⟨hM | hLx, hlt⟩
      · obtain ⟨c, hc, rfl⟩ := CapDiagram.mem_startSet.mp hM
        rw [hDMcaps, Finset.mem_filter] at hc; omega
      · exact hLx
  have hDR_start : DR.startSet = (rightSplitWeight g.1 b a).supp := by
    ext x; rw [supp_rightSplitWeight, Finset.mem_filter, ← startSet_capDiagramOfWeight g.1]
    simp only [CapDiagram.mem_startSet, hDRcaps, Finset.mem_filter]
    constructor
    · rintro ⟨c, ⟨hc, h1, h2⟩, rfl⟩
      have := c.lt; exact ⟨⟨c, hc, rfl⟩, h1, by omega⟩
    · rintro ⟨⟨c, hc, rfl⟩, h1, h2⟩
      refine ⟨c, ⟨hc, h1, ?_⟩, rfl⟩
      rcases hsplit c hc with hM | hL'
      · have hne : c ≠ ⟨b, a, by omega⟩ := fun heq => by
          have := congrArg Cap.b heq; dsimp at this; omega
        have hdisj := Finset.disjoint_left.mp (D.disjoint_endpoints c hc _ hc₀ hne)
        have he_ne_a : c.e ≠ a := fun he =>
          hdisj (Cap.mem_endpoints.mpr (Or.inr rfl)) (Cap.mem_endpoints.mpr (Or.inr he))
        omega
      · omega
  have hcapL : capDiagramOfWeight (leftSplitWeight g.1 b) = DL := by
    rw [← WeightFn.ofFinset_supp (leftSplitWeight g.1 b), ← hDL_start,
      capDiagramOfWeight_ofFinset_startSet]
  have hcapR : capDiagramOfWeight (rightSplitWeight g.1 b a) = DR := by
    rw [← WeightFn.ofFinset_supp (rightSplitWeight g.1 b a), ← hDR_start,
      capDiagramOfWeight_ofFinset_startSet]
  have hDM_card : DM.caps.card = i := by
    have h2 := DM.card_supportSet; rw [hMsup, Int.card_Icc] at h2; omega
  have hDL_card : DL.caps.card = f.atypicality - i := by
    have hdisj_caps : Disjoint DM.caps (DL.caps.image (expandCapBlk b i)) := by
      rw [Finset.disjoint_left]; intro c hcM hcL
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hcL
      rw [hDMcaps, Finset.mem_filter] at hcM
      have h2 := hL d hd
      simp only [expandCapBlk, expandBlk_of_lt h2] at hcM; omega
    have hcard_D : D.caps.card = DM.caps.card + DL.caps.card := by
      rw [hDeq]; change (DM.caps ∪ DL.caps.image (expandCapBlk b i)).card = _
      rw [Finset.card_union_of_disjoint hdisj_caps,
        Finset.card_image_of_injective _ (expandCapBlk_inj b i)]
    have hD_rank : D.caps.card = f.atypicality := by rw [card_caps_capDiagramOfWeight, g.2]
    omega
  refine ⟨hb_mem, ha_not, ?_, ?_, ?_, ?_, ?_⟩
  · rw [WeightFn.atypicality_def, ← hDL_start, DL.card_startSet, hDL_card,
      atypicality_leftSplitWeight hr hi]
  · rw [WeightFn.atypicality_def, ← hDR_start, DR.card_startSet, hDR_card,
      atypicality_rightSplitWeight hr hi]
  · rw [hcapL, CapDiagram.matches_iff]; intro d hd
    have hmem : expandCapBlk b i d ∈ D.caps := by
      rw [hDeq]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hd)
    have hm := CapDiagram.matches_iff.mp (mem_matchingSet.mp hgm) _ hmem
    have hdb : d.b < b := hL d hd
    simp only [expandCapBlk, expandBlk_of_lt hdb] at hm
    rw [leftSplitWeight_apply, ite_eq_left_iff.mpr (fun h => absurd hdb h)]
    by_cases hde : d.e < b
    · rw [expandBlk_of_lt hde] at hm
      rwa [leftSplitWeight_apply, ite_eq_left_iff.mpr (fun h => absurd hde h)]
    · have hge : b ≤ d.e := by omega
      rw [expandBlk_of_ge hge, eq_false_of_gt_maxCross hr (x := d.e + 2 * (i : ℤ)) (by omega)]
        at hm
      rwa [leftSplitWeight_apply, ite_eq_right_iff.mpr (fun h => absurd h hde)]
  · rw [hcapR, CapDiagram.matches_iff]; intro c hc
    have hst := (CapDiagram.boundedStrictly_iff.mp hDRstrict) c hc; have hlt := c.lt
    have hc_D : c ∈ D.caps := (hDRcaps ▸ hc |> Finset.mem_filter.mp).1
    have hm := CapDiagram.matches_iff.mp (mem_matchingSet.mp hgm) c hc_D
    rw [rightSplitWeight_apply, rightSplitWeight_apply,
      ite_eq_left_iff.mpr (fun h => absurd ⟨hst.1, by omega⟩ h),
      ite_eq_left_iff.mpr (fun h => absurd ⟨by omega, hst.2⟩ h)]
    exact hm
  · rwa [hcapR]

/-- `Lemma 2.5` (`\label{V9}`, repaired): bijection between `♭_i f` and
`♭ f_{L,i} × ♭^{<D} f_{R,i}` for `i ∈ PM f`. -/
noncomputable def matchingSetAtEquivSplit (f : WeightFn) (hr : 0 < f.atypicality) {i : ℕ}
    (hi : i ∈ potentialMoves f hr) :
    {g // g ∈ matchingSetAt f hr i} ≃
      {gL // gL ∈ matchingSet (leftSplitWeight f (f.maxCross hr + 1 - 2 * (i : ℤ)))} ×
      {gR // gR ∈ matchingSetStrictlyBounded
        (rightSplitWeight f (f.maxCross hr + 1 - 2 * (i : ℤ)) (f.maxCross hr))
        (f.maxCross hr + 1 - 2 * (i : ℤ)) (f.maxCross hr)} where
  toFun g :=
    let a := f.maxCross hr
    let b := a + 1 - 2 * (i : ℤ)
    have hp := matchingSetAt_split_props hr hi g.2
    (⟨⟨leftSplitWeight g.1.1 b, hp.2.2.1⟩, mem_matchingSet.mpr hp.2.2.2.2.1⟩,
     ⟨⟨rightSplitWeight g.1.1 b a, hp.2.2.2.1⟩,
      mem_matchingSetStrictlyBounded.mpr ⟨mem_matchingSet.mpr hp.2.2.2.2.2.1, hp.2.2.2.2.2.2⟩⟩)
  invFun p :=
    let a := f.maxCross hr
    let b := a + 1 - 2 * (i : ℤ)
    have hi1 : 1 ≤ i := one_le_of_mem_potentialMoves hi
    let DL := capDiagramOfWeight p.1.1.1
    let DR := capDiagramOfWeight p.2.1.1
    have hL : ∀ c ∈ DL.caps, c.b < b := fun c hc =>
      cap_b_lt_of_mem_matchingSet_leftSplit p.1.2 hc
    have hRcard : DR.caps.card = i - 1 := by
      rw [card_caps_capDiagramOfWeight, p.2.1.2, atypicality_rightSplitWeight hr hi]
    have hRstrict : DR.BoundedStrictly b a := (mem_matchingSetStrictlyBounded.mp p.2.2).2
    have hRsup : DR.supportSet = Finset.Ioo b a := by
      have hbd : DR.BoundedOn (b + 1) ((b + 1) + 2 * ((i - 1 : ℕ) : ℤ) - 1) := by
        have h := CapDiagram.boundedStrictly_iff_boundedOn.mp hRstrict
        have heq : a - 1 = (b + 1) + 2 * ((i - 1 : ℕ) : ℤ) - 1 := by omega
        rwa [← heq]
      rw [CapDiagram.supportSet_eq_Icc_of_boundedOn hRcard hbd]
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ioo]; omega
    let DM := addOuterCap b a (by omega) DR hRstrict hRsup
    have hMsup : DM.supportSet = Finset.Icc b (b + 2 * (i : ℤ) - 1) := by
      rw [supportSet_addOuterCap]; congr 1; omega
    let D := spliceDiagram b i DL DM hL hMsup
    have hD_start : D.startSet = insert b (p.1.1.1.supp ∪ p.2.1.1.supp) := by
      rw [startSet_spliceDiagram, startSet_addOuterCap, startSet_capDiagramOfWeight,
        startSet_capDiagramOfWeight]
      ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    have hD_card : D.caps.card = f.atypicality := by
      have hdisj : Disjoint DM.caps (DL.caps.image (expandCapBlk b i)) := by
        rw [Finset.disjoint_left]; intro c hcM hcL
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hcL
        dsimp only [DM, addOuterCap] at hcM
        have h1 : b ≤ (expandCapBlk b i d).b := by
          rcases Finset.mem_insert.mp hcM with heq | hcR
          · rw [heq]
          · exact le_of_lt ((CapDiagram.boundedStrictly_iff.mp hRstrict) _ hcR).1
        have h2 := hL d hd
        simp only [expandCapBlk, expandBlk_of_lt h2] at h1; omega
      have hc0_not : (⟨b, a, by omega⟩ : Cap) ∉ DR.caps := fun h => by
        have := ((CapDiagram.boundedStrictly_iff.mp hRstrict) _ h).1; dsimp at this; omega
      change (DM.caps ∪ DL.caps.image (expandCapBlk b i)).card = _
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (expandCapBlk_inj b i)]
      change (insert (⟨b, a, by omega⟩ : Cap) DR.caps).card + DL.caps.card = _
      rw [Finset.card_insert_of_notMem hc0_not, hRcard,
        card_caps_capDiagramOfWeight, p.1.1.2, atypicality_leftSplitWeight hr hi]
      have := le_atypicality_of_mem_potentialMoves hi; omega
    have hD_match : D.Matches f := by
      rw [CapDiagram.matches_iff]; intro c hc
      rcases Finset.mem_union.mp hc with hcM | hcL
      · dsimp only [DM, addOuterCap] at hcM
        rcases Finset.mem_insert.mp hcM with rfl | hcR
        · have hm := (isPotentialMove_iff _ _ _).mp (mem_potentialMoves.mp hi)
          dsimp only; rw [hm.2.1, hm.2.2.1]; decide
        · have hst := (CapDiagram.boundedStrictly_iff.mp hRstrict) c hcR; have hlt := c.lt
          have hm := CapDiagram.matches_iff.mp
            (mem_matchingSet.mp (mem_matchingSetStrictlyBounded.mp p.2.2).1) c hcR
          rwa [rightSplitWeight_apply, rightSplitWeight_apply,
            ite_eq_left_iff.mpr (fun h => absurd ⟨hst.1, by omega⟩ h),
            ite_eq_left_iff.mpr (fun h => absurd ⟨by omega, hst.2⟩ h)] at hm
      · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hcL
        have hdb : d.b < b := hL d hd
        have hm := CapDiagram.matches_iff.mp (mem_matchingSet.mp p.1.2) d hd
        simp only [expandCapBlk, expandBlk_of_lt hdb]
        rw [leftSplitWeight_apply, ite_eq_left_iff.mpr (fun h => absurd hdb h)] at hm
        by_cases hde : d.e < b
        · rw [expandBlk_of_lt hde]
          rwa [leftSplitWeight_apply, ite_eq_left_iff.mpr (fun h => absurd hde h)] at hm
        · have hge : b ≤ d.e := by omega
          rw [expandBlk_of_ge hge, eq_false_of_gt_maxCross hr (x := d.e + 2 * (i : ℤ)) (by omega)]
          rwa [leftSplitWeight_apply, ite_eq_right_iff.mpr (fun h => absurd h hde)] at hm
    let g_val := WeightFn.ofFinset (insert b (p.1.1.1.supp ∪ p.2.1.1.supp))
    have hg_cap : capDiagramOfWeight g_val = D := by
      rw [show g_val = WeightFn.ofFinset D.startSet by rw [hD_start],
        capDiagramOfWeight_ofFinset_startSet]
    let g : WeightFn.OfRank f.atypicality :=
      ⟨g_val, by rw [WeightFn.atypicality_ofFinset, ← hD_start, D.card_startSet, hD_card]⟩
    ⟨g, mem_matchingSetAt.mpr ⟨mem_matchingSet.mpr (hg_cap ▸ hD_match),
      ⟨b, a, by omega⟩, by
        rw [hg_cap]; dsimp only [D, spliceDiagram, DM, addOuterCap]
        exact Finset.mem_union_left _ (Finset.mem_insert_self _ _), rfl, rfl⟩⟩
  left_inv g := by
    apply Subtype.ext; apply Subtype.ext
    rw [← WeightFn.ofFinset_supp g.1.1]
    have hp := matchingSetAt_split_props hr hi g.2
    ext x
    rw [WeightFn.ofFinset_apply, WeightFn.ofFinset_apply, decide_eq_decide]
    simp only [Finset.mem_insert, Finset.mem_union, supp_leftSplitWeight, supp_rightSplitWeight,
      Finset.mem_filter]
    constructor
    · rintro (rfl | ⟨hx, _⟩ | ⟨hx, _⟩)
      · exact hp.1
      · exact hx
      · exact hx
    · intro hx
      have hle := mem_supp_le_maxCross_of_mem_matchingSet hr (mem_matchingSetAt.mp g.2).1 hx
      have hne_a : x ≠ f.maxCross hr := fun h => hp.2.1 (h ▸ hx)
      rcases lt_trichotomy x (f.maxCross hr + 1 - 2 * (i : ℤ)) with hlt | heq | hgt
      · exact Or.inr (Or.inl ⟨hx, hlt⟩)
      · exact Or.inl heq
      · exact Or.inr (Or.inr ⟨hx, hgt, lt_of_le_of_ne hle hne_a⟩)
  right_inv p := by
    have hL_lt : ∀ x ∈ p.1.1.1.supp, x < f.maxCross hr + 1 - 2 * (i : ℤ) := by
      intro x hx
      rw [← startSet_capDiagramOfWeight p.1.1.1, CapDiagram.mem_startSet] at hx
      obtain ⟨c, hc, rfl⟩ := hx
      exact cap_b_lt_of_mem_matchingSet_leftSplit p.1.2 hc
    have hR_ioo : ∀ x ∈ p.2.1.1.supp,
        f.maxCross hr + 1 - 2 * (i : ℤ) < x ∧ x < f.maxCross hr := by
      intro x hx
      rw [← startSet_capDiagramOfWeight p.2.1.1, CapDiagram.mem_startSet] at hx
      obtain ⟨c, hc, rfl⟩ := hx
      have hs :=
        (CapDiagram.boundedStrictly_iff.mp (mem_matchingSetStrictlyBounded.mp p.2.2).2) c hc
      have := c.lt; exact ⟨hs.1, by omega⟩
    apply Prod.ext <;> apply Subtype.ext <;> apply Subtype.ext
    · ext x
      dsimp only
      rw [leftSplitWeight_apply, WeightFn.ofFinset_apply]
      split_ifs with hlt
      · rw [Bool.eq_iff_iff, decide_eq_true_eq, Finset.mem_insert, Finset.mem_union,
          ← WeightFn.mem_supp]
        constructor
        · rintro (rfl | h | h)
          · omega
          · exact h
          · have := (hR_ioo x h).1; omega
        · intro h; exact Or.inr (Or.inl h)
      · symm; by_contra hne
        have hlt' := hL_lt x (WeightFn.mem_supp.mpr (Bool.eq_true_of_not_eq_false hne))
        exact hlt hlt'
    · ext x
      dsimp only
      rw [rightSplitWeight_apply, WeightFn.ofFinset_apply]
      split_ifs with hioo
      · rw [Bool.eq_iff_iff, decide_eq_true_eq, Finset.mem_insert, Finset.mem_union,
          ← WeightFn.mem_supp]
        constructor
        · rintro (rfl | h | h)
          · omega
          · have := hL_lt x h; omega
          · exact h
        · intro h; exact Or.inr (Or.inr h)
      · symm; by_contra hne
        have hioo' := hR_ioo x (WeightFn.mem_supp.mpr (Bool.eq_true_of_not_eq_false hne))
        exact hioo hioo'

/-- `Lemma 2.5` (`\label{V9}`, repaired): cardinality identity
`|♭_i f| = |♭ f_{L,i}| · |♭^{<D} f_{R,i}|`. -/
theorem card_matchingSetAt_eq (f : WeightFn) (hr : 0 < f.atypicality) {i : ℕ}
    (hi : i ∈ potentialMoves f hr) :
    (matchingSetAt f hr i).card =
      (matchingSet (leftSplitWeight f (f.maxCross hr + 1 - 2 * (i : ℤ)))).card *
        (matchingSetStrictlyBounded
          (rightSplitWeight f (f.maxCross hr + 1 - 2 * (i : ℤ)) (f.maxCross hr))
          (f.maxCross hr + 1 - 2 * (i : ℤ)) (f.maxCross hr)).card := by
  simpa using Fintype.card_congr (matchingSetAtEquivSplit f hr hi)

theorem matchingSetAt_nonempty (f : WeightFn) (hr : 0 < f.atypicality) {i : ℕ}
    (hi : i ∈ potentialMoves f hr) :
    (matchingSetAt f hr i).Nonempty := by
  set a := f.maxCross hr
  set b := a + 1 - 2 * (i : ℤ)
  have hm := (isPotentialMove_iff _ _ _).mp (mem_potentialMoves.mp hi)
  have hi1 := one_le_of_mem_potentialMoves hi
  have hlen : a - b - 1 = 2 * ((i - 1 : ℕ) : ℤ) := by omega
  have hbal : (Finset.Ioo b a ∩ (rightSplitWeight f b a).supp).card = i - 1 := by
    have heq :
        Finset.Ioo b a ∩ (rightSplitWeight f b a).supp = (rightSplitWeight f b a).supp := by
      ext x; simp [supp_rightSplitWeight, Finset.mem_Ioo]
    rw [heq, ← WeightFn.atypicality_def, atypicality_rightSplitWeight hr hi]
  obtain ⟨gR, hRstrict, hRmatch⟩ :=
    exists_strictlyBounded_capDiagram_matches (rightSplitWeight f b a) hm.1 hlen hbal
  have hgR_rank : gR.1.atypicality = (rightSplitWeight f b a).atypicality := by
    rw [gR.2, atypicality_rightSplitWeight hr hi]
  let gL_elt : {gL // gL ∈ matchingSet (leftSplitWeight f b)} :=
    ⟨⟨leftSplitWeight f b, rfl⟩, self_mem_matchingSet _⟩
  let gR_elt : {gR // gR ∈ matchingSetStrictlyBounded (rightSplitWeight f b a) b a} :=
    ⟨⟨gR.1, hgR_rank⟩, mem_matchingSetStrictlyBounded.mpr ⟨mem_matchingSet.mpr hRmatch, hRstrict⟩⟩
  let g_elt := (matchingSetAtEquivSplit f hr hi).symm (gL_elt, gR_elt)
  exact ⟨g_elt.1, g_elt.2⟩

end Papers.arxiv_2509_10868
