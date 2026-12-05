module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Petit, Geertrui Van de Voorde,
   "On certain blocking sets and the minimum weight of the code of generalised polygons",
   arXiv:2511.07697 (v1), https://arxiv.org/abs/2511.07697v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07697.BagchiSastryDual

import Mathlib.Algebra.BigOperators.Fin
import Papers.arxiv_2511_07697.BlockingSets

/-!
# Bagchi–Sastry Primal Code Theorem on Regular Generalised Polygons

Formalization of Theorem `\label{BS}`(ii) (Bagchi–Sastry 1989) from Section 1.2.2 of
`arXiv:2511.07697v1` (lines 215–216), proved completely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), and re-exporting `BagchiSastryDual.lean`
(`bagchiSastry_dual_minDist`):

- `bagchiSastry_dual_minDist` (via `BagchiSastryDual.lean`).
- `bagchiSastry_primal_minDist`: the minimum distance of `polygonCode F P L` is at most `s + 1`;
  when `(P, L)` is regular, equality holds and every minimum-weight codeword is a nonzero scalar
  multiple of a line incidence vector.

## Main declarations

- `Papers.arxiv_2511_07697.bagchiSastry_dual_minDist` (via `BagchiSastryDual.lean`)
- `Papers.arxiv_2511_07697.bagchiSastry_primal_minDist`

## Source correspondence

- `main.tex` (`arXiv:2511.07697v1`):
  - Theorem `\label{BS}` (lines 210–217): `bagchiSastry_dual_minDist` (`BagchiSastryDual.lean`),
    `bagchiSastry_primal_minDist`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_07697

open Configuration

/-! ### Section 1: Primal Minimum Distance and Regular Line Characterization (`\label{BS}`(ii)) -/

section PrimalHelpers

private lemma thick_finite_points_lines_primal {P L : Type*} [Membership P L] (m s t : ℕ)
    [IsThickGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t] :
    Finite P ∧ Finite L :=
  let _ := IsThickGeneralizedPolygon.toIsGeneralizedPolygon (P := P) (L := L) (n := 2 * m)
  ⟨HasPolygonOrder.finite_points (P := P) (L := L) (n := 2 * m) (s := s) (t := t),
    HasPolygonOrder.finite_lines (P := P) (L := L) (n := 2 * m) (s := s) (t := t)⟩

private lemma pow_eq_mul_pow_sub_one {a m : ℕ} (hm : 1 ≤ m) : a ^ m = a * a ^ (m - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ']

private lemma dist_eq_length_of_isPath {P L : Type*} [Membership P L] {m : ℕ}
    [IsThickGeneralizedPolygon P L (2 * m)] {u v : P ⊕ L}
    (q : (leviGraph P L).Walk u v) (hq : q.IsPath) (hlen : q.length ≤ 2 * m) :
    q.length = (leviGraph P L).dist u v := by
  let _ := IsThickGeneralizedPolygon.toIsGeneralizedPolygon (P := P) (L := L) (n := 2 * m)
  by_contra hne
  obtain ⟨s₀, hs₀_p, hs₀_l⟩ :=
    (IsGeneralizedPolygon.connected_leviGraph (P := P) (L := L) (n := 2 * m)).exists_path_of_dist
      u v
  have hlt : s₀.length < q.length := by have := SimpleGraph.dist_le q; omega
  obtain ⟨_, -, -, c, hc, hc_len⟩ := hq.exists_isCycle_length_le_add_of_ne hs₀_p
    fun h ↦ hlt.ne (congrArg SimpleGraph.Walk.length h).symm
  have hge : 2 * (2 * m) ≤ c.length := Nat.cast_le.mp
    ((IsGeneralizedPolygon.egirth_leviGraph (P := P) (L := L) (n := 2 * m)) ▸ hc.egirth_le_length)
  omega

private lemma isPath_of_length_eq_dist {P L : Type*} [Membership P L] {u v : P ⊕ L}
    (p : (leviGraph P L).Walk u v) (hp : p.length = (leviGraph P L).dist u v) : p.IsPath := by
  classical
  exact SimpleGraph.Walk.bypass_eq_self_iff_isPath.mp <|
    p.length_le_bypass_length_iff.mp (hp ▸ SimpleGraph.dist_le p.bypass)

private lemma exists_line_of_edist_two {P L : Type*} [Membership P L] {m : ℕ}
    [IsThickGeneralizedPolygon P L (2 * m)] {x z : P}
    (hxz : (leviGraph P L).edist (Sum.inl x) (Sum.inl z) = 2) : ∃ l : L, x ∈ l ∧ z ∈ l := by
  let _ := IsThickGeneralizedPolygon.toIsGeneralizedPolygon (P := P) (L := L) (n := 2 * m)
  have hconn := IsGeneralizedPolygon.connected_leviGraph (P := P) (L := L) (n := 2 * m)
  obtain ⟨q, hq_len⟩ := hconn.exists_walk_length_eq_dist (Sum.inl x) (Sum.inl z)
  have hdz : (leviGraph P L).dist (Sum.inl x) (Sum.inl z) = 2 := by
    rw [← (hconn _ _).coe_dist_eq_edist] at hxz; exact Nat.cast_injective hxz
  have hq2 : q.length = 2 := hq_len.trans hdz
  rcases hq1 : q.getVert 1 with _ | l
  · have h := q.adj_getVert_succ (by omega : 0 < q.length)
    rw [SimpleGraph.Walk.getVert_zero, hq1] at h; exact False.elim h
  · refine ⟨l, leviGraph_adj_inl_inr.mp ?_, leviGraph_adj_inr_inl.mp ?_⟩
    · simpa [hq1] using q.adj_getVert_succ (by omega : 0 < q.length)
    · have h := q.adj_getVert_succ (by omega : 1 < q.length)
      rwa [hq1, show (1 + 1 : ℕ) = 2 from rfl, ← hq2, SimpleGraph.Walk.getVert_length] at h

private lemma subpolygon_pair_mem_eq {P L : Type*} [Membership P L] {t : ℕ}
    (P' : Set P) (L' : Set L) [HasPolygonOrder ↥P' (SubgeometryLine P P' L') 1 t]
    {l : L} (hl : l ∈ L') {x y z : P} (hx : x ∈ P') (hy : y ∈ P') (hz : z ∈ P')
    (hxl : x ∈ l) (hyl : y ∈ l) (hzl : z ∈ l) (hxy : x ≠ y) (hxz : x ≠ z) : y = z := by
  have hc2 : {pt : ↥P' | pt ∈ (⟨l, hl⟩ : SubgeometryLine P P' L')}.ncard = 2 := by
    simpa using HasPolygonOrder.ncard_pointsOn (P := ↥P') (L := SubgeometryLine P P' L')
      (s := 1) (t := t) ⟨l, hl⟩
  obtain ⟨b₁, b₂, _, hs⟩ := Set.ncard_eq_two.mp hc2
  have hmem : ∀ {p : P} (hp : p ∈ P'), p ∈ l → (⟨p, hp⟩ : ↥P') = b₁ ∨ (⟨p, hp⟩ : ↥P') = b₂ :=
    fun {p} hp hpl ↦ by
      have hm : (⟨p, hp⟩ : ↥P') ∈ {pt : ↥P' | pt ∈ (⟨l, hl⟩ : SubgeometryLine P P' L')} := hpl
      rw [hs] at hm; exact hm
  rcases hmem hx hxl with h1 | h1 <;> rcases hmem hy hyl with h2 | h2 <;>
    rcases hmem hz hzl with h3 | h3 <;>
    first
    | exact absurd (congrArg Subtype.val (h1.trans h2.symm)) hxy
    | exact absurd (congrArg Subtype.val (h1.trans h3.symm)) hxz
    | exact congrArg Subtype.val (h2.trans h3.symm)

private lemma subpolygon_all_linesThrough_primal {P L : Type*} [Membership P L] {m s t : ℕ}
    [IsThickGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t]
    (P' : Set P) (L' : Set L) [HasPolygonOrder ↥P' (SubgeometryLine P P' L') 1 t]
    {a : P} (ha : a ∈ P') {l : L} (hal : a ∈ l) : l ∈ L' := by
  classical
  let _ := IsThickGeneralizedPolygon.toIsGeneralizedPolygon (P := P) (L := L) (n := 2 * m)
  obtain ⟨_, _⟩ := thick_finite_points_lines_primal (P := P) (L := L) m s t
  let ℓ' : Set L := {l : L | l ∈ L' ∧ a ∈ l}
  have hequiv : {l : SubgeometryLine P P' L' | (⟨a, ha⟩ : ↥P') ∈ l} ≃ ↥ℓ' :=
    ⟨fun l ↦ ⟨l.1.1, l.1.2, l.2⟩, fun l ↦ ⟨⟨l.1, l.2.1⟩, l.2.2⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩
  have hcard_ℓ' : ℓ'.ncard = t + 1 := by
    have hcnt := HasPolygonOrder.ncard_linesThrough (P := ↥P') (L := SubgeometryLine P P' L')
      (s := 1) (t := t) ⟨a, ha⟩
    rw [← Nat.card_coe_set_eq] at hcnt ⊢; rwa [← Nat.card_congr hequiv]
  have hset : ℓ' = {l : L | a ∈ l} := Set.eq_of_subset_of_ncard_le (fun _ h ↦ h.2)
    (by rw [hcard_ℓ', HasPolygonOrder.ncard_linesThrough (s := s) (t := t) a])
    (HasPolygonOrder.finite_linesThrough_set (s := s) (t := t) a)
  exact ((Set.ext_iff.mp hset l).mpr hal).1

private lemma ncard_rel_sum_primal {α β : Type*} [Finite α] [Finite β]
    (A : Set α) [Fintype A] (B : Set β) (R : α → β → Prop) :
    {q : α × β | q.1 ∈ A ∧ q.2 ∈ B ∧ R q.1 q.2}.ncard =
      ∑ a : A, {b : β | b ∈ B ∧ R a.1 b}.ncard := by
  classical
  have : ∀ a : A, Fintype {b : β // b ∈ B ∧ R a.1 b} := fun _ ↦ Fintype.ofFinite _
  have : Fintype {q : α × β // q.1 ∈ A ∧ q.2 ∈ B ∧ R q.1 q.2} := Fintype.ofFinite _
  let e : ↑{q : α × β | q.1 ∈ A ∧ q.2 ∈ B ∧ R q.1 q.2} ≃ Σ a : A, {b : β // b ∈ B ∧ R a.1 b} :=
    ⟨fun q ↦ ⟨⟨q.1.1, q.2.1⟩, ⟨q.1.2, q.2.2⟩⟩, fun ab ↦ ⟨(ab.1.1, ab.2.1), ab.1.2, ab.2.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  exact Finset.sum_congr rfl fun a _ ↦
    (Nat.card_eq_fintype_card (α := ↥{b : β | b ∈ B ∧ R a.1 b})).symm.trans
      (Nat.card_coe_set_eq _)

private lemma ncard_rel_le_mul_primal {α β : Type*} [Finite α] [Finite β]
    (A : Set α) (B : Set β) (R : α → β → Prop) {c : ℕ}
    (h : ∀ a ∈ A, {b : β | b ∈ B ∧ R a b}.ncard ≤ c) :
    {q : α × β | q.1 ∈ A ∧ q.2 ∈ B ∧ R q.1 q.2}.ncard ≤ A.ncard * c := by
  classical
  have : Fintype A := Fintype.ofFinite A
  rw [ncard_rel_sum_primal, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← smul_eq_mul,
    ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_le_sum fun (a : A) _ ↦ h a.1 a.2

private lemma mul_le_ncard_rel_primal {α β : Type*} [Finite α] [Finite β]
    (A : Set α) (B : Set β) (R : α → β → Prop) {c : ℕ}
    (h : ∀ a ∈ A, c ≤ {b : β | b ∈ B ∧ R a b}.ncard) :
    A.ncard * c ≤ {q : α × β | q.1 ∈ A ∧ q.2 ∈ B ∧ R q.1 q.2}.ncard := by
  classical
  have : Fintype A := Fintype.ofFinite A
  rw [ncard_rel_sum_primal, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← smul_eq_mul,
    ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_le_sum fun (a : A) _ ↦ h a.1 a.2

private lemma ncard_rel_swap_primal {α β : Type*}
    (A : Set α) (B : Set β) (R : α → β → Prop) :
    {q : α × β | q.1 ∈ A ∧ q.2 ∈ B ∧ R q.1 q.2}.ncard =
      {q : β × α | q.1 ∈ B ∧ q.2 ∈ A ∧ R q.2 q.1}.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr ⟨fun q ↦ ⟨q.1.swap, q.2.2.1, q.2.1, q.2.2.2⟩,
    fun q ↦ ⟨q.1.swap, q.2.2.1, q.2.1, q.2.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma path_take_drop_edist {P L : Type*} [Membership P L] {m : ℕ}
    [IsThickGeneralizedPolygon P L (2 * m)] {u w : P ⊕ L} {p : (leviGraph P L).Walk u w}
    (hp : p.IsPath) (hp_len : p.length ≤ 2 * m) {k : ℕ} (hk : k ≤ p.length) {y : P ⊕ L}
    (hy : p.getVert k = y) :
    (leviGraph P L).edist u y = k ∧ (leviGraph P L).edist y w = (p.length - k : ℕ) := by
  let _ := IsThickGeneralizedPolygon.toIsGeneralizedPolygon (P := P) (L := L) (n := 2 * m)
  have hconn := IsGeneralizedPolygon.connected_leviGraph (P := P) (L := L) (n := 2 * m)
  let pa := (p.take k).copy rfl hy; let pb := (p.drop k).copy hy rfl
  have hpa_d := dist_eq_length_of_isPath (m := m) pa ((SimpleGraph.Walk.isPath_copy _ _ _).mpr
    (SimpleGraph.Walk.isPath_of_isSubwalk (p.isSubwalk_take k) hp))
    (by simp [pa, SimpleGraph.Walk.take_length, hk]; omega)
  have hpb_d := dist_eq_length_of_isPath (m := m) pb
    ((SimpleGraph.Walk.isPath_copy _ _ _).mpr (hp.drop k))
    (by simp [pb, SimpleGraph.Walk.drop_length]; omega)
  exact ⟨by rw [← (hconn _ _).coe_dist_eq_edist, ← hpa_d]; simp [pa, hk],
    by rw [← (hconn _ _).coe_dist_eq_edist, ← hpb_d]; simp [pb]⟩

private lemma extend_path_to_two_mul {P L : Type*} [Membership P L] {m : ℕ}
    [IsThickGeneralizedPolygon P L (2 * m)] {u v₀ : P ⊕ L} (r₀ : (leviGraph P L).Walk u v₀)
    (hr₀ : r₀.IsPath) (hlen : r₀.length ≤ 2 * m) :
    ∃ (w : P ⊕ L) (q : (leviGraph P L).Walk u w), q.IsPath ∧ q.length = 2 * m ∧
      q.length = (leviGraph P L).dist u w ∧ ∀ z ∈ r₀.support, z ∈ q.support := by
  classical
  let _ := IsThickGeneralizedPolygon.toIsGeneralizedPolygon (P := P) (L := L) (n := 2 * m)
  have hgirth := IsGeneralizedPolygon.egirth_leviGraph (P := P) (L := L) (n := 2 * m)
  have hdeg2 : ∀ v : P ⊕ L,
      ∃ y₁ y₂ : P ⊕ L, (leviGraph P L).Adj v y₁ ∧ (leviGraph P L).Adj v y₂ ∧ y₁ ≠ y₂ := by
    rintro (pt | ln)
    · obtain ⟨a, b, _, ha, hb, _, hab, _⟩ :=
        IsGeneralizedPolygon.three_le_linesThrough (P := P) (L := L) (n := 2 * m) pt
      exact ⟨Sum.inr a, Sum.inr b, leviGraph_adj_inl_inr.mpr ha, leviGraph_adj_inl_inr.mpr hb,
        fun h ↦ hab (Sum.inr.inj h)⟩
    · obtain ⟨a, b, _, ha, hb, _, hab, _⟩ :=
        IsGeneralizedPolygon.three_le_pointsOn (P := P) (L := L) (n := 2 * m) ln
      exact ⟨Sum.inl a, Sum.inl b, leviGraph_adj_inr_inl.mpr ha, leviGraph_adj_inr_inl.mpr hb,
        fun h ↦ hab (Sum.inl.inj h)⟩
  have hrec : ∀ d : ℕ, ∀ (v' : P ⊕ L) (r' : (leviGraph P L).Walk u v'), r'.IsPath →
      r'.length + d = 2 * m → (∀ z ∈ r₀.support, z ∈ r'.support) → ∃ (w : P ⊕ L)
        (q : (leviGraph P L).Walk u w),
        q.IsPath ∧ q.length = 2 * m ∧ ∀ z ∈ r₀.support, z ∈ q.support := fun d ↦ by
    induction d with
    | zero => intro v' r' hr' hlen' hsub; exact ⟨v', r', hr', by omega, hsub⟩
    | succ d ih =>
      intro v' r' hr' hlen' hsub
      obtain ⟨y₁, y₂, h₁, h₂, hne⟩ := hdeg2 v'
      obtain ⟨y, hadj, hy_ne⟩ : ∃ y : P ⊕ L, (leviGraph P L).Adj v' y ∧
          (r'.Nil ∨ y ≠ r'.penultimate) :=
        if hnil : r'.Nil then ⟨y₁, h₁, Or.inl hnil⟩
        else if hy1 : y₁ = r'.penultimate then ⟨y₂, h₂, Or.inr fun hy2 ↦ hne (hy1.trans hy2.symm)⟩
        else ⟨y₁, h₁, Or.inr hy1⟩
      have hy_not : y ∉ r'.support := by
        rcases hy_ne with hnil | hy_p
        · cases r' with
          | nil =>
            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton]
            exact hadj.ne.symm
          | cons _ _ => exact False.elim (SimpleGraph.Walk.not_nil_cons hnil)
        · intro hmem
          let c : (leviGraph P L).Walk y y := (r'.dropUntil y hmem).concat hadj
          have hpos := SimpleGraph.Walk.not_nil_iff_lt_length.mp fun hdn ↦
            hadj.symm.ne ((r'.dropUntil y hmem).eq_of_length_eq_zero
              (SimpleGraph.Walk.length_eq_zero_iff.mpr hdn))
          have hdrop_ge2 : 2 ≤ (r'.dropUntil y hmem).length := by
            by_contra hlt
            have hr_pos : 0 < r'.length := by have := r'.length_dropUntil_le_length hmem; omega
            have htake_len : (r'.takeUntil y hmem).length = r'.length - 1 := by
              have hsp := congrArg SimpleGraph.Walk.length (r'.take_spec hmem)
              rw [SimpleGraph.Walk.length_append] at hsp; omega
            have hget : r'.getVert (r'.length - 1) = y := by
              simpa [htake_len] using SimpleGraph.Walk.getVert_length_takeUntil hmem
            exact hy_p (hget.symm.trans <| by
              rw [SimpleGraph.Walk.getVert_eq_support_getElem r' (by omega),
                SimpleGraph.Walk.support_getElem_length_sub_one_eq_penultimate])
          have hc : c.IsCycle := SimpleGraph.Walk.isCycle_iff_isPath_dropLast_and_le_length.mpr
            ⟨by simpa [c] using hr'.dropUntil hmem, by simp [c]; omega⟩
          have hge : 2 * (2 * m) ≤ c.length := Nat.cast_le.mp (hgirth ▸ hc.egirth_le_length)
          have := r'.length_dropUntil_le_length hmem; simp [c] at hge; omega
      exact ih y (r'.concat hadj) (hr'.concat hy_not hadj) (by simp; omega)
        (fun z hz ↦ SimpleGraph.Walk.support_subset_support_concat _ _ (hsub z hz))
  have hsub0 : ∀ z ∈ r₀.support, z ∈ r₀.support := fun _ h ↦ h
  obtain ⟨w, q, hq_path, hq_len, hsub⟩ :=
    hrec (2 * m - r₀.length) v₀ r₀ hr₀ (by omega) hsub0
  exact ⟨w, q, hq_path, hq_len, dist_eq_length_of_isPath (m := m) q hq_path hq_len.le, hsub⟩

private lemma subpolygon_closest_point_mem {P L : Type*} [Membership P L] {m : ℕ}
    [IsThickGeneralizedPolygon P L (2 * m)] (P' : Set P) (L' : Set L)
    [IsWeakGeneralizedPolygon ↥P' (SubgeometryLine P P' L') (2 * m)] {z : P} (hz : z ∈ P') {l : L}
    (hl : l ∈ L') {d : ℕ} (hd1 : 1 ≤ d) (hdm : d ≤ m)
    (hed : (leviGraph P L).edist (Sum.inl z) (Sum.inr l) = (2 * d - 1 : ℕ)) {w : P} (hwl : w ∈ l)
    (hwz : (leviGraph P L).edist (Sum.inl z) (Sum.inl w) = (2 * d - 2 : ℕ)) : w ∈ P' := by
  classical
  let _ := IsThickGeneralizedPolygon.toIsGeneralizedPolygon (P := P) (L := L) (n := 2 * m)
  have hconn := IsGeneralizedPolygon.connected_leviGraph (P := P) (L := L) (n := 2 * m)
  have hgirth := IsGeneralizedPolygon.egirth_leviGraph (P := P) (L := L) (n := 2 * m)
  have hconn' := IsWeakGeneralizedPolygon.connected_leviGraph
    (P := ↥P') (L := SubgeometryLine P P' L') (n := 2 * m)
  have hdiam' := IsWeakGeneralizedPolygon.ediam_leviGraph
    (P := ↥P') (L := SubgeometryLine P P' L') (n := 2 * m)
  let f : (leviGraph ↥P' (SubgeometryLine P P' L')) →g (leviGraph P L) :=
    { toFun := Sum.map Subtype.val SubgeometryLine.val
      map_rel' := by
        rintro (_ | _) (_ | _) h
        · exact False.elim h
        · exact leviGraph_adj_inl_inr.mpr (leviGraph_adj_inl_inr.mp h)
        · exact leviGraph_adj_inr_inl.mpr (leviGraph_adj_inr_inl.mp h)
        · exact False.elim h }
  have hf_inj : Function.Injective f := fun u₁ u₂ heq ↦ by
    rcases u₁ with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases u₂ with ⟨_, _⟩ | ⟨_, _⟩ <;> first
      | exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj heq))
      | exact congrArg Sum.inr (SubgeometryLine.ext (Sum.inr.inj heq)) | cases heq
  obtain ⟨q', hq'_path, hq'_len⟩ := hconn'.exists_path_of_dist (Sum.inl ⟨z, hz⟩) (Sum.inr ⟨l, hl⟩)
  have hq'_le2m : q'.length ≤ 2 * m := by
    have := SimpleGraph.edist_le_ediam (G := leviGraph ↥P' (SubgeometryLine P P' L'))
      (u := Sum.inl ⟨z, hz⟩) (v := Sum.inr ⟨l, hl⟩)
    rw [← (hconn' _ _).coe_dist_eq_edist] at this
    exact hq'_len ▸ Nat.cast_le.mp (this.trans hdiam'.le)
  have hq'_le : q'.length ≤ 2 * m - 1 := by obtain ⟨k, hk⟩ := odd_length_walk_inl_inr q'; omega
  obtain ⟨r, -, hr_len⟩ := hconn.exists_path_of_dist (Sum.inl z) (Sum.inl w)
  have hr_e : r.length = 2 * d - 2 := by
    rw [hr_len, ← (hconn _ _).coe_dist_eq_edist] at *; exact Nat.cast_injective hwz
  let p : (leviGraph P L).Walk (Sum.inl z) (Sum.inr l) := r.concat (leviGraph_adj_inl_inr.mpr hwl)
  have hp_len : p.length = 2 * d - 1 := by simp [p, hr_e]; omega
  have hp_dist : p.length = (leviGraph P L).dist (Sum.inl z) (Sum.inr l) := by
    rw [← (hconn _ _).coe_dist_eq_edist] at hed; exact hp_len.trans (Nat.cast_injective hed).symm
  have hwalk_eq : q'.map f = p := by
    by_contra hne
    have hq'm_path := hq'_path.map hf_inj
    obtain ⟨_, -, -, c, hc, hc_len⟩ :=
      hq'm_path.exists_isCycle_length_le_add_of_ne (isPath_of_length_eq_dist p hp_dist) hne
    have hge : 2 * (2 * m) ≤ c.length := Nat.cast_le.mp (hgirth ▸ hc.egirth_le_length)
    have hp_len' : (p : (leviGraph P L).Walk (f (Sum.inl ⟨z, hz⟩)) (f (Sum.inr ⟨l, hl⟩))).length =
        2 * d - 1 := hp_len
    change c.length ≤ (q'.map f).length +
        (p : (leviGraph P L).Walk (f (Sum.inl ⟨z, hz⟩)) (f (Sum.inr ⟨l, hl⟩))).length at hc_len
    rw [SimpleGraph.Walk.length_map, hp_len'] at hc_len; omega
  have hw_mem_q' : Sum.inl w ∈ (q'.map f).support :=
    hwalk_eq ▸ (by simp [p] : Sum.inl w ∈ p.support)
  rw [SimpleGraph.Walk.support_map, List.mem_map] at hw_mem_q'
  obtain ⟨⟨_, ha⟩ | ⟨_, _⟩, _, hu'⟩ := hw_mem_q'
  · exact (Sum.inl.inj hu') ▸ ha
  · cases hu'

private lemma subpolygon_mem_of_collinear {P L : Type*} [Membership P L] {m s t : ℕ}
    [IsThickGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t] (P' : Set P) (L' : Set L)
    [IsWeakGeneralizedPolygon ↥P' (SubgeometryLine P P' L') (2 * m)]
    [HasPolygonOrder ↥P' (SubgeometryLine P P' L') 1 t] {x z y : P} (hx : x ∈ P') (hz : z ∈ P')
    (hy : y ∈ P') (hy_opp : (leviGraph P L).edist (Sum.inl x) (Sum.inl y) = (2 * m : ℕ))
    (hxz : (leviGraph P L).edist (Sum.inl x) (Sum.inl z) = 2) :
    (leviGraph P L).edist (Sum.inl z) (Sum.inl y) = (2 * m - 2 : ℕ) := by
  classical
  let _ := IsThickGeneralizedPolygon.toIsGeneralizedPolygon (P := P) (L := L) (n := 2 * m)
  have hm2 : 2 ≤ m := IsGeneralizedPolygon.two_le_of_even (P := P) (L := L)
  obtain ⟨l, hxl, hzl⟩ := exists_line_of_edist_two (m := m) hxz
  have hxz_ne : x ≠ z := fun h ↦ by subst h; simp at hxz
  have hlL' := subpolygon_all_linesThrough_primal (m := m) (s := s) (t := t) P' L' hx hxl
  have hl_ed : (leviGraph P L).edist (Sum.inl y) (Sum.inr l) = (2 * m - 1 : ℕ) :=
    mem_leviSphere_iff.mp (inr_mem_leviSphere_two_mul_sub_one_of_inl_mem_leviSphere_two_mul
      (by rw [mem_leviSphere_iff, (leviGraph P L).edist_comm]; exact hy_opp) hxl)
  obtain ⟨w, ⟨hwl, hwy, -⟩, -⟩ := existsUnique_point_edist_even_of_line
    (P := P) (L := L) (m := m) (d := m) (by omega) le_rfl hl_ed
  have hwP' := subpolygon_closest_point_mem P' L' hy hlL' (by omega) le_rfl hl_ed hwl hwy
  have hwx_ne : w ≠ x := fun heq ↦ by
    rw [heq, (leviGraph P L).edist_comm, hy_opp] at hwy; have := Nat.cast_le.mp hwy.le; omega
  rw [subpolygon_pair_mem_eq (t := t) P' L' hlL' hx hz hwP'
    hxl hzl hwl hxz_ne hwx_ne.symm, (leviGraph P L).edist_comm]; exact hwy

private lemma walk_getVert_inr_succ {P L : Type*} [Membership P L] {u v : P ⊕ L}
    (p : (leviGraph P L).Walk u v) {k : ℕ} (hk : k < p.length) {x : P}
    (hx : p.getVert k = Sum.inl x) : ∃ l : L, p.getVert (k + 1) = Sum.inr l ∧ x ∈ l := by
  have hadj := p.adj_getVert_succ hk; rw [hx] at hadj
  rcases hv : p.getVert (k + 1) with _ | l
  · exact False.elim (by rw [hv] at hadj; exact hadj)
  · exact ⟨l, rfl, leviGraph_adj_inl_inr.mp (by rwa [hv] at hadj)⟩

private lemma walk_getVert_inl_succ {P L : Type*} [Membership P L] {u v : P ⊕ L}
    (p : (leviGraph P L).Walk u v) {k : ℕ} (hk : k < p.length) {l : L}
    (hl : p.getVert k = Sum.inr l) : ∃ x : P, p.getVert (k + 1) = Sum.inl x ∧ x ∈ l := by
  have hadj := p.adj_getVert_succ hk; rw [hl] at hadj
  rcases hv : p.getVert (k + 1) with x | _
  · exact ⟨x, rfl, leviGraph_adj_inr_inl.mp (by rwa [hv] at hadj)⟩
  · exact False.elim (by rw [hv] at hadj; exact hadj)

private lemma subpolygon_step_away_excludes {P L : Type*} [Membership P L] {m s t : ℕ}
    [IsThickGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t] {x z : P}
    (hxz : (leviGraph P L).edist (Sum.inl x) (Sum.inl z) ≠ 0)
    (hxz2 : (leviGraph P L).edist (Sum.inl x) (Sum.inl z) ≠ 2) :
    ∃ w₁ y₀ : P, (leviGraph P L).edist (Sum.inl x) (Sum.inl w₁) = 2 ∧
      (leviGraph P L).edist (Sum.inl x) (Sum.inl y₀) = (2 * m : ℕ) ∧
      (leviGraph P L).edist (Sum.inl w₁) (Sum.inl y₀) = (2 * m - 2 : ℕ) ∧
      (∀ (P' : Set P) (L' : Set L),
        IsWeakGeneralizedPolygon ↥P' (SubgeometryLine P P' L') (2 * m) →
        HasPolygonOrder ↥P' (SubgeometryLine P P' L') 1 t → x ∈ P' → y₀ ∈ P' → z ∉ P') ∧
      (∀ (P' : Set P) (L' : Set L),
        IsWeakGeneralizedPolygon ↥P' (SubgeometryLine P P' L') (2 * m) →
        HasPolygonOrder ↥P' (SubgeometryLine P P' L') 1 t → x ∈ P' → z ∈ P' → w₁ ∈ P') := by
  classical
  let _ := IsThickGeneralizedPolygon.toIsGeneralizedPolygon (P := P) (L := L) (n := 2 * m)
  obtain ⟨_, _⟩ := thick_finite_points_lines_primal (P := P) (L := L) m s t
  have hconn := IsGeneralizedPolygon.connected_leviGraph (P := P) (L := L) (n := 2 * m)
  have hdiam := IsGeneralizedPolygon.ediam_leviGraph (P := P) (L := L) (n := 2 * m)
  have hm2 : 2 ≤ m := IsGeneralizedPolygon.two_le_of_even (P := P) (L := L)
  have hs2 : 2 ≤ s := HasPolygonOrder.two_le_left (P := P) (L := L) (n := 2 * m) (t := t)
  have hdxz_le : (leviGraph P L).dist (Sum.inl x) (Sum.inl z) ≤ 2 * m := by
    have := SimpleGraph.edist_le_ediam (G := leviGraph P L) (u := Sum.inl x) (v := Sum.inl z)
    rw [← (hconn _ _).coe_dist_eq_edist] at this; exact Nat.cast_le.mp (this.trans hdiam.le)
  obtain ⟨j, hj_even⟩ := even_dist_leviGraph_inl_inl
    (lt_of_le_of_lt (SimpleGraph.edist_le_ediam.trans hdiam.le) (ENat.natCast_lt_top _))
  have hdist_xz : (leviGraph P L).dist (Sum.inl x) (Sum.inl z) = 2 * j := by rw [hj_even, two_mul]
  have hj2 : 2 ≤ j := by
    by_contra hlt; rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · apply hxz; rw [← (hconn _ _).coe_dist_eq_edist, hdist_xz]; simp
    · apply hxz2; rw [← (hconn _ _).coe_dist_eq_edist, hdist_xz]; simp
  have hjm : j ≤ m := by omega
  obtain ⟨p, hp_path, hp_len⟩ := hconn.exists_path_of_dist (Sum.inl x) (Sum.inl z)
  have hp_eq : p.length = 2 * j := hp_len.trans hdist_xz
  obtain ⟨l₁, hl1, hxl1⟩ := walk_getVert_inr_succ p (by omega) p.getVert_zero
  obtain ⟨w₁, hw1, hw1l1⟩ := walk_getVert_inl_succ p (by omega) hl1
  obtain ⟨l₂, hl2, hw1l2⟩ := walk_getVert_inr_succ p (by omega) hw1
  obtain ⟨w₂, hw2, hw2l2⟩ := walk_getVert_inl_succ p (by omega) hl2
  have hw1_ne_w2 : w₁ ≠ w₂ := fun heq ↦ by
    have := hp_path.getVert_injOn (by simp; omega : 2 ∈ Set.Iic p.length)
      (by simp; omega : 4 ∈ Set.Iic p.length) (by rw [hw1, hw2, heq]); omega
  obtain ⟨u, hu_l2, hu_not⟩ := (Set.ncard_pos (Set.toFinite _)).mp (by
    rw [Set.ncard_sdiff (Set.pair_subset hw1l2 hw2l2),
      HasPolygonOrder.ncard_pointsOn (P := P) (L := L) (s := s) (t := t) l₂,
      Set.ncard_pair hw1_ne_w2]; omega : 0 < ({pt : P | pt ∈ l₂} \ {w₁, w₂}).ncard)
  have hu_ne1 : u ≠ w₁ := fun h ↦ hu_not (Or.inl h)
  have hu_ne2 : u ≠ w₂ := fun h ↦ hu_not (Or.inr h)
  have hsubpath : ∀ (k : ℕ) (hk : k ≤ p.length) (v : P ⊕ L), p.getVert k = v →
      (leviGraph P L).edist (Sum.inl x) v = k ∧
      (leviGraph P L).edist v (Sum.inl z) = (2 * j - k : ℕ) := fun k hk v hv ↦ by
    have h := path_take_drop_edist (m := m) hp_path (by omega) hk hv; rwa [hp_eq] at h
  have ⟨hxw1_ed, _⟩ := hsubpath 2 (by omega) (Sum.inl w₁) hw1
  have ⟨_, hl1z_ed⟩ := hsubpath 1 (by omega) (Sum.inr l₁) hl1
  have ⟨hx_l2_ed, hl2z_ed⟩ := hsubpath 3 (by omega) (Sum.inr l₂) hl2
  have ⟨_, hw2z_ed⟩ := hsubpath 4 (by omega) (Sum.inl w₂) hw2
  have hu_ed : (leviGraph P L).edist (Sum.inl x) (Sum.inl u) = 4 := by
    obtain ⟨w, ⟨_, _, hw_other⟩, _⟩ := existsUnique_point_edist_even_of_line (P := P) (L := L)
      (m := m) (d := 2) (by omega) hm2 hx_l2_ed
    have hw_eq : w = w₁ := by
      by_contra hne; have := hw_other w₁ hw1l2 (fun h ↦ hne h.symm)
      rw [this] at hxw1_ed; have := Nat.cast_injective hxw1_ed; omega
    rw [hw_eq] at hw_other; exact hw_other u hu_l2 hu_ne1
  let r4 : (leviGraph P L).Walk (Sum.inl x) (Sum.inl u) :=
    .cons (leviGraph_adj_inl_inr.mpr hxl1) (.cons (leviGraph_adj_inr_inl.mpr hw1l1)
      (.cons (leviGraph_adj_inl_inr.mpr hw1l2) (.cons (leviGraph_adj_inr_inl.mpr hu_l2) .nil)))
  have hr4_path : r4.IsPath := isPath_of_length_eq_dist r4 (by
    rw [← (hconn _ _).coe_dist_eq_edist] at hu_ed; exact (Nat.cast_injective hu_ed).symm)
  obtain ⟨w_end, q, hq_path, hq_len, hq_dist, hq_sub⟩ :=
    extend_path_to_two_mul (m := m) r4 hr4_path (by rw [show r4.length = 4 from rfl]; omega)
  rcases hwend : w_end with y₀ | ln
  · subst hwend
    have hxy₀ : (leviGraph P L).edist (Sum.inl x) (Sum.inl y₀) = (2 * m : ℕ) := by
      rw [← (hconn _ _).coe_dist_eq_edist, ← hq_dist, hq_len]
    obtain ⟨kw1, hget_w1, hkw1_le⟩ :=
      SimpleGraph.Walk.mem_support_iff_exists_getVert.mp (hq_sub (Sum.inl w₁) (by simp [r4]))
    obtain ⟨ku, hget_u, hku_le⟩ :=
      SimpleGraph.Walk.mem_support_iff_exists_getVert.mp (hq_sub (Sum.inl u) (by simp [r4]))
    have ⟨hkw1_x, hw1_y0⟩ := path_take_drop_edist (m := m) hq_path hq_len.le hkw1_le hget_w1
    have ⟨hku_x, hu_y0⟩ := path_take_drop_edist (m := m) hq_path hq_len.le hku_le hget_u
    rw [hq_len, Nat.cast_injective (hkw1_x.symm.trans hxw1_ed)] at hw1_y0
    rw [hq_len, Nat.cast_injective (hku_x.symm.trans hu_ed)] at hu_y0
    have hl2_y0 : (leviGraph P L).edist (Sum.inl y₀) (Sum.inr l₂) = (2 * m - 3 : ℕ) := by
      refine le_antisymm ?_ ?_
      · calc (leviGraph P L).edist (Sum.inl y₀) (Sum.inr l₂)
            ≤ (leviGraph P L).edist (Sum.inl y₀) (Sum.inl u) +
              (leviGraph P L).edist (Sum.inl u) (Sum.inr l₂) := (leviGraph P L).edist_triangle
          _ = ((2 * m - 4 : ℕ) : ℕ∞) + 1 := by
              have hu_adj : (leviGraph P L).edist (Sum.inl u) (Sum.inr l₂) = 1 :=
                SimpleGraph.edist_eq_one_iff_adj.mpr
                  (leviGraph_adj_inl_inr (P := P) (L := L).mpr hu_l2)
              rw [(leviGraph P L).edist_comm, hu_y0, hu_adj]
          _ = (2 * m - 3 : ℕ) := by norm_cast; omega
      · have htri :=
          (leviGraph P L).edist_triangle (u := Sum.inl x) (v := Sum.inr l₂) (w := Sum.inl y₀)
        rw [hxy₀, hx_l2_ed,
          (leviGraph P L).edist_comm (u := Sum.inr l₂) (v := Sum.inl y₀)] at htri
        obtain ⟨d0, _, -, hd0⟩ := exists_edist_point_line_odd (P := P) (L := L) (m := m) y₀ l₂
        rw [hd0] at htri ⊢
        have := Nat.cast_le.mp (htri.trans_eq (Nat.cast_add 3 (2 * d0 - 1)).symm)
        exact Nat.cast_le.mpr (by omega)
    have hw1_mem : ∀ (P' : Set P) (L' : Set L),
        IsWeakGeneralizedPolygon ↥P' (SubgeometryLine P P' L') (2 * m) →
        HasPolygonOrder ↥P' (SubgeometryLine P P' L') 1 t → x ∈ P' → z ∈ P' → w₁ ∈ P' :=
      fun P' L' _ _ hxP' hzP' ↦ by
        have hw1_z := (hsubpath 2 (by omega) (Sum.inl w₁) hw1).2
        rw [(leviGraph P L).edist_comm] at hw1_z
        exact subpolygon_closest_point_mem (m := m) P' L' hzP'
          (subpolygon_all_linesThrough_primal (m := m) (s := s) (t := t) P' L' hxP' hxl1)
          (by omega) hjm (by rw [(leviGraph P L).edist_comm]; exact hl1z_ed) hw1l1 hw1_z
    refine ⟨w₁, y₀, hxw1_ed, hxy₀, hw1_y0, fun P' L' hW' hord' hxP' hy₀P' hzP' ↦ ?_, hw1_mem⟩
    have hw1P' := hw1_mem P' L' hW' hord' hxP' hzP'
    have hl2L' := subpolygon_all_linesThrough_primal (m := m) (s := s) (t := t) P' L' hw1P' hw1l2
    have hw2_z : (leviGraph P L).edist (Sum.inl z) (Sum.inl w₂) = (2 * (j - 1) - 2 : ℕ) := by
      rw [(leviGraph P L).edist_comm, hw2z_ed, show 2 * (j - 1) - 2 = 2 * j - 4 by omega]
    have hw2P' : w₂ ∈ P' := subpolygon_closest_point_mem (m := m) P' L' hzP' hl2L' (d := j - 1)
      (by omega) (by omega)
      (by rw [(leviGraph P L).edist_comm, hl2z_ed, show 2 * (j - 1) - 1 = 2 * j - 3 by omega])
      hw2l2 hw2_z
    have huP' : u ∈ P' := subpolygon_closest_point_mem (m := m) P' L' hy₀P' hl2L' (d := m - 1)
      (by omega) (by omega) (by rw [hl2_y0, show 2 * (m - 1) - 1 = 2 * m - 3 by omega])
      hu_l2 (by rw [(leviGraph P L).edist_comm, hu_y0, show 2 * (m - 1) - 2 = 2 * m - 4 by omega])
    exact hu_ne2 (subpolygon_pair_mem_eq (t := t) P' L' hl2L'
      hw1P' hw2P' huP' hw1l2 hw2l2 hu_l2 hw1_ne_w2 hu_ne1.symm).symm
  · exfalso; subst hwend; have hodd := odd_length_walk_inl_inr q
    rw [hq_len] at hodd; exact Nat.not_odd_iff_even.mpr ⟨m, two_mul m⟩ hodd

private lemma ncard_opp_dist_sub_two_le {P L : Type*} [Membership P L] {m s t : ℕ}
    [IsThickGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t]
    {x z₀ : P} (hxz₀ : (leviGraph P L).edist (Sum.inl x) (Sum.inl z₀) = 2) :
    {y : P | Sum.inl y ∈ leviSphere P L x (2 * m) ∧
      (leviGraph P L).edist (Sum.inl z₀) (Sum.inl y) = (2 * m - 2 : ℕ)}.ncard ≤
      s ^ (m - 1) * t ^ (m - 1) := by
  classical
  let _ := IsThickGeneralizedPolygon.toIsGeneralizedPolygon (P := P) (L := L) (n := 2 * m)
  obtain ⟨_, _⟩ := thick_finite_points_lines_primal (P := P) (L := L) m s t
  have hm2 : 2 ≤ m := IsGeneralizedPolygon.two_le_of_even (P := P) (L := L)
  let D : ℕ → Set (P ⊕ L) := fun r ↦ leviSphere P L z₀ r ∩ leviSphere P L x (r + 2)
  have hstep_deg : ∀ {r c : ℕ}, r + 1 ≤ 2 * m - 2 →
      (∀ u ∈ D r, {v : P ⊕ L | (leviGraph P L).Adj u v}.Finite ∧
        {v : P ⊕ L | (leviGraph P L).Adj u v}.ncard = c + 1) →
      (D (r + 1)).ncard ≤ (D r).ncard * c := fun {r c} hr2 hdeg ↦ by
    have hL := ncard_rel_le_mul_primal (D r) (D (r + 1)) (leviGraph P L).Adj fun u hu ↦ by
      obtain ⟨hfin, hcard⟩ := hdeg u hu
      obtain ⟨u₀, ⟨hadj₀, hu₀⟩, -⟩ :=
        existsUnique_adj_mem_leviSphere_sub_one (n := 2 * m) hu.2 (by omega) (by omega)
      have hle := Set.ncard_le_ncard (show {v : P ⊕ L | v ∈ D (r + 1) ∧ (leviGraph P L).Adj u v} ⊆
          {v : P ⊕ L | (leviGraph P L).Adj u v} \ {u₀} from fun v hv ↦ ⟨hv.2, fun heq ↦ by
        have := Nat.cast_injective
          ((mem_leviSphere_iff.mp (heq ▸ hv).1.2).symm.trans (mem_leviSphere_iff.mp hu₀)); omega⟩)
        hfin.sdiff
      rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hadj₀), Set.ncard_singleton, hcard] at hle
      omega
    have hR : (D (r + 1)).ncard * 1 ≤ {q : (P ⊕ L) × (P ⊕ L) |
        q.1 ∈ D r ∧ q.2 ∈ D (r + 1) ∧ (leviGraph P L).Adj q.1 q.2}.ncard := by
      rw [ncard_rel_swap_primal]
      refine mul_le_ncard_rel_primal (D (r + 1)) (D r) (fun v u ↦ (leviGraph P L).Adj u v)
        fun v hv ↦ ?_
      obtain ⟨u₀, ⟨hadj, hu₀_z⟩, -⟩ :=
        existsUnique_adj_mem_leviSphere_sub_one (n := 2 * m) hv.1 (by omega) (by omega)
      rw [Nat.add_sub_cancel] at hu₀_z
      rcases mem_leviSphere_sub_one_or_add_one_of_adj (by omega) hv.2 hadj with h | h
      · exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨u₀,
          ⟨hu₀_z, by simpa [show r + 1 + 2 - 1 = r + 2 by omega] using h⟩, hadj.symm⟩
      · have htri := (leviGraph P L).edist_triangle (u := Sum.inl x) (v := Sum.inl z₀) (w := u₀)
        rw [hxz₀, mem_leviSphere_iff.mp hu₀_z, mem_leviSphere_iff.mp h] at htri
        norm_cast at htri; omega
    have := hR.trans hL; rwa [mul_one] at this
  have hD_even : ∀ r : ℕ, r ≤ m - 1 → (D (2 * r)).ncard ≤ s ^ r * t ^ r := fun r ↦ by
    induction r with
    | zero =>
      intro _; exact ((Set.ncard_le_ncard (show D 0 ⊆ {Sum.inl z₀} from fun v hv ↦ by
        simpa [leviSphere_zero] using hv.1) (Set.toFinite _)).trans_eq
        (Set.ncard_singleton _)).trans_eq (by simp)
    | succ r ih =>
      intro hr
      have h1 : (D (2 * r + 1)).ncard ≤ (D (2 * r)).ncard * t :=
        hstep_deg (by omega) fun u hu ↦ by
          rcases u with p | _
          · exact ⟨HasPolygonOrder.finite_adj_leviGraph (s := s) (t := t) _,
              HasPolygonOrder.ncard_adj_leviGraph_inl (s := s) (t := t) p⟩
          · exact False.elim
              (Nat.not_odd_iff_even.mpr ⟨r, two_mul r⟩ (odd_of_inr_mem_leviSphere hu.1))
      have h2 : (D (2 * r + 2)).ncard ≤ (D (2 * r + 1)).ncard * s :=
        hstep_deg (by omega) fun u hu ↦ by
          rcases u with _ | l
          · exact False.elim
              (Nat.not_odd_iff_even.mpr (even_of_inl_mem_leviSphere hu.1) ⟨r, rfl⟩)
          · exact ⟨HasPolygonOrder.finite_adj_leviGraph (s := s) (t := t) _,
              HasPolygonOrder.ncard_adj_leviGraph_inr (s := s) (t := t) l⟩
      exact (h2.trans (Nat.mul_le_mul_right s (h1.trans (Nat.mul_le_mul_right t
        (ih (by omega)))))).trans_eq (by rw [pow_succ, pow_succ]; ring)
  calc {y : P | Sum.inl y ∈ leviSphere P L x (2 * m) ∧
        (leviGraph P L).edist (Sum.inl z₀) (Sum.inl y) = (2 * m - 2 : ℕ)}.ncard
      ≤ (Sum.inl '' (Sum.inl ⁻¹' D (2 * (m - 1)))).ncard := by
        rw [Set.ncard_image_of_injective _ Sum.inl_injective]
        exact Set.ncard_le_ncard (fun y ⟨hyx, hyz⟩ ↦
          ⟨by rw [mem_leviSphere_iff, hyz]; congr 1; omega,
            by simpa [show 2 * (m - 1) + 2 = 2 * m by omega] using hyx⟩) (Set.toFinite _)
    _ ≤ (D (2 * (m - 1))).ncard := Set.ncard_le_ncard (Set.image_preimage_subset Sum.inl _)
        (Set.toFinite _)
    _ ≤ s ^ (m - 1) * t ^ (m - 1) := hD_even (m - 1) le_rfl

private def cycWalk {V : Type*} {G : SimpleGraph V} (v : ℕ → V)
    (hadj : ∀ r, G.Adj (v r) (v (r + 1))) (s : ℕ) : ∀ len : ℕ, G.Walk (v s) (v (s + len))
  | 0 => .nil
  | n + 1 => (cycWalk v hadj s n).concat (hadj (s + n))

private lemma cycWalk_length {V : Type*} {G : SimpleGraph V} (v : ℕ → V)
    (hadj : ∀ r, G.Adj (v r) (v (r + 1))) (s len : ℕ) : (cycWalk v hadj s len).length = len := by
  induction len with | zero => rfl | succ _ ih => simp [cycWalk, ih]

private lemma cycWalk_getVert {V : Type*} {G : SimpleGraph V} (v : ℕ → V)
    (hadj : ∀ r, G.Adj (v r) (v (r + 1))) (s len k : ℕ) (hk : k ≤ len) :
    (cycWalk v hadj s len).getVert k = v (s + k) := by
  induction len with
  | zero => simp [show k = 0 by omega, cycWalk]
  | succ n ih =>
    rcases eq_or_lt_of_le hk with rfl | _
    · exact (congrArg (fun j ↦ (cycWalk v hadj s (n + 1)).getVert j)
        (cycWalk_length v hadj s (n + 1)).symm).trans (SimpleGraph.Walk.getVert_length _)
    · rw [cycWalk, SimpleGraph.Walk.concat_eq_append, SimpleGraph.Walk.getVert_append']
      simp [cycWalk_length, show k ≤ n by omega, ih (by omega)]

private lemma cycWalk_isPath {V : Type*} {G : SimpleGraph V} (v : ℕ → V)
    (hadj : ∀ r, G.Adj (v r) (v (r + 1))) (s len : ℕ)
    (hinj : ∀ i ≤ len, ∀ j ≤ len, v (s + i) = v (s + j) → i = j) :
    (cycWalk v hadj s len).IsPath := by
  induction len with
  | zero => exact .nil
  | succ n ih =>
    refine (ih fun i hi j hj hij ↦ hinj i (by omega) j (by omega) hij).concat ?_ (hadj (s + n))
    intro hm
    obtain ⟨k, hg, hk⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hm
    rw [cycWalk_length] at hk; rw [cycWalk_getVert v hadj s n k hk] at hg
    have := hinj k (by omega) (n + 1) le_rfl hg; omega

private lemma mod_sub_add_mod {M a b : ℕ} (hM : 0 < M) (ha : a < M) (hb : b < M) :
    (a + (b + M - a) % M) % M = b := by
  by_cases hab : a ≤ b
  · rw [show b + M - a = (b - a) + 1 * M by omega, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (by omega : b - a < M), show a + (b - a) = b by omega,
      Nat.mod_eq_of_lt hb]
  · rw [Nat.mod_eq_of_lt (by omega : b + M - a < M), show a + (b + M - a) = b + 1 * M by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

private lemma mod_sub_add_comm_eq {M a b : ℕ} (hM : 0 < M) (ha : a < M) (hb : b < M)
    (hne : a ≠ b) : (b + M - a) % M + (a + M - b) % M = M := by
  by_cases hab : a ≤ b
  · rw [show b + M - a = (b - a) + 1 * M by omega, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (by omega : b - a < M), Nat.mod_eq_of_lt (by omega : a + M - b < M)]; omega
  · rw [Nat.mod_eq_of_lt (by omega : b + M - a < M), show a + M - b = (a - b) + 1 * M by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : a - b < M)]; omega

private lemma exists_opp_shared_collinear {P L : Type*} [Membership P L] {m : ℕ}
    [IsThickGeneralizedPolygon P L (2 * m)]
    {x z₁ z₂ : P} (hz₁ : (leviGraph P L).edist (Sum.inl x) (Sum.inl z₁) = 2)
    (hz₂ : (leviGraph P L).edist (Sum.inl x) (Sum.inl z₂) = 2)
    {l₁ l₂ : L} (hx1 : x ∈ l₁) (hz1 : z₁ ∈ l₁) (hx2 : x ∈ l₂) (hz2 : z₂ ∈ l₂) (hl_ne : l₁ ≠ l₂) :
    ∃ y₀ : P, (leviGraph P L).edist (Sum.inl x) (Sum.inl y₀) = (2 * m : ℕ) ∧
      (leviGraph P L).edist (Sum.inl z₁) (Sum.inl y₀) = (2 * m - 2 : ℕ) ∧
      (leviGraph P L).edist (Sum.inl z₂) (Sum.inl y₀) = (2 * m - 2 : ℕ) := by
  classical
  let _ := IsThickGeneralizedPolygon.toIsGeneralizedPolygon (P := P) (L := L) (n := 2 * m)
  have hconn := IsGeneralizedPolygon.connected_leviGraph (P := P) (L := L) (n := 2 * m)
  have hgirth := IsGeneralizedPolygon.egirth_leviGraph (P := P) (L := L) (n := 2 * m)
  have hm2 : 2 ≤ m := IsGeneralizedPolygon.two_le_of_even (P := P) (L := L)
  have hPL := IsGeneralizedPolygon.instPartialLinear (P := P) (L := L) (n := 2 * m)
  have hxz1_ne : x ≠ z₁ := fun h ↦ by subst h; simp at hz₁
  have hxz2_ne : x ≠ z₂ := fun h ↦ by subst h; simp at hz₂
  let r4' : (leviGraph P L).Walk (Sum.inl z₁) (Sum.inl z₂) :=
    .cons (leviGraph_adj_inl_inr.mpr hz1) (.cons (leviGraph_adj_inr_inl.mpr hx1)
      (.cons (leviGraph_adj_inl_inr.mpr hx2) (.cons (leviGraph_adj_inr_inl.mpr hz2) .nil)))
  have hz12_ne : z₁ ≠ z₂ := fun h ↦ hl_ne (hPL.eq_of_ne_point hxz1_ne hx1 hz1 hx2 (h ▸ hz2))
  have hz12_ed : (leviGraph P L).edist (Sum.inl z₁) (Sum.inl z₂) = 4 := by
    have htri : (leviGraph P L).edist (Sum.inl z₁) (Sum.inl z₂) ≤ (4 : ℕ) := r4'.edist_le
    obtain ⟨k, hk⟩ := even_dist_leviGraph_inl_inl (lt_of_le_of_lt htri (ENat.natCast_lt_top _))
    have hk_le : (leviGraph P L).dist (Sum.inl z₁) (Sum.inl z₂) ≤ 4 := by
      rw [← (hconn _ _).coe_dist_eq_edist] at htri; exact Nat.cast_le.mp htri
    have hk2 : k = 2 := by
      by_contra hne; rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · exact hz12_ne (Sum.inl.inj ((hconn _ _).dist_eq_zero_iff.mp (by omega)))
      · obtain ⟨l', hz1l', hz2l'⟩ := exists_line_of_edist_two (m := m) (by
          rw [← (hconn _ _).coe_dist_eq_edist, hk]; rfl)
        have hl1' : l₁ ≠ l' := fun h ↦ hl_ne (hPL.eq_of_ne_point hxz2_ne hx1 (h ▸ hz2l') hx2 hz2)
        have hl2' : l₂ ≠ l' := fun h ↦ hl_ne (hPL.eq_of_ne_point hxz1_ne hx1 hz1 hx2 (h ▸ hz1l'))
        exact IsWeakGeneralizedPolygon.no_short_polygon (P := P) (L := L) (n := 2 * m) (k := 3)
          (by omega) (by omega)
          (hasOrdinaryPolygon_iff.mpr ⟨by omega, ![x, z₁, z₂], ![l₁, l', l₂],
            (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> tauto),
            (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> tauto),
            fun i ↦ by fin_cases i <;> simp [hx1, hz1, hz1l', hz2l', hx2, hz2]⟩)
    rw [← (hconn _ _).coe_dist_eq_edist, hk, hk2]; norm_num
  rcases eq_or_lt_of_le hm2 with rfl | hm3
  · obtain ⟨m₁, m₁', hm1, hm1', hm_ne⟩ :=
      IsWeakGeneralizedPolygon.two_le_linesThrough (P := P) (L := L) (n := 2 * 2) z₁
    obtain ⟨m₀, hz1m0, hm0l1⟩ : ∃ m₀ : L, z₁ ∈ m₀ ∧ m₀ ≠ l₁ :=
      if h : m₁ = l₁ then ⟨m₁', hm1', fun h2 ↦ hm_ne (h.trans h2.symm)⟩ else ⟨m₁, hm1, h⟩
    have hz2m0 : (leviGraph P L).edist (Sum.inl z₂) (Sum.inr m₀) = (2 * 2 - 1 : ℕ) :=
      mem_leviSphere_iff.mp (inr_mem_leviSphere_two_mul_sub_one_of_inl_mem_leviSphere_two_mul
        (by rw [mem_leviSphere_iff, (leviGraph P L).edist_comm]; exact hz12_ed) hz1m0)
    obtain ⟨y₀, ⟨hy₀m0, hy₀z2, -⟩, -⟩ := existsUnique_point_edist_even_of_line (P := P) (L := L)
      (m := 2) (d := 2) (by omega) le_rfl hz2m0
    have hy₀_ne_z1 : y₀ ≠ z₁ := fun h ↦
      absurd ((h ▸ hy₀z2).symm.trans ((leviGraph P L).edist_comm.trans hz12_ed)) (by decide)
    have hy₀_z1 : (leviGraph P L).edist (Sum.inl z₁) (Sum.inl y₀) = (2 * 2 - 2 : ℕ) := by
      have hle : (leviGraph P L).edist (Sum.inl z₁) (Sum.inl y₀) ≤ (2 : ℕ) :=
        (leviGraph P L).edist_triangle.trans_eq (by
          rw [SimpleGraph.edist_eq_one_iff_adj.mpr (leviGraph_adj_inl_inr.mpr hz1m0),
            SimpleGraph.edist_eq_one_iff_adj.mpr (leviGraph_adj_inr_inl.mpr hy₀m0)]; norm_cast)
      obtain ⟨k, hk⟩ := even_dist_leviGraph_inl_inl (lt_of_le_of_lt hle (ENat.natCast_lt_top _))
      have hkle : k ≤ 1 := by
        have := Nat.cast_le.mp ((hconn _ _).coe_dist_eq_edist.trans_le hle); omega
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · have hdist0 := (hconn _ _).dist_eq_zero_iff.mp (by omega)
        exact False.elim (hy₀_ne_z1 (Sum.inl.inj hdist0).symm)
      · rw [← (hconn _ _).coe_dist_eq_edist, hk]
    have hxm0 : (leviGraph P L).edist (Sum.inl x) (Sum.inr m₀) = 3 := by
      obtain ⟨d0, _, _, hd0⟩ := exists_edist_point_line_odd (P := P) (L := L) (m := 2) x m₀
      rcases (by omega : d0 = 1 ∨ d0 = 2) with rfl | rfl
      · exact False.elim (hm0l1 (hPL.eq_of_ne_point hxz1_ne
          (leviGraph_adj_inl_inr.mp (SimpleGraph.edist_eq_one_iff_adj.mp hd0)) hz1m0 hx1 hz1))
      · exact hd0
    refine ⟨y₀, ?_, hy₀_z1, hy₀z2⟩
    obtain ⟨w, ⟨_, _, hw_other⟩, -⟩ := existsUnique_point_edist_even_of_line (P := P) (L := L)
      (m := 2) (d := 2) (by omega) le_rfl hxm0
    have hw_eq : w = z₁ := by
      by_contra hne; have := hw_other z₁ hz1m0 (fun h ↦ hne h.symm)
      rw [this] at hz₁; exact absurd hz₁ (by decide)
    rw [hw_eq] at hw_other; exact hw_other y₀ hy₀m0 hy₀_ne_z1
  · have hr4'_path : r4'.IsPath := isPath_of_length_eq_dist r4' (by
      rw [← (hconn _ _).coe_dist_eq_edist] at hz12_ed
      exact (show r4'.length = 4 from rfl).trans (Nat.cast_injective hz12_ed).symm)
    obtain ⟨S, hS, hz1S, hz2S⟩ := IsWeakGeneralizedPolygon.exists_polygon_containing
      (P := P) (L := L) (n := 2 * m) (Sum.inl z₁) (Sum.inl z₂)
    obtain ⟨_, p_cyc, l_cyc, hp_inj, hl_inj, hinc, hS_eq⟩ :=
      (isOrdinaryPolygonSubgeometry_def (2 * m) S).mp hS
    let v_cyc : ℕ → P ⊕ L := fun r ↦
      if (r % (4 * m)) % 2 = 0 then Sum.inl (p_cyc ⟨(r % (4 * m)) / 2,
        Nat.div_lt_of_lt_mul (by have := Nat.mod_lt r (by omega : 0 < 4 * m); omega)⟩)
      else Sum.inr (l_cyc ⟨(r % (4 * m)) / 2,
        Nat.div_lt_of_lt_mul (by have := Nat.mod_lt r (by omega : 0 < 4 * m); omega)⟩)
    have hv_adj : ∀ r : ℕ, (leviGraph P L).Adj (v_cyc r) (v_cyc (r + 1)) := fun r ↦ by
      set r0 := r % (4 * m); have hr0 : r0 < 4 * m := Nat.mod_lt r (by omega)
      have hr1 : (r + 1) % (4 * m) = (r0 + 1) % (4 * m) := by simp [r0, Nat.add_mod]
      by_cases he : r0 % 2 = 0
      · simp only [v_cyc, r0, hr1, Nat.mod_eq_of_lt (by omega : r0 + 1 < 4 * m), he, ↓reduceIte,
          show (r0 + 1) % 2 ≠ 0 by omega, show (r0 + 1) / 2 = r0 / 2 by omega]
        exact leviGraph_adj_inl_inr.mpr (hinc ⟨r0 / 2, by omega⟩).1
      · by_cases htop : r0 + 1 < 4 * m
        · simp only [v_cyc, r0, hr1, Nat.mod_eq_of_lt htop, he, ↓reduceIte,
            show (r0 + 1) % 2 = 0 by omega, show (r0 + 1) / 2 = r0 / 2 + 1 by omega]
          simpa [Fin.ext_iff, Nat.mod_eq_of_lt (by omega : r0 / 2 + 1 < 2 * m)] using
            leviGraph_adj_inr_inl.mpr (hinc ⟨r0 / 2, by omega⟩).2
        · have hmod1 : (r0 + 1) % (4 * m) = 0 := by
            rw [show r0 = 4 * m - 1 by omega, Nat.sub_add_cancel (by omega), Nat.mod_self]
          have hm : (r0 / 2 + 1) % (2 * m) = 0 := by
            rw [show r0 / 2 = 2 * m - 1 by omega, Nat.sub_add_cancel (by omega), Nat.mod_self]
          simp only [v_cyc, r0, hr1, hmod1, Nat.zero_mod, ↓reduceIte, he]
          simpa [Fin.ext_iff, hm] using leviGraph_adj_inr_inl.mpr (hinc ⟨r0 / 2, by omega⟩).2
    have hv_inj : ∀ r₁ r₂ : ℕ, r₁ < 4 * m → r₂ < 4 * m → v_cyc r₁ = v_cyc r₂ → r₁ = r₂ := by
      intro r₁ r₂ h₁ h₂ heq
      by_cases e₁ : r₁ % 2 = 0 <;> by_cases e₂ : r₂ % 2 = 0 <;>
        simp only [v_cyc, Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂, e₁, e₂, ↓reduceIte] at heq
      · have := congrArg Fin.val (hp_inj (Sum.inl.inj heq)); simp only at this; omega
      · cases heq
      · cases heq
      · have := congrArg Fin.val (hl_inj (Sum.inr.inj heq)); simp only at this; omega
    have hmem_idx : ∀ u ∈ S, ∃ r < 4 * m, v_cyc r = u := fun u hu ↦ by
      rw [hS_eq] at hu; rcases hu with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact ⟨2 * i.val, by omega,
          by simp [v_cyc, Nat.mod_eq_of_lt (by omega : 2 * i.val < 4 * m)]⟩
      · exact ⟨2 * i.val + 1, by omega, by
          simp [v_cyc, Nat.mod_eq_of_lt (by omega : 2 * i.val + 1 < 4 * m),
            show (2 * i.val + 1) / 2 = i.val by omega]⟩
    obtain ⟨a, ha_lt, ha_eq⟩ := hmem_idx (Sum.inl z₁) hz1S
    obtain ⟨b, hb_lt, hb_eq⟩ := hmem_idx (Sum.inl z₂) hz2S
    have hab_ne : a ≠ b := fun h ↦ hz12_ne (Sum.inl.inj (ha_eq.symm.trans (h ▸ hb_eq)))
    have hv_mod_eq : ∀ {r₁ r₂ : ℕ}, r₁ % (4 * m) = r₂ % (4 * m) → v_cyc r₁ = v_cyc r₂ :=
      fun hmod ↦ by simp only [v_cyc, hmod]
    have hcyc_isPath : ∀ s len : ℕ, len < 4 * m → (cycWalk v_cyc hv_adj s len).IsPath :=
      fun s len hlen ↦ cycWalk_isPath v_cyc hv_adj s len fun i hi j hj hij ↦ by
        have heq := hv_inj _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
          (by simpa [v_cyc, Nat.mod_mod] using hij)
        set s0 := s % (4 * m); have hs0 : s0 < 4 * m := Nat.mod_lt s (by omega)
        have hsum_mod : (s0 + i) % (4 * m) = (s0 + j) % (4 * m) := by
          simpa [s0, Nat.add_mod] using heq
        have hstrip : ∀ u < 4 * m, (s0 + u) % (4 * m) =
            if s0 + u < 4 * m then s0 + u else s0 + u - 4 * m := fun u hu ↦ by
          split_ifs with hlt
          · exact Nat.mod_eq_of_lt hlt
          · conv_lhs => rw [show s0 + u = (s0 + u - 4 * m) + 1 * (4 * m) by omega]
            rw [Nat.add_mul_mod_self_right]; exact Nat.mod_eq_of_lt (by omega)
        rw [hstrip i (by omega), hstrip j (by omega)] at hsum_mod; split_ifs at hsum_mod <;> omega
    have hwalk_len4 : ∀ {w : (leviGraph P L).Walk (Sum.inl z₁) (Sum.inl z₂)},
        w.IsPath → w.length ≤ 2 * m → w.length = 4 := fun {w} hw_p hw_le ↦ by
      have hge : 4 ≤ w.length := Nat.cast_le.mp (hz12_ed ▸ w.edist_le)
      by_contra hne4
      obtain ⟨_, -, -, c, hc, hc_len⟩ :=
        hw_p.exists_isCycle_length_le_add_of_ne hr4'_path fun h ↦ hne4 (by subst h; rfl)
      have hge_c : 2 * (2 * m) ≤ c.length := Nat.cast_le.mp (hgirth ▸ hc.egirth_le_length)
      change c.length ≤ w.length + r4'.length at hc_len
      rw [show r4'.length = 4 from rfl] at hc_len; omega
    have hdir_or : (b + 4 * m - a) % (4 * m) = 4 ∨ (a + 4 * m - b) % (4 * m) = 4 := by
      let len1 := (b + 4 * m - a) % (4 * m); let len2 := (a + 4 * m - b) % (4 * m)
      have hsum : len1 + len2 = 4 * m := mod_sub_add_comm_eq (by omega) ha_lt hb_lt hab_ne
      by_cases hle1 : len1 ≤ 2 * m
      · left
        have hvb1 : v_cyc (a + len1) = Sum.inl z₂ :=
          (hv_mod_eq ((mod_sub_add_mod (by omega : 0 < 4 * m) ha_lt hb_lt).trans
            (Nat.mod_eq_of_lt hb_lt).symm)).trans hb_eq
        simpa [cycWalk_length] using hwalk_len4 ((SimpleGraph.Walk.isPath_copy _ _ _).mpr
          (hcyc_isPath a len1 (Nat.mod_lt _ (by omega))) :
            ((cycWalk v_cyc hv_adj a len1).copy ha_eq hvb1).IsPath)
          (by simpa [cycWalk_length] using hle1)
      · right
        have hva2 : v_cyc (b + len2) = Sum.inl z₁ :=
          (hv_mod_eq ((mod_sub_add_mod (by omega : 0 < 4 * m) hb_lt ha_lt).trans
            (Nat.mod_eq_of_lt ha_lt).symm)).trans ha_eq
        simpa [cycWalk_length] using hwalk_len4 (((SimpleGraph.Walk.isPath_copy _ _ _).mpr
          (hcyc_isPath b len2 (Nat.mod_lt _ (by omega)))).reverse :
            ((cycWalk v_cyc hv_adj b len2).copy hb_eq hva2).reverse.IsPath)
          (by simpa [cycWalk_length] using show len2 ≤ 2 * m by omega)
    have extract_from_dir : ∀ {u₁ u₂ : P} (r : (leviGraph P L).Walk (Sum.inl u₁) (Sum.inl u₂)),
        r.IsPath → r.length = 4 → r.getVert 2 = Sum.inl x →
        ∀ s : ℕ, v_cyc s = Sum.inl u₁ → v_cyc (s + 4) = Sum.inl u₂ →
        ∃ y₀ : P, (leviGraph P L).edist (Sum.inl x) (Sum.inl y₀) = (2 * m : ℕ) ∧
          (leviGraph P L).edist (Sum.inl u₁) (Sum.inl y₀) = (2 * m - 2 : ℕ) ∧
          (leviGraph P L).edist (Sum.inl u₂) (Sum.inl y₀) = (2 * m - 2 : ℕ) := by
      intro u₁ u₂ r hr_path hr_len hr2 s hs1 hs2
      let w : (leviGraph P L).Walk (Sum.inl u₁) (Sum.inl u₂) :=
        (cycWalk v_cyc hv_adj s 4).copy hs1 hs2
      have hw_eq : w = r := by
        by_contra hne
        obtain ⟨_, -, -, c, hc, hc_len⟩ := ((SimpleGraph.Walk.isPath_copy _ _ _).mpr
          (hcyc_isPath s 4 (by omega))).exists_isCycle_length_le_add_of_ne hr_path hne
        have hge_c : 2 * (2 * m) ≤ c.length := Nat.cast_le.mp (hgirth ▸ hc.egirth_le_length)
        simp [cycWalk_length, hr_len] at hc_len; omega
      have hx_s2 : v_cyc (s + 2) = Sum.inl x :=
        (show w.getVert 2 = v_cyc (s + 2) by
          simpa [w] using cycWalk_getVert v_cyc hv_adj s 4 2 (by omega)).symm.trans
          ((congrArg (fun q ↦ q.getVert 2) hw_eq).trans hr2)
      have heven : ((s + 2 + 2 * m) % (4 * m)) % 2 = 0 := by
        have hmod2 : ∀ n : ℕ, (n % (4 * m)) % 2 = n % 2 := fun n ↦
          Nat.mod_mod_of_dvd n ⟨2 * m, by ring⟩
        have hmod_s : (s % (4 * m)) % 2 = 0 := by
          by_contra hodd; simp only [v_cyc, hodd, ↓reduceIte] at hs1; cases hs1
        rw [hmod2]; have := hmod2 s; omega
      have hdiv_lt : (s + 2 + 2 * m) % (4 * m) / 2 < 2 * m :=
        Nat.div_lt_of_lt_mul (by have := Nat.mod_lt (s + 2 + 2 * m) (by omega : 0 < 4 * m); omega)
      let y₀ : P := p_cyc ⟨((s + 2 + 2 * m) % (4 * m)) / 2, hdiv_lt⟩
      have hy₀ : v_cyc (s + 2 + 2 * m) = Sum.inl y₀ := by
        simp only [v_cyc, heven, ↓reduceIte]; rfl
      let wA : (leviGraph P L).Walk (Sum.inl x) (Sum.inl y₀) :=
        (cycWalk v_cyc hv_adj (s + 2) (2 * m)).copy hx_s2 hy₀
      let wB : (leviGraph P L).Walk (Sum.inl y₀) (Sum.inl x) :=
        (cycWalk v_cyc hv_adj (s + 2 + 2 * m) (2 * m)).copy hy₀
          ((hv_mod_eq (show (s + 2 + 2 * m + 2 * m) % (4 * m) = (s + 2) % (4 * m) by
            rw [show s + 2 + 2 * m + 2 * m = (s + 2) + 1 * (4 * m) by ring,
              Nat.add_mul_mod_self_right])).trans hx_s2)
      have hwA_len : wA.length = 2 * m := by simp [wA, cycWalk_length]
      have hwB_len : wB.length = 2 * m := by simp [wB, cycWalk_length]
      have hwA_path : wA.IsPath :=
        (SimpleGraph.Walk.isPath_copy _ _ _).mpr (hcyc_isPath (s + 2) (2 * m) (by omega))
      have hwB_path : wB.IsPath :=
        (SimpleGraph.Walk.isPath_copy _ _ _).mpr (hcyc_isPath (s + 2 + 2 * m) (2 * m) (by omega))
      refine ⟨y₀, by rw [← (hconn _ _).coe_dist_eq_edist,
          ← dist_eq_length_of_isPath (m := m) wA hwA_path hwA_len.le, hwA_len], ?_, ?_⟩
      · have hwB_u1 : wB.getVert (2 * m - 2) = Sum.inl u₁ :=
          (show wB.getVert (2 * m - 2) = v_cyc (s + 2 + 2 * m + (2 * m - 2)) by
            simpa [wB] using cycWalk_getVert v_cyc hv_adj (s + 2 + 2 * m) (2 * m) (2 * m - 2)
              (by omega)).trans
            ((hv_mod_eq (by rw [show s + 2 + 2 * m + (2 * m - 2) = s + 1 * (4 * m) by omega,
              Nat.add_mul_mod_self_right])).trans hs1)
        rw [(leviGraph P L).edist_comm]
        simpa using (path_take_drop_edist (m := m) hwB_path hwB_len.le (by omega) hwB_u1).1
      · have hwA_u2 : wA.getVert 2 = Sum.inl u₂ :=
          (show wA.getVert 2 = v_cyc (s + 2 + 2) by
            simpa [wA] using cycWalk_getVert v_cyc hv_adj (s + 2) (2 * m) 2 (by omega)).trans
            (by simpa [show s + 2 + 2 = s + 4 by ring] using hs2)
        simpa [hwA_len] using
          (path_take_drop_edist (m := m) hwA_path hwA_len.le (by omega) hwA_u2).2
    rcases hdir_or with hdir | hdir
    · exact extract_from_dir r4' hr4'_path rfl rfl a ha_eq
        ((hv_mod_eq ((hdir ▸ mod_sub_add_mod (by omega : 0 < 4 * m) ha_lt hb_lt).trans
          (Nat.mod_eq_of_lt hb_lt).symm)).trans hb_eq)
    · obtain ⟨y₀, hxy₀, hyz₂, hyz₁⟩ := extract_from_dir r4'.reverse hr4'_path.reverse rfl
        (by rw [SimpleGraph.Walk.getVert_reverse]; rfl) b hb_eq
        ((hv_mod_eq ((hdir ▸ mod_sub_add_mod (by omega : 0 < 4 * m) hb_lt ha_lt).trans
          (Nat.mod_eq_of_lt ha_lt).symm)).trans ha_eq)
      exact ⟨y₀, hxy₀, hyz₁, hyz₂⟩

private lemma dotProduct_dual_eq_zero_bs {F P L : Type*} [Field F] [Membership P L] [Fintype P]
    {c u : P → F} (hc : c ∈ polygonCode F P L)
    (hu : u ∈ Submodule.euclideanDual (polygonCode F P L)) : c ⬝ᵥ u = 0 := by
  have hmem := mem_euclideanDual_polygonCode_iff.mp hu; rw [polygonCode_def] at hc
  induction hc using Submodule.span_induction with
  | mem _ hg => obtain ⟨l, rfl⟩ := hg; exact hmem l
  | zero => simp | add _ _ _ _ h₁ h₂ => rw [add_dotProduct, h₁, h₂, add_zero]
  | smul _ _ _ ih => rw [smul_dotProduct, ih, smul_zero]

private lemma primal_weight_and_support_line {F P L : Type*} [Field F] [DecidableEq F]
    [Membership P L] [Fintype P] {m s t : ℕ} [IsThickGeneralizedPolygon P L (2 * m)]
    [HasPolygonOrder P L s t] (hreg : IsRegularPolygon P L m t) {c : P → F}
    (hc : c ∈ polygonCode F P L) (hc0 : c ≠ 0) (hle_wt : hammingNorm c ≤ s + 1) :
    hammingNorm c = s + 1 ∧ ∃ l : L, Function.support c = {p : P | p ∈ l} := by
  classical
  let _ := IsThickGeneralizedPolygon.toIsGeneralizedPolygon (P := P) (L := L) (n := 2 * m)
  obtain ⟨_, _⟩ := thick_finite_points_lines_primal (P := P) (L := L) m s t
  have hm2 : 2 ≤ m := IsGeneralizedPolygon.two_le_of_even (P := P) (L := L)
  have hs2 : 2 ≤ s := HasPolygonOrder.two_le_left (P := P) (L := L) (n := 2 * m) (t := t)
  have ht2 : 2 ≤ t := HasPolygonOrder.two_le_right (P := P) (L := L) (n := 2 * m) (s := s)
  obtain ⟨x, hcx⟩ : ∃ x : P, c x ≠ 0 := by by_contra h; push Not at h; exact hc0 (funext h)
  let S' : Set P := Function.support c \ {x}
  have hS'_card : S'.ncard ≤ s := by
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr (Function.mem_support.mpr hcx)),
      Set.ncard_singleton, ncard_support_eq_hammingNorm]; omega
  let Opp : Set P := {y : P | Sum.inl y ∈ leviSphere P L x (2 * m)}
  have hOpp_card : Opp.ncard = s ^ m * t ^ (m - 1) := by
    have himg : leviSphere P L x (2 * m) = Sum.inl '' Opp := by
      ext v; rcases v with y | _
      · simp [Opp]
      · simp only [Set.mem_image, reduceCtorEq, and_false, exists_false, iff_false]
        exact fun hl ↦ Nat.not_odd_iff_even.mpr ⟨m, two_mul m⟩ (odd_of_inr_mem_leviSphere hl)
    have hsp := ncard_leviSphere_two_mul (P := P) (L := L) (m := m) (s := s) (t := t) x
    rwa [himg, Set.ncard_image_of_injective _ Sum.inl_injective] at hsp
  have hsub_ex : ∀ y ∈ Opp, ∃ (P' : Set P) (L' : Set L), x ∈ P' ∧ y ∈ P' ∧
      IsWeakGeneralizedPolygon ↥P' (SubgeometryLine P P' L') (2 * m) ∧
      HasPolygonOrder ↥P' (SubgeometryLine P P' L') 1 t ∧ (S' ∩ P').Nonempty := by
    intro y hy
    obtain ⟨P', L', hxP', hyP', hW', hord'⟩ :=
      (isRegularPolygon_def m t).mp hreg x y (isOpposite_iff.mpr (mem_leviSphere_iff.mp hy))
    obtain ⟨u, hu_dual, hu_sup, _⟩ := setIndicator_sub_bipartition_dual_mem
      (F := F) (P := P) (L := L) (m := m) (s := s) (t := t) P' L' ⟨x, hxP'⟩
    have hdot := dotProduct_dual_eq_zero_bs hc hu_dual
    refine ⟨P', L', hxP', hyP', hW', hord', ?_⟩
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [dotProduct, Finset.sum_eq_single x (fun p _ hpx ↦ by
      by_cases hpc : p ∈ Function.support c
      · by_cases hpP' : p ∈ P'
        · exact False.elim (Set.eq_empty_iff_forall_notMem.mp hempty p ⟨⟨hpc, hpx⟩, hpP'⟩)
        · rw [Function.notMem_support.mp (hu_sup.symm ▸ hpP' : p ∉ Function.support u), mul_zero]
      · rw [Function.notMem_support.mp hpc, zero_mul])
      (fun h ↦ (h (Finset.mem_univ x)).elim)] at hdot
    exact mul_ne_zero hcx (Function.mem_support.mp (hu_sup.symm ▸ hxP')) hdot
  let Cov : P → Set P := fun z ↦ {y : P | y ∈ Opp ∧
    ∃ (P' : Set P) (L' : Set L), x ∈ P' ∧ y ∈ P' ∧ z ∈ P' ∧
      IsWeakGeneralizedPolygon ↥P' (SubgeometryLine P P' L') (2 * m) ∧
      HasPolygonOrder ↥P' (SubgeometryLine P P' L') 1 t}
  have hcov_card_le : ∀ z ∈ S', (Cov z).ncard ≤ s ^ (m - 1) * t ^ (m - 1) ∧
      ((leviGraph P L).edist (Sum.inl x) (Sum.inl z) ≠ 2 →
        (Cov z).ncard < s ^ (m - 1) * t ^ (m - 1)) := fun z hz ↦ by
    have hzx : (leviGraph P L).edist (Sum.inl x) (Sum.inl z) ≠ 0 := fun h ↦ by
      rw [SimpleGraph.edist_eq_zero_iff, Sum.inl.injEq] at h; exact hz.2 h.symm
    by_cases hxz2 : (leviGraph P L).edist (Sum.inl x) (Sum.inl z) = 2
    · refine ⟨(Set.ncard_le_ncard
          (show Cov z ⊆ {y : P | Sum.inl y ∈ leviSphere P L x (2 * m) ∧
            (leviGraph P L).edist (Sum.inl z) (Sum.inl y) = (2 * m - 2 : ℕ)} from
        fun y ⟨hy_opp, P', L', hxP', hyP', hzP', _, _⟩ ↦
          ⟨hy_opp, subpolygon_mem_of_collinear (m := m) (s := s) (t := t) P' L' hxP' hzP' hyP'
            (mem_leviSphere_iff.mp hy_opp) hxz2⟩) (Set.toFinite _)).trans
        (ncard_opp_dist_sub_two_le (m := m) (s := s) (t := t) hxz2), fun hne ↦ absurd hxz2 hne⟩
    · obtain ⟨w₁, y₀, hxw1, hy₀_opp, hw1_y0, hy₀_excl, hw1_mem⟩ :=
        subpolygon_step_away_excludes (m := m) (s := s) (t := t) hzx hxz2
      let Box : Set P := {y : P | Sum.inl y ∈ leviSphere P L x (2 * m) ∧
        (leviGraph P L).edist (Sum.inl w₁) (Sum.inl y) = (2 * m - 2 : ℕ)}
      have hy₀_not : y₀ ∉ Cov z := fun ⟨_, P', L', hxP', hy₀P', hzP', hW', hord'⟩ ↦
        hy₀_excl P' L' hW' hord' hxP' hy₀P' hzP'
      have hlt_box : (Cov z).ncard < Box.ncard := Set.ncard_lt_ncard
        (Set.ssubset_iff_subset_ne.mpr ⟨fun y ⟨hy_opp, P', L', hxP', hyP', hzP', hW', hord'⟩ ↦
            ⟨hy_opp, subpolygon_mem_of_collinear (m := m) (s := s) (t := t) P' L' hxP'
              (hw1_mem P' L' hW' hord' hxP' hzP') hyP' (mem_leviSphere_iff.mp hy_opp) hxw1⟩,
          fun heq ↦ hy₀_not (heq ▸ ⟨mem_leviSphere_iff.mpr hy₀_opp, hw1_y0⟩)⟩) (Set.toFinite _)
      have hbox_le := ncard_opp_dist_sub_two_le (m := m) (s := s) (t := t) hxw1
      exact ⟨hlt_box.le.trans hbox_le, fun _ ↦ hlt_box.trans_le hbox_le⟩
  let CovF : P → Finset P := fun z ↦ (Cov z).toFinset
  have hcovF_nc : ∀ z : P, (CovF z).card = (Cov z).ncard := fun z ↦ by
    rw [← Set.ncard_coe_finset, Set.coe_toFinset]
  have hOpp_le_bi : s ^ m * t ^ (m - 1) ≤ (S'.toFinset.biUnion CovF).card := by
    rw [← hOpp_card, ← Set.coe_toFinset Opp, Set.ncard_coe_finset]
    exact Finset.card_le_card fun y hy ↦ by
      obtain ⟨P', L', hxP', hyP', hW', hord', ⟨z, hzS', hzP'⟩⟩ :=
        hsub_ex y (Set.mem_toFinset.mp hy)
      exact Finset.mem_biUnion.mpr ⟨z, Set.mem_toFinset.mpr hzS', Set.mem_toFinset.mpr
        ⟨Set.mem_toFinset.mp hy, P', L', hxP', hyP', hzP', hW', hord'⟩⟩
  have hOpp_le_sum : s ^ m * t ^ (m - 1) ≤ ∑ z ∈ S'.toFinset, (Cov z).ncard :=
    hOpp_le_bi.trans (Finset.card_biUnion_le.trans_eq (Finset.sum_congr rfl fun z _ ↦ hcovF_nc z))
  have hpow_s : s ^ m = s * s ^ (m - 1) := pow_eq_mul_pow_sub_one (by omega : 1 ≤ m)
  have hsum_ub : ∑ w ∈ S'.toFinset, (Cov w).ncard ≤ S'.ncard * (s ^ (m - 1) * t ^ (m - 1)) := by
    have h1 := Finset.sum_le_sum fun w hw ↦ (hcov_card_le w (Set.mem_toFinset.mp hw)).1
    rwa [Finset.sum_const, smul_eq_mul, ← Set.ncard_coe_finset, Set.coe_toFinset] at h1
  have hS'_eq_s : S'.ncard = s := by
    have hmul_le : s * (s ^ (m - 1) * t ^ (m - 1)) ≤ S'.ncard * (s ^ (m - 1) * t ^ (m - 1)) := by
      simpa [hpow_s, mul_assoc] using hOpp_le_sum.trans hsum_ub
    have := Nat.le_of_mul_le_mul_right hmul_le
      (Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _)); omega
  have hwt_eq : hammingNorm c = s + 1 := by
    have h1 : (Function.support c).ncard = S'.ncard + 1 := by
      rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr (Function.mem_support.mpr hcx)),
        Set.ncard_singleton]
      have hpos : 1 ≤ (Function.support c).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨x, hcx⟩
      omega
    rw [← ncard_support_eq_hammingNorm, h1, hS'_eq_s]
  have hall_collinear : ∀ z ∈ S', (leviGraph P L).edist (Sum.inl x) (Sum.inl z) = 2 :=
    fun z hz ↦ by
      by_contra hne2
      have hsum_lt :
          ∑ w ∈ S'.toFinset, (Cov w).ncard < S'.ncard * (s ^ (m - 1) * t ^ (m - 1)) := by
        have h1 := Finset.sum_lt_sum (fun w hw ↦ (hcov_card_le w (Set.mem_toFinset.mp hw)).1)
          ⟨z, Set.mem_toFinset.mpr hz, (hcov_card_le z hz).2 hne2⟩
        rwa [Finset.sum_const, smul_eq_mul, ← Set.ncard_coe_finset, Set.coe_toFinset] at h1
      have hopp_lt : s ^ m * t ^ (m - 1) < S'.ncard * (s ^ (m - 1) * t ^ (m - 1)) :=
        lt_of_le_of_lt hOpp_le_sum hsum_lt
      rw [hS'_eq_s, ← mul_assoc, ← hpow_s] at hopp_lt; exact lt_irrefl _ hopp_lt
  obtain ⟨z₀, hz₀⟩ := (Set.ncard_pos (Set.toFinite _)).mp (by omega : 0 < S'.ncard)
  have hz₀_ed := hall_collinear z₀ hz₀
  obtain ⟨l, hxl, hz₀l⟩ := exists_line_of_edist_two (m := m) hz₀_ed
  have hall_on_l : ∀ z ∈ S', z ∈ l := fun z hz ↦ by
    have hz_ed := hall_collinear z hz
    obtain ⟨l', hxl', hzl'⟩ := exists_line_of_edist_two (m := m) hz_ed
    by_cases hl_eq : l' = l
    · exact hl_eq ▸ hzl'
    · exfalso
      obtain ⟨y₀, hy₀_opp, hy₀_z0, hy₀_z⟩ :=
        exists_opp_shared_collinear (m := m) hz₀_ed hz_ed hxl hz₀l hxl' hzl' (Ne.symm hl_eq)
      obtain ⟨P', L', hxP', hy₀P', hW', hord'⟩ :=
        (isRegularPolygon_def m t).mp hreg x y₀ (isOpposite_iff.mpr hy₀_opp)
      have hmem_z : ∀ {w : P} {lw : L}, x ∈ lw → w ∈ lw →
          (leviGraph P L).edist (Sum.inl w) (Sum.inl y₀) = (2 * m - 2 : ℕ) → w ∈ P' :=
        fun {w} {lw} hxlw hwlw hyw ↦ by
          have hl_opp : Sum.inr lw ∈ leviSphere P L y₀ (2 * m - 1) :=
            inr_mem_leviSphere_two_mul_sub_one_of_inl_mem_leviSphere_two_mul
              (by rw [mem_leviSphere_iff, (leviGraph P L).edist_comm]; exact hy₀_opp) hxlw
          exact subpolygon_closest_point_mem (m := m) P' L' hy₀P'
            (subpolygon_all_linesThrough_primal (m := m) (s := s) (t := t) P' L' hxP' hxlw)
            (by omega) le_rfl (mem_leviSphere_iff.mp hl_opp) hwlw
            (by rw [(leviGraph P L).edist_comm]; exact hyw)
      have hz_ne_z0 : z ≠ z₀ := fun heq ↦ by
        subst heq
        have hxz' : x ≠ z := fun h ↦ hz.2 h.symm
        exact hl_eq ((IsGeneralizedPolygon.instPartialLinear (P := P) (L := L)
          (n := 2 * m)).eq_of_ne_point hxz' hxl' hzl' hxl hz₀l)
      let T := S'.toFinset.erase z₀
      have hcard_lt : (S'.toFinset.biUnion CovF).card < ∑ w ∈ S'.toFinset, (Cov w).ncard := by
        have hpos : 0 < (CovF z₀ ∩ T.biUnion CovF).card := Finset.card_pos.mpr ⟨y₀,
          Finset.mem_inter.mpr ⟨Set.mem_toFinset.mpr
            ⟨mem_leviSphere_iff.mpr hy₀_opp, P', L', hxP',
              hy₀P', hmem_z hxl hz₀l hy₀_z0, hW', hord'⟩,
            Finset.mem_biUnion.mpr ⟨z, Finset.mem_erase.mpr ⟨hz_ne_z0, Set.mem_toFinset.mpr hz⟩,
              Set.mem_toFinset.mpr ⟨mem_leviSphere_iff.mpr hy₀_opp, P', L', hxP', hy₀P',
                hmem_z hxl' hzl' hy₀_z, hW', hord'⟩⟩⟩⟩
        have h2 : (T.biUnion CovF).card ≤ ∑ w ∈ T, (CovF w).card := Finset.card_biUnion_le
        have h3 : ∑ w ∈ S'.toFinset, (Cov w).ncard = (CovF z₀).card + ∑ w ∈ T, (CovF w).card := by
          simp_rw [← hcovF_nc]
          exact (Finset.add_sum_erase S'.toFinset (fun w ↦ (CovF w).card)
            (Set.mem_toFinset.mpr hz₀)).symm
        have hunion_eq : S'.toFinset.biUnion CovF = CovF z₀ ∪ T.biUnion CovF := by
          ext y; simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_erase, T]
          exact ⟨fun ⟨w, hw, hyw⟩ ↦ if hw0 : w = z₀ then Or.inl (hw0 ▸ hyw)
              else Or.inr ⟨w, ⟨hw0, hw⟩, hyw⟩,
            fun h ↦ h.elim (fun hy0 ↦ ⟨z₀, Set.mem_toFinset.mpr hz₀, hy0⟩)
              fun ⟨w, ⟨_, hw⟩, hyw⟩ ↦ ⟨w, hw, hyw⟩⟩
        have := Finset.card_union_add_card_inter (CovF z₀) (T.biUnion CovF); rw [hunion_eq]; omega
      have hOpp_lt : s ^ m * t ^ (m - 1) < S'.ncard * (s ^ (m - 1) * t ^ (m - 1)) :=
        lt_of_lt_of_le (hOpp_le_bi.trans_lt hcard_lt) hsum_ub
      rw [hS'_eq_s, ← mul_assoc, ← hpow_s] at hOpp_lt; exact lt_irrefl _ hOpp_lt
  exact ⟨hwt_eq, l, Set.eq_of_subset_of_ncard_le (fun p hp ↦
      if hpx : p = x then hpx ▸ hxl else hall_on_l p ⟨hp, hpx⟩)
    (by rw [ncard_support_eq_hammingNorm, hwt_eq,
      HasPolygonOrder.ncard_pointsOn (P := P) (L := L) (s := s) (t := t) l]) (Set.toFinite _)⟩

end PrimalHelpers

/-- **Bagchi–Sastry Primal Code Theorem (`\label{BS}`(ii), `main.tex` lines 215–216)**:
Let `(P, L)` be a finite thick generalised `(2 * m)`-gon (`2 ≤ m`) of order `(s, t)` and `F` any
field. Then the minimum distance of `polygonCode F P L` is at most `s + 1`. Moreover, if `(P, L)`
is regular (`IsRegularPolygon P L m t`), then equality holds and every codeword of weight `s + 1`
is a nonzero scalar multiple of a line incidence vector. -/
theorem bagchiSastry_primal_minDist {F P L : Type*} [Field F] [DecidableEq F] [Membership P L]
    [Fintype P] {m s t : ℕ} [IsThickGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t] :
    let C : Set (P → F) := (polygonCode F P L : Set (P → F))
    C.hammingMinDist ≤ s + 1 ∧
      (IsRegularPolygon P L m t →
        C.hammingMinDist = s + 1 ∧
        ∀ c ∈ polygonCode F P L, hammingNorm c = s + 1 →
          ∃ (lam : F) (l : L), lam ≠ 0 ∧ c = lam • lineIndicator F P l) := by
  classical
  dsimp only
  let _ := IsThickGeneralizedPolygon.toIsGeneralizedPolygon (P := P) (L := L) (n := 2 * m)
  obtain ⟨_, _⟩ := thick_finite_points_lines_primal (P := P) (L := L) m s t
  obtain ⟨l₀⟩ := IsGeneralizedPolygon.nonempty_lines (P := P) (L := L) (n := 2 * m)
  have hl₀_card : {p : P | p ∈ l₀}.ncard = s + 1 :=
    HasPolygonOrder.ncard_pointsOn (P := P) (L := L) (s := s) (t := t) l₀
  obtain ⟨p₀, hp₀l₀⟩ := (Set.ncard_pos (Set.toFinite _)).mp (by rw [hl₀_card]; omega)
  have hl₀_ne : lineIndicator F P l₀ ≠ 0 := fun h ↦ by
    have := congrFun h p₀; change lineIndicator F P l₀ p₀ = 0 at this
    rw [lineIndicator_def l₀, setIndicator_apply_of_mem hp₀l₀] at this; exact one_ne_zero this
  have hupper : (polygonCode F P L : Set (P → F)).hammingMinDist ≤ s + 1 := by
    have hle := Set.hammingMinDist_le_hammingNorm
      (polygonCode F P L).zero_mem (lineIndicator_mem_polygonCode l₀) hl₀_ne
    rwa [← ncard_support_eq_hammingNorm, support_lineIndicator, hl₀_card] at hle
  refine ⟨hupper, fun hreg ↦ ?_⟩
  have hmin_ge : ∀ c ∈ polygonCode F P L, c ≠ 0 → s + 1 ≤ hammingNorm c := fun c hc hc0 ↦ by
    by_contra hlt
    have := (primal_weight_and_support_line (m := m) (s := s) (t := t) hreg hc hc0 (by omega)).1
    omega
  have hlower : s + 1 ≤ (polygonCode F P L : Set (P → F)).hammingMinDist :=
    (Set.le_hammingMinDist_iff_hammingNorm (E := (polygonCode F P L).toAddSubgroup) fun hbot ↦ by
      have hmem : lineIndicator F P l₀ ∈ (polygonCode F P L).toAddSubgroup :=
        lineIndicator_mem_polygonCode l₀
      rw [hbot, AddSubgroup.mem_bot] at hmem; exact hl₀_ne hmem).mpr hmin_ge
  refine ⟨le_antisymm hupper hlower, fun c hc hwt ↦ ?_⟩
  have hc0 : c ≠ 0 := fun h0 ↦ by rw [h0, hammingNorm_zero] at hwt; omega
  obtain ⟨_, l, hsup⟩ :=
    primal_weight_and_support_line (m := m) (s := s) (t := t) hreg hc hc0 hwt.le
  have hl_card : {p : P | p ∈ l}.ncard = s + 1 :=
    HasPolygonOrder.ncard_pointsOn (P := P) (L := L) (s := s) (t := t) l
  obtain ⟨x, hxl⟩ := (Set.ncard_pos (Set.toFinite _)).mp (by rw [hl_card]; omega)
  have hcx : c x ≠ 0 := Function.mem_support.mp (hsup.symm ▸ hxl)
  let d : P → F := c - c x • lineIndicator F P l
  have hd_sub : Function.support d ⊆ {p : P | p ∈ l} \ {x} := fun p hp ↦ by
    rw [Function.mem_support] at hp; refine ⟨?_, fun hpx ↦ hp ?_⟩
    · by_contra hpl
      have hpc : c p = 0 := Function.notMem_support.mp (hsup.symm ▸ hpl)
      have hli : lineIndicator F P l p = 0 := lineIndicator_apply_of_notMem hpl
      exact hp (by
        change c p - c x * lineIndicator F P l p = 0
        rw [hpc, hli, mul_zero, sub_zero])
    · subst hpx; change c p - c p * lineIndicator F P l p = 0
      rw [lineIndicator_def l, setIndicator_apply_of_mem hxl, mul_one, sub_self]
  have hd_wt : hammingNorm d ≤ s := by
    have hle := Set.ncard_le_ncard hd_sub (Set.toFinite _)
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hxl), Set.ncard_singleton, hl_card,
      ncard_support_eq_hammingNorm] at hle; omega
  have hd0 : d = 0 := by
    by_contra hne
    have := hmin_ge d ((polygonCode F P L).sub_mem hc
      ((polygonCode F P L).smul_mem (c x) (lineIndicator_mem_polygonCode l))) hne
    omega
  exact ⟨c x, l, hcx, sub_eq_zero.mp hd0⟩

end Papers.arxiv_2511_07697
