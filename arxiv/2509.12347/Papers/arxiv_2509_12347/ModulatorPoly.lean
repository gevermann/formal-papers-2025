module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shyan Akmal, Tomohiro Koana, "Graph
   Coloring Below Guarantees via Co-Triangle Packing", arXiv:2509.12347,
   https://arxiv.org/abs/2509.12347. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Papers.arxiv_2509_12347.GraphGuarantees
public import Papers.arxiv_2509_12347.Pfaffian
public import Papers.arxiv_2509_12347.SquarefreeRing

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Modulator Clique-Cover Polynomial Characterization (`claim:poly-char`)

This module formalizes **Claim (`claim:poly-char`, `main.tex:626-703`)** from Section 3 of Akmal
and Koana (`arXiv:2509.12347`): given a finite graph `G` with a `K₃`-free modulator `S` and a
clique-cover type `(t₀, t₁)`, the coefficient of `∏_{v ∈ S} y_v` in
`F = Pf(B) · ∏_{i=1}^{t₀} Φ_i` over `SubsetConvRing S (MvPolynomial ModVar F)` is nonzero if and
only if `G` admits a clique cover of type `(t₀, t₁)`.

## Main definitions
- `HasCliqueCoverOfType`: clique covers of `G` with `t₀` cliques inside `S`, `t₁` cliques meeting
  `Sᶜ` in 1 vertex, and `(|Sᶜ| - t₁) / 2` cliques meeting `Sᶜ` in 2 vertices.
- `auxAdj`, `auxTarget`: auxiliary graph `H` on `Sᶜ ⊔ U` (`|U| = t₁`) and common-neighbor targets
  in `S`.
- `ModVar`, `phiPoly`, `modMatrix`, `modulatorPoly`: the symbolic matrix `B` and polynomial
  `F = Pf(B) · ∏ Φ_i` (`eq:Phi-poly`, `eq:Phi-i`, `eq:Fdef`, `main.tex:596-623`).

## Main results
- `isCliqueCoverable_iff_exists_type`: `G` is `k`-clique-coverable iff some valid type `(t₀, t₁)`
  with `t₀ ≤ |S|`, `t₁ ≤ |Sᶜ|`, `2 ∣ (|Sᶜ| - t₁)`, `t₀ + (t₁ + |Sᶜ|) / 2 ≤ k` has a clique cover.
- `claim_poly_char`: **Claim (`claim:poly-char`, `main.tex:626-703`)**, exact polynomial
  characterization over any nontrivial commutative ring `F`.
- `modulatorPoly_totalDegree_le`: `totalDegree ≤ t₀ + (|Sᶜ| + t₁) / 2`.
- `modulatorPoly_eval`: substitution of scalar evaluations commutes with Pfaffian and product.
-/

public section

namespace Papers.arxiv_2509_12347

open Finset SimpleGraph TauCeti Cslib.BitString

/-! ### Clique covers of type `(t₀, t₁)` and decomposition via `K₃`-free modulators -/

/-- A graph `G` has a **clique cover of type `(t₀, t₁)`** relative to `S` (`main.tex:528-538`) if
`t₁ ≤ |Sᶜ|`, `|Sᶜ| + t₁ = 2 * m` is even, and `V` partitions into `t₀` cliques disjoint from `Sᶜ`,
`t₁` cliques meeting `Sᶜ` in 1 vertex, and `m - t₁` cliques meeting `Sᶜ` in 2 vertices. -/
@[expose] def HasCliqueCoverOfType {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) (t₀ t₁ : ℕ) : Prop :=
  ∃ (m : ℕ), 2 * m = Sᶜ.card + t₁ ∧ t₁ ≤ Sᶜ.card ∧
    ∃ (C₀ : Fin t₀ → Finset V) (C₁ : Fin t₁ → Finset V) (C₂ : Fin (m - t₁) → Finset V),
      let parts : Fin t₀ ⊕ Fin t₁ ⊕ Fin (m - t₁) → Finset V := Sum.elim C₀ (Sum.elim C₁ C₂)
      (∀ x, G.IsClique (parts x : Set V)) ∧
      (∀ x y, x ≠ y → Disjoint (parts x) (parts y)) ∧
      (∀ v : V, ∃ x, v ∈ parts x) ∧
      (∀ i, (C₀ i ∩ Sᶜ).card = 0) ∧
      (∀ j, (C₁ j ∩ Sᶜ).card = 1) ∧
      (∀ ℓ, (C₂ ℓ ∩ Sᶜ).card = 2)

/-- Every clique of `G` meets the complement `Sᶜ` of a `K₃`-free modulator `S` in at most 2
vertices (`main.tex:526-527`). -/
lemma card_inter_compl_le_two_of_isK3FreeModulator {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} (hmod : IsK3FreeModulator G (S : Set V))
    {C : Finset V} (hC : G.IsClique (C : Set V)) : (C ∩ Sᶜ).card ≤ 2 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hgt
  let f : {x // x ∈ T} → {v : V // v ∈ (S : Set V)ᶜ} := fun x =>
    ⟨x.1, by simpa using (Finset.mem_inter.mp (hTsub x.2)).2⟩
  have hf_inj : Function.Injective f := fun a b h =>
    Subtype.ext (congrArg (fun z : {v : V // v ∈ (S : Set V)ᶜ} => z.1) h)
  let U : Finset {v : V // v ∈ (S : Set V)ᶜ} := Finset.univ.image f
  have hUcard : U.card = 3 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_coe, hTcard]
  have hUcl : (G.induce (S : Set V)ᶜ).IsNClique 3 U := by
    refine ⟨?_, hUcard⟩
    intro a ha b hb hab
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hb
    have hxy : x.1 ≠ y.1 := fun h => hab (Subtype.ext h)
    exact hC (Finset.mem_inter.mp (hTsub x.2)).1 (Finset.mem_inter.mp (hTsub y.2)).1 hxy
  exact hmod U hUcl

/-- Given a `K₃`-free modulator `S`, `G` is `k`-clique-coverable iff it has a clique cover of some
valid type `(t₀, t₁)` with `t₀ ≤ |S|`, `t₁ ≤ |Sᶜ|`, `2 ∣ (|Sᶜ| - t₁)`, and
`t₀ + (t₁ + |Sᶜ|) / 2 ≤ k` (`main.tex:535-541`). -/
theorem isCliqueCoverable_iff_exists_type {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} (hmod : IsK3FreeModulator G (S : Set V)) (k : ℕ) :
    IsCliqueCoverable G k ↔
      ∃ t₀ t₁, t₀ ≤ S.card ∧ t₁ ≤ Sᶜ.card ∧ 2 ∣ (Sᶜ.card - t₁) ∧
        t₀ + (t₁ + Sᶜ.card) / 2 ≤ k ∧ HasCliqueCoverOfType G S t₀ t₁ := by
  classical
  constructor
  · rintro ⟨P, hcl, hdisj, hcov⟩
    let Q : Fin k → Finset V := fun a => (P a).toFinset
    have hQmem : ∀ a v, v ∈ Q a ↔ v ∈ P a := fun a v => Set.mem_toFinset
    have hQcl : ∀ a, G.IsClique (Q a : Set V) := fun a u hu v hv huv =>
      hcl a ((hQmem a u).mp hu) ((hQmem a v).mp hv) huv
    have hQdisj : ∀ a b, a ≠ b → Disjoint (Q a) (Q b) := fun a b hab =>
      Finset.disjoint_left.mpr fun v hva hvb =>
        Set.disjoint_left.mp (hdisj a b hab) ((hQmem a v).mp hva) ((hQmem b v).mp hvb)
    let I : Finset (Fin k) := Finset.univ.filter fun a => (Q a).Nonempty
    let I₀ : Finset (Fin k) := I.filter fun a => (Q a ∩ Sᶜ).card = 0
    let I₁ : Finset (Fin k) := I.filter fun a => (Q a ∩ Sᶜ).card = 1
    let I₂ : Finset (Fin k) := I.filter fun a => (Q a ∩ Sᶜ).card = 2
    have hIpart : ∀ a ∈ I, a ∈ I₀ ∨ a ∈ I₁ ∨ a ∈ I₂ := fun a ha => by
      have hle := card_inter_compl_le_two_of_isK3FreeModulator hmod (hQcl a)
      simp only [I₀, I₁, I₂, Finset.mem_filter, ha, true_and]; omega
    have hI01 : Disjoint I₀ I₁ := Finset.disjoint_left.mpr fun a h0 h1 => by
      simp only [I₀, I₁, Finset.mem_filter] at h0 h1; omega
    have hI02 : Disjoint I₀ I₂ := Finset.disjoint_left.mpr fun a h0 h2 => by
      simp only [I₀, I₂, Finset.mem_filter] at h0 h2; omega
    have hI12 : Disjoint I₁ I₂ := Finset.disjoint_left.mpr fun a h1 h2 => by
      simp only [I₁, I₂, Finset.mem_filter] at h1 h2; omega
    have hIunion : I₀ ∪ (I₁ ∪ I₂) = I := by
      ext a; simp only [Finset.mem_union]
      exact ⟨by rintro (h | h | h) <;> exact (Finset.mem_filter.mp h).1, hIpart a⟩
    have hIcard : I₀.card + I₁.card + I₂.card = I.card := by
      rw [← hIunion, Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hI01, hI02⟩),
        Finset.card_union_of_disjoint hI12]; omega
    have hI0_le_S : I₀.card ≤ S.card := by
      have hsub : I₀.biUnion Q ⊆ S := by
        intro v hv
        obtain ⟨a, ha, hva⟩ := Finset.mem_biUnion.mp hv
        have hzero : (Q a ∩ Sᶜ).card = 0 := (Finset.mem_filter.mp ha).2
        by_contra hvS
        have hmem : v ∈ Q a ∩ Sᶜ := Finset.mem_inter.mpr ⟨hva, Finset.mem_compl.mpr hvS⟩
        exact absurd (Finset.card_pos.mpr ⟨v, hmem⟩) (by omega)
      have hpw : (I₀ : Set (Fin k)).PairwiseDisjoint Q := fun a _ b _ hab => hQdisj a b hab
      have hsum : ∑ a ∈ I₀, 1 ≤ ∑ a ∈ I₀, (Q a).card := Finset.sum_le_sum fun a ha =>
        Finset.card_pos.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
      rw [Finset.sum_const, smul_eq_mul, mul_one, ← Finset.card_biUnion hpw] at hsum
      exact hsum.trans (Finset.card_le_card hsub)
    have hSc_union : I.biUnion (fun a => Q a ∩ Sᶜ) = Sᶜ := by
      ext v; simp only [Finset.mem_biUnion, Finset.mem_inter]
      exact ⟨by rintro ⟨_, _, _, hv⟩; exact hv, fun hv => by
        obtain ⟨a, hva⟩ := hcov v
        have hvQ : v ∈ Q a := (hQmem a v).mpr hva
        exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ⟨v, hvQ⟩⟩, hvQ, hv⟩⟩
    have hSc_pw : (I : Set (Fin k)).PairwiseDisjoint (fun a => Q a ∩ Sᶜ) := fun a _ b _ hab =>
      (hQdisj a b hab).mono Finset.inter_subset_left Finset.inter_subset_left
    have hSc_sum : Sᶜ.card = I₁.card + 2 * I₂.card := by
      rw [← hSc_union, Finset.card_biUnion hSc_pw, ← hIunion,
        Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hI01, hI02⟩),
        Finset.sum_union hI12]
      have s0 : ∑ a ∈ I₀, (Q a ∩ Sᶜ).card = 0 :=
        Finset.sum_eq_zero fun a ha => (Finset.mem_filter.mp ha).2
      have s1 : ∑ a ∈ I₁, (Q a ∩ Sᶜ).card = I₁.card := by
        rw [Finset.sum_congr rfl fun a ha => (Finset.mem_filter.mp ha).2, Finset.sum_const,
          smul_eq_mul, mul_one]
      have s2 : ∑ a ∈ I₂, (Q a ∩ Sᶜ).card = 2 * I₂.card := by
        rw [Finset.sum_congr rfl fun a ha => (Finset.mem_filter.mp ha).2, Finset.sum_const,
          smul_eq_mul, mul_comm]
      omega
    let m := I₁.card + I₂.card
    have hI_le_k : I.card ≤ k := (Finset.card_le_univ I).trans (by simp)
    refine ⟨I₀.card, I₁.card, hI0_le_S, by omega, ⟨I₂.card, by omega⟩, by omega,
      m, by omega, by omega, ?_⟩
    let e0 : Fin I₀.card ≃ I₀ := (Finset.equivFin I₀).symm
    let e1 : Fin I₁.card ≃ I₁ := (Finset.equivFin I₁).symm
    let e2 : Fin (m - I₁.card) ≃ I₂ :=
      (Fin.castOrderIso (by omega : m - I₁.card = I₂.card)).toEquiv.trans (Finset.equivFin I₂).symm
    refine ⟨fun i => Q (e0 i).1, fun j => Q (e1 j).1, fun ℓ => Q (e2 ℓ).1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro (i | j | ℓ) <;> exact hQcl _
    · rintro (i | j | ℓ) (i' | j' | ℓ') hxy <;> dsimp only [Sum.elim_inl, Sum.elim_inr] <;>
        apply hQdisj
      · exact fun h => hxy (congrArg Sum.inl (e0.injective (Subtype.ext h)))
      · exact fun h => Finset.disjoint_left.mp hI01 (e0 i).2 (h ▸ (e1 j').2)
      · exact fun h => Finset.disjoint_left.mp hI02 (e0 i).2 (h ▸ (e2 ℓ').2)
      · exact fun h => Finset.disjoint_left.mp hI01 (h ▸ (e0 i').2) (e1 j).2
      · exact fun h => hxy (congrArg (Sum.inr ∘ Sum.inl) (e1.injective (Subtype.ext h)))
      · exact fun h => Finset.disjoint_left.mp hI12 (e1 j).2 (h ▸ (e2 ℓ').2)
      · exact fun h => Finset.disjoint_left.mp hI02 (h ▸ (e0 i').2) (e2 ℓ).2
      · exact fun h => Finset.disjoint_left.mp hI12 (h ▸ (e1 j').2) (e2 ℓ).2
      · exact fun h => hxy (congrArg (Sum.inr ∘ Sum.inr) (e2.injective (Subtype.ext h)))
    · intro v
      obtain ⟨a, hva⟩ := hcov v
      have hvQ : v ∈ Q a := (hQmem a v).mpr hva
      have haI : a ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ a, ⟨v, hvQ⟩⟩
      rcases hIpart a haI with h0 | h1 | h2
      · exact ⟨Sum.inl (e0.symm ⟨a, h0⟩), by simpa using hvQ⟩
      · exact ⟨Sum.inr (Sum.inl (e1.symm ⟨a, h1⟩)), by simpa using hvQ⟩
      · exact ⟨Sum.inr (Sum.inr (e2.symm ⟨a, h2⟩)), by simpa using hvQ⟩
    · intro i; exact (Finset.mem_filter.mp (e0 i).2).2
    · intro j; exact (Finset.mem_filter.mp (e1 j).2).2
    · intro ℓ; exact (Finset.mem_filter.mp (e2 ℓ).2).2
  · rintro ⟨t₀, t₁, _, _, _, hk, m, hm, ht1, C₀, C₁, C₂, hcl, hdisj, hcov, _, _, _⟩
    let parts : Fin t₀ ⊕ Fin t₁ ⊕ Fin (m - t₁) → Finset V := Sum.elim C₀ (Sum.elim C₁ C₂)
    have hcard_idx : Fintype.card (Fin t₀ ⊕ Fin t₁ ⊕ Fin (m - t₁)) = t₀ + m := by
      simp only [Fintype.card_sum, Fintype.card_fin]; omega
    have hle_k : t₀ + m ≤ k := by omega
    let eqv : (Fin t₀ ⊕ Fin t₁ ⊕ Fin (m - t₁)) ≃ Fin (t₀ + m) :=
      Fintype.equivFinOfCardEq hcard_idx
    let P : Fin k → Set V := fun a =>
      if h : a.val < t₀ + m then (parts (eqv.symm ⟨a.val, h⟩) : Set V) else ∅
    refine ⟨P, ?_, ?_, ?_⟩
    · intro a; dsimp only [P]; split_ifs with h
      · exact hcl _
      · simp
    · intro a b hab; dsimp only [P]; split_ifs with ha hb hb
      · have hne : eqv.symm ⟨a.val, ha⟩ ≠ eqv.symm ⟨b.val, hb⟩ := fun h =>
          hab (Fin.ext (congrArg (Fin.val : Fin (t₀ + m) → ℕ) (eqv.symm.injective h)))
        exact Finset.disjoint_coe.mpr (hdisj _ _ hne)
      · simp
      · simp
      · simp
    · intro v
      obtain ⟨x, hvx⟩ := hcov v
      let idx : Fin k := ⟨(eqv x).val, (eqv x).isLt.trans_le hle_k⟩
      refine ⟨idx, ?_⟩
      simp only [P, idx, (eqv x).isLt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
      exact hvx

/-! ### Auxiliary graph `H`, neighbor targets, and modulator polynomial `F` -/

/-- Auxiliary graph adjacency on `Fin (nBar + t₁)` (`main.tex:544-548`): indices `< nBar` encode
`Sᶜ` via `eSc`, and indices `nBar .. nBar + t₁ - 1` form the auxiliary independent set `U` joined
completely to `Sᶜ`. -/
@[expose] def auxAdj {V : Type*} {S : Finset V} {nBar : ℕ}
    (G : SimpleGraph V) (eSc : Fin nBar ≃ {v : V // v ∉ S}) (t₁ : ℕ)
    (u v : Fin (nBar + t₁)) : Prop :=
  if hu : u.val < nBar then
    if hv : v.val < nBar then G.Adj (eSc ⟨u.val, hu⟩).1 (eSc ⟨v.val, hv⟩).1 else True
  else v.val < nBar

lemma auxAdj_symm {V : Type*} {S : Finset V} {nBar : ℕ}
    {G : SimpleGraph V} {eSc : Fin nBar ≃ {v : V // v ∉ S}} {t₁ : ℕ}
    {u v : Fin (nBar + t₁)} (h : auxAdj G eSc t₁ u v) : auxAdj G eSc t₁ v u := by
  by_cases hu : u.val < nBar <;> by_cases hv : v.val < nBar <;>
    simp only [auxAdj, hu, hv, ↓reduceDIte] at h ⊢
  exact G.adj_symm h

lemma auxAdj_irrefl {V : Type*} {S : Finset V} {nBar : ℕ}
    {G : SimpleGraph V} {eSc : Fin nBar ≃ {v : V // v ∉ S}} {t₁ : ℕ}
    (u : Fin (nBar + t₁)) : ¬ auxAdj G eSc t₁ u u := by
  by_cases hu : u.val < nBar <;> simp only [auxAdj, hu, ↓reduceDIte]
  · exact G.loopless.irrefl _
  · exact not_false

lemma auxAdj_iff {V : Type*} {S : Finset V} {nBar : ℕ}
    (G : SimpleGraph V) (eSc : Fin nBar ≃ {v : V // v ∉ S}) (t₁ : ℕ)
    (u v : Fin (nBar + t₁)) :
    auxAdj G eSc t₁ u v ↔
      if hu : u.val < nBar then
        if hv : v.val < nBar then G.Adj (eSc ⟨u.val, hu⟩).1 (eSc ⟨v.val, hv⟩).1 else True
      else v.val < nBar := Iff.rfl

/-- Target common-neighbor subset of `S` for an edge `{u, v}` of `H` (`main.tex:608-617`). -/
noncomputable def auxTarget {V : Type*} {nBar : ℕ}
    (G : SimpleGraph V) (S : Finset V) (eSc : Fin nBar ≃ {v : V // v ∉ S}) (t₁ : ℕ)
    (u v : Fin (nBar + t₁)) : Finset S := by
  classical
  exact if hu : u.val < nBar then
    if hv : v.val < nBar then
      Finset.univ.filter fun s : S =>
        G.Adj (eSc ⟨u.val, hu⟩).1 s.1 ∧ G.Adj (eSc ⟨v.val, hv⟩).1 s.1
    else Finset.univ.filter fun s : S => G.Adj (eSc ⟨u.val, hu⟩).1 s.1
  else
    if hv : v.val < nBar then Finset.univ.filter fun s : S => G.Adj (eSc ⟨v.val, hv⟩).1 s.1
    else ∅

lemma mem_auxTarget_iff {V : Type*} {nBar : ℕ}
    (G : SimpleGraph V) (S : Finset V) (eSc : Fin nBar ≃ {v : V // v ∉ S}) (t₁ : ℕ)
    (u v : Fin (nBar + t₁)) (s : S) :
    s ∈ auxTarget G S eSc t₁ u v ↔
      if hu : u.val < nBar then
        if hv : v.val < nBar then
          G.Adj (eSc ⟨u.val, hu⟩).1 s.1 ∧ G.Adj (eSc ⟨v.val, hv⟩).1 s.1
        else G.Adj (eSc ⟨u.val, hu⟩).1 s.1
      else
        if hv : v.val < nBar then G.Adj (eSc ⟨v.val, hv⟩).1 s.1 else False := by
  classical
  unfold auxTarget
  by_cases hu : u.val < nBar <;> by_cases hv : v.val < nBar <;> simp [hu, hv]

/-- Index type for the indeterminates `Z = {z_{e,C}} ∪ {z_{i,C}}` (`main.tex:584-586`). -/
abbrev ModVar (N t₀ : ℕ) (S : Type*) := ((Fin N × Fin N) ⊕ Fin t₀) × Finset S

/-- Whether a subset `C : Finset S` forms a clique in `G`. -/
@[expose] def IsSubClique {V : Type*} {S : Finset V} (G : SimpleGraph V) (C : Finset S) : Prop :=
  G.IsClique ((C.map (Function.Embedding.subtype (· ∈ S))) : Set V)

lemma isSubClique_iff {V : Type*} {S : Finset V} (G : SimpleGraph V) (C : Finset S) :
    IsSubClique G C ↔ G.IsClique ((C.map (Function.Embedding.subtype (· ∈ S))) : Set V) := Iff.rfl

/-- Symbolic subset-convolution polynomial `Φ_idx[T]` (`eq:Phi-poly` / `eq:Phi-i`,
`main.tex:596, 604`) over `SubsetConvRing S (MvPolynomial (ModVar N t₀ S) F)`. -/
noncomputable def phiPoly {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) (N t₀ : ℕ) (F : Type*) [CommRing F]
    (idx : (Fin N × Fin N) ⊕ Fin t₀) (T : Finset S) :
    SubsetConvRing S (MvPolynomial (ModVar N t₀ S) F) := by
  classical
  exact ⟨fun C => if C ⊆ T ∧ IsSubClique G C then MvPolynomial.X (idx, C) else 0⟩

/-- Skew-symmetric symbolic matrix `B` over `SubsetConvRing S (MvPolynomial (ModVar N t₀ S) F)`
(`main.tex:561-565, 610-617`). -/
noncomputable def modMatrix {V : Type*} [DecidableEq V] {nBar : ℕ}
    (G : SimpleGraph V) (S : Finset V) (eSc : Fin nBar ≃ {v : V // v ∉ S})
    (t₀ t₁ : ℕ) (F : Type*) [CommRing F] :
    Matrix (Fin (nBar + t₁)) (Fin (nBar + t₁))
      (SubsetConvRing S (MvPolynomial (ModVar (nBar + t₁) t₀ S) F)) := by
  classical
  exact fun u v =>
    if auxAdj G eSc t₁ u v then
      if u < v then phiPoly G S (nBar + t₁) t₀ F (Sum.inl (u, v)) (auxTarget G S eSc t₁ u v)
      else if v < u then -phiPoly G S (nBar + t₁) t₀ F (Sum.inl (v, u)) (auxTarget G S eSc t₁ v u)
      else 0
    else 0

lemma modMatrix_lt_eq {V : Type*} [DecidableEq V] {nBar : ℕ}
    (G : SimpleGraph V) (S : Finset V) (eSc : Fin nBar ≃ {v : V // v ∉ S})
    (t₀ t₁ : ℕ) (F : Type*) [CommRing F] {u v : Fin (nBar + t₁)} (huv : u < v) :
    modMatrix G S eSc t₀ t₁ F u v =
      @ite _ (auxAdj G eSc t₁ u v) (Classical.propDecidable _)
        (phiPoly G S (nBar + t₁) t₀ F (Sum.inl (u, v)) (auxTarget G S eSc t₁ u v)) 0 := by
  classical
  simp only [modMatrix, huv, ↓reduceIte]

lemma modMatrix_diag_eq {V : Type*} [DecidableEq V] {nBar : ℕ}
    (G : SimpleGraph V) (S : Finset V) (eSc : Fin nBar ≃ {v : V // v ∉ S})
    (t₀ t₁ : ℕ) (F : Type*) [CommRing F] (u : Fin (nBar + t₁)) :
    modMatrix G S eSc t₀ t₁ F u u = 0 := by
  classical
  simp only [modMatrix, auxAdj_irrefl u, ↓reduceIte]

lemma modMatrix_gt_eq {V : Type*} [DecidableEq V] {nBar : ℕ}
    (G : SimpleGraph V) (S : Finset V) (eSc : Fin nBar ≃ {v : V // v ∉ S})
    (t₀ t₁ : ℕ) (F : Type*) [CommRing F] {u v : Fin (nBar + t₁)} (hvu : v < u) :
    modMatrix G S eSc t₀ t₁ F u v =
      @ite _ (auxAdj G eSc t₁ u v) (Classical.propDecidable _)
        (-phiPoly G S (nBar + t₁) t₀ F (Sum.inl (v, u)) (auxTarget G S eSc t₁ v u)) 0 := by
  classical
  simp only [modMatrix, not_lt_of_gt hvu, hvu, ↓reduceIte]

lemma isAlternating_modMatrix {V : Type*} [DecidableEq V] {nBar : ℕ}
    (G : SimpleGraph V) (S : Finset V) (eSc : Fin nBar ≃ {v : V // v ∉ S})
    (t₀ t₁ : ℕ) (F : Type*) [CommRing F] :
    IsAlternating (modMatrix G S eSc t₀ t₁ F) := by
  classical
  refine ⟨fun u => by simp [modMatrix, auxAdj_irrefl u], fun u v => ?_⟩
  dsimp only [modMatrix]
  by_cases hadj : auxAdj G eSc t₁ u v
  · have hadj' : auxAdj G eSc t₁ v u := auxAdj_symm hadj
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · simp only [hadj, hadj', hlt, not_lt_of_ge hlt.le, ↓reduceIte]
    · exact absurd hadj (auxAdj_irrefl u)
    · simp only [hadj, hadj', hgt, not_lt_of_ge hgt.le, ↓reduceIte, neg_neg]
  · have hadj' : ¬ auxAdj G eSc t₁ v u := fun h => hadj (auxAdj_symm h)
    simp only [hadj, hadj', ↓reduceIte, neg_zero]

/-- The modulator polynomial `F = Pf(B) · ∏_{i : Fin t₀} Φ_i` (`eq:Fdef`, `main.tex:622`). -/
noncomputable def modulatorPoly {V : Type*} [DecidableEq V] {nBar : ℕ}
    (G : SimpleGraph V) (S : Finset V) (eSc : Fin nBar ≃ {v : V // v ∉ S})
    (t₀ t₁ : ℕ) (F : Type*) [CommRing F] :
    SubsetConvRing S (MvPolynomial (ModVar (nBar + t₁) t₀ S) F) :=
  pfaffian (modMatrix G S eSc t₀ t₁ F) *
    ∏ i : Fin t₀, phiPoly G S (nBar + t₁) t₀ F (Sum.inr i) Finset.univ

/-! ### General product expansion in `SubsetConvRing` -/

private def disjointDecomps {S ι : Type*} [Fintype S] [DecidableEq S] [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (U : Finset S) : Finset (ι → Finset S) := by
  classical
  exact Finset.univ.filter fun π : ι → Finset S =>
    (∀ i ∉ s, π i = ∅) ∧
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (π i) (π j)) ∧
    s.biUnion π = U

private lemma subsetConvRing_prod_toFun_finset {S ι A : Type*}
    [Fintype S] [DecidableEq S] [Fintype ι] [DecidableEq ι] [CommRing A]
    (s : Finset ι) (f : ι → SubsetConvRing S A) (U : Finset S) :
    (∏ i ∈ s, f i).toFun U =
      ∑ π ∈ disjointDecomps s U, ∏ i ∈ s, (f i).toFun (π i) := by
  classical
  induction s using Finset.induction_on generalizing U with
  | empty =>
    rw [Finset.prod_empty, SubsetConvRing.one_toFun]
    by_cases hU : U = ∅
    · subst hU
      have hset : disjointDecomps (∅ : Finset ι) (∅ : Finset S) = {fun _ => ∅} := by
        ext π
        simp only [disjointDecomps, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, not_false_eq_true, forall_const, Finset.biUnion_empty, and_true,
          Finset.mem_singleton]
        exact ⟨fun h => funext h.1, fun h => ⟨fun _ => congrFun h _, fun _ h' => False.elim h'⟩⟩
      rw [ite_eq_left rfl, hset, Finset.sum_singleton, Finset.prod_empty]
    · have hset : disjointDecomps (∅ : Finset ι) U = ∅ := by
        ext π
        simp only [disjointDecomps, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.biUnion_empty, Finset.notMem_empty, iff_false]
        intro h; exact hU h.2.2.symm
      rw [ite_eq_right hU, hset, Finset.sum_empty]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, SubsetConvRing.mul_toFun, subsetConvolution]
    simp_rw [ih, Finset.mul_sum]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun (x : Σ _ : Finset S, ι → Finset S) _ => Function.update x.2 a x.1)
      ?_ ?_ ?_ ?_
    · intro ⟨A, π⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_powerset, disjointDecomps, Finset.mem_filter,
        Finset.mem_univ, true_and] at hx ⊢
      obtain ⟨hAU, hzero, hpw, hbi⟩ := hx
      refine ⟨fun i hi => ?_, fun i hi j hj hij => ?_, ?_⟩
      · have hia : i ≠ a := fun h => hi (h ▸ Finset.mem_insert_self a s)
        have his : i ∉ s := fun h => hi (Finset.mem_insert_of_mem h)
        rw [Function.update_of_ne hia]; exact hzero i his
      · rcases Finset.mem_insert.mp hi with rfl | his <;>
          rcases Finset.mem_insert.mp hj with rfl | hjs
        · exact absurd rfl hij
        · rw [Function.update_self, Function.update_of_ne hij.symm]
          exact disjoint_sdiff_self_right.mono_right
            (hbi ▸ Finset.subset_biUnion_of_mem π hjs)
        · rw [Function.update_of_ne hij, Function.update_self]
          exact disjoint_sdiff_self_right.symm.mono_left
            (hbi ▸ Finset.subset_biUnion_of_mem π his)
        · have hia : i ≠ a := fun h => ha (h ▸ his)
          have hja : j ≠ a := fun h => ha (h ▸ hjs)
          rw [Function.update_of_ne hia, Function.update_of_ne hja]
          exact hpw i his j hjs hij
      · rw [Finset.biUnion_insert, Function.update_self]
        have hcongr : s.biUnion (Function.update π a A) = s.biUnion π :=
          Finset.biUnion_congr rfl fun i hi =>
            Function.update_of_ne (fun h : i = a => ha (h ▸ hi)) _ _
        rw [hcongr, hbi, Finset.union_sdiff_of_subset hAU]
    · intro ⟨A, π⟩ hx ⟨B, ρ⟩ hy heq
      simp only [Finset.mem_sigma, disjointDecomps, Finset.mem_filter, Finset.mem_univ,
        true_and] at hx hy
      have hAB : A = B := by simpa only [Function.update_self] using congrFun heq a
      have hπρ : π = ρ := by
        funext i
        by_cases hia : i = a
        · rw [hia, hx.2.1 a ha, hy.2.1 a ha]
        · simpa only [Function.update_of_ne hia] using congrFun heq i
      subst hAB; subst hπρ; rfl
    · intro π hπ
      simp only [disjointDecomps, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
      obtain ⟨hzero, hpw, hbi⟩ := hπ
      let π' := Function.update π a ∅
      have hbi_eq : s.biUnion π' = s.biUnion π :=
        Finset.biUnion_congr rfl fun i hi =>
          Function.update_of_ne (fun h : i = a => ha (h ▸ hi)) _ _
      have hdisj : Disjoint (π a) (s.biUnion π) := by
        rw [Finset.disjoint_biUnion_right]
        intro i hi
        exact hpw a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
          (fun h : a = i => ha (h.symm ▸ hi))
      have hunion : π a ∪ s.biUnion π = U := by rw [← Finset.biUnion_insert, hbi]
      have hsdiff : U \ π a = s.biUnion π := by
        rw [← hunion, Finset.union_sdiff_cancel_left hdisj]
      refine ⟨⟨π a, π'⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_powerset, disjointDecomps, Finset.mem_filter,
          Finset.mem_univ, true_and]
        refine ⟨hunion ▸ Finset.subset_union_left, ?_, ?_, hbi_eq.trans hsdiff.symm⟩
        · intro i hi
          by_cases hia : i = a
          · subst hia; simp [π']
          · rw [show π' i = π i from Function.update_of_ne hia _ _]
            exact hzero i (by simp [hia, hi])
        · intro i hi j hj hij
          have hia : i ≠ a := fun h => ha (h ▸ hi)
          have hja : j ≠ a := fun h => ha (h ▸ hj)
          rw [show π' i = π i from Function.update_of_ne hia _ _,
            show π' j = π j from Function.update_of_ne hja _ _]
          exact hpw i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
      · funext i
        by_cases hia : i = a
        · subst hia; simp [π']
        · simp [π', Function.update_of_ne hia]
    · intro ⟨A, π⟩ _
      rw [Finset.prod_insert ha, Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun i hi => by
        rw [Function.update_of_ne (fun h : i = a => ha (h ▸ hi))]

/-- Product expansion in `SubsetConvRing S A` over a finite index type `ι`. -/
lemma subsetConvRing_prod_toFun {S ι A : Type*}
    [Fintype S] [DecidableEq S] [Fintype ι] [DecidableEq ι] [CommRing A]
    (f : ι → SubsetConvRing S A) (U : Finset S) :
    (∏ i : ι, f i).toFun U =
      ∑ π ∈ Finset.univ.filter (fun π : ι → Finset S =>
          (∀ i j, i ≠ j → Disjoint (π i) (π j)) ∧ Finset.univ.biUnion π = U),
        ∏ i : ι, (f i).toFun (π i) := by
  classical
  rw [subsetConvRing_prod_toFun_finset]
  congr 1; ext π; simp [disjointDecomps]

/-! ### Left-endpoint surjectivity for `PerfectMatching (Fin (2 * m))` -/

private lemma exists_leftEnd_eq {m : ℕ} (M : PerfectMatching (Fin (2 * m)))
    {u : Fin (2 * m)} (h : u < M.val u) : ∃ r : Fin m, leftEnd M r = u := by
  let L : Finset (Fin (2 * m)) := Finset.univ.filter fun v => v < M.val v
  let R : Finset (Fin (2 * m)) := Finset.univ.filter fun v => M.val v < v
  have hdisj : Disjoint L R := Finset.disjoint_left.mpr fun v hl hr => by
    simp only [L, R, Finset.mem_filter, Finset.mem_univ, true_and] at hl hr
    exact lt_asymm hl hr
  have hunion : L ∪ R = Finset.univ := by
    ext v; simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    exact lt_or_gt_of_ne (M.apply_ne v).symm
  have hbij : L.card = R.card := Finset.card_bij (fun v _ => M.val v)
    (fun v hv => by
      simp only [L, R, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      simpa only [M.apply_apply] using hv)
    (fun _ _ _ _ h' => M.val.injective h')
    (fun v hv => ⟨M.val v, by
      simp only [L, R, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      simpa only [M.apply_apply] using hv, M.apply_apply v⟩)
  have hLcard : L.card = m := by
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at hsum; omega
  have himg_sub : Finset.univ.image (leftEnd M) ⊆ L := fun v hv => by
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, leftEnd_lt_partner M r⟩
  have himg_card : (Finset.univ.image (leftEnd M)).card = m := by
    rw [Finset.card_image_of_injective _ (leftEnd M).injective, Finset.card_univ, Fintype.card_fin]
  have heq : Finset.univ.image (leftEnd M) = L :=
    Finset.eq_of_subset_of_card_le himg_sub (by omega)
  have huL : u ∈ Finset.univ.image (leftEnd M) :=
    heq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩
  obtain ⟨r, _, hr⟩ := Finset.mem_image.mp huL
  exact ⟨r, hr⟩

/-! ### Expansion of `modulatorPoly` and Claim (`claim:poly-char`, `main.tex:626-703`) -/

private lemma modMatrix_lt {V : Type*} [DecidableEq V] {nBar : ℕ}
    (G : SimpleGraph V) (S : Finset V) (eSc : Fin nBar ≃ {v : V // v ∉ S})
    (t₀ t₁ : ℕ) (F : Type*) [CommRing F] {u v : Fin (nBar + t₁)} (huv : u < v) :
    modMatrix G S eSc t₀ t₁ F u v =
      @ite _ (auxAdj G eSc t₁ u v) (Classical.propDecidable _)
        (phiPoly G S (nBar + t₁) t₀ F (Sum.inl (u, v)) (auxTarget G S eSc t₁ u v)) 0 :=
  modMatrix_lt_eq G S eSc t₀ t₁ F huv

private noncomputable def modFactor {V : Type*} [DecidableEq V] {nBar m : ℕ}
    (G : SimpleGraph V) (S : Finset V) (eSc : Fin nBar ≃ {v : V // v ∉ S})
    (t₀ t₁ : ℕ) (F : Type*) [CommRing F] (hN : 2 * m = nBar + t₁)
    (M : PerfectMatching (Fin (2 * m))) :
    Fin m ⊕ Fin t₀ → SubsetConvRing S (MvPolynomial (ModVar (nBar + t₁) t₀ S) F) :=
  Sum.elim
    (fun r =>
      modMatrix G S eSc t₀ t₁ F (Fin.cast hN (leftEnd M r)) (Fin.cast hN (M.val (leftEnd M r))))
    (fun i => phiPoly G S (nBar + t₁) t₀ F (Sum.inr i) Finset.univ)

private lemma modulatorPoly_toFun_univ_eq {V : Type*} [DecidableEq V] {nBar m : ℕ}
    (G : SimpleGraph V) (S : Finset V) (eSc : Fin nBar ≃ {v : V // v ∉ S})
    (t₀ t₁ : ℕ) (F : Type*) [CommRing F] (hN : 2 * m = nBar + t₁) :
    (modulatorPoly G S eSc t₀ t₁ F).toFun Finset.univ =
      ∑ M : PerfectMatching (Fin (2 * m)),
        ((pfaffianSign M : ℤ) : MvPolynomial (ModVar (nBar + t₁) t₀ S) F) *
          ∑ π ∈ Finset.univ.filter (fun π : Fin m ⊕ Fin t₀ → Finset S =>
              (∀ x y, x ≠ y → Disjoint (π x) (π y)) ∧ Finset.univ.biUnion π = Finset.univ),
            ∏ x : Fin m ⊕ Fin t₀, (modFactor G S eSc t₀ t₁ F hN M x).toFun (π x) := by
  classical
  have heven : (nBar + t₁) % 2 = 0 := by omega
  have hdiv : (nBar + t₁) / 2 = m := by omega
  dsimp only [modulatorPoly]
  rw [pfaffian_of_even _ heven]
  subst hdiv
  rw [pfaffianEven_eq_sum, Finset.sum_mul, SubsetConvRing.sum_toFun]
  refine Finset.sum_congr rfl fun M _ => ?_
  have hcast : (((pfaffianSign M : ℤ) : SubsetConvRing S
      (MvPolynomial (ModVar (nBar + t₁) t₀ S) F))) =
      SubsetConvRing.C ((pfaffianSign M : ℤ) : MvPolynomial (ModVar (nBar + t₁) t₀ S) F) := by
    rw [← map_intCast (SubsetConvRing.C_ringHom (S := S)
        (F := MvPolynomial (ModVar (nBar + t₁) t₀ S) F)),
      SubsetConvRing.C_ringHom_apply]
  rw [mul_assoc, hcast, SubsetConvRing.C_mul_toFun]
  congr 1
  have hprod : (∏ r : Fin ((nBar + t₁) / 2),
      ((modMatrix G S eSc t₀ t₁ F).submatrix (Fin.cast hN) (Fin.cast hN))
        (leftEnd M r) (M.val (leftEnd M r))) *
      ∏ i : Fin t₀, phiPoly G S (nBar + t₁) t₀ F (Sum.inr i) Finset.univ =
      ∏ x : Fin ((nBar + t₁) / 2) ⊕ Fin t₀, modFactor G S eSc t₀ t₁ F hN M x := by
    rw [Fintype.prod_sum_type]; rfl
  rw [hprod, subsetConvRing_prod_toFun]

private lemma matching_edge_of_auxAdj {V : Type*} {S : Finset V} {nBar m : ℕ}
    {G : SimpleGraph V} {eSc : Fin nBar ≃ {v : V // v ∉ S}} {t₁ : ℕ}
    (hN : 2 * m = nBar + t₁) {M : PerfectMatching (Fin (2 * m))}
    (hM : ∀ r : Fin m, auxAdj G eSc t₁ (Fin.cast hN (leftEnd M r))
      (Fin.cast hN (M.val (leftEnd M r)))) :
    (∀ u : Fin (2 * m), auxAdj G eSc t₁ (Fin.cast hN u) (Fin.cast hN (M.val u))) ∧
    (∀ r : Fin m, (leftEnd M r).val < nBar) := by
  have hall : ∀ u : Fin (2 * m), auxAdj G eSc t₁ (Fin.cast hN u) (Fin.cast hN (M.val u)) := by
    intro u
    rcases lt_or_gt_of_ne (M.apply_ne u).symm with hlt | hgt
    · obtain ⟨r, rfl⟩ := exists_leftEnd_eq M hlt; exact hM r
    · obtain ⟨r, hr⟩ := exists_leftEnd_eq M (u := M.val u) (by simpa [M.apply_apply] using hgt)
      have h' := hM r; rw [hr, M.apply_apply] at h'; exact auxAdj_symm h'
  refine ⟨hall, fun r => ?_⟩
  have hlt := Fin.lt_def.mp (leftEnd_lt_partner M r)
  have hadj := hM r
  dsimp only [auxAdj, Fin.cast] at hadj
  by_contra hge
  simp only [hge, ↓reduceDIte] at hadj; omega

private lemma isClique_insert_subClique {V : Type*} {G : SimpleGraph V}
    {S : Finset V} {C : Finset S} {v : V}
    (hC : IsSubClique G C) (hv : ∀ s ∈ C, G.Adj v s.1) :
    G.IsClique (insert v ((C.map (Function.Embedding.subtype (· ∈ S))) : Set V)) := by
  intro a ha b hb hab
  simp only [Set.mem_insert_iff, Finset.mem_coe, Finset.mem_map,
    Function.Embedding.coe_subtype] at ha hb
  rcases ha with rfl | ⟨s, hs, rfl⟩ <;> rcases hb with rfl | ⟨t, ht, rfl⟩
  · exact absurd rfl hab
  · exact hv t ht
  · exact G.adj_symm (hv s hs)
  · exact hC (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨s, hs, rfl⟩))
      (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨t, ht, rfl⟩)) hab

private lemma isClique_pair_subClique {V : Type*} {G : SimpleGraph V}
    {S : Finset V} {C : Finset S} {v w : V}
    (hC : IsSubClique G C) (hvw : G.Adj v w)
    (hv : ∀ s ∈ C, G.Adj v s.1) (hw : ∀ s ∈ C, G.Adj w s.1) :
    G.IsClique (insert v (insert w
      ((C.map (Function.Embedding.subtype (· ∈ S))) : Set V))) := by
  intro a ha b hb hab
  simp only [Set.mem_insert_iff] at ha hb
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · exact absurd rfl hab
  · rcases hb with rfl | hb
    · exact hvw
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb); exact hv t ht
  · rcases ha with rfl | ha
    · exact G.adj_symm hvw
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha); exact G.adj_symm (hv s hs)
  · exact isClique_insert_subClique hC hw ha hb hab

/-- **Claim (`claim:poly-char`, `main.tex:626-703`, Polynomial Characterization)**:
Over any nontrivial commutative ring `F`, for any finite graph `G`, subset `S`, and parameters
`(t₀, t₁)` with `t₁ ≤ |Sᶜ|` and `2 ∣ (|Sᶜ| - t₁)`, the coefficient of `∏_{v ∈ S} y_v` in
`modulatorPoly G S eSc t₀ t₁ F` is nonzero if and only if `G` has a clique cover of type `(t₀, t₁)`.
-/
theorem claim_poly_char {V : Type*} [Fintype V] [DecidableEq V] {nBar : ℕ}
    (G : SimpleGraph V) (S : Finset V) (eSc : Fin nBar ≃ {v : V // v ∉ S})
    (t₀ t₁ : ℕ) (F : Type*) [CommRing F] [Nontrivial F]
    (ht1 : t₁ ≤ nBar) (hpar : 2 ∣ (nBar - t₁)) :
    (modulatorPoly G S eSc t₀ t₁ F).toFun Finset.univ ≠ 0 ↔
      HasCliqueCoverOfType G S t₀ t₁ := by
  classical
  have hSc_card : Sᶜ.card = nBar := by
    have h1 : Fintype.card {v : V // v ∉ S} = Sᶜ.card := by
      rw [← Fintype.card_coe]; exact Fintype.card_congr (Equiv.subtypeEquivRight fun v => by simp)
    rw [← h1, ← Fintype.card_congr eSc, Fintype.card_fin]
  obtain ⟨t₂, ht₂⟩ := hpar
  let m := t₁ + t₂
  have hN : 2 * m = nBar + t₁ := by omega
  rw [modulatorPoly_toFun_univ_eq G S eSc t₀ t₁ F hN]
  constructor
  · -- Forward direction: nonzero coefficient yields a clique cover of type `(t₀, t₁)`.
    intro hne
    have hexM : ∃ M : PerfectMatching (Fin (2 * m)),
        ∃ π ∈ Finset.univ.filter (fun π : Fin m ⊕ Fin t₀ → Finset S =>
            (∀ x y, x ≠ y → Disjoint (π x) (π y)) ∧ Finset.univ.biUnion π = Finset.univ),
          ∏ x : Fin m ⊕ Fin t₀, (modFactor G S eSc t₀ t₁ F hN M x).toFun (π x) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      refine Finset.sum_eq_zero fun M _ => ?_
      rw [Finset.sum_eq_zero (fun π hπ => hall M π hπ), mul_zero]
    obtain ⟨M, π, hπmem, hprod_ne⟩ := hexM
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπmem
    obtain ⟨hπ_disj, hπ_union⟩ := hπmem
    have hfac_ne : ∀ x : Fin m ⊕ Fin t₀,
        (modFactor G S eSc t₀ t₁ F hN M x).toFun (π x) ≠ 0 := fun x hx =>
      hprod_ne (Finset.prod_eq_zero (Finset.mem_univ x) hx)
    have hcast_lt : ∀ r : Fin m, Fin.cast hN (leftEnd M r) < Fin.cast hN (M.val (leftEnd M r)) :=
      fun r => Fin.lt_def.mpr (leftEnd_lt_partner M r)
    have hM_adj : ∀ r : Fin m, auxAdj G eSc t₁ (Fin.cast hN (leftEnd M r))
        (Fin.cast hN (M.val (leftEnd M r))) := fun r => by
      have hr := hfac_ne (Sum.inl r)
      dsimp only [modFactor, Sum.elim_inl] at hr
      rw [modMatrix_lt G S eSc t₀ t₁ F (hcast_lt r)] at hr
      by_contra hna; rw [ite_eq_right hna] at hr; exact hr rfl
    obtain ⟨hM_all, hleft_lt⟩ := matching_edge_of_auxAdj hN hM_adj
    have hedge_ok : ∀ r : Fin m,
        π (Sum.inl r) ⊆ auxTarget G S eSc t₁ (Fin.cast hN (leftEnd M r))
          (Fin.cast hN (M.val (leftEnd M r))) ∧
        IsSubClique G (π (Sum.inl r)) := fun r => by
      have hr := hfac_ne (Sum.inl r)
      dsimp only [modFactor, Sum.elim_inl] at hr
      rw [modMatrix_lt G S eSc t₀ t₁ F (hcast_lt r), ite_eq_left (hM_adj r)] at hr
      dsimp only [phiPoly] at hr
      by_contra hnot; rw [ite_eq_right hnot] at hr; exact hr rfl
    have hpure_ok : ∀ i : Fin t₀, IsSubClique G (π (Sum.inr i)) := fun i => by
      have hi := hfac_ne (Sum.inr i)
      dsimp only [modFactor, Sum.elim_inr, phiPoly] at hi
      by_contra hnot
      rw [ite_eq_right (show ¬ (π (Sum.inr i) ⊆ Finset.univ ∧ IsSubClique G (π (Sum.inr i)))
        from fun h => hnot h.2)] at hi
      exact hi rfl
    let R₁ : Finset (Fin m) := Finset.univ.filter fun r => nBar ≤ (M.val (leftEnd M r)).val
    let R₂ : Finset (Fin m) := Finset.univ.filter fun r => (M.val (leftEnd M r)).val < nBar
    have hR1_card : R₁.card = t₁ := by
      let Uset : Finset (Fin (2 * m)) := Finset.univ.filter fun u => nBar ≤ u.val
      have hUcard : Uset.card = t₁ := by
        refine (Finset.card_bij (fun (j : Fin t₁) _ => (⟨nBar + j.val, by omega⟩ : Fin (2 * m)))
          (fun j _ => by simp [Uset])
          (fun _ _ _ _ h => Fin.ext (by
            have hv := congrArg (Fin.val : Fin (2 * m) → ℕ) h; dsimp only at hv; omega))
          (fun u hu => by
            simp only [Uset, Finset.mem_filter, Finset.mem_univ, true_and] at hu
            exact ⟨⟨u.val - nBar, by omega⟩, Finset.mem_univ _,
              Fin.ext (by dsimp only; omega)⟩)).symm.trans (by simp)
      rw [← hUcard]
      refine Finset.card_bij (fun r _ => M.val (leftEnd M r))
        (fun r hr => by simpa [R₁, Uset] using hr)
        (fun _ _ _ _ h => (leftEnd M).injective (M.val.injective h))
        (fun u hu => ?_)
      simp only [Uset, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hmu_lt : (M.val u).val < nBar := by
        have hadj := hM_all u
        dsimp only [auxAdj, Fin.cast] at hadj
        have hnot : ¬ u.val < nBar := by omega
        simp only [hnot, ↓reduceDIte] at hadj; exact hadj
      obtain ⟨r, hr⟩ := exists_leftEnd_eq M (u := M.val u)
        (by simpa [M.apply_apply] using (Fin.lt_def.mpr (by omega) : M.val u < u))
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, by rw [hr, M.apply_apply]; exact hu⟩,
        by rw [hr, M.apply_apply]⟩
    have hR2_card : R₂.card = m - t₁ := by
      have hdisj : Disjoint R₁ R₂ := Finset.disjoint_left.mpr fun r h1 h2 => by
        simp only [R₁, R₂, Finset.mem_filter] at h1 h2; omega
      have hunion : R₁ ∪ R₂ = Finset.univ := by
        ext r; simp only [R₁, R₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]; omega
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin, hR1_card] at hsum; omega
    let liftS : Finset S → Finset V := fun C => C.map (Function.Embedding.subtype (· ∈ S))
    have hlift_sub : ∀ C : Finset S, liftS C ⊆ S := fun C v hv => by
      obtain ⟨s, _, rfl⟩ := Finset.mem_map.mp hv; exact s.2
    let eR1 : Fin t₁ ≃ R₁ :=
      (Fin.castOrderIso hR1_card.symm).toEquiv.trans (Finset.equivFin R₁).symm
    let eR2 : Fin (m - t₁) ≃ R₂ :=
      (Fin.castOrderIso hR2_card.symm).toEquiv.trans (Finset.equivFin R₂).symm
    let C₀ : Fin t₀ → Finset V := fun i => liftS (π (Sum.inr i))
    let C₁ : Fin t₁ → Finset V := fun j =>
      let r := (eR1 j).1
      insert (eSc ⟨(leftEnd M r).val, hleft_lt r⟩).1 (liftS (π (Sum.inl r)))
    let C₂ : Fin (m - t₁) → Finset V := fun ℓ =>
      let r := (eR2 ℓ).1
      have hr2 : (M.val (leftEnd M r)).val < nBar := (Finset.mem_filter.mp (eR2 ℓ).2).2
      insert (eSc ⟨(leftEnd M r).val, hleft_lt r⟩).1
        (insert (eSc ⟨(M.val (leftEnd M r)).val, hr2⟩).1 (liftS (π (Sum.inl r))))
    -- Assign each vertex `v : V` its canonical part in `Fin t₀ ⊕ Fin t₁ ⊕ Fin (m - t₁)`
    -- to prove BOTH covering AND disjointness in one clean characterization!
    let partOfIdx : Fin m → Fin t₁ ⊕ Fin (m - t₁) := fun r =>
      if h : nBar ≤ (M.val (leftEnd M r)).val then
        Sum.inl (eR1.symm ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, h⟩⟩)
      else Sum.inr (eR2.symm ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, by omega⟩⟩)
    let parts : Fin t₀ ⊕ Fin t₁ ⊕ Fin (m - t₁) → Finset V := Sum.elim C₀ (Sum.elim C₁ C₂)
    have hmem_iff : ∀ (v : V) (x : Fin t₀ ⊕ Fin t₁ ⊕ Fin (m - t₁)),
        v ∈ parts x ↔
          (∃ hvS : v ∈ S,
            match x with
            | Sum.inl i => (⟨v, hvS⟩ : S) ∈ π (Sum.inr i)
            | Sum.inr (Sum.inl j) => (⟨v, hvS⟩ : S) ∈ π (Sum.inl (eR1 j).1)
            | Sum.inr (Sum.inr ℓ) => (⟨v, hvS⟩ : S) ∈ π (Sum.inl (eR2 ℓ).1)) ∨
          (∃ hvS : v ∉ S,
            let u : Fin (2 * m) := ⟨(eSc.symm ⟨v, hvS⟩).val, by omega⟩
            match x with
            | Sum.inl _ => False
            | Sum.inr (Sum.inl j) => u = leftEnd M (eR1 j).1
            | Sum.inr (Sum.inr ℓ) =>
                u = leftEnd M (eR2 ℓ).1 ∨ u = M.val (leftEnd M (eR2 ℓ).1)) := by
      have hSc_eq : ∀ {v : V} {hvS : v ∉ S} {k : Fin nBar},
          v = (eSc k).1 ↔ (eSc.symm ⟨v, hvS⟩).val = k.val := fun {v} {hvS} {k} => by
        constructor
        · intro h; exact congrArg Fin.val (eSc.symm_apply_eq.mpr (Subtype.ext h))
        · intro h; have hk : eSc.symm ⟨v, hvS⟩ = k := Fin.ext h
          exact (congrArg Subtype.val (eSc.symm_apply_eq.mp hk))
      intro v x
      rcases x with i | j | ℓ
      · simp only [parts, Sum.elim_inl, C₀, liftS, Finset.mem_map, Function.Embedding.coe_subtype,
          exists_false, or_false]
        exact ⟨fun ⟨s, hs, hEq⟩ => ⟨hEq ▸ s.2, by subst hEq; exact hs⟩,
          fun ⟨hvS, hs⟩ => ⟨⟨v, hvS⟩, hs, rfl⟩⟩
      · simp only [parts, Sum.elim_inr, Sum.elim_inl, C₁, Finset.mem_insert, liftS, Finset.mem_map,
          Function.Embedding.coe_subtype]
        constructor
        · rintro (rfl | ⟨s, hs, rfl⟩)
          · exact Or.inr ⟨(eSc _).2, Fin.ext (by simp)⟩
          · exact Or.inl ⟨s.2, hs⟩
        · rintro (⟨hvS, hs⟩ | ⟨hvS, hu⟩)
          · exact Or.inr ⟨⟨v, hvS⟩, hs, rfl⟩
          · left; exact (@hSc_eq v hvS ⟨(leftEnd M (eR1 j).1).val, hleft_lt _⟩).mpr
              (congrArg (Fin.val : Fin (2 * m) → ℕ) hu)
      · simp only [parts, Sum.elim_inr, C₂, Finset.mem_insert, liftS, Finset.mem_map,
          Function.Embedding.coe_subtype]
        constructor
        · rintro (rfl | rfl | ⟨s, hs, rfl⟩)
          · exact Or.inr ⟨(eSc _).2, Or.inl (Fin.ext (by simp))⟩
          · exact Or.inr ⟨(eSc _).2, Or.inr (Fin.ext (by simp))⟩
          · exact Or.inl ⟨s.2, hs⟩
        · rintro (⟨hvS, hs⟩ | ⟨hvS, hu | hu⟩)
          · exact Or.inr (Or.inr ⟨⟨v, hvS⟩, hs, rfl⟩)
          · left; exact (@hSc_eq v hvS ⟨(leftEnd M (eR2 ℓ).1).val, hleft_lt _⟩).mpr
              (congrArg (Fin.val : Fin (2 * m) → ℕ) hu)
          · right; left; exact (@hSc_eq v hvS ⟨(M.val (leftEnd M (eR2 ℓ).1)).val,
              (Finset.mem_filter.mp (eR2 ℓ).2).2⟩).mpr (congrArg (Fin.val : Fin (2 * m) → ℕ) hu)
    refine ⟨m, by omega, by omega, C₀, C₁, C₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro (i | j | ℓ)
      · exact hpure_ok i
      · dsimp only [Sum.elim_inr, Sum.elim_inl, C₁]
        set r := (eR1 j).1
        obtain ⟨hsub, hcl⟩ := hedge_ok r
        have hr1 : nBar ≤ (M.val (leftEnd M r)).val := (Finset.mem_filter.mp (eR1 j).2).2
        rw [Finset.coe_insert]
        refine isClique_insert_subClique hcl fun s hs => ?_
        have hsT := hsub hs; dsimp only [auxTarget, Fin.cast] at hsT
        have hnot : ¬ (M.val (leftEnd M r)).val < nBar := by omega
        simp only [hleft_lt r, hnot, ↓reduceDIte] at hsT
        exact (Finset.mem_filter.mp hsT).2
      · dsimp only [Sum.elim_inr, C₂]
        set r := (eR2 ℓ).1
        obtain ⟨hsub, hcl⟩ := hedge_ok r
        have hr2 : (M.val (leftEnd M r)).val < nBar := (Finset.mem_filter.mp (eR2 ℓ).2).2
        have hadj := hM_adj r; dsimp only [auxAdj, Fin.cast] at hadj
        simp only [hleft_lt r, hr2, ↓reduceDIte] at hadj
        rw [Finset.coe_insert, Finset.coe_insert]
        refine isClique_pair_subClique hcl hadj (fun s hs => ?_) (fun s hs => ?_)
        · have hsT := hsub hs; dsimp only [auxTarget, Fin.cast] at hsT
          simp only [hleft_lt r, hr2, ↓reduceDIte] at hsT
          exact (Finset.mem_filter.mp hsT).2.1
        · have hsT := hsub hs; dsimp only [auxTarget, Fin.cast] at hsT
          simp only [hleft_lt r, hr2, ↓reduceDIte] at hsT
          exact (Finset.mem_filter.mp hsT).2.2
    · -- Disjointness via `hmem_iff`!
      let idxOf : Fin t₀ ⊕ Fin t₁ ⊕ Fin (m - t₁) → Fin m ⊕ Fin t₀ := fun x =>
        match x with
        | Sum.inl i => Sum.inr i
        | Sum.inr (Sum.inl j) => Sum.inl (eR1 j).1
        | Sum.inr (Sum.inr ℓ) => Sum.inl (eR2 ℓ).1
      have hidxOf_inj : ∀ x y : Fin t₀ ⊕ Fin t₁ ⊕ Fin (m - t₁), x ≠ y →
          idxOf x ≠ idxOf y := by
        rintro (i | j | ℓ) (i' | j' | ℓ') hxy h
        · exact hxy (congrArg Sum.inl (Sum.inr.inj h))
        · exact absurd h (by simp [idxOf])
        · exact absurd h (by simp [idxOf])
        · exact absurd h (by simp [idxOf])
        · exact hxy (congrArg (Sum.inr ∘ Sum.inl) (eR1.injective (Subtype.ext (Sum.inl.inj h))))
        · have h1 := (Finset.mem_filter.mp (eR1 j).2).2
          have h2 := (Finset.mem_filter.mp (eR2 ℓ').2).2
          rw [Sum.inl.inj h] at h1; omega
        · exact absurd h (by simp [idxOf])
        · have h1 := (Finset.mem_filter.mp (eR2 ℓ).2).2
          have h2 := (Finset.mem_filter.mp (eR1 j').2).2
          rw [Sum.inl.inj h] at h1; omega
        · exact hxy (congrArg (Sum.inr ∘ Sum.inr) (eR2.injective (Subtype.ext (Sum.inl.inj h))))
      have hpart_unique : ∀ (u : Fin (2 * m)) (r₁ r₂ : Fin m),
          (u = leftEnd M r₁ ∨ u = M.val (leftEnd M r₁)) →
          (u = leftEnd M r₂ ∨ u = M.val (leftEnd M r₂)) → r₁ = r₂ := by
        intro u r₁ r₂ h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with h | h
        · exact (leftEnd M).injective h
        · exfalso; have ha := leftEnd_lt_partner M r₁; have hb := leftEnd_lt_partner M r₂
          rw [h, M.apply_apply] at ha; exact lt_asymm ha hb
        · exfalso; have ha := leftEnd_lt_partner M r₁; have hb := leftEnd_lt_partner M r₂
          rw [← h, M.apply_apply] at hb; exact lt_asymm ha hb
        · exact (leftEnd M).injective (M.val.injective h)
      intro x y hxy
      refine Finset.disjoint_left.mpr fun v hvx hvy => ?_
      rcases (hmem_iff v x).mp hvx with ⟨hvS, hx⟩ | ⟨hvS, hx⟩ <;>
        rcases (hmem_iff v y).mp hvy with ⟨hvS', hy⟩ | ⟨hvS', hy⟩
      · have hne := hidxOf_inj x y hxy
        rcases x with i | j | ℓ <;> rcases y with i' | j' | ℓ' <;>
          exact Finset.disjoint_left.mp (hπ_disj _ _ hne) hx hy
      · exact hvS' hvS
      · exact hvS hvS'
      · have hne := hidxOf_inj x y hxy
        rcases x with i | j | ℓ <;> rcases y with i' | j' | ℓ'
        · exact hx
        · exact hx
        · exact hx
        · exact hy
        · exact hne (congrArg Sum.inl (hpart_unique _ _ _ (Or.inl hx) (Or.inl hy)))
        · exact hne (congrArg Sum.inl (hpart_unique _ _ _ (Or.inl hx) hy))
        · exact hy
        · exact hne (congrArg Sum.inl (hpart_unique _ _ _ hx (Or.inl hy)))
        · exact hne (congrArg Sum.inl (hpart_unique _ _ _ hx hy))
    · -- Covering every `v : V`
      intro v
      by_cases hvS : v ∈ S
      · have hmem : (⟨v, hvS⟩ : S) ∈ Finset.univ.biUnion π := by
          rw [hπ_union]; exact Finset.mem_univ _
        obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp hmem
        rcases x with r | i
        · by_cases hr1 : nBar ≤ (M.val (leftEnd M r)).val
          · refine ⟨Sum.inr (Sum.inl (eR1.symm ⟨r, Finset.mem_filter.mpr
              ⟨Finset.mem_univ r, hr1⟩⟩)), (hmem_iff v _).mpr (Or.inl ⟨hvS, by simpa using hx⟩)⟩
          · refine ⟨Sum.inr (Sum.inr (eR2.symm ⟨r, Finset.mem_filter.mpr
              ⟨Finset.mem_univ r, by omega⟩⟩)), (hmem_iff v _).mpr (Or.inl ⟨hvS,
                by simpa using hx⟩)⟩
        · exact ⟨Sum.inl i, (hmem_iff v _).mpr (Or.inl ⟨hvS, hx⟩)⟩
      · let u : Fin (2 * m) := ⟨(eSc.symm ⟨v, hvS⟩).val, by omega⟩
        rcases lt_or_gt_of_ne (M.apply_ne u).symm with hlt | hgt
        · obtain ⟨r, hr⟩ := exists_leftEnd_eq M hlt
          by_cases hr1 : nBar ≤ (M.val (leftEnd M r)).val
          · refine ⟨Sum.inr (Sum.inl (eR1.symm ⟨r, Finset.mem_filter.mpr
              ⟨Finset.mem_univ r, hr1⟩⟩)), (hmem_iff v _).mpr (Or.inr ⟨hvS,
                by simpa [u] using hr.symm⟩)⟩
          · refine ⟨Sum.inr (Sum.inr (eR2.symm ⟨r, Finset.mem_filter.mpr
              ⟨Finset.mem_univ r, by omega⟩⟩)),
              (hmem_iff v _).mpr (Or.inr ⟨hvS, Or.inl (by simpa [u] using hr.symm)⟩)⟩
        · obtain ⟨r, hr⟩ := exists_leftEnd_eq M (u := M.val u) (by simpa [M.apply_apply] using hgt)
          have hr2 : (M.val (leftEnd M r)).val < nBar := by
            rw [hr, M.apply_apply]; exact (eSc.symm ⟨v, hvS⟩).isLt
          refine ⟨Sum.inr (Sum.inr (eR2.symm ⟨r, Finset.mem_filter.mpr
            ⟨Finset.mem_univ r, hr2⟩⟩)),
            (hmem_iff v _).mpr (Or.inr ⟨hvS, Or.inr (by simp [u, hr, M.apply_apply])⟩)⟩
    · intro i
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro v hv
      exact Finset.mem_compl.mp (Finset.mem_inter.mp hv).2 (hlift_sub _ (Finset.mem_inter.mp hv).1)
    · intro j
      set r := (eR1 j).1
      have heq : C₁ j ∩ Sᶜ = {(eSc ⟨(leftEnd M r).val, hleft_lt r⟩).1} := by
        ext v; simp only [C₁, Finset.mem_inter, Finset.mem_insert, Finset.mem_compl,
          Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | hmem, hvS⟩
          · exact rfl
          · exact absurd (hlift_sub _ hmem) hvS
        · rintro rfl
          exact ⟨Or.inl rfl, (eSc _).2⟩
      rw [heq, Finset.card_singleton]
    · intro ℓ
      set r := (eR2 ℓ).1
      have hr2 : (M.val (leftEnd M r)).val < nBar := (Finset.mem_filter.mp (eR2 ℓ).2).2
      have hne : (eSc ⟨(leftEnd M r).val, hleft_lt r⟩).1 ≠
          (eSc ⟨(M.val (leftEnd M r)).val, hr2⟩).1 := fun h =>
        (M.apply_ne (leftEnd M r)).symm (Fin.ext
          (congrArg (Fin.val : Fin nBar → ℕ) (eSc.injective (Subtype.ext h))))
      have heq : C₂ ℓ ∩ Sᶜ =
          {(eSc ⟨(leftEnd M r).val, hleft_lt r⟩).1,
           (eSc ⟨(M.val (leftEnd M r)).val, hr2⟩).1} := by
        ext v; simp only [C₂, Finset.mem_inter, Finset.mem_insert, Finset.mem_compl,
          Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | hmem, hvS⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd (hlift_sub _ hmem) hvS
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, (eSc _).2⟩
          · exact ⟨Or.inr (Or.inl rfl), (eSc _).2⟩
      rw [heq, Finset.card_pair hne]
  · -- Reverse direction: a clique cover of type `(t₀, t₁)` gives a unique uncancelled monomial.
    rintro ⟨m', hm', _, C₀, C₁, C₂, hcl, hdisj, hcov, hc0, hc1, hc2⟩
    have hm_eq : m' = m := by omega
    subst hm_eq
    have hex1 : ∀ j : Fin t₁, ∃ v : {x : V // x ∉ S}, C₁ j ∩ Sᶜ = {v.1} := fun j => by
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (hc1 j)
      exact ⟨⟨v, Finset.mem_compl.mp (Finset.mem_inter.mp (hv ▸ Finset.mem_singleton_self v)).2⟩,
        hv⟩
    let v₁ : Fin t₁ → Fin nBar := fun j => eSc.symm (hex1 j).choose
    have hv1_spec : ∀ j : Fin t₁, C₁ j ∩ Sᶜ = {(eSc (v₁ j)).1} := fun j => by
      simpa [v₁] using (hex1 j).choose_spec
    have hex2 : ∀ ℓ : Fin (m - t₁), ∃ a b : Fin nBar, a < b ∧
        C₂ ℓ ∩ Sᶜ = {(eSc a).1, (eSc b).1} := fun ℓ => by
      obtain ⟨u, w, huw, hpair⟩ := Finset.card_eq_two.mp (hc2 ℓ)
      have huS : u ∉ S := Finset.mem_compl.mp (Finset.mem_inter.mp
        (hpair ▸ Finset.mem_insert_self u {w})).2
      have hwS : w ∉ S := Finset.mem_compl.mp (Finset.mem_inter.mp
        (hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w))).2
      let a := eSc.symm ⟨u, huS⟩; let b := eSc.symm ⟨w, hwS⟩
      have hab : a ≠ b := fun h => huw (by simpa [a, b] using congrArg (fun z => (eSc z).1) h)
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨a, b, hlt, by simpa [a, b] using hpair⟩
      · exact ⟨b, a, hgt, by rw [Finset.pair_comm]; simpa [a, b] using hpair⟩
    let a₂ : Fin (m - t₁) → Fin nBar := fun ℓ => (hex2 ℓ).choose
    let b₂ : Fin (m - t₁) → Fin nBar := fun ℓ => (hex2 ℓ).choose_spec.choose
    have hab2_lt : ∀ ℓ, a₂ ℓ < b₂ ℓ := fun ℓ => (hex2 ℓ).choose_spec.choose_spec.1
    have hab2_spec : ∀ ℓ, C₂ ℓ ∩ Sᶜ = {(eSc (a₂ ℓ)).1, (eSc (b₂ ℓ)).1} :=
      fun ℓ => (hex2 ℓ).choose_spec.choose_spec.2
    let castSc : Fin nBar → Fin (2 * m) := fun u => ⟨u.val, by omega⟩
    let castU : Fin t₁ → Fin (2 * m) := fun j => ⟨nBar + j.val, by omega⟩
    let eIdx : Fin m ≃ Fin t₁ ⊕ Fin (m - t₁) :=
      ((Fin.castOrderIso (by omega : m = t₁ + (m - t₁))).toEquiv).trans finSumFinEquiv.symm
    let endA : Fin m → Fin (2 * m) := fun r =>
      Sum.elim (fun j => castSc (v₁ j)) (fun ℓ => castSc (a₂ ℓ)) (eIdx r)
    let endB : Fin m → Fin (2 * m) := fun r =>
      Sum.elim (fun j => castU j) (fun ℓ => castSc (b₂ ℓ)) (eIdx r)
    have hend_lt : ∀ r : Fin m, endA r < endB r := fun r => by
      dsimp only [endA, endB]
      rcases eIdx r with j | ℓ
      · dsimp only [Sum.elim_inl, castSc, castU]; exact Fin.lt_def.mpr (by dsimp only; omega)
      · dsimp only [Sum.elim_inr, castSc]; exact Fin.lt_def.mpr (hab2_lt ℓ)
    let pairVert : Fin m × Bool → Fin (2 * m) := fun p => if p.2 then endB p.1 else endA p.1
    -- For every `(r, b)` with `(pairVert (r, b)).val < nBar`, `eSc` maps it into part `Sum.inr
    -- (eIdx r)`.
    have hpair_mem : ∀ (p : Fin m × Bool) (hp : (pairVert p).val < nBar),
        (eSc ⟨(pairVert p).val, hp⟩).1 ∈ Sum.elim C₁ C₂ (eIdx p.1) := by
      intro ⟨r, b⟩ hp
      have hv1_m : ∀ j, (eSc (v₁ j)).1 ∈ C₁ j := fun j =>
        (Finset.mem_inter.mp (hv1_spec j ▸ Finset.mem_singleton_self _)).1
      have ha2_m : ∀ ℓ, (eSc (a₂ ℓ)).1 ∈ C₂ ℓ := fun ℓ =>
        (Finset.mem_inter.mp (hab2_spec ℓ ▸ Finset.mem_insert_self _ _)).1
      have hb2_m : ∀ ℓ, (eSc (b₂ ℓ)).1 ∈ C₂ ℓ := fun ℓ =>
        (Finset.mem_inter.mp (hab2_spec ℓ ▸ Finset.mem_insert_of_mem
          (Finset.mem_singleton_self _))).1
      cases b <;> rcases h : eIdx r with j | ℓ <;>
        simp only [pairVert, endA, endB, h, Bool.false_eq_true, ↓reduceIte, Sum.elim_inl,
          Sum.elim_inr, castSc, castU] at hp ⊢
      · exact hv1_m j
      · exact ha2_m ℓ
      · omega
      · exact hb2_m ℓ
    have hpair_inj : Function.Injective pairVert := by
      intro ⟨r₁, s₁⟩ ⟨r₂, s₂⟩ h
      by_cases hlt : (pairVert (r₁, s₁)).val < nBar
      · have hlt2 : (pairVert (r₂, s₂)).val < nBar := h ▸ hlt
        have hm1 := hpair_mem (r₁, s₁) hlt
        have hm2 := hpair_mem (r₂, s₂) hlt2
        have heq_e : (eSc ⟨(pairVert (r₁, s₁)).val, hlt⟩).1 =
            (eSc ⟨(pairVert (r₂, s₂)).val, hlt2⟩).1 := by simp [h]
        have hr : r₁ = r₂ := by
          by_contra hne
          exact Finset.disjoint_left.mp
            (hdisj (Sum.inr (eIdx r₁)) (Sum.inr (eIdx r₂))
              (fun he => hne (eIdx.injective (Sum.inr.inj he))))
            hm1 (heq_e ▸ hm2)
        subst hr
        cases s₁ <;> cases s₂
        · rfl
        · exact absurd h (ne_of_lt (hend_lt r₁))
        · exact absurd h.symm (ne_of_lt (hend_lt r₁))
        · rfl
      · have hge2 : ¬ (pairVert (r₂, s₂)).val < nBar := h ▸ hlt
        have hs1 : s₁ = true := by
          cases s₁
          · exfalso
            rcases h1 : eIdx r₁ with j | ℓ <;>
              simp only [pairVert, endA, h1, Bool.false_eq_true, ↓reduceIte, Sum.elim_inl,
                Sum.elim_inr, castSc] at hlt <;> omega
          · rfl
        have hs2 : s₂ = true := by
          cases s₂
          · exfalso
            rcases h2 : eIdx r₂ with j | ℓ <;>
              simp only [pairVert, endA, h2, Bool.false_eq_true, ↓reduceIte, Sum.elim_inl,
                Sum.elim_inr, castSc] at hge2 <;> omega
          · rfl
        subst hs1; subst hs2
        have hval := congrArg (Fin.val : Fin (2 * m) → ℕ) h
        rcases h1 : eIdx r₁ with j₁ | ℓ₁ <;> rcases h2 : eIdx r₂ with j₂ | ℓ₂ <;>
          simp only [pairVert, endB, h1, h2, ↓reduceIte, Sum.elim_inl, Sum.elim_inr,
            castSc, castU] at hlt hge2 hval
        · exact Prod.ext (eIdx.injective (by rw [h1, h2, Fin.ext (by omega : j₁.val = j₂.val)])) rfl
        · omega
        · omega
        · omega
    have hcard_eq : Fintype.card (Fin m × Bool) = Fintype.card (Fin (2 * m)) := by
      simp [mul_comm]
    let ePair : Fin m × Bool ≃ Fin (2 * m) :=
      Equiv.ofBijective pairVert ((Fintype.bijective_iff_injective_and_card pairVert).mpr
        ⟨hpair_inj, hcard_eq⟩)
    let swapF : Fin (2 * m) → Fin (2 * m) := fun u =>
      let p := ePair.symm u; ePair (p.1, !p.2)
    let Mstar : PerfectMatching (Fin (2 * m)) :=
      PerfectMatching.ofInvolutive (f := swapF)
        (fun u => by simp [swapF])
        (fun u h => by
          have h' : ((ePair.symm u).1, !(ePair.symm u).2) = ePair.symm u :=
            ePair.injective (by simpa [swapF] using h)
          have hb := congrArg Prod.snd h'
          cases (ePair.symm u).2 <;> simp at hb)
    have hMstar_endA : ∀ r : Fin m, Mstar.val (endA r) = endB r := fun r => by
      have h1 : Mstar.val (endA r) = swapF (endA r) := PerfectMatching.ofInvolutive_apply _ _ _
      have h2 : endA r = ePair (r, false) := rfl
      have h3 : endB r = ePair (r, true) := rfl
      rw [h1, h2, h3]; simp [swapF]
    have hMstar_left : ∀ u : Fin (2 * m), u < Mstar.val u ↔ ∃ r : Fin m, endA r = u := fun u => by
      rcases ePair.surjective u with ⟨⟨r, b⟩, rfl⟩
      cases b
      · exact ⟨fun _ => ⟨r, rfl⟩, fun _ => by
          change endA r < Mstar.val (endA r); rw [hMstar_endA]; exact hend_lt r⟩
      · constructor
        · intro hlt; exfalso
          have hB : Mstar.val (endB r) = endA r := by rw [← hMstar_endA r, Mstar.apply_apply]
          exact not_lt_of_ge (hend_lt r).le (hB ▸ hlt)
        · rintro ⟨r', hr'⟩
          have := ePair.injective (show ePair (r', false) = ePair (r, true) from hr'); simp at this
    let permR : Fin m → Fin m := fun r =>
      ((hMstar_left (leftEnd Mstar r)).mp (leftEnd_lt_partner Mstar r)).choose
    have hpermR_spec : ∀ r : Fin m, endA (permR r) = leftEnd Mstar r := fun r =>
      ((hMstar_left (leftEnd Mstar r)).mp (leftEnd_lt_partner Mstar r)).choose_spec
    have hpermR_inj : Function.Injective permR := fun r₁ r₂ h =>
      (leftEnd Mstar).injective (by rw [← hpermR_spec r₁, ← hpermR_spec r₂, h])
    let eR : Fin m ≃ Fin m :=
      Equiv.ofBijective permR ((Fintype.bijective_iff_injective_and_card permR).mpr ⟨hpermR_inj,
        rfl⟩)
    let restrictS : Finset V → Finset S := fun A => Finset.univ.filter fun s : S => s.1 ∈ A
    let πstar : Fin m ⊕ Fin t₀ → Finset S :=
      Sum.elim (fun r => restrictS (Sum.elim C₁ C₂ (eIdx (eR r)))) (fun i => restrictS (C₀ i))
    have hπstar_mem : πstar ∈ Finset.univ.filter (fun π : Fin m ⊕ Fin t₀ → Finset S =>
        (∀ x y, x ≠ y → Disjoint (π x) (π y)) ∧ Finset.univ.biUnion π = Finset.univ) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun x y hxy => Finset.disjoint_left.mpr fun s hsx hsy => ?_, ?_⟩
      · rcases x with r | i <;> rcases y with r' | i' <;>
          simp only [πstar, Sum.elim_inl, Sum.elim_inr, restrictS, Finset.mem_filter,
            Finset.mem_univ, true_and] at hsx hsy
        · exact Finset.disjoint_left.mp
            (hdisj (Sum.inr (eIdx (eR r))) (Sum.inr (eIdx (eR r'))) (fun h =>
              hxy (congrArg Sum.inl (eR.injective (eIdx.injective (Sum.inr.inj h)))))) hsx hsy
        · exact Finset.disjoint_left.mp
            (hdisj (Sum.inr (eIdx (eR r))) (Sum.inl i') (by simp)) hsx hsy
        · exact Finset.disjoint_left.mp
            (hdisj (Sum.inl i) (Sum.inr (eIdx (eR r'))) (by simp)) hsx hsy
        · exact Finset.disjoint_left.mp
            (hdisj (Sum.inl i) (Sum.inl i')
              (fun h => hxy (congrArg Sum.inr (Sum.inl.inj h)))) hsx hsy
      · ext s; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
        obtain ⟨x, hsx⟩ := hcov s.1
        rcases x with i | y
        · exact ⟨Sum.inr i, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hsx⟩⟩
        · exact ⟨Sum.inl (eR.symm (eIdx.symm y)), by
            simp only [πstar, Sum.elim_inl, Equiv.apply_symm_apply, restrictS, Finset.mem_filter,
              Finset.mem_univ, true_and]; exact hsx⟩
    let idxOf : PerfectMatching (Fin (2 * m)) → Fin m ⊕ Fin t₀ →
        (Fin (nBar + t₁) × Fin (nBar + t₁)) ⊕ Fin t₀ := fun M =>
      Sum.elim
        (fun r => Sum.inl (Fin.cast hN (leftEnd M r), Fin.cast hN (M.val (leftEnd M r))))
        (fun i => Sum.inr i)
    have hfac_eq_ite : ∀ (M : PerfectMatching (Fin (2 * m))) (x : Fin m ⊕ Fin t₀) (C : Finset S),
        (modFactor G S eSc t₀ t₁ F hN M x).toFun C = MvPolynomial.X (idxOf M x, C) ∨
        (modFactor G S eSc t₀ t₁ F hN M x).toFun C = 0 := by
      intro M x C
      rcases x with r | i
      · dsimp only [modFactor, Sum.elim_inl, idxOf]
        rw [modMatrix_lt G S eSc t₀ t₁ F (Fin.lt_def.mpr (leftEnd_lt_partner M r))]
        split_ifs
        · dsimp only [phiPoly]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
        · exact Or.inr rfl
      · dsimp only [modFactor, Sum.elim_inr, idxOf, phiPoly]
        split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
    have hMstar_fac : ∀ x : Fin m ⊕ Fin t₀,
        (modFactor G S eSc t₀ t₁ F hN Mstar x).toFun (πstar x) =
          MvPolynomial.X (idxOf Mstar x, πstar x) := by
      intro x
      have hrestrict_cl : ∀ (A : Finset V), G.IsClique (A : Set V) → IsSubClique G (restrictS A) :=
        fun A hA u hu v hv huv => by
          obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hu)
          obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hv)
          exact hA (Finset.mem_filter.mp hs).2 (Finset.mem_filter.mp ht).2 huv
      rcases x with r | i
      · dsimp only [modFactor, Sum.elim_inl, idxOf]
        rw [modMatrix_lt G S eSc t₀ t₁ F (Fin.lt_def.mpr (leftEnd_lt_partner Mstar r))]
        have hleft : leftEnd Mstar r = endA (eR r) := (hpermR_spec r).symm
        have hright : Mstar.val (leftEnd Mstar r) = endB (eR r) := by rw [hleft, hMstar_endA]
        rcases he : eIdx (eR r) with j | ℓ
        · have hA_eq : (leftEnd Mstar r).val = (v₁ j).val := by
            rw [hleft]; dsimp only [endA]; rw [he]; rfl
          have hB_eq : (Mstar.val (leftEnd Mstar r)).val = nBar + j.val := by
            rw [hright]; dsimp only [endB]; rw [he]; rfl
          have hadj : auxAdj G eSc t₁ (Fin.cast hN (leftEnd Mstar r))
              (Fin.cast hN (Mstar.val (leftEnd Mstar r))) := by
            dsimp only [auxAdj, Fin.cast]
            have hltA : (leftEnd Mstar r).val < nBar := by omega
            have hgeB : ¬ (Mstar.val (leftEnd Mstar r)).val < nBar := by omega
            simp only [hltA, hgeB, ↓reduceDIte]
          rw [ite_eq_left hadj]; dsimp only [phiPoly]; rw [ite_eq_left]
          refine ⟨fun s hs => ?_, ?_⟩
          · simp only [πstar, Sum.elim_inl, he, restrictS, Finset.mem_filter, Finset.mem_univ,
              true_and] at hs
            dsimp only [auxTarget, Fin.cast]
            have hltA : (leftEnd Mstar r).val < nBar := by omega
            have hgeB : ¬ (Mstar.val (leftEnd Mstar r)).val < nBar := by omega
            simp only [hltA, hgeB, ↓reduceDIte, Finset.mem_filter]
            refine ⟨Finset.mem_univ s, ?_⟩
            have hv1_in : (eSc (v₁ j)).1 ∈ C₁ j :=
              (Finset.mem_inter.mp (hv1_spec j ▸ Finset.mem_singleton_self _)).1
            have hfin : (⟨(leftEnd Mstar r).val, hltA⟩ : Fin nBar) = v₁ j := Fin.ext hA_eq
            rw [hfin]
            exact hcl (Sum.inr (Sum.inl j)) hv1_in hs (fun h => (eSc (v₁ j)).2 (h ▸ s.2))
          · simp only [πstar, Sum.elim_inl, he]
            exact hrestrict_cl (C₁ j) (hcl (Sum.inr (Sum.inl j)))
        · have hA_eq : (leftEnd Mstar r).val = (a₂ ℓ).val := by
            rw [hleft]; dsimp only [endA]; rw [he]; rfl
          have hB_eq : (Mstar.val (leftEnd Mstar r)).val = (b₂ ℓ).val := by
            rw [hright]; dsimp only [endB]; rw [he]; rfl
          have ha2_in : (eSc (a₂ ℓ)).1 ∈ C₂ ℓ :=
            (Finset.mem_inter.mp (hab2_spec ℓ ▸ Finset.mem_insert_self _ _)).1
          have hb2_in : (eSc (b₂ ℓ)).1 ∈ C₂ ℓ :=
            (Finset.mem_inter.mp (hab2_spec ℓ ▸ Finset.mem_insert_of_mem
              (Finset.mem_singleton_self _))).1
          have hadj_ab : G.Adj (eSc (a₂ ℓ)).1 (eSc (b₂ ℓ)).1 :=
            hcl (Sum.inr (Sum.inr ℓ)) ha2_in hb2_in
              (fun h => ne_of_lt (hab2_lt ℓ) (eSc.injective (Subtype.ext h)))
          have hltA : (leftEnd Mstar r).val < nBar := by omega
          have hltB : (Mstar.val (leftEnd Mstar r)).val < nBar := by omega
          have hfinA : (⟨(leftEnd Mstar r).val, hltA⟩ : Fin nBar) = a₂ ℓ := Fin.ext hA_eq
          have hfinB : (⟨(Mstar.val (leftEnd Mstar r)).val, hltB⟩ : Fin nBar) = b₂ ℓ :=
            Fin.ext hB_eq
          have hadj : auxAdj G eSc t₁ (Fin.cast hN (leftEnd Mstar r))
              (Fin.cast hN (Mstar.val (leftEnd Mstar r))) := by
            dsimp only [auxAdj, Fin.cast]
            simp only [hltA, hltB, ↓reduceDIte, hfinA, hfinB]; exact hadj_ab
          rw [ite_eq_left hadj]; dsimp only [phiPoly]; rw [ite_eq_left]
          refine ⟨fun s hs => ?_, ?_⟩
          · simp only [πstar, Sum.elim_inl, he, restrictS, Finset.mem_filter, Finset.mem_univ,
              true_and] at hs
            dsimp only [auxTarget, Fin.cast]
            simp only [hltA, hltB, ↓reduceDIte, hfinA, hfinB, Finset.mem_filter]
            exact ⟨Finset.mem_univ s,
              hcl (Sum.inr (Sum.inr ℓ)) ha2_in hs (fun h => (eSc (a₂ ℓ)).2 (h ▸ s.2)),
              hcl (Sum.inr (Sum.inr ℓ)) hb2_in hs (fun h => (eSc (b₂ ℓ)).2 (h ▸ s.2))⟩
          · simp only [πstar, Sum.elim_inl, he]
            exact hrestrict_cl (C₂ ℓ) (hcl (Sum.inr (Sum.inr ℓ)))
      · dsimp only [modFactor, Sum.elim_inr, idxOf, phiPoly, πstar]
        rw [ite_eq_left ⟨Finset.subset_univ _, hrestrict_cl (C₀ i) (hcl (Sum.inl i))⟩]
    let monOf : PerfectMatching (Fin (2 * m)) → (Fin m ⊕ Fin t₀ → Finset S) →
        (ModVar (nBar + t₁) t₀ S →₀ ℕ) := fun M π =>
      ∑ x : Fin m ⊕ Fin t₀, Finsupp.single (idxOf M x, π x) 1
    let mStar := monOf Mstar πstar
    have hprod_X : ∀ (M : PerfectMatching (Fin (2 * m))) (π : Fin m ⊕ Fin t₀ → Finset S),
        ∏ x : Fin m ⊕ Fin t₀, (MvPolynomial.X (idxOf M x, π x) :
            MvPolynomial (ModVar (nBar + t₁) t₀ S) F) = MvPolynomial.monomial (monOf M π) 1 := by
      intro M π
      suffices h : ∀ s : Finset (Fin m ⊕ Fin t₀),
          ∏ x ∈ s, (MvPolynomial.monomial (Finsupp.single (idxOf M x, π x) 1) (1 : F)) =
            MvPolynomial.monomial (∑ x ∈ s, Finsupp.single (idxOf M x, π x) 1) 1 by
        simpa only [MvPolynomial.X, monOf] using h Finset.univ
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.monomial_mul_monomial,
          mul_one]
    have hidx_inj : ∀ (M : PerfectMatching (Fin (2 * m))), Function.Injective (idxOf M) := by
      intro M x y h
      rcases x with r₁ | i₁ <;> rcases y with r₂ | i₂
      · simp only [idxOf, Sum.elim_inl, Sum.inl.injEq, Prod.mk.injEq] at h
        exact congrArg Sum.inl ((leftEnd M).injective (Fin.cast_injective hN h.1))
      · simp [idxOf] at h
      · simp [idxOf] at h
      · exact congrArg Sum.inr (Sum.inr.inj h)
    have hmon_apply : ∀ (M : PerfectMatching (Fin (2 * m))) (π : Fin m ⊕ Fin t₀ → Finset S)
        (v : ModVar (nBar + t₁) t₀ S),
        (monOf M π) v = if ∃ x, (idxOf M x, π x) = v then 1 else 0 := by
      intro M π v
      have hsum_ap : ∀ (s : Finset (Fin m ⊕ Fin t₀)),
          (∑ x ∈ s, Finsupp.single (idxOf M x, π x) (1 : ℕ)) v =
            ∑ x ∈ s, (Finsupp.single (idxOf M x, π x) (1 : ℕ)) v := fun s => by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
      dsimp only [monOf]
      rw [hsum_ap Finset.univ]
      by_cases hex : ∃ x, (idxOf M x, π x) = v
      · obtain ⟨x₀, hx₀⟩ := hex
        rw [ite_eq_left ⟨x₀, hx₀⟩, Finset.sum_eq_single x₀]
        · rw [hx₀, Finsupp.single_eq_same]
        · intro x _ hne
          exact Finsupp.single_eq_of_ne fun heq =>
            hne (hidx_inj M (congrArg Prod.fst (heq.symm.trans hx₀.symm)))
        · intro h; exact absurd (Finset.mem_univ x₀) h
      · rw [ite_eq_right hex]
        exact Finset.sum_eq_zero fun x _ => Finsupp.single_eq_of_ne fun h => hex ⟨x, h.symm⟩
    have hmon_uniq : ∀ (M : PerfectMatching (Fin (2 * m))) (π : Fin m ⊕ Fin t₀ → Finset S),
        monOf M π = mStar → M = Mstar ∧ π = πstar := by
      intro M π heq
      have hmem : ∀ x, ∃ y, (idxOf Mstar y, πstar y) = (idxOf M x, π x) := fun x => by
        have h1 : (monOf M π) (idxOf M x, π x) = 1 := by rw [hmon_apply, ite_eq_left ⟨x, rfl⟩]
        rw [heq, hmon_apply] at h1
        by_contra hnot; rw [ite_eq_right hnot] at h1; exact zero_ne_one h1
      have hM_eq : M = Mstar := by
        apply Subtype.ext; ext u
        rcases lt_or_gt_of_ne (M.apply_ne u).symm with hlt | hgt
        · obtain ⟨r, hr⟩ := exists_leftEnd_eq M hlt
          obtain ⟨y, hy⟩ := hmem (Sum.inl r)
          rcases y with s | i
          · simp only [Prod.mk.injEq, idxOf, Sum.elim_inl, Sum.inl.injEq] at hy
            have h1 : leftEnd Mstar s = leftEnd M r := Fin.cast_injective hN hy.1.1
            have h2 : Mstar.val (leftEnd Mstar s) = M.val (leftEnd M r) :=
              Fin.cast_injective hN hy.1.2
            calc (M.val u).val = (M.val (leftEnd M r)).val := by rw [hr]
              _ = (Mstar.val (leftEnd Mstar s)).val := by rw [h2]
              _ = (Mstar.val u).val := by rw [h1, hr]
          · simp [idxOf] at hy
        · obtain ⟨r, hr⟩ := exists_leftEnd_eq M (u := M.val u) (by simpa [M.apply_apply] using hgt)
          obtain ⟨y, hy⟩ := hmem (Sum.inl r)
          rcases y with s | i
          · simp only [Prod.mk.injEq, idxOf, Sum.elim_inl, Sum.inl.injEq] at hy
            have h1 : leftEnd Mstar s = M.val u := hr ▸ Fin.cast_injective hN hy.1.1
            have h2 : Mstar.val (leftEnd Mstar s) = u := by
              have := Fin.cast_injective hN hy.1.2; rw [hr, M.apply_apply] at this; exact this
            calc (M.val u).val = (leftEnd Mstar s).val := by rw [h1]
              _ = (Mstar.val u).val := by rw [← h2, Mstar.apply_apply]
          · simp [idxOf] at hy
      subst hM_eq
      refine ⟨rfl, funext fun x => ?_⟩
      obtain ⟨y, hy⟩ := hmem x
      have hxy : y = x := hidx_inj Mstar (congrArg Prod.fst hy)
      subst hxy; exact (congrArg Prod.snd hy).symm
    intro hzero
    have hcoeff := congrArg (MvPolynomial.coeffAddMonoidHom (R := F) mStar) hzero
    rw [map_zero, map_sum] at hcoeff
    have hterm_coeff : ∀ (M : PerfectMatching (Fin (2 * m))) (π : Fin m ⊕ Fin t₀ → Finset S),
        MvPolynomial.coeffAddMonoidHom (R := F) mStar
          (∏ x : Fin m ⊕ Fin t₀, (modFactor G S eSc t₀ t₁ F hN M x).toFun (π x)) =
          if M = Mstar ∧ π = πstar then 1 else 0 := by
      intro M π
      by_cases hzero_fac : ∃ x, (modFactor G S eSc t₀ t₁ F hN M x).toFun (π x) = 0
      · obtain ⟨x, hx⟩ := hzero_fac
        rw [Finset.prod_eq_zero (Finset.mem_univ x) hx, map_zero]
        by_cases hmeq : M = Mstar ∧ π = πstar
        · rcases hmeq with ⟨rfl, rfl⟩
          rw [hMstar_fac x] at hx
          exact absurd hx (MvPolynomial.X_ne_zero _)
        · rw [ite_eq_right hmeq]
      · push Not at hzero_fac
        have hallX : ∀ x, (modFactor G S eSc t₀ t₁ F hN M x).toFun (π x) =
            MvPolynomial.X (idxOf M x, π x) := fun x =>
          (hfac_eq_ite M x (π x)).resolve_right (hzero_fac x)
        simp_rw [hallX]
        rw [hprod_X]
        change (MvPolynomial.monomial (monOf M π) (1 : F)).coeff mStar = _
        rw [MvPolynomial.coeff_monomial]
        by_cases hmeq : M = Mstar ∧ π = πstar
        · rcases hmeq with ⟨rfl, rfl⟩; simp [mStar]
        · rw [ite_eq_right hmeq, ite_eq_right (fun h => hmeq (hmon_uniq M π h))]
    have hsum_eval :
        (∑ M : PerfectMatching (Fin (2 * m)),
          MvPolynomial.coeffAddMonoidHom (R := F) mStar
            (((pfaffianSign M : ℤ) : MvPolynomial (ModVar (nBar + t₁) t₀ S) F) *
              ∑ π ∈ Finset.univ.filter (fun π : Fin m ⊕ Fin t₀ → Finset S =>
                  (∀ x y, x ≠ y → Disjoint (π x) (π y)) ∧ Finset.univ.biUnion π = Finset.univ),
                ∏ x : Fin m ⊕ Fin t₀, (modFactor G S eSc t₀ t₁ F hN M x).toFun (π x))) =
        ((pfaffianSign Mstar : ℤ) : F) := by
      have hmul_int : ∀ (z : ℤ) (p : MvPolynomial (ModVar (nBar + t₁) t₀ S) F),
          MvPolynomial.coeffAddMonoidHom (R := F) mStar
            ((z : MvPolynomial (ModVar (nBar + t₁) t₀ S) F) * p) =
            (z : F) * MvPolynomial.coeffAddMonoidHom (R := F) mStar p := fun z p => by
        change (((z : MvPolynomial (ModVar (nBar + t₁) t₀ S) F) * p).coeff mStar) =
          (z : F) * p.coeff mStar
        rw [show (z : MvPolynomial (ModVar (nBar + t₁) t₀ S) F) = MvPolynomial.C (z : F) from
          (map_intCast (MvPolynomial.C (σ := ModVar (nBar + t₁) t₀ S) (R := F)) z).symm,
          MvPolynomial.coeff_C_mul]
      simp_rw [hmul_int, map_sum, hterm_coeff]
      rw [Finset.sum_eq_single Mstar]
      · rw [Finset.sum_eq_single πstar]
        · simp
        · intro π _ hne; simp [hne]
        · intro h; exact absurd hπstar_mem h
      · intro M _ hne; rw [Finset.sum_eq_zero (fun π _ => by simp [hne]), mul_zero]
      · intro h; exact absurd (Finset.mem_univ Mstar) h
    rw [hsum_eval] at hcoeff
    rcases Int.units_eq_one_or (pfaffianSign Mstar) with hs | hs <;>
      (rw [hs] at hcoeff; simp at hcoeff)

/-! ### Degree bound and evaluation homomorphism -/

private lemma mvPoly_totalDegree_sum_le {σ R ι : Type*} [CommRing R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) (d : ℕ)
    (h : ∀ i ∈ s, (f i).totalDegree ≤ d) : (∑ i ∈ s, f i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

private lemma mvPoly_totalDegree_prod_le {σ R ι : Type*} [CommRing R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

/-- The total degree of `(modulatorPoly G S eSc t₀ t₁ F).toFun Finset.univ` in the `Z` variables is
at most `t₀ + (nBar + t₁) / 2` (`main.tex:744`). -/
theorem modulatorPoly_totalDegree_le {V : Type*} [DecidableEq V] {nBar : ℕ}
    (G : SimpleGraph V) (S : Finset V) (eSc : Fin nBar ≃ {v : V // v ∉ S})
    (t₀ t₁ : ℕ) (F : Type*) [CommRing F] :
    ((modulatorPoly G S eSc t₀ t₁ F).toFun Finset.univ).totalDegree ≤ t₀ + (nBar + t₁) / 2 := by
  classical
  by_cases heven : (nBar + t₁) % 2 = 0
  · set m := (nBar + t₁) / 2
    have hN : 2 * m = nBar + t₁ := by omega
    rw [modulatorPoly_toFun_univ_eq G S eSc t₀ t₁ F hN]
    refine mvPoly_totalDegree_sum_le _ _ _ fun M _ => ?_
    have hC : ((pfaffianSign M : ℤ) : MvPolynomial (ModVar (nBar + t₁) t₀ S) F) =
        MvPolynomial.C ((pfaffianSign M : ℤ) : F) :=
      (map_intCast (MvPolynomial.C (σ := ModVar (nBar + t₁) t₀ S) (R := F)) _).symm
    rw [hC]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine mvPoly_totalDegree_sum_le _ _ _ fun π _ => ?_
    refine (mvPoly_totalDegree_prod_le _ _).trans ?_
    have hle1 : ∀ x : Fin m ⊕ Fin t₀,
        ((modFactor G S eSc t₀ t₁ F hN M x).toFun (π x)).totalDegree ≤ 1 := fun x => by
      rcases x with r | i
      · dsimp only [modFactor, Sum.elim_inl]
        rw [modMatrix_lt G S eSc t₀ t₁ F (Fin.lt_def.mpr (leftEnd_lt_partner M r))]
        split_ifs
        · dsimp only [phiPoly]; split_ifs
          · rw [MvPolynomial.X]
            exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
          · simp
        · simp
      · dsimp only [modFactor, Sum.elim_inr, phiPoly]
        split_ifs
        · rw [MvPolynomial.X]
          exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
        · simp
    calc ∑ x : Fin m ⊕ Fin t₀, ((modFactor G S eSc t₀ t₁ F hN M x).toFun (π x)).totalDegree
        ≤ ∑ _x : Fin m ⊕ Fin t₀, 1 := Finset.sum_le_sum fun x _ => hle1 x
      _ = t₀ + m := by simp [add_comm]
  · dsimp only [modulatorPoly]
    rw [pfaffian_of_odd _ heven, zero_mul, SubsetConvRing.zero_toFun, MvPolynomial.totalDegree_zero]
    exact Nat.zero_le _

/-- Evaluating the `Z` indeterminates at `ξ : ModVar (nBar + t₁) t₀ S → F` commutes with `pfaffian`
and multiplication in `SubsetConvRing S F` (`main.tex:710-742`). -/
theorem modulatorPoly_eval {V : Type*} [DecidableEq V] {nBar : ℕ}
    (G : SimpleGraph V) (S : Finset V) (eSc : Fin nBar ≃ {v : V // v ∉ S})
    (t₀ t₁ : ℕ) (F : Type*) [CommRing F]
    (ξ : ModVar (nBar + t₁) t₀ S → F) :
    MvPolynomial.eval ξ ((modulatorPoly G S eSc t₀ t₁ F).toFun Finset.univ) =
      (pfaffian ((modMatrix G S eSc t₀ t₁ F).map
          (SubsetConvRing.mapRingHom (MvPolynomial.eval ξ))) *
        ∏ i : Fin t₀,
          SubsetConvRing.mapRingHom (MvPolynomial.eval ξ)
            (phiPoly G S (nBar + t₁) t₀ F (Sum.inr i) Finset.univ)).toFun Finset.univ := by
  rw [← SubsetConvRing.mapRingHom_toFun]
  congr 1
  dsimp only [modulatorPoly]
  rw [map_mul, pfaffian_map, map_prod]

/-- Entrywise formula for evaluating `phiPoly` under `MvPolynomial.eval ξ`. -/
lemma phiPoly_eval_toFun {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) (N t₀ : ℕ) (F : Type*) [CommRing F]
    (ξ : ModVar N t₀ S → F) (idx : (Fin N × Fin N) ⊕ Fin t₀) (T C : Finset S) :
    (SubsetConvRing.mapRingHom (MvPolynomial.eval ξ) (phiPoly G S N t₀ F idx T)).toFun C =
      @ite _ (C ⊆ T ∧ IsSubClique G C) (Classical.propDecidable _) (ξ (idx, C)) 0 := by
  classical
  rw [SubsetConvRing.mapRingHom_toFun]
  dsimp only [phiPoly]
  split_ifs <;> simp

end Papers.arxiv_2509_12347
