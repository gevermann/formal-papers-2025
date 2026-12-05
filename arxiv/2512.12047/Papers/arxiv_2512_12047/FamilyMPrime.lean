module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Martín Matamala and Luciano
Villarroel-Sepúlveda, "Chen-Chvátal Conjecture for Graphs of Diameter 3",
arXiv:2512.12047 (v1), https://arxiv.org/abs/2512.12047v1. Original paper copyright
(c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2512_12047.FamilyM

/-!
# Graph Family $M'_{2p}$ and the 14-Graph Family $\mathcal{F}$

This module defines the infinite family $M'_{2p}$ and the 14-graph family $\mathcal{F}$
from Section 2 of `arXiv:2512.12047v1`, proves the diameter and line count
$\binom{p}{2} + 1$ of $M'_{2p}$, provides the two-clique recognition
lemma `iso_graphMPrime_of_two_cliques`, and proves the backward implication of the main
theorem (`familyF_backward`).

## Main declarations

* `graphMPrime`: the graph $M'_{2p}$ obtained by joining two copies of $K_p$ by a
  matching of size $p - 1$.
* `graphMPrime_diam_eq_three`, `graphMPrime_lineCount`,
  `graphMPrime_lineCount_lt_card_iff`: diameter 3, line count $\binom{p}{2} + 1$, and
  classification $M'_{2p} \in \{M'_6, M'_8\}$.
* `iso_graphMPrime_of_two_cliques`: structural recognition lemma producing an isomorphism
  `G ≃g graphMPrime (B₁.ncard + 1)`.
* `GraphInF`, `FVertex`, `familyFGraph`, `IsIsoToFamilyF`, `familyF_backward`: the
  14-graph family $\mathcal{F}$ and the backward direction of `\label{MainTheorem}`.

## Source correspondence

* Section 2 (`main.tex:162-187`): `graphMPrime_diam_eq_three`, `graphMPrime_lineCount`,
  `graphMPrime_lineCount_lt_card_iff`, `familyF_backward`
  (backward direction of `\label{MainTheorem}`).

-/

namespace Papers.arxiv_2512_12047

open SimpleGraph

public section

/-! ### The family $M'_{2p}$ and Proposition 2.2 -/

/-- The graph $M'_{2p}$ obtained by joining two complete graphs $K_p$ on `Fin p ⊕ Fin p`
by a matching of size $p - 1$ (leaving index `0` unmatched on each side). -/
@[expose]
def graphMPrime (p : ℕ) : SimpleGraph (Fin p ⊕ Fin p) where
  Adj x y :=
    match x, y with
    | Sum.inl i, Sum.inl j => i ≠ j
    | Sum.inr i, Sum.inr j => i ≠ j
    | Sum.inl i, Sum.inr j => i = j ∧ i.1 ≠ 0
    | Sum.inr i, Sum.inl j => i = j ∧ i.1 ≠ 0
  symm := ⟨fun x y h ↦ by
    cases x with
    | inl _ =>
      cases y with
      | inl _ => exact h.symm
      | inr _ => exact ⟨h.1.symm, h.1 ▸ h.2⟩
    | inr _ =>
      cases y with
      | inl _ => exact ⟨h.1.symm, h.1 ▸ h.2⟩
      | inr _ => exact h.symm⟩
  loopless := ⟨fun x h ↦ by
    cases x with
    | inl _ => exact h rfl
    | inr _ => exact h rfl⟩

/-- Explicit pairwise distance function on `graphMPrime p` for `p ≥ 2`. -/
@[expose]
def distMPrime {p : ℕ} (x y : Fin p ⊕ Fin p) : ℕ :=
  match x, y with
  | Sum.inl i, Sum.inl j => if i = j then 0 else 1
  | Sum.inr i, Sum.inr j => if i = j then 0 else 1
  | Sum.inl i, Sum.inr j =>
    if i = j ∧ i.1 ≠ 0 then 1 else if i.1 = 0 ∧ j.1 = 0 then 3 else 2
  | Sum.inr i, Sum.inl j =>
    if i = j ∧ i.1 ≠ 0 then 1 else if i.1 = 0 ∧ j.1 = 0 then 3 else 2

private lemma exists_walk_distMPrime {p : ℕ} (hp : 2 ≤ p) (x y : Fin p ⊕ Fin p) :
    ∃ q : (graphMPrime p).Walk x y, q.length = distMPrime x y := by
  let one : Fin p := ⟨1, by omega⟩
  cases x with
  | inl i =>
    cases y with
    | inl j =>
      by_cases hij : i = j
      · subst hij
        exact ⟨Walk.nil, by simp [distMPrime]⟩
      · have h1 : (graphMPrime p).Adj (Sum.inl i) (Sum.inl j) := hij
        exact ⟨Walk.cons h1 Walk.nil, by simp [distMPrime, hij]⟩
    | inr j =>
      by_cases hm : i = j ∧ i.1 ≠ 0
      · rcases hm with ⟨rfl, hi0⟩
        have h1 : (graphMPrime p).Adj (Sum.inl i) (Sum.inr i) := ⟨rfl, hi0⟩
        exact ⟨Walk.cons h1 Walk.nil, by simp [distMPrime, hi0]⟩
      · by_cases h00 : i.1 = 0 ∧ j.1 = 0
        · have h1 : (graphMPrime p).Adj (Sum.inl i) (Sum.inl one) := by
            intro h
            have hv := congr_arg Fin.val h
            dsimp [one] at hv
            omega
          have h2 : (graphMPrime p).Adj (Sum.inl one) (Sum.inr one) := ⟨rfl, Nat.one_ne_zero⟩
          have h3 : (graphMPrime p).Adj (Sum.inr one) (Sum.inr j) := by
            intro h
            have hv := congr_arg Fin.val h
            dsimp [one] at hv
            omega
          exact ⟨Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil)),
            by simp [distMPrime, h00]⟩
        · by_cases hi0 : i.1 = 0
          · have hj0 : j.1 ≠ 0 := fun hj ↦ h00 ⟨hi0, hj⟩
            have h1 : (graphMPrime p).Adj (Sum.inl i) (Sum.inl j) :=
              fun hij ↦ hj0 (hij ▸ hi0)
            have h2 : (graphMPrime p).Adj (Sum.inl j) (Sum.inr j) := ⟨rfl, hj0⟩
            exact ⟨Walk.cons h1 (Walk.cons h2 Walk.nil),
              by simp [distMPrime, hm, h00]⟩
          · have hij : i ≠ j := fun h ↦ hm ⟨h, hi0⟩
            have h1 : (graphMPrime p).Adj (Sum.inl i) (Sum.inr i) := ⟨rfl, hi0⟩
            have h2 : (graphMPrime p).Adj (Sum.inr i) (Sum.inr j) := hij
            exact ⟨Walk.cons h1 (Walk.cons h2 Walk.nil),
              by simp [distMPrime, hm, h00]⟩
  | inr i =>
    cases y with
    | inr j =>
      by_cases hij : i = j
      · subst hij
        exact ⟨Walk.nil, by simp [distMPrime]⟩
      · have h1 : (graphMPrime p).Adj (Sum.inr i) (Sum.inr j) := hij
        exact ⟨Walk.cons h1 Walk.nil, by simp [distMPrime, hij]⟩
    | inl j =>
      by_cases hm : i = j ∧ i.1 ≠ 0
      · rcases hm with ⟨rfl, hi0⟩
        have h1 : (graphMPrime p).Adj (Sum.inr i) (Sum.inl i) := ⟨rfl, hi0⟩
        exact ⟨Walk.cons h1 Walk.nil, by simp [distMPrime, hi0]⟩
      · by_cases h00 : i.1 = 0 ∧ j.1 = 0
        · have h1 : (graphMPrime p).Adj (Sum.inr i) (Sum.inr one) := by
            intro h
            have hv := congr_arg Fin.val h
            dsimp [one] at hv
            omega
          have h2 : (graphMPrime p).Adj (Sum.inr one) (Sum.inl one) := ⟨rfl, Nat.one_ne_zero⟩
          have h3 : (graphMPrime p).Adj (Sum.inl one) (Sum.inl j) := by
            intro h
            have hv := congr_arg Fin.val h
            dsimp [one] at hv
            omega
          exact ⟨Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil)),
            by simp [distMPrime, h00]⟩
        · by_cases hi0 : i.1 = 0
          · have hj0 : j.1 ≠ 0 := fun hj ↦ h00 ⟨hi0, hj⟩
            have h1 : (graphMPrime p).Adj (Sum.inr i) (Sum.inr j) :=
              fun hij ↦ hj0 (hij ▸ hi0)
            have h2 : (graphMPrime p).Adj (Sum.inr j) (Sum.inl j) := ⟨rfl, hj0⟩
            exact ⟨Walk.cons h1 (Walk.cons h2 Walk.nil),
              by simp [distMPrime, hm, h00]⟩
          · have hij : i ≠ j := fun h ↦ hm ⟨h, hi0⟩
            have h1 : (graphMPrime p).Adj (Sum.inr i) (Sum.inl i) := ⟨rfl, hi0⟩
            have h2 : (graphMPrime p).Adj (Sum.inl i) (Sum.inl j) := hij
            exact ⟨Walk.cons h1 (Walk.cons h2 Walk.nil),
              by simp [distMPrime, hm, h00]⟩

private lemma distMPrime_lip_adj {p : ℕ} {x z : Fin p ⊕ Fin p}
    (hadj : (graphMPrime p).Adj x z) (y : Fin p ⊕ Fin p) :
    distMPrime x y ≤ distMPrime z y + 1 := by
  cases x with
  | inl ix =>
    cases z with
    | inl iz =>
      have hne : ix ≠ iz := hadj
      cases y with
      | inl iy =>
        simp only [distMPrime]
        split_ifs
        all_goals omega
      | inr iy =>
        by_cases hx0 : ix.1 = 0
        · have hz0 : iz.1 ≠ 0 := fun h ↦ hne (Fin.ext (hx0.trans h.symm))
          simp only [distMPrime, hx0, hz0, ne_eq, not_true_eq_false, and_false, false_and,
            true_and, ↓reduceIte]
          split_ifs
          all_goals omega
        · simp only [distMPrime, hx0, false_and, ↓reduceIte]
          split_ifs
          all_goals omega
    | inr iz =>
      obtain ⟨rfl, hix0⟩ := hadj
      cases y with
      | inl iy =>
        simp only [distMPrime, hix0, ne_eq, not_false_eq_true, and_true, false_and, ↓reduceIte]
        split_ifs
        all_goals omega
      | inr iy =>
        simp only [distMPrime, hix0, ne_eq, not_false_eq_true, and_true, false_and, ↓reduceIte]
        split_ifs
        all_goals omega
  | inr ix =>
    cases z with
    | inr iz =>
      have hne : ix ≠ iz := hadj
      cases y with
      | inr iy =>
        simp only [distMPrime]
        split_ifs
        all_goals omega
      | inl iy =>
        by_cases hx0 : ix.1 = 0
        · have hz0 : iz.1 ≠ 0 := fun h ↦ hne (Fin.ext (hx0.trans h.symm))
          simp only [distMPrime, hx0, hz0, ne_eq, not_true_eq_false, and_false, false_and,
            true_and, ↓reduceIte]
          split_ifs
          all_goals omega
        · simp only [distMPrime, hx0, false_and, ↓reduceIte]
          split_ifs
          all_goals omega
    | inl iz =>
      obtain ⟨rfl, hix0⟩ := hadj
      cases y with
      | inr iy =>
        simp only [distMPrime, hix0, ne_eq, not_false_eq_true, and_true, false_and, ↓reduceIte]
        split_ifs
        all_goals omega
      | inl iy =>
        simp only [distMPrime, hix0, ne_eq, not_false_eq_true, and_true, false_and, ↓reduceIte]
        split_ifs
        all_goals omega

private lemma distMPrime_le_walk_length {p : ℕ} :
    ∀ {x y : Fin p ⊕ Fin p} (q : (graphMPrime p).Walk x y), distMPrime x y ≤ q.length
  | x, _, Walk.nil => by
    cases x with
    | inl _ => simp [distMPrime]
    | inr _ => simp [distMPrime]
  | _, y, Walk.cons hadj q => by
    have ih := distMPrime_le_walk_length q
    have hl := distMPrime_lip_adj hadj y
    simp only [Walk.length_cons]
    omega

/-- Connectivity and exact pairwise distance formula on `graphMPrime p` for `p ≥ 2`. -/
theorem graphMPrime_connected_and_dist {p : ℕ} (hp : 2 ≤ p) :
    (graphMPrime p).Connected ∧
      ∀ x y : Fin p ⊕ Fin p, (graphMPrime p).dist x y = distMPrime x y := by
  have _ : Nonempty (Fin p ⊕ Fin p) := ⟨Sum.inl ⟨0, by omega⟩⟩
  have hconn : (graphMPrime p).Connected := by
    refine Connected.mk ?_
    intro x y
    obtain ⟨q, _⟩ := exists_walk_distMPrime hp x y
    exact ⟨q⟩
  refine ⟨hconn, fun x y ↦ ?_⟩
  obtain ⟨q, hq⟩ := exists_walk_distMPrime hp x y
  have hle : (graphMPrime p).dist x y ≤ distMPrime x y := hq ▸ dist_le q
  obtain ⟨r, hr⟩ := hconn.exists_walk_length_eq_dist x y
  have hge : distMPrime x y ≤ (graphMPrime p).dist x y := hr ▸ distMPrime_le_walk_length r
  omega

/-- For $p \ge 3$ (and indeed $p \ge 2$), the graph $M'_{2p}$ has diameter 3. -/
theorem graphMPrime_diam_eq_three {p : ℕ} (hp : 3 ≤ p) :
    (graphMPrime p).diam = 3 := by
  obtain ⟨hconn, hdist⟩ := graphMPrime_connected_and_dist (p := p) (by omega)
  let z0 : Fin p := ⟨0, by omega⟩
  refine diam_eq_three_of_dist_bounds hconn (fun x y ↦ ?_) ⟨Sum.inl z0, Sum.inr z0, ?_⟩
  · rw [hdist x y]
    cases x with
    | inl _ =>
      cases y with
      | inl _ =>
        simp only [distMPrime]
        split_ifs
        all_goals omega
      | inr _ =>
        simp only [distMPrime]
        split_ifs
        all_goals omega
    | inr _ =>
      cases y with
      | inl _ =>
        simp only [distMPrime]
        split_ifs
        all_goals omega
      | inr _ =>
        simp only [distMPrime]
        split_ifs
        all_goals omega
  · rw [hdist]
    simp [distMPrime, z0]

/-- Non-universal line slice on `graphMPrime p` associated to `s ⊆ Fin p`. -/
@[expose]
def sliceMPrime {p : ℕ} (s : Finset (Fin p)) : Set (Fin p ⊕ Fin p) :=
  {z : Fin p ⊕ Fin p |
    match z with
    | Sum.inl i => i ∈ s
    | Sum.inr i => i ∈ s}

private lemma graphMPrime_line_univ_match {p : ℕ} (hp : 2 ≤ p) {i : Fin p}
    (hi0 : i.1 ≠ 0) :
    line (graphMPrime p) (Sum.inl i) (Sum.inr i) = Set.univ := by
  obtain ⟨_, hdist⟩ := graphMPrime_connected_and_dist hp
  have hne : (Sum.inl i : Fin p ⊕ Fin p) ≠ Sum.inr i := by simp
  ext z
  simp only [Set.mem_univ, iff_true]
  by_cases hzx : z = Sum.inl i
  · subst hzx
    exact left_mem_line _ _
  · by_cases hzy : z = Sum.inr i
    · subst hzy
      exact right_mem_line _ _
    · rw [mem_line_iff_dist hne]
      cases z with
      | inl k =>
        have hki : k ≠ i := fun h ↦ hzx (congr_arg Sum.inl h)
        left
        rw [hdist, hdist, hdist]
        simp [distMPrime, hki, hi0]
      | inr k =>
        have hki : k ≠ i := fun h ↦ hzy (congr_arg Sum.inr h)
        right
        right
        rw [hdist, hdist, hdist]
        simp [distMPrime, Ne.symm hki, hi0]

private lemma graphMPrime_line_univ_zero {p : ℕ} (hp : 2 ≤ p) :
    line (graphMPrime p) (Sum.inl ⟨0, by omega⟩) (Sum.inr ⟨0, by omega⟩) = Set.univ := by
  obtain ⟨_, hdist⟩ := graphMPrime_connected_and_dist hp
  let z0 : Fin p := ⟨0, by omega⟩
  have hne : (Sum.inl z0 : Fin p ⊕ Fin p) ≠ Sum.inr z0 := by simp
  ext z
  simp only [Set.mem_univ, iff_true]
  by_cases hzx : z = Sum.inl z0
  · subst hzx
    exact left_mem_line _ _
  · by_cases hzy : z = Sum.inr z0
    · subst hzy
      exact right_mem_line _ _
    · rw [mem_line_iff_dist hne]
      right
      left
      cases z with
      | inl k =>
        have hk : k ≠ z0 := fun h ↦ hzx (congr_arg Sum.inl h)
        have hk0 : k.1 ≠ 0 := fun h ↦ hk (Fin.ext h)
        rw [hdist, hdist, hdist]
        simp [distMPrime, z0, hk, Ne.symm hk, hk0]
      | inr k =>
        have hk : k ≠ z0 := fun h ↦ hzy (congr_arg Sum.inr h)
        have hk0 : k.1 ≠ 0 := fun h ↦ hk (Fin.ext h)
        rw [hdist, hdist, hdist]
        simp [distMPrime, z0, hk, hk0]

private lemma graphMPrime_line_inl_inl {p : ℕ} (hp : 2 ≤ p) {i j : Fin p}
    (hij : i ≠ j) :
    line (graphMPrime p) (Sum.inl i) (Sum.inl j) = sliceMPrime ({i, j} : Finset (Fin p)) := by
  obtain ⟨_, hdist⟩ := graphMPrime_connected_and_dist hp
  have hne : (Sum.inl i : Fin p ⊕ Fin p) ≠ Sum.inl j := fun h ↦ hij (Sum.inl.inj h)
  ext z
  rw [mem_line_iff_dist hne]
  cases z with
  | inl k =>
    simp only [sliceMPrime, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton,
      hdist, distMPrime, hij, ↓reduceIte]
    by_cases hki : k = i
    · subst hki
      simp [hij]
    · by_cases hkj : k = j
      · subst hkj
        simp [hki, hij]
      · simp [hki, hkj, Ne.symm hki, Ne.symm hkj]
  | inr k =>
    simp only [sliceMPrime, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton,
      hdist, distMPrime, hij, ↓reduceIte]
    by_cases hki : k = i
    · subst hki
      by_cases hk0 : k.1 = 0
      · have hj0 : j.1 ≠ 0 := fun h ↦ hij (Fin.ext (hk0.trans h.symm))
        simp [hk0, hj0, hij, Ne.symm hij]
      · simp [hk0, hij, Ne.symm hij]
    · by_cases hkj : k = j
      · subst hkj
        by_cases hk0 : k.1 = 0
        · have hi0 : i.1 ≠ 0 := fun h ↦ hij (Fin.ext (h.trans hk0.symm))
          simp [hk0, hi0, hij, Ne.symm hij]
        · simp [hk0, hij, Ne.symm hij]
      · have hik : i ≠ k := Ne.symm hki
        have hjk : j ≠ k := Ne.symm hkj
        by_cases hk0 : k.1 = 0
        · by_cases hi0 : i.1 = 0
          · exact absurd (Fin.ext (hk0.trans hi0.symm)) hki
          · by_cases hj0 : j.1 = 0
            · exact absurd (Fin.ext (hk0.trans hj0.symm)) hkj
            · simp [hki, hkj, hik, hjk, hk0, hi0, hj0]
        · simp [hki, hkj, hik, hjk, hk0]

private lemma graphMPrime_line_inr_inr {p : ℕ} (hp : 2 ≤ p) {i j : Fin p}
    (hij : i ≠ j) :
    line (graphMPrime p) (Sum.inr i) (Sum.inr j) = sliceMPrime ({i, j} : Finset (Fin p)) := by
  obtain ⟨_, hdist⟩ := graphMPrime_connected_and_dist hp
  have hne : (Sum.inr i : Fin p ⊕ Fin p) ≠ Sum.inr j := fun h ↦ hij (Sum.inr.inj h)
  ext z
  rw [mem_line_iff_dist hne]
  cases z with
  | inr k =>
    simp only [sliceMPrime, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton,
      hdist, distMPrime, hij, ↓reduceIte]
    by_cases hki : k = i
    · subst hki
      simp [hij]
    · by_cases hkj : k = j
      · subst hkj
        simp [hki, hij]
      · simp [hki, hkj, Ne.symm hki, Ne.symm hkj]
  | inl k =>
    simp only [sliceMPrime, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton,
      hdist, distMPrime, hij, ↓reduceIte]
    by_cases hki : k = i
    · subst hki
      by_cases hk0 : k.1 = 0
      · have hj0 : j.1 ≠ 0 := fun h ↦ hij (Fin.ext (hk0.trans h.symm))
        simp [hk0, hj0, hij, Ne.symm hij]
      · simp [hk0, hij, Ne.symm hij]
    · by_cases hkj : k = j
      · subst hkj
        by_cases hk0 : k.1 = 0
        · have hi0 : i.1 ≠ 0 := fun h ↦ hij (Fin.ext (h.trans hk0.symm))
          simp [hk0, hi0, hij, Ne.symm hij]
        · simp [hk0, hij, Ne.symm hij]
      · have hik : i ≠ k := Ne.symm hki
        have hjk : j ≠ k := Ne.symm hkj
        by_cases hk0 : k.1 = 0
        · by_cases hi0 : i.1 = 0
          · exact absurd (Fin.ext (hk0.trans hi0.symm)) hki
          · by_cases hj0 : j.1 = 0
            · exact absurd (Fin.ext (hk0.trans hj0.symm)) hkj
            · simp [hki, hkj, hik, hjk, hk0, hi0, hj0]
        · simp [hki, hkj, hik, hjk, hk0]

private lemma graphMPrime_line_inl_inr_ne {p : ℕ} (hp : 2 ≤ p) {i j : Fin p}
    (hij : i ≠ j) :
    line (graphMPrime p) (Sum.inl i) (Sum.inr j) = sliceMPrime ({i, j} : Finset (Fin p)) := by
  obtain ⟨_, hdist⟩ := graphMPrime_connected_and_dist hp
  have hne : (Sum.inl i : Fin p ⊕ Fin p) ≠ Sum.inr j := by simp
  have h_not00 : ¬ (i.1 = 0 ∧ j.1 = 0) :=
    fun ⟨hi0, hj0⟩ ↦ hij (Fin.ext (hi0.trans hj0.symm))
  ext z
  rw [mem_line_iff_dist hne]
  cases z with
  | inl k =>
    simp only [sliceMPrime, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton,
      hdist, distMPrime, hij, h_not00, false_and, ↓reduceIte]
    by_cases hki : k = i
    · subst hki
      simp [hij, h_not00]
    · by_cases hkj : k = j
      · subst hkj
        by_cases hj0 : k.1 = 0
        · simp [hki, Ne.symm hki, hj0]
        · simp [hki, Ne.symm hki, hj0]
      · have hik : i ≠ k := Ne.symm hki
        have hjk : j ≠ k := Ne.symm hkj
        by_cases hk0 : k.1 = 0
        · by_cases hj0 : j.1 = 0
          · exact absurd (Fin.ext (hk0.trans hj0.symm)) hkj
          · simp [hki, hkj, hik, hjk, hk0, hj0]
        · simp [hki, hkj, hik, hjk, hk0]
  | inr k =>
    simp only [sliceMPrime, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton,
      hdist, distMPrime, hij, h_not00, false_and, ↓reduceIte]
    by_cases hkj : k = j
    · subst hkj
      simp [hij, h_not00]
    · by_cases hki : k = i
      · subst hki
        by_cases hi0 : k.1 = 0
        · simp [hkj, Ne.symm hkj, hi0]
        · simp [hkj, Ne.symm hkj, hi0]
      · have hik : i ≠ k := Ne.symm hki
        have hjk : j ≠ k := Ne.symm hkj
        by_cases hk0 : k.1 = 0
        · by_cases hi0 : i.1 = 0
          · exact absurd (Fin.ext (hk0.trans hi0.symm)) hki
          · simp [hki, hkj, hik, hjk, hk0, hi0]
        · simp [hki, hkj, hik, hjk, hk0]

/-- Every graph $M'_{2p}$ ($p \ge 2$) has a universal line. -/
theorem graphMPrime_hasUniversalLine {p : ℕ} (hp : 2 ≤ p) :
    HasUniversalLine (graphMPrime p) :=
  ⟨Sum.inl ⟨0, by omega⟩, Sum.inr ⟨0, by omega⟩, by simp,
    (graphMPrime_line_univ_zero hp).symm⟩

/-- Exact line count $\ell(M'_{2p}) = \binom{p}{2} + 1$ for $p \ge 3$. -/
theorem graphMPrime_lineCount {p : ℕ} (hp : 3 ≤ p) :
    lineCount (graphMPrime p) = Nat.choose p 2 + 1 := by
  have hp2 : 2 ≤ p := by omega
  let P2 : Set (Finset (Fin p)) := ((Finset.univ : Finset (Fin p)).powersetCard 2 : Set _)
  have hlines_eq :
      graphLines (graphMPrime p) = insert Set.univ (sliceMPrime '' P2) := by
    ext l
    constructor
    · rintro ⟨x, y, hne, rfl⟩
      cases x with
      | inl i =>
        cases y with
        | inl j =>
          have hij : i ≠ j := fun h ↦ hne (congr_arg Sum.inl h)
          right
          refine ⟨{i, j}, ?_, (graphMPrime_line_inl_inl hp2 hij).symm⟩
          simp [P2, Finset.mem_powersetCard, Finset.card_pair hij]
        | inr j =>
          by_cases hij : i = j
          · subst hij
            left
            by_cases hi0 : i.1 = 0
            · have hi_eq : i = ⟨0, Nat.zero_lt_of_lt hp⟩ := Fin.ext hi0
              rw [hi_eq]
              exact graphMPrime_line_univ_zero hp2
            · exact graphMPrime_line_univ_match hp2 hi0
          · right
            refine ⟨{i, j}, ?_, (graphMPrime_line_inl_inr_ne hp2 hij).symm⟩
            simp [P2, Finset.mem_powersetCard, Finset.card_pair hij]
      | inr i =>
        cases y with
        | inl j =>
          rw [line_comm]
          by_cases hji : j = i
          · subst hji
            left
            by_cases hj0 : j.1 = 0
            · have hj_eq : j = ⟨0, Nat.zero_lt_of_lt hp⟩ := Fin.ext hj0
              rw [hj_eq]
              exact graphMPrime_line_univ_zero hp2
            · exact graphMPrime_line_univ_match hp2 hj0
          · right
            refine ⟨{j, i}, ?_, (graphMPrime_line_inl_inr_ne hp2 hji).symm⟩
            simp [P2, Finset.mem_powersetCard, Finset.card_pair hji]
        | inr j =>
          have hij : i ≠ j := fun h ↦ hne (congr_arg Sum.inr h)
          right
          refine ⟨{i, j}, ?_, (graphMPrime_line_inr_inr hp2 hij).symm⟩
          simp [P2, Finset.mem_powersetCard, Finset.card_pair hij]
    · rintro (rfl | ⟨s, hs, rfl⟩)
      · exact graphMPrime_hasUniversalLine hp2
      · simp only [P2, Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ,
          true_and] at hs
        obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hs
        exact ⟨Sum.inl i, Sum.inl j, fun h ↦ hij (Sum.inl.inj h),
          (graphMPrime_line_inl_inl hp2 hij).symm⟩
  have huniv_not : (Set.univ : Set (Fin p ⊕ Fin p)) ∉ sliceMPrime '' P2 := by
    rintro ⟨s, hs, hs_eq⟩
    simp only [P2, Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ,
      true_and] at hs
    have hs_univ : s = Finset.univ := by
      ext i
      simp only [Finset.mem_univ, iff_true]
      have hmem : (Sum.inl i : Fin p ⊕ Fin p) ∈ sliceMPrime s := by
        rw [hs_eq]
        trivial
      exact hmem
    have hcard_s : s.card = p := by
      rw [hs_univ, Finset.card_univ, Fintype.card_fin]
    omega
  have hinj : Function.Injective (@sliceMPrime p) := by
    intro s₁ s₂ heq
    ext i
    have h1 : (Sum.inl i ∈ sliceMPrime s₁) ↔ (Sum.inl i ∈ sliceMPrime s₂) := by
      rw [heq]
    exact h1
  rw [lineCount_def, hlines_eq, Set.ncard_insert_of_notMem huniv_not]
  rw [Set.ncard_image_of_injective P2 hinj]
  have hp2_card : P2.ncard = Nat.choose p 2 := by
    rw [Set.ncard_coe_finset, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  omega

/-- For $p \ge 3$, $\ell(M'_{2p}) < |V(M'_{2p})|$ holds if and only if $p \in \{3, 4\}$
(so $M'_{2p} \in \{M'_6, M'_8\}$). -/
theorem graphMPrime_lineCount_lt_card_iff {p : ℕ} (hp : 3 ≤ p) :
    lineCount (graphMPrime p) < Fintype.card (Fin p ⊕ Fin p) ↔ p = 3 ∨ p = 4 := by
  rw [graphMPrime_lineCount hp, Fintype.card_sum, Fintype.card_fin]
  constructor
  · intro hlt
    have hp_le4 : p ≤ 4 := by
      by_contra hgt
      have hp5 : 5 ≤ p := by omega
      have hch : 2 * p ≤ Nat.choose p 2 := by
        rw [Nat.choose_two_right]
        have hp4 : 4 ≤ p - 1 := by omega
        have hmul : p * 4 ≤ p * (p - 1) := Nat.mul_le_mul_left p hp4
        omega
      omega
    omega
  · rintro (rfl | rfl)
    · decide
    · decide

/-- Two-clique recognition lemma for $M'_{2p}$: if `V` partitions into `{x} ⊔ B₁ ⊔ {w} ⊔ B₂`
where `{x} ∪ B₁` and `{w} ∪ B₂` are cliques of size `p = B₁.ncard + 1`, `x` has no edges
to `{w} ∪ B₂`, `w` has no edges to `{x} ∪ B₁`, and `f : V → V` maps `B₁` bijectively onto
`B₂` giving the cross-edges between `B₁` and `B₂`, then `G ≃g graphMPrime (B₁.ncard + 1)`. -/
theorem iso_graphMPrime_of_two_cliques {V : Type*} [Finite V] {G : SimpleGraph V}
    {x w : V} {B₁ B₂ : Set V} {f : V → V}
    (hx_not_B1 : x ∉ B₁) (hw_not_B2 : w ∉ B₂)
    (hdisj : Disjoint (insert x B₁) (insert w B₂))
    (hcov : ∀ z : V, z ∈ insert x B₁ ∨ z ∈ insert w B₂)
    (hclique1 : G.IsClique (insert x B₁))
    (hclique2 : G.IsClique (insert w B₂))
    (hx_no : ∀ z ∈ insert w B₂, ¬ G.Adj x z)
    (hw_no : ∀ z ∈ insert x B₁, ¬ G.Adj w z)
    (hf_bij : Set.BijOn f B₁ B₂)
    (hf_adj : ∀ u ∈ B₁, ∀ v ∈ B₂, G.Adj u v ↔ v = f u) :
    Nonempty (G ≃g graphMPrime (B₁.ncard + 1)) := by
  classical
  let _ := Fintype.ofFinite V
  let k := B₁.ncard
  have hcard_B1 : Fintype.card B₁ = k := by
    rw [← Nat.card_eq_fintype_card]
    exact (Set.ncard_def B₁).symm
  let eB1 : Fin k ≃ B₁ := (Fintype.equivFinOfCardEq hcard_B1).symm
  let toV : Fin (k + 1) ⊕ Fin (k + 1) → V := fun s ↦
    match s with
    | Sum.inl idx =>
      if h0 : idx.1 = 0 then x else (eB1 ⟨idx.1 - 1, by omega⟩).1
    | Sum.inr idx =>
      if h0 : idx.1 = 0 then w else f (eB1 ⟨idx.1 - 1, by omega⟩).1
  have htoV_inl_mem : ∀ i : Fin (k + 1), toV (Sum.inl i) ∈ insert x B₁ := by
    intro i
    dsimp [toV]
    split_ifs with h0
    · exact Set.mem_insert x B₁
    · exact Set.mem_insert_of_mem x (eB1 ⟨i.1 - 1, by omega⟩).2
  have htoV_inr_mem : ∀ i : Fin (k + 1), toV (Sum.inr i) ∈ insert w B₂ := by
    intro i
    dsimp [toV]
    split_ifs with h0
    · exact Set.mem_insert w B₂
    · exact Set.mem_insert_of_mem w (hf_bij.mapsTo (eB1 ⟨i.1 - 1, by omega⟩).2)
  have htoV_inl_inj : Function.Injective (fun i : Fin (k + 1) ↦ toV (Sum.inl i)) := by
    intro i₁ i₂ heq
    dsimp [toV] at heq
    split_ifs at heq with h1 h2 h2
    · exact Fin.ext (h1.trans h2.symm)
    · exfalso
      exact hx_not_B1 (heq ▸ (eB1 ⟨i₂.1 - 1, by omega⟩).2)
    · exfalso
      exact hx_not_B1 (heq.symm ▸ (eB1 ⟨i₁.1 - 1, by omega⟩).2)
    · have hsub := eB1.injective (Subtype.ext heq)
      have hv := congr_arg Fin.val hsub
      dsimp at hv
      exact Fin.ext (by omega)
  have htoV_inr_inj : Function.Injective (fun i : Fin (k + 1) ↦ toV (Sum.inr i)) := by
    intro i₁ i₂ heq
    dsimp [toV] at heq
    split_ifs at heq with h1 h2 h2
    · exact Fin.ext (h1.trans h2.symm)
    · exfalso
      exact hw_not_B2 (heq ▸ hf_bij.mapsTo (eB1 ⟨i₂.1 - 1, by omega⟩).2)
    · exfalso
      exact hw_not_B2 (heq.symm ▸ hf_bij.mapsTo (eB1 ⟨i₁.1 - 1, by omega⟩).2)
    · have hu := hf_bij.injOn (eB1 ⟨i₁.1 - 1, by omega⟩).2
        (eB1 ⟨i₂.1 - 1, by omega⟩).2 heq
      have hsub := eB1.injective (Subtype.ext hu)
      have hv := congr_arg Fin.val hsub
      dsimp at hv
      exact Fin.ext (by omega)
  have htoV_bij : Function.Bijective toV := by
    refine ⟨?_, ?_⟩
    · intro s₁ s₂ heq
      cases s₁ with
      | inl i₁ =>
        cases s₂ with
        | inl i₂ => exact congr_arg Sum.inl (htoV_inl_inj heq)
        | inr i₂ =>
          exfalso
          exact Set.disjoint_left.mp hdisj (htoV_inl_mem i₁) (heq ▸ htoV_inr_mem i₂)
      | inr i₁ =>
        cases s₂ with
        | inl i₂ =>
          exfalso
          exact Set.disjoint_left.mp hdisj (heq ▸ htoV_inl_mem i₂) (htoV_inr_mem i₁)
        | inr i₂ => exact congr_arg Sum.inr (htoV_inr_inj heq)
    · intro z
      rcases hcov z with (rfl | hzB1) | (rfl | hzB2)
      · exact ⟨Sum.inl ⟨0, by omega⟩, by simp [toV]⟩
      · let j := eB1.symm ⟨z, hzB1⟩
        refine ⟨Sum.inl ⟨j.1 + 1, by omega⟩, ?_⟩
        have hne0 : j.1 + 1 ≠ 0 := by omega
        simp only [toV, hne0, ↓reduceDIte]
        have hj : (⟨j.1 + 1 - 1, by omega⟩ : Fin k) = j := by
          ext
          dsimp
        rw [hj]
        exact congr_arg Subtype.val (eB1.apply_symm_apply ⟨z, hzB1⟩)
      · exact ⟨Sum.inr ⟨0, by omega⟩, by simp [toV]⟩
      · obtain ⟨u, huB1, hfu⟩ := hf_bij.surjOn hzB2
        let j := eB1.symm ⟨u, huB1⟩
        refine ⟨Sum.inr ⟨j.1 + 1, by omega⟩, ?_⟩
        have hne0 : j.1 + 1 ≠ 0 := by omega
        simp only [toV, hne0, ↓reduceDIte]
        have hj : (⟨j.1 + 1 - 1, by omega⟩ : Fin k) = j := by
          ext
          dsimp
        rw [hj]
        have heu : (eB1 j).1 = u := congr_arg Subtype.val (eB1.apply_symm_apply ⟨u, huB1⟩)
        rw [heu, hfu]
  let eqv : Fin (k + 1) ⊕ Fin (k + 1) ≃ V := Equiv.ofBijective toV htoV_bij
  refine ⟨({
    toEquiv := eqv.symm
    map_rel_iff' := ?_
  } : G ≃g graphMPrime (k + 1))⟩
  intro a b
  obtain ⟨s₁, rfl⟩ := eqv.surjective a
  obtain ⟨s₂, rfl⟩ := eqv.surjective b
  rw [eqv.symm_apply_apply, eqv.symm_apply_apply]
  change (graphMPrime (k + 1)).Adj s₁ s₂ ↔ G.Adj (toV s₁) (toV s₂)
  cases s₁ with
  | inl i₁ =>
    cases s₂ with
    | inl i₂ =>
      simp only [graphMPrime]
      exact ⟨fun hne ↦ hclique1 (htoV_inl_mem i₁) (htoV_inl_mem i₂)
        (fun hv ↦ hne (htoV_inl_inj hv)),
        fun hadj heq ↦ G.loopless.irrefl _ (heq ▸ hadj)⟩
    | inr i₂ =>
      simp only [graphMPrime]
      by_cases h10 : i₁.1 = 0
      · have hx_eq : toV (Sum.inl i₁) = x := by simp only [toV, h10, ↓reduceDIte]
        rw [hx_eq]
        exact ⟨fun ⟨_, hne0⟩ ↦ absurd h10 hne0,
          fun hadj ↦ absurd hadj (hx_no _ (htoV_inr_mem i₂))⟩
      · by_cases h20 : i₂.1 = 0
        · have hw_eq : toV (Sum.inr i₂) = w := by simp only [toV, h20, ↓reduceDIte]
          rw [hw_eq, adj_comm]
          exact ⟨fun ⟨heq, _⟩ ↦ absurd (heq ▸ h20) h10,
            fun hadj ↦ absurd hadj (hw_no _ (htoV_inl_mem i₁))⟩
        · have hu_eq : toV (Sum.inl i₁) = (eB1 ⟨i₁.1 - 1, by omega⟩).1 := by
            simp only [toV, h10, ↓reduceDIte]
          have hv_eq : toV (Sum.inr i₂) = f (eB1 ⟨i₂.1 - 1, by omega⟩).1 := by
            simp only [toV, h20, ↓reduceDIte]
          rw [hu_eq, hv_eq,
            hf_adj _ (eB1 ⟨i₁.1 - 1, by omega⟩).2 _
              (hf_bij.mapsTo (eB1 ⟨i₂.1 - 1, by omega⟩).2)]
          constructor
          · rintro ⟨rfl, _⟩
            rfl
          · intro hf_eq
            refine ⟨?_, h10⟩
            have hu := hf_bij.injOn (eB1 ⟨i₂.1 - 1, by omega⟩).2
              (eB1 ⟨i₁.1 - 1, by omega⟩).2 hf_eq
            have hsub := eB1.injective (Subtype.ext hu)
            have hv := congr_arg Fin.val hsub
            dsimp at hv
            exact Fin.ext (by omega)
  | inr i₁ =>
    cases s₂ with
    | inr i₂ =>
      simp only [graphMPrime]
      exact ⟨fun hne ↦ hclique2 (htoV_inr_mem i₁) (htoV_inr_mem i₂)
        (fun hv ↦ hne (htoV_inr_inj hv)),
        fun hadj heq ↦ G.loopless.irrefl _ (heq ▸ hadj)⟩
    | inl i₂ =>
      simp only [graphMPrime]
      rw [adj_comm]
      by_cases h20 : i₂.1 = 0
      · have hx_eq : toV (Sum.inl i₂) = x := by simp only [toV, h20, ↓reduceDIte]
        rw [hx_eq]
        exact ⟨fun ⟨heq, hne0⟩ ↦ absurd (heq ▸ h20) hne0,
          fun hadj ↦ absurd hadj (hx_no _ (htoV_inr_mem i₁))⟩
      · by_cases h10 : i₁.1 = 0
        · have hw_eq : toV (Sum.inr i₁) = w := by simp only [toV, h10, ↓reduceDIte]
          rw [hw_eq, adj_comm]
          exact ⟨fun ⟨_, hne0⟩ ↦ absurd h10 hne0,
            fun hadj ↦ absurd hadj (hw_no _ (htoV_inl_mem i₂))⟩
        · have hu_eq : toV (Sum.inl i₂) = (eB1 ⟨i₂.1 - 1, by omega⟩).1 := by
            simp only [toV, h20, ↓reduceDIte]
          have hv_eq : toV (Sum.inr i₁) = f (eB1 ⟨i₁.1 - 1, by omega⟩).1 := by
            simp only [toV, h10, ↓reduceDIte]
          rw [hu_eq, hv_eq,
            hf_adj _ (eB1 ⟨i₂.1 - 1, by omega⟩).2 _
              (hf_bij.mapsTo (eB1 ⟨i₁.1 - 1, by omega⟩).2)]
          constructor
          · rintro ⟨rfl, _⟩
            rfl
          · intro hf_eq
            refine ⟨?_, h10⟩
            have hu := hf_bij.injOn (eB1 ⟨i₁.1 - 1, by omega⟩).2
              (eB1 ⟨i₂.1 - 1, by omega⟩).2 hf_eq
            have hsub := eB1.injective (Subtype.ext hu)
            have hv := congr_arg Fin.val hsub
            dsimp at hv
            exact Fin.ext (by omega)

/-! ### The 14-graph family $\mathcal{F}$ -/

/-- Index type enumerating the 14 isomorphism classes in the family $\mathcal{F}$. -/
inductive GraphInF : Type
  | ga : GraphInF
  | gb : GraphInF
  | gc : GraphInF
  | gd : GraphInF
  | m211 : GraphInF
  | m311 : GraphInF
  | m3111 : GraphInF
  | m321 : GraphInF
  | m41111 : GraphInF
  | m4211 : GraphInF
  | m422 : GraphInF
  | m431 : GraphInF
  | mPrime6 : GraphInF
  | mPrime8 : GraphInF
  deriving DecidableEq

/-- Vertex carrier of the `k`-th member of the family $\mathcal{F}$. -/
@[expose]
def FVertex : GraphInF → Type
  | .ga => Fin 5
  | .gb => Fin 5
  | .gc => Fin 5
  | .gd => Fin 5
  | .m211 => MVertex 2 [1, 1]
  | .m311 => MVertex 3 [1, 1]
  | .m3111 => MVertex 3 [1, 1, 1]
  | .m321 => MVertex 3 [2, 1]
  | .m41111 => MVertex 4 [1, 1, 1, 1]
  | .m4211 => MVertex 4 [2, 1, 1]
  | .m422 => MVertex 4 [2, 2]
  | .m431 => MVertex 4 [3, 1]
  | .mPrime6 => Fin 3 ⊕ Fin 3
  | .mPrime8 => Fin 4 ⊕ Fin 4

instance instFintypeFVertex (k : GraphInF) : Fintype (FVertex k) := by
  cases k
  all_goals
    unfold FVertex
    infer_instance

/-- Concrete `SimpleGraph` corresponding to each of the 14 indices in $\mathcal{F}$. -/
@[expose]
def familyFGraph : (k : GraphInF) → SimpleGraph (FVertex k)
  | .ga => graphGa
  | .gb => graphGb
  | .gc => graphGc
  | .gd => graphGd
  | .m211 => graphM 2 [1, 1]
  | .m311 => graphM 3 [1, 1]
  | .m3111 => graphM 3 [1, 1, 1]
  | .m321 => graphM 3 [2, 1]
  | .m41111 => graphM 4 [1, 1, 1, 1]
  | .m4211 => graphM 4 [2, 1, 1]
  | .m422 => graphM 4 [2, 2]
  | .m431 => graphM 4 [3, 1]
  | .mPrime6 => graphMPrime 3
  | .mPrime8 => graphMPrime 4

/-- Predicate stating that `G` is isomorphic to one of the 14 graphs in $\mathcal{F}$. -/
@[expose]
def IsIsoToFamilyF {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ k : GraphInF, Nonempty (G ≃g familyFGraph k)

/-- Every member of $\mathcal{F}$ has diameter 3, fewer lines than vertices, and a
universal line. -/
theorem familyFGraph_props (k : GraphInF) :
    (familyFGraph k).diam = 3 ∧
    lineCount (familyFGraph k) < Fintype.card (FVertex k) ∧
    HasUniversalLine (familyFGraph k) := by
  cases k
  · refine ⟨graphGa_props.1, ?_, graphGa_props.2.2.1⟩
    change lineCount graphGa < Fintype.card (Fin 5)
    rw [graphGa_props.2.1]
    decide
  · refine ⟨graphGb_props.1, ?_, graphGb_props.2.2.1⟩
    change lineCount graphGb < Fintype.card (Fin 5)
    rw [graphGb_props.2.1]
    decide
  · refine ⟨graphGc_props.1, ?_, graphGc_props.2.2.1⟩
    change lineCount graphGc < Fintype.card (Fin 5)
    rw [graphGc_props.2.1]
    decide
  · refine ⟨graphGd_props.1, ?_, graphGd_props.2.2.1⟩
    change lineCount graphGd < Fintype.card (Fin 5)
    rw [graphGd_props.2.1]
    decide
  · refine ⟨graphM_diam_eq_three (by decide) (by decide) (by decide), ?_,
      graphM_hasUniversalLine (by decide) (by decide) (by decide)⟩
    change lineCount (graphM 2 [1, 1]) < Fintype.card (MVertex 2 [1, 1])
    rw [graphM211_lineCount, card_mVertex]
    decide
  · refine ⟨graphM_diam_eq_three (by decide) (by decide) (by decide), ?_,
      graphM_hasUniversalLine (by decide) (by decide) (by decide)⟩
    change lineCount (graphM 3 [1, 1]) < Fintype.card (MVertex 3 [1, 1])
    rw [graphM_lineCount (by decide) (by decide) (by decide) (by decide), card_mVertex]
    decide
  · refine ⟨graphM_diam_eq_three (by decide) (by decide) (by decide), ?_,
      graphM_hasUniversalLine (by decide) (by decide) (by decide)⟩
    change lineCount (graphM 3 [1, 1, 1]) < Fintype.card (MVertex 3 [1, 1, 1])
    rw [graphM_lineCount (by decide) (by decide) (by decide) (by decide), card_mVertex]
    decide
  · refine ⟨graphM_diam_eq_three (by decide) (by decide) (by decide), ?_,
      graphM_hasUniversalLine (by decide) (by decide) (by decide)⟩
    change lineCount (graphM 3 [2, 1]) < Fintype.card (MVertex 3 [2, 1])
    rw [graphM_lineCount (by decide) (by decide) (by decide) (by decide), card_mVertex]
    decide
  · refine ⟨graphM_diam_eq_three (by decide) (by decide) (by decide), ?_,
      graphM_hasUniversalLine (by decide) (by decide) (by decide)⟩
    change lineCount (graphM 4 [1, 1, 1, 1]) < Fintype.card (MVertex 4 [1, 1, 1, 1])
    rw [graphM_lineCount (by decide) (by decide) (by decide) (by decide), card_mVertex]
    decide
  · refine ⟨graphM_diam_eq_three (by decide) (by decide) (by decide), ?_,
      graphM_hasUniversalLine (by decide) (by decide) (by decide)⟩
    change lineCount (graphM 4 [2, 1, 1]) < Fintype.card (MVertex 4 [2, 1, 1])
    rw [graphM_lineCount (by decide) (by decide) (by decide) (by decide), card_mVertex]
    decide
  · refine ⟨graphM_diam_eq_three (by decide) (by decide) (by decide), ?_,
      graphM_hasUniversalLine (by decide) (by decide) (by decide)⟩
    change lineCount (graphM 4 [2, 2]) < Fintype.card (MVertex 4 [2, 2])
    rw [graphM_lineCount (by decide) (by decide) (by decide) (by decide), card_mVertex]
    decide
  · refine ⟨graphM_diam_eq_three (by decide) (by decide) (by decide), ?_,
      graphM_hasUniversalLine (by decide) (by decide) (by decide)⟩
    change lineCount (graphM 4 [3, 1]) < Fintype.card (MVertex 4 [3, 1])
    rw [graphM_lineCount (by decide) (by decide) (by decide) (by decide), card_mVertex]
    decide
  · refine ⟨graphMPrime_diam_eq_three (by decide), ?_,
      graphMPrime_hasUniversalLine (by decide)⟩
    exact (graphMPrime_lineCount_lt_card_iff (p := 3) (by decide)).mpr (Or.inl rfl)
  · refine ⟨graphMPrime_diam_eq_three (by decide), ?_,
      graphMPrime_hasUniversalLine (by decide)⟩
    exact (graphMPrime_lineCount_lt_card_iff (p := 4) (by decide)).mpr (Or.inr rfl)

/-- Backward implication of the main theorem: any finite graph isomorphic to a member of
$\mathcal{F}$ has diameter 3, fewer lines than vertices, and a universal line. -/
theorem familyF_backward {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h : IsIsoToFamilyF G) :
    G.diam = 3 ∧ lineCount G < Fintype.card V ∧ HasUniversalLine G := by
  rcases h with ⟨k, ⟨φ⟩⟩
  obtain ⟨hd, hlt, huniv⟩ := familyFGraph_props k
  refine ⟨(iso_diam_eq_three_iff φ).mpr hd, ?_, (iso_hasUniversalLine_iff φ).mpr huniv⟩
  rw [iso_lineCount_eq φ, Fintype.card_congr φ.toEquiv]
  exact hlt

end

end Papers.arxiv_2512_12047
