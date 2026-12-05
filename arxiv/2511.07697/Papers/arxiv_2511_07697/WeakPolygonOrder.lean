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

public import Papers.arxiv_2511_07697.LeviEquivalences

/-!
# Weak Generalised Polygon Finiteness, Distance Uniqueness, and Order Equalities

Structural and metric helpers for weak generalised `n`-gons of order `(s, t)` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

- Finiteness of points and lines (`weak_finite_points`, `weak_finite_lines`) and finite Levi-graph
  diameter bounds (`weak_edist_lt_top`, `weak_dist_le_n`, `weak_dist_triangle`).
- Shortest-path and unique-predecessor properties in the Levi graph (`weak_path_length_eq_dist`,
  `weak_existsUnique_adj_dist_sub_one`) and existence of opposite vertices at distance `n`
  (`weak_exists_opposite_of_point`).
- Characterization of weak generalised `n`-gons of order `(1, 1)` as ordinary `n`-gons on
  `Set.univ` (`isOrdinaryPolygonSubgeometry_univ_of_order_one_one`), and equality `s = t` when `n`
  is odd (`order_eq_of_odd_gonality`).

## Main declarations

- `Papers.arxiv_2511_07697.weak_finite_points`,
  `Papers.arxiv_2511_07697.weak_finite_lines`
- `Papers.arxiv_2511_07697.isOrdinaryPolygonSubgeometry_univ_of_order_one_one`
- `Papers.arxiv_2511_07697.order_eq_of_odd_gonality`

## Source correspondence

- `main.tex` (`arXiv:2511.07697v1`, Section 1.2.1, Theorem 1,
  lines 139–149): structural preliminaries and case `(i)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_07697

open Configuration

section WeakStructureHelpers

variable {P L : Type*} [Membership P L]

private lemma finite_edist_le_weak {V : Type*} {G : SimpleGraph V}
    (hfin : ∀ u : V, (G.neighborSet u).Finite) (u₀ : V) :
    ∀ k : ℕ, {v : V | G.edist u₀ v ≤ k}.Finite
  | 0 => by
    have heq : {v : V | G.edist u₀ v ≤ (0 : ℕ)} = {u₀} := by
      ext v
      rw [Set.mem_ofPred_eq, Set.mem_singleton_iff, Nat.cast_zero, nonpos_iff_eq_zero,
        SimpleGraph.edist_eq_zero_iff, eq_comm]
    exact heq ▸ Set.finite_singleton u₀
  | k + 1 => by
    have ih := finite_edist_le_weak hfin u₀ k
    refine (ih.union (ih.biUnion fun x _ ↦ hfin x)).subset fun v hv ↦ ?_
    obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_ne_top
      (lt_of_le_of_lt hv (ENat.natCast_lt_top (k + 1))).ne
    have hlen : w.length ≤ k + 1 := Nat.cast_le.mp (hw.trans_le hv)
    by_cases hlek : w.length ≤ k
    · exact Or.inl (hw.symm.trans_le (Nat.cast_le.mpr hlek))
    · have hwk : w.length = k + 1 := by omega
      rcases hrev : w.reverse with _ | @⟨_, x, _, hadj, q⟩
      · have hc := congrArg SimpleGraph.Walk.length hrev; simp [hwk] at hc
      · have hqlen : q.reverse.length = k := by
          have hc := congrArg SimpleGraph.Walk.length hrev
          simp [hwk] at hc; rw [SimpleGraph.Walk.length_reverse]; omega
        exact Or.inr (Set.mem_biUnion
          (q.reverse.edist_le.trans (Nat.cast_le.mpr hqlen.le)) hadj.symm)

/-- A weak generalised `n`-gon of order `(s, t)` has finitely many points. -/
lemma weak_finite_points {n s t : ℕ}
    [hW : IsWeakGeneralizedPolygon P L n] [HasPolygonOrder P L s t] : Finite P := by
  obtain ⟨u₀⟩ := hW.nonempty_elements
  have hball := finite_edist_le_weak (G := leviGraph P L)
    (HasPolygonOrder.finite_adj_leviGraph (s := s) (t := t)) u₀ n
  have hfin : Finite (P ⊕ L) := Set.finite_univ_iff.mp
    (hball.subset fun _ _ ↦ SimpleGraph.edist_le_ediam.trans hW.ediam_leviGraph.le)
  exact @Finite.of_injective P (P ⊕ L) hfin Sum.inl Sum.inl_injective

/-- A weak generalised `n`-gon of order `(s, t)` has finitely many lines. -/
lemma weak_finite_lines {n s t : ℕ}
    [hW : IsWeakGeneralizedPolygon P L n] [HasPolygonOrder P L s t] : Finite L := by
  let _ := hW.dual
  exact weak_finite_points (P := Dual L) (L := Dual P) (n := n) (s := t) (t := s)

/-- Every pair of vertices in a weak generalised `n`-gon has finite Levi-graph distance. -/
lemma weak_edist_lt_top {n : ℕ} [hW : IsWeakGeneralizedPolygon P L n] (u v : P ⊕ L) :
    (leviGraph P L).edist u v < ⊤ :=
  lt_of_le_of_lt (SimpleGraph.edist_le_ediam.trans hW.ediam_leviGraph.le) (ENat.natCast_lt_top n)

/-- Every path of length `≤ n` in the Levi graph of a weak generalised `n`-gon is shortest. -/
lemma weak_path_length_eq_dist {n : ℕ} [hW : IsWeakGeneralizedPolygon P L n]
    {u w : P ⊕ L} {r : (leviGraph P L).Walk u w} (hr : r.IsPath) (hlen : r.length ≤ n) :
    r.length = (leviGraph P L).dist u w := by
  classical
  have hgirth := hW.egirth_leviGraph
  obtain ⟨s, hs, hslen⟩ := r.reachable.exists_path_of_dist
  have hle : (leviGraph P L).dist u w ≤ r.length := SimpleGraph.dist_le r
  by_contra hne
  have hlt : s.length < r.length := by omega
  have hrs : r ≠ s := fun h ↦ hlt.ne (congrArg SimpleGraph.Walk.length h).symm
  obtain ⟨_, -, -, c, hc, hclen⟩ := hr.exists_isCycle_length_le_add_of_ne hs hrs
  have hge : 2 * n ≤ c.length := Nat.cast_le.mp (hgirth ▸ hc.egirth_le_length)
  omega

/-- Unique predecessor step at distance `k - 1` when `1 ≤ k < n` in a weak generalised `n`-gon. -/
lemma weak_existsUnique_adj_dist_sub_one {n k : ℕ}
    [hW : IsWeakGeneralizedPolygon P L n] {u v : P ⊕ L}
    (hk1 : 1 ≤ k) (hkn : k < n) (huv : (leviGraph P L).dist u v = k) :
    ∃! z : P ⊕ L, (leviGraph P L).Adj v z ∧ (leviGraph P L).dist u z = k - 1 := by
  classical
  have hconn := hW.connected_leviGraph
  have hgirth := hW.egirth_leviGraph
  have hex : ∃ z : P ⊕ L, (leviGraph P L).Adj v z ∧ (leviGraph P L).dist u z = k - 1 := by
    obtain ⟨r, hr_path, hr_len⟩ := hconn.exists_path_of_dist u v
    rcases hrv : r.reverse with _ | @⟨_, z, _, hadj, q⟩
    · have hc := congrArg SimpleGraph.Walk.length hrv
      rw [SimpleGraph.Walk.length_reverse, hr_len, huv] at hc; simp at hc; omega
    · have hq_path := ((SimpleGraph.Walk.cons_isPath_iff hadj q).mp (hrv ▸ hr_path.reverse)).1
      have hq_len : q.reverse.length = k - 1 := by
        have hc := congrArg SimpleGraph.Walk.length hrv
        rw [SimpleGraph.Walk.length_reverse, hr_len, huv] at hc
        simp only [SimpleGraph.Walk.length_cons] at hc; rw [SimpleGraph.Walk.length_reverse]; omega
      exact ⟨z, hadj, (weak_path_length_eq_dist (n := n) hq_path.reverse
        (by omega)).symm.trans hq_len⟩
  obtain ⟨z, hz_adj, hz_dist⟩ := hex
  refine ⟨z, ⟨hz_adj, hz_dist⟩, fun z' ⟨hz'_adj, hz'_dist⟩ ↦ ?_⟩
  by_contra hne
  have hnot_mem : ∀ {w : P ⊕ L} (q : (leviGraph P L).Walk w u), q.length = k - 1 → v ∉ q.support :=
    fun q hq_len hmem ↦ by
      have := SimpleGraph.dist_le (q.dropUntil v hmem)
      have := q.length_dropUntil_le_length hmem
      rw [SimpleGraph.dist_comm] at huv; omega
  obtain ⟨q₁, hq₁_path, hq₁_len⟩ := hconn.exists_path_of_dist z' u
  obtain ⟨q₂, hq₂_path, hq₂_len⟩ := hconn.exists_path_of_dist z u
  rw [SimpleGraph.dist_comm, hz'_dist] at hq₁_len; rw [SimpleGraph.dist_comm, hz_dist] at hq₂_len
  let p₁ := SimpleGraph.Walk.cons hz'_adj q₁; let p₂ := SimpleGraph.Walk.cons hz_adj q₂
  have hp₁ := (SimpleGraph.Walk.cons_isPath_iff hz'_adj q₁).mpr ⟨hq₁_path, hnot_mem q₁ hq₁_len⟩
  have hp₂ := (SimpleGraph.Walk.cons_isPath_iff hz_adj q₂).mpr ⟨hq₂_path, hnot_mem q₂ hq₂_len⟩
  have hp_ne : p₁ ≠ p₂ := fun hp ↦ hne (by simpa [p₁, p₂] using congrArg SimpleGraph.Walk.snd hp)
  obtain ⟨_, -, -, c, hc, hclen⟩ := hp₁.exists_isCycle_length_le_add_of_ne hp₂ hp_ne
  have hge : 2 * n ≤ c.length := Nat.cast_le.mp (hgirth ▸ hc.egirth_le_length)
  simp only [SimpleGraph.Walk.length_cons, hq₁_len, hq₂_len] at hclen; omega

/-- Every pair of vertices in a weak generalised `n`-gon has distance `≤ n`. -/
lemma weak_dist_le_n {n : ℕ} [hW : IsWeakGeneralizedPolygon P L n] (u v : P ⊕ L) :
    (leviGraph P L).dist u v ≤ n := by
  have hconn := hW.connected_leviGraph
  have hed := SimpleGraph.edist_le_ediam (G := leviGraph P L) (u := u) (v := v)
  rw [← (hconn u v).coe_dist_eq_edist, hW.ediam_leviGraph] at hed
  exact Nat.cast_le.mp hed

/-- Triangle inequality for Levi-graph distance in a weak generalised `n`-gon. -/
lemma weak_dist_triangle {n : ℕ} [hW : IsWeakGeneralizedPolygon P L n] (u v w : P ⊕ L) :
    (leviGraph P L).dist u w ≤ (leviGraph P L).dist u v + (leviGraph P L).dist v w := by
  obtain ⟨p, hp⟩ := hW.connected_leviGraph.exists_walk_length_eq_dist u v
  obtain ⟨q, hq⟩ := hW.connected_leviGraph.exists_walk_length_eq_dist v w
  simpa [hp, hq] using SimpleGraph.dist_le (p.append q)

/-- Cancellation for modular shifted indices `(i + a) % n = (i + b) % n`. -/
lemma nat_add_mod_inj {i a b n : ℕ} (ha : a < n) (hb : b < n)
    (h : (i + a) % n = (i + b) % n) : a = b := by
  have h1 : (i + a) % n = (i % n + a) % n := by rw [Nat.add_mod, Nat.mod_eq_of_lt ha]
  have h2 : (i + b) % n = (i % n + b) % n := by rw [Nat.add_mod, Nat.mod_eq_of_lt hb]
  rw [h1, h2] at h
  have hi : i % n < n := Nat.mod_lt i (by omega)
  rcases Nat.lt_or_ge (i % n + a) n with ha' | ha' <;>
    rcases Nat.lt_or_ge (i % n + b) n with hb' | hb'
  · rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at h; omega
  · have hrb : (i % n + b) % n = i % n + b - n := by
      rw [Nat.mod_eq_sub_mod hb', Nat.mod_eq_of_lt (by omega)]
    rw [Nat.mod_eq_of_lt ha', hrb] at h; omega
  · have hra : (i % n + a) % n = i % n + a - n := by
      rw [Nat.mod_eq_sub_mod ha', Nat.mod_eq_of_lt (by omega)]
    rw [hra, Nat.mod_eq_of_lt hb'] at h; omega
  · have hra : (i % n + a) % n = i % n + a - n := by
      rw [Nat.mod_eq_sub_mod ha', Nat.mod_eq_of_lt (by omega)]
    have hrb : (i % n + b) % n = i % n + b - n := by
      rw [Nat.mod_eq_sub_mod hb', Nat.mod_eq_of_lt (by omega)]
    rw [hra, hrb] at h; omega

/-- Every point `p₀` in a weak generalised `n`-gon has an opposite vertex at distance `n`. -/
lemma weak_exists_opposite_of_point {n : ℕ} [hW : IsWeakGeneralizedPolygon P L n]
    (p₀ : P) :
    ∃ v : P ⊕ L, (leviGraph P L).dist (Sum.inl p₀) v = n ∧
      ((Even n ∧ ∃ p₁ : P, v = Sum.inl p₁) ∨ (Odd n ∧ ∃ l₁ : L, v = Sum.inr l₁)) := by
  obtain ⟨S, hS, hp₀, -⟩ := hW.exists_polygon_containing (Sum.inl p₀) (Sum.inl p₀)
  obtain ⟨hn, p, l, hp, hl, hinc, hS_eq⟩ := (isOrdinaryPolygonSubgeometry_def n S).mp hS
  rw [hS_eq] at hp₀
  simp only [Set.mem_union, Set.mem_range, Function.comp_apply, Sum.inl.injEq,
    reduceCtorEq, exists_false, or_false] at hp₀
  obtain ⟨i₀, hi₀⟩ := hp₀
  have hn0 : 0 < n := by omega
  let p' : Fin n → P := fun j ↦ p ⟨(i₀.val + j.val) % n, Nat.mod_lt _ hn0⟩
  let l' : Fin n → L := fun j ↦ l ⟨(i₀.val + j.val) % n, Nat.mod_lt _ hn0⟩
  have hp'_inj : Function.Injective p' := fun a b hab ↦
    Fin.ext (nat_add_mod_inj a.isLt b.isLt (congrArg Fin.val (hp hab)))
  have hl'_inj : Function.Injective l' := fun a b hab ↦
    Fin.ext (nat_add_mod_inj a.isLt b.isLt (congrArg Fin.val (hl hab)))
  have hinc' : ∀ j : Fin n, p' j ∈ l' j ∧ p' ⟨(j.val + 1) % n, Nat.mod_lt _ hn0⟩ ∈ l' j := by
    intro j
    have h := hinc ⟨(i₀.val + j.val) % n, Nat.mod_lt _ hn0⟩
    refine ⟨h.1, ?_⟩
    have hmod : (i₀.val + (j.val + 1) % n) % n = ((i₀.val + j.val) % n + 1) % n := by
      rw [Nat.add_mod i₀.val ((j.val + 1) % n), Nat.mod_mod, ← Nat.add_mod,
        Nat.add_mod ((i₀.val + j.val) % n) 1, Nat.mod_mod, ← Nat.add_mod, add_assoc]
    simpa [p', l', Fin.ext_iff, hmod] using h.2
  have hp'0 : p' ⟨0, hn0⟩ = p₀ := by simpa [p', Nat.mod_eq_of_lt i₀.isLt] using hi₀
  let v : ℕ → P ⊕ L := fun r ↦
    if hr : r ≤ n then
      if r % 2 = 0 then Sum.inl (p' ⟨r / 2, by omega⟩)
      else Sum.inr (l' ⟨r / 2, by omega⟩)
    else Sum.inl p₀
  have hv_adj : ∀ r, r < n → (leviGraph P L).Adj (v r) (v (r + 1)) := by
    intro r hr
    by_cases he : r % 2 = 0
    · have hne : (r + 1) % 2 ≠ 0 := by omega
      have hdiv : (r + 1) / 2 = r / 2 := by omega
      simp only [v, hr.le, show r + 1 ≤ n by omega, ↓reduceDIte, he, ↓reduceIte, hne, hdiv]
      exact leviGraph_adj_inl_inr.mpr (hinc' ⟨r / 2, by omega⟩).1
    · have he1 : (r + 1) % 2 = 0 := by omega
      have hdiv : (r + 1) / 2 = r / 2 + 1 := by omega
      have hmod : (r / 2 + 1) % n = r / 2 + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [v, hr.le, show r + 1 ≤ n by omega, ↓reduceDIte, he, ↓reduceIte, he1, hdiv]
      simpa [Fin.ext_iff, hmod] using leviGraph_adj_inr_inl.mpr (hinc' ⟨r / 2, by omega⟩).2
  have hv_inj : ∀ r₁ r₂, r₁ ≤ n → r₂ ≤ n → v r₁ = v r₂ → r₁ = r₂ := by
    intro r₁ r₂ h₁ h₂ heq
    by_cases e₁ : r₁ % 2 = 0 <;> by_cases e₂ : r₂ % 2 = 0
    · simp only [v, h₁, h₂, ↓reduceDIte, e₁, e₂, ↓reduceIte, Sum.inl.injEq] at heq
      have hf := congrArg Fin.val (hp'_inj heq); simp only at hf; omega
    · simp [v, h₁, h₂, e₁, e₂] at heq
    · simp [v, h₁, h₂, e₁, e₂] at heq
    · simp only [v, h₁, h₂, ↓reduceDIte, e₁, e₂, ↓reduceIte, Sum.inr.injEq] at heq
      have hf := congrArg Fin.val (hl'_inj heq); simp only at hf; omega
  have hpath : ∀ m ≤ n, ∃ q : (leviGraph P L).Walk (v 0) (v m),
      q.IsPath ∧ q.length = m ∧ ∀ u, u ∈ q.support ↔ ∃ r ≤ m, u = v r := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨.nil, SimpleGraph.Walk.IsPath.nil, rfl, fun u ↦ ?_⟩
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton, Nat.le_zero, exists_eq_left]
    | succ m ih =>
      intro hm
      obtain ⟨q, hq_path, hq_len, hq_sup⟩ := ih (by omega)
      have hadj := hv_adj m (by omega)
      have hnot : v (m + 1) ∉ q.support := by
        intro hmem; obtain ⟨r, hrm, hr_eq⟩ := (hq_sup _).mp hmem
        exact absurd (hv_inj (m + 1) r hm (by omega) hr_eq) (by omega)
      refine ⟨q.concat hadj, hq_path.concat hnot hadj, by simp [hq_len], fun u ↦ ?_⟩
      simp only [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton, hq_sup]
      constructor
      · rintro (⟨r, hrm, rfl⟩ | rfl)
        · exact ⟨r, by omega, rfl⟩
        · exact ⟨m + 1, le_rfl, rfl⟩
      · rintro ⟨r, hrm, rfl⟩
        rcases eq_or_lt_of_le hrm with rfl | hlt
        · exact Or.inr rfl
        · exact Or.inl ⟨r, by omega, rfl⟩
  obtain ⟨q, hq_path, hq_len, _⟩ := hpath n le_rfl
  have hv0 : v 0 = Sum.inl p₀ := by simp [v, hp'0]
  let q' : (leviGraph P L).Walk (Sum.inl p₀) (v n) := q.copy hv0 rfl
  have hq'_len : q'.length = n := by rw [SimpleGraph.Walk.length_copy, hq_len]
  have hdist : (leviGraph P L).dist (Sum.inl p₀) (v n) = n :=
    (weak_path_length_eq_dist (n := n) ((SimpleGraph.Walk.isPath_copy _ _ _).mpr hq_path)
      hq'_len.le).symm.trans hq'_len
  refine ⟨v n, hdist, ?_⟩
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · left
    have he : n % 2 = 0 := by omega
    exact ⟨⟨k, hk⟩, p' ⟨n / 2, by omega⟩, by simp [v, he]⟩
  · right
    have he : n % 2 ≠ 0 := by omega
    exact ⟨⟨k, hk⟩, l' ⟨n / 2, by omega⟩, by simp [v, he]⟩

/-- A weak generalised `n`-gon of order `(1, 1)` is an ordinary `n`-gon on the whole element set
`Set.univ`. -/
theorem isOrdinaryPolygonSubgeometry_univ_of_order_one_one {n : ℕ}
    [hW : IsWeakGeneralizedPolygon P L n] [HasPolygonOrder P L 1 1] :
    IsOrdinaryPolygonSubgeometry P L n Set.univ := by
  classical
  have := weak_finite_points (P := P) (L := L) (n := n) (s := 1) (t := 1)
  have := weak_finite_lines (P := P) (L := L) (n := n) (s := 1) (t := 1)
  obtain ⟨p₀⟩ := hW.nonempty_points
  obtain ⟨S, hS, hp₀, -⟩ := hW.exists_polygon_containing (Sum.inl p₀) (Sum.inl p₀)
  obtain ⟨hn, p, l, hp, hl, hinc, hS_eq⟩ := (isOrdinaryPolygonSubgeometry_def n S).mp hS
  have hclosed : ∀ u v : P ⊕ L, u ∈ S → (leviGraph P L).Adj u v → v ∈ S := by
    intro u v hu huv
    have h3 := hW.three_le_gonality
    have hsub_two : 2 ≤ ((leviGraph P L).neighborSet u ∩ S).ncard := by
      rw [hS_eq] at hu
      rcases hu with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · let i' : Fin n := ⟨(i.val + n - 1) % n, Nat.mod_lt _ i.pos⟩
        have hmod : (i'.val + 1) % n = i.val := by
          by_cases hi0 : i.val = 0
          · simp [i', hi0, Nat.mod_eq_of_lt (show n - 1 < n by omega),
              Nat.mod_self, Nat.sub_add_cancel (by omega : 1 ≤ n)]
          · have hval : (i.val + n - 1) % n = i.val - 1 := by
              rw [show i.val + n - 1 = (i.val - 1) + 1 * n by omega,
                Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
            simp [i', hval, show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]
        have hp_prev : p i ∈ l i' := by
          have h2 := (hinc i').2
          rwa [show (⟨(i'.val + 1) % n, Nat.mod_lt _ i'.pos⟩ : Fin n) = i from
            Fin.ext hmod] at h2
        have hne_idx : i ≠ i' := fun h ↦ by
          have hv := congrArg Fin.val h; simp only [i'] at hv
          by_cases hi0 : i.val = 0
          · simp [hi0, Nat.mod_eq_of_lt (show n - 1 < n by omega)] at hv; omega
          · rw [show i.val + n - 1 = (i.val - 1) + 1 * n by omega,
              Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
        have hpair : ({Sum.inr (l i), Sum.inr (l i')} : Set (P ⊕ L)) ⊆
            (leviGraph P L).neighborSet (Sum.inl (p i)) ∩ S := by
          intro x hx; rcases hx with rfl | rfl
          · exact ⟨leviGraph_adj_inl_inr.mpr (hinc i).1,
              hS_eq ▸ Or.inr ⟨i, rfl⟩⟩
          · exact ⟨leviGraph_adj_inl_inr.mpr hp_prev,
              hS_eq ▸ Or.inr ⟨i', rfl⟩⟩
        have hfin : ((leviGraph P L).neighborSet (Sum.inl (p i)) ∩ S).Finite :=
          (HasPolygonOrder.finite_adj_leviGraph (P := P) (L := L) (s := 1) (t := 1)
            (Sum.inl (p i))).subset Set.inter_subset_left
        have hle := Set.ncard_le_ncard hpair hfin
        rwa [Set.ncard_pair (fun h ↦ hne_idx (hl (Sum.inr.inj h)))] at hle
      · let j : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩
        have hne_idx : i ≠ j := fun h ↦ by
          have hv := congrArg Fin.val h; simp only [j] at hv
          by_cases hi : i.val + 1 < n
          · rw [Nat.mod_eq_of_lt hi] at hv; omega
          · rw [show i.val = n - 1 by omega, Nat.sub_add_cancel (by omega : 1 ≤ n),
              Nat.mod_self] at hv; omega
        have hpair : ({Sum.inl (p i), Sum.inl (p j)} : Set (P ⊕ L)) ⊆
            (leviGraph P L).neighborSet (Sum.inr (l i)) ∩ S := by
          intro x hx; rcases hx with rfl | rfl
          · exact ⟨leviGraph_adj_inr_inl.mpr (hinc i).1,
              hS_eq ▸ Or.inl ⟨i, rfl⟩⟩
          · exact ⟨leviGraph_adj_inr_inl.mpr (hinc i).2,
              hS_eq ▸ Or.inl ⟨j, rfl⟩⟩
        have hfin : ((leviGraph P L).neighborSet (Sum.inr (l i)) ∩ S).Finite :=
          (HasPolygonOrder.finite_adj_leviGraph (P := P) (L := L) (s := 1) (t := 1)
            (Sum.inr (l i))).subset Set.inter_subset_left
        have hle := Set.ncard_le_ncard hpair hfin
        rwa [Set.ncard_pair (fun h ↦ hne_idx (hp (Sum.inl.inj h)))] at hle
    have hdeg_eq : ((leviGraph P L).neighborSet u).ncard = 2 := by
      rcases u with q | m
      · exact HasPolygonOrder.ncard_adj_leviGraph_inl (P := P) (L := L) (s := 1) (t := 1) q
      · exact HasPolygonOrder.ncard_adj_leviGraph_inr (P := P) (L := L) (s := 1) (t := 1) m
    have hle : ((leviGraph P L).neighborSet u).ncard ≤
        ((leviGraph P L).neighborSet u ∩ S).ncard := by
      rw [hdeg_eq]; exact hsub_two
    have heq := Set.eq_of_subset_of_ncard_le Set.inter_subset_left hle
      (HasPolygonOrder.finite_adj_leviGraph (P := P) (L := L) (s := 1) (t := 1) u)
    have hv_mem : v ∈ (leviGraph P L).neighborSet u ∩ S := heq.symm ▸ huv
    exact hv_mem.2
  have hwalk : ∀ {u w : P ⊕ L} (q : (leviGraph P L).Walk u w), u ∈ S → w ∈ S := by
    intro u w q
    induction q with
    | nil => exact fun hu ↦ hu
    | cons hadj _ ih => exact fun hu ↦ ih (hclosed _ _ hu hadj)
  have hSuniv : S = Set.univ := Set.eq_univ_of_forall fun w ↦
    let ⟨q⟩ := hW.connected_leviGraph (Sum.inl p₀) w
    hwalk q hp₀
  exact hSuniv ▸ hS

/-- In a weak generalised `n`-gon of order `(s, t)` with odd `n`, we have `s = t`. -/
lemma order_eq_of_odd_gonality {n s t : ℕ}
    [hW : IsWeakGeneralizedPolygon P L n] [HasPolygonOrder P L s t] (hodd : Odd n) :
    s = t := by
  classical
  have := weak_finite_points (P := P) (L := L) (n := n) (s := s) (t := t)
  have := weak_finite_lines (P := P) (L := L) (n := n) (s := s) (t := t)
  obtain ⟨p₀⟩ := hW.nonempty_points
  obtain ⟨v, hv_dist, hcase⟩ := weak_exists_opposite_of_point (P := P) (L := L) (n := n) p₀
  rcases hcase with ⟨heven, -⟩ | ⟨-, l₁, rfl⟩
  · exact False.elim (Nat.not_odd_iff_even.mpr heven hodd)
  obtain ⟨k, hk⟩ := hodd
  have hk1 : 1 ≤ k := by have := hW.three_le_gonality; omega
  have hdist_pt : ∀ q ∈ l₁, (leviGraph P L).dist (Sum.inl p₀) (Sum.inl q) = 2 * k := by
    intro q hql
    have hle := weak_dist_le_n (P := P) (L := L) (n := n) (Sum.inl p₀) (Sum.inl q)
    have htri := weak_dist_triangle (P := P) (L := L) (n := n) (Sum.inl p₀) (Sum.inl q) (Sum.inr l₁)
    have hadj : (leviGraph P L).dist (Sum.inl q) (Sum.inr l₁) ≤ 1 :=
      SimpleGraph.dist_le (.cons (leviGraph_adj_inl_inr.mpr hql) .nil)
    have hev : Even ((leviGraph P L).dist (Sum.inl p₀) (Sum.inl q)) :=
      even_dist_leviGraph_inl_inl (weak_edist_lt_top (n := n) _ _)
    obtain ⟨r, hr⟩ := hev; omega
  have hdist_ln : ∀ m : L, p₀ ∈ m →
      (leviGraph P L).dist (Sum.inr m) (Sum.inr l₁) = 2 * k := by
    intro m hpm
    have hle := weak_dist_le_n (P := P) (L := L) (n := n) (Sum.inr m) (Sum.inr l₁)
    have htri := weak_dist_triangle (P := P) (L := L) (n := n) (Sum.inl p₀) (Sum.inr m) (Sum.inr l₁)
    have hadj : (leviGraph P L).dist (Sum.inl p₀) (Sum.inr m) ≤ 1 :=
      SimpleGraph.dist_le (.cons (leviGraph_adj_inl_inr.mpr hpm) .nil)
    have hev : Even ((leviGraph P L).dist (Sum.inr m) (Sum.inr l₁)) :=
      even_dist_leviGraph_inr_inr (weak_edist_lt_top (n := n) _ _)
    obtain ⟨r, hr⟩ := hev; omega
  let R : L → P → Prop := fun m q ↦ (leviGraph P L).dist (Sum.inr m) (Sum.inl q) = 2 * k - 1
  have hm_uniq : ∀ m : L, p₀ ∈ m → ∃! q : P, q ∈ l₁ ∧ R m q := by
    intro m hpm
    obtain ⟨z, ⟨hadj, hz_dist⟩, hz_uniq⟩ := weak_existsUnique_adj_dist_sub_one (n := n)
      (u := Sum.inr m) (v := Sum.inr l₁) (by omega) (by omega) (hdist_ln m hpm)
    rcases z with q | l'
    · refine ⟨q, ⟨leviGraph_adj_inr_inl.mp hadj, hz_dist⟩, fun q' ⟨hq'l, hq'd⟩ ↦ ?_⟩
      exact Sum.inl.inj (hz_uniq (Sum.inl q') ⟨leviGraph_adj_inr_inl.mpr hq'l, hq'd⟩)
    · exact False.elim (not_leviGraph_adj_inr_inr hadj)
  have hq_uniq : ∀ q : P, q ∈ l₁ → ∃! m : L, p₀ ∈ m ∧ R m q := by
    intro q hql
    have hq_dist : (leviGraph P L).dist (Sum.inl q) (Sum.inl p₀) = 2 * k :=
      (SimpleGraph.dist_comm).trans (hdist_pt q hql)
    obtain ⟨z, ⟨hadj, hz_dist⟩, hz_uniq⟩ := weak_existsUnique_adj_dist_sub_one (n := n)
      (u := Sum.inl q) (v := Sum.inl p₀) (by omega) (by omega) hq_dist
    rcases z with p' | m
    · exact False.elim (not_leviGraph_adj_inl_inl hadj)
    · refine ⟨m, ⟨leviGraph_adj_inl_inr.mp hadj, (SimpleGraph.dist_comm).trans hz_dist⟩,
        fun m' ⟨hpm', hm'd⟩ ↦ ?_⟩
      exact Sum.inr.inj (hz_uniq (Sum.inr m')
        ⟨leviGraph_adj_inl_inr.mpr hpm', (SimpleGraph.dist_comm).trans hm'd⟩)
  let e : {m : L // p₀ ∈ m} ≃ {q : P // q ∈ l₁} :=
    { toFun := fun m ↦ ⟨(hm_uniq m.1 m.2).choose, (hm_uniq m.1 m.2).choose_spec.1.1⟩
      invFun := fun q ↦ ⟨(hq_uniq q.1 q.2).choose, (hq_uniq q.1 q.2).choose_spec.1.1⟩
      left_inv := fun m ↦ Subtype.ext <| by
        have h1 := (hm_uniq m.1 m.2).choose_spec.1
        have h2 := hq_uniq _ h1.1
        exact (h2.choose_spec.2 m.1 ⟨m.2, h1.2⟩).symm
      right_inv := fun q ↦ Subtype.ext <| by
        have h1 := (hq_uniq q.1 q.2).choose_spec.1
        have h2 := hm_uniq _ h1.1
        exact (h2.choose_spec.2 q.1 ⟨q.2, h1.2⟩).symm }
  have hcard : Nat.card {m : L // p₀ ∈ m} = Nat.card {q : P // q ∈ l₁} := Nat.card_congr e
  change lineCount L p₀ = pointCount P l₁ at hcard
  rw [IsPointRegular.lineCount_eq (L := L) (r := t + 1) p₀,
    IsLineRegular.pointCount_eq (P := P) (k := s + 1) l₁] at hcard
  omega

end WeakStructureHelpers

end Papers.arxiv_2511_07697
