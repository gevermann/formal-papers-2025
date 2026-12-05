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

public import Papers.arxiv_2511_07697.FeitHigmanOdd

/-!
# Subdivided Polygon Reduction for Weak Generalised Polygons of Order `(1, t)`

Reduction of a finite weak generalised `n`-gon `(P, L)` of order `(1, t)` with `1 < t` to a
thick generalised `(n / 2)`-gon of order `(t, t)` (`n` must be even `2 * m` with `2 ≤ m`, and
bipartitioning the collinearity graph on `P` yields `HalvedPoint`/`HalvedLine`) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2511_07697.even_gonality_of_order_one_lt`
- `Papers.arxiv_2511_07697.HalvedPoint`, `Papers.arxiv_2511_07697.HalvedLine`
- `Papers.arxiv_2511_07697.exists_halved_generalizedPolygon`

## Source correspondence

- `main.tex` (`arXiv:2511.07697v1`, Theorem 1, lines 139–149):
  weak `(1, t)` and `(s, 1)` subdivided cases.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_07697

open Configuration

section SubdividedPolygonReduction

/-- Half-distance on points from a fixed basepoint `p₀`, dividing the even Levi distance by `2`. -/
@[expose] noncomputable def halfDist (P L : Type*) [Membership P L] (p₀ p : P) : ℕ :=
  (leviGraph P L).dist (Sum.inl p₀) (Sum.inl p) / 2

/-- Even-half-distance points in the bipartite halving of a weak `(1, t)`-polygon. -/
@[expose] def HalvedPoint (P L : Type*) [Membership P L] (p₀ : P) : Type _ :=
  {p : P // Even (halfDist P L p₀ p)}

/-- Odd-half-distance points in the bipartite halving of a weak `(1, t)`-polygon. -/
@[expose] def HalvedLine (P L : Type*) [Membership P L] (p₀ : P) : Type _ :=
  {p : P // Odd (halfDist P L p₀ p)}

/-- Incidence on the halved polygon: collinearity in `(P, L)`. -/
instance instMembershipHalved (P L : Type*) [Membership P L] (p₀ : P) :
    Membership (HalvedPoint P L p₀) (HalvedLine P L p₀) where
  mem l p := p.1 ≠ l.1 ∧ ∃ m : L, p.1 ∈ m ∧ l.1 ∈ m

private def collinearGraph (P L : Type*) [Membership P L] : SimpleGraph P where
  Adj x y := x ≠ y ∧ ∃ m : L, x ∈ m ∧ y ∈ m
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, let ⟨m, hx, hy⟩ := h.2; ⟨m, hy, hx⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

variable {P L : Type*} [Membership P L]

private lemma mem_halved_iff {p₀ : P} {p : HalvedPoint P L p₀} {l : HalvedLine P L p₀} :
    p ∈ l ↔ p.1 ≠ l.1 ∧ ∃ m : L, p.1 ∈ m ∧ l.1 ∈ m := Iff.rfl

private lemma weak_line_pair_of_order_one {n t : ℕ}
    [hW : IsWeakGeneralizedPolygon P L n] [HasPolygonOrder P L 1 t] (l : L) :
    ∃ a b : P, a ≠ b ∧ ∀ q : P, q ∈ l ↔ q = a ∨ q = b := by
  have := weak_finite_points (P := P) (L := L) (n := n) (s := 1) (t := t)
  obtain ⟨a, b, ha, hb, hab⟩ := hW.two_le_pointsOn l
  have hfin := HasPolygonOrder.finite_pointsOn_set (P := P) (L := L) (s := 1) (t := t) l
  have hsub : ({a, b} : Set P) ⊆ {q : P | q ∈ l} := fun q hq ↦ by
    rcases hq with rfl | rfl <;> assumption
  have hcard : ({q : P | q ∈ l}).ncard = 2 :=
    HasPolygonOrder.ncard_pointsOn (P := P) (L := L) (s := 1) (t := t) l
  have heq : {q : P | q ∈ l} = {a, b} :=
    (Set.eq_of_subset_of_ncard_le hsub (by rw [hcard, Set.ncard_pair hab]) hfin).symm
  refine ⟨a, b, hab, fun q ↦ ?_⟩
  simpa using Set.ext_iff.mp heq q

/-- Every finite weak generalised `n`-gon of order `(1, t)` with `1 < t` has even gonality. -/
theorem even_gonality_of_order_one_lt {n t : ℕ}
    [hW : IsWeakGeneralizedPolygon P L n] [HasPolygonOrder P L 1 t] (ht : 1 < t) :
    Even n := by
  classical
  have := weak_finite_points (P := P) (L := L) (n := n) (s := 1) (t := t)
  have := weak_finite_lines (P := P) (L := L) (n := n) (s := 1) (t := t)
  by_contra hnot
  have hodd : Odd n := Nat.not_even_iff_odd.mp hnot
  obtain ⟨k, hk⟩ := hodd
  have h3 := hW.three_le_gonality
  have hk1 : 1 ≤ k := by omega
  obtain ⟨p₀⟩ := hW.nonempty_points
  obtain ⟨v, hv_dist, hcase⟩ := weak_exists_opposite_of_point (P := P) (L := L) (n := n) p₀
  rcases hcase with ⟨heven, -⟩ | ⟨-, l₁, rfl⟩
  · exact hnot heven
  obtain ⟨a, b, hab, hl₁⟩ := weak_line_pair_of_order_one (P := P) (L := L) (n := n) (t := t) l₁
  have ha_l₁ : a ∈ l₁ := (hl₁ a).mpr (Or.inl rfl)
  have hb_l₁ : b ∈ l₁ := (hl₁ b).mpr (Or.inr rfl)
  have hdist_pt : ∀ q ∈ l₁, (leviGraph P L).dist (Sum.inl p₀) (Sum.inl q) = 2 * k := by
    intro q hql
    have hle := weak_dist_le_n (P := P) (L := L) (n := n) (Sum.inl p₀) (Sum.inl q)
    have htri := weak_dist_triangle (P := P) (L := L) (n := n) (Sum.inl p₀) (Sum.inl q) (Sum.inr l₁)
    have hadj : (leviGraph P L).dist (Sum.inl q) (Sum.inr l₁) ≤ 1 :=
      SimpleGraph.dist_le (.cons (leviGraph_adj_inl_inr.mpr hql) .nil)
    have hev : Even ((leviGraph P L).dist (Sum.inl p₀) (Sum.inl q)) :=
      even_dist_leviGraph_inl_inl (weak_edist_lt_top (n := n) _ _)
    obtain ⟨r, hr⟩ := hev; omega
  have hda : (leviGraph P L).dist (Sum.inl p₀) (Sum.inl a) = 2 * k := hdist_pt a ha_l₁
  have hdb : (leviGraph P L).dist (Sum.inl p₀) (Sum.inl b) = 2 * k := hdist_pt b hb_l₁
  obtain ⟨za, ⟨hza_adj, hza_dist⟩, _⟩ := weak_existsUnique_adj_dist_sub_one (n := n)
    (u := Sum.inl a) (v := Sum.inl p₀) (by omega) (by omega)
    (SimpleGraph.dist_comm.trans hda)
  obtain ⟨zb, ⟨hzb_adj, hzb_dist⟩, _⟩ := weak_existsUnique_adj_dist_sub_one (n := n)
    (u := Sum.inl b) (v := Sum.inl p₀) (by omega) (by omega)
    (SimpleGraph.dist_comm.trans hdb)
  rcases za with _ | la; · exact False.elim (not_leviGraph_adj_inl_inl hza_adj)
  rcases zb with _ | lb; · exact False.elim (not_leviGraph_adj_inl_inl hzb_adj)
  have hdeg_p₀ : {l : L | p₀ ∈ l}.ncard = t + 1 :=
    HasPolygonOrder.ncard_linesThrough (P := P) (L := L) (s := 1) (t := t) p₀
  have hdiff_nonempty : ({l : L | p₀ ∈ l} \ {la, lb}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    have hle := Set.ncard_le_ncard hemp (Set.toFinite {la, lb})
    have hpair : ({la, lb} : Set L).ncard ≤ 2 :=
      (Set.ncard_insert_le la {lb}).trans (by rw [Set.ncard_singleton])
    rw [hdeg_p₀] at hle; omega
  obtain ⟨lw, hlw_mem, hlw_not⟩ := hdiff_nonempty
  have hlw_p₀ : p₀ ∈ lw := hlw_mem
  have hlw_ne_la : lw ≠ la := fun h ↦ hlw_not (h ▸ Or.inl rfl)
  have hlw_ne_lb : lw ≠ lb := fun h ↦ hlw_not (h ▸ Or.inr rfl)
  have hdist_lw_l₁ : (leviGraph P L).dist (Sum.inr lw) (Sum.inr l₁) ≤ 2 * k := by
    have hle := weak_dist_le_n (P := P) (L := L) (n := n) (Sum.inr lw) (Sum.inr l₁)
    have hev : Even ((leviGraph P L).dist (Sum.inr lw) (Sum.inr l₁)) :=
      even_dist_leviGraph_inr_inr (weak_edist_lt_top (n := n) _ _)
    obtain ⟨r, hr⟩ := hev; omega
  obtain ⟨r, hr_path, hr_len⟩ :=
    hW.connected_leviGraph.exists_path_of_dist (Sum.inr lw) (Sum.inr l₁)
  cases r with
  | nil =>
    have := hdist_pt p₀ hlw_p₀
    simp only [SimpleGraph.dist_self] at this; omega
  | @cons _ x _ hlw_x q =>
    rcases x with w | l'
    · have hw_lw : w ∈ lw := leviGraph_adj_inr_inl.mp hlw_x
      have hq_path : q.IsPath := ((SimpleGraph.Walk.cons_isPath_iff hlw_x q).mp hr_path).1
      have hq_len : q.length ≤ 2 * k - 1 := by
        simp only [SimpleGraph.Walk.length_cons] at hr_len; omega
      rcases hq_rev : q.reverse with _ | @⟨_, y, _, h_l₁_y, q'⟩
      rcases y with z | l''
      · have hz_l₁ : z ∈ l₁ := leviGraph_adj_inr_inl.mp h_l₁_y
        have hq'_path := ((SimpleGraph.Walk.cons_isPath_iff h_l₁_y q').mp
          (hq_rev ▸ hq_path.reverse)).1
        have hq'_len : q'.reverse.length ≤ 2 * k - 2 := by
          have hc := congrArg SimpleGraph.Walk.length hq_rev
          rw [SimpleGraph.Walk.length_reverse] at hc
          simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_reverse] at hc ⊢
          omega
        let s_p0_z : (leviGraph P L).Walk (Sum.inl p₀) (Sum.inl z) :=
          SimpleGraph.Walk.cons (leviGraph_adj_inl_inr.mpr hlw_p₀)
            (SimpleGraph.Walk.cons (leviGraph_adj_inr_inl.mpr hw_lw) q'.reverse)
        have hs_len : s_p0_z.length ≤ 2 * k := by
          simp only [s_p0_z, SimpleGraph.Walk.length_cons]; omega
        have hdist_p₀_z : (leviGraph P L).dist (Sum.inl p₀) (Sum.inl z) = 2 * k :=
          hdist_pt z hz_l₁
        have hs_eq_len : s_p0_z.length = 2 * k := by
          have := SimpleGraph.dist_le s_p0_z; omega
        have hq'_eq_len : q'.reverse.length = 2 * k - 2 := by
          simp only [s_p0_z, SimpleGraph.Walk.length_cons] at hs_eq_len; omega
        have hs_path : s_p0_z.IsPath := by
          refine (SimpleGraph.Walk.cons_isPath_iff _ _).mpr ⟨?_, ?_⟩
          · refine (SimpleGraph.Walk.cons_isPath_iff _ _).mpr ⟨hq'_path.reverse, ?_⟩
            intro hmem
            have hle := SimpleGraph.dist_le (q'.reverse.dropUntil (Sum.inr lw) hmem)
            have hdrop := q'.reverse.length_dropUntil_le_length hmem
            have htri := weak_dist_triangle (P := P) (L := L) (n := n)
              (Sum.inl p₀) (Sum.inr lw) (Sum.inl z)
            have h1 : (leviGraph P L).dist (Sum.inl p₀) (Sum.inr lw) ≤ 1 :=
              SimpleGraph.dist_le (.cons (leviGraph_adj_inl_inr.mpr hlw_p₀) .nil)
            omega
          · intro hmem
            simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hmem
            rcases hmem with hmem | hmem
            · cases hmem
            · have hdrop := q'.reverse.length_dropUntil_le_length hmem
              have hle := SimpleGraph.dist_le (q'.reverse.dropUntil (Sum.inl p₀) hmem)
              omega
        have hpen_z : (leviGraph P L).dist (Sum.inl z) (Sum.inr lw) = 2 * k - 1 := by
          have hlen_rem : (SimpleGraph.Walk.cons (leviGraph_adj_inr_inl.mpr hw_lw)
              q'.reverse).length = 2 * k - 1 := by
            simp only [SimpleGraph.Walk.length_cons, hq'_eq_len]; omega
          have hrem_path := ((SimpleGraph.Walk.cons_isPath_iff _ _).mp hs_path).1
          rw [SimpleGraph.dist_comm]
          exact (weak_path_length_eq_dist (n := n) hrem_path (by omega)).symm.trans hlen_rem
        rcases (hl₁ z).mp hz_l₁ with hza | hzb
        · obtain ⟨_, -, huniq⟩ := weak_existsUnique_adj_dist_sub_one (n := n)
            (u := Sum.inl a) (v := Sum.inl p₀) (by omega) (by omega)
            (SimpleGraph.dist_comm.trans hda)
          have h1 := huniq (Sum.inr la) ⟨hza_adj, hza_dist⟩
          have h2 := huniq (Sum.inr lw) ⟨leviGraph_adj_inl_inr.mpr hlw_p₀, hza ▸ hpen_z⟩
          exact hlw_ne_la (Sum.inr.inj (h2.trans h1.symm))
        · obtain ⟨_, -, huniq⟩ := weak_existsUnique_adj_dist_sub_one (n := n)
            (u := Sum.inl b) (v := Sum.inl p₀) (by omega) (by omega)
            (SimpleGraph.dist_comm.trans hdb)
          have h1 := huniq (Sum.inr lb) ⟨hzb_adj, hzb_dist⟩
          have h2 := huniq (Sum.inr lw) ⟨leviGraph_adj_inl_inr.mpr hlw_p₀, hzb ▸ hpen_z⟩
          exact hlw_ne_lb (Sum.inr.inj (h2.trans h1.symm))
      · exact False.elim (not_leviGraph_adj_inr_inr h_l₁_y)
    · exact False.elim (not_leviGraph_adj_inr_inr hlw_x)

private lemma halfDist_parity_flip_of_adj {m t : ℕ}
    [hW : IsWeakGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L 1 t]
    (p₀ : P) {a b : P} (hadj : (collinearGraph P L).Adj a b) :
    (Even (halfDist P L p₀ a) ∧ Odd (halfDist P L p₀ b)) ∨
      (Odd (halfDist P L p₀ a) ∧ Even (halfDist P L p₀ b)) := by
  have hm2 : 2 ≤ m := hW.two_le_of_even
  obtain ⟨l, hal, hbl⟩ := hadj.2
  obtain ⟨d, hd1, hdm, hed⟩ := exists_edist_point_line_odd (m := m) p₀ l
  obtain ⟨w, ⟨hwl, hwd, hw_other⟩, _⟩ := existsUnique_point_edist_even_of_line hd1 hdm hed
  have hconn := hW.connected_leviGraph
  have hdw : (leviGraph P L).dist (Sum.inl p₀) (Sum.inl w) = 2 * d - 2 := by
    rw [← (hconn _ _).coe_dist_eq_edist] at hwd; exact Nat.cast_injective hwd
  rcases eq_or_ne a w with rfl | haw
  · have hbw : b ≠ a := hadj.1.symm
    have hdb : (leviGraph P L).dist (Sum.inl p₀) (Sum.inl b) = 2 * d := by
      have h := hw_other b hbl hbw
      rw [← (hconn _ _).coe_dist_eq_edist] at h; exact Nat.cast_injective h
    have hhalf_a : halfDist P L p₀ a = d - 1 := by rw [halfDist, hdw]; omega
    have hhalf_b : halfDist P L p₀ b = d := by rw [halfDist, hdb]; omega
    rcases Nat.even_or_odd d with ⟨k, hk⟩ | ⟨k, hk⟩
    · right; exact ⟨⟨k - 1, by rw [hhalf_a]; omega⟩, ⟨k, by rw [hhalf_b]; omega⟩⟩
    · left; exact ⟨⟨k, by rw [hhalf_a]; omega⟩, ⟨k, by rw [hhalf_b]; omega⟩⟩
  · have hda : (leviGraph P L).dist (Sum.inl p₀) (Sum.inl a) = 2 * d := by
      have h := hw_other a hal haw
      rw [← (hconn _ _).coe_dist_eq_edist] at h; exact Nat.cast_injective h
    obtain ⟨u, v, -, hl_pair⟩ :=
      weak_line_pair_of_order_one (P := P) (L := L) (n := 2 * m) (t := t) l
    have hbw : b = w := by
      rcases (hl_pair a).mp hal with rfl | rfl <;>
        rcases (hl_pair w).mp hwl with rfl | rfl <;>
        rcases (hl_pair b).mp hbl with rfl | rfl <;>
        first | exact False.elim (haw rfl) | exact False.elim (hadj.1 rfl) | rfl
    subst hbw
    have hhalf_a : halfDist P L p₀ a = d := by rw [halfDist, hda]; omega
    have hhalf_b : halfDist P L p₀ b = d - 1 := by rw [halfDist, hdw]; omega
    rcases Nat.even_or_odd d with ⟨k, hk⟩ | ⟨k, hk⟩
    · left; exact ⟨⟨k, by rw [hhalf_a]; omega⟩, ⟨k - 1, by rw [hhalf_b]; omega⟩⟩
    · right; exact ⟨⟨k, by rw [hhalf_a]; omega⟩, ⟨k, by rw [hhalf_b]; omega⟩⟩

private noncomputable def halvedIsoCollinear {m t : ℕ}
    [hW : IsWeakGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L 1 t] (p₀ : P) :
    leviGraph (HalvedPoint P L p₀) (HalvedLine P L p₀) ≃g collinearGraph P L where
  toFun
    | Sum.inl p => p.1
    | Sum.inr l => l.1
  invFun p := if hp : Even (halfDist P L p₀ p) then Sum.inl ⟨p, hp⟩
    else Sum.inr ⟨p, Nat.not_even_iff_odd.mp hp⟩
  left_inv u := by
    rcases u with p | l
    · simp only [p.2, ↓reduceDIte]; rfl
    · simp only [Nat.not_even_iff_odd.mpr l.2, ↓reduceDIte]; rfl
  right_inv p := by by_cases hp : Even (halfDist P L p₀ p) <;> simp [hp]
  map_rel_iff' {u v} := by
    rcases u with p | l <;> rcases v with q | m'
    · simp only [not_leviGraph_adj_inl_inl, iff_false]
      dsimp; intro hadj
      rcases halfDist_parity_flip_of_adj (m := m) (t := t) p₀ hadj with ⟨_, hodd⟩ | ⟨hodd, _⟩
      · exact Nat.not_even_iff_odd.mpr hodd q.2
      · exact Nat.not_even_iff_odd.mpr hodd p.2
    · simp only [leviGraph_adj_inl_inr, mem_halved_iff]; rfl
    · simp only [leviGraph_adj_inr_inl, mem_halved_iff]
      dsimp; constructor
      · rintro ⟨hne, ln, hq, hl⟩; exact ⟨Ne.symm hne, ln, hl, hq⟩
      · rintro ⟨hne, ln, hl, hq⟩; exact ⟨Ne.symm hne, ln, hq, hl⟩
    · simp only [not_leviGraph_adj_inr_inr, iff_false]
      dsimp; intro hadj
      rcases halfDist_parity_flip_of_adj (m := m) (t := t) p₀ hadj with ⟨hev, _⟩ | ⟨_, hev⟩
      · exact Nat.not_even_iff_odd.mpr l.2 hev
      · exact Nat.not_even_iff_odd.mpr m'.2 hev

private lemma walk_levi_to_collinear {n : ℕ} [hW : IsWeakGeneralizedPolygon P L n] :
    ∀ {k : ℕ} {a b : P} (w : (leviGraph P L).Walk (Sum.inl a) (Sum.inl b)),
      w.length = 2 * k →
      ∃ c : (collinearGraph P L).Walk a b, c.length ≤ k
  | 0, a, b, w, hlen => by
    have hab : Sum.inl a = Sum.inl b := w.eq_of_length_eq_zero (by omega)
    cases Sum.inl.inj hab
    exact ⟨.nil, by simp⟩
  | k + 1, a, b, w, hlen => by
    cases w with
    | nil => simp at hlen
    | @cons _ u _ hau w₁ =>
      rcases u with p' | l
      · exact False.elim (not_leviGraph_adj_inl_inl hau)
      · cases w₁ with
        | @cons _ v _ hlv w₂ =>
          rcases v with x | l'
          · have hx_len : w₂.length = 2 * k := by
              simp only [SimpleGraph.Walk.length_cons] at hlen; omega
            obtain ⟨c, hc_len⟩ := walk_levi_to_collinear (n := n) w₂ hx_len
            by_cases hax : a = x
            · subst hax; exact ⟨c, by omega⟩
            · have hadj : (collinearGraph P L).Adj a x :=
                ⟨hax, l, leviGraph_adj_inl_inr.mp hau, leviGraph_adj_inr_inl.mp hlv⟩
              exact ⟨.cons hadj c, by simp; omega⟩
          · exact False.elim (not_leviGraph_adj_inr_inr hlv)

private lemma walk_collinear_to_levi :
    ∀ {a b : P} (c : (collinearGraph P L).Walk a b),
      ∃ w : (leviGraph P L).Walk (Sum.inl a) (Sum.inl b), w.length = 2 * c.length
  | _, _, .nil => ⟨.nil, rfl⟩
  | a, _, @SimpleGraph.Walk.cons _ _ _ x b hax c' => by
    obtain ⟨l, hal, hxl⟩ := hax.2
    obtain ⟨w', hw'_len⟩ := walk_collinear_to_levi c'
    refine ⟨SimpleGraph.Walk.cons (leviGraph_adj_inl_inr.mpr hal)
        (SimpleGraph.Walk.cons (leviGraph_adj_inr_inl.mpr hxl) w'), ?_⟩
    simp [hw'_len]; ring

private lemma path_collinear_to_levi {n t : ℕ}
    [hW : IsWeakGeneralizedPolygon P L n] [HasPolygonOrder P L 1 t] :
    ∀ {u v : P} (p : (collinearGraph P L).Walk u v), p.IsPath →
      ∃ w : (leviGraph P L).Walk (Sum.inl u) (Sum.inl v),
        w.IsPath ∧ w.length = 2 * p.length ∧
        (∀ q : P, Sum.inl q ∈ w.support → q ∈ p.support) ∧
        (∀ l : L, Sum.inr l ∈ w.support →
          ∃ i : ℕ, i < p.length ∧ p.getVert i ≠ p.getVert (i + 1) ∧
            p.getVert i ∈ l ∧ p.getVert (i + 1) ∈ l)
  | u, _, .nil, _ =>
    ⟨.nil, .nil, rfl,
      fun q hq ↦ by simpa using hq,
      fun l hl ↦ by simp at hl⟩
  | x, _, @SimpleGraph.Walk.cons _ _ _ y z hxy p', hp => by
    have hp' : p'.IsPath := hp.of_cons
    have hx_not : x ∉ p'.support := (List.nodup_cons.mp hp.support_nodup).1
    obtain ⟨w', hw'_path, hw'_len, hw'_pt, hw'_ln⟩ :=
      path_collinear_to_levi (n := n) (t := t) p' hp'
    obtain ⟨l, hxl, hyl⟩ := hxy.2
    have hl_not : Sum.inr l ∉ w'.support := by
      intro hmem
      obtain ⟨i, hi, hne, h1, h2⟩ := hw'_ln l hmem
      obtain ⟨u', v', -, hl_pair⟩ :=
        weak_line_pair_of_order_one (P := P) (L := L) (n := n) (t := t) l
      have ha_mem : p'.getVert i ∈ p'.support := SimpleGraph.Walk.getVert_mem_support p' i
      have hb_mem : p'.getVert (i + 1) ∈ p'.support :=
        SimpleGraph.Walk.getVert_mem_support p' (i + 1)
      have hna : p'.getVert i ≠ x := fun h ↦ hx_not (h ▸ ha_mem)
      have hnb : p'.getVert (i + 1) ≠ x := fun h ↦ hx_not (h ▸ hb_mem)
      rcases (hl_pair x).mp hxl with rfl | rfl <;>
        rcases (hl_pair y).mp hyl with rfl | rfl <;>
        rcases (hl_pair (p'.getVert i)).mp h1 with h1' | h1' <;>
        rcases (hl_pair (p'.getVert (i + 1))).mp h2 with h2' | h2'
      all_goals first
        | exact hxy.1 rfl
        | exact hne (h1'.trans h2'.symm)
        | exact hna h1'
        | exact hnb h2'
    have hcons1 := (SimpleGraph.Walk.cons_isPath_iff (leviGraph_adj_inr_inl.mpr hyl) w').mpr
      ⟨hw'_path, hl_not⟩
    have hx_not_w' :
        Sum.inl x ∉ (SimpleGraph.Walk.cons (leviGraph_adj_inr_inl.mpr hyl) w').support := by
      intro hmem
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hmem
      rcases hmem with hmem | hmem
      · cases hmem
      · exact hx_not (hw'_pt x hmem)
    refine ⟨SimpleGraph.Walk.cons (leviGraph_adj_inl_inr.mpr hxl)
        (SimpleGraph.Walk.cons (leviGraph_adj_inr_inl.mpr hyl) w'),
      (SimpleGraph.Walk.cons_isPath_iff _ _).mpr ⟨hcons1, hx_not_w'⟩,
      by simp [hw'_len]; ring, ?_, ?_⟩
    · intro q hq
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hq
      rcases hq with hq | hq | hq
      · cases Sum.inl.inj hq; exact SimpleGraph.Walk.start_mem_support _
      · cases hq
      · exact List.mem_cons_of_mem x (hw'_pt q hq)
    · intro l' hl'
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hl'
      rcases hl' with hl' | hl' | hl'
      · cases hl'
      · cases Sum.inr.inj hl'
        refine ⟨0, by simp, ?_, ?_, ?_⟩
        · simpa [SimpleGraph.Walk.getVert_cons] using hxy.1
        · simpa [SimpleGraph.Walk.getVert_cons] using hxl
        · simpa [SimpleGraph.Walk.getVert_cons] using hyl
      · obtain ⟨i, hi, hne, h1, h2⟩ := hw'_ln l' hl'
        exact ⟨i + 1, by simp [hi], by simpa [SimpleGraph.Walk.getVert_cons] using hne,
          by simpa [SimpleGraph.Walk.getVert_cons] using h1,
          by simpa [SimpleGraph.Walk.getVert_cons] using h2⟩

private lemma cycle_collinear_to_levi {n t : ℕ}
    [hW : IsWeakGeneralizedPolygon P L n] [HasPolygonOrder P L 1 t]
    {a : P} {c : (collinearGraph P L).Walk a a} (hc : c.IsCycle) :
    ∃ w : (leviGraph P L).Walk (Sum.inl a) (Sum.inl a),
      w.IsCycle ∧ w.length = 2 * c.length := by
  classical
  have h3 := hc.three_le_length
  rcases hwalk : c with _ | @⟨_, b, _, hab, p⟩
  · simp [hwalk] at h3
  have hc' : (SimpleGraph.Walk.cons hab p).IsCycle := hwalk ▸ hc
  have hp_len : 2 ≤ p.length := by
    have := congrArg SimpleGraph.Walk.length hwalk
    simp only [SimpleGraph.Walk.length_cons] at this; omega
  have hp_path : p.IsPath := by
    refine SimpleGraph.Walk.IsPath.mk' ?_
    simpa [SimpleGraph.Walk.support_cons] using hc'.support_nodup
  obtain ⟨w_ba, hw_ba_path, hw_ba_len, hw_ba_pt, hw_ba_ln⟩ :=
    path_collinear_to_levi (n := n) (t := t) p hp_path
  obtain ⟨l, hal, hbl⟩ := hab.2
  have hnot_l : Sum.inr l ∉ w_ba.support := by
    intro hmem
    obtain ⟨i, hi, hne, h1, h2⟩ := hw_ba_ln l hmem
    obtain ⟨u, v, -, hl_pair⟩ :=
      weak_line_pair_of_order_one (P := P) (L := L) (n := n) (t := t) l
    have hinj := fun {i₁ i₂ : ℕ} (hi₁ : i₁ ≤ p.length) (hi₂ : i₂ ≤ p.length)
        (heq : p.getVert i₁ = p.getVert i₂) ↦ hp_path.getVert_injOn hi₁ hi₂ heq
    have h0 : p.getVert 0 = b := SimpleGraph.Walk.getVert_zero p
    have hL : p.getVert p.length = a := SimpleGraph.Walk.getVert_length p
    rcases (hl_pair a).mp hal with rfl | rfl <;>
      rcases (hl_pair b).mp hbl with rfl | rfl <;>
      rcases (hl_pair (p.getVert i)).mp h1 with h1' | h1' <;>
      rcases (hl_pair (p.getVert (i + 1))).mp h2 with h2' | h2'
    all_goals first
      | exact hab.1 rfl
      | exact hne (h1'.trans h2'.symm)
      | (have hi0 := hinj hi.le (Nat.zero_le _) (h1'.trans h0.symm)
         have hi1 := hinj (by omega) le_rfl (h2'.trans hL.symm)
         omega)
      | (have hi0 := hinj (by omega) (Nat.zero_le _) (h2'.trans h0.symm)
         have hi1 := hinj hi.le le_rfl (h1'.trans hL.symm)
         omega)
  let w₂ : (leviGraph P L).Walk (Sum.inl a) (Sum.inl b) :=
    SimpleGraph.Walk.cons (leviGraph_adj_inl_inr.mpr hal)
      (SimpleGraph.Walk.cons (leviGraph_adj_inr_inl.mpr hbl) .nil)
  have hw₂_path : w₂.IsPath := by
    refine (SimpleGraph.Walk.cons_isPath_iff _ _).mpr
      ⟨(SimpleGraph.Walk.cons_isPath_iff _ _).mpr ⟨.nil, by simp⟩, ?_⟩
    simp [hab.1]
  have hdisj : w₂.support.tail.Disjoint w_ba.support.tail := by
    rw [List.disjoint_left]
    intro z hz₁ hz₂
    simp only [w₂, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
      List.mem_cons, List.not_mem_nil, or_false] at hz₁
    rcases hz₁ with rfl | rfl
    · exact hnot_l (List.mem_of_mem_tail hz₂)
    · exact (List.nodup_cons.mp (w_ba.cons_tail_support ▸ hw_ba_path.support_nodup)).1 hz₂
  let w : (leviGraph P L).Walk (Sum.inl a) (Sum.inl a) := w₂.append w_ba
  have hw_cyc : w.IsCycle :=
    hw₂_path.isCycle_append hw_ba_path hdisj (by simp [w₂, hw_ba_len])
  refine ⟨w, hw_cyc, ?_⟩
  have hc_len : c.length = 1 + p.length := by
    have := congrArg SimpleGraph.Walk.length hwalk
    simp only [SimpleGraph.Walk.length_cons] at this; omega
  simp only [w, w₂, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
    SimpleGraph.Walk.length_nil, hw_ba_len]
  omega

/-- Every finite weak generalised `(2 * m)`-gon of order `(1, t)` with `1 < t` reduces to a thick
generalised `m`-gon `(HalvedPoint, HalvedLine)` of order `(t, t)` (`3 ≤ m` when `4 < 2 * m`). -/
theorem exists_halved_generalizedPolygon {m t : ℕ}
    [hW : IsWeakGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L 1 t]
    (ht : 1 < t) (hm3 : 3 ≤ m) (p₀ : P) :
    Configuration.IsGeneralizedPolygon (HalvedPoint P L p₀) (HalvedLine P L p₀) m ∧
      Configuration.HasPolygonOrder (HalvedPoint P L p₀) (HalvedLine P L p₀) t t := by
  classical
  have := weak_finite_points (P := P) (L := L) (n := 2 * m) (s := 1) (t := t)
  have := weak_finite_lines (P := P) (L := L) (n := 2 * m) (s := 1) (t := t)
  have hiso := halvedIsoCollinear (P := P) (L := L) (m := m) (t := t) p₀
  have hconn_col : (collinearGraph P L).Connected :=
    { preconnected := fun x y ↦ by
        obtain ⟨w⟩ := hW.connected_leviGraph (Sum.inl x) (Sum.inl y)
        obtain ⟨k, hk⟩ := even_length_walk_leviGraph_inl_inl w
        obtain ⟨c, -⟩ := walk_levi_to_collinear (n := 2 * m) w (show w.length = 2 * k by omega)
        exact ⟨c⟩
      nonempty := ⟨p₀⟩ }
  have hconn_halved : (leviGraph (HalvedPoint P L p₀) (HalvedLine P L p₀)).Connected :=
    hiso.connected_iff.mpr hconn_col
  have hdiam_col : (collinearGraph P L).ediam = m := by
    refine le_antisymm ?_ ?_
    · refine SimpleGraph.ediam_le_of_edist_le fun x y ↦ ?_
      have hed : (leviGraph P L).edist (Sum.inl x) (Sum.inl y) ≤ (2 * m : ℕ) :=
        SimpleGraph.edist_le_ediam.trans hW.ediam_leviGraph.le
      have hdist_le : (leviGraph P L).dist (Sum.inl x) (Sum.inl y) ≤ 2 * m := by
        rw [← (hW.connected_leviGraph _ _).coe_dist_eq_edist] at hed
        exact Nat.cast_le.mp hed
      obtain ⟨w, hw_len⟩ :=
        hW.connected_leviGraph.exists_walk_length_eq_dist (Sum.inl x) (Sum.inl y)
      obtain ⟨k, hk⟩ := even_length_walk_leviGraph_inl_inl w
      obtain ⟨c, hc_le⟩ :=
        walk_levi_to_collinear (n := 2 * m) w (show w.length = 2 * k by omega)
      exact c.edist_le.trans (Nat.cast_le.mpr (by omega))
    · obtain ⟨v, hv_dist, hcase⟩ := weak_exists_opposite_of_point (P := P) (L := L) (n := 2 * m) p₀
      rcases hcase with ⟨-, p₁, rfl⟩ | ⟨hodd, -⟩
      · have hed_le : (m : ℕ∞) ≤ (collinearGraph P L).edist p₀ p₁ := by
          rw [← (hconn_col p₀ p₁).coe_dist_eq_edist]
          refine Nat.cast_le.mpr ?_
          obtain ⟨c, hc_len⟩ := hconn_col.exists_walk_length_eq_dist p₀ p₁
          obtain ⟨w, hw_len⟩ := walk_collinear_to_levi (P := P) (L := L) c
          have := SimpleGraph.dist_le w
          omega
        exact hed_le.trans SimpleGraph.edist_le_ediam
      · exact False.elim (Nat.not_odd_iff_even.mpr ⟨m, by omega⟩ hodd)
  have hdiam_halved : (leviGraph (HalvedPoint P L p₀) (HalvedLine P L p₀)).ediam = m := by
    have h1 := SimpleGraph.ediam_le_of_edist_le fun u v ↦
      (hiso.edist_eq u v).symm.trans_le SimpleGraph.edist_le_ediam
    have h2 := SimpleGraph.ediam_le_of_edist_le fun u v ↦
      (hiso.symm.edist_eq u v).symm.trans_le SimpleGraph.edist_le_ediam
    exact (le_antisymm h1 h2).trans hdiam_col
  have hgirth_col : (collinearGraph P L).egirth = (2 * m : ℕ) := by
    refine le_antisymm ?_ (SimpleGraph.le_egirth.mpr fun a c hc ↦ ?_)
    · obtain ⟨S, hS, -, -⟩ := hW.exists_polygon_containing (Sum.inl p₀) (Sum.inl p₀)
      obtain ⟨hk, p, l, hp, hl, hinc, -⟩ := (isOrdinaryPolygonSubgeometry_def (2 * m) S).mp hS
      have hm_pos : 0 < 2 * m := by omega
      have hcol : ∀ i : Fin (2 * m), (collinearGraph P L).Adj (p i)
          (p ⟨(i.val + 1) % (2 * m), Nat.mod_lt _ hm_pos⟩) := fun i ↦
        ⟨hp.ne (fun h ↦ by
          have hv := congrArg Fin.val h; simp only at hv
          by_cases hi : i.val + 1 < 2 * m
          · rw [Nat.mod_eq_of_lt hi] at hv; omega
          · rw [show i.val = 2 * m - 1 by omega, Nat.sub_add_cancel hm_pos, Nat.mod_self] at hv
            omega),
         l i, (hinc i).1, (hinc i).2⟩
      have hpath : ∀ r : ℕ, (hr : r < 2 * m) →
          ∃ q : (collinearGraph P L).Walk (p ⟨0, hm_pos⟩) (p ⟨r, hr⟩),
            q.IsPath ∧ q.length = r ∧
            ∀ z, z ∈ q.support ↔ ∃ i : ℕ, ∃ hi : i ≤ r, z = p ⟨i, hi.trans_lt hr⟩ := by
        intro r
        induction r with
        | zero =>
          intro hr
          refine ⟨.nil, .nil, rfl, fun z ↦ ?_⟩
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton]
          constructor
          · intro hz; exact ⟨0, le_rfl, hz⟩
          · rintro ⟨i, hi, rfl⟩; exact congrArg p (Fin.ext (by simp only; omega))
        | succ r ih =>
          intro hr
          obtain ⟨q, hq_path, hq_len, hq_sup⟩ := ih (by omega)
          have hadj : (collinearGraph P L).Adj (p ⟨r, by omega⟩) (p ⟨r + 1, hr⟩) := by
            simpa [Nat.mod_eq_of_lt hr] using hcol ⟨r, by omega⟩
          have hnot : p ⟨r + 1, hr⟩ ∉ q.support := by
            intro hmem
            obtain ⟨i, hi, heq⟩ := (hq_sup _).mp hmem
            have hfi := congrArg Fin.val (hp heq)
            simp only at hfi; omega
          refine ⟨q.concat hadj, hq_path.concat hnot hadj, by simp [hq_len], fun z ↦ ?_⟩
          simp only [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton, hq_sup]
          constructor
          · rintro (⟨i, hi, rfl⟩ | rfl)
            · exact ⟨i, by omega, rfl⟩
            · exact ⟨r + 1, le_rfl, rfl⟩
          · rintro ⟨i, hi, rfl⟩
            rcases eq_or_lt_of_le hi with rfl | hlt
            · exact Or.inr rfl
            · exact Or.inl ⟨i, by omega, rfl⟩
      obtain ⟨q, hq_path, hq_len, -⟩ := hpath (2 * m - 1) (by omega)
      have hclose : (collinearGraph P L).Adj (p ⟨2 * m - 1, by omega⟩) (p ⟨0, hm_pos⟩) := by
        have h := hcol ⟨2 * m - 1, by omega⟩
        simpa [Nat.sub_add_cancel hm_pos, Nat.mod_self] using h
      let c₀ : (collinearGraph P L).Walk (p ⟨0, hm_pos⟩) (p ⟨0, hm_pos⟩) := q.concat hclose
      have hc₀_cyc : c₀.IsCycle :=
        SimpleGraph.Walk.isCycle_iff_isPath_dropLast_and_le_length.mpr
          ⟨by simpa [c₀] using hq_path, by simp [c₀, hq_len]; omega⟩
      have hc₀_len : c₀.length = 2 * m := by simp [c₀, hq_len]; omega
      simpa [hc₀_len] using hc₀_cyc.egirth_le_length
    · obtain ⟨w, hw_cyc, hw_len⟩ := cycle_collinear_to_levi (n := 2 * m) (t := t) hc
      have hw_ge : 2 * (2 * m) ≤ w.length :=
        Nat.cast_le.mp (hW.egirth_leviGraph ▸ hw_cyc.egirth_le_length)
      change ((2 * m : ℕ) : ℕ∞) ≤ (c.length : ℕ∞)
      exact Nat.cast_le.mpr (by omega)
  have hgirth_halved :
      (leviGraph (HalvedPoint P L p₀) (HalvedLine P L p₀)).egirth = (2 * m : ℕ) :=
    hiso.egirth_eq.trans hgirth_col
  have hdeg_col : ∀ x : P, {y : P | (collinearGraph P L).Adj x y}.ncard = t + 1 := by
    intro x
    have hW_thick_eq : {l : L | x ∈ l}.ncard = t + 1 :=
      HasPolygonOrder.ncard_linesThrough (P := P) (L := L) (s := 1) (t := t) x
    have hpl : PartialLinear P L := hW.partialLinear
    have hex_pt : ∀ l : L, x ∈ l → ∃! y : P, y ∈ l ∧ y ≠ x := fun l hxl ↦ by
      obtain ⟨a, b, hab, hl_pair⟩ :=
        weak_line_pair_of_order_one (P := P) (L := L) (n := 2 * m) (t := t) l
      rcases (hl_pair x).mp hxl with rfl | rfl
      · refine ⟨b, ⟨(hl_pair b).mpr (Or.inr rfl), hab.symm⟩, fun y ⟨hyl, hyx⟩ ↦ ?_⟩
        exact ((hl_pair y).mp hyl).resolve_left hyx
      · refine ⟨a, ⟨(hl_pair a).mpr (Or.inl rfl), hab⟩, fun y ⟨hyl, hyx⟩ ↦ ?_⟩
        exact ((hl_pair y).mp hyl).resolve_right hyx
    let e : {y : P | (collinearGraph P L).Adj x y} ≃ {l : L | x ∈ l} :=
      { toFun := fun ⟨y, hxy⟩ ↦ ⟨hxy.2.choose, hxy.2.choose_spec.1⟩
        invFun := fun ⟨l, hxl⟩ ↦
          let h := hex_pt l hxl
          ⟨h.choose, h.choose_spec.1.2.symm, l, hxl, h.choose_spec.1.1⟩
        left_inv := fun ⟨y, hxy⟩ ↦ Subtype.ext <| by
          dsimp only
          set l := hxy.2.choose
          have hxl := hxy.2.choose_spec.1
          have hyl := hxy.2.choose_spec.2
          exact ((hex_pt l hxl).choose_spec.2 y ⟨hyl, hxy.1.symm⟩).symm
        right_inv := fun ⟨l, hxl⟩ ↦ Subtype.ext <| by
          dsimp only
          set h := hex_pt l hxl
          set y := h.choose
          have hy_ne : x ≠ y := h.choose_spec.1.2.symm
          have hyl : y ∈ l := h.choose_spec.1.1
          have hex : x ≠ y ∧ ∃ m : L, x ∈ m ∧ y ∈ m := ⟨hy_ne, l, hxl, hyl⟩
          exact hpl.eq_of_ne_point hy_ne hex.2.choose_spec.1 hex.2.choose_spec.2 hxl hyl }
    rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_coe_set_eq, hW_thick_eq]
  have hdeg_pt : ∀ p : HalvedPoint P L p₀, {l : HalvedLine P L p₀ | p ∈ l}.ncard = t + 1 := by
    intro p
    let e : {l : HalvedLine P L p₀ | p ∈ l} ≃ {y : P | (collinearGraph P L).Adj p.1 y} :=
      { toFun := fun ⟨l, hl⟩ ↦ ⟨l.1, (mem_halved_iff.mp hl).1, (mem_halved_iff.mp hl).2⟩
        invFun := fun ⟨y, hy⟩ ↦
          let hy_odd : Odd (halfDist P L p₀ y) :=
            match halfDist_parity_flip_of_adj (m := m) (t := t) p₀ hy with
            | Or.inl ⟨_, ho⟩ => ho
            | Or.inr ⟨ho, _⟩ => False.elim (Nat.not_even_iff_odd.mpr ho p.2)
          ⟨⟨y, hy_odd⟩, mem_halved_iff.mpr ⟨hy.1, hy.2⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_coe_set_eq, hdeg_col p.1]
  have hdeg_ln : ∀ l : HalvedLine P L p₀, {p : HalvedPoint P L p₀ | p ∈ l}.ncard = t + 1 := by
    intro l
    let e : {p : HalvedPoint P L p₀ | p ∈ l} ≃ {y : P | (collinearGraph P L).Adj l.1 y} :=
      { toFun := fun ⟨p, hp⟩ ↦
          let hp' := mem_halved_iff.mp hp
          ⟨p.1, hp'.1.symm, let ⟨ln, hx, hy⟩ := hp'.2; ⟨ln, hy, hx⟩⟩
        invFun := fun ⟨y, hy⟩ ↦
          let hy_ev : Even (halfDist P L p₀ y) :=
            match halfDist_parity_flip_of_adj (m := m) (t := t) p₀ hy with
            | Or.inl ⟨he_l, _⟩ => False.elim (Nat.not_even_iff_odd.mpr l.2 he_l)
            | Or.inr ⟨_, he_y⟩ => he_y
          ⟨⟨y, hy_ev⟩, mem_halved_iff.mpr ⟨hy.1.symm, let ⟨ln, hx, hy'⟩ := hy.2; ⟨ln, hy', hx⟩⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_coe_set_eq, hdeg_col l.1]
  have : Finite (HalvedPoint P L p₀) := Subtype.finite
  have : Finite (HalvedLine P L p₀) := Subtype.finite
  cases nonempty_fintype (HalvedPoint P L p₀)
  cases nonempty_fintype (HalvedLine P L p₀)
  have h3_pt : ∀ p : HalvedPoint P L p₀, ∃ l₁ l₂ l₃ : HalvedLine P L p₀,
      p ∈ l₁ ∧ p ∈ l₂ ∧ p ∈ l₃ ∧ l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₂ ≠ l₃ := fun p ↦ by
    have hcard : 3 ≤ ({l : HalvedLine P L p₀ | p ∈ l}.toFinset).card := by
      rw [← Set.ncard_eq_toFinset_card', hdeg_pt p]; omega
    obtain ⟨l₁, l₂, l₃, h₁, h₂, h₃, h₁₂, h₁₃, h₂₃⟩ := Finset.two_lt_card_iff.mp hcard
    simp only [Set.mem_toFinset, Set.mem_ofPred_eq] at h₁ h₂ h₃
    exact ⟨l₁, l₂, l₃, h₁, h₂, h₃, h₁₂, h₁₃, h₂₃⟩
  have h3_ln : ∀ l : HalvedLine P L p₀, ∃ p₁ p₂ p₃ : HalvedPoint P L p₀,
      p₁ ∈ l ∧ p₂ ∈ l ∧ p₃ ∈ l ∧ p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ := fun l ↦ by
    have hcard : 3 ≤ ({p : HalvedPoint P L p₀ | p ∈ l}.toFinset).card := by
      rw [← Set.ncard_eq_toFinset_card', hdeg_ln l]; omega
    obtain ⟨p₁, p₂, p₃, h₁, h₂, h₃, h₁₂, h₁₃, h₂₃⟩ := Finset.two_lt_card_iff.mp hcard
    simp only [Set.mem_toFinset, Set.mem_ofPred_eq] at h₁ h₂ h₃
    exact ⟨p₁, p₂, p₃, h₁, h₂, h₃, h₁₂, h₁₃, h₂₃⟩
  have hG : Configuration.IsGeneralizedPolygon (HalvedPoint P L p₀) (HalvedLine P L p₀) m :=
    ⟨hm3, hconn_halved, hdiam_halved, hgirth_halved, h3_ln, h3_pt⟩
  have hOrd : Configuration.HasPolygonOrder (HalvedPoint P L p₀) (HalvedLine P L p₀) t t :=
    HasPolygonOrder.of_pointCount_eq_of_lineCount_eq
      (fun l ↦ by
        change Nat.card ↥{p : HalvedPoint P L p₀ | p ∈ l} = t + 1
        rw [Nat.card_coe_set_eq]; exact hdeg_ln l)
      (fun p ↦ by
        change Nat.card ↥{l : HalvedLine P L p₀ | p ∈ l} = t + 1
        rw [Nat.card_coe_set_eq]; exact hdeg_pt p)
  exact ⟨hG, hOrd⟩

end SubdividedPolygonReduction

end Papers.arxiv_2511_07697
