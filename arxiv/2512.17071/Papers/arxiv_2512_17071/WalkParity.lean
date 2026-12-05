module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Kun, László Márton Tóth,
   "Graphings with few circulations", arXiv:2512.17071, https://arxiv.org/abs/2512.17071.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Walk Parity, Odd-Cycle Criteria, and Regular Preimages

Formalizes walk-parity bipartiteness criteria, bounded-length odd cycles/walks
(`exists_oddCycle_length_le`, `exists_oddWalk_boundedLen`, `exists_bipartite_oddWalk_boundedLen`),
odd-walk routing through fixed edges, and vertex-preimage properness from uniform edge-preimage
counts (`proper_of_regular_edgePreimage`) needed for the gadget subdivision and rewiring steps of
Kun–Tóth (`arXiv:2512.17071`, Section 3.3.2 and Section 4).

Proven under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_17071

section WalksAndBipartiteness

/-- A simple graph `H` is bipartite if its vertices admit a proper 2-coloring into `Bool`. -/
def IsBipartiteGraph {V : Type*} (H : SimpleGraph V) : Prop :=
  ∃ c : V → Bool, ∀ u v, H.Adj u v → c u ≠ c v

lemma isBipartiteGraph_def {V : Type*} (H : SimpleGraph V) :
    IsBipartiteGraph H = (∃ c : V → Bool, ∀ u v, H.Adj u v → c u ≠ c v) := by rfl

@[simp, grind =] lemma isBipartiteGraph_iff {V : Type*} (H : SimpleGraph V) :
    IsBipartiteGraph H ↔ ∃ c : V → Bool, ∀ u v, H.Adj u v → c u ≠ c v := by rfl

lemma walk_color_xor_length {V : Type*} {H : SimpleGraph V} (c : V → Bool)
    (hc : ∀ u v, H.Adj u v → c u ≠ c v) {u v : V} (w : H.Walk u v) :
    c v = xor (c u) (decide (Odd w.length)) := by
  induction w with
  | nil => simp
  | cons hadj p ih =>
    rename_i x y z
    have hne := hc x y hadj
    have hodd : decide (Odd (SimpleGraph.Walk.cons hadj p).length) = !decide (Odd p.length) := by
      rcases Nat.even_or_odd p.length with ⟨k, hk⟩ | ⟨k, hk⟩
      · have he : ¬Odd p.length := Nat.not_odd_iff_even.mpr ⟨k, hk⟩
        have ho : Odd (SimpleGraph.Walk.cons hadj p).length :=
          ⟨k, by rw [SimpleGraph.Walk.length_cons, hk]; omega⟩
        rw [decide_eq_false he, decide_eq_true ho]; rfl
      · have ho : Odd p.length := ⟨k, hk⟩
        have he : ¬Odd (SimpleGraph.Walk.cons hadj p).length :=
          Nat.not_odd_iff_even.mpr ⟨k + 1, by rw [SimpleGraph.Walk.length_cons, hk]; omega⟩
        rw [decide_eq_true ho, decide_eq_false he]; rfl
    rw [ih, hodd]
    cases hcx : c x <;> cases hcy : c y <;> cases hp : decide (Odd p.length) <;> simp_all

theorem not_isBipartiteGraph_of_oddWalk {V : Type*} {H : SimpleGraph V} {x : V}
    (w : H.Walk x x) (hw : Odd w.length) : ¬ IsBipartiteGraph H := by
  rintro ⟨c, hc⟩
  have h := walk_color_xor_length c hc w
  simp only [hw, decide_true] at h
  cases hx : c x <;> simp_all

theorem exists_oddCycle_of_not_isBipartite {V : Type*} {H : SimpleGraph V}
    (hnb : ¬ IsBipartiteGraph H) : ∃ (x : V) (c : H.Walk x x), Odd c.length := by
  classical
  by_contra hnone; push Not at hnone
  have heven : ∀ (x : V) (c : H.Walk x x), Even c.length := hnone
  let walkTo : ∀ v : V, H.Walk (Quot.out (H.connectedComponentMk v)) v := fun v ↦
    Classical.choice (SimpleGraph.ConnectedComponent.exact (Quot.out_eq (H.connectedComponentMk v)))
  apply hnb
  refine ⟨fun v ↦ decide (Odd (walkTo v).length), fun u v huv ↦ ?_⟩
  have hcomp : H.connectedComponentMk u = H.connectedComponentMk v :=
    SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj huv
  let wv : H.Walk (Quot.out (H.connectedComponentMk u)) v :=
    (walkTo v).copy (congrArg Quot.out hcomp.symm) rfl
  obtain ⟨k, hk⟩ := heven _ ((walkTo u).append (SimpleGraph.Walk.cons huv wv.reverse))
  have hlen : ((walkTo u).append (SimpleGraph.Walk.cons huv wv.reverse)).length =
      (walkTo u).length + 1 + (walkTo v).length := by simp [wv]; omega
  intro heq
  have hp : ((walkTo u).length % 2 = 1) ↔ ((walkTo v).length % 2 = 1) := by
    simpa [Nat.odd_iff] using heq
  omega

/-- A walk bouncing `n` times along the edge `(u₀, v₀) → (v₀, u₀)`. -/
def bounceWalk {V : Type*} {H : SimpleGraph V} {u₀ v₀ : V} (h₀ : H.Adj u₀ v₀) :
    ℕ → H.Walk u₀ u₀
  | 0 => SimpleGraph.Walk.nil
  | n + 1 => SimpleGraph.Walk.cons h₀ (SimpleGraph.Walk.cons h₀.symm (bounceWalk h₀ n))

@[simp] lemma bounceWalk_length {V : Type*} {H : SimpleGraph V} {u₀ v₀ : V} (h₀ : H.Adj u₀ v₀)
    (n : ℕ) : (bounceWalk h₀ n).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [bounceWalk, ih]; omega

lemma bounceWalk_getVert_even {V : Type*} {H : SimpleGraph V} {u₀ v₀ : V} (h₀ : H.Adj u₀ v₀)
    {n i : ℕ} (hi : i < n) : (bounceWalk h₀ n).getVert (2 * i) = u₀ := by
  induction n generalizing i with
  | zero => omega
  | succ n ih => cases i with
    | zero => rfl
    | succ i =>
      rw [show 2 * (i + 1) = (2 * i) + 2 by omega, bounceWalk,
        SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_cons_succ]
      exact ih (by omega)

lemma bounceWalk_getVert_odd {V : Type*} {H : SimpleGraph V} {u₀ v₀ : V} (h₀ : H.Adj u₀ v₀)
    {n i : ℕ} (hi : i < n) : (bounceWalk h₀ n).getVert (2 * i + 1) = v₀ := by
  induction n generalizing i with
  | zero => omega
  | succ n ih => cases i with
    | zero => rfl
    | succ i =>
      rw [show 2 * (i + 1) + 1 = (2 * i + 1) + 2 by omega, bounceWalk,
        SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_cons_succ]
      exact ih (by omega)

private lemma join_bounce_walk {V : Type*} {H : SimpleGraph V} {u₀ v₀ u v : V}
    (h₀ : H.Adj u₀ v₀) (s L₀ a b : ℕ) (p₁ : H.Walk u u₀) (hp₁ : p₁.length = 2 * a)
    (p₂ : H.Walk u₀ v) (hp₂ : p₂.length = 2 * b + 1) :
    ∃ (m : ℕ) (w : H.Walk u v), L₀ ≤ m ∧ 1 ≤ m ∧ a + s < m ∧ w.length = 2 * m + 1 ∧
      ∀ t < s, w.getVert (2 * (a + t) + 2) = u₀ ∧ w.getVert (2 * (a + t) + 3) = v₀ := by
  let B := s + 1 + L₀
  let bw := bounceWalk h₀ B
  let w : H.Walk u v := p₁.append (bw.append p₂)
  refine ⟨a + B + b, w, by omega, by omega, by omega,
    by simp [w, bw, hp₁, hp₂]; omega, fun t ht ↦ ?_⟩
  have hbw1 : 2 * (t + 1) < bw.length := by simp [bw]; omega
  have hbw2 : 2 * (t + 1) + 1 < bw.length := by simp [bw]; omega
  refine ⟨?_, ?_⟩
  · dsimp only [w]
    rw [SimpleGraph.Walk.getVert_append, ite_eq_right (show ¬2 * (a + t) + 2 < p₁.length by omega),
      hp₁, show 2 * (a + t) + 2 - 2 * a = 2 * (t + 1) by omega,
      SimpleGraph.Walk.getVert_append, ite_eq_left hbw1]
    exact bounceWalk_getVert_even h₀ (by omega)
  · dsimp only [w]
    rw [SimpleGraph.Walk.getVert_append, ite_eq_right (show ¬2 * (a + t) + 3 < p₁.length by omega),
      hp₁, show 2 * (a + t) + 3 - 2 * a = 2 * (t + 1) + 1 by omega,
      SimpleGraph.Walk.getVert_append, ite_eq_left hbw2]
    exact bounceWalk_getVert_odd h₀ (by omega)

theorem exists_oddWalk_through_edge {V : Type*} {H : SimpleGraph V}
    (hconn : H.Connected) (hnb : ¬ IsBipartiteGraph H) {u₀ v₀ : V} (h₀ : H.Adj u₀ v₀)
    (s L₀ : ℕ) (u v : V) :
    ∃ (m a : ℕ) (w : H.Walk u v), L₀ ≤ m ∧ 1 ≤ m ∧ a + s < m ∧ w.length = 2 * m + 1 ∧
      ∀ t < s, w.getVert (2 * (a + t) + 2) = u₀ ∧ w.getVert (2 * (a + t) + 3) = v₀ := by
  obtain ⟨x, cx, ⟨kc, hkc⟩⟩ := exists_oddCycle_of_not_isBipartite hnb
  obtain ⟨q⟩ := hconn u₀ x
  let c : H.Walk u₀ u₀ := (q.append cx).append q.reverse
  have hc : c.length = 2 * (q.length + kc) + 1 := by simp [c, hkc]; omega
  obtain ⟨q₁⟩ := hconn u u₀; obtain ⟨q₂⟩ := hconn u₀ v
  have hp₁ : ∃ (a : ℕ) (p₁ : H.Walk u u₀), p₁.length = 2 * a := by
    rcases Nat.even_or_odd q₁.length with ⟨a, ha⟩ | ⟨a, ha⟩
    · exact ⟨a, q₁, by omega⟩
    · exact ⟨a + q.length + kc + 1, q₁.append c, by simp [ha, hc]; omega⟩
  have hp₂ : ∃ (b : ℕ) (p₂ : H.Walk u₀ v), p₂.length = 2 * b + 1 := by
    rcases Nat.even_or_odd q₂.length with ⟨b, hb⟩ | ⟨b, hb⟩
    · exact ⟨b + q.length + kc, c.append q₂, by simp [hb, hc]; omega⟩
    · exact ⟨b, q₂, hb⟩
  obtain ⟨a, p₁, hp₁'⟩ := hp₁; obtain ⟨b, p₂, hp₂'⟩ := hp₂
  obtain ⟨m, w, hmL, hm1, has, hw, hhit⟩ := join_bounce_walk h₀ s L₀ a b p₁ hp₁' p₂ hp₂'
  exact ⟨m, a, w, hmL, hm1, has, hw, hhit⟩

theorem exists_bipartite_oddWalk_of_opp_color {V : Type*} {H : SimpleGraph V}
    [H.LocallyFinite] (hconn : H.Connected) (col : V → Bool)
    (hcol : ∀ x y, H.Adj x y → col x ≠ col y) (hdeg : ∀ x, 1 ≤ H.degree x)
    (L₀ : ℕ) {u v : V} (huv : col u ≠ col v) :
    ∃ (m : ℕ) (w : H.Walk u v), max L₀ 1 ≤ m ∧ w.length = 2 * m + 1 := by
  have hpos : 0 < (H.neighborFinset u).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact Nat.lt_of_lt_of_le Nat.zero_lt_one (hdeg u)
  obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp hpos
  rw [SimpleGraph.mem_neighborFinset] at hu₁
  obtain ⟨p⟩ := hconn u v
  have hodd : Odd p.length := by
    have hxor := walk_color_xor_length col hcol p
    by_contra hne
    rw [decide_eq_false hne, Bool.xor_false] at hxor
    exact huv hxor.symm
  rcases hodd with ⟨b, hb⟩
  exact ⟨max L₀ 1 + b, (bounceWalk hu₁ (max L₀ 1)).append p, by omega, by simp [hb]; omega⟩

theorem exists_bipartite_walk_through_edge {V : Type*} {H : SimpleGraph V}
    (hconn : H.Connected) (col : V → Bool) (hcol : ∀ x y, H.Adj x y → col x ≠ col y)
    {u₀ v₀ : V} (h₀ : H.Adj u₀ v₀) (s L₀ : ℕ) {u v : V} (hu : col u = col u₀)
    (huv : col u ≠ col v) :
    ∃ (m a : ℕ) (w : H.Walk u v), L₀ ≤ m ∧ 1 ≤ m ∧ a + s < m ∧ w.length = 2 * m + 1 ∧
      ∀ t < s, w.getVert (2 * (a + t) + 2) = u₀ ∧ w.getVert (2 * (a + t) + 3) = v₀ := by
  obtain ⟨p₁⟩ := hconn u u₀; obtain ⟨p₂⟩ := hconn u₀ v
  have hp₁_even : Even p₁.length := by
    have hxor := walk_color_xor_length col hcol p₁
    by_contra hne; have hodd := Nat.not_even_iff_odd.mp hne
    rw [decide_eq_true hodd, hu] at hxor
    cases hcu : col u₀ <;> simp [hcu] at hxor
  have hp₂_odd : Odd p₂.length := by
    have hxor := walk_color_xor_length col hcol p₂
    by_contra hne; rw [decide_eq_false hne, Bool.xor_false] at hxor
    exact huv (hu.trans hxor.symm)
  rcases hp₁_even with ⟨a, ha⟩; rcases hp₂_odd with ⟨b, hb⟩
  obtain ⟨m, w, hmL, hm1, has, hw, hhit⟩ := join_bounce_walk h₀ s L₀ a b p₁ (by omega) p₂ hb
  exact ⟨m, a, w, hmL, hm1, has, hw, hhit⟩

private lemma exists_adj_of_connected_of_not_isBipartite {V : Type*}
    {H : SimpleGraph V} (hconn : H.Connected) (hnb : ¬ IsBipartiteGraph H) (u : V) :
    ∃ w : V, H.Adj u w := by
  have hedge : ∃ a b : V, H.Adj a b := by
    by_contra hno; push Not at hno
    exact hnb ⟨fun _ ↦ false, fun a b hab ↦ absurd hab (hno a b)⟩
  obtain ⟨a, b, hab⟩ := hedge
  by_cases hua : u = a
  · exact ⟨b, hua ▸ hab⟩
  · obtain ⟨p⟩ := hconn u a
    cases p with
    | nil => exact absurd rfl hua
    | cons hadj _ => exact ⟨_, hadj⟩

/-- Every finite non-bipartite graph contains an odd closed walk of length at most `|V|`. -/
theorem exists_oddCycle_length_le {V : Type*} [Fintype V] {H : SimpleGraph V}
    (hnb : ¬ IsBipartiteGraph H) :
    ∃ (x : V) (c : H.Walk x x), Odd c.length ∧ c.length ≤ Fintype.card V := by
  have hbase : ∀ n : ℕ,
      (∃ (x : V) (c : H.Walk x x), Odd c.length ∧ c.length = n) →
      ∃ (x : V) (c : H.Walk x x), Odd c.length ∧ c.length ≤ Fintype.card V := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rintro ⟨x, c, hodd, rfl⟩
      by_cases hle : c.length ≤ Fintype.card V
      · exact ⟨x, c, hodd, hle⟩
      · have hlt_card : Fintype.card V < Fintype.card (Fin c.length) := by
          rw [Fintype.card_fin]; omega
        obtain ⟨i, j, hij, heq⟩ :=
          Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin c.length ↦ c.getVert i.1) hlt_card
        wlog hlt : i.1 < j.1 generalizing i j
        · exact this j i hij.symm heq.symm (by omega)
        let w₁ : H.Walk (c.getVert i.1) (c.getVert i.1) :=
          ((c.take j.1).drop i.1).copy
            (by rw [SimpleGraph.Walk.take_getVert, Nat.min_eq_right (by omega)]) heq.symm
        let w₂ : H.Walk (c.getVert i.1) (c.getVert i.1) :=
          ((c.drop j.1).append (c.take i.1)).copy heq.symm rfl
        have hw₁ : w₁.length = j.1 - i.1 := by
          have := j.isLt
          simp only [w₁, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.drop_length,
            SimpleGraph.Walk.take_length]
          omega
        have hw₂ : w₂.length = (c.length - j.1) + i.1 := by
          have := j.isLt
          simp only [w₂, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_append,
            SimpleGraph.Walk.drop_length, SimpleGraph.Walk.take_length]
          omega
        have hsum : w₁.length + w₂.length = c.length := by
          have := j.isLt; omega
        have h1_lt : w₁.length < c.length := by have := j.isLt; omega
        have h2_lt : w₂.length < c.length := by omega
        have hparity : Odd w₁.length ∨ Odd w₂.length := by
          rw [← hsum] at hodd
          rcases Nat.even_or_odd w₁.length with he1 | ho1
          · right
            rcases Nat.even_or_odd w₂.length with he2 | ho2
            · exact absurd (he1.add he2) (Nat.not_even_iff_odd.mpr hodd)
            · exact ho2
          · exact Or.inl ho1
        rcases hparity with ho1 | ho2
        · exact ih w₁.length h1_lt ⟨c.getVert i.1, w₁, ho1, rfl⟩
        · exact ih w₂.length h2_lt ⟨c.getVert i.1, w₂, ho2, rfl⟩
  obtain ⟨x, c, hodd⟩ := exists_oddCycle_of_not_isBipartite hnb
  exact hbase c.length ⟨x, c, hodd, rfl⟩

/-- Any two vertices in a connected finite non-bipartite graph `H` are connected by a walk of
length `2 * m + 1` with `max L₀ 1 ≤ m ≤ max L₀ 1 + 2 * |V|`. -/
theorem exists_oddWalk_boundedLen {V : Type*} [Fintype V] {H : SimpleGraph V}
    (hconn : H.Connected) (hnb : ¬ IsBipartiteGraph H) (L₀ : ℕ) (u v : V) :
    ∃ (m : ℕ) (w : H.Walk u v),
      max L₀ 1 ≤ m ∧ m ≤ max L₀ 1 + 2 * Fintype.card V ∧ w.length = 2 * m + 1 := by
  classical
  obtain ⟨u₁, hu₁⟩ := exists_adj_of_connected_of_not_isBipartite hconn hnb u
  obtain ⟨x, c, hc_odd, hc_len⟩ := exists_oddCycle_length_le hnb
  obtain ⟨p₁⟩ := hconn u x; obtain ⟨p₂⟩ := hconn x v
  let q₁ := p₁.toPath; let q₂ := p₂.toPath
  have hq₁ : q₁.1.length < Fintype.card V := q₁.2.length_lt
  have hq₂ : q₂.1.length < Fintype.card V := q₂.2.length_lt
  let q := q₁.1.append q₂.1
  have hoddw : ∃ (b : ℕ) (w₀ : H.Walk u v),
      w₀.length = 2 * b + 1 ∧ b ≤ 2 * Fintype.card V := by
    rcases Nat.even_or_odd q.length with ⟨k, hk⟩ | ⟨b, hb⟩
    · rcases hc_odd with ⟨kc, hkc⟩
      let w₀ : H.Walk u v := (q₁.1.append c).append q₂.1
      have hw₀ : w₀.length = 2 * (k + kc) + 1 := by
        simp only [w₀, q, SimpleGraph.Walk.length_append] at hk ⊢; rw [hkc]; omega
      have hbnd : k + kc ≤ 2 * Fintype.card V := by
        have hqlen : q.length = q₁.1.length + q₂.1.length := SimpleGraph.Walk.length_append _ _
        omega
      exact ⟨k + kc, w₀, hw₀, hbnd⟩
    · have hbnd : b ≤ 2 * Fintype.card V := by
        have hqlen : q.length = q₁.1.length + q₂.1.length := SimpleGraph.Walk.length_append _ _
        omega
      exact ⟨b, q, hb, hbnd⟩
  obtain ⟨b, w₀, hw₀, hbnd⟩ := hoddw
  let L := max L₀ 1
  by_cases hbl : b < L
  · exact ⟨L, (bounceWalk hu₁ (L - b)).append w₀, le_rfl, by omega, by simp [hw₀]; omega⟩
  · exact ⟨b, w₀, by omega, by omega, hw₀⟩

/-- Any two opposite-color vertices in a connected finite bipartite graph `H` are connected by a
walk of length `2 * m + 1` with `max L₀ 1 ≤ m ≤ max L₀ 1 + |V|`. -/
theorem exists_bipartite_oddWalk_boundedLen {V : Type*} [Fintype V] {H : SimpleGraph V}
    (hconn : H.Connected) (col : V → Bool) (hcol : ∀ x y, H.Adj x y → col x ≠ col y)
    (L₀ : ℕ) {u v : V} (huv : col u ≠ col v) :
    ∃ (m : ℕ) (w : H.Walk u v),
      max L₀ 1 ≤ m ∧ m ≤ max L₀ 1 + Fintype.card V ∧ w.length = 2 * m + 1 := by
  classical
  obtain ⟨p⟩ := hconn u v
  let q := p.toPath
  have hne : u ≠ v := fun h ↦ huv (h ▸ rfl)
  obtain ⟨u₁, hu₁⟩ : ∃ u₁, H.Adj u u₁ := by
    cases p with
    | nil => exact absurd rfl hne
    | cons hadj _ => exact ⟨_, hadj⟩
  have hodd : Odd q.1.length := by
    have hxor := walk_color_xor_length col hcol q.1
    by_contra hne_odd
    rw [decide_eq_false hne_odd, Bool.xor_false] at hxor
    exact huv hxor.symm
  rcases hodd with ⟨b, hb⟩
  have hq : q.1.length < Fintype.card V := q.2.length_lt
  have hbnd : b ≤ Fintype.card V := by omega
  let L := max L₀ 1
  by_cases hbl : b < L
  · exact ⟨L, (bounceWalk hu₁ (L - b)).append q.1, le_rfl, by omega, by simp [hb]; omega⟩
  · exact ⟨b, q.1, by omega, by omega, hb⟩

theorem proper_of_ncard_edgePreimage {W V : Type*} [Fintype W] [Fintype V]
    {H : SimpleGraph W} {G : SimpleGraph V} {d c : ℕ} (hd : 1 ≤ d)
    (hH : ∀ a : W, (H.neighborSet a).ncard = d)
    (hG : ∀ u : V, (G.neighborSet u).ncard = d)
    (f : H →g G)
    (hc : ∀ u v, G.Adj u v → {p : W × W | H.Adj p.1 p.2 ∧ f p.1 = u ∧ f p.2 = v}.ncard = c) :
    (∀ u : V, {a : W | f a = u}.ncard = c) ∧ Fintype.card W = c * Fintype.card V := by
  classical
  have hset_card : ∀ (s : Set W) [Fintype s], s.ncard = (Finset.univ.filter (· ∈ s)).card :=
    fun s _ ↦ by rw [← Set.ncard_coe_finset]; congr 1; ext; simp
  have hvert : ∀ u : V, {a : W | f a = u}.ncard = c := fun u ↦ by
    let S : Finset (W × W) := Finset.univ.filter fun p : W × W ↦ H.Adj p.1 p.2 ∧ f p.1 = u
    have h1 : S.card = d * {a : W | f a = u}.ncard := by
      have hfib := Finset.card_eq_sum_card_fiberwise (f := fun p : W × W ↦ p.1)
        (s := S) (t := Finset.univ.filter fun a : W ↦ f a = u)
        (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.2⟩)
      have hterm : ∀ a ∈ Finset.univ.filter (fun a : W ↦ f a = u),
          (S.filter fun p : W × W ↦ p.1 = a).card = d := fun a ha ↦ by
        have hbij : (S.filter fun p : W × W ↦ p.1 = a).card =
            (Finset.univ.filter fun b : W ↦ H.Adj a b).card :=
          Finset.card_bij (fun p _ ↦ p.2)
            (fun p hp ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hp ⊢
              exact hp.2 ▸ hp.1.1)
            (fun _ h1 _ h2 heq ↦ by
              simp only [Finset.mem_filter] at h1 h2; exact Prod.ext (h1.2.trans h2.2.symm) heq)
            (fun b hb ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
              exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, hb, (Finset.mem_filter.mp ha).2⟩, rfl⟩, rfl⟩)
        rw [hbij, ← Set.ncard_coe_finset, show ((Finset.univ.filter fun b : W ↦ H.Adj a b :
          Finset W) : Set W) = H.neighborSet a by ext; simp [SimpleGraph.mem_neighborSet], hH a]
      rw [hfib, Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hset_card,
        show (Finset.univ.filter fun a : W ↦ a ∈ {a : W | f a = u}) =
          Finset.univ.filter (fun a : W ↦ f a = u) by rfl, mul_comm]
    have h2 : S.card = d * c := by
      have hfib := Finset.card_eq_sum_card_fiberwise (f := fun p : W × W ↦ f p.2)
        (s := S) (t := Finset.univ.filter fun v : V ↦ G.Adj u v)
        (fun p hp ↦ by
          have hp' := (Finset.mem_filter.mp hp).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp'.2 ▸ f.map_rel hp'.1⟩)
      have hterm : ∀ v ∈ Finset.univ.filter (fun v : V ↦ G.Adj u v),
          (S.filter fun p : W × W ↦ f p.2 = v).card = c := fun v hv ↦ by
        rw [← Set.ncard_coe_finset, show ((S.filter fun p : W × W ↦ f p.2 = v :
          Finset (W × W)) : Set (W × W)) = {p : W × W | H.Adj p.1 p.2 ∧ f p.1 = u ∧ f p.2 = v}
          by ext p; simp [S, and_assoc], hc u v (Finset.mem_filter.mp hv).2]
      rw [hfib, Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul,
        ← Set.ncard_coe_finset, show ((Finset.univ.filter fun v : V ↦ G.Adj u v :
          Finset V) : Set V) = G.neighborSet u by ext; simp [SimpleGraph.mem_neighborSet],
        hG u, mul_comm]
    exact Nat.eq_of_mul_eq_mul_left (by omega) (h1.symm.trans h2)
  refine ⟨hvert, ?_⟩
  have hsum := Finset.card_eq_sum_card_fiberwise (f := f)
    (s := (Finset.univ : Finset W)) (t := (Finset.univ : Finset V)) (fun _ _ ↦ Finset.mem_univ _)
  rw [Finset.card_univ] at hsum
  have hterm : ∀ u : V, (Finset.univ.filter fun a : W ↦ f a = u).card = c := fun u ↦ by
    rw [← hvert u, hset_card]; rfl
  simp [hsum, hterm, mul_comm]

theorem proper_of_regular_edgePreimage {W V : Type*} [Fintype W] [Fintype V]
    {H : SimpleGraph W} {G : SimpleGraph V} [H.LocallyFinite] [G.LocallyFinite]
    {d c : ℕ} (hd : 1 ≤ d) (hH : H.IsRegularOfDegree d) (hG : G.IsRegularOfDegree d)
    (f : H →g G)
    (hc : ∀ u v, G.Adj u v → {p : W × W | H.Adj p.1 p.2 ∧ f p.1 = u ∧ f p.2 = v}.ncard = c) :
    (∀ u : V, {a : W | f a = u}.ncard = c) ∧ Fintype.card W = c * Fintype.card V :=
  proper_of_ncard_edgePreimage hd
    (fun a ↦ by rw [SimpleGraph.ncard_neighborSet, hH.degree_eq a])
    (fun u ↦ by rw [SimpleGraph.ncard_neighborSet, hG.degree_eq u]) f hc

end WalksAndBipartiteness

end Papers.arxiv_2512_17071
