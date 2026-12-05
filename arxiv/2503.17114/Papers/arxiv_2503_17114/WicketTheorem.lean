module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neha Kuntewar, Jayalal Sarma, "Range
   Avoidance in Boolean Circuits via Turan-type Bounds", arXiv:2503.17114,
   https://arxiv.org/abs/2503.17114. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2503_17114.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2503_17114.TriadicCounting
import Papers.arxiv_2503_17114.TriadicRemoval
import TauCeti.Combinatorics.Hypergraph.Colored.Counting

/-!
# Solymosi's Wicket Theorem (`Proposition \ref{thm-wicket}`, `[Sol23]`)

This module proves Solymosi's extremal bound `ex_L(n, wicket) = o(n^2)` unconditionally under
standard Lean axioms: for every `ε > 0`, there exists `N₀` such that every linear `3`-uniform
hypergraph on `Fin n` (`n ≥ N₀`) with at least `ε n^2` hyperedges embeds `wicketHypergraph`.

The proof follows Solymosi's two-stage removal argument:
1. Random `3`-coloring averaging produces a `3`-partite subhypergraph `S ⊆ H.edges` with
   `#S ≥ (2 / 9) ε n^2`.
2. Applying `SimpleGraph.triangle_removal` to the primal graph of `S` yields `Ω(n^3)` non-`S`
   triangles, hence a family `Q` of `Ω(n^3)` quadruples `(x₁, y₁, x₂, y₂)` whose auxiliary
   `4`-partite tetrahedra are pairwise `3`-edge-disjoint by linearity of `S`.
3. Applying `k4_removal_lemma` to the auxiliary `4`-partite `3`-graph yields `Ω(n^4)` induced
   copies of `K₄⁽³⁾`; discarding the at most `24 n^3` degenerate copies produces a `9`-vertex
   embedding of `wicketHypergraph` into `H`.
-/

public section

namespace Papers.arxiv_2503_17114

open Finset Function TauCeti TauCeti.UniformHypergraph

/-- Helper: every `3`-uniform hypergraph on `Fin n` (`n ≥ 3`) admits a `3`-coloring
`χ : Fin n → Fin 3` for which at least `(2 / 9)` of its edges are rainbow (`χ` takes all `3`
values on each edge). -/
private theorem exists_rainbow_subhypergraph {n : ℕ} (hn : 3 ≤ n)
    (H : UniformHypergraph 3 (Fin n)) :
    ∃ (χ : Fin n → Fin 3),
      let S := H.edges.filter fun e =>
        (∃ a ∈ e, χ a = 0) ∧ (∃ b ∈ e, χ b = 1) ∧ (∃ c ∈ e, χ c = 2)
      2 * #H.edges ≤ 9 * #S := by
  classical
  let isR (χ : Fin n → Fin 3) (e : Finset (Fin n)) : Prop :=
    (∃ a ∈ e, χ a = 0) ∧ (∃ b ∈ e, χ b = 1) ∧ (∃ c ∈ e, χ c = 2)
  -- For any `3`-element finset `e ⊆ Fin n`, exactly `6 * 3^(n - 3)` colorings make `e` rainbow.
  have hcount_e : ∀ e ∈ H.edges,
      #((univ : Finset (Fin n → Fin 3)).filter fun χ => isR χ e) = 6 * 3 ^ (n - 3) := by
    intro e he
    have hc3 : #e = 3 := H.edge_card e he
    obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ :
        ∃ u v w : Fin n, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ e = {u, v, w} := by
      obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < #e)
      have hc2 : #(e.erase u) = 2 := by rw [card_erase_of_mem hu, hc3]
      obtain ⟨v, w, hvw, heq⟩ := card_eq_two.mp hc2
      have hv : v ∈ e.erase u := by rw [heq]; simp
      have hw : w ∈ e.erase u := by rw [heq]; simp
      exact ⟨u, v, w, (ne_of_mem_erase hv).symm, (ne_of_mem_erase hw).symm, hvw, by
        rw [← insert_erase hu, heq]⟩
    -- Biject rainbow colorings on `{u, v, w}` with
    -- `(Equiv.Perm (Fin 3)) × (↑(univ \ {u, v, w}) → Fin 3)`.
    let R := (univ : Finset (Fin n)).filter fun x => x ∉ ({u, v, w} : Finset (Fin n))
    have hR_card : #R = n - 3 := by
      have hsub : ({u, v, w} : Finset (Fin n)) ⊆ univ := subset_univ _
      have heqR : R = univ \ ({u, v, w} : Finset (Fin n)) := by
        ext x; simp [R]
      rw [heqR, card_sdiff_of_subset hsub, card_univ, Fintype.card_fin, hc3]
    have hbij :
        #((univ : Finset (Fin n → Fin 3)).filter fun χ => isR χ {u, v, w}) =
          #(univ : Finset (Equiv.Perm (Fin 3) × (R → Fin 3))) := by
      refine card_bij
        (fun χ hχ =>
          let f : Fin 3 → Fin 3 := ![χ u, χ v, χ w]
          have hsurj : Surjective f := by
            obtain ⟨⟨a, ha, ha0⟩, ⟨b, hb, hb1⟩, ⟨c, hc, hc2⟩⟩ := (mem_filter.mp hχ).2
            intro t
            fin_cases t
            · simp only [mem_insert, mem_singleton] at ha
              rcases ha with rfl | rfl | rfl
              · exact ⟨0, ha0⟩
              · exact ⟨1, ha0⟩
              · exact ⟨2, ha0⟩
            · simp only [mem_insert, mem_singleton] at hb
              rcases hb with rfl | rfl | rfl
              · exact ⟨0, hb1⟩
              · exact ⟨1, hb1⟩
              · exact ⟨2, hb1⟩
            · simp only [mem_insert, mem_singleton] at hc
              rcases hc with rfl | rfl | rfl
              · exact ⟨0, hc2⟩
              · exact ⟨1, hc2⟩
              · exact ⟨2, hc2⟩
          (Equiv.ofBijective f (Finite.injective_iff_surjective.mpr hsurj |> fun hi => ⟨hi, hsurj⟩),
            fun x => χ x.1))
        (fun _ _ => mem_univ _) ?_ ?_
      · intro χ₁ hχ₁ χ₂ hχ₂ heq
        have hp : (![χ₁ u, χ₁ v, χ₁ w] : Fin 3 → Fin 3) = ![χ₂ u, χ₂ v, χ₂ w] := by
          have h1 := congrArg (fun p => (p.1 : Fin 3 → Fin 3)) heq
          exact h1
        have hrest : (fun x : R => χ₁ x.1) = fun x : R => χ₂ x.1 := congrArg Prod.snd heq
        funext x
        by_cases hx : x ∈ ({u, v, w} : Finset (Fin n))
        · simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact congrFun hp 0
          · exact congrFun hp 1
          · exact congrFun hp 2
        · exact congrFun hrest ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
      · intro ⟨π, g⟩ _
        let χ : Fin n → Fin 3 := fun x =>
          if x = u then π 0
          else if x = v then π 1
          else if x = w then π 2
          else if h : x ∈ R then g ⟨x, h⟩ else 0
        have hχu : χ u = π 0 := by simp [χ]
        have hχv : χ v = π 1 := by simp [χ, huv.symm]
        have hχw : χ w = π 2 := by simp [χ, huw.symm, hvw.symm]
        have hχR : ∀ x : R, χ x.1 = g x := by
          intro ⟨x, hx⟩
          have hnot : x ∉ ({u, v, w} : Finset (Fin n)) := (mem_filter.mp hx).2
          simp only [mem_insert, mem_singleton, not_or] at hnot
          simp [χ, hnot.1, hnot.2.1, hnot.2.2, hx]
        have hmem : χ ∈ (univ : Finset (Fin n → Fin 3)).filter fun χ => isR χ {u, v, w} := by
          refine mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩
          · obtain ⟨i, hi⟩ := π.surjective 0
            fin_cases i
            · exact ⟨u, by simp, by simpa [hχu] using hi⟩
            · exact ⟨v, by simp, by simpa [hχv] using hi⟩
            · exact ⟨w, by simp, by simpa [hχw] using hi⟩
          · obtain ⟨i, hi⟩ := π.surjective 1
            fin_cases i
            · exact ⟨u, by simp, by simpa [hχu] using hi⟩
            · exact ⟨v, by simp, by simpa [hχv] using hi⟩
            · exact ⟨w, by simp, by simpa [hχw] using hi⟩
          · obtain ⟨i, hi⟩ := π.surjective 2
            fin_cases i
            · exact ⟨u, by simp, by simpa [hχu] using hi⟩
            · exact ⟨v, by simp, by simpa [hχv] using hi⟩
            · exact ⟨w, by simp, by simpa [hχw] using hi⟩
        refine ⟨χ, hmem, Prod.ext ?_ (funext hχR)⟩
        apply Equiv.ext
        intro i
        fin_cases i
        · change χ u = π 0; exact hχu
        · change χ v = π 1; exact hχv
        · change χ w = π 2; exact hχw
    rw [hbij, card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_coe, hR_card]
    rfl
  -- Sum `#(H.edges.filter (isR χ))` over all `χ : Fin n → Fin 3`.
  have hsum : ∑ χ : Fin n → Fin 3, #(H.edges.filter fun e => isR χ e) =
      #H.edges * (6 * 3 ^ (n - 3)) := by
    have hL : ∑ χ : Fin n → Fin 3, #(H.edges.filter fun e => isR χ e) =
        ∑ χ : Fin n → Fin 3, ∑ e ∈ H.edges, if isR χ e then 1 else 0 :=
      sum_congr rfl fun χ _ => by rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    rw [hL, sum_comm]
    calc ∑ e ∈ H.edges, ∑ χ : Fin n → Fin 3, (if isR χ e then 1 else 0)
        = ∑ e ∈ H.edges, #((univ : Finset (Fin n → Fin 3)).filter fun χ => isR χ e) :=
          sum_congr rfl fun e _ => by rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      _ = ∑ _e ∈ H.edges, 6 * 3 ^ (n - 3) := sum_congr rfl hcount_e
      _ = #H.edges * (6 * 3 ^ (n - 3)) := by rw [sum_const, smul_eq_mul]
  have h9sum : ∑ _χ : Fin n → Fin 3, (2 * #H.edges) ≤
      ∑ χ : Fin n → Fin 3, (9 * #(H.edges.filter fun e => isR χ e)) := by
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, smul_eq_mul,
      ← mul_sum, hsum]
    have hpow : 3 ^ n = 27 * 3 ^ (n - 3) := by
      have : n = 3 + (n - 3) := by omega
      conv_lhs => rw [this, pow_add]
      norm_num
    rw [hpow]
    ring_nf
    exact le_rfl
  by_contra hall
  push Not at hall
  have hstrict : ∑ χ : Fin n → Fin 3, (9 * #(H.edges.filter fun e => isR χ e)) <
      ∑ _χ : Fin n → Fin 3, (2 * #H.edges) :=
    sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Fin n → Fin 3)) fun χ _ =>
      Nat.lt_of_not_ge (hall χ)
  omega

private lemma fin3_perm_cases (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 0 ∧ b = 2 ∧ c = 1) ∨
    (a = 1 ∧ b = 0 ∧ c = 2) ∨ (a = 1 ∧ b = 2 ∧ c = 0) ∨
    (a = 2 ∧ b = 0 ∧ c = 1) ∨ (a = 2 ∧ b = 1 ∧ c = 0) := by
  decide +revert

private lemma fin4_exists_third (i j : Fin 4) : ∃ l : Fin 4, l ≠ i ∧ l ≠ j := by
  fin_cases i <;> fin_cases j <;> first
    | exact ⟨2, by decide, by decide⟩
    | exact ⟨1, by decide, by decide⟩
    | exact ⟨0, by decide, by decide⟩

private lemma finset_triple_swap {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {a, c, b} := by
  ext x; simp only [mem_insert, mem_singleton]; tauto

private lemma finset_triple_rot {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {b, c, a} := by
  ext x; simp only [mem_insert, mem_singleton]; tauto

private lemma finset_triple_comm {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {b, a, c} := by
  ext x; simp only [mem_insert, mem_singleton]; tauto

private lemma finset_triple_rev {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {c, b, a} := by
  ext x; simp only [mem_insert, mem_singleton]; tauto

private lemma finset_triple_rot2 {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {c, a, b} := by
  ext x; simp only [mem_insert, mem_singleton]; tauto

private lemma finset_dup_left {α : Type*} [DecidableEq α] (a b : α) :
    ({a, b, a} : Finset α) = {a, b} := by
  ext x; simp only [mem_insert, mem_singleton]; tauto

private lemma finset_dup_right {α : Type*} [DecidableEq α] (a b : α) :
    ({a, b, b} : Finset α) = {a, b} := by
  ext x; simp only [mem_insert, mem_singleton]; tauto

private lemma wicket_embed_of_nine {n : ℕ} {H : UniformHypergraph 3 (Fin n)} {χ : Fin n → Fin 3}
    {x₁ y₁ z₁ z₃ x₂ y₁' y₂ z₂ x₁' : Fin n}
    (hx1 : χ x₁ = 0) (hx2 : χ x₂ = 0) (hx1' : χ x₁' = 0)
    (hy1 : χ y₁ = 1) (hy2 : χ y₂ = 1) (hy1' : χ y₁' = 1)
    (hz1 : χ z₁ = 2) (hz2 : χ z₂ = 2) (hz3 : χ z₃ = 2)
    (hx12 : x₁ ≠ x₂) (hx1'1 : x₁' ≠ x₁) (hx1'2 : x₁' ≠ x₂)
    (hy12 : y₁ ≠ y₂) (hy1'1 : y₁' ≠ y₁) (hy1'2 : y₁' ≠ y₂)
    (hz12 : z₁ ≠ z₂) (hz13 : z₁ ≠ z₃) (hz23 : z₂ ≠ z₃)
    (hr0 : ({x₁, y₁, z₁} : Finset (Fin n)) ∈ H.edges)
    (hr1 : ({x₂, y₁', z₃} : Finset (Fin n)) ∈ H.edges)
    (hr2 : ({x₁', y₂, z₂} : Finset (Fin n)) ∈ H.edges)
    (hc0 : ({x₁, y₂, z₃} : Finset (Fin n)) ∈ H.edges)
    (hc1 : ({x₂, y₁, z₂} : Finset (Fin n)) ∈ H.edges) :
    wicketHypergraph.Embeds H := by
  let φ : Fin 3 × Fin 3 → Fin n := fun p =>
    match p.1, p.2 with
    | 0, 0 => x₁
    | 0, 1 => y₁
    | 0, 2 => z₁
    | 1, 0 => z₃
    | 1, 1 => x₂
    | 1, 2 => y₁'
    | 2, 0 => y₂
    | 2, 1 => z₂
    | 2, 2 => x₁'
  rw [embeds_iff]
  refine ⟨φ, isEmbed_iff.mpr ⟨?_, isHom_iff.mpr ?_⟩⟩
  · have hcol : ∀ p : Fin 3 × Fin 3,
        χ (φ p) = match p.1, p.2 with
          | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2
          | 1, 0 => 2 | 1, 1 => 0 | 1, 2 => 1
          | 2, 0 => 1 | 2, 1 => 2 | 2, 2 => 0 := by
      rintro ⟨r, c⟩
      fin_cases r <;> fin_cases c <;> simp [φ, hx1, hx2, hx1', hy1, hy2, hy1', hz1, hz2, hz3]
    intro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ heq
    have hχ := congrArg χ heq
    rw [hcol, hcol] at hχ
    fin_cases r₁ <;> fin_cases c₁ <;> fin_cases r₂ <;> fin_cases c₂ <;>
      dsimp only [φ] at heq hχ <;>
      first
      | rfl
      | exact absurd hχ (by decide)
      | exact (hx12 heq).elim | exact (hx12 heq.symm).elim
      | exact (hx1'1 heq).elim | exact (hx1'1 heq.symm).elim
      | exact (hx1'2 heq).elim | exact (hx1'2 heq.symm).elim
      | exact (hy12 heq).elim | exact (hy12 heq.symm).elim
      | exact (hy1'1 heq).elim | exact (hy1'1 heq.symm).elim
      | exact (hy1'2 heq).elim | exact (hy1'2 heq.symm).elim
      | exact (hz12 heq).elim | exact (hz12 heq.symm).elim
      | exact (hz13 heq).elim | exact (hz13 heq.symm).elim
      | exact (hz23 heq).elim | exact (hz23 heq.symm).elim
  · intro e he
    rw [mem_edges_wicketHypergraph_iff] at he
    have himg_row : ∀ r : Fin 3, (rowEdge 3 r).image φ = {φ (r, 0), φ (r, 1), φ (r, 2)} := by
      intro r; ext u
      simp only [mem_image, mem_rowEdge_iff, mem_insert, mem_singleton]
      constructor
      · rintro ⟨⟨a, b⟩, ha, rfl⟩
        dsimp only at ha; subst ha
        fin_cases b <;> simp
      · rintro (rfl | rfl | rfl)
        · exact ⟨(r, 0), rfl, rfl⟩
        · exact ⟨(r, 1), rfl, rfl⟩
        · exact ⟨(r, 2), rfl, rfl⟩
    have himg_col : ∀ c : Fin 3, (colEdge 3 c).image φ = {φ (0, c), φ (1, c), φ (2, c)} := by
      intro c; ext u
      simp only [mem_image, mem_colEdge_iff, mem_insert, mem_singleton]
      constructor
      · rintro ⟨⟨a, b⟩, hb, rfl⟩
        dsimp only at hb; subst hb
        fin_cases a <;> simp
      · rintro (rfl | rfl | rfl)
        · exact ⟨(0, c), rfl, rfl⟩
        · exact ⟨(1, c), rfl, rfl⟩
        · exact ⟨(2, c), rfl, rfl⟩
    rcases he with ⟨r, rfl⟩ | rfl | rfl
    · rw [himg_row r]
      fin_cases r
      · exact hr0
      · simpa only [φ, finset_triple_rot z₃ x₂ y₁'] using hr1
      · simpa only [φ, finset_triple_rot2 y₂ z₂ x₁'] using hr2
    · rw [himg_col 0]
      simpa only [φ, finset_triple_swap x₁ z₃ y₂] using hc0
    · rw [himg_col 1]
      simpa only [φ, finset_triple_comm y₁ x₂ z₂] using hc1

/-- Steps 1–2 of Solymosi's Wicket Theorem: random `3`-coloring averaging plus
`SimpleGraph.triangle_removal` produces `Ω(n^3)` non-`S` triangle quadruples `Q`. -/
private theorem wicket_step12_quads {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (H : UniformHypergraph 3 (Fin n)) (hlin : H.IsLinear)
    (hn3 : 3 ≤ n) (hn_d1 : ⌈2 / SimpleGraph.triangleRemovalBound (ε / 9)⌉₊ + 1 ≤ n)
    (hcard : ε * (n : ℝ) ^ 2 ≤ (#H.edges : ℝ)) :
    ∃ (χ : Fin n → Fin 3),
      let S : Finset (Finset (Fin n)) := H.edges.filter fun e =>
        (∃ a ∈ e, χ a = 0) ∧ (∃ b ∈ e, χ b = 1) ∧ (∃ c ∈ e, χ c = 2)
      let Q : Finset (Fin n × Fin n × Fin n × Fin n) := univ.filter fun q =>
        χ q.1 = 0 ∧ χ q.2.1 = 1 ∧ χ q.2.2.1 = 0 ∧ χ q.2.2.2 = 1 ∧
        q.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧
        (∃ z₁ : Fin n, ({q.1, q.2.1, z₁} : Finset (Fin n)) ∈ S) ∧
        (∃ z : Fin n, ({q.1, q.2.2.2, z} : Finset (Fin n)) ∈ S ∧
          ({q.2.2.1, q.2.1, z} : Finset (Fin n)) ∈ S ∧
          ({q.1, q.2.1, z} : Finset (Fin n)) ∉ S)
      (∀ {a b c : Fin n}, χ a = 0 → χ b = 1 → ({a, b, c} : Finset (Fin n)) ∈ S → χ c = 2) ∧
      (SimpleGraph.triangleRemovalBound (ε / 9) / 2) * (n : ℝ) ^ 3 ≤ (#Q : ℝ) := by
  classical
  let ε₁ : ℝ := ε / 9
  have hε₁ : 0 < ε₁ := by positivity
  let δ₁ : ℝ := SimpleGraph.triangleRemovalBound ε₁
  have hδ₁ : 0 < δ₁ := SimpleGraph.triangleRemovalBound_pos hε₁
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  -- Step 1: Extract a `3`-partite subhypergraph `S ⊆ H.edges` with `#S ≥ (2 / 9) ε n^2`.
  obtain ⟨χ, hχ⟩ := exists_rainbow_subhypergraph hn3 H
  let S : Finset (Finset (Fin n)) := H.edges.filter fun e =>
    (∃ a ∈ e, χ a = 0) ∧ (∃ b ∈ e, χ b = 1) ∧ (∃ c ∈ e, χ c = 2)
  have hS_sub : S ⊆ H.edges := filter_subset _ _
  have hS_card : (2 / 9 : ℝ) * ε * (n : ℝ) ^ 2 ≤ (#S : ℝ) := by
    have h1 : (2 : ℝ) * (#H.edges : ℝ) ≤ 9 * (#S : ℝ) := by exact_mod_cast hχ
    linarith
  -- Every `e ∈ S` has 3 vertices of pairwise distinct `χ`-colors.
  have hS_rainbow : ∀ e ∈ S, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → χ u ≠ χ v := by
    intro e he u hu v hv huv hχeq
    obtain ⟨⟨a, ha, ha0⟩, ⟨b, hb, hb1⟩, ⟨c, hc, hc2⟩⟩ := (mem_filter.mp he).2
    have hc3 : #e = 3 := H.edge_card e (hS_sub he)
    have hab : a ≠ b := fun h => by subst h; simp [ha0] at hb1
    have hac : a ≠ c := fun h => by subst h; simp [ha0] at hc2
    have hbc : b ≠ c := fun h => by subst h; simp [hb1] at hc2
    have heq : e = {a, b, c} := by
      refine (eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc, hc3]
    rw [heq, mem_insert, mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first | exact huv rfl | simp [ha0, hb1, hc2] at hχeq
  -- Every `e ∈ S` is `{a, b, c}` with `χ a = 0, χ b = 1, χ c = 2`.
  have hS_triple : ∀ e ∈ S, ∃ a b c : Fin n,
      χ a = 0 ∧ χ b = 1 ∧ χ c = 2 ∧ e = {a, b, c} := by
    intro e he
    obtain ⟨⟨a, ha, ha0⟩, ⟨b, hb, hb1⟩, ⟨c, hc, hc2⟩⟩ := (mem_filter.mp he).2
    have hc3 : #e = 3 := H.edge_card e (hS_sub he)
    have hab : a ≠ b := fun h => by subst h; simp [ha0] at hb1
    have hac : a ≠ c := fun h => by subst h; simp [ha0] at hc2
    have hbc : b ≠ c := fun h => by subst h; simp [hb1] at hc2
    refine ⟨a, b, c, ha0, hb1, hc2, (eq_of_subset_of_card_le ?_ ?_).symm⟩
    · intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc, hc3]
  have hget2 : ∀ {a b c : Fin n}, χ a = 0 → χ b = 1 → ({a, b, c} : Finset (Fin n)) ∈ S →
      χ c = 2 := by
    intro a b c ha hb hs
    obtain ⟨u, v, w, hu, hv, hw, htr⟩ := hS_triple _ hs
    have hau : a = u := by
      have hm : a ∈ ({u, v, w} : Finset (Fin n)) := htr ▸ by simp
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · rfl
      · rw [ha] at hv; simp at hv
      · rw [ha] at hw; simp at hw
    have hbv : b = v := by
      have hm : b ∈ ({u, v, w} : Finset (Fin n)) := htr ▸ by simp
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · rw [hb] at hu; simp at hu
      · rfl
      · rw [hb] at hw; simp at hw
    have hcm : c ∈ ({u, v, w} : Finset (Fin n)) := htr ▸ by simp
    simp only [mem_insert, mem_singleton] at hcm
    rcases hcm with hcu | hcv | hcw
    · exfalso
      have hc3 := H.edge_card _ (hS_sub hs)
      rw [hcu, hau, finset_dup_left] at hc3
      have := card_le_two (a := u) (b := b); omega
    · exfalso
      have hc3 := H.edge_card _ (hS_sub hs)
      rw [hcv, hbv, finset_dup_right] at hc3
      have := card_le_two (a := a) (b := v); omega
    · exact hcw ▸ hw
  -- Step 2: Primal graph `G` of `S` and `SimpleGraph.triangle_removal`.
  let G : SimpleGraph (Fin n) :=
    { Adj := fun u v => u ≠ v ∧ ∃ e ∈ S, u ∈ e ∧ v ∈ e
      symm := ⟨fun _ _ ⟨hne, e, he, hu, hv⟩ => ⟨hne.symm, e, he, hv, hu⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩ }
  have hG_triangles : δ₁ * (n : ℝ) ^ 3 ≤ (#(G.cliqueFinset 3) : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hlt' : (#(G.cliqueFinset 3) : ℝ) <
        SimpleGraph.triangleRemovalBound ε₁ * (Fintype.card (Fin n) : ℝ) ^ 3 := by
      simpa only [Fintype.card_fin] using hlt
    obtain ⟨G', hle, _, hdel, hfree⟩ := SimpleGraph.triangle_removal hlt'
    -- Every `e ∈ S` contributes a distinct missing edge `s(u, v) ∈ G.edgeFinset \ G'.edgeFinset`!
    have hmiss : ∀ e ∈ S, ∃ p ∈ G.edgeFinset \ G'.edgeFinset,
        ∃ u v : Fin n, p = s(u, v) ∧ u ∈ e ∧ v ∈ e ∧ u ≠ v := by
      intro e he
      obtain ⟨a, b, c, ha0, hb1, hc2, rfl⟩ := hS_triple e he
      have hab : a ≠ b := fun h => by subst h; simp [ha0] at hb1
      have hac : a ≠ c := fun h => by subst h; simp [ha0] at hc2
      have hbc : b ≠ c := fun h => by subst h; simp [hb1] at hc2
      have hnot3 : ¬(G'.Adj a b ∧ G'.Adj a c ∧ G'.Adj b c) := by
        rintro ⟨h1, h2, h3⟩
        exact hfree ({a, b, c} : Finset (Fin n)) (by
          refine ⟨?_, by rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]⟩
          intro x hx y hy hxy
          simp only [mem_coe, mem_insert, mem_singleton] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
            first | exact (hxy rfl).elim | exact h1 | exact h1.symm | exact h2 | exact h2.symm
                  | exact h3 | exact h3.symm)
      by_cases h1 : G'.Adj a b
      · by_cases h2 : G'.Adj a c
        · have h3 : ¬G'.Adj b c := fun h => hnot3 ⟨h1, h2, h⟩
          exact ⟨s(b, c), mem_sdiff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr
              ⟨hbc, {a, b, c}, he, by simp, by simp⟩,
              fun hm => h3 (SimpleGraph.mem_edgeFinset.mp hm)⟩,
            b, c, rfl, by simp, by simp, hbc⟩
        · exact ⟨s(a, c), mem_sdiff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr
              ⟨hac, {a, b, c}, he, by simp, by simp⟩,
              fun hm => h2 (SimpleGraph.mem_edgeFinset.mp hm)⟩,
            a, c, rfl, by simp, by simp, hac⟩
      · exact ⟨s(a, b), mem_sdiff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr
            ⟨hab, {a, b, c}, he, by simp, by simp⟩,
            fun hm => h1 (SimpleGraph.mem_edgeFinset.mp hm)⟩,
          a, b, rfl, by simp, by simp, hab⟩
    have hS_le_del : #S ≤ #(G.edgeFinset \ G'.edgeFinset) := by
      refine card_le_card_of_injOn
        (fun e => if h : e ∈ S then (hmiss e h).choose else s(⟨0, by omega⟩, ⟨0, by omega⟩))
        ?_ ?_
      · intro e he
        rw [mem_coe] at he ⊢
        dsimp only
        simp only [he, ↓reduceDIte]
        exact (hmiss e he).choose_spec.1
      · intro e₁ he₁ e₂ he₂ heq
        rw [mem_coe] at he₁ he₂
        dsimp only at heq
        simp only [he₁, he₂, ↓reduceDIte] at heq
        obtain ⟨_, u₁, v₁, hp1, hu1, hv1, hne1⟩ := (hmiss e₁ he₁).choose_spec
        obtain ⟨_, u₂, v₂, hp2, hu2, hv2, hne2⟩ := (hmiss e₂ he₂).choose_spec
        have hsym : s(u₁, v₁) = s(u₂, v₂) := hp1.symm.trans (heq.trans hp2)
        rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hlin.eq_of_mem_of_ne hne1 (hS_sub he₁) (hS_sub he₂) hu1 hv1 hu2 hv2
        · exact hlin.eq_of_mem_of_ne hne1 (hS_sub he₁) (hS_sub he₂) hu1 hv1 hv2 hu2
    have hsub_e : G'.edgeFinset ⊆ G.edgeFinset := SimpleGraph.edgeFinset_mono hle
    have hdiff : (#G.edgeFinset - #G'.edgeFinset : ℝ) = (#(G.edgeFinset \ G'.edgeFinset) : ℝ) := by
      rw [card_sdiff_of_subset hsub_e, Nat.cast_sub (card_le_card hsub_e)]
    rw [hdiff, Fintype.card_fin] at hdel
    have hS_real : (#S : ℝ) ≤ (#(G.edgeFinset \ G'.edgeFinset) : ℝ) := by exact_mod_cast hS_le_del
    have hε_lt : ε₁ * ((n ^ 2 : ℕ) : ℝ) < (2 / 9 : ℝ) * ε * (n : ℝ) ^ 2 := by
      push_cast; dsimp only [ε₁]; nlinarith [sq_pos_of_pos hn_pos]
    linarith
  -- Define the family `Q` of non-`S` triangle quadruples `(x₁, y₁, x₂, y₂)`.
  let Q : Finset (Fin n × Fin n × Fin n × Fin n) := univ.filter fun q =>
    χ q.1 = 0 ∧ χ q.2.1 = 1 ∧ χ q.2.2.1 = 0 ∧ χ q.2.2.2 = 1 ∧
    q.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧
    (∃ z₁ : Fin n, ({q.1, q.2.1, z₁} : Finset (Fin n)) ∈ S) ∧
    (∃ z : Fin n, ({q.1, q.2.2.2, z} : Finset (Fin n)) ∈ S ∧
      ({q.2.2.1, q.2.1, z} : Finset (Fin n)) ∈ S ∧
      ({q.1, q.2.1, z} : Finset (Fin n)) ∉ S)
  -- Inject non-`S` triangles `T_non := G.cliqueFinset 3 \ S` into `Q`.
  have hQ_card : (δ₁ / 2) * (n : ℝ) ^ 3 ≤ (#Q : ℝ) := by
    let Tnon := G.cliqueFinset 3 \ S
    have hTnon_ge : (δ₁ / 2) * (n : ℝ) ^ 3 ≤ (#Tnon : ℝ) := by
      have hcard_sdiff : #(G.cliqueFinset 3) - #S ≤ #Tnon := by
        have := card_sdiff_add_card_inter (G.cliqueFinset 3) S
        have hle : #(G.cliqueFinset 3 ∩ S) ≤ #S := card_le_card inter_subset_right
        dsimp only [Tnon]
        omega
      have hS_le_n2 : (#S : ℝ) ≤ (n : ℝ) ^ 2 := by
        have hst := hlin.mul_card_edges_le_card_mul_pred
        rw [Fintype.card_fin] at hst
        have hle_H : #S ≤ #H.edges := card_le_card hS_sub
        have hle : #S ≤ n * n := by
          have : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
          omega
        have : (#S : ℝ) ≤ (n : ℝ) * (n : ℝ) := by exact_mod_cast hle
        linarith [sq (n : ℝ)]
      have hnd1 : 2 / δ₁ ≤ (n : ℝ) := by
        have h1 : (⌈2 / δ₁⌉₊ : ℝ) ≤ (n : ℝ) := by
          dsimp only [δ₁, ε₁]
          exact_mod_cast (by omega : ⌈2 / SimpleGraph.triangleRemovalBound (ε / 9)⌉₊ ≤ n)
        exact (Nat.le_ceil _).trans h1
      have hn2_le : (n : ℝ) ^ 2 ≤ (δ₁ / 2) * (n : ℝ) ^ 3 := by
        have h1 : 2 ≤ (n : ℝ) * δ₁ := (div_le_iff₀ hδ₁).mp hnd1
        nlinarith [sq_pos_of_pos hn_pos]
      have hreal : (#(G.cliqueFinset 3) : ℝ) - (#S : ℝ) ≤ (#Tnon : ℝ) := by
        by_cases hle : #S ≤ #(G.cliqueFinset 3)
        · rw [← Nat.cast_sub hle]; exact_mod_cast hcard_sdiff
        · have : (#(G.cliqueFinset 3) : ℝ) ≤ (#S : ℝ) := by exact_mod_cast (by omega : _ ≤ _)
          linarith [Nat.cast_nonneg (α := ℝ) #Tnon]
      linarith
    have hq_of_t : ∀ t ∈ Tnon, ∃ q ∈ Q,
        ∃ z : Fin n, t = {q.1, q.2.1, z} ∧
          ({q.1, q.2.2.2, z} : Finset (Fin n)) ∈ S ∧
          ({q.2.2.1, q.2.1, z} : Finset (Fin n)) ∈ S := by
      intro t ht
      obtain ⟨ht_cl, ht_nS⟩ := mem_sdiff.mp ht
      obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := SimpleGraph.is3Clique_iff.mp
        (SimpleGraph.mem_cliqueFinset_iff.mp ht_cl)
      -- Each edge of `{u, v, w}` crosses distinct `χ`-colors, so `{χ u, χ v, χ w} = Fin 3`.
      have hχ_adj : ∀ {a b : Fin n}, G.Adj a b → χ a ≠ χ b := by
        rintro a b ⟨hne, e, he, ha, hb⟩
        exact hS_rainbow e he a ha b hb hne
      have hχuv : χ u ≠ χ v := hχ_adj huv
      have hχuw : χ u ≠ χ w := hχ_adj huw
      have hχvw : χ v ≠ χ w := hχ_adj hvw
      have hperm : ∃ x₁ y₁ z : Fin n,
          χ x₁ = 0 ∧ χ y₁ = 1 ∧ χ z = 2 ∧
          ({u, v, w} : Finset (Fin n)) = {x₁, y₁, z} ∧
          G.Adj x₁ y₁ ∧ G.Adj x₁ z ∧ G.Adj y₁ z := by
        rcases fin3_perm_cases (χ u) (χ v) (χ w) hχuv hχuw hχvw with
          ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
          ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
        · exact ⟨u, v, w, h0, h1, h2, rfl, huv, huw, hvw⟩
        · exact ⟨u, w, v, h0, h2, h1, finset_triple_swap u v w, huw, huv, hvw.symm⟩
        · exact ⟨v, u, w, h1, h0, h2, finset_triple_comm u v w, huv.symm, hvw, huw⟩
        · exact ⟨w, u, v, h2, h0, h1, finset_triple_rot2 u v w, huw.symm, hvw.symm, huv⟩
        · exact ⟨v, w, u, h1, h2, h0, finset_triple_rot u v w, hvw, huv.symm, huw.symm⟩
        · exact ⟨w, v, u, h2, h1, h0, finset_triple_rev u v w, hvw.symm, huw.symm, huv.symm⟩
      obtain ⟨x₁, y₁, z, hx1, hy1, hz, hteq, hxy, hxz, hyz⟩ := hperm
      obtain ⟨-, e12, he12, hx_e12, hy_e12⟩ := hxy
      obtain ⟨-, e13, he13, hx_e13, hz_e13⟩ := hxz
      obtain ⟨-, e23, he23, hy_e23, hz_e23⟩ := hyz
      obtain ⟨a12, b12, z₁, ha12, hb12, hz1, he12_eq⟩ := hS_triple e12 he12
      obtain ⟨a13, y₂, c13, ha13, hy2, hc13, he13_eq⟩ := hS_triple e13 he13
      obtain ⟨x₂, b23, c23, hx2, hb23, hc23, he23_eq⟩ := hS_triple e23 he23
      have hax12 : a12 = x₁ := by
        rw [he12_eq, mem_insert, mem_insert, mem_singleton] at hx_e12
        rcases hx_e12 with rfl | rfl | rfl <;> first | rfl | simp [hb12, hz1] at hx1
      have hby12 : b12 = y₁ := by
        rw [he12_eq, mem_insert, mem_insert, mem_singleton] at hy_e12
        rcases hy_e12 with rfl | rfl | rfl <;> first | rfl | simp [ha12, hz1] at hy1
      have hax13 : a13 = x₁ := by
        rw [he13_eq, mem_insert, mem_insert, mem_singleton] at hx_e13
        rcases hx_e13 with rfl | rfl | rfl <;> first | rfl | simp [hy2, hc13] at hx1
      have hcz13 : c13 = z := by
        rw [he13_eq, mem_insert, mem_insert, mem_singleton] at hz_e13
        rcases hz_e13 with rfl | rfl | rfl <;> first | rfl | simp [ha13, hy2] at hz
      have hby23 : b23 = y₁ := by
        rw [he23_eq, mem_insert, mem_insert, mem_singleton] at hy_e23
        rcases hy_e23 with rfl | rfl | rfl <;> first | rfl | simp [hx2, hc23] at hy1
      have hcz23 : c23 = z := by
        rw [he23_eq, mem_insert, mem_insert, mem_singleton] at hz_e23
        rcases hz_e23 with rfl | rfl | rfl <;> first | rfl | simp [hx2, hb23] at hz
      rw [hax12, hby12] at he12_eq
      rw [hax13, hcz13] at he13_eq
      rw [hby23, hcz23] at he23_eq
      rw [he12_eq] at he12
      rw [he13_eq] at he13
      rw [he23_eq] at he23
      have hnot_in : ({x₁, y₁, z} : Finset (Fin n)) ∉ S := hteq ▸ ht_nS
      have hx12 : x₁ ≠ x₂ := fun h => hnot_in (h ▸ he23)
      have hy12 : y₁ ≠ y₂ := fun h => hnot_in (h ▸ he13)
      refine ⟨(x₁, y₁, x₂, y₂), mem_filter.mpr ⟨mem_univ _, hx1, hy1, hx2, hy2, hx12, hy12,
        ⟨z₁, he12⟩, ⟨z, he13, he23, hnot_in⟩⟩, z, hteq, he13, he23⟩
    have hle_Q : #Tnon ≤ #Q := by
      refine card_le_card_of_injOn
        (fun t => if h : t ∈ Tnon then (hq_of_t t h).choose else
          (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩))
        ?_ ?_
      · intro t ht
        rw [mem_coe] at ht ⊢
        dsimp only
        simp only [ht, ↓reduceDIte]
        exact (hq_of_t t ht).choose_spec.1
      · intro t₁ ht₁ t₂ ht₂ heq
        rw [mem_coe] at ht₁ ht₂
        dsimp only at heq
        simp only [ht₁, ht₂, ↓reduceDIte] at heq
        obtain ⟨hq1, z₁, ht1, he13_1, _⟩ := (hq_of_t t₁ ht₁).choose_spec
        obtain ⟨_, z₂, ht2, he13_2, _⟩ := (hq_of_t t₂ ht₂).choose_spec
        rw [← heq] at ht2 he13_2
        set q := (hq_of_t t₁ ht₁).choose
        have hq_spec := (mem_filter.mp hq1).2
        have hne : q.1 ≠ q.2.2.2 := fun h => by
          have := congrArg χ h; rw [hq_spec.1, hq_spec.2.2.2.1] at this; simp at this
        have hed_eq : ({q.1, q.2.2.2, z₁} : Finset (Fin n)) = {q.1, q.2.2.2, z₂} :=
          hlin.eq_of_mem_of_ne hne (hS_sub he13_1) (hS_sub he13_2)
            (by simp) (by simp) (by simp) (by simp)
        have hz1_mem : z₁ ∈ ({q.1, q.2.2.2, z₂} : Finset (Fin n)) := by rw [← hed_eq]; simp
        have hz1_2 : χ z₁ = 2 := hget2 hq_spec.1 hq_spec.2.2.2.1 he13_1
        have hz_eq : z₁ = z₂ := by
          simp only [mem_insert, mem_singleton] at hz1_mem
          rcases hz1_mem with rfl | rfl | rfl
          · exfalso; rw [hq_spec.1] at hz1_2; simp at hz1_2
          · exfalso; rw [hq_spec.2.2.2.1] at hz1_2; simp at hz1_2
          · rfl
        rw [ht1, ht2, hz_eq]
    exact hTnon_ge.trans (by exact_mod_cast hle_Q)
  exact ⟨χ, hget2, hQ_card⟩

/-- Steps 3–4 of Solymosi's Wicket Theorem: from `Ω(n^3)` non-`S` triangle quadruples `Q`,
applying `k4_removal_lemma` to the auxiliary `4`-partite `3`-graph produces a non-degenerate
`K₄⁽³⁾` copy and hence a `9`-vertex embedding of `wicketHypergraph` into `H`. -/
private theorem wicket_of_quads {n : ℕ} (H : UniformHypergraph 3 (Fin n)) (hlin : H.IsLinear)
    (χ : Fin n → Fin 3) (S : Finset (Finset (Fin n))) (hS_sub : S ⊆ H.edges)
    (hget2 : ∀ {a b c : Fin n}, χ a = 0 → χ b = 1 → ({a, b, c} : Finset (Fin n)) ∈ S → χ c = 2)
    {δ₁ δ₂ : ℝ} {N_rem : ℕ} (hδ₂ : 0 < δ₂)
    (hrem : ∀ (V : Type) [Fintype V] [DecidableEq V] (ℋ : Colored3Graph Bool V),
      N_rem ≤ Fintype.card V →
      (ℋ.inducedCopyCount k4Pattern : ℝ) < δ₂ * (Fintype.card V : ℝ) ^ 4 →
      ∃ ℋ' : Colored3Graph Bool V,
        (∀ s, ℋ'.color s = true → ℋ.color s = true) ∧
        (#(univ.filter fun s : Set.powersetCard V 3 =>
          ℋ.color s = true ∧ ℋ'.color s = false) : ℝ) <
          (δ₁ / 256) * (Fintype.card V : ℝ) ^ 3 ∧
        ℋ'.inducedCopyCount k4Pattern = 0)
    (hn3 : 3 ≤ n) (hn_rem : N_rem ≤ n) (hn_d2 : ⌈24 / (256 * δ₂)⌉₊ + 1 ≤ n)
    (hn_pos : (0 : ℝ) < n)
    (Q : Finset (Fin n × Fin n × Fin n × Fin n))
    (hQ_mem : ∀ q, q ∈ Q ↔
      χ q.1 = 0 ∧ χ q.2.1 = 1 ∧ χ q.2.2.1 = 0 ∧ χ q.2.2.2 = 1 ∧
      q.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧
      (∃ z₁ : Fin n, ({q.1, q.2.1, z₁} : Finset (Fin n)) ∈ S) ∧
      (∃ z : Fin n, ({q.1, q.2.2.2, z} : Finset (Fin n)) ∈ S ∧
        ({q.2.2.1, q.2.1, z} : Finset (Fin n)) ∈ S ∧
        ({q.1, q.2.1, z} : Finset (Fin n)) ∉ S))
    (hQ_card : (δ₁ / 2) * (n : ℝ) ^ 3 ≤ (#Q : ℝ)) :
    wicketHypergraph.Embeds H := by
  let ε₂ : ℝ := δ₁ / 256
  -- Step 3: Auxiliary `4`-partite `Colored3Graph Bool (Fin 4 × Fin n)`.
  let tet (q : Fin n × Fin n × Fin n × Fin n) : Finset (Fin 4 × Fin n) :=
    {(0, q.1), (1, q.2.1), (2, q.2.2.1), (3, q.2.2.2)}
  let ℋ : Colored3Graph Bool (Fin 4 × Fin n) :=
    ⟨fun s => decide (∃ q ∈ Q, s.1 ⊆ tet q)⟩
  -- Helper: in `S`, any pair of distinct vertices in `{x, y, z} ∈ S` uniquely determines the 3rd.
  have hS_third_uniq : ∀ {a b c c' : Fin n}, a ≠ b →
      ({a, b, c} : Finset (Fin n)) ∈ S → ({a, b, c'} : Finset (Fin n)) ∈ S → c = c' := by
    intro a b c c' hab h1 h2
    have heq : ({a, b, c} : Finset (Fin n)) = {a, b, c'} :=
      hlin.eq_of_mem_of_ne hab (hS_sub h1) (hS_sub h2)
        (by simp) (by simp) (by simp) (by simp)
    have hc_mem : c ∈ ({a, b, c'} : Finset (Fin n)) := by rw [← heq]; simp
    have hc_ne_a : c ≠ a := by
      intro h; subst h
      have hc3 := H.edge_card _ (hS_sub h1)
      rw [finset_dup_left] at hc3
      have := card_le_two (a := c) (b := b); omega
    have hc_ne_b : c ≠ b := by
      intro h; subst h
      have hc3 := H.edge_card _ (hS_sub h1)
      rw [finset_dup_right] at hc3
      have := card_le_two (a := a) (b := c); omega
    simp only [mem_insert, mem_singleton] at hc_mem
    rcases hc_mem with rfl | rfl | rfl
    · exact (hc_ne_a rfl).elim
    · exact (hc_ne_b rfl).elim
    · rfl
  -- Every `3`-element subset `s ⊆ tet q ∩ tet q'` forces `q = q'`!
  have htet_uniq : ∀ {q q' : Fin n × Fin n × Fin n × Fin n}, q ∈ Q → q' ∈ Q →
      ∀ s : Set.powersetCard (Fin 4 × Fin n) 3, s.1 ⊆ tet q → s.1 ⊆ tet q' → q = q' := by
    intro q q' hq hq' s hsq hsq'
    -- Since `#s.1 = 3` and `s.1 ⊆ tet q`, `s.1` contains at least 3 of the 4 vertices of `tet q`.
    have h4 : #(tet q) = 4 := by
      dsimp only [tet]
      rw [card_insert_of_notMem (by simp), card_insert_of_notMem (by simp), card_pair (by simp)]
    have hmiss : (0, q.1) ∉ s.1 ∨ (1, q.2.1) ∉ s.1 ∨ (2, q.2.2.1) ∉ s.1 ∨ (3, q.2.2.2) ∉ s.1 := by
      by_contra hall
      push Not at hall
      have hsub : tet q ⊆ s.1 := by
        intro p hp; simp only [tet, mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> tauto
      have := card_le_card hsub
      rw [h4, s.2] at this
      omega
    have hother : ∀ a : Fin 4 × Fin n, a ∈ tet q → a ∉ s.1 →
        ∀ b ∈ tet q, b ≠ a → b ∈ s.1 := by
      intro a ha hna b hb hba
      by_contra hnb
      have hsub : s.1 ⊆ ((tet q).erase a).erase b := fun x hx =>
        mem_erase.mpr ⟨fun h => hnb (h ▸ hx), mem_erase.mpr ⟨fun h => hna (h ▸ hx), hsq hx⟩⟩
      have hcard := card_le_card hsub
      rw [card_erase_of_mem (mem_erase.mpr ⟨hba, hb⟩), card_erase_of_mem ha, h4, s.2] at hcard
      omega
    have hcoord : ∀ {i : Fin 4} {u v : Fin n},
        (i, u) ∈ tet q' → (i = 0 → v = q'.1) ∧ (i = 1 → v = q'.2.1) ∧
          (i = 2 → v = q'.2.2.1) ∧ (i = 3 → v = q'.2.2.2) → u = v := by
      intro i u v hm hv
      simp only [tet, mem_insert, mem_singleton, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hv.1 rfl).symm
      · exact (hv.2.1 rfl).symm
      · exact (hv.2.2.1 rfl).symm
      · exact (hv.2.2.2 rfl).symm
    obtain ⟨hq1, hq2, hq3, hq4, -, -, -, z, hz13, hz23, -⟩ := (hQ_mem q).mp hq
    obtain ⟨hq1', hq2', hq3', hq4', -, -, -, z', hz13', hz23', -⟩ := (hQ_mem q').mp hq'
    have hne_01 : ∀ u v : Fin n, χ u = 0 → χ v = 1 → u ≠ v := fun u v hu hv h => by
      subst h; rw [hu] at hv; simp at hv
    have hne_02 : ∀ u v : Fin n, χ u = 0 → χ v = 2 → u ≠ v := fun u v hu hv h => by
      subst h; rw [hu] at hv; simp at hv
    have hne_12 : ∀ u v : Fin n, χ u = 1 → χ v = 2 → u ≠ v := fun u v hu hv h => by
      subst h; rw [hu] at hv; simp at hv
    have hz_col : χ z = 2 := hget2 hq1 hq4 hz13
    have hswap3 : ∀ {a b c : Fin n},
        ({a, b, c} : Finset (Fin n)) = {a, c, b} := fun {a b c} => finset_triple_swap a b c
    have hrot3 : ∀ {a b c : Fin n},
        ({a, b, c} : Finset (Fin n)) = {b, c, a} := fun {a b c} => finset_triple_rot a b c
    rcases hmiss with hm0 | hm1 | hm2 | hm3
    · have e1 : q.2.1 = q'.2.1 :=
        hcoord (hsq' (hother (0, q.1) (by simp [tet]) hm0 (1, q.2.1) (by simp [tet]) (by simp)))
          ⟨by simp, fun _ => rfl, by simp, by simp⟩
      have e2 : q.2.2.1 = q'.2.2.1 :=
        hcoord (hsq' (hother (0, q.1) (by simp [tet]) hm0 (2, q.2.2.1) (by simp [tet]) (by simp)))
          ⟨by simp, by simp, fun _ => rfl, by simp⟩
      have e3 : q.2.2.2 = q'.2.2.2 :=
        hcoord (hsq' (hother (0, q.1) (by simp [tet]) hm0 (3, q.2.2.2) (by simp [tet]) (by simp)))
          ⟨by simp, by simp, by simp, fun _ => rfl⟩
      have hz_eq : z = z' := hS_third_uniq (hne_01 _ _ hq3 hq2) hz23 (e1 ▸ e2 ▸ hz23')
      have e0 : q.1 = q'.1 := by
        rw [hrot3] at hz13 hz13'
        exact hS_third_uniq (hne_12 _ _ hq4 hz_col) hz13 (e3 ▸ hz_eq ▸ hz13')
      exact Prod.ext e0 (Prod.ext e1 (Prod.ext e2 e3))
    · have e0 : q.1 = q'.1 :=
        hcoord (hsq' (hother (1, q.2.1) (by simp [tet]) hm1 (0, q.1) (by simp [tet]) (by simp)))
          ⟨fun _ => rfl, by simp, by simp, by simp⟩
      have e2 : q.2.2.1 = q'.2.2.1 :=
        hcoord (hsq' (hother (1, q.2.1) (by simp [tet]) hm1 (2, q.2.2.1) (by simp [tet]) (by simp)))
          ⟨by simp, by simp, fun _ => rfl, by simp⟩
      have e3 : q.2.2.2 = q'.2.2.2 :=
        hcoord (hsq' (hother (1, q.2.1) (by simp [tet]) hm1 (3, q.2.2.2) (by simp [tet]) (by simp)))
          ⟨by simp, by simp, by simp, fun _ => rfl⟩
      have hz_eq : z = z' := hS_third_uniq (hne_01 _ _ hq1 hq4) hz13 (e0 ▸ e3 ▸ hz13')
      have e1 : q.2.1 = q'.2.1 := by
        rw [hswap3] at hz23 hz23'
        exact hS_third_uniq (hne_02 _ _ hq3 hz_col) hz23 (e2 ▸ hz_eq ▸ hz23')
      exact Prod.ext e0 (Prod.ext e1 (Prod.ext e2 e3))
    · have e0 : q.1 = q'.1 :=
        hcoord (hsq' (hother (2, q.2.2.1) (by simp [tet]) hm2 (0, q.1) (by simp [tet]) (by simp)))
          ⟨fun _ => rfl, by simp, by simp, by simp⟩
      have e1 : q.2.1 = q'.2.1 :=
        hcoord (hsq' (hother (2, q.2.2.1) (by simp [tet]) hm2 (1, q.2.1) (by simp [tet]) (by simp)))
          ⟨by simp, fun _ => rfl, by simp, by simp⟩
      have e3 : q.2.2.2 = q'.2.2.2 :=
        hcoord (hsq' (hother (2, q.2.2.1) (by simp [tet]) hm2 (3, q.2.2.2) (by simp [tet])
          (by simp)))
          ⟨by simp, by simp, by simp, fun _ => rfl⟩
      have hz_eq : z = z' := hS_third_uniq (hne_01 _ _ hq1 hq4) hz13 (e0 ▸ e3 ▸ hz13')
      have e2 : q.2.2.1 = q'.2.2.1 := by
        rw [hrot3] at hz23 hz23'
        exact hS_third_uniq (hne_12 _ _ hq2 hz_col) hz23 (e1 ▸ hz_eq ▸ hz23')
      exact Prod.ext e0 (Prod.ext e1 (Prod.ext e2 e3))
    · have e0 : q.1 = q'.1 :=
        hcoord (hsq' (hother (3, q.2.2.2) (by simp [tet]) hm3 (0, q.1) (by simp [tet]) (by simp)))
          ⟨fun _ => rfl, by simp, by simp, by simp⟩
      have e1 : q.2.1 = q'.2.1 :=
        hcoord (hsq' (hother (3, q.2.2.2) (by simp [tet]) hm3 (1, q.2.1) (by simp [tet]) (by simp)))
          ⟨by simp, fun _ => rfl, by simp, by simp⟩
      have e2 : q.2.2.1 = q'.2.2.1 :=
        hcoord (hsq' (hother (3, q.2.2.2) (by simp [tet]) hm3 (2, q.2.2.1) (by simp [tet])
          (by simp)))
          ⟨by simp, by simp, fun _ => rfl, by simp⟩
      have hz_eq : z = z' := hS_third_uniq (hne_01 _ _ hq3 hq2) hz23 (e1 ▸ e2 ▸ hz23')
      have e3 : q.2.2.2 = q'.2.2.2 := by
        rw [hswap3] at hz13 hz13'
        exact hS_third_uniq (hne_02 _ _ hq1 hz_col) hz13 (e0 ▸ hz_eq ▸ hz13')
      exact Prod.ext e0 (Prod.ext e1 (Prod.ext e2 e3))
  -- Apply `k4_removal_lemma` to `ℋ` on `Fin 4 × Fin n`.
  have hK4_lb : δ₂ * (Fintype.card (Fin 4 × Fin n) : ℝ) ^ 4 ≤
      (ℋ.inducedCopyCount k4Pattern : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hV_ge : N_rem ≤ Fintype.card (Fin 4 × Fin n) := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega
    obtain ⟨ℋ', hsub', hdel', hfree'⟩ := hrem (Fin 4 × Fin n) ℋ hV_ge hlt
    -- Every `q ∈ Q` must have at least one face deleted in `ℋ'`.
    have hdel_q : ∀ q ∈ Q, ∃ s : Set.powersetCard (Fin 4 × Fin n) 3,
        s.1 ⊆ tet q ∧ ℋ.color s = true ∧ ℋ'.color s = false := by
      intro q hq
      by_contra hnone
      push Not at hnone
      let f0 : Fin 4 ↪ Fin 4 × Fin n :=
        ⟨fun i => match i with
          | 0 => (0, q.1)
          | 1 => (1, q.2.1)
          | 2 => (2, q.2.2.1)
          | 3 => (3, q.2.2.2),
         fun a b hab => by fin_cases a <;> fin_cases b <;> simp at hab ⊢⟩
      let f : Fin k4Pattern.k ↪ Fin 4 × Fin n := f0
      have hcopy : ℋ'.IsInducedCopy k4Pattern f := by
        rw [Colored3Graph.isInducedCopy_iff]
        intro s
        have hsub_tet : (Set.powersetCard.map 3 f s).1 ⊆ tet q := by
          intro p hp
          obtain ⟨i, -, rfl⟩ := mem_map.mp hp
          change f0.toFun i ∈ tet q
          fin_cases i <;> simp [f0, tet]
        have hℋ_true : ℋ.color (Set.powersetCard.map 3 f s) = true :=
          decide_eq_true ⟨q, hq, hsub_tet⟩
        have hnot_f := hnone (Set.powersetCard.map 3 f s) hsub_tet hℋ_true
        have hℋ'_true : ℋ'.color (Set.powersetCard.map 3 f s) = true := by
          cases hc : ℋ'.color (Set.powersetCard.map 3 f s)
          · exact (hnot_f hc).elim
          · rfl
        rw [hℋ'_true]
        exact (Colored3Graph.color_const true s).symm
      have hpos : 0 < ℋ'.inducedCopyCount k4Pattern :=
        (Colored3Graph.inducedCopyCount_pos_iff _ _).mpr ⟨f, hcopy⟩
      omega
    have hQ_le_del : #Q ≤ #(univ.filter fun s : Set.powersetCard (Fin 4 × Fin n) 3 =>
        ℋ.color s = true ∧ ℋ'.color s = false) := by
      let s0 : Set.powersetCard (Fin 4 × Fin n) 3 :=
        Set.powersetCard.ofCard (s := {((0 : Fin 4), (⟨0, by omega⟩ : Fin n)),
          (1, ⟨0, by omega⟩), (2, ⟨0, by omega⟩)})
          (by rw [card_insert_of_notMem (by simp), card_pair (by simp)])
      refine card_le_card_of_injOn
        (fun q => if h : q ∈ Q then (hdel_q q h).choose else s0) ?_ ?_
      · intro q hq
        rw [mem_coe] at hq ⊢
        dsimp only
        simp only [hq, ↓reduceDIte]
        exact mem_filter.mpr ⟨mem_univ _, (hdel_q q hq).choose_spec.2⟩
      · intro q₁ hq₁ q₂ hq₂ heq
        rw [mem_coe] at hq₁ hq₂
        dsimp only at heq
        simp only [hq₁, hq₂, ↓reduceDIte] at heq
        have h1 := (hdel_q q₁ hq₁).choose_spec.1
        have h2 := (hdel_q q₂ hq₂).choose_spec.1
        rw [← heq] at h2
        exact htet_uniq hq₁ hq₂ _ h1 h2
    have hdel_real : (#Q : ℝ) ≤ (#(univ.filter fun s : Set.powersetCard (Fin 4 × Fin n) 3 =>
        ℋ.color s = true ∧ ℋ'.color s = false) : ℝ) := by exact_mod_cast hQ_le_del
    have hcard4n : (Fintype.card (Fin 4 × Fin n) : ℝ) = 4 * (n : ℝ) := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; push_cast; ring
    rw [hcard4n] at hdel'
    have hε2_lt : ε₂ * (4 * (n : ℝ)) ^ 3 < (δ₁ / 2) * (n : ℝ) ^ 3 := by
      dsimp only [ε₂]
      have : 0 < (n : ℝ) ^ 3 := pow_pos hn_pos 3
      nlinarith
    linarith
  -- Step 4: Count degenerate induced `K₄⁽³⁾` copies (`z₂ = z₃`, at most `24 n^3`) and extract a
  -- non-degenerate copy yielding `wicketHypergraph.Embeds H`!
  -- Every induced `K₄⁽³⁾` copy `f : Fin 4 ↪ Fin 4 × Fin n` has `i ↦ (f i).1` bijective.
  have hcopy_bij : ∀ f ∈ ℋ.inducedCopies k4Pattern,
      Bijective (fun i : Fin 4 => (f i).1) := by
    intro f hf
    have hcopy := (Colored3Graph.mem_inducedCopies _ _ _).mp hf
    refine Finite.injective_iff_bijective.mp fun i j hij => ?_
    by_contra hne
    -- Pick a 3rd index `l ∉ {i, j}` so `{i, j, l}` has cardinality 3.
    obtain ⟨l, hli, hlj⟩ := fin4_exists_third i j
    let s : Set.powersetCard (Fin 4) 3 := Set.powersetCard.ofCard (s := {i, j, l}) (by
      rw [card_insert_of_notMem (by simp [hne, hli.symm]), card_pair hlj.symm])
    have hcol := (Colored3Graph.isInducedCopy_iff _ _ _).mp hcopy s
    have hℋt : ℋ.color (Set.powersetCard.map 3 f s) = true :=
      hcol.trans (Colored3Graph.color_const true s)
    obtain ⟨q, -, hsub⟩ := of_decide_eq_true hℋt
    have hfi : f i ∈ tet q :=
      hsub (mem_map.mpr ⟨i, by change i ∈ ({i, j, l} : Finset _); simp, rfl⟩)
    have hfj : f j ∈ tet q :=
      hsub (mem_map.mpr ⟨j, by change j ∈ ({i, j, l} : Finset _); simp, rfl⟩)
    have hfeq : f i = f j := by
      simp only [tet, mem_insert, mem_singleton] at hfi hfj
      rcases hfi with h1 | h1 | h1 | h1 <;> rcases hfj with h2 | h2 | h2 | h2 <;>
        rw [h1, h2] at hij ⊢ <;> simp at hij
    exact hne (f.injective hfeq)
  -- For any induced copy `f`, extract `(x₁, y₁, x₂, y₂)` in parts `0, 1, 2, 3`, plus the 4 faces.
  have hcopy_faces : ∀ f ∈ ℋ.inducedCopies k4Pattern,
      ∃ (x₁ y₁ x₂ y₂ : Fin n),
        (∀ i : Fin 4, f i = (0, x₁) ∨ f i = (1, y₁) ∨ f i = (2, x₂) ∨ f i = (3, y₂)) ∧
        (∃ q₃ ∈ Q, q₃.1 = x₁ ∧ q₃.2.1 = y₁ ∧ q₃.2.2.1 = x₂) ∧
        (∃ q₂ ∈ Q, q₂.1 = x₁ ∧ q₂.2.1 = y₁ ∧ q₂.2.2.2 = y₂) ∧
        (∃ q₁ ∈ Q, q₁.1 = x₁ ∧ q₁.2.2.1 = x₂ ∧ q₁.2.2.2 = y₂) ∧
        (∃ q₀ ∈ Q, q₀.2.1 = y₁ ∧ q₀.2.2.1 = x₂ ∧ q₀.2.2.2 = y₂) := by
    intro f hf
    have hcopy := (Colored3Graph.mem_inducedCopies _ _ _).mp hf
    let σ : Fin 4 ≃ Fin 4 := Equiv.ofBijective (fun i : Fin 4 => (f i).1) (hcopy_bij f hf)
    let x₁ : Fin n := (f (σ.symm 0)).2
    let y₁ : Fin n := (f (σ.symm 1)).2
    let x₂ : Fin n := (f (σ.symm 2)).2
    let y₂ : Fin n := (f (σ.symm 3)).2
    have hfv : ∀ k : Fin 4, (f (σ.symm k)).1 = k := fun k => σ.apply_symm_apply k
    have hf0 : f (σ.symm 0) = (0, x₁) := Prod.ext (hfv 0) rfl
    have hf1 : f (σ.symm 1) = (1, y₁) := Prod.ext (hfv 1) rfl
    have hf2 : f (σ.symm 2) = (2, x₂) := Prod.ext (hfv 2) rfl
    have hf3 : f (σ.symm 3) = (3, y₂) := Prod.ext (hfv 3) rfl
    have hface : ∀ (a b c : Fin 4), a ≠ b → a ≠ c → b ≠ c →
        ∃ q ∈ Q, f (σ.symm a) ∈ tet q ∧ f (σ.symm b) ∈ tet q ∧ f (σ.symm c) ∈ tet q := by
      intro a b c hab hac hbc
      let s : Set.powersetCard (Fin 4) 3 :=
        Set.powersetCard.ofCard (s := {σ.symm a, σ.symm b, σ.symm c}) (by
          rw [card_insert_of_notMem (by simp [σ.symm.injective.ne hab, σ.symm.injective.ne hac]),
            card_pair (σ.symm.injective.ne hbc)])
      have hcol := (Colored3Graph.isInducedCopy_iff _ _ _).mp hcopy s
      have hℋt : ℋ.color (Set.powersetCard.map 3 f s) = true :=
        hcol.trans (Colored3Graph.color_const true s)
      obtain ⟨q, hq, hsub⟩ := of_decide_eq_true hℋt
      exact ⟨q, hq,
        hsub (mem_map.mpr ⟨σ.symm a, by
          change σ.symm a ∈ ({σ.symm a, σ.symm b, σ.symm c} : Finset _); simp, rfl⟩),
        hsub (mem_map.mpr ⟨σ.symm b, by
          change σ.symm b ∈ ({σ.symm a, σ.symm b, σ.symm c} : Finset _); simp, rfl⟩),
        hsub (mem_map.mpr ⟨σ.symm c, by
          change σ.symm c ∈ ({σ.symm a, σ.symm b, σ.symm c} : Finset _); simp, rfl⟩)⟩
    have hmem_tet : ∀ {q : Fin n × Fin n × Fin n × Fin n} {k : Fin 4} {u : Fin n},
        (k, u) ∈ tet q →
        (k = 0 → q.1 = u) ∧ (k = 1 → q.2.1 = u) ∧
          (k = 2 → q.2.2.1 = u) ∧ (k = 3 → q.2.2.2 = u) := by
      intro q k u hm
      simp only [tet, mem_insert, mem_singleton, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨fun _ => rfl, by simp, by simp, by simp⟩
      · exact ⟨by simp, fun _ => rfl, by simp, by simp⟩
      · exact ⟨by simp, by simp, fun _ => rfl, by simp⟩
      · exact ⟨by simp, by simp, by simp, fun _ => rfl⟩
    obtain ⟨q₃, hq₃, h3a, h3b, h3c⟩ := hface 0 1 2 (by simp) (by simp) (by simp)
    obtain ⟨q₂, hq₂, h2a, h2b, h2c⟩ := hface 0 1 3 (by simp) (by simp) (by simp)
    obtain ⟨q₁, hq₁, h1a, h1b, h1c⟩ := hface 0 2 3 (by simp) (by simp) (by simp)
    obtain ⟨q₀, hq₀, h0a, h0b, h0c⟩ := hface 1 2 3 (by simp) (by simp) (by simp)
    refine ⟨x₁, y₁, x₂, y₂, fun i => ?_,
      ⟨q₃, hq₃, (hmem_tet (hf0 ▸ h3a)).1 rfl, (hmem_tet (hf1 ▸ h3b)).2.1 rfl,
        (hmem_tet (hf2 ▸ h3c)).2.2.1 rfl⟩,
      ⟨q₂, hq₂, (hmem_tet (hf0 ▸ h2a)).1 rfl, (hmem_tet (hf1 ▸ h2b)).2.1 rfl,
        (hmem_tet (hf3 ▸ h2c)).2.2.2 rfl⟩,
      ⟨q₁, hq₁, (hmem_tet (hf0 ▸ h1a)).1 rfl, (hmem_tet (hf2 ▸ h1b)).2.2.1 rfl,
        (hmem_tet (hf3 ▸ h1c)).2.2.2 rfl⟩,
      ⟨q₀, hq₀, (hmem_tet (hf1 ▸ h0a)).2.1 rfl, (hmem_tet (hf2 ▸ h0b)).2.2.1 rfl,
        (hmem_tet (hf3 ▸ h0c)).2.2.2 rfl⟩⟩
    have hi : i = σ.symm (σ i) := (σ.symm_apply_apply i).symm
    rw [hi]
    generalize σ i = k
    fin_cases k
    · exact Or.inl hf0
    · exact Or.inr (Or.inl hf1)
    · exact Or.inr (Or.inr (Or.inl hf2))
    · exact Or.inr (Or.inr (Or.inr hf3))
  -- A copy `f` is degenerate if `∃ q ∈ Q, ∀ i, f i ∈ tet q`; at most `24 n^3` are degenerate.
  let _ : DecidablePred (fun f : Fin k4Pattern.k ↪ Fin 4 × Fin n =>
      ∃ q ∈ Q, ∀ i : Fin 4, f i ∈ tet q) := Classical.decPred _
  let degCopies := (ℋ.inducedCopies k4Pattern).filter fun f =>
    ∃ q ∈ Q, ∀ i : Fin 4, f i ∈ tet q
  have hdeg_le : #degCopies ≤ 24 * n ^ 3 := by
    -- Inject `degCopies` into `Equiv.Perm (Fin 4) × (Fin n × Fin n × Fin n)`.
    have hex : ∀ f ∈ degCopies,
        ∃ (σ : Equiv.Perm (Fin 4)) (q : Fin n × Fin n × Fin n × Fin n) (z : Fin n),
          q ∈ Q ∧ (∀ i, f i ∈ tet q) ∧ (∀ i, (f i).1 = σ i) ∧
          ({q.1, q.2.2.2, z} : Finset (Fin n)) ∈ S ∧
          ({q.2.2.1, q.2.1, z} : Finset (Fin n)) ∈ S := by
      intro f hf
      obtain ⟨hf_c, q, hq, hft⟩ := mem_filter.mp hf
      obtain ⟨-, -, -, -, -, -, -, z, hz13, hz23, -⟩ := (hQ_mem q).mp hq
      exact ⟨Equiv.ofBijective (fun i => (f i).1) (hcopy_bij f hf_c), q, z, hq, hft,
        fun _ => rfl, hz13, hz23⟩
    have hcard_rhs :
        #(univ : Finset (Equiv.Perm (Fin 4) × Fin n × Fin n × Fin n)) = 24 * n ^ 3 := by
      rw [card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_prod, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin]
      have : Nat.factorial 4 = 24 := rfl
      rw [this]; ring
    rw [← hcard_rhs]
    refine card_le_card_of_injOn
      (fun f => if h : f ∈ degCopies then
        ((hex f h).choose, ((hex f h).choose_spec.choose.1, (hex f h).choose_spec.choose.2.1,
          (hex f h).choose_spec.choose_spec.choose))
        else (Equiv.refl _, (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩)))
      (fun _ _ => mem_univ _) ?_
    intro f₁ hf₁ f₂ hf₂ heq
    rw [mem_coe] at hf₁ hf₂
    dsimp only at heq
    simp only [hf₁, hf₂, ↓reduceDIte] at heq
    set σ₁ := (hex f₁ hf₁).choose
    set q₁ := (hex f₁ hf₁).choose_spec.choose
    set z₁ := (hex f₁ hf₁).choose_spec.choose_spec.choose
    have hs₁ := (hex f₁ hf₁).choose_spec.choose_spec.choose_spec
    set σ₂ := (hex f₂ hf₂).choose
    set q₂ := (hex f₂ hf₂).choose_spec.choose
    set z₂ := (hex f₂ hf₂).choose_spec.choose_spec.choose
    have hs₂ := (hex f₂ hf₂).choose_spec.choose_spec.choose_spec
    have hσ : σ₁ = σ₂ := congrArg Prod.fst heq
    have hx1 : q₁.1 = q₂.1 := congrArg (fun p => p.2.1) heq
    have hy1 : q₁.2.1 = q₂.2.1 := congrArg (fun p => p.2.2.1) heq
    have hz : z₁ = z₂ := congrArg (fun p => p.2.2.2) heq
    -- `(q₁.1, q₁.2.1, z₁)` uniquely determines `q₁.2.2.1` and `q₁.2.2.2` by linearity of `S`!
    have hs₁_q : q₁ ∈ Q := hs₁.1
    have hs₁_f : ∀ i, f₁ i ∈ tet q₁ := hs₁.2.1
    have hs₁_fst : ∀ i, (f₁ i).1 = σ₁ i := hs₁.2.2.1
    have hs₁_e1 : ({q₁.1, q₁.2.2.2, z₁} : Finset (Fin n)) ∈ S := hs₁.2.2.2.1
    have hs₁_e2 : ({q₁.2.2.1, q₁.2.1, z₁} : Finset (Fin n)) ∈ S := hs₁.2.2.2.2
    have hs₂_f : ∀ i, f₂ i ∈ tet q₂ := hs₂.2.1
    have hs₂_fst : ∀ i, (f₂ i).1 = σ₂ i := hs₂.2.2.1
    have hs₂_e1 : ({q₂.1, q₂.2.2.2, z₂} : Finset (Fin n)) ∈ S := hs₂.2.2.2.1
    have hs₂_e2 : ({q₂.2.2.1, q₂.2.1, z₂} : Finset (Fin n)) ∈ S := hs₂.2.2.2.2
    obtain ⟨h1a, h1b, -, h1d, -, -, -, -, -, -, -⟩ := (hQ_mem q₁).mp hs₁_q
    have hswap3 : ∀ {a b c : Fin n},
        ({a, b, c} : Finset (Fin n)) = {a, c, b} := fun {a b c} => finset_triple_swap a b c
    have hrot3 : ∀ {a b c : Fin n},
        ({a, b, c} : Finset (Fin n)) = {b, c, a} := fun {a b c} => finset_triple_rot a b c
    have hz1_col : χ z₁ = 2 := hget2 h1a h1d hs₁_e1
    have hy2 : q₁.2.2.2 = q₂.2.2.2 := by
      rw [hswap3] at hs₁_e1 hs₂_e1
      rw [← hx1, ← hz] at hs₂_e1
      exact hS_third_uniq (fun h => by rw [h] at h1a; rw [h1a] at hz1_col; simp at hz1_col)
        hs₁_e1 hs₂_e1
    have hx2 : q₁.2.2.1 = q₂.2.2.1 := by
      rw [hrot3] at hs₁_e2 hs₂_e2
      rw [← hy1, ← hz] at hs₂_e2
      exact hS_third_uniq (fun h => by rw [h] at h1b; rw [h1b] at hz1_col; simp at hz1_col)
        hs₁_e2 hs₂_e2
    have hq_eq : q₁ = q₂ := Prod.ext hx1 (Prod.ext hy1 (Prod.ext hx2 hy2))
    apply Function.Embedding.ext
    intro i
    have h1 := hs₁_f i
    have h2 := hs₂_f i
    rw [← hq_eq] at h2
    have hfst : (f₁ i).1 = (f₂ i).1 := (hs₁_fst i).trans (hσ ▸ (hs₂_fst i).symm)
    simp only [tet, mem_insert, mem_singleton] at h1 h2
    rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 <;>
      rw [h1, h2] at hfst ⊢ <;> simp at hfst
  -- Since `24 * n^3 < 256 * δ₂ * n^4 ≤ #inducedCopies`, pick a non-degenerate induced copy `f`!
  have hnondeg : (ℋ.inducedCopies k4Pattern \ degCopies).Nonempty := by
    rw [← card_pos]
    have hsub : degCopies ⊆ ℋ.inducedCopies k4Pattern :=
      filter_subset _ _
    rw [card_sdiff_of_subset hsub, ← Colored3Graph.inducedCopyCount_def]
    have h24_lt : (24 : ℝ) * (n : ℝ) ^ 3 < δ₂ * (Fintype.card (Fin 4 × Fin n) : ℝ) ^ 4 := by
      have hcard4n : (Fintype.card (Fin 4 × Fin n) : ℝ) = 4 * (n : ℝ) := by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; push_cast; ring
      rw [hcard4n]
      have hn_gt : 24 / (256 * δ₂) < (n : ℝ) := by
        have h1 : (⌈24 / (256 * δ₂)⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by
          exact_mod_cast hn_d2
        linarith [Nat.le_ceil (24 / (256 * δ₂))]
      have h1 : 24 < (n : ℝ) * (256 * δ₂) := (div_lt_iff₀ (by positivity)).mp hn_gt
      have h3 : 0 < (n : ℝ) ^ 3 := pow_pos hn_pos 3
      nlinarith [show δ₂ * (4 * (n : ℝ)) ^ 4 = (n : ℝ) * (256 * δ₂) * (n : ℝ) ^ 3 by ring]
    have hlt_real : (#degCopies : ℝ) <
        (ℋ.inducedCopyCount k4Pattern : ℝ) :=
      (by exact_mod_cast hdeg_le : (#degCopies : ℝ) ≤ 24 * (n : ℝ) ^ 3).trans_lt
        (h24_lt.trans_le hK4_lb)
    have hlt_nat : #degCopies < ℋ.inducedCopyCount k4Pattern := by
      exact_mod_cast hlt_real
    omega
  obtain ⟨f, hf_sdiff⟩ := hnondeg
  obtain ⟨hf_c, hf_ndeg⟩ := mem_sdiff.mp hf_sdiff
  obtain ⟨x₁, y₁, x₂, y₂, hf_in, ⟨q₃, hq₃, h3a, h3b, h3c⟩, ⟨q₂, hq₂, h2a, h2b, h2c⟩,
    ⟨q₁, hq₁, h1a, h1b, h1c⟩, ⟨q₀, hq₀, h0a, h0b, h0c⟩⟩ := hcopy_faces f hf_c
  -- Unpack witnesses from `q₃, q₂, q₁, q₀ ∈ Q`.
  obtain ⟨hx1_0, hy1_1, hx2_0, -, hx12, -, ⟨z₁, he_r0⟩, z₂, -, he_c1, hnot_z2⟩ :=
    (hQ_mem q₃).mp hq₃
  rw [h3a] at hx1_0 hx12 he_r0 hnot_z2
  rw [h3b] at hy1_1 he_r0 he_c1 hnot_z2
  rw [h3c] at hx2_0 hx12 he_c1
  obtain ⟨-, -, -, hy2_1, -, hy12, -, z₃, he_c0, -, hnot_z3⟩ := (hQ_mem q₂).mp hq₂
  rw [h2a] at he_c0 hnot_z3
  rw [h2b] at hy12 hnot_z3
  rw [h2c] at hy2_1 hy12 he_c0
  obtain ⟨-, hy1'_1, -, -, -, hy1'2, -, z₄, hz4_13, hz4_23, -⟩ := (hQ_mem q₁).mp hq₁
  rw [h1a] at hz4_13
  rw [h1b] at hz4_23
  rw [h1c] at hy1'2 hz4_13
  obtain ⟨hx1'_0, -, -, -, hx1'2, -, -, z₅, hz5_13, hz5_23, -⟩ := (hQ_mem q₀).mp hq₀
  rw [h0a] at hz5_23
  rw [h0b] at hx1'2 hz5_23
  rw [h0c] at hz5_13
  -- By linearity of `S`, `z₄ = z₃` and `z₅ = z₂`!
  have hz4_eq : z₄ = z₃ := hS_third_uniq
    (fun h => by subst h; rw [hx1_0] at hy2_1; simp at hy2_1) hz4_13 he_c0
  have hz5_eq : z₅ = z₂ := hS_third_uniq
    (fun h => by subst h; rw [hx2_0] at hy1_1; simp at hy1_1) hz5_23 he_c1
  rw [hz4_eq] at hz4_23
  rw [hz5_eq] at hz5_13
  -- Non-degeneracy of `f` forces `z₂ ≠ z₃`!
  have hz23 : z₂ ≠ z₃ := by
    intro hzeq
    apply hf_ndeg
    refine mem_filter.mpr ⟨hf_c, (x₁, y₁, x₂, y₂), ?_, fun i => ?_⟩
    · exact (hQ_mem (x₁, y₁, x₂, y₂)).mpr ⟨hx1_0, hy1_1, hx2_0, hy2_1, hx12, hy12, ⟨z₁, he_r0⟩,
        ⟨z₂, hzeq ▸ he_c0, he_c1, hnot_z2⟩⟩
    · rcases hf_in i with h | h | h | h <;> rw [h] <;> simp [tet]
  have hz1_2 : χ z₁ = 2 := hget2 hx1_0 hy1_1 he_r0
  have hz2_2 : χ z₂ = 2 := hget2 hx2_0 hy1_1 he_c1
  have hz3_2 : χ z₃ = 2 := hget2 hx1_0 hy2_1 he_c0
  -- All 9 vertices are pairwise distinct!
  have hx1'1 : q₀.1 ≠ x₁ := fun h => hz23 (hS_third_uniq
    (fun h' => by subst h'; rw [hx1_0] at hy2_1; simp at hy2_1)
    (h ▸ hz5_13) he_c0)
  have hy1'1 : q₁.2.1 ≠ y₁ := fun h => hz23.symm (hS_third_uniq
    (fun h' => by subst h'; rw [hx2_0] at hy1_1; simp at hy1_1)
    (h ▸ hz4_23) he_c1)
  have hz12 : z₁ ≠ z₂ := fun h => hnot_z2 (h ▸ he_r0)
  have hz13 : z₁ ≠ z₃ := fun h => hnot_z3 (h ▸ he_r0)
  exact wicket_embed_of_nine hx1_0 hx2_0 hx1'_0 hy1_1 hy2_1 hy1'_1 hz1_2 hz2_2 hz3_2
    hx12 hx1'1 hx1'2 hy12 hy1'1 hy1'2 hz12 hz13 hz23
    (hS_sub he_r0) (hS_sub hz4_23) (hS_sub hz5_13) (hS_sub he_c0) (hS_sub he_c1)

/-- **Solymosi's Wicket Theorem (`Proposition \ref{thm-wicket}`, `[Sol23]`)**: for every `ε > 0`,
there exists `N₀` such that every linear `3`-uniform hypergraph `H` on `Fin n` (`n ≥ N₀`) with at
least `ε * n ^ 2` hyperedges embeds `wicketHypergraph`. -/
theorem thm_wicket (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (n : ℕ) (H : UniformHypergraph 3 (Fin n)),
      N₀ ≤ n → H.IsLinear → ε * (n : ℝ) ^ 2 ≤ (#H.edges : ℝ) →
      wicketHypergraph.Embeds H := by
  classical
  let ε₁ : ℝ := ε / 9
  have hε₁ : 0 < ε₁ := by positivity
  let δ₁ : ℝ := SimpleGraph.triangleRemovalBound ε₁
  have hδ₁ : 0 < δ₁ := SimpleGraph.triangleRemovalBound_pos hε₁
  let ε₂ : ℝ := δ₁ / 256
  have hε₂ : 0 < ε₂ := by positivity
  obtain ⟨δ₂, N_rem, hδ₂, hrem⟩ := k4_removal_lemma ε₂ hε₂
  simp only [← k4Pattern_eq_const] at hrem
  let N₀ : ℕ := max 3 (max N_rem (max (⌈2 / δ₁⌉₊ + 1) (⌈24 / (256 * δ₂)⌉₊ + 1)))
  refine ⟨N₀, fun n H hn hlin hcard => ?_⟩
  have hn3 : 3 ≤ n := (le_max_left _ _).trans hn
  have hn_rem : N_rem ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn_d1 : ⌈2 / δ₁⌉₊ + 1 ≤ n :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hn
  have hn_d2 : ⌈24 / (256 * δ₂)⌉₊ + 1 ≤ n :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨χ, hget2, hQ_card⟩ := wicket_step12_quads hε H hlin hn3 hn_d1 hcard
  exact wicket_of_quads H hlin χ _ (filter_subset _ _) hget2 hδ₂
    (fun V _ _ ℋ => hrem V ℋ) hn3 hn_rem hn_d2 hn_pos _ (fun q => by simp) hQ_card

end Papers.arxiv_2503_17114
