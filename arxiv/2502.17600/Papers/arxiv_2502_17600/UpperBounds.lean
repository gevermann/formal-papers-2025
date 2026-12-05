module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Prosenjit Bose, Chaeyoon
   Chung, Jean-Lou De Carufel, John Iacono, Anil Maheshwari, Saeed Odak, Michiel Smid, Csaba D.
   Tóth, "Closest Pair Queries in Vertical Slabs and Tight Bounds on the Number of Possible
   Answers", arXiv:2502.17600, https://arxiv.org/abs/2502.17600. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2502_17600.WSPD

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper Bounds on `f_d(n, m)` (`arXiv:2502.17600`, Section 2)

This module formalizes Section 2 (`secupper`, `main.tex:353-502`) of Biniaz et al.
(`arXiv:2502.17600`):

- **Lemma `lem:gupta-higher-diminsions` (`d = 2`)** (`card_crossing_pairs_two_le`,
  `main.tex:380-412`): the positive-slope and negative-slope crossing subgraphs of `A(S, n)`
  have no 2-core (in particular, are acyclic), yielding at most `2 * |S|` crossing segments.
- **Lemma `lem:gupta-higher-diminsions` (general `d ≥ 2`)** (`card_crossing_pairs_le`,
  `main.tex:445-461`): using a WSPD with separation ratio `s = 3 > 2`, at most
  `crossingConst d * |S| = O_d(|S|)` segments of `A(S, n)` cross any vertical hyperplane `H`.
- **Theorem `thm:odak-set`** (`maxClosestPairs_le_upper`, `theorem_odak_set`,
  `main.tex:469-502`): divide-and-conquer yields `f_d(n, m) = O(n log(m / √n))` whenever
  `m = ω(√n)` and `m ≤ n`.
-/

public section

namespace Papers.arxiv_2502_17600

/-- A pair `e = {p, q}` crosses the vertical hyperplane `H_ℓ` if one endpoint lies strictly to
the left of `H_ℓ` and the other strictly to the right (`main.tex:372`). -/
@[expose] def crossesHyperplane {d : ℕ} (hd : 0 < d) (ℓ : ℝ) (e : Sym2 (Point d)) : Prop :=
  ∃ p q : Point d, e = s(p, q) ∧ firstCoord hd p < ℓ ∧ ℓ < firstCoord hd q

/-- The pairs in `A(S, |S|)` whose connecting segment crosses `H_ℓ` (`main.tex:372`). -/
noncomputable def crossingPairs {d : ℕ} (hd : 0 < d) (S : Finset (Point d)) (ℓ : ℝ) :
    Finset (Sym2 (Point d)) := by
  classical
  exact (slabClosestPairs hd S S.card).filter fun e ↦ crossesHyperplane hd ℓ e

@[simp] theorem mem_crossingPairs {d : ℕ} (hd : 0 < d) {S : Finset (Point d)} {ℓ : ℝ}
    {e : Sym2 (Point d)} :
    e ∈ crossingPairs hd S ℓ ↔
      e ∈ slabClosestPairs hd S S.card ∧ crossesHyperplane hd ℓ e := by
  classical
  simp [crossingPairs]

/-! ### 2D proof of Lemma `lem:gupta-higher-diminsions` (`main.tex:380-412`) -/

/-- Any loopless graph `(V, E)` whose every nonempty induced subgraph contains a vertex of degree
at most `1` has at most `|V|` edges (in fact `≤ |V| - 1` when `V` is nonempty). -/
private theorem card_edges_le_of_no_twoCore {α : Type*}
    [∀ (U : Finset α) (v : α), DecidablePred fun e : Sym2 α ↦ v ∈ e ∧ ∀ w ∈ e, w ∈ U]
    (V : Finset α) (E : Finset (Sym2 α))
    (hEnds : ∀ e ∈ E, ∃ a ∈ V, ∃ b ∈ V, a ≠ b ∧ e = s(a, b))
    (hNoCore : ∀ U ⊆ V, U.Nonempty →
      ∃ v ∈ U, (E.filter fun e ↦ v ∈ e ∧ ∀ w ∈ e, w ∈ U).card ≤ 1) :
    E.card ≤ V.card := by
  let _ := Classical.decEq α
  induction hn : V.card using Nat.strong_induction_on generalizing V E with
  | ind n ih =>
    by_cases hV : V.Nonempty
    · obtain ⟨v, hvV, hdeg⟩ := hNoCore V (Finset.Subset.refl V) hV
      let V' := V.erase v
      let E' := E.filter fun e ↦ v ∉ e
      have hcardV' : V'.card < n := by
        rw [← hn]; exact Finset.card_erase_lt_of_mem hvV
      have hEnds' : ∀ e ∈ E', ∃ a ∈ V', ∃ b ∈ V', a ≠ b ∧ e = s(a, b) := by
        intro e he
        rw [Finset.mem_filter] at he
        rcases hEnds e he.1 with ⟨a, haV, b, hbV, hab, rfl⟩
        have hav : a ≠ v := fun h ↦ he.2 (h ▸ Sym2.mem_mk_left a b)
        have hbv : b ≠ v := fun h ↦ he.2 (h ▸ Sym2.mem_mk_right a b)
        exact ⟨a, Finset.mem_erase.mpr ⟨hav, haV⟩, b, Finset.mem_erase.mpr ⟨hbv, hbV⟩, hab, rfl⟩
      have hNoCore' : ∀ U ⊆ V', U.Nonempty →
          ∃ u ∈ U, (E'.filter fun e ↦ u ∈ e ∧ ∀ w ∈ e, w ∈ U).card ≤ 1 := by
        intro U hUV' hUne
        obtain ⟨u, huU, hdu⟩ := hNoCore U (hUV'.trans (Finset.erase_subset v V)) hUne
        refine ⟨u, huU, le_trans (Finset.card_le_card ?_) hdu⟩
        intro e he
        rw [Finset.mem_filter] at he ⊢
        exact ⟨(Finset.mem_filter.mp he.1).1, he.2⟩
      have hE'le : E'.card ≤ V'.card := ih V'.card hcardV' V' E' hEnds' hNoCore' rfl
      have hInc : (E.filter fun e ↦ v ∈ e).card ≤ 1 := by
        refine le_trans (Finset.card_le_card ?_) hdeg
        intro e he
        rw [Finset.mem_filter] at he ⊢
        refine ⟨he.1, he.2, fun w hw ↦ ?_⟩
        rcases hEnds e he.1 with ⟨a, haV, b, hbV, _, rfl⟩
        rw [Sym2.mem_iff] at hw
        rcases hw with rfl | rfl <;> assumption
      have hpart : E.card = (E.filter fun e ↦ v ∈ e).card + E'.card := by
        have hdisj : Disjoint (E.filter fun e ↦ v ∈ e) E' := by
          rw [Finset.disjoint_left]
          intro e h1 h2
          exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
        have hunion : (E.filter fun e ↦ v ∈ e) ∪ E' = E := by
          ext e
          simp only [E', Finset.mem_union, Finset.mem_filter]
          tauto
        calc E.card = ((E.filter fun e ↦ v ∈ e) ∪ E').card := by rw [hunion]
          _ = (E.filter fun e ↦ v ∈ e).card + E'.card := Finset.card_union_of_disjoint hdisj
      have hV'eq : V'.card + 1 = V.card := Finset.card_erase_add_one hvV
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hV
      subst hV
      have hE0 : E = ∅ := by
        ext e
        simp only [Finset.notMem_empty, iff_false]
        intro he
        rcases hEnds e he with ⟨a, ha, _⟩
        simp at ha
      simp [hE0]

/-- Reflection contradiction for `d = 2` (`main.tex:386-408`): if `s(a, b)`, `s(a, c)`, `s(b, d)`
all belong to `A(S, n)` and cross `H_ℓ` with `a_x, d_x < ℓ < b_x, c_x` and non-negative slopes
(`a_y ≤ b_y`, `a_y ≤ c_y`, `d_y ≤ b_y`), then `‖a - b‖` cannot be strictly shorter than both
`‖a - c‖` and `‖b - d‖`. -/
private theorem not_shortest_middle_edge_pos_slope {S : Finset (Point 2)}
    (hgp : InGeneralPosition (by omega : 0 < 2) S) {ℓ : ℝ}
    {a b c d : Point 2} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd' : d ∈ S)
    (hbc : b ≠ c) (had : a ≠ d)
    (hax : a 0 < ℓ) (hdx : d 0 < ℓ) (hbx : ℓ < b 0) (hcx : ℓ < c 0)
    (hab_slope : a 1 ≤ b 1) (hac_slope : a 1 ≤ c 1) (hdb_slope : d 1 ≤ b 1)
    (hac_mem : s(a, c) ∈ slabClosestPairs (by omega : 0 < 2) S S.card)
    (hbd_mem : s(b, d) ∈ slabClosestPairs (by omega : 0 < 2) S S.card)
    (hlt_ac : dist a b < dist a c) (hlt_bd : dist a b < dist b d) : False := by
  have hSne : S.Nonempty := ⟨a, ha⟩
  obtain ⟨x₁, y₁, _, hcp_ac⟩ := (mem_slabClosestPairs_self_iff (by omega) hgp.1 hSne).mp hac_mem
  obtain ⟨x₂, y₂, _, hcp_bd⟩ := (mem_slabClosestPairs_self_iff (by omega) hgp.1 hSne).mp hbd_mem
  -- Extract the exact minimality properties of `s(a, c)` and `s(b, d)`.
  have hmin_ac : ∀ u ∈ S, a 0 ≤ u 0 → u 0 ≤ c 0 → ∀ v ∈ S, a 0 ≤ v 0 → v 0 ≤ c 0 →
      u ≠ v → s(u, v) ≠ s(a, c) → dist a c < dist u v := by
    rcases slabClosestPair_eq_some_iff (by omega) |>.mp hcp_ac with ⟨p, hp, q, hq, _, heq, hmin⟩
    have ha_slab : a ∈ slabPoints (by omega : 0 < 2) S x₁ y₁ := by
      rw [Sym2.eq_iff] at heq; rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hc_slab : c ∈ slabPoints (by omega : 0 < 2) S x₁ y₁ := by
      rw [Sym2.eq_iff] at heq; rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hxa : x₁ ≤ a 0 := ((mem_slabPoints (by omega)).mp ha_slab).2.1
    have hcy : c 0 ≤ y₁ := ((mem_slabPoints (by omega)).mp hc_slab).2.2
    have hdist_eq : dist p q = dist a c := by
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact dist_comm _ _
    intro u hu hua huc v hv hva hvc huv hne
    rw [← hdist_eq]
    exact hmin u ((mem_slabPoints (by omega)).mpr ⟨hu, le_trans hxa hua, le_trans huc hcy⟩)
      v ((mem_slabPoints (by omega)).mpr ⟨hv, le_trans hxa hva, le_trans hvc hcy⟩)
      huv (by rwa [← heq])
  have hmin_bd : ∀ u ∈ S, d 0 ≤ u 0 → u 0 ≤ b 0 → ∀ v ∈ S, d 0 ≤ v 0 → v 0 ≤ b 0 →
      u ≠ v → s(u, v) ≠ s(b, d) → dist b d < dist u v := by
    rcases slabClosestPair_eq_some_iff (by omega) |>.mp hcp_bd with ⟨p, hp, q, hq, _, heq, hmin⟩
    have hb_slab : b ∈ slabPoints (by omega : 0 < 2) S x₂ y₂ := by
      rw [Sym2.eq_iff] at heq; rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hd_slab : d ∈ slabPoints (by omega : 0 < 2) S x₂ y₂ := by
      rw [Sym2.eq_iff] at heq; rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hxd : x₂ ≤ d 0 := ((mem_slabPoints (by omega)).mp hd_slab).2.1
    have hby : b 0 ≤ y₂ := ((mem_slabPoints (by omega)).mp hb_slab).2.2
    have hdist_eq : dist p q = dist b d := by
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact dist_comm _ _
    intro u hu hud hub v hv hvd hvb huv hne
    rw [← hdist_eq]
    exact hmin u ((mem_slabPoints (by omega)).mpr ⟨hu, le_trans hxd hud, le_trans hub hby⟩)
      v ((mem_slabPoints (by omega)).mpr ⟨hv, le_trans hxd hvd, le_trans hvb hby⟩)
      huv (by rwa [← heq])
  have hab_ne : a ≠ b := fun h ↦ by subst h; linarith
  have hbc_x : b 0 ≠ c 0 := hgp.1 b hb c hc hbc
  have had_x : a 0 ≠ d 0 := hgp.1 a ha d hd' had
  -- Step 1: `c_x < b_x` and `b_y < c_y`.
  have hcx_lt_bx : c 0 < b 0 := by
    by_contra hge
    push Not at hge
    have hlt := hmin_ac a ha le_rfl (by linarith) b hb (by linarith) hge hab_ne (by
      intro h; rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hbc h2
      · subst h1; linarith)
    linarith
  have hdist_sq : ∀ p q : Point 2, dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
    intro p q
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp [Real.dist_eq]
  have hsq_ac : dist a b ^ 2 < dist a c ^ 2 :=
    pow_lt_pow_left₀ hlt_ac dist_nonneg (by norm_num)
  rw [hdist_sq, hdist_sq] at hsq_ac
  have hby_lt_cy : b 1 < c 1 := by
    have hx_sq : (a 0 - c 0) ^ 2 < (a 0 - b 0) ^ 2 := by nlinarith
    have hy_sq : (a 1 - b 1) ^ 2 < (a 1 - c 1) ^ 2 := by linarith
    nlinarith
  -- Step 2: `a_x < d_x` and `d_y < a_y`.
  have hax_lt_dx : a 0 < d 0 := by
    by_contra hge
    push Not at hge
    have hlt := hmin_bd a ha hge (by linarith) b hb (by linarith) le_rfl hab_ne (by
      intro h; rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hab_ne h1
      · exact had h1)
    linarith
  have hsq_bd : dist a b ^ 2 < dist b d ^ 2 :=
    pow_lt_pow_left₀ hlt_bd dist_nonneg (by norm_num)
  rw [hdist_sq, hdist_sq] at hsq_bd
  have hdy_lt_ay : d 1 < a 1 := by
    have hx_sq : (b 0 - d 0) ^ 2 < (a 0 - b 0) ^ 2 := by nlinarith
    have hy_sq : (a 1 - b 1) ^ 2 < (b 1 - d 1) ^ 2 := by linarith
    nlinarith
  -- Step 3: `c ∈ ⟦d_x, b_x⟧` implies `‖b - d‖ < ‖b - c‖`, so `c'_y := 2*b_y - c_y < d_y`.
  have hbc_gt_bd : dist b d < dist b c := by
    refine hmin_bd b hb (by linarith) le_rfl c hc (by linarith) (le_of_lt hcx_lt_bx) hbc ?_
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨_, h2⟩
    · subst h2; linarith
    · exact hbc h2.symm
  have hsq_bc : dist b d ^ 2 < dist b c ^ 2 :=
    pow_lt_pow_left₀ hbc_gt_bd dist_nonneg (by norm_num)
  rw [hdist_sq, hdist_sq] at hsq_bc
  set c'y : ℝ := 2 * b 1 - c 1
  have hc'y_lt_dy : c'y < d 1 := by
    have hx_sq : (b 0 - c 0) ^ 2 < (b 0 - d 0) ^ 2 := by nlinarith
    have hy_sq : (b 1 - d 1) ^ 2 < (b 1 - c 1) ^ 2 := by linarith
    dsimp [c'y]
    nlinarith
  -- Step 4: `‖a - d‖^2 < ‖a - c'‖^2 ≤ ‖a - c‖^2`, contradicting `s(a, c) ∈ A(S, n)`!
  have had_lt_ac' : (a 0 - d 0) ^ 2 + (a 1 - d 1) ^ 2 < (a 0 - c 0) ^ 2 + (a 1 - c'y) ^ 2 := by
    have hx_sq : (a 0 - d 0) ^ 2 < (a 0 - c 0) ^ 2 := by
      have h1 : 0 < c 0 - d 0 := by linarith
      have h2 : 0 < (c 0 - a 0) + (d 0 - a 0) := by linarith
      have h3 : (a 0 - c 0) ^ 2 - (a 0 - d 0) ^ 2 = (c 0 - d 0) * ((c 0 - a 0) + (d 0 - a 0)) := by
        ring
      have h4 : 0 < (c 0 - d 0) * ((c 0 - a 0) + (d 0 - a 0)) := mul_pos h1 h2
      linarith
    have hy_sq : (a 1 - d 1) ^ 2 < (a 1 - c'y) ^ 2 := by
      have h1 : 0 < d 1 - c'y := by linarith
      have h2 : 0 < (a 1 - d 1) + (a 1 - c'y) := by linarith
      have h3 : (a 1 - c'y) ^ 2 - (a 1 - d 1) ^ 2 = (d 1 - c'y) * ((a 1 - d 1) + (a 1 - c'y)) := by
        ring
      have h4 : 0 < (d 1 - c'y) * ((a 1 - d 1) + (a 1 - c'y)) := mul_pos h1 h2
      linarith
    linarith
  have hac'_le_ac : (a 0 - c 0) ^ 2 + (a 1 - c'y) ^ 2 ≤ (a 0 - c 0) ^ 2 + (a 1 - c 1) ^ 2 := by
    have hdiff : (a 1 - c 1) ^ 2 - (a 1 - c'y) ^ 2 = 4 * (c 1 - b 1) * (b 1 - a 1) := by
      dsimp [c'y]; ring
    have h1 : 0 ≤ c 1 - b 1 := by linarith
    have h2 : 0 ≤ b 1 - a 1 := by linarith
    have h3 : 0 ≤ 4 * (c 1 - b 1) * (b 1 - a 1) := by positivity
    linarith
  have hlt_ad_ac : dist a d < dist a c := by
    have hsq : dist a d ^ 2 < dist a c ^ 2 := by
      rw [hdist_sq, hdist_sq]; linarith
    by_contra hge
    push Not at hge
    have hle := pow_le_pow_left₀ dist_nonneg hge 2
    linarith
  have hgt_ad_ac : dist a c < dist a d := by
    refine hmin_ac a ha le_rfl (by linarith) d hd' (le_of_lt hax_lt_dx) (by linarith) had ?_
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨_, h2⟩
    · subst h2; linarith
    · exact had h2.symm
  linarith

/-- Negate the second coordinate of a planar point (an isometry preserving `firstCoord`). -/
private noncomputable def flipY (p : Point 2) : Point 2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![p 0, -p 1]

private theorem dist_flipY (p q : Point 2) : dist (flipY p) (flipY q) = dist p q := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [flipY, Real.dist_eq]

private theorem firstCoord_flipY (p : Point 2) :
    firstCoord (by omega : 0 < 2) (flipY p) = firstCoord (by omega : 0 < 2) p := by
  simp [firstCoord_eq_coord, flipY]

private theorem flipY_injective : Function.Injective flipY := by
  intro p q hpq
  have h : dist p q = 0 := by rw [← dist_flipY, hpq, dist_self]
  exact dist_eq_zero.mp h

/-- **Lemma `lem:gupta-higher-diminsions` (2D proof, `main.tex:380-412`)**:
For any general-position set `S` of `n` points in `ℝ^2` and any vertical line `H_ℓ`, the number
of pairs in `A(S, n)` whose connecting segment crosses `H_ℓ` is at most `2 * n`. -/
theorem card_crossing_pairs_two_le {S : Finset (Point 2)}
    (hgp : InGeneralPosition (by omega : 0 < 2) S) (ℓ : ℝ) :
    (crossingPairs (by omega : 0 < 2) S ℓ).card ≤ 2 * S.card := by
  classical
  -- Prove the non-negative slope bound `≤ |S|` for any general-position planar set `T`.
  have hpos_bound : ∀ (T : Finset (Point 2)), InGeneralPosition (by omega : 0 < 2) T →
      ((slabClosestPairs (by omega : 0 < 2) T T.card).filter fun e ↦
        ∃ p q : Point 2, e = s(p, q) ∧ p 0 < ℓ ∧ ℓ < q 0 ∧ p 1 ≤ q 1).card ≤ T.card := by
    intro T hTgp
    set E := (slabClosestPairs (by omega : 0 < 2) T T.card).filter fun e ↦
      ∃ p q : Point 2, e = s(p, q) ∧ p 0 < ℓ ∧ ℓ < q 0 ∧ p 1 ≤ q 1
    have hEnds : ∀ e ∈ E, ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ e = s(a, b) := by
      intro e he
      rw [Finset.mem_filter] at he
      by_cases hTne : T.Nonempty
      · obtain ⟨x, y, _, hcp⟩ := (mem_slabClosestPairs_self_iff (by omega) hTgp.1 hTne).mp he.1
        rcases slabClosestPair_eq_some_iff (by omega) |>.mp hcp with ⟨p, hp, q, hq, hpq, rfl, _⟩
        exact ⟨p, slabPoints_subset (by omega) T x y hp,
          q, slabPoints_subset (by omega) T x y hq, hpq, rfl⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hTne
        subst hTne
        have h0 : (slabClosestPairs (by omega : 0 < 2) ∅ 0).card ≤ 0 := by
          simpa using card_slabClosestPairs_le_choose (by omega : 0 < 2) ∅ 0
        have hEq : slabClosestPairs (by omega : 0 < 2) ∅ 0 = ∅ :=
          Finset.card_eq_zero.mp (by omega)
        simp only [Finset.card_empty] at he
        rw [hEq] at he
        simp at he
    apply card_edges_le_of_no_twoCore T E hEnds
    intro U hUT hUne
    by_contra hAllGe2
    push Not at hAllGe2
    -- Let `EU` be the edges of `E` with both endpoints in `U`.
    let EU := E.filter fun e ↦ ∀ w ∈ e, w ∈ U
    have hEU_ne : EU.Nonempty := by
      obtain ⟨u₀, hu₀⟩ := hUne
      have hgt : 1 < (E.filter fun e ↦ u₀ ∈ e ∧ ∀ w ∈ e, w ∈ U).card := hAllGe2 u₀ hu₀
      obtain ⟨e, he⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hgt)
      rw [Finset.mem_filter] at he
      exact ⟨e, Finset.mem_filter.mpr ⟨he.1, he.2.2⟩⟩
    -- Pick the shortest edge `e* = s(a, b)` in `EU`.
    let edgeLen (e : Sym2 (Point 2)) : ℝ :=
      e.lift ⟨fun p q ↦ dist p q, fun p q ↦ dist_comm p q⟩
    obtain ⟨e0, he0EU, he0Min⟩ := EU.exists_min_image edgeLen hEU_ne
    have he0E : e0 ∈ E := (Finset.mem_filter.mp he0EU).1
    have he0U : ∀ w ∈ e0, w ∈ U := (Finset.mem_filter.mp he0EU).2
    rcases (Finset.mem_filter.mp he0E).2 with ⟨a, b, rfl, hax, hbx, hab_slope⟩
    have haU : a ∈ U := he0U a (Sym2.mem_mk_left a b)
    have hbU : b ∈ U := he0U b (Sym2.mem_mk_right a b)
    have haT : a ∈ T := hUT haU
    have hbT : b ∈ T := hUT hbU
    -- Since `deg_EU(a) ≥ 2`, there is another edge `e_ac ≠ s(a, b)` incident to `a` in `EU`.
    have hdegA : 1 < (E.filter fun e ↦ a ∈ e ∧ ∀ w ∈ e, w ∈ U).card := hAllGe2 a haU
    have hmemAB_A : s(a, b) ∈ E.filter fun e ↦ a ∈ e ∧ ∀ w ∈ e, w ∈ U :=
      Finset.mem_filter.mpr ⟨he0E, Sym2.mem_mk_left a b, he0U⟩
    obtain ⟨e1, he1A'⟩ := Finset.card_pos.mp (show 0 <
        ((E.filter fun e ↦ a ∈ e ∧ ∀ w ∈ e, w ∈ U).erase s(a, b)).card by
      rw [Finset.card_erase_of_mem hmemAB_A]; omega)
    rcases Finset.mem_erase.mp he1A' with ⟨he1_ne, he1A⟩
    rw [Finset.mem_filter] at he1A
    rcases (Finset.mem_filter.mp he1A.1).2 with ⟨a', c, he1eq, ha'x, hcx, ha'c_slope⟩
    have ha_eq_a' : a = a' := by
      have hmem : a ∈ s(a', c) := he1eq ▸ he1A.2.1
      rw [Sym2.mem_iff] at hmem
      rcases hmem with rfl | rfl
      · rfl
      · linarith
    subst ha_eq_a'
    have hcU : c ∈ U := he1A.2.2 c (he1eq ▸ Sym2.mem_mk_right a c)
    have hcT : c ∈ T := hUT hcU
    have hbc : b ≠ c := fun h ↦ he1_ne (by rw [he1eq, h])
    -- Symmetrically, since `deg_EU(b) ≥ 2`, there is another edge `e_bd ≠ s(a, b)` incident to `b`.
    have hdegB : 1 < (E.filter fun e ↦ b ∈ e ∧ ∀ w ∈ e, w ∈ U).card := hAllGe2 b hbU
    have hmemAB_B : s(a, b) ∈ E.filter fun e ↦ b ∈ e ∧ ∀ w ∈ e, w ∈ U :=
      Finset.mem_filter.mpr ⟨he0E, Sym2.mem_mk_right a b, he0U⟩
    obtain ⟨e2, he2B'⟩ := Finset.card_pos.mp (show 0 <
        ((E.filter fun e ↦ b ∈ e ∧ ∀ w ∈ e, w ∈ U).erase s(a, b)).card by
      rw [Finset.card_erase_of_mem hmemAB_B]; omega)
    rcases Finset.mem_erase.mp he2B' with ⟨he2_ne, he2B⟩
    rw [Finset.mem_filter] at he2B
    rcases (Finset.mem_filter.mp he2B.1).2 with ⟨d, b', he2eq, hdx, hb'x, hdb'_slope⟩
    have hb_eq_b' : b = b' := by
      have hmem : b ∈ s(d, b') := he2eq ▸ he2B.2.1
      rw [Sym2.mem_iff] at hmem
      rcases hmem with rfl | rfl
      · linarith
      · rfl
    subst hb_eq_b'
    have hdU : d ∈ U := he2B.2.2 d (he2eq ▸ Sym2.mem_mk_left d b)
    have hdT : d ∈ T := hUT hdU
    have had : a ≠ d := fun h ↦ he2_ne (by rw [he2eq, h])
    -- Strict length inequalities from minimality of `s(a, b)` + `DistinctPairwiseDist T`.
    have hle_ac : dist a b ≤ dist a c := by
      have h := he0Min e1 (Finset.mem_filter.mpr ⟨he1A.1, he1A.2.2⟩)
      simpa [edgeLen, he1eq] using h
    have hlt_ac : dist a b < dist a c := lt_of_le_of_ne hle_ac fun hdist ↦
      he1_ne (by
        rw [he1eq]
        exact (hTgp.2 a haT b hbT a haT c hcT (by intro h; subst h; linarith)
          (by intro h; subst h; linarith) hdist).symm)
    have hle_bd : dist a b ≤ dist b d := by
      have h := he0Min e2 (Finset.mem_filter.mpr ⟨he2B.1, he2B.2.2⟩)
      have h' : dist a b ≤ dist d b := by simpa [edgeLen, he2eq] using h
      rwa [dist_comm d b] at h'
    have hlt_bd : dist a b < dist b d := lt_of_le_of_ne hle_bd fun hdist ↦
      he2_ne (by
        rw [he2eq, Sym2.eq_swap]
        exact (hTgp.2 a haT b hbT b hbT d hdT (by intro h; subst h; linarith)
          (by intro h; subst h; linarith) hdist).symm)
    have hac_mem : s(a, c) ∈ slabClosestPairs (by omega : 0 < 2) T T.card := by
      rw [← he1eq]; exact (Finset.mem_filter.mp he1A.1).1
    have hbd_mem : s(b, d) ∈ slabClosestPairs (by omega : 0 < 2) T T.card := by
      rw [Sym2.eq_swap, ← he2eq]; exact (Finset.mem_filter.mp he2B.1).1
    exact not_shortest_middle_edge_pos_slope hTgp haT hbT hcT hdT hbc had hax hdx hbx hcx
      hab_slope ha'c_slope hdb'_slope hac_mem hbd_mem hlt_ac hlt_bd
  -- Bound negative-slope crossing edges by reflecting `S` across the x-axis via `flipY`.
  let Epos := (slabClosestPairs (by omega : 0 < 2) S S.card).filter fun e ↦
    ∃ p q : Point 2, e = s(p, q) ∧ p 0 < ℓ ∧ ℓ < q 0 ∧ p 1 ≤ q 1
  let Eneg := (slabClosestPairs (by omega : 0 < 2) S S.card).filter fun e ↦
    ∃ p q : Point 2, e = s(p, q) ∧ p 0 < ℓ ∧ ℓ < q 0 ∧ q 1 < p 1
  have hcover : crossingPairs (by omega : 0 < 2) S ℓ ⊆ Epos ∪ Eneg := by
    intro e he
    rw [mem_crossingPairs] at he
    rcases he.2 with ⟨p, q, rfl, hpx, hqx⟩
    rw [Finset.mem_union]
    rcases le_or_gt (p 1) (q 1) with hle | hgt
    · exact Or.inl (Finset.mem_filter.mpr ⟨he.1, p, q, rfl, hpx, hqx, hle⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨he.1, p, q, rfl, hpx, hqx, hgt⟩)
  have hpos_le : Epos.card ≤ S.card := hpos_bound S hgp
  have hneg_le : Eneg.card ≤ S.card := by
    let S' : Finset (Point 2) := S.image flipY
    have hcardS' : S'.card = S.card := Finset.card_image_of_injective _ flipY_injective
    have hgp' : InGeneralPosition (by omega : 0 < 2) S' := by
      refine ⟨?_, ?_⟩
      · intro u hu v hv huv
        rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
        rcases Finset.mem_image.mp hv with ⟨q, hq, rfl⟩
        rw [firstCoord_flipY, firstCoord_flipY]
        exact hgp.1 p hp q hq (fun h ↦ huv (congrArg flipY h))
      · intro u₁ hu₁ v₁ hv₁ u₂ hu₂ v₂ hv₂ h₁ h₂ hd'
        rcases Finset.mem_image.mp hu₁ with ⟨p₁, hp₁, rfl⟩
        rcases Finset.mem_image.mp hv₁ with ⟨q₁, hq₁, rfl⟩
        rcases Finset.mem_image.mp hu₂ with ⟨p₂, hp₂, rfl⟩
        rcases Finset.mem_image.mp hv₂ with ⟨q₂, hq₂, rfl⟩
        rw [dist_flipY, dist_flipY] at hd'
        exact congrArg (Sym2.map flipY) (hgp.2 p₁ hp₁ q₁ hq₁ p₂ hp₂ q₂ hq₂
          (fun h ↦ h₁ (congrArg flipY h)) (fun h ↦ h₂ (congrArg flipY h)) hd')
    have hsub' : Eneg.image (Sym2.map flipY) ⊆
        (slabClosestPairs (by omega : 0 < 2) S' S'.card).filter fun e ↦
          ∃ p q : Point 2, e = s(p, q) ∧ p 0 < ℓ ∧ ℓ < q 0 ∧ p 1 ≤ q 1 := by
      intro e' he'
      rcases Finset.mem_image.mp he' with ⟨e, heN, rfl⟩
      rw [Finset.mem_filter] at heN ⊢
      rcases heN.2 with ⟨p, q, rfl, hpx, hqx, hqy⟩
      have hSne : S.Nonempty := by
        by_contra hEmpty
        rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
        subst hEmpty
        have h0 : (slabClosestPairs (by omega : 0 < 2) ∅ 0).card ≤ 0 := by
          simpa using card_slabClosestPairs_le_choose (by omega : 0 < 2) ∅ 0
        have hEq : slabClosestPairs (by omega : 0 < 2) ∅ 0 = ∅ :=
          Finset.card_eq_zero.mp (by omega)
        simp only [Finset.card_empty] at heN
        rw [hEq] at heN; simp at heN
      obtain ⟨x, y, hxy, hcp⟩ := (mem_slabClosestPairs_self_iff (by omega) hgp.1 hSne).mp heN.1
      refine ⟨(mem_slabClosestPairs_self_iff (by omega) hgp'.1 (hSne.image flipY)).mpr
        ⟨x, y, hxy, ?_⟩, ?_⟩
      · rw [slabClosestPair_eq_some_iff] at hcp ⊢
        rcases hcp with ⟨a, ha, b, hb, hab, heq, hmin⟩
        rcases (mem_slabPoints (by omega)).mp ha with ⟨haS, ha1, ha2⟩
        rcases (mem_slabPoints (by omega)).mp hb with ⟨hbS, hb1, hb2⟩
        refine ⟨flipY a, (mem_slabPoints (by omega)).mpr
            ⟨Finset.mem_image_of_mem _ haS, by simpa [firstCoord_flipY] using ha1,
              by simpa [firstCoord_flipY] using ha2⟩,
          flipY b, (mem_slabPoints (by omega)).mpr
            ⟨Finset.mem_image_of_mem _ hbS, by simpa [firstCoord_flipY] using hb1,
              by simpa [firstCoord_flipY] using hb2⟩,
          fun h ↦ hab (flipY_injective h), congrArg (Sym2.map flipY) heq, ?_⟩
        intro u hu v hv huv hne
        rcases (mem_slabPoints (by omega)).mp hu with ⟨huS', hu1, hu2⟩
        rcases (mem_slabPoints (by omega)).mp hv with ⟨hvS', hv1, hv2⟩
        rcases Finset.mem_image.mp huS' with ⟨u', hu'S, rfl⟩
        rcases Finset.mem_image.mp hvS' with ⟨v', hv'S, rfl⟩
        rw [firstCoord_flipY] at hu1 hu2 hv1 hv2
        rw [dist_flipY, dist_flipY]
        exact hmin u' ((mem_slabPoints (by omega)).mpr ⟨hu'S, hu1, hu2⟩)
          v' ((mem_slabPoints (by omega)).mpr ⟨hv'S, hv1, hv2⟩)
          (fun h ↦ huv (congrArg flipY h)) (fun h ↦ hne (congrArg (Sym2.map flipY) h))
      · refine ⟨flipY p, flipY q, rfl, ?_, ?_, ?_⟩
        · simpa [flipY] using hpx
        · simpa [flipY] using hqx
        · simp [flipY]; linarith
    have hcardImg : (Eneg.image (Sym2.map flipY)).card = Eneg.card :=
      Finset.card_image_of_injective _ (Sym2.map.injective flipY_injective)
    calc
      Eneg.card = (Eneg.image (Sym2.map flipY)).card := hcardImg.symm
      _ ≤ S'.card := le_trans (Finset.card_le_card hsub') (hpos_bound S' hgp')
      _ = S.card := hcardS'
  calc
    (crossingPairs (by omega : 0 < 2) S ℓ).card
      ≤ (Epos ∪ Eneg).card := Finset.card_le_card hcover
    _ ≤ Epos.card + Eneg.card := Finset.card_union_le _ _
    _ ≤ S.card + S.card := Nat.add_le_add hpos_le hneg_le
    _ = 2 * S.card := by omega

/-! ### General `d ≥ 2` proof of Lemma `lem:gupta-higher-diminsions` (`main.tex:445-461`) -/

/-- Explicit linear constant `2 * wspdPackingConst d 3` for the number of crossing pairs in
`A(S, n)` across any vertical hyperplane in `ℝ^d`. -/
noncomputable def crossingConst (d : ℕ) : ℕ :=
  2 * wspdPackingConst d 3

/-- **Lemma `lem:gupta-higher-diminsions` (general `d ≥ 2`, `main.tex:371-373, 445-461`)**:
For any general-position set `S` of `n` points in `ℝ^d` (`d ≥ 1`) and any vertical hyperplane
`H_ℓ`, at most `crossingConst d * n = O_d(n)` pairs in `A(S, n)` cross `H_ℓ`. -/
theorem card_crossing_pairs_le {d : ℕ} (hd : 0 < d) {S : Finset (Point d)}
    (hgp : InGeneralPosition hd S) (ℓ : ℝ) :
    (crossingPairs hd S ℓ).card ≤ crossingConst d * S.card := by
  classical
  by_cases hSne : S.Nonempty
  · obtain ⟨W, hWlen⟩ := exists_wspd_card_le hd S (s := 3) (by norm_num)
    -- For each WSPD pair `(A, B)`, form up to two candidate crossing edges.
    let extremeEdge (A B : Finset (Point d)) : Option (Sym2 (Point d)) :=
      let AL := A.filter fun p ↦ firstCoord hd p < ℓ
      let BR := B.filter fun q ↦ ℓ < firstCoord hd q
      if h : AL.Nonempty ∧ BR.Nonempty then
        let a := (AL.exists_max_image (firstCoord hd) h.1).choose
        let b := (BR.exists_min_image (firstCoord hd) h.2).choose
        some s(a, b)
      else none
    let G : Finset (Sym2 (Point d)) :=
      (Finset.univ : Finset (Fin W.pairs.length)).biUnion fun i ↦
        (extremeEdge (W.pairs.get i).1 (W.pairs.get i).2).toFinset ∪
        (extremeEdge (W.pairs.get i).2 (W.pairs.get i).1).toFinset
    -- Every crossing pair `s(p, q) ∈ A(S, n)` belongs to `G`.
    have hsub : crossingPairs hd S ℓ ⊆ G := by
      intro e he
      rw [mem_crossingPairs] at he
      rcases he.2 with ⟨p, q, rfl, hpx, hqx⟩
      obtain ⟨x, y, _, hcp⟩ := (mem_slabClosestPairs_self_iff hd hgp.1 hSne).mp he.1
      rcases slabClosestPair_eq_some_iff hd |>.mp hcp with ⟨u, hu, v, hv, huv, heq, hmin⟩
      have hpS : p ∈ S := by
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact slabPoints_subset hd S x y hu
        · exact slabPoints_subset hd S x y hv
      have hqS : q ∈ S := by
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact slabPoints_subset hd S x y hv
        · exact slabPoints_subset hd S x y hu
      have hp_slab : p ∈ slabPoints hd S x y := by
        rw [Sym2.eq_iff] at heq; rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      have hq_slab : q ∈ slabPoints hd S x y := by
        rw [Sym2.eq_iff] at heq; rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      have hxp : x ≤ firstCoord hd p := ((mem_slabPoints hd).mp hp_slab).2.1
      have hqy : firstCoord hd q ≤ y := ((mem_slabPoints hd).mp hq_slab).2.2
      have hdist_uv : dist u v = dist p q := by
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact dist_comm _ _
      have hpq : p ≠ q := fun h ↦ by subst h; linarith
      obtain ⟨i, hi, _⟩ := W.covers_unique p hpS q hqS hpq
      -- Helper: if `p ∈ A`, `q ∈ B`, `IsWellSeparated 3 A B`, `A ⊆ S`, `B ⊆ S`, then
      -- `extremeEdge A B = some s(p, q)`.
      have hclaim : ∀ (A B : Finset (Point d)), A ⊆ S → B ⊆ S → IsWellSeparated 3 A B →
          p ∈ A → q ∈ B → extremeEdge A B = some s(p, q) := by
        intro A B hAS hBS hws hpA hqB
        dsimp only [extremeEdge]
        set AL := A.filter fun z ↦ firstCoord hd z < ℓ
        set BR := B.filter fun z ↦ ℓ < firstCoord hd z
        have hpAL : p ∈ AL := Finset.mem_filter.mpr ⟨hpA, hpx⟩
        have hqBR : q ∈ BR := Finset.mem_filter.mpr ⟨hqB, hqx⟩
        have hne : AL.Nonempty ∧ BR.Nonempty := ⟨⟨p, hpAL⟩, ⟨q, hqBR⟩⟩
        rw [dite_eq_left hne]
        set a := (AL.exists_max_image (firstCoord hd) hne.1).choose
        have haSpec := (AL.exists_max_image (firstCoord hd) hne.1).choose_spec
        have haA : a ∈ A := (Finset.mem_filter.mp haSpec.1).1
        have hax : firstCoord hd a < ℓ := (Finset.mem_filter.mp haSpec.1).2
        have hpa_x : firstCoord hd p ≤ firstCoord hd a := haSpec.2 p hpAL
        set b := (BR.exists_min_image (firstCoord hd) hne.2).choose
        have hbSpec := (BR.exists_min_image (firstCoord hd) hne.2).choose_spec
        have hbB : b ∈ B := (Finset.mem_filter.mp hbSpec.1).1
        have hbx : ℓ < firstCoord hd b := (Finset.mem_filter.mp hbSpec.1).2
        have hbq_x : firstCoord hd b ≤ firstCoord hd q := hbSpec.2 q hqBR
        have hpa : p = a := by
          by_contra hne_pa
          have ha_slab : a ∈ slabPoints hd S x y :=
            (mem_slabPoints hd).mpr ⟨hAS haA, le_trans hxp hpa_x, by linarith⟩
          have hlt_wspd : dist p a < dist p q :=
            hws.dist_lt_of_two_lt (by norm_num) hpA haA hqB hpq
          have hgt_cp : dist p q < dist p a := by
            rw [← hdist_uv]
            refine hmin p hp_slab a ha_slab hne_pa ?_
            rw [← heq]; intro hsym; rw [Sym2.eq_iff] at hsym
            rcases hsym with ⟨_, h2⟩ | ⟨h1, _⟩
            · subst h2; linarith
            · exact hpq h1
          linarith
        have hqb : q = b := by
          by_contra hne_qb
          have hb_slab : b ∈ slabPoints hd S x y :=
            (mem_slabPoints hd).mpr ⟨hBS hbB, by linarith, le_trans hbq_x hqy⟩
          have hws' : IsWellSeparated 3 B A := by
            rcases hws with ⟨c₁, c₂, ρ, hρ, h1, h2, hsep⟩
            exact ⟨c₂, c₁, ρ, hρ, h2, h1, by rw [dist_comm]; exact hsep⟩
          have hlt_wspd : dist q b < dist q p :=
            hws'.dist_lt_of_two_lt (by norm_num) hqB hbB hpA hpq.symm
          rw [dist_comm q p] at hlt_wspd
          have hgt_cp : dist p q < dist q b := by
            rw [← hdist_uv]
            refine hmin q hq_slab b hb_slab hne_qb ?_
            rw [← heq]; intro hsym; rw [Sym2.eq_iff] at hsym
            rcases hsym with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hpq h1.symm
            · subst h2; linarith
          linarith
        rw [hpa, hqb]
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
      have hws := W.well_separated _ (List.get_mem _ i)
      have hsub1 := W.left_subset _ (List.get_mem _ i)
      have hsub2 := W.right_subset _ (List.get_mem _ i)
      rcases hi with ⟨hp1, hq2⟩ | ⟨hp2, hq1⟩
      · apply Finset.mem_union_left
        rw [hclaim _ _ hsub1 hsub2 hws hp1 hq2]
        simp
      · apply Finset.mem_union_right
        have hws' : IsWellSeparated 3 (W.pairs.get i).2 (W.pairs.get i).1 := by
          rcases hws with ⟨c₁, c₂, ρ, hρ, h1, h2, hsep⟩
          exact ⟨c₂, c₁, ρ, hρ, h2, h1, by rw [dist_comm]; exact hsep⟩
        rw [hclaim _ _ hsub2 hsub1 hws' hp2 hq1]
        simp
    calc
      (crossingPairs hd S ℓ).card
        ≤ G.card := Finset.card_le_card hsub
      _ ≤ ∑ i : Fin W.pairs.length,
            ((extremeEdge (W.pairs.get i).1 (W.pairs.get i).2).toFinset ∪
              (extremeEdge (W.pairs.get i).2 (W.pairs.get i).1).toFinset).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin W.pairs.length, 2 := by
          apply Finset.sum_le_sum
          intro i _
          have h1 : (extremeEdge (W.pairs.get i).1 (W.pairs.get i).2).toFinset.card ≤ 1 := by
            cases extremeEdge (W.pairs.get i).1 (W.pairs.get i).2 <;> simp
          have h2 : (extremeEdge (W.pairs.get i).2 (W.pairs.get i).1).toFinset.card ≤ 1 := by
            cases extremeEdge (W.pairs.get i).2 (W.pairs.get i).1 <;> simp
          exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add h1 h2)
      _ = 2 * W.pairs.length := by simp [Nat.mul_comm]
      _ ≤ 2 * (wspdPackingConst d 3 * S.card) := Nat.mul_le_mul_left 2 hWlen
      _ = crossingConst d * S.card := by simp [crossingConst, Nat.mul_assoc]
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne
    subst hSne
    have h0 : (slabClosestPairs hd ∅ 0).card ≤ 0 := by
      simpa using card_slabClosestPairs_le_choose hd ∅ 0
    have hEq : slabClosestPairs hd ∅ 0 = ∅ := Finset.card_eq_zero.mp (by omega)
    have hCE : crossingPairs hd ∅ ℓ = ∅ := by
      ext e
      simp [mem_crossingPairs, hEq]
    simp [hCE]

/-! ### Divide-and-conquer upper bound (Theorem `thm:odak-set`, `main.tex:469-502`) -/

/-- Closest pairs arising from sub-slabs `⟦H_{a_i}, H_{a_j}⟧` with `lo ≤ i < j ≤ hi`. -/
private noncomputable def slabRangePairs {d : ℕ} (hd : 0 < d) (S : Finset (Point d)) {m : ℕ}
    (a : Fin (m + 1) → ℝ) (lo hi : ℕ) : Finset (Sym2 (Point d)) := by
  classical
  exact (((Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter
    fun ij ↦ lo ≤ ij.1.val ∧ ij.1 < ij.2 ∧ ij.2.val ≤ hi).biUnion fun ij ↦
      (slabClosestPair hd S (a ij.1) (a ij.2)).toFinset)

/-- Divide-and-conquer recurrence (`main.tex:489-491`): if `hi - lo ≤ M * 2^k` and no point of
`S` lies on any `H_{a_r}`, then at most `k * crossingConst d * |S_sub| + 2^k * C(M + 1, 2)`
distinct closest pairs occur in slabs `⟦H_{a_i}, H_{a_j}⟧` with `lo ≤ i < j ≤ hi`. -/
private theorem card_slabRangePairs_le {d : ℕ} (hd : 0 < d) {S : Finset (Point d)}
    (hgp : InGeneralPosition hd S) {m : ℕ} {a : Fin (m + 1) → ℝ} (ha : StrictMono a)
    (hNoBdry : ∀ r : Fin (m + 1), ∀ p ∈ S, firstCoord hd p ≠ a r)
    (k M : ℕ) :
    ∀ (lo hi : Fin (m + 1)), lo ≤ hi → hi.val - lo.val ≤ M * 2 ^ k →
      (slabRangePairs hd S a lo.val hi.val).card ≤
        k * crossingConst d * (slabPoints hd S (a lo) (a hi)).card +
          2 ^ k * (M + 1).choose 2 := by
  classical
  induction k with
  | zero =>
    intro lo hi hle hspan
    simp only [pow_zero, mul_one, zero_mul, zero_add, one_mul] at hspan ⊢
    let I := (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter
      fun ij ↦ lo.val ≤ ij.1.val ∧ ij.1 < ij.2 ∧ ij.2.val ≤ hi.val
    have hI_le : I.card ≤ (M + 1).choose 2 := by
      have hsub : I.image (fun ij ↦ ({ij.1.val - lo.val, ij.2.val - lo.val} : Finset ℕ)) ⊆
          (Finset.range (M + 1)).powersetCard 2 := by
        intro s hs
        rcases Finset.mem_image.mp hs with ⟨ij, hij, rfl⟩
        rw [Finset.mem_filter] at hij
        rw [Finset.mem_powersetCard]
        have hlt : ij.1.val < ij.2.val := hij.2.2.1
        refine ⟨?_, Finset.card_pair (by omega)⟩
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rw [Finset.mem_range]
        rcases ht with rfl | rfl <;> omega
      have hinj : Set.InjOn (fun ij : Fin (m + 1) × Fin (m + 1) ↦
          ({ij.1.val - lo.val, ij.2.val - lo.val} : Finset ℕ)) I := by
        intro ij₁ h₁ ij₂ h₂ heq
        rw [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
        have hlt₁ : ij₁.1.val < ij₁.2.val := h₁.2.2.1
        have hlt₂ : ij₂.1.val < ij₂.2.val := h₂.2.2.1
        dsimp only at heq
        have h1 : ij₁.1.val - lo.val ∈ ({ij₂.1.val - lo.val, ij₂.2.val - lo.val} : Finset ℕ) := by
          rw [← heq]; simp
        have h2 : ij₁.2.val - lo.val ∈ ({ij₂.1.val - lo.val, ij₂.2.val - lo.val} : Finset ℕ) := by
          rw [← heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · omega
        · exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
        · omega
        · omega
      calc
        I.card = (I.image (fun ij ↦ ({ij.1.val - lo.val, ij.2.val - lo.val} : Finset ℕ))).card :=
          (Finset.card_image_of_injOn hinj).symm
        _ ≤ ((Finset.range (M + 1)).powersetCard 2).card := Finset.card_le_card hsub
        _ = (M + 1).choose 2 := by rw [Finset.card_powersetCard, Finset.card_range]
    calc
      (slabRangePairs hd S a lo.val hi.val).card
        ≤ ∑ ij ∈ I, (slabClosestPair hd S (a ij.1) (a ij.2)).toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _ij ∈ I, 1 := Finset.sum_le_sum fun ij _ ↦ by
            cases slabClosestPair hd S (a ij.1) (a ij.2) <;> simp
      _ = I.card := by simp
      _ ≤ (M + 1).choose 2 := hI_le
  | succ k ih =>
    intro lo hi hle hspan
    let mid : Fin (m + 1) := ⟨(lo.val + hi.val) / 2, by have := hi.isLt; omega⟩
    have hlo_mid : lo ≤ mid := by rw [Fin.le_def]; dsimp [mid]; omega
    have hmid_hi : mid ≤ hi := by rw [Fin.le_def]; dsimp [mid]; omega
    have hspan2 : hi.val - lo.val ≤ 2 * (M * 2 ^ k) := by
      have : M * 2 ^ (k + 1) = 2 * (M * 2 ^ k) := by ring
      omega
    have hspan_l : mid.val - lo.val ≤ M * 2 ^ k := by
      dsimp [mid]; omega
    have hspan_r : hi.val - mid.val ≤ M * 2 ^ k := by
      dsimp [mid]; omega
    set S_sub := slabPoints hd S (a lo) (a hi)
    set S_l := slabPoints hd S (a lo) (a mid)
    set S_r := slabPoints hd S (a mid) (a hi)
    -- `S_l` and `S_r` are disjoint subsets of `S_sub`.
    have hSl_sub : S_l ⊆ S_sub := by
      intro p hp
      rcases (mem_slabPoints hd).mp hp with ⟨hpS, h1, h2⟩
      exact (mem_slabPoints hd).mpr ⟨hpS, h1, le_trans h2 (ha.monotone hmid_hi)⟩
    have hSr_sub : S_r ⊆ S_sub := by
      intro p hp
      rcases (mem_slabPoints hd).mp hp with ⟨hpS, h1, h2⟩
      exact (mem_slabPoints hd).mpr ⟨hpS, le_trans (ha.monotone hlo_mid) h1, h2⟩
    have hSlr_disj : Disjoint S_l S_r := by
      rw [Finset.disjoint_left]
      intro p hpl hpr
      rcases (mem_slabPoints hd).mp hpl with ⟨hpS, _, h2⟩
      rcases (mem_slabPoints hd).mp hpr with ⟨_, h1, _⟩
      exact hNoBdry mid p hpS (le_antisymm h2 h1)
    have hcard_lr : S_l.card + S_r.card ≤ S_sub.card := by
      rw [← Finset.card_union_of_disjoint hSlr_disj]
      exact Finset.card_le_card (Finset.union_subset hSl_sub hSr_sub)
    -- Every pair in `slabRangePairs lo hi` lies in the left/right subranges,
    -- or crosses `H_{a mid}` inside `A(S_sub, |S_sub|)`.
    let E_cross := crossingPairs hd S_sub (a mid)
    have hdecomp : slabRangePairs hd S a lo.val hi.val ⊆
        slabRangePairs hd S a lo.val mid.val ∪
        slabRangePairs hd S a mid.val hi.val ∪ E_cross := by
      intro e he
      simp only [slabRangePairs, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
        true_and, Option.mem_toFinset, Option.mem_def] at he
      rcases he with ⟨⟨i, j⟩, ⟨hloi, hij, hjhi⟩, hcp⟩
      rcases slabClosestPair_eq_some_iff hd |>.mp hcp with ⟨p, hp, q, hq, hpq, rfl, hmin⟩
      rcases (mem_slabPoints hd).mp hp with ⟨hpS, hpi, hpj⟩
      rcases (mem_slabPoints hd).mp hq with ⟨hqS, hqi, hqj⟩
      have hp_ne : firstCoord hd p ≠ a mid := hNoBdry mid p hpS
      have hq_ne : firstCoord hd q ≠ a mid := hNoBdry mid q hqS
      by_cases hjm : j ≤ mid
      · apply Finset.mem_union_left; apply Finset.mem_union_left
        simp only [slabRangePairs, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
          true_and, Option.mem_toFinset, Option.mem_def]
        exact ⟨(i, j), ⟨hloi, hij, hjm⟩, hcp⟩
      · by_cases hmi : mid ≤ i
        · apply Finset.mem_union_left; apply Finset.mem_union_right
          simp only [slabRangePairs, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
            true_and, Option.mem_toFinset, Option.mem_def]
          exact ⟨(i, j), ⟨hmi, hij, hjhi⟩, hcp⟩
        · have him : i < mid := lt_of_not_ge hmi
          have hmj : mid < j := lt_of_not_ge hjm
          rcases lt_or_gt_of_ne hp_ne with hpm | hmp <;>
            rcases lt_or_gt_of_ne hq_ne with hqm | hmq
          · -- Both `p, q` left of `a mid`: `s(p, q)` is unique closest pair in `⟦a i, a mid⟧`!
            apply Finset.mem_union_left; apply Finset.mem_union_left
            simp only [slabRangePairs, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
              true_and, Option.mem_toFinset, Option.mem_def]
            refine ⟨(i, mid), ⟨hloi, him, le_rfl⟩, ?_⟩
            rw [slabClosestPair_eq_some_iff]
            refine ⟨p, (mem_slabPoints hd).mpr ⟨hpS, hpi, le_of_lt hpm⟩,
              q, (mem_slabPoints hd).mpr ⟨hqS, hqi, le_of_lt hqm⟩, hpq, rfl, ?_⟩
            intro u hu v hv huv hne
            rcases (mem_slabPoints hd).mp hu with ⟨huS, hui, hum⟩
            rcases (mem_slabPoints hd).mp hv with ⟨hvS, hvi, hvm⟩
            exact hmin u ((mem_slabPoints hd).mpr ⟨huS, hui, le_trans hum (le_of_lt (ha hmj))⟩)
              v ((mem_slabPoints hd).mpr ⟨hvS, hvi, le_trans hvm (le_of_lt (ha hmj))⟩) huv hne
          · -- `p` left of `a mid`, `q` right of `a mid`: crosses `H_{a mid}` in `S_sub`!
            apply Finset.mem_union_right
            rw [mem_crossingPairs]
            refine ⟨?_, p, q, rfl, hpm, hmq⟩
            have hpSub : p ∈ S_sub := (mem_slabPoints hd).mpr
              ⟨hpS, le_trans (ha.monotone (by rw [Fin.le_def]; exact hloi)) hpi,
                le_trans hpj (ha.monotone (by rw [Fin.le_def]; exact hjhi))⟩
            have hSubNe : S_sub.Nonempty := ⟨p, hpSub⟩
            rw [mem_slabClosestPairs_self_iff hd (hgp.1.subset (slabPoints_subset hd S _ _)) hSubNe]
            refine ⟨a i, a j, ha hij, ?_⟩
            have hEq : slabPoints hd S_sub (a i) (a j) = slabPoints hd S (a i) (a j) := by
              ext u
              rw [mem_slabPoints, mem_slabPoints, mem_slabPoints]
              constructor
              · rintro ⟨⟨huS, _, _⟩, h1, h2⟩; exact ⟨huS, h1, h2⟩
              · rintro ⟨huS, h1, h2⟩
                exact ⟨⟨huS, le_trans (ha.monotone (by rw [Fin.le_def]; exact hloi)) h1,
                  le_trans h2 (ha.monotone (by rw [Fin.le_def]; exact hjhi))⟩, h1, h2⟩
            rw [slabClosestPair_eq_some_iff] at hcp ⊢
            rwa [hEq]
          · -- `q` left of `a mid`, `p` right of `a mid`: crosses `H_{a mid}` in `S_sub`!
            apply Finset.mem_union_right
            rw [mem_crossingPairs]
            refine ⟨?_, q, p, Sym2.eq_swap, hqm, hmp⟩
            have hpSub : p ∈ S_sub := (mem_slabPoints hd).mpr
              ⟨hpS, le_trans (ha.monotone (by rw [Fin.le_def]; exact hloi)) hpi,
                le_trans hpj (ha.monotone (by rw [Fin.le_def]; exact hjhi))⟩
            have hSubNe : S_sub.Nonempty := ⟨p, hpSub⟩
            rw [mem_slabClosestPairs_self_iff hd (hgp.1.subset (slabPoints_subset hd S _ _)) hSubNe]
            refine ⟨a i, a j, ha hij, ?_⟩
            have hEq : slabPoints hd S_sub (a i) (a j) = slabPoints hd S (a i) (a j) := by
              ext u
              rw [mem_slabPoints, mem_slabPoints, mem_slabPoints]
              constructor
              · rintro ⟨⟨huS, _, _⟩, h1, h2⟩; exact ⟨huS, h1, h2⟩
              · rintro ⟨huS, h1, h2⟩
                exact ⟨⟨huS, le_trans (ha.monotone (by rw [Fin.le_def]; exact hloi)) h1,
                  le_trans h2 (ha.monotone (by rw [Fin.le_def]; exact hjhi))⟩, h1, h2⟩
            rw [slabClosestPair_eq_some_iff] at hcp ⊢
            rwa [hEq]
          · -- Both `p, q` right of `a mid`: `s(p, q)` is unique closest pair in `⟦a mid, a j⟧`!
            apply Finset.mem_union_left; apply Finset.mem_union_right
            simp only [slabRangePairs, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
              true_and, Option.mem_toFinset, Option.mem_def]
            refine ⟨(mid, j), ⟨le_rfl, hmj, hjhi⟩, ?_⟩
            rw [slabClosestPair_eq_some_iff]
            refine ⟨p, (mem_slabPoints hd).mpr ⟨hpS, le_of_lt hmp, hpj⟩,
              q, (mem_slabPoints hd).mpr ⟨hqS, le_of_lt hmq, hqj⟩, hpq, rfl, ?_⟩
            intro u hu v hv huv hne
            rcases (mem_slabPoints hd).mp hu with ⟨huS, hum, huj⟩
            rcases (mem_slabPoints hd).mp hv with ⟨hvS, hvm, hvj⟩
            exact hmin u ((mem_slabPoints hd).mpr ⟨huS, le_trans (le_of_lt (ha him)) hum, huj⟩)
              v ((mem_slabPoints hd).mpr ⟨hvS, le_trans (le_of_lt (ha him)) hvm, hvj⟩) huv hne
    have hcross_le : E_cross.card ≤ crossingConst d * S_sub.card :=
      card_crossing_pairs_le hd (hgp.subset (slabPoints_subset hd S _ _)) (a mid)
    have hihl := ih lo mid hlo_mid hspan_l
    have hihr := ih mid hi hmid_hi hspan_r
    have hcard_le : (slabRangePairs hd S a lo.val hi.val).card ≤
        (slabRangePairs hd S a lo.val mid.val).card +
        (slabRangePairs hd S a mid.val hi.val).card + E_cross.card := by
      calc _ ≤ (slabRangePairs hd S a lo.val mid.val ∪
                slabRangePairs hd S a mid.val hi.val ∪ E_cross).card := Finset.card_le_card hdecomp
        _ ≤ (slabRangePairs hd S a lo.val mid.val ∪
                slabRangePairs hd S a mid.val hi.val).card + E_cross.card :=
            Finset.card_union_le _ _
        _ ≤ _ := Nat.add_le_add_right (Finset.card_union_le _ _) _
    have hmul_lr : k * crossingConst d * S_l.card + k * crossingConst d * S_r.card ≤
        k * crossingConst d * S_sub.card := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left _ hcard_lr
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    have hstep : (k + 1) * crossingConst d * S_sub.card =
        k * crossingConst d * S_sub.card + crossingConst d * S_sub.card := by ring
    rw [hpow, hstep]
    linarith

/-- Explicit non-asymptotic upper bound for `f_d(n, m)` whenever `1 ≤ m ≤ n` and `n ≤ m^2`:
`f_d(n, m) ≤ 5 * n + 2 * crossingConst d * n * log_2(m / √n)`. -/
theorem maxClosestPairs_le_upper {d : ℕ} (hd : 0 < d) {n m : ℕ}
    (hm1 : 1 ≤ m) (hmn : m ≤ n) (hsq : n ≤ m ^ 2) :
    (maxClosestPairs d hd n m : ℝ) ≤
      5 * (n : ℝ) + 2 * (crossingConst d : ℝ) * (n : ℝ) *
        Real.logb 2 ((m : ℝ) / Real.sqrt n) := by
  classical
  obtain ⟨S, hcardS, hgp, hmaxEq⟩ := exists_inGeneralPosition_card_eq_maxClosestPairs hd n m
  obtain ⟨a, ha⟩ := exists_isSlabPartition hd hgp.1 hm1
  -- Show no point of `S` lies on any boundary `a r`.
  have hNoBdry : ∀ r : Fin (m + 1), ∀ p ∈ S, firstCoord hd p ≠ a r := by
    have hdisj : ∀ k₁ k₂ : Fin m, k₁ ≠ k₂ →
        Disjoint (slabPointsOpen hd S (a k₁.castSucc) (a k₁.succ))
          (slabPointsOpen hd S (a k₂.castSucc) (a k₂.succ)) := by
      intro k₁ k₂ hne
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rcases (mem_slabPointsOpen hd).mp hp₁ with ⟨_, _, h1r⟩
      rcases (mem_slabPointsOpen hd).mp hp₂ with ⟨_, h2l, _⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : a k₁.succ ≤ a k₂.castSucc :=
          ha.1.monotone (show k₁.succ ≤ k₂.castSucc by rw [Fin.le_def]; simp; omega)
        linarith
      · have : a k₂.succ ≤ a k₁.castSucc :=
          ha.1.monotone (show k₂.succ ≤ k₁.castSucc by rw [Fin.le_def]; simp; omega)
        rcases (mem_slabPointsOpen hd).mp hp₁ with ⟨_, h1l, _⟩
        rcases (mem_slabPointsOpen hd).mp hp₂ with ⟨_, _, h2r⟩
        linarith
    have hunion_eq : Finset.univ.biUnion
        (fun k : Fin m ↦ slabPointsOpen hd S (a k.castSucc) (a k.succ)) = S := by
      apply Finset.eq_of_subset_of_card_le
      · intro p hp; rcases Finset.mem_biUnion.mp hp with ⟨k, _, hpk⟩
        exact ((mem_slabPointsOpen hd).mp hpk).1
      · rw [Finset.card_biUnion (fun k₁ _ k₂ _ hne ↦ hdisj k₁ k₂ hne)]
        simp_rw [ha.2]
        rw [Fin.sum_univ_eq_sum_range (fun k ↦ blockSize S.card m k) m, sum_blockSize,
          Nat.mul_div_right S.card (by omega)]
    intro r p hp heq
    rw [← hunion_eq, Finset.mem_biUnion] at hp
    rcases hp with ⟨t, _, hpt⟩
    rcases (mem_slabPointsOpen hd).mp hpt with ⟨_, h1, h2⟩
    rw [heq] at h1 h2
    have h1' : t.castSucc < r := ha.1.lt_iff_lt.mp h1
    have h2' : r < t.succ := ha.1.lt_iff_lt.mp h2
    rw [Fin.lt_def, Fin.val_castSucc] at h1'
    rw [Fin.lt_def, Fin.val_succ] at h2'
    omega
  -- Choose `k = Nat.log 2 (m^2 / n)` and `M = (m + 2^k - 1) / 2^k`.
  have hn_pos : 0 < n := by omega
  set k : ℕ := Nat.log 2 (m ^ 2 / n)
  have hq_pos : 1 ≤ m ^ 2 / n := Nat.div_pos hsq hn_pos
  have h2k_le : 2 ^ k ≤ m ^ 2 / n := Nat.pow_log_le_self 2 (by omega)
  have hlt_2k1 : m ^ 2 / n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h2k_pos : 0 < 2 ^ k := by positivity
  set M : ℕ := (m + 2 ^ k - 1) / 2 ^ k
  have hm_le_M2k : m ≤ M * 2 ^ k := by
    have hdiv : 2 ^ k * M + (m + 2 ^ k - 1) % 2 ^ k = m + 2 ^ k - 1 :=
      Nat.div_add_mod (m + 2 ^ k - 1) (2 ^ k)
    have hmod := Nat.mod_lt (m + 2 ^ k - 1) h2k_pos
    have hcomm : 2 ^ k * M = M * 2 ^ k := Nat.mul_comm _ _
    omega
  have hM_le : M ≤ m / 2 ^ k + 1 := by
    have hdiv : 2 ^ k * M + (m + 2 ^ k - 1) % 2 ^ k = m + 2 ^ k - 1 :=
      Nat.div_add_mod (m + 2 ^ k - 1) (2 ^ k)
    have hdiv2 := Nat.div_add_mod m (2 ^ k)
    have hmod2 := Nat.mod_lt m h2k_pos
    by_contra hgt
    push Not at hgt
    have hmul : 2 ^ k * (m / 2 ^ k + 2) ≤ 2 ^ k * M := Nat.mul_le_mul_left _ hgt
    have hexp : 2 ^ k * (m / 2 ^ k + 2) = 2 ^ k * (m / 2 ^ k) + 2 ^ k + 2 ^ k := by ring
    omega
  -- Apply `card_slabRangePairs_le` on `[0, m]`.
  have hrec := card_slabRangePairs_le hd hgp ha.1 hNoBdry k M ⟨0, by omega⟩ ⟨m, by omega⟩
    (by rw [Fin.le_def]; simp) (by simpa using hm_le_M2k)
  have hrange_eq : slabRangePairs hd S a 0 m = slabClosestPairs hd S m := by
    rw [slabClosestPairs_eq_with hd hgp.1 hm1 ha]
    ext e
    rw [mem_slabClosestPairsWith]
    simp only [slabRangePairs, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, Option.mem_toFinset, Option.mem_def]
    constructor
    · rintro ⟨⟨i, j⟩, ⟨_, hij, _⟩, he'⟩; exact ⟨i, j, hij, he'⟩
    · rintro ⟨i, j, hij, he'⟩
      exact ⟨(i, j), ⟨Nat.zero_le _, hij, Nat.le_of_lt_succ j.isLt⟩, he'⟩
  rw [hrange_eq, hmaxEq] at hrec
  have hSsub_le : (slabPoints hd S (a ⟨0, by omega⟩) (a ⟨m, by omega⟩)).card ≤ n := by
    rw [← hcardS]; exact Finset.card_le_card (slabPoints_subset hd S _ _)
  have hchoose_le : 2 * (M + 1).choose 2 ≤ (M + 1) ^ 2 := by
    rw [Nat.choose_two_right]
    simp only [Nat.add_sub_cancel]
    have hle : (M + 1) * M ≤ (M + 1) ^ 2 := by nlinarith
    have := Nat.mul_div_le ((M + 1) * M) 2
    omega
  -- Cast to `ℝ` and bound both terms cleanly.
  have h2k_leR : (2 ^ k : ℝ) ≤ (m : ℝ) ^ 2 / (n : ℝ) := by
    have h1 : (2 ^ k : ℝ) ≤ ((m ^ 2 / n : ℕ) : ℝ) := by exact_mod_cast h2k_le
    have h2 : ((m ^ 2 / n : ℕ) : ℝ) ≤ (m : ℝ) ^ 2 / (n : ℝ) := by
      have : ((m ^ 2 / n : ℕ) : ℝ) * (n : ℝ) ≤ (m : ℝ) ^ 2 := by
        exact_mod_cast Nat.div_mul_le_self (m ^ 2) n
      exact (le_div_iff₀ (Nat.cast_pos.mpr hn_pos)).mpr this
    linarith
  have h2k_gtR : (m : ℝ) ^ 2 / (n : ℝ) < 2 * (2 ^ k : ℝ) := by
    have hdiv : m ^ 2 < (m ^ 2 / n + 1) * n := by
      have h1 := Nat.div_add_mod (m ^ 2) n
      have h2 := Nat.mod_lt (m ^ 2) hn_pos
      have : (m ^ 2 / n + 1) * n = n * (m ^ 2 / n) + n := by ring
      omega
    have hlt2 : m ^ 2 < 2 ^ (k + 1) * n := lt_of_lt_of_le hdiv (Nat.mul_le_mul_right n hlt_2k1)
    have hlt2R : (m : ℝ) ^ 2 < (2 * (2 ^ k : ℝ)) * (n : ℝ) := by
      have hcast : ((m ^ 2 : ℕ) : ℝ) < ((2 ^ (k + 1) * n : ℕ) : ℝ) := by exact_mod_cast hlt2
      push_cast [pow_succ] at hcast
      linarith
    exact (div_lt_iff₀ (Nat.cast_pos.mpr hn_pos)).mpr hlt2R
  have hleaf_term : (2 ^ k * (M + 1).choose 2 : ℝ) ≤ 5 * (n : ℝ) := by
    have h1 : (2 * (M + 1).choose 2 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hchoose_le
    have hM_R : (M : ℝ) ≤ (m : ℝ) / (2 ^ k : ℝ) + 1 := by
      have h1' : (M : ℝ) ≤ ((m / 2 ^ k : ℕ) : ℝ) + 1 := by exact_mod_cast hM_le
      have h2' : ((m / 2 ^ k : ℕ) : ℝ) ≤ (m : ℝ) / (2 ^ k : ℝ) := by
        have : ((m / 2 ^ k : ℕ) : ℝ) * (2 ^ k : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast Nat.div_mul_le_self m (2 ^ k)
        exact (le_div_iff₀ (by positivity)).mpr this
      linarith
    have hM1 : ((M + 1 : ℕ) : ℝ) ≤ (m : ℝ) / (2 ^ k : ℝ) + 2 := by push_cast; linarith
    have hM1sq : ((M + 1 : ℕ) : ℝ) ^ 2 ≤ ((m : ℝ) / (2 ^ k : ℝ) + 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hM1 2
    have h2k_posR : (0 : ℝ) < 2 ^ k := by positivity
    have h2k_neR : (2 ^ k : ℝ) ≠ 0 := ne_of_gt h2k_posR
    have hexpand : (2 ^ k : ℝ) * ((m : ℝ) / (2 ^ k : ℝ) + 2) ^ 2 =
        (m : ℝ) ^ 2 / (2 ^ k : ℝ) + 4 * (m : ℝ) + 4 * (2 ^ k : ℝ) := by
      field_simp [h2k_neR]
      ring
    have hm_le_nR : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    have h2k_le_nR : (2 ^ k : ℝ) ≤ (n : ℝ) := by
      have hm2_le : (m : ℝ) ^ 2 / (n : ℝ) ≤ (n : ℝ) := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr hn_pos)]
        nlinarith
      linarith
    have hm2_div_2k : (m : ℝ) ^ 2 / (2 ^ k : ℝ) ≤ 2 * (n : ℝ) := by
      rw [div_le_iff₀ h2k_posR]
      have hlt' := (div_lt_iff₀ (Nat.cast_pos.mpr hn_pos)).mp h2k_gtR
      linarith
    have hdouble : 2 * ((2 ^ k : ℝ) * ((M + 1).choose 2 : ℝ)) ≤ 10 * (n : ℝ) := by
      calc
        2 * ((2 ^ k : ℝ) * ((M + 1).choose 2 : ℝ))
          = (2 ^ k : ℝ) * (2 * ((M + 1).choose 2 : ℝ)) := by ring
        _ ≤ (2 ^ k : ℝ) * ((M + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
        _ ≤ (2 ^ k : ℝ) * ((m : ℝ) / (2 ^ k : ℝ) + 2) ^ 2 :=
            mul_le_mul_of_nonneg_left hM1sq (le_of_lt h2k_posR)
        _ = (m : ℝ) ^ 2 / (2 ^ k : ℝ) + 4 * (m : ℝ) + 4 * (2 ^ k : ℝ) := hexpand
        _ ≤ 2 * (n : ℝ) + 4 * (n : ℝ) + 4 * (n : ℝ) := by linarith
        _ = 10 * (n : ℝ) := by ring
    linarith
  have hk_le_log : (k : ℝ) ≤ 2 * Real.logb 2 ((m : ℝ) / Real.sqrt n) := by
    have hm_posR : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hn_posR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_posR
    have hrat_eq : ((m : ℝ) / Real.sqrt n) ^ 2 = (m : ℝ) ^ 2 / (n : ℝ) := by
      rw [div_pow, Real.sq_sqrt (le_of_lt hn_posR)]
    have h2k_rpow : (2 : ℝ) ^ (k : ℝ) ≤ ((m : ℝ) / Real.sqrt n) ^ 2 := by
      rw [hrat_eq, Real.rpow_natCast]
      exact h2k_leR
    have hlog1 : (k : ℝ) ≤ Real.logb 2 (((m : ℝ) / Real.sqrt n) ^ 2) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
      exact h2k_rpow
    rw [Real.logb_pow] at hlog1
    simpa using hlog1
  have hrecR : (maxClosestPairs d hd n m : ℝ) ≤
      (k : ℝ) * (crossingConst d : ℝ) * (n : ℝ) + (2 ^ k * (M + 1).choose 2 : ℝ) := by
    have h1 : maxClosestPairs d hd n m ≤
        k * crossingConst d * n + 2 ^ k * (M + 1).choose 2 :=
      le_trans hrec (Nat.add_le_add_right (Nat.mul_le_mul_left _ hSsub_le) _)
    exact_mod_cast h1
  have hcn_nonneg : 0 ≤ (crossingConst d : ℝ) * (n : ℝ) := by positivity
  calc
    (maxClosestPairs d hd n m : ℝ)
      ≤ (k : ℝ) * (crossingConst d : ℝ) * (n : ℝ) + (2 ^ k * (M + 1).choose 2 : ℝ) := hrecR
    _ ≤ (2 * Real.logb 2 ((m : ℝ) / Real.sqrt n)) * ((crossingConst d : ℝ) * (n : ℝ)) +
          5 * (n : ℝ) := by nlinarith
    _ = 5 * (n : ℝ) + 2 * (crossingConst d : ℝ) * (n : ℝ) *
          Real.logb 2 ((m : ℝ) / Real.sqrt n) := by ring

/-- **Theorem `thm:odak-set`** (`main.tex:469-502`):
Let `d ≥ 2` be a constant, and let `c > 1` be any threshold (capturing `m = ω(√n)`). There
exists a constant `C > 0` depending only on `d` and `c` such that for all `1 ≤ m ≤ n` with
`c * √n ≤ m`, `f_d(n, m) ≤ C * n * log(m / √n)`. -/
theorem theorem_odak_set {d : ℕ} (hd : 2 ≤ d) {c : ℝ} (hc : 1 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ n m : ℕ, 1 ≤ m → m ≤ n → c * Real.sqrt n ≤ (m : ℝ) →
      (maxClosestPairs d (by omega) n m : ℝ) ≤
        C * (n : ℝ) * Real.log ((m : ℝ) / Real.sqrt n) := by
  have hlogc : 0 < Real.log c := Real.log_pos hc
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C : ℝ := 5 / Real.log c + 2 * (crossingConst d : ℝ) / Real.log 2
  refine ⟨C, by positivity, fun n m hm1 hmn hcm ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hrat_ge : c ≤ (m : ℝ) / Real.sqrt n := (le_div_iff₀ hsq_pos).mpr hcm
  have hlog_ge : Real.log c ≤ Real.log ((m : ℝ) / Real.sqrt n) :=
    Real.log_le_log (by linarith) hrat_ge
  have hsq_nat : n ≤ m ^ 2 := by
    have h1 : (n : ℝ) ≤ (m : ℝ) ^ 2 := by
      have h1' : Real.sqrt n ≤ (m : ℝ) := by nlinarith
      have h2' := pow_le_pow_left₀ (le_of_lt hsq_pos) h1' 2
      rwa [Real.sq_sqrt (le_of_lt hn_pos)] at h2'
    exact_mod_cast h1
  have hup := maxClosestPairs_le_upper (by omega : 0 < d) hm1 hmn hsq_nat
  unfold Real.logb at hup
  have h5 : 5 * (n : ℝ) ≤ (5 / Real.log c) * (n : ℝ) * Real.log ((m : ℝ) / Real.sqrt n) := by
    have hdiv : 1 ≤ Real.log ((m : ℝ) / Real.sqrt n) / Real.log c :=
      (one_le_div hlogc).mpr hlog_ge
    calc 5 * (n : ℝ) = 5 * (n : ℝ) * 1 := by ring
      _ ≤ 5 * (n : ℝ) * (Real.log ((m : ℝ) / Real.sqrt n) / Real.log c) :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = (5 / Real.log c) * (n : ℝ) * Real.log ((m : ℝ) / Real.sqrt n) := by ring
  dsimp only [C]
  have hrew : 2 * (crossingConst d : ℝ) * (n : ℝ) *
      (Real.log ((m : ℝ) / Real.sqrt n) / Real.log 2) =
      (2 * (crossingConst d : ℝ) / Real.log 2) * (n : ℝ) *
        Real.log ((m : ℝ) / Real.sqrt n) := by
    ring
  linarith

end Papers.arxiv_2502_17600
