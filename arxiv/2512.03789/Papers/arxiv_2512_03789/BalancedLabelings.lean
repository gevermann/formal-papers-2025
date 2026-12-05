module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamil Asgarli, Sara Krehbiel, Simon
   MacLean, Gjergji Zaimi, "Extremal diameters of 3-coloring graphs of trees", arXiv:2512.03789,
   https://arxiv.org/abs/2512.03789. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_03789.Basic

import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Balanced Labelings and Distance in the 3-Coloring Graph

This module formalizes Section 2 (`sec:balanced-labelings`) of `arXiv:2512.03789`, connecting
distances and diameter in the 3-coloring graph $\mathcal{C}_3(T)$ of a finite tree $T$ to the
$L_1$-norms of compatible and balanced integer labelings.

## Main declarations

- `Papers.arxiv_2512_03789.IsCompatible.add_three_mul` and
  `Papers.arxiv_2512_03789.exists_int_eq_add_three_mul_of_isCompatible`: characterization of the
  fiber $D(f, g)$ as a uniform $3\mathbb{Z}$-shift lattice (`lem:shift-3m`).
- `Papers.arxiv_2512_03789.exists_isCompatible_of_isLabeling`: every integer labeling of a finite
  tree $T$ belongs to $D(f, g)$ for some proper 3-colorings $f, g$ (`lem:homs-representable`).
- `Papers.arxiv_2512_03789.exists_isCompatible`: every pair of proper 3-colorings of a finite
  tree admits a compatible integer labeling.
- `Papers.arxiv_2512_03789.isBalanced_iff_min_of_isCompatible`: equivalence between `h` being
  balanced and minimizing $\|h'\|_1$ over $D(f, g)$ (`eq:convex-balanced`).
- `Papers.arxiv_2512_03789.HasOppositeEdges` and
  `Papers.arxiv_2512_03789.not_hasOppositeEdges_of_isShortestWalk`: no shortest walk in
  $\mathcal{C}_3(G)$ toggles the same vertex in opposite directions (`lem:opposite-edges`).
- `Papers.arxiv_2512_03789.toggleCount`, `Papers.arxiv_2512_03789.stepDir`,
  `Papers.arxiv_2512_03789.RealizesLabeling`, and
  `Papers.arxiv_2512_03789.exists_walk_length_eq_l1Norm`: realization of any $h \in D(f_1, f_2)$
  by a walk of length $\|h\|_1$ toggling each vertex $w$ exactly $|h(w)|$ times in direction
  $\mathrm{sign}(h(w))$ with no opposite edges (`lem:path-norm`).
- `Papers.arxiv_2512_03789.connected_threeColoringGraph`,
  `Papers.arxiv_2512_03789.dist_threeColoringGraph_le_l1Norm`,
  `Papers.arxiv_2512_03789.exists_isCompatible_l1Norm_eq_dist`, and
  `Papers.arxiv_2512_03789.dist_threeColoringGraph_eq_sInf`: characterization of graph distance
  in $\mathcal{C}_3(T)$ as $\min_{h \in D(f, g)} \|h\|_1$ (`thm:labelings`).
- `Papers.arxiv_2512_03789.l1Norm_le_diam_of_isBalanced`,
  `Papers.arxiv_2512_03789.exists_isBalanced_l1Norm_eq_diam`, and
  `Papers.arxiv_2512_03789.diam_threeColoringGraph_eq_sSup`: characterization of
  $\mathrm{diam}(\mathcal{C}_3(T))$ as the maximum $L_1$-norm of a balanced labeling
  (`cor:balanced`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_03789

open SimpleGraph Finset

section ShiftAndExistence

variable {V : Type*}

/-- Shifting an `(f, g)`-compatible labeling by `3 * m` remains `(f, g)`-compatible
(`lem:shift-3m`, forward direction). -/
lemma IsCompatible.add_three_mul {G : SimpleGraph V} {f g : G.Coloring (ZMod 3)} {h : V → ℤ}
    (hh : IsCompatible f g h) (m : ℤ) : IsCompatible f g (fun v ↦ h v + 3 * m) :=
  ⟨hh.1.add_const (3 * m), fun v ↦ by simp [hh.2 v, show (3 : ZMod 3) = 0 from rfl]⟩

/-- Any two `(f, g)`-compatible labelings on a tree differ by a uniform constant multiple of `3`
(`lem:shift-3m`, converse direction). -/
theorem exists_int_eq_add_three_mul_of_isCompatible {T : SimpleGraph V} (hT : T.IsTree)
    {f g : T.Coloring (ZMod 3)} {h h' : V → ℤ}
    (hh : IsCompatible f g h) (hh' : IsCompatible f g h') :
    ∃ m : ℤ, ∀ v : V, h' v = h v + 3 * m := by
  have hdvd : ∀ v : V, (3 : ℤ) ∣ h' v - h v := fun v ↦ by
    rw [← Nat.cast_ofNat (n := 3), ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [hh.2 v, hh'.2 v]
  have hadj_eq : ∀ ⦃u v : V⦄, T.Adj u v → h' u - h u = h' v - h v := by
    intro u v huv
    obtain ⟨ku, hku⟩ := hdvd u; obtain ⟨kv, hkv⟩ := hdvd v
    have hdiff : |(h' u - h u) - (h' v - h v)| ≤ 2 := by
      have hrew : (h' u - h u) - (h' v - h v) = (h' u - h' v) - (h u - h v) := by ring
      rw [hrew]; exact (abs_sub _ _).trans (by linarith [hh'.1 huv, hh.1 huv])
    rw [hku, hkv] at hdiff
    have hmul : |3 * (ku - kv)| ≤ 2 := by convert hdiff using 2; ring
    have hzero : ku - kv = 0 := by
      rcases lt_trichotomy (ku - kv) 0 with hlt | heq | hgt
      · have := abs_of_nonpos (show 3 * (ku - kv) ≤ 0 by linarith); linarith
      · exact heq
      · have := abs_of_nonneg (show 0 ≤ 3 * (ku - kv) by linarith); linarith
    rw [hku, hkv, sub_eq_zero.mp hzero]
  have hwalk_eq : ∀ {u v : V}, T.Walk u v → h' u - h u = h' v - h v := by
    intro u v p; induction p with | nil => rfl | cons hadj _ ih => exact (hadj_eq hadj).trans ih
  let v₀ : V := hT.connected.nonempty.some
  obtain ⟨m, hm⟩ := hdvd v₀
  refine ⟨m, fun v ↦ ?_⟩
  obtain ⟨p⟩ := hT.connected v v₀
  linarith [hwalk_eq p]

private lemma zmod_three_cases (d : ZMod 3) : d = 0 ∨ d = 1 ∨ d = -1 := by revert d; decide

private lemma exists_zmod_three_sub_eq (a b d : ZMod 3) :
    ∃ x y : ZMod 3, x ≠ a ∧ y ≠ b ∧ d = y - x := by revert a b d; decide

private lemma exists_int_abs_sub_le_one_and_cast_eq (u : ℤ) (d : ZMod 3) :
    ∃ c : ℤ, |c - u| ≤ 1 ∧ (c : ZMod 3) = d := by
  rcases zmod_three_cases (d - (u : ZMod 3)) with h0 | h1 | hm1
  · exact ⟨u, by simp, (sub_eq_zero.mp h0).symm⟩
  · exact ⟨u + 1, by norm_num, by push_cast; linear_combination -h1⟩
  · exact ⟨u - 1, by norm_num, by push_cast; linear_combination -hm1⟩

private def extendLeafColoring [DecidableEq V] {T : SimpleGraph V} {v u : V}
    (hu_ne : u ≠ v) (hu_uniq : ∀ w : V, T.Adj v w → w = u)
    (c' : (T.induce ({v}ᶜ : Set V)).Coloring (ZMod 3))
    (cv : ZMod 3) (hcv : cv ≠ c' ⟨u, hu_ne⟩) : T.Coloring (ZMod 3) where
  toFun x := if hx : x = v then cv else c' ⟨x, hx⟩
  map_rel' {a b} hab := by
    by_cases ha : a = v
    · subst ha; have hbu := hu_uniq b hab; subst hbu; simp [hu_ne, hcv]
    · by_cases hb : b = v
      · subst hb; have hau := hu_uniq a hab.symm; subst hau; simp [hu_ne, hcv.symm]
      · simp only [ha, hb, ↓reduceDIte]
        exact c'.valid (show (T.induce ({v}ᶜ : Set V)).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab)

private lemma extendLeafColoring_self [DecidableEq V] {T : SimpleGraph V} {v u : V}
    (hu_ne : u ≠ v) (hu_uniq : ∀ w : V, T.Adj v w → w = u)
    (c' : (T.induce ({v}ᶜ : Set V)).Coloring (ZMod 3))
    (cv : ZMod 3) (hcv : cv ≠ c' ⟨u, hu_ne⟩) :
    extendLeafColoring hu_ne hu_uniq c' cv hcv v = cv := by simp [extendLeafColoring]

private lemma extendLeafColoring_of_ne [DecidableEq V] {T : SimpleGraph V} {v u : V}
    (hu_ne : u ≠ v) (hu_uniq : ∀ w : V, T.Adj v w → w = u)
    (c' : (T.induce ({v}ᶜ : Set V)).Coloring (ZMod 3))
    (cv : ZMod 3) (hcv : cv ≠ c' ⟨u, hu_ne⟩) {x : V} (hx : x ∈ ({v}ᶜ : Set V)) :
    extendLeafColoring hu_ne hu_uniq c' cv hcv x = c' ⟨x, hx⟩ := by
  have hx' : x ≠ v := hx; simp [extendLeafColoring, hx']

private lemma card_compl_singleton_lt [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card {x : V // x ∈ ({v}ᶜ : Set V)} < Fintype.card V := by
  have h1 : Fintype.card {x : V // x ∈ ({v}ᶜ : Set V)} =
      Fintype.card V - Fintype.card {x : V // x = v} :=
    Fintype.card_subtype_compl (fun x : V ↦ x = v)
  have h2 : Fintype.card {x : V // x = v} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨v, rfl⟩, fun ⟨_, hx⟩ ↦ Subtype.ext hx⟩
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  omega

private structure LeafRemoval [Fintype V] [DecidableEq V] (T : SimpleGraph V) where
  v : V
  u : V
  huv : T.Adj v u
  hu_uniq : ∀ w : V, T.Adj v w → w = u
  hT' : (T.induce ({v}ᶜ : Set V)).IsTree
  hcard_lt : Fintype.card {x : V // x ∈ ({v}ᶜ : Set V)} < Fintype.card V

private lemma exists_leafRemoval [Fintype V] [DecidableEq V] [Nontrivial V]
    {T : SimpleGraph V} (hT : T.IsTree) : Nonempty (LeafRemoval T) := by
  classical
  obtain ⟨v, hdeg⟩ := hT.exists_vert_degree_one_of_nontrivial
  obtain ⟨u, huv, hu_uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg
  exact ⟨⟨v, u, huv, hu_uniq,
    ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hdeg, hT.isAcyclic.induce {v}ᶜ⟩,
    card_compl_singleton_lt v⟩⟩

/-- Every integer labeling of a finite tree $T$ is $(f, g)$-compatible for some pair of proper
3-colorings $f, g$ of $T$ (`lem:homs-representable`). -/
theorem exists_isCompatible_of_isLabeling [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {h : V → ℤ} (hh : IsLabeling T h) :
    ∃ f g : T.Coloring (ZMod 3), IsCompatible f g h := by
  have := Fintype.ofFinite V
  induction hcard : Fintype.card V using Nat.strong_induction_on generalizing V T with
  | ind n ih =>
    cases subsingleton_or_nontrivial V with
    | inl _ =>
      let v₀ : V := hT.connected.nonempty.some
      refine ⟨⟨fun _ ↦ 0, fun hab ↦ absurd (Subsingleton.elim _ _) hab.ne⟩,
        ⟨fun _ ↦ (h v₀ : ZMod 3), fun hab ↦ absurd (Subsingleton.elim _ _) hab.ne⟩,
        hh, fun w ↦ by rw [Subsingleton.elim w v₀]; simp⟩
    | inr _ =>
      classical
      obtain ⟨lr⟩ := exists_leafRemoval hT
      obtain ⟨f', g', hfg'⟩ :=
        ih _ (hcard ▸ lr.hcard_lt) lr.hT' (hh.induce {lr.v}ᶜ) inferInstance rfl
      obtain ⟨cf, cg, hcf, hcg, hdiff⟩ := exists_zmod_three_sub_eq
        (f' ⟨lr.u, lr.huv.ne.symm⟩) (g' ⟨lr.u, lr.huv.ne.symm⟩) (h lr.v : ZMod 3)
      refine ⟨extendLeafColoring lr.huv.ne.symm lr.hu_uniq f' cf hcf,
        extendLeafColoring lr.huv.ne.symm lr.hu_uniq g' cg hcg, hh, fun x ↦ ?_⟩
      by_cases hx : x = lr.v
      · subst hx; simp [extendLeafColoring_self, hdiff]
      · simp only [extendLeafColoring_of_ne _ _ _ _ _ hx]; exact hfg'.2 ⟨x, hx⟩

/-- Every pair of proper 3-colorings of a finite tree admits a compatible integer labeling. -/
theorem exists_isCompatible [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (f g : T.Coloring (ZMod 3)) : ∃ h : V → ℤ, IsCompatible f g h := by
  have := Fintype.ofFinite V
  induction hcard : Fintype.card V using Nat.strong_induction_on generalizing V T with
  | ind n ih =>
    cases subsingleton_or_nontrivial V with
    | inl _ =>
      let v₀ : V := hT.connected.nonempty.some
      let c : ℤ := ((g v₀ - f v₀).val : ℤ)
      refine ⟨fun _ ↦ c, fun {a b} hab ↦ absurd (Subsingleton.elim a b) hab.ne,
        fun w ↦ by rw [Subsingleton.elim w v₀]; simp [c]⟩
    | inr _ =>
      classical
      obtain ⟨lr⟩ := exists_leafRemoval hT
      let f' := f.comp (Embedding.induce ({lr.v}ᶜ : Set V)).toHom
      let g' := g.comp (Embedding.induce ({lr.v}ᶜ : Set V)).toHom
      obtain ⟨h', hh'⟩ := ih _ (hcard ▸ lr.hcard_lt) lr.hT' f' g' inferInstance rfl
      obtain ⟨cv, hcv_abs, hcv_mod⟩ :=
        exists_int_abs_sub_le_one_and_cast_eq (h' ⟨lr.u, lr.huv.ne.symm⟩) (g lr.v - f lr.v)
      let h : V → ℤ := fun x ↦ if hx : x = lr.v then cv else h' ⟨x, hx⟩
      refine ⟨h, fun {a b} hab ↦ ?_, fun x ↦ ?_⟩
      · by_cases ha : a = lr.v
        · subst ha; have hbu := lr.hu_uniq b hab; subst hbu
          simpa [h, lr.huv.ne.symm] using hcv_abs
        · by_cases hb : b = lr.v
          · subst hb; have hau := lr.hu_uniq a hab.symm; subst hau
            rw [abs_sub_comm]; simpa [h, lr.huv.ne.symm] using hcv_abs
          · simp only [h, ha, hb, ↓reduceDIte]; exact hh'.1 hab
      · by_cases hx : x = lr.v
        · subst hx; simp [h, hcv_mod]
        · simp only [h, hx, ↓reduceDIte]; exact hh'.2 ⟨x, hx⟩

/-- A labeling `h` compatible with `(f, g)` on a tree `T` is balanced if and only if `h`
minimizes the $L_1$-norm over all `(f, g)`-compatible labelings (`eq:convex-balanced`). -/
theorem isBalanced_iff_min_of_isCompatible [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {f g : T.Coloring (ZMod 3)} {h : V → ℤ} (hh : IsCompatible f g h) :
    IsBalanced T h ↔ ∀ h' : V → ℤ, IsCompatible f g h' → l1Norm h ≤ l1Norm h' := by
  refine ⟨fun hb h' hh' ↦ ?_, fun hmin ↦ ⟨hh.1, fun m ↦ hmin _ (hh.add_three_mul m)⟩⟩
  obtain ⟨m, hm⟩ := exists_int_eq_add_three_mul_of_isCompatible hT hh hh'
  rw [show h' = fun v ↦ h v + 3 * m from funext hm]
  exact hb.2 m

end ShiftAndExistence

section ShortestWalks

variable {V : Type*}

/-- A walk in $\mathcal{C}_3(G)$ has opposite edges if two steps `i < j` toggle the same vertex `v`
in opposite directions. -/
def HasOppositeEdges {G : SimpleGraph V} {f g : G.Coloring (ZMod 3)}
    (p : (threeColoringGraph G).Walk f g) : Prop :=
  ∃ (i j : ℕ) (v : V), i < j ∧ j < p.length ∧
    p.getVert (i + 1) v - p.getVert i v = -(p.getVert (j + 1) v - p.getVert j v) ∧
    p.getVert (i + 1) v ≠ p.getVert i v

/-- Definitional characterization of `HasOppositeEdges`. -/
lemma hasOppositeEdges_iff {G : SimpleGraph V} {f g : G.Coloring (ZMod 3)}
    {p : (threeColoringGraph G).Walk f g} :
    HasOppositeEdges p ↔
      ∃ (i j : ℕ) (v : V), i < j ∧ j < p.length ∧
        p.getVert (i + 1) v - p.getVert i v = -(p.getVert (j + 1) v - p.getVert j v) ∧
        p.getVert (i + 1) v ≠ p.getVert i v :=
  Iff.rfl

private lemma zmod_three_eq_sub_of_ne (c ε a : ZMod 3) (hε : ε ≠ 0) (ha1 : a ≠ c)
    (ha2 : a ≠ c + ε) : a = c - ε := by revert c ε a; decide

private lemma zmod_three_eq_or_neg_of_ne_zero (ε₁ ε₂ : ZMod 3) (h1 : ε₁ ≠ 0) (h2 : ε₂ ≠ 0) :
    ε₂ = ε₁ ∨ ε₂ = -ε₁ := by revert ε₁ ε₂; decide

private lemma zmod_three_eq_or_add_of_ne_sub (a ε x : ZMod 3) (hε : ε ≠ 0) (hx : x ≠ a - ε) :
    x = a ∨ x = a + ε := by revert a ε x; decide

private lemma zmod_three_add_add_eq_sub (x ε : ZMod 3) : x + ε + ε = x - ε := by revert x ε; decide

private lemma zmod_three_sub_ne_add (x ε : ZMod 3) (hε : ε ≠ 0) : x - ε ≠ x + ε := by
  revert x ε; decide

private lemma step_eq_of_vert_ne {G : SimpleGraph V} {f g : G.Coloring (ZMod 3)}
    (p : (threeColoringGraph G).Walk f g) {k : ℕ} (hk : k < p.length) {v w : V}
    (hv : p.getVert (k + 1) v ≠ p.getVert k v) (hw : w ≠ v) :
    p.getVert (k + 1) w = p.getVert k w := by
  obtain ⟨z, _, hrest⟩ := threeColoringGraph_adj.mp (p.adj_getVert_succ hk)
  have hzv : z = v := by by_contra hne; exact hv (hrest v (Ne.symm hne)).symm
  subst hzv; exact (hrest w hw).symm

private lemma neighbor_color_of_step {G : SimpleGraph V} {f g : G.Coloring (ZMod 3)}
    (p : (threeColoringGraph G).Walk f g) {k : ℕ} (hk : k < p.length) {v w : V}
    (hadj : G.Adj v w) (hv : p.getVert (k + 1) v ≠ p.getVert k v) :
    p.getVert k w = p.getVert k v - (p.getVert (k + 1) v - p.getVert k v) := by
  have hε := sub_ne_zero.mpr hv
  have hw1 : p.getVert k w ≠ p.getVert k v := (p.getVert k).valid hadj.symm
  have hw2 : p.getVert k w ≠ p.getVert k v + (p.getVert (k + 1) v - p.getVert k v) := by
    rw [add_sub_cancel, ← step_eq_of_vert_ne p hk hv hadj.ne.symm]
    exact (p.getVert (k + 1)).valid hadj.symm
  exact zmod_three_eq_sub_of_ne _ _ _ hε hw1 hw2

private lemma exists_opposite_steps_in_two_state_seq (x : ℕ → ZMod 3) (a ε : ZMod 3)
    (hε : ε ≠ 0) {lo hi : ℕ} (hlohi : lo ≤ hi) (hlo : x lo = a) (hhi : x hi = a)
    (hdom : ∀ m : ℕ, lo ≤ m → m ≤ hi → x m = a ∨ x m = a + ε)
    (hchg : ∃ k : ℕ, lo ≤ k ∧ k < hi ∧ x (k + 1) ≠ x k) :
    ∃ k₁ k₂ : ℕ, lo ≤ k₁ ∧ k₁ < k₂ ∧ k₂ < hi ∧
      x (k₁ + 1) - x k₁ = ε ∧ x (k₂ + 1) - x k₂ = -ε := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, hi - lo = d := ⟨hi - lo, rfl⟩
  induction d using Nat.strong_induction_on generalizing lo with
  | ind d ih =>
    by_cases h1 : x (lo + 1) = a
    · obtain ⟨k, hlk, hkhi, hkne⟩ := hchg
      have hlk1 : lo + 1 ≤ k := by
        by_contra hlt
        have heq : k = lo := by omega
        subst heq; exact hkne (h1.trans hlo.symm)
      obtain ⟨k₁, k₂, hk₁, hk₁₂, hk₂, he₁, he₂⟩ := ih (hi - (lo + 1)) (by omega) (by omega) h1
        (fun m _ hm2 ↦ hdom m (by omega) hm2) ⟨k, hlk1, hkhi, hkne⟩ rfl
      exact ⟨k₁, k₂, by omega, hk₁₂, hk₂, he₁, he₂⟩
    · have hlo1 := (hdom (lo + 1) (by omega) (by omega)).resolve_left h1
      have hne_end : lo + 1 ≠ hi := fun heq ↦ by
        rw [heq, hhi] at hlo1; exact hε (by linear_combination -hlo1)
      have hex_back : ∃ k₂ : ℕ, lo + 1 ≤ k₂ ∧ k₂ < hi ∧ x k₂ = a + ε ∧ x (k₂ + 1) = a := by
        by_contra hno; push Not at hno
        have hall : ∀ m : ℕ, lo + 1 ≤ m → m ≤ hi → x m = a + ε := by
          intro m hm1 hm2; obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm1
          induction t with
          | zero => simpa using hlo1
          | succ t iht =>
            simpa [Nat.add_assoc] using (hdom (lo + 1 + t + 1) (by omega) hm2).resolve_left
              (hno (lo + 1 + t) (by omega) (by omega) (iht (by omega) (by omega)))
        have := hall hi (by omega) le_rfl; rw [hhi] at this; exact hε (by linear_combination -this)
      obtain ⟨k₂, _, hk₂_hi, hxk₂, hxk₂1⟩ := hex_back
      exact ⟨lo, k₂, le_rfl, by omega, hk₂_hi, by rw [hlo1, hlo]; ring, by rw [hxk₂1, hxk₂]; ring⟩

private def recolorVert [DecidableEq V] {G : SimpleGraph V} (c : G.Coloring (ZMod 3))
    (v : V) (cv : ZMod 3) (hcv : ∀ w : V, G.Adj v w → cv ≠ c w) : G.Coloring (ZMod 3) where
  toFun x := if x = v then cv else c x
  map_rel' {x y} hadj := by
    by_cases hxv : x = v
    · subst hxv; simpa [hadj.ne.symm] using hcv y hadj
    · by_cases hyv : y = v
      · subst hyv; simpa [hxv] using (hcv x hadj.symm).symm
      · simp only [hxv, hyv, ↓reduceIte]; exact c.valid hadj

private lemma recolorVert_apply [DecidableEq V] {G : SimpleGraph V} (c : G.Coloring (ZMod 3))
    (v : V) (cv : ZMod 3) (hcv : ∀ w : V, G.Adj v w → cv ≠ c w) (x : V) :
    recolorVert c v cv hcv x = if x = v then cv else c x := rfl

private lemma buildShortcutWalk {G : SimpleGraph V} {f g : G.Coloring (ZMod 3)}
    (p : (threeColoringGraph G).Walk f g) {i j : ℕ} (hij : i < j) (hjp : j < p.length)
    {v : V} (hv_ne : p.getVert (i + 1) v ≠ p.getVert i v)
    (hv_end : p.getVert (j + 1) v = p.getVert i v)
    (hconst : ∀ k : ℕ, i + 1 ≤ k → k ≤ j → p.getVert k v = p.getVert (i + 1) v)
    (hnb : ∀ (k : ℕ) (w : V), G.Adj v w → i + 1 ≤ k → k ≤ j →
      p.getVert k w = p.getVert i v - (p.getVert (i + 1) v - p.getVert i v)) :
    ∃ q : (threeColoringGraph G).Walk (p.getVert i) (p.getVert (j + 1)),
      q.length = j - (i + 1) := by
  classical
  let cv : ZMod 3 := p.getVert i v
  have hε_ne := sub_ne_zero.mpr hv_ne
  have hcv_valid : ∀ (k : ℕ) (hk1 : i + 1 ≤ k) (hk2 : k ≤ j) (w : V),
      G.Adj v w → cv ≠ p.getVert k w := fun k hk1 hk2 w hadj heq ↦ by
    rw [hnb k w hadj hk1 hk2] at heq; exact hε_ne (by dsimp [cv] at heq; linear_combination heq)
  let c' : ∀ (k : ℕ), i + 1 ≤ k → k ≤ j → G.Coloring (ZMod 3) :=
    fun k hk1 hk2 ↦ recolorVert (p.getVert k) v cv (hcv_valid k hk1 hk2)
  have hc'_adj : ∀ (k : ℕ) (hk1 : i + 1 ≤ k) (hk2 : k < j),
      (threeColoringGraph G).Adj (c' k hk1 (by omega)) (c' (k + 1) (by omega) hk2) := by
    intro k hk1 hk2
    obtain ⟨z, hz, hrest⟩ :=
      threeColoringGraph_adj.mp (p.adj_getVert_succ (by omega : k < p.length))
    have hzv : z ≠ v := by
      rintro rfl; exact hz ((hconst k hk1 (by omega)).trans (hconst (k + 1) (by omega) hk2).symm)
    refine threeColoringGraph_adj.mpr
      ⟨z, by simpa [c', recolorVert_apply, hzv] using hz, fun w hwz ↦ ?_⟩
    by_cases hwv : w = v
    · subst hwv; simp [c', recolorVert_apply]
    · simpa [c', recolorVert_apply, hwv] using hrest w hwz
  have hbuild : ∀ (t : ℕ) (ht : i + 1 + t ≤ j),
      ∃ q : (threeColoringGraph G).Walk (c' (i + 1) le_rfl (by omega))
        (c' (i + 1 + t) (by omega) ht), q.length = t := by
    intro t; induction t with
    | zero => intro _; exact ⟨.nil, rfl⟩
    | succ t iht =>
      intro ht; obtain ⟨q, hq⟩ := iht (by omega)
      exact ⟨q.concat (hc'_adj (i + 1 + t) (by omega) (by omega)), by simp [hq]⟩
  obtain ⟨q_mid, hq_len⟩ := hbuild (j - (i + 1)) (by omega)
  have hc'_start : c' (i + 1) le_rfl (by omega) = p.getVert i := by
    ext x; by_cases hxv : x = v
    · subst hxv; simp [c', recolorVert_apply, cv]
    · simp [c', recolorVert_apply, hxv, step_eq_of_vert_ne p (by omega) hv_ne hxv]
  have hc'_end : c' (i + 1 + (j - (i + 1))) (by omega) (by omega) = p.getVert (j + 1) := by
    have hidx : i + 1 + (j - (i + 1)) = j := by omega
    ext x; by_cases hxv : x = v
    · subst hxv; simp [c', recolorVert_apply, cv, hv_end]
    · have hvj_ne : p.getVert (j + 1) v ≠ p.getVert j v := by
        rw [hv_end, hconst j (by omega) le_rfl]; exact hv_ne.symm
      simp [c', recolorVert_apply, hxv, hidx, step_eq_of_vert_ne p hjp hvj_ne hxv]
  exact ⟨q_mid.copy hc'_start hc'_end, by simp [hq_len]⟩

/-- No shortest walk in $\mathcal{C}_3(G)$ contains opposite edges (`lem:opposite-edges`). -/
theorem not_hasOppositeEdges_of_isShortestWalk {G : SimpleGraph V} {f g : G.Coloring (ZMod 3)}
    {p : (threeColoringGraph G).Walk f g}
    (hp_dist : p.length = (threeColoringGraph G).dist f g) : ¬ HasOppositeEdges p := by
  classical
  rintro ⟨i₀, j₀, v₀, hij₀, hjp₀, hopp₀, hne₀⟩
  let S : Set ℕ := {d : ℕ | ∃ (i j : ℕ) (v : V), i < j ∧ j < p.length ∧ j - i = d ∧
    p.getVert (i + 1) v - p.getVert i v = -(p.getVert (j + 1) v - p.getVert j v) ∧
    p.getVert (i + 1) v ≠ p.getVert i v}
  obtain ⟨i, j, v, hij, hjp, hd_min, hopp_eq, hv_ne⟩ :=
    Nat.sInf_mem (⟨j₀ - i₀, i₀, j₀, v₀, hij₀, hjp₀, rfl, hopp₀, hne₀⟩ : S.Nonempty)
  have hmin : ∀ (i' j' : ℕ) (v' : V), i' < j' → j' < p.length →
      p.getVert (i' + 1) v' - p.getVert i' v' = -(p.getVert (j' + 1) v' - p.getVert j' v') →
      p.getVert (i' + 1) v' ≠ p.getVert i' v' → j - i ≤ j' - i' := fun i' j' v' hij' hj'p h₁ h₂ ↦
    hd_min ▸ Nat.sInf_le ⟨i', j', v', hij', hj'p, rfl, h₁, h₂⟩
  let ε : ZMod 3 := p.getVert (i + 1) v - p.getVert i v
  have hε_ne := sub_ne_zero.mpr hv_ne
  have hstep_const : ∀ k : ℕ, i + 1 ≤ k → k < j → p.getVert (k + 1) v = p.getVert k v := by
    intro k hk1 hkj; by_contra hkne
    rcases zmod_three_eq_or_neg_of_ne_zero _ _ hε_ne (sub_ne_zero.mpr hkne) with heq | hneg
    · have := hmin k j v hkj hjp (heq.trans hopp_eq) hkne; omega
    · have := hmin i k v (by omega) (by omega) (by rw [hneg, neg_neg]) hv_ne; omega
  have hconst : ∀ k : ℕ, i + 1 ≤ k → k ≤ j → p.getVert k v = p.getVert (i + 1) v := by
    intro k hk1 hkj; obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk1
    induction t with
    | zero => simp
    | succ t iht => simpa [Nat.add_assoc] using
        (hstep_const (i + 1 + t) (by omega) (by omega)).trans (iht (by omega) (by omega))
  have hv_end : p.getVert (j + 1) v = p.getVert i v := by
    have hj_val : p.getVert j v = p.getVert i v + ε := by
      rw [hconst j (by omega) le_rfl]; dsimp [ε]; ring
    have hstepj : p.getVert (j + 1) v - p.getVert j v = -ε := by dsimp [ε]; rw [hopp_eq, neg_neg]
    linear_combination hstepj + hj_val
  let a : ZMod 3 := p.getVert i v - ε
  have hvm_eq : ∀ m : ℕ, i + 1 ≤ m → m ≤ j → p.getVert m v = a - ε := by
    intro m hm1 hmj; rw [hconst m hm1 hmj]
    have hi1 : p.getVert (i + 1) v = p.getVert i v + ε := by dsimp [ε]; ring
    rw [hi1]; dsimp [a]; linear_combination zmod_three_add_add_eq_sub (p.getVert i v) ε
  have hnb_start : ∀ w : V, G.Adj v w → p.getVert (i + 1) w = a := fun w hadj ↦ by
    rw [step_eq_of_vert_ne p (by omega) hv_ne hadj.ne.symm]
    exact neighbor_color_of_step p (by omega) hadj hv_ne
  have hnb_end : ∀ w : V, G.Adj v w → p.getVert j w = a := fun w hadj ↦ by
    have hvj_ne : p.getVert (j + 1) v ≠ p.getVert j v := by
      rw [hv_end, hconst j (by omega) le_rfl]; exact hv_ne.symm
    rw [neighbor_color_of_step p hjp hadj hvj_ne, hv_end, hvm_eq j (by omega) le_rfl]
    dsimp [a]; linear_combination -zmod_three_add_add_eq_sub (p.getVert i v) ε
  by_cases hnb_chg : ∃ (w : V) (k : ℕ), G.Adj v w ∧ i + 1 ≤ k ∧ k < j ∧
      p.getVert (k + 1) w ≠ p.getVert k w
  · obtain ⟨w, k, hadj, hk1, hkj, hwk⟩ := hnb_chg
    have hdom : ∀ m : ℕ, i + 1 ≤ m → m ≤ j → p.getVert m w = a ∨ p.getVert m w = a + ε :=
      fun m hm1 hmj ↦ zmod_three_eq_or_add_of_ne_sub _ _ _ hε_ne
        (hvm_eq m hm1 hmj ▸ (p.getVert m).valid hadj.symm)
    obtain ⟨k₁, k₂, _, hk₁₂, _, he₁, he₂⟩ :=
      exists_opposite_steps_in_two_state_seq (fun m ↦ p.getVert m w) a ε hε_ne
        (by omega) (hnb_start w hadj) (hnb_end w hadj) hdom ⟨k, hk1, hkj, hwk⟩
    have := hmin k₁ k₂ w hk₁₂ (by omega) (by rw [he₁, he₂, neg_neg]) (sub_ne_zero.mp (he₁ ▸ hε_ne))
    omega
  · push Not at hnb_chg
    have hnb_all : ∀ (k : ℕ) (w : V), G.Adj v w → i + 1 ≤ k → k ≤ j →
        p.getVert k w = p.getVert i v - (p.getVert (i + 1) v - p.getVert i v) := by
      intro k w hadj hk1 hkj; obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk1
      induction t with
      | zero => simpa [a] using hnb_start w hadj
      | succ t iht => simpa [Nat.add_assoc] using
          (hnb_chg w (i + 1 + t) hadj (by omega) (by omega)).trans (iht (by omega) (by omega))
    obtain ⟨q_mid, hq_len⟩ := buildShortcutWalk p hij hjp hv_ne hv_end hconst hnb_all
    let q := ((p.take i).append q_mid).append (p.drop (j + 1))
    have hdist_le := SimpleGraph.dist_le q
    have hq_calc : q.length = i + (j - (i + 1)) + (p.length - (j + 1)) := by
      simp [q, hq_len, Nat.min_eq_left (by omega : i ≤ p.length)]
    omega

end ShortestWalks

section PathNorm

variable {V : Type*}

/-- Number of steps along a walk `p` in $\mathcal{C}_3(G)$ at which the color of vertex `w`
changes. -/
def toggleCount {G : SimpleGraph V} (w : V) :
    ∀ {f₁ f₂ : G.Coloring (ZMod 3)}, (threeColoringGraph G).Walk f₁ f₂ → ℕ
  | _, _, .nil => 0
  | f₁, _, .cons (v := fmid) _ q => (if f₁ w ≠ fmid w then 1 else 0) + toggleCount w q

/-- Definitional characterization of `toggleCount`. -/
lemma toggleCount_def {G : SimpleGraph V} (w : V) {f₁ f₂ : G.Coloring (ZMod 3)}
    (p : (threeColoringGraph G).Walk f₁ f₂) :
    toggleCount w p = match p with
      | .nil => 0
      | @Walk.cons _ _ f₁ fmid _ _ q =>
          (if f₁ w ≠ fmid w then 1 else 0) + toggleCount w q := by
  cases p <;> rfl

/-- Step direction in $\mathbb{Z}/3\mathbb{Z}$ corresponding to
$\mathrm{sign}(z) \in \{-1, 0, 1\}$. -/
def stepDir (z : ℤ) : ZMod 3 :=
  if 0 < z then 1 else if z < 0 then -1 else 0

/-- Definitional characterization of `stepDir`. -/
lemma stepDir_def (z : ℤ) :
    stepDir z = if 0 < z then 1 else if z < 0 then -1 else 0 :=
  rfl

/-- A walk `p` in $\mathcal{C}_3(G)$ realizes an integer labeling `h` if every vertex `w` is
toggled `|h w|` times along `p`, with every toggle of `w` moving in direction `stepDir (h w)`. -/
def RealizesLabeling {G : SimpleGraph V} {f₁ f₂ : G.Coloring (ZMod 3)}
    (p : (threeColoringGraph G).Walk f₁ f₂) (h : V → ℤ) : Prop :=
  ∀ w : V, toggleCount w p = (h w).natAbs ∧
    ∀ k < p.length,
      p.getVert (k + 1) w = p.getVert k w ∨ p.getVert (k + 1) w = p.getVert k w + stepDir (h w)

/-- Definitional characterization of `RealizesLabeling`. -/
lemma realizesLabeling_def {G : SimpleGraph V} {f₁ f₂ : G.Coloring (ZMod 3)}
    {p : (threeColoringGraph G).Walk f₁ f₂} {h : V → ℤ} :
    RealizesLabeling p h ↔
      ∀ w : V, toggleCount w p = (h w).natAbs ∧
        ∀ k < p.length,
          p.getVert (k + 1) w = p.getVert k w ∨
            p.getVert (k + 1) w = p.getVert k w + stepDir (h w) :=
  Iff.rfl

private lemma RealizesLabeling.length_eq [Fintype V] {G : SimpleGraph V}
    {f₁ f₂ : G.Coloring (ZMod 3)} {p : (threeColoringGraph G).Walk f₁ f₂} {h : V → ℤ}
    (hp : RealizesLabeling p h) : p.length = l1Norm h := by
  classical
  have hsum : ∀ {f₁ f₂ : G.Coloring (ZMod 3)} (p : (threeColoringGraph G).Walk f₁ f₂),
      ∑ w : V, toggleCount w p = p.length := by
    intro f₁ f₂ p; induction p with
    | nil => simp [toggleCount]
    | @cons a b c hadj q ih =>
      obtain ⟨v, hv, hrest⟩ := threeColoringGraph_adj.mp hadj
      change ∑ w : V, ((if a w ≠ b w then 1 else 0) + toggleCount w q) = q.length + 1
      rw [Finset.sum_add_distrib, ih]
      have h1 : ∑ w : V, (if a w ≠ b w then 1 else 0) = 1 := by
        rw [Finset.sum_eq_single v]
        · simp [hv]
        · intro w _ hwv; simp [hrest w hwv]
        · intro hmem; exact absurd (Finset.mem_univ v) hmem
      omega
  rw [← hsum p, l1Norm_def]; exact Finset.sum_congr rfl fun w _ ↦ (hp w).1

private lemma RealizesLabeling.not_hasOppositeEdges {G : SimpleGraph V}
    {f₁ f₂ : G.Coloring (ZMod 3)} {p : (threeColoringGraph G).Walk f₁ f₂} {h : V → ℤ}
    (hp : RealizesLabeling p h) : ¬ HasOppositeEdges p := by
  rintro ⟨i, j, w, hij, hjp, hopp, hne⟩
  have hdi : p.getVert (i + 1) w - p.getVert i w = stepDir (h w) := by
    rw [((hp w).2 i (by omega)).resolve_left hne]; ring
  have hstep_ne : stepDir (h w) ≠ 0 := by rw [← hdi]; exact sub_ne_zero.mpr hne
  rcases (hp w).2 j hjp with hj0 | hj1
  · rw [hdi, hj0, sub_self, neg_zero] at hopp
    exact hstep_ne hopp
  · have hdj : p.getVert (j + 1) w - p.getVert j w = stepDir (h w) := by rw [hj1]; ring
    rw [hdi, hdj] at hopp
    dsimp [stepDir] at hopp hstep_ne
    split_ifs at hopp hstep_ne <;> revert hopp hstep_ne <;> decide

private lemma getVert_eq_start_of_toggleCount_zero {G : SimpleGraph V}
    {f₁ f₂ : G.Coloring (ZMod 3)} (p : (threeColoringGraph G).Walk f₁ f₂) {w : V}
    (htc : toggleCount w p = 0) : ∀ k ≤ p.length, p.getVert k w = f₁ w := by
  induction p with
  | nil => intro k hk; simp only [Walk.length_nil, nonpos_iff_eq_zero] at hk; subst hk; rfl
  | @cons a b c hadj q ih =>
    simp only [toggleCount] at htc
    have hab : a w = b w := by by_contra hne; simp [hne] at htc
    have htc' : toggleCount w q = 0 := by
      simp only [hab, ne_eq, not_true_eq_false, ↓reduceIte, zero_add] at htc; exact htc
    intro k hk; cases k with
    | zero => rfl
    | succ k => simpa [hab] using ih htc' k (by simpa using hk)

private lemma extendLeafColoring_adj_of_vert [DecidableEq V] {T : SimpleGraph V} {v u : V}
    (hu_ne : u ≠ v) (hu_uniq : ∀ w : V, T.Adj v w → w = u)
    (c' : (T.induce ({v}ᶜ : Set V)).Coloring (ZMod 3))
    {cv₁ cv₂ : ZMod 3} (hcv₁ : cv₁ ≠ c' ⟨u, hu_ne⟩) (hcv₂ : cv₂ ≠ c' ⟨u, hu_ne⟩)
    (hne : cv₁ ≠ cv₂) :
    (threeColoringGraph T).Adj
      (extendLeafColoring hu_ne hu_uniq c' cv₁ hcv₁)
      (extendLeafColoring hu_ne hu_uniq c' cv₂ hcv₂) :=
  threeColoringGraph_adj.mpr
    ⟨v, by simp only [extendLeafColoring_self]; exact hne,
      fun w hw ↦ by simp only [extendLeafColoring_of_ne _ _ _ _ _ hw]⟩

private lemma extendLeafColoring_adj_of_sub [DecidableEq V] {T : SimpleGraph V} {v u : V}
    (hu_ne : u ≠ v) (hu_uniq : ∀ w : V, T.Adj v w → w = u)
    {c'₁ c'₂ : (T.induce ({v}ᶜ : Set V)).Coloring (ZMod 3)}
    (hadj' : (threeColoringGraph (T.induce ({v}ᶜ : Set V))).Adj c'₁ c'₂)
    {cv : ZMod 3} (hcv₁ : cv ≠ c'₁ ⟨u, hu_ne⟩) (hcv₂ : cv ≠ c'₂ ⟨u, hu_ne⟩) :
    (threeColoringGraph T).Adj
      (extendLeafColoring hu_ne hu_uniq c'₁ cv hcv₁)
      (extendLeafColoring hu_ne hu_uniq c'₂ cv hcv₂) := by
  obtain ⟨z', hz', hrest'⟩ := threeColoringGraph_adj.mp hadj'
  refine threeColoringGraph_adj.mpr ⟨z'.1, ?_, fun w hw ↦ ?_⟩
  · rw [extendLeafColoring_of_ne _ _ _ _ _ z'.2, extendLeafColoring_of_ne _ _ _ _ _ z'.2]; exact hz'
  · by_cases hwv : w = v
    · subst hwv; rw [extendLeafColoring_self, extendLeafColoring_self]
    · rw [extendLeafColoring_of_ne _ _ _ _ _ hwv, extendLeafColoring_of_ne _ _ _ _ _ hwv]
      exact hrest' ⟨w, hwv⟩ (fun heq ↦ hw (congrArg Subtype.val heq))

private structure LiftedWalkResult [DecidableEq V] {T : SimpleGraph V} {v u : V}
    (hu_ne : u ≠ v) (hu_uniq : ∀ w : V, T.Adj v w → w = u)
    (c'₁ c'₂ : (T.induce ({v}ᶜ : Set V)).Coloring (ZMod 3))
    (s : ZMod 3) (b : ℕ) (cv : ZMod 3) (hcv₁ : cv ≠ c'₁ ⟨u, hu_ne⟩)
    (q' : (threeColoringGraph (T.induce ({v}ᶜ : Set V))).Walk c'₁ c'₂) where
  cvEnd : ZMod 3
  hcvEnd : cvEnd ≠ c'₂ ⟨u, hu_ne⟩
  walk : (threeColoringGraph T).Walk
    (extendLeafColoring hu_ne hu_uniq c'₁ cv hcv₁)
    (extendLeafColoring hu_ne hu_uniq c'₂ cvEnd hcvEnd)
  cvEnd_eq : cvEnd = cv + (b : ZMod 3) * s
  tc_vert : toggleCount v walk = b
  tc_sub : ∀ w' : {x : V // x ∈ ({v}ᶜ : Set V)}, toggleCount w'.1 walk = toggleCount w' q'
  step_vert : ∀ k < walk.length,
    walk.getVert (k + 1) v = walk.getVert k v ∨ walk.getVert (k + 1) v = walk.getVert k v + s
  step_sub : ∀ (w' : {x : V // x ∈ ({v}ᶜ : Set V)}) (k : ℕ), k < walk.length →
    walk.getVert (k + 1) w'.1 = walk.getVert k w'.1 ∨
    ∃ j < q'.length, walk.getVert (k + 1) w'.1 - walk.getVert k w'.1 =
      q'.getVert (j + 1) w' - q'.getVert j w'

private def mkSingleStepLift [DecidableEq V] {T : SimpleGraph V} {v u : V}
    {hu_ne : u ≠ v} {hu_uniq : ∀ w : V, T.Adj v w → w = u}
    {c'₁ c'_mid c'₂ : (T.induce ({v}ᶜ : Set V)).Coloring (ZMod 3)}
    {hadj' : (threeColoringGraph (T.induce ({v}ᶜ : Set V))).Adj c'₁ c'_mid}
    {q' : (threeColoringGraph (T.induce ({v}ᶜ : Set V))).Walk c'_mid c'₂}
    {s : ZMod 3} {b : ℕ} {cv : ZMod 3}
    (hcv₁ : cv ≠ c'₁ ⟨u, hu_ne⟩) (hcv_mid : cv ≠ c'_mid ⟨u, hu_ne⟩)
    (res : LiftedWalkResult hu_ne hu_uniq c'_mid c'₂ s b cv hcv_mid q') :
    LiftedWalkResult hu_ne hu_uniq c'₁ c'₂ s b cv hcv₁ (Walk.cons hadj' q') where
  cvEnd := res.cvEnd
  hcvEnd := res.hcvEnd
  walk := Walk.cons (extendLeafColoring_adj_of_sub hu_ne hu_uniq hadj' hcv₁ hcv_mid) res.walk
  cvEnd_eq := res.cvEnd_eq
  tc_vert := by simp only [toggleCount, extendLeafColoring_self, ne_eq, not_true_eq_false,
    ↓reduceIte, zero_add, res.tc_vert]
  tc_sub w' := by simp only [toggleCount, extendLeafColoring_of_ne _ _ _ _ _ w'.2, res.tc_sub w']
  step_vert k hk := by
    cases k with
    | zero =>
      left; simp only [Walk.getVert_zero, Walk.getVert_cons_succ, extendLeafColoring_self]
    | succ k => simpa using res.step_vert k (by simpa using hk)
  step_sub w' k hk := by
    cases k with
    | zero => right; exact ⟨0, by simp, by
        simp only [Walk.getVert_zero, Walk.getVert_cons_succ,
          extendLeafColoring_of_ne _ _ _ _ _ w'.2]⟩
    | succ k =>
      rcases res.step_sub w' k (by simpa using hk) with h0 | ⟨j, hj, hdiff⟩
      · left; simpa using h0
      · right; exact ⟨j + 1, by simp [hj], by simpa using hdiff⟩

private def mkDoubleStepLift [DecidableEq V] {T : SimpleGraph V} {v u : V}
    {hu_ne : u ≠ v} {hu_uniq : ∀ w : V, T.Adj v w → w = u}
    {c'₁ c'_mid c'₂ : (T.induce ({v}ᶜ : Set V)).Coloring (ZMod 3)}
    {hadj' : (threeColoringGraph (T.induce ({v}ᶜ : Set V))).Adj c'₁ c'_mid}
    {q' : (threeColoringGraph (T.induce ({v}ᶜ : Set V))).Walk c'_mid c'₂}
    {s : ZMod 3} {b' : ℕ} {cv : ZMod 3}
    (hcv₁ : cv ≠ c'₁ ⟨u, hu_ne⟩) (hcv_next_mid : cv + s ≠ c'_mid ⟨u, hu_ne⟩) (hs : s ≠ 0)
    (res : LiftedWalkResult hu_ne hu_uniq c'_mid c'₂ s b' (cv + s) hcv_next_mid q')
    (cmid : T.Coloring (ZMod 3))
    (e1 : (threeColoringGraph T).Adj (extendLeafColoring hu_ne hu_uniq c'₁ cv hcv₁) cmid)
    (e2 : (threeColoringGraph T).Adj cmid
      (extendLeafColoring hu_ne hu_uniq c'_mid (cv + s) hcv_next_mid))
    (hcmid_v : cmid v = cv ∨ cmid v = cv + s)
    (hcmid_sub : ∀ w' : {x : V // x ∈ ({v}ᶜ : Set V)}, cmid w'.1 = c'₁ w' ∨ cmid w'.1 = c'_mid w') :
    LiftedWalkResult hu_ne hu_uniq c'₁ c'₂ s (b' + 1) cv hcv₁ (Walk.cons hadj' q') where
  cvEnd := res.cvEnd
  hcvEnd := res.hcvEnd
  walk := Walk.cons e1 (Walk.cons e2 res.walk)
  cvEnd_eq := by rw [res.cvEnd_eq]; push_cast; ring
  tc_vert := by
    have hne : cv ≠ cv + s := fun heq ↦ hs (by linear_combination -heq)
    simp only [toggleCount, extendLeafColoring_self, res.tc_vert]
    rcases hcmid_v with h0 | h1
    · simp [h0, hne]; omega
    · simp [h1, hne]; omega
  tc_sub w' := by
    simp only [toggleCount, extendLeafColoring_of_ne _ _ _ _ _ w'.2, res.tc_sub w']
    rcases hcmid_sub w' with h0 | h1
    · simp [h0]
    · simp [h1]
  step_vert k hk := by
    cases k with
    | zero =>
      simpa only [Walk.getVert_zero, Walk.getVert_cons_succ, extendLeafColoring_self] using hcmid_v
    | succ k => cases k with
      | zero =>
        rcases hcmid_v with h0 | h1
        · right; simp only [Walk.getVert_cons_succ, Walk.getVert_zero, extendLeafColoring_self, h0]
        · left; simp only [Walk.getVert_cons_succ, Walk.getVert_zero, extendLeafColoring_self, h1]
      | succ k => simpa using res.step_vert k (by simpa using hk)
  step_sub w' k hk := by
    cases k with
    | zero =>
      rcases hcmid_sub w' with h0 | h1
      · left; simp only [Walk.getVert_zero, Walk.getVert_cons_succ,
          extendLeafColoring_of_ne _ _ _ _ _ w'.2, h0]
      · right; exact ⟨0, by simp, by
          simp only [Walk.getVert_zero, Walk.getVert_cons_succ,
            extendLeafColoring_of_ne _ _ _ _ _ w'.2, h1]⟩
    | succ k => cases k with
      | zero =>
        rcases hcmid_sub w' with h0 | h1
        · right; exact ⟨0, by simp, by
            simp only [Walk.getVert_zero, Walk.getVert_cons_succ,
              extendLeafColoring_of_ne _ _ _ _ _ w'.2, h0]⟩
        · left; simp only [Walk.getVert_zero, Walk.getVert_cons_succ,
            extendLeafColoring_of_ne _ _ _ _ _ w'.2, h1]
      | succ k =>
        rcases res.step_sub w' k (by simpa using hk) with h0 | ⟨j, hj, hdiff⟩
        · left; simpa using h0
        · right; exact ⟨j + 1, by simp [hj], by simpa using hdiff⟩

private def liftWalkWithPairedToggles [DecidableEq V] {T : SimpleGraph V} {v u : V}
    (hu_ne : u ≠ v) (hu_uniq : ∀ w : V, T.Adj v w → w = u)
    {s : ZMod 3} (hs : s ≠ 0) :
    ∀ {c'₁ c'₂ : (T.induce ({v}ᶜ : Set V)).Coloring (ZMod 3)}
      (q' : (threeColoringGraph (T.induce ({v}ᶜ : Set V))).Walk c'₁ c'₂),
      (∀ k < q'.length,
        q'.getVert (k + 1) ⟨u, hu_ne⟩ = q'.getVert k ⟨u, hu_ne⟩ ∨
        q'.getVert (k + 1) ⟨u, hu_ne⟩ = q'.getVert k ⟨u, hu_ne⟩ + s) →
      ∀ (b : ℕ) (cv : ZMod 3) (hcv₁ : cv ≠ c'₁ ⟨u, hu_ne⟩),
        (b = toggleCount ⟨u, hu_ne⟩ q' ∨
          (b + 1 = toggleCount ⟨u, hu_ne⟩ q' ∧ cv - c'₁ ⟨u, hu_ne⟩ = -s)) →
        LiftedWalkResult hu_ne hu_uniq c'₁ c'₂ s b cv hcv₁ q'
  | c'₁, _, .nil, _, b, cv, hcv₁, hinv => by
    have hb0 : b = 0 := by simp only [toggleCount] at hinv; omega
    subst hb0
    exact ⟨cv, hcv₁, .nil, by simp, rfl, fun _ ↦ rfl,
      fun k hk ↦ by simp at hk, fun _ k hk ↦ by simp at hk⟩
  | c'₁, c'₂, .cons (v := c'_mid) hadj' q', hmono_u, b, cv, hcv₁, hinv => by
    let u' : {x : V // x ∈ ({v}ᶜ : Set V)} := ⟨u, hu_ne⟩
    have hmono_tail : ∀ k < q'.length,
        q'.getVert (k + 1) u' = q'.getVert k u' ∨ q'.getVert (k + 1) u' = q'.getVert k u' + s :=
      fun k hk ↦ by simpa using hmono_u (k + 1) (by simp [hk])
    by_cases hu_static : c'_mid u' = c'₁ u'
    · have hcv_mid : cv ≠ c'_mid u' := by rwa [hu_static]
      have hinv_tail : b = toggleCount u' q' ∨
          (b + 1 = toggleCount u' q' ∧ cv - c'_mid u' = -s) := by
        have htc_eq : toggleCount u' (Walk.cons hadj' q') = toggleCount u' q' := by
          simp [u', toggleCount, hu_static]
        rw [← htc_eq, hu_static]; exact hinv
      exact mkSingleStepLift hcv₁ hcv_mid
        (liftWalkWithPairedToggles hu_ne hu_uniq hs q' hmono_tail b cv hcv_mid hinv_tail)
    · have hu_step : c'_mid u' = c'₁ u' + s := by
        have h0 := hmono_u 0 (by simp); simp only [Walk.getVert_zero, Walk.getVert_cons_succ] at h0
        exact h0.resolve_left hu_static
      have htc_eq : toggleCount u' (Walk.cons hadj' q') = 1 + toggleCount u' q' := by
        simp [toggleCount, Ne.symm hu_static]
      cases b with
      | zero =>
        rw [htc_eq] at hinv
        have hinv_zero : 1 = 1 + toggleCount u' q' ∧ cv - c'₁ u' = -s := by
          rcases hinv with h0 | h1
          · omega
          · simpa using h1
        have hcv_mid : cv ≠ c'_mid u' := by
          have : cv = c'₁ u' - s := by linear_combination hinv_zero.2
          rw [this, hu_step]; exact zmod_three_sub_ne_add _ _ hs
        have htc_q0 : 0 = toggleCount ⟨u, hu_ne⟩ q' := by
          have := hinv_zero.1; dsimp [u'] at this; omega
        exact mkSingleStepLift hcv₁ hcv_mid
          (liftWalkWithPairedToggles hu_ne hu_uniq hs q' hmono_tail 0 cv hcv_mid (Or.inl htc_q0))
      | succ b' =>
        have hcv_next_mid : cv + s ≠ c'_mid u' := by
          rw [hu_step]; intro heq; exact hcv₁ (by linear_combination heq)
        have hinv_tail : b' = toggleCount u' q' ∨
            (b' + 1 = toggleCount u' q' ∧ (cv + s) - c'_mid u' = -s) := by
          rw [htc_eq] at hinv
          rcases hinv with heq | ⟨heq, hdiff⟩
          · exact Or.inl (by omega)
          · exact Or.inr ⟨by omega, by rw [hu_step]; linear_combination hdiff⟩
        let res := liftWalkWithPairedToggles hu_ne hu_uniq hs q' hmono_tail
          b' (cv + s) hcv_next_mid hinv_tail
        have hcv_ne_next : cv ≠ cv + s := fun heq ↦ hs (by linear_combination -heq)
        by_cases hdelta : cv - c'₁ u' = s
        · have hcv_next_c1 : cv + s ≠ c'₁ u' := by
            have hcv_eq : cv = c'₁ u' + s := by linear_combination hdelta
            rw [show cv + s = c'₁ u' - s by
              rw [hcv_eq]; exact zmod_three_add_add_eq_sub (c'₁ u') s]
            intro heq; exact hs (by linear_combination -heq)
          exact mkDoubleStepLift hcv₁ hcv_next_mid hs res
            (extendLeafColoring hu_ne hu_uniq c'₁ (cv + s) hcv_next_c1)
            (extendLeafColoring_adj_of_vert hu_ne hu_uniq c'₁ hcv₁ hcv_next_c1 hcv_ne_next)
            (extendLeafColoring_adj_of_sub hu_ne hu_uniq hadj' hcv_next_c1 hcv_next_mid)
            (Or.inr (extendLeafColoring_self _ _ _ _ _))
            (fun w' ↦ Or.inl (extendLeafColoring_of_ne _ _ _ _ _ w'.2))
        · have hdelta_neg : cv - c'₁ u' = -s :=
            (zmod_three_eq_or_neg_of_ne_zero _ _ hs (sub_ne_zero.mpr hcv₁)).resolve_left hdelta
          have hcv_mid : cv ≠ c'_mid u' := by
            have : cv = c'₁ u' - s := by linear_combination hdelta_neg
            rw [this, hu_step]; exact zmod_three_sub_ne_add _ _ hs
          exact mkDoubleStepLift hcv₁ hcv_next_mid hs res
            (extendLeafColoring hu_ne hu_uniq c'_mid cv hcv_mid)
            (extendLeafColoring_adj_of_sub hu_ne hu_uniq hadj' hcv₁ hcv_mid)
            (extendLeafColoring_adj_of_vert hu_ne hu_uniq c'_mid hcv_mid hcv_next_mid hcv_ne_next)
            (Or.inl (extendLeafColoring_self _ _ _ _ _))
            (fun w' ↦ Or.inr (extendLeafColoring_of_ne _ _ _ _ _ w'.2))

private lemma zmod_three_solo_step_cases (x y s : ZMod 3) (hs : s ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hdiff : y - x = s) : x = s ∧ y = -s := by
  rcases (zmod_three_cases x).resolve_left hx with rfl | rfl <;>
    rcases (zmod_three_cases y).resolve_left hy with rfl | rfl <;>
    rcases (zmod_three_cases s).resolve_left hs with rfl | rfl <;>
    first | exact ⟨rfl, rfl⟩ | exact absurd hdiff (by decide)

private lemma zmod_three_solo_step_cases_neg (x y s : ZMod 3) (hs : s ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hdiff : y - x = -s) : x = -s ∧ y = s := by
  rcases (zmod_three_cases x).resolve_left hx with rfl | rfl <;>
    rcases (zmod_three_cases y).resolve_left hy with rfl | rfl <;>
    rcases (zmod_three_cases s).resolve_left hs with rfl | rfl <;>
    first | exact ⟨rfl, rfl⟩ | exact absurd hdiff (by decide)

private lemma natAbs_cast_mul_sign (z : ℤ) :
    ((z.natAbs : ℕ) : ZMod 3) * stepDir z = (z : ZMod 3) := by
  dsimp [stepDir]; split_ifs with hpos hneg
  · simpa using congrArg Int.cast (Int.natAbs_of_nonneg hpos.le)
  · have h1 : (((z.natAbs : ℤ) : ZMod 3)) = ((-z : ℤ) : ZMod 3) :=
      congrArg Int.cast (Int.ofNat_natAbs_of_nonpos hneg.le)
    simp only [Int.cast_natCast, Int.cast_neg] at h1; rw [h1]; ring
  · obtain rfl : z = 0 := by omega
    simp

@[simp]
private lemma toggleCount_copy {G : SimpleGraph V} (w : V)
    {f₁ f₂ f'₁ f'₂ : G.Coloring (ZMod 3)}
    (p : (threeColoringGraph G).Walk f₁ f₂) (h1 : f₁ = f'₁) (h2 : f₂ = f'₂) :
    toggleCount w (p.copy h1 h2) = toggleCount w p := by subst h1 h2; rfl

private lemma toggleCount_concat {G : SimpleGraph V} (w : V)
    {f₁ f₂ f₃ : G.Coloring (ZMod 3)}
    (p : (threeColoringGraph G).Walk f₁ f₂) (hadj : (threeColoringGraph G).Adj f₂ f₃) :
    toggleCount w (p.concat hadj) = toggleCount w p + (if f₂ w ≠ f₃ w then 1 else 0) := by
  induction p with
  | nil => simp [Walk.concat, toggleCount]
  | cons _ q ih => simp only [Walk.concat_cons, toggleCount, ih]; omega

private lemma buildSubsingletonWalk {T : SimpleGraph V} [Subsingleton V]
    (v₀ : V) (s : ZMod 3) (hs : s ≠ 0) (c : T.Coloring (ZMod 3)) (m : ℕ) :
    ∃ p : (threeColoringGraph T).Walk c
      ⟨fun _ ↦ c v₀ + (m : ZMod 3) * s, fun hab ↦ absurd (Subsingleton.elim _ _) hab.ne⟩,
      toggleCount v₀ p = m ∧ ∀ k < p.length, p.getVert (k + 1) v₀ = p.getVert k v₀ + s := by
  induction m generalizing c with
  | zero =>
    have hc : c = ⟨fun _ ↦ c v₀ + ((0 : ℕ) : ZMod 3) * s,
        fun hab ↦ absurd (Subsingleton.elim _ _) hab.ne⟩ := by
      ext w; rw [Subsingleton.elim w v₀]; simp
    generalize hc_end : (⟨fun _ ↦ c v₀ + ((0 : ℕ) : ZMod 3) * s,
      fun hab ↦ absurd (Subsingleton.elim _ _) hab.ne⟩ : T.Coloring (ZMod 3)) = c₂ at hc ⊢
    subst hc; exact ⟨.nil, rfl, fun k hk ↦ by simp at hk⟩
  | succ m ih =>
    let cmid : T.Coloring (ZMod 3) :=
      ⟨fun _ ↦ c v₀ + s, fun hab ↦ absurd (Subsingleton.elim _ _) hab.ne⟩
    have hne0 : c v₀ ≠ cmid v₀ := fun heq ↦ hs (by dsimp [cmid] at heq; linear_combination -heq)
    have hadj : (threeColoringGraph T).Adj c cmid :=
      threeColoringGraph_adj.mpr ⟨v₀, hne0, fun w hw ↦ absurd (Subsingleton.elim w v₀) hw⟩
    obtain ⟨q, htc, hstep⟩ := ih cmid
    have hfin : (⟨fun _ ↦ cmid v₀ + (m : ZMod 3) * s,
        fun hab ↦ absurd (Subsingleton.elim _ _) hab.ne⟩ : T.Coloring (ZMod 3)) =
        ⟨fun _ ↦ c v₀ + ((m + 1 : ℕ) : ZMod 3) * s,
          fun hab ↦ absurd (Subsingleton.elim _ _) hab.ne⟩ := by
      ext w; dsimp [cmid]; push_cast; ring
    refine ⟨(Walk.cons hadj q).copy rfl hfin, ?_, ?_⟩
    · simp only [toggleCount_copy, toggleCount, htc]; split_ifs; omega
    · intro k hk; cases k with
      | zero => simp [cmid]
      | succ k => simpa using hstep k (by simpa using hk)

private lemma realizesLabeling_of_lifted [DecidableEq V] {T : SimpleGraph V} {v u : V}
    {hu_ne : u ≠ v} {hu_uniq : ∀ w : V, T.Adj v w → w = u}
    {f₁ f₂ : T.Coloring (ZMod 3)} {f'₁ f'₂ : (T.induce ({v}ᶜ : Set V)).Coloring (ZMod 3)}
    {p' : (threeColoringGraph (T.induce ({v}ᶜ : Set V))).Walk f'₁ f'₂}
    {h : V → ℤ} (hp' : RealizesLabeling p' (fun x : {y : V // y ∈ ({v}ᶜ : Set V)} ↦ h x.1))
    {s : ZMod 3} (hs_eq : h v ≠ 0 → s = stepDir (h v))
    {cv₁ cvEnd : ZMod 3} {hcv₁ : cv₁ ≠ f'₁ ⟨u, hu_ne⟩} {hcvEnd : cvEnd ≠ f'₂ ⟨u, hu_ne⟩}
    (hf₁_eq : extendLeafColoring hu_ne hu_uniq f'₁ cv₁ hcv₁ = f₁)
    (hf₂_eq : extendLeafColoring hu_ne hu_uniq f'₂ cvEnd hcvEnd = f₂)
    (res : LiftedWalkResult hu_ne hu_uniq f'₁ f'₂ s (h v).natAbs cv₁ hcv₁ p')
    (hres_end : res.cvEnd = cvEnd) :
    RealizesLabeling (res.walk.copy hf₁_eq (by
      have : extendLeafColoring hu_ne hu_uniq f'₂ res.cvEnd res.hcvEnd =
          extendLeafColoring hu_ne hu_uniq f'₂ cvEnd hcvEnd := by subst hres_end; rfl
      exact this.trans hf₂_eq)) h := by
  intro w; by_cases hwv : w = v
  · subst hwv; refine ⟨by simp [res.tc_vert], fun k hk ↦ ?_⟩
    by_cases hhv0 : h w = 0
    · left; have htc0 : toggleCount w res.walk = 0 := by rw [res.tc_vert, hhv0]; rfl
      have hk' : k < res.walk.length := by simpa using hk
      simpa using (getVert_eq_start_of_toggleCount_zero res.walk htc0 (k + 1) (by omega)).trans
        (getVert_eq_start_of_toggleCount_zero res.walk htc0 k hk'.le).symm
    · rw [← hs_eq hhv0]; simpa using res.step_vert k (by simpa using hk)
  · refine ⟨by simp [res.tc_sub ⟨w, hwv⟩, (hp' ⟨w, hwv⟩).1], fun k hk ↦ ?_⟩
    rcases res.step_sub ⟨w, hwv⟩ k (by simpa using hk) with h0 | ⟨j, hj, hdiff⟩
    · left; simpa using h0
    · rcases (hp' ⟨w, hwv⟩).2 j hj with hj0 | hj1
      · left; simp only [Walk.getVert_copy]; linear_combination hdiff + hj0
      · right; simp only [Walk.getVert_copy]; linear_combination hdiff + hj1

private def prependLeafStep [DecidableEq V] {T : SimpleGraph V} {v u : V}
    {hu_ne : u ≠ v} {hu_uniq : ∀ w : V, T.Adj v w → w = u}
    {f'₁ f'₂ : (T.induce ({v}ᶜ : Set V)).Coloring (ZMod 3)}
    {p' : (threeColoringGraph (T.induce ({v}ᶜ : Set V))).Walk f'₁ f'₂}
    {s : ZMod 3} {b : ℕ} {cv₀ cv₁ : ZMod 3}
    (hcv₀ : cv₀ ≠ f'₁ ⟨u, hu_ne⟩) (hcv₁ : cv₁ ≠ f'₁ ⟨u, hu_ne⟩)
    (hstep0 : cv₁ = cv₀ + s) (hne : cv₀ ≠ cv₁)
    (res : LiftedWalkResult hu_ne hu_uniq f'₁ f'₂ s b cv₁ hcv₁ p') :
    LiftedWalkResult hu_ne hu_uniq f'₁ f'₂ s (b + 1) cv₀ hcv₀ p' where
  cvEnd := res.cvEnd
  hcvEnd := res.hcvEnd
  walk := Walk.cons (extendLeafColoring_adj_of_vert hu_ne hu_uniq f'₁ hcv₀ hcv₁ hne) res.walk
  cvEnd_eq := by rw [res.cvEnd_eq, hstep0]; push_cast; ring
  tc_vert := by
    simp only [toggleCount, extendLeafColoring_self, hne, ne_eq, not_false_eq_true, ↓reduceIte,
      res.tc_vert]; omega
  tc_sub w' := by
    simp only [toggleCount, extendLeafColoring_of_ne _ _ _ _ _ w'.2, res.tc_sub w', ne_eq,
      not_true_eq_false, ↓reduceIte, zero_add]
  step_vert k hk := by
    cases k with
    | zero =>
      right; simp only [Walk.getVert_zero, Walk.getVert_cons_succ, extendLeafColoring_self, hstep0]
    | succ k => simpa using res.step_vert k (by simpa using hk)
  step_sub w' k hk := by
    cases k with
    | zero =>
      left; simp only [Walk.getVert_zero, Walk.getVert_cons_succ,
        extendLeafColoring_of_ne _ _ _ _ _ w'.2]
    | succ k => simpa using res.step_sub w' k (by simpa using hk)

private lemma walk_concat_getVert_of_le {G : SimpleGraph V} {f₁ f₂ f₃ : G.Coloring (ZMod 3)}
    (q : (threeColoringGraph G).Walk f₁ f₂) (hadj : (threeColoringGraph G).Adj f₂ f₃)
    {k : ℕ} (hk : k ≤ q.length) : (q.concat hadj).getVert k = q.getVert k := by
  by_cases hlt : k < q.length
  · simp [Walk.concat_eq_append, Walk.getVert_append, hlt]
  · obtain rfl : k = q.length := by omega
    simp [Walk.concat_eq_append, Walk.getVert_append]

private lemma walk_concat_getVert_length_succ {G : SimpleGraph V} {f₁ f₂ f₃ : G.Coloring (ZMod 3)}
    (q : (threeColoringGraph G).Walk f₁ f₂) (hadj : (threeColoringGraph G).Adj f₂ f₃) :
    (q.concat hadj).getVert (q.length + 1) = f₃ := by
  simp [Walk.concat_eq_append, Walk.getVert_append]

private def appendLeafStep [DecidableEq V] {T : SimpleGraph V} {v u : V}
    {hu_ne : u ≠ v} {hu_uniq : ∀ w : V, T.Adj v w → w = u}
    {f'₁ f'₂ : (T.induce ({v}ᶜ : Set V)).Coloring (ZMod 3)}
    {p' : (threeColoringGraph (T.induce ({v}ᶜ : Set V))).Walk f'₁ f'₂}
    {s : ZMod 3} {b : ℕ} {cv₀ cv₂ : ZMod 3}
    (hcv₀ : cv₀ ≠ f'₁ ⟨u, hu_ne⟩) (hcv₂ : cv₂ ≠ f'₂ ⟨u, hu_ne⟩)
    (res : LiftedWalkResult hu_ne hu_uniq f'₁ f'₂ s b cv₀ hcv₀ p')
    (hstep_last : cv₂ = res.cvEnd + s) (hne : res.cvEnd ≠ cv₂) :
    LiftedWalkResult hu_ne hu_uniq f'₁ f'₂ s (b + 1) cv₀ hcv₀ p' where
  cvEnd := cv₂
  hcvEnd := hcv₂
  walk := res.walk.concat (extendLeafColoring_adj_of_vert hu_ne hu_uniq f'₂ res.hcvEnd hcv₂ hne)
  cvEnd_eq := by rw [hstep_last, res.cvEnd_eq]; push_cast; ring
  tc_vert := by
    simp only [toggleCount_concat, res.tc_vert, extendLeafColoring_self, hne, ne_eq,
      not_false_eq_true, ↓reduceIte]
  tc_sub w' := by
    simp only [toggleCount_concat, res.tc_sub w', extendLeafColoring_of_ne _ _ _ _ _ w'.2,
      ne_eq, not_true_eq_false, ↓reduceIte, add_zero]
  step_vert k hk := by
    simp only [Walk.length_concat] at hk
    by_cases hk_lt : k < res.walk.length
    · rw [walk_concat_getVert_of_le _ _ (by omega), walk_concat_getVert_of_le _ _ hk_lt.le]
      exact res.step_vert k hk_lt
    · obtain rfl : k = res.walk.length := by omega
      rw [walk_concat_getVert_length_succ, walk_concat_getVert_of_le _ _ le_rfl,
        Walk.getVert_length]
      right; simp [extendLeafColoring_self, hstep_last]
  step_sub w' k hk := by
    simp only [Walk.length_concat] at hk
    by_cases hk_lt : k < res.walk.length
    · rw [walk_concat_getVert_of_le _ _ (by omega), walk_concat_getVert_of_le _ _ hk_lt.le]
      exact res.step_sub w' k hk_lt
    · obtain rfl : k = res.walk.length := by omega
      rw [walk_concat_getVert_length_succ, walk_concat_getVert_of_le _ _ le_rfl,
        Walk.getVert_length]
      left; simp [extendLeafColoring_of_ne _ _ _ _ _ w'.2]

private def LiftedWalkResult.withCount [DecidableEq V] {T : SimpleGraph V} {v u : V}
    {hu_ne : u ≠ v} {hu_uniq : ∀ w : V, T.Adj v w → w = u}
    {c'₁ c'₂ : (T.induce ({v}ᶜ : Set V)).Coloring (ZMod 3)}
    {s : ZMod 3} {b₁ b₂ : ℕ} (hb : b₁ = b₂) {cv : ZMod 3} {hcv₁ : cv ≠ c'₁ ⟨u, hu_ne⟩}
    {q' : (threeColoringGraph (T.induce ({v}ᶜ : Set V))).Walk c'₁ c'₂}
    (res : LiftedWalkResult hu_ne hu_uniq c'₁ c'₂ s b₁ cv hcv₁ q') :
    LiftedWalkResult hu_ne hu_uniq c'₁ c'₂ s b₂ cv hcv₁ q' := by subst hb; exact res

private lemma LiftedWalkResult.cvEnd_withCount [DecidableEq V] {T : SimpleGraph V} {v u : V}
    {hu_ne : u ≠ v} {hu_uniq : ∀ w : V, T.Adj v w → w = u}
    {c'₁ c'₂ : (T.induce ({v}ᶜ : Set V)).Coloring (ZMod 3)}
    {s : ZMod 3} {b₁ b₂ : ℕ} (hb : b₁ = b₂) {cv : ZMod 3} {hcv₁ : cv ≠ c'₁ ⟨u, hu_ne⟩}
    {q' : (threeColoringGraph (T.induce ({v}ᶜ : Set V))).Walk c'₁ c'₂}
    (res : LiftedWalkResult hu_ne hu_uniq c'₁ c'₂ s b₁ cv hcv₁ q') :
    (res.withCount hb).cvEnd = res.cvEnd := by subst hb; rfl

private lemma exists_realizing_walk_of_isCompatible [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {f₁ f₂ : T.Coloring (ZMod 3)} {h : V → ℤ} (hh : IsCompatible f₁ f₂ h) :
    ∃ p : (threeColoringGraph T).Walk f₁ f₂, RealizesLabeling p h := by
  have := Fintype.ofFinite V
  induction hcard : Fintype.card V using Nat.strong_induction_on generalizing V T f₁ f₂ h with
  | ind n ih =>
    cases subsingleton_or_nontrivial V with
    | inl _ =>
      let v₀ : V := hT.connected.nonempty.some
      let s : ZMod 3 := if 0 < h v₀ then 1 else -1
      have hs : s ≠ 0 := by dsimp [s]; split_ifs <;> decide
      obtain ⟨p, htc, hstep⟩ := buildSubsingletonWalk v₀ s hs f₁ (h v₀).natAbs
      have hmul : ((h v₀).natAbs : ZMod 3) * s = (h v₀ : ZMod 3) := by
        by_cases hv0 : h v₀ = 0
        · simp [hv0]
        · have hs_dir : s = stepDir (h v₀) := by
            dsimp [s, stepDir]; split_ifs <;> first | rfl | omega
          rw [hs_dir, natAbs_cast_mul_sign]
      have hf₂ : (⟨fun _ ↦ f₁ v₀ + ((h v₀).natAbs : ZMod 3) * s,
          fun hab ↦ absurd (Subsingleton.elim _ _) hab.ne⟩ : T.Coloring (ZMod 3)) = f₂ := by
        ext w; dsimp; rw [Subsingleton.elim w v₀, hmul, hh.2 v₀]; ring
      refine ⟨p.copy rfl hf₂, fun w ↦ ?_⟩
      rw [Subsingleton.elim w v₀]
      refine ⟨by simpa using htc, fun k hk ↦ ?_⟩
      by_cases hv0 : h v₀ = 0
      · left
        have htc0 : toggleCount v₀ p = 0 := by rw [htc, hv0]; rfl
        have hk' : k < p.length := by simpa using hk
        simpa using (getVert_eq_start_of_toggleCount_zero p htc0 (k + 1) (by omega)).trans
          (getVert_eq_start_of_toggleCount_zero p htc0 k hk'.le).symm
      · right
        have hs_dir : s = stepDir (h v₀) := by
          dsimp [s, stepDir]; split_ifs <;> first | rfl | omega
        rw [← hs_dir]
        simpa using hstep k (by simpa using hk)
    | inr _ =>
      classical
      obtain ⟨lr⟩ := exists_leafRemoval hT
      let V' := {x : V // x ∈ ({lr.v}ᶜ : Set V)}
      let f'₁ := f₁.comp (Embedding.induce ({lr.v}ᶜ : Set V)).toHom
      let f'₂ := f₂.comp (Embedding.induce ({lr.v}ᶜ : Set V)).toHom
      let h' : V' → ℤ := fun x ↦ h x.1
      have hh' : IsCompatible f'₁ f'₂ h' := ⟨hh.1.induce {lr.v}ᶜ, fun x ↦ hh.2 x.1⟩
      obtain ⟨p', hp'⟩ := ih _ (hcard ▸ lr.hcard_lt) lr.hT' hh' inferInstance rfl
      let u' : V' := ⟨lr.u, lr.huv.ne.symm⟩
      have hcv₁ : f₁ lr.v ≠ f'₁ u' := f₁.valid lr.huv
      have hcv₂ : f₂ lr.v ≠ f'₂ u' := f₂.valid lr.huv
      have hf₁_eq : extendLeafColoring lr.huv.ne.symm lr.hu_uniq f'₁ (f₁ lr.v) hcv₁ = f₁ := by
        ext x; by_cases hx : x = lr.v
        · subst hx; exact extendLeafColoring_self _ _ _ _ _
        · exact extendLeafColoring_of_ne _ _ _ _ _ hx
      have hf₂_eq : extendLeafColoring lr.huv.ne.symm lr.hu_uniq f'₂ (f₂ lr.v) hcv₂ = f₂ := by
        ext x; by_cases hx : x = lr.v
        · subst hx; exact extendLeafColoring_self _ _ _ _ _
        · exact extendLeafColoring_of_ne _ _ _ _ _ hx
      have hadj_vu : |h lr.v - h lr.u| ≤ 1 := hh.1 lr.huv
      by_cases hhv0 : h lr.v = 0
      · have hv_abs0 : (h lr.v).natAbs = 0 := Int.natAbs_eq_zero.mpr hhv0
        have hf₂v : f₂ lr.v = f₁ lr.v := by
          have hmod := hh.2 lr.v; rw [hhv0, Int.cast_zero] at hmod
          exact eq_of_sub_eq_zero hmod.symm
        have hf₂_eq' : extendLeafColoring lr.huv.ne.symm lr.hu_uniq f'₂ (f₁ lr.v)
            (by simp only [← hf₂v]; exact hcv₂) = f₂ := by simp only [← hf₂v]; exact hf₂_eq
        by_cases hhu0 : h lr.u = 0
        · have hs1 : (1 : ZMod 3) ≠ 0 := by decide
          have hmono : ∀ k < p'.length, p'.getVert (k + 1) u' = p'.getVert k u' ∨
              p'.getVert (k + 1) u' = p'.getVert k u' + 1 := fun k hk ↦ by
            left; have htc0 : toggleCount u' p' = 0 := by rw [(hp' u').1]; simp [h', u', hhu0]
            exact (getVert_eq_start_of_toggleCount_zero p' htc0 (k + 1) (by omega)).trans
              (getVert_eq_start_of_toggleCount_zero p' htc0 k hk.le).symm
          let res := liftWalkWithPairedToggles lr.huv.ne.symm lr.hu_uniq hs1 p' hmono
            (h lr.v).natAbs (f₁ lr.v) hcv₁
            (Or.inl (by rw [hv_abs0, (hp' u').1]; simp [h', u', hhu0]))
          exact ⟨_, realizesLabeling_of_lifted hp' (fun hne ↦ absurd hhv0 hne)
            hf₁_eq hf₂_eq' res (by simp [res, res.cvEnd_eq, hv_abs0])⟩
        · let su := stepDir (h' u')
          have hsu : su ≠ 0 := by
            dsimp [su, stepDir, h', u']; split_ifs <;> first | decide | omega
          have hu_abs1 : (h lr.u).natAbs = 1 := by
            rw [hhv0, zero_sub, abs_neg, abs_le] at hadj_vu; omega
          have hdiff_mod : (f₂ lr.v - f₂ lr.u) - (f₁ lr.v - f₁ lr.u) = -su := by
            have h1 : (h lr.v : ZMod 3) - (h lr.u : ZMod 3) = -su := by
              rw [hhv0, Int.cast_zero, zero_sub, ← natAbs_cast_mul_sign (h lr.u), hu_abs1]
              push_cast; dsimp [su, h', u']; ring
            rw [hh.2 lr.v, hh.2 lr.u] at h1; linear_combination h1
          obtain ⟨h1_diff, _⟩ := zmod_three_solo_step_cases_neg _ _ _ hsu
            (sub_ne_zero.mpr (f₁.valid lr.huv)) (sub_ne_zero.mpr (f₂.valid lr.huv)) hdiff_mod
          let res := liftWalkWithPairedToggles lr.huv.ne.symm lr.hu_uniq hsu p' (hp' u').2
            (h lr.v).natAbs (f₁ lr.v) hcv₁ (Or.inr
              ⟨by rw [hv_abs0, (hp' u').1]; simp [h', u', hu_abs1],
                by simpa [f'₁, u'] using h1_diff⟩)
          exact ⟨_, realizesLabeling_of_lifted hp' (fun hne ↦ absurd hhv0 hne)
            hf₁_eq hf₂_eq' res (by simp [res, res.cvEnd_eq, hv_abs0])⟩
      · let s := stepDir (h lr.v)
        have hs : s ≠ 0 := by dsimp [s, stepDir]; split_ifs <;> first | decide | omega
        have hs_eq : s = if 0 < h lr.v then 1 else -1 := by
          dsimp [s, stepDir]; split_ifs <;> first | rfl | omega
        have hf₂v_eq : f₁ lr.v + ((h lr.v).natAbs : ZMod 3) * s = f₂ lr.v := by
          dsimp [s]; rw [natAbs_cast_mul_sign (h lr.v), hh.2 lr.v]; ring
        by_cases hhu0 : h lr.u = 0
        · have hv_abs1 : (h lr.v).natAbs = 1 := by
            rw [hhu0, sub_zero, abs_le] at hadj_vu; omega
          have hmono : ∀ k < p'.length, p'.getVert (k + 1) u' = p'.getVert k u' ∨
              p'.getVert (k + 1) u' = p'.getVert k u' + s := fun k hk ↦ by
            left; have htc0 : toggleCount u' p' = 0 := by rw [(hp' u').1]; simp [h', u', hhu0]
            exact (getVert_eq_start_of_toggleCount_zero p' htc0 (k + 1) (by omega)).trans
              (getVert_eq_start_of_toggleCount_zero p' htc0 k hk.le).symm
          let res0 := liftWalkWithPairedToggles lr.huv.ne.symm lr.hu_uniq hs p' hmono
            0 (f₁ lr.v) hcv₁ (Or.inl (by rw [(hp' u').1]; simp [h', u', hhu0]))
          have hf₂v_step : f₂ lr.v = res0.cvEnd + s := by
            rw [show res0.cvEnd = f₁ lr.v by simp [res0, res0.cvEnd_eq], ← hf₂v_eq, hv_abs1]
            push_cast; ring
          let res1 := appendLeafStep hcv₁ hcv₂ res0 hf₂v_step
            (fun heq ↦ hs (by rw [hf₂v_step] at heq; linear_combination -heq))
          exact ⟨_, realizesLabeling_of_lifted hp' (fun _ ↦ rfl) hf₁_eq hf₂_eq
            (res1.withCount hv_abs1.symm) (res1.cvEnd_withCount hv_abs1.symm)⟩
        · have hs_eq_u : stepDir (h' u') = s := by
            dsimp [s, h', u', stepDir]; rw [abs_le] at hadj_vu
            split_ifs <;> first | rfl | omega
          have hmono_u : ∀ k < p'.length, p'.getVert (k + 1) u' = p'.getVert k u' ∨
              p'.getVert (k + 1) u' = p'.getVert k u' + s := by
            rw [← hs_eq_u]; exact (hp' u').2
          have hrel : (h lr.v).natAbs = (h lr.u).natAbs ∨
              (h lr.v).natAbs = (h lr.u).natAbs + 1 ∨
              (h lr.v).natAbs + 1 = (h lr.u).natAbs := by
            rw [abs_le] at hadj_vu; omega
          rcases hrel with h_eq | h_succ | h_pred
          · let res := liftWalkWithPairedToggles lr.huv.ne.symm lr.hu_uniq hs p' hmono_u
              (h lr.v).natAbs (f₁ lr.v) hcv₁ (Or.inl (h_eq.trans (hp' u').1.symm))
            exact ⟨_, realizesLabeling_of_lifted hp' (fun _ ↦ rfl) hf₁_eq hf₂_eq res
              (res.cvEnd_eq.trans hf₂v_eq)⟩
          · have hdiff_int : h lr.v - h lr.u = if 0 < h lr.v then 1 else -1 := by
              rw [abs_le] at hadj_vu; split_ifs <;> omega
            have hdiff_mod : (f₂ lr.v - f₂ lr.u) - (f₁ lr.v - f₁ lr.u) = s := by
              have h1 : (h lr.v : ZMod 3) - (h lr.u : ZMod 3) = s := by
                have hcast := congrArg (Int.cast : ℤ → ZMod 3) hdiff_int
                push_cast at hcast; rw [hs_eq]; exact hcast
              rw [hh.2 lr.v, hh.2 lr.u] at h1; linear_combination h1
            obtain ⟨h1_diff, _⟩ := zmod_three_solo_step_cases _ _ _ hs
              (sub_ne_zero.mpr (f₁.valid lr.huv)) (sub_ne_zero.mpr (f₂.valid lr.huv)) hdiff_mod
            let cv_mid := f₁ lr.v + s
            have hcv_mid : cv_mid ≠ f'₁ u' := by
              dsimp [cv_mid, f'₁, u']; intro heq; apply hs
              linear_combination zmod_three_add_add_eq_sub (f₁ lr.u) s - heq + h1_diff
            let res0 := liftWalkWithPairedToggles lr.huv.ne.symm lr.hu_uniq hs p' hmono_u
              (h lr.u).natAbs cv_mid hcv_mid (Or.inl ((hp' u').1.symm))
            let res1 := prependLeafStep hcv₁ hcv_mid rfl
              (fun heq ↦ hs (by dsimp [cv_mid] at heq; linear_combination -heq)) res0
            exact ⟨_, realizesLabeling_of_lifted hp' (fun _ ↦ rfl) hf₁_eq hf₂_eq
              (res1.withCount h_succ.symm) ((res1.cvEnd_withCount h_succ.symm).trans
                (by rw [res1.cvEnd_eq, ← h_succ]; exact hf₂v_eq))⟩
          · have hdiff_int : h lr.v - h lr.u = if 0 < h lr.v then -1 else 1 := by
              rw [abs_le] at hadj_vu; split_ifs <;> omega
            have hdiff_mod : (f₂ lr.v - f₂ lr.u) - (f₁ lr.v - f₁ lr.u) = -s := by
              have h1 : (h lr.v : ZMod 3) - (h lr.u : ZMod 3) = -s := by
                have hcast := congrArg (Int.cast : ℤ → ZMod 3) hdiff_int
                push_cast at hcast; rw [hs_eq, hcast]; split_ifs <;> ring
              rw [hh.2 lr.v, hh.2 lr.u] at h1; linear_combination h1
            obtain ⟨h1_diff, _⟩ := zmod_three_solo_step_cases_neg _ _ _ hs
              (sub_ne_zero.mpr (f₁.valid lr.huv)) (sub_ne_zero.mpr (f₂.valid lr.huv)) hdiff_mod
            let res := liftWalkWithPairedToggles lr.huv.ne.symm lr.hu_uniq hs p' hmono_u
              (h lr.v).natAbs (f₁ lr.v) hcv₁ (Or.inr
                ⟨by rw [(hp' u').1]; simpa [h', u'] using h_pred, by simpa [f'₁, u'] using h1_diff⟩)
            exact ⟨_, realizesLabeling_of_lifted hp' (fun _ ↦ rfl) hf₁_eq hf₂_eq res
              (res.cvEnd_eq.trans hf₂v_eq)⟩

/-- Every `(f₁, f₂)`-compatible labeling $h$ on a tree $T$ is realized by a walk in
$\mathcal{C}_3(T)$ of length $\|h\|_1$ that toggles each vertex $w$ exactly $|h(w)|$ times in
direction $\mathrm{sign}(h(w))$ and has no opposite edges (`lem:path-norm`). -/
theorem exists_walk_length_eq_l1Norm [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {f₁ f₂ : T.Coloring (ZMod 3)} {h : V → ℤ} (hh : IsCompatible f₁ f₂ h) :
    ∃ p : (threeColoringGraph T).Walk f₁ f₂,
      p.length = l1Norm h ∧ RealizesLabeling p h ∧ ¬ HasOppositeEdges p := by
  obtain ⟨p, hp⟩ := exists_realizing_walk_of_isCompatible hT hh
  exact ⟨p, hp.length_eq, hp, hp.not_hasOppositeEdges⟩

end PathNorm

section MainResults

variable {V : Type*}

/-- The 3-coloring graph $\mathcal{C}_3(T)$ of a finite tree $T$ is connected (`thm:labelings`). -/
theorem connected_threeColoringGraph [Finite V] {T : SimpleGraph V} (hT : T.IsTree) :
    (threeColoringGraph T).Connected := by
  have := Fintype.ofFinite V
  have := nonempty_threeColoring_of_isTree hT
  refine ⟨fun f g ↦ ?_⟩
  obtain ⟨h, hh⟩ := exists_isCompatible hT f g
  obtain ⟨p, _, _, _⟩ := exists_walk_length_eq_l1Norm hT hh
  exact ⟨p⟩

/-- For any `(f, g)`-compatible labeling $h$ on a finite tree $T$,
$\mathrm{dist}_{\mathcal{C}_3(T)}(f, g) \le \|h\|_1$ (`thm:labelings`). -/
theorem dist_threeColoringGraph_le_l1Norm [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {f g : T.Coloring (ZMod 3)} {h : V → ℤ} (hh : IsCompatible f g h) :
    (threeColoringGraph T).dist f g ≤ l1Norm h := by
  obtain ⟨p, hp, _, _⟩ := exists_walk_length_eq_l1Norm hT hh
  exact hp ▸ SimpleGraph.dist_le p

private def stepLabel {G : SimpleGraph V} {f g : G.Coloring (ZMod 3)}
    (p : (threeColoringGraph G).Walk f g) (j : ℕ) (w : V) : ℤ :=
  if p.getVert (j + 1) w - p.getVert j w = 0 then 0
  else if p.getVert (j + 1) w - p.getVert j w = 1 then 1
  else -1

private lemma stepLabel_cast {G : SimpleGraph V} {f g : G.Coloring (ZMod 3)}
    (p : (threeColoringGraph G).Walk f g) (j : ℕ) (w : V) :
    (stepLabel p j w : ZMod 3) = p.getVert (j + 1) w - p.getVert j w := by
  dsimp [stepLabel]
  rcases zmod_three_cases (p.getVert (j + 1) w - p.getVert j w) with h0 | h1 | hm1
  · simp [h0]
  · simp [h1]
  · rw [hm1]; decide

private lemma stepLabel_natAbs_eq_one_iff {G : SimpleGraph V} {f g : G.Coloring (ZMod 3)}
    (p : (threeColoringGraph G).Walk f g) (j : ℕ) (w : V) :
    (stepLabel p j w).natAbs = if p.getVert (j + 1) w ≠ p.getVert j w then 1 else 0 := by
  by_cases h : p.getVert (j + 1) w = p.getVert j w
  · simp [stepLabel, h]
  · simp only [stepLabel, h, ne_eq, not_false_eq_true, ↓reduceIte]
    rcases zmod_three_cases (p.getVert (j + 1) w - p.getVert j w) with h0 | h1 | hm1
    · exact absurd (sub_eq_zero.mp h0) h
    · simp [h1]
    · rw [hm1]; decide

private lemma stepLabel_abs_le_one {G : SimpleGraph V} {f g : G.Coloring (ZMod 3)}
    (p : (threeColoringGraph G).Walk f g) (j : ℕ) (w : V) : |stepLabel p j w| ≤ 1 := by
  dsimp [stepLabel]; split_ifs <;> norm_num

private lemma l1Norm_stepLabel [Fintype V] {G : SimpleGraph V} {f g : G.Coloring (ZMod 3)}
    (p : (threeColoringGraph G).Walk f g) {j : ℕ} (hj : j < p.length) :
    l1Norm (stepLabel p j) = 1 := by
  classical
  obtain ⟨v, hv, hrest⟩ := threeColoringGraph_adj.mp (p.adj_getVert_succ hj)
  simp only [l1Norm_def, stepLabel_natAbs_eq_one_iff]
  rw [Finset.sum_eq_single v]
  · simp [hv.symm]
  · intro w _ hwv; simp [hrest w hwv]
  · intro hmem; exact absurd (Finset.mem_univ v) hmem

private lemma natAbs_sum_of_same_sign {ι : Type*} (s : Finset ι) (a : ι → ℤ)
    (hsign : (∀ i ∈ s, 0 ≤ a i) ∨ (∀ i ∈ s, a i ≤ 0)) :
    (∑ i ∈ s, a i).natAbs = ∑ i ∈ s, (a i).natAbs := by
  rcases hsign with hpos | hneg
  · have hsum := Finset.sum_nonneg hpos
    zify [hsum]; rw [abs_of_nonneg hsum]
    exact Finset.sum_congr rfl fun i hi ↦ (abs_of_nonneg (hpos i hi)).symm
  · have hsum := Finset.sum_nonpos hneg
    zify [hsum]; rw [abs_of_nonpos hsum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi ↦ (abs_of_nonpos (hneg i hi)).symm

private lemma abs_partial_sum_stepLabel_le_one {G : SimpleGraph V} {f g : G.Coloring (ZMod 3)}
    (p : (threeColoringGraph G).Walk f g) {u w : V} (hadj : G.Adj u w) {k : ℕ} (hk : k ≤ p.length) :
    |(∑ j ∈ Finset.range k, stepLabel p j u) - (∑ j ∈ Finset.range k, stepLabel p j w)| ≤ 1 := by
  let r₀ : ZMod 3 := -(f u - f w)
  have hr₀ : r₀ ≠ 0 := fun h0 ↦ f.valid hadj (sub_eq_zero.mp (neg_eq_zero.mp h0))
  have hsum : ∀ (x : V) (m : ℕ),
      ∑ j ∈ Finset.range m, (p.getVert (j + 1) x - p.getVert j x) = p.getVert m x - f x := by
    intro x m; induction m with | zero => simp | succ m ihm => rw [Finset.sum_range_succ, ihm]; ring
  have hcast : ∀ m ≤ p.length,
      (((∑ j ∈ Finset.range m, stepLabel p j u) -
        (∑ j ∈ Finset.range m, stepLabel p j w) : ℤ) : ZMod 3) ≠ r₀ := by
    intro m _ heq; push_cast at heq; simp_rw [stepLabel_cast, hsum] at heq
    exact (p.getVert m).valid hadj (by dsimp [r₀] at heq; linear_combination heq)
  have hstep_diff : ∀ j < p.length, |stepLabel p j u - stepLabel p j w| ≤ 1 := by
    intro j hj; obtain ⟨z, _, hrest⟩ := threeColoringGraph_adj.mp (p.adj_getVert_succ hj)
    by_cases hzu : z = u
    · subst hzu; rw [show stepLabel p j w = 0 by simp [stepLabel, hrest w hadj.ne.symm], sub_zero]
      exact stepLabel_abs_le_one p j z
    · rw [show stepLabel p j u = 0 by simp [stepLabel, hrest u (Ne.symm hzu)], zero_sub, abs_neg]
      exact stepLabel_abs_le_one p j w
  have hbnd : ∀ (lo hi : ℤ), lo ≤ 0 → 0 ≤ hi → hi - lo = 1 →
      (((hi + 1 : ℤ) : ZMod 3)) = r₀ → (((lo - 1 : ℤ) : ZMod 3)) = r₀ →
      ∀ m ≤ p.length,
        lo ≤ (∑ j ∈ Finset.range m, stepLabel p j u) - (∑ j ∈ Finset.range m, stepLabel p j w) ∧
        (∑ j ∈ Finset.range m, stepLabel p j u) - (∑ j ∈ Finset.range m, stepLabel p j w) ≤ hi := by
    intro lo hi hlo0 hhi0 _ hhi_r hlo_r m hm
    induction m with
    | zero => simpa using ⟨hlo0, hhi0⟩
    | succ m ihm =>
      obtain ⟨hlo, hhi⟩ := ihm (by omega)
      have hs := abs_le.mp (hstep_diff m (by omega))
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      set S := (∑ j ∈ Finset.range m, stepLabel p j u) - (∑ j ∈ Finset.range m, stepLabel p j w)
      set δ := stepLabel p m u - stepLabel p m w
      have hrew : (∑ j ∈ Finset.range m, stepLabel p j u) + stepLabel p m u -
          ((∑ j ∈ Finset.range m, stepLabel p j w) + stepLabel p m w) = S + δ := by ring
      rw [hrew]
      have hnot_r : (((S + δ : ℤ) : ZMod 3)) ≠ r₀ := by
        have hc := hcast (m + 1) hm
        rw [Finset.sum_range_succ, Finset.sum_range_succ, hrew] at hc; exact hc
      have hne_hi : S + δ ≠ hi + 1 := fun h1 ↦ hnot_r (by rw [h1, hhi_r])
      have hne_lo : S + δ ≠ lo - 1 := fun h2 ↦ hnot_r (by rw [h2, hlo_r])
      omega
  rcases (zmod_three_cases r₀).resolve_left hr₀ with hr1 | hrm1
  · obtain ⟨hlo, hhi⟩ := hbnd (-1) 0 (by norm_num) le_rfl (by norm_num)
      (by norm_num [hr1]) (by rw [show (-1 - 1 : ℤ) = (-2 : ℤ) by norm_num, hr1]; decide) k hk
    rw [abs_le]; omega
  · obtain ⟨hlo, hhi⟩ := hbnd 0 1 le_rfl (by norm_num) (by norm_num)
      (by rw [show (1 + 1 : ℤ) = (2 : ℤ) by norm_num, hrm1]; decide) (by norm_num [hrm1]) k hk
    rw [abs_le]; omega

/-- For any two 3-colorings $f, g$ of a finite tree $T$, there exists an $(f, g)$-compatible
labeling achieving $\|h\|_1 = \mathrm{dist}_{\mathcal{C}_3(T)}(f, g)$ (`thm:labelings`). -/
theorem exists_isCompatible_l1Norm_eq_dist [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (f g : T.Coloring (ZMod 3)) :
    ∃ h : V → ℤ, IsCompatible f g h ∧ l1Norm h = (threeColoringGraph T).dist f g := by
  obtain ⟨p, hp_dist⟩ := (connected_threeColoringGraph hT).exists_walk_length_eq_dist f g
  have hnopp := not_hasOppositeEdges_of_isShortestWalk hp_dist
  let h : V → ℤ := fun w ↦ ∑ j ∈ Finset.range p.length, stepLabel p j w
  refine ⟨h, ⟨fun {u w} hadj ↦ abs_partial_sum_stepLabel_le_one p hadj le_rfl, fun w ↦ ?_⟩, ?_⟩
  · dsimp [h]; push_cast; simp_rw [stepLabel_cast]
    have htele : ∀ m : ℕ,
        ∑ j ∈ Finset.range m, (p.getVert (j + 1) w - p.getVert j w) = p.getVert m w - f w := by
      intro m; induction m with | zero => simp | succ m ihm => rw [Finset.sum_range_succ, ihm]; ring
    simpa using htele p.length
  · have hsign : ∀ w : V, (∀ j ∈ Finset.range p.length, 0 ≤ stepLabel p j w) ∨
        (∀ j ∈ Finset.range p.length, stepLabel p j w ≤ 0) := by
      intro w; by_cases hex_neg : ∃ j ∈ Finset.range p.length, stepLabel p j w < 0
      · right; obtain ⟨j₀, hj₀, hneg₀⟩ := hex_neg; rw [Finset.mem_range] at hj₀
        have hdj₀ : p.getVert (j₀ + 1) w - p.getVert j₀ w = -1 := by
          rcases zmod_three_cases (p.getVert (j₀ + 1) w - p.getVert j₀ w) with h0 | h1 | hm1
          · simp [stepLabel, h0] at hneg₀
          · simp [stepLabel, h1] at hneg₀
          · exact hm1
        intro j hj; rw [Finset.mem_range] at hj; by_contra hgt; push Not at hgt
        have hdj : p.getVert (j + 1) w - p.getVert j w = 1 := by
          rcases zmod_three_cases (p.getVert (j + 1) w - p.getVert j w) with h0 | h1 | hm1
          · simp [stepLabel, h0] at hgt
          · exact h1
          · exfalso; revert hgt; dsimp [stepLabel]; rw [hm1]; decide
        rcases lt_trichotomy j j₀ with hlt | rfl | hgt'
        · exact hnopp ⟨j, j₀, w, hlt, hj₀,
            by rw [hdj, hdj₀, neg_neg], sub_ne_zero.mp (by rw [hdj]; decide)⟩
        · rw [hdj] at hdj₀; revert hdj₀; decide
        · exact hnopp ⟨j₀, j, w, hgt', hj,
            by rw [hdj₀, hdj], sub_ne_zero.mp (by rw [hdj₀]; decide)⟩
      · left; push Not at hex_neg; exact hex_neg
    simp only [l1Norm_def, h, natAbs_sum_of_same_sign _ _ (hsign _)]
    rw [Finset.sum_comm]
    have hsum1 : ∑ j ∈ Finset.range p.length, ∑ w : V, (stepLabel p j w).natAbs =
        ∑ j ∈ Finset.range p.length, 1 :=
      Finset.sum_congr rfl fun j hj ↦ l1Norm_stepLabel p (Finset.mem_range.mp hj)
    rw [hsum1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one, hp_dist]

/-- The distance between two 3-colorings $f, g$ in $\mathcal{C}_3(T)$ equals the infimum of
$\|h\|_1$ over all $(f, g)$-compatible labelings $h \in D(f, g)$ (`thm:labelings`). -/
theorem dist_threeColoringGraph_eq_sInf [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (f g : T.Coloring (ZMod 3)) :
    (threeColoringGraph T).dist f g =
      sInf {n : ℕ | ∃ h : V → ℤ, IsCompatible f g h ∧ l1Norm h = n} := by
  apply le_antisymm
  · obtain ⟨h₀, hh₀⟩ := exists_isCompatible hT f g
    refine le_csInf ⟨l1Norm h₀, h₀, hh₀, rfl⟩ ?_
    rintro n ⟨h, hh, rfl⟩; exact dist_threeColoringGraph_le_l1Norm hT hh
  · obtain ⟨h, hh, hdist⟩ := exists_isCompatible_l1Norm_eq_dist hT f g
    exact Nat.sInf_le ⟨h, hh, hdist⟩

/-- Every balanced labeling of a finite tree $T$ has $L_1$-norm at most
$\mathrm{diam}(\mathcal{C}_3(T))$ (`cor:balanced`). -/
theorem l1Norm_le_diam_of_isBalanced [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {h : V → ℤ} (hh : IsBalanced T h) : l1Norm h ≤ (threeColoringGraph T).diam := by
  obtain ⟨f, g, hfg⟩ := exists_isCompatible_of_isLabeling hT hh.1
  obtain ⟨h', hh', hdist⟩ := exists_isCompatible_l1Norm_eq_dist hT f g
  obtain ⟨m, hm⟩ := exists_int_eq_add_three_mul_of_isCompatible hT hfg hh'
  have hle_dist : l1Norm h ≤ (threeColoringGraph T).dist f g := by
    rw [← hdist, show h' = fun v ↦ h v + 3 * m from funext hm]; exact hh.2 m
  have hfin : Finite (T.Coloring (ZMod 3)) :=
    Finite.of_injective (fun c : T.Coloring (ZMod 3) ↦ (c : V → ZMod 3)) DFunLike.coe_injective
  have hconn := (@connected_iff_ediam_ne_top _ (threeColoringGraph T) ⟨f⟩ hfin).mp
    (connected_threeColoringGraph hT)
  exact hle_dist.trans (dist_le_diam hconn)

/-- For every finite tree $T$, there exists a balanced labeling achieving
$\|h\|_1 = \mathrm{diam}(\mathcal{C}_3(T))$ (`cor:balanced`). -/
theorem exists_isBalanced_l1Norm_eq_diam [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) :
    ∃ h : V → ℤ, IsBalanced T h ∧ l1Norm h = (threeColoringGraph T).diam := by
  obtain ⟨f₀⟩ := nonempty_threeColoring_of_isTree hT
  have : Nonempty (T.Coloring (ZMod 3)) := ⟨f₀⟩
  obtain ⟨f, g, hfg_diam⟩ := @SimpleGraph.exists_dist_eq_diam _ (threeColoringGraph T) ⟨f₀⟩
  obtain ⟨h, hh, hdist⟩ := exists_isCompatible_l1Norm_eq_dist hT f g
  refine ⟨h, ⟨hh.1, fun m ↦ ?_⟩, hdist.trans hfg_diam⟩
  rw [hdist]; exact dist_threeColoringGraph_le_l1Norm hT (hh.add_three_mul m)

/-- The diameter of $\mathcal{C}_3(T)$ equals the supremum of $\|h\|_1$ over all balanced
labelings of $T$ (`cor:balanced`). -/
theorem diam_threeColoringGraph_eq_sSup [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) :
    (threeColoringGraph T).diam =
      sSup {n : ℕ | ∃ h : V → ℤ, IsBalanced T h ∧ l1Norm h = n} := by
  let S : Set ℕ := {n : ℕ | ∃ h : V → ℤ, IsBalanced T h ∧ l1Norm h = n}
  have hbdd : BddAbove S := ⟨(threeColoringGraph T).diam, fun _ ⟨_, hh, hn⟩ ↦
    hn ▸ l1Norm_le_diam_of_isBalanced hT hh⟩
  obtain ⟨h, hh, hdiam⟩ := exists_isBalanced_l1Norm_eq_diam hT
  exact le_antisymm (le_csSup hbdd ⟨h, hh, hdiam⟩)
    (csSup_le ⟨(threeColoringGraph T).diam, ⟨h, hh, hdiam⟩⟩ fun _ ⟨_, hh₀, hn⟩ ↦
      hn ▸ l1Norm_le_diam_of_isBalanced hT hh₀)

end MainResults

end Papers.arxiv_2512_03789
