module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksiy Al-saadi, Joseph Natal, "Diameter
   Constraints in 2-distance Graphs", arXiv:2501.01575, https://arxiv.org/abs/2501.01575, DOI:
   https://doi.org/10.1016/j.procs.2025.10.276. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DistanceRegular

import PaperLib.Combinatorics.SimpleGraph.BoxProductMetric
import PaperLib.Combinatorics.SimpleGraph.GraphBurning
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Sharpness Families and Structural Examples for 2-Distance Graph Diameters

Formalizes the sharpness families, sporadic witness, path-complement family, and introductory cycle
examples from Oleksiy Al-saadi and Joseph Natal, *Diameter Constraints in 2-distance Graphs*
(`arXiv:2501.01575v2`).

1. **Even-$k$ sharpness family (`cycleWithTriangle`)**: for $m \ge 2$, attaching a triangle along
   edge $(0, 1)$ of the $4m$-cycle yields a connected $(4m + 1)$-vertex graph $G$ with
   $\mathrm{diam}(G) = 2m$ and connected $2$-distance graph $G_2$ with
   $\mathrm{diam}(G_2) = 2m + 2$.
2. **Sporadic $k = 3$ witness (`sharpGraphThree`)**: a connected $7$-vertex graph $G$ with
   $\mathrm{diam}(G) = 3$ and connected $2$-distance graph $G_2$ with $\mathrm{diam}(G_2) = 5$,
   combined with the even-$k$ family to prove sharpness of $\mathrm{diam}(G_2) \le k + 2$ for
   $k = 3$ and all even $k > 3$.
3. **Complement of a path $P_n$**: for $n \ge 5$, $\mathrm{diam}(\overline{P_n}) = 2$,
   $(\overline{P_n})_2 = P_n$, and $\mathrm{diam}((\overline{P_n})_2) = n - 1$; whereas at $n = 4$,
   $\overline{P_4} \cong P_4$ has $\mathrm{diam}(\overline{P_4}) = 3$ and disconnected $2$-distance
   graph $(\overline{P_4})_2$.
4. **Introductory cycle examples**: for every $m \ge 2$, the $2$-distance graph of the even cycle
   $C_{2m}$ is disconnected, whereas the $2$-distance graph of the odd cycle $C_{2m + 1}$ is
   isomorphic to $C_{2m + 1}$.

## Main declarations

* `Papers.arxiv_2501_01575.cycleWithTriangle`,
  `Papers.arxiv_2501_01575.edist_cycleWithTriangle_some_some`,
  `Papers.arxiv_2501_01575.edist_cycleWithTriangle_none_some`,
  `Papers.arxiv_2501_01575.ediam_cycleWithTriangle`,
  `Papers.arxiv_2501_01575.diam_cycleWithTriangle`,
  `Papers.arxiv_2501_01575.connected_cycleWithTriangle`,
  `Papers.arxiv_2501_01575.distGraph_two_cycleWithTriangle_adj_some_some`,
  `Papers.arxiv_2501_01575.distGraph_two_cycleWithTriangle_adj_none_some`,
  `Papers.arxiv_2501_01575.not_distGraph_two_cycleWithTriangle_adj_none_none`,
  `Papers.arxiv_2501_01575.ediam_distGraph_two_cycleWithTriangle`,
  `Papers.arxiv_2501_01575.diam_distGraph_two_cycleWithTriangle`,
  `Papers.arxiv_2501_01575.connected_distGraph_two_cycleWithTriangle`: exact distances,
  connectivity,
  and diameters of the even-$k$ sharpness family and its $2$-distance graph.
* `Papers.arxiv_2501_01575.sharpThreeRel`, `Papers.arxiv_2501_01575.sharpGraphThree`,
  `Papers.arxiv_2501_01575.ediam_sharpGraphThree`, `Papers.arxiv_2501_01575.diam_sharpGraphThree`,
  `Papers.arxiv_2501_01575.connected_sharpGraphThree`,
  `Papers.arxiv_2501_01575.ediam_distGraph_two_sharpGraphThree`,
  `Papers.arxiv_2501_01575.diam_distGraph_two_sharpGraphThree`,
  `Papers.arxiv_2501_01575.connected_distGraph_two_sharpGraphThree`: the $7$-vertex $k = 3$
  sharpness witness.
* `Papers.arxiv_2501_01575.exists_sharp_distGraph_two_ediam`,
  `Papers.arxiv_2501_01575.exists_sharp_distGraph_two_diam`: unified sharpness of the upper bound
  $k + 2$ for $k = 3$ and all even $k > 3$.
* `Papers.arxiv_2501_01575.ediam_compl_pathGraph`,
  `Papers.arxiv_2501_01575.distGraph_two_compl_pathGraph`,
  `Papers.arxiv_2501_01575.ediam_distGraph_two_compl_pathGraph`,
  `Papers.arxiv_2501_01575.diam_distGraph_two_compl_pathGraph`: exact diameter and $2$-distance
  graph of $\overline{P_n}$ for $n \ge 5$.
* `Papers.arxiv_2501_01575.ediam_compl_pathGraph_four`,
  `Papers.arxiv_2501_01575.not_connected_distGraph_two_compl_pathGraph_four`,
  `Papers.arxiv_2501_01575.ediam_distGraph_two_compl_pathGraph_four`: counterexample at $n = 4$
  showing $\mathrm{diam}(\overline{P_4}) = 3$ and $(\overline{P_4})_2$ is disconnected.
* `Papers.arxiv_2501_01575.not_connected_distGraph_two_cycleGraph_even`,
  `Papers.arxiv_2501_01575.nonempty_iso_distGraph_two_cycleGraph_odd`: disconnectedness of
  $(C_{2m})_2$ and self-$2$-distance isomorphism $C_{2m + 1} \simeq_g (C_{2m + 1})_2$ for $m \ge 2$.

## Source correspondence

* `main.tex` (`arXiv:2501.01575v2`):
  - Section 1 (`line 147`, `\label{fig:evenDisc}`):
    `not_connected_distGraph_two_cycleGraph_even`, `nonempty_iso_distGraph_two_cycleGraph_odd`.
  - Section 3 (`\label{cor:keven}`, `\label{ref:StarCutset}`, `lines 861–941`):
    `cycleWithTriangle`, `edist_cycleWithTriangle_some_some`, `edist_cycleWithTriangle_none_some`,
    `ediam_cycleWithTriangle`, `diam_cycleWithTriangle`, `connected_cycleWithTriangle`,
    `ediam_distGraph_two_cycleWithTriangle`, `diam_distGraph_two_cycleWithTriangle`,
    `connected_distGraph_two_cycleWithTriangle`, `sharpGraphThree`, `ediam_sharpGraphThree`,
    `diam_sharpGraphThree`, `connected_sharpGraphThree`, `ediam_distGraph_two_sharpGraphThree`,
    `diam_distGraph_two_sharpGraphThree`, `connected_distGraph_two_sharpGraphThree`,
    `exists_sharp_distGraph_two_ediam`, `exists_sharp_distGraph_two_diam`.
  - Section 4 (`line 950`):
    `ediam_compl_pathGraph`, `distGraph_two_compl_pathGraph`,
    `ediam_distGraph_two_compl_pathGraph`, `diam_distGraph_two_compl_pathGraph`,
    `ediam_compl_pathGraph_four`, `not_connected_distGraph_two_compl_pathGraph_four`,
    `ediam_distGraph_two_compl_pathGraph_four`.
-/

@[expose] public section

namespace Papers.arxiv_2501_01575

open SimpleGraph

/-! ### Shared Lipschitz potential and circular-distance helpers -/

private lemma le_walk_length_of_potential {V : Type*} {G : SimpleGraph V} (φ : V → ℕ)
    (hφ : ∀ {a b : V}, G.Adj a b → φ a ≤ φ b + 1 ∧ φ b ≤ φ a + 1)
    {u v : V} (w : G.Walk u v) : φ v ≤ φ u + w.length ∧ φ u ≤ φ v + w.length := by
  induction w with
  | nil => simp
  | @cons a b c hab w' ih => have hstep := hφ hab; rw [Walk.length_cons]; omega

private lemma sub_le_edist_of_potential {V : Type*} {G : SimpleGraph V} (φ : V → ℕ)
    (hφ : ∀ {a b : V}, G.Adj a b → φ a ≤ φ b + 1 ∧ φ b ≤ φ a + 1)
    (u v : V) : ((φ v - φ u : ℕ) : ℕ∞) ≤ G.edist u v := by
  refine le_iInf fun w ↦ Nat.cast_le.mpr ?_
  have h := (le_walk_length_of_potential φ hφ w).1
  omega

private def circDist (n : ℕ) (i j : Fin n) : ℕ :=
  if i.val ≤ j.val then min (j.val - i.val) (n - (j.val - i.val))
  else min (i.val - j.val) (n - (i.val - j.val))

private lemma circDist_self {n : ℕ} (i : Fin n) : circDist n i i = 0 := by
  dsimp [circDist]; simp

private lemma circDist_comm {n : ℕ} (i j : Fin n) : circDist n i j = circDist n j i := by
  dsimp [circDist]; split_ifs <;> omega

private lemma circDist_le_half {n : ℕ} (i j : Fin n) : circDist n i j ≤ n / 2 := by
  dsimp [circDist]; split_ifs <;> omega

private lemma fin_add_one_val {n : ℕ} [NeZero n] (hn : 2 ≤ n) (x : Fin n) :
    (x + 1).val = if x.val + 1 < n then x.val + 1 else 0 := by
  have hone : (1 : Fin n).val = 1 := by change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add, hone]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have hlast : x.val + 1 = n := by omega
    simp [hlast]

private lemma enat_one_add_min_natCast (a b : ℕ) :
    (1 : ℕ∞) + min (a : ℕ∞) (b : ℕ∞) = ((1 + min a b : ℕ) : ℕ∞) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (Nat.cast_le.mpr h)]; push_cast; rfl
  · rw [min_eq_right h, min_eq_right (Nat.cast_le.mpr h)]; push_cast; rfl

private lemma circDist_step_of_cycleGraph_adj {n : ℕ} (hn : 3 ≤ n) {i a b : Fin n}
    (hab : (cycleGraph n).Adj a b) :
    circDist n i a ≤ circDist n i b + 1 ∧ circDist n i b ≤ circDist n i a + 1 := by
  have : NeZero n := ⟨by omega⟩
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hab with rfl | rfl
  · have hadd := fin_add_one_val (by omega) a
    dsimp [circDist]; rw [hadd]; split_ifs <;> omega
  · have hadd := fin_add_one_val (by omega) b
    dsimp [circDist]; rw [hadd]; split_ifs <;> omega

private lemma exists_walk_cycleGraph_add_nat {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    ∀ (k : ℕ) (i : Fin n), ∃ w : (cycleGraph n).Walk i (i + Fin.ofNat n k), w.length = k
  | 0, i => ⟨Walk.nil.copy rfl (by ext; simp), by simp⟩
  | k + 1, i => by
    obtain ⟨w', hw'⟩ := exists_walk_cycleGraph_add_nat hn k (i + 1)
    have hadj : (cycleGraph n).Adj i (i + 1) := TauCeti.cycleGraph_adj_add_one hn i
    have hEq : i + 1 + Fin.ofNat n k = i + Fin.ofNat n (k + 1) := by
      rw [add_assoc]; congr 1; ext
      simp only [Fin.val_add, Fin.val_ofNat, Fin.val_one' n, Nat.mod_eq_of_lt (by omega : 1 < n),
        Nat.add_mod_mod, Nat.add_comm 1 k]
    exact ⟨(Walk.cons hadj w').copy rfl hEq, by simp [hw']⟩

private lemma edist_cycleGraph_eq_circDist {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    (cycleGraph n).edist i j = (circDist n i j : ℕ) := by
  have : NeZero n := ⟨by omega⟩
  refine le_antisymm ?_ ?_
  · have hstep : ∀ (a b : Fin n), a.val ≤ b.val →
        (cycleGraph n).edist a b ≤ ((min (b.val - a.val) (n - (b.val - a.val)) : ℕ) : ℕ∞) := by
      intro a b hab
      have h1 : (cycleGraph n).edist a b ≤ (b.val - a.val : ℕ) := by
        obtain ⟨w, hw⟩ := exists_walk_cycleGraph_add_nat hn (b.val - a.val) a
        have hEq : a + Fin.ofNat n (b.val - a.val) = b := by
          ext; simp only [Fin.val_add, Fin.val_ofNat]
          rw [Nat.mod_eq_of_lt (by omega : b.val - a.val < n),
            show a.val + (b.val - a.val) = b.val by omega, Nat.mod_eq_of_lt b.isLt]
        exact (w.copy rfl hEq).edist_le.trans_eq (by simp [hw])
      have h2 : (cycleGraph n).edist a b ≤ (n - (b.val - a.val) : ℕ) := by
        obtain ⟨w, hw⟩ := exists_walk_cycleGraph_add_nat hn (n - (b.val - a.val)) b
        have hEq : b + Fin.ofNat n (n - (b.val - a.val)) = a := by
          ext; simp only [Fin.val_add, Fin.val_ofNat]
          by_cases heq : a.val = b.val
          · rw [heq, Nat.sub_self, Nat.sub_zero, Nat.mod_self, add_zero, Nat.mod_eq_of_lt b.isLt]
          · rw [Nat.mod_eq_of_lt (by omega : n - (b.val - a.val) < n),
              show b.val + (n - (b.val - a.val)) = a.val + n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
        exact (w.copy rfl hEq).reverse.edist_le.trans_eq (by simp [hw])
      exact le_min h1 h2
    dsimp [circDist]
    split_ifs with hij
    · exact hstep i j hij
    · rw [edist_comm]; exact hstep j i (by omega)
  · have hlb := sub_le_edist_of_potential (circDist n i)
      (fun hab ↦ circDist_step_of_cycleGraph_adj hn hab) i j
    simpa [circDist_self] using hlb

private lemma circDist_eq_one_iff {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    circDist n i j = 1 ↔ (cycleGraph n).Adj i j := by
  rw [← edist_eq_one_iff_adj, edist_cycleGraph_eq_circDist hn, Nat.cast_eq_one]

private lemma circDist_eq_two_iff_val {n : ℕ} (hn : 5 ≤ n) (i j : Fin n) :
    circDist n i j = 2 ↔
      j.val = i.val + 2 ∨ i.val = j.val + 2 ∨
      i.val + n = j.val + 2 ∨ j.val + n = i.val + 2 := by
  dsimp [circDist]; split_ifs <;> omega

private lemma circDist_triangle {n : ℕ} (hn : 3 ≤ n) (i j k : Fin n) :
    circDist n i k ≤ circDist n i j + circDist n j k := by
  have h : ((circDist n i k : ℕ) : ℕ∞) ≤ ((circDist n i j + circDist n j k : ℕ) : ℕ∞) := by
    rw [Nat.cast_add, ← edist_cycleGraph_eq_circDist hn,
      ← edist_cycleGraph_eq_circDist hn, ← edist_cycleGraph_eq_circDist hn]
    exact (cycleGraph n).edist_triangle
  exact Nat.cast_le.mp h

private lemma distGraph_two_cycleGraph_adj_iff {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    ((cycleGraph n).distGraph 2).Adj i j ↔ circDist n i j = 2 := by
  rw [distGraph_adj, edist_cycleGraph_eq_circDist hn, Nat.cast_ofNat]
  constructor
  · intro h; exact Nat.cast_injective h.2
  · intro h; refine ⟨?_, by rw [h]; rfl⟩; rintro rfl; simp [circDist_self] at h

/-! ### 1. Even-$k$ sharpness family (`cycleWithTriangle`) -/

section CycleWithTriangle

/-- The $(4m + 1)$-vertex graph obtained from the cycle `cycleGraph (4 * m)` by attaching an extra
vertex `none` adjacent to vertices `0` and `1` (forming a triangle on `{none, some 0, some 1}`). -/
def cycleWithTriangle (m : ℕ) : SimpleGraph (Option (Fin (4 * m))) where
  Adj u v := match u, v with
    | some i, some j => (cycleGraph (4 * m)).Adj i j
    | none, some i => i.val = 0 ∨ i.val = 1
    | some i, none => i.val = 0 ∨ i.val = 1
    | none, none => False
  symm := ⟨by rintro (a | a) (b | b) h <;> first | exact h | exact h.symm⟩
  loopless := ⟨by
    rintro (a | a) h
    · exact h
    · exact (cycleGraph (4 * m)).loopless.irrefl a h⟩

/-- Definitional expansion of `Papers.arxiv_2501_01575.cycleWithTriangle`. -/
theorem cycleWithTriangle_def (m : ℕ) :
    cycleWithTriangle m =
      { Adj := fun u v ↦ match u, v with
          | some i, some j => (cycleGraph (4 * m)).Adj i j
          | none, some i => i.val = 0 ∨ i.val = 1
          | some i, none => i.val = 0 ∨ i.val = 1
          | none, none => False
        symm := ⟨by rintro (a | a) (b | b) h <;> first | exact h | exact h.symm⟩
        loopless := ⟨by
          rintro (a | a) h
          · exact h
          · exact (cycleGraph (4 * m)).loopless.irrefl a h⟩ } := rfl

@[simp, grind =] theorem cycleWithTriangle_adj_some_some (m : ℕ) (i j : Fin (4 * m)) :
    (cycleWithTriangle m).Adj (some i) (some j) ↔ (cycleGraph (4 * m)).Adj i j := Iff.rfl

@[simp, grind =] theorem cycleWithTriangle_adj_none_some (m : ℕ) (i : Fin (4 * m)) :
    (cycleWithTriangle m).Adj none (some i) ↔ i.val = 0 ∨ i.val = 1 := Iff.rfl

@[simp, grind =] theorem cycleWithTriangle_adj_some_none (m : ℕ) (i : Fin (4 * m)) :
    (cycleWithTriangle m).Adj (some i) none ↔ i.val = 0 ∨ i.val = 1 := Iff.rfl

/-- The apex vertex `none` in `cycleWithTriangle m` is not adjacent to itself. -/
theorem not_cycleWithTriangle_adj_none_none (m : ℕ) :
    ¬ (cycleWithTriangle m).Adj none none := id

private def cycleWithTriangleSomeHom (m : ℕ) : cycleGraph (4 * m) →g cycleWithTriangle m where
  toFun := some
  map_rel' h := h

/-- Exact extended distance between two cycle vertices in `cycleWithTriangle m` for `2 ≤ m`:
it coincides with the extended distance in `cycleGraph (4 * m)`. -/
theorem edist_cycleWithTriangle_some_some {m : ℕ} (hm : 2 ≤ m) (i j : Fin (4 * m)) :
    (cycleWithTriangle m).edist (some i) (some j) = (cycleGraph (4 * m)).edist i j := by
  rw [edist_cycleGraph_eq_circDist (by omega)]
  refine le_antisymm ?_ ?_
  · calc (cycleWithTriangle m).edist (some i) (some j)
        ≤ (cycleGraph (4 * m)).edist i j := (cycleWithTriangleSomeHom m).edist_le i j
      _ = (circDist (4 * m) i j : ℕ) := edist_cycleGraph_eq_circDist (by omega) i j
  · let v0 : Fin (4 * m) := ⟨0, by omega⟩
    let v1 : Fin (4 * m) := ⟨1, by omega⟩
    let φ : Option (Fin (4 * m)) → ℕ
      | some x => circDist (4 * m) i x
      | none => min (circDist (4 * m) i v0) (circDist (4 * m) i v1) + 1
    have h01 : circDist (4 * m) v0 v1 = 1 := by dsimp [circDist, v0, v1]; omega
    have hstep_none : ∀ b : Fin (4 * m), (cycleWithTriangle m).Adj none (some b) →
        φ none ≤ φ (some b) + 1 ∧ φ (some b) ≤ φ none + 1 := by
      intro b hb
      rcases hb with hb0 | hb1
      · have hbeq : b = v0 := Fin.ext hb0; subst hbeq
        have htri := circDist_triangle (by omega) i v1 v0
        rw [circDist_comm v1 v0, h01] at htri; dsimp [φ]; omega
      · have hbeq : b = v1 := Fin.ext hb1; subst hbeq
        have htri := circDist_triangle (by omega) i v0 v1
        rw [h01] at htri; dsimp [φ]; omega
    have hφ : ∀ {a b}, (cycleWithTriangle m).Adj a b → φ a ≤ φ b + 1 ∧ φ b ≤ φ a + 1 := by
      rintro (_ | a) (_ | b) hab
      · exact False.elim hab
      · exact hstep_none b hab
      · have := hstep_none a hab.symm; exact ⟨this.2, this.1⟩
      · have h1 : circDist (4 * m) a b = 1 := (circDist_eq_one_iff (by omega) a b).mpr hab
        have htri1 := circDist_triangle (by omega) i a b
        have htri2 := circDist_triangle (by omega) i b a
        rw [circDist_comm b a] at htri2; dsimp [φ]; omega
    have hlb := sub_le_edist_of_potential φ hφ (some i) (some j)
    simpa [φ, circDist_self] using hlb

/-- Exact extended distance from the attached apex `none` to any cycle vertex `some i` in
`cycleWithTriangle m` for `2 ≤ m`. -/
theorem edist_cycleWithTriangle_none_some {m : ℕ} (hm : 2 ≤ m) (i : Fin (4 * m)) :
    (cycleWithTriangle m).edist none (some i) =
      1 + min ((cycleGraph (4 * m)).edist ⟨0, by omega⟩ i)
        ((cycleGraph (4 * m)).edist ⟨1, by omega⟩ i) := by
  let v0 : Fin (4 * m) := ⟨0, by omega⟩
  let v1 : Fin (4 * m) := ⟨1, by omega⟩
  rw [edist_cycleGraph_eq_circDist (by omega) v0 i, edist_cycleGraph_eq_circDist (by omega) v1 i,
    enat_one_add_min_natCast]
  refine le_antisymm ?_ ?_
  · have hbound : ∀ v : Fin (4 * m), (cycleWithTriangle m).Adj none (some v) →
        (cycleWithTriangle m).edist none (some i) ≤ (1 + circDist (4 * m) v i : ℕ) := by
      intro v hv
      calc (cycleWithTriangle m).edist none (some i)
          ≤ (cycleWithTriangle m).edist none (some v) +
              (cycleWithTriangle m).edist (some v) (some i) :=
            (cycleWithTriangle m).edist_triangle
        _ = 1 + (circDist (4 * m) v i : ℕ) := by
            rw [edist_eq_one_iff_adj.mpr hv, edist_cycleWithTriangle_some_some hm v i,
              edist_cycleGraph_eq_circDist (by omega)]
        _ = ((1 + circDist (4 * m) v i : ℕ) : ℕ∞) := by push_cast; rfl
    rcases le_total (circDist (4 * m) v0 i) (circDist (4 * m) v1 i) with hle | hle
    · rw [min_eq_left hle]; exact hbound v0 (Or.inl rfl)
    · rw [min_eq_right hle]; exact hbound v1 (Or.inr rfl)
  · let φ : Option (Fin (4 * m)) → ℕ
      | none => 0
      | some x => 1 + min (circDist (4 * m) v0 x) (circDist (4 * m) v1 x)
    have hstep_none : ∀ b : Fin (4 * m), (cycleWithTriangle m).Adj none (some b) →
        φ none ≤ φ (some b) + 1 ∧ φ (some b) ≤ φ none + 1 := by
      intro b hb
      rcases hb with hb0 | hb1
      · have hbeq : b = v0 := Fin.ext hb0; subst hbeq; dsimp [φ]; simp [circDist_self]
      · have hbeq : b = v1 := Fin.ext hb1; subst hbeq; dsimp [φ]; simp [circDist_self]
    have hφ : ∀ {a b}, (cycleWithTriangle m).Adj a b → φ a ≤ φ b + 1 ∧ φ b ≤ φ a + 1 := by
      rintro (_ | a) (_ | b) hab
      · exact False.elim hab
      · exact hstep_none b hab
      · have := hstep_none a hab.symm; exact ⟨this.2, this.1⟩
      · have h1 : circDist (4 * m) a b = 1 := (circDist_eq_one_iff (by omega) a b).mpr hab
        have ha0 := circDist_triangle (by omega) v0 a b
        have hb0 := circDist_triangle (by omega) v0 b a
        have ha1 := circDist_triangle (by omega) v1 a b
        have hb1 := circDist_triangle (by omega) v1 b a
        rw [circDist_comm b a] at hb0 hb1; dsimp [φ]; omega
    have hlb := sub_le_edist_of_potential φ hφ none (some i)
    simpa [φ] using hlb

private lemma one_add_min_circDist_zero_one_le {m : ℕ} (hm : 2 ≤ m) (i : Fin (4 * m)) :
    1 + min (circDist (4 * m) ⟨0, by omega⟩ i) (circDist (4 * m) ⟨1, by omega⟩ i) ≤ 2 * m := by
  dsimp [circDist]; split_ifs <;> omega

/-- For `2 ≤ m`, the extended diameter of `cycleWithTriangle m` is `2 * m`. -/
theorem ediam_cycleWithTriangle {m : ℕ} (hm : 2 ≤ m) :
    (cycleWithTriangle m).ediam = (2 * m : ℕ) := by
  refine le_antisymm ?_ ?_
  · refine ediam_le_of_edist_le fun u v ↦ ?_
    cases u with
    | none =>
      cases v with
      | none => simp
      | some j =>
        rw [edist_cycleWithTriangle_none_some hm j,
          edist_cycleGraph_eq_circDist (by omega), edist_cycleGraph_eq_circDist (by omega),
          enat_one_add_min_natCast, Nat.cast_le]
        exact one_add_min_circDist_zero_one_le hm j
    | some i =>
      cases v with
      | none =>
        rw [edist_comm, edist_cycleWithTriangle_none_some hm i,
          edist_cycleGraph_eq_circDist (by omega), edist_cycleGraph_eq_circDist (by omega),
          enat_one_add_min_natCast, Nat.cast_le]
        exact one_add_min_circDist_zero_one_le hm i
      | some j =>
        rw [edist_cycleWithTriangle_some_some hm i j, edist_cycleGraph_eq_circDist (by omega),
          Nat.cast_le]
        have := circDist_le_half i j; omega
  · calc ((2 * m : ℕ) : ℕ∞)
        = (cycleWithTriangle m).edist (some ⟨0, by omega⟩) (some ⟨2 * m, by omega⟩) := by
          rw [edist_cycleWithTriangle_some_some hm, edist_cycleGraph_eq_circDist (by omega)]
          congr 1; dsimp [circDist]; omega
      _ ≤ (cycleWithTriangle m).ediam := edist_le_ediam

/-- For `2 ≤ m`, the finite diameter of `cycleWithTriangle m` is `2 * m`. -/
theorem diam_cycleWithTriangle {m : ℕ} (hm : 2 ≤ m) :
    (cycleWithTriangle m).diam = 2 * m := by
  rw [diam, ediam_cycleWithTriangle hm, ENat.toNat_natCast]

/-- For `2 ≤ m`, `cycleWithTriangle m` is connected. -/
theorem connected_cycleWithTriangle {m : ℕ} (hm : 2 ≤ m) :
    (cycleWithTriangle m).Connected :=
  connected_of_ediam_ne_top (by rw [ediam_cycleWithTriangle hm]; exact ENat.natCast_ne_top _)

/-- Adjacency between two cycle vertices in `(cycleWithTriangle m).distGraph 2` for `2 ≤ m`. -/
theorem distGraph_two_cycleWithTriangle_adj_some_some {m : ℕ} (hm : 2 ≤ m)
    (i j : Fin (4 * m)) :
    ((cycleWithTriangle m).distGraph 2).Adj (some i) (some j) ↔
      ((cycleGraph (4 * m)).distGraph 2).Adj i j := by
  simp only [distGraph_adj, edist_cycleWithTriangle_some_some hm, ne_eq, Option.some.injEq]

/-- Adjacency between `none` and `some i` in `(cycleWithTriangle m).distGraph 2` for `2 ≤ m`. -/
theorem distGraph_two_cycleWithTriangle_adj_none_some {m : ℕ} (hm : 2 ≤ m) (i : Fin (4 * m)) :
    ((cycleWithTriangle m).distGraph 2).Adj none (some i) ↔
      i.val = 2 ∨ i.val = 4 * m - 1 := by
  rw [distGraph_adj, edist_cycleWithTriangle_none_some hm,
    edist_cycleGraph_eq_circDist (by omega), edist_cycleGraph_eq_circDist (by omega),
    enat_one_add_min_natCast, Nat.cast_inj]
  constructor
  · rintro ⟨-, hnat⟩; dsimp [circDist] at hnat; split_ifs at hnat <;> omega
  · intro hi; refine ⟨by simp, ?_⟩; dsimp [circDist]; split_ifs <;> omega

/-- `none` is not self-adjacent in `(cycleWithTriangle m).distGraph 2`. -/
theorem not_distGraph_two_cycleWithTriangle_adj_none_none (m : ℕ) :
    ¬ ((cycleWithTriangle m).distGraph 2).Adj none none :=
  ((cycleWithTriangle m).distGraph 2).loopless.irrefl none

private def evenCycleEmbed {m : ℕ} (hm : 2 ≤ m) :
    cycleGraph (2 * m) →g (cycleWithTriangle m).distGraph 2 where
  toFun r := some ⟨2 * r.val, by omega⟩
  map_rel' {a b} hab := by
    rw [distGraph_two_cycleWithTriangle_adj_some_some hm,
      distGraph_two_cycleGraph_adj_iff (by omega), circDist_eq_two_iff_val (by omega)]
    have hstep := (circDist_eq_one_iff (by omega) a b).mpr hab
    dsimp [circDist] at hstep ⊢
    split_ifs at hstep <;> omega

private def oddCycleEmbed {m : ℕ} (hm : 2 ≤ m) :
    cycleGraph (2 * m) →g (cycleWithTriangle m).distGraph 2 where
  toFun r := some ⟨2 * r.val + 1, by omega⟩
  map_rel' {a b} hab := by
    rw [distGraph_two_cycleWithTriangle_adj_some_some hm,
      distGraph_two_cycleGraph_adj_iff (by omega), circDist_eq_two_iff_val (by omega)]
    have hstep := (circDist_eq_one_iff (by omega) a b).mpr hab
    dsimp [circDist] at hstep ⊢
    split_ifs at hstep <;> omega

private lemma eccent_distGraph_two_cycleWithTriangle_none_le {m : ℕ} (hm : 2 ≤ m) :
    ((cycleWithTriangle m).distGraph 2).eccent none ≤ (m + 1 : ℕ) := by
  rw [eccent_le_iff]
  rintro (_ | i)
  · simp
  · by_cases heven : i.val % 2 = 0
    · let r : Fin (2 * m) := ⟨i.val / 2, by omega⟩
      let r1 : Fin (2 * m) := ⟨1, by omega⟩
      have hsi : some i = evenCycleEmbed hm r := by
        congr 1; ext; dsimp [evenCycleEmbed, r]; omega
      have hadj : ((cycleWithTriangle m).distGraph 2).Adj none (evenCycleEmbed hm r1) := by
        change ((cycleWithTriangle m).distGraph 2).Adj none (some ⟨2 * r1.val, _⟩)
        rw [distGraph_two_cycleWithTriangle_adj_none_some hm]; left; dsimp [r1]
      calc ((cycleWithTriangle m).distGraph 2).edist none (some i)
          = ((cycleWithTriangle m).distGraph 2).edist none (evenCycleEmbed hm r) := by rw [hsi]
        _ ≤ ((cycleWithTriangle m).distGraph 2).edist none (evenCycleEmbed hm r1) +
            ((cycleWithTriangle m).distGraph 2).edist (evenCycleEmbed hm r1)
              (evenCycleEmbed hm r) := ((cycleWithTriangle m).distGraph 2).edist_triangle
        _ ≤ 1 + (cycleGraph (2 * m)).edist r1 r := by
            rw [edist_eq_one_iff_adj.mpr hadj]
            exact add_le_add_right ((evenCycleEmbed hm).edist_le r1 r) 1
        _ = 1 + (circDist (2 * m) r1 r : ℕ) := by rw [edist_cycleGraph_eq_circDist (by omega)]
        _ ≤ ((m + 1 : ℕ) : ℕ∞) := by
            have hle := circDist_le_half r1 r; norm_cast; omega
    · let r : Fin (2 * m) := ⟨i.val / 2, by omega⟩
      let rlast : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
      have hsi : some i = oddCycleEmbed hm r := by
        congr 1; ext; dsimp [oddCycleEmbed, r]; omega
      have hadj : ((cycleWithTriangle m).distGraph 2).Adj none (oddCycleEmbed hm rlast) := by
        change ((cycleWithTriangle m).distGraph 2).Adj none (some ⟨2 * rlast.val + 1, _⟩)
        rw [distGraph_two_cycleWithTriangle_adj_none_some hm]; right; dsimp [rlast]; omega
      calc ((cycleWithTriangle m).distGraph 2).edist none (some i)
          = ((cycleWithTriangle m).distGraph 2).edist none (oddCycleEmbed hm r) := by rw [hsi]
        _ ≤ ((cycleWithTriangle m).distGraph 2).edist none (oddCycleEmbed hm rlast) +
            ((cycleWithTriangle m).distGraph 2).edist (oddCycleEmbed hm rlast)
              (oddCycleEmbed hm r) := ((cycleWithTriangle m).distGraph 2).edist_triangle
        _ ≤ 1 + (cycleGraph (2 * m)).edist rlast r := by
            rw [edist_eq_one_iff_adj.mpr hadj]
            exact add_le_add_right ((oddCycleEmbed hm).edist_le rlast r) 1
        _ = 1 + (circDist (2 * m) rlast r : ℕ) := by rw [edist_cycleGraph_eq_circDist (by omega)]
        _ ≤ ((m + 1 : ℕ) : ℕ∞) := by
            have hle := circDist_le_half rlast r; norm_cast; omega

/-- For `2 ≤ m`, the extended diameter of `(cycleWithTriangle m).distGraph 2` is `2 * m + 2`. -/
theorem ediam_distGraph_two_cycleWithTriangle {m : ℕ} (hm : 2 ≤ m) :
    ((cycleWithTriangle m).distGraph 2).ediam = (2 * m + 2 : ℕ) := by
  refine le_antisymm ?_ ?_
  · calc ((cycleWithTriangle m).distGraph 2).ediam
        ≤ 2 * ((cycleWithTriangle m).distGraph 2).eccent none :=
          ((cycleWithTriangle m).distGraph 2).ediam_le_two_mul_eccent none
      _ ≤ 2 * ((m + 1 : ℕ) : ℕ∞) :=
          mul_le_mul_right (eccent_distGraph_two_cycleWithTriangle_none_le hm) 2
      _ = ((2 * m + 2 : ℕ) : ℕ∞) := by push_cast; ring
  · let ce : Fin (2 * m) := ⟨m + 1, by omega⟩
    let co : Fin (2 * m) := ⟨m - 1, by omega⟩
    let φ : Option (Fin (4 * m)) → ℕ
      | none => m + 1
      | some i =>
        if i.val % 2 = 0 then circDist (2 * m) ⟨i.val / 2, by omega⟩ ce
        else (2 * m + 2) - circDist (2 * m) ⟨i.val / 2, by omega⟩ co
    have hφ_none_some : ∀ i : Fin (4 * m),
        ((cycleWithTriangle m).distGraph 2).Adj none (some i) →
        φ none ≤ φ (some i) + 1 ∧ φ (some i) ≤ φ none + 1 := by
      intro i hi
      rw [distGraph_two_cycleWithTriangle_adj_none_some hm] at hi
      rcases hi with hi2 | hilast
      · have hmod : i.val % 2 = 0 := by omega
        have hdiv : i.val / 2 = 1 := by omega
        have hd : circDist (2 * m) ⟨i.val / 2, by omega⟩ ce = m := by
          dsimp [circDist, ce]; simp only [hdiv]; split_ifs <;> omega
        dsimp [φ]; simp only [hmod, ↓reduceIte, hd]; omega
      · have hmod : ¬ (i.val % 2 = 0) := by omega
        have hdiv : i.val / 2 = 2 * m - 1 := by omega
        have hd : circDist (2 * m) ⟨i.val / 2, by omega⟩ co = m := by
          dsimp [circDist, co]; simp only [hdiv]; split_ifs <;> omega
        dsimp [φ]; simp only [hmod, ↓reduceIte, hd]; omega
    have hφ : ∀ {a b}, ((cycleWithTriangle m).distGraph 2).Adj a b →
        φ a ≤ φ b + 1 ∧ φ b ≤ φ a + 1 := by
      rintro (_ | a) (_ | b) hab
      · exact False.elim (not_distGraph_two_cycleWithTriangle_adj_none_none m hab)
      · exact hφ_none_some b hab
      · have := hφ_none_some a hab.symm; exact ⟨this.2, this.1⟩
      · rw [distGraph_two_cycleWithTriangle_adj_some_some hm,
          distGraph_two_cycleGraph_adj_iff (by omega),
          circDist_eq_two_iff_val (by omega)] at hab
        have hstep : circDist (2 * m) ⟨a.val / 2, by omega⟩ ⟨b.val / 2, by omega⟩ = 1 := by
          dsimp [circDist]; split_ifs <;> omega
        have hpar : a.val % 2 = b.val % 2 := by omega
        by_cases ha : a.val % 2 = 0
        · have hb : b.val % 2 = 0 := by omega
          have htri1 := circDist_triangle (by omega)
            ⟨a.val / 2, by omega⟩ ⟨b.val / 2, by omega⟩ ce
          have htri2 := circDist_triangle (by omega)
            ⟨b.val / 2, by omega⟩ ⟨a.val / 2, by omega⟩ ce
          rw [circDist_comm ⟨b.val / 2, by omega⟩ ⟨a.val / 2, by omega⟩] at htri2
          dsimp [φ]; simp only [ha, hb, ↓reduceIte]; omega
        · have hb : ¬ (b.val % 2 = 0) := by omega
          have htri1 := circDist_triangle (by omega)
            ⟨a.val / 2, by omega⟩ ⟨b.val / 2, by omega⟩ co
          have htri2 := circDist_triangle (by omega)
            ⟨b.val / 2, by omega⟩ ⟨a.val / 2, by omega⟩ co
          rw [circDist_comm ⟨b.val / 2, by omega⟩ ⟨a.val / 2, by omega⟩] at htri2
          have hlea := circDist_le_half (⟨a.val / 2, by omega⟩ : Fin (2 * m)) co
          have hleb := circDist_le_half (⟨b.val / 2, by omega⟩ : Fin (2 * m)) co
          dsimp [φ]; simp only [ha, hb, ↓reduceIte]; omega
    let u : Option (Fin (4 * m)) := some ⟨2 * m + 2, by omega⟩
    let v : Option (Fin (4 * m)) := some ⟨2 * m - 1, by omega⟩
    have hφu : φ u = 0 := by
      have hmod : (2 * m + 2) % 2 = 0 := by omega
      have hdiv : (⟨(2 * m + 2) / 2, by omega⟩ : Fin (2 * m)) = ce := by
        ext; dsimp [ce]; omega
      dsimp [φ, u]; simp only [hmod, ↓reduceIte, hdiv, circDist_self]
    have hφv : φ v = 2 * m + 2 := by
      have hmod : ¬ ((2 * m - 1) % 2 = 0) := by omega
      have hdiv : (⟨(2 * m - 1) / 2, by omega⟩ : Fin (2 * m)) = co := by
        ext; dsimp [co]; omega
      dsimp [φ, v]; simp only [hmod, ↓reduceIte, hdiv, circDist_self]; omega
    calc ((2 * m + 2 : ℕ) : ℕ∞)
        = ((φ v - φ u : ℕ) : ℕ∞) := by rw [hφu, hφv, tsub_zero]
      _ ≤ ((cycleWithTriangle m).distGraph 2).edist u v := sub_le_edist_of_potential φ hφ u v
      _ ≤ ((cycleWithTriangle m).distGraph 2).ediam := edist_le_ediam

/-- For `2 ≤ m`, the finite diameter of `(cycleWithTriangle m).distGraph 2` is `2 * m + 2`. -/
theorem diam_distGraph_two_cycleWithTriangle {m : ℕ} (hm : 2 ≤ m) :
    ((cycleWithTriangle m).distGraph 2).diam = 2 * m + 2 := by
  rw [diam, ediam_distGraph_two_cycleWithTriangle hm, ENat.toNat_natCast]

/-- For `2 ≤ m`, `(cycleWithTriangle m).distGraph 2` is connected. -/
theorem connected_distGraph_two_cycleWithTriangle {m : ℕ} (hm : 2 ≤ m) :
    ((cycleWithTriangle m).distGraph 2).Connected :=
  connected_of_ediam_ne_top
    (by rw [ediam_distGraph_two_cycleWithTriangle hm]; exact ENat.natCast_ne_top _)

end CycleWithTriangle

/-! ### 2. Sporadic $k = 3$ witness (`sharpGraphThree`) and Corollary `cor:keven` -/

section SharpGraphThree

/-- Boolean adjacency predicate for `Papers.arxiv_2501_01575.sharpGraphThree`, encoding the 12 edges
`(0,1), (0,2), (0,6), (1,2), (1,5), (1,6), (2,3), (2,5), (3,4), (3,5), (3,6), (5,6)` on `Fin 7`. -/
def sharpThreeRel (u v : Fin 7) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  (a == 0 && (b == 1 || b == 2 || b == 6)) ||
  (a == 1 && (b == 2 || b == 5 || b == 6)) ||
  (a == 2 && (b == 3 || b == 5)) ||
  (a == 3 && (b == 4 || b == 5 || b == 6)) ||
  (a == 5 && b == 6)

/-- A $7$-vertex connected simple graph with diameter $3$ whose $2$-distance graph is connected
and has diameter $5$. Its 12 edges are `(0,1), (0,2), (0,6), (1,2), (1,5), (1,6), (2,3), (2,5),
(3,4), (3,5), (3,6), (5,6)`. -/
def sharpGraphThree : SimpleGraph (Fin 7) where
  Adj u v := sharpThreeRel u v = true
  symm := ⟨by intro u v h; dsimp [sharpThreeRel] at h ⊢; rwa [Nat.min_comm, Nat.max_comm]⟩
  loopless := ⟨by intro u; fin_cases u <;> decide⟩

/-- Definitional expansion of `Papers.arxiv_2501_01575.sharpGraphThree`. -/
theorem sharpGraphThree_def :
    sharpGraphThree =
      { Adj := fun u v ↦ sharpThreeRel u v = true
        symm := ⟨by intro u v h; dsimp [sharpThreeRel] at h ⊢; rwa [Nat.min_comm, Nat.max_comm]⟩
        loopless := ⟨by intro u; fin_cases u <;> decide⟩ } := rfl

instance : DecidableRel sharpGraphThree.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (sharpThreeRel u v = true))

private def sharpThreeDist (u v : Fin 7) : ℕ :=
  match u.val, v.val with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 1 | 0, 3 => 2 | 0, 4 => 3 | 0, 5 => 2 | 0, 6 => 1
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 1 | 1, 3 => 2 | 1, 4 => 3 | 1, 5 => 1 | 1, 6 => 1
  | 2, 0 => 1 | 2, 1 => 1 | 2, 2 => 0 | 2, 3 => 1 | 2, 4 => 2 | 2, 5 => 1 | 2, 6 => 2
  | 3, 0 => 2 | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 0 | 3, 4 => 1 | 3, 5 => 1 | 3, 6 => 1
  | 4, 0 => 3 | 4, 1 => 3 | 4, 2 => 2 | 4, 3 => 1 | 4, 4 => 0 | 4, 5 => 2 | 4, 6 => 2
  | 5, 0 => 2 | 5, 1 => 1 | 5, 2 => 1 | 5, 3 => 1 | 5, 4 => 2 | 5, 5 => 0 | 5, 6 => 1
  | 6, 0 => 1 | 6, 1 => 1 | 6, 2 => 2 | 6, 3 => 1 | 6, 4 => 2 | 6, 5 => 1 | 6, 6 => 0
  | _, _ => 0

private def sharpThreeStep (u v : Fin 7) : Fin 7 :=
  match u.val, v.val with
  | 0, 3 => 2 | 0, 4 => 2 | 0, 5 => 1 | 1, 3 => 2 | 1, 4 => 2
  | 2, 4 => 3 | 2, 6 => 0 | 3, 0 => 2 | 3, 1 => 2
  | 4, 0 => 3 | 4, 1 => 3 | 4, 2 => 3 | 4, 5 => 3 | 4, 6 => 3
  | 5, 0 => 1 | 5, 4 => 3 | 6, 2 => 0 | 6, 4 => 3
  | _, _ => v

private lemma sharpThreeDist_spec :
    (∀ u : Fin 7, sharpThreeDist u u = 0) ∧
    (∀ u v : Fin 7, sharpThreeDist u v ≤ 3) ∧
    (∀ u v : Fin 7, sharpThreeRel u v = true →
      ∀ x : Fin 7, sharpThreeDist x u ≤ sharpThreeDist x v + 1 ∧
        sharpThreeDist x v ≤ sharpThreeDist x u + 1) ∧
    (∀ u v : Fin 7, sharpThreeDist u v = 0 → u = v) ∧
    (∀ u v : Fin 7, 0 < sharpThreeDist u v →
      sharpThreeRel u (sharpThreeStep u v) = true ∧
        sharpThreeDist (sharpThreeStep u v) v + 1 = sharpThreeDist u v) := by
  decide

private lemma edist_sharpGraphThree_le :
    ∀ (d : ℕ) (u v : Fin 7), sharpThreeDist u v = d → sharpGraphThree.edist u v ≤ d
  | 0, u, v, hd => by have huv := sharpThreeDist_spec.2.2.2.1 u v hd; subst huv; simp
  | d + 1, u, v, hd => by
    have ⟨hadj, hdec⟩ := sharpThreeDist_spec.2.2.2.2 u v (by omega)
    have ih := edist_sharpGraphThree_le d (sharpThreeStep u v) v (by omega)
    have hadj' : sharpGraphThree.Adj u (sharpThreeStep u v) := hadj
    calc sharpGraphThree.edist u v
        ≤ sharpGraphThree.edist u (sharpThreeStep u v) +
            sharpGraphThree.edist (sharpThreeStep u v) v := sharpGraphThree.edist_triangle
      _ ≤ 1 + (d : ℕ∞) := by rw [edist_eq_one_iff_adj.mpr hadj']; exact add_le_add_right ih 1
      _ = ((d + 1 : ℕ) : ℕ∞) := by push_cast; ring

private lemma edist_sharpGraphThree (u v : Fin 7) :
    sharpGraphThree.edist u v = (sharpThreeDist u v : ℕ) := by
  refine le_antisymm (edist_sharpGraphThree_le (sharpThreeDist u v) u v rfl) ?_
  have hlb := sub_le_edist_of_potential (G := sharpGraphThree) (sharpThreeDist u)
    (fun {a b} hab ↦ sharpThreeDist_spec.2.2.1 a b hab u) u v
  simpa [sharpThreeDist_spec.1 u] using hlb

/-- The extended diameter of `sharpGraphThree` is `3`. -/
theorem ediam_sharpGraphThree : sharpGraphThree.ediam = 3 := by
  refine le_antisymm ?_ ?_
  · refine ediam_le_of_edist_le fun u v ↦ ?_
    rw [edist_sharpGraphThree, show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl, Nat.cast_le]
    exact sharpThreeDist_spec.2.1 u v
  · calc (3 : ℕ∞) = sharpGraphThree.edist 0 4 := by rw [edist_sharpGraphThree]; rfl
      _ ≤ sharpGraphThree.ediam := edist_le_ediam

/-- The finite diameter of `sharpGraphThree` is `3`. -/
theorem diam_sharpGraphThree : sharpGraphThree.diam = 3 := by
  rw [diam, ediam_sharpGraphThree]; rfl

/-- `sharpGraphThree` is connected. -/
theorem connected_sharpGraphThree : sharpGraphThree.Connected :=
  connected_of_ediam_ne_top (by rw [ediam_sharpGraphThree]; decide)

private def sharpThreeD2Rel (u v : Fin 7) : Bool := sharpThreeDist u v == 2

private lemma sharpThreeD2Rel_iff (u v : Fin 7) :
    sharpThreeD2Rel u v = true ↔ (sharpGraphThree.distGraph 2).Adj u v := by
  rw [distGraph_adj, edist_sharpGraphThree, sharpThreeD2Rel, beq_iff_eq]
  constructor
  · intro h; refine ⟨?_, by simp [h]⟩; rintro rfl; have := sharpThreeDist_spec.1 u; omega
  · intro h; exact Nat.cast_injective (by simpa using h.2)

private def sharpThreeD2Dist (u v : Fin 7) : ℕ :=
  match u.val, v.val with
  | 0, 0 => 0 | 0, 1 => 2 | 0, 2 => 3 | 0, 3 => 1 | 0, 4 => 2 | 0, 5 => 1 | 0, 6 => 3
  | 1, 0 => 2 | 1, 1 => 0 | 1, 2 => 5 | 1, 3 => 1 | 1, 4 => 4 | 1, 5 => 3 | 1, 6 => 5
  | 2, 0 => 3 | 2, 1 => 5 | 2, 2 => 0 | 2, 3 => 4 | 2, 4 => 1 | 2, 5 => 2 | 2, 6 => 1
  | 3, 0 => 1 | 3, 1 => 1 | 3, 2 => 4 | 3, 3 => 0 | 3, 4 => 3 | 3, 5 => 2 | 3, 6 => 4
  | 4, 0 => 2 | 4, 1 => 4 | 4, 2 => 1 | 4, 3 => 3 | 4, 4 => 0 | 4, 5 => 1 | 4, 6 => 1
  | 5, 0 => 1 | 5, 1 => 3 | 5, 2 => 2 | 5, 3 => 2 | 5, 4 => 1 | 5, 5 => 0 | 5, 6 => 2
  | 6, 0 => 3 | 6, 1 => 5 | 6, 2 => 1 | 6, 3 => 4 | 6, 4 => 1 | 6, 5 => 2 | 6, 6 => 0
  | _, _ => 0

private def sharpThreeD2Step (u v : Fin 7) : Fin 7 :=
  match u.val, v.val with
  | 0, 1 => 3 | 0, 2 => 5 | 0, 4 => 5 | 0, 6 => 5
  | 1, 0 => 3 | 1, 2 => 3 | 1, 4 => 3 | 1, 5 => 3 | 1, 6 => 3
  | 2, 0 => 4 | 2, 1 => 4 | 2, 3 => 4 | 2, 5 => 4
  | 3, 2 => 0 | 3, 4 => 0 | 3, 5 => 0 | 3, 6 => 0
  | 4, 0 => 5 | 4, 1 => 5 | 4, 3 => 5
  | 5, 1 => 0 | 5, 2 => 4 | 5, 3 => 0 | 5, 6 => 4
  | 6, 0 => 4 | 6, 1 => 4 | 6, 3 => 4 | 6, 5 => 4
  | _, _ => v

private lemma sharpThreeD2Dist_spec :
    (∀ u : Fin 7, sharpThreeD2Dist u u = 0) ∧
    (∀ u v : Fin 7, sharpThreeD2Dist u v ≤ 5) ∧
    (∀ u v : Fin 7, sharpThreeD2Rel u v = true →
      ∀ x : Fin 7, sharpThreeD2Dist x u ≤ sharpThreeD2Dist x v + 1 ∧
        sharpThreeD2Dist x v ≤ sharpThreeD2Dist x u + 1) ∧
    (∀ u v : Fin 7, sharpThreeD2Dist u v = 0 → u = v) ∧
    (∀ u v : Fin 7, 0 < sharpThreeD2Dist u v →
      sharpThreeD2Rel u (sharpThreeD2Step u v) = true ∧
        sharpThreeD2Dist (sharpThreeD2Step u v) v + 1 = sharpThreeD2Dist u v) := by
  decide

private lemma edist_distGraph_two_sharpGraphThree_le :
    ∀ (d : ℕ) (u v : Fin 7), sharpThreeD2Dist u v = d →
      (sharpGraphThree.distGraph 2).edist u v ≤ d
  | 0, u, v, hd => by have huv := sharpThreeD2Dist_spec.2.2.2.1 u v hd; subst huv; simp
  | d + 1, u, v, hd => by
    have ⟨hadj, hdec⟩ := sharpThreeD2Dist_spec.2.2.2.2 u v (by omega)
    have ih := edist_distGraph_two_sharpGraphThree_le d (sharpThreeD2Step u v) v (by omega)
    calc (sharpGraphThree.distGraph 2).edist u v
        ≤ (sharpGraphThree.distGraph 2).edist u (sharpThreeD2Step u v) +
            (sharpGraphThree.distGraph 2).edist (sharpThreeD2Step u v) v :=
          (sharpGraphThree.distGraph 2).edist_triangle
      _ ≤ 1 + (d : ℕ∞) := by
          rw [edist_eq_one_iff_adj.mpr ((sharpThreeD2Rel_iff _ _).mp hadj)]
          exact add_le_add_right ih 1
      _ = ((d + 1 : ℕ) : ℕ∞) := by push_cast; ring

private lemma edist_distGraph_two_sharpGraphThree (u v : Fin 7) :
    (sharpGraphThree.distGraph 2).edist u v = (sharpThreeD2Dist u v : ℕ) := by
  refine le_antisymm (edist_distGraph_two_sharpGraphThree_le (sharpThreeD2Dist u v) u v rfl) ?_
  have hlb := sub_le_edist_of_potential (G := sharpGraphThree.distGraph 2) (sharpThreeD2Dist u)
    (fun {a b} hab ↦ sharpThreeD2Dist_spec.2.2.1 a b ((sharpThreeD2Rel_iff a b).mpr hab) u) u v
  simpa [sharpThreeD2Dist_spec.1 u] using hlb

/-- The extended diameter of `sharpGraphThree.distGraph 2` is `5`. -/
theorem ediam_distGraph_two_sharpGraphThree :
    (sharpGraphThree.distGraph 2).ediam = 5 := by
  refine le_antisymm ?_ ?_
  · refine ediam_le_of_edist_le fun u v ↦ ?_
    rw [edist_distGraph_two_sharpGraphThree, show (5 : ℕ∞) = ((5 : ℕ) : ℕ∞) from rfl, Nat.cast_le]
    exact sharpThreeD2Dist_spec.2.1 u v
  · calc (5 : ℕ∞) = (sharpGraphThree.distGraph 2).edist 1 2 := by
          rw [edist_distGraph_two_sharpGraphThree]; rfl
      _ ≤ (sharpGraphThree.distGraph 2).ediam := edist_le_ediam

/-- The finite diameter of `sharpGraphThree.distGraph 2` is `5`. -/
theorem diam_distGraph_two_sharpGraphThree :
    (sharpGraphThree.distGraph 2).diam = 5 := by
  rw [diam, ediam_distGraph_two_sharpGraphThree]; rfl

/-- `sharpGraphThree.distGraph 2` is connected. -/
theorem connected_distGraph_two_sharpGraphThree :
    (sharpGraphThree.distGraph 2).Connected :=
  connected_of_ediam_ne_top (by rw [ediam_distGraph_two_sharpGraphThree]; decide)

/-- Sharpness of the upper bound `ediam (G.distGraph 2) ≤ k + 2` for `k = 3` and every even
`k > 3`: there exists a finite connected graph `G` on `Fin n` with `G.ediam = k` whose
$2$-distance graph is connected and satisfies `(G.distGraph 2).ediam = k + 2`. -/
theorem exists_sharp_distGraph_two_ediam {k : ℕ} (hk : k = 3 ∨ (3 < k ∧ Even k)) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.Connected ∧ G.ediam = k ∧ (G.distGraph 2).Connected ∧
        (G.distGraph 2).ediam = (k + 2 : ℕ) := by
  rcases hk with rfl | ⟨hgt, ⟨m, rfl⟩⟩
  · exact ⟨7, sharpGraphThree, connected_sharpGraphThree, ediam_sharpGraphThree,
      connected_distGraph_two_sharpGraphThree, ediam_distGraph_two_sharpGraphThree⟩
  · have hm : 2 ≤ m := by omega
    have h2m : m + m = 2 * m := by omega
    let e : Option (Fin (4 * m)) ≃ Fin (4 * m + 1) := finSuccEquiv (4 * m) |>.symm
    let G : SimpleGraph (Fin (4 * m + 1)) := (cycleWithTriangle m).map e.toEmbedding
    have hiso : cycleWithTriangle m ≃g G := Iso.map e (cycleWithTriangle m)
    refine ⟨4 * m + 1, G, ?_, ?_, ?_, ?_⟩
    · exact hiso.connected_iff.mp (connected_cycleWithTriangle hm)
    · rw [← hiso.ediam_eq, ediam_cycleWithTriangle hm, h2m]
    · exact (hiso.distGraph 2).connected_iff.mp (connected_distGraph_two_cycleWithTriangle hm)
    · rw [← (hiso.distGraph 2).ediam_eq, ediam_distGraph_two_cycleWithTriangle hm, h2m]

/-- Finite-diameter version of `exists_sharp_distGraph_two_ediam`: for `k = 3` or even `k > 3`,
there exists a finite connected graph `G` on `Fin n` with `G.diam = k` and connected $2$-distance
graph satisfying `(G.distGraph 2).diam = k + 2`. -/
theorem exists_sharp_distGraph_two_diam {k : ℕ} (hk : k = 3 ∨ (3 < k ∧ Even k)) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.Connected ∧ G.diam = k ∧ (G.distGraph 2).Connected ∧
        (G.distGraph 2).diam = k + 2 := by
  obtain ⟨n, G, hconn, hediam, hconn2, hediam2⟩ := exists_sharp_distGraph_two_ediam hk
  exact ⟨n, G, hconn, by rw [diam, hediam, ENat.toNat_natCast], hconn2,
    by rw [diam, hediam2, ENat.toNat_natCast]⟩

end SharpGraphThree

/-! ### 3. Complement of a path $P_n$ (Section 4, $n \ge 5$ and $n = 4$ counterexample) -/

section ComplPathGraph

private lemma exists_commonNeighbor_compl_pathGraph {n : ℕ} (hn : 5 ≤ n) {u v : Fin n}
    (hadj : (pathGraph n).Adj u v) :
    ((pathGraph n)ᶜ.commonNeighbors u v).Nonempty := by
  rw [pathGraph_adj] at hadj
  have hex : ∃ w : ℕ, w < n ∧ w ≠ u.val ∧ w ≠ v.val ∧
      ¬ (w + 1 = u.val ∨ u.val + 1 = w) ∧ ¬ (w + 1 = v.val ∨ v.val + 1 = w) := by
    by_cases h0 : u.val + 2 < n ∧ v.val + 2 < n
    · exact ⟨n - 1, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨0, by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨w, hwn, hwu, hwv, hnu, hnv⟩ := hex
  refine ⟨⟨w, hwn⟩, ?_⟩
  rw [mem_commonNeighbors, compl_adj, compl_adj]
  refine ⟨⟨fun h ↦ hwu (congrArg Fin.val h).symm, ?_⟩,
    ⟨fun h ↦ hwv (congrArg Fin.val h).symm, ?_⟩⟩
  · rw [pathGraph_adj]; dsimp only; omega
  · rw [pathGraph_adj]; dsimp only; omega

/-- For `5 ≤ n`, the complement `(pathGraph n)ᶜ` has extended diameter `2`. -/
theorem ediam_compl_pathGraph {n : ℕ} (hn : 5 ≤ n) : (pathGraph n)ᶜ.ediam = 2 := by
  refine le_antisymm ?_ ?_
  · refine ediam_le_of_edist_le fun u v ↦ ?_
    rcases eq_or_ne u v with rfl | hne
    · simp
    · by_cases hadj : (pathGraph n).Adj u v
      · have hed2 : (pathGraph n)ᶜ.edist u v = 2 :=
          edist_eq_two_iff.mpr
            ⟨hne, fun h ↦ h.2 hadj, exists_commonNeighbor_compl_pathGraph hn hadj⟩
        rw [hed2]
      · have hcadj : (pathGraph n)ᶜ.Adj u v := by rw [compl_adj]; exact ⟨hne, hadj⟩
        rw [edist_eq_one_iff_adj.mpr hcadj]
        exact one_le_two
  · have hadj : (pathGraph n).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
      rw [pathGraph_adj]; left; rfl
    have hed2 : (pathGraph n)ᶜ.edist ⟨0, by omega⟩ ⟨1, by omega⟩ = 2 :=
      edist_eq_two_iff.mpr
        ⟨by simp, fun h ↦ h.2 hadj, exists_commonNeighbor_compl_pathGraph hn hadj⟩
    exact hed2 ▸ edist_le_ediam

/-- For `5 ≤ n`, the $2$-distance graph of `(pathGraph n)ᶜ` is `pathGraph n`. -/
theorem distGraph_two_compl_pathGraph {n : ℕ} (hn : 5 ≤ n) :
    (pathGraph n)ᶜ.distGraph 2 = pathGraph n := by
  ext u v
  rw [distGraph_adj, Nat.cast_ofNat, edist_eq_two_iff]
  constructor
  · rintro ⟨hne, -, hnadj, -⟩
    by_contra hnot
    exact hnadj (by rw [compl_adj]; exact ⟨hne, hnot⟩)
  · intro hadj
    exact ⟨hadj.ne, hadj.ne, fun h ↦ h.2 hadj, exists_commonNeighbor_compl_pathGraph hn hadj⟩

/-- For `5 ≤ n`, the extended diameter of `((pathGraph n)ᶜ.distGraph 2)` is `n - 1`. -/
theorem ediam_distGraph_two_compl_pathGraph {n : ℕ} (hn : 5 ≤ n) :
    ((pathGraph n)ᶜ.distGraph 2).ediam = (n - 1 : ℕ) := by
  rw [distGraph_two_compl_pathGraph hn, ediam_pathGraph]

/-- For `5 ≤ n`, the finite diameter of `((pathGraph n)ᶜ.distGraph 2)` is `n - 1`. -/
theorem diam_distGraph_two_compl_pathGraph {n : ℕ} (hn : 5 ≤ n) :
    ((pathGraph n)ᶜ.distGraph 2).diam = n - 1 := by
  rw [distGraph_two_compl_pathGraph hn, diam_pathGraph]

private def complPathFourIso : (pathGraph 4)ᶜ ≃g pathGraph 4 where
  toFun
    | ⟨0, _⟩ => ⟨1, by decide⟩
    | ⟨1, _⟩ => ⟨3, by decide⟩
    | ⟨2, _⟩ => ⟨0, by decide⟩
    | ⟨3, _⟩ => ⟨2, by decide⟩
  invFun
    | ⟨0, _⟩ => ⟨2, by decide⟩
    | ⟨1, _⟩ => ⟨0, by decide⟩
    | ⟨2, _⟩ => ⟨3, by decide⟩
    | ⟨3, _⟩ => ⟨1, by decide⟩
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl
  map_rel_iff' {u v} := by fin_cases u <;> fin_cases v <;> simp [compl_adj, pathGraph_adj]

/-- At `n = 4`, `(pathGraph 4)ᶜ` is isomorphic to `pathGraph 4` and has extended diameter `3`,
refuting the claim `diam ((pathGraph n)ᶜ) = 2` at `n = 4`. -/
theorem ediam_compl_pathGraph_four : (pathGraph 4)ᶜ.ediam = 3 := by
  rw [complPathFourIso.ediam_eq, ediam_pathGraph]; rfl

/-- At `n = 4`, the $2$-distance graph `((pathGraph 4)ᶜ.distGraph 2)` is disconnected. -/
theorem not_connected_distGraph_two_compl_pathGraph_four :
    ¬ ((pathGraph 4)ᶜ.distGraph 2).Connected := by
  intro hconn
  have hpath : ((pathGraph 4).distGraph 2).Connected :=
    (complPathFourIso.distGraph 2).connected_iff.mp hconn
  obtain ⟨w⟩ := hpath ⟨0, by decide⟩ ⟨1, by decide⟩
  have hpar : ∀ {u v : Fin 4}, ((pathGraph 4).distGraph 2).Walk u v →
      u.val % 2 = v.val % 2 := by
    intro u v p
    induction p with
    | nil => rfl
    | @cons a b c hab _ ih =>
      rw [distGraph_adj, edist_pathGraph, Nat.cast_ofNat] at hab
      have h2 : ((a.val : ℤ) - (b.val : ℤ)).natAbs = 2 := Nat.cast_injective hab.2
      omega
  have h01 := hpar w
  dsimp only at h01
  omega

/-- At `n = 4`, the extended diameter of `((pathGraph 4)ᶜ.distGraph 2)` is `⊤`. -/
theorem ediam_distGraph_two_compl_pathGraph_four :
    ((pathGraph 4)ᶜ.distGraph 2).ediam = ⊤ :=
  ediam_eq_top_of_not_connected not_connected_distGraph_two_compl_pathGraph_four

end ComplPathGraph

/-! ### 4. Introductory even and odd cycle examples (Section 1, `fig:evenDisc`) -/

section CycleExamples

/-- For `2 ≤ m`, the $2$-distance graph of the even cycle `cycleGraph (2 * m)` is disconnected
(every edge in `(cycleGraph (2 * m)).distGraph 2` preserves parity). -/
theorem not_connected_distGraph_two_cycleGraph_even {m : ℕ} (hm : 2 ≤ m) :
    ¬ ((cycleGraph (2 * m)).distGraph 2).Connected := by
  intro hconn
  obtain ⟨w⟩ := hconn ⟨0, by omega⟩ ⟨1, by omega⟩
  have hpar : ∀ {u v : Fin (2 * m)}, ((cycleGraph (2 * m)).distGraph 2).Walk u v →
      u.val % 2 = v.val % 2 := by
    intro u v p
    induction p with
    | nil => rfl
    | @cons a b c hab _ ih =>
      rw [distGraph_two_cycleGraph_adj_iff (by omega)] at hab
      dsimp [circDist] at hab
      split_ifs at hab <;> omega
  have h01 := hpar w
  dsimp only at h01
  omega

/-- For `2 ≤ m`, the odd cycle `cycleGraph (2 * m + 1)` is isomorphic to its own $2$-distance
graph via multiplication by `2` modulo `2 * m + 1`. -/
theorem nonempty_iso_distGraph_two_cycleGraph_odd {m : ℕ} (hm : 2 ≤ m) :
    Nonempty (cycleGraph (2 * m + 1) ≃g (cycleGraph (2 * m + 1)).distGraph 2) := by
  let f : Fin (2 * m + 1) → Fin (2 * m + 1) :=
    fun i ↦ ⟨(2 * i.val) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩
  let g : Fin (2 * m + 1) → Fin (2 * m + 1) :=
    fun j ↦ ⟨((m + 1) * j.val) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩
  have hgf : ∀ i : Fin (2 * m + 1), g (f i) = i := by
    intro i; ext; dsimp [f, g]
    have hmul : (m + 1) * ((2 * i.val) % (2 * m + 1)) % (2 * m + 1) =
        ((m + 1) * (2 * i.val)) % (2 * m + 1) := Nat.mul_mod_mod _ _ _
    rw [hmul, show (m + 1) * (2 * i.val) = i.val + (2 * m + 1) * i.val by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
  have hfg : ∀ j : Fin (2 * m + 1), f (g j) = j := by
    intro j; ext; dsimp [f, g]
    have hmul : 2 * (((m + 1) * j.val) % (2 * m + 1)) % (2 * m + 1) =
        (2 * ((m + 1) * j.val)) % (2 * m + 1) := Nat.mul_mod_mod _ _ _
    rw [hmul, show 2 * ((m + 1) * j.val) = j.val + (2 * m + 1) * j.val by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
  refine ⟨{
    toFun := f
    invFun := g
    left_inv := hgf
    right_inv := hfg
    map_rel_iff' := by
      intro a b
      rw [Equiv.coe_fn_mk, distGraph_two_cycleGraph_adj_iff (by omega),
        ← circDist_eq_one_iff (by omega), circDist_eq_two_iff_val (by omega)]
      dsimp [circDist]
      have hfa : (f a).val = if 2 * a.val < 2 * m + 1 then 2 * a.val
          else 2 * a.val - (2 * m + 1) := by
        dsimp [f]
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have hfb : (f b).val = if 2 * b.val < 2 * m + 1 then 2 * b.val
          else 2 * b.val - (2 * m + 1) := by
        dsimp [f]
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hfa, hfb]
      split_ifs <;> omega
  }⟩

end CycleExamples

end Papers.arxiv_2501_01575
