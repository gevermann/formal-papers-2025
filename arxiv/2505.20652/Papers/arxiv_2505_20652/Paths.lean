module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengya He, Yaping Mao, "On the set-coloring
   Ramsey numbers of graphs", arXiv:2505.20652 (v1), https://arxiv.org/abs/2505.20652v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Papers.arxiv_2505_20652.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Set-Coloring Ramsey Numbers for Paths and Turán Extremal Upper Bound

This module formalizes under standard Lean axioms the `(3, 2)`-coloring path theorems and the
Turán extremal upper bound from Section 2.1 of Mengya He and Yaping Mao, *On the set-coloring
Ramsey numbers of graphs* (`arXiv:2505.20652v1`):

1. **Three-color $(3, 2)$-set-coloring Ramsey numbers for triangles and paths**: the target family
   `trianglePathTargets` for $(K_3, P_n, P_n)$, the path-splicing color-forcing lemma
   `mem_two_color_last_of_path_and_no_triangle`, and the exact identities
   $\mathrm{R}_{3,2}(P_3, P_n, P_n) = \mathrm{R}_{3,2}(K_3, P_n, P_n) = n$ for all $n \ge 2$.
2. **Turán extremal upper bound for set-coloring Ramsey numbers**: double-counting monochromatic
   edges against `SimpleGraph.extremalNumber` to deduce $\mathrm{R}_{r,s}(G_1, \ldots, G_r) \le N$
   whenever $\sum_{i=1}^r \mathrm{ex}(N, G_i) / \binom{N}{2} < s$.

## Main declarations

- `Papers.arxiv_2505_20652.trianglePathTargets`: $(K_3, P_n, P_n)$ target graph family.
- `Papers.arxiv_2505_20652.mem_two_color_last_of_path_and_no_triangle`: path-splicing lemma
  forcing the third color on incident edges from an external vertex.
- `Papers.arxiv_2505_20652.setRamseyNumber_triangle_path_path`,
  `Papers.arxiv_2505_20652.setRamseyNumber_path_three_path_path`,
  `Papers.arxiv_2505_20652.setRamseyNumber_path_three_eq_triangle`:
  $\mathrm{R}_{3,2}(P_3, P_n, P_n) = \mathrm{R}_{3,2}(K_3, P_n, P_n) = n$ for $n \ge 2$.
- `Papers.arxiv_2505_20652.setRamseyNumber_le_of_sum_extremalNumber_lt`,
  `Papers.arxiv_2505_20652.setRamseyNumber_le_of_sum_extremalNumber_div_lt`: Turán extremal
  upper bound for $\mathrm{R}_{r,s}(G_1, \ldots, G_r)$.

## Source correspondence

Source file: `main.tex` (`arXiv:2505.20652v1`):

- Section 2.1, `\label{them:A-P2-Pn}` (lines 187–242) and `\label{claim 1}` (lines 207–212):
  `trianglePathTargets`, `trianglePathTargets_zero`, `trianglePathTargets_one`,
  `trianglePathTargets_two`, `mem_two_color_last_of_path_and_no_triangle`,
  `setRamseyNumber_triangle_path_path`, `setRamseyNumber_path_three_path_path`,
  `setRamseyNumber_path_three_eq_triangle`.
- Section 2.1, `\label{EX}` (lines 251–261): `setRamseyNumber_le_of_sum_extremalNumber_lt`,
  `setRamseyNumber_le_of_sum_extremalNumber_div_lt`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators SimpleGraph

namespace Papers.arxiv_2505_20652

/-! ### 1. Exact `(3, 2)`-Set-Coloring Ramsey Numbers for `(K_3, P_n, P_n)` and `(P_3, P_n, P_n)` -/

/-- The three-color target family `(K_3, P_n, P_n)` on vertex types `![Fin 3, Fin n, Fin n]`. -/
def trianglePathTargets (n : ℕ) : ∀ i : Fin 3, SimpleGraph (![Fin 3, Fin n, Fin n] i)
  | 0 => ⊤
  | 1 => SimpleGraph.pathGraph n
  | 2 => SimpleGraph.pathGraph n

private instance instFiniteTrianglePathTargets (n : ℕ) (i : Fin 3) :
    Finite (![Fin 3, Fin n, Fin n] i) := by
  fin_cases i <;> dsimp <;> infer_instance

/-- Evaluation of `trianglePathTargets n` at color `0`, yielding `K_3`. -/
@[simp, grind =]
theorem trianglePathTargets_zero (n : ℕ) : trianglePathTargets n 0 = ⊤ := rfl

/-- Evaluation of `trianglePathTargets n` at color `1`, yielding `SimpleGraph.pathGraph n`. -/
@[simp, grind =]
theorem trianglePathTargets_one (n : ℕ) :
    trianglePathTargets n 1 = SimpleGraph.pathGraph n := rfl

/-- Evaluation of `trianglePathTargets n` at color `2`, yielding `SimpleGraph.pathGraph n`. -/
@[simp, grind =]
theorem trianglePathTargets_two (n : ℕ) :
    trianglePathTargets n 2 = SimpleGraph.pathGraph n := rfl

private lemma pathGraph_isContained_of_fin_adj {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (f : Fin m → V) (hinj : Function.Injective f)
    (hadj : ∀ k : ℕ, (hk : k + 1 < m) → G.Adj (f ⟨k, by omega⟩) (f ⟨k + 1, hk⟩)) :
    SimpleGraph.pathGraph m ⊑ G := by
  refine ⟨⟨⟨f, fun {a b} hab ↦ ?_⟩, hinj⟩⟩
  rcases SimpleGraph.pathGraph_adj.mp hab with h1 | h2
  · have hb : b = ⟨a.val + 1, by omega⟩ := Fin.ext h1.symm
    rw [hb]; exact hadj a.val (by omega)
  · have ha : a = ⟨b.val + 1, by omega⟩ := Fin.ext h2.symm
    rw [ha]; exact (hadj b.val (by omega)).symm

private lemma pathGraph_succ_prepend {V : Type*} {G : SimpleGraph V} {m M : ℕ}
    (hm : 1 ≤ m) (hM : m + 1 = M) (f : Fin m → V) (w : V) (hfinj : Function.Injective f)
    (hfw : ∀ x, f x ≠ w)
    (hfadj : ∀ k : ℕ, (hk : k + 1 < m) → G.Adj (f ⟨k, by omega⟩) (f ⟨k + 1, hk⟩))
    (hw0 : G.Adj (f ⟨0, hm⟩) w) :
    SimpleGraph.pathGraph M ⊑ G := by
  subst hM
  refine pathGraph_isContained_of_fin_adj
    (fun x : Fin (m + 1) ↦ if hx : x.val = 0 then w else f ⟨x.val - 1, by omega⟩)
    (fun x y hxy ↦ by
      dsimp only at hxy
      split_ifs at hxy <;> first
        | exact Fin.ext (by omega)
        | exact absurd hxy (hfw _).symm
        | exact absurd hxy (hfw _)
        | (have heq := congrArg Fin.val (hfinj hxy); dsimp at heq; exact Fin.ext (by omega)))
    (fun k hk ↦ by
      dsimp only
      rcases eq_or_ne k 0 with rfl | hk0
      · simp only [↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]; exact hw0.symm
      · simp only [hk0, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
        have e1 : (⟨k + 1 - 1, by omega⟩ : Fin m) = ⟨k - 1 + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [e1]; exact hfadj (k - 1) (by omega))

private lemma eq_pair_of_card_two_fin3 {S : Finset (Fin 3)} (hcard : S.card = 2)
    {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hc : c ∉ S) :
    S = {a, b} := by
  have hsub : S ⊆ {a, b} := by
    intro x hx
    fin_cases x <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
  exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hab, hcard])

private lemma not_free_top_three_of_adj {V : Type*} {G : SimpleGraph V} {x y z : V}
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : G.Adj x z) :
    ¬ (⊤ : SimpleGraph (Fin 3)).Free G := fun hfree ↦
  hfree ⟨⟨⟨![x, y, z], fun {a b} hab ↦ by
      fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;>
        simp_all [hxy.symm, hyz.symm, hxz.symm]⟩,
    fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;>
        simp_all⟩⟩

private lemma mem_two_of_no_zero_one_case {n : ℕ} (hn : 3 ≤ n)
    (χ : SetEdgeColoring (⊤ : SimpleGraph (Fin n)) 3 2)
    (hK3 : (⊤ : SimpleGraph (Fin 3)).Free (colorGraph χ 0))
    (hPn : (SimpleGraph.pathGraph n).Free (colorGraph χ 1))
    (v : Fin (n - 1) ↪ Fin n)
    (hv : ∀ k : Fin (n - 2),
      (colorGraph χ 1).Adj (v ⟨k.val, by omega⟩) (v ⟨k.val + 1, by omega⟩))
    {w : Fin n} (hw : w ∉ Set.range v) {i j : Fin (n - 1)} (hij : i < j)
    (hcol : (χ.get (v i) (v j) (v.injective.ne hij.ne)).1 = {0, 1})
    (hni : (2 : Fin 3) ∉ (χ.get (v i) w (fun h ↦ hw ⟨i, h⟩)).1) :
    False := by
  have hvi_col : (χ.get (v i) w (fun h ↦ hw ⟨i, h⟩)).1 = {0, 1} :=
    eq_pair_of_card_two_fin3 (χ.get (v i) w (fun h ↦ hw ⟨i, h⟩)).2
      (by decide) (by decide) (by decide) hni
  have h0_vi_w : (colorGraph χ 0).Adj (v i) w :=
    (colorGraph_adj χ 0 (v i) w).mpr ⟨fun h ↦ hw ⟨i, h⟩, by simp [hvi_col]⟩
  have h1_vi_w : (colorGraph χ 1).Adj (v i) w :=
    (colorGraph_adj χ 1 (v i) w).mpr ⟨fun h ↦ hw ⟨i, h⟩, by simp [hvi_col]⟩
  have h0_vivj : (colorGraph χ 0).Adj (v i) (v j) :=
    (colorGraph_adj χ 0 (v i) (v j)).mpr ⟨v.injective.ne hij.ne, by simp [hcol]⟩
  have hn0_vjw : (0 : Fin 3) ∉ (χ.get (v j) w (fun h ↦ hw ⟨j, h⟩)).1 := fun h0 ↦
    not_free_top_three_of_adj h0_vivj
      ((colorGraph_adj χ 0 (v j) w).mpr ⟨fun h ↦ hw ⟨j, h⟩, h0⟩) h0_vi_w hK3
  have hvj_col : (χ.get (v j) w (fun h ↦ hw ⟨j, h⟩)).1 = {1, 2} :=
    eq_pair_of_card_two_fin3 (χ.get (v j) w (fun h ↦ hw ⟨j, h⟩)).2
      (by decide) (by decide) (by decide) hn0_vjw
  have h1_vj_w : (colorGraph χ 1).Adj (v j) w :=
    (colorGraph_adj χ 1 (v j) w).mpr ⟨fun h ↦ hw ⟨j, h⟩, by simp [hvj_col]⟩
  have hv_step : ∀ a b : ℕ, (ha : a < n - 1) → (hb : b < n - 1) → a + 1 = b →
      (colorGraph χ 1).Adj (v ⟨a, ha⟩) (v ⟨b, hb⟩) := fun a b ha hb hab ↦ by
    subst hab; exact hv ⟨a, by omega⟩
  have hv_ne_w : ∀ a : Fin (n - 1), v a ≠ w := fun a h ↦ hw ⟨a, h⟩
  have hn1_v0w : ¬ (colorGraph χ 1).Adj (v ⟨0, by omega⟩) w := fun hadj ↦
    hPn (pathGraph_succ_prepend (by omega) (by omega) v w v.injective hv_ne_w
      (fun k hk ↦ hv ⟨k, by omega⟩) hadj)
  have hn1_vnw : ¬ (colorGraph χ 1).Adj (v ⟨n - 2, by omega⟩) w := fun hadj ↦ by
    let vrev : Fin (n - 1) → Fin n := fun x ↦ v ⟨n - 2 - x.val, by omega⟩
    have hvrevinj : Function.Injective vrev := fun a b hab ↦ by
      have heq := congrArg Fin.val (v.injective hab); dsimp at heq
      have ha_lt := a.isLt; have hb_lt := b.isLt; exact Fin.ext (by omega)
    exact hPn (pathGraph_succ_prepend (by omega) (by omega) vrev w hvrevinj (fun _ ↦ hv_ne_w _)
      (fun k hk ↦ by
        dsimp only [vrev]
        exact (hv_step (n - 2 - (k + 1)) (n - 2 - k) (by omega) (by omega) (by omega)).symm)
      (by simpa [vrev] using hadj))
  have hi0 : i.val ≠ 0 := fun h0 ↦
    hn1_v0w ((show i = ⟨0, by omega⟩ from Fin.ext h0) ▸ h1_vi_w)
  by_cases hsucc : j.val = i.val + 1
  · exact hPn (pathGraph_isContained_of_fin_adj
      (fun x : Fin n ↦ if hx : x.val ≤ i.val then v ⟨x.val, by omega⟩
        else if x.val = i.val + 1 then w else v ⟨x.val - 1, by omega⟩)
      (fun x y hxy ↦ by
        dsimp only at hxy
        split_ifs at hxy <;> first
          | exact absurd hxy (hv_ne_w _)
          | exact absurd hxy.symm (hv_ne_w _)
          | exact Fin.ext (by omega)
          | (have heq := congrArg Fin.val (v.injective hxy); dsimp at heq;
              exact Fin.ext (by omega)))
      (fun k hk ↦ by
        dsimp only
        split_ifs <;> try omega
        · exact hv_step _ _ _ _ rfl
        · have hvi_eq : (⟨k, by omega⟩ : Fin (n - 1)) = i := Fin.ext (by dsimp; omega)
          rw [hvi_eq]; exact h1_vi_w
        · have hvj_eq : (⟨k + 1 - 1, by omega⟩ : Fin (n - 1)) = j := Fin.ext (by dsimp; omega)
          rw [hvj_eq]; exact h1_vj_w.symm
        · exact hv_step _ _ _ _ (by omega)))
  · have h0_v0w : (colorGraph χ 0).Adj (v ⟨0, by omega⟩) w := by
      have hn1 : (1 : Fin 3) ∉ (χ.get (v ⟨0, by omega⟩) w (hv_ne_w _)).1 := fun h1 ↦
        hn1_v0w ((colorGraph_adj χ 1 _ w).mpr ⟨hv_ne_w _, h1⟩)
      have hc := eq_pair_of_card_two_fin3 (χ.get (v ⟨0, by omega⟩) w (hv_ne_w _)).2
        (a := 0) (b := 2) (c := 1) (by decide) (by decide) (by decide) hn1
      exact (colorGraph_adj χ 0 _ w).mpr ⟨hv_ne_w _, by simp [hc]⟩
    have h0_vnw : (colorGraph χ 0).Adj (v ⟨n - 2, by omega⟩) w := by
      have hn1 : (1 : Fin 3) ∉ (χ.get (v ⟨n - 2, by omega⟩) w (hv_ne_w _)).1 := fun h1 ↦
        hn1_vnw ((colorGraph_adj χ 1 _ w).mpr ⟨hv_ne_w _, h1⟩)
      have hc := eq_pair_of_card_two_fin3 (χ.get (v ⟨n - 2, by omega⟩) w (hv_ne_w _)).2
        (a := 0) (b := 2) (c := 1) (by decide) (by decide) (by decide) hn1
      exact (colorGraph_adj χ 0 _ w).mpr ⟨hv_ne_w _, by simp [hc]⟩
    have h1_vn_v0 : (colorGraph χ 1).Adj (v ⟨n - 2, by omega⟩) (v ⟨0, by omega⟩) := by
      have hne : v ⟨n - 2, by omega⟩ ≠ v ⟨0, by omega⟩ :=
        v.injective.ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      have hn0 : (0 : Fin 3) ∉ (χ.get (v ⟨n - 2, by omega⟩) (v ⟨0, by omega⟩) hne).1 := fun h0 ↦
        not_free_top_three_of_adj ((colorGraph_adj χ 0 _ _).mpr ⟨hne, h0⟩) h0_v0w h0_vnw hK3
      have hc := eq_pair_of_card_two_fin3 (χ.get (v ⟨n - 2, by omega⟩) (v ⟨0, by omega⟩) hne).2
        (a := 1) (b := 2) (c := 0) (by decide) (by decide) (by decide) hn0
      exact (colorGraph_adj χ 1 _ _).mpr ⟨hne, by simp [hc]⟩
    have hij_gt : i.val + 1 < j.val := by have := hij; omega
    exact hPn (pathGraph_isContained_of_fin_adj
      (fun x : Fin n ↦
        if hx1 : x.val < j.val - i.val then v ⟨j.val - 1 - x.val, by omega⟩
        else if x.val = j.val - i.val then w
        else if hx3 : x.val ≤ n - 1 - i.val then v ⟨x.val + i.val - 1, by omega⟩
        else v ⟨x.val - (n - i.val), by omega⟩)
      (fun x y hxy ↦ by
        dsimp only at hxy
        split_ifs at hxy <;> first
          | exact absurd hxy (hv_ne_w _)
          | exact absurd hxy.symm (hv_ne_w _)
          | exact Fin.ext (by omega)
          | (have heq := congrArg Fin.val (v.injective hxy); dsimp at heq;
              exact Fin.ext (by omega)))
      (fun k hk ↦ by
        dsimp only
        have hjlt := j.isLt
        split_ifs <;> try omega
        · exact (hv_step _ _ _ _ (by omega)).symm
        · have hvi_eq : (⟨j.val - 1 - k, by omega⟩ : Fin (n - 1)) = i :=
            Fin.ext (by dsimp; omega)
          rw [hvi_eq]; exact h1_vi_w
        · have hvj_eq : (⟨k + 1 + i.val - 1, by omega⟩ : Fin (n - 1)) = j :=
            Fin.ext (by dsimp; omega)
          rw [hvj_eq]; exact h1_vj_w.symm
        · exact hv_step _ _ _ _ (by omega)
        · have e1 : (⟨k + i.val - 1, by omega⟩ : Fin (n - 1)) = ⟨n - 2, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have e2 : (⟨k + 1 - (n - i.val), by omega⟩ : Fin (n - 1)) = ⟨0, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [e1, e2]; exact h1_vn_v0
        · exact hv_step _ _ _ _ (by omega)))

/-- If an `(n - 1)`-vertex path in `colorGraph χ 1` avoids `w : Fin n` under a `(3, 2)`-coloring
`χ` of `K_n` (`3 ≤ n`) with `colorGraph χ 0` triangle-free and `colorGraph χ 1` `P_n`-free, then
for any chord `(v i, v j)` (`i < j`) labeled `{0, 1}`, both edges `(v i, w)` and `(v j, w)` contain
color element `2`. -/
theorem mem_two_color_last_of_path_and_no_triangle {n : ℕ} (hn : 3 ≤ n)
    (χ : SetEdgeColoring (⊤ : SimpleGraph (Fin n)) 3 2)
    (hK3 : (⊤ : SimpleGraph (Fin 3)).Free (colorGraph χ 0))
    (hPn : (SimpleGraph.pathGraph n).Free (colorGraph χ 1))
    (v : Fin (n - 1) ↪ Fin n)
    (hv : ∀ k : Fin (n - 2),
      (colorGraph χ 1).Adj (v ⟨k.val, by omega⟩) (v ⟨k.val + 1, by omega⟩))
    {w : Fin n} (hw : w ∉ Set.range v) {i j : Fin (n - 1)} (hij : i < j)
    (hcol : (χ.get (v i) (v j) (v.injective.ne hij.ne)).1 = {0, 1}) :
    (2 : Fin 3) ∈ (χ.get (v i) w (fun h ↦ hw ⟨i, h⟩)).1 ∧
      (2 : Fin 3) ∈ (χ.get (v j) w (fun h ↦ hw ⟨j, h⟩)).1 := by
  refine ⟨by_contra fun hni ↦
    mem_two_of_no_zero_one_case hn χ hK3 hPn v hv hw hij hcol hni,
    by_contra fun hnj ↦ ?_⟩
  let v' : Fin (n - 1) ↪ Fin n :=
    ⟨fun k ↦ v ⟨n - 2 - k.val, by omega⟩, fun a b hab ↦ by
      have heq := congrArg Fin.val (v.injective hab); exact Fin.ext (by dsimp at heq; omega)⟩
  have hv'_apply : ∀ k : Fin (n - 1), v' k = v ⟨n - 2 - k.val, by omega⟩ := fun _ ↦ rfl
  have hv' : ∀ k : Fin (n - 2),
      (colorGraph χ 1).Adj (v' ⟨k.val, by omega⟩) (v' ⟨k.val + 1, by omega⟩) := fun k ↦ by
    rw [hv'_apply, hv'_apply]
    have h1 : (⟨n - 2 - k.val, by omega⟩ : Fin (n - 1)) =
        ⟨(n - 3 - k.val) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    have h2 : (⟨n - 2 - (k.val + 1), by omega⟩ : Fin (n - 1)) =
        ⟨n - 3 - k.val, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [h1, h2]
    exact (hv ⟨n - 3 - k.val, by omega⟩).symm
  have hw' : w ∉ Set.range v' := fun ⟨k, hk⟩ ↦ hw ⟨⟨n - 2 - k.val, by omega⟩, hk⟩
  let i' : Fin (n - 1) := ⟨n - 2 - j.val, by omega⟩
  let j' : Fin (n - 1) := ⟨n - 2 - i.val, by omega⟩
  have hij' : i' < j' := Fin.mk_lt_mk.mpr (by have := hij; omega)
  have hvi' : v' i' = v j := congrArg v (Fin.ext (by dsimp [i']; omega))
  have hvj' : v' j' = v i := congrArg v (Fin.ext (by dsimp [j']; omega))
  have hcol' : (χ.get (v' i') (v' j') (v'.injective.ne hij'.ne)).1 = {0, 1} := by
    have hsymm : χ.get (v' i') (v' j') (v'.injective.ne hij'.ne) =
        χ.get (v i) (v j) (v.injective.ne hij.ne) := by
      have : ∀ (x₁ y₁ : Fin n) (h₁ : (⊤ : SimpleGraph (Fin n)).Adj x₁ y₁),
          x₁ = v j → y₁ = v i → χ.get x₁ y₁ h₁ = χ.get (v i) (v j) (v.injective.ne hij.ne) := by
        rintro _ _ h₁ rfl rfl; rw [SimpleGraph.EdgeLabeling.get_comm]
      exact this _ _ _ hvi' hvj'
    exact congrArg Subtype.val hsymm |>.trans hcol
  have hni' : (2 : Fin 3) ∉ (χ.get (v' i') w (fun h ↦ hw' ⟨i', h⟩)).1 := by
    have heq : χ.get (v' i') w (fun h ↦ hw' ⟨i', h⟩) =
        χ.get (v j) w (fun h ↦ hw ⟨j, h⟩) := by
      have : ∀ (x₁ : Fin n) (h₁ : (⊤ : SimpleGraph (Fin n)).Adj x₁ w),
          x₁ = v j → χ.get x₁ w h₁ = χ.get (v j) w (fun h ↦ hw ⟨j, h⟩) := by
        rintro _ _ rfl; rfl
      exact this _ _ hvi'
    exact congrArg Subtype.val heq ▸ hnj
  exact mem_two_of_no_zero_one_case hn χ hK3 hPn v' hv' hw' hij' hcol' hni'

private lemma triangle_path_ramsey_aux :
    ∀ {n : ℕ}, 2 ≤ n → ∀ χ : SetEdgeColoring (⊤ : SimpleGraph (Fin n)) 3 2,
      ∃ i, trianglePathTargets n i ⊑ colorGraph χ i := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro χ
    have h12 : (1 : Fin 3) ∈ (χ.get 0 1 (by decide)).1 ∨
        (2 : Fin 3) ∈ (χ.get 0 1 (by decide)).1 := by
      by_contra hnot; push Not at hnot
      have hsub : (χ.get 0 1 (by decide)).1 ⊆ {0} := fun c hc ↦ by fin_cases c <;> simp_all
      have hle := Finset.card_le_card hsub
      rw [(χ.get 0 1 (by decide)).2, Finset.card_singleton] at hle; omega
    rcases h12 with h1 | h2
    · exact ⟨1, pathGraph_isContained_of_fin_adj id Function.injective_id fun k hk ↦ by
        have hk0 : k = 0 := by omega
        subst hk0; exact ⟨by simp, h1⟩⟩
    · exact ⟨2, pathGraph_isContained_of_fin_adj id Function.injective_id fun k hk ↦ by
        have hk0 : k = 0 := by omega
        subst hk0; exact ⟨by simp, h2⟩⟩
  | succ m hm ih =>
    intro χ
    by_cases h0 : (⊤ : SimpleGraph (Fin 3)) ⊑ colorGraph χ 0
    · exact ⟨0, h0⟩
    have hK3 : (⊤ : SimpleGraph (Fin 3)).Free (colorGraph χ 0) := h0
    let χ' : SetEdgeColoring (⊤ : SimpleGraph (Fin m)) 3 2 := fun e ↦
      χ ⟨e.1.map Fin.castSucc, by
        rcases e with ⟨e₀, he₀⟩
        induction e₀ using Sym2.ind with
        | _ a b =>
          exact fun h ↦ he₀ (Sym2.mk_isDiag_iff.mpr
            (Fin.castSucc_inj.mp (Sym2.mk_isDiag_iff.mp h)))⟩
    have hχ'_adj : ∀ c : Fin 3, ∀ x y : Fin m, (colorGraph χ' c).Adj x y ↔
        (colorGraph χ c).Adj x.castSucc y.castSucc := fun c x y ↦ by
      simp only [colorGraph_adj]
      refine ⟨fun ⟨hxy, hm⟩ ↦ ⟨Fin.castSucc_inj.ne.mpr hxy, hm⟩,
        fun ⟨hxy, hm⟩ ↦ ⟨Fin.castSucc_inj.ne.mp hxy, hm⟩⟩
    have step_color : ∀ (c c' : Fin 3), c ≠ 0 → c' ≠ 0 → c ≠ c' →
        SimpleGraph.Copy (SimpleGraph.pathGraph m) (colorGraph χ' c) →
        ∃ i, trianglePathTargets (m + 1) i ⊑ colorGraph χ i := by
      intro c c' hc0 hc'0 hcc' g
      have htc : ∀ G : SimpleGraph (Fin (m + 1)),
          SimpleGraph.pathGraph (m + 1) ⊑ G → trianglePathTargets (m + 1) c ⊑ G := by
        fin_cases c <;> simp at hc0 ⊢
      have htc' : ∀ G : SimpleGraph (Fin (m + 1)),
          SimpleGraph.pathGraph (m + 1) ⊑ G → trianglePathTargets (m + 1) c' ⊑ G := by
        fin_cases c' <;> simp at hc'0 ⊢
      let v : Fin m → Fin (m + 1) := fun x ↦ (g x).castSucc
      have hvinj : Function.Injective v := fun a b hab ↦ g.injective (Fin.castSucc_inj.mp hab)
      let w : Fin (m + 1) := Fin.last m
      have hvw : ∀ x : Fin m, v x ≠ w := fun x ↦ Fin.castSucc_ne_last (g x)
      have hv_adj : ∀ k : ℕ, (hk : k + 1 < m) →
          (colorGraph χ c).Adj (v ⟨k, by omega⟩) (v ⟨k + 1, hk⟩) := fun k hk ↦
        (hχ'_adj c _ _).mp (g.toHom.map_adj (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)))
      by_cases hw_start : (colorGraph χ c).Adj (v ⟨0, by omega⟩) w
      · exact ⟨c, htc _ (pathGraph_succ_prepend (by omega) rfl v w hvinj hvw hv_adj hw_start)⟩
      by_cases hw_end : (colorGraph χ c).Adj (v ⟨m - 1, by omega⟩) w
      · let vrev : Fin m → Fin (m + 1) := fun x ↦ v ⟨m - 1 - x.val, by omega⟩
        have hvrevinj : Function.Injective vrev := fun x y hxy ↦ by
          have heq := congrArg Fin.val (hvinj hxy); dsimp at heq
          have hx := x.isLt; have hy := y.isLt; exact Fin.ext (by omega)
        refine ⟨c, htc _ (pathGraph_succ_prepend (by omega) rfl vrev w hvrevinj (fun _ ↦ hvw _)
          (fun k hk ↦ ?_) (by simpa [vrev] using hw_end))⟩
        dsimp only [vrev]
        have e1 : (⟨m - 1 - k, by omega⟩ : Fin m) = ⟨m - 2 - k + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have e2 : (⟨m - 1 - (k + 1), by omega⟩ : Fin m) = ⟨m - 2 - k, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [e1, e2]; exact (hv_adj (m - 2 - k) (by omega)).symm
      have not_c_pair : ∀ x : Fin m, ¬ (colorGraph χ c).Adj (v x) w →
          (colorGraph χ 0).Adj (v x) w ∧ (colorGraph χ c').Adj (v x) w := fun x hnc ↦ by
        have hnc' : c ∉ (χ.get (v x) w (hvw x)).1 := fun hm ↦ hnc ⟨hvw x, hm⟩
        have hpal := eq_pair_of_card_two_fin3 (χ.get (v x) w (hvw x)).2
          (a := 0) (b := c') (c := c) hc'0.symm hc0.symm hcc'.symm hnc'
        exact ⟨⟨hvw x, by simp [hpal]⟩, ⟨hvw x, by simp [hpal]⟩⟩
      rcases hm.eq_or_lt with rfl | hm3
      · have h0w := (not_c_pair 0 hw_start).2
        have h1w := (not_c_pair 1 hw_end).2
        refine ⟨c', htc' _ (pathGraph_isContained_of_fin_adj ![v 0, w, v 1] (fun a b hab ↦ ?_)
          fun k hk ↦ ?_)⟩
        · fin_cases a <;> fin_cases b <;> simp_all [hvw 0, (hvw 0).symm, hvw 1, (hvw 1).symm]
        · rcases k with _ | _ | k
          · exact h0w
          · exact h1w.symm
          · omega
      · have h_end_start : (colorGraph χ c).Adj (v ⟨m - 1, by omega⟩) (v ⟨0, by omega⟩) := by
          have hne_v : v ⟨m - 1, by omega⟩ ≠ v ⟨0, by omega⟩ :=
            hvinj.ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
          have hn0 : (0 : Fin 3) ∉ (χ.get (v ⟨m - 1, by omega⟩) (v ⟨0, by omega⟩) hne_v).1 :=
            fun hm0 ↦ not_free_top_three_of_adj ((colorGraph_adj χ 0 _ _).mpr ⟨hne_v, hm0⟩)
              (not_c_pair _ hw_start).1 (not_c_pair _ hw_end).1 hK3
          have hpal := eq_pair_of_card_two_fin3 (χ.get _ _ hne_v).2
            (a := c) (b := c') (c := 0) hcc' hc0 hc'0 hn0
          exact ⟨hne_v, by simp [hpal]⟩
        by_cases hex_t : ∃ t : Fin m, (colorGraph χ c).Adj (v t) w
        · obtain ⟨t, htw⟩ := hex_t
          let vrot : Fin m → Fin (m + 1) :=
            fun x ↦ v ⟨(t.val + x.val) % m, Nat.mod_lt _ (by omega)⟩
          have hvrot_inj : Function.Injective vrot := fun x y hxy ↦ by
            have heq := congrArg Fin.val (hvinj hxy); dsimp at heq
            have hxlt := x.isLt; have hylt := y.isLt; have htlt := t.isLt
            by_cases h1 : t.val + x.val < m <;> by_cases h2 : t.val + y.val < m
            · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at heq; exact Fin.ext (by omega)
            · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega),
                Nat.mod_eq_of_lt (by omega)] at heq; omega
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_of_lt h2] at heq; omega
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at heq
              exact Fin.ext (by omega)
          refine ⟨c, htc _ (pathGraph_succ_prepend (by omega) rfl vrot w hvrot_inj (fun _ ↦ hvw _)
            (fun k hk ↦ ?_) ?_)⟩
          · dsimp only [vrot]
            by_cases hwrap : (t.val + k) % m = m - 1
            · have hnext : (t.val + (k + 1)) % m = 0 := by
                rw [show t.val + (k + 1) = (t.val + k) + 1 by omega, Nat.add_mod, hwrap,
                  Nat.mod_eq_of_lt (by omega : 1 < m),
                  Nat.sub_add_cancel (by omega : 1 ≤ m), Nat.mod_self]
              have e1 : (⟨(t.val + k) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨m - 1, by omega⟩ :=
                Fin.ext hwrap
              have e2 : (⟨(t.val + (k + 1)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
                ⟨0, by omega⟩ := Fin.ext hnext
              rw [e1, e2]; exact h_end_start
            · have hlt_m : (t.val + k) % m + 1 < m := by
                have := Nat.mod_lt (t.val + k) (by omega : 0 < m); omega
              have hnext : (t.val + (k + 1)) % m = (t.val + k) % m + 1 := by
                rw [show t.val + (k + 1) = (t.val + k) + 1 by omega, Nat.add_mod,
                  Nat.mod_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt hlt_m]
              have e2 : (⟨(t.val + (k + 1)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
                ⟨(t.val + k) % m + 1, hlt_m⟩ := Fin.ext hnext
              rw [e2]; exact hv_adj ((t.val + k) % m) hlt_m
          · dsimp only [vrot]
            have e0 : (⟨(t.val + 0) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = t :=
              Fin.ext (by simp [Nat.mod_eq_of_lt t.isLt])
            rw [e0]; exact htw
        · push Not at hex_t
          have hall_c' : ∀ k : ℕ, (hk : k + 1 < m) →
              (colorGraph χ c').Adj (v ⟨k, by omega⟩) (v ⟨k + 1, hk⟩) := fun k hk ↦ by
            have hne_v : v ⟨k, by omega⟩ ≠ v ⟨k + 1, hk⟩ :=
              hvinj.ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
            have hn0 : (0 : Fin 3) ∉ (χ.get (v ⟨k, by omega⟩) (v ⟨k + 1, hk⟩) hne_v).1 :=
              fun hm0 ↦ not_free_top_three_of_adj ((colorGraph_adj χ 0 _ _).mpr ⟨hne_v, hm0⟩)
                (not_c_pair _ (hex_t _)).1 (not_c_pair _ (hex_t _)).1 hK3
            have hpal := eq_pair_of_card_two_fin3 (χ.get _ _ hne_v).2
              (a := c) (b := c') (c := 0) hcc' hc0 hc'0 hn0
            exact ⟨hne_v, by simp [hpal]⟩
          exact ⟨c', htc' _ (pathGraph_succ_prepend (by omega) rfl v w hvinj hvw hall_c'
            (not_c_pair _ (hex_t _)).2)⟩
    obtain ⟨i, ⟨g⟩⟩ := ih χ'
    fin_cases i
    · refine (hK3 ⟨⟨⟨fun a ↦ (g a).castSucc, fun {a b} hab ↦ ?_⟩,
        (Fin.castSucc_injective (n := m)).comp g.injective⟩⟩).elim
      exact (hχ'_adj 0 _ _).mp (g.toHom.map_adj hab)
    · exact step_color 1 2 (by decide) (by decide) (by decide) g
    · exact step_color 2 1 (by decide) (by decide) (by decide) g

/-- For every `n ≥ 2`, the `(3, 2)`-set-coloring Ramsey number of `(K_3, P_n, P_n)` equals `n`. -/
theorem setRamseyNumber_triangle_path_path {n : ℕ} (hn : 2 ≤ n) :
    setRamseyNumber 3 2 (trianglePathTargets n) = n := by
  apply le_antisymm
  · exact (setRamseyNumber_le_iff (by decide)).mpr (triangle_path_ramsey_aux hn)
  · have hlt : n - 1 < setRamseyNumber 3 2 (trianglePathTargets n) := by
      rw [lt_setRamseyNumber_iff (by decide)]
      rintro hR
      let χ₀ : SetEdgeColoring (⊤ : SimpleGraph (Fin (n - 1))) 3 2 :=
        constSetEdgeColoring ⊤ (S := {1, 2}) (by decide)
      obtain ⟨i, ⟨g⟩⟩ := hR χ₀
      fin_cases i
      · rw [colorGraph_constSetEdgeColoring_of_notMem _ _ (by decide)] at g
        exact g.toHom.map_adj (show (⊤ : SimpleGraph (Fin 3)).Adj 0 1 by decide)
      · let g' : SimpleGraph.Copy (SimpleGraph.pathGraph n) (colorGraph χ₀ 1) := g
        have hle := Fintype.card_le_of_injective g' g'.injective
        rw [Fintype.card_fin, Fintype.card_fin] at hle; omega
      · let g' : SimpleGraph.Copy (SimpleGraph.pathGraph n) (colorGraph χ₀ 2) := g
        have hle := Fintype.card_le_of_injective g' g'.injective
        rw [Fintype.card_fin, Fintype.card_fin] at hle; omega
    omega

/-- For every `n ≥ 2`, the `(3, 2)`-set-coloring Ramsey number of `(P_3, P_n, P_n)` equals `n`. -/
theorem setRamseyNumber_path_three_path_path {n : ℕ} (hn : 2 ≤ n) :
    setRamseyNumber 3 2 (fun i : Fin 3 ↦ SimpleGraph.pathGraph (![3, n, n] i)) = n := by
  apply le_antisymm
  · calc setRamseyNumber 3 2 (fun i : Fin 3 ↦ SimpleGraph.pathGraph (![3, n, n] i))
        ≤ setRamseyNumber 3 2 (trianglePathTargets n) := by
          refine setRamseyNumber_mono_target (by decide) fun i ↦ ?_
          fin_cases i
          · exact SimpleGraph.IsContained.of_le le_top
          · exact .rfl
          · exact .rfl
      _ = n := setRamseyNumber_triangle_path_path hn
  · have hlt : n - 1 < setRamseyNumber 3 2
        (fun i : Fin 3 ↦ SimpleGraph.pathGraph (![3, n, n] i)) := by
      rw [lt_setRamseyNumber_iff (by decide)]
      rintro hR
      let χ₀ : SetEdgeColoring (⊤ : SimpleGraph (Fin (n - 1))) 3 2 :=
        constSetEdgeColoring ⊤ (S := {1, 2}) (by decide)
      obtain ⟨i, ⟨g⟩⟩ := hR χ₀
      fin_cases i
      · rw [colorGraph_constSetEdgeColoring_of_notMem _ _ (by decide)] at g
        exact g.toHom.map_adj (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl) :
          (SimpleGraph.pathGraph 3).Adj 0 1)
      · let g' : SimpleGraph.Copy (SimpleGraph.pathGraph n) (colorGraph χ₀ 1) := g
        have hle := Fintype.card_le_of_injective g' g'.injective
        rw [Fintype.card_fin, Fintype.card_fin] at hle; omega
      · let g' : SimpleGraph.Copy (SimpleGraph.pathGraph n) (colorGraph χ₀ 2) := g
        have hle := Fintype.card_le_of_injective g' g'.injective
        rw [Fintype.card_fin, Fintype.card_fin] at hle; omega
    omega

/-- Combined identity $\mathrm{R}_{3,2}(P_3, P_n, P_n) = \mathrm{R}_{3,2}(K_3, P_n, P_n) = n$
for all $n \ge 2$. -/
theorem setRamseyNumber_path_three_eq_triangle {n : ℕ} (hn : 2 ≤ n) :
    setRamseyNumber 3 2 (fun i : Fin 3 ↦ SimpleGraph.pathGraph (![3, n, n] i)) =
      setRamseyNumber 3 2 (trianglePathTargets n) ∧
    setRamseyNumber 3 2 (trianglePathTargets n) = n :=
  ⟨(setRamseyNumber_path_three_path_path hn).trans (setRamseyNumber_triangle_path_path hn).symm,
    setRamseyNumber_triangle_path_path hn⟩

/-! ### 2. Turán Extremal Upper Bound for Set-Coloring Ramsey Numbers -/

/-- **Turán extremal upper bound for set-coloring Ramsey numbers** (natural-number form): if
`1 ≤ s` and $\sum_{i=1}^r \mathrm{ex}(N, G_i) < s \binom{N}{2}$, then
$\mathrm{R}_{r,s}(G_1, \ldots, G_r) \le N$. -/
theorem setRamseyNumber_le_of_sum_extremalNumber_lt {r s N : ℕ} (hs : 1 ≤ s)
    {W : Fin r → Type*} [∀ i, Finite (W i)] (G : ∀ i, SimpleGraph (W i))
    (hsum : ∑ i : Fin r, SimpleGraph.extremalNumber N (G i) < s * N.choose 2) :
    setRamseyNumber r s G ≤ N := by
  by_contra hnot
  have hlt : N < setRamseyNumber r s G := Nat.lt_of_not_ge hnot
  rw [lt_setRamseyNumber_iff hs] at hlt
  have hex : ∃ χ : SetEdgeColoring (⊤ : SimpleGraph (Fin N)) r s,
      ∀ i : Fin r, (G i).Free (colorGraph χ i) := by
    by_contra hall
    apply hlt
    intro χ
    by_contra hnone
    exact hall ⟨χ, fun i hi ↦ hnone ⟨i, hi⟩⟩
  obtain ⟨χ, hfree⟩ := hex
  classical
  have hcard : ∀ i : Fin r,
      (colorGraph χ i).edgeFinset.card ≤ SimpleGraph.extremalNumber N (G i) := fun i ↦ by
    simpa [Fintype.card_fin] using SimpleGraph.card_edgeFinset_le_extremalNumber (hfree i)
  have htot : s * N.choose 2 = ∑ i : Fin r, (colorGraph χ i).edgeFinset.card := by
    have h1 := sum_card_edgeFinset_colorGraph (G := (⊤ : SimpleGraph (Fin N))) χ
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin] at h1
    exact h1.symm
  have hle : s * N.choose 2 ≤ ∑ i : Fin r, SimpleGraph.extremalNumber N (G i) :=
    htot ▸ Finset.sum_le_sum fun i _ ↦ hcard i
  omega

/-- **Turán extremal upper bound for set-coloring Ramsey numbers** (real-division form): if
`2 ≤ s < r`, `2 ≤ N`, and $\bigl(\sum_{i=1}^r \mathrm{ex}(N, G_i)\bigr) / \binom{N}{2} < s$, then
$\mathrm{R}_{r,s}(G_1, \ldots, G_r) \le N$. -/
theorem setRamseyNumber_le_of_sum_extremalNumber_div_lt {r s N : ℕ} (hs : 2 ≤ s) (hrs : s < r)
    (hN : 2 ≤ N) {W : Fin r → Type*} [∀ i, Finite (W i)] (G : ∀ i, SimpleGraph (W i))
    (hsum : (∑ i : Fin r, (SimpleGraph.extremalNumber N (G i) : ℝ)) / (N.choose 2 : ℝ) < (s : ℝ)) :
    setRamseyNumber r s G ≤ N := by
  have : Nonempty (ColorPalette r s) := nonempty_colorPalette_iff.mpr hrs.le
  refine setRamseyNumber_le_of_sum_extremalNumber_lt (Nat.one_le_of_lt hs) G ?_
  have hpos : (0 : ℝ) < (N.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hN
  rw [div_lt_iff₀ hpos] at hsum
  exact_mod_cast hsum

end Papers.arxiv_2505_20652
