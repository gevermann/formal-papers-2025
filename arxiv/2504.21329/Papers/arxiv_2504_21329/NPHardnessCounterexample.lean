module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erin Chambers, Brittany Terese Fasy, Erfan
   Hosseini Sereshgi, Maarten Löffler, "Drawing Reeb Graphs", arXiv:2504.21329,
   https://arxiv.org/abs/2504.21329. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_21329.Defs
public import Papers.arxiv_2504_21329.OLAHardness
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Case-1 Formalization Note Counterexample: Single Extension-Cord Shortcut (`main.tex:616-635`)

Records the explicit finite counterexample `single_extension_cord_shortcut_K5` showing that in
the literal single-extension-cord gadget (`main.tex:616-635`) for `G = K_5` (`|V| = 5`,
`|E| = 10`, `M = |E|^2 = 100`) and threshold `k = 19`, every linear arrangement has cost `20 > 19`,
yet routing all five extension cords to meet inside the middle bundle yields a valid straight-line
Reeb drawing with crossing count strictly below `k' = M * (k - |E|) + (M - 1) = 999`.

## Main definitions

* `K5CordVert`, `k5CordHeight`, `k5CordAdj`, `k5CordReebGraph`: the single-extension-cord `K_5`
  Reeb graph gadget.

## Main results

* `olaCost_K5_eq_twenty`: every bijection `Fin 5 ≃ Fin 5` has
  `olaCost (⊤ : SimpleGraph (Fin 5)) f = 20`.
* `single_extension_cord_shortcut_K5`: `(K_5, 19) ∉ OLA` yet `k5CordReebGraph.crossingNumber < 999`.
-/

namespace Papers.arxiv_2504_21329

public section

/-! ### Case-1 Counterexample: Single Extension-Cord Shortcut (`main.tex:616-635`) -/

/-- Vertex type for the literal single-extension-cord `K_5` gadget (`M = |E(K_5)|^2 = 100`,
`main.tex:616-635`):
* `bot i j` / `top i j` (`i : Fin 5`, `j : Fin 100`): endpoints of the `100` parallel vertical
  bundle edges (`50` left, `50` right of the middle connector of bundle `i`),
* `mid i` (`i : Fin 5`): the single middle connector vertex of bundle `i`,
* `cord i` (`i : Fin 5`): the extension-cord endpoint vertex of bundle `i` carrying all `4`
  incident `K_5` edges. -/
inductive K5CordVert : Type
  | bot (i : Fin 5) (j : Fin 100)
  | mid (i : Fin 5)
  | cord (i : Fin 5)
  | top (i : Fin 5) (j : Fin 100)
  deriving DecidableEq, Fintype

/-- Height function for `k5CordReebGraph`: bottom endpoints near `0`, middle connectors near
`1000`, extension-cord hubs clustered at `2000 + i`, and top endpoints near `3000`. -/
@[expose] def k5CordHeight : K5CordVert → ℝ
  | .bot i j => (i.val * 100 + j.val : ℕ)
  | .mid i => (1000 + i.val : ℕ)
  | .cord i => (2000 + i.val : ℕ)
  | .top i j => (3000 + i.val * 100 + j.val : ℕ)

/-- Adjacency relation for the single-extension-cord `K_5` gadget:
(1) `100` vertical edges `bot i j — top i j` per bundle (`500` total),
(2) `5` extension-cord edges `mid i — cord i`,
(3) `10` original `K_5` edges `cord i — cord j` (`i ≠ j`). -/
def k5CordAdj : K5CordVert → K5CordVert → Prop
  | .bot i j, .top i' j' => i = i' ∧ j = j'
  | .top i j, .bot i' j' => i = i' ∧ j = j'
  | .mid i, .cord i' => i = i'
  | .cord i, .mid i' => i = i'
  | .cord i, .cord j => i ≠ j
  | _, _ => False

theorem k5CordHeight_inj : Function.Injective k5CordHeight := by
  intro u v h
  cases u with
  | bot i j =>
    cases v with
    | bot i' j' =>
      simp only [k5CordHeight] at h
      have hnat : i.val * 100 + j.val = i'.val * 100 + j'.val := Nat.cast_injective h
      have := j.isLt; have := j'.isLt
      exact congrArg₂ K5CordVert.bot (Fin.ext (by omega)) (Fin.ext (by omega))
    | mid i' =>
      simp only [k5CordHeight] at h
      have hnat : i.val * 100 + j.val = 1000 + i'.val := Nat.cast_injective h
      have := i.isLt; have := j.isLt; omega
    | cord i' =>
      simp only [k5CordHeight] at h
      have hnat : i.val * 100 + j.val = 2000 + i'.val := Nat.cast_injective h
      have := i.isLt; have := j.isLt; omega
    | top i' j' =>
      simp only [k5CordHeight] at h
      have hnat : i.val * 100 + j.val = 3000 + i'.val * 100 + j'.val := Nat.cast_injective h
      have := i.isLt; have := j.isLt; omega
  | mid i =>
    cases v with
    | bot i' j' =>
      simp only [k5CordHeight] at h
      have hnat : 1000 + i.val = i'.val * 100 + j'.val := Nat.cast_injective h
      have := i'.isLt; have := j'.isLt; omega
    | mid i' =>
      simp only [k5CordHeight] at h
      have hnat : 1000 + i.val = 1000 + i'.val := Nat.cast_injective h
      exact congrArg K5CordVert.mid (Fin.ext (by omega))
    | cord i' =>
      simp only [k5CordHeight] at h
      have hnat : 1000 + i.val = 2000 + i'.val := Nat.cast_injective h
      have := i.isLt; omega
    | top i' j' =>
      simp only [k5CordHeight] at h
      have hnat : 1000 + i.val = 3000 + i'.val * 100 + j'.val := Nat.cast_injective h
      have := i.isLt; omega
  | cord i =>
    cases v with
    | bot i' j' =>
      simp only [k5CordHeight] at h
      have hnat : 2000 + i.val = i'.val * 100 + j'.val := Nat.cast_injective h
      have := i'.isLt; have := j'.isLt; omega
    | mid i' =>
      simp only [k5CordHeight] at h
      have hnat : 2000 + i.val = 1000 + i'.val := Nat.cast_injective h
      have := i'.isLt; omega
    | cord i' =>
      simp only [k5CordHeight] at h
      have hnat : 2000 + i.val = 2000 + i'.val := Nat.cast_injective h
      exact congrArg K5CordVert.cord (Fin.ext (by omega))
    | top i' j' =>
      simp only [k5CordHeight] at h
      have hnat : 2000 + i.val = 3000 + i'.val * 100 + j'.val := Nat.cast_injective h
      have := i.isLt; omega
  | top i j =>
    cases v with
    | bot i' j' =>
      simp only [k5CordHeight] at h
      have hnat : 3000 + i.val * 100 + j.val = i'.val * 100 + j'.val := Nat.cast_injective h
      have := i'.isLt; have := j'.isLt; omega
    | mid i' =>
      simp only [k5CordHeight] at h
      have hnat : 3000 + i.val * 100 + j.val = 1000 + i'.val := Nat.cast_injective h
      have := i'.isLt; omega
    | cord i' =>
      simp only [k5CordHeight] at h
      have hnat : 3000 + i.val * 100 + j.val = 2000 + i'.val := Nat.cast_injective h
      have := i'.isLt; omega
    | top i' j' =>
      simp only [k5CordHeight] at h
      have hnat : 3000 + i.val * 100 + j.val = 3000 + i'.val * 100 + j'.val :=
        Nat.cast_injective h
      have := j.isLt; have := j'.isLt
      exact congrArg₂ K5CordVert.top (Fin.ext (by omega)) (Fin.ext (by omega))

/-- The single-extension-cord Reeb graph `H_cord(K_5)` (`main.tex:616-635`). -/
def k5CordReebGraph : ReebGraph K5CordVert where
  graph :=
    { Adj := k5CordAdj
      symm := ⟨fun u v h ↦ by
        cases u <;> cases v <;> simp only [k5CordAdj] at h ⊢
        · exact ⟨h.1.symm, h.2.symm⟩
        · exact h.symm
        · exact h.symm
        · exact h.symm
        · exact ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun u h ↦ by
        cases u <;> simp only [k5CordAdj] at h
        exact h rfl⟩ }
  height := k5CordHeight
  height_ne_of_adj := fun u v hadj heq ↦ by
    have := k5CordHeight_inj heq
    subst this
    cases u <;> simp only [k5CordAdj] at hadj
    exact hadj rfl

/-- Exact `olaCost` of the complete graph `K_5`: every bijection `f : Fin 5 ≃ Fin 5` has
`olaCost (⊤ : SimpleGraph (Fin 5)) f = 20`. -/
theorem olaCost_K5_eq_twenty (f : Fin 5 ≃ Fin 5) :
    olaCost (⊤ : SimpleGraph (Fin 5)) f = 20 := by
  have h2 := two_mul_olaCost (⊤ : SimpleGraph (Fin 5)) f
  have hrew : (∑ u : Fin 5, ∑ v : Fin 5,
      if (⊤ : SimpleGraph (Fin 5)).Adj u v then Nat.dist (f u).val (f v).val else 0) =
      ∑ a : Fin 5, ∑ b : Fin 5, if a ≠ b then Nat.dist a.val b.val else 0 := by
    rw [Fintype.sum_equiv f _ (fun a ↦ ∑ b : Fin 5, if a ≠ b then Nat.dist a.val b.val else 0)
      (fun u ↦ ?_)]
    rw [Fintype.sum_equiv f _ (fun b ↦ if f u ≠ b then Nat.dist (f u).val b.val else 0)
      (fun v ↦ ?_)]
    simp [SimpleGraph.top_adj, f.injective.ne_iff]
  have h2' : 2 * olaCost (⊤ : SimpleGraph (Fin 5)) f =
      ∑ a : Fin 5, ∑ b : Fin 5, if a ≠ b then Nat.dist a.val b.val else 0 := by
    convert h2.trans hrew
  have h40 : (∑ a : Fin 5, ∑ b : Fin 5, if a ≠ b then Nat.dist a.val b.val else 0) = 40 := by
    decide
  omega

/-- Helper: `linearInterp` strictly lies between its endpoint `x`-values on the open height span. -/
private theorem linearInterp_between_unsorted {x₁ y₁ x₂ y₂ y : ℝ} (hne : y₁ ≠ y₂)
    (hlo : min y₁ y₂ < y) (hhi : y < max y₁ y₂) :
    (x₁ < x₂ → x₁ < linearInterp x₁ y₁ x₂ y₂ y ∧ linearInterp x₁ y₁ x₂ y₂ y < x₂) ∧
    (x₂ < x₁ → x₂ < linearInterp x₁ y₁ x₂ y₂ y ∧ linearInterp x₁ y₁ x₂ y₂ y < x₁) := by
  have h01 : 0 < (y - y₁) / (y₂ - y₁) ∧ (y - y₁) / (y₂ - y₁) < 1 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [min_eq_left hlt.le] at hlo; rw [max_eq_right hlt.le] at hhi
      exact ⟨div_pos (sub_pos.mpr hlo) (sub_pos.mpr hlt),
        (div_lt_one (sub_pos.mpr hlt)).mpr (sub_lt_sub_right hhi y₁)⟩
    · rw [min_eq_right hgt.le] at hlo; rw [max_eq_left hgt.le] at hhi
      have hneg : y₂ - y₁ < 0 := sub_neg.mpr hgt
      exact ⟨div_pos_of_neg_of_neg (sub_neg.mpr hhi) hneg,
        by rw [div_lt_one_of_neg hneg]; linarith⟩
  simp only [linearInterp_eq]
  constructor <;> intro hx <;> constructor <;> nlinarith

/-- Concrete straight-line `x`-coordinates for the `K_5` single-extension-cord counterexample:
bundle `i` sits around `x = 1000 * i`, with all 5 cord hubs pulled into the middle bundle `i = 2`
at strictly convex positions in `(2100, 2101)`. -/
private noncomputable def k5CordXPos : K5CordVert → ℝ
  | .bot i j =>
      if j.val < 50 then (1000 * i.val + 2 * j.val : ℕ)
      else (1000 * i.val + 2 * j.val + 2 : ℕ)
  | .top i j =>
      if j.val < 50 then (1000 * i.val + 2 * j.val : ℕ)
      else (1000 * i.val + 2 * j.val + 2 : ℕ)
  | .mid i => (1000 * i.val + 100 : ℕ)
  | .cord i => (2100 : ℝ) + ((i.val : ℝ) + 1) / 100000 +
      ((i.val * i.val : ℕ) : ℝ) / 100000000

private theorem k5CordXPos_inj :
    Function.Injective (fun v ↦ (k5CordXPos v, k5CordReebGraph.height v)) := fun _ _ h ↦
  k5CordHeight_inj (congrArg Prod.snd h)

private theorem k5CordXPos_bot_ne_mid (i : Fin 5) (j : Fin 100) (i' : Fin 5) :
    k5CordXPos (.bot i j) ≠ k5CordXPos (.mid i') := by
  intro h
  simp only [k5CordXPos] at h
  split_ifs at h with hj
  · have hnat : 1000 * i.val + 2 * j.val = 1000 * i'.val + 100 := by exact_mod_cast h
    omega
  · have hnat : 1000 * i.val + 2 * j.val + 2 = 1000 * i'.val + 100 := by exact_mod_cast h
    omega

private theorem k5CordXPos_cord_bounds (i : Fin 5) :
    (2100 : ℝ) < k5CordXPos (.cord i) ∧ k5CordXPos (.cord i) < (2101 : ℝ) := by
  simp only [k5CordXPos]
  have hi : (i.val : ℝ) ≤ 4 := by exact_mod_cast (show i.val ≤ 4 by omega)
  have hi0 : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
  have hi2 : ((i.val * i.val : ℕ) : ℝ) ≤ 16 := by
    exact_mod_cast (show i.val * i.val ≤ 16 by nlinarith [i.isLt])
  have hi20 : (0 : ℝ) ≤ ((i.val * i.val : ℕ) : ℝ) := Nat.cast_nonneg _
  constructor <;> linarith

private theorem k5CordXPos_bot_int (i : Fin 5) (j : Fin 100) :
    ∃ m : ℕ, k5CordXPos (.bot i j) = (m : ℝ) := by
  simp only [k5CordXPos]; split_ifs <;> exact ⟨_, rfl⟩

private theorem k5CordXPos_avoid :
    ∀ ⦃u v : K5CordVert⦄, k5CordReebGraph.graph.Adj u v →
      ∀ w, k5CordReebGraph.lo u v < k5CordReebGraph.height w →
        k5CordReebGraph.height w < k5CordReebGraph.hi u v →
        linearInterp (k5CordXPos u) (k5CordReebGraph.height u)
          (k5CordXPos v) (k5CordReebGraph.height v)
          (k5CordReebGraph.height w) ≠ k5CordXPos w := by
  intro u v hadj w hlo hhi hx
  -- Helper: vertical edge `bot i j — top i j` has constant `x = k5CordXPos (.bot i j)`.
  have hvert_case : ∀ (i : Fin 5) (j : Fin 100),
      (k5CordHeight (.bot i j) < k5CordHeight w) → (k5CordHeight w < k5CordHeight (.top i j)) →
      k5CordXPos (.bot i j) = k5CordXPos w → False := by
    intro i j h1 h2 hxeq
    cases w with
    | bot i' j' =>
      simp only [k5CordHeight] at h1
      have hlt : i.val * 100 + j.val < i'.val * 100 + j'.val := by exact_mod_cast h1
      simp only [k5CordXPos] at hxeq
      split_ifs at hxeq <;>
        (have hnat : _ = _ := Nat.cast_injective hxeq; omega)
    | top i' j' =>
      simp only [k5CordHeight] at h2
      have hlt : 3000 + i'.val * 100 + j'.val < 3000 + i.val * 100 + j.val := by
        exact_mod_cast h2
      simp only [k5CordXPos] at hxeq
      split_ifs at hxeq <;>
        (have hnat : _ = _ := Nat.cast_injective hxeq; omega)
    | mid i' => exact k5CordXPos_bot_ne_mid i j i' hxeq
    | cord i' =>
      obtain ⟨m, hm⟩ := k5CordXPos_bot_int i j
      have hc := k5CordXPos_cord_bounds i'
      rw [hm] at hxeq
      rw [← hxeq] at hc
      have h1' : 2100 < m := by exact_mod_cast hc.1
      have h2' : m < 2101 := by exact_mod_cast hc.2
      omega
  -- Helper: cord edge `mid i — cord i` never hits another `mid i'` or `cord i'` strictly
  -- between `1000 + i` and `2000 + i`.
  have hcord_edge_case : ∀ (i : Fin 5),
      k5CordHeight (.mid i) < k5CordHeight w → k5CordHeight w < k5CordHeight (.cord i) →
      linearInterp (k5CordXPos (.mid i)) (k5CordHeight (.mid i))
        (k5CordXPos (.cord i)) (k5CordHeight (.cord i))
        (k5CordHeight w) = k5CordXPos w → False := by
    intro i h1 h2 hxeq
    cases w with
    | bot i' j' =>
      simp only [k5CordHeight] at h1
      have : 1000 + i.val < i'.val * 100 + j'.val := by exact_mod_cast h1
      have := i'.isLt; have := j'.isLt; omega
    | top i' j' =>
      simp only [k5CordHeight] at h2
      have : 3000 + i'.val * 100 + j'.val < 2000 + i.val := by exact_mod_cast h2
      omega
    | mid i' =>
      simp only [k5CordHeight] at h1 hxeq
      have hii' : i.val < i'.val := by
        have : 1000 + i.val < 1000 + i'.val := by exact_mod_cast h1
        omega
      have hc := k5CordXPos_cord_bounds i
      have hmid_i : k5CordXPos (.mid i) = (1000 * i.val + 100 : ℕ) := rfl
      have hmid_i' : k5CordXPos (.mid i') = (1000 * i'.val + 100 : ℕ) := rfl
      rw [hmid_i, hmid_i'] at hxeq
      simp only [linearInterp_eq] at hxeq
      have hden : ((2000 + i.val : ℕ) : ℝ) - ((1000 + i.val : ℕ) : ℝ) = 1000 := by
        push_cast; ring
      rw [hden] at hxeq
      have hnum_le : ((1000 + i'.val : ℕ) : ℝ) - ((1000 + i.val : ℕ) : ℝ) ≤ 4 := by
        have : i'.val ≤ 4 := by omega
        have : (i'.val : ℝ) ≤ 4 := by exact_mod_cast this
        have : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
        push_cast; linarith
      have hnum_nn : 0 ≤ ((1000 + i'.val : ℕ) : ℝ) - ((1000 + i.val : ℕ) : ℝ) := by
        have : (i.val : ℝ) ≤ (i'.val : ℝ) := by exact_mod_cast hii'.le
        push_cast; linarith
      have hxi_le : ((1000 * i.val + 100 : ℕ) : ℝ) ≤ 4100 := by
        have : i.val ≤ 4 := by omega
        exact_mod_cast (show 1000 * i.val + 100 ≤ 4100 by omega)
      have hxi_ge : (100 : ℝ) ≤ ((1000 * i.val + 100 : ℕ) : ℝ) := by
        exact_mod_cast (show 100 ≤ 1000 * i.val + 100 by omega)
      have hdiff_hi : k5CordXPos (.cord i) - ((1000 * i.val + 100 : ℕ) : ℝ) ≤ 2101 := by
        linarith
      have hdiff_lo : -4100 ≤ k5CordXPos (.cord i) - ((1000 * i.val + 100 : ℕ) : ℝ) := by
        linarith
      have hstep_le :
          (((1000 + i'.val : ℕ) : ℝ) - ((1000 + i.val : ℕ) : ℝ)) / 1000 *
            (k5CordXPos (.cord i) - ((1000 * i.val + 100 : ℕ) : ℝ)) ≤ 10 := by
        nlinarith
      have hgap :
          ((1000 * i.val + 100 : ℕ) : ℝ) + 1000 ≤ ((1000 * i'.val + 100 : ℕ) : ℝ) := by
        have h1' : i.val + 1 ≤ i'.val := by omega
        have : (i.val : ℝ) + 1 ≤ (i'.val : ℝ) := by exact_mod_cast h1'
        push_cast; linarith
      linarith
    | cord i' =>
      simp only [k5CordHeight] at h2
      have hlt' : i'.val < i.val := by
        have : 2000 + i'.val < 2000 + i.val := by exact_mod_cast h2
        omega
      fin_cases i <;> fin_cases i' <;>
        first
        | (exfalso; revert hlt'; decide)
        | (simp only [k5CordHeight, k5CordXPos, linearInterp_eq] at h1 h2 hxeq; norm_num at *)
  -- Helper: `K_5` edge `cord i — cord j` (`i < j`): strictly convex quadratic in `i`.
  have hk5_edge_case : ∀ (i j : Fin 5), i.val < j.val →
      k5CordHeight (.cord i) < k5CordHeight w → k5CordHeight w < k5CordHeight (.cord j) →
      linearInterp (k5CordXPos (.cord i)) (k5CordHeight (.cord i))
        (k5CordXPos (.cord j)) (k5CordHeight (.cord j))
        (k5CordHeight w) = k5CordXPos w → False := by
    intro i j hij h1 h2 hxeq
    cases w with
    | bot i' j' =>
      simp only [k5CordHeight] at h1
      have : 2000 + i.val < i'.val * 100 + j'.val := by exact_mod_cast h1
      have := i'.isLt; have := j'.isLt; omega
    | top i' j' =>
      simp only [k5CordHeight] at h2
      have : 3000 + i'.val * 100 + j'.val < 2000 + j.val := by exact_mod_cast h2
      omega
    | mid i' =>
      simp only [k5CordHeight] at h1
      have : 2000 + i.val < 1000 + i'.val := by exact_mod_cast h1
      have := i'.isLt; omega
    | cord k =>
      simp only [k5CordHeight, k5CordXPos, linearInterp_eq] at h1 h2 hxeq
      have hik : (i.val : ℝ) < (k.val : ℝ) := by
        have : 2000 + i.val < 2000 + k.val := by exact_mod_cast h1
        exact_mod_cast (show i.val < k.val by omega)
      have hkj : (k.val : ℝ) < (j.val : ℝ) := by
        have : 2000 + k.val < 2000 + j.val := by exact_mod_cast h2
        exact_mod_cast (show k.val < j.val by omega)
      have hji : ((2000 + j.val : ℕ) : ℝ) - ((2000 + i.val : ℕ) : ℝ) =
          (j.val : ℝ) - (i.val : ℝ) := by push_cast; ring
      have hki : ((2000 + k.val : ℕ) : ℝ) - ((2000 + i.val : ℕ) : ℝ) =
          (k.val : ℝ) - (i.val : ℝ) := by push_cast; ring
      rw [hji, hki] at hxeq
      push_cast at hxeq
      have hpos : (0 : ℝ) < (j.val : ℝ) - (i.val : ℝ) := by linarith
      have hne : (j.val : ℝ) - (i.val : ℝ) ≠ 0 := hpos.ne'
      have hident : ((2100 + ((i.val : ℝ) + 1) / 100000 +
            (i.val : ℝ) * (i.val : ℝ) / 100000000) +
          ((k.val : ℝ) - (i.val : ℝ)) / ((j.val : ℝ) - (i.val : ℝ)) *
            ((2100 + ((j.val : ℝ) + 1) / 100000 + (j.val : ℝ) * (j.val : ℝ) / 100000000) -
              (2100 + ((i.val : ℝ) + 1) / 100000 + (i.val : ℝ) * (i.val : ℝ) / 100000000)) -
          (2100 + ((k.val : ℝ) + 1) / 100000 + (k.val : ℝ) * (k.val : ℝ) / 100000000)) *
          ((j.val : ℝ) - (i.val : ℝ)) =
          ((k.val : ℝ) - (i.val : ℝ)) * ((j.val : ℝ) - (k.val : ℝ)) *
            ((j.val : ℝ) - (i.val : ℝ)) / 100000000 := by
        field_simp [hne]; ring
      have hzero : ((k.val : ℝ) - (i.val : ℝ)) * ((j.val : ℝ) - (k.val : ℝ)) *
          ((j.val : ℝ) - (i.val : ℝ)) / 100000000 = 0 := by
        rw [← hident, hxeq]; ring
      have hgt0 : (0 : ℝ) < ((k.val : ℝ) - (i.val : ℝ)) * ((j.val : ℝ) - (k.val : ℝ)) *
          ((j.val : ℝ) - (i.val : ℝ)) / 100000000 :=
        div_pos (mul_pos (mul_pos (sub_pos.mpr hik) (sub_pos.mpr hkj)) hpos) (by norm_num)
      linarith
  cases u with
  | bot i j =>
    cases v with
    | top i' j' =>
      simp only [k5CordReebGraph, k5CordAdj] at hadj
      rcases hadj with ⟨rfl, rfl⟩
      have hlt : k5CordHeight (.bot i j) < k5CordHeight (.top i j) := by
        simp only [k5CordHeight]; exact_mod_cast (by have := i.isLt; have := j.isLt; omega)
      simp only [ReebGraph.lo_eq_min, ReebGraph.hi_eq_max, k5CordReebGraph, min_eq_left hlt.le,
        max_eq_right hlt.le] at hlo hhi
      simp only [k5CordReebGraph, linearInterp_eq,
        show k5CordXPos (.top i j) = k5CordXPos (.bot i j) from rfl,
        sub_self, mul_zero, add_zero] at hx
      exact hvert_case i j hlo hhi hx
    | bot _ _ | mid _ | cord _ => simp only [k5CordReebGraph, k5CordAdj] at hadj
  | mid i =>
    cases v with
    | cord i' =>
      simp only [k5CordReebGraph, k5CordAdj] at hadj
      rcases hadj with rfl
      have hlt : k5CordHeight (.mid i) < k5CordHeight (.cord i) := by
        simp only [k5CordHeight]; exact_mod_cast (by omega)
      simp only [ReebGraph.lo_eq_min, ReebGraph.hi_eq_max, k5CordReebGraph, min_eq_left hlt.le,
        max_eq_right hlt.le] at hlo hhi
      exact hcord_edge_case i hlo hhi hx
    | bot _ _ | mid _ | top _ _ => simp only [k5CordReebGraph, k5CordAdj] at hadj
  | cord i =>
    cases v with
    | mid i' =>
      simp only [k5CordReebGraph, k5CordAdj] at hadj
      rcases hadj with rfl
      have hlt : k5CordHeight (.mid i) < k5CordHeight (.cord i) := by
        simp only [k5CordHeight]; exact_mod_cast (by omega)
      simp only [ReebGraph.lo_eq_min, ReebGraph.hi_eq_max, k5CordReebGraph, min_eq_right hlt.le,
        max_eq_left hlt.le] at hlo hhi
      change linearInterp (k5CordXPos (.cord i)) (k5CordHeight (.cord i))
        (k5CordXPos (.mid i)) (k5CordHeight (.mid i)) (k5CordHeight w) = k5CordXPos w at hx
      rw [linearInterp_symm hlt.ne] at hx
      exact hcord_edge_case i hlo hhi hx
    | cord j =>
      simp only [k5CordReebGraph, k5CordAdj] at hadj
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hadj) with hlt_v | hgt_v
      · have hlt : k5CordHeight (.cord i) < k5CordHeight (.cord j) := by
          simp only [k5CordHeight]; exact_mod_cast (by omega)
        simp only [ReebGraph.lo_eq_min, ReebGraph.hi_eq_max, k5CordReebGraph, min_eq_left hlt.le,
          max_eq_right hlt.le] at hlo hhi
        exact hk5_edge_case i j hlt_v hlo hhi hx
      · have hlt : k5CordHeight (.cord j) < k5CordHeight (.cord i) := by
          simp only [k5CordHeight]; exact_mod_cast (by omega)
        simp only [ReebGraph.lo_eq_min, ReebGraph.hi_eq_max, k5CordReebGraph, min_eq_right hlt.le,
          max_eq_left hlt.le] at hlo hhi
        change linearInterp (k5CordXPos (.cord i)) (k5CordHeight (.cord i))
          (k5CordXPos (.cord j)) (k5CordHeight (.cord j)) (k5CordHeight w) = k5CordXPos w at hx
        rw [linearInterp_symm hlt.ne] at hx
        exact hk5_edge_case j i hgt_v hlo hhi hx
    | bot _ _ | top _ _ => simp only [k5CordReebGraph, k5CordAdj] at hadj
  | top i j =>
    cases v with
    | bot i' j' =>
      simp only [k5CordReebGraph, k5CordAdj] at hadj
      rcases hadj with ⟨rfl, rfl⟩
      have hlt : k5CordHeight (.bot i j) < k5CordHeight (.top i j) := by
        simp only [k5CordHeight]; exact_mod_cast (by have := i.isLt; have := j.isLt; omega)
      simp only [ReebGraph.lo_eq_min, ReebGraph.hi_eq_max, k5CordReebGraph, min_eq_right hlt.le,
        max_eq_left hlt.le] at hlo hhi
      simp only [k5CordReebGraph, linearInterp_eq,
        show k5CordXPos (.top i j) = k5CordXPos (.bot i j) from rfl,
        sub_self, mul_zero, add_zero] at hx
      exact hvert_case i j hlo hhi hx
    | mid _ | cord _ | top _ _ => simp only [k5CordReebGraph, k5CordAdj] at hadj

private noncomputable def k5CordDrawing : ReebDrawing k5CordReebGraph :=
  ReebDrawing.ofStraightLine k5CordReebGraph k5CordXPos k5CordXPos_inj k5CordXPos_avoid

private theorem k5CordDrawing_uniq :
    ∀ p y₁ y₂, k5CordDrawing.EdgeCrossesAt p y₁ → k5CordDrawing.EdgeCrossesAt p y₂ →
      y₁ = y₂ := by
  let xPos := k5CordXPos
  have havoid := k5CordXPos_avoid
  intro p y₁ y₂ h1 h2
  rw [ReebDrawing.edgeCrossesAt_iff] at h1
  obtain ⟨u₁, v₁, u₂, v₂, ha₁, ha₂, rfl, hne, hlo₁, hhi₁, hlo₂, hhi₂, hx₁⟩ := h1
  have h2' := (k5CordDrawing.edgeCrossesAt_mk_iff ha₁ ha₂ y₂).mp h2
  rw [k5CordDrawing, ReebDrawing.ofStraightLine_xEdge, ReebDrawing.ofStraightLine_xEdge] at hx₁ h2'
  by_contra hne_y
  have hlo1' : k5CordReebGraph.lo u₁ v₁ < y₂ := h2'.2.1
  have hhi1' : y₂ < k5CordReebGraph.hi u₁ v₁ := h2'.2.2.1
  have hlo2' : k5CordReebGraph.lo u₂ v₂ < y₂ := h2'.2.2.2.1
  have hhi2' : y₂ < k5CordReebGraph.hi u₂ v₂ := h2'.2.2.2.2.1
  have hx₂ : linearInterp (xPos u₁) (k5CordReebGraph.height u₁)
      (xPos v₁) (k5CordReebGraph.height v₁) y₂ =
      linearInterp (xPos u₂) (k5CordReebGraph.height u₂)
      (xPos v₂) (k5CordReebGraph.height v₂) y₂ := h2'.2.2.2.2.2
  have hcoinc : ∀ y : ℝ,
      linearInterp (xPos u₁) (k5CordReebGraph.height u₁)
        (xPos v₁) (k5CordReebGraph.height v₁) y =
      linearInterp (xPos u₂) (k5CordReebGraph.height u₂)
        (xPos v₂) (k5CordReebGraph.height v₂) y := by
    have hm : (xPos v₁ - xPos u₁) / (k5CordReebGraph.height v₁ - k5CordReebGraph.height u₁) =
        (xPos v₂ - xPos u₂) / (k5CordReebGraph.height v₂ - k5CordReebGraph.height u₂) := by
      simp only [linearInterp_eq] at hx₁ hx₂
      have hsub : (y₁ - y₂) *
          ((xPos v₁ - xPos u₁) / (k5CordReebGraph.height v₁ - k5CordReebGraph.height u₁) -
          (xPos v₂ - xPos u₂) / (k5CordReebGraph.height v₂ - k5CordReebGraph.height u₂)) = 0 := by
        have : (y₁ - k5CordReebGraph.height u₁) /
            (k5CordReebGraph.height v₁ - k5CordReebGraph.height u₁) * (xPos v₁ - xPos u₁) -
            (y₂ - k5CordReebGraph.height u₁) /
            (k5CordReebGraph.height v₁ - k5CordReebGraph.height u₁) * (xPos v₁ - xPos u₁) =
            (y₁ - y₂) * ((xPos v₁ - xPos u₁) /
            (k5CordReebGraph.height v₁ - k5CordReebGraph.height u₁)) := by ring
        have : (y₁ - k5CordReebGraph.height u₂) /
            (k5CordReebGraph.height v₂ - k5CordReebGraph.height u₂) * (xPos v₂ - xPos u₂) -
            (y₂ - k5CordReebGraph.height u₂) /
            (k5CordReebGraph.height v₂ - k5CordReebGraph.height u₂) * (xPos v₂ - xPos u₂) =
            (y₁ - y₂) * ((xPos v₂ - xPos u₂) /
            (k5CordReebGraph.height v₂ - k5CordReebGraph.height u₂)) := by ring
        linarith
      rcases mul_eq_zero.mp hsub with h0 | h0
      · exact absurd (sub_eq_zero.mp h0) hne_y
      · exact sub_eq_zero.mp h0
    intro y
    simp only [linearInterp_eq] at hx₁ ⊢
    have hA : (y - k5CordReebGraph.height u₁) /
        (k5CordReebGraph.height v₁ - k5CordReebGraph.height u₁) * (xPos v₁ - xPos u₁) -
        (y₁ - k5CordReebGraph.height u₁) /
        (k5CordReebGraph.height v₁ - k5CordReebGraph.height u₁) * (xPos v₁ - xPos u₁) =
        (y - y₁) * ((xPos v₁ - xPos u₁) /
        (k5CordReebGraph.height v₁ - k5CordReebGraph.height u₁)) := by ring
    have hB : (y - k5CordReebGraph.height u₂) /
        (k5CordReebGraph.height v₂ - k5CordReebGraph.height u₂) * (xPos v₂ - xPos u₂) -
        (y₁ - k5CordReebGraph.height u₂) /
        (k5CordReebGraph.height v₂ - k5CordReebGraph.height u₂) * (xPos v₂ - xPos u₂) =
        (y - y₁) * ((xPos v₂ - xPos u₂) /
        (k5CordReebGraph.height v₂ - k5CordReebGraph.height u₂)) := by ring
    rw [hm] at hA; linarith
  have hhi_ne : k5CordReebGraph.hi u₁ v₁ ≠ k5CordReebGraph.hi u₂ v₂ ∨
      k5CordReebGraph.lo u₁ v₁ ≠ k5CordReebGraph.lo u₂ v₂ := by
    by_contra hboth; push Not at hboth
    apply hne
    have h12 : k5CordReebGraph.height u₁ = k5CordReebGraph.height u₂ ∧
        k5CordReebGraph.height v₁ = k5CordReebGraph.height v₂ ∨
        k5CordReebGraph.height u₁ = k5CordReebGraph.height v₂ ∧
        k5CordReebGraph.height v₁ = k5CordReebGraph.height u₂ := by
      simp only [ReebGraph.lo_eq_min, ReebGraph.hi_eq_max] at hboth
      rcases le_total (k5CordReebGraph.height u₁) (k5CordReebGraph.height v₁) with hle1 | hle1 <;>
        rcases le_total (k5CordReebGraph.height u₂) (k5CordReebGraph.height v₂) with hle2 | hle2
      · rw [min_eq_left hle1, min_eq_left hle2, max_eq_right hle1, max_eq_right hle2] at hboth
        exact Or.inl hboth.symm
      · rw [min_eq_left hle1, min_eq_right hle2, max_eq_right hle1, max_eq_left hle2] at hboth
        exact Or.inr hboth.symm
      · rw [min_eq_right hle1, min_eq_left hle2, max_eq_left hle1, max_eq_right hle2] at hboth
        exact Or.inr ⟨hboth.1, hboth.2⟩
      · rw [min_eq_right hle1, min_eq_right hle2, max_eq_left hle1, max_eq_left hle2] at hboth
        exact Or.inl ⟨hboth.1, hboth.2⟩
    rcases h12 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [Sym2.eq_iff]; exact Or.inl ⟨k5CordHeight_inj ha, k5CordHeight_inj hb⟩
    · rw [Sym2.eq_iff]; exact Or.inr ⟨k5CordHeight_inj ha, k5CordHeight_inj hb⟩
  have hkill_end : ∀ {a b c d : K5CordVert},
      k5CordReebGraph.graph.Adj a b → k5CordReebGraph.graph.Adj c d →
      (∀ y, linearInterp (xPos a) (k5CordReebGraph.height a)
        (xPos b) (k5CordReebGraph.height b) y =
        linearInterp (xPos c) (k5CordReebGraph.height c)
        (xPos d) (k5CordReebGraph.height d) y) →
      (k5CordReebGraph.lo a b < k5CordReebGraph.height c ∧
        k5CordReebGraph.height c < k5CordReebGraph.hi a b) ∨
      (k5CordReebGraph.lo a b < k5CordReebGraph.height d ∧
        k5CordReebGraph.height d < k5CordReebGraph.hi a b) → False := by
    intro a b c d hab hcd heq hor
    rcases hor with ⟨hl, hh⟩ | ⟨hl, hh⟩
    · exact havoid hab c hl hh (by rw [heq, linearInterp_left])
    · exact havoid hab d hl hh
        (by rw [heq, linearInterp_right (k5CordReebGraph.height_ne_of_adj hcd)])
  rcases hhi_ne with hhi_ne | hlo_ne
  · rcases lt_or_gt_of_ne hhi_ne with hlt | hgt
    · have hhi1_gt : k5CordReebGraph.lo u₂ v₂ < k5CordReebGraph.hi u₁ v₁ := lt_trans hlo₂ hhi₁
      have hor : (k5CordReebGraph.lo u₂ v₂ < k5CordReebGraph.height u₁ ∧
          k5CordReebGraph.height u₁ < k5CordReebGraph.hi u₂ v₂) ∨
          (k5CordReebGraph.lo u₂ v₂ < k5CordReebGraph.height v₁ ∧
          k5CordReebGraph.height v₁ < k5CordReebGraph.hi u₂ v₂) := by
        rcases le_total (k5CordReebGraph.height u₁) (k5CordReebGraph.height v₁) with h | h
        · right; rw [ReebGraph.hi_eq_right h] at hhi1_gt hlt; exact ⟨hhi1_gt, hlt⟩
        · left; rw [ReebGraph.hi_eq_left h] at hhi1_gt hlt; exact ⟨hhi1_gt, hlt⟩
      exact hkill_end ha₂ ha₁ (fun y ↦ (hcoinc y).symm) hor
    · have hhi2_gt : k5CordReebGraph.lo u₁ v₁ < k5CordReebGraph.hi u₂ v₂ := lt_trans hlo₁ hhi₂
      have hor : (k5CordReebGraph.lo u₁ v₁ < k5CordReebGraph.height u₂ ∧
          k5CordReebGraph.height u₂ < k5CordReebGraph.hi u₁ v₁) ∨
          (k5CordReebGraph.lo u₁ v₁ < k5CordReebGraph.height v₂ ∧
          k5CordReebGraph.height v₂ < k5CordReebGraph.hi u₁ v₁) := by
        rcases le_total (k5CordReebGraph.height u₂) (k5CordReebGraph.height v₂) with h | h
        · right; rw [ReebGraph.hi_eq_right h] at hhi2_gt hgt; exact ⟨hhi2_gt, hgt⟩
        · left; rw [ReebGraph.hi_eq_left h] at hhi2_gt hgt; exact ⟨hhi2_gt, hgt⟩
      exact hkill_end ha₁ ha₂ hcoinc hor
  · rcases lt_or_gt_of_ne hlo_ne with hlt | hgt
    · have hlo2_lt : k5CordReebGraph.lo u₂ v₂ < k5CordReebGraph.hi u₁ v₁ := lt_trans hlo₂ hhi₁
      have hor : (k5CordReebGraph.lo u₁ v₁ < k5CordReebGraph.height u₂ ∧
          k5CordReebGraph.height u₂ < k5CordReebGraph.hi u₁ v₁) ∨
          (k5CordReebGraph.lo u₁ v₁ < k5CordReebGraph.height v₂ ∧
          k5CordReebGraph.height v₂ < k5CordReebGraph.hi u₁ v₁) := by
        rcases le_total (k5CordReebGraph.height u₂) (k5CordReebGraph.height v₂) with h | h
        · left; rw [ReebGraph.lo_eq_left h] at hlt hlo2_lt; exact ⟨hlt, hlo2_lt⟩
        · right; rw [ReebGraph.lo_eq_right h] at hlt hlo2_lt; exact ⟨hlt, hlo2_lt⟩
      exact hkill_end ha₁ ha₂ hcoinc hor
    · have hlo1_lt : k5CordReebGraph.lo u₁ v₁ < k5CordReebGraph.hi u₂ v₂ := lt_trans hlo₁ hhi₂
      have hor : (k5CordReebGraph.lo u₂ v₂ < k5CordReebGraph.height u₁ ∧
          k5CordReebGraph.height u₁ < k5CordReebGraph.hi u₂ v₂) ∨
          (k5CordReebGraph.lo u₂ v₂ < k5CordReebGraph.height v₁ ∧
          k5CordReebGraph.height v₁ < k5CordReebGraph.hi u₂ v₂) := by
        rcases le_total (k5CordReebGraph.height u₁) (k5CordReebGraph.height v₁) with h | h
        · left; rw [ReebGraph.lo_eq_left h] at hgt hlo1_lt; exact ⟨hgt, hlo1_lt⟩
        · right; rw [ReebGraph.lo_eq_right h] at hgt hlo1_lt; exact ⟨hgt, hlo1_lt⟩
      exact hkill_end ha₂ ha₁ (fun y ↦ (hcoinc y).symm) hor

private def k5CordK5Edges : Finset (Sym2 K5CordVert) :=
  (((Finset.univ : Finset (Fin 5)) ×ˢ (Finset.univ : Finset (Fin 5))).filter
    fun p ↦ p.1.val < p.2.val).image fun p ↦ s(K5CordVert.cord p.1, K5CordVert.cord p.2)

private def k5CordNonVertSmall : Finset (Sym2 K5CordVert) :=
  ((Finset.univ : Finset (Fin 5)).image fun i ↦ s(K5CordVert.mid i, K5CordVert.cord i)) ∪
    k5CordK5Edges

private def k5CordS_nv : Finset (Sym2 (Sym2 K5CordVert)) :=
  (k5CordNonVertSmall ×ˢ k5CordNonVertSmall).image fun q ↦ s(q.1, q.2)

private def k5CordS_cv : Finset (Sym2 (Sym2 K5CordVert)) :=
  (((Finset.univ : Finset (Fin 5)) ×ˢ
    ((Finset.univ : Finset (Fin 5)) ×ˢ (Finset.univ : Finset (Fin 100)))).filter fun t ↦
      let i := t.1; let i' := t.2.1; let j' := t.2.2
      (i.val = 0 ∧ ((i'.val = 0 ∧ 50 ≤ j'.val) ∨ i'.val = 1 ∨ (i'.val = 2 ∧ j'.val < 50))) ∨
      (i.val = 1 ∧ ((i'.val = 1 ∧ 50 ≤ j'.val) ∨ (i'.val = 2 ∧ j'.val < 50))) ∨
      (i.val = 3 ∧ ((i'.val = 2 ∧ 50 ≤ j'.val) ∨ (i'.val = 3 ∧ j'.val < 50))) ∨
      (i.val = 4 ∧ ((i'.val = 2 ∧ 50 ≤ j'.val) ∨ i'.val = 3 ∨ (i'.val = 4 ∧ j'.val < 50)))).image
    fun t ↦ s(s(K5CordVert.mid t.1, K5CordVert.cord t.1),
      s(K5CordVert.bot t.2.1 t.2.2, K5CordVert.top t.2.1 t.2.2))

private theorem k5CordDrawing_pairCrossingSet_sub :
    k5CordDrawing.pairCrossingSet ⊆ ↑(k5CordS_cv ∪ k5CordS_nv) := by
  intro p hp
  rw [Finset.mem_coe, Finset.mem_union]
  rw [ReebDrawing.mem_pairCrossingSet_iff, ReebDrawing.edgePairCrosses_iff] at hp
  obtain ⟨y, hy⟩ := hp
  rw [ReebDrawing.edgeCrossesAt_iff] at hy
  obtain ⟨u₁, v₁, u₂, v₂, ha₁, ha₂, rfl, hne, hlo₁, hhi₁, hlo₂, hhi₂, hx⟩ := hy
  rw [k5CordDrawing, ReebDrawing.ofStraightLine_xEdge, ReebDrawing.ofStraightLine_xEdge] at hx
  -- Helper: if edge `e` is non-vertical, it lies in `k5CordNonVertSmall`.
  have hmem_nv : ∀ {a b : K5CordVert}, k5CordReebGraph.graph.Adj a b →
      (∀ i j, s(a, b) ≠ s(K5CordVert.bot i j, K5CordVert.top i j)) →
      s(a, b) ∈ k5CordNonVertSmall := by
    intro a b hab hnotv
    cases a <;> cases b <;> simp only [k5CordReebGraph, k5CordAdj] at hab
    · rcases hab with ⟨rfl, rfl⟩; exact absurd rfl (hnotv _ _)
    · rcases hab with rfl
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
    · rcases hab with rfl
      exact Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, Sym2.eq_swap⟩)
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(_, _), by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
            true_and]; exact hlt, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(_, _), by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
            true_and]; exact hgt, Sym2.eq_swap⟩)
    · rcases hab with ⟨rfl, rfl⟩; exact absurd Sym2.eq_swap (hnotv _ _)
  -- Helper: vertical edge `bot i' j' — top i' j'` crossing `mid i — cord i` lies in `k5CordS_cv`.
  have hcv_mem : ∀ (i i' : Fin 5) (j' : Fin 100),
      k5CordHeight (.mid i) < y → y < k5CordHeight (.cord i) →
      linearInterp (k5CordXPos (.mid i)) (k5CordHeight (.mid i))
        (k5CordXPos (.cord i)) (k5CordHeight (.cord i)) y = k5CordXPos (.bot i' j') →
      s(s(K5CordVert.mid i, K5CordVert.cord i),
        s(K5CordVert.bot i' j', K5CordVert.top i' j')) ∈ k5CordS_cv := by
    intro i i' j' h1 h2 hxe
    have hlt_h : k5CordHeight (.mid i) < k5CordHeight (.cord i) := by
      simp only [k5CordHeight]; exact_mod_cast (by omega)
    have hc := k5CordXPos_cord_bounds i
    have hmid_eq : k5CordXPos (.mid i) = (1000 * i.val + 100 : ℕ) := rfl
    have hbet : min (k5CordXPos (.mid i)) (k5CordXPos (.cord i)) < k5CordXPos (.bot i' j') ∧
        k5CordXPos (.bot i' j') < max (k5CordXPos (.mid i)) (k5CordXPos (.cord i)) := by
      rcases lt_or_gt_of_ne (show k5CordXPos (.mid i) ≠ k5CordXPos (.cord i) by
        intro h; rw [hmid_eq] at h
        have hlt1 : (2100 : ℝ) < ((1000 * i.val + 100 : ℕ) : ℝ) := by linarith [hc.1]
        have hlt2 : ((1000 * i.val + 100 : ℕ) : ℝ) < (2101 : ℝ) := by linarith [hc.2]
        have : 2100 < 1000 * i.val + 100 := by exact_mod_cast hlt1
        have : 1000 * i.val + 100 < 2101 := by exact_mod_cast hlt2
        omega) with hltX | hgtX
      · have hb := (linearInterp_between_unsorted hlt_h.ne
          (by rw [min_eq_left hlt_h.le]; exact h1)
          (by rw [max_eq_right hlt_h.le]; exact h2)).1 hltX
        rw [hxe] at hb; rw [min_eq_left hltX.le, max_eq_right hltX.le]; exact hb
      · have hb := (linearInterp_between_unsorted hlt_h.ne
          (by rw [min_eq_left hlt_h.le]; exact h1)
          (by rw [max_eq_right hlt_h.le]; exact h2)).2 hgtX
        rw [hxe] at hb; rw [min_eq_right hgtX.le, max_eq_left hgtX.le]; exact hb
    refine Finset.mem_image.mpr ⟨(i, (i', j')), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    rw [hmid_eq] at hbet
    obtain ⟨m, hm⟩ := k5CordXPos_bot_int i' j'
    have hmx : k5CordXPos (.bot i' j') = (m : ℝ) := hm
    rw [hmx] at hbet
    have hm_def : (j'.val < 50 ∧ m = 1000 * i'.val + 2 * j'.val) ∨
        (50 ≤ j'.val ∧ m = 1000 * i'.val + 2 * j'.val + 2) := by
      simp only [k5CordXPos] at hm
      split_ifs at hm with hj'
      · exact Or.inl ⟨hj', by exact_mod_cast hm.symm⟩
      · exact Or.inr ⟨by omega, by exact_mod_cast hm.symm⟩
    have hi_lt := i.isLt; have hi'_lt := i'.isLt; have hj'_lt := j'.isLt
    have hcase_i : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 := by omega
    rcases hcase_i with hi0 | hi1 | hi2 | hi3 | hi4
    · rw [hi0] at hbet
      have h1' : 100 < m := by
        have : (100 : ℝ) < (m : ℝ) := lt_of_le_of_lt (by norm_num; linarith) hbet.1
        exact_mod_cast this
      have h2' : m < 2101 := by
        have : (m : ℝ) < (2101 : ℝ) := lt_of_lt_of_le hbet.2 (max_le (by norm_num) hc.2.le)
        exact_mod_cast this
      left; refine ⟨hi0, ?_⟩
      rcases hm_def with ⟨hj, rfl⟩ | ⟨hj, rfl⟩ <;> omega
    · rw [hi1] at hbet
      have h1' : 1100 < m := by
        have : (1100 : ℝ) < (m : ℝ) := lt_of_le_of_lt (by norm_num; linarith) hbet.1
        exact_mod_cast this
      have h2' : m < 2101 := by
        have : (m : ℝ) < (2101 : ℝ) := lt_of_lt_of_le hbet.2 (max_le (by norm_num) hc.2.le)
        exact_mod_cast this
      right; left; refine ⟨hi1, ?_⟩
      rcases hm_def with ⟨hj, rfl⟩ | ⟨hj, rfl⟩ <;> omega
    · exfalso
      rw [hi2] at hbet
      have h1' : 2100 < m := by
        have : (2100 : ℝ) < (m : ℝ) := lt_of_le_of_lt (le_min (by norm_num) hc.1.le) hbet.1
        exact_mod_cast this
      have h2' : m < 2101 := by
        have : (m : ℝ) < (2101 : ℝ) := lt_of_lt_of_le hbet.2 (max_le (by norm_num) hc.2.le)
        exact_mod_cast this
      omega
    · rw [hi3] at hbet
      have h1' : 2100 < m := by
        have : (2100 : ℝ) < (m : ℝ) := lt_of_le_of_lt (le_min (by norm_num) hc.1.le) hbet.1
        exact_mod_cast this
      have h2' : m < 3100 := by
        have : (m : ℝ) < (3100 : ℝ) := lt_of_lt_of_le hbet.2 (max_le (by norm_num) (by linarith))
        exact_mod_cast this
      right; right; left; refine ⟨hi3, ?_⟩
      rcases hm_def with ⟨hj, rfl⟩ | ⟨hj, rfl⟩ <;> omega
    · rw [hi4] at hbet
      have h1' : 2100 < m := by
        have : (2100 : ℝ) < (m : ℝ) := lt_of_le_of_lt (le_min (by norm_num) hc.1.le) hbet.1
        exact_mod_cast this
      have h2' : m < 4100 := by
        have : (m : ℝ) < (4100 : ℝ) := lt_of_lt_of_le hbet.2 (max_le (by norm_num) (by linarith))
        exact_mod_cast this
      right; right; right; refine ⟨hi4, ?_⟩
      rcases hm_def with ⟨hj, rfl⟩ | ⟨hj, rfl⟩ <;> omega
  -- Helper: vertical edge cannot cross a `K_5` edge `cord a — cord b`.
  have hno_k5_vert : ∀ (a b i' : Fin 5) (j' : Fin 100), a ≠ b →
      k5CordReebGraph.lo (.cord a) (.cord b) < y → y < k5CordReebGraph.hi (.cord a) (.cord b) →
      linearInterp (k5CordXPos (.cord a)) (k5CordHeight (.cord a))
        (k5CordXPos (.cord b)) (k5CordHeight (.cord b)) y = k5CordXPos (.bot i' j') → False := by
    intro a b i' j' hab hl hh hxe
    have ha := k5CordXPos_cord_bounds a; have hb := k5CordXPos_cord_bounds b
    have hne_h : k5CordHeight (.cord a) ≠ k5CordHeight (.cord b) := fun h ↦
      hab (by cases k5CordHeight_inj h; rfl)
    obtain ⟨m, hm⟩ := k5CordXPos_bot_int i' j'
    rw [hm] at hxe
    have hbet : (2100 : ℝ) < (m : ℝ) ∧ (m : ℝ) < (2101 : ℝ) := by
      rcases lt_trichotomy (k5CordXPos (.cord a)) (k5CordXPos (.cord b)) with hlt | heq | hgt
      · have hb' := (linearInterp_between_unsorted hne_h hl hh).1 hlt
        rw [hxe] at hb'; exact ⟨lt_trans ha.1 hb'.1, lt_trans hb'.2 hb.2⟩
      · rw [heq] at hxe
        simp only [linearInterp_eq, sub_self, mul_zero, add_zero] at hxe
        rw [← hxe]; exact hb
      · have hb' := (linearInterp_between_unsorted hne_h hl hh).2 hgt
        rw [hxe] at hb'; exact ⟨lt_trans hb.1 hb'.1, lt_trans hb'.2 ha.2⟩
    have h1 : 2100 < m := by exact_mod_cast hbet.1
    have h2 : m < 2101 := by exact_mod_cast hbet.2
    omega
  -- Now split on whether `e₁` or `e₂` is a vertical bundle edge!
  by_cases hv1 : ∃ i' j', s(u₁, v₁) = s(K5CordVert.bot i' j', K5CordVert.top i' j')
  · rcases hv1 with ⟨i', j', he1⟩
    have hx1 : linearInterp (k5CordXPos u₁) (k5CordReebGraph.height u₁)
        (k5CordXPos v₁) (k5CordReebGraph.height v₁) y = k5CordXPos (.bot i' j') := by
      rcases Sym2.eq_iff.mp he1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [linearInterp_eq, show k5CordXPos (.top i' j') = k5CordXPos (.bot i' j') from rfl]
      · simp [linearInterp_eq, show k5CordXPos (.top i' j') = k5CordXPos (.bot i' j') from rfl]
    rw [hx1] at hx
    have hbot_inj : ∀ (i₁ : Fin 5) (j₁ : Fin 100) (i₂ : Fin 5) (j₂ : Fin 100),
        k5CordXPos (.bot i₁ j₁) = k5CordXPos (.bot i₂ j₂) → i₁ = i₂ ∧ j₁ = j₂ := by
      intro i₁ j₁ i₂ j₂ h
      simp only [k5CordXPos] at h
      split_ifs at h
      · have : 1000 * i₁.val + 2 * j₁.val = 1000 * i₂.val + 2 * j₂.val := Nat.cast_injective h
        exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
      · have : 1000 * i₁.val + 2 * j₁.val = 1000 * i₂.val + 2 * j₂.val + 2 :=
          Nat.cast_injective h
        have := j₁.isLt; have := j₂.isLt; omega
      · have : 1000 * i₁.val + 2 * j₁.val + 2 = 1000 * i₂.val + 2 * j₂.val :=
          Nat.cast_injective h
        have := j₁.isLt; have := j₂.isLt; omega
      · have : 1000 * i₁.val + 2 * j₁.val + 2 = 1000 * i₂.val + 2 * j₂.val + 2 :=
          Nat.cast_injective h
        have := j₁.isLt; have := j₂.isLt
        exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    cases u₂ <;> cases v₂ <;> simp only [k5CordReebGraph, k5CordAdj] at ha₂
    · rcases ha₂ with ⟨rfl, rfl⟩
      exfalso
      simp only [linearInterp_eq, show k5CordXPos (.top _ _) = k5CordXPos (.bot _ _) from rfl,
        sub_self, mul_zero, add_zero] at hx
      obtain ⟨rfl, rfl⟩ := hbot_inj _ _ _ _ hx
      exact hne he1
    · rcases ha₂ with rfl
      rename_i i₂
      have hlt : k5CordHeight (.mid i₂) < k5CordHeight (.cord i₂) := by
        simp only [k5CordHeight]; exact_mod_cast (by omega)
      simp only [ReebGraph.lo_eq_min, ReebGraph.hi_eq_max, k5CordReebGraph, min_eq_left hlt.le,
        max_eq_right hlt.le] at hlo₂ hhi₂
      left; rw [he1, Sym2.eq_swap]; exact hcv_mem i₂ i' j' hlo₂ hhi₂ hx.symm
    · rcases ha₂ with rfl
      rename_i i₂
      have hlt : k5CordHeight (.mid i₂) < k5CordHeight (.cord i₂) := by
        simp only [k5CordHeight]; exact_mod_cast (by omega)
      simp only [ReebGraph.lo_eq_min, ReebGraph.hi_eq_max, k5CordReebGraph, min_eq_right hlt.le,
        max_eq_left hlt.le] at hlo₂ hhi₂
      have hx' := hx.symm
      change linearInterp (k5CordXPos (.cord i₂)) (k5CordHeight (.cord i₂))
        (k5CordXPos (.mid i₂)) (k5CordHeight (.mid i₂)) y = k5CordXPos (.bot i' j') at hx'
      rw [linearInterp_symm hlt.ne] at hx'
      left; rw [he1, Sym2.eq_swap, show s(K5CordVert.cord i₂, K5CordVert.mid i₂) =
        s(K5CordVert.mid i₂, K5CordVert.cord i₂) from Sym2.eq_swap]
      exact hcv_mem i₂ i' j' hlo₂ hhi₂ hx'
    · exact absurd (hno_k5_vert _ _ i' j' ha₂ hlo₂ hhi₂ hx.symm) id
    · rcases ha₂ with ⟨rfl, rfl⟩
      exfalso
      simp only [linearInterp_eq, show k5CordXPos (.top _ _) = k5CordXPos (.bot _ _) from rfl,
        sub_self, mul_zero, add_zero] at hx
      obtain ⟨rfl, rfl⟩ := hbot_inj _ _ _ _ hx
      exact hne (he1.trans Sym2.eq_swap)
  · by_cases hv2 : ∃ i' j', s(u₂, v₂) = s(K5CordVert.bot i' j', K5CordVert.top i' j')
    · rcases hv2 with ⟨i', j', he2⟩
      have hx2 : linearInterp (k5CordXPos u₂) (k5CordReebGraph.height u₂)
          (k5CordXPos v₂) (k5CordReebGraph.height v₂) y = k5CordXPos (.bot i' j') := by
        rcases Sym2.eq_iff.mp he2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [linearInterp_eq, show k5CordXPos (.top i' j') = k5CordXPos (.bot i' j') from rfl]
        · simp [linearInterp_eq, show k5CordXPos (.top i' j') = k5CordXPos (.bot i' j') from rfl]
      rw [hx2] at hx
      cases u₁ <;> cases v₁ <;> simp only [k5CordReebGraph, k5CordAdj] at ha₁
      · rcases ha₁ with ⟨rfl, rfl⟩; exact absurd ⟨_, _, rfl⟩ hv1
      · rcases ha₁ with rfl
        rename_i i₁
        have hlt : k5CordHeight (.mid i₁) < k5CordHeight (.cord i₁) := by
          simp only [k5CordHeight]; exact_mod_cast (by omega)
        simp only [ReebGraph.lo_eq_min, ReebGraph.hi_eq_max, k5CordReebGraph, min_eq_left hlt.le,
          max_eq_right hlt.le] at hlo₁ hhi₁
        left; rw [he2]; exact hcv_mem i₁ i' j' hlo₁ hhi₁ hx
      · rcases ha₁ with rfl
        rename_i i₁
        have hlt : k5CordHeight (.mid i₁) < k5CordHeight (.cord i₁) := by
          simp only [k5CordHeight]; exact_mod_cast (by omega)
        simp only [ReebGraph.lo_eq_min, ReebGraph.hi_eq_max, k5CordReebGraph, min_eq_right hlt.le,
          max_eq_left hlt.le] at hlo₁ hhi₁
        change linearInterp (k5CordXPos (.cord i₁)) (k5CordHeight (.cord i₁))
          (k5CordXPos (.mid i₁)) (k5CordHeight (.mid i₁)) y = k5CordXPos (.bot i' j') at hx
        rw [linearInterp_symm hlt.ne] at hx
        left; rw [he2, show s(K5CordVert.cord i₁, K5CordVert.mid i₁) =
          s(K5CordVert.mid i₁, K5CordVert.cord i₁) from Sym2.eq_swap]
        exact hcv_mem i₁ i' j' hlo₁ hhi₁ hx
      · exact absurd (hno_k5_vert _ _ i' j' ha₁ hlo₁ hhi₁ hx) id
      · rcases ha₁ with ⟨rfl, rfl⟩; exact absurd ⟨_, _, Sym2.eq_swap⟩ hv1
    · right
      push Not at hv1 hv2
      exact Finset.mem_image.mpr ⟨(s(u₁, v₁), s(u₂, v₂)),
        Finset.mem_product.mpr ⟨hmem_nv ha₁ hv1, hmem_nv ha₂ hv2⟩, rfl⟩

private theorem k5CordS_nv_card_le : k5CordS_nv.card ≤ 225 := by
  have hk5_le : k5CordK5Edges.card ≤ 10 := by
    calc k5CordK5Edges.card
        ≤ (((Finset.univ : Finset (Fin 5)) ×ˢ (Finset.univ : Finset (Fin 5))).filter
            fun p ↦ p.1.val < p.2.val).card := Finset.card_image_le
      _ = 10 := by decide
  have hns_le : k5CordNonVertSmall.card ≤ 15 := by
    calc k5CordNonVertSmall.card
        ≤ ((Finset.univ : Finset (Fin 5)).image
            fun i ↦ s(K5CordVert.mid i, K5CordVert.cord i)).card + k5CordK5Edges.card :=
          Finset.card_union_le _ _
      _ ≤ 5 + 10 := Nat.add_le_add (Finset.card_image_le.trans (by simp)) hk5_le
      _ = 15 := by norm_num
  calc k5CordS_nv.card
      ≤ (k5CordNonVertSmall ×ˢ k5CordNonVertSmall).card := Finset.card_image_le
    _ = k5CordNonVertSmall.card * k5CordNonVertSmall.card := Finset.card_product _ _
    _ ≤ 15 * 15 := Nat.mul_le_mul hns_le hns_le
    _ = 225 := by norm_num

private theorem k5CordS_cv_card_le : k5CordS_cv.card ≤ 600 := by
  let Jlo : Finset (Fin 100) := (Finset.univ : Finset (Fin 100)).filter fun j ↦ j.val < 50
  let Jhi : Finset (Fin 100) := (Finset.univ : Finset (Fin 100)).filter fun j ↦ 50 ≤ j.val
  have hJlo : Jlo.card = 50 := by
    have hbij : Jlo.card = (Finset.range 50).card := by
      refine Finset.card_bij (fun j _ ↦ j.val) ?_ ?_ ?_
      · intro j hj; simp only [Jlo, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_range.mpr hj
      · intro j₁ _ j₂ _ h; exact Fin.ext h
      · intro x hx; rw [Finset.mem_range] at hx
        exact ⟨⟨x, by omega⟩, by simp [Jlo, hx], rfl⟩
    rw [hbij, Finset.card_range]
  have hJhi : Jhi.card = 50 := by
    have hbij : Jhi.card = (Finset.range 50).card := by
      refine Finset.card_bij (fun j _ ↦ j.val - 50) ?_ ?_ ?_
      · intro j hj; simp only [Jhi, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rw [Finset.mem_range]; have := j.isLt; omega
      · intro j₁ hj₁ j₂ hj₂ h
        simp only [Jhi, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        exact Fin.ext (by omega)
      · intro x hx; rw [Finset.mem_range] at hx
        exact ⟨⟨50 + x, by omega⟩, by simp [Jhi], by dsimp; omega⟩
    rw [hbij, Finset.card_range]
  let B (a b : Fin 5) (J : Finset (Fin 100)) : Finset (Fin 5 × (Fin 5 × Fin 100)) :=
    ({a} : Finset (Fin 5)) ×ˢ (({b} : Finset (Fin 5)) ×ˢ J)
  let U : Finset (Fin 5 × (Fin 5 × Fin 100)) :=
    B 0 0 Jhi ∪ B 0 1 Finset.univ ∪ B 0 2 Jlo ∪
    B 1 1 Jhi ∪ B 1 2 Jlo ∪
    B 3 2 Jhi ∪ B 3 3 Jlo ∪
    B 4 2 Jhi ∪ B 4 3 Finset.univ ∪ B 4 4 Jlo
  have hsubU : (((Finset.univ : Finset (Fin 5)) ×ˢ
      ((Finset.univ : Finset (Fin 5)) ×ˢ (Finset.univ : Finset (Fin 100)))).filter fun t ↦
        let i := t.1; let i' := t.2.1; let j' := t.2.2
        (i.val = 0 ∧ ((i'.val = 0 ∧ 50 ≤ j'.val) ∨ i'.val = 1 ∨ (i'.val = 2 ∧ j'.val < 50))) ∨
        (i.val = 1 ∧ ((i'.val = 1 ∧ 50 ≤ j'.val) ∨ (i'.val = 2 ∧ j'.val < 50))) ∨
        (i.val = 3 ∧ ((i'.val = 2 ∧ 50 ≤ j'.val) ∨ (i'.val = 3 ∧ j'.val < 50))) ∨
        (i.val = 4 ∧ ((i'.val = 2 ∧ 50 ≤ j'.val) ∨ i'.val = 3 ∨
          (i'.val = 4 ∧ j'.val < 50)))) ⊆ U := by
    intro ⟨i, i', j'⟩ ht
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at ht
    have hv3 : (3 : Fin 5).val = 3 := rfl
    have hv4 : (4 : Fin 5).val = 4 := rfl
    simp only [U, B, Jlo, Jhi, Finset.mem_union, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, Fin.val_zero, Fin.val_one,
      Fin.val_two, hv3, hv4]
    rcases ht with ⟨h0, ⟨h0', hj⟩ | h1' | ⟨h2', hj⟩⟩ |
      ⟨h1, ⟨h1', hj⟩ | ⟨h2', hj⟩⟩ |
      ⟨h3, ⟨h2', hj⟩ | ⟨h3', hj⟩⟩ |
      ⟨h4, ⟨h2', hj⟩ | h3' | ⟨h4', hj⟩⟩
    · simp [h0, h0', hj]
    · simp [h0, h1']
    · simp [h0, h2', hj]
    · simp [h1, h1', hj]
    · simp [h1, h2', hj]
    · simp [h3, h2', hj]
    · simp [h3, h3', hj]
    · simp [h4, h2', hj]
    · simp [h4, h3']
    · simp [h4, h4', hj]
  have hBcard : ∀ a b J, (B a b J).card = J.card := fun a b J ↦ by
    simp [B]
  have hUcard : U.card ≤ 600 := by
    have h1 := Finset.card_union_le (B 0 0 Jhi ∪ B 0 1 Finset.univ ∪ B 0 2 Jlo ∪
      B 1 1 Jhi ∪ B 1 2 Jlo ∪ B 3 2 Jhi ∪ B 3 3 Jlo ∪ B 4 2 Jhi ∪ B 4 3 Finset.univ)
      (B 4 4 Jlo)
    have h2 := Finset.card_union_le (B 0 0 Jhi ∪ B 0 1 Finset.univ ∪ B 0 2 Jlo ∪
      B 1 1 Jhi ∪ B 1 2 Jlo ∪ B 3 2 Jhi ∪ B 3 3 Jlo ∪ B 4 2 Jhi) (B 4 3 Finset.univ)
    have h3 := Finset.card_union_le (B 0 0 Jhi ∪ B 0 1 Finset.univ ∪ B 0 2 Jlo ∪
      B 1 1 Jhi ∪ B 1 2 Jlo ∪ B 3 2 Jhi ∪ B 3 3 Jlo) (B 4 2 Jhi)
    have h4 := Finset.card_union_le (B 0 0 Jhi ∪ B 0 1 Finset.univ ∪ B 0 2 Jlo ∪
      B 1 1 Jhi ∪ B 1 2 Jlo ∪ B 3 2 Jhi) (B 3 3 Jlo)
    have h5 := Finset.card_union_le (B 0 0 Jhi ∪ B 0 1 Finset.univ ∪ B 0 2 Jlo ∪
      B 1 1 Jhi ∪ B 1 2 Jlo) (B 3 2 Jhi)
    have h6 := Finset.card_union_le (B 0 0 Jhi ∪ B 0 1 Finset.univ ∪ B 0 2 Jlo ∪
      B 1 1 Jhi) (B 1 2 Jlo)
    have h7 := Finset.card_union_le (B 0 0 Jhi ∪ B 0 1 Finset.univ ∪ B 0 2 Jlo) (B 1 1 Jhi)
    have h8 := Finset.card_union_le (B 0 0 Jhi ∪ B 0 1 Finset.univ) (B 0 2 Jlo)
    have h9 := Finset.card_union_le (B 0 0 Jhi) (B 0 1 Finset.univ)
    simp only [hBcard, hJlo, hJhi, Finset.card_univ, Fintype.card_fin]
      at h1 h2 h3 h4 h5 h6 h7 h8 h9
    change (B 0 0 Jhi ∪ B 0 1 Finset.univ ∪ B 0 2 Jlo ∪
      B 1 1 Jhi ∪ B 1 2 Jlo ∪ B 3 2 Jhi ∪ B 3 3 Jlo ∪
      B 4 2 Jhi ∪ B 4 3 Finset.univ ∪ B 4 4 Jlo).card ≤ 600
    omega
  exact Finset.card_image_le.trans ((Finset.card_le_card hsubU).trans hUcard)

/-- **Case-1 Formalization Note counterexample (`main.tex:616-635`)**: for `G = K_5` (`|V| = 5`,
`|E| = 10`, `M = |E|^2 = 100`) and threshold `k = 19`, every linear arrangement of `K_5` has cost
`20 > 19` (a NO instance of OLA), yet the literal single-extension-cord gadget `k5CordReebGraph`
admits a valid straight-line Reeb drawing with crossing count strictly below the paper's threshold
`k' = M * (k - |E|) + (M - 1) = 999` (achieving `≤ 825 < 999` crossings by pulling all five
extension cords into the middle bundle `i = 2`). -/
theorem single_extension_cord_shortcut_K5 :
    (∀ f : Fin 5 ≃ Fin 5, 19 < olaCost (⊤ : SimpleGraph (Fin 5)) f) ∧
    k5CordReebGraph.crossingNumber < ((100 * (19 - 10) + (100 - 1) : ℕ) : ℕ∞) := by
  classical
  refine ⟨fun f ↦ by rw [olaCost_K5_eq_twenty f]; omega, ?_⟩
  rw [show ((100 * (19 - 10) + (100 - 1) : ℕ) : ℕ∞) = (999 : ℕ∞) by norm_num]
  refine lt_of_le_of_lt (ReebGraph.crossingNumber_le k5CordReebGraph k5CordDrawing) ?_
  rw [ReebDrawing.crossingCount_eq_pairCrossingCount_of_unique k5CordDrawing k5CordDrawing_uniq]
  suffices hpc : k5CordDrawing.pairCrossingCount < 999 by exact_mod_cast hpc
  rw [ReebDrawing.pairCrossingCount_eq_ncard]
  calc k5CordDrawing.pairCrossingSet.ncard
      ≤ (↑(k5CordS_cv ∪ k5CordS_nv) : Set (Sym2 (Sym2 K5CordVert))).ncard :=
        Set.ncard_le_ncard k5CordDrawing_pairCrossingSet_sub (Finset.finite_toSet _)
    _ = (k5CordS_cv ∪ k5CordS_nv).card := Set.ncard_coe_finset _
    _ ≤ k5CordS_cv.card + k5CordS_nv.card := Finset.card_union_le k5CordS_cv k5CordS_nv
    _ ≤ 600 + 225 := Nat.add_le_add k5CordS_cv_card_le k5CordS_nv_card_le
    _ < 999 := by norm_num

end

end Papers.arxiv_2504_21329
