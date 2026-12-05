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

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2504_21329.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Triangular Hexagonal Grid `T_k` (Section 4.1)

This module formalizes the triangular hexagonal grid `T_k` (`k ≥ 1` rows, with row `i` consisting
of `i` hexagons) introduced in Section 4.1 of *Drawing Reeb Graphs* (`main.tex:569-592`):

* `HexGridVert k`: the vertex set of `T_k`, partitioned into the top peak, `k` upper shoulder rows,
  `k` lower shoulder rows, and `k` bottom peaks.
* `triangularHexGrid k`: the generic Reeb graph `(T_k, h)` with strictly distinct vertex heights.
* `card_hexGridVert`: `|V(T_k)| = k^2 + 4*k + 1` (`main.tex:573`).
* `two_mul_card_hexGridEdges`: `2 * |E(T_k)| = 3 * (k^2 + 3*k)` (`main.tex:573`).
* `triangularHexGrid_degree_bounds`: `T_k` has strictly distinct vertex heights, every vertex has
  degree `2` or `3` (`deg ≤ 3`), and `downDeg ≤ 2` and `upDeg ≤ 2`.
* `card_hexGrid_bottom_minima`: `T_k` has exactly `k` local minima (`bot` vertices).
-/

namespace Papers.arxiv_2504_21329

public section

/-- Vertices of the `k`-row triangular hexagonal grid `T_k` (`main.tex:571-574`):
* `top`: the single top peak of row `1`;
* `upper r j`: the `j`-th upper shoulder of row `r + 1` (`0 ≤ r < k`, `0 ≤ j ≤ r + 1`);
* `lower r j`: the `j`-th lower shoulder of row `r + 1` (`0 ≤ r < k`, `0 ≤ j ≤ r + 1`);
* `bot j`: the `j`-th bottom peak of row `k` (`0 ≤ j < k`). -/
inductive HexGridVert (k : ℕ) where
  /-- Single top peak of the topmost hexagon. -/
  | top : HexGridVert k
  /-- Upper shoulder `(r, j)` of hexagon row `r + 1`. -/
  | upper (r : Fin k) (j : Fin (r.val + 2)) : HexGridVert k
  /-- Lower shoulder `(r, j)` of hexagon row `r + 1`. -/
  | lower (r : Fin k) (j : Fin (r.val + 2)) : HexGridVert k
  /-- Bottom peak `j` of the bottom hexagon row `k`. -/
  | bot (j : Fin k) : HexGridVert k
  deriving DecidableEq

/-- Explicit equivalence identifying `HexGridVert k` with a sum of finite sigma types. -/
def hexGridVertEquiv (k : ℕ) :
    HexGridVert k ≃
      ((Unit ⊕ (Σ r : Fin k, Fin (r.val + 2))) ⊕ ((Σ r : Fin k, Fin (r.val + 2)) ⊕ Fin k)) where
  toFun
    | .top => Sum.inl (Sum.inl ())
    | .upper r j => Sum.inl (Sum.inr ⟨r, j⟩)
    | .lower r j => Sum.inr (Sum.inl ⟨r, j⟩)
    | .bot j => Sum.inr (Sum.inr j)
  invFun
    | Sum.inl (Sum.inl ()) => .top
    | Sum.inl (Sum.inr ⟨r, j⟩) => .upper r j
    | Sum.inr (Sum.inl ⟨r, j⟩) => .lower r j
    | Sum.inr (Sum.inr j) => .bot j
  left_inv v := by cases v <;> rfl
  right_inv x := by rcases x with (⟨⟩ | ⟨r, j⟩) | (⟨r, j⟩ | j) <;> rfl

instance (k : ℕ) : Fintype (HexGridVert k) :=
  Fintype.ofEquiv _ (hexGridVertEquiv k).symm

/-- Helper: `2 * ∑_{r < k} (r + 2) = k^2 + 3 * k`. -/
private theorem two_mul_sum_row_width (k : ℕ) :
    2 * (∑ r : Fin k, (r.val + 2)) = k * k + 3 * k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    linarith

/-- **Vertex count of `T_k` (`main.tex:573`)**: `|V(T_k)| = k^2 + 4*k + 1`. -/
theorem card_hexGridVert (k : ℕ) :
    Fintype.card (HexGridVert k) = k * k + 4 * k + 1 := by
  rw [Fintype.card_congr (hexGridVertEquiv k)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_sigma, Fintype.card_fin]
  have hsum := two_mul_sum_row_width k
  omega

/-- Directed downward adjacency `u ↘ v` in the triangular hexagonal grid `T_k`. -/
@[expose] def hexEdgeDown {k : ℕ} : HexGridVert k → HexGridVert k → Prop
  | .top, .upper r _ => r.val = 0
  | .upper r₁ j₁, .lower r₂ j₂ => r₁ = r₂ ∧ j₁.val = j₂.val
  | .lower r₁ j₁, .upper r₂ j₂ =>
      r₂.val = r₁.val + 1 ∧ (j₂.val = j₁.val ∨ j₂.val = j₁.val + 1)
  | .lower r j₁, .bot j₂ =>
      r.val + 1 = k ∧ (j₁.val = j₂.val ∨ j₁.val = j₂.val + 1)
  | _, _ => False

instance {k : ℕ} : DecidableRel (@hexEdgeDown k) := fun u v ↦ by
  cases u <;> cases v <;> dsimp only [hexEdgeDown] <;> infer_instance

/-- Coarse vertical band index `0, 1, ..., 2*k + 1` (decreasing from `top` to `bot`). -/
@[expose] def hexBand {k : ℕ} : HexGridVert k → ℕ
  | .top => 2 * k + 1
  | .upper r _ => 2 * (k - r.val)
  | .lower r _ => 2 * (k - r.val) - 1
  | .bot _ => 0

/-- Horizontal column index within a band. -/
@[expose] def hexCol {k : ℕ} : HexGridVert k → ℕ
  | .top => 0
  | .upper _ j => j.val
  | .lower _ j => j.val
  | .bot j => j.val

/-- Strictly distinct generic height function for `T_k`: band `hexBand v` plus tiny horizontal
perturbation `hexCol v / (k + 3) ∈ [0, 1)`. -/
@[expose] noncomputable def hexGridHeight {k : ℕ} (v : HexGridVert k) : ℝ :=
  (hexBand v : ℝ) + (hexCol v : ℝ) / ((k : ℝ) + 3)

private theorem hexCol_lt {k : ℕ} (v : HexGridVert k) : hexCol v < k + 3 := by
  cases v with
  | top => simp [hexCol]
  | upper r j => simp only [hexCol]; omega
  | lower r j => simp only [hexCol]; omega
  | bot j => simp only [hexCol]; omega

private theorem hexEdgeDown_band_gt {k : ℕ} {u v : HexGridVert k} (h : hexEdgeDown u v) :
    hexBand v < hexBand u := by
  cases u with
  | top =>
    cases v with
    | upper r _ => simp only [hexEdgeDown] at h; simp only [hexBand]; omega
    | _ => simp [hexEdgeDown] at h
  | upper r₁ _ =>
    cases v with
    | lower r₂ _ =>
      simp only [hexEdgeDown] at h; obtain ⟨rfl, _⟩ := h; simp only [hexBand]; omega
    | _ => simp [hexEdgeDown] at h
  | lower r₁ _ =>
    cases v with
    | upper r₂ _ =>
      simp only [hexEdgeDown] at h; simp only [hexBand]; omega
    | bot _ =>
      simp only [hexEdgeDown] at h; simp only [hexBand]; omega
    | _ => simp [hexEdgeDown] at h
  | bot _ => cases v <;> simp [hexEdgeDown] at h

/-- Every downward edge of `T_k` strictly decreases `hexGridHeight`. -/
theorem hexEdgeDown_height_gt {k : ℕ} {u v : HexGridVert k} (h : hexEdgeDown u v) :
    hexGridHeight v < hexGridHeight u := by
  have hb : hexBand v + 1 ≤ hexBand u := hexEdgeDown_band_gt h
  have hden : (0 : ℝ) < (k : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hfrac_v : (hexCol v : ℝ) / ((k : ℝ) + 3) < 1 := by
    rw [div_lt_one hden]
    have : (hexCol v : ℝ) < ((k + 3 : ℕ) : ℝ) := Nat.cast_lt.mpr (hexCol_lt v)
    push_cast at this; exact this
  have hfrac_u : 0 ≤ (hexCol u : ℝ) / ((k : ℝ) + 3) :=
    div_nonneg (Nat.cast_nonneg _) hden.le
  have hband_r : (hexBand v : ℝ) + 1 ≤ (hexBand u : ℝ) := by exact_mod_cast hb
  simp only [hexGridHeight]
  linarith

/-- `hexGridHeight` is injective on `HexGridVert k`. -/
theorem hexGridHeight_injective (k : ℕ) : Function.Injective (@hexGridHeight k) := by
  intro u v h
  have hden : (0 : ℝ) < (k : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hfrac_lt : ∀ w : HexGridVert k,
      0 ≤ (hexCol w : ℝ) / ((k : ℝ) + 3) ∧ (hexCol w : ℝ) / ((k : ℝ) + 3) < 1 := fun w ↦
    ⟨div_nonneg (Nat.cast_nonneg _) hden.le, (div_lt_one hden).mpr (by
      have : (hexCol w : ℝ) < ((k + 3 : ℕ) : ℝ) := Nat.cast_lt.mpr (hexCol_lt w)
      push_cast at this; exact this)⟩
  have hband_eq : hexBand u = hexBand v := by
    rcases lt_trichotomy (hexBand u) (hexBand v) with hlt | heq | hgt
    · have : (hexBand u : ℝ) + 1 ≤ (hexBand v : ℝ) := by exact_mod_cast hlt
      simp only [hexGridHeight] at h; linarith [(hfrac_lt u).2, (hfrac_lt v).1]
    · exact heq
    · have : (hexBand v : ℝ) + 1 ≤ (hexBand u : ℝ) := by exact_mod_cast hgt
      simp only [hexGridHeight] at h; linarith [(hfrac_lt v).2, (hfrac_lt u).1]
  have hcol_eq : hexCol u = hexCol v := by
    simp only [hexGridHeight, hband_eq] at h
    have hdiv : (hexCol u : ℝ) / ((k : ℝ) + 3) = (hexCol v : ℝ) / ((k : ℝ) + 3) := by linarith
    have hmul : (hexCol u : ℝ) = (hexCol v : ℝ) :=
      (div_left_inj₀ hden.ne').mp hdiv
    exact_mod_cast hmul
  cases u with
  | top =>
    cases v with
    | top => rfl
    | upper r _ | lower r _ | bot _ => simp only [hexBand] at hband_eq; omega
  | upper r₁ j₁ =>
    cases v with
    | upper r₂ j₂ =>
      simp only [hexBand] at hband_eq
      have hr : r₁ = r₂ := Fin.ext (by omega)
      subst hr
      simp only [hexCol] at hcol_eq
      exact congrArg (HexGridVert.upper r₁) (Fin.ext hcol_eq)
    | top | lower _ _ | bot _ => simp only [hexBand] at hband_eq; omega
  | lower r₁ j₁ =>
    cases v with
    | lower r₂ j₂ =>
      simp only [hexBand] at hband_eq
      have hr : r₁ = r₂ := Fin.ext (by omega)
      subst hr
      simp only [hexCol] at hcol_eq
      exact congrArg (HexGridVert.lower r₁) (Fin.ext hcol_eq)
    | top | upper _ _ | bot _ => simp only [hexBand] at hband_eq; omega
  | bot j₁ =>
    cases v with
    | bot j₂ =>
      simp only [hexCol] at hcol_eq
      exact congrArg HexGridVert.bot (Fin.ext hcol_eq)
    | top | upper _ _ | lower _ _ => simp only [hexBand] at hband_eq; omega

/-- The **triangular hexagonal grid `T_k`** (`main.tex:571-578`) as a generic Reeb graph on
`HexGridVert k`. -/
@[expose] noncomputable def triangularHexGrid (k : ℕ) : ReebGraph (HexGridVert k) where
  graph :=
    { Adj := fun u v ↦ hexEdgeDown u v ∨ hexEdgeDown v u
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ by
        rcases h with h | h <;> exact lt_irrefl _ (hexEdgeDown_band_gt h)⟩ }
  height := hexGridHeight
  height_ne_of_adj := fun _ _ h ↦ by
    rcases h with h | h
    · exact (hexEdgeDown_height_gt h).ne'
    · exact (hexEdgeDown_height_gt h).ne

/-- Decidability of adjacency in `triangularHexGrid k`. -/
instance instDecidableRelTriangularHexGridAdj {k : ℕ} :
    DecidableRel (triangularHexGrid k).graph.Adj := by
  intro u v
  change Decidable (hexEdgeDown u v ∨ hexEdgeDown v u)
  have hd : ∀ a b : HexGridVert k, Decidable (hexEdgeDown a b) := fun a b ↦ by
    cases a <;> cases b <;> simp only [hexEdgeDown] <;> infer_instance
  exact @instDecidableOr _ _ (hd u v) (hd v u)

/-- Exact count of downward neighbors of every vertex in `T_k`. -/
private theorem hexDownNeighbors_card {k : ℕ} (hk : 1 ≤ k) (u : HexGridVert k) :
    (Finset.univ.filter fun v : HexGridVert k ↦ hexEdgeDown u v).card =
      match u with
      | .top => 2
      | .upper _ _ => 1
      | .lower r j =>
          if r.val + 1 < k then 2
          else if j.val = 0 ∨ j.val = k then 1 else 2
      | .bot _ => 0 := by
  cases u with
  | top =>
    have h0 : 0 < k := hk
    let r0 : Fin k := ⟨0, h0⟩
    have hset : (Finset.univ.filter fun v : HexGridVert k ↦ hexEdgeDown .top v) =
        {.upper r0 ⟨0, by omega⟩, .upper r0 ⟨1, by omega⟩} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      cases v with
      | upper r j =>
        simp only [hexEdgeDown, HexGridVert.upper.injEq]
        constructor
        · intro hr0
          have hr : r = r0 := Fin.ext hr0
          subst hr
          have hj : j.val = 0 ∨ j.val = 1 := by have := j.isLt; dsimp [r0] at this; omega
          rcases hj with h | h
          · left; exact ⟨rfl, heq_of_eq (Fin.ext h)⟩
          · right; exact ⟨rfl, heq_of_eq (Fin.ext h)⟩
        · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> rfl
      | _ => simp [hexEdgeDown]
    rw [hset, Finset.card_pair]
    intro h
    have := HexGridVert.upper.inj h
    have h01 : (⟨0, by omega⟩ : Fin (r0.val + 2)) = ⟨1, by omega⟩ := eq_of_heq this.2
    have hval := congrArg Fin.val h01
    dsimp only at hval; omega
  | upper r j =>
    have hset : (Finset.univ.filter fun v : HexGridVert k ↦ hexEdgeDown (.upper r j) v) =
        {.lower r j} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      cases v with
      | lower r₂ j₂ =>
        simp only [hexEdgeDown, HexGridVert.lower.injEq]
        constructor
        · rintro ⟨rfl, hj⟩
          exact ⟨rfl, heq_of_eq (Fin.ext hj.symm)⟩
        · rintro ⟨rfl, hj⟩
          exact ⟨rfl, (congrArg Fin.val (eq_of_heq hj)).symm⟩
      | _ => simp [hexEdgeDown]
    rw [hset, Finset.card_singleton]
  | lower r j =>
    by_cases hr : r.val + 1 < k
    · simp only [hr, ↓reduceIte]
      let r' : Fin k := ⟨r.val + 1, hr⟩
      have hset : (Finset.univ.filter fun v : HexGridVert k ↦ hexEdgeDown (.lower r j) v) =
          {.upper r' ⟨j.val, by dsimp [r']; omega⟩,
           .upper r' ⟨j.val + 1, by dsimp [r']; omega⟩} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        cases v with
        | upper r₂ j₂ =>
          simp only [hexEdgeDown, HexGridVert.upper.injEq]
          constructor
          · rintro ⟨hr2, hj2⟩
            have hreq : r₂ = r' := Fin.ext hr2
            subst hreq
            rcases hj2 with hj2 | hj2
            · left; exact ⟨rfl, heq_of_eq (Fin.ext hj2)⟩
            · right; exact ⟨rfl, heq_of_eq (Fin.ext hj2)⟩
          · rintro (⟨rfl, hj⟩ | ⟨rfl, hj⟩)
            · exact ⟨rfl, Or.inl (congrArg Fin.val (eq_of_heq hj))⟩
            · exact ⟨rfl, Or.inr (congrArg Fin.val (eq_of_heq hj))⟩
        | bot _ => simp only [hexEdgeDown, reduceCtorEq, or_self, iff_false]; omega
        | _ => simp [hexEdgeDown]
      rw [hset, Finset.card_pair]
      intro h
      have hne := congrArg Fin.val (eq_of_heq (HexGridVert.upper.inj h).2)
      dsimp only at hne; omega
    · simp only [hr, ↓reduceIte]
      have hrk : r.val + 1 = k := by omega
      have hjle : j.val ≤ k := by have := j.isLt; omega
      by_cases hj0 : j.val = 0
      · simp only [hj0, true_or, ↓reduceIte]
        have hset : (Finset.univ.filter fun v : HexGridVert k ↦ hexEdgeDown (.lower r j) v) =
            {.bot ⟨0, hk⟩} := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          cases v with
          | bot j₂ =>
            simp only [hexEdgeDown, HexGridVert.bot.injEq]
            constructor
            · rintro ⟨_, h1 | h2⟩ <;> exact Fin.ext (by dsimp only; omega)
            · rintro rfl; exact ⟨hrk, Or.inl hj0⟩
          | upper r₂ _ =>
            simp only [hexEdgeDown, reduceCtorEq, iff_false]
            have := r₂.isLt; omega
          | _ => simp [hexEdgeDown]
        rw [hset, Finset.card_singleton]
      · by_cases hjk : j.val = k
        · simp only [hjk, or_true, ↓reduceIte]
          have hset : (Finset.univ.filter fun v : HexGridVert k ↦ hexEdgeDown (.lower r j) v) =
              {.bot ⟨k - 1, by omega⟩} := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            cases v with
            | bot j₂ =>
              simp only [hexEdgeDown, HexGridVert.bot.injEq]
              constructor
              · rintro ⟨_, h1 | h2⟩ <;> exact Fin.ext (by dsimp only; omega)
              · rintro rfl; exact ⟨hrk, Or.inr (by dsimp only; omega)⟩
            | upper r₂ _ =>
              simp only [hexEdgeDown, reduceCtorEq, iff_false]
              have := r₂.isLt; omega
            | _ => simp [hexEdgeDown]
          rw [hset, Finset.card_singleton]
        · simp only [hj0, hjk, or_self, ↓reduceIte]
          have hset : (Finset.univ.filter fun v : HexGridVert k ↦ hexEdgeDown (.lower r j) v) =
              {.bot ⟨j.val - 1, by omega⟩, .bot ⟨j.val, by omega⟩} := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton]
            cases v with
            | bot j₂ =>
              simp only [hexEdgeDown, HexGridVert.bot.injEq]
              constructor
              · rintro ⟨_, h1 | h2⟩
                · right; exact Fin.ext h1.symm
                · left; exact Fin.ext (by dsimp only; omega)
              · rintro (rfl | rfl)
                · exact ⟨hrk, Or.inr (by dsimp only; omega)⟩
                · exact ⟨hrk, Or.inl rfl⟩
            | upper r₂ _ =>
              simp only [hexEdgeDown, reduceCtorEq, or_self, iff_false]
              have := r₂.isLt; omega
            | _ => simp [hexEdgeDown]
          rw [hset, Finset.card_pair]
          intro h
          have hval := congrArg Fin.val (HexGridVert.bot.inj h)
          dsimp only at hval; omega
  | bot j =>
    have hset : (Finset.univ.filter fun v : HexGridVert k ↦ hexEdgeDown (.bot j) v) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro v _
      cases v <;> simp [hexEdgeDown]
    rw [hset, Finset.card_empty]

/-- Exact count of upward neighbors of every vertex in `T_k`. -/
private theorem hexUpNeighbors_card {k : ℕ} (v : HexGridVert k) :
    (Finset.univ.filter fun u : HexGridVert k ↦ hexEdgeDown u v).card =
      match v with
      | .top => 0
      | .upper r j =>
          if r.val = 0 then 1
          else if j.val = 0 ∨ j.val = r.val + 1 then 1 else 2
      | .lower _ _ => 1
      | .bot _ => 2 := by
  cases v with
  | top =>
    have hset : (Finset.univ.filter fun u : HexGridVert k ↦ hexEdgeDown u .top) = ∅ := by
      ext u; cases u <;> simp [hexEdgeDown]
    rw [hset, Finset.card_empty]
  | upper r j =>
    by_cases hr0 : r.val = 0
    · simp only [hr0, ↓reduceIte]
      have hset : (Finset.univ.filter fun u : HexGridVert k ↦ hexEdgeDown u (.upper r j)) =
          {.top} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        cases u with
        | top => simp [hexEdgeDown, hr0]
        | lower r₁ _ => simp only [hexEdgeDown, reduceCtorEq, iff_false]; omega
        | _ => simp [hexEdgeDown]
      rw [hset, Finset.card_singleton]
    · simp only [hr0, ↓reduceIte]
      let rPrev : Fin k := ⟨r.val - 1, by omega⟩
      by_cases hj0 : j.val = 0
      · simp only [hj0, true_or, ↓reduceIte]
        have hset : (Finset.univ.filter fun u : HexGridVert k ↦ hexEdgeDown u (.upper r j)) =
            {.lower rPrev ⟨0, by dsimp [rPrev]; omega⟩} := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          cases u with
          | lower r₁ j₁ =>
            simp only [hexEdgeDown, HexGridVert.lower.injEq]
            constructor
            · rintro ⟨hr1, hj1⟩
              have hreq : r₁ = rPrev := Fin.ext (by dsimp [rPrev]; omega)
              subst hreq
              exact ⟨rfl, heq_of_eq (Fin.ext (by dsimp; omega))⟩
            · rintro ⟨rfl, hj1⟩
              have hj1v : j₁.val = 0 := congrArg Fin.val (eq_of_heq hj1)
              exact ⟨by dsimp [rPrev]; omega, Or.inl (by omega)⟩
          | top => simp [hexEdgeDown, hr0]
          | _ => simp [hexEdgeDown]
        rw [hset, Finset.card_singleton]
      · by_cases hjl : j.val = r.val + 1
        · simp only [hjl, or_true, ↓reduceIte]
          have hset : (Finset.univ.filter fun u : HexGridVert k ↦ hexEdgeDown u (.upper r j)) =
              {.lower rPrev ⟨r.val, by dsimp [rPrev]; omega⟩} := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            cases u with
            | lower r₁ j₁ =>
              simp only [hexEdgeDown, HexGridVert.lower.injEq]
              constructor
              · rintro ⟨hr1, hj1⟩
                have hreq : r₁ = rPrev := Fin.ext (by dsimp [rPrev]; omega)
                subst hreq
                have hj1lt := j₁.isLt; dsimp [rPrev] at hj1lt
                exact ⟨rfl, heq_of_eq (Fin.ext (by dsimp; omega))⟩
              · rintro ⟨rfl, hj1⟩
                have hj1v : j₁.val = r.val := congrArg Fin.val (eq_of_heq hj1)
                exact ⟨by dsimp [rPrev]; omega, Or.inr (by omega)⟩
            | top => simp [hexEdgeDown, hr0]
            | _ => simp [hexEdgeDown]
          rw [hset, Finset.card_singleton]
        · simp only [hj0, hjl, or_self, ↓reduceIte]
          have hset : (Finset.univ.filter fun u : HexGridVert k ↦ hexEdgeDown u (.upper r j)) =
              {.lower rPrev ⟨j.val - 1, by dsimp [rPrev]; omega⟩,
               .lower rPrev ⟨j.val, by dsimp [rPrev]; omega⟩} := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton]
            cases u with
            | lower r₁ j₁ =>
              simp only [hexEdgeDown, HexGridVert.lower.injEq]
              constructor
              · rintro ⟨hr1, h1 | h2⟩
                · have hreq : r₁ = rPrev := Fin.ext (by dsimp [rPrev]; omega)
                  subst hreq
                  right; exact ⟨rfl, heq_of_eq (Fin.ext h1.symm)⟩
                · have hreq : r₁ = rPrev := Fin.ext (by dsimp [rPrev]; omega)
                  subst hreq
                  left; exact ⟨rfl, heq_of_eq (Fin.ext (by dsimp; omega))⟩
              · rintro (⟨rfl, hj1⟩ | ⟨rfl, hj1⟩)
                · have hj1v : j₁.val = j.val - 1 := congrArg Fin.val (eq_of_heq hj1)
                  exact ⟨by dsimp [rPrev]; omega, Or.inr (by omega)⟩
                · have hj1v : j₁.val = j.val := congrArg Fin.val (eq_of_heq hj1)
                  exact ⟨by dsimp [rPrev]; omega, Or.inl hj1v.symm⟩
            | top => simp [hexEdgeDown, hr0]
            | _ => simp [hexEdgeDown]
          rw [hset, Finset.card_pair]
          intro h
          have hval := congrArg Fin.val (eq_of_heq (HexGridVert.lower.inj h).2)
          dsimp only at hval; omega
  | lower r j =>
    have hset : (Finset.univ.filter fun u : HexGridVert k ↦ hexEdgeDown u (.lower r j)) =
        {.upper r j} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      cases u with
      | upper r₁ j₁ =>
        simp only [hexEdgeDown, HexGridVert.upper.injEq]
        constructor
        · rintro ⟨rfl, hj⟩; exact ⟨rfl, heq_of_eq (Fin.ext hj)⟩
        · rintro ⟨rfl, hj⟩; exact ⟨rfl, congrArg Fin.val (eq_of_heq hj)⟩
      | _ => simp [hexEdgeDown]
    rw [hset, Finset.card_singleton]
  | bot j =>
    have hk : 1 ≤ k := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)
    let rLast : Fin k := ⟨k - 1, by omega⟩
    have hset : (Finset.univ.filter fun u : HexGridVert k ↦ hexEdgeDown u (.bot j)) =
        {.lower rLast ⟨j.val, by dsimp [rLast]; omega⟩,
         .lower rLast ⟨j.val + 1, by dsimp [rLast]; omega⟩} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      cases u with
      | lower r₁ j₁ =>
        simp only [hexEdgeDown, HexGridVert.lower.injEq]
        constructor
        · rintro ⟨hr1, h1 | h2⟩
          · have hreq : r₁ = rLast := Fin.ext (by dsimp [rLast]; omega)
            subst hreq
            left; exact ⟨rfl, heq_of_eq (Fin.ext h1)⟩
          · have hreq : r₁ = rLast := Fin.ext (by dsimp [rLast]; omega)
            subst hreq
            right; exact ⟨rfl, heq_of_eq (Fin.ext h2)⟩
        · rintro (⟨rfl, hj1⟩ | ⟨rfl, hj1⟩)
          · exact ⟨by dsimp [rLast]; omega, Or.inl (congrArg Fin.val (eq_of_heq hj1))⟩
          · exact ⟨by dsimp [rLast]; omega, Or.inr (congrArg Fin.val (eq_of_heq hj1))⟩
      | _ => simp [hexEdgeDown]
    rw [hset, Finset.card_pair]
    intro h
    have hval := congrArg Fin.val (eq_of_heq (HexGridVert.lower.inj h).2)
    dsimp only at hval; omega

/-- **Edge count of `T_k` (`main.tex:573`)**: `2 * |E(T_k)| = 3 * (k^2 + 3*k)` (i.e.,
`|E(T_k)| = (3 / 2) * (k^2 + 3*k)`) for every `k ≥ 1`. -/
theorem two_mul_card_hexGridEdges {k : ℕ} (hk : 1 ≤ k) :
    2 * (triangularHexGrid k).graph.edgeFinset.card = 3 * (k * k + 3 * k) := by
  classical
  -- Each undirected edge `{u, v}` has a unique downward orientation `hexEdgeDown u v`.
  let D : Finset (HexGridVert k × HexGridVert k) :=
    Finset.univ.filter fun p ↦ hexEdgeDown p.1 p.2
  have hbij : (triangularHexGrid k).graph.edgeFinset.card = D.card := by
    symm
    refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
      (fun e he ↦ ?_)
    · rw [SimpleGraph.mem_edgeFinset]
      exact Or.inl (Finset.mem_filter.mp hp).2
    · have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      rcases Sym2.eq_iff.mp h with ⟨h11, h22⟩ | ⟨h12, h21⟩
      · exact Prod.ext h11 h22
      · exfalso
        have b1 := hexEdgeDown_band_gt h1
        have b2 := hexEdgeDown_band_gt h2
        rw [h12, h21] at b1; omega
    · induction e using Sym2.ind with
      | _ u v =>
        have hadj : hexEdgeDown u v ∨ hexEdgeDown v u := SimpleGraph.mem_edgeFinset.mp he
        rcases hadj with h | h
        · exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
        · exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, Sym2.eq_swap⟩
  rw [hbij]
  have hD_sum : D.card =
      ∑ u : HexGridVert k, (Finset.univ.filter fun v : HexGridVert k ↦ hexEdgeDown u v).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.card_filter]
  rw [hD_sum]
  simp_rw [hexDownNeighbors_card hk]
  -- Evaluate the sum over the 4 constructors of `HexGridVert k`.
  rw [Fintype.sum_equiv (hexGridVertEquiv k) _ (fun x ↦ match x with
    | Sum.inl (Sum.inl ()) => 2
    | Sum.inl (Sum.inr _) => 1
    | Sum.inr (Sum.inl ⟨r, j⟩) =>
        if r.val + 1 < k then 2 else if j.val = 0 ∨ j.val = k then 1 else 2
    | Sum.inr (Sum.inr _) => 0) (fun u ↦ by cases u <;> rfl)]
  simp only [Fintype.sum_sum_type, Finset.sum_const, Finset.card_univ, Fintype.card_unit,
    Fintype.card_sigma, smul_eq_mul, one_mul, mul_zero, add_zero, Fintype.sum_sigma,
    Fintype.card_fin]
  have hlow : (∑ r : Fin k, ∑ j : Fin (r.val + 2),
      if r.val + 1 < k then 2 else if j.val = 0 ∨ j.val = k then 1 else 2) =
      2 * (∑ r : Fin k, (r.val + 2)) - 2 := by
    have hrow : ∀ r : Fin k,
        (∑ j : Fin (r.val + 2),
          if r.val + 1 < k then 2 else if j.val = 0 ∨ j.val = k then 1 else 2) =
        if r.val + 1 < k then 2 * (r.val + 2) else 2 * (r.val + 2) - 2 := by
      intro r
      by_cases hr : r.val + 1 < k
      · simp only [hr, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_comm]
      · simp only [hr, ↓reduceIte]
        have hrk : r.val + 1 = k := by omega
        have hsum_add : (∑ j : Fin (r.val + 2),
            (if j.val = 0 ∨ j.val = k then 1 else 2)) +
            (∑ j : Fin (r.val + 2), if j.val = 0 ∨ j.val = k then 1 else 0) =
            2 * (r.val + 2) := by
          rw [← Finset.sum_add_distrib]
          have hpt : ∀ j : Fin (r.val + 2),
              (if j.val = 0 ∨ j.val = k then 1 else 2) +
              (if j.val = 0 ∨ j.val = k then 1 else 0) = 2 := fun j ↦ by
            split_ifs <;> omega
          simp_rw [hpt]
          simp [mul_comm]
        have htwo : (∑ j : Fin (r.val + 2), if j.val = 0 ∨ j.val = k then 1 else 0) = 2 := by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          have hpair : (Finset.univ.filter fun j : Fin (r.val + 2) ↦ j.val = 0 ∨ j.val = k) =
              {⟨0, by omega⟩, ⟨k, by omega⟩} := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, Fin.ext_iff]
          rw [hpair, Finset.card_pair]
          intro h; have h' := congrArg Fin.val h; dsimp only at h'; omega
        omega
    simp_rw [hrow]
    have hsplit : (∑ r : Fin k, if r.val + 1 < k then 2 * (r.val + 2) else 2 * (r.val + 2) - 2) +
        (∑ r : Fin k, if r.val + 1 < k then 0 else 2) =
        2 * ∑ r : Fin k, (r.val + 2) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      split_ifs <;> omega
    have hlast : (∑ r : Fin k, if r.val + 1 < k then 0 else 2) = 2 := by
      have hsing : (Finset.univ.filter fun r : Fin k ↦ ¬ r.val + 1 < k) = {⟨k - 1, by omega⟩} := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]; omega
      have hrewrite : (∑ r : Fin k, if r.val + 1 < k then 0 else 2) =
          ∑ r : Fin k, if ¬ r.val + 1 < k then 2 else 0 :=
        Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> rfl
      rw [hrewrite, ← Finset.sum_filter, hsing, Finset.sum_singleton]
    omega
  rw [hlow]
  have hw := two_mul_sum_row_width k
  have hge2 : 2 ≤ 2 * ∑ r : Fin k, (r.val + 2) := by omega
  omega

/-- **Genericity characteristics of `T_k` (`main.tex:574-576`)**: for every `k ≥ 1`,
`triangularHexGrid k` has strictly distinct vertex heights, every vertex has degree `2` or `3`
(maximum degree `3`), and every vertex has `downDeg ≤ 2` and `upDeg ≤ 2`. -/
theorem triangularHexGrid_degree_bounds {k : ℕ} (hk : 1 ≤ k) :
    Function.Injective (triangularHexGrid k).height ∧
    (∀ v : HexGridVert k, (triangularHexGrid k).deg v = 2 ∨ (triangularHexGrid k).deg v = 3) ∧
    (∀ v : HexGridVert k,
      (triangularHexGrid k).downDeg v ≤ 2 ∧ (triangularHexGrid k).upDeg v ≤ 2) := by
  classical
  have hdown_eq : ∀ v : HexGridVert k, (triangularHexGrid k).downDeg v =
      (Finset.univ.filter fun w : HexGridVert k ↦ hexEdgeDown v w).card := by
    intro v
    rw [ReebGraph.downDeg_eq_ncard]
    have hset : (triangularHexGrid k).downNeighbors v =
        ((Finset.univ.filter fun w : HexGridVert k ↦ hexEdgeDown v w) : Set (HexGridVert k)) := by
      ext w
      simp only [ReebGraph.mem_downNeighbors_iff, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and, triangularHexGrid]
      constructor
      · rintro ⟨h | h, hlt⟩
        · exact h
        · exact absurd (hexEdgeDown_height_gt h) (not_lt.mpr hlt.le)
      · intro h
        exact ⟨Or.inl h, hexEdgeDown_height_gt h⟩
    rw [hset, Set.ncard_coe_finset]
  have hup_eq : ∀ v : HexGridVert k, (triangularHexGrid k).upDeg v =
      (Finset.univ.filter fun u : HexGridVert k ↦ hexEdgeDown u v).card := by
    intro v
    rw [ReebGraph.upDeg_eq_ncard]
    have hset : (triangularHexGrid k).upNeighbors v =
        ((Finset.univ.filter fun u : HexGridVert k ↦ hexEdgeDown u v) : Set (HexGridVert k)) := by
      ext u
      simp only [ReebGraph.mem_upNeighbors_iff, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and, triangularHexGrid]
      constructor
      · rintro ⟨h | h, hlt⟩
        · exact absurd (hexEdgeDown_height_gt h) (not_lt.mpr hlt.le)
        · exact h
      · intro h
        exact ⟨Or.inr h, hexEdgeDown_height_gt h⟩
    rw [hset, Set.ncard_coe_finset]
  refine ⟨hexGridHeight_injective k, fun v ↦ ?_, fun v ↦ ?_⟩
  · have hdeg := (ReebGraph.downDeg_add_upDeg (triangularHexGrid k) v).symm
    rw [hdown_eq v, hexDownNeighbors_card hk, hup_eq v, hexUpNeighbors_card] at hdeg
    cases v with
    | top => left; omega
    | upper r j =>
      by_cases hr0 : r.val = 0
      · simp only [hr0, ↓reduceIte] at hdeg; left; omega
      · simp only [hr0, ↓reduceIte] at hdeg
        split_ifs at hdeg <;> [left; right] <;> omega
    | lower r j =>
      by_cases hr : r.val + 1 < k
      · simp only [hr, ↓reduceIte] at hdeg; right; omega
      · simp only [hr, ↓reduceIte] at hdeg
        split_ifs at hdeg <;> [left; right] <;> omega
    | bot j => left; omega
  · rw [hdown_eq v, hexDownNeighbors_card hk, hup_eq v, hexUpNeighbors_card]
    cases v with
    | top => exact ⟨le_rfl, Nat.zero_le _⟩
    | upper r j =>
      by_cases hr0 : r.val = 0
      · simp only [hr0, ↓reduceIte]; omega
      · simp only [hr0, ↓reduceIte]; split_ifs <;> omega
    | lower r j =>
      by_cases hr : r.val + 1 < k
      · simp only [hr, ↓reduceIte]; omega
      · simp only [hr, ↓reduceIte]; split_ifs <;> omega
    | bot j => exact ⟨Nat.zero_le _, le_rfl⟩

/-- The `k`-row triangular hexagonal grid `T_k` has exactly `k` bottom local minima (`downDeg = 0`),
namely the `k` `bot` vertices (noting that `main.tex:616` wrote `|E|^2 + 1` bottom vertices for
`T_{|E|}`, whereas row `k` of `T_k` has `k` bottom peaks and `k + 1` lower shoulders). -/
theorem card_hexGrid_bottom_minima {k : ℕ} (hk : 1 ≤ k) :
    (Finset.univ.filter fun v : HexGridVert k ↦ (triangularHexGrid k).downDeg v = 0).card = k := by
  classical
  have hdown_eq : ∀ v : HexGridVert k, (triangularHexGrid k).downDeg v =
      (Finset.univ.filter fun w : HexGridVert k ↦ hexEdgeDown v w).card := by
    intro v
    rw [ReebGraph.downDeg_eq_ncard]
    have hset : (triangularHexGrid k).downNeighbors v =
        ((Finset.univ.filter fun w : HexGridVert k ↦ hexEdgeDown v w) : Set (HexGridVert k)) := by
      ext w
      simp only [ReebGraph.mem_downNeighbors_iff, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and, triangularHexGrid]
      constructor
      · rintro ⟨h | h, hlt⟩
        · exact h
        · exact absurd (hexEdgeDown_height_gt h) (not_lt.mpr hlt.le)
      · intro h
        exact ⟨Or.inl h, hexEdgeDown_height_gt h⟩
    rw [hset, Set.ncard_coe_finset]
  have hfilt : (Finset.univ.filter fun v : HexGridVert k ↦ (triangularHexGrid k).downDeg v = 0) =
      Finset.univ.image HexGridVert.bot := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hdown_eq,
      hexDownNeighbors_card hk]
    cases v with
    | top => simp
    | upper _ _ => simp
    | lower r j =>
      simp only [reduceCtorEq, exists_false, iff_false]
      split_ifs <;> simp
    | bot j =>
      simp only [true_iff]
      exact ⟨j, rfl⟩
  rw [hfilt, Finset.card_image_of_injective _ (fun _ _ h ↦ HexGridVert.bot.inj h),
    Finset.card_univ, Fintype.card_fin]

/-- Concrete non-vacuity witness for `T_2`: `13` vertices, `15` edges, distinct heights, degree
`2` or `3`, and `2` bottom minima. -/
theorem triangularHexGrid_witness_two :
    Fintype.card (HexGridVert 2) = 13 ∧
    2 * (triangularHexGrid 2).graph.edgeFinset.card = 30 ∧
    (∀ v : HexGridVert 2, (triangularHexGrid 2).deg v = 2 ∨ (triangularHexGrid 2).deg v = 3) ∧
    (Finset.univ.filter fun v : HexGridVert 2 ↦ (triangularHexGrid 2).downDeg v = 0).card = 2 :=
  ⟨by rw [card_hexGridVert], by rw [two_mul_card_hexGridEdges (by omega)],
    (triangularHexGrid_degree_bounds (k := 2) (by omega)).2.1,
    card_hexGrid_bottom_minima (by omega)⟩

end

end Papers.arxiv_2504_21329
