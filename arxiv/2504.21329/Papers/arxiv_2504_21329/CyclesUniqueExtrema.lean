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
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Cycle Reeb Graphs: Unique-Extrema Straight-Line Lemma (Section 5.2)

This module defines finite cycle graphs (`IsCycleGraph`), cyclic-shift symmetry (`cycle_shift`),
and formalizes the unique-extrema lemma (`main.tex:899-906`): any cycle Reeb graph with a unique
global maximum and a unique global minimum admits a crossing-free straight-line Reeb drawing.

## Main definitions

* `IsCycleGraph`: predicate for a simple graph isomorphic to `C_m` (`m ≥ 3`).

## Main results

* `cycle_shift`: shifting the cyclic indexing of `C_m` to start at any chosen vertex.
* `exists_planar_straightLine_drawing_of_cycle_unique_extrema`: unique-extrema lemma
  (`main.tex:899-906`).
-/

open Set

namespace Papers.arxiv_2504_21329

public section

/-- A finite simple graph `G` on `V` is a **cycle graph** (`C_m`, `m ≥ 3`) if its vertices can be
cyclically enumerated by `e : Fin m ≃ V` so that adjacency holds precisely between consecutive
indices modulo `m`. -/
def IsCycleGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (m : ℕ) (_ : 3 ≤ m) (e : Fin m ≃ V),
    ∀ i j : Fin m, G.Adj (e i) (e j) ↔ (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val

/-- Unfolding characterization of `IsCycleGraph`. -/
theorem isCycleGraph_iff {V : Type*} {G : SimpleGraph V} :
    IsCycleGraph G ↔
      ∃ (m : ℕ) (_ : 3 ≤ m) (e : Fin m ≃ V),
        ∀ i j : Fin m, G.Adj (e i) (e j) ↔ (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val :=
  Iff.rfl

/-- Cyclic shift of a cycle enumeration by `s` steps. -/
theorem cycle_shift {V : Type*} {G : SimpleGraph V} {m : ℕ} (hm : 3 ≤ m) (e : Fin m ≃ V)
    (he : ∀ i j : Fin m, G.Adj (e i) (e j) ↔ (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val)
    (s : Fin m) :
    ∃ e' : Fin m ≃ V, e' ⟨0, by omega⟩ = e s ∧
      ∀ i j : Fin m, G.Adj (e' i) (e' j) ↔ (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val := by
  let rot : Fin m ≃ Fin m :=
    { toFun := fun i ↦ ⟨(i.val + s.val) % m, Nat.mod_lt _ (by omega)⟩
      invFun := fun j ↦ ⟨(j.val + m - s.val) % m, Nat.mod_lt _ (by omega)⟩
      left_inv := fun i ↦ Fin.ext (by
        dsimp only
        have hi := i.isLt; have hs := s.isLt
        by_cases h : i.val + s.val < m
        · rw [Nat.mod_eq_of_lt h]
          have : i.val + s.val + m - s.val = i.val + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        · have h1 : (i.val + s.val) % m = i.val + s.val - m := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [h1]
          have : i.val + s.val - m + m - s.val = i.val := by omega
          rw [this, Nat.mod_eq_of_lt hi])
      right_inv := fun j ↦ Fin.ext (by
        dsimp only
        have hj := j.isLt; have hs := s.isLt
        by_cases h : j.val < s.val
        · have h1 : (j.val + m - s.val) % m = j.val + m - s.val := Nat.mod_eq_of_lt (by omega)
          rw [h1]
          have : j.val + m - s.val + s.val = j.val + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
        · have h1 : (j.val + m - s.val) % m = j.val - s.val := by
            have : j.val + m - s.val = (j.val - s.val) + m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1]
          have : j.val - s.val + s.val = j.val := by omega
          rw [this, Nat.mod_eq_of_lt hj]) }
  refine ⟨rot.trans e, ?_, ?_⟩
  · change e ⟨(0 + s.val) % m, _⟩ = e s
    congr 1; exact Fin.ext (by simp [Nat.mod_eq_of_lt s.isLt])
  · intro i j
    change G.Adj (e (rot i)) (e (rot j)) ↔ _
    rw [he (rot i) (rot j)]
    have hstep : ∀ a b : Fin m, ((rot a).val + 1) % m = (rot b).val ↔ (a.val + 1) % m = b.val := by
      intro a b
      change (((a.val + s.val) % m) + 1) % m = (b.val + s.val) % m ↔ _
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have ha := a.isLt; have hb := b.isLt; have hs := s.isLt
      constructor
      · intro h
        have h1 : (a.val + 1 + s.val) % m = (b.val + s.val) % m := by
          simpa [Nat.add_assoc, Nat.add_comm] using h
        have h2 : ((a.val + 1) % m + s.val) % m = (b.val + s.val) % m := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact h1
        set x := (a.val + 1) % m
        have hx : x < m := Nat.mod_lt _ (by omega)
        by_cases hxs : x + s.val < m <;> by_cases hbs : b.val + s.val < m
        · rw [Nat.mod_eq_of_lt hxs, Nat.mod_eq_of_lt hbs] at h2; omega
        · rw [Nat.mod_eq_of_lt hxs, Nat.mod_eq_sub_mod (by omega),
            Nat.mod_eq_of_lt (by omega)] at h2; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt hbs] at h2; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega
      · intro h
        have h1 : (a.val + 1 + s.val) % m = ((a.val + 1) % m + s.val) % m := by
          simp [Nat.add_mod]
        rw [h] at h1
        simpa [Nat.add_assoc, Nat.add_comm] using h1
    rw [hstep i j, hstep j i]

/-- Helper: strict interior interpolation value lies strictly between endpoint `x`-values. -/
private theorem linearInterp_between {x₁ y₁ x₂ y₂ y : ℝ}
    (hx : x₁ < x₂) (hy_ne : y₁ ≠ y₂)
    (hlo : min y₁ y₂ < y) (hhi : y < max y₁ y₂) :
    x₁ < linearInterp x₁ y₁ x₂ y₂ y ∧ linearInterp x₁ y₁ x₂ y₂ y < x₂ := by
  rcases lt_or_gt_of_ne hy_ne with hlt | hgt
  · rw [min_eq_left hlt.le] at hlo; rw [max_eq_right hlt.le] at hhi
    have ht0 : 0 < (y - y₁) / (y₂ - y₁) := div_pos (by linarith) (by linarith)
    have ht1 : (y - y₁) / (y₂ - y₁) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    simp only [linearInterp_eq]; exact ⟨by nlinarith, by nlinarith⟩
  · rw [min_eq_right hgt.le] at hlo; rw [max_eq_left hgt.le] at hhi
    have ht0 : 0 < (y - y₁) / (y₂ - y₁) := div_pos_of_neg_of_neg (by linarith) (by linarith)
    have ht1 : (y - y₁) / (y₂ - y₁) < 1 := by
      have hrew : (y - y₁) / (y₂ - y₁) = (y₁ - y) / (y₁ - y₂) := by field_simp; ring
      rw [hrew]; exact (div_lt_one (by linarith)).mpr (by linarith)
    simp only [linearInterp_eq]; exact ⟨by nlinarith, by nlinarith⟩

/-- Vertex `x`-coordinates for the unique-extrema straight-line cycle drawing:
`0` at `i = 0` and `i = r`; left path `1 ≤ i < r` at `-i` (and `-X` for `i = r - 1`);
right path `r < i < m` at `m - i` (and `X` for `i = r + 1`). -/
private def cycleUniqueXFun (m r : ℕ) (X : ℝ) (i : Fin m) : ℝ :=
  if i.val = 0 then 0
  else if i.val = r then 0
  else if i.val < r then
    if i.val + 1 = r then -X else -((i.val : ℝ))
  else
    if i.val = r + 1 then X else ((m - i.val : ℕ) : ℝ)

/-- Straight-line interpolation along directed cycle edge `k ↦ (k + 1) % m`. -/
private noncomputable def cycleUniqueEdgeX {V : Type*} (R : ReebGraph V) {m : ℕ} (hm : 3 ≤ m)
    (e : Fin m ≃ V) (r : ℕ) (X : ℝ) (k : Fin m) (y : ℝ) : ℝ :=
  linearInterp (cycleUniqueXFun m r X k) (R.height (e k))
    (cycleUniqueXFun m r X ⟨(k.val + 1) % m, Nat.mod_lt _ (by omega)⟩)
    (R.height (e ⟨(k.val + 1) % m, Nat.mod_lt _ (by omega)⟩)) y

private theorem cycleUniqueXFun_left_neg {m r : ℕ} {X : ℝ} (hXm : (m : ℝ) < X)
    (i : Fin m) (hi0 : 0 < i.val) (hir : i.val < r) : cycleUniqueXFun m r X i < 0 := by
  simp only [cycleUniqueXFun, show i.val ≠ 0 by omega, show i.val ≠ r by omega, hir, ↓reduceIte]
  split_ifs
  · linarith [Nat.cast_nonneg (α := ℝ) m]
  · have : (0 : ℝ) < (i.val : ℝ) := Nat.cast_pos.mpr hi0; linarith

private theorem cycleUniqueXFun_right_pos {m r : ℕ} {X : ℝ} (hXm : (m : ℝ) < X)
    (i : Fin m) (hri : r < i.val) : 0 < cycleUniqueXFun m r X i := by
  simp only [cycleUniqueXFun, show i.val ≠ 0 by omega, show i.val ≠ r by omega,
    show ¬ i.val < r by omega, ↓reduceIte]
  split_ifs
  · linarith [Nat.cast_nonneg (α := ℝ) m]
  · exact Nat.cast_pos.mpr (by have := i.isLt; omega)

private theorem cycleUnique_long_left {b t M X : ℝ} {m : ℕ}
    (hbt : b < t) (hM : M < t)
    (hX_def : X = (m : ℝ) * (t - b) / (t - M) + (m : ℝ) + 1)
    {h : ℝ} (hb_le : b ≤ h) (hh_lt : h < t) {y : ℝ} (hy_le : y ≤ M) :
    linearInterp (-X) h 0 t y < -(m : ℝ) := by
  have hgap : 0 < t - M := sub_pos.mpr hM
  simp only [linearInterp_eq]
  have hden : 0 < t - h := sub_pos.mpr hh_lt
  have h1 : (t - y) / (t - h) ≥ (t - M) / (t - b) := by
    calc (t - M) / (t - b)
        ≤ (t - M) / (t - h) := div_le_div_of_nonneg_left hgap.le hden (by linarith)
      _ ≤ (t - y) / (t - h) := div_le_div_of_nonneg_right (by linarith) hden.le
  have h2 : -X + (y - h) / (t - h) * (0 - -X) = -X * ((t - y) / (t - h)) := by
    field_simp; ring
  rw [h2]
  have hX_gt : (m : ℝ) * (t - b) / (t - M) < X := by
    rw [hX_def]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hX_pos : 0 < X := by
    have : 0 ≤ (m : ℝ) * (t - b) / (t - M) :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hgap.le
    linarith
  have hprod : (m : ℝ) < X * ((t - M) / (t - b)) := by
    have htb_pos : 0 < t - b := sub_pos.mpr hbt
    have := mul_lt_mul_of_pos_right hX_gt (div_pos hgap htb_pos)
    have hcancel : (m : ℝ) * (t - b) / (t - M) * ((t - M) / (t - b)) = (m : ℝ) := by field_simp
    linarith
  nlinarith

private theorem cycleUnique_slope_left {b t M X : ℝ} {m : ℕ}
    (hM : M < t) (hX_def : X = (m : ℝ) * (t - b) / (t - M) + (m : ℝ) + 1)
    {h1 h2 : ℝ} (h1_ge : b ≤ h1) (h12 : h1 < h2) (h2_le : h2 ≤ M)
    {c : ℝ} (hc_nonneg : 0 ≤ c) (hc_lt : c < (m : ℝ)) {y : ℝ} (hy1 : h1 < y) :
    linearInterp (-X) h1 0 t y < linearInterp (-X) h1 (-c) h2 y := by
  have hgap : 0 < t - M := sub_pos.mpr hM
  simp only [linearInterp_eq]
  have ht1 : 0 < t - h1 := by linarith
  have h21 : 0 < h2 - h1 := sub_pos.mpr h12
  have hy1' : 0 < y - h1 := sub_pos.mpr hy1
  suffices h : X / (t - h1) < (X - c) / (h2 - h1) by
    have : X * ((y - h1) / (t - h1)) < (X - c) * ((y - h1) / (h2 - h1)) := by
      have := mul_lt_mul_of_pos_right h hy1'
      simpa [mul_div_assoc, mul_comm, div_mul_eq_mul_div] using this
    linarith
  rw [div_lt_div_iff₀ ht1 h21]
  have hX_gt : (m : ℝ) * (t - b) / (t - M) < X := by
    rw [hX_def]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hX_pos : 0 < X := by
    have : 0 ≤ (m : ℝ) * (t - b) / (t - M) :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hgap.le
    linarith
  have hX_ineq : (m : ℝ) * (t - b) < X * (t - M) := (div_lt_iff₀ hgap).mp hX_gt
  have hc_ineq : c * (t - h1) ≤ (m : ℝ) * (t - b) := by nlinarith
  have hX_mono : X * (t - M) ≤ X * (t - h2) := by nlinarith
  nlinarith

private theorem cycleUnique_edgeX_info {V : Type*} (R : ReebGraph V) {m : ℕ} (hm : 3 ≤ m)
    (e : Fin m ≃ V)
    (he : ∀ i j : Fin m,
      R.graph.Adj (e i) (e j) ↔ (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val)
    {r : ℕ} (hr_pos : 0 < r) (hr_lt : r < m) {tStar bStar : V}
    (het : e ⟨r, hr_lt⟩ = tStar)
    (hb_min : ∀ v : V, R.height bStar ≤ R.height v)
    (hlt_bt : R.height bStar < R.height tStar)
    (hstrict : ∀ i : Fin m, i.val ≠ 0 → i.val ≠ r →
      R.height bStar < R.height (e i) ∧ R.height (e i) < R.height tStar)
    {M X : ℝ} (hM_lt : M < R.height tStar)
    (hle_M : ∀ i : Fin m, i.val ≠ r → R.height (e i) ≤ M)
    (hX_def : X = (m : ℝ) * (R.height tStar - R.height bStar) / (R.height tStar - M) + (m : ℝ) + 1)
    (hX_gt_m : (m : ℝ) < X)
    (k : Fin m) {y : ℝ}
    (hlo : R.lo (e k) (e ⟨(k.val + 1) % m, Nat.mod_lt _ (by omega)⟩) < y)
    (hhi : y < R.hi (e k) (e ⟨(k.val + 1) % m, Nat.mod_lt _ (by omega)⟩)) :
    let ex := cycleUniqueEdgeX R hm e r X k y
    (k.val + 1 < r →
      y ≤ M ∧
      (k.val + 2 = r → -X < ex ∧ ex < -((k.val : ℝ))) ∧
      (k.val + 2 < r → -((k.val + 1 : ℕ) : ℝ) < ex ∧ ex < -((k.val : ℝ)))) ∧
    (k.val + 1 = r →
      (k.val = 0 → ex = 0) ∧
      (0 < k.val → -X < ex ∧ ex < 0 ∧ (y ≤ M → ex < -(m : ℝ)))) ∧
    (k.val = r →
      (r + 1 = m → ex = 0) ∧
      (r + 1 < m → 0 < ex ∧ ex < X ∧ (y ≤ M → (m : ℝ) < ex))) ∧
    (r < k.val →
      y ≤ M ∧
      (k.val = r + 1 → ((m - (k.val + 1) : ℕ) : ℝ) < ex ∧ ex < X) ∧
      (r + 1 < k.val → ((m - (k.val + 1) : ℕ) : ℝ) < ex ∧ ex < ((m - k.val : ℕ) : ℝ))) := by
  intro ex
  set k' : Fin m := ⟨(k.val + 1) % m, Nat.mod_lt _ (by omega)⟩
  have hnext : R.graph.Adj (e k) (e k') := (he _ _).mpr (Or.inl rfl)
  have hne : R.height (e k) ≠ R.height (e k') := R.height_ne_of_adj hnext
  have hex_eq : ex = linearInterp (cycleUniqueXFun m r X k) (R.height (e k))
      (cycleUniqueXFun m r X k') (R.height (e k')) y := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hk1
    have hk'_val : k'.val = k.val + 1 := Nat.mod_eq_of_lt (by omega)
    have hyM : y ≤ M := by
      have h1 := hle_M k (by omega)
      have h2 := hle_M k' (by omega)
      simp only [ReebGraph.hi_eq_max] at hhi
      exact le_trans hhi.le (max_le h1 h2)
    refine ⟨hyM, ?_, ?_⟩
    · intro hk2
      have hxk : cycleUniqueXFun m r X k = -((k.val : ℝ)) := by
        by_cases hk0 : k.val = 0
        · simp [cycleUniqueXFun, hk0]
        · simp [cycleUniqueXFun, hk0, show k.val ≠ r by omega, show k.val < r by omega,
            show k.val + 1 ≠ r by omega]
      have hxk' : cycleUniqueXFun m r X k' = -X := by
        simp [cycleUniqueXFun, show k'.val ≠ 0 by omega, show k'.val ≠ r by omega,
          show k'.val < r by omega, show k'.val + 1 = r by omega]
      have hxlt : cycleUniqueXFun m r X k' < cycleUniqueXFun m r X k := by
        rw [hxk, hxk']; have : (k.val : ℝ) < (m : ℝ) := Nat.cast_lt.mpr k.isLt; linarith
      have hlo' : min (R.height (e k')) (R.height (e k)) < y := by
        simpa [ReebGraph.lo_eq_min, min_comm] using hlo
      have hhi' : y < max (R.height (e k')) (R.height (e k)) := by
        simpa [ReebGraph.hi_eq_max, max_comm] using hhi
      have hb := linearInterp_between hxlt hne.symm hlo' hhi'
      rw [linearInterp_symm hne] at hb
      rw [hex_eq]; simpa [hxk, hxk'] using hb
    · intro hk2
      have hxk : cycleUniqueXFun m r X k = -((k.val : ℝ)) := by
        by_cases hk0 : k.val = 0
        · simp [cycleUniqueXFun, hk0]
        · simp [cycleUniqueXFun, hk0, show k.val ≠ r by omega, show k.val < r by omega,
            show k.val + 1 ≠ r by omega]
      have hxk' : cycleUniqueXFun m r X k' = -((k.val + 1 : ℕ) : ℝ) := by
        simp only [cycleUniqueXFun, show k'.val ≠ 0 by omega, show k'.val ≠ r by omega,
          show k'.val < r by omega, show k'.val + 1 ≠ r by omega, ↓reduceIte]
        rw [hk'_val]
      have hxlt : cycleUniqueXFun m r X k' < cycleUniqueXFun m r X k := by
        rw [hxk, hxk']; push_cast; linarith
      have hlo' : min (R.height (e k')) (R.height (e k)) < y := by
        simpa [ReebGraph.lo_eq_min, min_comm] using hlo
      have hhi' : y < max (R.height (e k')) (R.height (e k)) := by
        simpa [ReebGraph.hi_eq_max, max_comm] using hhi
      have hb := linearInterp_between hxlt hne.symm hlo' hhi'
      rw [linearInterp_symm hne] at hb
      rw [hex_eq]; simpa [hxk, hxk'] using hb
  · intro hk1
    have hk'_eq : k' = ⟨r, hr_lt⟩ := Fin.ext (by
      change (k.val + 1) % m = r; rw [hk1, Nat.mod_eq_of_lt hr_lt])
    have hxk' : cycleUniqueXFun m r X k' = 0 := by
      simp [cycleUniqueXFun, hk'_eq, show r ≠ 0 by omega]
    have hek' : R.height (e k') = R.height tStar := by rw [hk'_eq, het]
    refine ⟨?_, ?_⟩
    · intro hk0
      have hxk : cycleUniqueXFun m r X k = 0 := by simp [cycleUniqueXFun, hk0]
      rw [hex_eq, hxk, hxk']; simp [linearInterp_eq]
    · intro hk0
      have hxk : cycleUniqueXFun m r X k = -X := by
        simp [cycleUniqueXFun, show k.val ≠ 0 by omega, show k.val ≠ r by omega,
          show k.val < r by omega, hk1]
      have hxlt : cycleUniqueXFun m r X k < cycleUniqueXFun m r X k' := by
        rw [hxk, hxk']; linarith [Nat.cast_nonneg (α := ℝ) m]
      have hb := linearInterp_between hxlt hne hlo hhi
      rw [hxk, hxk'] at hb
      have hedg : ex = linearInterp (-X) (R.height (e k)) 0 (R.height (e k')) y := by
        rw [hex_eq, hxk, hxk']
      refine ⟨hedg ▸ hb.1, hedg ▸ hb.2, fun hyM ↦ ?_⟩
      rw [hedg, hek']
      exact cycleUnique_long_left hlt_bt hM_lt hX_def (hb_min (e k))
        (hstrict k (by omega) (by omega)).2 hyM
  · intro hkr
    have hxk : cycleUniqueXFun m r X k = 0 := by simp [cycleUniqueXFun, hkr]
    have hek : R.height (e k) = R.height tStar := by
      have : k = ⟨r, hr_lt⟩ := Fin.ext hkr; rw [this, het]
    refine ⟨?_, ?_⟩
    · intro hrm
      have hk'0 : k'.val = 0 := by simp [k', hkr, hrm]
      have hxk' : cycleUniqueXFun m r X k' = 0 := by simp [cycleUniqueXFun, hk'0]
      rw [hex_eq, hxk, hxk']; simp [linearInterp_eq]
    · intro hrm
      have hk'_val : k'.val = r + 1 := by simp [k', hkr, Nat.mod_eq_of_lt hrm]
      have hxk' : cycleUniqueXFun m r X k' = X := by
        dsimp only [cycleUniqueXFun]; rw [hk'_val]
        simp only [show r + 1 ≠ 0 by omega, show r + 1 ≠ r by omega,
          show ¬ r + 1 < r by omega, ↓reduceIte]
      have hxlt : cycleUniqueXFun m r X k < cycleUniqueXFun m r X k' := by
        rw [hxk, hxk']; linarith [Nat.cast_nonneg (α := ℝ) m]
      have hb := linearInterp_between hxlt hne hlo hhi
      rw [hxk, hxk'] at hb
      have hedg : ex = linearInterp 0 (R.height (e k)) X (R.height (e k')) y := by
        rw [hex_eq, hxk, hxk']
      refine ⟨hedg ▸ hb.1, hedg ▸ hb.2, fun hyM ↦ ?_⟩
      have hsym : ex = -linearInterp (-X) (R.height (e k')) 0 (R.height tStar) y := by
        rw [hedg, ← linearInterp_symm hne, hek]; simp only [linearInterp_eq]; ring
      rw [hsym]
      linarith [cycleUnique_long_left hlt_bt hM_lt hX_def (hb_min (e k'))
        (hstrict k' (by omega) (by omega)).2 hyM]
  · intro hrk
    have hyM : y ≤ M := by
      have h1 := hle_M k (by omega)
      have h2 : R.height (e k') ≤ M := hle_M k' (by
        by_cases hlast : k.val + 1 = m
        · have : k'.val = 0 := by simp [k', hlast]
          omega
        · have : k'.val = k.val + 1 := Nat.mod_eq_of_lt (by have := k.isLt; omega)
          omega)
      simp only [ReebGraph.hi_eq_max] at hhi
      exact le_trans hhi.le (max_le h1 h2)
    have hxk' : cycleUniqueXFun m r X k' = ((m - (k.val + 1) : ℕ) : ℝ) := by
      by_cases hlast : k.val + 1 = m
      · have hk'0 : k'.val = 0 := by simp [k', hlast]
        simp [cycleUniqueXFun, hk'0, hlast]
      · have hk'v : k'.val = k.val + 1 := Nat.mod_eq_of_lt (by have := k.isLt; omega)
        simp only [cycleUniqueXFun, show k'.val ≠ 0 by omega, show k'.val ≠ r by omega,
          show ¬ k'.val < r by omega, show k'.val ≠ r + 1 by omega, ↓reduceIte]
        rw [hk'v]
    refine ⟨hyM, ?_, ?_⟩
    · intro hkr1
      have hxk : cycleUniqueXFun m r X k = X := by
        dsimp only [cycleUniqueXFun]; rw [hkr1]
        simp only [show r + 1 ≠ 0 by omega, show r + 1 ≠ r by omega,
          show ¬ r + 1 < r by omega, ↓reduceIte]
      have hxlt : cycleUniqueXFun m r X k' < cycleUniqueXFun m r X k := by
        rw [hxk, hxk']
        have : ((m - (k.val + 1) : ℕ) : ℝ) < (m : ℝ) := Nat.cast_lt.mpr (by have := k.isLt; omega)
        linarith
      have hlo' : min (R.height (e k')) (R.height (e k)) < y := by
        simpa [ReebGraph.lo_eq_min, min_comm] using hlo
      have hhi' : y < max (R.height (e k')) (R.height (e k)) := by
        simpa [ReebGraph.hi_eq_max, max_comm] using hhi
      have hb := linearInterp_between hxlt hne.symm hlo' hhi'
      rw [linearInterp_symm hne] at hb
      rw [hex_eq]; simpa [hxk, hxk'] using hb
    · intro hkr1
      have hxk : cycleUniqueXFun m r X k = ((m - k.val : ℕ) : ℝ) := by
        simp only [cycleUniqueXFun, show k.val ≠ 0 by omega, show k.val ≠ r by omega,
          show ¬ k.val < r by omega, show k.val ≠ r + 1 by omega, ↓reduceIte]
      have hxlt : cycleUniqueXFun m r X k' < cycleUniqueXFun m r X k := by
        rw [hxk, hxk']
        exact Nat.cast_lt.mpr (by have := k.isLt; omega)
      have hlo' : min (R.height (e k')) (R.height (e k)) < y := by
        simpa [ReebGraph.lo_eq_min, min_comm] using hlo
      have hhi' : y < max (R.height (e k')) (R.height (e k)) := by
        simpa [ReebGraph.hi_eq_max, max_comm] using hhi
      have hb := linearInterp_between hxlt hne.symm hlo' hhi'
      rw [linearInterp_symm hne] at hb
      rw [hex_eq]; simpa [hxk, hxk'] using hb

private theorem cycleUnique_avoid {V : Type*} (R : ReebGraph V) {m : ℕ} (hm : 3 ≤ m)
    (e : Fin m ≃ V)
    (he : ∀ i j : Fin m,
      R.graph.Adj (e i) (e j) ↔ (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val)
    {r : ℕ} (hr_pos : 0 < r) (hr_lt : r < m) {tStar bStar : V}
    (hb0 : e ⟨0, by omega⟩ = bStar) (het : e ⟨r, hr_lt⟩ = tStar)
    (ht_max : ∀ v : V, R.height v ≤ R.height tStar)
    (hb_min : ∀ v : V, R.height bStar ≤ R.height v)
    (hlt_bt : R.height bStar < R.height tStar)
    (hstrict : ∀ i : Fin m, i.val ≠ 0 → i.val ≠ r →
      R.height bStar < R.height (e i) ∧ R.height (e i) < R.height tStar)
    {M X : ℝ} (hM_lt : M < R.height tStar)
    (hle_M : ∀ i : Fin m, i.val ≠ r → R.height (e i) ≤ M)
    (hX_def : X = (m : ℝ) * (R.height tStar - R.height bStar) / (R.height tStar - M) + (m : ℝ) + 1)
    (hX_gt_m : (m : ℝ) < X)
    (k j : Fin m)
    (hlo : R.lo (e k) (e ⟨(k.val + 1) % m, Nat.mod_lt _ (by omega)⟩) < R.height (e j))
    (hhi : R.height (e j) < R.hi (e k) (e ⟨(k.val + 1) % m, Nat.mod_lt _ (by omega)⟩)) :
    cycleUniqueEdgeX R hm e r X k (R.height (e j)) ≠ cycleUniqueXFun m r X j := by
  intro hEq
  have hj0 : j.val ≠ 0 := fun h ↦ by
    have : e j = bStar := by rw [← hb0]; congr 1; exact Fin.ext h
    rw [this] at hlo
    simp only [ReebGraph.lo_eq_min] at hlo
    linarith [le_min (hb_min (e k)) (hb_min (e ⟨(k.val + 1) % m, Nat.mod_lt _ (by omega)⟩))]
  have hjr : j.val ≠ r := fun h ↦ by
    have : e j = tStar := by rw [← het]; congr 1; exact Fin.ext h
    rw [this] at hhi
    simp only [ReebGraph.hi_eq_max] at hhi
    linarith [max_le (ht_max (e k)) (ht_max (e ⟨(k.val + 1) % m, Nat.mod_lt _ (by omega)⟩))]
  have hinfo := cycleUnique_edgeX_info R hm e he hr_pos hr_lt het hb_min hlt_bt hstrict
    hM_lt hle_M hX_def hX_gt_m k hlo hhi
  have hxj_vals : (j.val < r →
      (j.val + 1 = r → cycleUniqueXFun m r X j = -X) ∧
      (j.val + 1 ≠ r → cycleUniqueXFun m r X j = -((j.val : ℝ)))) ∧
      (r < j.val →
      (j.val = r + 1 → cycleUniqueXFun m r X j = X) ∧
      (j.val ≠ r + 1 → cycleUniqueXFun m r X j = ((m - j.val : ℕ) : ℝ))) := by
    constructor
    · intro hjl
      simp only [cycleUniqueXFun, hj0, hjr, hjl, ↓reduceIte]
      constructor <;> intro h <;> simp [h]
    · intro hrj
      simp only [cycleUniqueXFun, hj0, hjr, show ¬ j.val < r by omega, ↓reduceIte]
      constructor <;> intro h <;> simp [h]
  rcases lt_trichotomy (k.val + 1) r with hk1 | hk1 | hk1
  · obtain ⟨_, h2, h3⟩ := hinfo.1 hk1
    clear hinfo
    rcases lt_or_gt_of_ne hjr with hjl | hrj
    · by_cases hj1 : j.val + 1 = r
      · rw [(hxj_vals.1 hjl).1 hj1] at hEq
        by_cases hk2 : k.val + 2 = r
        · linarith [(h2 hk2).1]
        · have hlt := (h3 (by omega)).1
          have : ((k.val + 1 : ℕ) : ℝ) < (m : ℝ) := Nat.cast_lt.mpr (by omega)
          linarith
      · rw [(hxj_vals.1 hjl).2 hj1] at hEq
        by_cases hk2 : k.val + 2 = r
        · have hlt := (h2 hk2).2
          rw [hEq] at hlt
          have hk_lt_j : k.val < j.val := by
            exact_mod_cast (by linarith : (k.val : ℝ) < (j.val : ℝ))
          omega
        · obtain ⟨hl, hr⟩ := h3 (by omega)
          rw [hEq] at hl hr
          have h1 : k.val < j.val := by
            exact_mod_cast (by linarith : (k.val : ℝ) < (j.val : ℝ))
          have h2' : j.val < k.val + 1 := by
            exact_mod_cast (by linarith : (j.val : ℝ) < ((k.val + 1 : ℕ) : ℝ))
          omega
    · have hpos := cycleUniqueXFun_right_pos hX_gt_m j hrj
      by_cases hk2 : k.val + 2 = r
      · linarith [(h2 hk2).2, Nat.cast_nonneg (α := ℝ) k.val]
      · linarith [(h3 (by omega)).2, Nat.cast_nonneg (α := ℝ) k.val]
  · obtain ⟨h0, hpos⟩ := hinfo.2.1 hk1
    clear hinfo
    by_cases hk0 : k.val = 0
    · rw [h0 hk0] at hEq
      rcases lt_or_gt_of_ne hjr with hjl | hrj
      · linarith [cycleUniqueXFun_left_neg hX_gt_m j (by omega) hjl]
      · linarith [cycleUniqueXFun_right_pos hX_gt_m j hrj]
    · obtain ⟨hl, hr, hlt_m⟩ := hpos (by omega)
      have hlt_m' := hlt_m (hle_M j hjr)
      rcases lt_or_gt_of_ne hjr with hjl | hrj
      · by_cases hj1 : j.val + 1 = r
        · rw [(hxj_vals.1 hjl).1 hj1] at hEq; linarith
        · rw [(hxj_vals.1 hjl).2 hj1] at hEq
          have : (j.val : ℝ) < (m : ℝ) := Nat.cast_lt.mpr j.isLt
          linarith
      · linarith [cycleUniqueXFun_right_pos hX_gt_m j hrj]
  · by_cases hkr : k.val = r
    · obtain ⟨hrm, hltm⟩ := hinfo.2.2.1 hkr
      clear hinfo
      by_cases hlast : r + 1 = m
      · rw [hrm hlast] at hEq
        rcases lt_or_gt_of_ne hjr with hjl | hrj
        · linarith [cycleUniqueXFun_left_neg hX_gt_m j (by omega) hjl]
        · linarith [cycleUniqueXFun_right_pos hX_gt_m j hrj]
      · obtain ⟨hl, hr, hgt_m⟩ := hltm (by omega)
        have hgt_m' := hgt_m (hle_M j hjr)
        rcases lt_or_gt_of_ne hjr with hjl | hrj
        · linarith [cycleUniqueXFun_left_neg hX_gt_m j (by omega) hjl]
        · by_cases hj1 : j.val = r + 1
          · rw [(hxj_vals.2 hrj).1 hj1] at hEq; linarith
          · rw [(hxj_vals.2 hrj).2 hj1] at hEq
            have : ((m - j.val : ℕ) : ℝ) < (m : ℝ) :=
              Nat.cast_lt.mpr (by have := j.isLt; omega)
            linarith
    · have hrk : r < k.val := by omega
      obtain ⟨_, h2, h3⟩ := hinfo.2.2.2 hrk
      clear hinfo
      rcases lt_or_gt_of_ne hjr with hjl | hrj
      · have hneg := cycleUniqueXFun_left_neg hX_gt_m j (by omega) hjl
        by_cases hkr1 : k.val = r + 1
        · linarith [(h2 hkr1).1, Nat.cast_nonneg (α := ℝ) (m - (k.val + 1))]
        · linarith [(h3 (by omega)).1, Nat.cast_nonneg (α := ℝ) (m - (k.val + 1))]
      · by_cases hj1 : j.val = r + 1
        · rw [(hxj_vals.2 hrj).1 hj1] at hEq
          by_cases hkr1 : k.val = r + 1
          · linarith [(h2 hkr1).2]
          · have hlt := (h3 (by omega)).2
            have : ((m - k.val : ℕ) : ℝ) < (m : ℝ) := Nat.cast_lt.mpr (by omega)
            linarith
        · rw [(hxj_vals.2 hrj).2 hj1] at hEq
          by_cases hkr1 : k.val = r + 1
          · have hl := (h2 hkr1).1
            rw [hEq] at hl
            have hlt : m - (k.val + 1) < m - j.val := by
              exact_mod_cast (hl : ((m - (k.val + 1) : ℕ) : ℝ) < ((m - j.val : ℕ) : ℝ))
            omega
          · obtain ⟨hl, hr⟩ := h3 (by omega)
            rw [hEq] at hl hr
            have h1 : m - (k.val + 1) < m - j.val := by
              exact_mod_cast (hl : ((m - (k.val + 1) : ℕ) : ℝ) < ((m - j.val : ℕ) : ℝ))
            have h2' : m - j.val < m - k.val := by
              exact_mod_cast (hr : ((m - j.val : ℕ) : ℝ) < ((m - k.val : ℕ) : ℝ))
            omega

private theorem cycleUnique_no_cross {V : Type*} (R : ReebGraph V) {m : ℕ} (hm : 3 ≤ m)
    (e : Fin m ≃ V)
    (he : ∀ i j : Fin m,
      R.graph.Adj (e i) (e j) ↔ (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val)
    {r : ℕ} (hr_pos : 0 < r) (hr_lt : r < m) {tStar bStar : V}
    (het : e ⟨r, hr_lt⟩ = tStar)
    (hb_min : ∀ v : V, R.height bStar ≤ R.height v)
    (hlt_bt : R.height bStar < R.height tStar)
    (hstrict : ∀ i : Fin m, i.val ≠ 0 → i.val ≠ r →
      R.height bStar < R.height (e i) ∧ R.height (e i) < R.height tStar)
    {M X : ℝ} (hM_lt : M < R.height tStar)
    (hle_M : ∀ i : Fin m, i.val ≠ r → R.height (e i) ≤ M)
    (hX_def : X = (m : ℝ) * (R.height tStar - R.height bStar) / (R.height tStar - M) + (m : ℝ) + 1)
    (hX_gt_m : (m : ℝ) < X)
    (k₁ k₂ : Fin m) (hlt : k₁.val < k₂.val) {y : ℝ}
    (hlo₁ : R.lo (e k₁) (e ⟨(k₁.val + 1) % m, Nat.mod_lt _ (by omega)⟩) < y)
    (hhi₁ : y < R.hi (e k₁) (e ⟨(k₁.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (hlo₂ : R.lo (e k₂) (e ⟨(k₂.val + 1) % m, Nat.mod_lt _ (by omega)⟩) < y)
    (hhi₂ : y < R.hi (e k₂) (e ⟨(k₂.val + 1) % m, Nat.mod_lt _ (by omega)⟩)) :
    cycleUniqueEdgeX R hm e r X k₁ y ≠ cycleUniqueEdgeX R hm e r X k₂ y := by
  intro hx
  have hnext_adj : ∀ k : Fin m, R.graph.Adj (e k) (e ⟨(k.val + 1) % m, Nat.mod_lt _ (by omega)⟩) :=
    fun k ↦ (he _ _).mpr (Or.inl rfl)
  have hi1 := cycleUnique_edgeX_info R hm e he hr_pos hr_lt het hb_min hlt_bt hstrict
    hM_lt hle_M hX_def hX_gt_m k₁ hlo₁ hhi₁
  have hi2 := cycleUnique_edgeX_info R hm e he hr_pos hr_lt het hb_min hlt_bt hstrict
    hM_lt hle_M hX_def hX_gt_m k₂ hlo₂ hhi₂
  rcases lt_trichotomy (k₁.val + 1) r with h1l | h1e | h1g
  · obtain ⟨hyM1, h1a, h1b⟩ := hi1.1 h1l
    clear hi1
    rcases lt_trichotomy (k₂.val + 1) r with h2l | h2e | h2g
    · obtain ⟨_, h2a, h2b⟩ := hi2.1 h2l
      have h1r : -((k₁.val + 1 : ℕ) : ℝ) < cycleUniqueEdgeX R hm e r X k₁ y := (h1b (by omega)).1
      have h2r : cycleUniqueEdgeX R hm e r X k₂ y < -((k₂.val : ℝ)) := by
        by_cases h22 : k₂.val + 2 = r
        · exact (h2a h22).2
        · exact (h2b (by omega)).2
      have : ((k₁.val + 1 : ℕ) : ℝ) ≤ (k₂.val : ℝ) := Nat.cast_le.mpr (by omega)
      linarith
    · obtain ⟨_, h2pos⟩ := hi2.2.1 h2e
      have h2lt_m : cycleUniqueEdgeX R hm e r X k₂ y < -(m : ℝ) := (h2pos (by omega)).2.2 hyM1
      by_cases h12 : k₁.val + 2 = r
      · have hk1_next : (⟨(k₁.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = k₂ :=
          Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)
        have hk2_next : (⟨(k₂.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨r, hr_lt⟩ :=
          Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)
        have hx1_eq : cycleUniqueXFun m r X k₁ = -((k₁.val : ℝ)) := by
          by_cases hk0 : k₁.val = 0
          · simp [cycleUniqueXFun, hk0]
          · simp [cycleUniqueXFun, hk0, show k₁.val ≠ r by omega, show k₁.val < r by omega,
              show k₁.val + 1 ≠ r by omega]
        have hx2_eq : cycleUniqueXFun m r X k₂ = -X := by
          simp [cycleUniqueXFun, show k₂.val ≠ 0 by omega, show k₂.val ≠ r by omega,
            show k₂.val < r by omega, h2e]
        have hx2'_eq : cycleUniqueXFun m r X ⟨(k₂.val + 1) % m, Nat.mod_lt _ (by omega)⟩ = 0 := by
          rw [hk2_next]; simp [cycleUniqueXFun, show r ≠ 0 by omega]
        have hh2'_eq : R.height (e ⟨(k₂.val + 1) % m, Nat.mod_lt _ (by omega)⟩) =
            R.height tStar := by rw [hk2_next, het]
        have hlo_k2 : R.height (e k₂) < y := by
          have hlt2 := (hstrict k₂ (by omega) (by omega)).2
          rw [ReebGraph.lo_eq_min, hh2'_eq, min_eq_left hlt2.le] at hlo₂; exact hlo₂
        have h12_h : R.height (e k₂) < R.height (e k₁) := by
          rw [ReebGraph.hi_eq_max, hk1_next] at hhi₁
          rcases lt_or_gt_of_ne (R.height_ne_of_adj (hnext_adj k₁)) with h | h
          · rw [hk1_next] at h; rw [max_eq_right h.le] at hhi₁; linarith
          · rw [hk1_next] at h; exact h
        have h_lt := cycleUnique_slope_left hM_lt hX_def (hb_min (e k₂)) h12_h
          (hle_M k₁ (by omega)) (Nat.cast_nonneg k₁.val) (Nat.cast_lt.mpr k₁.isLt) hlo_k2
        have he1_eq : cycleUniqueEdgeX R hm e r X k₁ y =
            linearInterp (-X) (R.height (e k₂)) (-(k₁.val : ℝ)) (R.height (e k₁)) y := by
          dsimp only [cycleUniqueEdgeX]
          rw [← linearInterp_symm (R.height_ne_of_adj (hnext_adj k₁)), hk1_next, hx1_eq, hx2_eq]
        have he2_eq : cycleUniqueEdgeX R hm e r X k₂ y =
            linearInterp (-X) (R.height (e k₂)) 0 (R.height tStar) y := by
          dsimp only [cycleUniqueEdgeX]; rw [hx2_eq, hx2'_eq, hh2'_eq]
        linarith
      · have h1l' : -((k₁.val + 1 : ℕ) : ℝ) < cycleUniqueEdgeX R hm e r X k₁ y := (h1b (by omega)).1
        have : ((k₁.val + 1 : ℕ) : ℝ) < (m : ℝ) := Nat.cast_lt.mpr (by omega)
        linarith
    · have h1neg : cycleUniqueEdgeX R hm e r X k₁ y < 0 := by
        by_cases h12 : k₁.val + 2 = r
        · linarith [(h1a h12).2, Nat.cast_nonneg (α := ℝ) k₁.val]
        · linarith [(h1b (by omega)).2, Nat.cast_nonneg (α := ℝ) k₁.val]
      by_cases h2r : k₂.val = r
      · by_cases hrm : r + 1 = m
        · linarith [(hi2.2.2.1 h2r).1 hrm]
        · linarith [((hi2.2.2.1 h2r).2 (by omega)).1]
      · have hr2 : r < k₂.val := by omega
        obtain ⟨_, h2a, h2b⟩ := hi2.2.2.2 hr2
        by_cases h2r1 : k₂.val = r + 1
        · linarith [(h2a h2r1).1, Nat.cast_nonneg (α := ℝ) (m - (k₂.val + 1))]
        · linarith [(h2b (by omega)).1, Nat.cast_nonneg (α := ℝ) (m - (k₂.val + 1))]
  · by_cases hk10 : k₁.val = 0
    · have h10 : cycleUniqueEdgeX R hm e r X k₁ y = 0 := (hi1.2.1 h1e).1 hk10
      by_cases h2r : k₂.val = r
      · have hrm : r + 1 < m := by omega
        linarith [((hi2.2.2.1 h2r).2 hrm).1]
      · have hr2 : r < k₂.val := by omega
        obtain ⟨_, h2a, h2b⟩ := hi2.2.2.2 hr2
        by_cases h2r1 : k₂.val = r + 1
        · linarith [(h2a h2r1).1, Nat.cast_nonneg (α := ℝ) (m - (k₂.val + 1))]
        · linarith [(h2b (by omega)).1, Nat.cast_nonneg (α := ℝ) (m - (k₂.val + 1))]
    · have h1neg : cycleUniqueEdgeX R hm e r X k₁ y < 0 := ((hi1.2.1 h1e).2 (by omega)).2.1
      by_cases h2r : k₂.val = r
      · by_cases hrm : r + 1 = m
        · linarith [(hi2.2.2.1 h2r).1 hrm]
        · linarith [((hi2.2.2.1 h2r).2 (by omega)).1]
      · have hr2 : r < k₂.val := by omega
        obtain ⟨_, h2a, h2b⟩ := hi2.2.2.2 hr2
        by_cases h2r1 : k₂.val = r + 1
        · linarith [(h2a h2r1).1, Nat.cast_nonneg (α := ℝ) (m - (k₂.val + 1))]
        · linarith [(h2b (by omega)).1, Nat.cast_nonneg (α := ℝ) (m - (k₂.val + 1))]
  · have hr2 : r < k₂.val := by omega
    obtain ⟨hyM2, h2a, h2b⟩ := hi2.2.2.2 hr2
    clear hi2
    by_cases h1r : k₁.val = r
    · have hrm : r + 1 < m := by have := k₂.isLt; omega
      have h1gt_m : (m : ℝ) < cycleUniqueEdgeX R hm e r X k₁ y := ((hi1.2.2.1 h1r).2 hrm).2.2 hyM2
      by_cases h2r1 : k₂.val = r + 1
      · have hk1_next : (⟨(k₁.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = k₂ :=
          Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)
        set k₂' : Fin m := ⟨(k₂.val + 1) % m, Nat.mod_lt _ (by omega)⟩
        have hxk1 : cycleUniqueXFun m r X k₁ = 0 := by simp [cycleUniqueXFun, h1r]
        have hxk2 : cycleUniqueXFun m r X k₂ = X := by
          dsimp only [cycleUniqueXFun]; rw [h2r1]
          simp only [show r + 1 ≠ 0 by omega, show r + 1 ≠ r by omega,
            show ¬ r + 1 < r by omega, ↓reduceIte]
        have hxk2' : cycleUniqueXFun m r X k₂' = ((m - (k₂.val + 1) : ℕ) : ℝ) := by
          by_cases hlast : k₂.val + 1 = m
          · have hk2'0 : k₂'.val = 0 := by simp [k₂', hlast]
            simp [cycleUniqueXFun, hk2'0, hlast]
          · have hk2'v : k₂'.val = k₂.val + 1 := Nat.mod_eq_of_lt (by have := k₂.isLt; omega)
            simp only [cycleUniqueXFun, show k₂'.val ≠ 0 by omega, show k₂'.val ≠ r by omega,
              show ¬ k₂'.val < r by omega, show k₂'.val ≠ r + 1 by omega, ↓reduceIte]
            rw [hk2'v]
        have hhk1 : R.height (e k₁) = R.height tStar := by
          have : k₁ = ⟨r, hr_lt⟩ := Fin.ext h1r; rw [this, het]
        have hlo_k1 : R.height (e k₂) < y := by
          have hlt2 := (hstrict k₂ (by omega) (by omega)).2
          rw [ReebGraph.lo_eq_min, hk1_next, hhk1, min_eq_right hlt2.le] at hlo₁; exact hlo₁
        have h22'_h : R.height (e k₂) < R.height (e k₂') := by
          rw [ReebGraph.hi_eq_max] at hhi₂
          rcases lt_or_gt_of_ne (R.height_ne_of_adj (hnext_adj k₂)) with h | h
          · exact h
          · rw [max_eq_left h.le] at hhi₂; linarith
        have hk2'_ner : k₂'.val ≠ r := by
          by_cases hlast : k₂.val + 1 = m
          · have : k₂'.val = 0 := by simp [k₂', hlast]
            omega
          · have : k₂'.val = k₂.val + 1 := Nat.mod_eq_of_lt (by have := k₂.isLt; omega)
            omega
        have h_lt := cycleUnique_slope_left hM_lt hX_def (hb_min (e k₂)) h22'_h
          (hle_M k₂' hk2'_ner) (Nat.cast_nonneg (m - (k₂.val + 1)))
          (Nat.cast_lt.mpr (by have := k₂.isLt; omega)) hlo_k1
        have he1_eq : cycleUniqueEdgeX R hm e r X k₁ y =
            -linearInterp (-X) (R.height (e k₂)) 0 (R.height tStar) y := by
          dsimp only [cycleUniqueEdgeX]
          rw [← linearInterp_symm (R.height_ne_of_adj (hnext_adj k₁)), hk1_next, hxk1, hxk2, hhk1]
          simp only [linearInterp_eq]; ring
        have he2_eq : cycleUniqueEdgeX R hm e r X k₂ y =
            -linearInterp (-X) (R.height (e k₂)) (-((m - (k₂.val + 1) : ℕ) : ℝ))
              (R.height (e k₂')) y := by
          dsimp only [cycleUniqueEdgeX]
          rw [hxk2, hxk2']
          simp only [linearInterp_eq]; ring
        linarith
      · have h2r' : cycleUniqueEdgeX R hm e r X k₂ y < ((m - k₂.val : ℕ) : ℝ) := (h2b (by omega)).2
        have : ((m - k₂.val : ℕ) : ℝ) < (m : ℝ) := Nat.cast_lt.mpr (by omega)
        linarith
    · have hr1 : r < k₁.val := by omega
      obtain ⟨_, h1a, h1b⟩ := hi1.2.2.2 hr1
      have h1l' : ((m - (k₁.val + 1) : ℕ) : ℝ) < cycleUniqueEdgeX R hm e r X k₁ y := by
        by_cases h1r1 : k₁.val = r + 1
        · exact (h1a h1r1).1
        · exact (h1b (by omega)).1
      have h2r' : cycleUniqueEdgeX R hm e r X k₂ y < ((m - k₂.val : ℕ) : ℝ) := (h2b (by omega)).2
      have : ((m - k₂.val : ℕ) : ℝ) ≤ ((m - (k₁.val + 1) : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      linarith

/-- **Unique-Extrema Cycle Lemma (`main.tex:899-906`)**: if `R` is a cycle Reeb graph with a unique
global maximum `tStar` and a unique global minimum `bStar`, then `R` admits a crossing-free
straight-line Reeb drawing. -/
theorem exists_planar_straightLine_drawing_of_cycle_unique_extrema {V : Type*} (R : ReebGraph V)
    (hC : IsCycleGraph R.graph) (tStar bStar : V)
    (ht_max : ∀ v : V, R.height v ≤ R.height tStar)
    (ht_uniq : ∀ v : V, R.height v = R.height tStar → v = tStar)
    (hb_min : ∀ v : V, R.height bStar ≤ R.height v)
    (hb_uniq : ∀ v : V, R.height v = R.height bStar → v = bStar) :
    ∃ D : ReebDrawing R, D.IsStraightLine ∧ D.crossingCount = 0 := by
  obtain ⟨m, hm, e₀, he₀⟩ := hC
  obtain ⟨e, he0, he⟩ := cycle_shift hm e₀ he₀ (e₀.symm bStar)
  have hb0 : e ⟨0, by omega⟩ = bStar := by rw [he0]; simp
  let r_fin : Fin m := e.symm tStar
  set r := r_fin.val
  have hr_lt : r < m := r_fin.isLt
  have htb_ne : tStar ≠ bStar := by
    intro heq
    have h01 : R.graph.Adj (e ⟨0, by omega⟩) (e ⟨1, by omega⟩) :=
      (he _ _).mpr (Or.inl (by dsimp only; exact Nat.mod_eq_of_lt (by omega)))
    have h1 := R.height_ne_of_adj h01
    have h2 : R.height (e ⟨1, by omega⟩) = R.height bStar :=
      le_antisymm (heq ▸ ht_max _) (hb_min _)
    exact h1 (by rw [hb0, h2])
  have hr_pos : 0 < r := by
    by_contra h0
    have hr0 : r_fin = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
    have : tStar = bStar := by rw [← hb0, ← hr0]; simp [r_fin]
    exact htb_ne this
  have het : e ⟨r, hr_lt⟩ = tStar := by simp [r, r_fin]
  have hlt_bt : R.height bStar < R.height tStar :=
    lt_of_le_of_ne (hb_min tStar) (fun h ↦ htb_ne (hb_uniq tStar h.symm))
  have hstrict : ∀ i : Fin m, i.val ≠ 0 → i.val ≠ r →
      R.height bStar < R.height (e i) ∧ R.height (e i) < R.height tStar := by
    intro i hi0 hir
    refine ⟨lt_of_le_of_ne (hb_min _) (fun h ↦ hi0 ?_),
      lt_of_le_of_ne (ht_max _) (fun h ↦ hir ?_)⟩
    · have : e i = e ⟨0, by omega⟩ := (hb_uniq _ h.symm).trans hb0.symm
      exact congrArg Fin.val (e.injective this)
    · have : e i = e ⟨r, hr_lt⟩ := (ht_uniq _ h).trans het.symm
      exact congrArg Fin.val (e.injective this)
  let S_nt : Finset (Fin m) := Finset.univ.filter (fun i : Fin m ↦ i.val ≠ r)
  have hS_ne : S_nt.Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩⟩
  let M : ℝ := S_nt.sup' hS_ne (fun i ↦ R.height (e i))
  have hM_lt : M < R.height tStar := by
    rw [Finset.sup'_lt_iff]
    intro i hi
    have hir : i.val ≠ r := (Finset.mem_filter.mp hi).2
    by_cases hi0 : i.val = 0
    · have : e i = bStar := by rw [← hb0]; congr 1; exact Fin.ext hi0
      rw [this]; exact hlt_bt
    · exact (hstrict i hi0 hir).2
  have hle_M : ∀ i : Fin m, i.val ≠ r → R.height (e i) ≤ M := fun i hir ↦
    Finset.le_sup' (fun i ↦ R.height (e i)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hir⟩)
  let X : ℝ := (m : ℝ) * (R.height tStar - R.height bStar) / (R.height tStar - M) + (m : ℝ) + 1
  have hgap : 0 < R.height tStar - M := sub_pos.mpr hM_lt
  have hX_gt_m : (m : ℝ) < X := by
    have h1 : 0 ≤ (m : ℝ) * (R.height tStar - R.height bStar) / (R.height tStar - M) :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hgap.le
    dsimp only [X]; linarith
  let xPos : V → ℝ := fun v ↦ cycleUniqueXFun m r X (e.symm v)
  have hx_left_anti : ∀ i j : Fin m, 0 < i.val → i.val < j.val → j.val < r →
      cycleUniqueXFun m r X j < cycleUniqueXFun m r X i := by
    intro i j hi0 hij hjr
    simp only [cycleUniqueXFun, show i.val ≠ 0 by omega, show i.val ≠ r by omega,
      show i.val < r by omega, show j.val ≠ 0 by omega, show j.val ≠ r by omega, hjr,
      show i.val + 1 ≠ r by omega, ↓reduceIte]
    split_ifs
    · have : (i.val : ℝ) < (m : ℝ) := Nat.cast_lt.mpr i.isLt; linarith
    · have : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij; linarith
  have hx_right_anti : ∀ i j : Fin m, r < i.val → i.val < j.val →
      cycleUniqueXFun m r X j < cycleUniqueXFun m r X i := by
    intro i j hri hij
    simp only [cycleUniqueXFun, show i.val ≠ 0 by omega, show i.val ≠ r by omega,
      show ¬ i.val < r by omega, show j.val ≠ 0 by omega, show j.val ≠ r by omega,
      show ¬ j.val < r by omega, show j.val ≠ r + 1 by omega, ↓reduceIte]
    split_ifs
    · have : ((m - j.val : ℕ) : ℝ) < (m : ℝ) := Nat.cast_lt.mpr (by have := j.isLt; omega)
      linarith
    · exact Nat.cast_lt.mpr (by have := j.isLt; omega)
  have hinj : Function.Injective (fun v ↦ (xPos v, R.height v)) := by
    intro u v h
    have hx : cycleUniqueXFun m r X (e.symm u) = cycleUniqueXFun m r X (e.symm v) :=
      congrArg Prod.fst h
    have hy : R.height u = R.height v := congrArg Prod.snd h
    suffices hfin : e.symm u = e.symm v from e.symm.injective hfin
    set i := e.symm u; set j := e.symm v
    by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
    · exact Fin.ext (by omega)
    · by_cases hjr : j.val = r
      · exfalso
        have hu : u = bStar := by
          rw [← hb0]; simpa [i] using congrArg e (Fin.ext hi0 : i = ⟨0, by omega⟩)
        have hv : v = tStar := by
          rw [← het]; simpa [j] using congrArg e (Fin.ext hjr : j = ⟨r, hr_lt⟩)
        rw [hu, hv] at hy; exact hlt_bt.ne hy
      · exfalso
        have hxi : cycleUniqueXFun m r X i = 0 := by simp [cycleUniqueXFun, hi0]
        rw [hxi] at hx
        rcases lt_or_gt_of_ne hjr with hlt | hgt
        · linarith [cycleUniqueXFun_left_neg hX_gt_m j (by omega) hlt]
        · linarith [cycleUniqueXFun_right_pos hX_gt_m j hgt]
    · by_cases hir : i.val = r
      · exfalso
        have hu : u = tStar := by
          rw [← het]; simpa [i] using congrArg e (Fin.ext hir : i = ⟨r, hr_lt⟩)
        have hv : v = bStar := by
          rw [← hb0]; simpa [j] using congrArg e (Fin.ext hj0 : j = ⟨0, by omega⟩)
        rw [hu, hv] at hy; exact hlt_bt.ne' hy
      · exfalso
        have hxj : cycleUniqueXFun m r X j = 0 := by simp [cycleUniqueXFun, hj0]
        rw [hxj] at hx
        rcases lt_or_gt_of_ne hir with hlt | hgt
        · linarith [cycleUniqueXFun_left_neg hX_gt_m i (by omega) hlt]
        · linarith [cycleUniqueXFun_right_pos hX_gt_m i hgt]
    · by_cases hir : i.val = r <;> by_cases hjr : j.val = r
      · exact Fin.ext (by omega)
      · exfalso
        have hxi : cycleUniqueXFun m r X i = 0 := by simp [cycleUniqueXFun, hir]
        rw [hxi] at hx
        rcases lt_or_gt_of_ne hjr with hlt | hgt
        · linarith [cycleUniqueXFun_left_neg hX_gt_m j (by omega) hlt]
        · linarith [cycleUniqueXFun_right_pos hX_gt_m j hgt]
      · exfalso
        have hxj : cycleUniqueXFun m r X j = 0 := by simp [cycleUniqueXFun, hjr]
        rw [hxj] at hx
        rcases lt_or_gt_of_ne hir with hlt | hgt
        · linarith [cycleUniqueXFun_left_neg hX_gt_m i (by omega) hlt]
        · linarith [cycleUniqueXFun_right_pos hX_gt_m i hgt]
      · rcases lt_or_gt_of_ne hir with hil | hig <;> rcases lt_or_gt_of_ne hjr with hjl | hjg
        · rcases lt_trichotomy i.val j.val with hlt | heq | hgt
          · linarith [hx_left_anti i j (by omega) hlt hjl]
          · exact Fin.ext heq
          · linarith [hx_left_anti j i (by omega) hgt hil]
        · linarith [cycleUniqueXFun_left_neg hX_gt_m i (by omega) hil,
            cycleUniqueXFun_right_pos hX_gt_m j hjg]
        · linarith [cycleUniqueXFun_left_neg hX_gt_m j (by omega) hjl,
            cycleUniqueXFun_right_pos hX_gt_m i hig]
        · rcases lt_trichotomy i.val j.val with hlt | heq | hgt
          · linarith [hx_right_anti i j hig hlt]
          · exact Fin.ext heq
          · linarith [hx_right_anti j i hjg hgt]
  have hedge_ori : ∀ {u v : V} (_ : R.graph.Adj u v),
      ∃ k : Fin m, s(u, v) = s(e k, e ⟨(k.val + 1) % m, Nat.mod_lt _ (by omega)⟩) ∧
        R.lo u v = R.lo (e k) (e ⟨(k.val + 1) % m, Nat.mod_lt _ (by omega)⟩) ∧
        R.hi u v = R.hi (e k) (e ⟨(k.val + 1) % m, Nat.mod_lt _ (by omega)⟩) ∧
        ∀ y, linearInterp (xPos u) (R.height u) (xPos v) (R.height v) y =
          cycleUniqueEdgeX R hm e r X k y := by
    intro u v h
    have h' : R.graph.Adj (e (e.symm u)) (e (e.symm v)) := by simpa using h
    rcases (he (e.symm u) (e.symm v)).mp h' with hstep | hstep
    · have hv : (⟨((e.symm u).val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = e.symm v :=
        Fin.ext hstep
      refine ⟨e.symm u, by simp [hv], by simp [hv], by simp [hv], fun y ↦ ?_⟩
      simp [xPos, cycleUniqueEdgeX, hv]
    · have hu : (⟨((e.symm v).val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = e.symm u :=
        Fin.ext hstep
      refine ⟨e.symm v, by simp [hu, Sym2.eq_swap], by simp [hu, ReebGraph.lo_symm],
        by simp [hu, ReebGraph.hi_symm], fun y ↦ ?_⟩
      rw [← linearInterp_symm (R.height_ne_of_adj h)]
      simp [xPos, cycleUniqueEdgeX, hu]
  have havoid : ∀ ⦃u v : V⦄ (_ : R.graph.Adj u v) (w : V),
      R.lo u v < R.height w → R.height w < R.hi u v →
      linearInterp (xPos u) (R.height u) (xPos v) (R.height v) (R.height w) ≠ xPos w := by
    intro u v hadj w hlo hhi
    obtain ⟨k, _, hlo_k, hhi_k, hx_k⟩ := hedge_ori hadj
    rw [hlo_k] at hlo; rw [hhi_k] at hhi; rw [hx_k]
    have hhw : R.height w = R.height (e (e.symm w)) := by simp
    rw [hhw] at hlo hhi ⊢
    exact cycleUnique_avoid R hm e he hr_pos hr_lt hb0 het ht_max hb_min hlt_bt hstrict
      hM_lt hle_M rfl hX_gt_m k (e.symm w) hlo hhi
  let D := ReebDrawing.ofStraightLine R xPos hinj havoid
  refine ⟨D, ReebDrawing.ofStraightLine_isStraightLine R xPos hinj havoid, ?_⟩
  rw [ReebDrawing.crossingCount_eq_zero_iff]
  intro u₁ v₁ u₂ v₂ h₁ h₂ hne y hlo₁ hhi₁ hlo₂ hhi₂ hx
  obtain ⟨k₁, hs₁, hlo₁', hhi₁', hx₁⟩ := hedge_ori h₁
  obtain ⟨k₂, hs₂, hlo₂', hhi₂', hx₂⟩ := hedge_ori h₂
  rw [hlo₁'] at hlo₁; rw [hhi₁'] at hhi₁; rw [hlo₂'] at hlo₂; rw [hhi₂'] at hhi₂
  have hxeq : cycleUniqueEdgeX R hm e r X k₁ y = cycleUniqueEdgeX R hm e r X k₂ y := by
    simpa [D, hx₁, hx₂] using hx
  rcases lt_trichotomy k₁.val k₂.val with hlt | heq | hgt
  · exact cycleUnique_no_cross R hm e he hr_pos hr_lt het hb_min hlt_bt hstrict
      hM_lt hle_M rfl hX_gt_m k₁ k₂ hlt hlo₁ hhi₁ hlo₂ hhi₂ hxeq
  · have hk : k₁ = k₂ := Fin.ext heq; subst hk; exact hne (hs₁.trans hs₂.symm)
  · exact cycleUnique_no_cross R hm e he hr_pos hr_lt het hb_min hlt_bt hstrict
      hM_lt hle_M rfl hX_gt_m k₂ k₁ hgt hlo₂ hhi₂ hlo₁ hhi₁ hxeq.symm

end

end Papers.arxiv_2504_21329
