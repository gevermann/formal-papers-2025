module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaipattana Juntarapomdach, Teeradej
   Kittipassorn, "Transparent Rectangle Visibility Graphs", arXiv:2506.14522,
   https://arxiv.org/abs/2506.14522v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_14522.TorusAndCycleDefs

import Mathlib.Tactic.Ring

/-!
# Cycles, Powers of Cycles, and $D^1_n$ as Transparent Rectangle Visibility Graphs

This module formalizes the positive transparent rectangle visibility graph (TRVG) constructions for
cycles $C_n$, powers of cycles $C^a_n$, and complements $D^1_n = \overline{C_n}$ of cycles in
Section 6 of `TRVGs.tex` (`arXiv:2506.14522`), proved under standard
Lean axioms.

## Main declarations

- **Powers of cycles (`cyclePower`)**: `cyclePowerRect`,
  `pairwise_nonOverlapping_cyclePowerRect`, `trvgGraph_cyclePowerRect`, `isTRVG_cyclePower`.
- **Cycles (`cycleGraph`)**: `cycleGraphRect`, `pairwise_nonOverlapping_cycleGraphRect`,
  `trvgGraph_cycleGraphRect`, `isTRVG_cycleGraph`.
- **Complement of a cycle (`cyclePowerCompl n 1`)**: `cyclePowerComplOneOddIso`,
  `isTRVG_cyclePowerCompl_one_odd`, `cyclePowerComplOneEvenRect`,
  `isBoundingBox_cyclePowerComplOneEvenRect_evenPrefix`,
  `isBoundingBox_cyclePowerComplOneEvenRect_oddPrefix`,
  `pairwise_nonOverlapping_cyclePowerComplOneEvenRect`, `trvgGraph_cyclePowerComplOneEvenRect`,
  `isTRVG_cyclePowerCompl_one_even`, `isTRVG_cyclePowerCompl_one`.

## Source correspondence

- `TRVGs.tex` (`arXiv:2506.14522`, Section 6 `\label{secpoc}`,
  lines 1066–1225):
  - Theorem 1(iii) (`\label{thm:istrvg}`, Figure 13 `\label{fig:circle}`): `cycleGraphRect`,
    `trvgGraph_cycleGraphRect`, `isTRVG_cycleGraph`.
  - Theorem 6(i) (`\label{thm:poc}`, Figure 14 `\label{fig:c^a_n}`): `cyclePowerRect`,
    `trvgGraph_cyclePowerRect`, `isTRVG_cyclePower`.
  - Theorem 6(ii) (`\label{thm:poc}`, Figure 15 `\label{fig:k1reg}`): `cyclePowerComplOneOddIso`,
    `cyclePowerComplOneEvenRect`, `trvgGraph_cyclePowerComplOneEvenRect`,
    `isTRVG_cyclePowerCompl_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_14522

open SimpleGraph

/-! ### Integer-grid rectangle comparison helpers -/

private lemma nonOverlapping_nat_iff {x₁ x₂ y₁ y₂ x₁' x₂' y₁' y₂' : ℕ}
    {hx : (x₁ : ℝ) < x₂} {hy : (y₁ : ℝ) < y₂}
    {hx' : (x₁' : ℝ) < x₂'} {hy' : (y₁' : ℝ) < y₂'} :
    (PlaneRect.mk x₁ x₂ y₁ y₂ hx hy).NonOverlapping
      (PlaneRect.mk x₁' x₂' y₁' y₂' hx' hy') ↔
      x₂ ≤ x₁' ∨ x₂' ≤ x₁ ∨ y₂ ≤ y₁' ∨ y₂' ≤ y₁ := by
  rw [PlaneRect.nonOverlapping_iff]
  simp only [Nat.cast_le]

private lemma see_nat_iff {x₁ x₂ y₁ y₂ x₁' x₂' y₁' y₂' : ℕ}
    {hx : (x₁ : ℝ) < x₂} {hy : (y₁ : ℝ) < y₂}
    {hx' : (x₁' : ℝ) < x₂'} {hy' : (y₁' : ℝ) < y₂'} :
    (PlaneRect.mk x₁ x₂ y₁ y₂ hx hy).See
      (PlaneRect.mk x₁' x₂' y₁' y₂' hx' hy') ↔
      (y₁ < y₂' ∧ y₁' < y₂) ∨ (x₁ < x₂' ∧ x₁' < x₂) := by
  rw [PlaneRect.see_iff]
  simp only [Nat.cast_lt]

private lemma covers_nat_iff {x₁ x₂ y₁ y₂ x₁' x₂' y₁' y₂' : ℕ}
    {hx : (x₁ : ℝ) < x₂} {hy : (y₁ : ℝ) < y₂}
    {hx' : (x₁' : ℝ) < x₂'} {hy' : (y₁' : ℝ) < y₂'} :
    (PlaneRect.mk x₁ x₂ y₁ y₂ hx hy).Covers
      (PlaneRect.mk x₁' x₂' y₁' y₂' hx' hy') ↔
      x₁ ≤ x₁' ∧ x₂' ≤ x₂ ∧ y₁ ≤ y₁' ∧ y₂' ≤ y₂ := by
  rw [PlaneRect.covers_iff]
  simp only [Nat.cast_le]

/-! ### Powers of cycles $C^a_n$ (Theorem 6(i), Figure 14) -/

/-- Explicit plane rectangle representation of `cyclePower n a` when `2 * a + 2 ≤ n`:
vertices `u < n - a` are placed at `[u, u + 1] × [u, u + a + 1]`, and vertices `u = n - a + k`
(`0 ≤ k < a`) are placed at `[n - 2a + k, n - a] × [k, k + 1]`. -/
def cyclePowerRect (n a : ℕ) (hn : 2 * a + 2 ≤ n) (u : Fin n) : PlaneRect :=
  if hu : u.1 < n - a then
    ⟨(u.1 : ℕ), (u.1 + 1 : ℕ), (u.1 : ℕ), (u.1 + a + 1 : ℕ),
      Nat.cast_lt.mpr (by omega), Nat.cast_lt.mpr (by omega)⟩
  else
    let k := u.1 - (n - a)
    ⟨(n - 2 * a + k : ℕ), (n - a : ℕ), (k : ℕ), (k + 1 : ℕ),
      Nat.cast_lt.mpr (by omega), Nat.cast_lt.mpr (by omega)⟩

private lemma cyclePowerRect_of_lt {n a : ℕ} (hn : 2 * a + 2 ≤ n) {u : Fin n}
    (hu : u.1 < n - a) :
    cyclePowerRect n a hn u =
      ⟨(u.1 : ℕ), (u.1 + 1 : ℕ), (u.1 : ℕ), (u.1 + a + 1 : ℕ),
        Nat.cast_lt.mpr (by omega), Nat.cast_lt.mpr (by omega)⟩ := by
  simp [cyclePowerRect, hu]

private lemma cyclePowerRect_of_ge {n a : ℕ} (hn : 2 * a + 2 ≤ n) {u : Fin n} {k : ℕ}
    (hu : u.1 = n - a + k) :
    cyclePowerRect n a hn u =
      ⟨(n - 2 * a + k : ℕ), (n - a : ℕ), (k : ℕ), (k + 1 : ℕ),
        Nat.cast_lt.mpr (by omega), Nat.cast_lt.mpr (by omega)⟩ := by
  have hnot : ¬ u.1 < n - a := by omega
  have hsub : u.1 - (n - a) = k := by omega
  simp [cyclePowerRect, hnot, hsub]

private lemma cyclePower_vertex_cases {n a : ℕ} (u : Fin n) :
    u.1 < n - a ∨ ∃ k < a, u.1 = n - a + k := by
  by_cases hu : u.1 < n - a
  · exact Or.inl hu
  · exact Or.inr ⟨u.1 - (n - a), by omega, by omega⟩

private lemma nonOverlapping_cyclePowerRect_of_lt {n a : ℕ} (hn : 2 * a + 2 ≤ n)
    {u v : Fin n} (hlt : u.1 < v.1) :
    (cyclePowerRect n a hn u).NonOverlapping (cyclePowerRect n a hn v) := by
  rcases cyclePower_vertex_cases (a := a) u with hu | ⟨k₁, hk₁, hu⟩ <;>
    rcases cyclePower_vertex_cases (a := a) v with hv | ⟨k₂, hk₂, hv⟩
  · rw [cyclePowerRect_of_lt hn hu, cyclePowerRect_of_lt hn hv, nonOverlapping_nat_iff]; omega
  · rw [cyclePowerRect_of_lt hn hu, cyclePowerRect_of_ge hn hv, nonOverlapping_nat_iff]; omega
  · omega
  · rw [cyclePowerRect_of_ge hn hu, cyclePowerRect_of_ge hn hv, nonOverlapping_nat_iff]; omega

/-- The rectangles in `cyclePowerRect n a hn` are pairwise non-overlapping. -/
theorem pairwise_nonOverlapping_cyclePowerRect (n a : ℕ) (hn : 2 * a + 2 ≤ n) :
    Pairwise fun u v ↦ (cyclePowerRect n a hn u).NonOverlapping (cyclePowerRect n a hn v) := by
  intro u v huv
  rcases lt_trichotomy u.1 v.1 with hlt | heq | hgt
  · exact nonOverlapping_cyclePowerRect_of_lt hn hlt
  · exact absurd (Fin.ext heq) huv
  · exact (nonOverlapping_cyclePowerRect_of_lt hn hgt).symm

private lemma see_cyclePowerRect_iff_of_lt {n a : ℕ} (hn : 2 * a + 2 ≤ n)
    {u v : Fin n} (hlt : u.1 < v.1) :
    (cyclePowerRect n a hn u).See (cyclePowerRect n a hn v) ↔ cyclicDist n u v ≤ a := by
  rw [cyclicDist_eq_min_sub, ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h]
  rcases cyclePower_vertex_cases (a := a) u with hu | ⟨k₁, hk₁, hu⟩ <;>
    rcases cyclePower_vertex_cases (a := a) v with hv | ⟨k₂, hk₂, hv⟩
  · rw [cyclePowerRect_of_lt hn hu, cyclePowerRect_of_lt hn hv, see_nat_iff]; omega
  · rw [cyclePowerRect_of_lt hn hu, cyclePowerRect_of_ge hn hv, see_nat_iff]; omega
  · omega
  · rw [cyclePowerRect_of_ge hn hu, cyclePowerRect_of_ge hn hv, see_nat_iff]; omega

/-- The transparent rectangle visibility graph of `cyclePowerRect n a hn` is `cyclePower n a`. -/
theorem trvgGraph_cyclePowerRect (n a : ℕ) (hn : 2 * a + 2 ≤ n) :
    trvgGraph (cyclePowerRect n a hn) = cyclePower n a := by
  ext u v
  rw [trvgGraph_adj, cyclePower_adj]
  rcases lt_trichotomy u.1 v.1 with hlt | heq | hgt
  · have hne : u ≠ v := fun h ↦ by subst h; omega
    exact ⟨fun ⟨_, h⟩ ↦ ⟨hne, (see_cyclePowerRect_iff_of_lt hn hlt).mp h⟩,
      fun ⟨_, h⟩ ↦ ⟨hne, (see_cyclePowerRect_iff_of_lt hn hlt).mpr h⟩⟩
  · simp [Fin.ext heq]
  · have hne : u ≠ v := fun h ↦ by subst h; omega
    rw [cyclicDist_comm]
    exact ⟨fun ⟨_, h⟩ ↦ ⟨hne, (see_cyclePowerRect_iff_of_lt hn hgt).mp h.symm⟩,
      fun ⟨_, h⟩ ↦ ⟨hne, ((see_cyclePowerRect_iff_of_lt hn hgt).mpr h).symm⟩⟩

/-- Every power of a cycle `cyclePower n a` is a transparent rectangle visibility graph. -/
theorem isTRVG_cyclePower (n a : ℕ) : IsTRVG (cyclePower n a) := by
  rcases eq_or_ne a 0 with rfl | ha
  · change IsTRVG ((cycleGraph n).graphPower 0)
    rw [graphPower_zero]
    exact isTRVG_bot_of_finite
  · by_cases hle : n ≤ 2 * a + 1
    · rw [cyclePower_eq_top_of_le hle]
      exact isTRVG_top_of_finite
    · have hn : 2 * a + 2 ≤ n := by omega
      rw [isTRVG_def]
      exact ⟨cyclePowerRect n a hn, pairwise_nonOverlapping_cyclePowerRect n a hn,
        (trvgGraph_cyclePowerRect n a hn).symm⟩

/-! ### Cycles $C_n$ (Theorem 1(iii), Figure 13) -/

/-- Explicit staircase plane rectangle representation of `cycleGraph n` for `4 ≤ n`, obtained as
the `a = 1` specialization of `cyclePowerRect`. -/
def cycleGraphRect (n : ℕ) (hn : 4 ≤ n) : Fin n → PlaneRect :=
  cyclePowerRect n 1 hn

/-- Definitional unfolding of `cycleGraphRect`. -/
lemma cycleGraphRect_def (n : ℕ) (hn : 4 ≤ n) :
    cycleGraphRect n hn = cyclePowerRect n 1 hn := by rfl

/-- Pairwise non-overlapping property of `cycleGraphRect`. -/
theorem pairwise_nonOverlapping_cycleGraphRect (n : ℕ) (hn : 4 ≤ n) :
    Pairwise fun u v ↦ (cycleGraphRect n hn u).NonOverlapping (cycleGraphRect n hn v) :=
  pairwise_nonOverlapping_cyclePowerRect n 1 hn

/-- The transparent rectangle visibility graph of `cycleGraphRect n hn` is `cycleGraph n`. -/
theorem trvgGraph_cycleGraphRect (n : ℕ) (hn : 4 ≤ n) :
    trvgGraph (cycleGraphRect n hn) = cycleGraph n :=
  (trvgGraph_cyclePowerRect n 1 hn).trans (graphPower_one (cycleGraph n))

/-- Every cycle graph `cycleGraph n` is a transparent rectangle visibility graph. -/
theorem isTRVG_cycleGraph (n : ℕ) : IsTRVG (cycleGraph n) := by
  rw [← graphPower_one (cycleGraph n)]
  exact isTRVG_cyclePower n 1

/-! ### Odd $D^1_{2m+1}$ via stride-$m$ isomorphism to $C^{m-1}_{2m+1}$ (Theorem 6(ii), odd case) -/

private def mulModFin (m k : ℕ) (u : Fin (2 * m + 1)) : Fin (2 * m + 1) :=
  ⟨(k * u.1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩

private lemma mul_two_mul_sub_one_odd {m : ℕ} (hm : 1 ≤ m) :
    (2 * m - 1) * m = 1 + (2 * m + 1) * (m - 1) := by
  rcases m with _ | d
  · omega
  · rw [show 2 * (d + 1) - 1 = 2 * d + 1 by omega, show d + 1 - 1 = d by omega]
    ring

private lemma mulModFin_left_inv {m : ℕ} (hm : 1 ≤ m) (u : Fin (2 * m + 1)) :
    mulModFin m (2 * m - 1) (mulModFin m m u) = u := by
  ext
  dsimp [mulModFin]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, mul_two_mul_sub_one_odd hm,
    Nat.right_distrib, one_mul, Nat.mul_assoc, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt u.isLt]

private lemma mulModFin_right_inv {m : ℕ} (hm : 1 ≤ m) (u : Fin (2 * m + 1)) :
    mulModFin m m (mulModFin m (2 * m - 1) u) = u := by
  ext
  dsimp [mulModFin]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_comm m (2 * m - 1),
    mul_two_mul_sub_one_odd hm, Nat.right_distrib, one_mul, Nat.mul_assoc,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt u.isLt]

private lemma mulModFin_cyclicSub (m k : ℕ) (u v : Fin (2 * m + 1)) :
    ((mulModFin m k u).1 + (2 * m + 1) - (mulModFin m k v).1) % (2 * m + 1) =
      (k * ((u.1 + (2 * m + 1) - v.1) % (2 * m + 1))) % (2 * m + 1) := by
  rw [Nat.mul_mod k _ (2 * m + 1), Nat.mod_mod, ← Nat.mul_mod]
  refine Nat.ModEq.add_right_cancel' (k * v.1) ?_
  have hv_lt : (mulModFin m k v).1 < 2 * m + 1 := (mulModFin m k v).isLt
  have h1 : Nat.ModEq (2 * m + 1)
      (((mulModFin m k u).1 + (2 * m + 1) - (mulModFin m k v).1) + k * v.1)
      (((mulModFin m k u).1 + (2 * m + 1) - (mulModFin m k v).1) + (mulModFin m k v).1) :=
    Nat.ModEq.add_left _ (Nat.mod_modEq (k * v.1) (2 * m + 1)).symm
  rw [show (mulModFin m k u).1 + (2 * m + 1) - (mulModFin m k v).1 + (mulModFin m k v).1 =
    (mulModFin m k u).1 + (2 * m + 1) by omega] at h1
  have h2 : Nat.ModEq (2 * m + 1) ((mulModFin m k u).1 + (2 * m + 1))
      (k * u.1 + k * (2 * m + 1)) := by
    change ((k * u.1) % (2 * m + 1) + (2 * m + 1)) % (2 * m + 1) =
      (k * u.1 + k * (2 * m + 1)) % (2 * m + 1)
    rw [Nat.add_mod_right, Nat.mod_mod, Nat.add_mul_mod_self_right]
  have hrhs : k * (u.1 + (2 * m + 1) - v.1) + k * v.1 = k * u.1 + k * (2 * m + 1) := by
    have := v.isLt
    rw [← Nat.left_distrib, show u.1 + (2 * m + 1) - v.1 + v.1 = u.1 + (2 * m + 1) by omega,
      Nat.left_distrib]
  rw [hrhs]
  exact h1.trans h2

private lemma odd_cyclicSub_pos_and_sum {m : ℕ} {u v : Fin (2 * m + 1)} (huv : u ≠ v) :
    1 ≤ (u.1 + (2 * m + 1) - v.1) % (2 * m + 1) ∧
      1 ≤ (v.1 + (2 * m + 1) - u.1) % (2 * m + 1) ∧
      (u.1 + (2 * m + 1) - v.1) % (2 * m + 1) +
        (v.1 + (2 * m + 1) - u.1) % (2 * m + 1) = 2 * m + 1 := by
  have hu := u.isLt
  have hv := v.isLt
  have hne : u.1 ≠ v.1 := Fin.val_ne_of_ne huv
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : (u.1 + (2 * m + 1) - v.1) % (2 * m + 1) = (2 * m + 1) - (v.1 - u.1) := by
      rw [show u.1 + (2 * m + 1) - v.1 = (2 * m + 1) - (v.1 - u.1) by omega,
        Nat.mod_eq_of_lt (by omega)]
    have h2 : (v.1 + (2 * m + 1) - u.1) % (2 * m + 1) = v.1 - u.1 := by
      rw [show v.1 + (2 * m + 1) - u.1 = (v.1 - u.1) + (2 * m + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  · have h1 : (u.1 + (2 * m + 1) - v.1) % (2 * m + 1) = u.1 - v.1 := by
      rw [show u.1 + (2 * m + 1) - v.1 = (u.1 - v.1) + (2 * m + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : (v.1 + (2 * m + 1) - u.1) % (2 * m + 1) = (2 * m + 1) - (u.1 - v.1) := by
      rw [show v.1 + (2 * m + 1) - u.1 = (2 * m + 1) - (u.1 - v.1) by omega,
        Nat.mod_eq_of_lt (by omega)]
    omega

private lemma mulModFin_cyclicSub_eq_m_iff {m : ℕ} (hm : 1 ≤ m) (u v : Fin (2 * m + 1)) :
    ((mulModFin m m u).1 + (2 * m + 1) - (mulModFin m m v).1) % (2 * m + 1) = m ↔
      (u.1 + (2 * m + 1) - v.1) % (2 * m + 1) = 1 := by
  constructor
  · intro h
    have hinv := mulModFin_cyclicSub m (2 * m - 1) (mulModFin m m u) (mulModFin m m v)
    rw [h] at hinv
    rw [mulModFin_left_inv hm u, mulModFin_left_inv hm v, mul_two_mul_sub_one_odd hm,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (a := 1) (by omega)] at hinv
    exact hinv
  · intro h
    rw [mulModFin_cyclicSub, h, Nat.mul_one, Nat.mod_eq_of_lt (by omega)]

/-- Explicit graph isomorphism `cyclePowerCompl (2 * m + 1) 1 ≃g cyclePower (2 * m + 1) (m - 1)`
for `1 ≤ m`, induced on `Fin (2 * m + 1)` by multiplication by `m` modulo `2 * m + 1` with inverse
multiplication by `2 * m - 1`. -/
def cyclePowerComplOneOddIso (m : ℕ) (hm : 1 ≤ m) :
    cyclePowerCompl (2 * m + 1) 1 ≃g cyclePower (2 * m + 1) (m - 1) where
  toFun := mulModFin m m
  invFun := mulModFin m (2 * m - 1)
  left_inv := mulModFin_left_inv hm
  right_inv := mulModFin_right_inv hm
  map_rel_iff' := by
    intro u v
    let e : Equiv.Perm (Fin (2 * m + 1)) :=
      ⟨mulModFin m m, mulModFin m (2 * m - 1), mulModFin_left_inv hm, mulModFin_right_inv hm⟩
    change (cyclePower (2 * m + 1) (m - 1)).Adj (mulModFin m m u) (mulModFin m m v) ↔
      (cyclePowerCompl (2 * m + 1) 1).Adj u v
    rw [cyclePower_adj, cyclePowerCompl_adj]
    by_cases huv : u = v
    · subst huv; simp
    · have heuv : mulModFin m m u ≠ mulModFin m m v := e.injective.ne huv
      have hsum_u := odd_cyclicSub_pos_and_sum huv
      have hsum_eu := odd_cyclicSub_pos_and_sum heuv
      have hm1 := mulModFin_cyclicSub_eq_m_iff hm u v
      have hm2 := mulModFin_cyclicSub_eq_m_iff hm v u
      rw [cyclicDist_def, cyclicDist_def]
      omega

@[simp]
lemma cyclePowerComplOneOddIso_apply_val (m : ℕ) (hm : 1 ≤ m) (u : Fin (2 * m + 1)) :
    (cyclePowerComplOneOddIso m hm u).1 = (m * u.1) % (2 * m + 1) := by rfl

@[simp]
lemma cyclePowerComplOneOddIso_symm_apply_val (m : ℕ) (hm : 1 ≤ m) (u : Fin (2 * m + 1)) :
    ((cyclePowerComplOneOddIso m hm).symm u).1 = ((2 * m - 1) * u.1) % (2 * m + 1) := by rfl

/-- For every `m : ℕ`, `cyclePowerCompl (2 * m + 1) 1` is a transparent rectangle visibility
graph. -/
theorem isTRVG_cyclePowerCompl_one_odd (m : ℕ) : IsTRVG (cyclePowerCompl (2 * m + 1) 1) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [cyclePowerCompl_eq_bot_of_le (by omega)]
    exact isTRVG_bot_of_finite
  · exact IsTRVG.of_iso (cyclePowerComplOneOddIso m (by omega))
      (isTRVG_cyclePower (2 * m + 1) (m - 1))

/-! ### Even $D^1_{2m}$ spiral construction (Theorem 6(ii), Figure 15) -/

/-- Explicit spiral plane rectangle representation of `cyclePowerCompl (2 * m) 1` for `2 ≤ m`:
- `u = 0` maps to `[0, 1] × [0, 1]`;
- `u = 1` maps to `[1, 2] × [1, 2]`;
- `u = 2 * m - 1` maps to `[1, m] × [m, m + 1]`;
- even `u = 2 * k` (`1 ≤ k ≤ m - 1`) maps to `[k + 1, k + 2] × [0, k]`;
- odd `u = 2 * k - 1` (`2 ≤ k ≤ m - 1`) maps to `[0, k] × [k, k + 1]`. -/
def cyclePowerComplOneEvenRect (m : ℕ) (hm : 2 ≤ m) (u : Fin (2 * m)) : PlaneRect :=
  if h0 : u.1 = 0 then
    ⟨(0 : ℕ), (1 : ℕ), (0 : ℕ), (1 : ℕ), Nat.cast_lt.mpr (by omega), Nat.cast_lt.mpr (by omega)⟩
  else if h1 : u.1 = 1 then
    ⟨(1 : ℕ), (2 : ℕ), (1 : ℕ), (2 : ℕ), Nat.cast_lt.mpr (by omega), Nat.cast_lt.mpr (by omega)⟩
  else if hlast : u.1 = 2 * m - 1 then
    ⟨(1 : ℕ), (m : ℕ), (m : ℕ), (m + 1 : ℕ),
      Nat.cast_lt.mpr (by omega), Nat.cast_lt.mpr (by omega)⟩
  else if heven : u.1 % 2 = 0 then
    let k := u.1 / 2
    ⟨(k + 1 : ℕ), (k + 2 : ℕ), (0 : ℕ), (k : ℕ),
      Nat.cast_lt.mpr (by omega), Nat.cast_lt.mpr (by omega)⟩
  else
    let k := (u.1 + 1) / 2
    ⟨(0 : ℕ), (k : ℕ), (k : ℕ), (k + 1 : ℕ),
      Nat.cast_lt.mpr (by omega), Nat.cast_lt.mpr (by omega)⟩

private lemma evenRect_of_zero {m : ℕ} (hm : 2 ≤ m) {u : Fin (2 * m)} (hu : u.1 = 0) :
    cyclePowerComplOneEvenRect m hm u =
      ⟨(0 : ℕ), (1 : ℕ), (0 : ℕ), (1 : ℕ),
        Nat.cast_lt.mpr (by omega), Nat.cast_lt.mpr (by omega)⟩ := by
  dsimp only [cyclePowerComplOneEvenRect]; split_ifs; rfl

private lemma evenRect_of_one {m : ℕ} (hm : 2 ≤ m) {u : Fin (2 * m)} (hu : u.1 = 1) :
    cyclePowerComplOneEvenRect m hm u =
      ⟨(1 : ℕ), (2 : ℕ), (1 : ℕ), (2 : ℕ),
        Nat.cast_lt.mpr (by omega), Nat.cast_lt.mpr (by omega)⟩ := by
  dsimp only [cyclePowerComplOneEvenRect]; split_ifs <;> first | rfl | omega

private lemma evenRect_of_last {m : ℕ} (hm : 2 ≤ m) {u : Fin (2 * m)} (hu : u.1 = 2 * m - 1) :
    cyclePowerComplOneEvenRect m hm u =
      ⟨(1 : ℕ), (m : ℕ), (m : ℕ), (m + 1 : ℕ),
        Nat.cast_lt.mpr (by omega), Nat.cast_lt.mpr (by omega)⟩ := by
  dsimp only [cyclePowerComplOneEvenRect]; split_ifs <;> first | rfl | omega

private lemma evenRect_of_even {m : ℕ} (hm : 2 ≤ m) {u : Fin (2 * m)} {k : ℕ}
    (hk1 : 1 ≤ k) (hu : u.1 = 2 * k) :
    cyclePowerComplOneEvenRect m hm u =
      ⟨(k + 1 : ℕ), (k + 2 : ℕ), (0 : ℕ), (k : ℕ),
        Nat.cast_lt.mpr (by omega), Nat.cast_lt.mpr (by omega)⟩ := by
  have hdiv : u.1 / 2 = k := by omega
  dsimp only [cyclePowerComplOneEvenRect]; split_ifs
  all_goals first | omega | simp only [hdiv]

private lemma evenRect_of_odd {m : ℕ} (hm : 2 ≤ m) {u : Fin (2 * m)} {k : ℕ}
    (hk2 : 2 ≤ k) (hkm : k ≤ m - 1) (hu : u.1 = 2 * k - 1) :
    cyclePowerComplOneEvenRect m hm u =
      ⟨(0 : ℕ), (k : ℕ), (k : ℕ), (k + 1 : ℕ),
        Nat.cast_lt.mpr (by omega), Nat.cast_lt.mpr (by omega)⟩ := by
  have hdiv : (u.1 + 1) / 2 = k := by omega
  dsimp only [cyclePowerComplOneEvenRect]; split_ifs
  all_goals first | omega | simp only [hdiv]

private lemma evenVertex_cases {m : ℕ} (hm : 2 ≤ m) (u : Fin (2 * m)) :
    u.1 = 0 ∨ u.1 = 1 ∨ u.1 = 2 * m - 1 ∨
      (∃ k, 1 ≤ k ∧ k ≤ m - 1 ∧ u.1 = 2 * k) ∨
      (∃ k, 2 ≤ k ∧ k ≤ m - 1 ∧ u.1 = 2 * k - 1) := by
  have hu := u.isLt
  if h0 : u.1 = 0 then exact Or.inl h0
  else if h1 : u.1 = 1 then exact Or.inr (Or.inl h1)
  else if hl : u.1 = 2 * m - 1 then exact Or.inr (Or.inr (Or.inl hl))
  else if hev : u.1 % 2 = 0 then
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨u.1 / 2, by omega, by omega, by omega⟩)))
  else
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨(u.1 + 1) / 2, by omega, by omega, by omega⟩)))

/-- For each `1 ≤ k ≤ m - 1`, `[0, k + 1] × [0, k]` is a bounding box of the prefix
`{u : Fin (2 * m) | u.1 + 2 ≤ 2 * k}` seen horizontally by vertex `2 * k`. -/
theorem isBoundingBox_cyclePowerComplOneEvenRect_evenPrefix {m k : ℕ} (hm : 2 ≤ m)
    (hk1 : 1 ≤ k) (hkm : k ≤ m - 1) :
    IsBoundingBox (cyclePowerComplOneEvenRect m hm) {u : Fin (2 * m) | u.1 + 2 ≤ 2 * k}
      ⟨(0 : ℕ), (k + 1 : ℕ), (0 : ℕ), (k : ℕ),
        Nat.cast_lt.mpr (by omega), Nat.cast_lt.mpr (by omega)⟩ := by
  rw [isBoundingBox_def]
  refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
  · rw [Set.mem_ofPred_eq] at hu
    rcases evenVertex_cases hm u with h | h | h | ⟨j, hj1, hjm, h⟩ | ⟨j, hj2, hjm, h⟩
    · rw [evenRect_of_zero hm h, covers_nat_iff]; omega
    · rw [evenRect_of_one hm h, covers_nat_iff]; omega
    · omega
    · rw [evenRect_of_even hm hj1 h, covers_nat_iff]; omega
    · rw [evenRect_of_odd hm hj2 hjm h, covers_nat_iff]; omega
  · rw [Set.mem_ofPred_eq] at hv
    rcases evenVertex_cases hm v with h | h | h | ⟨j, hj1, hjm, h⟩ | ⟨j, hj2, hjm, h⟩
    · omega
    · rw [evenRect_of_one hm h, nonOverlapping_nat_iff]; omega
    · rw [evenRect_of_last hm h, nonOverlapping_nat_iff]; omega
    · rw [evenRect_of_even hm hj1 h, nonOverlapping_nat_iff]; omega
    · rw [evenRect_of_odd hm hj2 hjm h, nonOverlapping_nat_iff]; omega

/-- For each `2 ≤ k ≤ m - 1`, `[0, k] × [0, k]` is a bounding box of the prefix
`{u : Fin (2 * m) | u.1 + 3 ≤ 2 * k}` seen vertically by vertex `2 * k - 1`. -/
theorem isBoundingBox_cyclePowerComplOneEvenRect_oddPrefix {m k : ℕ} (hm : 2 ≤ m)
    (hk2 : 2 ≤ k) (hkm : k ≤ m - 1) :
    IsBoundingBox (cyclePowerComplOneEvenRect m hm) {u : Fin (2 * m) | u.1 + 3 ≤ 2 * k}
      ⟨(0 : ℕ), (k : ℕ), (0 : ℕ), (k : ℕ),
        Nat.cast_lt.mpr (by omega), Nat.cast_lt.mpr (by omega)⟩ := by
  rw [isBoundingBox_def]
  refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
  · rw [Set.mem_ofPred_eq] at hu
    rcases evenVertex_cases hm u with h | h | h | ⟨j, hj1, hjm, h⟩ | ⟨j, hj2, hjm, h⟩
    · rw [evenRect_of_zero hm h, covers_nat_iff]; omega
    · rw [evenRect_of_one hm h, covers_nat_iff]; omega
    · omega
    · rw [evenRect_of_even hm hj1 h, covers_nat_iff]; omega
    · rw [evenRect_of_odd hm hj2 hjm h, covers_nat_iff]; omega
  · rw [Set.mem_ofPred_eq] at hv
    rcases evenVertex_cases hm v with h | h | h | ⟨j, hj1, hjm, h⟩ | ⟨j, hj2, hjm, h⟩
    · omega
    · omega
    · rw [evenRect_of_last hm h, nonOverlapping_nat_iff]; omega
    · rw [evenRect_of_even hm hj1 h, nonOverlapping_nat_iff]; omega
    · rw [evenRect_of_odd hm hj2 hjm h, nonOverlapping_nat_iff]; omega

private lemma nonOverlapping_evenRect_of_lt {m : ℕ} (hm : 2 ≤ m) {u v : Fin (2 * m)}
    (hlt : u.1 < v.1) :
    (cyclePowerComplOneEvenRect m hm u).NonOverlapping
      (cyclePowerComplOneEvenRect m hm v) := by
  rcases evenVertex_cases hm u with hu | hu | hu | ⟨k₁, hk₁, hkm₁, hu⟩ | ⟨k₁, hk₁, hkm₁, hu⟩ <;>
    rcases evenVertex_cases hm v with hv | hv | hv | ⟨k₂, hk₂, hkm₂, hv⟩ | ⟨k₂, hk₂, hkm₂, hv⟩
  all_goals try omega
  · rw [evenRect_of_zero hm hu, evenRect_of_one hm hv, nonOverlapping_nat_iff]; omega
  · rw [evenRect_of_zero hm hu, evenRect_of_last hm hv, nonOverlapping_nat_iff]; omega
  · rw [evenRect_of_zero hm hu, evenRect_of_even hm hk₂ hv, nonOverlapping_nat_iff]; omega
  · rw [evenRect_of_zero hm hu, evenRect_of_odd hm hk₂ hkm₂ hv, nonOverlapping_nat_iff]; omega
  · rw [evenRect_of_one hm hu, evenRect_of_last hm hv, nonOverlapping_nat_iff]; omega
  · rw [evenRect_of_one hm hu, evenRect_of_even hm hk₂ hv, nonOverlapping_nat_iff]; omega
  · rw [evenRect_of_one hm hu, evenRect_of_odd hm hk₂ hkm₂ hv, nonOverlapping_nat_iff]; omega
  · rw [evenRect_of_even hm hk₁ hu, evenRect_of_last hm hv, nonOverlapping_nat_iff]; omega
  · rw [evenRect_of_even hm hk₁ hu, evenRect_of_even hm hk₂ hv, nonOverlapping_nat_iff]; omega
  · rw [evenRect_of_even hm hk₁ hu, evenRect_of_odd hm hk₂ hkm₂ hv, nonOverlapping_nat_iff]; omega
  · rw [evenRect_of_odd hm hk₁ hkm₁ hu, evenRect_of_last hm hv, nonOverlapping_nat_iff]; omega
  · rw [evenRect_of_odd hm hk₁ hkm₁ hu, evenRect_of_even hm hk₂ hv, nonOverlapping_nat_iff]; omega
  · rw [evenRect_of_odd hm hk₁ hkm₁ hu, evenRect_of_odd hm hk₂ hkm₂ hv, nonOverlapping_nat_iff]
    omega

/-- The rectangles in `cyclePowerComplOneEvenRect m hm` are pairwise non-overlapping. -/
theorem pairwise_nonOverlapping_cyclePowerComplOneEvenRect (m : ℕ) (hm : 2 ≤ m) :
    Pairwise fun u v ↦
      (cyclePowerComplOneEvenRect m hm u).NonOverlapping
        (cyclePowerComplOneEvenRect m hm v) := by
  intro u v huv
  rcases lt_trichotomy u.1 v.1 with hlt | heq | hgt
  · exact nonOverlapping_evenRect_of_lt hm hlt
  · exact absurd (Fin.ext heq) huv
  · exact (nonOverlapping_evenRect_of_lt hm hgt).symm

private lemma see_evenRect_iff_of_lt {m : ℕ} (hm : 2 ≤ m) {u v : Fin (2 * m)}
    (hlt : u.1 < v.1) :
    (cyclePowerComplOneEvenRect m hm u).See (cyclePowerComplOneEvenRect m hm v) ↔
      1 < cyclicDist (2 * m) u v := by
  rw [cyclicDist_eq_min_sub, ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h]
  rcases evenVertex_cases hm u with hu | hu | hu | ⟨k₁, hk₁, hkm₁, hu⟩ | ⟨k₁, hk₁, hkm₁, hu⟩ <;>
    rcases evenVertex_cases hm v with hv | hv | hv | ⟨k₂, hk₂, hkm₂, hv⟩ | ⟨k₂, hk₂, hkm₂, hv⟩
  all_goals try omega
  · rw [evenRect_of_zero hm hu, evenRect_of_one hm hv, see_nat_iff]; omega
  · rw [evenRect_of_zero hm hu, evenRect_of_last hm hv, see_nat_iff]; omega
  · rw [evenRect_of_zero hm hu, evenRect_of_even hm hk₂ hv, see_nat_iff]; omega
  · rw [evenRect_of_zero hm hu, evenRect_of_odd hm hk₂ hkm₂ hv, see_nat_iff]; omega
  · rw [evenRect_of_one hm hu, evenRect_of_last hm hv, see_nat_iff]; omega
  · rw [evenRect_of_one hm hu, evenRect_of_even hm hk₂ hv, see_nat_iff]; omega
  · rw [evenRect_of_one hm hu, evenRect_of_odd hm hk₂ hkm₂ hv, see_nat_iff]; omega
  · rw [evenRect_of_even hm hk₁ hu, evenRect_of_last hm hv, see_nat_iff]; omega
  · rw [evenRect_of_even hm hk₁ hu, evenRect_of_even hm hk₂ hv, see_nat_iff]; omega
  · rw [evenRect_of_even hm hk₁ hu, evenRect_of_odd hm hk₂ hkm₂ hv, see_nat_iff]; omega
  · rw [evenRect_of_odd hm hk₁ hkm₁ hu, evenRect_of_last hm hv, see_nat_iff]; omega
  · rw [evenRect_of_odd hm hk₁ hkm₁ hu, evenRect_of_even hm hk₂ hv, see_nat_iff]; omega
  · rw [evenRect_of_odd hm hk₁ hkm₁ hu, evenRect_of_odd hm hk₂ hkm₂ hv, see_nat_iff]; omega

/-- The transparent rectangle visibility graph of `cyclePowerComplOneEvenRect m hm` is
`cyclePowerCompl (2 * m) 1`. -/
theorem trvgGraph_cyclePowerComplOneEvenRect (m : ℕ) (hm : 2 ≤ m) :
    trvgGraph (cyclePowerComplOneEvenRect m hm) = cyclePowerCompl (2 * m) 1 := by
  ext u v
  rw [trvgGraph_adj, cyclePowerCompl_adj]
  rcases lt_trichotomy u.1 v.1 with hlt | heq | hgt
  · have hne : u ≠ v := fun h ↦ by subst h; omega
    exact ⟨fun ⟨_, h⟩ ↦ ⟨hne, (see_evenRect_iff_of_lt hm hlt).mp h⟩,
      fun ⟨_, h⟩ ↦ ⟨hne, (see_evenRect_iff_of_lt hm hlt).mpr h⟩⟩
  · have h : u = v := Fin.ext heq
    subst h
    simp
  · have hne : u ≠ v := fun h ↦ by subst h; omega
    rw [cyclicDist_comm]
    exact ⟨fun ⟨_, h⟩ ↦ ⟨hne, (see_evenRect_iff_of_lt hm hgt).mp h.symm⟩,
      fun ⟨_, h⟩ ↦ ⟨hne, ((see_evenRect_iff_of_lt hm hgt).mpr h).symm⟩⟩

/-- For every `m : ℕ`, `cyclePowerCompl (2 * m) 1` is a transparent rectangle visibility graph. -/
theorem isTRVG_cyclePowerCompl_one_even (m : ℕ) : IsTRVG (cyclePowerCompl (2 * m) 1) := by
  by_cases hm : 2 ≤ m
  · rw [isTRVG_def]
    exact ⟨cyclePowerComplOneEvenRect m hm,
      pairwise_nonOverlapping_cyclePowerComplOneEvenRect m hm,
      (trvgGraph_cyclePowerComplOneEvenRect m hm).symm⟩
  · rw [cyclePowerCompl_eq_bot_of_le (by omega)]
    exact isTRVG_bot_of_finite

/-- Every cycle-complement graph `cyclePowerCompl n 1` ($D^1_n$) is a transparent rectangle
visibility graph. -/
theorem isTRVG_cyclePowerCompl_one (n : ℕ) : IsTRVG (cyclePowerCompl n 1) := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · exact isTRVG_cyclePowerCompl_one_even m
  · exact isTRVG_cyclePowerCompl_one_odd m

end Papers.arxiv_2506_14522
