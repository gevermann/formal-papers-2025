module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, Michael T. Goodrich, Songyu
   Liu, "Bandwidth vs BFS Width in Matrix Reordering, Graph Reconstruction, and Graph Drawing",
   arXiv:2505.10789, https://arxiv.org/abs/2505.10789. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2505_10789.Defs

import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log

/-!
# Section 3 (Part 1): Inductive Tree Family and Polylogarithmic BFS Width Lower Bound

This module formalizes the inductive tree family and Theorem `theorem:lower` of Section 3 of
`arXiv:2505.10789` (`main.tex:402-655`):

* `LevelVert`, `levelTree`, `levelBwBound`: inductive family of rooted trees $T_{\ell, j}$
  on $(\ell + 1) \cdot 2^j$ vertices (where index $\ell = 0$ corresponds to level-1 paths,
  $\ell = 1$ to level-2 binary trees, and in general index $\ell$ corresponds to the paper's
  level $\ell + 1$) with root at layout position `0`, constant bandwidth bound
  `levelBwBound ℓ` independent of `j`, and at least $\binom{j}{\ell}$ vertices at depth
  $2^j + \ell - 1$.
* `exists_tree_bounded_bandwidth_polylog_bfsWidth` (`theorem:lower`, `main.tex:548-655`): for
  every $k \in \mathbb{N}$ and arbitrarily large $n$, there exists an $n$-vertex tree $T$ with
  $\mathbf{bw}(T) \le B_k$ and $\mathbf{bfsw}(T) \ge c_k \log^k n$.

The companion module `LowerBoundMin` extends this construction to `theorem:lower-bfsw-min` and
`theorem:ratio`.
-/

public section

namespace Papers.arxiv_2505_10789

open SimpleGraph

section LevelTreeConstruction

/-- Vertex type of the inductive tree at recursion depth `ℓ` and height parameter `j`.
`ℓ = 0` is a path on `2 ^ j` vertices (`base t`); `ℓ + 1` consists of a spine of `2 ^ j + ℓ + 1`
vertices (`spine s`) together with attached subtrees `LevelVert ℓ i.val` (`sub i u`) for
`i : Fin j` (`main.tex:425-543`). -/
inductive LevelVert : ℕ → ℕ → Type
  | base {j : ℕ} (t : Fin (2 ^ j)) : LevelVert 0 j
  | spine {ℓ j : ℕ} (s : Fin (2 ^ j + ℓ + 1)) : LevelVert (ℓ + 1) j
  | sub {ℓ j : ℕ} (i : Fin j) (u : LevelVert ℓ i.val) : LevelVert (ℓ + 1) j

/-- Equivalence `LevelVert 0 j ≃ Fin (2 ^ j)`. -/
@[expose] def levelVertZeroEquiv (j : ℕ) : LevelVert 0 j ≃ Fin (2 ^ j) where
  toFun
    | .base t => t
  invFun t := .base t
  left_inv
    | .base _ => rfl
  right_inv _ := rfl

/-- Equivalence `LevelVert (ℓ + 1) j ≃ Fin (2 ^ j + ℓ + 1) ⊕ Σ i : Fin j, LevelVert ℓ i.val`. -/
@[expose] def levelVertSuccEquiv (ℓ j : ℕ) :
    LevelVert (ℓ + 1) j ≃ Fin (2 ^ j + ℓ + 1) ⊕ Σ i : Fin j, LevelVert ℓ i.val where
  toFun
    | .spine s => Sum.inl s
    | .sub i u => Sum.inr ⟨i, u⟩
  invFun
    | Sum.inl s => .spine s
    | Sum.inr ⟨i, u⟩ => .sub i u
  left_inv
    | .spine _ => rfl
    | .sub _ _ => rfl
  right_inv
    | Sum.inl _ => rfl
    | Sum.inr ⟨_, _⟩ => rfl

/-- Decidable equality on `LevelVert ℓ j`. -/
@[instance_reducible] instance instDecidableEqLevelVert :
    ∀ (ℓ j : ℕ), DecidableEq (LevelVert ℓ j)
  | 0, j => (levelVertZeroEquiv j).decidableEq
  | ℓ + 1, j => by
    have : ∀ i : Fin j, DecidableEq (LevelVert ℓ i.val) :=
      fun i ↦ instDecidableEqLevelVert ℓ i.val
    exact (levelVertSuccEquiv ℓ j).decidableEq

/-- `Fintype` instance on `LevelVert ℓ j`. -/
@[instance_reducible] instance instFintypeLevelVert :
    ∀ (ℓ j : ℕ), Fintype (LevelVert ℓ j)
  | 0, j => Fintype.ofEquiv _ (levelVertZeroEquiv j).symm
  | ℓ + 1, j => by
    have : ∀ i : Fin j, Fintype (LevelVert ℓ i.val) :=
      fun i ↦ instFintypeLevelVert ℓ i.val
    exact Fintype.ofEquiv _ (levelVertSuccEquiv ℓ j).symm

private lemma sum_range_pow_two (j : ℕ) : ∑ i ∈ Finset.range j, 2 ^ i = 2 ^ j - 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ih]
    have hpos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have hpow : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by ring
    omega

/-- Exact vertex count of `LevelVert ℓ j`: `(ℓ + 1) * 2 ^ j`. -/
theorem card_levelVert : ∀ (ℓ j : ℕ), Fintype.card (LevelVert ℓ j) = (ℓ + 1) * 2 ^ j
  | 0, j => by
    rw [Fintype.card_congr (levelVertZeroEquiv j), Fintype.card_fin]
    simp
  | ℓ + 1, j => by
    rw [Fintype.card_congr (levelVertSuccEquiv ℓ j), Fintype.card_sum, Fintype.card_fin,
      Fintype.card_sigma]
    have hsum : ∑ i : Fin j, Fintype.card (LevelVert ℓ i.val) = (ℓ + 1) * (2 ^ j - 1) := by
      have h1 : ∀ i : Fin j, Fintype.card (LevelVert ℓ i.val) = (ℓ + 1) * 2 ^ i.val :=
        fun i ↦ card_levelVert ℓ i.val
      simp_rw [h1, ← Finset.mul_sum]
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ 2 ^ i) j, sum_range_pow_two]
    rw [hsum]
    have hpos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    zify [hpos]
    ring

/-- The designated root vertex of `levelTree ℓ j`. -/
@[expose] def levelRoot : (ℓ j : ℕ) → LevelVert ℓ j
  | 0, j => .base ⟨0, Nat.two_pow_pos j⟩
  | ℓ + 1, j => .spine ⟨0, by have := Nat.two_pow_pos j; omega⟩

/-- Every `LevelVert ℓ j` is nonempty (witnessed by `levelRoot ℓ j`). -/
instance instNonemptyLevelVert (ℓ j : ℕ) : Nonempty (LevelVert ℓ j) :=
  ⟨levelRoot ℓ j⟩

/-- The inductive tree `levelTree ℓ j` on `LevelVert ℓ j`. -/
@[expose] def levelTree : (ℓ j : ℕ) → SimpleGraph (LevelVert ℓ j)
  | 0, j => (SimpleGraph.pathGraph (2 ^ j)).comap (levelVertZeroEquiv j)
  | ℓ + 1, j =>
    { Adj := fun x y ↦
        match x, y with
        | .spine s₁, .spine s₂ => (SimpleGraph.pathGraph (2 ^ j + ℓ + 1)).Adj s₁ s₂
        | .sub i₁ u₁, .sub i₂ u₂ =>
            ∃ h : i₁ = i₂, (levelTree ℓ i₂.val).Adj (h ▸ u₁) u₂
        | .spine s, .sub i u =>
            s.val = 2 ^ j - 2 ^ i.val ∧ u = levelRoot ℓ i.val
        | .sub i u, .spine s =>
            s.val = 2 ^ j - 2 ^ i.val ∧ u = levelRoot ℓ i.val
      symm := ⟨by
        intro x y h
        cases x with
        | spine s₁ =>
          cases y with
          | spine s₂ => exact h.symm
          | sub i₂ u₂ => exact h
        | sub i₁ u₁ =>
          cases y with
          | spine s₂ => exact h
          | sub i₂ u₂ =>
            rcases h with ⟨rfl, hadj⟩
            exact ⟨rfl, hadj.symm⟩⟩
      loopless := ⟨by
        intro x h
        cases x with
        | spine s => exact (SimpleGraph.pathGraph _).ne_of_adj h rfl
        | sub i u =>
          rcases h with ⟨_, hadj⟩
          exact (levelTree ℓ i.val).ne_of_adj hadj rfl⟩ }

/-- Bandwidth upper bound function `levelBwBound ℓ` (independent of `j`). -/
@[expose] def levelBwBound : ℕ → ℕ
  | 0 => 1
  | ℓ + 1 => max (ℓ + 2) (2 * levelBwBound ℓ)

/-- Linear layout position `levelPosVal ℓ j v < (ℓ + 1) * 2 ^ j`, placing `levelRoot ℓ j` at
position `0` and interleaving each reversed subtree `T_{ℓ, i}` evenly across the `2 ^ i` spine
vertices between `v_{i+1}` and `v_i` (`main.tex:617-630`). -/
@[expose] def levelPosVal : (ℓ j : ℕ) → LevelVert ℓ j → ℕ
  | 0, _, .base t => t.val
  | ℓ + 1, j, .spine s =>
      if s.val < 2 ^ j then (ℓ + 2) * s.val
      else (2 ^ j - 1) * (ℓ + 2) + 1 + (s.val - 2 ^ j)
  | ℓ + 1, j, .sub i u =>
      let u' := (ℓ + 1) * 2 ^ i.val - 1 - levelPosVal ℓ i.val u
      1 + (ℓ + 2) * (2 ^ j - 2 ^ (i.val + 1)) + u' + u' / (ℓ + 1)

/-- The root always sits at position `0` in `levelPosVal`. -/
@[simp]
theorem levelPosVal_root (ℓ j : ℕ) : levelPosVal ℓ j (levelRoot ℓ j) = 0 := by
  cases ℓ with
  | zero => rfl
  | succ ℓ =>
    simp only [levelPosVal, levelRoot, Nat.two_pow_pos, ↓reduceIte, mul_zero]

private lemma levelPosVal_sub_bounds {ℓ j : ℕ} (i : Fin j) (u : LevelVert ℓ i.val)
    (hu : levelPosVal ℓ i.val u < (ℓ + 1) * 2 ^ i.val) :
    1 + (ℓ + 2) * (2 ^ j - 2 ^ (i.val + 1)) ≤ levelPosVal (ℓ + 1) j (.sub i u) ∧
      levelPosVal (ℓ + 1) j (.sub i u) < (ℓ + 2) * (2 ^ j - 2 ^ i.val) ∧
      levelPosVal (ℓ + 1) j (.sub i u) % (ℓ + 2) ≠ 0 := by
  set u' := (ℓ + 1) * 2 ^ i.val - 1 - levelPosVal ℓ i.val u
  have hu'_lt : u' < (ℓ + 1) * 2 ^ i.val := by
    have hpos : 1 ≤ (ℓ + 1) * 2 ^ i.val := Nat.mul_pos (Nat.succ_pos ℓ) (Nat.two_pow_pos i.val)
    omega
  have hdiv_lt : u' / (ℓ + 1) < 2 ^ i.val := by
    refine Nat.div_lt_of_lt_mul ?_
    simpa [Nat.mul_comm] using hu'_lt
  have hmod_lt : u' % (ℓ + 1) < ℓ + 1 := Nat.mod_lt u' (Nat.succ_pos ℓ)
  have hdm : (ℓ + 1) * (u' / (ℓ + 1)) + u' % (ℓ + 1) = u' := Nat.div_add_mod u' (ℓ + 1)
  have hu'_eq : u' + u' / (ℓ + 1) = (ℓ + 2) * (u' / (ℓ + 1)) + u' % (ℓ + 1) := by
    have : (ℓ + 2) * (u' / (ℓ + 1)) = (ℓ + 1) * (u' / (ℓ + 1)) + u' / (ℓ + 1) := by ring
    omega
  have hpow_le : 2 ^ (i.val + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) i.isLt
  have hpow2 : 2 ^ (i.val + 1) = 2 ^ i.val + 2 ^ i.val := by ring
  have hpos_val : levelPosVal (ℓ + 1) j (.sub i u) =
      (ℓ + 2) * (2 ^ j - 2 ^ (i.val + 1) + u' / (ℓ + 1)) + (u' % (ℓ + 1) + 1) := by
    change 1 + (ℓ + 2) * (2 ^ j - 2 ^ (i.val + 1)) + u' + u' / (ℓ + 1) = _
    have hmul : (ℓ + 2) * (2 ^ j - 2 ^ (i.val + 1) + u' / (ℓ + 1)) =
        (ℓ + 2) * (2 ^ j - 2 ^ (i.val + 1)) + (ℓ + 2) * (u' / (ℓ + 1)) := by ring
    omega
  refine ⟨?_, ?_, ?_⟩
  · change 1 + (ℓ + 2) * (2 ^ j - 2 ^ (i.val + 1)) ≤
      1 + (ℓ + 2) * (2 ^ j - 2 ^ (i.val + 1)) + u' + u' / (ℓ + 1)
    omega
  · rw [hpos_val]
    have hq_le : 2 ^ j - 2 ^ (i.val + 1) + u' / (ℓ + 1) + 1 ≤ 2 ^ j - 2 ^ i.val := by omega
    have hmul_le : (ℓ + 2) * (2 ^ j - 2 ^ (i.val + 1) + u' / (ℓ + 1) + 1) ≤
        (ℓ + 2) * (2 ^ j - 2 ^ i.val) := Nat.mul_le_mul_left (ℓ + 2) hq_le
    have hexp : (ℓ + 2) * (2 ^ j - 2 ^ (i.val + 1) + u' / (ℓ + 1) + 1) =
        (ℓ + 2) * (2 ^ j - 2 ^ (i.val + 1) + u' / (ℓ + 1)) + (ℓ + 2) := by ring
    omega
  · rw [hpos_val]
    have hrem : ((ℓ + 2) * (2 ^ j - 2 ^ (i.val + 1) + u' / (ℓ + 1)) + (u' % (ℓ + 1) + 1)) %
        (ℓ + 2) = u' % (ℓ + 1) + 1 := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hrem]
    omega

/-- `levelPosVal ℓ j v < (ℓ + 1) * 2 ^ j` for every vertex `v`. -/
theorem levelPosVal_lt : ∀ (ℓ j : ℕ) (v : LevelVert ℓ j),
    levelPosVal ℓ j v < (ℓ + 1) * 2 ^ j
  | 0, j, .base t => by simp [levelPosVal]
  | ℓ + 1, j, .spine s => by
    simp only [levelPosVal]
    have hpos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have hmul_eq : (ℓ + 1 + 1) * 2 ^ j = (ℓ + 2) * 2 ^ j := by ring
    rw [hmul_eq]
    split_ifs with hs
    · exact Nat.mul_lt_mul_of_pos_left hs (Nat.succ_pos (ℓ + 1))
    · have hs_lt : s.val < 2 ^ j + ℓ + 1 := s.isLt
      have hexp : (2 ^ j - 1) * (ℓ + 2) + (ℓ + 2) = (ℓ + 2) * 2 ^ j := by
        zify [hpos]; ring
      omega
  | ℓ + 1, j, .sub i u => by
    have hsub := levelPosVal_sub_bounds i u (levelPosVal_lt ℓ i.val u)
    have hle : 2 ^ j - 2 ^ i.val ≤ 2 ^ j := Nat.sub_le _ _
    have hmul_eq : (ℓ + 1 + 1) * 2 ^ j = (ℓ + 2) * 2 ^ j := by ring
    rw [hmul_eq]
    exact hsub.2.1.trans_le (Nat.mul_le_mul_left (ℓ + 2) hle)

private lemma levelPosVal_spine_ne_sub {ℓ j : ℕ} (s : Fin (2 ^ j + ℓ + 1)) (i : Fin j)
    (u : LevelVert ℓ i.val) :
    levelPosVal (ℓ + 1) j (.spine s) ≠ levelPosVal (ℓ + 1) j (.sub i u) := by
  intro hxy
  have hsub := levelPosVal_sub_bounds i u (levelPosVal_lt ℓ i.val u)
  have hsub_le : 2 ^ j - 2 ^ i.val ≤ 2 ^ j - 1 := by
    have : 1 ≤ 2 ^ i.val := Nat.one_le_two_pow
    omega
  have hlt_tail : levelPosVal (ℓ + 1) j (.sub i u) < (2 ^ j - 1) * (ℓ + 2) := by
    calc levelPosVal (ℓ + 1) j (.sub i u) < (ℓ + 2) * (2 ^ j - 2 ^ i.val) := hsub.2.1
      _ ≤ (ℓ + 2) * (2 ^ j - 1) := Nat.mul_le_mul_left (ℓ + 2) hsub_le
      _ = (2 ^ j - 1) * (ℓ + 2) := Nat.mul_comm _ _
  by_cases hs : s.val < 2 ^ j
  · have hmod : levelPosVal (ℓ + 1) j (.spine s) % (ℓ + 2) = 0 := by
      simp [levelPosVal, hs]
    rw [hxy] at hmod
    exact hsub.2.2 hmod
  · have hge : (2 ^ j - 1) * (ℓ + 2) + 1 ≤ levelPosVal (ℓ + 1) j (.spine s) := by
      simp [levelPosVal, hs]
    omega

/-- `levelPosVal ℓ j` is injective on `LevelVert ℓ j`. -/
theorem levelPosVal_injective : ∀ (ℓ j : ℕ), Function.Injective (levelPosVal ℓ j)
  | 0, _, .base a, .base b, h => congrArg LevelVert.base (Fin.ext h)
  | ℓ + 1, j, x, y, hxy => by
    have hpos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    match x, y with
    | .spine s₁, .spine s₂ =>
      simp only [levelPosVal] at hxy
      split_ifs at hxy with h1 h2
      · have : s₁.val = s₂.val := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos (ℓ + 1)) hxy
        exact congrArg LevelVert.spine (Fin.ext this)
      · have hs1 : s₁.val ≤ 2 ^ j - 1 := by omega
        have hmul : (ℓ + 2) * s₁.val ≤ (2 ^ j - 1) * (ℓ + 2) := by
          rw [Nat.mul_comm (2 ^ j - 1) (ℓ + 2)]
          exact Nat.mul_le_mul_left (ℓ + 2) hs1
        omega
      · have hs2 : s₂.val ≤ 2 ^ j - 1 := by omega
        have hmul : (ℓ + 2) * s₂.val ≤ (2 ^ j - 1) * (ℓ + 2) := by
          rw [Nat.mul_comm (2 ^ j - 1) (ℓ + 2)]
          exact Nat.mul_le_mul_left (ℓ + 2) hs2
        omega
      · exact congrArg LevelVert.spine (Fin.ext (by omega))
    | .spine s, .sub i u => exact absurd hxy (levelPosVal_spine_ne_sub s i u)
    | .sub i u, .spine s => exact absurd hxy.symm (levelPosVal_spine_ne_sub s i u)
    | .sub i₁ u₁, .sub i₂ u₂ =>
      have hi_eq : i₁ = i₂ := by
        by_contra hne
        have hlt_case : ∀ {a b : Fin j} {va : LevelVert ℓ a.val} {vb : LevelVert ℓ b.val},
            a.val < b.val →
            levelPosVal (ℓ + 1) j (.sub a va) = levelPosVal (ℓ + 1) j (.sub b vb) →
            False := by
          intro a b va vb hab heq
          have hba := levelPosVal_sub_bounds a va (levelPosVal_lt ℓ a.val va)
          have hbb := levelPosVal_sub_bounds b vb (levelPosVal_lt ℓ b.val vb)
          have hpow : 2 ^ (a.val + 1) ≤ 2 ^ b.val := Nat.pow_le_pow_right (by omega) hab
          have hsub_le : 2 ^ j - 2 ^ b.val ≤ 2 ^ j - 2 ^ (a.val + 1) := Nat.sub_le_sub_left hpow _
          have hmul : (ℓ + 2) * (2 ^ j - 2 ^ b.val) ≤ (ℓ + 2) * (2 ^ j - 2 ^ (a.val + 1)) :=
            Nat.mul_le_mul_left (ℓ + 2) hsub_le
          omega
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact hlt_case hlt hxy
        · exact hlt_case hgt hxy.symm
      subst hi_eq
      have hu1_lt := levelPosVal_lt ℓ i₁.val u₁
      have hu2_lt := levelPosVal_lt ℓ i₁.val u₂
      set a := (ℓ + 1) * 2 ^ i₁.val - 1 - levelPosVal ℓ i₁.val u₁
      set b := (ℓ + 1) * 2 ^ i₁.val - 1 - levelPosVal ℓ i₁.val u₂
      have hab_sum : a + a / (ℓ + 1) = b + b / (ℓ + 1) := by
        change 1 + (ℓ + 2) * (2 ^ j - 2 ^ (i₁.val + 1)) + a + a / (ℓ + 1) =
          1 + (ℓ + 2) * (2 ^ j - 2 ^ (i₁.val + 1)) + b + b / (ℓ + 1) at hxy
        omega
      have hab : a = b := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : a / (ℓ + 1) ≤ b / (ℓ + 1) := Nat.div_le_div_right hlt.le
          omega
        · have : b / (ℓ + 1) ≤ a / (ℓ + 1) := Nat.div_le_div_right hgt.le
          omega
      have hpos_eq : levelPosVal ℓ i₁.val u₁ = levelPosVal ℓ i₁.val u₂ := by omega
      have hu_eq : u₁ = u₂ := levelPosVal_injective ℓ i₁.val hpos_eq
      subst hu_eq
      rfl

/-- Explicit bijection `LevelVert ℓ j ≃ Fin ((ℓ + 1) * 2 ^ j)` induced by `levelPosVal`. -/
noncomputable def levelLayout (ℓ j : ℕ) : LevelVert ℓ j ≃ Fin ((ℓ + 1) * 2 ^ j) := by
  let f : LevelVert ℓ j → Fin ((ℓ + 1) * 2 ^ j) := fun v ↦
    ⟨levelPosVal ℓ j v, levelPosVal_lt ℓ j v⟩
  have hinj : Function.Injective f := fun a b hab ↦
    levelPosVal_injective ℓ j (congrArg Fin.val hab)
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj, by rw [card_levelVert, Fintype.card_fin]⟩
  exact Equiv.ofBijective f hbij

/-- Numeric position of `levelLayout ℓ j v` equals `levelPosVal ℓ j v`. -/
theorem levelLayout_val (ℓ j : ℕ) (v : LevelVert ℓ j) :
    (levelLayout ℓ j v).val = levelPosVal ℓ j v := by
  simp [levelLayout]

private lemma levelPosVal_bridge_sub {ℓ j : ℕ} (i : Fin j) :
    levelPosVal (ℓ + 1) j (.sub i (levelRoot ℓ i.val)) =
      (ℓ + 2) * (2 ^ j - 2 ^ i.val) - 1 := by
  have hpow_le : 2 ^ (i.val + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) i.isLt
  have hpow_le_i : 2 ^ i.val ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) i.isLt.le
  have hpow2 : 2 ^ (i.val + 1) = 2 ^ i.val + 2 ^ i.val := by ring
  have h1 : 1 ≤ 2 ^ i.val := Nat.one_le_two_pow
  simp only [levelPosVal, levelPosVal_root]
  set u' := (ℓ + 1) * 2 ^ i.val - 1 - 0
  have hu'_eq : u' = (ℓ + 1) * (2 ^ i.val - 1) + ℓ := by
    have : (ℓ + 1) * (2 ^ i.val - 1) + (ℓ + 1) = (ℓ + 1) * 2 ^ i.val := by
      zify [h1]; ring
    omega
  have hdiv : u' / (ℓ + 1) = 2 ^ i.val - 1 := by
    rw [hu'_eq, Nat.mul_add_div (Nat.succ_pos ℓ), Nat.div_eq_of_lt (by omega : ℓ < ℓ + 1)]
    omega
  rw [hdiv]
  have hpos_rhs : 1 ≤ (ℓ + 2) * (2 ^ j - 2 ^ i.val) :=
    Nat.mul_pos (by omega) (by omega)
  zify [hpow_le, hpow_le_i, h1, hpos_rhs] at hu'_eq hpow2 ⊢
  nlinarith

/-- Every edge of `levelTree ℓ j` has length at most `levelBwBound ℓ` under `levelLayout ℓ j`. -/
theorem levelTree_layoutBandwidth_le : ∀ (ℓ j : ℕ),
    layoutBandwidth (levelTree ℓ j) (levelLayout ℓ j) ≤ levelBwBound ℓ
  | 0, j => by
    rw [layoutBandwidth_le_iff]
    intro u v hadj
    cases u with
    | base u =>
      cases v with
      | base v =>
        change (pathGraph (2 ^ j)).Adj u v at hadj
        rw [pathGraph_adj] at hadj
        simp only [levelLayout_val, levelPosVal, levelBwBound]
        omega
  | ℓ + 1, j => by
    rw [layoutBandwidth_le_iff]
    intro x y hadj
    simp only [levelLayout_val, levelBwBound]
    have hpos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    match x, y with
    | .spine s₁, .spine s₂ =>
      change (pathGraph (2 ^ j + ℓ + 1)).Adj s₁ s₂ at hadj
      rw [pathGraph_adj] at hadj
      have hstep : ∀ {a b : Fin (2 ^ j + ℓ + 1)}, a.val + 1 = b.val →
          Int.natAbs ((levelPosVal (ℓ + 1) j (.spine a) : ℤ) -
            (levelPosVal (ℓ + 1) j (.spine b) : ℤ)) ≤ ℓ + 2 := by
        intro a b hab
        simp only [levelPosVal]
        split_ifs with h1 h2
        · have : (ℓ + 2) * b.val = (ℓ + 2) * a.val + (ℓ + 2) := by
            rw [← hab]; ring
          omega
        · have ha : a.val = 2 ^ j - 1 := by omega
          have hb : b.val = 2 ^ j := by omega
          rw [ha, hb, Nat.mul_comm (ℓ + 2) (2 ^ j - 1)]
          omega
        · omega
        · omega
      rcases hadj with h | h
      · exact (hstep h).trans (le_max_left _ _)
      · have := hstep h; exact (by omega : Int.natAbs _ ≤ ℓ + 2).trans (le_max_left _ _)
    | .spine s, .sub i u =>
      rcases hadj with ⟨hs, rfl⟩
      have hpow_le : 2 ^ (i.val + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) i.isLt
      have hpow2 : 2 ^ (i.val + 1) = 2 ^ i.val + 2 ^ i.val := by ring
      have h1 : 1 ≤ 2 ^ i.val := Nat.one_le_two_pow
      have hs_lt : s.val < 2 ^ j := by omega
      have hpos_s : levelPosVal (ℓ + 1) j (.spine s) = (ℓ + 2) * (2 ^ j - 2 ^ i.val) := by
        simp only [levelPosVal, hs_lt, ↓reduceIte]; rw [hs]
      rw [hpos_s, levelPosVal_bridge_sub]
      set M := (ℓ + 2) * (2 ^ j - 2 ^ i.val)
      have hM : 1 ≤ M := Nat.mul_pos (by omega) (by omega)
      have hle1 : Int.natAbs ((M : ℤ) - ((M - 1 : ℕ) : ℤ)) ≤ 1 := by omega
      exact hle1.trans (by omega : 1 ≤ max (ℓ + 2) (2 * levelBwBound ℓ))
    | .sub i u, .spine s =>
      have hadj' : (levelTree (ℓ + 1) j).Adj (.spine s) (.sub i u) := hadj.symm
      rcases hadj' with ⟨hs, rfl⟩
      have hpow_le : 2 ^ (i.val + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) i.isLt
      have hpow2 : 2 ^ (i.val + 1) = 2 ^ i.val + 2 ^ i.val := by ring
      have h1 : 1 ≤ 2 ^ i.val := Nat.one_le_two_pow
      have hs_lt : s.val < 2 ^ j := by omega
      have hpos_s : levelPosVal (ℓ + 1) j (.spine s) = (ℓ + 2) * (2 ^ j - 2 ^ i.val) := by
        simp only [levelPosVal, hs_lt, ↓reduceIte]; rw [hs]
      rw [hpos_s, levelPosVal_bridge_sub]
      set M := (ℓ + 2) * (2 ^ j - 2 ^ i.val)
      have hM : 1 ≤ M := Nat.mul_pos (by omega) (by omega)
      have hle1 : Int.natAbs (((M - 1 : ℕ) : ℤ) - (M : ℤ)) ≤ 1 := by omega
      exact hle1.trans (by omega : 1 ≤ max (ℓ + 2) (2 * levelBwBound ℓ))
    | .sub i₁ u₁, .sub i₂ u₂ =>
      rcases hadj with ⟨rfl, hadj_sub⟩
      have hih := layoutBandwidth_le_iff.mp (levelTree_layoutBandwidth_le ℓ i₁.val) hadj_sub
      simp only [levelLayout_val] at hih
      have hu1_lt := levelPosVal_lt ℓ i₁.val u₁
      have hu2_lt := levelPosVal_lt ℓ i₁.val u₂
      set a := (ℓ + 1) * 2 ^ i₁.val - 1 - levelPosVal ℓ i₁.val u₁
      set b := (ℓ + 1) * 2 ^ i₁.val - 1 - levelPosVal ℓ i₁.val u₂
      have hab_diff : Int.natAbs ((a : ℤ) - (b : ℤ)) ≤ levelBwBound ℓ := by omega
      have hdiv_diff : ∀ {p q : ℕ}, p ≤ q → q / (ℓ + 1) - p / (ℓ + 1) ≤ q - p := by
        intro p q hpq
        have h1 : q / (ℓ + 1) ≤ p / (ℓ + 1) + (q - p) := by
          have : q = p + (q - p) := by omega
          have hdm := Nat.div_add_mod p (ℓ + 1)
          have hmod_lt : p % (ℓ + 1) < ℓ + 1 := Nat.mod_lt p (Nat.succ_pos ℓ)
          have hle : q < (ℓ + 1) * (p / (ℓ + 1) + (q - p) + 1) := by
            have hexp : (ℓ + 1) * (p / (ℓ + 1) + (q - p) + 1) =
                (ℓ + 1) * (p / (ℓ + 1)) + (ℓ + 1) * (q - p) + (ℓ + 1) := by ring
            have hge : q - p ≤ (ℓ + 1) * (q - p) := Nat.le_mul_of_pos_left _ (Nat.succ_pos ℓ)
            omega
          have hlt := Nat.div_lt_of_lt_mul hle
          omega
        omega
      have h2 : Int.natAbs ((levelPosVal (ℓ + 1) j (.sub i₁ u₁) : ℤ) -
          (levelPosVal (ℓ + 1) j (.sub i₁ u₂) : ℤ)) ≤ 2 * levelBwBound ℓ := by
        change Int.natAbs (((1 + (ℓ + 2) * (2 ^ j - 2 ^ (i₁.val + 1)) + a + a / (ℓ + 1) : ℕ) : ℤ) -
          ((1 + (ℓ + 2) * (2 ^ j - 2 ^ (i₁.val + 1)) + b + b / (ℓ + 1) : ℕ) : ℤ)) ≤
          2 * levelBwBound ℓ
        rcases le_total a b with hle | hle
        · have hd := hdiv_diff hle
          have hdm : a / (ℓ + 1) ≤ b / (ℓ + 1) := Nat.div_le_div_right hle
          omega
        · have hd := hdiv_diff hle
          have hdm : b / (ℓ + 1) ≤ a / (ℓ + 1) := Nat.div_le_div_right hle
          omega
      exact h2.trans (le_max_right _ _)

/-- `bandwidth (levelTree ℓ j) ≤ levelBwBound ℓ` (independent of `j`). -/
theorem levelTree_bandwidth_le (ℓ j : ℕ) : bandwidth (levelTree ℓ j) ≤ levelBwBound ℓ :=
  (bandwidth_le_layoutBandwidth _ _).trans (levelTree_layoutBandwidth_le ℓ j)

/-- Graph isomorphism between `levelTree 0 j` and `pathGraph (2 ^ j)`. -/
@[expose] def levelTreeZeroIso (j : ℕ) : levelTree 0 j ≃g pathGraph (2 ^ j) where
  toEquiv := levelVertZeroEquiv j
  map_rel_iff' := Iff.rfl

/-- Graph embedding of the spine `pathGraph (2 ^ j + ℓ + 1)` into `levelTree (ℓ + 1) j`. -/
@[expose] def levelSpineHom (ℓ j : ℕ) : pathGraph (2 ^ j + ℓ + 1) →g levelTree (ℓ + 1) j where
  toFun := LevelVert.spine
  map_rel' h := h

/-- Graph embedding of subtree `i` into `levelTree (ℓ + 1) j`. -/
@[expose] def levelSubHom (ℓ j : ℕ) (i : Fin j) : levelTree ℓ i.val →g levelTree (ℓ + 1) j where
  toFun u := .sub i u
  map_rel' h := ⟨rfl, h⟩

/-- Monotone path in `pathGraph m` from `a` to `b` when `a.val ≤ b.val`. -/
theorem pathGraph_walk_of_le (m : ℕ) {a b : Fin m} (hab : a.val ≤ b.val) :
    ∃ p : (pathGraph m).Walk a b,
      p.IsPath ∧ p.length = b.val - a.val ∧ ∀ z ∈ p.support, a.val ≤ z.val := by
  obtain ⟨d, hd⟩ : ∃ d, b.val = a.val + d := ⟨b.val - a.val, by omega⟩
  induction d generalizing a b with
  | zero =>
    have heq : a = b := Fin.ext (by omega)
    subst heq
    exact ⟨Walk.nil, Walk.IsPath.nil, by simp, fun z hz ↦ by
      simp only [Walk.support_nil, List.mem_singleton] at hz; subst hz; exact le_rfl⟩
  | succ d ih =>
    let a1 : Fin m := ⟨a.val + 1, by omega⟩
    have hadj : (pathGraph m).Adj a a1 := pathGraph_adj.mpr (Or.inl rfl)
    obtain ⟨p', hp'_path, hp'_len, hp'_supp⟩ :=
      ih (a := a1) (b := b) (by dsimp [a1]; omega) (by dsimp [a1]; omega)
    have ha_not : a ∉ p'.support := fun hmem ↦ by
      have hge := hp'_supp a hmem
      dsimp [a1] at hge
      omega
    refine ⟨Walk.cons hadj p', hp'_path.cons ha_not, by simp [hp'_len, a1]; omega, fun z hz ↦ ?_⟩
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact le_rfl
    · exact (by dsimp [a1]; omega : a.val ≤ a1.val).trans (hp'_supp z hz')

/-- Every inductive tree `levelTree ℓ j` is connected. -/
theorem levelTree_connected : ∀ (ℓ j : ℕ), (levelTree ℓ j).Connected
  | 0, j => (levelTreeZeroIso j).connected_iff.mpr
      (SimpleGraph.isTree_pathGraph.mpr (Nat.two_pow_pos j).ne').1
  | ℓ + 1, j => by
    have hpow_pos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have hreach_root : ∀ v : LevelVert (ℓ + 1) j,
        (levelTree (ℓ + 1) j).Reachable (levelRoot (ℓ + 1) j) v := by
      intro v
      cases v with
      | spine s =>
        obtain ⟨p, _, _, _⟩ := pathGraph_walk_of_le (2 ^ j + ℓ + 1)
          (a := ⟨0, by omega⟩) (b := s) (Nat.zero_le _)
        exact ⟨p.map (levelSpineHom ℓ j)⟩
      | sub i u =>
        have hpow_le : 2 ^ i.val ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) i.isLt.le
        have hi_pos : 1 ≤ 2 ^ i.val := Nat.one_le_two_pow
        let vi : Fin (2 ^ j + ℓ + 1) := ⟨2 ^ j - 2 ^ i.val, by omega⟩
        obtain ⟨p1, _, _, _⟩ := pathGraph_walk_of_le (2 ^ j + ℓ + 1)
          (a := ⟨0, by omega⟩) (b := vi) (Nat.zero_le _)
        have hbridge : (levelTree (ℓ + 1) j).Adj (.spine vi) (.sub i (levelRoot ℓ i.val)) :=
          ⟨rfl, rfl⟩
        obtain ⟨p2⟩ := (levelTree_connected ℓ i.val) (levelRoot ℓ i.val) u
        exact ⟨((p1.map (levelSpineHom ℓ j)).append
          (Walk.cons hbridge (p2.map (levelSubHom ℓ j i))))⟩
    exact ⟨fun u v ↦ (hreach_root u).symm.trans (hreach_root v)⟩

/-- Every `levelTree ℓ j` is a tree, proved via `isTree_iff_connected_and_card`. -/
theorem levelTree_isTree : ∀ (ℓ j : ℕ), (levelTree ℓ j).IsTree
  | 0, j => by
    have hpath := SimpleGraph.isTree_pathGraph.mpr (Nat.two_pow_pos j).ne'
    have hconn : (levelTree 0 j).Connected := (levelTreeZeroIso j).connected_iff.mpr hpath.1
    have hacyc : (levelTree 0 j).IsAcyclic := fun v c hc ↦
      hpath.isAcyclic _ (hc.map (f := (levelTreeZeroIso j).toHom) (levelTreeZeroIso j).injective)
    exact ⟨hconn, hacyc⟩
  | ℓ + 1, j => by
    classical
    have hpow_pos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨levelTree_connected (ℓ + 1) j, ?_⟩
    let E := (levelTree (ℓ + 1) j).edgeSet
    let Espine : Set (Sym2 (LevelVert (ℓ + 1) j)) :=
      (fun e ↦ Sym2.map LevelVert.spine e) '' (pathGraph (2 ^ j + ℓ + 1)).edgeSet
    let Ebridge : Set (Sym2 (LevelVert (ℓ + 1) j)) :=
      (fun i : Fin j ↦
        s(LevelVert.spine (⟨2 ^ j - 2 ^ i.val, by
            have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) i.isLt.le
            have := Nat.two_pow_pos i.val; omega⟩ : Fin (2 ^ j + ℓ + 1)),
          LevelVert.sub i (levelRoot ℓ i.val))) '' Set.univ
    let Esub (i : Fin j) : Set (Sym2 (LevelVert (ℓ + 1) j)) :=
      (fun e ↦ Sym2.map (LevelVert.sub i) e) '' (levelTree ℓ i.val).edgeSet
    have hE_eq : E = Espine ∪ Ebridge ∪ ⋃ i : Fin j, Esub i := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        simp only [E, Espine, Ebridge, Esub, SimpleGraph.mem_edgeSet, Set.mem_union,
          Set.mem_image, Set.mem_iUnion, Set.mem_univ, true_and]
        match x, y with
        | .spine s₁, .spine s₂ =>
          constructor
          · intro h
            exact Or.inl (Or.inl ⟨s(s₁, s₂), h, rfl⟩)
          · rintro ((⟨e', he', hmap⟩ | ⟨i, hbr⟩) | ⟨i, e', _, hmap⟩)
            · induction e' using Sym2.ind with
              | _ a b =>
                simp only [Sym2.map_mk, Sym2.eq_iff, LevelVert.spine.injEq] at hmap
                rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact he'
                · exact he'.symm
            · simp only [Sym2.eq_iff] at hbr
              rcases hbr with ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
            · induction e' using Sym2.ind with
              | _ a b =>
                simp only [Sym2.map_mk, Sym2.eq_iff] at hmap
                rcases hmap with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
        | .spine s, .sub i u =>
          constructor
          · rintro ⟨hs, rfl⟩
            refine Or.inl (Or.inr ⟨i, ?_⟩)
            have hi_le : 2 ^ i.val ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) i.isLt.le
            have hi_pos : 1 ≤ 2 ^ i.val := Nat.one_le_two_pow
            have hs_eq : (⟨2 ^ j - 2 ^ i.val, by omega⟩ : Fin (2 ^ j + ℓ + 1)) = s :=
              Fin.ext hs.symm
            rw [hs_eq]
          · rintro ((⟨e', _, hmap⟩ | ⟨i', hbr⟩) | ⟨i', e', _, hmap⟩)
            · induction e' using Sym2.ind with
              | _ a b =>
                simp only [Sym2.map_mk, Sym2.eq_iff] at hmap
                rcases hmap with ⟨_, h2⟩ | ⟨h1, _⟩
                · cases h2
                · cases h1
            · simp only [Sym2.eq_iff] at hbr
              rcases hbr with ⟨h1, h2⟩ | ⟨h1, _⟩
              · cases h1; cases h2; exact ⟨rfl, rfl⟩
              · cases h1
            · induction e' using Sym2.ind with
              | _ a b =>
                simp only [Sym2.map_mk, Sym2.eq_iff] at hmap
                rcases hmap with ⟨h1, _⟩ | ⟨_, h2⟩
                · cases h1
                · cases h2
        | .sub i u, .spine s =>
          constructor
          · rintro ⟨hs, rfl⟩
            refine Or.inl (Or.inr ⟨i, ?_⟩)
            have hi_le : 2 ^ i.val ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) i.isLt.le
            have hi_pos : 1 ≤ 2 ^ i.val := Nat.one_le_two_pow
            have hs_eq : (⟨2 ^ j - 2 ^ i.val, by omega⟩ : Fin (2 ^ j + ℓ + 1)) = s :=
              Fin.ext hs.symm
            rw [hs_eq, Sym2.eq_swap]
          · rintro ((⟨e', _, hmap⟩ | ⟨i', hbr⟩) | ⟨i', e', _, hmap⟩)
            · induction e' using Sym2.ind with
              | _ a b =>
                simp only [Sym2.map_mk, Sym2.eq_iff] at hmap
                rcases hmap with ⟨h1, _⟩ | ⟨_, h2⟩
                · cases h1
                · cases h2
            · simp only [Sym2.eq_iff] at hbr
              rcases hbr with ⟨h1, _⟩ | ⟨h1, h2⟩
              · cases h1
              · cases h1; cases h2; exact ⟨rfl, rfl⟩
            · induction e' using Sym2.ind with
              | _ a b =>
                simp only [Sym2.map_mk, Sym2.eq_iff] at hmap
                rcases hmap with ⟨_, h2⟩ | ⟨h1, _⟩
                · cases h2
                · cases h1
        | .sub i₁ u₁, .sub i₂ u₂ =>
          constructor
          · rintro ⟨rfl, hadj⟩
            exact Or.inr ⟨i₁, s(u₁, u₂), hadj, rfl⟩
          · rintro ((⟨e', _, hmap⟩ | ⟨i', hbr⟩) | ⟨i', e', he', hmap⟩)
            · induction e' using Sym2.ind with
              | _ a b =>
                simp only [Sym2.map_mk, Sym2.eq_iff] at hmap
                rcases hmap with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
            · simp only [Sym2.eq_iff] at hbr
              rcases hbr with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
            · induction e' using Sym2.ind with
              | _ a b =>
                simp only [Sym2.map_mk, Sym2.eq_iff] at hmap
                rcases hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · cases h1; cases h2; exact ⟨rfl, he'⟩
                · cases h1; cases h2; exact ⟨rfl, he'.symm⟩
    have hdisj_sb : Disjoint Espine Ebridge := by
      rw [Set.disjoint_left]
      rintro _ ⟨e₁, _, rfl⟩ ⟨i, _, hbr⟩
      induction e₁ using Sym2.ind with
      | _ a b =>
        simp only [Sym2.map_mk, Sym2.eq_iff] at hbr
        rcases hbr with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    have hdisj_s_sub : Disjoint Espine (⋃ i : Fin j, Esub i) := by
      rw [Set.disjoint_left]
      rintro _ ⟨e₁, _, rfl⟩ hu
      rcases Set.mem_iUnion.mp hu with ⟨i, e₂, _, hmap⟩
      induction e₁ using Sym2.ind with
      | _ a b =>
        induction e₂ using Sym2.ind with
        | _ c d =>
          simp only [Sym2.map_mk, Sym2.eq_iff] at hmap
          rcases hmap with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    have hdisj_b_sub : Disjoint Ebridge (⋃ i : Fin j, Esub i) := by
      rw [Set.disjoint_left]
      rintro _ ⟨i₁, _, rfl⟩ hu
      rcases Set.mem_iUnion.mp hu with ⟨i₂, e₂, _, hmap⟩
      induction e₂ using Sym2.ind with
      | _ c d =>
        simp only [Sym2.map_mk, Sym2.eq_iff] at hmap
        rcases hmap with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h
    have hdisj_sub : Pairwise fun i₁ i₂ : Fin j ↦ Disjoint (Esub i₁) (Esub i₂) := by
      intro i₁ i₂ hne
      rw [Set.disjoint_left]
      rintro _ ⟨e₁, _, rfl⟩ ⟨e₂, _, hmap⟩
      induction e₁ using Sym2.ind with
      | _ a b =>
        induction e₂ using Sym2.ind with
        | _ c d =>
          simp only [Sym2.map_mk, Sym2.eq_iff] at hmap
          rcases hmap with ⟨h, _⟩ | ⟨h, _⟩ <;> (cases h; exact hne rfl)
    have hcard_spine : Espine.ncard = 2 ^ j + ℓ := by
      have hinj : Function.Injective (Sym2.map (LevelVert.spine : Fin (2 ^ j + ℓ + 1) →
          LevelVert (ℓ + 1) j)) := Sym2.map.injective fun _ _ h ↦ by cases h; rfl
      dsimp only [Espine]
      rw [Set.ncard_image_of_injective _ hinj]
      have htree_p := (SimpleGraph.isTree_iff_connected_and_card.mp
        (SimpleGraph.isTree_pathGraph.mpr (by omega : 2 ^ j + ℓ + 1 ≠ 0))).2
      rw [Nat.card_coe_set_eq, Nat.card_fin] at htree_p
      omega
    have hcard_bridge : Ebridge.ncard = j := by
      have hinj : Function.Injective (fun i : Fin j ↦
          s(LevelVert.spine (⟨2 ^ j - 2 ^ i.val, by
              have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) i.isLt.le
              have := Nat.two_pow_pos i.val; omega⟩ : Fin (2 ^ j + ℓ + 1)),
            LevelVert.sub i (levelRoot ℓ i.val))) := by
        intro i₁ i₂ h
        simp only [Sym2.eq_iff] at h
        rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
        · cases h2; rfl
        · cases h1
      dsimp only [Ebridge]
      rw [Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_fin]
    have hcard_sub : ∀ i : Fin j, (Esub i).ncard + 1 = Fintype.card (LevelVert ℓ i.val) := by
      intro i
      have hinj : Function.Injective (Sym2.map (LevelVert.sub i : LevelVert ℓ i.val →
          LevelVert (ℓ + 1) j)) := Sym2.map.injective fun _ _ h ↦ by cases h; rfl
      dsimp only [Esub]
      rw [Set.ncard_image_of_injective _ hinj]
      have htree_i := (SimpleGraph.isTree_iff_connected_and_card.mp (levelTree_isTree ℓ i.val)).2
      rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at htree_i
      exact htree_i
    have hcard_iUnion : (⋃ i : Fin j, Esub i).ncard = ∑ i : Fin j, (Esub i).ncard := by
      have hfin : (⋃ i : Fin j, Esub i).toFinset =
          Finset.univ.biUnion (fun i : Fin j ↦ (Esub i).toFinset) := by
        ext e; simp
      rw [Set.ncard_eq_toFinset_card', hfin, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Set.ncard_eq_toFinset_card']
      · intro i₁ _ i₂ _ hne
        change Disjoint (Esub i₁).toFinset (Esub i₂).toFinset
        rw [Finset.disjoint_left]
        intro e he1 he2
        exact Set.disjoint_left.mp (hdisj_sub hne) (Set.mem_toFinset.mp he1)
          (Set.mem_toFinset.mp he2)
    have hcard_E : E.ncard = Espine.ncard + Ebridge.ncard + (⋃ i : Fin j, Esub i).ncard := by
      rw [hE_eq, Set.ncard_union_eq (Disjoint.union_left hdisj_s_sub hdisj_b_sub)
        (Set.toFinite _) (Set.toFinite _),
        Set.ncard_union_eq hdisj_sb (Set.toFinite _) (Set.toFinite _)]
    have hsum_eq : j + ∑ i : Fin j, (Esub i).ncard =
        ∑ i : Fin j, Fintype.card (LevelVert ℓ i.val) := by
      calc j + ∑ i : Fin j, (Esub i).ncard
          = ∑ _i : Fin j, 1 + ∑ i : Fin j, (Esub i).ncard := by simp
        _ = ∑ i : Fin j, ((Esub i).ncard + 1) := by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by omega
        _ = ∑ i : Fin j, Fintype.card (LevelVert ℓ i.val) :=
            Finset.sum_congr rfl fun i _ ↦ hcard_sub i
    have hcard_V : Fintype.card (LevelVert (ℓ + 1) j) =
        (2 ^ j + ℓ + 1) + ∑ i : Fin j, Fintype.card (LevelVert ℓ i.val) := by
      rw [Fintype.card_congr (levelVertSuccEquiv ℓ j), Fintype.card_sum, Fintype.card_fin,
        Fintype.card_sigma]
    rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    change E.ncard + 1 = Fintype.card (LevelVert (ℓ + 1) j)
    omega

/-- Exact distance from `levelRoot (ℓ + 1) j` to spine vertex `.spine s`. -/
theorem edist_levelRoot_spine (ℓ j : ℕ) (s : Fin (2 ^ j + ℓ + 1)) :
    (levelTree (ℓ + 1) j).edist (levelRoot (ℓ + 1) j) (.spine s) = (s.val : ℕ∞) := by
  have hpow_pos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  obtain ⟨p, hp_path, hp_len, _⟩ := pathGraph_walk_of_le (2 ^ j + ℓ + 1)
    (a := ⟨0, by omega⟩) (b := s) (Nat.zero_le _)
  have hsp_inj : Function.Injective (levelSpineHom ℓ j) := fun _ _ h ↦ by cases h; rfl
  have hp_map : (p.map (levelSpineHom ℓ j)).IsPath := hp_path.map hsp_inj
  have hed := edist_eq_length_of_isPath_of_isTree (levelTree_isTree (ℓ + 1) j) hp_map
  change (levelTree (ℓ + 1) j).edist (levelSpineHom ℓ j ⟨0, by omega⟩) (levelSpineHom ℓ j s) = _
  rw [hed, Walk.length_map, hp_len]
  simp

/-- Exact distance from `levelRoot (ℓ + 1) j` to subtree vertex `.sub i u`. -/
theorem edist_levelRoot_sub (ℓ j : ℕ) (i : Fin j) (u : LevelVert ℓ i.val) :
    (levelTree (ℓ + 1) j).edist (levelRoot (ℓ + 1) j) (.sub i u) =
      ((2 ^ j - 2 ^ i.val + 1 : ℕ) : ℕ∞) + (levelTree ℓ i.val).edist (levelRoot ℓ i.val) u := by
  have hpow_pos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have hpow_le : 2 ^ i.val ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) i.isLt.le
  have hi_pos : 1 ≤ 2 ^ i.val := Nat.one_le_two_pow
  let vi : Fin (2 ^ j + ℓ + 1) := ⟨2 ^ j - 2 ^ i.val, by omega⟩
  obtain ⟨p1, hp1_path, hp1_len, _⟩ := pathGraph_walk_of_le (2 ^ j + ℓ + 1)
    (a := ⟨0, by omega⟩) (b := vi) (Nat.zero_le _)
  obtain ⟨p2, hp2_path, _⟩ := (levelTree_isTree ℓ i.val).existsUnique_path (levelRoot ℓ i.val) u
  have hbridge : (levelTree (ℓ + 1) j).Adj (levelSpineHom ℓ j vi)
      (levelSubHom ℓ j i (levelRoot ℓ i.val)) := ⟨rfl, rfl⟩
  have hsp_inj : Function.Injective (levelSpineHom ℓ j) := fun _ _ h ↦ by cases h; rfl
  have hsub_inj : Function.Injective (levelSubHom ℓ j i) := fun _ _ h ↦ by cases h; rfl
  have hp1_map : (p1.map (levelSpineHom ℓ j)).IsPath := hp1_path.map hsp_inj
  have hp2_map : (p2.map (levelSubHom ℓ j i)).IsPath := hp2_path.map hsub_inj
  have hcons_path : (Walk.cons hbridge (p2.map (levelSubHom ℓ j i))).IsPath := by
    refine hp2_map.cons ?_
    intro hmem
    rw [Walk.support_map] at hmem
    rcases List.mem_map.mp hmem with ⟨w, _, hw⟩
    cases hw
  have happ_path : ((p1.map (levelSpineHom ℓ j)).append
      (Walk.cons hbridge (p2.map (levelSubHom ℓ j i)))).IsPath := by
    rw [Walk.isPath_append]
    refine ⟨hp1_map, hcons_path.tail, fun z hz1 hz2 ↦ ?_⟩
    rw [Walk.support_map] at hz1
    rcases List.mem_map.mp hz1 with ⟨s, _, rfl⟩
    rw [Walk.support_cons, List.tail_cons, Walk.support_map] at hz2
    rcases List.mem_map.mp hz2 with ⟨w, _, hw⟩
    cases hw
  have hed1 := edist_eq_length_of_isPath_of_isTree (levelTree_isTree (ℓ + 1) j) happ_path
  have hed2 := edist_eq_length_of_isPath_of_isTree (levelTree_isTree ℓ i.val) hp2_path
  change (levelTree (ℓ + 1) j).edist (levelSpineHom ℓ j ⟨0, by omega⟩) (levelSubHom ℓ j i u) = _
  rw [hed1, hed2]
  simp only [Walk.length_append, Walk.length_cons, Walk.length_map, hp1_len, vi]
  norm_cast
  omega

private lemma sum_range_choose_eq (ℓ j : ℕ) :
    ∑ i ∈ Finset.range j, Nat.choose i ℓ = Nat.choose j (ℓ + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ih, Nat.add_comm]
    exact (Nat.choose_succ_succ j ℓ).symm

/-- Hockey-stick lower bound on the widest layer size of `levelTree ℓ j`:
`Nat.choose j ℓ ≤ |(bfsLayer (levelTree ℓ j) (levelRoot ℓ j) (2 ^ j + ℓ - 1))|`. -/
theorem choose_le_ncard_bfsLayer_levelTree : ∀ (ℓ j : ℕ),
    Nat.choose j ℓ ≤ (bfsLayer (levelTree ℓ j) (levelRoot ℓ j) (2 ^ j + ℓ - 1)).ncard
  | 0, j => by
    have hpos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    let leaf : Fin (2 ^ j) := ⟨2 ^ j - 1, by omega⟩
    obtain ⟨p, hp_path, hp_len, _⟩ := pathGraph_walk_of_le (2 ^ j)
      (a := ⟨0, Nat.two_pow_pos j⟩) (b := leaf) (Nat.zero_le _)
    have hmem : LevelVert.base leaf ∈
        bfsLayer (levelTree 0 j) (levelRoot 0 j) (2 ^ j + 0 - 1) := by
      rw [mem_bfsLayer_iff]
      have hp_map : (p.map (levelTreeZeroIso j).symm.toHom).IsPath :=
        hp_path.map (levelTreeZeroIso j).symm.injective
      have hed := edist_eq_length_of_isPath_of_isTree (levelTree_isTree 0 j) hp_map
      rw [Walk.length_map, hp_len] at hed
      simpa [levelRoot, leaf, levelTreeZeroIso, levelVertZeroEquiv] using hed
    rw [Nat.choose_zero_right]
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨LevelVert.base leaf, hmem⟩
  | ℓ + 1, j => by
    classical
    let S (i : Fin j) : Set (LevelVert (ℓ + 1) j) :=
      LevelVert.sub i '' bfsLayer (levelTree ℓ i.val) (levelRoot ℓ i.val) (2 ^ i.val + ℓ - 1)
    have hsub : (⋃ i : Fin j, S i) ⊆
        bfsLayer (levelTree (ℓ + 1) j) (levelRoot (ℓ + 1) j) (2 ^ j + (ℓ + 1) - 1) := by
      intro x hx
      rcases Set.mem_iUnion.mp hx with ⟨i, u, hu, rfl⟩
      rw [mem_bfsLayer_iff] at hu ⊢
      rw [edist_levelRoot_sub, hu]
      have hpow_le : 2 ^ i.val ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) i.isLt.le
      have hpos : 1 ≤ 2 ^ i.val := Nat.one_le_two_pow
      norm_cast
      omega
    have hdisj : Pairwise fun i₁ i₂ : Fin j ↦ Disjoint (S i₁) (S i₂) := by
      intro i₁ i₂ hne
      rw [Set.disjoint_left]
      rintro _ ⟨u₁, _, rfl⟩ ⟨u₂, _, heq⟩
      cases heq
      exact hne rfl
    have hcard_iUnion : (⋃ i : Fin j, S i).ncard = ∑ i : Fin j, (S i).ncard := by
      have hfin : (⋃ i : Fin j, S i).toFinset =
          Finset.univ.biUnion (fun i : Fin j ↦ (S i).toFinset) := by ext x; simp
      rw [Set.ncard_eq_toFinset_card', hfin, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Set.ncard_eq_toFinset_card']
      · intro i₁ _ i₂ _ hne
        change Disjoint (S i₁).toFinset (S i₂).toFinset
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact Set.disjoint_left.mp (hdisj hne) (Set.mem_toFinset.mp hx1) (Set.mem_toFinset.mp hx2)
    have hcard_S : ∀ i : Fin j, Nat.choose i.val ℓ ≤ (S i).ncard := by
      intro i
      have hinj : Function.Injective (LevelVert.sub i : LevelVert ℓ i.val → LevelVert (ℓ + 1) j) :=
        fun _ _ h ↦ by cases h; rfl
      dsimp only [S]
      rw [Set.ncard_image_of_injective _ hinj]
      exact choose_le_ncard_bfsLayer_levelTree ℓ i.val
    calc Nat.choose j (ℓ + 1)
        = ∑ i ∈ Finset.range j, Nat.choose i ℓ := (sum_range_choose_eq ℓ j).symm
      _ = ∑ i : Fin j, Nat.choose i.val ℓ := (Fin.sum_univ_eq_sum_range _ j).symm
      _ ≤ ∑ i : Fin j, (S i).ncard := Finset.sum_le_sum fun i _ ↦ hcard_S i
      _ = (⋃ i : Fin j, S i).ncard := hcard_iUnion.symm
      _ ≤ (bfsLayer (levelTree (ℓ + 1) j) (levelRoot (ℓ + 1) j) (2 ^ j + (ℓ + 1) - 1)).ncard :=
          Set.ncard_le_ncard hsub

/-- Asymptotic binomial-vs-logarithm inequality: for `1 ≤ m`, `2 * k ≤ j`, and `m ≤ 2 ^ j`,
`((1 / (4 * Real.log 2)) ^ k / k!) * (Real.log (m * 2 ^ j)) ^ k ≤ Nat.choose j k`. -/
theorem polylog_le_choose_of_large {k m j : ℕ} (hm : 1 ≤ m) (hjk : 2 * k ≤ j)
    (hjm : m ≤ 2 ^ j) :
    ((1 / (4 * Real.log 2)) ^ k / (Nat.factorial k : ℝ)) *
        (Real.log ((m * 2 ^ j : ℕ) : ℝ)) ^ k ≤ (Nat.choose j k : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hfact_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by positivity
  have hlog_le : Real.log ((m * 2 ^ j : ℕ) : ℝ) ≤ 2 * (j : ℝ) * Real.log 2 := by
    have hle_nat : m * 2 ^ j ≤ 2 ^ (2 * j) := by
      calc m * 2 ^ j ≤ 2 ^ j * 2 ^ j := Nat.mul_le_mul_right _ hjm
        _ = 2 ^ (2 * j) := by rw [← pow_add, two_mul]
    have hpos_m : (0 : ℝ) < ((m * 2 ^ j : ℕ) : ℝ) := by
      have : 0 < m * 2 ^ j := Nat.mul_pos (by omega) (Nat.two_pow_pos j)
      exact_mod_cast this
    have hle_r : ((m * 2 ^ j : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * j) := by exact_mod_cast hle_nat
    calc Real.log ((m * 2 ^ j : ℕ) : ℝ)
        ≤ Real.log ((2 : ℝ) ^ (2 * j)) := Real.log_le_log hpos_m hle_r
      _ = ((2 * j : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (2 * j)
      _ = 2 * (j : ℝ) * Real.log 2 := by push_cast; ring
  have hlog_nonneg : 0 ≤ Real.log ((m * 2 ^ j : ℕ) : ℝ) := by
    apply Real.log_nonneg
    have : 1 ≤ m * 2 ^ j := Nat.mul_pos (by omega) (Nat.two_pow_pos j)
    exact_mod_cast this
  have hdesc : ∀ r : ℕ, r ≤ k → (j - k) ^ r ≤ j.descFactorial r := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, Nat.descFactorial_succ]
      have h1 : j - k ≤ j - r := by omega
      calc (j - k) ^ r * (j - k) ≤ j.descFactorial r * (j - r) :=
            Nat.mul_le_mul (ih (by omega)) h1
        _ = (j - r) * j.descFactorial r := Nat.mul_comm _ _
  have hdesc_k : (j - k) ^ k ≤ Nat.choose j k * Nat.factorial k := by
    rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact hdesc k le_rfl
  have hhalf : (j : ℝ) / 2 ≤ ((j - k : ℕ) : ℝ) := by
    have : j ≤ 2 * (j - k) := by omega
    have hr : (j : ℝ) ≤ 2 * ((j - k : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hdiv1 : Real.log ((m * 2 ^ j : ℕ) : ℝ) / (4 * Real.log 2) ≤ (j : ℝ) / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hpow1 : (Real.log ((m * 2 ^ j : ℕ) : ℝ) / (4 * Real.log 2)) ^ k ≤ ((j : ℝ) / 2) ^ k :=
    pow_le_pow_left₀ (by positivity) hdiv1 k
  have hpow2 : ((j : ℝ) / 2) ^ k ≤ ((j - k : ℕ) : ℝ) ^ k :=
    pow_le_pow_left₀ (by positivity) hhalf k
  have hpow3 : ((j - k : ℕ) : ℝ) ^ k ≤ (Nat.choose j k : ℝ) * (Nat.factorial k : ℝ) := by
    exact_mod_cast hdesc_k
  have hcomb : (Real.log ((m * 2 ^ j : ℕ) : ℝ) / (4 * Real.log 2)) ^ k ≤
      (Nat.choose j k : ℝ) * (Nat.factorial k : ℝ) :=
    hpow1.trans (hpow2.trans hpow3)
  calc ((1 / (4 * Real.log 2)) ^ k / (Nat.factorial k : ℝ)) *
        (Real.log ((m * 2 ^ j : ℕ) : ℝ)) ^ k
      = (Real.log ((m * 2 ^ j : ℕ) : ℝ) / (4 * Real.log 2)) ^ k / (Nat.factorial k : ℝ) := by
        rw [div_pow, div_pow, one_pow]; ring
    _ ≤ ((Nat.choose j k : ℝ) * (Nat.factorial k : ℝ)) / (Nat.factorial k : ℝ) :=
        div_le_div_of_nonneg_right hcomb hfact_pos.le
    _ = (Nat.choose j k : ℝ) := mul_div_cancel_right₀ _ hfact_pos.ne'

/-- **Theorem `theorem:lower` (Lower bound on BFS width, `main.tex:548-655`)**: For every
non-negative integer `k`, there exist constants `B : ℕ` and `c > 0` such that for arbitrarily
large `n`, there exists an `n`-vertex tree `T` with `bandwidth T ≤ B` and
`c * (Real.log n) ^ k ≤ bfsWidth T`. -/
theorem exists_tree_bounded_bandwidth_polylog_bfsWidth (k : ℕ) :
    ∃ (B : ℕ) (c : ℝ), 0 < c ∧
      ∀ N : ℕ, ∃ n ≥ N, ∃ T : SimpleGraph (Fin n),
        T.IsTree ∧ bandwidth T ≤ B ∧ c * (Real.log (n : ℝ)) ^ k ≤ (bfsWidth T : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨levelBwBound k, (1 / (4 * Real.log 2)) ^ k / (Nat.factorial k : ℝ), by positivity,
    fun N ↦ ?_⟩
  let j := max (max (2 * k) (k + 1)) N
  let n := (k + 1) * 2 ^ j
  have hn_ge : N ≤ n := by
    have h1 : N ≤ j := le_max_right _ _
    have h2 : j < 2 ^ j := Nat.lt_two_pow_self
    have h3 : 2 ^ j ≤ n := Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
    omega
  have hjm : k + 1 ≤ 2 ^ j := by
    have h1 : k + 1 ≤ j := le_trans (le_max_right _ _) (le_max_left _ _)
    exact h1.trans Nat.lt_two_pow_self.le
  have hjk : 2 * k ≤ j := le_trans (le_max_left _ _) (le_max_left _ _)
  let e : LevelVert k j ≃ Fin n := levelLayout k j
  let T : SimpleGraph (Fin n) := (levelTree k j).comap e.symm
  let hiso : levelTree k j ≃g T :=
    { toEquiv := e
      map_rel_iff' := by intro a b; simp [T] }
  have hT_tree : T.IsTree := by
    have hconn : T.Connected := hiso.connected_iff.mp (levelTree_isTree k j).1
    have hacyc : T.IsAcyclic := by
      intro v c hc
      exact (levelTree_isTree k j).isAcyclic _ (hc.map (f := hiso.symm.toHom) hiso.symm.injective)
    exact ⟨hconn, hacyc⟩
  have hT_bw : bandwidth T ≤ levelBwBound k := by
    rw [← bandwidth_iso hiso]
    exact levelTree_bandwidth_le k j
  have hT_bfsw : Nat.choose j k ≤ bfsWidth T := by
    rw [← bfsWidth_iso hiso]
    exact (choose_le_ncard_bfsLayer_levelTree k j).trans
      (ncard_bfsLayer_le_bfsWidth _ _ _)
  refine ⟨n, hn_ge, T, hT_tree, hT_bw, ?_⟩
  exact (polylog_le_choose_of_large (Nat.succ_pos k) hjk hjm).trans (by exact_mod_cast hT_bfsw)

end LevelTreeConstruction

end Papers.arxiv_2505_10789
