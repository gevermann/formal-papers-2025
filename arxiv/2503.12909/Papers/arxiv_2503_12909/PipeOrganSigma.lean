module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasem Hamoud, Duaa Abdullah, "Topological
   Indices With Degree Sequence $\mathscr{D}$ of Tree", arXiv:2503.12909,
   https://arxiv.org/abs/2503.12909. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2503_12909.CaterpillarSigmaFormula

import Mathlib.Tactic.FinCases

/-!
# Cone-Basis Decomposition and Universal Pipe-Organ $\sigma$-Irregularity Minimum

This module formalizes under standard Lean axioms the monotone-cone decomposition of
`sigmaPathBilinear` and proves that for every spine length `2 ≤ r` and every non-decreasing
spine-degree sequence `d : Fin r → ℕ` with `2 ≤ d ⟨0, _⟩`, the unimodal pipe-organ permutation
`pipeOrganPerm r` universally minimizes `(caterpillarOfSpineDeg (d ∘ π)).sigmaIrregularity`
over all permutations `π : Equiv.Perm (Fin r)`.

## Main declarations

- **Unimodal pipe-organ permutation**:
  `pipeOrganPerm`, `pipeOrganPerm_val_apply`, `pipeOrganPerm3_coe_eq`, `pipeOrganPerm4_coe_eq`,
  `pipeOrganPerm5_coe_eq`, `pipeOrganPerm6_coe_eq`.
- **Monotone-cone basis and path-subgraph edge counts**:
  `monoInc`, `monoInc_def`, `monoInc_nonneg`, `eq_sum_monoInc`, `coneCoeff`, `coneCoeff_def`,
  `coneCoeff_comm`, `subsetConeCoeff`, `subsetConeCoeff_def`, `subsetConeCoeff_comm`,
  `coneCoeff_eq_subsetConeCoeff`, `two_mul_sigmaPathBilinear_eq_cone_sum`, `pathEdgeCount`,
  `pathEdgeCount_def`, `pathDegIn`, `pathDegIn_def`, `pathDegIn_le_two`,
  `subsetConeCoeff_eq_sum_pathDegIn`, `subsetConeCoeff_self`, `card_filter_le_perm`.
- **Universal pipe-organ minimization (`2 ≤ r`)**:
  `sigmaPathBilinear_le_pipeOrganPerm`, `sigmaIrregularity_pipeOrganPerm_le`.

## Source correspondence

Corresponds to Section 3.2 (`main.tex` L461–665), establishing the
universal spine-permutation minimum underlying the $\sigma_{\min}$ branches of Lemmas 3.7–3.8 and
Hypothesizes 2–3.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2503_12909

/-! ### 1. Pipe-Organ Permutation and Monotone-Cone Decomposition -/

section ConeDecomposition

/-- The unimodal pipe-organ permutation on `Fin r`, placing a non-decreasing sequence
`d_0 ≤ d_1 ≤ ... ≤ d_{r-1}` in centered order `(d_0, d_2, d_4, ..., d_5, d_3, d_1)`. -/
def pipeOrganPerm (r : ℕ) : Equiv.Perm (Fin r) where
  toFun i :=
    ⟨if 2 * i.val < r then 2 * i.val else 2 * (r - 1 - i.val) + 1,
      by have := i.isLt; split_ifs <;> omega⟩
  invFun k :=
    ⟨if k.val % 2 = 0 then k.val / 2 else r - 1 - k.val / 2,
      by have := k.isLt; split_ifs <;> omega⟩
  left_inv i := by
    ext; dsimp only; have := i.isLt; split_ifs <;> omega
  right_inv k := by
    ext; dsimp only; have := k.isLt; split_ifs <;> omega

/-- Value formula for `pipeOrganPerm r i`. -/
@[simp] theorem pipeOrganPerm_val_apply (r : ℕ) (i : Fin r) :
    (pipeOrganPerm r i).val =
      if 2 * i.val < r then 2 * i.val else 2 * (r - 1 - i.val) + 1 := by rfl

/-- Explicit function table of `pipeOrganPerm 3`: `![0, 2, 1]`. -/
theorem pipeOrganPerm3_coe_eq : (pipeOrganPerm 3 : Fin 3 → Fin 3) = ![0, 2, 1] := by
  ext i; fin_cases i <;> decide

/-- Explicit function table of `pipeOrganPerm 4`: `![0, 2, 3, 1]`. -/
theorem pipeOrganPerm4_coe_eq : (pipeOrganPerm 4 : Fin 4 → Fin 4) = ![0, 2, 3, 1] := by
  ext i; fin_cases i <;> decide

/-- Explicit function table of `pipeOrganPerm 5`: `![0, 2, 4, 3, 1]`. -/
theorem pipeOrganPerm5_coe_eq : (pipeOrganPerm 5 : Fin 5 → Fin 5) = ![0, 2, 4, 3, 1] := by
  ext i; fin_cases i <;> decide

/-- Explicit function table of `pipeOrganPerm 6`: `![0, 2, 4, 5, 3, 1]`. -/
theorem pipeOrganPerm6_coe_eq : (pipeOrganPerm 6 : Fin 6 → Fin 6) = ![0, 2, 4, 5, 3, 1] := by
  ext i; fin_cases i <;> decide

private lemma pipeOrganPerm_le_iff (r : ℕ) (a i : Fin r) :
    a ≤ pipeOrganPerm r i ↔ (a.val + 1) / 2 ≤ i.val ∧ i.val ≤ r - 1 - a.val / 2 := by
  have ha := a.isLt
  have hi := i.isLt
  change a.val ≤ (pipeOrganPerm r i).val ↔ _
  rw [pipeOrganPerm_val_apply]
  split_ifs <;> omega

/-- Nonnegative step increments of `x : Fin r → ℝ` along `Fin r`: `x 0` at `a = 0` and
`x a - x (a - 1)` for `a > 0`. -/
def monoInc {r : ℕ} (x : Fin r → ℝ) (a : Fin r) : ℝ :=
  if a.val = 0 then x a else x a - x ⟨a.val - 1, by have := a.isLt; omega⟩

/-- Definitional expansion of `monoInc`. -/
theorem monoInc_def {r : ℕ} (x : Fin r → ℝ) (a : Fin r) :
    monoInc x a =
      if a.val = 0 then x a else x a - x ⟨a.val - 1, by have := a.isLt; omega⟩ := by rfl

/-- When `x` is monotone and nonnegative, every cone increment `monoInc x a` is nonnegative. -/
theorem monoInc_nonneg {r : ℕ} {x : Fin r → ℝ} (hx_mono : Monotone x)
    (hx0 : ∀ i : Fin r, 0 ≤ x i) (a : Fin r) : 0 ≤ monoInc x a := by
  rw [monoInc_def]
  split_ifs
  · exact hx0 a
  · exact sub_nonneg.mpr (hx_mono (Fin.mk_le_mk.mpr (Nat.sub_le a.val 1)))

private lemma eq_sum_monoInc_aux {r : ℕ} (x : Fin r → ℝ) :
    ∀ n (hn : n < r), x ⟨n, hn⟩ = ∑ a : Fin r, if a.val ≤ n then monoInc x a else 0 := by
  intro n
  induction n with
  | zero =>
    intro hn
    have hsplit : (∑ a : Fin r, if a.val ≤ 0 then monoInc x a else 0) =
        ∑ a ∈ ({⟨0, hn⟩} : Finset (Fin r)), monoInc x a := by
      rw [← Finset.sum_filter]
      congr 1
      ext a
      simp [Fin.ext_iff]
    rw [hsplit, Finset.sum_singleton, monoInc_def]
    simp
  | succ m ih =>
    intro hm
    have hm' : m < r := by omega
    have hstep : ∀ a : Fin r,
        (if a.val ≤ m + 1 then monoInc x a else 0) =
          (if a.val ≤ m then monoInc x a else 0) +
            (if a.val = m + 1 then monoInc x a else 0) := fun a ↦ by
      by_cases h1 : a.val ≤ m
      · have h3 : a.val ≤ m + 1 := Nat.le_succ_of_le h1
        have h2 : a.val ≠ m + 1 := by omega
        simp [h1, h2, h3]
      · by_cases h2 : a.val = m + 1
        · simp [h2]
        · have h3 : ¬ (a.val ≤ m + 1) := by omega
          simp [h1, h2, h3]
    have hlast : (∑ a : Fin r, if a.val = m + 1 then monoInc x a else 0) =
        monoInc x ⟨m + 1, hm⟩ := by
      have hsplit : (∑ a : Fin r, if a.val = m + 1 then monoInc x a else 0) =
          ∑ a ∈ ({⟨m + 1, hm⟩} : Finset (Fin r)), monoInc x a := by
        rw [← Finset.sum_filter]
        congr 1
        ext a
        simp [Fin.ext_iff]
      rw [hsplit, Finset.sum_singleton]
    simp_rw [hstep, Finset.sum_add_distrib, ← ih hm', hlast, monoInc_def]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    ring

/-- Telescoping decomposition of `x k` into upper-set indicator sums of `monoInc x`. -/
theorem eq_sum_monoInc {r : ℕ} (x : Fin r → ℝ) (k : Fin r) :
    x k = ∑ a : Fin r, if a ≤ k then monoInc x a else 0 := by
  simpa only [Fin.le_def] using eq_sum_monoInc_aux x k.val k.isLt

/-- Symmetrized cone-basis coupling coefficient for permutation `π : Equiv.Perm (Fin r)` at
thresholds `a, b : Fin r`. -/
def coneCoeff {r : ℕ} (π : Equiv.Perm (Fin r)) (a b : Fin r) : ℕ :=
  ∑ i : Fin (r - 1),
    ((if a ≤ π ⟨i.val, by omega⟩ ∧ b ≤ π ⟨i.val + 1, by omega⟩ then 1 else 0) +
     (if b ≤ π ⟨i.val, by omega⟩ ∧ a ≤ π ⟨i.val + 1, by omega⟩ then 1 else 0))

/-- Definitional expansion of `coneCoeff`. -/
theorem coneCoeff_def {r : ℕ} (π : Equiv.Perm (Fin r)) (a b : Fin r) :
    coneCoeff π a b =
      ∑ i : Fin (r - 1),
        ((if a ≤ π ⟨i.val, by omega⟩ ∧ b ≤ π ⟨i.val + 1, by omega⟩ then 1 else 0) +
         (if b ≤ π ⟨i.val, by omega⟩ ∧ a ≤ π ⟨i.val + 1, by omega⟩ then 1 else 0)) := by rfl

/-- Symmetrized path-edge incidence count between two vertex subsets `A, B : Finset (Fin r)` of
`SimpleGraph.pathGraph r`. -/
def subsetConeCoeff (r : ℕ) (A B : Finset (Fin r)) : ℕ :=
  ∑ i : Fin (r - 1),
    ((if (⟨i.val, by omega⟩ : Fin r) ∈ A ∧ (⟨i.val + 1, by omega⟩ : Fin r) ∈ B then 1 else 0) +
     (if (⟨i.val, by omega⟩ : Fin r) ∈ B ∧ (⟨i.val + 1, by omega⟩ : Fin r) ∈ A then 1 else 0))

/-- Definitional expansion of `subsetConeCoeff`. -/
theorem subsetConeCoeff_def (r : ℕ) (A B : Finset (Fin r)) :
    subsetConeCoeff r A B =
      ∑ i : Fin (r - 1),
        ((if (⟨i.val, by omega⟩ : Fin r) ∈ A ∧ (⟨i.val + 1, by omega⟩ : Fin r) ∈ B
            then 1 else 0) +
         (if (⟨i.val, by omega⟩ : Fin r) ∈ B ∧ (⟨i.val + 1, by omega⟩ : Fin r) ∈ A
            then 1 else 0)) := by rfl

/-- Symmetry of `coneCoeff` in its two threshold indices. -/
theorem coneCoeff_comm {r : ℕ} (π : Equiv.Perm (Fin r)) (a b : Fin r) :
    coneCoeff π a b = coneCoeff π b a := by
  rw [coneCoeff_def, coneCoeff_def]
  exact Finset.sum_congr rfl fun _ _ ↦ add_comm _ _

/-- Symmetry of `subsetConeCoeff` in its two vertex subsets. -/
theorem subsetConeCoeff_comm (r : ℕ) (A B : Finset (Fin r)) :
    subsetConeCoeff r A B = subsetConeCoeff r B A := by
  rw [subsetConeCoeff_def, subsetConeCoeff_def]
  exact Finset.sum_congr rfl fun _ _ ↦ add_comm _ _

/-- `coneCoeff π a b` equals `subsetConeCoeff` on the upper level sets `{i | a ≤ π i}` and
`{i | b ≤ π i}`. -/
theorem coneCoeff_eq_subsetConeCoeff {r : ℕ} (π : Equiv.Perm (Fin r)) (a b : Fin r) :
    coneCoeff π a b =
      subsetConeCoeff r (Finset.univ.filter fun i ↦ a ≤ π i)
        (Finset.univ.filter fun i ↦ b ≤ π i) := by
  simp [coneCoeff_def, subsetConeCoeff_def]

/-- Exact expansion of `2 * sigmaPathBilinear (x ∘ π)` in the nonnegative cone basis `monoInc x`
with integer weights `coneCoeff π a b`. -/
theorem two_mul_sigmaPathBilinear_eq_cone_sum {r : ℕ} (x : Fin r → ℝ)
    (π : Equiv.Perm (Fin r)) :
    2 * sigmaPathBilinear (x ∘ π) =
      ∑ a : Fin r, ∑ b : Fin r, monoInc x a * monoInc x b * (coneCoeff π a b : ℝ) := by
  rw [sigmaPathBilinear_def, Finset.mul_sum]
  have hterm : ∀ i : Fin (r - 1),
      2 * ((x ∘ π) ⟨i.val, by omega⟩ * (x ∘ π) ⟨i.val + 1, by omega⟩) =
        ∑ a : Fin r, ∑ b : Fin r, monoInc x a * monoInc x b *
          (((if a ≤ π ⟨i.val, by omega⟩ ∧ b ≤ π ⟨i.val + 1, by omega⟩ then (1 : ℝ) else 0) +
            (if b ≤ π ⟨i.val, by omega⟩ ∧ a ≤ π ⟨i.val + 1, by omega⟩ then (1 : ℝ) else 0))) := by
    intro i
    let u := π ⟨i.val, by omega⟩
    let v := π ⟨i.val + 1, by omega⟩
    have huv1 : x u * x v = ∑ a : Fin r, ∑ b : Fin r,
        monoInc x a * monoInc x b * (if a ≤ u ∧ b ≤ v then (1 : ℝ) else 0) := by
      rw [eq_sum_monoInc x u, eq_sum_monoInc x v, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases ha : a ≤ u <;> by_cases hb : b ≤ v <;> simp [ha, hb]
    have huv2 : x u * x v = ∑ a : Fin r, ∑ b : Fin r,
        monoInc x a * monoInc x b * (if b ≤ u ∧ a ≤ v then (1 : ℝ) else 0) := by
      rw [mul_comm (x u) (x v), eq_sum_monoInc x v, eq_sum_monoInc x u, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases ha : a ≤ v <;> by_cases hb : b ≤ u <;> simp [ha, hb]
    dsimp only [Function.comp_apply]
    change 2 * (x u * x v) = _
    rw [two_mul]
    conv_lhs => lhs; rw [huv1]
    conv_lhs => rhs; rw [huv2]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [coneCoeff_def, Nat.cast_sum, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Finset.mul_sum]

end ConeDecomposition

/-! ### 2. Path-Subgraph Edge Bounds and Universal Pipe-Organ Optimality -/

section PipeOrganMinimum

/-- Number of edges of `SimpleGraph.pathGraph r` with both endpoints in `S : Finset (Fin r)`. -/
def pathEdgeCount (r : ℕ) (S : Finset (Fin r)) : ℕ :=
  ∑ i : Fin (r - 1),
    if (⟨i.val, by omega⟩ : Fin r) ∈ S ∧ (⟨i.val + 1, by omega⟩ : Fin r) ∈ S then 1 else 0

/-- Definitional expansion of `pathEdgeCount`. -/
theorem pathEdgeCount_def (r : ℕ) (S : Finset (Fin r)) :
    pathEdgeCount r S =
      ∑ i : Fin (r - 1),
        if (⟨i.val, by omega⟩ : Fin r) ∈ S ∧ (⟨i.val + 1, by omega⟩ : Fin r) ∈ S
          then 1 else 0 := by rfl

/-- Number of neighbors of `u : Fin r` in `SimpleGraph.pathGraph r` belonging to `B`. -/
def pathDegIn (r : ℕ) (B : Finset (Fin r)) (u : Fin r) : ℕ :=
  #(B.filter fun v ↦ (SimpleGraph.pathGraph r).Adj u v)

/-- Definitional expansion of `pathDegIn`. -/
theorem pathDegIn_def (r : ℕ) (B : Finset (Fin r)) (u : Fin r) :
    pathDegIn r B u = #(B.filter fun v ↦ (SimpleGraph.pathGraph r).Adj u v) := by rfl

private lemma sum_succ_pair_eq_path {r : ℕ} (hr : 1 ≤ r) (A B : Finset (Fin r)) :
    (∑ u ∈ A, ∑ v ∈ B, if u.val + 1 = v.val then 1 else 0) =
      ∑ i : Fin (r - 1),
        if (⟨i.val, by omega⟩ : Fin r) ∈ A ∧ (⟨i.val + 1, by omega⟩ : Fin r) ∈ B
          then 1 else 0 := by
  rw [← Finset.sum_product']
  simp only [Finset.sum_boole, Nat.cast_id]
  refine Finset.card_bij
    (fun p hp ↦ (⟨p.1.val, by
      have h := (Finset.mem_filter.mp hp).2; have h2 := p.2.isLt; omega⟩ : Fin (r - 1)))
    (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun i hi ↦ ?_)
  · obtain ⟨hpAB, hsucc⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpA, hpB⟩ := Finset.mem_product.mp hpAB
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · convert hpA using 1
    · convert hpB using 1; exact Fin.ext hsucc
  · have h1 := (Finset.mem_filter.mp hp₁).2
    have h2 := (Finset.mem_filter.mp hp₂).2
    have hv := congrArg Fin.val heq; dsimp at hv
    exact Prod.ext (Fin.ext hv) (Fin.ext (by omega))
  · obtain ⟨hiA, hiB⟩ := (Finset.mem_filter.mp hi).2
    exact ⟨(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hiA, hiB⟩, rfl⟩, rfl⟩

/-- `subsetConeCoeff r A B` equals the sum over `u ∈ A` of the `pathGraph r`-degree `pathDegIn`
into `B`. -/
theorem subsetConeCoeff_eq_sum_pathDegIn {r : ℕ} (hr : 1 ≤ r) (A B : Finset (Fin r)) :
    subsetConeCoeff r A B = ∑ u ∈ A, pathDegIn r B u := by
  have hdeg : ∀ u : Fin r, pathDegIn r B u =
      (∑ v ∈ B, if u.val + 1 = v.val then 1 else 0) +
        (∑ v ∈ B, if v.val + 1 = u.val then 1 else 0) := fun u ↦ by
    rw [pathDegIn_def, Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hadj : (SimpleGraph.pathGraph r).Adj u v
    · have hadj' := SimpleGraph.pathGraph_adj.mp hadj
      simp only [hadj, ↓reduceIte]; rcases hadj' with h1 | h2 <;> split_ifs <;> omega
    · have hnot : ¬ (u.val + 1 = v.val ∨ v.val + 1 = u.val) := fun h ↦
        hadj (SimpleGraph.pathGraph_adj.mpr h)
      simp only [hadj, ↓reduceIte]; split_ifs <;> omega
  simp_rw [hdeg, Finset.sum_add_distrib, sum_succ_pair_eq_path hr A B]
  rw [Finset.sum_comm, sum_succ_pair_eq_path hr B A, subsetConeCoeff_def, Finset.sum_add_distrib]

/-- Diagonal identity: `subsetConeCoeff r S S = 2 * pathEdgeCount r S`. -/
theorem subsetConeCoeff_self (r : ℕ) (S : Finset (Fin r)) :
    subsetConeCoeff r S S = 2 * pathEdgeCount r S := by
  rw [subsetConeCoeff_def, pathEdgeCount_def, two_mul, ← Finset.sum_add_distrib]

private lemma pathEdgeCount_le_card_sub_one {r : ℕ} {S : Finset (Fin r)} (hS : S.Nonempty) :
    pathEdgeCount r S ≤ #S - 1 := by
  let m := S.min' hS
  let T := Finset.univ.filter fun i : Fin (r - 1) ↦
    (⟨i.val, by omega⟩ : Fin r) ∈ S ∧ (⟨i.val + 1, by omega⟩ : Fin r) ∈ S
  have hcard : pathEdgeCount r S = #T := by rw [pathEdgeCount_def, Finset.sum_boole, Nat.cast_id]
  have hinj : #T ≤ #(S.erase m) := by
    refine Finset.card_le_card_of_injOn (fun i ↦ ⟨i.val + 1, by omega⟩) (fun i hi ↦ ?_)
      (fun i _ j _ hij ↦ Fin.ext (by have hv := congrArg Fin.val hij; dsimp at hv; omega))
    obtain ⟨hi1, hi2⟩ := (Finset.mem_filter.mp hi).2
    refine Finset.mem_erase.mpr ⟨fun h ↦ ?_, hi2⟩
    have hm_le : m.val ≤ i.val := Fin.le_def.mp (S.min'_le _ hi1)
    have hv := congrArg Fin.val h; dsimp at hv; omega
  rw [hcard]
  exact hinj.trans_eq (Finset.card_erase_of_mem (S.min'_mem hS))

private lemma subsetConeCoeff_of_card_eq_add_one {r : ℕ} {A B : Finset (Fin r)}
    (hAB : A ⊆ B) (hcard : #B = #A + 1) :
    subsetConeCoeff r A B = pathEdgeCount r A + pathEdgeCount r B := by
  have hsdiff_card : #(B \ A) = 1 := by rw [Finset.card_sdiff_of_subset hAB, hcard]; omega
  obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hsdiff_card
  have hB_eq : B = insert w A := by
    rw [← Finset.singleton_union, ← hw_eq, Finset.sdiff_union_of_subset hAB]
  rw [subsetConeCoeff_def, pathEdgeCount_def, pathEdgeCount_def, ← Finset.sum_add_distrib, hB_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let u : Fin r := ⟨i.val, by omega⟩
  let v : Fin r := ⟨i.val + 1, by omega⟩
  have huv : u ≠ v := fun h ↦ by have hv := congrArg Fin.val h; dsimp [u, v] at hv; omega
  change (if u ∈ A ∧ v ∈ insert w A then 1 else 0) +
      (if u ∈ insert w A ∧ v ∈ A then 1 else 0) =
    (if u ∈ A ∧ v ∈ A then 1 else 0) +
      (if u ∈ insert w A ∧ v ∈ insert w A then 1 else 0)
  by_cases hu : u ∈ A <;> by_cases hv : v ∈ A <;> by_cases huw : u = w <;>
    by_cases hvw : v = w <;> simp_all

/-- Every vertex in `SimpleGraph.pathGraph r` has at most `2` neighbors in any `B`. -/
theorem pathDegIn_le_two (r : ℕ) (B : Finset (Fin r)) (u : Fin r) :
    pathDegIn r B u ≤ 2 := by
  have hle : pathDegIn r B u ≤ #(Finset.univ : Finset (Fin 2)) := by
    rw [pathDegIn_def]
    refine Finset.card_le_card_of_injOn
      (fun v ↦ if u.val + 1 = v.val then (0 : Fin 2) else 1)
      (fun _ _ ↦ Finset.mem_univ _) (fun v₁ hv₁ v₂ hv₂ heq ↦ ?_)
    have h1 := SimpleGraph.pathGraph_adj.mp (Finset.mem_filter.mp hv₁).2
    have h2 := SimpleGraph.pathGraph_adj.mp (Finset.mem_filter.mp hv₂).2
    dsimp only at heq
    split_ifs at heq with ha hb
    · exact Fin.ext (by omega)
    · exact False.elim (Fin.zero_ne_one heq)
    · exact False.elim (Fin.zero_ne_one heq.symm)
    · exact Fin.ext (by omega)
  simpa using hle

private lemma subsetConeCoeff_le_two_mul_card {r : ℕ} (hr : 1 ≤ r) (A B : Finset (Fin r)) :
    subsetConeCoeff r A B ≤ 2 * #A := by
  rw [subsetConeCoeff_eq_sum_pathDegIn hr A B]
  calc ∑ u ∈ A, pathDegIn r B u
      ≤ ∑ _u ∈ A, 2 := Finset.sum_le_sum fun u _ ↦ pathDegIn_le_two r B u
    _ = 2 * #A := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Cardinality of the upper level set `{i : Fin r | a ≤ π i}` under any permutation `π`. -/
theorem card_filter_le_perm {r : ℕ} (π : Equiv.Perm (Fin r)) (a : Fin r) :
    #(Finset.univ.filter fun i : Fin r ↦ a ≤ π i) = r - a.val := by
  refine (Finset.card_bij
    (fun i _ ↦ (⟨(π i).val - a.val, by have := (π i).isLt; omega⟩ : Fin (r - a.val)))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun i₁ hi₁ i₂ hi₂ h ↦ by
      have h1 := (Finset.mem_filter.mp hi₁).2
      have h2 := (Finset.mem_filter.mp hi₂).2
      have hv := congrArg Fin.val h; dsimp at hv
      exact π.injective (Fin.ext (by rw [Fin.le_def] at h1 h2; omega)))
    (fun j _ ↦ ⟨π.symm ⟨a.val + j.val, by have := j.isLt; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.le_def]⟩,
      Fin.ext (by simp)⟩)).trans (by simp)

private lemma pathEdgeCount_pipeOrgan_upper {r : ℕ} (a : Fin r) :
    pathEdgeCount r (Finset.univ.filter fun i : Fin r ↦ a ≤ pipeOrganPerm r i) =
      r - a.val - 1 := by
  let S := Finset.univ.filter fun i : Fin r ↦ a ≤ pipeOrganPerm r i
  have hS : ∀ i : Fin r, i ∈ S ↔ (a.val + 1) / 2 ≤ i.val ∧ i.val ≤ r - 1 - a.val / 2 :=
    fun i ↦ by simp [S, pipeOrganPerm_le_iff]
  have ha := a.isLt
  let L := (a.val + 1) / 2
  let R := r - 1 - a.val / 2
  have hLR : R - L = r - a.val - 1 := by omega
  have hcard : pathEdgeCount r S = #(Finset.univ.filter fun i : Fin (r - 1) ↦
      (⟨i.val, by omega⟩ : Fin r) ∈ S ∧ (⟨i.val + 1, by omega⟩ : Fin r) ∈ S) := by
    rw [pathEdgeCount_def, Finset.sum_boole, Nat.cast_id]
  rw [hcard, ← hLR]
  refine (Finset.card_bij
    (fun i hi ↦ (⟨i.val - L, by
      obtain ⟨hi1, hi2⟩ := (Finset.mem_filter.mp hi).2
      rw [hS] at hi1 hi2; dsimp at hi1 hi2; omega⟩ : Fin (R - L)))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun i₁ hi₁ i₂ hi₂ heq ↦ by
      have h1 := (hS ⟨i₁.val, by omega⟩).mp ((Finset.mem_filter.mp hi₁).2).1
      have h2 := (hS ⟨i₂.val, by omega⟩).mp ((Finset.mem_filter.mp hi₂).2).1
      have hv := congrArg Fin.val heq; dsimp at hv; exact Fin.ext (by dsimp at h1 h2; omega))
    (fun k _ ↦ ⟨⟨L + k.val, by have := k.isLt; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have := k.isLt; rw [hS, hS]; dsimp [L, R] at *; omega⟩,
      Fin.ext (by dsimp; omega)⟩)).trans (by simp)

private lemma coneCoeff_le_pipeOrganPerm_of_le {r : ℕ} (hr : 2 ≤ r)
    (π : Equiv.Perm (Fin r)) {a b : Fin r} (hba : b ≤ a) :
    coneCoeff π a b ≤ coneCoeff (pipeOrganPerm r) a b := by
  have ha := a.isLt
  have hb := b.isLt
  have hba' : b.val ≤ a.val := Fin.le_def.mp hba
  let A := Finset.univ.filter fun i : Fin r ↦ a ≤ π i
  let B := Finset.univ.filter fun i : Fin r ↦ b ≤ π i
  let A₀ := Finset.univ.filter fun i : Fin r ↦ a ≤ pipeOrganPerm r i
  let B₀ := Finset.univ.filter fun i : Fin r ↦ b ≤ pipeOrganPerm r i
  have hAB : A ⊆ B := fun i hi ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hba.trans (Finset.mem_filter.mp hi).2⟩
  have hAB₀ : A₀ ⊆ B₀ := fun i hi ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hba.trans (Finset.mem_filter.mp hi).2⟩
  have hA_card : #A = r - a.val := card_filter_le_perm π a
  have hB_card : #B = r - b.val := card_filter_le_perm π b
  have hA₀_card : #A₀ = r - a.val := card_filter_le_perm (pipeOrganPerm r) a
  have hB₀_card : #B₀ = r - b.val := card_filter_le_perm (pipeOrganPerm r) b
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
  rw [coneCoeff_eq_subsetConeCoeff π a b, coneCoeff_eq_subsetConeCoeff (pipeOrganPerm r) a b]
  change subsetConeCoeff r A B ≤ subsetConeCoeff r A₀ B₀
  rcases eq_or_lt_of_le hba' with h_eq | h_lt
  · have hab : a = b := Fin.ext h_eq.symm
    subst hab
    rw [subsetConeCoeff_self, subsetConeCoeff_self, pathEdgeCount_pipeOrgan_upper a]
    exact Nat.mul_le_mul_left 2 ((pathEdgeCount_le_card_sub_one hB_ne).trans_eq (by rw [hB_card]))
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt h_lt) with h_succ | h_gap
    · rw [subsetConeCoeff_of_card_eq_add_one hAB (by omega),
        subsetConeCoeff_of_card_eq_add_one hAB₀ (by omega),
        pathEdgeCount_pipeOrgan_upper a, pathEdgeCount_pipeOrgan_upper b]
      have h1 := (pathEdgeCount_le_card_sub_one hA_ne).trans_eq (by rw [hA_card])
      have h2 := (pathEdgeCount_le_card_sub_one hB_ne).trans_eq (by rw [hB_card])
      omega
    · have hle : subsetConeCoeff r A B ≤ 2 * (r - a.val) :=
        (subsetConeCoeff_le_two_mul_card (by omega) A B).trans_eq (by rw [hA_card])
      have hdeg_two : ∀ u ∈ A₀, pathDegIn r B₀ u = 2 := fun u hu ↦ by
        have hu' := (pipeOrganPerm_le_iff r a u).mp (Finset.mem_filter.mp hu).2
        let u1 : Fin r := ⟨u.val - 1, by omega⟩
        let u2 : Fin r := ⟨u.val + 1, by omega⟩
        have hu1_mem : u1 ∈ B₀.filter fun v ↦ (SimpleGraph.pathGraph r).Adj u v :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [pipeOrganPerm_le_iff]; dsimp [u1]; omega⟩,
            SimpleGraph.pathGraph_adj.mpr (Or.inr (by dsimp [u1]; omega))⟩
        have hu2_mem : u2 ∈ B₀.filter fun v ↦ (SimpleGraph.pathGraph r).Adj u v :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [pipeOrganPerm_le_iff]; dsimp [u2]; omega⟩,
            SimpleGraph.pathGraph_adj.mpr (Or.inl (by dsimp [u2]))⟩
        have hne : u1 ≠ u2 := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp [u1, u2] at hv; omega
        have hge2 : 2 ≤ pathDegIn r B₀ u := by
          rw [pathDegIn_def]
          exact (Finset.card_pair hne).symm.trans_le
            (Finset.card_le_card (Finset.insert_subset_iff.mpr
              ⟨hu1_mem, Finset.singleton_subset_iff.mpr hu2_mem⟩))
        exact le_antisymm (pathDegIn_le_two r B₀ u) hge2
      have heq₀ : subsetConeCoeff r A₀ B₀ = 2 * (r - a.val) := by
        rw [subsetConeCoeff_eq_sum_pathDegIn (by omega) A₀ B₀,
          Finset.sum_congr rfl hdeg_two, Finset.sum_const, hA₀_card, smul_eq_mul, mul_comm]
      exact heq₀ ▸ hle

private lemma coneCoeff_le_pipeOrganPerm {r : ℕ} (hr : 2 ≤ r)
    (π : Equiv.Perm (Fin r)) (a b : Fin r) :
    coneCoeff π a b ≤ coneCoeff (pipeOrganPerm r) a b := by
  rcases le_total b a with hba | hab
  · exact coneCoeff_le_pipeOrganPerm_of_le hr π hba
  · rw [coneCoeff_comm π a b, coneCoeff_comm (pipeOrganPerm r) a b]
    exact coneCoeff_le_pipeOrganPerm_of_le hr π hab

/-- For `2 ≤ r` and any monotone nonnegative `x : Fin r → ℝ`, `pipeOrganPerm r` maximizes
`sigmaPathBilinear (x ∘ π)` over all permutations `π : Equiv.Perm (Fin r)`. -/
theorem sigmaPathBilinear_le_pipeOrganPerm {r : ℕ} (hr : 2 ≤ r) {x : Fin r → ℝ}
    (hx_mono : Monotone x) (hx0 : ∀ i : Fin r, 0 ≤ x i) (π : Equiv.Perm (Fin r)) :
    sigmaPathBilinear (x ∘ π) ≤ sigmaPathBilinear (x ∘ pipeOrganPerm r) := by
  have h2 : 2 * sigmaPathBilinear (x ∘ π) ≤ 2 * sigmaPathBilinear (x ∘ pipeOrganPerm r) := by
    rw [two_mul_sigmaPathBilinear_eq_cone_sum x π,
      two_mul_sigmaPathBilinear_eq_cone_sum x (pipeOrganPerm r)]
    refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
    exact mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (coneCoeff_le_pipeOrganPerm hr π a b))
      (mul_nonneg (monoInc_nonneg hx_mono hx0 a) (monoInc_nonneg hx_mono hx0 b))
  linarith

/-- For all `2 ≤ r`, all non-decreasing spine-degree sequences `d : Fin r → ℕ` with
`2 ≤ d ⟨0, _⟩`, and all permutations `π : Equiv.Perm (Fin r)`, the pipe-organ arrangement
`d ∘ pipeOrganPerm r` minimizes `(caterpillarOfSpineDeg (d ∘ π)).sigmaIrregularity`. -/
theorem sigmaIrregularity_pipeOrganPerm_le {r : ℕ} (hr : 2 ≤ r) {d : Fin r → ℕ}
    (hmono : Monotone d) (hd0 : 2 ≤ d ⟨0, by omega⟩) (π : Equiv.Perm (Fin r)) :
    (caterpillarOfSpineDeg (d ∘ pipeOrganPerm r)).sigmaIrregularity ≤
      (caterpillarOfSpineDeg (d ∘ π)).sigmaIrregularity := by
  have hd : ∀ i : Fin r, 2 ≤ d i := fun i ↦ hd0.trans (hmono (Fin.mk_le_mk.mpr (Nat.zero_le _)))
  rw [sigmaIrregularity_caterpillarOfSpineDeg_perm_le_iff hr hd (pipeOrganPerm r) π]
  let x : Fin r → ℝ := fun i ↦ (d i : ℝ) - 1
  have hx_mono : Monotone x := fun i j hij ↦ by
    dsimp [x]; linarith [show (d i : ℝ) ≤ (d j : ℝ) from Nat.cast_le.mpr (hmono hij)]
  have hx0 : ∀ i : Fin r, 0 ≤ x i := fun i ↦ by
    have : (2 : ℝ) ≤ (d i : ℝ) := Nat.cast_le.mpr (hd i); dsimp [x]; linarith
  exact sigmaPathBilinear_le_pipeOrganPerm hr hx_mono hx0 π

end PipeOrganMinimum

end Papers.arxiv_2503_12909
