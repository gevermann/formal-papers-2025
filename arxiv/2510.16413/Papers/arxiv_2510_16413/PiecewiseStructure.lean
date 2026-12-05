/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenbin Li, Ken K. T. Hung, Shingyu Leung,
   "A multilayer level-set method for eikonal-based traveltime tomography", arXiv:2510.16413 (v1),
   https://arxiv.org/abs/2510.16413, DOI: https://doi.org/10.1016/j.jcp.2026.114941. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16413.MultilayerLevelSet
public import PaperLib.Analysis.Calculus.JumpCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Piecewise Multilayer Slowness Representation and Smoothed Heaviside Variations

This module formalizes Section 2.2 and Section 3.1–3.2 (Heaviside/Delta chain rules) of Li, Hung,
and Leung (`arXiv:2510.16413`) under standard Lean axioms:

* **Section 2.2 (`\eqref{eqn2.6}`–`\eqref{eqn2.9}`, `N = 2` special cases)**:
  phase partition `D_0 = Ω_0`, `D_n = Ω_n \ Ω_{n-1}` (`n = 1, …, N-1`), and
  `D_N = (⋃_{n=0}^{N-1} D_n)^c = {x | φ(x) ≥ i_{N-1}}`; piecewise slowness `S(x)`
  (`\eqref{eqn2.6}`); telescoping Heaviside representation
  `S(x) = ∑_{n=0}^{N-1} p_n(x) (1 - H(φ(x) - i_n)) + p_N(x) H(φ(x) - i_{N-1})` (`\eqref{eqn2.7}`)
  on canonical `heavisideStep`; mutually inverse linear transformations `(p_n) ↔ (S_n)`
  (`\eqref{eqn2.8}`–`\eqref{eqn2.9}`); equivalence of `\eqref{eqn2.6}` and `\eqref{eqn2.7}` for all
  `N ≥ 1` and strictly increasing levels `i_0 < ⋯ < i_{N-1}`; and the explicit `N = 2` formulas
  (lines 205 and 790–792).
* **Section 3.1–3.2 (`\eqref{eqn3.3}`–`\eqref{eqn3.5}`, `\eqref{eqn3.10}`–`\eqref{eqn3.14}`)**:
  smooth regularized Heaviside `H_τ(z) = (tanh(z / τ) + 1) / 2` (`\eqref{eqn3.13}`), numerical
  Dirac delta `δ_τ(z) = H_τ'(z) = 1 / (2 τ cosh²(z / τ))` (`\eqref{eqn3.14}`), range/positivity
  bounds `H_τ(z) ∈ (0, 1)` and `0 < δ_τ(z)`, regularized slowness `S_τ(φ, p)`, and exact
  derivatives with respect to `φ` and `p_n`.

## Source correspondence

* `lihunleu25.tex`:
  * `\eqref{eqn2.6}`–`\eqref{eqn2.9}` (lines 172–205): `phaseRegion`,
    `phaseRegion_zero_eq_sublevelSet`, `phaseRegion_eq_sdiff_sublevelSet`, `outerPhaseRegion`,
    `iUnion_phaseRegion_eq`, `outerPhaseRegion_eq`, `pairwise_disjoint_phaseRegion`,
    `piecewiseSlowness`, `piecewiseSlowness_eq_of_mem_phaseRegion`,
    `piecewiseSlowness_eq_of_mem_outerPhaseRegion`, `multilayerHeavisideSlowness`,
    `slownessFromParams`, `paramsFromSlowness`, `slownessFromParams_leftInverse`,
    `paramsFromSlowness_leftInverse`, `multilayerHeavisideSlowness_eq_piecewiseSlowness`,
    `multilayerHeavisideSlowness_two`, `paramsFromSlowness_two`.
  * `\eqref{eqn3.3}`–`\eqref{eqn3.5}`, `\eqref{eqn3.10}`–`\eqref{eqn3.14}` (lines 372–380,
    410–424): `smoothHeaviside`, `range_smoothHeaviside`, `smoothHeaviside_mem_Ioo`,
    `smoothDelta`, `smoothDelta_pos`, `hasDerivAt_smoothHeaviside`, `smoothMultilayerSlowness`,
    `hasDerivAt_smoothMultilayerSlowness_phi`,
    `hasDerivAt_smoothMultilayerSlowness_param_inner`,
    `hasDerivAt_smoothMultilayerSlowness_param_outer`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_16413

open Set

/-! ### Section 2.2: Phase partition and piecewise multilayer slowness -/

/-- Inner `n`-th phase region `D_n`: `{x | φ(x) < i_0}` when `n = 0`, and the half-open level
slab `{x | i_{n-1} ≤ φ(x) < i_n}` for `1 ≤ n ≤ N - 1`. -/
def phaseRegion {α : Type*} {N : ℕ} (φ : α → ℝ) (lvl : Fin N → ℝ) (n : Fin N) : Set α :=
  if h0 : n.1 = 0 then
    {x | φ x < lvl n}
  else
    {x | lvl ⟨n.1 - 1, Nat.sub_lt (Nat.pos_of_ne_zero h0) zero_lt_one |>.trans n.isLt⟩ ≤ φ x ∧
      φ x < lvl n}

/-- Unfolding equation for `phaseRegion`. -/
theorem phaseRegion_def {α : Type*} {N : ℕ} (φ : α → ℝ) (lvl : Fin N → ℝ) (n : Fin N) :
    phaseRegion φ lvl n =
      if h0 : n.1 = 0 then
        {x | φ x < lvl n}
      else
        {x | lvl ⟨n.1 - 1, (Nat.sub_lt (Nat.pos_of_ne_zero h0) zero_lt_one).trans n.isLt⟩ ≤ φ x ∧
          φ x < lvl n} := by rfl

/-- Pointwise membership characterization for `phaseRegion`. -/
@[simp]
theorem mem_phaseRegion_iff {α : Type*} {N : ℕ} {φ : α → ℝ} {lvl : Fin N → ℝ}
    {n : Fin N} {x : α} :
    x ∈ phaseRegion φ lvl n ↔
      if h0 : n.1 = 0 then
        φ x < lvl n
      else
        lvl ⟨n.1 - 1, (Nat.sub_lt (Nat.pos_of_ne_zero h0) zero_lt_one).trans n.isLt⟩ ≤ φ x ∧
          φ x < lvl n := by
  rw [phaseRegion_def]
  split_ifs <;> rfl

/-- The innermost phase `D_0` coincides with `sublevelSet φ lvl 0`. -/
theorem phaseRegion_zero_eq_sublevelSet {α : Type*} {N : ℕ} (hN : 0 < N)
    (φ : α → ℝ) (lvl : Fin N → ℝ) :
    phaseRegion φ lvl ⟨0, hN⟩ = sublevelSet φ lvl ⟨0, hN⟩ := by
  ext x
  simp

/-- For `n.1 ≠ 0`, `phaseRegion φ lvl n` equals the set difference `Ω_n \ Ω_{n-1}` of consecutive
sublevel sets. -/
theorem phaseRegion_eq_sdiff_sublevelSet {α : Type*} {N : ℕ}
    (φ : α → ℝ) (lvl : Fin N → ℝ) {n : Fin N} (hn : n.1 ≠ 0) :
    phaseRegion φ lvl n =
      sublevelSet φ lvl n \
        sublevelSet φ lvl
          ⟨n.1 - 1, (Nat.sub_lt (Nat.pos_of_ne_zero hn) zero_lt_one).trans n.isLt⟩ := by
  ext x
  simp only [mem_phaseRegion_iff, hn, ↓reduceDIte, mem_sdiff, mem_sublevelSet_iff, not_lt]
  exact and_comm

/-- Outer complement phase `(⋃_{n=0}^{N-1} D_n)ᶜ` outside all `N` inner phases. -/
def outerPhaseRegion {α : Type*} {N : ℕ} (φ : α → ℝ) (lvl : Fin N → ℝ) : Set α :=
  (⋃ n : Fin N, phaseRegion φ lvl n)ᶜ

/-- Unfolding equation for `outerPhaseRegion`. -/
theorem outerPhaseRegion_def {α : Type*} {N : ℕ} (φ : α → ℝ) (lvl : Fin N → ℝ) :
    outerPhaseRegion φ lvl = (⋃ n : Fin N, phaseRegion φ lvl n)ᶜ := by rfl

/-- Pointwise membership characterization for `outerPhaseRegion`. -/
theorem mem_outerPhaseRegion_iff {α : Type*} {N : ℕ} {φ : α → ℝ} {lvl : Fin N → ℝ} {x : α} :
    x ∈ outerPhaseRegion φ lvl ↔ ∀ n : Fin N, x ∉ phaseRegion φ lvl n := by
  rw [outerPhaseRegion_def, mem_compl_iff, mem_iUnion]
  push Not
  rfl

/-- For `N ≥ 1` and strictly increasing `lvl`, the union of the `N` inner phase regions equals the
outermost sublevel set `{x | φ(x) < i_{N-1}}`. -/
theorem iUnion_phaseRegion_eq {α : Type*} {N : ℕ} (hN : 0 < N)
    {lvl : Fin N → ℝ} (hlvl : StrictMonoLevels lvl) (φ : α → ℝ) :
    (⋃ n : Fin N, phaseRegion φ lvl n) = {x | φ x < lvl ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩} := by
  ext x
  simp only [mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨n, hn⟩
    have hle : n ≤ ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ := Nat.le_pred_of_lt n.isLt
    rw [mem_phaseRegion_iff] at hn
    split_ifs at hn with h0
    · exact lt_of_lt_of_le hn (hlvl.monotone hle)
    · exact lt_of_lt_of_le hn.2 (hlvl.monotone hle)
  · intro hlt
    have hex : ∃ k : ℕ, ∃ hk : k < N, φ x < lvl ⟨k, hk⟩ :=
      ⟨N - 1, Nat.sub_lt hN zero_lt_one, hlt⟩
    classical
    let k₀ := Nat.find hex
    have hk₀_spec := Nat.find_spec hex
    obtain ⟨hk₀_lt, hk₀_val⟩ := hk₀_spec
    refine ⟨⟨k₀, hk₀_lt⟩, ?_⟩
    rw [mem_phaseRegion_iff]
    split_ifs with h0
    · exact hk₀_val
    · refine ⟨?_, hk₀_val⟩
      by_contra hnot
      push Not at hnot
      have hsub_lt : k₀ - 1 < k₀ := Nat.sub_lt (Nat.pos_of_ne_zero h0) zero_lt_one
      exact Nat.find_min hex hsub_lt ⟨Nat.lt_of_lt_of_le hsub_lt hk₀_lt.le, hnot⟩

/-- For `N ≥ 1` and strictly increasing `lvl`, `outerPhaseRegion φ lvl` equals the superlevel set
`{x | i_{N-1} ≤ φ(x)}`. -/
theorem outerPhaseRegion_eq {α : Type*} {N : ℕ} (hN : 0 < N)
    {lvl : Fin N → ℝ} (hlvl : StrictMonoLevels lvl) (φ : α → ℝ) :
    outerPhaseRegion φ lvl = {x | lvl ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ ≤ φ x} := by
  rw [outerPhaseRegion_def, iUnion_phaseRegion_eq hN hlvl φ]
  ext x
  simp

/-- Pairwise disjointness of the `N` inner phase regions `phaseRegion φ lvl n`. -/
theorem pairwise_disjoint_phaseRegion {α : Type*} {N : ℕ}
    {lvl : Fin N → ℝ} (hlvl : StrictMonoLevels lvl) (φ : α → ℝ) :
    Pairwise (Function.onFun Disjoint (phaseRegion φ lvl)) := by
  have hlt_aux : ∀ {a b : Fin N}, a < b →
      ∀ x, x ∈ phaseRegion φ lvl a → x ∈ phaseRegion φ lvl b → False := by
    intro a b hab x hxa hxb
    have hb0 : b.1 ≠ 0 := by
      change a.1 < b.1 at hab
      omega
    rw [mem_phaseRegion_iff] at hxa hxb
    simp only [hb0, ↓reduceDIte] at hxb
    have ha_lt : φ x < lvl a := by
      split_ifs at hxa with ha0
      · exact hxa
      · exact hxa.2
    have hle_ab : a ≤
        ⟨b.1 - 1, (Nat.sub_lt (Nat.pos_of_ne_zero hb0) zero_lt_one).trans b.isLt⟩ := by
      change a.1 ≤ b.1 - 1
      change a.1 < b.1 at hab
      omega
    linarith [hlvl.monotone hle_ab]
  intro a b hab
  rw [Function.onFun, Set.disjoint_left]
  intro x hxa hxb
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact hlt_aux hlt x hxa hxb
  · exact hlt_aux hgt x hxb hxa

/-- Piecewise slowness function selecting `S_n(x)` on the first level slab `{φ(x) < i_n}` when
`φ(x) < i_{N-1}` and `S_N(x)` otherwise. -/
def piecewiseSlowness {α : Type*} {N : ℕ} (hN : 0 < N) (φ : α → ℝ) (lvl : Fin N → ℝ)
    (S_phase : Fin (N + 1) → α → ℝ) (x : α) : ℝ := by
  classical
  exact
    if hlt : φ x < lvl ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ then
      let hex : ∃ k : ℕ, ∃ hk : k < N, φ x < lvl ⟨k, hk⟩ :=
        ⟨N - 1, Nat.sub_lt hN zero_lt_one, hlt⟩
      let k₀ := Nat.find hex
      S_phase ⟨k₀, Nat.lt_succ_of_lt (Nat.find_spec hex).1⟩ x
    else
      S_phase ⟨N, Nat.lt_succ_self N⟩ x

/-- Unapplied unfolding equation for `piecewiseSlowness`. -/
theorem piecewiseSlowness_def {α : Type*} {N : ℕ} (hN : 0 < N) (φ : α → ℝ) (lvl : Fin N → ℝ)
    (S_phase : Fin (N + 1) → α → ℝ) :
    piecewiseSlowness hN φ lvl S_phase = fun x ↦ by
      classical
      exact
        if hlt : φ x < lvl ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ then
          let hex : ∃ k : ℕ, ∃ hk : k < N, φ x < lvl ⟨k, hk⟩ :=
            ⟨N - 1, Nat.sub_lt hN zero_lt_one, hlt⟩
          S_phase ⟨Nat.find hex, Nat.lt_succ_of_lt (Nat.find_spec hex).1⟩ x
        else
          S_phase ⟨N, Nat.lt_succ_self N⟩ x := by rfl

/-- Pointwise evaluation equation for `piecewiseSlowness`. -/
@[simp]
theorem piecewiseSlowness_apply {α : Type*} {N : ℕ} (hN : 0 < N) (φ : α → ℝ) (lvl : Fin N → ℝ)
    (S_phase : Fin (N + 1) → α → ℝ) (x : α) :
    piecewiseSlowness hN φ lvl S_phase x = by
      classical
      exact
        if hlt : φ x < lvl ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ then
          let hex : ∃ k : ℕ, ∃ hk : k < N, φ x < lvl ⟨k, hk⟩ :=
            ⟨N - 1, Nat.sub_lt hN zero_lt_one, hlt⟩
          S_phase ⟨Nat.find hex, Nat.lt_succ_of_lt (Nat.find_spec hex).1⟩ x
        else
          S_phase ⟨N, Nat.lt_succ_self N⟩ x := by rfl

/-- On each inner phase region `phaseRegion φ lvl n`, `piecewiseSlowness` returns `S_phase n`. -/
theorem piecewiseSlowness_eq_of_mem_phaseRegion {α : Type*} {N : ℕ} (hN : 0 < N)
    {lvl : Fin N → ℝ} (hlvl : StrictMonoLevels lvl) (φ : α → ℝ)
    (S_phase : Fin (N + 1) → α → ℝ) {n : Fin N} {x : α}
    (hx : x ∈ phaseRegion φ lvl n) :
    piecewiseSlowness hN φ lvl S_phase x = S_phase ⟨n.1, Nat.lt_succ_of_lt n.isLt⟩ x := by
  classical
  have hx_union : x ∈ ⋃ m : Fin N, phaseRegion φ lvl m := mem_iUnion.mpr ⟨n, hx⟩
  rw [iUnion_phaseRegion_eq hN hlvl φ, mem_ofPred_eq] at hx_union
  rw [piecewiseSlowness_apply, dite_eq_left_of_eq_true (eq_true hx_union)]
  set hex : ∃ k : ℕ, ∃ hk : k < N, φ x < lvl ⟨k, hk⟩ :=
    ⟨N - 1, Nat.sub_lt hN zero_lt_one, hx_union⟩
  let k₀ := Nat.find hex
  have hk₀_lt : k₀ < N := (Nat.find_spec hex).1
  have hk₀_val : φ x < lvl ⟨k₀, hk₀_lt⟩ := (Nat.find_spec hex).2
  have hk₀_mem : x ∈ phaseRegion φ lvl ⟨k₀, hk₀_lt⟩ := by
    rw [mem_phaseRegion_iff]
    split_ifs with h0
    · exact hk₀_val
    · refine ⟨?_, hk₀_val⟩
      by_contra hnot
      push Not at hnot
      have hsub_lt : k₀ - 1 < k₀ := Nat.sub_lt (Nat.pos_of_ne_zero h0) zero_lt_one
      exact Nat.find_min hex hsub_lt ⟨Nat.lt_of_lt_of_le hsub_lt hk₀_lt.le, hnot⟩
  have heq_fin : (⟨k₀, hk₀_lt⟩ : Fin N) = n := by
    by_contra hne
    exact Set.disjoint_left.mp (pairwise_disjoint_phaseRegion hlvl φ hne) hk₀_mem hx
  have heq_val : k₀ = n.1 := congrArg Fin.val heq_fin
  have hfin_eq : (⟨k₀, Nat.lt_succ_of_lt hk₀_lt⟩ : Fin (N + 1)) =
      ⟨n.1, Nat.lt_succ_of_lt n.isLt⟩ := by
    ext
    exact heq_val
  dsimp only
  rw [show (⟨Nat.find hex, Nat.lt_succ_of_lt (Nat.find_spec hex).1⟩ : Fin (N + 1)) =
      ⟨n.1, Nat.lt_succ_of_lt n.isLt⟩ from hfin_eq]

/-- On `outerPhaseRegion φ lvl`, `piecewiseSlowness` evaluates to `S_phase N`. -/
theorem piecewiseSlowness_eq_of_mem_outerPhaseRegion {α : Type*} {N : ℕ} (hN : 0 < N)
    {lvl : Fin N → ℝ} (hlvl : StrictMonoLevels lvl) (φ : α → ℝ)
    (S_phase : Fin (N + 1) → α → ℝ) {x : α} (hx : x ∈ outerPhaseRegion φ lvl) :
    piecewiseSlowness hN φ lvl S_phase x = S_phase ⟨N, Nat.lt_succ_self N⟩ x := by
  classical
  rw [outerPhaseRegion_eq hN hlvl φ, mem_ofPred_eq] at hx
  have hnot : ¬ φ x < lvl ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ := not_lt.mpr hx
  rw [piecewiseSlowness_apply, dite_eq_right_of_eq_false (eq_false hnot)]

/-- Multilayer level-set Heaviside representation of slowness
`∑_{n=0}^{N-1} p_n(x) (1 - H(φ(x) - i_n)) + p_N(x) H(φ(x) - i_{N-1})` using `heavisideStep`. -/
def multilayerHeavisideSlowness {α : Type*} {N : ℕ} (hN : 0 < N) (φ : α → ℝ) (lvl : Fin N → ℝ)
    (p : Fin (N + 1) → α → ℝ) (x : α) : ℝ :=
  (∑ n : Fin N, p ⟨n.1, Nat.lt_succ_of_lt n.isLt⟩ x * (1 - heavisideStep (φ x - lvl n))) +
    p ⟨N, Nat.lt_succ_self N⟩ x * heavisideStep (φ x - lvl ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩)

/-- Unapplied unfolding equation for `multilayerHeavisideSlowness`. -/
theorem multilayerHeavisideSlowness_def {α : Type*} {N : ℕ} (hN : 0 < N) (φ : α → ℝ)
    (lvl : Fin N → ℝ) (p : Fin (N + 1) → α → ℝ) :
    multilayerHeavisideSlowness hN φ lvl p = fun x ↦
      (∑ n : Fin N, p ⟨n.1, Nat.lt_succ_of_lt n.isLt⟩ x * (1 - heavisideStep (φ x - lvl n))) +
        p ⟨N, Nat.lt_succ_self N⟩ x *
          heavisideStep (φ x - lvl ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) := by rfl

/-- Pointwise evaluation equation for `multilayerHeavisideSlowness`. -/
@[simp]
theorem multilayerHeavisideSlowness_apply {α : Type*} {N : ℕ} (hN : 0 < N) (φ : α → ℝ)
    (lvl : Fin N → ℝ) (p : Fin (N + 1) → α → ℝ) (x : α) :
    multilayerHeavisideSlowness hN φ lvl p x =
      (∑ n : Fin N, p ⟨n.1, Nat.lt_succ_of_lt n.isLt⟩ x * (1 - heavisideStep (φ x - lvl n))) +
        p ⟨N, Nat.lt_succ_self N⟩ x *
          heavisideStep (φ x - lvl ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) := by rfl

/-- Forward linear map `(p_0, …, p_N) ↦ (S_0, …, S_N)` given by `S_n = ∑_{k=n}^{N-1} p_k` for
`0 ≤ n ≤ N - 1` and `S_N = p_N`. -/
def slownessFromParams {N : ℕ} (p : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  fun n ↦
    if _hn : n.1 < N then
      ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ n.1 ≤ k.1),
        p ⟨k.1, Nat.lt_succ_of_lt k.isLt⟩
    else
      p ⟨N, Nat.lt_succ_self N⟩

/-- Unapplied unfolding equation for `slownessFromParams`. -/
theorem slownessFromParams_def {N : ℕ} (p : Fin (N + 1) → ℝ) :
    slownessFromParams p = fun n ↦
      if _hn : n.1 < N then
        ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ n.1 ≤ k.1),
          p ⟨k.1, Nat.lt_succ_of_lt k.isLt⟩
      else
        p ⟨N, Nat.lt_succ_self N⟩ := by rfl

/-- Pointwise evaluation equation for `slownessFromParams`. -/
@[simp]
theorem slownessFromParams_apply {N : ℕ} (p : Fin (N + 1) → ℝ) (n : Fin (N + 1)) :
    slownessFromParams p n =
      if _hn : n.1 < N then
        ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ n.1 ≤ k.1),
          p ⟨k.1, Nat.lt_succ_of_lt k.isLt⟩
      else
        p ⟨N, Nat.lt_succ_self N⟩ := by rfl

/-- Inverse linear map `(S_0, …, S_N) ↦ (p_0, …, p_N)` given by `p_n = S_n - S_{n+1}` for
`0 ≤ n ≤ N - 2`, `p_{N-1} = S_{N-1}`, and `p_N = S_N`. -/
def paramsFromSlowness {N : ℕ} (S_val : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  fun n ↦
    if hn1 : n.1 + 1 < N then
      S_val ⟨n.1, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hn1)⟩ -
        S_val ⟨n.1 + 1, Nat.lt_succ_of_lt hn1⟩
    else
      S_val n

/-- Unapplied unfolding equation for `paramsFromSlowness`. -/
theorem paramsFromSlowness_def {N : ℕ} (S_val : Fin (N + 1) → ℝ) :
    paramsFromSlowness S_val = fun n ↦
      if hn1 : n.1 + 1 < N then
        S_val ⟨n.1, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hn1)⟩ -
          S_val ⟨n.1 + 1, Nat.lt_succ_of_lt hn1⟩
      else
        S_val n := by rfl

/-- Pointwise evaluation equation for `paramsFromSlowness`. -/
@[simp]
theorem paramsFromSlowness_apply {N : ℕ} (S_val : Fin (N + 1) → ℝ) (n : Fin (N + 1)) :
    paramsFromSlowness S_val n =
      if hn1 : n.1 + 1 < N then
        S_val ⟨n.1, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hn1)⟩ -
          S_val ⟨n.1 + 1, Nat.lt_succ_of_lt hn1⟩
      else
        S_val n := by rfl

/-- Left-inverse identity `paramsFromSlowness (slownessFromParams p) = p`. -/
theorem slownessFromParams_leftInverse {N : ℕ} (p : Fin (N + 1) → ℝ) :
    paramsFromSlowness (slownessFromParams p) = p := by
  ext ⟨i, hi⟩
  simp only [paramsFromSlowness_apply, slownessFromParams_apply]
  by_cases hn1 : i + 1 < N
  · have hiN : i < N := Nat.lt_of_succ_lt hn1
    simp only [hn1, hiN, ↓reduceDIte]
    have hsplit : Finset.univ.filter (fun k : Fin N ↦ i ≤ k.1) =
        insert ⟨i, hiN⟩ (Finset.univ.filter (fun k : Fin N ↦ i + 1 ≤ k.1)) := by
      ext ⟨k, hk⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.mk.injEq]
      omega
    have hnotmem : (⟨i, hiN⟩ : Fin N) ∉ Finset.univ.filter (fun k : Fin N ↦ i + 1 ≤ k.1) := by
      simp
    rw [hsplit, Finset.sum_insert hnotmem]
    ring
  · simp only [hn1, ↓reduceDIte]
    by_cases hiN : i < N
    · simp only [hiN, ↓reduceDIte]
      have hsingle : Finset.univ.filter (fun k : Fin N ↦ i ≤ k.1) = {⟨i, hiN⟩} := by
        ext ⟨k, hk⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.mk.injEq]
        omega
      rw [hsingle, Finset.sum_singleton]
    · simp only [hiN, ↓reduceDIte]
      have hi_eq : i = N := by omega
      subst hi_eq
      rfl

/-- Right-inverse identity `slownessFromParams (paramsFromSlowness S_val) = S_val`. -/
theorem paramsFromSlowness_leftInverse {N : ℕ} (S_val : Fin (N + 1) → ℝ) :
    slownessFromParams (paramsFromSlowness S_val) = S_val := by
  ext ⟨i, hi⟩
  simp only [slownessFromParams_apply, paramsFromSlowness_apply]
  by_cases hiN : i < N
  · simp only [hiN, ↓reduceDIte]
    have hrec : ∀ d : ℕ, i + d < N →
        (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ i ≤ k.1 ∧ k.1 ≤ i + d),
          (if hn1 : k.1 + 1 < N then
            S_val ⟨k.1, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hn1)⟩ -
              S_val ⟨k.1 + 1, Nat.lt_succ_of_lt hn1⟩
          else S_val ⟨k.1, Nat.lt_succ_of_lt k.isLt⟩)) =
        S_val ⟨i, Nat.lt_succ_of_lt hiN⟩ -
          (if hd1 : i + d + 1 < N then
            S_val ⟨i + d + 1, Nat.lt_succ_of_lt hd1⟩
          else 0) := by
      intro d
      induction d with
      | zero =>
          intro _
          have hsingle : Finset.univ.filter (fun k : Fin N ↦ i ≤ k.1 ∧ k.1 ≤ i + 0) =
              {⟨i, hiN⟩} := by
            ext ⟨k, hk⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.mk.injEq]
            omega
          rw [hsingle, Finset.sum_singleton]
          simp only [add_zero]
          split_ifs with h1
          · rfl
          · simp
      | succ d ih =>
          intro hsd
          have hid : i + d < N := by omega
          have hsplit : Finset.univ.filter (fun k : Fin N ↦ i ≤ k.1 ∧ k.1 ≤ i + (d + 1)) =
              insert ⟨i + (d + 1), hsd⟩
                (Finset.univ.filter (fun k : Fin N ↦ i ≤ k.1 ∧ k.1 ≤ i + d)) := by
            ext ⟨k, hk⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.mk.injEq]
            omega
          have hnotmem : (⟨i + (d + 1), hsd⟩ : Fin N) ∉
              Finset.univ.filter (fun k : Fin N ↦ i ≤ k.1 ∧ k.1 ≤ i + d) := by
            simp
          rw [hsplit, Finset.sum_insert hnotmem, ih hid]
          have hpos1 : i + d + 1 < N := by omega
          rw [dite_eq_left_of_eq_true (eq_true hpos1)]
          have hidx : (⟨i + (d + 1), Nat.lt_succ_of_lt hsd⟩ : Fin (N + 1)) =
              ⟨i + d + 1, Nat.lt_succ_of_lt hpos1⟩ := by
            ext; dsimp; omega
          by_cases hpos2 : i + (d + 1) + 1 < N
          · simp only [hpos2, ↓reduceDIte, hidx]
            ring
          · simp only [hpos2, ↓reduceDIte, hidx]
            ring
    have hfull : Finset.univ.filter (fun k : Fin N ↦ i ≤ k.1) =
        Finset.univ.filter (fun k : Fin N ↦ i ≤ k.1 ∧ k.1 ≤ i + (N - 1 - i)) := by
      ext ⟨k, hk⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [hfull, hrec (N - 1 - i) (by omega)]
    have hnot_lt : ¬(i + (N - 1 - i) + 1 < N) := by omega
    simp only [hnot_lt, ↓reduceDIte, sub_zero]
  · simp only [hiN, ↓reduceDIte]
    have hi_eq : i = N := by omega
    subst hi_eq
    have hnot : ¬(i + 1 < i) := by omega
    simp only [hnot, ↓reduceDIte]

/-- Pointwise equality between the Heaviside expansion `multilayerHeavisideSlowness` and the
partition-defined `piecewiseSlowness` under `slownessFromParams`. -/
theorem multilayerHeavisideSlowness_eq_piecewiseSlowness {α : Type*} {N : ℕ} (hN : 0 < N)
    {lvl : Fin N → ℝ} (hlvl : StrictMonoLevels lvl) (φ : α → ℝ)
    (p : Fin (N + 1) → α → ℝ) (x : α) :
    multilayerHeavisideSlowness hN φ lvl p x =
      piecewiseSlowness hN φ lvl (fun m y ↦ slownessFromParams (fun k ↦ p k y) m) x := by
  classical
  rw [multilayerHeavisideSlowness_apply, piecewiseSlowness_apply]
  by_cases hlt : φ x < lvl ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  · rw [dite_eq_left_of_eq_true (eq_true hlt)]
    set hex : ∃ k : ℕ, ∃ hk : k < N, φ x < lvl ⟨k, hk⟩ :=
      ⟨N - 1, Nat.sub_lt hN zero_lt_one, hlt⟩
    let k₀ := Nat.find hex
    have hk₀_lt : k₀ < N := (Nat.find_spec hex).1
    have hk₀_val : φ x < lvl ⟨k₀, hk₀_lt⟩ := (Nat.find_spec hex).2
    have hlast_ge : 0 ≤ lvl ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ - lvl ⟨k₀, hk₀_lt⟩ :=
      sub_nonneg.2 (hlvl.monotone (Nat.le_pred_of_lt hk₀_lt))
    have houter_zero :
        heavisideStep (φ x - lvl ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) = 0 :=
      heavisideStep_of_neg (by linarith)
    rw [houter_zero, mul_zero, add_zero, slownessFromParams_apply]
    have hk₀_find : Nat.find hex < N := hk₀_lt
    rw [dite_eq_left_of_eq_true (eq_true hk₀_find)]
    have hcongr : ∀ n ∈ (Finset.univ : Finset (Fin N)),
        p ⟨n.1, Nat.lt_succ_of_lt n.isLt⟩ x * (1 - heavisideStep (φ x - lvl n)) =
        if k₀ ≤ n.1 then p ⟨n.1, Nat.lt_succ_of_lt n.isLt⟩ x else 0 := by
      intro n _
      split_ifs with hkn
      · have hle : lvl ⟨k₀, hk₀_lt⟩ ≤ lvl n := hlvl.monotone hkn
        have hneg : φ x - lvl n < 0 := by linarith
        rw [heavisideStep_of_neg hneg, sub_zero, mul_one]
      · have hlt_nk : n.1 < k₀ := Nat.lt_of_not_ge hkn
        have hge : lvl n ≤ φ x := by
          by_contra hlt_n
          push Not at hlt_n
          exact Nat.find_min hex hlt_nk ⟨n.isLt, hlt_n⟩
        rw [heavisideStep_of_nonneg (sub_nonneg.2 hge), sub_self, mul_zero]
    rw [Finset.sum_congr rfl hcongr, ← Finset.sum_filter]
  · rw [dite_eq_right_of_eq_false (eq_false hlt)]
    have hge : lvl ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ ≤ φ x := not_lt.1 hlt
    have houter_one :
        heavisideStep (φ x - lvl ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) = 1 :=
      heavisideStep_of_nonneg (sub_nonneg.2 hge)
    have hinner_zero :
        (∑ n : Fin N, p ⟨n.1, Nat.lt_succ_of_lt n.isLt⟩ x *
          (1 - heavisideStep (φ x - lvl n))) = 0 := by
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      have hle : lvl n ≤ lvl ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ :=
        hlvl.monotone (Nat.le_pred_of_lt n.isLt)
      rw [heavisideStep_of_nonneg (by linarith), sub_self, mul_zero]
    rw [hinner_zero, zero_add, houter_one, mul_one, slownessFromParams_apply]
    simp only [lt_irrefl N, ↓reduceDIte]

/-- Explicit three-phase (`N = 2` interfaces) Heaviside slowness formula
`p_0(x) (1 - H(φ(x) - i_0)) + p_1(x) (1 - H(φ(x) - i_1)) + p_2(x) H(φ(x) - i_1)`. -/
theorem multilayerHeavisideSlowness_two {α : Type*} (φ : α → ℝ) (lvl : Fin 2 → ℝ)
    (p : Fin 3 → α → ℝ) (x : α) :
    multilayerHeavisideSlowness (by omega) φ lvl p x =
      p 0 x * (1 - heavisideStep (φ x - lvl 0)) +
      p 1 x * (1 - heavisideStep (φ x - lvl 1)) +
      p 2 x * heavisideStep (φ x - lvl 1) := by
  rw [multilayerHeavisideSlowness_apply, Fin.sum_univ_two]
  have h0 : (⟨(0 : Fin 2).1, Nat.lt_succ_of_lt (0 : Fin 2).isLt⟩ : Fin 3) = 0 := rfl
  have h1 : (⟨(1 : Fin 2).1, Nat.lt_succ_of_lt (1 : Fin 2).isLt⟩ : Fin 3) = 1 := rfl
  have h2 : (⟨2, Nat.lt_succ_self 2⟩ : Fin 3) = 2 := rfl
  have hl1 : (⟨2 - 1, Nat.sub_lt (by omega : 0 < 2) zero_lt_one⟩ : Fin 2) = 1 := rfl
  rw [h0, h1, h2, hl1]

/-- Explicit three-phase (`N = 2` interfaces) parameter formulas `p_0 = S_0 - S_1`, `p_1 = S_1`,
and `p_2 = S_2`. -/
theorem paramsFromSlowness_two (S_val : Fin 3 → ℝ) :
    paramsFromSlowness S_val 0 = S_val 0 - S_val 1 ∧
    paramsFromSlowness S_val 1 = S_val 1 ∧
    paramsFromSlowness S_val 2 = S_val 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp

/-! ### Section 3.1–3.2: Smoothed Heaviside, numerical Delta, and chain rules -/

/-- Smooth regularized Heaviside function `H_τ(z) = (tanh(z / τ) + 1) / 2`. -/
def smoothHeaviside (τ z : ℝ) : ℝ :=
  (Real.tanh (z / τ) + 1) / 2

/-- Unapplied unfolding equation for `smoothHeaviside`. -/
theorem smoothHeaviside_def (τ : ℝ) :
    smoothHeaviside τ = fun z ↦ (Real.tanh (z / τ) + 1) / 2 := by rfl

/-- Pointwise evaluation equation for `smoothHeaviside`. -/
theorem smoothHeaviside_apply (τ z : ℝ) :
    smoothHeaviside τ z = (Real.tanh (z / τ) + 1) / 2 := by rfl

/-- At `z = 0`, `smoothHeaviside τ 0` equals `1 / 2`. -/
@[simp]
theorem smoothHeaviside_zero (τ : ℝ) :
    smoothHeaviside τ 0 = 1 / 2 := by
  rw [smoothHeaviside_apply, zero_div, Real.tanh_zero, zero_add]

/-- For any nonzero smoothing width `τ ≠ 0`, the range of `smoothHeaviside τ` is `(0, 1)`. -/
theorem range_smoothHeaviside {τ : ℝ} (hτ : τ ≠ 0) :
    range (smoothHeaviside τ) = Ioo 0 1 := by
  ext y
  simp only [mem_range, mem_Ioo, smoothHeaviside_apply]
  constructor
  · rintro ⟨z, rfl⟩
    have h1 : 0 < 1 + Real.tanh (z / τ) := by
      rw [Real.one_add_tanh]
      exact div_pos (Real.exp_pos _) (Real.cosh_pos _)
    have h2 : 0 < 1 - Real.tanh (z / τ) := by
      rw [Real.one_sub_tanh]
      exact div_pos (Real.exp_pos _) (Real.cosh_pos _)
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hy0, hy1⟩
    refine ⟨Real.artanh (2 * y - 1) * τ, ?_⟩
    have hmem : 2 * y - 1 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    rw [mul_div_cancel_right₀ _ hτ, Real.tanh_artanh hmem]
    ring

/-- For `τ ≠ 0`, `smoothHeaviside τ z` lies strictly in `(0, 1)`. -/
theorem smoothHeaviside_mem_Ioo {τ : ℝ} (hτ : τ ≠ 0) (z : ℝ) :
    smoothHeaviside τ z ∈ Ioo 0 1 := by
  rw [← range_smoothHeaviside hτ]
  exact mem_range_self z

/-- Numerical Dirac delta kernel `δ_τ(z) = 1 / (2 τ cosh²(z / τ))`. -/
def smoothDelta (τ z : ℝ) : ℝ :=
  1 / (2 * τ * Real.cosh (z / τ) ^ 2)

/-- Unapplied unfolding equation for `smoothDelta`. -/
theorem smoothDelta_def (τ : ℝ) :
    smoothDelta τ = fun z ↦ 1 / (2 * τ * Real.cosh (z / τ) ^ 2) := by rfl

/-- Pointwise evaluation equation for `smoothDelta`. -/
theorem smoothDelta_apply (τ z : ℝ) :
    smoothDelta τ z = 1 / (2 * τ * Real.cosh (z / τ) ^ 2) := by rfl

/-- Strict positivity `0 < smoothDelta τ z` for positive smoothing width `0 < τ`. -/
theorem smoothDelta_pos {τ : ℝ} (hτ : 0 < τ) (z : ℝ) :
    0 < smoothDelta τ z := by
  rw [smoothDelta_apply]
  exact div_pos zero_lt_one (mul_pos (mul_pos zero_lt_two hτ) (pow_pos (Real.cosh_pos _) 2))

/-- Exact derivative identity `(d/dz) smoothHeaviside τ z = smoothDelta τ z` for `τ ≠ 0`. -/
theorem hasDerivAt_smoothHeaviside {τ : ℝ} (hτ : τ ≠ 0) (z : ℝ) :
    HasDerivAt (smoothHeaviside τ) (smoothDelta τ z) z := by
  have hdiv : HasDerivAt (fun t : ℝ ↦ t / τ) (1 / τ) z := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id z).mul_const τ⁻¹
  have htanh : HasDerivAt (fun t : ℝ ↦ Real.tanh (t / τ))
      ((1 / Real.cosh (z / τ) ^ 2) * (1 / τ)) z := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_tanh (z / τ)).comp z hdiv
  have hfull : HasDerivAt (fun t : ℝ ↦ (Real.tanh (t / τ) + 1) / 2)
      (((1 / Real.cosh (z / τ) ^ 2) * (1 / τ)) / 2) z :=
    (htanh.add_const 1).div_const 2
  rw [smoothHeaviside_def, smoothDelta_apply]
  refine hfull.congr_deriv ?_
  field_simp [hτ, (Real.cosh_pos (z / τ)).ne']

/-- Smoothed multilayer slowness `S_τ(φ, p)` obtained by replacing `heavisideStep` with
`smoothHeaviside τ`. -/
def smoothMultilayerSlowness {N : ℕ} (hN : 0 < N) (τ : ℝ) (lvl : Fin N → ℝ)
    (φ : ℝ) (p : Fin (N + 1) → ℝ) : ℝ :=
  (∑ n : Fin N, p ⟨n.1, Nat.lt_succ_of_lt n.isLt⟩ * (1 - smoothHeaviside τ (φ - lvl n))) +
    p ⟨N, Nat.lt_succ_self N⟩ * smoothHeaviside τ (φ - lvl ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩)

/-- Unapplied unfolding equation for `smoothMultilayerSlowness` in the level-set argument `φ`. -/
theorem smoothMultilayerSlowness_def {N : ℕ} (hN : 0 < N) (τ : ℝ) (lvl : Fin N → ℝ) :
    smoothMultilayerSlowness hN τ lvl = fun φ p ↦
      (∑ n : Fin N, p ⟨n.1, Nat.lt_succ_of_lt n.isLt⟩ * (1 - smoothHeaviside τ (φ - lvl n))) +
        p ⟨N, Nat.lt_succ_self N⟩ *
          smoothHeaviside τ (φ - lvl ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) := by rfl

/-- Pointwise evaluation equation for `smoothMultilayerSlowness`. -/
@[simp]
theorem smoothMultilayerSlowness_apply {N : ℕ} (hN : 0 < N) (τ : ℝ) (lvl : Fin N → ℝ)
    (φ : ℝ) (p : Fin (N + 1) → ℝ) :
    smoothMultilayerSlowness hN τ lvl φ p =
      (∑ n : Fin N, p ⟨n.1, Nat.lt_succ_of_lt n.isLt⟩ * (1 - smoothHeaviside τ (φ - lvl n))) +
        p ⟨N, Nat.lt_succ_self N⟩ *
          smoothHeaviside τ (φ - lvl ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) := by rfl

/-- Partial derivative of `smoothMultilayerSlowness` with respect to `φ`:
`∂S_τ/∂φ = -∑_{n=0}^{N-1} p_n δ_τ(φ - i_n) + p_N δ_τ(φ - i_{N-1})`. -/
theorem hasDerivAt_smoothMultilayerSlowness_phi {N : ℕ} (hN : 0 < N)
    {τ : ℝ} (hτ : τ ≠ 0) (lvl : Fin N → ℝ) (p : Fin (N + 1) → ℝ) (φ : ℝ) :
    HasDerivAt (fun u : ℝ ↦ smoothMultilayerSlowness hN τ lvl u p)
      (-(∑ n : Fin N, p ⟨n.1, Nat.lt_succ_of_lt n.isLt⟩ * smoothDelta τ (φ - lvl n)) +
        p ⟨N, Nat.lt_succ_self N⟩ * smoothDelta τ (φ - lvl ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩))
      φ := by
  have hsum : HasDerivAt
      (fun u : ℝ ↦ ∑ n : Fin N,
        p ⟨n.1, Nat.lt_succ_of_lt n.isLt⟩ * (1 - smoothHeaviside τ (u - lvl n)))
      (∑ n : Fin N,
        p ⟨n.1, Nat.lt_succ_of_lt n.isLt⟩ * (-smoothDelta τ (φ - lvl n))) φ := by
    refine HasDerivAt.fun_sum fun n _ ↦ ?_
    have hshift : HasDerivAt (fun u : ℝ ↦ smoothHeaviside τ (u - lvl n))
        (smoothDelta τ (φ - lvl n)) φ := by
      have hc := (hasDerivAt_smoothHeaviside hτ (φ - lvl n)).comp φ
        ((hasDerivAt_id φ).sub_const (lvl n))
      exact hc.congr_deriv (mul_one _)
    have hsub : HasDerivAt (fun u : ℝ ↦ 1 - smoothHeaviside τ (u - lvl n))
        (0 - smoothDelta τ (φ - lvl n)) φ :=
      (hasDerivAt_const φ (1 : ℝ)).sub hshift
    exact (hsub.const_mul (p ⟨n.1, Nat.lt_succ_of_lt n.isLt⟩)).congr_deriv (by ring)
  have houter : HasDerivAt
      (fun u : ℝ ↦ p ⟨N, Nat.lt_succ_self N⟩ *
        smoothHeaviside τ (u - lvl ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩))
      (p ⟨N, Nat.lt_succ_self N⟩ *
        smoothDelta τ (φ - lvl ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩)) φ := by
    have hshift : HasDerivAt
        (fun u : ℝ ↦ smoothHeaviside τ (u - lvl ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩))
        (smoothDelta τ (φ - lvl ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩)) φ := by
      have hc := (hasDerivAt_smoothHeaviside hτ
        (φ - lvl ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩)).comp φ ((hasDerivAt_id φ).sub_const _)
      exact hc.congr_deriv (mul_one _)
    exact hshift.const_mul _
  refine (hsum.add houter).congr_deriv ?_
  simp only [mul_neg, Finset.sum_neg_distrib]

/-- Partial derivative of `smoothMultilayerSlowness` with respect to an inner parameter `p_n`
(`0 ≤ n ≤ N - 1`), equal to `1 - smoothHeaviside τ (φ - i_n)`. -/
theorem hasDerivAt_smoothMultilayerSlowness_param_inner {N : ℕ} (hN : 0 < N) (τ : ℝ)
    (lvl : Fin N → ℝ) (φ : ℝ) (p : Fin (N + 1) → ℝ) (n : Fin N) :
    HasDerivAt
      (fun t : ℝ ↦ smoothMultilayerSlowness hN τ lvl φ
        (Function.update p ⟨n.1, Nat.lt_succ_of_lt n.isLt⟩ t))
      (1 - smoothHeaviside τ (φ - lvl n))
      (p ⟨n.1, Nat.lt_succ_of_lt n.isLt⟩) := by
  classical
  let idx : Fin (N + 1) := ⟨n.1, Nat.lt_succ_of_lt n.isLt⟩
  have hne : (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)) ≠ idx := by
    intro h
    have hv := congrArg Fin.val h
    have hn_lt := n.isLt
    dsimp [idx] at hv
    omega
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ k : Fin N,
        Function.update p idx t ⟨k.1, Nat.lt_succ_of_lt k.isLt⟩ *
          (1 - smoothHeaviside τ (φ - lvl k)))
      (∑ k : Fin N, (if k = n then (1 : ℝ) else 0) *
        (1 - smoothHeaviside τ (φ - lvl k)))
      (p idx) := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    by_cases hkn : k = n
    · subst hkn
      have hk_eq : (⟨k.1, Nat.lt_succ_of_lt k.isLt⟩ : Fin (N + 1)) = idx := rfl
      simp only [hk_eq, Function.update_self, ↓reduceIte, one_mul]
      exact ((hasDerivAt_id (p idx)).mul_const (1 - smoothHeaviside τ (φ - lvl k))).congr_deriv
        (one_mul _)
    · have hk_ne : (⟨k.1, Nat.lt_succ_of_lt k.isLt⟩ : Fin (N + 1)) ≠ idx := by
        intro h
        apply hkn
        exact Fin.ext (by simpa [idx] using congrArg Fin.val h)
      simp only [Function.update_of_ne hk_ne, hkn, ↓reduceIte, zero_mul]
      exact hasDerivAt_const _ _
  have houter : HasDerivAt
      (fun t : ℝ ↦ Function.update p idx t ⟨N, Nat.lt_succ_self N⟩ *
        smoothHeaviside τ (φ - lvl ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩))
      0 (p idx) := by
    simp only [Function.update_of_ne hne]
    exact hasDerivAt_const _ _
  refine (hsum.add houter).congr_deriv ?_
  simp

/-- Partial derivative of `smoothMultilayerSlowness` with respect to the outer parameter `p_N`,
equal to `smoothHeaviside τ (φ - i_{N-1})`. -/
theorem hasDerivAt_smoothMultilayerSlowness_param_outer {N : ℕ} (hN : 0 < N) (τ : ℝ)
    (lvl : Fin N → ℝ) (φ : ℝ) (p : Fin (N + 1) → ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ smoothMultilayerSlowness hN τ lvl φ
        (Function.update p ⟨N, Nat.lt_succ_self N⟩ t))
      (smoothHeaviside τ (φ - lvl ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩))
      (p ⟨N, Nat.lt_succ_self N⟩) := by
  classical
  let idx : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ k : Fin N,
        Function.update p idx t ⟨k.1, Nat.lt_succ_of_lt k.isLt⟩ *
          (1 - smoothHeaviside τ (φ - lvl k)))
      0 (p idx) := by
    have heq : (fun t : ℝ ↦ ∑ k : Fin N,
        Function.update p idx t ⟨k.1, Nat.lt_succ_of_lt k.isLt⟩ *
          (1 - smoothHeaviside τ (φ - lvl k))) =
        fun _ ↦ ∑ k : Fin N,
          p ⟨k.1, Nat.lt_succ_of_lt k.isLt⟩ * (1 - smoothHeaviside τ (φ - lvl k)) := by
      ext t
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk_ne : (⟨k.1, Nat.lt_succ_of_lt k.isLt⟩ : Fin (N + 1)) ≠ idx := by
        intro h
        have hv := congrArg Fin.val h
        have hk_lt := k.isLt
        dsimp [idx] at hv
        omega
      rw [Function.update_of_ne hk_ne]
    rw [heq]
    exact hasDerivAt_const _ _
  have houter : HasDerivAt
      (fun t : ℝ ↦ Function.update p idx t idx *
        smoothHeaviside τ (φ - lvl ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩))
      (smoothHeaviside τ (φ - lvl ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩))
      (p idx) := by
    simp only [Function.update_self]
    exact ((hasDerivAt_id (p idx)).mul_const
      (smoothHeaviside τ (φ - lvl ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩))).congr_deriv (one_mul _)
  exact (hsum.add houter).congr_deriv (zero_add _)

end Papers.arxiv_2510_16413
