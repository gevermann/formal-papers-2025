/-
Copyright (c) 2026 FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyakka Nakada, Shu Tanaka, "Systematic and
   Efficient Construction of Quadratic Unconstrained Binary Optimization Forms for High-order
   and Dense Interactions", arXiv:2506.08448, https://arxiv.org/abs/2506.08448, DOI:
   https://doi.org/10.7566/JPSJ.94.094801. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_08448.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# ReLU-Expansion Method (Section 3.2, Eqs. (6)–(15))

Formalization of the ReLU-expansion quadratization method from Section 3.2 of
`arXiv:2506.08448` (`main.tex:150-333`).

## Main definitions

- `Papers.arxiv_2506_08448.polylineEval`: piecewise-linear approximation `f̂(q)` (Eq. (6)).
- `Papers.arxiv_2506_08448.IsContinuousPolyline`: knot continuity
  `a_m α_m + b_m = a_{m-1} α_m + b_{m-1}` for interior knots `m = 1, ..., M - 1`.
- `Papers.arxiv_2506_08448.reluExpansionEval`: ReLU-sum representation of `f̂(q)` with
  `a_M = 0` (Eq. (7)).
- `Papers.arxiv_2506_08448.signedBinaryVal`: signed binary encoding
  `1 - 2^D + ∑_{j=0}^D 2^j z_j` (Eq. (11)).
- `Papers.arxiv_2506_08448.reluApproxTarget` and `Papers.arxiv_2506_08448.reluQuboObjScaled`:
  ReLU-expanded objective (Eq. (8)) and full QUBO reformulation (Eq. (14)).

## Main results

- `Papers.arxiv_2506_08448.polylineEval_eq_reluExpansionEval`: exact equivalence of Eqs. (6)
  and (7) on `[α_0, α_M)` under knot continuity, paired with
  `Papers.arxiv_2506_08448.polyline_literal_parenthetical_counterexample` for the typographical
  parenthetical at `main.tex:162`.
- `Papers.arxiv_2506_08448.tangent_le_of_convexOn` and
  `Papers.arxiv_2506_08448.tangent_polyline_le_of_convexOn`: tangent polylines stay below
  convex functions (`main.tex:182`).
- `Papers.arxiv_2506_08448.wolfe_weak_duality` and
  `Papers.arxiv_2506_08448.wolfe_strong_duality_relu_linear`: Wolfe duality (Eq. (10)).
- `Papers.arxiv_2506_08448.signedBinaryVal_range`,
  `Papers.arxiv_2506_08448.existsUnique_signedBinaryVal`,
  `Papers.arxiv_2506_08448.card_binarization_bits`, and
  `Papers.arxiv_2506_08448.relu_eq_msb_mul_of_binarization`: exact range, bijectivity, `D + 1`
  bit count, and sign-extraction identity `R(q) = z_D q` (Eqs. (11), (13)).
- `Papers.arxiv_2506_08448.bitWidth_cover_iff` and
  `Papers.arxiv_2506_08448.eq12_min_counterexample`: exact domain-covering bit-width
  characterization and counterexample to the literal `min` in Eq. (12) (`main.tex:293`).
- `Papers.arxiv_2506_08448.isGreatest_reluQuboObjScaled_iff` and
  `Papers.arxiv_2506_08448.reluQuboObjScaled_mem_lowDegree_two`: exact global equivalence and
  QUBO membership of Eq. (14).
-/

public section

namespace Papers.arxiv_2506_08448

open Cslib.BitString

/-! ### Polyline and ReLU-expansion equivalence (Eqs. (6)–(7), `main.tex:156-169`) -/

/-- Extended slope vector `aExt : Fin (M + 1) → ℝ` matching `a_m` for `m < M` and `a_M = 0`
(`main.tex:168`). -/
def extSlope {M : ℕ} (a : Fin M → ℝ) (i : Fin (M + 1)) : ℝ :=
  if h : i.1 < M then a ⟨i.1, h⟩ else 0

/-- On interior indices `m.castSucc`, `extSlope a` returns `a m`. -/
@[simp]
theorem extSlope_castSucc {M : ℕ} (a : Fin M → ℝ) (m : Fin M) :
    extSlope a m.castSucc = a m := by
  simp [extSlope, m.isLt]

/-- At the terminal index `Fin.last M`, `extSlope a` equals `0` (`a_M = 0`, `main.tex:168`). -/
@[simp]
theorem extSlope_last {M : ℕ} (a : Fin M → ℝ) :
    extSlope a (Fin.last M) = 0 := by
  simp [extSlope]

/-- Piecewise-linear polyline approximation from Eq. (6) (`main.tex:156-160`):
`f̂(q) = ∑_{m=0}^{M-1} (a_m q + b_m) I_{α_m ≤ q < α_{m+1}}`. -/
noncomputable def polylineEval {M : ℕ} (a b : Fin M → ℝ) (α : Fin (M + 1) → ℝ) (q : ℝ) : ℝ :=
  ∑ m : Fin M, (a m * q + b m) * if α m.castSucc ≤ q ∧ q < α m.succ then 1 else 0

/-- Continuity of the polyline Eq. (6) at every interior knot `α_1, ..., α_{M-1}`:
`a_{m+1} α_{m+1} + b_{m+1} = a_m α_{m+1} + b_m` for `m = 0, ..., M - 2`. -/
def IsContinuousPolyline {M : ℕ} (a b : Fin M → ℝ) (α : Fin (M + 1) → ℝ) : Prop :=
  ∀ (m : Fin M) (hm : m.1 + 1 < M),
    a ⟨m.1 + 1, hm⟩ * α m.succ + b ⟨m.1 + 1, hm⟩ = a m * α m.succ + b m

/-- Characterization of `IsContinuousPolyline` by knot-matching equations at interior knots. -/
theorem isContinuousPolyline_iff {M : ℕ} (a b : Fin M → ℝ) (α : Fin (M + 1) → ℝ) :
    IsContinuousPolyline a b α ↔
      ∀ (m : Fin M) (hm : m.1 + 1 < M),
        a ⟨m.1 + 1, hm⟩ * α m.succ + b ⟨m.1 + 1, hm⟩ = a m * α m.succ + b m := by rfl

/-- ReLU-sum representation from Eq. (7) (`main.tex:164-168`):
`a_0 q + b_0 + ∑_{m=1}^M (a_m - a_{m-1}) R(q - α_m)` with `a_M = 0`. -/
def reluExpansionEval {M : ℕ} (hM : 0 < M) (a : Fin M → ℝ) (b₀ : ℝ)
    (α : Fin (M + 1) → ℝ) (q : ℝ) : ℝ :=
  a ⟨0, hM⟩ * q + b₀ +
    ∑ m : Fin M, (extSlope a m.succ - extSlope a m.castSucc) * relu (q - α m.succ)

/-- Formula for `reluExpansionEval` as an affine base term plus `M` ReLU basis terms. -/
theorem reluExpansionEval_eq {M : ℕ} (hM : 0 < M) (a : Fin M → ℝ) (b₀ : ℝ)
    (α : Fin (M + 1) → ℝ) (q : ℝ) :
    reluExpansionEval hM a b₀ α q =
      a ⟨0, hM⟩ * q + b₀ +
        ∑ m : Fin M, (extSlope a m.succ - extSlope a m.castSucc) * relu (q - α m.succ) := by rfl

private theorem exists_knot_interval {M : ℕ} {α : Fin (M + 1) → ℝ}
    {q : ℝ} (hq0 : α 0 ≤ q) (hqM : q < α (Fin.last M)) :
    ∃ k : Fin M, α k.castSucc ≤ q ∧ q < α k.succ := by
  induction M with
  | zero =>
    have hlt : α 0 < α 0 := lt_of_le_of_lt hq0 hqM
    exact absurd hlt (lt_irrefl _)
  | succ M ih =>
    by_cases hlast : α (Fin.last M).castSucc ≤ q
    · exact ⟨Fin.last M, hlast, hqM⟩
    · have hlt : q < α (Fin.last M).castSucc := lt_of_not_ge hlast
      obtain ⟨k, hk1, hk2⟩ := ih (α := fun i ↦ α i.castSucc) hq0 hlt
      exact ⟨k.castSucc, hk1, hk2⟩

private theorem polylineEval_eq_of_mem_interval {M : ℕ} (a b : Fin M → ℝ)
    {α : Fin (M + 1) → ℝ} (hα : StrictMono α) {q : ℝ} {k : Fin M}
    (hk1 : α k.castSucc ≤ q) (hk2 : q < α k.succ) :
    polylineEval a b α q = a k * q + b k := by
  unfold polylineEval
  rw [Finset.sum_eq_single k]
  · simp [hk1, hk2]
  · intro m _ hmk
    have hnot : ¬ (α m.castSucc ≤ q ∧ q < α m.succ) := by
      rintro ⟨hm1, hm2⟩
      rcases lt_or_gt_of_ne hmk with hlt | hgt
      · have hle : m.succ ≤ k.castSucc := by
          change m.1 + 1 ≤ k.1
          exact Nat.succ_le_of_lt hlt
        have hαle : α m.succ ≤ α k.castSucc := hα.monotone hle
        linarith
      · have hle : k.succ ≤ m.castSucc := by
          change k.1 + 1 ≤ m.1
          exact Nat.succ_le_of_lt hgt
        have hαle : α k.succ ≤ α m.castSucc := hα.monotone hle
        linarith
    simp [hnot]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private theorem telescoping_affine_sum {M : ℕ} (hM : 0 < M) (a b : Fin M → ℝ)
    (α : Fin (M + 1) → ℝ) (hcont : IsContinuousPolyline a b α) (q : ℝ) :
    ∀ (k : ℕ) (hk : k < M),
      a ⟨0, hM⟩ * q + b ⟨0, hM⟩ +
        ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ m.1 < k),
          (extSlope a m.succ - extSlope a m.castSucc) * (q - α m.succ) =
        a ⟨k, hk⟩ * q + b ⟨k, hk⟩ := by
  intro k
  induction k with
  | zero =>
    intro hk
    simp
  | succ k ih =>
    intro hk
    have hk' : k < M := Nat.lt_of_succ_lt hk
    let km : Fin M := ⟨k, hk'⟩
    have hsplit : Finset.univ.filter (fun m : Fin M ↦ m.1 < k + 1) =
        insert km (Finset.univ.filter (fun m : Fin M ↦ m.1 < k)) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, km]
      omega
    have hnotmem : km ∉ Finset.univ.filter (fun m : Fin M ↦ m.1 < k) := by
      simp [km]
    rw [hsplit, Finset.sum_insert hnotmem]
    have hprev := ih hk'
    have hstep := hcont km hk
    have hsucc : extSlope a km.succ = a ⟨k + 1, hk⟩ := by
      simp [extSlope, km, hk]
    have hcast : extSlope a km.castSucc = a km := extSlope_castSucc a km
    rw [hsucc, hcast]
    linarith

/-- Equivalence of the polyline (Eq. (6)) and its ReLU expansion (Eq. (7)) on `[α_0, α_M)`
under knot continuity (`main.tex:156-169`). -/
theorem polylineEval_eq_reluExpansionEval {M : ℕ} (hM : 0 < M)
    (a b : Fin M → ℝ) {α : Fin (M + 1) → ℝ}
    (hα : StrictMono α) (hcont : IsContinuousPolyline a b α)
    {q : ℝ} (hq0 : α 0 ≤ q) (hqM : q < α (Fin.last M)) :
    polylineEval a b α q = reluExpansionEval hM a (b ⟨0, hM⟩) α q := by
  obtain ⟨k, hk1, hk2⟩ := exists_knot_interval hq0 hqM
  rw [polylineEval_eq_of_mem_interval a b hα hk1 hk2]
  unfold reluExpansionEval
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun m : Fin M ↦ m.1 < k.1)]
  have hzero :
      ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ ¬ m.1 < k.1),
        (extSlope a m.succ - extSlope a m.castSucc) * relu (q - α m.succ) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hm
    have hle : k.succ ≤ m.succ := by
      change k.1 + 1 ≤ m.1 + 1
      omega
    have hαle : α k.succ ≤ α m.succ := hα.monotone hle
    have hnonpos : q - α m.succ ≤ 0 := by linarith
    simp [relu_of_nonpos hnonpos]
  rw [hzero, add_zero]
  have hpos :
      ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ m.1 < k.1),
        (extSlope a m.succ - extSlope a m.castSucc) * relu (q - α m.succ) =
      ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ m.1 < k.1),
        (extSlope a m.succ - extSlope a m.castSucc) * (q - α m.succ) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    have hle : m.succ ≤ k.castSucc := by
      change m.1 + 1 ≤ k.1
      omega
    have hαle : α m.succ ≤ α k.castSucc := hα.monotone hle
    have hnonneg : 0 ≤ q - α m.succ := by linarith
    rw [relu_of_nonneg hnonneg]
  rw [hpos]
  exact (telescoping_affine_sum hM a b α hcont q k.1 k.isLt).symm

/-- Behavior of Eq. (7) beyond the terminal knot `α_M`: with `a_M = 0`, `reluExpansionEval`
flattens to the constant value `a_{M-1} α_M + b_{M-1}` for all `q ≥ α_M` (matching `0` when the
final tangent passes through `(α_M, 0)`, as in Fig. 2 / `main.tex:341`). -/
theorem reluExpansionEval_eq_of_ge_last {M : ℕ} (hM : 0 < M)
    (a b : Fin M → ℝ) {α : Fin (M + 1) → ℝ}
    (hα : StrictMono α) (hcont : IsContinuousPolyline a b α)
    {q : ℝ} (hq : α (Fin.last M) ≤ q) :
    reluExpansionEval hM a (b ⟨0, hM⟩) α q =
      a ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩ * α (Fin.last M) +
        b ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩ := by
  unfold reluExpansionEval
  have hall :
      ∑ m : Fin M, (extSlope a m.succ - extSlope a m.castSucc) * relu (q - α m.succ) =
      ∑ m : Fin M, (extSlope a m.succ - extSlope a m.castSucc) * (q - α m.succ) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hle : m.succ ≤ Fin.last M := Fin.le_last m.succ
    have hαle : α m.succ ≤ α (Fin.last M) := hα.monotone hle
    rw [relu_of_nonneg (by linarith)]
  rw [hall]
  let mLast : Fin M := ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩
  have hsplit : (Finset.univ : Finset (Fin M)) =
      insert mLast (Finset.univ.filter fun m : Fin M ↦ m.1 < M - 1) := by
    ext m
    have hm := m.isLt
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, Fin.ext_iff,
      true_iff]
    change m.1 = M - 1 ∨ m.1 < M - 1
    omega
  have hnotmem : mLast ∉ Finset.univ.filter (fun m : Fin M ↦ m.1 < M - 1) := by
    simp [mLast]
  rw [hsplit, Finset.sum_insert hnotmem]
  have hprev := telescoping_affine_sum hM a b α hcont q (M - 1) (Nat.sub_lt hM Nat.one_pos)
  have hsuccLast : mLast.succ = Fin.last M := by
    ext
    change M - 1 + 1 = M
    exact Nat.sub_add_cancel hM
  rw [hsuccLast, extSlope_last, extSlope_castSucc]
  linarith

/-- Counterexample showing that the literal parenthetical in `main.tex:162`
(`a_m α_m + b_m = a_{m-1} α_{m-1} + b_{m-1}` for `m = 2, ..., M - 1`, even when extended to
`m = 1, ..., M - 1`) does not imply Eq. (6) = Eq. (7) on `[α_0, α_M)`. -/
theorem polyline_literal_parenthetical_counterexample :
    ∃ (a b : Fin 3 → ℝ) (α : Fin 4 → ℝ) (q : ℝ),
      StrictMono α ∧
      (∀ (m : Fin 3) (hm : m.1 + 1 < 3),
        a ⟨m.1 + 1, hm⟩ * α m.succ + b ⟨m.1 + 1, hm⟩ = a m * α m.castSucc + b m) ∧
      α 0 ≤ q ∧ q < α (Fin.last 3) ∧
      polylineEval a b α q ≠ reluExpansionEval (by decide : 0 < 3) a (b 0) α q := by
  refine ⟨![1, 1, 1], ![2, 1, 0], ![0, 1, 2, 3], 3 / 2, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all; norm_num
  · intro m hm
    fin_cases m
    · norm_num
    · norm_num
    · simp at hm
  · norm_num
  · norm_num
  · simp only [polylineEval, reluExpansionEval, extSlope, Fin.sum_univ_three]
    norm_num
    rw [relu_of_nonpos (by norm_num : (-(3 / 2) : ℝ) ≤ 0)]
    norm_num

/-! ### Convexity and tangent polylines (`main.tex:182`) & Wolfe duality (Eq. (10)) -/

/-- First-order supporting-tangent inequality for convex differentiable functions on `ℝ`:
if `f` is convex on `s` and differentiable at `x₀ ∈ s` with derivative `f'`, then
`f x₀ + f' * (x - x₀) ≤ f x` for all `x ∈ s`. -/
theorem tangent_le_of_convexOn {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f)
    {x₀ x f' : ℝ} (hx₀ : x₀ ∈ s) (hx : x ∈ s) (hd : HasDerivAt f f' x₀) :
    f x₀ + f' * (x - x₀) ≤ f x := by
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (x₀ + t * (x - x₀))) (f' * (x - x₀)) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ x₀ + t * (x - x₀)) (x - x₀) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (x - x₀)).const_add x₀
    have hd0 : HasDerivAt f f' (x₀ + 0 * (x - x₀)) := by simpa using hd
    have h := hd0.comp 0 hlin
    exact h
  have hslope : Filter.Tendsto
      (fun t : ℝ ↦ (f (x₀ + t * (x - x₀)) - f x₀) / t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (f' * (x - x₀))) := by
    have h := hcomp.tendsto_slope_zero_right
    simpa [smul_eq_mul, div_eq_inv_mul] using h
  have hle : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (f (x₀ + t * (x - x₀)) - f x₀) / t ≤ f x - f x₀ := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := ht.2
    have hconv := hf.2 hx₀ hx (show 0 ≤ 1 - t by linarith) ht0.le (by ring)
    have hpt : (1 - t) • x₀ + t • x = x₀ + t * (x - x₀) := by simp [smul_eq_mul]; ring
    rw [hpt] at hconv
    simp only [smul_eq_mul] at hconv
    rw [div_le_iff₀ ht0]
    linarith
  have hlim : f' * (x - x₀) ≤ f x - f x₀ := le_of_tendsto hslope hle
  linarith

/-- Any polyline built from tangent lines to a convex function `f` on `s` lies everywhere below
`f` on `s ∩ [α_0, α_M)` (`main.tex:182`). -/
theorem tangent_polyline_le_of_convexOn {M : ℕ} {s : Set ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ s f) (tPts slopes : Fin M → ℝ)
    (htMem : ∀ m : Fin M, tPts m ∈ s)
    (hderiv : ∀ m : Fin M, HasDerivAt f (slopes m) (tPts m))
    {α : Fin (M + 1) → ℝ} (hα : StrictMono α)
    {q : ℝ} (hqs : q ∈ s) (hq0 : α 0 ≤ q) (hqM : q < α (Fin.last M)) :
    polylineEval slopes (fun m ↦ f (tPts m) - slopes m * tPts m) α q ≤ f q := by
  obtain ⟨k, hk1, hk2⟩ := exists_knot_interval hq0 hqM
  rw [polylineEval_eq_of_mem_interval _ _ hα hk1 hk2]
  have htan := tangent_le_of_convexOn hf (htMem k) hqs (hderiv k)
  linarith

/-- Wolfe weak duality (Eq. (10), `main.tex:271-277`): for convex differentiable `g, h₁, h₂`,
any dual-feasible `(t, u, v)` with `u ≥ 0`, `v ≥ 0`, and `g'(t) + u h₁'(t) + v h₂'(t) = 0` gives
a lower bound on `g(t*)` for every primal-feasible `t*` (`h₁(t*) ≤ 0`, `h₂(t*) ≤ 0`). -/
theorem wolfe_weak_duality {g h₁ h₂ : ℝ → ℝ}
    (hg : ConvexOn ℝ Set.univ g) (hh₁ : ConvexOn ℝ Set.univ h₁) (hh₂ : ConvexOn ℝ Set.univ h₂)
    {t tStar u v g' h₁' h₂' : ℝ}
    (hdg : HasDerivAt g g' t) (hdh₁ : HasDerivAt h₁ h₁' t) (hdh₂ : HasDerivAt h₂ h₂' t)
    (hp₁ : h₁ tStar ≤ 0) (hp₂ : h₂ tStar ≤ 0)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hstat : g' + u * h₁' + v * h₂' = 0) :
    g t + u * h₁ t + v * h₂ t ≤ g tStar := by
  have hg_le := tangent_le_of_convexOn hg (Set.mem_univ t) (Set.mem_univ tStar) hdg
  have hh₁_le := tangent_le_of_convexOn hh₁ (Set.mem_univ t) (Set.mem_univ tStar) hdh₁
  have hh₂_le := tangent_le_of_convexOn hh₂ (Set.mem_univ t) (Set.mem_univ tStar) hdh₂
  have hu1 : u * (h₁ t + h₁' * (tStar - t)) ≤ u * h₁ tStar :=
    mul_le_mul_of_nonneg_left hh₁_le hu
  have hv1 : v * (h₂ t + h₂' * (tStar - t)) ≤ v * h₂ tStar :=
    mul_le_mul_of_nonneg_left hh₂_le hv
  have hzero : (g' + u * h₁' + v * h₂') * (tStar - t) = 0 := by rw [hstat, zero_mul]
  have hup : u * h₁ tStar ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu hp₁
  have hvp : v * h₂ tStar ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hv hp₂
  linarith

/-- Strong Wolfe duality for the linear ReLU subproblem `g(t) = w * t`, `h₁(t) = -t`,
`h₂(t) = t - 1` (`main.tex:278`): the primal minimum on `[0, 1]` and the Wolfe dual maximum
both equal `min 0 w`. -/
theorem wolfe_strong_duality_relu_linear (w : ℝ) :
    IsLeast ((fun t : ℝ ↦ w * t) '' Set.Icc 0 1) (min 0 w) ∧
    IsGreatest
      { y : ℝ | ∃ t u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ w + u * (-1) + v * 1 = 0 ∧
        y = w * t + u * (-t) + v * (t - 1) } (min 0 w) := by
  constructor
  · refine ⟨?_, ?_⟩
    · by_cases hw : 0 ≤ w
      · exact ⟨0, ⟨le_rfl, by norm_num⟩, by simp [min_eq_left hw]⟩
      · exact ⟨1, ⟨by norm_num, le_rfl⟩, by simp [min_eq_right (le_of_not_ge hw)]⟩
    · rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
      by_cases hw : 0 ≤ w
      · rw [min_eq_left hw]; nlinarith
      · rw [min_eq_right (le_of_not_ge hw)]; nlinarith
  · refine ⟨?_, ?_⟩
    · by_cases hw : 0 ≤ w
      · refine ⟨0, w, 0, hw, le_rfl, by ring, ?_⟩
        simp [min_eq_left hw]
      · refine ⟨1, 0, -w, le_rfl, by linarith, by ring, ?_⟩
        simp [min_eq_right (le_of_not_ge hw)]
    · rintro y ⟨t, u, v, hu, hv, hstat, rfl⟩
      have hsimp : w * t + u * (-t) + v * (t - 1) = -v := by linear_combination t * hstat
      rw [hsimp]
      exact le_min (by linarith) (by linarith)

/-! ### Signed binarization and sign extraction (Eqs. (11)–(13), `main.tex:282-306`) -/

/-- Signed binary encoding from Eq. (11) (`main.tex:284-287`):
`1 - 2^D + ∑_{j=0}^D 2^j z_j` for `z : Fin (D + 1) → Bool`. -/
def signedBinaryVal (D : ℕ) (z : Fin (D + 1) → Bool) : ℤ :=
  1 - (2 : ℤ) ^ D + ∑ j : Fin (D + 1), (2 : ℤ) ^ j.1 * bitVal ℤ (z j)

/-- Formula for `signedBinaryVal D z`. -/
theorem signedBinaryVal_eq (D : ℕ) (z : Fin (D + 1) → Bool) :
    signedBinaryVal D z =
      1 - (2 : ℤ) ^ D + ∑ j : Fin (D + 1), (2 : ℤ) ^ j.1 * bitVal ℤ (z j) := by rfl

private theorem sum_pow_two_mul_bitVal_bounds (m : ℕ) (z : Fin m → Bool) :
    0 ≤ ∑ j : Fin m, (2 : ℤ) ^ j.1 * bitVal ℤ (z j) ∧
    ∑ j : Fin m, (2 : ℤ) ^ j.1 * bitVal ℤ (z j) ≤ (2 : ℤ) ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    obtain ⟨h0, h1⟩ := ih (fun j ↦ z j.castSucc)
    have hbit0 : 0 ≤ bitVal ℤ (z (Fin.last m)) := by cases z (Fin.last m) <;> simp [bitVal]
    have hbit1 : bitVal ℤ (z (Fin.last m)) ≤ 1 := by cases z (Fin.last m) <;> simp [bitVal]
    have hpow : (0 : ℤ) ≤ (2 : ℤ) ^ m := by positivity
    simp only [Fin.val_castSucc, Fin.val_last]
    constructor
    · nlinarith [hpow]
    · have hpow_succ : (2 : ℤ) ^ (m + 1) = 2 * (2 : ℤ) ^ m := by ring
      nlinarith [hpow, hpow_succ]

/-- When the most significant bit `z_D = 0`, `signedBinaryVal D z ≤ 0` (`main.tex:296`). -/
theorem signedBinaryVal_le_zero_of_msb_false {D : ℕ} {z : Fin (D + 1) → Bool}
    (hz : z (Fin.last D) = false) :
    signedBinaryVal D z ≤ 0 := by
  unfold signedBinaryVal
  rw [Fin.sum_univ_castSucc, hz]
  simp only [Fin.val_castSucc, Fin.val_last, bitVal_false, mul_zero, add_zero]
  have h1 := (sum_pow_two_mul_bitVal_bounds D (fun j ↦ z j.castSucc)).2
  linarith

/-- When the most significant bit `z_D = 1`, `1 ≤ signedBinaryVal D z` (`main.tex:297`). -/
theorem one_le_signedBinaryVal_of_msb_true {D : ℕ} {z : Fin (D + 1) → Bool}
    (hz : z (Fin.last D) = true) :
    1 ≤ signedBinaryVal D z := by
  unfold signedBinaryVal
  rw [Fin.sum_univ_castSucc, hz]
  simp only [Fin.val_castSucc, Fin.val_last, bitVal_true, mul_one]
  have h0 := (sum_pow_two_mul_bitVal_bounds D (fun j ↦ z j.castSucc)).1
  linarith

/-- Range of the signed binary encoding Eq. (11): `1 - 2^D ≤ signedBinaryVal D z ≤ 2^D`
(`main.tex:289`). -/
theorem signedBinaryVal_range (D : ℕ) (z : Fin (D + 1) → Bool) :
    1 - (2 : ℤ) ^ D ≤ signedBinaryVal D z ∧ signedBinaryVal D z ≤ (2 : ℤ) ^ D := by
  unfold signedBinaryVal
  obtain ⟨h0, h1⟩ := sum_pow_two_mul_bitVal_bounds (D + 1) z
  have hpow : (2 : ℤ) ^ (D + 1) = 2 * (2 : ℤ) ^ D := by ring
  rw [hpow] at h1
  omega

private theorem sum_pow_two_testBit_nat (m : ℕ) :
    ∀ n : ℕ, n < 2 ^ m →
      ∑ j : Fin m, 2 ^ j.1 * (if n.testBit j.1 then 1 else 0) = n := by
  induction m with
  | zero =>
    intro n hn
    simp only [pow_zero, Nat.lt_one_iff] at hn
    simp [hn]
  | succ m ih =>
    intro n hn
    rw [Fin.sum_univ_succ]
    have hdiv : n / 2 < 2 ^ m := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
      simpa [pow_succ, mul_comm] using hn
    have hih := ih (n / 2) hdiv
    have hshift :
        ∑ x : Fin m, 2 ^ (x.succ : ℕ) * (if n.testBit (x.succ : ℕ) then 1 else 0) =
        2 * ∑ x : Fin m, 2 ^ x.1 * (if (n / 2).testBit x.1 then 1 else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [Fin.val_succ, Nat.testBit_succ, pow_succ]
      ring
    rw [hshift, hih]
    simp only [Fin.val_zero, pow_zero, one_mul, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h] <;> omega

private theorem sum_pow_two_bitVal_injective (m : ℕ) :
    Function.Injective (fun z : Fin m → Bool ↦ ∑ j : Fin m, (2 : ℤ) ^ j.1 * bitVal ℤ (z j)) := by
  induction m with
  | zero =>
    intro z₁ z₂ _
    ext j; exact j.elim0
  | succ m ih =>
    intro z₁ z₂ heq
    dsimp only at heq
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at heq
    have hfac : ∀ z : Fin (m + 1) → Bool,
        ∑ x : Fin m, (2 : ℤ) ^ (x.succ : ℕ) * bitVal ℤ (z x.succ) =
        2 * ∑ x : Fin m, (2 : ℤ) ^ x.1 * bitVal ℤ (z x.succ) := by
      intro z
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [Fin.val_succ, pow_succ]
      ring
    rw [hfac z₁, hfac z₂] at heq
    simp only [Fin.val_zero, pow_zero, one_mul] at heq
    have h0 : z₁ 0 = z₂ 0 := by
      cases hz1 : z₁ 0 <;> cases hz2 : z₂ 0 <;> simp [hz1, hz2, bitVal] at heq ⊢ <;> omega
    have htail_eq :
        ∑ x : Fin m, (2 : ℤ) ^ x.1 * bitVal ℤ (z₁ x.succ) =
        ∑ x : Fin m, (2 : ℤ) ^ x.1 * bitVal ℤ (z₂ x.succ) := by
      rw [h0] at heq
      omega
    have htail : (fun x : Fin m ↦ z₁ x.succ) = (fun x : Fin m ↦ z₂ x.succ) := ih htail_eq
    ext j
    refine Fin.cases h0 (fun x ↦ congrFun htail x) j

/-- Every integer `k ∈ [1 - 2^D, 2^D]` has a unique signed binary encoding `z : Fin (D + 1) → Bool`
satisfying Eq. (11) (`main.tex:284-289`). -/
theorem existsUnique_signedBinaryVal (D : ℕ) {k : ℤ}
    (hlo : 1 - (2 : ℤ) ^ D ≤ k) (hhi : k ≤ (2 : ℤ) ^ D) :
    ∃! z : Fin (D + 1) → Bool, signedBinaryVal D z = k := by
  let n : ℕ := (k - (1 - (2 : ℤ) ^ D)).toNat
  have hnn : 0 ≤ k - (1 - (2 : ℤ) ^ D) := by linarith
  have hn_cast : (n : ℤ) = k - (1 - (2 : ℤ) ^ D) := Int.toNat_of_nonneg hnn
  have hn_lt : n < 2 ^ (D + 1) := by
    have hlt_int : (n : ℤ) < (2 : ℤ) ^ (D + 1) := by
      have hpow : (2 : ℤ) ^ (D + 1) = 2 * (2 : ℤ) ^ D := by ring
      rw [hpow]
      omega
    exact_mod_cast hlt_int
  let z₀ : Fin (D + 1) → Bool := fun j ↦ n.testBit j.1
  have hsum_int :
      ∑ j : Fin (D + 1), (2 : ℤ) ^ j.1 * bitVal ℤ (z₀ j) = (n : ℤ) := by
    have hsum_nat := sum_pow_two_testBit_nat (D + 1) n hn_lt
    have hcast : ((∑ j : Fin (D + 1), 2 ^ j.1 * (if n.testBit j.1 then 1 else 0) : ℕ) : ℤ) =
        (n : ℤ) := by exact_mod_cast hsum_nat
    rw [← hcast, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [z₀, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    cases n.testBit j.1 <;> simp [bitVal]
  refine ⟨z₀, ?_, ?_⟩
  · dsimp only
    unfold signedBinaryVal
    rw [hsum_int, hn_cast]
    ring
  · intro z hz
    have hsum_eq :
        ∑ j : Fin (D + 1), (2 : ℤ) ^ j.1 * bitVal ℤ (z j) =
        ∑ j : Fin (D + 1), (2 : ℤ) ^ j.1 * bitVal ℤ (z₀ j) := by
      unfold signedBinaryVal at hz
      rw [hsum_int, hn_cast]
      linarith
    exact sum_pow_two_bitVal_injective (D + 1) hsum_eq

/-- Exact sign-extraction identity Eq. (13) (`main.tex:296-306`):
whenever `q = A * (q_int - α)` with `A > 0` and Eq. (11) holds
(`q_int - ⌊α⌋ = signedBinaryVal D z`), the ReLU function satisfies `R(q) = z_D * q`. -/
theorem relu_eq_msb_mul_of_binarization {D : ℕ} {A α : ℝ} {qInt : ℤ}
    {z : Fin (D + 1) → Bool} (hA : 0 < A) (hbin : qInt - ⌊α⌋ = signedBinaryVal D z) :
    relu (A * ((qInt : ℝ) - α)) = bitVal ℝ (z (Fin.last D)) * (A * ((qInt : ℝ) - α)) := by
  cases hmsb : z (Fin.last D)
  · have hle : qInt - ⌊α⌋ ≤ 0 := by
      rw [hbin]
      exact signedBinaryVal_le_zero_of_msb_false hmsb
    have hleR : (qInt : ℝ) ≤ (⌊α⌋ : ℝ) := by exact_mod_cast (sub_nonpos.mp hle)
    have hfl : (⌊α⌋ : ℝ) ≤ α := Int.floor_le α
    have hnonpos : A * ((qInt : ℝ) - α) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hA.le (by linarith)
    simp [relu_of_nonpos hnonpos, bitVal]
  · have hge : 1 ≤ qInt - ⌊α⌋ := by
      rw [hbin]
      exact one_le_signedBinaryVal_of_msb_true hmsb
    have hgeR : (⌊α⌋ : ℝ) + 1 ≤ (qInt : ℝ) := by
      have : ⌊α⌋ + 1 ≤ qInt := by omega
      exact_mod_cast this
    have hfl : α < (⌊α⌋ : ℝ) + 1 := Int.lt_floor_add_one α
    have hnonneg : 0 ≤ A * ((qInt : ℝ) - α) := mul_nonneg hA.le (by linarith)
    simp [relu_of_nonneg hnonneg, bitVal]

/-- Number of binary variables in Eq. (11) (`j = 0, 1, ..., D`) is `D + 1`. -/
theorem card_binarization_bits (D : ℕ) :
    Fintype.card (Fin (D + 1)) = D + 1 := by
  simp

/-- Exact bit-width covering equivalence for Eq. (11) (`main.tex:289`):
`1 - 2^D ≤ q_min - ⌊α⌋` and `q_max - ⌊α⌋ ≤ 2^D` hold simultaneously if and only if
`max (q_max - ⌊α⌋) (1 + ⌊α⌋ - q_min) ≤ 2^D`. -/
theorem bitWidth_cover_iff (D : ℕ) (qMin qMax : ℤ) (α : ℝ) :
    (1 - (2 : ℤ) ^ D ≤ qMin - ⌊α⌋ ∧ qMax - ⌊α⌋ ≤ (2 : ℤ) ^ D) ↔
      max (qMax - ⌊α⌋) (1 + ⌊α⌋ - qMin) ≤ (2 : ℤ) ^ D := by
  rw [max_le_iff]
  omega

/-- Logarithmic form of the bit-width covering condition (`main.tex:289-294`, with `max`
repairing the literal `min` in Eq. (12)). -/
theorem bitWidth_cover_logb_iff (D : ℕ) (qMin qMax : ℤ) (α : ℝ)
    (hpos : 0 < max (qMax - ⌊α⌋) (1 + ⌊α⌋ - qMin)) :
    (1 - (2 : ℤ) ^ D ≤ qMin - ⌊α⌋ ∧ qMax - ⌊α⌋ ≤ (2 : ℤ) ^ D) ↔
      Real.logb 2 ((max (qMax - ⌊α⌋) (1 + ⌊α⌋ - qMin) : ℤ) : ℝ) ≤ (D : ℝ) := by
  rw [bitWidth_cover_iff]
  have hposR : (0 : ℝ) < ((max (qMax - ⌊α⌋) (1 + ⌊α⌋ - qMin) : ℤ) : ℝ) := by
    exact_mod_cast hpos
  rw [Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hposR, Real.rpow_natCast]
  exact_mod_cast Iff.rfl

/-- Counterexample showing that the literal `min` in Eq. (12) (`main.tex:293`) fails to cover the
domain `[q_min - ⌊α⌋, q_max - ⌊α⌋]`: for `q_min = 0, q_max = 8, α = 3/2`, the literal `min`
formula yields `D = log₂(min(7, 2)) = 1`, which cannot represent `q_int = 8` (`8 - ⌊3/2⌋ = 7 > 2`).
-/
theorem eq12_min_counterexample :
    let qMin : ℤ := 0
    let qMax : ℤ := 8
    let α : ℝ := 3 / 2
    let D : ℕ := 1
    Real.logb 2 ((min (qMax - ⌊α⌋) (1 + ⌊α⌋ - qMin) : ℤ) : ℝ) = (D : ℝ) ∧
      ¬ ∃ z : Fin (D + 1) → Bool, signedBinaryVal D z = qMax - ⌊α⌋ := by
  have hfl : ⌊(3 / 2 : ℝ)⌋ = 1 := by
    rw [Int.floor_eq_iff]
    norm_num
  refine ⟨?_, ?_⟩
  · simp [hfl]
  · rintro ⟨z, hz⟩
    have hhi := (signedBinaryVal_range 1 z).2
    rw [hz, hfl] at hhi
    norm_num at hhi

/-! ### Full ReLU-expansion QUBO reformulation (Eqs. (8), (9), (14), `main.tex:213-332`) -/

/-- ReLU-expanded target approximation from Eq. (8) (`main.tex:213-217`):
`∑_{k=1}^K c_k f̂(q_k(x))`. -/
def reluApproxTarget {ι : Type*} {K M : ℕ} (hM : 0 < M)
    (c : Fin K → ℝ) (a : Fin M → ℝ) (b₀ : ℝ) (α : Fin (M + 1) → ℝ)
    (q : Fin K → (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  ∑ k : Fin K, c k * reluExpansionEval hM a b₀ α (q k x)

/-- Effective ReLU coefficient `c_k (a_m - a_{m-1})` for `(k, m)` in Eqs. (8)–(14). -/
def reluCoeff {K M : ℕ} (c : Fin K → ℝ) (a : Fin M → ℝ) (k : Fin K) (m : Fin M) : ℝ :=
  c k * (extSlope a m.succ - extSlope a m.castSucc)

/-- Formula for `reluCoeff c a k m`. -/
theorem reluCoeff_eq {K M : ℕ} (c : Fin K → ℝ) (a : Fin M → ℝ) (k : Fin K) (m : Fin M) :
    reluCoeff c a k m = c k * (extSlope a m.succ - extSlope a m.castSucc) := by rfl

/-- Expanded linear-plus-ReLU decomposition of `reluApproxTarget` (Eq. (8), `main.tex:216`). -/
theorem reluApproxTarget_eq_sum_relu {ι : Type*} {K M : ℕ} (hM : 0 < M)
    (c : Fin K → ℝ) (a : Fin M → ℝ) (b₀ : ℝ) (α : Fin (M + 1) → ℝ)
    (q : Fin K → (ι → Bool) → ℝ) (x : ι → Bool) :
    reluApproxTarget hM c a b₀ α q x - ∑ k : Fin K, c k * b₀ =
      ∑ k : Fin K, c k * a ⟨0, hM⟩ * q k x +
        ∑ p : Fin K × Fin M, reluCoeff c a p.1 p.2 * relu (q p.1 x - α p.2.succ) := by
  unfold reluApproxTarget reluExpansionEval reluCoeff
  rw [Fintype.sum_prod_type]
  have hrew : ∀ k : Fin K,
      c k * (a ⟨0, hM⟩ * q k x + b₀ +
        ∑ m : Fin M, (extSlope a m.succ - extSlope a m.castSucc) * relu (q k x - α m.succ)) =
      c k * b₀ + c k * a ⟨0, hM⟩ * q k x +
        ∑ m : Fin M, c k * (extSlope a m.succ - extSlope a m.castSucc) *
          relu (q k x - α m.succ) := by
    intro k
    rw [mul_add, mul_add, Finset.mul_sum]
    have hmul : ∀ m : Fin M,
        c k * ((extSlope a m.succ - extSlope a m.castSucc) * relu (q k x - α m.succ)) =
        c k * (extSlope a m.succ - extSlope a m.castSucc) * relu (q k x - α m.succ) := by
      intro m; ring
    simp only [hmul]
    ring
  simp only [hrew, Finset.sum_add_distrib]
  ring

/-- Inner variational identity for Eq. (9) (`main.tex:219-225`): replacing each `R(q_k(x) - α_m)`
by `max_{t ∈ [0, 1]} t (q_k(x) - α_m)` (or `max_{t ∈ {0, 1}} t (q_k(x) - α_m)` by Eq. (15))
preserves `reluApproxTarget` up to the omitted constant `∑ k, c_k b_0`. -/
theorem reluApproxTarget_eq_sSup_inner {ι : Type*} {K M : ℕ} (hM : 0 < M)
    (c : Fin K → ℝ) (a : Fin M → ℝ) (b₀ : ℝ) (α : Fin (M + 1) → ℝ)
    (q : Fin K → (ι → Bool) → ℝ) (x : ι → Bool) :
    reluApproxTarget hM c a b₀ α q x - ∑ k : Fin K, c k * b₀ =
      ∑ k : Fin K, c k * a ⟨0, hM⟩ * q k x +
        ∑ p : Fin K × Fin M,
          reluCoeff c a p.1 p.2 *
            sSup ((fun t : ℝ ↦ t * (q p.1 x - α p.2.succ)) '' Set.Icc 0 1) := by
  rw [reluApproxTarget_eq_sum_relu]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← relu_eq_sSup_unitInterval]

/-- Scaled QUBO objective of the ReLU-expansion method (Eq. (14), `main.tex:312-319`), where
`q_k(x) = A_k * q_{k,int}(x)` with `A_k > 0` (`A_k = 1` recovers Eq. (14) verbatim):
positive-coefficient terms `(k, m) ∈ Δ_p` use binary dual variables `t_{k,m} ∈ {0, 1}` (Eq. (15)),
and non-positive-coefficient terms `(k, m) ∈ Δ_n` use signed binarization `z_{k,m,0..D}` (Eqs. (11),
(13)) with quadratic penalty `λ_{k,m}`. -/
noncomputable def reluQuboObjScaled {ι : Type*} {K M D : ℕ} (hM : 0 < M)
    (c : Fin K → ℝ) (a : Fin M → ℝ) (α : Fin (M + 1) → ℝ)
    (A : Fin K → ℝ) (qInt : Fin K → (ι → Bool) → ℤ)
    (lam : Fin K → Fin M → ℝ)
    (x : ι → Bool)
    (t : { p : Fin K × Fin M // 0 < reluCoeff c a p.1 p.2 } → Bool)
    (z : { p : Fin K × Fin M // reluCoeff c a p.1 p.2 ≤ 0 } → Fin (D + 1) → Bool) : ℝ :=
  ∑ k : Fin K, c k * a ⟨0, hM⟩ * (A k * (qInt k x : ℝ)) +
    ∑ p : { p : Fin K × Fin M // 0 < reluCoeff c a p.1 p.2 },
      reluCoeff c a p.1.1 p.1.2 * bitVal ℝ (t p) *
        (A p.1.1 * (qInt p.1.1 x : ℝ) - α p.1.2.succ) +
    ∑ p : { p : Fin K × Fin M // reluCoeff c a p.1 p.2 ≤ 0 },
      (reluCoeff c a p.1.1 p.1.2 * bitVal ℝ (z p (Fin.last D)) *
          (A p.1.1 * (qInt p.1.1 x : ℝ) - α p.1.2.succ) -
        lam p.1.1 p.1.2 *
          (((qInt p.1.1 x - ⌊α p.1.2.succ / A p.1.1⌋ -
            signedBinaryVal D (z p) : ℤ) : ℝ)) ^ 2)

/-- Literal `A_k = 1` specialization of Eq. (14) (`main.tex:312-319`). -/
noncomputable def reluQuboObj {ι : Type*} {K M D : ℕ} (hM : 0 < M)
    (c : Fin K → ℝ) (a : Fin M → ℝ) (α : Fin (M + 1) → ℝ)
    (qInt : Fin K → (ι → Bool) → ℤ) (lam : Fin K → Fin M → ℝ)
    (x : ι → Bool)
    (t : { p : Fin K × Fin M // 0 < reluCoeff c a p.1 p.2 } → Bool)
    (z : { p : Fin K × Fin M // reluCoeff c a p.1 p.2 ≤ 0 } → Fin (D + 1) → Bool) : ℝ :=
  reluQuboObjScaled hM c a α (fun _ ↦ 1) qInt lam x t z

private theorem neg_relu_penalized_le {D : ℕ} {w A α lam : ℝ} {qInt : ℤ}
    (hA : 0 < A)
    (hlam : |w * (A * (qInt : ℝ) - α)| ≤ lam)
    (z : Fin (D + 1) → Bool) :
    w * bitVal ℝ (z (Fin.last D)) * (A * (qInt : ℝ) - α) -
      lam * (((qInt - ⌊α / A⌋ - signedBinaryVal D z : ℤ) : ℝ)) ^ 2 ≤
      w * relu (A * (qInt : ℝ) - α) := by
  have hq_rew : A * (qInt : ℝ) - α = A * ((qInt : ℝ) - α / A) := by
    field_simp [hA.ne']
  by_cases hbin : qInt - ⌊α / A⌋ = signedBinaryVal D z
  · have hzero : qInt - ⌊α / A⌋ - signedBinaryVal D z = 0 := sub_eq_zero.mpr hbin
    rw [hzero, Int.cast_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, hq_rew,
      relu_eq_msb_mul_of_binarization hA hbin]
    ring_nf
    exact le_rfl
  · have hne : qInt - ⌊α / A⌋ - signedBinaryVal D z ≠ 0 := sub_ne_zero.mpr hbin
    have habs_int : (1 : ℤ) ≤ |qInt - ⌊α / A⌋ - signedBinaryVal D z| :=
      Int.one_le_abs hne
    have hsq_ge : (1 : ℝ) ≤ (((qInt - ⌊α / A⌋ - signedBinaryVal D z : ℤ) : ℝ)) ^ 2 := by
      have habsR : (1 : ℝ) ≤ |((qInt - ⌊α / A⌋ - signedBinaryVal D z : ℤ) : ℝ)| := by
        exact_mod_cast habs_int
      nlinarith [sq_abs ((qInt - ⌊α / A⌋ - signedBinaryVal D z : ℤ) : ℝ)]
    have hlam0 : 0 ≤ lam := le_trans (abs_nonneg _) hlam
    have hpen : lam ≤ lam * (((qInt - ⌊α / A⌋ - signedBinaryVal D z : ℤ) : ℝ)) ^ 2 := by
      nlinarith
    have hdiff_le : w * bitVal ℝ (z (Fin.last D)) * (A * (qInt : ℝ) - α) -
        w * relu (A * (qInt : ℝ) - α) ≤ |w * (A * (qInt : ℝ) - α)| := by
      have hcases : ∀ b : Bool,
          w * bitVal ℝ b * (A * (qInt : ℝ) - α) - w * relu (A * (qInt : ℝ) - α) ≤
            |w * (A * (qInt : ℝ) - α)| := by
        intro b
        by_cases hq : 0 ≤ A * (qInt : ℝ) - α
        · rw [relu_of_nonneg hq]
          cases b
          · simp only [bitVal_false, mul_zero, zero_mul, zero_sub]
            exact neg_le_abs _
          · simp only [bitVal_true, mul_one, sub_self]
            exact abs_nonneg _
        · rw [relu_of_nonpos (le_of_not_ge hq)]
          cases b
          · simp only [bitVal_false, mul_zero, zero_mul, sub_self]
            exact abs_nonneg _
          · simp only [bitVal_true, mul_one, mul_zero, sub_zero]
            exact le_abs_self _
      exact hcases (z (Fin.last D))
    linarith

/-- Inner maximization exactness of Eq. (14) (`main.tex:312-319`): for fixed `x`, maximizing
`reluQuboObjScaled` over `(t, z)` recovers `reluApproxTarget x - ∑ k, c_k b_0`. -/
theorem isGreatest_reluQuboObjScaled_fixed {ι : Type*} {K M D : ℕ} (hM : 0 < M)
    (c : Fin K → ℝ) (a : Fin M → ℝ) (b₀ : ℝ) (α : Fin (M + 1) → ℝ)
    (A : Fin K → ℝ) (qInt : Fin K → (ι → Bool) → ℤ)
    (lam : Fin K → Fin M → ℝ) (x : ι → Bool)
    (hA : ∀ k : Fin K, 0 < A k)
    (hcover : ∀ k : Fin K, ∀ m : Fin M, reluCoeff c a k m ≤ 0 →
      1 - (2 : ℤ) ^ D ≤ qInt k x - ⌊α m.succ / A k⌋ ∧
        qInt k x - ⌊α m.succ / A k⌋ ≤ (2 : ℤ) ^ D)
    (hlam : ∀ k : Fin K, ∀ m : Fin M, reluCoeff c a k m ≤ 0 →
      |reluCoeff c a k m * (A k * (qInt k x : ℝ) - α m.succ)| ≤ lam k m) :
    IsGreatest
      (Set.range fun p :
        ({ p : Fin K × Fin M // 0 < reluCoeff c a p.1 p.2 } → Bool) ×
        ({ p : Fin K × Fin M // reluCoeff c a p.1 p.2 ≤ 0 } → Fin (D + 1) → Bool) ↦
        reluQuboObjScaled hM c a α A qInt lam x p.1 p.2)
      (reluApproxTarget hM c a b₀ α (fun k y ↦ A k * (qInt k y : ℝ)) x -
        ∑ k : Fin K, c k * b₀) := by
  have hpart : ∀ g : Fin K × Fin M → ℝ,
      ∑ p : Fin K × Fin M, g p =
        ∑ p : { p : Fin K × Fin M // 0 < reluCoeff c a p.1 p.2 }, g p.1 +
        ∑ p : { p : Fin K × Fin M // reluCoeff c a p.1 p.2 ≤ 0 }, g p.1 := by
    intro g
    classical
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun p : Fin K × Fin M ↦ 0 < reluCoeff c a p.1 p.2)]
    congr 1
    · exact Finset.sum_subtype
        (Finset.univ.filter fun p : Fin K × Fin M ↦ 0 < reluCoeff c a p.1 p.2)
        (p := fun p : Fin K × Fin M ↦ 0 < reluCoeff c a p.1 p.2)
        (fun p ↦ by simp) g
    · have hnot : Finset.univ.filter (fun p : Fin K × Fin M ↦ ¬ 0 < reluCoeff c a p.1 p.2) =
          Finset.univ.filter (fun p : Fin K × Fin M ↦ reluCoeff c a p.1 p.2 ≤ 0) := by
        ext p; simp [not_lt]
      rw [hnot]
      exact Finset.sum_subtype
        (Finset.univ.filter fun p : Fin K × Fin M ↦ reluCoeff c a p.1 p.2 ≤ 0)
        (p := fun p : Fin K × Fin M ↦ reluCoeff c a p.1 p.2 ≤ 0)
        (fun p ↦ by simp) g
  rw [reluApproxTarget_eq_sum_relu, hpart, ← add_assoc]
  constructor
  · let tStar : { p : Fin K × Fin M // 0 < reluCoeff c a p.1 p.2 } → Bool :=
      fun p ↦ decide (0 ≤ A p.1.1 * (qInt p.1.1 x : ℝ) - α p.1.2.succ)
    have hzExists : ∀ p : { p : Fin K × Fin M // reluCoeff c a p.1 p.2 ≤ 0 },
        ∃ z : Fin (D + 1) → Bool,
          signedBinaryVal D z = qInt p.1.1 x - ⌊α p.1.2.succ / A p.1.1⌋ := by
      intro p
      obtain ⟨hlo, hhi⟩ := hcover p.1.1 p.1.2 p.2
      exact (existsUnique_signedBinaryVal D hlo hhi).exists
    choose zStar hzStar using hzExists
    refine ⟨(tStar, zStar), ?_⟩
    dsimp only
    unfold reluQuboObjScaled
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp only [tStar]
      by_cases hq : 0 ≤ A p.1.1 * (qInt p.1.1 x : ℝ) - α p.1.2.succ
      · simp [hq, bitVal, relu_of_nonneg hq]
      · simp [hq, bitVal, relu_of_nonpos (le_of_not_ge hq)]
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hbin : qInt p.1.1 x - ⌊α p.1.2.succ / A p.1.1⌋ = signedBinaryVal D (zStar p) :=
        (hzStar p).symm
      have hzero : qInt p.1.1 x - ⌊α p.1.2.succ / A p.1.1⌋ - signedBinaryVal D (zStar p) = 0 :=
        sub_eq_zero.mpr hbin
      have hq_rew : A p.1.1 * (qInt p.1.1 x : ℝ) - α p.1.2.succ =
          A p.1.1 * ((qInt p.1.1 x : ℝ) - α p.1.2.succ / A p.1.1) := by
        field_simp [(hA p.1.1).ne']
      rw [hzero, Int.cast_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, hq_rew,
        relu_eq_msb_mul_of_binarization (hA p.1.1) hbin]
      ring
  · rintro _ ⟨⟨t, z⟩, rfl⟩
    dsimp only
    unfold reluQuboObjScaled
    refine add_le_add (add_le_add le_rfl (Finset.sum_le_sum fun p _ ↦ ?_))
      (Finset.sum_le_sum fun p _ ↦ ?_)
    · have hpos := p.2
      have hle : bitVal ℝ (t p) * (A p.1.1 * (qInt p.1.1 x : ℝ) - α p.1.2.succ) ≤
          relu (A p.1.1 * (qInt p.1.1 x : ℝ) - α p.1.2.succ) :=
        (isGreatest_bool_mul_relu _).2 ⟨t p, rfl⟩
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hle hpos.le
    · exact neg_relu_penalized_le (hA p.1.1) (hlam p.1.1 p.1.2 p.2) (z p)

/-- Global maximization equivalence of Eq. (14) (`main.tex:312-319`): maximizing
`reluQuboObjScaled` jointly over `(x, t, z)` attains the exact maximum of
`reluApproxTarget x - ∑ k, c_k b_0`. -/
theorem isGreatest_reluQuboObjScaled_iff {ι : Type*} {K M D : ℕ} (hM : 0 < M)
    (c : Fin K → ℝ) (a : Fin M → ℝ) (b₀ : ℝ) (α : Fin (M + 1) → ℝ)
    (A : Fin K → ℝ) (qInt : Fin K → (ι → Bool) → ℤ)
    (lam : Fin K → Fin M → ℝ)
    (hA : ∀ k : Fin K, 0 < A k)
    (hcover : ∀ x : ι → Bool, ∀ k : Fin K, ∀ m : Fin M, reluCoeff c a k m ≤ 0 →
      1 - (2 : ℤ) ^ D ≤ qInt k x - ⌊α m.succ / A k⌋ ∧
        qInt k x - ⌊α m.succ / A k⌋ ≤ (2 : ℤ) ^ D)
    (hlam : ∀ x : ι → Bool, ∀ k : Fin K, ∀ m : Fin M, reluCoeff c a k m ≤ 0 →
      |reluCoeff c a k m * (A k * (qInt k x : ℝ) - α m.succ)| ≤ lam k m)
    (v : ℝ) :
    IsGreatest
      (Set.range fun x : ι → Bool ↦
        reluApproxTarget hM c a b₀ α (fun k y ↦ A k * (qInt k y : ℝ)) x -
          ∑ k : Fin K, c k * b₀) v ↔
    IsGreatest
      (Set.range fun p :
        (ι → Bool) ×
        ({ p : Fin K × Fin M // 0 < reluCoeff c a p.1 p.2 } → Bool) ×
        ({ p : Fin K × Fin M // reluCoeff c a p.1 p.2 ≤ 0 } → Fin (D + 1) → Bool) ↦
        reluQuboObjScaled hM c a α A qInt lam p.1 p.2.1 p.2.2) v := by
  have hinner : ∀ x : ι → Bool,
      IsGreatest
        (Set.range fun p :
          ({ p : Fin K × Fin M // 0 < reluCoeff c a p.1 p.2 } → Bool) ×
          ({ p : Fin K × Fin M // reluCoeff c a p.1 p.2 ≤ 0 } → Fin (D + 1) → Bool) ↦
          reluQuboObjScaled hM c a α A qInt lam x p.1 p.2)
        (reluApproxTarget hM c a b₀ α (fun k y ↦ A k * (qInt k y : ℝ)) x -
          ∑ k : Fin K, c k * b₀) :=
    fun x ↦ isGreatest_reluQuboObjScaled_fixed hM c a b₀ α A qInt lam x hA (hcover x) (hlam x)
  constructor
  · rintro ⟨⟨x₀, rfl⟩, hupper⟩
    obtain ⟨⟨t₀, z₀⟩, htz⟩ := (hinner x₀).1
    refine ⟨⟨(x₀, t₀, z₀), htz⟩, ?_⟩
    rintro _ ⟨⟨x, t, z⟩, rfl⟩
    exact ((hinner x).2 ⟨(t, z), rfl⟩).trans (hupper ⟨x, rfl⟩)
  · rintro ⟨⟨⟨x₀, t₀, z₀⟩, rfl⟩, hupper⟩
    have hle := (hinner x₀).2 ⟨(t₀, z₀), rfl⟩
    obtain ⟨⟨t₁, z₁⟩, htz₁⟩ := (hinner x₀).1
    have hge :
        reluApproxTarget hM c a b₀ α (fun k y ↦ A k * (qInt k y : ℝ)) x₀ -
          ∑ k : Fin K, c k * b₀ ≤
        reluQuboObjScaled hM c a α A qInt lam x₀ t₀ z₀ := by
      rw [← htz₁]
      exact hupper ⟨(x₀, t₁, z₁), rfl⟩
    refine ⟨⟨x₀, le_antisymm hge hle⟩, ?_⟩
    rintro _ ⟨x, rfl⟩
    dsimp only
    obtain ⟨⟨t, z⟩, htz⟩ := (hinner x).1
    dsimp only at htz
    rw [← htz]
    exact hupper ⟨(x, t, z), rfl⟩

/-- Whenever every integer map `x ↦ (qInt k x : ℝ)` is affine (`lowDegree ℝ ι 1`), the full
ReLU-expansion objective Eq. (14) is a genuine QUBO (`lowDegree 2`) on the combined binary
variables `(x, t, z)` (`main.tex:321-322`). -/
theorem reluQuboObjScaled_mem_lowDegree_two {ι : Type*} {K M D : ℕ} (hM : 0 < M)
    (c : Fin K → ℝ) (a : Fin M → ℝ) (α : Fin (M + 1) → ℝ)
    (A : Fin K → ℝ) (qInt : Fin K → (ι → Bool) → ℤ)
    (lam : Fin K → Fin M → ℝ)
    (hq : ∀ k : Fin K, (fun x : ι → Bool ↦ (qInt k x : ℝ)) ∈ lowDegree ℝ ι 1) :
    let Δp := { p : Fin K × Fin M // 0 < reluCoeff c a p.1 p.2 }
    let Δn := { p : Fin K × Fin M // reluCoeff c a p.1 p.2 ≤ 0 }
    (fun s : (ι ⊕ Δp ⊕ (Δn × Fin (D + 1))) → Bool ↦
      reluQuboObjScaled hM c a α A qInt lam
        (fun i ↦ s (Sum.inl i))
        (fun p ↦ s (Sum.inr (Sum.inl p)))
        (fun p j ↦ s (Sum.inr (Sum.inr (p, j))))) ∈
      lowDegree ℝ (ι ⊕ Δp ⊕ (Δn × Fin (D + 1))) 2 := by
  intro Δp Δn
  let V := ι ⊕ Δp ⊕ (Δn × Fin (D + 1))
  have hqIntPull : ∀ k : Fin K,
      (fun s : V → Bool ↦ (qInt k (fun i ↦ s (Sum.inl i)) : ℝ)) ∈ lowDegree ℝ V 1 :=
    fun k ↦ comp_reindex_mem_lowDegree (hq k) Sum.inl
  have hqPull : ∀ k : Fin K,
      (fun s : V → Bool ↦ A k * (qInt k (fun i ↦ s (Sum.inl i)) : ℝ)) ∈ lowDegree ℝ V 1 :=
    fun k ↦ (lowDegree ℝ V 1).smul_mem (A k) (hqIntPull k)
  have hpart1 : (fun s : V → Bool ↦
      ∑ k : Fin K, c k * a ⟨0, hM⟩ * (A k * (qInt k (fun i ↦ s (Sum.inl i)) : ℝ))) ∈
      lowDegree ℝ V 2 := by
    refine lowDegree_mono (by decide : 1 ≤ 2) ?_
    refine finset_sum_mem_lowDegree (Finset.univ : Finset (Fin K)) _ fun k _ ↦ ?_
    exact (lowDegree ℝ V 1).smul_mem (c k * a ⟨0, hM⟩) (hqPull k)
  have hpart2 : (fun s : V → Bool ↦
      ∑ p : Δp, reluCoeff c a p.1.1 p.1.2 * bitVal ℝ (s (Sum.inr (Sum.inl p))) *
        (A p.1.1 * (qInt p.1.1 (fun i ↦ s (Sum.inl i)) : ℝ) - α p.1.2.succ)) ∈
      lowDegree ℝ V 2 := by
    refine finset_sum_mem_lowDegree (Finset.univ : Finset Δp) _ fun p _ ↦ ?_
    have hdiff : (fun s : V → Bool ↦
        A p.1.1 * (qInt p.1.1 (fun i ↦ s (Sum.inl i)) : ℝ) - α p.1.2.succ) ∈
        lowDegree ℝ V 1 :=
      (lowDegree ℝ V 1).sub_mem (hqPull p.1.1) (const_mem_lowDegree (R := ℝ) 1 (α p.1.2.succ))
    have ht : (fun s : V → Bool ↦ bitVal ℝ (s (Sum.inr (Sum.inl p)))) ∈ lowDegree ℝ V 1 :=
      bitVal_mem_lowDegree (R := ℝ) (Sum.inr (Sum.inl p))
    have hsmul := (lowDegree ℝ V 2).smul_mem (reluCoeff c a p.1.1 p.1.2)
      (mul_mem_lowDegree_two ht hdiff)
    have heq : (fun s : V → Bool ↦
        reluCoeff c a p.1.1 p.1.2 * bitVal ℝ (s (Sum.inr (Sum.inl p))) *
          (A p.1.1 * (qInt p.1.1 (fun i ↦ s (Sum.inl i)) : ℝ) - α p.1.2.succ)) =
        reluCoeff c a p.1.1 p.1.2 •
          (fun s : V → Bool ↦ bitVal ℝ (s (Sum.inr (Sum.inl p))) *
            (A p.1.1 * (qInt p.1.1 (fun i ↦ s (Sum.inl i)) : ℝ) - α p.1.2.succ)) := by
      ext s
      simp [mul_assoc]
    rw [heq]
    exact hsmul
  have hpart3 : (fun s : V → Bool ↦
      ∑ p : Δn,
        (reluCoeff c a p.1.1 p.1.2 * bitVal ℝ (s (Sum.inr (Sum.inr (p, Fin.last D)))) *
            (A p.1.1 * (qInt p.1.1 (fun i ↦ s (Sum.inl i)) : ℝ) - α p.1.2.succ) -
          lam p.1.1 p.1.2 *
            (((qInt p.1.1 (fun i ↦ s (Sum.inl i)) - ⌊α p.1.2.succ / A p.1.1⌋ -
              signedBinaryVal D (fun j ↦ s (Sum.inr (Sum.inr (p, j)))) : ℤ) : ℝ)) ^ 2)) ∈
      lowDegree ℝ V 2 := by
    refine finset_sum_mem_lowDegree (Finset.univ : Finset Δn) _ fun p _ ↦ ?_
    have hdiff : (fun s : V → Bool ↦
        A p.1.1 * (qInt p.1.1 (fun i ↦ s (Sum.inl i)) : ℝ) - α p.1.2.succ) ∈
        lowDegree ℝ V 1 :=
      (lowDegree ℝ V 1).sub_mem (hqPull p.1.1) (const_mem_lowDegree (R := ℝ) 1 (α p.1.2.succ))
    have hmsb : (fun s : V → Bool ↦ bitVal ℝ (s (Sum.inr (Sum.inr (p, Fin.last D))))) ∈
        lowDegree ℝ V 1 :=
      bitVal_mem_lowDegree (R := ℝ) (Sum.inr (Sum.inr (p, Fin.last D)))
    have hterm1 : (fun s : V → Bool ↦
        reluCoeff c a p.1.1 p.1.2 * bitVal ℝ (s (Sum.inr (Sum.inr (p, Fin.last D)))) *
          (A p.1.1 * (qInt p.1.1 (fun i ↦ s (Sum.inl i)) : ℝ) - α p.1.2.succ)) ∈
        lowDegree ℝ V 2 := by
      have hsmul := (lowDegree ℝ V 2).smul_mem (reluCoeff c a p.1.1 p.1.2)
        (mul_mem_lowDegree_two hmsb hdiff)
      have heq : (fun s : V → Bool ↦
          reluCoeff c a p.1.1 p.1.2 * bitVal ℝ (s (Sum.inr (Sum.inr (p, Fin.last D)))) *
            (A p.1.1 * (qInt p.1.1 (fun i ↦ s (Sum.inl i)) : ℝ) - α p.1.2.succ)) =
          reluCoeff c a p.1.1 p.1.2 •
            (fun s : V → Bool ↦ bitVal ℝ (s (Sum.inr (Sum.inr (p, Fin.last D)))) *
              (A p.1.1 * (qInt p.1.1 (fun i ↦ s (Sum.inl i)) : ℝ) - α p.1.2.succ)) := by
        ext s
        simp [mul_assoc]
      rw [heq]
      exact hsmul
    have hbinAff : (fun s : V → Bool ↦
        (signedBinaryVal D (fun j ↦ s (Sum.inr (Sum.inr (p, j)))) : ℝ)) ∈
        lowDegree ℝ V 1 := by
      have hsum : (fun s : V → Bool ↦
          ∑ j : Fin (D + 1), (2 : ℝ) ^ j.1 * bitVal ℝ (s (Sum.inr (Sum.inr (p, j))))) ∈
          lowDegree ℝ V 1 := by
        refine finset_sum_mem_lowDegree (Finset.univ : Finset (Fin (D + 1))) _ fun j _ ↦ ?_
        exact (lowDegree ℝ V 1).smul_mem ((2 : ℝ) ^ j.1)
          (bitVal_mem_lowDegree (R := ℝ) (Sum.inr (Sum.inr (p, j))))
      have hadd := (lowDegree ℝ V 1).add_mem
        (const_mem_lowDegree (R := ℝ) 1 (1 - (2 : ℝ) ^ D)) hsum
      have heq : (fun s : V → Bool ↦
          (signedBinaryVal D (fun j ↦ s (Sum.inr (Sum.inr (p, j)))) : ℝ)) =
          (fun _ : V → Bool ↦ 1 - (2 : ℝ) ^ D) +
            (fun s : V → Bool ↦
              ∑ j : Fin (D + 1), (2 : ℝ) ^ j.1 * bitVal ℝ (s (Sum.inr (Sum.inr (p, j))))) := by
        ext s
        simp only [signedBinaryVal, Int.cast_add, Int.cast_sub, Int.cast_one, Int.cast_pow,
          Int.cast_ofNat, Int.cast_sum, Int.cast_mul, Pi.add_apply]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        cases s (Sum.inr (Sum.inr (p, j))) <;> simp [bitVal]
      rw [heq]
      exact hadd
    have hresAff : (fun s : V → Bool ↦
        (((qInt p.1.1 (fun i ↦ s (Sum.inl i)) - ⌊α p.1.2.succ / A p.1.1⌋ -
          signedBinaryVal D (fun j ↦ s (Sum.inr (Sum.inr (p, j)))) : ℤ) : ℝ))) ∈
        lowDegree ℝ V 1 := by
      have hsub := (lowDegree ℝ V 1).sub_mem
        ((lowDegree ℝ V 1).sub_mem (hqIntPull p.1.1)
          (const_mem_lowDegree (R := ℝ) 1 (⌊α p.1.2.succ / A p.1.1⌋ : ℝ))) hbinAff
      have heq : (fun s : V → Bool ↦
          (((qInt p.1.1 (fun i ↦ s (Sum.inl i)) - ⌊α p.1.2.succ / A p.1.1⌋ -
            signedBinaryVal D (fun j ↦ s (Sum.inr (Sum.inr (p, j)))) : ℤ) : ℝ))) =
          ((fun s : V → Bool ↦ (qInt p.1.1 (fun i ↦ s (Sum.inl i)) : ℝ)) -
            (fun _ : V → Bool ↦ (⌊α p.1.2.succ / A p.1.1⌋ : ℝ))) -
            (fun s : V → Bool ↦
              (signedBinaryVal D (fun j ↦ s (Sum.inr (Sum.inr (p, j)))) : ℝ)) := by
        ext s
        simp [Int.cast_sub]
      rw [heq]
      exact hsub
    have hterm2 : (fun s : V → Bool ↦
        lam p.1.1 p.1.2 *
          (((qInt p.1.1 (fun i ↦ s (Sum.inl i)) - ⌊α p.1.2.succ / A p.1.1⌋ -
            signedBinaryVal D (fun j ↦ s (Sum.inr (Sum.inr (p, j)))) : ℤ) : ℝ)) ^ 2) ∈
        lowDegree ℝ V 2 :=
      (lowDegree ℝ V 2).smul_mem (lam p.1.1 p.1.2) (sq_mem_lowDegree_two hresAff)
    exact (lowDegree ℝ V 2).sub_mem hterm1 hterm2
  exact (lowDegree ℝ V 2).add_mem ((lowDegree ℝ V 2).add_mem hpart1 hpart2) hpart3

end Papers.arxiv_2506_08448
