module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanyu Cheng, Liangqi Cheng, Xiwen Bai,
   "Dynamic Carbon Intensity Indicator (CII) Management in Stochastic Tramp Shipping Market",
   arXiv:2511.14471, https://arxiv.org/abs/2511.14471v1, DOI:
   https://doi.org/10.1016/j.tra.2026.105059. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.CycleCount
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Fintype.List
public import Mathlib.Data.List.Cycle
public import Mathlib.Data.List.Rotate
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cyclic Multi-Lane Route Carrier and Combinatorial Enumeration

Formalization in Lean with standard axioms of the directed cyclic trade-lane route carrier and
route-space enumeration formulas (Section 5) from Hanyu Cheng, Liangqi
Cheng, and Xiwen Bai, *Dynamic Carbon Intensity Indicator (CII) Management in Stochastic Tramp
Shipping Market* (`arXiv:2511.14471v1`, `Arxiv_Draft.tex`).

The route carrier `CyclicRoute` is defined directly on Mathlib's canonical `Cycle` quotient
(`Mathlib.Data.List.Cycle`), and the exact cycle enumeration and polynomial-growth asymptotics are
recalled from `PaperLib.Combinatorics.Enumerative.CycleCount`.

## Main declarations

- **Cyclic multi-lane route carrier** (on `Cycle N`):
  - `Papers.arxiv_2511_14471.CyclicRoute`, `Papers.arxiv_2511_14471.CyclicRoute.mk`,
    `Papers.arxiv_2511_14471.CyclicRoute.mk_def`,
    `Papers.arxiv_2511_14471.CyclicRoute.mk_eq_mk`,
    `Papers.arxiv_2511_14471.CyclicRoute.instDecidableEq`,
    `Papers.arxiv_2511_14471.CyclicRoute.instFintype`,
    `Papers.arxiv_2511_14471.CyclicRoute.length`,
    `Papers.arxiv_2511_14471.CyclicRoute.one_le_length`,
    `Papers.arxiv_2511_14471.CyclicRoute.length_le_card`,
    `Papers.arxiv_2511_14471.CyclicRoute.lanes`,
    `Papers.arxiv_2511_14471.CyclicRoute.lanes_nonempty`,
    `Papers.arxiv_2511_14471.CyclicRoute.card_lanes`.
- **Combinatorial route enumeration**
  (recalled from `PaperLib.Combinatorics.Enumerative.CycleCount`):
  - `Papers.arxiv_2511_14471.card_cyclicRoute_with_lanes`,
    `Papers.arxiv_2511_14471.card_cyclicRoute_length_eq`,
    `Papers.arxiv_2511_14471.card_cyclicRoute_length_le`,
    `Papers.arxiv_2511_14471.card_cyclicRoute_six_eq_415`.
- **Asymptotic growth of route space**:
  - `Papers.arxiv_2511_14471.cyclicRouteCount`,
    `Papers.arxiv_2511_14471.card_cyclicRoute_length_le_eq_cyclicRouteCount`,
    `Papers.arxiv_2511_14471.isBigO_cyclicRouteCount_upper`,
    `Papers.arxiv_2511_14471.isBigO_cyclicRouteCount`,
    `Papers.arxiv_2511_14471.isTheta_cyclicRouteCount`,
    `Papers.arxiv_2511_14471.isBigO_cyclicRouteCount_pow`,
    `Papers.arxiv_2511_14471.isTheta_cyclicRouteCount_pow`.

## Source correspondence

Anchored to `Arxiv_Draft.tex` (`arXiv:2511.14471v1`):

- Section 5 (`\label{sec:algorithm}`, `Arxiv_Draft.tex:537`, cyclic route space size, asymptotic
  order, and six-lane oil transportation route count): `Papers.arxiv_2511_14471.CyclicRoute`,
  `Papers.arxiv_2511_14471.card_cyclicRoute_with_lanes`,
  `Papers.arxiv_2511_14471.card_cyclicRoute_length_eq`,
  `Papers.arxiv_2511_14471.card_cyclicRoute_length_le`,
  `Papers.arxiv_2511_14471.card_cyclicRoute_six_eq_415`,
  `Papers.arxiv_2511_14471.cyclicRouteCount`,
  `Papers.arxiv_2511_14471.card_cyclicRoute_length_le_eq_cyclicRouteCount`,
  `Papers.arxiv_2511_14471.isBigO_cyclicRouteCount_upper`,
  `Papers.arxiv_2511_14471.isBigO_cyclicRouteCount`,
  `Papers.arxiv_2511_14471.isTheta_cyclicRouteCount`,
  `Papers.arxiv_2511_14471.isBigO_cyclicRouteCount_pow`,
  `Papers.arxiv_2511_14471.isTheta_cyclicRouteCount_pow`.

## Formalization notes

None.
-/

public section

open scoped BigOperators
open Asymptotics Filter

namespace Papers.arxiv_2511_14471

/-! ### 1. Cyclic Multi-Lane Route Carrier and Combinatorial Enumeration -/

section CyclicRoutes

open scoped Cycle

/-- A directed cyclic multi-lane route over trade lanes `N`, represented as a nonempty
duplicate-free Mathlib `Cycle N` (trade-lane list modulo cyclic rotation). -/
@[expose] def CyclicRoute (N : Type*) : Type _ :=
  { c : Cycle N // c ≠ Cycle.nil ∧ c.Nodup }

/-- Canonical constructor for a `CyclicRoute N` from a nonempty duplicate-free list of trade
lanes. -/
def CyclicRoute.mk {N : Type*} (l : List N) (hne : l ≠ []) (hnd : l.Nodup) : CyclicRoute N :=
  ⟨(l : Cycle N), mt (Cycle.coe_eq_nil l).mp hne, Cycle.nodup_coe_iff.mpr hnd⟩

/-- Definitional unfolding of `CyclicRoute.mk`. -/
theorem CyclicRoute.mk_def {N : Type*} (l : List N) (hne : l ≠ []) (hnd : l.Nodup) :
    CyclicRoute.mk l hne hnd =
      ⟨(l : Cycle N), mt (Cycle.coe_eq_nil l).mp hne, Cycle.nodup_coe_iff.mpr hnd⟩ := by
  rfl

@[simp, grind =]
theorem CyclicRoute.mk_eq_mk {N : Type*} {l₁ l₂ : List N}
    {hne₁ : l₁ ≠ []} {hnd₁ : l₁.Nodup} {hne₂ : l₂ ≠ []} {hnd₂ : l₂.Nodup} :
    CyclicRoute.mk l₁ hne₁ hnd₁ = CyclicRoute.mk l₂ hne₂ hnd₂ ↔ l₁ ~r l₂ := by
  rw [CyclicRoute.mk_def, CyclicRoute.mk_def, ← Cycle.coe_eq_coe]
  exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩

/-- Decidable equality on `CyclicRoute N` over a decidable trade-lane type `N`. -/
instance CyclicRoute.instDecidableEq {N : Type*} [DecidableEq N] :
    DecidableEq (CyclicRoute N) :=
  inferInstanceAs (DecidableEq { c : Cycle N // c ≠ Cycle.nil ∧ c.Nodup })

/-- Finite enumeration of all directed cyclic routes over a finite decidable trade-lane type `N`. -/
instance CyclicRoute.instFintype {N : Type*} [Fintype N] [DecidableEq N] :
    Fintype (CyclicRoute N) :=
  let _inst : Fintype { c : Cycle N // c.Nodup ∧ c ≠ Cycle.nil } :=
    Cycle.instFintypeNodupAnd (fun c ↦ c ≠ Cycle.nil)
  Fintype.ofEquiv { c : Cycle N // c.Nodup ∧ c ≠ Cycle.nil }
    { toFun := fun c ↦ ⟨c.1, c.2.2, c.2.1⟩
      invFun := fun r ↦ ⟨r.1, r.2.2, r.2.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Number of trade lanes traversed in one cycle of `r : CyclicRoute N`. -/
def CyclicRoute.length {N : Type*} (r : CyclicRoute N) : ℕ :=
  r.1.length

/-- Definitional unfolding of `CyclicRoute.length`. -/
theorem CyclicRoute.length_def {N : Type*} (r : CyclicRoute N) :
    r.length = r.1.length := by
  rfl

@[simp, grind =]
theorem CyclicRoute.length_mk {N : Type*} (l : List N) (hne : l ≠ []) (hnd : l.Nodup) :
    (CyclicRoute.mk l hne hnd).length = l.length := by
  rfl

/-- Every cyclic route traverses at least one trade lane. -/
theorem CyclicRoute.one_le_length {N : Type*} (r : CyclicRoute N) : 1 ≤ r.length := by
  rw [CyclicRoute.length_def]
  obtain ⟨c, hne, _⟩ := r
  change 1 ≤ c.length
  induction c using Quotient.inductionOn' with
  | h l =>
    have hl : l ≠ [] := fun h ↦ hne (by simpa using h)
    rw [Cycle.mk''_eq_coe, Cycle.length_coe]
    exact List.length_pos_of_ne_nil hl

/-- Every cyclic route over a finite trade-lane set `N` has length at most `Fintype.card N`. -/
theorem CyclicRoute.length_le_card {N : Type*} [Fintype N] (r : CyclicRoute N) :
    r.length ≤ Fintype.card N := by
  rw [CyclicRoute.length_def]
  obtain ⟨c, _, hnd⟩ := r
  change c.length ≤ Fintype.card N
  induction c using Quotient.inductionOn' with
  | h l =>
    rw [Cycle.mk''_eq_coe, Cycle.nodup_coe_iff] at hnd
    rw [Cycle.mk''_eq_coe, Cycle.length_coe]
    exact hnd.length_le_card

/-- Underlying finite set of trade lanes served by `r : CyclicRoute N`. -/
def CyclicRoute.lanes {N : Type*} [DecidableEq N] (r : CyclicRoute N) : Finset N :=
  r.1.toFinset

/-- Definitional unfolding of `CyclicRoute.lanes`. -/
theorem CyclicRoute.lanes_def {N : Type*} [DecidableEq N] (r : CyclicRoute N) :
    r.lanes = r.1.toFinset := by
  rfl

@[simp, grind =]
theorem CyclicRoute.lanes_mk {N : Type*} [DecidableEq N] (l : List N) (hne : l ≠ [])
    (hnd : l.Nodup) :
    (CyclicRoute.mk l hne hnd).lanes = l.toFinset := by
  rfl

/-- The trade-lane set of any cyclic route is nonempty. -/
theorem CyclicRoute.lanes_nonempty {N : Type*} [DecidableEq N] (r : CyclicRoute N) :
    r.lanes.Nonempty := by
  rw [CyclicRoute.lanes_def, Finset.nonempty_iff_ne_empty, ne_eq, Cycle.toFinset_eq_nil]
  exact r.2.1

/-- Because a cyclic route visits distinct trade lanes, the cardinality of its trade-lane set
equals its cycle length. -/
@[simp, grind =]
theorem CyclicRoute.card_lanes {N : Type*} [DecidableEq N] (r : CyclicRoute N) :
    r.lanes.card = r.length := by
  rw [CyclicRoute.lanes_def, CyclicRoute.length_def]
  obtain ⟨c, _, hnd⟩ := r
  change c.toFinset.card = c.length
  induction c using Quotient.inductionOn' with
  | h l =>
    rw [Cycle.mk''_eq_coe, Cycle.nodup_coe_iff] at hnd
    rw [Cycle.mk''_eq_coe, Cycle.coe_toFinset, Cycle.length_coe]
    exact List.toFinset_card_of_nodup hnd

/-- A nonempty subset `S` of trade lanes supports `(S.card - 1)!` distinct directed cyclic routes
traversing precisely the lanes in `S`. -/
theorem card_cyclicRoute_with_lanes {N : Type*} [Fintype N] [DecidableEq N] {S : Finset N}
    (hS : S.Nonempty) :
    Fintype.card {r : CyclicRoute N // r.lanes = S} = (S.card - 1).factorial := by
  let e : {r : CyclicRoute N // r.lanes = S} ≃ {c : Cycle N // c.Nodup ∧ c.toFinset = S} :=
    { toFun := fun r ↦ ⟨r.1.1, r.1.2.2, by simpa only [CyclicRoute.lanes_def] using r.2⟩
      invFun := fun c ↦
        ⟨⟨c.1, fun hnil ↦ by
            have h0 : S = ∅ := by rw [← c.2.2, hnil, Cycle.nil_toFinset]
            exact hS.ne_empty h0,
          c.2.1⟩, by
          change c.1.toFinset = S
          exact c.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Cycle.card_nodup_toFinset_eq hS]

/-- For `1 ≤ l`, the number of directed cyclic routes of exact length `l` over `N` is
`(Fintype.card N).choose l * (l - 1)!`. -/
theorem card_cyclicRoute_length_eq {N : Type*} [Fintype N] [DecidableEq N] {l : ℕ}
    (hl : 1 ≤ l) :
    Fintype.card {r : CyclicRoute N // r.length = l} =
      (Fintype.card N).choose l * (l - 1).factorial := by
  let e : {r : CyclicRoute N // r.length = l} ≃ {c : Cycle N // c.Nodup ∧ c.length = l} :=
    { toFun := fun r ↦ ⟨r.1.1, r.1.2.2, by simpa only [CyclicRoute.length_def] using r.2⟩
      invFun := fun c ↦
        ⟨⟨c.1, fun hnil ↦ by
            have h0 := c.2.2
            rw [hnil, Cycle.length_nil] at h0
            omega,
          c.2.1⟩, by
          change c.1.length = l
          exact c.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Cycle.card_nodup_length_eq hl]

/-- The number of directed cyclic routes over `N` of length at most `cMax` equals
`∑ l ∈ Finset.Icc 1 cMax, (Fintype.card N).choose l * (l - 1)!`. -/
theorem card_cyclicRoute_length_le {N : Type*} [Fintype N] [DecidableEq N] (cMax : ℕ) :
    Fintype.card {r : CyclicRoute N // r.length ≤ cMax} =
      ∑ l ∈ Finset.Icc 1 cMax, (Fintype.card N).choose l * (l - 1).factorial := by
  let e : {r : CyclicRoute N // r.length ≤ cMax} ≃
      {c : Cycle N // c ≠ Cycle.nil ∧ c.Nodup ∧ c.length ≤ cMax} :=
    { toFun := fun r ↦ ⟨r.1.1, r.1.2.1, r.1.2.2, by simpa only [CyclicRoute.length_def] using r.2⟩
      invFun := fun c ↦
        ⟨⟨c.1, c.2.1, c.2.2.1⟩, by
          change c.1.length ≤ cMax
          exact c.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Cycle.card_nodup_ne_nil_length_le cMax]

/-- Six major oil transportation trade lanes yield `415` directed cyclic routes of length at most
`6` (Section 5, `Arxiv_Draft.tex:537`). -/
theorem card_cyclicRoute_six_eq_415 :
    Fintype.card {r : CyclicRoute (Fin 6) // r.length ≤ 6} = 415 := by
  let e : {r : CyclicRoute (Fin 6) // r.length ≤ 6} ≃
      {c : Cycle (Fin 6) // c ≠ Cycle.nil ∧ c.Nodup ∧ c.length ≤ 6} :=
    { toFun := fun r ↦ ⟨r.1.1, r.1.2.1, r.1.2.2, by simpa only [CyclicRoute.length_def] using r.2⟩
      invFun := fun c ↦
        ⟨⟨c.1, c.2.1, c.2.2.1⟩, by
          change c.1.length ≤ 6
          exact c.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Cycle.card_nodup_ne_nil_length_le_fin_six]

/-- Closed-form count `∑_{l = 1}^{cMax} C(n, l) (l - 1)!` of directed cyclic routes of length at
most `cMax` over `n` trade lanes (Section 5, `Arxiv_Draft.tex:537`). -/
def cyclicRouteCount (n cMax : ℕ) : ℕ :=
  Cycle.boundedCycleCount n cMax

/-- Definitional unfolding of `cyclicRouteCount`. -/
theorem cyclicRouteCount_def (n cMax : ℕ) :
    cyclicRouteCount n cMax = Cycle.boundedCycleCount n cMax := by
  rfl

@[simp, grind =]
theorem cyclicRouteCount_apply (n cMax : ℕ) :
    cyclicRouteCount n cMax = ∑ l ∈ Finset.Icc 1 cMax, n.choose l * (l - 1).factorial :=
  Cycle.boundedCycleCount_apply n cMax

/-- Equivalence between the geometric route space cardinality and `cyclicRouteCount`. -/
theorem card_cyclicRoute_length_le_eq_cyclicRouteCount {N : Type*} [Fintype N] [DecidableEq N]
    (cMax : ℕ) :
    Fintype.card {r : CyclicRoute N // r.length ≤ cMax} =
      cyclicRouteCount (Fintype.card N) cMax := by
  rw [card_cyclicRoute_length_le, cyclicRouteCount_apply]

private lemma choose_le_of_le_of_two_mul_le {n l cMax : ℕ} (hl : l ≤ cMax) (hn : 2 * cMax ≤ n) :
    n.choose l ≤ n.choose cMax := by
  induction hl with
  | refl => exact le_rfl
  | @step m hm ih =>
    have hm_half : m < n / 2 := by omega
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left hm_half)

/-- For any `cMax : ℕ`, the total number of cyclic routes of length at most `cMax` grows as
`O(n.choose cMax * (cMax - 1)!)` as `n → ∞`. -/
theorem isBigO_cyclicRouteCount_upper (cMax : ℕ) :
    (fun n : ℕ ↦ (cyclicRouteCount n cMax : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n.choose cMax * (cMax - 1).factorial : ℝ)) := by
  refine IsBigO.of_bound (cMax : ℝ) ?_
  filter_upwards [eventually_ge_atTop (2 * cMax)] with n hn
  have hsum : cyclicRouteCount n cMax ≤ cMax * (n.choose cMax * (cMax - 1).factorial) := by
    rw [cyclicRouteCount_apply]
    calc
      ∑ l ∈ Finset.Icc 1 cMax, n.choose l * (l - 1).factorial
        ≤ ∑ _l ∈ Finset.Icc 1 cMax, n.choose cMax * (cMax - 1).factorial := by
          refine Finset.sum_le_sum fun l hl ↦ ?_
          have hle : l ≤ cMax := (Finset.mem_Icc.mp hl).2
          exact Nat.mul_le_mul (choose_le_of_le_of_two_mul_le hle hn)
            (Nat.factorial_le (Nat.sub_le_sub_right hle 1))
      _ = cMax * (n.choose cMax * (cMax - 1).factorial) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel_right, smul_eq_mul]
  have hcast : (cyclicRouteCount n cMax : ℝ) ≤
      (cMax : ℝ) * (n.choose cMax * (cMax - 1).factorial : ℝ) := by
    exact_mod_cast hsum
  have hpos₁ : (0 : ℝ) ≤ (cyclicRouteCount n cMax : ℝ) := Nat.cast_nonneg _
  have hpos₂ : (0 : ℝ) ≤ (n.choose cMax * (cMax - 1).factorial : ℝ) := by positivity
  simpa only [Real.norm_eq_abs, abs_of_nonneg hpos₁, abs_of_nonneg hpos₂] using hcast

/-- For fixed `1 ≤ cMax`, `cyclicRouteCount n cMax` and `n.choose cMax * (cMax - 1)!` are mutually
`O` of one another along `Filter.atTop`. -/
theorem isBigO_cyclicRouteCount {cMax : ℕ} (hcMax : 1 ≤ cMax) :
    ((fun n : ℕ ↦ (cyclicRouteCount n cMax : ℝ)) =O[atTop]
        (fun n : ℕ ↦ (n.choose cMax * (cMax - 1).factorial : ℝ))) ∧
      ((fun n : ℕ ↦ (n.choose cMax * (cMax - 1).factorial : ℝ)) =O[atTop]
        (fun n : ℕ ↦ (cyclicRouteCount n cMax : ℝ))) := by
  refine ⟨isBigO_cyclicRouteCount_upper cMax, ?_⟩
  refine IsBigO.of_bound' <| Eventually.of_forall fun n ↦ ?_
  have hmem : cMax ∈ Finset.Icc 1 cMax := Finset.mem_Icc.mpr ⟨hcMax, le_rfl⟩
  have hle : n.choose cMax * (cMax - 1).factorial ≤ cyclicRouteCount n cMax := by
    rw [cyclicRouteCount_apply]
    exact Finset.single_le_sum (f := fun l ↦ n.choose l * (l - 1).factorial)
      (fun _ _ ↦ Nat.zero_le _) hmem
  have hcast : (n.choose cMax * (cMax - 1).factorial : ℝ) ≤ (cyclicRouteCount n cMax : ℝ) := by
    exact_mod_cast hle
  have hpos₁ : (0 : ℝ) ≤ (n.choose cMax * (cMax - 1).factorial : ℝ) := by positivity
  have hpos₂ : (0 : ℝ) ≤ (cyclicRouteCount n cMax : ℝ) := Nat.cast_nonneg _
  simpa only [Real.norm_eq_abs, abs_of_nonneg hpos₁, abs_of_nonneg hpos₂] using hcast

/-- For fixed `1 ≤ cMax`, `cyclicRouteCount n cMax` and `n.choose cMax * (cMax - 1)!` have the
same asymptotic order `Θ` as `n → ∞`. -/
theorem isTheta_cyclicRouteCount {cMax : ℕ} (hcMax : 1 ≤ cMax) :
    (fun n : ℕ ↦ (cyclicRouteCount n cMax : ℝ)) =Θ[atTop]
      (fun n : ℕ ↦ (n.choose cMax * (cMax - 1).factorial : ℝ)) :=
  isBigO_cyclicRouteCount hcMax

/-- For any `cMax : ℕ`, `cyclicRouteCount n cMax` grows as `O(n ^ cMax)` as `n → ∞`. -/
theorem isBigO_cyclicRouteCount_pow (cMax : ℕ) :
    (fun n : ℕ ↦ (cyclicRouteCount n cMax : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ cMax) := by
  simpa only [cyclicRouteCount_def] using Cycle.isBigO_boundedCycleCount_upper cMax

/-- For fixed `1 ≤ cMax`, `cyclicRouteCount n cMax` has asymptotic growth rate `Θ(n ^ cMax)` as
`n → ∞` (Section 5, `Arxiv_Draft.tex:537`). -/
theorem isTheta_cyclicRouteCount_pow {cMax : ℕ} (hcMax : 1 ≤ cMax) :
    (fun n : ℕ ↦ (cyclicRouteCount n cMax : ℝ)) =Θ[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ cMax) := by
  simpa only [cyclicRouteCount_def] using Cycle.isTheta_boundedCycleCount hcMax

end CyclicRoutes

end Papers.arxiv_2511_14471
