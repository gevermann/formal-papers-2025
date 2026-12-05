module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krystal Guo, Gordon F. Royle, "Cubic graphs
   with no eigenvalues in the interval (-2,0)", arXiv:2506.05861 (v1),
   https://arxiv.org/abs/2506.05861v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_05861.GirthFourSubmatrix

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Girth-Four Induced `C₁` Corona, Six-Vertex Gadgets, and Chain Helpers for `arXiv:2506.05861v1`

This module defines the induced `C₁` corona predicate `IsInducedCoronaC1`, cyclic cycle shifts,
`6`-vertex gadgets `IsSixGadget`, gadget chains `IsGadgetChain`, wraparound isomorphism to
`cubicFamilyGraph k`, and the tail `5×5` spectral obstruction needed for the inductive
gadget-chain extension step in `arXiv:2506.05861v1`.

## Main declarations

- `Papers.«arxiv-2506.05861».IsInducedCoronaC1`: induced `C₁` corona configuration (`v₀ ~ v₂`,
  `v₁ ~ v₃`, no adjacent consecutive `vᵢ`).
- `Papers.«arxiv-2506.05861».cycleShift`, `Papers.«arxiv-2506.05861».thirdNeighbor_cycleShift`:
  cyclic shift API on `ZMod 4`-cycles.
- `Papers.«arxiv-2506.05861».IsSixGadget`, `Papers.«arxiv-2506.05861».IsGadgetChain`,
  `Papers.«arxiv-2506.05861».isGadgetChain_one_of_isInducedCoronaC1`,
  `Papers.«arxiv-2506.05861».iso_cubicFamilyGraph_of_wraparound`: `6`-vertex gadget chains and
  cyclic wraparound promotion to `cubicFamilyGraph k`.
- `Papers.«arxiv-2506.05861».chain_interior_neighborFinset`,
  `Papers.«arxiv-2506.05861».eq_chain_neighbor_of_adj`,
  `Papers.«arxiv-2506.05861».not_adj_chain_interior_of_notMem`,
  `Papers.«arxiv-2506.05861».five_submatrix_C_tail_contradiction`: chain neighborhood invariants
  and `5×5` tail-extension obstruction.

## Source correspondence

- `girth4NEW.tex` (`464-497`, `\label{fig:xtendgadget}`): `6`-vertex gadget representation,
  chain adjacency invariants, tail submatrix obstruction, and wraparound to `X(n)` (`n ≥ 2`).

-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2506_05861

/-! ### 1. Induced `C₁` Corona Predicate and Shift Helpers -/

section CoronaAndShifts

/-- Predicate asserting that a `4`-cycle `u` and its third neighbors `v` realize the induced `C₁`
corona configuration of `fig:corc1`: all `8` vertices are pairwise distinct, `v 0 ~ v 2`,
`v 1 ~ v 3`, and no consecutive `v i`, `v (i + 1)` are adjacent. -/
def IsInducedCoronaC1 {V : Type*} (G : SimpleGraph V) (u v : ZMod 4 → V) : Prop :=
  Function.Injective (Sum.elim u v) ∧
    G.Adj (v 0) (v 2) ∧ G.Adj (v 1) (v 3) ∧ ∀ i : ZMod 4, ¬ G.Adj (v i) (v (i + 1))

/-- Definitional unfolding of `IsInducedCoronaC1`. -/
theorem isInducedCoronaC1_def {V : Type*} (G : SimpleGraph V) (u v : ZMod 4 → V) :
    IsInducedCoronaC1 G u v ↔
      Function.Injective (Sum.elim u v) ∧
        G.Adj (v 0) (v 2) ∧ G.Adj (v 1) (v 3) ∧ ∀ i : ZMod 4, ¬ G.Adj (v i) (v (i + 1)) :=
  Iff.rfl

/-- Characterization of `IsInducedCoronaC1`. -/
@[simp, grind =]
theorem isInducedCoronaC1_iff {V : Type*} (G : SimpleGraph V) (u v : ZMod 4 → V) :
    IsInducedCoronaC1 G u v ↔
      Function.Injective (Sum.elim u v) ∧
        G.Adj (v 0) (v 2) ∧ G.Adj (v 1) (v 3) ∧ ∀ i : ZMod 4, ¬ G.Adj (v i) (v (i + 1)) :=
  Iff.rfl

/-- Cyclic shift of a `ZMod 4`-indexed cycle by `s`. -/
def cycleShift {V : Type*} (u : ZMod 4 → V) (s : ZMod 4) : ZMod 4 → V :=
  fun t ↦ u (t + s)

/-- Definitional expansion of `cycleShift`. -/
theorem cycleShift_def {V : Type*} (u : ZMod 4 → V) (s : ZMod 4) :
    cycleShift u s = fun t ↦ u (t + s) := rfl

/-- Pointwise evaluation of `cycleShift`. -/
@[simp, grind =]
theorem cycleShift_apply {V : Type*} (u : ZMod 4 → V) (s t : ZMod 4) :
    cycleShift u s t = u (t + s) := rfl

/-- Cyclic shift preserves injectivity. -/
theorem injective_cycleShift {V : Type*} {u : ZMod 4 → V} (hu_inj : Function.Injective u)
    (s : ZMod 4) : Function.Injective (cycleShift u s) :=
  fun _ _ h ↦ add_right_cancel (hu_inj h)

/-- Cyclic shift preserves cycle adjacency. -/
theorem adj_cycleShift {V : Type*} {G : SimpleGraph V} {u : ZMod 4 → V}
    (hu_adj : ∀ t : ZMod 4, G.Adj (u t) (u (t + 1))) (s : ZMod 4) :
    ∀ t : ZMod 4, G.Adj (cycleShift u s t) (cycleShift u s (t + 1)) := fun t ↦ by
  simpa [cycleShift, add_assoc, add_comm (1 : ZMod 4) s] using hu_adj (t + s)

/-- Third neighbors commute with cyclic shift on a `4`-cycle. -/
theorem thirdNeighbor_cycleShift {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) {u : ZMod 4 → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod 4, G.Adj (u t) (u (t + 1))) (s i : ZMod 4) :
    thirdNeighbor G hreg (by decide) (cycleShift u s) (injective_cycleShift hu_inj s)
        (adj_cycleShift hu_adj s) i =
      thirdNeighbor G hreg (by decide) u hu_inj hu_adj (i + s) := by
  refine ((existsUnique_thirdNeighbor hreg (by decide) (cycleShift u s)
    (injective_cycleShift hu_inj s) (adj_cycleShift hu_adj s) i).unique
    ⟨thirdNeighbor_adj hreg (by decide) _ _ i,
      thirdNeighbor_ne_prev hreg (by decide) _ _ i,
      thirdNeighbor_ne_next hreg (by decide) _ _ i⟩ ?_)
  refine ⟨?_, ?_, ?_⟩
  · simpa [cycleShift] using thirdNeighbor_adj hreg (by decide) hu_inj hu_adj (i + s)
  · simpa [cycleShift, sub_add_eq_add_sub, add_sub_assoc, add_comm] using
      thirdNeighbor_ne_prev hreg (by decide) hu_inj hu_adj (i + s)
  · simpa [cycleShift, add_assoc, add_comm (1 : ZMod 4) s] using
      thirdNeighbor_ne_next hreg (by decide) hu_inj hu_adj (i + s)

end CoronaAndShifts

/-! ### 2. Six-Vertex Gadgets, Gadget Chains, and Wraparound Promotion -/

section GadgetChains

/-- Predicate asserting that `g : Fin 6 → V` embeds the `6`-vertex gadget of `fig:gadget`
injectively into `G`. -/
def IsSixGadget {V : Type*} (G : SimpleGraph V) (g : Fin 6 → V) : Prop :=
  Function.Injective g ∧
    G.Adj (g 0) (g 1) ∧ G.Adj (g 0) (g 2) ∧ G.Adj (g 1) (g 3) ∧
    G.Adj (g 2) (g 4) ∧ G.Adj (g 2) (g 5) ∧ G.Adj (g 3) (g 4) ∧ G.Adj (g 3) (g 5)

/-- Definitional unfolding of `IsSixGadget`. -/
theorem isSixGadget_def {V : Type*} (G : SimpleGraph V) (g : Fin 6 → V) :
    IsSixGadget G g ↔
      Function.Injective g ∧
        G.Adj (g 0) (g 1) ∧ G.Adj (g 0) (g 2) ∧ G.Adj (g 1) (g 3) ∧
        G.Adj (g 2) (g 4) ∧ G.Adj (g 2) (g 5) ∧ G.Adj (g 3) (g 4) ∧ G.Adj (g 3) (g 5) :=
  Iff.rfl

/-- Characterization of `IsSixGadget`. -/
@[simp, grind =]
theorem isSixGadget_iff {V : Type*} (G : SimpleGraph V) (g : Fin 6 → V) :
    IsSixGadget G g ↔
      Function.Injective g ∧
        G.Adj (g 0) (g 1) ∧ G.Adj (g 0) (g 2) ∧ G.Adj (g 1) (g 3) ∧
        G.Adj (g 2) (g 4) ∧ G.Adj (g 2) (g 5) ∧ G.Adj (g 3) (g 4) ∧ G.Adj (g 3) (g 5) :=
  Iff.rfl

/-- Predicate asserting that `g : Fin k → Fin 6 → V` (`1 ≤ k`) is a disjoint chain of `k`
`6`-vertex gadgets linked sequentially by `(g j 4) ~ (g (j + 1) 0)` and
`(g j 5) ~ (g (j + 1) 1)`. -/
def IsGadgetChain {V : Type*} (G : SimpleGraph V) {k : ℕ} (g : Fin k → Fin 6 → V) : Prop :=
  1 ≤ k ∧
    Function.Injective (fun p : Fin k × Fin 6 ↦ g p.1 p.2) ∧
    (∀ j : Fin k, IsSixGadget G (g j)) ∧
    (∀ (j : ℕ) (hj : j + 1 < k),
      G.Adj (g ⟨j, by omega⟩ 4) (g ⟨j + 1, hj⟩ 0) ∧
      G.Adj (g ⟨j, by omega⟩ 5) (g ⟨j + 1, hj⟩ 1))

/-- Definitional unfolding of `IsGadgetChain`. -/
theorem isGadgetChain_def {V : Type*} (G : SimpleGraph V) {k : ℕ} (g : Fin k → Fin 6 → V) :
    IsGadgetChain G g ↔
      1 ≤ k ∧
      Function.Injective (fun p : Fin k × Fin 6 ↦ g p.1 p.2) ∧
      (∀ j : Fin k, IsSixGadget G (g j)) ∧
      (∀ (j : ℕ) (hj : j + 1 < k),
        G.Adj (g ⟨j, by omega⟩ 4) (g ⟨j + 1, hj⟩ 0) ∧
        G.Adj (g ⟨j, by omega⟩ 5) (g ⟨j + 1, hj⟩ 1)) :=
  Iff.rfl

/-- Characterization of `IsGadgetChain`. -/
@[simp, grind =]
theorem isGadgetChain_iff {V : Type*} (G : SimpleGraph V) {k : ℕ} (g : Fin k → Fin 6 → V) :
    IsGadgetChain G g ↔
      1 ≤ k ∧
      Function.Injective (fun p : Fin k × Fin 6 ↦ g p.1 p.2) ∧
      (∀ j : Fin k, IsSixGadget G (g j)) ∧
      (∀ (j : ℕ) (hj : j + 1 < k),
        G.Adj (g ⟨j, by omega⟩ 4) (g ⟨j + 1, hj⟩ 0) ∧
        G.Adj (g ⟨j, by omega⟩ 5) (g ⟨j + 1, hj⟩ 1)) :=
  Iff.rfl

/-- Any `4`-cycle `u` with induced `C₁` corona produces an injective `6`-vertex gadget
`![v 0, v 2, u 0, u 2, u 1, u 3]` (hence a `1`-gadget chain). -/
theorem isGadgetChain_one_of_isInducedCoronaC1 {V : Type*} {G : SimpleGraph V}
    {u v : ZMod 4 → V} (hu_adj : ∀ t : ZMod 4, G.Adj (u t) (u (t + 1)))
    (hv_adj : ∀ t : ZMod 4, G.Adj (u t) (v t))
    (hc1 : IsInducedCoronaC1 G u v) :
    IsGadgetChain G (fun _ : Fin 1 ↦ ![v 0, v 2, u 0, u 2, u 1, u 3]) := by
  let g0 : Fin 6 → V := ![v 0, v 2, u 0, u 2, u 1, u 3]
  let idx : Fin 6 → ZMod 4 ⊕ ZMod 4 :=
    ![Sum.inr 0, Sum.inr 2, Sum.inl 0, Sum.inl 2, Sum.inl 1, Sum.inl 3]
  have hcomp : g0 = fun a ↦ Sum.elim u v (idx a) := by
    funext a; fin_cases a <;> rfl
  have hidx_inj : Function.Injective idx := by
    intro a b hab; fin_cases a <;> fin_cases b <;> cases hab <;> rfl
  have hinj0 : Function.Injective g0 := by
    rw [hcomp]; exact hc1.1.comp hidx_inj
  have hgad0 : IsSixGadget G g0 :=
    ⟨hinj0, hc1.2.1, (hv_adj 0).symm, (hv_adj 2).symm,
      hu_adj 0, (hu_adj 3).symm, (hu_adj 1).symm, hu_adj 2⟩
  refine ⟨le_rfl, ?_, fun _ ↦ hgad0, fun j hj ↦ by omega⟩
  rintro ⟨i₁, a₁⟩ ⟨i₂, a₂⟩ hab
  rw [Fin.eq_zero i₁, Fin.eq_zero i₂]
  exact congrArg (0, ·) (hinj0 hab)

/-- Entry-swapping involution `(0 ↔ 1, 2 ↔ 3)` fixing `{4, 5}` on a `6`-vertex gadget. -/
def swap0123Map : Fin 6 → Fin 6
  | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 4 | 5 => 5

/-- Exit-swapping involution `(4 ↔ 5)` fixing `{0, 1, 2, 3}` on a `6`-vertex gadget. -/
def swap45Map : Fin 6 → Fin 6
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 5 | 5 => 4

/-- Pointwise evaluation lemmas for `swap0123Map`. -/
@[simp]
theorem swap0123Map_vals :
    swap0123Map 0 = 1 ∧ swap0123Map 1 = 0 ∧ swap0123Map 2 = 3 ∧
      swap0123Map 3 = 2 ∧ swap0123Map 4 = 4 ∧ swap0123Map 5 = 5 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Pointwise evaluation lemmas for `swap45Map`. -/
@[simp]
theorem swap45Map_vals :
    swap45Map 0 = 0 ∧ swap45Map 1 = 1 ∧ swap45Map 2 = 2 ∧
      swap45Map 3 = 3 ∧ swap45Map 4 = 5 ∧ swap45Map 5 = 4 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `swap0123Map` is an involution. -/
theorem swap0123_involutive : Function.Involutive swap0123Map := by
  intro a; fin_cases a <;> rfl

/-- `swap45Map` is an involution. -/
theorem swap45_involutive : Function.Involutive swap45Map := by
  intro a; fin_cases a <;> rfl

/-- `swap0123Map` preserves `IsSixGadget`. -/
theorem swap0123_isSixGadget {V : Type*} {G : SimpleGraph V} {g : Fin 6 → V}
    (hg : IsSixGadget G g) : IsSixGadget G (fun a ↦ g (swap0123Map a)) :=
  ⟨fun _ _ h ↦ swap0123_involutive.injective (hg.1 h),
    hg.2.1.symm, hg.2.2.2.1, hg.2.2.1,
    hg.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2, hg.2.2.2.2.1, hg.2.2.2.2.2.1⟩

/-- `swap45Map` preserves `IsSixGadget`. -/
theorem swap45_isSixGadget {V : Type*} {G : SimpleGraph V} {g : Fin 6 → V}
    (hg : IsSixGadget G g) : IsSixGadget G (fun a ↦ g (swap45Map a)) :=
  ⟨fun _ _ h ↦ swap45_involutive.injective (hg.1 h),
    hg.2.1, hg.2.2.1, hg.2.2.2.1,
    hg.2.2.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2.2.2, hg.2.2.2.2.2.2.1⟩

/-- Swapping `(0 ↔ 1, 2 ↔ 3)` in gadget `0` preserves `IsGadgetChain`. -/
theorem swapGadgetZero_isGadgetChain {V : Type*} {G : SimpleGraph V}
    {k : ℕ} {g : Fin k → Fin 6 → V} (hg : IsGadgetChain G g) :
    IsGadgetChain G (fun j a ↦ if j.val = 0 then g j (swap0123Map a) else g j a) := by
  let g' : Fin k → Fin 6 → V := fun j a ↦ if j.val = 0 then g j (swap0123Map a) else g j a
  have hinj : Function.Injective (fun p : Fin k × Fin 6 ↦ g' p.1 p.2) := by
    rintro ⟨j₁, a₁⟩ ⟨j₂, a₂⟩ h
    dsimp only [g'] at h
    split_ifs at h with h1 h2 h2
    · have hp := Prod.mk.inj (hg.2.1 h)
      exact Prod.ext hp.1 (swap0123_involutive.injective hp.2)
    · exact absurd (congrArg Fin.val (Prod.mk.inj (hg.2.1 h)).1) (by omega)
    · exact absurd (congrArg Fin.val (Prod.mk.inj (hg.2.1 h)).1) (by omega)
    · exact hg.2.1 h
  refine ⟨hg.1, hinj, fun j ↦ ?_, fun j hj ↦ ?_⟩
  · by_cases hj0 : j.val = 0
    · simpa [g', hj0] using swap0123_isSixGadget (hg.2.2.1 j)
    · simpa [g', hj0] using hg.2.2.1 j
  · by_cases hj0 : j = 0
    · subst hj0
      simpa [g', swap0123Map] using hg.2.2.2 0 hj
    · simpa [g', hj0] using hg.2.2.2 j hj

/-- Swapping `(4 ↔ 5)` in the last gadget preserves `IsGadgetChain`. -/
theorem swapLast45_isGadgetChain {V : Type*} {G : SimpleGraph V}
    {k : ℕ} {g : Fin k → Fin 6 → V} (hg : IsGadgetChain G g) :
    IsGadgetChain G (fun j a ↦ if j.val = k - 1 then g j (swap45Map a) else g j a) := by
  have hk1 := hg.1
  let g' : Fin k → Fin 6 → V := fun j a ↦ if j.val = k - 1 then g j (swap45Map a) else g j a
  have hinj : Function.Injective (fun p : Fin k × Fin 6 ↦ g' p.1 p.2) := by
    rintro ⟨j₁, a₁⟩ ⟨j₂, a₂⟩ h
    dsimp only [g'] at h
    split_ifs at h with h1 h2 h2
    · have hp := Prod.mk.inj (hg.2.1 h)
      exact Prod.ext hp.1 (swap45_involutive.injective hp.2)
    · exact absurd (congrArg Fin.val (Prod.mk.inj (hg.2.1 h)).1) (by omega)
    · exact absurd (congrArg Fin.val (Prod.mk.inj (hg.2.1 h)).1) (by omega)
    · exact hg.2.1 h
  refine ⟨hg.1, hinj, fun j ↦ ?_, fun j hj ↦ ?_⟩
  · by_cases hjl : j.val = k - 1
    · simpa [g', hjl] using swap45_isSixGadget (hg.2.2.1 j)
    · simpa [g', hjl] using hg.2.2.1 j
  · have hj_ne : j ≠ k - 1 := by omega
    by_cases hj1 : j + 1 = k - 1
    · simpa [g', hj_ne, hj1, swap45Map] using hg.2.2.2 j hj
    · simpa [g', hj_ne, hj1] using hg.2.2.2 j hj

/-- Given a gadget chain of length `k ≥ 2` whose last gadget wraps around onto `g 0 0` and `g 0 1`
in either orientation, promotes to `Nonempty (G ≃g cubicFamilyGraph k)`. -/
theorem iso_cubicFamilyGraph_of_wraparound {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hconn : G.Connected)
    {k : ℕ} {g : Fin k → Fin 6 → V} (hg : IsGadgetChain G g) (hk2 : 2 ≤ k)
    (hwrap :
      (G.Adj (g ⟨k - 1, by omega⟩ 4) (g ⟨0, by omega⟩ 0) ∧
       G.Adj (g ⟨k - 1, by omega⟩ 5) (g ⟨0, by omega⟩ 1)) ∨
      (G.Adj (g ⟨k - 1, by omega⟩ 4) (g ⟨0, by omega⟩ 1) ∧
       G.Adj (g ⟨k - 1, by omega⟩ 5) (g ⟨0, by omega⟩ 0))) :
    Nonempty (G ≃g cubicFamilyGraph k) := by
  have : NeZero k := ⟨by omega⟩
  suffices hnorm : ∀ (g₀ : Fin k → Fin 6 → V), IsGadgetChain G g₀ →
      G.Adj (g₀ ⟨k - 1, by omega⟩ 4) (g₀ 0 0) →
      G.Adj (g₀ ⟨k - 1, by omega⟩ 5) (g₀ 0 1) →
      Nonempty (G ≃g cubicFamilyGraph k) by
    rcases hwrap with ⟨hw4, hw5⟩ | ⟨hw4, hw5⟩
    · exact hnorm g hg hw4 hw5
    · let g' : Fin k → Fin 6 → V :=
        fun j a ↦ if j.val = 0 then g j (swap0123Map a) else g j a
      refine hnorm g' (swapGadgetZero_isGadgetChain hg) ?_ ?_
      · simpa [g', show (⟨k - 1, by omega⟩ : Fin k).val ≠ 0 by simp; omega, swap0123Map] using hw4
      · simpa [g', show (⟨k - 1, by omega⟩ : Fin k).val ≠ 0 by simp; omega, swap0123Map] using hw5
  intro g₀ hg₀ hw4 hw5
  have : Nonempty (Fin k × Fin 6) := ⟨(0, 0)⟩
  let f : Fin k × Fin 6 → V := fun p ↦ g₀ p.1 p.2
  have hf_hom : ∀ p q : Fin k × Fin 6, (cubicFamilyGraph k).Adj p q → G.Adj (f p) (f q) := by
    have step_adj : ∀ {i j : Fin k} {a b : Fin 6}, (i.val + 1) % k = j.val →
        ((a = 4 ∧ b = 0) ∨ (a = 5 ∧ b = 1)) → G.Adj (g₀ i a) (g₀ j b) := by
      intro i j a b hmod hab
      by_cases hi : i.val + 1 < k
      · have hj_eq : j = ⟨i.val + 1, hi⟩ := Fin.ext (by rw [← hmod, Nat.mod_eq_of_lt hi])
        subst hj_eq
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hg₀.2.2.2 i.val hi).1
        · exact (hg₀.2.2.2 i.val hi).2
      · have hi_lt : i.val < k := i.isLt
        have hi_eq : i = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hj_eq : j = 0 := Fin.ext (by
          rw [← hmod, show i.val + 1 = k by omega, Nat.mod_self]; rfl)
        rw [hi_eq, hj_eq]
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hw4
        · exact hw5
    intro ⟨i, a⟩ ⟨j, b⟩ hadj
    rw [cubicFamilyGraph_adj] at hadj
    rcases hadj with ⟨hij, hgad⟩ | ⟨hmod, hab⟩ | ⟨hmod, hab⟩
    · dsimp only at hij hgad; subst hij
      have hi := hg₀.2.2.1 i
      rcases hgad with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ |
          ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
      · exact hi.2.1
      · exact hi.2.2.1
      · exact hi.2.1.symm
      · exact hi.2.2.2.1
      · exact hi.2.2.1.symm
      · exact hi.2.2.2.2.1
      · exact hi.2.2.2.2.2.1
      · exact hi.2.2.2.1.symm
      · exact hi.2.2.2.2.2.2.1
      · exact hi.2.2.2.2.2.2.2
      · exact hi.2.2.2.2.1.symm
      · exact hi.2.2.2.2.2.2.1.symm
      · exact hi.2.2.2.2.2.1.symm
      · exact hi.2.2.2.2.2.2.2.symm
    · exact step_adj hmod hab
    · exact (step_adj hmod hab).symm
  obtain ⟨iso⟩ := nonempty_iso_of_hom_injective_of_isRegularOfDegree
    (isRegularOfDegree_cubicFamilyGraph k) hreg hconn f hg₀.2.1 hf_hom
  exact ⟨iso.symm⟩

/-- The `4`-cycle `(g 2, g 4, g 3, g 5)` inside a `6`-vertex gadget `g`. -/
def gadgetCycle {V : Type*} (g : Fin 6 → V) : ZMod 4 → V := fun t ↦
  match t.val with
  | 0 => g 2
  | 1 => g 4
  | 2 => g 3
  | _ => g 5

/-- Pointwise values of `gadgetCycle g`. -/
@[simp]
theorem gadgetCycle_vals {V : Type*} (g : Fin 6 → V) :
    gadgetCycle g 0 = g 2 ∧ gadgetCycle g 1 = g 4 ∧
      gadgetCycle g 2 = g 3 ∧ gadgetCycle g 3 = g 5 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `gadgetCycle g` is injective whenever `IsSixGadget G g`. -/
theorem gadgetCycle_inj {V : Type*} {G : SimpleGraph V} {g : Fin 6 → V}
    (hg : IsSixGadget G g) : Function.Injective (gadgetCycle g) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp only [gadgetCycle] at hab
  all_goals first | rfl | exact absurd (hg.1 hab) (by decide)

/-- `gadgetCycle g` is a `4`-cycle in `G` whenever `IsSixGadget G g`. -/
theorem gadgetCycle_adj {V : Type*} {G : SimpleGraph V} {g : Fin 6 → V}
    (hg : IsSixGadget G g) : ∀ t : ZMod 4, G.Adj (gadgetCycle g t) (gadgetCycle g (t + 1)) := by
  intro t
  fin_cases t <;> simp only [gadgetCycle]
  · exact hg.2.2.2.2.1
  · exact hg.2.2.2.2.2.2.1.symm
  · exact hg.2.2.2.2.2.2.2
  · exact hg.2.2.2.2.2.1.symm

/-- The third neighbors of `gadgetCycle g` at indices `0` and `2` are `g 0` and `g 1`. -/
theorem thirdNeighbor_gadgetCycle_zero_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    {g : Fin 6 → V} (hg : IsSixGadget G g) :
    thirdNeighbor G hreg (by decide) (gadgetCycle g) (gadgetCycle_inj hg)
        (gadgetCycle_adj hg) 0 = g 0 ∧
      thirdNeighbor G hreg (by decide) (gadgetCycle g) (gadgetCycle_inj hg)
        (gadgetCycle_adj hg) 2 = g 1 := by
  have hc := gadgetCycle_vals g
  constructor
  · refine ((existsUnique_thirdNeighbor hreg (by decide) (gadgetCycle g)
      (gadgetCycle_inj hg) (gadgetCycle_adj hg) 0).unique
      ⟨thirdNeighbor_adj hreg (by decide) _ _ 0,
        thirdNeighbor_ne_prev hreg (by decide) _ _ 0,
        thirdNeighbor_ne_next hreg (by decide) _ _ 0⟩ ?_)
    refine ⟨by simpa [hc.1] using hg.2.2.1.symm, fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [show (0 : ZMod 4) - 1 = 3 by decide, hc.2.2.2] at h; exact absurd (hg.1 h) (by decide)
    · rw [show (0 : ZMod 4) + 1 = 1 by decide, hc.2.1] at h; exact absurd (hg.1 h) (by decide)
  · refine ((existsUnique_thirdNeighbor hreg (by decide) (gadgetCycle g)
      (gadgetCycle_inj hg) (gadgetCycle_adj hg) 2).unique
      ⟨thirdNeighbor_adj hreg (by decide) _ _ 2,
        thirdNeighbor_ne_prev hreg (by decide) _ _ 2,
        thirdNeighbor_ne_next hreg (by decide) _ _ 2⟩ ?_)
    refine ⟨by simpa [hc.2.2.1] using hg.2.2.2.1.symm, fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [show (2 : ZMod 4) - 1 = 1 by decide, hc.2.1] at h; exact absurd (hg.1 h) (by decide)
    · rw [show (2 : ZMod 4) + 1 = 3 by decide, hc.2.2.2] at h; exact absurd (hg.1 h) (by decide)

end GadgetChains

/-! ### 3. Chain Neighborhoods and Tail Submatrix Obstruction -/

section ChainNeighborhoods

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Exact cubic neighborhoods of interior vertices of a gadget chain `g`. -/
theorem chain_interior_neighborFinset [DecidableEq V]
    (hreg : G.IsRegularOfDegree 3) {k : ℕ} {g : Fin k → Fin 6 → V} (hg : IsGadgetChain G g)
    (j : Fin k) :
    G.neighborFinset (g j 2) = {g j 0, g j 4, g j 5} ∧
      G.neighborFinset (g j 3) = {g j 1, g j 4, g j 5} ∧
      (∀ (hj0 : 0 < j.val),
        G.neighborFinset (g j 0) = {g j 1, g j 2, g ⟨j.val - 1, by omega⟩ 4} ∧
        G.neighborFinset (g j 1) = {g j 0, g j 3, g ⟨j.val - 1, by omega⟩ 5}) ∧
      (∀ (hj1 : j.val + 1 < k),
        G.neighborFinset (g j 4) = {g j 2, g j 3, g ⟨j.val + 1, hj1⟩ 0} ∧
        G.neighborFinset (g j 5) = {g j 2, g j 3, g ⟨j.val + 1, hj1⟩ 1}) := by
  have hj := hg.2.2.1 j
  have h2 : G.neighborFinset (g j 2) = {g j 0, g j 4, g j 5} :=
    neighborFinset_eq_of_three_adj hreg hj.2.2.1.symm hj.2.2.2.2.1 hj.2.2.2.2.2.1
      (hj.1.ne (by decide)) (hj.1.ne (by decide)) (hj.1.ne (by decide))
  have h3 : G.neighborFinset (g j 3) = {g j 1, g j 4, g j 5} :=
    neighborFinset_eq_of_three_adj hreg hj.2.2.2.1.symm hj.2.2.2.2.2.2.1 hj.2.2.2.2.2.2.2
      (hj.1.ne (by decide)) (hj.1.ne (by decide)) (hj.1.ne (by decide))
  refine ⟨h2, h3, fun hj0 ↦ ?_, fun hj1 ↦ ?_⟩
  · have hstep := hg.2.2.2 (j.val - 1) (by omega)
    rw [show (⟨j.val - 1 + 1, by omega⟩ : Fin k) = j from Fin.ext (by simp; omega)] at hstep
    have hne0 : (⟨j.val - 1, by omega⟩ : Fin k) ≠ j := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    exact ⟨neighborFinset_eq_of_three_adj hreg hj.2.1 hj.2.2.1 hstep.1.symm (hj.1.ne (by decide))
      (fun h ↦ hne0 (Prod.mk.inj (hg.2.1 h)).1.symm)
      (fun h ↦ hne0 (Prod.mk.inj (hg.2.1 h)).1.symm),
      neighborFinset_eq_of_three_adj hreg hj.2.1.symm hj.2.2.2.1 hstep.2.symm (hj.1.ne (by decide))
      (fun h ↦ hne0 (Prod.mk.inj (hg.2.1 h)).1.symm)
      (fun h ↦ hne0 (Prod.mk.inj (hg.2.1 h)).1.symm)⟩
  · have hstep := hg.2.2.2 j.val hj1
    rw [show (⟨j.val, by omega⟩ : Fin k) = j from Fin.ext rfl] at hstep
    have hne1 : j ≠ ⟨j.val + 1, hj1⟩ := by intro h; have := congrArg Fin.val h; simp at this
    exact ⟨neighborFinset_eq_of_three_adj hreg hj.2.2.2.2.1.symm hj.2.2.2.2.2.2.1.symm hstep.1
      (hj.1.ne (by decide)) (fun h ↦ hne1 (Prod.mk.inj (hg.2.1 h)).1)
      (fun h ↦ hne1 (Prod.mk.inj (hg.2.1 h)).1),
      neighborFinset_eq_of_three_adj hreg hj.2.2.2.2.2.1.symm hj.2.2.2.2.2.2.2.symm hstep.2
      (hj.1.ne (by decide)) (fun h ↦ hne1 (Prod.mk.inj (hg.2.1 h)).1)
      (fun h ↦ hne1 (Prod.mk.inj (hg.2.1 h)).1)⟩

/-- Any neighbor `y` of an interior chain vertex `g j a` must belong to the chain at an explicit
gadget-adjacent position. -/
theorem eq_chain_neighbor_of_adj
    (hreg : G.IsRegularOfDegree 3) {k : ℕ} {g : Fin k → Fin 6 → V} (hg : IsGadgetChain G g)
    {j : Fin k} {a : Fin 6} {y : V}
    (hnot_head : j.val = 0 → a ≠ 0 ∧ a ≠ 1)
    (hnot_tail : j.val + 1 = k → a ≠ 4 ∧ a ≠ 5)
    (hadj : G.Adj (g j a) y) :
    ∃ (j' : Fin k) (a' : Fin 6), y = g j' a' ∧
      ((j' = j ∧ ((a = 0 ∧ (a' = 1 ∨ a' = 2)) ∨ (a = 1 ∧ (a' = 0 ∨ a' = 3)) ∨
        (a = 2 ∧ (a' = 0 ∨ a' = 4 ∨ a' = 5)) ∨ (a = 3 ∧ (a' = 1 ∨ a' = 4 ∨ a' = 5)) ∨
        (a = 4 ∧ (a' = 2 ∨ a' = 3)) ∨ (a = 5 ∧ (a' = 2 ∨ a' = 3)))) ∨
       (j'.val + 1 = j.val ∧ ((a = 0 ∧ a' = 4) ∨ (a = 1 ∧ a' = 5))) ∨
       (j.val + 1 = j'.val ∧ ((a = 4 ∧ a' = 0) ∨ (a = 5 ∧ a' = 1)))) := by
  classical
  have hnb := chain_interior_neighborFinset hreg hg j
  have hym : y ∈ G.neighborFinset (g j a) := by simp [SimpleGraph.mem_neighborFinset, hadj]
  obtain rfl | rfl | rfl | rfl | rfl | rfl :
      a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by fin_cases a <;> simp
  · have hjpos : 0 < j.val := Nat.pos_of_ne_zero (fun h ↦ (hnot_head h).1 rfl)
    rw [(hnb.2.2.1 hjpos).1] at hym
    simp only [Finset.mem_insert, Finset.mem_singleton] at hym
    rcases hym with rfl | rfl | rfl
    · exact ⟨j, 1, rfl, Or.inl ⟨rfl, Or.inl ⟨rfl, Or.inl rfl⟩⟩⟩
    · exact ⟨j, 2, rfl, Or.inl ⟨rfl, Or.inl ⟨rfl, Or.inr rfl⟩⟩⟩
    · exact ⟨⟨j.val - 1, by omega⟩, 4, rfl, Or.inr (Or.inl ⟨by simp; omega, Or.inl ⟨rfl, rfl⟩⟩)⟩
  · have hjpos : 0 < j.val := Nat.pos_of_ne_zero (fun h ↦ (hnot_head h).2 rfl)
    rw [(hnb.2.2.1 hjpos).2] at hym
    simp only [Finset.mem_insert, Finset.mem_singleton] at hym
    rcases hym with rfl | rfl | rfl
    · exact ⟨j, 0, rfl, Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)⟩⟩
    · exact ⟨j, 3, rfl, Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)⟩⟩
    · exact ⟨⟨j.val - 1, by omega⟩, 5, rfl, Or.inr (Or.inl ⟨by simp; omega, Or.inr ⟨rfl, rfl⟩⟩)⟩
  · rw [hnb.1] at hym
    simp only [Finset.mem_insert, Finset.mem_singleton] at hym
    rcases hym with rfl | rfl | rfl
    · exact ⟨j, 0, rfl, Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))⟩⟩
    · exact ⟨j, 4, rfl, Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩))⟩⟩
    · exact ⟨j, 5, rfl, Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩))⟩⟩
  · rw [hnb.2.1] at hym
    simp only [Finset.mem_insert, Finset.mem_singleton] at hym
    rcases hym with rfl | rfl | rfl
    · exact ⟨j, 1, rfl, Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)))⟩⟩
    · exact ⟨j, 4, rfl, Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩)))⟩⟩
    · exact ⟨j, 5, rfl, Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩)))⟩⟩
  · have hj1 : j.val + 1 < k := Nat.lt_of_le_of_ne j.isLt (fun h ↦ (hnot_tail h).1 rfl)
    rw [(hnb.2.2.2 hj1).1] at hym
    simp only [Finset.mem_insert, Finset.mem_singleton] at hym
    rcases hym with rfl | rfl | rfl
    · exact ⟨j, 2, rfl, Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))))⟩⟩
    · exact ⟨j, 3, rfl, Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))))⟩⟩
    · exact ⟨⟨j.val + 1, hj1⟩, 0, rfl, Or.inr (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)⟩
  · have hj1 : j.val + 1 < k := Nat.lt_of_le_of_ne j.isLt (fun h ↦ (hnot_tail h).2 rfl)
    rw [(hnb.2.2.2 hj1).2] at hym
    simp only [Finset.mem_insert, Finset.mem_singleton] at hym
    rcases hym with rfl | rfl | rfl
    · exact ⟨j, 2, rfl, Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩))))⟩⟩
    · exact ⟨j, 3, rfl, Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩))))⟩⟩
    · exact ⟨⟨j.val + 1, hj1⟩, 1, rfl, Or.inr (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)⟩

/-- An interior chain vertex cannot be adjacent to a vertex outside the chain range. -/
theorem not_adj_chain_interior_of_notMem
    (hreg : G.IsRegularOfDegree 3) {k : ℕ} {g : Fin k → Fin 6 → V} (hg : IsGadgetChain G g)
    {x : V} (hx_out : x ∉ Set.range (fun p : Fin k × Fin 6 ↦ g p.1 p.2))
    {j : Fin k} {a : Fin 6}
    (hnot_head : j.val = 0 → a ≠ 0 ∧ a ≠ 1) (hnot_tail : j.val + 1 = k → a ≠ 4 ∧ a ≠ 5) :
    ¬ G.Adj (g j a) x := fun hadj ↦ by
  obtain ⟨j', a', rfl, _⟩ := eq_chain_neighbor_of_adj hreg hg hnot_head hnot_tail hadj
  exact hx_out ⟨(j', a'), rfl⟩

/-- The `5×5` submatrix obstruction `girth4Submatrix5C` (`det = -8`) ruling out a missing
adjacency `¬ G.Adj x wB'` in the tail extension (`girth4NEW.tex:484-496`). -/
theorem five_submatrix_C_tail_contradiction [DecidableEq V]
    (hreg : G.IsRegularOfDegree 3) (hegirth : (4 : ℕ∞) ≤ G.egirth)
    (hspec : NoEigenvaluesInOpenNegTwoZero G)
    {l2 l3 eA eB wA wB wA' wB' x : V}
    (hl2_ne_l3 : l2 ≠ l3) (heA_ne_eB : eA ≠ eB) (heA_not_eB : ¬ G.Adj eA eB)
    (hnbA : G.neighborFinset eA = {l2, l3, wA})
    (hnbB : G.neighborFinset eB = {l2, l3, wB})
    (hwAB : G.Adj wA wB) (hwA_out : wA ≠ l2 ∧ wA ≠ l3) (hwB_out : wB ≠ l2 ∧ wB ≠ l3)
    (hwA_not_l23 : ¬ G.Adj wA l2 ∧ ¬ G.Adj wA l3)
    (hwB_not_l23 : ¬ G.Adj wB l2 ∧ ¬ G.Adj wB l3)
    (hnb_wA : G.neighborFinset wA = {eA, wB, wA'})
    (hwA'_ne : wA' ≠ eA ∧ wA' ≠ wB)
    (hnb_wB : G.neighborFinset wB = {eB, wA, wB'})
    (hwB'_ne : wB' ≠ eB ∧ wB' ≠ wA)
    (hx_ne : x ≠ eA ∧ x ≠ eB ∧ x ≠ wA ∧ x ≠ wB)
    (hx_not : ¬ G.Adj x eA ∧ ¬ G.Adj x eB ∧ ¬ G.Adj x wA ∧ ¬ G.Adj x wB)
    (hx_not_l23 : ¬ G.Adj x l2 ∧ ¬ G.Adj x l3)
    (hx_adj_wA' : G.Adj x wA') (hx_not_wB' : ¬ G.Adj x wB') : False := by
  have hl_adj_2A : G.Adj l2 eA := by
    have : l2 ∈ G.neighborFinset eA := by rw [hnbA]; simp
    exact (by simpa [SimpleGraph.mem_neighborFinset] using this : G.Adj eA l2).symm
  have hl_adj_2B : G.Adj l2 eB := by
    have : l2 ∈ G.neighborFinset eB := by rw [hnbB]; simp
    exact (by simpa [SimpleGraph.mem_neighborFinset] using this : G.Adj eB l2).symm
  have hl_adj_3B : G.Adj l3 eB := by
    have : l3 ∈ G.neighborFinset eB := by rw [hnbB]; simp
    exact (by simpa [SimpleGraph.mem_neighborFinset] using this : G.Adj eB l3).symm
  have heA_adj_wA : G.Adj eA wA := by
    have : wA ∈ G.neighborFinset eA := by rw [hnbA]; simp
    simpa [SimpleGraph.mem_neighborFinset] using this
  have heB_adj_wB : G.Adj eB wB := by
    have : wB ∈ G.neighborFinset eB := by rw [hnbB]; simp
    simpa [SimpleGraph.mem_neighborFinset] using this
  have heA_ne_wB : eA ≠ wB := fun h ↦ hwB_not_l23.1 (h ▸ hl_adj_2A.symm)
  have heB_ne_wA : eB ≠ wA := fun h ↦ hwA_not_l23.1 (h ▸ hl_adj_2B.symm)
  have heA_not_wB := not_adj_of_neighborFinset_eq_triple hnbA hwB_out.1 hwB_out.2 hwAB.ne'
  have heB_not_wA := not_adj_of_neighborFinset_eq_triple hnbB hwA_out.1 hwA_out.2 hwAB.ne
  refine not_noEigenvalues_five_C hreg (x₀ := eA) (x₁ := eB) (x₂ := wA) (x₃ := wB) (x₄ := x)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hspec
  · rw [mMatrix_apply_of_ne_of_not_adj G heA_ne_eB heA_not_eB,
      card_inter_neighborFinset_of_eq_triple hnbA hl2_ne_l3 hwA_out.1.symm hwA_out.2.symm]
    simp [hl_adj_2B.symm, hl_adj_3B.symm, heB_not_wA]
  · exact mMatrix_adj_of_egirth G hegirth heA_adj_wA
  · rw [mMatrix_apply_of_ne_of_not_adj G heA_ne_wB heA_not_wB,
      card_inter_neighborFinset_of_eq_triple hnbA hl2_ne_l3 hwA_out.1.symm hwA_out.2.symm]
    simp [hwB_not_l23.1, hwB_not_l23.2, hwAB.symm]
  · rw [mMatrix_apply_of_ne_of_not_adj G hx_ne.1.symm (fun h ↦ hx_not.1 h.symm),
      card_inter_neighborFinset_of_eq_triple hnbA hl2_ne_l3 hwA_out.1.symm hwA_out.2.symm]
    simp [hx_not_l23.1, hx_not_l23.2, hx_not.2.2.1]
  · rw [mMatrix_apply_of_ne_of_not_adj G heB_ne_wA heB_not_wA,
      card_inter_neighborFinset_of_eq_triple hnbB hl2_ne_l3 hwB_out.1.symm hwB_out.2.symm]
    simp [hwA_not_l23.1, hwA_not_l23.2, hwAB]
  · exact mMatrix_adj_of_egirth G hegirth heB_adj_wB
  · rw [mMatrix_apply_of_ne_of_not_adj G hx_ne.2.1.symm (fun h ↦ hx_not.2.1 h.symm),
      card_inter_neighborFinset_of_eq_triple hnbB hl2_ne_l3 hwB_out.1.symm hwB_out.2.symm]
    simp [hx_not_l23.1, hx_not_l23.2, hx_not.2.2.2]
  · exact mMatrix_adj_of_egirth G hegirth hwAB
  · rw [mMatrix_apply_of_ne_of_not_adj G hx_ne.2.2.1.symm (fun h ↦ hx_not.2.2.1 h.symm),
      card_inter_neighborFinset_of_eq_triple hnb_wA heA_ne_wB hwA'_ne.1.symm hwA'_ne.2.symm]
    simp [hx_not.1, hx_not.2.2.2, hx_adj_wA']
  · rw [mMatrix_apply_of_ne_of_not_adj G hx_ne.2.2.2.symm (fun h ↦ hx_not.2.2.2 h.symm),
      card_inter_neighborFinset_of_eq_triple hnb_wB heB_ne_wA hwB'_ne.1.symm hwB'_ne.2.symm]
    simp [hx_not.2.1, hx_not.2.2.1, hx_not_wB']

end ChainNeighborhoods

end Papers.arxiv_2506_05861
