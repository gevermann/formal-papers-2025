module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Elder, Pamela E. Harris, Lybitina
   Koene, Ilana Lavene, Lucy Martinez, Molly Oldham, "Pullback parking functions",
   arXiv:2503.17256v1, https://arxiv.org/abs/2503.17256 (American Journal of Combinatorics 4
   (2025), 1-22, DOI: https://doi.org/10.63151/amjc.v4i.21). Original paper copyright (c) 2025 The
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import PaperLib.Combinatorics.ParkingFunction.Excess
public import Papers.arxiv_2503_17256.CountingPermutations

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Contained Pullback Parking Functions and Subinterval Outcome Enumeration

This module formalizes Section 3 up through Subsection 3.1 of Elder et al. (`arXiv:2503.17256v1`)
under standard Lean axioms, introducing contained `(k, ℓ)`-pullback `(a, b)`-parking functions,
the maximal contiguous occupied-subinterval partition of a parking outcome, zero-prepended
subinterval outcomes, and the outcome-sum enumeration of contained pullback and `k`-Naples parking
functions on a subinterval.

## Main declarations

* `Papers.arxiv_2503_17256.IsContainedPullbackPF`,
  `Papers.arxiv_2503_17256.pullbackPositions_eq_of_succ`,
  `Papers.arxiv_2503_17256.isContainedPullbackPF_iff`,
  `Papers.arxiv_2503_17256.containedPullbackPF`,
  `Papers.arxiv_2503_17256.containedPullbackPF_eq_of_ge_ell`:
  contained `(k, ℓ)`-pullback `(a, b)`-parking functions `C_{a,b}(k, ℓ)` and structural properties.
* `Papers.arxiv_2503_17256.occupiedSpots`, `Papers.arxiv_2503_17256.occupiedIntervals`,
  `Papers.arxiv_2503_17256.intervalCars`, `Papers.arxiv_2503_17256.biUnion_occupiedIntervals`,
  `Papers.arxiv_2503_17256.card_intervalCars`,
  `Papers.arxiv_2503_17256.pairwiseDisjoint_intervalCars`,
  `Papers.arxiv_2503_17256.biUnion_intervalCars`:
  maximal contiguous occupied subintervals (via `Combinatorics.maximalIntervals`) and car partition.
* `Papers.arxiv_2503_17256.carSubsetPerms`, `Papers.arxiv_2503_17256.zeroPrependedOutcomes`,
  `Papers.arxiv_2503_17256.contained_backPrefCount_eq_min`,
  `Papers.arxiv_2503_17256.contained_fwdPrefCount_eq_nat`,
  `Papers.arxiv_2503_17256.contained_fwdPrefCount_eq`,
  `Papers.arxiv_2503_17256.containedCarPrefSet`,
  `Papers.arxiv_2503_17256.card_containedCarPrefSet`:
  zero-prepended subinterval outcomes `mathfrak{T}_T` and single-car preference counts.
* `Papers.arxiv_2503_17256.containedOutcome`, `Papers.arxiv_2503_17256.containedOutcomeFiber`,
  `Papers.arxiv_2503_17256.card_containedOutcomeFiber`,
  `Papers.arxiv_2503_17256.card_containedPullbackPF_self_eq_sum_fiber`,
  `Papers.arxiv_2503_17256.card_containedPullbackPF_self_eq_sum_outcomes`,
  `Papers.arxiv_2503_17256.containedPullbackPF_kNaples_eq`,
  `Papers.arxiv_2503_17256.card_containedPullbackPF_kNaples_eq_sum_outcomes`:
  outcome-fiber product formula and enumeration of `C_{t,t}(k, ℓ)` and `C_{t,t}(k, n - 1)`.

## Source correspondence

* `arXiv:2503.17256v1`, Section 3 and Subsection 3.1: `\label{def:contained}` and example (lines
  559–576);
  `\label{special notation}`, example, and `\label{remark on complicated notation}` (lines 585–596,
  653–663); `\label{def:lots of stuff}`,
  `\label{cor:prefs for car i contained}` (lines 605–651);
  `\label{lem:contained subinterval with a fixed outcome}`, and
  `\label{coro:kNaples_contained_count}` (lines 666–708).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_17256

/-! ### Contained `(k, ℓ)`-pullback `(a, b)`-parking functions -/

/-- A preference tuple `α : Fin a → Fin b` is a contained `(k, ℓ)`-pullback `(a, b)`-parking
function (`α ∈ C_{a,b}(k, ℓ)`) if `α` is a `(k, ℓ)`-pullback `(a, b)`-parking function and, when an
empty spot `0` is prepended before spot `1` (giving street `Fin (b + 1)` with shifted preferences
`fun c ↦ (α c).succ`), all `a` cars park in spots `1, …, b` without backing into spot `0`. -/
def IsContainedPullbackPF {a b : ℕ} (k ℓ : ℕ) (α : Fin a → Fin b) : Prop :=
  IsPullbackPF k ℓ α ∧
    ∃ pos : Fin a → Fin b,
      pullbackPositions k ℓ (fun c ↦ (α c).succ) = some (fun c ↦ (pos c).succ)

/-- Definitional unfolding of `IsContainedPullbackPF`. -/
theorem isContainedPullbackPF_def {a b : ℕ} (k ℓ : ℕ) (α : Fin a → Fin b) :
    IsContainedPullbackPF k ℓ α ↔
      IsPullbackPF k ℓ α ∧
        ∃ pos : Fin a → Fin b,
          pullbackPositions k ℓ (fun c ↦ (α c).succ) = some (fun c ↦ (pos c).succ) := Iff.rfl

private theorem pullbackStep_of_succ_eq_some_succ {b : ℕ} (k ℓ : ℕ) (occ : Finset (Fin b))
    (x s : Fin b) (h : pullbackStep k ℓ (occ.image Fin.succ) x.succ = some s.succ) :
    pullbackStep k ℓ occ x = some s := by
  rcases le_or_gt s x with hsx | hxs
  · obtain ⟨hsnot, hge, hall⟩ :=
      (pullbackStep_eq_some_iff_back (Fin.succ_le_succ_iff.mpr hsx)).mp h
    refine (pullbackStep_eq_some_iff_back hsx).mpr
      ⟨fun hm ↦ hsnot (Finset.mem_image_of_mem Fin.succ hm), ?_, fun t hst htx ↦ ?_⟩
    · simp only [Fin.val_succ] at hge; omega
    · simpa using hall t.succ (Fin.succ_lt_succ_iff.mpr hst) (Fin.succ_le_succ_iff.mpr htx)
  · obtain ⟨hsnot, hle, hback, hfwd⟩ :=
      (pullbackStep_eq_some_iff_fwd (Fin.succ_lt_succ_iff.mpr hxs)).mp h
    refine (pullbackStep_eq_some_iff_fwd hxs).mpr
      ⟨fun hm ↦ hsnot (Finset.mem_image_of_mem Fin.succ hm), ?_, fun t htge htx ↦ ?_,
        fun t hxt hts ↦ ?_⟩
    · simp only [Fin.val_succ] at hle; omega
    · simpa using hback t.succ (by simp only [Fin.val_succ]; omega) (Fin.succ_le_succ_iff.mpr htx)
    · simpa using hfwd t.succ (Fin.succ_lt_succ_iff.mpr hxt) (Fin.succ_lt_succ_iff.mpr hts)

/-- If the shifted preferences `fun c ↦ (α c).succ` park at `fun c ↦ (pos c).succ` on `Fin (b + 1)`
without touching spot `0`, then `α` parks at `pos` on `Fin b`. -/
theorem pullbackPositions_eq_of_succ {a b : ℕ} {k ℓ : ℕ} {α pos : Fin a → Fin b}
    (h : pullbackPositions k ℓ (fun c ↦ (α c).succ) = some (fun c ↦ (pos c).succ)) :
    pullbackPositions k ℓ α = some pos := by
  rw [pullbackPositions_eq_some_iff] at h ⊢
  intro c
  have himg : (Finset.univ.filter (· < c)).image (fun d ↦ (pos d).succ) =
      ((Finset.univ.filter (· < c)).image pos).image Fin.succ := by
    rw [Finset.image_image]; rfl
  exact pullbackStep_of_succ_eq_some_succ k ℓ _ _ _ (himg ▸ h c)

/-- `α` is a contained `(k, ℓ)`-pullback parking function if and only if `fun c ↦ (α c).succ` parks
at positions of the form `fun c ↦ (pos c).succ` on `Fin (b + 1)`. -/
@[simp, grind =]
theorem isContainedPullbackPF_iff {a b k ℓ : ℕ} {α : Fin a → Fin b} :
    IsContainedPullbackPF k ℓ α ↔
      ∃ pos : Fin a → Fin b,
        pullbackPositions k ℓ (fun c ↦ (α c).succ) = some (fun c ↦ (pos c).succ) := by
  rw [isContainedPullbackPF_def]
  exact ⟨fun h ↦ h.2,
    fun ⟨pos, hpos⟩ ↦ ⟨isPullbackPF_iff.mpr ⟨pos, pullbackPositions_eq_of_succ hpos⟩, pos, hpos⟩⟩

/-- Characterization of `IsContainedPullbackPF` by `0` not belonging to the parked spot image on
`Fin (b + 1)`. -/
theorem isContainedPullbackPF_iff_notMem_zero {a b k ℓ : ℕ} {α : Fin a → Fin b} :
    IsContainedPullbackPF k ℓ α ↔
      ∃ pos : Fin a → Fin (b + 1),
        pullbackPositions k ℓ (fun c ↦ (α c).succ) = some pos ∧
          (0 : Fin (b + 1)) ∉ Finset.univ.image pos := by
  rw [isContainedPullbackPF_iff]
  constructor
  · rintro ⟨pos, hpos⟩
    refine ⟨fun c ↦ (pos c).succ, hpos, ?_⟩
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun c ↦ Fin.succ_ne_zero (pos c)
  · rintro ⟨pos, hpos, h0⟩
    have hne : ∀ c : Fin a, pos c ≠ 0 := fun c hc ↦
      h0 (Finset.mem_image.mpr ⟨c, Finset.mem_univ c, hc⟩)
    refine ⟨fun c ↦ (pos c).pred (hne c), ?_⟩
    rwa [show (fun c ↦ ((pos c).pred (hne c)).succ) = pos from
      funext fun c ↦ Fin.succ_pred (pos c) (hne c)]

/-- Computable decidability instance for `IsContainedPullbackPF`. -/
instance instDecidableIsContainedPullbackPF {a b : ℕ} (k ℓ : ℕ) (α : Fin a → Fin b) :
    Decidable (IsContainedPullbackPF k ℓ α) :=
  decidable_of_iff
    (((pullbackPositions k ℓ (fun c ↦ (α c).succ)).map
      fun p ↦ decide (∀ c : Fin a, p c ≠ 0)).getD false = true)
    (by
      rw [isContainedPullbackPF_iff_notMem_zero]
      cases pullbackPositions k ℓ (fun c ↦ (α c).succ) with
      | none => simp
      | some p =>
        simp only [Option.map_some, Option.getD_some, decide_eq_true_eq, Option.some.injEq,
          exists_eq_left', Finset.mem_image, Finset.mem_univ, true_and, not_exists])

/-- The finset `C_{a,b}(k, ℓ)` of contained `(k, ℓ)`-pullback `(a, b)`-parking functions. -/
def containedPullbackPF (a b k ℓ : ℕ) : Finset (Fin a → Fin b) :=
  (pullbackPF a b k ℓ).filter (IsContainedPullbackPF k ℓ)

/-- Definitional unfolding of `containedPullbackPF`. -/
theorem containedPullbackPF_def (a b k ℓ : ℕ) :
    containedPullbackPF a b k ℓ = (pullbackPF a b k ℓ).filter (IsContainedPullbackPF k ℓ) := rfl

@[simp, grind =]
theorem mem_containedPullbackPF {a b k ℓ : ℕ} {α : Fin a → Fin b} :
    α ∈ containedPullbackPF a b k ℓ ↔ IsContainedPullbackPF k ℓ α := by
  rw [containedPullbackPF_def, Finset.mem_filter, mem_pullbackPF]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨((isContainedPullbackPF_def k ℓ α).mp h).1, h⟩⟩

/-- Every contained `(k, ℓ)`-pullback parking function is a `(k, ℓ)`-pullback parking function. -/
theorem containedPullbackPF_subset_pullbackPF (a b k ℓ : ℕ) :
    containedPullbackPF a b k ℓ ⊆ pullbackPF a b k ℓ :=
  Finset.filter_subset _ _

/-- With `0` cars, the unique empty tuple is a contained `(k, ℓ)`-pullback parking function. -/
@[simp, grind =]
theorem card_containedPullbackPF_zero (b k ℓ : ℕ) :
    (containedPullbackPF 0 b k ℓ).card = 1 := by
  have heq : containedPullbackPF 0 b k ℓ = Finset.univ := by
    ext α
    simp only [mem_containedPullbackPF, isContainedPullbackPF_iff, Finset.mem_univ, iff_true]
    refine ⟨Fin.elim0, ?_⟩
    rw [pullbackPositions_def, pullbackPrefix_zero]
    exact congrArg some (Subsingleton.elim _ _)
  rw [heq, Finset.card_univ, Fintype.card_pi]; simp

/-- When `b < a`, there are no contained `(k, ℓ)`-pullback `(a, b)`-parking functions. -/
theorem card_containedPullbackPF_of_gt {a b : ℕ} (k ℓ : ℕ) (h : b < a) :
    (containedPullbackPF a b k ℓ).card = 0 := by
  have hle := Finset.card_le_card (containedPullbackPF_subset_pullbackPF a b k ℓ)
  rw [card_pullbackPF_of_gt k ℓ h] at hle
  exact Nat.eq_zero_of_le_zero hle

private theorem pullbackStep_succ_eq_of_ge_ell {b : ℕ} (k : ℕ) {ℓ₁ ℓ₂ : ℕ} (h₁ : b - 1 ≤ ℓ₁)
    (h₂ : b - 1 ≤ ℓ₂) (occ : Finset (Fin (b + 1))) (x : Fin b) :
    pullbackStep k ℓ₁ occ x.succ = pullbackStep k ℓ₂ occ x.succ := by
  have hx := x.2
  have hf_eq :
      (Finset.univ.filter fun s : Fin (b + 1) ↦ s ∉ occ ∧ x.succ < s ∧
          (s : ℕ) ≤ (x.succ : ℕ) + ℓ₁) =
        Finset.univ.filter fun s : Fin (b + 1) ↦ s ∉ occ ∧ x.succ < s ∧
          (s : ℕ) ≤ (x.succ : ℕ) + ℓ₂ := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ,
      show (s : ℕ) ≤ (x : ℕ) + 1 + ℓ₁ by omega, show (s : ℕ) ≤ (x : ℕ) + 1 + ℓ₂ by omega]
  simp only [pullbackStep_def, hf_eq]

private theorem pullbackPositions_succ_eq_of_ge_ell {a b : ℕ} (k : ℕ) {ℓ₁ ℓ₂ : ℕ}
    (h₁ : b - 1 ≤ ℓ₁) (h₂ : b - 1 ≤ ℓ₂) (α : Fin a → Fin b) :
    pullbackPositions k ℓ₁ (fun c ↦ (α c).succ) = pullbackPositions k ℓ₂ (fun c ↦ (α c).succ) := by
  rw [pullbackPositions_def, pullbackPositions_def]
  suffices ∀ (t : ℕ) (ht : t ≤ a),
      pullbackPrefix k ℓ₁ (fun c ↦ (α c).succ) t ht =
        pullbackPrefix k ℓ₂ (fun c ↦ (α c).succ) t ht from this a le_rfl
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    rw [pullbackPrefix_succ, pullbackPrefix_succ, ih (Nat.le_of_succ_le ht)]
    cases pullbackPrefix k ℓ₂ (fun c ↦ (α c).succ) t (Nat.le_of_succ_le ht) with
    | none => rfl
    | some prev => dsimp only; rw [pullbackStep_succ_eq_of_ge_ell k h₁ h₂]

/-- Once `b - 1 ≤ ℓ`, `containedPullbackPF a b k ℓ` is independent of `ℓ`. -/
theorem containedPullbackPF_eq_of_ge_ell {a b : ℕ} (k : ℕ) {ℓ₁ ℓ₂ : ℕ} (h₁ : b - 1 ≤ ℓ₁)
    (h₂ : b - 1 ≤ ℓ₂) : containedPullbackPF a b k ℓ₁ = containedPullbackPF a b k ℓ₂ := by
  ext α
  simp only [mem_containedPullbackPF, isContainedPullbackPF_iff,
    pullbackPositions_succ_eq_of_ge_ell k h₁ h₂]

/-- Shifting preferences by `Fin.succ` maps `containedPullbackPF a b k ℓ` bijectively onto the
`(k, ℓ)`-pullback `(a, b + 1)`-parking functions that leave spot `0` unoccupied. -/
theorem image_succ_containedPullbackPF (a b k ℓ : ℕ) :
    (containedPullbackPF a b k ℓ).image (fun α c ↦ (α c).succ) =
      Finset.univ.filter fun β : Fin a → Fin (b + 1) ↦
        ∃ pos, pullbackPositions k ℓ β = some pos ∧ (0 : Fin (b + 1)) ∉ Finset.univ.image pos := by
  ext β
  rw [Finset.mem_image, Finset.mem_filter]
  simp only [mem_containedPullbackPF, isContainedPullbackPF_iff_notMem_zero, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨α, ⟨pos, hpos, h0⟩, rfl⟩; exact ⟨pos, hpos, h0⟩
  · rintro ⟨pos, hpos, h0⟩
    have hne : ∀ c : Fin a, β c ≠ 0 := fun c hc0 ↦ by
      have hstep := (pullbackPositions_eq_some_iff.mp hpos) c
      have hnot : (0 : Fin (b + 1)) ∉ (Finset.univ.filter (· < c)).image pos := fun hm ↦
        h0 (Finset.image_subset_image (Finset.subset_univ _) hm)
      rw [hc0, pullbackStep_eq_some_of_notMem k ℓ hnot] at hstep
      injection hstep with hpc
      exact h0 (Finset.mem_image.mpr ⟨c, Finset.mem_univ c, hpc.symm⟩)
    have heq : (fun c ↦ ((β c).pred (hne c)).succ) = β :=
      funext fun c ↦ Fin.succ_pred (β c) (hne c)
    exact ⟨fun c ↦ (β c).pred (hne c), ⟨pos, heq.symm ▸ hpos, h0⟩, heq⟩

/-! ### Concrete motivating example for contained parking functions -/

/-- The preference tuple `(1, 4, 4, 1)` (`![0, 3, 3, 0]`) lies in `pullbackPF 4 4 3 2`. -/
theorem mem_pullbackPF_containedCounterexample :
    (![0, 3, 3, 0] : Fin 4 → Fin 4) ∈ pullbackPF 4 4 3 2 := by rw [mem_pullbackPF]; decide

/-- On `4` spots, `(1, 4, 4, 1)` produces outcome `(1, 4, 3, 2)`. -/
theorem pullbackOutcome_containedCounterexample :
    pullbackOutcome 3 2 (![0, 3, 3, 0] : Fin 4 → Fin 4) = some ![1, 4, 3, 2] := by decide

/-- The tuple `(1, 4, 4, 1)` (`![0, 3, 3, 0]`) does not belong to `containedPullbackPF 4 4 3 2`
because car `4` backs into spot `0` when spot `0` is available. -/
theorem notMem_containedPullbackPF_containedCounterexample :
    (![0, 3, 3, 0] : Fin 4 → Fin 4) ∉ containedPullbackPF 4 4 3 2 := by
  rw [mem_containedPullbackPF]; decide

/-- Shifting `(1, 4, 4, 1)` to `(9, 12, 12, 9)` for cars `2, 4, 5, 6` alongside cars `1, 3, 7` at
spots `4, 6, 3` on `12` spots causes car `6` to back into spot `8`, giving `62054` in `8, …, 12`. -/
theorem pullbackOutcome_shiftedContainedCounterexample :
    pullbackOutcome 3 2 (![3, 8, 5, 11, 11, 8, 2] : Fin 7 → Fin 12) =
      some ![0, 0, 7, 1, 0, 3, 0, 6, 2, 0, 5, 4] := by decide

/-! ### Maximal contiguous occupied subintervals and induced car partition -/

/-- Set `S = {u ∈ [n] : π_u > 0}` of spots occupied by cars in an outcome vector `π`. -/
def occupiedSpots {m n : ℕ} (π : Fin n → Fin (m + 1)) : Finset (Fin n) :=
  Finset.univ.filter fun u ↦ 0 < (π u : ℕ)

/-- Definitional unfolding of `occupiedSpots`. -/
theorem occupiedSpots_def {m n : ℕ} (π : Fin n → Fin (m + 1)) :
    occupiedSpots π = Finset.univ.filter fun u ↦ 0 < (π u : ℕ) := rfl

@[simp, grind =]
theorem mem_occupiedSpots {m n : ℕ} {π : Fin n → Fin (m + 1)} {u : Fin n} :
    u ∈ occupiedSpots π ↔ 0 < (π u : ℕ) := by simp [occupiedSpots_def]

/-- Partition of `occupiedSpots π` into maximal contiguous intervals `[p, q]`, represented as
endpoint pairs `(p, q) ∈ Fin n × Fin n` via `Combinatorics.maximalIntervals`. -/
def occupiedIntervals {m n : ℕ} (π : Fin n → Fin (m + 1)) : Finset (Fin n × Fin n) :=
  Combinatorics.maximalIntervals (occupiedSpots π)

/-- Definitional unfolding of `occupiedIntervals`. -/
theorem occupiedIntervals_def {m n : ℕ} (π : Fin n → Fin (m + 1)) :
    occupiedIntervals π = Combinatorics.maximalIntervals (occupiedSpots π) := rfl

@[simp, grind =]
theorem mem_occupiedIntervals {m n : ℕ} {π : Fin n → Fin (m + 1)} {pq : Fin n × Fin n} :
    pq ∈ occupiedIntervals π ↔ Combinatorics.IsMaximalInterval (occupiedSpots π) pq.1 pq.2 := by
  rw [occupiedIntervals_def, Combinatorics.mem_maximalIntervals]

/-- Set `T_i = {π_u : u ∈ [p, q]}` of cars `c : Fin m` parked within `[p, q]` under `π`. -/
def intervalCars {m n : ℕ} (π : Fin n → Fin (m + 1)) (pq : Fin n × Fin n) : Finset (Fin m) :=
  Finset.univ.filter fun c ↦ ∃ u ∈ Finset.Icc pq.1 pq.2, π u = c.succ

/-- Definitional unfolding of `intervalCars`. -/
theorem intervalCars_def {m n : ℕ} (π : Fin n → Fin (m + 1)) (pq : Fin n × Fin n) :
    intervalCars π pq = Finset.univ.filter fun c ↦ ∃ u ∈ Finset.Icc pq.1 pq.2, π u = c.succ := rfl

@[simp, grind =]
theorem mem_intervalCars {m n : ℕ} {π : Fin n → Fin (m + 1)} {pq : Fin n × Fin n} {c : Fin m} :
    c ∈ intervalCars π pq ↔ ∃ u ∈ Finset.Icc pq.1 pq.2, π u = c.succ := by simp [intervalCars_def]

/-- Every valid `(m, n)`-parking outcome occupies exactly `m` spots. -/
theorem card_occupiedSpots {m n : ℕ} {π : Fin n → Fin (m + 1)} (hπ : π ∈ parkingOutcomes m n) :
    (occupiedSpots π).card = m := by
  have hpo := mem_parkingOutcomes.mp hπ
  have himg : occupiedSpots π = Finset.univ.image (posOfOutcome π hpo) := by
    ext u; simp only [mem_occupiedSpots, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun hp ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ by rw [apply_posOfOutcome hpo c]; exact Nat.succ_pos _⟩
    rcases Fin.eq_zero_or_eq_succ (π u) with h0 | ⟨c, hc⟩
    · simp [h0] at hp
    · exact ⟨c, (posOfOutcome_eq_iff hpo c u).mpr hc⟩
  rw [himg, Finset.card_image_of_injective _ (posOfOutcome π hpo).injective, Finset.card_univ,
    Fintype.card_fin]

/-- The union of all maximal occupied intervals equals `occupiedSpots π`. -/
theorem biUnion_occupiedIntervals {m n : ℕ} (π : Fin n → Fin (m + 1)) :
    (occupiedIntervals π).biUnion (fun pq ↦ Finset.Icc pq.1 pq.2) = occupiedSpots π := by
  rw [occupiedIntervals_def, Combinatorics.biUnion_maximalIntervals]

/-- On any maximal occupied subinterval `[p, q]`, the number of cars parked in `[p, q]` equals its
spot count `|(Finset.Icc p q)|`. -/
theorem card_intervalCars {m n : ℕ} {π : Fin n → Fin (m + 1)} (hπ : π ∈ parkingOutcomes m n)
    {pq : Fin n × Fin n} (hpq : pq ∈ occupiedIntervals π) :
    (intervalCars π pq).card = (Finset.Icc pq.1 pq.2).card := by
  have hpo := mem_parkingOutcomes.mp hπ
  have hmax := mem_occupiedIntervals.mp hpq
  have himg : (intervalCars π pq).image (posOfOutcome π hpo) = Finset.Icc pq.1 pq.2 := by
    ext u; simp only [Finset.mem_image, mem_intervalCars]
    refine ⟨fun ⟨c, ⟨w, hw, hwc⟩, hu⟩ ↦ hu ▸ (posOfOutcome_eq_iff hpo c w).mpr hwc ▸ hw,
      fun hu ↦ ?_⟩
    have hpos := mem_occupiedSpots.mp
      (hmax.mem_of_le_of_le (Finset.mem_Icc.mp hu).1 (Finset.mem_Icc.mp hu).2)
    rcases Fin.eq_zero_or_eq_succ (π u) with h0 | ⟨c, hc⟩
    · simp [h0] at hpos
    · exact ⟨c, ⟨u, hu, hc⟩, (posOfOutcome_eq_iff hpo c u).mpr hc⟩
  rw [← himg, Finset.card_image_of_injective _ (posOfOutcome π hpo).injective]

/-- Distinct maximal occupied subintervals of a valid parking outcome contain disjoint car sets. -/
theorem pairwiseDisjoint_intervalCars {m n : ℕ} {π : Fin n → Fin (m + 1)}
    (hπ : π ∈ parkingOutcomes m n) :
    Set.PairwiseDisjoint (occupiedIntervals π : Set (Fin n × Fin n)) (intervalCars π) := by
  have hpo := mem_parkingOutcomes.mp hπ
  intro pq₁ hpq₁ pq₂ hpq₂ hne
  have hdisj := (mem_occupiedIntervals.mp hpq₁).disjoint_Icc (mem_occupiedIntervals.mp hpq₂) hne
  refine Finset.disjoint_left.mpr fun c hc₁ hc₂ ↦ ?_
  obtain ⟨u₁, hu₁, hcu₁⟩ := mem_intervalCars.mp hc₁
  obtain ⟨u₂, hu₂, hcu₂⟩ := mem_intervalCars.mp hc₂
  have heq := ((posOfOutcome_eq_iff hpo c u₁).mpr hcu₁).symm.trans
    ((posOfOutcome_eq_iff hpo c u₂).mpr hcu₂)
  exact Finset.disjoint_left.mp hdisj hu₁ (heq ▸ hu₂)

/-- Across all maximal occupied subintervals of `π ∈ parkingOutcomes m n`, the car subsets
`intervalCars π pq` partition `Fin m`. -/
theorem biUnion_intervalCars {m n : ℕ} {π : Fin n → Fin (m + 1)} (hπ : π ∈ parkingOutcomes m n) :
    (occupiedIntervals π).biUnion (intervalCars π) = Finset.univ := by
  have hpo := mem_parkingOutcomes.mp hπ
  ext c; simp only [Finset.mem_biUnion, mem_intervalCars, Finset.mem_univ, iff_true]
  have hu : posOfOutcome π hpo c ∈ occupiedSpots π := by
    rw [mem_occupiedSpots, apply_posOfOutcome hpo c]; exact Nat.succ_pos _
  rw [← biUnion_occupiedIntervals π, Finset.mem_biUnion] at hu
  obtain ⟨pq, hpq, hu_Icc⟩ := hu
  exact ⟨pq, hpq, posOfOutcome π hpo c, hu_Icc, apply_posOfOutcome hpo c⟩

/-- Concrete `(6, 10)` outcome vector `π = 0236001540` illustrating maximal occupied intervals. -/
def subintervalExampleOutcome : Fin 10 → Fin (6 + 1) := ![0, 2, 3, 6, 0, 0, 1, 5, 4, 0]

/-- Occupied spots of `0236001540` are zero-indexed `{1, 2, 3, 6, 7, 8}`. -/
theorem occupiedSpots_subintervalExample :
    occupiedSpots subintervalExampleOutcome = {1, 2, 3, 6, 7, 8} := by decide

/-- Maximal occupied intervals of `0236001540` are `[1, 3]` and `[6, 8]`. -/
theorem occupiedIntervals_subintervalExample :
    occupiedIntervals subintervalExampleOutcome = {(1, 3), (6, 8)} := by decide

/-- Cars parked in `[1, 3]` of `0236001540` are zero-indexed `{1, 2, 5}` (`{2, 3, 6}` 1-indexed). -/
theorem intervalCars_subintervalExample_first :
    intervalCars subintervalExampleOutcome (1, 3) = {1, 2, 5} := by decide

/-- Cars parked in `[6, 8]` of `0236001540` are zero-indexed `{0, 3, 4}` (`{1, 4, 5}` 1-indexed). -/
theorem intervalCars_subintervalExample_second :
    intervalCars subintervalExampleOutcome (6, 8) = {0, 3, 4} := by decide

/-! ### Zero-prepended subinterval outcomes `mathfrak{T}_T` and preference counts -/

/-- Set `mathfrak{S}_T` of permutations `σ : Fin t → Fin m` of a car subset `T : Finset (Fin m)`. -/
def carSubsetPerms {m : ℕ} (T : Finset (Fin m)) (t : ℕ) : Finset (Fin t → Fin m) :=
  Finset.univ.filter fun σ ↦ Function.Injective σ ∧ Finset.univ.image σ = T

/-- Definitional unfolding of `carSubsetPerms`. -/
theorem carSubsetPerms_def {m : ℕ} (T : Finset (Fin m)) (t : ℕ) :
    carSubsetPerms T t =
      Finset.univ.filter fun σ ↦ Function.Injective σ ∧ Finset.univ.image σ = T := rfl

@[simp, grind =]
theorem mem_carSubsetPerms {m t : ℕ} {T : Finset (Fin m)} {σ : Fin t → Fin m} :
    σ ∈ carSubsetPerms T t ↔ Function.Injective σ ∧ Finset.univ.image σ = T := by
  simp [carSubsetPerms_def]

/-- Set `mathfrak{T}_T` of zero-prepended subinterval outcomes `0 π_1 … π_t` on `Fin (t + 1)`
obtained from permutations `σ ∈ carSubsetPerms T t`. -/
def zeroPrependedOutcomes {m : ℕ} (T : Finset (Fin m)) (t : ℕ) :
    Finset (Fin (t + 1) → Fin (m + 1)) :=
  (carSubsetPerms T t).image fun σ ↦ Fin.cons 0 (fun v ↦ (σ v).succ)

/-- Definitional unfolding of `zeroPrependedOutcomes`. -/
theorem zeroPrependedOutcomes_def {m : ℕ} (T : Finset (Fin m)) (t : ℕ) :
    zeroPrependedOutcomes T t =
      (carSubsetPerms T t).image fun σ ↦ Fin.cons 0 (fun v ↦ (σ v).succ) := rfl

@[simp, grind =]
theorem mem_zeroPrependedOutcomes {m t : ℕ} {T : Finset (Fin m)}
    {π : Fin (t + 1) → Fin (m + 1)} :
    π ∈ zeroPrependedOutcomes T t ↔
      ∃ σ ∈ carSubsetPerms T t, Fin.cons 0 (fun v ↦ (σ v).succ) = π := by
  simp [zeroPrependedOutcomes_def]

/-- Every outcome in `zeroPrependedOutcomes T t` has `0` (vacant) at spot `0`. -/
theorem zeroPrependedOutcomes_apply_zero {m t : ℕ} {T : Finset (Fin m)}
    {π : Fin (t + 1) → Fin (m + 1)} (hπ : π ∈ zeroPrependedOutcomes T t) : π 0 = 0 := by
  obtain ⟨_, _, rfl⟩ := mem_zeroPrependedOutcomes.mp hπ; rfl

/-- Every spot `v.succ` (`v : Fin t`) in `π ∈ zeroPrependedOutcomes T t` is occupied (`0 < π_v`). -/
theorem zeroPrependedOutcomes_succ_pos {m t : ℕ} {T : Finset (Fin m)}
    {π : Fin (t + 1) → Fin (m + 1)} (hπ : π ∈ zeroPrependedOutcomes T t) (v : Fin t) :
    0 < (π v.succ : ℕ) := by
  obtain ⟨_, _, rfl⟩ := mem_zeroPrependedOutcomes.mp hπ; simp

private theorem lookLeft_lt_of_apply_zero {m t : ℕ} {π : Fin (t + 1) → Fin (m + 1)}
    (h0 : π 0 = 0) (v : Fin t) : lookLeft π v.succ < (v.succ : ℕ) := by
  refine lt_of_le_of_ne (lookLeft_le π v.succ) fun heq ↦ ?_
  have hmem := (le_lookLeft_iff.mp (le_of_eq heq.symm)).2 0 (by simp) (Fin.succ_pos v)
  rw [mem_priorOccupied, h0] at hmem
  exact Nat.lt_irrefl 0 hmem.1

/-- **Backward preference count on a subinterval**: `B(π_v) = min(Right(π_v), k)`. -/
theorem contained_backPrefCount_eq_min {m t : ℕ} (k ℓ : ℕ) (π : Fin (t + 1) → Fin (m + 1))
    (v : Fin t) : backPrefCount k ℓ π v.succ = min (lookRight π v.succ) k :=
  backPrefCount_eq_min k ℓ π v.succ

/-- **Forward preference count on a subinterval (in `ℕ`)**: for `π ∈ zeroPrependedOutcomes T t` and
`v : Fin t`, `F(π_v) = min(Left(π_v) - k, ℓ)`. -/
theorem contained_fwdPrefCount_eq_nat {m t : ℕ} (k ℓ : ℕ) {T : Finset (Fin m)}
    {π : Fin (t + 1) → Fin (m + 1)} (hπ : π ∈ zeroPrependedOutcomes T t) (v : Fin t) :
    fwdPrefCount k ℓ π v.succ = min (lookLeft π v.succ - k) ℓ := by
  have hne0 : (π v.succ : ℕ) ≠ 0 := Nat.ne_of_gt (zeroPrependedOutcomes_succ_pos hπ v)
  have hne_i : lookLeft π v.succ ≠ (v.succ : ℕ) :=
    Nat.ne_of_lt (lookLeft_lt_of_apply_zero (zeroPrependedOutcomes_apply_zero hπ) v)
  rw [fwdPrefCount_eq_nat]
  simp only [hne0, hne_i, ↓reduceIte]
  split_ifs with hL0 <;> simp [hL0]

/-- **Forward preference count on a subinterval (in `ℤ`)**: for `π ∈ zeroPrependedOutcomes T t` and
`v : Fin t`, `F(π_v) = max(min(Left(π_v) - k, ℓ), 0)`. -/
theorem contained_fwdPrefCount_eq {m t : ℕ} (k ℓ : ℕ) {T : Finset (Fin m)}
    {π : Fin (t + 1) → Fin (m + 1)} (hπ : π ∈ zeroPrependedOutcomes T t) (v : Fin t) :
    (fwdPrefCount k ℓ π v.succ : ℤ) =
      max (min ((lookLeft π v.succ : ℤ) - (k : ℤ)) (ℓ : ℤ)) 0 := by
  rw [contained_fwdPrefCount_eq_nat k ℓ hπ v]; omega

/-- Subinterval single-car preference set `Pref(π_v)` (`a : Fin t`) for spot `v.succ` in `π`. -/
def containedCarPrefSet {m t : ℕ} (k ℓ : ℕ) (π : Fin (t + 1) → Fin (m + 1)) (v : Fin t) :
    Finset (Fin t) :=
  Finset.univ.filter fun a : Fin t ↦ a.succ ∈ carPrefSet k ℓ π v.succ

/-- Definitional unfolding of `containedCarPrefSet`. -/
theorem containedCarPrefSet_def {m t : ℕ} (k ℓ : ℕ) (π : Fin (t + 1) → Fin (m + 1)) (v : Fin t) :
    containedCarPrefSet k ℓ π v =
      Finset.univ.filter fun a : Fin t ↦ a.succ ∈ carPrefSet k ℓ π v.succ := rfl

@[simp, grind =]
theorem mem_containedCarPrefSet {m t k ℓ : ℕ} {π : Fin (t + 1) → Fin (m + 1)} {v a : Fin t} :
    a ∈ containedCarPrefSet k ℓ π v ↔ a.succ ∈ carPrefSet k ℓ π v.succ := by
  simp [containedCarPrefSet_def]

/-- When `π 0 = 0`, spot `0` never belongs to `carPrefSet k ℓ π v.succ` for any `v : Fin t`. -/
theorem zero_notMem_carPrefSet_of_apply_zero {m t : ℕ} (k ℓ : ℕ) {π : Fin (t + 1) → Fin (m + 1)}
    (h0 : π 0 = 0) (v : Fin t) : (0 : Fin (t + 1)) ∉ carPrefSet k ℓ π v.succ := by
  intro hm
  have hstep := (mem_carPrefSet.mp hm).2
  have hnot0 : (0 : Fin (t + 1)) ∉ priorOccupied π v.succ := by simp [h0]
  rw [pullbackStep_eq_some_of_notMem k ℓ hnot0] at hstep
  injection hstep with heq
  exact Fin.succ_ne_zero v heq.symm

/-- **Subinterval single-car preference count**: for `π ∈ zeroPrependedOutcomes T t` and
`v : Fin t`, `|Pref(π_v)| = B(π_v) + F(π_v) + 1`. -/
theorem card_containedCarPrefSet {m t : ℕ} (k ℓ : ℕ) {T : Finset (Fin m)}
    {π : Fin (t + 1) → Fin (m + 1)} (hπ : π ∈ zeroPrependedOutcomes T t) (v : Fin t) :
    (containedCarPrefSet k ℓ π v).card =
      backPrefCount k ℓ π v.succ + fwdPrefCount k ℓ π v.succ + 1 := by
  have himg : (containedCarPrefSet k ℓ π v).image Fin.succ = carPrefSet k ℓ π v.succ := by
    ext x; simp only [Finset.mem_image, mem_containedCarPrefSet]
    refine ⟨fun ⟨a, ha, hx⟩ ↦ hx ▸ ha, fun hx ↦ ?_⟩
    rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨a, rfl⟩
    · exact absurd hx (zero_notMem_carPrefSet_of_apply_zero k ℓ
        (zeroPrependedOutcomes_apply_zero hπ) v)
    · exact ⟨a, hx, rfl⟩
  rw [← Finset.card_image_of_injective _ (Fin.succ_injective t), himg,
    card_carPrefSet k ℓ (zeroPrependedOutcomes_succ_pos hπ v)]

/-! ### Contained outcome fibers and subinterval outcome enumeration -/

/-- Order-preserving relabeling of outcome entries from `Fin (t + 1)` to `Fin (m + 1)` via
`T.orderEmbOfFin hT`, sending `0 ↦ 0` and `c.succ ↦ (T.orderEmbOfFin hT c).succ`. -/
def liftCarLabel {m t : ℕ} (T : Finset (Fin m)) (hT : T.card = t) : Fin (t + 1) → Fin (m + 1) :=
  Fin.cases 0 fun c ↦ (T.orderEmbOfFin hT c).succ

@[simp, grind =]
theorem liftCarLabel_zero {m t : ℕ} (T : Finset (Fin m)) (hT : T.card = t) :
    liftCarLabel T hT 0 = 0 := rfl

@[simp, grind =]
theorem liftCarLabel_succ {m t : ℕ} (T : Finset (Fin m)) (hT : T.card = t) (c : Fin t) :
    liftCarLabel T hT c.succ = (T.orderEmbOfFin hT c).succ := rfl

private theorem strictMono_liftCarLabel {m t : ℕ} (T : Finset (Fin m)) (hT : T.card = t) :
    StrictMono (liftCarLabel T hT) := by
  intro x y hxy
  rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨c, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ y with rfl | ⟨d, rfl⟩
  · exact absurd hxy (lt_irrefl 0)
  · simp
  · exact absurd hxy (not_lt_of_gt (Fin.succ_pos c))
  · exact Fin.succ_lt_succ_iff.mpr ((T.orderEmbOfFin hT).strictMono (Fin.succ_lt_succ_iff.mp hxy))

private theorem carPrefSet_comp_liftCarLabel {m t : ℕ} (T : Finset (Fin m)) (hT : T.card = t)
    (k ℓ : ℕ) (π' : Fin (t + 1) → Fin (t + 1)) (i : Fin (t + 1)) :
    carPrefSet k ℓ (liftCarLabel T hT ∘ π') i = carPrefSet k ℓ π' i := by
  have hpos : ∀ x : Fin (t + 1), 0 < (liftCarLabel T hT x : ℕ) ↔ 0 < (x : ℕ) := fun x ↦ by
    rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨c, rfl⟩ <;> simp
  have hprior : priorOccupied (liftCarLabel T hT ∘ π') i = priorOccupied π' i := by
    ext u; simp only [mem_priorOccupied, Function.comp_apply, hpos,
      (strictMono_liftCarLabel T hT).lt_iff_lt]
  ext a; simp only [mem_carPrefSet, Function.comp_apply, hpos, hprior]

/-- Canonical order-relabeling identification of `zeroPrependedOutcomes T t` with the outcomes in
`parkingOutcomes t (t + 1)` that leave spot `0` vacant. -/
theorem image_comp_liftCarLabel_filter_parkingOutcomes {m t : ℕ} (T : Finset (Fin m))
    (hT : T.card = t) :
    ((parkingOutcomes t (t + 1)).filter fun π' ↦ π' 0 = 0).image
        (fun π' ↦ liftCarLabel T hT ∘ π') =
      zeroPrependedOutcomes T t := by
  ext π
  simp only [Finset.mem_image, Finset.mem_filter, mem_parkingOutcomes, mem_zeroPrependedOutcomes,
    mem_carSubsetPerms]
  constructor
  · rintro ⟨π', ⟨hpo, h0⟩, rfl⟩
    let pos := posOfOutcome π' hpo
    have hne0 : ∀ c : Fin t, pos c ≠ 0 := fun c hc ↦
      Fin.succ_ne_zero c ((apply_posOfOutcome hpo c).symm.trans (hc ▸ h0))
    let p : Fin t → Fin t := fun c ↦ (pos c).pred (hne0 c)
    have hp_inj : Function.Injective p := fun c₁ c₂ h ↦ by
      have hs : (p c₁).succ = (p c₂).succ := congrArg Fin.succ h
      rw [Fin.succ_pred, Fin.succ_pred] at hs; exact pos.injective hs
    let e : Equiv.Perm (Fin t) := Equiv.ofBijective p (Finite.injective_iff_bijective.mp hp_inj)
    have hπ'_succ : ∀ v : Fin t, π' v.succ = (e.symm v).succ := fun v ↦ by
      have hsp := Fin.succ_pred (pos (e.symm v)) (hne0 (e.symm v))
      have hpv : (pos (e.symm v)).pred (hne0 (e.symm v)) = v := e.apply_symm_apply v
      rw [hpv] at hsp; rw [hsp]; exact apply_posOfOutcome hpo (e.symm v)
    refine ⟨T.orderEmbOfFin hT ∘ e.symm,
      ⟨(T.orderEmbOfFin hT).injective.comp e.symm.injective, ?_⟩, ?_⟩
    · rw [← Finset.image_image]
      have huniv : Finset.univ.image (e.symm : Fin t → Fin t) = Finset.univ := by
        ext c; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
        exact ⟨e c, e.symm_apply_apply c⟩
      rw [huniv, Finset.image_orderEmbOfFin_univ]
    · funext i; refine Fin.cases (by simp [h0]) (fun v ↦ by simp [hπ'_succ v]) i
  · rintro ⟨σ, ⟨hσ_inj, hσ_img⟩, rfl⟩
    have hr : ∀ v : Fin t, σ v ∈ Set.range (T.orderEmbOfFin hT) := fun v ↦ by
      rw [Finset.range_orderEmbOfFin, ← hσ_img]; exact Finset.mem_image_of_mem σ (Finset.mem_univ v)
    let τ : Fin t → Fin t := fun v ↦ (hr v).choose
    have hτ : ∀ v : Fin t, T.orderEmbOfFin hT (τ v) = σ v := fun v ↦ (hr v).choose_spec
    have hτ_inj : Function.Injective τ := fun v₁ v₂ h ↦
      hσ_inj ((hτ v₁).symm.trans (by rw [h, hτ v₂]))
    refine ⟨Fin.cons 0 fun v ↦ (τ v).succ, ⟨isParkingOutcome_iff.mpr fun c ↦ ?_, rfl⟩,
      funext fun i ↦ Fin.cases rfl (fun v ↦ by simp [hτ v]) i⟩
    obtain ⟨v, rfl⟩ := (Finite.injective_iff_bijective.mp hτ_inj).2 c
    refine ⟨v.succ, rfl, fun i hi ↦ ?_⟩
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨w, rfl⟩
    · exact absurd hi.symm (Fin.succ_ne_zero _)
    · exact congrArg Fin.succ (hτ_inj (Fin.succ_inj.mp hi))

/-- Contained outcome map on a `t`-spot subinterval with car set `T` (`|T| = t`), mapping `α` to
`some (liftCarLabel T hT ∘ π')` when `pullbackOutcome` of `fun c ↦ (α c).succ` on `Fin (t + 1)`
leaves spot `0` vacant (`π' 0 = 0`), and `none` otherwise. -/
def containedOutcome {m t : ℕ} (T : Finset (Fin m)) (hT : T.card = t) (k ℓ : ℕ)
    (α : Fin t → Fin t) : Option (Fin (t + 1) → Fin (m + 1)) :=
  match pullbackOutcome k ℓ (fun c ↦ (α c).succ) with
  | some π' => if π' 0 = 0 then some (liftCarLabel T hT ∘ π') else none
  | none => none

/-- Definitional unfolding of `containedOutcome`. -/
theorem containedOutcome_def {m t : ℕ} (T : Finset (Fin m)) (hT : T.card = t) (k ℓ : ℕ)
    (α : Fin t → Fin t) :
    containedOutcome T hT k ℓ α =
      match pullbackOutcome k ℓ (fun c ↦ (α c).succ) with
      | some π' => if π' 0 = 0 then some (liftCarLabel T hT ∘ π') else none
      | none => none := rfl

/-- `containedOutcome T hT k ℓ α` is `some _` iff `α ∈ containedPullbackPF t t k ℓ`. -/
@[simp, grind =]
theorem containedOutcome_isSome_iff {m t : ℕ} (T : Finset (Fin m)) (hT : T.card = t) (k ℓ : ℕ)
    (α : Fin t → Fin t) :
    (containedOutcome T hT k ℓ α).isSome ↔ α ∈ containedPullbackPF t t k ℓ := by
  rw [containedOutcome_def, mem_containedPullbackPF, isContainedPullbackPF_iff_notMem_zero]
  cases hp : pullbackPositions k ℓ (fun c ↦ (α c).succ) with
  | none =>
    have hout : pullbackOutcome k ℓ (fun c ↦ (α c).succ) = none := by simp [pullbackOutcome_def, hp]
    simp [hout]
  | some pos =>
    rw [pullbackOutcome_eq_some_outcomeOfPos hp]
    simp only [Option.some.injEq, exists_eq_left', outcomeOfPos_eq_zero_iff,
      Function.Embedding.coeFn_mk, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    split_ifs with hall <;> simp [hall]

/-- Every outcome produced by `containedOutcome T hT k ℓ` belongs to `zeroPrependedOutcomes T t`. -/
theorem mem_zeroPrependedOutcomes_of_containedOutcome_eq_some {m t k ℓ : ℕ} {T : Finset (Fin m)}
    {hT : T.card = t} {α : Fin t → Fin t} {π : Fin (t + 1) → Fin (m + 1)}
    (h : containedOutcome T hT k ℓ α = some π) : π ∈ zeroPrependedOutcomes T t := by
  rw [containedOutcome_def] at h
  cases hout : pullbackOutcome k ℓ (fun c ↦ (α c).succ) with
  | none => simp [hout] at h
  | some π' =>
    simp only [hout] at h; split_ifs at h with h0
    injection h with hπ; subst hπ
    rw [← image_comp_liftCarLabel_filter_parkingOutcomes T hT]
    exact Finset.mem_image.mpr ⟨π', Finset.mem_filter.mpr
      ⟨mem_parkingOutcomes_of_pullbackOutcome_eq_some hout, h0⟩, rfl⟩

/-- Contained outcome fiber `O⁻¹(π)` inside `containedPullbackPF t t k ℓ` for a zero-prepended
subinterval outcome `π : Fin (t + 1) → Fin (m + 1)`. -/
def containedOutcomeFiber {m t : ℕ} (T : Finset (Fin m)) (hT : T.card = t) (k ℓ : ℕ)
    (π : Fin (t + 1) → Fin (m + 1)) : Finset (Fin t → Fin t) :=
  (containedPullbackPF t t k ℓ).filter fun α ↦ containedOutcome T hT k ℓ α = some π

/-- Definitional unfolding of `containedOutcomeFiber`. -/
theorem containedOutcomeFiber_def {m t : ℕ} (T : Finset (Fin m)) (hT : T.card = t) (k ℓ : ℕ)
    (π : Fin (t + 1) → Fin (m + 1)) :
    containedOutcomeFiber T hT k ℓ π =
      (containedPullbackPF t t k ℓ).filter fun α ↦ containedOutcome T hT k ℓ α = some π := rfl

@[simp, grind =]
theorem mem_containedOutcomeFiber {m t k ℓ : ℕ} {T : Finset (Fin m)} {hT : T.card = t}
    {π : Fin (t + 1) → Fin (m + 1)} {α : Fin t → Fin t} :
    α ∈ containedOutcomeFiber T hT k ℓ π ↔ containedOutcome T hT k ℓ α = some π := by
  rw [containedOutcomeFiber_def, Finset.mem_filter, ← containedOutcome_isSome_iff T hT]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by simp [h], h⟩⟩

private theorem image_succ_containedOutcomeFiber {m t : ℕ} (T : Finset (Fin m)) (hT : T.card = t)
    (k ℓ : ℕ) {π' : Fin (t + 1) → Fin (t + 1)} (hπ' : π' ∈ parkingOutcomes t (t + 1))
    (h0 : π' 0 = 0) :
    (containedOutcomeFiber T hT k ℓ (liftCarLabel T hT ∘ π')).image (fun α c ↦ (α c).succ) =
      outcomeFiber t (t + 1) k ℓ π' := by
  have hpo := mem_parkingOutcomes.mp hπ'
  have hinj_lift := (strictMono_liftCarLabel T hT).injective
  ext β; simp only [Finset.mem_image, mem_containedOutcomeFiber, mem_outcomeFiber]
  constructor
  · rintro ⟨α, hα, rfl⟩
    rw [containedOutcome_def] at hα
    cases hout : pullbackOutcome k ℓ (fun c ↦ (α c).succ) with
    | none => simp [hout] at hα
    | some π'' =>
      simp only [hout] at hα; split_ifs at hα with h0''
      injection hα with heq
      exact congrArg some (funext fun i ↦ hinj_lift (congrFun heq i))
  · intro hβ
    have hall := (mem_outcomeFiber_iff_forall_mem_carPrefSet k ℓ hπ' β).mp (mem_outcomeFiber.mpr hβ)
    have hne0 : ∀ c : Fin t, β c ≠ 0 := fun c hc0 ↦ by
      have hmem := hc0 ▸ hall c
      rcases Fin.eq_zero_or_eq_succ (posOfOutcome π' hpo c) with hp0 | ⟨v, hv⟩
      · exact Fin.succ_ne_zero c (h0 ▸ hp0 ▸ apply_posOfOutcome hpo c).symm
      · exact zero_notMem_carPrefSet_of_apply_zero k ℓ h0 v (hv ▸ hmem)
    have heq : (fun c ↦ ((β c).pred (hne0 c)).succ) = β :=
      funext fun c ↦ Fin.succ_pred (β c) (hne0 c)
    refine ⟨fun c ↦ (β c).pred (hne0 c), ?_, heq⟩
    rw [containedOutcome_def, heq, hβ]; simp [h0]

/-- **Contained subinterval outcome fiber cardinality**: for `T : Finset (Fin m)` with `T.card = t`
and `π ∈ zeroPrependedOutcomes T t`, `|O⁻¹(π)| = ∏ v : Fin t, (B(π_v) + F(π_v) + 1)`. -/
theorem card_containedOutcomeFiber {m t : ℕ} (T : Finset (Fin m)) (hT : T.card = t) (k ℓ : ℕ)
    {π : Fin (t + 1) → Fin (m + 1)} (hπ : π ∈ zeroPrependedOutcomes T t) :
    (containedOutcomeFiber T hT k ℓ π).card =
      ∏ v : Fin t, (backPrefCount k ℓ π v.succ + fwdPrefCount k ℓ π v.succ + 1) := by
  rw [← image_comp_liftCarLabel_filter_parkingOutcomes T hT, Finset.mem_image] at hπ
  obtain ⟨π', hπ'_filt, rfl⟩ := hπ
  obtain ⟨hπ'_mem, h0⟩ := Finset.mem_filter.mp hπ'_filt
  have hinj_succ : Function.Injective (fun (α : Fin t → Fin t) c ↦ (α c).succ) :=
    fun α₁ α₂ h ↦ funext fun c ↦ Fin.succ_inj.mp (congrFun h c)
  rw [← Finset.card_image_of_injective _ hinj_succ,
    image_succ_containedOutcomeFiber T hT k ℓ hπ'_mem h0,
    card_outcomeFiber k ℓ hπ'_mem, Fin.prod_univ_succ]
  simp only [backPrefCount_of_eq_zero k ℓ h0, fwdPrefCount_of_eq_zero k ℓ h0, zero_add, one_mul,
    backPrefCount_def, fwdPrefCount_def, carPrefSet_comp_liftCarLabel]

/-- Contained outcome fibers for distinct zero-prepended outcome vectors are pairwise disjoint. -/
theorem pairwiseDisjoint_containedOutcomeFiber {m t : ℕ} (T : Finset (Fin m)) (hT : T.card = t)
    (k ℓ : ℕ) :
    (Set.univ : Set (Fin (t + 1) → Fin (m + 1))).PairwiseDisjoint
      (containedOutcomeFiber T hT k ℓ) := fun _ _ _ _ hne ↦
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    hne (Option.some.inj ((mem_containedOutcomeFiber.mp h₁).symm.trans
      (mem_containedOutcomeFiber.mp h₂)))

/-- The disjoint union of `containedOutcomeFiber T hT k ℓ π` over `π ∈ zeroPrependedOutcomes T t`
equals `containedPullbackPF t t k ℓ`. -/
theorem biUnion_containedOutcomeFiber {m t : ℕ} (T : Finset (Fin m)) (hT : T.card = t) (k ℓ : ℕ) :
    (zeroPrependedOutcomes T t).biUnion (containedOutcomeFiber T hT k ℓ) =
      containedPullbackPF t t k ℓ := by
  ext α; simp only [Finset.mem_biUnion, mem_containedOutcomeFiber,
    ← containedOutcome_isSome_iff T hT k ℓ α, Option.isSome_iff_exists]
  exact ⟨fun ⟨π, _, h⟩ ↦ ⟨π, h⟩,
    fun ⟨π, h⟩ ↦ ⟨π, mem_zeroPrependedOutcomes_of_containedOutcome_eq_some h, h⟩⟩

/-- **Counting contained `(k, ℓ)`-pullback `(t, t)`-parking functions by outcome fibers**:
for `T.card = t`, `|C_{t,t}(k, ℓ)| = ∑_{π ∈ mathfrak{T}_T} |O⁻¹(π)|`. -/
theorem card_containedPullbackPF_self_eq_sum_fiber {m t : ℕ} (T : Finset (Fin m)) (hT : T.card = t)
    (k ℓ : ℕ) :
    (containedPullbackPF t t k ℓ).card =
      ∑ π ∈ zeroPrependedOutcomes T t, (containedOutcomeFiber T hT k ℓ π).card := by
  rw [← biUnion_containedOutcomeFiber T hT k ℓ, Finset.card_biUnion]
  exact fun π₁ _ π₂ _ hne ↦
    pairwiseDisjoint_containedOutcomeFiber T hT k ℓ (Set.mem_univ π₁) (Set.mem_univ π₂) hne

/-- **Counting contained `(k, ℓ)`-pullback `(t, t)`-parking functions through outcomes**:
for `T.card = t`, `|C_{t,t}(k, ℓ)| = ∑_{π ∈ mathfrak{T}_T} ∏_{i=1}^t (B(π_i) + F(π_i) + 1)`. -/
theorem card_containedPullbackPF_self_eq_sum_outcomes {m t : ℕ} (T : Finset (Fin m))
    (hT : T.card = t) (k ℓ : ℕ) :
    (containedPullbackPF t t k ℓ).card =
      ∑ π ∈ zeroPrependedOutcomes T t,
        ∏ v : Fin t, (backPrefCount k ℓ π v.succ + fwdPrefCount k ℓ π v.succ + 1) :=
  (card_containedPullbackPF_self_eq_sum_fiber T hT k ℓ).trans
    (Finset.sum_congr rfl fun _ hπ ↦ card_containedOutcomeFiber T hT k ℓ hπ)

/-- On a subinterval of length `t ≤ n`, `C_{t,t}(k, n - 1) = C_{t,t}(k, t - 1)`. -/
theorem containedPullbackPF_kNaples_eq {t n : ℕ} (k : ℕ) (htn : t ≤ n) :
    containedPullbackPF t t k (n - 1) = containedPullbackPF t t k (t - 1) :=
  containedPullbackPF_eq_of_ge_ell k (Nat.sub_le_sub_right htn 1) le_rfl

/-- Fiber-sum enumeration of `C_{t,t}(k, n - 1)` over `zeroPrependedOutcomes T t`. -/
theorem card_containedPullbackPF_kNaples_eq_sum_fiber {m t : ℕ} (T : Finset (Fin m))
    (hT : T.card = t) (k n : ℕ) :
    (containedPullbackPF t t k (n - 1)).card =
      ∑ π ∈ zeroPrependedOutcomes T t, (containedOutcomeFiber T hT k (n - 1) π).card :=
  card_containedPullbackPF_self_eq_sum_fiber T hT k (n - 1)

/-- **Counting contained `k`-Naples `(t, t)`-parking functions (`ℓ = n - 1`) through outcomes**:
for `T.card = t`, `|C_{t,t}(k, n - 1)| = ∑_{π ∈ mathfrak{T}_T} ∏_{i=1}^t (B(π_i) + F(π_i) + 1)`. -/
theorem card_containedPullbackPF_kNaples_eq_sum_outcomes {m t : ℕ} (T : Finset (Fin m))
    (hT : T.card = t) (k n : ℕ) :
    (containedPullbackPF t t k (n - 1)).card =
      ∑ π ∈ zeroPrependedOutcomes T t,
        ∏ v : Fin t, (backPrefCount k (n - 1) π v.succ + fwdPrefCount k (n - 1) π v.succ + 1) :=
  card_containedPullbackPF_self_eq_sum_outcomes T hT k (n - 1)

/-- For `t ≤ n` and `T.card = t`, `|C_{t,t}(k, t - 1)|` equals the `(k, n - 1)`-outcome sum. -/
theorem card_containedPullbackPF_kNaples_self_eq_sum_outcomes {m t n : ℕ} (T : Finset (Fin m))
    (hT : T.card = t) (htn : t ≤ n) (k : ℕ) :
    (containedPullbackPF t t k (t - 1)).card =
      ∑ π ∈ zeroPrependedOutcomes T t,
        ∏ v : Fin t, (backPrefCount k (n - 1) π v.succ + fwdPrefCount k (n - 1) π v.succ + 1) := by
  rw [← containedPullbackPF_kNaples_eq k htn,
    card_containedPullbackPF_kNaples_eq_sum_outcomes T hT k n]

end Papers.arxiv_2503_17256
