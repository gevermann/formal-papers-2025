module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Barry, "$d$-orthogonal polynomials,
   Fuss-Catalan matrices and lattice paths", arXiv:2505.16718, https://arxiv.org/abs/2505.16718.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_16718.FussCatalanMatrices

import TauCeti.RingTheory.PowerSeries.SubstInv
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Planar Lattice Path Models for Fuss–Catalan–Riordan Arrays and Fuss–Catalan Matrices

This module formalizes Section 8 (including Figures 1 and 2) of Paul Barry, *$d$-orthogonal
polynomials, Fuss-Catalan matrices and lattice paths* (`arXiv:2505.16718v1`), under standard Lean
axioms.

## Main declarations

- **Fuss–Catalan and Fuss–Catalan–Riordan lattice path families**:
  `IsFCPath`, `FCPath`, `IsFCRPath`, `FCRPath`, `le_of_isFCRPath`, `isEmpty_fcrPath_of_lt`.
- **Planar shear equivalence and exact step-length invariant**:
  `fcPathEquivFCRPath`, `length_of_isFCPath`, `instFintypeFCPath`, `instFintypeFCRPath`.
- **Step recurrences and exact enumerations**:
  `card_fcPath_recurrence`, `fussCatalanMatrix_recurrence`,
  `card_fcPath`, `card_fcPath_eq_choose_div`,
  `card_fcrPath`, `card_fcrPath_eq_choose_div`,
  `fussCatalanRiordan_entry_recurrence`, `card_fcrPath_recurrence`.
- **Ternary and quaternary specializations and path-matrix tables**:
  `card_fcrPath_axis`, `card_fcrPath_three_axis`, `card_fcrPath_four_axis`,
  `ternary_fcrPath_table`, `ternary_fcPath_table`, `erratum_lines_1165_1166_card`.

## Source correspondence

- Section 8, lines 802–1193 (including Figures 1 `\label{Ter}` and 2 `\label{TerM}`):
  `IsFCPath`, `FCPath`, `IsFCRPath`, `FCRPath`, `fcPathEquivFCRPath`,
  `fussCatalanMatrix_recurrence`, `card_fcPath_recurrence`,
  `fussCatalanRiordan_entry_recurrence`, `card_fcrPath_recurrence`,
  `card_fcPath`, `card_fcrPath`, `card_fcrPath_axis`,
  `card_fcrPath_three_axis`, `card_fcrPath_four_axis`,
  `ternary_fcrPath_table`, `ternary_fcPath_table`, `erratum_lines_1165_1166_card`.

## Formalization Notes

- In Figure 2 (`\label{TerM}`, lines 1165–1166), two stray duplicate `\node` labels `1` are
  drawn near `(1, 1)` and `(2, 2)` alongside the true labels `2` and `12` at lines 1176 and 1182.
  Witnessed in `erratum_lines_1165_1166_card` and repaired across the grid in
  `ternary_fcPath_table`.
-/

@[expose] public section

namespace Papers.arxiv_2505_16718

open scoped PowerSeries

/-! ### 1. Planar Lattice Path Families and Shear Bijection -/

/-- Predicate asserting that `steps` is a Fuss–Catalan lattice path from `(0, 0)` to `(n, k)`
staying on or above the `x`-axis (`y ≥ 0`) with step set `{(0, 1), (1, 1 - r)}`. -/
def IsFCPath (r : ℤ) (n k : ℕ) (steps : List (ℤ × ℤ)) : Prop :=
  (∀ s ∈ steps, s = (0, 1) ∨ s = (1, 1 - r)) ∧
    StaysAboveXAxis steps ∧ latticeEndpoint steps = ((n : ℤ), (k : ℤ))

/-- Definitional unfolding of `IsFCPath`. -/
theorem isFCPath_def (r : ℤ) (n k : ℕ) (steps : List (ℤ × ℤ)) :
    IsFCPath r n k steps =
      ((∀ s ∈ steps, s = (0, 1) ∨ s = (1, 1 - r)) ∧
        StaysAboveXAxis steps ∧ latticeEndpoint steps = ((n : ℤ), (k : ℤ))) :=
  rfl

/-- Logical characterization of `IsFCPath`. -/
@[grind =]
theorem isFCPath_iff {r : ℤ} {n k : ℕ} {steps : List (ℤ × ℤ)} :
    IsFCPath r n k steps ↔
      (∀ s ∈ steps, s = (0, 1) ∨ s = (1, 1 - r)) ∧
        StaysAboveXAxis steps ∧ latticeEndpoint steps = ((n : ℤ), (k : ℤ)) :=
  Iff.rfl

/-- Decidability of `IsFCPath`. -/
instance instDecidableIsFCPath (r : ℤ) (n k : ℕ) (steps : List (ℤ × ℤ)) :
    Decidable (IsFCPath r n k steps) :=
  inferInstanceAs (Decidable ((∀ s ∈ steps, s = (0, 1) ∨ s = (1, 1 - r)) ∧
    StaysAboveXAxis steps ∧ latticeEndpoint steps = ((n : ℤ), (k : ℤ))))

/-- Type of Fuss–Catalan lattice paths from `(0, 0)` to `(n, k)` staying on or above the `x`-axis
with step set `{(0, 1), (1, 1 - r)}`. -/
abbrev FCPath (r : ℤ) (n k : ℕ) : Type :=
  { steps : List (ℤ × ℤ) // IsFCPath r n k steps }

/-- Predicate asserting that `steps` is a Fuss–Catalan–Riordan lattice path from `(0, 0)` to
`(n, k)` staying on or above the `x`-axis (`y ≥ 0`) with step set `{(1, 1), (2 - r, 1 - r)}`. -/
def IsFCRPath (r : ℤ) (n k : ℕ) (steps : List (ℤ × ℤ)) : Prop :=
  (∀ s ∈ steps, s = (1, 1) ∨ s = (2 - r, 1 - r)) ∧
    StaysAboveXAxis steps ∧ latticeEndpoint steps = ((n : ℤ), (k : ℤ))

/-- Definitional unfolding of `IsFCRPath`. -/
theorem isFCRPath_def (r : ℤ) (n k : ℕ) (steps : List (ℤ × ℤ)) :
    IsFCRPath r n k steps =
      ((∀ s ∈ steps, s = (1, 1) ∨ s = (2 - r, 1 - r)) ∧
        StaysAboveXAxis steps ∧ latticeEndpoint steps = ((n : ℤ), (k : ℤ))) :=
  rfl

/-- Logical characterization of `IsFCRPath`. -/
@[grind =]
theorem isFCRPath_iff {r : ℤ} {n k : ℕ} {steps : List (ℤ × ℤ)} :
    IsFCRPath r n k steps ↔
      (∀ s ∈ steps, s = (1, 1) ∨ s = (2 - r, 1 - r)) ∧
        StaysAboveXAxis steps ∧ latticeEndpoint steps = ((n : ℤ), (k : ℤ)) :=
  Iff.rfl

/-- Decidability of `IsFCRPath`. -/
instance instDecidableIsFCRPath (r : ℤ) (n k : ℕ) (steps : List (ℤ × ℤ)) :
    Decidable (IsFCRPath r n k steps) :=
  inferInstanceAs (Decidable ((∀ s ∈ steps, s = (1, 1) ∨ s = (2 - r, 1 - r)) ∧
    StaysAboveXAxis steps ∧ latticeEndpoint steps = ((n : ℤ), (k : ℤ))))

/-- Type of Fuss–Catalan–Riordan lattice paths from `(0, 0)` to `(n, k)` staying on or above the
`x`-axis with step set `{(1, 1), (2 - r, 1 - r)}`. -/
abbrev FCRPath (r : ℤ) (n k : ℕ) : Type :=
  { steps : List (ℤ × ℤ) // IsFCRPath r n k steps }

/-- Stepwise planar shear `(dx, dy) ↦ (dx + dy, dy)`. -/
def shearStep (s : ℤ × ℤ) : ℤ × ℤ := (s.1 + s.2, s.2)

/-- Unfolding formula for `shearStep`. -/
theorem shearStep_def (s : ℤ × ℤ) : shearStep s = (s.1 + s.2, s.2) := rfl

/-- First coordinate of `shearStep`. -/
@[simp, grind =]
theorem shearStep_fst (s : ℤ × ℤ) : (shearStep s).1 = s.1 + s.2 := rfl

/-- Second coordinate of `shearStep`. -/
@[simp, grind =]
theorem shearStep_snd (s : ℤ × ℤ) : (shearStep s).2 = s.2 := rfl

/-- Inverse stepwise planar shear `(dx, dy) ↦ (dx - dy, dy)`. -/
def unshearStep (s : ℤ × ℤ) : ℤ × ℤ := (s.1 - s.2, s.2)

/-- Unfolding formula for `unshearStep`. -/
theorem unshearStep_def (s : ℤ × ℤ) : unshearStep s = (s.1 - s.2, s.2) := rfl

/-- First coordinate of `unshearStep`. -/
@[simp, grind =]
theorem unshearStep_fst (s : ℤ × ℤ) : (unshearStep s).1 = s.1 - s.2 := rfl

/-- Second coordinate of `unshearStep`. -/
@[simp, grind =]
theorem unshearStep_snd (s : ℤ × ℤ) : (unshearStep s).2 = s.2 := rfl

private theorem unshearStep_shearStep (s : ℤ × ℤ) : unshearStep (shearStep s) = s :=
  Prod.ext (by dsimp [shearStep, unshearStep]; omega) rfl

private theorem shearStep_unshearStep (s : ℤ × ℤ) : shearStep (unshearStep s) = s :=
  Prod.ext (by dsimp [shearStep, unshearStep]; omega) rfl

private theorem latticeEndpoint_map_shearStep :
    ∀ l : List (ℤ × ℤ), latticeEndpoint (l.map shearStep) =
      ((latticeEndpoint l).1 + (latticeEndpoint l).2, (latticeEndpoint l).2)
  | [] => rfl
  | s :: tl => by
    rw [List.map_cons, latticeEndpoint_cons, latticeEndpoint_cons,
      latticeEndpoint_map_shearStep tl]
    exact Prod.ext (by dsimp [shearStep]; omega) rfl

private theorem latticeEndpoint_map_unshearStep :
    ∀ l : List (ℤ × ℤ), latticeEndpoint (l.map unshearStep) =
      ((latticeEndpoint l).1 - (latticeEndpoint l).2, (latticeEndpoint l).2)
  | [] => rfl
  | s :: tl => by
    rw [List.map_cons, latticeEndpoint_cons, latticeEndpoint_cons,
      latticeEndpoint_map_unshearStep tl]
    exact Prod.ext (by dsimp [unshearStep]; omega) rfl

private theorem staysAboveXAxis_map_shearStep {l : List (ℤ × ℤ)} :
    StaysAboveXAxis (l.map shearStep) ↔ StaysAboveXAxis l := by
  simp only [staysAboveXAxis_iff, List.length_map, ← List.map_take, latticeEndpoint_map_shearStep]

private theorem staysAboveXAxis_map_unshearStep {l : List (ℤ × ℤ)} :
    StaysAboveXAxis (l.map unshearStep) ↔ StaysAboveXAxis l := by
  simp only [staysAboveXAxis_iff, List.length_map, ← List.map_take,
    latticeEndpoint_map_unshearStep]

private theorem nonneg_fst_of_fcSteps {r : ℤ} :
    ∀ {l : List (ℤ × ℤ)}, (∀ s ∈ l, s = (0, 1) ∨ s = (1, 1 - r)) → 0 ≤ (latticeEndpoint l).1
  | [], _ => le_rfl
  | s :: tl, hs => by
    have htl := nonneg_fst_of_fcSteps (fun x hx ↦ hs x (List.mem_cons_of_mem s hx))
    rcases hs s List.mem_cons_self with rfl | rfl <;>
      (simp only [latticeEndpoint_cons, Prod.fst_add]; omega)

/-- Every Fuss–Catalan–Riordan lattice path to `(n, k)` satisfies `k ≤ n`. -/
theorem le_of_isFCRPath {r : ℤ} {n k : ℕ} {steps : List (ℤ × ℤ)} (h : IsFCRPath r n k steps) :
    k ≤ n := by
  have hfc : ∀ s ∈ steps.map unshearStep, s = (0, 1) ∨ s = (1, 1 - r) := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    rcases h.1 t ht with rfl | rfl
    · left; rfl
    · right; exact Prod.ext (by dsimp [unshearStep]; omega) rfl
  have h0 := nonneg_fst_of_fcSteps hfc
  rw [latticeEndpoint_map_unshearStep, h.2.2] at h0
  dsimp at h0
  omega

/-- Above the main diagonal (`n < k`), `FCRPath r n k` is empty for every `r : ℤ`. -/
theorem isEmpty_fcrPath_of_lt (r : ℤ) {n k : ℕ} (h : n < k) : IsEmpty (FCRPath r n k) :=
  ⟨fun p ↦ absurd (le_of_isFCRPath p.2) (not_le_of_gt h)⟩

/-- **Planar shear equivalence between `FCPath` and `FCRPath`.**
For every `r : ℤ` and `k ≤ n`, mapping each step `(dx, dy)` to `(dx + dy, dy)` gives a bijection
between Fuss–Catalan paths to `(n - k, k)` and Fuss–Catalan–Riordan paths to `(n, k)`. -/
def fcPathEquivFCRPath (r : ℤ) {n k : ℕ} (hkn : k ≤ n) :
    FCPath r (n - k) k ≃ FCRPath r n k where
  toFun p := ⟨p.1.map shearStep, by
    refine ⟨?_, staysAboveXAxis_map_shearStep.mpr p.2.2.1, ?_⟩
    · intro s hs
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
      rcases p.2.1 t ht with rfl | rfl
      · left; rfl
      · right; exact Prod.ext (by dsimp [shearStep]; omega) rfl
    · rw [latticeEndpoint_map_shearStep, p.2.2.2]
      exact Prod.ext (by dsimp; omega) rfl⟩
  invFun q := ⟨q.1.map unshearStep, by
    refine ⟨?_, staysAboveXAxis_map_unshearStep.mpr q.2.2.1, ?_⟩
    · intro s hs
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
      rcases q.2.1 t ht with rfl | rfl
      · left; rfl
      · right; exact Prod.ext (by dsimp [unshearStep]; omega) rfl
    · rw [latticeEndpoint_map_unshearStep, q.2.2.2]
      exact Prod.ext (by dsimp; omega) rfl⟩
  left_inv p := by
    ext1
    simp only [List.map_map, Function.comp_def, unshearStep_shearStep, List.map_id']
  right_inv q := by
    ext1
    simp only [List.map_map, Function.comp_def, shearStep_unshearStep, List.map_id']

/-- Underlying step list of `fcPathEquivFCRPath r hkn p`. -/
@[simp, grind =]
theorem fcPathEquivFCRPath_apply_val (r : ℤ) {n k : ℕ} (hkn : k ≤ n) (p : FCPath r (n - k) k) :
    (fcPathEquivFCRPath r hkn p).1 = p.1.map shearStep :=
  rfl

/-- Underlying step list of `(fcPathEquivFCRPath r hkn).symm q`. -/
@[simp, grind =]
theorem fcPathEquivFCRPath_symm_apply_val (r : ℤ) {n k : ℕ} (hkn : k ≤ n) (q : FCRPath r n k) :
    ((fcPathEquivFCRPath r hkn).symm q).1 = q.1.map unshearStep :=
  rfl

/-! ### 2. Step-Length Invariant and Computable Finiteness -/

private theorem length_eq_of_fcSteps {r : ℤ} :
    ∀ {l : List (ℤ × ℤ)}, (∀ s ∈ l, s = (0, 1) ∨ s = (1, 1 - r)) →
      (l.length : ℤ) = r * (latticeEndpoint l).1 + (latticeEndpoint l).2
  | [], _ => by simp
  | s :: tl, hs => by
    have ih := length_eq_of_fcSteps (fun x hx ↦ hs x (List.mem_cons_of_mem s hx))
    rcases hs s List.mem_cons_self with rfl | rfl <;>
      (simp only [List.length_cons, latticeEndpoint_cons, Prod.fst_add, Prod.snd_add];
       push_cast; linear_combination ih)

private theorem length_le_snd_of_nonpos {r : ℤ} (hr : r ≤ 0) :
    ∀ {l : List (ℤ × ℤ)}, (∀ s ∈ l, s = (0, 1) ∨ s = (1, 1 - r)) →
      (l.length : ℤ) ≤ (latticeEndpoint l).2
  | [], _ => le_rfl
  | s :: tl, hs => by
    have ih := length_le_snd_of_nonpos hr (fun x hx ↦ hs x (List.mem_cons_of_mem s hx))
    rcases hs s List.mem_cons_self with rfl | rfl <;>
      (simp only [List.length_cons, latticeEndpoint_cons, Prod.snd_add]; push_cast; omega)

/-- Every `FCPath (r : ℤ) n k` (`r : ℕ`) has exact step length `r * n + k`. -/
theorem length_of_isFCPath {r n k : ℕ} {steps : List (ℤ × ℤ)} (h : IsFCPath (r : ℤ) n k steps) :
    steps.length = r * n + k := by
  have hl := length_eq_of_fcSteps h.1
  rw [h.2.2] at hl
  dsimp at hl
  have hcast : ((steps.length : ℕ) : ℤ) = ((r * n + k : ℕ) : ℤ) := by
    push_cast
    exact hl
  exact Int.ofNat.inj hcast

private theorem length_le_of_isFCPath {r : ℤ} {n k : ℕ} {steps : List (ℤ × ℤ)}
    (h : IsFCPath r n k steps) : steps.length ≤ r.toNat * n + k := by
  rcases le_or_gt r 0 with hr | hr
  · have hl := length_le_snd_of_nonpos hr h.1
    rw [h.2.2] at hl
    dsimp at hl
    omega
  · have hEq : r = (r.toNat : ℤ) := (Int.toNat_of_nonneg hr.le).symm
    have h' : IsFCPath (r.toNat : ℤ) n k steps := hEq ▸ h
    exact (length_of_isFCPath h').le

/-- Finset of all words of exact length `L` over the two-element step alphabet `{a, b}`. -/
def twoStepWords (a b : ℤ × ℤ) : ℕ → Finset (List (ℤ × ℤ))
  | 0 => {[]}
  | L + 1 => (twoStepWords a b L).image (a :: ·) ∪ (twoStepWords a b L).image (b :: ·)

/-- Base equation `twoStepWords a b 0 = {[]}`. -/
@[simp, grind =]
theorem twoStepWords_zero (a b : ℤ × ℤ) : twoStepWords a b 0 = {[]} := rfl

/-- Step equation for `twoStepWords a b (L + 1)`. -/
@[simp, grind =]
theorem twoStepWords_succ (a b : ℤ × ℤ) (L : ℕ) :
    twoStepWords a b (L + 1) =
      (twoStepWords a b L).image (a :: ·) ∪ (twoStepWords a b L).image (b :: ·) :=
  rfl

private theorem mem_twoStepWords {a b : ℤ × ℤ} :
    ∀ {L : ℕ} {l : List (ℤ × ℤ)}, l.length = L → (∀ s ∈ l, s = a ∨ s = b) →
      l ∈ twoStepWords a b L
  | 0, [], _, _ => by simp
  | 0, _ :: _, hlen, _ => by simp at hlen
  | _ + 1, [], hlen, _ => by simp at hlen
  | L + 1, s :: tl, hlen, hs => by
    have htl := mem_twoStepWords (Nat.succ.inj hlen) (fun x hx ↦ hs x (List.mem_cons_of_mem s hx))
    rcases hs s List.mem_cons_self with rfl | rfl <;>
      simp only [twoStepWords_succ, Finset.mem_union] <;> [left; right] <;>
      exact Finset.mem_image.mpr ⟨tl, htl, rfl⟩

/-- Finset of all words of length `≤ B` over `{a, b}`. -/
def twoStepWordsLe (a b : ℤ × ℤ) (B : ℕ) : Finset (List (ℤ × ℤ)) :=
  (Finset.range (B + 1)).biUnion (twoStepWords a b)

/-- Unfolding formula for `twoStepWordsLe`. -/
theorem twoStepWordsLe_def (a b : ℤ × ℤ) (B : ℕ) :
    twoStepWordsLe a b B = (Finset.range (B + 1)).biUnion (twoStepWords a b) :=
  rfl

private theorem mem_twoStepWordsLe {a b : ℤ × ℤ} {B : ℕ} {l : List (ℤ × ℤ)}
    (hlen : l.length ≤ B) (hs : ∀ s ∈ l, s = a ∨ s = b) : l ∈ twoStepWordsLe a b B :=
  Finset.mem_biUnion.mpr ⟨l.length, Finset.mem_range.mpr (Nat.lt_succ_of_le hlen),
    mem_twoStepWords rfl hs⟩

/-- Computable `Fintype` structure on `FCPath r n k` for all `r : ℤ` and `n, k : ℕ`. -/
instance instFintypeFCPath (r : ℤ) (n k : ℕ) : Fintype (FCPath r n k) :=
  Fintype.ofEquiv
    (((twoStepWordsLe (0, 1) (1, 1 - r) (r.toNat * n + k)).filter (IsFCPath r n k)))
    { toFun := fun x ↦ ⟨x.1, by exact (Finset.mem_filter.mp x.2).2⟩
      invFun := fun x ↦ ⟨x.1, by
        exact Finset.mem_filter.mpr ⟨mem_twoStepWordsLe (length_le_of_isFCPath x.2) x.2.1, x.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Computable `Fintype` structure on `FCRPath r n k` for all `r : ℤ` and `n, k : ℕ`. -/
instance instFintypeFCRPath (r : ℤ) (n k : ℕ) : Fintype (FCRPath r n k) :=
  Fintype.ofEquiv
    (((twoStepWordsLe (1, 1) (2 - r, 1 - r) (r.toNat * (n - k) + k)).filter (IsFCRPath r n k)))
    { toFun := fun x ↦ ⟨x.1, by exact (Finset.mem_filter.mp x.2).2⟩
      invFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨by
        have hkn := le_of_isFCRPath x.2
        have hfc : IsFCPath r (n - k) k ((fcPathEquivFCRPath r hkn).symm x).1 :=
          ((fcPathEquivFCRPath r hkn).symm x).2
        have hlen : x.1.length ≤ r.toNat * (n - k) + k := by
          simpa [fcPathEquivFCRPath] using length_le_of_isFCPath hfc
        exact mem_twoStepWordsLe hlen x.2.1, x.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-! ### 3. Last-Step Decomposition, Recurrences, and Closed-Form Enumeration -/

private theorem staysAboveXAxis_snoc {l : List (ℤ × ℤ)} {s : ℤ × ℤ} :
    StaysAboveXAxis (l ++ [s]) ↔ StaysAboveXAxis l ∧ 0 ≤ (latticeEndpoint (l ++ [s])).2 := by
  constructor
  · intro h
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · have hi' : i ≤ (l ++ [s]).length := by rw [List.length_append, List.length_singleton]; omega
      have ht := h i hi'
      rwa [List.take_append_of_le_length hi] at ht
    · have ht := h (l ++ [s]).length le_rfl
      rwa [List.take_length] at ht
  · rintro ⟨hl, hend⟩ i hi
    rw [List.length_append, List.length_singleton] at hi
    rcases eq_or_lt_of_le hi with rfl | hlt
    · have htake : (l ++ [s]).take (l.length + 1) = l ++ [s] := by
        rw [← List.length_singleton (a := s), ← List.length_append, List.take_length]
      rwa [htake]
    · have hle : i ≤ l.length := Nat.lt_succ_iff.mp hlt
      rw [List.take_append_of_le_length hle]
      exact hl i hle

private theorem isFCPath_snoc_up {r : ℤ} {n k : ℕ} {l : List (ℤ × ℤ)} :
    IsFCPath r n (k + 1) (l ++ [(0, 1)]) ↔ IsFCPath r n k l := by
  simp only [isFCPath_iff, List.mem_append, List.mem_singleton, staysAboveXAxis_snoc,
    latticeEndpoint_append, latticeEndpoint_cons, latticeEndpoint_nil, Prod.ext_iff,
    Prod.fst_add, Prod.snd_add]
  constructor
  · rintro ⟨hs, ⟨hl, _⟩, hx, hy⟩
    dsimp at hx hy
    exact ⟨fun s hmem ↦ hs s (Or.inl hmem), hl, by omega, by omega⟩
  · rintro ⟨hs, hl, hx, hy⟩
    dsimp at hx hy ⊢
    refine ⟨fun s hmem ↦ hmem.elim (hs s) (fun h ↦ Or.inl h), ⟨hl, by omega⟩, by omega, by omega⟩

private theorem not_isFCPath_snoc_up_zero {r : ℤ} {n : ℕ} {l : List (ℤ × ℤ)} :
    ¬ IsFCPath r n 0 (l ++ [(0, 1)]) := by
  rintro ⟨_, hstay, hend⟩
  have hl := (staysAboveXAxis_snoc.mp hstay).1 l.length le_rfl
  rw [List.take_length] at hl
  have hy := congrArg Prod.snd hend
  rw [latticeEndpoint_append, latticeEndpoint_cons, latticeEndpoint_nil] at hy
  dsimp at hy
  omega

private theorem isFCPath_snoc_dn {r : ℕ} (hr : 1 ≤ r) {n k : ℕ} {l : List (ℤ × ℤ)} :
    IsFCPath (r : ℤ) (n + 1) k (l ++ [(1, 1 - (r : ℤ))]) ↔
      IsFCPath (r : ℤ) n (k + r - 1) l := by
  simp only [isFCPath_iff, List.mem_append, List.mem_singleton, staysAboveXAxis_snoc,
    latticeEndpoint_append, latticeEndpoint_cons, latticeEndpoint_nil, Prod.ext_iff,
    Prod.fst_add, Prod.snd_add]
  constructor
  · rintro ⟨hs, ⟨hl, _⟩, hx, hy⟩
    dsimp at hx hy
    exact ⟨fun s hmem ↦ hs s (Or.inl hmem), hl, by omega, by omega⟩
  · rintro ⟨hs, hl, hx, hy⟩
    dsimp at hx hy ⊢
    refine ⟨fun s hmem ↦ hmem.elim (hs s) (fun h ↦ Or.inr h), ⟨hl, by omega⟩, by omega, by omega⟩

private theorem not_isFCPath_snoc_dn_zero {r : ℤ} {k : ℕ} {l : List (ℤ × ℤ)} :
    ¬ IsFCPath r 0 k (l ++ [(1, 1 - r)]) := by
  rintro ⟨hs, _, hend⟩
  have h0 := nonneg_fst_of_fcSteps (r := r) (fun s hmem ↦ hs s (List.mem_append_left _ hmem))
  have hx := congrArg Prod.fst hend
  rw [latticeEndpoint_append, latticeEndpoint_cons, latticeEndpoint_nil] at hx
  dsimp at hx
  omega

private theorem dropLast_snoc {α : Type*} : ∀ (l : List α) (a : α), (l ++ [a]).dropLast = l
  | [], _ => rfl
  | _ :: tl, a => by
    have hne : tl ++ [a] ≠ [] := by simp
    exact (List.dropLast_cons_of_ne_nil hne).trans (congrArg _ (dropLast_snoc tl a))

private theorem getLast_snoc {α : Type*} :
    ∀ (l : List α) (a : α) (h : l ++ [a] ≠ []), (l ++ [a]).getLast h = a
  | [], _, _ => rfl
  | _ :: tl, a, _ => by
    have hne : tl ++ [a] ≠ [] := by simp
    exact (List.getLast_cons hne).trans (getLast_snoc tl a hne)

private def fcPathZeroZeroEquiv (r : ℕ) : FCPath (r : ℤ) 0 0 ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨[], ⟨by simp, staysAboveXAxis_nil, rfl⟩⟩
  left_inv p := Subtype.ext <|
    (List.eq_nil_of_length_eq_zero (by simpa using length_of_isFCPath p.2)).symm
  right_inv _ := rfl

private def fcPathZeroSuccEquiv (r k : ℕ) : FCPath (r : ℤ) 0 (k + 1) ≃ FCPath (r : ℤ) 0 k where
  toFun p := ⟨p.1.dropLast, by
    have hne : p.1 ≠ [] := by
      intro hnil
      have hl := length_of_isFCPath p.2
      simp [hnil] at hl
    have hsplit : p.1.dropLast ++ [p.1.getLast hne] = p.1 := List.dropLast_append_getLast hne
    have hmem : p.1.getLast hne ∈ p.1 := List.getLast_mem hne
    rcases p.2.1 _ hmem with hlast | hlast
    · have hp := p.2; rw [← hsplit, hlast] at hp
      exact isFCPath_snoc_up.mp hp
    · exfalso
      have hp := p.2; rw [← hsplit, hlast] at hp
      exact not_isFCPath_snoc_dn_zero hp⟩
  invFun q := ⟨q.1 ++ [(0, 1)], isFCPath_snoc_up.mpr q.2⟩
  left_inv p := Subtype.ext <| by
    have hne : p.1 ≠ [] := by
      intro hnil; have hl := length_of_isFCPath p.2; simp [hnil] at hl
    have hsplit : p.1.dropLast ++ [p.1.getLast hne] = p.1 := List.dropLast_append_getLast hne
    rcases p.2.1 _ (List.getLast_mem hne) with hlast | hlast
    · simpa [hlast] using hsplit
    · exfalso; have hp := p.2; rw [← hsplit, hlast] at hp; exact not_isFCPath_snoc_dn_zero hp
  right_inv q := Subtype.ext (dropLast_snoc q.1 (0, 1))

private def fcPathSuccZeroEquiv {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    FCPath (r : ℤ) (n + 1) 0 ≃ FCPath (r : ℤ) n (r - 1) where
  toFun p := ⟨p.1.dropLast, by
    have hne : p.1 ≠ [] := by
      intro hnil; have hl := length_of_isFCPath p.2; simp [hnil] at hl; omega
    have hsplit : p.1.dropLast ++ [p.1.getLast hne] = p.1 := List.dropLast_append_getLast hne
    rcases p.2.1 _ (List.getLast_mem hne) with hlast | hlast
    · exfalso; have hp := p.2; rw [← hsplit, hlast] at hp; exact not_isFCPath_snoc_up_zero hp
    · have hp := p.2; rw [← hsplit, hlast] at hp
      simpa using (isFCPath_snoc_dn hr).mp hp⟩
  invFun q := ⟨q.1 ++ [(1, 1 - (r : ℤ))], (isFCPath_snoc_dn hr).mpr (by simpa using q.2)⟩
  left_inv p := Subtype.ext <| by
    have hne : p.1 ≠ [] := by
      intro hnil; have hl := length_of_isFCPath p.2; simp [hnil] at hl; omega
    have hsplit : p.1.dropLast ++ [p.1.getLast hne] = p.1 := List.dropLast_append_getLast hne
    rcases p.2.1 _ (List.getLast_mem hne) with hlast | hlast
    · exfalso; have hp := p.2; rw [← hsplit, hlast] at hp; exact not_isFCPath_snoc_up_zero hp
    · simpa [hlast] using hsplit
  right_inv q := Subtype.ext (dropLast_snoc q.1 (1, 1 - (r : ℤ)))

private def fcPathSuccSuccEquiv {r : ℕ} (hr : 1 ≤ r) (n k : ℕ) :
    FCPath (r : ℤ) (n + 1) (k + 1) ≃
      FCPath (r : ℤ) (n + 1) k ⊕ FCPath (r : ℤ) n (k + r) where
  toFun p :=
    have hne : p.1 ≠ [] := by
      intro hnil; have hl := length_of_isFCPath p.2; simp [hnil] at hl
    if hlast : p.1.getLast hne = (0, 1) then
      Sum.inl ⟨p.1.dropLast, by
        have hsplit : p.1.dropLast ++ [p.1.getLast hne] = p.1 := List.dropLast_append_getLast hne
        have hp := p.2; rw [← hsplit, hlast] at hp
        exact isFCPath_snoc_up.mp hp⟩
    else
      Sum.inr ⟨p.1.dropLast, by
        have hsplit : p.1.dropLast ++ [p.1.getLast hne] = p.1 := List.dropLast_append_getLast hne
        have hdn : p.1.getLast hne = (1, 1 - (r : ℤ)) :=
          (p.2.1 _ (List.getLast_mem hne)).resolve_left hlast
        have hp := p.2; rw [← hsplit, hdn] at hp
        have h1 := (isFCPath_snoc_dn hr).mp hp
        rwa [show k + 1 + r - 1 = k + r by omega] at h1⟩
  invFun s := match s with
    | Sum.inl q => ⟨q.1 ++ [(0, 1)], isFCPath_snoc_up.mpr q.2⟩
    | Sum.inr ⟨l, hq⟩ => ⟨l ++ [(1, 1 - (r : ℤ))], by
        rw [← show k + 1 + r - 1 = k + r by omega] at hq
        exact (isFCPath_snoc_dn hr).mpr hq⟩
  left_inv p := by
    have hne : p.1 ≠ [] := by
      intro hnil; have hl := length_of_isFCPath p.2; simp [hnil] at hl
    have hsplit : p.1.dropLast ++ [p.1.getLast hne] = p.1 := List.dropLast_append_getLast hne
    dsimp only
    split_ifs with hlast
    · exact Subtype.ext (by simpa [hlast] using hsplit)
    · have hdn : p.1.getLast hne = (1, 1 - (r : ℤ)) :=
        (p.2.1 _ (List.getLast_mem hne)).resolve_left hlast
      exact Subtype.ext (by simpa [hdn] using hsplit)
  right_inv s := by
    rcases s with q | q
    · dsimp only
      have hlast : (q.1 ++ [(0, 1)]).getLast (by simp) = (0, 1) :=
        getLast_snoc q.1 (0, 1) (by simp)
      split_ifs with h
      · exact congrArg Sum.inl (Subtype.ext (dropLast_snoc q.1 (0, 1)))
      · exact absurd hlast h
    · dsimp only
      have hlast : (q.1 ++ [(1, 1 - (r : ℤ))]).getLast (by simp) ≠ (0, 1) := by
        rw [getLast_snoc q.1 (1, 1 - (r : ℤ)) (by simp)]
        intro h; have h1 := congrArg Prod.fst h; simp at h1
      split_ifs with h
      · exact absurd h hlast
      · exact congrArg Sum.inr (Subtype.ext (dropLast_snoc q.1 (1, 1 - (r : ℤ))))

/-- **Step recurrence for Fuss–Catalan lattice path counts (`r ≥ 1`).** -/
theorem card_fcPath_recurrence {r : ℕ} (hr : 1 ≤ r) (n k : ℕ) :
    Fintype.card (FCPath (r : ℤ) 0 k) = 1 ∧
    Fintype.card (FCPath (r : ℤ) (n + 1) 0) = Fintype.card (FCPath (r : ℤ) n (r - 1)) ∧
    Fintype.card (FCPath (r : ℤ) (n + 1) (k + 1)) =
      Fintype.card (FCPath (r : ℤ) (n + 1) k) + Fintype.card (FCPath (r : ℤ) n (k + r)) := by
  refine ⟨?_, Fintype.card_congr (fcPathSuccZeroEquiv hr n), ?_⟩
  · induction k with
    | zero => exact (Fintype.card_congr (fcPathZeroZeroEquiv r)).trans Fintype.card_unit
    | succ m ih => exact (Fintype.card_congr (fcPathZeroSuccEquiv r m)).trans ih
  · rw [Fintype.card_congr (fcPathSuccSuccEquiv hr n k), Fintype.card_sum]

/-- **Step recurrence for `fussCatalanMatrix` (`r ≥ 1`).**
Over any commutative ring `R`, `FC(0, k; r) = 1`, `FC(n + 1, 0; r) = FC(n, r - 1; r)`, and
`FC(n + 1, k + 1; r) = FC(n + 1, k; r) + FC(n, k + r; r)`. -/
theorem fussCatalanMatrix_recurrence (R : Type*) [CommRing R] {r : ℕ} (hr : 1 ≤ r) (n k : ℕ) :
    fussCatalanMatrix R (r : ℤ) 0 k = 1 ∧
    fussCatalanMatrix R (r : ℤ) (n + 1) 0 = fussCatalanMatrix R (r : ℤ) n (r - 1) ∧
    fussCatalanMatrix R (r : ℤ) (n + 1) (k + 1) =
      fussCatalanMatrix R (r : ℤ) (n + 1) k + fussCatalanMatrix R (r : ℤ) n (k + r) := by
  have hG : fussCatalanSeries R (r : ℤ) =
      1 + PowerSeries.X * fussCatalanSeries R (r : ℤ) ^ r := by
    have h := fussCatalanSeries_eq R (r : ℤ)
    rwa [zpow_natCast, Units.val_pow_eq_pow_val, val_fussCatalanUnit] at h
  refine ⟨?_, ?_, ?_⟩
  · rw [fussCatalanMatrix_eq_coeff_pow, PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
      constantCoeff_fussCatalanSeries, one_pow]
  · rw [fussCatalanMatrix_eq_coeff_pow, pow_one, fussCatalanMatrix_eq_coeff_pow,
      Nat.sub_add_cancel hr]
    conv_lhs => rw [hG]
    rw [map_add, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n), zero_add,
      PowerSeries.coeff_succ_X_mul]
  · simp only [fussCatalanMatrix_eq_coeff_pow]
    have hpow : fussCatalanSeries R (r : ℤ) ^ (k + 2) =
        fussCatalanSeries R (r : ℤ) ^ (k + 1) +
          PowerSeries.X * fussCatalanSeries R (r : ℤ) ^ (k + r + 1) := by
      calc
        fussCatalanSeries R (r : ℤ) ^ (k + 2)
          = fussCatalanSeries R (r : ℤ) * fussCatalanSeries R (r : ℤ) ^ (k + 1) := by
              rw [pow_succ']
        _ = (1 + PowerSeries.X * fussCatalanSeries R (r : ℤ) ^ r) *
              fussCatalanSeries R (r : ℤ) ^ (k + 1) := by
              conv_lhs => arg 1; rw [hG]
        _ = fussCatalanSeries R (r : ℤ) ^ (k + 1) +
              PowerSeries.X *
                (fussCatalanSeries R (r : ℤ) ^ r * fussCatalanSeries R (r : ℤ) ^ (k + 1)) := by
              ring
        _ = fussCatalanSeries R (r : ℤ) ^ (k + 1) +
              PowerSeries.X * fussCatalanSeries R (r : ℤ) ^ (k + r + 1) := by
              rw [← pow_add, show r + (k + 1) = k + r + 1 by omega]
    rw [show k + 1 + 1 = k + 2 by omega, hpow, map_add, PowerSeries.coeff_succ_X_mul]

/-- **Exact enumeration of Fuss–Catalan lattice paths (`FCPath`) by `fussCatalanMatrix`.**
For every `r ≥ 1`, all `n, k : ℕ`, and any commutative ring `R`, the number of lattice paths from
`(0, 0)` to `(n, k)` staying on or above the `x`-axis with step set `{(0, 1), (1, 1 - r)}` equals
`fussCatalanMatrix R r n k`. -/
theorem card_fcPath (R : Type*) [CommRing R] {r : ℕ} (hr : 1 ≤ r) (n k : ℕ) :
    (Fintype.card (FCPath (r : ℤ) n k) : R) = fussCatalanMatrix R (r : ℤ) n k := by
  have hnat : ∀ L : ℕ, ∀ a b : ℕ, r * a + b = L →
      (Fintype.card (FCPath (r : ℤ) a b) : R) = fussCatalanMatrix R (r : ℤ) a b := by
    intro L
    induction L using Nat.strongRecOn with
    | ind L ih =>
      intro a b hL
      cases a with
      | zero =>
        rw [(card_fcPath_recurrence hr 0 b).1, (fussCatalanMatrix_recurrence R hr 0 b).1,
          Nat.cast_one]
      | succ a' =>
        cases b with
        | zero =>
          have hlt : r * a' + (r - 1) < L := by
            have : r * (a' + 1) + 0 = r * a' + r := by ring
            omega
          rw [(card_fcPath_recurrence hr a' 0).2.1, (fussCatalanMatrix_recurrence R hr a' 0).2.1,
            ih _ hlt a' (r - 1) rfl]
        | succ b' =>
          have hlt1 : r * (a' + 1) + b' < L := by omega
          have hlt2 : r * a' + (b' + r) < L := by
            have : r * (a' + 1) + (b' + 1) = r * a' + (b' + r) + 1 := by ring
            omega
          rw [(card_fcPath_recurrence hr a' b').2.2, Nat.cast_add,
            (fussCatalanMatrix_recurrence R hr a' b').2.2,
            ih _ hlt1 (a' + 1) b' rfl, ih _ hlt2 a' (b' + r) rfl]
  exact hnat (r * n + k) n k rfl

/-- **Closed-form natural-number count of `FCPath`.** -/
theorem card_fcPath_eq_choose_div {r : ℕ} (hr : 1 ≤ r) (n k : ℕ) :
    Fintype.card (FCPath (r : ℤ) n k) =
      ((k + 1) * (r * n + k + 1).choose n) / (r * n + k + 1) := by
  have h := card_fcPath ℤ hr n k
  rw [fussCatalanMatrix_natCast_apply ℤ r n k] at h
  exact Int.ofNat.inj h

/-- **Exact enumeration of Fuss–Catalan–Riordan lattice paths (`FCRPath`) by
`fussCatalanRiordan`.**
For every `r ≥ 1`, all `n, k : ℕ`, and any commutative ring `R`, the number of lattice paths from
`(0, 0)` to `(n, k)` staying on or above the `x`-axis with step set `{(1, 1), (2 - r, 1 - r)}`
equals `(fussCatalanRiordan R r).entry n k`. -/
theorem card_fcrPath (R : Type*) [CommRing R] {r : ℕ} (hr : 1 ≤ r) (n k : ℕ) :
    (Fintype.card (FCRPath (r : ℤ) n k) : R) = (fussCatalanRiordan R (r : ℤ)).entry n k := by
  rcases le_or_gt k n with hkn | hlt
  · rw [← Fintype.card_congr (fcPathEquivFCRPath (r : ℤ) hkn), card_fcPath R hr (n - k) k,
      fussCatalanMatrix_apply, Nat.sub_add_cancel hkn]
  · have hempty := isEmpty_fcrPath_of_lt (r : ℤ) hlt
    rw [@Fintype.card_eq_zero _ _ hempty, Nat.cast_zero,
      (fussCatalanRiordan R (r : ℤ)).entry_eq_zero_of_lt hlt]

/-- **Closed-form natural-number count of `FCRPath`.** -/
theorem card_fcrPath_eq_choose_div {r : ℕ} (hr : 1 ≤ r) (n k : ℕ) :
    Fintype.card (FCRPath (r : ℤ) n k) =
      if k ≤ n then
        ((k + 1) * (r * (n - k) + k + 1).choose (n - k)) / (r * (n - k) + k + 1)
      else 0 := by
  have h := card_fcrPath ℤ hr n k
  rw [fussCatalanRiordan_natCast_entry ℤ r n k] at h
  split_ifs at h ⊢ <;> exact Int.ofNat.inj h

private theorem fussCatalanRiordan_entry_self (R : Type*) [CommRing R] (r : ℤ) (m : ℕ) :
    (fussCatalanRiordan R r).entry m m = 1 := by
  have h := fussCatalanMatrix_eq_coeff_pow R r 0 m
  rw [fussCatalanMatrix_apply, zero_add, PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
    constantCoeff_fussCatalanSeries, one_pow] at h
  exact h

/-- **Two-step matrix recurrence for `fussCatalanRiordan` (`r ≥ 2`).**
Over any commutative ring `R`, for all `r ≥ 2` and `(n, k) ≠ (0, 0)`,
`d_{n, k} = d_{n - 1, k - 1} + d_{n + r - 2, k + r - 1}` (with `d_{n - 1, k - 1} = 0` on the axes
`n = 0` or `k = 0`). -/
theorem fussCatalanRiordan_entry_recurrence (R : Type*) [CommRing R] {r : ℕ} (hr : 2 ≤ r)
    {n k : ℕ} (hne : (n, k) ≠ (0, 0)) :
    (fussCatalanRiordan R (r : ℤ)).entry n k =
      (if 1 ≤ n ∧ 1 ≤ k then (fussCatalanRiordan R (r : ℤ)).entry (n - 1) (k - 1) else 0) +
        (fussCatalanRiordan R (r : ℤ)).entry (n + r - 2) (k + r - 1) := by
  have hr1 : 1 ≤ r := by omega
  rcases lt_or_ge n k with hlt | hkn
  · rw [(fussCatalanRiordan R (r : ℤ)).entry_eq_zero_of_lt hlt,
      (fussCatalanRiordan R (r : ℤ)).entry_eq_zero_of_lt (by omega : n + r - 2 < k + r - 1),
      add_zero]
    split_ifs with h1
    · exact ((fussCatalanRiordan R (r : ℤ)).entry_eq_zero_of_lt (by omega)).symm
    · rfl
  · rcases eq_or_lt_of_le hkn with hEq | hstrict
    · subst hEq
      have hk1 : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · exact absurd rfl hne
        · exact hpos
      rw [ite_eq_left ⟨hk1, hk1⟩, fussCatalanRiordan_entry_self, fussCatalanRiordan_entry_self,
        (fussCatalanRiordan R (r : ℤ)).entry_eq_zero_of_lt (by omega : k + r - 2 < k + r - 1),
        add_zero]
    · obtain ⟨m, hm⟩ : ∃ m, n - k = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      have hn_eq : n = m + 1 + k := by omega
      cases k with
      | zero =>
        rw [ite_eq_right (by omega), zero_add, hn_eq, add_zero, zero_add]
        have hrec := (fussCatalanMatrix_recurrence R hr1 m 0).2.1
        rw [fussCatalanMatrix_apply, add_zero, fussCatalanMatrix_apply] at hrec
        have hidx : m + (r - 1) = m + 1 + 0 + r - 2 := by omega
        rwa [hidx] at hrec
      | succ k' =>
        have h1 : 1 ≤ n ∧ 1 ≤ k' + 1 := ⟨by omega, by omega⟩
        rw [ite_eq_left h1, Nat.add_sub_cancel]
        have hrec := (fussCatalanMatrix_recurrence R hr1 m k').2.2
        rw [fussCatalanMatrix_apply, fussCatalanMatrix_apply, fussCatalanMatrix_apply] at hrec
        have hi1 : m + 1 + (k' + 1) = n := by omega
        have hi2 : m + 1 + k' = n - 1 := by omega
        have hi3 : m + (k' + r) = n + r - 2 := by omega
        have hi4 : k' + r = k' + 1 + r - 1 := by omega
        rwa [hi1, hi2, hi3, hi4] at hrec

/-- **Two-step recurrence for `FCRPath` counts (`r ≥ 2`).** -/
theorem card_fcrPath_recurrence {r : ℕ} (hr : 2 ≤ r) {n k : ℕ} (hne : (n, k) ≠ (0, 0)) :
    Fintype.card (FCRPath (r : ℤ) n k) =
      (if 1 ≤ n ∧ 1 ≤ k then Fintype.card (FCRPath (r : ℤ) (n - 1) (k - 1)) else 0) +
        Fintype.card (FCRPath (r : ℤ) (n + r - 2) (k + r - 1)) := by
  have hr1 : 1 ≤ r := by omega
  have h := fussCatalanRiordan_entry_recurrence ℤ hr hne
  rw [← card_fcrPath ℤ hr1 n k, ← card_fcrPath ℤ hr1 (n + r - 2) (k + r - 1)] at h
  split_ifs at h ⊢ with h1
  · rw [← card_fcrPath ℤ hr1 (n - 1) (k - 1), ← Nat.cast_add] at h
    exact Int.ofNat.inj h
  · rw [zero_add] at h ⊢
    exact Int.ofNat.inj h

/-! ### 4. Ternary and Quaternary Axis Specializations and Path Tables -/

/-- **Axis enumeration of `FCRPath` (`k = 0`) by Fuss–Catalan numbers.**
For every `r ≥ 1` and `n : ℕ`, the number of lattice paths from `(0, 0)` to `(n, 0)` staying on or
above the `x`-axis with step set `{(1, 1), (2 - r, 1 - r)}` equals
`(r * n).choose n / ((r - 1) * n + 1)`. -/
theorem card_fcrPath_axis {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    Fintype.card (FCRPath (r : ℤ) n 0) = (r * n).choose n / ((r - 1) * n + 1) := by
  have hcard : Fintype.card (FCRPath (r : ℤ) n 0) = Nat.raneyCatalan r n := by
    rw [card_fcrPath_eq_choose_div hr n 0, ite_eq_left (Nat.zero_le n), Nat.sub_zero,
      Nat.zero_add, one_mul, add_zero, ← Nat.raneyCatalan_def]
  rw [hcard]
  have hpos1 : 0 < r * n + 1 := Nat.succ_pos _
  have hpos2 : 0 < (r - 1) * n + 1 := Nat.succ_pos _
  have hsymm1 : r * n + 1 = n + ((r - 1) * n + 1) := by
    have : (r - 1 + 1) * n = r * n := by rw [Nat.sub_add_cancel hr]
    calc r * n + 1 = (r - 1 + 1) * n + 1 := by rw [this]
      _ = n + ((r - 1) * n + 1) := by ring
  have hsymm2 : r * n = n + (r - 1) * n := by omega
  have hmul : ((r - 1) * n + 1) * Nat.raneyCatalan r n = (r * n).choose n := by
    apply Nat.eq_of_mul_eq_mul_left hpos1
    calc
      (r * n + 1) * (((r - 1) * n + 1) * Nat.raneyCatalan r n)
        = ((r - 1) * n + 1) * ((r * n + 1) * Nat.raneyCatalan r n) := by ring
      _ = (r * n + 1).choose ((r - 1) * n + 1) * ((r - 1) * n + 1) := by
          rw [Nat.mul_raneyCatalan_eq_choose, mul_comm,
            ← Nat.choose_symm_of_eq_add hsymm1]
      _ = (r * n + 1) * (r * n).choose ((r - 1) * n) :=
          (Nat.add_one_mul_choose_eq (r * n) ((r - 1) * n)).symm
      _ = (r * n + 1) * (r * n).choose n := by
          rw [← Nat.choose_symm_of_eq_add hsymm2]
  exact (Nat.div_eq_of_eq_mul_right hpos2 hmul.symm).symm

/-- **Ternary lattice-path enumeration (`r = 3`).**
Lattice paths from `(0, 0)` to `(n, 0)` staying on or above the `x`-axis with step set
`{(1, 1), (-1, -2)}` are enumerated by `t_n = (3 * n).choose n / (2 * n + 1)`. -/
theorem card_fcrPath_three_axis (n : ℕ) :
    Fintype.card (FCRPath 3 n 0) = (3 * n).choose n / (2 * n + 1) :=
  card_fcrPath_axis (r := 3) (by omega) n

/-- **Quaternary lattice-path enumeration (`r = 4`).**
Lattice paths from `(0, 0)` to `(n, 0)` staying on or above the `x`-axis with step set
`{(1, 1), (-2, -3)}` are enumerated by `q_n = (4 * n).choose n / (3 * n + 1)`. -/
theorem card_fcrPath_four_axis (n : ℕ) :
    Fintype.card (FCRPath 4 n 0) = (4 * n).choose n / (3 * n + 1) :=
  card_fcrPath_axis (r := 4) (by omega) n

/-- Concrete `7 × 7` lattice-path table for `FCRPath 3` (step set `{(1, 1), (-1, -2)}`). -/
theorem ternary_fcrPath_table :
    Matrix.of (fun i j : Fin 7 ↦ Fintype.card (FCRPath 3 i.1 j.1)) =
      !![1, 0, 0, 0, 0, 0, 0; 1, 1, 0, 0, 0, 0, 0; 3, 2, 1, 0, 0, 0, 0;
         12, 7, 3, 1, 0, 0, 0; 55, 30, 12, 4, 1, 0, 0; 273, 143, 55, 18, 5, 1, 0;
         1428, 728, 273, 88, 25, 6, 1] := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.of_apply]
  have hc := card_fcrPath_eq_choose_div (r := 3) (by omega) i.1 j.1
  change Fintype.card (FCRPath 3 i.1 j.1) = _ at hc
  rw [hc]
  fin_cases i <;> fin_cases j <;> decide

/-- Concrete `6 × 6` lattice-path table for `FCPath 3` (step set `{(0, 1), (1, -2)}`). -/
theorem ternary_fcPath_table :
    Matrix.of (fun i j : Fin 6 ↦ Fintype.card (FCPath 3 i.1 j.1)) =
      !![1, 1, 1, 1, 1, 1; 1, 2, 3, 4, 5, 6; 3, 7, 12, 18, 25, 33;
         12, 30, 55, 88, 130, 182; 55, 143, 273, 455, 700, 1020;
         273, 728, 1428, 2448, 3876, 5814] := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.of_apply]
  have hc := card_fcPath_eq_choose_div (r := 3) (by omega) i.1 j.1
  change Fintype.card (FCPath 3 i.1 j.1) = _ at hc
  rw [hc]
  fin_cases i <;> fin_cases j <;> decide

/-- Counterexample witness for the stray duplicate `1` vertex labels near `(1, 1)` and `(2, 2)` in
the ternary Fuss–Catalan lattice-path grid. -/
theorem erratum_lines_1165_1166_card :
    Fintype.card (FCPath 3 1 1) = 2 ∧
      Fintype.card (FCPath 3 1 1) ≠ 1 ∧
      Fintype.card (FCPath 3 2 2) = 12 ∧
      Fintype.card (FCPath 3 2 2) ≠ 1 := by
  have h11 : Fintype.card (FCPath 3 1 1) = 2 := by
    simpa using card_fcPath_eq_choose_div (r := 3) (by omega) 1 1
  have h22 : Fintype.card (FCPath 3 2 2) = 12 := by
    have h := card_fcPath_eq_choose_div (r := 3) (by omega) 2 2
    change Fintype.card (FCPath 3 2 2) = _ at h
    rw [h]
    decide
  rw [h11, h22]
  decide

end Papers.arxiv_2505_16718
