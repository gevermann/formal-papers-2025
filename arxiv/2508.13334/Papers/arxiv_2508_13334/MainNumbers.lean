module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Ducourtial, "A higher arithmetic on
   the ordinals", arXiv:2508.13334, https://arxiv.org/abs/2508.13334v3. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.SetTheory.Ordinal.Enum
public import Papers.arxiv_2508_13334.OrdinalHyperop

/-!
# Infinite Main Numbers and Main-Number Conjecture

This module formalizes the infinite main numbers of ordinal hyperoperations and the open
main-number conjecture from Section 1 of Adrian Ducourtial's *"A higher arithmetic on the
ordinals"* (`arXiv:2508.13334` v3, `main.tex` line 33), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_13334.infiniteMainNumbers`: the set of infinite main numbers `o ≥ ω` of a
  binary ordinal operation `op`.
- `Papers.arxiv_2508_13334.infiniteMainNumber`: the enumerating function `α ↦ μ_n(α)` of the
  infinite main numbers of the 0-indexed hyperoperation `ordinalHyperop n`.
- `Papers.arxiv_2508_13334.MainNumberConjecture`: Ducourtial's open conjecture that
  `infiniteMainNumber n α = ordinalHyperop (n + 1) ω (ω ^ α)` for all `n : ℕ` (`n ∈ ω`) and all
  ordinals `α`.
- `Papers.arxiv_2508_13334.omega0_mem_infiniteMainNumbers`,
  `Papers.arxiv_2508_13334.infiniteMainNumber_zero_eq_omega0`,
  `Papers.arxiv_2508_13334.infiniteMainNumber_zero`: proof of the `α = 0` base case of the
  main-number conjecture for every `n : ℕ`.
- `Papers.arxiv_2508_13334.infiniteMainNumber_zero_index`,
  `Papers.arxiv_2508_13334.infiniteMainNumber_one`: proofs of the main-number conjecture for
  `n = 0` (addition) and `n = 1` (multiplication).

## Source correspondence

Formalizes `main.tex`, Section 1 (line 33), with 0-indexed
operations `ordinalHyperop n` (`n ∈ ω`):

- Infinite main numbers and enumeration: `infiniteMainNumbers`, `infiniteMainNumber`,
  `infiniteMainNumber_strictMono`, `infiniteMainNumber_mem`, `range_infiniteMainNumber`,
  `infiniteMainNumber_eq_iff`.
- Open main-number conjecture: `MainNumberConjecture`, `mainNumberConjecture_iff`.
- Verified base cases (`α = 0` for all `n : ℕ`, and all `α` for `n = 0, 1`):
  `omega0_mem_infiniteMainNumbers`, `infiniteMainNumber_zero_eq_omega0`,
  `infiniteMainNumber_zero`, `infiniteMainNumber_zero_index`, `infiniteMainNumber_one`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2508_13334

open Ordinal
open scoped Ordinal

universe u

/-! ### Infinite main numbers and main-number conjecture -/

/-- The set of infinite main numbers of a binary ordinal operation `op`: all ordinals `o ≥ ω`
whose initial segment `Set.Iio o` is closed under `op`. -/
def infiniteMainNumbers (op : Ordinal.{u} → Ordinal.{u} → Ordinal.{u}) : Set Ordinal.{u} :=
  { o | ω ≤ o ∧ Ordinal.IsPrincipal op o }

/-- Membership characterization for `infiniteMainNumbers`. -/
@[simp, grind =]
theorem mem_infiniteMainNumbers_iff {op : Ordinal.{u} → Ordinal.{u} → Ordinal.{u}}
    {o : Ordinal.{u}} :
    o ∈ infiniteMainNumbers op ↔ ω ≤ o ∧ Ordinal.IsPrincipal op o :=
  Iff.rfl

/-- The set of infinite main numbers of any ordinal binary operation is unbounded above. -/
theorem not_bddAbove_infiniteMainNumbers (op : Ordinal.{u} → Ordinal.{u} → Ordinal.{u}) :
    ¬ BddAbove (infiniteMainNumbers op) := by
  rintro ⟨b, hb⟩
  have hnot := Ordinal.not_bddAbove_setOfPred_isPrincipal op
  rw [not_bddAbove_iff] at hnot
  obtain ⟨o, ho, hlt⟩ := hnot (max b ω)
  have hmem : o ∈ infiniteMainNumbers op := ⟨(le_max_right b ω).trans hlt.le, ho⟩
  exact (hb hmem).not_gt ((le_max_left b ω).trans_lt hlt)

/-- The `α`-th infinite main number of the `i`-th ordinal hyperoperation `ordinalHyperop i`. -/
noncomputable def infiniteMainNumber (i : ℕ) (α : Ordinal.{u}) : Ordinal.{u} :=
  Ordinal.enumOrd (infiniteMainNumbers (ordinalHyperop i)) α

/-- Definitional unfolding of `infiniteMainNumber`. -/
theorem infiniteMainNumber_def (i : ℕ) (α : Ordinal.{u}) :
    infiniteMainNumber i α = Ordinal.enumOrd (infiniteMainNumbers (ordinalHyperop i)) α := by
  rw [infiniteMainNumber]

/-- `infiniteMainNumber i` is strictly increasing in the enumeration index `α`. -/
theorem infiniteMainNumber_strictMono (i : ℕ) : StrictMono (infiniteMainNumber i) :=
  Ordinal.enumOrd_strictMono (not_bddAbove_infiniteMainNumbers (ordinalHyperop i))

/-- Every `infiniteMainNumber i α` belongs to `infiniteMainNumbers (ordinalHyperop i)`. -/
theorem infiniteMainNumber_mem (i : ℕ) (α : Ordinal.{u}) :
    infiniteMainNumber i α ∈ infiniteMainNumbers (ordinalHyperop i) :=
  Ordinal.enumOrd_mem (not_bddAbove_infiniteMainNumbers (ordinalHyperop i)) α

/-- Every `infiniteMainNumber i α` is at least `ω`. -/
theorem omega0_le_infiniteMainNumber (i : ℕ) (α : Ordinal.{u}) :
    ω ≤ infiniteMainNumber i α :=
  (infiniteMainNumber_mem i α).1

/-- Every `infiniteMainNumber i α` is closed under `ordinalHyperop i` on smaller ordinals. -/
theorem isPrincipal_infiniteMainNumber (i : ℕ) (α : Ordinal.{u}) :
    Ordinal.IsPrincipal (ordinalHyperop i) (infiniteMainNumber i α) :=
  (infiniteMainNumber_mem i α).2

/-- The range of `infiniteMainNumber i` is `infiniteMainNumbers (ordinalHyperop i)`. -/
theorem range_infiniteMainNumber (i : ℕ) :
    Set.range (infiniteMainNumber i) = infiniteMainNumbers (ordinalHyperop i) :=
  Ordinal.range_enumOrd (not_bddAbove_infiniteMainNumbers (ordinalHyperop i))

/-- Uniqueness characterization of `infiniteMainNumber i`: it equals any strictly increasing
ordinal function whose range is `infiniteMainNumbers (ordinalHyperop i)`. -/
theorem infiniteMainNumber_eq_iff (i : ℕ) (f : Ordinal.{u} → Ordinal.{u}) :
    infiniteMainNumber i = f ↔
      StrictMono f ∧ Set.range f = infiniteMainNumbers (ordinalHyperop i) :=
  Ordinal.eq_enumOrd f (not_bddAbove_infiniteMainNumbers (ordinalHyperop i))

/-- Ducourtial's main-number conjecture: for every `n : ℕ` (`n ∈ ω`) and every ordinal `α`,
the `α`-th infinite main number of `ordinalHyperop n` equals `ordinalHyperop (n + 1) ω (ω ^ α)`.
-/
def MainNumberConjecture : Prop :=
  ∀ (n : ℕ) (α : Ordinal.{u}), infiniteMainNumber n α = ordinalHyperop (n + 1) ω (ω ^ α)

/-- Unfolding equivalence for `MainNumberConjecture`. -/
theorem mainNumberConjecture_iff :
    MainNumberConjecture.{u} ↔
      ∀ (n : ℕ) (α : Ordinal.{u}),
        infiniteMainNumber n α = ordinalHyperop (n + 1) ω (ω ^ α) :=
  Iff.rfl

/-! ### Verified cases of the main-number conjecture -/

/-- For every `n : ℕ`, `ω` is an infinite main number of `ordinalHyperop n`. -/
theorem omega0_mem_infiniteMainNumbers (n : ℕ) :
    ω ∈ infiniteMainNumbers.{u} (ordinalHyperop n) := by
  refine ⟨le_rfl, fun α β hα hβ ↦ ?_⟩
  obtain ⟨a, rfl⟩ := Ordinal.lt_omega0.1 hα
  obtain ⟨b, rfl⟩ := Ordinal.lt_omega0.1 hβ
  exact ordinalHyperop_natCast_lt_omega0 n a b

/-- For every `n : ℕ`, the `0`-th infinite main number of `ordinalHyperop n` is `ω`. -/
theorem infiniteMainNumber_zero_eq_omega0 (n : ℕ) :
    infiniteMainNumber.{u} n 0 = ω := by
  refine le_antisymm ?_ (omega0_le_infiniteMainNumber n 0)
  have hmem := omega0_mem_infiniteMainNumbers.{u} n
  rw [← range_infiniteMainNumber n] at hmem
  obtain ⟨α, hα⟩ := hmem
  rw [← hα]
  exact (infiniteMainNumber_strictMono n).monotone zero_le

/-- The main-number conjecture holds at `α = 0` for every `n : ℕ`. -/
theorem infiniteMainNumber_zero (n : ℕ) :
    infiniteMainNumber.{u} n 0 = ordinalHyperop (n + 1) ω (ω ^ (0 : Ordinal.{u})) := by
  rw [infiniteMainNumber_zero_eq_omega0 n, opow_zero,
    ordinalHyperop_one_right (Nat.succ_pos n) ω]

private theorem isPrincipal_hyperop_zero_iff {o : Ordinal.{u}} :
    Ordinal.IsPrincipal (ordinalHyperop 0) o ↔ Ordinal.IsPrincipal (· + ·) o := by
  simp only [Ordinal.IsPrincipal, ordinalHyperop_zero_eq_add]

private theorem isPrincipal_hyperop_one_iff {o : Ordinal.{u}} :
    Ordinal.IsPrincipal (ordinalHyperop 1) o ↔ Ordinal.IsPrincipal (· * ·) o := by
  simp only [Ordinal.IsPrincipal, ordinalHyperop_one_eq_mul]

/-- The main-number conjecture holds at `n = 0`: the `α`-th infinite additive principal ordinal
equals `ordinalHyperop 1 ω (ω ^ α) = ω * ω ^ α`. -/
theorem infiniteMainNumber_zero_index (α : Ordinal.{u}) :
    infiniteMainNumber 0 α = ordinalHyperop 1 ω (ω ^ α) := by
  let f : Ordinal.{u} → Ordinal.{u} := fun β ↦ ordinalHyperop 1 ω (ω ^ β)
  have hf_eq : ∀ β : Ordinal.{u}, f β = ω ^ (1 + β) := fun β ↦ by
    dsimp only [f]
    rw [ordinalHyperop_one_eq_mul, Ordinal.opow_add, Ordinal.opow_one]
  have hf_mono : StrictMono f := by
    intro β γ hβγ
    rw [hf_eq β, hf_eq γ]
    exact (isNormal_opow one_lt_omega0).strictMono ((isNormal_add_right 1).strictMono hβγ)
  have hf_range : Set.range f = infiniteMainNumbers (ordinalHyperop 0) := by
    ext o
    simp only [Set.mem_range, mem_infiniteMainNumbers_iff, isPrincipal_hyperop_zero_iff]
    constructor
    · rintro ⟨β, rfl⟩
      rw [hf_eq β]
      refine ⟨?_, isPrincipal_add_omega0_opow (1 + β)⟩
      simpa only [opow_one] using opow_le_opow_right omega0_pos (le_self_add (a := 1) (b := β))
    · rintro ⟨hωo, hp⟩
      rcases isPrincipal_add_iff_zero_or_omega0_opow.1 hp with rfl | ⟨γ, rfl⟩
      · exact (omega0_pos.not_ge hωo).elim
      · have h1γ : 1 ≤ γ := by
          rw [← opow_le_opow_iff_right one_lt_omega0, opow_one]
          exact hωo
        refine ⟨γ - 1, ?_⟩
        rw [hf_eq, Ordinal.add_sub_cancel_of_le h1γ]
  have hfun : infiniteMainNumber 0 = f := (infiniteMainNumber_eq_iff 0 f).2 ⟨hf_mono, hf_range⟩
  exact congrFun hfun α

/-- The main-number conjecture holds at `n = 1`: the `α`-th infinite multiplicative principal
ordinal equals `ordinalHyperop 2 ω (ω ^ α) = ω ^ (ω ^ α)`. -/
theorem infiniteMainNumber_one (α : Ordinal.{u}) :
    infiniteMainNumber 1 α = ordinalHyperop 2 ω (ω ^ α) := by
  let g : Ordinal.{u} → Ordinal.{u} := fun β ↦ ordinalHyperop 2 ω (ω ^ β)
  have hg_eq : ∀ β : Ordinal.{u}, g β = ω ^ (ω ^ β) := fun β ↦ by
    dsimp only [g]
    exact ordinalHyperop_two_eq_opow ω (ω ^ β)
  have hg_mono : StrictMono g := by
    intro β γ hβγ
    rw [hg_eq β, hg_eq γ]
    exact (isNormal_opow one_lt_omega0).strictMono
      ((isNormal_opow one_lt_omega0).strictMono hβγ)
  have hg_range : Set.range g = infiniteMainNumbers (ordinalHyperop 1) := by
    ext o
    simp only [Set.mem_range, mem_infiniteMainNumbers_iff, isPrincipal_hyperop_one_iff]
    constructor
    · rintro ⟨β, rfl⟩
      rw [hg_eq β]
      refine ⟨?_, isPrincipal_mul_omega0_opow_opow β⟩
      have h1 : (1 : Ordinal.{u}) ≤ ω ^ β := Order.one_le_iff_pos.2 (opow_pos β omega0_pos)
      simpa only [opow_one] using opow_le_opow_right omega0_pos h1
    · rintro ⟨hωo, hp⟩
      rcases isPrincipal_mul_iff_le_two_or_omega0_opow_opow.1 hp with ho2 | ⟨β, rfl⟩
      · exact ((natCast_lt_omega0 2).not_ge (ho2.trans' hωo)).elim
      · exact ⟨β, hg_eq β⟩
  have hfun : infiniteMainNumber 1 = g := (infiniteMainNumber_eq_iff 1 g).2 ⟨hg_mono, hg_range⟩
  exact congrFun hfun α

end Papers.arxiv_2508_13334
