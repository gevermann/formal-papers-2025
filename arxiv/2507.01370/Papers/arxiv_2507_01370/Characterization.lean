module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David C. Norris, "Dose-Escalation Trial
   Protocols that Extend Naturally to Admit Titration", arXiv:2507.01370,
   https://arxiv.org/abs/2507.01370. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Bounds.Defs
public import Papers.arxiv_2507_01370.Therapeutic

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Grothendieck Group Characterization and Partial Order of `⪯_r`

This module formalizes Section 3.4 ("An explicit characterization of `⪯_r`") of David C. Norris,
*Dose-Escalation Trial Protocols that Extend Naturally to Admit Titration*
(`arXiv:2507.01370`), under standard Lean axioms:

1. **Non-borrowability of `exch`**: `StepExch`, `exch13_factors_with_middle`,
   `exch13_not_factors_without_middle`.
2. **Grothendieck group `ΔQ^D`**: `DiffTallySetoid`, `DiffTally`, `DiffTally.instAddCommGroup`
   (supplying `Module ℤ`), `diffClass`, `toDiff`, `deltaTox`, `deltaTotal`,
   `diffTallyEquivIntProd`, `mem_range_toDiff_iff`.
3. **Atomic formal differences & eliminations**: `atomTol1`, `atomTitro`, `atomTitrx`,
`atomDetLast`,
   `atomBal`, `atomExch`, elimination identities, and `diffClass_of_stepR`.
4. **Basis coordinates `(η, γ)`**: `gammaCoord`,
   `etaCoord`, linear recurrences, `ofCoords`, `diffTally_eq_basis_sum`,
   `existsUnique_basis_coords`, and `coordEquiv`.
5. **Main characterization**: `leR_iff_coords_nonneg` and
   `leR_iff_intensity_profile`.
6. **Corollaries, homogeneous facts, and proviso witnesses**:
   additive cancellation, `TallySpace.coordEmbedding`, `TallySpace.instPartialOrder`
   (definitionally extending `TallySpace.instPreorder`), `TallySpace.instDecidableLE`,
   `TallySpace.isGLB_of_coord_inf`, `TallySpace.isLUB_of_coord_sup`, meet/join proviso witnesses
   in `Q₁`, dose-homogeneous safety bounds, and `TallySpace.no_greatest_element`.

## Formalization Notes

- In Section 3.4 (`arXiv:2507.01370v1`), `ΔQ^D` is described as an Abelian group and "hence a
  commutative ring over `ℤ`" rather than a `ℤ`-module; we formalize the canonical `AddCommGroup`
  (and induced `Module ℤ`) structure on `DiffTally D`.
-/

@[expose] public section

namespace Papers.arxiv_2507_01370

/-! ### 0. Private Helpers -/

section Helpers

variable {D : ℕ}

private theorem filter_le_zero [NeZero D] :
    Finset.univ.filter (fun j : Fin D ↦ j ≤ (0 : Fin D)) = {0} := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    Fin.ext_iff, Fin.le_def, Fin.val_zero]; omega

private theorem filter_zero_le [NeZero D] :
    Finset.univ.filter (fun j : Fin D ↦ (0 : Fin D) ≤ j) = Finset.univ := by ext j; simp

private theorem filter_last_le [NeZero D] :
    Finset.univ.filter
      (fun j : Fin D ↦ (⟨D - 1, Nat.sub_lt (NeZero.pos D) Nat.one_pos⟩ : Fin D) ≤ j) =
      {⟨D - 1, Nat.sub_lt (NeZero.pos D) Nat.one_pos⟩} := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    Fin.ext_iff, Fin.le_def]; omega

private theorem filter_le_eq_insert {d : Fin D} (hd : 0 < d.1) :
    Finset.univ.filter (fun j : Fin D ↦ j ≤ d) = insert d (Finset.univ.filter (fun j : Fin D ↦
      j ≤ ⟨d.1 - 1, Nat.lt_trans (Nat.sub_lt hd Nat.one_pos) d.2⟩)) := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Fin.ext_iff, Fin.le_def]; omega

private theorem filter_ge_eq_insert {d : Fin D} (hd : d.1 + 1 < D) :
    Finset.univ.filter (fun j : Fin D ↦ d ≤ j) =
      insert d (Finset.univ.filter (fun j : Fin D ↦ (⟨d.1 + 1, hd⟩ : Fin D) ≤ j)) := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Fin.ext_iff, Fin.le_def]; omega

private theorem sum_ite_eq_of_mem {α : Type*} [Fintype α] {β : Type*} [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (c : α → ℤ) {b : β} {a : α} (ha : f a = b) :
    (∑ x : α, c x * if b = f x then 1 else 0) = c a := by
  rw [Finset.sum_eq_single a (fun x _ hne ↦ by
      simp [show b ≠ f x from fun h ↦ hne (hf (h.symm.trans ha.symm))])
    (fun h ↦ absurd (Finset.mem_univ a) h), ha]; simp

private theorem sum_ite_eq_zero {α : Type*} [Fintype α] {β : Type*} [DecidableEq β]
    {f : α → β} (c : α → ℤ) {b : β} (hno : ∀ x : α, b ≠ f x) :
    (∑ x : α, c x * if b = f x then 1 else 0) = 0 :=
  Finset.sum_eq_zero fun x _ ↦ by simp [hno x]

private theorem ite_sub_ite_nonneg {p q : Prop} [Decidable p] [Decidable q] (h : q → p) :
    (0 : ℤ) ≤ ((if p then (1 : ℕ) else 0 : ℕ) : ℤ) - ((if q then (1 : ℕ) else 0 : ℕ) : ℤ) := by
  by_cases hp : p <;> by_cases hq : q <;> first | (simp [hp, hq]; done) | exact absurd (h hq) hp

private theorem fin_exists_min {P : Fin D → Prop} (h : ∃ d, P d) :
    ∃ a : Fin D, P a ∧ ∀ b : Fin D, b < a → ¬ P b := by
  classical
  have hex : ∃ k : ℕ, ∃ hk : k < D, P ⟨k, hk⟩ := let ⟨d, hd⟩ := h; ⟨d.1, d.2, hd⟩
  exact ⟨⟨Nat.find hex, (Nat.find_spec hex).1⟩, (Nat.find_spec hex).2,
    fun b hb hPb ↦ Nat.find_min hex hb ⟨b.2, hPb⟩⟩

end Helpers

/-! ### 1. Non-Borrowability of `exch` -/

section NonBorrowability

/-- Single therapeutic exchange step `⪯_{exch_{j, k}}` swapping a toxicity at dose `j` with a
tolerated observation at higher dose `k` (`j < k`) within an additive tally context. -/
def StepExch (D : ℕ) (j k : Fin D) (_hjk : j < k) (q₁ q₂ : Fin D → Tally) : Prop :=
  ∃ b : Fin D → Tally,
    q₁ = b + pairTally j k Tally.toxOne Tally.tol ∧
      q₂ = b + pairTally j k Tally.tol Tally.toxOne

theorem stepExch_def {D : ℕ} {j k : Fin D} (hjk : j < k) (q₁ q₂ : Fin D → Tally) :
    StepExch D j k hjk q₁ q₂ ↔ ∃ b : Fin D → Tally,
      q₁ = b + pairTally j k Tally.toxOne Tally.tol ∧
        q₂ = b + pairTally j k Tally.tol Tally.toxOne := Iff.rfl

/-- Every `StepExch` step is a `StepTherapeutic` step. -/
theorem StepExch.toStepTherapeutic {D : ℕ} [NeZero D] {j k : Fin D} {hjk : j < k}
    {q₁ q₂ : Fin D → Tally} (h : StepExch D j k hjk q₁ q₂) : StepTherapeutic D q₁ q₂ := by
  rcases h with ⟨b, rfl, rfl⟩; exact StepTherapeutic.exch b j k hjk

/-- When dose 2 holds a tolerated observation, `exch₁₃` from `(1/1, 0/1, 0/1)` to
`(0/1, 0/1, 1/1)` holds directly and factors through `(0/1, 1/1, 0/1)` via `exch₁₂` and
`exch₂₃`. -/
theorem exch13_factors_with_middle :
    let q₁ : Fin 3 → Tally :=
      fun i ↦ match i.1 with | 0 => Tally.toxOne | 1 => Tally.tol | _ => Tally.tol
    let q₂ : Fin 3 → Tally :=
      fun i ↦ match i.1 with | 0 => Tally.tol | 1 => Tally.toxOne | _ => Tally.tol
    let q₃ : Fin 3 → Tally :=
      fun i ↦ match i.1 with | 0 => Tally.tol | 1 => Tally.tol | _ => Tally.toxOne
    StepExch 3 0 2 (by decide) q₁ q₃ ∧
      StepExch 3 0 1 (by decide) q₁ q₂ ∧ StepExch 3 1 2 (by decide) q₂ q₃ := by
  refine ⟨⟨singleTally (1 : Fin 3) Tally.tol, ?_, ?_⟩,
    ⟨singleTally (2 : Fin 3) Tally.tol, ?_, ?_⟩, ⟨singleTally (0 : Fin 3) Tally.tol, ?_, ?_⟩⟩
  all_goals funext i; fin_cases i <;> ext <;> simp [pairTally_def]

/-- Without a tolerated observation at dose 2, `exch₁₃` from `(1/1, 0/0, 0/1)` to
`(0/1, 0/0, 1/1)` holds directly, yet cannot factor through `exch₁₂` and `exch₂₃` because one
cannot borrow against a zero count. -/
theorem exch13_not_factors_without_middle :
    let q₁ : Fin 3 → Tally :=
      fun i ↦ match i.1 with | 0 => Tally.toxOne | 1 => 0 | _ => Tally.tol
    let q₃ : Fin 3 → Tally :=
      fun i ↦ match i.1 with | 0 => Tally.tol | 1 => 0 | _ => Tally.toxOne
    StepExch 3 0 2 (by decide) q₁ q₃ ∧
      ¬ ∃ q' : Fin 3 → Tally,
        StepExch 3 0 1 (by decide) q₁ q' ∧ StepExch 3 1 2 (by decide) q' q₃ := by
  refine ⟨⟨0, ?_, ?_⟩, ?_⟩
  · funext i; fin_cases i <;> ext <;> simp [pairTally_def]
  · funext i; fin_cases i <;> ext <;> simp [pairTally_def]
  · rintro ⟨q', ⟨b, hq₁, _⟩, _⟩
    have h1 := congrArg (fun f : Fin 3 → Tally ↦ (f 1).total) hq₁
    simp [pairTally_def] at h1

end NonBorrowability

/-! ### 2. Grothendieck Group `ΔQ^D` (`DiffTally D`) -/

section GrothendieckGroup

/-- Equivalence relation `(q₁, q₁') ≈ (q₂, q₂') ↔ q₁ + q₂' = q₂ + q₁'` presenting `ΔQ^D`. -/
def DiffTallySetoid (D : ℕ) : Setoid ((Fin D → Tally) × (Fin D → Tally)) where
  r p₁ p₂ := p₁.1 + p₂.2 = p₂.1 + p₁.2
  iseqv :=
    { refl := fun _ ↦ rfl, symm := fun h ↦ h.symm
      trans := fun {p₁ p₂ p₃} h₁₂ h₂₃ ↦ funext fun d ↦ by
        have ht1 := congrArg (fun f : Fin D → Tally ↦ (f d).tox) h₁₂
        have ht2 := congrArg (fun f : Fin D → Tally ↦ (f d).tox) h₂₃
        have hn1 := congrArg (fun f : Fin D → Tally ↦ (f d).total) h₁₂
        have hn2 := congrArg (fun f : Fin D → Tally ↦ (f d).total) h₂₃
        simp only [Pi.add_apply, Tally.add_tox, Tally.add_total] at ht1 ht2 hn1 hn2
        exact Tally.ext (by simp only [Pi.add_apply, Tally.add_tox]; omega)
          (by simp only [Pi.add_apply, Tally.add_total]; omega) }

/-- Grothendieck group `ΔQ^D` of formal differences `[q - q']` of dosewise tallies. -/
def DiffTally (D : ℕ) : Type := Quotient (DiffTallySetoid D)

/-- Equivalence class `[q - q']` in `DiffTally D`. -/
def diffClass {D : ℕ} (q q' : Fin D → Tally) : DiffTally D :=
  Quotient.mk (DiffTallySetoid D) (q, q')

theorem diffClass_eq_iff {D : ℕ} {q₁ q₁' q₂ q₂' : Fin D → Tally} :
    diffClass q₁ q₁' = diffClass q₂ q₂' ↔ q₁ + q₂' = q₂ + q₁' := Quotient.eq

namespace DiffTally

variable {D : ℕ}

/-- Zero element `[0 - 0]` in `DiffTally D`. -/
instance instZero (D : ℕ) : Zero (DiffTally D) := ⟨diffClass 0 0⟩

/-- Addition of formal differences `[q₁ - q₁'] + [q₂ - q₂'] = [(q₁ + q₂) - (q₁' + q₂')]`. -/
instance instAdd (D : ℕ) : Add (DiffTally D) :=
  ⟨Quotient.lift₂ (fun p₁ p₂ ↦ diffClass (p₁.1 + p₂.1) (p₁.2 + p₂.2)) (by
    intro a₁ a₂ b₁ b₂ h₁ h₂; apply Quotient.sound
    change (a₁.1 + a₂.1) + (b₁.2 + b₂.2) = (b₁.1 + b₂.1) + (a₁.2 + a₂.2)
    have h1 : a₁.1 + b₁.2 = b₁.1 + a₁.2 := h₁; have h2 : a₂.1 + b₂.2 = b₂.1 + a₂.2 := h₂
    rw [add_add_add_comm, h1, h2, add_add_add_comm])⟩

/-- Negation of formal differences `-[q - q'] = [q' - q]`. -/
instance instNeg (D : ℕ) : Neg (DiffTally D) :=
  ⟨Quotient.lift (fun p ↦ diffClass p.2 p.1) (by
    intro a b h; apply Quotient.sound; change a.2 + b.1 = b.2 + a.1
    have hab : a.1 + b.2 = b.1 + a.2 := h; rw [add_comm a.2 b.1, add_comm b.2 a.1, hab])⟩

theorem diffClass_zero_zero : diffClass (0 : Fin D → Tally) 0 = 0 := rfl
@[simp, grind =] theorem diffClass_add_diffClass (q₁ q₁' q₂ q₂' : Fin D → Tally) :
    diffClass q₁ q₁' + diffClass q₂ q₂' = diffClass (q₁ + q₂) (q₁' + q₂') := rfl
@[simp, grind =] theorem neg_diffClass (q q' : Fin D → Tally) :
    -diffClass q q' = diffClass q' q := rfl

/-- Commutative group structure on `DiffTally D` (automatically supplying `Module ℤ`). -/
instance instAddCommGroup (D : ℕ) : AddCommGroup (DiffTally D) where
  add_assoc a b c := Quotient.inductionOn₃ a b c fun p₁ p₂ p₃ ↦ by
    change diffClass ((p₁.1 + p₂.1) + p₃.1) ((p₁.2 + p₂.2) + p₃.2) =
      diffClass (p₁.1 + (p₂.1 + p₃.1)) (p₁.2 + (p₂.2 + p₃.2)); rw [add_assoc, add_assoc]
  zero_add a := Quotient.inductionOn a fun p ↦ by
    change diffClass (0 + p.1) (0 + p.2) = diffClass p.1 p.2; rw [zero_add, zero_add]
  add_zero a := Quotient.inductionOn a fun p ↦ by
    change diffClass (p.1 + 0) (p.2 + 0) = diffClass p.1 p.2; rw [add_zero, add_zero]
  add_comm a b := Quotient.inductionOn₂ a b fun p₁ p₂ ↦ by
    change diffClass (p₁.1 + p₂.1) (p₁.2 + p₂.2) = diffClass (p₂.1 + p₁.1) (p₂.2 + p₁.2)
    rw [add_comm p₁.1, add_comm p₁.2]
  neg_add_cancel a := Quotient.inductionOn a fun p ↦ by
    change diffClass (p.2 + p.1) (p.1 + p.2) = diffClass 0 0
    rw [diffClass_eq_iff, add_zero, zero_add, add_comm]
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp, grind =] theorem sub_diffClass (q₁ q₁' q₂ q₂' : Fin D → Tally) :
    diffClass q₁ q₁' - diffClass q₂ q₂' = diffClass (q₁ + q₂') (q₁' + q₂) := by
  rw [sub_eq_add_neg, neg_diffClass, diffClass_add_diffClass]

end DiffTally

variable {D : ℕ}

/-- Identity formal difference `[q - q] = 0`. -/
@[simp, grind =] theorem diffClass_self (q : Fin D → Tally) : diffClass q q = 0 := by
  rw [← DiffTally.diffClass_zero_zero, diffClass_eq_iff, add_zero, zero_add]

/-- Composition additivity `[q₂ - q₁] + [q₃ - q₂] = [q₃ - q₁]`. -/
theorem diffClass_trans (q₁ q₂ q₃ : Fin D → Tally) :
    diffClass q₂ q₁ + diffClass q₃ q₂ = diffClass q₃ q₁ := by
  rw [DiffTally.diffClass_add_diffClass, diffClass_eq_iff, add_comm q₂ q₃, add_assoc,
    add_comm q₂ q₁]

/-- Monoidal additivity `[(a₂ + b₂) - (a₁ + b₁)] = [a₂ - a₁] + [b₂ - b₁]`. -/
theorem diffClass_add (a₁ a₂ b₁ b₂ : Fin D → Tally) :
    diffClass (a₂ + b₂) (a₁ + b₁) = diffClass a₂ a₁ + diffClass b₂ b₁ := rfl

/-- Right cancellation in formal differences: `[(q + b) - (q' + b)] = [q - q']`. -/
@[simp] theorem diffClass_add_cancel_right (q q' b : Fin D → Tally) :
    diffClass (q + b) (q' + b) = diffClass q q' := by
  rw [diffClass_eq_iff, add_assoc, add_comm b q', ← add_assoc]

/-- Left cancellation in formal differences: `[(b + q) - (b + q')] = [q - q']`. -/
@[simp] theorem diffClass_add_cancel_left (b q q' : Fin D → Tally) :
    diffClass (b + q) (b + q') = diffClass q q' := by
  rw [add_comm b q, add_comm b q', diffClass_add_cancel_right]

/-- Canonical monoid embedding `q ↦ [q - 0]` from `Fin D → Tally` into `DiffTally D`. -/
def toDiff (D : ℕ) : (Fin D → Tally) →+ DiffTally D where
  toFun q := diffClass q 0
  map_zero' := rfl
  map_add' _ _ := by simp

theorem toDiff_apply (q : Fin D → Tally) : toDiff D q = diffClass q 0 := rfl

/-- Representation of `[q' - q]` as `[q'] - [q]`. -/
theorem diffClass_eq_sub (q' q : Fin D → Tally) :
    diffClass q' q = toDiff D q' - toDiff D q := by simp [toDiff_apply]

/-- Injectivity of `toDiff D : (Fin D → Tally) →+ DiffTally D`. -/
theorem toDiff_injective (D : ℕ) : Function.Injective (toDiff D) := fun _ _ h ↦ by
  simpa using diffClass_eq_iff.mp h

/-- Zero-difference criterion `[q'] - [q] = 0 ↔ q' = q`. -/
theorem toDiff_sub_eq_zero_iff (q' q : Fin D → Tally) :
    toDiff D q' - toDiff D q = 0 ↔ q' = q := by rw [sub_eq_zero, (toDiff_injective D).eq_iff]

/-- Signed dosewise toxicity difference homomorphism `Δt : DiffTally D →+ (Fin D → ℤ)`. -/
def deltaTox {D : ℕ} : DiffTally D →+ (Fin D → ℤ) where
  toFun := Quotient.lift (fun p d ↦ ((p.1 d).tox : ℤ) - ((p.2 d).tox : ℤ)) (by
    intro a b h; funext d; have hd := congrArg (fun f : Fin D → Tally ↦ (f d).tox) h
    simp only [Pi.add_apply, Tally.add_tox] at hd; omega)
  map_zero' := funext fun d ↦ by
    change (((0 : Fin D → Tally) d).tox : ℤ) - (((0 : Fin D → Tally) d).tox : ℤ) = 0; simp
  map_add' x y := Quotient.inductionOn₂ x y fun a b ↦ funext fun d ↦ by
    change (((a.1 d).tox + (b.1 d).tox : ℕ) : ℤ) - (((a.2 d).tox + (b.2 d).tox : ℕ) : ℤ) =
      (((a.1 d).tox : ℤ) - ((a.2 d).tox : ℤ)) + (((b.1 d).tox : ℤ) - ((b.2 d).tox : ℤ)); omega

/-- Signed dosewise total-count difference homomorphism `Δn : DiffTally D →+ (Fin D → ℤ)`. -/
def deltaTotal {D : ℕ} : DiffTally D →+ (Fin D → ℤ) where
  toFun := Quotient.lift (fun p d ↦ ((p.1 d).total : ℤ) - ((p.2 d).total : ℤ)) (by
    intro a b h; funext d; have hd := congrArg (fun f : Fin D → Tally ↦ (f d).total) h
    simp only [Pi.add_apply, Tally.add_total] at hd; omega)
  map_zero' := funext fun d ↦ by
    change (((0 : Fin D → Tally) d).total : ℤ) - (((0 : Fin D → Tally) d).total : ℤ) = 0; simp
  map_add' x y := Quotient.inductionOn₂ x y fun a b ↦ funext fun d ↦ by
    change (((a.1 d).total + (b.1 d).total : ℕ) : ℤ) - (((a.2 d).total + (b.2 d).total : ℕ) : ℤ) =
      (((a.1 d).total : ℤ) - ((a.2 d).total : ℤ)) + (((b.1 d).total : ℤ) - ((b.2 d).total : ℤ))
    omega

@[simp, grind =] theorem deltaTox_diffClass (q q' : Fin D → Tally) (d : Fin D) :
    deltaTox (diffClass q q') d = ((q d).tox : ℤ) - ((q' d).tox : ℤ) := rfl
@[simp, grind =] theorem deltaTotal_diffClass (q q' : Fin D → Tally) (d : Fin D) :
    deltaTotal (diffClass q q') d = ((q d).total : ℤ) - ((q' d).total : ℤ) := rfl
@[simp, grind =] theorem deltaTox_toDiff (q : Fin D → Tally) (d : Fin D) :
    deltaTox (toDiff D q) d = ((q d).tox : ℤ) := by simp [toDiff_apply]
@[simp, grind =] theorem deltaTotal_toDiff (q : Fin D → Tally) (d : Fin D) :
    deltaTotal (toDiff D q) d = ((q d).total : ℤ) := by simp [toDiff_apply]

private theorem deltaTox_zsmul (z : ℤ) (x : DiffTally D) (d : Fin D) :
    deltaTox (z • x) d = z * deltaTox x d := by
  rw [map_zsmul, Pi.smul_apply, zsmul_eq_mul, Int.cast_id]
private theorem deltaTotal_zsmul (z : ℤ) (x : DiffTally D) (d : Fin D) :
    deltaTotal (z • x) d = z * deltaTotal x d := by
  rw [map_zsmul, Pi.smul_apply, zsmul_eq_mul, Int.cast_id]

/-- Extensionality for `DiffTally D` via signed toxicity and total count differences. -/
theorem diffTally_ext {x y : DiffTally D} (ht : deltaTox x = deltaTox y)
    (hn : deltaTotal x = deltaTotal y) : x = y := by
  refine Quotient.inductionOn₂ x y (fun a b ht hn ↦ ?_) ht hn
  apply Quotient.sound; funext d; have htd := congrFun ht d; have hnd := congrFun hn d
  change ((a.1 d).tox : ℤ) - ((a.2 d).tox : ℤ) = ((b.1 d).tox : ℤ) - ((b.2 d).tox : ℤ) at htd
  change ((a.1 d).total : ℤ) - ((a.2 d).total : ℤ) =
    ((b.1 d).total : ℤ) - ((b.2 d).total : ℤ) at hnd
  apply Tally.ext <;> simp only [Pi.add_apply, Tally.add_tox, Tally.add_total] <;> omega

/-- Decidable equality on `DiffTally D`. -/
instance DiffTally.instDecidableEq (D : ℕ) : DecidableEq (DiffTally D) := fun x y ↦
  decidable_of_iff
    (∀ d : Fin D, deltaTox x d = deltaTox y d ∧ deltaTotal x d = deltaTotal y d)
    ⟨fun h ↦ diffTally_ext (funext fun d ↦ (h d).1) (funext fun d ↦ (h d).2),
      fun h _ ↦ h ▸ ⟨rfl, rfl⟩⟩

/-- Additive group isomorphism `DiffTally D ≃+ (Fin D → ℤ × ℤ)`. -/
def diffTallyEquivIntProd (D : ℕ) : DiffTally D ≃+ (Fin D → ℤ × ℤ) where
  toFun x d := (deltaTox x d, deltaTotal x d)
  invFun f :=
    diffClass
      (fun d ↦ Tally.mk (f d).1.toNat ((f d).1.toNat + ((f d).2 - (f d).1).toNat)
        (Nat.le_add_right _ _))
      (fun d ↦ Tally.mk (-(f d).1).toNat ((-(f d).1).toNat + (-((f d).2 - (f d).1)).toNat)
        (Nat.le_add_right _ _))
  left_inv x := by
    apply diffTally_ext <;> funext d <;> simp only [deltaTox_diffClass, deltaTotal_diffClass,
      Tally.mk_tox, Tally.mk_total, Nat.cast_add] <;> omega
  right_inv f := funext fun d ↦ by
    ext <;> simp only [deltaTox_diffClass, deltaTotal_diffClass, Tally.mk_tox, Tally.mk_total,
      Nat.cast_add] <;> omega
  map_add' x y := funext fun d ↦ by ext <;> simp

@[simp, grind =] theorem diffTallyEquivIntProd_apply (x : DiffTally D) (d : Fin D) :
    diffTallyEquivIntProd D x d = (deltaTox x d, deltaTotal x d) := rfl

/-- An element of `DiffTally D` lies in the range of `toDiff D` iff `0 ≤ Δt_d ≤ Δn_d` at every
dose `d`. -/
theorem mem_range_toDiff_iff (x : DiffTally D) :
    x ∈ Set.range (toDiff D) ↔ ∀ d : Fin D, 0 ≤ deltaTox x d ∧ deltaTox x d ≤ deltaTotal x d := by
  constructor
  · rintro ⟨q, rfl⟩ d
    simp only [deltaTox_toDiff, deltaTotal_toDiff, Nat.cast_nonneg, Nat.cast_le, true_and]
    exact (q d).tox_le_total
  · intro h
    refine ⟨fun d ↦ Tally.mk (deltaTox x d).toNat (deltaTotal x d).toNat (by have := h d; omega),
      ?_⟩
    apply diffTally_ext <;> funext d <;> have := h d
    · simp only [deltaTox_toDiff, Tally.mk_tox]; omega
    · simp only [deltaTotal_toDiff, Tally.mk_total]; omega

end GrothendieckGroup

/-! ### 3. Atomic Formal Differences and Elimination Identities -/

section AtomicDifferences

variable {D : ℕ}

/-- Atomic formal difference `tol₁ = [⟨0/1⟩₀ - 0]`. -/
def atomTol1 (D : ℕ) [NeZero D] : DiffTally D := diffClass (singleTally 0 Tally.tol) 0
/-- Atomic formal difference `titro_j = [⟨0/1⟩_j - ⟨0/1⟩_{j-1}]` for `0 < j`. -/
def atomTitro (j : Fin D) (hj : 0 < j.1) : DiffTally D :=
  diffClass (singleTally j Tally.tol)
    (singleTally ⟨j.1 - 1, Nat.lt_trans (Nat.sub_lt hj Nat.one_pos) j.2⟩ Tally.tol)
/-- Atomic formal difference `titrx_j = [⟨1/1⟩_{j+1} - ⟨1/1⟩_j]` for `j + 1 < D`. -/
def atomTitrx (j : Fin D) (hj : j.1 + 1 < D) : DiffTally D :=
  diffClass (singleTally ⟨j.1 + 1, hj⟩ Tally.toxOne) (singleTally j Tally.toxOne)
/-- Atomic formal difference `det_D = [0 - ⟨1/1⟩_{D-1}]`. -/
def atomDetLast (D : ℕ) [NeZero D] : DiffTally D :=
  diffClass 0 (singleTally ⟨D - 1, Nat.sub_lt (NeZero.pos D) Nat.one_pos⟩ Tally.toxOne)
/-- Atomic formal difference `bal_r = [0 - ⟨1/(1 + r)⟩_{D-1}]`. -/
def atomBal (D r : ℕ) [NeZero D] : DiffTally D :=
  diffClass 0 (singleTally ⟨D - 1, Nat.sub_lt (NeZero.pos D) Nat.one_pos⟩ (Tally.balRat r))
/-- Atomic formal difference `exch_{j, k} = [⟨0/1, 1/1⟩_{j, k} - ⟨1/1, 0/1⟩_{j, k}]`. -/
def atomExch (j k : Fin D) : DiffTally D :=
  diffClass (pairTally j k Tally.tol Tally.toxOne) (pairTally j k Tally.toxOne Tally.tol)

@[simp, grind =] theorem deltaTox_atomTol1 [NeZero D] (d : Fin D) : deltaTox (atomTol1 D) d = 0 :=
  by simp only [atomTol1, deltaTox_diffClass, singleTally_apply]; split_ifs <;> simp
@[simp, grind =] theorem deltaTotal_atomTol1 [NeZero D] (d : Fin D) :
    deltaTotal (atomTol1 D) d = if d = 0 then 1 else 0 := by
  simp only [atomTol1, deltaTotal_diffClass, singleTally_apply]; split_ifs <;> simp
@[simp, grind =] theorem deltaTox_atomTitro (j : Fin D) (hj : 0 < j.1) (d : Fin D) :
    deltaTox (atomTitro j hj) d = 0 := by
  simp only [atomTitro, deltaTox_diffClass, singleTally_apply]; split_ifs <;> simp
@[simp, grind =] theorem deltaTotal_atomTitro (j : Fin D) (hj : 0 < j.1) (d : Fin D) :
    deltaTotal (atomTitro j hj) d = (if d = j then 1 else 0) -
      (if d = ⟨j.1 - 1, Nat.lt_trans (Nat.sub_lt hj Nat.one_pos) j.2⟩ then 1 else 0) := by
  simp only [atomTitro, deltaTotal_diffClass, singleTally_apply]; split_ifs <;> simp
@[simp, grind =] theorem deltaTox_atomTitrx (j : Fin D) (hj : j.1 + 1 < D) (d : Fin D) :
    deltaTox (atomTitrx j hj) d =
      (if d = ⟨j.1 + 1, hj⟩ then 1 else 0) - (if d = j then 1 else 0) := by
  simp only [atomTitrx, deltaTox_diffClass, singleTally_apply]; split_ifs <;> simp
@[simp, grind =] theorem deltaTotal_atomTitrx (j : Fin D) (hj : j.1 + 1 < D) (d : Fin D) :
    deltaTotal (atomTitrx j hj) d =
      (if d = ⟨j.1 + 1, hj⟩ then 1 else 0) - (if d = j then 1 else 0) := by
  simp only [atomTitrx, deltaTotal_diffClass, singleTally_apply]; split_ifs <;> simp
@[simp, grind =] theorem deltaTox_atomDetLast [NeZero D] (d : Fin D) :
    deltaTox (atomDetLast D) d =
      -(if d = ⟨D - 1, Nat.sub_lt (NeZero.pos D) Nat.one_pos⟩ then 1 else 0) := by
  simp only [atomDetLast, deltaTox_diffClass, singleTally_apply]; split_ifs <;> simp
@[simp, grind =] theorem deltaTotal_atomDetLast [NeZero D] (d : Fin D) :
    deltaTotal (atomDetLast D) d =
      -(if d = ⟨D - 1, Nat.sub_lt (NeZero.pos D) Nat.one_pos⟩ then 1 else 0) := by
  simp only [atomDetLast, deltaTotal_diffClass, singleTally_apply]; split_ifs <;> simp
@[simp, grind =] theorem deltaTox_atomBal [NeZero D] (r : ℕ) (d : Fin D) :
    deltaTox (atomBal D r) d =
      -(if d = ⟨D - 1, Nat.sub_lt (NeZero.pos D) Nat.one_pos⟩ then 1 else 0) := by
  simp only [atomBal, deltaTox_diffClass, singleTally_apply]; split_ifs <;> simp
@[simp, grind =] theorem deltaTotal_atomBal [NeZero D] (r : ℕ) (d : Fin D) :
    deltaTotal (atomBal D r) d =
      -(if d = ⟨D - 1, Nat.sub_lt (NeZero.pos D) Nat.one_pos⟩ then 1 + (r : ℤ) else 0) := by
  simp only [atomBal, deltaTotal_diffClass, singleTally_apply]; split_ifs <;> simp
@[simp, grind =] theorem deltaTox_atomExch (j k d : Fin D) :
    deltaTox (atomExch j k) d = (if d = k then 1 else 0) - (if d = j then 1 else 0) := by
  simp only [atomExch, deltaTox_diffClass, pairTally_apply, singleTally_apply, Tally.add_tox]
  split_ifs <;> simp
@[simp, grind =] theorem deltaTotal_atomExch (j k d : Fin D) : deltaTotal (atomExch j k) d = 0 := by
  simp only [atomExch, deltaTotal_diffClass, pairTally_apply, singleTally_apply, Tally.add_total]
  split_ifs <;> simp

/-- Elimination of `titrx` in `DiffTally D`: `titrx_j = exch_{j, j+1} + titro_{j+1}`. -/
theorem atomTitrx_eq_atomExch_add_atomTitro (j : Fin D) (hj : j.1 + 1 < D) :
    atomTitrx j hj =
      atomExch j ⟨j.1 + 1, hj⟩ + atomTitro ⟨j.1 + 1, hj⟩ (Nat.succ_pos j.1) := by
  apply diffTally_ext <;> funext d <;> simp

private theorem sum_weighted_titro_deltaTotal (c : Fin D → ℤ) (d : Fin D) :
    (∑ j : {j : Fin D // 0 < j.1}, c j.1 * deltaTotal (atomTitro j.1 j.2) d) =
      (if 0 < d.1 then c d else 0) - (if hd : d.1 + 1 < D then c ⟨d.1 + 1, hd⟩ else 0) := by
  simp only [deltaTotal_atomTitro, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · by_cases hd : 0 < d.1
    · simpa [hd] using sum_ite_eq_of_mem Subtype.val_injective (fun j ↦ c j.1) (a := ⟨d, hd⟩) rfl
    · simpa [hd] using sum_ite_eq_zero (f := Subtype.val) (b := d)
        (fun j : {j : Fin D // 0 < j.1} ↦ c j.1) fun x h ↦ hd (h ▸ x.2)
  · by_cases hd : d.1 + 1 < D
    · simpa [hd] using sum_ite_eq_of_mem
        (f := fun j : {j : Fin D // 0 < j.1} ↦
          (⟨j.1.1 - 1, Nat.lt_trans (Nat.sub_lt j.2 Nat.one_pos) j.1.2⟩ : Fin D))
        (fun a b h ↦ Subtype.ext <| Fin.ext <| by
          have := congrArg Fin.val h; have := a.2; have := b.2; dsimp at *; omega)
        (fun j ↦ c j.1) (a := ⟨⟨d.1 + 1, hd⟩, Nat.succ_pos _⟩) (Fin.ext (by simp))
    · simpa [hd] using sum_ite_eq_zero
        (f := fun j : {j : Fin D // 0 < j.1} ↦
          (⟨j.1.1 - 1, Nat.lt_trans (Nat.sub_lt j.2 Nat.one_pos) j.1.2⟩ : Fin D))
        (fun j ↦ c j.1) fun x h ↦ by
          have := congrArg Fin.val h; have := x.2; have := x.1.2; dsimp at *; omega

/-- Elimination of `det_D`: `det_D = r • (tol₁ + ∑_{j > 0} titro_j) + bal_r`. -/
theorem atomDetLast_eq (D r : ℕ) [NeZero D] :
    atomDetLast D =
      (r : ℤ) • (atomTol1 D + ∑ j : {j : Fin D // 0 < j.1}, atomTitro j.1 j.2) +
        atomBal D r := by
  apply diffTally_ext <;> funext d
  · simp [map_sum, Finset.sum_apply]
  · have hsum : (∑ j : {j : Fin D // 0 < j.1}, deltaTotal (atomTitro j.1 j.2) d) =
        (if 0 < d.1 then (1 : ℤ) else 0) - (if d.1 + 1 < D then 1 else 0) := by
      simpa using sum_weighted_titro_deltaTotal (D := D) (fun _ ↦ 1) d
    rw [map_add, Pi.add_apply, deltaTotal_zsmul, map_add, Pi.add_apply, map_sum, Finset.sum_apply,
      hsum, deltaTotal_atomDetLast, deltaTotal_atomTol1, deltaTotal_atomBal]
    have hD := NeZero.pos D; have hd2 := d.2
    split_ifs <;> first | linarith | (exfalso; simp only [Fin.ext_iff, Fin.val_zero] at *; omega)

/-- Transitivity (license to borrow) for formal exchanges:
`exch_{j, k} + exch_{k, ℓ} = exch_{j, ℓ}`. -/
theorem atomExch_add_atomExch (j k ℓ : Fin D) :
    atomExch j k + atomExch k ℓ = atomExch j ℓ := by
  apply diffTally_ext <;> funext d <;> simp

/-- Identification of the formal difference `diffClass q₂ q₁` for every atomic `StepR D r` step. -/
theorem diffClass_of_stepR [NeZero D] {r : ℕ} {q₁ q₂ : Fin D → Tally} (h : StepR D r q₁ q₂) :
    diffClass q₂ q₁ = atomTol1 D ∨
      (∃ (j : Fin D) (hj : 0 < j.1), diffClass q₂ q₁ = atomTitro j hj) ∨
      (∃ (j : Fin D) (hj : j.1 + 1 < D), diffClass q₂ q₁ = atomTitrx j hj) ∨
      diffClass q₂ q₁ = atomDetLast D ∨ diffClass q₂ q₁ = atomBal D 1 ∨
      (∃ (j k : Fin D), j < k ∧ diffClass q₂ q₁ = atomExch j k) ∨
      diffClass q₂ q₁ = atomBal D r := by
  rcases h with (h0 | ht) | hb
  · cases h0 with
    | tol₁ => left; rw [← add_zero q₁, add_assoc, zero_add, diffClass_add_cancel_left]; rfl
    | titro b j hj => exact Or.inr <| Or.inl ⟨j, hj, by rw [diffClass_add_cancel_left]; rfl⟩
    | titrx b j hj =>
      exact Or.inr <| Or.inr <| Or.inl ⟨j, hj, by rw [diffClass_add_cancel_left]; rfl⟩
    | det =>
      refine Or.inr <| Or.inr <| Or.inr <| Or.inl ?_
      rw [← add_zero q₂, add_assoc, zero_add, diffClass_add_cancel_left]; rfl
  · cases ht with
    | bal =>
      refine Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ?_
      rw [← add_zero q₂, add_assoc, zero_add, diffClass_add_cancel_left]; rfl
    | exch b j k hjk =>
      exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
        ⟨j, k, hjk, by rw [diffClass_add_cancel_left]; rfl⟩
  · cases hb with
    | mk =>
      refine Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ?_
      rw [← add_zero q₂, add_assoc, zero_add, diffClass_add_cancel_left]; rfl

end AtomicDifferences

/-! ### 4. Basis Coordinates `(η, γ)` and Isomorphism `DiffTally D ≃+ ℤ^D × ℤ^D` -/

section BasisCoordinates

variable {D : ℕ}

/-- Toxicity-profile coordinate `γ_d(x) = -∑_{j ≤ d} Δt_j(x)` on `DiffTally D`. -/
def gammaCoord {D : ℕ} : DiffTally D →+ (Fin D → ℤ) where
  toFun x d := -∑ j ∈ Finset.univ.filter (fun j : Fin D ↦ j ≤ d), deltaTox x j
  map_zero' := by funext d; simp
  map_add' x y := by funext d; simp only [map_add, Pi.add_apply, Finset.sum_add_distrib, neg_add]

theorem gammaCoord_apply (x : DiffTally D) (d : Fin D) :
    gammaCoord x d = -∑ j ∈ Finset.univ.filter (fun j : Fin D ↦ j ≤ d), deltaTox x j := rfl

/-- `gammaCoord` of a formal difference equals the drop in lower-tail toxicity profile. -/
theorem gammaCoord_diffClass (q' q : Fin D → Tally) (d : Fin D) :
    gammaCoord (diffClass q' q) d = (toxicityProfile q d : ℤ) - (toxicityProfile q' d : ℤ) := by
  simp only [gammaCoord_apply, deltaTox_diffClass, toxicityProfile_def, Finset.sum_sub_distrib,
    Nat.cast_sum, neg_sub]

/-- Net-intensity coordinate `η_d(x) = ∑_{j ≥ d} Δn_j(x) + (1 + r) · γ_{D-1}(x)`. -/
def etaCoord {D : ℕ} [NeZero D] (r : ℕ) : DiffTally D →+ (Fin D → ℤ) where
  toFun x d :=
    (∑ j ∈ Finset.univ.filter (fun j : Fin D ↦ d ≤ j), deltaTotal x j) +
      (1 + (r : ℤ)) * gammaCoord x ⟨D - 1, Nat.sub_lt (NeZero.pos D) Nat.one_pos⟩
  map_zero' := by funext d; simp
  map_add' x y := by funext d; simp only [map_add, Pi.add_apply, Finset.sum_add_distrib]; linarith

theorem etaCoord_apply [NeZero D] (r : ℕ) (x : DiffTally D) (d : Fin D) :
    etaCoord r x d = (∑ j ∈ Finset.univ.filter (fun j : Fin D ↦ d ≤ j), deltaTotal x j) +
      (1 + (r : ℤ)) * gammaCoord x ⟨D - 1, Nat.sub_lt (NeZero.pos D) Nat.one_pos⟩ := rfl

/-- `etaCoord` of a formal difference in terms of `netDoseIntensity` and `gammaCoord`. -/
theorem etaCoord_diffClass [NeZero D] (r : ℕ) (q' q : Fin D → Tally) (d : Fin D) :
    etaCoord r (diffClass q' q) d =
      (netDoseIntensity q' d : ℤ) - (netDoseIntensity q d : ℤ) +
        (1 + (r : ℤ)) *
          gammaCoord (diffClass q' q) ⟨D - 1, Nat.sub_lt (NeZero.pos D) Nat.one_pos⟩ := by
  simp only [etaCoord_apply, deltaTotal_diffClass, netDoseIntensity_def, doseIntensity_def,
    Finset.sum_sub_distrib, Nat.cast_sum]

/-- First recurrence relation: `Δt_0 = -γ_0`. -/
theorem deltaTox_zero_eq [NeZero D] (x : DiffTally D) : deltaTox x 0 = -gammaCoord x 0 := by
  rw [gammaCoord_apply, filter_le_zero, Finset.sum_singleton, neg_neg]

/-- Toxicity recurrence relation: `Δt_d = γ_{d-1} - γ_d` for `0 < d`. -/
theorem deltaTox_succ_eq (x : DiffTally D) {d : Fin D} (hd : 0 < d.1) :
    deltaTox x d =
      gammaCoord x ⟨d.1 - 1, Nat.lt_trans (Nat.sub_lt hd Nat.one_pos) d.2⟩ - gammaCoord x d := by
  have hnot : d ∉ Finset.univ.filter (fun j : Fin D ↦
      j ≤ ⟨d.1 - 1, Nat.lt_trans (Nat.sub_lt hd Nat.one_pos) d.2⟩) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
  simp only [gammaCoord_apply, filter_le_eq_insert hd, Finset.sum_insert hnot]; linarith

/-- Total-count sum identity: `∑_d Δn_d = η_0 - (1 + r) · γ_{D-1}`. -/
theorem sum_deltaTotal_eq [NeZero D] (r : ℕ) (x : DiffTally D) :
    (∑ d : Fin D, deltaTotal x d) = etaCoord r x 0 -
      (1 + (r : ℤ)) * gammaCoord x ⟨D - 1, Nat.sub_lt (NeZero.pos D) Nat.one_pos⟩ := by
  have h := etaCoord_apply r x 0; rw [filter_zero_le] at h; linarith

/-- Total-count recurrence relation: `Δn_d = η_d - η_{d+1}` for `d + 1 < D`. -/
theorem deltaTotal_eq_sub [NeZero D] (r : ℕ) (x : DiffTally D) {d : Fin D} (hd : d.1 + 1 < D) :
    deltaTotal x d = etaCoord r x d - etaCoord r x ⟨d.1 + 1, hd⟩ := by
  have hnot : d ∉ Finset.univ.filter (fun j : Fin D ↦ (⟨d.1 + 1, hd⟩ : Fin D) ≤ j) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
  simp only [etaCoord_apply, filter_ge_eq_insert hd, Finset.sum_insert hnot]; linarith

/-- Highest-dose total-count identity: `Δn_{D-1} = η_{D-1} - (1 + r) · γ_{D-1}`. -/
theorem deltaTotal_last_eq [NeZero D] (r : ℕ) (x : DiffTally D) :
    deltaTotal x ⟨D - 1, Nat.sub_lt (NeZero.pos D) Nat.one_pos⟩ =
      etaCoord r x ⟨D - 1, Nat.sub_lt (NeZero.pos D) Nat.one_pos⟩ -
        (1 + (r : ℤ)) * gammaCoord x ⟨D - 1, Nat.sub_lt (NeZero.pos D) Nat.one_pos⟩ := by
  have h := etaCoord_apply r x ⟨D - 1, Nat.sub_lt (NeZero.pos D) Nat.one_pos⟩
  rw [filter_last_le, Finset.sum_singleton] at h; linarith

/-- Explicit basis expansion reconstructing an element of `DiffTally D` from `(η, γ)`. -/
def ofCoords (D r : ℕ) [NeZero D] (η γ : Fin D → ℤ) : DiffTally D :=
  η 0 • atomTol1 D + (∑ j : {j : Fin D // 0 < j.1}, η j.1 • atomTitro j.1 j.2) +
    (∑ j : {j : Fin D // j.1 + 1 < D}, γ j.1 • atomExch j.1 ⟨j.1 + 1, j.2⟩) +
    γ ⟨D - 1, Nat.sub_lt (NeZero.pos D) Nat.one_pos⟩ • atomBal D r

theorem ofCoords_def (D r : ℕ) [NeZero D] (η γ : Fin D → ℤ) :
    ofCoords D r η γ =
      η 0 • atomTol1 D + (∑ j : {j : Fin D // 0 < j.1}, η j.1 • atomTitro j.1 j.2) +
        (∑ j : {j : Fin D // j.1 + 1 < D}, γ j.1 • atomExch j.1 ⟨j.1 + 1, j.2⟩) +
        γ ⟨D - 1, Nat.sub_lt (NeZero.pos D) Nat.one_pos⟩ • atomBal D r := rfl

private theorem sum_weighted_exch_deltaTox (γ : Fin D → ℤ) (d : Fin D) :
    (∑ j : {j : Fin D // j.1 + 1 < D}, γ j.1 * deltaTox (atomExch j.1 ⟨j.1 + 1, j.2⟩) d) =
      (if hd : 0 < d.1 then γ ⟨d.1 - 1, Nat.lt_trans (Nat.sub_lt hd Nat.one_pos) d.2⟩ else 0) -
        (if d.1 + 1 < D then γ d else 0) := by
  simp only [deltaTox_atomExch, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · by_cases hd : 0 < d.1
    · have hp : (⟨d.1 - 1, Nat.lt_trans (Nat.sub_lt hd Nat.one_pos) d.2⟩ : Fin D).1 + 1 < D := by
        dsimp only; have := d.2; omega
      simpa [hd] using sum_ite_eq_of_mem
        (f := fun j : {j : Fin D // j.1 + 1 < D} ↦ (⟨j.1.1 + 1, j.2⟩ : Fin D))
        (fun a b h ↦ Subtype.ext <| Fin.ext <| by have := congrArg Fin.val h; dsimp at *; omega)
        (fun j ↦ γ j.1)
        (a := ⟨⟨d.1 - 1, Nat.lt_trans (Nat.sub_lt hd Nat.one_pos) d.2⟩, hp⟩)
        (Fin.ext (by dsimp only; omega))
    · simpa [hd] using sum_ite_eq_zero
        (f := fun j : {j : Fin D // j.1 + 1 < D} ↦ (⟨j.1.1 + 1, j.2⟩ : Fin D))
        (fun j ↦ γ j.1) fun x h ↦ by have := congrArg Fin.val h; dsimp at *; omega
  · by_cases hd : d.1 + 1 < D
    · simpa [hd] using sum_ite_eq_of_mem Subtype.val_injective (fun j ↦ γ j.1) (a := ⟨d, hd⟩) rfl
    · simpa [hd] using sum_ite_eq_zero (f := Subtype.val) (b := d)
        (fun j : {j : Fin D // j.1 + 1 < D} ↦ γ j.1) fun x h ↦ hd (h ▸ x.2)

private theorem deltaTox_ofCoords [NeZero D] (r : ℕ) (η γ : Fin D → ℤ) (d : Fin D) :
    deltaTox (ofCoords D r η γ) d =
      (if hd : 0 < d.1 then γ ⟨d.1 - 1, Nat.lt_trans (Nat.sub_lt hd Nat.one_pos) d.2⟩ else 0) -
        γ d := by
  rw [ofCoords_def]
  simp only [map_add, Pi.add_apply, map_sum, Finset.sum_apply, deltaTox_zsmul, deltaTox_atomTol1,
    deltaTox_atomTitro, mul_zero, Finset.sum_const_zero, add_zero, zero_add,
    sum_weighted_exch_deltaTox, deltaTox_atomBal]
  have hD := NeZero.pos D; have hd2 := d.2
  by_cases hlast : d = ⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩
  · subst hlast; have hlt : ¬ D - 1 + 1 < D := by omega
    simp only [hlt, ↓reduceIte]; linarith
  · have hlt : d.1 + 1 < D := by simp only [Fin.ext_iff] at hlast; omega
    simp only [hlt, hlast, ↓reduceIte]; linarith

private theorem deltaTotal_ofCoords [NeZero D] (r : ℕ) (η γ : Fin D → ℤ) (d : Fin D) :
    deltaTotal (ofCoords D r η γ) d = η d - if hd : d.1 + 1 < D then η ⟨d.1 + 1, hd⟩
      else (1 + (r : ℤ)) * γ ⟨D - 1, Nat.sub_lt (NeZero.pos D) Nat.one_pos⟩ := by
  rw [ofCoords_def]
  simp only [map_add, Pi.add_apply, map_sum, Finset.sum_apply, deltaTotal_zsmul,
    deltaTotal_atomTol1, deltaTotal_atomExch, mul_zero, Finset.sum_const_zero, add_zero,
    sum_weighted_titro_deltaTotal, deltaTotal_atomBal]
  have hD := NeZero.pos D; have hd2 := d.2
  split_ifs <;> first | (subst_vars; linarith) |
    (exfalso; simp only [Fin.ext_iff, Fin.val_zero] at *; omega)

/-- Evaluating `gammaCoord` on `ofCoords D r η γ` recovers `γ`. -/
@[simp, grind =] theorem gammaCoord_ofCoords [NeZero D] (r : ℕ) (η γ : Fin D → ℤ) :
    gammaCoord (ofCoords D r η γ) = γ := by
  have haux : ∀ k : ℕ, ∀ hk : k < D, gammaCoord (ofCoords D r η γ) ⟨k, hk⟩ = γ ⟨k, hk⟩ := by
    intro k; induction k with
    | zero =>
      intro hk; have hz : (⟨0, hk⟩ : Fin D) = 0 := rfl
      rw [hz, gammaCoord_apply, filter_le_zero, Finset.sum_singleton, deltaTox_ofCoords]; simp
    | succ k ih =>
      intro hk; let d : Fin D := ⟨k + 1, hk⟩; have hd : 0 < d.1 := Nat.succ_pos k
      have hstep := deltaTox_succ_eq (ofCoords D r η γ) hd
      have htox := deltaTox_ofCoords r η γ d; simp only [hd, ↓reduceDIte] at htox
      have hprev : (⟨d.1 - 1, Nat.lt_trans (Nat.sub_lt hd Nat.one_pos) d.2⟩ : Fin D) =
          ⟨k, Nat.lt_of_succ_lt hk⟩ := Fin.ext (by simp [d])
      rw [hprev] at hstep htox; have ih' := ih (Nat.lt_of_succ_lt hk)
      change gammaCoord (ofCoords D r η γ) d = γ d; linarith
  funext d; exact haux d.1 d.2

/-- Evaluating `etaCoord r` on `ofCoords D r η γ` recovers `η`. -/
@[simp, grind =] theorem etaCoord_ofCoords [NeZero D] (r : ℕ) (η γ : Fin D → ℤ) :
    etaCoord r (ofCoords D r η γ) = η := by
  have haux : ∀ gap k : ℕ, D - 1 - k = gap → ∀ hk : k < D,
      etaCoord r (ofCoords D r η γ) ⟨k, hk⟩ = η ⟨k, hk⟩ := by
    intro gap; induction gap with
    | zero =>
      intro k hgap hk
      have hlast : (⟨k, hk⟩ : Fin D) = ⟨D - 1, Nat.sub_lt (NeZero.pos D) Nat.one_pos⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hlast]
      have h1 := deltaTotal_last_eq r (ofCoords D r η γ)
      have h2 := deltaTotal_ofCoords r η γ ⟨D - 1, Nat.sub_lt (NeZero.pos D) Nat.one_pos⟩
      have hnot : ¬ (⟨D - 1, Nat.sub_lt (NeZero.pos D) Nat.one_pos⟩ : Fin D).1 + 1 < D := by
        dsimp only; have := NeZero.pos D; omega
      simp only [hnot, ↓reduceDIte, gammaCoord_ofCoords] at h1 h2; linarith
    | succ gap ih =>
      intro k hgap hk
      have hsucc : k + 1 < D := by omega
      let d : Fin D := ⟨k, hk⟩
      have h1 := deltaTotal_eq_sub r (ofCoords D r η γ) (d := d) hsucc
      have h2 := deltaTotal_ofCoords r η γ d
      have hlt : d.1 + 1 < D := hsucc
      simp only [hlt, ↓reduceDIte] at h2
      have ih' := ih (k + 1) (by omega) hsucc
      change etaCoord r (ofCoords D r η γ) d = η d; linarith
  funext d; exact haux (D - 1 - d.1) d.1 rfl d.2

/-- Exact basis expansion of any formal difference in `DiffTally D`. -/
theorem diffTally_eq_basis_sum [NeZero D] (r : ℕ) (x : DiffTally D) :
    x = ofCoords D r (etaCoord r x) (gammaCoord x) := by
  apply diffTally_ext <;> funext d
  · rw [deltaTox_ofCoords]
    by_cases hd : 0 < d.1
    · simp only [hd, ↓reduceDIte]; exact deltaTox_succ_eq x hd
    · have h0 : d = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      subst h0; simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_sub]
      exact deltaTox_zero_eq x
  · rw [deltaTotal_ofCoords]
    by_cases hd : d.1 + 1 < D
    · simp only [hd, ↓reduceDIte]; exact deltaTotal_eq_sub r x hd
    · have hlast : d = ⟨D - 1, Nat.sub_lt (NeZero.pos D) Nat.one_pos⟩ :=
        Fin.ext (by dsimp only; have := d.2; omega)
      simp only [hd, ↓reduceDIte]; rw [hlast]; exact deltaTotal_last_eq r x

/-- Uniqueness of basis coordinates `(η, γ) ∈ ℤ^D × ℤ^D` for every formal difference. -/
theorem existsUnique_basis_coords [NeZero D] (r : ℕ) (x : DiffTally D) :
    ∃! p : (Fin D → ℤ) × (Fin D → ℤ), x = ofCoords D r p.1 p.2 :=
  ⟨(etaCoord r x, gammaCoord x), diffTally_eq_basis_sum r x, by
    rintro ⟨η, γ⟩ rfl
    exact Prod.ext (etaCoord_ofCoords r η γ).symm (gammaCoord_ofCoords r η γ).symm⟩

/-- Additive group isomorphism `DiffTally D ≃+ (Fin D → ℤ) × (Fin D → ℤ)` mapping a formal
difference to its basis coordinate pair `(η, γ)`. -/
def coordEquiv (D r : ℕ) [NeZero D] : DiffTally D ≃+ (Fin D → ℤ) × (Fin D → ℤ) where
  toFun x := (etaCoord r x, gammaCoord x)
  invFun p := ofCoords D r p.1 p.2
  left_inv x := (diffTally_eq_basis_sum r x).symm
  right_inv p := Prod.ext (etaCoord_ofCoords r p.1 p.2) (gammaCoord_ofCoords r p.1 p.2)
  map_add' x y := Prod.ext (map_add (etaCoord r) x y) (map_add gammaCoord x y)

@[simp, grind =] theorem coordEquiv_apply [NeZero D] (r : ℕ) (x : DiffTally D) :
    coordEquiv D r x = (etaCoord r x, gammaCoord x) := rfl
@[simp, grind =] theorem coordEquiv_symm_apply [NeZero D] (r : ℕ)
    (p : (Fin D → ℤ) × (Fin D → ℤ)) : (coordEquiv D r).symm p = ofCoords D r p.1 p.2 := rfl

end BasisCoordinates

/-! ### 5. Explicit Characterization Theorem for `⪯_r` -/

section Characterization

variable {D : ℕ}

private theorem coords_nonneg_of_stepR [NeZero D] {r : ℕ} [NeZero r] {q₁ q₂ : Fin D → Tally}
    (h : StepR D r q₁ q₂) :
    (∀ d : Fin D, 0 ≤ etaCoord r (diffClass q₂ q₁) d) ∧
      (∀ d : Fin D, 0 ≤ gammaCoord (diffClass q₂ q₁) d) := by
  have hD := NeZero.pos D
  have hleLast : ∀ i : Fin D, i ≤ ⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩ := fun i ↦ by
    simp only [Fin.le_def]; have := i.2; omega
  have hbal : ∀ s ≤ r, (∀ d : Fin D, 0 ≤ etaCoord r (atomBal D s) d) ∧
      (∀ d : Fin D, 0 ≤ gammaCoord (atomBal D s) d) := fun s hs ↦ ⟨fun d ↦ by
    simp only [atomBal, etaCoord_diffClass, gammaCoord_diffClass, netDoseIntensity_singleTally,
      netDoseIntensity_zero, toxicityProfile_singleTally, toxicityProfile_zero, Tally.balRat_total,
      Tally.balRat_tox, hleLast, ↓reduceIte, Nat.cast_zero, Nat.cast_add, Nat.cast_one, zero_sub,
      sub_zero, mul_one]; omega, fun d ↦ by
    simp only [atomBal, gammaCoord_diffClass, toxicityProfile_singleTally, toxicityProfile_zero,
      Tally.balRat_tox, Nat.cast_zero, sub_zero]; split_ifs <;> omega⟩
  have htitro : ∀ (j : Fin D) (hj : 0 < j.1),
      (∀ d, 0 ≤ etaCoord r (atomTitro j hj) d) ∧ (∀ d, 0 ≤ gammaCoord (atomTitro j hj) d) :=
    fun j hj ↦ ⟨fun d ↦ by
      simp only [atomTitro, etaCoord_diffClass, gammaCoord_diffClass, netDoseIntensity_singleTally,
        toxicityProfile_singleTally, Tally.tol_total, Tally.tol_tox, ite_self, sub_self, mul_zero,
        add_zero]
      exact ite_sub_ite_nonneg fun h2 ↦ h2.trans (by simp only [Fin.le_def]; omega), fun d ↦ by
      simp only [atomTitro, gammaCoord_diffClass, toxicityProfile_singleTally, Tally.tol_tox,
        ite_self, sub_self, le_refl]⟩
  have hexch : ∀ {j k : Fin D}, j < k →
      (∀ d, 0 ≤ etaCoord r (atomExch j k) d) ∧ (∀ d, 0 ≤ gammaCoord (atomExch j k) d) :=
    fun hjk ↦ ⟨fun d ↦ by
      simp only [atomExch, etaCoord_diffClass, gammaCoord_diffClass, pairTally_def,
        netDoseIntensity_add, netDoseIntensity_singleTally, toxicityProfile_add,
        toxicityProfile_singleTally, Tally.tol_total, Tally.toxOne_total, Tally.tol_tox,
        Tally.toxOne_tox, hleLast, ↓reduceIte, zero_add, add_zero, sub_self, mul_zero, le_refl],
      fun d ↦ by
      simp only [atomExch, gammaCoord_diffClass, pairTally_def, toxicityProfile_add,
        toxicityProfile_singleTally, Tally.tol_tox, Tally.toxOne_tox, zero_add, add_zero, ite_self]
      exact ite_sub_ite_nonneg fun h2 ↦ hjk.le.trans h2⟩
  rcases diffClass_of_stepR h with htol | ⟨j, hj, h1⟩ | ⟨j, hj, h1⟩ | hdet | hbal1 |
    ⟨j, k, hjk, h1⟩ | hbalr
  · rw [htol]; exact ⟨fun d ↦ by
      simp only [atomTol1, etaCoord_diffClass, gammaCoord_diffClass, netDoseIntensity_singleTally,
        netDoseIntensity_zero, toxicityProfile_singleTally, toxicityProfile_zero, Tally.tol_total,
        Tally.tol_tox, Nat.cast_zero, sub_zero]; split_ifs <;> omega, fun d ↦ by
      simp only [atomTol1, gammaCoord_diffClass, toxicityProfile_singleTally, toxicityProfile_zero,
        Tally.tol_tox, ite_self, sub_self, le_refl]⟩
  · rw [h1]; exact htitro j hj
  · rw [h1, atomTitrx_eq_atomExch_add_atomTitro]
    have hE := hexch (show j < ⟨j.1 + 1, hj⟩ from Nat.lt_succ_self _)
    have hT := htitro ⟨j.1 + 1, hj⟩ (Nat.succ_pos j.1)
    exact ⟨fun d ↦ by rw [map_add, Pi.add_apply]; exact add_nonneg (hE.1 d) (hT.1 d),
      fun d ↦ by rw [map_add, Pi.add_apply]; exact add_nonneg (hE.2 d) (hT.2 d)⟩
  · rw [hdet, show atomDetLast D = atomBal D 0 by simp [atomDetLast, atomBal]]
    exact hbal 0 (Nat.zero_le r)
  · rw [hbal1]; exact hbal 1 NeZero.one_le
  · rw [h1]; exact hexch hjk
  · rw [hbalr]; exact hbal r le_rfl

private def decTolAt (x : Fin D → Tally) (d : Fin D) (h : 1 ≤ (x d).tolerated) : Fin D → Tally :=
  fun j ↦ if j = d then Tally.mk (x d).tox ((x d).total - 1) (by
    have := (x d).tox_le_total; have := (x d).tox_add_tolerated; omega) else x j

private theorem eq_decTolAt_add {x : Fin D → Tally} {d : Fin D} (h : 1 ≤ (x d).tolerated) :
    x = decTolAt x d h + singleTally d Tally.tol := funext fun j ↦ by
  by_cases hj : j = d
  · subst hj; have := (x j).tox_le_total; have := (x j).tox_add_tolerated
    apply Tally.ext; · simp [decTolAt]
    · simp [decTolAt]; omega
  · simp [decTolAt, hj]

private def decToxAt (x : Fin D → Tally) (d : Fin D) (h : 1 ≤ (x d).tox) : Fin D → Tally :=
  fun j ↦ if j = d then Tally.mk ((x d).tox - 1) ((x d).total - 1) (by
    have := (x d).tox_le_total; omega) else x j

private theorem eq_decToxAt_add {x : Fin D → Tally} {d : Fin D} (h : 1 ≤ (x d).tox) :
    x = decToxAt x d h + singleTally d Tally.toxOne := funext fun j ↦ by
  by_cases hj : j = d
  · subst hj; have := (x j).tox_le_total
    apply Tally.ext <;> simp only [Pi.add_apply, singleTally_apply_same, Tally.add_tox,
      Tally.add_total, decToxAt, ↓reduceIte, Tally.mk_tox, Tally.mk_total, Tally.toxOne_tox,
      Tally.toxOne_total] <;> omega
  · simp [decToxAt, hj]

private theorem leR_add_singleTally_nsmul_tol [NeZero D] (r k : ℕ) (q : Fin D → Tally) :
    leR D r q (q + singleTally 0 (k • Tally.tol)) := by
  induction k with
  | zero => simp [leR_refl]
  | succ k ih =>
    rw [succ_nsmul, singleTally_add, ← add_assoc]
    exact leR_trans ih (leR_of_step (Or.inl (Or.inl (StepZero.tol₁ _))))

private theorem leR_add_singleTally_nsmul_balRat [NeZero D] (r m : ℕ) (q : Fin D → Tally) :
    leR D r
      (q + singleTally ⟨D - 1, Nat.sub_lt (NeZero.pos D) Nat.one_pos⟩ (m • Tally.balRat r)) q := by
  induction m with
  | zero => simp [leR_refl]
  | succ m ih =>
    rw [succ_nsmul, singleTally_add, ← add_assoc]
    exact leR_trans (leR_of_step (Or.inr (StepBal.mk _))) ih

private theorem netDoseIntensity_shift_succ {b : Fin D → Tally} {a : Fin D} (haPos : 0 < a.1)
    {t : Tally} (ht : t.total = 1) (d : Fin D) :
    netDoseIntensity (b + singleTally a t) d =
      netDoseIntensity (b + singleTally ⟨a.1 - 1, Nat.lt_trans (Nat.sub_lt haPos Nat.one_pos) a.2⟩
        t) d + if d = a then 1 else 0 := by
  simp only [netDoseIntensity_add, netDoseIntensity_singleTally, ht]
  split_ifs <;> first | omega | (exfalso; simp only [Fin.le_def, Fin.ext_iff] at *; omega)

private theorem toxicityProfile_shift_succ {b : Fin D → Tally} {a : Fin D} (haPos : 0 < a.1)
    (d : Fin D) :
    toxicityProfile (b + singleTally a Tally.toxOne) d +
        (if d = ⟨a.1 - 1, Nat.lt_trans (Nat.sub_lt haPos Nat.one_pos) a.2⟩ then 1 else 0) =
      toxicityProfile (b + singleTally ⟨a.1 - 1, Nat.lt_trans (Nat.sub_lt haPos Nat.one_pos) a.2⟩
        Tally.toxOne) d := by
  simp only [toxicityProfile_add, toxicityProfile_singleTally, Tally.toxOne_tox]
  split_ifs <;> first | omega | (exfalso; simp only [Fin.le_def, Fin.ext_iff] at *; omega)

private theorem sum_measure_lt {N₁ N' N₂ T₁ T' T₂ : Fin D → ℕ}
    (hN : ∀ d, N₁ d ≤ N' d ∧ N' d ≤ N₂ d) (hT : ∀ d, T₂ d ≤ T' d ∧ T' d ≤ T₁ d)
    (hstrict : (∃ d, N₁ d < N' d) ∨ ∃ d, T' d < T₁ d) :
    (∑ d : Fin D, (N₂ d - N' d)) + (∑ d : Fin D, (T' d - T₂ d)) <
      (∑ d : Fin D, (N₂ d - N₁ d)) + (∑ d : Fin D, (T₁ d - T₂ d)) := by
  have hNle : (∑ d : Fin D, (N₂ d - N' d)) ≤ ∑ d : Fin D, (N₂ d - N₁ d) :=
    Finset.sum_le_sum fun d _ ↦ by have := hN d; omega
  have hTle : (∑ d : Fin D, (T' d - T₂ d)) ≤ ∑ d : Fin D, (T₁ d - T₂ d) :=
    Finset.sum_le_sum fun d _ ↦ by have := hT d; omega
  rcases hstrict with ⟨d₀, hd₀⟩ | ⟨d₀, hd₀⟩
  · have := Finset.sum_lt_sum (s := Finset.univ) (f := fun d ↦ N₂ d - N' d)
      (g := fun d ↦ N₂ d - N₁ d) (fun d _ ↦ by have := hN d; omega)
      ⟨d₀, Finset.mem_univ d₀, by have := hN d₀; omega⟩
    omega
  · have := Finset.sum_lt_sum (s := Finset.univ) (f := fun d ↦ T' d - T₂ d)
      (g := fun d ↦ T₁ d - T₂ d) (fun d _ ↦ by have := hT d; omega)
      ⟨d₀, Finset.mem_univ d₀, by have := hT d₀; omega⟩
    omega

private theorem leR_of_same_sums [NeZero D] (r : ℕ) :
    ∀ S : ℕ, ∀ {q₁ q₂ : Fin D → Tally},
      (∑ d : Fin D, (netDoseIntensity q₂ d - netDoseIntensity q₁ d)) +
        (∑ d : Fin D, (toxicityProfile q₁ d - toxicityProfile q₂ d)) = S →
      netDoseIntensity q₁ 0 = netDoseIntensity q₂ 0 →
      (∀ d : Fin D, netDoseIntensity q₁ d ≤ netDoseIntensity q₂ d) →
      toxicityProfile q₁ ⟨D - 1, Nat.sub_lt (NeZero.pos D) Nat.one_pos⟩ =
        toxicityProfile q₂ ⟨D - 1, Nat.sub_lt (NeZero.pos D) Nat.one_pos⟩ →
      (∀ d : Fin D, toxicityProfile q₂ d ≤ toxicityProfile q₁ d) →
      leR D r q₁ q₂ := by
  intro S; induction S using Nat.strongRecOn with
  | ind S ih =>
    intro q₁ q₂ hS hN0 hNle hTlast hTge
    let last : Fin D := ⟨D - 1, Nat.sub_lt (NeZero.pos D) Nat.one_pos⟩
    by_cases hN : ∃ d : Fin D, netDoseIntensity q₁ d < netDoseIntensity q₂ d
    · obtain ⟨a, haLt, haMin⟩ := fin_exists_min hN
      have haPos : 0 < a.1 := by
        by_contra h0; have : a = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
        rw [this, hN0] at haLt; exact lt_irrefl _ haLt
      let aPrev : Fin D := ⟨a.1 - 1, Nat.lt_trans (Nat.sub_lt haPos Nat.one_pos) a.2⟩
      have haPrevEq : netDoseIntensity q₁ aPrev = netDoseIntensity q₂ aPrev := by
        have := haMin aPrev (by simp only [Fin.lt_def, aPrev]; omega); have := hNle aPrev; omega
      have haPrevSucc : aPrev.1 + 1 < D := by dsimp [aPrev]; have := a.2; omega
      have haEqSucc : (⟨aPrev.1 + 1, haPrevSucc⟩ : Fin D) = a := Fin.ext (by dsimp [aPrev]; omega)
      have htotLt : (q₂ aPrev).total < (q₁ aPrev).total := by
        have h1 : netDoseIntensity q₁ aPrev = (q₁ aPrev).total + netDoseIntensity q₁ a := by
          simpa only [haEqSucc, ← netDoseIntensity_def] using
            doseIntensity_eq_add_succ (fun j ↦ (q₁ j).total) haPrevSucc
        have h2 : netDoseIntensity q₂ aPrev = (q₂ aPrev).total + netDoseIntensity q₂ a := by
          simpa only [haEqSucc, ← netDoseIntensity_def] using
            doseIntensity_eq_add_succ (fun j ↦ (q₂ j).total) haPrevSucc
        omega
      have hstepA : ∃ q' : Fin D → Tally, StepR D r q₁ q' ∧
          (∀ d, netDoseIntensity q' d = netDoseIntensity q₁ d + if d = a then 1 else 0) ∧
          toxicityProfile q' last = toxicityProfile q₂ last ∧
          (∀ d, toxicityProfile q₂ d ≤ toxicityProfile q' d ∧
            toxicityProfile q' d ≤ toxicityProfile q₁ d) := by
        by_cases htol : 1 ≤ (q₁ aPrev).tolerated
        · let b := decTolAt q₁ aPrev htol; let q' := b + singleTally a Tally.tol
          have hq₁Eq : q₁ = b + singleTally aPrev Tally.tol := eq_decTolAt_add htol
          have hT' : ∀ d, toxicityProfile q' d = toxicityProfile q₁ d := fun d ↦ by
            conv_rhs => rw [hq₁Eq]
            simp [q']
          exact ⟨q', hq₁Eq ▸ Or.inl (Or.inl (StepZero.titro b a haPos)),
            fun d ↦ hq₁Eq ▸ netDoseIntensity_shift_succ haPos rfl d,
            by rw [hT', hTlast], fun d ↦ ⟨by rw [hT']; exact hTge d, by rw [hT']⟩⟩
        · have htox1 : 1 ≤ (q₁ aPrev).tox := by have := (q₁ aPrev).tox_add_tolerated; omega
          have hTlt : toxicityProfile q₂ aPrev < toxicityProfile q₁ aPrev := by
            have : (q₂ aPrev).tox < (q₁ aPrev).tox := by
              have := (q₁ aPrev).tox_add_tolerated; have := (q₂ aPrev).tox_le_total; omega
            by_cases hp0 : 0 < aPrev.1
            · rw [toxicityProfile_eq_add_pred q₁ hp0, toxicityProfile_eq_add_pred q₂ hp0]
              have := hTge ⟨aPrev.1 - 1, Nat.lt_trans (Nat.sub_lt hp0 Nat.one_pos) aPrev.2⟩; omega
            · have hz : aPrev = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
              rw [hz, toxicityProfile_zero_apply, toxicityProfile_zero_apply]; rwa [← hz]
          let b := decToxAt q₁ aPrev htox1; let q' := b + singleTally a Tally.toxOne
          have hq₁Eq : q₁ = b + singleTally aPrev Tally.toxOne := eq_decToxAt_add htox1
          have hT' : ∀ d,
              toxicityProfile q' d + (if d = aPrev then 1 else 0) = toxicityProfile q₁ d :=
            fun d ↦ hq₁Eq ▸ toxicityProfile_shift_succ haPos d
          refine ⟨q', ?_, fun d ↦ hq₁Eq ▸ netDoseIntensity_shift_succ haPos rfl d, ?_, fun d ↦ ?_⟩
          · rw [hq₁Eq, show q' = b + singleTally ⟨aPrev.1 + 1, haPrevSucc⟩ Tally.toxOne by
              rw [haEqSucc]]
            exact Or.inl (Or.inl (StepZero.titrx b aPrev haPrevSucc))
          · have hne : last ≠ aPrev := fun h ↦ by
              have := congrArg Fin.val h; dsimp [last, aPrev] at *; have := a.2; omega
            have h := hT' last; simp only [hne, ↓reduceIte, add_zero] at h; rw [h, hTlast]
          · have h := hT' d; split_ifs at h with hdp
            · subst hdp; omega
            · have := hTge d; omega
      rcases hstepA with ⟨q', hstep, hN', hTlast', hT'⟩
      have hNle' : ∀ d, netDoseIntensity q' d ≤ netDoseIntensity q₂ d := fun d ↦ by
        rw [hN' d]; split_ifs with hda
        · subst hda; omega
        · have := hNle d; omega
      have hSlt := hS ▸ sum_measure_lt (N' := netDoseIntensity q') (T' := toxicityProfile q')
        (fun d ↦ ⟨by rw [hN' d]; omega, hNle' d⟩) hT' (Or.inl ⟨a, by rw [hN' a]; simp⟩)
      have haNe0 : (0 : Fin D) ≠ a := fun h ↦ by have := congrArg Fin.val h; simp at *; omega
      exact leR_trans (leR_of_step hstep)
        (ih _ hSlt rfl (by rw [hN' 0]; simp only [haNe0, ↓reduceIte, add_zero, hN0])
          hNle' hTlast' (fun d ↦ (hT' d).1))
    · have hNeq : netDoseIntensity q₁ = netDoseIntensity q₂ := funext fun d ↦ by
        have := hNle d; have : ¬ netDoseIntensity q₁ d < netDoseIntensity q₂ d := fun h ↦ hN ⟨d, h⟩
        omega
      have htotEq : ∀ d : Fin D, (q₁ d).total = (q₂ d).total :=
        fun d ↦ congrFun (eq_of_doseIntensity_eq hNeq) d
      by_cases hT : ∃ d : Fin D, toxicityProfile q₂ d < toxicityProfile q₁ d
      · obtain ⟨a, haLt, haMin⟩ := fin_exists_min hT
        have hexC : ∃ k : Fin D, a < k ∧ toxicityProfile q₁ k = toxicityProfile q₂ k := by
          refine ⟨last, ?_, hTlast⟩; by_contra hge
          have : a = last := Fin.ext (by simp only [Fin.lt_def, last] at hge ⊢; have := a.2; omega)
          rw [this, hTlast] at haLt; exact lt_irrefl _ haLt
        obtain ⟨c, ⟨hac, hcEq⟩, hcMin⟩ := fin_exists_min hexC
        have hbetween : ∀ m : Fin D, a ≤ m → m < c →
            toxicityProfile q₂ m < toxicityProfile q₁ m := fun m ham hmc ↦ by
          by_cases hma : m = a
          · rwa [hma]
          · have hlt : a < m := lt_of_le_of_ne ham (Ne.symm hma)
            have hne : toxicityProfile q₁ m ≠ toxicityProfile q₂ m :=
              fun heq ↦ hcMin m hmc ⟨hlt, heq⟩
            have := hTge m; omega
        have htoxA : 1 ≤ (q₁ a).tox := by
          by_cases ha0 : 0 < a.1
          · let aPrev : Fin D := ⟨a.1 - 1, Nat.lt_trans (Nat.sub_lt ha0 Nat.one_pos) a.2⟩
            have := haMin aPrev (by simp only [Fin.lt_def, aPrev]; omega); have := hTge aPrev
            rw [toxicityProfile_eq_add_pred q₁ ha0, toxicityProfile_eq_add_pred q₂ ha0] at haLt
            change toxicityProfile q₂ aPrev + (q₂ a).tox <
              toxicityProfile q₁ aPrev + (q₁ a).tox at haLt; omega
          · have hz : a = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
            rw [hz, toxicityProfile_zero_apply, toxicityProfile_zero_apply] at haLt; rw [hz]; omega
        have htolC : 1 ≤ (q₁ c).tolerated := by
          have hcPos : 0 < c.1 := by have : a.1 < c.1 := hac; omega
          let cPrev : Fin D := ⟨c.1 - 1, Nat.lt_trans (Nat.sub_lt hcPos Nat.one_pos) c.2⟩
          have hcpLt := hbetween cPrev (by simp only [Fin.le_def, cPrev]; have : a.1 < c.1 := hac
                                           omega) (by simp only [Fin.lt_def, cPrev]; omega)
          rw [toxicityProfile_eq_add_pred q₁ hcPos, toxicityProfile_eq_add_pred q₂ hcPos] at hcEq
          change toxicityProfile q₁ cPrev + (q₁ c).tox =
            toxicityProfile q₂ cPrev + (q₂ c).tox at hcEq
          have := htotEq c; have := (q₂ c).tox_le_total; have := (q₁ c).tox_add_tolerated; omega
        let b₁ := decToxAt q₁ a htoxA
        have htolC' : 1 ≤ (b₁ c).tolerated := by simpa [b₁, decToxAt, hac.ne'] using htolC
        let b := decTolAt b₁ c htolC'; let q' := b + pairTally a c Tally.tol Tally.toxOne
        have hq₁Eq : q₁ = b + pairTally a c Tally.toxOne Tally.tol := by
          rw [show q₁ = b₁ + singleTally a Tally.toxOne from eq_decToxAt_add htoxA,
            eq_decTolAt_add htolC', add_assoc, add_comm (singleTally c Tally.tol), ← pairTally_def]
        have hN' : ∀ d : Fin D, netDoseIntensity q' d = netDoseIntensity q₁ d := fun d ↦ by
          conv_rhs => rw [hq₁Eq]
          simp [q', pairTally_def]
        have hT' : ∀ d : Fin D,
            toxicityProfile q' d + (if a ≤ d ∧ d < c then 1 else 0) = toxicityProfile q₁ d :=
          fun d ↦ by
            have h1 : toxicityProfile q₁ d = toxicityProfile b d + if a ≤ d then 1 else 0 := by
              conv_lhs => rw [hq₁Eq]
              simp
            have h2 : toxicityProfile q' d = toxicityProfile b d + if c ≤ d then 1 else 0 := by
              simp [q']
            rw [h1, h2]; split_ifs <;> omega
        have hTlast' : toxicityProfile q' last = toxicityProfile q₂ last := by
          have h := hT' last
          have hnot : ¬ last < c := by simp only [Fin.lt_def, last]; have := c.2; omega
          simp only [hnot, and_false, ↓reduceIte, add_zero] at h; rw [h, hTlast]
        have hTge' : ∀ d : Fin D, toxicityProfile q₂ d ≤ toxicityProfile q' d := fun d ↦ by
          have h := hT' d; split_ifs at h with hmid
          · have := hbetween d hmid.1 hmid.2; omega
          · have := hTge d; omega
        have hSlt := hS ▸ sum_measure_lt (N' := netDoseIntensity q') (T' := toxicityProfile q')
          (fun d ↦ ⟨by rw [hN' d], by rw [hN' d]; exact hNle d⟩)
          (fun d ↦ ⟨hTge' d, by have := hT' d; omega⟩)
          (Or.inr ⟨a, by have h := hT' a; simp only [le_refl, hac, and_self, ↓reduceIte] at h
                         omega⟩)
        exact leR_trans (leR_of_step (hq₁Eq ▸ Or.inl (Or.inr (StepTherapeutic.exch b a c hac))))
          (ih _ hSlt rfl (by rw [hN', hN0]) (fun d ↦ by rw [hN']; exact hNle d) hTlast' hTge')
      · have hTeq : toxicityProfile q₁ = toxicityProfile q₂ := funext fun d ↦ by
          have := hTge d; have : ¬ toxicityProfile q₂ d < toxicityProfile q₁ d := fun h ↦ hT ⟨d, h⟩
          omega
        rw [show q₁ = q₂ from funext fun d ↦
          Tally.ext (eq_tox_of_toxicityProfile_eq hTeq d) (htotEq d)]
        exact leR_refl r q₂

/-- Explicit Grothendieck characterization of `⪯_r` for `D > 0` and `r > 0`:
`q ⪯_r q'` holds iff all basis coordinates `(η, γ)` of `[q' - q]` are nonnegative. -/
theorem leR_iff_coords_nonneg {D r : ℕ} [NeZero D] [NeZero r] (q q' : Fin D → Tally) :
    leR D r q q' ↔
      (∀ d : Fin D, 0 ≤ etaCoord r (diffClass q' q) d) ∧
        (∀ d : Fin D, 0 ≤ gammaCoord (diffClass q' q) d) := by
  constructor
  · intro h; rw [leR_def] at h
    induction h with
    | refl => simp
    | @tail x y _ hstep ih =>
      have hxy := coords_nonneg_of_stepR hstep; rw [← diffClass_trans q x y]
      exact ⟨fun d ↦ by rw [map_add, Pi.add_apply]; exact add_nonneg (ih.1 d) (hxy.1 d),
        fun d ↦ by rw [map_add, Pi.add_apply]; exact add_nonneg (ih.2 d) (hxy.2 d)⟩
  · rintro ⟨hη, hγ⟩
    let last : Fin D := ⟨D - 1, Nat.sub_lt (NeZero.pos D) Nat.one_pos⟩
    let k₀ : ℕ := (etaCoord r (diffClass q' q) 0).toNat
    let m : ℕ := (gammaCoord (diffClass q' q) last).toNat
    have hk₀ : (k₀ : ℤ) = etaCoord r (diffClass q' q) 0 := Int.toNat_of_nonneg (hη 0)
    have hm : (m : ℤ) = gammaCoord (diffClass q' q) last := Int.toNat_of_nonneg (hγ last)
    let q₁ : Fin D → Tally := q + singleTally 0 (k₀ • Tally.tol)
    let q₂ : Fin D → Tally := q' + singleTally last (m • Tally.balRat r)
    have hN1 : ∀ d, netDoseIntensity q₁ d = netDoseIntensity q d + if d = 0 then k₀ else 0 :=
      fun d ↦ by
        have : d ≤ 0 ↔ d = 0 := by simp only [Fin.le_def, Fin.ext_iff, Fin.val_zero]; omega
        simp [q₁, this]
    have hT1 : ∀ d, toxicityProfile q₁ d = toxicityProfile q d := fun d ↦ by simp [q₁]
    have hN2 : ∀ d, netDoseIntensity q₂ d = netDoseIntensity q' d + m * (1 + r) := fun d ↦ by
      have hle : d ≤ last := by simp only [Fin.le_def, last]; have := d.2; omega
      simp [q₂, hle]
    have hT2 : ∀ d, toxicityProfile q₂ d = toxicityProfile q' d + if d = last then m else 0 :=
      fun d ↦ by
        have : last ≤ d ↔ d = last := by simp only [Fin.le_def, Fin.ext_iff, last]; have := d.2
                                         omega
        simp [q₂, this]
    have hN0 : netDoseIntensity q₁ 0 = netDoseIntensity q₂ 0 := by
      have hη0 : etaCoord r (diffClass q' q) 0 = (netDoseIntensity q' 0 : ℤ) -
          (netDoseIntensity q 0 : ℤ) + (1 + (r : ℤ)) * gammaCoord (diffClass q' q) last :=
        etaCoord_diffClass r q' q 0
      zify; rw [hN1 0, hN2 0]; simp only [↓reduceIte]; push_cast
      rw [hk₀, hη0, ← hm]; linarith [mul_comm (m : ℤ) (1 + (r : ℤ))]
    have hNle : ∀ d, netDoseIntensity q₁ d ≤ netDoseIntensity q₂ d := fun d ↦ by
      by_cases h0 : d = 0
      · subst h0; exact le_of_eq hN0
      · have hηd : 0 ≤ (netDoseIntensity q' d : ℤ) - (netDoseIntensity q d : ℤ) +
            (1 + (r : ℤ)) * gammaCoord (diffClass q' q) last := by
          simpa only [etaCoord_diffClass] using hη d
        zify; rw [hN1 d, hN2 d]; simp only [h0, ↓reduceIte, add_zero]; push_cast
        rw [← hm] at hηd; linarith [mul_comm (m : ℤ) (1 + (r : ℤ))]
    have hTlast : toxicityProfile q₁ last = toxicityProfile q₂ last := by
      have hγl := gammaCoord_diffClass q' q last
      zify; rw [hT1 last, hT2 last]; simp only [↓reduceIte]; push_cast; rw [hm, hγl]; linarith
    have hTge : ∀ d, toxicityProfile q₂ d ≤ toxicityProfile q₁ d := fun d ↦ by
      by_cases hlast : d = last
      · subst hlast; exact le_of_eq hTlast.symm
      · have hγd := hγ d; rw [gammaCoord_diffClass] at hγd
        zify; rw [hT1 d, hT2 d]; simp only [hlast, ↓reduceIte, add_zero]; omega
    exact leR_trans (leR_add_singleTally_nsmul_tol r k₀ q)
      (leR_trans (leR_of_same_sums r _ rfl hN0 hNle hTlast hTge)
        (leR_add_singleTally_nsmul_balRat r m q'))

/-- Equivalent intensity/profile characterization of `⪯_r` (`D > 0, r > 0`) in `ℕ` arithmetic. -/
theorem leR_iff_intensity_profile {D r : ℕ} [NeZero D] [NeZero r] (q₁ q₂ : Fin D → Tally) :
    leR D r q₁ q₂ ↔
      (∀ d : Fin D, toxicityProfile q₂ d ≤ toxicityProfile q₁ d) ∧
      (∀ d : Fin D, netDoseIntensity q₁ d ≤ netDoseIntensity q₂ d +
        (1 + r) * (toxicityProfile q₁ ⟨D - 1, Nat.sub_lt (NeZero.pos D) Nat.one_pos⟩ -
          toxicityProfile q₂ ⟨D - 1, Nat.sub_lt (NeZero.pos D) Nat.one_pos⟩)) := by
  rw [leR_iff_coords_nonneg]
  refine ⟨fun ⟨hη, hγ⟩ ↦ ⟨fun d ↦ by have := hγ d; rw [gammaCoord_diffClass] at this; omega,
    fun d ↦ by
      have h1 := hη d; have h2 := hγ ⟨D - 1, Nat.sub_lt (NeZero.pos D) Nat.one_pos⟩
      rw [etaCoord_diffClass, gammaCoord_diffClass] at h1; rw [gammaCoord_diffClass] at h2
      have hle : toxicityProfile q₂ ⟨D - 1, Nat.sub_lt (NeZero.pos D) Nat.one_pos⟩ ≤
          toxicityProfile q₁ ⟨D - 1, Nat.sub_lt (NeZero.pos D) Nat.one_pos⟩ := by omega
      zify [hle]; linarith⟩,
    fun ⟨hT, hN⟩ ↦ ⟨fun d ↦ by
      rw [etaCoord_diffClass, gammaCoord_diffClass]
      have h1 := hN d; have h2 := hT ⟨D - 1, Nat.sub_lt (NeZero.pos D) Nat.one_pos⟩
      zify [h2] at h1; linarith,
    fun d ↦ by rw [gammaCoord_diffClass]; have := hT d; omega⟩⟩

end Characterization

/-! ### 6. Corollaries, Homogeneous Facts, and Proviso Witnesses -/

section Corollaries

variable {D r : ℕ}

/-- Right additive cancellation for `⪯_r` (`D > 0, r > 0`). -/
theorem leR_cancel_right [NeZero D] [NeZero r] {q q' b : Fin D → Tally}
    (h : leR D r (q + b) (q' + b)) : leR D r q q' := by
  rw [leR_iff_coords_nonneg] at h ⊢; simpa only [diffClass_add_cancel_right] using h

/-- Left additive cancellation for `⪯_r` (`D > 0, r > 0`). -/
theorem leR_cancel_left [NeZero D] [NeZero r] {b q q' : Fin D → Tally}
    (h : leR D r (b + q) (b + q')) : leR D r q q' := by
  rw [leR_iff_coords_nonneg] at h ⊢; simpa only [diffClass_add_cancel_left] using h

namespace TallySpace

/-- Order embedding `TallySpace D r ↪o (Fin D → ℤ) × (Fin D → ℤ)` via `(η, γ)` coordinates. -/
def coordEmbedding (D r : ℕ) [NeZero D] [NeZero r] :
    TallySpace D r ↪o (Fin D → ℤ) × (Fin D → ℤ) where
  toFun q := coordEquiv D r (toDiff D q.toFun)
  inj' _ _ h := TallySpace.ext (toDiff_injective D ((coordEquiv D r).injective h))
  map_rel_iff' {q₁ q₂} := by
    change (etaCoord r (toDiff D q₁.toFun), gammaCoord (toDiff D q₁.toFun)) ≤
      (etaCoord r (toDiff D q₂.toFun), gammaCoord (toDiff D q₂.toFun)) ↔ q₁ ≤ q₂
    rw [Prod.mk_le_mk, TallySpace.le_iff_leR, leR_iff_coords_nonneg, diffClass_eq_sub]
    simp only [Pi.le_def, map_sub, Pi.sub_apply, sub_nonneg]

@[simp, grind =] theorem coordEmbedding_apply [NeZero D] [NeZero r] (q : TallySpace D r) :
    coordEmbedding D r q = (etaCoord r (toDiff D q.toFun), gammaCoord (toDiff D q.toFun)) := rfl

/-- Partial order structure on `TallySpace D r` (`D > 0, r > 0`), definitionally extending
`TallySpace.instPreorder D r`. -/
instance instPartialOrder (D r : ℕ) [NeZero D] [NeZero r] : PartialOrder (TallySpace D r) :=
  { TallySpace.instPreorder D r with
    le_antisymm := fun _ _ h₁₂ h₂₁ ↦ (coordEmbedding D r).injective
      (le_antisymm ((coordEmbedding D r).monotone h₁₂) ((coordEmbedding D r).monotone h₂₁)) }

/-- `TallySpace.instPartialOrder` extends `TallySpace.instPreorder` definitionally. -/
theorem instPartialOrder_toPreorder (D r : ℕ) [NeZero D] [NeZero r] :
    (instPartialOrder D r).toPreorder = instPreorder D r := rfl

/-- Decidability of `≤` on `TallySpace D r` (`D > 0, r > 0`) via intensity and profile bounds. -/
instance instDecidableLE (D r : ℕ) [NeZero D] [NeZero r] :
    DecidableRel ((· ≤ ·) : TallySpace D r → TallySpace D r → Prop) := fun q₁ q₂ ↦
  decidable_of_iff
    ((∀ d : Fin D, toxicityProfile q₂.toFun d ≤ toxicityProfile q₁.toFun d) ∧
      (∀ d : Fin D, netDoseIntensity q₁.toFun d ≤ netDoseIntensity q₂.toFun d +
        (1 + r) * (toxicityProfile q₁.toFun ⟨D - 1, Nat.sub_lt (NeZero.pos D) Nat.one_pos⟩ -
          toxicityProfile q₂.toFun ⟨D - 1, Nat.sub_lt (NeZero.pos D) Nat.one_pos⟩)))
    (leR_iff_intensity_profile q₁.toFun q₂.toFun).symm

/-- Strict evident-safety comparison `q₁ < q₂ ↔ q₁ ≤ q₂ ∧ q₁ ≠ q₂` in `TallySpace D r`. -/
theorem lt_iff_le_and_ne [NeZero D] [NeZero r] {q₁ q₂ : TallySpace D r} :
    q₁ < q₂ ↔ q₁ ≤ q₂ ∧ q₁ ≠ q₂ := _root_.lt_iff_le_and_ne

/-- If the coordinatewise infimum represents a valid tally `m`, then `m` is the meet of
`{q₁, q₂}` in `TallySpace D r`. -/
theorem isGLB_of_coord_inf [NeZero D] [NeZero r] {q₁ q₂ m : TallySpace D r}
    (hm : coordEmbedding D r m = coordEmbedding D r q₁ ⊓ coordEmbedding D r q₂) :
    IsGLB ({q₁, q₂} : Set (TallySpace D r)) m := by
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · rcases hx with rfl | rfl
    · exact (coordEmbedding D r).le_iff_le.mp (hm ▸ inf_le_left)
    · exact (coordEmbedding D r).le_iff_le.mp (hm ▸ inf_le_right)
  · exact (coordEmbedding D r).le_iff_le.mp (hm ▸ le_inf
      ((coordEmbedding D r).monotone (hy (by simp)))
      ((coordEmbedding D r).monotone (hy (by simp))))

/-- If the coordinatewise supremum represents a valid tally `j`, then `j` is the join of
`{q₁, q₂}` in `TallySpace D r`. -/
theorem isLUB_of_coord_sup [NeZero D] [NeZero r] {q₁ q₂ j : TallySpace D r}
    (hj : coordEmbedding D r j = coordEmbedding D r q₁ ⊔ coordEmbedding D r q₂) :
    IsLUB ({q₁, q₂} : Set (TallySpace D r)) j := by
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · rcases hx with rfl | rfl
    · exact (coordEmbedding D r).le_iff_le.mp (hj ▸ le_sup_left)
    · exact (coordEmbedding D r).le_iff_le.mp (hj ▸ le_sup_right)
  · exact (coordEmbedding D r).le_iff_le.mp (hj ▸ sup_le
      ((coordEmbedding D r).monotone (hy (by simp)))
      ((coordEmbedding D r).monotone (hy (by simp))))

/-- Dose-homogeneous toleration gain: `0 ⪯_r ⟨0/1⟩_d` for every dose `d`. -/
theorem zero_le_singleTally_tol [NeZero D] (d : Fin D) :
    (0 : TallySpace D r) ≤ ⟨singleTally d Tally.tol⟩ := by
  rw [TallySpace.le_iff_leR]
  simpa using leZero_le_leR r (leZero_le_add_singleTally_tol (0 : Fin D → Tally) d)

/-- Dose-homogeneous `1/2`-balance bound: `⟨1/2⟩_d ⪯_r 0` for every dose `d`. -/
theorem singleTally_balOne_le_zero [NeZero D] (d : Fin D) :
    (⟨singleTally d (Tally.balRat 1)⟩ : TallySpace D r) ≤ 0 := by
  rw [TallySpace.le_iff_leR]
  have haux : ∀ gap k : ℕ, D - 1 - k = gap → ∀ hk : k < D,
      leR D r (singleTally ⟨k, hk⟩ (Tally.balRat 1)) 0 := by
    intro gap; induction gap with
    | zero =>
      intro k hgap hk
      have hlast : (⟨k, hk⟩ : Fin D) = ⟨D - 1, Nat.sub_lt (NeZero.pos D) Nat.one_pos⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hlast]
      have hstep : StepR D r
          (0 + singleTally ⟨D - 1, Nat.sub_lt (NeZero.pos D) Nat.one_pos⟩ (Tally.balRat 1)) 0 :=
        Or.inl (Or.inr (StepTherapeutic.bal 0))
      simpa using leR_of_step hstep
    | succ gap ih =>
      intro k hgap hk; have hsucc : k + 1 < D := by omega
      let cur : Fin D := ⟨k, hk⟩; let nxt : Fin D := ⟨k + 1, hsucc⟩
      have hcur : cur < nxt := by simp [Fin.lt_def, cur, nxt]
      have hs1 : leR D r (singleTally cur (Tally.balRat 1))
          (pairTally cur nxt Tally.toxOne Tally.tol) := by
        rw [← Tally.toxOne_add_tol, singleTally_add, pairTally_def]
        exact leR_of_step (Or.inl (Or.inl (StepZero.titro_succ _ cur hsucc)))
      have hs2 : leR D r (pairTally cur nxt Tally.toxOne Tally.tol)
          (pairTally cur nxt Tally.tol Tally.toxOne) := by
        simpa using leR_of_step (Or.inl (Or.inr (StepTherapeutic.exch 0 cur nxt hcur)))
      have hs3 : leR D r (pairTally cur nxt Tally.tol Tally.toxOne)
          (singleTally nxt (Tally.balRat 1)) := by
        rw [pairTally_def, add_comm, ← Tally.toxOne_add_tol, singleTally_add]
        exact leR_of_step (Or.inl (Or.inl (StepZero.titro_succ _ cur hsucc)))
      exact leR_trans hs1 (leR_trans hs2 (leR_trans hs3 (ih (k + 1) (by omega) hsucc)))
  exact haux (D - 1 - d.1) d.1 rfl d.2

/-- Dose-homogeneous toxicity bound: `⟨1/1⟩_d ⪯_r 0` for every dose `d`. -/
theorem singleTally_toxOne_le_zero [NeZero D] (d : Fin D) :
    (⟨singleTally d Tally.toxOne⟩ : TallySpace D r) ≤ 0 := by
  have h1 : (⟨singleTally d Tally.toxOne⟩ : TallySpace D r) ≤
      ⟨singleTally d Tally.toxOne⟩ + ⟨singleTally d Tally.tol⟩ := by
    simpa using add_le_add_right (zero_le_singleTally_tol (D := D) (r := r) d)
      (⟨singleTally d Tally.toxOne⟩ : TallySpace D r)
  have heq : (⟨singleTally d Tally.toxOne⟩ : TallySpace D r) + ⟨singleTally d Tally.tol⟩ =
      ⟨singleTally d (Tally.balRat 1)⟩ :=
    TallySpace.ext (by change singleTally d Tally.toxOne + singleTally d Tally.tol = _
                       rw [← singleTally_add, Tally.toxOne_add_tol])
  exact h1.trans (heq ▸ singleTally_balOne_le_zero d)

/-- `TallySpace D r` has no greatest element (`D > 0, r > 0`). -/
theorem no_greatest_element [NeZero D] [NeZero r] (q : TallySpace D r) :
    ∃ q' : TallySpace D r, ¬ q' ≤ q := by
  refine ⟨q + ⟨singleTally 0 Tally.tol⟩, fun hle ↦ ?_⟩
  have hge : q ≤ q + ⟨singleTally 0 Tally.tol⟩ := by
    simpa using add_le_add_right (zero_le_singleTally_tol (D := D) (r := r) 0) q
  have h0 := congrArg (fun x : TallySpace D r ↦ (x.toFun 0).total) (le_antisymm hle hge)
  simp at h0

/-- `NoTopOrder` instance for `TallySpace D r` (`D > 0, r > 0`). -/
instance instNoTopOrder (D r : ℕ) [NeZero D] [NeZero r] : NoTopOrder (TallySpace D r) where
  exists_not_le := no_greatest_element

end TallySpace

end Corollaries

/-! ### 7. Meet and Join Proviso Witnesses in `Q₁` (`D = 2, r = 1`) -/

section ProvisoWitnesses

private theorem sum_fin_two (g : Fin 2 → ℤ) : (∑ i : Fin 2, g i) = g 0 + g 1 := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by ext i; fin_cases i <;> simp
  rw [huniv, Finset.sum_pair (by decide)]

private theorem gammaCoord_two_zero (f : Fin 2 → Tally) :
    gammaCoord (toDiff 2 f) 0 = -((f 0).tox : ℤ) := by
  rw [gammaCoord_apply, filter_le_zero, Finset.sum_singleton, deltaTox_toDiff]

private theorem gammaCoord_two_one (f : Fin 2 → Tally) :
    gammaCoord (toDiff 2 f) 1 = -(((f 0).tox : ℤ) + ((f 1).tox : ℤ)) := by
  have hall : Finset.univ.filter (fun j : Fin 2 ↦ j ≤ (1 : Fin 2)) = Finset.univ := by
    ext j; fin_cases j <;> simp
  rw [gammaCoord_apply, hall, sum_fin_two, deltaTox_toDiff, deltaTox_toDiff]

private theorem etaCoord_two_zero (f : Fin 2 → Tally) :
    etaCoord 1 (toDiff 2 f) 0 =
      (((f 0).total : ℤ) + ((f 1).total : ℤ)) - 2 * (((f 0).tox : ℤ) + ((f 1).tox : ℤ)) := by
  rw [etaCoord_apply, filter_zero_le, sum_fin_two, deltaTotal_toDiff, deltaTotal_toDiff]
  change _ + (1 + (1 : ℤ)) * gammaCoord (toDiff 2 f) 1 = _
  rw [gammaCoord_two_one]; linarith

private theorem etaCoord_two_one (f : Fin 2 → Tally) :
    etaCoord 1 (toDiff 2 f) 1 =
      ((f 1).total : ℤ) - 2 * (((f 0).tox : ℤ) + ((f 1).tox : ℤ)) := by
  rw [etaCoord_apply]
  have h1 : Finset.univ.filter (fun j : Fin 2 ↦ (1 : Fin 2) ≤ j) = {1} := filter_last_le
  rw [h1, Finset.sum_singleton, deltaTotal_toDiff]
  change _ + (1 + (1 : ℤ)) * gammaCoord (toDiff 2 f) 1 = _
  rw [gammaCoord_two_one]; linarith

/-- Meet proviso counterexample in `Q₁` (`D = 2, r = 1`): the coordinatewise infimum of
`(1/1, 0/1)` and `(0/0, 1/1)` yields the invalid formal difference `(1/0, 0/1)` (with
`Δt₀ = 1 > 0 = Δn₀`), outside the range of `toDiff 2`. -/
theorem meet_proviso_invalid_Q1 :
    let a : TallySpace 2 1 := ⟨fun i ↦ if i = 0 then Tally.toxOne else Tally.tol⟩
    let b : TallySpace 2 1 := ⟨fun i ↦ if i = 0 then 0 else Tally.toxOne⟩
    let c := TallySpace.coordEmbedding 2 1 a ⊓ TallySpace.coordEmbedding 2 1 b
    ofCoords 2 1 c.1 c.2 ∉ Set.range (toDiff 2) ∧
      ¬ ∃ m : TallySpace 2 1, TallySpace.coordEmbedding 2 1 m = c := by
  intro a b c
  have hnot : ofCoords 2 1 c.1 c.2 ∉ Set.range (toDiff 2) := by
    rw [mem_range_toDiff_iff]; intro h; have h0 := (h 0).2
    have htox : deltaTox (ofCoords 2 1 c.1 c.2) 0 = 1 := by
      rw [deltaTox_ofCoords]
      simp [c, a, b, TallySpace.coordEmbedding_apply, gammaCoord_two_zero]
    have htot : deltaTotal (ofCoords 2 1 c.1 c.2) 0 = 0 := by
      rw [deltaTotal_ofCoords]
      simp [c, a, b, TallySpace.coordEmbedding_apply, etaCoord_two_zero, etaCoord_two_one]
    omega
  refine ⟨hnot, fun ⟨m, hm⟩ ↦ hnot ⟨m.toFun, (coordEquiv 2 1).injective ?_⟩⟩
  simpa [coordEquiv_apply, TallySpace.coordEmbedding_apply] using hm

/-- Valid meet witness in `Q₁` (`D = 2, r = 1`): `(1/2, 0/1)` and `(0/1, 1/1)` have meet
`(1/1, 0/1)` via the coordinatewise infimum. -/
theorem meet_valid_Q1 :
    let a : TallySpace 2 1 := ⟨fun i ↦ if i = 0 then Tally.balRat 1 else Tally.tol⟩
    let b : TallySpace 2 1 := ⟨fun i ↦ if i = 0 then Tally.tol else Tally.toxOne⟩
    let m : TallySpace 2 1 := ⟨fun i ↦ if i = 0 then Tally.toxOne else Tally.tol⟩
    IsGLB ({a, b} : Set (TallySpace 2 1)) m := by
  apply TallySpace.isGLB_of_coord_inf
  ext d <;> fin_cases d <;>
    simp [TallySpace.coordEmbedding_apply, etaCoord_two_zero, etaCoord_two_one,
      gammaCoord_two_zero, gammaCoord_two_one]

/-- Join proviso counterexample in `Q₁` (`D = 2, r = 1`): the coordinatewise supremum of
`(1/1, 0/0)` and `(0/0, 2/2)` yields the invalid formal difference `(0/1, 1/0)` (with
`Δt₁ = 1 > 0 = Δn₁`), outside the range of `toDiff 2`. -/
theorem join_proviso_invalid_Q1 :
    let a : TallySpace 2 1 := ⟨fun i ↦ if i = 0 then Tally.toxOne else 0⟩
    let b : TallySpace 2 1 := ⟨fun i ↦ if i = 0 then 0 else Tally.mk 2 2 le_rfl⟩
    let c := TallySpace.coordEmbedding 2 1 a ⊔ TallySpace.coordEmbedding 2 1 b
    ofCoords 2 1 c.1 c.2 ∉ Set.range (toDiff 2) ∧
      ¬ ∃ j : TallySpace 2 1, TallySpace.coordEmbedding 2 1 j = c := by
  intro a b c
  have hnot : ofCoords 2 1 c.1 c.2 ∉ Set.range (toDiff 2) := by
    rw [mem_range_toDiff_iff]; intro h; have h1 := (h 1).2
    have htox : deltaTox (ofCoords 2 1 c.1 c.2) 1 = 1 := by
      rw [deltaTox_ofCoords]
      simp [c, a, b, TallySpace.coordEmbedding_apply, gammaCoord_two_zero, gammaCoord_two_one]
    have htot : deltaTotal (ofCoords 2 1 c.1 c.2) 1 = 0 := by
      rw [deltaTotal_ofCoords]
      simp [c, a, b, TallySpace.coordEmbedding_apply, etaCoord_two_one, gammaCoord_two_one]
    omega
  refine ⟨hnot, fun ⟨j, hj⟩ ↦ hnot ⟨j.toFun, (coordEquiv 2 1).injective ?_⟩⟩
  simpa [coordEquiv_apply, TallySpace.coordEmbedding_apply] using hj

/-- Valid join witness in `Q₁` (`D = 2, r = 1`): `(1/1, 0/1)` and `(0/0, 2/3)` have join
`(0/1, 1/1)` via the coordinatewise supremum. -/
theorem join_valid_Q1 :
    let a : TallySpace 2 1 := ⟨fun i ↦ if i = 0 then Tally.toxOne else Tally.tol⟩
    let b : TallySpace 2 1 := ⟨fun i ↦ if i = 0 then 0 else Tally.mk 2 3 (by decide)⟩
    let j : TallySpace 2 1 := ⟨fun i ↦ if i = 0 then Tally.tol else Tally.toxOne⟩
    IsLUB ({a, b} : Set (TallySpace 2 1)) j := by
  apply TallySpace.isLUB_of_coord_sup
  ext d <;> fin_cases d <;>
    simp [TallySpace.coordEmbedding_apply, etaCoord_two_zero, etaCoord_two_one,
      gammaCoord_two_zero, gammaCoord_two_one]

end ProvisoWitnesses

end Papers.arxiv_2507_01370
