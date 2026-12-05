module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Adaricheva, A. Mata, S. Silberger, A.
   Zamojska-Dzienio, "Conjecture on Maximal Sublattices of Finite Semidistributive Lattices and
   Beyond", arXiv:2507.22682 (v3), https://arxiv.org/abs/2507.22682, DOI:
   https://doi.org/10.46298/dmtcs.16374. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_22682.Defs
public import PaperLib.Order.FreeLattice.Bounded

import Mathlib.Tactic.FinCases

/-!
# Jónsson–Nation Semidistributive Non-Bounded Lattice (Figure 5)

Formalization of Figure 5 (`[FJN95, Figure 5.5]`) from `arXiv:2507.22682v3`:

1. Concrete 14-element lattice `Fig5` with explicit join/meet tables and downset bitmasks.
2. Verification that `Fig5` is semidistributive (`Lattice.IsSemidistributive Fig5`), with all 7
   join-irreducibles (`1`–`7`), all 7 meet-irreducibles (`κ(1)`–`κ(7)`), and the exact `κ`
   bijection matching Figure 5.
3. Disproof of boundedness (`¬ Lattice.IsLowerBoundedLattice Fig5`, hence
   `¬ Lattice.IsBoundedLattice Fig5`) via the join-dependency cycle `6 D 4 D 7 D 6`.
4. Verification of both maximal sublattice complements in the caption: `[6, κ(2)] = {6, 7, κ(2)}`
   (containing two join-irreducibles) and `[2, κ(4)] = {2, κ(3), κ(4)}` (containing two
   meet-irreducibles).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2507_22682

/-! ### 1. Carrier, Poset, Lattice, and BoundedOrder Structure of Figure 5 -/

section LatticeStructure

/-- Carrier of the 14-element Jónsson–Nation lattice of Figure 5 (`Fin 14`). -/
structure Fig5 : Type where
  /-- Underlying index in `Fin 14`. -/
  val : Fin 14
  deriving DecidableEq, Repr

instance instFintypeFig5 : Fintype Fig5 :=
  Fintype.ofEquiv (Fin 14) ⟨Fig5.mk, Fig5.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Bottom element `0` of `Fig5`. -/
def fig5Bot : Fig5 := ⟨0⟩
/-- Join-irreducible `1` of `Fig5`. -/
def fig5J1 : Fig5 := ⟨1⟩
/-- Join-irreducible `2` of `Fig5`. -/
def fig5J2 : Fig5 := ⟨2⟩
/-- Join-irreducible `3` of `Fig5`. -/
def fig5J3 : Fig5 := ⟨3⟩
/-- Meet-irreducible `κ(3)` of `Fig5`. -/
def fig5K3 : Fig5 := ⟨4⟩
/-- Element `4 = κ(1)` of `Fig5` (both join- and meet-irreducible). -/
def fig5J4 : Fig5 := ⟨5⟩
/-- Element `5 = κ(6)` of `Fig5` (both join- and meet-irreducible). -/
def fig5J5 : Fig5 := ⟨6⟩
/-- Join-irreducible `6` of `Fig5`. -/
def fig5J6 : Fig5 := ⟨7⟩
/-- Join-irreducible `7` of `Fig5`. -/
def fig5J7 : Fig5 := ⟨8⟩
/-- Meet-irreducible `κ(4)` of `Fig5`. -/
def fig5K4 : Fig5 := ⟨9⟩
/-- Meet-irreducible `κ(2)` of `Fig5`. -/
def fig5K2 : Fig5 := ⟨10⟩
/-- Meet-irreducible `κ(7)` of `Fig5`. -/
def fig5K7 : Fig5 := ⟨11⟩
/-- Meet-irreducible `κ(5)` of `Fig5`. -/
def fig5K5 : Fig5 := ⟨12⟩
/-- Top element `1` of `Fig5`. -/
def fig5Top : Fig5 := ⟨13⟩

private def fig5DownMaskNat (i : ℕ) : ℕ :=
  match i with
  | 0 => 1 | 1 => 3 | 2 => 5 | 3 => 11 | 4 => 23 | 5 => 37 | 6 => 75
  | 7 => 139 | 8 => 395 | 9 => 671 | 10 => 1483 | 11 => 2751 | 12 => 7103 | _ => 16383

/-- 14-bit downset bitmask `fig5DownMask x` encoding `{k < 14 | k ≤ x}` for `Fig5`. -/
def fig5DownMask (x : Fig5) : ℕ := fig5DownMaskNat x.val.1

private def fig5SupRow (i : ℕ) : ℕ :=
  match i with
  | 0 => 62129658859368976 | 1 => 62129658865660945 | 2 => 62132975228457538
  | 3 => 62129658865989939 | 4 => 62132975234749508 | 5 => 62133113204749749
  | 6 => 62446602490309990 | 7 => 62129658933115255 | 8 => 62147457547275400
  | 9 => 62132975235078553 | 10 => 62446602557435306 | 11 => 62133113211042747
  | 12 => 62150774386117836 | _ => 62449914832870877

private def fig5InfRow (i : ℕ) : ℕ :=
  match i with
  | 0 => 0 | 1 => 4803839601479696 | 2 => 9605471021433344 | 3 => 14411518804307984
  | 4 => 19212046132580880 | 5 => 24013471394955776 | 6 => 27925616271634448
  | 7 => 33626877142839312 | 8 => 38413055553515536 | 9 => 43232348164338192
  | 10 => 47422453881843728 | 11 => 52837681747735056 | 12 => 57623860158411280
  | _ => 62129658859368976

private def fig5SupNat (a b : ℕ) : ℕ := ((fig5SupRow a >>> (4 * b)) &&& 15) % 14
private def fig5InfNat (a b : ℕ) : ℕ := ((fig5InfRow a >>> (4 * b)) &&& 15) % 14

/-- Fast `O(1)` join on `Fig5` via bit-packed table. -/
def fig5Sup (x y : Fig5) : Fig5 := ⟨⟨fig5SupNat x.val.1 y.val.1, Nat.mod_lt _ (by decide)⟩⟩

/-- Fast `O(1)` meet on `Fig5` via bit-packed table. -/
def fig5Inf (x y : Fig5) : Fig5 := ⟨⟨fig5InfNat x.val.1 y.val.1, Nat.mod_lt _ (by decide)⟩⟩

instance instLEFig5 : LE Fig5 := ⟨fun x y ↦ fig5DownMask x &&& fig5DownMask y = fig5DownMask x⟩

instance instDecidableLEFig5 (x y : Fig5) : Decidable (x ≤ y) :=
  inferInstanceAs (Decidable (fig5DownMask x &&& fig5DownMask y = fig5DownMask x))

private lemma f5_mask_inj :
    ∀ a b : Fin 14, fig5DownMaskNat a.1 = fig5DownMaskNat b.1 → a = b := by decide

private lemma f5_sup_axioms :
    (∀ a b : Fin 14,
      fig5DownMaskNat a.1 &&& fig5DownMaskNat (fig5SupNat a.1 b.1) = fig5DownMaskNat a.1) ∧
    (∀ a b : Fin 14,
      fig5DownMaskNat b.1 &&& fig5DownMaskNat (fig5SupNat a.1 b.1) = fig5DownMaskNat b.1) ∧
    (∀ a b c : Fin 14,
      fig5DownMaskNat a.1 &&& fig5DownMaskNat c.1 = fig5DownMaskNat a.1 →
      fig5DownMaskNat b.1 &&& fig5DownMaskNat c.1 = fig5DownMaskNat b.1 →
      fig5DownMaskNat (fig5SupNat a.1 b.1) &&& fig5DownMaskNat c.1 =
        fig5DownMaskNat (fig5SupNat a.1 b.1)) := by decide

private lemma f5_inf_axioms :
    (∀ a b : Fin 14,
      fig5DownMaskNat (fig5InfNat a.1 b.1) &&& fig5DownMaskNat a.1 =
        fig5DownMaskNat (fig5InfNat a.1 b.1)) ∧
    (∀ a b : Fin 14,
      fig5DownMaskNat (fig5InfNat a.1 b.1) &&& fig5DownMaskNat b.1 =
        fig5DownMaskNat (fig5InfNat a.1 b.1)) ∧
    (∀ a b c : Fin 14,
      fig5DownMaskNat a.1 &&& fig5DownMaskNat b.1 = fig5DownMaskNat a.1 →
      fig5DownMaskNat a.1 &&& fig5DownMaskNat c.1 = fig5DownMaskNat a.1 →
      fig5DownMaskNat a.1 &&& fig5DownMaskNat (fig5InfNat b.1 c.1) =
        fig5DownMaskNat a.1) := by decide

private lemma f5_bounds :
    (∀ a : Fin 14, fig5DownMaskNat a.1 &&& fig5DownMaskNat 13 = fig5DownMaskNat a.1) ∧
    (∀ a : Fin 14, fig5DownMaskNat 0 &&& fig5DownMaskNat a.1 = fig5DownMaskNat 0) := by decide

instance instPartialOrderFig5 : PartialOrder Fig5 where
  le := (· ≤ ·)
  le_refl x := Nat.and_self (fig5DownMask x)
  le_trans _ _ _ h1 h2 := by
    change fig5DownMask _ &&& fig5DownMask _ = fig5DownMask _ at h1 h2 ⊢
    rw [← h1, Nat.and_assoc, h2]
  le_antisymm x y h1 h2 := by
    change fig5DownMaskNat x.val.1 &&& fig5DownMaskNat y.val.1 = fig5DownMaskNat x.val.1 at h1
    change fig5DownMaskNat y.val.1 &&& fig5DownMaskNat x.val.1 = fig5DownMaskNat y.val.1 at h2
    exact congrArg Fig5.mk (f5_mask_inj x.val y.val (by rw [← h1, Nat.and_comm, h2]))

instance instDecidableLTFig5 (x y : Fig5) : Decidable (x < y) :=
  decidable_of_iff (x ≤ y ∧ ¬ y ≤ x) lt_iff_le_not_ge.symm

instance instLatticeFig5 : Lattice Fig5 where
  sup := fig5Sup
  le_sup_left a b := by exact f5_sup_axioms.1 a.1 b.1
  le_sup_right a b := by exact f5_sup_axioms.2.1 a.1 b.1
  sup_le a b c h1 h2 := by exact f5_sup_axioms.2.2 a.1 b.1 c.1 h1 h2
  inf := fig5Inf
  inf_le_left a b := by exact f5_inf_axioms.1 a.1 b.1
  inf_le_right a b := by exact f5_inf_axioms.2.1 a.1 b.1
  le_inf a b c h1 h2 := by exact f5_inf_axioms.2.2 a.1 b.1 c.1 h1 h2

instance instBoundedOrderFig5 : BoundedOrder Fig5 where
  top := fig5Top
  le_top a := by exact f5_bounds.1 a.1
  bot := fig5Bot
  bot_le a := by exact f5_bounds.2 a.1

private lemma fig5_eq_iff (a b : Fig5) : a = b ↔ a.val.1 = b.val.1 :=
  ⟨fun h ↦ h ▸ rfl, fun h ↦ by cases a; exact congrArg Fig5.mk (Fin.ext h)⟩

private lemma f5_sup_val (a b : Fig5) : (a ⊔ b).val.1 = fig5SupNat a.val.1 b.val.1 := rfl
private lemma f5_inf_val (a b : Fig5) : (a ⊓ b).val.1 = fig5InfNat a.val.1 b.val.1 := rfl

end LatticeStructure

/-! ### 2. Semidistributivity, `κ` Bijection, and Non-Boundedness -/

section SemidistributiveAndNonBounded

private lemma f5_sd_join : ∀ x y z : Fin 14,
    fig5SupNat x.1 y.1 = fig5SupNat x.1 z.1 →
    fig5SupNat x.1 (fig5InfNat y.1 z.1) = fig5SupNat x.1 y.1 := by decide

private lemma f5_sd_meet : ∀ x y z : Fin 14,
    fig5InfNat x.1 y.1 = fig5InfNat x.1 z.1 →
    fig5InfNat x.1 (fig5SupNat y.1 z.1) = fig5InfNat x.1 y.1 := by decide

/-- `Fig5` is join-semidistributive (`SD_∨`). -/
instance instIsJoinSemidistributiveFig5 : Lattice.IsJoinSemidistributive Fig5 where
  sup_inf_eq_of_sup_eq x y z h := by
    rw [fig5_eq_iff, f5_sup_val, f5_sup_val] at h
    rw [fig5_eq_iff, f5_sup_val, f5_inf_val, f5_sup_val]
    exact f5_sd_join x.1 y.1 z.1 h

/-- `Fig5` is meet-semidistributive (`SD_∧`). -/
instance instIsMeetSemidistributiveFig5 : Lattice.IsMeetSemidistributive Fig5 where
  inf_sup_eq_of_inf_eq x y z h := by
    rw [fig5_eq_iff, f5_inf_val, f5_inf_val] at h
    rw [fig5_eq_iff, f5_inf_val, f5_sup_val, f5_inf_val]
    exact f5_sd_meet x.1 y.1 z.1 h

/-- `Fig5` is semidistributive (`SD`). -/
instance instIsSemidistributiveFig5 : Lattice.IsSemidistributive Fig5 where

private lemma f5_supIrred_nat : ∀ x : Fin 14,
    (x.1 ≠ 0 ∧ ∀ a b : Fin 14, fig5SupNat a.1 b.1 = x.1 → a = x ∨ b = x) ↔
      (x.1 = 1 ∨ x.1 = 2 ∨ x.1 = 3 ∨ x.1 = 5 ∨ x.1 = 6 ∨ x.1 = 7 ∨ x.1 = 8) := by decide

private lemma f5_infIrred_nat : ∀ x : Fin 14,
    (x.1 ≠ 13 ∧ ∀ a b : Fin 14, fig5InfNat a.1 b.1 = x.1 → a = x ∨ b = x) ↔
      (x.1 = 4 ∨ x.1 = 5 ∨ x.1 = 6 ∨ x.1 = 9 ∨ x.1 = 10 ∨ x.1 = 11 ∨ x.1 = 12) := by decide

/-- Exact characterization of join-irreducible elements `Ji(Fig5) = {1, 2, 3, 4, 5, 6, 7}`. -/
theorem supIrred_fig5_iff (x : Fig5) :
    SupIrred x ↔ x = fig5J1 ∨ x = fig5J2 ∨ x = fig5J3 ∨ x = fig5J4 ∨ x = fig5J5 ∨
      x = fig5J6 ∨ x = fig5J7 := by
  have hx : SupIrred x ↔ x.val.1 ≠ 0 ∧
      ∀ a b : Fin 14, fig5SupNat a.1 b.1 = x.val.1 → a = x.val ∨ b = x.val := by
    simp only [SupIrred, isMin_iff_eq_bot, ne_eq, fig5_eq_iff]
    refine and_congr (by rfl) ⟨fun h a b hab ↦ ?_, fun h a b hab ↦ ?_⟩
    · have h' := h ((f5_sup_val ⟨a⟩ ⟨b⟩).trans hab)
      simpa only [fig5_eq_iff, Fin.ext_iff] using h'
    · have h' := h a.val b.val ((f5_sup_val a b).symm.trans hab)
      simpa only [fig5_eq_iff, Fin.ext_iff] using h'
  rw [hx, f5_supIrred_nat x.val]
  simp only [fig5_eq_iff, fig5J1, fig5J2, fig5J3, fig5J4, fig5J5, fig5J6, fig5J7]; rfl

/-- Exact characterization of meet-irreducible elements
`Mi(Fig5) = {κ(3), 4=κ(1), 5=κ(6), κ(4), κ(2), κ(7), κ(5)}`. -/
theorem infIrred_fig5_iff (x : Fig5) :
    InfIrred x ↔ x = fig5K3 ∨ x = fig5J4 ∨ x = fig5J5 ∨ x = fig5K4 ∨ x = fig5K2 ∨
      x = fig5K7 ∨ x = fig5K5 := by
  have hx : InfIrred x ↔ x.val.1 ≠ 13 ∧
      ∀ a b : Fin 14, fig5InfNat a.1 b.1 = x.val.1 → a = x.val ∨ b = x.val := by
    simp only [InfIrred, isMax_iff_eq_top, ne_eq, fig5_eq_iff]
    refine and_congr (by rfl) ⟨fun h a b hab ↦ ?_, fun h a b hab ↦ ?_⟩
    · have h' := h ((f5_inf_val ⟨a⟩ ⟨b⟩).trans hab)
      simpa only [fig5_eq_iff, Fin.ext_iff] using h'
    · have h' := h a.val b.val ((f5_inf_val a b).symm.trans hab)
      simpa only [fig5_eq_iff, Fin.ext_iff] using h'
  rw [hx, f5_infIrred_nat x.val]
  simp only [fig5_eq_iff, fig5K3, fig5J4, fig5J5, fig5K4, fig5K2, fig5K7, fig5K5]; rfl

private lemma fig5_kappa_eq {j : Fig5} (u : Fig5) {m : Fig5} (hj : SupIrred j) (hcov : u ⋖ j)
    (hle : u ≤ m) (hnj : ¬ j ≤ m) (hmax : ∀ w : Fig5, u ≤ w → ¬ j ≤ w → w ≤ m) :
    (Lattice.kappa ⟨j, hj⟩).1 = m := by
  have huc : hj.uniqueCover = u := (hj.eq_uniqueCover_of_covBy hcov).symm
  have hgt := Lattice.isGreatest_kSet_kappa ⟨j, hj⟩
  have hm1 := (Lattice.mem_kSet_iff hj _).mp hgt.1
  exact le_antisymm (hmax _ (huc ▸ hm1.1) hm1.2)
    (hgt.2 ((Lattice.mem_kSet_iff hj _).mpr ⟨huc ▸ hle, hnj⟩))

private lemma fig5_covBy_of_nat (a b : Fin 14)
    (h : fig5DownMaskNat a.1 &&& fig5DownMaskNat b.1 = fig5DownMaskNat a.1 ∧
      a.1 ≠ b.1 ∧ ∀ z : Fin 14, z ≠ a → z ≠ b →
      ¬ (fig5DownMaskNat a.1 &&& fig5DownMaskNat z.1 = fig5DownMaskNat a.1 ∧
        fig5DownMaskNat z.1 &&& fig5DownMaskNat b.1 = fig5DownMaskNat z.1)) :
    (⟨a⟩ : Fig5) ⋖ (⟨b⟩ : Fig5) := by
  refine ⟨lt_of_le_not_ge h.1 fun hba ↦ h.2.1 (congrArg Fin.val (f5_mask_inj a b ?_)),
    fun ⟨z⟩ h1 h2 ↦ h.2.2 z (fun hza ↦ h1.ne' (congrArg Fig5.mk hza))
      (fun hzb ↦ h2.ne (congrArg Fig5.mk hzb)) ⟨h1.le, h2.le⟩⟩
  change fig5DownMaskNat b.1 &&& fig5DownMaskNat a.1 = fig5DownMaskNat b.1 at hba
  rw [← h.1, Nat.and_comm, hba]

/-- Explicit verification of all 7 values of the `κ` bijection on `Fig5`, matching Figure 5. -/
theorem kappa_fig5_values :
    (Lattice.kappa ⟨fig5J1, (supIrred_fig5_iff _).mpr (by simp)⟩).1 = fig5J4 ∧
    (Lattice.kappa ⟨fig5J2, (supIrred_fig5_iff _).mpr (by simp)⟩).1 = fig5K2 ∧
    (Lattice.kappa ⟨fig5J3, (supIrred_fig5_iff _).mpr (by simp)⟩).1 = fig5K3 ∧
    (Lattice.kappa ⟨fig5J4, (supIrred_fig5_iff _).mpr (by simp)⟩).1 = fig5K4 ∧
    (Lattice.kappa ⟨fig5J5, (supIrred_fig5_iff _).mpr (by simp)⟩).1 = fig5K5 ∧
    (Lattice.kappa ⟨fig5J6, (supIrred_fig5_iff _).mpr (by simp)⟩).1 = fig5J5 ∧
    (Lattice.kappa ⟨fig5J7, (supIrred_fig5_iff _).mpr (by simp)⟩).1 = fig5K7 := by
  refine ⟨fig5_kappa_eq fig5Bot _ (fig5_covBy_of_nat 0 1 (by decide)) (by decide) (by decide)
      fun w ↦ by cases w with | mk v => revert v; decide,
    fig5_kappa_eq fig5Bot _ (fig5_covBy_of_nat 0 2 (by decide)) (by decide) (by decide)
      fun w ↦ by cases w with | mk v => revert v; decide,
    fig5_kappa_eq fig5J1 _ (fig5_covBy_of_nat 1 3 (by decide)) (by decide) (by decide)
      fun w ↦ by cases w with | mk v => revert v; decide,
    fig5_kappa_eq fig5J2 _ (fig5_covBy_of_nat 2 5 (by decide)) (by decide) (by decide)
      fun w ↦ by cases w with | mk v => revert v; decide,
    fig5_kappa_eq fig5J3 _ (fig5_covBy_of_nat 3 6 (by decide)) (by decide) (by decide)
      fun w ↦ by cases w with | mk v => revert v; decide,
    fig5_kappa_eq fig5J3 _ (fig5_covBy_of_nat 3 7 (by decide)) (by decide) (by decide)
      fun w ↦ by cases w with | mk v => revert v; decide,
    fig5_kappa_eq fig5J6 _ (fig5_covBy_of_nat 7 8 (by decide)) (by decide) (by decide)
      fun w ↦ by cases w with | mk v => revert v; decide⟩

/-- `Fig5` has 7 join-irreducibles and 7 meet-irreducibles (`card = 7`). -/
theorem card_supIrred_and_infIrred_fig5 :
    Nat.card {j : Fig5 // SupIrred j} = 7 ∧ Nat.card {m : Fig5 // InfIrred m} = 7 := by
  have heq := Lattice.card_supIrred_eq_card_infIrred (L := Fig5)
  let g : Fin 7 → {j : Fig5 // SupIrred j}
    | 0 => ⟨fig5J1, (supIrred_fig5_iff _).mpr (by simp)⟩
    | 1 => ⟨fig5J2, (supIrred_fig5_iff _).mpr (by simp)⟩
    | 2 => ⟨fig5J3, (supIrred_fig5_iff _).mpr (by simp)⟩
    | 3 => ⟨fig5J4, (supIrred_fig5_iff _).mpr (by simp)⟩
    | 4 => ⟨fig5J5, (supIrred_fig5_iff _).mpr (by simp)⟩
    | 5 => ⟨fig5J6, (supIrred_fig5_iff _).mpr (by simp)⟩
    | 6 => ⟨fig5J7, (supIrred_fig5_iff _).mpr (by simp)⟩
  have hbij : Function.Bijective g :=
    ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [g, fig5_eq_iff, fig5J1, fig5J2,
        fig5J3, fig5J4, fig5J5, fig5J6, fig5J7],
     fun ⟨x, hx⟩ ↦ by
       rcases (supIrred_fig5_iff x).mp hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
       · exact ⟨0, rfl⟩
       · exact ⟨1, rfl⟩
       · exact ⟨2, rfl⟩
       · exact ⟨3, rfl⟩
       · exact ⟨4, rfl⟩
       · exact ⟨5, rfl⟩
       · exact ⟨6, rfl⟩⟩
  have hc : Nat.card {j : Fig5 // SupIrred j} = 7 := by
    rw [← Nat.card_congr (Equiv.ofBijective g hbij), Nat.card_fin]
  exact ⟨hc, heq.symm.trans hc⟩

private lemma fig5_joinDep {u v : Fig5} (q : Fig5) (hne : u ≠ v) (hv : SupIrred v)
    (hle : u ≤ v ⊔ q) (hstrict : ∀ s : Fig5, s < v → ¬ u ≤ s ⊔ q) : Lattice.JoinDep Fig5 u v :=
  ⟨hne, hv, q, hle, hstrict⟩

/-- `Fig5` contains the join-dependency cycle `6 D 4 D 7 D 6` and is therefore not lower bounded
(`¬ Lattice.IsLowerBoundedLattice Fig5`). -/
theorem not_isLowerBoundedLattice_fig5 : ¬ Lattice.IsLowerBoundedLattice Fig5 := by
  have hd64 : Lattice.JoinDep Fig5 fig5J6 fig5J4 :=
    fig5_joinDep fig5J1 (by decide) ((supIrred_fig5_iff _).mpr (by simp)) (by decide)
      fun s ↦ by cases s with | mk v => revert v; decide
  have hd47 : Lattice.JoinDep Fig5 fig5J4 fig5J7 :=
    fig5_joinDep fig5K4 (by decide) ((supIrred_fig5_iff _).mpr (by simp)) (by decide)
      fun s ↦ by cases s with | mk v => revert v; decide
  have hd76 : Lattice.JoinDep Fig5 fig5J7 fig5J6 :=
    fig5_joinDep fig5J5 (by decide) ((supIrred_fig5_iff _).mpr (by simp)) (by decide)
      fun s ↦ by cases s with | mk v => revert v; decide
  let f : ℕ → Fig5 := fun n ↦
    if n % 3 = 0 then fig5J6 else if n % 3 = 1 then fig5J4 else fig5J7
  have hf : ∀ n : ℕ, Lattice.JoinDep Fig5 (f n) (f (n + 1)) := fun n ↦ by
    rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with h0 | h1 | h2
    · have h1' : (n + 1) % 3 = 1 := by omega
      simpa [f, h0, h1'] using hd64
    · have h2' : (n + 1) % 3 = 2 := by omega
      simpa [f, h1, h2'] using hd47
    · have h0' : (n + 1) % 3 = 0 := by omega
      simpa [f, h2, h0'] using hd76
  intro hlb
  have hD : Lattice.lowerD Fig5 = Set.univ :=
    ((Lattice.lowerBoundedLattice_tfae (Lattice.IsFinitelyGenerated.of_finite (L := Fig5))).out
      2 3).mp hlb
  exact Lattice.not_exists_infinite_joinDep_chain hD ⟨f, hf⟩

/-- `Fig5` is not a bounded lattice (`¬ Lattice.IsBoundedLattice Fig5`). -/
theorem not_isBoundedLattice_fig5 : ¬ Lattice.IsBoundedLattice Fig5 := fun h ↦
  not_isLowerBoundedLattice_fig5 h.1

end SemidistributiveAndNonBounded

/-! ### 3. The Two Maximal Sublattice Complements in Figure 5 -/

section MaximalSublattices

private lemma f5_red_supClosed : ∀ a b : Fin 14,
    (a.1 ≠ 7 ∧ a.1 ≠ 8 ∧ a.1 ≠ 10) → (b.1 ≠ 7 ∧ b.1 ≠ 8 ∧ b.1 ≠ 10) →
    (fig5SupNat a.1 b.1 ≠ 7 ∧ fig5SupNat a.1 b.1 ≠ 8 ∧ fig5SupNat a.1 b.1 ≠ 10) := by decide

private lemma f5_red_infClosed : ∀ a b : Fin 14,
    (a.1 ≠ 7 ∧ a.1 ≠ 8 ∧ a.1 ≠ 10) → (b.1 ≠ 7 ∧ b.1 ≠ 8 ∧ b.1 ≠ 10) →
    (fig5InfNat a.1 b.1 ≠ 7 ∧ fig5InfNat a.1 b.1 ≠ 8 ∧ fig5InfNat a.1 b.1 ≠ 10) := by decide

private lemma mem_fig5_red_compl_iff (x : Fig5) :
    x ∈ ({fig5J6, fig5J7, fig5K2}ᶜ : Set Fig5) ↔ x.val.1 ≠ 7 ∧ x.val.1 ≠ 8 ∧ x.val.1 ≠ 10 := by
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or, fig5_eq_iff]
  rfl

/-- Maximal sublattice of `Fig5` with complement `[6, κ(2)] = {6, 7, κ(2)}`. -/
def fig5RedSublattice : Sublattice Fig5 :=
  Sublattice.ofIsSublattice ({fig5J6, fig5J7, fig5K2}ᶜ)
    ⟨fun a ha b hb ↦ (mem_fig5_red_compl_iff (a ⊔ b)).mpr
      (f5_red_supClosed a.val b.val ((mem_fig5_red_compl_iff a).mp ha)
        ((mem_fig5_red_compl_iff b).mp hb)),
     fun a ha b hb ↦ (mem_fig5_red_compl_iff (a ⊓ b)).mpr
      (f5_red_infClosed a.val b.val ((mem_fig5_red_compl_iff a).mp ha)
        ((mem_fig5_red_compl_iff b).mp hb))⟩

@[simp] theorem complSet_fig5RedSublattice :
    complSet fig5RedSublattice = {fig5J6, fig5J7, fig5K2} := by
  rw [complSet_def]; exact compl_compl _

theorem complSet_fig5RedSublattice_eq_Icc :
    complSet fig5RedSublattice = Set.Icc fig5J6 fig5K2 := by
  rw [complSet_fig5RedSublattice]; ext ⟨v⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Icc, fig5_eq_iff]
  revert v; decide

theorem isMaximalSublattice_fig5RedSublattice : IsMaximalSublattice fig5RedSublattice := by
  rw [isMaximalSublattice_iff_isCoatom]
  refine ⟨fun htop ↦ (htop ▸ Sublattice.mem_top fig5J6 : fig5J6 ∈ fig5RedSublattice) (by simp),
    fun T hMT ↦ Sublattice.coe_eq_univ.mp <| Set.eq_univ_iff_forall.mpr fun a ↦ ?_⟩
  obtain ⟨t, htT, htM⟩ := Set.not_subset.mp hMT.not_ge
  have h5 : fig5J5 ∈ T := hMT.le (by simp [fig5RedSublattice, fig5J5, fig5J6, fig5J7, fig5K2])
  have hk4 : fig5K4 ∈ T := hMT.le (by simp [fig5RedSublattice, fig5K4, fig5J6, fig5J7, fig5K2])
  have hk5 : fig5K5 ∈ T := hMT.le (by simp [fig5RedSublattice, fig5K5, fig5J6, fig5J7, fig5K2])
  have hcases (x : Fig5) (hx : x ∉ fig5RedSublattice) :
      x = fig5J6 ∨ x = fig5J7 ∨ x = fig5K2 := by
    simpa [fig5RedSublattice] using not_not.mp hx
  have hk2 : fig5K2 ∈ T := by
    rcases hcases t htM with rfl | rfl | rfl
    · exact (show fig5J6 ⊔ fig5J5 = fig5K2 by decide) ▸ T.sup_mem htT h5
    · exact (show fig5J7 ⊔ fig5J5 = fig5K2 by decide) ▸ T.sup_mem htT h5
    · exact htT
  have hj7 : fig5J7 ∈ T := (show fig5K2 ⊓ fig5K5 = fig5J7 by decide) ▸ T.inf_mem hk2 hk5
  have hj6 : fig5J6 ∈ T := (show fig5J7 ⊓ fig5K4 = fig5J6 by decide) ▸ T.inf_mem hj7 hk4
  by_cases ha : a ∈ fig5RedSublattice
  · exact hMT.le ha
  · rcases hcases a ha with rfl | rfl | rfl <;> assumption

/-- `[6, κ(2)]` contains two distinct join-irreducible elements `6` and `7`. -/
theorem two_supIrred_in_complSet_fig5RedSublattice :
    fig5J6 ≠ fig5J7 ∧ fig5J6 ∈ complSet fig5RedSublattice ∧ fig5J7 ∈ complSet fig5RedSublattice ∧
      SupIrred fig5J6 ∧ SupIrred fig5J7 :=
  ⟨by decide, by simp, by simp, (supIrred_fig5_iff _).mpr (by simp),
   (supIrred_fig5_iff _).mpr (by simp)⟩

private lemma f5_green_supClosed : ∀ a b : Fin 14,
    (a.1 ≠ 2 ∧ a.1 ≠ 4 ∧ a.1 ≠ 9) → (b.1 ≠ 2 ∧ b.1 ≠ 4 ∧ b.1 ≠ 9) →
    (fig5SupNat a.1 b.1 ≠ 2 ∧ fig5SupNat a.1 b.1 ≠ 4 ∧ fig5SupNat a.1 b.1 ≠ 9) := by decide

private lemma f5_green_infClosed : ∀ a b : Fin 14,
    (a.1 ≠ 2 ∧ a.1 ≠ 4 ∧ a.1 ≠ 9) → (b.1 ≠ 2 ∧ b.1 ≠ 4 ∧ b.1 ≠ 9) →
    (fig5InfNat a.1 b.1 ≠ 2 ∧ fig5InfNat a.1 b.1 ≠ 4 ∧ fig5InfNat a.1 b.1 ≠ 9) := by decide

private lemma mem_fig5_green_compl_iff (x : Fig5) :
    x ∈ ({fig5J2, fig5K3, fig5K4}ᶜ : Set Fig5) ↔ x.val.1 ≠ 2 ∧ x.val.1 ≠ 4 ∧ x.val.1 ≠ 9 := by
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or, fig5_eq_iff]
  rfl

/-- Maximal sublattice of `Fig5` with complement `[2, κ(4)] = {2, κ(3), κ(4)}`. -/
def fig5GreenSublattice : Sublattice Fig5 :=
  Sublattice.ofIsSublattice ({fig5J2, fig5K3, fig5K4}ᶜ)
    ⟨fun a ha b hb ↦ (mem_fig5_green_compl_iff (a ⊔ b)).mpr
      (f5_green_supClosed a.val b.val ((mem_fig5_green_compl_iff a).mp ha)
        ((mem_fig5_green_compl_iff b).mp hb)),
     fun a ha b hb ↦ (mem_fig5_green_compl_iff (a ⊓ b)).mpr
      (f5_green_infClosed a.val b.val ((mem_fig5_green_compl_iff a).mp ha)
        ((mem_fig5_green_compl_iff b).mp hb))⟩

@[simp] theorem complSet_fig5GreenSublattice :
    complSet fig5GreenSublattice = {fig5J2, fig5K3, fig5K4} := by
  rw [complSet_def]; exact compl_compl _

theorem complSet_fig5GreenSublattice_eq_Icc :
    complSet fig5GreenSublattice = Set.Icc fig5J2 fig5K4 := by
  rw [complSet_fig5GreenSublattice]; ext ⟨v⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Icc, fig5_eq_iff]
  revert v; decide

theorem isMaximalSublattice_fig5GreenSublattice : IsMaximalSublattice fig5GreenSublattice := by
  rw [isMaximalSublattice_iff_isCoatom]
  refine ⟨fun htop ↦ (htop ▸ Sublattice.mem_top fig5J2 : fig5J2 ∈ fig5GreenSublattice) (by simp),
    fun T hMT ↦ Sublattice.coe_eq_univ.mp <| Set.eq_univ_iff_forall.mpr fun a ↦ ?_⟩
  obtain ⟨t, htT, htM⟩ := Set.not_subset.mp hMT.not_ge
  have h1 : fig5J1 ∈ T := hMT.le (by simp [fig5GreenSublattice, fig5J1, fig5J2, fig5K3, fig5K4])
  have h4 : fig5J4 ∈ T := hMT.le (by simp [fig5GreenSublattice, fig5J4, fig5J2, fig5K3, fig5K4])
  have h6 : fig5J6 ∈ T := hMT.le (by simp [fig5GreenSublattice, fig5J6, fig5J2, fig5K3, fig5K4])
  have hcases (x : Fig5) (hx : x ∉ fig5GreenSublattice) :
      x = fig5J2 ∨ x = fig5K3 ∨ x = fig5K4 := by
    simpa [fig5GreenSublattice] using not_not.mp hx
  have hj2 : fig5J2 ∈ T := by
    rcases hcases t htM with rfl | rfl | rfl
    · exact htT
    · exact (show fig5K3 ⊓ fig5J4 = fig5J2 by decide) ▸ T.inf_mem htT h4
    · exact (show fig5K4 ⊓ fig5J4 = fig5J2 by decide) ▸ T.inf_mem htT h4
  have hk3 : fig5K3 ∈ T := (show fig5J2 ⊔ fig5J1 = fig5K3 by decide) ▸ T.sup_mem hj2 h1
  have hk4 : fig5K4 ∈ T := (show fig5K3 ⊔ fig5J6 = fig5K4 by decide) ▸ T.sup_mem hk3 h6
  by_cases ha : a ∈ fig5GreenSublattice
  · exact hMT.le ha
  · rcases hcases a ha with rfl | rfl | rfl <;> assumption

/-- `[2, κ(4)]` contains two distinct meet-irreducible elements `κ(3)` and `κ(4)`. -/
theorem two_infIrred_in_complSet_fig5GreenSublattice :
    fig5K3 ≠ fig5K4 ∧ fig5K3 ∈ complSet fig5GreenSublattice ∧
      fig5K4 ∈ complSet fig5GreenSublattice ∧ InfIrred fig5K3 ∧ InfIrred fig5K4 :=
  ⟨by decide, by simp, by simp, (infIrred_fig5_iff _).mpr (by simp),
   (infIrred_fig5_iff _).mpr (by simp)⟩

end MaximalSublattices

end Papers.arxiv_2507_22682
