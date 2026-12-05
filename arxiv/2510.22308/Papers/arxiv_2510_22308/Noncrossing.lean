module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anas A. Rahman, Daniel Munoz George, and James A. Mingo, "Corrections to Classical Matrix
Ensemble Moments, Non-Crossing Annular Pairings, and Ribbon Graphs", arXiv:2510.22308 (2025-10-25),
https://arxiv.org/abs/2510.22308v1. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import TauCeti.Combinatorics.ChordDiagram
public import TauCeti.Combinatorics.Enumerative.PerfectMatching.Pairing
public import TauCeti.GroupTheory.GroupAction.Orbit.Finset
public import TauCeti.Order.Partition.FormPerm

import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.Combinatorics.NoncrossingPartition.Geodesic

/-!
# Non-Crossing Annular Pairings

Formalization of Section 1.2 ("Non-Crossing Annular Pairings") of Rahman, Munoz George, and
Mingo (`arXiv:2510.22308`, 2025-10-25): the refinement lattice on finite partitions, the
correspondence between partitions and permutations, the signed index set `±[n]` modeled as
`Fin n × Bool` together with the antipodal involution `tau0` and annular permutation `tildeOne`,
the relative non-crossing property `IsNoncrossingWrt` and its general hypermap Euler inequality
and defect parity, the equivalence with disk non-crossing partitions and non-interleaving chord
diagrams, the symmetric non-crossing annular sets `ncSymAnnular` and `ncPairingSymAnnular`, the
omitted `δ`-symmetry witness, and the concrete disk and annular pairing examples.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2510_22308`:

- `instLatticeFinpartition`: scoped lattice join on `Finpartition s` extending Mathlib's
  refinement order and meet.
- `tau0`, `tildeOne`, `signedFinEquivInt`: canonical signed-set carriers on `Fin n × Bool`,
  including `tau0_mul_self`, `tau0_inv`, `isPerfectMatching_tau0`, `orbitCount_tildeOne`.
- `permToFinpartition`, `card_parts_permToFinpartition`, `isPairing_permToFinpartition_iff`,
  `isPerfectMatching_formPerm_iff`, `formPerm_eq_toPerfectMatching_of_isPairing`,
  `sup_permToFinpartition_eq_top_iff`: partition–permutation bridge and transitivity
  characterization of the join.
- `IsNoncrossingWrt`, `IsNoncrossingPartitionWrt`, `isNoncrossingWrt_permCongr_iff`,
  `isNoncrossingWrt_conj_iff`: non-crossing property with respect to a reference permutation `γ`,
  decidability, and conjugation invariance.
- `hypermap_euler_ineq`, `hypermap_euler_ineq_natCard`,
  `orbitCount_add_inv_mul_add_le_card_parts_sup`, `even_eulerDefect`, `even_eulerDefect_natCard`:
  general hypermap Euler inequality and even parity of the Euler defect.
- `isNoncrossing_iff_isNoncrossingWrt`, `isNoncrossingPartitionWrt_top_iff_isNoncrossing`,
  `isNoncrossingWrt_finRotate_iff_isNoncrossingMatching`, `not_isNoncrossingWrt_finRotate_iff`:
  equivalence with classical non-crossing partitions and non-interleaving matchings.
- `ncSet`, `ncPairingSet`, `IsDeltaSymmetric`, `isDeltaSymmetric_iff_cycle_rev`,
  `IsDeltaSymmetric.mul_tau0_isPerfectMatching`, `IsDeltaSymmetric.tau0_mul_isPerfectMatching`,
  `IsDeltaSymmetric.no_fixpoint_tau0_mul`, `isDeltaSymmetric_tildeOne`,
  `exists_ncSymAnnular_fixpoint_tau0_mul`, `ncDeltaSet`, `ncDeltaPairingSet`, `ncDisk`,
  `ncPairingDisk`, `ncSymAnnular`, `ncPairingSymAnnular`: non-crossing disk and symmetric annular
  sets.
- `erratum1Witness`, `erratum1Witness_mem_ncPairingSet`,
  `erratum1Witness_notMem_ncPairingSymAnnular`, `erratum1Witness_eq_tau0`,
  `erratum1Witness_mul_tau0`: witness separating `NC₂(1̃₂)` from `NC₂^δ(2, -2)`.
- `ex1a`, `ex1bGamma`, `ex1b`, `ex1c`: concrete disk, annular, and symmetric annular non-crossing
  pairings.

## Source correspondence

- `AnnularPairings.tex` (`\label{s1.2}`, lines 263–345):
  - Definitions 1–3 (partitions, pairings, refinement join): `Finpartition`,
    `Finpartition.IsPairing`, `instLatticeFinpartition`.
  - `\label{def4}`: `IsNoncrossingWrt`, `IsNoncrossingPartitionWrt`.
  - `\label{rmk3}`: `isNoncrossing_iff_isNoncrossingWrt`,
    `isNoncrossingWrt_finRotate_iff_isNoncrossingMatching`, `not_isNoncrossingWrt_finRotate_iff`.
  - `\label{rmk4}`: `hypermap_euler_ineq`, `even_eulerDefect`.
  - `\label{def5}`: `ncSet`, `ncPairingSet`, `IsDeltaSymmetric`, `ncDeltaSet`,
    `ncDeltaPairingSet`, `ncDisk`, `ncPairingDisk`, `ncSymAnnular`, `ncPairingSymAnnular`.
  - `\label{Example:non crossing pairings}` and Fig. 3 (right): `ex1a`, `ex1b`, `ex1c`.

## Formalization Notes

- Statement discrepancy in `\label{def5}` (line 317): `NC^δ(n, -n)` is printed as `NC(1̃_n)`,
  omitting the `^δ` superscript (`NC^δ(1̃_n)`). Without `IsDeltaSymmetric`, `erratum1Witness`
  (`(1, -1)(2, -2)`) lies in `ncPairingSet (tildeOne 2)` yet satisfies
  `erratum1Witness * tau0 2 = 1`, so it does not correspond to a fixed-point-free involution.
  Here `ncSymAnnular n` is defined as `ncDeltaSet n (tildeOne n)`, restoring `IsDeltaSymmetric`.
- Formalization note on `IsDeltaSymmetric` for non-pairings: forbidding only 2-cycles `(-r, r)`
  together with `tau0 n * π * tau0 n = π⁻¹` implies `∀ x, (tau0 n * π) x ≠ x` whenever `π` is an
  involution (and in particular a pairing), whereas for general permutations (such as the 4-cycle
  `(1, -1, -2, 2)` on `±[2]`, `exists_ncSymAnnular_fixpoint_tau0_mul`), `(-r, r)` is not a 2-cycle
  yet `π (0, true) = (0, false)`, producing a fixed point of `tau0 2 * π`.
-/

@[expose] public section

namespace Papers.arxiv_2510_22308

open Equiv Equiv.Perm Finset TauCeti

/-! ### Partition Lattice Join -/

section PartitionLattice

variable {α : Type*} [DecidableEq α] {s : Finset α}

/-- Equivalence relation on `α` induced by a finite partition `P` of `s`: two elements are
related iff they are equal or lie in a common block of `P`. -/
def finpartitionToSetoid (P : Finpartition s) : Setoid α where
  r x y := x = y ∨ ∃ B ∈ P.parts, x ∈ B ∧ y ∈ B
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by
        rintro x y (rfl | ⟨B, hB, hx, hy⟩)
        exacts [Or.inl rfl, Or.inr ⟨B, hB, hy, hx⟩]
      trans := by
        rintro x y z (rfl | ⟨B₁, hB₁, hx, hy₁⟩) hyz
        · exact hyz
        · rcases hyz with rfl | ⟨B₂, hB₂, hy₂, hz⟩
          · exact Or.inr ⟨B₁, hB₁, hx, hy₁⟩
          · obtain rfl := P.eq_of_mem_parts hB₁ hB₂ hy₁ hy₂
            exact Or.inr ⟨B₁, hB₁, hx, hz⟩ }

/-- Definitional characterization of `finpartitionToSetoid`. -/
theorem finpartitionToSetoid_def (P : Finpartition s) (x y : α) :
    (finpartitionToSetoid P).r x y = (x = y ∨ ∃ B ∈ P.parts, x ∈ B ∧ y ∈ B) :=
  rfl

/-- Two elements are related by `finpartitionToSetoid P` iff they are equal or lie in a common
block of `P`. -/
@[simp]
theorem finpartitionToSetoid_iff (P : Finpartition s) (x y : α) :
    (finpartitionToSetoid P).r x y ↔ x = y ∨ ∃ B ∈ P.parts, x ∈ B ∧ y ∈ B :=
  Iff.rfl

private theorem finpartitionToSetoid_mem_iff {P : Finpartition s} {x y : α}
    (hx : x ∈ s) (hy : y ∈ s) :
    (finpartitionToSetoid P).r x y ↔ y ∈ P.part x := by
  constructor
  · rintro (rfl | ⟨B, hB, hxB, hyB⟩)
    · exact P.mem_part hx
    · exact P.part_eq_of_mem hB hxB ▸ hyB
  · intro h
    exact Or.inr ⟨P.part x, P.part_mem.2 hx, P.mem_part hx, h⟩

private theorem finpartitionToSetoid_le_iff {P Q : Finpartition s} :
    P ≤ Q ↔ finpartitionToSetoid P ≤ finpartitionToSetoid Q := by
  constructor
  · rintro h x y (rfl | ⟨B, hB, hx, hy⟩)
    · exact (finpartitionToSetoid Q).refl' x
    · obtain ⟨C, hC, hBC⟩ := h hB
      exact Or.inr ⟨C, hC, hBC hx, hBC hy⟩
  · intro h B hB
    obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hB
    have hxs : x ∈ s := P.le hB hx
    refine ⟨Q.part x, Q.part_mem.2 hxs, fun y hy ↦ ?_⟩
    have hrel : (finpartitionToSetoid Q).r x y := h (Or.inr ⟨B, hB, hx, hy⟩)
    exact (finpartitionToSetoid_mem_iff hxs (P.le hB hy)).1 hrel

private theorem le_ofSetSetoid_iff {P : Finpartition s} {r : Setoid α} [DecidableRel r.r] :
    P ≤ Finpartition.ofSetSetoid r s ↔ finpartitionToSetoid P ≤ r := by
  constructor
  · rintro h x y (rfl | ⟨B, hB, hx, hy⟩)
    · exact r.refl' x
    · obtain ⟨C, hC, hBC⟩ := h hB
      have hxs : x ∈ s := P.le hB hx
      have hpart : (Finpartition.ofSetSetoid r s).part x = C :=
        (Finpartition.ofSetSetoid r s).part_eq_of_mem hC (hBC hx)
      have hy_part : y ∈ (Finpartition.ofSetSetoid r s).part x := hpart ▸ hBC hy
      exact ((Finpartition.mem_part_ofSetSetoid_iff_rel s).1 hy_part).2.2
  · intro h B hB
    obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hB
    have hxs : x ∈ s := P.le hB hx
    refine ⟨(Finpartition.ofSetSetoid r s).part x,
      (Finpartition.ofSetSetoid r s).part_mem.2 hxs, fun y hy ↦ ?_⟩
    rw [Finpartition.mem_part_ofSetSetoid_iff_rel]
    exact ⟨hxs, P.le hB hy, h (Or.inr ⟨B, hB, hx, hy⟩)⟩

private theorem ofSetSetoid_le_iff {r : Setoid α} [DecidableRel r.r] {R : Finpartition s} :
    Finpartition.ofSetSetoid r s ≤ R ↔
      ∀ x ∈ s, ∀ y ∈ s, r.r x y → (finpartitionToSetoid R).r x y := by
  constructor
  · intro h x hx y hy hxy
    obtain ⟨C, hC, hBC⟩ := h ((Finpartition.ofSetSetoid r s).part_mem.2 hx)
    have hxm : x ∈ (Finpartition.ofSetSetoid r s).part x :=
      (Finpartition.ofSetSetoid r s).mem_part hx
    have hym : y ∈ (Finpartition.ofSetSetoid r s).part x :=
      (Finpartition.mem_part_ofSetSetoid_iff_rel s).2 ⟨hx, hy, hxy⟩
    exact Or.inr ⟨C, hC, hBC hxm, hBC hym⟩
  · intro h B hB
    obtain ⟨x, hx⟩ := (Finpartition.ofSetSetoid r s).nonempty_of_mem_parts hB
    have hxs : x ∈ s := (Finpartition.ofSetSetoid r s).le hB hx
    refine ⟨R.part x, R.part_mem.2 hxs, fun y hy ↦ ?_⟩
    rw [← (Finpartition.ofSetSetoid r s).part_eq_of_mem hB hx,
      Finpartition.mem_part_ofSetSetoid_iff_rel] at hy
    exact (finpartitionToSetoid_mem_iff hxs hy.2.1).1 (h x hxs y hy.2.1 hy.2.2)

/-- Finite partitions of a finset `s` form a lattice under refinement: the meet is common
refinement and the join is the coarsening generated by both equivalence relations. -/
noncomputable scoped instance instLatticeFinpartition : Lattice (Finpartition s) where
  __ := (inferInstance : SemilatticeInf (Finpartition s))
  sup P Q :=
    let _ : DecidableRel (finpartitionToSetoid P ⊔ finpartitionToSetoid Q).r := Classical.decRel _
    Finpartition.ofSetSetoid (finpartitionToSetoid P ⊔ finpartitionToSetoid Q) s
  le_sup_left P Q := by
    let _ : DecidableRel (finpartitionToSetoid P ⊔ finpartitionToSetoid Q).r := Classical.decRel _
    exact le_ofSetSetoid_iff.2 le_sup_left
  le_sup_right P Q := by
    let _ : DecidableRel (finpartitionToSetoid P ⊔ finpartitionToSetoid Q).r := Classical.decRel _
    exact le_ofSetSetoid_iff.2 le_sup_right
  sup_le P Q R hPR hQR := by
    let _ : DecidableRel (finpartitionToSetoid P ⊔ finpartitionToSetoid Q).r := Classical.decRel _
    refine ofSetSetoid_le_iff.2 fun x _ y _ hxy ↦ ?_
    exact (sup_le (finpartitionToSetoid_le_iff.1 hPR) (finpartitionToSetoid_le_iff.1 hQR)) hxy

private theorem sup_eq_ofSetSetoid (P Q : Finpartition s)
    [DecidableRel (finpartitionToSetoid P ⊔ finpartitionToSetoid Q).r] :
    P ⊔ Q = Finpartition.ofSetSetoid (finpartitionToSetoid P ⊔ finpartitionToSetoid Q) s := by
  refine le_antisymm
    (sup_le (le_ofSetSetoid_iff.2 le_sup_left) (le_ofSetSetoid_iff.2 le_sup_right)) ?_
  refine ofSetSetoid_le_iff.2 fun x _ y _ hxy ↦ ?_
  exact (sup_le (finpartitionToSetoid_le_iff.1 le_sup_left)
    (finpartitionToSetoid_le_iff.1 le_sup_right)) hxy

end PartitionLattice

/-! ### Signed Index Set `±[n]` -/

section SignedSet

/-- Fixed-point-free involution `τ₀ = (1, -1)⋯(n, -n)` on `Fin n × Bool`, exchanging `(i, true)`
and `(i, false)`. -/
def tau0 (n : ℕ) : Equiv.Perm (Fin n × Bool) where
  toFun p := (p.1, !p.2)
  invFun p := (p.1, !p.2)
  left_inv p := by simp
  right_inv p := by simp

/-- Definitional characterization of `tau0`. -/
theorem tau0_def (n : ℕ) (p : Fin n × Bool) : tau0 n p = (p.1, !p.2) :=
  rfl

/-- `tau0 n` flips the boolean sign coordinate and preserves the `Fin n` index. -/
@[simp, grind =]
theorem tau0_apply (n : ℕ) (p : Fin n × Bool) : tau0 n p = (p.1, !p.2) :=
  rfl

/-- The inverse equivalence of `tau0 n` is `tau0 n` itself. -/
@[simp, grind =]
theorem tau0_symm (n : ℕ) : (tau0 n).symm = tau0 n :=
  rfl

/-- `tau0 n` is its own group inverse. -/
@[simp, grind =]
theorem tau0_inv (n : ℕ) : (tau0 n)⁻¹ = tau0 n :=
  rfl

/-- `tau0 n` squares to the identity permutation. -/
@[simp, grind =]
theorem tau0_mul_self (n : ℕ) : tau0 n * tau0 n = 1 := by
  ext p <;> simp

/-- `tau0 n` is an involution as a function. -/
theorem tau0_involutive (n : ℕ) : Function.Involutive (tau0 n) :=
  fun p ↦ by simp

/-- `tau0 n` has no fixed points. -/
theorem tau0_apply_ne (n : ℕ) (p : Fin n × Bool) : tau0 n p ≠ p := by
  cases p.2 <;> simp [Prod.ext_iff]

/-- `tau0 n` is a perfect matching on `Fin n × Bool`. -/
@[simp]
theorem isPerfectMatching_tau0 (n : ℕ) : TauCeti.IsPerfectMatching (tau0 n) :=
  TauCeti.isPerfectMatching_iff.2 ⟨tau0_involutive n, tau0_apply_ne n⟩

/-- `tau0 n` has `n` orbits (the pairs `{(i, true), (i, false)}`). -/
@[simp]
theorem orbitCount_tau0 (n : ℕ) : TauCeti.orbitCount (tau0 n) = n := by
  have h := (isPerfectMatching_tau0 n).two_mul_orbitCount
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h
  omega

/-- Canonical annular permutation `1̃ₙ = (1, …, n)(-n, …, -1)` on `Fin n × Bool`, rotating
positive labels forward via `finRotate n` and negative labels backward via `(finRotate n).symm`. -/
def tildeOne (n : ℕ) : Equiv.Perm (Fin n × Bool) where
  toFun p := (cond p.2 (finRotate n p.1) ((finRotate n).symm p.1), p.2)
  invFun p := (cond p.2 ((finRotate n).symm p.1) (finRotate n p.1), p.2)
  left_inv p := by
    rcases p with ⟨i, (_ | _)⟩ <;>
      simp only [Bool.cond_true, Bool.cond_false, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  right_inv p := by
    rcases p with ⟨i, (_ | _)⟩ <;>
      simp only [Bool.cond_true, Bool.cond_false, Equiv.symm_apply_apply, Equiv.apply_symm_apply]

/-- Definitional characterization of `tildeOne`. -/
theorem tildeOne_def (n : ℕ) (p : Fin n × Bool) :
    tildeOne n p = (cond p.2 (finRotate n p.1) ((finRotate n).symm p.1), p.2) :=
  rfl

/-- `tildeOne n` acts on `(i, true)` by `finRotate n`. -/
@[simp, grind =]
theorem tildeOne_apply_true (n : ℕ) (i : Fin n) :
    tildeOne n (i, true) = (finRotate n i, true) :=
  rfl

/-- `tildeOne n` acts on `(i, false)` by `(finRotate n).symm`. -/
@[simp, grind =]
theorem tildeOne_apply_false (n : ℕ) (i : Fin n) :
    tildeOne n (i, false) = ((finRotate n).symm i, false) :=
  rfl

/-- The inverse of `tildeOne n` acts on `(i, true)` by `(finRotate n).symm`. -/
@[simp, grind =]
theorem tildeOne_symm_apply_true (n : ℕ) (i : Fin n) :
    (tildeOne n).symm (i, true) = ((finRotate n).symm i, true) :=
  rfl

/-- The inverse of `tildeOne n` acts on `(i, false)` by `finRotate n`. -/
@[simp, grind =]
theorem tildeOne_symm_apply_false (n : ℕ) (i : Fin n) :
    (tildeOne n).symm (i, false) = (finRotate n i, false) :=
  rfl

/-- `tildeOne n` preserves the boolean sign coordinate. -/
@[simp]
theorem tildeOne_snd (n : ℕ) (p : Fin n × Bool) : (tildeOne n p).2 = p.2 :=
  rfl

/-- Conjugating `tildeOne n` by `tau0 n` inverts `tildeOne n`. -/
theorem tau0_mul_tildeOne_mul_tau0 (n : ℕ) :
    tau0 n * tildeOne n * tau0 n = (tildeOne n)⁻¹ := by
  ext ⟨i, (_ | _)⟩ <;> rfl

private theorem tildeOne_zpow_true (n : ℕ) (k : ℤ) (i : Fin n) :
    ((tildeOne n) ^ k) (i, true) = (((finRotate n) ^ k) i, true) := by
  induction k using Int.induction_on generalizing i with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, tildeOne_apply_true, ih, zpow_add_one,
      Equiv.Perm.mul_apply]
  | pred k ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.coe_inv, tildeOne_symm_apply_true, ih,
      zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.coe_inv]

private theorem tildeOne_zpow_false (n : ℕ) (k : ℤ) (i : Fin n) :
    ((tildeOne n) ^ k) (i, false) = (((finRotate n) ^ (-k)) i, false) := by
  induction k using Int.induction_on generalizing i with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, tildeOne_apply_false, ih,
      show -(↑k + 1 : ℤ) = -↑k - 1 by omega, zpow_sub_one, Equiv.Perm.mul_apply,
      Equiv.Perm.coe_inv]
  | pred k ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.coe_inv, tildeOne_symm_apply_false, ih,
      show -(-↑k - 1 : ℤ) = -(-↑k) + 1 by omega, zpow_add_one, Equiv.Perm.mul_apply]

/-- Two elements of `Fin n × Bool` lie in the same cycle of `tildeOne n` iff they have the same
boolean sign coordinate. -/
theorem sameCycle_tildeOne_iff {n : ℕ} {p q : Fin n × Bool} :
    (tildeOne n).SameCycle p q ↔ p.2 = q.2 := by
  rcases p with ⟨i, b₁⟩
  rcases q with ⟨j, b₂⟩
  constructor
  · rintro ⟨k, hk⟩
    have hsnd := congrArg Prod.snd hk
    cases b₁
    · rw [tildeOne_zpow_false] at hsnd; exact hsnd
    · rw [tildeOne_zpow_true] at hsnd; exact hsnd
  · intro hb
    dsimp only at hb
    subst hb
    have hrot : (finRotate n).SameCycle i j := by
      refine TauCeti.orbitCount_le_one_iff.1 ?_ i j
      rw [TauCeti.orbitCount_finRotate]
      split_ifs <;> omega
    obtain ⟨k, hk⟩ := hrot
    cases b₁
    · refine ⟨-k, ?_⟩
      rw [tildeOne_zpow_false, neg_neg, hk]
    · exact ⟨k, by rw [tildeOne_zpow_true, hk]⟩

/-- `tildeOne n` has `0` cycles for `n = 0` and `2` cycles for `n ≠ 0`. -/
@[simp]
theorem orbitCount_tildeOne (n : ℕ) :
    TauCeti.orbitCount (tildeOne n) = if n = 0 then 0 else 2 := by
  split_ifs with hn
  · subst hn
    rw [TauCeti.orbitCount_def, Nat.card_of_isEmpty]
  · let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    let e : Quotient (Equiv.Perm.SameCycle.setoid (tildeOne n)) ≃ Bool :=
      { toFun := Quotient.lift Prod.snd fun _ _ h ↦ sameCycle_tildeOne_iff.1 h
        invFun := fun b ↦ Quotient.mk _ (i0, b)
        left_inv := fun q ↦ Quotient.inductionOn q fun ⟨i, b⟩ ↦
          Quotient.sound (sameCycle_tildeOne_iff.2 rfl)
        right_inv := fun _ ↦ rfl }
    rw [TauCeti.orbitCount_def, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- Equivalence between `Fin n × Bool` and `{z : ℤ // z ≠ 0 ∧ z.natAbs ≤ n}`, mapping
`(i, true)` to `+(i + 1)` and `(i, false)` to `-(i + 1)`. -/
def signedFinEquivInt (n : ℕ) : Fin n × Bool ≃ {z : ℤ // z ≠ 0 ∧ z.natAbs ≤ n} where
  toFun p := cond p.2 ⟨(p.1 : ℤ) + 1, by omega, by omega⟩
    ⟨-((p.1 : ℤ) + 1), by omega, by omega⟩
  invFun z := (⟨z.1.natAbs - 1, by
    rcases z with ⟨zv, hz0, hzn⟩
    dsimp only
    omega⟩, decide (0 < z.1))
  left_inv p := by
    rcases p with ⟨⟨i, hi⟩, (_ | _)⟩
    · ext
      · simp; omega
      · simp
    · ext
      · simp; omega
      · simp
  right_inv z := by
    rcases z with ⟨zv, hz0, hzn⟩
    ext
    dsimp only
    by_cases h : 0 < zv
    · rw [decide_eq_true h, Bool.cond_true]
      dsimp only
      omega
    · rw [decide_eq_false h, Bool.cond_false]
      dsimp only
      omega

/-- `signedFinEquivInt n` maps `(i, true)` to `+(i + 1)`. -/
@[simp, grind =]
theorem signedFinEquivInt_apply_true (n : ℕ) (i : Fin n) :
    (signedFinEquivInt n (i, true) : ℤ) = (i : ℤ) + 1 :=
  rfl

/-- `signedFinEquivInt n` maps `(i, false)` to `-(i + 1)`. -/
@[simp, grind =]
theorem signedFinEquivInt_apply_false (n : ℕ) (i : Fin n) :
    (signedFinEquivInt n (i, false) : ℤ) = -((i : ℤ) + 1) :=
  rfl

/-- Inverse evaluation of `signedFinEquivInt n`. -/
@[simp, grind =]
theorem signedFinEquivInt_symm_apply (n : ℕ) (z : {z : ℤ // z ≠ 0 ∧ z.natAbs ≤ n}) :
    (signedFinEquivInt n).symm z =
      (⟨z.1.natAbs - 1, by rcases z with ⟨zv, hz0, hzn⟩; dsimp only; omega⟩,
        decide (0 < z.1)) :=
  rfl

/-- `tau0 n` corresponds to negation under `signedFinEquivInt n`. -/
theorem signedFinEquivInt_tau0 (n : ℕ) (p : Fin n × Bool) :
    (signedFinEquivInt n (tau0 n p) : ℤ) = -(signedFinEquivInt n p : ℤ) := by
  rcases p with ⟨i, (_ | _)⟩ <;> simp

end SignedSet

/-! ### Partition–Permutation Bridge -/

section PermToFinpartition

private theorem sup_sameCycleSetoid_eq_orbitRel {α : Type*} (π γ : Equiv.Perm α) :
    Equiv.Perm.SameCycle.setoid π ⊔ Equiv.Perm.SameCycle.setoid γ =
      MulAction.orbitRel (Subgroup.closure {π, γ}) α := by
  refine le_antisymm (sup_le ?_ ?_) ?_
  · rintro x y ⟨k, rfl⟩
    refine ⟨⟨π ^ (-k), zpow_mem (Subgroup.subset_closure (by simp)) (-k)⟩, ?_⟩
    change (π ^ (-k)) ((π ^ k) x) = x
    rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
  · rintro x y ⟨k, rfl⟩
    refine ⟨⟨γ ^ (-k), zpow_mem (Subgroup.subset_closure (by simp)) (-k)⟩, ?_⟩
    change (γ ^ (-k)) ((γ ^ k) x) = x
    rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
  · rintro x y ⟨⟨g, hg⟩, hgx⟩
    change g y = x at hgx
    subst hgx
    let S := Equiv.Perm.SameCycle.setoid π ⊔ Equiv.Perm.SameCycle.setoid γ
    have hstep : ∀ f ∈ Subgroup.closure ({π, γ} : Set (Equiv.Perm α)), ∀ z : α, S.r (f z) z := by
      intro f hf
      induction hf using Subgroup.closure_induction with
      | mem f hf =>
        intro z
        rcases hf with hf | hf
        · rw [hf]
          exact (le_sup_left : Equiv.Perm.SameCycle.setoid π ≤ S) ⟨-1, by simp⟩
        · rw [hf]
          exact (le_sup_right : Equiv.Perm.SameCycle.setoid γ ≤ S) ⟨-1, by simp⟩
      | one => intro z; exact S.refl' z
      | mul f₁ f₂ _ _ ih₁ ih₂ =>
        intro z
        exact S.trans' (ih₁ (f₂ z)) (ih₂ z)
      | inv f _ ih =>
        intro z
        simpa using S.symm' (ih (f⁻¹ z))
    exact hstep g hg y

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The finite partition of `Finset.univ` into the cycle orbits of a permutation `σ`. -/
def permToFinpartition (σ : Equiv.Perm α) : Finpartition (Finset.univ : Finset α) :=
  let _ : DecidableRel (Equiv.Perm.SameCycle.setoid σ).r :=
    inferInstanceAs (DecidableRel σ.SameCycle)
  Finpartition.ofSetoid (Equiv.Perm.SameCycle.setoid σ)

/-- Definitional formula for `permToFinpartition`. -/
theorem permToFinpartition_def (σ : Equiv.Perm α) :
    permToFinpartition σ =
      let _ : DecidableRel (Equiv.Perm.SameCycle.setoid σ).r :=
        inferInstanceAs (DecidableRel σ.SameCycle)
      Finpartition.ofSetoid (Equiv.Perm.SameCycle.setoid σ) :=
  rfl

/-- Two points lie in the same part of `permToFinpartition σ` iff they lie in the same cycle of
`σ`. -/
@[simp, grind =]
theorem mem_part_permToFinpartition_iff (σ : Equiv.Perm α) {x y : α} :
    y ∈ (permToFinpartition σ).part x ↔ σ.SameCycle x y := by
  let _ : DecidableRel (Equiv.Perm.SameCycle.setoid σ).r :=
    inferInstanceAs (DecidableRel σ.SameCycle)
  exact Finpartition.mem_part_ofSetoid_iff_rel

/-- Inverting a permutation does not change its cycle partition. -/
@[simp]
theorem permToFinpartition_inv (σ : Equiv.Perm α) :
    permToFinpartition σ⁻¹ = permToFinpartition σ := by
  refine Finpartition.ext_of_part fun x _ ↦ Finset.ext fun y ↦ ?_
  simp [Equiv.Perm.sameCycle_inv]

/-- Recovering the partition from `P.formPerm` yields `P`. -/
@[simp]
theorem permToFinpartition_formPerm {β : Type*} [Fintype β] [LinearOrder β]
    (P : Finpartition (Finset.univ : Finset β)) :
    permToFinpartition P.formPerm = P := by
  let _ : DecidableRel (Equiv.Perm.SameCycle.setoid P.formPerm).r :=
    inferInstanceAs (DecidableRel P.formPerm.SameCycle)
  exact Finpartition.ofSetoid_sameCycle_formPerm P

private theorem card_parts_ofSetoid_eq_natCard (r : Setoid α) [DecidableRel r.r] :
    (Finpartition.ofSetoid r).parts.card = Nat.card (Quotient r) := by
  let P := Finpartition.ofSetoid r
  have hpart_eq : ∀ a b : α, r.r a b → P.part a = P.part b := fun a b hab ↦
    Finset.ext fun c ↦ by
      simp only [P, Finpartition.mem_part_ofSetoid_iff_rel]
      exact ⟨fun h ↦ r.trans' (r.symm' hab) h, fun h ↦ r.trans' hab h⟩
  let f : Quotient r → P.parts :=
    Quotient.lift (fun a ↦ ⟨P.part a, P.part_mem.2 (Finset.mem_univ a)⟩) fun a b hab ↦
      Subtype.ext (hpart_eq a b hab)
  have hf_bij : Function.Bijective f := by
    refine ⟨fun q₁ q₂ hq ↦ ?_, fun ⟨B, hB⟩ ↦ ?_⟩
    · induction q₁ using Quotient.ind with | _ a =>
      induction q₂ using Quotient.ind with | _ b =>
      apply Quotient.sound
      have hpeq : P.part a = P.part b := congrArg Subtype.val hq
      have hb : b ∈ P.part a := hpeq ▸ P.mem_part (Finset.mem_univ b)
      exact (Finpartition.mem_part_ofSetoid_iff_rel (s := r) (a := a) (b := b)).1 hb
    · obtain ⟨a, ha⟩ := P.nonempty_of_mem_parts hB
      exact ⟨Quotient.mk r a, Subtype.ext (P.part_eq_of_mem hB ha)⟩
  rw [Nat.card_eq_of_bijective f hf_bij, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- The number of blocks of `permToFinpartition σ` equals `TauCeti.orbitCount σ`. -/
@[simp]
theorem card_parts_permToFinpartition (σ : Equiv.Perm α) :
    (permToFinpartition σ).parts.card = TauCeti.orbitCount σ := by
  let _ : DecidableRel (Equiv.Perm.SameCycle.setoid σ).r :=
    inferInstanceAs (DecidableRel σ.SameCycle)
  rw [TauCeti.orbitCount_def]
  exact card_parts_ofSetoid_eq_natCard (Equiv.Perm.SameCycle.setoid σ)

/-- The cycle partition of `σ` is a pairing iff `σ` is a perfect matching. -/
theorem isPairing_permToFinpartition_iff (σ : Equiv.Perm α) :
    (permToFinpartition σ).IsPairing ↔ TauCeti.IsPerfectMatching σ := by
  rw [Finpartition.isPairing_iff_part, TauCeti.isPerfectMatching_iff]
  constructor
  · intro h
    have hcard2 (x : α) : ((permToFinpartition σ).part x).card = 2 := h x (Finset.mem_univ x)
    have hne (x : α) : σ x ≠ x := by
      intro hfix
      have hpart : (permToFinpartition σ).part x = {x} := by
        ext y
        rw [mem_part_permToFinpartition_iff, Finset.mem_singleton, eq_comm]
        exact ⟨fun hy ↦ hy.eq_of_left hfix, fun hy ↦ hy ▸ Equiv.Perm.SameCycle.refl σ x⟩
      have hc := hcard2 x
      rw [hpart, Finset.card_singleton] at hc
      omega
    have hinv (x : α) : σ (σ x) = x := by
      obtain ⟨a, b, hab, hpart⟩ := Finset.card_eq_two.1 (hcard2 x)
      have hx : x ∈ (permToFinpartition σ).part x :=
        (permToFinpartition σ).mem_part (Finset.mem_univ x)
      have hσx : σ x ∈ (permToFinpartition σ).part x :=
        (mem_part_permToFinpartition_iff σ).2 ⟨1, rfl⟩
      have hσ2x : σ (σ x) ∈ (permToFinpartition σ).part x :=
        (mem_part_permToFinpartition_iff σ).2 ⟨2, by simp [sq]⟩
      rw [hpart, Finset.mem_insert, Finset.mem_singleton] at hx hσx hσ2x
      rcases hx with rfl | rfl
      · have hσx_eq : σ x = b := hσx.resolve_left (hne x)
        have h1 : σ (σ x) ≠ b := fun heq ↦ hne (σ x) (heq.trans hσx_eq.symm)
        exact hσ2x.resolve_right h1
      · have hσx_eq : σ x = a := hσx.resolve_right (hne x)
        have h1 : σ (σ x) ≠ a := fun heq ↦ hne (σ x) (heq.trans hσx_eq.symm)
        exact hσ2x.resolve_left h1
    exact ⟨hinv, hne⟩
  · intro hmatch x _
    have hinv : Function.Involutive σ := hmatch.1
    have hpart : (permToFinpartition σ).part x = {x, σ x} := by
      ext y
      rw [mem_part_permToFinpartition_iff, Finset.mem_insert, Finset.mem_singleton,
        hinv.sameCycle_iff x y, eq_comm]
      exact or_congr Iff.rfl
        ⟨fun hy ↦ (hy ▸ hinv y).symm, fun hy ↦ (hy ▸ hinv x).symm⟩
    rw [hpart, Finset.card_pair (hmatch.2 x).symm]

/-- A finite partition `P` of `univ` in a linear order is a pairing iff `P.formPerm` is a
perfect matching. -/
theorem isPerfectMatching_formPerm_iff {β : Type*} [Fintype β] [LinearOrder β]
    (P : Finpartition (Finset.univ : Finset β)) :
    TauCeti.IsPerfectMatching P.formPerm ↔ P.IsPairing := by
  rw [← isPairing_permToFinpartition_iff, permToFinpartition_formPerm]

/-- For a pair partition `P` of `univ`, `P.formPerm` coincides with the involution of
`hP.toPerfectMatching`. -/
theorem formPerm_eq_toPerfectMatching_of_isPairing {β : Type*} [Fintype β]
    [LinearOrder β] {P : Finpartition (Finset.univ : Finset β)} (hP : P.IsPairing) :
    P.formPerm = hP.toPerfectMatching.val := by
  ext x
  have hmem : P.formPerm x ∈ P.part x := P.formPerm_apply_mem_part (Finset.mem_univ x)
  have hne : P.formPerm x ≠ x := by
    rw [ne_eq, P.formPerm_apply_eq_self_iff]
    have h2 := Finpartition.isPairing_iff.1 hP (P.part x) (P.part_mem.2 (Finset.mem_univ x))
    omega
  exact ((hP.toPerfectMatching_apply_eq_iff x (P.formPerm x)).2 ⟨hmem, hne⟩).symm

private theorem finpartitionToSetoid_permToFinpartition (σ : Equiv.Perm α) :
    finpartitionToSetoid (permToFinpartition σ) = Equiv.Perm.SameCycle.setoid σ := by
  ext x y
  rw [finpartitionToSetoid_mem_iff (Finset.mem_univ x) (Finset.mem_univ y),
    mem_part_permToFinpartition_iff]
  rfl

private theorem mem_part_sup_permToFinpartition_iff (π γ : Equiv.Perm α) {x y : α} :
    y ∈ (permToFinpartition π ⊔ permToFinpartition γ).part x ↔
      MulAction.orbitRel (Subgroup.closure {π, γ}) α x y := by
  classical
  rw [sup_eq_ofSetSetoid, Finpartition.mem_part_ofSetSetoid_iff_rel]
  simp only [Finset.mem_univ, true_and]
  rw [finpartitionToSetoid_permToFinpartition, finpartitionToSetoid_permToFinpartition,
    sup_sameCycleSetoid_eq_orbitRel]

/-- The join `permToFinpartition π ⊔ permToFinpartition γ` equals the partition into orbits of the
subgroup generated by `{π, γ}`. -/
theorem sup_permToFinpartition_eq_ofSetoid_orbitRel (π γ : Equiv.Perm α)
    [DecidableRel (MulAction.orbitRel (Subgroup.closure {π, γ}) α).r] :
    permToFinpartition π ⊔ permToFinpartition γ =
      Finpartition.ofSetoid (MulAction.orbitRel (Subgroup.closure {π, γ}) α) := by
  refine Finpartition.ext_of_part fun x _ ↦ Finset.ext fun y ↦ ?_
  rw [mem_part_sup_permToFinpartition_iff, Finpartition.mem_part_ofSetoid_iff_rel]

/-- The number of parts of `permToFinpartition π ⊔ permToFinpartition γ` is the number of orbits of
the subgroup generated by `{π, γ}`. -/
theorem card_parts_sup_permToFinpartition (π γ : Equiv.Perm α) :
    (permToFinpartition π ⊔ permToFinpartition γ).parts.card =
      Nat.card (MulAction.orbitRel.Quotient (Subgroup.closure {π, γ}) α) := by
  classical
  rw [sup_permToFinpartition_eq_ofSetoid_orbitRel,
    card_parts_ofSetoid_eq_natCard (MulAction.orbitRel (Subgroup.closure {π, γ}) α)]

/-- The join `permToFinpartition π ⊔ permToFinpartition γ` is the indiscrete top partition iff the
subgroup generated by `{π, γ}` acts transitively on `α`. -/
theorem sup_permToFinpartition_eq_top_iff (π γ : Equiv.Perm α) :
    permToFinpartition π ⊔ permToFinpartition γ = ⊤ ↔
      MulAction.IsPretransitive (Subgroup.closure {π, γ}) α := by
  constructor
  · intro htop
    refine ⟨fun x y ↦ ?_⟩
    have hym : y ∈ (permToFinpartition π ⊔ permToFinpartition γ).part x := by
      rw [htop, Finpartition.part_top (Finset.mem_univ x)]
      exact Finset.mem_univ y
    obtain ⟨g, hg⟩ := (mem_part_sup_permToFinpartition_iff π γ).1 hym
    refine ⟨g⁻¹, ?_⟩
    change (g⁻¹ : Equiv.Perm α) x = y
    change (g : Equiv.Perm α) y = x at hg
    rw [← hg]
    simp
  · intro htrans
    refine Finpartition.ext_of_part fun x hx ↦ Finset.ext fun y ↦ ?_
    rw [Finpartition.part_top hx, mem_part_sup_permToFinpartition_iff]
    simp only [Finset.mem_univ, iff_true]
    obtain ⟨g, hg⟩ := htrans.exists_smul_eq x y
    refine ⟨g⁻¹, ?_⟩
    change (g⁻¹ : Equiv.Perm α) y = x
    change (g : Equiv.Perm α) x = y at hg
    rw [← hg]
    simp

/-- On a nonempty finite type, `permToFinpartition π ⊔ permToFinpartition γ = ⊤` iff the subgroup
generated by `{π, γ}` has one orbit. -/
theorem sup_permToFinpartition_eq_top_iff_card_orbits [Nonempty α] (π γ : Equiv.Perm α) :
    permToFinpartition π ⊔ permToFinpartition γ = ⊤ ↔
      Nat.card (MulAction.orbitRel.Quotient (Subgroup.closure {π, γ}) α) = 1 := by
  rw [sup_permToFinpartition_eq_top_iff]
  constructor
  · intro h
    exact TauCeti.MulAction.card_orbitRelQuotient_eq_one
  · intro h
    refine ⟨fun x y ↦ ?_⟩
    let _ : Subsingleton (MulAction.orbitRel.Quotient (Subgroup.closure {π, γ}) α) :=
      (Nat.card_eq_one_iff_unique.1 h).1
    have heq : (Quotient.mk'' y : MulAction.orbitRel.Quotient (Subgroup.closure {π, γ}) α) =
        Quotient.mk'' x := Subsingleton.elim _ _
    exact Quotient.exact heq

end PermToFinpartition

/-! ### Definition 4: Non-Crossing Property, Euler Inequality, and Disk Equivalence -/

section Definition4

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem mem_orbitFinset_singleton_iff (σ : Equiv.Perm α) {i j : α} :
    j ∈ Finset.orbitFinset {σ} i ↔ σ.SameCycle i j := by
  rw [Finset.mem_orbitFinset, Finset.coe_singleton, ← Subgroup.zpowers_eq_closure,
    Equiv.Perm.sameCycle_iff_mem_orbit_zpowers]

/-- Executable cycle count on `[Fintype α] [DecidableEq α]`, counting the distinct cycle-orbit
finsets of `σ`. -/
def computedOrbitCount (σ : Equiv.Perm α) : ℕ :=
  ((Finset.univ : Finset α).image (Finset.orbitFinset {σ})).card

/-- `computedOrbitCount σ` agrees with `TauCeti.orbitCount σ`. -/
theorem computedOrbitCount_eq_orbitCount (σ : Equiv.Perm α) :
    computedOrbitCount σ = TauCeti.orbitCount σ := by
  rw [← card_parts_permToFinpartition σ, computedOrbitCount]
  congr 1
  ext B
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, rfl⟩
    have ha : Finset.orbitFinset {σ} a = (permToFinpartition σ).part a := by
      ext b
      rw [mem_orbitFinset_singleton_iff, mem_part_permToFinpartition_iff]
    rw [ha]
    exact (permToFinpartition σ).part_mem.2 (Finset.mem_univ a)
  · intro hB
    obtain ⟨a, ha⟩ := (permToFinpartition σ).nonempty_of_mem_parts hB
    refine ⟨a, ?_⟩
    ext b
    rw [mem_orbitFinset_singleton_iff, ← mem_part_permToFinpartition_iff σ,
      (permToFinpartition σ).part_eq_of_mem hB ha]

/-- **Definition 4**: A permutation `π` of a finite type `α` is **non-crossing with respect to**
`γ` if `permToFinpartition π ⊔ permToFinpartition γ = ⊤` (transitivity of `⟨π, γ⟩`) and the
genus-zero Euler identity `#π + #(π⁻¹ * γ) + #γ = |α| + 2` holds. -/
def IsNoncrossingWrt (π γ : Equiv.Perm α) : Prop :=
  permToFinpartition π ⊔ permToFinpartition γ = ⊤ ∧
    TauCeti.orbitCount π + TauCeti.orbitCount (π⁻¹ * γ) + TauCeti.orbitCount γ =
      Fintype.card α + 2

/-- Definitional equality for `IsNoncrossingWrt`. -/
theorem isNoncrossingWrt_def (π γ : Equiv.Perm α) :
    IsNoncrossingWrt π γ =
      (permToFinpartition π ⊔ permToFinpartition γ = ⊤ ∧
        TauCeti.orbitCount π + TauCeti.orbitCount (π⁻¹ * γ) + TauCeti.orbitCount γ =
          Fintype.card α + 2) :=
  rfl

/-- Characterization of `IsNoncrossingWrt`. -/
@[simp, grind =]
theorem isNoncrossingWrt_iff (π γ : Equiv.Perm α) :
    IsNoncrossingWrt π γ ↔
      permToFinpartition π ⊔ permToFinpartition γ = ⊤ ∧
        TauCeti.orbitCount π + TauCeti.orbitCount (π⁻¹ * γ) + TauCeti.orbitCount γ =
          Fintype.card α + 2 :=
  Iff.rfl

/-- Characterization of `IsNoncrossingWrt` in terms of transitivity of `Subgroup.closure {π, γ}`. -/
theorem isNoncrossingWrt_iff_isPretransitive (π γ : Equiv.Perm α) :
    IsNoncrossingWrt π γ ↔
      MulAction.IsPretransitive (Subgroup.closure {π, γ}) α ∧
        TauCeti.orbitCount π + TauCeti.orbitCount (π⁻¹ * γ) + TauCeti.orbitCount γ =
          Fintype.card α + 2 := by
  rw [isNoncrossingWrt_iff, sup_permToFinpartition_eq_top_iff]

/-- Decidability of `IsNoncrossingWrt` via finite orbit closure. -/
instance instDecidableIsNoncrossingWrt (π γ : Equiv.Perm α) :
    Decidable (IsNoncrossingWrt π γ) :=
  decidable_of_iff
    ((∀ x : α, Finset.orbitFinset {π, γ} x = Finset.univ) ∧
      computedOrbitCount π + computedOrbitCount (π⁻¹ * γ) + computedOrbitCount γ =
        Fintype.card α + 2)
    (by
      rw [isNoncrossingWrt_iff_isPretransitive]
      refine and_congr ?_ ?_
      · have hpair : (({π, γ} : Finset (Equiv.Perm α)) : Set (Equiv.Perm α)) = {π, γ} :=
          Finset.coe_pair
        rw [← hpair]
        exact (Finset.isPretransitive_closure_iff_forall_orbitFinset_eq_univ {π, γ}).symm
      · simp only [computedOrbitCount_eq_orbitCount])

/-- A partition `P` of `Finset.univ` in a linear order is **non-crossing with respect to** a
partition `Q` if `P.formPerm` is non-crossing with respect to `Q.formPerm`. -/
def IsNoncrossingPartitionWrt {β : Type*} [Fintype β] [LinearOrder β]
    (P Q : Finpartition (Finset.univ : Finset β)) : Prop :=
  IsNoncrossingWrt P.formPerm Q.formPerm

/-- Definitional equality for `IsNoncrossingPartitionWrt`. -/
theorem isNoncrossingPartitionWrt_def {β : Type*} [Fintype β] [LinearOrder β]
    (P Q : Finpartition (Finset.univ : Finset β)) :
    IsNoncrossingPartitionWrt P Q = IsNoncrossingWrt P.formPerm Q.formPerm :=
  rfl

/-- Characterization of `IsNoncrossingPartitionWrt`. -/
@[simp, grind =]
theorem isNoncrossingPartitionWrt_iff {β : Type*} [Fintype β] [LinearOrder β]
    (P Q : Finpartition (Finset.univ : Finset β)) :
    IsNoncrossingPartitionWrt P Q ↔ IsNoncrossingWrt P.formPerm Q.formPerm :=
  Iff.rfl

/-- Decidability of `IsNoncrossingPartitionWrt`. -/
instance instDecidableIsNoncrossingPartitionWrt {β : Type*} [Fintype β] [LinearOrder β]
    (P Q : Finpartition (Finset.univ : Finset β)) :
    Decidable (IsNoncrossingPartitionWrt P Q) :=
  inferInstanceAs (Decidable (IsNoncrossingWrt P.formPerm Q.formPerm))

/-- A finite type carrying a non-crossing pair of permutations must be nonempty. -/
theorem IsNoncrossingWrt.nonempty {π γ : Equiv.Perm α} (h : IsNoncrossingWrt π γ) :
    Nonempty α := by
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  have hcard : Fintype.card α = 0 := Fintype.card_eq_zero
  have h1 : TauCeti.orbitCount π = 0 := by rw [TauCeti.orbitCount_def, Nat.card_of_isEmpty]
  have h2 : TauCeti.orbitCount (π⁻¹ * γ) = 0 := by
    rw [TauCeti.orbitCount_def, Nat.card_of_isEmpty]
  have h3 : TauCeti.orbitCount γ = 0 := by rw [TauCeti.orbitCount_def, Nat.card_of_isEmpty]
  have heq : TauCeti.orbitCount π + TauCeti.orbitCount (π⁻¹ * γ) + TauCeti.orbitCount γ =
      Fintype.card α + 2 := h.2
  rw [hcard, h1, h2, h3] at heq
  omega

/-- Transporting both permutations along an equivalence `α ≃ β` preserves and reflects
`IsNoncrossingWrt`. -/
theorem isNoncrossingWrt_permCongr_iff {β : Type*} [Fintype β] [DecidableEq β]
    (e : α ≃ β) (π γ : Equiv.Perm α) :
    IsNoncrossingWrt (e.permCongr π) (e.permCongr γ) ↔ IsNoncrossingWrt π γ := by
  rw [isNoncrossingWrt_iff_isPretransitive, isNoncrossingWrt_iff_isPretransitive]
  have hmul : (e.permCongr π)⁻¹ * e.permCongr γ = e.permCongr (π⁻¹ * γ) := by
    rw [← Equiv.permCongrHom_coe, ← map_inv, ← map_mul]
  have hcard : Fintype.card β = Fintype.card α := (Fintype.card_congr e).symm
  have hcl : Subgroup.map e.permCongrHom.toMonoidHom (Subgroup.closure {π, γ}) =
      Subgroup.closure {e.permCongr π, e.permCongr γ} := by
    rw [MonoidHom.map_closure]
    congr 1
    ext σ
    simp [Equiv.permCongrHom_coe]
  have htrans : MulAction.IsPretransitive (Subgroup.closure {e.permCongr π, e.permCongr γ}) β ↔
      MulAction.IsPretransitive (Subgroup.closure {π, γ}) α := by
    constructor
    · intro h
      refine ⟨fun x₁ x₂ ↦ ?_⟩
      obtain ⟨⟨g, hg⟩, hgx⟩ := h.exists_smul_eq (e x₁) (e x₂)
      rw [← hcl, Subgroup.mem_map] at hg
      obtain ⟨k, hk, rfl⟩ := hg
      refine ⟨⟨k, hk⟩, e.injective ?_⟩
      change e (k x₁) = e x₂
      change (e.permCongrHom.toMonoidHom k) (e x₁) = e x₂ at hgx
      simpa [Equiv.permCongrHom_coe] using hgx
    · intro h
      refine ⟨fun y₁ y₂ ↦ ?_⟩
      obtain ⟨⟨k, hk⟩, hkx⟩ := h.exists_smul_eq (e.symm y₁) (e.symm y₂)
      refine ⟨⟨e.permCongr k, hcl ▸ Subgroup.mem_map_of_mem _ hk⟩, ?_⟩
      change (e.permCongr k) y₁ = y₂
      change k (e.symm y₁) = e.symm y₂ at hkx
      rw [Equiv.permCongr_apply, hkx, e.apply_symm_apply]
  rw [htrans, hmul, hcard, Equiv.orbitCount_permCongr, Equiv.orbitCount_permCongr,
    Equiv.orbitCount_permCongr]

/-- Simultaneous conjugation preserves and reflects `IsNoncrossingWrt`. -/
theorem isNoncrossingWrt_conj_iff (g π γ : Equiv.Perm α) :
    IsNoncrossingWrt (g * π * g⁻¹) (g * γ * g⁻¹) ↔ IsNoncrossingWrt π γ := by
  have hconj (σ : Equiv.Perm α) : g.permCongr σ = g * σ * g⁻¹ := by
    ext x
    simp
  rw [← hconj π, ← hconj γ]
  exact isNoncrossingWrt_permCongr_iff g π γ

end Definition4

/-! ### Remark 4: Hypermap Euler Inequality and Defect Parity -/

section Remark4

private theorem closure_pair_inv_mul_eq {α : Type*} (π γ : Equiv.Perm α) :
    Subgroup.closure ({π, π⁻¹ * γ} : Set (Equiv.Perm α)) = Subgroup.closure {π, γ} := by
  refine le_antisymm ((Subgroup.closure_le _).2 ?_) ((Subgroup.closure_le _).2 ?_)
  · rintro σ (hσ | hσ)
    · rw [hσ]; exact Subgroup.subset_closure (by simp)
    · rw [hσ]; exact mul_mem (inv_mem (Subgroup.subset_closure (by simp)))
        (Subgroup.subset_closure (by simp))
  · rintro σ (hσ | hσ)
    · rw [hσ]; exact Subgroup.subset_closure (by simp)
    · rw [hσ]
      have h : π * (π⁻¹ * γ) = γ := by group
      rw [← h]
      exact mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))

variable {α : Type*} [Fintype α]

/-- **Remark 4 (Hypermap Euler Inequality, `Nat.card` form)**: for any permutations `π, γ` on a
finite type `α`, `#π + #(π⁻¹ * γ) + #γ ≤ |α| + 2 · c`, where `c` is the number of orbits of
`⟨π, γ⟩`. -/
theorem hypermap_euler_ineq_natCard (π γ : Equiv.Perm α) :
    TauCeti.orbitCount π + TauCeti.orbitCount (π⁻¹ * γ) + TauCeti.orbitCount γ ≤
      Fintype.card α + 2 * Nat.card (MulAction.orbitRel.Quotient (Subgroup.closure {π, γ}) α) := by
  have hbound := Equiv.Perm.orbitCount_add_orbitCount_add_orbitCount_mul_le π (π⁻¹ * γ)
  have hmul : TauCeti.orbitCount ((π⁻¹ * γ) * π) = TauCeti.orbitCount γ := by
    rw [TauCeti.orbitCount_mul_comm, mul_inv_cancel_left]
  rw [hmul, closure_pair_inv_mul_eq, Nat.card_eq_fintype_card] at hbound
  exact hbound

/-- **Remark 4 (Hypermap Euler Inequality, `Fintype.card` form)**: for any permutations `π, γ` on
a finite type `α`, `#π + #(π⁻¹ * γ) + #γ ≤ |α| + 2 · Fintype.card (α / ⟨π, γ⟩)`. -/
theorem hypermap_euler_ineq (π γ : Equiv.Perm α)
    [Fintype (MulAction.orbitRel.Quotient (Subgroup.closure {π, γ}) α)] :
    TauCeti.orbitCount π + TauCeti.orbitCount (π⁻¹ * γ) + TauCeti.orbitCount γ ≤
      Fintype.card α +
        2 * Fintype.card (MulAction.orbitRel.Quotient (Subgroup.closure {π, γ}) α) := by
  rw [← Nat.card_eq_fintype_card (α := MulAction.orbitRel.Quotient (Subgroup.closure {π, γ}) α)]
  exact hypermap_euler_ineq_natCard π γ

/-- **Remark 4 (Join-cardinality form)**: `#π + #(π⁻¹ * γ) + #γ ≤ |α| + 2 · #(π ∨ γ)`. -/
theorem orbitCount_add_inv_mul_add_le_card_parts_sup [DecidableEq α]
    (π γ : Equiv.Perm α) :
    TauCeti.orbitCount π + TauCeti.orbitCount (π⁻¹ * γ) + TauCeti.orbitCount γ ≤
      Fintype.card α + 2 * (permToFinpartition π ⊔ permToFinpartition γ).parts.card := by
  rw [card_parts_sup_permToFinpartition]
  exact hypermap_euler_ineq_natCard π γ

/-- **Remark 4 (Parity of Euler defect, `Nat.card` form)**: the defect
`|α| + 2 · c - (#π + #(π⁻¹ * γ) + #γ)` is always even (twice the total genus). -/
theorem even_eulerDefect_natCard (π γ : Equiv.Perm α) :
    Even (Fintype.card α +
      2 * Nat.card (MulAction.orbitRel.Quotient (Subgroup.closure {π, γ}) α) -
      (TauCeti.orbitCount π + TauCeti.orbitCount (π⁻¹ * γ) + TauCeti.orbitCount γ)) := by
  classical
  have hsign : Equiv.Perm.sign π * Equiv.Perm.sign (π⁻¹ * γ) * Equiv.Perm.sign γ = 1 := by
    rw [← Equiv.Perm.sign_mul, mul_inv_cancel_left, ← Equiv.Perm.sign_mul]
    simp [Equiv.Perm.sign_mul]
  rw [Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount,
    Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount,
    Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount, ← pow_add, ← pow_add] at hsign
  obtain ⟨k, hk⟩ := (neg_one_pow_eq_one_iff_even (R := ℤˣ) (by decide)).mp hsign
  have hπ : TauCeti.orbitCount π ≤ Fintype.card α := by
    simpa [Nat.card_eq_fintype_card] using π.orbitCount_le_card
  have hπγ : TauCeti.orbitCount (π⁻¹ * γ) ≤ Fintype.card α := by
    simpa [Nat.card_eq_fintype_card] using (π⁻¹ * γ).orbitCount_le_card
  have hγ : TauCeti.orbitCount γ ≤ Fintype.card α := by
    simpa [Nat.card_eq_fintype_card] using γ.orbitCount_le_card
  have hineq := hypermap_euler_ineq_natCard π γ
  refine ⟨k + Nat.card (MulAction.orbitRel.Quotient (Subgroup.closure {π, γ}) α) -
    Fintype.card α, ?_⟩
  omega

/-- **Remark 4 (Parity of Euler defect, `Fintype.card` form)**: the defect
`|α| + 2 · Fintype.card (α / ⟨π, γ⟩) - (#π + #(π⁻¹ * γ) + #γ)` is even. -/
theorem even_eulerDefect (π γ : Equiv.Perm α)
    [Fintype (MulAction.orbitRel.Quotient (Subgroup.closure {π, γ}) α)] :
    Even (Fintype.card α +
      2 * Fintype.card (MulAction.orbitRel.Quotient (Subgroup.closure {π, γ}) α) -
      (TauCeti.orbitCount π + TauCeti.orbitCount (π⁻¹ * γ) + TauCeti.orbitCount γ)) := by
  rw [← Nat.card_eq_fintype_card (α := MulAction.orbitRel.Quotient (Subgroup.closure {π, γ}) α)]
  exact even_eulerDefect_natCard π γ

end Remark4

/-! ### Remark 3: Disk Non-Crossing Partitions and Chord Diagrams -/

section Remark3

/-- **Remark 3 (Partition form)**: for `n ≠ 0`, a partition `P` of `Fin n` is non-crossing iff
`P.formPerm` is non-crossing with respect to `finRotate n`. -/
theorem isNoncrossing_iff_isNoncrossingWrt {n : ℕ} (hn : n ≠ 0)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    P.IsNoncrossing ↔ IsNoncrossingWrt P.formPerm (finRotate n) := by
  have hrot : TauCeti.orbitCount (finRotate n) = 1 := by
    simp [TauCeti.orbitCount_finRotate, hn]
  have hne : (Finset.univ : Finset (Fin n)) ≠ ∅ :=
    Finset.nonempty_iff_ne_empty.1 ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
  have htop : permToFinpartition (finRotate n) = ⊤ := by
    refine (Finpartition.card_parts_eq_one_iff hne).1 ?_
    rw [card_parts_permToFinpartition, hrot]
  rw [isNoncrossingWrt_iff, htop, sup_top_eq, eq_self, true_and, hrot, Fintype.card_fin]
  have hgeo := TauCeti.NoncrossingPartition.orbitCount_add_orbitCount_inv_mul_finRotate_eq_iff
    hn (σ := P.formPerm)
  constructor
  · intro hP
    have hcount := TauCeti.NoncrossingPartition.orbitCount_formPerm_add_orbitCount_inv_mul_finRotate
      hn ⟨P, hP⟩
    dsimp only at hcount
    omega
  · intro hsum
    obtain ⟨π, hπ⟩ := hgeo.1 (by omega)
    rw [← Finpartition.formPerm_injective hπ]
    exact π.2

/-- **Remark 3 (Partition-to-partition form)**: for `n ≠ 0`, a partition `P` of `Fin n` is
non-crossing iff `IsNoncrossingPartitionWrt P ⊤`. -/
theorem isNoncrossingPartitionWrt_top_iff_isNoncrossing {n : ℕ} (hn : n ≠ 0)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    IsNoncrossingPartitionWrt P (⊤ : Finpartition (Finset.univ : Finset (Fin n))) ↔
      P.IsNoncrossing := by
  rw [isNoncrossingPartitionWrt_iff, Finpartition.formPerm_top_eq_finRotate,
    isNoncrossing_iff_isNoncrossingWrt hn]

/-- **Remark 3 (Matching form)**: for `n ≠ 0` and a perfect matching `π` on `Fin n`,
`IsNoncrossingWrt π (finRotate n)` iff `π.IsNoncrossingMatching`. -/
theorem isNoncrossingWrt_finRotate_iff_isNoncrossingMatching {n : ℕ} (hn : n ≠ 0)
    {π : Equiv.Perm (Fin n)} (hπ : TauCeti.IsPerfectMatching π) :
    IsNoncrossingWrt π (finRotate n) ↔ π.IsNoncrossingMatching := by
  have hrot : TauCeti.orbitCount (finRotate n) = 1 := by
    simp [TauCeti.orbitCount_finRotate, hn]
  have hne : (Finset.univ : Finset (Fin n)) ≠ ∅ :=
    Finset.nonempty_iff_ne_empty.1 ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
  have htop : permToFinpartition (finRotate n) = ⊤ := by
    refine (Finpartition.card_parts_eq_one_iff hne).1 ?_
    rw [card_parts_permToFinpartition, hrot]
  have hinv : π⁻¹ = π :=
    inv_eq_iff_mul_eq_one.mpr (Equiv.ext fun x ↦ by simp [hπ.apply_apply x])
  have hcomm : TauCeti.orbitCount (π⁻¹ * finRotate n) = TauCeti.orbitCount (finRotate n * π) := by
    rw [hinv, TauCeti.orbitCount_mul_comm]
  have : NeZero n := ⟨hn⟩
  rw [isNoncrossingWrt_iff, htop, sup_top_eq, eq_self, true_and, hrot, Fintype.card_fin, hcomm,
    ← hπ.involutive.orbitCount_finRotate_mul_add_orbitCount_eq_iff]
  omega

/-- **Remark 3 (Crossing witness form)**: for `n ≠ 0` and a perfect matching `π` on `Fin n`, `π`
fails to be non-crossing with respect to `finRotate n` iff two chords cross, i.e., there exist
`u < u' < v < v'` with `π u = v` and `π u' = v'`. -/
theorem not_isNoncrossingWrt_finRotate_iff {n : ℕ} (hn : n ≠ 0)
    {π : Equiv.Perm (Fin n)} (hπ : TauCeti.IsPerfectMatching π) :
    ¬ IsNoncrossingWrt π (finRotate n) ↔
      ∃ u u' v v' : Fin n, u < u' ∧ u' < v ∧ v < v' ∧ π u = v ∧ π u' = v' := by
  rw [isNoncrossingWrt_finRotate_iff_isNoncrossingMatching hn hπ,
    Equiv.Perm.not_isNoncrossingMatching_iff]
  constructor
  · rintro ⟨u, u', huu', hu'v, hvv'⟩
    exact ⟨u, u', π u, π u', huu', hu'v, hvv', rfl, rfl⟩
  · rintro ⟨u, u', v, v', huu', hu'v, hvv', rfl, rfl⟩
    exact ⟨u, u', huu', hu'v, hvv'⟩

end Remark3

/-! ### Definition 5: Non-Crossing Sets, `δ`-Symmetry, and Erratum 1 -/

section Definition5

section GenericSets

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `NC(γ)`: the set of permutations of `α` that are non-crossing with respect to `γ`. -/
def ncSet (γ : Equiv.Perm α) : Set (Equiv.Perm α) :=
  {π : Equiv.Perm α | IsNoncrossingWrt π γ}

/-- Membership characterization for `ncSet`. -/
@[simp, grind =]
theorem mem_ncSet_iff {γ π : Equiv.Perm α} : π ∈ ncSet γ ↔ IsNoncrossingWrt π γ :=
  Iff.rfl

/-- `NC₂(γ)`: the set of pairings (perfect matchings) of `α` that are non-crossing with respect
to `γ`. -/
def ncPairingSet (γ : Equiv.Perm α) : Set (Equiv.Perm α) :=
  {π : Equiv.Perm α | IsNoncrossingWrt π γ ∧ TauCeti.IsPerfectMatching π}

/-- Membership characterization for `ncPairingSet`. -/
@[simp, grind =]
theorem mem_ncPairingSet_iff {γ π : Equiv.Perm α} :
    π ∈ ncPairingSet γ ↔ IsNoncrossingWrt π γ ∧ TauCeti.IsPerfectMatching π :=
  Iff.rfl

/-- Every pairing in `ncPairingSet γ` belongs to `ncSet γ`. -/
theorem ncPairingSet_subset_ncSet (γ : Equiv.Perm α) : ncPairingSet γ ⊆ ncSet γ :=
  fun _ h ↦ h.1

end GenericSets

/-- The `δ`-symmetry condition on permutations `π` of `Fin n × Bool` (`±[n]`): no `(-r, r)` is a
2-cycle of `π`, and `tau0 n * π * tau0 n = π⁻¹` (each cycle `(r₁, …, rₛ)` is paired with its
negated reverse `(-rₛ, …, -r₁)`). -/
def IsDeltaSymmetric (n : ℕ) (π : Equiv.Perm (Fin n × Bool)) : Prop :=
  (∀ r : Fin n, ¬ (π (r, true) = (r, false) ∧ π (r, false) = (r, true))) ∧
    tau0 n * π * tau0 n = π⁻¹

/-- Definitional equality for `IsDeltaSymmetric`. -/
theorem isDeltaSymmetric_def (n : ℕ) (π : Equiv.Perm (Fin n × Bool)) :
    IsDeltaSymmetric n π =
      ((∀ r : Fin n, ¬ (π (r, true) = (r, false) ∧ π (r, false) = (r, true))) ∧
        tau0 n * π * tau0 n = π⁻¹) :=
  rfl

/-- Characterization of `IsDeltaSymmetric`. -/
@[simp, grind =]
theorem isDeltaSymmetric_iff (n : ℕ) (π : Equiv.Perm (Fin n × Bool)) :
    IsDeltaSymmetric n π ↔
      (∀ r : Fin n, ¬ (π (r, true) = (r, false) ∧ π (r, false) = (r, true))) ∧
        tau0 n * π * tau0 n = π⁻¹ :=
  Iff.rfl

/-- Decidability of `IsDeltaSymmetric`. -/
instance instDecidableIsDeltaSymmetric (n : ℕ) (π : Equiv.Perm (Fin n × Bool)) :
    Decidable (IsDeltaSymmetric n π) :=
  inferInstanceAs (Decidable
    ((∀ r : Fin n, ¬ (π (r, true) = (r, false) ∧ π (r, false) = (r, true))) ∧
      tau0 n * π * tau0 n = π⁻¹))

/-- Cycle-reversal characterization of `IsDeltaSymmetric`: `tau0 n * π * tau0 n = π⁻¹` holds iff
every step `π x = y` mirrors to `π (tau0 n y) = tau0 n x`. -/
theorem isDeltaSymmetric_iff_cycle_rev (n : ℕ) (π : Equiv.Perm (Fin n × Bool)) :
    IsDeltaSymmetric n π ↔
      (∀ r : Fin n, ¬ (π (r, true) = (r, false) ∧ π (r, false) = (r, true))) ∧
        ∀ x y, π x = y → π (tau0 n y) = tau0 n x := by
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h x y hxy
    subst hxy
    have hx := DFunLike.congr_fun h (π x)
    change tau0 n (π (tau0 n (π x))) = π⁻¹ (π x) at hx
    have hinv : π⁻¹ (π x) = x := by simp
    rw [hinv] at hx
    have htau := congrArg (tau0 n) hx
    rwa [tau0_involutive n] at htau
  · intro h
    ext1 y
    have hxy := h (π⁻¹ y) y (π.apply_symm_apply y)
    have htau := congrArg (tau0 n) hxy
    rw [tau0_involutive n (π⁻¹ y)] at htau
    exact htau

/-- Under `IsDeltaSymmetric n π`, `tau0 n * π` is an involution. -/
theorem IsDeltaSymmetric.involutive_tau0_mul {n : ℕ} {π : Equiv.Perm (Fin n × Bool)}
    (hπ : IsDeltaSymmetric n π) : Function.Involutive (tau0 n * π) := by
  intro x
  have hsq : (tau0 n * π) * (tau0 n * π) = 1 := by
    calc
      (tau0 n * π) * (tau0 n * π) = (tau0 n * π * tau0 n) * π := by group
      _ = π⁻¹ * π := by rw [hπ.2]
      _ = 1 := inv_mul_cancel π
  simpa using DFunLike.congr_fun hsq x

/-- Under `IsDeltaSymmetric n π`, `π * tau0 n` is an involution. -/
theorem IsDeltaSymmetric.involutive_mul_tau0 {n : ℕ} {π : Equiv.Perm (Fin n × Bool)}
    (hπ : IsDeltaSymmetric n π) : Function.Involutive (π * tau0 n) := by
  intro x
  have hsq : (π * tau0 n) * (π * tau0 n) = 1 := by
    calc
      (π * tau0 n) * (π * tau0 n) = π * (tau0 n * π * tau0 n) := by group
      _ = π * π⁻¹ := by rw [hπ.2]
      _ = 1 := mul_inv_cancel π
  simpa using DFunLike.congr_fun hsq x

/-- If `π` is an involution satisfying `IsDeltaSymmetric n π`, then `tau0 n * π` has no fixed
points. (This fails for general non-involutive permutations; see
`exists_ncSymAnnular_fixpoint_tau0_mul`.) -/
theorem IsDeltaSymmetric.no_fixpoint_tau0_mul {n : ℕ} {π : Equiv.Perm (Fin n × Bool)}
    (hπ : IsDeltaSymmetric n π) (hinv : Function.Involutive π) (x : Fin n × Bool) :
    (tau0 n * π) x ≠ x := by
  intro hfix
  rw [Equiv.Perm.mul_apply] at hfix
  have hpx : π x = tau0 n x := by
    have h := congrArg (tau0 n) hfix
    simpa [tau0_involutive n _] using h
  have hp2 : π (tau0 n x) = x := by rw [← hpx, hinv x]
  rcases x with ⟨r, b⟩
  cases b
  · exact hπ.1 r ⟨by simpa using hp2, by simpa using hpx⟩
  · exact hπ.1 r ⟨by simpa using hpx, by simpa using hp2⟩

/-- For any permutation `π` with `∀ x, π x ≠ tau0 n x`, `tau0 n * π` is fixed-point-free. -/
theorem no_fixpoint_tau0_mul_of_forall_ne {n : ℕ} {π : Equiv.Perm (Fin n × Bool)}
    (hne : ∀ x, π x ≠ tau0 n x) (x : Fin n × Bool) :
    (tau0 n * π) x ≠ x := by
  intro hfix
  rw [Equiv.Perm.mul_apply] at hfix
  apply hne x
  have h := congrArg (tau0 n) hfix
  simpa [tau0_involutive n _] using h

/-- If `π` is a perfect matching satisfying `IsDeltaSymmetric n π`, then `π * tau0 n` is a
perfect matching (and `π * tau0 n = tau0 n * π`). -/
theorem IsDeltaSymmetric.mul_tau0_isPerfectMatching {n : ℕ} {π : Equiv.Perm (Fin n × Bool)}
    (hπ : IsDeltaSymmetric n π) (hmatch : TauCeti.IsPerfectMatching π) :
    TauCeti.IsPerfectMatching (π * tau0 n) := by
  have hcomm : π * tau0 n = tau0 n * π := by
    have hinv : π⁻¹ = π :=
      inv_eq_iff_mul_eq_one.mpr (Equiv.ext fun x ↦ by simp [hmatch.apply_apply x])
    have h2 := hπ.2
    rw [hinv] at h2
    calc
      π * tau0 n = (tau0 n * π * tau0 n) * tau0 n := by rw [h2]
      _ = tau0 n * π * (tau0 n * tau0 n) := by group
      _ = tau0 n * π := by rw [tau0_mul_self, mul_one]
  refine TauCeti.isPerfectMatching_iff.2 ⟨hπ.involutive_mul_tau0, fun x ↦ ?_⟩
  rw [hcomm]
  exact hπ.no_fixpoint_tau0_mul hmatch.involutive x

/-- If `π` is a perfect matching satisfying `IsDeltaSymmetric n π`, then `tau0 n * π` is a
perfect matching. -/
theorem IsDeltaSymmetric.tau0_mul_isPerfectMatching {n : ℕ} {π : Equiv.Perm (Fin n × Bool)}
    (hπ : IsDeltaSymmetric n π) (hmatch : TauCeti.IsPerfectMatching π) :
    TauCeti.IsPerfectMatching (tau0 n * π) :=
  TauCeti.isPerfectMatching_iff.2
    ⟨hπ.involutive_tau0_mul, hπ.no_fixpoint_tau0_mul hmatch.involutive⟩

/-- The canonical annular permutation `tildeOne n` is `δ`-symmetric. -/
theorem isDeltaSymmetric_tildeOne (n : ℕ) : IsDeltaSymmetric n (tildeOne n) := by
  refine ⟨fun r ⟨h, _⟩ ↦ ?_, tau0_mul_tildeOne_mul_tau0 n⟩
  have hsnd := congrArg Prod.snd h
  simp at hsnd

/-- `NC^δ(γ̃)`: permutations in `NC(γ̃)` satisfying `IsDeltaSymmetric n π`. -/
def ncDeltaSet (n : ℕ) (γ : Equiv.Perm (Fin n × Bool)) : Set (Equiv.Perm (Fin n × Bool)) :=
  {π : Equiv.Perm (Fin n × Bool) | IsNoncrossingWrt π γ ∧ IsDeltaSymmetric n π}

/-- Membership characterization for `ncDeltaSet`. -/
@[simp, grind =]
theorem mem_ncDeltaSet_iff {n : ℕ} {γ π : Equiv.Perm (Fin n × Bool)} :
    π ∈ ncDeltaSet n γ ↔ IsNoncrossingWrt π γ ∧ IsDeltaSymmetric n π :=
  Iff.rfl

/-- `NC₂^δ(γ̃)`: pairings in `NC^δ(γ̃)`. -/
def ncDeltaPairingSet (n : ℕ) (γ : Equiv.Perm (Fin n × Bool)) : Set (Equiv.Perm (Fin n × Bool)) :=
  {π : Equiv.Perm (Fin n × Bool) |
    π ∈ ncDeltaSet n γ ∧ TauCeti.IsPerfectMatching π}

/-- Membership characterization for `ncDeltaPairingSet`. -/
@[simp, grind =]
theorem mem_ncDeltaPairingSet_iff {n : ℕ} {γ π : Equiv.Perm (Fin n × Bool)} :
    π ∈ ncDeltaPairingSet n γ ↔
      IsNoncrossingWrt π γ ∧ IsDeltaSymmetric n π ∧ TauCeti.IsPerfectMatching π := by
  simp [ncDeltaPairingSet, and_assoc]

/-- `NC(n)`: non-crossing disk permutations of `Fin n`. -/
def ncDisk (n : ℕ) : Set (Equiv.Perm (Fin n)) :=
  ncSet (finRotate n)

/-- Membership characterization for `ncDisk`. -/
@[simp, grind =]
theorem mem_ncDisk_iff {n : ℕ} {π : Equiv.Perm (Fin n)} :
    π ∈ ncDisk n ↔ IsNoncrossingWrt π (finRotate n) :=
  Iff.rfl

/-- `NC₂(n)`: non-crossing disk pairings of `Fin n`. -/
def ncPairingDisk (n : ℕ) : Set (Equiv.Perm (Fin n)) :=
  ncPairingSet (finRotate n)

/-- Membership characterization for `ncPairingDisk`. -/
@[simp, grind =]
theorem mem_ncPairingDisk_iff {n : ℕ} {π : Equiv.Perm (Fin n)} :
    π ∈ ncPairingDisk n ↔ IsNoncrossingWrt π (finRotate n) ∧ TauCeti.IsPerfectMatching π :=
  Iff.rfl

/-- `NC^δ(n, -n)`: symmetric non-crossing annular permutations of `±[n]`, defined as
`ncDeltaSet n (tildeOne n)` (with `IsDeltaSymmetric n π`). -/
def ncSymAnnular (n : ℕ) : Set (Equiv.Perm (Fin n × Bool)) :=
  ncDeltaSet n (tildeOne n)

/-- Membership characterization for `ncSymAnnular`. -/
@[simp, grind =]
theorem mem_ncSymAnnular_iff {n : ℕ} {π : Equiv.Perm (Fin n × Bool)} :
    π ∈ ncSymAnnular n ↔ IsNoncrossingWrt π (tildeOne n) ∧ IsDeltaSymmetric n π :=
  Iff.rfl

/-- `NC₂^δ(n, -n)`: symmetric non-crossing annular pairings of `±[n]`. -/
def ncPairingSymAnnular (n : ℕ) : Set (Equiv.Perm (Fin n × Bool)) :=
  ncDeltaPairingSet n (tildeOne n)

/-- Membership characterization for `ncPairingSymAnnular`. -/
@[simp, grind =]
theorem mem_ncPairingSymAnnular_iff {n : ℕ} {π : Equiv.Perm (Fin n × Bool)} :
    π ∈ ncPairingSymAnnular n ↔
      IsNoncrossingWrt π (tildeOne n) ∧ IsDeltaSymmetric n π ∧ TauCeti.IsPerfectMatching π :=
  mem_ncDeltaPairingSet_iff

/-- On `±[2]`, the 4-cycle `(1, -1, -2, 2)` belongs to `ncSymAnnular 2` (so it satisfies
`IsDeltaSymmetric 2`), yet `tau0 2 * π` has a fixed point at `(0, true)`. -/
theorem exists_ncSymAnnular_fixpoint_tau0_mul :
    ∃ π ∈ ncSymAnnular 2, ∃ x : Fin 2 × Bool, (tau0 2 * π) x = x := by
  let π : Equiv.Perm (Fin 2 × Bool) :=
    List.formPerm [(0, true), (0, false), (1, false), (1, true)]
  refine ⟨π, ⟨?_, ?_⟩, (0, true), by decide⟩
  · decide
  · decide

/-- Erratum 1 separation witness `(1, -1)(2, -2) = tau0 2` on `Fin 2 × Bool`. -/
def erratum1Witness : Equiv.Perm (Fin 2 × Bool) :=
  Equiv.swap (0, true) (0, false) * Equiv.swap (1, true) (1, false)

/-- `erratum1Witness` belongs to `ncPairingSet (tildeOne 2)` (`NC₂(1̃₂)`). -/
theorem erratum1Witness_mem_ncPairingSet :
    erratum1Witness ∈ ncPairingSet (tildeOne 2) := by
  rw [mem_ncPairingSet_iff]
  exact ⟨by decide, by decide⟩

/-- `erratum1Witness` does not belong to `ncPairingSymAnnular 2` because it violates
`IsDeltaSymmetric 2` (containing the 2-cycle `(-1, 1)`). -/
theorem erratum1Witness_notMem_ncPairingSymAnnular :
    erratum1Witness ∉ ncPairingSymAnnular 2 := by
  rw [mem_ncPairingSymAnnular_iff]
  intro h
  exact absurd h.2.1 (by decide)

/-- `erratum1Witness` equals `tau0 2`. -/
theorem erratum1Witness_eq_tau0 : erratum1Witness = tau0 2 := by
  decide

/-- Multiplying `erratum1Witness` by `tau0 2` yields the identity permutation `1`, so it does not
correspond to a fixed-point-free involution. -/
theorem erratum1Witness_mul_tau0 : erratum1Witness * tau0 2 = 1 := by
  decide

end Definition5

/-! ### Example 1: Non-Crossing Disk, Annular, and Symmetric Annular Pairings -/

section Examples

/-- Example 1a: the disk pairing `(1, 2)(3, 6)(4, 5)` on `[6]` (0-based `(0, 1)(2, 5)(3, 4)`). -/
def ex1a : Equiv.Perm (Fin 6) :=
  Equiv.swap 0 1 * Equiv.swap 2 5 * Equiv.swap 3 4

/-- `ex1a` belongs to `ncPairingDisk 6`. -/
theorem ex1a_mem_ncPairingDisk : ex1a ∈ ncPairingDisk 6 := by
  rw [mem_ncPairingDisk_iff]
  exact ⟨by decide, by decide⟩

/-- Reference permutation `γ₈ = (1, 2, 3, 4)(5, 6, 7, 8)` on `[8]` (0-based
`(0, 1, 2, 3)(4, 5, 6, 7)`). -/
def ex1bGamma : Equiv.Perm (Fin 8) :=
  List.formPerm [0, 1, 2, 3] * List.formPerm [4, 5, 6, 7]

/-- Example 1b: the annular pairing `(1, 8)(2, 3)(4, 5)(6, 7)` on `[8]` (0-based
`(0, 7)(1, 2)(3, 4)(5, 6)`). -/
def ex1b : Equiv.Perm (Fin 8) :=
  Equiv.swap 0 7 * Equiv.swap 1 2 * Equiv.swap 3 4 * Equiv.swap 5 6

/-- `ex1b` belongs to `ncPairingSet ex1bGamma`. -/
theorem ex1b_mem_ncPairingSet : ex1b ∈ ncPairingSet ex1bGamma := by
  rw [mem_ncPairingSet_iff]
  exact ⟨by decide, by decide⟩

/-- Example 1c (Fig. 3 right): the symmetric annular pairing `(1, -4)(4, -1)(2, 3)(-2, -3)` on
`±[4]` (0-based `((0, true), (3, false))((3, true), (0, false))((1, true), (2, true))
((1, false), (2, false))`). -/
def ex1c : Equiv.Perm (Fin 4 × Bool) :=
  Equiv.swap (0, true) (3, false) * Equiv.swap (3, true) (0, false) *
    Equiv.swap (1, true) (2, true) * Equiv.swap (1, false) (2, false)

/-- `ex1c` belongs to `ncPairingSymAnnular 4`. -/
theorem ex1c_mem_ncPairingSymAnnular : ex1c ∈ ncPairingSymAnnular 4 := by
  rw [mem_ncPairingSymAnnular_iff]
  exact ⟨by decide, by decide, by decide⟩

end Examples

end Papers.arxiv_2510_22308
