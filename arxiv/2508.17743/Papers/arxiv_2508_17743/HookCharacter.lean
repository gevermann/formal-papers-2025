module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangshuai Dong, Tingzeng Wu, HongJian Lai,
   "Hook immanantal equalities for linear combination matrices of (di)graphs and their
   applications", arXiv:2508.17743v1, https://arxiv.org/abs/2508.17743v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.RimHookRemoval
public import PaperLib.RepresentationTheory.Symmetric.TensorStandard
public import PaperLib.RepresentationTheory.SymmetricGroup.Immanant
public import TauCeti.RepresentationTheory.Symmetric.Specht.MurnaghanNakayama
public import TauCeti.RepresentationTheory.Symmetric.Specht.SignTranspose

import Mathlib.Tactic.Ring

/-!
# Hook Characters and the Murnaghan–Nakayama Hook Recursion

This module develops integer Specht characters and extended hook characters
$\chi_{(k, 1^{n-k})}(\sigma)$ for permutations on arbitrary finite vertex types $V$, together
with the Murnaghan–Nakayama cycle-removal recursion across all cycle lengths $r \ge 1$ and all
integer indices $k \in \mathbb{Z}$.

## Main declarations

- **Permutation Specht characters on finite types**: `permSpechtChar`, `permSpechtChar_def`,
  `permSpechtChar_eq_spechtChar_permCongr`, `permSpechtChar_inv`, `permSpechtChar_conj`,
  `permSpechtChar_fin`, `permSpechtChar_indiscrete`, `permSpechtChar_ones`,
  `permSpechtChar_conjugate`, `permSpechtChar_singletonSecondRow`, and
  `permSpechtChar_eq_sum_rimHook`.
- **Extended integer-indexed hook characters and recursion**: `hookChar`, `hookChar_def`,
  `hookChar_isEmpty`, `hookChar_of_lt_one`, `hookChar_of_card_lt`, `hookChar_one`,
  `hookChar_card`, `hookChar_inv`, `hookChar_conj`, `hookChar_permCongr`, `hookChar_two`, and
  `hookChar_eq_add_of_partition_parts`.

## Source correspondence

Corresponds to the symmetric-group character preliminaries of `arXiv:2508.17743v1`:
- Section 1 & Section 2 (`\label{lem2.1}`, `\label{equ2.1.1}`–`\label{equ2.1.3}`):
  `permSpechtChar`, `permSpechtChar_eq_sum_rimHook`, `hookChar`, `hookChar_one`, `hookChar_card`,
  `hookChar_two`, and `hookChar_eq_add_of_partition_parts` under standard Lean axioms.

## Formalization Notes

None.
-/

public section

open scoped BigOperators
open PaperLib

namespace Papers.arxiv_2508_17743

section PermSpechtChar

variable {V : Type*} [Fintype V]

/-- Integer Specht character $\chi^\mu(\sigma)$ lifted to permutations on any finite vertex type
$V$ via `Fintype.equivFin V` (independent of the chosen equivalence). -/
noncomputable def permSpechtChar (μ : (Fintype.card V).Partition) (σ : Equiv.Perm V) : ℤ :=
  TauCeti.spechtChar μ ((Fintype.equivFin V).permCongrHom σ)

/-- Definitional unfolding of `permSpechtChar`. -/
theorem permSpechtChar_def (μ : (Fintype.card V).Partition) (σ : Equiv.Perm V) :
    permSpechtChar μ σ = TauCeti.spechtChar μ ((Fintype.equivFin V).permCongrHom σ) := by
  rfl

private theorem spechtChar_equivCast {a b : ℕ} (h : a = b) (p : a.Partition)
    (σ : Equiv.Perm (Fin a)) :
    TauCeti.spechtChar (Equiv.cast (congrArg Nat.Partition h) p) ((finCongr h).permCongrHom σ) =
      TauCeti.spechtChar p σ := by
  subst h
  rfl

/-- `permSpechtChar` is independent of the chosen equivalence `e : V ≃ Fin (Fintype.card V)`. -/
theorem permSpechtChar_eq_spechtChar_permCongr (μ : (Fintype.card V).Partition)
    (σ : Equiv.Perm V) (e : V ≃ Fin (Fintype.card V)) :
    permSpechtChar μ σ = TauCeti.spechtChar μ (e.permCongrHom σ) := by
  classical
  rw [permSpechtChar_def]
  refine TauCeti.spechtChar_eq_of_partition_eq μ (Nat.Partition.ext ?_)
  simp [Equiv.permCongrHom_coe, Equiv.Perm.parts_partition_permCongr]

/-- Inversion invariance of `permSpechtChar`. -/
@[simp, grind =]
theorem permSpechtChar_inv (μ : (Fintype.card V).Partition) (σ : Equiv.Perm V) :
    permSpechtChar μ σ⁻¹ = permSpechtChar μ σ := by
  rw [permSpechtChar_def, map_inv, TauCeti.spechtChar_inv, ← permSpechtChar_def]

/-- Conjugacy invariance of `permSpechtChar`. -/
@[simp, grind =]
theorem permSpechtChar_conj (μ : (Fintype.card V).Partition) (σ τ : Equiv.Perm V) :
    permSpechtChar μ (τ * σ * τ⁻¹) = permSpechtChar μ σ := by
  rw [permSpechtChar_def, map_mul, map_mul, map_inv, TauCeti.spechtChar_conj,
    ← permSpechtChar_def]

/-- On `V = Fin n`, `permSpechtChar` coincides with `TauCeti.spechtChar`. -/
@[simp]
theorem permSpechtChar_fin {n : ℕ} (μ : n.Partition) (σ : Equiv.Perm (Fin n)) :
    permSpechtChar (V := Fin n) (cast (congrArg Nat.Partition (Fintype.card_fin n).symm) μ)
        σ = TauCeti.spechtChar μ σ := by
  rw [permSpechtChar_eq_spechtChar_permCongr _ σ (finCongr (Fintype.card_fin n).symm)]
  exact spechtChar_equivCast (Fintype.card_fin n).symm μ σ

/-- The Specht character of the trivial one-row partition `(n)` is identically `1`. -/
@[simp]
theorem permSpechtChar_indiscrete (σ : Equiv.Perm V) :
    permSpechtChar (Nat.Partition.indiscrete (Fintype.card V)) σ = 1 := by
  rw [permSpechtChar_def, TauCeti.spechtChar_indiscrete]

/-- The Specht character of the one-column partition `(1^n)` is the permutation sign. -/
@[simp]
theorem permSpechtChar_ones [DecidableEq V] (σ : Equiv.Perm V) :
    permSpechtChar (TauCeti.Nat.Partition.ones (Fintype.card V)) σ = (Equiv.Perm.sign σ : ℤ) := by
  rw [permSpechtChar_def, TauCeti.spechtChar_ones, Equiv.permCongrHom_coe,
    Equiv.Perm.sign_permCongr]

/-- The Specht character of the conjugate partition twists by the sign character. -/
theorem permSpechtChar_conjugate [DecidableEq V] (μ : (Fintype.card V).Partition)
    (σ : Equiv.Perm V) :
    permSpechtChar μ.conjugate σ = (Equiv.Perm.sign σ : ℤ) * permSpechtChar μ σ := by
  rw [permSpechtChar_def, TauCeti.spechtChar_conjugate, Equiv.permCongrHom_coe,
    Equiv.Perm.sign_permCongr, ← Equiv.permCongrHom_coe, ← permSpechtChar_def]

/-- The Specht character of `(m + 1, 1)` equals the number of fixed points minus `1`. -/
theorem permSpechtChar_singletonSecondRow {m : ℕ} (hcard : Fintype.card V = m + 2)
    [DecidableEq V] (σ : Equiv.Perm V) :
    permSpechtChar
        (Equiv.cast (congrArg Nat.Partition hcard.symm)
          (TauCeti.Nat.Partition.singletonSecondRow m)) σ =
      ((Finset.univ.filter fun x : V ↦ σ x = x).card : ℤ) - 1 := by
  let e : V ≃ Fin (m + 2) := (Fintype.equivFin V).trans (finCongr hcard)
  have heq : permSpechtChar
      (Equiv.cast (congrArg Nat.Partition hcard.symm)
        (TauCeti.Nat.Partition.singletonSecondRow m)) σ =
      TauCeti.spechtChar (TauCeti.Nat.Partition.singletonSecondRow m) (e.permCongrHom σ) := by
    rw [permSpechtChar_eq_spechtChar_permCongr _ σ (e.trans (finCongr hcard.symm))]
    have hcomp : (e.trans (finCongr hcard.symm)).permCongrHom σ =
        (finCongr hcard.symm).permCongrHom (e.permCongrHom σ) := by
      ext i; simp [Equiv.permCongrHom_coe, Equiv.permCongr_apply]
    rw [hcomp]
    exact spechtChar_equivCast hcard.symm (TauCeti.Nat.Partition.singletonSecondRow m)
      (e.permCongrHom σ)
  rw [heq, TauCeti.spechtChar_singletonSecondRow]
  congr 2
  refine Finset.card_bij (fun y _ ↦ e.symm y) ?_ (fun _ _ _ _ h ↦ e.symm.injective h) ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    have hy' : e (σ (e.symm y)) = e (e.symm y) := by
      simpa [Equiv.permCongrHom_coe, Equiv.permCongr_apply] using hy
    exact e.injective hy'
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨e x, by simp [Equiv.permCongrHom_coe, Equiv.permCongr_apply, hx],
      e.symm_apply_apply x⟩

/-- Computable decidability of `YoungDiagram.IsRimHook` via finite cell sets. -/
local instance instDecidableIsRimHook (μ ν : YoungDiagram) : Decidable (μ.IsRimHook ν) :=
  decidable_of_iff (ν.cells ∈ μ.rimHookSubdiagrams.image YoungDiagram.cells) <| by
    rw [Finset.mem_image]
    exact ⟨fun ⟨d, hd, heq⟩ ↦
        YoungDiagram.ext heq.symm ▸ YoungDiagram.mem_rimHookSubdiagrams.mp hd,
      fun h ↦ ⟨ν, YoungDiagram.mem_rimHookSubdiagrams.mpr h, rfl⟩⟩

/-- **Murnaghan–Nakayama rule** for `permSpechtChar` on arbitrary finite types `V` and `W`: if
removing a cycle of length `r` from `σ : Equiv.Perm V` yields `σ' : Equiv.Perm W`, then
`permSpechtChar μ σ` equals the signed sum over rim hooks of `YoungDiagram.ofPartition μ` of
height-weighted `permSpechtChar τ σ'`. -/
theorem permSpechtChar_eq_sum_rimHook {W : Type*} [Fintype W] [DecidableEq V] [DecidableEq W]
    {r : ℕ} (μ : (Fintype.card V).Partition) (σ : Equiv.Perm V) (σ' : Equiv.Perm W)
    (hσ : σ.partition.parts = r ::ₘ σ'.partition.parts) :
    permSpechtChar μ σ =
      ∑ τ ∈ Finset.univ.filter (fun τ : (Fintype.card W).Partition ↦
          (YoungDiagram.ofPartition μ).IsRimHook (YoungDiagram.ofPartition τ)),
        (-1 : ℤ) ^ (YoungDiagram.ofPartition μ).rimHookHeight (YoungDiagram.ofPartition τ) *
          permSpechtChar τ σ' := by
  simp only [permSpechtChar_def]
  have hparts : ((Fintype.equivFin V).permCongrHom σ).partition.parts =
      r ::ₘ ((Fintype.equivFin W).permCongrHom σ').partition.parts := by
    simpa [Equiv.permCongrHom_coe, Equiv.Perm.parts_partition_permCongr] using hσ
  refine (TauCeti.spechtChar_eq_sum_rimHook μ ((Fintype.equivFin V).permCongrHom σ)
    ((Fintype.equivFin W).permCongrHom σ') hparts).trans (Finset.sum_congr ?_ fun _ _ ↦ rfl)
  ext τ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

end PermSpechtChar

section HookChar

/-- Extended integer-indexed hook character $\chi_{(k, 1^{n-k})}(\sigma)$ for $k \in \mathbb{Z}$:
for $n \ge 1$ and $1 \le k \le n$ it evaluates `permSpechtChar` at
`Nat.Partition.hookPartition n (n - k)`; for $n \ge 1$ with $k < 1$ or $k > n$ it is `0`; and for
$n = 0$ it is `Int.negOnePow k` when $k \le 0$ and `0` when $k > 0$, preserving the
Murnaghan–Nakayama recursion down to empty minors. -/
noncomputable def hookChar {V : Type*} [Fintype V] (σ : Equiv.Perm V) (k : ℤ) : ℤ :=
  if Fintype.card V = 0 then
    if k ≤ 0 then (Int.negOnePow k : ℤ) else 0
  else if 1 ≤ k ∧ k ≤ Fintype.card V then
    permSpechtChar (Nat.Partition.hookPartition (Fintype.card V) (Fintype.card V - k.toNat)) σ
  else 0

/-- Definitional unfolding of `hookChar`. -/
theorem hookChar_def {V : Type*} [Fintype V] (σ : Equiv.Perm V) (k : ℤ) :
    hookChar σ k =
      if Fintype.card V = 0 then
        if k ≤ 0 then (Int.negOnePow k : ℤ) else 0
      else if 1 ≤ k ∧ k ≤ Fintype.card V then
        permSpechtChar (Nat.Partition.hookPartition (Fintype.card V) (Fintype.card V - k.toNat)) σ
      else 0 := by
  rfl

/-- Evaluation of `hookChar` on an empty vertex type. -/
@[simp]
theorem hookChar_isEmpty {V : Type*} [Fintype V] [IsEmpty V] (σ : Equiv.Perm V) (k : ℤ) :
    hookChar σ k = if k ≤ 0 then (Int.negOnePow k : ℤ) else 0 := by
  rw [hookChar_def, ite_eq_left_of_eq_true _ _ (eq_true Fintype.card_eq_zero)]

/-- On a nonempty vertex type, `hookChar` vanishes for `k < 1`. -/
@[simp]
theorem hookChar_of_lt_one {V : Type*} [Fintype V] [Nonempty V] {k : ℤ} (hk : k < 1)
    (σ : Equiv.Perm V) : hookChar σ k = 0 := by
  rw [hookChar_def, ite_eq_right_of_eq_false _ _ (eq_false Fintype.card_ne_zero),
    ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

/-- On a nonempty vertex type, `hookChar` vanishes for `Fintype.card V < k`. -/
@[simp]
theorem hookChar_of_card_lt {V : Type*} [Fintype V] [Nonempty V] {k : ℤ}
    (hk : (Fintype.card V : ℤ) < k) (σ : Equiv.Perm V) : hookChar σ k = 0 := by
  rw [hookChar_def, ite_eq_right_of_eq_false _ _ (eq_false Fintype.card_ne_zero),
    ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

/-- On a nonempty vertex type, `hookChar` at `k = 1` equals `Equiv.Perm.sign σ`. -/
@[simp]
theorem hookChar_one {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V] (σ : Equiv.Perm V) :
    hookChar σ 1 = (Equiv.Perm.sign σ : ℤ) := by
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  rw [hookChar_def, ite_eq_right_of_eq_false _ _ (eq_false Fintype.card_ne_zero),
    ite_eq_left_of_eq_true _ _ (eq_true ⟨le_rfl, by omega⟩)]
  simp [Nat.Partition.hookPartition_sub_one hpos]

/-- On a nonempty vertex type, `hookChar` at `k = Fintype.card V` equals `1`. -/
@[simp]
theorem hookChar_card {V : Type*} [Fintype V] [Nonempty V] (σ : Equiv.Perm V) :
    hookChar σ (Fintype.card V) = 1 := by
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  rw [hookChar_def, ite_eq_right_of_eq_false _ _ (eq_false Fintype.card_ne_zero),
    ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, le_rfl⟩)]
  simp [Nat.Partition.hookPartition_zero hpos]

/-- Inversion invariance of `hookChar`. -/
@[simp, grind =]
theorem hookChar_inv {V : Type*} [Fintype V] (σ : Equiv.Perm V) (k : ℤ) :
    hookChar σ⁻¹ k = hookChar σ k := by
  rw [hookChar_def, hookChar_def]
  split_ifs <;> simp

/-- Conjugacy invariance of `hookChar`. -/
@[simp, grind =]
theorem hookChar_conj {V : Type*} [Fintype V] (σ τ : Equiv.Perm V) (k : ℤ) :
    hookChar (τ * σ * τ⁻¹) k = hookChar σ k := by
  rw [hookChar_def, hookChar_def]
  split_ifs <;> simp

private theorem hookPartition_equivCast {a b : ℕ} (h : a = b) (i : ℕ) :
    Equiv.cast (congrArg Nat.Partition h) (Nat.Partition.hookPartition a i) =
      Nat.Partition.hookPartition b i := by
  subst h
  rfl

/-- Transporting `hookChar` along an equivalence `e : V ≃ W` leaves its value unchanged. -/
@[simp, grind =]
theorem hookChar_permCongr {V W : Type*} [Fintype V] [Fintype W] (e : V ≃ W)
    (σ : Equiv.Perm V) (k : ℤ) :
    hookChar (e.permCongr σ) k = hookChar σ k := by
  have hcard : Fintype.card W = Fintype.card V := Fintype.card_congr e.symm
  rw [hookChar_def, hookChar_def]
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (hcard.trans h0)),
      ite_eq_left_of_eq_true _ _ (eq_true h0)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega : Fintype.card W ≠ 0)),
      ite_eq_right_of_eq_false _ _ (eq_false (by omega : Fintype.card V ≠ 0))]
    by_cases hk : 1 ≤ k ∧ k ≤ Fintype.card V
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega : 1 ≤ k ∧ k ≤ Fintype.card W)),
        ite_eq_left_of_eq_true _ _ (eq_true hk)]
      have heq_part : Nat.Partition.hookPartition (Fintype.card W) (Fintype.card W - k.toNat) =
          Equiv.cast (congrArg Nat.Partition hcard.symm)
            (Nat.Partition.hookPartition (Fintype.card V) (Fintype.card V - k.toNat)) := by
        rw [hookPartition_equivCast hcard.symm, hcard]
      let eW : V ≃ Fin (Fintype.card W) := e.trans (Fintype.equivFin W)
      have hcongr1 : (Fintype.equivFin W).permCongrHom (e.permCongr σ) =
          eW.permCongrHom σ := by
        ext i; simp [eW, Equiv.permCongrHom_coe, Equiv.permCongr_apply]
      have hcongr2 : eW.permCongrHom σ =
          (finCongr hcard.symm).permCongrHom ((eW.trans (finCongr hcard)).permCongrHom σ) := by
        ext i; simp [Equiv.permCongrHom_coe, Equiv.permCongr_apply]
      rw [permSpechtChar_def, hcongr1, hcongr2, heq_part, spechtChar_equivCast hcard.symm]
      exact (permSpechtChar_eq_spechtChar_permCongr _ σ (eW.trans (finCongr hcard))).symm
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega : ¬ (1 ≤ k ∧ k ≤ Fintype.card W))),
        ite_eq_right_of_eq_false _ _ (eq_false hk)]

/-- On any nonempty vertex type, `hookChar σ 2 = sign σ * (|Fix(σ)| - 1)`. -/
theorem hookChar_two {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V] (σ : Equiv.Perm V) :
    hookChar σ 2 =
      (Equiv.Perm.sign σ : ℤ) * (((Finset.univ.filter fun x : V ↦ σ x = x).card : ℤ) - 1) := by
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  rcases Nat.eq_or_lt_of_le hpos with h1 | h2
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp h1.symm.le
    have hfix : (Finset.univ.filter fun x : V ↦ σ x = x).card = 1 := by
      rw [Finset.filter_eq_self.mpr (fun x _ ↦ Subsingleton.elim _ _), Finset.card_univ, ← h1]
    rw [hookChar_of_card_lt (by omega), hfix]
    ring
  · rw [hookChar_def, ite_eq_right_of_eq_false _ _ (eq_false Fintype.card_ne_zero),
      ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega⟩)]
    have hk2 : (2 : ℤ).toNat = 2 := rfl
    rw [hk2]
    have hconj : Nat.Partition.hookPartition (Fintype.card V) (Fintype.card V - 2) =
        (Nat.Partition.hookPartition (Fintype.card V) 1).conjugate := by
      rw [Nat.Partition.conjugate_hookPartition (by omega)]
      congr 1
    rw [hconj, permSpechtChar_conjugate]
    congr 1
    obtain ⟨m, hm⟩ : ∃ m : ℕ, Fintype.card V = m + 2 := ⟨Fintype.card V - 2, by omega⟩
    have hone := Nat.Partition.hookPartition_one (d := Fintype.card V) h2
    have hcast : Nat.Partition.hookPartition (Fintype.card V) 1 =
        Equiv.cast (congrArg Nat.Partition hm.symm)
          (TauCeti.Nat.Partition.singletonSecondRow m) := by
      rw [hone]
      have hsub : Fintype.card V - 2 = m := by omega
      subst hsub
      rfl
    rw [hcast, permSpechtChar_singletonSecondRow hm σ]

/-! ### Murnaghan–Nakayama Hook Recursion -/

private theorem hookChar_fin {m : ℕ} (hm : 1 ≤ m) {k : ℤ} (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (σ : Equiv.Perm (Fin m)) :
    hookChar σ k = TauCeti.spechtChar (Nat.Partition.hookPartition m (m - k.toNat)) σ := by
  have hm_card : Fintype.card (Fin m) = m := Fintype.card_fin m
  rw [hookChar_def, ite_eq_right_of_eq_false _ _ (eq_false (by omega : Fintype.card (Fin m) ≠ 0)),
    ite_eq_left_of_eq_true _ _ (eq_true (by omega : 1 ≤ k ∧ k ≤ ↑(Fintype.card (Fin m))))]
  have heq :
      Nat.Partition.hookPartition (Fintype.card (Fin m)) (Fintype.card (Fin m) - k.toNat) =
        cast (congrArg Nat.Partition (Fintype.card_fin m).symm)
          (Nat.Partition.hookPartition m (m - k.toNat)) := by
    rw [← Equiv.cast_apply, hookPartition_equivCast (Fintype.card_fin m).symm]
    congr 1
    rw [hm_card]
  rw [heq, permSpechtChar_fin]

private theorem hookPartition_isRimHook_bot {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (YoungDiagram.ofPartition (Nat.Partition.hookPartition n (n - k))).IsRimHook ⊥ := by
  set D := YoungDiagram.ofPartition (Nat.Partition.hookPartition n (n - k))
  have hnk : n - k < n := by omega
  refine ⟨bot_le, ?_, ?_, ?_⟩
  · intro hbot
    have h0 : D.rowLen 0 = (⊥ : YoungDiagram).rowLen 0 := congrArg (fun d ↦ d.rowLen 0) hbot.symm
    rw [Nat.Partition.rowLen_ofPartition_hookPartition_zero hnk, YoungDiagram.rowLen_bot] at h0
    omega
  · have hset : {i | (⊥ : YoungDiagram).rowLen i < D.rowLen i} = Set.Ico 0 (n - k + 1) := by
      ext i
      simp only [Set.mem_ofPred_eq, YoungDiagram.rowLen_bot, Set.mem_Ico, zero_le, true_and]
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · rw [Nat.Partition.rowLen_ofPartition_hookPartition_zero hnk]; omega
      · rw [Nat.Partition.rowLen_ofPartition_hookPartition_of_pos hnk hi]
        split_ifs <;> omega
    rw [hset]
    exact Set.ordConnected_Ico
  · intro i _ hi'
    rw [YoungDiagram.rowLen_bot, zero_add]
    rw [YoungDiagram.rowLen_bot] at hi'
    rw [Nat.Partition.rowLen_ofPartition_hookPartition_of_pos hnk (Nat.succ_pos i)] at hi' ⊢
    split_ifs at hi' ⊢ <;> omega

private theorem hookPartition_rimHookHeight_bot {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (YoungDiagram.ofPartition (Nat.Partition.hookPartition n (n - k))).rimHookHeight ⊥ =
      n - k := by
  set D := YoungDiagram.ofPartition (Nat.Partition.hookPartition n (n - k))
  have hnk : n - k < n := by omega
  have hrows : D.rimHookRows ⊥ = Finset.Icc 0 (n - k) := by
    ext i
    rw [YoungDiagram.mem_rimHookRows, YoungDiagram.rowLen_bot, Finset.mem_Icc]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [Nat.Partition.rowLen_ofPartition_hookPartition_zero hnk]; omega
    · rw [Nat.Partition.rowLen_ofPartition_hookPartition_of_pos hnk hi]
      split_ifs <;> omega
  rw [YoungDiagram.rimHookHeight_eq_sub hrows, Nat.sub_zero]

private theorem hookPartition_hookLength_row_zero {n k j : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hj : 1 ≤ j) (hjk : j < k) :
    (YoungDiagram.ofPartition (Nat.Partition.hookPartition n (n - k))).hookLength (0, j) =
      k - j ∧
    (YoungDiagram.ofPartition (Nat.Partition.hookPartition n (n - k))).legLength (0, j) = 0 := by
  set D := YoungDiagram.ofPartition (Nat.Partition.hookPartition n (n - k))
  have hnk : n - k < n := by omega
  have hrow0 : D.rowLen 0 = k := by
    rw [Nat.Partition.rowLen_ofPartition_hookPartition_zero hnk]; omega
  have hcolj : D.colLen j = 1 := by
    rw [YoungDiagram.colLen_ofPartition, Nat.Partition.hookPartition_parts hnk]
    have hf : ((n - (n - k)) ::ₘ Multiset.replicate (n - k) 1).filter (j < ·) = {k} := by
      have hk_eq : n - (n - k) = k := by omega
      rw [hk_eq, Multiset.filter_cons, ite_eq_left_iff.mpr fun h ↦ absurd hjk h]
      have hrep : (Multiset.replicate (n - k) 1).filter (j < ·) = 0 :=
        Multiset.filter_eq_nil.mpr fun a ha ↦ by
          rw [Multiset.mem_replicate] at ha; omega
      rw [hrep, Multiset.singleton_add]
      rfl
    rw [hf, Multiset.card_singleton]
  rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def,
    hrow0, hcolj]
  omega

private theorem hookPartition_hookLength_col_zero {n k i : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hi : 1 ≤ i) (hik : i ≤ n - k) :
    (YoungDiagram.ofPartition (Nat.Partition.hookPartition n (n - k))).hookLength (i, 0) =
      n - k + 1 - i ∧
    (YoungDiagram.ofPartition (Nat.Partition.hookPartition n (n - k))).legLength (i, 0) =
      n - k - i := by
  set D := YoungDiagram.ofPartition (Nat.Partition.hookPartition n (n - k))
  have hnk : n - k < n := by omega
  have hrowi : D.rowLen i = 1 := by
    rw [Nat.Partition.rowLen_ofPartition_hookPartition_of_pos hnk hi,
      ite_eq_left_iff.mpr fun h ↦ absurd hik h]
  have hcol0 : D.colLen 0 = n - k + 1 :=
    Nat.Partition.colLen_zero_ofPartition_hookPartition hnk
  rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def,
    hrowi, hcol0]
  omega

private theorem hookPartition_removeRimHook_row_zero {n k r : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hr1 : 1 ≤ r) (hrk : r < k) :
    (YoungDiagram.ofPartition (Nat.Partition.hookPartition n (n - k))).removeRimHook (0, k - r) =
      YoungDiagram.ofPartition (Nat.Partition.hookPartition (n - r) (n - k)) := by
  set D := YoungDiagram.ofPartition (Nat.Partition.hookPartition n (n - k))
  have hnk : n - k < n := by omega
  have hnkr : n - k < n - r := by omega
  have hmem : (0, k - r) ∈ D := by
    rw [YoungDiagram.mem_iff_lt_rowLen, Nat.Partition.rowLen_ofPartition_hookPartition_zero hnk]
    omega
  have hcol : D.colLen (k - r) = 1 := by
    rw [YoungDiagram.colLen_ofPartition, Nat.Partition.hookPartition_parts hnk]
    have hlt : k - r < k := by omega
    have hk_eq : n - (n - k) = k := by omega
    have hrep : (Multiset.replicate (n - k) 1).filter (k - r < ·) = 0 :=
      Multiset.filter_eq_nil.mpr fun a ha ↦ by
        rw [Multiset.mem_replicate] at ha; omega
    rw [hk_eq, Multiset.filter_cons, ite_eq_left_iff.mpr fun h ↦ absurd hlt h, hrep,
      Multiset.singleton_add, show (k ::ₘ (0 : Multiset ℕ)) = {k} from rfl,
      Multiset.card_singleton]
  refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
  rw [YoungDiagram.rowLen_removeRimHook hmem, YoungDiagram.removeRimHookRowLen_def, hcol]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_lt_zero _),
      ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      Nat.Partition.rowLen_ofPartition_hookPartition_zero hnkr]
    omega
  · rw [ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega,
      ite_eq_right_iff.mpr fun h ↦ by omega,
      Nat.Partition.rowLen_ofPartition_hookPartition_of_pos hnk hi,
      Nat.Partition.rowLen_ofPartition_hookPartition_of_pos hnkr hi]

private theorem hookPartition_removeRimHook_col_zero {n k r : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hr1 : 1 ≤ r) (hrnk : r ≤ n - k) :
    (YoungDiagram.ofPartition (Nat.Partition.hookPartition n (n - k))).removeRimHook
        (n - k + 1 - r, 0) =
      YoungDiagram.ofPartition (Nat.Partition.hookPartition (n - r) (n - r - k)) := by
  set D := YoungDiagram.ofPartition (Nat.Partition.hookPartition n (n - k))
  have hnk : n - k < n := by omega
  have hnrk : n - r - k < n - r := by omega
  have hcol0 : D.colLen 0 = n - k + 1 :=
    Nat.Partition.colLen_zero_ofPartition_hookPartition hnk
  have hmem : (n - k + 1 - r, 0) ∈ D := by
    rw [YoungDiagram.mem_iff_lt_colLen, hcol0]; omega
  refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
  rw [YoungDiagram.rowLen_removeRimHook hmem, YoungDiagram.removeRimHookRowLen_def, hcol0]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [ite_eq_left_iff.mpr fun h ↦ by omega,
      Nat.Partition.rowLen_ofPartition_hookPartition_zero hnk,
      Nat.Partition.rowLen_ofPartition_hookPartition_zero hnrk]
    omega
  · rw [Nat.Partition.rowLen_ofPartition_hookPartition_of_pos hnrk hi]
    by_cases hlt1 : i < n - k + 1 - r
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt1 h,
        Nat.Partition.rowLen_ofPartition_hookPartition_of_pos hnk hi,
        ite_eq_left_iff.mpr fun h ↦ by omega, ite_eq_left_iff.mpr fun h ↦ by omega]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt1]
      by_cases hlt2 : i + 1 < n - k + 1
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt2 h,
          Nat.Partition.rowLen_ofPartition_hookPartition_of_pos hnk (Nat.succ_pos i),
          ite_eq_left_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt2]
        by_cases heq : i + 1 = n - k + 1
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h, ite_eq_right_iff.mpr fun h ↦ by omega]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h heq,
            Nat.Partition.rowLen_ofPartition_hookPartition_of_pos hnk hi,
            ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega]

private theorem hookPartition_isRimHook_iff {m r k₀ : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m)
    (hk₀1 : 1 ≤ k₀) (hk₀n : k₀ ≤ m + r) (τ : m.Partition) :
    (YoungDiagram.ofPartition (Nat.Partition.hookPartition (m + r) (m + r - k₀))).IsRimHook
        (YoungDiagram.ofPartition τ) ↔
      (r + 1 ≤ k₀ ∧ τ = Nat.Partition.hookPartition m (m + r - k₀)) ∨
        (k₀ ≤ m ∧ τ = Nat.Partition.hookPartition m (m - k₀)) := by
  set D := YoungDiagram.ofPartition (Nat.Partition.hookPartition (m + r) (m + r - k₀))
  constructor
  · intro hτ
    set x := (YoungDiagram.rimHookTopLeftCell hτ : ℕ × ℕ)
    have hx : x ∈ D := (YoungDiagram.mem_cells x).mp (YoungDiagram.rimHookTopLeftCell hτ).2
    have hrem : D.removeRimHook x = YoungDiagram.ofPartition τ :=
      YoungDiagram.removeRimHook_rimHookTopLeftCell hτ
    have hcard := YoungDiagram.card_removeRimHook_add_hookLength hx
    rw [hrem, YoungDiagram.card_ofPartition, YoungDiagram.card_ofPartition] at hcard
    have hhook : D.hookLength x = r := by omega
    have hmrk : m + r - k₀ < m + r := by omega
    rcases x with ⟨i, j⟩
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · have h00 : D.hookLength (0, 0) = m + r := by
          have hrow0 := Nat.Partition.rowLen_ofPartition_hookPartition_zero hmrk
          have hcol0 := Nat.Partition.colLen_zero_ofPartition_hookPartition hmrk
          rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def,
            YoungDiagram.legLength_def, hrow0, hcol0]
          omega
        omega
      · have hj_lt : j < k₀ := by
          rw [YoungDiagram.mem_iff_lt_rowLen,
            Nat.Partition.rowLen_ofPartition_hookPartition_zero hmrk] at hx
          omega
        obtain ⟨hhook_eq, _⟩ := hookPartition_hookLength_row_zero hk₀1 hk₀n hj hj_lt
        have hj_eq : j = k₀ - r := by
          change D.hookLength (0, j) = k₀ - j at hhook_eq
          omega
        have hrk_lt : r + 1 ≤ k₀ := by
          change D.hookLength (0, j) = k₀ - j at hhook_eq
          omega
        left
        refine ⟨hrk_lt, YoungDiagram.ofPartition_injective ?_⟩
        have hrem' := hookPartition_removeRimHook_row_zero hk₀1 hk₀n hr (by omega : r < k₀)
        rw [show m + r - r = m by omega] at hrem'
        rw [← hrem, hj_eq, hrem']
    · have hj0 : j = 0 := by
        rw [YoungDiagram.mem_iff_lt_rowLen,
          Nat.Partition.rowLen_ofPartition_hookPartition_of_pos hmrk hi] at hx
        split_ifs at hx <;> omega
      subst hj0
      have hi_le : i ≤ m + r - k₀ := by
        rw [YoungDiagram.mem_iff_lt_colLen,
          Nat.Partition.colLen_zero_ofPartition_hookPartition hmrk] at hx
        omega
      obtain ⟨hhook_eq, _⟩ := hookPartition_hookLength_col_zero hk₀1 hk₀n hi hi_le
      have hhook_d : D.hookLength (i, 0) = m + r - k₀ + 1 - i := hhook_eq
      have hi_eq : i = m + r - k₀ + 1 - r := by omega
      have hkm : k₀ ≤ m := by omega
      right
      refine ⟨hkm, YoungDiagram.ofPartition_injective ?_⟩
      have hrem' :=
        hookPartition_removeRimHook_col_zero hk₀1 hk₀n hr (by omega : r ≤ m + r - k₀)
      rw [show m + r - r = m by omega] at hrem'
      rw [← hrem, hi_eq, hrem']
  · rintro (⟨hrk, rfl⟩ | ⟨hkm, rfl⟩)
    · have hrem := hookPartition_removeRimHook_row_zero hk₀1 hk₀n hr (by omega : r < k₀)
      rw [show m + r - r = m by omega] at hrem
      rw [← hrem]
      refine YoungDiagram.isRimHook_removeRimHook ?_
      rw [YoungDiagram.mem_iff_lt_rowLen,
        Nat.Partition.rowLen_ofPartition_hookPartition_zero (by omega)]
      omega
    · have hrem := hookPartition_removeRimHook_col_zero hk₀1 hk₀n hr (by omega : r ≤ m + r - k₀)
      rw [show m + r - r = m by omega] at hrem
      rw [← hrem]
      refine YoungDiagram.isRimHook_removeRimHook ?_
      rw [YoungDiagram.mem_iff_lt_colLen,
        Nat.Partition.colLen_zero_ofPartition_hookPartition (by omega)]
      omega

private theorem hookChar_eq_add_of_nat {m r : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m)
    (σ : Equiv.Perm (Fin (m + r))) (σ' : Equiv.Perm (Fin m))
    (hparts : σ.partition.parts = r ::ₘ σ'.partition.parts) (k : ℤ) :
    hookChar σ k = hookChar σ' (k - r) + (-1 : ℤ) ^ (r - 1) * hookChar σ' k := by
  classical
  have hm_ne : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hmr_ne : Nonempty (Fin (m + r)) := ⟨⟨0, by omega⟩⟩
  by_cases hk_range : 1 ≤ k ∧ k ≤ m + r
  · set k₀ : ℕ := k.toNat
    have hk₀1 : 1 ≤ k₀ := by omega
    have hk₀n : k₀ ≤ m + r := by omega
    set μ := Nat.Partition.hookPartition (m + r) (m + r - k₀)
    set D := YoungDiagram.ofPartition μ
    have hLHS : hookChar σ k = TauCeti.spechtChar μ σ :=
      hookChar_fin (by omega) hk_range.1 hk_range.2 σ
    rw [hLHS, TauCeti.spechtChar_eq_sum_rimHook μ σ σ' hparts]
    have hmem_iff : ∀ τ : m.Partition,
        D.IsRimHook (YoungDiagram.ofPartition τ) ↔
          (r + 1 ≤ k₀ ∧ τ = Nat.Partition.hookPartition m (m + r - k₀)) ∨
            (k₀ ≤ m ∧ τ = Nat.Partition.hookPartition m (m - k₀)) :=
      hookPartition_isRimHook_iff hr hm hk₀1 hk₀n
    have hterm1 : r + 1 ≤ k₀ →
        D.rimHookHeight
            (YoungDiagram.ofPartition (Nat.Partition.hookPartition m (m + r - k₀))) = 0 := by
      intro hrk
      have hrem := hookPartition_removeRimHook_row_zero hk₀1 hk₀n hr (by omega : r < k₀)
      rw [show m + r - r = m by omega] at hrem
      have hmem : (0, k₀ - r) ∈ D := by
        rw [YoungDiagram.mem_iff_lt_rowLen,
          Nat.Partition.rowLen_ofPartition_hookPartition_zero (by omega)]
        omega
      rw [← hrem, YoungDiagram.rimHookHeight_removeRimHook hmem]
      exact (hookPartition_hookLength_row_zero hk₀1 hk₀n (by omega) (by omega)).2
    have hterm2 : k₀ ≤ m →
        D.rimHookHeight
            (YoungDiagram.ofPartition (Nat.Partition.hookPartition m (m - k₀))) = r - 1 := by
      intro hkm
      have hrem := hookPartition_removeRimHook_col_zero hk₀1 hk₀n hr (by omega : r ≤ m + r - k₀)
      rw [show m + r - r = m by omega] at hrem
      have hmem : (m + r - k₀ + 1 - r, 0) ∈ D := by
        rw [YoungDiagram.mem_iff_lt_colLen,
          Nat.Partition.colLen_zero_ofPartition_hookPartition (by omega)]
        omega
      rw [← hrem, YoungDiagram.rimHookHeight_removeRimHook hmem]
      have hleg : D.legLength (m + r - k₀ + 1 - r, 0) =
          m + r - k₀ - (m + r - k₀ + 1 - r) :=
        (hookPartition_hookLength_col_zero (i := m + r - k₀ + 1 - r)
          hk₀1 hk₀n (by omega) (by omega)).2
      rw [hleg]
      omega
    have hτ_ne : r + 1 ≤ k₀ → k₀ ≤ m →
        Nat.Partition.hookPartition m (m + r - k₀) ≠ Nat.Partition.hookPartition m (m - k₀) := by
      intro hrk hkm heq
      have h0 := congrArg (fun τ ↦ (YoungDiagram.ofPartition τ).rowLen 0) heq
      rw [Nat.Partition.rowLen_ofPartition_hookPartition_zero (by omega),
        Nat.Partition.rowLen_ofPartition_hookPartition_zero (by omega)] at h0
      omega
    have hRHS1 : hookChar σ' (k - r) =
        if r + 1 ≤ k₀ then
          TauCeti.spechtChar (Nat.Partition.hookPartition m (m + r - k₀)) σ'
        else 0 := by
      by_cases hrk : r + 1 ≤ k₀
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hrk h, hookChar_fin hm (by omega) (by omega) σ']
        congr 2; omega
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrk, hookChar_of_lt_one (by omega)]
    have hRHS2 : hookChar σ' k =
        if k₀ ≤ m then
          TauCeti.spechtChar (Nat.Partition.hookPartition m (m - k₀)) σ'
        else 0 := by
      by_cases hkm : k₀ ≤ m
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hkm h, hookChar_fin hm hk_range.1 (by omega) σ']
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkm,
          hookChar_of_card_lt (by rw [Fintype.card_fin]; omega)]
    rw [hRHS1, hRHS2]
    change ∑ τ : m.Partition with D.IsRimHook (YoungDiagram.ofPartition τ),
        (-1 : ℤ) ^ D.rimHookHeight (YoungDiagram.ofPartition τ) * TauCeti.spechtChar τ σ' = _
    by_cases hrk : r + 1 ≤ k₀ <;> by_cases hkm : k₀ ≤ m
    · have hfilt : Finset.univ.filter (fun τ : m.Partition ↦
          D.IsRimHook (YoungDiagram.ofPartition τ)) =
          {Nat.Partition.hookPartition m (m + r - k₀),
            Nat.Partition.hookPartition m (m - k₀)} := by
        ext τ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, hmem_iff τ]
        exact ⟨fun h ↦ h.imp And.right And.right,
          fun h ↦ h.imp (fun e ↦ ⟨hrk, e⟩) (fun e ↦ ⟨hkm, e⟩)⟩
      rw [hfilt, Finset.sum_pair (hτ_ne hrk hkm), hterm1 hrk, hterm2 hkm]
      simp [hrk, hkm]
    · have hfilt : Finset.univ.filter (fun τ : m.Partition ↦
          D.IsRimHook (YoungDiagram.ofPartition τ)) =
          {Nat.Partition.hookPartition m (m + r - k₀)} := by
        ext τ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hmem_iff τ]
        exact ⟨fun h ↦ h.elim And.right (fun h2 ↦ absurd h2.1 hkm), fun e ↦ Or.inl ⟨hrk, e⟩⟩
      rw [hfilt, Finset.sum_singleton, hterm1 hrk]
      simp [hrk, hkm]
    · have hfilt : Finset.univ.filter (fun τ : m.Partition ↦
          D.IsRimHook (YoungDiagram.ofPartition τ)) =
          {Nat.Partition.hookPartition m (m - k₀)} := by
        ext τ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hmem_iff τ]
        exact ⟨fun h ↦ h.elim (fun h1 ↦ absurd h1.1 hrk) And.right, fun e ↦ Or.inr ⟨hkm, e⟩⟩
      rw [hfilt, Finset.sum_singleton, hterm2 hkm]
      simp [hrk, hkm]
    · have hfilt : Finset.univ.filter (fun τ : m.Partition ↦
          D.IsRimHook (YoungDiagram.ofPartition τ)) = ∅ := by
        ext τ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, hmem_iff τ, not_or]
        exact ⟨fun h1 ↦ hrk h1.1, fun h2 ↦ hkm h2.1⟩
      rw [hfilt, Finset.sum_empty]
      simp [hrk, hkm]
  · rcases not_and_or.mp hk_range with hk1 | hkn
    · have hlt : k < 1 := by omega
      rw [hookChar_of_lt_one hlt, hookChar_of_lt_one (by omega), hookChar_of_lt_one hlt,
        mul_zero, add_zero]
    · rw [hookChar_of_card_lt (by rw [Fintype.card_fin]; omega),
        hookChar_of_card_lt (by rw [Fintype.card_fin]; omega),
        hookChar_of_card_lt (by rw [Fintype.card_fin]; omega), mul_zero, add_zero]

/-- **Hook Murnaghan–Nakayama recursion**: if removing one cycle of length `r` from
`σ : Equiv.Perm V` leaves `σ' : Equiv.Perm W`, then for every `k : ℤ`,
$$\chi_{(k, 1^{n-k})}(\sigma) = \chi_{(k - r, 1^{n-k})}(\sigma') +
(-1)^{r-1} \chi_{(k, 1^{n-k-r})}(\sigma'),$$
holding unconditionally for all $r \ge 1$ (including $r = |V|$) and all $k \in \mathbb{Z}$. -/
theorem hookChar_eq_add_of_partition_parts {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] [Nonempty V] {r : ℕ} (σ : Equiv.Perm V) (σ' : Equiv.Perm W)
    (hσ : σ.partition.parts = r ::ₘ σ'.partition.parts) (k : ℤ) :
    hookChar σ k = hookChar σ' (k - r) + (-1 : ℤ) ^ (r - 1) * hookChar σ' k := by
  have hr : 1 ≤ r := σ.partition.parts_pos (by simp [hσ])
  have hn_eq : Fintype.card V = Fintype.card W + r := by
    have hs := congrArg Multiset.sum hσ
    simpa [σ.partition.parts_sum, σ'.partition.parts_sum, Nat.add_comm] using hs
  rcases Nat.eq_zero_or_pos (Fintype.card W) with hm0 | hmpos
  · have hW_empty : IsEmpty W := Fintype.card_eq_zero_iff.mp hm0
    have hnr : Fintype.card V = r := by omega
    rw [@hookChar_isEmpty W _ hW_empty σ' (k - r), @hookChar_isEmpty W _ hW_empty σ' k]
    by_cases hk_range : 1 ≤ k ∧ k ≤ Fintype.card V
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega : k - r ≤ 0)),
        ite_eq_right_of_eq_false _ _ (eq_false (by omega : ¬ k ≤ 0)), mul_zero, add_zero]
      let eV : V ≃ Fin r := (Fintype.equivFin V).trans (finCongr hnr)
      rw [hookChar_def, ite_eq_right_of_eq_false _ _ (eq_false Fintype.card_ne_zero),
        ite_eq_left_of_eq_true _ _ (eq_true hk_range),
        permSpechtChar_eq_spechtChar_permCongr _ σ (eV.trans (finCongr hnr.symm))]
      set μ := Nat.Partition.hookPartition (Fintype.card V) (Fintype.card V - k.toNat)
      let μr : r.Partition := Equiv.cast (congrArg Nat.Partition hnr) μ
      have hspecht : TauCeti.spechtChar μ ((eV.trans (finCongr hnr.symm)).permCongrHom σ) =
          TauCeti.spechtChar μr (eV.permCongrHom σ) := by
        have hcomp : (eV.trans (finCongr hnr.symm)).permCongrHom σ =
            (finCongr hnr.symm).permCongrHom (eV.permCongrHom σ) := by
          ext i; simp [Equiv.permCongrHom_coe, Equiv.permCongr_apply]
        have hμ_cast : μ = Equiv.cast (congrArg Nat.Partition hnr.symm) μr := by
          have key : ∀ {a b : ℕ} (h : a = b) (p : a.Partition),
              p = Equiv.cast (congrArg Nat.Partition h.symm)
                (Equiv.cast (congrArg Nat.Partition h) p) := by
            intro a b h p; subst h; rfl
          exact key hnr μ
        rw [hcomp, hμ_cast]
        exact spechtChar_equivCast hnr.symm μr (eV.permCongrHom σ)
      rw [hspecht]
      have hparts_eV : (eV.permCongrHom σ).partition.parts =
          r ::ₘ (1 : Equiv.Perm (Fin 0)).partition.parts := by
        rw [Equiv.permCongrHom_coe, Equiv.Perm.parts_partition_permCongr, hσ]
        simp [Equiv.Perm.parts_partition_of_isEmpty]
      rw [TauCeti.spechtChar_eq_sum_rimHook μr (eV.permCongrHom σ) (1 : Equiv.Perm (Fin 0))
        hparts_eV]
      classical
      have hμr_eq : μr = Nat.Partition.hookPartition r (r - k.toNat) := by
        dsimp only [μr, μ]; rw [hookPartition_equivCast hnr, hnr]
      have hbot_d : YoungDiagram.ofPartition (default : (0 : ℕ).Partition) = ⊥ :=
        YoungDiagram.ext
          (Finset.card_eq_zero.mp (YoungDiagram.card_ofPartition (default : (0 : ℕ).Partition)))
      have hbot_eq : Finset.univ.filter
          (fun τ : (0 : ℕ).Partition ↦
            (YoungDiagram.ofPartition μr).IsRimHook (YoungDiagram.ofPartition τ)) =
          {default} := by
        ext τ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun _ ↦ Subsingleton.elim _ _, fun h ↦ ?_⟩
        subst h
        rw [hbot_d, hμr_eq]
        exact hookPartition_isRimHook_bot (by omega) (by omega)
      rw [hbot_eq, Finset.sum_singleton, hbot_d, hμr_eq,
        hookPartition_rimHookHeight_bot (by omega) (by omega)]
      have h1_0 : TauCeti.spechtChar (default : (0 : ℕ).Partition) 1 = 1 := by
        rw [Subsingleton.elim (default : (0 : ℕ).Partition) (Nat.Partition.indiscrete 0),
          TauCeti.spechtChar_indiscrete]
      rw [h1_0, mul_one, ← Int.coe_negOnePow_natCast,
        show (k - (r : ℤ)) = -((r - k.toNat : ℕ) : ℤ) by omega, Int.negOnePow_neg]
    · rcases not_and_or.mp hk_range with hk1 | hkn
      · rw [hookChar_of_lt_one (by omega), ite_eq_left_iff.mpr fun h ↦ by omega,
          ite_eq_left_iff.mpr fun h ↦ by omega, Int.negOnePow_sub, Units.val_mul,
          Int.coe_negOnePow_natCast]
        have hr_pow : (-1 : ℤ) ^ r = -((-1 : ℤ) ^ (r - 1)) := by
          conv_lhs => rw [← Nat.sub_add_cancel hr]
          rw [pow_succ, mul_neg_one]
        rw [hr_pow]
        ring
      · rw [hookChar_of_card_lt (by omega), ite_eq_right_iff.mpr fun h ↦ by omega,
          ite_eq_right_iff.mpr fun h ↦ by omega, mul_zero, add_zero]
  · let eV : V ≃ Fin (Fintype.card W + r) := (Fintype.equivFin V).trans (finCongr hn_eq)
    let eW : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
    have hparts : (eV.permCongrHom σ).partition.parts =
        r ::ₘ (eW.permCongrHom σ').partition.parts := by
      simp only [Equiv.permCongrHom_coe, Equiv.Perm.parts_partition_permCongr, hσ]
    rw [← hookChar_permCongr eV σ k, ← hookChar_permCongr eW σ' (k - r),
      ← hookChar_permCongr eW σ' k]
    simpa [Equiv.permCongrHom_coe] using
      hookChar_eq_add_of_nat hr hmpos (eV.permCongrHom σ) (eW.permCongrHom σ') hparts k

end HookChar

end Papers.arxiv_2508_17743
