module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ernesto Vallejo, Pedro David Sánchez
   Salazar, "On the computation of Kronecker coefficients I: column-row polytopes",
   arXiv:2510.16278, https://arxiv.org/abs/2510.16278. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.SymmetricGroup.Kronecker
public import Papers.arxiv_2510_16278.Defs
public import Papers.arxiv_2510_16278.KroneckerBounds
public import Papers.arxiv_2510_16278.RobinsonTaulbee

import PaperLib.Combinatorics.Young.DominanceKostka
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.JacobiTrudi
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Pieri

/-!
# Jacobi–Trudi 2×2 Cofactor Pairing and Schur Positivity

Section 9 Jacobi–Trudi 2×2 cofactor pairing (`\label{ecua:kron-con-politopos}` and
$\nu = (7, 4, 2, 1)$) of *On the computation of Kronecker coefficients I: column-row polytopes*
(`arXiv:2510.16278`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_16278.det_eq_sum_filter_lt_mul_twoByTwoMinor`: last-two-column cofactor
  pairing of a determinant.
* `Papers.arxiv_2510_16278.jtIndex`, `Papers.arxiv_2510_16278.validJTPerms`,
  `Papers.arxiv_2510_16278.pairComp`, `Papers.arxiv_2510_16278.pairCompBar`,
  `Papers.arxiv_2510_16278.schurPoly_eq_sum_validJTPerms`: paired Jacobi–Trudi expansion of
  $s_\nu$.
* `Papers.arxiv_2510_16278.hsymm_twoRow_diff_eq_schurPoly`,
  `Papers.arxiv_2510_16278.prod_hsymm_pairComp_sub_pairCompBar_eq_sum_schurPoly`: Schur
  positivity of $(h_a h_b - h_{a+1} h_{b-1}) h_\rho$.
* `Papers.arxiv_2510_16278.lrMultitableauCount_pairCompBar_le`,
  `Papers.arxiv_2510_16278.intPointCount_crPolytope_pairCompBar_le`,
  `Papers.arxiv_2510_16278.spechtKroneckerCoeff_eq_sum_pairComp_diff`: polytope monotonicity
  and `\label{ecua:kron-con-politopos}`.
* `Papers.arxiv_2510_16278.intPointCount_crPolytope_eq_of_prod_hsymm_eq`,
  `Papers.arxiv_2510_16278.intPointCount_crPolytope_snoc_zero`,
  `Papers.arxiv_2510_16278.nu7421`, `Papers.arxiv_2510_16278.schurPoly_nu7421`,
  `Papers.arxiv_2510_16278.spechtKroneckerCoeff_nu7421`: $h_\tau$-invariance, zero removal,
  and explicit $\nu = (7, 4, 2, 1)$ expansion.

## Source correspondence

`computing_kronecker_2.tex` (`arXiv:2510.16278`), Section 9
(`\label{sec:red of dim}`, lines 1533–1595) & `\label{ecua:kron-con-politopos}`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2510_16278

/-! ### Determinant 2×2 cofactor pairing on the last two columns -/

section DetPairing

@[to_additive]
private theorem prod_fin_split_tail {M : Type*} [CommMonoid M] {r : ℕ} (hr : 2 ≤ r)
    (f : Fin r → M) :
    ∏ j : Fin r, f j = (∏ j : Fin (r - 2), f ⟨j.1, by omega⟩) *
      (f ⟨r - 2, by omega⟩ * f ⟨r - 1, by omega⟩) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, mul_assoc]; rfl

@[to_additive]
private theorem prod_fin_split_head {M : Type*} [CommMonoid M] {r : ℕ} (hr : 2 ≤ r)
    (f : Fin r → M) :
    ∏ k : Fin r, f k =
      f ⟨0, by omega⟩ * f ⟨1, by omega⟩ * ∏ j : Fin (r - 2), f ⟨j.1 + 2, by omega⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, ← mul_assoc]; rfl

/-- **Determinant 2×2 cofactor pairing**: for `2 ≤ r`, partitioning `Equiv.Perm (Fin r)` under
right multiplication by `swap (r - 2) (r - 1)` writes `M.det` as a sum over `{σ | σ c₂ < σ c₁}`
of signed diagonal prefix products times the $2 \times 2$ minor on the last two columns. -/
theorem det_eq_sum_filter_lt_mul_twoByTwoMinor {r : ℕ} (hr : 2 ≤ r) {A : Type*} [CommRing A]
    (M : Matrix (Fin r) (Fin r) A) :
    let c₂ : Fin r := ⟨r - 2, by omega⟩
    let c₁ : Fin r := ⟨r - 1, by omega⟩
    M.det = ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin r) ↦ σ c₂ < σ c₁),
      (Equiv.Perm.sign σ : A) *
        (∏ j : Fin (r - 2), M (σ ⟨j.1, by omega⟩) ⟨j.1, by omega⟩) *
        (M (σ c₂) c₂ * M (σ c₁) c₁ - M (σ c₂) c₁ * M (σ c₁) c₂) := by
  intro c₂ c₁
  let t : Equiv.Perm (Fin r) := Equiv.swap c₂ c₁
  have hcne : c₂ ≠ c₁ := by simp [Fin.ext_iff, c₂, c₁]; omega
  let F : Equiv.Perm (Fin r) → A := fun σ ↦ (Equiv.Perm.sign σ : A) * ∏ j : Fin r, M (σ j) j
  have hdet : M.det = ∑ σ : Equiv.Perm (Fin r), F σ := Matrix.det_apply' M
  rw [hdet, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun σ : Equiv.Perm (Fin r) ↦ σ c₂ < σ c₁)]
  have hswap : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin r) ↦ ¬ σ c₂ < σ c₁), F σ =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin r) ↦ σ c₂ < σ c₁), F (σ * t) := by
    refine (Finset.sum_bij (fun σ _ ↦ σ * t) ?_ (fun _ _ _ _ h ↦ mul_right_cancel h) ?_
      fun _ _ ↦ rfl).symm
    · intro σ hσ; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [Equiv.Perm.mul_apply, t, Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact not_lt.mpr (Finset.mem_filter.mp hσ).2.le
    · intro τ hτ
      have hlt : τ c₁ < τ c₂ :=
        lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp hτ).2) (τ.injective.ne hcne).symm
      refine ⟨τ * t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        by simp only [t, mul_assoc, Equiv.swap_mul_self, mul_one]⟩
      simp only [Equiv.Perm.mul_apply, t, Equiv.swap_apply_left, Equiv.swap_apply_right]; exact hlt
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hsig : ((Equiv.Perm.sign (σ * t) : ℤ) : A) = - ((Equiv.Perm.sign σ : ℤ) : A) := by
    rw [map_mul, Equiv.Perm.sign_swap hcne, Units.val_mul, Units.val_neg, Units.val_one,
      mul_neg_one, Int.cast_neg]
  have hprod₁ := prod_fin_split_tail hr (fun j ↦ M (σ j) j)
  have hprod₂ : ∏ j : Fin r, M ((σ * t) j) j =
      (∏ j : Fin (r - 2), M (σ ⟨j.1, by omega⟩) ⟨j.1, by omega⟩) *
        (M (σ c₁) c₂ * M (σ c₂) c₁) := by
    rw [prod_fin_split_tail hr (fun j ↦ M ((σ * t) j) j)]
    have htail : ∏ j : Fin (r - 2), M ((σ * t) ⟨j.1, by omega⟩) ⟨j.1, by omega⟩ =
        ∏ j : Fin (r - 2), M (σ ⟨j.1, by omega⟩) ⟨j.1, by omega⟩ :=
      Finset.prod_congr rfl fun j _ ↦ by
        have hn2 : (⟨j.1, by omega⟩ : Fin r) ≠ c₂ := by simp [Fin.ext_iff, c₂]; omega
        have hn1 : (⟨j.1, by omega⟩ : Fin r) ≠ c₁ := by simp [Fin.ext_iff, c₁]; omega
        simp only [Equiv.Perm.mul_apply, t, Equiv.swap_apply_of_ne_of_ne hn2 hn1]
    rw [htail]
    change (∏ j : Fin (r - 2), M (σ ⟨j.1, by omega⟩) ⟨j.1, by omega⟩) *
      (M ((σ * t) c₂) c₂ * M ((σ * t) c₁) c₁) = _
    simp only [Equiv.Perm.mul_apply, t, Equiv.swap_apply_left, Equiv.swap_apply_right]
  dsimp only [F]; rw [hsig, hprod₁, hprod₂]; ring

end DetPairing

/-! ### Jacobi–Trudi 2×2 pairing on partitions -/

section JTPairing

/-- Integer index $\nu_{i+1} - i + j$ (in $0$-based indices) at entry $(i, j)$ of the
Jacobi–Trudi matrix of $\nu$. -/
def jtIndex {n : ℕ} (nu : n.Partition) (i j : Fin nu.parts.card) : ℤ :=
  ((YoungDiagram.ofPartition nu).rowLen i.1 : ℤ) - i.1 + j.1

theorem jtIndex_def {n : ℕ} (nu : n.Partition) :
    jtIndex nu = fun i j ↦ ((YoungDiagram.ofPartition nu).rowLen i.1 : ℤ) - i.1 + j.1 := (rfl)

@[simp, grind =]
theorem jtIndex_apply {n : ℕ} (nu : n.Partition) (i j : Fin nu.parts.card) :
    jtIndex nu i j = ((YoungDiagram.ofPartition nu).rowLen i.1 : ℤ) - i.1 + j.1 := (rfl)

/-- Permutations $\sigma \in \mathfrak{S}_r$ contributing a paired $2 \times 2$ cofactor term to
$s_\nu$: those with $\sigma(r - 2) < \sigma(r - 1)$ and nonnegative Jacobi–Trudi indices in the
first $r - 2$ columns (empty when $r < 2$). -/
def validJTPerms {n : ℕ} (nu : n.Partition) : Finset (Equiv.Perm (Fin nu.parts.card)) :=
  if hr : 2 ≤ nu.parts.card then
    Finset.univ.filter fun σ : Equiv.Perm (Fin nu.parts.card) ↦
      σ ⟨nu.parts.card - 2, by omega⟩ < σ ⟨nu.parts.card - 1, by omega⟩ ∧
        ∀ j : Fin (nu.parts.card - 2), 0 ≤ jtIndex nu (σ ⟨j.1, by omega⟩) ⟨j.1, by omega⟩
  else ∅

theorem validJTPerms_def {n : ℕ} (nu : n.Partition) :
    validJTPerms nu = if hr : 2 ≤ nu.parts.card then
        Finset.univ.filter fun σ : Equiv.Perm (Fin nu.parts.card) ↦
          σ ⟨nu.parts.card - 2, by omega⟩ < σ ⟨nu.parts.card - 1, by omega⟩ ∧
            ∀ j : Fin (nu.parts.card - 2), 0 ≤ jtIndex nu (σ ⟨j.1, by omega⟩) ⟨j.1, by omega⟩
      else ∅ := (rfl)

theorem mem_validJTPerms_iff {n : ℕ} {nu : n.Partition}
    {σ : Equiv.Perm (Fin nu.parts.card)} :
    σ ∈ validJTPerms nu ↔
      ∃ hr : 2 ≤ nu.parts.card,
        σ ⟨nu.parts.card - 2, by omega⟩ < σ ⟨nu.parts.card - 1, by omega⟩ ∧
          ∀ j : Fin (nu.parts.card - 2), 0 ≤ jtIndex nu (σ ⟨j.1, by omega⟩) ⟨j.1, by omega⟩ := by
  rw [validJTPerms_def]; split_ifs with hr <;> simp [hr]

theorem two_le_parts_card_of_mem_validJTPerms {n : ℕ} {nu : n.Partition}
    {σ : Equiv.Perm (Fin nu.parts.card)} (hσ : σ ∈ validJTPerms nu) : 2 ≤ nu.parts.card :=
  (mem_validJTPerms_iff.mp hσ).1

/-- Paired weak composition $\tau = (a, b, \rho_1, \dots, \rho_{r-2})$ attached to
$\sigma \in \mathrm{validJTPerms}(\nu)$. -/
def pairComp {n : ℕ} (nu : n.Partition) (σ : Equiv.Perm (Fin nu.parts.card)) :
    Fin nu.parts.card → ℕ := fun k ↦
  if hr : 2 ≤ nu.parts.card then
    if k.1 = 0 then
      (jtIndex nu (σ ⟨nu.parts.card - 2, by omega⟩) ⟨nu.parts.card - 2, by omega⟩).toNat
    else if k.1 = 1 then
      (jtIndex nu (σ ⟨nu.parts.card - 1, by omega⟩) ⟨nu.parts.card - 1, by omega⟩).toNat
    else (jtIndex nu (σ ⟨k.1 - 2, by omega⟩) ⟨k.1 - 2, by omega⟩).toNat
  else 0

theorem pairComp_def {n : ℕ} (nu : n.Partition) (σ : Equiv.Perm (Fin nu.parts.card)) :
    pairComp nu σ = fun k ↦ if hr : 2 ≤ nu.parts.card then
        if k.1 = 0 then
          (jtIndex nu (σ ⟨nu.parts.card - 2, by omega⟩) ⟨nu.parts.card - 2, by omega⟩).toNat
        else if k.1 = 1 then
          (jtIndex nu (σ ⟨nu.parts.card - 1, by omega⟩) ⟨nu.parts.card - 1, by omega⟩).toNat
        else (jtIndex nu (σ ⟨k.1 - 2, by omega⟩) ⟨k.1 - 2, by omega⟩).toNat
      else 0 := (rfl)

theorem pairComp_zero_eq {n : ℕ} (nu : n.Partition) (σ : Equiv.Perm (Fin nu.parts.card))
    (hr : 2 ≤ nu.parts.card) : pairComp nu σ ⟨0, by omega⟩ =
      (jtIndex nu (σ ⟨nu.parts.card - 2, by omega⟩) ⟨nu.parts.card - 2, by omega⟩).toNat := by
  simp [pairComp, hr]

theorem pairComp_one_eq {n : ℕ} (nu : n.Partition) (σ : Equiv.Perm (Fin nu.parts.card))
    (hr : 2 ≤ nu.parts.card) : pairComp nu σ ⟨1, by omega⟩ =
      (jtIndex nu (σ ⟨nu.parts.card - 1, by omega⟩) ⟨nu.parts.card - 1, by omega⟩).toNat := by
  simp [pairComp, hr]

theorem pairComp_add_two_eq {n : ℕ} (nu : n.Partition) (σ : Equiv.Perm (Fin nu.parts.card))
    {j : ℕ} (hj : j + 2 < nu.parts.card) :
    pairComp nu σ ⟨j + 2, hj⟩ = (jtIndex nu (σ ⟨j, by omega⟩) ⟨j, by omega⟩).toNat := by
  simp [pairComp, (by omega : 2 ≤ nu.parts.card)]

/-- Companion weak composition $\overline{\tau} = (a + 1, b - 1, \rho_1, \dots, \rho_{r-2})$
paired with $\tau$ in the $2 \times 2$ minor $h_a h_b - h_{a+1} h_{b-1}$. -/
def pairCompBar {n : ℕ} (nu : n.Partition) (σ : Equiv.Perm (Fin nu.parts.card)) :
    Fin nu.parts.card → ℕ := fun k ↦
  if 2 ≤ nu.parts.card then
    if k.1 = 0 then pairComp nu σ k + 1
    else if k.1 = 1 then pairComp nu σ k - 1 else pairComp nu σ k
  else 0

theorem pairCompBar_def {n : ℕ} (nu : n.Partition) (σ : Equiv.Perm (Fin nu.parts.card)) :
    pairCompBar nu σ = fun k ↦ if 2 ≤ nu.parts.card then
        if k.1 = 0 then pairComp nu σ k + 1
        else if k.1 = 1 then pairComp nu σ k - 1 else pairComp nu σ k
      else 0 := (rfl)

theorem pairCompBar_zero_eq {n : ℕ} (nu : n.Partition) (σ : Equiv.Perm (Fin nu.parts.card))
    (hr : 2 ≤ nu.parts.card) :
    pairCompBar nu σ ⟨0, by omega⟩ = pairComp nu σ ⟨0, by omega⟩ + 1 := by simp [pairCompBar, hr]

theorem pairCompBar_one_eq {n : ℕ} (nu : n.Partition) (σ : Equiv.Perm (Fin nu.parts.card))
    (hr : 2 ≤ nu.parts.card) :
    pairCompBar nu σ ⟨1, by omega⟩ = pairComp nu σ ⟨1, by omega⟩ - 1 := by simp [pairCompBar, hr]

theorem pairCompBar_tail_eq {n : ℕ} (nu : n.Partition) (σ : Equiv.Perm (Fin nu.parts.card))
    {j : ℕ} (hj : j + 2 < nu.parts.card) :
    pairCompBar nu σ ⟨j + 2, hj⟩ = pairComp nu σ ⟨j + 2, hj⟩ := by
  simp [pairCompBar, (by omega : 2 ≤ nu.parts.card)]

theorem jtIndex_c1_pos {n : ℕ} {nu : n.Partition} {σ : Equiv.Perm (Fin nu.parts.card)}
    (hσ : σ ∈ validJTPerms nu) :
    1 ≤ jtIndex nu
      (σ ⟨nu.parts.card - 1, by have := two_le_parts_card_of_mem_validJTPerms hσ; omega⟩)
      ⟨nu.parts.card - 1, by have := two_le_parts_card_of_mem_validJTPerms hσ; omega⟩ := by
  have hr := two_le_parts_card_of_mem_validJTPerms hσ
  have hrow : 0 < (YoungDiagram.ofPartition nu).rowLen (σ ⟨nu.parts.card - 1, by omega⟩).1 := by
    rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen,
      YoungDiagram.colLen_zero_ofPartition]; exact (σ _).isLt
  have hle : (σ ⟨nu.parts.card - 1, by omega⟩).1 ≤ nu.parts.card - 1 :=
    Nat.le_pred_of_lt (σ _).isLt
  rw [jtIndex_apply]; dsimp only; omega

theorem jtIndex_c1_le_c2 {n : ℕ} {nu : n.Partition} {σ : Equiv.Perm (Fin nu.parts.card)}
    (hσ : σ ∈ validJTPerms nu) :
    jtIndex nu
        (σ ⟨nu.parts.card - 1, by have := two_le_parts_card_of_mem_validJTPerms hσ; omega⟩)
        ⟨nu.parts.card - 1, by have := two_le_parts_card_of_mem_validJTPerms hσ; omega⟩ ≤
      jtIndex nu
        (σ ⟨nu.parts.card - 2, by have := two_le_parts_card_of_mem_validJTPerms hσ; omega⟩)
        ⟨nu.parts.card - 2, by have := two_le_parts_card_of_mem_validJTPerms hσ; omega⟩ := by
  rcases mem_validJTPerms_iff.mp hσ with ⟨hr, hlt, _⟩
  have hanti : (YoungDiagram.ofPartition nu).rowLen (σ ⟨nu.parts.card - 1, by omega⟩).1 ≤
      (YoungDiagram.ofPartition nu).rowLen (σ ⟨nu.parts.card - 2, by omega⟩).1 :=
    (YoungDiagram.ofPartition nu).rowLen_anti _ _ (show (σ _).1 < (σ _).1 from hlt).le
  rw [jtIndex_apply, jtIndex_apply]; dsimp only
  have : (σ ⟨nu.parts.card - 2, by omega⟩).1 < (σ ⟨nu.parts.card - 1, by omega⟩).1 := hlt; omega

theorem jtIndex_c2_c2_eq {n : ℕ} {nu : n.Partition} {σ : Equiv.Perm (Fin nu.parts.card)}
    (hσ : σ ∈ validJTPerms nu) :
    jtIndex nu
        (σ ⟨nu.parts.card - 2, by have := two_le_parts_card_of_mem_validJTPerms hσ; omega⟩)
        ⟨nu.parts.card - 2, by have := two_le_parts_card_of_mem_validJTPerms hσ; omega⟩ =
      (pairComp nu σ ⟨0, by have := two_le_parts_card_of_mem_validJTPerms hσ; omega⟩ : ℤ) := by
  rw [pairComp_zero_eq nu σ (two_le_parts_card_of_mem_validJTPerms hσ),
    Int.toNat_of_nonneg (le_trans (by omega) ((jtIndex_c1_pos hσ).trans (jtIndex_c1_le_c2 hσ)))]

theorem jtIndex_c1_c1_eq {n : ℕ} {nu : n.Partition} {σ : Equiv.Perm (Fin nu.parts.card)}
    (hσ : σ ∈ validJTPerms nu) :
    jtIndex nu
        (σ ⟨nu.parts.card - 1, by have := two_le_parts_card_of_mem_validJTPerms hσ; omega⟩)
        ⟨nu.parts.card - 1, by have := two_le_parts_card_of_mem_validJTPerms hσ; omega⟩ =
      (pairComp nu σ ⟨1, by have := two_le_parts_card_of_mem_validJTPerms hσ; omega⟩ : ℤ) := by
  rw [pairComp_one_eq nu σ (two_le_parts_card_of_mem_validJTPerms hσ),
    Int.toNat_of_nonneg (le_trans (by omega) (jtIndex_c1_pos hσ))]

theorem jtIndex_c2_c1_eq {n : ℕ} {nu : n.Partition} {σ : Equiv.Perm (Fin nu.parts.card)}
    (hσ : σ ∈ validJTPerms nu) :
    jtIndex nu
        (σ ⟨nu.parts.card - 2, by have := two_le_parts_card_of_mem_validJTPerms hσ; omega⟩)
        ⟨nu.parts.card - 1, by have := two_le_parts_card_of_mem_validJTPerms hσ; omega⟩ =
      (pairCompBar nu σ ⟨0, by have := two_le_parts_card_of_mem_validJTPerms hσ; omega⟩ : ℤ) := by
  have hr := two_le_parts_card_of_mem_validJTPerms hσ
  rw [pairCompBar_zero_eq nu σ hr, Nat.cast_add, Nat.cast_one, ← jtIndex_c2_c2_eq hσ]
  simp only [jtIndex_apply]; omega

theorem jtIndex_c1_c2_eq {n : ℕ} {nu : n.Partition} {σ : Equiv.Perm (Fin nu.parts.card)}
    (hσ : σ ∈ validJTPerms nu) :
    jtIndex nu
        (σ ⟨nu.parts.card - 1, by have := two_le_parts_card_of_mem_validJTPerms hσ; omega⟩)
        ⟨nu.parts.card - 2, by have := two_le_parts_card_of_mem_validJTPerms hσ; omega⟩ =
      (pairCompBar nu σ ⟨1, by have := two_le_parts_card_of_mem_validJTPerms hσ; omega⟩ : ℤ) := by
  have hr := two_le_parts_card_of_mem_validJTPerms hσ
  have hb : 1 ≤ pairComp nu σ ⟨1, by omega⟩ := by
    have := jtIndex_c1_pos hσ; have := jtIndex_c1_c1_eq hσ; omega
  rw [pairCompBar_one_eq nu σ hr, Nat.cast_sub hb, Nat.cast_one, ← jtIndex_c1_c1_eq hσ]
  simp only [jtIndex_apply]; omega

theorem pairComp_zero_pos {n : ℕ} {nu : n.Partition} {σ : Equiv.Perm (Fin nu.parts.card)}
    (hσ : σ ∈ validJTPerms nu) :
    0 < pairComp nu σ ⟨0, by have := two_le_parts_card_of_mem_validJTPerms hσ; omega⟩ := by
  have := jtIndex_c1_pos hσ; have := jtIndex_c1_le_c2 hσ; have := jtIndex_c2_c2_eq hσ; omega

theorem pairComp_one_pos {n : ℕ} {nu : n.Partition} {σ : Equiv.Perm (Fin nu.parts.card)}
    (hσ : σ ∈ validJTPerms nu) :
    0 < pairComp nu σ ⟨1, by have := two_le_parts_card_of_mem_validJTPerms hσ; omega⟩ := by
  have := jtIndex_c1_pos hσ; have := jtIndex_c1_c1_eq hσ; omega

theorem pairComp_one_le_zero {n : ℕ} {nu : n.Partition} {σ : Equiv.Perm (Fin nu.parts.card)}
    (hσ : σ ∈ validJTPerms nu) :
    pairComp nu σ ⟨1, by have := two_le_parts_card_of_mem_validJTPerms hσ; omega⟩ ≤
      pairComp nu σ ⟨0, by have := two_le_parts_card_of_mem_validJTPerms hσ; omega⟩ := by
  have := jtIndex_c1_le_c2 hσ; have := jtIndex_c1_c1_eq hσ; have := jtIndex_c2_c2_eq hσ; omega

theorem isWeakComp_pairComp {n : ℕ} {nu : n.Partition} {σ : Equiv.Perm (Fin nu.parts.card)}
    (hσ : σ ∈ validJTPerms nu) : IsWeakComp n (pairComp nu σ) := by
  rcases mem_validJTPerms_iff.mp hσ with ⟨hr, _, hpos⟩
  rw [isWeakComp_iff]; refine Nat.cast_injective (R := ℤ) ?_
  rw [sum_fin_split_head hr (pairComp nu σ)]; push_cast
  rw [← jtIndex_c2_c2_eq hσ, ← jtIndex_c1_c1_eq hσ]
  have htail : ∑ j : Fin (nu.parts.card - 2), (pairComp nu σ ⟨j.1 + 2, by omega⟩ : ℤ) =
      ∑ j : Fin (nu.parts.card - 2), jtIndex nu (σ ⟨j.1, by omega⟩) ⟨j.1, by omega⟩ :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [pairComp_add_two_eq nu σ (by omega), Int.toNat_of_nonneg (hpos j)]
  rw [htail, add_comm (jtIndex nu _ _ + jtIndex nu _ _),
    ← sum_fin_split_tail hr (fun j ↦ jtIndex nu (σ j) j)]
  simp only [jtIndex_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hrow : ∑ j : Fin nu.parts.card, ((YoungDiagram.ofPartition nu).rowLen (σ j).1 : ℤ) =
      (n : ℤ) := by
    rw [Equiv.sum_comp σ (fun i : Fin nu.parts.card ↦
      ((YoungDiagram.ofPartition nu).rowLen i.1 : ℤ))]
    simpa only [← partVec_apply, Nat.cast_sum] using congrArg (Nat.cast (R := ℤ)) (sum_partVec nu)
  rw [hrow, Equiv.sum_comp σ (fun i : Fin nu.parts.card ↦ (i.1 : ℤ)), sub_add_cancel]

theorem isWeakComp_pairCompBar {n : ℕ} {nu : n.Partition} {σ : Equiv.Perm (Fin nu.parts.card)}
    (hσ : σ ∈ validJTPerms nu) : IsWeakComp n (pairCompBar nu σ) := by
  have hr := two_le_parts_card_of_mem_validJTPerms hσ; have h1 := pairComp_one_pos hσ
  have hw := isWeakComp_iff.mp (isWeakComp_pairComp hσ)
  rw [isWeakComp_iff, sum_fin_split_head hr (pairCompBar nu σ),
    pairCompBar_zero_eq nu σ hr, pairCompBar_one_eq nu σ hr]
  have htail : ∑ j : Fin (nu.parts.card - 2), pairCompBar nu σ ⟨j.1 + 2, by omega⟩ =
      ∑ j : Fin (nu.parts.card - 2), pairComp nu σ ⟨j.1 + 2, by omega⟩ :=
    Finset.sum_congr rfl fun j _ ↦ pairCompBar_tail_eq nu σ (by omega)
  rw [htail, sum_fin_split_head hr (pairComp nu σ)] at *; omega

/-- **Paired Jacobi–Trudi expansion**: for any partition $\nu \vdash n$ with at least two parts,
$s_\nu$ expands over $\mathrm{validJTPerms}(\nu)$ as a signed sum of paired differences
$h_\tau - h_{\overline{\tau}}$. -/
theorem schurPoly_eq_sum_validJTPerms {σ' : Type*} [Fintype σ'] [DecidableEq σ']
    {R : Type*} [CommRing R] {n : ℕ} (nu : n.Partition) (hr : 2 ≤ nu.parts.card) :
    TauCeti.schurPoly σ' R nu =
      ∑ σ ∈ validJTPerms nu, (Equiv.Perm.sign σ : R) •
        (∏ k : Fin nu.parts.card, MvPolynomial.hsymm σ' R (pairComp nu σ k) -
          ∏ k : Fin nu.parts.card, MvPolynomial.hsymm σ' R (pairCompBar nu σ k)) := by
  let M : Matrix (Fin nu.parts.card) (Fin nu.parts.card) (MvPolynomial σ' R) :=
    Matrix.of fun i j ↦ TauCeti.hsymmInt σ' R (jtIndex nu i j)
  have hjt := TauCeti.schurPoly_eq_det_hsymmInt (σ := σ') (R := R) nu (le_refl nu.parts.card)
  change TauCeti.schurPoly σ' R nu = M.det at hjt
  rw [hjt, det_eq_sum_filter_lt_mul_twoByTwoMinor hr M]
  let c₂ : Fin nu.parts.card := ⟨nu.parts.card - 2, by omega⟩
  let c₁ : Fin nu.parts.card := ⟨nu.parts.card - 1, by omega⟩
  let g (σ : Equiv.Perm (Fin nu.parts.card)) : MvPolynomial σ' R :=
    (Equiv.Perm.sign σ : MvPolynomial σ' R) *
      (∏ j : Fin (nu.parts.card - 2), M (σ ⟨j.1, by omega⟩) ⟨j.1, by omega⟩) *
      (M (σ c₂) c₂ * M (σ c₁) c₁ - M (σ c₂) c₁ * M (σ c₁) c₂)
  have hvalid : validJTPerms nu = (Finset.univ.filter fun σ : Equiv.Perm (Fin nu.parts.card) ↦
      σ c₂ < σ c₁).filter fun σ ↦
        ∀ j : Fin (nu.parts.card - 2), 0 ≤ jtIndex nu (σ ⟨j.1, by omega⟩) ⟨j.1, by omega⟩ := by
    ext σ; simp only [mem_validJTPerms_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hr, h⟩⟩
  have hfilt : ∑ σ ∈ (Finset.univ.filter fun σ : Equiv.Perm (Fin nu.parts.card) ↦
        σ c₂ < σ c₁).filter (fun σ ↦ ∀ j : Fin (nu.parts.card - 2),
          0 ≤ jtIndex nu (σ ⟨j.1, by omega⟩) ⟨j.1, by omega⟩), g σ =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin nu.parts.card) ↦ σ c₂ < σ c₁), g σ := by
    refine Finset.sum_filter_of_ne fun σ _ hne ↦ ?_
    by_contra hnot; push Not at hnot; obtain ⟨j₀, hj₀⟩ := hnot
    have hprod0 : ∏ j : Fin (nu.parts.card - 2), M (σ ⟨j.1, by omega⟩) ⟨j.1, by omega⟩ = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀)
        (by simp only [M, Matrix.of_apply, TauCeti.hsymmInt_of_neg hj₀])
    exact hne (by simp only [g, hprod0, mul_zero, zero_mul])
  change (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin nu.parts.card) ↦ σ c₂ < σ c₁), g σ) = _
  rw [← hfilt, ← hvalid]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  have hpos := (mem_validJTPerms_iff.mp hσ).2.2
  have hM : ∀ i j : Fin nu.parts.card, M i j = TauCeti.hsymmInt σ' R (jtIndex nu i j) :=
    fun _ _ ↦ rfl
  have htail : ∀ j : Fin (nu.parts.card - 2), M (σ ⟨j.1, by omega⟩) ⟨j.1, by omega⟩ =
      MvPolynomial.hsymm σ' R (pairComp nu σ ⟨j.1 + 2, by omega⟩) := fun j ↦ by
    rw [hM, ← Int.toNat_of_nonneg (hpos j), ← pairComp_add_two_eq nu σ (by omega),
      TauCeti.hsymmInt_natCast]
  have htail_bar : ∏ j : Fin (nu.parts.card - 2),
        MvPolynomial.hsymm σ' R (pairCompBar nu σ ⟨j.1 + 2, by omega⟩) =
      ∏ j : Fin (nu.parts.card - 2),
        MvPolynomial.hsymm σ' R (pairComp nu σ ⟨j.1 + 2, by omega⟩) :=
    Finset.prod_congr rfl fun j _ ↦ by rw [pairCompBar_tail_eq nu σ (by omega)]
  dsimp only [g]
  rw [Finset.prod_congr rfl (fun j _ ↦ htail j), hM, hM, hM, hM,
    jtIndex_c2_c2_eq hσ, jtIndex_c1_c1_eq hσ, jtIndex_c2_c1_eq hσ, jtIndex_c1_c2_eq hσ,
    TauCeti.hsymmInt_natCast, TauCeti.hsymmInt_natCast, TauCeti.hsymmInt_natCast,
    TauCeti.hsymmInt_natCast,
    prod_fin_split_head hr (fun k ↦ MvPolynomial.hsymm σ' R (pairComp nu σ k)),
    prod_fin_split_head hr (fun k ↦ MvPolynomial.hsymm σ' R (pairCompBar nu σ k)),
    htail_bar, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_intCast]; ring

end JTPairing

/-! ### Schur positivity, polytope monotonicity, and alternating formula -/

section SchurPositivityAndPolytopes

/-- Two-row Jacobi–Trudi identity: for $1 \le b \le a$,
$h_a h_b - h_{a+1} h_{b-1} = s_{(a, b)}$. -/
theorem hsymm_twoRow_diff_eq_schurPoly {σ' : Type*} [Fintype σ'] [DecidableEq σ']
    {R : Type*} [CommRing R] {a b : ℕ} (hb : 1 ≤ b) (hba : b ≤ a) :
    MvPolynomial.hsymm σ' R a * MvPolynomial.hsymm σ' R b -
        MvPolynomial.hsymm σ' R (a + 1) * MvPolynomial.hsymm σ' R (b - 1) =
      TauCeti.schurPoly σ' R (Nat.Partition.twoRow (a + b) b (by omega)) := by
  have hcol : (Nat.Partition.twoRow (a + b) b (by omega)).parts.card ≤ 2 := by
    rw [← YoungDiagram.colLen_zero_ofPartition]
    exact YoungDiagram.colLen_zero_ofPartition_twoRow_le (a + b) b (by omega)
  rw [TauCeti.schurPoly_eq_det_hsymmInt (σ := σ') (R := R) _ hcol, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
    YoungDiagram.rowLen_ofPartition_twoRow_zero, YoungDiagram.rowLen_ofPartition_twoRow_one]
  rw [show ((a + b - b : ℕ) : ℤ) - 0 + 0 = (a : ℤ) by omega,
    show ((a + b - b : ℕ) : ℤ) - 0 + 1 = ((a + 1 : ℕ) : ℤ) by omega,
    show (b : ℤ) - 1 + 0 = ((b - 1 : ℕ) : ℤ) by omega,
    show (b : ℤ) - 1 + 1 = (b : ℤ) by omega,
    TauCeti.hsymmInt_natCast, TauCeti.hsymmInt_natCast,
    TauCeti.hsymmInt_natCast, TauCeti.hsymmInt_natCast]

private theorem list_prod_hsymm_mul_schurPoly_eq_sum {σ' : Type*} [Fintype σ'] [DecidableEq σ'] :
    ∀ (L : List ℕ) {m k : ℕ} (_hk : m + L.sum = k) (α : m.Partition),
      ∃ c : k.Partition → ℕ,
        (L.map (MvPolynomial.hsymm σ' ℤ)).prod * TauCeti.schurPoly σ' ℤ α =
          ∑ γ : k.Partition, (c γ : ℤ) * TauCeti.schurPoly σ' ℤ γ
  | [], m, k, hk, α => by
    simp only [List.sum_nil, add_zero] at hk; subst hk
    exact ⟨fun γ ↦ if γ = α then 1 else 0, by simp⟩
  | d :: L', m, k, hk, α => by
    classical
    simp only [List.sum_cons] at hk
    have ih : ∀ β : (m + d).Partition, ∃ c : k.Partition → ℕ,
        (L'.map (MvPolynomial.hsymm σ' ℤ)).prod * TauCeti.schurPoly σ' ℤ β =
          ∑ γ : k.Partition, (c γ : ℤ) * TauCeti.schurPoly σ' ℤ γ :=
      fun β ↦ list_prod_hsymm_mul_schurPoly_eq_sum L' (m := m + d) (k := k) (by omega) β
    let s : Finset (m + d).Partition := Finset.univ.filter fun β : (m + d).Partition ↦
      (YoungDiagram.ofPartition β).InterlacedBy (YoungDiagram.ofPartition α)
    have hpieri : MvPolynomial.hsymm σ' ℤ d * TauCeti.schurPoly σ' ℤ α =
        ∑ β ∈ s, TauCeti.schurPoly σ' ℤ β := by
      convert TauCeti.hsymm_mul_schurPoly (R := ℤ) (σ := σ') α d
    refine ⟨fun γ ↦ ∑ β ∈ s, (ih β).choose γ, ?_⟩
    rw [List.map_cons, List.prod_cons, mul_assoc, mul_left_comm (MvPolynomial.hsymm σ' ℤ d),
      hpieri, Finset.mul_sum, Finset.sum_congr rfl (fun β _ ↦ (ih β).choose_spec), Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ ↦ by rw [← Finset.sum_mul]; push_cast; rfl

/-- **Schur positivity of paired $h_\tau - h_{\overline{\tau}}$ terms**: for every valid
permutation $\sigma \in \mathrm{validJTPerms}(\nu)$, $h_\tau - h_{\overline{\tau}}$ is a
nonnegative integer linear combination of Schur polynomials. -/
theorem prod_hsymm_pairComp_sub_pairCompBar_eq_sum_schurPoly
    {σ' : Type*} [Fintype σ'] [DecidableEq σ'] {n : ℕ} {nu : n.Partition}
    {σ : Equiv.Perm (Fin nu.parts.card)} (hσ : σ ∈ validJTPerms nu) :
    ∃ c : n.Partition → ℕ,
      ∏ k : Fin nu.parts.card, MvPolynomial.hsymm σ' ℤ (pairComp nu σ k) -
        ∏ k : Fin nu.parts.card, MvPolynomial.hsymm σ' ℤ (pairCompBar nu σ k) =
        ∑ γ : n.Partition, (c γ : ℤ) * TauCeti.schurPoly σ' ℤ γ := by
  have hr := two_le_parts_card_of_mem_validJTPerms hσ
  have hb := pairComp_one_pos hσ; have hba := pairComp_one_le_zero hσ
  let a := pairComp nu σ ⟨0, by omega⟩; let b := pairComp nu σ ⟨1, by omega⟩
  let f : Fin (nu.parts.card - 2) → ℕ := fun j ↦ pairComp nu σ ⟨j.1 + 2, by omega⟩
  let L : List ℕ := List.ofFn f
  have hLprod : (L.map (MvPolynomial.hsymm σ' ℤ)).prod =
      ∏ j : Fin (nu.parts.card - 2), MvPolynomial.hsymm σ' ℤ (f j) := by
    dsimp only [L]; rw [List.map_ofFn, List.prod_ofFn]; rfl
  have hLsum : a + b + L.sum = n := by
    have hsum := isWeakComp_iff.mp (isWeakComp_pairComp hσ)
    rw [sum_fin_split_head hr (pairComp nu σ)] at hsum
    simpa only [L, List.sum_ofFn, f, a, b] using hsum
  obtain ⟨c, hc⟩ := list_prod_hsymm_mul_schurPoly_eq_sum (σ' := σ') L hLsum
    (Nat.Partition.twoRow (a + b) b (by omega))
  refine ⟨c, ?_⟩
  have htail_bar : ∏ j : Fin (nu.parts.card - 2),
        MvPolynomial.hsymm σ' ℤ (pairCompBar nu σ ⟨j.1 + 2, by omega⟩) =
      ∏ j : Fin (nu.parts.card - 2), MvPolynomial.hsymm σ' ℤ (f j) :=
    Finset.prod_congr rfl fun j _ ↦ by rw [pairCompBar_tail_eq nu σ (by omega)]
  rw [prod_fin_split_head hr (fun k ↦ MvPolynomial.hsymm σ' ℤ (pairComp nu σ k)),
    prod_fin_split_head hr (fun k ↦ MvPolynomial.hsymm σ' ℤ (pairCompBar nu σ k)),
    pairCompBar_zero_eq nu σ hr, pairCompBar_one_eq nu σ hr, htail_bar]
  have hfac : MvPolynomial.hsymm σ' ℤ a * MvPolynomial.hsymm σ' ℤ b *
        ∏ j : Fin (nu.parts.card - 2), MvPolynomial.hsymm σ' ℤ (f j) -
      MvPolynomial.hsymm σ' ℤ (a + 1) * MvPolynomial.hsymm σ' ℤ (b - 1) *
        ∏ j : Fin (nu.parts.card - 2), MvPolynomial.hsymm σ' ℤ (f j) =
      (L.map (MvPolynomial.hsymm σ' ℤ)).prod *
        (MvPolynomial.hsymm σ' ℤ a * MvPolynomial.hsymm σ' ℤ b -
          MvPolynomial.hsymm σ' ℤ (a + 1) * MvPolynomial.hsymm σ' ℤ (b - 1)) := by
    rw [hLprod]; ring
  rw [hfac, hsymm_twoRow_diff_eq_schurPoly hb hba, hc]

private noncomputable def kronElem {n : ℕ} (lam mu : n.Partition) :
    TauCeti.symmetricHomogeneousSubmodule (Fin n) ℤ n :=
  TauCeti.internalKroneckerMul (Fin n) ℤ n (by simp)
    ⟨TauCeti.schurPoly (Fin n) ℤ lam, TauCeti.schurPoly_mem_symmetricHomogeneousSubmodule lam⟩
    ⟨TauCeti.schurPoly (Fin n) ℤ mu, TauCeti.schurPoly_mem_symmetricHomogeneousSubmodule mu⟩

private noncomputable def hsymmProdElem {n r : ℕ} (tau : Fin r → ℕ) (htau : IsWeakComp n tau) :
    TauCeti.symmetricHomogeneousSubmodule (Fin n) ℤ n :=
  ⟨∏ k, MvPolynomial.hsymm (Fin n) ℤ (tau k),
    prod_hsymm_mem_symmetricHomogeneousSubmodule tau htau⟩

private theorem hallInner_kronElem_schur {n : ℕ} (lam mu nu : n.Partition) :
    TauCeti.hallInner (Fin n) ℤ n (kronElem lam mu)
      ⟨TauCeti.schurPoly (Fin n) ℤ nu,
        TauCeti.schurPoly_mem_symmetricHomogeneousSubmodule nu⟩ =
      (TauCeti.spechtKroneckerCoeff lam mu nu : ℤ) :=
  TauCeti.hallInner_internalKroneckerMul_schurPoly (by simp) lam mu nu

private theorem hallInner_kronElem_hsymmProdElem {n r : ℕ} (lam mu : n.Partition)
    (tau : Fin r → ℕ) (htau : IsWeakComp n tau) :
    TauCeti.hallInner (Fin n) ℤ n (kronElem lam mu) (hsymmProdElem tau htau) =
      (lrMultitableauCount lam mu tau : ℤ) :=
  hallInner_internalKroneckerMul_prod_hsymm_eq_lrMultitableauCount (by simp) lam mu tau htau

/-- **Monotonicity of Littlewood–Richardson multitableau counts**: for every valid permutation
$\sigma \in \mathrm{validJTPerms}(\nu)$,
$\mathrm{lr}(\lambda, \mu; \overline{\tau}) \le \mathrm{lr}(\lambda, \mu; \tau)$. -/
theorem lrMultitableauCount_pairCompBar_le {n : ℕ} (lam mu : n.Partition)
    {nu : n.Partition} {σ : Equiv.Perm (Fin nu.parts.card)} (hσ : σ ∈ validJTPerms nu) :
    lrMultitableauCount lam mu (pairCompBar nu σ) ≤
      lrMultitableauCount lam mu (pairComp nu σ) := by
  obtain ⟨c, hc⟩ := prod_hsymm_pairComp_sub_pairCompBar_eq_sum_schurPoly (σ' := Fin n) hσ
  let S (γ : n.Partition) : TauCeti.symmetricHomogeneousSubmodule (Fin n) ℤ n :=
    ⟨TauCeti.schurPoly (Fin n) ℤ γ, TauCeti.schurPoly_mem_symmetricHomogeneousSubmodule γ⟩
  have hsub : hsymmProdElem (pairComp nu σ) (isWeakComp_pairComp hσ) -
      hsymmProdElem (pairCompBar nu σ) (isWeakComp_pairCompBar hσ) =
      ∑ γ : n.Partition, (c γ : ℤ) • S γ := by
    apply Subtype.ext
    simpa [hsymmProdElem, S, Submodule.coe_sum, Submodule.coe_smul, smul_eq_mul] using hc
  have hpair := congrArg (TauCeti.hallInner (Fin n) ℤ n (kronElem lam mu)) hsub
  rw [map_sub, map_sum, hallInner_kronElem_hsymmProdElem,
    hallInner_kronElem_hsymmProdElem] at hpair
  have hrhs : 0 ≤ ∑ γ : n.Partition,
      TauCeti.hallInner (Fin n) ℤ n (kronElem lam mu) ((c γ : ℤ) • S γ) :=
    Finset.sum_nonneg fun γ _ ↦ by
      rw [map_smul, smul_eq_mul, hallInner_kronElem_schur]; positivity
  omega

/-- **Monotonicity of column-row polytope integer-point counts**: for every valid permutation
$\sigma \in \mathrm{validJTPerms}(\nu)$,
$\# \mathrm{CR}(\lambda, \mu; \overline{\tau}) \le \# \mathrm{CR}(\lambda, \mu; \tau)$. -/
theorem intPointCount_crPolytope_pairCompBar_le {n : ℕ} (lam mu : n.Partition)
    {nu : n.Partition} {σ : Equiv.Perm (Fin nu.parts.card)} (hσ : σ ∈ validJTPerms nu) :
    intPointCount (crPolytope lam mu (pairCompBar nu σ)) ≤
      intPointCount (crPolytope lam mu (pairComp nu σ)) := by
  rw [← lrMultitableauCount_eq_intPointCount_crPolytope,
    ← lrMultitableauCount_eq_intPointCount_crPolytope]
  exact lrMultitableauCount_pairCompBar_le lam mu hσ

/-- **Paired polytope difference formula**: for any
partitions $\lambda, \mu, \nu \vdash n$ with $2 \le \ell(\nu)$,
$$g(\lambda, \mu, \nu) = \sum_{\sigma \in \mathrm{validJTPerms}(\nu)} \mathrm{sgn}(\sigma)
\left( \# \mathrm{CR}(\lambda, \mu; \tau_\sigma) -
\# \mathrm{CR}(\lambda, \mu; \overline{\tau}_\sigma) \right).$$ -/
theorem spechtKroneckerCoeff_eq_sum_pairComp_diff {n : ℕ} (lam mu nu : n.Partition)
    (hr : 2 ≤ nu.parts.card) :
    (TauCeti.spechtKroneckerCoeff lam mu nu : ℤ) =
      ∑ σ ∈ validJTPerms nu, (Equiv.Perm.sign σ : ℤ) *
        ((intPointCount (crPolytope lam mu (pairComp nu σ)) : ℤ) -
          (intPointCount (crPolytope lam mu (pairCompBar nu σ)) : ℤ)) := by
  let term (σ : {x : Equiv.Perm (Fin nu.parts.card) // x ∈ validJTPerms nu}) :
      TauCeti.symmetricHomogeneousSubmodule (Fin n) ℤ n :=
    (Equiv.Perm.sign σ.1 : ℤ) •
      (hsymmProdElem (pairComp nu σ.1) (isWeakComp_pairComp σ.2) -
       hsymmProdElem (pairCompBar nu σ.1) (isWeakComp_pairCompBar σ.2))
  have hsub : (⟨TauCeti.schurPoly (Fin n) ℤ nu,
        TauCeti.schurPoly_mem_symmetricHomogeneousSubmodule nu⟩ :
          TauCeti.symmetricHomogeneousSubmodule (Fin n) ℤ n) =
      ∑ σ ∈ (validJTPerms nu).attach, term σ := by
    apply Subtype.ext; rw [Submodule.coe_sum]
    change TauCeti.schurPoly (Fin n) ℤ nu =
      ∑ σ ∈ (validJTPerms nu).attach, (term σ : MvPolynomial (Fin n) ℤ)
    rw [schurPoly_eq_sum_validJTPerms (σ' := Fin n) (R := ℤ) nu hr]
    simp only [Int.cast_id]
    rw [← Finset.sum_attach (validJTPerms nu) fun σ ↦ (Equiv.Perm.sign σ : ℤ) •
      (∏ k, MvPolynomial.hsymm (Fin n) ℤ (pairComp nu σ k) -
        ∏ k, MvPolynomial.hsymm (Fin n) ℤ (pairCompBar nu σ k))]; rfl
  have hpair := congrArg (TauCeti.hallInner (Fin n) ℤ n (kronElem lam mu)) hsub
  rw [hallInner_kronElem_schur, map_sum] at hpair
  have hterm : ∀ σ ∈ (validJTPerms nu).attach,
      TauCeti.hallInner (Fin n) ℤ n (kronElem lam mu) (term σ) =
        (Equiv.Perm.sign σ.1 : ℤ) *
          ((intPointCount (crPolytope lam mu (pairComp nu σ.1)) : ℤ) -
            (intPointCount (crPolytope lam mu (pairCompBar nu σ.1)) : ℤ)) := fun σ _ ↦ by
    simp only [term, map_smul, map_sub, smul_eq_mul, hallInner_kronElem_hsymmProdElem,
      lrMultitableauCount_eq_intPointCount_crPolytope]
  rw [hpair, Finset.sum_congr rfl hterm]
  exact Finset.sum_attach (validJTPerms nu) fun σ ↦ (Equiv.Perm.sign σ : ℤ) *
    ((intPointCount (crPolytope lam mu (pairComp nu σ)) : ℤ) -
      (intPointCount (crPolytope lam mu (pairCompBar nu σ)) : ℤ))

/-- **Invariance of column-row polytope counts under equal $h_\tau$**: if $\tau_1, \tau_2$ have
the same part sum and $\prod_k h_{\tau_{1,k}} = \prod_k h_{\tau_{2,k}}$, then
$\# \mathrm{CR}(\lambda, \mu; \tau_1) = \# \mathrm{CR}(\lambda, \mu; \tau_2)$. -/
theorem intPointCount_crPolytope_eq_of_prod_hsymm_eq {n r₁ r₂ : ℕ} (lam mu : n.Partition)
    {tau₁ : Fin r₁ → ℕ} {tau₂ : Fin r₂ → ℕ}
    (hsum : ∑ k : Fin r₁, tau₁ k = ∑ k : Fin r₂, tau₂ k)
    (hprod : ∏ k : Fin r₁, MvPolynomial.hsymm (Fin n) ℤ (tau₁ k) =
      ∏ k : Fin r₂, MvPolynomial.hsymm (Fin n) ℤ (tau₂ k)) :
    intPointCount (crPolytope lam mu tau₁) = intPointCount (crPolytope lam mu tau₂) := by
  rw [← lrMultitableauCount_eq_intPointCount_crPolytope,
    ← lrMultitableauCount_eq_intPointCount_crPolytope]
  by_cases h1 : IsWeakComp n tau₁
  · have h2 : IsWeakComp n tau₂ := isWeakComp_iff.mpr (hsum.symm.trans (isWeakComp_iff.mp h1))
    have hp : hsymmProdElem tau₁ h1 = hsymmProdElem tau₂ h2 := Subtype.ext hprod
    have hpair := congrArg (TauCeti.hallInner (Fin n) ℤ n (kronElem lam mu)) hp
    rw [hallInner_kronElem_hsymmProdElem, hallInner_kronElem_hsymmProdElem] at hpair
    exact Nat.cast_injective (R := ℤ) hpair
  · have h2 : ¬ IsWeakComp n tau₂ :=
      fun h ↦ h1 (isWeakComp_iff.mpr (hsum.trans (isWeakComp_iff.mp h)))
    rw [lrMultitableauCount_eq_zero_of_not_isWeakComp lam mu h1,
      lrMultitableauCount_eq_zero_of_not_isWeakComp lam mu h2]

/-- **Trailing zero-part removal**: appending a zero part leaves
$\# \mathrm{CR}(\lambda, \mu; \tau)$ unchanged. -/
theorem intPointCount_crPolytope_snoc_zero {n r : ℕ} (lam mu : n.Partition) (tau : Fin r → ℕ) :
    intPointCount (crPolytope lam mu (Fin.snoc tau 0)) =
      intPointCount (crPolytope lam mu tau) := by
  refine intPointCount_crPolytope_eq_of_prod_hsymm_eq lam mu ?_ ?_
  · rw [Fin.sum_univ_castSucc]; simp
  · rw [Fin.prod_univ_castSucc]; simp [MvPolynomial.hsymm_zero]

end SchurPositivityAndPolytopes

/-! ### Concrete $\nu = (7, 4, 2, 1)$ expansion -/

section ConcreteExampleNu7421

/-- Concrete partition $\nu = (7, 4, 2, 1) \vdash 14$. -/
def nu7421 : (14 : ℕ).Partition :=
  Nat.Partition.ofSums 14 ({7, 4, 2, 1} : Multiset ℕ) (by decide)

theorem nu7421_def :
    nu7421 = Nat.Partition.ofSums 14 ({7, 4, 2, 1} : Multiset ℕ) (by decide) := (rfl)

theorem nu7421_parts : nu7421.parts = ({7, 4, 2, 1} : Multiset ℕ) := by
  rw [nu7421_def, Nat.Partition.ofSums_parts]
  refine Multiset.filter_eq_self.mpr fun x hx ↦ ?_
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> decide

theorem nu7421_parts_card : nu7421.parts.card = 4 := by rw [nu7421_parts]; decide

private theorem sort_parts_nu7421 : nu7421.parts.sort (· ≥ ·) = [7, 4, 2, 1] := by
  rw [nu7421_parts, Multiset.insert_eq_cons, Multiset.insert_eq_cons, Multiset.insert_eq_cons,
    Multiset.sort_cons _ _ _ (by simp), Multiset.sort_cons _ _ _ (by simp),
    Multiset.sort_cons _ _ _ (by simp), Multiset.sort_singleton]

private theorem rowLen_nu7421 (i : Fin 4) :
    (YoungDiagram.ofPartition nu7421).rowLen i.1 = ![7, 4, 2, 1] i := by
  rw [YoungDiagram.rowLen_ofPartition, sort_parts_nu7421]; fin_cases i <;> rfl

/-- Explicit Jacobi–Trudi $2 \times 2$ paired expansion of $s_{(7, 4, 2, 1)}$ in $14$ variables. -/
theorem schurPoly_nu7421 :
    let hp {r : ℕ} (tau : Fin r → ℕ) : MvPolynomial (Fin 14) ℤ :=
      ∏ k : Fin r, MvPolynomial.hsymm (Fin 14) ℤ (tau k)
    TauCeti.schurPoly (Fin 14) ℤ nu7421 =
      (hp ![2, 1, 7, 4] - hp ![3, 0, 7, 4]) - (hp ![5, 1, 7, 1] - hp ![6, 0, 7, 1]) -
      (hp ![2, 1, 8, 3] - hp ![3, 0, 8, 3]) + (hp ![9, 1, 3, 1] - hp ![10, 0, 3, 1]) +
      (hp ![5, 1, 8] - hp ![6, 0, 8]) - (hp ![9, 1, 4] - hp ![10, 0, 4]) := by
  intro hp
  let h := MvPolynomial.hsymm (Fin 14) ℤ
  let M : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 14) ℤ) := Matrix.of fun i j : Fin 4 ↦
    TauCeti.hsymmInt (Fin 14) ℤ (((YoungDiagram.ofPartition nu7421).rowLen i.1 : ℤ) - i.1 + j.1)
  let Nval : Fin 4 → Fin 4 → ℕ :=
    ![![7, 8, 9, 10], ![3, 4, 5, 6], ![0, 1, 2, 3], ![0, 0, 0, 1]]
  let N : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 14) ℤ) :=
    Matrix.of fun i j ↦ if i.1 = 3 ∧ j.1 < 2 then 0 else h (Nval i j)
  have hMN : M = N := by
    refine Matrix.ext fun i j ↦ ?_; simp only [M, N, Matrix.of_apply, rowLen_nu7421]
    split_ifs with hlt
    · have hneg : ∀ a b : Fin 4, a.1 = 3 ∧ b.1 < 2 →
          (((![7, 4, 2, 1] : Fin 4 → ℕ) a : ℤ) - a.1 + b.1) < 0 := by decide
      exact TauCeti.hsymmInt_of_neg (hneg i j hlt)
    · have heq : ∀ a b : Fin 4, ¬ (a.1 = 3 ∧ b.1 < 2) →
          (((![7, 4, 2, 1] : Fin 4 → ℕ) a : ℤ) - a.1 + b.1) = (Nval a b : ℤ) := by decide
      rw [heq i j hlt, TauCeti.hsymmInt_natCast]
  rw [TauCeti.schurPoly_eq_det_hsymmInt (σ := Fin 14) (R := ℤ) nu7421 nu7421_parts_card.le]
  change M.det = _
  rw [hMN, det_eq_sum_filter_lt_mul_twoByTwoMinor (r := 4) (by decide) N]
  let F := Finset.univ.filter fun σ : Equiv.Perm (Fin 4) ↦ σ ⟨2, by decide⟩ < σ ⟨3, by decide⟩
  let s₁ : Equiv.Perm (Fin 4) := 1; let s₂ := Equiv.swap (1 : Fin 4) 2
  let s₃ := Equiv.swap (0 : Fin 4) 1; let s₄ := Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 2
  let s₅ := Equiv.swap (1 : Fin 4) 2 * Equiv.swap 0 1; let s₆ := Equiv.swap (0 : Fin 4) 2
  let S6 : Finset (Equiv.Perm (Fin 4)) := {s₁, s₂, s₃, s₄, s₅, s₆}
  have hsub : S6 ⊆ F := by decide
  have hzero : ∀ σ ∈ F, σ ∉ S6 →
      (Equiv.Perm.sign σ : ℤ) * (∏ j : Fin 2, N (σ ⟨j.1, by omega⟩) ⟨j.1, by omega⟩) *
        (N (σ ⟨2, by decide⟩) ⟨2, by decide⟩ * N (σ ⟨3, by decide⟩) ⟨3, by decide⟩ -
          N (σ ⟨2, by decide⟩) ⟨3, by decide⟩ * N (σ ⟨3, by decide⟩) ⟨2, by decide⟩) = 0 := by
    have hkill : ∀ σ ∈ F, σ ∉ S6 → σ 0 = 3 ∨ σ 1 = 3 := by decide
    have hkp : ∀ (σ : Equiv.Perm (Fin 4)) (k : Fin 2), (σ ⟨k.1, by omega⟩).1 = 3 →
        ∏ j : Fin 2, N (σ ⟨j.1, by omega⟩) ⟨j.1, by omega⟩ = 0 := fun σ k hk ↦
      Finset.prod_eq_zero (Finset.mem_univ k) (by
        simp only [N, Matrix.of_apply, hk]
        exact ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨trivial, k.isLt⟩ hnot)
    intro σ hmem hnot; rcases hkill σ hmem hnot with h0 | h1
    · rw [hkp σ 0 (congrArg Fin.val h0), mul_zero, zero_mul]
    · rw [hkp σ 1 (congrArg Fin.val h1), mul_zero, zero_mul]
  change (∑ σ ∈ F, _) = _; rw [← Finset.sum_subset hsub hzero]; dsimp only [S6]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have hterm : ∀ (σ : Equiv.Perm (Fin 4)) (sg : ℤ) (a b c d e f : ℕ),
      ((Equiv.Perm.sign σ : ℤ) = sg ∧ (σ 0).1 ≠ 3 ∧ (σ 1).1 ≠ 3 ∧
        Nval (σ 0) 0 = a ∧ Nval (σ 1) 1 = b ∧ Nval (σ 2) 2 = c ∧
        Nval (σ 3) 3 = d ∧ Nval (σ 2) 3 = e ∧ Nval (σ 3) 2 = f) →
      (Equiv.Perm.sign σ : ℤ) * (∏ j : Fin 2, N (σ ⟨j.1, by omega⟩) ⟨j.1, by omega⟩) *
        (N (σ ⟨2, by decide⟩) ⟨2, by decide⟩ * N (σ ⟨3, by decide⟩) ⟨3, by decide⟩ -
         N (σ ⟨2, by decide⟩) ⟨3, by decide⟩ * N (σ ⟨3, by decide⟩) ⟨2, by decide⟩) =
        sg * (h a * h b) * (h c * h d - h e * h f) := by
    rintro σ sg a b c d e f ⟨hsg, h0, h1, ha, hb, hc, hd, he, hf⟩
    have hN : ∀ (i j : Fin 4), ((σ i).1 ≠ 3 ∨ ¬ j.1 < 2) → N (σ i) j = h (Nval (σ i) j) :=
      fun i j hij ↦ by
        simp only [N, Matrix.of_apply]; exact ite_eq_right_iff.mpr fun hx ↦ by omega
    rw [Fin.prod_univ_two, hsg]
    change sg * (N (σ 0) 0 * N (σ 1) 1) *
        (N (σ 2) 2 * N (σ 3) 3 - N (σ 2) 3 * N (σ 3) 2) = _
    rw [hN 0 0 (.inl h0), hN 1 1 (.inl h1), hN 2 2 (.inr (by decide)),
      hN 3 3 (.inr (by decide)), hN 2 3 (.inr (by decide)), hN 3 2 (.inr (by decide)),
      ha, hb, hc, hd, he, hf]
  rw [hterm s₁ 1 7 4 2 1 3 0 (by decide), hterm s₂ (-1) 7 1 5 1 6 0 (by decide),
    hterm s₃ (-1) 3 8 2 1 3 0 (by decide), hterm s₄ 1 3 1 9 1 10 0 (by decide),
    hterm s₅ 1 0 8 5 1 6 0 (by decide), hterm s₆ (-1) 0 4 9 1 10 0 (by decide)]
  simp only [hp, Fin.prod_univ_three, Fin.prod_univ_four, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, h, MvPolynomial.hsymm_zero]
  ring

/-- Explicit polytope difference formula for $g(\lambda, \mu, (7, 4, 2, 1))$ for all
$\lambda, \mu \vdash 14$. -/
theorem spechtKroneckerCoeff_nu7421 (lam mu : (14 : ℕ).Partition) :
    (TauCeti.spechtKroneckerCoeff lam mu nu7421 : ℤ) =
      ((intPointCount (crPolytope lam mu ![2, 1, 7, 4]) : ℤ) -
        (intPointCount (crPolytope lam mu ![3, 0, 7, 4]) : ℤ)) -
      ((intPointCount (crPolytope lam mu ![5, 1, 7, 1]) : ℤ) -
        (intPointCount (crPolytope lam mu ![6, 0, 7, 1]) : ℤ)) -
      ((intPointCount (crPolytope lam mu ![2, 1, 8, 3]) : ℤ) -
        (intPointCount (crPolytope lam mu ![3, 0, 8, 3]) : ℤ)) +
      ((intPointCount (crPolytope lam mu ![9, 1, 3, 1]) : ℤ) -
        (intPointCount (crPolytope lam mu ![10, 0, 3, 1]) : ℤ)) +
      ((intPointCount (crPolytope lam mu ![5, 1, 8]) : ℤ) -
        (intPointCount (crPolytope lam mu ![6, 0, 8]) : ℤ)) -
      ((intPointCount (crPolytope lam mu ![9, 1, 4]) : ℤ) -
        (intPointCount (crPolytope lam mu ![10, 0, 4]) : ℤ)) := by
  let P {r : ℕ} (tau : Fin r → ℕ) (htau : ∑ k, tau k = 14 := by decide) :=
    hsymmProdElem tau (isWeakComp_iff.mpr htau)
  have hP : ∀ {r : ℕ} (tau : Fin r → ℕ) (htau : ∑ k, tau k = 14),
      TauCeti.hallInner (Fin 14) ℤ 14 (kronElem lam mu) (P tau htau) =
        (intPointCount (crPolytope lam mu tau) : ℤ) := fun tau htau ↦ by
    dsimp only [P]
    rw [hallInner_kronElem_hsymmProdElem, lrMultitableauCount_eq_intPointCount_crPolytope]
  have hsub : (⟨TauCeti.schurPoly (Fin 14) ℤ nu7421,
        TauCeti.schurPoly_mem_symmetricHomogeneousSubmodule nu7421⟩ :
          TauCeti.symmetricHomogeneousSubmodule (Fin 14) ℤ 14) =
      (P ![2, 1, 7, 4] - P ![3, 0, 7, 4]) - (P ![5, 1, 7, 1] - P ![6, 0, 7, 1]) -
      (P ![2, 1, 8, 3] - P ![3, 0, 8, 3]) + (P ![9, 1, 3, 1] - P ![10, 0, 3, 1]) +
      (P ![5, 1, 8] - P ![6, 0, 8]) - (P ![9, 1, 4] - P ![10, 0, 4]) := by
    apply Subtype.ext
    simpa only [Submodule.coe_add, Submodule.coe_sub, P, hsymmProdElem] using schurPoly_nu7421
  have hpair := congrArg (TauCeti.hallInner (Fin 14) ℤ 14 (kronElem lam mu)) hsub
  rw [hallInner_kronElem_schur] at hpair; simp only [map_add, map_sub, hP] at hpair; exact hpair

end ConcreteExampleNu7421

end Papers.arxiv_2510_16278
