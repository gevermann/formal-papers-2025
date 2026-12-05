module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Bravyi, David Gosset, Vojtech
   Havlicek, Louis Schatzki, "Classical and quantum algorithms for characters of the symmetric
   group", arXiv:2501.12579, https://arxiv.org/abs/2501.12579. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_12579.FrobeniusFormula
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import TauCeti.RepresentationTheory.Symmetric.ClassSize
import TauCeti.RepresentationTheory.Symmetric.Specht.Orthogonality

/-!
# Section 3 (Part 2): Spin-Chain Truncation, Finite Jordan–Wigner, and `|ψ_g⟩`

This module formalizes the second half of Section 3 (`sec:spin_chain`) and the spin-chain state
identities of Section 4 (`sec:classical`) of Bravyi–Gosset–Havlicek–Schatzki (`arXiv:2501.12579`):

* **Lemma 1 (`lemma:truncate`)**: truncation of infinite-chain current-operator matrix elements
  (`truncate_currentOpProd_matrix_elem` and `truncate_currentOpProd_perm`).
* Finite `L`-qubit Jordan–Wigner matrix entries, Pauli-string expansion of `a_{k+ℓ}† a_k`
  (`Eq. 515`), and bridge between `finCurrentOpProd` and infinite-chain `currentOpProd`.
* **Eq. `Frob3`**: `χ_λ(g) = ⟨x_{λ+τ} | ∏ J_{ν_j} | 1^n 0^n⟩ = ⟨x_{λ+τ} | ψ_g⟩`.
* **Eqs. `586–593`**: support characterization of `|ψ_g⟩`, squared norm identity
  `‖ψ_g‖² = ∑_{λ ⊢ n} χ_λ(g)² = |E_g|`, and explicit cycle-multiplicity product formula
  `|E_g| = ∏_{ℓ=1}^n (a_ℓ!) ℓ^{a_ℓ}`.
-/

public section

namespace Papers.arxiv_2501_12579

open scoped BigOperators ComplexConjugate
open Finset Matrix

/-! ### Part 1: Lemma 1 — Truncation of the infinite spin chain (`lemma:truncate`) -/

/-- Distance potential `Φ_{i*}(S) = ∑_{k ∈ S, k ≤ i*} (i* + 1 - k)` tracking occupied modes at or
to the left of `i*`; strictly decreases whenever a fermion hops from `k ≤ i*`. -/
private def leftPotential (iStar : ℤ) (S : Finset ℤ) : ℕ :=
  ∑ k ∈ S.filter (· ≤ iStar), (iStar + 1 - k).toNat

private theorem leftPotential_hop_le {iStar k : ℤ} {ℓ : ℕ} (hℓ : 0 < ℓ) {S : Finset ℤ}
    (hk : k ∈ S) (hk' : k + (ℓ : ℤ) ∉ S) :
    leftPotential iStar (insert (k + (ℓ : ℤ)) (S.erase k)) ≤ leftPotential iStar S ∧
      (k ≤ iStar →
        leftPotential iStar (insert (k + (ℓ : ℤ)) (S.erase k)) < leftPotential iStar S) := by
  by_cases hki : k ≤ iStar
  · have hmem_le : k ∈ S.filter (· ≤ iStar) := Finset.mem_filter.mpr ⟨hk, hki⟩
    have hpos : 0 < (iStar + 1 - k).toNat := by omega
    by_cases hkl : k + (ℓ : ℤ) ≤ iStar
    · have hfilt :
          (insert (k + (ℓ : ℤ)) (S.erase k)).filter (· ≤ iStar) =
            insert (k + (ℓ : ℤ)) ((S.filter (· ≤ iStar)).erase k) := by
        ext x
        simp only [mem_filter, mem_insert, mem_erase]
        constructor
        · rintro ⟨rfl | ⟨hne, hx⟩, hxi⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hne, hx, hxi⟩
        · rintro (rfl | ⟨hne, hx, hxi⟩)
          · exact ⟨Or.inl rfl, hkl⟩
          · exact ⟨Or.inr ⟨hne, hx⟩, hxi⟩
      have hnotmem : k + (ℓ : ℤ) ∉ (S.filter (· ≤ iStar)).erase k := fun h =>
        hk' (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).1
      have hsum_er := Finset.sum_erase_add (S.filter (· ≤ iStar))
        (fun x => (iStar + 1 - x).toNat) hmem_le
      have hlt_term : (iStar + 1 - (k + (ℓ : ℤ))).toNat < (iStar + 1 - k).toNat := by omega
      have hstrict :
          leftPotential iStar (insert (k + (ℓ : ℤ)) (S.erase k)) < leftPotential iStar S := by
        rw [leftPotential, hfilt, Finset.sum_insert hnotmem, leftPotential, ← hsum_er]
        omega
      exact ⟨hstrict.le, fun _ => hstrict⟩
    · have hfilt :
          (insert (k + (ℓ : ℤ)) (S.erase k)).filter (· ≤ iStar) =
            (S.filter (· ≤ iStar)).erase k := by
        ext x
        simp only [mem_filter, mem_insert, mem_erase]
        constructor
        · rintro ⟨rfl | ⟨hne, hx⟩, hxi⟩
          · omega
          · exact ⟨hne, hx, hxi⟩
        · rintro ⟨hne, hx, hxi⟩
          exact ⟨Or.inr ⟨hne, hx⟩, hxi⟩
      have hsum_er := Finset.sum_erase_add (S.filter (· ≤ iStar))
        (fun x => (iStar + 1 - x).toNat) hmem_le
      have hstrict :
          leftPotential iStar (insert (k + (ℓ : ℤ)) (S.erase k)) < leftPotential iStar S := by
        rw [leftPotential, hfilt, leftPotential, ← hsum_er]
        omega
      exact ⟨hstrict.le, fun _ => hstrict⟩
  · have hfilt :
        (insert (k + (ℓ : ℤ)) (S.erase k)).filter (· ≤ iStar) = S.filter (· ≤ iStar) := by
      ext x
      simp only [mem_filter, mem_insert, mem_erase]
      constructor
      · rintro ⟨rfl | ⟨_, hx⟩, hxi⟩
        · omega
        · exact ⟨hx, hxi⟩
      · rintro ⟨hx, hxi⟩
        exact ⟨Or.inr ⟨by omega, hx⟩, hxi⟩
    have heq : leftPotential iStar (insert (k + (ℓ : ℤ)) (S.erase k)) = leftPotential iStar S := by
      rw [leftPotential, hfilt, leftPotential]
    exact ⟨heq.le, fun h => absurd h hki⟩

private theorem currentOp_preserves_potential_lt {iStar : ℤ} {B ℓ : ℕ} (hℓ : 0 < ℓ)
    {φ : FockSpace} (hφ : ∀ S ∈ φ.support, leftPotential iStar S < B) :
    ∀ T ∈ (currentOp ℓ φ).support, leftPotential iStar T < B := by
  intro T hT
  rw [fock_eq_sum_ket φ, map_sum] at hT
  obtain ⟨S, hS, hST⟩ := exists_mem_support_sum_fock hT
  rw [map_smul, currentOp_ket, Finset.smul_sum] at hST
  obtain ⟨k, _, hTk⟩ := exists_mem_support_sum_fock hST
  rw [fermionCre_fermionAnn_ket_of_lt (by omega : k < k + (ℓ : ℤ))] at hTk
  split_ifs at hTk with hcond
  · rw [smul_smul] at hTk
    have hTeq : T = insert (k + (ℓ : ℤ)) (S.erase k) := mem_support_smul_fockKet_eq hTk
    subst hTeq
    exact lt_of_le_of_lt (leftPotential_hop_le hℓ hcond.1 hcond.2).1 (hφ S hS)
  · simp at hTk

private theorem truncCurrentOp_preserves_potential_eq {iStar : ℤ} {B ℓ : ℕ} (hℓ : 0 < ℓ)
    {φ : FockSpace} (hφ : ∀ S ∈ φ.support, leftPotential iStar S = B) :
    ∀ T ∈ (truncCurrentOp iStar ℓ φ).support, leftPotential iStar T = B := by
  intro T hT
  rw [fock_eq_sum_ket φ, map_sum] at hT
  obtain ⟨S, hS, hST⟩ := exists_mem_support_sum_fock hT
  rw [map_smul, truncCurrentOp_ket, Finset.smul_sum] at hST
  obtain ⟨k, hk, hTk⟩ := exists_mem_support_sum_fock hST
  have hki : iStar < k := (Finset.mem_filter.mp hk).2
  rw [fermionCre_fermionAnn_ket_of_lt (by omega : k < k + (ℓ : ℤ))] at hTk
  split_ifs at hTk with hcond
  · rw [smul_smul] at hTk
    have hTeq : T = insert (k + (ℓ : ℤ)) (S.erase k) := mem_support_smul_fockKet_eq hTk
    subst hTeq
    have hfilt :
        (insert (k + (ℓ : ℤ)) (S.erase k)).filter (· ≤ iStar) = S.filter (· ≤ iStar) := by
      ext x
      simp only [mem_filter, mem_insert, mem_erase]
      constructor
      · rintro ⟨rfl | ⟨_, hx⟩, hxi⟩
        · omega
        · exact ⟨hx, hxi⟩
      · rintro ⟨hx, hxi⟩
        exact ⟨Or.inr ⟨by omega, hx⟩, hxi⟩
    rw [leftPotential, hfilt, ← leftPotential, hφ S hS]
  · simp at hTk

private theorem currentOp_sub_truncCurrentOp_potential_lt {iStar : ℤ} {ℓ : ℕ} (hℓ : 0 < ℓ)
    {S : Finset ℤ} :
    ∀ T ∈ (currentOp ℓ (fockKet S) - truncCurrentOp iStar ℓ (fockKet S)).support,
      leftPotential iStar T < leftPotential iStar S := by
  have hdiff :
      currentOp ℓ (fockKet S) - truncCurrentOp iStar ℓ (fockKet S) =
        ∑ k ∈ S.filter (· ≤ iStar), fermionCre (k + (ℓ : ℤ)) (fermionAnn k (fockKet S)) := by
    rw [currentOp_ket, truncCurrentOp_ket]
    have hpart : S = S.filter (· ≤ iStar) ∪ S.filter (iStar < ·) := by
      ext k
      simp only [mem_union, mem_filter]
      constructor
      · intro hk
        rcases le_or_gt k iStar with h | h
        · exact Or.inl ⟨hk, h⟩
        · exact Or.inr ⟨hk, h⟩
      · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
    have hdisj : Disjoint (S.filter (· ≤ iStar)) (S.filter (iStar < ·)) := by
      rw [Finset.disjoint_left]
      intro k h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    have hsum :
        ∑ k ∈ S, fermionCre (k + (ℓ : ℤ)) (fermionAnn k (fockKet S)) =
          ∑ k ∈ S.filter (· ≤ iStar), fermionCre (k + (ℓ : ℤ)) (fermionAnn k (fockKet S)) +
          ∑ k ∈ S.filter (iStar < ·), fermionCre (k + (ℓ : ℤ)) (fermionAnn k (fockKet S)) := by
      rw [← Finset.sum_union hdisj, ← hpart]
    rw [hsum, add_sub_cancel_right]
  intro T hT
  rw [hdiff] at hT
  obtain ⟨k, hk, hTk⟩ := exists_mem_support_sum_fock hT
  have hki : k ≤ iStar := (Finset.mem_filter.mp hk).2
  rw [fermionCre_fermionAnn_ket_of_lt (by omega : k < k + (ℓ : ℤ))] at hTk
  split_ifs at hTk with hcond
  · have hTeq : T = insert (k + (ℓ : ℤ)) (S.erase k) := mem_support_smul_fockKet_eq hTk
    subst hTeq
    exact (leftPotential_hop_le hℓ hcond.1 hcond.2).2 hki
  · simp at hTk

/-- **Eq. `truncate1` of Lemma 1**: if `X` and `Y` agree on all modes `i ≤ i*`, then replacing
each `J_{ν_j}` with `J̃_{ν_j} = ∑_{k > i*} a_{k+ν_j}† a_k` leaves the matrix element unchanged. -/
theorem fockInner_currentOpProd_eq_truncCurrentOpProd {iStar : ℤ} {ν : List ℕ}
    (hν : ∀ ℓ ∈ ν, 0 < ℓ) {X Y : Finset ℤ}
    (hagree : ∀ i : ℤ, i ≤ iStar → (i ∈ X ↔ i ∈ Y)) :
    fockInner (fockKet Y) (currentOpProd ν (fockKet X)) =
      fockInner (fockKet Y) (truncCurrentOpProd iStar ν (fockKet X)) := by
  have hpot_eq : leftPotential iStar Y = leftPotential iStar X := by
    have hfilt : Y.filter (· ≤ iStar) = X.filter (· ≤ iStar) := by
      ext i
      simp only [mem_filter]
      exact ⟨fun ⟨hi, hle⟩ => ⟨(hagree i hle).mpr hi, hle⟩,
        fun ⟨hi, hle⟩ => ⟨(hagree i hle).mp hi, hle⟩⟩
    rw [leftPotential, hfilt, leftPotential]
  have hsupp :
      ∀ (l : List ℕ), (∀ ℓ ∈ l, 0 < ℓ) →
        (∀ T ∈ (truncCurrentOpProd iStar l (fockKet X)).support,
          leftPotential iStar T = leftPotential iStar X) ∧
        (∀ T ∈ (currentOpProd l (fockKet X) - truncCurrentOpProd iStar l (fockKet X)).support,
          leftPotential iStar T < leftPotential iStar X) := by
    intro l
    induction l with
    | nil =>
      intro _
      refine ⟨?_, ?_⟩
      · intro T hT
        rw [truncCurrentOpProd_nil, LinearMap.id_apply] at hT
        rw [mem_support_fockKet_eq hT]
      · simp
    | cons ℓ tl ih =>
      intro hl
      have hℓ : 0 < ℓ := hl ℓ List.mem_cons_self
      obtain ⟨ih_tr, ih_diff⟩ := ih fun r hr => hl r (List.mem_cons_of_mem ℓ hr)
      refine ⟨?_, ?_⟩
      · rw [truncCurrentOpProd_cons, LinearMap.comp_apply]
        exact truncCurrentOp_preserves_potential_eq hℓ ih_tr
      · intro T hT
        have hdecomp :
            currentOpProd (ℓ :: tl) (fockKet X) - truncCurrentOpProd iStar (ℓ :: tl) (fockKet X) =
              currentOp ℓ (currentOpProd tl (fockKet X) -
                truncCurrentOpProd iStar tl (fockKet X)) +
              (currentOp ℓ (truncCurrentOpProd iStar tl (fockKet X)) -
                truncCurrentOp iStar ℓ (truncCurrentOpProd iStar tl (fockKet X))) := by
          simp only [currentOpProd_cons, truncCurrentOpProd_cons, LinearMap.comp_apply, map_sub]
          abel
        rw [hdecomp] at hT
        rcases Finset.mem_union.mp (Finsupp.support_add hT) with h1 | h2
        · exact currentOp_preserves_potential_lt hℓ ih_diff T h1
        · let ψ := truncCurrentOpProd iStar tl (fockKet X)
          have hsub_sum :
              currentOp ℓ ψ - truncCurrentOp iStar ℓ ψ =
                ∑ S ∈ ψ.support,
                  ψ S • (currentOp ℓ (fockKet S) - truncCurrentOp iStar ℓ (fockKet S)) := by
            conv_lhs => rw [fock_eq_sum_ket ψ]
            rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [map_smul, map_smul, smul_sub]
          rw [show currentOp ℓ (truncCurrentOpProd iStar tl (fockKet X)) -
              truncCurrentOp iStar ℓ (truncCurrentOpProd iStar tl (fockKet X)) =
              currentOp ℓ ψ - truncCurrentOp iStar ℓ ψ from rfl, hsub_sum] at h2
          obtain ⟨S, hS, hTS⟩ := exists_mem_support_sum_fock h2
          have hT' : T ∈ (currentOp ℓ (fockKet S) - truncCurrentOp iStar ℓ (fockKet S)).support :=
            Finsupp.support_smul hTS
          have hlt := currentOp_sub_truncCurrentOp_potential_lt (iStar := iStar) hℓ T hT'
          rwa [ih_tr S hS] at hlt
  have hYnot :
      Y ∉ (currentOpProd ν (fockKet X) - truncCurrentOpProd iStar ν (fockKet X)).support := by
    intro hY
    have hlt := (hsupp ν hν).2 Y hY
    omega
  have h0 := Finsupp.notMem_support_iff.mp hYnot
  simp only [fockInner_ket_left]
  exact sub_eq_zero.mp h0

private noncomputable def unionLeftMap (L : Finset ℤ) : FockSpace →ₗ[ℂ] FockSpace :=
  Finsupp.lsum ℂ fun S => LinearMap.smulRight (LinearMap.id : ℂ →ₗ[ℂ] ℂ) (fockKet (L ∪ S))

private theorem unionLeftMap_ket (L S : Finset ℤ) :
    unionLeftMap L (fockKet S) = fockKet (L ∪ S) := by
  have h : fockKet S = Finsupp.single S (1 : ℂ) := by
    ext T
    rw [fockKet_apply, Finsupp.single_apply]
  rw [h]
  simp [unionLeftMap]

private theorem truncCurrentOp_unionLeft {iStar : ℤ} {ℓ : ℕ} (hℓ : 0 < ℓ)
    {L S' : Finset ℤ} (hL : ∀ x ∈ L, x ≤ iStar) :
    truncCurrentOp iStar ℓ (fockKet (L ∪ S')) =
      unionLeftMap L (truncCurrentOp iStar ℓ (fockKet S')) := by
  rw [truncCurrentOp_ket, truncCurrentOp_ket, map_sum]
  have hfilt : (L ∪ S').filter (iStar < ·) = S'.filter (iStar < ·) := by
    ext x
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hx | hx, hgt⟩
      · have := hL x hx; omega
      · exact ⟨hx, hgt⟩
    · rintro ⟨hx, hgt⟩
      exact ⟨Or.inr hx, hgt⟩
  rw [hfilt]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hki : iStar < k := (Finset.mem_filter.mp hk).2
  have hkS' : k ∈ S' := (Finset.mem_filter.mp hk).1
  rw [fermionCre_fermionAnn_ket_of_lt (by omega : k < k + (ℓ : ℤ)),
    fermionCre_fermionAnn_ket_of_lt (by omega : k < k + (ℓ : ℤ))]
  have hmem1 : k ∈ L ∪ S' ↔ k ∈ S' := by
    simp only [mem_union, or_iff_right_iff_imp]
    intro h; have := hL k h; omega
  have hmem2 : k + (ℓ : ℤ) ∉ L ∪ S' ↔ k + (ℓ : ℤ) ∉ S' := by
    simp only [mem_union, not_or]
    have hnotL : k + (ℓ : ℤ) ∉ L := fun h => by have := hL _ h; omega
    simp [hnotL]
  by_cases hk' : k + (ℓ : ℤ) ∉ S'
  · rw [ite_eq_left ⟨hmem1.mpr hkS', hmem2.mpr hk'⟩, ite_eq_left ⟨hkS', hk'⟩,
      map_smul, unionLeftMap_ket]
    congr 2
    · congr 1
      ext x
      simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨hx | hx, h1, h2⟩
        · have := hL x hx; omega
        · exact ⟨hx, h1, h2⟩
      · rintro ⟨hx, h1, h2⟩
        exact ⟨Or.inr hx, h1, h2⟩
    · ext x
      simp only [mem_insert, mem_erase, mem_union]
      constructor
      · rintro (rfl | ⟨hne, hx | hx⟩)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl hx
        · exact Or.inr (Or.inr ⟨hne, hx⟩)
      · rintro (hx | rfl | ⟨hne, hx⟩)
        · exact Or.inr ⟨by have := hL x hx; omega, Or.inl hx⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, Or.inr hx⟩
  · rw [ite_eq_right (fun h => hk' (hmem2.mp h.2)), ite_eq_right (fun h => hk' h.2), map_zero]

/-- **Lemma 1 (`lemma:truncate`, `main.tex:419-452`)**: if `X, Y : Finset ℤ` agree on all sites
`i ≤ i*` and `X' = X.filter (i* < ·)`, `Y' = Y.filter (i* < ·)` are obtained by zeroing all bits
`i ≤ i*`, then for every list `ν` of positive cycle lengths,
`⟨Y | ∏_j J_{ν_j} | X⟩ = ⟨Y' | ∏_j J_{ν_j} | X'⟩`. -/
theorem truncate_currentOpProd_matrix_elem {iStar : ℤ} {ν : List ℕ}
    (hν : ∀ ℓ ∈ ν, 0 < ℓ) {X Y : Finset ℤ}
    (hagree : ∀ i : ℤ, i ≤ iStar → (i ∈ X ↔ i ∈ Y)) :
    fockInner (fockKet Y) (currentOpProd ν (fockKet X)) =
      fockInner (fockKet (Y.filter (iStar < ·)))
        (currentOpProd ν (fockKet (X.filter (iStar < ·)))) := by
  let L : Finset ℤ := X.filter (· ≤ iStar)
  let X' : Finset ℤ := X.filter (iStar < ·)
  let Y' : Finset ℤ := Y.filter (iStar < ·)
  have hL : ∀ x ∈ L, x ≤ iStar := fun x hx => (Finset.mem_filter.mp hx).2
  have hX' : ∀ x ∈ X', iStar < x := fun x hx => (Finset.mem_filter.mp hx).2
  have hY' : ∀ x ∈ Y', iStar < x := fun x hx => (Finset.mem_filter.mp hx).2
  have hX_split : X = L ∪ X' := by
    ext x
    simp only [L, X', mem_union, mem_filter]
    constructor
    · intro hx
      rcases le_or_gt x iStar with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hY_split : Y = L ∪ Y' := by
    ext x
    simp only [L, Y', mem_union, mem_filter]
    constructor
    · intro hx
      rcases le_or_gt x iStar with h | h
      · exact Or.inl ⟨(hagree x h).mpr hx, h⟩
      · exact Or.inr ⟨hx, h⟩
    · rintro (⟨hx, hle⟩ | ⟨hx, _⟩)
      · exact (hagree x hle).mp hx
      · exact hx
  have hagree' : ∀ i : ℤ, i ≤ iStar → (i ∈ X' ↔ i ∈ Y') := by
    intro i hi
    simp only [X', Y', mem_filter]
    exact ⟨fun ⟨_, h⟩ => by omega, fun ⟨_, h⟩ => by omega⟩
  rw [fockInner_currentOpProd_eq_truncCurrentOpProd hν hagree,
    fockInner_currentOpProd_eq_truncCurrentOpProd hν hagree']
  have hcomm :
      ∀ (l : List ℕ), (∀ ℓ ∈ l, 0 < ℓ) →
        truncCurrentOpProd iStar l (fockKet (L ∪ X')) =
          unionLeftMap L (truncCurrentOpProd iStar l (fockKet X')) ∧
        ∀ S ∈ (truncCurrentOpProd iStar l (fockKet X')).support, ∀ x ∈ S, iStar < x := by
    intro l
    induction l with
    | nil =>
      intro _
      refine ⟨by simp [unionLeftMap_ket], ?_⟩
      intro S hS x hx
      rw [truncCurrentOpProd_nil, LinearMap.id_apply] at hS
      rw [mem_support_fockKet_eq hS] at hx
      exact hX' x hx
    | cons ℓ tl ih =>
      intro hl
      have hℓ : 0 < ℓ := hl ℓ List.mem_cons_self
      obtain ⟨ih_eq, ih_supp⟩ := ih fun r hr => hl r (List.mem_cons_of_mem ℓ hr)
      let φ := truncCurrentOpProd iStar tl (fockKet X')
      refine ⟨?_, ?_⟩
      · rw [truncCurrentOpProd_cons, LinearMap.comp_apply, LinearMap.comp_apply, ih_eq]
        change truncCurrentOp iStar ℓ (unionLeftMap L φ) =
          unionLeftMap L (truncCurrentOp iStar ℓ φ)
        conv_lhs => rw [fock_eq_sum_ket φ]
        conv_rhs => rw [fock_eq_sum_ket φ]
        simp only [map_sum, map_smul, unionLeftMap_ket]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [truncCurrentOp_unionLeft hℓ hL]
      · intro T hT
        rw [truncCurrentOpProd_cons, LinearMap.comp_apply] at hT
        rw [show truncCurrentOpProd iStar tl (fockKet X') = φ from rfl, fock_eq_sum_ket φ,
          map_sum] at hT
        obtain ⟨S, hS, hST⟩ := exists_mem_support_sum_fock hT
        rw [map_smul, truncCurrentOp_ket, Finset.smul_sum] at hST
        obtain ⟨k, hk, hTk⟩ := exists_mem_support_sum_fock hST
        have hki : iStar < k := (Finset.mem_filter.mp hk).2
        rw [fermionCre_fermionAnn_ket_of_lt (by omega : k < k + (ℓ : ℤ))] at hTk
        split_ifs at hTk with hcond
        · rw [smul_smul] at hTk
          have hTeq : T = insert (k + (ℓ : ℤ)) (S.erase k) := mem_support_smul_fockKet_eq hTk
          subst hTeq
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · omega
          · exact ih_supp S hS x (Finset.mem_of_mem_erase hx')
        · simp at hTk
  obtain ⟨hEq, hSupp⟩ := hcomm ν hν
  rw [hX_split, hY_split, hEq]
  let φ := truncCurrentOpProd iStar ν (fockKet X')
  simp only [fockInner_ket_left]
  change unionLeftMap L φ (L ∪ Y') = φ Y'
  conv_lhs => rw [fock_eq_sum_ket φ]
  rw [map_sum, Finset.sum_apply']
  have hterm (S : Finset ℤ) (hS : S ∈ φ.support) :
      unionLeftMap L (φ S • fockKet S) (L ∪ Y') = if S = Y' then φ S else 0 := by
    rw [map_smul, unionLeftMap_ket, Finsupp.coe_smul, Pi.smul_apply, fockKet_apply, smul_eq_mul]
    have hiff : L ∪ S = L ∪ Y' ↔ S = Y' := by
      constructor
      · intro h
        ext x
        have hmem : x ∈ L ∪ S ↔ x ∈ L ∪ Y' := by rw [h]
        simp only [mem_union] at hmem
        constructor
        · intro hxS
          rcases hmem.mp (Or.inr hxS) with hxL | hxY
          · have := hL x hxL; have := hSupp S hS x hxS; omega
          · exact hxY
        · intro hxY
          rcases hmem.mpr (Or.inr hxY) with hxL | hxS
          · have := hL x hxL; have := hY' x hxY; omega
          · exact hxS
      · rintro rfl; rfl
    by_cases hSY : S = Y'
    · rw [ite_eq_left (hiff.mpr hSY), ite_eq_left hSY, mul_one]
    · rw [ite_eq_right (mt hiff.mp hSY), ite_eq_right hSY, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (Finsupp.notMem_support_iff.mp h).symm

/-- Specialization of **Lemma 1 (`lemma:truncate`)** to the cycle lengths `ν(g)` of a
permutation `g ∈ Sₙ`. -/
theorem truncate_currentOpProd_perm {n : ℕ} (g : Equiv.Perm (Fin n)) {iStar : ℤ}
    {X Y : Finset ℤ} (hagree : ∀ i : ℤ, i ≤ iStar → (i ∈ X ↔ i ∈ Y)) :
    fockInner (fockKet Y) (currentOpProd (cycleLengths g) (fockKet X)) =
      fockInner (fockKet (Y.filter (iStar < ·)))
        (currentOpProd (cycleLengths g) (fockKet (X.filter (iStar < ·)))) :=
  truncate_currentOpProd_matrix_elem (fun _ hℓ => cycleLengths_pos g hℓ) hagree

/-! ### Part 2: Finite `L`-qubit Jordan–Wigner operators and Pauli string form (`Eq. 515`) -/

/-- Diagonal product of Pauli `Z` operators over a set `S` of qubit indices. -/
private def diagZ {L : ℕ} (S : Finset (Fin L)) :
    Matrix (Fin L → Bool) (Fin L → Bool) ℂ :=
  Matrix.diagonal fun x => (-1 : ℂ) ^ (S.filter fun j => x j = true).card

private theorem singleSiteOp_pauliZ_eq_diagZ {L : ℕ} (j : Fin L) :
    singleSiteOp j pauliZ = diagZ {j} := by
  ext y x
  rw [singleSiteOp_entry, diagZ, Matrix.diagonal_apply]
  by_cases hyx : y = x
  · subst hyx
    rw [ite_eq_left rfl, ite_eq_left (fun _ _ => rfl), pauliZ_entry, ite_eq_left rfl]
    cases hx : y j <;> simp [Finset.filter_singleton, hx]
  · rw [ite_eq_right hyx]
    by_cases hoff : ∀ i, i ≠ j → y i = x i
    · rw [ite_eq_left hoff, pauliZ_entry]
      have hne : y j ≠ x j := by
        intro heq
        apply hyx
        funext i
        by_cases hij : i = j
        · exact hij ▸ heq
        · exact hoff i hij
      rw [ite_eq_right hne]
    · rw [ite_eq_right hoff]

private theorem diagZ_mul_diagZ {L : ℕ} {S T : Finset (Fin L)} (hdisj : Disjoint S T) :
    diagZ S * diagZ T = diagZ (S ∪ T) := by
  ext y x
  rw [diagZ, diagZ, diagZ, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
    Matrix.diagonal_apply]
  split_ifs with hyx
  · rw [← pow_add, Finset.filter_union, Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  · rfl

private theorem list_prod_pauliZ_eq_diagZ {L : ℕ} (l : List (Fin L)) (hnd : l.Nodup) :
    (l.map fun j => singleSiteOp j pauliZ).prod = diagZ l.toFinset := by
  induction l with
  | nil =>
    ext y x
    simp [diagZ, Matrix.one_apply, Matrix.diagonal_apply]
  | cons j tl ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.prod_cons, ih hnd.2, singleSiteOp_pauliZ_eq_diagZ,
      List.toFinset_cons]
    have hdisj : Disjoint ({j} : Finset (Fin L)) tl.toFinset := by
      rw [Finset.disjoint_singleton_left, List.mem_toFinset]
      exact hnd.1
    rw [diagZ_mul_diagZ hdisj, Finset.singleton_union]

private theorem finAnn_zProd_eq_diagZ {L : ℕ} (k : Fin L) :
    (((List.finRange L).filter (· < k)).map fun j => singleSiteOp j pauliZ).prod =
      diagZ (Finset.univ.filter (· < k)) := by
  have hnd : ((List.finRange L).filter (· < k)).Nodup :=
    (List.nodup_finRange L).filter _
  rw [list_prod_pauliZ_eq_diagZ _ hnd]
  congr 1
  ext j
  simp

private theorem finAnn_entry {L : ℕ} (k : Fin L) (y x : Fin L → Bool) :
    finAnn k y x =
      if (∀ i, i ≠ k → y i = x i) ∧ y k = false ∧ x k = true then
        (-1 : ℂ) ^ ((Finset.univ.filter fun j : Fin L => j < k ∧ x j = true).card)
      else 0 := by
  rw [finAnn_eq_mul_prod, finAnn_zProd_eq_diagZ, diagZ, Matrix.mul_diagonal, singleSiteOp_entry,
    lowerOp_entry]
  have hfilt :
      ((Finset.univ.filter (· < k)).filter fun j => x j = true) =
        Finset.univ.filter fun j : Fin L => j < k ∧ x j = true := by
    ext j; simp
  rw [hfilt]
  split_ifs <;> simp_all

private theorem finCre_entry {L : ℕ} (k : Fin L) (y x : Fin L → Bool) :
    finCre k y x =
      if (∀ i, i ≠ k → y i = x i) ∧ y k = true ∧ x k = false then
        (-1 : ℂ) ^ ((Finset.univ.filter fun j : Fin L => j < k ∧ x j = true).card)
      else 0 := by
  rw [finCre_eq_conjTranspose, conjTranspose_apply, finAnn_entry]
  by_cases hcond : (∀ i, i ≠ k → y i = x i) ∧ y k = true ∧ x k = false
  · have hcond' : (∀ i, i ≠ k → x i = y i) ∧ x k = false ∧ y k = true :=
      ⟨fun i hi => (hcond.1 i hi).symm, hcond.2.2, hcond.2.1⟩
    rw [ite_eq_left hcond, ite_eq_left hcond']
    have hfilt :
        (Finset.univ.filter fun j : Fin L => j < k ∧ y j = true) =
          (Finset.univ.filter fun j : Fin L => j < k ∧ x j = true) := by
      ext j
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨hjk, hjy⟩ => ⟨hjk, (hcond.1 j hjk.ne).symm ▸ hjy⟩,
        fun ⟨hjk, hjx⟩ => ⟨hjk, hcond.1 j hjk.ne ▸ hjx⟩⟩
    rw [hfilt]
    simp
  · have hcond' : ¬((∀ i, i ≠ k → x i = y i) ∧ x k = false ∧ y k = true) := by
      intro h
      exact hcond ⟨fun i hi => (h.1 i hi).symm, h.2.2, h.2.1⟩
    rw [ite_eq_right hcond, ite_eq_right hcond', star_zero]

/-- Explicit matrix entry of `a_{k'}† a_k` (`k < k'`) on the `L`-qubit computational basis:
the sign counts occupied qubits strictly between `k` and `k'`. -/
theorem finCre_mul_finAnn_entry {L : ℕ} {k k' : Fin L} (hkk' : k < k') (y x : Fin L → Bool) :
    (finCre k' * finAnn k) y x =
      if (∀ i, i ≠ k → i ≠ k' → y i = x i) ∧
          x k = true ∧ y k = false ∧ x k' = false ∧ y k' = true then
        (-1 : ℂ) ^ ((Finset.univ.filter fun j : Fin L => k < j ∧ j < k' ∧ x j = true).card)
      else 0 := by
  rw [Matrix.mul_apply]
  by_cases hcond : (∀ i, i ≠ k → i ≠ k' → y i = x i) ∧
      x k = true ∧ y k = false ∧ x k' = false ∧ y k' = true
  · rw [ite_eq_left hcond]
    let z₀ : Fin L → Bool := Function.update x k false
    rw [Finset.sum_eq_single z₀]
    · rw [finCre_entry, finAnn_entry]
      have hz1 : (∀ i, i ≠ k' → y i = z₀ i) ∧ y k' = true ∧ z₀ k' = false := by
        refine ⟨fun i hik' => ?_, hcond.2.2.2.2, ?_⟩
        · by_cases hik : i = k
          · subst hik; simp [z₀, hcond.2.2.1]
          · simp [z₀, Function.update_of_ne hik, hcond.1 i hik hik']
        · simp [z₀, Function.update_of_ne hkk'.ne', hcond.2.2.2.1]
      have hz2 : (∀ i, i ≠ k → z₀ i = x i) ∧ z₀ k = false ∧ x k = true :=
        ⟨fun i hik => Function.update_of_ne hik _ _, Function.update_self _ _ _, hcond.2.1⟩
      rw [ite_eq_left hz1, ite_eq_left hz2]
      have hcard :
          (Finset.univ.filter fun j : Fin L => j < k' ∧ z₀ j = true).card =
            (Finset.univ.filter fun j : Fin L => j < k ∧ x j = true).card +
            (Finset.univ.filter fun j : Fin L => k < j ∧ j < k' ∧ x j = true).card := by
        have hdisj :
            Disjoint (Finset.univ.filter fun j : Fin L => j < k ∧ x j = true)
              (Finset.univ.filter fun j : Fin L => k < j ∧ j < k' ∧ x j = true) := by
          rw [Finset.disjoint_left]
          intro j h1 h2
          have := (Finset.mem_filter.mp h1).2.1
          have := (Finset.mem_filter.mp h2).2.1
          exact lt_asymm ‹j < k› ‹k < j›
        have hunion :
            (Finset.univ.filter fun j : Fin L => j < k' ∧ z₀ j = true) =
              (Finset.univ.filter fun j : Fin L => j < k ∧ x j = true) ∪
              (Finset.univ.filter fun j : Fin L => k < j ∧ j < k' ∧ x j = true) := by
          ext j
          simp only [mem_filter, mem_univ, true_and, mem_union]
          constructor
          · rintro ⟨hjk', hzj⟩
            have hjk_ne : j ≠ k := by
              intro rfl
              simp [z₀] at hzj
            have hxj : x j = true := by simpa [z₀, Function.update_of_ne hjk_ne] using hzj
            rcases lt_or_gt_of_ne hjk_ne with hlt | hgt
            · exact Or.inl ⟨hlt, hxj⟩
            · exact Or.inr ⟨hgt, hjk', hxj⟩
          · rintro (⟨hjk, hxj⟩ | ⟨hkj, hjk', hxj⟩)
            · exact ⟨hjk.trans hkk', by simp [z₀, Function.update_of_ne hjk.ne, hxj]⟩
            · exact ⟨hjk', by simp [z₀, Function.update_of_ne hkj.ne', hxj]⟩
        rw [hunion, Finset.card_union_of_disjoint hdisj]
      rw [hcard, pow_add, mul_right_comm, ← pow_add, ← two_mul, pow_mul]
      norm_num
    · intro z _ hne
      rw [finAnn_entry]
      by_cases hz : (∀ i, i ≠ k → z i = x i) ∧ z k = false ∧ x k = true
      · exfalso
        apply hne
        funext i
        by_cases hik : i = k
        · subst hik; simp [z₀, hz.2.1]
        · simp [z₀, Function.update_of_ne hik, hz.1 i hik]
      · rw [ite_eq_right hz, mul_zero]
    · intro h; exact absurd (Finset.mem_univ z₀) h
  · rw [ite_eq_right hcond]
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [finCre_entry, finAnn_entry]
    by_cases h1 : (∀ i, i ≠ k' → y i = z i) ∧ y k' = true ∧ z k' = false
    · by_cases h2 : (∀ i, i ≠ k → z i = x i) ∧ z k = false ∧ x k = true
      · exfalso
        apply hcond
        refine ⟨fun i hik hik' => (h1.1 i hik').trans (h2.1 i hik),
          h2.2.2, (h1.1 k hkk'.ne).trans h2.2.1, (h2.1 k' hkk'.ne').symm.trans h1.2.2, h1.2.1⟩
      · rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

/-- **Pauli-string form of a hopping term (`Eq. 515`)**:
`a_{k'}† a_k = |0⟩⟨1|_k (∏_{k < j < k'} Z_j) |1⟩⟨0|_{k'}` for `k < k'`. -/
theorem finCre_mul_finAnn_eq_pauli_string {L : ℕ} {k k' : Fin L} (hkk' : k < k') :
    finCre k' * finAnn k =
      singleSiteOp k lowerOp *
        (((List.finRange L).filter fun j => k < j ∧ j < k').map
          fun j => singleSiteOp j pauliZ).prod *
      singleSiteOp k' raiseOp := by
  have hnd : ((List.finRange L).filter fun j => k < j ∧ j < k').Nodup :=
    (List.nodup_finRange L).filter _
  rw [list_prod_pauliZ_eq_diagZ _ hnd]
  have htofin : ((List.finRange L).filter fun j => k < j ∧ j < k').toFinset =
      Finset.univ.filter fun j : Fin L => k < j ∧ j < k' := by
    ext j; simp
  rw [htofin]
  ext y x
  rw [finCre_mul_finAnn_entry hkk', Matrix.mul_assoc, Matrix.mul_apply]
  let z₀ : Fin L → Bool := Function.update y k true
  have hinner (z : Fin L → Bool) :
      (diagZ (Finset.univ.filter fun j : Fin L => k < j ∧ j < k') * singleSiteOp k' raiseOp) z x =
        if (∀ i, i ≠ k' → z i = x i) ∧ z k' = true ∧ x k' = false then
          (-1 : ℂ) ^ ((Finset.univ.filter fun j : Fin L => k < j ∧ j < k' ∧ z j = true).card)
        else 0 := by
    rw [diagZ, Matrix.diagonal_mul, singleSiteOp_entry, raiseOp_entry]
    have hfilt :
        ((Finset.univ.filter fun j : Fin L => k < j ∧ j < k').filter fun j => z j = true) =
          Finset.univ.filter fun j : Fin L => k < j ∧ j < k' ∧ z j = true := by
      ext j; simp [and_assoc]
    rw [hfilt]
    split_ifs <;> simp_all
  simp_rw [hinner, singleSiteOp_entry, lowerOp_entry]
  by_cases hcond : (∀ i, i ≠ k → i ≠ k' → y i = x i) ∧
      x k = true ∧ y k = false ∧ x k' = false ∧ y k' = true
  · rw [ite_eq_left hcond]
    rw [Finset.sum_eq_single z₀]
    · have h1 : (∀ i, i ≠ k → y i = z₀ i) ∧ y k = false ∧ z₀ k = true :=
        ⟨fun i hi => (Function.update_of_ne hi _ _).symm, hcond.2.2.1, Function.update_self _ _ _⟩
      have h2 : (∀ i, i ≠ k' → z₀ i = x i) ∧ z₀ k' = true ∧ x k' = false := by
        refine ⟨fun i hik' => ?_, ?_, hcond.2.2.2.1⟩
        · by_cases hik : i = k
          · subst hik; simp [z₀, hcond.2.1]
          · simp [z₀, Function.update_of_ne hik, hcond.1 i hik hik']
        · simp [z₀, Function.update_of_ne hkk'.ne', hcond.2.2.2.2]
      rw [ite_eq_left h1.1, ite_eq_left h1.2, ite_eq_left h2, one_mul]
      congr 2
      ext j
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨h1', h2', hxj⟩ => ⟨h1', h2', h2.1 j h2'.ne ▸ hxj⟩,
        fun ⟨h1', h2', hzj⟩ => ⟨h1', h2', (h2.1 j h2'.ne).symm ▸ hzj⟩⟩
    · intro z _ hne
      by_cases h1 : (∀ i, i ≠ k → y i = z i) ∧ y k = false ∧ z k = true
      · exfalso
        apply hne
        funext i
        by_cases hik : i = k
        · subst hik; simp [z₀, h1.2.2]
        · simp [z₀, Function.update_of_ne hik, (h1.1 i hik).symm]
      · by_cases hoff : ∀ i, i ≠ k → y i = z i
        · have hnot : ¬(y k = false ∧ z k = true) := fun h => h1 ⟨hoff, h⟩
          rw [ite_eq_left hoff, ite_eq_right hnot, zero_mul]
        · rw [ite_eq_right hoff, zero_mul]
    · intro h; exact absurd (Finset.mem_univ z₀) h
  · rw [ite_eq_right hcond]
    symm
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases h1 : (∀ i, i ≠ k → y i = z i) ∧ y k = false ∧ z k = true
    · by_cases h2 : (∀ i, i ≠ k' → z i = x i) ∧ z k' = true ∧ x k' = false
      · exfalso
        apply hcond
        refine ⟨fun i hik hik' => (h1.1 i hik).trans (h2.1 i hik'),
          (h2.1 k hkk'.ne).symm.trans h1.2.2, h1.2.1, h2.2.2, (h1.1 k' hkk'.ne').trans h2.2.1⟩
      · rw [ite_eq_right h2, mul_zero]
    · by_cases hoff : ∀ i, i ≠ k → y i = z i
      · have hnot : ¬(y k = false ∧ z k = true) := fun h => h1 ⟨hoff, h⟩
        rw [ite_eq_left hoff, ite_eq_right hnot, zero_mul]
      · rw [ite_eq_right hoff, zero_mul]

/-- **Pauli-string expansion of the finite current operator `J_ℓ` (`Eq. 515`)** for `ℓ > 0`. -/
theorem finCurrentOp_eq_pauli_sum {L ℓ : ℕ} (hℓ : 0 < ℓ) :
    finCurrentOp L ℓ =
      ∑ k : Fin L,
        if h : k.val + ℓ < L then
          singleSiteOp k lowerOp *
            (((List.finRange L).filter fun j => k < j ∧ j < ⟨k.val + ℓ, h⟩).map
              fun j => singleSiteOp j pauliZ).prod *
          singleSiteOp ⟨k.val + ℓ, h⟩ raiseOp
        else 0 := by
  rw [finCurrentOp_eq_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with h
  · exact finCre_mul_finAnn_eq_pauli_string (Fin.mk_lt_mk.mpr (by omega))
  · rfl

/-! ### Part 3: Finite-to-infinite Fock bridge and `Eq. Frob3` -/

private theorem currentOp_max_bound {ℓ : ℕ} (hℓ : 0 < ℓ) {M : ℤ} {φ : FockSpace}
    (hφ : ∀ S ∈ φ.support, ∀ k ∈ S, 0 ≤ k ∧ k ≤ M) :
    ∀ T ∈ (currentOp ℓ φ).support, ∀ k ∈ T, 0 ≤ k ∧ k ≤ M + (ℓ : ℤ) := by
  intro T hT
  rw [fock_eq_sum_ket φ, map_sum] at hT
  obtain ⟨S, hS, hST⟩ := exists_mem_support_sum_fock hT
  rw [map_smul, currentOp_ket, Finset.smul_sum] at hST
  obtain ⟨j, _, hTj⟩ := exists_mem_support_sum_fock hST
  rw [fermionCre_fermionAnn_ket_of_lt (by omega : j < j + (ℓ : ℤ))] at hTj
  split_ifs at hTj with hcond
  · rw [smul_smul] at hTj
    have hTeq : T = insert (j + (ℓ : ℤ)) (S.erase j) := mem_support_smul_fockKet_eq hTj
    subst hTeq
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · have hj := hφ S hS j hcond.1
      omega
    · have hx0 := hφ S hS x (Finset.mem_of_mem_erase hx')
      omega
  · simp at hTj

private theorem currentOpProd_max_bound {ν : List ℕ} (hν : ∀ ℓ ∈ ν, 0 < ℓ) {M : ℤ}
    {S₀ : Finset ℤ} (hS₀ : ∀ k ∈ S₀, 0 ≤ k ∧ k ≤ M) :
    ∀ T ∈ (currentOpProd ν (fockKet S₀)).support, ∀ k ∈ T, 0 ≤ k ∧ k ≤ M + (ν.sum : ℤ) := by
  induction ν with
  | nil =>
    intro T hT k hk
    rw [currentOpProd_nil, LinearMap.id_apply] at hT
    rw [mem_support_fockKet_eq hT] at hk
    have h := hS₀ k hk
    simp only [List.sum_nil, Nat.cast_zero, add_zero]
    exact h
  | cons ℓ tl ih =>
    intro T hT k hk
    have hℓ : 0 < ℓ := hν ℓ List.mem_cons_self
    have htl := ih fun r hr => hν r (List.mem_cons_of_mem ℓ hr)
    rw [currentOpProd_cons, LinearMap.comp_apply] at hT
    have hbd := currentOp_max_bound hℓ htl T hT k hk
    simp only [List.sum_cons, Nat.cast_add]
    omega

/-- Single-step bridge between finite `finCurrentOp L ℓ` and infinite `currentOp ℓ` when every
occupied bit in `x` can hop right by `ℓ` without leaving `{0, …, L - 1}`. -/
theorem finCurrentOp_entry_eq_fockInner {L ℓ : ℕ} (hℓ : 0 < ℓ) {x : Fin L → Bool}
    (hx : ∀ i : Fin L, x i = true → i.val + ℓ < L) (y : Fin L → Bool) :
    finCurrentOp L ℓ y x =
      fockInner (fockKet (bitStringSupport y)) (currentOp ℓ (fockKet (bitStringSupport x))) := by
  rw [finCurrentOp_eq_sum, Matrix.sum_apply, fockInner_ket_left, currentOp_ket, Finset.sum_apply']
  have hbij :
      ∑ k ∈ bitStringSupport x,
          fermionCre (k + (ℓ : ℤ)) (fermionAnn k (fockKet (bitStringSupport x)))
            (bitStringSupport y) =
        ∑ k : Fin L,
          if x k = true then
            fermionCre ((k.val : ℤ) + (ℓ : ℤ))
              (fermionAnn (k.val : ℤ) (fockKet (bitStringSupport x))) (bitStringSupport y)
          else 0 := by
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun (i : Fin L) _ => (i.val : ℤ)) ?_ ?_ ?_ ?_
    · intro i hi
      exact (mem_bitStringSupport_iff x _).mpr ⟨i, rfl, (Finset.mem_filter.mp hi).2⟩
    · intro i₁ _ i₂ _ h
      exact Fin.ext (Nat.cast_injective h)
    · intro k hk
      rcases (mem_bitStringSupport_iff x k).mp hk with ⟨i, rfl, hi⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
    · intro i _; rfl
  rw [hbij]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hxk : x k = true
  · have hlt : k.val + ℓ < L := hx k hxk
    rw [dite_eq_left hlt, ite_eq_left hxk,
      finCre_mul_finAnn_entry (Fin.mk_lt_mk.mpr (by omega : k.val < k.val + ℓ)),
      fermionCre_fermionAnn_ket_of_lt (by omega : (k.val : ℤ) < (k.val : ℤ) + (ℓ : ℤ))]
    have hk_mem : (k.val : ℤ) ∈ bitStringSupport x :=
      (mem_bitStringSupport_iff x (k.val : ℤ)).mpr ⟨k, rfl, hxk⟩
    have hkl_notmem :
        ((k.val : ℤ) + (ℓ : ℤ)) ∉ bitStringSupport x ↔ x ⟨k.val + ℓ, hlt⟩ = false := by
      rw [mem_bitStringSupport_iff]
      constructor
      · intro hnot
        cases hval : x ⟨k.val + ℓ, hlt⟩
        · rfl
        · exfalso
          exact hnot ⟨⟨k.val + ℓ, hlt⟩, by push_cast; rfl, hval⟩
      · rintro hfalse ⟨j, hj, hxj⟩
        have hjeq : j = ⟨k.val + ℓ, hlt⟩ := Fin.ext (by dsimp only; omega)
        rw [hjeq, hfalse] at hxj
        cases hxj
    by_cases hxk' : x ⟨k.val + ℓ, hlt⟩ = false
    · conv_rhs => rw [ite_eq_left ⟨hk_mem, hkl_notmem.mpr hxk'⟩]
      rw [Finsupp.coe_smul, Pi.smul_apply, fockKet_apply, smul_eq_mul]
      have hset_eq :
          insert ((k.val : ℤ) + (ℓ : ℤ)) ((bitStringSupport x).erase (k.val : ℤ)) =
            bitStringSupport y ↔
          (∀ i : Fin L, i ≠ k → i ≠ ⟨k.val + ℓ, hlt⟩ → y i = x i) ∧
            y k = false ∧ y ⟨k.val + ℓ, hlt⟩ = true := by
        constructor
        · intro heq
          have hmem (i : Fin L) :
              y i = true ↔
                (i.val : ℤ) = (k.val : ℤ) + (ℓ : ℤ) ∨ (i ≠ k ∧ x i = true) := by
            have h1 : (i.val : ℤ) ∈ bitStringSupport y ↔
                (i.val : ℤ) ∈ insert ((k.val : ℤ) + (ℓ : ℤ))
                  ((bitStringSupport x).erase (k.val : ℤ)) := by rw [heq]
            simp only [mem_bitStringSupport_iff, mem_insert, mem_erase] at h1
            constructor
            · intro hyi
              rcases h1.mp ⟨i, rfl, hyi⟩ with h | ⟨hne, j, hj, hxj⟩
              · exact Or.inl h
              · have hji : j = i := Fin.ext (Int.ofNat.inj hj)
                exact Or.inr ⟨fun h => hne (by subst h; rfl), hji ▸ hxj⟩
            · rintro (h | ⟨hne, hxi⟩)
              · rcases h1.mpr (Or.inl h) with ⟨j, hj, hyj⟩
                have hji : j = i := Fin.ext (Int.ofNat.inj hj)
                exact hji ▸ hyj
              · rcases h1.mpr (Or.inr ⟨fun h => hne (Fin.ext (Int.ofNat.inj h)), i, rfl, hxi⟩)
                  with ⟨j, hj, hyj⟩
                have hji : j = i := Fin.ext (Int.ofNat.inj hj)
                exact hji ▸ hyj
          refine ⟨fun i hik hik' => ?_, ?_, ?_⟩
          · have hneq : (i.val : ℤ) ≠ (k.val : ℤ) + (ℓ : ℤ) := by
              intro h
              exact hik' (Fin.ext (by dsimp only; omega))
            have hiff : y i = true ↔ x i = true := by
              rw [hmem i]
              simp [hneq, hik]
            cases hy : y i <;> cases hx' : x i <;> simp_all
          · cases hy : y k
            · rfl
            · have := (hmem k).mp hy
              omega
          · exact (hmem ⟨k.val + ℓ, hlt⟩).mpr (Or.inl (by push_cast; rfl))
        · rintro ⟨hoff, hyk, hyk'⟩
          ext z
          simp only [mem_insert, mem_erase, mem_bitStringSupport_iff]
          constructor
          · rintro (rfl | ⟨hne, i, rfl, hxi⟩)
            · exact ⟨⟨k.val + ℓ, hlt⟩, by push_cast; rfl, hyk'⟩
            · have hik : i ≠ k := fun h => hne (by subst h; rfl)
              have hik' : i ≠ ⟨k.val + ℓ, hlt⟩ := fun h => by
                rw [h, hxk'] at hxi; cases hxi
              exact ⟨i, rfl, (hoff i hik hik').trans hxi⟩
          · rintro ⟨i, rfl, hyi⟩
            by_cases hik' : i = ⟨k.val + ℓ, hlt⟩
            · subst hik'; exact Or.inl (by push_cast; rfl)
            · have hik : i ≠ k := fun h => by rw [h, hyk] at hyi; cases hyi
              exact Or.inr ⟨fun h => hik (Fin.ext (Int.ofNat.inj h)),
                i, rfl, (hoff i hik hik').symm.trans hyi⟩
      by_cases hcond : (∀ i : Fin L, i ≠ k → i ≠ ⟨k.val + ℓ, hlt⟩ → y i = x i) ∧
          y k = false ∧ y ⟨k.val + ℓ, hlt⟩ = true
      · rw [ite_eq_left ⟨hcond.1, hxk, hcond.2.1, hxk', hcond.2.2⟩,
          ite_eq_left (hset_eq.mpr hcond), mul_one]
        congr 1
        have hfilt :
            (bitStringSupport x).filter (fun j => (k.val : ℤ) < j ∧ j < (k.val : ℤ) + (ℓ : ℤ)) =
              (Finset.univ.filter fun j : Fin L =>
                k < j ∧ j < ⟨k.val + ℓ, hlt⟩ ∧ x j = true).image fun j => (j.val : ℤ) := by
          ext z
          simp only [mem_filter, mem_bitStringSupport_iff, mem_image, mem_univ, true_and]
          constructor
          · rintro ⟨⟨j, rfl, hxj⟩, h1, h2⟩
            exact ⟨j, ⟨Fin.mk_lt_mk.mpr (by omega), Fin.mk_lt_mk.mpr (by omega), hxj⟩, rfl⟩
          · rintro ⟨j, ⟨h1, h2, hxj⟩, rfl⟩
            exact ⟨⟨j, rfl, hxj⟩, by exact_mod_cast h1, by
              have : j.val < k.val + ℓ := h2; omega⟩
        rw [hfilt, Finset.card_image_of_injective _
          (fun _ _ h => Fin.ext (Nat.cast_injective h))]
      · have hcond' : ¬((∀ i : Fin L, i ≠ k → i ≠ ⟨k.val + ℓ, hlt⟩ → y i = x i) ∧
            x k = true ∧ y k = false ∧ x ⟨k.val + ℓ, hlt⟩ = false ∧ y ⟨k.val + ℓ, hlt⟩ = true) :=
          fun h => hcond ⟨h.1, h.2.2.1, h.2.2.2.2⟩
        rw [ite_eq_right hcond', ite_eq_right (mt hset_eq.mp hcond), mul_zero]
    · have hnot : ¬((k.val : ℤ) ∈ bitStringSupport x ∧
          (k.val : ℤ) + (ℓ : ℤ) ∉ bitStringSupport x) :=
        fun h => hxk' (hkl_notmem.mp h.2)
      have hnot' : ¬((∀ i : Fin L, i ≠ k → i ≠ ⟨k.val + ℓ, hlt⟩ → y i = x i) ∧
          x k = true ∧ y k = false ∧ x ⟨k.val + ℓ, hlt⟩ = false ∧ y ⟨k.val + ℓ, hlt⟩ = true) :=
        fun h => hxk' h.2.2.2.1
      rw [ite_eq_right hnot', ite_eq_right hnot]
      rfl
  · rw [ite_eq_right hxk]
    split_ifs with hlt
    · rw [finCre_mul_finAnn_entry (Fin.mk_lt_mk.mpr (by omega : k.val < k.val + ℓ)),
        ite_eq_right (fun h => hxk h.2.1)]
    · rfl

/-- Multi-step bridge between finite `finCurrentOpProd L ν` and infinite `currentOpProd ν` when
the total shift `ν.sum` keeps every fermion inside `{0, …, L - 1}`. -/
theorem finCurrentOpProd_entry_eq_fockInner {L : ℕ} {ν : List ℕ} (hν : ∀ ℓ ∈ ν, 0 < ℓ)
    {x : Fin L → Bool} (hx : ∀ i : Fin L, x i = true → i.val + ν.sum < L) (y : Fin L → Bool) :
    finCurrentOpProd L ν y x =
      fockInner (fockKet (bitStringSupport y))
        (currentOpProd ν (fockKet (bitStringSupport x))) := by
  induction ν generalizing y with
  | nil =>
    rw [finCurrentOpProd_nil, currentOpProd_nil, LinearMap.id_apply, Matrix.one_apply,
      fockInner_ket_ket]
    by_cases h : y = x
    · subst h; simp
    · rw [ite_eq_right h, ite_eq_right fun h' => h (bitStringSupport_injective h').symm]
  | cons ℓ tl ih =>
    have hℓ : 0 < ℓ := hν ℓ List.mem_cons_self
    have htl_pos : ∀ r ∈ tl, 0 < r := fun r hr => hν r (List.mem_cons_of_mem ℓ hr)
    have hx_tl : ∀ i : Fin L, x i = true → i.val + tl.sum < L := fun i hi => by
      have := hx i hi
      simp only [List.sum_cons] at this
      omega
    let ψ := currentOpProd tl (fockKet (bitStringSupport x))
    have hbound_x : ∀ k ∈ bitStringSupport x, 0 ≤ k ∧ k ≤ (L : ℤ) - 1 - (ℓ + tl.sum : ℕ) := by
      intro k hk
      rcases (mem_bitStringSupport_iff x k).mp hk with ⟨i, rfl, hi⟩
      have := hx i hi
      simp only [List.sum_cons] at this
      omega
    have hbound_ψ : ∀ S ∈ ψ.support, ∀ k ∈ S, 0 ≤ k ∧ k + (ℓ : ℤ) < L := by
      intro S hS k hk
      have hbd := currentOpProd_max_bound htl_pos hbound_x S hS k hk
      omega
    rw [finCurrentOpProd_cons, currentOpProd_cons, LinearMap.comp_apply, Matrix.mul_apply,
      fockInner_ket_left]
    conv_rhs => rw [show currentOpProd tl (fockKet (bitStringSupport x)) = ψ from rfl,
      fock_eq_sum_ket ψ, map_sum, Finset.sum_apply']
    let toBits : Finset ℤ → Fin L → Bool := fun S i => decide ((i.val : ℤ) ∈ S)
    have hsupp_bits (S : Finset ℤ) (hS : S ∈ ψ.support) :
        bitStringSupport (toBits S) = S := by
      ext k
      rw [mem_bitStringSupport_iff]
      constructor
      · rintro ⟨i, rfl, hi⟩
        simpa [toBits] using hi
      · intro hk
        have hbd := hbound_ψ S hS k hk
        refine ⟨⟨k.toNat, by omega⟩, by simp; omega, ?_⟩
        simp only [toBits, decide_eq_true_eq]
        rwa [Int.toNat_of_nonneg hbd.1]
    have hsum_eq :
        ∑ z : Fin L → Bool, finCurrentOp L ℓ y z * finCurrentOpProd L tl z x =
          ∑ z ∈ Finset.univ.filter (fun z : Fin L → Bool => bitStringSupport z ∈ ψ.support),
            finCurrentOp L ℓ y z * ψ (bitStringSupport z) := by
      rw [← Finset.sum_subset
        (Finset.filter_subset (fun z : Fin L → Bool => bitStringSupport z ∈ ψ.support)
          Finset.univ)]
      · refine Finset.sum_congr rfl fun z _ => ?_
        rw [ih htl_pos hx_tl z, fockInner_ket_left]
      · intro z _ hz
        rw [ih htl_pos hx_tl z, fockInner_ket_left]
        have hnot : bitStringSupport z ∉ ψ.support := fun h =>
          hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        rw [Finsupp.notMem_support_iff.mp hnot, mul_zero]
    rw [hsum_eq]
    refine Finset.sum_bij (fun z _ => bitStringSupport z) ?_ ?_ ?_ ?_
    · intro z hz
      exact (Finset.mem_filter.mp hz).2
    · intro z₁ _ z₂ _ h
      exact bitStringSupport_injective h
    · intro S hS
      exact ⟨toBits S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hsupp_bits S hS).symm ▸ hS⟩,
        hsupp_bits S hS⟩
    · intro z hz
      have hS : bitStringSupport z ∈ ψ.support := (Finset.mem_filter.mp hz).2
      have hz_ok : ∀ i : Fin L, z i = true → i.val + ℓ < L := fun i hi => by
        have hbd := hbound_ψ _ hS (i.val : ℤ) ((mem_bitStringSupport_iff z _).mpr ⟨i, rfl, hi⟩)
        omega
      rw [finCurrentOp_entry_eq_fockInner hℓ hz_ok y, fockInner_ket_left, map_smul,
        Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- **Spin-chain Frobenius character formula (`Eq. Frob3`, `main.tex:469-477`)**:
`⟨x_{λ+τ} | ψ_g⟩ = χ_λ(g)` for every `λ ⊢ n` and `g ∈ Sₙ`. -/
theorem psiState_betaBitString_eq_spechtChar {n : ℕ} (lam : n.Partition)
    (g : Equiv.Perm (Fin n)) :
    (psiState g).ofLp (betaBitString lam) = (TauCeti.spechtChar lam g : ℂ) := by
  rw [psiState_ofLp_eq, Matrix.mulVec, dotProduct]
  have hket (x : Fin (2 * n) → Bool) :
      (Cslib.Quantum.ket (initBitString n)).ofLp x = if x = initBitString n then 1 else 0 := by
    simp [Cslib.Quantum.ket_apply]
  simp only [hket, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hx : ∀ i : Fin (2 * n), initBitString n i = true → i.val + (cycleLengths g).sum < 2 * n := by
    intro i hi
    rw [initBitString_eq_true_iff] at hi
    rw [cycleLengths_sum g]
    omega
  rw [finCurrentOpProd_entry_eq_fockInner (fun _ hℓ => cycleLengths_pos g hℓ) hx,
    bitStringSupport_betaBitString, bitStringSupport_initBitString]
  have hcol : (YoungDiagram.ofPartition lam).colLen 0 ≤ n := by
    rw [YoungDiagram.colLen_zero_ofPartition]
    have hcard : lam.parts.card ≤ lam.parts.sum := by
      have h1 : ∀ a ∈ lam.parts, 1 ≤ a := fun a ha => lam.parts_pos ha
      simpa using Multiset.card_nsmul_le_sum h1
    have hsum := lam.parts_sum
    omega
  exact fockInner_currentOpProd_eq_spechtChar hcol g

/-- Inner-product form of **Eq. `Frob3`**: `⟨x_{λ+τ} | ψ_g⟩ = χ_λ(g)` in `Qubits (2 * n)`. -/
theorem inner_ket_psiState_eq_spechtChar {n : ℕ} (lam : n.Partition)
    (g : Equiv.Perm (Fin n)) :
    inner ℂ (Cslib.Quantum.ket (betaBitString lam)) (psiState g) =
      (TauCeti.spechtChar lam g : ℂ) := by
  rw [PiLp.inner_apply]
  simp only [Cslib.Quantum.ket_apply, RCLike.inner_apply, MonoidWithZeroHom.map_ite_one_zero,
    mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
  exact psiState_betaBitString_eq_spechtChar lam g

/-! ### Part 4: Support and norm of `|ψ_g⟩`, and centralizer product formula (`Eqs. 586–593`) -/

/-- The binary encoding `λ ↦ x_{λ+τ}` from partitions of `n` to `2n`-bit strings is injective. -/
theorem betaBitString_injective (n : ℕ) :
    Function.Injective (betaBitString (n := n)) := by
  intro lam₁ lam₂ h
  have hsupp : betaSupport n lam₁ = betaSupport n lam₂ := by
    rw [← bitStringSupport_betaBitString lam₁, ← bitStringSupport_betaBitString lam₂, h]
  have hdesc : betaVec n lam₁ = betaVec n lam₂ := by
    rw [← descEnum_betaSupport n lam₁, ← descEnum_betaSupport n lam₂, hsupp]
  have hcol1 : (YoungDiagram.ofPartition lam₁).colLen 0 ≤ n := by
    rw [YoungDiagram.colLen_zero_ofPartition]
    have hcard : lam₁.parts.card ≤ lam₁.parts.sum := by
      simpa using Multiset.card_nsmul_le_sum (fun a ha => lam₁.parts_pos ha)
    have hsum := lam₁.parts_sum
    omega
  have hcol2 : (YoungDiagram.ofPartition lam₂).colLen 0 ≤ n := by
    rw [YoungDiagram.colLen_zero_ofPartition]
    have hcard : lam₂.parts.card ≤ lam₂.parts.sum := by
      simpa using Multiset.card_nsmul_le_sum (fun a ha => lam₂.parts_pos ha)
    have hsum := lam₂.parts_sum
    omega
  exact YoungDiagram.ofPartition_injective
    (YoungDiagram.eq_of_betaNumber_eq hcol1 hcol2 fun i hi => by
      simpa only [betaVec_apply] using congrFun hdesc ⟨i, hi⟩)

/-- Every amplitude of `|ψ_g⟩` outside the image of `λ ↦ x_{λ+τ}` vanishes. -/
theorem psiState_ofLp_eq_zero_of_not_betaBitString {n : ℕ} (g : Equiv.Perm (Fin n))
    {y : Fin (2 * n) → Bool} (hy : ∀ lam : n.Partition, y ≠ betaBitString lam) :
    (psiState g).ofLp y = 0 := by
  classical
  rw [psiState_ofLp_eq, Matrix.mulVec, dotProduct]
  have hket (x : Fin (2 * n) → Bool) :
      (Cslib.Quantum.ket (initBitString n)).ofLp x = if x = initBitString n then 1 else 0 := by
    simp [Cslib.Quantum.ket_apply]
  simp only [hket, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hx : ∀ i : Fin (2 * n), initBitString n i = true → i.val + (cycleLengths g).sum < 2 * n := by
    intro i hi
    rw [initBitString_eq_true_iff] at hi
    rw [cycleLengths_sum g]
    omega
  rw [finCurrentOpProd_entry_eq_fockInner (fun _ hℓ => cycleLengths_pos g hℓ) hx,
    bitStringSupport_initBitString, fockInner_ket_left]
  let ψ := currentOpProd (cycleLengths g) (fockKet (tauSupport n))
  by_contra hne
  have hmem : bitStringSupport y ∈ ψ.support := Finsupp.mem_support_iff.mpr hne
  have htau_card : (tauSupport n).card = n := tauSupport_card n
  have htau_nn : ∀ k ∈ tauSupport n, 0 ≤ k := fun k hk => (mem_tauSupport_iff n k).mp hk |>.1
  have hsupp_ψ : ∀ S ∈ ψ.support, S.card = n ∧ ∀ k ∈ S, 0 ≤ k := by
    have hstep : ∀ {ℓ : ℕ}, 0 < ℓ → ∀ {φ : FockSpace},
        (∀ S ∈ φ.support, S.card = n ∧ ∀ k ∈ S, 0 ≤ k) →
        ∀ T ∈ (currentOp ℓ φ).support, T.card = n ∧ ∀ k ∈ T, 0 ≤ k := by
      intro ℓ hℓ φ hφ T hT
      rw [fock_eq_sum_ket φ, map_sum] at hT
      obtain ⟨S, hS, hST⟩ := exists_mem_support_sum_fock hT
      rw [map_smul, currentOp_ket, Finset.smul_sum] at hST
      obtain ⟨k, _, hTk⟩ := exists_mem_support_sum_fock hST
      rw [fermionCre_fermionAnn_ket_of_lt (by omega : k < k + (ℓ : ℤ))] at hTk
      split_ifs at hTk with hcond
      · rw [smul_smul] at hTk
        have hTeq : T = insert (k + (ℓ : ℤ)) (S.erase k) := mem_support_smul_fockKet_eq hTk
        subst hTeq
        obtain ⟨hc, hnn⟩ := hφ S hS
        have hk' : k + (ℓ : ℤ) ∉ S.erase k := fun h => hcond.2 (Finset.mem_of_mem_erase h)
        refine ⟨?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hk', Finset.card_erase_of_mem hcond.1, hc]
          exact Nat.sub_add_cancel (hc ▸ Finset.card_pos.mpr ⟨k, hcond.1⟩)
        · intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · have := hnn k hcond.1; omega
          · exact hnn z (Finset.mem_of_mem_erase hz')
      · simp at hTk
    have haux : ∀ (l : List ℕ), (∀ ℓ ∈ l, 0 < ℓ) →
        ∀ S ∈ (currentOpProd l (fockKet (tauSupport n))).support,
          S.card = n ∧ ∀ k ∈ S, 0 ≤ k := by
      intro l
      induction l with
      | nil =>
        intro _ S hS
        rw [currentOpProd_nil, LinearMap.id_apply] at hS
        rw [mem_support_fockKet_eq hS]
        exact ⟨htau_card, htau_nn⟩
      | cons ℓ tl ih =>
        intro hl S hS
        rw [currentOpProd_cons, LinearMap.comp_apply] at hS
        exact hstep (hl ℓ List.mem_cons_self)
          (ih fun r hr => hl r (List.mem_cons_of_mem ℓ hr)) S hS
    exact haux (cycleLengths g) (fun _ hℓ => cycleLengths_pos g hℓ)
  have hdesc_tau : descEnum n (tauSupport n) = tauVec n := descEnum_tauSupport n
  have hpsum_eq :
      ((cycleLengths g).map (MvPolynomial.psum (Fin n) ℂ)).prod =
        MvPolynomial.psumPart (Fin n) ℂ g.partition := by
    rw [MvPolynomial.psumPart, map_cycleLengths_prod]
  have hfock_Q : fockToSlater n ψ = frobeniusQPoly n g := by
    rw [fockToSlater_currentOpProd (fun _ hℓ => cycleLengths_pos g hℓ) htau_card htau_nn,
      fockToSlater_ket, ite_eq_left ⟨htau_card, htau_nn⟩, hdesc_tau, hpsum_eq,
      frobeniusQPoly_eq_psumPart_mul_slaterDet]
  let κ : Fin n → ℕ := descEnum n (bitStringSupport y)
  have hκ : StrictAnti κ := descEnum_strictAnti (hsupp_ψ _ hmem).1 (hsupp_ψ _ hmem).2
  have hLHS :
      torusInner (slaterDet κ) (fockToSlater n ψ) = ψ (bitStringSupport y) * (n.factorial : ℂ) := by
    conv_lhs => rw [fock_eq_sum_ket ψ]
    rw [map_sum, torusInner_sum_right]
    rw [Finset.sum_eq_single (bitStringSupport y)]
    · rw [map_smul, fockToSlater_ket, ite_eq_left (hsupp_ψ _ hmem), torusInner_smul_right,
        torusInner_slaterDet hκ hκ, ite_eq_left rfl]
    · intro S hS hSne
      rw [map_smul, fockToSlater_ket, ite_eq_left (hsupp_ψ S hS), torusInner_smul_right,
        torusInner_slaterDet hκ (descEnum_strictAnti (hsupp_ψ S hS).1 (hsupp_ψ S hS).2)]
      have hneq : κ ≠ descEnum n S := by
        intro h
        have himg1 := image_descEnum (hsupp_ψ _ hmem).1 (hsupp_ψ _ hmem).2
        have himg2 := image_descEnum (hsupp_ψ S hS).1 (hsupp_ψ S hS).2
        exact hSne (by rw [← himg2, ← h, himg1])
      rw [ite_eq_right hneq, mul_zero]
    · intro hnot; exact absurd hmem hnot
  have hRHS : torusInner (slaterDet κ) (frobeniusQPoly n g) = 0 := by
    rw [frobeniusQPoly_eq_sum_slaterDet, torusInner_sum_right]
    refine Finset.sum_eq_zero fun lam _ => ?_
    rw [torusInner_smul_right, torusInner_slaterDet hκ (strictAnti_betaVec n lam)]
    have hneq : κ ≠ betaVec n lam := by
      intro h
      have himg : bitStringSupport y = betaSupport n lam := by
        rw [← image_descEnum (hsupp_ψ _ hmem).1 (hsupp_ψ _ hmem).2,
          show descEnum n _ = κ from rfl, h, betaSupport_eq_image]
        congr 1
        ext j
        exact congrArg (fun a : ℕ => (a : ℤ)) (betaVec_apply n lam j)
      rw [← bitStringSupport_betaBitString lam] at himg
      exact hy lam (bitStringSupport_injective himg)
    rw [ite_eq_right hneq, mul_zero]
  have hzero : ψ (bitStringSupport y) * (n.factorial : ℂ) = 0 := by
    rw [← hLHS, hfock_Q, hRHS]
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'
  exact hne ((mul_eq_zero.mp hzero).resolve_right hfac)

/-- **Squared norm identity (`Eq. 587`)**:
`‖ψ_g‖² = ∑_{λ ⊢ n} χ_λ(g)²`. -/
theorem norm_sq_psiState_eq_sum_sq_spechtChar {n : ℕ} (g : Equiv.Perm (Fin n)) :
    ‖psiState g‖ ^ 2 = ∑ lam : n.Partition, (TauCeti.spechtChar lam g : ℝ) ^ 2 := by
  classical
  rw [PiLp.norm_sq_eq_of_L2]
  have hsub :
      (Finset.univ : Finset (n.Partition)).image (betaBitString (n := n)) ⊆ Finset.univ :=
    Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun _ _ _ _ h => betaBitString_injective n h)]
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [psiState_betaBitString_eq_spechtChar]
    simp [Complex.norm_intCast, sq_abs]
  · intro y _ hy
    have hnot : ∀ lam : n.Partition, y ≠ betaBitString lam := fun lam h =>
      hy (Finset.mem_image.mpr ⟨lam, Finset.mem_univ _, h.symm⟩)
    rw [psiState_ofLp_eq_zero_of_not_betaBitString g hnot]
    simp

/-- **Squared norm equals centralizer size (`Eq. 587`)**:
`‖ψ_g‖² = |E_g|`. -/
theorem norm_sq_psiState_eq_centralizerSize {n : ℕ} (g : Equiv.Perm (Fin n)) :
    ‖psiState g‖ ^ 2 = (centralizerSize g : ℝ) := by
  rw [norm_sq_psiState_eq_sum_sq_spechtChar]
  have horth := TauCeti.sum_spechtChar_mul_spechtChar g g
  simp only [IsConj.refl, ite_true] at horth
  have h1 : (∑ lam : n.Partition, (TauCeti.spechtChar lam g : ℤ) ^ 2) =
      (centralizerSize g : ℤ) := by
    simpa [sq, centralizerSize_eq_zPart] using horth
  exact_mod_cast h1

/-- **Centralizer size product formula (`Eq. centralizer_size`, `main.tex:592-594`)**:
`|E_g| = ∏_{ℓ=1}^n (a_ℓ!) ℓ^{a_ℓ}`, where `a_ℓ` is the number of length-`ℓ` cycles in `g`. -/
theorem centralizerSize_eq_prod_Icc {n : ℕ} (g : Equiv.Perm (Fin n)) :
    centralizerSize g =
      ∏ ℓ ∈ Finset.Icc 1 n,
        (g.partition.parts.count ℓ).factorial * ℓ ^ (g.partition.parts.count ℓ) := by
  rw [centralizerSize_eq_zPart]
  have hsub : g.partition.parts.toFinset ⊆ Finset.Icc 1 n := by
    intro ℓ hℓ
    rw [Multiset.mem_toFinset] at hℓ
    have hle : ℓ ≤ n := by simpa [Fintype.card_fin] using g.partition.le_of_mem_parts hℓ
    exact Finset.mem_Icc.mpr ⟨g.partition.parts_pos hℓ, hle⟩
  rw [TauCeti.zPart_eq_prod_of_subset g.partition hsub]
  refine Finset.prod_congr rfl fun ℓ _ => mul_comm _ _

end Papers.arxiv_2501_12579
