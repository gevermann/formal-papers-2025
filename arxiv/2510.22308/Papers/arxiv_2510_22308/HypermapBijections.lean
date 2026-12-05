module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anas A. Rahman, Daniel Munoz George, and James A. Mingo, "Corrections to Classical Matrix
Ensemble Moments, Non-Crossing Annular Pairings, and Ribbon Graphs", arXiv:2510.22308 (2025-10-25),
https://arxiv.org/abs/2510.22308v1. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2510_22308.AnnularPermutations

import TauCeti.Combinatorics.NoncrossingPartition.Geodesic

/-!
# Laguerre Hypermap Bijections, Cycle-Order Remark, and Figures 12–14

Formalization of the second part of Section 3.2 of Rahman, Munoz George, and Mingo
(`arXiv:2510.22308`, 2025-10-25): the hypermap bijections for `â_{1,p}(n)`, `b̂_{1,p}(n)`, and
`b̂_{2,p}(n)` (Proposition 9), explicit separation witnesses for all Definition 13 and Proposition 9
literal discrepancies, the Remark on cycle-order recovery versus annular through-blocks, and the
concrete `n = 3` witnesses from Figures 12–14.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2510_22308`:

- `orientableHypermaps_one_eq_ncTorusPerm`, `orientableHypermapsGenusOneEquivTorusP`,
  `nonorientableHypermapsGenusOneEquivSymAnnularP`,
  `nonorientableHypermapsGenusTwoEquivKleinP`, and their cardinality identities
  `card_orientableHypermaps_one`, `card_nonorientableHypermaps_one`,
  `card_nonorientableHypermaps_two`:
  repaired Proposition 9 bijections (`τ₁ ↦ τ₁⁻¹` in the non-orientable cases).
- `erratum3SymWitness`, `erratum3Prop9B1Witness`, `erratum3KleinPiUWitness`,
  `erratum3KleinNoFixWitness`:
  explicit separation witnesses for the Definition 13 and Proposition 9 discrepancies.
- `eq_formPerm_permToFinpartition_of_mem_ncDisk`, `injOn_permToFinpartition_ncDisk`,
  `injOn_permToFinpartition_ncSet_of_orbitCount_eq_one`,
  `exists_two_disjoint_through_cycles_of_mem_ncSymAnnularP`,
  `remarkTorusWitness1`, `remarkTorusWitness2`,
  `not_injOn_permToFinpartition_ncTorusPermSlice`, `not_injOn_permToFinpartition_ncTorusPerm`,
  `remarkKleinWitness1`, `remarkKleinWitness2`, `not_injOn_permToFinpartition_ncKleinPerm`:
  positive disk / single-cycle / antipodal-cycle results and annular through-block non-injectivity
  witnesses for the Remark.
- `fig12RibbonGraph`, `fig12Hypermap`, `fig13RibbonGraph`, `fig13Hypermap`,
  `fig14RibbonGraph`, `fig14Hypermap`:
  concrete `n = 3` witnesses from Figures 12, 13, and 14.

## Source correspondence

- `AnnularPairings.tex` (Section 3.2, lines 991–1115):
  - Proposition 9 (lines 991–999): `orientableHypermaps_one_eq_ncTorusPerm`,
    `nonorientableHypermapsGenusOneEquivSymAnnularP`,
    `nonorientableHypermapsGenusTwoEquivKleinP`.
  - Remark (lines 1001–1003): `injOn_permToFinpartition_ncSet_of_orbitCount_eq_one`,
    `not_injOn_permToFinpartition_ncTorusPermSlice`,
    `not_injOn_permToFinpartition_ncKleinPerm`.
  - Figures 12–14 (lines 1011–1115): `fig12Hypermap`, `fig13Hypermap`, `fig14Hypermap`.

## Formalization Notes

- Statement discrepancy in Definition 13 (line 983) and `NC^{K,p}(n)` (lines 987–988):
  on `n = 4, p = 1`, `erratum3SymWitness = (1, -1, -4, 4)(2, 3, -3, -2) ∈ ncSymAnnularP_literal 1 4`
  satisfies `(tau0 4 * erratum3SymWitness) (0, true) = (0, true)`
  (`|b̂_{1,1}(4)| < |ncSymAnnularP_literal 1 4|`), and `erratum3KleinNoFixWitness`
  (`(1, -1, 2, -2)(3, 4, -4, -3)`) lies in `ncKleinPermWithoutNoFixpoint 1 4` with
  `(tau0 4 * erratum3KleinNoFixWitness) (0, true) = (0, true)`.
- Statement discrepancy in Proposition 9 (lines 994–998): `φ̂₁` and `φ̂₂` are printed as
  `τ₁ ↦ τ₁ * τ₀` (carried over from involutions in `b₁(n)` and `b₂(n)`). For general hypermaps
  `τ₁ ∈ b̂_{k,p}(n)` satisfying `τ₀ τ₁ τ₀ = τ₁⁻¹`, right multiplication by `τ₀` fails both
  `IsDeltaSymmetric` (e.g., `fig12Hypermap * tau0 3` has 2-cycle `(2, -2)` and
  `erratum3Prop9B1Witness * tau0 2` has 1-cycle count `1 ≠ 2`) and cycle count
  (`fig14Hypermap * tau0 3` has `3 ≠ 2` cycles). The repaired bijections are `τ₁ ↦ τ₁⁻¹`.
- Statement discrepancies in Definition 13 for `NC^{K,p}(n)` (lines 987–988): on `n = 3, p = 1`,
  `erratum3KleinPiUWitness⁻¹ = (1, 3, -2)(-1, 2, -3)` lies in `ncKleinPermSlice 1 3 0 1`
  (`1 ≤ u < v < 3`) yet fails `π(u) = -v`, while `fig14Hypermap⁻¹ = (1, -3, 2)(-1, -2, 3)` lies
  in `ncKleinPermSlice 1 3 1 2` (`v = 3 = n`) and fails `v < n`.
- Mathematical discrepancy in the Remark (lines 1001–1003): while `permToFinpartition` is
  injective on disk non-crossing permutations (`ncDisk n`) and more generally whenever
  `orbitCount γ = 1`, it is not injective on annular non-crossing permutations with a
  through-block visiting both boundary circles. On `n = 4, p = 1`, the distinct 4-cycles
  `remarkTorusWitness1 = (1, 3, 4, 2)` and `remarkTorusWitness2 = (1, 4, 3, 2)` both belong to
  `ncTorusPermSlice 1 4 0 1` (`⊆ ncTorusPerm 1 4`) and induce the same top partition `⊤`;
  similarly `remarkKleinWitness1` and `remarkKleinWitness2` both belong to `ncKleinPerm 1 4` with
  the same partition.
-/

public section

namespace Papers.arxiv_2510_22308

open Equiv Equiv.Perm Finset TauCeti

/-! ### Shared Helpers -/

section Helpers

private theorem no_fixpoint_inv_iff {n : ℕ} (π : Equiv.Perm (Fin n × Bool)) :
    (∀ x, (tau0 n * π⁻¹) x ≠ x) ↔ ∀ x, (tau0 n * π) x ≠ x := by
  constructor <;> intro h x hfix <;> rw [Equiv.Perm.mul_apply] at hfix
  · have hpx : π x = tau0 n x := by simpa [tau0_involutive] using congrArg (tau0 n) hfix
    have h1 : π⁻¹ (tau0 n x) = x := by rw [← hpx]; simp
    exact h (tau0 n x) (by rw [Equiv.Perm.mul_apply, h1])
  · have hpx : π⁻¹ x = tau0 n x := by simpa [tau0_involutive] using congrArg (tau0 n) hfix
    have h1 : π (tau0 n x) = x := by rw [← hpx]; simp
    exact h (tau0 n x) (by rw [Equiv.Perm.mul_apply, h1])

private theorem conj_tau0_inv_iff {n : ℕ} (π : Equiv.Perm (Fin n × Bool)) :
    tau0 n * π⁻¹ * tau0 n = (π⁻¹)⁻¹ ↔ tau0 n * π * tau0 n = π⁻¹ := by
  constructor <;> intro h
  · have hi := congrArg (·⁻¹) h
    simpa [mul_inv_rev, tau0_inv, mul_assoc] using hi
  · have hi := congrArg (·⁻¹) h
    simpa [mul_inv_rev, tau0_inv, mul_assoc] using hi

private theorem isDeltaSymmetric_of_conj_of_no_fixpoint {n : ℕ} {π : Equiv.Perm (Fin n × Bool)}
    (hconj : tau0 n * π * tau0 n = π⁻¹) (hne : ∀ x, (tau0 n * π) x ≠ x) :
    IsDeltaSymmetric n π := by
  refine (isDeltaSymmetric_iff n π).2 ⟨fun r ⟨hr, _⟩ ↦ ?_, hconj⟩
  exact hne (r, true) (by rw [Equiv.Perm.mul_apply, hr, tau0_apply]; rfl)

private theorem isPretransitive_closure_inv_iff {α : Type*} (π γ : Equiv.Perm α) :
    MulAction.IsPretransitive (Subgroup.closure {π⁻¹, γ}) α ↔
      MulAction.IsPretransitive (Subgroup.closure {π, γ}) α := by
  have hcl : Subgroup.closure ({π⁻¹, γ} : Set (Equiv.Perm α)) = Subgroup.closure {π, γ} := by
    refine le_antisymm ((Subgroup.closure_le _).2 ?_) ((Subgroup.closure_le _).2 ?_)
    · rintro σ (hσ | hσ) <;> rw [hσ]
      · exact inv_mem (Subgroup.subset_closure (by simp))
      · exact Subgroup.subset_closure (by simp)
    · rintro σ (hσ | hσ) <;> rw [hσ]
      · exact inv_inv π ▸ inv_mem (Subgroup.subset_closure (by simp))
      · exact Subgroup.subset_closure (by simp)
  rw [hcl]

private theorem isPretransitive_of_two_halves {α : Type*} {π γ : Equiv.Perm α} {f : α → Bool}
    (hsame : ∀ p q : α, f p = f q → γ.SameCycle p q)
    {x₀ : α} (hx₀ : f x₀ = true) (hπx₀ : f (π x₀) = false) :
    MulAction.IsPretransitive (Subgroup.closure {π, γ}) α := by
  refine ⟨fun x y ↦ ?_⟩
  let G := Subgroup.closure ({π, γ} : Set (Equiv.Perm α))
  have hπG : π ∈ G := Subgroup.subset_closure (by simp)
  have hγG : γ ∈ G := Subgroup.subset_closure (by simp)
  have hstep : ∀ p q : α, f p = f q → ∃ g : G, (g : Equiv.Perm α) p = q := fun p q hpq ↦ by
    obtain ⟨k, hk⟩ := hsame p q hpq; exact ⟨⟨γ ^ k, zpow_mem hγG k⟩, hk⟩
  by_cases hxy : f x = f y
  · obtain ⟨g, hg⟩ := hstep x y hxy; exact ⟨g, hg⟩
  · cases hx : f x
    · have hy : f y = true := by cases hy' : f y <;> simp_all
      obtain ⟨g₁, hg₁⟩ := hstep x (π x₀) (hx.trans hπx₀.symm)
      obtain ⟨g₂, hg₂⟩ := hstep x₀ y (hx₀.trans hy.symm)
      refine ⟨g₂ * ⟨π⁻¹, inv_mem hπG⟩ * g₁, ?_⟩
      change (g₂ : Equiv.Perm α) (π⁻¹ ((g₁ : Equiv.Perm α) x)) = y
      have hcancel : π⁻¹ (π x₀) = x₀ := by rw [← Equiv.Perm.mul_apply, inv_mul_cancel]; rfl
      rw [hg₁, hcancel, hg₂]
    · have hy : f y = false := by cases hy' : f y <;> simp_all
      obtain ⟨g₁, hg₁⟩ := hstep x x₀ (hx.trans hx₀.symm)
      obtain ⟨g₂, hg₂⟩ := hstep (π x₀) y (hπx₀.trans hy.symm)
      refine ⟨g₂ * ⟨π, hπG⟩ * g₁, ?_⟩
      change (g₂ : Equiv.Perm α) (π ((g₁ : Equiv.Perm α) x)) = y
      rw [hg₁, hg₂]

private theorem perm_preserves_bool_of_forall_true {α : Type*} [Finite α]
    (π : Equiv.Perm α) (f : α → Bool) (hmaps : ∀ x, f x = true → f (π x) = true) (x : α) :
    f (π x) = true ↔ f x = true := by
  classical
  let _ := Fintype.ofFinite α
  let s := (Finset.univ : Finset α).filter fun z ↦ f z = true
  have hsub : s.image π ⊆ s := fun y hy ↦ by
    rcases Finset.mem_image.1 hy with ⟨z, hz, rfl⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hmaps z (Finset.mem_filter.1 hz).2⟩
  have heq := Finset.eq_of_subset_of_card_le hsub
    (by rw [Finset.card_image_of_injective _ π.injective])
  refine ⟨fun hx ↦ ?_, hmaps x⟩
  have hm : π x ∈ s.image π := by rw [heq]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩
  rcases Finset.mem_image.1 hm with ⟨z, hz, hzx⟩
  rw [← π.injective hzx]; exact (Finset.mem_filter.1 hz).2

private theorem bipartiteOrientable_even_apply {n : ℕ}
    {π : Equiv.Perm (Fin (2 * n))} {π' : Equiv.Perm (Fin n)}
    (hpm : TauCeti.IsPerfectMatching π) (hodd : ∀ a : Fin (2 * n), Odd a.1 → Even (π a).1)
    (hmap : ∀ k : Fin n, (π' k : ℕ) = (π ⟨2 * k.1 + 1, by omega⟩ : ℕ) / 2)
    (k : Fin n) :
    (π ⟨2 * k.1, by omega⟩ : ℕ) = 2 * (π'⁻¹ k : ℕ) + 1 ∧
      (π ⟨2 * k.1 + 1, by omega⟩ : ℕ) = 2 * (π' k : ℕ) := by
  have hEven : ∀ j : Fin n, π ⟨2 * j.1 + 1, by omega⟩ = ⟨2 * (π' j : ℕ), by omega⟩ := fun j ↦ by
    have he := hodd ⟨2 * j.1 + 1, by omega⟩ ⟨j.1, rfl⟩
    have hm := hmap j
    rcases he with ⟨r, hr⟩
    apply Fin.ext; dsimp only at hr hm ⊢; omega
  refine ⟨?_, congrArg Fin.val (hEven k)⟩
  have hk := congrArg π (hEven (π'⁻¹ k))
  have harg : (⟨2 * (π' (π'⁻¹ k) : ℕ), by omega⟩ : Fin (2 * n)) = ⟨2 * k.1, by omega⟩ :=
    Fin.ext (by simp)
  rw [hpm.apply_apply, harg] at hk
  simpa using congrArg Fin.val hk.symm

end Helpers

/-! ### Proposition 9: Bijections for `â_{1,p}(n)`, `b̂_{1,p}(n)`, and `b̂_{2,p}(n)` -/

section Proposition9

/-- **Proposition 9 (Toroidal case)**: as subsets of `Equiv.Perm (Fin n)`,
`orientableHypermaps 1 p n` (`â_{1,p}(n)`) equals `ncTorusPerm p n` (`NC^{T,p}(n)`). -/
theorem orientableHypermaps_one_eq_ncTorusPerm (p n : ℕ) :
    orientableHypermaps 1 p n = ncTorusPerm p n := by
  ext π'; constructor
  · intro hπ'
    let π := ((bipartiteOrientableEquivHypermap 1 p n).symm ⟨π', hπ'⟩).1
    have hπ : π ∈ bipartiteOrientableRibbonGraphs 1 p n :=
      ((bipartiteOrientableEquivHypermap 1 p n).symm ⟨π', hπ'⟩).2
    have hmem := (mem_bipartiteOrientableRibbonGraphs_iff).1 hπ
    have hpm := hmem.1.1
    have hodd := hmem.2.1
    have hmap : ∀ k : Fin n, (π' k : ℕ) = (π ⟨2 * k.1 + 1, by omega⟩ : ℕ) / 2 := fun k ↦ by
      have happ := bipartiteOrientableEquivHypermap_apply
        ((bipartiteOrientableEquivHypermap 1 p n).symm ⟨π', hπ'⟩) k
      rw [Equiv.apply_symm_apply] at happ
      exact happ
    have hio := fun k ↦ bipartiteOrientable_even_apply hpm hodd hmap k
    obtain ⟨u₀, hu₀_ev, hu₀_lt, hv₀_lt, hcr, hmin⟩ :=
      exists_min_even_crossing_lt_of_mem_bipartiteOrientable hπ
    have hv₀_odd : Odd (π u₀).1 := by
      rcases hio ⟨u₀.1 / 2, by have := u₀.isLt; omega⟩ with ⟨h1, _⟩
      have hu₀_eq : (⟨2 * (u₀.1 / 2), by have := u₀.isLt; omega⟩ : Fin (2 * n)) = u₀ := by
        apply Fin.ext; rcases hu₀_ev with ⟨r, hr⟩; dsimp; omega
      rw [hu₀_eq] at h1
      exact ⟨(π'⁻¹ ⟨u₀.1 / 2, by have := u₀.isLt; omega⟩ : ℕ), by omega⟩
    let u : Fin n := ⟨u₀.1 / 2, by have := u₀.isLt; omega⟩
    let v : Fin n := ⟨(π u₀).1 / 2, by have := (π u₀).isLt; omega⟩
    have hu₀_val : u₀ = ⟨2 * u.1, by omega⟩ := by
      apply Fin.ext; rcases hu₀_ev with ⟨r, hr⟩; dsimp [u]; omega
    have hv₀_val : π u₀ = ⟨2 * v.1 + 1, by omega⟩ := by
      apply Fin.ext; rcases hv₀_odd with ⟨r, hr⟩; dsimp [v]; omega
    have hu_nat : (u₀ : ℕ) = 2 * u.1 := by simp [hu₀_val]
    have hv_nat : (π u₀ : ℕ) = 2 * v.1 + 1 := by simp [hv₀_val]
    have hπ'inv_u : π'⁻¹ u = v := by
      apply Fin.ext
      have h1 : (π u₀ : ℕ) = 2 * (π'⁻¹ u : ℕ) + 1 := by
        have h0 := (hio u).1
        rwa [← hu₀_val] at h0
      omega
    have huv : u < v := by
      change u.1 < v.1
      have hlt_val : (u₀ : ℕ) < (π u₀ : ℕ) := hu₀_lt
      have hle : u.1 ≤ v.1 := by omega
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hlt
      · exfalso
        rcases hcr with ⟨a, ha1, ha2, _⟩ | ⟨a, _, ha2, ha3⟩
        · have ha1' : (u₀ : ℕ) < a.1 := ha1
          have ha2' : a.1 < (π u₀ : ℕ) := ha2
          omega
        · have ha2' : (u₀ : ℕ) < (π a : ℕ) := ha2
          have ha3' : (π a : ℕ) < (π u₀ : ℕ) := ha3
          omega
    have hv_lt : (v : ℕ) + 1 < n := by
      have h1 := hv₀_lt; omega
    have hno_through : ∀ a : Fin n, a < u → ¬ (u ≤ π'⁻¹ a ∧ π'⁻¹ a ≤ v) := by
      intro a hau ⟨hu_pa, hpa_v⟩
      let y : Fin (2 * n) := ⟨2 * a.1, by omega⟩
      have hy_ev : Even y.1 := ⟨a.1, by dsimp [y]; omega⟩
      have hy_lt : y < u₀ := by
        change y.1 < u₀.1; rw [hu_nat]; change 2 * a.1 < 2 * u.1
        exact Nat.mul_lt_mul_of_pos_left hau two_pos
      have hy_val : (π y : ℕ) = 2 * (π'⁻¹ a : ℕ) + 1 := (hio a).1
      have h1 : u₀ ≤ π y := by
        change u₀.1 ≤ (π y : ℕ); have : u.1 ≤ (π'⁻¹ a : ℕ) := hu_pa; omega
      have h2 : π y ≤ π u₀ := by
        change (π y : ℕ) ≤ (π u₀ : ℕ); have : (π'⁻¹ a : ℕ) ≤ v.1 := hpa_v; omega
      exact hmin y hy_ev hy_lt ⟨h1, h2⟩
    have htrans : MulAction.IsPretransitive (Subgroup.closure {π', torusRefPerm u v}) (Fin n) := by
      have hex_out : ∃ w : Fin n, (u ≤ w ∧ w ≤ v) ∧
          (¬ (u ≤ π' w ∧ π' w ≤ v) ∨ ¬ (u ≤ π'⁻¹ w ∧ π'⁻¹ w ≤ v)) := by
        rcases hcr with ⟨a, ha1, ha2, ha3⟩ | ⟨a, ha1, ha2, ha3⟩
        · have ha1' : (u₀ : ℕ) < a.1 := ha1
          have ha2' : a.1 < (π u₀ : ℕ) := ha2
          have ha3' : (π u₀ : ℕ) < (π a : ℕ) := ha3
          by_cases ha_ev : Even a.1
          · let w : Fin n := ⟨a.1 / 2, by have := a.isLt; omega⟩
            have ha_eq : a = ⟨2 * w.1, by omega⟩ := by
              apply Fin.ext; rcases ha_ev with ⟨r, hr⟩; dsimp [w]; omega
            have ha_nat : a.1 = 2 * w.1 := by simp [ha_eq]
            have hπa : (π a : ℕ) = 2 * (π'⁻¹ w : ℕ) + 1 := by
              have h0 := (hio w).1; rwa [← ha_eq] at h0
            refine ⟨w, ⟨by change u.1 ≤ w.1; omega,
              by change w.1 ≤ v.1; omega⟩, Or.inr fun h ↦ ?_⟩
            have hle : (π'⁻¹ w : ℕ) ≤ v.1 := h.2
            omega
          · have ha_odd : Odd a.1 := Nat.not_even_iff_odd.1 ha_ev
            let w : Fin n := ⟨a.1 / 2, by have := a.isLt; omega⟩
            have ha_eq : a = ⟨2 * w.1 + 1, by omega⟩ := by
              apply Fin.ext; rcases ha_odd with ⟨r, hr⟩; dsimp [w]; omega
            have ha_nat : a.1 = 2 * w.1 + 1 := by simp [ha_eq]
            have hπa : (π a : ℕ) = 2 * (π' w : ℕ) := by
              have h0 := (hio w).2; rwa [← ha_eq] at h0
            refine ⟨w, ⟨by change u.1 ≤ w.1; omega,
              by change w.1 ≤ v.1; omega⟩, Or.inl fun h ↦ ?_⟩
            have hle : (π' w : ℕ) ≤ v.1 := h.2
            omega
        · have ha1' : a.1 < (u₀ : ℕ) := ha1
          have ha2' : (u₀ : ℕ) < (π a : ℕ) := ha2
          have ha3' : (π a : ℕ) < (π u₀ : ℕ) := ha3
          by_cases hπa_ev : Even (π a).1
          · let w : Fin n := ⟨(π a).1 / 2, by have := (π a).isLt; omega⟩
            have hπa_eq : π a = ⟨2 * w.1, by omega⟩ := by
              apply Fin.ext; rcases hπa_ev with ⟨r, hr⟩; dsimp [w]; omega
            have hπa_nat : (π a : ℕ) = 2 * w.1 := by simp [hπa_eq]
            have hπw : π ⟨2 * w.1, by omega⟩ = a := by rw [← hπa_eq, hpm.apply_apply]
            have hw_pi : 2 * (π'⁻¹ w : ℕ) + 1 = a.1 := by
              have h1 := (hio w).1; rw [hπw] at h1; exact h1.symm
            refine ⟨w, ⟨by change u.1 ≤ w.1; omega,
              by change w.1 ≤ v.1; omega⟩, Or.inr fun h ↦ ?_⟩
            have hle : u.1 ≤ (π'⁻¹ w : ℕ) := h.1
            omega
          · have hπa_odd : Odd (π a).1 := Nat.not_even_iff_odd.1 hπa_ev
            let w : Fin n := ⟨(π a).1 / 2, by have := (π a).isLt; omega⟩
            have hπa_eq : π a = ⟨2 * w.1 + 1, by omega⟩ := by
              apply Fin.ext; rcases hπa_odd with ⟨r, hr⟩; dsimp [w]; omega
            have hπa_nat : (π a : ℕ) = 2 * w.1 + 1 := by simp [hπa_eq]
            have hπw : π ⟨2 * w.1 + 1, by omega⟩ = a := by rw [← hπa_eq, hpm.apply_apply]
            have hw_pi : (π' w : ℕ) = a.1 / 2 := by rw [hmap w, hπw]
            refine ⟨w, ⟨by change u.1 ≤ w.1; omega,
              by change w.1 ≤ v.1; omega⟩, Or.inl fun h ↦ ?_⟩
            have hle : u.1 ≤ (π' w : ℕ) := h.1
            omega
      rcases hex_out with ⟨w, hw, hdir | hdir⟩
      · exact isPretransitive_closure_torusRefPerm huv hv_lt hw hdir
      · exact (isPretransitive_closure_inv_iff π' (torusRefPerm u v)).1
          (isPretransitive_closure_torusRefPerm huv hv_lt hw hdir)
    have hsplit := orbitCount_inv_mul_torusRefPerm π' huv hv_lt hπ'inv_u
    have horb_γ := orbitCount_torusRefPerm huv hv_lt
    have hmem' := (mem_orientableHypermaps_iff).1 hπ'
    have hnc : IsNoncrossingWrt π' (torusRefPerm u v) := by
      rw [isNoncrossingWrt_iff_isPretransitive]
      refine ⟨htrans, ?_⟩
      rw [hsplit, horb_γ, Fintype.card_fin]
      have h1 := hmem'.1; have h2 := hmem'.2; omega
    exact mem_ncTorusPerm_iff.2 ⟨u, v, huv, hv_lt,
      mem_ncTorusPermSlice_iff.2 ⟨mem_ncSet_iff.2 hnc, hπ'inv_u, hmem'.1, hno_through⟩⟩
  · intro hπ'
    obtain ⟨u, v, huv, hv_lt, hslice⟩ := mem_ncTorusPerm_iff.1 hπ'
    obtain ⟨hnc, hπ'inv_u, horb_π', _⟩ := mem_ncTorusPermSlice_iff.1 hslice
    have hsplit := orbitCount_inv_mul_torusRefPerm π' huv hv_lt hπ'inv_u
    have horb_γ := orbitCount_torusRefPerm huv hv_lt
    have heul := (isNoncrossingWrt_iff π' (torusRefPerm u v)).1 (mem_ncSet_iff.1 hnc) |>.2
    rw [hsplit, horb_γ, Fintype.card_fin] at heul
    exact (mem_orientableHypermaps_iff).2 ⟨horb_π', by omega⟩

/-- Equivalence `â_{1,p}(n) ≃ NC^{T,p}(n)` induced by `orientableHypermaps_one_eq_ncTorusPerm`. -/
def orientableHypermapsGenusOneEquivTorusP (p n : ℕ) :
    orientableHypermaps 1 p n ≃ ncTorusPerm p n where
  toFun π := ⟨π.1, orientableHypermaps_one_eq_ncTorusPerm p n ▸ π.2⟩
  invFun π := ⟨π.1, (orientableHypermaps_one_eq_ncTorusPerm p n).symm ▸ π.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward evaluation of `orientableHypermapsGenusOneEquivTorusP`. -/
@[simp, grind =] theorem orientableHypermapsGenusOneEquivTorusP_apply (p n : ℕ)
    (π : orientableHypermaps 1 p n) :
    (orientableHypermapsGenusOneEquivTorusP p n π : Equiv.Perm (Fin n)) = π.1 := by rfl

/-- Inverse evaluation of `orientableHypermapsGenusOneEquivTorusP`. -/
@[simp, grind =] theorem orientableHypermapsGenusOneEquivTorusP_symm_apply (p n : ℕ)
    (π : ncTorusPerm p n) :
    ((orientableHypermapsGenusOneEquivTorusP p n).symm π : Equiv.Perm (Fin n)) = π.1 := by rfl

/-- Cardinality identity `|â_{1,p}(n)| = |NC^{T,p}(n)|` for all `p, n : ℕ`. -/
theorem card_orientableHypermaps_one (p n : ℕ) :
    Fintype.card (orientableHypermaps 1 p n) = Fintype.card (ncTorusPerm p n) :=
  Fintype.card_congr (orientableHypermapsGenusOneEquivTorusP p n)

private theorem inv_mem_ncSymAnnularP_of_mem {p n : ℕ} {τ₁ : Equiv.Perm (Fin n × Bool)}
    (hτ₁ : τ₁ ∈ nonorientableHypermaps 1 p n) :
    τ₁⁻¹ ∈ ncSymAnnularP p n := by
  obtain ⟨hc1, hc2, hconj, hne, ⟨a, ha⟩⟩ := (mem_nonorientableHypermaps_iff).1 hτ₁
  have hn : 0 < n := a.pos
  let π := τ₁⁻¹
  have hconj_π : tau0 n * π * tau0 n = π⁻¹ := (conj_tau0_inv_iff τ₁).2 hconj
  have hne_π : ∀ x, (tau0 n * π) x ≠ x := (no_fixpoint_inv_iff τ₁).2 hne
  have hδ : IsDeltaSymmetric n π := isDeltaSymmetric_of_conj_of_no_fixpoint hconj_π hne_π
  have horb_π : TauCeti.orbitCount π = 2 * p := by simpa [π] using hc1
  have horb_prod :
      TauCeti.orbitCount (π⁻¹ * tildeOne n) = TauCeti.orbitCount (tildeOne n * τ₁) := by
    change TauCeti.orbitCount ((τ₁⁻¹)⁻¹ * tildeOne n) = _
    rw [inv_inv, TauCeti.orbitCount_mul_comm]
  have horb_tilde : TauCeti.orbitCount (tildeOne n) = 2 := by
    rw [orbitCount_tildeOne, ite_eq_right hn.ne']
  have htrans : MulAction.IsPretransitive (Subgroup.closure {π, tildeOne n}) (Fin n × Bool) := by
    let x₀ := π⁻¹ (a, true)
    have hx₀ : (!x₀.2) = true := by
      have h1 : x₀ = τ₁ (a, true) := rfl
      rw [h1, ha]; rfl
    have hπx₀ : (!(π x₀).2) = false := by
      have h1 : π x₀ = (a, true) := by simp [x₀, π]
      rw [h1]; rfl
    exact isPretransitive_of_two_halves (π := π) (γ := tildeOne n) (f := fun z ↦ !z.2)
      (fun p q hpq ↦ sameCycle_tildeOne_iff.2 (Bool.not_inj hpq)) hx₀ hπx₀
  have hnc : IsNoncrossingWrt π (tildeOne n) := by
    rw [isNoncrossingWrt_iff_isPretransitive]
    refine ⟨htrans, ?_⟩
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  exact (mem_ncSymAnnularP_iff).2 ⟨(mem_ncSymAnnular_iff).2 ⟨hnc, hδ⟩, horb_π, hne_π⟩

private theorem inv_mem_nonorientableHypermaps_one_of_mem {p n : ℕ}
    {π : Equiv.Perm (Fin n × Bool)} (hπ : π ∈ ncSymAnnularP p n) :
    π⁻¹ ∈ nonorientableHypermaps 1 p n := by
  obtain ⟨hsym, horb_π, hne_π⟩ := (mem_ncSymAnnularP_iff).1 hπ
  obtain ⟨hnc, hδ⟩ := (mem_ncSymAnnular_iff).1 hsym
  have _ : Nonempty (Fin n × Bool) := hnc.nonempty
  have hn : 0 < n := (Classical.arbitrary (Fin n × Bool)).1.pos
  obtain ⟨htrans, heul⟩ := (isNoncrossingWrt_iff_isPretransitive π (tildeOne n)).1 hnc
  have hconj : tau0 n * π⁻¹ * tau0 n = (π⁻¹)⁻¹ := (conj_tau0_inv_iff π).2 hδ.2
  have hne : ∀ x, (tau0 n * π⁻¹) x ≠ x := (no_fixpoint_inv_iff π).2 hne_π
  have htw : ∃ a : Fin n, (π⁻¹ (a, true)).2 = false := by
    by_contra hno; push Not at hno
    have hmaps : ∀ z : Fin n × Bool, z.2 = true → (π⁻¹ z).2 = true := by
      rintro ⟨a, (_ | _)⟩ hz
      · simp at hz
      · cases hb : (π⁻¹ (a, true)).2 <;> [exact absurd hb (hno a); rfl]
    have hpres_inv : ∀ z : Fin n × Bool, (π⁻¹ z).2 = true ↔ z.2 = true :=
      perm_preserves_bool_of_forall_true π⁻¹ (fun z ↦ z.2) hmaps
    have hpres : ∀ z : Fin n × Bool, (π z).2 = true ↔ z.2 = true := fun z ↦ by
      have h := (hpres_inv (π z)).symm
      rwa [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply] at h
    have hinv_G : ∀ g ∈ Subgroup.closure ({π, tildeOne n} : Set (Equiv.Perm (Fin n × Bool))),
        ∀ z : Fin n × Bool, (g z).2 = true ↔ z.2 = true := fun g hg ↦ by
      induction hg using Subgroup.closure_induction with
      | mem f hf => intro z; rcases hf with rfl | rfl <;> [exact hpres z; simp]
      | one => intro z; rfl
      | mul _ _ _ _ ih₁ ih₂ => intro z; exact (ih₁ _).trans (ih₂ z)
      | inv f _ ih => intro z; simpa using (ih (f⁻¹ z)).symm
    let i0 : Fin n := ⟨0, hn⟩
    obtain ⟨⟨g, hg⟩, hgx⟩ := htrans.exists_smul_eq (i0, true) (i0, false)
    have h1 := (hinv_G g hg (i0, true)).2 rfl
    change (g (i0, true)).2 = true at h1; change g (i0, true) = (i0, false) at hgx
    rw [hgx] at h1; simp at h1
  have horb_inv : TauCeti.orbitCount π⁻¹ = 2 * p := by simpa using horb_π
  have horb_tilde : TauCeti.orbitCount (tildeOne n) = 2 := by
    rw [orbitCount_tildeOne, ite_eq_right hn.ne']
  have horb_prod : TauCeti.orbitCount (tildeOne n * π⁻¹) = TauCeti.orbitCount (π⁻¹ * tildeOne n) :=
    TauCeti.orbitCount_mul_comm _ _
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at heul
  exact (mem_nonorientableHypermaps_iff).2 ⟨horb_inv, by omega, hconj, hne, htw⟩

/-- **Proposition 9 (Projective-plane case, repaired)**: bijection `b̂_{1,p}(n) ≃ NC^{δ,p}(n, -n)`
mapping `τ₁ ↦ τ₁⁻¹` (inverse `π ↦ π⁻¹`). -/
def nonorientableHypermapsGenusOneEquivSymAnnularP (p n : ℕ) :
    nonorientableHypermaps 1 p n ≃ ncSymAnnularP p n where
  toFun τ₁ := ⟨τ₁.1⁻¹, inv_mem_ncSymAnnularP_of_mem τ₁.2⟩
  invFun π := ⟨π.1⁻¹, inv_mem_nonorientableHypermaps_one_of_mem π.2⟩
  left_inv τ₁ := Subtype.ext (inv_inv τ₁.1)
  right_inv π := Subtype.ext (inv_inv π.1)

/-- Forward evaluation of `nonorientableHypermapsGenusOneEquivSymAnnularP`. -/
@[simp, grind =] theorem nonorientableHypermapsGenusOneEquivSymAnnularP_apply (p n : ℕ)
    (τ₁ : nonorientableHypermaps 1 p n) :
    (nonorientableHypermapsGenusOneEquivSymAnnularP p n τ₁ : Equiv.Perm (Fin n × Bool)) = τ₁.1⁻¹ :=
  by rfl

/-- Inverse evaluation of `nonorientableHypermapsGenusOneEquivSymAnnularP`. -/
@[simp, grind =] theorem nonorientableHypermapsGenusOneEquivSymAnnularP_symm_apply (p n : ℕ)
    (π : ncSymAnnularP p n) :
    ((nonorientableHypermapsGenusOneEquivSymAnnularP p n).symm π : Equiv.Perm (Fin n × Bool)) =
      π.1⁻¹ := by rfl

/-- Cardinality identity `|b̂_{1,p}(n)| = |NC^{δ,p}(n, -n)|` for all `p, n : ℕ`. -/
theorem card_nonorientableHypermaps_one (p n : ℕ) :
    Fintype.card (nonorientableHypermaps 1 p n) = Fintype.card (ncSymAnnularP p n) :=
  Fintype.card_congr (nonorientableHypermapsGenusOneEquivSymAnnularP p n)

private theorem inv_mem_ncKleinPerm_of_mem {p n : ℕ} {τ₁ : Equiv.Perm (Fin n × Bool)}
    (hτ₁ : τ₁ ∈ nonorientableHypermaps 2 p n) :
    τ₁⁻¹ ∈ ncKleinPerm p n := by
  obtain ⟨hc1, hc2, hconj_τ, hne_τ, ⟨a₀, ha₀⟩⟩ := (mem_nonorientableHypermaps_iff).1 hτ₁
  let π := τ₁⁻¹
  have hconj : tau0 n * π * tau0 n = π⁻¹ := (conj_tau0_inv_iff τ₁).2 hconj_τ
  have hne : ∀ x, (tau0 n * π) x ≠ x := (no_fixpoint_inv_iff τ₁).2 hne_τ
  have hδ : IsDeltaSymmetric n π := isDeltaSymmetric_of_conj_of_no_fixpoint hconj hne
  classical
  let S := (Finset.univ : Finset (Fin n)).filter fun a ↦ (τ₁ (a, true)).2 = false
  have hS : S.Nonempty := ⟨a₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha₀⟩⟩
  let u := S.min' hS
  have hu_tw : (τ₁ (u, true)).2 = false := (Finset.mem_filter.1 (S.min'_mem hS)).2
  let v := (τ₁ (u, true)).1
  have hτ_uv : τ₁ (u, true) = (v, false) := Prod.ext rfl hu_tw
  have huv_ne : u ≠ v := fun heq ↦
    hne_τ (u, true) (by rw [Equiv.Perm.mul_apply, hτ_uv, heq]; rfl)
  have hv_tw : (τ₁ (v, true)).2 = false := by
    have h1 := DFunLike.congr_fun hconj_τ (v, false)
    change tau0 n (τ₁ (tau0 n (v, false))) = τ₁⁻¹ (v, false) at h1
    have h2 : τ₁⁻¹ (v, false) = (u, true) := by rw [← hτ_uv]; simp
    have h0 : tau0 n (v, false) = (v, true) := rfl
    rw [h0, h2] at h1
    have h3 := congrArg (tau0 n) h1
    rw [tau0_involutive] at h3
    rw [h3]; rfl
  have huv : u < v := by
    rcases lt_trichotomy u v with hlt | heq | hgt
    · exact hlt
    · exact absurd heq huv_ne
    · exact absurd (S.min'_le v (Finset.mem_filter.2 ⟨Finset.mem_univ _, hv_tw⟩)) (not_le_of_gt hgt)
  have hπinv_u : π⁻¹ (u, true) = (v, false) := hτ_uv
  have hbelow : ∀ a : Fin n, a < u → (π⁻¹ (a, true)).2 = true := fun a hau ↦ by
    cases hb : (τ₁ (a, true)).2
    · exact absurd (S.min'_le a (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩)) (not_le_of_gt hau)
    · simpa [π] using hb
  have horb_π : TauCeti.orbitCount π = 2 * p := by simpa [π] using hc1
  have horb_tilde : TauCeti.orbitCount (π⁻¹ * tildeOne n) = TauCeti.orbitCount (tildeOne n * τ₁) :=
    TauCeti.orbitCount_mul_comm _ _
  have hsplit := orbitCount_inv_mul_kleinRefPerm π huv hδ.2 hπinv_u
  have heul_sum : TauCeti.orbitCount π + TauCeti.orbitCount (π⁻¹ * kleinRefPerm u v) = 2 * n := by
    omega
  have htrans := isPretransitive_closure_kleinRefPerm π huv hδ.2 heul_sum
  have horb_γ := orbitCount_kleinRefPerm huv
  have hnc : IsNoncrossingWrt π (kleinRefPerm u v) := by
    rw [isNoncrossingWrt_iff_isPretransitive]
    refine ⟨htrans, ?_⟩
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  exact mem_ncKleinPerm_iff.2 ⟨u, v, huv, mem_ncKleinPermSlice_iff.2
    ⟨(mem_ncDeltaSet_iff).2 ⟨hnc, hδ⟩, hne, horb_π, hπinv_u, hbelow⟩⟩

private theorem inv_mem_nonorientableHypermaps_two_of_mem {p n : ℕ}
    {π : Equiv.Perm (Fin n × Bool)} (hπ : π ∈ ncKleinPerm p n) :
    π⁻¹ ∈ nonorientableHypermaps 2 p n := by
  obtain ⟨u, v, huv, hslice⟩ := mem_ncKleinPerm_iff.1 hπ
  obtain ⟨hncδ, hne_π, horb_π, hπinv_u, _⟩ := mem_ncKleinPermSlice_iff.1 hslice
  obtain ⟨hnc, hδ⟩ := (mem_ncDeltaSet_iff).1 hncδ
  have hconj : tau0 n * π⁻¹ * tau0 n = (π⁻¹)⁻¹ := (conj_tau0_inv_iff π).2 hδ.2
  have hne : ∀ x, (tau0 n * π⁻¹) x ≠ x := (no_fixpoint_inv_iff π).2 hne_π
  have hsplit := orbitCount_inv_mul_kleinRefPerm π huv hδ.2 hπinv_u
  have horb_γ := orbitCount_kleinRefPerm huv
  have heul := (isNoncrossingWrt_iff π (kleinRefPerm u v)).1 hnc |>.2
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at heul
  have horb_inv : TauCeti.orbitCount π⁻¹ = 2 * p := by simpa using horb_π
  have horb_tilde : TauCeti.orbitCount (tildeOne n * π⁻¹) = TauCeti.orbitCount (π⁻¹ * tildeOne n) :=
    TauCeti.orbitCount_mul_comm _ _
  have htw : ∃ a : Fin n, (π⁻¹ (a, true)).2 = false := ⟨u, by rw [hπinv_u]⟩
  exact (mem_nonorientableHypermaps_iff).2 ⟨horb_inv, by omega, hconj, hne, htw⟩

/-- **Proposition 9 (Klein bottle case, repaired)**: bijection `b̂_{2,p}(n) ≃ NC^{K,p}(n)`
mapping `τ₁ ↦ τ₁⁻¹` (inverse `π ↦ π⁻¹`). -/
def nonorientableHypermapsGenusTwoEquivKleinP (p n : ℕ) :
    nonorientableHypermaps 2 p n ≃ ncKleinPerm p n where
  toFun τ₁ := ⟨τ₁.1⁻¹, inv_mem_ncKleinPerm_of_mem τ₁.2⟩
  invFun π := ⟨π.1⁻¹, inv_mem_nonorientableHypermaps_two_of_mem π.2⟩
  left_inv τ₁ := Subtype.ext (inv_inv τ₁.1)
  right_inv π := Subtype.ext (inv_inv π.1)

/-- Forward evaluation of `nonorientableHypermapsGenusTwoEquivKleinP`. -/
@[simp, grind =] theorem nonorientableHypermapsGenusTwoEquivKleinP_apply (p n : ℕ)
    (τ₁ : nonorientableHypermaps 2 p n) :
    (nonorientableHypermapsGenusTwoEquivKleinP p n τ₁ : Equiv.Perm (Fin n × Bool)) = τ₁.1⁻¹ := by
  rfl

/-- Inverse evaluation of `nonorientableHypermapsGenusTwoEquivKleinP`. -/
@[simp, grind =] theorem nonorientableHypermapsGenusTwoEquivKleinP_symm_apply (p n : ℕ)
    (π : ncKleinPerm p n) :
    ((nonorientableHypermapsGenusTwoEquivKleinP p n).symm π : Equiv.Perm (Fin n × Bool)) = π.1⁻¹ :=
  by rfl

/-- Cardinality identity `|b̂_{2,p}(n)| = |NC^{K,p}(n)|` for all `p, n : ℕ`. -/
theorem card_nonorientableHypermaps_two (p n : ℕ) :
    Fintype.card (nonorientableHypermaps 2 p n) = Fintype.card (ncKleinPerm p n) :=
  Fintype.card_congr (nonorientableHypermapsGenusTwoEquivKleinP p n)

end Proposition9

/-! ### Errata Separation Witnesses for Definition 13 and Proposition 9 -/

section ErrataWitnesses

/-- Separation witness `(1, -1, -4, 4)(2, 3, -3, -2)` on `±[4]` belonging to
`ncSymAnnularP_literal 1 4` yet having `(tau0 4 * π) (0, true) = (0, true)`. -/
@[expose] def erratum3SymWitness : Equiv.Perm (Fin 4 × Bool) :=
  List.formPerm [(0, true), (0, false), (3, false), (3, true)] *
    List.formPerm [(1, true), (2, true), (2, false), (1, false)]

/-- `erratum3SymWitness` belongs to `ncSymAnnularP_literal 1 4`. -/
theorem erratum3SymWitness_mem_ncSymAnnularP_literal :
    erratum3SymWitness ∈ ncSymAnnularP_literal 1 4 := by decide

/-- `tau0 4 * erratum3SymWitness` fixes `(0, true)`, so `erratum3SymWitness ∉ ncSymAnnularP 1 4`. -/
theorem erratum3SymWitness_notMem_ncSymAnnularP :
    erratum3SymWitness ∉ ncSymAnnularP 1 4 := by
  intro h
  exact h.2.2 (0, true) (by decide)

/-- `erratum3SymWitness⁻¹` does not belong to `nonorientableHypermaps 1 1 4`. -/
theorem erratum3SymWitness_inv_notMem_nonorientableHypermaps :
    erratum3SymWitness⁻¹ ∉ nonorientableHypermaps 1 1 4 := by
  intro h
  exact erratum3SymWitness_notMem_ncSymAnnularP
    (inv_inv erratum3SymWitness ▸ inv_mem_ncSymAnnularP_of_mem h)

/-- `|b̂_{1,1}(4)| < |ncSymAnnularP_literal 1 4|` due to self-negating `4+`-cycles. -/
theorem card_nonorientableHypermaps_one_four_lt_literal :
    Fintype.card (nonorientableHypermaps 1 1 4) < Fintype.card (ncSymAnnularP_literal 1 4) := by
  rw [card_nonorientableHypermaps_one]
  refine Set.card_lt_card ⟨ncSymAnnularP_subset_literal 1 4, fun hsub ↦ ?_⟩
  exact erratum3SymWitness_notMem_ncSymAnnularP (hsub erratum3SymWitness_mem_ncSymAnnularP_literal)

/-- Projective-plane hypermap witness `(1, -2)(-1, 2)` on `±[2]` separating `τ₁ ↦ τ₁⁻¹` from the
printed Proposition 9 formula `τ₁ ↦ τ₁ * tau0 2`. -/
@[expose] def erratum3Prop9B1Witness : Equiv.Perm (Fin 2 × Bool) :=
  Equiv.swap (0, true) (1, false) * Equiv.swap (0, false) (1, true)

/-- `erratum3Prop9B1Witness` belongs to `nonorientableHypermaps 1 1 2`. -/
theorem erratum3Prop9B1Witness_mem_nonorientableHypermaps :
    erratum3Prop9B1Witness ∈ nonorientableHypermaps 1 1 2 := by decide

/-- `erratum3Prop9B1Witness * tau0 2` does not belong to `ncSymAnnularP_literal 1 2` (it is a
single 4-cycle `(1, 2, -1, -2)` of `orbitCount = 1 ≠ 2`). -/
theorem erratum3Prop9B1Witness_mul_tau0_notMem_ncSymAnnularP_literal :
    erratum3Prop9B1Witness * tau0 2 ∉ ncSymAnnularP_literal 1 2 := by decide

/-- Witness `(1, -2, 3)(-1, -3, 2)` in `nonorientableHypermaps 2 1 3` whose inverse belongs to
`ncKleinPermNoFixpointUpperLiteral 1 3` (`u = 0, v = 1`, so `v + 1 < 3`) yet violates the literal
condition `π (u, true) = (v, false)`. -/
@[expose] def erratum3KleinPiUWitness : Equiv.Perm (Fin 3 × Bool) :=
  List.formPerm [(0, true), (1, false), (2, true)] *
    List.formPerm [(0, false), (2, false), (1, true)]

/-- `erratum3KleinPiUWitness` belongs to `nonorientableHypermaps 2 1 3`. -/
theorem erratum3KleinPiUWitness_mem_nonorientableHypermaps :
    erratum3KleinPiUWitness ∈ nonorientableHypermaps 2 1 3 := by decide

/-- `erratum3KleinPiUWitness⁻¹` lies in `ncKleinPermNoFixpointUpperLiteral 1 3` (`u = 0, v = 1`).
-/
theorem erratum3KleinPiUWitness_inv_mem_upperLiteral :
    erratum3KleinPiUWitness⁻¹ ∈ ncKleinPermNoFixpointUpperLiteral 1 3 := by decide

/-- `erratum3KleinPiUWitness⁻¹` does not belong to `ncKleinPermLiteral 1 3` because
`erratum3KleinPiUWitness⁻¹ (0, true) = (2, true) ≠ (1, false)`. -/
theorem erratum3KleinPiUWitness_inv_notMem_literal :
    erratum3KleinPiUWitness⁻¹ ∉ ncKleinPermLiteral 1 3 := by decide

/-- Separation witness `(1, -1, 2, -2)(3, 4, -4, -3)` on `±[4]` belonging to
`ncKleinPermWithoutNoFixpoint 1 4` (`u = 0, v = 1`) yet having a fixed point under
`tau0 4 * π`. -/
@[expose] def erratum3KleinNoFixWitness : Equiv.Perm (Fin 4 × Bool) :=
  List.formPerm [(0, true), (0, false), (1, true), (1, false)] *
    List.formPerm [(2, true), (3, true), (3, false), (2, false)]

/-- `erratum3KleinNoFixWitness` belongs to `ncKleinPermWithoutNoFixpoint 1 4`. -/
theorem erratum3KleinNoFixWitness_mem_withoutNoFixpoint :
    erratum3KleinNoFixWitness ∈ ncKleinPermWithoutNoFixpoint 1 4 := by decide

/-- `erratum3KleinNoFixWitness` does not belong to `ncKleinPerm 1 4` because
`(tau0 4 * erratum3KleinNoFixWitness) (0, true) = (0, true)`. -/
theorem erratum3KleinNoFixWitness_notMem_ncKleinPerm :
    erratum3KleinNoFixWitness ∉ ncKleinPerm 1 4 := by
  intro h
  obtain ⟨u, v, _, hslice⟩ := mem_ncKleinPerm_iff.1 h
  exact hslice.2.1 (0, true) (by decide)

/-- `|b̂_{2,1}(4)| < |ncKleinPermWithoutNoFixpoint 1 4|` due to omitted `(tau0 n * π) x ≠ x`. -/
theorem card_nonorientableHypermaps_two_four_lt_withoutNoFixpoint :
    Fintype.card (nonorientableHypermaps 2 1 4) <
      Fintype.card (ncKleinPermWithoutNoFixpoint 1 4) := by
  rw [card_nonorientableHypermaps_two]
  refine Set.card_lt_card ⟨fun π hπ ↦ ?_, fun hsub ↦ ?_⟩
  · obtain ⟨u, v, huv, hslice⟩ := mem_ncKleinPerm_iff.1 hπ
    exact mem_ncKleinPermWithoutNoFixpoint_iff.2
      ⟨u, v, huv, hslice.1, hslice.2.2.1, hslice.2.2.2.1, hslice.2.2.2.2⟩
  · exact erratum3KleinNoFixWitness_notMem_ncKleinPerm
      (hsub erratum3KleinNoFixWitness_mem_withoutNoFixpoint)

end ErrataWitnesses

/-! ### Remark: Cycle-Order Recovery vs. Annular Through-Blocks -/

section Remark

/-- **Remark (Disk case)**: for `n ≠ 0` and any `π ∈ ncDisk n` (`NC(n)`), `π` equals the canonical
increasing cycle permutation `(permToFinpartition π).formPerm`. -/
theorem eq_formPerm_permToFinpartition_of_mem_ncDisk {n : ℕ} (hn : n ≠ 0)
    {π : Equiv.Perm (Fin n)} (hπ : π ∈ ncDisk n) :
    (permToFinpartition π).formPerm = π := by
  have heul := (isNoncrossingWrt_iff π (finRotate n)).1 (mem_ncDisk_iff.1 hπ) |>.2
  have hrot : TauCeti.orbitCount (finRotate n) = 1 := by simp [TauCeti.orbitCount_finRotate, hn]
  rw [Fintype.card_fin, hrot] at heul
  obtain ⟨P, hP⟩ := (TauCeti.NoncrossingPartition.orbitCount_add_orbitCount_inv_mul_finRotate_eq_iff
    hn (σ := π)).1 (by omega)
  have hpart : permToFinpartition π = P := by
    rw [← hP, permToFinpartition_formPerm]
  rw [hpart, hP]

/-- **Remark (Disk injectivity)**: `permToFinpartition` is injective on `ncDisk n`. -/
theorem injOn_permToFinpartition_ncDisk (n : ℕ) :
    Set.InjOn permToFinpartition (ncDisk n) := by
  intro π₁ hπ₁ π₂ hπ₂ hpart
  by_cases hn : n = 0
  · subst hn; exact Subsingleton.elim π₁ π₂
  · rw [← eq_formPerm_permToFinpartition_of_mem_ncDisk hn hπ₁,
      ← eq_formPerm_permToFinpartition_of_mem_ncDisk hn hπ₂, hpart]

/-- **Remark (General single-cycle reference `γ`)**: for any finite type `α` and single-cycle
permutation `γ : Equiv.Perm α` (`orbitCount γ = 1`), `permToFinpartition` is injective on
`ncSet γ`. -/
theorem injOn_permToFinpartition_ncSet_of_orbitCount_eq_one {α : Type*} [Fintype α]
    [DecidableEq α] {γ : Equiv.Perm α} (hγ : TauCeti.orbitCount γ = 1) :
    Set.InjOn permToFinpartition (ncSet γ) := by
  intro π₁ hπ₁ π₂ hπ₂ hpart
  obtain ⟨e, he⟩ := TauCeti.exists_equiv_permCongr_eq_finRotate hγ
  have h1 : e.permCongr π₁ ∈ ncDisk (Fintype.card α) := by
    rw [mem_ncDisk_iff, ← he, isNoncrossingWrt_permCongr_iff]
    exact mem_ncSet_iff.1 hπ₁
  have h2 : e.permCongr π₂ ∈ ncDisk (Fintype.card α) := by
    rw [mem_ncDisk_iff, ← he, isNoncrossingWrt_permCongr_iff]
    exact mem_ncSet_iff.1 hπ₂
  have hpart_congr : permToFinpartition (e.permCongr π₁) = permToFinpartition (e.permCongr π₂) := by
    refine Finpartition.ext_of_part fun y _ ↦ Finset.ext fun z ↦ ?_
    rw [mem_part_permToFinpartition_iff, mem_part_permToFinpartition_iff]
    have hsc : ∀ σ : Equiv.Perm α,
        (e.permCongr σ).SameCycle y z ↔ σ.SameCycle (e.symm y) (e.symm z) := fun σ ↦ by
      constructor <;> rintro ⟨k, hk⟩ <;> refine ⟨k, ?_⟩
      · have hpow : (e.permCongr σ) ^ k = e.permCongr (σ ^ k) :=
          (map_zpow e.permCongrHom σ k).symm
        rw [hpow, Equiv.permCongr_apply] at hk
        have hk' := congrArg e.symm hk
        rwa [Equiv.symm_apply_apply] at hk'
      · have hpow : (e.permCongr σ) ^ k = e.permCongr (σ ^ k) :=
          (map_zpow e.permCongrHom σ k).symm
        rw [hpow, Equiv.permCongr_apply, hk, Equiv.apply_symm_apply]
    rw [hsc π₁, hsc π₂, ← mem_part_permToFinpartition_iff π₁,
      ← mem_part_permToFinpartition_iff π₂, hpart]
  exact e.permCongr.injective (injOn_permToFinpartition_ncDisk _ h1 h2 hpart_congr)

/-- Every `π ∈ ncSymAnnularP p n` has a through-cycle intersecting both `Fin n × {true}` and
`Fin n × {false}`, and that cycle is disjoint from its `tau0 n`-mirror. -/
theorem exists_two_disjoint_through_cycles_of_mem_ncSymAnnularP {p n : ℕ}
    {π : Equiv.Perm (Fin n × Bool)} (hπ : π ∈ ncSymAnnularP p n) :
    ∃ x : Fin n × Bool, x.2 = true ∧ (∃ y : Fin n × Bool, π.SameCycle x y ∧ y.2 = false) ∧
      ¬ π.SameCycle x (tau0 n x) := by
  have hτ := inv_mem_nonorientableHypermaps_one_of_mem hπ
  obtain ⟨a, ha⟩ := ((mem_nonorientableHypermaps_iff).1 hτ).2.2.2.2
  refine ⟨(a, true), rfl, ⟨π⁻¹ (a, true), ?_, ha⟩,
    no_self_mirror_sameCycle_of_mem_ncSymAnnularP hπ (a, true)⟩
  exact ⟨-1, by simp⟩

/-- First Remark counterexample `(1, 3, 4, 2)` (`0`-based `(0, 2, 3, 1)`) in
`ncTorusPermSlice 1 4 0 1`. -/
@[expose] def remarkTorusWitness1 : Equiv.Perm (Fin 4) := List.formPerm [0, 2, 3, 1]

/-- Second Remark counterexample `(1, 4, 3, 2)` (`0`-based `(0, 3, 2, 1)`) in
`ncTorusPermSlice 1 4 0 1`. -/
@[expose] def remarkTorusWitness2 : Equiv.Perm (Fin 4) := List.formPerm [0, 3, 2, 1]

/-- `remarkTorusWitness1` belongs to `ncTorusPermSlice 1 4 0 1`. -/
theorem remarkTorusWitness1_mem_ncTorusPermSlice :
    remarkTorusWitness1 ∈ ncTorusPermSlice 1 4 0 1 := by decide

/-- `remarkTorusWitness2` belongs to `ncTorusPermSlice 1 4 0 1`. -/
theorem remarkTorusWitness2_mem_ncTorusPermSlice :
    remarkTorusWitness2 ∈ ncTorusPermSlice 1 4 0 1 := by decide

/-- `remarkTorusWitness1` and `remarkTorusWitness2` are distinct permutations. -/
theorem remarkTorusWitness_ne : remarkTorusWitness1 ≠ remarkTorusWitness2 := by decide

/-- `remarkTorusWitness1` and `remarkTorusWitness2` induce the same single-block partition `⊤`. -/
theorem permToFinpartition_remarkTorusWitness_eq :
    permToFinpartition remarkTorusWitness1 = permToFinpartition remarkTorusWitness2 := by
  refine Finpartition.ext_of_part fun x _ ↦ Finset.ext fun y ↦ ?_
  rw [mem_part_permToFinpartition_iff, mem_part_permToFinpartition_iff]
  revert x y; decide

/-- `permToFinpartition` is not injective even on the single slice `ncTorusPermSlice 1 4 0 1`. -/
theorem not_injOn_permToFinpartition_ncTorusPermSlice :
    ¬ Set.InjOn permToFinpartition (ncTorusPermSlice 1 4 0 1) := fun hinj ↦
  remarkTorusWitness_ne (hinj remarkTorusWitness1_mem_ncTorusPermSlice
    remarkTorusWitness2_mem_ncTorusPermSlice permToFinpartition_remarkTorusWitness_eq)

/-- `permToFinpartition` is not injective on `ncTorusPerm 1 4` (`= orientableHypermaps 1 1 4`). -/
theorem not_injOn_permToFinpartition_ncTorusPerm :
    ¬ Set.InjOn permToFinpartition (ncTorusPerm 1 4) := fun hinj ↦
  not_injOn_permToFinpartition_ncTorusPermSlice (hinj.mono fun _ h ↦
    mem_ncTorusPerm_iff.2 ⟨0, 1, by decide, by decide, h⟩)

/-- First Klein bottle Remark counterexample `(1, 2, -3, -4)(-1, 4, 3, -2)` in `ncKleinPerm 1 4`. -/
@[expose] def remarkKleinWitness1 : Equiv.Perm (Fin 4 × Bool) :=
  List.formPerm [(0, true), (1, true), (2, false), (3, false)] *
    List.formPerm [(0, false), (3, true), (2, true), (1, false)]

/-- Second Klein bottle Remark counterexample `(1, -3, -4, 2)(-1, -2, 4, 3)` in
`ncKleinPerm 1 4`. -/
@[expose] def remarkKleinWitness2 : Equiv.Perm (Fin 4 × Bool) :=
  List.formPerm [(0, true), (2, false), (3, false), (1, true)] *
    List.formPerm [(0, false), (1, false), (3, true), (2, true)]

/-- `remarkKleinWitness1` belongs to `ncKleinPerm 1 4` (slice `u = 0, v = 3`). -/
theorem remarkKleinWitness1_mem_ncKleinPerm :
    remarkKleinWitness1 ∈ ncKleinPerm 1 4 := by decide

/-- `remarkKleinWitness2` belongs to `ncKleinPerm 1 4` (slice `u = 1, v = 3`). -/
theorem remarkKleinWitness2_mem_ncKleinPerm :
    remarkKleinWitness2 ∈ ncKleinPerm 1 4 := by decide

/-- `remarkKleinWitness1` and `remarkKleinWitness2` are distinct permutations. -/
theorem remarkKleinWitness_ne : remarkKleinWitness1 ≠ remarkKleinWitness2 := by decide

/-- `remarkKleinWitness1` and `remarkKleinWitness2` induce the same cycle partition. -/
theorem permToFinpartition_remarkKleinWitness_eq :
    permToFinpartition remarkKleinWitness1 = permToFinpartition remarkKleinWitness2 := by
  refine Finpartition.ext_of_part fun x _ ↦ Finset.ext fun y ↦ ?_
  rw [mem_part_permToFinpartition_iff, mem_part_permToFinpartition_iff]
  revert x y; decide

/-- `permToFinpartition` is not injective on `ncKleinPerm 1 4`. -/
theorem not_injOn_permToFinpartition_ncKleinPerm :
    ¬ Set.InjOn permToFinpartition (ncKleinPerm 1 4) := fun hinj ↦
  remarkKleinWitness_ne (hinj remarkKleinWitness1_mem_ncKleinPerm
    remarkKleinWitness2_mem_ncKleinPerm permToFinpartition_remarkKleinWitness_eq)

end Remark

/-! ### Figures 12, 13, and 14 Concrete Witnesses (`n = 3`) -/

section Figures

/-- **Figure 12 (ribbon graph)**: bipartite projective-plane ribbon graph
`(1, 5)(-1, -5)(2, 6)(-2, -6)(3, -4)(-3, 4)` on `±[6]` (`= fig7Tau1`). -/
@[expose] def fig12RibbonGraph : Equiv.Perm (Fin 6 × Bool) := fig7Tau1

/-- `fig12RibbonGraph` belongs to `bipartiteNonorientableRibbonGraphs 1 2 3` (`b̃_{1,2}(3)`). -/
theorem fig12RibbonGraph_mem_bipartiteNonorientable :
    fig12RibbonGraph ∈ bipartiteNonorientableRibbonGraphs 1 2 3 := by
  let τ₁ : Equiv.Perm (Fin (2 * 3) × Bool) := fig12RibbonGraph
  exact (by decide : τ₁ ∈ bipartiteNonorientableRibbonGraphs 1 2 3)

/-- **Figure 12(a) (hypermap)**: projective-plane hypermap `(1, -3)(-1, 3)(2)(-2)` on `±[3]`. -/
@[expose] def fig12Hypermap : Equiv.Perm (Fin 3 × Bool) :=
  Equiv.swap (0, true) (2, false) * Equiv.swap (0, false) (2, true)

/-- `bipartiteNonorientableEquivHypermap 1 2 3` sends `fig12RibbonGraph` to `fig12Hypermap`. -/
theorem bipartiteNonorientableEquivHypermap_fig12 :
    (bipartiteNonorientableEquivHypermap 1 2 3
      ⟨fig12RibbonGraph, fig12RibbonGraph_mem_bipartiteNonorientable⟩).1 = fig12Hypermap := by
  ext1 q
  apply (wToSigned 3).injective
  apply Subtype.ext
  rw [bipartiteNonorientableEquivHypermap_apply]
  revert q; decide

/-- `fig12Hypermap` belongs to `nonorientableHypermaps 1 2 3` (`b̂_{1,2}(3)`). -/
theorem fig12Hypermap_mem_nonorientableHypermaps :
    fig12Hypermap ∈ nonorientableHypermaps 1 2 3 := by decide

/-- **Figure 12(b) (annular permutation)**: `fig12Hypermap⁻¹` belongs to `ncSymAnnularP 2 3`. -/
theorem fig12Hypermap_inv_mem_ncSymAnnularP :
    fig12Hypermap⁻¹ ∈ ncSymAnnularP 2 3 := by decide

/-- `fig12Hypermap * tau0 3` fails `IsDeltaSymmetric` (containing the 2-cycle `(2, -2)`), separating
`τ₁⁻¹` from `τ₁ * tau0 3`. -/
theorem fig12Hypermap_mul_tau0_notMem_ncSymAnnularP_literal :
    fig12Hypermap * tau0 3 ∉ ncSymAnnularP_literal 2 3 := by decide

/-- **Figure 13(a) (ribbon graph)**: bipartite toroidal ribbon graph `(1, 4)(2, 5)(3, 6)` on
`[6]`. -/
@[expose] def fig13RibbonGraph : Equiv.Perm (Fin 6) :=
  Equiv.swap 0 3 * Equiv.swap 1 4 * Equiv.swap 2 5

/-- `fig13RibbonGraph` belongs to `bipartiteOrientableRibbonGraphs 1 1 3` (`ã_{1,1}(3)`). -/
theorem fig13RibbonGraph_mem_bipartiteOrientable :
    fig13RibbonGraph ∈ bipartiteOrientableRibbonGraphs 1 1 3 := by
  let π : Equiv.Perm (Fin (2 * 3)) := fig13RibbonGraph
  exact (by decide : π ∈ bipartiteOrientableRibbonGraphs 1 1 3)

/-- **Figure 13(b)/(d) (hypermap & annular permutation)**: `(1, 3, 2)` (`0`-based `(0, 2, 1)`)
on `[3]`. -/
@[expose] def fig13Hypermap : Equiv.Perm (Fin 3) := List.formPerm [0, 2, 1]

/-- `bipartiteOrientableEquivHypermap 1 1 3` sends `fig13RibbonGraph` to `fig13Hypermap`. -/
theorem bipartiteOrientableEquivHypermap_fig13 :
    (bipartiteOrientableEquivHypermap 1 1 3
      ⟨fig13RibbonGraph, fig13RibbonGraph_mem_bipartiteOrientable⟩).1 = fig13Hypermap := by
  ext1 k
  apply Fin.ext
  rw [bipartiteOrientableEquivHypermap_apply]
  revert k; decide

/-- `fig13Hypermap` belongs to `orientableHypermaps 1 1 3` (`â_{1,1}(3)`). -/
theorem fig13Hypermap_mem_orientableHypermaps :
    fig13Hypermap ∈ orientableHypermaps 1 1 3 := by decide

/-- `fig13Hypermap` belongs to `ncTorusPermSlice 1 3 0 1` (`NC_{1,2}^{T,1}(3)`). -/
theorem fig13Hypermap_mem_ncTorusPermSlice :
    fig13Hypermap ∈ ncTorusPermSlice 1 3 0 1 := by decide

/-- `fig13Hypermap` belongs to `ncTorusPerm 1 3` (`NC^{T,1}(3)`). -/
theorem fig13Hypermap_mem_ncTorusPerm :
    fig13Hypermap ∈ ncTorusPerm 1 3 :=
  mem_ncTorusPerm_iff.2 ⟨0, 1, by decide, by decide, fig13Hypermap_mem_ncTorusPermSlice⟩

/-- **Figure 14(a) (ribbon graph)**: bipartite Klein bottle ribbon graph
`(1, -4)(-1, 4)(2, 6)(-2, -6)(3, 5)(-3, -5)` on `±[6]`. -/
@[expose] def fig14RibbonGraph : Equiv.Perm (Fin 6 × Bool) :=
  Equiv.swap (0, true) (3, false) * Equiv.swap (0, false) (3, true) *
    Equiv.swap (1, true) (5, true) * Equiv.swap (1, false) (5, false) *
    Equiv.swap (2, true) (4, true) * Equiv.swap (2, false) (4, false)

/-- `fig14RibbonGraph` belongs to `bipartiteNonorientableRibbonGraphs 2 1 3` (`b̃_{2,1}(3)`). -/
theorem fig14RibbonGraph_mem_bipartiteNonorientable :
    fig14RibbonGraph ∈ bipartiteNonorientableRibbonGraphs 2 1 3 := by
  let τ₁ : Equiv.Perm (Fin (2 * 3) × Bool) := fig14RibbonGraph
  exact (by decide : τ₁ ∈ bipartiteNonorientableRibbonGraphs 2 1 3)

/-- **Figure 14(d) (hypermap)**: Klein bottle hypermap `(1, 2, -3)(-1, 3, -2)` on `±[3]`. -/
@[expose] def fig14Hypermap : Equiv.Perm (Fin 3 × Bool) :=
  List.formPerm [(0, true), (1, true), (2, false)] *
    List.formPerm [(0, false), (2, true), (1, false)]

/-- `bipartiteNonorientableEquivHypermap 2 1 3` sends `fig14RibbonGraph` to `fig14Hypermap`. -/
theorem bipartiteNonorientableEquivHypermap_fig14 :
    (bipartiteNonorientableEquivHypermap 2 1 3
      ⟨fig14RibbonGraph, fig14RibbonGraph_mem_bipartiteNonorientable⟩).1 = fig14Hypermap := by
  ext1 q
  apply (wToSigned 3).injective
  apply Subtype.ext
  rw [bipartiteNonorientableEquivHypermap_apply]
  revert q; decide

/-- `fig14Hypermap` belongs to `nonorientableHypermaps 2 1 3` (`b̂_{2,1}(3)`). -/
theorem fig14Hypermap_mem_nonorientableHypermaps :
    fig14Hypermap ∈ nonorientableHypermaps 2 1 3 := by decide

/-- **Figure 14(f) (annular permutation)**: `fig14Hypermap⁻¹ = (1, -3, 2)(-1, -2, 3)` belongs to
`ncKleinPermSlice 1 3 1 2` (`v = 3 = n` in 1-based indexing). -/
theorem fig14Hypermap_inv_mem_ncKleinPermSlice :
    fig14Hypermap⁻¹ ∈ ncKleinPermSlice 1 3 1 2 := by decide

/-- `fig14Hypermap⁻¹` belongs to `ncKleinPerm 1 3`. -/
theorem fig14Hypermap_inv_mem_ncKleinPerm :
    fig14Hypermap⁻¹ ∈ ncKleinPerm 1 3 :=
  mem_ncKleinPerm_iff.2 ⟨1, 2, by decide, fig14Hypermap_inv_mem_ncKleinPermSlice⟩

/-- `fig14Hypermap⁻¹` does not belong to `ncKleinPermNoFixpointUpperLiteral 1 3` (`v = 3 = n`).
-/
theorem fig14Hypermap_inv_notMem_upperLiteral :
    fig14Hypermap⁻¹ ∉ ncKleinPermNoFixpointUpperLiteral 1 3 := by decide

/-- `fig14Hypermap⁻¹` does not belong to `ncKleinPermLiteral 1 3`. -/
theorem fig14Hypermap_inv_notMem_literal :
    fig14Hypermap⁻¹ ∉ ncKleinPermLiteral 1 3 := by decide

/-- `|ncKleinPermNoFixpointUpperLiteral 1 3| < |b̂_{2,1}(3)|`, witnessing that `1 ≤ u < v < n` omits
the `v = n` slice in Figure 14. -/
theorem card_ncKleinPermNoFixpointUpperLiteral_one_three_lt :
    Fintype.card (ncKleinPermNoFixpointUpperLiteral 1 3) <
      Fintype.card (nonorientableHypermaps 2 1 3) := by
  rw [card_nonorientableHypermaps_two]
  refine Set.card_lt_card ⟨fun π hπ ↦ ?_, fun hsub ↦ ?_⟩
  · obtain ⟨u, v, huv, _, hsl⟩ := mem_ncKleinPermNoFixpointUpperLiteral_iff.1 hπ
    exact mem_ncKleinPerm_iff.2 ⟨u, v, huv, hsl⟩
  · exact fig14Hypermap_inv_notMem_upperLiteral (hsub fig14Hypermap_inv_mem_ncKleinPerm)

/-- `fig14Hypermap * tau0 3` has `3` cycles instead of `2 * 1`, so it does not belong to
`ncKleinPerm 1 3`. -/
theorem fig14Hypermap_mul_tau0_notMem_ncKleinPerm :
    fig14Hypermap * tau0 3 ∉ ncKleinPerm 1 3 := by decide

end Figures

end Papers.arxiv_2510_22308
