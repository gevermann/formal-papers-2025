module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Håkon Kolderup, "A symmetry approach to
   number tricks", arXiv:2509.04487 (v4), https://arxiv.org/abs/2509.04487v4, DOI:
   https://doi.org/10.4171/EM/573. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_04487.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetry Approach to Number Tricks: Subgroup and Character Null Relations

This module formalizes items (e) and (f) of `\label{ex:null-rels}` from Section 2 of Håkon
Kolderup's *"A symmetry approach to number tricks"* (`arXiv:2509.04487v4`,
`number_tricks.tex:695-703`) under standard Lean axioms:

- **Subgroup norm null relations (`\label{ex:null-rels}`(e))**: `subgroupNorm`,
  `coeff_subgroupNorm_of_mem`, `coeff_subgroupNorm_of_notMem`, `single_mul_subgroupNorm`,
  `subgroupNorm_mul_single`, `subgroupNorm_mul_sub_one`, `subgroupNorm_ne_zero`,
  `ex_null_rels_subgroup_isFormalNumberTrick`, `ex_null_rels_subgroup_of_nontrivial`, and
  non-vacuity witness `ex_null_rels_subgroup_witness`.
- **Subgroup character norm null relations (`\label{ex:null-rels}`(f))**: `subgroupCharNorm`,
  `coeff_subgroupCharNorm_of_mem`, `coeff_subgroupCharNorm_of_notMem`,
  `subgroupCharNorm_mul_single`, `subgroupCharNorm_mul_sub_eq_zero`, `subgroupCharNorm_ne_zero`,
  `ex_null_rels_char_isFormalNumberTrick`, and `ex_null_rels_char_of_nontrivial`.
- **Klein four-subgroup example on 4-digit numbers (`\label{ex:null-rels}`(f))**: `kleinX`,
  `kleinY`, `kleinZ`, `kleinFourSubgroup`, `kleinFourChar`, `kleinFourCharNorm_eq`,
  `kleinFour_mul_eq_zero`, `kleinFour_carryCell_eq`, `ex_null_rels_klein4_cell`,
  `ex_null_rels_klein4_isSpectatorFriendly`, and `ex_null_rels_klein4_witness` (outputting
  `1782` on `{a < d, b < c}`).

## Main declarations

- `Papers.arxiv_2509_04487.subgroupNorm`,
  `Papers.arxiv_2509_04487.coeff_subgroupNorm_of_mem`,
  `Papers.arxiv_2509_04487.coeff_subgroupNorm_of_notMem`,
  `Papers.arxiv_2509_04487.single_mul_subgroupNorm`,
  `Papers.arxiv_2509_04487.subgroupNorm_mul_single`,
  `Papers.arxiv_2509_04487.subgroupNorm_mul_sub_one`,
  `Papers.arxiv_2509_04487.subgroupNorm_ne_zero`,
  `Papers.arxiv_2509_04487.ex_null_rels_subgroup_isFormalNumberTrick`,
  `Papers.arxiv_2509_04487.ex_null_rels_subgroup_of_nontrivial`,
  `Papers.arxiv_2509_04487.ex_null_rels_subgroup_witness`
- `Papers.arxiv_2509_04487.subgroupCharNorm`,
  `Papers.arxiv_2509_04487.coeff_subgroupCharNorm_of_mem`,
  `Papers.arxiv_2509_04487.coeff_subgroupCharNorm_of_notMem`,
  `Papers.arxiv_2509_04487.subgroupCharNorm_mul_single`,
  `Papers.arxiv_2509_04487.subgroupCharNorm_mul_sub_eq_zero`,
  `Papers.arxiv_2509_04487.subgroupCharNorm_ne_zero`,
  `Papers.arxiv_2509_04487.ex_null_rels_char_isFormalNumberTrick`,
  `Papers.arxiv_2509_04487.ex_null_rels_char_of_nontrivial`
- `Papers.arxiv_2509_04487.kleinX`, `Papers.arxiv_2509_04487.kleinX_def`,
  `Papers.arxiv_2509_04487.kleinY`, `Papers.arxiv_2509_04487.kleinY_def`,
  `Papers.arxiv_2509_04487.kleinZ`, `Papers.arxiv_2509_04487.kleinZ_def`,
  `Papers.arxiv_2509_04487.kleinFourSubgroup`,
  `Papers.arxiv_2509_04487.mem_kleinFourSubgroup_iff`,
  `Papers.arxiv_2509_04487.kleinX_mem_kleinFourSubgroup`,
  `Papers.arxiv_2509_04487.kleinY_mem_kleinFourSubgroup`,
  `Papers.arxiv_2509_04487.kleinZ_mem_kleinFourSubgroup`,
  `Papers.arxiv_2509_04487.kleinFourChar`,
  `Papers.arxiv_2509_04487.kleinFourChar_one`,
  `Papers.arxiv_2509_04487.kleinFourChar_kleinX`,
  `Papers.arxiv_2509_04487.kleinFourChar_kleinY`,
  `Papers.arxiv_2509_04487.kleinFourChar_kleinZ`,
  `Papers.arxiv_2509_04487.kleinFourCharNorm_eq`,
  `Papers.arxiv_2509_04487.kleinFour_mul_eq_zero`,
  `Papers.arxiv_2509_04487.kleinFour_carryCell_eq`,
  `Papers.arxiv_2509_04487.ex_null_rels_klein4_cell`,
  `Papers.arxiv_2509_04487.ex_null_rels_klein4_isSpectatorFriendly`,
  `Papers.arxiv_2509_04487.ex_null_rels_klein4_witness`

## Source correspondence

- `number_tricks.tex` (Section 2):
  - Item (e) (line 695): `subgroupNorm`, `coeff_subgroupNorm_of_mem`,
    `coeff_subgroupNorm_of_notMem`, `single_mul_subgroupNorm`, `subgroupNorm_mul_single`,
    `subgroupNorm_mul_sub_one`, `subgroupNorm_ne_zero`,
    `ex_null_rels_subgroup_isFormalNumberTrick`, `ex_null_rels_subgroup_of_nontrivial`,
    `ex_null_rels_subgroup_witness`.
  - Item (f) general character trick (lines 696–700): `subgroupCharNorm`,
    `coeff_subgroupCharNorm_of_mem`, `coeff_subgroupCharNorm_of_notMem`,
    `subgroupCharNorm_mul_single`, `subgroupCharNorm_mul_sub_eq_zero`,
    `subgroupCharNorm_ne_zero`, `ex_null_rels_char_isFormalNumberTrick`,
    `ex_null_rels_char_of_nontrivial`.
  - Item (f) Klein four-subgroup example (lines 702–703): `kleinX`, `kleinY`, `kleinZ`,
    `kleinFourSubgroup`, `kleinFourChar`, `kleinFourCharNorm_eq`, `kleinFour_mul_eq_zero`,
    `kleinFour_carryCell_eq`, `ex_null_rels_klein4_cell`,
    `ex_null_rels_klein4_isSpectatorFriendly`, `ex_null_rels_klein4_witness`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2509_04487

open PaperLib

/-! ### Private Helpers -/

private lemma coeff_finset_sum {ι : Type*} {n : ℕ} (s : Finset ι)
    (f : ι → MonoidAlgebra ℤ (Equiv.Perm (Fin n))) (σ : Equiv.Perm (Fin n)) :
    (∑ i ∈ s, f i).coeff σ = ∑ i ∈ s, (f i).coeff σ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, MonoidAlgebra.coeff_add,
      Finsupp.add_apply, ih]

private lemma single_sub_smul_one_ne_zero {n : ℕ} {h : Equiv.Perm (Fin n)} (hne : h ≠ 1)
    (c : ℤ) :
    MonoidAlgebra.single h (1 : ℤ) - c • (1 : MonoidAlgebra ℤ (Equiv.Perm (Fin n))) ≠ 0 := by
  intro heq
  have hcoeff := congrArg (fun x : MonoidAlgebra ℤ (Equiv.Perm (Fin n)) ↦ x.coeff h) heq
  rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, MonoidAlgebra.coeff_zero,
    Finsupp.zero_apply, MonoidAlgebra.coeff_single, Finsupp.single_eq_same,
    MonoidAlgebra.one_def, MonoidAlgebra.coeff_smul, Finsupp.smul_apply,
    MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne, smul_zero,
    sub_zero] at hcoeff
  omega

private lemma int_unit_inv (u : ℤˣ) : u⁻¹ = u := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide

/-! ### 1. Subgroup Norm Null Relations -/

/-- The subgroup norm element `∑ h : H, single h 1` in `MonoidAlgebra ℤ (Equiv.Perm (Fin n))`
associated with a subgroup `H` of `Equiv.Perm (Fin n)`. -/
@[expose] noncomputable def subgroupNorm (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))) :
    MonoidAlgebra ℤ (Equiv.Perm (Fin n)) := by
  classical
  exact ∑ h : H, MonoidAlgebra.single h.1 1

/-- Coefficient evaluation for `subgroupNorm` on elements of `H`. -/
@[simp]
theorem coeff_subgroupNorm_of_mem {n : ℕ} {H : Subgroup (Equiv.Perm (Fin n))}
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ H) :
    (subgroupNorm n H).coeff σ = 1 := by
  classical
  change (∑ h : H, MonoidAlgebra.single h.1 (1 : ℤ)).coeff σ = 1
  rw [coeff_finset_sum, Finset.sum_eq_single (⟨σ, hσ⟩ : H)]
  · simp [MonoidAlgebra.coeff_single]
  · intro τ _ hτ
    have hne : τ.1 ≠ σ := fun h ↦ hτ (Subtype.ext h)
    rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne.symm]
  · simp

/-- Coefficient evaluation for `subgroupNorm` outside `H`. -/
@[simp]
theorem coeff_subgroupNorm_of_notMem {n : ℕ} {H : Subgroup (Equiv.Perm (Fin n))}
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∉ H) :
    (subgroupNorm n H).coeff σ = 0 := by
  classical
  change (∑ h : H, MonoidAlgebra.single h.1 (1 : ℤ)).coeff σ = 0
  rw [coeff_finset_sum]
  refine Finset.sum_eq_zero fun τ _ ↦ ?_
  have hne : τ.1 ≠ σ := fun h ↦ hσ (h ▸ τ.2)
  rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne.symm]

/-- Left multiplication of `subgroupNorm n H` by `MonoidAlgebra.single h 1` for `h ∈ H`. -/
theorem single_mul_subgroupNorm {n : ℕ} {H : Subgroup (Equiv.Perm (Fin n))}
    {h : Equiv.Perm (Fin n)} (hh : h ∈ H) :
    MonoidAlgebra.single h 1 * subgroupNorm n H = subgroupNorm n H := by
  classical
  change MonoidAlgebra.single h (1 : ℤ) * (∑ x : H, MonoidAlgebra.single x.1 1) =
    ∑ x : H, MonoidAlgebra.single x.1 1
  rw [Finset.mul_sum]
  have hterm :
      (∑ x : H, MonoidAlgebra.single h (1 : ℤ) * MonoidAlgebra.single x.1 1) =
        ∑ x : H, MonoidAlgebra.single ((⟨h, hh⟩ * x : H).1) (1 : ℤ) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [MonoidAlgebra.single_mul_single, one_mul]
    rfl
  rw [hterm]
  exact Equiv.sum_comp (Equiv.mulLeft (⟨h, hh⟩ : H))
    (fun x : H ↦ MonoidAlgebra.single x.1 (1 : ℤ))

/-- Right multiplication of `subgroupNorm n H` by `MonoidAlgebra.single h 1` for `h ∈ H`. -/
theorem subgroupNorm_mul_single {n : ℕ} {H : Subgroup (Equiv.Perm (Fin n))}
    {h : Equiv.Perm (Fin n)} (hh : h ∈ H) :
    subgroupNorm n H * MonoidAlgebra.single h 1 = subgroupNorm n H := by
  classical
  change (∑ x : H, MonoidAlgebra.single x.1 (1 : ℤ)) * MonoidAlgebra.single h 1 =
    ∑ x : H, MonoidAlgebra.single x.1 1
  rw [Finset.sum_mul]
  have hterm :
      (∑ x : H, MonoidAlgebra.single x.1 (1 : ℤ) * MonoidAlgebra.single h 1) =
        ∑ x : H, MonoidAlgebra.single ((x * ⟨h, hh⟩ : H).1) (1 : ℤ) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [MonoidAlgebra.single_mul_single, one_mul]
    rfl
  rw [hterm]
  exact Equiv.sum_comp (Equiv.mulRight (⟨h, hh⟩ : H))
    (fun x : H ↦ MonoidAlgebra.single x.1 (1 : ℤ))

/-- Zero-divisor relation `subgroupNorm n H * (MonoidAlgebra.single h 1 - 1) = 0` for
`h ∈ H`. -/
theorem subgroupNorm_mul_sub_one {n : ℕ} {H : Subgroup (Equiv.Perm (Fin n))}
    {h : Equiv.Perm (Fin n)} (hh : h ∈ H) :
    subgroupNorm n H * (MonoidAlgebra.single h 1 - 1) = 0 := by
  rw [mul_sub, mul_one, subgroupNorm_mul_single hh, sub_self]

/-- Nonvanishing of `subgroupNorm n H` in `MonoidAlgebra ℤ (Equiv.Perm (Fin n))`. -/
theorem subgroupNorm_ne_zero (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))) :
    subgroupNorm n H ≠ 0 := by
  intro heq
  have hcoeff := congrArg (fun x : MonoidAlgebra ℤ (Equiv.Perm (Fin n)) ↦ x.coeff 1) heq
  rw [coeff_subgroupNorm_of_mem H.one_mem, MonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
  omega

/-- Subgroup norm formal number trick: for any subgroup `H` of `Equiv.Perm (Fin n)`, any
nontrivial element `h ∈ H` with `h ≠ 1`, and any carry vector `c`, `MonoidAlgebra.single h 1 - 1`
is nonzero and `(subgroupNorm n H, MonoidAlgebra.single h 1 - 1, carryCell n _ c)` is a formal
number trick. -/
theorem ex_null_rels_subgroup_isFormalNumberTrick {n : ℕ}
    {H : Subgroup (Equiv.Perm (Fin n))} {h : Equiv.Perm (Fin n)}
    (hh : h ∈ H) (hne : h ≠ 1) (c : Fin n → ℤ) :
    MonoidAlgebra.single h (1 : ℤ) - 1 ≠ 0 ∧
      IsFormalNumberTrick (subgroupNorm n H) (MonoidAlgebra.single h 1 - 1)
        (carryCell n (MonoidAlgebra.single h 1 - 1) c) := by
  refine ⟨?_, main_isFormalNumberTrick (subgroupNorm_mul_sub_one hh) c⟩
  simpa only [one_smul] using single_sub_smul_one_ne_zero hne 1

/-- Existence version of `ex_null_rels_subgroup_isFormalNumberTrick` for any nontrivial subgroup
`H` of `Equiv.Perm (Fin n)`. -/
theorem ex_null_rels_subgroup_of_nontrivial {n : ℕ}
    {H : Subgroup (Equiv.Perm (Fin n))} [Nontrivial H] :
    ∃ h ∈ H, h ≠ 1 ∧
      MonoidAlgebra.single h (1 : ℤ) - 1 ≠ 0 ∧
      ∀ c : Fin n → ℤ,
        IsFormalNumberTrick (subgroupNorm n H) (MonoidAlgebra.single h 1 - 1)
          (carryCell n (MonoidAlgebra.single h 1 - 1) c) := by
  obtain ⟨⟨h, hh⟩, hne⟩ := exists_ne (1 : H)
  have hne' : h ≠ 1 := fun h1 ↦ hne (Subtype.ext h1)
  refine ⟨h, hh, hne', (ex_null_rels_subgroup_isFormalNumberTrick hh hne' 0).1, fun c ↦ ?_⟩
  exact (ex_null_rels_subgroup_isFormalNumberTrick hh hne' c).2

/-- Concrete non-vacuity witness for the subgroup norm formal number trick with `n = 3`,
`H = ⊤`, `h = Equiv.swap 0 2`, `v = ![1, 4, 7]`, and `c = ![-1, 9, 10]`. -/
theorem ex_null_rels_subgroup_witness :
    ∃ (H : Subgroup (Equiv.Perm (Fin 3))) (_ : Nontrivial H) (h : Equiv.Perm (Fin 3))
      (c v : Fin 3 → ℤ),
      h ∈ H ∧ h ≠ 1 ∧ subgroupNorm 3 H ≠ 0 ∧
        MonoidAlgebra.single h (1 : ℤ) - 1 ≠ 0 ∧
        v ∈ carryCell 3 (MonoidAlgebra.single h 1 - 1) c ∧
        IsFormalNumberTrick (subgroupNorm 3 H) (MonoidAlgebra.single h 1 - 1)
          (carryCell 3 (MonoidAlgebra.single h 1 - 1) c) := by
  let H : Subgroup (Equiv.Perm (Fin 3)) := ⊤
  let h : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  have hh : h ∈ H := Subgroup.mem_top h
  have hne : h ≠ 1 := by decide
  have hnt : Nontrivial H := ⟨⟨⟨h, hh⟩, 1, fun h1 ↦ hne (congrArg Subtype.val h1)⟩⟩
  let v : Fin 3 → ℤ := ![1, 4, 7]
  let c : Fin 3 → ℤ := ![-1, 9, 10]
  let k : Fin 3 → ℤ := ![0, -1, -1]
  have hv : v ∈ digitVectors 3 := by
    rw [mem_digitVectors_iff]
    intro i
    fin_cases i <;> decide
  have hgv : permAct 3 (MonoidAlgebra.single h 1 - 1) v = ![6, 0, -6] := by
    rw [permAct_sub, permAct_single, permAct_one]
    have h0 : h.symm 0 = 2 := by decide
    have h1 : h.symm 1 = 1 := by decide
    have h2 : h.symm 2 = 0 := by decide
    ext i
    fin_cases i <;> simp [v, h0, h1, h2]
  have hkc : ∀ i : Fin 3, c i = Int.nextCarry k i - 10 * k i := by
    intro i
    fin_cases i <;> simp [c, k, Int.nextCarry_of_lt, Int.nextCarry_of_ge]
  have hkineq : ∀ i : Fin 3,
      10 * k i ≤ permAct 3 (MonoidAlgebra.single h 1 - 1) v i + Int.nextCarry k i ∧
        permAct 3 (MonoidAlgebra.single h 1 - 1) v i + Int.nextCarry k i ≤ 10 * k i + 9 := by
    intro i
    rw [hgv]
    fin_cases i <;> simp [k, Int.nextCarry_of_lt, Int.nextCarry_of_ge]
  have hseq : carrySeq 3 (permAct 3 (MonoidAlgebra.single h 1 - 1) v) = k :=
    carrySeq_eq_of_linear_ineq 3 (MonoidAlgebra.single h 1 - 1) c v k hkc hkineq
  have hvcell : v ∈ carryCell 3 (MonoidAlgebra.single h 1 - 1) c := by
    refine mem_carryCell_iff.mpr ⟨hv, ?_⟩
    ext i
    rw [carryVec_apply_eq, hseq, hkc i]
  obtain ⟨hgne, htrick⟩ := ex_null_rels_subgroup_isFormalNumberTrick hh hne c
  exact ⟨H, hnt, h, c, v, hh, hne, subgroupNorm_ne_zero 3 H, hgne, hvcell, htrick⟩

/-! ### 2. Subgroup Character Norm Null Relations -/

/-- The character-twisted subgroup norm element
`∑ h : H, MonoidAlgebra.single h.1 ((χ h : ℤˣ) : ℤ)` in `MonoidAlgebra ℤ (Equiv.Perm (Fin n))`
associated with a subgroup `H` of `Equiv.Perm (Fin n)` and a character `χ : H →* ℤˣ`. -/
@[expose] noncomputable def subgroupCharNorm (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n)))
    (χ : H →* ℤˣ) : MonoidAlgebra ℤ (Equiv.Perm (Fin n)) := by
  classical
  exact ∑ h : H, MonoidAlgebra.single h.1 ((χ h : ℤˣ) : ℤ)

/-- Coefficient evaluation for `subgroupCharNorm` on elements of `H`. -/
@[simp]
theorem coeff_subgroupCharNorm_of_mem {n : ℕ} {H : Subgroup (Equiv.Perm (Fin n))}
    (χ : H →* ℤˣ) {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ H) :
    (subgroupCharNorm n H χ).coeff σ = ((χ ⟨σ, hσ⟩ : ℤˣ) : ℤ) := by
  classical
  change (∑ h : H, MonoidAlgebra.single h.1 ((χ h : ℤˣ) : ℤ)).coeff σ = ((χ ⟨σ, hσ⟩ : ℤˣ) : ℤ)
  rw [coeff_finset_sum, Finset.sum_eq_single (⟨σ, hσ⟩ : H)]
  · simp [MonoidAlgebra.coeff_single]
  · intro τ _ hτ
    have hne : τ.1 ≠ σ := fun h ↦ hτ (Subtype.ext h)
    rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne.symm]
  · simp

/-- Coefficient evaluation for `subgroupCharNorm` outside `H`. -/
@[simp]
theorem coeff_subgroupCharNorm_of_notMem {n : ℕ} {H : Subgroup (Equiv.Perm (Fin n))}
    (χ : H →* ℤˣ) {σ : Equiv.Perm (Fin n)} (hσ : σ ∉ H) :
    (subgroupCharNorm n H χ).coeff σ = 0 := by
  classical
  change (∑ h : H, MonoidAlgebra.single h.1 ((χ h : ℤˣ) : ℤ)).coeff σ = 0
  rw [coeff_finset_sum]
  refine Finset.sum_eq_zero fun τ _ ↦ ?_
  have hne : τ.1 ≠ σ := fun h ↦ hσ (h ▸ τ.2)
  rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne.symm]

/-- Right multiplication of `subgroupCharNorm n H χ` by `MonoidAlgebra.single h.1 1` scales
the character norm by `((χ h : ℤˣ) : ℤ)`. -/
theorem subgroupCharNorm_mul_single {n : ℕ} {H : Subgroup (Equiv.Perm (Fin n))}
    (χ : H →* ℤˣ) (h : H) :
    subgroupCharNorm n H χ * MonoidAlgebra.single h.1 1 =
      ((χ h : ℤˣ) : ℤ) • subgroupCharNorm n H χ := by
  classical
  change (∑ x : H, MonoidAlgebra.single x.1 ((χ x : ℤˣ) : ℤ)) * MonoidAlgebra.single h.1 1 =
    ((χ h : ℤˣ) : ℤ) • ∑ x : H, MonoidAlgebra.single x.1 ((χ x : ℤˣ) : ℤ)
  rw [Finset.sum_mul, Finset.smul_sum]
  have hmul :
      (∑ x : H, MonoidAlgebra.single x.1 ((χ x : ℤˣ) : ℤ) * MonoidAlgebra.single h.1 1) =
        ∑ x : H, MonoidAlgebra.single ((x * h : H).1) ((χ x : ℤˣ) : ℤ) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [MonoidAlgebra.single_mul_single, mul_one]
    rfl
  rw [hmul]
  have hreindex :
      (∑ x : H, MonoidAlgebra.single ((x * h : H).1) ((χ x : ℤˣ) : ℤ)) =
        ∑ y : H, MonoidAlgebra.single y.1 ((χ (y * h⁻¹) : ℤˣ) : ℤ) := by
    refine (Equiv.sum_comp (Equiv.mulRight h⁻¹)
      (fun x : H ↦ MonoidAlgebra.single ((x * h : H).1) ((χ x : ℤˣ) : ℤ))).symm.trans ?_
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    change MonoidAlgebra.single (((y * h⁻¹) * h : H).1) ((χ (y * h⁻¹) : ℤˣ) : ℤ) = _
    rw [inv_mul_cancel_right]
  rw [hreindex]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [map_mul, map_inv, int_unit_inv (χ h), Units.val_mul, mul_comm, ← smul_eq_mul,
    ← MonoidAlgebra.smul_single]

/-- Zero-divisor relation
`subgroupCharNorm n H χ * (MonoidAlgebra.single h.1 1 - ((χ h : ℤˣ) : ℤ) • 1) = 0` for
`h : H`. -/
theorem subgroupCharNorm_mul_sub_eq_zero {n : ℕ} {H : Subgroup (Equiv.Perm (Fin n))}
    (χ : H →* ℤˣ) (h : H) :
    subgroupCharNorm n H χ * (MonoidAlgebra.single h.1 1 - ((χ h : ℤˣ) : ℤ) • 1) = 0 := by
  rw [mul_sub, mul_smul_comm, mul_one, subgroupCharNorm_mul_single χ h, sub_self]

/-- Nonvanishing of `subgroupCharNorm n H χ` in `MonoidAlgebra ℤ (Equiv.Perm (Fin n))`. -/
theorem subgroupCharNorm_ne_zero (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))) (χ : H →* ℤˣ) :
    subgroupCharNorm n H χ ≠ 0 := by
  intro heq
  have hcoeff := congrArg (fun x : MonoidAlgebra ℤ (Equiv.Perm (Fin n)) ↦ x.coeff 1) heq
  rw [coeff_subgroupCharNorm_of_mem χ H.one_mem,
    show (⟨1, H.one_mem⟩ : H) = 1 from rfl, map_one, Units.val_one,
    MonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
  omega

/-- Character-twisted subgroup norm formal number trick: for any subgroup `H` of
`Equiv.Perm (Fin n)`, character `χ : H →* ℤˣ`, element `h : H` with `h.1 ≠ 1`, and carry
vector `c`, `MonoidAlgebra.single h.1 1 - ((χ h : ℤˣ) : ℤ) • 1` is nonzero and
`(subgroupCharNorm n H χ, MonoidAlgebra.single h.1 1 - ((χ h : ℤˣ) : ℤ) • 1, carryCell n _ c)`
is a formal number trick. -/
theorem ex_null_rels_char_isFormalNumberTrick {n : ℕ}
    {H : Subgroup (Equiv.Perm (Fin n))} (χ : H →* ℤˣ) {h : H} (hne : h.1 ≠ 1)
    (c : Fin n → ℤ) :
    MonoidAlgebra.single h.1 (1 : ℤ) - ((χ h : ℤˣ) : ℤ) • 1 ≠ 0 ∧
      IsFormalNumberTrick (subgroupCharNorm n H χ)
        (MonoidAlgebra.single h.1 1 - ((χ h : ℤˣ) : ℤ) • 1)
        (carryCell n (MonoidAlgebra.single h.1 1 - ((χ h : ℤˣ) : ℤ) • 1) c) :=
  ⟨single_sub_smul_one_ne_zero hne ((χ h : ℤˣ) : ℤ),
    main_isFormalNumberTrick (subgroupCharNorm_mul_sub_eq_zero χ h) c⟩

/-- Existence version of `ex_null_rels_char_isFormalNumberTrick` for any nontrivial subgroup `H`
of `Equiv.Perm (Fin n)` and character `χ : H →* ℤˣ`. -/
theorem ex_null_rels_char_of_nontrivial {n : ℕ}
    {H : Subgroup (Equiv.Perm (Fin n))} [Nontrivial H] (χ : H →* ℤˣ) :
    ∃ h : H, h.1 ≠ 1 ∧
      MonoidAlgebra.single h.1 (1 : ℤ) - ((χ h : ℤˣ) : ℤ) • 1 ≠ 0 ∧
      ∀ c : Fin n → ℤ,
        IsFormalNumberTrick (subgroupCharNorm n H χ)
          (MonoidAlgebra.single h.1 1 - ((χ h : ℤˣ) : ℤ) • 1)
          (carryCell n (MonoidAlgebra.single h.1 1 - ((χ h : ℤˣ) : ℤ) • 1) c) := by
  obtain ⟨h, hne⟩ := exists_ne (1 : H)
  have hne' : h.1 ≠ 1 := fun h1 ↦ hne (Subtype.ext h1)
  refine ⟨h, hne', (ex_null_rels_char_isFormalNumberTrick χ hne' 0).1, fun c ↦ ?_⟩
  exact (ex_null_rels_char_isFormalNumberTrick χ hne' c).2

/-! ### 3. Klein Four-Subgroup Example on 4-Digit Numbers -/

/-- The permutation `(0 1)(2 3)` in `Equiv.Perm (Fin 4)` (corresponding to `(12)(34)`). -/
@[expose] def kleinX : Equiv.Perm (Fin 4) :=
  Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3

/-- Definitional equality for `kleinX`. -/
theorem kleinX_def : kleinX = Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 :=
  rfl

/-- The permutation `(0 2)(1 3)` in `Equiv.Perm (Fin 4)` (corresponding to `(13)(24)`). -/
@[expose] def kleinY : Equiv.Perm (Fin 4) :=
  Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3

/-- Definitional equality for `kleinY`. -/
theorem kleinY_def : kleinY = Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 :=
  rfl

/-- The permutation `(0 3)(1 2)` in `Equiv.Perm (Fin 4)` (corresponding to `(14)(23)`). -/
@[expose] def kleinZ : Equiv.Perm (Fin 4) :=
  Equiv.swap (0 : Fin 4) 3 * Equiv.swap 1 2

/-- Definitional equality for `kleinZ`. -/
theorem kleinZ_def : kleinZ = Equiv.swap (0 : Fin 4) 3 * Equiv.swap 1 2 :=
  rfl

/-- The Klein four-subgroup `{1, kleinX, kleinY, kleinZ}` of `Equiv.Perm (Fin 4)`. -/
@[expose] def kleinFourSubgroup : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {1, kleinX, kleinY, kleinZ}
  one_mem' := Or.inl rfl
  mul_mem' {a b} ha hb := by
    rcases ha with rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl <;>
      first
      | exact Or.inl (by decide)
      | exact Or.inr (Or.inl (by decide))
      | exact Or.inr (Or.inr (Or.inl (by decide)))
      | exact Or.inr (Or.inr (Or.inr (by decide)))
  inv_mem' {a} ha := by
    rcases ha with rfl | rfl | rfl | rfl <;>
      first
      | exact Or.inl (by decide)
      | exact Or.inr (Or.inl (by decide))
      | exact Or.inr (Or.inr (Or.inl (by decide)))
      | exact Or.inr (Or.inr (Or.inr (by decide)))

/-- Membership characterization for `kleinFourSubgroup`. -/
@[simp, grind =]
theorem mem_kleinFourSubgroup_iff {σ : Equiv.Perm (Fin 4)} :
    σ ∈ kleinFourSubgroup ↔ σ = 1 ∨ σ = kleinX ∨ σ = kleinY ∨ σ = kleinZ :=
  Iff.rfl

/-- Membership of `kleinX` in `kleinFourSubgroup`. -/
theorem kleinX_mem_kleinFourSubgroup : kleinX ∈ kleinFourSubgroup :=
  Or.inr (Or.inl rfl)

/-- Membership of `kleinY` in `kleinFourSubgroup`. -/
theorem kleinY_mem_kleinFourSubgroup : kleinY ∈ kleinFourSubgroup :=
  Or.inr (Or.inr (Or.inl rfl))

/-- Membership of `kleinZ` in `kleinFourSubgroup`. -/
theorem kleinZ_mem_kleinFourSubgroup : kleinZ ∈ kleinFourSubgroup :=
  Or.inr (Or.inr (Or.inr rfl))

/-- The character `kleinFourSubgroup →* ℤˣ` sending `1 ↦ 1`, `kleinX ↦ -1`, `kleinY ↦ -1`,
and `kleinZ ↦ 1`. -/
@[expose] def kleinFourChar : kleinFourSubgroup →* ℤˣ where
  toFun h := if h.1 = kleinX ∨ h.1 = kleinY then -1 else 1
  map_one' := by
    have h1x : (1 : Equiv.Perm (Fin 4)) ≠ kleinX := by decide
    have h1y : (1 : Equiv.Perm (Fin 4)) ≠ kleinY := by decide
    simp [h1x, h1y]
  map_mul' a b := by
    rcases a with ⟨a, ha⟩
    rcases b with ⟨b, hb⟩
    have h : (if a * b = kleinX ∨ a * b = kleinY then (-1 : ℤˣ) else 1) =
        (if a = kleinX ∨ a = kleinY then -1 else 1) *
          (if b = kleinX ∨ b = kleinY then -1 else 1) := by
      rcases mem_kleinFourSubgroup_iff.mp ha with rfl | rfl | rfl | rfl <;>
        rcases mem_kleinFourSubgroup_iff.mp hb with rfl | rfl | rfl | rfl <;>
        decide
    exact h

/-- Value of `kleinFourChar` at `1`. -/
@[simp]
theorem kleinFourChar_one : kleinFourChar 1 = 1 :=
  map_one kleinFourChar

/-- Value of `kleinFourChar` at `kleinX`. -/
@[simp]
theorem kleinFourChar_kleinX :
    kleinFourChar ⟨kleinX, kleinX_mem_kleinFourSubgroup⟩ = -1 := by
  simp [kleinFourChar]

/-- Value of `kleinFourChar` at `kleinY`. -/
@[simp]
theorem kleinFourChar_kleinY :
    kleinFourChar ⟨kleinY, kleinY_mem_kleinFourSubgroup⟩ = -1 := by
  simp [kleinFourChar]

/-- Value of `kleinFourChar` at `kleinZ`. -/
@[simp]
theorem kleinFourChar_kleinZ :
    kleinFourChar ⟨kleinZ, kleinZ_mem_kleinFourSubgroup⟩ = 1 := by
  have hzx : kleinZ ≠ kleinX := by decide
  have hzy : kleinZ ≠ kleinY := by decide
  simp [kleinFourChar, hzx, hzy]

/-- Explicit expansion of `subgroupCharNorm 4 kleinFourSubgroup kleinFourChar` as
`1 - single kleinX 1 - single kleinY 1 + single kleinZ 1`. -/
theorem kleinFourCharNorm_eq :
    subgroupCharNorm 4 kleinFourSubgroup kleinFourChar =
      1 - MonoidAlgebra.single kleinX 1 - MonoidAlgebra.single kleinY 1 +
        MonoidAlgebra.single kleinZ 1 := by
  ext σ
  rw [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_sub]
  simp only [Finsupp.add_apply, Finsupp.sub_apply, MonoidAlgebra.one_def,
    MonoidAlgebra.coeff_single]
  have hxy : kleinX ≠ kleinY := by decide
  have hxz : kleinX ≠ kleinZ := by decide
  have hyz : kleinY ≠ kleinZ := by decide
  have h1x : (1 : Equiv.Perm (Fin 4)) ≠ kleinX := by decide
  have h1y : (1 : Equiv.Perm (Fin 4)) ≠ kleinY := by decide
  have h1z : (1 : Equiv.Perm (Fin 4)) ≠ kleinZ := by decide
  by_cases h1 : σ = 1
  · subst h1
    rw [coeff_subgroupCharNorm_of_mem kleinFourChar kleinFourSubgroup.one_mem,
      show (⟨1, kleinFourSubgroup.one_mem⟩ : kleinFourSubgroup) = 1 from rfl,
      kleinFourChar_one, Finsupp.single_eq_same, Finsupp.single_eq_of_ne h1x,
      Finsupp.single_eq_of_ne h1y, Finsupp.single_eq_of_ne h1z]
    norm_num
  · by_cases hx : σ = kleinX
    · subst hx
      rw [coeff_subgroupCharNorm_of_mem kleinFourChar kleinX_mem_kleinFourSubgroup,
        kleinFourChar_kleinX, Finsupp.single_eq_same, Finsupp.single_eq_of_ne h1x.symm,
        Finsupp.single_eq_of_ne hxy, Finsupp.single_eq_of_ne hxz]
      norm_num
    · by_cases hy : σ = kleinY
      · subst hy
        rw [coeff_subgroupCharNorm_of_mem kleinFourChar kleinY_mem_kleinFourSubgroup,
          kleinFourChar_kleinY, Finsupp.single_eq_same, Finsupp.single_eq_of_ne h1y.symm,
          Finsupp.single_eq_of_ne hxy.symm, Finsupp.single_eq_of_ne hyz]
        norm_num
      · by_cases hz : σ = kleinZ
        · subst hz
          rw [coeff_subgroupCharNorm_of_mem kleinFourChar kleinZ_mem_kleinFourSubgroup,
            kleinFourChar_kleinZ, Finsupp.single_eq_same, Finsupp.single_eq_of_ne h1z.symm,
            Finsupp.single_eq_of_ne hxz.symm, Finsupp.single_eq_of_ne hyz.symm]
          norm_num
        · have hnot : σ ∉ kleinFourSubgroup := by
            rw [mem_kleinFourSubgroup_iff]
            tauto
          rw [coeff_subgroupCharNorm_of_notMem kleinFourChar hnot,
            Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne hx,
            Finsupp.single_eq_of_ne hy, Finsupp.single_eq_of_ne hz]
          norm_num

/-- Zero-divisor identities for `kleinX`, `kleinY`, and `kleinZ` against
`subgroupCharNorm 4 kleinFourSubgroup kleinFourChar`, together with the expanded identity
`(1 - single kleinX 1 - single kleinY 1 + single kleinZ 1) * (single kleinZ 1 - 1) = 0`. -/
theorem kleinFour_mul_eq_zero :
    subgroupCharNorm 4 kleinFourSubgroup kleinFourChar * (MonoidAlgebra.single kleinX 1 + 1) = 0 ∧
      subgroupCharNorm 4 kleinFourSubgroup kleinFourChar * (MonoidAlgebra.single kleinY 1 + 1) = 0 ∧
      subgroupCharNorm 4 kleinFourSubgroup kleinFourChar * (MonoidAlgebra.single kleinZ 1 - 1) = 0 ∧
      (1 - MonoidAlgebra.single kleinX (1 : ℤ) - MonoidAlgebra.single kleinY 1 +
          MonoidAlgebra.single kleinZ 1) *
        (MonoidAlgebra.single kleinZ 1 - 1) = 0 := by
  have hx := subgroupCharNorm_mul_sub_eq_zero kleinFourChar
    ⟨kleinX, kleinX_mem_kleinFourSubgroup⟩
  have hy := subgroupCharNorm_mul_sub_eq_zero kleinFourChar
    ⟨kleinY, kleinY_mem_kleinFourSubgroup⟩
  have hz := subgroupCharNorm_mul_sub_eq_zero kleinFourChar
    ⟨kleinZ, kleinZ_mem_kleinFourSubgroup⟩
  simp only [kleinFourChar_kleinX, kleinFourChar_kleinY, kleinFourChar_kleinZ,
    Units.val_neg, Units.val_one, neg_smul, one_smul, sub_neg_eq_add] at hx hy hz
  refine ⟨hx, hy, hz, ?_⟩
  rw [← kleinFourCharNorm_eq]
  exact hz

private lemma permAct_four_single (σ : Equiv.Perm (Fin 4)) (v : Fin 4 → ℤ) :
    permAct 4 (MonoidAlgebra.single σ 1) v =
      ![v (σ.symm 0), v (σ.symm 1), v (σ.symm 2), v (σ.symm 3)] := by
  rw [permAct_single]
  ext i
  fin_cases i <;> simp

private lemma permAct_kleinZ_sub_one (v : Fin 4 → ℤ) :
    permAct 4 (MonoidAlgebra.single kleinZ 1 - 1) v =
      ![v 3 - v 0, v 2 - v 1, v 1 - v 2, v 0 - v 3] := by
  rw [permAct_sub, permAct_one, permAct_four_single]
  have h0 : kleinZ.symm 0 = 3 := by decide
  have h1 : kleinZ.symm 1 = 2 := by decide
  have h2 : kleinZ.symm 2 = 1 := by decide
  have h3 : kleinZ.symm 3 = 0 := by decide
  rw [h0, h1, h2, h3]
  ext i
  fin_cases i <;> rfl

private lemma permAct_kleinFourCharNorm (v : Fin 4 → ℤ) :
    permAct 4 (subgroupCharNorm 4 kleinFourSubgroup kleinFourChar) v =
      ![v 0 - v 1 - v 2 + v 3, v 1 - v 0 - v 3 + v 2,
        v 2 - v 3 - v 0 + v 1, v 3 - v 2 - v 1 + v 0] := by
  rw [kleinFourCharNorm_eq, permAct_add, permAct_sub, permAct_sub, permAct_one,
    permAct_four_single, permAct_four_single, permAct_four_single]
  have hx0 : kleinX.symm 0 = 1 := by decide
  have hx1 : kleinX.symm 1 = 0 := by decide
  have hx2 : kleinX.symm 2 = 3 := by decide
  have hx3 : kleinX.symm 3 = 2 := by decide
  have hy0 : kleinY.symm 0 = 2 := by decide
  have hy1 : kleinY.symm 1 = 3 := by decide
  have hy2 : kleinY.symm 2 = 0 := by decide
  have hy3 : kleinY.symm 3 = 1 := by decide
  have hz0 : kleinZ.symm 0 = 3 := by decide
  have hz1 : kleinZ.symm 1 = 2 := by decide
  have hz2 : kleinZ.symm 2 = 1 := by decide
  have hz3 : kleinZ.symm 3 = 0 := by decide
  rw [hx0, hx1, hx2, hx3, hy0, hy1, hy2, hy3, hz0, hz1, hz2, hz3]
  ext i
  fin_cases i <;> rfl

/-- Carry sequence, carry vector, and trick evaluation `1782` for the Klein four-subgroup
character trick on the cell `{v ∈ digitVectors 4 | v 0 < v 3 ∧ v 1 < v 2}` (`{a < d, b < c}`). -/
theorem ex_null_rels_klein4_cell {v : Fin 4 → ℤ}
    (hv : v ∈ ({w ∈ digitVectors 4 | w 0 < w 3 ∧ w 1 < w 2} : Set (Fin 4 → ℤ))) :
    let f := subgroupCharNorm 4 kleinFourSubgroup kleinFourChar
    let g := MonoidAlgebra.single kleinZ (1 : ℤ) - 1
    carrySeq 4 (permAct 4 g v) = ![0, 0, -1, -1] ∧
      carryVec 4 (permAct 4 g v) = ![0, -1, 9, 10] ∧
      trickEval 4 f g v = 1782 := by
  intro f g
  rcases hv with ⟨hdig, h03, h12⟩
  have hv0 := (mem_digitVectors_iff.mp hdig) 0
  have hv1 := (mem_digitVectors_iff.mp hdig) 1
  have hv2 := (mem_digitVectors_iff.mp hdig) 2
  have hv3 := (mem_digitVectors_iff.mp hdig) 3
  let c : Fin 4 → ℤ := ![0, -1, 9, 10]
  let k : Fin 4 → ℤ := ![0, 0, -1, -1]
  have hkc : ∀ i : Fin 4, c i = Int.nextCarry k i - 10 * k i := by
    intro i
    fin_cases i <;> simp [c, k, Int.nextCarry_of_lt, Int.nextCarry_of_ge]
  have hkineq : ∀ i : Fin 4,
      10 * k i ≤ permAct 4 g v i + Int.nextCarry k i ∧
        permAct 4 g v i + Int.nextCarry k i ≤ 10 * k i + 9 := by
    intro i
    dsimp [g]
    rw [permAct_kleinZ_sub_one]
    fin_cases i <;> simp [k, Int.nextCarry_of_lt, Int.nextCarry_of_ge] <;> omega
  have hseq : carrySeq 4 (permAct 4 g v) = k :=
    carrySeq_eq_of_linear_ineq 4 g c v k hkc hkineq
  have hvec : carryVec 4 (permAct 4 g v) = c := by
    ext i
    rw [carryVec_apply_eq, hseq, hkc i]
  have hfc : permAct 4 f c = ![2, -2, -2, 2] := by
    dsimp [f, c]
    rw [permAct_kleinFourCharNorm]
    decide
  have htrick : trickEval 4 f g v = 1782 := by
    rw [main_number_trick kleinFour_mul_eq_zero.2.2.1 v, hvec, hfc, digitEval_apply,
      Fin.sum_univ_four]
    decide
  exact ⟨hseq, hvec, htrick⟩

/-- Exact identification of the Klein four-subgroup carry cell
`carryCell 4 (MonoidAlgebra.single kleinZ 1 - 1) ![0, -1, 9, 10]` with
`{v ∈ digitVectors 4 | v 0 < v 3 ∧ v 1 < v 2}`. -/
theorem kleinFour_carryCell_eq :
    carryCell 4 (MonoidAlgebra.single kleinZ 1 - 1) ![0, -1, 9, 10] =
      {v ∈ digitVectors 4 | v 0 < v 3 ∧ v 1 < v 2} := by
  ext v
  constructor
  · intro hv
    rw [mem_carryCell_iff_linear_ineq] at hv
    rcases hv with ⟨hdig, k, hkc, hineq⟩
    have hc3 := hkc 3
    have h3ge : 4 ≤ (3 : Fin 4).val + 1 := by decide
    rw [Int.nextCarry_of_ge h3ge] at hc3
    have hk3 : k 3 = -1 := by
      have hval : (![0, -1, 9, 10] : Fin 4 → ℤ) 3 = 10 := by decide
      omega
    have hc2 := hkc 2
    have h2lt : (2 : Fin 4).val + 1 < 4 := by decide
    rw [Int.nextCarry_of_lt h2lt] at hc2
    have hk2 : k 2 = -1 := by
      have hidx : (⟨(2 : Fin 4).val + 1, h2lt⟩ : Fin 4) = 3 := Fin.ext rfl
      have hval : (![0, -1, 9, 10] : Fin 4 → ℤ) 2 = 9 := by decide
      rw [hidx, hk3] at hc2
      omega
    have hc1 := hkc 1
    have h1lt : (1 : Fin 4).val + 1 < 4 := by decide
    rw [Int.nextCarry_of_lt h1lt] at hc1
    have hk1 : k 1 = 0 := by
      have hidx : (⟨(1 : Fin 4).val + 1, h1lt⟩ : Fin 4) = 2 := Fin.ext rfl
      have hval : (![0, -1, 9, 10] : Fin 4 → ℤ) 1 = -1 := by decide
      rw [hidx, hk2] at hc1
      omega
    have ha3 : (![v 3 - v 0, v 2 - v 1, v 1 - v 2, v 0 - v 3] : Fin 4 → ℤ) 3 = v 0 - v 3 := rfl
    have ha1 : (![v 3 - v 0, v 2 - v 1, v 1 - v 2, v 0 - v 3] : Fin 4 → ℤ) 1 = v 2 - v 1 := rfl
    have hi3 := hineq 3
    rw [permAct_kleinZ_sub_one, ha3, Int.nextCarry_of_ge h3ge, hk3] at hi3
    have hi1 := hineq 1
    rw [permAct_kleinZ_sub_one, ha1, Int.nextCarry_of_lt h1lt] at hi1
    have hidx1 : (⟨(1 : Fin 4).val + 1, h1lt⟩ : Fin 4) = 2 := Fin.ext rfl
    rw [hidx1, hk2, hk1] at hi1
    exact ⟨hdig, by omega, by omega⟩
  · intro hv
    exact mem_carryCell_iff.mpr ⟨hv.1, (ex_null_rels_klein4_cell hv).2.1⟩

/-- Spectator-friendliness of the Klein four-subgroup character trick on the cell
`{v ∈ digitVectors 4 | v 0 < v 3 ∧ v 1 < v 2}`, outputting `1782`. -/
theorem ex_null_rels_klein4_isSpectatorFriendly :
    IsSpectatorFriendly (subgroupCharNorm 4 kleinFourSubgroup kleinFourChar)
      (MonoidAlgebra.single kleinZ 1 - 1)
      {v ∈ digitVectors 4 | v 0 < v 3 ∧ v 1 < v 2} := by
  let f := subgroupCharNorm 4 kleinFourSubgroup kleinFourChar
  let g := MonoidAlgebra.single kleinZ (1 : ℤ) - 1
  let U : Set (Fin 4 → ℤ) := {v ∈ digitVectors 4 | v 0 < v 3 ∧ v 1 < v 2}
  have hf : IsFormalNumberTrick f g U := by
    rw [isFormalNumberTrick_iff]
    exact ⟨kleinFour_mul_eq_zero.2.2.1, fun _ hv ↦ hv.1, 1782,
      fun _ hv ↦ (ex_null_rels_klein4_cell hv).2.2⟩
  let v₀ : Fin 4 → ℤ := ![1, 2, 3, 4]
  have hv₀ : v₀ ∈ U := by
    refine ⟨mem_digitVectors_iff.mpr fun i ↦ by fin_cases i <;> decide, by decide, by decide⟩
  have hne : ∃ v ∈ U, trickEval 4 f g v ≠ 0 :=
    ⟨v₀, hv₀, by rw [(ex_null_rels_klein4_cell hv₀).2.2]; decide⟩
  have hn : 1 ≤ 4 := by decide
  rw [isSpectatorFriendly_iff_carrySeq_zero hn hf hne]
  intro v hv
  have hseq := (ex_null_rels_klein4_cell hv).1
  have h0_eq : (⟨0, hn⟩ : Fin 4) = 0 := Fin.ext rfl
  rw [h0_eq, hseq]
  rfl

/-- Concrete witness for the Klein four-subgroup character trick at `![1, 2, 3, 4]`. -/
theorem ex_null_rels_klein4_witness :
    (![1, 2, 3, 4] : Fin 4 → ℤ) ∈ {v ∈ digitVectors 4 | v 0 < v 3 ∧ v 1 < v 2} ∧
      carrySeq 4 (permAct 4 (MonoidAlgebra.single kleinZ 1 - 1) ![1, 2, 3, 4]) =
        ![0, 0, -1, -1] ∧
      carryVec 4 (permAct 4 (MonoidAlgebra.single kleinZ 1 - 1) ![1, 2, 3, 4]) =
        ![0, -1, 9, 10] ∧
      trickEval 4 (subgroupCharNorm 4 kleinFourSubgroup kleinFourChar)
        (MonoidAlgebra.single kleinZ 1 - 1) ![1, 2, 3, 4] = 1782 := by
  have hv₀ : (![1, 2, 3, 4] : Fin 4 → ℤ) ∈
      {v ∈ digitVectors 4 | v 0 < v 3 ∧ v 1 < v 2} :=
    ⟨mem_digitVectors_iff.mpr fun i ↦ by fin_cases i <;> decide, by decide, by decide⟩
  exact ⟨hv₀, ex_null_rels_klein4_cell hv₀⟩

end Papers.arxiv_2509_04487
