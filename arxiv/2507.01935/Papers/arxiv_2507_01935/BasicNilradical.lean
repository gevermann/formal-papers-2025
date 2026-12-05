module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Ladra, Andrés Pérez-Rodríguez, "A
   Frattini theory for evolution algebras", arXiv:2507.01935, https://arxiv.org/abs/2507.01935v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_01935.NilradicalFamilyT

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

/-!
# Upper Annihilating Series and the Basic Nilradical

Formalization of Section 3.1 of Manuel Ladra and Andrés
Pérez-Rodríguez, *A Frattini theory for evolution algebras*, `arXiv:2507.01935v1`.

## Main declarations

- **Upper annihilating series**: `isTwoSidedIdealSubmodule_upperAnnihilatingSeries`,
  `upperAnnihilatingIdeal`, `upperAnnihilatingIdeal_mono`, `upperAnnihilatingIdeal_eq_span_basis`,
  `isBasicIdeal_upperAnnihilatingIdeal`, `isNilpotent_upperAnnihilatingIdeal`,
  `upperAnnihilatingIdeal_eq_of_succ_eq`, `exists_upperAnnihilatingIdeal_stabilizes`,
  `prop_upperAnnihilating_largest_basic_nilpotent`.
- **Basic nilradical (`def:basic_nilrad`)**: `basicNilradical`,
  `basicNilradical_eq_upperAnnihilatingIdeal_of_stabilizes`, `isBasicIdeal_basicNilradical`,
  `isNilpotent_basicNilradical`, `le_basicNilradical_of_isBasic_of_isNilpotent`,
  `basicNilradical_eq_annihilatorIdeal_of_isFamilyT`,
  `isTwoSidedIdealSubmodule_mulSubmodule_of_isBasicIdeal`,
  `basicNilradical_square_isTwoSidedIdeal`.

## Source correspondence

- `frattini_evolution.tex` (, `arXiv:2507.01935v1`):
  - Section 3.1 (L331–346, ): `upperAnnihilatingIdeal`,
    `prop_upperAnnihilating_largest_basic_nilpotent`, `basicNilradical`,
    `basicNilradical_eq_annihilatorIdeal_of_isFamilyT`.

## Formalization Notes

None in Section 3.1.
-/

public section

namespace Papers.arxiv_2507_01935

open EvolutionAlgebra NonAssocAlgebra

/-! ### Upper annihilating series and the basic nilradical (`def:basic_nilrad`) -/

section BasicNilradical

variable (K A : Type*) [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

private theorem upperAnnihilatingSeries_le_succ (n : ℕ) :
    upperAnnihilatingSeries K A n ≤ upperAnnihilatingSeries K A (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro x hx
    rw [mem_upperAnnihilatingSeries_succ_iff] at hx ⊢
    intro y
    exact ⟨ih (hx y).1, ih (hx y).2⟩

/-- Every term of the upper annihilating series is a two-sided ideal submodule of `A`. -/
theorem isTwoSidedIdealSubmodule_upperAnnihilatingSeries (n : ℕ) :
    IsTwoSidedIdealSubmodule K (upperAnnihilatingSeries K A n) := by
  rcases n with _ | n
  · exact ⟨fun _ _ hx ↦ by rw [upperAnnihilatingSeries_zero, Submodule.mem_bot] at hx ⊢; simp [hx],
      fun _ hx _ ↦ by rw [upperAnnihilatingSeries_zero, Submodule.mem_bot] at hx ⊢; simp [hx]⟩
  · refine ⟨fun a x hx ↦ upperAnnihilatingSeries_le_succ K A n
        ((mem_upperAnnihilatingSeries_succ_iff n x).mp hx a).2,
      fun x hx a ↦ upperAnnihilatingSeries_le_succ K A n
        ((mem_upperAnnihilatingSeries_succ_iff n x).mp hx a).1⟩

/-- The `n`-th term of the upper annihilating series packaged as a two-sided `K`-algebra ideal. -/
def upperAnnihilatingIdeal (n : ℕ) : Ideal K A :=
  Ideal.ofMulMem (upperAnnihilatingSeries K A n)
    (isTwoSidedIdealSubmodule_upperAnnihilatingSeries K A n).1
    (isTwoSidedIdealSubmodule_upperAnnihilatingSeries K A n).2

@[simp, grind =] theorem toSubmodule_upperAnnihilatingIdeal (n : ℕ) :
    (upperAnnihilatingIdeal K A n).toSubmodule = upperAnnihilatingSeries K A n := by
  rw [upperAnnihilatingIdeal]
  rfl

@[simp, grind =] theorem upperAnnihilatingIdeal_zero :
    upperAnnihilatingIdeal K A 0 = ⊥ :=
  Ideal.toSubmodule_injective (by rw [toSubmodule_upperAnnihilatingIdeal, Ideal.toSubmodule_bot,
    upperAnnihilatingSeries_zero])

@[simp, grind =] theorem upperAnnihilatingIdeal_one :
    upperAnnihilatingIdeal K A 1 = annihilatorIdeal K A :=
  Ideal.toSubmodule_injective (by rw [toSubmodule_upperAnnihilatingIdeal,
    toSubmodule_annihilatorIdeal, upperAnnihilatingSeries_one])

/-- The upper annihilating series of ideals is monotone increasing. -/
theorem upperAnnihilatingIdeal_mono : Monotone (upperAnnihilatingIdeal K A) :=
  monotone_nat_of_le_succ fun n ↦ upperAnnihilatingSeries_le_succ K A n

variable {K A}

/-- Along any natural basis `b`, the `(n + 1)`-st upper annihilating ideal is spanned by the basis
elements whose squares lie in the `n`-th upper annihilating ideal. -/
theorem upperAnnihilatingIdeal_eq_span_basis {ι : Type*} (b : Module.Basis ι K A)
    (hb : IsNaturalBasis b) (n : ℕ) :
    (upperAnnihilatingIdeal K A (n + 1)).toSubmodule =
      Submodule.span K (b '' {i : ι | b i * b i ∈ upperAnnihilatingIdeal K A n}) := by
  rw [toSubmodule_upperAnnihilatingIdeal]
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro x hx
    rw [mem_span_image_iff_support_subset]
    intro i hi
    have hxi : x * b i ∈ upperAnnihilatingSeries K A n :=
      ((mem_upperAnnihilatingSeries_succ_iff n x).mp hx (b i)).1
    rw [hb.mul_basis_eq_smul_mul_self] at hxi
    have hsmul := (upperAnnihilatingSeries K A n).smul_mem (b.repr x i)⁻¹ hxi
    rw [inv_smul_smul₀ (mem_support_iff.mp hi)] at hsmul
    exact hsmul
  · rintro _ ⟨i, hi, rfl⟩
    change b i ∈ upperAnnihilatingSeries K A (n + 1)
    rw [mem_upperAnnihilatingSeries_succ_iff]
    intro y
    have h1 : y * b i ∈ upperAnnihilatingSeries K A n := by
      rw [hb.mul_basis_eq_smul_mul_self]
      exact (upperAnnihilatingSeries K A n).smul_mem _ hi
    exact ⟨hb.comm (b i) y ▸ h1, h1⟩

/-- Every term of the upper annihilating series of an evolution algebra is a basic ideal. -/
theorem isBasicIdeal_upperAnnihilatingIdeal {ι : Type*} (b : Module.Basis ι K A)
    (hb : IsNaturalBasis b) (n : ℕ) : IsBasicIdeal b (upperAnnihilatingIdeal K A n) := by
  rw [isBasicIdeal_iff_eq_span_image b hb]
  rcases n with _ | n
  · refine ⟨∅, ?_⟩
    rw [upperAnnihilatingIdeal_zero, Ideal.toSubmodule_bot, Set.image_empty, Submodule.span_empty]
  · exact ⟨{i : ι | b i * b i ∈ upperAnnihilatingIdeal K A n},
      upperAnnihilatingIdeal_eq_span_basis b hb n⟩

/-- Every term of the upper annihilating series is a nilpotent ideal. -/
theorem isNilpotent_upperAnnihilatingIdeal (n : ℕ) :
    NonAssocAlgebra.IsNilpotent K (upperAnnihilatingIdeal K A n) := by
  have hdesc : ∀ m : ℕ, ∀ k : ℕ, 2 ^ m ≤ k →
      ∀ x : upperAnnihilatingIdeal K A n,
        x ∈ lowerPower K (upperAnnihilatingIdeal K A n) k →
        (x : A) ∈ upperAnnihilatingSeries K A (n - m) := by
    intro m
    induction m with
    | zero =>
      intro k _ x _
      rw [Nat.sub_zero, ← toSubmodule_upperAnnihilatingIdeal]
      exact x.2
    | succ m ih =>
      intro k hk
      have hpow2 : 2 ≤ 2 ^ (m + 1) := by
        calc 2 = 2 ^ 1 := by ring
          _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hk2 : 2 ≤ k := le_trans hpow2 hk
      have hle : lowerPower K (upperAnnihilatingIdeal K A n) k ≤
          (upperAnnihilatingSeries K A (n - (m + 1))).comap
            (Ideal.homToLinearMap (upperAnnihilatingIdeal K A n).subtype) := by
        rw [lowerPower_eq_iSup K (upperAnnihilatingIdeal K A n) hk2]
        refine iSup₂_le fun i hi ↦ ?_
        simp only [Finset.mem_Ico] at hi
        rw [mulSubmodule_le_iff]
        intro x hx y hy
        change (x : A) * (y : A) ∈ upperAnnihilatingSeries K A (n - (m + 1))
        by_cases hle_n : n ≤ m
        · have hsub0 : n - m = 0 := Nat.sub_eq_zero_of_le hle_n
          by_cases him : 2 ^ m ≤ i
          · have hx0 : (x : A) = 0 := by
              have h := ih i him x hx
              rwa [hsub0, upperAnnihilatingSeries_zero, Submodule.mem_bot] at h
            rw [hx0, zero_mul]
            exact (upperAnnihilatingSeries K A _).zero_mem
          · have hki : 2 ^ m ≤ k - i := by
              have h2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
              omega
            have hy0 : (y : A) = 0 := by
              have h := ih (k - i) hki y hy
              rwa [hsub0, upperAnnihilatingSeries_zero, Submodule.mem_bot] at h
            rw [hy0, mul_zero]
            exact (upperAnnihilatingSeries K A _).zero_mem
        · have hnm : n - m = (n - (m + 1)) + 1 := by omega
          by_cases him : 2 ^ m ≤ i
          · have hx' := ih i him x hx
            rw [hnm, mem_upperAnnihilatingSeries_succ_iff] at hx'
            exact (hx' (y : A)).1
          · have hki : 2 ^ m ≤ k - i := by
              have h2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
              omega
            have hy' := ih (k - i) hki y hy
            rw [hnm, mem_upperAnnihilatingSeries_succ_iff] at hy'
            exact (hy' (x : A)).2
      exact fun x hx ↦ hle hx
  refine ⟨2 ^ n, Nat.one_le_pow _ _ (by omega), ?_⟩
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  have hx0 := hdesc n (2 ^ n) le_rfl x hx
  rw [Nat.sub_self, upperAnnihilatingSeries_zero, Submodule.mem_bot] at hx0
  exact Subtype.ext hx0

/-- Once two consecutive terms of the upper annihilating series agree, the series is constant
thereafter. -/
theorem upperAnnihilatingIdeal_eq_of_succ_eq {r : ℕ}
    (hstab : upperAnnihilatingIdeal K A r = upperAnnihilatingIdeal K A (r + 1)) :
    ∀ m ≥ r, upperAnnihilatingIdeal K A m = upperAnnihilatingIdeal K A r := by
  intro m hm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction d with
  | zero => rfl
  | succ d ih =>
    apply Ideal.toSubmodule_injective
    ext x
    rw [toSubmodule_upperAnnihilatingIdeal, toSubmodule_upperAnnihilatingIdeal]
    change x ∈ upperAnnihilatingSeries K A ((r + d) + 1) ↔ x ∈ upperAnnihilatingSeries K A r
    rw [mem_upperAnnihilatingSeries_succ_iff]
    have hih : upperAnnihilatingSeries K A (r + d) = upperAnnihilatingSeries K A r := by
      simpa [toSubmodule_upperAnnihilatingIdeal] using congrArg Ideal.toSubmodule ih
    simp_rw [hih, ← mem_upperAnnihilatingSeries_succ_iff]
    have hst : upperAnnihilatingSeries K A (r + 1) = upperAnnihilatingSeries K A r := by
      simpa [toSubmodule_upperAnnihilatingIdeal] using congrArg Ideal.toSubmodule hstab.symm
    rw [hst]

/-- In a finite-dimensional algebra, the upper annihilating series stabilizes at some `r ≥ 1`. -/
theorem exists_upperAnnihilatingIdeal_stabilizes [FiniteDimensional K A] :
    ∃ r ≥ 1, ∀ m ≥ r, upperAnnihilatingIdeal K A m = upperAnnihilatingIdeal K A r := by
  suffices h : ∃ r ≥ 1, upperAnnihilatingIdeal K A r = upperAnnihilatingIdeal K A (r + 1) by
    obtain ⟨r, hr, hstab⟩ := h
    exact ⟨r, hr, upperAnnihilatingIdeal_eq_of_succ_eq hstab⟩
  by_contra hnot
  push Not at hnot
  have hlt_all : ∀ k ≥ 1,
      Module.finrank K (upperAnnihilatingIdeal K A k).toSubmodule <
        Module.finrank K (upperAnnihilatingIdeal K A (k + 1)).toSubmodule := fun k hk ↦ by
    have hle : (upperAnnihilatingIdeal K A k).toSubmodule ≤
        (upperAnnihilatingIdeal K A (k + 1)).toSubmodule :=
      upperAnnihilatingIdeal_mono K A (Nat.le_succ k)
    have hne : (upperAnnihilatingIdeal K A k).toSubmodule ≠
        (upperAnnihilatingIdeal K A (k + 1)).toSubmodule := fun heq ↦
      hnot k hk (Ideal.toSubmodule_injective heq)
    exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle hne)
  have hgrow : ∀ d : ℕ, d ≤ Module.finrank K (upperAnnihilatingIdeal K A (d + 1)).toSubmodule := by
    intro d
    induction d with
    | zero => omega
    | succ d ih =>
      have hstep := hlt_all (d + 1) (by omega)
      omega
  have htoo : Module.finrank K A + 1 ≤
      Module.finrank K (upperAnnihilatingIdeal K A (Module.finrank K A + 2)).toSubmodule :=
    hgrow (Module.finrank K A + 1)
  have hbound : Module.finrank K (upperAnnihilatingIdeal K A (Module.finrank K A + 2)).toSubmodule ≤
      Module.finrank K A :=
    Submodule.finrank_le _
  omega

/-- The stabilized upper annihilating ideal is the largest basic nilpotent ideal of a
finite-dimensional evolution algebra. -/
theorem prop_upperAnnihilating_largest_basic_nilpotent [FiniteDimensional K A]
    {ι : Type*} (b : Module.Basis ι K A) (hb : IsNaturalBasis b) {r : ℕ}
    (hstab : upperAnnihilatingIdeal K A r = upperAnnihilatingIdeal K A (r + 1)) :
    IsBasicIdeal b (upperAnnihilatingIdeal K A r) ∧
    NonAssocAlgebra.IsNilpotent K (upperAnnihilatingIdeal K A r) ∧
    ∀ I : Ideal K A, IsBasicIdeal b I → NonAssocAlgebra.IsNilpotent K I →
      I ≤ upperAnnihilatingIdeal K A r := by
  refine ⟨isBasicIdeal_upperAnnihilatingIdeal b hb r, isNilpotent_upperAnnihilatingIdeal r, ?_⟩
  intro I hIb hIn
  classical
  have : Finite ι := Module.Finite.finite_basis b
  obtain ⟨S, hS⟩ := (isBasicIdeal_iff_eq_span_image b hb I).mp hIb
  have : Fintype S := Fintype.ofFinite S
  have hmemI : ∀ i : S, b i.1 ∈ I := fun i ↦ by
    rw [← Ideal.mem_toSubmodule, hS]
    exact Submodule.subset_span ⟨i.1, i.2, rfl⟩
  have hli : LinearIndependent K (fun i : S ↦ (⟨b i.1, hmemI i⟩ : I)) :=
    LinearIndependent.of_comp (Ideal.homToLinearMap I.subtype)
      (b.linearIndependent.comp Subtype.val Subtype.val_injective)
  have hsp : ⊤ ≤ Submodule.span K (Set.range fun i : S ↦ (⟨b i.1, hmemI i⟩ : I)) := by
    have haux : ∀ z ∈ Submodule.span K (b '' S),
        ∃ hz : z ∈ I, (⟨z, hz⟩ : I) ∈ Submodule.span K
          (Set.range fun i : S ↦ (⟨b i.1, hmemI i⟩ : I)) := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem _ h =>
        rcases h with ⟨i, hi, rfl⟩
        exact ⟨hmemI ⟨i, hi⟩, Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩⟩
      | zero => exact ⟨I.zero_mem, Submodule.zero_mem _⟩
      | add _ _ _ _ ha hb' =>
        rcases ha with ⟨haI, haS⟩; rcases hb' with ⟨hbI, hbS⟩
        exact ⟨I.add_mem haI hbI, Submodule.add_mem _ haS hbS⟩
      | smul t _ _ ha =>
        rcases ha with ⟨haI, haS⟩
        exact ⟨I.smul_mem t haI, Submodule.smul_mem _ t haS⟩
    rintro ⟨y, hy⟩ _
    have hy' : y ∈ Submodule.span K (b '' S) := hS ▸ hy
    exact (haux y hy').2
  let c : Module.Basis S K I := Module.Basis.mk hli hsp
  have hc_apply : ∀ i : S, (c i : A) = b i.1 := fun i ↦ by simp [c]
  have hc_nat : IsNaturalBasis c := fun i j hij ↦ Subtype.ext (by
    change (c i : A) * (c j : A) = 0
    rw [hc_apply i, hc_apply j]
    exact hb i.1 j.1 fun heq ↦ hij (Subtype.ext heq))
  obtain ⟨e, he⟩ := (isNilpotent_iff_exists_strictlyUpperTriangular c hc_nat).mp hIn
  have hall : ∀ d : ℕ, ∀ i : S, Fintype.card S - (e i).val ≤ d →
      b i.1 ∈ upperAnnihilatingIdeal K A r := by
    intro d
    induction d with
    | zero =>
      intro i hi
      exfalso
      have := (e i).isLt
      omega
    | succ d ih =>
      intro i hi
      have hsq : b i.1 * b i.1 ∈ upperAnnihilatingIdeal K A r := by
        have hmul_eq : b i.1 * b i.1 = ∑ j : S, structureMatrix c i j • b j.1 := by
          have h1 : c i * c i = ∑ j : S, structureMatrix c i j • c j :=
            mul_self_eq_sum_structureMatrix c i
          have h2 := congrArg I.subtype h1
          simp only [map_mul, map_sum, map_smul, Ideal.subtype_apply, hc_apply] at h2
          exact h2
        rw [hmul_eq]
        refine (upperAnnihilatingIdeal K A r).toSubmodule.sum_mem fun j _ ↦ ?_
        by_cases h0 : structureMatrix c i j = 0
        · rw [h0, zero_smul]; exact Submodule.zero_mem _
        · have hlt : e i < e j := he i j h0
          have hj_lt : (e i).val < (e j).val := hlt
          exact (upperAnnihilatingIdeal K A r).smul_mem _ (ih j (by omega))
      have hmem_succ : b i.1 ∈ upperAnnihilatingIdeal K A (r + 1) := by
        rw [← Ideal.mem_toSubmodule, upperAnnihilatingIdeal_eq_span_basis b hb r]
        exact Submodule.subset_span ⟨i.1, hsq, rfl⟩
      rwa [← hstab] at hmem_succ
  change I.toSubmodule ≤ (upperAnnihilatingIdeal K A r).toSubmodule
  rw [hS, Submodule.span_le]
  rintro _ ⟨i, hi, rfl⟩
  exact hall (Fintype.card S - (e ⟨i, hi⟩).val) ⟨i, hi⟩ le_rfl

variable (K A)

/-- **Definition `def:basic_nilrad`**: the basic nilradical of `A`, defined as the supremum of the
upper annihilating series (equivalently, the largest basic nilpotent ideal in finite dimension). -/
noncomputable def basicNilradical : Ideal K A :=
  ⨆ n : ℕ, upperAnnihilatingIdeal K A n

/-- Unfolding characterization of `basicNilradical`. -/
theorem basicNilradical_def :
    basicNilradical K A = ⨆ n : ℕ, upperAnnihilatingIdeal K A n := by
  rw [basicNilradical]

variable {K A}

/-- When the upper annihilating series stabilizes at step `r`, `basicNilradical K A` equals
`upperAnnihilatingIdeal K A r`. -/
theorem basicNilradical_eq_upperAnnihilatingIdeal_of_stabilizes {r : ℕ}
    (hstab : upperAnnihilatingIdeal K A r = upperAnnihilatingIdeal K A (r + 1)) :
    basicNilradical K A = upperAnnihilatingIdeal K A r := by
  rw [basicNilradical_def]
  refine le_antisymm (iSup_le fun m ↦ ?_) (le_iSup (upperAnnihilatingIdeal K A) r)
  by_cases hmr : m ≤ r
  · exact upperAnnihilatingIdeal_mono K A hmr
  · rw [upperAnnihilatingIdeal_eq_of_succ_eq hstab m (by omega)]

/-- In a finite-dimensional evolution algebra, `basicNilradical K A` is a basic ideal relative to
every natural basis `b`. -/
theorem isBasicIdeal_basicNilradical [FiniteDimensional K A] {ι : Type*} (b : Module.Basis ι K A)
    (hb : IsNaturalBasis b) : IsBasicIdeal b (basicNilradical K A) := by
  obtain ⟨r, _, hstab⟩ := exists_upperAnnihilatingIdeal_stabilizes (K := K) (A := A)
  rw [basicNilradical_eq_upperAnnihilatingIdeal_of_stabilizes (hstab (r + 1) (Nat.le_succ r)).symm]
  exact isBasicIdeal_upperAnnihilatingIdeal b hb r

/-- In a finite-dimensional algebra, `basicNilradical K A` is nilpotent. -/
theorem isNilpotent_basicNilradical [FiniteDimensional K A] :
    NonAssocAlgebra.IsNilpotent K (basicNilradical K A) := by
  obtain ⟨r, _, hstab⟩ := exists_upperAnnihilatingIdeal_stabilizes (K := K) (A := A)
  rw [basicNilradical_eq_upperAnnihilatingIdeal_of_stabilizes (hstab (r + 1) (Nat.le_succ r)).symm]
  exact isNilpotent_upperAnnihilatingIdeal r

/-- In a finite-dimensional evolution algebra, every basic nilpotent ideal is contained in
`basicNilradical K A`. -/
theorem le_basicNilradical_of_isBasic_of_isNilpotent [FiniteDimensional K A] {ι : Type*}
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b) {I : Ideal K A} (hIb : IsBasicIdeal b I)
    (hIn : NonAssocAlgebra.IsNilpotent K I) : I ≤ basicNilradical K A := by
  obtain ⟨r, _, hstab⟩ := exists_upperAnnihilatingIdeal_stabilizes (K := K) (A := A)
  have hst : upperAnnihilatingIdeal K A r = upperAnnihilatingIdeal K A (r + 1) :=
    (hstab (r + 1) (Nat.le_succ r)).symm
  rw [basicNilradical_eq_upperAnnihilatingIdeal_of_stabilizes hst]
  exact (prop_upperAnnihilating_largest_basic_nilpotent b hb hst).2.2 I hIb hIn

/-- For any finite-dimensional algebra `A ∈ 𝒯_K`, its basic nilradical equals `ann(A)` and is
strictly contained in `nilradical K A`. -/
theorem basicNilradical_eq_annihilatorIdeal_of_isFamilyT [FiniteDimensional K A]
    (hT : IsFamilyT K A) :
    basicNilradical K A = annihilatorIdeal K A ∧ basicNilradical K A < nilradical K A := by
  obtain ⟨hev, _, hnotnilp, hsq1⟩ := (isFamilyT_iff K A).mp hT
  obtain ⟨ι, b, hb⟩ := hev
  have hsq_not_ann : ¬ squareIdeal K A ≤ annihilatorIdeal K A := by
    intro hle
    have hnil3 : NonAssocAlgebra.IsNilpotent K A :=
      isNilpotent_of_lowerPower_two_mul_eq_zero
        (fun x hx y ↦ by
          rw [lowerPower_two] at hx
          exact ((mem_annihilatorIdeal_iff K A).mp (hle (mem_squareIdeal_iff.mpr hx)) y).1)
        (fun x y hy ↦ by
          rw [lowerPower_two] at hy
          exact ((mem_annihilatorIdeal_iff K A).mp (hle (mem_squareIdeal_iff.mpr hy)) x).2)
    exact hnotnilp hnil3
  have hstab1 : upperAnnihilatingIdeal K A 1 = upperAnnihilatingIdeal K A 2 := by
    refine le_antisymm (upperAnnihilatingIdeal_mono K A (by omega)) ?_
    change (upperAnnihilatingIdeal K A 2).toSubmodule ≤ (upperAnnihilatingIdeal K A 1).toSubmodule
    rw [upperAnnihilatingIdeal_eq_span_basis b hb 1, upperAnnihilatingIdeal_one,
      toSubmodule_annihilatorIdeal, annihilator_eq_span_mul_self_eq_zero K A b hb,
      Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    by_cases hbi0 : b i * b i = 0
    · exact Submodule.subset_span ⟨i, hbi0, rfl⟩
    · exfalso
      have hspan_le : Submodule.span K ({b i * b i} : Set A) ≤ squareSubmodule K A :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (mul_mem_squareSubmodule (b i) (b i)))
      have hsq_eq : Submodule.span K ({b i * b i} : Set A) = squareSubmodule K A :=
        Submodule.eq_of_le_of_finrank_eq hspan_le (by rw [finrank_span_singleton hbi0, hsq1])
      have hle : squareIdeal K A ≤ annihilatorIdeal K A := by
        change (squareIdeal K A).toSubmodule ≤ (annihilatorIdeal K A).toSubmodule
        rw [squareIdeal_def, ← hsq_eq, Submodule.span_le, Set.singleton_subset_iff]
        exact hi
      exact hsq_not_ann hle
  have hbnil : basicNilradical K A = annihilatorIdeal K A := by
    rw [basicNilradical_eq_upperAnnihilatingIdeal_of_stabilizes hstab1, upperAnnihilatingIdeal_one]
  have hle_nil : annihilatorIdeal K A ≤ nilradical K A := by
    have hann_nilp : NonAssocAlgebra.IsNilpotent K (annihilatorIdeal K A) := by
      rw [← upperAnnihilatingIdeal_one]
      exact isNilpotent_upperAnnihilatingIdeal 1
    exact le_nilradical_of_isNilpotent (th_nilrad_dim1 hT) hann_nilp
  have hne_nil : annihilatorIdeal K A ≠ nilradical K A := fun heq ↦
    hsq_not_ann (heq ▸ lem_lem1 hT (isMaximalNilpotentIdeal_nilradical (th_nilrad_dim1 hT)))
  exact ⟨hbnil, hbnil ▸ lt_of_le_of_ne hle_nil hne_nil⟩

/-- For any basic ideal `I` of an evolution algebra, `I²` is a two-sided ideal submodule of `A`. -/
theorem isTwoSidedIdealSubmodule_mulSubmodule_of_isBasicIdeal {ι : Type*}
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b) {I : Ideal K A} (hIb : IsBasicIdeal b I) :
    IsTwoSidedIdealSubmodule K (mulSubmodule K I.toSubmodule I.toSubmodule) := by
  obtain ⟨S, hS⟩ := (isBasicIdeal_iff_eq_span_image b hb I).mp hIb
  have hsq_le_I : mulSubmodule K I.toSubmodule I.toSubmodule ≤ I.toSubmodule := by
    rw [mulSubmodule_le_iff]
    exact fun x hx y _ ↦ I.mul_mem_right hx y
  have hmul_right : ∀ z ∈ I.toSubmodule, ∀ a : A,
      z * a ∈ mulSubmodule K I.toSubmodule I.toSubmodule := by
    intro z hz a
    rw [hb.mul_eq_sum_support]
    refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_
    have hzS : z ∈ Submodule.span K (b '' S) := hS ▸ hz
    have hiS : i ∈ S := (mem_span_image_iff_support_subset b S z).mp hzS hi
    have hbiI : b i ∈ I.toSubmodule := hS ▸ Submodule.subset_span ⟨i, hiS, rfl⟩
    exact mul_mem_mulSubmodule hbiI hbiI
  exact ⟨fun a x hx ↦ hb.comm x a ▸ hmul_right x (hsq_le_I hx) a,
    fun x hx a ↦ hmul_right x (hsq_le_I hx) a⟩

/-- For any finite-dimensional evolution algebra, the square of `basicNilradical K A` is a
two-sided ideal submodule of `A`. -/
theorem basicNilradical_square_isTwoSidedIdeal [FiniteDimensional K A]
    (hev : IsEvolutionAlgebra K A) :
    IsTwoSidedIdealSubmodule K
      (mulSubmodule K (basicNilradical K A).toSubmodule (basicNilradical K A).toSubmodule) := by
  obtain ⟨_, b, hb⟩ := hev
  exact isTwoSidedIdealSubmodule_mulSubmodule_of_isBasicIdeal b hb
    (isBasicIdeal_basicNilradical b hb)

end BasicNilradical

end Papers.arxiv_2507_01935
