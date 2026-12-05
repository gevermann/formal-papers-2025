module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Howes, "Limit profiles and cutoff
   for the Burnside process on Sylow double cosets", arXiv:2511.01058,
   https://arxiv.org/abs/2511.01058, DOI: https://doi.org/10.1007/s10959-026-01488-3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2511_01058.KOneKernel
public import TauCeti.LinearAlgebra.Eigenspace.Semisimple

import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.LinearAlgebra.Dimension.DirectSum

/-!
# Partition Geometry and Eigendecomposition for `k = 1` (`lem:eigendecomp`)

This module establishes the coset-partition identities, eigenvalue ordering (`0 < λ₃ < λ₂ < 1`),
and full right and left eigendecomposition of
the `k = 1` Sylow--Burnside transition matrix for primes `5 ≤ p`.

## Main declarations

In `Papers.arxiv_2511_01058`:
* `kOneCountLarge_mul_prime`, `kOneCount_sum_card_eq_factorial`,
  `kOneEigValThree_eq_mul_countLarge`, `kOneEigValThree_pos`, `kOneEigValThree_lt_kOneEigValTwo`,
  `kOneEigValTwo_lt_one`.
* `card_smallCosetFinset`, `card_smallCosetQuot`, `one_mem_smallFiberFinset`,
  `sum_smallCosetFinset`, `card_smallFiberFinset`, `card_largeFiberFinset`,
  `card_doubleCoset_eq_sq_of_mem_largeFiberFinset`.
* `kOneEigSpaceTwo`, `mem_kOneEigSpaceTwo_iff`, `finrank_kOneEigSpaceTwo`, `kOneEigSpaceZero`,
  `mem_kOneEigSpaceZero_iff_dotProduct`, `finrank_kOneEigSpaceZero`.
* `eigenspace_sylowBurnsideMatrix_k_one`, `eigenspace_sylowBurnsideMatrix_transpose_k_one`,
  `exists_conj_diagonal_sylowBurnsideMatrix_k_one`.

## Source correspondence

`main.tex` (`arXiv:2511.01058`):
* Section 5.1 & Appendix B, `\label{lem:eigendecomp}` / `\label{table:eigens}` (lines 707–723,
  1094–1142): `kOneEigSpaceTwo`, `kOneEigSpaceZero`, `eigenspace_sylowBurnsideMatrix_k_one`,
  `eigenspace_sylowBurnsideMatrix_transpose_k_one`,
  `exists_conj_diagonal_sylowBurnsideMatrix_k_one`.

## Formalization Notes

* `\label{lem:eigendecomp}` / `\label{table:eigens}` require `5 ≤ p` (boundary counterexamples at
  `p = 2, 3` in `kOne_eigendecomp_two_counterexample` and `kOne_eigendecomp_three_counterexample`).
-/

@[expose] public section

open scoped BigOperators Matrix Pointwise

namespace Papers.arxiv_2511_01058

/-! ### 1. Arithmetic, eigenvalue ordering, and `k = 1` coset partition -/

section KOnePartitionAndEigenvalues

variable (p : ℕ)

/-- Exact product `p * n₂ = (p - 1)! - (p - 1)` for every prime `p`. -/
theorem kOneCountLarge_mul_prime [Fact p.Prime] :
    p * kOneCountLarge p = Nat.factorial (p - 1) - (p - 1) := by
  rw [← doubleCosetCount_one_two, doubleCosetCount_one_two_mul]

/-- Total partition cardinality `p * n₁ + p ^ 2 * n₂ = p!` for every prime `p`. -/
theorem kOneCount_sum_card_eq_factorial [hp : Fact p.Prime] :
    p * kOneCountSmall p + p ^ 2 * kOneCountLarge p = Nat.factorial p := by
  have hp1 : 1 ≤ p := hp.out.one_lt.le
  have hle : p - 1 ≤ Nat.factorial (p - 1) := Nat.self_le_factorial (p - 1)
  have hmul := kOneCountLarge_mul_prime p
  calc p * kOneCountSmall p + p ^ 2 * kOneCountLarge p
      = p * (kOneCountSmall p + p * kOneCountLarge p) := by ring
    _ = p * ((p - 1) + (Nat.factorial (p - 1) - (p - 1))) := by rw [kOneCountSmall_def, hmul]
    _ = p * Nat.factorial (p - 1) := by rw [Nat.add_sub_of_le hle]
    _ = Nat.factorial p := by
          conv_rhs => rw [show p = (p - 1) + 1 by omega, Nat.factorial_succ, Nat.sub_add_cancel hp1]

/-- Closed form `λ₃ = (p * (p - 1) * n₂) / p!` for every prime `p`. -/
theorem kOneEigValThree_eq_mul_countLarge [hp : Fact p.Prime] :
    kOneEigValThree p =
      ((p : ℝ) * ((p : ℝ) - 1) * (kOneCountLarge p : ℝ)) / (Nat.factorial p : ℝ) := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hmul : (p : ℝ) * (kOneCountLarge p : ℝ) =
      (Nat.factorial (p - 1) : ℝ) - ((p : ℝ) - 1) := by
    have h := congrArg (Nat.cast : ℕ → ℝ) (kOneCountLarge_mul_prime p)
    have hle : p - 1 ≤ Nat.factorial (p - 1) := Nat.self_le_factorial (p - 1)
    rwa [Nat.cast_mul, Nat.cast_sub hle, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at h
  have hfac1 : (Nat.factorial p : ℝ) = (p : ℝ) * (Nat.factorial (p - 1) : ℝ) := by
    have h : Nat.factorial p = p * Nat.factorial (p - 1) := by
      conv_lhs =>
        rw [show p = (p - 1) + 1 by omega, Nat.factorial_succ, Nat.sub_add_cancel (by omega)]
    exact_mod_cast h
  have hfac2 : (Nat.factorial (p - 1) : ℝ) =
      ((p : ℝ) - 1) * (Nat.factorial (p - 2) : ℝ) := by
    have h : Nat.factorial (p - 1) = (p - 1) * Nat.factorial (p - 2) := by
      conv_lhs =>
        rw [show p - 1 = (p - 2) + 1 by omega, Nat.factorial_succ,
          show p - 2 + 1 = p - 1 by omega]
    have h' := congrArg (Nat.cast : ℕ → ℝ) h
    rwa [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at h'
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    linarith
  have hfac_ne : (Nat.factorial (p - 2) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [kOneEigValThree_def, hfac1,
    show (p : ℝ) * ((p : ℝ) - 1) * (kOneCountLarge p : ℝ) =
      ((p : ℝ) - 1) * ((p : ℝ) * (kOneCountLarge p : ℝ)) by ring, hmul, hfac2]
  field_simp [hp_ne, hp1_ne, hfac_ne]

/-- For primes `5 ≤ p`, `λ₃ > 0`. -/
theorem kOneEigValThree_pos [hp : Fact p.Prime] (hp5 : 5 ≤ p) : 0 < kOneEigValThree p := by
  rw [kOneEigValThree_eq_mul_countLarge]
  have hpR : (5 : ℝ) ≤ p := by exact_mod_cast hp5
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hn2 : (0 : ℝ) < kOneCountLarge p := Nat.cast_pos.mpr (kOneCountLarge_pos p hp5)
  have hfac : (0 : ℝ) < Nat.factorial p := Nat.cast_pos.mpr (Nat.factorial_pos p)
  positivity

/-- For every prime `p`, `λ₃ < λ₂`. -/
theorem kOneEigValThree_lt_kOneEigValTwo [hp : Fact p.Prime] :
    kOneEigValThree p < kOneEigValTwo p := by
  rw [kOneEigValThree_def, kOneEigValTwo_def]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hfac : (0 : ℝ) < Nat.factorial (p - 2) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hpos : 0 < ((p : ℝ) - 1) / ((p : ℝ) * (Nat.factorial (p - 2) : ℝ)) := by positivity
  linarith

/-- For every prime `p`, `λ₂ < 1`. -/
theorem kOneEigValTwo_lt_one [hp : Fact p.Prime] : kOneEigValTwo p < 1 := by
  rw [kOneEigValTwo_def]
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  linarith [one_div_pos.mpr hp0]

private lemma kOneEigVals_injective [hp : Fact p.Prime] (hp5 : 5 ≤ p) :
    Function.Injective ![1, kOneEigValTwo p, kOneEigValThree p, 0] := by
  have h03 : 0 < kOneEigValThree p := kOneEigValThree_pos p hp5
  have h32 : kOneEigValThree p < kOneEigValTwo p := kOneEigValThree_lt_kOneEigValTwo p
  have h21 : kOneEigValTwo p < 1 := kOneEigValTwo_lt_one p
  intro i j hij
  fin_cases i <;> fin_cases j <;> dsimp at hij <;> first | rfl | linarith

end KOnePartitionAndEigenvalues

section KOneCosetPartition

variable {p : ℕ}

private lemma mem_smallCosetFinset_iff_doubleCoset (P : Sylow p (Equiv.Perm (Fin (p * 1))))
    (q : SmallCosetQuot p P) {σ : Equiv.Perm (Fin (p * 1))}
    (hσ : σ ∈ smallCosetFinset q) (τ : Equiv.Perm (Fin (p * 1))) :
    τ ∈ smallCosetFinset q ↔ τ ∈ DoubleCoset.doubleCoset σ (P : Set _) P := by
  let H : Subgroup (Equiv.Perm (Fin (p * 1))) := P
  rw [mem_smallCosetFinset] at hσ ⊢
  change DoubleCoset.mk H H τ = q.1 ↔ τ ∈ DoubleCoset.doubleCoset σ (H : Set _) H
  have hσ' : DoubleCoset.mk H H σ = q.1 := hσ
  rw [← hσ', ← PaperLib.DoubleCoset.quotToDoubleCoset_mk H H σ,
    DoubleCoset.mem_quotToDoubleCoset_iff]

/-- Every small `P`-double coset `q : SmallCosetQuot p P` has cardinality `p`. -/
theorem card_smallCosetFinset (P : Sylow p (Equiv.Perm (Fin (p * 1)))) (q : SmallCosetQuot p P) :
    (smallCosetFinset q).card = p := by
  let H : Subgroup (Equiv.Perm (Fin (p * 1))) := P
  have hsub : (smallCosetFinset q : Set (Equiv.Perm (Fin (p * 1)))) =
      DoubleCoset.quotToDoubleCoset H H q.1 := by
    ext σ
    change σ ∈ smallCosetFinset q ↔ σ ∈ DoubleCoset.quotToDoubleCoset H H q.1
    rw [mem_smallCosetFinset, DoubleCoset.mem_quotToDoubleCoset_iff]
  have hcard : (smallCosetFinset q).card =
      Nat.card (smallCosetFinset q : Set (Equiv.Perm (Fin (p * 1)))) := by
    rw [← Fintype.card_coe (smallCosetFinset q), ← Nat.card_eq_fintype_card]
    rfl
  rw [hcard, hsub]
  exact q.2

/-- Total number of small double cosets `Fintype.card (SmallCosetQuot p P) = n₁ = p - 1`. -/
theorem card_smallCosetQuot [Fact p.Prime] (P : Sylow p (Equiv.Perm (Fin (p * 1)))) :
    Fintype.card (SmallCosetQuot p P) = kOneCountSmall p := by
  rw [← Nat.card_eq_fintype_card]
  exact (sylow_doubleCosetCount_one_one p P).symm ▸ (by
    rw [doubleCosetCountFor_def, pow_one]; rfl)

/-- Every permutation in `smallCosetFinset q` lies in `smallFiberFinset P`. -/
theorem mem_smallFiberFinset_of_mem_smallCosetFinset (P : Sylow p (Equiv.Perm (Fin (p * 1))))
    {q : SmallCosetQuot p P} {σ : Equiv.Perm (Fin (p * 1))}
    (hσ : σ ∈ smallCosetFinset q) : σ ∈ smallFiberFinset P := by
  let H : Subgroup (Equiv.Perm (Fin (p * 1))) := P
  rw [mem_smallFiberFinset]
  rw [mem_smallCosetFinset] at hσ
  have hσ' : DoubleCoset.mk H H σ = q.1 := hσ
  have hd : DoubleCoset.doubleCoset σ (H : Set _) H =
      DoubleCoset.quotToDoubleCoset H H q.1 := by
    rw [← PaperLib.DoubleCoset.quotToDoubleCoset_mk H H σ, hσ']
  exact hd ▸ q.2

/-- The identity permutation always belongs to `smallFiberFinset P`. -/
theorem one_mem_smallFiberFinset [hp : Fact p.Prime] (P : Sylow p (Equiv.Perm (Fin (p * 1)))) :
    (1 : Equiv.Perm (Fin (p * 1))) ∈ smallFiberFinset P := by
  rw [mem_smallFiberFinset]
  have hd : DoubleCoset.doubleCoset (1 : Equiv.Perm (Fin (p * 1))) (P : Set _) P =
      (P : Set _) := by
    ext x
    rw [DoubleCoset.mem_doubleCoset]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact (P : Subgroup (Equiv.Perm (Fin (p * 1)))).mul_mem ha hb
    · intro hx
      exact ⟨x, hx, 1, P.one_mem, by group⟩
  rw [hd]
  have hP := P.card_eq_multiplicity
  rw [Nat.card_perm, Nat.card_fin,
    Nat.factorization_def (Nat.factorial (p * 1)) hp.out, ← Nat.padicValNat_def,
    padicValNat_factorial_mul_of_lt p 1 hp.out.one_lt, pow_one] at hP
  exact (show Nat.card ↥(P : Set (Equiv.Perm (Fin (p * 1)))) =
    Nat.card ↥(P : Subgroup (Equiv.Perm (Fin (p * 1)))) from rfl) ▸ hP

private def smallCosetOf (P : Sylow p (Equiv.Perm (Fin (p * 1))))
    (σ : Equiv.Perm (Fin (p * 1))) (hσ : σ ∈ smallFiberFinset P) : SmallCosetQuot p P :=
  ⟨DoubleCoset.mk (P : Subgroup _) (P : Subgroup _) σ, by
    let H : Subgroup (Equiv.Perm (Fin (p * 1))) := P
    change Nat.card (DoubleCoset.quotToDoubleCoset H H (DoubleCoset.mk H H σ)) = p
    rw [PaperLib.DoubleCoset.quotToDoubleCoset_mk]
    exact (mem_smallFiberFinset P σ).mp hσ⟩

private lemma mem_smallCosetFinset_smallCosetOf (P : Sylow p (Equiv.Perm (Fin (p * 1))))
    {σ : Equiv.Perm (Fin (p * 1))} (hσ : σ ∈ smallFiberFinset P) :
    σ ∈ smallCosetFinset (smallCosetOf P σ hσ) := by
  rw [mem_smallCosetFinset]
  rfl

private lemma eq_of_mem_smallCosetFinset {P : Sylow p (Equiv.Perm (Fin (p * 1)))}
    {q₁ q₂ : SmallCosetQuot p P} {σ : Equiv.Perm (Fin (p * 1))}
    (h1 : σ ∈ smallCosetFinset q₁) (h2 : σ ∈ smallCosetFinset q₂) : q₁ = q₂ := by
  rw [mem_smallCosetFinset] at h1 h2
  exact Subtype.ext (h1.symm.trans h2)

/-- Partitioning a sum over `smallFiberFinset P` by small double cosets `q : SmallCosetQuot p P`.
-/
theorem sum_smallCosetFinset [Fact p.Prime] {M : Type*} [AddCommMonoid M]
    (P : Sylow p (Equiv.Perm (Fin (p * 1)))) (f : Equiv.Perm (Fin (p * 1)) → M) :
    ∑ σ ∈ smallFiberFinset P, f σ =
      ∑ q : SmallCosetQuot p P, ∑ σ ∈ smallCosetFinset q, f σ := by
  classical
  let g : Equiv.Perm (Fin (p * 1)) → SmallCosetQuot p P := fun σ ↦
    if h : σ ∈ smallFiberFinset P then smallCosetOf P σ h else
      smallCosetOf P 1 (one_mem_smallFiberFinset P)
  have hmaps : ∀ σ ∈ smallFiberFinset P, g σ ∈ (Finset.univ : Finset (SmallCosetQuot p P)) :=
    fun _ _ ↦ Finset.mem_univ _
  rw [← Finset.sum_fiberwise_of_maps_to hmaps f]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext σ
  simp only [Finset.mem_filter, mem_smallCosetFinset]
  constructor
  · rintro ⟨hσ, hgq⟩
    simp only [g, dite_eq_left hσ] at hgq
    exact congrArg Subtype.val hgq
  · intro hσ
    have hsm := mem_smallFiberFinset_of_mem_smallCosetFinset P ((mem_smallCosetFinset q σ).mpr hσ)
    refine ⟨hsm, ?_⟩
    simp only [g, dite_eq_left hsm]
    exact Subtype.ext hσ

/-- Small fiber `A` has cardinality `p * n₁`. -/
theorem card_smallFiberFinset [Fact p.Prime] (P : Sylow p (Equiv.Perm (Fin (p * 1)))) :
    (smallFiberFinset P).card = p * kOneCountSmall p := by
  have h := sum_smallCosetFinset P (fun _ ↦ (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
  have h' : (smallFiberFinset P).card = ∑ _q : SmallCosetQuot p P, p := by
    rw [h]
    exact Finset.sum_congr rfl fun q _ ↦ card_smallCosetFinset P q
  rw [h', Finset.sum_const, Finset.card_univ, card_smallCosetQuot, smul_eq_mul, mul_comm]

/-- Large fiber `B = S_p \ A` has cardinality `p ^ 2 * n₂`. -/
theorem card_largeFiberFinset [Fact p.Prime] (P : Sylow p (Equiv.Perm (Fin (p * 1)))) :
    (largeFiberFinset P).card = p ^ 2 * kOneCountLarge p := by
  have hsum : (smallFiberFinset P).card + (largeFiberFinset P).card = Nat.factorial p := by
    have hc := Finset.card_add_card_compl (smallFiberFinset P)
    change (smallFiberFinset P).card + (largeFiberFinset P).card =
      Fintype.card (Equiv.Perm (Fin (p * 1))) at hc
    simpa [Fintype.card_perm, Fintype.card_fin] using hc
  have hsm := card_smallFiberFinset P
  have hfac := kOneCount_sum_card_eq_factorial p
  omega

/-- Every permutation in `largeFiberFinset P` has double-coset size `p ^ 2`. -/
theorem card_doubleCoset_eq_sq_of_mem_largeFiberFinset [Fact p.Prime]
    (P : Sylow p (Equiv.Perm (Fin (p * 1)))) {σ : Equiv.Perm (Fin (p * 1))}
    (hσ : σ ∈ largeFiberFinset P) :
    Nat.card (DoubleCoset.doubleCoset σ (P : Set _) P) = p ^ 2 := by
  have hne : Nat.card (DoubleCoset.doubleCoset σ (P : Set _) P) ≠ p :=
    (mem_largeFiberFinset P σ).mp hσ
  exact (card_doubleCoset_k_one_eq_or p P σ).2.resolve_left hne

end KOneCosetPartition

/-! ### 2. Right and left eigenspaces (`lem:eigendecomp` and `table:eigens`, `5 ≤ p`) -/

section KOneEigenspaces

variable {p : ℕ}

/-- Subspace `W₂` (`\label{table:eigens}`, row 2): functions supported on `A`, constant on each
small double coset `smallCosetFinset q`, and having total sum `0` across small double cosets. -/
noncomputable def kOneEigSpaceTwo (P : Sylow p (Equiv.Perm (Fin (p * 1)))) :
    Submodule ℝ (Equiv.Perm (Fin (p * 1)) → ℝ) where
  carrier := { ψ | (∀ σ ∈ largeFiberFinset P, ψ σ = 0) ∧
    (∀ q : SmallCosetQuot p P, ∀ σ ∈ smallCosetFinset q, ∀ τ ∈ smallCosetFinset q, ψ σ = ψ τ) ∧
    ∑ σ ∈ smallFiberFinset P, ψ σ = 0 }
  zero_mem' := ⟨fun _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl, Finset.sum_const_zero⟩
  add_mem' {u v} hu hv := ⟨fun σ hσ ↦ by simp [hu.1 σ hσ, hv.1 σ hσ],
    fun q σ hσ τ hτ ↦ by simp [hu.2.1 q σ hσ τ hτ, hv.2.1 q σ hσ τ hτ],
    by simp only [Pi.add_apply, Finset.sum_add_distrib, hu.2.2, hv.2.2, add_zero]⟩
  smul_mem' c {u} hu := ⟨fun σ hσ ↦ by simp [hu.1 σ hσ],
    fun q σ hσ τ hτ ↦ by simp [hu.2.1 q σ hσ τ hτ],
    by simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hu.2.2, mul_zero]⟩

/-- Table 1 characterization of `kOneEigSpaceTwo P`: functions of the form
`∑ q, c q • 1_{P q P}` with `∑ q, c q = 0`. -/
theorem mem_kOneEigSpaceTwo_iff [hp : Fact p.Prime] (P : Sylow p (Equiv.Perm (Fin (p * 1))))
    (ψ : Equiv.Perm (Fin (p * 1)) → ℝ) :
    ψ ∈ kOneEigSpaceTwo P ↔
      ∃ c : SmallCosetQuot p P → ℝ, (∑ q, c q = 0) ∧
        ψ = fun σ ↦ ∑ q : SmallCosetQuot p P, if σ ∈ smallCosetFinset q then c q else 0 := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  constructor
  · rintro ⟨hB, hconst, hsum⟩
    have hne (q : SmallCosetQuot p P) : (smallCosetFinset q).Nonempty :=
      Finset.card_pos.mp (by rw [card_smallCosetFinset]; exact hp.out.pos)
    let c : SmallCosetQuot p P → ℝ := fun q ↦ ψ (hne q).choose
    refine ⟨c, ?_, ?_⟩
    · have hsum' : ∑ σ ∈ smallFiberFinset P, ψ σ = ∑ q : SmallCosetQuot p P, (p : ℝ) * c q := by
        rw [sum_smallCosetFinset]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        have hq : ∑ σ ∈ smallCosetFinset q, ψ σ = ∑ _σ ∈ smallCosetFinset q, c q :=
          Finset.sum_congr rfl fun σ hσ ↦ hconst q σ hσ (hne q).choose (hne q).choose_spec
        rw [hq, Finset.sum_const, card_smallCosetFinset, nsmul_eq_mul]
      rw [hsum', ← Finset.mul_sum, mul_eq_zero] at hsum
      exact hsum.resolve_left hp_ne
    · ext σ
      by_cases hσ : σ ∈ smallFiberFinset P
      · let q₀ := smallCosetOf P σ hσ
        have hσq : σ ∈ smallCosetFinset q₀ := mem_smallCosetFinset_smallCosetOf P hσ
        rw [Finset.sum_eq_single q₀]
        · rw [ite_eq_left hσq]
          exact hconst q₀ σ hσq (hne q₀).choose (hne q₀).choose_spec
        · intro q _ hne_q
          exact ite_eq_right fun hmem ↦ hne_q (eq_of_mem_smallCosetFinset hmem hσq)
        · intro hn; exact absurd (Finset.mem_univ q₀) hn
      · have hσB : σ ∈ largeFiberFinset P := by rw [largeFiberFinset_def]; simpa using hσ
        rw [hB σ hσB]
        symm
        exact Finset.sum_eq_zero fun q _ ↦ ite_eq_right fun hq ↦
          hσ (mem_smallFiberFinset_of_mem_smallCosetFinset P hq)
  · rintro ⟨c, hsumc, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · intro σ hσ
      have hnot : σ ∉ smallFiberFinset P := by rw [largeFiberFinset_def] at hσ; simpa using hσ
      exact Finset.sum_eq_zero fun q _ ↦ ite_eq_right fun hq ↦
        hnot (mem_smallFiberFinset_of_mem_smallCosetFinset P hq)
    · intro q σ hσ τ hτ
      have hval (ρ : Equiv.Perm (Fin (p * 1))) (hρ : ρ ∈ smallCosetFinset q) :
          (∑ q' : SmallCosetQuot p P, if ρ ∈ smallCosetFinset q' then c q' else 0) = c q := by
        rw [Finset.sum_eq_single q (fun q' _ hne_q' ↦ ite_eq_right fun hm ↦
          hne_q' (eq_of_mem_smallCosetFinset hm hρ)) (fun hn ↦ absurd (Finset.mem_univ q) hn)]
        exact ite_eq_left hρ
      dsimp only
      rw [hval σ hσ, hval τ hτ]
    · rw [sum_smallCosetFinset]
      have hinner (q : SmallCosetQuot p P) :
          ∑ σ ∈ smallCosetFinset q,
              (∑ q' : SmallCosetQuot p P, if σ ∈ smallCosetFinset q' then c q' else 0) =
            (p : ℝ) * c q := by
        have hcon : ∑ σ ∈ smallCosetFinset q,
            (∑ q' : SmallCosetQuot p P, if σ ∈ smallCosetFinset q' then c q' else 0) =
            ∑ _σ ∈ smallCosetFinset q, c q := by
          refine Finset.sum_congr rfl fun σ hσ ↦ ?_
          rw [Finset.sum_eq_single q (fun q' _ hne_q' ↦ ite_eq_right fun hm ↦
            hne_q' (eq_of_mem_smallCosetFinset hm hσ)) (fun hn ↦ absurd (Finset.mem_univ q) hn)]
          exact ite_eq_left hσ
        rw [hcon, Finset.sum_const, card_smallCosetFinset, nsmul_eq_mul]
      rw [Finset.sum_congr rfl fun q _ ↦ hinner q, ← Finset.mul_sum, hsumc, mul_zero]

private noncomputable def smallCosetLiftLinear (P : Sylow p (Equiv.Perm (Fin (p * 1)))) :
    (SmallCosetQuot p P → ℝ) →ₗ[ℝ] (Equiv.Perm (Fin (p * 1)) → ℝ) where
  toFun c σ := ∑ q : SmallCosetQuot p P, if σ ∈ smallCosetFinset q then c q else 0
  map_add' c₁ c₂ := funext fun σ ↦ by
    dsimp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    split_ifs <;> simp
  map_smul' a c := funext fun σ ↦ by
    dsimp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    split_ifs <;> simp

/-- Dimension of `kOneEigSpaceTwo P`: `finrank = n₁ - 1 = p - 2`. -/
theorem finrank_kOneEigSpaceTwo [hp : Fact p.Prime] (P : Sylow p (Equiv.Perm (Fin (p * 1)))) :
    Module.finrank ℝ (kOneEigSpaceTwo P) = kOneCountSmall p - 1 := by
  classical
  let sumLin : (SmallCosetQuot p P → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun c ↦ ∑ q, c q
      map_add' := fun _ _ ↦ Finset.sum_add_distrib
      map_smul' := fun _ _ ↦ (Finset.mul_sum _ _ _).symm }
  have hmap_eq : Submodule.map (smallCosetLiftLinear P) (LinearMap.ker sumLin) =
      kOneEigSpaceTwo P := by
    ext ψ
    rw [Submodule.mem_map, mem_kOneEigSpaceTwo_iff]
    constructor <;> rintro ⟨c, hc, rfl⟩ <;> exact ⟨c, hc, rfl⟩
  have hinj : Function.Injective (smallCosetLiftLinear P) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    ext q
    obtain ⟨σ, hσ⟩ : (smallCosetFinset q).Nonempty :=
      Finset.card_pos.mp (by rw [card_smallCosetFinset]; exact hp.out.pos)
    have h0 := congrFun hc σ
    simp only [smallCosetLiftLinear, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h0
    rw [Finset.sum_eq_single q (fun q' _ hne_q' ↦ ite_eq_right fun hm ↦
      hne_q' (eq_of_mem_smallCosetFinset hm hσ)) (fun hn ↦ absurd (Finset.mem_univ q) hn),
      ite_eq_left hσ] at h0
    exact h0
  let q₀ := smallCosetOf P 1 (one_mem_smallFiberFinset P)
  have hrng : LinearMap.range sumLin = ⊤ := by
    rw [eq_top_iff]
    intro r _
    refine ⟨fun q ↦ if q = q₀ then r else 0, ?_⟩
    simp [sumLin]
  have hker_dim : Module.finrank ℝ (LinearMap.ker sumLin) = kOneCountSmall p - 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker sumLin
    rw [hrng, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
      card_smallCosetQuot] at hrn
    omega
  rw [← hmap_eq, ← (Submodule.equivMapOfInjective (smallCosetLiftLinear P) hinj
    (LinearMap.ker sumLin)).finrank_eq, hker_dim]

/-- Subspace `W₄` (`\label{table:eigens}`, row 4): functions orthogonal to `1_B` and to
`1_{P q P}` for every small double coset `q : SmallCosetQuot p P`. -/
noncomputable def kOneEigSpaceZero (P : Sylow p (Equiv.Perm (Fin (p * 1)))) :
    Submodule ℝ (Equiv.Perm (Fin (p * 1)) → ℝ) where
  carrier := { ψ | (∀ q : SmallCosetQuot p P, ∑ σ ∈ smallCosetFinset q, ψ σ = 0) ∧
    ∑ σ ∈ largeFiberFinset P, ψ σ = 0 }
  zero_mem' := ⟨fun _ ↦ Finset.sum_const_zero, Finset.sum_const_zero⟩
  add_mem' {u v} hu hv :=
    ⟨fun q ↦ by simp only [Pi.add_apply, Finset.sum_add_distrib, hu.1 q, hv.1 q, add_zero],
      by simp only [Pi.add_apply, Finset.sum_add_distrib, hu.2, hv.2, add_zero]⟩
  smul_mem' c {u} hu :=
    ⟨fun q ↦ by simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hu.1 q, mul_zero],
      by simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hu.2, mul_zero]⟩

/-- Dot-product orthogonality characterization of `kOneEigSpaceZero P`. -/
theorem mem_kOneEigSpaceZero_iff_dotProduct (P : Sylow p (Equiv.Perm (Fin (p * 1))))
    (ψ : Equiv.Perm (Fin (p * 1)) → ℝ) :
    ψ ∈ kOneEigSpaceZero P ↔
      (∀ q : SmallCosetQuot p P,
        (fun σ ↦ if σ ∈ smallCosetFinset q then (1 : ℝ) else 0) ⬝ᵥ ψ = 0) ∧
      (fun σ ↦ if σ ∈ largeFiberFinset P then (1 : ℝ) else 0) ⬝ᵥ ψ = 0 := by
  have hsum (S : Finset (Equiv.Perm (Fin (p * 1)))) :
      (fun σ ↦ if σ ∈ S then (1 : ℝ) else 0) ⬝ᵥ ψ = ∑ σ ∈ S, ψ σ := by
    rw [dotProduct]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
  simp only [hsum]
  rfl

private noncomputable def smallCosetFiberSumLinear (P : Sylow p (Equiv.Perm (Fin (p * 1)))) :
    (Equiv.Perm (Fin (p * 1)) → ℝ) →ₗ[ℝ] (SmallCosetQuot p P → ℝ) × ℝ where
  toFun v := (fun q ↦ ∑ σ ∈ smallCosetFinset q, v σ, ∑ σ ∈ largeFiberFinset P, v σ)
  map_add' u v := Prod.ext (funext fun q ↦ by simp [Finset.sum_add_distrib])
    (by simp [Finset.sum_add_distrib])
  map_smul' c v := Prod.ext (funext fun q ↦ by simp [Finset.mul_sum]) (by simp [Finset.mul_sum])

/-- Dimension of `kOneEigSpaceZero P` when `5 ≤ p`: `finrank = p! - n₁ - 1`. -/
theorem finrank_kOneEigSpaceZero [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (P : Sylow p (Equiv.Perm (Fin (p * 1)))) :
    Module.finrank ℝ (kOneEigSpaceZero P) = Nat.factorial p - kOneCountSmall p - 1 := by
  have hker_eq : LinearMap.ker (smallCosetFiberSumLinear P) = kOneEigSpaceZero P := by
    ext v
    simp only [LinearMap.mem_ker, smallCosetFiberSumLinear, LinearMap.coe_mk, AddHom.coe_mk,
      Prod.ext_iff, funext_iff, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply]
    rfl
  have hBne : (largeFiberFinset P).Nonempty := by
    refine Finset.card_pos.mp ?_
    rw [card_largeFiberFinset]
    exact mul_pos (pow_pos hp.out.pos 2) (kOneCountLarge_pos p hp5)
  have hrng : LinearMap.range (smallCosetFiberSumLinear P) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨c, d⟩ _
    let v : Equiv.Perm (Fin (p * 1)) → ℝ := fun σ ↦
      if h : σ ∈ smallFiberFinset P then c (smallCosetOf P σ h) / (p : ℝ)
      else d / ((largeFiberFinset P).card : ℝ)
    refine ⟨v, Prod.ext (funext fun q ↦ ?_) ?_⟩
    · have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
      have hcon : ∑ σ ∈ smallCosetFinset q, v σ = ∑ _σ ∈ smallCosetFinset q, c q / (p : ℝ) := by
        refine Finset.sum_congr rfl fun σ hσ ↦ ?_
        have hsm := mem_smallFiberFinset_of_mem_smallCosetFinset P hσ
        dsimp only [v]
        rw [dite_eq_left hsm,
          show smallCosetOf P σ hsm = q from Subtype.ext ((mem_smallCosetFinset q σ).mp hσ)]
      dsimp only [smallCosetFiberSumLinear, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hcon, Finset.sum_const, card_smallCosetFinset, nsmul_eq_mul]
      field_simp [hp_ne]
    · have hB_ne : ((largeFiberFinset P).card : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hBne)
      have hcon : ∑ σ ∈ largeFiberFinset P, v σ =
          ∑ _σ ∈ largeFiberFinset P, d / ((largeFiberFinset P).card : ℝ) := by
        refine Finset.sum_congr rfl fun σ hσ ↦ ?_
        have hnot : σ ∉ smallFiberFinset P := by rw [largeFiberFinset_def] at hσ; simpa using hσ
        dsimp only [v]
        exact dite_eq_right hnot
      dsimp only [smallCosetFiberSumLinear, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hcon, Finset.sum_const, nsmul_eq_mul]
      field_simp [hB_ne]
  have hrn := LinearMap.finrank_range_add_finrank_ker (smallCosetFiberSumLinear P)
  rw [hrng, finrank_top, Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
    card_smallCosetQuot, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
    Fintype.card_perm, Fintype.card_fin, hker_eq,
    show (p * 1).factorial = p.factorial by rw [mul_one]] at hrn
  omega

private lemma kOneEigSpaceOne_le (P : Sylow p (Equiv.Perm (Fin (p * 1)))) :
    ℝ ∙ (fun _ : Equiv.Perm (Fin (p * 1)) ↦ (1 : ℝ)) ≤
      Module.End.eigenspace (Matrix.toLin' (sylowBurnsideMatrix p 1 (P : Subgroup _))) 1 := by
  rw [Submodule.span_singleton_le_iff_mem, Module.End.mem_eigenspace_iff]
  ext σ
  have hrow := (isStochasticMatrix_sylowBurnsideMatrix p 1 (P : Subgroup _)).row_sum σ
  rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, one_mul]
  change (∑ τ : Equiv.Perm (Fin (p * 1)), sylowBurnsideMatrix p 1 (P : Subgroup _) σ τ * 1) = 1
  simp_rw [mul_one]
  exact hrow

private lemma kOneEigSpaceTwo_le [hp : Fact p.Prime] (P : Sylow p (Equiv.Perm (Fin (p * 1)))) :
    kOneEigSpaceTwo P ≤
      Module.End.eigenspace (Matrix.toLin' (sylowBurnsideMatrix p 1 (P : Subgroup _)))
        (kOneEigValTwo p) := by
  classical
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  intro ψ hψ
  rw [Module.End.mem_eigenspace_iff]
  obtain ⟨c, hsumc, rfl⟩ := (mem_kOneEigSpaceTwo_iff P ψ).mp hψ
  let M := sylowBurnsideMatrix p 1 (P : Subgroup _)
  let lift : Equiv.Perm (Fin (p * 1)) → ℝ :=
    fun τ ↦ ∑ q : SmallCosetQuot p P, if τ ∈ smallCosetFinset q then c q else 0
  have hsplit (σ : Equiv.Perm (Fin (p * 1))) :
      (Matrix.toLin' M lift) σ =
        ∑ q : SmallCosetQuot p P, ∑ τ ∈ smallCosetFinset q, M σ τ * c q := by
    rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      ← Finset.sum_add_sum_compl (smallFiberFinset P)]
    have hB : ∑ τ ∈ (smallFiberFinset P)ᶜ, M σ τ * lift τ = 0 :=
      Finset.sum_eq_zero fun τ hτ ↦ by
        have hnot : τ ∉ smallFiberFinset P := Finset.mem_compl.mp hτ
        have hlift0 : lift τ = 0 := Finset.sum_eq_zero fun q _ ↦
          ite_eq_right fun hq ↦ hnot (mem_smallFiberFinset_of_mem_smallCosetFinset P hq)
        rw [hlift0, mul_zero]
    rw [hB, add_zero, sum_smallCosetFinset P (fun τ ↦ M σ τ * lift τ)]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun τ hτ ↦ ?_
    have hlift : lift τ = c q := by
      dsimp only [lift]
      rw [Finset.sum_eq_single q (fun q' _ hne_q' ↦ ite_eq_right fun hm ↦
        hne_q' (eq_of_mem_smallCosetFinset hm hτ)) (fun hn ↦ absurd (Finset.mem_univ q) hn),
        ite_eq_left hτ]
    rw [hlift]
  ext σ
  change (Matrix.toLin' M lift) σ =
    (kOneEigValTwo p • (fun ρ ↦ ∑ q : SmallCosetQuot p P,
      if ρ ∈ smallCosetFinset q then c q else 0)) σ
  rw [hsplit σ, Pi.smul_apply, smul_eq_mul, kOneEigValTwo_def]
  rcases (card_doubleCoset_k_one_eq_or p P σ).2 with hcard | hcard
  · have hσ : σ ∈ smallFiberFinset P := (mem_smallFiberFinset P σ).mpr hcard
    let q₀ := smallCosetOf P σ hσ
    have hσq₀ : σ ∈ smallCosetFinset q₀ := mem_smallCosetFinset_smallCosetOf P hσ
    have hsum_q (q : SmallCosetQuot p P) :
        ∑ τ ∈ smallCosetFinset q, M σ τ * c q =
          (if q = q₀ then ((p : ℝ) - 1) / (p : ℝ) + 1 / (Nat.factorial p : ℝ)
            else 1 / (Nat.factorial p : ℝ)) * c q := by
      by_cases hq : q = q₀
      · subst hq
        rw [ite_eq_left rfl]
        have hcon : ∑ τ ∈ smallCosetFinset q₀, M σ τ * c q₀ =
            ∑ _τ ∈ smallCosetFinset q₀,
              (((p : ℝ) - 1) / (p : ℝ) ^ 2 + 1 / ((p : ℝ) * (Nat.factorial p : ℝ))) * c q₀ :=
          Finset.sum_congr rfl fun τ hτ ↦ by
            dsimp only [M]
            rw [sylowBurnsideMatrix_k_one_of_mem p P hcard
              ((mem_smallCosetFinset_iff_doubleCoset P q₀ hσq₀ τ).mp hτ)]
        rw [hcon, Finset.sum_const, card_smallCosetFinset, nsmul_eq_mul, ← mul_assoc]
        congr 1; field_simp [hp_ne]
      · rw [ite_eq_right hq]
        have hcon : ∑ τ ∈ smallCosetFinset q, M σ τ * c q =
            ∑ _τ ∈ smallCosetFinset q, (1 / ((p : ℝ) * (Nat.factorial p : ℝ))) * c q :=
          Finset.sum_congr rfl fun τ hτ ↦ by
            have hnot : τ ∉ DoubleCoset.doubleCoset σ (P : Set _) P := fun hm ↦
              hq (eq_of_mem_smallCosetFinset hτ
                ((mem_smallCosetFinset_iff_doubleCoset P q₀ hσq₀ τ).mpr hm))
            dsimp only [M]
            rw [sylowBurnsideMatrix_k_one_of_notMem p P hcard hnot]
        rw [hcon, Finset.sum_const, card_smallCosetFinset, nsmul_eq_mul, ← mul_assoc]
        congr 1; field_simp [hp_ne]
    rw [Finset.sum_congr rfl fun q _ ↦ hsum_q q]
    have hsplit_sum :
        (∑ q : SmallCosetQuot p P,
          (if q = q₀ then ((p : ℝ) - 1) / (p : ℝ) + 1 / (Nat.factorial p : ℝ)
            else 1 / (Nat.factorial p : ℝ)) * c q) =
        (((p : ℝ) - 1) / (p : ℝ)) * c q₀ +
          (1 / (Nat.factorial p : ℝ)) * ∑ q : SmallCosetQuot p P, c q := by
      have hterm (q : SmallCosetQuot p P) :
          (if q = q₀ then ((p : ℝ) - 1) / (p : ℝ) + 1 / (Nat.factorial p : ℝ)
            else 1 / (Nat.factorial p : ℝ)) * c q =
          (if q = q₀ then (((p : ℝ) - 1) / (p : ℝ)) * c q₀ else 0) +
            (1 / (Nat.factorial p : ℝ)) * c q := by
        split_ifs with hq <;> [subst hq; skip] <;> ring
      rw [Finset.sum_congr rfl fun q _ ↦ hterm q, Finset.sum_add_distrib, Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_univ q₀), ← Finset.mul_sum]
    have hliftσ :
        (∑ q : SmallCosetQuot p P, if σ ∈ smallCosetFinset q then c q else 0) = c q₀ := by
      rw [Finset.sum_eq_single q₀ (fun q' _ hne_q' ↦ ite_eq_right fun hm ↦
        hne_q' (eq_of_mem_smallCosetFinset hm hσq₀)) (fun hn ↦ absurd (Finset.mem_univ q₀) hn),
        ite_eq_left hσq₀]
    rw [hsplit_sum, hsumc, mul_zero, add_zero, hliftσ]
    field_simp [hp_ne]
  · have hσ : σ ∉ smallFiberFinset P := by
      rw [mem_smallFiberFinset, hcard]; exact ne_of_gt (by nlinarith [hp.out.one_lt])
    have hlift0 :
        (∑ q : SmallCosetQuot p P, if σ ∈ smallCosetFinset q then c q else 0) = 0 :=
      Finset.sum_eq_zero fun q _ ↦
        ite_eq_right fun hq ↦ hσ (mem_smallFiberFinset_of_mem_smallCosetFinset P hq)
    rw [hlift0, mul_zero]
    have hsum_q (q : SmallCosetQuot p P) :
        ∑ τ ∈ smallCosetFinset q, M σ τ * c q = ((p : ℝ) / (Nat.factorial p : ℝ)) * c q := by
      have hcon : ∑ τ ∈ smallCosetFinset q, M σ τ * c q =
          ∑ _τ ∈ smallCosetFinset q, (1 / (Nat.factorial p : ℝ)) * c q :=
        Finset.sum_congr rfl fun τ _ ↦ by
          dsimp only [M]
          rw [sylowBurnsideMatrix_k_one_of_card_eq_sq p P hcard τ]
      rw [hcon, Finset.sum_const, card_smallCosetFinset, nsmul_eq_mul, ← mul_assoc]; ring
    rw [Finset.sum_congr rfl fun q _ ↦ hsum_q q, ← Finset.mul_sum, hsumc, mul_zero]

private lemma kOneEigSpaceThree_le [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (P : Sylow p (Equiv.Perm (Fin (p * 1)))) :
    ℝ ∙ kOneRightVecThree P ≤
      Module.End.eigenspace (Matrix.toLin' (sylowBurnsideMatrix p 1 (P : Subgroup _)))
        (kOneEigValThree p) := by
  classical
  rw [Submodule.span_singleton_le_iff_mem, Module.End.mem_eigenspace_iff]
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hn1_ne : (kOneCountSmall p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (kOneCountSmall_pos p).ne'
  have hn2_ne : (kOneCountLarge p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (kOneCountLarge_pos p hp5).ne'
  have hfac_ne : (Nat.factorial p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  have hmul3 := kOneEigValThree_eq_mul_countLarge p
  have hn1_val : (kOneCountSmall p : ℝ) = (p : ℝ) - 1 := by
    rw [kOneCountSmall_def, Nat.cast_sub hp.out.one_lt.le, Nat.cast_one]
  let M := sylowBurnsideMatrix p 1 (P : Subgroup _)
  ext σ
  rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
    ← Finset.sum_add_sum_compl (smallFiberFinset P)]
  change (∑ τ ∈ smallFiberFinset P, M σ τ * kOneRightVecThree P τ) +
      (∑ τ ∈ largeFiberFinset P, M σ τ * kOneRightVecThree P τ) = _
  have hBsum (τ : Equiv.Perm (Fin (p * 1))) (hτ : τ ∈ largeFiberFinset P) :
      kOneRightVecThree P τ = -(1 / (kOneCountLarge p : ℝ)) := by
    have hnot : τ ∉ smallFiberFinset P := by rw [largeFiberFinset_def] at hτ; simpa using hτ
    rw [kOneRightVecThree_def]
    simp [hnot, hτ]
  have hAsum (τ : Equiv.Perm (Fin (p * 1))) (hτ : τ ∈ smallFiberFinset P) :
      kOneRightVecThree P τ = 1 / (kOneCountSmall p : ℝ) := by
    have hnot : τ ∉ largeFiberFinset P := by rw [largeFiberFinset_def]; simpa using hτ
    rw [kOneRightVecThree_def]
    simp [hτ, hnot]
  have hsum1 : ∑ τ ∈ smallFiberFinset P, M σ τ * kOneRightVecThree P τ =
      (∑ τ ∈ smallFiberFinset P, M σ τ) * (1 / (kOneCountSmall p : ℝ)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun τ hτ ↦ by rw [hAsum τ hτ]
  have hsum2 : ∑ τ ∈ largeFiberFinset P, M σ τ * kOneRightVecThree P τ =
      (∑ τ ∈ largeFiberFinset P, M σ τ) * (-(1 / (kOneCountLarge p : ℝ))) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun τ hτ ↦ by rw [hBsum τ hτ]
  rw [hsum1, hsum2]
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := by rw [← hn1_val]; exact hn1_ne
  rcases (card_doubleCoset_k_one_eq_or p P σ).2 with hcard | hcard
  · have hσ : σ ∈ smallFiberFinset P := (mem_smallFiberFinset P σ).mpr hcard
    let q₀ := smallCosetOf P σ hσ
    have hσq₀ : σ ∈ smallCosetFinset q₀ := mem_smallCosetFinset_smallCosetOf P hσ
    have hsub : smallCosetFinset q₀ ⊆ smallFiberFinset P := fun _ hτ ↦
      mem_smallFiberFinset_of_mem_smallCosetFinset P hτ
    have hsumA : ∑ τ ∈ smallFiberFinset P, M σ τ =
        ((p : ℝ) - 1) / (p : ℝ) + (p : ℝ) * (kOneCountSmall p : ℝ) /
          ((p : ℝ) * (Nat.factorial p : ℝ)) := by
      rw [← Finset.sum_sdiff hsub]
      have h1 : ∑ τ ∈ smallCosetFinset q₀, M σ τ =
          ∑ _τ ∈ smallCosetFinset q₀,
            (((p : ℝ) - 1) / (p : ℝ) ^ 2 + 1 / ((p : ℝ) * (Nat.factorial p : ℝ))) :=
        Finset.sum_congr rfl fun τ hτ ↦ by
          dsimp only [M]
          exact sylowBurnsideMatrix_k_one_of_mem p P hcard
            ((mem_smallCosetFinset_iff_doubleCoset P q₀ hσq₀ τ).mp hτ)
      have h2 : ∑ τ ∈ smallFiberFinset P \ smallCosetFinset q₀, M σ τ =
          ∑ _τ ∈ smallFiberFinset P \ smallCosetFinset q₀,
            (1 / ((p : ℝ) * (Nat.factorial p : ℝ))) :=
        Finset.sum_congr rfl fun τ hτ ↦ by
          dsimp only [M]
          exact sylowBurnsideMatrix_k_one_of_notMem p P hcard (fun hm ↦
            (Finset.mem_sdiff.mp hτ).2 ((mem_smallCosetFinset_iff_doubleCoset P q₀ hσq₀ τ).mpr hm))
      rw [h1, h2, Finset.sum_const, Finset.sum_const, Finset.card_sdiff_of_subset hsub,
        card_smallCosetFinset, card_smallFiberFinset, nsmul_eq_mul, nsmul_eq_mul,
        Nat.cast_sub (Nat.le_mul_of_pos_right p (kOneCountSmall_pos p)), Nat.cast_mul]
      field_simp [hp_ne, hfac_ne]
      ring
    have hsumB : ∑ τ ∈ largeFiberFinset P, M σ τ =
        ((p : ℝ) ^ 2 * (kOneCountLarge p : ℝ)) / ((p : ℝ) * (Nat.factorial p : ℝ)) := by
      have hcon : ∑ τ ∈ largeFiberFinset P, M σ τ =
          ∑ _τ ∈ largeFiberFinset P, (1 / ((p : ℝ) * (Nat.factorial p : ℝ))) :=
        Finset.sum_congr rfl fun τ hτ ↦ by
          dsimp only [M]
          exact sylowBurnsideMatrix_k_one_of_notMem p P hcard (fun hm ↦
            (Finset.mem_compl.mp hτ) ((mem_smallFiberFinset P τ).mpr (by
              rw [show DoubleCoset.doubleCoset τ (P : Set _) P =
                DoubleCoset.doubleCoset σ (P : Set _) P from DoubleCoset.doubleCoset_eq_of_mem hm]
              exact hcard)))
      rw [hcon, Finset.sum_const, card_largeFiberFinset, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
      ring
    rw [hsumA, hsumB, hAsum σ hσ, hmul3]
    have hpn2 : (p : ℝ) * (kOneCountLarge p : ℝ) =
        (Nat.factorial (p - 1) : ℝ) - ((p : ℝ) - 1) := by
      have h := congrArg (Nat.cast : ℕ → ℝ) (kOneCountLarge_mul_prime p)
      have hle : p - 1 ≤ Nat.factorial (p - 1) := Nat.self_le_factorial (p - 1)
      rwa [Nat.cast_mul, Nat.cast_sub hle, Nat.cast_sub hp.out.one_lt.le, Nat.cast_one] at h
    have hfac1 : (Nat.factorial p : ℝ) = (p : ℝ) * (Nat.factorial (p - 1) : ℝ) := by
      have h : Nat.factorial p = p * Nat.factorial (p - 1) := by
        conv_lhs => rw [show p = (p - 1) + 1 by omega, Nat.factorial_succ,
          Nat.sub_add_cancel hp.out.one_lt.le]
      exact_mod_cast h
    have hkey : ((p : ℝ) * ((p : ℝ) - 1) * (kOneCountLarge p : ℝ)) / (Nat.factorial p : ℝ) =
        ((p : ℝ) - 1) / (p : ℝ) - ((p : ℝ) - 1) ^ 2 / (Nat.factorial p : ℝ) := by
      have hfac1_ne : (Nat.factorial (p - 1) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [show (p : ℝ) * ((p : ℝ) - 1) * (kOneCountLarge p : ℝ) =
          ((p : ℝ) - 1) * ((p : ℝ) * (kOneCountLarge p : ℝ)) by ring, hpn2, hfac1]
      field_simp [hp_ne, hfac1_ne]
    rw [hkey, hn1_val]
    field_simp [hp_ne, hp1_ne, hn2_ne, hfac_ne]
    ring
  · have hσ : σ ∈ largeFiberFinset P := by
      rw [mem_largeFiberFinset, hcard]; exact ne_of_gt (by nlinarith [hp.out.one_lt])
    have hsumA : ∑ τ ∈ smallFiberFinset P, M σ τ =
        ((p : ℝ) * (kOneCountSmall p : ℝ)) / (Nat.factorial p : ℝ) := by
      have hcon : ∑ τ ∈ smallFiberFinset P, M σ τ =
          ∑ _τ ∈ smallFiberFinset P, (1 / (Nat.factorial p : ℝ)) :=
        Finset.sum_congr rfl fun τ _ ↦ by
          dsimp only [M]
          exact sylowBurnsideMatrix_k_one_of_card_eq_sq p P hcard τ
      rw [hcon, Finset.sum_const, card_smallFiberFinset, nsmul_eq_mul, Nat.cast_mul]; ring
    have hsumB : ∑ τ ∈ largeFiberFinset P, M σ τ =
        ((p : ℝ) ^ 2 * (kOneCountLarge p : ℝ)) / (Nat.factorial p : ℝ) := by
      have hcon : ∑ τ ∈ largeFiberFinset P, M σ τ =
          ∑ _τ ∈ largeFiberFinset P, (1 / (Nat.factorial p : ℝ)) :=
        Finset.sum_congr rfl fun τ _ ↦ by
          dsimp only [M]
          exact sylowBurnsideMatrix_k_one_of_card_eq_sq p P hcard τ
      rw [hcon, Finset.sum_const, card_largeFiberFinset, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
      ring
    rw [hsumA, hsumB, hBsum σ hσ, hmul3, hn1_val]
    field_simp [hp_ne, hp1_ne, hn2_ne, hfac_ne]
    ring

private lemma kOneEigSpaceZero_le [hp : Fact p.Prime] (P : Sylow p (Equiv.Perm (Fin (p * 1)))) :
    kOneEigSpaceZero P ≤
      Module.End.eigenspace (Matrix.toLin' (sylowBurnsideMatrix p 1 (P : Subgroup _))) 0 := by
  intro ψ ⟨hsmall, hlarge⟩
  rw [Module.End.mem_eigenspace_iff, zero_smul]
  let M := sylowBurnsideMatrix p 1 (P : Subgroup _)
  ext σ
  rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.zero_apply,
    ← Finset.sum_add_sum_compl (smallFiberFinset P),
    sum_smallCosetFinset P (fun τ ↦ M σ τ * ψ τ)]
  change (∑ q : SmallCosetQuot p P, ∑ τ ∈ smallCosetFinset q, M σ τ * ψ τ) +
      (∑ τ ∈ largeFiberFinset P, M σ τ * ψ τ) = 0
  rcases (card_doubleCoset_k_one_eq_or p P σ).2 with hcard | hcard
  · have hσ : σ ∈ smallFiberFinset P := (mem_smallFiberFinset P σ).mpr hcard
    let q₀ := smallCosetOf P σ hσ
    have hσq₀ : σ ∈ smallCosetFinset q₀ := mem_smallCosetFinset_smallCosetOf P hσ
    have hq_zero (q : SmallCosetQuot p P) : ∑ τ ∈ smallCosetFinset q, M σ τ * ψ τ = 0 := by
      by_cases hq : q = q₀
      · subst hq
        have hcon : ∑ τ ∈ smallCosetFinset q₀, M σ τ * ψ τ =
            (((p : ℝ) - 1) / (p : ℝ) ^ 2 + 1 / ((p : ℝ) * (Nat.factorial p : ℝ))) *
              ∑ τ ∈ smallCosetFinset q₀, ψ τ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun τ hτ ↦ ?_
          dsimp only [M]
          rw [sylowBurnsideMatrix_k_one_of_mem p P hcard
            ((mem_smallCosetFinset_iff_doubleCoset P q₀ hσq₀ τ).mp hτ)]
        rw [hcon, hsmall q₀, mul_zero]
      · have hcon : ∑ τ ∈ smallCosetFinset q, M σ τ * ψ τ =
            (1 / ((p : ℝ) * (Nat.factorial p : ℝ))) * ∑ τ ∈ smallCosetFinset q, ψ τ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun τ hτ ↦ ?_
          have hnot : τ ∉ DoubleCoset.doubleCoset σ (P : Set _) P := fun hm ↦
            hq (eq_of_mem_smallCosetFinset hτ
              ((mem_smallCosetFinset_iff_doubleCoset P q₀ hσq₀ τ).mpr hm))
          dsimp only [M]
          rw [sylowBurnsideMatrix_k_one_of_notMem p P hcard hnot]
        rw [hcon, hsmall q, mul_zero]
    have hB_zero : ∑ τ ∈ largeFiberFinset P, M σ τ * ψ τ = 0 := by
      have hcon : ∑ τ ∈ largeFiberFinset P, M σ τ * ψ τ =
          (1 / ((p : ℝ) * (Nat.factorial p : ℝ))) * ∑ τ ∈ largeFiberFinset P, ψ τ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ hτ ↦ ?_
        have hnot : τ ∉ DoubleCoset.doubleCoset σ (P : Set _) P := fun hm ↦
          (Finset.mem_compl.mp hτ) ((mem_smallFiberFinset P τ).mpr (by
            rw [show DoubleCoset.doubleCoset τ (P : Set _) P =
              DoubleCoset.doubleCoset σ (P : Set _) P from DoubleCoset.doubleCoset_eq_of_mem hm]
            exact hcard))
        dsimp only [M]
        rw [sylowBurnsideMatrix_k_one_of_notMem p P hcard hnot]
      rw [hcon, hlarge, mul_zero]
    rw [Finset.sum_eq_zero (fun q _ ↦ hq_zero q), hB_zero, zero_add]
  · have hq_zero (q : SmallCosetQuot p P) : ∑ τ ∈ smallCosetFinset q, M σ τ * ψ τ = 0 := by
      have hcon : ∑ τ ∈ smallCosetFinset q, M σ τ * ψ τ =
          (1 / (Nat.factorial p : ℝ)) * ∑ τ ∈ smallCosetFinset q, ψ τ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        dsimp only [M]
        rw [sylowBurnsideMatrix_k_one_of_card_eq_sq p P hcard τ]
      rw [hcon, hsmall q, mul_zero]
    have hB_zero : ∑ τ ∈ largeFiberFinset P, M σ τ * ψ τ = 0 := by
      have hcon : ∑ τ ∈ largeFiberFinset P, M σ τ * ψ τ =
          (1 / (Nat.factorial p : ℝ)) * ∑ τ ∈ largeFiberFinset P, ψ τ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        dsimp only [M]
        rw [sylowBurnsideMatrix_k_one_of_card_eq_sq p P hcard τ]
      rw [hcon, hlarge, mul_zero]
    rw [Finset.sum_eq_zero (fun q _ ↦ hq_zero q), hB_zero, zero_add]

/-- **Right eigendecomposition (`\label{lem:eigendecomp}` / `\label{table:eigens}`, `5 ≤ p`)**:
exact characterization of all right eigenspaces and multiplicities of `sylowBurnsideMatrix p 1 P`,
spanning property, and semisimplicity (`Module.End.IsSemisimple`). -/
theorem eigenspace_sylowBurnsideMatrix_k_one [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (P : Sylow p (Equiv.Perm (Fin (p * 1)))) :
    let M := sylowBurnsideMatrix p 1 (P : Subgroup _)
    let T : Module.End ℝ (Equiv.Perm (Fin (p * 1)) → ℝ) := Matrix.toLin' M
    (T.eigenspace 1 = ℝ ∙ (fun _ ↦ (1 : ℝ)) ∧ Module.finrank ℝ (T.eigenspace 1) = 1) ∧
    (T.eigenspace (kOneEigValTwo p) = kOneEigSpaceTwo P ∧
      Module.finrank ℝ (T.eigenspace (kOneEigValTwo p)) = kOneCountSmall p - 1) ∧
    (T.eigenspace (kOneEigValThree p) = ℝ ∙ kOneRightVecThree P ∧
      Module.finrank ℝ (T.eigenspace (kOneEigValThree p)) = 1) ∧
    (T.eigenspace 0 = kOneEigSpaceZero P ∧
      Module.finrank ℝ (T.eigenspace 0) = Nat.factorial p - kOneCountSmall p - 1) ∧
    (∀ μ : ℝ, μ ≠ 1 → μ ≠ kOneEigValTwo p → μ ≠ kOneEigValThree p → μ ≠ 0 →
      T.eigenspace μ = ⊥) ∧
    (⨆ μ : ℝ, T.eigenspace μ) = ⊤ ∧
    T.IsSemisimple := by
  intro M T
  let μ : Fin 4 → ℝ := ![1, kOneEigValTwo p, kOneEigValThree p, 0]
  let W : Fin 4 → Submodule ℝ (Equiv.Perm (Fin (p * 1)) → ℝ) := fun i ↦
    match i with
    | 0 => ℝ ∙ (fun _ ↦ (1 : ℝ))
    | 1 => kOneEigSpaceTwo P
    | 2 => ℝ ∙ kOneRightVecThree P
    | 3 => kOneEigSpaceZero P
  have hW_le (i : Fin 4) : W i ≤ T.eigenspace (μ i) := by
    fin_cases i
    · exact kOneEigSpaceOne_le P
    · exact kOneEigSpaceTwo_le P
    · exact kOneEigSpaceThree_le hp5 P
    · exact kOneEigSpaceZero_le P
  have h1_ne0 : (fun _ : Equiv.Perm (Fin (p * 1)) ↦ (1 : ℝ)) ≠ 0 := by
    intro h; simpa using congrFun h 1
  have h3_ne0 : kOneRightVecThree P ≠ 0 := by
    intro h
    have h1_mem := one_mem_smallFiberFinset P
    have h1_not : (1 : Equiv.Perm (Fin (p * 1))) ∉ largeFiberFinset P := by
      rw [largeFiberFinset_def]; simpa using h1_mem
    have h0 := congrFun h 1
    rw [kOneRightVecThree_def] at h0
    simp only [h1_mem, ↓reduceIte, h1_not, sub_zero, Pi.zero_apply,
      one_div, inv_eq_zero, Nat.cast_eq_zero] at h0
    exact (kOneCountSmall_pos p).ne' h0
  have hW0 : Module.finrank ℝ (W 0) = 1 := finrank_span_singleton h1_ne0
  have hW1 : Module.finrank ℝ (W 1) = kOneCountSmall p - 1 := finrank_kOneEigSpaceTwo P
  have hW2 : Module.finrank ℝ (W 2) = 1 := finrank_span_singleton h3_ne0
  have hW3 : Module.finrank ℝ (W 3) = Nat.factorial p - kOneCountSmall p - 1 :=
    finrank_kOneEigSpaceZero hp5 P
  have hfac_ge : kOneCountSmall p + 1 ≤ Nat.factorial p := by
    have := kOneCount_sum_card_eq_factorial p
    have hn1 := kOneCountSmall_pos p
    have hn2 := kOneCountLarge_pos p hp5
    nlinarith [hp.out.two_le]
  have hsumW : (∑ i : Fin 4, Module.finrank ℝ (W i)) = Nat.factorial p := by
    rw [Fin.sum_univ_four, hW0, hW1, hW2, hW3]
    have := kOneCountSmall_pos p
    omega
  have hind : iSupIndep (fun i : Fin 4 ↦ T.eigenspace (μ i)) :=
    (Module.End.eigenspaces_iSupIndep T).comp (kOneEigVals_injective p hp5)
  have hsumE : (∑ i : Fin 4, Module.finrank ℝ (T.eigenspace (μ i))) =
      Module.finrank ℝ ↥(⨆ i : Fin 4, T.eigenspace (μ i)) :=
    (TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep hind).symm
  have hdom : Module.finrank ℝ (Equiv.Perm (Fin (p * 1)) → ℝ) = Nat.factorial p := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_perm, Fintype.card_fin, mul_one]
  have hle_dom : Module.finrank ℝ ↥(⨆ i : Fin 4, T.eigenspace (μ i)) ≤ Nat.factorial p := by
    rw [← hdom]
    exact Submodule.finrank_le _
  have hle_sum : ∑ i : Fin 4, Module.finrank ℝ (W i) ≤
      ∑ i : Fin 4, Module.finrank ℝ (T.eigenspace (μ i)) :=
    Finset.sum_le_sum fun i _ ↦ Submodule.finrank_mono (hW_le i)
  have hsum_eq : ∑ i : Fin 4, Module.finrank ℝ (W i) =
      ∑ i : Fin 4, Module.finrank ℝ (T.eigenspace (μ i)) := by omega
  have hdim_eq (i : Fin 4) : Module.finrank ℝ (W i) = Module.finrank ℝ (T.eigenspace (μ i)) := by
    by_contra hne
    have hlt : Module.finrank ℝ (W i) < Module.finrank ℝ (T.eigenspace (μ i)) :=
      lt_of_le_of_ne (Submodule.finrank_mono (hW_le i)) hne
    have := Finset.sum_lt_sum (fun j _ ↦ Submodule.finrank_mono (hW_le j))
      ⟨i, Finset.mem_univ i, hlt⟩
    omega
  have hE_eq (i : Fin 4) : T.eigenspace (μ i) = W i :=
    (Submodule.eq_of_le_of_finrank_eq (hW_le i) (hdim_eq i)).symm
  have htop4 : (⨆ i : Fin 4, T.eigenspace (μ i)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [← hsumE, ← hsum_eq, hsumW, hdom])
  have htop : (⨆ ν : ℝ, T.eigenspace ν) = ⊤ :=
    le_antisymm le_top (htop4 ▸ iSup_le fun i ↦ le_iSup (fun ν ↦ T.eigenspace ν) (μ i))
  have hbot (ν : ℝ) (h1 : ν ≠ 1) (h2 : ν ≠ kOneEigValTwo p) (h3 : ν ≠ kOneEigValThree p)
      (h0 : ν ≠ 0) : T.eigenspace ν = ⊥ := by
    have hnot : ν ∉ Set.range μ := by
      rintro ⟨i, rfl⟩
      fin_cases i <;> contradiction
    have hdisj := (Module.End.eigenspaces_iSupIndep T).disjoint_biSup hnot
    have hsup_eq : (⨆ η ∈ Set.range μ, T.eigenspace η) = ⊤ := by
      rw [← htop4]
      exact le_antisymm
        (iSup₂_le fun η ⟨i, hi⟩ ↦ hi ▸ le_iSup (fun j : Fin 4 ↦ T.eigenspace (μ j)) i)
        (iSup_le fun i ↦ le_iSup_of_le (μ i)
          (le_iSup_of_le (⟨i, rfl⟩ : μ i ∈ Set.range μ) le_rfl))
    rw [hsup_eq, disjoint_top] at hdisj
    exact hdisj
  have h0eq : T.eigenspace 1 = W 0 := hE_eq 0
  have h1eq : T.eigenspace (kOneEigValTwo p) = W 1 := hE_eq 1
  have h2eq : T.eigenspace (kOneEigValThree p) = W 2 := hE_eq 2
  have h3eq : T.eigenspace 0 = W 3 := hE_eq 3
  exact ⟨⟨h0eq, by rw [h0eq, hW0]⟩, ⟨h1eq, by rw [h1eq, hW1]⟩, ⟨h2eq, by rw [h2eq, hW2]⟩,
    ⟨h3eq, by rw [h3eq, hW3]⟩, hbot, htop, TauCeti.isSemisimple_of_iSup_eigenspace_eq_top htop⟩

private lemma sylowBurnsideStatDist_k_one_pos [hp : Fact p.Prime]
    (P : Sylow p (Equiv.Perm (Fin (p * 1)))) (σ : Equiv.Perm (Fin (p * 1))) :
    0 < sylowBurnsideStatDist p 1 (P : Subgroup _) σ := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have : (0 : ℝ) < kOneCountSmall p := Nat.cast_pos.mpr (kOneCountSmall_pos p)
  rcases (card_doubleCoset_k_one_eq_or p P σ).2 with hcard | hcard
  · rw [sylowBurnsideStatDist_k_one_of_card_eq_p p P hcard]; positivity
  · rw [sylowBurnsideStatDist_k_one_of_card_eq_sq p P hcard]; positivity

private noncomputable def statDistScaleEquiv [Fact p.Prime]
    (P : Sylow p (Equiv.Perm (Fin (p * 1)))) :
    (Equiv.Perm (Fin (p * 1)) → ℝ) ≃ₗ[ℝ] (Equiv.Perm (Fin (p * 1)) → ℝ) where
  toFun v σ := sylowBurnsideStatDist p 1 (P : Subgroup _) σ * v σ
  invFun v σ := (sylowBurnsideStatDist p 1 (P : Subgroup _) σ)⁻¹ * v σ
  left_inv v := funext fun σ ↦
    inv_mul_cancel_left₀ (sylowBurnsideStatDist_k_one_pos P σ).ne' (v σ)
  right_inv v := funext fun σ ↦
    mul_inv_cancel_left₀ (sylowBurnsideStatDist_k_one_pos P σ).ne' (v σ)
  map_add' _ _ := funext fun _ ↦ mul_add _ _ _
  map_smul' _ _ := funext fun _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private lemma toLin'_transpose_statDistScaleEquiv [Fact p.Prime]
    (P : Sylow p (Equiv.Perm (Fin (p * 1)))) (v : Equiv.Perm (Fin (p * 1)) → ℝ) :
    Matrix.toLin' (sylowBurnsideMatrix p 1 (P : Subgroup _))ᵀ (statDistScaleEquiv P v) =
      statDistScaleEquiv P (Matrix.toLin' (sylowBurnsideMatrix p 1 (P : Subgroup _)) v) := by
  let M := sylowBurnsideMatrix p 1 (P : Subgroup _)
  let π := sylowBurnsideStatDist p 1 (P : Subgroup _)
  have hrev := isReversibleMeasure_sylowBurnsideMatrix p 1 (P : Subgroup _)
  ext τ
  rw [Matrix.toLin'_apply, Matrix.mulVec_transpose, Matrix.vecMul, dotProduct]
  change (∑ σ, (π σ * v σ) * M σ τ) = π τ * (∑ σ, M τ σ * v σ)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  calc (π σ * v σ) * M σ τ = (π σ * M σ τ) * v σ := by ring
    _ = (π τ * M τ σ) * v σ := by rw [hrev σ τ]
    _ = π τ * (M τ σ * v σ) := by ring

private lemma eigenspace_transpose_eq_map_statDistScaleEquiv [Fact p.Prime]
    (P : Sylow p (Equiv.Perm (Fin (p * 1)))) (μ : ℝ) :
    Module.End.eigenspace (Matrix.toLin' (sylowBurnsideMatrix p 1 (P : Subgroup _))ᵀ) μ =
      Submodule.map (statDistScaleEquiv P).toLinearMap
        (Module.End.eigenspace (Matrix.toLin' (sylowBurnsideMatrix p 1 (P : Subgroup _))) μ) := by
  ext w
  rw [Submodule.mem_map, Module.End.mem_eigenspace_iff]
  constructor
  · intro hw
    refine ⟨(statDistScaleEquiv P).symm w, ?_, (statDistScaleEquiv P).apply_symm_apply w⟩
    rw [Module.End.mem_eigenspace_iff]
    apply (statDistScaleEquiv P).injective
    rw [← toLin'_transpose_statDistScaleEquiv, (statDistScaleEquiv P).apply_symm_apply, hw,
      LinearEquiv.map_smul, (statDistScaleEquiv P).apply_symm_apply]
  · rintro ⟨v, hv, rfl⟩
    rw [Module.End.mem_eigenspace_iff] at hv
    rw [LinearEquiv.coe_coe, toLin'_transpose_statDistScaleEquiv, hv, LinearEquiv.map_smul]

/-- **Left eigendecomposition (`\label{lem:eigendecomp}` / `\label{table:eigens}`, `5 ≤ p`)**:
exact characterization of all left eigenspaces (`Mᵀ *ᵥ w = w ᵥ* M = μ • w`) and multiplicities,
spanning property, and semisimplicity. -/
theorem eigenspace_sylowBurnsideMatrix_transpose_k_one [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (P : Sylow p (Equiv.Perm (Fin (p * 1)))) :
    let M := sylowBurnsideMatrix p 1 (P : Subgroup _)
    let TT : Module.End ℝ (Equiv.Perm (Fin (p * 1)) → ℝ) := Matrix.toLin' Mᵀ
    (TT.eigenspace 1 = ℝ ∙ sylowBurnsideStatDist p 1 (P : Subgroup _) ∧
      Module.finrank ℝ (TT.eigenspace 1) = 1) ∧
    (TT.eigenspace (kOneEigValTwo p) = kOneEigSpaceTwo P ∧
      Module.finrank ℝ (TT.eigenspace (kOneEigValTwo p)) = kOneCountSmall p - 1) ∧
    (TT.eigenspace (kOneEigValThree p) = ℝ ∙ kOneLeftVecThree P ∧
      Module.finrank ℝ (TT.eigenspace (kOneEigValThree p)) = 1) ∧
    (TT.eigenspace 0 = kOneEigSpaceZero P ∧
      Module.finrank ℝ (TT.eigenspace 0) = Nat.factorial p - kOneCountSmall p - 1) ∧
    (∀ μ : ℝ, μ ≠ 1 → μ ≠ kOneEigValTwo p → μ ≠ kOneEigValThree p → μ ≠ 0 →
      TT.eigenspace μ = ⊥) ∧
    (⨆ μ : ℝ, TT.eigenspace μ) = ⊤ ∧
    TT.IsSemisimple := by
  intro M TT
  have hR := eigenspace_sylowBurnsideMatrix_k_one hp5 P
  let e := statDistScaleEquiv P
  have he (μ : ℝ) : TT.eigenspace μ =
      Submodule.map e.toLinearMap (Module.End.eigenspace (Matrix.toLin' M) μ) :=
    eigenspace_transpose_eq_map_statDistScaleEquiv P μ
  have hZ_pos : (0 : ℝ) < (kOneCountSmall p : ℝ) + kOneCountLarge p := by
    have : 0 < kOneCountSmall p := kOneCountSmall_pos p; positivity
  have hcA0 : ((kOneCountSmall p : ℝ) + kOneCountLarge p) * (p : ℝ) ≠ 0 := by
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos; positivity
  have hcB0 : ((kOneCountSmall p : ℝ) + kOneCountLarge p) * (p : ℝ) ^ 2 ≠ 0 := by
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos; positivity
  have hcA_ne : (((kOneCountSmall p : ℝ) + kOneCountLarge p) * (p : ℝ))⁻¹ ≠ 0 :=
    inv_ne_zero hcA0
  have hcB_ne : (((kOneCountSmall p : ℝ) + kOneCountLarge p) * (p : ℝ) ^ 2)⁻¹ ≠ 0 :=
    inv_ne_zero hcB0
  have he_one : Submodule.map e.toLinearMap (ℝ ∙ (fun _ ↦ (1 : ℝ))) =
      ℝ ∙ sylowBurnsideStatDist p 1 (P : Subgroup _) := by
    rw [Submodule.map_span, Set.image_singleton]
    congr 1; ext σ; simp [e, statDistScaleEquiv]
  have he_two : Submodule.map e.toLinearMap (kOneEigSpaceTwo P) = kOneEigSpaceTwo P := by
    have hinv : ∀ ψ ∈ kOneEigSpaceTwo P,
        e ψ = (((kOneCountSmall p : ℝ) + kOneCountLarge p) * (p : ℝ))⁻¹ • ψ := by
      intro ψ hψ
      ext σ
      rcases (card_doubleCoset_k_one_eq_or p P σ).2 with hcard | hcard
      · rw [Pi.smul_apply, smul_eq_mul]
        change sylowBurnsideStatDist p 1 (P : Subgroup _) σ * ψ σ = _
        rw [sylowBurnsideStatDist_k_one_of_card_eq_p p P hcard]
      · have hσB : σ ∈ largeFiberFinset P := by
          rw [mem_largeFiberFinset, hcard]; exact ne_of_gt (by nlinarith [hp.out.one_lt])
        have h0 : ψ σ = 0 := by
          obtain ⟨c, _, rfl⟩ := (mem_kOneEigSpaceTwo_iff P ψ).mp hψ
          have hnot : σ ∉ smallFiberFinset P := by rw [largeFiberFinset_def] at hσB; simpa using hσB
          exact Finset.sum_eq_zero fun q _ ↦ ite_eq_right fun hq ↦
            hnot (mem_smallFiberFinset_of_mem_smallCosetFinset P hq)
        simp [e, statDistScaleEquiv, h0]
    ext ψ
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨φ, hφ, rfl⟩; rw [LinearEquiv.coe_coe, hinv φ hφ]; exact Submodule.smul_mem _ _ hφ
    · intro hψ
      refine ⟨(((kOneCountSmall p : ℝ) + kOneCountLarge p) * (p : ℝ)) • ψ,
        Submodule.smul_mem _ _ hψ, ?_⟩
      rw [LinearEquiv.coe_coe, hinv _ (Submodule.smul_mem _ _ hψ), smul_smul,
        inv_mul_cancel₀ hcA0, one_smul]
  have he_three : Submodule.map e.toLinearMap (ℝ ∙ kOneRightVecThree P) =
      ℝ ∙ kOneLeftVecThree P := by
    rw [Submodule.map_span, Set.image_singleton]
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have hn1_ne : (kOneCountSmall p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (kOneCountSmall_pos p).ne'
    have hn2_ne : (kOneCountLarge p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (kOneCountLarge_pos p hp5).ne'
    have hsm : e.toLinearMap (kOneRightVecThree P) =
        ((kOneCountSmall p : ℝ) + kOneCountLarge p)⁻¹ • kOneLeftVecThree P := by
      ext σ
      rcases (card_doubleCoset_k_one_eq_or p P σ).2 with hcard | hcard
      · have hA : σ ∈ smallFiberFinset P := (mem_smallFiberFinset P σ).mpr hcard
        have hB : σ ∉ largeFiberFinset P := by rw [largeFiberFinset_def]; simpa using hA
        change sylowBurnsideStatDist p 1 (P : Subgroup _) σ * kOneRightVecThree P σ =
          ((kOneCountSmall p : ℝ) + kOneCountLarge p)⁻¹ * kOneLeftVecThree P σ
        rw [sylowBurnsideStatDist_k_one_of_card_eq_p p P hcard,
          kOneRightVecThree_def, kOneLeftVecThree_def]
        simp only [hA, hB, ↓reduceIte, sub_zero]
        field_simp [hp_ne, hn1_ne, hZ_pos.ne']
      · have hA : σ ∉ smallFiberFinset P := by
          rw [mem_smallFiberFinset, hcard]; exact ne_of_gt (by nlinarith [hp.out.one_lt])
        have hB : σ ∈ largeFiberFinset P := by rw [largeFiberFinset_def]; simpa using hA
        change sylowBurnsideStatDist p 1 (P : Subgroup _) σ * kOneRightVecThree P σ =
          ((kOneCountSmall p : ℝ) + kOneCountLarge p)⁻¹ * kOneLeftVecThree P σ
        rw [sylowBurnsideStatDist_k_one_of_card_eq_sq p P hcard,
          kOneRightVecThree_def, kOneLeftVecThree_def]
        simp only [hA, hB, ↓reduceIte, zero_sub]
        field_simp [hp_ne, hn2_ne, hZ_pos.ne']
    rw [hsm]
    exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero hZ_pos.ne')) _
  have he_zero : Submodule.map e.toLinearMap (kOneEigSpaceZero P) = kOneEigSpaceZero P := by
    have hpres : ∀ ψ, ψ ∈ kOneEigSpaceZero P ↔ e ψ ∈ kOneEigSpaceZero P := fun ψ ↦ by
      have hq_eq (q : SmallCosetQuot p P) :
          ∑ σ ∈ smallCosetFinset q, e ψ σ =
            (((kOneCountSmall p : ℝ) + kOneCountLarge p) * (p : ℝ))⁻¹ *
              ∑ σ ∈ smallCosetFinset q, ψ σ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ hσ ↦ ?_
        have hcard : Nat.card (DoubleCoset.doubleCoset σ (P : Set _) P) = p :=
          (mem_smallFiberFinset P σ).mp (mem_smallFiberFinset_of_mem_smallCosetFinset P hσ)
        change sylowBurnsideStatDist p 1 (P : Subgroup _) σ * ψ σ = _
        rw [sylowBurnsideStatDist_k_one_of_card_eq_p p P hcard]
      have hB_eq :
          ∑ σ ∈ largeFiberFinset P, e ψ σ =
            (((kOneCountSmall p : ℝ) + kOneCountLarge p) * (p : ℝ) ^ 2)⁻¹ *
              ∑ σ ∈ largeFiberFinset P, ψ σ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ hσ ↦ ?_
        have hcard := card_doubleCoset_eq_sq_of_mem_largeFiberFinset P hσ
        change sylowBurnsideStatDist p 1 (P : Subgroup _) σ * ψ σ = _
        rw [sylowBurnsideStatDist_k_one_of_card_eq_sq p P hcard]
      constructor
      · rintro ⟨hq, hB⟩
        exact ⟨fun q ↦ by rw [hq_eq q, hq q, mul_zero], by rw [hB_eq, hB, mul_zero]⟩
      · rintro ⟨hq, hB⟩
        exact ⟨fun q ↦ (mul_eq_zero.mp (by rw [← hq_eq q]; exact hq q)).resolve_left hcA_ne,
          (mul_eq_zero.mp (by rw [← hB_eq]; exact hB)).resolve_left hcB_ne⟩
    ext ψ
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨φ, hφ, rfl⟩; exact (hpres φ).mp hφ
    · intro hψ
      refine ⟨e.symm ψ, (hpres (e.symm ψ)).mpr (by simpa [e.apply_symm_apply] using hψ),
        e.apply_symm_apply ψ⟩
  have h1 : TT.eigenspace 1 = ℝ ∙ sylowBurnsideStatDist p 1 (P : Subgroup _) := by
    rw [he, hR.1.1, he_one]
  have h2 : TT.eigenspace (kOneEigValTwo p) = kOneEigSpaceTwo P := by
    rw [he, hR.2.1.1, he_two]
  have h3 : TT.eigenspace (kOneEigValThree p) = ℝ ∙ kOneLeftVecThree P := by
    rw [he, hR.2.2.1.1, he_three]
  have h0 : TT.eigenspace 0 = kOneEigSpaceZero P := by
    rw [he, hR.2.2.2.1.1, he_zero]
  have hbot : ∀ μ : ℝ, μ ≠ 1 → μ ≠ kOneEigValTwo p → μ ≠ kOneEigValThree p → μ ≠ 0 →
      TT.eigenspace μ = ⊥ := fun μ ha hb hc hd ↦ by
    rw [he, hR.2.2.2.2.1 μ ha hb hc hd, Submodule.map_bot]
  have htop : (⨆ μ : ℝ, TT.eigenspace μ) = ⊤ := by
    simp only [he, ← Submodule.map_iSup]
    dsimp only [M]
    rw [hR.2.2.2.2.2.1, Submodule.map_top, LinearMap.range_eq_top]
    exact e.surjective
  have hd1 : Module.finrank ℝ (TT.eigenspace 1) = 1 := by
    rw [he, ← (e.submoduleMap _).finrank_eq]
    dsimp only [M]
    exact hR.1.2
  have hd2 : Module.finrank ℝ (TT.eigenspace (kOneEigValTwo p)) = kOneCountSmall p - 1 := by
    rw [he, ← (e.submoduleMap _).finrank_eq]
    dsimp only [M]
    exact hR.2.1.2
  have hd3 : Module.finrank ℝ (TT.eigenspace (kOneEigValThree p)) = 1 := by
    rw [he, ← (e.submoduleMap _).finrank_eq]
    dsimp only [M]
    exact hR.2.2.1.2
  have hd0 : Module.finrank ℝ (TT.eigenspace 0) = Nat.factorial p - kOneCountSmall p - 1 := by
    rw [he, ← (e.submoduleMap _).finrank_eq]
    dsimp only [M]
    exact hR.2.2.2.1.2
  exact ⟨⟨h1, hd1⟩, ⟨h2, hd2⟩, ⟨h3, hd3⟩, ⟨h0, hd0⟩, hbot, htop,
    TauCeti.isSemisimple_of_iSup_eigenspace_eq_top htop⟩

/-- Similarity diagonalization of `sylowBurnsideMatrix p 1 P` for primes `5 ≤ p`: `g * P * g⁻¹ =
diagonal λ` with all diagonal entries in
`{1, λ₂, λ₃, 0}`. -/
theorem exists_conj_diagonal_sylowBurnsideMatrix_k_one [Fact p.Prime] (hp5 : 5 ≤ p)
    (P : Sylow p (Equiv.Perm (Fin (p * 1)))) :
    let M := sylowBurnsideMatrix p 1 (P : Subgroup _)
    ∃ (g : (Matrix (Equiv.Perm (Fin (p * 1))) (Equiv.Perm (Fin (p * 1))) ℝ)ˣ)
      (lam : Equiv.Perm (Fin (p * 1)) → ℝ),
      g.val * M * g.inv = Matrix.diagonal lam ∧
      (∀ σ, lam σ = 1 ∨ lam σ = kOneEigValTwo p ∨ lam σ = kOneEigValThree p ∨ lam σ = 0) := by
  classical
  intro M
  have hE := eigenspace_sylowBurnsideMatrix_k_one hp5 P
  let T : Module.End ℝ (Equiv.Perm (Fin (p * 1)) → ℝ) := Matrix.toLin' M
  let decomp := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (Module.End.eigenspaces_iSupIndep T) hE.2.2.2.2.2.1
  let v := decomp.collectedBasis fun μ ↦ Module.finBasis ℝ (T.eigenspace μ)
  have : Fintype ((ν : ℝ) × Fin (Module.finrank ℝ (T.eigenspace ν))) :=
    FiniteDimensional.fintypeBasisIndex v
  let e : Equiv.Perm (Fin (p * 1)) ≃ (ν : ℝ) × Fin (Module.finrank ℝ (T.eigenspace ν)) :=
    Fintype.equivOfCardEq <| by
      rw [← Module.finrank_eq_card_basis (Pi.basisFun ℝ (Equiv.Perm (Fin (p * 1)))),
        Module.finrank_eq_card_basis v]
  let b := v.reindex e.symm
  let lam : Equiv.Perm (Fin (p * 1)) → ℝ := fun σ ↦ (e σ).1
  let Pmat := (Pi.basisFun ℝ (Equiv.Perm (Fin (p * 1)))).toMatrix b
  let Qmat := b.toMatrix (Pi.basisFun ℝ (Equiv.Perm (Fin (p * 1))))
  have hQP : Qmat * Pmat = 1 := Module.Basis.toMatrix_mul_toMatrix_flip b (Pi.basisFun ℝ _)
  refine ⟨⟨Qmat, Pmat, hQP, Module.Basis.toMatrix_mul_toMatrix_flip (Pi.basisFun ℝ _) b⟩, lam,
    ?_, ?_⟩
  · have hMP : M * Pmat = Pmat * Matrix.diagonal lam := by
      ext i j
      rw [Matrix.mul_apply, Matrix.mul_diagonal]
      have hP (k : Equiv.Perm (Fin (p * 1))) : Pmat k j = b j k := by
        dsimp only [Pmat]
        rw [Module.Basis.toMatrix_apply, Pi.basisFun_repr]
      simp_rw [hP]
      have hbj : Matrix.toLin' M (b j) = lam j • b j := by
        rw [Module.Basis.reindex_apply, Equiv.symm_symm]
        exact Module.End.mem_eigenspace_iff.mp (decomp.collectedBasis_mem _ (e j))
      have hbi := congrFun hbj i
      rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
        mul_comm (lam j) (b j i)] at hbi
      exact hbi
    rw [Matrix.mul_assoc, hMP, ← Matrix.mul_assoc, hQP, Matrix.one_mul]
  · intro σ
    by_contra hnot
    simp only [not_or] at hnot
    have hbot := hE.2.2.2.2.1 (e σ).1 hnot.1 hnot.2.1 hnot.2.2.1 hnot.2.2.2
    have hdim : Module.finrank ℝ (T.eigenspace (e σ).1) = 0 := by rw [hbot, finrank_bot]
    have hfin := (e σ).2.isLt
    omega

end KOneEigenspaces

end Papers.arxiv_2511_01058
