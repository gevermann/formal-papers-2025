module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meir Ariel, "Decryption Through Polynomial
   Ambiguity: Noise-Enhanced High-Memory Convolutional Codes for Post-Quantum Cryptography",
   arXiv:2512.02822, https://arxiv.org/abs/2512.02822, DOI:
   https://doi.org/10.5121/ijcis.2025.15401. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Core Definitions for Noise-Enhanced High-Memory Masked Convolutional Codes

This module defines the fundamental algebraic and coding-theoretic objects of Meir Ariel,
*"Decryption Through Polynomial Ambiguity: Noise-Enhanced High-Memory Convolutional Codes for
Post-Quantum Cryptography"* (`arXiv:2512.02822`, Sections 2–4):

- Binary vector–polynomial correspondence over `ZMod 2` (`vecToPoly`, `polyToVec`, `polyWeight`);
- `n`-way interleaving and deinterleaving (`interleave`, `deinterleave`, `interleaveEquiv`,
  Equations (1)–(2));
- Finite-horizon rate-`1/n` convolutional code scalar generator matrices (`convGeneratorMatrix`,
  Equations (3)–(9)) and their polynomial-multiplication equivalence and full row rank;
- Row run-length (`rowRunLength`, Section 2);
- Binary CRC encoding, validation, stripping, and burst-error detection (Section 3, Section 4
  Step 2, Section 5 Step 6);
- The masked high-memory convolutional code key pair (`MCCKey`, `MCCPublicKey`, Equations
  (10)–(13)) and its derived `TauCeti.LinearCode` objects.
-/

public section

namespace Papers.arxiv_2512_02822

open Matrix Polynomial

/-! ### Binary Vector and Polynomial Correspondence -/

/-- The binary polynomial `∑ j, a_j X^j ∈ 𝔽₂[X]` corresponding to a binary vector of length `L`
(Section 2, Equation (3)). -/
noncomputable def vecToPoly {L : ℕ} (v : Fin L → ZMod 2) : (ZMod 2)[X] :=
  ∑ j : Fin L, C (v j) * X ^ (j : ℕ)

/-- Extract the length-`L` binary coefficient vector `(f.coeff 0, ..., f.coeff (L - 1))` of a
polynomial `f ∈ 𝔽₂[X]` (Section 2). -/
noncomputable def polyToVec (L : ℕ) (f : (ZMod 2)[X]) : Fin L → ZMod 2 :=
  fun j ↦ f.coeff j

/-- The Hamming weight of a binary polynomial, defined as the cardinality of its nonzero coefficient
support. -/
noncomputable def polyWeight (f : (ZMod 2)[X]) : ℕ :=
  f.support.card

/-- Coefficient extraction for `vecToPoly`. -/
theorem coeff_vecToPoly {L : ℕ} (v : Fin L → ZMod 2) (k : ℕ) :
    (vecToPoly v).coeff k = if h : k < L then v ⟨k, h⟩ else 0 := by
  classical
  unfold vecToPoly
  have hsum : (∑ j : Fin L, C (v j) * X ^ (j : ℕ)).coeff k =
      ∑ j : Fin L, (C (v j) * X ^ (j : ℕ)).coeff k := by
    exact map_sum (Polynomial.lcoeff (ZMod 2) k) _ _
  rw [hsum]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨k, h⟩]
    · simp
    · intro b _ hb
      have hne : k ≠ b.val := fun heq ↦ hb (Fin.ext heq.symm)
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · apply Finset.sum_eq_zero
    intro b _
    have hne : k ≠ b.val := fun heq ↦ h (heq ▸ b.isLt)
    simp [hne]

/-- Coefficients of `vecToPoly v` at indices `≥ L` vanish. -/
theorem coeff_vecToPoly_eq_zero {L : ℕ} (v : Fin L → ZMod 2) {k : ℕ} (hk : L ≤ k) :
    (vecToPoly v).coeff k = 0 := by
  rw [coeff_vecToPoly]
  simp [Nat.not_lt.mpr hk]

/-- The `natDegree` of `vecToPoly v` is strictly less than `L` whenever `0 < L`. -/
theorem natDegree_vecToPoly_lt {L : ℕ} (hL : 0 < L) (v : Fin L → ZMod 2) :
    (vecToPoly v).natDegree < L := by
  by_cases hv : vecToPoly v = 0
  · rw [hv, Polynomial.natDegree_zero]
    exact hL
  · by_contra hle
    have hle' : L ≤ (vecToPoly v).natDegree := Nat.le_of_not_lt hle
    have hlead : (vecToPoly v).leadingCoeff = 0 := by
      rw [Polynomial.leadingCoeff]
      exact coeff_vecToPoly_eq_zero v hle'
    exact hv (Polynomial.leadingCoeff_eq_zero.mp hlead)

/-- `vecToPoly` sends the zero vector to `0`. -/
@[simp]
theorem vecToPoly_zero (L : ℕ) : vecToPoly (0 : Fin L → ZMod 2) = 0 := by
  ext k
  rw [coeff_vecToPoly]
  simp

/-- `vecToPoly` preserves addition. -/
@[simp]
theorem vecToPoly_add {L : ℕ} (u v : Fin L → ZMod 2) :
    vecToPoly (u + v) = vecToPoly u + vecToPoly v := by
  ext k
  rw [Polynomial.coeff_add, coeff_vecToPoly, coeff_vecToPoly, coeff_vecToPoly]
  split_ifs <;> simp

/-- `vecToPoly` preserves subtraction (identical to addition in characteristic 2). -/
@[simp]
theorem vecToPoly_sub {L : ℕ} (u v : Fin L → ZMod 2) :
    vecToPoly (u - v) = vecToPoly u - vecToPoly v := by
  ext k
  rw [Polynomial.coeff_sub, coeff_vecToPoly, coeff_vecToPoly, coeff_vecToPoly]
  split_ifs <;> simp

/-- `polyToVec` sends `0` to the zero vector. -/
@[simp]
theorem polyToVec_zero (L : ℕ) : polyToVec L 0 = 0 := by
  ext j
  simp [polyToVec]

/-- `polyToVec` preserves addition. -/
@[simp]
theorem polyToVec_add (L : ℕ) (f g : (ZMod 2)[X]) :
    polyToVec L (f + g) = polyToVec L f + polyToVec L g := by
  ext j
  simp [polyToVec]

/-- `polyToVec` preserves subtraction. -/
@[simp]
theorem polyToVec_sub (L : ℕ) (f g : (ZMod 2)[X]) :
    polyToVec L (f - g) = polyToVec L f - polyToVec L g := by
  ext j
  simp [polyToVec]

/-- Entrywise evaluation of `polyToVec`. -/
theorem polyToVec_apply (L : ℕ) (f : (ZMod 2)[X]) (j : Fin L) :
    polyToVec L f j = f.coeff j := by
  rfl

/-- `polyToVec` is a left inverse to `vecToPoly`. -/
@[simp]
theorem polyToVec_vecToPoly {L : ℕ} (v : Fin L → ZMod 2) :
    polyToVec L (vecToPoly v) = v := by
  ext j
  rw [polyToVec_apply, coeff_vecToPoly]
  simp [j.isLt]

/-- `vecToPoly` is injective. -/
theorem vecToPoly_injective (L : ℕ) : Function.Injective (@vecToPoly L) := by
  intro u v h
  have h' := congrArg (polyToVec L) h
  simpa using h'

/-- `vecToPoly (polyToVec L f) = f` whenever all coefficients of `f` at indices `≥ L` vanish. -/
theorem vecToPoly_polyToVec_of_coeff_eq_zero {L : ℕ} {f : (ZMod 2)[X]}
    (hf : ∀ k, L ≤ k → f.coeff k = 0) :
    vecToPoly (polyToVec L f) = f := by
  ext k
  rw [coeff_vecToPoly]
  split_ifs with h
  · rfl
  · exact (hf k (Nat.le_of_not_lt h)).symm

/-- `vecToPoly (polyToVec L f) = f` whenever `f.natDegree < L` (or `f = 0`). -/
theorem vecToPoly_polyToVec_of_natDegree_lt {L : ℕ} {f : (ZMod 2)[X]}
    (hf : f = 0 ∨ f.natDegree < L) :
    vecToPoly (polyToVec L f) = f := by
  apply vecToPoly_polyToVec_of_coeff_eq_zero
  intro k hk
  rcases hf with rfl | hlt
  · simp
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hlt hk)

/-- The Hamming weight of `polyToVec L f` is bounded above by `polyWeight f`. -/
theorem hammingNorm_polyToVec_le_polyWeight (L : ℕ) (f : (ZMod 2)[X]) :
    hammingNorm (polyToVec L f) ≤ polyWeight f := by
  classical
  unfold polyWeight hammingNorm
  calc
    (Finset.univ.filter fun j : Fin L ↦ polyToVec L f j ≠ 0).card
        = ((Finset.univ.filter fun j : Fin L ↦ f.coeff j ≠ 0).image Fin.val).card := by
          rw [Finset.card_image_of_injective _ Fin.val_injective]
          rfl
    _ ≤ f.support.card := by
          apply Finset.card_le_card
          intro k hk
          rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
          rw [Finset.mem_filter] at hj
          exact Polynomial.mem_support_iff.mpr hj.2

/-- The Hamming weight of `polyToVec L f` equals `polyWeight f` when all coefficients of `f` at
indices `≥ L` vanish. -/
theorem hammingNorm_polyToVec_eq_polyWeight {L : ℕ} {f : (ZMod 2)[X]}
    (hf : ∀ k, L ≤ k → f.coeff k = 0) :
    hammingNorm (polyToVec L f) = polyWeight f := by
  classical
  unfold polyWeight hammingNorm
  rw [← Finset.card_image_of_injective _ Fin.val_injective]
  congr 1
  ext k
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Polynomial.mem_support_iff, polyToVec_apply]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact hj
  · intro hk
    have hlt : k < L := by
      by_contra hge
      exact hk (hf k (Nat.le_of_not_lt hge))
    exact ⟨⟨k, hlt⟩, hk, rfl⟩

/-- The Hamming weight of a binary vector equals `polyWeight (vecToPoly v)`. -/
theorem hammingNorm_eq_polyWeight_vecToPoly {L : ℕ} (v : Fin L → ZMod 2) :
    hammingNorm v = polyWeight (vecToPoly v) := by
  have h := hammingNorm_polyToVec_eq_polyWeight (L := L) (f := vecToPoly v)
    (fun k hk ↦ coeff_vecToPoly_eq_zero v hk)
  simpa using h

/-- The Hamming weight of a binary polynomial equals the cardinality of its coefficient support. -/
theorem polyWeight_eq_card_support (f : (ZMod 2)[X]) : polyWeight f = f.support.card := by
  rfl

/-- The polynomial weight of `0` is `0`. -/
@[simp]
theorem polyWeight_zero : polyWeight 0 = 0 := by
  simp [polyWeight]

/-- Triangle inequality for `polyWeight` over `𝔽₂[X]`. -/
theorem polyWeight_add_le (f g : (ZMod 2)[X]) :
    polyWeight (f + g) ≤ polyWeight f + polyWeight g := by
  classical
  unfold polyWeight
  calc
    (f + g).support.card ≤ (f.support ∪ g.support).card :=
      Finset.card_le_card Polynomial.support_add
    _ ≤ f.support.card + g.support.card := Finset.card_union_le _ _

/-- `polyWeight` of a finite sum is at most the sum of the `polyWeight`s. -/
theorem polyWeight_sum_le {ι : Type*} (s : Finset ι) (f : ι → (ZMod 2)[X]) :
    polyWeight (∑ i ∈ s, f i) ≤ ∑ i ∈ s, polyWeight (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (polyWeight_add_le _ _) (Nat.add_le_add_left ih _)

/-- In `ZMod 2`, `a + a = 0`. -/
theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> rfl

/-- In `ZMod 2`, `-a = a`. -/
theorem zmod2_neg_eq (a : ZMod 2) : -a = a := by
  fin_cases a <;> rfl

/-- Over `ZMod 2`, polynomial addition is self-canceling: `f + f = 0`. -/
theorem poly_zmod2_add_self (f : (ZMod 2)[X]) : f + f = 0 := by
  ext k
  simp [zmod2_add_self]

/-- Over `ZMod 2`, `u + u = 0` for any vector `u`. -/
theorem vec_zmod2_add_self {ι : Type*} (u : ι → ZMod 2) : u + u = 0 := by
  ext i
  exact zmod2_add_self (u i)

/-! ### Interleaving and Deinterleaving (Section 2, Equations (1)–(2)) -/

/-- Helper index equivalence `(Fin L × Fin n) ≃ Fin (n * L)` placing time step `t` and branch `i`
at coordinate `t * n + i`. -/
private def interleaveIndexEquiv (n L : ℕ) : Fin L × Fin n ≃ Fin (n * L) where
  toFun p := ⟨p.1.val * n + p.2.val, by
    have h1 : p.1.val + 1 ≤ L := p.1.isLt
    have h2 : (p.1.val + 1) * n ≤ L * n := Nat.mul_le_mul_right n h1
    rw [Nat.mul_comm n L]
    calc
      p.1.val * n + p.2.val < p.1.val * n + n := Nat.add_lt_add_left p.2.isLt _
      _ = (p.1.val + 1) * n := by ring
      _ ≤ L * n := h2⟩
  invFun k :=
    have hn : 0 < n := by
      by_contra h
      have hn0 : n = 0 := Nat.eq_zero_of_not_pos h
      have hk := k.isLt
      simp [hn0] at hk
    (⟨k.val / n, by
      rw [Nat.div_lt_iff_lt_mul hn, Nat.mul_comm L n]
      exact k.isLt⟩,
     ⟨k.val % n, Nat.mod_lt _ hn⟩)
  left_inv p := by
    have hn : 0 < n := Nat.pos_of_ne_zero (by
      intro h0
      exact absurd p.2.isLt (by simp [h0]))
    ext
    · simp only
      rw [Nat.mul_comm p.1.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt p.2.isLt, add_zero]
    · simp only
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p.2.isLt]
  right_inv k := by
    have hn : 0 < n := by
      by_contra h
      have hn0 : n = 0 := Nat.eq_zero_of_not_pos h
      have hk := k.isLt
      simp [hn0] at hk
    ext
    simp only
    rw [Nat.mul_comm (k.val / n) n, Nat.div_add_mod]

/-- `n`-way interleaving of `n` binary vectors of length `L` into a length-`n * L` vector
(Section 2, Equation (1)): at position `t * n + i`, the output equals `vs i t`. -/
def interleave {n L : ℕ} (vs : Fin n → Fin L → ZMod 2) : Fin (n * L) → ZMod 2 :=
  fun k ↦ let p := (interleaveIndexEquiv n L).symm k; vs p.2 p.1

/-- Deinterleaving extraction of the `i`-th constituent vector of length `L` from an interleaved
vector of length `n * L` (Section 2, Equation (2)): extracts positions `i, n + i, 2n + i, ...`. -/
def deinterleave {n L : ℕ} (w : Fin (n * L) → ZMod 2) (i : Fin n) : Fin L → ZMod 2 :=
  fun t ↦ w (interleaveIndexEquiv n L (t, i))

/-- Explicit coordinate formula for `interleave` at `t * n + i`. -/
theorem interleave_apply_eq {n L : ℕ} (vs : Fin n → Fin L → ZMod 2) (t : Fin L) (i : Fin n)
    (h : t.val * n + i.val < n * L) :
    interleave vs ⟨t.val * n + i.val, h⟩ = vs i t := by
  have heq : (⟨t.val * n + i.val, h⟩ : Fin (n * L)) = interleaveIndexEquiv n L (t, i) := by
    ext
    rfl
  rw [heq, interleave, Equiv.symm_apply_apply]

/-- Explicit coordinate formula for `deinterleave`. -/
theorem deinterleave_apply_eq {n L : ℕ} (w : Fin (n * L) → ZMod 2) (i : Fin n) (t : Fin L)
    (h : t.val * n + i.val < n * L) :
    deinterleave w i t = w ⟨t.val * n + i.val, h⟩ := by
  rfl

/-- Deinterleaving an interleaved vector recovers each constituent component
(Section 2, Equation (2)). -/
@[simp]
theorem deinterleave_interleave {n L : ℕ} (vs : Fin n → Fin L → ZMod 2) (i : Fin n) :
    deinterleave (interleave vs) i = vs i := by
  ext t
  simp [deinterleave, interleave]

/-- Re-interleaving all deinterleaved components recovers the original vector. -/
@[simp]
theorem interleave_deinterleave {n L : ℕ} (w : Fin (n * L) → ZMod 2) :
    interleave (deinterleave w) = w := by
  ext k
  simp [interleave, deinterleave]

/-- `interleave` preserves `0`. -/
@[simp]
theorem interleave_zero (n L : ℕ) :
    interleave (0 : Fin n → Fin L → ZMod 2) = 0 := by
  ext k
  simp [interleave]

/-- `interleave` preserves addition. -/
@[simp]
theorem interleave_add {n L : ℕ} (u v : Fin n → Fin L → ZMod 2) :
    interleave (u + v) = interleave u + interleave v := by
  ext k
  simp [interleave]

/-- `interleave` preserves subtraction. -/
@[simp]
theorem interleave_sub {n L : ℕ} (u v : Fin n → Fin L → ZMod 2) :
    interleave (u - v) = interleave u - interleave v := by
  ext k
  simp [interleave]

/-- `deinterleave` preserves `0`. -/
@[simp]
theorem deinterleave_zero (n L : ℕ) (i : Fin n) :
    deinterleave (0 : Fin (n * L) → ZMod 2) i = 0 := by
  ext t
  simp [deinterleave]

/-- `deinterleave` preserves addition. -/
@[simp]
theorem deinterleave_add {n L : ℕ} (u v : Fin (n * L) → ZMod 2) (i : Fin n) :
    deinterleave (u + v) i = deinterleave u i + deinterleave v i := by
  ext t
  simp [deinterleave]

/-- `deinterleave` preserves subtraction. -/
@[simp]
theorem deinterleave_sub {n L : ℕ} (u v : Fin (n * L) → ZMod 2) (i : Fin n) :
    deinterleave (u - v) i = deinterleave u i - deinterleave v i := by
  ext t
  simp [deinterleave]

/-- Interleaving as a linear equivalence
`(Fin n → Fin L → ZMod 2) ≃ₗ[ZMod 2] (Fin (n * L) → ZMod 2)` (Section 2, Equations (1)–(2)). -/
def interleaveEquiv (n L : ℕ) :
    (Fin n → Fin L → ZMod 2) ≃ₗ[ZMod 2] (Fin (n * L) → ZMod 2) where
  toFun := interleave
  invFun := deinterleave
  left_inv vs := funext (deinterleave_interleave vs)
  right_inv := interleave_deinterleave
  map_add' := interleave_add
  map_smul' c vs := by
    ext k
    simp [interleave]

/-- Hamming weight of an interleaved vector equals the sum of component Hamming weights. -/
theorem hammingNorm_interleave {n L : ℕ} (vs : Fin n → Fin L → ZMod 2) :
    hammingNorm (interleave vs) = ∑ i : Fin n, hammingNorm (vs i) := by
  classical
  have h1 : hammingNorm (interleave vs) =
      (Finset.univ.filter fun p : Fin L × Fin n ↦ vs p.2 p.1 ≠ 0).card := by
    unfold hammingNorm
    refine Finset.card_bij (fun k _ ↦ (interleaveIndexEquiv n L).symm k) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact hk
    · intro a _ b _ hab
      exact (interleaveIndexEquiv n L).symm.injective hab
    · intro p hp
      refine ⟨interleaveIndexEquiv n L p, ?_, Equiv.symm_apply_apply _ _⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      simpa [interleave] using hp
  rw [h1]
  have h2 : (Finset.univ.filter fun p : Fin L × Fin n ↦ vs p.2 p.1 ≠ 0).card =
      ∑ i : Fin n, (Finset.univ.filter fun t : Fin L ↦ vs i t ≠ 0).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp [hp]
    · intro a _ b _ hab
      rcases a with ⟨a1, a2⟩
      rcases b with ⟨b1, b2⟩
      cases hab
      rfl
    · intro q hq
      rcases q with ⟨i, t⟩
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hq
      exact ⟨(t, i), by simp [hq], rfl⟩
  rw [h2]
  rfl

/-- Hamming weight of a vector equals the sum of Hamming weights of its deinterleaved components. -/
theorem hammingNorm_eq_sum_deinterleave {n L : ℕ} (w : Fin (n * L) → ZMod 2) :
    hammingNorm w = ∑ i : Fin n, hammingNorm (deinterleave w i) := by
  conv_lhs => rw [← interleave_deinterleave w]
  exact hammingNorm_interleave (deinterleave w)

/-- Hamming distance of interleaved vectors equals the sum of component Hamming distances. -/
theorem hammingDist_interleave {n L : ℕ} (u v : Fin n → Fin L → ZMod 2) :
    hammingDist (interleave u) (interleave v) = ∑ i : Fin n, hammingDist (u i) (v i) := by
  have hsub : -interleave u + interleave v = interleave (v - u) := by
    rw [← sub_eq_neg_add, ← interleave_sub]
  rw [hammingDist_eq_hammingNorm, hsub, hammingNorm_interleave]
  congr 1
  ext i
  rw [hammingDist_eq_hammingNorm, ← sub_eq_neg_add]
  rfl

/-! ### Convolutional Code Generator Matrices (Section 2, Equations (3)–(9)) -/

/-- The `K × n(K + mem)` binary scalar generator matrix associated with a rate-`1/n` convolutional
code defined by generator polynomials `gens : Fin n → 𝔽₂[X]` of memory at most `mem`
(Section 2, Equations (5) and (9)). Row `r` places the `1 × n` coefficient block `g_d` at column
block `r + d` for `0 ≤ d ≤ mem`. -/
noncomputable def convGeneratorMatrix {n : ℕ} (K mem : ℕ) (gens : Fin n → (ZMod 2)[X]) :
    Matrix (Fin K) (Fin (n * (K + mem))) (ZMod 2) :=
  Matrix.of fun r c ↦
    let p := (interleaveIndexEquiv n (K + mem)).symm c
    if r.val ≤ p.1.val ∧ p.1.val - r.val ≤ mem then
      (gens p.2).coeff (p.1.val - r.val)
    else
      0

/-- Entry formula for `convGeneratorMatrix` at column index `t * n + i`. -/
theorem convGeneratorMatrix_apply_block {n : ℕ} (K mem : ℕ) (gens : Fin n → (ZMod 2)[X])
    (r : Fin K) (t : Fin (K + mem)) (i : Fin n) (h : t.val * n + i.val < n * (K + mem)) :
    convGeneratorMatrix K mem gens r ⟨t.val * n + i.val, h⟩ =
      if r.val ≤ t.val ∧ t.val - r.val ≤ mem then (gens i).coeff (t.val - r.val) else 0 := by
  have heq : (⟨t.val * n + i.val, h⟩ : Fin (n * (K + mem))) =
      interleaveIndexEquiv n (K + mem) (t, i) := by
    ext
    rfl
  rw [heq, convGeneratorMatrix, Matrix.of_apply, Equiv.symm_apply_apply]

/-- The high-memory product polynomial matrix
`G_{PQ}(x) = [p_0(x) q_0(x), ..., p_{n-1}(x) q_{n-1}(x)]` (Section 2, Equation (8)). -/
noncomputable def highMemoryPolys {n : ℕ} (pPolys qPolys : Fin n → (ZMod 2)[X]) :
    Fin n → (ZMod 2)[X] :=
  fun i ↦ pPolys i * qPolys i

/-- Degree bound for the high-memory product polynomials `p_i(x) q_i(x)`. -/
theorem natDegree_highMemoryPolys_le {n p q : ℕ} {pPolys qPolys : Fin n → (ZMod 2)[X]}
    (hp : ∀ i, (pPolys i).natDegree ≤ p) (hq : ∀ i, (qPolys i).natDegree ≤ q) (i : Fin n) :
    (highMemoryPolys pPolys qPolys i).natDegree ≤ p + q := by
  unfold highMemoryPolys
  exact le_trans (Polynomial.natDegree_mul_le) (Nat.add_le_add (hp i) (hq i))

/-- Fundamental equivalence between scalar matrix multiplication `m ᵥ* G` and interleaved
polynomial multiplication `m(x) * g_i(x)` (Section 2, Equations (5), (8)–(9), and Section 8). -/
theorem vecMul_convGeneratorMatrix {n K mem : ℕ} {gens : Fin n → (ZMod 2)[X]}
    (hdeg : ∀ i, (gens i).natDegree ≤ mem) (m : Fin K → ZMod 2) :
    m ᵥ* convGeneratorMatrix K mem gens =
      interleave (fun i ↦ polyToVec (K + mem) (vecToPoly m * gens i)) := by
  ext c
  set p := (interleaveIndexEquiv n (K + mem)).symm c
  have hc : c = interleaveIndexEquiv n (K + mem) p := (Equiv.apply_symm_apply _ c).symm
  rw [hc, Matrix.vecMul, dotProduct, interleave, Equiv.symm_apply_apply, polyToVec_apply,
    Polynomial.coeff_mul]
  have hL :
      (∑ r : Fin K,
          m r * convGeneratorMatrix K mem gens r (interleaveIndexEquiv n (K + mem) p)) =
      ∑ r : Fin K,
        if r.val ≤ p.1.val then m r * (gens p.2).coeff (p.1.val - r.val) else 0 := by
    apply Finset.sum_congr rfl
    intro r _
    simp only [convGeneratorMatrix, Matrix.of_apply, Equiv.symm_apply_apply]
    by_cases hle : r.val ≤ p.1.val
    · by_cases hmem : p.1.val - r.val ≤ mem
      · simp [hle, hmem]
      · have hgt : (gens p.2).natDegree < p.1.val - r.val :=
          lt_of_le_of_lt (hdeg p.2) (Nat.lt_of_not_le hmem)
        simp [hle, hmem, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
    · simp [hle]
  rw [hL, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ (vecToPoly m).coeff a * (gens p.2).coeff b)]
  rw [← Finset.sum_filter]
  refine (Finset.sum_bij_ne_zero (fun (r : Fin K) _ _ ↦ r.val) ?_ ?_ ?_ ?_).symm.symm
  · intro r hr _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    exact Finset.mem_range_succ_iff.mpr hr
  · intro a _ _ b _ _ hab
    exact Fin.ext hab
  · intro a ha hne
    have hltK : a < K := by
      by_contra hge
      have h0 : (vecToPoly m).coeff a = 0 := coeff_vecToPoly_eq_zero m (Nat.le_of_not_lt hge)
      exact hne (by simp [h0])
    have hale : a ≤ p.1.val := Finset.mem_range_succ_iff.mp ha
    refine ⟨⟨a, hltK⟩, by simp [hale], ?_, rfl⟩
    simpa [coeff_vecToPoly, hltK] using hne
  · intro r _ _
    simp [coeff_vecToPoly, r.isLt]

/-- Deinterleaving `m ᵥ* convGeneratorMatrix K mem gens` yields the `i`-th polynomial product
`m(x) * gens i` (Section 2, Equation (5) and (9)). -/
theorem deinterleave_vecMul_convGeneratorMatrix {n K mem : ℕ} {gens : Fin n → (ZMod 2)[X]}
    (hdeg : ∀ i, (gens i).natDegree ≤ mem) (m : Fin K → ZMod 2) (i : Fin n) :
    deinterleave (m ᵥ* convGeneratorMatrix K mem gens) i =
      polyToVec (K + mem) (vecToPoly m * gens i) := by
  rw [vecMul_convGeneratorMatrix hdeg, deinterleave_interleave]

/-- Polynomial form of the `i`-th deinterleaved branch of `m ᵥ* convGeneratorMatrix K mem gens`. -/
theorem vecToPoly_deinterleave_vecMul_convGeneratorMatrix {n K mem : ℕ}
    {gens : Fin n → (ZMod 2)[X]} (hdeg : ∀ i, (gens i).natDegree ≤ mem)
    (m : Fin K → ZMod 2) (i : Fin n) :
    vecToPoly (deinterleave (m ᵥ* convGeneratorMatrix K mem gens) i) =
      vecToPoly m * gens i := by
  rw [deinterleave_vecMul_convGeneratorMatrix hdeg]
  apply vecToPoly_polyToVec_of_coeff_eq_zero
  intro k hk
  by_cases hm : vecToPoly m = 0
  · simp [hm]
  · by_cases hg : gens i = 0
    · simp [hg]
    · have hKpos : 0 < K := by
        by_contra h0
        have hK0 : K = 0 := Nat.eq_zero_of_not_pos h0
        subst hK0
        exact hm (by ext d; simp [coeff_vecToPoly])
      have hdegM : (vecToPoly m).natDegree < K := natDegree_vecToPoly_lt hKpos m
      have hdegProd : (vecToPoly m * gens i).natDegree < K + mem := by
        calc
          (vecToPoly m * gens i).natDegree ≤ (vecToPoly m).natDegree + (gens i).natDegree :=
            Polynomial.natDegree_mul_le
          _ < K + mem := Nat.add_lt_add_of_lt_of_le hdegM (hdeg i)
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hdegProd hk)

/-- Injectivity of encoding `m ↦ m ᵥ* G` whenever at least one constituent polynomial is nonzero. -/
theorem vecMul_convGeneratorMatrix_injective {n K mem : ℕ} {gens : Fin n → (ZMod 2)[X]}
    (hdeg : ∀ i, (gens i).natDegree ≤ mem) (hnz : ∃ i, gens i ≠ 0) :
    Function.Injective (convGeneratorMatrix K mem gens).vecMul := by
  rcases hnz with ⟨i₀, hi₀⟩
  intro m₁ m₂ hm
  have h1 := congrArg (fun w ↦ vecToPoly (deinterleave w i₀)) hm
  simp only [vecToPoly_deinterleave_vecMul_convGeneratorMatrix hdeg] at h1
  have hpoly : vecToPoly m₁ = vecToPoly m₂ := mul_right_cancel₀ hi₀ h1
  exact vecToPoly_injective K hpoly

/-- Full row rank of `convGeneratorMatrix` whenever at least one constituent polynomial is nonzero
(Section 3 and Section 6, "Rank Preservation"). -/
theorem convGeneratorMatrix_rank {n K mem : ℕ} {gens : Fin n → (ZMod 2)[X]}
    (hdeg : ∀ i, (gens i).natDegree ≤ mem) (hnz : ∃ i, gens i ≠ 0) :
    (convGeneratorMatrix K mem gens).rank = K := by
  have h := (Matrix.rank_eq_card_iff_vecMul_injective (convGeneratorMatrix K mem gens)).mpr
    (vecMul_convGeneratorMatrix_injective hdeg hnz)
  simpa using h

/-- The code generated by `convGeneratorMatrix` has dimension `K` whenever some constituent
polynomial is nonzero. -/
theorem finrank_generatedBy_convGeneratorMatrix {n K mem : ℕ} {gens : Fin n → (ZMod 2)[X]}
    (hdeg : ∀ i, (gens i).natDegree ≤ mem) (hnz : ∃ i, gens i ≠ 0) :
    Module.finrank (ZMod 2) (convGeneratorMatrix K mem gens).generatedBy = K := by
  rw [Matrix.finrank_generatedBy, convGeneratorMatrix_rank hdeg hnz]

/-- The run-length of a binary vector `v` (Section 2, line 125; Section 8, line 479):
the length `j_max - j_min + 1` of the shortest contiguous subvector containing all `1`s,
and `0` if `v = 0`. -/
def rowRunLength {N : ℕ} (v : Fin N → ZMod 2) : ℕ :=
  let s := Finset.univ.filter fun j : Fin N ↦ v j ≠ 0
  if h : s.Nonempty then
    (s.max' h).val - (s.min' h).val + 1
  else
    0

/-- The run-length of the zero vector is `0`. -/
@[simp]
theorem rowRunLength_zero (N : ℕ) : rowRunLength (0 : Fin N → ZMod 2) = 0 := by
  simp [rowRunLength]

/-- Exact run-length formula when `lo` and `hi` are the minimum and maximum nonzero positions of
`v`: `rowRunLength v = hi - lo + 1`. -/
theorem rowRunLength_eq_of_bounds {N : ℕ} {v : Fin N → ZMod 2} {lo hi : Fin N}
    (hlo : v lo ≠ 0) (hhi : v hi ≠ 0) (hb : ∀ j : Fin N, v j ≠ 0 → lo ≤ j ∧ j ≤ hi) :
    rowRunLength v = hi.val - lo.val + 1 := by
  unfold rowRunLength
  set s := Finset.univ.filter fun j : Fin N ↦ v j ≠ 0
  have hsLo : lo ∈ s := by simp [s, hlo]
  have hsHi : hi ∈ s := by simp [s, hhi]
  have hne : s.Nonempty := ⟨lo, hsLo⟩
  have hmin : s.min' hne = lo := by
    apply le_antisymm
    · exact Finset.min'_le s lo hsLo
    · exact Finset.le_min' s hne lo fun j hj ↦ (hb j (Finset.mem_filter.mp hj).2).1
  have hmax : s.max' hne = hi := by
    apply le_antisymm
    · exact Finset.max'_le s hne hi fun j hj ↦ (hb j (Finset.mem_filter.mp hj).2).2
    · exact Finset.le_max' s hi hsHi
  simp only [hne, ↓reduceDIte, hmin, hmax]

/-! ### Cyclic Redundancy Check (Section 3, Section 4 Step 2, Section 5 Step 6) -/

/-- Polynomial-level CRC encoding: `x^r * m(x) + ((x^r * m(x)) mod r(x))` over `𝔽₂[X]`
(Section 4, Step 2). -/
noncomputable def crcEncodePoly (rDeg : ℕ) (crcPoly mPoly : (ZMod 2)[X]) : (ZMod 2)[X] :=
  X ^ rDeg * mPoly + (X ^ rDeg * mPoly) % crcPoly

/-- Vector-level CRC encoding appending `rDeg` remainder bits to a length-`K - rDeg` plaintext to
form a length-`K` vector `m_r` (Section 4, Step 2). The remainder occupies indices
`0, ..., rDeg - 1` and the plaintext occupies indices `rDeg, ..., K - 1`. -/
noncomputable def crcEncode {K rDeg : ℕ} (crcPoly : (ZMod 2)[X])
    (m : Fin (K - rDeg) → ZMod 2) : Fin K → ZMod 2 :=
  polyToVec K (crcEncodePoly rDeg crcPoly (vecToPoly m))

/-- Discard the `rDeg` low-order CRC bits from `m_r` to recover the length-`(K - rDeg)` plaintext
(Section 5, Step 6). -/
def crcStrip {K rDeg : ℕ} (mr : Fin K → ZMod 2) : Fin (K - rDeg) → ZMod 2 :=
  fun i ↦ mr ⟨i.val + rDeg, by omega⟩

/-- CRC verification predicate: `m_r(x) mod r(x) = 0` (Section 5, Step 6, Equation (28)). -/
def crcValid {K : ℕ} (crcPoly : (ZMod 2)[X]) (mr : Fin K → ZMod 2) : Prop :=
  vecToPoly mr % crcPoly = 0

/-- Divisibility characterization of CRC validity: `m_r` passes CRC iff `r(x) ∣ m_r(x)`. -/
theorem crcValid_iff_dvd {K : ℕ} (crcPoly : (ZMod 2)[X]) (mr : Fin K → ZMod 2) :
    crcValid crcPoly mr ↔ crcPoly ∣ vecToPoly mr :=
  EuclideanDomain.mod_eq_zero

/-- The polynomial `crcEncodePoly rDeg crcPoly mPoly` is always divisible by `crcPoly` over `𝔽₂[X]`
(Section 5, Step 6). -/
theorem crcEncodePoly_mod_eq_zero (rDeg : ℕ) (crcPoly mPoly : (ZMod 2)[X]) :
    crcEncodePoly rDeg crcPoly mPoly % crcPoly = 0 := by
  unfold crcEncodePoly
  rw [EuclideanDomain.mod_eq_zero]
  have hdiv := EuclideanDomain.div_add_mod (X ^ rDeg * mPoly) crcPoly
  refine ⟨(X ^ rDeg * mPoly) / crcPoly, ?_⟩
  have hsub : X ^ rDeg * mPoly + (X ^ rDeg * mPoly) % crcPoly =
      crcPoly * ((X ^ rDeg * mPoly) / crcPoly) := by
    calc
      X ^ rDeg * mPoly + (X ^ rDeg * mPoly) % crcPoly
          = (crcPoly * ((X ^ rDeg * mPoly) / crcPoly) + (X ^ rDeg * mPoly) % crcPoly) +
              (X ^ rDeg * mPoly) % crcPoly := by rw [hdiv]
      _ = crcPoly * ((X ^ rDeg * mPoly) / crcPoly) +
            ((X ^ rDeg * mPoly) % crcPoly + (X ^ rDeg * mPoly) % crcPoly) := add_assoc _ _ _
      _ = crcPoly * ((X ^ rDeg * mPoly) / crcPoly) := by
          rw [poly_zmod2_add_self, add_zero]
  exact hsub

/-- Degree bound for `crcEncodePoly`: coefficients at indices `≥ K` vanish when `rDeg ≤ K` and
`crcPoly.natDegree = rDeg` with `crcPoly ≠ 0`. -/
theorem coeff_crcEncodePoly_eq_zero {K rDeg : ℕ} {crcPoly : (ZMod 2)[X]}
    (hK : rDeg ≤ K) (hdeg : crcPoly.natDegree = rDeg) (hcr : crcPoly ≠ 0)
    (m : Fin (K - rDeg) → ZMod 2) {k : ℕ} (hk : K ≤ k) :
    (crcEncodePoly rDeg crcPoly (vecToPoly m)).coeff k = 0 := by
  unfold crcEncodePoly
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul']
  have h1 : (if rDeg ≤ k then (vecToPoly m).coeff (k - rDeg) else 0) = 0 := by
    split_ifs with hle
    · exact coeff_vecToPoly_eq_zero m (by omega)
    · rfl
  have h2 : ((X ^ rDeg * vecToPoly m) % crcPoly).coeff k = 0 := by
    by_cases hrem : (X ^ rDeg * vecToPoly m) % crcPoly = 0
    · simp [hrem]
    · have hlt := Polynomial.degree_mod_lt (X ^ rDeg * vecToPoly m) hcr
      have hnat : ((X ^ rDeg * vecToPoly m) % crcPoly).natDegree < crcPoly.natDegree := by
        rw [Polynomial.degree_eq_natDegree hrem, Polynomial.degree_eq_natDegree hcr] at hlt
        exact WithBot.coe_lt_coe.mp hlt
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [h1, h2, add_zero]

/-- `vecToPoly` of `crcEncode` equals `crcEncodePoly`. -/
theorem vecToPoly_crcEncode {K rDeg : ℕ} {crcPoly : (ZMod 2)[X]}
    (hK : rDeg ≤ K) (hdeg : crcPoly.natDegree = rDeg) (hcr : crcPoly ≠ 0)
    (m : Fin (K - rDeg) → ZMod 2) :
    vecToPoly (crcEncode (K := K) (rDeg := rDeg) crcPoly m) =
      crcEncodePoly rDeg crcPoly (vecToPoly m) := by
  unfold crcEncode
  exact vecToPoly_polyToVec_of_coeff_eq_zero
    (fun k hk ↦ coeff_crcEncodePoly_eq_zero hK hdeg hcr m hk)

/-- Coordinatewise formula for `crcEncode`. -/
theorem crcEncode_apply {K rDeg : ℕ} (crcPoly : (ZMod 2)[X])
    (m : Fin (K - rDeg) → ZMod 2) (k : Fin K) :
    crcEncode (K := K) (rDeg := rDeg) crcPoly m k =
      (X ^ rDeg * vecToPoly m + (X ^ rDeg * vecToPoly m) % crcPoly).coeff k.val := by
  rfl

/-- Every CRC-encoded plaintext passes the CRC remainder check (Section 5, Step 6, Eq. (28)). -/
theorem crcValid_crcEncode {K rDeg : ℕ} {crcPoly : (ZMod 2)[X]}
    (hK : rDeg ≤ K) (hdeg : crcPoly.natDegree = rDeg) (hcr : crcPoly ≠ 0)
    (m : Fin (K - rDeg) → ZMod 2) :
    crcValid crcPoly (crcEncode (K := K) (rDeg := rDeg) crcPoly m) := by
  unfold crcValid
  rw [vecToPoly_crcEncode hK hdeg hcr]
  exact crcEncodePoly_mod_eq_zero rDeg crcPoly (vecToPoly m)

/-- Stripping the `rDeg` CRC bits from `crcEncode crcPoly m` recovers the exact plaintext `m`
(Section 4 Step 2 and Section 5 Step 6). -/
theorem crcStrip_crcEncode {K rDeg : ℕ} {crcPoly : (ZMod 2)[X]}
    (hdeg : crcPoly.natDegree = rDeg) (hcr : crcPoly ≠ 0)
    (m : Fin (K - rDeg) → ZMod 2) :
    crcStrip (crcEncode (K := K) (rDeg := rDeg) crcPoly m) = m := by
  ext i
  simp only [crcStrip, crcEncode, polyToVec_apply, crcEncodePoly, Polynomial.coeff_add,
    Polynomial.coeff_X_pow_mul']
  have hle : rDeg ≤ i.val + rDeg := Nat.le_add_left rDeg i.val
  have hterm : (if rDeg ≤ i.val + rDeg then (vecToPoly m).coeff (i.val + rDeg - rDeg) else 0) =
      m i := by
    simp [hle, coeff_vecToPoly, i.isLt]
  rw [hterm]
  have hrem0 : ((X ^ rDeg * vecToPoly m) % crcPoly).coeff (i.val + rDeg) = 0 := by
    by_cases hrem : (X ^ rDeg * vecToPoly m) % crcPoly = 0
    · simp [hrem]
    · have hlt := Polynomial.degree_mod_lt (X ^ rDeg * vecToPoly m) hcr
      have hnat : ((X ^ rDeg * vecToPoly m) % crcPoly).natDegree < crcPoly.natDegree := by
        rw [Polynomial.degree_eq_natDegree hrem, Polynomial.degree_eq_natDegree hcr] at hlt
        exact WithBot.coe_lt_coe.mp hlt
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [hrem0, add_zero]

/-- Any corrupted word `m_r + δ` whose error polynomial `δ(x)` is not divisible by `r(x)` fails
CRC validation (Section 3 and Section 5, Step 6). -/
theorem not_crcValid_add_of_not_dvd {K : ℕ} {crcPoly : (ZMod 2)[X]}
    {mr δ : Fin K → ZMod 2} (hvalid : crcValid crcPoly mr)
    (hndvd : ¬ crcPoly ∣ vecToPoly δ) :
    ¬ crcValid crcPoly (mr + δ) := by
  intro hbad
  apply hndvd
  unfold crcValid at hvalid hbad
  have hdvd1 : crcPoly ∣ vecToPoly mr := EuclideanDomain.mod_eq_zero.mp hvalid
  have hdvd2 : crcPoly ∣ vecToPoly mr + vecToPoly δ := by
    rw [← vecToPoly_add]
    exact EuclideanDomain.mod_eq_zero.mp hbad
  exact (dvd_add_right hdvd1).mp hdvd2

/-- Every nonzero burst error `δ(x) = X^k * b(x)` of burst width `natDegree b < natDegree r` is
detected by any CRC polynomial `r(x)` with nonzero constant term `r(0) ≠ 0` (Section 3). -/
theorem crc_detects_burst_error {K : ℕ} {crcPoly b : (ZMod 2)[X]} {mr δ : Fin K → ZMod 2}
    (hvalid : crcValid crcPoly mr) (hc0 : crcPoly.coeff 0 ≠ 0)
    (hbne : b ≠ 0) (hbdeg : b.natDegree < crcPoly.natDegree)
    {k : ℕ} (hδ : vecToPoly δ = X ^ k * b) :
    ¬ crcValid crcPoly (mr + δ) := by
  apply not_crcValid_add_of_not_dvd hvalid
  rw [hδ]
  intro hdvd
  have hcop : IsCoprime crcPoly (X ^ k) := by
    apply IsCoprime.pow_right
    have hndvdX : ¬ (X : (ZMod 2)[X]) ∣ crcPoly := by
      intro hx
      rcases hx with ⟨g, hg⟩
      have h0 : crcPoly.coeff 0 = 0 := by
        rw [hg, Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul]
      exact hc0 h0
    have hirr : Irreducible (X : (ZMod 2)[X]) := Polynomial.irreducible_X
    exact (hirr.coprime_iff_not_dvd.mpr hndvdX).symm
  have hdvdB : crcPoly ∣ b := hcop.dvd_of_dvd_mul_left hdvd
  have hle : crcPoly.natDegree ≤ b.natDegree := Polynomial.natDegree_le_of_dvd hdvdB hbne
  omega

/-- Every single-bit error `Pi.single j 1` is detected by any CRC polynomial `r(x)` of positive
degree with `r(0) ≠ 0` (Section 3). -/
theorem crc_detects_single_bit_error {K : ℕ} {crcPoly : (ZMod 2)[X]} {mr : Fin K → ZMod 2}
    (hvalid : crcValid crcPoly mr) (hc0 : crcPoly.coeff 0 ≠ 0) (hpos : 0 < crcPoly.natDegree)
    (j : Fin K) :
    ¬ crcValid crcPoly (mr + Pi.single j 1) := by
  refine crc_detects_burst_error hvalid hc0 one_ne_zero (by simpa using hpos) (k := j.val) ?_
  ext d
  rw [coeff_vecToPoly, mul_one, Polynomial.coeff_X_pow]
  split_ifs with hlt heq heq
  · simp [heq]
  · simp [Fin.ext_iff, heq]
  · exact absurd (heq ▸ j.isLt) hlt
  · rfl

/-! ### Masked High-Memory Convolutional Code Key Construction (Section 3, Equations (10)–(13)) -/

/-- Complete private and derived public key structure for a rate-`1/n` noise-enhanced high-memory
masked convolutional code (MCC) with plaintext+CRC dimension `K`, base memory `p`, high-memory
degree bound `q`, and masking rank parameter `l` (Section 3, Equations (10)–(13)). -/
@[ext]
structure MCCKey (n K p q l : ℕ) where
  /-- Base rate-`1/n` convolutional code generator polynomials `G_P(x)` (Equation (4)). -/
  pPolys : Fin n → (ZMod 2)[X]
  /-- Each base generator polynomial has degree at most `p` (Equation (3)). -/
  hpDeg : ∀ i, (pPolys i).natDegree ≤ p
  /-- High-memory multiplier polynomials `G_Q(x)` (Equation (7)). -/
  qPolys : Fin n → (ZMod 2)[X]
  /-- Each high-memory polynomial has degree at most `q` (Equation (6)). -/
  hqDeg : ∀ i, (qPolys i).natDegree ≤ q
  /-- Each high-memory polynomial is nonzero so polynomial division is well-defined. -/
  hqNeZero : ∀ i, qPolys i ≠ 0
  /-- The `l` masking basis vectors `ℒ` in `𝔽₂^N` where `N = n(K + p + q)` (Equation (10)). -/
  maskBasis : Fin l → Fin (n * (K + (p + q))) → ZMod 2
  /-- Row selection coefficients specifying each row of `G̃` as a linear combination of `ℒ`. -/
  maskRows : Fin K → Fin l → ZMod 2
  /-- Random nonsingular `K × K` binary scrambling matrix `S` (Equation (11)). -/
  scramble : Matrix (Fin K) (Fin K) (ZMod 2)
  /-- Invertibility of `S`. -/
  hScramble : IsUnit scramble
  /-- Random coordinate permutation `π ∈ S_N` defining the permutation matrix `R` (Eq. (11)). -/
  perm : Equiv.Perm (Fin (n * (K + (p + q))))

/-- Public key `{G, e, r}` published by the recipient (Section 3, Equation (12)). -/
@[ext]
structure MCCPublicKey (K N : ℕ) where
  /-- Public `K × N` binary generator matrix `G = S(G_{PQ} + G̃)R`. -/
  genMatrix : Matrix (Fin K) (Fin N) (ZMod 2)
  /-- Nominal ciphertext bit-flip probability `e ∈ [0, 1]`. -/
  errorProb : ℝ
  /-- Degree-`r` binary CRC polynomial `r(x)`. -/
  crcPoly : (ZMod 2)[X]

namespace MCCKey

variable {n K p q l : ℕ} (key : MCCKey n K p q l)

/-- The base convolutional scalar generator matrix `G_P ∈ 𝔽₂^{K × n(K + p)}` (Equation (5)). -/
noncomputable def baseGenMatrix : Matrix (Fin K) (Fin (n * (K + p))) (ZMod 2) :=
  convGeneratorMatrix K p key.pPolys

/-- The high-memory product polynomials `G_{PQ}(x)` (Equation (8)). -/
noncomputable def highMemPolys : Fin n → (ZMod 2)[X] :=
  highMemoryPolys key.pPolys key.qPolys

/-- The finite-dimensional high-memory scalar generator matrix `G_{PQ} ∈ 𝔽₂^{K × n(K + p + q)}`
(Equation (9)). -/
noncomputable def highMemGenMatrix : Matrix (Fin K) (Fin (n * (K + (p + q)))) (ZMod 2) :=
  convGeneratorMatrix K (p + q) key.highMemPolys

/-- The linear span `LS(ℒ) ⊆ 𝔽₂^N` of the `l` masking vectors (Equation (10)). -/
def maskSpan : Submodule (ZMod 2) (Fin (n * (K + (p + q))) → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range key.maskBasis)

/-- The `K × N` masking matrix `G̃` whose rows lie in `LS(ℒ)` (Section 3). -/
def maskMatrix : Matrix (Fin K) (Fin (n * (K + (p + q)))) (ZMod 2) :=
  Matrix.of fun r c ↦ ∑ j : Fin l, key.maskRows r j * key.maskBasis j c

/-- The `N × N` binary permutation matrix `R` induced by `key.perm` (Equation (11)). -/
def permMatrix : Matrix (Fin (n * (K + (p + q)))) (Fin (n * (K + (p + q)))) (ZMod 2) :=
  key.perm.permMatrix (ZMod 2)

/-- The public generator matrix `G = S (G_{PQ} + G̃) R` (Section 3, Equation (11)). -/
noncomputable def publicGenMatrix : Matrix (Fin K) (Fin (n * (K + (p + q)))) (ZMod 2) :=
  key.scramble * (key.highMemGenMatrix + key.maskMatrix) * key.permMatrix

/-- The unmasked base convolutional linear code `Im(G_P)` as a `TauCeti.LinearCode`. -/
noncomputable def baseCode : TauCeti.LinearCode (ZMod 2) (Fin (n * (K + p))) :=
  key.baseGenMatrix.generatedBy

/-- The public masked convolutional linear code `Im(G)` as a `TauCeti.LinearCode`. -/
noncomputable def publicCode : TauCeti.LinearCode (ZMod 2) (Fin (n * (K + (p + q)))) :=
  key.publicGenMatrix.generatedBy

/-- Extract the public key `{G, e, r}` (Equation (12)) from `key`, error probability `e`, and
CRC polynomial `r`. -/
noncomputable def toPublicKey (e : ℝ) (crcPoly : (ZMod 2)[X]) :
    MCCPublicKey K (n * (K + (p + q))) :=
  ⟨key.publicGenMatrix, e, crcPoly⟩

/-- The inverse of the scrambling matrix `S`. -/
noncomputable def scrambleInv : Matrix (Fin K) (Fin K) (ZMod 2) :=
  (key.hScramble.unit⁻¹ : Matrix (Fin K) (Fin K) (ZMod 2))

/-- `S * S⁻¹ = 1`. -/
@[simp]
theorem scramble_mul_scrambleInv : key.scramble * key.scrambleInv = 1 := by
  unfold scrambleInv
  simpa using key.hScramble.unit.mul_inv

/-- `S⁻¹ * S = 1`. -/
@[simp]
theorem scrambleInv_mul_scramble : key.scrambleInv * key.scramble = 1 := by
  unfold scrambleInv
  simpa using key.hScramble.unit.inv_mul

/-- Every row of `G̃` lies in the linear span `LS(ℒ)`. -/
theorem row_maskMatrix_mem_maskSpan (r : Fin K) :
    key.maskMatrix.row r ∈ key.maskSpan := by
  have hrow : key.maskMatrix.row r = ∑ j : Fin l, key.maskRows r j • key.maskBasis j := by
    ext c
    simp [maskMatrix, Matrix.row_apply]
  rw [hrow]
  exact Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))

/-- For every vector `u ∈ 𝔽₂^K`, `u ᵥ* G̃ ∈ LS(ℒ)` (Section 5, Equation (20)). -/
theorem vecMul_maskMatrix_mem_maskSpan (u : Fin K → ZMod 2) :
    u ᵥ* key.maskMatrix ∈ key.maskSpan := by
  have hu : u ᵥ* key.maskMatrix = ∑ r : Fin K, u r • key.maskMatrix.row r := by
    ext c
    simp [Matrix.vecMul, dotProduct, Matrix.row_apply]
  rw [hu]
  exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (key.row_maskMatrix_mem_maskSpan r)

/-- Degree bound for the high-memory polynomials of `key`. -/
theorem natDegree_highMemPolys_le (i : Fin n) :
    (key.highMemPolys i).natDegree ≤ p + q :=
  natDegree_highMemoryPolys_le key.hpDeg key.hqDeg i

/-- The cardinality of the linear span `LS(ℒ)` is at most `2^l` (Section 3, Equation (10)). -/
theorem natCard_maskSpan_le : Nat.card key.maskSpan ≤ 2 ^ l := by
  let φ : (Fin l → ZMod 2) →ₗ[ZMod 2] (Fin (n * (K + (p + q))) → ZMod 2) :=
    Fintype.linearCombination (ZMod 2) key.maskBasis
  have hrange : LinearMap.range φ = key.maskSpan := by
    simp [φ, maskSpan]
  have hsurj : Function.Surjective (φ.rangeRestrict) := LinearMap.surjective_rangeRestrict φ
  have hcard : Nat.card (LinearMap.range φ) ≤ Nat.card (Fin l → ZMod 2) :=
    Nat.card_le_card_of_surjective _ hsurj
  rw [hrange] at hcard
  simpa [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card] using hcard

/-- When the `l` basis vectors `ℒ` are linearly independent, `|LS(ℒ)| = 2^l` (Equation (10)). -/
theorem natCard_maskSpan_eq (hli : LinearIndependent (ZMod 2) key.maskBasis) :
    Nat.card key.maskSpan = 2 ^ l := by
  let b : Module.Basis (Fin l) (ZMod 2) key.maskSpan := Module.Basis.span hli
  have heq : Nat.card key.maskSpan = Nat.card (Fin l → ZMod 2) :=
    Nat.card_congr b.equivFun.toEquiv
  rw [heq]
  simp [Nat.card_eq_fintype_card, ZMod.card]

/-- The masking matrix `G̃` has rank at most `l` (Section 3 and Section 6). -/
theorem rank_maskMatrix_le : key.maskMatrix.rank ≤ l := by
  rw [← Matrix.finrank_generatedBy]
  have hle : key.maskMatrix.generatedBy ≤ key.maskSpan := by
    rw [Matrix.generatedBy_le_iff]
    exact key.row_maskMatrix_mem_maskSpan
  calc
    Module.finrank (ZMod 2) key.maskMatrix.generatedBy
        ≤ Module.finrank (ZMod 2) key.maskSpan := Submodule.finrank_mono hle
    _ ≤ l := by
      classical
      unfold maskSpan
      have h1 := finrank_span_le_card (R := ZMod 2) (Set.range key.maskBasis)
      have h2 : (Set.range key.maskBasis).toFinset.card ≤ l := by
        rw [Set.toFinset_range]
        exact (Finset.card_image_le (s := Finset.univ) (f := key.maskBasis)).trans (by simp)
      exact le_trans h1 h2

/-- Semantic identity `G = S (G_{PQ} + G̃) R` (Equation (11)). -/
theorem publicGenMatrix_eq_mul :
    key.publicGenMatrix = key.scramble * (key.highMemGenMatrix + key.maskMatrix) * key.permMatrix :=
  by rfl

/-- Semantic identity `R = π.permMatrix (ZMod 2)`. -/
theorem permMatrix_eq : key.permMatrix = key.perm.permMatrix (ZMod 2) := by rfl

/-- Semantic identity for the base convolutional generator matrix `G_P`. -/
theorem baseGenMatrix_eq : key.baseGenMatrix = convGeneratorMatrix K p key.pPolys := by rfl

/-- Semantic identity for the high-memory scalar generator matrix `G_{PQ}`. -/
theorem highMemGenMatrix_eq :
    key.highMemGenMatrix = convGeneratorMatrix K (p + q) key.highMemPolys := by rfl

/-- Semantic identity for `highMemPolys`. -/
theorem highMemPolys_apply (i : Fin n) : key.highMemPolys i = key.pPolys i * key.qPolys i := by rfl

/-- Entry formula for `maskMatrix`. -/
theorem maskMatrix_apply (r : Fin K) (c : Fin (n * (K + (p + q)))) :
    key.maskMatrix r c = ∑ j : Fin l, key.maskRows r j * key.maskBasis j c := by
  rfl

/-- Membership characterization for the masking linear span `LS(ℒ)` (Equation (10)). -/
theorem mem_maskSpan_iff {v : Fin (n * (K + (p + q))) → ZMod 2} :
    v ∈ key.maskSpan ↔ ∃ c : Fin l → ZMod 2, ∑ j : Fin l, c j • key.maskBasis j = v := by
  have hrange : LinearMap.range (Fintype.linearCombination (ZMod 2) key.maskBasis) = key.maskSpan :=
    by simp [maskSpan]
  rw [← hrange, LinearMap.mem_range]
  simp [Fintype.linearCombination_apply]

/-- Membership characterization for `baseCode`. -/
theorem mem_baseCode_iff {x : Fin (n * (K + p)) → ZMod 2} :
    x ∈ key.baseCode ↔ ∃ u : Fin K → ZMod 2, u ᵥ* key.baseGenMatrix = x :=
  Matrix.mem_generatedBy_iff

/-- Membership characterization for `publicCode`. -/
theorem mem_publicCode_iff {x : Fin (n * (K + (p + q))) → ZMod 2} :
    x ∈ key.publicCode ↔ ∃ u : Fin K → ZMod 2, u ᵥ* key.publicGenMatrix = x :=
  Matrix.mem_generatedBy_iff

/-- `baseCode` is generated by `baseGenMatrix`. -/
theorem isGeneratorMatrix_baseGenMatrix : key.baseCode.IsGeneratorMatrix key.baseGenMatrix :=
  Matrix.isGeneratorMatrix_generatedBy _

/-- `publicCode` is generated by `publicGenMatrix`. -/
theorem isGeneratorMatrix_publicGenMatrix : key.publicCode.IsGeneratorMatrix key.publicGenMatrix :=
  Matrix.isGeneratorMatrix_generatedBy _

/-- `R * Rᵀ = 1` for the permutation matrix `R` (Section 5, Step 1). -/
@[simp]
theorem permMatrix_mul_transpose : key.permMatrix * key.permMatrixᵀ = 1 := by
  rw [permMatrix_eq, Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
    Matrix.permMatrix_one]

/-- `Rᵀ * R = 1` for the permutation matrix `R` (Section 5, Step 1). -/
@[simp]
theorem transpose_mul_permMatrix : key.permMatrixᵀ * key.permMatrix = 1 := by
  rw [permMatrix_eq, Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel,
    Matrix.permMatrix_one]

/-- `R` is invertible (a unit in the matrix ring). -/
theorem isUnit_permMatrix : IsUnit key.permMatrix := by
  refine ⟨⟨key.permMatrix, key.permMatrixᵀ, key.permMatrix_mul_transpose,
    key.transpose_mul_permMatrix⟩, rfl⟩

/-- Right multiplication by `Rᵀ` acts on vectors by coordinate composition with `key.perm`. -/
theorem vecMul_permMatrix_transpose (v : Fin (n * (K + (p + q))) → ZMod 2) :
    v ᵥ* key.permMatrixᵀ = v ∘ key.perm := by
  rw [permMatrix_eq, Matrix.transpose_permMatrix, Matrix.vecMul_permMatrix]
  rfl

/-- Right multiplication by `R` acts on vectors by coordinate composition with `key.perm.symm`. -/
theorem vecMul_permMatrix (v : Fin (n * (K + (p + q))) → ZMod 2) :
    v ᵥ* key.permMatrix = v ∘ key.perm.symm := by
  rw [permMatrix_eq, Matrix.vecMul_permMatrix]

end MCCKey

end Papers.arxiv_2512_02822
