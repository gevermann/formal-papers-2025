module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meir Ariel, "High Memory Masked
   Convolutional Codes for PQC", arXiv:2510.15515, https://arxiv.org/abs/2510.15515. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Logic.Equiv.Fin.Basic
public import TauCeti.InformationTheory.Coding.Matrix
import Mathlib.Tactic.FinCases

/-!
# Core Definitions for High-Memory Masked Convolutional Codes

This module formalizes the core algebraic objects and operations of Meir Ariel's
*High-Memory Masked Convolutional Codes for Post-Quantum Cryptography* (`arXiv:2510.15515`,
Sections 2–4, Equations (1)–(28)):

- Binary vector–polynomial conversions (`vecToPoly`, `polyToVec`) over `ZMod 2`.
- Coordinate interleaving and deinterleaving (`interleave`, `deinterleave`, Equations (1)–(2)).
- Rate-`1/n` convolutional polynomial and scalar generator matrices (`convGenMatrix`,
  `highMemPolyGen`, Equations (3)–(9)) and the fundamental polynomial–scalar encoding equivalence.
- Infinite-length convolutional free distance (`convFreeDist`) and row run-length (`runLength`).
- Periodic masking patterns (`periodicMask`, Equations (10)–(11)), mask linear span (`maskSpan`),
  and the private/public key structures (`MCCPrivateKey`, `MCCPublicKey`, Equations (12)–(14)).
- CRC appending and checking (Section 3 Step 2, Section 4 Step 6), encryption (Equations (15)–(16)),
  and the decryption pipeline stages (Equations (18)–(28)).
-/

namespace Papers.arxiv_2510_15515

public section

open Polynomial Matrix

/-! ## Binary Vectors and Polynomials -/

/-- Polynomial representation `∑ j, v j * X ^ j` of a binary vector `v : Fin L → ZMod 2`. -/
noncomputable def vecToPoly {L : ℕ} (v : Fin L → ZMod 2) : Polynomial (ZMod 2) :=
  ∑ j : Fin L, C (v j) * X ^ (j : ℕ)

/-- Truncated coefficient extraction sending `f : Polynomial (ZMod 2)` to its length-`L` binary
vector `(f.coeff 0, ..., f.coeff (L - 1))`. -/
def polyToVec (L : ℕ) (f : Polynomial (ZMod 2)) : Fin L → ZMod 2 :=
  fun j ↦ f.coeff j.val

/-- Evaluation of `polyToVec L f` at coordinate `j`. -/
theorem polyToVec_apply (L : ℕ) (f : Polynomial (ZMod 2)) (j : Fin L) :
    polyToVec L f j = f.coeff j.val := by
  rfl

@[simp]
theorem polyToVec_zero (L : ℕ) : polyToVec L 0 = 0 := by
  ext j
  simp [polyToVec]

@[simp]
theorem polyToVec_add (L : ℕ) (f g : Polynomial (ZMod 2)) :
    polyToVec L (f + g) = polyToVec L f + polyToVec L g := by
  ext j
  simp [polyToVec]

@[simp]
theorem polyToVec_sub (L : ℕ) (f g : Polynomial (ZMod 2)) :
    polyToVec L (f - g) = polyToVec L f - polyToVec L g := by
  ext j
  simp [polyToVec]

/-- Coefficient formula for `vecToPoly v`. -/
theorem coeff_vecToPoly {L : ℕ} (v : Fin L → ZMod 2) (k : ℕ) :
    (vecToPoly v).coeff k = if h : k < L then v ⟨k, h⟩ else 0 := by
  classical
  have hsum :
      (vecToPoly v).coeff k = ∑ j : Fin L, (C (v j) * X ^ (j : ℕ)).coeff k := by
    simp [vecToPoly]
  rw [hsum]
  simp_rw [coeff_C_mul, coeff_X_pow]
  by_cases h : k < L
  · simp only [h, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨k, h⟩]
    · simp
    · intro j _ hj
      have hne : k ≠ (j : ℕ) := fun heq ↦ hj (Fin.ext heq.symm)
      simp [hne]
    · intro habs
      exact False.elim (habs (Finset.mem_univ _))
  · simp only [h, ↓reduceDIte]
    apply Finset.sum_eq_zero
    intro j _
    have hne : k ≠ (j : ℕ) := fun heq ↦ h (heq ▸ j.isLt)
    simp [hne]

@[simp]
theorem coeff_vecToPoly_of_lt {L : ℕ} (v : Fin L → ZMod 2) {k : ℕ} (hk : k < L) :
    (vecToPoly v).coeff k = v ⟨k, hk⟩ := by
  rw [coeff_vecToPoly]
  simp [hk]

@[simp]
theorem coeff_vecToPoly_of_ge {L : ℕ} (v : Fin L → ZMod 2) {k : ℕ} (hk : L ≤ k) :
    (vecToPoly v).coeff k = 0 := by
  rw [coeff_vecToPoly]
  simp [Nat.not_lt.mpr hk]

@[simp]
theorem polyToVec_vecToPoly {L : ℕ} (v : Fin L → ZMod 2) :
    polyToVec L (vecToPoly v) = v := by
  ext j
  simp [polyToVec, coeff_vecToPoly_of_lt v j.isLt]

/-- `vecToPoly` is a left inverse to `polyToVec L` on polynomials with no coefficients at or above
degree `L`. -/
theorem vecToPoly_polyToVec {L : ℕ} {f : Polynomial (ZMod 2)}
    (hf : ∀ k, L ≤ k → f.coeff k = 0) :
    vecToPoly (polyToVec L f) = f := by
  ext k
  by_cases hk : k < L
  · simp [coeff_vecToPoly_of_lt, polyToVec_apply, hk]
  · rw [coeff_vecToPoly_of_ge _ (Nat.le_of_not_lt hk), hf k (Nat.le_of_not_lt hk)]

/-- If `f.natDegree < L` (with `0 < L`), then `vecToPoly (polyToVec L f) = f`. -/
theorem vecToPoly_polyToVec_of_natDegree_lt {L : ℕ} {f : Polynomial (ZMod 2)}
    (hf : f.natDegree < L) :
    vecToPoly (polyToVec L f) = f :=
  vecToPoly_polyToVec fun _ hk ↦ coeff_eq_zero_of_natDegree_lt (Nat.lt_of_lt_of_le hf hk)

@[simp]
theorem vecToPoly_zero (L : ℕ) : vecToPoly (0 : Fin L → ZMod 2) = 0 := by
  ext k
  rw [coeff_vecToPoly]
  split_ifs <;> simp

@[simp]
theorem vecToPoly_add {L : ℕ} (u v : Fin L → ZMod 2) :
    vecToPoly (u + v) = vecToPoly u + vecToPoly v := by
  ext k
  rw [coeff_add, coeff_vecToPoly, coeff_vecToPoly, coeff_vecToPoly]
  split_ifs <;> simp

@[simp]
theorem vecToPoly_sub {L : ℕ} (u v : Fin L → ZMod 2) :
    vecToPoly (u - v) = vecToPoly u - vecToPoly v := by
  ext k
  rw [coeff_sub, coeff_vecToPoly, coeff_vecToPoly, coeff_vecToPoly]
  split_ifs <;> simp

/-- `vecToPoly` is injective. -/
theorem vecToPoly_injective (L : ℕ) : Function.Injective (@vecToPoly L) := by
  intro u v huv
  have h := congrArg (polyToVec L) huv
  simpa using h

/-- Degree bound for `vecToPoly v` when `0 < L`. -/
theorem natDegree_vecToPoly_lt {L : ℕ} (hL : 0 < L) (v : Fin L → ZMod 2) :
    (vecToPoly v).natDegree < L := by
  by_cases hv : vecToPoly v = 0
  · simp [hv, hL]
  · by_contra hge
    have hle : L ≤ (vecToPoly v).natDegree := Nat.le_of_not_lt hge
    have hc : (vecToPoly v).coeff (vecToPoly v).natDegree = 0 := coeff_vecToPoly_of_ge v hle
    exact (leadingCoeff_ne_zero.mpr hv) (by rwa [leadingCoeff])

/-- Degree bound `natDegree (vecToPoly v) ≤ L - 1` (valid for all `L`). -/
theorem natDegree_vecToPoly_le {L : ℕ} (v : Fin L → ZMod 2) :
    (vecToPoly v).natDegree ≤ L - 1 := by
  cases L with
  | zero =>
    have hv : v = 0 := Subsingleton.elim _ _
    rw [hv, vecToPoly_zero, natDegree_zero]
  | succ m =>
    exact Nat.le_of_lt_succ (natDegree_vecToPoly_lt (Nat.succ_pos m) v)

/-- The Hamming weight of a binary vector equals the support cardinality of its polynomial. -/
theorem card_support_vecToPoly {L : ℕ} (v : Fin L → ZMod 2) :
    (vecToPoly v).support.card = hammingNorm v := by
  classical
  rw [hammingNorm]
  refine Finset.card_bij (fun k hk ↦ ⟨k, ?_⟩) ?_ ?_ ?_
  · rw [mem_support_iff, coeff_vecToPoly] at hk
    by_contra h
    exact hk (by simp [h])
  · intro k hk
    rw [mem_support_iff, coeff_vecToPoly] at hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hlt : k < L := by
      by_contra h
      exact hk (by simp [h])
    simpa [hlt] using hk
  · intro k₁ _ k₂ _ heq
    exact congrArg Fin.val heq
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨j.val, ?_, rfl⟩
    rw [mem_support_iff, coeff_vecToPoly_of_lt v j.isLt]
    exact hj

/-- Support cardinality of a polynomial equals the Hamming weight of `polyToVec L f` whenever `f`
has no coefficients at or above `L`. -/
theorem hammingNorm_polyToVec {L : ℕ} {f : Polynomial (ZMod 2)}
    (hf : ∀ k, L ≤ k → f.coeff k = 0) :
    hammingNorm (polyToVec L f) = f.support.card := by
  rw [← card_support_vecToPoly, vecToPoly_polyToVec hf]

/-- In `ZMod 2`, every element is self-additive (`a + a = 0`). -/
theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  revert a
  decide

/-- In `ZMod 2`, negation is the identity (`-a = a`). -/
theorem zmod2_neg_eq (a : ZMod 2) : -a = a := by
  revert a
  decide

/-- Every nonzero polynomial over `ZMod 2` is monic. -/
theorem monic_of_ne_zero_zmod2 {f : Polynomial (ZMod 2)} (hf : f ≠ 0) : f.Monic := by
  rw [Monic]
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  generalize f.leadingCoeff = c at hlc ⊢
  fin_cases c
  · exact absurd rfl hlc
  · rfl

/-! ## Interleaving and Deinterleaving (Equations (1)–(2)) -/

/-- Index equivalence `(t, j) ↦ n * t + j` between `(Fin L × Fin n)` and `Fin (n * L)`. -/
@[expose]
def interleaveIdxEquiv (n L : ℕ) : Fin L × Fin n ≃ Fin (n * L) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm L n))

/-- The numerical value of `interleaveIdxEquiv n L (t, j)` is `n * t + j`. -/
theorem interleaveIdxEquiv_val (n L : ℕ) (t : Fin L) (j : Fin n) :
    (interleaveIdxEquiv n L (t, j)).val = n * t.val + j.val := by
  simp [interleaveIdxEquiv, finProdFinEquiv, Nat.add_comm]

/-- Interleaving `n` vectors of length `L` into a single vector of length `n * L` (Equation (1)).
Element `t` of vector `j` is placed at position `n * t + j`. -/
@[expose]
def interleave {n L : ℕ} (vs : Fin n → Fin L → ZMod 2) : Fin (n * L) → ZMod 2 :=
  fun idx ↦
    let p := (interleaveIdxEquiv n L).symm idx
    vs p.2 p.1

/-- Deinterleaving a vector of length `n * L` into its `j`-th constituent vector of length `L`
(Equation (2)), extracting positions `j, n + j, 2n + j, ..., (L - 1)n + j`. -/
@[expose]
def deinterleave {n L : ℕ} (v : Fin (n * L) → ZMod 2) (j : Fin n) : Fin L → ZMod 2 :=
  fun t ↦ v (interleaveIdxEquiv n L (t, j))

@[simp]
theorem interleave_apply_equiv {n L : ℕ} (vs : Fin n → Fin L → ZMod 2) (t : Fin L) (j : Fin n) :
    interleave vs (interleaveIdxEquiv n L (t, j)) = vs j t := by
  simp [interleave]

@[simp]
theorem deinterleave_interleave {n L : ℕ} (vs : Fin n → Fin L → ZMod 2) (j : Fin n) :
    deinterleave (interleave vs) j = vs j := by
  ext t
  simp [deinterleave]

/-- Coordinate evaluation of `deinterleave v j` at block `t`. -/
theorem deinterleave_apply {n L : ℕ} (v : Fin (n * L) → ZMod 2) (j : Fin n) (t : Fin L) :
    deinterleave v j t = v (interleaveIdxEquiv n L (t, j)) := by
  rfl

@[simp]
theorem interleave_deinterleave {n L : ℕ} (v : Fin (n * L) → ZMod 2) :
    interleave (deinterleave v) = v := by
  ext idx
  simp [interleave, deinterleave]

@[simp]
theorem interleave_zero (n L : ℕ) :
    interleave (0 : Fin n → Fin L → ZMod 2) = 0 := by
  ext idx
  simp [interleave]

@[simp]
theorem interleave_add {n L : ℕ} (us vs : Fin n → Fin L → ZMod 2) :
    interleave (us + vs) = interleave us + interleave vs := by
  ext idx
  simp [interleave]

@[simp]
theorem deinterleave_zero (n L : ℕ) (j : Fin n) :
    deinterleave (0 : Fin (n * L) → ZMod 2) j = 0 := by
  ext t
  simp [deinterleave]

@[simp]
theorem deinterleave_add {n L : ℕ} (u v : Fin (n * L) → ZMod 2) (j : Fin n) :
    deinterleave (u + v) j = deinterleave u j + deinterleave v j := by
  ext t
  simp [deinterleave]

@[simp]
theorem deinterleave_sub {n L : ℕ} (u v : Fin (n * L) → ZMod 2) (j : Fin n) :
    deinterleave (u - v) j = deinterleave u j - deinterleave v j := by
  ext t
  simp [deinterleave]

/-- Interleaving as a `ZMod 2`-linear equivalence. -/
def interleaveLinearEquiv (n L : ℕ) :
    (Fin n → Fin L → ZMod 2) ≃ₗ[ZMod 2] (Fin (n * L) → ZMod 2) where
  toFun := interleave
  map_add' := interleave_add
  map_smul' c vs := by
    ext idx
    simp [interleave]
  invFun := deinterleave
  left_inv vs := by
    ext j t
    exact congrFun (deinterleave_interleave vs j) t
  right_inv := interleave_deinterleave

@[simp]
theorem interleaveLinearEquiv_apply (n L : ℕ) (vs : Fin n → Fin L → ZMod 2) :
    interleaveLinearEquiv n L vs = interleave vs := by
  rfl

@[simp]
theorem interleaveLinearEquiv_symm_apply (n L : ℕ) (v : Fin (n * L) → ZMod 2) :
    (interleaveLinearEquiv n L).symm v = deinterleave v := by
  rfl

/-- The Hamming weight of an interleaved vector is the sum of its constituent weights. -/
theorem hammingNorm_interleave {n L : ℕ} (vs : Fin n → Fin L → ZMod 2) :
    hammingNorm (interleave vs) = ∑ j : Fin n, hammingNorm (vs j) := by
  classical
  simp only [hammingNorm]
  have h1 :
      (Finset.univ.filter fun idx : Fin (n * L) ↦ interleave vs idx ≠ 0).card =
      (Finset.univ.filter fun p : Fin L × Fin n ↦ vs p.2 p.1 ≠ 0).card := by
    refine Finset.card_bij (fun idx _ ↦ (interleaveIdxEquiv n L).symm idx) ?_ ?_ ?_
    · intro idx hidx
      rw [Finset.mem_filter] at hidx ⊢
      exact ⟨Finset.mem_univ _, hidx.2⟩
    · intro a _ b _ hab
      exact (interleaveIdxEquiv n L).symm.injective hab
    · intro p hp
      rw [Finset.mem_filter] at hp
      refine ⟨interleaveIdxEquiv n L p, ?_, Equiv.symm_apply_apply _ _⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simpa [interleave] using hp.2⟩
  rw [h1]
  have h2 :
      (Finset.univ.filter fun p : Fin L × Fin n ↦ vs p.2 p.1 ≠ 0) =
      Finset.univ.biUnion fun j : Fin n ↦
        (Finset.univ.filter fun t : Fin L ↦ vs j t ≠ 0).image (fun t ↦ (t, j)) := by
    ext ⟨t, j⟩
    simp
  rw [h2, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.card_image_of_injective]
    intro t₁ t₂ ht
    exact congrArg Prod.fst ht
  · intro j₁ _ j₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    rcases hp₁ with ⟨_, _, rfl⟩
    rcases hp₂ with ⟨_, _, h2eq⟩
    exact hne (congrArg Prod.snd h2eq).symm

/-- The Hamming weight of a vector equals the sum of weights of its deinterleaved components. -/
theorem hammingNorm_eq_sum_deinterleave {n L : ℕ} (v : Fin (n * L) → ZMod 2) :
    hammingNorm v = ∑ j : Fin n, hammingNorm (deinterleave v j) := by
  conv_lhs => rw [← interleave_deinterleave v]
  exact hammingNorm_interleave (deinterleave v)

/-- The Hamming distance between interleaved vectors is the sum of component distances. -/
theorem hammingDist_interleave {n L : ℕ} (us vs : Fin n → Fin L → ZMod 2) :
    hammingDist (interleave us) (interleave vs) = ∑ j : Fin n, hammingDist (us j) (vs j) := by
  have hsub : -interleave us + interleave vs = interleave (-us + vs) := by
    ext idx
    simp [interleave]
  rw [hammingDist_eq_hammingNorm, hsub, hammingNorm_interleave]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hammingDist_eq_hammingNorm]
  rfl

/-! ## Convolutional Generator Matrices (Equations (3)–(9)) -/

/-- Finite-dimensional `K × n(K + mem)` scalar generator matrix of a rate-`1/n` convolutional code
with constituent polynomials `ps : Fin n → Polynomial (ZMod 2)` and memory bound `mem`
(Equations (5) and (9)). -/
def convGenMatrix (K n mem : ℕ) (ps : Fin n → Polynomial (ZMod 2)) :
    Matrix (Fin K) (Fin (n * (K + mem))) (ZMod 2) :=
  Matrix.of fun r c ↦
    let p := (interleaveIdxEquiv n (K + mem)).symm c
    if r.val ≤ p.1.val ∧ p.1.val ≤ r.val + mem then
      (ps p.2).coeff (p.1.val - r.val)
    else
      0

/-- Entry formula for `convGenMatrix` at block `b : Fin (K + mem)` and channel `j : Fin n`. -/
@[simp]
theorem convGenMatrix_apply_equiv (K n mem : ℕ) (ps : Fin n → Polynomial (ZMod 2))
    (r : Fin K) (b : Fin (K + mem)) (j : Fin n) :
    convGenMatrix K n mem ps r (interleaveIdxEquiv n (K + mem) (b, j)) =
      if r.val ≤ b.val ∧ b.val ≤ r.val + mem then (ps j).coeff (b.val - r.val) else 0 := by
  simp [convGenMatrix]

/-- Row-shift property (Section 2, line 126): row `r + 1` at block `b + 1` equals row `r` at
block `b`. -/
theorem convGenMatrix_row_shift (K n mem : ℕ) (ps : Fin n → Polynomial (ZMod 2))
    (r : Fin K) (hr : r.val + 1 < K) (b : Fin (K + mem)) (hb : b.val + 1 < K + mem)
    (j : Fin n) :
    convGenMatrix K n mem ps ⟨r.val + 1, hr⟩
        (interleaveIdxEquiv n (K + mem) (⟨b.val + 1, hb⟩, j)) =
      convGenMatrix K n mem ps r (interleaveIdxEquiv n (K + mem) (b, j)) := by
  simp only [convGenMatrix_apply_equiv]
  split_ifs with h₁ h₂
  · congr 1
    omega
  · omega
  · omega
  · rfl

/-- Fundamental polynomial–scalar encoding equivalence (Equations (4)–(5), (8)–(9), Section 7):
deinterleaving `m ᵥ* convGenMatrix K n mem ps` yields the polynomial product `m(x) * ps j` in
each channel `j`. -/
theorem deinterleave_vecMul_convGenMatrix {K n mem : ℕ}
    {ps : Fin n → Polynomial (ZMod 2)} (hdeg : ∀ j, (ps j).natDegree ≤ mem)
    (m : Fin K → ZMod 2) (j : Fin n) :
    deinterleave (m ᵥ* convGenMatrix K n mem ps) j =
      polyToVec (K + mem) (vecToPoly m * ps j) := by
  ext b
  simp only [deinterleave, polyToVec_apply, vecMul, dotProduct, convGenMatrix_apply_equiv,
    coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun x y ↦ (vecToPoly m).coeff x * (ps j).coeff y)]
  have hdrop : ∀ r : Fin K,
      m r * (if r.val ≤ b.val ∧ b.val ≤ r.val + mem then (ps j).coeff (b.val - r.val) else 0) =
      if r.val ≤ b.val then m r * (ps j).coeff (b.val - r.val) else 0 := by
    intro r
    by_cases hrb : r.val ≤ b.val
    · by_cases hmem : b.val ≤ r.val + mem
      · simp [hrb, hmem]
      · have hgt : (ps j).natDegree < b.val - r.val := by
          have := hdeg j
          omega
        simp [hrb, hmem, coeff_eq_zero_of_natDegree_lt hgt]
    · simp [hrb]
  simp_rw [hdrop]
  have hrange :
      ∑ k ∈ Finset.range (b.val + 1), (vecToPoly m).coeff k * (ps j).coeff (b.val - k) =
      ∑ r : Fin K, if r.val ≤ b.val then m r * (ps j).coeff (b.val - r.val) else 0 := by
    have hfilt :
        ∑ k ∈ Finset.range (b.val + 1), (vecToPoly m).coeff k * (ps j).coeff (b.val - k) =
        ∑ k ∈ (Finset.range (b.val + 1)).filter (· < K),
          (vecToPoly m).coeff k * (ps j).coeff (b.val - k) := by
      symm
      apply Finset.sum_filter_of_ne
      intro k _ hne
      by_contra hge
      exact hne (by simp [coeff_vecToPoly_of_ge m (Nat.le_of_not_lt hge)])
    rw [hfilt, ← Finset.sum_filter]
    refine Finset.sum_bij (fun k hk ↦ ⟨k, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hk ⊢
      exact Nat.le_of_lt_succ hk.1
    · intro k₁ _ k₂ _ h
      exact congrArg Fin.val h
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact ⟨r.val, by simp [Nat.lt_succ_of_le hr, r.isLt], rfl⟩
    · intro k hk
      simp only [Finset.mem_filter] at hk
      simp [coeff_vecToPoly_of_lt m hk.2]
  exact hrange.symm

/-- Interleaved form of the fundamental polynomial–scalar encoding equivalence. -/
theorem vecMul_convGenMatrix_eq_interleave {K n mem : ℕ}
    {ps : Fin n → Polynomial (ZMod 2)} (hdeg : ∀ j, (ps j).natDegree ≤ mem)
    (m : Fin K → ZMod 2) :
    m ᵥ* convGenMatrix K n mem ps =
      interleave (fun j ↦ polyToVec (K + mem) (vecToPoly m * ps j)) := by
  rw [← interleave_deinterleave (m ᵥ* convGenMatrix K n mem ps)]
  congr 1
  ext j b
  exact congrFun (deinterleave_vecMul_convGenMatrix hdeg m j) b

/-- High-memory polynomial generator matrix `G_PQ(x) = [p_0(x)q_0(x), ..., p_{n-1}(x)q_{n-1}(x)]`
(Equation (8)). -/
noncomputable def highMemPolyGen {n : ℕ} (genP genQ : Fin n → Polynomial (ZMod 2)) :
    Fin n → Polynomial (ZMod 2) :=
  fun j ↦ genP j * genQ j

@[simp]
theorem highMemPolyGen_apply {n : ℕ} (genP genQ : Fin n → Polynomial (ZMod 2)) (j : Fin n) :
    highMemPolyGen genP genQ j = genP j * genQ j := by
  rfl

/-- Degree bound for `highMemPolyGen`: `deg(p_j q_j) ≤ p + q`. -/
theorem natDegree_highMemPolyGen_le {n p q : ℕ} {genP genQ : Fin n → Polynomial (ZMod 2)}
    (hP : ∀ j, (genP j).natDegree ≤ p) (hQ : ∀ j, (genQ j).natDegree ≤ q) (j : Fin n) :
    (highMemPolyGen genP genQ j).natDegree ≤ p + q :=
  (natDegree_mul_le).trans (Nat.add_le_add (hP j) (hQ j))

/-- Free distance of a rate-`1/n` convolutional code `G_P(x)` over all nonzero message polynomials
`m(x) ∈ F_2[x] \ {0}` (Section 2, line 75). -/
noncomputable def convFreeDist {n : ℕ} (genP : Fin n → Polynomial (ZMod 2)) : ℕ :=
  sInf { w : ℕ | ∃ m : Polynomial (ZMod 2),
    m ≠ 0 ∧ w = ∑ j : Fin n, (m * genP j).support.card }

/-- Upper bound on `convFreeDist` from any explicit nonzero message polynomial `m`. -/
theorem convFreeDist_le_of_ne_zero {n : ℕ} (genP : Fin n → Polynomial (ZMod 2))
    {m : Polynomial (ZMod 2)} (hm : m ≠ 0) :
    convFreeDist genP ≤ ∑ j : Fin n, (m * genP j).support.card :=
  Nat.sInf_le ⟨m, hm, rfl⟩

/-- Lower bound on `convFreeDist` when every nonzero message polynomial has codeword weight at
least `d`. -/
theorem le_convFreeDist {n : ℕ} {genP : Fin n → Polynomial (ZMod 2)} {d : ℕ}
    (hd : ∀ m : Polynomial (ZMod 2), m ≠ 0 →
      d ≤ ∑ j : Fin n, (m * genP j).support.card) :
    d ≤ convFreeDist genP := by
  have hne : { w : ℕ | ∃ m : Polynomial (ZMod 2), m ≠ 0 ∧
      w = ∑ j : Fin n, (m * genP j).support.card }.Nonempty :=
    ⟨_, 1, one_ne_zero, rfl⟩
  exact le_csInf hne fun w ⟨m, hm, hw⟩ ↦ hw ▸ hd m hm

/-- Run-length of a binary vector: the span from its first `1` to its last `1` inclusive,
or `0` if the vector is zero (Section 2, line 122). -/
def runLength {L : ℕ} (v : Fin L → ZMod 2) : ℕ :=
  let s := Finset.univ.filter fun i : Fin L ↦ v i ≠ 0
  if h : s.Nonempty then (s.max' h).val - (s.min' h).val + 1 else 0

/-- The run-length of the zero vector is `0`. -/
@[simp]
theorem runLength_zero (L : ℕ) : runLength (0 : Fin L → ZMod 2) = 0 := by
  simp [runLength]

/-! ## Masking Patterns, Key Structures, Encryption, and Decryption (Equations (10)–(28)) -/

/-- Periodic masking vector obtained by repeating an `n`-bit tuple `u` across `L` blocks
(Equations (10)–(11)). -/
@[expose]
def periodicMask (n L : ℕ) (u : Fin n → ZMod 2) : Fin (n * L) → ZMod 2 :=
  interleave (fun j _ ↦ u j)

@[simp]
theorem deinterleave_periodicMask (n L : ℕ) (u : Fin n → ZMod 2) (j : Fin n) :
    deinterleave (periodicMask n L u) j = fun _ ↦ u j :=
  deinterleave_interleave (fun j _ ↦ u j) j

/-- The `n = 2` periodic masking set `L = {(1010...), (0101...)}` of Equation (10). -/
def maskSetEq10 (L : ℕ) : Finset (Fin (2 * L) → ZMod 2) :=
  {periodicMask 2 L ![1, 0], periodicMask 2 L ![0, 1]}

/-- The `n = 4` weight-2 periodic masking set of Equation (11). -/
def maskSetEq11 (L : ℕ) : Finset (Fin (4 * L) → ZMod 2) :=
  { periodicMask 4 L ![1, 1, 0, 0],
    periodicMask 4 L ![1, 0, 1, 0],
    periodicMask 4 L ![1, 0, 0, 1],
    periodicMask 4 L ![0, 1, 1, 0],
    periodicMask 4 L ![0, 1, 0, 1],
    periodicMask 4 L ![0, 0, 1, 1] }

/-- Linear span `LS(L)` of a finite masking pattern set `L` over `ZMod 2` (Section 4 Step 2). -/
def maskSpan {N : ℕ} (L : Finset (Fin N → ZMod 2)) : Submodule (ZMod 2) (Fin N → ZMod 2) :=
  Submodule.span (ZMod 2) (L : Set (Fin N → ZMod 2))

/-- Private key `{S, R, G_P(x), G_Q(x), G_tilde}` of a high-memory masked convolutional code
(Section 2, Equations (12) and (14)). Codeword length is `N = n * (K + (p + q))`. -/
@[ext]
structure MCCPrivateKey (n K p q : ℕ) where
  /-- Nonsingular `K × K` binary scrambling matrix `S`. -/
  S : Matrix (Fin K) (Fin K) (ZMod 2)
  /-- Invertibility witness for `S`. -/
  hS : IsUnit S
  /-- Column permutation `π` of length `N = n * (K + (p + q))`. -/
  perm : Equiv.Perm (Fin (n * (K + (p + q))))
  /-- Base convolutional code polynomial generator matrix `G_P(x)`. -/
  genP : Fin n → Polynomial (ZMod 2)
  /-- Memory bound `deg(p_j) ≤ p` (Equation (3)). -/
  hgenP_deg : ∀ j, (genP j).natDegree ≤ p
  /-- High-memory polynomial matrix `G_Q(x)`. -/
  genQ : Fin n → Polynomial (ZMod 2)
  /-- Degree bound `deg(q_j) ≤ q` (Equation (6)). -/
  hgenQ_deg : ∀ j, (genQ j).natDegree ≤ q
  /-- Masking pattern set `L` of length-`N` binary vectors. -/
  maskSet : Finset (Fin (n * (K + (p + q))) → ZMod 2)
  /-- `K × N` binary masking matrix `G_tilde`. -/
  mask : Matrix (Fin K) (Fin (n * (K + (p + q)))) (ZMod 2)
  /-- Every row of `G_tilde` is chosen from `L` (Section 2, line 128). -/
  hmask_rows : ∀ r, mask r ∈ maskSet

/-- Public key `{G, e, r}` of a high-memory masked convolutional code (Equation (13)). -/
@[ext]
structure MCCPublicKey (n K p q : ℕ) where
  /-- Public `K × N` generator matrix `G`. -/
  genMatrix : Matrix (Fin K) (Fin (n * (K + (p + q)))) (ZMod 2)
  /-- Public bit-flip probability `e`. -/
  errorProb : ℝ
  /-- Public CRC polynomial `r(x)`. -/
  crcPoly : Polynomial (ZMod 2)

/-- Base convolutional code scalar generator matrix `G_P` (Equation (5)). -/
def MCCPrivateKey.baseGenMatrix {n K p q : ℕ} (sk : MCCPrivateKey n K p q) :
    Matrix (Fin K) (Fin (n * (K + p))) (ZMod 2) :=
  convGenMatrix K n p sk.genP

/-- High-memory scalar generator matrix `G_PQ` (Equation (9)). -/
noncomputable def MCCPrivateKey.highMemGenMatrix {n K p q : ℕ} (sk : MCCPrivateKey n K p q) :
    Matrix (Fin K) (Fin (n * (K + (p + q)))) (ZMod 2) :=
  convGenMatrix K n (p + q) (highMemPolyGen sk.genP sk.genQ)

/-- Permutation matrix `R` associated with `sk.perm`. -/
def MCCPrivateKey.permMatrix {n K p q : ℕ} (sk : MCCPrivateKey n K p q) :
    Matrix (Fin (n * (K + (p + q)))) (Fin (n * (K + (p + q)))) (ZMod 2) :=
  sk.perm.permMatrix (ZMod 2)

/-- Public encryption generator matrix `G = S (G_PQ + G_tilde) R` (Equation (12)). -/
noncomputable def MCCPrivateKey.publicGenMatrix {n K p q : ℕ} (sk : MCCPrivateKey n K p q) :
    Matrix (Fin K) (Fin (n * (K + (p + q)))) (ZMod 2) :=
  sk.S * (sk.highMemGenMatrix + sk.mask) * sk.permMatrix

/-- Public linear code `C = G.generatedBy` associated with a public key. -/
def MCCPublicKey.linearCode {n K p q : ℕ} (pk : MCCPublicKey n K p q) :
    TauCeti.LinearCode (ZMod 2) (Fin (n * (K + (p + q)))) :=
  pk.genMatrix.generatedBy

/-- Base terminated convolutional linear code `C_P = G_P.generatedBy`. -/
def MCCPrivateKey.baseCode {n K p q : ℕ} (sk : MCCPrivateKey n K p q) :
    TauCeti.LinearCode (ZMod 2) (Fin (n * (K + p))) :=
  sk.baseGenMatrix.generatedBy

/-- Construct the public key `{G, e, r}` from a private key, error rate `e`, and CRC `r(x)`. -/
noncomputable def MCCPrivateKey.toPublicKey {n K p q : ℕ} (sk : MCCPrivateKey n K p q)
    (errorProb : ℝ) (crcPoly : Polynomial (ZMod 2)) : MCCPublicKey n K p q where
  genMatrix := sk.publicGenMatrix
  errorProb := errorProb
  crcPoly := crcPoly

/-! ## CRC Appending, Encryption, and Decryption Pipeline (Sections 3–4) -/

/-- Append a degree-`r` CRC remainder to a plaintext polynomial `m(x)`:
`m_r(x) = x^r m(x) + ((x^r m(x)) % rPoly)` (Section 3 Step 2). -/
noncomputable def crcAppendPoly (r : ℕ) (rPoly mPoly : Polynomial (ZMod 2)) :
    Polynomial (ZMod 2) :=
  X ^ r * mPoly + (X ^ r * mPoly) % rPoly

/-- Vector-level CRC encoding sending a plaintext `m : Fin (K - r) → ZMod 2` to
`m_r : Fin K → ZMod 2` (Section 3 Step 2). -/
noncomputable def crcEncodeVec {K r : ℕ} (rPoly : Polynomial (ZMod 2))
    (m : Fin (K - r) → ZMod 2) : Fin K → ZMod 2 :=
  polyToVec K (crcAppendPoly r rPoly (vecToPoly m))

/-- Discard the `r` low-order CRC bits from `m_r : Fin K → ZMod 2` to recover a length-`(K - r)`
plaintext (Section 4 Step 6). -/
def crcStripVec {K r : ℕ} (m_r : Fin K → ZMod 2) : Fin (K - r) → ZMod 2 :=
  fun i ↦ m_r ⟨i.val + r, by omega⟩

/-- CRC validity check: `m_r(x)` leaves zero remainder upon division by `rPoly`
(Section 4 Step 6). -/
noncomputable def crcCheck {K : ℕ} (rPoly : Polynomial (ZMod 2)) (m_r : Fin K → ZMod 2) : Prop :=
  vecToPoly m_r % rPoly = 0

/-- Codeword generation `c = m_r G` (Equation (15)). -/
def encryptCodeword {n K p q : ℕ} (pk : MCCPublicKey n K p q) (m_r : Fin K → ZMod 2) :
    Fin (n * (K + (p + q))) → ZMod 2 :=
  m_r ᵥ* pk.genMatrix

/-- Noisy ciphertext `c_e = c + e` (Equation (16)). -/
def encryptCiphertext {n K p q : ℕ} (pk : MCCPublicKey n K p q)
    (m_r : Fin K → ZMod 2) (err : Fin (n * (K + (p + q))) → ZMod 2) :
    Fin (n * (K + (p + q))) → ZMod 2 :=
  encryptCodeword pk m_r + err

/-- Decryption Step 1: apply the inverse permutation `c_tilde = c_e R^T` (Equation (18)). -/
def invPermute {n K p q : ℕ} (sk : MCCPrivateKey n K p q)
    (c_e : Fin (n * (K + (p + q))) → ZMod 2) : Fin (n * (K + (p + q))) → ZMod 2 :=
  c_e ᵥ* sk.permMatrixᵀ

/-- Decryption Step 2: set `M = {c_tilde - l | l ∈ LS(L)}` of unmasked candidates
(Equation (22)). -/
def unmaskCandidates {n K p q : ℕ} (sk : MCCPrivateKey n K p q)
    (c_tilde : Fin (n * (K + (p + q))) → ZMod 2) : Set (Fin (n * (K + (p + q))) → ZMod 2) :=
  { u | ∃ l ∈ maskSpan sk.maskSet, u = c_tilde - l }

/-- Decryption Step 3 (polynomial level): channel-`j` quotient polynomial
`(c_tilde - l)_j(x) / q_j(x)` (Equations (24)–(26)). -/
noncomputable def quotientPoly {n K p q : ℕ} (sk : MCCPrivateKey n K p q)
    (u : Fin (n * (K + (p + q))) → ZMod 2) (j : Fin n) : Polynomial (ZMod 2) :=
  vecToPoly (deinterleave u j) / sk.genQ j

/-- Decryption Steps 3–4 (vector level): re-interleaved quotient vector `d_u` of length `n(K + p)`
obtained by dividing each deinterleaved channel by `q_j(x)` and interleaving (Equation (27)). -/
noncomputable def interleavedQuotient {n K p q : ℕ} (sk : MCCPrivateKey n K p q)
    (u : Fin (n * (K + (p + q))) → ZMod 2) : Fin (n * (K + p)) → ZMod 2 :=
  interleave fun j ↦ polyToVec (K + p) (quotientPoly sk u j)

/-- Set `D` of all interleaved quotient candidates over `M` (Equation (28)). -/
noncomputable def candidateQuotients {n K p q : ℕ} (sk : MCCPrivateKey n K p q)
    (c_tilde : Fin (n * (K + (p + q))) → ZMod 2) : Set (Fin (n * (K + p)) → ZMod 2) :=
  interleavedQuotient sk '' unmaskCandidates sk c_tilde

/-! ## Semantic API Lemmas -/

/-- Run-length characterization for a nonzero binary vector. -/
theorem runLength_eq_of_support_nonempty {L : ℕ} {v : Fin L → ZMod 2}
    (hs : (Finset.univ.filter fun i : Fin L ↦ v i ≠ 0).Nonempty) :
    runLength v =
      ((Finset.univ.filter fun i : Fin L ↦ v i ≠ 0).max' hs).val -
        ((Finset.univ.filter fun i : Fin L ↦ v i ≠ 0).min' hs).val + 1 := by
  simp [runLength, hs]

/-- Entry evaluation of `periodicMask n L u` at `(t, j)`. -/
@[simp]
theorem periodicMask_apply_equiv (n L : ℕ) (u : Fin n → ZMod 2) (t : Fin L) (j : Fin n) :
    periodicMask n L u (interleaveIdxEquiv n L (t, j)) = u j := by
  simp [periodicMask]

/-- `periodicMask n L` is additive in the `n`-bit tuple `u`. -/
@[simp]
theorem periodicMask_add (n L : ℕ) (u v : Fin n → ZMod 2) :
    periodicMask n L (u + v) = periodicMask n L u + periodicMask n L v := by
  ext idx
  simp [periodicMask, interleave]

/-- `periodicMask n L` maps `0` to `0`. -/
@[simp]
theorem periodicMask_zero (n L : ℕ) :
    periodicMask n L 0 = 0 := by
  ext idx
  simp [periodicMask, interleave]

/-- `periodicMask n L` commutes with scalar multiplication. -/
@[simp]
theorem periodicMask_smul (n L : ℕ) (c : ZMod 2) (u : Fin n → ZMod 2) :
    periodicMask n L (c • u) = c • periodicMask n L u := by
  ext idx
  simp [periodicMask, interleave]

/-- `periodicMask n L` is injective whenever `0 < L`. -/
theorem periodicMask_injective {n L : ℕ} (hL : 0 < L) :
    Function.Injective (periodicMask n L) := by
  intro u v huv
  ext j
  have h := congrFun huv (interleaveIdxEquiv n L (⟨0, hL⟩, j))
  simpa using h

/-- Membership characterization for `maskSetEq10`. -/
theorem mem_maskSetEq10_iff {L : ℕ} {v : Fin (2 * L) → ZMod 2} :
    v ∈ maskSetEq10 L ↔ v = periodicMask 2 L ![1, 0] ∨ v = periodicMask 2 L ![0, 1] := by
  simp [maskSetEq10]

/-- Membership characterization for `maskSetEq11`. -/
theorem mem_maskSetEq11_iff {L : ℕ} {v : Fin (4 * L) → ZMod 2} :
    v ∈ maskSetEq11 L ↔
      v = periodicMask 4 L ![1, 1, 0, 0] ∨ v = periodicMask 4 L ![1, 0, 1, 0] ∨
      v = periodicMask 4 L ![1, 0, 0, 1] ∨ v = periodicMask 4 L ![0, 1, 1, 0] ∨
      v = periodicMask 4 L ![0, 1, 0, 1] ∨ v = periodicMask 4 L ![0, 0, 1, 1] := by
  simp [maskSetEq11]

/-- Submodule identity for `maskSpan`. -/
theorem maskSpan_eq_span {N : ℕ} (L : Finset (Fin N → ZMod 2)) :
    maskSpan L = Submodule.span (ZMod 2) (L : Set (Fin N → ZMod 2)) := by
  rfl

/-- Every vector in `L` lies in `maskSpan L`. -/
theorem mem_maskSpan_of_mem {N : ℕ} {L : Finset (Fin N → ZMod 2)}
    {v : Fin N → ZMod 2} (hv : v ∈ L) : v ∈ maskSpan L :=
  Submodule.subset_span hv

/-- Any `ZMod 2`-linear combination of the rows of `sk.mask` belongs to `maskSpan sk.maskSet`. -/
theorem vecMul_mask_mem_maskSpan {n K p q : ℕ} (sk : MCCPrivateKey n K p q)
    (v : Fin K → ZMod 2) :
    v ᵥ* sk.mask ∈ maskSpan sk.maskSet := by
  have hsum : v ᵥ* sk.mask = ∑ r : Fin K, v r • sk.mask r := by
    ext c
    simp [vecMul, dotProduct]
  rw [hsum]
  exact Submodule.sum_mem _ fun r _ ↦
    Submodule.smul_mem _ (v r) (mem_maskSpan_of_mem (sk.hmask_rows r))

/-- Matrix formula for `sk.baseGenMatrix`. -/
theorem MCCPrivateKey.baseGenMatrix_eq {n K p q : ℕ} (sk : MCCPrivateKey n K p q) :
    sk.baseGenMatrix = convGenMatrix K n p sk.genP := by
  rfl

/-- Matrix formula for `sk.highMemGenMatrix`. -/
theorem MCCPrivateKey.highMemGenMatrix_eq {n K p q : ℕ} (sk : MCCPrivateKey n K p q) :
    sk.highMemGenMatrix = convGenMatrix K n (p + q) (highMemPolyGen sk.genP sk.genQ) := by
  rfl

/-- Matrix formula for `sk.permMatrix`. -/
theorem MCCPrivateKey.permMatrix_eq {n K p q : ℕ} (sk : MCCPrivateKey n K p q) :
    sk.permMatrix = sk.perm.permMatrix (ZMod 2) := by
  rfl

/-- Equation (12) identity `G = S (G_PQ + G_tilde) R`. -/
theorem MCCPrivateKey.publicGenMatrix_eq {n K p q : ℕ} (sk : MCCPrivateKey n K p q) :
    sk.publicGenMatrix = sk.S * (sk.highMemGenMatrix + sk.mask) * sk.permMatrix := by
  rfl

/-- Projection `genMatrix` of `sk.toPublicKey`. -/
@[simp]
theorem MCCPrivateKey.toPublicKey_genMatrix {n K p q : ℕ} (sk : MCCPrivateKey n K p q)
    (e : ℝ) (r : Polynomial (ZMod 2)) :
    (sk.toPublicKey e r).genMatrix = sk.publicGenMatrix := by
  rfl

/-- Projection `errorProb` of `sk.toPublicKey`. -/
@[simp]
theorem MCCPrivateKey.toPublicKey_errorProb {n K p q : ℕ} (sk : MCCPrivateKey n K p q)
    (e : ℝ) (r : Polynomial (ZMod 2)) :
    (sk.toPublicKey e r).errorProb = e := by
  rfl

/-- Projection `crcPoly` of `sk.toPublicKey`. -/
@[simp]
theorem MCCPrivateKey.toPublicKey_crcPoly {n K p q : ℕ} (sk : MCCPrivateKey n K p q)
    (e : ℝ) (r : Polynomial (ZMod 2)) :
    (sk.toPublicKey e r).crcPoly = r := by
  rfl

/-- Public linear code characterization. -/
theorem MCCPublicKey.linearCode_eq {n K p q : ℕ} (pk : MCCPublicKey n K p q) :
    pk.linearCode = pk.genMatrix.generatedBy := by
  rfl

/-- Base linear code characterization. -/
theorem MCCPrivateKey.baseCode_eq {n K p q : ℕ} (sk : MCCPrivateKey n K p q) :
    sk.baseCode = sk.baseGenMatrix.generatedBy := by
  rfl

/-- Equation for `crcAppendPoly`. -/
theorem crcAppendPoly_eq (r : ℕ) (rPoly mPoly : Polynomial (ZMod 2)) :
    crcAppendPoly r rPoly mPoly = X ^ r * mPoly + (X ^ r * mPoly) % rPoly := by
  rfl

/-- Equation for `crcEncodeVec`. -/
theorem crcEncodeVec_eq {K r : ℕ} (rPoly : Polynomial (ZMod 2)) (m : Fin (K - r) → ZMod 2) :
    crcEncodeVec rPoly m = polyToVec K (crcAppendPoly r rPoly (vecToPoly m)) := by
  rfl

/-- Entry evaluation of `crcStripVec`. -/
@[simp]
theorem crcStripVec_apply {K r : ℕ} (m_r : Fin K → ZMod 2) (i : Fin (K - r)) :
    crcStripVec m_r i = m_r ⟨i.val + r, by omega⟩ := by
  rfl

/-- Characterization of `crcCheck`. -/
theorem crcCheck_iff {K : ℕ} (rPoly : Polynomial (ZMod 2)) (m_r : Fin K → ZMod 2) :
    crcCheck rPoly m_r ↔ vecToPoly m_r % rPoly = 0 := by
  rfl

/-- Equation (15) identity `encryptCodeword pk m_r = m_r ᵥ* pk.genMatrix`. -/
theorem encryptCodeword_eq {n K p q : ℕ} (pk : MCCPublicKey n K p q) (m_r : Fin K → ZMod 2) :
    encryptCodeword pk m_r = m_r ᵥ* pk.genMatrix := by
  rfl

/-- Equation (16) identity `encryptCiphertext pk m_r err = encryptCodeword pk m_r + err`. -/
theorem encryptCiphertext_eq {n K p q : ℕ} (pk : MCCPublicKey n K p q)
    (m_r : Fin K → ZMod 2) (err : Fin (n * (K + (p + q))) → ZMod 2) :
    encryptCiphertext pk m_r err = encryptCodeword pk m_r + err := by
  rfl

/-- Equation (18) identity `invPermute sk c_e = c_e ᵥ* sk.permMatrixᵀ`. -/
theorem invPermute_eq {n K p q : ℕ} (sk : MCCPrivateKey n K p q)
    (c_e : Fin (n * (K + (p + q))) → ZMod 2) :
    invPermute sk c_e = c_e ᵥ* sk.permMatrixᵀ := by
  rfl

/-- Membership characterization for `unmaskCandidates` (Equation (22)). -/
theorem mem_unmaskCandidates_iff {n K p q : ℕ} (sk : MCCPrivateKey n K p q)
    (c_tilde u : Fin (n * (K + (p + q))) → ZMod 2) :
    u ∈ unmaskCandidates sk c_tilde ↔ ∃ l ∈ maskSpan sk.maskSet, u = c_tilde - l := by
  rfl

/-- Channel quotient formula (Equations (24)–(26)). -/
theorem quotientPoly_eq {n K p q : ℕ} (sk : MCCPrivateKey n K p q)
    (u : Fin (n * (K + (p + q))) → ZMod 2) (j : Fin n) :
    quotientPoly sk u j = vecToPoly (deinterleave u j) / sk.genQ j := by
  rfl

/-- Re-interleaved quotient vector formula (Equation (27)). -/
theorem interleavedQuotient_eq {n K p q : ℕ} (sk : MCCPrivateKey n K p q)
    (u : Fin (n * (K + (p + q))) → ZMod 2) :
    interleavedQuotient sk u = interleave fun j ↦ polyToVec (K + p) (quotientPoly sk u j) := by
  rfl

/-- Membership characterization for `candidateQuotients` (Equation (28)). -/
theorem mem_candidateQuotients_iff {n K p q : ℕ} (sk : MCCPrivateKey n K p q)
    (c_tilde : Fin (n * (K + (p + q))) → ZMod 2) (d : Fin (n * (K + p)) → ZMod 2) :
    d ∈ candidateQuotients sk c_tilde ↔
      ∃ u ∈ unmaskCandidates sk c_tilde, interleavedQuotient sk u = d := by
  rfl

end

end Papers.arxiv_2510_15515
