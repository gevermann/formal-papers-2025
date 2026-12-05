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

public import Papers.arxiv_2512_02822.Defs
public import PaperLib.InformationTheory.Coding.SpherePacking
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Encryption and Six-Step Decryption Through Polynomial Ambiguity

This module formalizes Sections 4 and 5 (Equations (14)–(29) and (32)) of Meir Ariel,
*"Decryption Through Polynomial Ambiguity: Noise-Enhanced High-Memory Convolutional Codes for
Post-Quantum Cryptography"* (`arXiv:2512.02822`):

- **Encryption (Section 4)**: codeword generation `c = m_r G` (Equation (14)) and error injection
  `c_e = c + e` (Equation (15));
- **Step 1 — Inverse permutation (Section 5, Equations (17)–(19))**: `c̃ = c_e Rᵀ`, error relation
  `e Rᵀ = c_e Rᵀ - c Rᵀ`, and Hamming weight preservation `wt(e Rᵀ) = wt(e)`;
- **Step 2 — Unmasking (Equations (20)–(21))**: exact noisy identity
  `c̃ = m_r S G_{PQ} + l* + e Rᵀ` (with noiseless specialization `c̃ = m_r S G_{PQ} + l*`),
  candidate set `ℳ` of cardinality at most `2^l`, and membership of the true unmasked vector;
- **Steps 3–4 — Polynomial division and quotient interleaving (Equations (22)–(25), (29), (32))**:
  exact quotient decomposition `(c̃ - l*)_j / q_j = (m_r S)(x) p_j(x) + (e Rᵀ)_j / q_j`,
  message-independent remainder invariance `(c̃ - l*)_j mod q_j = (e Rᵀ)_j mod q_j`,
  interleaved candidate set `𝔇` of size at most `2^l`, and exact effective error weight
  `dist(d_{l*}, (m_r S) G_P) = wt(e) + α`;
- **Steps 5–6 — Parallel minimum-distance decoding and plaintext recovery (Equations (26)–(28))**:
  exact noiseless decryption, noisy unique bounded-distance recovery under polynomial-ambiguity
  separation (using `TauCeti.hammingDist_lt_of_mem_hammingBall_of_ne`), and CRC verification.
-/

public section

namespace Papers.arxiv_2512_02822

open Matrix Polynomial

variable {n K p q l : ℕ}

/-! ### Section 4: Encryption (Equations (14)–(15)) -/

/-- Codeword generation `c = m_r G` from a CRC-appended message `m_r ∈ 𝔽₂^K`
(Section 4, Step 3, Equation (14)). -/
noncomputable def encryptCodeword (key : MCCKey n K p q l) (mr : Fin K → ZMod 2) :
    Fin (n * (K + (p + q))) → ZMod 2 :=
  mr ᵥ* key.publicGenMatrix

/-- Ciphertext generation `c_e = m_r G + e` with additive binary error vector `e`
(Section 4, Step 4, Equation (15)). -/
noncomputable def encryptWithError (key : MCCKey n K p q l)
    (mr : Fin K → ZMod 2) (e : Fin (n * (K + (p + q))) → ZMod 2) :
    Fin (n * (K + (p + q))) → ZMod 2 :=
  encryptCodeword key mr + e

/-- Full encryption from a length-`(K - rDeg)` plaintext `m`, CRC polynomial `crcPoly`, and
channel error vector `e` (Section 4, Steps 1–4). -/
noncomputable def encryptPlaintext {rDeg : ℕ} (key : MCCKey n K p q l)
    (crcPoly : (ZMod 2)[X]) (m : Fin (K - rDeg) → ZMod 2)
    (e : Fin (n * (K + (p + q))) → ZMod 2) :
    Fin (n * (K + (p + q))) → ZMod 2 :=
  encryptWithError key (crcEncode (K := K) (rDeg := rDeg) crcPoly m) e

/-- Semantic identity `c = m_r G` for codeword generation (Equation (14)). -/
theorem encryptCodeword_eq_vecMul (key : MCCKey n K p q l) (mr : Fin K → ZMod 2) :
    encryptCodeword key mr = mr ᵥ* key.publicGenMatrix := by
  rfl

/-- Semantic identity `c_e = c + e` for ciphertext generation (Equation (15)). -/
theorem encryptWithError_eq (key : MCCKey n K p q l)
    (mr : Fin K → ZMod 2) (e : Fin (n * (K + (p + q))) → ZMod 2) :
    encryptWithError key mr e = encryptCodeword key mr + e := by
  rfl

/-- Semantic identity expanding `encryptPlaintext` through `crcEncode` and `encryptWithError`. -/
theorem encryptPlaintext_eq_encryptWithError {rDeg : ℕ} (key : MCCKey n K p q l)
    (crcPoly : (ZMod 2)[X]) (m : Fin (K - rDeg) → ZMod 2)
    (e : Fin (n * (K + (p + q))) → ZMod 2) :
    encryptPlaintext (rDeg := rDeg) key crcPoly m e =
      encryptWithError key (crcEncode (K := K) (rDeg := rDeg) crcPoly m) e := by
  rfl

/-- The noiseless codeword `encryptCodeword key mr` belongs to `key.publicCode`. -/
theorem encryptCodeword_mem_publicCode (key : MCCKey n K p q l) (mr : Fin K → ZMod 2) :
    encryptCodeword key mr ∈ key.publicCode :=
  key.mem_publicCode_iff.mpr ⟨mr, rfl⟩

/-! ### Section 5, Step 1: Inverse Permutation (Equations (17)–(19)) -/

/-- Step 1 of decryption: inverse column permutation `c̃ = c_e Rᵀ`
(Section 5, Step 1, Equation (17)). -/
def unpermute (key : MCCKey n K p q l) (ce : Fin (n * (K + (p + q))) → ZMod 2) :
    Fin (n * (K + (p + q))) → ZMod 2 :=
  ce ᵥ* key.permMatrixᵀ

/-- Semantic identity `c̃ = c_e Rᵀ` for Step 1 unpermutation (Equation (17)). -/
theorem unpermute_eq_vecMul (key : MCCKey n K p q l) (ce : Fin (n * (K + (p + q))) → ZMod 2) :
    unpermute key ce = ce ᵥ* key.permMatrixᵀ := by
  rfl

/-- The permuted error equals the difference of unpermuted ciphertext and codeword:
`e Rᵀ = c_e Rᵀ - c Rᵀ` (Section 5, Step 1, Equation (18)). -/
theorem unpermute_error_eq (key : MCCKey n K p q l) (mr : Fin K → ZMod 2)
    (e : Fin (n * (K + (p + q))) → ZMod 2) :
    e ᵥ* key.permMatrixᵀ =
      unpermute key (encryptWithError key mr e) - unpermute key (encryptCodeword key mr) := by
  unfold unpermute encryptWithError
  rw [Matrix.add_vecMul, add_sub_cancel_left]

/-- Inverse permutation preserves Hamming weight: `wt(e Rᵀ) = wt(e)`
(Section 5, Step 1, Equation (19)). -/
theorem hammingNorm_unpermute_error (key : MCCKey n K p q l)
    (e : Fin (n * (K + (p + q))) → ZMod 2) :
    hammingNorm (e ᵥ* key.permMatrixᵀ) = hammingNorm e := by
  classical
  rw [key.vecMul_permMatrix_transpose]
  unfold hammingNorm
  refine Finset.card_bij (fun i _ ↦ key.perm i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
    exact hi
  · intro a _ b _ hab
    exact key.perm.injective hab
  · intro j hj
    refine ⟨key.perm.symm j, ?_, key.perm.apply_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hj ⊢
    simpa using hj

/-! ### Section 5, Step 2: Unmasking (Equations (20)–(21)) -/

/-- The true masking vector `l* = (m_r S) G̃` added during encryption of `m_r`
(Section 5, Step 2, Equation (20)). -/
def trueMask (key : MCCKey n K p q l) (mr : Fin K → ZMod 2) :
    Fin (n * (K + (p + q))) → ZMod 2 :=
  (mr ᵥ* key.scramble) ᵥ* key.maskMatrix

/-- Semantic identity `l* = (m_r S) G̃` for the true masking vector (Equation (20)). -/
theorem trueMask_eq_vecMul (key : MCCKey n K p q l) (mr : Fin K → ZMod 2) :
    trueMask key mr = (mr ᵥ* key.scramble) ᵥ* key.maskMatrix := by
  rfl

/-- The true masking vector `l*` always lies in `LS(ℒ)` (Equation (20)). -/
theorem trueMask_mem_maskSpan (key : MCCKey n K p q l) (mr : Fin K → ZMod 2) :
    trueMask key mr ∈ key.maskSpan :=
  key.vecMul_maskMatrix_mem_maskSpan (mr ᵥ* key.scramble)

/-- Exact noisy unmasking decomposition after Step 1:
`c̃ = (m_r S) G_{PQ} + l* + e Rᵀ` (Section 5, Step 2, Equation (20) with error term explicit). -/
theorem unpermute_eq_noisy (key : MCCKey n K p q l) (mr : Fin K → ZMod 2)
    (e : Fin (n * (K + (p + q))) → ZMod 2) :
    unpermute key (encryptWithError key mr e) =
      (mr ᵥ* key.scramble) ᵥ* key.highMemGenMatrix + trueMask key mr +
        e ᵥ* key.permMatrixᵀ := by
  unfold unpermute encryptWithError encryptCodeword trueMask
  rw [Matrix.add_vecMul, key.publicGenMatrix_eq_mul]
  have h1 : mr ᵥ* (key.scramble * (key.highMemGenMatrix + key.maskMatrix) * key.permMatrix) ᵥ*
      key.permMatrixᵀ = (mr ᵥ* key.scramble) ᵥ* (key.highMemGenMatrix + key.maskMatrix) := by
    rw [Matrix.vecMul_vecMul, Matrix.mul_assoc, Matrix.mul_assoc, key.permMatrix_mul_transpose,
      Matrix.mul_one, ← Matrix.vecMul_vecMul]
  rw [h1, Matrix.vecMul_add]

/-- Literal Equation (20) in the noiseless case (`e = 0`): `c̃ = (m_r S) G_{PQ} + l*`. -/
theorem unpermute_eq_noiseless (key : MCCKey n K p q l) (mr : Fin K → ZMod 2) :
    unpermute key (encryptCodeword key mr) =
      (mr ᵥ* key.scramble) ᵥ* key.highMemGenMatrix + trueMask key mr := by
  have h := unpermute_eq_noisy key mr 0
  unfold encryptWithError at h
  simpa [Matrix.zero_vecMul] using h

/-- Subtracting the true mask `l*` from `c̃` leaves `(m_r S) G_{PQ} + e Rᵀ`. -/
theorem unpermute_sub_trueMask (key : MCCKey n K p q l) (mr : Fin K → ZMod 2)
    (e : Fin (n * (K + (p + q))) → ZMod 2) :
    unpermute key (encryptWithError key mr e) - trueMask key mr =
      (mr ᵥ* key.scramble) ᵥ* key.highMemGenMatrix + e ᵥ* key.permMatrixᵀ := by
  rw [unpermute_eq_noisy]
  ext c
  simp only [Pi.sub_apply, Pi.add_apply]
  rw [sub_eq_add_neg, zmod2_neg_eq]
  have ha : trueMask key mr c + trueMask key mr c = 0 := zmod2_add_self _
  calc
    ((mr ᵥ* key.scramble) ᵥ* key.highMemGenMatrix) c + trueMask key mr c +
        (e ᵥ* key.permMatrixᵀ) c + trueMask key mr c
        = ((mr ᵥ* key.scramble) ᵥ* key.highMemGenMatrix) c + (e ᵥ* key.permMatrixᵀ) c +
            (trueMask key mr c + trueMask key mr c) := by ring
    _ = ((mr ᵥ* key.scramble) ᵥ* key.highMemGenMatrix) c + (e ᵥ* key.permMatrixᵀ) c := by
          rw [ha, add_zero]

/-- The set `ℳ = {c̃ - l_i | l_i ∈ LS(ℒ)}` of candidate unmasked vectors
(Section 5, Step 2, Equation (21)). -/
def unmaskedCandidates (key : MCCKey n K p q l)
    (ce : Fin (n * (K + (p + q))) → ZMod 2) :
    Set (Fin (n * (K + (p + q))) → ZMod 2) :=
  (fun v ↦ unpermute key ce - v) '' (key.maskSpan : Set _)

/-- The true unmasked noisy codeword `(m_r S) G_{PQ} + e Rᵀ` belongs to `ℳ` (Equation (21)). -/
theorem true_unmasked_mem_candidates (key : MCCKey n K p q l) (mr : Fin K → ZMod 2)
    (e : Fin (n * (K + (p + q))) → ZMod 2) :
    (mr ᵥ* key.scramble) ᵥ* key.highMemGenMatrix + e ᵥ* key.permMatrixᵀ ∈
      unmaskedCandidates key (encryptWithError key mr e) :=
  ⟨trueMask key mr, trueMask_mem_maskSpan key mr, unpermute_sub_trueMask key mr e⟩

/-- `|ℳ| ≤ 2^l` (Section 5, Step 2, Equation (21)). -/
theorem natCard_unmaskedCandidates_le (key : MCCKey n K p q l)
    (ce : Fin (n * (K + (p + q))) → ZMod 2) :
    Nat.card (unmaskedCandidates key ce) ≤ 2 ^ l := by
  have h1 : Nat.card (unmaskedCandidates key ce) ≤ Nat.card key.maskSpan := by
    unfold unmaskedCandidates
    let g : key.maskSpan → unmaskedCandidates key ce :=
      fun x ↦ ⟨unpermute key ce - x.1, ⟨x.1, x.2, rfl⟩⟩
    apply Nat.card_le_card_of_surjective g
    rintro ⟨y, ⟨v, hv, rfl⟩⟩
    exact ⟨⟨v, hv⟩, rfl⟩
  exact le_trans h1 key.natCard_maskSpan_le

/-! ### Section 5, Steps 3–4: Polynomial Division and Interleaving (Eqs. (22)–(25), (29)) -/

/-- The `j`-th quotient polynomial `(d_l)_j(x) = (c̃ - l)_j(x) / q_j(x)` obtained by Euclidean
division over `𝔽₂[X]` (Section 5, Step 3, Equations (22)–(23)). -/
noncomputable def quotientPoly (key : MCCKey n K p q l)
    (ce : Fin (n * (K + (p + q))) → ZMod 2)
    (maskVec : Fin (n * (K + (p + q))) → ZMod 2) (j : Fin n) : (ZMod 2)[X] :=
  vecToPoly (deinterleave (unpermute key ce - maskVec) j) / key.qPolys j

/-- The `j`-th remainder polynomial `(c̃ - l)_j(x) mod q_j(x)` (Section 5, Step 3). -/
noncomputable def remainderPoly (key : MCCKey n K p q l)
    (ce : Fin (n * (K + (p + q))) → ZMod 2)
    (maskVec : Fin (n * (K + (p + q))) → ZMod 2) (j : Fin n) : (ZMod 2)[X] :=
  vecToPoly (deinterleave (unpermute key ce - maskVec) j) % key.qPolys j

/-- Re-interleaving of the `n` quotient vectors of length `K + p` into a length-`n(K + p)` vector
`d_l` (Section 5, Step 4, Equation (24)). -/
noncomputable def interleavedQuotient (key : MCCKey n K p q l)
    (ce : Fin (n * (K + (p + q))) → ZMod 2)
    (maskVec : Fin (n * (K + (p + q))) → ZMod 2) : Fin (n * (K + p)) → ZMod 2 :=
  interleave (fun j ↦ polyToVec (K + p) (quotientPoly key ce maskVec j))

/-- Semantic identity for the `j`-th Euclidean quotient polynomial (Equation (22)). -/
theorem quotientPoly_eq_div (key : MCCKey n K p q l)
    (ce : Fin (n * (K + (p + q))) → ZMod 2)
    (maskVec : Fin (n * (K + (p + q))) → ZMod 2) (j : Fin n) :
    quotientPoly key ce maskVec j =
      vecToPoly (deinterleave (unpermute key ce - maskVec) j) / key.qPolys j := by
  rfl

/-- Semantic identity for the `j`-th Euclidean remainder polynomial (Section 5, Step 3). -/
theorem remainderPoly_eq_mod (key : MCCKey n K p q l)
    (ce : Fin (n * (K + (p + q))) → ZMod 2)
    (maskVec : Fin (n * (K + (p + q))) → ZMod 2) (j : Fin n) :
    remainderPoly key ce maskVec j =
      vecToPoly (deinterleave (unpermute key ce - maskVec) j) % key.qPolys j := by
  rfl

/-- Semantic identity for the interleaved quotient candidate `d_l` (Equation (24)). -/
theorem interleavedQuotient_eq_interleave (key : MCCKey n K p q l)
    (ce : Fin (n * (K + (p + q))) → ZMod 2)
    (maskVec : Fin (n * (K + (p + q))) → ZMod 2) :
    interleavedQuotient key ce maskVec =
      interleave (fun j ↦ polyToVec (K + p) (quotientPoly key ce maskVec j)) := by
  rfl

/-- The candidate set `𝔇 = {d_l | l ∈ LS(ℒ)}` of interleaved quotients fed to the parallel
Viterbi decoders (Section 5, Step 4, Equation (25)). -/
noncomputable def quotientCandidates (key : MCCKey n K p q l)
    (ce : Fin (n * (K + (p + q))) → ZMod 2) : Set (Fin (n * (K + p)) → ZMod 2) :=
  (interleavedQuotient key ce) '' (key.maskSpan : Set _)

/-- The effective error vector at the Viterbi decoder input produced by dividing the permuted
channel error `e Rᵀ` componentwise by `G_Q(x)` (Section 5, Step 3 & Section 7). -/
noncomputable def quotientErrorVec (key : MCCKey n K p q l)
    (e : Fin (n * (K + (p + q))) → ZMod 2) : Fin (n * (K + p)) → ZMod 2 :=
  interleave (fun j ↦
    polyToVec (K + p) (vecToPoly (deinterleave (e ᵥ* key.permMatrixᵀ) j) / key.qPolys j))

/-- The signed change `α` in Hamming weight introduced by polynomial division:
`α = ∑ j, (wt(e_j / q_j) - wt(e_j))` (Section 7, Equation (29)). -/
noncomputable def divisionErrorDelta (key : MCCKey n K p q l)
    (e : Fin (n * (K + (p + q))) → ZMod 2) : ℤ :=
  ∑ j : Fin n,
    ((polyWeight (vecToPoly (deinterleave (e ᵥ* key.permMatrixᵀ) j) / key.qPolys j) : ℤ) -
      (hammingNorm (deinterleave (e ᵥ* key.permMatrixᵀ) j) : ℤ))

/-- Helper: Euclidean division of `a * d + r` by nonzero `d` in `𝔽₂[X]` splits cleanly as
`(a * d + r) / d = a + r / d` and `(a * d + r) % d = r % d`. -/
private theorem poly_add_mul_div_mod {a d r : (ZMod 2)[X]} (hd : d ≠ 0) :
    (a * d + r) / d = a + r / d ∧ (a * d + r) % d = r % d := by
  have hqr : a * d + r = d * (a + r / d) + r % d := by
    have hdiv := EuclideanDomain.div_add_mod r d
    calc
      a * d + r = a * d + (d * (r / d) + r % d) := by rw [hdiv]
      _ = d * (a + r / d) + r % d := by ring
  have hlt : (r % d).degree < d.degree := Polynomial.degree_mod_lt r hd
  have hdiv2 := EuclideanDomain.div_add_mod (a * d + r) d
  have hlt2 : ((a * d + r) % d).degree < d.degree := Polynomial.degree_mod_lt (a * d + r) hd
  have hdiff : d * ((a * d + r) / d - (a + r / d)) = r % d - (a * d + r) % d := by
    linear_combination hdiv2 + hqr
  have hqeq : (a * d + r) / d = a + r / d := by
    by_contra hne
    have hsub : (a * d + r) / d - (a + r / d) ≠ 0 := sub_ne_zero.mpr hne
    have hdegL : d.degree ≤ (d * ((a * d + r) / d - (a + r / d))).degree := by
      rw [Polynomial.degree_mul]
      have h0 : (0 : WithBot ℕ) ≤ ((a * d + r) / d - (a + r / d)).degree :=
        Polynomial.zero_le_degree_iff.mpr hsub
      calc
        d.degree = d.degree + 0 := (add_zero _).symm
        _ ≤ d.degree + ((a * d + r) / d - (a + r / d)).degree := add_le_add (le_refl d.degree) h0
    have hdegR : (r % d - (a * d + r) % d).degree < d.degree :=
      lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hlt hlt2)
    rw [hdiff] at hdegL
    exact not_lt_of_ge hdegL hdegR
  have hreq : (a * d + r) % d = r % d := by
    rw [hqeq, sub_self, mul_zero] at hdiff
    exact (sub_eq_zero.mp hdiff.symm).symm
  exact ⟨hqeq, hreq⟩

/-- Exact polynomial quotient identity for the true mask `l* = (m_r S) G̃` (Section 5, Step 3,
Equation (23)): dividing `(c̃ - l*)_j` by `q_j` recovers `(m_r S)(x) p_j(x)` plus the divided
error `(e Rᵀ)_j / q_j`. -/
theorem quotientPoly_trueMask_eq (key : MCCKey n K p q l) (mr : Fin K → ZMod 2)
    (e : Fin (n * (K + (p + q))) → ZMod 2) (j : Fin n) :
    quotientPoly key (encryptWithError key mr e) (trueMask key mr) j =
      vecToPoly (mr ᵥ* key.scramble) * key.pPolys j +
        vecToPoly (deinterleave (e ᵥ* key.permMatrixᵀ) j) / key.qPolys j := by
  unfold quotientPoly
  rw [unpermute_sub_trueMask, deinterleave_add, vecToPoly_add, key.highMemGenMatrix_eq,
    vecToPoly_deinterleave_vecMul_convGeneratorMatrix key.natDegree_highMemPolys_le,
    key.highMemPolys_apply, ← mul_assoc]
  exact (poly_add_mul_div_mod (key.hqNeZero j)).1

/-- Exact polynomial remainder invariance for the true mask `l*` (Section 5, Step 3):
the remainder `(c̃ - l*)_j mod q_j` depends solely on the channel error `(e Rᵀ)_j` and vanishes
whenever `e = 0`. -/
theorem remainderPoly_trueMask_eq (key : MCCKey n K p q l) (mr : Fin K → ZMod 2)
    (e : Fin (n * (K + (p + q))) → ZMod 2) (j : Fin n) :
    remainderPoly key (encryptWithError key mr e) (trueMask key mr) j =
      vecToPoly (deinterleave (e ᵥ* key.permMatrixᵀ) j) % key.qPolys j := by
  unfold remainderPoly
  rw [unpermute_sub_trueMask, deinterleave_add, vecToPoly_add, key.highMemGenMatrix_eq,
    vecToPoly_deinterleave_vecMul_convGeneratorMatrix key.natDegree_highMemPolys_le,
    key.highMemPolys_apply, ← mul_assoc]
  exact (poly_add_mul_div_mod (key.hqNeZero j)).2

/-- Exact interleaved quotient identity for the true mask `l*` (Section 5, Step 4, Equation (24)):
`d_{l*} = (m_r S) G_P + quotientErrorVec key e`. -/
theorem interleavedQuotient_trueMask_eq (key : MCCKey n K p q l) (mr : Fin K → ZMod 2)
    (e : Fin (n * (K + (p + q))) → ZMod 2) :
    interleavedQuotient key (encryptWithError key mr e) (trueMask key mr) =
      (mr ᵥ* key.scramble) ᵥ* key.baseGenMatrix + quotientErrorVec key e := by
  unfold interleavedQuotient quotientErrorVec
  rw [key.baseGenMatrix_eq, vecMul_convGeneratorMatrix key.hpDeg, ← interleave_add]
  congr 1
  ext j t
  rw [Pi.add_apply, quotientPoly_trueMask_eq, polyToVec_add, Pi.add_apply]

/-- The candidate set `𝔇` has cardinality at most `2^l` (Section 5, Step 4, Equation (25)). -/
theorem natCard_quotientCandidates_le (key : MCCKey n K p q l)
    (ce : Fin (n * (K + (p + q))) → ZMod 2) :
    Nat.card (quotientCandidates key ce) ≤ 2 ^ l := by
  have h1 : Nat.card (quotientCandidates key ce) ≤ Nat.card key.maskSpan := by
    unfold quotientCandidates
    let g : key.maskSpan → quotientCandidates key ce :=
      fun x ↦ ⟨interleavedQuotient key ce x.1, ⟨x.1, x.2, rfl⟩⟩
    apply Nat.card_le_card_of_surjective g
    rintro ⟨y, ⟨v, hv, rfl⟩⟩
    exact ⟨⟨v, hv⟩, rfl⟩
  exact le_trans h1 key.natCard_maskSpan_le

/-- The true interleaved quotient candidate belongs to `𝔇` (Equation (25)). -/
theorem true_interleavedQuotient_mem (key : MCCKey n K p q l) (mr : Fin K → ZMod 2)
    (e : Fin (n * (K + (p + q))) → ZMod 2) :
    interleavedQuotient key (encryptWithError key mr e) (trueMask key mr) ∈
      quotientCandidates key (encryptWithError key mr e) :=
  ⟨trueMask key mr, trueMask_mem_maskSpan key mr, rfl⟩

/-- When `e = 0`, the quotient error vector vanishes identically. -/
@[simp]
theorem quotientErrorVec_zero (key : MCCKey n K p q l) :
    quotientErrorVec key 0 = 0 := by
  unfold quotientErrorVec
  have hfun : (fun j : Fin n ↦
      polyToVec (K + p) (vecToPoly (deinterleave ((0 : Fin (n * (K + (p + q))) → ZMod 2) ᵥ*
        key.permMatrixᵀ) j) / key.qPolys j)) = 0 := by
    ext j t
    simp [Matrix.zero_vecMul, EuclideanDomain.zero_div]
  rw [hfun, interleave_zero]

/-- Degree bound for polynomial division: if all coefficients of `f` at indices `≥ K + p + q`
vanish and `d.natDegree = q` with `d ≠ 0`, then all coefficients of `f / d` at indices `≥ K + p`
vanish. -/
private theorem coeff_div_eq_zero_of_natDegree_eq {f d : (ZMod 2)[X]} {M q : ℕ}
    (hf : ∀ k, M + q ≤ k → f.coeff k = 0) (hd : d.natDegree = q) (hd0 : d ≠ 0)
    {k : ℕ} (hk : M ≤ k) :
    (f / d).coeff k = 0 := by
  by_cases hq0 : f / d = 0
  · simp [hq0]
  · have hf0 : f ≠ 0 := by
      intro h0
      rw [h0, EuclideanDomain.zero_div] at hq0
      exact hq0 rfl
    have hMpos : 0 < M + q := by
      by_contra h0
      have hMq : M + q = 0 := Nat.eq_zero_of_not_pos h0
      exact hf0 (by ext r; exact hf r (by omega))
    have hfdeg : f.natDegree < M + q := by
      by_contra hge
      have hlead : f.leadingCoeff = 0 := by
        rw [Polynomial.leadingCoeff]
        exact hf f.natDegree (Nat.le_of_not_lt hge)
      exact hf0 (Polynomial.leadingCoeff_eq_zero.mp hlead)
    have hmul : (d * (f / d)).natDegree ≤ f.natDegree := by
      have hdiv := EuclideanDomain.div_add_mod f d
      have hrem_lt : (f % d).degree < d.degree := Polynomial.degree_mod_lt f hd0
      have hd_le : d.degree ≤ (d * (f / d)).degree := by
        rw [Polynomial.degree_mul]
        have h0 : (0 : WithBot ℕ) ≤ (f / d).degree := Polynomial.zero_le_degree_iff.mpr hq0
        calc
          d.degree = d.degree + 0 := (add_zero _).symm
          _ ≤ d.degree + (f / d).degree := add_le_add (le_refl d.degree) h0
      have hlt : (f % d).degree < (d * (f / d)).degree := lt_of_lt_of_le hrem_lt hd_le
      have hdeg_eq : f.degree = (d * (f / d)).degree := by
        conv_lhs => rw [← hdiv]
        exact Polynomial.degree_add_eq_left_of_degree_lt hlt
      have hprod_ne : d * (f / d) ≠ 0 := mul_ne_zero hd0 hq0
      rw [Polynomial.degree_eq_natDegree hf0, Polynomial.degree_eq_natDegree hprod_ne] at hdeg_eq
      exact le_of_eq (WithBot.coe_injective hdeg_eq).symm
    have hnat : (f / d).natDegree < M := by
      rw [Polynomial.natDegree_mul hd0 hq0, hd] at hmul
      omega
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hnat hk)

/-- The Hamming distance between the true quotient candidate `d_{l*}` and the true base codeword
`(m_r S) G_P` equals the Hamming weight of `quotientErrorVec key e`. -/
theorem hammingDist_trueMask_eq_quotientError (key : MCCKey n K p q l) (mr : Fin K → ZMod 2)
    (e : Fin (n * (K + (p + q))) → ZMod 2) :
    hammingDist (interleavedQuotient key (encryptWithError key mr e) (trueMask key mr))
      ((mr ᵥ* key.scramble) ᵥ* key.baseGenMatrix) =
      hammingNorm (quotientErrorVec key e) := by
  rw [interleavedQuotient_trueMask_eq, hammingDist_eq_hammingNorm]
  have hsub : -((mr ᵥ* key.scramble) ᵥ* key.baseGenMatrix + quotientErrorVec key e) +
      (mr ᵥ* key.scramble) ᵥ* key.baseGenMatrix = quotientErrorVec key e := by
    ext c
    simp only [Pi.add_apply, Pi.neg_apply]
    rw [zmod2_neg_eq]
    have hself := zmod2_add_self (((mr ᵥ* key.scramble) ᵥ* key.baseGenMatrix) c)
    calc
      (((mr ᵥ* key.scramble) ᵥ* key.baseGenMatrix) c + quotientErrorVec key e c) +
          ((mr ᵥ* key.scramble) ᵥ* key.baseGenMatrix) c
          = (((mr ᵥ* key.scramble) ᵥ* key.baseGenMatrix) c +
              ((mr ᵥ* key.scramble) ᵥ* key.baseGenMatrix) c) + quotientErrorVec key e c := by ring
      _ = quotientErrorVec key e c := by rw [hself, zero_add]
  rw [hsub]

/-- General upper bound relating the Viterbi input error weight to `wt(e) + α`
(Section 5 Step 5 and Section 7, Equations (29) and (32)). -/
theorem hammingDist_trueMask_le_weight_add_delta (key : MCCKey n K p q l) (mr : Fin K → ZMod 2)
    (e : Fin (n * (K + (p + q))) → ZMod 2) :
    (hammingDist (interleavedQuotient key (encryptWithError key mr e) (trueMask key mr))
        ((mr ᵥ* key.scramble) ᵥ* key.baseGenMatrix) : ℤ) ≤
      (hammingNorm e : ℤ) + divisionErrorDelta key e := by
  rw [hammingDist_trueMask_eq_quotientError]
  unfold quotientErrorVec divisionErrorDelta
  rw [hammingNorm_interleave, ← hammingNorm_unpermute_error key e,
    hammingNorm_eq_sum_deinterleave (e ᵥ* key.permMatrixᵀ)]
  push_cast
  rw [Finset.sum_sub_distrib, add_sub_cancel]
  exact Finset.sum_le_sum fun j _ ↦
    Int.ofNat_le.mpr (hammingNorm_polyToVec_le_polyWeight (K + p) _)

/-- Exact equality `dist(d_{l*}, (m_r S) G_P) = wt(e) + α` whenever every high-memory polynomial
`q_j(x)` has exact degree `q` (Section 5 Step 5, Section 7 Equations (29) and (32)). -/
theorem hammingDist_trueMask_eq_weight_add_delta (key : MCCKey n K p q l)
    (hqExact : ∀ j, (key.qPolys j).natDegree = q) (mr : Fin K → ZMod 2)
    (e : Fin (n * (K + (p + q))) → ZMod 2) :
    (hammingDist (interleavedQuotient key (encryptWithError key mr e) (trueMask key mr))
        ((mr ᵥ* key.scramble) ᵥ* key.baseGenMatrix) : ℤ) =
      (hammingNorm e : ℤ) + divisionErrorDelta key e := by
  rw [hammingDist_trueMask_eq_quotientError]
  unfold quotientErrorVec divisionErrorDelta
  rw [hammingNorm_interleave, ← hammingNorm_unpermute_error key e,
    hammingNorm_eq_sum_deinterleave (e ᵥ* key.permMatrixᵀ)]
  push_cast
  rw [Finset.sum_sub_distrib, add_sub_cancel]
  congr 1
  ext j
  congr 1
  apply hammingNorm_polyToVec_eq_polyWeight
  intro k hk
  refine coeff_div_eq_zero_of_natDegree_eq (M := K + p) (q := q) ?_ (hqExact j) (key.hqNeZero j) hk
  intro r hr
  have hr' : K + (p + q) ≤ r := by omega
  exact coeff_vecToPoly_eq_zero _ hr'

/-! ### Section 5, Steps 5–6: Decryption Correctness & Plaintext Recovery (Eqs. (26)–(28)) -/

/-- Step 6 recovery of `m_r` from a decoded transformed message `u = m_r S`:
`m_r = u S⁻¹` (Section 5, Step 6, Equation (27)). -/
noncomputable def recoverMaskedMessage (key : MCCKey n K p q l) (u : Fin K → ZMod 2) :
    Fin K → ZMod 2 :=
  u ᵥ* key.scrambleInv

/-- Multiplying `m_r S` on the right by `S⁻¹` recovers `m_r` exactly (Equation (27)). -/
@[simp]
theorem recoverMaskedMessage_scramble (key : MCCKey n K p q l) (mr : Fin K → ZMod 2) :
    recoverMaskedMessage key (mr ᵥ* key.scramble) = mr := by
  unfold recoverMaskedMessage
  rw [Matrix.vecMul_vecMul, key.scramble_mul_scrambleInv, Matrix.vecMul_one]

/-- **Noiseless Exact Decryption Theorem (Section 5, Steps 1–6)**:
When `e = 0`, at least one base polynomial `p_i(x)` is nonzero, and `crcPoly` has degree `rDeg ≤ K`,
the true mask candidate `d_{l*} ∈ 𝔇` equals the exact base codeword `(m_r S) G_P` at Hamming
distance `0`, every `j`-th polynomial remainder vanishes, inverting `G_P` and `S` uniquely recovers
`m_r`, `m_r` passes CRC validation, and discarding the `rDeg` CRC bits recovers `m`. -/
theorem noiseless_decryption_exact {rDeg : ℕ} (key : MCCKey n K p q l)
    (hpNz : ∃ i, key.pPolys i ≠ 0) {crcPoly : (ZMod 2)[X]}
    (hK : rDeg ≤ K) (hdeg : crcPoly.natDegree = rDeg) (hcr : crcPoly ≠ 0)
    (m : Fin (K - rDeg) → ZMod 2) :
    let mr := crcEncode (K := K) (rDeg := rDeg) crcPoly m
    let ce := encryptPlaintext (rDeg := rDeg) key crcPoly m 0
    let dTrue := interleavedQuotient key ce (trueMask key mr)
    dTrue ∈ quotientCandidates key ce ∧
      dTrue = (mr ᵥ* key.scramble) ᵥ* key.baseGenMatrix ∧
      (∀ j, remainderPoly key ce (trueMask key mr) j = 0) ∧
      (∀ u : Fin K → ZMod 2, u ᵥ* key.baseGenMatrix = dTrue →
        recoverMaskedMessage key u = mr ∧
          crcValid crcPoly (recoverMaskedMessage key u) ∧
          crcStrip (rDeg := rDeg) (recoverMaskedMessage key u) = m) := by
  intro mr ce dTrue
  have hdEq : dTrue = (mr ᵥ* key.scramble) ᵥ* key.baseGenMatrix := by
    dsimp [dTrue, ce, encryptPlaintext]
    rw [interleavedQuotient_trueMask_eq, quotientErrorVec_zero, add_zero]
  refine ⟨true_interleavedQuotient_mem key mr 0, hdEq, ?_, ?_⟩
  · intro j
    dsimp [ce, encryptPlaintext]
    rw [remainderPoly_trueMask_eq]
    simp [Matrix.zero_vecMul, EuclideanDomain.zero_mod]
  · intro u hu
    have hinj := vecMul_convGeneratorMatrix_injective (K := K) key.hpDeg hpNz
    rw [hdEq, key.baseGenMatrix_eq] at hu
    have huEq : u = mr ᵥ* key.scramble := hinj hu
    rw [huEq, recoverMaskedMessage_scramble]
    exact ⟨rfl, crcValid_crcEncode hK hdeg hcr m, crcStrip_crcEncode hdeg hcr m⟩

/-- **Noisy Bounded-Distance Parallel Decryption Theorem (Section 5, Steps 1–6, Eqs. (26)–(28))**:
Suppose the base convolutional code `C_P = Im(G_P)` has minimum Hamming distance at least
`2 * t + 1`, at least one `p_i(x) ≠ 0`, and for a plaintext `m` with CRC polynomial `crcPoly`
(of degree `rDeg ≤ K`) and channel error `e`:
1. the quotient error weight satisfies `hammingNorm (quotientErrorVec key e) ≤ t`;
2. every incorrect mask candidate `v ∈ LS(ℒ) \ {l*}` lies strictly farther from `C_P` than the
   true candidate `d_{l*}` (the polynomial-ambiguity separation property of Section 5 Step 5).

Then:
- `(m_r S) G_P` is the strictly unique nearest codeword in `C_P` to `d_{l*}`;
- `d_{l*}` achieves the strictly unique global minimum Hamming distance to `C_P` across all
  candidates in `𝔇`;
- any `(v, u)` achieving the minimum distance over `v ∈ LS(ℒ)` and `u ∈ 𝔽₂^K` satisfies
  `u ᵥ* S⁻¹ = m_r`, passes CRC validation (`crcValid`), and yields `crcStrip (u ᵥ* S⁻¹) = m`. -/
theorem noisy_bounded_distance_recovery {rDeg t : ℕ} (key : MCCKey n K p q l)
    (hpNz : ∃ i, key.pPolys i ≠ 0)
    (hdmin : 2 * t + 1 ≤ (key.baseCode : Set (Fin (n * (K + p)) → ZMod 2)).hammingMinDist)
    {crcPoly : (ZMod 2)[X]} (hK : rDeg ≤ K) (hdeg : crcPoly.natDegree = rDeg) (hcr : crcPoly ≠ 0)
    (m : Fin (K - rDeg) → ZMod 2) (e : Fin (n * (K + (p + q))) → ZMod 2)
    (herr : hammingNorm (quotientErrorVec key e) ≤ t)
    (hsep : ∀ v ∈ key.maskSpan,
      v ≠ trueMask key (crcEncode (K := K) (rDeg := rDeg) crcPoly m) →
      hammingNorm (quotientErrorVec key e) <
        TauCeti.hammingDistInf
          (interleavedQuotient key (encryptPlaintext (rDeg := rDeg) key crcPoly m e) v)
          (key.baseCode : Set (Fin (n * (K + p)) → ZMod 2))) :
    let mr := crcEncode (K := K) (rDeg := rDeg) crcPoly m
    let ce := encryptPlaintext (rDeg := rDeg) key crcPoly m e
    let dTrue := interleavedQuotient key ce (trueMask key mr)
    let cTrue := (mr ᵥ* key.scramble) ᵥ* key.baseGenMatrix
    (∀ c ∈ key.baseCode, c ≠ cTrue → hammingDist dTrue cTrue < hammingDist dTrue c) ∧
      TauCeti.hammingDistInf dTrue (key.baseCode : Set _) = hammingNorm (quotientErrorVec key e) ∧
      (∀ v ∈ key.maskSpan, ∀ u : Fin K → ZMod 2,
        hammingDist (interleavedQuotient key ce v) (u ᵥ* key.baseGenMatrix) ≤
          hammingNorm (quotientErrorVec key e) →
        v = trueMask key mr ∧
          recoverMaskedMessage key u = mr ∧
          crcValid crcPoly (recoverMaskedMessage key u) ∧
          crcStrip (rDeg := rDeg) (recoverMaskedMessage key u) = m) := by
  intro mr ce dTrue cTrue
  have hcTrueMem : cTrue ∈ (key.baseCode : Set _) :=
    key.mem_baseCode_iff.mpr ⟨mr ᵥ* key.scramble, rfl⟩
  have hdistTrue : hammingDist dTrue cTrue = hammingNorm (quotientErrorVec key e) :=
    hammingDist_trueMask_eq_quotientError key mr e
  have hball : dTrue ∈ TauCeti.hammingBall cTrue t := by
    rw [TauCeti.mem_hammingBall, hammingDist_comm, hdistTrue]
    exact herr
  have huniq : ∀ c ∈ key.baseCode, c ≠ cTrue → hammingDist dTrue cTrue < hammingDist dTrue c := by
    intro c hc hne
    exact TauCeti.hammingDist_lt_of_mem_hammingBall_of_ne hdmin hcTrueMem hc hne.symm hball
  have hinfEq : TauCeti.hammingDistInf dTrue (key.baseCode : Set _) =
      hammingNorm (quotientErrorVec key e) := by
    apply le_antisymm
    · rw [← hdistTrue]
      exact TauCeti.hammingDistInf_le hcTrueMem
    · have hne : (key.baseCode : Set _).Nonempty := ⟨cTrue, hcTrueMem⟩
      rcases TauCeti.exists_mem_hammingDist_eq_hammingDistInf dTrue hne with ⟨c, hc, hceq⟩
      rw [← hceq, ← hdistTrue]
      by_cases hcc : c = cTrue
      · rw [hcc]
      · exact le_of_lt (huniq c hc hcc)
  refine ⟨huniq, hinfEq, ?_⟩
  intro v hv u hle
  have hvEq : v = trueMask key mr := by
    by_contra hne
    have hgt := hsep v hv hne
    have hinfLe : TauCeti.hammingDistInf (interleavedQuotient key ce v) (key.baseCode : Set _) ≤
        hammingDist (interleavedQuotient key ce v) (u ᵥ* key.baseGenMatrix) :=
      TauCeti.hammingDistInf_le (key.mem_baseCode_iff.mpr ⟨u, rfl⟩)
    have hgt' : hammingNorm (quotientErrorVec key e) <
        TauCeti.hammingDistInf (interleavedQuotient key ce v) (key.baseCode : Set _) := hgt
    omega
  subst hvEq
  have hcEq : u ᵥ* key.baseGenMatrix = cTrue := by
    by_contra hne
    have hlt := huniq (u ᵥ* key.baseGenMatrix) (key.mem_baseCode_iff.mpr ⟨u, rfl⟩) hne
    rw [hdistTrue] at hlt
    have hle' : hammingDist dTrue (u ᵥ* key.baseGenMatrix) ≤
        hammingNorm (quotientErrorVec key e) := hle
    omega
  have hinj := vecMul_convGeneratorMatrix_injective (K := K) key.hpDeg hpNz
  dsimp only [cTrue] at hcEq
  rw [key.baseGenMatrix_eq] at hcEq
  have huEq : u = mr ᵥ* key.scramble := hinj hcEq
  rw [huEq, recoverMaskedMessage_scramble]
  exact ⟨rfl, rfl, crcValid_crcEncode hK hdeg hcr m, crcStrip_crcEncode hdeg hcr m⟩

end Papers.arxiv_2512_02822
