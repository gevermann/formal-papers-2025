module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William J Buchanan, Hisham Ali, "Evaluation
   of Privacy-aware Support Vector Machine (SVM) Learning using Homomorphic Encryption",
   arXiv:2503.04652, https://arxiv.org/abs/2503.04652. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.MachineLearning.LossMinimization.Hinge
public import Papers.arxiv_2503_04652.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Data.ZMod.ValMinAbs

/-!
# CKKS Canonical Embedding, Homomorphic Error Bounds, and Encrypted SVM Classification

Formal proofs for the CKKS approximate homomorphic encryption arithmetic, Galois slot rotations,
SVM decision functions, Algorithm 1 (`alg:homomorphic_svm`, §5.2), and Appendix A packed
inner-product masking in William J. Buchanan and Hisham Ali, *Evaluation of Privacy-aware Support
Vector Machine (SVM) Learning using Homomorphic Encryption* (`arXiv:2503.04652`):

- Canonical embedding `ℓ¹` norm bounds, exact odd-index Galois slot permutation
  `intCanonicalEmbed_galoisMap`, and modular `ZMod q` no-wrap recovery via
  `TauCeti.ZMod.valMinAbs_intCast_of_two_mul_natAbs_lt`.
- Quantitative CKKS error bounds for encryption/decryption, addition, finite sums,
  plaintext-ciphertext multiplication, rescaling (`ckksRescale`), key-switching relinearization
  (`ckksMulRelin`), full multiplication (`ckksMul`), and iterative exponentiation (`ckksPow`).
- Classification fidelity theorems for Algorithm 1 (`homomorphicLinearSvm_correct` and
  `homomorphicPolySvm_correct`), bridge to `Cslib.MachineLearning.hingeLoss` and Appendix A's dual
  polynomial kernel SVM, Appendix A packed-slot inner-product + masking soundness on
  `Cslib.Negacyclic ℤ 8`, unconditional non-degenerate joint witnesses, and a small-scale
  misclassification sharpness witness.
-/

public section

namespace Papers.arxiv_2503_04652

/-! ### Canonical Embedding Bounds, Galois Slot Rotation, and Mod-q No-Wrap Bridge -/

/-- Canonical embedding magnitude in every slot is bounded by the `ℓ¹` coefficient norm:
`‖σ(a)_j‖ ≤ ∑ i, |a_i|`. -/
theorem norm_intCanonicalEmbed_le_l1 {n : ℕ} (hn : n ≠ 0) (a : Cslib.Negacyclic ℤ n) (j : Fin n) :
    ‖intCanonicalEmbed hn a j‖ ≤ negacyclicL1Norm a := by
  rw [intCanonicalEmbed_apply, negacyclicL1Norm_eq_sum]
  calc ‖∑ i : Fin n, (a.coeffs i : ℂ) * canonicalRoot n j ^ (i : ℕ)‖
      ≤ ∑ i : Fin n, ‖(a.coeffs i : ℂ) * canonicalRoot n j ^ (i : ℕ)‖ := norm_sum_le _ _
    _ = ∑ i : Fin n, |(a.coeffs i : ℝ)| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_mul, norm_pow, norm_canonicalRoot, one_pow, mul_one, Complex.norm_intCast]

/-- Uniform coefficient bound `|a_i| ≤ B` implies `‖σ(a)_j‖ ≤ n · B` in every slot. -/
theorem norm_intCanonicalEmbed_le_of_coeff_le {n : ℕ} (hn : n ≠ 0) {a : Cslib.Negacyclic ℤ n}
    {B : ℝ} (hB : ∀ i : Fin n, |(a.coeffs i : ℝ)| ≤ B) (j : Fin n) :
    ‖intCanonicalEmbed hn a j‖ ≤ (n : ℝ) * B :=
  le_trans (norm_intCanonicalEmbed_le_l1 hn a j) (negacyclicL1Norm_le_of_coeff_le hB)

/-- Raising the primitive `2n`-th root `ζ_j` to any odd power `g` yields `ζ_{galoisSlotPerm j}`.
-/
theorem canonicalRoot_pow_odd_eq {n g : ℕ} (hn : n ≠ 0) (hg : Odd g) (j : Fin n) :
    canonicalRoot n j ^ g = canonicalRoot n (galoisSlotPerm hn g j) := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hodd : Odd ((2 * (j : ℕ) + 1) * g) := Odd.mul ⟨j, by ring⟩ hg
  set r : ℕ := ((2 * (j : ℕ) + 1) * g) % (2 * n)
  set q : ℕ := ((2 * (j : ℕ) + 1) * g) / (2 * n)
  have hdiv : 2 * n * q + r = (2 * (j : ℕ) + 1) * g := Nat.div_add_mod _ _
  have hr_odd : Odd r := by
    rcases hodd with ⟨m, hm⟩
    set nq : ℕ := n * q
    have hdiv' : 2 * nq + r = 2 * m + 1 := by
      calc 2 * nq + r = 2 * n * q + r := by dsimp only [nq]; ring
        _ = (2 * (j : ℕ) + 1) * g := hdiv
        _ = 2 * m + 1 := hm
    refine ⟨m - nq, ?_⟩
    omega
  have hr_eq : 2 * (galoisSlotPerm hn g j : ℕ) + 1 = r := by
    rw [galoisSlotPerm_val]
    rcases hr_odd with ⟨k, hk⟩
    omega
  rw [canonicalRoot_eq_exp, canonicalRoot_eq_exp, ← Complex.exp_nat_mul]
  have harg : (g : ℂ) * (Complex.I * Real.pi * (2 * (j : ℕ) + 1) / n) =
      Complex.I * Real.pi * (2 * (galoisSlotPerm hn g j : ℕ) + 1) / n +
        (q : ℂ) * (2 * Real.pi * Complex.I) := by
    have hdivC : (2 * (n : ℂ) * (q : ℂ) + (2 * (galoisSlotPerm hn g j : ℕ) + 1 : ℂ)) =
        (2 * (j : ℕ) + 1 : ℂ) * (g : ℂ) := by
      rw [← hr_eq] at hdiv
      exact_mod_cast hdiv
    field_simp [hnC]
    rw [mul_comm (g : ℂ), ← hdivC]
    ring
  rw [harg, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]

/-- Exact Galois slot-permutation theorem for `Cslib.Negacyclic ℤ n`: for every `n ≠ 0` and odd
`g`, the canonical embedding of `galoisMap hn hg a` at slot `j` equals the embedding of `a` at
`galoisSlotPerm hn g j`. -/
theorem intCanonicalEmbed_galoisMap {n g : ℕ} (hn : n ≠ 0) (hg : Odd g)
    (a : Cslib.Negacyclic ℤ n) (j : Fin n) :
    intCanonicalEmbed hn (galoisMap hn hg a) j =
      intCanonicalEmbed hn a (galoisSlotPerm hn g j) := by
  rw [intCanonicalEmbed_eq_canonicalEmbed, negacyclicMap_intCast_galoisMap,
    canonicalEmbed_eq_eval, canonicalEmbedEval_galoisMap, intCanonicalEmbed_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coeffs_negacyclicMap, eq_intCast, canonicalRoot_pow_odd_eq hn hg j]

/-- Applying `ckksGaloisApply hn hg` to a ciphertext and `galoisMap hn hg` to the secret key
permutes the decrypted slots by `galoisSlotPerm hn g`. -/
theorem ckksDecrypt_galoisApply {n g : ℕ} (hn : n ≠ 0) (hg : Odd g) (ct : CkksCiphertext n)
    (s : Cslib.Negacyclic ℤ n) (j : Fin n) :
    ckksDecrypt hn (ckksGaloisApply hn hg ct) (galoisMap hn hg s) j =
      ckksDecrypt hn ct s (galoisSlotPerm hn g j) := by
  rw [ckksDecrypt_apply, ckksDecrypt_apply, ckksPhase_eq, ckksPhase_eq, ckksGaloisApply_c0,
    ckksGaloisApply_c1, ckksGaloisApply_scale, ← map_mul, ← map_add,
    intCanonicalEmbed_galoisMap]

/-- Modular `ZMod q` no-wrap bridge: if every coefficient of the integer RLWE phase `c₀ + c₁ s`
has magnitude strictly less than `q / 2` (`2 * |phase_i| < q`), reducing `(c₀, c₁, s)` modulo `q`
and applying `liftCenteredPoly` recovers `ckksPhase ct s` identically. -/
theorem ckksPhase_liftCentered_mod_eq {n q : ℕ} (ct : CkksCiphertext n)
    (s : Cslib.Negacyclic ℤ n)
    (hnowrap : ∀ i : Fin n, 2 * ((ckksPhase ct s).coeffs i).natAbs < q) :
    let castQ := negacyclicMap (Int.castRingHom (ZMod q))
    liftCenteredPoly (castQ ct.c0 + castQ ct.c1 * castQ s) = ckksPhase ct s := by
  intro castQ
  apply Cslib.Negacyclic.ext
  funext i
  rw [coeffs_liftCenteredPoly, ← map_mul, ← map_add, ← ckksPhase_eq, coeffs_negacyclicMap,
    eq_intCast]
  exact TauCeti.ZMod.valMinAbs_intCast_of_two_mul_natAbs_lt (hnowrap i)

/-! ### CKKS Rounding, Encryption, Rescaling, Relinearization, and Multiplication Bounds -/

/-- Rounding-division embedding error bound: dividing coefficients of `a ∈ ℤ[X] / (X^n + 1)` by
`Δ` and rounding to the nearest integer perturbs each canonical-embedding slot by at most `n / 2`.
-/
theorem norm_intCanonicalEmbed_roundDiv_sub_le {n : ℕ} (hn : n ≠ 0)
    (a : Cslib.Negacyclic ℤ n) (Δ : ℝ) (j : Fin n) :
    ‖intCanonicalEmbed hn (roundDivNegacyclic a Δ) j -
        intCanonicalEmbed hn a j / (Δ : ℂ)‖ ≤ (n : ℝ) / 2 := by
  rw [intCanonicalEmbed_apply, intCanonicalEmbed_apply, Finset.sum_div, ← Finset.sum_sub_distrib]
  calc ‖∑ i : Fin n,
          (((roundDivNegacyclic a Δ).coeffs i : ℂ) * canonicalRoot n j ^ (i : ℕ) -
            (a.coeffs i : ℂ) * canonicalRoot n j ^ (i : ℕ) / (Δ : ℂ))‖
      ≤ ∑ i : Fin n,
          ‖((roundDivNegacyclic a Δ).coeffs i : ℂ) * canonicalRoot n j ^ (i : ℕ) -
            (a.coeffs i : ℂ) * canonicalRoot n j ^ (i : ℕ) / (Δ : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, ((1 : ℝ) / 2) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [coeffs_roundDivNegacyclic]
        have hfac :
            ((round ((a.coeffs i : ℝ) / Δ) : ℤ) : ℂ) * canonicalRoot n j ^ (i : ℕ) -
              (a.coeffs i : ℂ) * canonicalRoot n j ^ (i : ℕ) / (Δ : ℂ) =
            (((round ((a.coeffs i : ℝ) / Δ) : ℝ) - (a.coeffs i : ℝ) / Δ : ℝ) : ℂ) *
              canonicalRoot n j ^ (i : ℕ) := by
          push_cast
          ring
        rw [hfac, norm_mul, norm_pow, norm_canonicalRoot, one_pow, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_sub_comm]
        exact abs_sub_round ((a.coeffs i : ℝ) / Δ)
    _ = (n : ℝ) / 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Algebraic cancellation for concrete CKKS RLWE encryption (§2.7): `ckksPhase (ckksEncrypt ...) s
= m + e`. -/
theorem ckksPhase_ckksEncrypt {n : ℕ} (m s a e : Cslib.Negacyclic ℤ n)
    (scale : ℝ) (hscale : 0 < scale) :
    ckksPhase (ckksEncrypt m s a e scale hscale) s = m + e := by
  rw [ckksPhase_eq, ckksEncrypt_c0, ckksEncrypt_c1]
  ring

/-- CKKS decryption error bound for a freshly encrypted ciphertext: combining plaintext encoding
error `ε_enc` and RLWE encryption noise `e`, the slot error is at most
`ε_enc + negacyclicL1Norm e / Δ`. -/
theorem ckksDecrypt_ckksEncrypt_error {n : ℕ} (hn : n ≠ 0) (m s a e : Cslib.Negacyclic ℤ n)
    (scale : ℝ) (hscale : 0 < scale) (j : Fin n) (z : ℂ) {ε_enc : ℝ}
    (henc : ‖intCanonicalEmbed hn m j / (scale : ℂ) - z‖ ≤ ε_enc) :
    ‖ckksDecrypt hn (ckksEncrypt m s a e scale hscale) s j - z‖ ≤
      ε_enc + negacyclicL1Norm e / scale := by
  rw [ckksDecrypt_apply, ckksPhase_ckksEncrypt, ckksEncrypt_scale, map_add, Pi.add_apply, add_div]
  have hsplit :
      intCanonicalEmbed hn m j / (scale : ℂ) + intCanonicalEmbed hn e j / (scale : ℂ) - z =
        (intCanonicalEmbed hn m j / (scale : ℂ) - z) + intCanonicalEmbed hn e j / (scale : ℂ) := by
    ring
  rw [hsplit]
  calc ‖(intCanonicalEmbed hn m j / (scale : ℂ) - z) + intCanonicalEmbed hn e j / (scale : ℂ)‖
      ≤ ‖intCanonicalEmbed hn m j / (scale : ℂ) - z‖ + ‖intCanonicalEmbed hn e j / (scale : ℂ)‖ :=
        norm_add_le _ _
    _ ≤ ε_enc + negacyclicL1Norm e / scale := by
        refine add_le_add henc ?_
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hscale]
        exact div_le_div_of_nonneg_right (norm_intCanonicalEmbed_le_l1 hn e j) (le_of_lt hscale)

/-- Decryption of the zero ciphertext vanishes in every slot. -/
theorem ckksDecrypt_ckksZero {n : ℕ} (hn : n ≠ 0) (scale : ℝ) (hscale : 0 < scale)
    (s : Cslib.Negacyclic ℤ n) (j : Fin n) :
    ckksDecrypt hn (ckksZero scale hscale) s j = 0 := by
  rw [ckksDecrypt_apply, ckksPhase_eq, ckksZero_c0, ckksZero_c1, zero_mul, add_zero, map_zero,
    Pi.zero_apply, zero_div]

/-- Decryption error of the constant-one ciphertext `ckksOne Δ` is at most `1 / (2 Δ)`. -/
theorem ckksDecrypt_ckksOne_error {n : ℕ} (hn : n ≠ 0) (scale : ℝ) (hscale : 0 < scale)
    (s : Cslib.Negacyclic ℤ n) (j : Fin n) :
    ‖ckksDecrypt hn (ckksOne scale hscale) s j - 1‖ ≤ 1 / (2 * scale) := by
  rw [ckksDecrypt_apply, ckksPhase_eq, ckksOne_c0, ckksOne_c1, ckksOne_scale, zero_mul, add_zero]
  have hembed : intCanonicalEmbed hn ((round scale : ℤ) • (1 : Cslib.Negacyclic ℤ n)) j =
      ((round scale : ℤ) : ℂ) := by
    rw [intCanonicalEmbed_apply]
    have hcoeff : ∀ i : Fin n,
        (((round scale : ℤ) • (1 : Cslib.Negacyclic ℤ n)).coeffs i : ℂ) *
          canonicalRoot n j ^ (i : ℕ) =
        if (i : ℕ) = 0 then ((round scale : ℤ) : ℂ) else 0 := by
      intro i
      simp only [Cslib.Negacyclic.coeffs_smul, Pi.smul_apply, Cslib.Negacyclic.coeffs_one,
        smul_eq_mul]
      split_ifs with hi
      · simp [hi]
      · simp
    simp_rw [hcoeff]
    have h0 : (⟨0, Nat.pos_of_ne_zero hn⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) :=
      Finset.mem_univ _
    rw [Finset.sum_eq_single ⟨0, Nat.pos_of_ne_zero hn⟩]
    · simp
    · intro b _ hb
      have hb0 : (b : ℕ) ≠ 0 := fun h ↦ hb (Fin.ext h)
      simp [hb0]
    · intro h; exact absurd h0 h
  rw [hembed]
  have hsC : (scale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hscale)
  have hsub : ((round scale : ℤ) : ℂ) / (scale : ℂ) - 1 =
      ((((round scale : ℝ) - scale) / scale : ℝ) : ℂ) := by
    push_cast
    field_simp [hsC]
  rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hscale, abs_sub_comm]
  calc |scale - (round scale : ℝ)| / scale
      ≤ (1 / 2) / scale := div_le_div_of_nonneg_right (abs_sub_round scale) (le_of_lt hscale)
    _ = 1 / (2 * scale) := by ring

/-- Exact slotwise additivity of CKKS decryption on equal-scale ciphertexts. -/
theorem ckksDecrypt_ckksAdd {n : ℕ} (hn : n ≠ 0) (ct₁ ct₂ : CkksCiphertext n)
    (hscale : ct₁.scale = ct₂.scale) (s : Cslib.Negacyclic ℤ n) (j : Fin n) :
    ckksDecrypt hn (ckksAdd ct₁ ct₂) s j =
      ckksDecrypt hn ct₁ s j + ckksDecrypt hn ct₂ s j := by
  rw [ckksDecrypt_apply, ckksDecrypt_apply, ckksDecrypt_apply, ckksPhase_eq, ckksPhase_eq,
    ckksPhase_eq, ckksAdd_c0, ckksAdd_c1, ckksAdd_scale, hscale]
  have hlin : (ct₁.c0 + ct₂.c0) + (ct₁.c1 + ct₂.c1) * s =
      (ct₁.c0 + ct₁.c1 * s) + (ct₂.c0 + ct₂.c1 * s) := by ring
  rw [hlin, map_add, Pi.add_apply, add_div]

/-- Additive error propagation for `ckksAdd` on equal-scale ciphertexts. -/
theorem ckksDecrypt_ckksAdd_error {n : ℕ} (hn : n ≠ 0) (ct₁ ct₂ : CkksCiphertext n)
    (hscale : ct₁.scale = ct₂.scale) (s : Cslib.Negacyclic ℤ n) (j : Fin n)
    {z₁ z₂ : ℂ} {ε₁ ε₂ : ℝ}
    (h₁ : ‖ckksDecrypt hn ct₁ s j - z₁‖ ≤ ε₁)
    (h₂ : ‖ckksDecrypt hn ct₂ s j - z₂‖ ≤ ε₂) :
    ‖ckksDecrypt hn (ckksAdd ct₁ ct₂) s j - (z₁ + z₂)‖ ≤ ε₁ + ε₂ := by
  rw [ckksDecrypt_ckksAdd hn ct₁ ct₂ hscale s j]
  have hsplit : ckksDecrypt hn ct₁ s j + ckksDecrypt hn ct₂ s j - (z₁ + z₂) =
      (ckksDecrypt hn ct₁ s j - z₁) + (ckksDecrypt hn ct₂ s j - z₂) := by ring
  rw [hsplit]
  exact le_trans (norm_add_le _ _) (add_le_add h₁ h₂)

/-- Exact slotwise decryption of a finite homomorphic sum `ckksSum` at common scale `Δ`. -/
theorem ckksDecrypt_ckksSum {n d : ℕ} (hn : n ≠ 0) (scale : ℝ) (hscale : 0 < scale)
    (cts : Fin d → CkksCiphertext n) (hscales : ∀ i : Fin d, (cts i).scale = scale)
    (s : Cslib.Negacyclic ℤ n) (j : Fin n) :
    ckksDecrypt hn (ckksSum scale hscale cts) s j =
      ∑ i : Fin d, ckksDecrypt hn (cts i) s j := by
  induction d with
  | zero =>
    rw [ckksSum_zero, Finset.univ_eq_empty, Finset.sum_empty]
    exact ckksDecrypt_ckksZero hn scale hscale s j
  | succ k ih =>
    rw [ckksSum_succ, ckksDecrypt_ckksAdd hn _ _ (by rw [ckksSum_scale, hscales (Fin.last k)]),
      Fin.sum_univ_castSucc, ih (fun i ↦ cts i.castSucc) (fun i ↦ hscales i.castSucc)]

/-- Exact slotwise multiplicativity of plaintext-ciphertext multiplication `ckksMulPlain`. -/
theorem ckksDecrypt_ckksMulPlain {n : ℕ} (hn : n ≠ 0) (ct : CkksCiphertext n)
    (pt : Cslib.Negacyclic ℤ n) (ptScale : ℝ) (hptScale : 0 < ptScale)
    (s : Cslib.Negacyclic ℤ n) (j : Fin n) :
    ckksDecrypt hn (ckksMulPlain ct pt ptScale hptScale) s j =
      ckksDecrypt hn ct s j * (intCanonicalEmbed hn pt j / (ptScale : ℂ)) := by
  rw [ckksDecrypt_apply, ckksDecrypt_apply, ckksPhase_eq, ckksPhase_eq, ckksMulPlain_c0,
    ckksMulPlain_c1, ckksMulPlain_scale]
  have hfac : ct.c0 * pt + ct.c1 * pt * s = (ct.c0 + ct.c1 * s) * pt := by ring
  rw [hfac, map_mul, Pi.mul_apply, Complex.ofReal_mul, mul_div_mul_comm]

/-- Quantitative CKKS rescaling error bound (§2.7, `main.tex:244`): rescaling a ciphertext by
`factor > 0` perturbs each decoded slot by at most
`(n / 2) * (1 + negacyclicL1Norm s) / (ct.scale / factor)`. -/
theorem ckksDecrypt_ckksRescale_error {n : ℕ} (hn : n ≠ 0) (ct : CkksCiphertext n)
    (factor : ℝ) (hfactor : 0 < factor) (s : Cslib.Negacyclic ℤ n) (j : Fin n) :
    ‖ckksDecrypt hn (ckksRescale ct factor hfactor) s j - ckksDecrypt hn ct s j‖ ≤
      ((n : ℝ) / 2) * (1 + negacyclicL1Norm s) / (ct.scale / factor) := by
  have hnew_pos : 0 < ct.scale / factor := div_pos ct.scale_pos hfactor
  have hfacC : (factor : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hfactor)
  have hsC : (ct.scale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ct.scale_pos)
  rw [ckksDecrypt_apply, ckksDecrypt_apply, ckksPhase_eq, ckksPhase_eq, ckksRescale_c0,
    ckksRescale_c1, ckksRescale_scale]
  have hsub :
      intCanonicalEmbed hn (roundDivNegacyclic ct.c0 factor +
          roundDivNegacyclic ct.c1 factor * s) j / ((ct.scale / factor : ℝ) : ℂ) -
        intCanonicalEmbed hn (ct.c0 + ct.c1 * s) j / (ct.scale : ℂ) =
      ((intCanonicalEmbed hn (roundDivNegacyclic ct.c0 factor) j -
          intCanonicalEmbed hn ct.c0 j / (factor : ℂ)) +
        (intCanonicalEmbed hn (roundDivNegacyclic ct.c1 factor) j -
          intCanonicalEmbed hn ct.c1 j / (factor : ℂ)) * intCanonicalEmbed hn s j) /
        ((ct.scale / factor : ℝ) : ℂ) := by
    simp only [map_add, map_mul, Pi.add_apply, Pi.mul_apply, Complex.ofReal_div]
    field_simp [hfacC, hsC]
    ring
  rw [hsub, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hnew_pos]
  refine div_le_div_of_nonneg_right ?_ (le_of_lt hnew_pos)
  have h0 := norm_intCanonicalEmbed_roundDiv_sub_le hn ct.c0 factor j
  have h1 := norm_intCanonicalEmbed_roundDiv_sub_le hn ct.c1 factor j
  have hs := norm_intCanonicalEmbed_le_l1 hn s j
  calc ‖(intCanonicalEmbed hn (roundDivNegacyclic ct.c0 factor) j -
            intCanonicalEmbed hn ct.c0 j / (factor : ℂ)) +
          (intCanonicalEmbed hn (roundDivNegacyclic ct.c1 factor) j -
            intCanonicalEmbed hn ct.c1 j / (factor : ℂ)) * intCanonicalEmbed hn s j‖
      ≤ ‖intCanonicalEmbed hn (roundDivNegacyclic ct.c0 factor) j -
            intCanonicalEmbed hn ct.c0 j / (factor : ℂ)‖ +
          ‖intCanonicalEmbed hn (roundDivNegacyclic ct.c1 factor) j -
            intCanonicalEmbed hn ct.c1 j / (factor : ℂ)‖ * ‖intCanonicalEmbed hn s j‖ := by
        rw [← norm_mul]
        exact norm_add_le _ _
    _ ≤ (n : ℝ) / 2 + ((n : ℝ) / 2) * negacyclicL1Norm s := by
        refine add_le_add h0 ?_
        exact mul_le_mul h1 hs (norm_nonneg _) (by positivity)
    _ = ((n : ℝ) / 2) * (1 + negacyclicL1Norm s) := by ring

/-- Quantitative CKKS relinearization error bound for `ckksMulRelin`: the decoded slot error
relative to the exact product `dec(ct₁) * dec(ct₂)` is bounded explicitly by key-switching rounding
and `ckksRelinError evk s`. -/
theorem ckksDecrypt_ckksMulRelin_error {n : ℕ} (hn : n ≠ 0) (evk : CkksRelinKey n)
    (ct₁ ct₂ : CkksCiphertext n) (s : Cslib.Negacyclic ℤ n) (j : Fin n) :
    ‖ckksDecrypt hn (ckksMulRelin evk ct₁ ct₂) s j -
        ckksDecrypt hn ct₁ s j * ckksDecrypt hn ct₂ s j‖ ≤
      (((n : ℝ) / 2) * (1 + negacyclicL1Norm s) +
        ‖intCanonicalEmbed hn (ct₁.c1 * ct₂.c1) j‖ *
          ‖intCanonicalEmbed hn (ckksRelinError evk s) j‖ / (evk.auxMod : ℝ)) /
        (ct₁.scale * ct₂.scale) := by
  have hPpos : (0 : ℝ) < (evk.auxMod : ℝ) := Nat.cast_pos.mpr evk.auxMod_pos
  have hPC : ((evk.auxMod : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hPpos)
  have hSpos : 0 < ct₁.scale * ct₂.scale := mul_pos ct₁.scale_pos ct₂.scale_pos
  have hS1C : (ct₁.scale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ct₁.scale_pos)
  have hS2C : (ct₂.scale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ct₂.scale_pos)
  set d2 : Cslib.Negacyclic ℤ n := ct₁.c1 * ct₂.c1
  set ek : Cslib.Negacyclic ℤ n := ckksRelinError evk s
  have hevk_id : evk.evk0 + evk.evk1 * s = (evk.auxMod : ℤ) • (s * s) + ek := by
    dsimp only [ek]
    rw [ckksRelinError_eq]
    abel
  have hevk_emb : intCanonicalEmbed hn d2 j * intCanonicalEmbed hn evk.evk0 j +
      intCanonicalEmbed hn d2 j * intCanonicalEmbed hn evk.evk1 j * intCanonicalEmbed hn s j =
      ((evk.auxMod : ℝ) : ℂ) * (intCanonicalEmbed hn d2 j * (intCanonicalEmbed hn s j *
        intCanonicalEmbed hn s j)) +
      intCanonicalEmbed hn d2 j * intCanonicalEmbed hn ek j := by
    have hmul_id : d2 * evk.evk0 + d2 * evk.evk1 * s =
        (evk.auxMod : ℤ) • (d2 * (s * s)) + d2 * ek := by
      calc d2 * evk.evk0 + d2 * evk.evk1 * s
          = d2 * (evk.evk0 + evk.evk1 * s) := by ring
        _ = d2 * ((evk.auxMod : ℤ) • (s * s) + ek) := by rw [hevk_id]
        _ = (evk.auxMod : ℤ) • (d2 * (s * s)) + d2 * ek := by
            rw [mul_add, mul_smul_comm]
    have hsmul_emb : ∀ u : Cslib.Negacyclic ℤ n,
        intCanonicalEmbed hn ((evk.auxMod : ℤ) • u) j =
          ((evk.auxMod : ℝ) : ℂ) * intCanonicalEmbed hn u j := by
      intro u
      rw [intCanonicalEmbed_apply, intCanonicalEmbed_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Cslib.Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, Int.cast_mul,
        Int.cast_natCast, Complex.ofReal_natCast]
      ring
    have happ := congrArg (fun x : Cslib.Negacyclic ℤ n ↦ intCanonicalEmbed hn x j) hmul_id
    simp only [map_add, map_mul, Pi.add_apply, Pi.mul_apply, hsmul_emb] at happ
    exact happ
  rw [ckksDecrypt_apply, ckksDecrypt_apply, ckksDecrypt_apply, ckksPhase_eq, ckksPhase_eq,
    ckksPhase_eq, ckksMulRelin_c0, ckksMulRelin_c1, ckksMulRelin_scale]
  have hsub :
      intCanonicalEmbed hn
          (ct₁.c0 * ct₂.c0 + roundDivNegacyclic (d2 * evk.evk0) (evk.auxMod : ℝ) +
            (ct₁.c0 * ct₂.c1 + ct₁.c1 * ct₂.c0 +
              roundDivNegacyclic (d2 * evk.evk1) (evk.auxMod : ℝ)) * s) j /
          ((ct₁.scale * ct₂.scale : ℝ) : ℂ) -
        (intCanonicalEmbed hn (ct₁.c0 + ct₁.c1 * s) j / (ct₁.scale : ℂ)) *
          (intCanonicalEmbed hn (ct₂.c0 + ct₂.c1 * s) j / (ct₂.scale : ℂ)) =
      ((intCanonicalEmbed hn (roundDivNegacyclic (d2 * evk.evk0) (evk.auxMod : ℝ)) j -
          intCanonicalEmbed hn (d2 * evk.evk0) j / ((evk.auxMod : ℝ) : ℂ)) +
        (intCanonicalEmbed hn (roundDivNegacyclic (d2 * evk.evk1) (evk.auxMod : ℝ)) j -
          intCanonicalEmbed hn (d2 * evk.evk1) j / ((evk.auxMod : ℝ) : ℂ)) *
          intCanonicalEmbed hn s j +
        intCanonicalEmbed hn d2 j * intCanonicalEmbed hn ek j / ((evk.auxMod : ℝ) : ℂ)) /
        ((ct₁.scale * ct₂.scale : ℝ) : ℂ) := by
    have hprod_emb :
        intCanonicalEmbed hn (ct₁.c0 + ct₁.c1 * s) j *
          intCanonicalEmbed hn (ct₂.c0 + ct₂.c1 * s) j =
        intCanonicalEmbed hn (ct₁.c0 * ct₂.c0) j +
          intCanonicalEmbed hn (ct₁.c0 * ct₂.c1 + ct₁.c1 * ct₂.c0) j *
            intCanonicalEmbed hn s j +
          intCanonicalEmbed hn d2 j *
            (intCanonicalEmbed hn s j * intCanonicalEmbed hn s j) := by
      simp only [d2, map_add, map_mul, Pi.add_apply, Pi.mul_apply]
      ring
    rw [div_mul_div_comm, ← Complex.ofReal_mul, ← sub_div, hprod_emb]
    congr 1
    simp only [map_add, map_mul, Pi.add_apply, Pi.mul_apply]
    field_simp [hPC]
    linear_combination hevk_emb
  rw [hsub, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hSpos]
  refine div_le_div_of_nonneg_right ?_ (le_of_lt hSpos)
  have h0 := norm_intCanonicalEmbed_roundDiv_sub_le hn (d2 * evk.evk0) (evk.auxMod : ℝ) j
  have h1 := norm_intCanonicalEmbed_roundDiv_sub_le hn (d2 * evk.evk1) (evk.auxMod : ℝ) j
  have hs := norm_intCanonicalEmbed_le_l1 hn s j
  have htri1 := norm_add_le
    ((intCanonicalEmbed hn (roundDivNegacyclic (d2 * evk.evk0) (evk.auxMod : ℝ)) j -
        intCanonicalEmbed hn (d2 * evk.evk0) j / ((evk.auxMod : ℝ) : ℂ)) +
      (intCanonicalEmbed hn (roundDivNegacyclic (d2 * evk.evk1) (evk.auxMod : ℝ)) j -
        intCanonicalEmbed hn (d2 * evk.evk1) j / ((evk.auxMod : ℝ) : ℂ)) *
        intCanonicalEmbed hn s j)
    (intCanonicalEmbed hn d2 j * intCanonicalEmbed hn ek j / ((evk.auxMod : ℝ) : ℂ))
  have htri2 := norm_add_le
    (intCanonicalEmbed hn (roundDivNegacyclic (d2 * evk.evk0) (evk.auxMod : ℝ)) j -
      intCanonicalEmbed hn (d2 * evk.evk0) j / ((evk.auxMod : ℝ) : ℂ))
    ((intCanonicalEmbed hn (roundDivNegacyclic (d2 * evk.evk1) (evk.auxMod : ℝ)) j -
      intCanonicalEmbed hn (d2 * evk.evk1) j / ((evk.auxMod : ℝ) : ℂ)) *
      intCanonicalEmbed hn s j)
  have hterm3 :
      ‖intCanonicalEmbed hn d2 j * intCanonicalEmbed hn ek j / ((evk.auxMod : ℝ) : ℂ)‖ =
        ‖intCanonicalEmbed hn d2 j‖ * ‖intCanonicalEmbed hn ek j‖ / (evk.auxMod : ℝ) := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hPpos]
  have hterm2 :
      ‖(intCanonicalEmbed hn (roundDivNegacyclic (d2 * evk.evk1) (evk.auxMod : ℝ)) j -
          intCanonicalEmbed hn (d2 * evk.evk1) j / ((evk.auxMod : ℝ) : ℂ)) *
        intCanonicalEmbed hn s j‖ ≤ ((n : ℝ) / 2) * negacyclicL1Norm s := by
    rw [norm_mul]
    exact mul_le_mul h1 hs (norm_nonneg _) (by positivity)
  linarith

/-- Closed-form CKKS multiplication overhead (relinearization + rescaling) for
`ckksMul evk ct₁ ct₂` in slot `j`. -/
noncomputable def ckksMulOverhead {n : ℕ} (hn : n ≠ 0) (evk : CkksRelinKey n)
    (ct₁ ct₂ : CkksCiphertext n) (s : Cslib.Negacyclic ℤ n) (j : Fin n) : ℝ :=
  ((n : ℝ) / 2) * (1 + negacyclicL1Norm s) / ct₁.scale +
    (((n : ℝ) / 2) * (1 + negacyclicL1Norm s) +
      ‖intCanonicalEmbed hn (ct₁.c1 * ct₂.c1) j‖ *
        ‖intCanonicalEmbed hn (ckksRelinError evk s) j‖ / (evk.auxMod : ℝ)) /
      (ct₁.scale * ct₂.scale)

theorem ckksMulOverhead_nonneg {n : ℕ} (hn : n ≠ 0) (evk : CkksRelinKey n)
    (ct₁ ct₂ : CkksCiphertext n) (s : Cslib.Negacyclic ℤ n) (j : Fin n) :
    0 ≤ ckksMulOverhead hn evk ct₁ ct₂ s j := by
  rw [ckksMulOverhead]
  have h1 : 0 ≤ negacyclicL1Norm s := negacyclicL1Norm_nonneg s
  have h2 : 0 < ct₁.scale := ct₁.scale_pos
  have h3 : 0 < ct₂.scale := ct₂.scale_pos
  have h4 : (0 : ℝ) < (evk.auxMod : ℝ) := Nat.cast_pos.mpr evk.auxMod_pos
  positivity

/-- Full CKKS ciphertext multiplication error bound: `ckksMul evk ct₁ ct₂` approximates the
exact product of decoded values within `ckksMulOverhead hn evk ct₁ ct₂ s j`. -/
theorem ckksDecrypt_ckksMul_error {n : ℕ} (hn : n ≠ 0) (evk : CkksRelinKey n)
    (ct₁ ct₂ : CkksCiphertext n) (s : Cslib.Negacyclic ℤ n) (j : Fin n) :
    ‖ckksDecrypt hn (ckksMul evk ct₁ ct₂) s j -
        ckksDecrypt hn ct₁ s j * ckksDecrypt hn ct₂ s j‖ ≤
      ckksMulOverhead hn evk ct₁ ct₂ s j := by
  rw [ckksMul_eq, ckksMulOverhead]
  have h1 := ckksDecrypt_ckksRescale_error hn (ckksMulRelin evk ct₁ ct₂) ct₂.scale ct₂.scale_pos
    s j
  rw [ckksMulRelin_scale, mul_div_cancel_right₀ ct₁.scale (ne_of_gt ct₂.scale_pos)] at h1
  have h2 := ckksDecrypt_ckksMulRelin_error hn evk ct₁ ct₂ s j
  have hsplit :
      ckksDecrypt hn (ckksRescale (ckksMulRelin evk ct₁ ct₂) ct₂.scale ct₂.scale_pos) s j -
          ckksDecrypt hn ct₁ s j * ckksDecrypt hn ct₂ s j =
        (ckksDecrypt hn (ckksRescale (ckksMulRelin evk ct₁ ct₂) ct₂.scale ct₂.scale_pos) s j -
          ckksDecrypt hn (ckksMulRelin evk ct₁ ct₂) s j) +
        (ckksDecrypt hn (ckksMulRelin evk ct₁ ct₂) s j -
          ckksDecrypt hn ct₁ s j * ckksDecrypt hn ct₂ s j) := by ring
  rw [hsplit]
  exact le_trans (norm_add_le _ _) (add_le_add h1 h2)

/-- Product error propagation for `ckksMul`: if `dec(ct₁)` approximates `z₁` within `ε₁` and
`dec(ct₂)` approximates `z₂` within `ε₂`, then `dec(ckksMul evk ct₁ ct₂)` approximates `z₁ * z₂`
within `‖z₁‖ * ε₂ + ‖z₂‖ * ε₁ + ε₁ * ε₂ + ckksMulOverhead`. -/
theorem ckksDecrypt_ckksMul_approx {n : ℕ} (hn : n ≠ 0) (evk : CkksRelinKey n)
    (ct₁ ct₂ : CkksCiphertext n) (s : Cslib.Negacyclic ℤ n) (j : Fin n)
    {z₁ z₂ : ℂ} {ε₁ ε₂ : ℝ}
    (h₁ : ‖ckksDecrypt hn ct₁ s j - z₁‖ ≤ ε₁)
    (h₂ : ‖ckksDecrypt hn ct₂ s j - z₂‖ ≤ ε₂) :
    ‖ckksDecrypt hn (ckksMul evk ct₁ ct₂) s j - z₁ * z₂‖ ≤
      ‖z₁‖ * ε₂ + ‖z₂‖ * ε₁ + ε₁ * ε₂ + ckksMulOverhead hn evk ct₁ ct₂ s j := by
  have hmul := ckksDecrypt_ckksMul_error hn evk ct₁ ct₂ s j
  set a := ckksDecrypt hn ct₁ s j
  set b := ckksDecrypt hn ct₂ s j
  have hprod : a * b - z₁ * z₂ =
      z₁ * (b - z₂) + z₂ * (a - z₁) + (a - z₁) * (b - z₂) := by ring
  have hprod_le : ‖a * b - z₁ * z₂‖ ≤ ‖z₁‖ * ε₂ + ‖z₂‖ * ε₁ + ε₁ * ε₂ := by
    rw [hprod]
    have htri1 := norm_add_le (z₁ * (b - z₂) + z₂ * (a - z₁)) ((a - z₁) * (b - z₂))
    have htri2 := norm_add_le (z₁ * (b - z₂)) (z₂ * (a - z₁))
    simp only [norm_mul] at htri1 htri2
    have hm1 : ‖z₁‖ * ‖b - z₂‖ ≤ ‖z₁‖ * ε₂ := mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)
    have hm2 : ‖z₂‖ * ‖a - z₁‖ ≤ ‖z₂‖ * ε₁ := mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)
    have hm3 : ‖a - z₁‖ * ‖b - z₂‖ ≤ ε₁ * ε₂ :=
      mul_le_mul h₁ h₂ (norm_nonneg _) (le_trans (norm_nonneg _) h₁)
    linarith
  have hsplit : ckksDecrypt hn (ckksMul evk ct₁ ct₂) s j - z₁ * z₂ =
      (ckksDecrypt hn (ckksMul evk ct₁ ct₂) s j - a * b) + (a * b - z₁ * z₂) := by ring
  rw [hsplit]
  linarith [norm_add_le (ckksDecrypt hn (ckksMul evk ct₁ ct₂) s j - a * b) (a * b - z₁ * z₂)]

/-- Recursive CKKS error bound for iterative homomorphic exponentiation `ckksPow evk ct deg`
given scale `Δ`, target magnitude `M`, input error `ε`, and per-multiplication overhead `η`. -/
noncomputable def ckksPowErrorBound (scale M ε η : ℝ) : ℕ → ℝ
  | 0 => 1 / (2 * scale)
  | 1 => ε
  | k + 2 => ckksPowErrorBound scale M ε η (k + 1) * (M + ε) + M ^ (k + 1) * ε + η

/-- Iterative homomorphic power error bound (`eq:homomorphic_polynomial_svm`): if `dec(ct)`
approximates `z` within `ε` and each step's `ckksMulOverhead` is bounded by `η`, then
`dec(ckksPow evk ct deg)` approximates `z ^ deg` within
`ckksPowErrorBound ct.scale ‖z‖ ε η deg`. -/
theorem ckksDecrypt_ckksPow_error {n : ℕ} (hn : n ≠ 0) (evk : CkksRelinKey n)
    (ct : CkksCiphertext n) (s : Cslib.Negacyclic ℤ n) (j : Fin n)
    {z : ℂ} {ε η : ℝ}
    (hct : ‖ckksDecrypt hn ct s j - z‖ ≤ ε)
    (deg : ℕ)
    (hstep : ∀ k : ℕ, k + 2 ≤ deg →
      ckksMulOverhead hn evk (ckksPow evk ct (k + 1)) ct s j ≤ η) :
    ‖ckksDecrypt hn (ckksPow evk ct deg) s j - z ^ deg‖ ≤
      ckksPowErrorBound ct.scale ‖z‖ ε η deg := by
  induction deg with
  | zero =>
    rw [ckksPow_zero, pow_zero, ckksPowErrorBound]
    exact ckksDecrypt_ckksOne_error hn ct.scale ct.scale_pos s j
  | succ m ih =>
    cases m with
    | zero =>
      rw [ckksPow_one, pow_one, ckksPowErrorBound]
      exact hct
    | succ k =>
      rw [ckksPow_succ_succ, ckksPowErrorBound]
      have hih := ih fun r hr ↦ hstep r (by omega)
      have hov := hstep k (le_refl _)
      have hmul := ckksDecrypt_ckksMul_error hn evk (ckksPow evk ct (k + 1)) ct s j
      set a := ckksDecrypt hn (ckksPow evk ct (k + 1)) s j
      set b := ckksDecrypt hn ct s j
      have hb_le : ‖b‖ ≤ ‖z‖ + ε := by
        have htri : ‖b‖ = ‖(b - z) + z‖ := by ring_nf
        rw [htri]
        linarith [norm_add_le (b - z) z]
      have hprod : a * b - z ^ (k + 2) = (a - z ^ (k + 1)) * b + z ^ (k + 1) * (b - z) := by
        ring
      have hprod_le :
          ‖a * b - z ^ (k + 2)‖ ≤
            ckksPowErrorBound ct.scale ‖z‖ ε η (k + 1) * (‖z‖ + ε) + ‖z‖ ^ (k + 1) * ε := by
        rw [hprod]
        have htri := norm_add_le ((a - z ^ (k + 1)) * b) (z ^ (k + 1) * (b - z))
        rw [norm_mul, norm_mul, norm_pow] at htri
        have h1 : ‖a - z ^ (k + 1)‖ * ‖b‖ ≤
            ckksPowErrorBound ct.scale ‖z‖ ε η (k + 1) * (‖z‖ + ε) :=
          mul_le_mul hih hb_le (norm_nonneg _) (le_trans (norm_nonneg _) hih)
        have h2 : ‖z‖ ^ (k + 1) * ‖b - z‖ ≤ ‖z‖ ^ (k + 1) * ε :=
          mul_le_mul_of_nonneg_left hct (by positivity)
        linarith
      have hsplit : ckksDecrypt hn (ckksMul evk (ckksPow evk ct (k + 1)) ct) s j - z ^ (k + 2) =
          (ckksDecrypt hn (ckksMul evk (ckksPow evk ct (k + 1)) ct) s j - a * b) +
            (a * b - z ^ (k + 2)) := by ring
      rw [hsplit]
      linarith [norm_add_le
        (ckksDecrypt hn (ckksMul evk (ckksPow evk ct (k + 1)) ct) s j - a * b)
        (a * b - z ^ (k + 2))]

/-! ### SVM Classification Fidelity and Algorithm 1 (`alg:homomorphic_svm`, §3.4.1 & §5.2) -/

/-- Sign-preservation criterion for `svmClassify`: if an approximate real score differs from the
exact score by strictly less than `|exact|`, both produce the exact same class label `±1`. -/
theorem svmClassify_eq_of_abs_sub_lt {approx exact : ℝ} (h : |approx - exact| < |exact|) :
    svmClassify approx = svmClassify exact := by
  by_cases hge : 0 ≤ exact
  · rw [abs_of_nonneg hge, abs_lt] at h
    have hap : 0 ≤ approx := by linarith
    rw [svmClassify_of_nonneg hap, svmClassify_of_nonneg hge]
  · have hlt : exact < 0 := lt_of_not_ge hge
    rw [abs_of_neg hlt, abs_lt] at h
    have hap : approx < 0 := by linarith
    rw [svmClassify_of_neg hap, svmClassify_of_neg hlt]

private theorem abs_re_sub_le_norm (z : ℂ) (r : ℝ) : |z.re - r| ≤ ‖z - (r : ℂ)‖ := by
  have hre : (z - (r : ℂ)).re = z.re - r := by simp
  rw [← hre]
  exact Complex.abs_re_le_norm (z - (r : ℂ))

/-- Quantitative real-part error bound for the encrypted linear SVM decision score
`encryptedLinearSvmCt` (§3.4.1 `eq:homomorphic_linear_svm`, Algorithm 1 line 676). -/
theorem encryptedLinearSvmCt_error {n d : ℕ} (hn : n ≠ 0) (evk : CkksRelinKey n)
    (w x : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (ctW ctX : Fin d → CkksCiphertext n) (ctB : CkksCiphertext n)
    (s : Cslib.Negacyclic ℤ n) (j₀ : Fin n)
    (hscaleW : ∀ i : Fin d, (ctW i).scale = ctB.scale)
    {εW εX : Fin d → ℝ} {εB : ℝ}
    (hW : ∀ i : Fin d, ‖ckksDecrypt hn (ctW i) s j₀ - (w i : ℂ)‖ ≤ εW i)
    (hX : ∀ i : Fin d, ‖ckksDecrypt hn (ctX i) s j₀ - (x i : ℂ)‖ ≤ εX i)
    (hB : ‖ckksDecrypt hn ctB s j₀ - (b : ℂ)‖ ≤ εB) :
    ‖ckksDecrypt hn (encryptedLinearSvmCt evk ctW ctX ctB) s j₀ -
        (linearSvmScore w x b : ℂ)‖ ≤
      (∑ i : Fin d, (|w i| * εX i + |x i| * εW i + εW i * εX i +
        ckksMulOverhead hn evk (ctW i) (ctX i) s j₀)) + εB := by
  have hsum_scale : ∀ i : Fin d, (ckksMul evk (ctW i) (ctX i)).scale = ctB.scale := by
    intro i
    rw [ckksMul_scale, hscaleW i]
  have hdec :
      ckksDecrypt hn (encryptedLinearSvmCt evk ctW ctX ctB) s j₀ =
        (∑ i : Fin d, ckksDecrypt hn (ckksMul evk (ctW i) (ctX i)) s j₀) +
          ckksDecrypt hn ctB s j₀ := by
    rw [encryptedLinearSvmCt_eq, ckksDecrypt_ckksAdd hn _ _ (ckksSum_scale _ _ _),
      ckksDecrypt_ckksSum hn ctB.scale ctB.scale_pos _ hsum_scale]
  have hlin_C : (linearSvmScore w x b : ℂ) =
      (∑ i : Fin d, (w i : ℂ) * (x i : ℂ)) + (b : ℂ) := by
    rw [linearSvmScore_eq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, Complex.ofReal_add, Complex.ofReal_sum,
      Complex.ofReal_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hdec, hlin_C]
  have hsplit :
      (∑ i : Fin d, ckksDecrypt hn (ckksMul evk (ctW i) (ctX i)) s j₀) +
          ckksDecrypt hn ctB s j₀ -
        ((∑ i : Fin d, (w i : ℂ) * (x i : ℂ)) + (b : ℂ)) =
      (∑ i : Fin d, (ckksDecrypt hn (ckksMul evk (ctW i) (ctX i)) s j₀ -
          (w i : ℂ) * (x i : ℂ))) +
        (ckksDecrypt hn ctB s j₀ - (b : ℂ)) := by
    rw [Finset.sum_sub_distrib]
    ring
  rw [hsplit]
  refine le_trans (norm_add_le _ _) (add_le_add ?_ hB)
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i _ ↦ ?_)
  have hmi := ckksDecrypt_ckksMul_approx hn evk (ctW i) (ctX i) s j₀ (hW i) (hX i)
  simpa only [Complex.norm_real, Real.norm_eq_abs] using hmi

/-- **Headline Theorem 1 (Algorithm 1 — Linear SVM Classification Fidelity)**:
Under Algorithm 1 (`alg:homomorphic_svm`, `main.tex:663-692`, Linear SVM branch), if the plaintext
linear SVM margin `|w^T x + b|` strictly exceeds the closed-form CKKS multiplication, addition,
and encryption error bound, then encrypted classification agrees identically with plaintext
classification `svmClassify (linearSvmScore w x b)`. -/
theorem homomorphicLinearSvm_correct {n d : ℕ} (hn : n ≠ 0) (evk : CkksRelinKey n)
    (w x : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (ctW ctX : Fin d → CkksCiphertext n) (ctB : CkksCiphertext n)
    (s : Cslib.Negacyclic ℤ n) (j₀ : Fin n)
    (hscaleW : ∀ i : Fin d, (ctW i).scale = ctB.scale)
    {εW εX : Fin d → ℝ} {εB : ℝ}
    (hW : ∀ i : Fin d, ‖ckksDecrypt hn (ctW i) s j₀ - (w i : ℂ)‖ ≤ εW i)
    (hX : ∀ i : Fin d, ‖ckksDecrypt hn (ctX i) s j₀ - (x i : ℂ)‖ ≤ εX i)
    (hB : ‖ckksDecrypt hn ctB s j₀ - (b : ℂ)‖ ≤ εB)
    (hmargin :
      (∑ i : Fin d, (|w i| * εX i + |x i| * εW i + εW i * εX i +
        ckksMulOverhead hn evk (ctW i) (ctX i) s j₀)) + εB < |linearSvmScore w x b|) :
    homomorphicSvmAlgorithm hn evk ctW ctX ctB s j₀ .linear =
      svmClassify (linearSvmScore w x b) := by
  rw [homomorphicSvmAlgorithm_eq, encryptedSvmDecisionCt_linear, ckksDecryptReal_apply]
  apply svmClassify_eq_of_abs_sub_lt
  have herr := encryptedLinearSvmCt_error hn evk w x b ctW ctX ctB s j₀ hscaleW hW hX hB
  exact lt_of_le_of_lt (le_trans (abs_re_sub_le_norm _ _) herr) hmargin

/-- **Headline Theorem 2 (Algorithm 1 — Polynomial SVM Classification Fidelity)**:
Under Algorithm 1 (`alg:homomorphic_svm`, `main.tex:663-692`, Polynomial SVM branch of degree
`deg`), if the plaintext polynomial SVM margin `|(w^T x + b)^deg|` strictly exceeds the recursive
CKKS error bound `ckksPowErrorBound ctB.scale |w^T x + b| ε_lin η deg`, then encrypted
classification agrees identically with plaintext classification
`svmClassify (polySvmScore w x b deg)`. -/
theorem homomorphicPolySvm_correct {n d : ℕ} (hn : n ≠ 0) (evk : CkksRelinKey n)
    (w x : EuclideanSpace ℝ (Fin d)) (b : ℝ) (deg : ℕ)
    (ctW ctX : Fin d → CkksCiphertext n) (ctB : CkksCiphertext n)
    (s : Cslib.Negacyclic ℤ n) (j₀ : Fin n)
    (hscaleW : ∀ i : Fin d, (ctW i).scale = ctB.scale)
    {εW εX : Fin d → ℝ} {εB η : ℝ}
    (hW : ∀ i : Fin d, ‖ckksDecrypt hn (ctW i) s j₀ - (w i : ℂ)‖ ≤ εW i)
    (hX : ∀ i : Fin d, ‖ckksDecrypt hn (ctX i) s j₀ - (x i : ℂ)‖ ≤ εX i)
    (hB : ‖ckksDecrypt hn ctB s j₀ - (b : ℂ)‖ ≤ εB)
    (hstep : ∀ k : ℕ, k + 2 ≤ deg →
      ckksMulOverhead hn evk
        (ckksPow evk (encryptedLinearSvmCt evk ctW ctX ctB) (k + 1))
        (encryptedLinearSvmCt evk ctW ctX ctB) s j₀ ≤ η)
    (hmargin :
      let εLin :=
        (∑ i : Fin d, (|w i| * εX i + |x i| * εW i + εW i * εX i +
          ckksMulOverhead hn evk (ctW i) (ctX i) s j₀)) + εB
      ckksPowErrorBound ctB.scale |linearSvmScore w x b| εLin η deg <
        |polySvmScore w x b deg|) :
    homomorphicSvmAlgorithm hn evk ctW ctX ctB s j₀ (.poly deg) =
      svmClassify (polySvmScore w x b deg) := by
  rw [homomorphicSvmAlgorithm_eq, encryptedSvmDecisionCt_poly, ckksDecryptReal_apply]
  apply svmClassify_eq_of_abs_sub_lt
  have hlin := encryptedLinearSvmCt_error hn evk w x b ctW ctX ctB s j₀ hscaleW hW hX hB
  have hpow := ckksDecrypt_ckksPow_error hn evk (encryptedLinearSvmCt evk ctW ctX ctB) s j₀
    hlin deg hstep
  rw [encryptedLinearSvmCt_scale, Complex.norm_real, Real.norm_eq_abs] at hpow
  have hpolyC : ((linearSvmScore w x b : ℂ) ^ deg) = (polySvmScore w x b deg : ℂ) := by
    rw [linearSvmScore_eq, polySvmScore_eq, Complex.ofReal_pow]
  rw [hpolyC] at hpow
  exact lt_of_le_of_lt (le_trans (abs_re_sub_le_norm _ _) hpow) hmargin

/-- Bridge to Appendix A's `sklearn.svm.SVC(kernel='poly')`: the paper's polynomial decision
function `polySvmScore w x b deg = (⟨w, x⟩ + b)^deg` (§3.4.1 `eq:svm_polynomial_decision`) is the
single-support-vector (`m = 1`, `α₁ = 1`, `γ = 1`, `c₀ = b`, `b₀ = 0`) special case of the general
dual polynomial-kernel SVM `dualPolySvmScore`. -/
theorem dualPolySvmScore_rankOne_eq_polySvmScore {d : ℕ}
    (w x : EuclideanSpace ℝ (Fin d)) (b : ℝ) (deg : ℕ) :
    dualPolySvmScore (fun _ : Fin 1 ↦ w) (fun _ : Fin 1 ↦ 1) 1 b 0 deg x =
      polySvmScore w x b deg := by
  rw [dualPolySvmScore_eq, polySvmScore_eq, Fin.sum_univ_one]
  simp

/-- Bridge to `CslibFrontier.MachineLearning.LossMinimization.Hinge`: if a labeled point `(x, y)`
with `y ∈ {-1, 1}` achieves zero SVM hinge loss `Cslib.MachineLearning.hingeLoss w x y = 0`, then
the homogeneous linear SVM margin satisfies `1 ≤ |linearSvmScore w x 0|`, so any CKKS decryption
error strictly less than `1` guarantees exact classification agreement. -/
theorem homomorphicLinearSvm_correct_of_hingeLoss_zero {n d : ℕ} (hn : n ≠ 0)
    (evk : CkksRelinKey n) (w x : EuclideanSpace ℝ (Fin d)) {y : ℝ}
    (hy : y = 1 ∨ y = -1)
    (hhinge : Cslib.MachineLearning.hingeLoss w x y = 0)
    (ctW ctX : Fin d → CkksCiphertext n) (ctB : CkksCiphertext n)
    (s : Cslib.Negacyclic ℤ n) (j₀ : Fin n)
    (hscaleW : ∀ i : Fin d, (ctW i).scale = ctB.scale)
    {εW εX : Fin d → ℝ} {εB : ℝ}
    (hW : ∀ i : Fin d, ‖ckksDecrypt hn (ctW i) s j₀ - (w i : ℂ)‖ ≤ εW i)
    (hX : ∀ i : Fin d, ‖ckksDecrypt hn (ctX i) s j₀ - (x i : ℂ)‖ ≤ εX i)
    (hB : ‖ckksDecrypt hn ctB s j₀ - (0 : ℂ)‖ ≤ εB)
    (herr :
      (∑ i : Fin d, (|w i| * εX i + |x i| * εW i + εW i * εX i +
        ckksMulOverhead hn evk (ctW i) (ctX i) s j₀)) + εB < 1) :
    homomorphicSvmAlgorithm hn evk ctW ctX ctB s j₀ .linear =
      svmClassify (linearSvmScore w x 0) := by
  have h1 : 1 ≤ y * inner ℝ w x := by
    rw [Cslib.MachineLearning.hingeLoss_def] at hhinge
    have hle : 1 - y * inner ℝ w x ≤ 0 := by
      have := le_max_right (0 : ℝ) (1 - y * inner ℝ w x)
      linarith
    linarith
  have hmargin1 : 1 ≤ |linearSvmScore w x 0| := by
    rw [linearSvmScore_eq, add_zero]
    rcases hy with rfl | rfl
    · rw [one_mul] at h1
      rw [abs_of_nonneg (by linarith)]
      exact h1
    · rw [neg_one_mul] at h1
      rw [abs_of_neg (by linarith)]
      linarith
  exact homomorphicLinearSvm_correct hn evk w x 0 ctW ctX ctB s j₀ hscaleW hW hX hB
    (lt_of_lt_of_le herr hmargin1)

/-! ### Appendix A Packed-Slot OpenFHE Linear SVM Pipeline (Galois Rotation + Mask + Bias) -/

/-- Closed-form rotation key-switching error bound for `ckksRotate` in slot `j`. -/
noncomputable def ckksRotOverhead {n g : ℕ} (hn : n ≠ 0) (hg : Odd g) (rtk : CkksRotKey n g)
    (ct : CkksCiphertext n) (s : Cslib.Negacyclic ℤ n) (j : Fin n) : ℝ :=
  (((n : ℝ) / 2) * (1 + negacyclicL1Norm s) +
    ‖intCanonicalEmbed hn (galoisMap hn hg ct.c1) j‖ *
      ‖intCanonicalEmbed hn (ckksRotError hn hg rtk s) j‖ / (rtk.auxMod : ℝ)) / ct.scale

/-- Quantitative soundness of `ckksRotate`: decrypting `ckksRotate hn hg rtk ct` under the
original secret key `s` recovers slot `galoisSlotPerm hn g j` of `ct` within `ckksRotOverhead`.
-/
theorem ckksDecrypt_ckksRotate_error {n g : ℕ} (hn : n ≠ 0) (hg : Odd g)
    (rtk : CkksRotKey n g) (ct : CkksCiphertext n) (s : Cslib.Negacyclic ℤ n) (j : Fin n) :
    ‖ckksDecrypt hn (ckksRotate hn hg rtk ct) s j -
        ckksDecrypt hn ct s (galoisSlotPerm hn g j)‖ ≤
      ckksRotOverhead hn hg rtk ct s j := by
  have hPpos : (0 : ℝ) < (rtk.auxMod : ℝ) := Nat.cast_pos.mpr rtk.auxMod_pos
  have hPC : ((rtk.auxMod : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hPpos)
  set gc1 := galoisMap hn hg ct.c1
  set er := ckksRotError hn hg rtk s
  have hrtk_id : rtk.rtk0 + rtk.rtk1 * s = (rtk.auxMod : ℤ) • galoisMap hn hg s + er := by
    dsimp only [er]
    rw [ckksRotError_eq]
    abel
  have hrtk_emb :
      intCanonicalEmbed hn gc1 j * intCanonicalEmbed hn rtk.rtk0 j +
          intCanonicalEmbed hn gc1 j * intCanonicalEmbed hn rtk.rtk1 j *
            intCanonicalEmbed hn s j =
        ((rtk.auxMod : ℝ) : ℂ) *
          (intCanonicalEmbed hn gc1 j * intCanonicalEmbed hn (galoisMap hn hg s) j) +
        intCanonicalEmbed hn gc1 j * intCanonicalEmbed hn er j := by
    have hmul_id : gc1 * rtk.rtk0 + gc1 * rtk.rtk1 * s =
        (rtk.auxMod : ℤ) • (gc1 * galoisMap hn hg s) + gc1 * er := by
      calc gc1 * rtk.rtk0 + gc1 * rtk.rtk1 * s
          = gc1 * (rtk.rtk0 + rtk.rtk1 * s) := by ring
        _ = gc1 * ((rtk.auxMod : ℤ) • galoisMap hn hg s + er) := by rw [hrtk_id]
        _ = (rtk.auxMod : ℤ) • (gc1 * galoisMap hn hg s) + gc1 * er := by
            rw [mul_add, mul_smul_comm]
    have hsmul_emb : ∀ u : Cslib.Negacyclic ℤ n,
        intCanonicalEmbed hn ((rtk.auxMod : ℤ) • u) j =
          ((rtk.auxMod : ℝ) : ℂ) * intCanonicalEmbed hn u j := by
      intro u
      rw [intCanonicalEmbed_apply, intCanonicalEmbed_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Cslib.Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, Int.cast_mul,
        Int.cast_natCast, Complex.ofReal_natCast]
      ring
    have happ := congrArg (fun x : Cslib.Negacyclic ℤ n ↦ intCanonicalEmbed hn x j) hmul_id
    simp only [map_add, map_mul, Pi.add_apply, Pi.mul_apply, hsmul_emb] at happ
    exact happ
  rw [← ckksDecrypt_galoisApply hn hg ct s j, ckksDecrypt_apply, ckksDecrypt_apply, ckksPhase_eq,
    ckksPhase_eq, ckksRotate_c0, ckksRotate_c1, ckksRotate_scale, ckksGaloisApply_c0,
    ckksGaloisApply_c1, ckksGaloisApply_scale]
  have hsub :
      intCanonicalEmbed hn
          (galoisMap hn hg ct.c0 + roundDivNegacyclic (gc1 * rtk.rtk0) (rtk.auxMod : ℝ) +
            roundDivNegacyclic (gc1 * rtk.rtk1) (rtk.auxMod : ℝ) * s) j / (ct.scale : ℂ) -
        intCanonicalEmbed hn (galoisMap hn hg ct.c0 + gc1 * galoisMap hn hg s) j / (ct.scale : ℂ) =
      ((intCanonicalEmbed hn (roundDivNegacyclic (gc1 * rtk.rtk0) (rtk.auxMod : ℝ)) j -
          intCanonicalEmbed hn (gc1 * rtk.rtk0) j / ((rtk.auxMod : ℝ) : ℂ)) +
        (intCanonicalEmbed hn (roundDivNegacyclic (gc1 * rtk.rtk1) (rtk.auxMod : ℝ)) j -
          intCanonicalEmbed hn (gc1 * rtk.rtk1) j / ((rtk.auxMod : ℝ) : ℂ)) *
          intCanonicalEmbed hn s j +
        intCanonicalEmbed hn gc1 j * intCanonicalEmbed hn er j / ((rtk.auxMod : ℝ) : ℂ)) /
        (ct.scale : ℂ) := by
    rw [← sub_div]
    congr 1
    simp only [map_add, map_mul, Pi.add_apply, Pi.mul_apply]
    field_simp [hPC]
    linear_combination hrtk_emb
  rw [hsub, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ct.scale_pos, ckksRotOverhead]
  refine div_le_div_of_nonneg_right ?_ (le_of_lt ct.scale_pos)
  have h0 := norm_intCanonicalEmbed_roundDiv_sub_le hn (gc1 * rtk.rtk0) (rtk.auxMod : ℝ) j
  have h1 := norm_intCanonicalEmbed_roundDiv_sub_le hn (gc1 * rtk.rtk1) (rtk.auxMod : ℝ) j
  have hs := norm_intCanonicalEmbed_le_l1 hn s j
  have htri1 := norm_add_le
    ((intCanonicalEmbed hn (roundDivNegacyclic (gc1 * rtk.rtk0) (rtk.auxMod : ℝ)) j -
        intCanonicalEmbed hn (gc1 * rtk.rtk0) j / ((rtk.auxMod : ℝ) : ℂ)) +
      (intCanonicalEmbed hn (roundDivNegacyclic (gc1 * rtk.rtk1) (rtk.auxMod : ℝ)) j -
        intCanonicalEmbed hn (gc1 * rtk.rtk1) j / ((rtk.auxMod : ℝ) : ℂ)) *
        intCanonicalEmbed hn s j)
    (intCanonicalEmbed hn gc1 j * intCanonicalEmbed hn er j / ((rtk.auxMod : ℝ) : ℂ))
  have htri2 := norm_add_le
    (intCanonicalEmbed hn (roundDivNegacyclic (gc1 * rtk.rtk0) (rtk.auxMod : ℝ)) j -
      intCanonicalEmbed hn (gc1 * rtk.rtk0) j / ((rtk.auxMod : ℝ) : ℂ))
    ((intCanonicalEmbed hn (roundDivNegacyclic (gc1 * rtk.rtk1) (rtk.auxMod : ℝ)) j -
      intCanonicalEmbed hn (gc1 * rtk.rtk1) j / ((rtk.auxMod : ℝ) : ℂ)) *
      intCanonicalEmbed hn s j)
  have hterm3 :
      ‖intCanonicalEmbed hn gc1 j * intCanonicalEmbed hn er j / ((rtk.auxMod : ℝ) : ℂ)‖ =
        ‖intCanonicalEmbed hn gc1 j‖ * ‖intCanonicalEmbed hn er j‖ / (rtk.auxMod : ℝ) := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hPpos]
  have hterm2 :
      ‖(intCanonicalEmbed hn (roundDivNegacyclic (gc1 * rtk.rtk1) (rtk.auxMod : ℝ)) j -
          intCanonicalEmbed hn (gc1 * rtk.rtk1) j / ((rtk.auxMod : ℝ) : ℂ)) *
        intCanonicalEmbed hn s j‖ ≤ ((n : ℝ) / 2) * negacyclicL1Norm s := by
    rw [norm_mul]
    exact mul_le_mul h1 hs (norm_nonneg _) (by positivity)
  linarith

/-- The 4-element Galois orbit `{0, 2, 4, 6}` of `g = 5` on `Cslib.Negacyclic ℤ 8` corresponding
to the 4 Iris features packed into complex-conjugate CKKS slots (Appendix A, `main.tex:1048-1083`).
-/
def irisSlotIndex (k : Fin 4) : Fin 8 :=
  ⟨2 * (k : ℕ), by omega⟩

/-- The powers `5^0 = 1, 5^1 = 5, 5^2 = 25, 5^3 = 125` permute slot `0` onto the 4 Iris feature
slots `0, 2, 4, 6` in `Cslib.Negacyclic ℤ 8`. -/
theorem galoisSlotPerm_five_pow_iris (k : Fin 4) :
    galoisSlotPerm (n := 8) (by decide) (5 ^ (k : ℕ)) 0 = irisSlotIndex k := by
  fin_cases k <;> apply Fin.ext <;> rw [galoisSlotPerm_val] <;> decide

/-- Appendix A OpenFHE packed-slot linear SVM pipeline on `Cslib.Negacyclic ℤ 8`
(`main.tex:1048-1083`): componentwise `EvalMult(ct_x, pt_weights)`, Galois rotation sum
(`EvalInnerProduct`), slot-0 masking (`[1, 0, ..., 0]`), and bias addition (`EvalAdd`). -/
noncomputable def openFhePackedLinearSvmCt (ctX : CkksCiphertext 8)
    (ptWeights ptMask : Cslib.Negacyclic ℤ 8) (ptScale : ℝ) (hptScale : 0 < ptScale)
    (rtks : ∀ k : Fin 4, CkksRotKey 8 (5 ^ (k : ℕ)))
    (ctBias : CkksCiphertext 8) : CkksCiphertext 8 :=
  let ctProd := ckksMulPlain ctX ptWeights ptScale hptScale
  let ctInner := ckksSum ctProd.scale ctProd.scale_pos
    (fun k : Fin 4 ↦ ckksRotate (by decide) (Odd.pow (by decide : Odd 5)) (rtks k) ctProd)
  let ctMasked := ckksMulPlain ctInner ptMask ptScale hptScale
  ckksAdd ctMasked ctBias

/-- **Headline Theorem 3 (Appendix A Packed-Slot OpenFHE Linear SVM Correctness)**:
For a 4-feature Iris vector `x` and weights `w` packed into the Galois orbit `{0, 2, 4, 6}` of
`Cslib.Negacyclic ℤ 8`, running `openFhePackedLinearSvmCt` (`EvalInnerProduct` + `[1, 0, ...]`
mask + `EvalAdd(bias)`) yields slot `0` approximating `linearSvmScore w x b` within the explicit
sum of slot-product, rotation key-switching, masking, and bias errors. -/
theorem openFhePackedLinearSvm_slot0_error
    (w x : EuclideanSpace ℝ (Fin 4)) (b : ℝ)
    (ctX : CkksCiphertext 8) (ptWeights ptMask : Cslib.Negacyclic ℤ 8)
    (ptScale : ℝ) (hptScale : 0 < ptScale)
    (rtks : ∀ k : Fin 4, CkksRotKey 8 (5 ^ (k : ℕ)))
    (ctBias : CkksCiphertext 8) (s : Cslib.Negacyclic ℤ 8)
    (hbiasScale : ctX.scale * ptScale * ptScale = ctBias.scale)
    {εProd εMask εBias : ℝ}
    (hProd : ∀ k : Fin 4,
      ‖ckksDecrypt (by decide) (ckksMulPlain ctX ptWeights ptScale hptScale) s (irisSlotIndex k) -
        ((w k : ℂ) * (x k : ℂ))‖ ≤ εProd)
    (hMask0 : ‖intCanonicalEmbed (by decide) ptMask 0 / (ptScale : ℂ) - 1‖ ≤ εMask)
    (hBias0 : ‖ckksDecrypt (by decide) ctBias s 0 - (b : ℂ)‖ ≤ εBias) :
    let ctProd := ckksMulPlain ctX ptWeights ptScale hptScale
    let rotErr := ∑ k : Fin 4,
      ckksRotOverhead (by decide) (Odd.pow (by decide : Odd 5)) (rtks k) ctProd s 0
    ‖ckksDecrypt (by decide)
        (openFhePackedLinearSvmCt ctX ptWeights ptMask ptScale hptScale rtks ctBias) s 0 -
        (linearSvmScore w x b : ℂ)‖ ≤
      (4 * εProd + rotErr) * (1 + εMask) + |inner ℝ w x| * εMask + εBias := by
  intro ctProd rotErr
  set ctInner := ckksSum ctProd.scale ctProd.scale_pos
    (fun k : Fin 4 ↦ ckksRotate (by decide) (Odd.pow (by decide : Odd 5)) (rtks k) ctProd)
  set ctMasked := ckksMulPlain ctInner ptMask ptScale hptScale
  have hmaskScale : ctMasked.scale = ctBias.scale := by
    simp only [ctMasked, ctInner, ctProd, ckksMulPlain_scale, ckksSum_scale]
    exact hbiasScale
  have hrotScale : ∀ k : Fin 4,
      (ckksRotate (by decide) (Odd.pow (by decide : Odd 5)) (rtks k) ctProd).scale =
        ctProd.scale := fun k ↦ ckksRotate_scale _ _ (rtks k) ctProd
  have hinner_dec :
      ckksDecrypt (by decide) ctInner s 0 =
        ∑ k : Fin 4,
          ckksDecrypt (by decide)
            (ckksRotate (by decide) (Odd.pow (by decide : Odd 5)) (rtks k) ctProd) s 0 :=
    ckksDecrypt_ckksSum (by decide) ctProd.scale ctProd.scale_pos _ hrotScale s 0
  have hdot_C : (inner ℝ w x : ℂ) = ∑ k : Fin 4, (w k : ℂ) * (x k : ℂ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, Complex.ofReal_sum, Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hinner_err :
      ‖ckksDecrypt (by decide) ctInner s 0 - (inner ℝ w x : ℂ)‖ ≤ 4 * εProd + rotErr := by
    rw [hinner_dec, hdot_C, ← Finset.sum_sub_distrib]
    calc ‖∑ k : Fin 4,
            (ckksDecrypt (by decide)
              (ckksRotate (by decide) (Odd.pow (by decide : Odd 5)) (rtks k) ctProd) s 0 -
              (w k : ℂ) * (x k : ℂ))‖
        ≤ ∑ k : Fin 4,
            ‖ckksDecrypt (by decide)
              (ckksRotate (by decide) (Odd.pow (by decide : Odd 5)) (rtks k) ctProd) s 0 -
              (w k : ℂ) * (x k : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ k : Fin 4,
            (εProd +
              ckksRotOverhead (by decide) (Odd.pow (by decide : Odd 5)) (rtks k) ctProd s 0) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hr := ckksDecrypt_ckksRotate_error (by decide) (Odd.pow (by decide : Odd 5))
            (rtks k) ctProd s 0
          rw [galoisSlotPerm_five_pow_iris k] at hr
          have hp := hProd k
          have hsp :
              ckksDecrypt (by decide)
                  (ckksRotate (by decide) (Odd.pow (by decide : Odd 5)) (rtks k) ctProd) s 0 -
                (w k : ℂ) * (x k : ℂ) =
              (ckksDecrypt (by decide)
                  (ckksRotate (by decide) (Odd.pow (by decide : Odd 5)) (rtks k) ctProd) s 0 -
                ckksDecrypt (by decide) ctProd s (irisSlotIndex k)) +
              (ckksDecrypt (by decide) ctProd s (irisSlotIndex k) -
                (w k : ℂ) * (x k : ℂ)) := by ring
          rw [hsp]
          linarith [norm_add_le
            (ckksDecrypt (by decide)
              (ckksRotate (by decide) (Odd.pow (by decide : Odd 5)) (rtks k) ctProd) s 0 -
              ckksDecrypt (by decide) ctProd s (irisSlotIndex k))
            (ckksDecrypt (by decide) ctProd s (irisSlotIndex k) - (w k : ℂ) * (x k : ℂ))]
      _ = 4 * εProd + rotErr := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          simp [rotErr]
  have hmask_err :
      ‖ckksDecrypt (by decide) ctMasked s 0 - (inner ℝ w x : ℂ)‖ ≤
        (4 * εProd + rotErr) * (1 + εMask) + |inner ℝ w x| * εMask := by
    rw [show ctMasked = ckksMulPlain ctInner ptMask ptScale hptScale from rfl,
      ckksDecrypt_ckksMulPlain]
    set a := ckksDecrypt (by decide) ctInner s 0
    set m0 := intCanonicalEmbed (by decide) ptMask 0 / (ptScale : ℂ)
    set d0 : ℂ := (inner ℝ w x : ℂ)
    have hm0_le : ‖m0‖ ≤ 1 + εMask := by
      have h1 : ‖m0‖ = ‖(m0 - 1) + 1‖ := by ring_nf
      rw [h1]
      have := norm_add_le (m0 - 1) 1
      rw [norm_one] at this
      linarith
    have hsp : a * m0 - d0 = (a - d0) * m0 + d0 * (m0 - 1) := by ring
    rw [hsp]
    have htri := norm_add_le ((a - d0) * m0) (d0 * (m0 - 1))
    rw [norm_mul, norm_mul] at htri
    have h1 : ‖a - d0‖ * ‖m0‖ ≤ (4 * εProd + rotErr) * (1 + εMask) :=
      mul_le_mul hinner_err hm0_le (norm_nonneg _) (le_trans (norm_nonneg _) hinner_err)
    have h2 : ‖d0‖ * ‖m0 - 1‖ ≤ |inner ℝ w x| * εMask := by
      rw [show ‖d0‖ = |inner ℝ w x| by simp [d0]]
      exact mul_le_mul_of_nonneg_left hMask0 (abs_nonneg _)
    linarith
  have hadd := ckksDecrypt_ckksAdd_error (by decide) ctMasked ctBias hmaskScale s 0
    hmask_err hBias0
  rw [show openFhePackedLinearSvmCt ctX ptWeights ptMask ptScale hptScale rtks ctBias =
      ckksAdd ctMasked ctBias from rfl]
  simpa only [linearSvmScore_eq, Complex.ofReal_add] using hadd

/-! ### Unconditional Non-Degenerate Joint Witnesses and Sharpness Counterexample -/

/-- Unconditional non-degenerate joint-hypothesis witness for `homomorphicLinearSvm_correct` and
`homomorphicPolySvm_correct` (degree 3, matching Appendix A `degree=3`) on `n = 4, d = 2`, with
nonzero feature vector, nonzero weights, nonzero bias, nonzero secret key, nonzero encryption
masks, nonzero RLWE noise, and concrete key-switching key. -/
theorem homomorphicSvm_joint_witness :
    ∃ (evk : CkksRelinKey 4) (w x : EuclideanSpace ℝ (Fin 2)) (b : ℝ)
      (ctW ctX : Fin 2 → CkksCiphertext 4) (ctB : CkksCiphertext 4)
      (s : Cslib.Negacyclic ℤ 4),
      w ≠ 0 ∧ x ≠ 0 ∧ b ≠ 0 ∧ s ≠ 0 ∧
      ctB.c1 ≠ 0 ∧
      homomorphicSvmAlgorithm (n := 4) (by decide) evk ctW ctX ctB s 0 .linear =
        svmClassify (linearSvmScore w x b) ∧
      homomorphicSvmAlgorithm (n := 4) (by decide) evk ctW ctX ctB s 0 (.poly 3) =
        svmClassify (polySvmScore w x b 3) ∧
      svmClassify (linearSvmScore w x b) = 1 ∧
      svmClassify (polySvmScore w x b 3) = 1 := by
  let Δ : ℝ := 10000
  have hΔ : 0 < Δ := by norm_num [Δ]
  let s : Cslib.Negacyclic ℤ 4 := Cslib.Negacyclic.ofCoeffs ![0, 1, 0, 0]
  let a : Cslib.Negacyclic ℤ 4 := Cslib.Negacyclic.ofCoeffs ![1, 0, 0, 0]
  let e : Cslib.Negacyclic ℤ 4 := Cslib.Negacyclic.ofCoeffs ![1, 0, 0, 0]
  let mW0 : Cslib.Negacyclic ℤ 4 := (10000 : ℤ) • (1 : Cslib.Negacyclic ℤ 4)
  let mW1 : Cslib.Negacyclic ℤ 4 := (20000 : ℤ) • (1 : Cslib.Negacyclic ℤ 4)
  let mX0 : Cslib.Negacyclic ℤ 4 := (10000 : ℤ) • (1 : Cslib.Negacyclic ℤ 4)
  let mX1 : Cslib.Negacyclic ℤ 4 := (10000 : ℤ) • (1 : Cslib.Negacyclic ℤ 4)
  let mB : Cslib.Negacyclic ℤ 4 := (10000 : ℤ) • (1 : Cslib.Negacyclic ℤ 4)
  let evk : CkksRelinKey 4 := ⟨(1000000 : ℤ) • (s * s), 0, 1000000, by omega⟩
  let ctW : Fin 2 → CkksCiphertext 4 :=
    ![ckksEncrypt mW0 s a e Δ hΔ, ckksEncrypt mW1 s a e Δ hΔ]
  let ctX : Fin 2 → CkksCiphertext 4 :=
    ![ckksEncrypt mX0 s a e Δ hΔ, ckksEncrypt mX1 s a e Δ hΔ]
  let ctB : CkksCiphertext 4 := ckksEncrypt mB s a e Δ hΔ
  let w : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 2]
  let x : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1]
  let b : ℝ := 1
  have hconst_emb : ∀ (c : ℤ), intCanonicalEmbed (n := 4) (by decide)
      (c • (1 : Cslib.Negacyclic ℤ 4)) 0 = (c : ℂ) := by
    intro c
    rw [intCanonicalEmbed_apply, Fin.sum_univ_four]
    simp only [Cslib.Negacyclic.coeffs_smul, Pi.smul_apply, Cslib.Negacyclic.coeffs_one,
      smul_eq_mul]
    simp
  have he_l1 : negacyclicL1Norm e = 1 := by
    rw [negacyclicL1Norm_eq_sum, Fin.sum_univ_four]
    simp [e]
  have hs_l1 : negacyclicL1Norm s = 1 := by
    rw [negacyclicL1Norm_eq_sum, Fin.sum_univ_four]
    simp [s]
  have hevk_err : ckksRelinError evk s = 0 := by
    rw [ckksRelinError_eq]
    simp [evk]
  have hoverhead : ∀ ct₁ ct₂ : CkksCiphertext 4, ct₁.scale = Δ → ct₂.scale = Δ →
      ckksMulOverhead (by decide) evk ct₁ ct₂ s 0 ≤ 1 / 1000 := by
    intro ct₁ ct₂ h1 h2
    rw [ckksMulOverhead, hevk_err, map_zero, Pi.zero_apply, norm_zero, mul_zero, zero_div,
      add_zero, hs_l1, h1, h2]
    norm_num [Δ]
  have henc_err : ∀ (c : ℤ) (r : ℝ), (c : ℝ) / Δ = r →
      ‖ckksDecrypt (by decide) (ckksEncrypt (c • (1 : Cslib.Negacyclic ℤ 4)) s a e Δ hΔ) s 0 -
        (r : ℂ)‖ ≤ 1 / 10000 := by
    intro c r hr
    have h0 : ‖intCanonicalEmbed (n := 4) (by decide) (c • (1 : Cslib.Negacyclic ℤ 4)) 0 /
        (Δ : ℂ) - (r : ℂ)‖ ≤ 0 := by
      rw [hconst_emb, ← hr]
      simp
    have h := ckksDecrypt_ckksEncrypt_error (by decide) (c • (1 : Cslib.Negacyclic ℤ 4)) s a e Δ hΔ
      0 (r : ℂ) h0
    rw [he_l1, zero_add] at h
    simpa only [Δ] using h
  have hW_err : ∀ i : Fin 2, ‖ckksDecrypt (by decide) (ctW i) s 0 - (w i : ℂ)‖ ≤ 1 / 10000 := by
    intro i
    fin_cases i
    · simpa [ctW, mW0, w] using henc_err 10000 1 (by norm_num [Δ])
    · simpa [ctW, mW1, w] using henc_err 20000 2 (by norm_num [Δ])
  have hX_err : ∀ i : Fin 2, ‖ckksDecrypt (by decide) (ctX i) s 0 - (x i : ℂ)‖ ≤ 1 / 10000 := by
    intro i
    fin_cases i
    · simpa [ctX, mX0, x] using henc_err 10000 1 (by norm_num [Δ])
    · simpa [ctX, mX1, x] using henc_err 10000 1 (by norm_num [Δ])
  have hB_err : ‖ckksDecrypt (by decide) ctB s 0 - (b : ℂ)‖ ≤ 1 / 10000 := by
    simpa [ctB, mB, b] using henc_err 10000 1 (by norm_num [Δ])
  have hlin_val : linearSvmScore w x b = 4 := by
    rw [linearSvmScore_eq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [w, x, b]
    norm_num
  have hpoly_val : polySvmScore w x b 3 = 64 := by
    rw [polySvmScore_eq, ← linearSvmScore_eq, hlin_val]
    norm_num
  have hscaleW : ∀ i : Fin 2, (ctW i).scale = ctB.scale := by
    intro i; fin_cases i <;> simp [ctW, ctB]
  have hscaleX : ∀ i : Fin 2, (ctX i).scale = Δ := by
    intro i; fin_cases i <;> simp [ctX]
  have hsum_err :
      (∑ i : Fin 2, (|w i| * (1 / 10000 : ℝ) + |x i| * (1 / 10000 : ℝ) +
        (1 / 10000 : ℝ) * (1 / 10000 : ℝ) + ckksMulOverhead (by decide) evk (ctW i) (ctX i) s 0)) +
        (1 / 10000 : ℝ) ≤ 1 / 100 := by
    rw [Fin.sum_univ_two]
    have ho0 := hoverhead (ctW 0) (ctX 0) (by simp [ctW]) (hscaleX 0)
    have ho1 := hoverhead (ctW 1) (ctX 1) (by simp [ctW]) (hscaleX 1)
    have hw0 : |w 0| = 1 := by simp [w]
    have hw1 : |w 1| = 2 := by simp [w]
    have hx0 : |x 0| = 1 := by simp [x]
    have hx1 : |x 1| = 1 := by simp [x]
    rw [hw0, hw1, hx0, hx1]
    linarith
  have hlin_ok : homomorphicSvmAlgorithm (n := 4) (by decide) evk ctW ctX ctB s 0 .linear =
      svmClassify (linearSvmScore w x b) := by
    refine homomorphicLinearSvm_correct (by decide) evk w x b ctW ctX ctB s 0 hscaleW hW_err
      hX_err hB_err ?_
    exact lt_of_le_of_lt hsum_err (by rw [hlin_val]; norm_num)
  have hpoly_ok : homomorphicSvmAlgorithm (n := 4) (by decide) evk ctW ctX ctB s 0 (.poly 3) =
      svmClassify (polySvmScore w x b 3) := by
    refine homomorphicPolySvm_correct (by decide) evk w x b 3 ctW ctX ctB s 0 hscaleW hW_err
      hX_err hB_err (η := 1 / 1000) ?_ ?_
    · intro k _
      exact hoverhead _ _
        (by rw [ckksPow_scale, encryptedLinearSvmCt_scale]; exact ckksEncrypt_scale _ _ _ _ _ _)
        (by rw [encryptedLinearSvmCt_scale]; exact ckksEncrypt_scale _ _ _ _ _ _)
    · dsimp only
      set εLin :=
        (∑ i : Fin 2, (|w i| * (1 / 10000 : ℝ) + |x i| * (1 / 10000 : ℝ) +
          (1 / 10000 : ℝ) * (1 / 10000 : ℝ) +
          ckksMulOverhead (by decide) evk (ctW i) (ctX i) s 0)) + (1 / 10000 : ℝ)
      have hεLin_nonneg : 0 ≤ εLin := by
        dsimp only [εLin]
        have h0 := ckksMulOverhead_nonneg (by decide) evk (ctW 0) (ctX 0) s 0
        have h1 := ckksMulOverhead_nonneg (by decide) evk (ctW 1) (ctX 1) s 0
        rw [Fin.sum_univ_two]
        positivity
      rw [hlin_val, hpoly_val]
      simp only [ckksPowErrorBound]
      norm_num
      have h1 : εLin * (4 + εLin) + 4 * εLin + 1 / 1000 ≤ 1 := by nlinarith
      nlinarith
  refine ⟨evk, w, x, b, ctW, ctX, ctB, s, ?_, ?_, ?_, ?_, ?_, hlin_ok, hpoly_ok, ?_, ?_⟩
  · intro h; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [w] at h0
  · intro h; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [x] at h0
  · norm_num [b]
  · intro h; have h1 := congrArg (fun p : Cslib.Negacyclic ℤ 4 ↦ p.coeffs 1) h; simp [s] at h1
  · intro h
    have h0 := congrArg (fun p : Cslib.Negacyclic ℤ 4 ↦ p.coeffs 0) h
    simp [ctB, a] at h0
  · rw [hlin_val]; exact svmClassify_of_nonneg (by norm_num)
  · rw [hpoly_val]; exact svmClassify_of_nonneg (by norm_num)

/-- Sharpness witness for the scaling-factor margin condition (reflecting the empirical accuracy
drop at small scaling factor `SS = 10` in Tables 2–3): when the CKKS scaling factor `Δ` is too
small relative to the RLWE noise `e`, `homomorphicSvmAlgorithm` flips the classification label. -/
theorem ckks_small_scale_misclassification_witness :
    ∃ (evk : CkksRelinKey 2) (w x : EuclideanSpace ℝ (Fin 1)) (b : ℝ)
      (ctW ctX : Fin 1 → CkksCiphertext 2) (ctB : CkksCiphertext 2)
      (s : Cslib.Negacyclic ℤ 2),
      svmClassify (linearSvmScore w x b) = 1 ∧
      homomorphicSvmAlgorithm (n := 2) (by decide) evk ctW ctX ctB s 0 .linear = -1 := by
  let Δ : ℝ := 1
  have hΔ : 0 < Δ := by norm_num [Δ]
  let s : Cslib.Negacyclic ℤ 2 := 0
  let evk : CkksRelinKey 2 := ⟨0, 0, 1, by omega⟩
  let ctW : Fin 1 → CkksCiphertext 2 := fun _ ↦ ckksEncrypt 1 s 0 0 Δ hΔ
  let ctX : Fin 1 → CkksCiphertext 2 := fun _ ↦ ckksEncrypt 1 s 0 0 Δ hΔ
  let ctB : CkksCiphertext 2 := ckksEncrypt 0 s 0 ((-2 : ℤ) • (1 : Cslib.Negacyclic ℤ 2)) Δ hΔ
  let w : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm ![1]
  let x : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm ![1]
  let b : ℝ := 0
  have hlin : linearSvmScore w x b = 1 := by
    rw [linearSvmScore_eq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]
    simp [w, x, b]
  have hdec : ckksDecryptReal (by decide) (encryptedLinearSvmCt evk ctW ctX ctB) s 0 = -1 := by
    rw [ckksDecryptReal_apply, encryptedLinearSvmCt_eq,
      ckksDecrypt_ckksAdd (by decide) _ _ (ckksSum_scale _ _ _),
      ckksDecrypt_ckksSum (by decide) ctB.scale ctB.scale_pos _ (fun _ ↦ by simp [ctW, ctB]),
      Fin.sum_univ_one]
    have hmul0 : ckksDecrypt (by decide) (ckksMul evk (ctW 0) (ctX 0)) s 0 = 1 := by
      rw [ckksDecrypt_apply, ckksMul_eq, ckksRescale_scale, ckksMulRelin_scale,
        ckksPhase_eq, ckksRescale_c0, ckksRescale_c1, ckksMulRelin_c0, ckksMulRelin_c1]
      simp only [ctW, ctX, evk, s, Δ, ckksEncrypt_c0, ckksEncrypt_c1, ckksEncrypt_scale,
        add_zero, neg_zero, mul_zero, mul_one, div_one, Nat.cast_one]
      rw [intCanonicalEmbed_apply, Fin.sum_univ_two]
      simp [coeffs_roundDivNegacyclic]
    have hbias0 : ckksDecrypt (by decide) ctB s 0 = -2 := by
      rw [ckksDecrypt_apply, ckksPhase_ckksEncrypt, ckksEncrypt_scale, zero_add]
      rw [intCanonicalEmbed_apply, Fin.sum_univ_two]
      simp [Δ]
    rw [hmul0, hbias0]
    norm_num
  refine ⟨evk, w, x, b, ctW, ctX, ctB, s, ?_, ?_⟩
  · rw [hlin]; exact svmClassify_of_nonneg (by norm_num)
  · rw [homomorphicSvmAlgorithm_eq, encryptedSvmDecisionCt_linear, hdec]
    exact svmClassify_of_neg (by norm_num)

end Papers.arxiv_2503_04652

end
