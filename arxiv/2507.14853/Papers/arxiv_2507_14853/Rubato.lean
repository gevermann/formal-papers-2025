module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khoa Nguyen, Tanveer Khan, Hossein
   Abdinasibfar, Antonis Michalas, "A Privacy-Centric Approach: Scalable and Secure Federated
   Learning Enabled by Hybrid Homomorphic Encryption", arXiv:2507.14853,
   https://arxiv.org/abs/2507.14853. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Protocols.PerfectSecrecy.ShannonCiphers
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Rubato / RtF Additive Transciphering and Quantization

Formalization of the Rubato and RtF Hybrid Homomorphic Encryption transciphering operations
presented in §3.4 (`main.tex:173-210`) of Nguyen, Khan, Abdinasibfar, and Michalas,
*"A Privacy-Centric Approach: Scalable and Secure Federated Learning Enabled by Hybrid Homomorphic
Encryption"* (`arXiv:2507.14853`):

- Client quantization `m̃ = ⌊Δ · m⌉ ∈ ℤ_q^n` (`main.tex:185`) and symmetric stream-cipher masking
  `c = [m̃ + z]_q` (`main.tex:188`).
- Server homomorphic keystream subtraction `X = C - Z` (`main.tex:204`), exact centered-lift
  recovery without modular wraparound, and the quantization error bound `≤ 1 / (2 * Δ)`.
- Information-theoretic perfect secrecy of ideal uniform keystream masking over `Fin n → ZMod q`
  via upstream `Cslib.Crypto.Protocols.PerfectSecrecy.additiveOTP`.

## Main definitions

* `Papers.arxiv_2507_14853.quantizeInt`: coordinatewise nearest-integer quantization `⌊Δ · m⌉`.
* `Papers.arxiv_2507_14853.quantizeMod`: modular quantized vector `m̃ ∈ (Fin n → ZMod q)`.
* `Papers.arxiv_2507_14853.dequantize`: rescaling `ℤ → ℝ` by `Δ⁻¹`.
* `Papers.arxiv_2507_14853.centeredLift`: centered integer representative in `(-q/2, q/2]`.
* `Papers.arxiv_2507_14853.rubatoSymEnc`, `Papers.arxiv_2507_14853.rubatoSymDec`: client-side
  additive masking `m̃ + z` and unmasking `c - z` in `Fin n → ZMod q`.
* `Papers.arxiv_2507_14853.rubatoIdealCipher`: ideal uniform-keystream Rubato cipher as
  `Cslib.Crypto.Protocols.PerfectSecrecy.additiveOTP (Fin n → ZMod q)`.

## Main results

* `Papers.arxiv_2507_14853.quantize_dequantize_error_le`: `|⌊Δ m_i⌉ / Δ - m_i| ≤ 1 / (2 * Δ)`.
* `Papers.arxiv_2507_14853.centeredLift_intCast_eq`: exact integer recovery in `(-q/2, q/2)`.
* `Papers.arxiv_2507_14853.rubato_no_wraparound_of_abs_le`: no modular wraparound whenever
  `|m_i| ≤ B` and `2 * Δ * B + 1 < q`.
* `Papers.arxiv_2507_14853.rubato_homomorphic_transcipher`: FV homomorphic subtraction
  `decFV (ctC - ctZ) = m̃`.
* `Papers.arxiv_2507_14853.rubato_end_to_end_error_le`: end-to-end Rubato transciphering and
  dequantization error bound `≤ 1 / (2 * Δ)`.
* `Papers.arxiv_2507_14853.rubatoIdealCipher_perfectlySecret`: perfect secrecy of ideal uniform
  keystream masking in `Fin n → ZMod q`.
-/

public section

namespace Papers.arxiv_2507_14853

open Cslib.Crypto.Protocols.PerfectSecrecy

/-- Coordinatewise integer quantization `⌊Δ · m⌉` (`main.tex:185`). -/
noncomputable def quantizeInt {n : ℕ} (Δ : ℝ) (m : Fin n → ℝ) : Fin n → ℤ :=
  fun i ↦ round (Δ * m i)

/-- Coordinatewise modular quantization `m̃ = ⌊Δ · m⌉ ∈ ℤ_q^n` (`main.tex:185`). -/
noncomputable def quantizeMod {n : ℕ} (q : ℕ) (Δ : ℝ) (m : Fin n → ℝ) : Fin n → ZMod q :=
  fun i ↦ (quantizeInt Δ m i : ZMod q)

/-- Coordinatewise dequantization dividing integer slots by the scaling factor `Δ`. -/
noncomputable def dequantize {n : ℕ} (Δ : ℝ) (v : Fin n → ℤ) : Fin n → ℝ :=
  fun i ↦ (v i : ℝ) / Δ

/-- Centered integer lift of a residue `x : ZMod q` into `(-q/2, q/2]`. -/
def centeredLift (q : ℕ) (x : ZMod q) : ℤ :=
  if 2 * x.val < q then (x.val : ℤ) else (x.val : ℤ) - (q : ℤ)

/-- Coordinatewise centered integer lift on `Fin n → ZMod q`. -/
def centeredLiftVec {n : ℕ} (q : ℕ) (x : Fin n → ZMod q) : Fin n → ℤ :=
  fun i ↦ centeredLift q (x i)

/-- Client-side Rubato symmetric encryption `c = [m̃ + z]_q` (`main.tex:188`). -/
def rubatoSymEnc {n q : ℕ} (z mTilde : Fin n → ZMod q) : Fin n → ZMod q :=
  mTilde + z

/-- Plaintext-domain Rubato unmasking `c - z` (`main.tex:204`). -/
def rubatoSymDec {n q : ℕ} (z c : Fin n → ZMod q) : Fin n → ZMod q :=
  c - z

/-- Subtracting the keystream `z` recovers `m̃` identically in `Fin n → ZMod q`. -/
@[simp] theorem rubatoSymDec_rubatoSymEnc {n q : ℕ} (z mTilde : Fin n → ZMod q) :
    rubatoSymDec z (rubatoSymEnc z mTilde) = mTilde := by
  simp [rubatoSymDec, rubatoSymEnc]

/-- **Quantization error bound**: for `Δ > 0`, rounding `Δ * m i` and dividing by `Δ` incurs
coordinatewise error at most `1 / (2 * Δ)`. -/
theorem quantize_dequantize_error_le {n : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) (m : Fin n → ℝ) (i : Fin n) :
    |dequantize Δ (quantizeInt Δ m) i - m i| ≤ 1 / (2 * Δ) := by
  have hround : |Δ * m i - (round (Δ * m i) : ℝ)| ≤ 1 / 2 := abs_sub_round (Δ * m i)
  have hrew : dequantize Δ (quantizeInt Δ m) i - m i =
      ((round (Δ * m i) : ℝ) - Δ * m i) / Δ := by
    simp only [dequantize, quantizeInt]
    field_simp [hΔ.ne']
  rw [hrew, abs_div, abs_of_pos hΔ, abs_sub_comm]
  calc
    |Δ * m i - (round (Δ * m i) : ℝ)| / Δ ≤ (1 / 2) / Δ := by
      exact div_le_div_of_nonneg_right hround hΔ.le
    _ = 1 / (2 * Δ) := by
      rw [div_div]

/-- **Centered-lift exact recovery**: for any nonzero modulus `q`, every integer `k` strictly inside
`(-q/2, q/2)` is recovered identically by `centeredLift q (k : ZMod q)`. -/
theorem centeredLift_intCast_eq {q : ℕ} [NeZero q] {k : ℤ}
    (hlo : -(q : ℤ) < 2 * k) (hhi : 2 * k < (q : ℤ)) :
    centeredLift q (k : ZMod q) = k := by
  have hq : 0 < q := NeZero.pos q
  have hval : ((k : ZMod q).val : ℤ) = k % (q : ℤ) := ZMod.val_intCast k
  unfold centeredLift
  by_cases hk : 0 ≤ k
  · have hlt : k < (q : ℤ) := by omega
    have hmod : k % (q : ℤ) = k := Int.emod_eq_of_lt hk hlt
    have hv : ((k : ZMod q).val : ℤ) = k := hval.trans hmod
    have hcond : 2 * (k : ZMod q).val < q := by omega
    simp only [hcond, ↓reduceIte, hv]
  · have hneg : k < 0 := lt_of_not_ge hk
    have hlo' : -(q : ℤ) ≤ k := by omega
    have hkq_nonneg : 0 ≤ k + (q : ℤ) := by omega
    have hkq_lt : k + (q : ℤ) < (q : ℤ) := by omega
    have hmod : k % (q : ℤ) = k + (q : ℤ) := by
      rw [← Int.add_emod_right k (q : ℤ), Int.emod_eq_of_lt hkq_nonneg hkq_lt]
    have hv : ((k : ZMod q).val : ℤ) = k + (q : ℤ) := hval.trans hmod
    have hcond : ¬ (2 * (k : ZMod q).val < q) := by omega
    simp only [hcond, ↓reduceIte, hv]
    omega

/-- **No modular wraparound under amplitude bound**: if `|m i| ≤ B`, `0 < Δ`, and
`2 * Δ * B + 1 < q`, then `quantizeInt Δ m i` stays strictly inside `(-q/2, q/2)` and is
recovered identically by `centeredLiftVec q (quantizeMod q Δ m)`. -/
theorem rubato_no_wraparound_of_abs_le {n q : ℕ} [NeZero q] {Δ B : ℝ}
    (hΔ : 0 < Δ) (m : Fin n → ℝ) (hm : ∀ i, |m i| ≤ B) (hmod : 2 * Δ * B + 1 < (q : ℝ))
    (i : Fin n) :
    centeredLiftVec q (quantizeMod q Δ m) i = quantizeInt Δ m i := by
  have hround : |Δ * m i - (round (Δ * m i) : ℝ)| ≤ 1 / 2 := abs_sub_round (Δ * m i)
  have hprod : |Δ * m i| ≤ Δ * B := by
    rw [abs_mul, abs_of_pos hΔ]
    exact mul_le_mul_of_nonneg_left (hm i) hΔ.le
  have h1 : (round (Δ * m i) : ℝ) - Δ * m i ≤ 1 / 2 := by
    have := (abs_le.mp hround).1
    linarith
  have h2 : Δ * m i - (round (Δ * m i) : ℝ) ≤ 1 / 2 := by
    have := (abs_le.mp hround).2
    linarith
  have hm_hi : Δ * m i ≤ Δ * B := (abs_le.mp hprod).2
  have hm_lo : -(Δ * B) ≤ Δ * m i := (abs_le.mp hprod).1
  have hhiR : (2 * round (Δ * m i) : ℝ) < (q : ℝ) := by linarith
  have hloR : -(q : ℝ) < (2 * round (Δ * m i) : ℝ) := by linarith
  have hhi : 2 * quantizeInt Δ m i < (q : ℤ) := by
    exact_mod_cast (show ((2 * quantizeInt Δ m i : ℤ) : ℝ) < ((q : ℤ) : ℝ) by
      simpa [quantizeInt] using hhiR)
  have hlo : -(q : ℤ) < 2 * quantizeInt Δ m i := by
    exact_mod_cast (show ((-(q : ℤ) : ℤ) : ℝ) < ((2 * quantizeInt Δ m i : ℤ) : ℝ) by
      simpa [quantizeInt] using hloR)
  exact centeredLift_intCast_eq hlo hhi

/-- **Server-side FV homomorphic transciphering identity** (§3.4, `main.tex:202-205`):
for any additive group `Ct` and additive FV decryption map `decFV : Ct →+ (Fin n → ZMod q)`,
if `ctC` decrypts to the masked symmetric ciphertext `c = m̃ + z` and `ctZ` decrypts to the
evaluated keystream `z`, then the homomorphic difference `X = C - Z` decrypts to `m̃`. -/
theorem rubato_homomorphic_transcipher {n q : ℕ} {Ct : Type*} [AddGroup Ct]
    (decFV : Ct →+ (Fin n → ZMod q))
    {z mTilde : Fin n → ZMod q} {ctC ctZ : Ct}
    (hC : decFV ctC = rubatoSymEnc z mTilde) (hZ : decFV ctZ = z) :
    decFV (ctC - ctZ) = mTilde := by
  rw [map_sub, hC, hZ]
  exact rubatoSymDec_rubatoSymEnc z mTilde

/-- **End-to-end Rubato transciphering and dequantization error bound** (§3.4, `main.tex:185-208`):
when client weights satisfy `|m i| ≤ B` with `0 < Δ` and `2 * Δ * B + 1 < q`, homomorphic FV
keystream subtraction followed by centered lifting and dequantization recovers `m` within
coordinatewise error `1 / (2 * Δ)`. -/
theorem rubato_end_to_end_error_le {n q : ℕ} [NeZero q] {Ct : Type*} [AddGroup Ct]
    (decFV : Ct →+ (Fin n → ZMod q)) {Δ B : ℝ}
    (hΔ : 0 < Δ) (m : Fin n → ℝ) (hm : ∀ i, |m i| ≤ B) (hmod : 2 * Δ * B + 1 < (q : ℝ))
    {z : Fin n → ZMod q} {ctC ctZ : Ct}
    (hC : decFV ctC = rubatoSymEnc z (quantizeMod q Δ m)) (hZ : decFV ctZ = z) (i : Fin n) :
    |dequantize Δ (centeredLiftVec q (decFV (ctC - ctZ))) i - m i| ≤ 1 / (2 * Δ) := by
  rw [rubato_homomorphic_transcipher decFV hC hZ]
  have hlift : centeredLiftVec q (quantizeMod q Δ m) i = quantizeInt Δ m i :=
    rubato_no_wraparound_of_abs_le hΔ m hm hmod i
  simp only [dequantize, hlift]
  exact quantize_dequantize_error_le hΔ m i

/-- Ideal Rubato symmetric encryption over `Fin n → ZMod q` with a fresh uniform keystream
`z ← Uniform(ℤ_q^n)`, instantiated directly via upstream
`Cslib.Crypto.Protocols.PerfectSecrecy.additiveOTP`. -/
noncomputable abbrev rubatoIdealCipher (n q : ℕ) [NeZero q] :
    EncScheme (Fin n → ZMod q) (Fin n → ZMod q) (Fin n → ZMod q) :=
  additiveOTP (Fin n → ZMod q)

/-- Under a fresh uniform keystream in `ℤ_q^n`, the Rubato ciphertext `c = [m̃ + z]_q` has the
uniform distribution on `Fin n → ZMod q`, independent of `m̃`. -/
theorem rubatoIdealCipher_ciphertextDist_eq_uniform (n q : ℕ) [NeZero q]
    (mTilde : Fin n → ZMod q) :
    (rubatoIdealCipher n q).ciphertextDist mTilde =
      Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod q) :=
  additiveOTP_ciphertextDist_eq_uniform (Fin n → ZMod q) mTilde

/-- **Perfect secrecy of ideal Rubato keystream masking** (`main.tex:188`): with a fresh uniform
keystream `z ∈ ℤ_q^n`, the additive masking `c = [m̃ + z]_q` satisfies
`Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.PerfectlySecret`. -/
theorem rubatoIdealCipher_perfectlySecret (n q : ℕ) [NeZero q] :
    (rubatoIdealCipher n q).PerfectlySecret :=
  additiveOTP_perfectlySecret (Fin n → ZMod q)

end Papers.arxiv_2507_14853
