module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joon Soo Yoo, Taeho Kim, Ji Won Yoon,
   "Versatile and Fast Location-Based Private Information Retrieval with Fully Homomorphic
   Encryption over the Torus", arXiv:2506.12761, https://arxiv.org/abs/2506.12761. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.BitVec
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Topology.Instances.AddCircle.Real

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Torus Fully Homomorphic Encryption (TFHE) and Homomorphic Logic Gates

This module formalizes Section 2.2 ("Torus Fully Homomorphic Encryption", `main.tex:159-186`) of
Joon Soo Yoo, Taeho Kim, and Ji Won Yoon, *Versatile and Fast Location-Based Private Information
Retrieval with Fully Homomorphic Encryption over the Torus* (`arXiv:2506.12761`).

## Main definitions

- `Papers.arxiv_2506_12761.Torus`: the real torus `𝕋 = ℝ / ℤ` (`UnitAddCircle`).
- `Papers.arxiv_2506_12761.torusLift`: canonical centered lift `𝕋 → ℝ` into `(-1/2, 1/2]`.
- `Papers.arxiv_2506_12761.encodeBit`: binary-to-torus encoding `m ↦ m / 4 - 1 / 8` (`±1/8`).
- `Papers.arxiv_2506_12761.TLWECiphertext`: TLWE sample `(a, b) ∈ 𝕋ⁿ × 𝕋` with additive group
  structure, inner product `tlweDot`, phase `tlwePhase`, encryption `tlweEncryptWith`, trivial
  encryption `tlweTrivial`, and decryption `tlweDecrypt`.
- `Papers.arxiv_2506_12761.IsValidTLWE` and `Papers.arxiv_2506_12761.IsCorrectBootstrap`:
  bounded-noise validity (`|e| < B`) and bootstrapping noise-refresh correctness.
- `Papers.arxiv_2506_12761.homAND`, `homNOT`, `homOR`, `homXOR`, `homXNOR`, `homMUX`:
  TFHE homomorphic logic gates built from torus linear combinations and bootstrapping
  (`main.tex:182-186, 394-397`).
- `Papers.arxiv_2506_12761.TLWEWord`, `tlweDecryptWord`, `IsValidTLWEWord`: multi-bit encrypted
  unsigned words (`BitVec l`).

## Main results

- `Papers.arxiv_2506_12761.tlweDecrypt_eq_of_isValid`: decryption correctness for `|e| < 1/8`
  (and `tlweDecrypt_encryptWith` for `|e| < 1/16`, `main.tex:171`).
- `Papers.arxiv_2506_12761.homAND_valid`, `homNOT_valid`, `homOR_valid`, `homXOR_valid`,
  `homXNOR_valid`, `homMUX_valid`: exact torus phase-sign analysis and `< 1/16` noise preservation
  for every TFHE gate (`main.tex:182-186`).
- `Papers.arxiv_2506_12761.nondegenerate_bootstrap_witness`: unconditional non-degenerate
  inhabitant of `IsCorrectBootstrap` with nonzero secret key, nonzero mask, and nonzero noise
  `e = 1/32` (`|e| < 1/16`).
-/

public section

namespace Papers.arxiv_2506_12761

/-- The real torus `𝕋 = ℝ / ℤ` (`main.tex:161`), instantiated via Mathlib's `UnitAddCircle`. -/
abbrev Torus : Type := UnitAddCircle

/-- Canonical centered lift `𝕋 → ℝ` landing in the half-open interval `(-1/2, 1/2]`. -/
noncomputable def torusLift (x : Torus) : ℝ :=
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  (AddCircle.equivIoc (1 : ℝ) (-(1 : ℝ) / 2) x : ℝ)

/-- Centered torus lift lies in `(-1/2, 1/2]`. -/
theorem torusLift_mem_Ioc (x : Torus) : torusLift x ∈ Set.Ioc (-(1 : ℝ) / 2) (1 / 2) := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hmem := (AddCircle.equivIoc (1 : ℝ) (-(1 : ℝ) / 2) x).2
  simpa [torusLift, show -(1 : ℝ) / 2 + 1 = 1 / 2 by norm_num] using hmem

/-- Lifting a real number `r ∈ (-1/2, 1/2]` after projecting to `𝕋 = ℝ / ℤ` recovers `r`. -/
theorem torusLift_coe_of_mem_Ioc {r : ℝ} (hr : r ∈ Set.Ioc (-(1 : ℝ) / 2) (1 / 2)) :
    torusLift (r : Torus) = r := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hr' : r ∈ Set.Ioc (-(1 : ℝ) / 2) (-(1 : ℝ) / 2 + 1) := by
    simpa [show -(1 : ℝ) / 2 + 1 = 1 / 2 by norm_num] using hr
  simpa [torusLift] using congrArg Subtype.val (AddCircle.equivIoc_coe_eq (p := (1 : ℝ)) hr')

/-- Plaintext encoding `Ecd : 𝔹 → 𝕋`, `m ↦ m / 4 - 1 / 8` (`main.tex:170`), mapping `false ↦ -1/8`
and `true ↦ 1/8` in `𝕋 = ℝ / ℤ`. -/
noncomputable def encodeBit (m : Bool) : Torus :=
  ((if m then (1 : ℝ) / 8 else -(1 : ℝ) / 8 : ℝ) : Torus)

/-- Exact formula `encodeBit m = ↑(m / 4 - 1 / 8)` matching `main.tex:170`. -/
theorem encodeBit_eq_quarter_sub_eighth (m : Bool) :
    encodeBit m = (((m.toNat : ℝ) / 4 - 1 / 8 : ℝ) : Torus) := by
  cases m <;> norm_num [encodeBit]

/-- Torus encoding of `false` is `-1/8 ∈ 𝕋`. -/
theorem encodeBit_false : encodeBit false = ((-(1 : ℝ) / 8 : ℝ) : Torus) := by rfl

/-- Torus encoding of `true` is `1/8 ∈ 𝕋`. -/
theorem encodeBit_true : encodeBit true = (((1 : ℝ) / 8 : ℝ) : Torus) := by rfl

/-- Negating the torus encoding flips the underlying bit: `-encodeBit m = encodeBit (!m)`. -/
@[simp]
theorem neg_encodeBit (m : Bool) : -encodeBit m = encodeBit (!m) := by
  cases m
  · simp only [encodeBit, Bool.false_eq_true, ↓reduceIte, Bool.not_false, ← AddCircle.coe_neg]
    congr 1; norm_num
  · simp only [encodeBit, ↓reduceIte, Bool.not_true, Bool.false_eq_true, ← AddCircle.coe_neg]
    congr 1; norm_num

/-- Binary secret key `s ∈ 𝔹ⁿ` for a dimension-`n` TLWE instance (`main.tex:169`). -/
abbrev TLWESecretKey (n : ℕ) : Type := Fin n → Bool

/-- A TLWE ciphertext `(a, b) ∈ 𝕋ⁿ × 𝕋` (`main.tex:161, 170`). -/
@[ext]
structure TLWECiphertext (n : ℕ) where
  /-- Uniformly sampled masking vector `a ∈ 𝕋ⁿ`. -/
  mask : Fin n → Torus
  /-- Encrypted body `b = ⟨a, s⟩ + μ + e ∈ 𝕋`. -/
  body : Torus

instance instZeroTLWECiphertext (n : ℕ) : Zero (TLWECiphertext n) where
  zero := ⟨0, 0⟩

instance instAddTLWECiphertext (n : ℕ) : Add (TLWECiphertext n) where
  add ct₁ ct₂ := ⟨ct₁.mask + ct₂.mask, ct₁.body + ct₂.body⟩

instance instNegTLWECiphertext (n : ℕ) : Neg (TLWECiphertext n) where
  neg ct := ⟨-ct.mask, -ct.body⟩

instance instSubTLWECiphertext (n : ℕ) : Sub (TLWECiphertext n) where
  sub ct₁ ct₂ := ⟨ct₁.mask - ct₂.mask, ct₁.body - ct₂.body⟩

instance instSMulNatTLWECiphertext (n : ℕ) : SMul ℕ (TLWECiphertext n) where
  smul k ct := ⟨k • ct.mask, k • ct.body⟩

instance instSMulIntTLWECiphertext (n : ℕ) : SMul ℤ (TLWECiphertext n) where
  smul k ct := ⟨k • ct.mask, k • ct.body⟩

@[simp]
theorem TLWECiphertext.zero_mask {n : ℕ} : (0 : TLWECiphertext n).mask = 0 := rfl

@[simp]
theorem TLWECiphertext.zero_body {n : ℕ} : (0 : TLWECiphertext n).body = 0 := rfl

@[simp]
theorem TLWECiphertext.add_mask {n : ℕ} (ct₁ ct₂ : TLWECiphertext n) :
    (ct₁ + ct₂).mask = ct₁.mask + ct₂.mask := rfl

@[simp]
theorem TLWECiphertext.add_body {n : ℕ} (ct₁ ct₂ : TLWECiphertext n) :
    (ct₁ + ct₂).body = ct₁.body + ct₂.body := rfl

@[simp]
theorem TLWECiphertext.neg_mask {n : ℕ} (ct : TLWECiphertext n) :
    (-ct).mask = -ct.mask := rfl

@[simp]
theorem TLWECiphertext.neg_body {n : ℕ} (ct : TLWECiphertext n) :
    (-ct).body = -ct.body := rfl

@[simp]
theorem TLWECiphertext.sub_mask {n : ℕ} (ct₁ ct₂ : TLWECiphertext n) :
    (ct₁ - ct₂).mask = ct₁.mask - ct₂.mask := rfl

@[simp]
theorem TLWECiphertext.sub_body {n : ℕ} (ct₁ ct₂ : TLWECiphertext n) :
    (ct₁ - ct₂).body = ct₁.body - ct₂.body := rfl

@[simp]
theorem TLWECiphertext.nsmul_mask {n : ℕ} (k : ℕ) (ct : TLWECiphertext n) :
    (k • ct).mask = k • ct.mask := rfl

@[simp]
theorem TLWECiphertext.nsmul_body {n : ℕ} (k : ℕ) (ct : TLWECiphertext n) :
    (k • ct).body = k • ct.body := rfl

@[simp]
theorem TLWECiphertext.zsmul_mask {n : ℕ} (k : ℤ) (ct : TLWECiphertext n) :
    (k • ct).mask = k • ct.mask := rfl

@[simp]
theorem TLWECiphertext.zsmul_body {n : ℕ} (k : ℤ) (ct : TLWECiphertext n) :
    (k • ct).body = k • ct.body := rfl

instance instAddCommGroupTLWECiphertext (n : ℕ) : AddCommGroup (TLWECiphertext n) where
  add_assoc a b c := by ext i <;> simp [add_assoc]
  zero_add a := by ext i <;> simp
  add_zero a := by ext i <;> simp
  add_comm a b := by ext i <;> simp [add_comm]
  nsmul := (· • ·)
  nsmul_zero a := by ext i <;> simp
  nsmul_succ k a := by ext i <;> simp [add_nsmul, add_comm]
  zsmul := (· • ·)
  zsmul_zero' a := by ext i <;> simp
  zsmul_succ' k a := by ext i <;> simp [add_zsmul, add_comm]
  zsmul_neg' k a := by
    ext i
    · exact negSucc_zsmul (a.mask i) k
    · exact negSucc_zsmul a.body k
  sub_eq_add_neg a b := by ext i <;> simp [sub_eq_add_neg]
  neg_add_cancel a := by ext i <;> simp

/-- Inner product `⟨a, s⟩ = ∑ i, s_i · a_i ∈ 𝕋` between a torus mask and binary secret key
(`main.tex:170`). -/
def tlweDot {n : ℕ} (a : Fin n → Torus) (s : TLWESecretKey n) : Torus :=
  ∑ i : Fin n, if s i then a i else 0

/-- Sum characterization of `tlweDot`. -/
theorem tlweDot_eq_sum {n : ℕ} (a : Fin n → Torus) (s : TLWESecretKey n) :
    tlweDot a s = ∑ i : Fin n, if s i then a i else 0 := by rfl

@[simp]
theorem tlweDot_zero {n : ℕ} (s : TLWESecretKey n) : tlweDot (0 : Fin n → Torus) s = 0 := by
  simp [tlweDot]

@[simp]
theorem tlweDot_add {n : ℕ} (a₁ a₂ : Fin n → Torus) (s : TLWESecretKey n) :
    tlweDot (a₁ + a₂) s = tlweDot a₁ s + tlweDot a₂ s := by
  simp only [tlweDot, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases s i <;> simp

@[simp]
theorem tlweDot_neg {n : ℕ} (a : Fin n → Torus) (s : TLWESecretKey n) :
    tlweDot (-a) s = -tlweDot a s := by
  simp only [tlweDot, Pi.neg_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases s i <;> simp

/-- Phase function `φ_s(a, b) = b - ⟨a, s⟩ ∈ 𝕋` (`main.tex:171`). -/
def tlwePhase {n : ℕ} (s : TLWESecretKey n) (ct : TLWECiphertext n) : Torus :=
  ct.body - tlweDot ct.mask s

/-- Phase of a TLWE ciphertext constructed from mask `a` and body `b`. -/
theorem tlwePhase_mk {n : ℕ} (s : TLWESecretKey n) (a : Fin n → Torus) (b : Torus) :
    tlwePhase s ⟨a, b⟩ = b - tlweDot a s := by rfl

@[simp]
theorem tlwePhase_zero {n : ℕ} (s : TLWESecretKey n) : tlwePhase s 0 = 0 := by
  simp [tlwePhase]

@[simp]
theorem tlwePhase_add {n : ℕ} (s : TLWESecretKey n) (ct₁ ct₂ : TLWECiphertext n) :
    tlwePhase s (ct₁ + ct₂) = tlwePhase s ct₁ + tlwePhase s ct₂ := by
  simp [tlwePhase, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]

@[simp]
theorem tlwePhase_neg {n : ℕ} (s : TLWESecretKey n) (ct : TLWECiphertext n) :
    tlwePhase s (-ct) = -tlwePhase s ct := by
  simp [tlwePhase, sub_eq_add_neg, add_comm]

@[simp]
theorem tlwePhase_mk_zero_mask {n : ℕ} (s : TLWESecretKey n) (b : Torus) :
    tlwePhase s ⟨0, b⟩ = b := by
  simp [tlwePhase]

/-- Deterministic TLWE encryption `Enc_s(m; a, e) = (a, ⟨a, s⟩ + Ecd(m) + e)` given masking vector
`a ∈ 𝕋ⁿ` and noise `e ∈ ℝ` (`main.tex:170`). -/
noncomputable def tlweEncryptWith {n : ℕ} (s : TLWESecretKey n) (a : Fin n → Torus)
    (m : Bool) (e : ℝ) : TLWECiphertext n :=
  ⟨a, tlweDot a s + encodeBit m + (e : Torus)⟩

/-- Phase of `tlweEncryptWith s a m e` equals `encodeBit m + e` (`main.tex:171`). -/
@[simp]
theorem tlwePhase_encryptWith {n : ℕ} (s : TLWESecretKey n) (a : Fin n → Torus)
    (m : Bool) (e : ℝ) :
    tlwePhase s (tlweEncryptWith s a m e) = encodeBit m + (e : Torus) := by
  simp [tlwePhase, tlweEncryptWith, add_assoc]

/-- Noiseless trivial TLWE encryption `(0, Ecd(m))` (`main.tex:315`). -/
noncomputable def tlweTrivial {n : ℕ} (m : Bool) : TLWECiphertext n :=
  ⟨0, encodeBit m⟩

@[simp]
theorem tlwePhase_trivial {n : ℕ} (s : TLWESecretKey n) (m : Bool) :
    tlwePhase s (tlweTrivial m) = encodeBit m := by
  simp [tlweTrivial]

/-- TLWE decryption `Dec_s(ct)` (`main.tex:171`): rounds the phase `φ_s(ct)` to the nearest
plaintext in `{-1/8, 1/8}` and applies `Ecd⁻¹`, equivalently testing `0 < torusLift (φ_s(ct))`. -/
noncomputable def tlweDecrypt {n : ℕ} (s : TLWESecretKey n) (ct : TLWECiphertext n) : Bool :=
  decide (0 < torusLift (tlwePhase s ct))

/-- Nearest-plaintext rounding characterization on `(-1/2, 1/2)`: a centered phase `x ∈ (-1/2, 1/2)`
is strictly closer to `+1/8` than to `-1/8` if and only if `0 < x` (`main.tex:171`). -/
theorem closer_to_eighth_iff_pos {x : ℝ} :
    |x - 1 / 8| < |x - -(1 : ℝ) / 8| ↔ 0 < x := by
  constructor
  · intro h
    by_contra hle
    push Not at hle
    have h1 : |x - 1 / 8| = 1 / 8 - x := by
      rw [abs_of_nonpos (by linarith)]; ring
    have h2 : |x - -(1 : ℝ) / 8| = |x + 1 / 8| := by ring_nf
    rw [h1, h2] at h
    rcases le_or_gt (x + 1 / 8) 0 with hneg | hpos
    · rw [abs_of_nonpos hneg] at h; linarith
    · rw [abs_of_pos hpos] at h; linarith
  · intro hx
    have h2 : |x - -(1 : ℝ) / 8| = x + 1 / 8 := by
      rw [show x - -(1 : ℝ) / 8 = x + 1 / 8 by ring, abs_of_pos (by linarith)]
    rw [h2]
    rcases le_or_gt (x - 1 / 8) 0 with hle | hgt
    · rw [abs_of_nonpos hle]; linarith
    · rw [abs_of_pos hgt]; linarith

/-- A TLWE ciphertext `ct` is `B`-valid for bit `m` under secret key `s` if its phase equals
`Ecd(m) + e` in `𝕋` for some real noise `e` with `|e| < B`. -/
def IsValidTLWE {n : ℕ} (s : TLWESecretKey n) (B : ℝ) (ct : TLWECiphertext n) (m : Bool) : Prop :=
  ∃ e : ℝ, |e| < B ∧ tlwePhase s ct = encodeBit m + (e : Torus)

/-- Introduce `IsValidTLWE` from an explicit real error witness `e` with `|e| < B`. -/
theorem isValidTLWE_of_phase {n : ℕ} {s : TLWESecretKey n} {B : ℝ} {ct : TLWECiphertext n}
    {m : Bool} (e : ℝ) (he : |e| < B) (hph : tlwePhase s ct = encodeBit m + (e : Torus)) :
    IsValidTLWE s B ct m :=
  ⟨e, he, hph⟩

/-- Monotonicity of noise-bounded TLWE validity in the error bound `B`. -/
theorem IsValidTLWE.mono {n : ℕ} {s : TLWESecretKey n} {B₁ B₂ : ℝ} {ct : TLWECiphertext n}
    {m : Bool} (h : IsValidTLWE s B₁ ct m) (hB : B₁ ≤ B₂) :
    IsValidTLWE s B₂ ct m := by
  rcases h with ⟨e, he, hph⟩
  exact ⟨e, lt_of_lt_of_le he hB, hph⟩

/-- `tlweEncryptWith s a m e` is `B`-valid whenever `|e| < B`. -/
theorem isValidTLWE_encryptWith {n : ℕ} (s : TLWESecretKey n) (a : Fin n → Torus)
    (m : Bool) {e B : ℝ} (he : |e| < B) :
    IsValidTLWE s B (tlweEncryptWith s a m e) m :=
  ⟨e, he, tlwePhase_encryptWith s a m e⟩

/-- Trivial TLWE encryption is `B`-valid for any positive noise bound `0 < B`. -/
theorem isValidTLWE_trivial {n : ℕ} (s : TLWESecretKey n) (m : Bool) {B : ℝ} (hB : 0 < B) :
    IsValidTLWE s B (tlweTrivial m) m :=
  ⟨0, by simpa using hB, by simp⟩

/-- Sharp decryption correctness: any `(1/8)`-valid TLWE ciphertext decrypts to its plaintext bit.
In particular this covers the paper's `|e| < 1/16` regime (`main.tex:171`). -/
theorem tlweDecrypt_eq_of_isValid {n : ℕ} {s : TLWESecretKey n} {ct : TLWECiphertext n} {m : Bool}
    (h : IsValidTLWE s (1 / 8) ct m) :
    tlweDecrypt s ct = m := by
  rcases h with ⟨e, he, hph⟩
  rw [abs_lt] at he
  unfold tlweDecrypt
  rw [hph]
  cases m
  · have hcoe : encodeBit false + (e : Torus) = ((-(1 : ℝ) / 8 + e : ℝ) : Torus) := by
      simp only [encodeBit, Bool.false_eq_true, ↓reduceIte, ← AddCircle.coe_add]
    rw [hcoe, torusLift_coe_of_mem_Ioc (by constructor <;> linarith)]
    exact decide_eq_false (by linarith)
  · have hcoe : encodeBit true + (e : Torus) = (((1 : ℝ) / 8 + e : ℝ) : Torus) := by
      simp only [encodeBit, ↓reduceIte, ← AddCircle.coe_add]
    rw [hcoe, torusLift_coe_of_mem_Ioc (by constructor <;> linarith)]
    exact decide_eq_true (by linarith)

/-- Decryption correctness under the paper's `|e| < 1/16` noise condition (`main.tex:171`). -/
theorem tlweDecrypt_encryptWith {n : ℕ} (s : TLWESecretKey n) (a : Fin n → Torus)
    (m : Bool) {e : ℝ} (he : |e| < 1 / 16) :
    tlweDecrypt s (tlweEncryptWith s a m e) = m :=
  tlweDecrypt_eq_of_isValid ((isValidTLWE_encryptWith s a m he).mono (by norm_num))

/-- Decryption correctness for `(1/16)`-valid ciphertexts (`main.tex:171`). -/
theorem tlweDecrypt_eq_of_isValid_sixteenth {n : ℕ} {s : TLWESecretKey n} {ct : TLWECiphertext n}
    {m : Bool} (h : IsValidTLWE s (1 / 16) ct m) :
    tlweDecrypt s ct = m :=
  tlweDecrypt_eq_of_isValid (h.mono (by norm_num))

/-- Correctness specification for TFHE bootstrapping (`main.tex:178-185`): given any ciphertext
whose centered phase avoids the decision boundary `{0, 1/2}` (lies in `(-1/2, 0) ∪ (0, 1/2)`),
bootstrapping outputs a fresh `B`-valid TLWE ciphertext encrypting the sign bit
`0 < torusLift φ`. -/
def IsCorrectBootstrap {n : ℕ} (s : TLWESecretKey n) (B : ℝ)
    (bs : TLWECiphertext n → TLWECiphertext n) : Prop :=
  ∀ ct : TLWECiphertext n,
    torusLift (tlwePhase s ct) ∈ Set.Ioo (-(1 : ℝ) / 2) 0 ∪ Set.Ioo 0 (1 / 2) →
      IsValidTLWE s B (bs ct) (decide (0 < torusLift (tlwePhase s ct)))

/-- Pre-bootstrapping linear combination `(0, -1/8) + ct₁ + ct₂` for `HomAND` (`main.tex:183`). -/
noncomputable def homANDPre {n : ℕ} (ct₁ ct₂ : TLWECiphertext n) : TLWECiphertext n :=
  ⟨0, ((-(1 : ℝ) / 8 : ℝ) : Torus)⟩ + ct₁ + ct₂

/-- Homomorphic AND gate `HomAND(ct₁, ct₂) = Bootstrap((0, -1/8) + ct₁ + ct₂)` (`main.tex:183`). -/
noncomputable def homAND {n : ℕ} (bs : TLWECiphertext n → TLWECiphertext n)
    (ct₁ ct₂ : TLWECiphertext n) : TLWECiphertext n :=
  bs (homANDPre ct₁ ct₂)

/-- Noiseless homomorphic NOT gate `HomNOT(ct) = -ct`. -/
def homNOT {n : ℕ} (ct : TLWECiphertext n) : TLWECiphertext n :=
  -ct

/-- Pre-bootstrapping linear combination `(0, 1/8) + ct₁ + ct₂` for `HomOR`. -/
noncomputable def homORPre {n : ℕ} (ct₁ ct₂ : TLWECiphertext n) : TLWECiphertext n :=
  ⟨0, (((1 : ℝ) / 8 : ℝ) : Torus)⟩ + ct₁ + ct₂

/-- Homomorphic OR gate `HomOR(ct₁, ct₂) = Bootstrap((0, 1/8) + ct₁ + ct₂)`. -/
noncomputable def homOR {n : ℕ} (bs : TLWECiphertext n → TLWECiphertext n)
    (ct₁ ct₂ : TLWECiphertext n) : TLWECiphertext n :=
  bs (homORPre ct₁ ct₂)

/-- Pre-bootstrapping linear combination `(0, 1/4) + 2 • (ct₁ + ct₂)` for `HomXOR`. -/
noncomputable def homXORPre {n : ℕ} (ct₁ ct₂ : TLWECiphertext n) : TLWECiphertext n :=
  ⟨0, (((1 : ℝ) / 4 : ℝ) : Torus)⟩ + (ct₁ + ct₂) + (ct₁ + ct₂)

/-- Homomorphic XOR gate `HomXOR(ct₁, ct₂) = Bootstrap((0, 1/4) + 2 • (ct₁ + ct₂))`
(`main.tex:185`). -/
noncomputable def homXOR {n : ℕ} (bs : TLWECiphertext n → TLWECiphertext n)
    (ct₁ ct₂ : TLWECiphertext n) : TLWECiphertext n :=
  bs (homXORPre ct₁ ct₂)

/-- Pre-bootstrapping linear combination `(0, -1/4) + 2 • (ct₁ + ct₂)` for `HomXNOR`. -/
noncomputable def homXNORPre {n : ℕ} (ct₁ ct₂ : TLWECiphertext n) : TLWECiphertext n :=
  ⟨0, ((-(1 : ℝ) / 4 : ℝ) : Torus)⟩ + (ct₁ + ct₂) + (ct₁ + ct₂)

/-- Homomorphic XNOR gate `HomXNOR(ct₁, ct₂) = Bootstrap((0, -1/4) + 2 • (ct₁ + ct₂))`
(`main.tex:185`). -/
noncomputable def homXNOR {n : ℕ} (bs : TLWECiphertext n → TLWECiphertext n)
    (ct₁ ct₂ : TLWECiphertext n) : TLWECiphertext n :=
  bs (homXNORPre ct₁ ct₂)

/-- Homomorphic multiplexer `HomMUX(sel, d₁, d₀)` evaluating `if sel then d₁ else d₀`
(`main.tex:396`), realized via `HomOR (HomAND sel d₁) (HomAND (HomNOT sel) d₀)`. -/
noncomputable def homMUX {n : ℕ} (bs : TLWECiphertext n → TLWECiphertext n)
    (sel d₁ d₀ : TLWECiphertext n) : TLWECiphertext n :=
  homOR bs (homAND bs sel d₁) (homAND bs (homNOT sel) d₀)

private lemma phase_valid_sign {n : ℕ} {s : TLWESecretKey n} {ct : TLWECiphertext n}
    {r : ℝ} {b : Bool} (hph : tlwePhase s ct = (r : Torus))
    (hr : if b then r ∈ Set.Ioo (0 : ℝ) (1 / 2) else r ∈ Set.Ioo (-(1 : ℝ) / 2) 0) :
    torusLift (tlwePhase s ct) ∈ Set.Ioo (-(1 : ℝ) / 2) 0 ∪ Set.Ioo 0 (1 / 2) ∧
      decide (0 < torusLift (tlwePhase s ct)) = b := by
  rw [hph]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_Ioo] at hr
    have hl : torusLift (r : Torus) = r :=
      torusLift_coe_of_mem_Ioc ⟨hr.1, by linarith⟩
    rw [hl]
    exact ⟨Or.inl hr, decide_eq_false (by linarith)⟩
  · simp only [↓reduceIte, Set.mem_Ioo] at hr
    have hl : torusLift (r : Torus) = r :=
      torusLift_coe_of_mem_Ioc ⟨by linarith, le_of_lt hr.2⟩
    rw [hl]
    exact ⟨Or.inr hr, decide_eq_true hr.1⟩

/-- Exact torus phase-sign correctness of the `HomAND` linear combination (`main.tex:182-185`):
when `|e₁|, |e₂| < 1/16`, the phase of `(0, -1/8) + ct₁ + ct₂` lies strictly in `(0, 1/2)` iff
`m₁ && m₂ = true` and strictly in `(-1/2, 0)` iff `m₁ && m₂ = false`. -/
theorem homANDPre_phase_sign {n : ℕ} {s : TLWESecretKey n} {ct₁ ct₂ : TLWECiphertext n}
    {m₁ m₂ : Bool} (h₁ : IsValidTLWE s (1 / 16) ct₁ m₁) (h₂ : IsValidTLWE s (1 / 16) ct₂ m₂) :
    torusLift (tlwePhase s (homANDPre ct₁ ct₂)) ∈ Set.Ioo (-(1 : ℝ) / 2) 0 ∪ Set.Ioo 0 (1 / 2) ∧
      decide (0 < torusLift (tlwePhase s (homANDPre ct₁ ct₂))) = (m₁ && m₂) := by
  rcases h₁ with ⟨e₁, he₁, hph₁⟩
  rcases h₂ with ⟨e₂, he₂, hph₂⟩
  rw [abs_lt] at he₁ he₂
  have hph : tlwePhase s (homANDPre ct₁ ct₂) =
      ((-(1 : ℝ) / 8 : ℝ) : Torus) + encodeBit m₁ + encodeBit m₂ + ((e₁ + e₂ : ℝ) : Torus) := by
    simp only [homANDPre, tlwePhase_add, tlwePhase_mk_zero_mask, hph₁, hph₂, AddCircle.coe_add]
    abel
  cases m₁ <;> cases m₂
  · refine phase_valid_sign (r := -(3 : ℝ) / 8 + (e₁ + e₂)) ?_ (by simp; constructor <;> linarith)
    rw [hph]; simp only [encodeBit, Bool.false_eq_true, ↓reduceIte, ← AddCircle.coe_add]
    congr 1; ring
  · refine phase_valid_sign (r := -(1 : ℝ) / 8 + (e₁ + e₂)) ?_ (by simp; constructor <;> linarith)
    rw [hph]; simp only [encodeBit, Bool.false_eq_true, ↓reduceIte, ← AddCircle.coe_add]
    congr 1; ring
  · refine phase_valid_sign (r := -(1 : ℝ) / 8 + (e₁ + e₂)) ?_ (by simp; constructor <;> linarith)
    rw [hph]; simp only [encodeBit, Bool.false_eq_true, ↓reduceIte, ← AddCircle.coe_add]
    congr 1; ring
  · refine phase_valid_sign (r := (1 : ℝ) / 8 + (e₁ + e₂)) ?_ (by simp; constructor <;> linarith)
    rw [hph]; simp only [encodeBit, ↓reduceIte, ← AddCircle.coe_add]
    congr 1; ring

/-- Correctness of `HomAND` (`main.tex:182-185`): preserves `(1/16)`-validity and computes `&&`. -/
theorem homAND_valid {n : ℕ} {s : TLWESecretKey n} {bs : TLWECiphertext n → TLWECiphertext n}
    (hbs : IsCorrectBootstrap s (1 / 16) bs) {ct₁ ct₂ : TLWECiphertext n} {m₁ m₂ : Bool}
    (h₁ : IsValidTLWE s (1 / 16) ct₁ m₁) (h₂ : IsValidTLWE s (1 / 16) ct₂ m₂) :
    IsValidTLWE s (1 / 16) (homAND bs ct₁ ct₂) (m₁ && m₂) := by
  have ⟨hmem, hsign⟩ := homANDPre_phase_sign h₁ h₂
  simpa [homAND, hsign] using hbs (homANDPre ct₁ ct₂) hmem

/-- Correctness of noiseless `HomNOT`: preserves `B`-validity for any bound `B`. -/
theorem homNOT_valid {n : ℕ} {s : TLWESecretKey n} {B : ℝ} {ct : TLWECiphertext n} {m : Bool}
    (h : IsValidTLWE s B ct m) :
    IsValidTLWE s B (homNOT ct) (!m) := by
  rcases h with ⟨e, he, hph⟩
  refine ⟨-e, by simpa using he, ?_⟩
  simp [homNOT, hph, add_comm]

/-- Correctness of `HomOR`: preserves `(1/16)`-validity and computes `||`. -/
theorem homOR_valid {n : ℕ} {s : TLWESecretKey n} {bs : TLWECiphertext n → TLWECiphertext n}
    (hbs : IsCorrectBootstrap s (1 / 16) bs) {ct₁ ct₂ : TLWECiphertext n} {m₁ m₂ : Bool}
    (h₁ : IsValidTLWE s (1 / 16) ct₁ m₁) (h₂ : IsValidTLWE s (1 / 16) ct₂ m₂) :
    IsValidTLWE s (1 / 16) (homOR bs ct₁ ct₂) (m₁ || m₂) := by
  rcases h₁ with ⟨e₁, he₁, hph₁⟩
  rcases h₂ with ⟨e₂, he₂, hph₂⟩
  rw [abs_lt] at he₁ he₂
  have hph : tlwePhase s (homORPre ct₁ ct₂) =
      (((1 : ℝ) / 8 : ℝ) : Torus) + encodeBit m₁ + encodeBit m₂ + ((e₁ + e₂ : ℝ) : Torus) := by
    simp only [homORPre, tlwePhase_add, tlwePhase_mk_zero_mask, hph₁, hph₂, AddCircle.coe_add]
    abel
  have hps : torusLift (tlwePhase s (homORPre ct₁ ct₂)) ∈
        Set.Ioo (-(1 : ℝ) / 2) 0 ∪ Set.Ioo 0 (1 / 2) ∧
      decide (0 < torusLift (tlwePhase s (homORPre ct₁ ct₂))) = (m₁ || m₂) := by
    cases m₁ <;> cases m₂
    · refine phase_valid_sign (r := -(1 : ℝ) / 8 + (e₁ + e₂)) ?_ (by simp; constructor <;> linarith)
      rw [hph]; simp only [encodeBit, Bool.false_eq_true, ↓reduceIte, ← AddCircle.coe_add]
      congr 1; ring
    · refine phase_valid_sign (r := (1 : ℝ) / 8 + (e₁ + e₂)) ?_ (by simp; constructor <;> linarith)
      rw [hph]; simp only [encodeBit, Bool.false_eq_true, ↓reduceIte, ← AddCircle.coe_add]
      congr 1; ring
    · refine phase_valid_sign (r := (1 : ℝ) / 8 + (e₁ + e₂)) ?_ (by simp; constructor <;> linarith)
      rw [hph]; simp only [encodeBit, Bool.false_eq_true, ↓reduceIte, ← AddCircle.coe_add]
      congr 1; ring
    · refine phase_valid_sign (r := (3 : ℝ) / 8 + (e₁ + e₂)) ?_ (by simp; constructor <;> linarith)
      rw [hph]; simp only [encodeBit, ↓reduceIte, ← AddCircle.coe_add]
      congr 1; ring
  simpa [homOR, hps.2] using hbs (homORPre ct₁ ct₂) hps.1

/-- Correctness of `HomXOR` (`main.tex:185`): preserves `(1/16)`-validity and computes `^^`. -/
theorem homXOR_valid {n : ℕ} {s : TLWESecretKey n} {bs : TLWECiphertext n → TLWECiphertext n}
    (hbs : IsCorrectBootstrap s (1 / 16) bs) {ct₁ ct₂ : TLWECiphertext n} {m₁ m₂ : Bool}
    (h₁ : IsValidTLWE s (1 / 16) ct₁ m₁) (h₂ : IsValidTLWE s (1 / 16) ct₂ m₂) :
    IsValidTLWE s (1 / 16) (homXOR bs ct₁ ct₂) (xor m₁ m₂) := by
  rcases h₁ with ⟨e₁, he₁, hph₁⟩
  rcases h₂ with ⟨e₂, he₂, hph₂⟩
  rw [abs_lt] at he₁ he₂
  have hph : tlwePhase s (homXORPre ct₁ ct₂) =
      (((1 : ℝ) / 4 : ℝ) : Torus) + encodeBit m₁ + encodeBit m₁ + encodeBit m₂ + encodeBit m₂ +
        ((2 * (e₁ + e₂) : ℝ) : Torus) := by
    simp only [homXORPre, tlwePhase_add, tlwePhase_mk_zero_mask, hph₁, hph₂,
      show (2 * (e₁ + e₂) : ℝ) = e₁ + e₂ + (e₁ + e₂) by ring, AddCircle.coe_add]
    abel
  have hps : torusLift (tlwePhase s (homXORPre ct₁ ct₂)) ∈
        Set.Ioo (-(1 : ℝ) / 2) 0 ∪ Set.Ioo 0 (1 / 2) ∧
      decide (0 < torusLift (tlwePhase s (homXORPre ct₁ ct₂))) = xor m₁ m₂ := by
    cases m₁ <;> cases m₂
    · refine phase_valid_sign (r := -(1 : ℝ) / 4 + 2 * (e₁ + e₂)) ?_
        (by simp; constructor <;> linarith)
      rw [hph]; simp only [encodeBit, Bool.false_eq_true, ↓reduceIte, ← AddCircle.coe_add]
      congr 1; ring
    · refine phase_valid_sign (r := (1 : ℝ) / 4 + 2 * (e₁ + e₂)) ?_
        (by simp; constructor <;> linarith)
      rw [hph]; simp only [encodeBit, Bool.false_eq_true, ↓reduceIte, ← AddCircle.coe_add]
      congr 1; ring
    · refine phase_valid_sign (r := (1 : ℝ) / 4 + 2 * (e₁ + e₂)) ?_
        (by simp; constructor <;> linarith)
      rw [hph]; simp only [encodeBit, Bool.false_eq_true, ↓reduceIte, ← AddCircle.coe_add]
      congr 1; ring
    · refine phase_valid_sign (r := -(1 : ℝ) / 4 + 2 * (e₁ + e₂)) ?_
        (by simp; constructor <;> linarith)
      rw [hph]; simp only [encodeBit, ↓reduceIte, ← AddCircle.coe_add]
      have hlhs : ((1 : ℝ) / 4 + 1 / 8 + 1 / 8 + 1 / 8 + 1 / 8 + 2 * (e₁ + e₂) : ℝ) =
          (-(1 : ℝ) / 4 + 2 * (e₁ + e₂)) + 1 := by ring
      rw [hlhs, AddCircle.coe_add_period]
  simpa [homXOR, hps.2] using hbs (homXORPre ct₁ ct₂) hps.1

/-- Correctness of `HomXNOR` (`main.tex:185`): preserves `(1/16)`-validity and computes `==`. -/
theorem homXNOR_valid {n : ℕ} {s : TLWESecretKey n} {bs : TLWECiphertext n → TLWECiphertext n}
    (hbs : IsCorrectBootstrap s (1 / 16) bs) {ct₁ ct₂ : TLWECiphertext n} {m₁ m₂ : Bool}
    (h₁ : IsValidTLWE s (1 / 16) ct₁ m₁) (h₂ : IsValidTLWE s (1 / 16) ct₂ m₂) :
    IsValidTLWE s (1 / 16) (homXNOR bs ct₁ ct₂) (m₁ == m₂) := by
  rcases h₁ with ⟨e₁, he₁, hph₁⟩
  rcases h₂ with ⟨e₂, he₂, hph₂⟩
  rw [abs_lt] at he₁ he₂
  have hph : tlwePhase s (homXNORPre ct₁ ct₂) =
      ((-(1 : ℝ) / 4 : ℝ) : Torus) + encodeBit m₁ + encodeBit m₁ + encodeBit m₂ + encodeBit m₂ +
        ((2 * (e₁ + e₂) : ℝ) : Torus) := by
    simp only [homXNORPre, tlwePhase_add, tlwePhase_mk_zero_mask, hph₁, hph₂,
      show (2 * (e₁ + e₂) : ℝ) = e₁ + e₂ + (e₁ + e₂) by ring, AddCircle.coe_add]
    abel
  have hps : torusLift (tlwePhase s (homXNORPre ct₁ ct₂)) ∈
        Set.Ioo (-(1 : ℝ) / 2) 0 ∪ Set.Ioo 0 (1 / 2) ∧
      decide (0 < torusLift (tlwePhase s (homXNORPre ct₁ ct₂))) = (m₁ == m₂) := by
    cases m₁ <;> cases m₂
    · refine phase_valid_sign (r := (1 : ℝ) / 4 + 2 * (e₁ + e₂)) ?_
        (by simp; constructor <;> linarith)
      rw [hph]; simp only [encodeBit, Bool.false_eq_true, ↓reduceIte, ← AddCircle.coe_add]
      have hlhs : (-(1 : ℝ) / 4 + -(1 : ℝ) / 8 + -(1 : ℝ) / 8 + -(1 : ℝ) / 8 + -(1 : ℝ) / 8 +
          2 * (e₁ + e₂) : ℝ) = ((1 : ℝ) / 4 + 2 * (e₁ + e₂)) - 1 := by ring
      rw [hlhs, AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
    · refine phase_valid_sign (r := -(1 : ℝ) / 4 + 2 * (e₁ + e₂)) ?_
        (by simp; constructor <;> linarith)
      rw [hph]; simp only [encodeBit, Bool.false_eq_true, ↓reduceIte, ← AddCircle.coe_add]
      congr 1; ring
    · refine phase_valid_sign (r := -(1 : ℝ) / 4 + 2 * (e₁ + e₂)) ?_
        (by simp; constructor <;> linarith)
      rw [hph]; simp only [encodeBit, Bool.false_eq_true, ↓reduceIte, ← AddCircle.coe_add]
      congr 1; ring
    · refine phase_valid_sign (r := (1 : ℝ) / 4 + 2 * (e₁ + e₂)) ?_
        (by simp; constructor <;> linarith)
      rw [hph]; simp only [encodeBit, ↓reduceIte, ← AddCircle.coe_add]
      congr 1; ring
  simpa [homXNOR, hps.2] using hbs (homXNORPre ct₁ ct₂) hps.1

/-- Correctness of `HomMUX` (`main.tex:396`): preserves `(1/16)`-validity and evaluates
`if sel then d₁ else d₀`. -/
theorem homMUX_valid {n : ℕ} {s : TLWESecretKey n} {bs : TLWECiphertext n → TLWECiphertext n}
    (hbs : IsCorrectBootstrap s (1 / 16) bs) {ctSel ct₁ ct₀ : TLWECiphertext n}
    {sel d₁ d₀ : Bool} (hsel : IsValidTLWE s (1 / 16) ctSel sel)
    (h₁ : IsValidTLWE s (1 / 16) ct₁ d₁) (h₀ : IsValidTLWE s (1 / 16) ct₀ d₀) :
    IsValidTLWE s (1 / 16) (homMUX bs ctSel ct₁ ct₀) (if sel then d₁ else d₀) := by
  have hcomb := homOR_valid hbs (homAND_valid hbs hsel h₁) (homAND_valid hbs (homNOT_valid hsel) h₀)
  have hbool : ((sel && d₁) || (!sel && d₀)) = if sel then d₁ else d₀ := by
    cases sel <;> cases d₁ <;> cases d₀ <;> rfl
  simpa [homMUX, hbool] using hcomb

/-- An encrypted `l`-bit word represented as `l` TLWE ciphertexts ordered from LSB (`0`) to MSB
(`l - 1`) (`main.tex:130`). -/
abbrev TLWEWord (n l : ℕ) : Type := Fin l → TLWECiphertext n

/-- Bitwise decryption of an encrypted `l`-bit word to a `BitVec l` via
`Cslib.BitString.equivBitVec`. -/
noncomputable def tlweDecryptWord {n l : ℕ} (s : TLWESecretKey n) (ct : TLWEWord n l) : BitVec l :=
  Cslib.BitString.equivBitVec (fun i : Fin l ↦ tlweDecrypt s (ct i))

/-- Bitwise `B`-validity of an encrypted `l`-bit word encrypting `x : BitVec l`. -/
def IsValidTLWEWord {n l : ℕ} (s : TLWESecretKey n) (B : ℝ) (ct : TLWEWord n l)
    (x : BitVec l) : Prop :=
  ∀ i : Fin l, IsValidTLWE s B (ct i) (x.getLsbD i.val)

/-- Extract bit-level validity at position `i` from word-level validity. -/
theorem IsValidTLWEWord.bit {n l : ℕ} {s : TLWESecretKey n} {B : ℝ} {ct : TLWEWord n l}
    {x : BitVec l} (h : IsValidTLWEWord s B ct x) (i : Fin l) :
    IsValidTLWE s B (ct i) (x.getLsbD i.val) :=
  h i

/-- Construct word-level validity from bit-level validity at every position `i : Fin l`. -/
theorem isValidTLWEWord_of_bits {n l : ℕ} {s : TLWESecretKey n} {B : ℝ} {ct : TLWEWord n l}
    {x : BitVec l} (h : ∀ i : Fin l, IsValidTLWE s B (ct i) (x.getLsbD i.val)) :
    IsValidTLWEWord s B ct x :=
  h

/-- Monotonicity of word-level validity in the noise bound `B`. -/
theorem IsValidTLWEWord.mono {n l : ℕ} {s : TLWESecretKey n} {B₁ B₂ : ℝ} {ct : TLWEWord n l}
    {x : BitVec l} (h : IsValidTLWEWord s B₁ ct x) (hB : B₁ ≤ B₂) :
    IsValidTLWEWord s B₂ ct x :=
  fun i ↦ (h i).mono hB

/-- Trivial noiseless encryption of a `BitVec l`. -/
noncomputable def tlweTrivialWord {n l : ℕ} (x : BitVec l) : TLWEWord n l :=
  fun i ↦ tlweTrivial (x.getLsbD i.val)

/-- Trivial word encryption is `B`-valid for any `0 < B`. -/
theorem isValidTLWEWord_trivial {n l : ℕ} (s : TLWESecretKey n) (x : BitVec l) {B : ℝ}
    (hB : 0 < B) :
    IsValidTLWEWord s B (tlweTrivialWord x) x :=
  fun i ↦ isValidTLWE_trivial s (x.getLsbD i.val) hB

/-- Any `(1/16)`-valid encrypted word decrypts to its exact `BitVec l` plaintext. -/
theorem tlweDecryptWord_eq_of_isValid {n l : ℕ} {s : TLWESecretKey n} {ct : TLWEWord n l}
    {x : BitVec l} (h : IsValidTLWEWord s (1 / 16) ct x) :
    tlweDecryptWord s ct = x := by
  unfold tlweDecryptWord
  have hfun : (fun i : Fin l ↦ tlweDecrypt s (ct i)) = fun i : Fin l ↦ x.getLsbD i.val := by
    funext i
    exact tlweDecrypt_eq_of_isValid_sixteenth (h i)
  rw [hfun, Cslib.BitString.equivBitVec_getLsbD]

/-- Non-degenerate concrete witness proving that `IsCorrectBootstrap s (1/16)` and
`IsValidTLWE s (1/16)` are jointly inhabited with dimension `n = 2`, nonzero secret key `s`,
nonzero masking vector `a`, and nonzero bounded noise `e = 1/32`. -/
theorem nondegenerate_bootstrap_witness :
    ∃ (s : TLWESecretKey 2) (a : Fin 2 → Torus) (bs : TLWECiphertext 2 → TLWECiphertext 2),
      s ≠ (fun _ ↦ false) ∧ a ≠ 0 ∧ IsCorrectBootstrap s (1 / 16) bs ∧
        ∀ m : Bool, IsValidTLWE s (1 / 16) (tlweEncryptWith s a m (1 / 32)) m := by
  let s : TLWESecretKey 2 := fun i ↦ decide (i.val = 0)
  let a : Fin 2 → Torus := fun _ ↦ (((1 : ℝ) / 3 : ℝ) : Torus)
  let bs : TLWECiphertext 2 → TLWECiphertext 2 :=
    fun ct ↦ tlweEncryptWith s a (decide (0 < torusLift (tlwePhase s ct))) (1 / 32)
  have he : |(1 : ℝ) / 32| < 1 / 16 := by norm_num
  refine ⟨s, a, bs, ?_, ?_, ?_, ?_⟩
  · intro hs
    have h0 := congrFun hs ⟨0, by decide⟩
    simp [s] at h0
  · intro ha
    have h0 := congrFun ha ⟨0, by decide⟩
    have hne : (((1 : ℝ) / 3 : ℝ) : Torus) ≠ 0 := by
      rw [ne_eq, AddCircle.coe_eq_zero_iff]
      rintro ⟨k, hk⟩
      have hk' : (k : ℝ) = 1 / 3 := by simpa using hk
      have hlt : (0 : ℝ) < (k : ℝ) := by linarith
      have hgt : (k : ℝ) < 1 := by linarith
      have hk0 : (0 : ℤ) < k := by exact_mod_cast hlt
      have hk1 : k < (1 : ℤ) := by exact_mod_cast hgt
      omega
    exact hne h0
  · intro ct _
    exact isValidTLWE_encryptWith s a (decide (0 < torusLift (tlwePhase s ct))) he
  · intro m
    exact isValidTLWE_encryptWith s a m he

end Papers.arxiv_2506_12761
