module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordan Frery, Roman Bredehoft, Jakub
   Klemsa, Arthur Meyre, Andrei Stoian, "Private LoRA Fine-tuning of Open-Source LLMs with
   Homomorphic Encryption", arXiv:2505.07329, https://arxiv.org/abs/2505.07329. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.LWE.Trapdoor.Gadget
public import CslibFrontier.Foundations.Algebra.Negacyclic
public import CslibFrontier.Foundations.Data.ZMod.ModulusSwitch
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# RLWE and LWE Homomorphic Encryption Primitives

Formalizes Section 3 (`Preliminaries`, `main.tex:105-145`) of arXiv:2505.07329:
* RLWE ciphertexts over the negacyclic ring `R_q = ℤ_q[X]/(X^N + 1)` represented via
  `Cslib.Negacyclic (ZMod q) N` (`main.tex:110`);
* LWE ciphertexts over `ℤ_q^n × ℤ_q` (`main.tex:112`);
* `sampleExtract` (`main.tex:119-128`), proved exact via `Cslib.rotMatrix`;
* `keySwitch` (`main.tex:130-138`), proved for general gadget decompositions and specialized to
  power-of-two moduli via `Cslib.Crypto.LWE.Trapdoor.scalarDecomp`;
* Homomorphic addition, cleartext polynomial multiplication, and negacyclic rotation `rotate`
  (`main.tex:141-142`);
* Coefficientwise `modulusSwitch` via `ZMod.modulusSwitch` (`main.tex:140`), with exact
  phase-drift error bounds and nearest-integer plaintext/MSB decoding correctness.
-/

public section

namespace Papers.arxiv_2505_07329

open scoped Matrix

/-! ### Helper Casts and Negacyclic Generator -/

/-- Coefficientwise cast of an integer negacyclic polynomial into `Cslib.Negacyclic (ZMod q) N`. -/
def negacyclicIntCast (q N : ℕ) (p : Cslib.Negacyclic ℤ N) : Cslib.Negacyclic (ZMod q) N :=
  Cslib.Negacyclic.ofCoeffs (fun i => (p.coeffs i : ZMod q))

/-- Coefficient extraction of `negacyclicIntCast`. -/
@[simp] theorem coeffs_negacyclicIntCast (q N : ℕ) (p : Cslib.Negacyclic ℤ N) (i : Fin N) :
    (negacyclicIntCast q N p).coeffs i = (p.coeffs i : ZMod q) := by
  rfl

/-- `negacyclicIntCast` preserves zero. -/
@[simp] theorem negacyclicIntCast_zero (q N : ℕ) :
    negacyclicIntCast q N 0 = 0 := by
  ext i
  simp

/-- `negacyclicIntCast` preserves addition. -/
@[simp] theorem negacyclicIntCast_add (q N : ℕ) (a b : Cslib.Negacyclic ℤ N) :
    negacyclicIntCast q N (a + b) = negacyclicIntCast q N a + negacyclicIntCast q N b := by
  ext i
  simp

/-- `negacyclicIntCast` preserves subtraction. -/
@[simp] theorem negacyclicIntCast_sub (q N : ℕ) (a b : Cslib.Negacyclic ℤ N) :
    negacyclicIntCast q N (a - b) = negacyclicIntCast q N a - negacyclicIntCast q N b := by
  ext i
  simp

/-- `negacyclicIntCast` preserves integer scalar multiplication. -/
theorem negacyclicIntCast_smul (q N : ℕ) (c : ℤ) (a : Cslib.Negacyclic ℤ N) :
    negacyclicIntCast q N (c • a) = (c : ZMod q) • negacyclicIntCast q N a := by
  ext i
  simp only [coeffs_negacyclicIntCast, Cslib.Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul,
    Int.cast_mul]

/-- `negacyclicIntCast` preserves negacyclic multiplication. -/
@[simp] theorem negacyclicIntCast_mul (q N : ℕ) (a b : Cslib.Negacyclic ℤ N) :
    negacyclicIntCast q N (a * b) = negacyclicIntCast q N a * negacyclicIntCast q N b := by
  ext i
  simp only [coeffs_negacyclicIntCast, Cslib.Negacyclic.coeffs_mul]
  have h := congrFun (Cslib.map_negacyclicMul (Int.castRingHom (ZMod q)) a.coeffs b.coeffs) i
  have hcast : ∀ p : Cslib.Negacyclic ℤ N, (negacyclicIntCast q N p).coeffs =
      fun j => (p.coeffs j : ZMod q) := fun _ => rfl
  rw [hcast, hcast]
  simpa [Function.comp_def] using h

/-- `negacyclicIntCast` preserves finite sums. -/
theorem negacyclicIntCast_sum {ι : Type*} (q N : ℕ) (s : Finset ι)
    (f : ι → Cslib.Negacyclic ℤ N) :
    negacyclicIntCast q N (∑ j ∈ s, f j) = ∑ j ∈ s, negacyclicIntCast q N (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- The indeterminate `X` in the negacyclic ring `R[X] / (X^N + 1)` (`main.tex:142`).
For `N ≥ 2`, `X` has coefficient `1` at degree `1`; for `N = 1`, `X = -1`; for `N = 0`, `X = 0`. -/
def negacyclicX (R : Type*) [Ring R] (N : ℕ) : Cslib.Negacyclic R N :=
  if 1 < N then
    Cslib.Negacyclic.ofCoeffs (fun i => if i.val = 1 then 1 else 0)
  else if N = 1 then
    -1
  else
    0

/-- Multiplying by `negacyclicX` rotates coefficients upward by one index with a negacyclic sign
flip on wrap-around (`main.tex:142`). -/
theorem coeffs_mul_negacyclicX {R : Type*} [CommRing R] {N : ℕ} (hN : 0 < N)
    (f : Cslib.Negacyclic R N) (i : Fin N) :
    (f * negacyclicX R N).coeffs i =
      if i.val = 0 then
        -f.coeffs ⟨N - 1, by omega⟩
      else
        f.coeffs ⟨i.val - 1, by omega⟩ := by
  by_cases h1 : 1 < N
  · have hX : negacyclicX R N =
        Cslib.Negacyclic.ofCoeffs (fun j => if j.val = 1 then 1 else 0) := by
      simp [negacyclicX, h1]
    rw [hX, Cslib.Negacyclic.coeffs_mul, Cslib.negacyclicMul, Matrix.mulVec, dotProduct]
    simp only [Cslib.rotMatrix, Matrix.of_apply]
    have hsum :
        (∑ j : Fin N,
            (if h : j.val ≤ i.val then f.coeffs ⟨i.val - j.val, by omega⟩
              else -f.coeffs ⟨N + i.val - j.val, by omega⟩) *
            (if j.val = 1 then (1 : R) else 0)) =
          if h : (1 : ℕ) ≤ i.val then f.coeffs ⟨i.val - 1, by omega⟩
          else -f.coeffs ⟨N + i.val - 1, by omega⟩ := by
      rw [Finset.sum_eq_single ⟨1, h1⟩]
      · simp
      · intro j _ hj
        have hne : j.val ≠ 1 := fun h => hj (Fin.ext h)
        simp [hne]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    rw [hsum]
    by_cases hi0 : i.val = 0
    · simp only [hi0, show ¬((1 : ℕ) ≤ 0) by omega, ↓reduceDIte, ↓reduceIte]
      rfl
    · have hle : (1 : ℕ) ≤ i.val := by omega
      simp only [hle, ↓reduceDIte, hi0, ↓reduceIte]
  · have hNeq : N = 1 := by omega
    subst hNeq
    have hi0 : i.val = 0 := by omega
    have hX : negacyclicX R 1 = -1 := by simp [negacyclicX]
    rw [hX, mul_neg_one, Cslib.Negacyclic.coeffs_neg]
    simp only [Pi.neg_apply, hi0, ↓reduceIte]
    congr 2
    ext
    dsimp
    omega

/-- For `k < N`, the `k`-th power of `negacyclicX` is the indicator vector at degree `k`. -/
theorem coeffs_negacyclicX_pow_of_lt {R : Type*} [CommRing R] {N : ℕ} :
    ∀ {k : ℕ}, k < N → ∀ i : Fin N,
      ((negacyclicX R N) ^ k).coeffs i = if i.val = k then 1 else 0
  | 0, _, i => by
    simp [Cslib.Negacyclic.coeffs_one]
  | k + 1, hk, i => by
    rw [pow_succ, coeffs_mul_negacyclicX (by omega)]
    have ih := coeffs_negacyclicX_pow_of_lt (R := R) (N := N) (k := k) (by omega)
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceIte, ih]
      have hne1 : ¬((⟨N - 1, by omega⟩ : Fin N).val = k) := by dsimp; omega
      simp [hne1]
    · simp only [h0, ↓reduceIte, ih]
      have heq : (⟨i.val - 1, by omega⟩ : Fin N).val = k ↔ i.val = k + 1 := by
        dsimp; omega
      simp [heq]

/-- In `R[X]/(X^N + 1)` with `0 < N`, `X^N = -1` (`main.tex:142`). -/
theorem negacyclicX_pow_self {R : Type*} [CommRing R] {N : ℕ} (hN : 0 < N) :
    (negacyclicX R N) ^ N = -1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  ext i
  rw [pow_succ, coeffs_mul_negacyclicX (Nat.succ_pos m), Cslib.Negacyclic.coeffs_neg,
    Pi.neg_apply, Cslib.Negacyclic.coeffs_one]
  have ih := coeffs_negacyclicX_pow_of_lt (R := R) (N := m.succ) (Nat.lt_succ_self m)
  by_cases h0 : i.val = 0
  · simp only [h0, ↓reduceIte, ih]
    simp
  · simp only [h0, ↓reduceIte, ih]
    have h2 : ¬((⟨i.val - 1, by omega⟩ : Fin m.succ).val = m) := by dsimp; omega
    simp [h2]

/-- Multiplying a constant polynomial `algebraMap c` by `X^k` for `k < N` places `c` in
coefficient `k` and `0` elsewhere. -/
theorem coeffs_algebraMap_mul_negacyclicX_pow {R : Type*} [CommRing R] {N k : ℕ} (hk : k < N)
    (c : R) (i : Fin N) :
    (algebraMap R (Cslib.Negacyclic R N) c * (negacyclicX R N) ^ k).coeffs i =
      if i.val = k then c else 0 := by
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Cslib.Negacyclic.coeffs_smul,
    Pi.smul_apply, coeffs_negacyclicX_pow_of_lt hk]
  split_ifs <;> simp

/-! ### RLWE Ciphertexts -/

/-- An RLWE ciphertext `(A, B) ∈ R_q × R_q` where `R_q = ℤ_q[X]/(X^N + 1)` (`main.tex:110`). -/
@[ext] structure RLWECiphertext (q N : ℕ) where
  /-- The random mask polynomial `A ∈ R_q`. -/
  mask : Cslib.Negacyclic (ZMod q) N
  /-- The ciphertext body `B = A · S + E + Δ M ∈ R_q`. -/
  body : Cslib.Negacyclic (ZMod q) N

namespace RLWECiphertext

variable {q N : ℕ}

instance : Zero (RLWECiphertext q N) := ⟨⟨0, 0⟩⟩
instance : Add (RLWECiphertext q N) := ⟨fun c₁ c₂ => ⟨c₁.mask + c₂.mask, c₁.body + c₂.body⟩⟩
instance : Neg (RLWECiphertext q N) := ⟨fun c => ⟨-c.mask, -c.body⟩⟩
instance : Sub (RLWECiphertext q N) := ⟨fun c₁ c₂ => ⟨c₁.mask - c₂.mask, c₁.body - c₂.body⟩⟩
instance : SMul (ZMod q) (RLWECiphertext q N) := ⟨fun r c => ⟨r • c.mask, r • c.body⟩⟩

@[simp] theorem zero_mask : (0 : RLWECiphertext q N).mask = 0 := by rfl
@[simp] theorem zero_body : (0 : RLWECiphertext q N).body = 0 := by rfl
@[simp] theorem add_mask (c₁ c₂ : RLWECiphertext q N) : (c₁ + c₂).mask = c₁.mask + c₂.mask := by
  rfl
@[simp] theorem add_body (c₁ c₂ : RLWECiphertext q N) : (c₁ + c₂).body = c₁.body + c₂.body := by
  rfl
@[simp] theorem neg_mask (c : RLWECiphertext q N) : (-c).mask = -c.mask := by rfl
@[simp] theorem neg_body (c : RLWECiphertext q N) : (-c).body = -c.body := by rfl
@[simp] theorem sub_mask (c₁ c₂ : RLWECiphertext q N) : (c₁ - c₂).mask = c₁.mask - c₂.mask := by
  rfl
@[simp] theorem sub_body (c₁ c₂ : RLWECiphertext q N) : (c₁ - c₂).body = c₁.body - c₂.body := by
  rfl
@[simp] theorem smul_mask (r : ZMod q) (c : RLWECiphertext q N) :
    (r • c).mask = r • c.mask := by rfl
@[simp] theorem smul_body (r : ZMod q) (c : RLWECiphertext q N) :
    (r • c).body = r • c.body := by rfl

instance : AddCommGroup (RLWECiphertext q N) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  add_comm a b := by ext <;> simp [add_comm]

instance : Module (ZMod q) (RLWECiphertext q N) where
  one_smul a := by ext <;> simp
  mul_smul r s a := by ext <;> simp [mul_smul]
  smul_zero r := by ext <;> simp
  smul_add r a b := by ext <;> simp [smul_add]
  add_smul r s a := by ext <;> simp [add_smul]
  zero_smul a := by ext <;> simp

/-- Mask of a finite sum of RLWE ciphertexts. -/
theorem sum_mask {ι : Type*} (s : Finset ι) (f : ι → RLWECiphertext q N) :
    (∑ i ∈ s, f i).mask = ∑ i ∈ s, (f i).mask := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Body of a finite sum of RLWE ciphertexts. -/
theorem sum_body {ι : Type*} (s : Finset ι) (f : ι → RLWECiphertext q N) :
    (∑ i ∈ s, f i).body = ∑ i ∈ s, (f i).body := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- The decryption phase `B - A · S` of an RLWE ciphertext under secret key `S`
(`main.tex:110`). -/
def phase (S : Cslib.Negacyclic (ZMod q) N) (ct : RLWECiphertext q N) :
    Cslib.Negacyclic (ZMod q) N :=
  ct.body - ct.mask * S

/-- RLWE encryption `(A, A · S + E + Δ • M)` under secret key `S`, mask `A`, noise `E`, and
scaling factor `Δ` (`main.tex:110`). -/
def encrypt (S A E : Cslib.Negacyclic (ZMod q) N) (Δ : ZMod q)
    (M : Cslib.Negacyclic (ZMod q) N) : RLWECiphertext q N :=
  ⟨A, A * S + E + Δ • M⟩

/-- Trivial (noiseless, zero-mask) RLWE encryption `(0, b)` (`main.tex:136-138`). -/
def trivial (b : Cslib.Negacyclic (ZMod q) N) : RLWECiphertext q N :=
  ⟨0, b⟩

/-- Homomorphic multiplication of an RLWE ciphertext by a cleartext polynomial `P ∈ R_q`
(`main.tex:141`). -/
def cleartextMul (ct : RLWECiphertext q N) (P : Cslib.Negacyclic (ZMod q) N) :
    RLWECiphertext q N :=
  ⟨ct.mask * P, ct.body * P⟩

/-- Negacyclic homomorphic rotation of an RLWE ciphertext by `k` slots, i.e., multiplication by
`X^k` in `R_q` (`main.tex:142`). -/
def rotate (ct : RLWECiphertext q N) (k : ℕ) : RLWECiphertext q N :=
  ct.cleartextMul ((negacyclicX (ZMod q) N) ^ k)

/-- Coefficientwise modulus switching of an RLWE ciphertext from modulus `q` to `qOut` using
`ZMod.modulusSwitch` (`main.tex:140, 238, 242`). -/
def modulusSwitch (qOut : ℕ) (ct : RLWECiphertext q N) : RLWECiphertext qOut N :=
  ⟨Cslib.Negacyclic.ofCoeffs (fun i => ZMod.modulusSwitch qOut (ct.mask.coeffs i)),
   Cslib.Negacyclic.ofCoeffs (fun i => ZMod.modulusSwitch qOut (ct.body.coeffs i))⟩

@[simp] theorem encrypt_mask (S A E : Cslib.Negacyclic (ZMod q) N) (Δ : ZMod q)
    (M : Cslib.Negacyclic (ZMod q) N) : (encrypt S A E Δ M).mask = A := by rfl

@[simp] theorem encrypt_body (S A E : Cslib.Negacyclic (ZMod q) N) (Δ : ZMod q)
    (M : Cslib.Negacyclic (ZMod q) N) : (encrypt S A E Δ M).body = A * S + E + Δ • M := by rfl

@[simp] theorem trivial_mask (b : Cslib.Negacyclic (ZMod q) N) : (trivial b).mask = 0 := by rfl

@[simp] theorem trivial_body (b : Cslib.Negacyclic (ZMod q) N) : (trivial b).body = b := by rfl

@[simp] theorem cleartextMul_mask (ct : RLWECiphertext q N) (P : Cslib.Negacyclic (ZMod q) N) :
    (ct.cleartextMul P).mask = ct.mask * P := by rfl

@[simp] theorem cleartextMul_body (ct : RLWECiphertext q N) (P : Cslib.Negacyclic (ZMod q) N) :
    (ct.cleartextMul P).body = ct.body * P := by rfl

/-- The phase of a fresh RLWE encryption equals `E + Δ • M` (`main.tex:110`). -/
@[simp] theorem phase_encrypt (S A E : Cslib.Negacyclic (ZMod q) N) (Δ : ZMod q)
    (M : Cslib.Negacyclic (ZMod q) N) :
    (encrypt S A E Δ M).phase S = E + Δ • M := by
  simp only [phase, encrypt_body, encrypt_mask]
  abel

/-- The phase of a trivial ciphertext `(0, b)` is `b`. -/
@[simp] theorem phase_trivial (S b : Cslib.Negacyclic (ZMod q) N) :
    (trivial b).phase S = b := by
  simp [phase, trivial]

/-- The phase of the zero ciphertext is `0`. -/
@[simp] theorem phase_zero (S : Cslib.Negacyclic (ZMod q) N) :
    (0 : RLWECiphertext q N).phase S = 0 := by
  simp [phase]

/-- Homomorphic addition is additive on decryption phases (`main.tex:141`). -/
@[simp] theorem phase_add (S : Cslib.Negacyclic (ZMod q) N) (c₁ c₂ : RLWECiphertext q N) :
    (c₁ + c₂).phase S = c₁.phase S + c₂.phase S := by
  simp only [phase, add_body, add_mask]
  ring

/-- Homomorphic subtraction is subtractive on decryption phases. -/
@[simp] theorem phase_sub (S : Cslib.Negacyclic (ZMod q) N) (c₁ c₂ : RLWECiphertext q N) :
    (c₁ - c₂).phase S = c₁.phase S - c₂.phase S := by
  simp only [phase, sub_body, sub_mask]
  ring

/-- Homomorphic negation negates the decryption phase. -/
@[simp] theorem phase_neg (S : Cslib.Negacyclic (ZMod q) N) (c : RLWECiphertext q N) :
    (-c).phase S = -c.phase S := by
  simp only [phase, neg_body, neg_mask]
  ring

/-- Scalar multiplication scales the decryption phase. -/
@[simp] theorem phase_smul (S : Cslib.Negacyclic (ZMod q) N) (r : ZMod q)
    (c : RLWECiphertext q N) :
    (r • c).phase S = r • c.phase S := by
  simp only [phase, smul_body, smul_mask, smul_sub, smul_mul_assoc]

/-- Finite sums of RLWE ciphertexts sum their decryption phases. -/
theorem phase_sum {ι : Type*} (S : Cslib.Negacyclic (ZMod q) N) (s : Finset ι)
    (f : ι → RLWECiphertext q N) :
    (∑ i ∈ s, f i).phase S = ∑ i ∈ s, (f i).phase S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Homomorphic cleartext polynomial multiplication multiplies the decryption phase by `P`
(`main.tex:141`). -/
@[simp] theorem phase_cleartextMul (S : Cslib.Negacyclic (ZMod q) N) (ct : RLWECiphertext q N)
    (P : Cslib.Negacyclic (ZMod q) N) :
    (ct.cleartextMul P).phase S = ct.phase S * P := by
  simp only [phase, cleartextMul_body, cleartextMul_mask]
  ring

/-- Homomorphic rotation multiplies the decryption phase by `X^k` (`main.tex:142`). -/
@[simp] theorem phase_rotate (S : Cslib.Negacyclic (ZMod q) N) (ct : RLWECiphertext q N)
    (k : ℕ) :
    (ct.rotate k).phase S = ct.phase S * (negacyclicX (ZMod q) N) ^ k :=
  phase_cleartextMul S ct _

/-- Rotating by `N` negates the ciphertext (negacyclic wrap-around, `main.tex:142`). -/
theorem rotate_self {N : ℕ} (hN : 0 < N) (ct : RLWECiphertext q N) :
    ct.rotate N = -ct := by
  ext i <;> simp [rotate, cleartextMul, negacyclicX_pow_self hN]

end RLWECiphertext

/-! ### LWE Ciphertexts -/

/-- An LWE ciphertext `(a, b) ∈ ℤ_q^n × ℤ_q` (`main.tex:112`). -/
@[ext] structure LWECiphertext (q n : ℕ) where
  /-- The LWE mask vector `a ∈ ℤ_q^n`. -/
  mask : Fin n → ZMod q
  /-- The LWE body `b = ⟨a, s⟩ + e + Δ m ∈ ℤ_q`. -/
  body : ZMod q

namespace LWECiphertext

variable {q n : ℕ}

instance : Zero (LWECiphertext q n) := ⟨⟨0, 0⟩⟩
instance : Add (LWECiphertext q n) := ⟨fun c₁ c₂ => ⟨c₁.mask + c₂.mask, c₁.body + c₂.body⟩⟩
instance : Neg (LWECiphertext q n) := ⟨fun c => ⟨-c.mask, -c.body⟩⟩
instance : Sub (LWECiphertext q n) := ⟨fun c₁ c₂ => ⟨c₁.mask - c₂.mask, c₁.body - c₂.body⟩⟩

@[simp] theorem zero_mask : (0 : LWECiphertext q n).mask = 0 := by rfl
@[simp] theorem zero_body : (0 : LWECiphertext q n).body = 0 := by rfl
@[simp] theorem add_mask (c₁ c₂ : LWECiphertext q n) : (c₁ + c₂).mask = c₁.mask + c₂.mask := by
  rfl
@[simp] theorem add_body (c₁ c₂ : LWECiphertext q n) : (c₁ + c₂).body = c₁.body + c₂.body := by
  rfl
@[simp] theorem neg_mask (c : LWECiphertext q n) : (-c).mask = -c.mask := by rfl
@[simp] theorem neg_body (c : LWECiphertext q n) : (-c).body = -c.body := by rfl
@[simp] theorem sub_mask (c₁ c₂ : LWECiphertext q n) : (c₁ - c₂).mask = c₁.mask - c₂.mask := by
  rfl
@[simp] theorem sub_body (c₁ c₂ : LWECiphertext q n) : (c₁ - c₂).body = c₁.body - c₂.body := by
  rfl

instance : AddCommGroup (LWECiphertext q n) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  add_comm a b := by ext <;> simp [add_comm]

/-- The LWE decryption phase `b - ⟨a, s⟩` (`main.tex:112`). -/
def phase (s : Fin n → ZMod q) (ct : LWECiphertext q n) : ZMod q :=
  ct.body - ct.mask ⬝ᵥ s

/-- LWE encryption `(a, ⟨a, s⟩ + e + Δ m)` (`main.tex:112`). -/
def encrypt (s a : Fin n → ZMod q) (e Δ m : ZMod q) : LWECiphertext q n :=
  ⟨a, a ⬝ᵥ s + e + Δ * m⟩

/-- The phase of a fresh LWE encryption equals `e + Δ m` (`main.tex:112`). -/
@[simp] theorem phase_encrypt (s a : Fin n → ZMod q) (e Δ m : ZMod q) :
    (encrypt s a e Δ m).phase s = e + Δ * m := by
  simp only [phase, encrypt]
  abel

@[simp] theorem phase_zero (s : Fin n → ZMod q) :
    (0 : LWECiphertext q n).phase s = 0 := by
  simp [phase]

/-- Under the zero secret key, the LWE decryption phase equals the body. -/
@[simp] theorem phase_zero_key (ct : LWECiphertext q n) :
    ct.phase 0 = ct.body := by
  simp [phase]

@[simp] theorem phase_add (s : Fin n → ZMod q) (c₁ c₂ : LWECiphertext q n) :
    (c₁ + c₂).phase s = c₁.phase s + c₂.phase s := by
  simp only [phase, add_body, add_mask, add_dotProduct]
  ring

@[simp] theorem phase_sub (s : Fin n → ZMod q) (c₁ c₂ : LWECiphertext q n) :
    (c₁ - c₂).phase s = c₁.phase s - c₂.phase s := by
  simp only [phase, sub_body, sub_mask, sub_dotProduct]
  ring

/-- Finite sums of LWE ciphertexts sum their decryption phases. -/
theorem phase_sum {ι : Type*} (s : Fin n → ZMod q) (t : Finset ι)
    (f : ι → LWECiphertext q n) :
    (∑ i ∈ t, f i).phase s = ∑ i ∈ t, (f i).phase s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, ih]

end LWECiphertext

/-! ### SampleExtract (Section 3.2, `main.tex:119-128`) -/

/-- `SampleExtract(RLWE_S(M)_{A,B}, h)` (`main.tex:120-127`): extracts an LWE ciphertext
encrypting the `h`-th coefficient `M_h` under the coefficient vector `S.coeffs`. -/
def sampleExtract {q N : ℕ} (ct : RLWECiphertext q N) (h : Fin N) : LWECiphertext q N where
  mask := fun i =>
    if hi : i.val ≤ h.val then
      ct.mask.coeffs ⟨h.val - i.val, by omega⟩
    else
      -ct.mask.coeffs ⟨N + h.val - i.val, by omega⟩
  body := ct.body.coeffs h

/-- The mask of `sampleExtract ct h` is row `h` of `Cslib.rotMatrix ct.mask.coeffs`. -/
theorem sampleExtract_mask_eq_rotMatrix {q N : ℕ} (ct : RLWECiphertext q N) (h : Fin N) :
    (sampleExtract ct h).mask = Cslib.rotMatrix ct.mask.coeffs h := by
  rfl

/-- Exact phase correctness of `SampleExtract` (`main.tex:119-128`): the extracted LWE phase under
`S.coeffs` equals the `h`-th coefficient of the RLWE phase under `S`. -/
theorem sampleExtract_phase {q N : ℕ} (S : Cslib.Negacyclic (ZMod q) N)
    (ct : RLWECiphertext q N) (h : Fin N) :
    (sampleExtract ct h).phase S.coeffs = (ct.phase S).coeffs h := by
  have hmul : (sampleExtract ct h).mask ⬝ᵥ S.coeffs = (ct.mask * S).coeffs h := by
    rw [sampleExtract_mask_eq_rotMatrix, Cslib.Negacyclic.coeffs_mul, ← Cslib.rotMatrix_mulVec]
    rfl
  simp only [LWECiphertext.phase, RLWECiphertext.phase, Cslib.Negacyclic.coeffs_sub,
    Pi.sub_apply, hmul]
  rfl

/-- Applied to a fresh RLWE encryption of `M` with noise `E`, `sampleExtract` yields an LWE
ciphertext with phase `E_h + Δ · M_h` (`main.tex:119-128`). -/
theorem sampleExtract_encrypt_phase {q N : ℕ} (S A E : Cslib.Negacyclic (ZMod q) N)
    (Δ : ZMod q) (M : Cslib.Negacyclic (ZMod q) N) (h : Fin N) :
    (sampleExtract (RLWECiphertext.encrypt S A E Δ M) h).phase S.coeffs =
      E.coeffs h + Δ * M.coeffs h := by
  rw [sampleExtract_phase, RLWECiphertext.phase_encrypt]
  simp

/-! ### KeySwitching (Section 3.2, `main.tex:130-138`) -/

/-- A key-switching key (`KSK`) mapping an LWE secret key of dimension `n` to an RLWE key of
degree `N`, with `l` gadget decomposition levels (`main.tex:130-138`). -/
@[ext] structure KeySwitchKey (q n N l : ℕ) where
  /-- `entry i t` encrypts `g_t · s_i` as a constant polynomial under the target RLWE key `S'`. -/
  entry : Fin n → Fin l → RLWECiphertext q N

/-- `KeySwitching(LWE_s(m)_{a,b}, KSK)` (`main.tex:131-137`):
`(A', B') = (0, b) - ∑_{i=0}^{n-1} ∑_{t=0}^{l-1} Decomp(a_i)_t · KSK_{i,t}`. -/
def keySwitch {q n N l : ℕ} (decomp : ZMod q → Fin l → ℤ)
    (ct : LWECiphertext q n) (ksk : KeySwitchKey q n N l) : RLWECiphertext q N :=
  RLWECiphertext.trivial (algebraMap (ZMod q) (Cslib.Negacyclic (ZMod q) N) ct.body) -
    ∑ i : Fin n, ∑ t : Fin l, ((decomp (ct.mask i) t : ZMod q) • ksk.entry i t)

/-- Mask component of `keySwitch` (`main.tex:136`). -/
@[simp] theorem keySwitch_mask {q n N l : ℕ} (decomp : ZMod q → Fin l → ℤ)
    (ct : LWECiphertext q n) (ksk : KeySwitchKey q n N l) :
    (keySwitch decomp ct ksk).mask =
      0 - ∑ i : Fin n, ∑ t : Fin l, (decomp (ct.mask i) t : ZMod q) • (ksk.entry i t).mask := by
  simp only [keySwitch, RLWECiphertext.sub_mask, RLWECiphertext.trivial_mask,
    RLWECiphertext.sum_mask, RLWECiphertext.smul_mask]

/-- Body component of `keySwitch` (`main.tex:136`). -/
@[simp] theorem keySwitch_body {q n N l : ℕ} (decomp : ZMod q → Fin l → ℤ)
    (ct : LWECiphertext q n) (ksk : KeySwitchKey q n N l) :
    (keySwitch decomp ct ksk).body =
      algebraMap (ZMod q) (Cslib.Negacyclic (ZMod q) N) ct.body -
        ∑ i : Fin n, ∑ t : Fin l, (decomp (ct.mask i) t : ZMod q) • (ksk.entry i t).body := by
  simp only [keySwitch, RLWECiphertext.sub_body, RLWECiphertext.trivial_body,
    RLWECiphertext.sum_body, RLWECiphertext.smul_body]

/-- Exact phase and noise equation for `KeySwitching` (`main.tex:130-138`):
for any gadget decomposition `decomp` with gadget vector `g` satisfying
`∑ t, decomp(u)_t · g_t = u`, and any `ksk` encrypting `g_t · s_i` with noise `noiseKSK i t`,
the resulting RLWE phase under `S'` equals the constant polynomial `ct.phase s` minus the
accumulated key-switching noise. -/
theorem keySwitch_phase {q n N l : ℕ}
    (decomp : ZMod q → Fin l → ℤ) (g : Fin l → ZMod q)
    (hdecomp : ∀ u : ZMod q, ∑ t : Fin l, (decomp u t : ZMod q) * g t = u)
    (s : Fin n → ZMod q) (S' : Cslib.Negacyclic (ZMod q) N)
    (ct : LWECiphertext q n) (ksk : KeySwitchKey q n N l)
    (noiseKSK : Fin n → Fin l → Cslib.Negacyclic (ZMod q) N)
    (hksk : ∀ i t, (ksk.entry i t).phase S' =
      noiseKSK i t + algebraMap (ZMod q) (Cslib.Negacyclic (ZMod q) N) (g t * s i)) :
    (keySwitch decomp ct ksk).phase S' =
      algebraMap (ZMod q) (Cslib.Negacyclic (ZMod q) N) (ct.phase s) -
        ∑ i : Fin n, ∑ t : Fin l, (decomp (ct.mask i) t : ZMod q) • noiseKSK i t := by
  have hsum :
      (∑ i : Fin n, ∑ t : Fin l,
          ((decomp (ct.mask i) t : ZMod q) • ksk.entry i t)).phase S' =
        (∑ i : Fin n, ∑ t : Fin l, (decomp (ct.mask i) t : ZMod q) • noiseKSK i t) +
          algebraMap (ZMod q) (Cslib.Negacyclic (ZMod q) N) (ct.mask ⬝ᵥ s) := by
    rw [RLWECiphertext.phase_sum]
    simp_rw [RLWECiphertext.phase_sum, RLWECiphertext.phase_smul, hksk, smul_add,
      Finset.sum_add_distrib]
    congr 1
    rw [dotProduct, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hinner :
        (∑ t : Fin l, (decomp (ct.mask i) t : ZMod q) •
            algebraMap (ZMod q) (Cslib.Negacyclic (ZMod q) N) (g t * s i)) =
          algebraMap (ZMod q) (Cslib.Negacyclic (ZMod q) N)
            ((∑ t : Fin l, (decomp (ct.mask i) t : ZMod q) * g t) * s i) := by
      rw [Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Algebra.smul_def, ← map_mul, mul_assoc]
    rw [hinner, hdecomp (ct.mask i)]
  rw [keySwitch, RLWECiphertext.phase_sub, RLWECiphertext.phase_trivial, hsum,
    LWECiphertext.phase, map_sub]
  abel

/-- Power-of-two `KeySwitching` phase identity instantiated with the canonical binary gadget
decomposition `Cslib.Crypto.LWE.Trapdoor.scalarDecomp w` and `gadgetVector w`
(`main.tex:130-138`, Table 1 power-of-two moduli). -/
theorem keySwitch_phase_powTwo {w n N : ℕ}
    (s : Fin n → ZMod (2 ^ w)) (S' : Cslib.Negacyclic (ZMod (2 ^ w)) N)
    (ct : LWECiphertext (2 ^ w) n) (ksk : KeySwitchKey (2 ^ w) n N w)
    (noiseKSK : Fin n → Fin w → Cslib.Negacyclic (ZMod (2 ^ w)) N)
    (hksk : ∀ i t, (ksk.entry i t).phase S' =
      noiseKSK i t +
        algebraMap (ZMod (2 ^ w)) (Cslib.Negacyclic (ZMod (2 ^ w)) N)
          (Cslib.Crypto.LWE.Trapdoor.gadgetVector w t * s i)) :
    (keySwitch (Cslib.Crypto.LWE.Trapdoor.scalarDecomp w) ct ksk).phase S' =
      algebraMap (ZMod (2 ^ w)) (Cslib.Negacyclic (ZMod (2 ^ w)) N) (ct.phase s) -
        ∑ i : Fin n, ∑ t : Fin w,
          (Cslib.Crypto.LWE.Trapdoor.scalarDecomp w (ct.mask i) t : ZMod (2 ^ w)) •
            noiseKSK i t := by
  refine keySwitch_phase (Cslib.Crypto.LWE.Trapdoor.scalarDecomp w)
    (Cslib.Crypto.LWE.Trapdoor.gadgetVector w) ?_ s S' ct ksk noiseKSK hksk
  intro u
  have h := Cslib.Crypto.LWE.Trapdoor.gadgetVector_dotProduct_scalarDecomp w u
  simpa [dotProduct, mul_comm] using h

/-- Worst-case integer noise bound for binary-gadget `KeySwitching`: if every key-switching noise
coefficient has magnitude at most `B`, then the accumulated key-switching noise at every
coefficient has magnitude at most `n * w * B`. -/
theorem keySwitch_noise_bound_powTwo {w n N : ℕ}
    (a : Fin n → ZMod (2 ^ w)) (noiseInt : Fin n → Fin w → Cslib.Negacyclic ℤ N)
    {B : ℤ} (hnoise : ∀ i t k, |(noiseInt i t).coeffs k| ≤ B) (k : Fin N) :
    |(∑ i : Fin n, ∑ t : Fin w,
        Cslib.Crypto.LWE.Trapdoor.scalarDecomp w (a i) t • noiseInt i t).coeffs k| ≤
      (n : ℤ) * (w : ℤ) * B := by
  rw [Cslib.Negacyclic.coeffs_sum, Finset.sum_apply]
  calc
    |∑ i : Fin n, (∑ t : Fin w,
        Cslib.Crypto.LWE.Trapdoor.scalarDecomp w (a i) t • noiseInt i t).coeffs k|
      ≤ ∑ i : Fin n, |(∑ t : Fin w,
          Cslib.Crypto.LWE.Trapdoor.scalarDecomp w (a i) t • noiseInt i t).coeffs k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, (w : ℤ) * B := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Cslib.Negacyclic.coeffs_sum, Finset.sum_apply]
        calc
          |∑ t : Fin w, (Cslib.Crypto.LWE.Trapdoor.scalarDecomp w (a i) t • noiseInt i t).coeffs k|
            ≤ ∑ t : Fin w,
                |(Cslib.Crypto.LWE.Trapdoor.scalarDecomp w (a i) t • noiseInt i t).coeffs k| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _t : Fin w, B := by
              refine Finset.sum_le_sum fun t _ => ?_
              rw [Cslib.Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul]
              have hd0 : 0 ≤ Cslib.Crypto.LWE.Trapdoor.scalarDecomp w (a i) t :=
                Cslib.Crypto.LWE.Trapdoor.scalarDecomp_nonneg w (a i) t
              have hd1 : Cslib.Crypto.LWE.Trapdoor.scalarDecomp w (a i) t ≤ 1 :=
                Cslib.Crypto.LWE.Trapdoor.scalarDecomp_le_one w (a i) t
              have habs : |Cslib.Crypto.LWE.Trapdoor.scalarDecomp w (a i) t| ≤ 1 :=
                abs_le.mpr ⟨by linarith, hd1⟩
              calc
                |Cslib.Crypto.LWE.Trapdoor.scalarDecomp w (a i) t| * |(noiseInt i t).coeffs k|
                  ≤ 1 * B := mul_le_mul habs (hnoise i t k) (abs_nonneg _) zero_le_one
                _ = B := one_mul B
          _ = (w : ℤ) * B := by simp
    _ = (n : ℤ) * (w : ℤ) * B := by simp [mul_assoc]

/-! ### ModulusSwitch Phase Error & Plaintext / MSB Decoding -/

/-- Rational coefficient bound for negacyclic multiplication against an integer vector `s` when the
other factor has entrywise bound `B`. -/
private theorem abs_negacyclicMul_rat_le {N : ℕ} (s : Fin N → ℤ) (δ : Fin N → ℚ) {B : ℚ}
    (hδ : ∀ i, |δ i| ≤ B) (k : Fin N) :
    |Cslib.negacyclicMul δ (fun i => (s i : ℚ)) k| ≤ (∑ j : Fin N, |(s j : ℚ)|) * B := by
  rw [Cslib.negacyclicMul_comm, Cslib.negacyclicMul, Matrix.mulVec, dotProduct]
  have hrow : (∑ j : Fin N, |Cslib.rotMatrix (fun i => (s i : ℚ)) k j|) =
      ∑ j : Fin N, |(s j : ℚ)| := by
    have hmap : Cslib.rotMatrix (fun i => (s i : ℚ)) =
        (Cslib.rotMatrix s).map (Int.castRingHom ℚ) :=
      (Cslib.map_rotMatrix (Int.castRingHom ℚ) s).symm
    rw [hmap]
    have hsum := congrArg (Int.cast : ℤ → ℚ) (Cslib.sum_abs_rotMatrix_apply s k)
    simpa only [Matrix.map_apply, Int.coe_castRingHom, Int.cast_sum, Int.cast_abs] using hsum
  calc
    |∑ j : Fin N, Cslib.rotMatrix (fun i => (s i : ℚ)) k j * δ j|
      ≤ ∑ j : Fin N, |Cslib.rotMatrix (fun i => (s i : ℚ)) k j * δ j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin N, |Cslib.rotMatrix (fun i => (s i : ℚ)) k j| * |δ j| := by
        simp_rw [abs_mul]
    _ ≤ ∑ j : Fin N, |Cslib.rotMatrix (fun i => (s i : ℚ)) k j| * B :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hδ j) (abs_nonneg _)
    _ = (∑ j : Fin N, |Cslib.rotMatrix (fun i => (s i : ℚ)) k j|) * B :=
        (Finset.sum_mul _ _ _).symm
    _ = (∑ j : Fin N, |(s j : ℚ)|) * B := by rw [hrow]

/-- Exact phase-drift bound for `RLWECiphertext.modulusSwitch` (`main.tex:140, 238, 242`):
if `(A, B)` has integer lifts `(A_int, B_int)` whose phase over `ℤ` equals `phi_int + q · K`, then
the modulus-switched ciphertext `(A', B')` under secret key `S` has an integer phase lift `phi'`
whose `k`-th coefficient differs from `(qOut / q) · phi_int_k` by at most
`(1 + ∑_j |S_j|) / 2`. -/
theorem modulusSwitch_phase_error {q qOut N : ℕ} (hq : 0 < q)
    (S AInt BInt phiInt K : Cslib.Negacyclic ℤ N)
    (hphase : BInt - AInt * S = phiInt + (q : ℤ) • K)
    (ct : RLWECiphertext q N)
    (hmask : ct.mask = negacyclicIntCast q N AInt)
    (hbody : ct.body = negacyclicIntCast q N BInt) :
    ∃ phiOut : Cslib.Negacyclic ℤ N,
      (ct.modulusSwitch qOut).phase (negacyclicIntCast qOut N S) =
        negacyclicIntCast qOut N phiOut ∧
      ∀ k : Fin N,
        |(phiOut.coeffs k : ℚ) - (qOut : ℚ) / q * (phiInt.coeffs k : ℚ)| ≤
          (1 + ∑ j : Fin N, |(S.coeffs j : ℚ)|) / 2 := by
  let AOut : Cslib.Negacyclic ℤ N :=
    Cslib.Negacyclic.ofCoeffs (fun i => round ((qOut : ℚ) / q * (AInt.coeffs i : ℚ)))
  let BOut : Cslib.Negacyclic ℤ N :=
    Cslib.Negacyclic.ofCoeffs (fun i => round ((qOut : ℚ) / q * (BInt.coeffs i : ℚ)))
  let phiOut : Cslib.Negacyclic ℤ N := BOut - AOut * S - (qOut : ℤ) • K
  refine ⟨phiOut, ?_, ?_⟩
  · have hmaskOut : (ct.modulusSwitch qOut).mask = negacyclicIntCast qOut N AOut := by
      ext i
      simp only [RLWECiphertext.modulusSwitch, hmask, coeffs_negacyclicIntCast,
        Cslib.Negacyclic.coeffs_ofCoeffs, AOut]
      exact ZMod.modulusSwitch_intCast hq.ne' (AInt.coeffs i)
    have hbodyOut : (ct.modulusSwitch qOut).body = negacyclicIntCast qOut N BOut := by
      ext i
      simp only [RLWECiphertext.modulusSwitch, hbody, coeffs_negacyclicIntCast,
        Cslib.Negacyclic.coeffs_ofCoeffs, BOut]
      exact ZMod.modulusSwitch_intCast hq.ne' (BInt.coeffs i)
    rw [RLWECiphertext.phase, hmaskOut, hbodyOut]
    simp only [phiOut, negacyclicIntCast_sub, negacyclicIntCast_mul, negacyclicIntCast_smul,
      Int.cast_natCast, ZMod.natCast_self, zero_smul, sub_zero]
  · intro k
    let δA : Fin N → ℚ := fun i =>
      (AOut.coeffs i : ℚ) - (qOut : ℚ) / q * (AInt.coeffs i : ℚ)
    let δB : Fin N → ℚ := fun i =>
      (BOut.coeffs i : ℚ) - (qOut : ℚ) / q * (BInt.coeffs i : ℚ)
    have hδA : ∀ i, |δA i| ≤ 1 / 2 := fun i => by
      simpa [δA, AOut, abs_sub_comm] using
        abs_sub_round ((qOut : ℚ) / q * (AInt.coeffs i : ℚ))
    have hδB : ∀ i, |δB i| ≤ 1 / 2 := fun i => by
      simpa [δB, BOut, abs_sub_comm] using
        abs_sub_round ((qOut : ℚ) / q * (BInt.coeffs i : ℚ))
    have hqRat : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
    have hphase_k :
        (phiInt.coeffs k : ℚ) =
          (BInt.coeffs k : ℚ) - ((AInt * S).coeffs k : ℚ) - (q : ℚ) * (K.coeffs k : ℚ) := by
      have h1 := congrArg (fun p : Cslib.Negacyclic ℤ N => (p.coeffs k : ℚ)) hphase
      simp only [Cslib.Negacyclic.coeffs_sub, Cslib.Negacyclic.coeffs_add,
        Cslib.Negacyclic.coeffs_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast] at h1
      linarith
    have hmul_diff :
        ((AOut * S).coeffs k : ℚ) - (qOut : ℚ) / q * ((AInt * S).coeffs k : ℚ) =
          Cslib.negacyclicMul δA (fun i => (S.coeffs i : ℚ)) k := by
      have hAOut : ((AOut * S).coeffs k : ℚ) =
          Cslib.negacyclicMul (fun i => (AOut.coeffs i : ℚ)) (fun i => (S.coeffs i : ℚ)) k := by
        rw [Cslib.Negacyclic.coeffs_mul]
        exact congrFun (Cslib.map_negacyclicMul (Int.castRingHom ℚ) AOut.coeffs S.coeffs) k
      have hAInt : ((AInt * S).coeffs k : ℚ) =
          Cslib.negacyclicMul (fun i => (AInt.coeffs i : ℚ)) (fun i => (S.coeffs i : ℚ)) k := by
        rw [Cslib.Negacyclic.coeffs_mul]
        exact congrFun (Cslib.map_negacyclicMul (Int.castRingHom ℚ) AInt.coeffs S.coeffs) k
      have hδA_eq : δA = (fun i => (AOut.coeffs i : ℚ)) -
          ((qOut : ℚ) / q) • (fun i => (AInt.coeffs i : ℚ)) := by
        ext i
        simp [δA]
      rw [hδA_eq, Cslib.sub_negacyclicMul, Cslib.smul_negacyclicMul, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, ← hAOut, ← hAInt]
    have hdiff :
        (phiOut.coeffs k : ℚ) - (qOut : ℚ) / q * (phiInt.coeffs k : ℚ) =
          δB k - Cslib.negacyclicMul δA (fun i => (S.coeffs i : ℚ)) k := by
      have hphiOut_k :
          (phiOut.coeffs k : ℚ) =
            (BOut.coeffs k : ℚ) - ((AOut * S).coeffs k : ℚ) -
              (qOut : ℚ) * (K.coeffs k : ℚ) := by
        simp only [phiOut, Cslib.Negacyclic.coeffs_sub, Cslib.Negacyclic.coeffs_smul,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
      rw [hphiOut_k, hphase_k, ← hmul_diff]
      simp only [δB]
      field_simp [hqRat]
      ring
    rw [hdiff]
    have hmul_le := abs_negacyclicMul_rat_le S.coeffs δA hδA k
    calc
      |δB k - Cslib.negacyclicMul δA (fun i => (S.coeffs i : ℚ)) k|
        ≤ |δB k| + |Cslib.negacyclicMul δA (fun i => (S.coeffs i : ℚ)) k| := abs_sub _ _
      _ ≤ 1 / 2 + (∑ j : Fin N, |(S.coeffs j : ℚ)|) * (1 / 2) := add_le_add (hδB k) hmul_le
      _ = (1 + ∑ j : Fin N, |(S.coeffs j : ℚ)|) / 2 := by ring

/-- Nearest-integer RLWE/LWE plaintext decoding via `ZMod.modulusSwitch` (`main.tex:110, 112`):
if `q = Δ · p` with `0 < Δ` and `0 < p`, and the noise `e` satisfies `2 · |e| < Δ`, then scaling
down by `p / q` and rounding recovers the exact plaintext residue `m : ZMod p`. -/
theorem decode_exact_of_noise_lt {p Δ : ℕ} (hp : 0 < p) (hΔ : 0 < Δ) (m e : ℤ)
    (he : 2 * |e| < (Δ : ℤ)) :
    ZMod.modulusSwitch p (((Δ : ℤ) * m + e : ℤ) : ZMod (Δ * p)) = (m : ZMod p) := by
  have hq : Δ * p ≠ 0 := Nat.mul_ne_zero hΔ.ne' hp.ne'
  rw [ZMod.modulusSwitch_intCast hq]
  have hpRat : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have hΔRat : (0 : ℚ) < Δ := by exact_mod_cast hΔ
  have hscale :
      (p : ℚ) / ((Δ * p : ℕ) : ℚ) * (((Δ : ℤ) * m + e : ℤ) : ℚ) =
        (m : ℚ) + (e : ℚ) / (Δ : ℚ) := by
    push_cast
    field_simp [hpRat, hΔRat.ne']
  have hround : round ((m : ℚ) + (e : ℚ) / (Δ : ℚ)) = m := by
    rw [add_comm, round_add_intCast]
    have hlow : -(1 / 2 : ℚ) < (e : ℚ) / (Δ : ℚ) := by
      have h1 : -(Δ : ℤ) < 2 * e := by linarith [neg_abs_le e]
      have he1 : -(Δ : ℚ) < 2 * (e : ℚ) := by exact_mod_cast h1
      rw [lt_div_iff₀ hΔRat]
      linarith
    have hhigh : (e : ℚ) / (Δ : ℚ) < 1 / 2 := by
      have h2 : 2 * e < (Δ : ℤ) := by linarith [le_abs_self e]
      have he2 : 2 * (e : ℚ) < (Δ : ℚ) := by exact_mod_cast h2
      rw [div_lt_iff₀ hΔRat]
      linarith
    have hzero : round ((e : ℚ) / (Δ : ℚ)) = 0 := by
      rw [round_eq]
      exact Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
    rw [hzero, zero_add]
  rw [hscale, hround]

/-- Top-`γ` MSB preservation under bounded LSB noise (`main.tex:251, 449`):
for an output modulus `qOut = 2 ^ bOut` with `γ ≤ bOut`, if an encoded `bOut`-bit value equals
`2 ^ (bOut - γ) * msb + lsbNoise` with `0 ≤ lsbNoise < 2 ^ (bOut - γ)`, then right-shifting by
`bOut - γ` bits recovers `msb` exactly. -/
theorem msb_recovery_of_lsb_noise_lt {bOut γ : ℕ} (msb lsbNoise : ℕ)
    (hnoise : lsbNoise < 2 ^ (bOut - γ)) :
    (2 ^ (bOut - γ) * msb + lsbNoise) / 2 ^ (bOut - γ) = msb := by
  have hpos : 0 < 2 ^ (bOut - γ) := by positivity
  rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt hnoise, add_zero]

end Papers.arxiv_2505_07329
