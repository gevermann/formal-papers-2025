module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feiran Yang, "Improving Efficiency in
   Federated Learning with Optimized Homomorphic Encryption", arXiv:2504.03002,
   https://arxiv.org/abs/2504.03002. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03002.Defs
public import CslibFrontier.Crypto.Computational.Homomorphic.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Correctness of HE and RLWE FL Aggregation (`arXiv:2504.03002`, §3.2.3, §5.2, §6.1)

Formalizes Theorem 3.14 (`\label{thm:he_correctness}`, `main.tex:247-255`), the RLWE polynomial
ring construction and noise budget of Section 5.2 (`main.tex:324-405`, Definition 3.8), and
Theorem 6.1 (`\label{thm:HE_correctness}`, `main.tex:571-619`) of Feiran Yang, *Improving
Efficiency in Federated Learning with Optimized Homomorphic Encryption* (`arXiv:2504.03002`).

## Main definitions

* `Papers.arxiv_2504_03002.RLWERing`, `Papers.arxiv_2504_03002.RLWEPublicKey`,
  `Papers.arxiv_2504_03002.RLWECiphertext`: RLWE quotient ring `R_q = (ℤ/qℤ)[X]/(f(X))`, public
  keys `pk = (a, -(a*s) - e)`, and ciphertext pairs `(c₁, c₂)` (Section 5.2, `main.tex:333-375`).
* `Papers.arxiv_2504_03002.rlweKeyGenFrom`, `Papers.arxiv_2504_03002.rlweEncryptFrom`,
  `Papers.arxiv_2504_03002.rlweDecryptRaw`: explicit RLWE key generation, encryption, and
  decryption formula `c₂ + s * c₁` (`main.tex:341, 372`).
* `Papers.arxiv_2504_03002.bfvDecodeZMod`: centered-rounding BFV/RLWE scalar decoder modulo
  `t * Δ` under a strict noise budget (Definition 3.8, `main.tex:184-186`; Section 7,
  `main.tex:712`).

## Main results

* `Papers.arxiv_2504_03002.he_circuit_correctness` and
  `Papers.arxiv_2504_03002.cslib_bit_he_circuit_correctness`:
  Theorem 3.14 (`\label{thm:he_correctness}`, `main.tex:247-255`).
* `Papers.arxiv_2504_03002.fl_he_aggregation_correctness` and
  `Papers.arxiv_2504_03002.fl_selective_aggregation_correctness`:
  Theorem 6.1 (`\label{thm:HE_correctness}`, `main.tex:571-619`) for full and selective
  encryption FL aggregation.
* `Papers.arxiv_2504_03002.rlweDecryptRaw_encrypt`,
  `Papers.arxiv_2504_03002.rlweDecryptRaw_weightedAggregate`, and
  `Papers.arxiv_2504_03002.bfvDecodeZMod_scale_add_noise`:
  exact RLWE decryption, linear noise accumulation across clients, and exact recovery within the
  noise budget.
* `Papers.arxiv_2504_03002.fl_hash_weighted_aggregate_decrypt` and
  `Papers.arxiv_2504_03002.fl_hash_weighted_aggregate_discrepancy_counterexample`:
  decryption of Section 5.2's hash-weighted aggregate `⨁_i (c_i ⊗ H(c_i))` and counterexample
  showing it differs from `∑_i α_i m_i` unless `H(c_i) = α_i`.
-/

public section

namespace Papers.arxiv_2504_03002

/-! ### Theorem 3.14: Correctness of Homomorphic Encryption -/

section CircuitCorrectness

/-- **Correctness of Homomorphic Encryption** (Theorem 3.14,
`main.tex:247-255`): for any correct `HomomorphicScheme`, evaluating an `n`-ary operation `op` on
fresh encryptions `cts i` of plaintexts `ms i` and decrypting with `sk` yields `op ms`. -/
theorem he_circuit_correctness {PK SK EK M C : Type*}
    (E : HomomorphicScheme PK SK EK M C) (hE : E.Correct)
    (lam : ℕ) (keys : PK × SK × EK) (hkeys : keys ∈ (E.keyGen lam).support)
    {n : ℕ} (op : (Fin n → M) → M) (ms : Fin n → M) (cts : Fin n → C)
    (hcts : ∀ i, cts i ∈ (E.encrypt keys.1 (ms i)).support)
    (ctEval : C) (heval : ctEval ∈ (E.eval keys.2.2 op cts).support) :
    E.decrypt keys.2.1 ctEval = op ms := by
  rw [hE.decrypt_eval lam keys hkeys op cts ctEval heval]
  congr 1
  funext i
  exact hE.decrypt_encrypt lam keys hkeys (ms i) (cts i) (hcts i)

/-- Bit-circuit specialization of Theorem 3.14 (`\label{thm:he_correctness}`, `main.tex:247-255`),
directly recalling `Cslib.Crypto.Homomorphic.Scheme.Correct.decrypt_evaluate` from
`CslibFrontier.Crypto.Computational.Homomorphic.Basic`. -/
theorem cslib_bit_he_circuit_correctness (E : Cslib.Crypto.Homomorphic.Scheme)
    (hE : E.Correct) (n : ℕ) (keys : List Bool × List Bool)
    (hkeys : keys ∈ (Cslib.ProbComp.eval (E.keyGen n)).support)
    (C : Σ m, Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature m 1)
    (hperm : E.permitted n C) (bits : List Bool) (inputs : List (List Bool))
    (hlen : bits.length = C.1) (hfresh : E.FreshInputs n keys.1 bits inputs)
    (c : List Bool)
    (hc : c ∈ (Cslib.ProbComp.eval (E.evaluate n keys.1 C inputs)).support) :
    E.decrypt n keys.2 c =
      C.2.eval Cslib.Circuits.Boolean.interpretation (Cslib.BitString.ofList C.1 bits) 0 :=
  hE.decrypt_evaluate n keys hkeys C hperm bits inputs hlen hfresh c hc

end CircuitCorrectness

/-! ### Theorem 6.1: Correctness of Homomorphic Aggregation in FL -/

section FLAggregationCorrectness

variable {R : Type*} [Semiring R] {PK SK M C : Type*} [AddCommMonoid M] [Module R M]

/-- Decrypting a homomorphic list sum yields the plaintext sum of decrypted entries. -/
theorem decrypt_sumCtList (E : LinearHEScheme R PK SK M C) (hE : E.Correct)
    (lam : ℕ) (keys : PK × SK) (hkeys : keys ∈ (E.keyGen lam).support) (cs : List C) :
    E.decrypt keys.2 (E.sumCtList keys.1 cs) = (cs.map (E.decrypt keys.2)).sum := by
  induction cs with
  | nil =>
    simp only [LinearHEScheme.sumCtList_nil, List.map_nil, List.sum_nil]
    exact hE.decrypt_zero lam keys hkeys
  | cons c cs ih =>
    simp only [LinearHEScheme.sumCtList_cons, List.map_cons, List.sum_cons]
    rw [hE.decrypt_add lam keys hkeys c (E.sumCtList keys.1 cs), ih]

/-- **Correctness of Homomorphic Encryption in FL** (Theorem 6.1,
`main.tex:571-619`): under honest behavior, decrypting the weighted homomorphic aggregate of
encrypted client model updates `cts i ∈ supp(Enc(pk, ms i))` yields `∑ i, α i • ms i`. -/
theorem fl_he_aggregation_correctness (E : LinearHEScheme R PK SK M C) (hE : E.Correct)
    (lam : ℕ) (keys : PK × SK) (hkeys : keys ∈ (E.keyGen lam).support)
    {n : ℕ} (α : Fin n → R) (ms : Fin n → M) (cts : Fin n → C)
    (hcts : ∀ i, cts i ∈ (E.encrypt keys.1 (ms i)).support) :
    E.decrypt keys.2 (E.weightedAggregate keys.1 α cts) = ∑ i : Fin n, α i • ms i := by
  rw [LinearHEScheme.weightedAggregate_eq_sumCtList, decrypt_sumCtList E hE lam keys hkeys]
  rw [List.map_map]
  have hfn :
      ((E.decrypt keys.2) ∘ fun i : Fin n => E.smulCt keys.1 (α i) (cts i)) =
        fun i : Fin n => α i • ms i := by
    funext i
    simp only [Function.comp_apply]
    rw [hE.decrypt_smul lam keys hkeys (α i) (cts i),
      hE.decrypt_encrypt lam keys hkeys (ms i) (cts i) (hcts i)]
  rw [hfn, ← Fin.sum_univ_def]

/-- **Correctness of Selective-Encryption FL Workflow** (Steps 3.4 and 4, `main.tex:489-546`;
Theorem 6.1, `main.tex:571-619`): splitting each client update `ms i : Fin d → M` across
`encSet` (homomorphically encrypted) and its complement (plaintext), aggregating via
`aggregateSelective`, and reconstructing via `reconstructGlobalUpdate` recovers
`∑ i, α i • ms i j` at every coordinate `j : Fin d`. -/
theorem fl_selective_aggregation_correctness (E : LinearHEScheme R PK SK M C) (hE : E.Correct)
    (lam : ℕ) (keys : PK × SK) (hkeys : keys ∈ (E.keyGen lam).support)
    {d n : ℕ} {encSet : Finset (Fin d)} (α : Fin n → R)
    (ms : Fin n → Fin d → M) (updates : Fin n → SelectiveUpdate d M C encSet)
    (henc : ∀ i j (hj : j ∈ encSet),
      (updates i).encPart j hj ∈ (E.encrypt keys.1 (ms i j)).support)
    (hplain : ∀ i j (hj : j ∉ encSet), (updates i).plainPart j hj = ms i j) :
    reconstructGlobalUpdate E keys.2 (aggregateSelective E keys.1 α updates) =
      fun j => ∑ i : Fin n, α i • ms i j := by
  funext j
  by_cases hj : j ∈ encSet
  · rw [reconstructGlobalUpdate_of_mem E keys.2 _ hj, aggregateSelective_encPart]
    exact fl_he_aggregation_correctness E hE lam keys hkeys α (fun i => ms i j)
      (fun i => (updates i).encPart j hj) (fun i => henc i j hj)
  · rw [reconstructGlobalUpdate_of_not_mem E keys.2 _ hj, aggregateSelective_plainPart]
    exact Finset.sum_congr rfl fun i _ => by rw [hplain i j hj]

/-- Decryption of the Section 5.2 hash-weighted aggregate (`main.tex:385-389`):
`Dec(sk, ⨁_i (H(c_i) ⊙ c_i)) = ∑_i H(c_i) • m_i`. -/
theorem fl_hash_weighted_aggregate_decrypt (E : LinearHEScheme R PK SK M C) (hE : E.Correct)
    (lam : ℕ) (keys : PK × SK) (hkeys : keys ∈ (E.keyGen lam).support)
    {n : ℕ} (hash : C → R) (ms : Fin n → M) (cts : Fin n → C)
    (hcts : ∀ i, cts i ∈ (E.encrypt keys.1 (ms i)).support) :
    E.decrypt keys.2 (E.hashWeightedAggregate keys.1 hash cts) =
      ∑ i : Fin n, hash (cts i) • ms i := by
  rw [LinearHEScheme.hashWeightedAggregate_eq_weightedAggregate]
  exact fl_he_aggregation_correctness E hE lam keys hkeys (fun i => hash (cts i)) ms cts hcts

end FLAggregationCorrectness

/-! ### Section 5.2 Concrete RLWE Construction & Noise Budget Decoding -/

section RLWEConstruction

/-- The RLWE polynomial quotient ring `R_q = (ℤ/qℤ)[X] / (f(X))` (Section 5.2, `main.tex:337`). -/
abbrev RLWERing (q : ℕ) (f : Polynomial (ZMod q)) : Type :=
  Polynomial (ZMod q) ⧸ Ideal.span ({f} : Set (Polynomial (ZMod q)))

/-- RLWE public key `pk = (a(x), b(x))` in `R_q × R_q` (Section 5.2, `main.tex:341`). -/
@[ext]
structure RLWEPublicKey (q : ℕ) (f : Polynomial (ZMod q)) where
  /-- Uniformly sampled ring element `a(x) ∈ R_q`. -/
  a : RLWERing q f
  /-- Masked key component `b(x) = -(a(x) * s(x)) - e(x) ∈ R_q`. -/
  b : RLWERing q f

/-- RLWE ciphertext pair `(c₁(x), c₂(x)) ∈ R_q × R_q` (Section 5.2, `main.tex:372`). -/
@[ext]
structure RLWECiphertext (q : ℕ) (f : Polynomial (ZMod q)) where
  /-- First ciphertext polynomial `c₁(x) ∈ R_q`. -/
  c₁ : RLWERing q f
  /-- Second ciphertext polynomial `c₂(x) ∈ R_q`. -/
  c₂ : RLWERing q f

/-- Zero RLWE ciphertext `(0, 0)`. -/
@[expose, simps]
noncomputable def rlweZeroCt {q : ℕ} {f : Polynomial (ZMod q)} : RLWECiphertext q f :=
  ⟨0, 0⟩

/-- Componentwise homomorphic addition of RLWE ciphertexts (Section 5.2, `main.tex:381`). -/
@[expose, simps]
noncomputable def rlweAddCt {q : ℕ} {f : Polynomial (ZMod q)}
    (ct ct' : RLWECiphertext q f) : RLWECiphertext q f :=
  ⟨ct.c₁ + ct'.c₁, ct.c₂ + ct'.c₂⟩

/-- Componentwise scalar multiplication of an RLWE ciphertext by a public weight `α ∈ R_q`. -/
@[expose, simps]
noncomputable def rlweSmulCt {q : ℕ} {f : Polynomial (ZMod q)}
    (α : RLWERing q f) (ct : RLWECiphertext q f) : RLWECiphertext q f :=
  ⟨α * ct.c₁, α * ct.c₂⟩

/-- RLWE public-key construction `pk = (a, -(a * s) - e)` from Section 5.2 (`main.tex:341`). -/
@[expose, simps]
noncomputable def rlweKeyGenFrom {q : ℕ} {f : Polynomial (ZMod q)}
    (a s e : RLWERing q f) : RLWEPublicKey q f :=
  ⟨a, -(a * s) - e⟩

/-- RLWE encryption of plaintext `m` with scaling factor `scale` and noise tuple `(u, e₁, e₂)`:
`c₁ = a * u + e₁`, `c₂ = b * u + e₂ + scale * m` (Section 5.2, `main.tex:349-375`). -/
@[expose, simps]
noncomputable def rlweEncryptFrom {q : ℕ} {f : Polynomial (ZMod q)}
    (pk : RLWEPublicKey q f) (scale m u e₁ e₂ : RLWERing q f) : RLWECiphertext q f :=
  ⟨pk.a * u + e₁, pk.b * u + e₂ + scale * m⟩

/-- RLWE raw decryption formula `m̂(x) = c₂(x) + s(x) * c₁(x) mod q`
(Section 5.2, `main.tex:372`). -/
noncomputable def rlweDecryptRaw {q : ℕ} {f : Polynomial (ZMod q)}
    (s : RLWERing q f) (ct : RLWECiphertext q f) : RLWERing q f :=
  ct.c₂ + s * ct.c₁

/-- Raw decryption formula expansion. -/
theorem rlweDecryptRaw_apply {q : ℕ} {f : Polynomial (ZMod q)}
    (s : RLWERing q f) (ct : RLWECiphertext q f) :
    rlweDecryptRaw s ct = ct.c₂ + s * ct.c₁ := by
  rw [rlweDecryptRaw]

/-- Exact RLWE decryption identity (`main.tex:341, 372`):
`c₂ + s * c₁ = scale * m + (s * e₁ - e * u + e₂)` in `R_q = (ℤ/qℤ)[X]/(f(X))`. -/
theorem rlweDecryptRaw_encrypt {q : ℕ} {f : Polynomial (ZMod q)}
    (a s e scale m u e₁ e₂ : RLWERing q f) :
    rlweDecryptRaw s (rlweEncryptFrom (rlweKeyGenFrom a s e) scale m u e₁ e₂) =
      scale * m + (s * e₁ - e * u + e₂) := by
  rw [rlweDecryptRaw_apply]
  simp only [rlweEncryptFrom_c₁, rlweEncryptFrom_c₂, rlweKeyGenFrom_a, rlweKeyGenFrom_b]
  ring

/-- Raw RLWE decryption preserves componentwise homomorphic addition. -/
theorem rlweDecryptRaw_add {q : ℕ} {f : Polynomial (ZMod q)}
    (s : RLWERing q f) (ct ct' : RLWECiphertext q f) :
    rlweDecryptRaw s (rlweAddCt ct ct') = rlweDecryptRaw s ct + rlweDecryptRaw s ct' := by
  rw [rlweDecryptRaw_apply, rlweDecryptRaw_apply, rlweDecryptRaw_apply]
  simp only [rlweAddCt_c₁, rlweAddCt_c₂]
  ring

/-- Raw RLWE decryption preserves componentwise scalar multiplication. -/
theorem rlweDecryptRaw_smul {q : ℕ} {f : Polynomial (ZMod q)}
    (s α : RLWERing q f) (ct : RLWECiphertext q f) :
    rlweDecryptRaw s (rlweSmulCt α ct) = α * rlweDecryptRaw s ct := by
  rw [rlweDecryptRaw_apply, rlweDecryptRaw_apply]
  simp only [rlweSmulCt_c₁, rlweSmulCt_c₂]
  ring

/-- Weighted sum of `n` RLWE ciphertexts over `R_q`. -/
noncomputable def rlweWeightedSum {q : ℕ} {f : Polynomial (ZMod q)} {n : ℕ}
    (α : Fin n → RLWERing q f) (cts : Fin n → RLWECiphertext q f) : RLWECiphertext q f :=
  ⟨∑ i : Fin n, α i * (cts i).c₁, ∑ i : Fin n, α i * (cts i).c₂⟩

/-- Exact weighted RLWE aggregation decryption identity tracking accumulated noise across `n`
clients (Definition 3.8 and Theorem 6.1, `main.tex:184-186, 571-619`):
`Dec_raw(s, ∑_i α_i • ct_i) = scale * (∑_i α_i * m_i) + ∑_i α_i * (s * e₁_i - e * u_i + e₂_i)`.
-/
theorem rlweDecryptRaw_weightedAggregate {q : ℕ} {f : Polynomial (ZMod q)} {n : ℕ}
    (a s e scale : RLWERing q f) (α m u e₁ e₂ : Fin n → RLWERing q f) :
    rlweDecryptRaw s
      (rlweWeightedSum α (fun i =>
        rlweEncryptFrom (rlweKeyGenFrom a s e) scale (m i) (u i) (e₁ i) (e₂ i))) =
      scale * (∑ i : Fin n, α i * m i) +
        ∑ i : Fin n, α i * (s * e₁ i - e * u i + e₂ i) := by
  rw [rlweDecryptRaw_apply, rlweWeightedSum]
  simp only [rlweEncryptFrom_c₁, rlweEncryptFrom_c₂, rlweKeyGenFrom_a, rlweKeyGenFrom_b,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Centered-rounding BFV/RLWE scalar decoder modulo `t * Δ` (Definition 3.8, `main.tex:184-186`;
Section 7, `main.tex:712-713`): shifts by `⌊(Δ - 1) / 2⌋` and divides by `Δ`. -/
def bfvDecodeZMod (t Δ : ℕ) (y : ZMod (t * Δ)) : ℕ :=
  ((y + (((Δ - 1) / 2 : ℕ) : ZMod (t * Δ))).val / Δ) % t

/-- Exact BFV/RLWE noise-budget decoding theorem (Definition 3.8, `main.tex:184-186`):
whenever `0 < t`, `0 < Δ`, `m < t`, and the integer noise `err` satisfies the strict noise budget
`2 * |err| < Δ`, decoding `Δ * m + err (mod t * Δ)` recovers `m` exactly. -/
theorem bfvDecodeZMod_scale_add_noise {t Δ m : ℕ} {err : ℤ}
    (ht : 0 < t) (hΔ : 0 < Δ) (hm : m < t) (hnoise : 2 * |err| < (Δ : ℤ)) :
    bfvDecodeZMod t Δ (((m * Δ : ℕ) : ZMod (t * Δ)) + (err : ZMod (t * Δ))) = m := by
  have hshiftNonneg : (0 : ℤ) ≤ err + ((Δ - 1) / 2 : ℕ) := by
    have habs : -err ≤ |err| := neg_le_abs err
    omega
  have hshiftLt : err + ((Δ - 1) / 2 : ℕ) < (Δ : ℤ) := by
    have habs : err ≤ |err| := le_abs_self err
    omega
  set r : ℕ := (err + ((Δ - 1) / 2 : ℕ)).toNat
  have hrCast : (r : ℤ) = err + ((Δ - 1) / 2 : ℕ) := Int.toNat_of_nonneg hshiftNonneg
  have hrLt : r < Δ := by omega
  have htotLt : m * Δ + r < t * Δ := by
    calc m * Δ + r < m * Δ + Δ := Nat.add_lt_add_left hrLt (m * Δ)
      _ = (m + 1) * Δ := by ring
      _ ≤ t * Δ := Nat.mul_le_mul_right Δ hm
  have hmod :
      (((m * Δ : ℕ) : ZMod (t * Δ)) + (err : ZMod (t * Δ)) +
          (((Δ - 1) / 2 : ℕ) : ZMod (t * Δ))) =
        ((m * Δ + r : ℕ) : ZMod (t * Δ)) := by
    have hz : ((m * Δ + r : ℕ) : ℤ) = ((m * Δ : ℕ) : ℤ) + err + ((Δ - 1) / 2 : ℕ) := by
      rw [Nat.cast_add, hrCast]
      ring
    have hcast := congrArg (Int.cast (R := ZMod (t * Δ))) hz
    simpa only [Int.cast_natCast, Int.cast_add] using hcast.symm
  unfold bfvDecodeZMod
  rw [hmod]
  have : NeZero (t * Δ) := ⟨Nat.mul_ne_zero ht.ne' hΔ.ne'⟩
  rw [ZMod.val_natCast_of_lt htotLt]
  have hdiv : (m * Δ + r) / Δ = m := by
    rw [mul_comm m Δ, Nat.mul_add_div hΔ, Nat.div_eq_of_lt hrLt, add_zero]
  rw [hdiv, Nat.mod_eq_of_lt hm]

/-- Concrete exact (zero-noise) `LinearHEScheme` over the RLWE quotient ring
`R_q = (ℤ/qℤ)[X]/(f(X))` using fixed key/randomness parameters `(a, s, u)` as an unconditional
non-degenerate algebraic witness for `LinearHEScheme.Correct`. -/
noncomputable def rlweExactLinearScheme (q : ℕ) (f : Polynomial (ZMod q))
    (a s u : RLWERing q f) :
    LinearHEScheme (RLWERing q f) (RLWEPublicKey q f) (RLWERing q f)
      (RLWERing q f) (RLWECiphertext q f) where
  keyGen _ := PMF.pure (rlweKeyGenFrom a s 0, s)
  encrypt pk m := PMF.pure (rlweEncryptFrom pk 1 m u 0 0)
  decrypt sk ct := rlweDecryptRaw sk ct
  zeroCt _ := rlweZeroCt
  addCt _ := rlweAddCt
  smulCt _ := rlweSmulCt

/-- The exact RLWE `LinearHEScheme` satisfies `LinearHEScheme.Correct` for every ring
`R_q = (ℤ/qℤ)[X]/(f(X))` and parameters `(a, s, u)`. -/
theorem rlweExactLinearScheme_correct (q : ℕ) (f : Polynomial (ZMod q))
    (a s u : RLWERing q f) :
    (rlweExactLinearScheme q f a s u).Correct where
  decrypt_encrypt _ keys hkeys m ct hct := by
    simp only [rlweExactLinearScheme, PMF.support_pure, Set.mem_singleton_iff] at hkeys hct
    subst hkeys
    subst hct
    dsimp only [rlweExactLinearScheme]
    rw [rlweDecryptRaw_encrypt]
    ring
  decrypt_zero _ keys hkeys := by
    simp only [rlweExactLinearScheme, PMF.support_pure, Set.mem_singleton_iff] at hkeys
    subst hkeys
    dsimp only [rlweExactLinearScheme]
    rw [rlweDecryptRaw_apply]
    simp only [rlweZeroCt_c₁, rlweZeroCt_c₂, mul_zero, add_zero]
  decrypt_add _ keys hkeys c₁ c₂ := by
    simp only [rlweExactLinearScheme, PMF.support_pure, Set.mem_singleton_iff] at hkeys
    subst hkeys
    exact rlweDecryptRaw_add s c₁ c₂
  decrypt_smul _ keys hkeys α c := by
    simp only [rlweExactLinearScheme, PMF.support_pure, Set.mem_singleton_iff] at hkeys
    subst hkeys
    exact rlweDecryptRaw_smul s α c

/-- Concrete non-degenerate witness of `fl_he_aggregation_correctness` over the nontrivial
cyclotomic RLWE ring `(ℤ/17ℤ)[X]/(X^4 + 1)` with secret key `s = X + 1`, mask `a = X^2 + 3`,
randomness `u = X + 2`, and two client updates. -/
theorem fl_he_aggregation_correctness_nonvacuity :
    ∃ (f : Polynomial (ZMod 17))
      (E : LinearHEScheme (RLWERing 17 f) (RLWEPublicKey 17 f) (RLWERing 17 f)
        (RLWERing 17 f) (RLWECiphertext 17 f))
      (keys : RLWEPublicKey 17 f × RLWERing 17 f)
      (α ms : Fin 2 → RLWERing 17 f) (cts : Fin 2 → RLWECiphertext 17 f),
      E.Correct ∧
      keys ∈ (E.keyGen 128).support ∧
      keys.2 ≠ 0 ∧
      (∀ i, cts i ∈ (E.encrypt keys.1 (ms i)).support) ∧
      E.decrypt keys.2 (E.weightedAggregate keys.1 α cts) = ∑ i : Fin 2, α i • ms i := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  let f : Polynomial (ZMod 17) := Polynomial.X ^ 4 + 1
  let mk : Polynomial (ZMod 17) →+* RLWERing 17 f := Ideal.Quotient.mk _
  let a : RLWERing 17 f := mk (Polynomial.X ^ 2 + 3)
  let s : RLWERing 17 f := mk (Polynomial.X + 1)
  let u : RLWERing 17 f := mk (Polynomial.X + 2)
  let E := rlweExactLinearScheme 17 f a s u
  let keys : RLWEPublicKey 17 f × RLWERing 17 f := (rlweKeyGenFrom a s 0, s)
  let α : Fin 2 → RLWERing 17 f := ![mk 2, mk 3]
  let ms : Fin 2 → RLWERing 17 f := ![mk (Polynomial.X + 5), mk (2 * Polynomial.X + 7)]
  let cts : Fin 2 → RLWECiphertext 17 f := fun i => rlweEncryptFrom keys.1 1 (ms i) u 0 0
  have hsNe : s ≠ 0 := by
    intro hs0
    have hmem : Polynomial.X + 1 ∈ Ideal.span ({f} : Set (Polynomial (ZMod 17))) :=
      Ideal.Quotient.eq_zero_iff_mem.mp hs0
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨g, hg⟩ := hmem
    have hdeg := congrArg Polynomial.natDegree hg
    have hfdeg : f.natDegree = 4 := by
      dsimp only [f]
      compute_degree!
    have hldeg : (Polynomial.X + (1 : Polynomial (ZMod 17))).natDegree = 1 := by
      compute_degree!
    by_cases hgzero : g = 0
    · rw [hgzero, mul_zero] at hg
      have h0 := congrArg (Polynomial.eval (0 : ZMod 17)) hg
      simp at h0
    · have hfne : f ≠ 0 := by
        intro hf0
        rw [hf0] at hfdeg
        simp at hfdeg
      rw [Polynomial.natDegree_mul hfne hgzero, hfdeg, hldeg] at hdeg
      omega
  have hcorr := rlweExactLinearScheme_correct 17 f a s u
  have hkeys : keys ∈ (E.keyGen 128).support := by
    simp [E, rlweExactLinearScheme, keys]
  have hcts : ∀ i, cts i ∈ (E.encrypt keys.1 (ms i)).support := fun i => by
    simp [E, rlweExactLinearScheme, cts]
  exact ⟨f, E, keys, α, ms, cts, hcorr, hkeys, hsNe, hcts,
    fl_he_aggregation_correctness E hcorr 128 keys hkeys α ms cts hcts⟩

/-- Counterexample demonstrating the internal discrepancy between Section 5.2's hash-weighted
aggregation `⨁_i (H(c_i) ⊙ c_i)` (`main.tex:385-389`) and Theorem 6.1's public-weight aggregation
`∑_i α_i • m_i` (`main.tex:579-583`): when `H(c_0) = 2 ≠ 1 = α_0` on a nonzero update `m_0 = 1`,
decrypting `hashWeightedAggregate` does not equal `∑_i α_i • m_i`. -/
theorem fl_hash_weighted_aggregate_discrepancy_counterexample :
    ∃ (f : Polynomial (ZMod 17))
      (E : LinearHEScheme (RLWERing 17 f) (RLWEPublicKey 17 f) (RLWERing 17 f)
        (RLWERing 17 f) (RLWECiphertext 17 f))
      (keys : RLWEPublicKey 17 f × RLWERing 17 f)
      (α ms : Fin 1 → RLWERing 17 f) (cts : Fin 1 → RLWECiphertext 17 f)
      (hash : RLWECiphertext 17 f → RLWERing 17 f),
      E.Correct ∧
      keys ∈ (E.keyGen 128).support ∧
      (∀ i, cts i ∈ (E.encrypt keys.1 (ms i)).support) ∧
      E.decrypt keys.2 (E.hashWeightedAggregate keys.1 hash cts) ≠
        ∑ i : Fin 1, α i • ms i := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  let f : Polynomial (ZMod 17) := Polynomial.X ^ 4 + 1
  let mk : Polynomial (ZMod 17) →+* RLWERing 17 f := Ideal.Quotient.mk _
  let E := rlweExactLinearScheme 17 f (mk Polynomial.X) (mk 1) (mk 1)
  let keys : RLWEPublicKey 17 f × RLWERing 17 f :=
    (rlweKeyGenFrom (mk Polynomial.X) (mk 1) 0, mk 1)
  let α : Fin 1 → RLWERing 17 f := fun _ => mk 1
  let ms : Fin 1 → RLWERing 17 f := fun _ => mk 1
  let cts : Fin 1 → RLWECiphertext 17 f := fun i => rlweEncryptFrom keys.1 1 (ms i) (mk 1) 0 0
  let hash : RLWECiphertext 17 f → RLWERing 17 f := fun _ => mk 2
  have hcorr := rlweExactLinearScheme_correct 17 f (mk Polynomial.X) (mk 1) (mk 1)
  have hkeys : keys ∈ (E.keyGen 128).support := by simp [E, rlweExactLinearScheme, keys]
  have hcts : ∀ i, cts i ∈ (E.encrypt keys.1 (ms i)).support := fun i => by
    simp [E, rlweExactLinearScheme, cts]
  refine ⟨f, E, keys, α, ms, cts, hash, hcorr, hkeys, hcts, ?_⟩
  rw [fl_hash_weighted_aggregate_decrypt E hcorr 128 keys hkeys hash ms cts hcts]
  simp only [Fin.sum_univ_one, smul_eq_mul, hash, α, ms, ← map_mul]
  intro heq
  have hsub : mk (2 * 1 - 1 * 1) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact heq
  have hmem : (1 : Polynomial (ZMod 17)) ∈ Ideal.span ({f} : Set (Polynomial (ZMod 17))) := by
    have h1 : (2 * 1 - 1 * 1 : Polynomial (ZMod 17)) = 1 := by ring
    rw [h1] at hsub
    exact Ideal.Quotient.eq_zero_iff_mem.mp hsub
  rw [Ideal.mem_span_singleton] at hmem
  obtain ⟨g, hg⟩ := hmem
  have hdeg := congrArg Polynomial.natDegree hg
  have hfdeg : f.natDegree = 4 := by
    dsimp only [f]
    compute_degree!
  by_cases hg0 : g = 0
  · rw [hg0, mul_zero] at hg
    exact one_ne_zero hg
  · have hf0 : f ≠ 0 := by
      intro h
      rw [h] at hfdeg
      simp at hfdeg
    rw [Polynomial.natDegree_mul hf0 hg0, hfdeg, Polynomial.natDegree_one] at hdeg
    omega

end RLWEConstruction

end Papers.arxiv_2504_03002
