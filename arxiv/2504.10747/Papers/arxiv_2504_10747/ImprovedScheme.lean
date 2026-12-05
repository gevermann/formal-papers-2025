module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennady Khalimov, Yevgen Kotukh,
   "Encryption scheme based on Automorphism Group of Hermitian Function Field with Homomorphic
   Encryption", arXiv:2504.10747, https://arxiv.org/abs/2504.10747. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2504_10747.BasicScheme
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Proposed Hermitian Automorphism Encryption Scheme with Homomorphic Encryption

Formalizes Steps 1–10 and the security analysis (Attacks 1–4) of the proposed encryption scheme
from `paper.md` L121–220 of arXiv:2504.10747 (*Encryption scheme based on Automorphism Group of
Hermitian Function Field with Homomorphic Encryption* by Gennady Khalimov and Yevgen Kotukh):

* `Papers.arxiv_2504_10747.ImprovedPrivateKey`, `ImprovedPublicKey`, `ImprovedCiphertext`:
  key-generation inputs, public key `(a_k, h_k, g_k)`, and ciphertext `(y₁, y₂, y₃)`.
* `Papers.arxiv_2504_10747.keyGen`, `encrypt`, `decryptOpt`: Steps 5–10 of the scheme.
* `Papers.arxiv_2504_10747.step8D'_affine`, `step9Q1_encrypt`, `step10D2_encrypt`,
  `recoverNonce_encrypt`, `decryptOpt_encrypt`: exact algebraic cancellation and full end-to-end
  decryption correctness for arbitrary additive bijections `f : K ≃+ K`.
* `Papers.arxiv_2504_10747.natCard_nonceSpace`, `y1_perfect_hiding_unique_plaintext`,
  `evalY2Y3_injective`, `y2_y3_coupled_in_Q2`, `y3_not_injective_of_colliding_w`,
  `natCard_maskingSpace`: security-analysis theorems matching Attacks 1–4 (`paper.md` L204–215).
* `Papers.arxiv_2504_10747.exists_nontrivial_improvedScheme`: unconditional non-degenerate
  witness over `GaloisField 3 2` with `s₁ = 2` blocks of size `3`, `s₂ = 1` block of size `3`,
  non-identity `f`, non-central masking elements, and non-constant `w₁, w₂`.
-/

public section

namespace Papers.arxiv_2504_10747

section SchemeDefinitions

/-- Nonce space `Q = (Q₁, Q₂)` of type `(r₁, r₂)` (`paper.md` L170). -/
abbrev NonceSpace {s₁ s₂ : ℕ} (r₁ : Fin s₁ → ℕ) (r₂ : Fin s₂ → ℕ) : Type :=
  BlockIndex r₁ × BlockIndex r₂

/-- Private key and key-generation parameters for the proposed homomorphic encryption scheme
(`paper.md` Steps 1–5, L137–164). -/
structure ImprovedPrivateKey (K : Type*) [Field K] (p n : ℕ) [ExpChar K p] [Finite K]
    (hK : Nat.card K = (p ^ n) ^ 2) {s₁ s₂ : ℕ} (r₁ : Fin s₁ → ℕ) (r₂ : Fin s₂ → ℕ) where
  /-- Additive homomorphic bijection `f : K ≃+ K` with inverse `f.symm` (`paper.md` L152, L163). -/
  f : K ≃+ K
  /-- Tame logarithmic signature `β_{(1)}` for `(K, +)` (`paper.md` L79, L139). -/
  β₁ : AddLogSignature K r₁
  /-- Tame logarithmic signature `β_{(2)}` for `{c ∈ K | c^q + c = 0}` (`paper.md` L79, L139). -/
  β₂ : AddLogSignature (hermitianTraceZero K p n) r₂
  /-- Random cover `a_{(1)}` in `H(P_∞)` (`paper.md` L139). -/
  a₁ : ∀ i : Fin s₁, Fin (r₁ i) → hermitianParamSubgroup K p n hK
  /-- Random cover `a_{(2)}` in `H(P_∞)` (`paper.md` L139). -/
  a₂ : ∀ i : Fin s₂, Fin (r₂ i) → hermitianParamSubgroup K p n hK
  /-- Second coordinates `w_{ij(1)_2} ∈ K` of secret cover `w_{(1)}` (`paper.md` L140). -/
  w₁b : ∀ i : Fin s₁, Fin (r₁ i) → K
  /-- Trace-zero offsets `w_{ij(1)_3}` of secret cover `w_{(1)}` (`paper.md` L140). -/
  w₁d : ∀ i : Fin s₁, Fin (r₁ i) → hermitianTraceZero K p n
  /-- Second coordinates `w_{ij(2)_2} ∈ K` of secret cover `w_{(2)}` (`paper.md` L140). -/
  w₂b : ∀ i : Fin s₂, Fin (r₂ i) → K
  /-- Trace-zero offsets `w_{ij(2)_3}` of secret cover `w_{(2)}` (`paper.md` L140). -/
  w₂d : ∀ i : Fin s₂, Fin (r₂ i) → hermitianTraceZero K p n
  /-- Masking chain `t_{0(1)}, …, t_{s(1)} ∈ H(P_∞) \ Z` (`paper.md` L142). -/
  t₁ : Fin (s₁ + 1) → hermitianParamSubgroup K p n hK
  /-- Masking chain `t_{0(2)}, …, t_{s(2)} ∈ H(P_∞) \ Z` (`paper.md` L142). -/
  t₂ : Fin (s₂ + 1) → hermitianParamSubgroup K p n hK
  /-- Chain coupling `t_{s(1)} = t_{0(2)}` (`paper.md` L144). -/
  ht_link : t₁ (Fin.last s₁) = t₂ 0
  /-- Non-centrality `t_{i(1)} ∉ Z` (`paper.md` L142). -/
  ht₁_not_center : ∀ i, ¬ ((t₁ i).1.a = 1 ∧ (t₁ i).1.b = 0)
  /-- Non-centrality `t_{i(2)} ∉ Z` (`paper.md` L142). -/
  ht₂_not_center : ∀ i, ¬ ((t₂ i).1.a = 1 ∧ (t₂ i).1.b = 0)
  /-- Homomorphic masking chain `τ_{0(1)}, …, τ_{s(1)} ∈ H(P_∞) \ Z` (`paper.md` L144). -/
  τ₁ : Fin (s₁ + 1) → hermitianParamSubgroup K p n hK
  /-- Homomorphic masking chain `τ_{0(2)}, …, τ_{s(2)} ∈ H(P_∞) \ Z` (`paper.md` L144). -/
  τ₂ : Fin (s₂ + 1) → hermitianParamSubgroup K p n hK
  /-- Chain coupling `τ_{s(1)} = τ_{0(2)}` (`paper.md` L144). -/
  hτ_link : τ₁ (Fin.last s₁) = τ₂ 0
  /-- Non-centrality `τ_{i(1)} ∉ Z` (`paper.md` L144). -/
  hτ₁_not_center : ∀ i, ¬ ((τ₁ i).1.a = 1 ∧ (τ₁ i).1.b = 0)
  /-- Non-centrality `τ_{i(2)} ∉ Z` (`paper.md` L144). -/
  hτ₂_not_center : ∀ i, ¬ ((τ₂ i).1.a = 1 ∧ (τ₂ i).1.b = 0)

/-- Public key `(a_k, h_k, g_k)_{k=1,2}` produced by Step 5 (`paper.md` L154–164). -/
structure ImprovedPublicKey (K : Type*) [Field K] (p n : ℕ) {s₁ s₂ : ℕ}
    (r₁ : Fin s₁ → ℕ) (r₂ : Fin s₂ → ℕ) where
  /-- Public random cover `a_{(1)}` in `H(P_∞)`. -/
  a₁ : ∀ i : Fin s₁, Fin (r₁ i) → HermitianTriple K p n
  /-- Public random cover `a_{(2)}` in `H(P_∞)`. -/
  a₂ : ∀ i : Fin s₂, Fin (r₂ i) → HermitianTriple K p n
  /-- Masked signature cover `h_{(1)}` under `·` (`paper.md` L156). -/
  h₁ : ∀ i : Fin s₁, Fin (r₁ i) → HermitianTriple K p n
  /-- Masked signature cover `h_{(2)}` under `∘` (`paper.md` L156). -/
  h₂ : ∀ i : Fin s₂, Fin (r₂ i) → HermitianCircle K p n
  /-- Homomorphic cover `g_{(1)}` under `·` (`paper.md` L160). -/
  g₁ : ∀ i : Fin s₁, Fin (r₁ i) → HermitianTriple K p n
  /-- Homomorphic cover `g_{(2)}` under `∘` (`paper.md` L160). -/
  g₂ : ∀ i : Fin s₂, Fin (r₂ i) → HermitianCircle K p n

/-- Ciphertext `(y₁, y₂, y₃)` produced by Step 7 (`paper.md` L171–184). -/
@[ext]
structure ImprovedCiphertext (K : Type*) [Field K] (p n : ℕ) where
  /-- Masked message component `y₁ = a'(Q) · x`. -/
  y₁ : HermitianTriple K p n
  /-- Masked logarithmic-signature component `y₂ = h'(Q)`. -/
  y₂ : HermitianTriple K p n
  /-- Homomorphic random-cover component `y₃ = g'(Q)`. -/
  y₃ : HermitianTriple K p n

namespace ImprovedPrivateKey

variable {K : Type*} [Field K] {p n : ℕ} [ExpChar K p] [Finite K]
  {hK : Nat.card K = (p ^ n) ^ 2} {s₁ s₂ : ℕ} {r₁ : Fin s₁ → ℕ} {r₂ : Fin s₂ → ℕ}
  (sk : ImprovedPrivateKey K p n hK r₁ r₂)

/-- Embedded signature element `S(1, b_{ij(1)}, b_{ij(1)}^{q+1}/2)` (`paper.md` L79). -/
def β₁Elem (i : Fin s₁) (j : Fin (r₁ i)) : HermitianTriple K p n :=
  ⟨1, sk.β₁.block i j, (sk.β₁.block i j) ^ (p ^ n + 1) / 2⟩

/-- Embedded central signature element `S(1, 0, b_{ij(2)})` (`paper.md` L79). -/
def β₂Elem (i : Fin s₂) (j : Fin (r₂ i)) : HermitianTriple K p n :=
  ⟨1, 0, (sk.β₂.block i j).1⟩

/-- Embedded random cover element `w_{ij(1)} = S(1, w_{ij(1)_2}, w_{ij(1)_2}^{q+1}/2 + w_{ij(1)_3})`
(`paper.md` L140). -/
def w₁Elem (i : Fin s₁) (j : Fin (r₁ i)) : HermitianTriple K p n :=
  ⟨1, sk.w₁b i j, (sk.w₁b i j) ^ (p ^ n + 1) / 2 + (sk.w₁d i j).1⟩

/-- Embedded random cover element `w_{ij(2)} = S(1, w_{ij(2)_2}, w_{ij(2)_2}^{q+1}/2 + w_{ij(2)_3})`
(`paper.md` L140). -/
def w₂Elem (i : Fin s₂) (j : Fin (r₂ i)) : HermitianTriple K p n :=
  ⟨1, sk.w₂b i j, (sk.w₂b i j) ^ (p ^ n + 1) / 2 + (sk.w₂d i j).1⟩

/-- In odd characteristic, every embedded element `β₁Elem i j` belongs to `H(P_∞)`. -/
theorem β₁Elem_mem (h2 : (2 : K) ≠ 0) (i : Fin s₁) (j : Fin (r₁ i)) :
    sk.β₁Elem i j ∈ hermitianParamSubgroup K p n hK := by
  simpa [β₁Elem] using (hermitianOddCharEquiv hK h2 (1, sk.β₁.block i j, 0)).2

/-- Every embedded element `β₂Elem i j` belongs to `H(P_∞)`. -/
theorem β₂Elem_mem (i : Fin s₂) (j : Fin (r₂ i)) :
    sk.β₂Elem i j ∈ hermitianParamSubgroup K p n hK := by
  have hq : p ^ n + 1 ≠ 0 := Nat.succ_ne_zero _
  rw [mem_hermitianParamSubgroup]
  dsimp only [β₂Elem]
  rw [zero_pow hq]
  exact mem_hermitianTraceZero.mp (sk.β₂.block i j).2

/-- In odd characteristic, every `w₁Elem i j` belongs to `H(P_∞)`. -/
theorem w₁Elem_mem (h2 : (2 : K) ≠ 0) (i : Fin s₁) (j : Fin (r₁ i)) :
    sk.w₁Elem i j ∈ hermitianParamSubgroup K p n hK := by
  simpa [w₁Elem] using (hermitianOddCharEquiv hK h2 (1, sk.w₁b i j, sk.w₁d i j)).2

/-- In odd characteristic, every `w₂Elem i j` belongs to `H(P_∞)`. -/
theorem w₂Elem_mem (h2 : (2 : K) ≠ 0) (i : Fin s₂) (j : Fin (r₂ i)) :
    sk.w₂Elem i j ∈ hermitianParamSubgroup K p n hK := by
  simpa [w₂Elem] using (hermitianOddCharEquiv hK h2 (1, sk.w₂b i j, sk.w₂d i j)).2

end ImprovedPrivateKey

variable {K : Type*} [Field K] {p n : ℕ} [ExpChar K p] [Finite K]
  {hK : Nat.card K = (p ^ n) ^ 2} {s₁ s₂ : ℕ} {r₁ : Fin s₁ → ℕ} {r₂ : Fin s₂ → ℕ}

/-- Key generation (Step 5, `paper.md` L154–164): computes the public covers `(a_k, h_k, g_k)`. -/
def keyGen (sk : ImprovedPrivateKey K p n hK r₁ r₂) : ImprovedPublicKey K p n r₁ r₂ where
  a₁ i j := (sk.a₁ i j).1
  a₂ i j := (sk.a₂ i j).1
  h₁ i j := (sk.t₁ i.castSucc).1⁻¹ * (sk.w₁Elem i j * sk.β₁Elem i j) * (sk.t₁ i.succ).1
  h₂ i j :=
    (HermitianCircle.mk (sk.t₂ i.castSucc).1)⁻¹ *
      (HermitianCircle.mk (sk.w₂Elem i j) * HermitianCircle.mk (sk.β₂Elem i j)) *
      HermitianCircle.mk (sk.t₂ i.succ).1
  g₁ i j :=
    (sk.τ₁ i.castSucc).1⁻¹ *
      HermitianTriple.applyAddHom sk.f.toAddMonoidHom (sk.w₁Elem i j) *
      (sk.τ₁ i.succ).1
  g₂ i j :=
    (HermitianCircle.mk (sk.τ₂ i.castSucc).1)⁻¹ *
      HermitianCircle.mk (HermitianTriple.applyAddHom sk.f.toAddMonoidHom (sk.w₂Elem i j)) *
      HermitianCircle.mk (sk.τ₂ i.succ).1

/-- Combined cover evaluation `a'(Q) = a₁'(Q₁) · a₂'(Q₂)` (`paper.md` L174). -/
def evalA (pk : ImprovedPublicKey K p n r₁ r₂) (Q : NonceSpace r₁ r₂) : HermitianTriple K p n :=
  evalMulCover pk.a₁ Q.1 * evalMulCover pk.a₂ Q.2

/-- Ciphertext component `y₂ = h'(Q) = h₁'(Q₁) · h₂'(Q₂)` (`paper.md` L175). -/
def evalY2 (pk : ImprovedPublicKey K p n r₁ r₂) (Q : NonceSpace r₁ r₂) : HermitianTriple K p n :=
  evalMulCover pk.h₁ Q.1 * (evalMulCover pk.h₂ Q.2).toTriple

/-- Ciphertext component `y₃ = g'(Q) = g₁'(Q₁) · g₂'(Q₂)` (`paper.md` L180). -/
def evalY3 (pk : ImprovedPublicKey K p n r₁ r₂) (Q : NonceSpace r₁ r₂) : HermitianTriple K p n :=
  evalMulCover pk.g₁ Q.1 * (evalMulCover pk.g₂ Q.2).toTriple

/-- Encryption algorithm (Step 7, `paper.md` L171–184): encrypts plaintext `x` using nonce
`Q = (Q₁, Q₂)`. -/
def encrypt (pk : ImprovedPublicKey K p n r₁ r₂) (x : HermitianTriple K p n)
    (Q : NonceSpace r₁ r₂) : ImprovedCiphertext K p n :=
  ⟨evalA pk Q * x, evalY2 pk Q, evalY3 pk Q⟩

/-- Step 8 (`paper.md` L190): `D(Q) = (t_{0(1)} · y₂) ∘ t̄_{s(2)}⁻¹`. -/
def step8D (sk : ImprovedPrivateKey K p n hK r₁ r₂) (ct : ImprovedCiphertext K p n) :
    HermitianTriple K p n :=
  (HermitianCircle.mk ((sk.t₁ 0).1 * ct.y₂) *
    (HermitianCircle.mk (sk.t₂ (Fin.last s₂)).1)⁻¹).toTriple

/-- Step 8 (`paper.md` L190): `G(Q) = (τ_{0(1)} · y₃) ∘ τ̄_{s(2)}⁻¹`. -/
def step8G (sk : ImprovedPrivateKey K p n hK r₁ r₂) (ct : ImprovedCiphertext K p n) :
    HermitianTriple K p n :=
  (HermitianCircle.mk ((sk.τ₁ 0).1 * ct.y₃) *
    (HermitianCircle.mk (sk.τ₂ (Fin.last s₂)).1)⁻¹).toTriple

/-- Step 8 (`paper.md` L192): `D(Q)' = D(Q) · f̂(G(Q))⁻¹`. -/
def step8D' (sk : ImprovedPrivateKey K p n hK r₁ r₂) (ct : ImprovedCiphertext K p n) :
    HermitianTriple K p n :=
  step8D sk ct * (HermitianTriple.applyAddHom sk.f.symm.toAddMonoidHom (step8G sk ct))⁻¹

/-- Step 9 (`paper.md` L194): recover `Q₁` from the second coordinate of `D(Q)'` via `β₁⁻¹`. -/
def step9Q1 (sk : ImprovedPrivateKey K p n hK r₁ r₂) (ct : ImprovedCiphertext K p n) :
    BlockIndex r₁ :=
  sk.β₁.decode (step8D' sk ct).b

/-- Step 10 (`paper.md` L196): `y₂⁽¹⁾ = h₁'(Q₁)⁻¹ · y₂`. -/
def step10Y2 (sk : ImprovedPrivateKey K p n hK r₁ r₂) (pk : ImprovedPublicKey K p n r₁ r₂)
    (ct : ImprovedCiphertext K p n) : HermitianTriple K p n :=
  (evalMulCover pk.h₁ (step9Q1 sk ct))⁻¹ * ct.y₂

/-- Step 10 (`paper.md` L196): `y₃⁽¹⁾ = g₁'(Q₁)⁻¹ · y₃`. -/
def step10Y3 (sk : ImprovedPrivateKey K p n hK r₁ r₂) (pk : ImprovedPublicKey K p n r₁ r₂)
    (ct : ImprovedCiphertext K p n) : HermitianTriple K p n :=
  (evalMulCover pk.g₁ (step9Q1 sk ct))⁻¹ * ct.y₃

/-- Step 10 (`paper.md` L196): `D(Q)⁽¹⁾ = t_{0(2)} ∘ y₂⁽¹⁾ ∘ t̄_{s(2)}⁻¹`. -/
def step10D1 (sk : ImprovedPrivateKey K p n hK r₁ r₂) (pk : ImprovedPublicKey K p n r₁ r₂)
    (ct : ImprovedCiphertext K p n) : HermitianTriple K p n :=
  (HermitianCircle.mk (sk.t₂ 0).1 * HermitianCircle.mk (step10Y2 sk pk ct) *
    (HermitianCircle.mk (sk.t₂ (Fin.last s₂)).1)⁻¹).toTriple

/-- Step 10 (`paper.md` L198): `G(Q)⁽¹⁾ = τ_{0(2)} ∘ y₃⁽¹⁾ ∘ τ̄_{s(2)}⁻¹`. -/
def step10G1 (sk : ImprovedPrivateKey K p n hK r₁ r₂) (pk : ImprovedPublicKey K p n r₁ r₂)
    (ct : ImprovedCiphertext K p n) : HermitianTriple K p n :=
  (HermitianCircle.mk (sk.τ₂ 0).1 * HermitianCircle.mk (step10Y3 sk pk ct) *
    (HermitianCircle.mk (sk.τ₂ (Fin.last s₂)).1)⁻¹).toTriple

/-- Step 10 (`paper.md` L198): `D(Q)'' = D(Q)⁽¹⁾ ∘ f̂(G(Q)⁽¹⁾)⁻¹_∘`. -/
def step10D2 (sk : ImprovedPrivateKey K p n hK r₁ r₂) (pk : ImprovedPublicKey K p n r₁ r₂)
    (ct : ImprovedCiphertext K p n) : HermitianTriple K p n :=
  (HermitianCircle.mk (step10D1 sk pk ct) *
    (HermitianCircle.mk
      (HermitianTriple.applyAddHom sk.f.symm.toAddMonoidHom (step10G1 sk pk ct)))⁻¹).toTriple

/-- Nonce recovery from Steps 8–10 (`paper.md` L190–200): returns `some (Q₁, Q₂)` when the third
coordinate of `D(Q)''` lies in `{c ∈ K | c^q + c = 0}`, and `none` otherwise. -/
noncomputable def recoverNonce (sk : ImprovedPrivateKey K p n hK r₁ r₂)
    (pk : ImprovedPublicKey K p n r₁ r₂) (ct : ImprovedCiphertext K p n) :
    Option (NonceSpace r₁ r₂) := by
  classical
  exact if hc : (step10D2 sk pk ct).c ∈ hermitianTraceZero K p n then
    some (step9Q1 sk ct, sk.β₂.decode ⟨(step10D2 sk pk ct).c, hc⟩)
  else
    none

/-- Full decryption algorithm (Steps 8–10, `paper.md` L186–201): recovers `(Q₁, Q₂)` and outputs
`a'(Q₁, Q₂)⁻¹ · y₁`. -/
noncomputable def decryptOpt (sk : ImprovedPrivateKey K p n hK r₁ r₂)
    (pk : ImprovedPublicKey K p n r₁ r₂) (ct : ImprovedCiphertext K p n) :
    Option (HermitianTriple K p n) :=
  (recoverNonce sk pk ct).map fun Q ↦ (evalA pk Q)⁻¹ * ct.y₁

end SchemeDefinitions

section CorrectnessProofs

variable {K : Type*} [Field K] {p n : ℕ} [ExpChar K p] [Finite K]
  {hK : Nat.card K = (p ^ n) ^ 2} {s₁ s₂ : ℕ} {r₁ : Fin s₁ → ℕ} {r₂ : Fin s₂ → ℕ}

/-- Exact affine projection of `D(Q)` in Step 8 (`paper.md` L190): first coordinate `1` and second
coordinate `∑ (w₁b + β₁) + ∑ w₂b`. -/
theorem step8D_affine (sk : ImprovedPrivateKey K p n hK r₁ r₂)
    (x : HermitianTriple K p n) (Q : NonceSpace r₁ r₂) :
    HermitianTriple.affineProj (step8D sk (encrypt (keyGen sk) x Q)) =
      ⟨1, (∑ i : Fin s₁, (sk.w₁b i (Q.1 i) + sk.β₁.block i (Q.1 i))) +
        ∑ i : Fin s₂, sk.w₂b i (Q.2 i)⟩ := by
  have hh₁ :
      HermitianTriple.affineProj (evalMulCover (keyGen sk).h₁ Q.1) =
        (HermitianTriple.affineProj (sk.t₁ 0).1)⁻¹ *
          ⟨1, ∑ i : Fin s₁, (sk.w₁b i (Q.1 i) + sk.β₁.block i (Q.1 i))⟩ *
          HermitianTriple.affineProj (sk.t₁ (Fin.last s₁)).1 := by
    rw [keyGen, evalMulCover_telescoping (fun i ↦ (sk.t₁ i).1), map_mul, map_mul, map_inv,
      map_evalMulCover]
    congr 2
    rw [evalMulCover_affineBase_of_a_eq_one]
    · simp only [HermitianTriple.affineProj_b, HermitianTriple.mul_b,
        ImprovedPrivateKey.β₁Elem, ImprovedPrivateKey.w₁Elem, Units.val_one, one_mul]
    · intro i
      simp [ImprovedPrivateKey.w₁Elem, ImprovedPrivateKey.β₁Elem]
  have hh₂ :
      HermitianTriple.affineProj (evalMulCover (keyGen sk).h₂ Q.2).toTriple =
        (HermitianTriple.affineProj (sk.t₂ 0).1)⁻¹ *
          ⟨1, ∑ i : Fin s₂, sk.w₂b i (Q.2 i)⟩ *
          HermitianTriple.affineProj (sk.t₂ (Fin.last s₂)).1 := by
    rw [← HermitianCircle.affineProj_eq, keyGen,
      evalMulCover_telescoping (fun i ↦ HermitianCircle.mk (sk.t₂ i).1),
      map_mul, map_mul, map_inv, map_evalMulCover, HermitianCircle.affineProj_eq,
      HermitianCircle.affineProj_eq]
    congr 2
    rw [evalMulCover_affineBase_of_a_eq_one]
    · simp only [HermitianCircle.affineProj_eq, HermitianTriple.affineProj_b,
        HermitianCircle.mul_b, ImprovedPrivateKey.β₂Elem, ImprovedPrivateKey.w₂Elem,
        Units.val_one, one_mul, add_zero]
    · intro i
      simp [ImprovedPrivateKey.w₂Elem, ImprovedPrivateKey.β₂Elem]
  unfold step8D encrypt evalY2
  rw [← HermitianCircle.affineProj_eq, map_mul, map_inv, HermitianCircle.affineProj_eq,
    HermitianCircle.affineProj_eq, map_mul, map_mul, hh₁, hh₂, sk.ht_link]
  have hcancel :
      HermitianTriple.affineProj (sk.t₁ 0).1 *
        ((HermitianTriple.affineProj (sk.t₁ 0).1)⁻¹ *
          ⟨1, ∑ i : Fin s₁, (sk.w₁b i (Q.1 i) + sk.β₁.block i (Q.1 i))⟩ *
          HermitianTriple.affineProj (sk.t₂ 0).1 *
          ((HermitianTriple.affineProj (sk.t₂ 0).1)⁻¹ *
            ⟨1, ∑ i : Fin s₂, sk.w₂b i (Q.2 i)⟩ *
            HermitianTriple.affineProj (sk.t₂ (Fin.last s₂)).1)) *
        (HermitianTriple.affineProj (sk.t₂ (Fin.last s₂)).1)⁻¹ =
      (⟨1, ∑ i : Fin s₁, (sk.w₁b i (Q.1 i) + sk.β₁.block i (Q.1 i))⟩ : AffineTripleBase K) *
        ⟨1, ∑ i : Fin s₂, sk.w₂b i (Q.2 i)⟩ := by
    group
  rw [hcancel]
  exact AffineTripleBase.mul_of_a_eq_one rfl rfl

/-- Exact affine projection of `G(Q)` in Step 8 (`paper.md` L190): first coordinate `1` and second
coordinate `f(∑ w₁b + ∑ w₂b)`. -/
theorem step8G_affine (sk : ImprovedPrivateKey K p n hK r₁ r₂)
    (x : HermitianTriple K p n) (Q : NonceSpace r₁ r₂) :
    HermitianTriple.affineProj (step8G sk (encrypt (keyGen sk) x Q)) =
      ⟨1, sk.f ((∑ i : Fin s₁, sk.w₁b i (Q.1 i)) + ∑ i : Fin s₂, sk.w₂b i (Q.2 i))⟩ := by
  have hg₁ :
      HermitianTriple.affineProj (evalMulCover (keyGen sk).g₁ Q.1) =
        (HermitianTriple.affineProj (sk.τ₁ 0).1)⁻¹ *
          ⟨1, ∑ i : Fin s₁, sk.f (sk.w₁b i (Q.1 i))⟩ *
          HermitianTriple.affineProj (sk.τ₁ (Fin.last s₁)).1 := by
    rw [keyGen, evalMulCover_telescoping (fun i ↦ (sk.τ₁ i).1), map_mul, map_mul, map_inv,
      map_evalMulCover]
    congr 2
    rw [evalMulCover_affineBase_of_a_eq_one]
    · simp only [HermitianTriple.affineProj_b, HermitianTriple.applyAddHom_b,
        ImprovedPrivateKey.w₁Elem, AddEquiv.coe_toAddMonoidHom]
    · intro i
      simp [ImprovedPrivateKey.w₁Elem]
  have hg₂ :
      HermitianTriple.affineProj (evalMulCover (keyGen sk).g₂ Q.2).toTriple =
        (HermitianTriple.affineProj (sk.τ₂ 0).1)⁻¹ *
          ⟨1, ∑ i : Fin s₂, sk.f (sk.w₂b i (Q.2 i))⟩ *
          HermitianTriple.affineProj (sk.τ₂ (Fin.last s₂)).1 := by
    rw [← HermitianCircle.affineProj_eq, keyGen,
      evalMulCover_telescoping (fun i ↦ HermitianCircle.mk (sk.τ₂ i).1),
      map_mul, map_mul, map_inv, map_evalMulCover, HermitianCircle.affineProj_eq,
      HermitianCircle.affineProj_eq]
    congr 2
    rw [evalMulCover_affineBase_of_a_eq_one]
    · simp only [HermitianCircle.affineProj_eq, HermitianTriple.affineProj_b,
        HermitianTriple.applyAddHom_b, ImprovedPrivateKey.w₂Elem, AddEquiv.coe_toAddMonoidHom]
    · intro i
      simp [ImprovedPrivateKey.w₂Elem]
  unfold step8G encrypt evalY3
  rw [← HermitianCircle.affineProj_eq, map_mul, map_inv, HermitianCircle.affineProj_eq,
    HermitianCircle.affineProj_eq, map_mul, map_mul, hg₁, hg₂, sk.hτ_link]
  have hcancel :
      HermitianTriple.affineProj (sk.τ₁ 0).1 *
        ((HermitianTriple.affineProj (sk.τ₁ 0).1)⁻¹ *
          ⟨1, ∑ i : Fin s₁, sk.f (sk.w₁b i (Q.1 i))⟩ *
          HermitianTriple.affineProj (sk.τ₂ 0).1 *
          ((HermitianTriple.affineProj (sk.τ₂ 0).1)⁻¹ *
            ⟨1, ∑ i : Fin s₂, sk.f (sk.w₂b i (Q.2 i))⟩ *
            HermitianTriple.affineProj (sk.τ₂ (Fin.last s₂)).1)) *
        (HermitianTriple.affineProj (sk.τ₂ (Fin.last s₂)).1)⁻¹ =
      (⟨1, ∑ i : Fin s₁, sk.f (sk.w₁b i (Q.1 i))⟩ : AffineTripleBase K) *
        ⟨1, ∑ i : Fin s₂, sk.f (sk.w₂b i (Q.2 i))⟩ := by
    group
  rw [hcancel, AffineTripleBase.mul_of_a_eq_one rfl rfl]
  ext
  · rfl
  · simp [map_add, map_sum]

/-- Step 8 cancellation theorem (`paper.md` L192): `D(Q)'` has first coordinate `1` and second
coordinate `β_{(1)}(Q₁) = ∑ i, β_{i, Q₁(i)(1)}`. -/
theorem step8D'_affine (sk : ImprovedPrivateKey K p n hK r₁ r₂)
    (x : HermitianTriple K p n) (Q : NonceSpace r₁ r₂) :
    HermitianTriple.affineProj (step8D' sk (encrypt (keyGen sk) x Q)) =
      ⟨1, evalAddCover sk.β₁.block Q.1⟩ := by
  have hD := step8D_affine sk x Q
  have hG := step8G_affine sk x Q
  have hGa : (step8G sk (encrypt (keyGen sk) x Q)).a = 1 := by
    simpa using congrArg AffineTripleBase.a hG
  have hGb : (step8G sk (encrypt (keyGen sk) x Q)).b =
      sk.f ((∑ i : Fin s₁, sk.w₁b i (Q.1 i)) + ∑ i : Fin s₂, sk.w₂b i (Q.2 i)) := by
    simpa using congrArg AffineTripleBase.b hG
  unfold step8D'
  rw [map_mul, map_inv, hD]
  have hfG :
      HermitianTriple.affineProj
        (HermitianTriple.applyAddHom sk.f.symm.toAddMonoidHom
          (step8G sk (encrypt (keyGen sk) x Q))) =
      ⟨1, (∑ i : Fin s₁, sk.w₁b i (Q.1 i)) + ∑ i : Fin s₂, sk.w₂b i (Q.2 i)⟩ := by
    ext
    · simpa using hGa
    · simp [hGb]
  rw [hfG]
  ext
  · simp
  · rw [evalAddCover_eq_sum]
    simp only [AffineTripleBase.mul_b, AffineTripleBase.inv_a, AffineTripleBase.inv_b, inv_one,
      Units.val_one, one_mul, Finset.sum_add_distrib]
    ring

/-- Step 9 correctness (`paper.md` L194): `step9Q1` recovers the exact first nonce `Q₁`. -/
theorem step9Q1_encrypt (sk : ImprovedPrivateKey K p n hK r₁ r₂)
    (x : HermitianTriple K p n) (Q : NonceSpace r₁ r₂) :
    step9Q1 sk (encrypt (keyGen sk) x Q) = Q.1 := by
  unfold step9Q1
  have hb : (step8D' sk (encrypt (keyGen sk) x Q)).b = evalAddCover sk.β₁.block Q.1 := by
    simpa using congrArg AffineTripleBase.b (step8D'_affine sk x Q)
  rw [hb, sk.β₁.decode_eval]

/-- Step 10 exact cancellation (`paper.md` L196–198):
`D(Q)'' = S(1, 0, ∑ i, β_{i, Q₂(i)(2)})`. -/
theorem step10D2_encrypt (sk : ImprovedPrivateKey K p n hK r₁ r₂)
    (x : HermitianTriple K p n) (Q : NonceSpace r₁ r₂) :
    step10D2 sk (keyGen sk) (encrypt (keyGen sk) x Q) =
      ⟨1, 0, (evalAddCover sk.β₂.block Q.2).1⟩ := by
  have hQ1 : step9Q1 sk (encrypt (keyGen sk) x Q) = Q.1 := step9Q1_encrypt sk x Q
  have hY2 : step10Y2 sk (keyGen sk) (encrypt (keyGen sk) x Q) =
      (evalMulCover (keyGen sk).h₂ Q.2).toTriple := by
    unfold step10Y2
    rw [hQ1]
    unfold encrypt evalY2
    simp
  have hY3 : step10Y3 sk (keyGen sk) (encrypt (keyGen sk) x Q) =
      (evalMulCover (keyGen sk).g₂ Q.2).toTriple := by
    unfold step10Y3
    rw [hQ1]
    unfold encrypt evalY3
    simp
  have hD1 :
      HermitianCircle.mk (step10D1 sk (keyGen sk) (encrypt (keyGen sk) x Q)) =
        ⟨⟨1, ∑ i : Fin s₂, sk.w₂b i (Q.2 i),
          (∑ i : Fin s₂, ((sk.w₂b i (Q.2 i)) ^ (p ^ n + 1) / 2 + (sk.w₂d i (Q.2 i)).1)) +
            (evalAddCover sk.β₂.block Q.2).1⟩⟩ := by
    unfold step10D1
    rw [hY2, keyGen,
      evalMulCover_telescoping (fun i ↦ HermitianCircle.mk (sk.t₂ i).1)]
    have hcancel :
        HermitianCircle.mk (sk.t₂ 0).1 *
          ((HermitianCircle.mk (sk.t₂ 0).1)⁻¹ *
            evalMulCover (fun i j ↦
              HermitianCircle.mk (sk.w₂Elem i j) * HermitianCircle.mk (sk.β₂Elem i j)) Q.2 *
            HermitianCircle.mk (sk.t₂ (Fin.last s₂)).1) *
          (HermitianCircle.mk (sk.t₂ (Fin.last s₂)).1)⁻¹ =
        evalMulCover (fun i j ↦
          HermitianCircle.mk (sk.w₂Elem i j) * HermitianCircle.mk (sk.β₂Elem i j)) Q.2 := by
      group
    rw [hcancel, evalMulCover_circle_of_a_eq_one]
    · ext
      · rfl
      · simp only [HermitianCircle.mul_b, ImprovedPrivateKey.w₂Elem, ImprovedPrivateKey.β₂Elem,
          Units.val_one, one_mul, add_zero]
      · rw [evalAddCover_eq_sum]
        have hsum :
            ((∑ i : Fin s₂, sk.β₂.block i (Q.2 i) : hermitianTraceZero K p n) : K) =
              ∑ i : Fin s₂, (sk.β₂.block i (Q.2 i) : K) :=
          map_sum (hermitianTraceZero K p n).subtype _ _
        simp only [HermitianCircle.mul_c, ImprovedPrivateKey.w₂Elem, ImprovedPrivateKey.β₂Elem,
          Units.val_one, one_pow, one_mul, Finset.sum_add_distrib, hsum]
    · intro i
      simp [ImprovedPrivateKey.w₂Elem, ImprovedPrivateKey.β₂Elem]
  have hG1 :
      HermitianCircle.mk (step10G1 sk (keyGen sk) (encrypt (keyGen sk) x Q)) =
        ⟨⟨1, sk.f (∑ i : Fin s₂, sk.w₂b i (Q.2 i)),
          sk.f (∑ i : Fin s₂, ((sk.w₂b i (Q.2 i)) ^ (p ^ n + 1) / 2 + (sk.w₂d i (Q.2 i)).1))⟩⟩ := by
    unfold step10G1
    rw [hY3, keyGen,
      evalMulCover_telescoping (fun i ↦ HermitianCircle.mk (sk.τ₂ i).1)]
    have hcancel :
        HermitianCircle.mk (sk.τ₂ 0).1 *
          ((HermitianCircle.mk (sk.τ₂ 0).1)⁻¹ *
            evalMulCover (fun i j ↦
              HermitianCircle.mk
                (HermitianTriple.applyAddHom sk.f.toAddMonoidHom (sk.w₂Elem i j))) Q.2 *
            HermitianCircle.mk (sk.τ₂ (Fin.last s₂)).1) *
          (HermitianCircle.mk (sk.τ₂ (Fin.last s₂)).1)⁻¹ =
        evalMulCover (fun i j ↦
          HermitianCircle.mk
            (HermitianTriple.applyAddHom sk.f.toAddMonoidHom (sk.w₂Elem i j))) Q.2 := by
      group
    rw [hcancel, evalMulCover_circle_of_a_eq_one]
    · ext
      · rfl
      · simp only [HermitianTriple.applyAddHom_b, ImprovedPrivateKey.w₂Elem,
          AddEquiv.coe_toAddMonoidHom, map_sum]
      · simp only [HermitianTriple.applyAddHom_c, ImprovedPrivateKey.w₂Elem,
          AddEquiv.coe_toAddMonoidHom, map_sum]
    · intro i
      simp [ImprovedPrivateKey.w₂Elem]
  have hG1t : step10G1 sk (keyGen sk) (encrypt (keyGen sk) x Q) =
      ⟨1, sk.f (∑ i : Fin s₂, sk.w₂b i (Q.2 i)),
        sk.f (∑ i : Fin s₂, ((sk.w₂b i (Q.2 i)) ^ (p ^ n + 1) / 2 + (sk.w₂d i (Q.2 i)).1))⟩ :=
    congrArg HermitianCircle.toTriple hG1
  unfold step10D2
  rw [hD1, hG1t]
  ext
  · simp
  · simp
  · simp

/-- Exact nonce recovery theorem (Steps 8–10, `paper.md` L190–200): `recoverNonce` recovers the
exact nonce `(Q₁, Q₂)` for every valid key, plaintext `x`, and nonce `Q`. -/
theorem recoverNonce_encrypt (sk : ImprovedPrivateKey K p n hK r₁ r₂)
    (x : HermitianTriple K p n) (Q : NonceSpace r₁ r₂) :
    recoverNonce sk (keyGen sk) (encrypt (keyGen sk) x Q) = some Q := by
  have hQ1 : step9Q1 sk (encrypt (keyGen sk) x Q) = Q.1 := step9Q1_encrypt sk x Q
  have hD2 : step10D2 sk (keyGen sk) (encrypt (keyGen sk) x Q) =
      ⟨1, 0, (evalAddCover sk.β₂.block Q.2).1⟩ := step10D2_encrypt sk x Q
  have hc : (step10D2 sk (keyGen sk) (encrypt (keyGen sk) x Q)).c ∈ hermitianTraceZero K p n := by
    rw [hD2]
    exact (evalAddCover sk.β₂.block Q.2).2
  unfold recoverNonce
  simp only [hc, ↓reduceDIte]
  congr 1
  refine Prod.ext hQ1 ?_
  have hsub :
      (⟨(step10D2 sk (keyGen sk) (encrypt (keyGen sk) x Q)).c, hc⟩ : hermitianTraceZero K p n) =
        evalAddCover sk.β₂.block Q.2 :=
    Subtype.ext (congrArg HermitianTriple.c hD2)
  rw [hsub, sk.β₂.decode_eval]

/-- Main Decryption Correctness Theorem (`paper.md` L186–201): decrypting an honest encryption of
any message `x` under any nonce `Q = (Q₁, Q₂)` recovers `x` identically, for every additive
bijection `f : K ≃+ K`. -/
theorem decryptOpt_encrypt (sk : ImprovedPrivateKey K p n hK r₁ r₂)
    (x : HermitianTriple K p n) (Q : NonceSpace r₁ r₂) :
    decryptOpt sk (keyGen sk) (encrypt (keyGen sk) x Q) = some x := by
  unfold decryptOpt
  rw [recoverNonce_encrypt]
  simp [encrypt]

/-- In odd characteristic, every `h₁` block and product `h₁'(Q₁)` stays inside `H(P_∞)`, so the
paper's Hermitian inverse formula matches `(h₁'(Q₁))⁻¹` in Step 10 (`paper.md` L196). -/
theorem evalMulCover_h1_mem_hermitianParam (sk : ImprovedPrivateKey K p n hK r₁ r₂)
    (h2 : (2 : K) ≠ 0) (Q₁ : BlockIndex r₁) :
    evalMulCover (keyGen sk).h₁ Q₁ ∈ hermitianParamSubgroup K p n hK :=
  evalMulCover_mem_subgroup _ fun i ↦
    mul_mem (mul_mem (inv_mem (sk.t₁ i.castSucc).2)
      (mul_mem (sk.w₁Elem_mem h2 i (Q₁ i)) (sk.β₁Elem_mem h2 i (Q₁ i)))) (sk.t₁ i.succ).2

/-- When `sk.f` is a field automorphism `σ : K ≃+* K`, `g₁'(Q₁)` also stays inside `H(P_∞)`, so
the literal Hermitian inverse formula inverts `g₁'(Q₁)` in Step 10 as well. -/
theorem evalMulCover_g1_mem_hermitianParam_of_ringEquiv (sk : ImprovedPrivateKey K p n hK r₁ r₂)
    (h2 : (2 : K) ≠ 0) (σ : K ≃+* K) (hf : sk.f = σ.toAddEquiv) (Q₁ : BlockIndex r₁) :
    evalMulCover (keyGen sk).g₁ Q₁ ∈ hermitianParamSubgroup K p n hK := by
  refine evalMulCover_mem_subgroup _ fun i ↦ ?_
  have hw : HermitianTriple.applyAddHom sk.f.toAddMonoidHom (sk.w₁Elem i (Q₁ i)) ∈
      hermitianParamSubgroup K p n hK := by
    rw [hf]
    exact applyAddHom_ringEquiv_mem_hermitianParam hK σ (sk.w₁Elem_mem h2 i (Q₁ i))
  exact mul_mem (mul_mem (inv_mem (sk.τ₁ i.castSucc).2) hw) (sk.τ₁ i.succ).2

end CorrectnessProofs

section SecurityAnalysis

variable {K : Type*} [Field K] {p n : ℕ} [ExpChar K p] [Finite K]
  {hK : Nat.card K = (p ^ n) ^ 2} {s₁ s₂ : ℕ} {r₁ : Fin s₁ → ℕ} {r₂ : Fin s₂ → ℕ}

/-- Attack 1 (`paper.md` L206): the joint nonce space `Q = (Q₁, Q₂)` has exact cardinality
`q² · q = q³`. -/
theorem natCard_nonceSpace (sk : ImprovedPrivateKey K p n hK r₁ r₂) :
    Nat.card (NonceSpace r₁ r₂) = (p ^ n) ^ 3 := by
  rw [Nat.card_prod, sk.β₁.natCard_blockIndex_eq, sk.β₂.natCard_blockIndex_eq,
    hK, natCard_hermitianTraceZero hK]
  ring

/-- Attack 1 (`paper.md` L206): observing `y₁ ∈ H(P_∞)` alone yields zero information about `Q`,
because every candidate nonce `Q'` corresponds to a unique plaintext `x' ∈ H(P_∞)` satisfying
`a'(Q') · x' = y₁`. -/
theorem y1_perfect_hiding_unique_plaintext (sk : ImprovedPrivateKey K p n hK r₁ r₂)
    (y₁ : hermitianParamSubgroup K p n hK) (Q' : NonceSpace r₁ r₂) :
    ∃! x' : hermitianParamSubgroup K p n hK, evalA (keyGen sk) Q' * x'.1 = y₁.1 := by
  have ha₁ : evalMulCover (keyGen sk).a₁ Q'.1 ∈ hermitianParamSubgroup K p n hK :=
    evalMulCover_mem_subgroup _ fun i ↦ (sk.a₁ i (Q'.1 i)).2
  have ha₂ : evalMulCover (keyGen sk).a₂ Q'.2 ∈ hermitianParamSubgroup K p n hK :=
    evalMulCover_mem_subgroup _ fun i ↦ (sk.a₂ i (Q'.2 i)).2
  have ha : evalA (keyGen sk) Q' ∈ hermitianParamSubgroup K p n hK := mul_mem ha₁ ha₂
  refine ⟨⟨(evalA (keyGen sk) Q')⁻¹ * y₁.1, mul_mem (inv_mem ha) y₁.2⟩, by simp, ?_⟩
  rintro x' hx'
  ext1
  exact eq_inv_mul_of_mul_eq hx'

/-- `recoverNonce` depends solely on ciphertext components `(y₂, y₃)`, independent of `y₁`. -/
theorem recoverNonce_eq_of_y2_y3_eq (sk : ImprovedPrivateKey K p n hK r₁ r₂)
    (pk : ImprovedPublicKey K p n r₁ r₂) {ct ct' : ImprovedCiphertext K p n}
    (h2 : ct.y₂ = ct'.y₂) (h3 : ct.y₃ = ct'.y₃) :
    recoverNonce sk pk ct = recoverNonce sk pk ct' := by
  have hD : step8D sk ct = step8D sk ct' := by unfold step8D; rw [h2]
  have hG : step8G sk ct = step8G sk ct' := by unfold step8G; rw [h3]
  have hD' : step8D' sk ct = step8D' sk ct' := by unfold step8D'; rw [hD, hG]
  have hQ1 : step9Q1 sk ct = step9Q1 sk ct' := by unfold step9Q1; rw [hD']
  have hY2 : step10Y2 sk pk ct = step10Y2 sk pk ct' := by unfold step10Y2; rw [hQ1, h2]
  have hY3 : step10Y3 sk pk ct = step10Y3 sk pk ct' := by unfold step10Y3; rw [hQ1, h3]
  have hD1 : step10D1 sk pk ct = step10D1 sk pk ct' := by unfold step10D1; rw [hY2]
  have hG1 : step10G1 sk pk ct = step10G1 sk pk ct' := by unfold step10G1; rw [hY3]
  have hD2 : step10D2 sk pk ct = step10D2 sk pk ct' := by unfold step10D2; rw [hD1, hG1]
  unfold recoverNonce
  rw [hQ1, hD2]

/-- Attacks 2 & 3 (`paper.md` L208–213): the ciphertext pair `(y₂(Q), y₃(Q))` is unconditionally
injective on the `q³`-element nonce space `Q = (Q₁, Q₂)`. -/
theorem evalY2Y3_injective (sk : ImprovedPrivateKey K p n hK r₁ r₂) :
    Function.Injective (fun Q : NonceSpace r₁ r₂ ↦
      (evalY2 (keyGen sk) Q, evalY3 (keyGen sk) Q)) := by
  intro Q Q' hEq
  have h2 : evalY2 (keyGen sk) Q = evalY2 (keyGen sk) Q' := congrArg Prod.fst hEq
  have h3 : evalY3 (keyGen sk) Q = evalY3 (keyGen sk) Q' := congrArg Prod.snd hEq
  have hrec := recoverNonce_eq_of_y2_y3_eq sk (keyGen sk)
    (ct := encrypt (keyGen sk) 1 Q) (ct' := encrypt (keyGen sk) 1 Q') h2 h3
  rw [recoverNonce_encrypt, recoverNonce_encrypt] at hrec
  exact Option.some.inj hrec

/-- Formalization Note (Attack 3, `paper.md` L211–213): `y₃` alone is not unconditionally
injective in `Q₁` or `Q₂` if the random covers `w₁, w₂` have collisions (e.g., if `w₁` is
constant across indices, changing `Q₁` leaves `y₃` unchanged), whereas `(y₂, y₃)` is always
injective by `evalY2Y3_injective`. -/
theorem evalY3_eq_of_w_eq (sk : ImprovedPrivateKey K p n hK r₁ r₂)
    {Q Q' : NonceSpace r₁ r₂}
    (hw₁ : ∀ i : Fin s₁, sk.w₁b i (Q.1 i) = sk.w₁b i (Q'.1 i) ∧
      sk.w₁d i (Q.1 i) = sk.w₁d i (Q'.1 i))
    (hw₂ : ∀ i : Fin s₂, sk.w₂b i (Q.2 i) = sk.w₂b i (Q'.2 i) ∧
      sk.w₂d i (Q.2 i) = sk.w₂d i (Q'.2 i)) :
    evalY3 (keyGen sk) Q = evalY3 (keyGen sk) Q' := by
  unfold evalY3
  congr 1
  · refine evalMulCover_congr fun i ↦ ?_
    obtain ⟨hb, hd⟩ := hw₁ i
    simp [keyGen, ImprovedPrivateKey.w₁Elem, hb, hd]
  · congr 1
    refine evalMulCover_congr fun i ↦ ?_
    obtain ⟨hb, hd⟩ := hw₂ i
    simp [keyGen, ImprovedPrivateKey.w₂Elem, hb, hd]

/-- Attacks 2 & 3 (`paper.md` L208–213): `y₂` and `y₃` genuinely couple `Q₁` and `Q₂` — changing
`Q₂` to any `Q₂'` with `∑ w₂b(Q₂) ≠ ∑ w₂b(Q₂')` strictly changes both `y₂(Q₁, Q₂)` and
`y₃(Q₁, Q₂)` for every fixed `Q₁`. -/
theorem y2_y3_coupled_in_Q2 (sk : ImprovedPrivateKey K p n hK r₁ r₂)
    (Q₁ : BlockIndex r₁) {Q₂ Q₂' : BlockIndex r₂}
    (hw₂ : (∑ i : Fin s₂, sk.w₂b i (Q₂ i)) ≠ ∑ i : Fin s₂, sk.w₂b i (Q₂' i)) :
    evalY2 (keyGen sk) (Q₁, Q₂) ≠ evalY2 (keyGen sk) (Q₁, Q₂') ∧
      evalY3 (keyGen sk) (Q₁, Q₂) ≠ evalY3 (keyGen sk) (Q₁, Q₂') := by
  refine ⟨fun heq ↦ hw₂ ?_, fun heq ↦ hw₂ ?_⟩
  · have hD := congrArg (fun y ↦ (HermitianTriple.affineProj
        ((HermitianCircle.mk ((sk.t₁ 0).1 * y) *
          (HermitianCircle.mk (sk.t₂ (Fin.last s₂)).1)⁻¹).toTriple)).b) heq
    have h1 := congrArg AffineTripleBase.b (step8D_affine sk 1 (Q₁, Q₂))
    have h2 := congrArg AffineTripleBase.b (step8D_affine sk 1 (Q₁, Q₂'))
    change (HermitianTriple.affineProj (step8D sk (encrypt (keyGen sk) 1 (Q₁, Q₂)))).b =
      (HermitianTriple.affineProj (step8D sk (encrypt (keyGen sk) 1 (Q₁, Q₂')))).b at hD
    rw [h1, h2] at hD
    exact add_left_cancel hD
  · have hG := congrArg (fun y ↦ (HermitianTriple.affineProj
        ((HermitianCircle.mk ((sk.τ₁ 0).1 * y) *
          (HermitianCircle.mk (sk.τ₂ (Fin.last s₂)).1)⁻¹).toTriple)).b) heq
    have h1 := congrArg AffineTripleBase.b (step8G_affine sk 1 (Q₁, Q₂))
    have h2 := congrArg AffineTripleBase.b (step8G_affine sk 1 (Q₁, Q₂'))
    change (HermitianTriple.affineProj (step8G sk (encrypt (keyGen sk) 1 (Q₁, Q₂)))).b =
      (HermitianTriple.affineProj (step8G sk (encrypt (keyGen sk) 1 (Q₁, Q₂')))).b at hG
    rw [h1, h2] at hG
    exact add_left_cancel (sk.f.injective hG)

/-- Attack 3 (`paper.md` L211–213): similarly, changing `Q₁` to any `Q₁'` with
`∑ w₁b(Q₁) ≠ ∑ w₁b(Q₁')` strictly changes `y₃(Q₁, Q₂)` for every fixed `Q₂`. -/
theorem y3_coupled_in_Q1 (sk : ImprovedPrivateKey K p n hK r₁ r₂)
    {Q₁ Q₁' : BlockIndex r₁} (Q₂ : BlockIndex r₂)
    (hw₁ : (∑ i : Fin s₁, sk.w₁b i (Q₁ i)) ≠ ∑ i : Fin s₁, sk.w₁b i (Q₁' i)) :
    evalY3 (keyGen sk) (Q₁, Q₂) ≠ evalY3 (keyGen sk) (Q₁', Q₂) := by
  intro heq
  apply hw₁
  have hG := congrArg (fun y ↦ (HermitianTriple.affineProj
      ((HermitianCircle.mk ((sk.τ₁ 0).1 * y) *
        (HermitianCircle.mk (sk.τ₂ (Fin.last s₂)).1)⁻¹).toTriple)).b) heq
  have h1 := congrArg AffineTripleBase.b (step8G_affine sk 1 (Q₁, Q₂))
  have h2 := congrArg AffineTripleBase.b (step8G_affine sk 1 (Q₁', Q₂))
  change (HermitianTriple.affineProj (step8G sk (encrypt (keyGen sk) 1 (Q₁, Q₂)))).b =
    (HermitianTriple.affineProj (step8G sk (encrypt (keyGen sk) 1 (Q₁', Q₂)))).b at hG
  rw [h1, h2] at hG
  exact add_right_cancel (sk.f.injective hG)

/-- Attack 4 (`paper.md` L214–215): exact cardinality of the masking-element domain `H(P_∞) \ Z`
from which each `t_{i(k)}, τ_{i(k)}` is drawn equals `q³(q² - 1) - q`. -/
theorem natCard_maskingSpace (hK : Nat.card K = (p ^ n) ^ 2) :
    Nat.card {g : hermitianParamSubgroup K p n hK // ¬ (g.1.a = 1 ∧ g.1.b = 0)} =
      (p ^ n) ^ 3 * ((p ^ n) ^ 2 - 1) - p ^ n := by
  classical
  have : Fintype K := Fintype.ofFinite K
  have : Finite (HermitianTriple K p n) :=
    Finite.of_injective (fun g : HermitianTriple K p n ↦ (g.a, g.b, g.c)) (by
      intro g₁ g₂ h
      exact HermitianTriple.ext (congrArg Prod.fst h) (congrArg (fun u ↦ u.2.1) h)
        (congrArg (fun u ↦ u.2.2) h))
  have : Fintype (hermitianParamSubgroup K p n hK) := Fintype.ofFinite _
  let Zsub : Finset (hermitianParamSubgroup K p n hK) :=
    Finset.univ.filter fun g ↦ g.1.a = 1 ∧ g.1.b = 0
  have hZcard : Zsub.card = p ^ n := by
    let e : hermitianTraceZero K p n ≃ {g : hermitianParamSubgroup K p n hK // g ∈ Zsub} :=
      { toFun := fun c ↦
          ⟨⟨⟨1, 0, c.1⟩, by
            rw [mem_hermitianParamSubgroup]
            dsimp only
            rw [zero_pow (Nat.succ_ne_zero _)]
            exact mem_hermitianTraceZero.mp c.2⟩, by simp [Zsub]⟩
        invFun := fun g ↦
          ⟨g.1.1.c, by
            have hg := g.1.2
            have hb : g.1.1.b = 0 := (Finset.mem_filter.mp g.2).2.2
            rw [mem_hermitianTraceZero]
            rw [mem_hermitianParamSubgroup, hb, zero_pow (Nat.succ_ne_zero _)] at hg
            exact hg⟩
        left_inv := fun c ↦ by ext; rfl
        right_inv := fun g ↦ by
          have ha : g.1.1.a = 1 := (Finset.mem_filter.mp g.2).2.1
          have hb : g.1.1.b = 0 := (Finset.mem_filter.mp g.2).2.2
          ext <;> simp [ha, hb] }
    have h1 := Nat.card_congr e
    rw [natCard_hermitianTraceZero hK, Nat.card_eq_fintype_card, Fintype.card_coe] at h1
    exact h1.symm
  have hcomp :
      Nat.card {g : hermitianParamSubgroup K p n hK // ¬ (g.1.a = 1 ∧ g.1.b = 0)} =
        (Finset.univ \ Zsub).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext g
    simp [Zsub]
  rw [hcomp, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hZcard,
    ← Nat.card_eq_fintype_card, natCard_hermitianParamSubgroup hK]

end SecurityAnalysis

section NonVacuityWitness

/-- Unconditional non-degenerate non-vacuity witness for `ImprovedPrivateKey`, `keyGen`,
`encrypt`, and `decryptOpt` over `K = GaloisField 3 2` (`p = 3, n = 1, q = 3`, `|K| = 9`,
`|H(P_∞)| = 216`, `|Z| = 3`), with a 2-block logarithmic signature `β₁` of type `(3, 3)`, a
non-identity additive bijection `f ≠ id`, non-central masking elements `t_i, τ_i ∈ H(P_∞) \ Z`,
non-constant secret covers `w₁, w₂` exhibiting genuine `(Q₁, Q₂)` coupling, and a non-identity
plaintext `x ≠ 1` round-tripping through encryption and decryption. -/
theorem exists_nontrivial_improvedScheme :
    ∃ (hK : Nat.card (GaloisField 3 2) = (3 ^ 1) ^ 2)
      (sk : ImprovedPrivateKey (GaloisField 3 2) 3 1 hK ![3, 3] ![3])
      (x : hermitianParamSubgroup (GaloisField 3 2) 3 1 hK)
      (Q Q' : NonceSpace ![3, 3] ![3]),
      sk.f ≠ AddEquiv.refl (GaloisField 3 2) ∧
      x.1 ≠ 1 ∧
      Q.1 = Q'.1 ∧
      Q.2 ≠ Q'.2 ∧
      evalY2 (keyGen sk) Q ≠ evalY2 (keyGen sk) Q' ∧
      evalY3 (keyGen sk) Q ≠ evalY3 (keyGen sk) Q' ∧
      decryptOpt sk (keyGen sk) (encrypt (keyGen sk) x.1 Q) = some x.1 := by
  classical
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fintype (GaloisField 3 2) := Fintype.ofFinite _
  have : Fintype (hermitianTraceZero (GaloisField 3 2) 3 1) := Fintype.ofFinite _
  have hK : Nat.card (GaloisField 3 2) = (3 ^ 1) ^ 2 := by
    rw [GaloisField.card 3 2 (by omega)]
    norm_num
  have h2 : (2 : GaloisField 3 2) ≠ 0 := by
    intro h2z
    have h3 : (3 : GaloisField 3 2) = 0 := CharP.cast_eq_zero (GaloisField 3 2) 3
    have h1 : (1 : GaloisField 3 2) = 0 := by linear_combination h3 - h2z
    exact one_ne_zero h1
  have hfinrank : Module.finrank (ZMod 3) (GaloisField 3 2) = 2 := by
    have hcard := Module.card_eq_pow_finrank (K := ZMod 3) (V := GaloisField 3 2)
    rw [← Nat.card_eq_fintype_card, ZMod.card, GaloisField.card 3 2 (by omega)] at hcard
    exact (Nat.pow_right_injective (by omega : 2 ≤ 3) hcard).symm
  let bK : Module.Basis (Fin 2) (ZMod 3) (GaloisField 3 2) :=
    Module.finBasisOfFinrankEq (ZMod 3) (GaloisField 3 2) hfinrank
  let eTwo : (Fin 2 → ZMod 3) ≃+ ZMod 3 × ZMod 3 :=
    { toFun := fun f ↦ (f 0, f 1)
      invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun f ↦ by
        funext i
        fin_cases i <;> rfl
      right_inv := fun p ↦ by rcases p with ⟨a, b⟩; rfl
      map_add' := fun f g ↦ rfl }
  let φK : GaloisField 3 2 ≃+ ZMod 3 × ZMod 3 :=
    bK.equivFun.toAddEquiv.trans eTwo
  let e3 : Fin 3 ≃ ZMod 3 := (ZMod.finEquiv 3).toEquiv
  let β₁ : AddLogSignature (GaloisField 3 2) ![3, 3] :=
    AddLogSignature.ofAddProdEquiv φK e3 e3
  have hZcard : Fintype.card (hermitianTraceZero (GaloisField 3 2) 3 1) = 3 := by
    rw [← Nat.card_eq_fintype_card, natCard_hermitianTraceZero hK]
    norm_num
  let eZ : Fin 3 ≃ hermitianTraceZero (GaloisField 3 2) 3 1 :=
    (Fintype.equivFinOfCardEq hZcard).symm
  let β₂ : AddLogSignature (hermitianTraceZero (GaloisField 3 2) 3 1) ![3] :=
    { block := fun i j ↦ eZ (Fin.cast (by fin_cases i; rfl) j)
      decode := fun g i ↦ Fin.cast (by fin_cases i; rfl) (eZ.symm g)
      eval_decode := fun g ↦ by
        rw [evalAddCover_eq_sum, Fin.sum_univ_one]
        simp
      decode_eval := fun q ↦ by
        funext i
        fin_cases i
        rw [evalAddCover_eq_sum, Fin.sum_univ_one]
        exact Fin.ext (by dsimp; rw [eZ.symm_apply_apply]; rfl) }
  let g₀ : hermitianParamSubgroup (GaloisField 3 2) 3 1 hK :=
    hermitianOddCharEquiv hK h2 (Units.mk0 (-1) (neg_ne_zero.mpr one_ne_zero), 1, 0)
  have hg₀_b : g₀.1.b = 1 := by
    simp [g₀, hermitianOddCharEquiv_apply_val]
  have hg₀_not_center : ¬ (g₀.1.a = 1 ∧ g₀.1.b = 0) := by
    rintro ⟨_, hb⟩
    exact one_ne_zero (hg₀_b.symm.trans hb)
  have hg₀_ne_one : g₀.1 ≠ 1 := by
    intro h1
    exact one_ne_zero (hg₀_b.symm.trans (congrArg HermitianTriple.b h1))
  let sk : ImprovedPrivateKey (GaloisField 3 2) 3 1 hK ![3, 3] ![3] :=
    { f := AddEquiv.neg (GaloisField 3 2)
      β₁ := β₁
      β₂ := β₂
      a₁ := fun _ _ ↦ g₀
      a₂ := fun _ _ ↦ g₀
      w₁b := fun _ j ↦ if j.1 = 0 then 0 else 1
      w₁d := fun _ _ ↦ 0
      w₂b := fun _ j ↦ if j.1 = 0 then 0 else 1
      w₂d := fun _ _ ↦ 0
      t₁ := fun _ ↦ g₀
      t₂ := fun _ ↦ g₀
      ht_link := rfl
      ht₁_not_center := fun _ ↦ hg₀_not_center
      ht₂_not_center := fun _ ↦ hg₀_not_center
      τ₁ := fun _ ↦ g₀
      τ₂ := fun _ ↦ g₀
      hτ_link := rfl
      hτ₁_not_center := fun _ ↦ hg₀_not_center
      hτ₂_not_center := fun _ ↦ hg₀_not_center }
  let Q₁ : BlockIndex ![3, 3] := fun i ↦ ⟨0, by fin_cases i <;> decide⟩
  let Q₂ : BlockIndex ![3] := fun i ↦ ⟨0, by fin_cases i; decide⟩
  let Q₂' : BlockIndex ![3] := fun i ↦ ⟨1, by fin_cases i; decide⟩
  have hf_ne : sk.f ≠ AddEquiv.refl (GaloisField 3 2) := by
    intro heq
    have h1 : (AddEquiv.neg (GaloisField 3 2)) (1 : GaloisField 3 2) =
        (AddEquiv.refl (GaloisField 3 2)) (1 : GaloisField 3 2) :=
      DFunLike.congr_fun heq 1
    simp only [AddEquiv.neg_apply, AddEquiv.refl_apply] at h1
    exact h2 (by linear_combination -h1)
  have hQ₂_ne : Q₂ ≠ Q₂' := by
    intro h
    have h0 := congrFun h ⟨0, by decide⟩
    simp [Q₂, Q₂'] at h0
  have hw₂_ne :
      (∑ i : Fin 1, sk.w₂b i (Q₂ i)) ≠ ∑ i : Fin 1, sk.w₂b i (Q₂' i) := by
    simp [sk, Q₂, Q₂']
  obtain ⟨hy2_ne, hy3_ne⟩ := y2_y3_coupled_in_Q2 sk Q₁ hw₂_ne
  exact ⟨hK, sk, g₀, (Q₁, Q₂), (Q₁, Q₂'), hf_ne, hg₀_ne_one, rfl, hQ₂_ne, hy2_ne, hy3_ne,
    decryptOpt_encrypt sk g₀.1 (Q₁, Q₂)⟩

end NonVacuityWitness

end Papers.arxiv_2504_10747
