module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dar-jen Chang, Suranjan Gautam,
   "Correctness of Extended RSA Public Key Cryptosystem", arXiv:2512.24531 (v1),
   https://arxiv.org/abs/2512.24531v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24531.NumberTheory
import Mathlib.Tactic

/-!
# Extended RSA Public Key Encryption Scheme and Correctness

This module formalizes the encryption and decryption functions of the generalized and extended RSA
public key encryption schemes, the equivalence of their correctness formulations, the main theorem
establishing correctness on $\Phi\text{-set}(N)$, the squarefree and distinct-prime corollaries
(including classical RSA), concrete worked examples for $N = 10$ and $N = 20$, and the general
necessity of membership in $\Phi\text{-set}(N)$ for RSA correctness when $e > 1$, from Sections 1,
6, and 7.1 of Dar-jen Chang and Suranjan Gautam, *"Correctness of Extended RSA Public Key
Cryptosystem"* (`arXiv:2512.24531v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_24531.rsaEnc`, `Papers.arxiv_2512_24531.rsaDec`: RSA encryption
  $m \mapsto m^e \bmod N$ and decryption $c \mapsto c^d \bmod N$.
- `Papers.arxiv_2512_24531.exists_unique_private_exponent`: existence and uniqueness of the
  private exponent $d \in [1, \phi(N))$ satisfying $e d \equiv 1 \pmod{\phi(N)}$ when
  $1 \leq e < \phi(N)$ and $\gcd(e, \phi(N)) = 1$.
- `Papers.arxiv_2512_24531.rsaDec_rsaEnc_modEq`,
  `Papers.arxiv_2512_24531.rsaDec_rsaEnc_modEq_iff`,
  `Papers.arxiv_2512_24531.rsaDec_rsaEnc_eq_iff_modEq`: equivalence of the correctness
  formulations $\mathrm{Dec}(\mathrm{Enc}(m)) \equiv m \pmod{N}$,
  $(m^e)^d \equiv m \pmod{N}$, and exact recovery $\mathrm{Dec}(\mathrm{Enc}(m)) = m$ for $m < N$.
- `Papers.arxiv_2512_24531.exists_mul_totient_add_one`,
  `Papers.arxiv_2512_24531.exists_mul_totient_add_one_of_le`,
  `Papers.arxiv_2512_24531.pow_mul_totient_add_one_modEq_gcd`,
  `Papers.arxiv_2512_24531.pow_mul_totient_add_one_modEq_div_gcd`: key decomposition
  $e d = k \phi(N) + 1$ and the intermediate congruences modulo $P = \gcd(m, N)$ and
  $Q = N / \gcd(m, N)$.
- `Papers.arxiv_2512_24531.extended_rsa_correctness`,
  `Papers.arxiv_2512_24531.extended_rsa_rsaDec_rsaEnc_modEq`,
  `Papers.arxiv_2512_24531.extended_rsa_rsaDec_rsaEnc_eq`,
  `Papers.arxiv_2512_24531.generalized_rsa_correctness`: correctness of the extended and
  generalized RSA encryption schemes for all plaintexts $m \in \Phi\text{-set}(N)$.
- `Papers.arxiv_2512_24531.corollary_extended_rsa`,
  `Papers.arxiv_2512_24531.corollary_extended_rsa_finset`,
  `Papers.arxiv_2512_24531.corollary_extended_rsa_squarefree`,
  `Papers.arxiv_2512_24531.classical_rsa_correctness`: correctness for all $1 \leq m \leq N$
  when $N$ is a product of distinct primes, squarefree, or a product $p q$ of two distinct primes.
- `Papers.arxiv_2512_24531.example_10_totient`, `Papers.arxiv_2512_24531.example_10_keys`,
  `Papers.arxiv_2512_24531.example_10_correctness`,
  `Papers.arxiv_2512_24531.example_10_dec_enc`: worked classical RSA example for $N = 10$,
  $e = 3$, $d = 7$.
- `Papers.arxiv_2512_24531.example_20_phiSet`,
  `Papers.arxiv_2512_24531.example_20_bigPhiSet`,
  `Papers.arxiv_2512_24531.example_20_totient`, `Papers.arxiv_2512_24531.example_20_keys`,
  `Papers.arxiv_2512_24531.example_20_correctness_on_bigPhiSet`,
  `Papers.arxiv_2512_24531.example_20_complement`,
  `Papers.arxiv_2512_24531.example_20_failures`,
  `Papers.arxiv_2512_24531.example_20_correctness_iff`: worked extended RSA example for $N = 20$,
  $e = 3$, $d = 3$, including explicit failure witnesses on $\{2, 6, 10, 14, 18\}$.
- `Papers.arxiv_2512_24531.mem_bigPhiSet_of_pow_pow_modEq`,
  `Papers.arxiv_2512_24531.extended_rsa_correctness_iff_mem_bigPhiSet`: proof of the necessity
  condition conjectured in Section 7.1, showing that for $e > 1$ and $d \geq 1$,
  $(m^e)^d \equiv m \pmod{N}$ holds for $1 \leq m \leq N$ if and only if $m \in \Phi\text{-set}(N)$.

## Source correspondence

- Section 1 (`section-1`, `subsection-1`, `def-generalized-rsa`, `subsection-1-4`,
  `def-generalized-rsa-2`, `eq-correctness`, `def-generalized-rsa-2-2-5`, `main.tex:485-526`):
  `rsaEnc`, `rsaEnc_def`, `rsaEnc_lt`, `rsaEnc_modEq`, `rsaDec`, `rsaDec_def`, `rsaDec_lt`,
  `rsaDec_modEq`, `exists_unique_private_exponent`, `rsaDec_rsaEnc_modEq`,
  `rsaDec_rsaEnc_modEq_iff`, `rsaDec_rsaEnc_eq_iff_modEq`.
- Section 6 (`section-6`, `def-extended-rsa`, `extended-rsa-correctness`,
  `corollary-extended-rsa`, `section-6-11`, `section-6-12`, `main.tex:810-954`):
  `exists_mul_totient_add_one`, `exists_mul_totient_add_one_of_le`,
  `pow_mul_totient_add_one_modEq_gcd`, `pow_mul_totient_add_one_modEq_div_gcd`,
  `extended_rsa_correctness`, `extended_rsa_rsaDec_rsaEnc_modEq`,
  `extended_rsa_rsaDec_rsaEnc_eq`, `generalized_rsa_correctness`, `corollary_extended_rsa`,
  `corollary_extended_rsa_finset`, `corollary_extended_rsa_squarefree`, `classical_rsa_correctness`,
  `example_10_totient`, `example_10_keys`, `example_10_correctness`, `example_10_dec_enc`,
  `example_20_phiSet`, `example_20_bigPhiSet`, `example_20_totient`, `example_20_keys`,
  `example_20_correctness_on_bigPhiSet`, `example_20_complement`, `example_20_failures`,
  `example_20_correctness_iff`.
- Subsection 7.1 (`subsection-7-1`, `main.tex:968-973`):
  `mem_bigPhiSet_of_pow_pow_modEq`, `extended_rsa_correctness_iff_mem_bigPhiSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_24531

/-! ### Section 1: Introduction and Definitions of Generalized RSA -/

/-- The RSA encryption function $\mathrm{Enc}(m) = m^e \bmod N$ with modulus $N$ and public
exponent $e$. -/
@[expose]
def rsaEnc (N e m : ℕ) : ℕ :=
  m ^ e % N

/-- Unfolding lemma for `rsaEnc`. -/
theorem rsaEnc_def (N e m : ℕ) : rsaEnc N e m = m ^ e % N :=
  rfl

/-- For any positive modulus $N$, the encrypted ciphertext $\mathrm{Enc}(m)$ is strictly less than
$N$. -/
@[simp]
theorem rsaEnc_lt {N : ℕ} (hN : 0 < N) (e m : ℕ) : rsaEnc N e m < N :=
  Nat.mod_lt (m ^ e) hN

/-- The encrypted ciphertext $\mathrm{Enc}(m)$ is congruent to $m^e$ modulo $N$. -/
@[simp]
theorem rsaEnc_modEq (N e m : ℕ) : rsaEnc N e m ≡ m ^ e [MOD N] :=
  Nat.mod_modEq (m ^ e) N

/-- The RSA decryption function $\mathrm{Dec}(c) = c^d \bmod N$ with modulus $N$ and private
exponent $d$. -/
@[expose]
def rsaDec (N d c : ℕ) : ℕ :=
  c ^ d % N

/-- Unfolding lemma for `rsaDec`. -/
theorem rsaDec_def (N d c : ℕ) : rsaDec N d c = c ^ d % N :=
  rfl

/-- For any positive modulus $N$, the decrypted output $\mathrm{Dec}(c)$ is strictly less than
$N$. -/
@[simp]
theorem rsaDec_lt {N : ℕ} (hN : 0 < N) (d c : ℕ) : rsaDec N d c < N :=
  Nat.mod_lt (c ^ d) hN

/-- The decrypted output $\mathrm{Dec}(c)$ is congruent to $c^d$ modulo $N$. -/
@[simp]
theorem rsaDec_modEq (N d c : ℕ) : rsaDec N d c ≡ c ^ d [MOD N] :=
  Nat.mod_modEq (c ^ d) N

/-- Given a public exponent $e$ satisfying $1 \leq e < \phi(N)$ and $\gcd(e, \phi(N)) = 1$, there
exists a unique private exponent $d$ with $1 \leq d < \phi(N)$ such that
$e d \equiv 1 \pmod{\phi(N)}$. -/
theorem exists_unique_private_exponent {N e : ℕ} (he_pos : 1 ≤ e) (he_lt : e < Nat.totient N)
    (hcop : Nat.gcd e (Nat.totient N) = 1) :
    ∃! d, 1 ≤ d ∧ d < Nat.totient N ∧ e * d ≡ 1 [MOD Nat.totient N] := by
  set φ := Nat.totient N
  have hφ_gt : 1 < φ := by omega
  have : NeZero φ := ⟨by omega⟩
  let u : (ZMod φ)ˣ := ZMod.unitOfCoprime e hcop
  let d : ℕ := ((u⁻¹ : (ZMod φ)ˣ) : ZMod φ).val
  have hd_lt : d < φ := ZMod.val_lt _
  have hed : e * d ≡ 1 [MOD φ] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    have he_cast : (e : ZMod φ) = (u : ZMod φ) := rfl
    have hd_cast : (d : ZMod φ) = ((u⁻¹ : (ZMod φ)ˣ) : ZMod φ) :=
      ZMod.natCast_zmod_val _
    rw [he_cast, hd_cast, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hd_pos : 1 ≤ d := by
    by_contra h
    have hd0 : d = 0 := by omega
    have h01 : 0 ≡ 1 [MOD φ] := by simpa [hd0] using hed
    have hmod : 0 % φ = 1 % φ := h01
    rw [Nat.zero_mod, Nat.mod_eq_of_lt hφ_gt] at hmod
    omega
  refine ⟨d, ⟨hd_pos, hd_lt, hed⟩, ?_⟩
  rintro d' ⟨_, hd'_lt, hed'⟩
  have hcancel : d' ≡ d [MOD φ] :=
    Nat.ModEq.cancel_left_of_coprime (Nat.coprime_comm.mp hcop) (hed'.trans hed.symm)
  have hmod : d' % φ = d % φ := hcancel
  rwa [Nat.mod_eq_of_lt hd'_lt, Nat.mod_eq_of_lt hd_lt] at hmod

/-- Applying decryption after encryption yields a value congruent to $(m^e)^d$ modulo $N$. -/
theorem rsaDec_rsaEnc_modEq (N e d m : ℕ) :
    rsaDec N d (rsaEnc N e m) ≡ (m ^ e) ^ d [MOD N] :=
  (rsaDec_modEq N d (rsaEnc N e m)).trans ((rsaEnc_modEq N e m).pow d)

/-- Equivalence of the two modular correctness formulations:
$\mathrm{Dec}(\mathrm{Enc}(m)) \equiv m \pmod{N}$ if and only if $(m^e)^d \equiv m \pmod{N}$. -/
theorem rsaDec_rsaEnc_modEq_iff (N e d m : ℕ) :
    rsaDec N d (rsaEnc N e m) ≡ m [MOD N] ↔ (m ^ e) ^ d ≡ m [MOD N] :=
  ⟨fun h ↦ (rsaDec_rsaEnc_modEq N e d m).symm.trans h,
    fun h ↦ (rsaDec_rsaEnc_modEq N e d m).trans h⟩

/-- For any plaintext $m < N$, decryption recovers $m$ on the nose
($\mathrm{Dec}(\mathrm{Enc}(m)) = m$) if and only if $(m^e)^d \equiv m \pmod{N}$. -/
theorem rsaDec_rsaEnc_eq_iff_modEq {N e d m : ℕ} (hm : m < N) :
    rsaDec N d (rsaEnc N e m) = m ↔ (m ^ e) ^ d ≡ m [MOD N] := by
  rw [← rsaDec_rsaEnc_modEq_iff]
  have hN : 0 < N := by omega
  have hlt : rsaDec N d (rsaEnc N e m) < N := rsaDec_lt hN d (rsaEnc N e m)
  refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
  have hmod : rsaDec N d (rsaEnc N e m) % N = m % N := h
  rwa [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hm] at hmod

/-! ### Section 6: Extended RSA Encryption Scheme and Correctness Proof -/

/-- If $1 \leq e$, $1 \leq d$, and $e d \equiv 1 \pmod{\phi(N)}$, then there exists a natural
number $k$ such that $e d = k \phi(N) + 1$. -/
theorem exists_mul_totient_add_one {N e d : ℕ} (he : 1 ≤ e) (hd : 1 ≤ d)
    (hed : e * d ≡ 1 [MOD Nat.totient N]) :
    ∃ k : ℕ, e * d = k * Nat.totient N + 1 := by
  have hed_pos : 1 ≤ e * d := Nat.mul_pos he hd
  have hdvd : Nat.totient N ∣ e * d - 1 :=
    (Nat.modEq_iff_dvd' hed_pos).mp hed.symm
  rcases hdvd with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  calc
    e * d = (e * d - 1) + 1 := (Nat.sub_add_cancel hed_pos).symm
    _ = Nat.totient N * k + 1 := by rw [hk]
    _ = k * Nat.totient N + 1 := by ring

/-- If $1 \leq e \leq \phi(N)$, $1 \leq d \leq \phi(N)$, and $e d \equiv 1 \pmod{\phi(N)}$, then
there exists a natural number $k < \phi(N)$ such that $e d = k \phi(N) + 1$. -/
theorem exists_mul_totient_add_one_of_le {N e d : ℕ}
    (he1 : 1 ≤ e) (he2 : e ≤ Nat.totient N)
    (hd1 : 1 ≤ d) (hd2 : d ≤ Nat.totient N)
    (hed : e * d ≡ 1 [MOD Nat.totient N]) :
    ∃ k < Nat.totient N, e * d = k * Nat.totient N + 1 := by
  rcases exists_mul_totient_add_one he1 hd1 hed with ⟨k, hk⟩
  have hed_le : e * d ≤ Nat.totient N * Nat.totient N := Nat.mul_le_mul he2 hd2
  have hφ_pos : 0 < Nat.totient N := lt_of_lt_of_le Nat.zero_lt_one (le_trans he1 he2)
  have hk_lt : k < Nat.totient N := by
    by_contra h
    have hge : Nat.totient N ≤ k := Nat.le_of_not_lt h
    have hmul : Nat.totient N * Nat.totient N ≤ k * Nat.totient N :=
      Nat.mul_le_mul_right (Nat.totient N) hge
    omega
  exact ⟨k, hk_lt, hk⟩

/-- For any natural numbers $N, m, k$, $m^{k \phi(N) + 1} \equiv m \pmod{\gcd(m, N)}$. -/
theorem pow_mul_totient_add_one_modEq_gcd (N m k : ℕ) :
    m ^ (k * Nat.totient N + 1) ≡ m [MOD Nat.gcd m N] := by
  have hdvd_m : Nat.gcd m N ∣ m := Nat.gcd_dvd_left m N
  have hdvd_pow : Nat.gcd m N ∣ m ^ (k * Nat.totient N + 1) := by
    rw [pow_succ]
    exact dvd_mul_of_dvd_right hdvd_m _
  exact (Nat.modEq_zero_iff_dvd.mpr hdvd_pow).trans (Nat.modEq_zero_iff_dvd.mpr hdvd_m).symm

/-- For any $m \in \Phi\text{-set}(N)$ and $k \in \mathbb{N}$,
$m^{k \phi(N) + 1} \equiv m \pmod{N / \gcd(m, N)}$. -/
theorem pow_mul_totient_add_one_modEq_div_gcd {N m : ℕ} (hm : m ∈ bigPhiSet N) (k : ℕ) :
    m ^ (k * Nat.totient N + 1) ≡ m [MOD N / Nat.gcd m N] := by
  set P := Nat.gcd m N
  set Q := N / P
  have hcop_PQ : Nat.gcd P Q = 1 := (mem_bigPhiSet.mp hm).2
  have hN : N = P * Q := (Nat.mul_div_cancel' (Nat.gcd_dvd_right m N)).symm
  have htot : Nat.totient N = Nat.totient P * Nat.totient Q :=
    corollary_euler_totient hN hcop_PQ
  have hcop_mQ : Nat.gcd m Q = 1 := gcd_div_gcd_eq_one_of_mem_bigPhiSet hm
  have heuler : m ^ Nat.totient Q ≡ 1 [MOD Q] := euler_theorem hcop_mQ
  have hpow : m ^ (k * Nat.totient N + 1) = (m ^ Nat.totient Q) ^ (k * Nat.totient P) * m := by
    rw [htot, pow_succ, ← pow_mul]
    congr 2
    ring
  rw [hpow]
  simpa using (heuler.pow (k * Nat.totient P)).mul_right m

/-- Correctness of the extended RSA encryption scheme: for any modulus $N$, positive exponents
$1 \leq e$ and $1 \leq d$ satisfying $e d \equiv 1 \pmod{\phi(N)}$, and plaintext
$m \in \Phi\text{-set}(N)$, one has $(m^e)^d \equiv m \pmod{N}$. -/
theorem extended_rsa_correctness {N e d m : ℕ}
    (he : 1 ≤ e) (hd : 1 ≤ d)
    (hed : e * d ≡ 1 [MOD Nat.totient N])
    (hm : m ∈ bigPhiSet N) :
    (m ^ e) ^ d ≡ m [MOD N] := by
  rcases exists_mul_totient_add_one he hd hed with ⟨k, hk⟩
  set P := Nat.gcd m N
  set Q := N / P
  have hcop_PQ : Nat.gcd P Q = 1 := (mem_bigPhiSet.mp hm).2
  have hN : N = P * Q := (Nat.mul_div_cancel' (Nat.gcd_dvd_right m N)).symm
  rw [← pow_mul, hk, congruence_theorem hN hcop_PQ]
  exact ⟨pow_mul_totient_add_one_modEq_gcd N m k, pow_mul_totient_add_one_modEq_div_gcd hm k⟩

/-- Modular decryption-encryption identity $\mathrm{Dec}(\mathrm{Enc}(m)) \equiv m \pmod{N}$ for the
extended RSA encryption scheme on $\Phi\text{-set}(N)$. -/
theorem extended_rsa_rsaDec_rsaEnc_modEq {N e d m : ℕ}
    (he : 1 ≤ e) (hd : 1 ≤ d)
    (hed : e * d ≡ 1 [MOD Nat.totient N])
    (hm : m ∈ bigPhiSet N) :
    rsaDec N d (rsaEnc N e m) ≡ m [MOD N] :=
  (rsaDec_rsaEnc_modEq_iff N e d m).mpr (extended_rsa_correctness he hd hed hm)

/-- Exact decryption recovery $\mathrm{Dec}(\mathrm{Enc}(m)) = m$ for the extended RSA encryption
scheme on plaintexts $m \in \Phi\text{-set}(N)$ with $m < N$. -/
theorem extended_rsa_rsaDec_rsaEnc_eq {N e d m : ℕ}
    (he : 1 ≤ e) (hd : 1 ≤ d)
    (hed : e * d ≡ 1 [MOD Nat.totient N])
    (hm : m ∈ bigPhiSet N) (hlt : m < N) :
    rsaDec N d (rsaEnc N e m) = m :=
  (rsaDec_rsaEnc_eq_iff_modEq hlt).mpr (extended_rsa_correctness he hd hed hm)

/-- Correctness of the generalized RSA encryption scheme: for any public exponent $e$ satisfying
$1 \leq e < \phi(N)$ and $\gcd(e, \phi(N)) = 1$, there exists a unique private exponent
$1 \leq d < \phi(N)$ with $e d \equiv 1 \pmod{\phi(N)}$, and this key pair satisfies
$(m^e)^d \equiv m \pmod{N}$ for every $m \in \Phi\text{-set}(N)$. -/
theorem generalized_rsa_correctness {N e : ℕ}
    (he1 : 1 ≤ e) (he2 : e < Nat.totient N) (hcop : Nat.gcd e (Nat.totient N) = 1) :
    ∃! d, 1 ≤ d ∧ d < Nat.totient N ∧ e * d ≡ 1 [MOD Nat.totient N] ∧
      ∀ m ∈ bigPhiSet N, (m ^ e) ^ d ≡ m [MOD N] := by
  rcases exists_unique_private_exponent he1 he2 hcop with ⟨d, ⟨hd1, hd2, hed⟩, huniq⟩
  refine ⟨d, ⟨hd1, hd2, hed, fun m hm ↦ extended_rsa_correctness he1 hd1 hed hm⟩, ?_⟩
  rintro d' ⟨hd'1, hd'2, hed', _⟩
  exact huniq d' ⟨hd'1, hd'2, hed'⟩

/-- If $N = \prod_{i \in s} p_i$ is a product of pairwise distinct prime numbers, then the
extended RSA correctness condition $(m^e)^d \equiv m \pmod{N}$ holds for all integers
$1 \leq m \leq N$. -/
theorem corollary_extended_rsa {ι : Type*} {N e d m : ℕ}
    (s : Finset ι) (p : ι → ℕ)
    (hp : ∀ i ∈ s, (p i).Prime) (hinj : Set.InjOn p s)
    (hN : N = ∏ i ∈ s, p i)
    (he : 1 ≤ e) (hd : 1 ≤ d)
    (hed : e * d ≡ 1 [MOD Nat.totient N])
    (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    (m ^ e) ^ d ≡ m [MOD N] := by
  have hm : m ∈ bigPhiSet N := by
    rw [(phi_set_theorem s p hp hinj hN).2, Finset.mem_Icc]
    exact ⟨hm1, hmN⟩
  exact extended_rsa_correctness he hd hed hm

/-- If $N = \prod_{p \in s} p$ is a product over a finite set of prime numbers, then the extended
RSA correctness condition $(m^e)^d \equiv m \pmod{N}$ holds for all integers $1 \leq m \leq N$. -/
theorem corollary_extended_rsa_finset {N e d m : ℕ}
    {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (hN : N = ∏ p ∈ s, p)
    (he : 1 ≤ e) (hd : 1 ≤ d)
    (hed : e * d ≡ 1 [MOD Nat.totient N])
    (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    (m ^ e) ^ d ≡ m [MOD N] := by
  have hm : m ∈ bigPhiSet N := by
    rw [(phi_set_theorem_finset hs hN).2, Finset.mem_Icc]
    exact ⟨hm1, hmN⟩
  exact extended_rsa_correctness he hd hed hm

/-- If $N$ is squarefree, then the extended RSA correctness condition $(m^e)^d \equiv m \pmod{N}$
holds for all integers $1 \leq m \leq N$. -/
theorem corollary_extended_rsa_squarefree {N e d m : ℕ}
    (hsq : Squarefree N)
    (he : 1 ≤ e) (hd : 1 ≤ d)
    (hed : e * d ≡ 1 [MOD Nat.totient N])
    (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    (m ^ e) ^ d ≡ m [MOD N] := by
  have hm : m ∈ bigPhiSet N := by
    rw [bigPhiSet_eq_Icc_of_squarefree hsq, Finset.mem_Icc]
    exact ⟨hm1, hmN⟩
  exact extended_rsa_correctness he hd hed hm

/-- Correctness of the classical RSA encryption scheme: when $N = p q$ for distinct prime numbers
$p$ and $q$, and $1 \leq e, d$ satisfy $e d \equiv 1 \pmod{\phi(N)}$, one has
$(m^e)^d \equiv m \pmod{N}$ for every integer $1 \leq m \leq N$. -/
theorem classical_rsa_correctness {N p q e d m : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hN : N = p * q)
    (he : 1 ≤ e) (hd : 1 ≤ d)
    (hed : e * d ≡ 1 [MOD Nat.totient N])
    (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    (m ^ e) ^ d ≡ m [MOD N] := by
  have hs : ∀ r ∈ ({p, q} : Finset ℕ), r.Prime := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact hp
    · rw [Finset.mem_singleton.mp hr]
      exact hq
  have hprod : N = ∏ r ∈ ({p, q} : Finset ℕ), r := by
    rw [Finset.prod_pair hpq, hN]
  exact corollary_extended_rsa_finset hs hprod he hd hed hm1 hmN

/-! ### Worked Examples for $N = 10$ and $N = 20$ -/

/-- For $N = 10 = 2 \times 5$, Euler's totient function is $\phi(10) = 4$. -/
theorem example_10_totient : Nat.totient 10 = 4 := by
  decide

/-- For $N = 10$, the key pair $(e, d) = (3, 7)$ satisfies $3 \times 7 \equiv 1 \pmod{\phi(10)}$. -/
theorem example_10_keys : 3 * 7 ≡ 1 [MOD Nat.totient 10] := by
  decide

/-- In the classical RSA example $N = 10 = 2 \times 5$ with $e = 3$ and $d = 7$, the correctness
congruence $(m^3)^7 \equiv m \pmod{10}$ holds for every $1 \leq m \leq 10$, deduced directly from
`classical_rsa_correctness`. -/
theorem example_10_correctness : ∀ m, 1 ≤ m → m ≤ 10 → (m ^ 3) ^ 7 ≡ m [MOD 10] :=
  fun _ hm1 hm10 ↦
    classical_rsa_correctness (by decide : Nat.Prime 2) (by decide : Nat.Prime 5)
      (by decide : (2 : ℕ) ≠ 5) rfl (by omega) (by omega) example_10_keys hm1 hm10

/-- In the classical RSA example $N = 10$ with $e = 3$ and $d = 7$, decryption recovers every
plaintext $1 \leq m < 10$: $\mathrm{Dec}_{10, 7}(\mathrm{Enc}_{10, 3}(m)) = m$. -/
theorem example_10_dec_enc : ∀ m, 1 ≤ m → m < 10 → rsaDec 10 7 (rsaEnc 10 3 m) = m :=
  fun m hm1 hm10 ↦
    (rsaDec_rsaEnc_eq_iff_modEq hm10).mpr (example_10_correctness m hm1 (le_of_lt hm10))

/-- Concrete evaluation of $\phi\text{-set}(20) = \{1, 3, 7, 9, 11, 13, 17, 19\}$. -/
theorem example_20_phiSet : phiSet 20 = {1, 3, 7, 9, 11, 13, 17, 19} := by
  decide

/-- Concrete evaluation of
$\Phi\text{-set}(20) = \{1, 3, 4, 5, 7, 8, 9, 11, 12, 13, 15, 16, 17, 19, 20\}$. -/
theorem example_20_bigPhiSet :
    bigPhiSet 20 = {1, 3, 4, 5, 7, 8, 9, 11, 12, 13, 15, 16, 17, 19, 20} := by
  decide

/-- For $N = 20 = 2^2 \times 5$, Euler's totient function is $\phi(20) = 8$. -/
theorem example_20_totient : Nat.totient 20 = 8 := by
  decide

/-- For $N = 20$, the key pair $(e, d) = (3, 3)$ satisfies $3 \times 3 \equiv 1 \pmod{\phi(20)}$. -/
theorem example_20_keys : 3 * 3 ≡ 1 [MOD Nat.totient 20] := by
  decide

/-- In the extended RSA example $N = 20$ with $e = 3$ and $d = 3$, the correctness condition
$(m^3)^3 \equiv m \pmod{20}$ holds for every $m \in \Phi\text{-set}(20)$, deduced directly from
`extended_rsa_correctness`. -/
theorem example_20_correctness_on_bigPhiSet :
    ∀ m ∈ bigPhiSet 20, (m ^ 3) ^ 3 ≡ m [MOD 20] :=
  fun _ hm ↦ extended_rsa_correctness (by omega) (by omega) example_20_keys hm

/-- The complement of $\Phi\text{-set}(20)$ in $\{1, \ldots, 20\}$ is $\{2, 6, 10, 14, 18\}$. -/
theorem example_20_complement :
    Finset.Icc 1 20 \ bigPhiSet 20 = {2, 6, 10, 14, 18} := by
  decide

/-- Explicit residues and correctness failures for the five integers
$m \in \{2, 6, 10, 14, 18\} = \{1, \ldots, 20\} \setminus \Phi\text{-set}(20)$ when $N = 20$ and
$e = d = 3$: $(2^3)^3 \equiv 12$, $(6^3)^3 \equiv 16$, $(10^3)^3 \equiv 0$, $(14^3)^3 \equiv 4$,
and $(18^3)^3 \equiv 8 \pmod{20}$, none of which is congruent to $m$ modulo $20$. -/
theorem example_20_failures :
    ((2 ^ 3) ^ 3 ≡ 12 [MOD 20] ∧ ¬ ((2 ^ 3) ^ 3 ≡ 2 [MOD 20])) ∧
    ((6 ^ 3) ^ 3 ≡ 16 [MOD 20] ∧ ¬ ((6 ^ 3) ^ 3 ≡ 6 [MOD 20])) ∧
    ((10 ^ 3) ^ 3 ≡ 0 [MOD 20] ∧ ¬ ((10 ^ 3) ^ 3 ≡ 10 [MOD 20])) ∧
    ((14 ^ 3) ^ 3 ≡ 4 [MOD 20] ∧ ¬ ((14 ^ 3) ^ 3 ≡ 14 [MOD 20])) ∧
    ((18 ^ 3) ^ 3 ≡ 8 [MOD 20] ∧ ¬ ((18 ^ 3) ^ 3 ≡ 18 [MOD 20])) := by
  decide

/-- For $N = 20$ and $e = d = 3$, an integer $1 \leq m \leq 20$ satisfies
$(m^3)^3 \equiv m \pmod{20}$ if and only if $m \in \Phi\text{-set}(20)$. -/
theorem example_20_correctness_iff :
    ∀ m, 1 ≤ m → m ≤ 20 → ((m ^ 3) ^ 3 ≡ m [MOD 20] ↔ m ∈ bigPhiSet 20) := by
  decide

/-! ### Subsection 7.1: Necessity of $\Phi\text{-set}(N)$ for Extended RSA Correctness -/

/-- General necessity of $\Phi\text{-set}(N)$ for RSA correctness: for any modulus $N$, exponents
$e > 1$ and $d \geq 1$, and integer $1 \leq m \leq N$, if $(m^e)^d \equiv m \pmod{N}$, then
$m \in \Phi\text{-set}(N)$. -/
theorem mem_bigPhiSet_of_pow_pow_modEq {N e d m : ℕ}
    (hm1 : 1 ≤ m) (hmN : m ≤ N) (he : 1 < e) (hd : 1 ≤ d)
    (hmod : (m ^ e) ^ d ≡ m [MOD N]) :
    m ∈ bigPhiSet N := by
  rw [mem_bigPhiSet]
  refine ⟨⟨hm1, hmN⟩, ?_⟩
  set P := Nat.gcd m N
  set Q := N / P
  set M := m / P
  set g := Nat.gcd P Q
  have hm_pos : 0 < m := by omega
  have hP_pos : 0 < P := Nat.gcd_pos_of_pos_left N hm_pos
  have hPM : P * M = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m N)
  have hPQ : P * Q = N := Nat.mul_div_cancel' (Nat.gcd_dvd_right m N)
  have hcop_MQ : Nat.gcd M Q = 1 := Nat.coprime_div_gcd_div_gcd hP_pos
  set k := e * d
  have hk2 : 2 ≤ k := by
    calc
      2 = 2 * 1 := by ring
      _ ≤ e * d := Nat.mul_le_mul he hd
  have hk_eq : k = (k - 1) + 1 := by omega
  have hmk : m ^ k ≡ m [MOD N] := by simpa [pow_mul, k] using hmod
  have hm_le_mk : m ≤ m ^ k := by
    simpa using Nat.pow_le_pow_right hm_pos (by omega : 1 ≤ k)
  have hdvd_N : N ∣ m ^ k - m := (Nat.modEq_iff_dvd' hm_le_mk).mp hmk.symm
  have hmk_rewrite : m ^ k - m = P * (M * m ^ (k - 1) - M) := by
    have hpow : m ^ k = P * (M * m ^ (k - 1)) := by
      calc
        m ^ k = m ^ ((k - 1) + 1) := congrArg (m ^ ·) hk_eq
        _ = m ^ (k - 1) * m := pow_succ m (k - 1)
        _ = m ^ (k - 1) * (P * M) := congrArg (m ^ (k - 1) * ·) hPM.symm
        _ = P * (M * m ^ (k - 1)) := by ring
    calc
      m ^ k - m = P * (M * m ^ (k - 1)) - P * M :=
        congrArg₂ (· - ·) hpow hPM.symm
      _ = P * (M * m ^ (k - 1) - M) :=
        (Nat.mul_sub_left_distrib P (M * m ^ (k - 1)) M).symm
  rw [← hPQ, hmk_rewrite] at hdvd_N
  have hdvd_Q : Q ∣ M * m ^ (k - 1) - M := (Nat.mul_dvd_mul_iff_left hP_pos).mp hdvd_N
  have hgP : g ∣ P := Nat.gcd_dvd_left P Q
  have hgQ : g ∣ Q := Nat.gcd_dvd_right P Q
  have hg_m : g ∣ m := dvd_trans hgP (Nat.gcd_dvd_left m N)
  have hg_pow : g ∣ m ^ (k - 1) := dvd_pow hg_m (by omega : k - 1 ≠ 0)
  have hg_mul : g ∣ M * m ^ (k - 1) := dvd_mul_of_dvd_right hg_pow M
  have hg_sub : g ∣ M * m ^ (k - 1) - M := dvd_trans hgQ hdvd_Q
  have hM_le : M ≤ M * m ^ (k - 1) :=
    Nat.le_mul_of_pos_right M (Nat.pow_pos hm_pos)
  have hsub_add : (M * m ^ (k - 1) - M) + M = M * m ^ (k - 1) :=
    Nat.sub_add_cancel hM_le
  have hgM : g ∣ M := by
    rw [← hsub_add] at hg_mul
    exact (Nat.dvd_add_right hg_sub).mp hg_mul
  have hg1 : g ∣ 1 := hcop_MQ ▸ Nat.dvd_gcd hgM hgQ
  exact Nat.dvd_one.mp hg1

/-- Necessary and sufficient condition for extended RSA correctness: for any modulus $N$, exponents
$1 < e$ and $1 \leq d$ with $e d \equiv 1 \pmod{\phi(N)}$, and plaintext $1 \leq m \leq N$, the
correctness condition $(m^e)^d \equiv m \pmod{N}$ holds if and only if
$m \in \Phi\text{-set}(N)$. -/
theorem extended_rsa_correctness_iff_mem_bigPhiSet {N e d m : ℕ}
    (he1 : 1 < e) (hd1 : 1 ≤ d)
    (hed : e * d ≡ 1 [MOD Nat.totient N])
    (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    (m ^ e) ^ d ≡ m [MOD N] ↔ m ∈ bigPhiSet N :=
  ⟨mem_bigPhiSet_of_pow_pow_modEq hm1 hmN he1 hd1,
    extended_rsa_correctness (by omega) hd1 hed⟩

end Papers.arxiv_2512_24531
