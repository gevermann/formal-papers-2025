module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Giuseppe Grimaldi, "Homomorphic
   encryption schemes based on coding theory and polynomials", arXiv:2509.13788,
   https://arxiv.org/abs/2509.13788. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Prime.Basic

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.ComputeDegree

/-!
# Dasgupta–Pal's Polynomial-Ring Symmetric Homomorphic Encryption Scheme

Formalizes Section 4.1 of Giovanni Giuseppe Grimaldi,
*"Homomorphic encryption schemes based on coding theory and polynomials"* (`arXiv:2509.13788`,
`main.tex`, lines 517–554):

## Main definitions

* `Papers.arxiv_2509_13788.IsBitPoly`: bit-coefficient polynomial representation of a message
  (`main.tex:520`).
* `Papers.arxiv_2509_13788.dpModPoly`, `Papers.arxiv_2509_13788.dpEncrypt`,
  `Papers.arxiv_2509_13788.IsDPEncryption`, `Papers.arxiv_2509_13788.dpDecrypt`,
  `Papers.arxiv_2509_13788.dpRefresh`, `Papers.arxiv_2509_13788.dpEvalAdd`,
  `Papers.arxiv_2509_13788.dpEvalMult`: coefficient-wise modular reduction, encryption,
  decryption `(c(x) mod S_k) mod 2`, refresh `c(x) mod (z · S_k)`, and homomorphic operations
  (`main.tex:523–551`).

## Main results

* `Papers.arxiv_2509_13788.dpEncrypt_isDPEncryption`,
  `Papers.arxiv_2509_13788.dp_decrypt_of_coeff_bounds`,
  `Papers.arxiv_2509_13788.dp_decrypt_encrypt`.
* `Papers.arxiv_2509_13788.dp_evalAdd_correct`,
  `Papers.arxiv_2509_13788.dp_evalMult_correct`.
* `Papers.arxiv_2509_13788.dp_decrypt_refresh_eq`,
  `Papers.arxiv_2509_13788.dp_refresh_does_not_eliminate_mod_error` (`main.tex:543–544`),
  `Papers.arxiv_2509_13788.dasguptaPal_nonvacuity_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_13788

open Finset Polynomial

/-! ### Bit-Polynomial Encoding and Modular Reduction (`main.tex:520–551`) -/

section DasguptaPalCore

/-- A polynomial `m ∈ ℤ[x]` is a bit polynomial if every coefficient lies in `{0, 1}`
(`main.tex:520`). -/
def IsBitPoly (m : Polynomial ℤ) : Prop :=
  ∀ i : ℕ, m.coeff i = 0 ∨ m.coeff i = 1

/-- Coefficient-wise Euclidean remainder `p(x) mod q` of an integer polynomial `p ∈ ℤ[x]`. -/
def dpModPoly (q : ℤ) (p : Polynomial ℤ) : Polynomial ℤ :=
  ∑ i ∈ p.support, Polynomial.monomial i (p.coeff i % q)

/-- Coefficient formula for `dpModPoly`. -/
@[simp]
theorem dpModPoly_coeff (q : ℤ) (p : Polynomial ℤ) (i : ℕ) :
    (dpModPoly q p).coeff i = p.coeff i % q := by
  unfold dpModPoly
  change (Polynomial.lcoeff ℤ i) (∑ j ∈ p.support, Polynomial.monomial j (p.coeff j % q)) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  by_cases hi : i ∈ p.support
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hnot; exact absurd hi hnot
  · rw [Finset.sum_eq_zero]
    · have h0 : p.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
      simp [h0]
    · intro j hj
      have hne : j ≠ i := fun h ↦ hi (h ▸ hj)
      simp [hne]

/-- Dasgupta–Pal encryption: `c(x) = y(x) + S_k · d(x)` (`main.tex:536`). -/
def dpEncrypt (sk : ℤ) (y d : Polynomial ℤ) : Polynomial ℤ :=
  y + Polynomial.C sk * d

/-- Congruence invariant for Dasgupta–Pal ciphertexts: `c(x) ≡ m(x) (mod S_k)`
coefficient-wise (`main.tex:531, 536`). -/
def IsDPEncryption (sk : ℤ) (m c : Polynomial ℤ) : Prop :=
  ∀ i : ℕ, c.coeff i ≡ m.coeff i [ZMOD sk]

/-- Dasgupta–Pal decryption: `(c(x) mod S_k) mod 2` (`main.tex:540`). -/
def dpDecrypt (sk : ℤ) (c : Polynomial ℤ) : Polynomial ℤ :=
  dpModPoly 2 (dpModPoly sk c)

/-- Dasgupta–Pal refresh: `c'(x) = c(x) mod R_k` (`main.tex:544`). -/
def dpRefresh (rk : ℤ) (c : Polynomial ℤ) : Polynomial ℤ :=
  dpModPoly rk c

/-- Homomorphic addition: `p₁(x) + p₂(x)` (`main.tex:548`). -/
def dpEvalAdd (c₁ c₂ : Polynomial ℤ) : Polynomial ℤ :=
  c₁ + c₂

/-- Homomorphic multiplication: `p₁(x) · p₂(x)` (`main.tex:550`). -/
def dpEvalMult (c₁ c₂ : Polynomial ℤ) : Polynomial ℤ :=
  c₁ * c₂

/-- Fresh encryption `y + S_k · d` preserves congruence modulo `S_k` (`main.tex:531–536`). -/
theorem dpEncrypt_isDPEncryption {sk : ℤ} {m y : Polynomial ℤ}
    (hy : ∀ i : ℕ, y.coeff i ≡ m.coeff i [ZMOD sk]) (d : Polynomial ℤ) :
    IsDPEncryption sk m (dpEncrypt sk y d) := by
  intro i
  simp only [dpEncrypt, Polynomial.coeff_add, Polynomial.coeff_C_mul]
  have h0 : sk * d.coeff i ≡ 0 [ZMOD sk] := Int.modEq_zero_iff_dvd.mpr ⟨d.coeff i, rfl⟩
  simpa using (hy i).add h0

/-- General decryption correctness under coefficient bounds: if `c ≡ target (mod S_k)` and
every coefficient of `target` lies in `[0, S_k)`, then `dpDecrypt S_k c = dpModPoly 2 target`. -/
theorem dp_decrypt_of_coeff_bounds {sk : ℤ} {target c : Polynomial ℤ}
    (henc : IsDPEncryption sk target c)
    (hbound : ∀ i : ℕ, 0 ≤ target.coeff i ∧ target.coeff i < sk) :
    dpDecrypt sk c = dpModPoly 2 target := by
  ext i
  simp only [dpDecrypt, dpModPoly_coeff]
  have hmod : c.coeff i % sk = target.coeff i % sk := henc i
  rw [hmod, Int.emod_eq_of_lt (hbound i).1 (hbound i).2]

/-- Fresh decryption correctness (`main.tex:538–541`): for any `S_k ≥ 2`, any bit polynomial `m`,
and any ciphertext `c ≡ m (mod S_k)`, `dpDecrypt S_k c = m`. -/
theorem dp_decrypt_encrypt {sk : ℤ} (hsk : 2 ≤ sk) {m c : Polynomial ℤ}
    (hm : IsBitPoly m) (henc : IsDPEncryption sk m c) :
    dpDecrypt sk c = m := by
  rw [dp_decrypt_of_coeff_bounds henc]
  · ext i
    simp only [dpModPoly_coeff]
    rcases hm i with h0 | h1
    · simp [h0]
    · simp [h1]
  · intro i
    rcases hm i with h0 | h1
    · omega
    · omega

/-- Additive homomorphic congruence: `c₁ + c₂ ≡ m₁ + m₂ (mod S_k)` (`main.tex:548`). -/
theorem dp_evalAdd_isDPEncryption {sk : ℤ} {m₁ m₂ c₁ c₂ : Polynomial ℤ}
    (h₁ : IsDPEncryption sk m₁ c₁) (h₂ : IsDPEncryption sk m₂ c₂) :
    IsDPEncryption sk (m₁ + m₂) (dpEvalAdd c₁ c₂) := fun i ↦ by
  simp only [dpEvalAdd, Polynomial.coeff_add]
  exact (h₁ i).add (h₂ i)

/-- Additive homomorphic decryption correctness (`main.tex:548`): for any `S_k ≥ 3` (e.g. any odd
prime) and bit polynomials `m₁, m₂`, decrypting `c₁ + c₂` yields `(m₁ + m₂) mod 2`. -/
theorem dp_evalAdd_correct {sk : ℤ} (hsk : 3 ≤ sk) {m₁ m₂ c₁ c₂ : Polynomial ℤ}
    (hm₁ : IsBitPoly m₁) (hm₂ : IsBitPoly m₂)
    (h₁ : IsDPEncryption sk m₁ c₁) (h₂ : IsDPEncryption sk m₂ c₂) :
    dpDecrypt sk (dpEvalAdd c₁ c₂) = dpModPoly 2 (m₁ + m₂) := by
  refine dp_decrypt_of_coeff_bounds (dp_evalAdd_isDPEncryption h₁ h₂) fun i ↦ ?_
  simp only [Polynomial.coeff_add]
  rcases hm₁ i with h0 | h1 <;> rcases hm₂ i with g0 | g1 <;> omega

private lemma int_modEq_sum {ι : Type*} {sk : ℤ} (s : Finset ι)
    {f g : ι → ℤ} (h : ∀ x ∈ s, f x ≡ g x [ZMOD sk]) :
    ∑ x ∈ s, f x ≡ ∑ x ∈ s, g x [ZMOD sk] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun x hx ↦ h x (Finset.mem_insert_of_mem hx))

/-- Multiplicative homomorphic congruence: `c₁ · c₂ ≡ m₁ · m₂ (mod S_k)` (`main.tex:550`). -/
theorem dp_evalMult_isDPEncryption {sk : ℤ} {m₁ m₂ c₁ c₂ : Polynomial ℤ}
    (h₁ : IsDPEncryption sk m₁ c₁) (h₂ : IsDPEncryption sk m₂ c₂) :
    IsDPEncryption sk (m₁ * m₂) (dpEvalMult c₁ c₂) := by
  intro i
  simp only [dpEvalMult, Polynomial.coeff_mul]
  exact int_modEq_sum _ fun p _ ↦ (h₁ p.1).mul (h₂ p.2)

/-- Multiplicative homomorphic decryption correctness (`main.tex:550`): if `m₁, m₂` are bit
polynomials with `m₁.natDegree ≤ n` and `n + 1 < S_k`, then decrypting `c₁ · c₂` yields
`(m₁ · m₂) mod 2`. -/
theorem dp_evalMult_correct {sk : ℤ} {n : ℕ} (hsk : (n + 1 : ℤ) < sk)
    {m₁ m₂ c₁ c₂ : Polynomial ℤ} (hm₁ : IsBitPoly m₁) (hm₂ : IsBitPoly m₂)
    (hd₁ : m₁.natDegree ≤ n)
    (h₁ : IsDPEncryption sk m₁ c₁) (h₂ : IsDPEncryption sk m₂ c₂) :
    dpDecrypt sk (dpEvalMult c₁ c₂) = dpModPoly 2 (m₁ * m₂) := by
  refine dp_decrypt_of_coeff_bounds (dp_evalMult_isDPEncryption h₁ h₂) fun i ↦ ?_
  rw [Polynomial.coeff_mul]
  constructor
  · refine Finset.sum_nonneg fun p _ ↦ ?_
    rcases hm₁ p.1 with h0 | h0 <;> rcases hm₂ p.2 with g0 | g0 <;> simp [h0, g0]
  · have hbound : ∑ p ∈ Finset.antidiagonal i, m₁.coeff p.1 * m₂.coeff p.2 ≤ (n + 1 : ℤ) := by
      have hsub : ∑ p ∈ Finset.antidiagonal i, m₁.coeff p.1 * m₂.coeff p.2 =
          ∑ p ∈ (Finset.antidiagonal i).filter (fun p ↦ p.1 ≤ n),
            m₁.coeff p.1 * m₂.coeff p.2 := by
        refine (Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_).symm
        have hgt_n : n < p.1 := by
          simp only [Finset.mem_filter, not_and, not_le] at hnot
          exact hnot hp
        have hgt : m₁.natDegree < p.1 := lt_of_le_of_lt hd₁ hgt_n
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
      rw [hsub]
      calc
        ∑ p ∈ (Finset.antidiagonal i).filter (fun p ↦ p.1 ≤ n),
            m₁.coeff p.1 * m₂.coeff p.2
            ≤ ∑ _p ∈ (Finset.antidiagonal i).filter (fun p ↦ p.1 ≤ n), (1 : ℤ) := by
              refine Finset.sum_le_sum fun p _ ↦ ?_
              rcases hm₁ p.1 with h0 | h0 <;> rcases hm₂ p.2 with g0 | g0 <;> simp [h0, g0]
        _ = (((Finset.antidiagonal i).filter (fun p ↦ p.1 ≤ n)).card : ℤ) := by
              simp
        _ ≤ (n + 1 : ℤ) := by
              have hcard : ((Finset.antidiagonal i).filter (fun p ↦ p.1 ≤ n)).card ≤ n + 1 := by
                have hinj : ((Finset.antidiagonal i).filter (fun p ↦ p.1 ≤ n)).image Prod.fst ⊆
                    Finset.range (n + 1) := by
                  intro k hk
                  rw [Finset.mem_image] at hk
                  obtain ⟨p, hp, rfl⟩ := hk
                  rw [Finset.mem_filter] at hp
                  exact Finset.mem_range.mpr (Nat.lt_succ_of_le hp.2)
                have hcard_eq :
                    (((Finset.antidiagonal i).filter (fun p ↦ p.1 ≤ n)).image Prod.fst).card =
                    ((Finset.antidiagonal i).filter (fun p ↦ p.1 ≤ n)).card := by
                  refine Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ hfst ↦ ?_
                  rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_antidiagonal] at hp₁ hp₂
                  ext
                  · exact hfst
                  · omega
                rw [← hcard_eq]
                exact (Finset.card_le_card hinj).trans (by rw [Finset.card_range])
              exact_mod_cast hcard
    omega

/-- Refresh modulo `R_k = z · S_k` preserves the decrypted message identically (`main.tex:544`):
`dpDecrypt S_k (dpRefresh (z · S_k) c) = dpDecrypt S_k c` for all `z : ℤ`. -/
theorem dp_decrypt_refresh_eq (sk z : ℤ) (c : Polynomial ℤ) :
    dpDecrypt sk (dpRefresh (z * sk) c) = dpDecrypt sk c := by
  ext i
  simp only [dpDecrypt, dpRefresh, dpModPoly_coeff]
  rw [Int.emod_emod_of_dvd (c.coeff i) ⟨z, mul_comm z sk⟩]

/-- Counterexample documenting `main.tex:543–544`: reducing `c(x)` modulo `R_k = z · S_k` bounds
ciphertext growth without changing `c(x) mod S_k`, so it cannot repair a decryption error once
homomorphic operations have already overflowed `S_k`. For `S_k = 3`, summing three encryptions of
the bit `1` gives `c ≡ 3 (mod 3)`, and for EVERY `z : ℤ`, `dpDecrypt 3 (dpRefresh (z * 3) c) = 0 ≠
1 = dpModPoly 2 3`. -/
theorem dp_refresh_does_not_eliminate_mod_error :
    let m : Polynomial ℤ := 1
    let c : Polynomial ℤ := dpEvalAdd (dpEvalAdd m m) m
    IsBitPoly m ∧ IsDPEncryption 3 m m ∧
      ∀ z : ℤ, dpDecrypt 3 (dpRefresh (z * 3) c) ≠ dpModPoly 2 (m + m + m) := by
  intro m c
  refine ⟨fun i ↦ ?_, fun _ ↦ Int.ModEq.rfl, fun z hEq ↦ ?_⟩
  · cases i with
    | zero => exact Or.inr (by simp [m])
    | succ k => exact Or.inl (by simp [m, Polynomial.coeff_one])
  · rw [dp_decrypt_refresh_eq] at hEq
    have h0 := congrArg (fun p : Polynomial ℤ ↦ p.coeff 0) hEq
    have hval : (dpDecrypt 3 c).coeff 0 = 0 ∧ (dpModPoly 2 (m + m + m)).coeff 0 = 1 := by
      simp [dpDecrypt, dpModPoly_coeff, c, dpEvalAdd, m]
    omega

/-! ### Non-Vacuity Witness -/

/-- Non-degenerate witness for Dasgupta–Pal's scheme with prime secret key `S_k = 7`, refresh
factor `z = 5` (`R_k = 35`), nontrivial bit polynomials `m₁ = 1 + X^2`, `m₂ = 1 + X`, and nonzero
masking polynomials `d₁ = 3 + 2X`, `d₂ = 4 + X^2`. -/
theorem dasguptaPal_nonvacuity_witness :
    let sk : ℤ := 7
    let m₁ : Polynomial ℤ := 1 + Polynomial.X ^ 2
    let m₂ : Polynomial ℤ := 1 + Polynomial.X
    let c₁ := dpEncrypt sk (m₁ + Polynomial.C sk * 2) (3 + 2 * Polynomial.X)
    let c₂ := dpEncrypt sk (m₂ + Polynomial.C sk * 5) (4 + Polynomial.X ^ 2)
    Nat.Prime 7 ∧ IsBitPoly m₁ ∧ IsBitPoly m₂ ∧
      dpDecrypt sk c₁ = m₁ ∧
      dpDecrypt sk (dpEvalAdd c₁ c₂) = dpModPoly 2 (m₁ + m₂) ∧
      dpDecrypt sk (dpEvalMult c₁ c₂) = dpModPoly 2 (m₁ * m₂) ∧
      dpDecrypt sk (dpRefresh (5 * sk) (dpEvalMult c₁ c₂)) = dpModPoly 2 (m₁ * m₂) := by
  intro sk m₁ m₂ c₁ c₂
  have hm₁ : IsBitPoly m₁ := by
    intro i
    match i with
    | 0 => exact Or.inr (by simp [m₁, Polynomial.coeff_X_pow])
    | 1 => exact Or.inl (by simp [m₁, Polynomial.coeff_one, Polynomial.coeff_X_pow])
    | 2 => exact Or.inr (by simp [m₁, Polynomial.coeff_one, Polynomial.coeff_X_pow])
    | k + 3 =>
      have hne : k + 3 ≠ 2 := by omega
      exact Or.inl (by simp [m₁, Polynomial.coeff_one, Polynomial.coeff_X_pow, hne])
  have hm₂ : IsBitPoly m₂ := by
    intro i
    match i with
    | 0 => exact Or.inr (by simp [m₂, Polynomial.coeff_X])
    | 1 => exact Or.inr (by simp [m₂, Polynomial.coeff_one, Polynomial.coeff_X])
    | k + 2 =>
      exact Or.inl (by simp [m₂, Polynomial.coeff_one, Polynomial.coeff_X])
  have hc₁ : IsDPEncryption sk m₁ c₁ :=
    dpEncrypt_isDPEncryption (fun i ↦ by
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul]
      have h0 : sk * (2 : Polynomial ℤ).coeff i ≡ 0 [ZMOD sk] :=
        Int.modEq_zero_iff_dvd.mpr ⟨_, rfl⟩
      have h1 := (Int.ModEq.rfl (a := m₁.coeff i) (n := sk)).add h0
      rwa [add_zero] at h1) _
  have hc₂ : IsDPEncryption sk m₂ c₂ :=
    dpEncrypt_isDPEncryption (fun i ↦ by
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul]
      have h0 : sk * (5 : Polynomial ℤ).coeff i ≡ 0 [ZMOD sk] :=
        Int.modEq_zero_iff_dvd.mpr ⟨_, rfl⟩
      have h1 := (Int.ModEq.rfl (a := m₂.coeff i) (n := sk)).add h0
      rwa [add_zero] at h1) _
  have hd₁ : m₁.natDegree ≤ 2 := by
    change (1 + Polynomial.X ^ 2 : Polynomial ℤ).natDegree ≤ 2
    compute_degree!
  have hmult := dp_evalMult_correct (n := 2) (by decide) hm₁ hm₂ hd₁ hc₁ hc₂
  refine ⟨by decide, hm₁, hm₂,
    dp_decrypt_encrypt (by decide) hm₁ hc₁,
    dp_evalAdd_correct (by decide) hm₁ hm₂ hc₁ hc₂,
    hmult, ?_⟩
  rw [dp_decrypt_refresh_eq, hmult]

end DasguptaPalCore

end Papers.arxiv_2509_13788
