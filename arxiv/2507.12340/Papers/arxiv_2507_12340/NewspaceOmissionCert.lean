module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erick Ross, "Dimension sequences of modular
   forms", arXiv:2507.12340 (v1), https://arxiv.org/abs/2507.12340, DOI:
   https://doi.org/10.1007/s40993-025-00659-1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_12340.NewspaceInvariantsCert
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Large-Prime Newspace Omission Certificates for Weights $2k$ ($1 \le k \le 7$)

Formalizes the large-prime branching certificate (`checkLargeClass`, `checkLargeNode`, `foldLarge`,
`checkLarge`), the full-range combined certificate `checkNewOmissionCert`, and the kernel-verified
omission proofs for $(k, B) \in \{(1, 67846), (2, 101), (3, 31), (4, 16), (5, 19), (6, 7),
(7, 4)\}$ from Section 3 (Theorem 1.1) of Erick Ross, *Dimension sequences of modular
forms* (`arXiv:2507.12340v1`, `main.tex`, lines 119, 122–125,
358–371).

## Main declarations

- **Large-prime branching certificate and soundness**:
  `hasSmallDivisorNew`, `checkLargeClass`, `checkLargeNode`, `foldLarge`, `checkLarge`,
  `checkLarge_sound`.
- **Combined finite-range certificate and general-level criterion**:
  `checkNewOmissionCert`, `newCuspDimNat_ne_of_cert`, `omits_newspace_of_params`.
- **Omission certificates for $1 \le k \le 7$**:
  `finrank_cuspFormsNewGamma0_ne_of_cert_k1` through `finrank_cuspFormsNewGamma0_ne_of_cert_k7`.

## Source correspondence

- Large-prime branch-and-bound omission check (`arXiv:2507.12340v1`, lines 119, 365–371):
  `checkNewOmissionCert`, `newCuspDimNat_ne_of_cert`, `omits_newspace_of_params`,
  `finrank_cuspFormsNewGamma0_ne_of_cert_k1`, `finrank_cuspFormsNewGamma0_ne_of_cert_k2`,
  `finrank_cuspFormsNewGamma0_ne_of_cert_k3`, `finrank_cuspFormsNewGamma0_ne_of_cert_k4`,
  `finrank_cuspFormsNewGamma0_ne_of_cert_k5`, `finrank_cuspFormsNewGamma0_ne_of_cert_k6`,
  `finrank_cuspFormsNewGamma0_ne_of_cert_k7`.
-/

public section

namespace Papers.arxiv_2507_12340

open CongruenceSubgroup Matrix Matrix.SpecialLinearGroup ModularForm PaperLib.ModularForm
  UpperHalfPlane
open scoped MatrixGroups ModularForm

/-! ### 1. Large-prime factorization certificate and soundness -/

section LargePrimeCertificate

private lemma nat_beq_false_iff {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
  rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]

private lemma nat_ble_false_iff {a b : ℕ} : Nat.ble a b = false ↔ ¬ a ≤ b := by
  rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]

/-- Small composite divisor filter rejecting candidate primes `p` divisible by a list prime. -/
@[expose] def hasSmallDivisorNew (p : ℕ) : Bool :=
  [5, 7, 11, 13, 17, 29, 31, 43, 59, 71, 73, 83, 89, 431].any fun d ↦
    Nat.ble (d + 1) p && Nat.beq (p % d) 0

private lemma not_prime_of_hasSmallDivisorNew {p : ℕ} (h : hasSmallDivisorNew p = true) :
    ¬ p.Prime := by
  simp only [hasSmallDivisorNew, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq,
    Nat.beq_eq] at h
  obtain ⟨d, hd_mem, hdp, hmod⟩ := h
  have hd2 : 2 ≤ d := by simp at hd_mem; omega
  intro hp; rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_iff_mod_eq_zero.mpr hmod) with rfl | rfl <;>
    omega

private lemma prime_mod_twelve_ellipticNew {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (p % 12 = 1 ∧ gamma0Elliptic2New p = sToInt true 0 ∧ gamma0Elliptic3New p = sToInt true 0) ∨
    (p % 12 = 5 ∧ gamma0Elliptic2New p = sToInt true 0 ∧ gamma0Elliptic3New p = sToInt true 2) ∨
    (p % 12 = 7 ∧ gamma0Elliptic2New p = sToInt true 2 ∧ gamma0Elliptic3New p = sToInt true 0) ∨
    (p % 12 = 11 ∧ gamma0Elliptic2New p = sToInt true 2 ∧
      gamma0Elliptic3New p = sToInt true 2) := by
  have hp2 : p % 2 ≠ 0 := fun h ↦ by
    rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_iff_mod_eq_zero.mpr h) <;> omega
  have hp3 : p % 3 ≠ 0 := fun h ↦ by
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_iff_mod_eq_zero.mpr h) <;> omega
  have he2 := gamma0Elliptic2New_prime_pow hp le_rfl
  have he3 := gamma0Elliptic3New_prime_pow hp le_rfl
  simp only [pow_one, true_or, ↓reduceIte] at he2 he3
  simp only [sToInt_def, Bool.cond_true]
  rcases (by omega : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11) with h | h | h | h
  · exact Or.inl ⟨h, by rw [he2]; omega, by rw [he3]; omega⟩
  · exact Or.inr (Or.inl ⟨h, by rw [he2]; omega, by rw [he3]; omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h, by rw [he2]; omega, by rw [he3]; omega⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h, by rw [he2]; omega, by rw [he3]; omega⟩))

/-- Residue-class check solving for a unique candidate largest prime `p₀ ≡ mod12 (mod 12)`
attaining dimension `B` at level `m * p₀` and rejecting it when composite. -/
@[expose] def checkLargeClass (k B N₀ m psi : ℕ) (se2 : Bool) (ae2 : ℕ) (se3 : Bool) (ae3 : ℕ)
    (smu : Bool) (amu maxS1 mod12 n2Mag n3Mag : ℕ) : Bool :=
  let denom := (2 * k - 1) * psi
  let t2Neg := bne (c2Neg k) (bne se2 true); let t2Mag := 3 * (ae2 * n2Mag)
  let t3Neg := bne (c3Neg k) (bne se3 true); let t3Mag := c3Mag k * (ae3 * n3Mag)
  let d1Neg := bne smu true; let d1Mag := cond (Nat.beq k 1) (12 * amu) 0
  let posRhs := 12 * B + cond t2Neg t2Mag 0 + cond t3Neg t3Mag 0 + cond d1Neg d1Mag 0
  let negRhs := cond t2Neg 0 t2Mag + cond t3Neg 0 t3Mag + cond d1Neg 0 d1Mag
  cond (Nat.ble (negRhs + 1) posRhs)
    (let diff := posRhs - negRhs
     cond (Nat.beq (diff % denom) 0)
       (let p := diff / denom + 1
        cond (Nat.ble (maxS1 + 1) p && !(Nat.beq (m % p) 0) && Nat.ble (m * p) N₀ &&
            Nat.beq (p % 12) mod12)
          (hasSmallDivisorNew p) true)
       true)
    true

/-- Dispatched check across all four residue classes `1, 5, 7, 11 (mod 12)` for the largest
unitary prime divisor `p₀ ≥ 5`. -/
@[expose] def checkLargeNode (k B N₀ m psi : ℕ) (se2 : Bool) (ae2 : ℕ) (se3 : Bool) (ae3 : ℕ)
    (smu : Bool) (amu maxS1 : ℕ) : Bool :=
  checkLargeClass k B N₀ m psi se2 ae2 se3 ae3 smu amu maxS1 1 0 0 &&
    checkLargeClass k B N₀ m psi se2 ae2 se3 ae3 smu amu maxS1 5 0 2 &&
    checkLargeClass k B N₀ m psi se2 ae2 se3 ae3 smu amu maxS1 7 2 0 &&
    checkLargeClass k B N₀ m psi se2 ae2 se3 ae3 smu amu maxS1 11 2 2

private lemma checkLargeClass_sound {k B N₀ M p₀ maxS1 mod12 n2Mag n3Mag : ℕ}
    {se2 : Bool} {ae2 : ℕ} {se3 : Bool} {ae3 : ℕ} {smu : Bool} {amu : ℕ}
    (hk : 1 ≤ k) (hM : 1 ≤ M) (hp₀ : p₀.Prime) (hp5 : 5 ≤ p₀) (hcop : Nat.Coprime M p₀)
    (hMp₀ : M * p₀ ≤ N₀) (hs1 : maxS1 < p₀) (hmod12 : p₀ % 12 = mod12)
    (he2M : gamma0Elliptic2New M = sToInt se2 ae2)
    (he3M : gamma0Elliptic3New M = sToInt se3 ae3)
    (hmuM : ArithmeticFunction.moebius M = sToInt smu amu)
    (he2p : gamma0Elliptic2New p₀ = sToInt true n2Mag)
    (he3p : gamma0Elliptic3New p₀ = sToInt true n3Mag)
    (hok : checkLargeClass k B N₀ M (gamma0PsiNew M) se2 ae2 se3 ae3 smu amu
      maxS1 mod12 n2Mag n3Mag = true) :
    (2 * (k : ℤ) - 1) * (gamma0PsiNew (M * p₀) : ℤ) - 6 * (gamma0CuspNew (M * p₀) : ℤ) +
      c2Int12 k * gamma0Elliptic2New (M * p₀) + c3Int12 k * gamma0Elliptic3New (M * p₀) +
      (if k = 1 then 12 * ArithmeticFunction.moebius (M * p₀) else 0) ≠ 12 * (B : ℤ) := by
  intro heq
  have hv_p₀ : (M * p₀).factorization p₀ = 1 := by
    rw [Nat.factorization_mul (by omega) hp₀.ne_zero, Finsupp.add_apply, hp₀.factorization_self]
    have h0 : M.factorization p₀ = 0 := by
      by_contra hne
      have hdvd := Nat.dvd_of_mem_primeFactors
        (Nat.support_factorization M ▸ Finsupp.mem_support_iff.mpr hne)
      exact hp₀.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd dvd_rfl)
    omega
  have hcusp : gamma0CuspNew (M * p₀) = 0 :=
    gamma0CuspNew_eq_zero_of_odd_factorization (p := p₀) (by rw [hv_p₀]; exact odd_one)
  have hpsi_p₀ : gamma0PsiNew p₀ = p₀ - 1 := by simpa using gamma0PsiNew_prime_pow hp₀ le_rfl
  have hmup : ArithmeticFunction.moebius p₀ = sToInt true 1 :=
    ArithmeticFunction.moebius_apply_prime hp₀
  rw [gamma0PsiNew_mul_of_coprime hcop, hpsi_p₀, hcusp, gamma0Elliptic2New_mul_of_coprime hcop,
    gamma0Elliptic3New_mul_of_coprime hcop,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
    he2M, he3M, hmuM, he2p, he3p, hmup, ← sToInt_mul, ← sToInt_mul, ← sToInt_mul] at heq
  have ht2 : c2Int12 k * sToInt (bne se2 true) (ae2 * n2Mag) =
      sToInt (bne (c2Neg k) (bne se2 true)) (3 * (ae2 * n2Mag)) := (sToInt_mul _ _ _ _).symm
  have ht3 : c3Int12 k * sToInt (bne se3 true) (ae3 * n3Mag) =
      sToInt (bne (c3Neg k) (bne se3 true)) (c3Mag k * (ae3 * n3Mag)) := (sToInt_mul _ _ _ _).symm
  have hd1 : (if k = 1 then 12 * sToInt (bne smu true) (amu * 1) else 0) =
      sToInt (bne smu true) (cond (Nat.beq k 1) (12 * amu) 0) := by
    rw [mul_one]; rcases eq_or_ne k 1 with rfl | hk1
    · cases smu <;> simp [sToInt_def]
    · have hb : Nat.beq k 1 = false := nat_beq_false_iff.mpr hk1
      cases smu <;> simp [hk1, hb, sToInt_def]
  rw [ht2, ht3, hd1, ← sToInt_split (bne (c2Neg k) (bne se2 true)),
    ← sToInt_split (bne (c3Neg k) (bne se3 true)), ← sToInt_split (bne smu true)] at heq
  simp only [checkLargeClass] at hok
  set denom := (2 * k - 1) * gamma0PsiNew M
  set t2Neg := bne (c2Neg k) (bne se2 true); set t2Mag := 3 * (ae2 * n2Mag)
  set t3Neg := bne (c3Neg k) (bne se3 true); set t3Mag := c3Mag k * (ae3 * n3Mag)
  set d1Neg := bne smu true; set d1Mag := cond (Nat.beq k 1) (12 * amu) 0
  set posRhs := 12 * B + cond t2Neg t2Mag 0 + cond t3Neg t3Mag 0 + cond d1Neg d1Mag 0
  set negRhs := cond t2Neg 0 t2Mag + cond t3Neg 0 t3Mag + cond d1Neg 0 d1Mag
  have hdenom_pos : 1 ≤ denom := Nat.mul_pos (by omega) (gamma0PsiNew_pos hM)
  have hnat_eq : denom * (p₀ - 1) + negRhs = posRhs := by
    refine Int.natCast_inj.mp ?_
    have hk_cast : ((2 * k - 1 : ℕ) : ℤ) = 2 * (k : ℤ) - 1 := by omega
    have hp_cast : ((p₀ - 1 : ℕ) : ℤ) = (p₀ : ℤ) - 1 := by omega
    dsimp only [denom, posRhs, negRhs]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hk_cast, hp_cast]
    rw [Nat.cast_mul, hp_cast] at heq
    push_cast at heq ⊢
    linarith
  have hpos_gt : negRhs + 1 ≤ posRhs := by
    have : 1 ≤ denom * (p₀ - 1) := Nat.mul_pos hdenom_pos (by omega)
    omega
  have hdiff_eq : posRhs - negRhs = denom * (p₀ - 1) := by omega
  have hmod_zero : (posRhs - negRhs) % denom = 0 := by rw [hdiff_eq]; exact Nat.mul_mod_right _ _
  have hp_rec : (posRhs - negRhs) / denom + 1 = p₀ := by
    rw [hdiff_eq, Nat.mul_div_right _ hdenom_pos]; omega
  have hm_mod : M % p₀ ≠ 0 := fun hdvd ↦
    hp₀.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_iff_mod_eq_zero.mpr hdvd) dvd_rfl)
  rw [Nat.ble_eq.mpr hpos_gt, Bool.cond_true, Nat.beq_eq.mpr hmod_zero, Bool.cond_true,
    hp_rec] at hok
  have hcond : (Nat.ble (maxS1 + 1) p₀ && !(Nat.beq (M % p₀) 0) && Nat.ble (M * p₀) N₀ &&
      Nat.beq (p₀ % 12) mod12) = true := by
    simp [Nat.ble_eq, hs1, nat_beq_false_iff.mpr hm_mod, hMp₀, hmod12]
  rw [hcond, Bool.cond_true] at hok
  exact not_prime_of_hasSmallDivisorNew hok hp₀

private lemma checkLargeNode_sound {k B N₀ M p₀ maxS1 : ℕ}
    {se2 : Bool} {ae2 : ℕ} {se3 : Bool} {ae3 : ℕ} {smu : Bool} {amu : ℕ}
    (hk : 1 ≤ k) (hM : 1 ≤ M) (hp₀ : p₀.Prime) (hp5 : 5 ≤ p₀) (hcop : Nat.Coprime M p₀)
    (hMp₀ : M * p₀ ≤ N₀) (hs1 : maxS1 < p₀)
    (he2M : gamma0Elliptic2New M = sToInt se2 ae2)
    (he3M : gamma0Elliptic3New M = sToInt se3 ae3)
    (hmuM : ArithmeticFunction.moebius M = sToInt smu amu)
    (hok : checkLargeNode k B N₀ M (gamma0PsiNew M) se2 ae2 se3 ae3 smu amu maxS1 = true) :
    (2 * (k : ℤ) - 1) * (gamma0PsiNew (M * p₀) : ℤ) - 6 * (gamma0CuspNew (M * p₀) : ℤ) +
      c2Int12 k * gamma0Elliptic2New (M * p₀) + c3Int12 k * gamma0Elliptic3New (M * p₀) +
      (if k = 1 then 12 * ArithmeticFunction.moebius (M * p₀) else 0) ≠ 12 * (B : ℤ) := by
  simp only [checkLargeNode, Bool.and_eq_true] at hok
  rcases prime_mod_twelve_ellipticNew hp₀ hp5 with
    ⟨hm, p2, p3⟩ | ⟨hm, p2, p3⟩ | ⟨hm, p2, p3⟩ | ⟨hm, p2, p3⟩
  · exact checkLargeClass_sound hk hM hp₀ hp5 hcop hMp₀ hs1 hm he2M he3M hmuM p2 p3 hok.1.1.1
  · exact checkLargeClass_sound hk hM hp₀ hp5 hcop hMp₀ hs1 hm he2M he3M hmuM p2 p3 hok.1.1.2
  · exact checkLargeClass_sound hk hM hp₀ hp5 hcop hMp₀ hs1 hm he2M he3M hmuM p2 p3 hok.1.2
  · exact checkLargeClass_sound hk hM hp₀ hp5 hcop hMp₀ hs1 hm he2M he3M hmuM p2 p3 hok.2

/-- Prime-power branching loop over exponents `r` for `checkLarge`. -/
@[expose] def foldLarge (N₀ psiMax : ℕ)
    (go : ℕ → ℕ → Bool → ℕ → Bool → ℕ → Bool → ℕ → ℕ → Bool)
    (p m psi : ℕ) (se2 : Bool) (ae2 : ℕ) (se3 : Bool) (ae3 : ℕ) (smu : Bool) (amu maxS1 : ℕ) :
    ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, r, pr =>
    let ns1 := cond (Nat.ble 5 p && Nat.beq r 1) (max maxS1 p) maxS1
    cond (Nat.ble (N₀ + 1) (m * pr * (ns1 + 1))) true
      (let npsi := psi * psiPP p r
       cond (Nat.ble (npsi * ns1) psiMax)
         (go (m * pr) npsi (bne se2 (e2Sign p r)) (ae2 * e2Mag p r)
           (bne se3 (e3Sign p r)) (ae3 * e3Mag p r) (bne smu (muSign r)) (amu * muMag r) ns1)
         true &&
       foldLarge N₀ psiMax go p m psi se2 ae2 se3 ae3 smu amu maxS1 fuel (r + 1) (pr * p))

/-- Branch-and-bound checker over integers admitting at least one unitary prime divisor
`p₀ ≥ 5`. -/
@[expose] def checkLarge (k B N₀ psiMax : ℕ) :
    List ℕ → ℕ → ℕ → Bool → ℕ → Bool → ℕ → Bool → ℕ → ℕ → Bool
  | [], m, psi, se2, ae2, se3, ae3, smu, amu, maxS1 =>
    checkLargeNode k B N₀ m psi se2 ae2 se3 ae3 smu amu maxS1
  | p :: rest, m, psi, se2, ae2, se3, ae3, smu, amu, maxS1 =>
    cond (Nat.ble (N₀ + 1) (m * p * (maxS1 + 1)) ||
        (Nat.ble 5 p && Nat.ble (psiMax + 1) (psi * (p - 1) * max maxS1 p)))
      (checkLargeNode k B N₀ m psi se2 ae2 se3 ae3 smu amu maxS1)
      (checkLarge k B N₀ psiMax rest m psi se2 ae2 se3 ae3 smu amu maxS1 &&
       foldLarge N₀ psiMax (checkLarge k B N₀ psiMax rest)
         p m psi se2 ae2 se3 ae3 smu amu maxS1 25 1 p)

private lemma foldLarge_sound {N₀ psiMax : ℕ}
    {go : ℕ → ℕ → Bool → ℕ → Bool → ℕ → Bool → ℕ → ℕ → Bool}
    {p m psi : ℕ} {se2 : Bool} {ae2 : ℕ} {se3 : Bool} {ae3 : ℕ} {smu : Bool}
    {amu maxS1 s p₀ : ℕ} (hp : p.Prime) (hp5₀ : 5 ≤ p₀) (hs1_lt : maxS1 < p₀)
    (hps_lt : cond (Nat.ble 5 p && Nat.beq s 1) (max maxS1 p) maxS1 < p₀) :
    ∀ fuel r pr : ℕ, pr = p ^ r → 1 ≤ r → r ≤ s → m * p ^ s * p₀ ≤ N₀ →
      psi * psiPP p s * (p₀ - 1) ≤ psiMax →
      foldLarge N₀ psiMax go p m psi se2 ae2 se3 ae3 smu amu maxS1 fuel r pr = true →
      go (m * p ^ s) (psi * psiPP p s) (bne se2 (e2Sign p s)) (ae2 * e2Mag p s)
        (bne se3 (e3Sign p s)) (ae3 * e3Mag p s) (bne smu (muSign s)) (amu * muMag s)
        (cond (Nat.ble 5 p && Nat.beq s 1) (max maxS1 p) maxS1) = true
  | 0, _, _, _, _, _, _, _, hok => by simp [foldLarge] at hok
  | fuel + 1, r, pr, hpr, hr1, hrs, hm_le, hpsi_le, hok => by
    simp only [foldLarge] at hok
    rcases eq_or_lt_of_le hrs with rfl | hr_lt
    · have hcut : m * pr * (cond (Nat.ble 5 p && Nat.beq r 1) (max maxS1 p) maxS1 + 1) ≤ N₀ :=
        hpr ▸ (Nat.mul_le_mul_left _ hps_lt).trans hm_le
      have hbf : Nat.ble (N₀ + 1)
          (m * pr * (cond (Nat.ble 5 p && Nat.beq r 1) (max maxS1 p) maxS1 + 1)) = false :=
        nat_ble_false_iff.mpr (by omega)
      rw [hbf, Bool.cond_false, Bool.and_eq_true] at hok
      have hpsi_ns1 : psi * psiPP p r *
          cond (Nat.ble 5 p && Nat.beq r 1) (max maxS1 p) maxS1 ≤ psiMax :=
        (Nat.mul_le_mul_left _ (by omega)).trans hpsi_le
      have h1 := hok.1; rw [Nat.ble_eq.mpr hpsi_ns1, Bool.cond_true, hpr] at h1; exact h1
    · have hp2 := hp.two_le
      have hns1_b : cond (Nat.ble 5 p && Nat.beq r 1) (max maxS1 p) maxS1 + 1 ≤ p * p₀ := by
        cases Nat.ble 5 p && Nat.beq r 1 <;> simp only [Bool.cond_false, Bool.cond_true]
        · nlinarith
        · rcases le_total maxS1 p with hmp | hpm <;>
            [rw [max_eq_right hmp]; rw [max_eq_left hpm]] <;> nlinarith
      have hpow_le : pr * (p * p₀) ≤ p ^ s * p₀ := by
        rw [hpr, ← mul_assoc, ← pow_succ]
        exact Nat.mul_le_mul_right p₀ (Nat.pow_le_pow_right hp.pos hr_lt)
      have hcut : m * pr * (cond (Nat.ble 5 p && Nat.beq r 1) (max maxS1 p) maxS1 + 1) ≤ N₀ := by
        calc m * pr * (cond (Nat.ble 5 p && Nat.beq r 1) (max maxS1 p) maxS1 + 1)
            ≤ m * (pr * (p * p₀)) := by rw [← mul_assoc]; exact Nat.mul_le_mul_left _ hns1_b
          _ ≤ m * (p ^ s * p₀) := Nat.mul_le_mul_left m hpow_le
          _ ≤ N₀ := by rwa [← mul_assoc]
      have hbf : Nat.ble (N₀ + 1)
          (m * pr * (cond (Nat.ble 5 p && Nat.beq r 1) (max maxS1 p) maxS1 + 1)) = false :=
        nat_ble_false_iff.mpr (by omega)
      rw [hbf, Bool.cond_false, Bool.and_eq_true] at hok
      exact foldLarge_sound hp hp5₀ hs1_lt hps_lt fuel (r + 1) (pr * p)
        (by rw [hpr, pow_succ]) (by omega) hr_lt hm_le hpsi_le hok.2

private lemma large_mul_le_sq_sub {q maxS1 p₀ : ℕ} (hq5 : 5 ≤ q) (hp₀ : 5 ≤ p₀)
    (hs1 : maxS1 < p₀) :
    (q - 1) * max maxS1 q ≤ (q * q - q - 1) * (p₀ - 1) := by
  have hq4 : 4 ≤ p₀ - 1 := by omega
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hq5
  have heq1 : (5 + t) * (5 + t) - (5 + t) - 1 = 19 + 9 * t + t * t := by
    have : (5 + t) * (5 + t) = (19 + 9 * t + t * t) + (5 + t) + 1 := by ring
    omega
  rw [heq1, show 5 + t - 1 = 4 + t by omega]
  rcases le_total maxS1 (5 + t) with hmp | hpm
  · rw [max_eq_right hmp]
    exact (by nlinarith : (4 + t) * (5 + t) ≤ (19 + 9 * t + t * t) * 4).trans
      (Nat.mul_le_mul_left _ hq4)
  · rw [max_eq_left hpm]
    have hlt1 : maxS1 ≤ p₀ - 1 := by omega
    have hlt2 : 4 + t ≤ 19 + 9 * t + t * t := by nlinarith
    exact Nat.mul_le_mul hlt2 hlt1

/-- Soundness of `checkLarge`: if `checkLarge` returns `true`, then `m * K * p₀` cannot attain
the $12$-scaled equation for `B`. -/
theorem checkLarge_sound {k B N₀ psiMax p₀ : ℕ}
    (hk : 1 ≤ k) (hp₀ : p₀.Prime) (hp5₀ : 5 ≤ p₀) :
    ∀ (ps : List ℕ), ps.Pairwise (· < ·) →
      ∀ {m K : ℕ} {se2 : Bool} {ae2 : ℕ} {se3 : Bool} {ae3 : ℕ} {smu : Bool} {amu maxS1 : ℕ},
        1 ≤ m → 1 ≤ K → Nat.Coprime m K → Nat.Coprime (m * K) p₀ →
        m * K * p₀ ≤ N₀ → gamma0PsiNew (m * K) * (p₀ - 1) ≤ psiMax → maxS1 < p₀ →
        gamma0Elliptic2New m = sToInt se2 ae2 →
        gamma0Elliptic3New m = sToInt se3 ae3 →
        ArithmeticFunction.moebius m = sToInt smu amu →
        (∀ q ∈ K.primeFactors, q ∈ ps ∧ (5 ≤ q → K.factorization q = 1 → q < p₀)) →
        checkLarge k B N₀ psiMax ps m (gamma0PsiNew m) se2 ae2 se3 ae3 smu amu maxS1 = true →
        (2 * (k : ℤ) - 1) * (gamma0PsiNew (m * K * p₀) : ℤ) -
          6 * (gamma0CuspNew (m * K * p₀) : ℤ) +
          c2Int12 k * gamma0Elliptic2New (m * K * p₀) +
          c3Int12 k * gamma0Elliptic3New (m * K * p₀) +
          (if k = 1 then 12 * ArithmeticFunction.moebius (m * K * p₀) else 0) ≠ 12 * (B : ℤ)
  | [], _, m, K, _, _, _, _, _, _, maxS1, hm, _, _, hcop_p₀, hmKp₀, _, hs1_lt,
      he2, he3, hmu, hsub, hok => by
    have hK1 : K = 1 := by
      by_contra hne; obtain ⟨q, hq⟩ := Nat.exists_prime_and_dvd hne
      exact List.not_mem_nil (hsub q (Nat.mem_primeFactors.mpr ⟨hq.1, hq.2, by omega⟩)).1
    subst hK1; simp only [mul_one] at hcop_p₀ hmKp₀ ⊢
    exact checkLargeNode_sound hk hm hp₀ hp5₀ hcop_p₀ hmKp₀ hs1_lt he2 he3 hmu hok
  | p :: rest, hpair, m, K, se2, ae2, se3, ae3, smu, amu, maxS1, hm, hK, hcop, hcop_p₀, hmKp₀,
      hpsi_le, hs1_lt, he2, he3, hmu, hsub, hok => by
    rw [List.pairwise_cons] at hpair; simp only [checkLarge] at hok
    cases hcut : (Nat.ble (N₀ + 1) (m * p * (maxS1 + 1)) ||
        (Nat.ble 5 p && Nat.ble (psiMax + 1) (gamma0PsiNew m * (p - 1) * max maxS1 p))) <;>
      rw [hcut] at hok
    · simp only [Bool.cond_false, Bool.and_eq_true] at hok
      by_cases hpK : p ∈ K.primeFactors
      · obtain ⟨K', hp, hs1, hK'1, hmul, hcop', hpsi_sp, i1, _, i3, i4, i5, hpf'⟩ :=
          ordCompl_step hcop hpK
        set s := K.factorization p
        have hmps_p₀ : m * p ^ s * p₀ ≤ N₀ :=
          (Nat.mul_le_mul_right p₀ (Nat.le_mul_of_pos_right _ hK'1)).trans (hmul ▸ hmKp₀)
        have hpsi_mps : gamma0PsiNew m * psiPP p s * (p₀ - 1) ≤ psiMax :=
          (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (gamma0PsiNew_pos hK'1))).trans
            (hpsi_sp ▸ hpsi_le)
        have hps_lt : cond (Nat.ble 5 p && Nat.beq s 1) (max maxS1 p) maxS1 < p₀ := by
          cases hc : (Nat.ble 5 p && Nat.beq s 1) <;>
            simp only [Bool.cond_false, Bool.cond_true]
          · exact hs1_lt
          · simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hc
            exact max_lt hs1_lt ((hsub p hpK).2 hc.1 hc.2)
        have hstep := foldLarge_sound hp hp5₀ hs1_lt hps_lt 25 1 p (pow_one p).symm
          le_rfl hs1 hmps_p₀ hpsi_mps hok.2
        rw [← i1] at hstep; rw [← hmul]
        refine checkLarge_sound hk hp₀ hp5₀ rest hpair.2 (Nat.mul_pos hm (Nat.pow_pos hp.pos))
          hK'1 hcop' (hmul.symm ▸ hcop_p₀) (hmul.symm ▸ hmKp₀) (hmul.symm ▸ hpsi_le) hps_lt
          (by rw [i3, he2, sToInt_mul]) (by rw [i4, he3, sToInt_mul])
          (by rw [i5, hmu, sToInt_mul]) (fun q hq ↦ ?_) hstep
        obtain ⟨hq_ne, hqK, hqf⟩ := hpf' q hq
        exact ⟨(List.mem_cons.mp (hsub q hqK).1).resolve_left hq_ne,
          fun hq5 hqf1 ↦ (hsub q hqK).2 hq5 (hqf ▸ hqf1)⟩
      · refine checkLarge_sound hk hp₀ hp5₀ rest hpair.2 hm hK hcop hcop_p₀ hmKp₀ hpsi_le hs1_lt
          he2 he3 hmu (fun q hq ↦ ?_) hok.1
        exact ⟨(List.mem_cons.mp (hsub q hq).1).resolve_left fun hqp ↦ hpK (hqp ▸ hq),
          (hsub q hq).2⟩
    · simp only [Bool.cond_true] at hok
      have hK1 : K = 1 := by
        by_contra hne
        obtain ⟨q, hq_pr, hq_dvd⟩ := Nat.exists_prime_and_dvd hne
        have hqK : q ∈ K.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_pr, hq_dvd, by omega⟩
        have hpq : p ≤ q := by
          rcases List.mem_cons.mp (hsub q hqK).1 with rfl | hmem
          · exact le_rfl
          · exact (hpair.1 q hmem).le
        obtain ⟨K', _, hs1, hK'1, hmul, _, hpsi_sp, _, _, _, _, _, _⟩ := ordCompl_step hcop hqK
        have hmq_p₀ : m * q ^ K.factorization q * p₀ ≤ N₀ :=
          (Nat.mul_le_mul_right p₀ (Nat.le_mul_of_pos_right _ hK'1)).trans (hmul ▸ hmKp₀)
        have hpsi_mq : gamma0PsiNew m * psiPP q (K.factorization q) * (p₀ - 1) ≤ psiMax :=
          (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (gamma0PsiNew_pos hK'1))).trans
            (hpsi_sp ▸ hpsi_le)
        have hm1 : m * p * (maxS1 + 1) ≤ N₀ := by
          have hp_le_qs : p ≤ q ^ K.factorization q :=
            hpq.trans (le_self_pow₀ hq_pr.one_le (by omega))
          exact (Nat.mul_le_mul (Nat.mul_le_mul_left m hp_le_qs) hs1_lt).trans hmq_p₀
        simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at hcut
        rcases hcut with hc1 | ⟨hp5, hc2⟩
        · omega
        · have hq5 : 5 ≤ q := hp5.trans hpq
          have hpm_le : (p - 1) * max maxS1 p ≤ (q - 1) * max maxS1 q :=
            Nat.mul_le_mul (by omega) (max_le_max_left maxS1 hpq)
          have hqm_le : gamma0PsiNew m * ((q - 1) * max maxS1 q) ≤ psiMax := by
            rcases eq_or_lt_of_le hs1 with hs1_eq | hs2
            · have hq_lt : q < p₀ := (hsub q hqK).2 hq5 hs1_eq.symm
              have hq_psi1 : psiPP q (K.factorization q) = q - 1 := by rw [← hs1_eq]; rfl
              rw [hq_psi1, mul_assoc] at hpsi_mq
              exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
                (max_le (by omega) (by omega)))).trans hpsi_mq
            · have hsq_le : q * q - q - 1 ≤ psiPP q (K.factorization q) :=
                (prime_pow_invariants hq_pr hs1).1 ▸ sq_sub_self_sub_one_le_gamma0PsiNew hq_pr hs2
              have hprod_le : (q - 1) * max maxS1 q ≤
                  psiPP q (K.factorization q) * (p₀ - 1) :=
                (large_mul_le_sq_sub hq5 hp5₀ hs1_lt).trans (Nat.mul_le_mul_right _ hsq_le)
              rw [mul_assoc] at hpsi_mq
              exact (Nat.mul_le_mul_left _ hprod_le).trans hpsi_mq
          have : gamma0PsiNew m * (p - 1) * max maxS1 p ≤ psiMax := by
            rw [mul_assoc]; exact (Nat.mul_le_mul_left _ hpm_le).trans hqm_le
          omega
      subst hK1; simp only [mul_one] at hcop_p₀ hmKp₀ ⊢
      exact checkLargeNode_sound hk hm hp₀ hp5₀ hcop_p₀ hmKp₀ hs1_lt he2 he3 hmu hok

end LargePrimeCertificate

/-! ### 2. Combined certificate and omission theorems for $1 \le k \le 7$ -/

section CombinedCertificates

/-- Combined small-prime and large-prime omission certificate for newspace dimension `B` across
levels `1 ≤ N ≤ N₀`. -/
@[expose] def checkNewOmissionCert (k B N₀ psiMax P : ℕ) : Bool :=
  let ps := primesUpTo P
  checkSmall k B N₀ psiMax ps 1 1 1 false 1 false 1 false 1 &&
    checkLarge k B N₀ psiMax ps 1 1 false 1 false 1 false 1 4

/-- Soundness of `checkNewOmissionCert`: no level `1 ≤ N ≤ N₀` satisfies `newCuspDimNat N k = B`.
-/
theorem newCuspDimNat_ne_of_cert {k B N₀ s2 s4 wMax psiMax P : ℕ}
    (hk : 1 ≤ k) (hP3 : 3 ≤ P) (hP_sq : psiMax < P ^ 2)
    (hs2 : N₀ < (s2 + 1) ^ 2) (hs4 : N₀ ≤ s4 ^ 4)
    (hw : (4.862 : ℝ) * (s4 : ℝ) < (wMax : ℝ) + 1)
    (hpsi_bound :
      12 * B + 6 * s2 + 7 * wMax + (if k = 1 then 12 else 0) ≤ (2 * k - 1) * psiMax)
    (hcert : checkNewOmissionCert k B N₀ psiMax P = true) :
    ∀ N : ℕ, 1 ≤ N → N ≤ N₀ → newCuspDimNat N k ≠ B := by
  intro N hN hN₀ hdim
  have hpsi_le := gamma0PsiNew_le_of_newCuspDimNat_eq hN hN₀ hk hdim hs2 hs4 hw hpsi_bound
  have h12 : (2 * (k : ℤ) - 1) * (gamma0PsiNew N : ℤ) - 6 * (gamma0CuspNew N : ℤ) +
      c2Int12 k * gamma0Elliptic2New N + c3Int12 k * gamma0Elliptic3New N +
      (if k = 1 then 12 * ArithmeticFunction.moebius N else 0) = 12 * (B : ℤ) := by
    have h := twelve_mul_newCuspDimNat_eq N k hN hk; rwa [hdim, eq_comm] at h
  simp only [checkNewOmissionCert, Bool.and_eq_true] at hcert
  set S := N.primeFactors.filter fun q ↦ 5 ≤ q ∧ N.factorization q = 1
  have hle_P_of_two_le : ∀ {M q : ℕ}, 1 ≤ M → gamma0PsiNew M ≤ psiMax →
      q ∈ M.primeFactors → 2 ≤ M.factorization q → q ≤ P := by
    intro M q _ hpsiM hqM hqf2
    obtain ⟨K', hq_prime, hs1, hK'1, _, _, hpsi_sp, _, _, _, _, _, _⟩ :=
      ordCompl_step (Nat.coprime_one_left M) hqM
    simp only [one_mul, gamma0PsiNew_one] at hpsi_sp
    have hdiv : gamma0PsiNew (q ^ M.factorization q) ≤ gamma0PsiNew M := by
      rw [(prime_pow_invariants hq_prime hs1).1, hpsi_sp]
      exact Nat.le_mul_of_pos_right _ (gamma0PsiNew_pos hK'1)
    have hsq := (sq_sub_self_sub_one_le_gamma0PsiNew hq_prime hqf2).trans (hdiv.trans hpsiM)
    by_contra! hgt
    have : P ^ 2 + q + 1 ≤ q * q := by nlinarith
    omega
  by_cases hS : S.Nonempty
  · set p₀ := S.max' hS
    obtain ⟨hp₀_pf, hp5₀, hp₀_f1⟩ := Finset.mem_filter.mp (Finset.max'_mem S hS)
    obtain ⟨M, hp₀_prime, _, hM_pos, hmul_p₀, hcop_p₀M, _, _, _, _, _, _, hpfM⟩ :=
      ordCompl_step (Nat.coprime_one_left N) hp₀_pf
    have hMp₀_eq : M * p₀ = N := by
      simp only [one_mul] at hmul_p₀; rw [hp₀_f1, pow_one, mul_comm] at hmul_p₀; exact hmul_p₀
    have hcop_Mp₀ : Nat.Coprime M p₀ := by
      simp only [one_mul] at hcop_p₀M; rw [hp₀_f1, pow_one] at hcop_p₀M; exact hcop_p₀M.symm
    have hpsi_Mp₀ : gamma0PsiNew M * (p₀ - 1) ≤ psiMax := by
      have hp_psi : gamma0PsiNew p₀ = p₀ - 1 := by
        simpa using gamma0PsiNew_prime_pow hp₀_prime le_rfl
      rwa [← hp_psi, ← gamma0PsiNew_mul_of_coprime hcop_Mp₀, hMp₀_eq]
    have hsubM : ∀ q ∈ M.primeFactors,
        q ∈ primesUpTo P ∧ (5 ≤ q → M.factorization q = 1 → q < p₀) := by
      intro q hq
      obtain ⟨hq_ne, hqN, hqfM⟩ := hpfM q hq
      have hq_prime := Nat.prime_of_mem_primeFactors hq
      have hq_lt_of_f1 : 5 ≤ q → M.factorization q = 1 → q < p₀ := fun hq5 hqf1 ↦
        lt_of_le_of_ne (Finset.le_max' S q (Finset.mem_filter.mpr ⟨hqN, hq5, hqfM ▸ hqf1⟩)) hq_ne
      refine ⟨mem_primesUpTo_of_prime hq_prime ?_, hq_lt_of_f1⟩
      by_cases hq3 : q ≤ 3
      · omega
      · have hq5 : 5 ≤ q := by
          rcases eq_or_ne q 4 with rfl | _; · exact absurd hq_prime (by decide)
          · omega
        obtain ⟨K', _, hs1, hK'1, _, _, hpsi_spq, _, _, _, _, _, _⟩ :=
          ordCompl_step (Nat.coprime_one_left M) hq
        simp only [one_mul, gamma0PsiNew_one] at hpsi_spq
        rcases eq_or_lt_of_le hs1 with hqf1 | hqf2
        · have hq_lt := hq_lt_of_f1 hq5 hqf1.symm
          have hdiv_q : q - 1 ≤ gamma0PsiNew M := by
            rw [hpsi_spq, ← hqf1, psiPP_one]
            exact Nat.le_mul_of_pos_right _ (gamma0PsiNew_pos hK'1)
          have hsq_lt : (q - 1) ^ 2 < P ^ 2 :=
            ((sq (q - 1)).trans_le ((Nat.mul_le_mul hdiv_q (by omega)).trans hpsi_Mp₀)).trans_lt
              hP_sq
          by_contra! hgt
          exact absurd hsq_lt (not_lt.mpr (Nat.pow_le_pow_left (by omega : P ≤ q - 1) 2))
        · exact hle_P_of_two_le hM_pos
            ((Nat.le_mul_of_pos_right _ (by omega : 0 < p₀ - 1)).trans hpsi_Mp₀) hq hqf2
    have hcert2 : checkLarge k B N₀ psiMax (primesUpTo P) 1 (gamma0PsiNew 1) false 1 false 1
        false 1 4 = true := by
      rw [gamma0PsiNew_one]; exact hcert.2
    have he2_1 : gamma0Elliptic2New 1 = sToInt false 1 := by
      rw [gamma0Elliptic2New_one, sToInt_def]; rfl
    have he3_1 : gamma0Elliptic3New 1 = sToInt false 1 := by
      rw [gamma0Elliptic3New_one, sToInt_def]; rfl
    have hmu_1 : ArithmeticFunction.moebius 1 = sToInt false 1 := by
      rw [ArithmeticFunction.moebius_apply_one, sToInt_def]; rfl
    have hne := checkLarge_sound hk hp₀_prime hp5₀ (primesUpTo P) (pairwise_lt_primesUpTo P)
      le_rfl hM_pos (Nat.coprime_one_left M) ((one_mul M).symm ▸ hcop_Mp₀)
      ((one_mul M).symm ▸ (hMp₀_eq.symm ▸ hN₀)) ((one_mul M).symm ▸ hpsi_Mp₀) (by omega)
      he2_1 he3_1 hmu_1 hsubM hcert2
    rw [one_mul, hMp₀_eq] at hne; exact hne h12
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    have hsubN : ∀ q ∈ N.primeFactors,
        q ∈ primesUpTo P ∧ (if q ≤ 3 then 1 else 2) ≤ N.factorization q := by
      intro q hq
      have hq_prime := Nat.prime_of_mem_primeFactors hq
      have hqf_pos : 1 ≤ N.factorization q := Nat.one_le_iff_ne_zero.mpr
        (Finsupp.mem_support_iff.mp (Nat.support_factorization N ▸ hq))
      by_cases hq3 : q ≤ 3
      · exact ⟨mem_primesUpTo_of_prime hq_prime (by omega), by simp [hq3, hqf_pos]⟩
      · have hq5 : 5 ≤ q := by
          rcases eq_or_ne q 4 with rfl | _; · exact absurd hq_prime (by decide)
          · omega
        have hqf2 : 2 ≤ N.factorization q := by
          by_contra! hlt
          exact Finset.notMem_empty q (hS ▸ Finset.mem_filter.mpr ⟨hq, hq5, by omega⟩)
        exact ⟨mem_primesUpTo_of_prime hq_prime (hle_P_of_two_le hN hpsi_le hq hqf2),
          by simp [hq3, hqf2]⟩
    have hcert1 : checkSmall k B N₀ psiMax (primesUpTo P) 1 (gamma0PsiNew 1) (gamma0CuspNew 1)
        false 1 false 1 false 1 = true := by
      rw [gamma0PsiNew_one, gamma0CuspNew_one]; exact hcert.1
    have he2_1 : gamma0Elliptic2New 1 = sToInt false 1 := by
      rw [gamma0Elliptic2New_one, sToInt_def]; rfl
    have he3_1 : gamma0Elliptic3New 1 = sToInt false 1 := by
      rw [gamma0Elliptic3New_one, sToInt_def]; rfl
    have hmu_1 : ArithmeticFunction.moebius 1 = sToInt false 1 := by
      rw [ArithmeticFunction.moebius_apply_one, sToInt_def]; rfl
    have hne := checkSmall_sound hk (primesUpTo P) (pairwise_lt_primesUpTo P) le_rfl hN
      (Nat.coprime_one_left N) ((one_mul N).symm ▸ hN₀) ((one_mul N).symm ▸ hpsi_le)
      he2_1 he3_1 hmu_1 hsubN hcert1
    rw [one_mul] at hne; exact hne h12

/-- Combined lower-bound and certificate criterion proving that
$\dim_{\mathbb{C}} S_{2k}^{\mathrm{new}}(\Gamma_0(N)) \ne B$ for all $N \ge 1$. -/
theorem omits_newspace_of_params {k B N₀ s2Up s4 wMax psiMax P : ℕ} {q : ℝ}
    (hk : 1 ≤ k) (hN₀ : 4000 ≤ N₀) (hP3 : 3 ≤ P) (hP_sq : psiMax < P ^ 2)
    (hq0 : 0 ≤ q) (hq32 : q ^ 32 ≤ (N₀ : ℝ)) (hs2_sq : (N₀ : ℝ) ≤ (s2Up : ℝ) ^ 2)
    (hs2_nat : N₀ < s2Up ^ 2) (hs4_nat : N₀ ≤ s4 ^ 4)
    (hw : (4.862 : ℝ) * (s4 : ℝ) < (wMax : ℝ) + 1)
    (hval : (B : ℝ) < ((2 * (k : ℝ) - 1) / 12) * (1 / 9.930) * q ^ 31 -
      (1 / 2 : ℝ) * (s2Up : ℝ) - (5 / 6 : ℝ) * 4.862 * (s4 : ℝ) - 1)
    (hpsi_bound :
      12 * B + 6 * (s2Up - 1) + 7 * wMax + (if k = 1 then 12 else 0) ≤ (2 * k - 1) * psiMax)
    (hcert : checkNewOmissionCert k B N₀ psiMax P = true) :
    ∀ N : ℕ, 1 ≤ N → Module.finrank ℂ (cuspFormsNewGamma0 N (2 * (k : ℤ))) ≠ B := by
  have hs2_pos : 1 ≤ s2Up := by by_contra! h0; interval_cases s2Up; omega
  refine omits_finrank_cuspFormsNewGamma0_of_newDimLowerBound hk hN₀
    (lt_newDimLowerBound_of_pow_bounds hk hq0 (Nat.cast_nonneg _) (Nat.cast_nonneg _) hq32 hs2_sq
      (by rw [← Nat.cast_pow]; exact Nat.cast_le.mpr hs4_nat) hval) fun N hN hle ↦ ?_
  rw [finrank_cuspFormsNewGamma0_eq_newCuspDimNat hN hk]
  exact newCuspDimNat_ne_of_cert hk hP3 hP_sq (by rwa [Nat.sub_add_cancel hs2_pos]) hs4_nat hw
    hpsi_bound hcert N hN hle

/-- Weight-$2$ omission certificate: $\dim_{\mathbb{C}} S_2^{\mathrm{new}}(\Gamma_0(N)) \ne 67846$
for all $N \ge 1$. -/
theorem finrank_cuspFormsNewGamma0_ne_of_cert_k1 {N : ℕ} (hN : 1 ≤ N) :
    Module.finrank ℂ (cuspFormsNewGamma0 N (2 * ((1 : ℕ) : ℤ))) ≠ 67846 :=
  omits_newspace_of_params (N₀ := 14060000) (s2Up := 3750) (s4 := 62) (wMax := 301)
    (psiMax := 840000) (P := 917) (q := 669 / 400) le_rfl (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num)
    (by norm_num) (by decide) (by decide +kernel) N hN

/-- Weight-$4$ omission certificate: $\dim_{\mathbb{C}} S_4^{\mathrm{new}}(\Gamma_0(N)) \ne 101$
for all $N \ge 1$. -/
theorem finrank_cuspFormsNewGamma0_ne_of_cert_k2 {N : ℕ} (hN : 1 ≤ N) :
    Module.finrank ℂ (cuspFormsNewGamma0 N (2 * ((2 : ℕ) : ℤ))) ≠ 101 :=
  omits_newspace_of_params (N₀ := 11000) (s2Up := 105) (s4 := 11) (wMax := 53)
    (psiMax := 11000) (P := 105) (q := 1337 / 1000) (by decide) (by decide) (by decide)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
    (by norm_num) (by norm_num) (by decide) (by decide +kernel) N hN

/-- Weight-$6$ omission certificate: $\dim_{\mathbb{C}} S_6^{\mathrm{new}}(\Gamma_0(N)) \ne 31$
for all $N \ge 1$. -/
theorem finrank_cuspFormsNewGamma0_ne_of_cert_k3 {N : ℕ} (hN : 1 ≤ N) :
    Module.finrank ℂ (cuspFormsNewGamma0 N (2 * ((3 : ℕ) : ℤ))) ≠ 31 :=
  omits_newspace_of_params (N₀ := 4000) (s2Up := 64) (s4 := 8) (wMax := 38)
    (psiMax := 4000) (P := 64) (q := 259 / 200) (by decide) le_rfl (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num)
    (by norm_num) (by decide) (by decide +kernel) N hN

/-- Weight-$8$ omission certificate: $\dim_{\mathbb{C}} S_8^{\mathrm{new}}(\Gamma_0(N)) \ne 16$
for all $N \ge 1$. -/
theorem finrank_cuspFormsNewGamma0_ne_of_cert_k4 {N : ℕ} (hN : 1 ≤ N) :
    Module.finrank ℂ (cuspFormsNewGamma0 N (2 * ((4 : ℕ) : ℤ))) ≠ 16 :=
  omits_newspace_of_params (N₀ := 4000) (s2Up := 64) (s4 := 8) (wMax := 38)
    (psiMax := 4000) (P := 64) (q := 259 / 200) (by decide) le_rfl (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num)
    (by norm_num) (by decide) (by decide +kernel) N hN

/-- Weight-$10$ omission certificate: $\dim_{\mathbb{C}} S_{10}^{\mathrm{new}}(\Gamma_0(N)) \ne 19$
for all $N \ge 1$. -/
theorem finrank_cuspFormsNewGamma0_ne_of_cert_k5 {N : ℕ} (hN : 1 ≤ N) :
    Module.finrank ℂ (cuspFormsNewGamma0 N (2 * ((5 : ℕ) : ℤ))) ≠ 19 :=
  omits_newspace_of_params (N₀ := 4000) (s2Up := 64) (s4 := 8) (wMax := 38)
    (psiMax := 4000) (P := 64) (q := 259 / 200) (by decide) le_rfl (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num)
    (by norm_num) (by decide) (by decide +kernel) N hN

/-- Weight-$12$ omission certificate: $\dim_{\mathbb{C}} S_{12}^{\mathrm{new}}(\Gamma_0(N)) \ne 7$
for all $N \ge 1$. -/
theorem finrank_cuspFormsNewGamma0_ne_of_cert_k6 {N : ℕ} (hN : 1 ≤ N) :
    Module.finrank ℂ (cuspFormsNewGamma0 N (2 * ((6 : ℕ) : ℤ))) ≠ 7 :=
  omits_newspace_of_params (N₀ := 4000) (s2Up := 64) (s4 := 8) (wMax := 38)
    (psiMax := 4000) (P := 64) (q := 259 / 200) (by decide) le_rfl (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num)
    (by norm_num) (by decide) (by decide +kernel) N hN

/-- Weight-$14$ omission certificate: $\dim_{\mathbb{C}} S_{14}^{\mathrm{new}}(\Gamma_0(N)) \ne 4$
for all $N \ge 1$. -/
theorem finrank_cuspFormsNewGamma0_ne_of_cert_k7 {N : ℕ} (hN : 1 ≤ N) :
    Module.finrank ℂ (cuspFormsNewGamma0 N (2 * ((7 : ℕ) : ℤ))) ≠ 4 :=
  omits_newspace_of_params (N₀ := 4000) (s2Up := 64) (s4 := 8) (wMax := 38)
    (psiMax := 4000) (P := 64) (q := 259 / 200) (by decide) le_rfl (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide) (by norm_num)
    (by norm_num) (by decide) (by decide +kernel) N hN

end CombinedCertificates

end Papers.arxiv_2507_12340
