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

public import PaperLib.NumberTheory.ModularForms.DimensionTrace.NewspaceDensityConjecture
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2507_12340.NewspaceOmissionCert
public import Papers.arxiv_2507_12340.PeriodicDensity
public import Papers.arxiv_2507_12340.WeightTwoLeastCert
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Level-Indexed Newspace Dimension Omissions, Asymptotic Multiset Density, and Conjecture Bridges

Formalizes the newspace half of Section 3 (Theorem 1.1), the asymptotic multiset
density formula of Section 1 (`a_k = \alpha k + o(k)`), and the Section 6 weight-two newspace
density conjecture bridges of Erick Ross, *Dimension sequences of modular forms*
(`arXiv:2507.12340v1`, `main.tex`, lines 119, 122–125, 185,
358–371, 577–580, 591–595).

The asymptotic multiset density theorems (`hasMultisetDensity_of_tendsto_div`,
`hasMultisetDensity_of_isLittleO`) and the conditional consequence of
`ModularForm.MartinNewspaceDimensionDensityConjecture`
(`infinite_omitted_finrank_cuspFormsNewGamma0_weight_two_of_conjecture`) are proved purely under
standard Lean axioms. The newspace dimension positivity, zero-attainment classification, and
level-indexed omission theorems combine kernel-verified prime-factorization tree certificates with
the dimension formulas of `Papers.arxiv_2507_12340.DimensionFormulas` (via Shimura's cusp-form
dimension theorem `PaperLib.ModularForm.finrank_cuspForm_gamma0` under standard Lean axioms).

## Main declarations

- **Omitted dimension function, $k \ge 8$ positivity, and zero-attainment**:
  `omittedNewCuspDim`, `omittedNewCuspDim_def`, `omittedNewCuspDim_of_eight_le`,
  `finrank_cuspFormsNewGamma0_pos_of_eight_le`, `exists_finrank_cuspFormsNewGamma0_eq_zero_iff`.
- **Headline newspace omission and `IsLeast` theorems (Theorem 1.1)**:
  `finrank_cuspFormsNewGamma0_ne_sixtySevenThousandEightHundredFortySix`,
  `finrank_cuspFormsNewGamma0_ne_omittedNewCuspDim`,
  `exists_omitted_finrank_cuspFormsNewGamma0`,
  `isLeast_omitted_finrank_cuspFormsNewGamma0`.
- **Asymptotic multiset density and Section 6 conjecture bridges**:
  `hasMultisetDensity_of_tendsto_div`, `hasMultisetDensity_of_isLittleO`,
  `sixtySevenThousandEightHundredFortySix_notMem_newspaceWeightTwoDimensionSet`,
  `newspaceWeightTwoDimensionSet_ne_univ`,
  `infinite_omitted_finrank_cuspFormsNewGamma0_weight_two_of_conjecture`.

## Source correspondence

- Weight-two omission of $67846$ and Theorem 1.1 (`arXiv:2507.12340v1`, lines 119,
  122–125, 358–371, 577–580): `omittedNewCuspDim`, `finrank_cuspFormsNewGamma0_pos_of_eight_le`,
  `exists_finrank_cuspFormsNewGamma0_eq_zero_iff`,
  `finrank_cuspFormsNewGamma0_ne_sixtySevenThousandEightHundredFortySix`,
  `finrank_cuspFormsNewGamma0_ne_omittedNewCuspDim`, `exists_omitted_finrank_cuspFormsNewGamma0`,
  `isLeast_omitted_finrank_cuspFormsNewGamma0`.
- Asymptotic multiset density for $a_k = \alpha k + o(k)$ (line 185):
  `hasMultisetDensity_of_tendsto_div`, `hasMultisetDensity_of_isLittleO`.
- Section 6 weight-two newspace density conjecture bridges (lines 591–595):
  `sixtySevenThousandEightHundredFortySix_notMem_newspaceWeightTwoDimensionSet`,
  `newspaceWeightTwoDimensionSet_ne_univ`,
  `infinite_omitted_finrank_cuspFormsNewGamma0_weight_two_of_conjecture`.
-/

public section

namespace Papers.arxiv_2507_12340

open CongruenceSubgroup Matrix Matrix.SpecialLinearGroup ModularForm PaperLib.ModularForm
  ProbabilityTheory UpperHalfPlane
open scoped Asymptotics MatrixGroups ModularForm

/-! ### 1. Omitted dimension function, $k \ge 8$ positivity, and zero-attainment -/

section PositivityAndZeroAttainment

/-- Explicit natural number omitted by the level-indexed newspace cusp-form dimension sequence
$\{\dim_{\mathbb{C}} S_{2k}^{\mathrm{new}}(\Gamma_0(N))\}_{N \ge 1}$ (`arXiv:2507.12340v1`,
lines 119, 125, 370). -/
def omittedNewCuspDim (k : ℕ) : ℕ :=
  if k = 1 then 67846 else if k = 2 then 101 else if k = 3 then 31 else if k = 4 then 16
  else if k = 5 then 19 else if k = 6 then 7 else if k = 7 then 4 else 0

/-- Defining equation for `omittedNewCuspDim`. -/
theorem omittedNewCuspDim_def (k : ℕ) :
    omittedNewCuspDim k =
      if k = 1 then 67846 else if k = 2 then 101 else if k = 3 then 31 else if k = 4 then 16
      else if k = 5 then 19 else if k = 6 then 7 else if k = 7 then 4 else 0 := by rfl

/-- For $k \ge 8$, `omittedNewCuspDim k` equals $0$. -/
@[simp]
theorem omittedNewCuspDim_of_eight_le {k : ℕ} (hk : 8 ≤ k) : omittedNewCuspDim k = 0 := by
  rw [omittedNewCuspDim_def]; split_ifs <;> omega

/-- For every level $N \ge 1$ and $k \ge 8$, the cuspidal newspace
$S_{2k}^{\mathrm{new}}(\Gamma_0(N))$ has strictly positive complex dimension
(`arXiv:2507.12340v1`, lines 359, 370). -/
theorem finrank_cuspFormsNewGamma0_pos_of_eight_le {N k : ℕ} (hN : 1 ≤ N) (hk : 8 ≤ k) :
    1 ≤ Module.finrank ℂ (cuspFormsNewGamma0 N (2 * (k : ℤ))) := by
  rw [finrank_cuspFormsNewGamma0_eq_newCuspDimNat hN (by omega)]
  have h12 := twelve_mul_newCuspDimNat_eq N k hN (by omega)
  rw [ite_eq_right_iff.mpr (by omega)] at h12
  have hpsi : (1 : ℤ) ≤ gamma0PsiNew N := by exact_mod_cast gamma0PsiNew_pos hN
  have hlead : 15 * (gamma0PsiNew N : ℤ) ≤ (2 * (k : ℤ) - 1) * (gamma0PsiNew N : ℤ) :=
    mul_le_mul_of_nonneg_right (by omega) (by omega)
  have he2 : -(3 * (gamma0PsiNew N : ℤ)) ≤ c2Int12 k * gamma0Elliptic2New N := by
    linarith [mul_le_mul (abs_c2Int12_le k) (abs_gamma0Elliptic2New_le_gamma0PsiNew N)
      (abs_nonneg _) (by omega), abs_mul (c2Int12 k) (gamma0Elliptic2New N),
      neg_abs_le (c2Int12 k * gamma0Elliptic2New N)]
  have he3_raw := abs_gamma0Elliptic3New_le_gamma0PsiNew N
  by_cases hv2 : N.factorization 2 = 1
  · have hcusp : gamma0CuspNew N = 0 :=
      gamma0CuspNew_eq_zero_of_odd_factorization (p := 2) (by rw [hv2]; exact odd_one)
    simp only [hv2, ↓reduceIte] at he3_raw
    have he3 : -(8 * (gamma0PsiNew N : ℤ)) ≤ c3Int12 k * gamma0Elliptic3New N := by
      linarith [mul_le_mul (abs_c3Int12_le k) he3_raw (abs_nonneg _) (by omega),
        abs_mul (c3Int12 k) (gamma0Elliptic3New N), neg_abs_le (c3Int12 k * gamma0Elliptic3New N)]
    rw [hcusp] at h12; omega
  · simp only [hv2, ↓reduceIte, one_mul] at he3_raw
    have hcusp : (gamma0CuspNew N : ℤ) ≤ gamma0PsiNew N := by
      exact_mod_cast gamma0CuspNew_le_gamma0PsiNew N
    have he3 : -(4 * (gamma0PsiNew N : ℤ)) ≤ c3Int12 k * gamma0Elliptic3New N := by
      linarith [mul_le_mul (abs_c3Int12_le k) he3_raw (abs_nonneg _) (by omega),
        abs_mul (c3Int12 k) (gamma0Elliptic3New N), neg_abs_le (c3Int12 k * gamma0Elliptic3New N)]
    omega

/-- For $k \ge 1$, the sequence $\{\dim_{\mathbb{C}} S_{2k}^{\mathrm{new}}(\Gamma_0(N))\}_{N \ge 1}$
contains $0$ if and only if $k \in \{1, 2, 3, 4, 5, 6, 7\}$ (`arXiv:2507.12340v1`, line 359). -/
theorem exists_finrank_cuspFormsNewGamma0_eq_zero_iff {k : ℕ} (hk : 1 ≤ k) :
    (∃ N : ℕ, 1 ≤ N ∧ Module.finrank ℂ (cuspFormsNewGamma0 N (2 * (k : ℤ))) = 0) ↔
      k ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ) := by
  constructor
  · rintro ⟨N, hN, h0⟩; by_contra hk_not
    have hk8 : 8 ≤ k := by simp at hk_not; omega
    have hpos := finrank_cuspFormsNewGamma0_pos_of_eight_le hN hk8; omega
  · intro hk_mem
    by_cases hk6 : k = 6
    · subst hk6; refine ⟨2, by decide, ?_⟩
      rw [finrank_cuspFormsNewGamma0_eq_newCuspDimNat (by decide) (by decide)]
      have h := twelve_mul_newCuspDimNat_eq 2 6 (by decide) (by decide)
      have hp2 := gamma0PsiNew_prime_pow Nat.prime_two le_rfl
      have hc2 := gamma0CuspNew_prime_pow Nat.prime_two le_rfl
      have he2 := gamma0Elliptic2New_prime_pow Nat.prime_two le_rfl
      have he3 := gamma0Elliptic3New_prime_pow Nat.prime_two le_rfl
      simp only [pow_one, true_or, ↓reduceIte] at hp2 hc2 he2 he3
      rw [hp2, hc2, he2, he3, show c2Int12 6 = 3 by decide,
        show c3Int12 6 = 4 by decide] at h
      simp only [show (6 : ℕ) ≠ 1 by decide, ↓reduceIte] at h
      omega
    · refine ⟨1, le_rfl, ?_⟩
      rw [finrank_cuspFormsNewGamma0_eq_newCuspDimNat le_rfl hk]
      have h := twelve_mul_newCuspDimNat_eq 1 k le_rfl hk
      rw [gamma0PsiNew_one, gamma0CuspNew_one, gamma0Elliptic2New_one, gamma0Elliptic3New_one,
        ArithmeticFunction.moebius_apply_one] at h
      rcases (by simp at hk_mem; omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show c2Int12 1 = -3 by decide, show c3Int12 1 = -4 by decide] at h
        simp only [↓reduceIte] at h; omega
      · rw [show c2Int12 2 = 3 by decide, show c3Int12 2 = 0 by decide] at h
        simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at h; omega
      · rw [show c2Int12 3 = -3 by decide, show c3Int12 3 = 4 by decide] at h
        simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte] at h; omega
      · rw [show c2Int12 4 = 3 by decide, show c3Int12 4 = -4 by decide] at h
        simp only [show (4 : ℕ) ≠ 1 by decide, ↓reduceIte] at h; omega
      · rw [show c2Int12 5 = -3 by decide, show c3Int12 5 = 0 by decide] at h
        simp only [show (5 : ℕ) ≠ 1 by decide, ↓reduceIte] at h; omega
      · rw [show c2Int12 7 = -3 by decide, show c3Int12 7 = -4 by decide] at h
        simp only [show (7 : ℕ) ≠ 1 by decide, ↓reduceIte] at h; omega

end PositivityAndZeroAttainment

/-! ### 2. Headline newspace omission and `IsLeast` theorems (Theorem 1.1) -/

section HeadlineOmissionAndIsLeast

/-- For every level $N \ge 1$ and $k \ge 1$, the cuspidal newspace dimension satisfies
$\dim_{\mathbb{C}} S_{2k}^{\mathrm{new}}(\Gamma_0(N)) \ne \mathrm{omittedNewCuspDim}(k)$
(`arXiv:2507.12340v1`, lines 119, 122–125, 370). -/
theorem finrank_cuspFormsNewGamma0_ne_omittedNewCuspDim {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) :
    Module.finrank ℂ (cuspFormsNewGamma0 N (2 * (k : ℤ))) ≠ omittedNewCuspDim k := by
  by_cases hk8 : 8 ≤ k
  · rw [omittedNewCuspDim_of_eight_le hk8]
    have := finrank_cuspFormsNewGamma0_pos_of_eight_le hN hk8; omega
  · rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [omittedNewCuspDim_def]; simp only [↓reduceIte, Nat.reduceEqDiff])
    · exact finrank_cuspFormsNewGamma0_ne_of_cert_k1 hN
    · exact finrank_cuspFormsNewGamma0_ne_of_cert_k2 hN
    · exact finrank_cuspFormsNewGamma0_ne_of_cert_k3 hN
    · exact finrank_cuspFormsNewGamma0_ne_of_cert_k4 hN
    · exact finrank_cuspFormsNewGamma0_ne_of_cert_k5 hN
    · exact finrank_cuspFormsNewGamma0_ne_of_cert_k6 hN
    · exact finrank_cuspFormsNewGamma0_ne_of_cert_k7 hN

/-- For every level $N \ge 1$, $\dim_{\mathbb{C}} S_2^{\mathrm{new}}(\Gamma_0(N)) \ne 67846$
(`arXiv:2507.12340v1`, line 119). -/
theorem finrank_cuspFormsNewGamma0_ne_sixtySevenThousandEightHundredFortySix {N : ℕ}
    (hN : 1 ≤ N) :
    Module.finrank ℂ (cuspFormsNewGamma0 N 2) ≠ 67846 := by
  simpa [omittedNewCuspDim_def] using
    finrank_cuspFormsNewGamma0_ne_omittedNewCuspDim (k := 1) hN le_rfl

/-- **Theorem 1.1 (newspace half)**: for each fixed $k \ge 1$, the
level-indexed sequence $\{\dim_{\mathbb{C}} S_{2k}^{\mathrm{new}}(\Gamma_0(N))\}_{N \ge 1}$ omits
some natural number (`arXiv:2507.12340v1`, lines 122–124). -/
theorem exists_omitted_finrank_cuspFormsNewGamma0 {k : ℕ} (hk : 1 ≤ k) :
    ∃ n : ℕ, ∀ N : ℕ, 1 ≤ N → Module.finrank ℂ (cuspFormsNewGamma0 N (2 * (k : ℤ))) ≠ n :=
  ⟨omittedNewCuspDim k, fun _ hN ↦ finrank_cuspFormsNewGamma0_ne_omittedNewCuspDim hN hk⟩

private lemma nat_beq_false_iff {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
  rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]

private def stripPrime (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0, 0)
  | fuel + 1, n =>
    cond (Nat.beq (n % p) 0)
      (let (r, rem) := stripPrime p fuel (n / p); (r + 1, rem)) (0, n)

private lemma stripPrime_sound {p : ℕ} (hp : p.Prime) :
    ∀ fuel n r rem : ℕ, stripPrime p fuel n = (r, rem) → 1 ≤ rem → n = p ^ r * rem ∧ ¬ p ∣ rem
  | 0, _, _, _, h, hrem => by simp [stripPrime] at h; omega
  | fuel + 1, n, r, rem, h, hrem => by
    simp only [stripPrime] at h
    cases hmod : Nat.beq (n % p) 0 <;> rw [hmod] at h
    · simp only [Bool.cond_false, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨by simp, fun hd ↦ absurd (Nat.dvd_iff_mod_eq_zero.mp hd)
        (nat_beq_false_iff.mp hmod)⟩
    · simp only [Bool.cond_true, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      have hdvd : p ∣ n := Nat.dvd_iff_mod_eq_zero.mpr (Nat.beq_eq.mp hmod)
      obtain ⟨heq, hnd⟩ := stripPrime_sound hp fuel (n / p) _ _ rfl hrem
      exact ⟨by rw [pow_succ', mul_assoc, ← heq, Nat.mul_div_cancel' hdvd], hnd⟩

private def evalInvs : List ℕ → ℕ → Option (ℕ × ℕ × Bool × ℕ × Bool × ℕ)
  | [], n =>
    cond (Nat.beq n 1) (some (1, 1, false, 1, false, 1))
      (cond (isPrimeBool n) (some (n - 1, 0, e2Sign n 1, e2Mag n 1, e3Sign n 1, e3Mag n 1)) none)
  | p :: rest, n =>
    cond (isPrimeBool p)
      (let (r, rem) := stripPrime p 12 n
       cond (Nat.beq rem 0) none
         (cond (Nat.beq r 0) (evalInvs rest rem)
           (match evalInvs rest rem with
            | some (psi, cusp, se2, ae2, se3, ae3) =>
              some (psiPP p r * psi, cuspPP p r * cusp,
                bne (e2Sign p r) se2, e2Mag p r * ae2, bne (e3Sign p r) se3, e3Mag p r * ae3)
            | none => none)))
      none

private lemma evalInvs_sound :
    ∀ (ps : List ℕ) {n psi cusp : ℕ} {se2 : Bool} {ae2 : ℕ} {se3 : Bool} {ae3 : ℕ},
      evalInvs ps n = some (psi, cusp, se2, ae2, se3, ae3) →
      1 ≤ n ∧ gamma0PsiNew n = psi ∧ gamma0CuspNew n = cusp ∧
        gamma0Elliptic2New n = sToInt se2 ae2 ∧ gamma0Elliptic3New n = sToInt se3 ae3
  | [], n, psi, cusp, se2, ae2, se3, ae3, h => by
    simp only [evalInvs] at h
    cases hn1 : Nat.beq n 1 <;> rw [hn1] at h
    · cases hnp : isPrimeBool n <;> rw [hnp] at h
      · simp at h
      · simp only [Bool.cond_false, Bool.cond_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
        have hp := isPrimeBool_eq_true_iff.mp hnp
        obtain ⟨p1, p2, p3, p4, _⟩ := prime_pow_invariants hp le_rfl
        rw [pow_one, psiPP_one] at p1; rw [pow_one, cuspPP_one] at p2
        rw [pow_one] at p3 p4
        exact ⟨hp.pos, p1, p2, p3, p4⟩
    · rw [Nat.beq_eq.mp hn1]
      simp only [Bool.cond_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨le_rfl, gamma0PsiNew_one, gamma0CuspNew_one, gamma0Elliptic2New_one,
        gamma0Elliptic3New_one⟩
  | p :: rest, n, psi, cusp, se2, ae2, se3, ae3, h => by
    simp only [evalInvs] at h
    cases hpb : isPrimeBool p <;> rw [hpb] at h
    · simp at h
    · have hp := isPrimeBool_eq_true_iff.mp hpb
      rcases hsp : stripPrime p 12 n with ⟨r, rem⟩
      simp only [Bool.cond_true, hsp] at h
      cases hrem0 : Nat.beq rem 0 <;> rw [hrem0] at h
      · have hrem_ne := nat_beq_false_iff.mp hrem0
        obtain ⟨hn_eq, hndvd⟩ := stripPrime_sound hp 12 n r rem hsp (by omega)
        cases hr0 : Nat.beq r 0 <;> rw [hr0] at h
        · have hr_ne := nat_beq_false_iff.mp hr0
          simp only [Bool.cond_false] at h
          cases hev : evalInvs rest rem with
          | none => simp [hev] at h
          | some v =>
            simp only [hev, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
            obtain ⟨hrem1, h1, h2, h3, h4⟩ := evalInvs_sound rest hev
            have hcop := (hp.coprime_iff_not_dvd.mpr hndvd).pow_left r
            obtain ⟨p1, p2, p3, p4, _⟩ := prime_pow_invariants (r := r) hp (by omega)
            rw [hn_eq]
            exact ⟨Nat.mul_pos (Nat.pow_pos hp.pos) hrem1,
              by rw [gamma0PsiNew_mul_of_coprime hcop, p1, h1],
              by rw [gamma0CuspNew_mul_of_coprime hcop, p2, h2],
              by rw [gamma0Elliptic2New_mul_of_coprime hcop, p3, h3, sToInt_mul],
              by rw [gamma0Elliptic3New_mul_of_coprime hcop, p4, h4, sToInt_mul]⟩
        · rw [Nat.beq_eq.mp hr0, pow_zero, one_mul] at hn_eq; subst hn_eq
          simp only [Bool.cond_true] at h
          exact evalInvs_sound rest h
      · simp at h

private def checkWitnesses (k : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | N :: rest, m =>
    (match evalInvs [2, 3, 5, 7, 11, 13, 17, 19, 23, 29] N with
     | some (psi, cusp, se2, ae2, se3, ae3) =>
       !(checkSmallLeaf k m psi cusp se2 ae2 se3 ae3 false 0)
     | none => false) && checkWitnesses k rest (m + 1)

private lemma exists_of_checkWitnesses {k : ℕ} (hk : 2 ≤ k) :
    ∀ (ws : List ℕ) (m0 n : ℕ), m0 ≤ n → n < m0 + ws.length →
      checkWitnesses k ws m0 = true → ∃ N : ℕ, 1 ≤ N ∧ newCuspDimNat N k = n
  | [], _, _, _, hlt, _ => by simp at hlt; omega
  | N :: rest, m0, n, hm0, hlt, hok => by
    simp only [checkWitnesses, Bool.and_eq_true] at hok
    rcases eq_or_lt_of_le hm0 with rfl | hgt
    · cases hev : evalInvs [2, 3, 5, 7, 11, 13, 17, 19, 23, 29] N with
      | none => simp [hev] at hok
      | some v =>
        have h1 := hok.1; simp only [hev, Bool.not_eq_true'] at h1
        obtain ⟨hN1, hp, hc, he2, he3⟩ := evalInvs_sound _ hev
        have h12 := twelve_mul_newCuspDimNat_eq N k hN1 (by omega : 1 ≤ k)
        rw [ite_eq_right_iff.mpr (by omega), hp, hc, he2, he3] at h12
        have heq12 := checkSmallLeaf_eq_false (by omega : 1 ≤ k) h1
        rw [ite_eq_right_iff.mpr (by omega)] at heq12
        exact ⟨N, hN1, by omega⟩
    · exact exists_of_checkWitnesses hk rest (m0 + 1) n hgt (by simp at hlt; omega) hok.2

private def newspaceWitnessList : ℕ → List ℕ
  | 2 => [1, 5, 11, 13, 17, 23, 33, 29, 49, 37, 41, 47, 65, 53, 59, 61, 67, 71, 73, 79, 83, 166,
      89, 121, 97, 101, 107, 109, 113, 175, 143, 127, 131, 169, 137, 261, 185, 149, 302, 157, 163,
      167, 203, 173, 179, 181, 209, 191, 193, 197, 303, 882, 211, 422, 247, 223, 227, 229, 233,
      239, 241, 664, 251, 502, 257, 263, 299, 269, 411, 277, 281, 566, 323, 293, 447, 549, 307,
      311, 313, 317, 561, 872, 331, 662, 337, 722, 347, 349, 353, 359, 403, 367, 705, 373, 379,
      383, 485, 389, 591, 397, 401]
  | 3 => [1, 3, 14, 7, 11, 13, 17, 25, 19, 23, 35, 29, 62, 31, 49, 37, 41, 86, 43, 47, 65, 53,
      99, 106, 59, 61, 135, 134, 67, 71, 73]
  | 4 => [1, 2, 8, 5, 14, 22, 11, 13, 21, 25, 17, 38, 33, 23, 35, 58]
  | 5 => [1, 2, 3, 5, 14, 7, 15, 22, 11, 13, 42, 72, 17, 25, 19, 45, 46, 23, 35]
  | 6 => [2, 1, 12, 5, 9, 7, 14]
  | 7 => [1, 4, 2, 3]
  | _ => []

private lemma isLeast_omitted_finrank_cuspFormsNewGamma0_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    IsLeast {n : ℕ | ∀ N : ℕ, 1 ≤ N →
      Module.finrank ℂ (cuspFormsNewGamma0 N (2 * (k : ℤ))) ≠ n} (omittedNewCuspDim k) := by
  refine ⟨fun N hN ↦ finrank_cuspFormsNewGamma0_ne_omittedNewCuspDim hN (by omega), fun n hn ↦ ?_⟩
  by_cases hk8 : 8 ≤ k
  · rw [omittedNewCuspDim_of_eight_le hk8]; exact Nat.zero_le n
  · by_contra! hn_lt
    have hlen : n < 0 + (newspaceWitnessList k).length := by
      rcases (by omega : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl <;>
        (rw [omittedNewCuspDim_def] at hn_lt; simpa [newspaceWitnessList] using hn_lt)
    have hok : checkWitnesses k (newspaceWitnessList k) 0 = true := by
      rcases (by omega : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    obtain ⟨N, hN, hdim⟩ :=
      exists_of_checkWitnesses hk (newspaceWitnessList k) 0 n (Nat.zero_le n) hlen hok
    exact hn N hN ((finrank_cuspFormsNewGamma0_eq_newCuspDimNat hN (by omega)).trans hdim)

/-- For every $k \ge 1$, `omittedNewCuspDim k` is the least natural number omitted by the
level-indexed sequence $\{\dim_{\mathbb{C}} S_{2k}^{\mathrm{new}}(\Gamma_0(N))\}_{N \ge 1}$
(`arXiv:2507.12340v1`, lines 125, 370). -/
theorem isLeast_omitted_finrank_cuspFormsNewGamma0 {k : ℕ} (hk : 1 ≤ k) :
    IsLeast {n : ℕ | ∀ N : ℕ, 1 ≤ N →
      Module.finrank ℂ (cuspFormsNewGamma0 N (2 * (k : ℤ))) ≠ n} (omittedNewCuspDim k) := by
  by_cases hk1 : k = 1
  · subst hk1
    refine ⟨fun N hN ↦ finrank_cuspFormsNewGamma0_ne_omittedNewCuspDim hN le_rfl, fun n hn ↦ ?_⟩
    by_contra! hn_lt
    rw [omittedNewCuspDim_def] at hn_lt
    simp only [↓reduceIte] at hn_lt
    obtain ⟨N, hN, hdim⟩ := exists_finrank_cuspFormsNewGamma0_weight_two_eq n hn_lt
    exact hn N hN (by simpa using hdim)
  · exact isLeast_omitted_finrank_cuspFormsNewGamma0_of_two_le (by omega)

end HeadlineOmissionAndIsLeast

/-! ### 3. Asymptotic multiset density (`a_k = \alpha k + o(k)`) and Section 6 conjecture bridges -/

section AsymptoticDensityAndConjecture

/-- Any positive-indexed sequence $\{a_k\}_{k \ge 1}$ satisfying $a_k / k \to \alpha$ with
$\alpha > 0$ has multiset density $\alpha^{-1}$ (`arXiv:2507.12340v1`, line 185). -/
theorem hasMultisetDensity_of_tendsto_div {a : ℕ → ℕ} {α : ℝ} (hα : 0 < α)
    (htend : Filter.Tendsto (fun k : ℕ ↦ (a k : ℝ) / (k : ℝ)) Filter.atTop (nhds α)) :
    HasMultisetDensity a α⁻¹ := by
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (htend.eventually (Ioi_mem_nhds (half_lt_self hα)))
  have hfin : ∀ x : ℝ, {k : ℕ | 1 ≤ k ∧ (a k : ℝ) ≤ x}.Finite := fun x ↦ by
    refine (Set.finite_Iic (max K₀ ⌊max 0 (x / (α / 2))⌋₊)).subset fun k ⟨_, hk_le⟩ ↦ ?_
    rw [Set.mem_Iic]; by_cases hkK : k ≤ K₀
    · exact hkK.trans (le_max_left _ _)
    · have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have hgt := (lt_div_iff₀ hk_pos).mp (hK₀ k (by omega))
      have hdiv : (k : ℝ) ≤ max 0 (x / (α / 2)) :=
        ((le_div_iff₀ (by positivity)).mpr (by linarith)).trans (le_max_right _ _)
      exact (Nat.le_floor hdiv).trans (le_max_right _ _)
  refine ⟨hfin, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  set δ : ℝ := min (α / 2) (ε * α ^ 2 / 4)
  have hδ_pos : 0 < δ := by positivity
  have hδ_half : δ ≤ α / 2 := min_le_left _ _
  have hδ_eps : δ ≤ ε * α ^ 2 / 4 := min_le_right _ _
  have hα_sub_pos : 0 < α - δ := by linarith
  have hα_add_pos : 0 < α + δ := by linarith
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp
    (htend.eventually (Ioo_mem_nhds (by linarith : α - δ < α) (by linarith : α < α + δ)))
  set K : ℕ := max 1 K₁
  refine ⟨max ((α + δ) * (K : ℝ) + 1) (4 * ((K : ℝ) + 1) / ε), fun x hx ↦ ?_⟩
  have hx1 : (α + δ) * (K : ℝ) + 1 ≤ x := (le_max_left _ _).trans hx
  have hx2 : 4 * ((K : ℝ) + 1) / ε ≤ x := (le_max_right _ _).trans hx
  have hx_pos : 0 < x := by linarith [mul_nonneg hα_add_pos.le (Nat.cast_nonneg K)]
  set L : ℕ := ⌊x / (α + δ)⌋₊
  have hKL : K ≤ L := Nat.le_floor ((le_div_iff₀ hα_add_pos).mpr (by linarith))
  have hsub_low : (Finset.Icc K L : Set ℕ) ⊆ {k : ℕ | 1 ≤ k ∧ (a k : ℝ) ≤ x} := by
    intro k hk; rw [Finset.mem_coe, Finset.mem_Icc] at hk
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hlt := (div_lt_iff₀ hk_pos).mp (hK₁ k ((le_max_right 1 K₁).trans hk.1)).2
    have hkL : (k : ℝ) ≤ x / (α + δ) :=
      (Nat.cast_le.mpr hk.2).trans (Nat.floor_le (by positivity))
    exact ⟨(le_max_left 1 K₁).trans hk.1, by linarith [(le_div_iff₀ hα_add_pos).mp hkL]⟩
  have hncard_low : x / (α + δ) - (K : ℝ) ≤ ({k : ℕ | 1 ≤ k ∧ (a k : ℝ) ≤ x}.ncard : ℝ) := by
    have hc : L + 1 - K ≤ {k : ℕ | 1 ≤ k ∧ (a k : ℝ) ≤ x}.ncard := by
      have himg : (Finset.Icc K L : Set ℕ).ncard = L + 1 - K := by
        rw [Set.ncard_coe_finset, Nat.card_Icc]
      exact himg ▸ Set.ncard_le_ncard hsub_low (hfin x)
    have hc_r : (L : ℝ) + 1 - (K : ℝ) ≤ ({k : ℕ | 1 ≤ k ∧ (a k : ℝ) ≤ x}.ncard : ℝ) := by
      rw [← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_sub (by omega)]; exact Nat.cast_le.mpr hc
    linarith [Nat.lt_floor_add_one (x / (α + δ))]
  set U : ℕ := max K ⌊x / (α - δ)⌋₊
  have hsub_up : {k : ℕ | 1 ≤ k ∧ (a k : ℝ) ≤ x} ⊆ (Finset.Icc 1 U : Set ℕ) := by
    rintro k ⟨hk1, hk_le⟩; rw [Finset.mem_coe, Finset.mem_Icc]; refine ⟨hk1, ?_⟩
    by_cases hkK : k ≤ K
    · exact hkK.trans (le_max_left _ _)
    · have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have hgt := (lt_div_iff₀ hk_pos).mp (hK₁ k (by omega)).1
      exact (Nat.le_floor ((le_div_iff₀ hα_sub_pos).mpr (by linarith))).trans (le_max_right _ _)
  have hncard_up : ({k : ℕ | 1 ≤ k ∧ (a k : ℝ) ≤ x}.ncard : ℝ) ≤ x / (α - δ) + (K : ℝ) := by
    have hc : {k : ℕ | 1 ≤ k ∧ (a k : ℝ) ≤ x}.ncard ≤ ⌊x / (α - δ)⌋₊ + K := by
      have himg : (Finset.Icc 1 U : Set ℕ).ncard = U := by
        rw [Set.ncard_coe_finset, Nat.card_Icc]
        have : 1 ≤ U := (le_max_left 1 K₁).trans (le_max_left _ _); omega
      exact (himg ▸ Set.ncard_le_ncard hsub_up (Finset.Icc 1 U).finite_toSet).trans (by omega)
    have hc_r : ({k : ℕ | 1 ≤ k ∧ (a k : ℝ) ≤ x}.ncard : ℝ) ≤
        (⌊x / (α - δ)⌋₊ : ℝ) + (K : ℝ) := by exact_mod_cast hc
    linarith [Nat.floor_le (by positivity : 0 ≤ x / (α - δ))]
  have hKx_lt : (K : ℝ) / x < ε / 4 := by
    rw [div_lt_iff₀ hx_pos]; linarith [(div_le_iff₀ hε).mp hx2]
  have hd_low : α⁻¹ - (α + δ)⁻¹ ≤ ε / 4 := by
    rw [show α⁻¹ - (α + δ)⁻¹ = δ / (α * (α + δ)) by field_simp; ring, div_le_iff₀ (by positivity)]
    nlinarith [show α ^ 2 ≤ α * (α + δ) by nlinarith]
  have hd_up : (α - δ)⁻¹ - α⁻¹ ≤ ε / 2 := by
    rw [show (α - δ)⁻¹ - α⁻¹ = δ / (α * (α - δ)) by field_simp; ring, div_le_iff₀ (by positivity)]
    nlinarith [show α ^ 2 / 2 ≤ α * (α - δ) by nlinarith]
  have hdiv_low : (α + δ)⁻¹ - (K : ℝ) / x ≤
      ({k : ℕ | 1 ≤ k ∧ (a k : ℝ) ≤ x}.ncard : ℝ) / x := by
    rw [show (α + δ)⁻¹ - (K : ℝ) / x = (x / (α + δ) - (K : ℝ)) / x by field_simp]
    exact div_le_div_of_nonneg_right hncard_low hx_pos.le
  have hdiv_up : ({k : ℕ | 1 ≤ k ∧ (a k : ℝ) ≤ x}.ncard : ℝ) / x ≤
      (α - δ)⁻¹ + (K : ℝ) / x := by
    rw [show (α - δ)⁻¹ + (K : ℝ) / x = (x / (α - δ) + (K : ℝ)) / x by field_simp]
    exact div_le_div_of_nonneg_right hncard_up hx_pos.le
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- Any positive-indexed sequence $\{a_k\}_{k \ge 1}$ of the form $a_k = \alpha k + o(k)$ with
$\alpha > 0$ has multiset density $\alpha^{-1}$ (`arXiv:2507.12340v1`, line 185). -/
theorem hasMultisetDensity_of_isLittleO {a : ℕ → ℕ} {α : ℝ} (hα : 0 < α)
    (ho : (fun k : ℕ ↦ (a k : ℝ) - α * (k : ℝ)) =o[Filter.atTop] (fun k : ℕ ↦ (k : ℝ))) :
    HasMultisetDensity a α⁻¹ := by
  refine hasMultisetDensity_of_tendsto_div hα ?_
  have h0 := ho.tendsto_div_nhds_zero.add_const α
  rw [zero_add] at h0
  refine h0.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp; ring

/-- Unconditional non-membership $67846 \notin \mathrm{ModularForm.newspaceWeightTwoDimensionSet}$
(`arXiv:2507.12340v1`, lines 119, 591–594). -/
theorem sixtySevenThousandEightHundredFortySix_notMem_newspaceWeightTwoDimensionSet :
    67846 ∉ ModularForm.newspaceWeightTwoDimensionSet := by
  rw [ModularForm.mem_newspaceWeightTwoDimensionSet_iff]
  rintro ⟨N, hN, hdim⟩
  exact finrank_cuspFormsNewGamma0_ne_sixtySevenThousandEightHundredFortySix hN hdim

/-- Unconditional properness $\mathrm{ModularForm.newspaceWeightTwoDimensionSet} \ne \mathbb{N}$
(`arXiv:2507.12340v1`, lines 118–119, 591–594). -/
theorem newspaceWeightTwoDimensionSet_ne_univ :
    ModularForm.newspaceWeightTwoDimensionSet ≠ Set.univ := by
  intro huniv
  exact sixtySevenThousandEightHundredFortySix_notMem_newspaceWeightTwoDimensionSet
    (huniv ▸ Set.mem_univ 67846)

/-- Conditional on Greg Martin's weight-two newspace density conjecture
(`ModularForm.MartinNewspaceDimensionDensityConjecture`), infinitely many natural numbers are
omitted by $\{\dim_{\mathbb{C}} S_2^{\mathrm{new}}(\Gamma_0(N))\}_{N \ge 1}$
(`arXiv:2507.12340v1`, lines 592–594). -/
theorem infinite_omitted_finrank_cuspFormsNewGamma0_weight_two_of_conjecture
    (h : ModularForm.MartinNewspaceDimensionDensityConjecture) :
    {n : ℕ | ∀ N : ℕ, 1 ≤ N → Module.finrank ℂ (cuspFormsNewGamma0 N 2) ≠ n}.Infinite :=
  h.infinite_compl

end AsymptoticDensityAndConjecture

end Papers.arxiv_2507_12340
