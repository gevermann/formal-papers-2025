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

public import Papers.arxiv_2507_12340.MultiplicativeBounds
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Level-Indexed Dimension Sequences of Full Cusp-Form Spaces

Formalizes the full-space half of Section 3 of Erick Ross, *Dimension sequences of modular forms*
(`arXiv:2507.12340v1`, `main.tex`, lines 122–125, 335–357, and
574–580): for every fixed $k \ge 1$, the level-indexed full cusp-form dimension sequence
$\{\dim_{\mathbb{C}} S_{2k}(\Gamma_0(N))\}_{N \ge 1}$ omits some natural number
(Theorem 1.1), with least omitted dimension `omittedCuspDim k` equal to
$150, 23, 2, 4, 4, 1$ for $k = 1, 2, 3, 4, 5, 7$, respectively, and $0$ for all other $k \ge 1$.

The level-$1$ vanishing characterization (`finrank_cuspForm_gamma0_one_eq_zero_iff`) and the
non-vanishing reduction for $k \notin \{1, 2, 3, 4, 5, 7\}$
(`finrank_cuspForm_gamma0_ne_zero_of_not_mem`) are proved purely under standard Lean axioms. The
general-level omission and least-omitted-dimension theorems combine them with the lower-bound
criterion from `Papers.arxiv_2507_12340.MultiplicativeBounds` and the full-space dimension
formula from `Papers.arxiv_2507_12340.DimensionFormulas` (via Shimura's cusp-form dimension
theorem `PaperLib.ModularForm.finrank_cuspForm_gamma0` under standard Lean axioms).

## Main declarations

- `omittedCuspDim`, `omittedCuspDim_def`: first omitted full-space dimension.
- `finrank_cuspForm_gamma0_one_eq_zero_iff`, `finrank_cuspForm_gamma0_ne_zero_of_not_mem`:
  level-$1$ vanishing characterization and $k \notin \{1, 2, 3, 4, 5, 7\}$ reduction.
- `finrank_cuspForm_gamma0_ne_omittedCuspDim`, `exists_omitted_finrank_cuspForm_gamma0`,
  `isLeast_omitted_finrank_cuspForm_gamma0`: full-space half of Theorem 1.1 and least
  omitted dimension.

## Source correspondence

- Theorem 1.1 full-space half and first omitted dimension (`arXiv:2507.12340v1`,
  lines 122–125, 335–357, 574–580): `omittedCuspDim`, `finrank_cuspForm_gamma0_one_eq_zero_iff`,
  `finrank_cuspForm_gamma0_ne_zero_of_not_mem`, `finrank_cuspForm_gamma0_ne_omittedCuspDim`,
  `exists_omitted_finrank_cuspForm_gamma0`, `isLeast_omitted_finrank_cuspForm_gamma0`.
-/

public section

namespace Papers.arxiv_2507_12340

open CongruenceSubgroup Matrix Matrix.SpecialLinearGroup ModularForm PaperLib.ModularForm
  UpperHalfPlane
open scoped MatrixGroups ModularForm

/-! ### 1. First omitted dimension and level-$1$ vanishing reduction -/

section LevelOneReduction

/-- First natural number omitted by the level-indexed full cusp-form dimension sequence
$\{\dim_{\mathbb{C}} S_{2k}(\Gamma_0(N))\}_{N \ge 1}$ (`arXiv:2507.12340v1`, lines 125 and 356):
$150, 23, 2, 4, 4, 1$ for $k = 1, 2, 3, 4, 5, 7$, respectively, and $0$ for all other $k$. -/
def omittedCuspDim (k : ℕ) : ℕ :=
  if k = 1 then 150 else if k = 2 then 23 else if k = 3 then 2
  else if k = 4 then 4 else if k = 5 then 4 else if k = 7 then 1 else 0

/-- Defining equation for `omittedCuspDim`. -/
theorem omittedCuspDim_def (k : ℕ) : omittedCuspDim k =
    if k = 1 then 150 else if k = 2 then 23 else if k = 3 then 2
    else if k = 4 then 4 else if k = 5 then 4 else if k = 7 then 1 else 0 := by rfl

/-- Level-$1$ vanishing characterization (`arXiv:2507.12340v1`, lines 341 and 575): for $k \ge 1$,
$\dim_{\mathbb{C}} S_{2k}(\Gamma_0(1)) = 0$ if and only if $k \in \{1, 2, 3, 4, 5, 7\}$, proved
purely under standard Lean axioms. -/
theorem finrank_cuspForm_gamma0_one_eq_zero_iff {k : ℕ} (hk : 1 ≤ k) :
    Module.finrank ℂ (CuspForm ((Gamma0 1).map (mapGL ℝ)) (2 * (k : ℤ))) = 0 ↔
      k ∈ ({1, 2, 3, 4, 5, 7} : Finset ℕ) := by
  rw [← Nat.cast_eq_zero (R := ℚ), PaperLib.ModularForm.finrank_cuspForm_gamma0_one hk]
  by_cases hk7 : k ≤ 7
  · interval_cases k <;>
      simp [shimuraCuspDimRat_def, gamma0Psi_one, gamma0CuspCount_one, gamma0Elliptic2Count_one,
        gamma0Elliptic3Count_one, cuspDimCoeff2_def, cuspDimCoeff3_def] <;> norm_num
  · refine iff_of_false ?_ (by simp; omega)
    rw [shimuraCuspDimRat_def, gamma0Psi_one, gamma0CuspCount_one, gamma0Elliptic2Count_one,
      gamma0Elliptic3Count_one, ite_eq_right_iff.mpr fun hk1 ↦ absurd hk1 (by omega)]
    have hk_rat : (8 : ℚ) ≤ k := by exact_mod_cast (by omega : 8 ≤ k)
    push_cast
    linarith [neg_le_of_abs_le (abs_cuspDimCoeff2_le k), neg_le_of_abs_le (abs_cuspDimCoeff3_le k)]

/-- For every $k \ge 1$ with $k \notin \{1, 2, 3, 4, 5, 7\}$ and every level $N \ge 1$,
$\dim_{\mathbb{C}} S_{2k}(\Gamma_0(N)) \ne 0$ (`arXiv:2507.12340v1`, lines 341, 356, and 575),
proved purely under standard Lean axioms. -/
theorem finrank_cuspForm_gamma0_ne_zero_of_not_mem {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k)
    (hk_mem : k ∉ ({1, 2, 3, 4, 5, 7} : Finset ℕ)) :
    Module.finrank ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) (2 * (k : ℤ))) ≠ 0 := by
  have : NeZero N := ⟨by omega⟩
  have := mt (finrank_cuspForm_gamma0_one_eq_zero_iff hk).mp hk_mem
  have := ModularForm.finrank_cuspForm_gamma0_le_of_dvd (one_dvd N) (2 * (k : ℤ)); omega

end LevelOneReduction

/-! ### 2. Prime-power search certificate for finite level ranges -/

section FiniteRangeCertificate

private structure FullInv where (psi nuInf nu2 nu3 : ℕ)
private def fullInvOf (N : ℕ) : FullInv :=
  ⟨gamma0Psi N, gamma0CuspCount N, gamma0Elliptic2Count N, gamma0Elliptic3Count N⟩
private def fullInvOne : FullInv := ⟨1, 1, 1, 1⟩
private lemma fullInvOf_one : fullInvOf 1 = fullInvOne := by
  simp [fullInvOf, fullInvOne, gamma0Psi_one, gamma0CuspCount_one, gamma0Elliptic2Count_one,
    gamma0Elliptic3Count_one]

private lemma bif_beq_eq_ite {α : Type*} (a b : ℕ) (t e : α) :
    (bif Nat.beq a b then t else e) = if a = b then t else e := by by_cases h : a = b <;> simp [h]
private lemma nat_beq_false_iff {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
  rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]
private lemma nat_ble_false_iff {a b : ℕ} : Nat.ble a b = false ↔ ¬ a ≤ b := by
  rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]

private def fullInvMulPrimePow (inv : FullInv) (p r : ℕ) : FullInv :=
  ⟨inv.psi * ((p + 1) * p ^ (r - 1)),
   inv.nuInf * (bif Nat.beq (r % 2) 1 then 2 * p ^ ((r - 1) / 2) else (p + 1) * p ^ (r / 2 - 1)),
   inv.nu2 * (bif Nat.beq p 2 then (bif Nat.beq r 1 then 1 else 0)
     else bif Nat.beq (p % 4) 1 then 2 else 0),
   inv.nu3 * (bif Nat.beq p 3 then (bif Nat.beq r 1 then 1 else 0)
     else bif Nat.beq (p % 3) 1 then 2 else 0)⟩

private lemma fullInvOf_mul_prime_pow {m p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    (hcop : Nat.Coprime m (p ^ r)) :
    fullInvOf (m * p ^ r) = fullInvMulPrimePow (fullInvOf m) p r := by
  simp only [fullInvOf, fullInvMulPrimePow, bif_beq_eq_ite, gamma0Psi_mul_of_coprime hcop,
    gamma0Psi_prime_pow hp hr, gamma0CuspCount_mul_of_coprime hcop, gamma0CuspCount_prime_pow hp hr,
    gamma0Elliptic2Count_mul_of_coprime hcop, gamma0Elliptic2Count_prime_pow hp hr,
    gamma0Elliptic3Count_mul_of_coprime hcop, gamma0Elliptic3Count_prime_pow hp hr]

private def c2Int (k : ℕ) : ℤ := 12 * ((2 * k / 4 : ℕ) : ℤ) - 3 * (2 * (k : ℤ) - 1)
private def c3Int (k : ℕ) : ℤ := 12 * ((2 * k / 3 : ℕ) : ℤ) - 4 * (2 * (k : ℤ) - 1)
private def dim12Formula (k : ℕ) (inv : FullInv) : ℤ :=
  (2 * (k : ℤ) - 1) * (inv.psi : ℤ) - 6 * (inv.nuInf : ℤ) +
    c2Int k * (inv.nu2 : ℤ) + c3Int k * (inv.nu3 : ℤ) + bif Nat.beq k 1 then 12 else 0

private lemma twelve_mul_cuspDimNat_eq {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) :
    12 * (cuspDimNat N k : ℤ) = dim12Formula k (fullInvOf N) := by
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, cuspDimNat_cast_rat hN hk,
    shimuraCuspDimRat_def, cuspDimCoeff2_def, cuspDimCoeff3_def]
  simp only [fullInvOf, c2Int, c3Int, dim12Formula, bif_beq_eq_ite]
  generalize (2 * k / 4 : ℕ) = a2, (2 * k / 3 : ℕ) = a3; split_ifs <;> push_cast <;> ring

private def noDivisorUpTo (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d =>
    bif Nat.ble (n + 1) (d * d) then true else !Nat.beq (n % d) 0 && noDivisorUpTo n fuel (d + 2)
private def fastIsPrime (p : ℕ) : Bool :=
  bif Nat.ble (p + 1) 2 then false
  else bif Nat.beq p 2 then true else !Nat.beq (p % 2) 0 && noDivisorUpTo p 25 3

private lemma noDivisorUpTo_sound {n fuel d : ℕ} (hn2 : 2 ≤ n) (hodd : n % 2 ≠ 0)
    (hd_odd : d % 2 = 1) (hd3 : 3 ≤ d) (hall : ∀ m, 2 ≤ m → m < d → ¬ m ∣ n)
    (h : noDivisorUpTo n fuel d = true) : n.Prime := by
  induction fuel generalizing d with
  | zero => simp [noDivisorUpTo] at h
  | succ fuel ih =>
    rw [noDivisorUpTo] at h; cases hsq : Nat.ble (n + 1) (d * d)
    · rw [hsq, Bool.cond_false, Bool.and_eq_true, Bool.not_eq_true', nat_beq_false_iff] at h
      refine ih (by omega) (by omega) (fun m hm2 hmlt hmdvd ↦ ?_) h.2
      by_cases hlt : m < d
      · exact hall m hm2 hlt hmdvd
      · rcases (by omega : m = d ∨ m = d + 1) with rfl | rfl
        · exact h.1 (Nat.mod_eq_zero_of_dvd hmdvd)
        · exact hodd (Nat.mod_eq_zero_of_dvd (dvd_trans ⟨(d + 1) / 2, by omega⟩ hmdvd))
    · have hlt_sq : n < d * d := Nat.ble_eq.mp hsq
      refine Nat.prime_def_le_sqrt.mpr ⟨hn2, fun m hm2 hmsqrt hmdvd ↦ ?_⟩
      have hmsq := Nat.le_sqrt.mp hmsqrt; exact hall m hm2 (by nlinarith) hmdvd

private lemma noDivisorUpTo_complete {n fuel d : ℕ} (hp : n.Prime) (hd2 : 2 ≤ d)
    (hbound : n < (d + 2 * fuel) * (d + 2 * fuel)) :
    noDivisorUpTo n (fuel + 1) d = true := by
  induction fuel generalizing d with
  | zero =>
    rw [Nat.mul_zero, add_zero] at hbound; rw [noDivisorUpTo, Nat.ble_eq.mpr hbound, Bool.cond_true]
  | succ fuel ih =>
    rw [noDivisorUpTo]; cases hsq : Nat.ble (n + 1) (d * d)
    · rw [Bool.cond_false, Bool.and_eq_true, Bool.not_eq_true', nat_beq_false_iff]
      have hge : d * d ≤ n := by have := nat_ble_false_iff.mp hsq; omega
      refine ⟨fun hmod ↦ ?_, ih (by omega) (by ring_nf at hbound ⊢; exact hbound)⟩
      have hdn : d < n := by nlinarith
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
    · rfl

private lemma fastIsPrime_eq_true_iff {p : ℕ} (hp_le : p ≤ 2600) :
    fastIsPrime p = true ↔ p.Prime := by
  unfold fastIsPrime; by_cases hp2 : p < 2
  · rw [Nat.ble_eq.mpr hp2, Bool.cond_true]; exact ⟨by simp, fun hp ↦ absurd hp.two_le (by omega)⟩
  · rw [nat_ble_false_iff.mpr hp2, Bool.cond_false]; by_cases heq2 : p = 2
    · subst heq2; simp [Nat.prime_two]
    · rw [nat_beq_false_iff.mpr heq2, Bool.cond_false, Bool.and_eq_true, Bool.not_eq_true',
        nat_beq_false_iff]
      refine ⟨fun h ↦ noDivisorUpTo_sound (by omega) h.1 rfl le_rfl
          (fun m hm2 hm3 hmdvd ↦ h.1 (Nat.mod_eq_zero_of_dvd (by rwa [show 2 = m by omega]))) h.2,
        fun hp ↦ ⟨fun hmod ↦ ?_,
          noDivisorUpTo_complete (fuel := 24) hp (by decide) (by norm_num; omega)⟩⟩
      rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega

private def smallPrimes (P : ℕ) : List ℕ := (List.range (P + 1)).filter fastIsPrime
private lemma mem_smallPrimes_iff {P p : ℕ} (hP : P ≤ 2600) :
    p ∈ smallPrimes P ↔ p ≤ P ∧ p.Prime := by
  simp only [smallPrimes, List.mem_filter, List.mem_range, Nat.lt_succ_iff]
  exact and_congr_right fun hp_le ↦ fastIsPrime_eq_true_iff (le_trans hp_le hP)
private lemma pairwise_lt_smallPrimes (P : ℕ) : List.Pairwise (· < ·) (smallPrimes P) :=
  List.Pairwise.filter _ List.pairwise_lt_range

private def hasCompositeWitness (p : ℕ) : Bool :=
  (Nat.ble 6 p && Nat.beq (p % 5) 0) || (Nat.ble 8 p && Nat.beq (p % 7) 0) ||
    (Nat.ble 14 p && Nat.beq (p % 13) 0)

private lemma not_prime_of_hasCompositeWitness {p : ℕ} (h : hasCompositeWitness p = true) :
    ¬ p.Prime := by
  simp only [hasCompositeWitness, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  intro hp
  rcases h with (⟨_, hmod⟩ | ⟨_, hmod⟩) | ⟨_, hmod⟩ <;>
    (rcases hp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero hmod) with h1 | h2 <;> omega)

private def checkResidueCase (k : ℕ) (target12 : ℤ) (N₀ m : ℕ) (inv : FullInv)
    (maxS1 mod12 n2p n3p : ℕ) : Bool :=
  let lhsNat : ℕ := (2 * k - 1) * inv.psi
  let rhsNat : ℕ := (target12 - (bif Nat.beq k 1 then 12 else 0) + 12 * (inv.nuInf : ℤ) -
    c2Int k * (inv.nu2 : ℤ) * (n2p : ℤ) - c3Int k * (inv.nu3 : ℤ) * (n3p : ℤ)).toNat
  bif Nat.beq lhsNat 0 || !Nat.beq (rhsNat % lhsNat) 0 then true
  else
    let pCand : ℕ := rhsNat / lhsNat - 1
    bif Nat.ble pCand maxS1 || Nat.ble (N₀ + 1) (m * pCand) ||
        !Nat.beq (pCand % 12) mod12 || Nat.beq (m % pCand) 0 then true
    else hasCompositeWitness pCand

private def checkLeafLargePrime (k : ℕ) (target12 : ℤ) (N₀ m : ℕ) (inv : FullInv) (s : ℕ) : Bool :=
  checkResidueCase k target12 N₀ m inv s 1 2 2 && checkResidueCase k target12 N₀ m inv s 5 2 0 &&
    checkResidueCase k target12 N₀ m inv s 7 0 2 && checkResidueCase k target12 N₀ m inv s 11 0 0

private lemma checkResidueCase_sound {k : ℕ} (hk : 1 ≤ k) {target12 : ℤ} {N₀ m maxS1 p : ℕ}
    {mod12 n2p n3p : ℕ} (hm : 1 ≤ m) (hp : p.Prime) (hs1 : maxS1 < p) (hbound : m * p ≤ N₀)
    (hnot_dvd : ¬ p ∣ m) (hmod12 : p % 12 = mod12)
    (hn2 : (if p = 2 then 1 else if p % 4 = 1 then 2 else 0) = n2p)
    (hn3 : (if p = 3 then 1 else if p % 3 = 1 then 2 else 0) = n3p)
    (hchk : checkResidueCase k target12 N₀ m (fullInvOf m) maxS1 mod12 n2p n3p = true) :
    dim12Formula k (fullInvOf (m * p)) ≠ target12 := by
  intro heq
  have hinv := fullInvOf_mul_prime_pow hp le_rfl
    ((hp.coprime_iff_not_dvd.mpr hnot_dvd).symm.pow_right 1)
  rw [pow_one] at hinv; rw [hinv] at heq
  simp only [fullInvMulPrimePow, bif_beq_eq_ite, le_refl, tsub_eq_zero_of_le, pow_zero, mul_one,
    Nat.one_mod, ↓reduceIte, hn2, hn3, dim12Formula, fullInvOf] at heq
  set lhsNat : ℕ := (2 * k - 1) * gamma0Psi m
  have hlhs_pos : 1 ≤ lhsNat := Nat.mul_pos (by omega) (gamma0Psi_pos hm)
  set rhsExpr : ℤ := target12 - (bif Nat.beq k 1 then 12 else 0) + 12 * (gamma0CuspCount m : ℤ) -
    c2Int k * (gamma0Elliptic2Count m : ℤ) * (n2p : ℤ) -
    c3Int k * (gamma0Elliptic3Count m : ℤ) * (n3p : ℤ)
  have hrhsNat : rhsExpr.toNat = lhsNat * (p + 1) := by
    have hrhs_eq : rhsExpr = ((lhsNat * (p + 1) : ℕ) : ℤ) := by
      dsimp only [rhsExpr, lhsNat]; rw [bif_beq_eq_ite, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_sub (by omega : 1 ≤ 2 * k)]; push_cast at heq ⊢; linarith
    rw [hrhs_eq, Int.toNat_natCast]
  dsimp only [checkResidueCase, fullInvOf] at hchk; change (bif _ then _ else _) = true at hchk
  rw [show (_ : ℤ).toNat = lhsNat * (p + 1) from hrhsNat] at hchk
  have hc1 : (Nat.beq lhsNat 0 || !Nat.beq (lhsNat * (p + 1) % lhsNat) 0) = false := by
    rw [Nat.mul_mod_right, Nat.beq_refl, Bool.not_true, Bool.or_false]
    exact nat_beq_false_iff.mpr (by omega)
  rw [hc1, Bool.cond_false, Nat.mul_div_cancel_left (p + 1) hlhs_pos, Nat.add_sub_cancel] at hchk
  have hc2 : (Nat.ble p maxS1 || Nat.ble (N₀ + 1) (m * p) ||
      !Nat.beq (p % 12) mod12 || Nat.beq (m % p) 0) = false := by
    rw [hmod12, Nat.beq_refl, Bool.not_true, Bool.or_false]
    simp only [Bool.or_eq_false_iff, nat_ble_false_iff, nat_beq_false_iff]
    exact ⟨⟨by omega, by omega⟩, fun h0 ↦ hnot_dvd (Nat.dvd_of_mod_eq_zero h0)⟩
  rw [hc2, Bool.cond_false] at hchk; exact not_prime_of_hasCompositeWitness hchk hp

private lemma checkLeafLargePrime_sound {k : ℕ} (hk : 1 ≤ k) {target12 : ℤ} {N₀ m maxS1 p : ℕ}
    (hm : 1 ≤ m) (hp : p.Prime) (hp5 : 5 ≤ p) (hs1 : maxS1 < p) (hbound : m * p ≤ N₀)
    (hnot_dvd : ¬ p ∣ m)
    (hchk : checkLeafLargePrime k target12 N₀ m (fullInvOf m) maxS1 = true) :
    dim12Formula k (fullInvOf (m * p)) ≠ target12 := by
  simp only [checkLeafLargePrime, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨hc1, hc5⟩, hc7⟩, hc11⟩ := hchk
  have hp2 : p % 2 ≠ 0 := fun h0 ↦ by
    rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have hp3 : p % 3 ≠ 0 := fun h0 ↦ by
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have hbase := fun {mod12 n2p n3p} ↦ checkResidueCase_sound (target12 := target12)
    (mod12 := mod12) (n2p := n2p) (n3p := n3p) hk hm hp hs1 hbound hnot_dvd
  rcases (by omega : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11) with h1 | h5 | h7 | h11
  · exact hbase h1 (by split_ifs <;> omega) (by split_ifs <;> omega) hc1
  · exact hbase h5 (by split_ifs <;> omega) (by split_ifs <;> omega) hc5
  · exact hbase h7 (by split_ifs <;> omega) (by split_ifs <;> omega) hc7
  · exact hbase h11 (by split_ifs <;> omega) (by split_ifs <;> omega) hc11

private def leafCheck (modeLarge : Bool) (k : ℕ) (target12 : ℤ) (N₀ m : ℕ) (inv : FullInv)
    (maxS1 : ℕ) : Bool :=
  bif modeLarge then checkLeafLargePrime k target12 N₀ m inv maxS1
  else dim12Formula k inv != target12

private def goExp (step cont : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, r => bif cont r then step r && goExp step cont fuel (r + 1) else true

private lemma goExp_sound {step cont : ℕ → Bool} {fuel r₀ r : ℕ}
    (hgo : goExp step cont fuel r₀ = true) (hr : r₀ ≤ r)
    (hcont : ∀ j, r₀ ≤ j → j ≤ r → cont j = true) : step r = true := by
  induction fuel generalizing r₀ with
  | zero => simp [goExp] at hgo
  | succ fuel ih =>
    rw [goExp, hcont r₀ le_rfl hr, Bool.cond_true, Bool.and_eq_true] at hgo
    exact (eq_or_lt_of_le hr).elim (fun h ↦ h ▸ hgo.1)
      fun hlt ↦ ih hgo.2 hlt fun j _ hj2 ↦ hcont j (by omega) hj2

private def forallPrimePowers (modeLarge : Bool) (k : ℕ) (target12 : ℤ) (N₀ : ℕ) :
    List ℕ → ℕ → FullInv → ℕ → Bool
  | [], m, inv, maxS1 => leafCheck modeLarge k target12 N₀ m inv maxS1
  | p :: ps, m, inv, maxS1 =>
    bif Nat.ble 5 p && Nat.ble (N₀ + 1) (m * p * (bif modeLarge then p + 1 else p)) then
      leafCheck modeLarge k target12 N₀ m inv maxS1
    else
      forallPrimePowers modeLarge k target12 N₀ ps m inv maxS1 &&
        goExp (fun r ↦
          let m' := m * p ^ r
          let s' := bif Nat.ble 5 p && Nat.beq r 1 then max maxS1 p else maxS1
          bif modeLarge && Nat.ble (N₀ + 1) (m' * (s' + 1)) then true
          else forallPrimePowers modeLarge k target12 N₀ ps m' (fullInvMulPrimePow inv p r) s')
          (fun r ↦ Nat.ble (m * p ^ r * (bif modeLarge then maxS1 + 1 else 1)) N₀) 21
          (bif modeLarge || Nat.ble p 3 then 1 else 2)

private lemma eq_one_of_primeFactors_empty {K : ℕ} (hK : 1 ≤ K)
    (hempty : ∀ q ∈ K.primeFactors, False) : K = 1 := by
  by_contra hne
  exact hempty K.minFac
    (Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hne, Nat.minFac_dvd K, by omega⟩)

private lemma forallPrimePowers_sound {modeLarge : Bool} {k : ℕ} {target12 : ℤ} {N₀ : ℕ}
    {ps : List ℕ} (hps_prime : ∀ q ∈ ps, q.Prime) (hps_pw : List.Pairwise (· < ·) ps)
    {m K maxS1 pMax : ℕ} (hm : 1 ≤ m) (hK : 1 ≤ K)
    (hm_lt : ∀ q ∈ m.primeFactors, ∀ p' ∈ ps, q < p') (hK_mem : ∀ q ∈ K.primeFactors, q ∈ ps)
    (hmode : if modeLarge then 5 ≤ pMax ∧ m * K * pMax ≤ N₀ ∧ maxS1 < pMax ∧
        ∀ q ∈ K.primeFactors, 5 ≤ q → K.factorization q = 1 → q < pMax
      else m * K ≤ N₀ ∧ ∀ q ∈ K.primeFactors, q ≤ 3 ∨ 2 ≤ K.factorization q)
    (hchk : forallPrimePowers modeLarge k target12 N₀ ps m (fullInvOf m) maxS1 = true) :
    ∃ finalS1, (if modeLarge then finalS1 < pMax else True) ∧
      leafCheck modeLarge k target12 N₀ (m * K) (fullInvOf (m * K)) finalS1 = true := by
  induction ps generalizing m K maxS1 with
  | nil =>
    have hK1 : K = 1 := eq_one_of_primeFactors_empty hK fun q hq ↦ by simpa using hK_mem q hq
    subst hK1; rw [mul_one]; exact ⟨maxS1, by cases modeLarge <;> simp_all, hchk⟩
  | cons p ps ih =>
    have hp : p.Prime := hps_prime p List.mem_cons_self
    have hps'_prime : ∀ q ∈ ps, q.Prime := fun q hq ↦ hps_prime q (List.mem_cons_of_mem p hq)
    obtain ⟨hp_lt, hps'_pw⟩ := List.pairwise_cons.mp hps_pw; dsimp only [forallPrimePowers] at hchk
    cases hearly : Nat.ble 5 p && Nat.ble (N₀ + 1) (m * p * (bif modeLarge then p + 1 else p))
    · rw [hearly, Bool.cond_false, Bool.and_eq_true] at hchk; obtain ⟨hskip, hgo⟩ := hchk
      set r := K.factorization p; by_cases hr0 : r = 0
      · have hp_not_mem : p ∉ K.primeFactors := by
          rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact not_not.mpr hr0
        exact ih hps'_prime hps'_pw hm hK
          (fun q hq p' hp' ↦ hm_lt q hq p' (List.mem_cons_of_mem p hp'))
          (fun q hq ↦ (List.mem_cons.mp (hK_mem q hq)).resolve_left fun hqp ↦ hp_not_mem (hqp ▸ hq))
          hmode hskip
      · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
        have hp_mem_K : p ∈ K.primeFactors := by
          rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact hr0
        set K' := K / p ^ r; have hdvd : p ^ r ∣ K := Nat.ordProj_dvd K p
        have hK_split : p ^ r * K' = K := Nat.mul_div_cancel' hdvd
        have hK'_pos : 1 ≤ K' := by
          by_contra h0; simp only [not_le, Nat.lt_one_iff] at h0
          rw [h0, mul_zero] at hK_split; omega
        have hp_ndvd_K' : ¬ p ∣ K' := Nat.not_dvd_ordCompl hp (by omega)
        have hsub_K {q : ℕ} (hq : q ∈ K'.primeFactors) : q ∈ K.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
            dvd_trans (Nat.dvd_of_mem_primeFactors hq) ⟨p ^ r, by rw [mul_comm, hK_split]⟩,
            by omega⟩
        have hK'_ps : ∀ q ∈ K'.primeFactors, q ∈ ps := fun q hq ↦
          (List.mem_cons.mp (hK_mem q (hsub_K hq))).resolve_left
            fun hqp ↦ hp_ndvd_K' (hqp ▸ Nat.dvd_of_mem_primeFactors hq)
        have hK'_fact : ∀ q ∈ K'.primeFactors, K'.factorization q = K.factorization q := by
          intro q hq
          have hq_ne_p : q ≠ p := fun heq ↦ hp_ndvd_K' (heq ▸ Nat.dvd_of_mem_primeFactors hq)
          rw [← hK_split, Nat.factorization_mul (pow_ne_zero r hp.ne_zero) (by omega),
            Finsupp.add_apply, hp.factorization_pow, Finsupp.single_apply,
            ite_eq_right_iff.mpr fun hpq ↦ absurd hpq.symm hq_ne_p, zero_add]
        have hrMin : (bif modeLarge || Nat.ble p 3 then 1 else 2) ≤ r := by
          cases modeLarge with
          | true => simp [hr1]
          | false =>
            simp only [Bool.false_or]; cases hp3 : Nat.ble p 3
            · simp only [Bool.cond_false]; have := nat_ble_false_iff.mp hp3
              simp only [Bool.false_eq_true, ↓reduceIte] at hmode
              rcases hmode.2 p hp_mem_K with hle3 | hge2 <;> [omega; exact hge2]
            · simp [hr1]
        have hm_pr_le : m * p ^ r * (bif modeLarge then maxS1 + 1 else 1) ≤ N₀ := by
          have hpr_le : p ^ r ≤ K := Nat.le_of_dvd hK hdvd
          cases modeLarge with
          | false =>
            simp only [Bool.cond_false, Bool.false_eq_true, ↓reduceIte, mul_one] at hmode ⊢
            exact le_trans (Nat.mul_le_mul_left m hpr_le) hmode.1
          | true =>
            simp only [Bool.cond_true, ↓reduceIte] at hmode ⊢
            exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left m hpr_le) hmode.2.2.1) hmode.2.1
        have hstep := goExp_sound hgo hrMin fun j _ hjr ↦ Nat.ble_eq.mpr
          (le_trans (Nat.mul_le_mul_right _
            (Nat.mul_le_mul_left m (Nat.pow_le_pow_right hp.pos hjr))) hm_pr_le)
        have hp_ndvd_m : ¬ p ∣ m := fun hpm ↦ Nat.lt_irrefl p
          (hm_lt p (Nat.mem_primeFactors.mpr ⟨hp, hpm, by omega⟩) p List.mem_cons_self)
        rw [← fullInvOf_mul_prime_pow hp hr1
          ((hp.coprime_iff_not_dvd.mpr hp_ndvd_m).symm.pow_right r)] at hstep
        set m' := m * p ^ r; set s' := bif Nat.ble 5 p && Nat.beq r 1 then max maxS1 p else maxS1
        have hm'_pos : 1 ≤ m' := Nat.mul_pos hm (Nat.pow_pos hp.pos)
        have hm'_K' : m' * K' = m * K := by dsimp only [m']; rw [mul_assoc, hK_split]
        have hm'_lt : ∀ q ∈ m'.primeFactors, ∀ p' ∈ ps, q < p' := by
          intro q hq p' hp'; have hqp' := Nat.prime_of_mem_primeFactors hq
          rcases hqp'.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hq) with hqm | hqpr
          · exact hm_lt q (Nat.mem_primeFactors.mpr ⟨hqp', hqm, by omega⟩) p'
              (List.mem_cons_of_mem p hp')
          · exact ((hp.eq_one_or_self_of_dvd q (hqp'.dvd_of_dvd_pow hqpr)).resolve_left
              hqp'.ne_one) ▸ hp_lt p' hp'
        have hs'_mode :
            (if modeLarge then 5 ≤ pMax ∧ m' * K' * pMax ≤ N₀ ∧ s' < pMax ∧
                ∀ q ∈ K'.primeFactors, 5 ≤ q → K'.factorization q = 1 → q < pMax
              else m' * K' ≤ N₀ ∧ ∀ q ∈ K'.primeFactors, q ≤ 3 ∨ 2 ≤ K'.factorization q) ∧
            (modeLarge && Nat.ble (N₀ + 1) (m' * (s' + 1))) = false := by
          rw [hm'_K']; cases modeLarge with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, and_true] at hmode ⊢
            exact ⟨hmode.1, fun q hq ↦ hK'_fact q hq ▸ hmode.2 q (hsub_K hq)⟩
          | true =>
            simp only [↓reduceIte, Bool.true_and, nat_ble_false_iff] at hmode ⊢
            obtain ⟨hpMax5, hMK_le, hs1_lt, hK_s1⟩ := hmode
            have hs'_lt : s' < pMax := by
              dsimp only [s']; cases hcond : Nat.ble 5 p && Nat.beq r 1
              · exact hs1_lt
              · simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hcond
                exact max_lt hs1_lt (hK_s1 p hp_mem_K hcond.1 hcond.2)
            have hm'_s' : m' * (s' + 1) ≤ N₀ := le_trans
              (Nat.mul_le_mul (hm'_K' ▸ Nat.le_mul_of_pos_right m' hK'_pos) hs'_lt) hMK_le
            exact ⟨⟨hpMax5, hMK_le, hs'_lt,
              fun q hq hq5 hq1 ↦ hK_s1 q (hsub_K hq) hq5 (hK'_fact q hq ▸ hq1)⟩, by omega⟩
        change (bif modeLarge && Nat.ble (N₀ + 1) (m' * (s' + 1)) then true
          else forallPrimePowers modeLarge k target12 N₀ ps m' (fullInvOf m') s') = true at hstep
        rw [hs'_mode.2, Bool.cond_false] at hstep
        obtain ⟨finalS1, hfin1, hfin2⟩ :=
          ih hps'_prime hps'_pw hm'_pos hK'_pos hm'_lt hK'_ps hs'_mode.1 hstep
        exact ⟨finalS1, hfin1, hm'_K' ▸ hfin2⟩
    · rw [hearly, Bool.cond_true] at hchk; simp only [Bool.and_eq_true, Nat.ble_eq] at hearly
      have hK1 : K = 1 := by
        by_contra hne; set q := K.minFac
        have hq_mem : q ∈ K.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hne, Nat.minFac_dvd K, by omega⟩
        have hp_le_q : p ≤ q := by
          rcases List.mem_cons.mp (hK_mem q hq_mem) with rfl | hq_tl
          · exact le_rfl
          · exact (hp_lt q hq_tl).le
        have hpp_of_ge2 (he2 : 2 ≤ K.factorization q) : p * p ≤ K :=
          le_trans (Nat.mul_le_mul hp_le_q hp_le_q) (by
            rw [← sq]
            exact Nat.le_of_dvd hK (dvd_trans (Nat.pow_dvd_pow q he2) (Nat.ordProj_dvd K q)))
        cases modeLarge with
        | false =>
          simp only [Bool.cond_false, Bool.false_eq_true, ↓reduceIte] at hearly hmode
          have he2 : 2 ≤ K.factorization q := by
            rcases hmode.2 q hq_mem with hle3 | hge2 <;> [omega; exact hge2]
          have hle := le_trans (Nat.mul_le_mul_left m (hpp_of_ge2 he2)) hmode.1
          rw [← mul_assoc] at hle; omega
        | true =>
          simp only [Bool.cond_true, ↓reduceIte] at hearly hmode
          obtain ⟨hpMax5, hMK_le, _, hK_s1⟩ := hmode
          by_cases he1 : K.factorization q = 1
          · have h1 := Nat.mul_le_mul
              (Nat.mul_le_mul_left m (le_trans hp_le_q (Nat.le_of_dvd hK (Nat.minFac_dvd K))))
              (le_trans (Nat.add_le_add_right hp_le_q 1)
                (hK_s1 q hq_mem (le_trans hearly.1 hp_le_q) he1))
            omega
          · have hne0 := Finsupp.mem_support_iff.mp (Nat.support_factorization K ▸ hq_mem)
            have h1 : m * p * (p + 1) ≤ m * K * pMax := calc
              m * p * (p + 1) ≤ m * p * (p * 5) := Nat.mul_le_mul_left (m * p) (by omega)
              _ = m * (p * p) * 5 := by ring
              _ ≤ m * K * pMax :=
                Nat.mul_le_mul (Nat.mul_le_mul_left m (hpp_of_ge2 (by omega))) hpMax5
            omega
      subst hK1; rw [mul_one]; exact ⟨maxS1, by cases modeLarge <;> simp_all, hchk⟩

private def checkOmittedRange (k P B : ℕ) : Bool :=
  let ps := smallPrimes P
  forallPrimePowers false k (12 * (B : ℤ)) (P * P) ps 1 fullInvOne 0 &&
    forallPrimePowers true k (12 * (B : ℤ)) (P * P) ps 1 fullInvOne 4

private lemma cuspDimNat_ne_of_checkOmittedRange {k P B : ℕ} (hk : 1 ≤ k) (hP : 5 ≤ P)
    (hP_le : P ≤ 2600) (hchk : checkOmittedRange k P B = true) :
    ∀ N, 1 ≤ N → N ≤ P * P → cuspDimNat N k ≠ B := by
  simp only [checkOmittedRange, Bool.and_eq_true] at hchk; obtain ⟨hsmall, hlarge⟩ := hchk
  intro N hN hN_le hEq
  have h12 : dim12Formula k (fullInvOf N) = 12 * (B : ℤ) := by
    rw [← twelve_mul_cuspDimNat_eq hN hk, hEq]
  set S := N.primeFactors.filter fun q ↦ 5 ≤ q ∧ N.factorization q = 1
  have hps_prime : ∀ q ∈ smallPrimes P, q.Prime := fun _ hq ↦ ((mem_smallPrimes_iff hP_le).mp hq).2
  have hps_pw := pairwise_lt_smallPrimes P
  have h1_lt : ∀ q ∈ (1 : ℕ).primeFactors, ∀ p' ∈ smallPrimes P, q < p' := by simp
  have hle_of_ge2 {X q : ℕ} (hXN : X ∣ N) (he2 : 2 ≤ X.factorization q) : q ≤ P := by
    have hq2_le : q * q ≤ P * P := by
      rw [← sq]
      exact le_trans (Nat.le_of_dvd hN (dvd_trans
        (dvd_trans (Nat.pow_dvd_pow q he2) (Nat.ordProj_dvd X q)) hXN)) hN_le
    nlinarith
  by_cases hS : S.Nonempty
  · set pMax := S.max' hS; have hpMax_S := Finset.max'_mem S hS
    simp only [S, Finset.mem_filter, Nat.mem_primeFactors] at hpMax_S
    obtain ⟨⟨hpMax_prime, hpMax_dvd, _⟩, hpMax5, hpMax_e1⟩ := hpMax_S
    set M := N / pMax; have hM_mul : M * pMax = N := Nat.div_mul_cancel hpMax_dvd
    have hM_pos : 1 ≤ M := by
      by_contra h0; simp only [not_le, Nat.lt_one_iff] at h0; rw [h0, zero_mul] at hM_mul; omega
    have hpMax_ndvd_M : ¬ pMax ∣ M := by
      simpa [hpMax_e1, M] using Nat.not_dvd_ordCompl hpMax_prime (by omega : N ≠ 0)
    have hM_s1 : ∀ q ∈ M.primeFactors, 5 ≤ q → M.factorization q = 1 → q < pMax := by
      intro q hq hq5 hq1; have hq_dvd_M := Nat.dvd_of_mem_primeFactors hq
      have hq_ne : q ≠ pMax := fun heq ↦ hpMax_ndvd_M (heq ▸ hq_dvd_M)
      have hq_N : q ∈ N.primeFactors := Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hq, dvd_trans hq_dvd_M ⟨pMax, hM_mul.symm⟩, by omega⟩
      have hN_q1 : N.factorization q = 1 := by
        rw [← hM_mul, Nat.factorization_mul (by omega) hpMax_prime.ne_zero, Finsupp.add_apply, hq1,
          hpMax_prime.factorization, Finsupp.single_apply,
          ite_eq_right_iff.mpr fun hpq ↦ absurd hpq.symm hq_ne, add_zero]
      exact lt_of_le_of_ne (Finset.le_max' S q (Finset.mem_filter.mpr ⟨hq_N, hq5, hN_q1⟩)) hq_ne
    have hM_mem : ∀ q ∈ M.primeFactors, q ∈ smallPrimes P := fun q hq ↦ by
      have hq_prime := Nat.prime_of_mem_primeFactors hq
      refine (mem_smallPrimes_iff hP_le).mpr ⟨?_, hq_prime⟩
      by_cases hq4 : q ≤ 4
      · omega
      · by_cases hq1 : M.factorization q = 1
        · have hqq : q * q < P * P := calc
            q * q < q * pMax := Nat.mul_lt_mul_of_pos_left (hM_s1 q hq (by omega) hq1) hq_prime.pos
            _ ≤ M * pMax :=
              Nat.mul_le_mul_right pMax (Nat.le_of_dvd hM_pos (Nat.dvd_of_mem_primeFactors hq))
            _ ≤ P * P := hM_mul ▸ hN_le
          nlinarith
        · have hne0 := Finsupp.mem_support_iff.mp (Nat.support_factorization M ▸ hq)
          exact hle_of_ge2 ⟨pMax, hM_mul.symm⟩ (by omega)
    rw [← fullInvOf_one] at hlarge
    obtain ⟨finalS1, hfin_lt, hleaf⟩ :=
      forallPrimePowers_sound (modeLarge := true) hps_prime hps_pw le_rfl hM_pos h1_lt hM_mem
        ⟨hpMax5, by rw [one_mul, hM_mul]; exact hN_le, by omega, hM_s1⟩ hlarge
    simp only [one_mul, leafCheck, Bool.cond_true, ↓reduceIte] at hfin_lt hleaf
    exact checkLeafLargePrime_sound hk hM_pos hpMax_prime hpMax5 hfin_lt
      (by rw [hM_mul]; exact hN_le) hpMax_ndvd_M hleaf (by rw [hM_mul]; exact h12)
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    have hN_exp : ∀ q ∈ N.primeFactors, q ≤ 3 ∨ 2 ≤ N.factorization q := fun q hq ↦ by
      by_cases hq3 : q ≤ 3
      · exact Or.inl hq3
      · right; have hqp := Nat.prime_of_mem_primeFactors hq
        have hne4 : q ≠ 4 := fun h4 ↦ by subst h4; exact absurd hqp (by decide)
        have h2 := hqp.two_le; have hq_not_S : q ∉ S := by rw [hS]; simp
        have hne1 : N.factorization q ≠ 1 :=
          fun h1 ↦ hq_not_S (Finset.mem_filter.mpr ⟨hq, by omega, h1⟩)
        have hne0 := Finsupp.mem_support_iff.mp (Nat.support_factorization N ▸ hq); omega
    have hN_mem : ∀ q ∈ N.primeFactors, q ∈ smallPrimes P := fun q hq ↦
      (mem_smallPrimes_iff hP_le).mpr
        ⟨(hN_exp q hq).elim (fun _ ↦ by omega) (hle_of_ge2 dvd_rfl),
          Nat.prime_of_mem_primeFactors hq⟩
    rw [← fullInvOf_one] at hsmall
    obtain ⟨_, _, hleaf⟩ :=
      forallPrimePowers_sound (modeLarge := false) (pMax := 0) hps_prime hps_pw le_rfl hN
        h1_lt hN_mem ⟨by rw [one_mul]; exact hN_le, hN_exp⟩ hsmall
    simp only [one_mul, leafCheck, Bool.cond_false, bne_iff_ne] at hleaf; exact hleaf h12

private lemma checkOmittedRange_k1 : checkOmittedRange 1 900 150 = true := by decide +kernel
private lemma checkOmittedRange_k2 : checkOmittedRange 2 529 23 = true := by decide +kernel
private lemma checkOmittedRange_k3 : checkOmittedRange 3 529 2 = true := by decide +kernel
private lemma checkOmittedRange_k4 : checkOmittedRange 4 529 4 = true := by decide +kernel
private lemma checkOmittedRange_k5 : checkOmittedRange 5 529 4 = true := by decide +kernel
private lemma checkOmittedRange_k7 : checkOmittedRange 7 529 1 = true := by decide +kernel

private lemma fullDimLowerBound_fourth_pow (k c : ℕ) :
    fullDimLowerBound k (c ^ 4) =
      ((2 * (k : ℝ) - 1) / 12) * (c : ℝ) ^ 4 - (1 / 2 : ℝ) * 4.862 * (c : ℝ) ^ 3 -
        (5 / 6 : ℝ) * 4.862 * (c : ℝ) := by
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  rw [fullDimLowerBound_def, Nat.cast_pow, ← Real.rpow_natCast (c : ℝ) 4, ← Real.rpow_mul hc,
    ← Real.rpow_mul hc, Nat.cast_ofNat, show (4 : ℝ) * (3 / 4 : ℝ) = (3 : ℕ) by norm_num,
    show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_natCast, Real.rpow_one]

private lemma omits_case {k P B c : ℕ} (hk : 1 ≤ k) (hP : 5 ≤ P) (hP_le : P ≤ 2600)
    (hc_eq : P * P = c ^ 4) (hN₀ : 240000 ≤ P * P)
    (hB : (B : ℝ) < ((2 * (k : ℝ) - 1) / 12) * (c : ℝ) ^ 4 -
      (1 / 2 : ℝ) * 4.862 * (c : ℝ) ^ 3 - (5 / 6 : ℝ) * 4.862 * (c : ℝ))
    (hchk : checkOmittedRange k P B = true) :
    ∀ N, 1 ≤ N → Module.finrank ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) (2 * (k : ℤ))) ≠ B := by
  refine omits_finrank_cuspForm_of_fullDimLowerBound hk hN₀
    (hc_eq ▸ fullDimLowerBound_fourth_pow k c ▸ hB) fun N hN hle ↦ ?_
  rw [finrank_cuspForm_gamma0_eq_cuspDimNat hN hk]
  exact cuspDimNat_ne_of_checkOmittedRange hk hP hP_le hchk N hN hle

end FiniteRangeCertificate

/-! ### 3. Main omission and least-omitted-dimension theorems (Theorem 1.1) -/

section MainTheorems

/-- For every weight parameter $k \ge 1$ and level $N \ge 1$,
$\dim_{\mathbb{C}} S_{2k}(\Gamma_0(N)) \ne \mathrm{omittedCuspDim}(k)$ (`arXiv:2507.12340v1`,
lines 356–357). -/
theorem finrank_cuspForm_gamma0_ne_omittedCuspDim {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) :
    Module.finrank ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) (2 * (k : ℤ))) ≠ omittedCuspDim k := by
  by_cases hmem : k ∈ ({1, 2, 3, 4, 5, 7} : Finset ℕ)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact omits_case (c := 30) le_rfl (by decide) (by decide) (by norm_num) (by norm_num)
        (by norm_num [omittedCuspDim_def]) checkOmittedRange_k1 N hN
    · exact omits_case (c := 23) (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
        (by norm_num [omittedCuspDim_def]) checkOmittedRange_k2 N hN
    · exact omits_case (c := 23) (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
        (by norm_num [omittedCuspDim_def]) checkOmittedRange_k3 N hN
    · exact omits_case (c := 23) (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
        (by norm_num [omittedCuspDim_def]) checkOmittedRange_k4 N hN
    · exact omits_case (c := 23) (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
        (by norm_num [omittedCuspDim_def]) checkOmittedRange_k5 N hN
    · exact omits_case (c := 23) (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
        (by norm_num [omittedCuspDim_def]) checkOmittedRange_k7 N hN
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
    obtain ⟨h1, h2, h3, h4, h5, h7⟩ := hmem
    rw [show omittedCuspDim k = 0 by simp [omittedCuspDim_def, h1, h2, h3, h4, h5, h7]]
    exact finrank_cuspForm_gamma0_ne_zero_of_not_mem hN hk (by simp [h1, h2, h3, h4, h5, h7])

/-- Full-space half of Theorem 1.1 (`arXiv:2507.12340v1`, lines 122–124
and 335–357): for every fixed $k \ge 1$, the sequence
$\{\dim_{\mathbb{C}} S_{2k}(\Gamma_0(N))\}_{N \ge 1}$ omits some natural number. -/
theorem exists_omitted_finrank_cuspForm_gamma0 {k : ℕ} (hk : 1 ≤ k) :
    ∃ n : ℕ, ∀ N : ℕ, 1 ≤ N →
      Module.finrank ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) (2 * (k : ℤ))) ≠ n :=
  ⟨omittedCuspDim k, fun _ hN ↦ finrank_cuspForm_gamma0_ne_omittedCuspDim hN hk⟩

private def evalWitnessFactorList : List (ℕ × ℕ) → ℕ → ℕ → FullInv → Option (ℕ × FullInv)
  | [], _, n, inv => some (n, inv)
  | (p, r) :: rest, prevP, n, inv =>
    bif Nat.ble (prevP + 1) p && Nat.ble p 2600 && fastIsPrime p && Nat.ble 1 r then
      evalWitnessFactorList rest p (n * p ^ r) (fullInvMulPrimePow inv p r)
    else none

private lemma evalWitnessFactorList_sound {fs : List (ℕ × ℕ)} {prevP n : ℕ} {inv : FullInv}
    {outN : ℕ} {outInv : FullInv} (hn : 1 ≤ n) (hinv : inv = fullInvOf n)
    (hprev : ∀ q ∈ n.primeFactors, q ≤ prevP)
    (heval : evalWitnessFactorList fs prevP n inv = some (outN, outInv)) :
    1 ≤ outN ∧ outInv = fullInvOf outN := by
  induction fs generalizing prevP n inv with
  | nil =>
    simp only [evalWitnessFactorList, Option.some.injEq, Prod.mk.injEq] at heval
    exact ⟨heval.1 ▸ hn, heval.2.symm.trans (heval.1 ▸ hinv)⟩
  | cons hd rest ih =>
    obtain ⟨p, r⟩ := hd; rw [evalWitnessFactorList] at heval
    cases hok : Nat.ble (prevP + 1) p && Nat.ble p 2600 && fastIsPrime p && Nat.ble 1 r
    · rw [hok, Bool.cond_false] at heval; cases heval
    · rw [hok, Bool.cond_true] at heval; simp only [Bool.and_eq_true, Nat.ble_eq] at hok
      obtain ⟨⟨⟨hplt, hp_le⟩, hfp⟩, hr⟩ := hok
      have hp : p.Prime := (fastIsPrime_eq_true_iff hp_le).mp hfp
      have hp_ndvd : ¬ p ∣ n := fun hpn ↦
        absurd (hprev p (Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩)) (by omega)
      have hcop : Nat.Coprime n (p ^ r) := (hp.coprime_iff_not_dvd.mpr hp_ndvd).symm.pow_right r
      refine ih (Nat.mul_pos hn (Nat.pow_pos hp.pos))
        (by rw [hinv, fullInvOf_mul_prime_pow hp hr hcop]) (fun q hq ↦ ?_) heval
      have hq_prime := Nat.prime_of_mem_primeFactors hq
      rcases hq_prime.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hq) with hqn | hqpr
      · exact le_trans (hprev q (Nat.mem_primeFactors.mpr ⟨hq_prime, hqn, by omega⟩)) (by omega)
      · exact ((hp.eq_one_or_self_of_dvd q (hq_prime.dvd_of_dvd_pow hqpr)).resolve_left
          hq_prime.ne_one).le

private def checkWitnessList (k : ℕ) : ℕ → List (List (ℕ × ℕ)) → Bool
  | _, [] => true
  | m, fs :: rest =>
    match evalWitnessFactorList fs 0 1 fullInvOne with
    | some (_, inv) => (dim12Formula k inv == 12 * (m : ℤ)) && checkWitnessList k (m + 1) rest
    | none => false

private lemma checkWitnessList_sound {k : ℕ} (hk : 1 ≤ k) {ws : List (List (ℕ × ℕ))} {m₀ m : ℕ}
    (hchk : checkWitnessList k m₀ ws = true) (hlo : m₀ ≤ m) (hhi : m < m₀ + ws.length) :
    ∃ N : ℕ, 1 ≤ N ∧
      Module.finrank ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) (2 * (k : ℤ))) = m := by
  induction ws generalizing m₀ with
  | nil => simp at hhi; omega
  | cons fs rest ih =>
    simp only [checkWitnessList] at hchk
    cases heval : evalWitnessFactorList fs 0 1 fullInvOne with
    | none => rw [heval] at hchk; simp at hchk
    | some pair =>
      obtain ⟨N, inv⟩ := pair; rw [heval] at hchk; simp only [Bool.and_eq_true, beq_iff_eq] at hchk
      rcases eq_or_lt_of_le hlo with rfl | hlt
      · obtain ⟨hN_pos, hinv_eq⟩ :=
          evalWitnessFactorList_sound le_rfl fullInvOf_one.symm (by simp) heval
        refine ⟨N, hN_pos, ?_⟩; rw [finrank_cuspForm_gamma0_eq_cuspDimNat hN_pos hk]
        have h12 := twelve_mul_cuspDimNat_eq hN_pos hk; rw [← hinv_eq, hchk.1] at h12; omega
      · exact ih hchk.2 hlt (by simp only [List.length_cons] at hhi; omega)

private def witnessesFor : ℕ → List (List (ℕ × ℕ))
  | 1 =>
    [[], [(11, 1)], [(23, 1)], [(41, 1)], [(47, 1)], [(59, 1)], [(71, 1)], [(83, 1)], [(101, 1)],
     [(107, 1)], [(127, 1)], [(131, 1)], [(149, 1)], [(163, 1)], [(167, 1)], [(179, 1)], [(191, 1)],
     [(211, 1)], [(223, 1)], [(227, 1)], [(239, 1)], [(251, 1)], [(263, 1)], [(281, 1)], [(293, 1)],
     [(307, 1)], [(311, 1)], [(331, 1)], [(349, 1)], [(347, 1)], [(359, 1)], [(379, 1)], [(383, 1)],
     [(401, 1)], [(421, 1)], [(419, 1)], [(431, 1)], [(443, 1)], [(461, 1)], [(467, 1)], [(479, 1)],
     [(491, 1)], [(503, 1)], [(521, 1)], [(541, 1)], [(547, 1)], [(557, 1)], [(563, 1)],
     [(2, 1), (197, 1)], [(587, 1)], [(599, 1)], [(617, 1)], [(631, 1)], [(641, 1)], [(647, 1)],
     [(659, 1)], [(677, 1)], [(683, 1)], [(701, 1)], [(2, 1), (3, 1), (61, 1)], [(719, 1)],
     [(739, 1)], [(743, 1)], [(761, 1)], [(773, 1)], [(787, 1)], [(797, 1)], [(809, 1)], [(821, 1)],
     [(827, 1)], [(839, 1)], [(857, 1)], [(863, 1)], [(881, 1)], [(887, 1)], [(907, 1)], [(911, 1)],
     [(929, 1)], [(941, 1)], [(947, 1)], [(967, 1)], [(971, 1)], [(983, 1)], [(1009, 1)],
     [(1013, 1)], [(1019, 1)], [(1031, 1)], [(1049, 1)], [(1061, 1)],
     [(2, 1), (3, 1), (7, 1), (11, 1)], [(1087, 1)], [(1091, 1)], [(1103, 1)], [(1123, 1)],
     [(2, 1), (379, 1)], [(1153, 1)], [(1151, 1)], [(1163, 1)], [(1181, 1)], [(1187, 1)],
     [(1213, 1)], [(1217, 1)], [(1223, 1)], [(1249, 1)], [(2, 1), (419, 1)], [(1259, 1)],
     [(1277, 1)], [(1283, 1)], [(1301, 1)], [(1307, 1)], [(1319, 1)], [(2, 1), (3, 1), (113, 1)],
     [(2, 2), (227, 1)], [(1361, 1)], [(1367, 1)], [(2, 1), (3, 3), (13, 1)], [(1399, 1)],
     [(1409, 1)], [(1423, 1)], [(1427, 1)], [(1439, 1)], [(1451, 1)], [(1471, 1)], [(1481, 1)],
     [(1487, 1)], [(1499, 1)], [(1511, 1)], [(1523, 1)], [(1543, 1)], [(1553, 1)], [(1559, 1)],
     [(1571, 1)], [(1583, 1)], [(1601, 1)], [(1607, 1)], [(1619, 1)], [(1637, 1)], [(1657, 1)],
     [(1663, 1)], [(1667, 1)], [(1693, 1)], [(1697, 1)], [(1709, 1)], [(1721, 1)], [(1733, 1)],
     [(1747, 1)], [(1759, 1)], [(1777, 1)], [(1783, 1)], [(1787, 1)]]
  | 2 =>
    [[], [(5, 1)], [(11, 1)], [(13, 1)], [(17, 1)], [(23, 1)], [(2, 2), (5, 1)], [(29, 1)],
     [(2, 3), (3, 1)], [(37, 1)], [(41, 1)], [(47, 1)], [(2, 1), (17, 1)], [(53, 1)], [(59, 1)],
     [(61, 1)], [(67, 1)], [(71, 1)], [(73, 1)], [(79, 1)], [(83, 1)], [(2, 1), (3, 3)], [(89, 1)]]
  | 3 => [[], [(3, 1)]]
  | 4 => [[], [(2, 1)], [(2, 2)], [(5, 1)]]
  | 5 => [[], [(2, 1)], [(3, 1)], [(5, 1)]]
  | 7 => [[]]
  | _ => []

private lemma checkAllWitnesses :
    (([1, 2, 3, 4, 5, 7] : List ℕ).all fun k ↦
      Nat.beq (witnessesFor k).length (omittedCuspDim k) && checkWitnessList k 0 (witnessesFor k)) =
      true := by decide +kernel

/-- Determination of the first omitted dimension for every fixed $k \ge 1$ (`arXiv:2507.12340v1`,
lines 125 and 356–357): `omittedCuspDim k` is the least natural number omitted by
$\{\dim_{\mathbb{C}} S_{2k}(\Gamma_0(N))\}_{N \ge 1}$. -/
theorem isLeast_omitted_finrank_cuspForm_gamma0 {k : ℕ} (hk : 1 ≤ k) :
    IsLeast
      {n : ℕ | ∀ N : ℕ, 1 ≤ N →
        Module.finrank ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) (2 * (k : ℤ))) ≠ n}
      (omittedCuspDim k) := by
  refine ⟨fun _ hN ↦ finrank_cuspForm_gamma0_ne_omittedCuspDim hN hk, fun m hm ↦ ?_⟩
  by_contra! hlt
  by_cases hmem : k ∈ ([1, 2, 3, 4, 5, 7] : List ℕ)
  · have hall := (List.all_eq_true.mp checkAllWitnesses) k hmem
    simp only [Bool.and_eq_true, Nat.beq_eq] at hall
    obtain ⟨N, hN, heq⟩ := checkWitnessList_sound hk hall.2 (Nat.zero_le m) (by omega)
    exact hm N hN heq
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hmem
    obtain ⟨h1, h2, h3, h4, h5, h7⟩ := hmem
    simp [omittedCuspDim_def, h1, h2, h3, h4, h5, h7] at hlt

end MainTheorems

end Papers.arxiv_2507_12340
