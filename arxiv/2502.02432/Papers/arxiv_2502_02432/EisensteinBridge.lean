module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, Michael Griffin, Ken
   Ono, "Some topological genera and Jacobi forms", arXiv:2502.02432,
   https://arxiv.org/abs/2502.02432. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
public import Papers.arxiv_2502_02432.Defs
public import Papers.arxiv_2502_02432.ModularDefs
public import Papers.arxiv_2502_02432.ThetaTripleBridge
public import Papers.arxiv_2502_02432.HeckeLimit

/-!
# Bridges Between Paper Eisenstein Series, Mathlib Forms, and Hecke's Limit

This module bridges the paper's normalized Eisenstein series (`eisensteinG`, `eisensteinE`,
`eisensteinG2Star`) and coprime-ray sets (`PosCoprime`, `xRaySet`) with Mathlib's
`EisensteinSeries.G2`, `EisensteinSeries.E2`, `ModularForm.E`, `PeriodPair.G`, and the
Hecke-trick limits in `Papers.arxiv_2502_02432.HeckeLimit`.

## Main declarations

* `Papers.arxiv_2502_02432.bernoulli_two_mul_ne_zero`: nonvanishing of $B_{2j}$ for $j \ge 1$.
* `Papers.arxiv_2502_02432.eisensteinE_eq_neg_div_bernoulli_mul_eisensteinG`,
  `Papers.arxiv_2502_02432.eisensteinG_eq_neg_bernoulli_div_mul_eisensteinE`,
  `Papers.arxiv_2502_02432.eisensteinE_one_eq_E2`,
  `Papers.arxiv_2502_02432.eisensteinE_eq_E`: exact identification of the canonical standard
  normalized `eisensteinE` with `EisensteinSeries.E2` (at weight $2$), `ModularForm.E` (at even
  weight $\ge 4$), and $-\frac{2j}{B_{2j}} G_{2j}(\tau)$.
* `Papers.arxiv_2502_02432.eisensteinG_one_eq`,
  `Papers.arxiv_2502_02432.eisensteinG2Star_eq`,
  `Papers.arxiv_2502_02432.eisensteinG_eq_periodPair_G`: exact bridges relating
  `eisensteinG` and `eisensteinG2Star` to `EisensteinSeries.G2` and `PeriodPair.G`.
* `Papers.arxiv_2502_02432.lemma_2_3_G2Star_limit`,
  `Papers.arxiv_2502_02432.gammaSetEquivSumPosCoprime`,
  `Papers.arxiv_2502_02432.summable_xRaySet_coe`,
  `Papers.arxiv_2502_02432.summable_prod_nat_xRaySet_inv_sq_mul`,
  `Papers.arxiv_2502_02432.lemma_2_3_posCoprime_limit`,
  `Papers.arxiv_2502_02432.lemma_2_3_xRaySet_limit`: Lemma 2.3 and its half-lattice
  `PosCoprime` / `xRaySet` reductions and unconditional product-summability bounds.

## Source correspondence

Corresponds to Section 1 (equations `(1.10)`, `(1.20)` and Corollary 1.3) and Section 2.1
(Lemma 2.3) of `GenusJacobi_Revision.tex`.

## Formalization notes

In `GenusJacobi_Revision.tex` (Section 1, equation `(1.20)`, line 468), $E_{2j}(\tau)$ is written
as $\frac{2j}{B_{2j}} G_{2j}(\tau) = 1 - \frac{4j}{B_{2j}} \sum_{n \ge 1} \sigma_{2j-1}(n) q^n$.
Given the paper's definition $G_{2j}(\tau) = -\frac{B_{2j}}{2j} + 2 \sum_{n \ge 1}
\sigma_{2j-1}(n) q^n$ in `(1.10)`, the right-hand side is the standard normalized Eisenstein
series (`eisensteinE`), which equals $-\frac{2j}{B_{2j}} G_{2j}(\tau)$ (Mathlib's
`EisensteinSeries.E2` at $j = 1$ and `ModularForm.E` at $j \ge 2$). See
`Papers.arxiv_2502_02432.Errata` for the sign discrepancy and its consequences for Theorem 1.5.
-/

public section

namespace Papers.arxiv_2502_02432

open Complex Filter Topology
open UpperHalfPlane hiding I
open scoped ArithmeticFunction.sigma MatrixGroups ModularForm Nat Real UpperHalfPlane

/-! ### 1. Bernoulli Nonvanishing and Eisenstein Series Bridges -/

noncomputable section EisensteinIdentifications

/-- Every even Bernoulli number $B_{2j}$ with $j \ge 1$ is nonzero. -/
theorem bernoulli_two_mul_ne_zero {j : ℕ} (hj : 1 ≤ j) : bernoulli (2 * j) ≠ 0 := by
  intro h0
  have hne : riemannZeta ((2 * j : ℕ) : ℂ) ≠ 0 :=
    riemannZeta_ne_zero_of_one_lt_re (by norm_cast; omega)
  have hz := riemannZeta_two_mul_nat (by omega : j ≠ 0)
  rw [h0, Rat.cast_zero, mul_zero, zero_div] at hz
  rw [Nat.cast_mul, Nat.cast_ofNat] at hne
  exact hne hz

/-- For $j \ge 1$, the canonical normalized Eisenstein series `eisensteinE j τ` equals
$-\frac{2j}{B_{2j}} G_{2j}(\tau)$. -/
theorem eisensteinE_eq_neg_div_bernoulli_mul_eisensteinG {j : ℕ} (hj : 1 ≤ j) (τ : ℍ) :
    eisensteinE j τ = -(2 * (j : ℂ) / (bernoulli (2 * j) : ℂ)) * eisensteinG j τ := by
  have hj0 : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hB0 : (bernoulli (2 * j) : ℂ) ≠ 0 :=
    Rat.cast_ne_zero.mpr (bernoulli_two_mul_ne_zero hj)
  rw [eisensteinE_def, eisensteinG_def]
  field_simp [hj0, hB0]
  ring

/-- For $j \ge 1$, `eisensteinG j τ` equals $-\frac{B_{2j}}{2j}$ times `eisensteinE j τ`. -/
theorem eisensteinG_eq_neg_bernoulli_div_mul_eisensteinE {j : ℕ} (hj : 1 ≤ j) (τ : ℍ) :
    eisensteinG j τ = -((bernoulli (2 * j) : ℂ) / (2 * (j : ℂ))) * eisensteinE j τ := by
  have hj0 : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hB0 : (bernoulli (2 * j) : ℂ) ≠ 0 :=
    Rat.cast_ne_zero.mpr (bernoulli_two_mul_ne_zero hj)
  rw [eisensteinE_eq_neg_div_bernoulli_mul_eisensteinG hj τ]
  field_simp [hj0, hB0]

/-- At weight $2$, `eisensteinE 1` equals `EisensteinSeries.E2` on $\mathbb{H}$. -/
theorem eisensteinE_one_eq_E2 (τ : ℍ) : eisensteinE 1 τ = EisensteinSeries.E2 τ := by
  rw [eisensteinE_def, EisensteinSeries.E2_eq_tsum_cexp]
  simp only [Nat.cast_one, mul_one, bernoulli_two]
  push_cast
  ring

/-- At even weight $2k \ge 4$, `eisensteinE k` equals `ModularForm.E` on $\mathbb{H}$. -/
theorem eisensteinE_eq_E {k : ℕ} (hk : 2 ≤ k) (τ : ℍ) :
    eisensteinE k τ = ModularForm.E (by omega : 3 ≤ 2 * k) τ := by
  have hq := EisensteinSeries.q_expansion_bernoulli (by omega : 3 ≤ 2 * k) (even_two_mul k) τ
  simp only [zpow_natCast] at hq
  rw [hq, eisensteinE_def]
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hB0 : (bernoulli (2 * k) : ℂ) ≠ 0 :=
    Rat.cast_ne_zero.mpr (bernoulli_two_mul_ne_zero (by omega))
  push_cast
  field_simp [hk0, hB0]
  ring

private lemma two_pi_I_sq : (2 * (π : ℂ) * Complex.I) ^ 2 = -4 * (π : ℂ) ^ 2 := by
  linear_combination 4 * (π : ℂ) ^ 2 * Complex.I_sq

/-- Weight-$2$ holomorphic Eisenstein bridge: $(2\pi i)^2 G_2(\tau)$ equals
`EisensteinSeries.G2 τ`. -/
theorem eisensteinG_one_eq (τ : ℍ) :
    (2 * π * Complex.I) ^ 2 * eisensteinG 1 τ = EisensteinSeries.G2 τ := by
  have hG2 := (quasiPeriod_one_eq_G2 τ).symm.trans (quasiPeriod_one_eq_pi_sq_div_three_mul_E2 τ)
  rw [eisensteinG_eq_neg_bernoulli_div_mul_eisensteinE le_rfl τ, eisensteinE_one_eq_E2, hG2,
    two_pi_I_sq]
  simp only [Nat.cast_one, mul_one, bernoulli_two]
  push_cast
  ring

/-- Nonholomorphic weight-$2$ Eisenstein bridge: $(2\pi i)^2 G_2^\star(\tau)$ equals
`EisensteinSeries.G2 τ - π / τ.im`. -/
theorem eisensteinG2Star_eq (τ : ℍ) :
    (2 * π * Complex.I) ^ 2 * eisensteinG2Star τ = EisensteinSeries.G2 τ - π / (τ.im : ℂ) := by
  rw [eisensteinG2Star_def, mul_add, eisensteinG_one_eq, two_pi_I_sq]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have him : (τ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr τ.im_ne_zero
  field_simp [hpi, him]
  ring

private def periodLatticeEquiv (τ : ℍ) : (Fin 2 → ℤ) ≃ τ.periodPair.lattice :=
  (finTwoArrowEquiv ℤ).trans τ.periodPair.latticeEquivProd.symm.toEquiv

private lemma coe_periodLatticeEquiv (τ : ℍ) (v : Fin 2 → ℤ) :
    (periodLatticeEquiv τ v : ℂ) = (v 0 : ℂ) * (τ : ℂ) + v 1 := by
  dsimp [periodLatticeEquiv]
  rw [τ.periodPair.latticeEquiv_symm_apply]
  simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one]
  rfl

/-- Bridge to Mathlib's lattice Eisenstein series `PeriodPair.G` for $k \ge 2$:
$\frac{(2\pi i)^{2k}}{(2k - 1)!} G_{2k}(\tau) = G_{2k}(\Lambda_\tau)$. -/
theorem eisensteinG_eq_periodPair_G {k : ℕ} (hk : 2 ≤ k) (τ : ℍ) :
    eisensteinG k τ * (2 * π * Complex.I) ^ (2 * k) / ((2 * k - 1).factorial : ℂ) =
      τ.periodPair.G (2 * k) := by
  have hsum : τ.periodPair.G (2 * k) =
      ∑' v : Fin 2 → ℤ, EisensteinSeries.eisSummand ((2 * k : ℕ) : ℤ) v τ := by
    have hinv := (τ.periodPair.hasSum_sumInvPow 0 (by omega : 2 < 2 * k)).tsum_eq
    simp only [sub_zero, PeriodPair.sumInvPow_zero] at hinv
    rw [← hinv, ← (periodLatticeEquiv τ).tsum_eq]
    refine tsum_congr fun v ↦ ?_
    rw [coe_periodLatticeEquiv, EisensteinSeries.eisSummand, zpow_neg, zpow_natCast]
  rw [hsum, tsum_eisSummand_eq_tsum_sigma_mul_cexp_pow (by omega : 3 ≤ 2 * k) (even_two_mul k) τ,
    show ((2 * k : ℕ) : ℂ) = 2 * (k : ℂ) by push_cast; rfl]
  have hzeta := riemannZeta_two_mul_nat (by omega : k ≠ 0)
  have htwo : (2 : ℂ) * (2 : ℂ) ^ (2 * k - 1) = (2 : ℂ) ^ (2 * k) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ 2 * k)]
  have hfac : ((2 * k).factorial : ℂ) = (2 * (k : ℂ)) * ((2 * k - 1).factorial : ℂ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega : 2 * k ≠ 0)).symm
  have hpowI : (2 * (π : ℂ) * Complex.I) ^ (2 * k) =
      (-1 : ℂ) ^ k * (2 : ℂ) ^ (2 * k) * (π : ℂ) ^ (2 * k) := by
    rw [mul_pow, mul_pow, pow_mul Complex.I 2 k, Complex.I_sq]
    ring
  have hnegpow : (-2 * (π : ℂ) * Complex.I) ^ (2 * k) = (2 * (π : ℂ) * Complex.I) ^ (2 * k) := by
    rw [show -2 * (π : ℂ) * Complex.I = -(2 * (π : ℂ) * Complex.I) by ring,
      (even_two_mul k).neg_pow]
  have hzeta_cast : riemannZeta (2 * (k : ℂ)) =
      (-1) ^ (k + 1) * (2 : ℂ) ^ (2 * k - 1) * (π : ℂ) ^ (2 * k) * (bernoulli (2 * k) : ℂ) /
        ((2 * k).factorial : ℂ) := by
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hzeta
  have hterm1 : (2 : ℂ) * riemannZeta (2 * (k : ℂ)) =
      (-(bernoulli (2 * k) : ℂ) / (2 * (k : ℂ))) * (2 * (π : ℂ) * Complex.I) ^ (2 * k) /
        ((2 * k - 1).factorial : ℂ) := by
    rw [hzeta_cast, hpowI, hfac]
    have hnum : (2 : ℂ) * ((-1 : ℂ) ^ (k + 1) * (2 : ℂ) ^ (2 * k - 1) * (π : ℂ) ^ (2 * k) *
        (bernoulli (2 * k) : ℂ)) =
        -(bernoulli (2 * k) : ℂ) * ((-1 : ℂ) ^ k * (2 : ℂ) ^ (2 * k) * (π : ℂ) ^ (2 * k)) := by
      rw [pow_succ, show (2 : ℂ) * ((-1 : ℂ) ^ k * (-1) * (2 : ℂ) ^ (2 * k - 1) *
          (π : ℂ) ^ (2 * k) * (bernoulli (2 * k) : ℂ)) =
          -(bernoulli (2 * k) : ℂ) * ((-1 : ℂ) ^ k * ((2 : ℂ) * (2 : ℂ) ^ (2 * k - 1)) *
            (π : ℂ) ^ (2 * k)) by ring, htwo]
    have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfac0 : ((2 * k - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [mul_div_assoc', hnum]
    field_simp [hk0, hfac0]
  rw [hterm1, hnegpow, eisensteinG_def]
  ring

end EisensteinIdentifications

/-! ### 2. Lemma 2.3 and Half-Lattice Coprime-Ray Reductions -/

noncomputable section HeckeHalfLattice

/-- **Lemma 2.3 (full coprime-pair form)**: as $s \to 0^+$, the double series over $k \ge 1$ and
coprime integer pairs $\gcd(m, n) = 1$ converges to $(2\pi i)^2 G_2^\star(\tau)$. -/
theorem lemma_2_3_G2Star_limit (τ : ℍ) :
    Tendsto
      (fun s : ℝ ↦ ∑' k : ℕ, ∑' u : EisensteinSeries.gammaSet 1 1 0,
        (((k : ℂ) + 1) ^ 2 * ((u.1 0 : ℂ) * (τ : ℂ) + u.1 1) ^ 2 *
          ((‖(u.1 0 : ℂ) * (τ : ℂ) + u.1 1‖ ^ s : ℝ) : ℂ))⁻¹)
      (𝓝[>] 0) (𝓝 ((2 * π * Complex.I) ^ 2 * eisensteinG2Star τ)) := by
  rw [eisensteinG2Star_eq]
  exact tendsto_tsum_nat_gammaSet_hecke_G2 τ

private lemma linear_ne_zero_of_mem_gammaSet (τ : ℍ) {u : Fin 2 → ℤ}
    (hu : u ∈ EisensteinSeries.gammaSet 1 1 0) : (u 0 : ℂ) * (τ : ℂ) + u 1 ≠ 0 := by
  intro h0
  have hgcd : (u 0).gcd (u 1) = 1 := hu.2
  have him := congrArg Complex.im h0
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, UpperHalfPlane.coe_im,
    Complex.intCast_im, UpperHalfPlane.coe_re, zero_mul, add_zero, Complex.zero_im] at him
  have hm0 : u 0 = 0 := Int.cast_eq_zero.mp ((mul_eq_zero.mp him).resolve_right τ.im_ne_zero)
  rw [hm0] at h0 hgcd
  simp only [Int.cast_zero, zero_mul, zero_add, Int.cast_eq_zero] at h0
  rw [h0] at hgcd
  norm_num at hgcd

private noncomputable def posCoprimeSumEquivGammaSet (τ : ℍ) :
    PosCoprime τ ⊕ PosCoprime τ ≃ EisensteinSeries.gammaSet 1 1 0 :=
  Equiv.ofBijective
    (fun x ↦ match x with
      | .inl p => ⟨![p.1.1, p.1.2], (EisensteinSeries.gammaSet_one_mem_iff 1 _).mpr p.2.1⟩
      | .inr p =>
        ⟨![-p.1.1, -p.1.2],
          (EisensteinSeries.gammaSet_one_mem_iff 1 _).mpr (by simpa using p.2.1)⟩)
    ⟨fun x y hxy ↦ by
      rcases x with p | p <;> rcases y with q | q
      · have h0 : p.1.1 = q.1.1 :=
          congrArg (fun u : EisensteinSeries.gammaSet 1 1 0 ↦ u.1 0) hxy
        have h1 : p.1.2 = q.1.2 :=
          congrArg (fun u : EisensteinSeries.gammaSet 1 1 0 ↦ u.1 1) hxy
        exact congrArg Sum.inl (Subtype.ext (Prod.ext h0 h1))
      · exfalso
        have h0 : p.1.1 = -q.1.1 :=
          congrArg (fun u : EisensteinSeries.gammaSet 1 1 0 ↦ u.1 0) hxy
        have h1 : p.1.2 = -q.1.2 :=
          congrArg (fun u : EisensteinSeries.gammaSet 1 1 0 ↦ u.1 1) hxy
        have hlin : (p.1.1 : ℂ) * (τ : ℂ) + p.1.2 = -((q.1.1 : ℂ) * (τ : ℂ) + q.1.2) := by
          rw [h0, h1]
          push_cast
          ring
        exact q.2.2.not_neg (hlin ▸ p.2.2)
      · exfalso
        have h0 : -p.1.1 = q.1.1 :=
          congrArg (fun u : EisensteinSeries.gammaSet 1 1 0 ↦ u.1 0) hxy
        have h1 : -p.1.2 = q.1.2 :=
          congrArg (fun u : EisensteinSeries.gammaSet 1 1 0 ↦ u.1 1) hxy
        have hlin : (q.1.1 : ℂ) * (τ : ℂ) + q.1.2 = -((p.1.1 : ℂ) * (τ : ℂ) + p.1.2) := by
          rw [← h0, ← h1]
          push_cast
          ring
        exact p.2.2.not_neg (hlin ▸ q.2.2)
      · have h0 : -p.1.1 = -q.1.1 :=
          congrArg (fun u : EisensteinSeries.gammaSet 1 1 0 ↦ u.1 0) hxy
        have h1 : -p.1.2 = -q.1.2 :=
          congrArg (fun u : EisensteinSeries.gammaSet 1 1 0 ↦ u.1 1) hxy
        exact congrArg Sum.inr (Subtype.ext (Prod.ext (neg_inj.mp h0) (neg_inj.mp h1))),
    fun ⟨u, hu⟩ ↦ by
      have hne := linear_ne_zero_of_mem_gammaSet τ hu
      have hcop : (u 0).gcd (u 1) = 1 := (EisensteinSeries.gammaSet_one_mem_iff 1 u).mp hu
      rcases isPosHalfPlane_or_neg hne with hpos | hneg
      · refine ⟨.inl ⟨(u 0, u 1), hcop, hpos⟩, Subtype.ext ?_⟩
        ext i; fin_cases i <;> rfl
      · refine ⟨.inr ⟨(-u 0, -u 1), by simpa using hcop, ?_⟩, Subtype.ext ?_⟩
        · convert hneg using 1
          push_cast
          ring
        · ext i; fin_cases i <;> simp⟩

private lemma posCoprimeSumEquivGammaSet_inl (τ : ℍ) (p : PosCoprime τ) :
    (posCoprimeSumEquivGammaSet τ (Sum.inl p) : Fin 2 → ℤ) = ![p.1.1, p.1.2] := rfl

private lemma posCoprimeSumEquivGammaSet_inr (τ : ℍ) (p : PosCoprime τ) :
    (posCoprimeSumEquivGammaSet τ (Sum.inr p) : Fin 2 → ℤ) = ![-p.1.1, -p.1.2] := rfl

/-- Explicit equivalence partitioning the coprime integer vectors `EisensteinSeries.gammaSet 1 1 0`
into two antipodal copies of the positive half-lattice coprime pairs `PosCoprime τ`. -/
def gammaSetEquivSumPosCoprime (τ : ℍ) :
    EisensteinSeries.gammaSet 1 1 0 ≃ PosCoprime τ ⊕ PosCoprime τ :=
  (posCoprimeSumEquivGammaSet τ).symm

/-- Action of `(gammaSetEquivSumPosCoprime τ).symm` on `.inl p`. -/
@[simp, grind =]
theorem gammaSetEquivSumPosCoprime_symm_inl (τ : ℍ) (p : PosCoprime τ) :
    ((gammaSetEquivSumPosCoprime τ).symm (Sum.inl p) : Fin 2 → ℤ) = ![p.1.1, p.1.2] :=
  posCoprimeSumEquivGammaSet_inl τ p

/-- Action of `(gammaSetEquivSumPosCoprime τ).symm` on `.inr p`. -/
@[simp, grind =]
theorem gammaSetEquivSumPosCoprime_symm_inr (τ : ℍ) (p : PosCoprime τ) :
    ((gammaSetEquivSumPosCoprime τ).symm (Sum.inr p) : Fin 2 → ℤ) = ![-p.1.1, -p.1.2] :=
  posCoprimeSumEquivGammaSet_inr τ p

private lemma hecke_term_eq_coe_posCoprime_inl (τ : ℍ) {s : ℝ} (hs : 0 ≤ s) (p : PosCoprime τ) :
    (((((gammaSetEquivSumPosCoprime τ).symm (Sum.inl p) : Fin 2 → ℤ) 0 : ℂ) * (τ : ℂ) +
        (((gammaSetEquivSumPosCoprime τ).symm (Sum.inl p) : Fin 2 → ℤ) 1 : ℂ)) ^ 2 *
      ((‖(((gammaSetEquivSumPosCoprime τ).symm (Sum.inl p) : Fin 2 → ℤ) 0 : ℂ) * (τ : ℂ) +
          (((gammaSetEquivSumPosCoprime τ).symm (Sum.inl p) : Fin 2 → ℤ) 1 : ℂ)‖ ^ s : ℝ) :
        ℂ))⁻¹ = (posCoprimeEquivXRaySet τ hs p : ℂ) := by
  rw [coe_posCoprimeEquivXRaySet, gammaSetEquivSumPosCoprime_symm_inl]
  simp

private lemma hecke_term_eq_coe_posCoprime_inr (τ : ℍ) {s : ℝ} (hs : 0 ≤ s) (p : PosCoprime τ) :
    (((((gammaSetEquivSumPosCoprime τ).symm (Sum.inr p) : Fin 2 → ℤ) 0 : ℂ) * (τ : ℂ) +
        (((gammaSetEquivSumPosCoprime τ).symm (Sum.inr p) : Fin 2 → ℤ) 1 : ℂ)) ^ 2 *
      ((‖(((gammaSetEquivSumPosCoprime τ).symm (Sum.inr p) : Fin 2 → ℤ) 0 : ℂ) * (τ : ℂ) +
          (((gammaSetEquivSumPosCoprime τ).symm (Sum.inr p) : Fin 2 → ℤ) 1 : ℂ)‖ ^ s : ℝ) :
        ℂ))⁻¹ = (posCoprimeEquivXRaySet τ hs p : ℂ) := by
  rw [coe_posCoprimeEquivXRaySet, gammaSetEquivSumPosCoprime_symm_inr]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_neg]
  have hneg : -(p.1.1 : ℂ) * (τ : ℂ) + -(p.1.2 : ℂ) = -((p.1.1 : ℂ) * (τ : ℂ) + p.1.2) := by
    ring
  rw [hneg, neg_sq, norm_neg]

private lemma summable_norm_hecke_G2_gammaSet (τ : ℍ) {s : ℝ} (hs : 0 < s) :
    Summable fun u : EisensteinSeries.gammaSet 1 1 0 ↦
      ‖(((u.1 0 : ℂ) * (τ : ℂ) + u.1 1) ^ 2 *
        ((‖(u.1 0 : ℂ) * (τ : ℂ) + u.1 1‖ ^ s : ℝ) : ℂ))⁻¹‖ := by
  have hne : ∀ u : EisensteinSeries.gammaSet 1 1 0, u.1 ≠ 0 := fun u h0 ↦ by
    have hgcd := (EisensteinSeries.gammaSet_one_mem_iff 1 u.1).mp u.2
    rw [h0] at hgcd
    simp only [Pi.zero_apply, Int.gcd_zero_left, Int.natAbs_zero] at hgcd
    exact Nat.zero_ne_one hgcd
  let ι : EisensteinSeries.gammaSet 1 1 0 → {v : Fin 2 → ℤ // v ≠ 0} :=
    fun u ↦ ⟨u.1, hne u⟩
  have hι : Function.Injective ι :=
    fun _ _ h ↦ Subtype.ext (congrArg (fun x : {v : Fin 2 → ℤ // v ≠ 0} ↦ x.1) h)
  exact ((summable_norm_hecke_G2 τ hs).comp_injective hι).congr fun _ ↦ rfl

/-- Absolute summability of the elements of `xRaySet τ s` for every $s > 0$. -/
theorem summable_norm_xRaySet_coe (τ : ℍ) {s : ℝ} (hs : 0 < s) :
    Summable fun x : xRaySet τ s ↦ ‖(x : ℂ)‖ := by
  have hsum := ((gammaSetEquivSumPosCoprime τ).symm.summable_iff.mpr
    (summable_norm_hecke_G2_gammaSet τ hs)).comp_injective (Sum.inl_injective)
  have hpos : Summable fun p : PosCoprime τ ↦ ‖(posCoprimeEquivXRaySet τ hs.le p : ℂ)‖ :=
    hsum.congr fun p ↦ by
      dsimp only [Function.comp_apply]
      rw [hecke_term_eq_coe_posCoprime_inl τ hs.le p]
  exact ((posCoprimeEquivXRaySet τ hs.le).symm.summable_iff.mpr hpos).congr fun x ↦ by
    dsimp only [Function.comp_apply]
    rw [(posCoprimeEquivXRaySet τ hs.le).apply_symm_apply]

/-- Unconditional summability of the elements of `xRaySet τ s` for every $s > 0$. -/
theorem summable_xRaySet_coe (τ : ℍ) {s : ℝ} (hs : 0 < s) :
    Summable fun x : xRaySet τ s ↦ (x : ℂ) :=
  (summable_norm_xRaySet_coe τ hs).of_norm

/-- Unconditional joint summability of $(k + 1)^{-2} x$ over $\mathbb{N} \times X_\tau(s)$ for
every $s > 0$. -/
theorem summable_prod_nat_xRaySet_inv_sq_mul (τ : ℍ) {s : ℝ} (hs : 0 < s) :
    Summable fun kx : ℕ × xRaySet τ s ↦ (((kx.1 : ℂ) + 1) ^ 2)⁻¹ * (kx.2 : ℂ) := by
  have hnat : Summable fun k : ℕ ↦ ‖(((k : ℂ) + 1) ^ 2)⁻¹‖ := by
    have hs_real : Summable fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
      (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)
    refine hs_real.congr fun k ↦ ?_
    rw [norm_inv, norm_pow, show ((k : ℂ) + 1) = ((k + 1 : ℕ) : ℂ) by push_cast; rfl,
      Complex.norm_natCast]
  exact summable_mul_of_summable_norm hnat (summable_norm_xRaySet_coe τ hs)

/-- Factorization of the coprime-pair Hecke sum as twice the positive half-lattice coprime sum
for every $s > 0$. -/
theorem tsum_gammaSet_hecke_eq_two_mul_posCoprime (τ : ℍ) {s : ℝ} (hs : 0 < s) :
    (∑' u : EisensteinSeries.gammaSet 1 1 0,
        (((u.1 0 : ℂ) * (τ : ℂ) + u.1 1) ^ 2 *
          ((‖(u.1 0 : ℂ) * (τ : ℂ) + u.1 1‖ ^ s : ℝ) : ℂ))⁻¹) =
      2 * ∑' p : PosCoprime τ, (posCoprimeEquivXRaySet τ hs.le p : ℂ) := by
  have hsum := (gammaSetEquivSumPosCoprime τ).symm.summable_iff.mpr
    (summable_hecke_G2_gammaSet τ hs)
  have hpos : Summable fun p : PosCoprime τ ↦ (posCoprimeEquivXRaySet τ hs.le p : ℂ) :=
    (hsum.comp_injective Sum.inl_injective).congr fun p ↦ by
      dsimp only [Function.comp_apply]
      exact hecke_term_eq_coe_posCoprime_inl τ hs.le p
  have hinl : Summable fun p : PosCoprime τ ↦
      (((((gammaSetEquivSumPosCoprime τ).symm (Sum.inl p) : Fin 2 → ℤ) 0 : ℂ) * (τ : ℂ) +
          (((gammaSetEquivSumPosCoprime τ).symm (Sum.inl p) : Fin 2 → ℤ) 1 : ℂ)) ^ 2 *
        ((‖(((gammaSetEquivSumPosCoprime τ).symm (Sum.inl p) : Fin 2 → ℤ) 0 : ℂ) * (τ : ℂ) +
            (((gammaSetEquivSumPosCoprime τ).symm (Sum.inl p) : Fin 2 → ℤ) 1 : ℂ)‖ ^ s : ℝ) :
          ℂ))⁻¹ :=
    hpos.congr fun p ↦ (hecke_term_eq_coe_posCoprime_inl τ hs.le p).symm
  have hinr : Summable fun p : PosCoprime τ ↦
      (((((gammaSetEquivSumPosCoprime τ).symm (Sum.inr p) : Fin 2 → ℤ) 0 : ℂ) * (τ : ℂ) +
          (((gammaSetEquivSumPosCoprime τ).symm (Sum.inr p) : Fin 2 → ℤ) 1 : ℂ)) ^ 2 *
        ((‖(((gammaSetEquivSumPosCoprime τ).symm (Sum.inr p) : Fin 2 → ℤ) 0 : ℂ) * (τ : ℂ) +
            (((gammaSetEquivSumPosCoprime τ).symm (Sum.inr p) : Fin 2 → ℤ) 1 : ℂ)‖ ^ s : ℝ) :
          ℂ))⁻¹ :=
    hpos.congr fun p ↦ (hecke_term_eq_coe_posCoprime_inr τ hs.le p).symm
  rw [← (gammaSetEquivSumPosCoprime τ).symm.tsum_eq]
  change (∑' x : PosCoprime τ ⊕ PosCoprime τ, _) = _
  rw [hinl.tsum_sum hinr,
    tsum_congr (fun p ↦ hecke_term_eq_coe_posCoprime_inl τ hs.le p),
    tsum_congr (fun p ↦ hecke_term_eq_coe_posCoprime_inr τ hs.le p), two_mul]

/-- Factorization of the coprime-pair Hecke sum as twice the ray sum over `xRaySet τ s` for
every $s > 0$. -/
theorem tsum_gammaSet_hecke_eq_two_mul_xRaySet (τ : ℍ) {s : ℝ} (hs : 0 < s) :
    (∑' u : EisensteinSeries.gammaSet 1 1 0,
        (((u.1 0 : ℂ) * (τ : ℂ) + u.1 1) ^ 2 *
          ((‖(u.1 0 : ℂ) * (τ : ℂ) + u.1 1‖ ^ s : ℝ) : ℂ))⁻¹) =
      2 * ∑' x : xRaySet τ s, (x : ℂ) := by
  rw [tsum_gammaSet_hecke_eq_two_mul_posCoprime τ hs, ← (posCoprimeEquivXRaySet τ hs.le).tsum_eq]

/-- Half-lattice `PosCoprime` form of Lemma 2.3: as $s \to 0^+$, the double series over
`ℕ × PosCoprime τ` converges to $\frac{1}{2} (2\pi i)^2 G_2^\star(\tau)$. -/
theorem lemma_2_3_posCoprime_limit (τ : ℍ) :
    Tendsto
      (fun s : ℝ ↦ ∑' k : ℕ, ∑' p : PosCoprime τ,
        (((k : ℂ) + 1) ^ 2)⁻¹ *
          (((p.1.1 : ℂ) * (τ : ℂ) + p.1.2) ^ 2 *
            ((‖(p.1.1 : ℂ) * (τ : ℂ) + p.1.2‖ ^ s : ℝ) : ℂ))⁻¹)
      (𝓝[>] 0) (𝓝 (1 / 2 * ((2 * π * Complex.I) ^ 2 * eisensteinG2Star τ))) := by
  refine ((lemma_2_3_G2Star_limit τ).const_mul (1 / 2 : ℂ)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  have hinner : ∀ k : ℕ,
      (∑' u : EisensteinSeries.gammaSet 1 1 0,
          (((k : ℂ) + 1) ^ 2 * ((u.1 0 : ℂ) * (τ : ℂ) + u.1 1) ^ 2 *
            ((‖(u.1 0 : ℂ) * (τ : ℂ) + u.1 1‖ ^ s : ℝ) : ℂ))⁻¹) =
        2 * ∑' p : PosCoprime τ,
          (((k : ℂ) + 1) ^ 2)⁻¹ *
            (((p.1.1 : ℂ) * (τ : ℂ) + p.1.2) ^ 2 *
              ((‖(p.1.1 : ℂ) * (τ : ℂ) + p.1.2‖ ^ s : ℝ) : ℂ))⁻¹ := fun k ↦ by
    have hsplit :
        (∑' u : EisensteinSeries.gammaSet 1 1 0,
            (((k : ℂ) + 1) ^ 2 * ((u.1 0 : ℂ) * (τ : ℂ) + u.1 1) ^ 2 *
              ((‖(u.1 0 : ℂ) * (τ : ℂ) + u.1 1‖ ^ s : ℝ) : ℂ))⁻¹) =
          (((k : ℂ) + 1) ^ 2)⁻¹ * ∑' u : EisensteinSeries.gammaSet 1 1 0,
            (((u.1 0 : ℂ) * (τ : ℂ) + u.1 1) ^ 2 *
              ((‖(u.1 0 : ℂ) * (τ : ℂ) + u.1 1‖ ^ s : ℝ) : ℂ))⁻¹ := by
      rw [← tsum_mul_left]
      exact tsum_congr fun u ↦ by rw [← mul_inv, mul_assoc]
    rw [hsplit, tsum_gammaSet_hecke_eq_two_mul_posCoprime τ hs, tsum_mul_left]
    simp only [coe_posCoprimeEquivXRaySet]
    ring
  rw [tsum_congr hinner, tsum_mul_left, ← mul_assoc]
  norm_num

/-- Half-lattice `xRaySet` form of Lemma 2.3: as $s \to 0^+$, the double series over
`ℕ × xRaySet τ s` converges to $\frac{1}{2} (2\pi i)^2 G_2^\star(\tau)$. -/
theorem lemma_2_3_xRaySet_limit (τ : ℍ) :
    Tendsto
      (fun s : ℝ ↦ ∑' k : ℕ, ∑' x : xRaySet τ s, (((k : ℂ) + 1) ^ 2)⁻¹ * (x : ℂ))
      (𝓝[>] 0) (𝓝 (1 / 2 * ((2 * π * Complex.I) ^ 2 * eisensteinG2Star τ))) := by
  refine (lemma_2_3_posCoprime_limit τ).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  refine tsum_congr fun k ↦ ?_
  rw [← (posCoprimeEquivXRaySet τ hs.le).tsum_eq]
  exact tsum_congr fun p ↦ by rw [coe_posCoprimeEquivXRaySet]

end HeckeHalfLattice

end Papers.arxiv_2502_02432

end
