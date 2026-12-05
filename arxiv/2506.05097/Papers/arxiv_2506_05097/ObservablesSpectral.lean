module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saikat Patra, Bihalan Bhattacharya, "A
   study on Heisenberg-Weyl linear maps", arXiv:2506.05097 (v1),
   https://arxiv.org/abs/2506.05097. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_05097.Observables

/-!
# Spectral Properties and Isospectrality of Heisenberg-Weyl Observables

Formalizes the spectral results of Section 3.2 in `arXiv:2506.05097v1`: discrete Fourier spectral
projections for $d$-periodic unitary matrices, exact spectra and isospectrality theorems for
signed displacement operators $(-1)^{k\ell} D_{k,\ell}$ (Corollary 3.1), signed Heisenberg-Weyl
observables $(-1)^{k\ell} Q_{k,\ell}$ (Proposition 3.4 and Corollary 3.2), and cyclic ray sums
of signed Heisenberg-Weyl observables (Proposition 3.5), together with concrete counterexamples
illustrating the coprimality and sign-exponent hypotheses.

## Main declarations

* `Papers.arxiv_2506_05097.spectrum_signedDisplacementOp`,
  `Papers.arxiv_2506_05097.isIsospectral_signedDisplacementOp`: sharp Corollary 3.1 and its
  prime-dimension specializations.
* `Papers.arxiv_2506_05097.spectrum_signedHWObservable`,
  `Papers.arxiv_2506_05097.isIsospectral_signedHWObservable`: sharp Proposition 3.4 and
  Corollary 3.2 and their prime-dimension specializations.
* `Papers.arxiv_2506_05097.spectrum_sum_signedHWObservable`,
  `Papers.arxiv_2506_05097.isIsospectral_sum_signedHWObservable`,
  `Papers.arxiv_2506_05097.spectrum_sum_literal_hwObservable_of_even`,
  `Papers.arxiv_2506_05097.isIsospectral_sum_literal_hwObservable_of_even`: sharp Proposition 3.5
  and literal even-$k\ell$ specialization.
* `Papers.arxiv_2506_05097.counterexample_cor31_composite_fin_four`,
  `Papers.arxiv_2506_05097.counterexample_prop34_composite_fin_six`,
  `Papers.arxiv_2506_05097.counterexample_prop35_prime_fin_three`: concrete counterexamples.

## Source correspondence

* `HW_observables.tex` (`arXiv:2506.05097v1`), Section 3.2
  (Proposition 3.4, Corollaries 3.1–3.2, and Proposition 3.5, lines 329–331 and 442–462).
-/

public section

namespace Papers.arxiv_2506_05097

open scoped Matrix ComplexOrder

/-! ### Discrete Fourier spectral projections and spectral calculation -/

private lemma sum_smul_proj_mul {d m : ℕ} {P : Fin m → Matrix (Fin d) (Fin d) ℂ}
    (hmul : ∀ r s : Fin m, P r * P s = if r = s then P r else 0)
    (α β : Fin m → ℂ) :
    (∑ r : Fin m, α r • P r) * (∑ s : Fin m, β s • P s) =
      ∑ r : Fin m, (α r * β r) • P r := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_eq_single r]
  · simp [hmul, smul_smul, mul_comm]
  · intro s _ hs
    have hrs : r ≠ s := hs.symm
    simp [hmul, hrs]
  · intro hmem
    exact absurd (Finset.mem_univ r) hmem

private lemma spectrum_sum_smul_proj {d m : ℕ} {P : Fin m → Matrix (Fin d) (Fin d) ℂ}
    (hsum : ∑ r : Fin m, P r = 1)
    (hmul : ∀ r s : Fin m, P r * P s = if r = s then P r else 0)
    (hne : ∀ r : Fin m, P r ≠ 0)
    (μ : Fin m → ℂ) :
    spectrum ℂ (∑ r : Fin m, μ r • P r) = {z : ℂ | ∃ r : Fin m, z = μ r} := by
  set A : Matrix (Fin d) (Fin d) ℂ := ∑ r : Fin m, μ r • P r
  have hsub : ∀ z : ℂ,
      algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) z - A = ∑ r : Fin m, (z - μ r) • P r := by
    intro z
    rw [Algebra.algebraMap_eq_smul_one, ← hsum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ (sub_smul z (μ r) (P r)).symm
  ext z
  simp only [Set.mem_ofPred_eq, spectrum.mem_iff]
  constructor
  · intro hnotUnit
    by_contra hnone
    push Not at hnone
    let B : Matrix (Fin d) (Fin d) ℂ := ∑ r : Fin m, (z - μ r)⁻¹ • P r
    apply hnotUnit
    have h1 : (algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) z - A) * B = 1 := by
      rw [hsub z, sum_smul_proj_mul hmul]
      have hinv : ∀ r : Fin m, (z - μ r) * (z - μ r)⁻¹ = 1 := fun r ↦
        mul_inv_cancel₀ (sub_ne_zero.mpr (hnone r))
      simp_rw [hinv, one_smul, hsum]
    have h2 : B * (algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) z - A) = 1 := by
      rw [hsub z, sum_smul_proj_mul hmul]
      have hinv : ∀ r : Fin m, (z - μ r)⁻¹ * (z - μ r) = 1 := fun r ↦
        inv_mul_cancel₀ (sub_ne_zero.mpr (hnone r))
      simp_rw [hinv, one_smul, hsum]
    exact ⟨⟨algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) z - A, B, h1, h2⟩, rfl⟩
  · rintro ⟨r₀, rfl⟩ ⟨u, hu⟩
    apply hne r₀
    have hPr₀ : P r₀ = ∑ s : Fin m, (if s = r₀ then (1 : ℂ) else 0) • P s := by
      rw [Finset.sum_eq_single r₀]
      · simp
      · intro s _ hs; simp [hs]
      · intro hmem; exact absurd (Finset.mem_univ r₀) hmem
    have hzero : (algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) (μ r₀) - A) * P r₀ = 0 := by
      conv_lhs => rw [hsub (μ r₀), hPr₀]
      rw [sum_smul_proj_mul hmul]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      by_cases hs : s = r₀ <;> simp [hs]
    calc
      P r₀ = ((u⁻¹ : (Matrix (Fin d) (Fin d) ℂ)ˣ) * (u : Matrix (Fin d) (Fin d) ℂ)) * P r₀ := by
        simp
      _ = (u⁻¹ : (Matrix (Fin d) (Fin d) ℂ)ˣ) *
            ((algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) (μ r₀) - A) * P r₀) := by
        rw [hu, mul_assoc]
      _ = 0 := by rw [hzero, mul_zero]

private noncomputable def dftProj (d : ℕ) (U : Matrix (Fin d) (Fin d) ℂ) (r : Fin d) :
    Matrix (Fin d) (Fin d) ℂ :=
  (d : ℂ)⁻¹ • ∑ m ∈ Finset.range d, (omega d ^ (-((m : ℤ) * (r.val : ℤ)))) • (U ^ m)

private lemma mul_dftProj (d : ℕ) [NeZero d] {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ^ d = 1) (r : Fin d) :
    U * dftProj d U r = (omega d ^ r.val) • dftProj d U r := by
  obtain ⟨n, hd_succ⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  have hd_eq : d = n + 1 := hd_succ
  have hrng : Finset.range d = Finset.range (n + 1) := by rw [hd_eq]
  have hsum :
      U * ∑ m ∈ Finset.range d, (omega d ^ (-((m : ℤ) * (r.val : ℤ)))) • (U ^ m) =
        (omega d ^ r.val) •
          ∑ m ∈ Finset.range d, (omega d ^ (-((m : ℤ) * (r.val : ℤ)))) • (U ^ m) := by
    rw [Finset.mul_sum, hrng, Finset.sum_range_succ, Finset.sum_range_succ', smul_add,
      Finset.smul_sum]
    refine congrArg₂ ((· + ·) : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ →
      Matrix (Fin d) (Fin d) ℂ) ?_ ?_
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [mul_smul_comm, ← pow_succ', smul_smul, ← zpow_natCast (omega d) r.val,
        ← zpow_add₀ (omega_ne_zero d)]
      congr 2; push_cast; ring
    · rw [mul_smul_comm, ← pow_succ', ← hd_eq, hU, pow_zero, smul_smul, Nat.cast_zero, zero_mul,
        neg_zero, zpow_zero, mul_one, ← zpow_natCast (omega d) r.val]
      congr 1
      have hexp : -((n : ℤ) * (r.val : ℤ)) = (r.val : ℤ) - ((n + 1 : ℕ) : ℤ) * (r.val : ℤ) := by
        push_cast; ring
      rw [hexp, ← hd_eq, zpow_sub₀ (omega_ne_zero d), zpow_mul, zpow_natCast (omega d) d,
        omega_pow_self, one_zpow, div_one, zpow_natCast]
  rw [dftProj, mul_smul_comm, hsum, smul_comm]

private lemma pow_mul_dftProj (d : ℕ) [NeZero d] {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ^ d = 1) (r : Fin d) (m : ℕ) :
    (U ^ m) * dftProj d U r = (omega d ^ ((m : ℤ) * (r.val : ℤ))) • dftProj d U r := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, ih, mul_smul_comm, mul_dftProj d hU r, smul_smul,
      ← zpow_natCast (omega d) r.val, ← zpow_add₀ (omega_ne_zero d)]
    congr 2; push_cast; ring

private lemma sum_dftProj (d : ℕ) [NeZero d] (U : Matrix (Fin d) (Fin d) ℂ) :
    ∑ r : Fin d, dftProj d U r = 1 := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  simp only [dftProj, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ m ∈ Finset.range d,
      (∑ r : Fin d, (omega d ^ (-((m : ℤ) * (r.val : ℤ)))) • (U ^ m)) =
        if m = 0 then (d : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) else 0 := by
    intro m hm
    rw [← Finset.sum_smul]
    have hsum :
        ∑ r : Fin d, omega d ^ (-((m : ℤ) * (r.val : ℤ))) =
          ∑ r ∈ Finset.range d, omega d ^ (-(m : ℤ) * (r : ℤ)) := by
      rw [Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ omega d ^ (-((m : ℤ) * (r : ℤ)))) d]
      exact Finset.sum_congr rfl fun r _ ↦ by congr 1; ring
    rw [hsum, sum_range_omega_zpow]
    by_cases hm0 : m = 0
    · subst hm0; simp
    · have hndvd : ¬ (d : ℤ) ∣ -(m : ℤ) := by
        rw [dvd_neg, Int.ofNat_dvd]
        intro hdm
        exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdm)
          (not_le_of_gt (Finset.mem_range.mp hm))
      simp [hm0, hndvd]
  rw [Finset.sum_congr rfl hterm]
  simp [Finset.mem_range.mpr (NeZero.pos d), smul_smul, inv_mul_cancel₀ hd]

private lemma dftProj_mul_dftProj (d : ℕ) [NeZero d] {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ^ d = 1) (r s : Fin d) :
    dftProj d U r * dftProj d U s = if r = s then dftProj d U r else 0 := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  conv_lhs => rw [dftProj]
  rw [smul_mul_assoc, Finset.sum_mul]
  have hterm : ∀ m : ℕ,
      ((omega d ^ (-((m : ℤ) * (r.val : ℤ)))) • (U ^ m)) * dftProj d U s =
        (omega d ^ (((s.val : ℤ) - (r.val : ℤ)) * (m : ℤ))) • dftProj d U s := fun m ↦ by
    rw [smul_mul_assoc, pow_mul_dftProj d hU s m, smul_smul, ← zpow_add₀ (omega_ne_zero d)]
    congr 2; ring
  simp_rw [hterm, ← Finset.sum_smul, sum_range_omega_zpow]
  by_cases hrs : r = s
  · subst hrs; simp [smul_smul, inv_mul_cancel₀ hd]
  · have hndvd : ¬ (d : ℤ) ∣ (s.val : ℤ) - (r.val : ℤ) := by
      rintro ⟨q, hq⟩
      apply hrs; apply Fin.ext
      have hrlt : (r.val : ℤ) < d := Int.ofNat_lt.mpr r.isLt
      have hslt : (s.val : ℤ) < d := Int.ofNat_lt.mpr s.isLt
      have hr0 : (0 : ℤ) ≤ r.val := Int.natCast_nonneg _
      have hs0 : (0 : ℤ) ≤ s.val := Int.natCast_nonneg _
      have hq_le : q ≤ 0 := by
        by_contra hpos; push Not at hpos
        linarith [mul_le_mul_of_nonneg_left hpos (Int.natCast_nonneg d)]
      have hq_ge : 0 ≤ q := by
        by_contra hneg; push Not at hneg
        have h1 : q ≤ -1 := by omega
        linarith [mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg d)]
      have hq0 : q = 0 := le_antisymm hq_le hq_ge
      subst hq0; omega
    simp [hrs, hndvd]

private lemma dftProj_ne_zero (d : ℕ) [NeZero d] {U : Matrix (Fin d) (Fin d) ℂ}
    (htr : ∀ m : ℕ, 1 ≤ m → m < d → (U ^ m).trace = 0) (r : Fin d) :
    dftProj d U r ≠ 0 := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  intro hzero
  have htr0 : (dftProj d U r).trace = 0 := by rw [hzero, Matrix.trace_zero]
  rw [dftProj, Matrix.trace_smul, Matrix.trace_sum] at htr0
  have hsum :
      (∑ m ∈ Finset.range d, ((omega d ^ (-((m : ℤ) * (r.val : ℤ)))) • (U ^ m)).trace) =
        (d : ℂ) := by
    rw [Finset.sum_eq_single 0]
    · simp [Matrix.trace_one]
    · intro m hm hm0
      rw [Matrix.trace_smul, htr m (Nat.one_le_iff_ne_zero.mpr hm0) (Finset.mem_range.mp hm),
        smul_zero]
    · intro hmem; exact absurd (Finset.mem_range.mpr (NeZero.pos d)) hmem
  rw [hsum, smul_eq_mul, inv_mul_cancel₀ hd] at htr0
  exact one_ne_zero htr0

private lemma coprime_of_prime_not_dvd {d : ℕ} [Fact (Nat.Prime d)] {k ℓ : ℤ}
    (h : ¬ ((d : ℤ) ∣ k ∧ (d : ℤ) ∣ ℓ)) :
    Nat.gcd (Nat.gcd k.natAbs ℓ.natAbs) d = 1 := by
  have hp : Nat.Prime d := Fact.out
  rw [Nat.gcd_comm, ← Nat.coprime_iff_gcd_eq_one, hp.coprime_iff_not_dvd]
  exact fun hdvd ↦ h ⟨Int.ofNat_dvd_left.mpr (Nat.dvd_trans hdvd (Nat.gcd_dvd_left _ _)),
    Int.ofNat_dvd_left.mpr (Nat.dvd_trans hdvd (Nat.gcd_dvd_right _ _))⟩

private lemma unitary_decomp_dftProj (d : ℕ) [NeZero d] {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ^ d = 1) :
    U = ∑ r : Fin d, (omega d ^ r.val) • dftProj d U r := by
  conv_lhs => rw [← mul_one U, ← sum_dftProj d U, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ mul_dftProj d hU r

private lemma conjTranspose_decomp_dftProj (d : ℕ) [NeZero d] {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ^ d = 1) (hunit : Uᴴ * U = 1) :
    Uᴴ = ∑ r : Fin d, (omega d ^ r.val)⁻¹ • dftProj d U r := by
  have hmul : ∀ r : Fin d, Uᴴ * dftProj d U r = (omega d ^ r.val)⁻¹ • dftProj d U r := fun r ↦ by
    have hne : omega d ^ r.val ≠ 0 := pow_ne_zero _ (omega_ne_zero d)
    have h1 := congrArg (Uᴴ * ·) (mul_dftProj d hU r)
    rw [← mul_assoc, hunit, one_mul, mul_smul_comm] at h1
    simpa [smul_smul, inv_mul_cancel₀ hne] using (congrArg ((omega d ^ r.val)⁻¹ • ·) h1).symm
  conv_lhs => rw [← mul_one Uᴴ, ← sum_dftProj d U, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ hmul r

/-! ### Corollary 3.1, Proposition 3.4, and Corollary 3.2 -/

/-- Sharp Corollary 3.1 (Section 3.2, lines 442–448 of `arXiv:2506.05097v1`): whenever
$\gcd(\gcd(|k|, |\ell|), d) = 1$, the spectrum of $(-1)^{k\ell} D_{k,\ell}$ is the full set of
$d$-th roots of unity $\{1, \omega_d, \dots, \omega_d^{d-1}\}$. -/
theorem spectrum_signedDisplacementOp (d : ℕ) [NeZero d] {k ℓ : ℤ}
    (hgcd : Nat.gcd (Nat.gcd k.natAbs ℓ.natAbs) d = 1) :
    spectrum ℂ (signedDisplacementOp d k ℓ) = {z : ℂ | ∃ r < d, z = omega d ^ r} := by
  set U := signedDisplacementOp d k ℓ
  have hU : U ^ d = 1 := signedDisplacementOp_pow_self d k ℓ
  have hspec := spectrum_sum_smul_proj (sum_dftProj d U) (dftProj_mul_dftProj d hU)
    (dftProj_ne_zero d fun m hm1 hmd ↦ trace_signedDisplacementOp_pow_eq_zero d hgcd hm1 hmd)
    (fun r : Fin d ↦ omega d ^ r.val)
  rw [← unitary_decomp_dftProj d hU] at hspec
  rw [hspec]
  ext z
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨r.val, r.isLt, hr⟩, fun ⟨r, hrlt, hr⟩ ↦ ⟨⟨r, hrlt⟩, hr⟩⟩

/-- Prime-dimension specialization of Corollary 3.1: for prime $d$ and any $(k, \ell) \not\equiv
(0, 0) \pmod{d}$, $\sigma((-1)^{k\ell} D_{k,\ell}) = \{1, \omega_d, \dots, \omega_d^{d-1}\}$. -/
theorem spectrum_signedDisplacementOp_of_prime (d : ℕ) [Fact (Nat.Prime d)] {k ℓ : ℤ}
    (h : ¬ ((d : ℤ) ∣ k ∧ (d : ℤ) ∣ ℓ)) :
    spectrum ℂ (signedDisplacementOp d k ℓ) = {z : ℂ | ∃ r < d, z = omega d ^ r} :=
  spectrum_signedDisplacementOp d (coprime_of_prime_not_dvd h)

/-- Sharp Corollary 3.1 isospectrality: any two signed displacement operators with indices
coprime to $d$ are isospectral. -/
theorem isIsospectral_signedDisplacementOp (d : ℕ) [NeZero d] {k₁ ℓ₁ k₂ ℓ₂ : ℤ}
    (hgcd₁ : Nat.gcd (Nat.gcd k₁.natAbs ℓ₁.natAbs) d = 1)
    (hgcd₂ : Nat.gcd (Nat.gcd k₂.natAbs ℓ₂.natAbs) d = 1) :
    IsIsospectral (signedDisplacementOp d k₁ ℓ₁) (signedDisplacementOp d k₂ ℓ₂) := by
  rw [isIsospectral_iff, spectrum_signedDisplacementOp d hgcd₁,
    spectrum_signedDisplacementOp d hgcd₂]

/-- Prime-dimension Corollary 3.1 isospectrality: for prime $d$, all non-trivial signed
displacement operators $(-1)^{k\ell} D_{k,\ell}$ are isospectral. -/
theorem isIsospectral_signedDisplacementOp_of_prime (d : ℕ) [Fact (Nat.Prime d)]
    {k₁ ℓ₁ k₂ ℓ₂ : ℤ}
    (h₁ : ¬ ((d : ℤ) ∣ k₁ ∧ (d : ℤ) ∣ ℓ₁))
    (h₂ : ¬ ((d : ℤ) ∣ k₂ ∧ (d : ℤ) ∣ ℓ₂)) :
    IsIsospectral (signedDisplacementOp d k₁ ℓ₁) (signedDisplacementOp d k₂ ℓ₂) :=
  isIsospectral_signedDisplacementOp d (coprime_of_prime_not_dvd h₁) (coprime_of_prime_not_dvd h₂)

/-- Sharp Proposition 3.4 and Corollary 3.2 spectrum formula (Section 3.2, lines 329–331 and
450–452 of `arXiv:2506.05097v1`): whenever $\gcd(\gcd(|k|, |\ell|), d) = 1$,
$\sigma((-1)^{k\ell} Q_{k,\ell}) = \{\chi \omega_d^r + \overline{\chi} \omega_d^{-r} : 0 \le r <
d\}$. -/
theorem spectrum_signedHWObservable (d : ℕ) [NeZero d] (χ : ℂ) {k ℓ : ℤ}
    (hgcd : Nat.gcd (Nat.gcd k.natAbs ℓ.natAbs) d = 1) :
    spectrum ℂ (signedHWObservable d χ k ℓ) =
      {z : ℂ | ∃ r < d, z = χ * omega d ^ r + star χ * (omega d ^ r)⁻¹} := by
  set U := signedDisplacementOp d k ℓ
  have hU : U ^ d = 1 := signedDisplacementOp_pow_self d k ℓ
  have hunit : Uᴴ * U = 1 := conjTranspose_mul_signedDisplacementOp d k ℓ
  have hdecomp :
      signedHWObservable d χ k ℓ =
        ∑ r : Fin d, (χ * omega d ^ r.val + star χ * (omega d ^ r.val)⁻¹) • dftProj d U r := by
    have hsplit : signedHWObservable d χ k ℓ =
        χ • (∑ r : Fin d, (omega d ^ r.val) • dftProj d U r) +
          star χ • (∑ r : Fin d, (omega d ^ r.val)⁻¹ • dftProj d U r) := by
      rw [signedHWObservable_eq_signedDisplacementOp]
      exact congrArg₂ (· + ·)
        (congrArg (χ • ·) (unitary_decomp_dftProj d hU))
        (congrArg (star χ • ·) (conjTranspose_decomp_dftProj d hU hunit))
    rw [hsplit, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [smul_smul, smul_smul, ← add_smul]
  rw [hdecomp, spectrum_sum_smul_proj (sum_dftProj d U) (dftProj_mul_dftProj d hU)
    (dftProj_ne_zero d fun m hm1 hmd ↦ trace_signedDisplacementOp_pow_eq_zero d hgcd hm1 hmd)]
  ext z
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨r.val, r.isLt, hr⟩, fun ⟨r, hrlt, hr⟩ ↦ ⟨⟨r, hrlt⟩, hr⟩⟩

/-- Prime-dimension spectrum formula for signed Heisenberg-Weyl observables. -/
theorem spectrum_signedHWObservable_of_prime (d : ℕ) [Fact (Nat.Prime d)] (χ : ℂ) {k ℓ : ℤ}
    (h : ¬ ((d : ℤ) ∣ k ∧ (d : ℤ) ∣ ℓ)) :
    spectrum ℂ (signedHWObservable d χ k ℓ) =
      {z : ℂ | ∃ r < d, z = χ * omega d ^ r + star χ * (omega d ^ r)⁻¹} :=
  spectrum_signedHWObservable d χ (coprime_of_prime_not_dvd h)

/-- Sharp Proposition 3.4 and Corollary 3.2: any two signed Heisenberg-Weyl observables
$(-1)^{k\ell} Q_{k,\ell}$ whose index pairs are coprime to $d$ are isospectral. -/
theorem isIsospectral_signedHWObservable (d : ℕ) [NeZero d] (χ : ℂ) {k₁ ℓ₁ k₂ ℓ₂ : ℤ}
    (hgcd₁ : Nat.gcd (Nat.gcd k₁.natAbs ℓ₁.natAbs) d = 1)
    (hgcd₂ : Nat.gcd (Nat.gcd k₂.natAbs ℓ₂.natAbs) d = 1) :
    IsIsospectral (signedHWObservable d χ k₁ ℓ₁) (signedHWObservable d χ k₂ ℓ₂) := by
  rw [isIsospectral_iff, spectrum_signedHWObservable d χ hgcd₁,
    spectrum_signedHWObservable d χ hgcd₂]

/-- Prime-dimension Proposition 3.4 and Corollary 3.2: in prime dimension $d$, all traceless
signed Heisenberg-Weyl observables $(-1)^{k\ell} Q_{k,\ell}$ are isospectral. -/
theorem isIsospectral_signedHWObservable_of_prime (d : ℕ) [Fact (Nat.Prime d)] (χ : ℂ)
    {k₁ ℓ₁ k₂ ℓ₂ : ℤ}
    (h₁ : ¬ ((d : ℤ) ∣ k₁ ∧ (d : ℤ) ∣ ℓ₁))
    (h₂ : ¬ ((d : ℤ) ∣ k₂ ∧ (d : ℤ) ∣ ℓ₂)) :
    IsIsospectral (signedHWObservable d χ k₁ ℓ₁) (signedHWObservable d χ k₂ ℓ₂) :=
  isIsospectral_signedHWObservable d χ (coprime_of_prime_not_dvd h₁) (coprime_of_prime_not_dvd h₂)

/-! ### Proposition 3.5: Spectrum and isospectrality of cyclic ray sums -/

/-- Sharp Proposition 3.5 spectrum formula (Section 3.2, lines 454–462 of `arXiv:2506.05097v1`):
for $d \ge 2$, $\chi = (1 \pm i)/2$, and $\gcd(\gcd(|k|, |\ell|), d) = 1$, the ray sum
$\sum_{n=1}^{d-1} (-1)^{(nk)(n\ell)} Q_{nk,n\ell}$ equals $d P_0 - I$ and has exact spectrum
$\{-1, d - 1\}$. -/
theorem spectrum_sum_signedHWObservable (d : ℕ) [NeZero d] (hd : 2 ≤ d) {χ : ℂ}
    (hχ : IsHWPhase χ) {k ℓ : ℤ} (hgcd : Nat.gcd (Nat.gcd k.natAbs ℓ.natAbs) d = 1) :
    spectrum ℂ
      (∑ n ∈ Finset.Ico (1 : ℕ) d, signedHWObservable d χ ((n : ℤ) * k) ((n : ℤ) * ℓ)) =
      {-1, ((d : ℤ) - 1 : ℂ)} := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  set U := signedDisplacementOp d k ℓ
  have hU : U ^ d = 1 := signedDisplacementOp_pow_self d k ℓ
  have hunitR : U * Uᴴ = 1 := signedDisplacementOp_mul_conjTranspose d k ℓ
  have hunitL : Uᴴ * U = 1 := conjTranspose_mul_signedDisplacementOp d k ℓ
  have hterm : ∀ n ∈ Finset.Ico (1 : ℕ) d,
      signedHWObservable d χ ((n : ℤ) * k) ((n : ℤ) * ℓ) =
        χ • (U ^ n) + star χ • (U ^ (d - n)) := by
    intro n hn
    simp only [Finset.mem_Ico] at hn
    rw [signedHWObservable_eq_signedDisplacementOp, ← signedDisplacementOp_pow,
      Matrix.conjTranspose_pow]
    congr 2
    have hcomm : Commute Uᴴ U := by rw [Commute, SemiconjBy, hunitL, hunitR]
    have hmul1 : (Uᴴ ^ n) * (U ^ n) = 1 := by
      rw [← hcomm.mul_pow, hunitL, one_pow]
    have hmul2 : (U ^ n) * (U ^ (d - n)) = 1 := by
      rw [← pow_add, Nat.add_sub_of_le hn.2.le, hU]
    calc
      Uᴴ ^ n = (Uᴴ ^ n) * ((U ^ n) * (U ^ (d - n))) := by rw [hmul2, mul_one]
      _ = ((Uᴴ ^ n) * (U ^ n)) * (U ^ (d - n)) := by rw [mul_assoc]
      _ = U ^ (d - n) := by rw [hmul1, one_mul]
  have hrev :
      ∑ n ∈ Finset.Ico (1 : ℕ) d, U ^ (d - n) = ∑ n ∈ Finset.Ico (1 : ℕ) d, U ^ n := by
    refine Finset.sum_nbij' (fun n ↦ d - n) (fun n ↦ d - n) ?_ ?_ ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_Ico] at hn ⊢; omega
    · intro n hn; simp only [Finset.mem_Ico] at hn ⊢; omega
    · intro n hn; simp only [Finset.mem_Ico] at hn; omega
    · intro n hn; simp only [Finset.mem_Ico] at hn; omega
    · intro _ _; rfl
  have hsum_eq :
      ∑ n ∈ Finset.Ico (1 : ℕ) d, signedHWObservable d χ ((n : ℤ) * k) ((n : ℤ) * ℓ) =
        ∑ n ∈ Finset.Ico (1 : ℕ) d, U ^ n := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.smul_sum,
      ← Finset.smul_sum, hrev, ← add_smul, hχ.add_star, one_smul]
  have hrange_split :
      ∑ m ∈ Finset.range d, U ^ m = 1 + ∑ n ∈ Finset.Ico (1 : ℕ) d, U ^ n := by
    have hins : insert (0 : ℕ) (Finset.Ico (1 : ℕ) d) = Finset.range d := by
      ext m; simp only [Finset.mem_insert, Finset.mem_Ico, Finset.mem_range]; omega
    rw [← hins, Finset.sum_insert (by simp), pow_zero]
  let r0 : Fin d := ⟨0, by omega⟩
  let r1 : Fin d := ⟨1, by omega⟩
  have hP0 : (d : ℂ) • dftProj d U r0 = ∑ m ∈ Finset.range d, U ^ m := by
    simp only [dftProj, r0, Nat.cast_zero, mul_zero, neg_zero, zpow_zero, one_smul,
      smul_smul, mul_inv_cancel₀ hd_ne]
  let μ : Fin d → ℂ := fun r ↦ if r.val = 0 then ((d : ℤ) - 1 : ℂ) else -1
  have hproj_decomp :
      ∑ n ∈ Finset.Ico (1 : ℕ) d, U ^ n = ∑ r : Fin d, μ r • dftProj d U r := by
    have hrhs :
        ∑ r : Fin d, μ r • dftProj d U r =
          (d : ℂ) • dftProj d U r0 - ∑ r : Fin d, dftProj d U r := by
      have hsplit : ∀ r : Fin d,
          μ r • dftProj d U r =
            (if r = r0 then (d : ℂ) • dftProj d U r0 else 0) - dftProj d U r := by
        intro r
        by_cases hr : r = r0
        · subst hr
          simp only [μ, r0, ↓reduceIte, Int.cast_natCast, sub_smul, one_smul]
        · have hval : r.val ≠ 0 := fun hv ↦ hr (Fin.ext hv)
          simp only [μ, hval, hr, ↓reduceIte, neg_one_smul, zero_sub]
      simp_rw [hsplit, Finset.sum_sub_distrib]
      simp
    rw [hrhs, hP0, sum_dftProj d U, hrange_split, add_sub_cancel_left]
  rw [hsum_eq, hproj_decomp, spectrum_sum_smul_proj (sum_dftProj d U) (dftProj_mul_dftProj d hU)
    (dftProj_ne_zero d fun m hm1 hmd ↦ trace_signedDisplacementOp_pow_eq_zero d hgcd hm1 hmd)]
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨r, rfl⟩
    by_cases hr : r.val = 0
    · exact Or.inr (by simp only [μ, hr, ↓reduceIte])
    · exact Or.inl (by simp only [μ, hr, ↓reduceIte])
  · rintro (rfl | rfl)
    · exact ⟨r1, by simp only [μ, r1]; norm_num⟩
    · exact ⟨r0, by simp only [μ, r0, ↓reduceIte]⟩

/-- Prime-dimension specialization of Proposition 3.5 spectrum formula. -/
theorem spectrum_sum_signedHWObservable_of_prime (d : ℕ) [Fact (Nat.Prime d)] {χ : ℂ}
    (hχ : IsHWPhase χ) {k ℓ : ℤ} (h : ¬ ((d : ℤ) ∣ k ∧ (d : ℤ) ∣ ℓ)) :
    spectrum ℂ
      (∑ n ∈ Finset.Ico (1 : ℕ) d, signedHWObservable d χ ((n : ℤ) * k) ((n : ℤ) * ℓ)) =
      {-1, ((d : ℤ) - 1 : ℂ)} :=
  spectrum_sum_signedHWObservable d (Fact.out : Nat.Prime d).two_le hχ (coprime_of_prime_not_dvd h)

/-- Sharp Proposition 3.5 isospectrality: for $d \ge 2$ and $\chi = (1 \pm i)/2$, all ray sums
$\sum_{n=1}^{d-1} (-1)^{(nk)(n\ell)} Q_{nk,n\ell}$ with $\gcd(\gcd(|k|, |\ell|), d) = 1$ are
isospectral. -/
theorem isIsospectral_sum_signedHWObservable (d : ℕ) [NeZero d] (hd : 2 ≤ d) {χ : ℂ}
    (hχ : IsHWPhase χ) {k₁ ℓ₁ k₂ ℓ₂ : ℤ}
    (hgcd₁ : Nat.gcd (Nat.gcd k₁.natAbs ℓ₁.natAbs) d = 1)
    (hgcd₂ : Nat.gcd (Nat.gcd k₂.natAbs ℓ₂.natAbs) d = 1) :
    IsIsospectral
      (∑ n ∈ Finset.Ico (1 : ℕ) d, signedHWObservable d χ ((n : ℤ) * k₁) ((n : ℤ) * ℓ₁))
      (∑ n ∈ Finset.Ico (1 : ℕ) d, signedHWObservable d χ ((n : ℤ) * k₂) ((n : ℤ) * ℓ₂)) := by
  rw [isIsospectral_iff, spectrum_sum_signedHWObservable d hd hχ hgcd₁,
    spectrum_sum_signedHWObservable d hd hχ hgcd₂]

/-- Prime-dimension Proposition 3.5 isospectrality: for prime $d$, all non-trivial ray sums
$\sum_{n=1}^{d-1} (-1)^{(nk)(n\ell)} Q_{nk,n\ell}$ are isospectral. -/
theorem isIsospectral_sum_signedHWObservable_of_prime (d : ℕ) [Fact (Nat.Prime d)] {χ : ℂ}
    (hχ : IsHWPhase χ) {k₁ ℓ₁ k₂ ℓ₂ : ℤ}
    (h₁ : ¬ ((d : ℤ) ∣ k₁ ∧ (d : ℤ) ∣ ℓ₁))
    (h₂ : ¬ ((d : ℤ) ∣ k₂ ∧ (d : ℤ) ∣ ℓ₂)) :
    IsIsospectral
      (∑ n ∈ Finset.Ico (1 : ℕ) d, signedHWObservable d χ ((n : ℤ) * k₁) ((n : ℤ) * ℓ₁))
      (∑ n ∈ Finset.Ico (1 : ℕ) d, signedHWObservable d χ ((n : ℤ) * k₂) ((n : ℤ) * ℓ₂)) :=
  isIsospectral_sum_signedHWObservable d (Fact.out : Nat.Prime d).two_le hχ
    (coprime_of_prime_not_dvd h₁) (coprime_of_prime_not_dvd h₂)

/-- When $k\ell$ is even, the literal Proposition 3.5 sum
$\sum_{n=1}^{d-1} (-1)^{k\ell} Q_{nk,n\ell}$ coincides term-by-term with the signed ray sum and
has spectrum $\{-1, d - 1\}$. -/
theorem spectrum_sum_literal_hwObservable_of_even (d : ℕ) [NeZero d] (hd : 2 ≤ d) {χ : ℂ}
    (hχ : IsHWPhase χ) {k ℓ : ℤ} (hev : Even (k * ℓ))
    (hgcd : Nat.gcd (Nat.gcd k.natAbs ℓ.natAbs) d = 1) :
    spectrum ℂ
      (∑ n ∈ Finset.Ico (1 : ℕ) d,
        (-1 : ℂ) ^ (k * ℓ) • hwObservable d χ ((n : ℤ) * k) ((n : ℤ) * ℓ)) =
      {-1, ((d : ℤ) - 1 : ℂ)} := by
  have h2 : (-1 : ℂ) ^ (2 : ℤ) = 1 := by norm_num
  have heq :
      (∑ n ∈ Finset.Ico (1 : ℕ) d,
          (-1 : ℂ) ^ (k * ℓ) • hwObservable d χ ((n : ℤ) * k) ((n : ℤ) * ℓ)) =
        ∑ n ∈ Finset.Ico (1 : ℕ) d, signedHWObservable d χ ((n : ℤ) * k) ((n : ℤ) * ℓ) := by
    rcases hev with ⟨m, hm⟩
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [signedHWObservable_def]
    congr 1
    have h1 : k * ℓ = 2 * m := by linarith
    have hn : ((n : ℤ) * k) * ((n : ℤ) * ℓ) = 2 * ((n : ℤ) ^ 2 * m) := by
      calc
        ((n : ℤ) * k) * ((n : ℤ) * ℓ) = (n : ℤ) ^ 2 * (k * ℓ) := by ring
        _ = 2 * ((n : ℤ) ^ 2 * m) := by rw [h1]; ring
    rw [h1, hn, zpow_mul, zpow_mul, h2, one_zpow, one_zpow]
  rw [heq, spectrum_sum_signedHWObservable d hd hχ hgcd]

/-- Literal Proposition 3.5 isospectrality in the even-$k\ell$ regime: any two literal ray sums
$\sum_{n=1}^{d-1} (-1)^{k_i \ell_i} Q_{n k_i, n \ell_i}$ with even products $k_i \ell_i$ and
indices coprime to $d$ ($d \ge 2$) are isospectral. -/
theorem isIsospectral_sum_literal_hwObservable_of_even (d : ℕ) [NeZero d] (hd : 2 ≤ d) {χ : ℂ}
    (hχ : IsHWPhase χ) {k₁ ℓ₁ k₂ ℓ₂ : ℤ}
    (hev₁ : Even (k₁ * ℓ₁)) (hev₂ : Even (k₂ * ℓ₂))
    (hgcd₁ : Nat.gcd (Nat.gcd k₁.natAbs ℓ₁.natAbs) d = 1)
    (hgcd₂ : Nat.gcd (Nat.gcd k₂.natAbs ℓ₂.natAbs) d = 1) :
    IsIsospectral
      (∑ n ∈ Finset.Ico (1 : ℕ) d,
        (-1 : ℂ) ^ (k₁ * ℓ₁) • hwObservable d χ ((n : ℤ) * k₁) ((n : ℤ) * ℓ₁))
      (∑ n ∈ Finset.Ico (1 : ℕ) d,
        (-1 : ℂ) ^ (k₂ * ℓ₂) • hwObservable d χ ((n : ℤ) * k₂) ((n : ℤ) * ℓ₂)) := by
  rw [isIsospectral_iff, spectrum_sum_literal_hwObservable_of_even d hd hχ hev₁ hgcd₁,
    spectrum_sum_literal_hwObservable_of_even d hd hχ hev₂ hgcd₂]

/-! ### Compiling counterexamples for Section 3.2 errata -/

private lemma notMem_spectrum_of_sq_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A ^ 2 = 1) {μ : ℂ} (hμ : μ ^ 2 ≠ 1) :
    μ ∉ spectrum ℂ A := by
  rw [spectrum.mem_iff]
  intro hnotUnit
  apply hnotUnit
  have hne : μ ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hμ
  have hAA : A * A = 1 := by rwa [← sq]
  let B : Matrix n n ℂ := (μ ^ 2 - 1)⁻¹ • (μ • 1 + A)
  have hcomm : Commute (algebraMap ℂ (Matrix n n ℂ) μ - A) B := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact ((Commute.one_left _).smul_left μ |>.sub_left
      ((Commute.one_right A).smul_right μ |>.add_right (Commute.refl A))).smul_right _
  have h1 : (algebraMap ℂ (Matrix n n ℂ) μ - A) * B = 1 := by
    rw [Algebra.algebraMap_eq_smul_one]
    have hmul : (μ • (1 : Matrix n n ℂ) - A) * (μ • 1 + A) = (μ ^ 2 - 1) • 1 := by
      simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hAA]
      ext i j; simp [sq]; ring
    simp only [B, mul_smul_comm, hmul, smul_smul, inv_mul_cancel₀ hne, one_smul]
  exact ⟨⟨algebraMap ℂ (Matrix n n ℂ) μ - A, B, h1, hcomm.eq.symm.trans h1⟩, rfl⟩

/-- Counterexample for Corollary 3.1 on composite dimension $d = 4$:
$(-1)^{2 \cdot 0} D_{2,0}$ on $\mathbb{C}^4$ is traceless (`(2, 0) ≢ (0, 0) [MOD 4]`), yet
$\omega_4 \notin \sigma((-1)^{2 \cdot 0} D_{2,0})$, so it is not isospectral to
$(-1)^{1 \cdot 0} D_{1,0}$. -/
theorem counterexample_cor31_composite_fin_four :
    (signedDisplacementOp 4 2 0).trace = 0 ∧
      omega 4 ^ (1 : ℕ) ∉ spectrum ℂ (signedDisplacementOp 4 2 0) ∧
      ¬ IsIsospectral (signedDisplacementOp 4 1 0) (signedDisplacementOp 4 2 0) := by
  have htr : (signedDisplacementOp 4 2 0).trace = 0 :=
    trace_signedDisplacementOp_of_not_dvd 4 (by omega)
  have hsq : signedDisplacementOp 4 2 0 ^ 2 = 1 := by
    rw [signedDisplacementOp_pow, signedDisplacementOp_def, displacementOp_def]
    have hP : (phaseUnitary 4 ^ ((2 : ℕ) * (2 : ℤ)) : Matrix.unitaryGroup (Fin 4) ℂ) = 1 := by
      simp
    have hS : (shiftUnitary 4 ^ ((2 : ℕ) * (0 : ℤ)) : Matrix.unitaryGroup (Fin 4) ℂ) = 1 := by
      simp
    rw [hP, hS, OneMemClass.coe_one, mul_one]
    norm_num
  have hom_sq : (omega 4 ^ (1 : ℕ)) ^ 2 ≠ 1 := by
    rw [pow_one, ← zpow_natCast]
    exact omega_zpow_ne_one_of_not_dvd 4 (a := 2) (by omega)
  have hnotMem : omega 4 ^ (1 : ℕ) ∉ spectrum ℂ (signedDisplacementOp 4 2 0) :=
    notMem_spectrum_of_sq_eq_one hsq hom_sq
  have hMem10 : omega 4 ^ (1 : ℕ) ∈ spectrum ℂ (signedDisplacementOp 4 1 0) := by
    rw [spectrum_signedDisplacementOp 4 (by decide)]
    exact ⟨1, by omega, rfl⟩
  refine ⟨htr, hnotMem, fun hiso ↦ hnotMem ((isIsospectral_iff.mp hiso) ▸ hMem10)⟩

/-- Counterexample for Proposition 3.4 and Corollary 3.2 on composite dimension $d = 6$:
both $(-1)^{1 \cdot 0} Q_{1,0}$ and $(-1)^{3 \cdot 0} Q_{3,0}$ are traceless on $\mathbb{C}^6$,
yet they are not isospectral. -/
theorem counterexample_prop34_composite_fin_six :
    (signedHWObservable 6 hwPhasePlus 1 0).trace = 0 ∧
      (signedHWObservable 6 hwPhasePlus 3 0).trace = 0 ∧
      ¬ IsIsospectral (signedHWObservable 6 hwPhasePlus 1 0)
          (signedHWObservable 6 hwPhasePlus 3 0) := by
  have htr1 : (signedHWObservable 6 hwPhasePlus 1 0).trace = 0 :=
    trace_signedHWObservable_of_not_dvd 6 hwPhasePlus (by omega)
  have htr3 : (signedHWObservable 6 hwPhasePlus 3 0).trace = 0 :=
    trace_signedHWObservable_of_not_dvd 6 hwPhasePlus (by omega)
  have hB_sq : signedHWObservable 6 hwPhasePlus 3 0 ^ 2 = 1 := by
    have hB_eq : signedHWObservable 6 hwPhasePlus 3 0 = hwObservable 6 hwPhasePlus 3 0 := by
      simp [signedHWObservable_def]
    rw [hB_eq]
    have hadd := hwObservable_sq_add_neg_sq 6 isHWPhase_hwPhasePlus 3 0
    have hcongr :
        hwObservable 6 hwPhasePlus (-3) (-0) ^ 2 = hwObservable 6 hwPhasePlus 3 0 ^ 2 :=
      hwObservable_sq_congr 6 hwPhasePlus ⟨-1, by omega⟩ ⟨0, by omega⟩
    rw [hcongr, ← two_smul ℂ] at hadd
    simpa [smul_smul] using congrArg ((2 : ℂ)⁻¹ • ·) hadd
  set μ : ℂ := hwPhasePlus * omega 6 ^ (1 : ℕ) + star hwPhasePlus * (omega 6 ^ (1 : ℕ))⁻¹
  have hMem : μ ∈ spectrum ℂ (signedHWObservable 6 hwPhasePlus 1 0) := by
    rw [spectrum_signedHWObservable 6 hwPhasePlus (by decide)]
    exact ⟨1, by omega, rfl⟩
  have hμ_sq : μ ^ 2 ≠ 1 := by
    intro hsq1
    have hsum_sq : hwPhasePlus ^ 2 + star hwPhasePlus ^ 2 = 0 :=
      isHWPhase_hwPhasePlus.sq_add_star_sq
    have hstar_sq : star hwPhasePlus ^ 2 = -hwPhasePlus ^ 2 := eq_neg_of_add_eq_zero_right hsum_sq
    have hmul : hwPhasePlus * star hwPhasePlus = (1 / 2 : ℂ) := isHWPhase_hwPhasePlus.mul_star
    have hχ_ne : hwPhasePlus ^ 2 ≠ 0 := by
      refine pow_ne_zero 2 fun h0 ↦ ?_
      rw [h0, zero_mul] at hmul
      norm_num at hmul
    have hom0 : omega 6 ≠ 0 := omega_ne_zero 6
    have hexpand : μ ^ 2 - 1 =
        hwPhasePlus ^ 2 * (omega 6)⁻¹ ^ 2 * (omega 6 ^ (4 : ℤ) - 1) := by
      simp only [μ, pow_one, zpow_ofNat]
      calc
        (hwPhasePlus * omega 6 + star hwPhasePlus * (omega 6)⁻¹) ^ 2 - 1 =
            hwPhasePlus ^ 2 * omega 6 ^ 2 + star hwPhasePlus ^ 2 * (omega 6)⁻¹ ^ 2 +
              2 * (hwPhasePlus * star hwPhasePlus) * (omega 6 * (omega 6)⁻¹) - 1 := by ring
        _ = hwPhasePlus ^ 2 * omega 6 ^ 2 + (-hwPhasePlus ^ 2) * (omega 6)⁻¹ ^ 2 +
              2 * (1 / 2 : ℂ) * 1 - 1 := by rw [hstar_sq, hmul, mul_inv_cancel₀ hom0]
        _ = hwPhasePlus ^ 2 * (omega 6)⁻¹ ^ 2 * (omega 6 ^ 4 - 1) := by field_simp [hom0]; ring
    have hzero : hwPhasePlus ^ 2 * (omega 6)⁻¹ ^ 2 * (omega 6 ^ (4 : ℤ) - 1) = 0 := by
      rw [← hexpand, hsq1, sub_self]
    have hinv2 : (omega 6)⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero hom0)
    have hom4_sub : omega 6 ^ (4 : ℤ) - 1 = 0 :=
      (mul_eq_zero.mp hzero).resolve_left (mul_ne_zero hχ_ne hinv2)
    exact omega_zpow_ne_one_of_not_dvd 6 (a := 4) (by omega) (sub_eq_zero.mp hom4_sub)
  have hnotMem : μ ∉ spectrum ℂ (signedHWObservable 6 hwPhasePlus 3 0) :=
    notMem_spectrum_of_sq_eq_one hB_sq hμ_sq
  exact ⟨htr1, htr3, fun hiso ↦ hnotMem ((isIsospectral_iff.mp hiso) ▸ hMem)⟩

/-- Counterexample for the literal sign placement in Proposition 3.5 on prime dimension $d = 3$:
comparing $(k, \ell) = (1, 0)$ and $(k, \ell) = (1, 1)$ (both non-congruent to $(0, 0) \pmod{3}$),
the literal sums $\sum_{n=1}^{2} (-1)^{k\ell} Q_{nk,n\ell}$ are not isospectral because $2$ lies in
the spectrum for $(1, 0)$ ($k\ell$ even) but not for $(1, 1)$ ($k\ell$ odd). -/
theorem counterexample_prop35_prime_fin_three :
    let S₁₀ := ∑ n ∈ Finset.Ico (1 : ℕ) 3,
      (-1 : ℂ) ^ ((1 : ℤ) * 0) • hwObservable 3 hwPhasePlus ((n : ℤ) * 1) ((n : ℤ) * 0)
    let S₁₁ := ∑ n ∈ Finset.Ico (1 : ℕ) 3,
      (-1 : ℂ) ^ ((1 : ℤ) * 1) • hwObservable 3 hwPhasePlus ((n : ℤ) * 1) ((n : ℤ) * 1)
    (2 : ℂ) ∈ spectrum ℂ S₁₀ ∧ (2 : ℂ) ∉ spectrum ℂ S₁₁ ∧ ¬ IsIsospectral S₁₀ S₁₁ := by
  intro S₁₀ S₁₁
  have hMem : (2 : ℂ) ∈ spectrum ℂ S₁₀ := by
    have hspec := spectrum_sum_literal_hwObservable_of_even 3 (by omega) isHWPhase_hwPhasePlus
      (k := 1) (ℓ := 0) ⟨0, by omega⟩ (by decide)
    change spectrum ℂ S₁₀ = _ at hspec
    rw [hspec]; norm_num
  set U := signedDisplacementOp 3 1 1
  set V := U * U
  set c : ℂ := hwPhasePlus - star hwPhasePlus
  have hc_sq : c * c = -1 := by
    have hsum_sq := isHWPhase_hwPhasePlus.sq_add_star_sq
    have hmul := isHWPhase_hwPhasePlus.mul_star
    calc
      c * c = (hwPhasePlus ^ 2 + star hwPhasePlus ^ 2) - 2 * (hwPhasePlus * star hwPhasePlus) := by
        simp only [c]; ring
      _ = 0 - 2 * (1 / 2 : ℂ) := by rw [hsum_sq, hmul]
      _ = -1 := by norm_num
  have hU3 : U ^ 3 = 1 := signedDisplacementOp_pow_self 3 1 1
  have hUV : U * V = 1 := by simpa [V, pow_succ, pow_zero, one_mul, mul_assoc] using hU3
  have hVU : V * U = 1 := by simpa [V, pow_succ, pow_zero, one_mul, mul_assoc] using hU3
  have hVV : V * V = U := by
    calc
      V * V = (U * V) * U := by simp [V, mul_assoc]
      _ = U := by rw [hUV, one_mul]
  have hunitL : Uᴴ * U = 1 := conjTranspose_mul_signedDisplacementOp 3 1 1
  have hUdag : Uᴴ = V := by
    calc
      Uᴴ = Uᴴ * (U * V) := by rw [hUV, mul_one]
      _ = (Uᴴ * U) * V := by rw [mul_assoc]
      _ = V := by rw [hunitL, one_mul]
  have hS11_eq : S₁₁ = c • (U - V) := by
    have hIco : Finset.Ico (1 : ℕ) 3 = {1, 2} := by decide
    have h1 : (-1 : ℂ) ^ ((1 : ℤ) * 1) •
        hwObservable 3 hwPhasePlus (((1 : ℕ) : ℤ) * 1) (((1 : ℕ) : ℤ) * 1) =
        hwPhasePlus • U + star hwPhasePlus • V := by
      have heq := signedHWObservable_eq_signedDisplacementOp 3 hwPhasePlus 1 1
      rw [signedHWObservable_def] at heq
      simpa [U, hUdag] using heq
    have h2 : (-1 : ℂ) ^ ((1 : ℤ) * 1) •
        hwObservable 3 hwPhasePlus (((2 : ℕ) : ℤ) * 1) (((2 : ℕ) : ℤ) * 1) =
        -(hwPhasePlus • V + star hwPhasePlus • U) := by
      have heq := signedHWObservable_eq_signedDisplacementOp 3 hwPhasePlus
        (((2 : ℕ) : ℤ) * 1) (((2 : ℕ) : ℤ) * 1)
      rw [← signedDisplacementOp_pow 3 1 1 2, Matrix.conjTranspose_pow, hUdag] at heq
      change signedHWObservable 3 hwPhasePlus (((2 : ℕ) : ℤ) * 1) (((2 : ℕ) : ℤ) * 1) =
        hwPhasePlus • (U ^ 2) + star hwPhasePlus • (V ^ 2) at heq
      rw [sq U, sq V, hVV, signedHWObservable_def] at heq
      have hsign : (-1 : ℂ) ^ ((((2 : ℕ) : ℤ) * 1) * (((2 : ℕ) : ℤ) * 1)) = 1 := by norm_num
      have hsign1 : (-1 : ℂ) ^ ((1 : ℤ) * 1) = -1 := by norm_num
      rw [hsign, one_smul] at heq
      rw [hsign1, neg_one_smul, heq]
    simp only [S₁₁, hIco, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
      Finset.sum_singleton]
    rw [h1, h2]
    ext i j
    simp only [c, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.sub_apply,
      smul_eq_mul]
    ring
  have hS11_sq : S₁₁ * S₁₁ = (2 : ℂ) • 1 - (U + V) := by
    have hUV2 : (U - V) * (U - V) = U + V - (2 : ℂ) • 1 := by
      simp only [sub_mul, mul_sub, hUV, hVU, hVV]
      ext i j; simp [V]; ring
    rw [hS11_eq, smul_mul_smul, hc_sq, hUV2, neg_one_smul, neg_sub]
  have hS11_cube : S₁₁ * (S₁₁ * S₁₁) = (3 : ℂ) • S₁₁ := by
    have hUV_prod : (U - V) * (U + V) = -(U - V) := by
      simp only [sub_mul, mul_add, hUV, hVU, hVV]
      ext i j; simp [V]
    rw [hS11_sq, mul_sub, mul_smul_comm, mul_one]
    have hprod : S₁₁ * (U + V) = -S₁₁ := by
      rw [hS11_eq, smul_mul_assoc, hUV_prod, smul_neg]
    rw [hprod, sub_neg_eq_add]
    ext i j; simp; ring
  have hnotMem : (2 : ℂ) ∉ spectrum ℂ S₁₁ := by
    rw [spectrum.mem_iff]
    intro hnotUnit
    apply hnotUnit
    let B : Matrix (Fin 3) (Fin 3) ℂ := (1 / 2 : ℂ) • (1 + (2 : ℂ) • S₁₁ + S₁₁ * S₁₁)
    have hcomm : Commute (algebraMap ℂ (Matrix (Fin 3) (Fin 3) ℂ) 2 - S₁₁) B := by
      rw [Algebra.algebraMap_eq_smul_one]
      have hc1 : Commute S₁₁ (1 + (2 : ℂ) • S₁₁ + S₁₁ * S₁₁) :=
        ((Commute.one_right S₁₁).add_right ((Commute.refl S₁₁).smul_right 2)).add_right
          ((Commute.refl S₁₁).mul_right (Commute.refl S₁₁))
      exact ((Commute.one_left _).smul_left (2 : ℂ) |>.sub_left hc1).smul_right _
    have h1 : (algebraMap ℂ (Matrix (Fin 3) (Fin 3) ℂ) 2 - S₁₁) * B = 1 := by
      rw [Algebra.algebraMap_eq_smul_one]
      have hmul :
          ((2 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - S₁₁) *
            (1 + (2 : ℂ) • S₁₁ + S₁₁ * S₁₁) = (2 : ℂ) • 1 := by
        simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hS11_cube]
        ext i j; simp; ring
      simp only [B, mul_smul_comm, hmul, smul_smul]
      norm_num
    exact ⟨⟨algebraMap ℂ (Matrix (Fin 3) (Fin 3) ℂ) 2 - S₁₁, B, h1, hcomm.eq.symm.trans h1⟩, rfl⟩
  exact ⟨hMem, hnotMem, fun hiso ↦ hnotMem ((isIsospectral_iff.mp hiso) ▸ hMem)⟩

end Papers.arxiv_2506_05097
