module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alice C. Quillen, Nathan Skerrett,
Damian R. Sowinski, and Abobakar Sediq Miakhel, "Notions of Adiabatic Drift in the Quantized
Harper model", arXiv:2507.11696v2, https://arxiv.org/abs/2507.11696.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2507_11696/README.md.
-/

public import Papers.arxiv_2507_11696.Classical
public import Papers.arxiv_2507_11696.Derivatives
public import Papers.arxiv_2507_11696.Degeneracy
public import Papers.arxiv_2507_11696.Determinants

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Trigonometric
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Source Discrepancy Counterexamples and Joint Intended-Domain Witnesses

This module provides self-contained, genuine-carrier counterexamples in the physical parameter
regime (`N > 3`, `a = 1 > 0` or `a = 2 > 0`, `0 < |ε| ≤ 1` with `ε = 1 / 2`) for each compiled
source discrepancy documented in `Papers/arxiv_2507_11696/README.md` (`## Formalization Notes`),
alongside joint non-vacuity witnesses verifying that all hypotheses and conclusions of the
spectral, derivative, symmetry, determinant, generalized-potential, and Mathieu-rescaling theorems
hold simultaneously on concrete operators and wavefunctions in Quillen, Skerrett, Sowinski, and
Miakhel (`arXiv:2507.11696v2`, `Qdrift_v03.tex`). All proofs use only standard Lean axioms.

## Main declarations

- `conjTranspose_qftMatrix_mul_harperOp_mul_qftMatrix_diag_apply`,
  `errata_fourier_diag_cofs_k_counterexample`: exact diagonal evaluation of
  `Q_FT† * ĥ(a, b, ε) * Q_FT` for `N ≥ 3` and `N = 4` counterexample distinguishing
  `a cos(2π k / N - b)` from `a cos((2π k - b) / N)`.
- `errata_clockOp_conj_sinShiftedMomentumOp_counterexample`,
  `harperTracePoly_four_half`, `charpoly_two_smul_harperOp_four_pi_div_four_half`,
  `eigenvaluesInc_harperOp_four_pi_div_four_half`,
  `sinShiftedMomentumOp_neg_pi_div_four_eq_cosShiftedMomentumOp`,
  `errata_inner_sin_add_pi_div_ne_zero_counterexample`: `N = 4` counterexamples for clock
  conjugation of `sin(p̂ - b)` and non-vanishing expectation of `sin(p̂ + π / N)` on simple
  eigenstates at `b = π / N` whose eigenvalue derivative vanishes.
- `shiftOp_pow_half_mul_clockOp_pow_half_unreversed_of_mod_four_eq_two`,
  `shiftOp_pow_half_mul_clockOp_pow_half_unreversed_of_dvd_four`,
  `errata_even_unreversed_inverse_counterexample`: exact sign dichotomy modulo `4` for
  unreversed `(X̂^{N/2} Ẑ^{N/2}) ĥ(a, b, ε) X̂^{-N/2} Ẑ^{-N/2}` and `N = 6` counterexample.
- `errata_odd_pos_half_conjugation_counterexample`: `N = 5` counterexample distinguishing
  `Ẑ^k ĥ(a, b, ε) Ẑ^{-k} = -ĥ(a, b - π / N, -ε)` from `-ĥ(a, b + π / N, -ε)` at
  `k = (N - 1) / 2`.
- `errata_matA_zpow_two_mul_sub_one_counterexample`: counterexample at `k = 1` distinguishing
  `matA ^ (2 * k - 1) = (-1)^(k - 1) • matA` from `(-1)^k • matA`.
- `errata_circulatingHalfProbGap_ne_landauZenerHalfProbGap`: counterexample at `N = 4` showing
  that displayed `eqn:de_min_half` omits a factor of `2` under the square root upon
  substituting `eqn:alpha` into `eqn:phalf`.
- `errata_quantumAdiabaticParam_not_tendsto_zero`,
  `mathieuEnergyScale_ne_paper_of_ne`, `errata_mathieuEnergyScale_ne_paper`,
  `pendulumWellSpacingRatio_ne_paper`, `errata_pendulumWellSpacingRatio_ne_paper`:
  counterexamples for the semi-classical limit statement `γ_{Q,ad} → 0` (`Qdrift_v03.tex`,
  Section 3, `L931`) and the Appendix C Mathieu energy-rescaling and harmonic-well spacing
  discrepancies (`eqn:scale_E`, `eqn:limit`).
- `intended_domain_odd_five_joint_witness`, `intended_domain_even_six_joint_witness`,
  `intended_domain_four_pi_div_four_deriv_witness`,
  `intended_domain_genHarperOp_two_harmonic_witness`,
  `intended_domain_mathieu_rescaling_witness`: joint intended-domain witnesses across
  odd `N = 5`, even `N = 6` (`N % 4 = 2`), `N = 4` at `b = π / 4`, a two-harmonic
  polynomial potential `cos φ̂ + (1 / 4) cos(2 φ̂)`, and the Appendix C quantum-pendulum to
  Mathieu rescaling at `N = 4`, `a = 2`, `ε = 1 / 2` with a `2π`-periodic wavefunction.

## Source correspondence

- Section 3: semi-classical limit `γ_{Q,ad} → 0` vs `γ_{Q,ad}⁻¹ → 0` (`Qdrift_v03.tex:931`).
- Appendix A.1 (`ap:defs`): `eqn:cofs_k`.
- Appendix A.3 (`ap:derivs`): `eqn:Zsin`, `eqn:bbb1`, `eqn:bbb2`.
- Appendix A.4 (`ap:even`): `th:even`.
- Appendix A.5: odd-dimension clock-power conjugation.
- Appendix A.6 (`ap:degen`), Appendix A.7 (`ap:other`), Appendix A.8 (`ap:det`: `eqn:ABs`),
  and Appendix B (`ap:LZ`: `eqn:de_min_half`).
- Appendix C (`ap:mathieu`): `eqn:qdon`, `eqn:scale_q`, `eqn:scale_E`, `eqn:C6`, `eqn:limit`.

## Source notes

See `Papers/arxiv_2507_11696/README.md` (`## Formalization Notes`) for full mathematical context
on the documented discrepancies and repairs.
-/

public section

namespace Papers.arxiv_2507_11696

open scoped BigOperators Matrix InnerProductSpace Polynomial

/-! ### Item 1: Fourier-Basis Diagonal Entries of `ĥ(a, b, ε)` -/

/-- For `N ≥ 3`, the `(k, k)` diagonal entry of the Fourier-transformed Harper operator
`Q_FT† * ĥ(a, b, ε) * Q_FT` equals `a * cos(2π k / N - b)`. -/
theorem conjTranspose_qftMatrix_mul_harperOp_mul_qftMatrix_diag_apply
    {N : ℕ} (hN : 3 ≤ N) (a b ε : ℝ) (k : Fin N) :
    ((qftMatrix N)ᴴ * harperOp N a b ε * qftMatrix N) k k =
      ((a * Real.cos (2 * Real.pi * (k : ℝ) / N - b) : ℝ) : ℂ) := by
  have : NeZero N := ⟨by omega⟩
  rw [conjTranspose_qftMatrix_mul_harperOp_mul_qftMatrix, periodicTridiag_apply_of_three_le hN]
  simp

/-- Counterexample in the physical regime (`N = 4 > 3`, `a = 1`, `b = π`, `ε = 1 / 2`,
`k = 0`): the `(0, 0)` entry of `Q_FT† * ĥ(4, 1, π, 1 / 2) * Q_FT` equals `-1`
(`1 * cos(0 - π)`), which differs from `1 * cos((0 - π) / 4) = √2 / 2`. -/
theorem errata_fourier_diag_cofs_k_counterexample :
    ((qftMatrix 4)ᴴ * harperOp 4 1 Real.pi (1 / 2) * qftMatrix 4) 0 0 = -1 ∧
      ((qftMatrix 4)ᴴ * harperOp 4 1 Real.pi (1 / 2) * qftMatrix 4) 0 0 ≠
        ((1 * Real.cos ((2 * Real.pi * (0 : ℝ) - Real.pi) / 4) : ℝ) : ℂ) := by
  have hval : ((qftMatrix 4)ᴴ * harperOp 4 1 Real.pi (1 / 2) * qftMatrix 4) 0 0 = -1 := by
    rw [conjTranspose_qftMatrix_mul_harperOp_mul_qftMatrix_diag_apply (by omega : 3 ≤ 4)]
    simp only [Fin.val_zero, CharP.cast_eq_zero, mul_zero, zero_div, zero_sub, Real.cos_neg,
      Real.cos_pi, mul_neg, mul_one, Complex.ofReal_neg, Complex.ofReal_one]
  refine ⟨hval, ?_⟩
  rw [hval]
  intro heq
  have hre := congrArg Complex.re heq
  have harg : (2 * Real.pi * (0 : ℝ) - Real.pi) / 4 = -(Real.pi / 4) := by ring
  rw [Complex.neg_re, Complex.one_re, Complex.ofReal_re, harg, Real.cos_neg,
    Real.cos_pi_div_four, one_mul] at hre
  have hpos : 0 < Real.sqrt 2 / 2 := by positivity
  linarith

/-! ### Item 2: Clock Conjugation of `sin(p̂ - b)` and Half-Step Expectation at `b = π / N` -/

/-- Counterexample at `N = 4 > 3`, `b = 0`: conjugating `sin p̂ = sinShiftedMomentumOp 4 0` by
`Ẑ` gives `sin(p̂ - π / 2)` rather than `sin(p̂ + π / 2) = sinShiftedMomentumOp 4 (-2π / 4)`. -/
theorem errata_clockOp_conj_sinShiftedMomentumOp_counterexample :
    clockOp 4 * sinShiftedMomentumOp 4 0 * (clockOp 4)ᴴ ≠
      sinShiftedMomentumOp 4 (-(2 * Real.pi / 4)) := by
  rw [clockOp_mul_sinShiftedMomentumOp_mul_conjTranspose]
  intro heq
  have h10 := congrFun (congrFun heq 1) 0
  have ha1 : (0 : ℝ) + 2 * Real.pi / (4 : ℕ) = Real.pi / 2 := by push_cast; ring
  have ha2 : -(2 * Real.pi / (4 : ℝ)) = -(Real.pi / 2) := by ring
  rw [ha1, ha2, sinShiftedMomentumOp_def, sinShiftedMomentumOp_def, cosMomentumOp_def,
    sinMomentumOp_def] at h10
  simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_neg, Real.sin_neg,
    Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_neg, zero_smul, one_smul, neg_smul,
    zero_sub, sub_neg_eq_add, zero_add, Matrix.neg_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.conjTranspose_apply, shiftOp_apply, Fin.val_one, Fin.val_zero, smul_eq_mul] at h10
  norm_num at h10

private lemma multiset_eigenvalues_eq_eigenvaluesInc {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) :
    Multiset.map hA.eigenvalues Finset.univ.val =
      Multiset.map hA.eigenvaluesInc Finset.univ.val := by
  let e : Fin (Fintype.card (Fin N)) ≃ Fin N :=
    (Fin.revPerm).trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N))))
  have huniv : Multiset.map e Finset.univ.val = Finset.univ.val :=
    congrArg Finset.val (Finset.map_univ_equiv e)
  rw [← huniv, Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ ↦ ?_
  simp only [Function.comp_apply, e, Equiv.trans_apply, Fin.revPerm_apply]
  rw [Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hA,
    Matrix.IsHermitian.eigenvaluesInc_def]

private lemma charpoly_two_smul_eq_prod_eigenvalues {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) :
    (2 • A).charpoly =
      ∏ i : Fin N, (Polynomial.X - Polynomial.C (((2 * hA.eigenvalues i : ℝ) : ℂ))) := by
  let U : Matrix (Fin N) (Fin N) ℂ := hA.eigenvectorUnitary
  have hU_mul : (star U : Matrix (Fin N) (Fin N) ℂ) * U = 1 :=
    Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hspec : A = U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star U := by
    simpa only [Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have hsmul : 2 • A =
      U * Matrix.diagonal (fun i : Fin N ↦ ((2 * hA.eigenvalues i : ℝ) : ℂ)) * star U := by
    have h2 : (2 : ℕ) • A = ((2 : ℝ) : ℂ) • A := by
      ext i j; simp [nsmul_eq_mul]
    rw [h2]
    conv_lhs => rw [hspec]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext i j
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, Function.comp_apply, smul_eq_mul,
      Complex.ofReal_mul]
    split_ifs
    · rfl
    · ring
  rw [hsmul, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU_mul, Matrix.one_mul,
    Matrix.charpoly_diagonal]

/-- Exact transfer-trace polynomial of `2 ĥ(4, 1, b, 1 / 2)`:
`harperTracePoly 4 (1 / 2) = X^4 - 5 X^2 + 2`. -/
theorem harperTracePoly_four_half :
    harperTracePoly 4 (1 / 2) = Polynomial.X ^ 4 - 5 * Polynomial.X ^ 2 + 2 := by
  rw [harperTracePoly_def, diagTransferPoly_def, transferDescProd_succ, transferDescProd_succ,
    transferDescProd_succ, transferDescProd_succ, transferDescProd_zero, Matrix.mul_one]
  simp only [show 0 < 4 by omega, show 1 < 4 by omega, show 2 < 4 by omega,
    show 3 < 4 by omega, ↓reduceDIte]
  have hc0 : (2 * ((1 / 2 : ℝ) * Real.cos (2 * Real.pi * ((0 : ℕ) : ℝ) / (4 : ℕ))) : ℝ) = 1 :=
    by simp
  have hc1 : (2 * ((1 / 2 : ℝ) * Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) / (4 : ℕ))) : ℝ) = 0 :=
    by rw [show 2 * Real.pi * ((1 : ℕ) : ℝ) / (4 : ℕ) = Real.pi / 2 by push_cast; ring,
         Real.cos_pi_div_two]; ring
  have hc2 : (2 * ((1 / 2 : ℝ) * Real.cos (2 * Real.pi * ((2 : ℕ) : ℝ) / (4 : ℕ))) : ℝ) = -1 :=
    by rw [show 2 * Real.pi * ((2 : ℕ) : ℝ) / (4 : ℕ) = Real.pi by push_cast; ring,
         Real.cos_pi]; ring
  have hc3 : (2 * ((1 / 2 : ℝ) * Real.cos (2 * Real.pi * ((3 : ℕ) : ℝ) / (4 : ℕ))) : ℝ) = 0 :=
    by rw [show 2 * Real.pi * ((3 : ℕ) : ℝ) / (4 : ℕ) = Real.pi / 2 + Real.pi by
         push_cast; ring, Real.cos_add_pi, Real.cos_pi_div_two]; ring
  change Matrix.trace
    (transferStep (Polynomial.X - Polynomial.C (2 * ((1 / 2 : ℝ) *
        Real.cos (2 * Real.pi * ((3 : ℕ) : ℝ) / (4 : ℕ))))) (-1) *
      (transferStep (Polynomial.X - Polynomial.C (2 * ((1 / 2 : ℝ) *
          Real.cos (2 * Real.pi * ((2 : ℕ) : ℝ) / (4 : ℕ))))) (-1) *
        (transferStep (Polynomial.X - Polynomial.C (2 * ((1 / 2 : ℝ) *
            Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) / (4 : ℕ))))) (-1) *
          transferStep (Polynomial.X - Polynomial.C (2 * ((1 / 2 : ℝ) *
              Real.cos (2 * Real.pi * ((0 : ℕ) : ℝ) / (4 : ℕ))))) (-1)))) = _
  rw [hc3, hc2, hc1, hc0, Matrix.trace, Fin.sum_univ_two]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, transferStep_apply,
    map_zero, map_one, map_neg]
  ring

/-- At `N = 4`, `a = 1`, `b = π / 4`, `ε = 1 / 2`, the characteristic polynomial of
`2 • harperOp 4 1 (π / 4) (1 / 2)` splits into the four distinct linear factors
`(X + 2) (X + 1) (X - 1) (X - 2)`. -/
theorem charpoly_two_smul_harperOp_four_pi_div_four_half :
    (2 • harperOp 4 1 (Real.pi / 4) (1 / 2)).charpoly =
      (Polynomial.X + 2) * (Polynomial.X + 1) * (Polynomial.X - 1) * (Polynomial.X - 2) := by
  rw [charpoly_two_smul_harperOp, harperTracePoly_four_half]
  have hcos : 2 * Real.cos ((4 : ℕ) * (Real.pi / 4)) = -2 := by
    rw [show ((4 : ℕ) : ℝ) * (Real.pi / 4) = Real.pi by push_cast; ring, Real.cos_pi]; ring
  rw [hcos, Polynomial.C_neg, Polynomial.C_ofNat]
  simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_neg, Polynomial.map_ofNat]
  ring

private lemma roots_four_quartic :
    ((Polynomial.X - Polynomial.C (-2 : ℝ)) * (Polynomial.X - Polynomial.C (-1 : ℝ)) *
        (Polynomial.X - Polynomial.C (1 : ℝ)) * (Polynomial.X - Polynomial.C (2 : ℝ))).roots =
      (-2 : ℝ) ::ₘ (-1 : ℝ) ::ₘ (1 : ℝ) ::ₘ ({2} : Multiset ℝ) := by
  have hm1 := Polynomial.monic_X_sub_C (-2 : ℝ)
  have hm2 := Polynomial.monic_X_sub_C (-1 : ℝ)
  have hm3 := Polynomial.monic_X_sub_C (1 : ℝ)
  have hm4 := Polynomial.monic_X_sub_C (2 : ℝ)
  rw [Polynomial.roots_mul (((hm1.mul hm2).mul hm3).mul hm4).ne_zero,
    Polynomial.roots_mul ((hm1.mul hm2).mul hm3).ne_zero,
    Polynomial.roots_mul (hm1.mul hm2).ne_zero]
  simp only [Polynomial.roots_X_sub_C, Multiset.singleton_add, Multiset.cons_add]

private lemma four_sorted_of_mem_pm_one_two {x₀ x₁ x₂ x₃ : ℝ}
    (hs₀ : x₀ = -2 ∨ x₀ = -1 ∨ x₀ = 1 ∨ x₀ = 2)
    (hs₁ : x₁ = -2 ∨ x₁ = -1 ∨ x₁ = 1 ∨ x₁ = 2)
    (hs₂ : x₂ = -2 ∨ x₂ = -1 ∨ x₂ = 1 ∨ x₂ = 2)
    (hs₃ : x₃ = -2 ∨ x₃ = -1 ∨ x₃ = 1 ∨ x₃ = 2)
    (h01 : x₀ < x₁) (h12 : x₁ < x₂) (h23 : x₂ < x₃) :
    x₀ = -2 ∧ x₁ = -1 ∧ x₂ = 1 ∧ x₃ = 2 := by
  have hlo₀ : -2 ≤ x₀ := by rcases hs₀ with rfl | rfl | rfl | rfl <;> norm_num
  have hlo₁ : -1 ≤ x₁ := by rcases hs₁ with rfl | rfl | rfl | rfl <;> linarith
  have hlo₂ : 1 ≤ x₂ := by rcases hs₂ with rfl | rfl | rfl | rfl <;> linarith
  have hlo₃ : 2 ≤ x₃ := by rcases hs₃ with rfl | rfl | rfl | rfl <;> linarith
  have hhi₃ : x₃ ≤ 2 := by rcases hs₃ with rfl | rfl | rfl | rfl <;> norm_num
  have hhi₂ : x₂ ≤ 1 := by rcases hs₂ with rfl | rfl | rfl | rfl <;> linarith
  have hhi₁ : x₁ ≤ -1 := by rcases hs₁ with rfl | rfl | rfl | rfl <;> linarith
  have hhi₀ : x₀ ≤ -2 := by rcases hs₀ with rfl | rfl | rfl | rfl <;> linarith
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Exact ascending eigenvalues of `harperOp 4 1 (π / 4) (1 / 2)`:
`λ_0 = -1`, `λ_1 = -1 / 2`, `λ_2 = 1 / 2`, and `λ_3 = 1`. -/
theorem eigenvaluesInc_harperOp_four_pi_div_four_half :
    let hH := isHermitian_harperOp 4 1 (Real.pi / 4) (1 / 2)
    hH.eigenvaluesInc ⟨0, by simp⟩ = -1 ∧
      hH.eigenvaluesInc ⟨1, by simp⟩ = -(1 / 2) ∧
      hH.eigenvaluesInc ⟨2, by simp⟩ = 1 / 2 ∧
      hH.eigenvaluesInc ⟨3, by simp⟩ = 1 := by
  intro hH
  let q : ℝ[X] :=
    (Polynomial.X - Polynomial.C (-2 : ℝ)) * (Polynomial.X - Polynomial.C (-1 : ℝ)) *
      (Polynomial.X - Polynomial.C (1 : ℝ)) * (Polynomial.X - Polynomial.C (2 : ℝ))
  have hpoly : ∏ i : Fin 4, (Polynomial.X - Polynomial.C (2 * hH.eigenvalues i)) = q := by
    apply Polynomial.map_injective (algebraMap ℝ ℂ) (RingHom.injective (algebraMap ℝ ℂ))
    simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Complex.coe_algebraMap]
    rw [← charpoly_two_smul_eq_prod_eigenvalues hH,
      charpoly_two_smul_harperOp_four_pi_div_four_half]
    simp only [q, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, map_neg, map_ofNat,
      map_one, Polynomial.map_neg, Polynomial.map_ofNat, Polynomial.map_one]
    ring
  have hmon : (∏ i : Fin 4, (Polynomial.X - Polynomial.C (2 * hH.eigenvalues i))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _
  have hmset :
      Multiset.map (fun i : Fin (Fintype.card (Fin 4)) ↦ 2 * hH.eigenvaluesInc i)
          Finset.univ.val =
        (-2 : ℝ) ::ₘ (-1 : ℝ) ::ₘ (1 : ℝ) ::ₘ ({2} : Multiset ℝ) := by
    have hr := congrArg Polynomial.roots hpoly
    rw [Polynomial.roots_prod _ _ hmon.ne_zero, roots_four_quartic] at hr
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton] at hr
    calc Multiset.map (fun i ↦ 2 * hH.eigenvaluesInc i) Finset.univ.val
        = Multiset.map (fun x ↦ 2 * x) (Multiset.map hH.eigenvaluesInc Finset.univ.val) := by
            rw [Multiset.map_map]; rfl
      _ = Multiset.map (fun x ↦ 2 * x) (Multiset.map hH.eigenvalues Finset.univ.val) := by
            rw [multiset_eigenvalues_eq_eigenvaluesInc hH]
      _ = (-2 : ℝ) ::ₘ (-1 : ℝ) ::ₘ (1 : ℝ) ::ₘ ({2} : Multiset ℝ) := by
            rw [Multiset.map_map]; exact hr
  have hnodup :
      (Multiset.map (fun i : Fin (Fintype.card (Fin 4)) ↦ 2 * hH.eigenvaluesInc i)
        Finset.univ.val).Nodup := by
    rw [hmset]
    simp only [Multiset.nodup_cons, Multiset.mem_cons, Multiset.mem_singleton, not_or,
      Multiset.nodup_singleton, and_true]
    norm_num
  have hinj2 : Function.Injective
      (fun i : Fin (Fintype.card (Fin 4)) ↦ 2 * hH.eigenvaluesInc i) :=
    fun i₁ i₂ heq ↦
      (Multiset.nodup_map_iff_inj_on Finset.univ.nodup).mp hnodup
        i₁ (Finset.mem_univ i₁) i₂ (Finset.mem_univ i₂) heq
  have hinj : Function.Injective hH.eigenvaluesInc :=
    fun i₁ i₂ heq ↦ hinj2 (by dsimp; rw [heq])
  have hstrict : StrictMono hH.eigenvaluesInc :=
    hH.eigenvaluesInc_mono.strictMono_of_injective hinj
  have hmem : ∀ i : Fin (Fintype.card (Fin 4)),
      2 * hH.eigenvaluesInc i = -2 ∨ 2 * hH.eigenvaluesInc i = -1 ∨
        2 * hH.eigenvaluesInc i = 1 ∨ 2 * hH.eigenvaluesInc i = 2 := fun i ↦ by
    have hi : 2 * hH.eigenvaluesInc i ∈
        Multiset.map (fun j ↦ 2 * hH.eigenvaluesInc j) Finset.univ.val :=
      Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
    rw [hmset] at hi
    simpa only [Multiset.mem_cons, Multiset.mem_singleton] using hi
  let e₀ : Fin (Fintype.card (Fin 4)) := ⟨0, by simp⟩
  let e₁ : Fin (Fintype.card (Fin 4)) := ⟨1, by simp⟩
  let e₂ : Fin (Fintype.card (Fin 4)) := ⟨2, by simp⟩
  let e₃ : Fin (Fintype.card (Fin 4)) := ⟨3, by simp⟩
  have h01 : 2 * hH.eigenvaluesInc e₀ < 2 * hH.eigenvaluesInc e₁ :=
    mul_lt_mul_of_pos_left (hstrict (show e₀ < e₁ by decide)) two_pos
  have h12 : 2 * hH.eigenvaluesInc e₁ < 2 * hH.eigenvaluesInc e₂ :=
    mul_lt_mul_of_pos_left (hstrict (show e₁ < e₂ by decide)) two_pos
  have h23 : 2 * hH.eigenvaluesInc e₂ < 2 * hH.eigenvaluesInc e₃ :=
    mul_lt_mul_of_pos_left (hstrict (show e₂ < e₃ by decide)) two_pos
  rcases four_sorted_of_mem_pm_one_two (hmem e₀) (hmem e₁) (hmem e₂) (hmem e₃) h01 h12 h23
    with ⟨hx₀, hx₁, hx₂, hx₃⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Exact operator trigonometric identity `sin(p̂ + π / 4) = cos(p̂ - π / 4)` for every
dimension `N`. -/
theorem sinShiftedMomentumOp_neg_pi_div_four_eq_cosShiftedMomentumOp (N : ℕ) :
    sinShiftedMomentumOp N (-(Real.pi / 4)) = cosShiftedMomentumOp N (Real.pi / 4) := by
  rw [sinShiftedMomentumOp_def, cosShiftedMomentumOp_def, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_four, Real.sin_pi_div_four, Complex.ofReal_neg, neg_smul, sub_neg_eq_add,
    add_comm]

private lemma re_inner_cosAngleOp_le_one {N : ℕ} {v : EuclideanSpace ℂ (Fin N)}
    (hv : ‖v‖ = 1) :
    Complex.re ⟪v, (cosAngleOp N).toEuclideanLin v⟫_ℂ ≤ 1 := by
  have hdiag : ∀ j : Fin N,
      (cosAngleOp N).toEuclideanLin v j =
        ((Real.cos (2 * Real.pi * (j : ℝ) / N) : ℝ) : ℂ) * v j := fun j ↦ by
    change (cosAngleOp N *ᵥ v.ofLp) j = _
    rw [cosAngleOp_eq_diagonal, Matrix.mulVec_diagonal]
  have hre : Complex.re ⟪v, (cosAngleOp N).toEuclideanLin v⟫_ℂ =
      ∑ j : Fin N, Real.cos (2 * Real.pi * (j : ℝ) / N) * ‖v j‖ ^ 2 := by
    rw [PiLp.inner_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [RCLike.inner_apply, hdiag j, mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hnorm_sum : (∑ j : Fin N, ‖v j‖ ^ 2) = 1 := by
    have hvv : ⟪v, v⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv]; norm_num
    have hvv_re := congrArg Complex.re hvv
    rw [PiLp.inner_apply, Complex.re_sum, Complex.one_re] at hvv_re
    rw [← hvv_re]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [RCLike.inner_apply, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hre, ← hnorm_sum]
  exact Finset.sum_le_sum fun j _ ↦
    mul_le_of_le_one_left (sq_nonneg ‖v j‖) (Real.cos_le_one _)

/-- Counterexample in the physical regime (`N = 4 > 3`, `a = 1`, `b = π / 4`, `ε = 1 / 2`):
the top ascending eigenvalue `λ_3 = 1` of `harperOp 4 1 (π / 4) (1 / 2)` is strictly simple,
its derivative with respect to `b` vanishes at `b = π / 4`, and unit eigenvectors exist, yet
every unit eigenvector `v₀` of `λ_3` satisfies
`⟪v₀, sin(p̂ + π / 4) v₀⟫_ℂ ≠ 0` (whereas `⟪v₀, sin(p̂ - π / 4) v₀⟫_ℂ = 0`). -/
theorem errata_inner_sin_add_pi_div_ne_zero_counterexample :
    let hH := isHermitian_harperOp 4 1 (Real.pi / 4) (1 / 2)
    let n : Fin (Fintype.card (Fin 4)) := ⟨3, by simp⟩
    hH.eigenvaluesInc n = 1 ∧
      (∀ m : Fin (Fintype.card (Fin 4)), m ≠ n → hH.eigenvaluesInc m ≠ hH.eigenvaluesInc n) ∧
      HasDerivAt (fun b ↦ (isHermitian_harperOp 4 1 b (1 / 2)).eigenvaluesInc n) 0
        (Real.pi / 4) ∧
      (∃ v₀ : EuclideanSpace ℂ (Fin 4),
        ‖v₀‖ = 1 ∧ (harperOp 4 1 (Real.pi / 4) (1 / 2)).toEuclideanLin v₀ =
          (hH.eigenvaluesInc n : ℂ) • v₀) ∧
      (∀ v₀ : EuclideanSpace ℂ (Fin 4),
        ‖v₀‖ = 1 →
        (harperOp 4 1 (Real.pi / 4) (1 / 2)).toEuclideanLin v₀ =
          (hH.eigenvaluesInc n : ℂ) • v₀ →
        ⟪v₀, (sinShiftedMomentumOp 4 (Real.pi / 4)).toEuclideanLin v₀⟫_ℂ = 0 ∧
          ⟪v₀, (sinShiftedMomentumOp 4 (-(Real.pi / 4))).toEuclideanLin v₀⟫_ℂ ≠ 0) := by
  intro hH n
  rcases eigenvaluesInc_harperOp_four_pi_div_four_half with ⟨he₀, he₁, he₂, he₃⟩
  have hsimple : ∀ m : Fin (Fintype.card (Fin 4)), m ≠ n →
      hH.eigenvaluesInc m ≠ hH.eigenvaluesInc n := by
    intro m hmn
    have hm := m.isLt
    simp only [Fintype.card_fin] at hm
    have hcases : m = ⟨0, by simp⟩ ∨ m = ⟨1, by simp⟩ ∨ m = ⟨2, by simp⟩ := by
      have hne3 : (m : ℕ) ≠ 3 := fun h ↦ hmn (Fin.ext h)
      rcases (show (m : ℕ) = 0 ∨ (m : ℕ) = 1 ∨ (m : ℕ) = 2 by omega) with h0 | h1 | h2
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr (Or.inl (Fin.ext h1))
      · exact Or.inr (Or.inr (Fin.ext h2))
    rcases hcases with rfl | rfl | rfl
    · rw [he₀, he₃]; norm_num
    · rw [he₁, he₃]; norm_num
    · rw [he₂, he₃]; norm_num
  have hderiv :
      HasDerivAt (fun b ↦ (isHermitian_harperOp 4 1 b (1 / 2)).eigenvaluesInc n) 0
        (Real.pi / 4) := by
    simpa only [Nat.cast_ofNat] using
      hasDerivAt_eigenvaluesInc_harperOp_pi_div 4 1 (1 / 2) n
        (by simpa only [Nat.cast_ofNat] using hsimple)
  refine ⟨he₃, hsimple, hderiv, exists_unit_eigenvector_eigenvaluesInc hH n, ?_⟩
  intro v₀ hv₀_norm hv₀_eig
  have hzero : ⟪v₀, (sinShiftedMomentumOp 4 (Real.pi / 4)).toEuclideanLin v₀⟫_ℂ = 0 := by
    simpa only [Nat.cast_ofNat] using
      inner_sinShiftedMomentumOp_pi_div_eq_zero_of_simple 4 1 (1 / 2) n
        (by simpa only [Nat.cast_ofNat] using hsimple) hv₀_norm
        (by simpa only [Nat.cast_ofNat] using hv₀_eig)
  refine ⟨hzero, ?_⟩
  rw [sinShiftedMomentumOp_neg_pi_div_four_eq_cosShiftedMomentumOp]
  have hdecomp : cosShiftedMomentumOp 4 (Real.pi / 4) =
      harperOp 4 1 (Real.pi / 4) (1 / 2) - ((1 / 2 : ℝ) : ℂ) • cosAngleOp 4 := by
    rw [harperOp_def, Complex.ofReal_one, one_smul, add_sub_cancel_right]
  have hlin : (cosShiftedMomentumOp 4 (Real.pi / 4)).toEuclideanLin v₀ =
      v₀ - ((1 / 2 : ℝ) : ℂ) • (cosAngleOp 4).toEuclideanLin v₀ := by
    rw [hdecomp, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, hv₀_eig, he₃,
      Complex.ofReal_one, one_smul]
  have hvv : ⟪v₀, v₀⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hv₀_norm]; norm_num
  have hexpand : ⟪v₀, (cosShiftedMomentumOp 4 (Real.pi / 4)).toEuclideanLin v₀⟫_ℂ =
      1 - ((1 / 2 : ℝ) : ℂ) * ⟪v₀, (cosAngleOp 4).toEuclideanLin v₀⟫_ℂ := by
    rw [hlin, inner_sub_right, inner_smul_right, hvv]
  intro hne0
  have hre0 := congrArg Complex.re hne0
  rw [hexpand, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] at hre0
  have hle := re_inner_cosAngleOp_le_one hv₀_norm
  linarith

/-! ### Item 3: Unreversed Inverse Order in Even-Dimension Conjugation -/

private lemma pow_conjTranspose {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) (m : ℕ) :
    (U ^ m)ᴴ = Uᴴ ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', Matrix.conjTranspose_mul, ih, ← pow_succ]

private lemma anticommute_pow_right {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hab : A * B = -(B * A)) (k : ℕ) :
    A * B ^ k = (-1 : ℂ) ^ k • (B ^ k * A) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc A * B ^ (k + 1)
        = (A * B) * B ^ k := by rw [pow_succ', Matrix.mul_assoc]
      _ = -(B * (A * B ^ k)) := by rw [hab, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(B * ((-1 : ℂ) ^ k • (B ^ k * A))) := by rw [ih]
      _ = (-1 : ℂ) ^ (k + 1) • (B ^ (k + 1) * A) := by
            rw [Matrix.mul_smul, ← neg_smul, ← neg_one_mul, mul_comm (-1 : ℂ), ← pow_succ,
              ← Matrix.mul_assoc, ← pow_succ']

private lemma unreversed_half_inv_sign {N : ℕ} (hEven : Even N) [NeZero N] :
    (shiftOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-((N / 2 : ℕ) : ℤ)) *
        (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-((N / 2 : ℕ) : ℤ)) =
      (-1 : ℂ) ^ (N / 2) • ((clockOp N)ᴴ ^ (N / 2) * (shiftOp N)ᴴ ^ (N / 2)) := by
  set m : ℕ := N / 2
  have hZnm : (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-(m : ℤ)) = (clockOp N)ᴴ ^ m := by
    rw [← clockOp_zpow_conjTranspose, zpow_natCast, pow_conjTranspose]
  have hXnm : (shiftOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-(m : ℤ)) = (shiftOp N)ᴴ ^ m := by
    rw [← shiftOp_zpow_conjTranspose, zpow_natCast, pow_conjTranspose]
  have hωm : omega N ^ (m : ℤ) = -1 := by rw [zpow_natCast]; exact omega_pow_half_of_even hEven
  have hanti1 : (clockOp N)ᴴ ^ m * (shiftOp N)ᴴ = -((shiftOp N)ᴴ * (clockOp N)ᴴ ^ m) := by
    have hconj := clockOp_zpow_mul_shiftOp_conjTranspose N (-(m : ℤ))
    rw [neg_neg, hZnm, zpow_natCast, hωm, neg_one_smul] at hconj
    have hcancel : clockOp N ^ m * (clockOp N)ᴴ ^ m = 1 := by
      simpa only [zpow_natCast, hZnm] using clockOp_zpow_mul_neg N (m : ℤ)
    calc (clockOp N)ᴴ ^ m * (shiftOp N)ᴴ
        = ((clockOp N)ᴴ ^ m * (shiftOp N)ᴴ * clockOp N ^ m) * (clockOp N)ᴴ ^ m := by
            simp only [Matrix.mul_assoc, hcancel, Matrix.mul_one]
      _ = -((shiftOp N)ᴴ * (clockOp N)ᴴ ^ m) := by rw [hconj, Matrix.neg_mul]
  have hpow := anticommute_pow_right hanti1 m
  rw [hXnm, hZnm]
  calc (shiftOp N)ᴴ ^ m * (clockOp N)ᴴ ^ m
      = (-1 : ℂ) ^ m • ((-1 : ℂ) ^ m • ((shiftOp N)ᴴ ^ m * (clockOp N)ᴴ ^ m)) := by
          rw [smul_smul, ← pow_add, show m + m = 2 * m by omega, pow_mul]; norm_num
    _ = (-1 : ℂ) ^ m • ((clockOp N)ᴴ ^ m * (shiftOp N)ᴴ ^ m) := by rw [← hpow]

/-- Whenever `N % 4 = 2`, `N / 2` is odd so `(X̂^{-N/2}) (Ẑ^{-N/2}) = -((Ẑ†)^{N/2} (X̂†)^{N/2})`,
and the unreversed product `(X̂^{N/2} Ẑ^{N/2}) ĥ(a, b, ε) X̂^{-N/2} Ẑ^{-N/2}` equals
`+ĥ(a, b, ε)` instead of `-ĥ(a, b, ε)`. -/
theorem shiftOp_pow_half_mul_clockOp_pow_half_unreversed_of_mod_four_eq_two
    {N : ℕ} (hN : N % 4 = 2) (a b ε : ℝ) :
    shiftOp N ^ (N / 2) * clockOp N ^ (N / 2) * harperOp N a b ε *
        (shiftOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-((N / 2 : ℕ) : ℤ)) *
        (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-((N / 2 : ℕ) : ℤ)) =
      harperOp N a b ε := by
  have : NeZero N := ⟨by omega⟩
  have hEven : Even N := ⟨N / 2, by omega⟩
  have hsign : (-1 : ℂ) ^ (N / 2) = -1 := by
    rw [show N / 2 = 2 * (N / 4) + 1 by omega, pow_succ, pow_mul]; norm_num
  calc shiftOp N ^ (N / 2) * clockOp N ^ (N / 2) * harperOp N a b ε *
          (shiftOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-((N / 2 : ℕ) : ℤ)) *
          (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-((N / 2 : ℕ) : ℤ))
      = (shiftOp N ^ (N / 2) * clockOp N ^ (N / 2)) * harperOp N a b ε *
          ((shiftOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-((N / 2 : ℕ) : ℤ)) *
            (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-((N / 2 : ℕ) : ℤ))) := by
          simp only [Matrix.mul_assoc]
    _ = -((shiftOp N ^ (N / 2) * clockOp N ^ (N / 2)) * harperOp N a b ε *
          ((clockOp N)ᴴ ^ (N / 2) * (shiftOp N)ᴴ ^ (N / 2))) := by
          rw [unreversed_half_inv_sign hEven, hsign, neg_one_smul, Matrix.mul_neg]
    _ = harperOp N a b ε := by
          rw [shiftOp_pow_half_mul_clockOp_pow_half_mul_harperOp_of_even hEven, neg_neg]

/-- When `4 ∣ N` (`N ≠ 0`), `N / 2` is even so `X̂^{-N/2}` and `Ẑ^{-N/2}` commute, and the
unreversed product still equals `-ĥ(a, b, ε)`. -/
theorem shiftOp_pow_half_mul_clockOp_pow_half_unreversed_of_dvd_four
    {N : ℕ} [NeZero N] (hN : 4 ∣ N) (a b ε : ℝ) :
    shiftOp N ^ (N / 2) * clockOp N ^ (N / 2) * harperOp N a b ε *
        (shiftOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-((N / 2 : ℕ) : ℤ)) *
        (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-((N / 2 : ℕ) : ℤ)) =
      -harperOp N a b ε := by
  obtain ⟨q, hq⟩ := hN
  have hEven : Even N := ⟨2 * q, by omega⟩
  have hsign : (-1 : ℂ) ^ (N / 2) = 1 := by
    rw [show N / 2 = 2 * q by omega, pow_mul]; norm_num
  calc shiftOp N ^ (N / 2) * clockOp N ^ (N / 2) * harperOp N a b ε *
          (shiftOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-((N / 2 : ℕ) : ℤ)) *
          (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-((N / 2 : ℕ) : ℤ))
      = (shiftOp N ^ (N / 2) * clockOp N ^ (N / 2)) * harperOp N a b ε *
          ((shiftOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-((N / 2 : ℕ) : ℤ)) *
            (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-((N / 2 : ℕ) : ℤ))) := by
          simp only [Matrix.mul_assoc]
    _ = (shiftOp N ^ (N / 2) * clockOp N ^ (N / 2)) * harperOp N a b ε *
          ((clockOp N)ᴴ ^ (N / 2) * (shiftOp N)ᴴ ^ (N / 2)) := by
          rw [unreversed_half_inv_sign hEven, hsign, one_smul]
    _ = -harperOp N a b ε :=
          shiftOp_pow_half_mul_clockOp_pow_half_mul_harperOp_of_even hEven a b ε

/-- Counterexample in the physical regime (`N = 6 > 3`, `Even 6`, `a = 1`, `b = 0`,
`ε = 1 / 2`): omitting the order reversal in `(X̂^3 Ẑ^3)⁻¹ = Ẑ^{-3} X̂^{-3}` yields
`+harperOp 6 1 0 (1 / 2)`, which is strictly distinct from `-harperOp 6 1 0 (1 / 2)`. -/
theorem errata_even_unreversed_inverse_counterexample :
    shiftOp 6 ^ 3 * clockOp 6 ^ 3 * harperOp 6 1 0 (1 / 2) *
        (shiftOp 6 : Matrix (Fin 6) (Fin 6) ℂ) ^ (-3 : ℤ) *
        (clockOp 6 : Matrix (Fin 6) (Fin 6) ℂ) ^ (-3 : ℤ) =
      harperOp 6 1 0 (1 / 2) ∧
      shiftOp 6 ^ 3 * clockOp 6 ^ 3 * harperOp 6 1 0 (1 / 2) *
        (shiftOp 6 : Matrix (Fin 6) (Fin 6) ℂ) ^ (-3 : ℤ) *
        (clockOp 6 : Matrix (Fin 6) (Fin 6) ℂ) ^ (-3 : ℤ) ≠
      -harperOp 6 1 0 (1 / 2) := by
  have heq :
      shiftOp 6 ^ 3 * clockOp 6 ^ 3 * harperOp 6 1 0 (1 / 2) *
          (shiftOp 6 : Matrix (Fin 6) (Fin 6) ℂ) ^ (-3 : ℤ) *
          (clockOp 6 : Matrix (Fin 6) (Fin 6) ℂ) ^ (-3 : ℤ) =
        harperOp 6 1 0 (1 / 2) :=
    shiftOp_pow_half_mul_clockOp_pow_half_unreversed_of_mod_four_eq_two
      (N := 6) rfl 1 0 (1 / 2)
  refine ⟨heq, fun hneg ↦ ?_⟩
  rw [heq] at hneg
  have h00 := congrFun (congrFun hneg 0) 0
  rw [Matrix.neg_apply, harperOp_eq_periodicTridiag,
    periodicTridiag_apply_of_three_le (by omega : 3 ≤ 6)] at h00
  simp only [↓reduceIte, Fin.val_zero, CharP.cast_eq_zero, mul_zero, zero_div, Real.cos_zero,
    mul_one] at h00
  norm_num at h00

/-! ### Item 4: Clock-Power Exponent Sign in Odd-Dimension Conjugation -/

/-- Counterexample in the physical regime (`N = 5 > 3`, `Odd 5`, `a = 1`, `b = π / 10`,
`ε = 1 / 2`): for `k = (5 - 1) / 2 = 2`, `Ẑ^2 * ĥ(5, 1, π / 10, 1 / 2) * Ẑ^{-2}` equals
`-ĥ(5, 1, -π / 10, -1 / 2)` and does not equal `-ĥ(5, 1, π / 10 + π / 5, -1 / 2)`
(which instead requires `Ẑ^{-2} * ĥ(5, 1, π / 10, 1 / 2) * Ẑ^2`). -/
theorem errata_odd_pos_half_conjugation_counterexample :
    (clockOp 5 : Matrix (Fin 5) (Fin 5) ℂ) ^ (2 : ℤ) *
        harperOp 5 1 (Real.pi / 10) (1 / 2) *
        (clockOp 5 : Matrix (Fin 5) (Fin 5) ℂ) ^ (-2 : ℤ) ≠
      -harperOp 5 1 (Real.pi / 10 + Real.pi / 5) (-(1 / 2)) := by
  have hlhs :
      (clockOp 5 : Matrix (Fin 5) (Fin 5) ℂ) ^ (2 : ℤ) *
          harperOp 5 1 (Real.pi / 10) (1 / 2) *
          (clockOp 5 : Matrix (Fin 5) (Fin 5) ℂ) ^ (-2 : ℤ) =
        -harperOp 5 1 (Real.pi / 10 - Real.pi / (5 : ℕ)) (-(1 / 2)) :=
    clockOp_zpow_half_mul_harperOp_of_odd (N := 5) (by decide) 1 (Real.pi / 10) (1 / 2)
  rw [hlhs]
  intro heq
  have h10 := congrFun (congrFun (neg_inj.mp heq) 1) 0
  rw [harperOp_eq_periodicTridiag, harperOp_eq_periodicTridiag,
    periodicTridiag_apply_of_three_le (by omega : 3 ≤ 5),
    periodicTridiag_apply_of_three_le (by omega : 3 ≤ 5)] at h10
  have hne10 : (1 : Fin 5) ≠ 0 := by decide
  have hsub10 : ((1 : Fin 5) : ℕ) = ((0 : Fin 5) : ℕ) + 1 ∨
      (((1 : Fin 5) : ℕ) = 0 ∧ ((0 : Fin 5) : ℕ) + 1 = 5) := Or.inl rfl
  simp only [hne10, ↓reduceIte, hsub10] at h10
  have him := congrArg Complex.im h10
  have hexp_im : ∀ r : ℝ,
      (((1 / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (r : ℂ))).im = (1 / 2) * Real.sin r :=
    fun r ↦ by
      rw [mul_comm Complex.I (r : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
        Complex.ofReal_im, Complex.I_re]
      ring
  rw [hexp_im, hexp_im, show Real.pi / 10 - Real.pi / (5 : ℕ) = -(Real.pi / 10) by
      push_cast; ring, show Real.pi / 10 + Real.pi / 5 = 3 * Real.pi / 10 by ring,
    Real.sin_neg] at him
  have hsin1 : 0 < Real.sin (Real.pi / 10) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hsin2 : 0 < Real.sin (3 * Real.pi / 10) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  linarith

/-! ### Item 5: Odd Integer Powers `matA ^ (2 * k - 1)` of the Transfer Matrix `matA` -/

/-- Counterexample at `k = 1`: `matA ^ (2 * 1 - 1) = matA` is nonzero and equals
`(-1)^(1 - 1) • matA`, hence differs from `(-1)^1 • matA = -matA`. -/
theorem errata_matA_zpow_two_mul_sub_one_counterexample :
    matA ^ (2 * (1 : ℤ) - 1) ≠ (-1 : ℂ) ^ (1 : ℤ) • matA := by
  intro heq
  have h10 := congrFun (congrFun heq 1) 0
  norm_num [zpow_one, matA_apply] at h10

/-- Counterexample in the physical regime (`N = 4 > 3`, `a = 1`, `ε = 1 / 2`, `Δb = π`, `T = 1`):
substituting `circulatingEnergyDriftRate` (`eqn:alpha`) and `effectivePlanck 4 = π / 2` into
`landauZenerHalfProbGap` (`eqn:phalf`) gives `2 * √(log 2 / π)`, whereas displayed `eqn:de_min_half`
(`circulatingHalfProbGap`) gives `2 * √(log 2 / (2 * π))`. -/
theorem errata_circulatingHalfProbGap_ne_landauZenerHalfProbGap :
    circulatingHalfProbGap 4 1 (1 / 2) Real.pi 1 ≠
      landauZenerHalfProbGap (effectivePlanck 4)
        (circulatingEnergyDriftRate 1 (1 / 2) Real.pi 1) := by
  rw [circulatingHalfProbGap_def, landauZenerHalfProbGap_circulating, effectivePlanck_def]
  intro heq
  have h1 := congrArg (fun x : ℝ ↦ (x / 2) ^ 2) heq
  have hr1 : 0 ≤ Real.log 2 / Real.pi ^ 2 * (|(1 : ℝ)| + |(1 / 2 : ℝ)|) *
      (Real.pi / (1 / (2 * Real.pi / (4 : ℕ)))) := by positivity
  have hr2 : 0 ≤ 2 * Real.log 2 / Real.pi ^ 2 * (|(1 : ℝ)| + |(1 / 2 : ℝ)|) *
      (Real.pi / (1 / (2 * Real.pi / (4 : ℕ)))) := by positivity
  rw [mul_div_cancel_left₀ _ two_ne_zero, mul_div_cancel_left₀ _ two_ne_zero,
    Real.sq_sqrt hr1, Real.sq_sqrt hr2] at h1
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : 0 < Real.log 2 / Real.pi ^ 2 * (|(1 : ℝ)| + |(1 / 2 : ℝ)|) *
      (Real.pi / (1 / (2 * Real.pi / (4 : ℕ)))) := by positivity
  have h2 : 2 * Real.log 2 / Real.pi ^ 2 * (|(1 : ℝ)| + |(1 / 2 : ℝ)|) *
      (Real.pi / (1 / (2 * Real.pi / (4 : ℕ)))) =
      2 * (Real.log 2 / Real.pi ^ 2 * (|(1 : ℝ)| + |(1 / 2 : ℝ)|) *
        (Real.pi / (1 / (2 * Real.pi / (4 : ℕ))))) := by ring
  linarith

/-! ### Item 7: Semi-Classical Limit and Appendix C Rescaling / Well-Spacing Discrepancies -/

/-- Counterexample in the physical regime (`ε = 1 / 2`, `Δb = π`, `T = 1`): for every `N : ℕ`,
`quantumAdiabaticParam N (1 / 2) π 1 = N / π`, so `γ_{Q,ad}` diverges as `N → ∞` and fails
to converge to `0`, whereas its reciprocal `Γ_ad = γ_{Q,ad}⁻¹` tends to `0`. -/
theorem errata_quantumAdiabaticParam_not_tendsto_zero :
    (∀ N : ℕ, quantumAdiabaticParam N (1 / 2) Real.pi 1 = (N : ℝ) / Real.pi) ∧
      ¬ Filter.Tendsto (fun N : ℕ ↦ quantumAdiabaticParam N (1 / 2) Real.pi 1)
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun N : ℕ ↦ (quantumAdiabaticParam N (1 / 2) Real.pi 1)⁻¹)
        Filter.atTop (nhds 0) := by
  have hval : ∀ N : ℕ, quantumAdiabaticParam N (1 / 2) Real.pi 1 = (N : ℝ) / Real.pi :=
    fun N ↦ by
      rw [quantumAdiabaticParam_def]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi]
  refine ⟨hval, fun ht ↦ ?_, ?_⟩
  · rcases Filter.eventually_atTop.mp (ht (Iio_mem_nhds one_pos)) with ⟨M, hM⟩
    obtain ⟨K, hK⟩ := exists_nat_gt Real.pi
    have hlt : quantumAdiabaticParam (max M K) (1 / 2) Real.pi 1 < 1 :=
      hM (max M K) (le_max_left M K)
    rw [hval] at hlt
    have hge : (K : ℝ) ≤ ((max M K : ℕ) : ℝ) := by exact_mod_cast le_max_right M K
    have hlt' : ((max M K : ℕ) : ℝ) < Real.pi := (div_lt_one Real.pi_pos).mp hlt
    linarith
  · exact tendsto_quantumAdiabaticParam_inv_atTop
      (by norm_num : (1 / 2 : ℝ) ≠ 0) Real.pi_ne_zero one_ne_zero

/-- Whenever `N ≠ 0`, `a ≠ 0`, `a ^ 2 ≠ 1`, and `lam ≠ 0`, the repaired Mathieu energy rescaling
`mathieuEnergyScale N a lam c` differs strictly from the literal displayed `eqn:scale_E`
formula `mathieuEnergyScalePaper N a lam c`. -/
theorem mathieuEnergyScale_ne_paper_of_ne {N : ℕ} [NeZero N] {a lam : ℝ}
    (ha : a ≠ 0) (ha1 : a ^ 2 ≠ 1) (hlam : lam ≠ 0) (c : ℝ) :
    mathieuEnergyScale N a lam c ≠ mathieuEnergyScalePaper N a lam c := by
  rw [mathieuEnergyScale_def, mathieuEnergyScalePaper_def]
  intro heq
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h1 : (a * lam / 2 - lam / (2 * a)) * (Real.pi / (N : ℝ)) ^ 2 = 0 := by linarith
  rcases mul_eq_zero.mp h1 with hcoef | hsq
  · have h2 : (a ^ 2 - 1) * lam = 2 * a * (a * lam / 2 - lam / (2 * a)) := by
      field_simp [ha]
    rw [hcoef, mul_zero] at h2
    rcases mul_eq_zero.mp h2 with h0 | h0
    · exact ha1 (sub_eq_zero.mp h0)
    · exact hlam h0
  · exact pow_ne_zero 2 (div_ne_zero Real.pi_ne_zero hN) hsq

/-- Counterexample in the physical regime (`N = 4 > 3`, `a = 2 > 0`, `λ = 1`, `c = 0`):
`mathieuEnergyScale 4 2 1 0 = π ^ 2 / 16`, whereas literal `eqn:scale_E`
(`mathieuEnergyScalePaper 4 2 1 0`) evaluates to `π ^ 2 / 64`. -/
theorem errata_mathieuEnergyScale_ne_paper :
    mathieuEnergyScale 4 2 1 0 = Real.pi ^ 2 / 16 ∧
      mathieuEnergyScalePaper 4 2 1 0 = Real.pi ^ 2 / 64 ∧
      mathieuEnergyScale 4 2 1 0 ≠ mathieuEnergyScalePaper 4 2 1 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mathieuEnergyScale_def]
    push_cast
    ring
  · rw [mathieuEnergyScalePaper_def]
    push_cast
    ring
  · exact mathieuEnergyScale_ne_paper_of_ne (N := 4) (by norm_num) (by norm_num) one_ne_zero 0

/-- For `I > 0`, `V₀ > 0`, and `ħ ≠ 0`, the literal displayed pendulum well-spacing ratio in
`eqn:limit` equals `2 * pendulumWellSpacingRatio hbar I V₀` and is strictly distinct from
`pendulumWellSpacingRatio hbar I V₀`. -/
theorem pendulumWellSpacingRatio_ne_paper {I V₀ hbar : ℝ}
    (hI : 0 < I) (hV₀ : 0 < V₀) (hhbar : hbar ≠ 0) :
    pendulumWellSpacingRatioPaper hbar I V₀ = 2 * pendulumWellSpacingRatio hbar I V₀ ∧
      pendulumWellSpacingRatio hbar I V₀ ≠ pendulumWellSpacingRatioPaper hbar I V₀ := by
  have hr : pendulumWellSpacingRatio hbar I V₀ = hbar / (2 * Real.sqrt (I * V₀)) :=
    pendulumWellSpacingRatio_eq hI hV₀ hbar
  have hp : pendulumWellSpacingRatioPaper hbar I V₀ = hbar / Real.sqrt (I * V₀) :=
    pendulumWellSpacingRatioPaper_def hbar I V₀
  have hsq : Real.sqrt (I * V₀) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hI hV₀)).ne'
  have hdouble : pendulumWellSpacingRatioPaper hbar I V₀ =
      2 * pendulumWellSpacingRatio hbar I V₀ := by
    rw [hr, hp]
    field_simp [hsq]
  refine ⟨hdouble, fun heq ↦ ?_⟩
  have hzero : pendulumWellSpacingRatio hbar I V₀ = 0 := by linarith
  rw [hr, div_eq_zero_iff] at hzero
  rcases hzero with h | h
  · exact hhbar h
  · exact absurd h (mul_ne_zero two_ne_zero hsq)

/-- Counterexample in the physical regime (`N = 4 > 3`, `a = 1 > 0`, `ε = 1 / 2`,
`ħ = effectivePlanck 4`, `I = 1`, `V₀ = 1 / 2`): the Harper harmonic-well spacing ratio
equals `pendulumWellSpacingRatio hbar 1 (1 / 2)` and differs strictly from the literal
`eqn:limit` expression `pendulumWellSpacingRatioPaper hbar 1 (1 / 2)`. -/
theorem errata_pendulumWellSpacingRatio_ne_paper :
    let hbar := effectivePlanck 4
    harperWellSpacingRatio 4 1 (1 / 2) = pendulumWellSpacingRatio hbar 1 (1 / 2) ∧
      harperWellSpacingRatio 4 1 (1 / 2) ≠ pendulumWellSpacingRatioPaper hbar 1 (1 / 2) := by
  intro hbar
  have hmatch : harperWellSpacingRatio 4 1 (1 / 2) = pendulumWellSpacingRatio hbar 1 (1 / 2) := by
    simpa [hbar] using
      (harperWellSpacingRatio_eq_pendulumWellSpacingRatio (N := 4) (a := 1) (ε := 1 / 2)
        one_pos (by norm_num)).1
  have hhbar_ne : hbar ≠ 0 := by
    dsimp [hbar]
    rw [effectivePlanck_def]
    positivity
  have hne := (pendulumWellSpacingRatio_ne_paper one_pos (by norm_num : (0 : ℝ) < 1 / 2)
    hhbar_ne).2
  exact ⟨hmatch, fun heq ↦ hne (hmatch.symm.trans heq)⟩

/-! ### Joint Intended-Domain Non-Vacuity Witnesses (`N > 3`, `a = 1`, `ε = 1 / 2`) -/

private lemma pi_div_two_mul_ne_int_mul_pi_div (N : ℕ) [NeZero N] (k : ℤ) :
    Real.pi / (2 * (N : ℝ)) ≠ (k : ℝ) * Real.pi / (N : ℝ) := by
  intro heq
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h2Nne : (2 * (N : ℝ)) ≠ 0 := mul_ne_zero two_ne_zero hNne
  have h1 := (div_eq_div_iff h2Nne hNne).mp heq
  have hmul : (2 * (k : ℝ)) * Real.pi = 1 * Real.pi := by
    have h2 : Real.pi * (N : ℝ) = (2 * (k : ℝ) * Real.pi) * (N : ℝ) := by linarith
    linarith [mul_right_cancel₀ hNne h2]
  have hkZ : (2 * k : ℤ) = 1 := by exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero hmul
  omega

/-- Joint intended-domain witness for odd dimension (`N = 5 > 3`, `Odd 5`, `a = 1`,
`b = π / 10`, `ε = 1 / 2`): `b` avoids all half-period lattice points `k π / 5`, all five
eigenvalues of `harperOp 5 1 (π / 10) (1 / 2)` are strictly distinct, the minimum spacing
`minEigGap` is strictly positive, `det(harperOp 5 1 0 (1 / 2)) ≠ 0`, and negating any
eigenvalue at `(b, ε) = (π / 10, 1 / 2)` yields an eigenvalue at `(π / 10 + π / 5, -1 / 2)`. -/
theorem intended_domain_odd_five_joint_witness :
    (∀ k : ℤ, Real.pi / 10 ≠ k * Real.pi / 5) ∧
      Function.Injective (isHermitian_harperOp 5 1 (Real.pi / 10) (1 / 2)).eigenvaluesInc ∧
      0 < minEigGap (isHermitian_harperOp 5 1 (Real.pi / 10) (1 / 2)) ∧
      (harperOp 5 1 0 (1 / 2)).det ≠ 0 ∧
      (∀ lam ∈ spectrum ℝ (harperOp 5 1 (Real.pi / 10) (1 / 2)),
        -lam ∈ spectrum ℝ (harperOp 5 1 (Real.pi / 10 + Real.pi / 5) (-(1 / 2)))) := by
  have hb5_nat : ∀ k : ℤ, Real.pi / 10 ≠ (k : ℝ) * Real.pi / (5 : ℕ) := fun k ↦ by
    have h := pi_div_two_mul_ne_int_mul_pi_div 5 k; norm_num at h ⊢; exact h
  have hb5 : ∀ k : ℤ, Real.pi / 10 ≠ (k : ℝ) * Real.pi / 5 := fun k ↦ by simpa using hb5_nat k
  have haε : (1 : ℝ) * (1 / 2) ≠ 0 := by norm_num
  refine ⟨hb5, eigenvaluesInc_harperOp_injective 5 hb5_nat haε,
    minEigGap_harperOp_pos (by omega : 2 ≤ 5) hb5_nat haε,
    by rw [det_harperOp_one_zero]; norm_num, fun lam hlam ↦ ?_⟩
  simpa only [Nat.cast_ofNat] using
    neg_mem_spectrum_real_harperOp_add_pi_div_neg_eps_of_odd
      (N := 5) (by decide) 1 (Real.pi / 10) (1 / 2) hlam

/-- Joint intended-domain witness for even dimension `N % 4 = 2` (`N = 6 > 3`, `Even 6`,
`a = 1`, `b = π / 12`, `ε = 1 / 2`): `b` avoids all lattice points `k π / 6`, all six
eigenvalues are strictly distinct, the real spectrum is invariant under `ε ↦ -ε` and symmetric
about `0`, and `det(harperOp 6 1 0 (1 / 2))` has strictly negative real part. -/
theorem intended_domain_even_six_joint_witness :
    (∀ k : ℤ, Real.pi / 12 ≠ k * Real.pi / 6) ∧
      Function.Injective (isHermitian_harperOp 6 1 (Real.pi / 12) (1 / 2)).eigenvaluesInc ∧
      spectrum ℝ (harperOp 6 1 (Real.pi / 12) (1 / 2)) =
        spectrum ℝ (harperOp 6 1 (Real.pi / 12) (-(1 / 2))) ∧
      (∀ lam ∈ spectrum ℝ (harperOp 6 1 (Real.pi / 12) (1 / 2)),
        -lam ∈ spectrum ℝ (harperOp 6 1 (Real.pi / 12) (1 / 2))) ∧
      RCLike.re (harperOp 6 1 0 (1 / 2)).det < 0 := by
  have hb6_nat : ∀ k : ℤ, Real.pi / 12 ≠ (k : ℝ) * Real.pi / (6 : ℕ) := fun k ↦ by
    have h := pi_div_two_mul_ne_int_mul_pi_div 6 k; norm_num at h ⊢; exact h
  have hb6 : ∀ k : ℤ, Real.pi / 12 ≠ (k : ℝ) * Real.pi / 6 := fun k ↦ by simpa using hb6_nat k
  have haε : (1 : ℝ) * (1 / 2) ≠ 0 := by norm_num
  have hEven : Even 6 := by decide
  have hdet_neg : RCLike.re (harperOp 6 1 0 (1 / 2)).det < 0 := by
    rw [det_harperOp_one_zero]
    simp only [show 6 % 4 ≠ 0 by decide, show 6 % 2 ≠ 1 by decide, ↓reduceIte]
    norm_num
  exact ⟨hb6, eigenvaluesInc_harperOp_injective 6 hb6_nat haε,
    spectrum_real_harperOp_neg_eps_of_even hEven 1 (Real.pi / 12) (1 / 2),
    fun lam hlam ↦ neg_mem_spectrum_real_harperOp_of_even hEven 1 (Real.pi / 12) (1 / 2) hlam,
    hdet_neg⟩

/-- Joint intended-domain derivative witness at a half-period lattice point (`N = 4 > 3`,
`a = 1`, `b = π / 4`, `ε = 1 / 2`): all four ascending eigenvalues of
`harperOp 4 1 (π / 4) (1 / 2)` are strictly distinct and every ascending eigenvalue has zero
first derivative with respect to `b` at `b = π / 4`. -/
theorem intended_domain_four_pi_div_four_deriv_witness :
    Function.Injective (isHermitian_harperOp 4 1 (Real.pi / 4) (1 / 2)).eigenvaluesInc ∧
      ∀ n : Fin (Fintype.card (Fin 4)),
        HasDerivAt (fun b ↦ (isHermitian_harperOp 4 1 b (1 / 2)).eigenvaluesInc n) 0
          (Real.pi / 4) := by
  rcases eigenvaluesInc_harperOp_four_pi_div_four_half with ⟨he₀, he₁, he₂, he₃⟩
  set hH := isHermitian_harperOp 4 1 (Real.pi / 4) (1 / 2)
  have hval : ∀ i : Fin (Fintype.card (Fin 4)),
      hH.eigenvaluesInc i = ![-1, -(1 / 2), 1 / 2, 1] (Fin.cast (Fintype.card_fin 4) i) := by
    intro i
    have hi := i.isLt; simp only [Fintype.card_fin] at hi
    rcases (show (i : ℕ) = 0 ∨ (i : ℕ) = 1 ∨ (i : ℕ) = 2 ∨ (i : ℕ) = 3 by omega) with
      h0 | h1 | h2 | h3
    · obtain rfl : i = ⟨0, by simp⟩ := Fin.ext h0; simpa using he₀
    · obtain rfl : i = ⟨1, by simp⟩ := Fin.ext h1; simpa using he₁
    · obtain rfl : i = ⟨2, by simp⟩ := Fin.ext h2; simpa using he₂
    · obtain rfl : i = ⟨3, by simp⟩ := Fin.ext h3; simpa using he₃
  have hvec : ∀ a b : Fin 4,
      ![-1, -(1 / 2 : ℝ), 1 / 2, 1] a = ![-1, -(1 / 2 : ℝ), 1 / 2, 1] b → a = b := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      first | rfl | norm_num [Matrix.cons_val_zero, Matrix.cons_val_one] at hab
  have hinj : Function.Injective hH.eigenvaluesInc := fun i j hij ↦ by
    rw [hval i, hval j] at hij
    exact (Fin.cast_injective _) (hvec _ _ hij)
  refine ⟨hinj, fun n ↦ ?_⟩
  have hinj_nat : Function.Injective
      (isHermitian_harperOp 4 1 (Real.pi / (4 : ℕ)) (1 / 2)).eigenvaluesInc := by
    simpa only [Nat.cast_ofNat] using hinj
  simpa only [Nat.cast_ofNat] using
    hasDerivAt_eigenvaluesInc_harperOp_pi_div 4 1 (1 / 2) n
      (fun m hmn heq ↦ hmn (hinj_nat heq))

private lemma diagonal_pow {N : ℕ} (d : Fin N → ℂ) (m : ℕ) :
    (Matrix.diagonal d) ^ m = Matrix.diagonal fun j : Fin N ↦ d j ^ m := by
  induction m with
  | zero => ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
  | succ m ih => rw [pow_succ, ih, Matrix.diagonal_mul_diagonal]; rfl

private lemma sinAngleOp_eq_diagonal (N : ℕ) :
    sinAngleOp N =
      Matrix.diagonal fun j : Fin N ↦ ((Real.sin (2 * Real.pi * (j : ℝ) / N) : ℝ) : ℂ) := by
  rw [sinAngleOp_def, conjTranspose_clockOp_eq_diagonal, clockOp_def]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply, smul_eq_mul]
  split_ifs with hij
  · subst hij
    rw [inv_pow, omega_def, ← Complex.exp_nat_mul, ← Complex.exp_neg,
      show ((i : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (N : ℂ)) =
        ((2 * Real.pi * (i : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show -(((2 * Real.pi * (i : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) =
        -((2 * Real.pi * (i : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I by ring]
    have hexp :
        Complex.exp (((2 * Real.pi * (i : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) -
          Complex.exp (-((2 * Real.pi * (i : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) =
          2 * Complex.I * Complex.sin ((2 * Real.pi * (i : ℝ) / (N : ℝ) : ℝ) : ℂ) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
    rw [hexp, ← Complex.ofReal_sin]
    have h2I : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
    field_simp [h2I]
  · simp

private lemma trigPolyPotential_diag_apply (N : ℕ) (Q : MvPolynomial (Fin 2) ℝ) (j : Fin N) :
    trigPolyPotential N Q j j =
      ((MvPolynomial.aeval
        ![Real.cos (2 * Real.pi * (j : ℝ) / N),
          Real.sin (2 * Real.pi * (j : ℝ) / N)] Q : ℝ) : ℂ) := by
  rw [trigPolyPotential_def, cosAngleOp_eq_diagonal, sinAngleOp_eq_diagonal]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, diagonal_pow,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, MvPolynomial.aeval_def,
    MvPolynomial.eval₂_eq', Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Algebra.algebraMap_self, RingHom.id_apply, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_pow]

private lemma commute_cosAngleOp_parityOp (N : ℕ) :
    Commute (cosAngleOp N) (parityOp N) := by
  rw [Commute, SemiconjBy]
  calc cosAngleOp N * parityOp N
      = parityOp N * (parityOp N * cosAngleOp N * parityOp N) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, parityOp_mul_self, Matrix.one_mul]
    _ = parityOp N * cosAngleOp N := by rw [parityOp_mul_cosAngleOp_mul_parityOp]

/-- Joint intended-domain witness for generalized polynomial potentials at `N = 5`, `a = 1`,
`b = π / 10`, `ε = 1 / 2`: the two-harmonic trigonometric polynomial
`Q(X_0, X_1) = X_0 + (1 / 4) (2 X_0^2 - 1)` (`cos φ̂ + (1 / 4) cos(2 φ̂)`) admits a bivariate
clock polynomial `P` such that `clockPolyPotential 5 P = trigPolyPotential 5 Q` is Hermitian,
commutes with `parityOp 5`, is non-scalar, is distinct from pure `cosAngleOp 5`, has strictly
distinct eigenvalues in `genHarperOp 5 1 (π / 10) (1 / 2) P`, and satisfies `b ↦ -b` real
spectrum reflection. -/
theorem intended_domain_genHarperOp_two_harmonic_witness :
    let Q : MvPolynomial (Fin 2) ℝ :=
      MvPolynomial.X 0 + MvPolynomial.C (1 / 4 : ℝ) * (2 * MvPolynomial.X 0 ^ 2 - 1)
    ∃ (P : MvPolynomial (Fin 2) ℂ) (hP : (clockPolyPotential 5 P).IsHermitian),
      clockPolyPotential 5 P = trigPolyPotential 5 Q ∧
      Commute (clockPolyPotential 5 P) (parityOp 5) ∧
      (∀ c : ℂ, clockPolyPotential 5 P ≠ c • 1) ∧
      clockPolyPotential 5 P ≠ cosAngleOp 5 ∧
      Function.Injective (isHermitian_genHarperOp 5 1 (Real.pi / 10) (1 / 2) hP).eigenvaluesInc ∧
      spectrum ℝ (genHarperOp 5 1 (Real.pi / 10) (1 / 2) P) =
        spectrum ℝ (genHarperOp 5 1 (-(Real.pi / 10)) (1 / 2) P) := by
  intro Q
  obtain ⟨P, hPQ_symm⟩ := exists_clockPolyPotential_eq_trigPolyPotential 5 Q
  have hPQ : clockPolyPotential 5 P = trigPolyPotential 5 Q := hPQ_symm.symm
  have hP : (clockPolyPotential 5 P).IsHermitian := hPQ ▸ isHermitian_trigPolyPotential 5 Q
  have hQ_op : trigPolyPotential 5 Q =
      cosAngleOp 5 + ((1 / 4 : ℝ) : ℂ) • ((2 : ℂ) • cosAngleOp 5 ^ 2 - 1) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [trigPolyPotential_diag_apply, cosAngleOp_eq_diagonal, diagonal_pow]
      simp only [Q, map_add, map_mul, map_sub, map_pow, map_one, map_ofNat,
        MvPolynomial.aeval_X, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
        Matrix.cons_val_zero, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.diagonal_apply_eq, Matrix.one_apply_eq, smul_eq_mul]
      push_cast; ring
    · rw [trigPolyPotential_apply_of_ne 5 Q hij, cosAngleOp_eq_diagonal, diagonal_pow]
      simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have hcomm : Commute (clockPolyPotential 5 P) (parityOp 5) := by
    rw [hPQ, hQ_op]
    have hc := commute_cosAngleOp_parityOp 5
    exact hc.add_left (((hc.pow_left 2).smul_left (2 : ℂ)).sub_left
      (Commute.one_left (parityOp 5)) |>.smul_left ((1 / 4 : ℝ) : ℂ))
  have hval0 : clockPolyPotential 5 P 0 0 = 5 / 4 := by
    rw [hPQ, hQ_op, cosAngleOp_eq_diagonal, diagonal_pow]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply_eq,
      Matrix.one_apply_eq, Fin.val_zero, CharP.cast_eq_zero, mul_zero, zero_div, Real.cos_zero,
      Complex.ofReal_one, smul_eq_mul]
    norm_num
  have hnonconst : ∀ c : ℂ, clockPolyPotential 5 P ≠ c • 1 := by
    intro c hc_eq
    have hc0 : clockPolyPotential 5 P 0 0 = c := by simpa using congrFun (congrFun hc_eq 0) 0
    have hc1 : clockPolyPotential 5 P 1 1 = c := by simpa using congrFun (congrFun hc_eq 1) 1
    have h01 : clockPolyPotential 5 P 1 1 = 5 / 4 := hc1.trans (hc0.symm.trans hval0)
    set x : ℝ := Real.cos (2 * Real.pi * ((1 : Fin 5) : ℝ) / (5 : ℕ))
    have hdiag1 : cosAngleOp 5 1 1 = (x : ℂ) := by
      rw [cosAngleOp_eq_diagonal, Matrix.diagonal_apply_eq]
    have hdiag1_sq : (cosAngleOp 5 ^ 2) 1 1 = (x : ℂ) ^ 2 := by
      rw [cosAngleOp_eq_diagonal, diagonal_pow, Matrix.diagonal_apply_eq]
    rw [hPQ, hQ_op, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.smul_apply,
      hdiag1, hdiag1_sq, Matrix.one_apply_eq] at h01
    have hquad : x + 1 / 4 * (2 * x ^ 2 - 1) = 5 / 4 := by
      apply Complex.ofReal_injective
      simp only [smul_eq_mul] at h01
      push_cast at h01 ⊢
      exact h01
    have hx_arg : 2 * Real.pi * ((1 : Fin 5) : ℝ) / (5 : ℕ) = 2 * Real.pi / 5 := by simp
    have hx_lt_one : x < 1 := by
      change Real.cos (2 * Real.pi * ((1 : Fin 5) : ℝ) / (5 : ℕ)) < 1
      rw [hx_arg, ← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ (by positivity)
    have hx_ge : -1 ≤ x := Real.neg_one_le_cos _
    nlinarith
  have hne_cos : clockPolyPotential 5 P ≠ cosAngleOp 5 := by
    intro heq
    have h00 := congrFun (congrFun heq 0) 0
    rw [hval0, cosAngleOp_eq_diagonal] at h00
    simp only [Matrix.diagonal_apply_eq, Fin.val_zero, CharP.cast_eq_zero, mul_zero, zero_div,
      Real.cos_zero, Complex.ofReal_one] at h00
    norm_num at h00
  have hb5_nat : ∀ k : ℤ, Real.pi / 10 ≠ (k : ℝ) * Real.pi / (5 : ℕ) := fun k ↦ by
    have h := pi_div_two_mul_ne_int_mul_pi_div 5 k; norm_num at h ⊢; exact h
  refine ⟨P, hP, hPQ, hcomm, hnonconst, hne_cos,
    eigenvaluesInc_genHarperOp_injective 5 (1 / 2) hP hb5_nat one_ne_zero,
    spectrum_real_genHarperOp_neg_b 5 1 (Real.pi / 10) (1 / 2) hcomm⟩

/-- Joint intended-domain witness for Appendix C Mathieu rescaling (`N = 4 > 3`, `a = 2 > 0`,
`ε = 1 / 2`, `λ = 1`, `I = 1 / 2`, `V₀ = 1 / 2`, `ħ = effectivePlanck 4`) together with a
genuine nonzero `2π`-periodic quantum-pendulum wavefunction `ψ(φ) = exp(i φ)` satisfying the
shifted Mathieu differential equation in the free-rotor limit `V₀ = 0` (`q = 0`) alongside the
parameter-rescaling and spacing-ratio identities at `V₀ = 1 / 2` (`eqn:qdon`, `eqn:scale_q`,
repaired `eqn:scale_E`, `eqn:C6`, repaired `eqn:limit`). -/
theorem intended_domain_mathieu_rescaling_witness :
    let ψ : ℝ → ℂ := fun φ ↦ Complex.exp (Complex.I * (φ : ℂ))
    let E' : ℂ := (effectivePlanck 4 : ℂ) ^ 2 / (2 * (1 / 2 : ℂ))
    mathieuPerturbationParam 4 2 (1 / 2) = 4 / Real.pi ^ 2 ∧
      4 * (1 / 2 : ℝ) * (1 / 2 : ℝ) / (effectivePlanck 4) ^ 2 =
        mathieuPerturbationParam 4 2 (1 / 2) ∧
      1 * (effectivePlanck 4) ^ 2 / (8 * (1 / 2 : ℝ)) = mathieuEnergyScale 4 2 1 0 ∧
      harperWellSpacingRatio 4 2 (1 / 2) =
        pendulumWellSpacingRatio (effectivePlanck 4) (1 / 2) (1 / 2) ∧
      (harperWellSpacingRatio 4 2 (1 / 2))⁻¹ ^ 2 = mathieuPerturbationParam 4 2 (1 / 2) ∧
      (∀ φ : ℝ, ψ (φ + 2 * Real.pi) = ψ φ) ∧
      ψ 0 ≠ 0 ∧
      (∀ z : ℝ, deriv (deriv (fun t ↦ ψ (2 * t + Real.pi))) z +
        ((8 * (1 / 2 : ℂ) * E' / (effectivePlanck 4 : ℂ) ^ 2) -
          2 * (4 * (1 / 2 : ℂ) * 0 / (effectivePlanck 4 : ℂ) ^ 2) *
            (Real.cos (2 * z) : ℂ)) * ψ (2 * z + Real.pi) = 0) := by
  intro ψ E'
  have hq : mathieuPerturbationParam 4 2 (1 / 2) = 4 / Real.pi ^ 2 := by
    rw [mathieuPerturbationParam_def]
    push_cast
    ring
  have hparams := mathieu_parameters_of_effectivePlanck (N := 4) (a := 2) (by norm_num) (1 / 2) 1
  have hwell := (harperWellSpacingRatio_eq_pendulumWellSpacingRatio (N := 4) (a := 2) (ε := 1 / 2)
    (by norm_num) (by norm_num)).1
  have hinv := inv_sq_harperWellSpacingRatio_eq_mathieuPerturbationParam (N := 4) (a := 2)
    (ε := 1 / 2) (by norm_num) (by norm_num)
  have hper : ∀ φ : ℝ, ψ (φ + 2 * Real.pi) = ψ φ := fun φ ↦ by
    dsimp [ψ]
    rw [Complex.ofReal_add, mul_add, Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
      show Complex.I * (2 * (Real.pi : ℂ)) = 2 * Real.pi * Complex.I by ring,
      Complex.exp_two_pi_mul_I, mul_one]
  have hnz : ψ 0 ≠ 0 := by
    dsimp [ψ]
    simp
  have harg : ∀ φ : ℝ, HasDerivAt (fun x : ℝ ↦ Complex.I * (x : ℂ)) Complex.I φ := fun φ ↦ by
    simpa [Complex.ofRealCLM_apply] using
      (Complex.ofRealCLM.hasDerivAt (x := φ)).const_mul Complex.I
  have hderiv1 : ∀ φ : ℝ, HasDerivAt ψ (ψ φ * Complex.I) φ := fun φ ↦ (harg φ).cexp
  have hdiff1 : Differentiable ℝ ψ := fun φ ↦ (hderiv1 φ).differentiableAt
  have hderiv1_eq : deriv ψ = fun φ : ℝ ↦ ψ φ * Complex.I :=
    funext fun φ ↦ (hderiv1 φ).deriv
  have hderiv2 : ∀ φ : ℝ, HasDerivAt (deriv ψ) (-ψ φ) φ := fun φ ↦ by
    rw [hderiv1_eq]
    simpa [mul_assoc, Complex.I_mul_I] using (hderiv1 φ).mul_const Complex.I
  have hdiff2 : Differentiable ℝ (deriv ψ) := fun φ ↦ (hderiv2 φ).differentiableAt
  have hhbar_real : effectivePlanck 4 ≠ 0 := by
    rw [effectivePlanck_def]
    positivity
  have hhbar : (effectivePlanck 4 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hhbar_real
  have hI : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have hsch : ∀ φ : ℝ,
      -((effectivePlanck 4 : ℂ) ^ 2 / (2 * (1 / 2 : ℂ))) * deriv (deriv ψ) φ -
        ((0 : ℂ) * (Real.cos φ : ℂ)) * ψ φ = E' * ψ φ := fun φ ↦ by
    rw [(hderiv2 φ).deriv]
    dsimp [E']
    ring
  have hode := mathieu_ode_of_pendulum_schrodinger_shifted hhbar hI hdiff1 hdiff2 hsch
  refine ⟨hq, ?_, ?_, ?_, hinv, hper, hnz, hode⟩
  · simpa using hparams.1
  · simpa [mul_comm] using hparams.2
  · simpa using hwell

end Papers.arxiv_2507_11696
