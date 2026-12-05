module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengjie Yang, Ching Hua Lee, "Beyond
   symmetry protection: Robust feedback-enforced edge states in non-Hermitian stacked quantum
   spin Hall systems", arXiv:2507.17295 (v3), https://arxiv.org/abs/2507.17295v3, DOI:
   https://doi.org/10.1016/j.newton.2026.100726. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_17295.BulkSpectrumCriterion
public import PaperLib.Analysis.Matrix.Perturbation

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# General-Gap $\mathcal{PT}$ Dimer and Double-OBC Bulk Imaginary Spectrum Bound

This module formalizes Supplemental Material Section S1 (v3 Eqs. (S16)–(S20),
`arxiv_v3.tex:1089–1121`) and all analytical results of Supplemental Material Section S2
(`\label{sec:OBC-bound}`, `arxiv_v3.tex:1160–1245`, Eqs. (S24)–(S32)) under standard Lean axioms.

## Main declarations

1. **General-gap $\mathcal{PT}$-symmetric dimer (`arxiv_v3.tex:1089–1116`, Eqs. (S16)–(S19))**:
   - `ptDimerHamWithGap`, `ptDimerHamWithGap_def`, `ptDimerHamWithGap_eq_pauliVecMat`,
     `ptDimerHamWithGap_eq_ptDimerHam`, `ptDimerHamWithGap_trace`, `ptDimerHamWithGap_charpoly`,
     `ptDimerHamWithGap_eigenvalues_real_iff`, `ptDimerHamWithGap_eigenvalues_real_iff_of_nonneg`.
   - `ptDimerHamWithGap_div_eigenvalues_real_iff`,
     `ptDimerHamWithGap_div_eigenvalues_real_iff_of_nonneg`,
     `ptDimerHamWithGap_div_eigenvalues_real_iff_mul`.
2. **Exact $\ell^2$ operator norm vs. Frobenius scaling of `bdgCouplingMat` (`arxiv_v3.tex:1190`)**:
   - `l2_opNorm_bdgCouplingMat`: $\|V\|_2 = |\mu| + |\nu|$.
   - `erratum_sec_S2_couplingNorm_ne_sqrt`, `l2_opNorm_bdgCouplingMat_benchmark`,
     `erratum_sec_S2_couplingNorm_benchmark_lt`: refutes $\|V\|_2 = \sqrt{\mu^2 + \nu^2}$ for all
     $\mu, \nu \ne 0$ (and at $\mu = \nu = 1/2$, $\|V\|_2 = 1 > \sqrt{1/2}$).
   - `frobenius_sq_bdgCouplingMat`, `sqrt_sum_sq_eq_frobenius_div_sqrt_two`: proves
     $\|V\|_F^2 = 2(\mu^2 + \nu^2)$, identifying $\sqrt{\mu^2 + \nu^2} = \|V\|_F / \sqrt{2}$.
3. **Diagonalizable resolvent bound (`arxiv_v3.tex:1210–1216`, Eq. (S28) `\label{eq:G-bound}`)**:
   - `isUnit_sub_scalar_and_l2_opNorm_inv_le_of_diagonalizable`.
4. **End-to-end boundary self-energy (`arxiv_v3.tex:1205–1230`, Eqs. (S27), (S29), (S30))**:
   - `endToEndSelfEnergy`, `endToEndSelfEnergy_def`, `isHermitian_endToEndSelfEnergy`,
     `l2_opNorm_endToEndSelfEnergy_le_mul`, `l2_opNorm_endToEndSelfEnergy_le`,
     `l2_opNorm_endToEndSelfEnergy_le_of_diagonalizable`.
5. **Combined double-OBC bulk bound & $L = 40$ benchmark (`arxiv_v3.tex:1191–1243`,
   Eq. (S26) `\label{eq:OBC-bound}` & Eqs. (S31)–(S32))**:
   - `obcBulkImBound`, `obcBulkImBound_def`, `obcBulkImBoundSharp`, `obcBulkImBoundSharp_def`,
     `obcBulkImBoundSharp_eq_l2_opNorm`, `obcBulkImBound_le_sharp`, `obcBulkImBound_lt_sharp`,
     `tendsto_obcBulkImBound`, `tendsto_obcBulkImBoundSharp`.
   - `obcBulkImBound_sw_benchmark`, `obcBulkImBoundSharp_sw_benchmark`, `exp_neg_eight_lt`,
     `boundary_tail_benchmark_lt`, `obcBulkImBound_benchmark_lt`,
     `obcBulkImBoundSharp_benchmark_lt`.

## Formalization notes

* **Supplemental Material Section S2, Eq. (S26) (`arxiv_v3.tex:1190–1199`)**: Line 1190 writes
  $\|V\|_2 = \sqrt{\mu^2 + \nu^2}$ for $V = \mu\mathbb{1}_2 + \nu\sigma_x$ and obtains the
  Schrieffer–Wolff term $\gamma(\mu^2 + \nu^2) / \Delta E_\ast^2$ in Eq. (S26). Because $V$ has
  eigenvalues $\mu \pm \nu$, its exact $\ell^2$ spectral
  operator norm is $\|V\|_2 = |\mu| + |\nu|$ (`l2_opNorm_bdgCouplingMat`), whereas its Frobenius
  norm satisfies $\|V\|_F^2 = 2(\mu^2 + \nu^2)$ (`frobenius_sq_bdgCouplingMat`), so
  $\sqrt{\mu^2 + \nu^2} = \|V\|_F / \sqrt{2} < \|V\|_2$ whenever $\mu, \nu \ne 0$
  (`erratum_sec_S2_couplingNorm_ne_sqrt`, with $\|V\|_2 = 1$ vs. $\sqrt{1/2} < 1$ at
  $\mu = \nu = 1/2$). Both the stated bound `obcBulkImBound` (SW term $1/400$) and the sharp
  operator-norm bound `obcBulkImBoundSharp` (SW term $1/200$) remain strictly below $7/1000 < \gamma
  = 1/50$ across $C \in [1, 5], \xi \in [3, 5]$ at $L = 40$ (`obcBulkImBound_benchmark_lt`,
  `obcBulkImBoundSharp_benchmark_lt`).
-/

public section

namespace Papers.arxiv_2507_17295

/-! ### Section 1: General-Gap $\mathcal{PT}$-Symmetric Dimer (Supp. Mat. S1 Eqs. (S16)–(S19)) -/

section GeneralGapPtDimer

/-- General-gap $2 \times 2$ $\mathcal{PT}$-symmetric dimer Hamiltonian
$$H_{\mathcal{PT}} = \begin{pmatrix} i\gamma & J_{\mathrm{eff}} \\
J_{\mathrm{eff}} & -i\gamma \end{pmatrix}$$
from Supplemental Material Section S1 Eq. (S16) (`\label{eq:PT_dimer_reply}`,
`arxiv_v3.tex:1089–1098`). -/
noncomputable def ptDimerHamWithGap (γ J_eff : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.I * γ, (J_eff : ℂ); (J_eff : ℂ), -Complex.I * γ]

/-- Definitional matrix-literal expansion of `ptDimerHamWithGap`. -/
theorem ptDimerHamWithGap_def (γ J_eff : ℝ) :
    ptDimerHamWithGap γ J_eff =
      !![Complex.I * γ, (J_eff : ℂ); (J_eff : ℂ), -Complex.I * γ] := by rfl

/-- Pauli-vector identity `ptDimerHamWithGap γ J_eff = pauliVecMat J_eff 0 (I * γ)`. -/
theorem ptDimerHamWithGap_eq_pauliVecMat (γ J_eff : ℝ) :
    ptDimerHamWithGap γ J_eff =
      QuantumInformation.pauliVecMat (J_eff : ℂ) 0 (Complex.I * γ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ptDimerHamWithGap_def]

/-- Reduction to `ptDimerHam`: `ptDimerHamWithGap γ J_eff = ptDimerHam γ 1 J_eff`. -/
theorem ptDimerHamWithGap_eq_ptDimerHam (γ J_eff : ℝ) :
    ptDimerHamWithGap γ J_eff = ptDimerHam γ 1 J_eff := by
  rw [ptDimerHamWithGap_eq_pauliVecMat, ptDimerHam_def, one_mul]

/-- `ptDimerHamWithGap γ J_eff` is traceless. -/
@[simp]
theorem ptDimerHamWithGap_trace (γ J_eff : ℝ) : (ptDimerHamWithGap γ J_eff).trace = 0 := by
  rw [ptDimerHamWithGap_eq_ptDimerHam, ptDimerHam_trace]

/-- Characteristic polynomial of `ptDimerHamWithGap γ J_eff`:
$\chi_{H_{\mathcal{PT}}}(X) = X^2 - (J_{\mathrm{eff}}^2 - \gamma^2)$. -/
theorem ptDimerHamWithGap_charpoly (γ J_eff : ℝ) :
    (ptDimerHamWithGap γ J_eff).charpoly =
      Polynomial.X ^ 2 - Polynomial.C ((J_eff : ℂ) ^ 2 - (γ : ℂ) ^ 2) := by
  rw [ptDimerHamWithGap_eq_ptDimerHam, ptDimerHam_charpoly,
    sub_eq_add_neg (Polynomial.X ^ 2), ← Polynomial.C_neg]
  congr 2; push_cast; ring

/-- Exact spectral reality criterion for `ptDimerHamWithGap γ J_eff`: every characteristic root is
real if and only if $|\gamma| \le |J_{\mathrm{eff}}|$. -/
theorem ptDimerHamWithGap_eigenvalues_real_iff (γ J_eff : ℝ) :
    (∀ E : ℂ, (ptDimerHamWithGap γ J_eff).charpoly.IsRoot E → E.im = 0) ↔
      |γ| ≤ |J_eff| := by
  rw [ptDimerHamWithGap_eq_ptDimerHam, ptDimerHam_eigenvalues_real_iff, one_mul]

/-- **Supplemental Material Eq. (S18) (`\label{eq:PT_condition_general_reply}`,
`arxiv_v3.tex:1108–1110`)**: for $\gamma \ge 0$, `ptDimerHamWithGap γ J_eff` has purely real
eigenvalues if and only if $\gamma \le |J_{\mathrm{eff}}|$. -/
theorem ptDimerHamWithGap_eigenvalues_real_iff_of_nonneg {γ J_eff : ℝ} (hγ : 0 ≤ γ) :
    (∀ E : ℂ, (ptDimerHamWithGap γ J_eff).charpoly.IsRoot E → E.im = 0) ↔
      γ ≤ |J_eff| := by
  rw [ptDimerHamWithGap_eigenvalues_real_iff, abs_of_nonneg hγ]

/-- General-gap Schrieffer–Wolff dimer criterion (`J_eff = 2 * μ * ν / ΔE`, `ΔE ≠ 0`): every
characteristic root is real if and only if $|\gamma| \le |2\mu\nu / \Delta E|$. -/
theorem ptDimerHamWithGap_div_eigenvalues_real_iff {γ μ ν ΔE : ℝ} (_hΔ : ΔE ≠ 0) :
    (∀ E : ℂ, (ptDimerHamWithGap γ (2 * μ * ν / ΔE)).charpoly.IsRoot E → E.im = 0) ↔
      |γ| ≤ |2 * μ * ν / ΔE| :=
  ptDimerHamWithGap_eigenvalues_real_iff γ (2 * μ * ν / ΔE)

/-- **Supplemental Material Eq. (S19) (`\label{eq:criterion_general_with_gap_reply}`,
`arxiv_v3.tex:1113–1115`)**: for $\gamma \ge 0$ and $\Delta E \ne 0$,
`ptDimerHamWithGap γ (2 * μ * ν / ΔE)` has purely real spectrum if and only if
$\gamma \le |2\mu\nu / \Delta E|$. -/
theorem ptDimerHamWithGap_div_eigenvalues_real_iff_of_nonneg {γ μ ν ΔE : ℝ}
    (hγ : 0 ≤ γ) (hΔ : ΔE ≠ 0) :
    (∀ E : ℂ, (ptDimerHamWithGap γ (2 * μ * ν / ΔE)).charpoly.IsRoot E → E.im = 0) ↔
      γ ≤ |2 * μ * ν / ΔE| := by
  rw [ptDimerHamWithGap_div_eigenvalues_real_iff hΔ, abs_of_nonneg hγ]

/-- Cleared-denominator general-gap criterion: for $\Delta E \ne 0$,
`ptDimerHamWithGap γ (2 * μ * ν / ΔE)` has purely real spectrum if and only if
$|\gamma| \cdot |\Delta E| \le |2\mu\nu|$. -/
theorem ptDimerHamWithGap_div_eigenvalues_real_iff_mul {γ μ ν ΔE : ℝ} (hΔ : ΔE ≠ 0) :
    (∀ E : ℂ, (ptDimerHamWithGap γ (2 * μ * ν / ΔE)).charpoly.IsRoot E → E.im = 0) ↔
      |γ| * |ΔE| ≤ |2 * μ * ν| := by
  rw [ptDimerHamWithGap_div_eigenvalues_real_iff hΔ, abs_div, le_div_iff₀ (abs_pos.mpr hΔ)]

end GeneralGapPtDimer

/-! ### Section 2: Exact $\ell^2$ Operator Norm of `bdgCouplingMat` (Supp. Mat. S2) -/

section L2CouplingNorm

open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_one_le_two : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 1 := by
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]; simp

/-- Exact spectral ($\ell^2$ operator) norm of $V = \mu\mathbb{1}_2 + \nu\sigma_x$:
$\|V\|_2 = |\mu| + |\nu|$. -/
theorem l2_opNorm_bdgCouplingMat (μ ν : ℝ) : ‖bdgCouplingMat μ ν‖ = |μ| + |ν| := by
  apply le_antisymm
  · rw [bdgCouplingMat_def]
    have h1 : ‖(μ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ |μ| := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg μ) l2_opNorm_one_le_two
    let P := QuantumInformation.pauliVecMat (ν : ℂ) 0 0
    have hP_sq : ‖P‖ * ‖P‖ ≤ |ν| * |ν| := by
      have hPh : P.conjTranspose = P := by simp [P]
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self P, hPh]
      have hPP : P * P = ((ν ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        dsimp only [P]
        rw [QuantumInformation.pauliVecMat_mul_self]
        simp
      rw [hPP, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_sq, ← sq_abs ν, sq]
      exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg ν) (abs_nonneg ν)) l2_opNorm_one_le_two
    have h2 : ‖P‖ ≤ |ν| := by
      by_contra! hlt
      exact absurd hP_sq (not_le.mpr (mul_self_lt_mul_self (abs_nonneg ν) hlt))
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  · let s : ℝ := if 0 ≤ μ * ν then 1 else -1
    have hs2 : s * s = 1 := by by_cases h : 0 ≤ μ * ν <;> simp [s, h]
    let v : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, (s : ℂ)]
    have hv_ne : v ≠ 0 := fun h ↦ by
      have h0 := congr_arg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 0) h
      simp [v] at h0
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    have heig : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (bdgCouplingMat μ ν) v =
        ((μ + s * ν : ℝ) : ℂ) • v := by
      apply WithLp.ofLp_injective 2
      rw [Matrix.ofLp_toEuclideanCLM]
      ext i; fin_cases i
      · simp [v, bdgCouplingMat_def, Matrix.mulVec, dotProduct]
        ring
      · have hs2C : (s : ℂ) ^ 2 = 1 := by rw [sq]; exact_mod_cast hs2
        simp [v, bdgCouplingMat_def, Matrix.mulVec, dotProduct]
        ring_nf; rw [hs2C]; ring
    have hle : |μ + s * ν| * ‖v‖ ≤ ‖bdgCouplingMat μ ν‖ * ‖v‖ := by
      calc
        |μ + s * ν| * ‖v‖ = ‖((μ + s * ν : ℝ) : ℂ) • v‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        _ = ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (bdgCouplingMat μ ν) v‖ := by
          rw [heig]
        _ ≤ ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (bdgCouplingMat μ ν)‖ * ‖v‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ = ‖bdgCouplingMat μ ν‖ * ‖v‖ := by rw [← Matrix.cstar_norm_def]
    have habs_le : |μ + s * ν| ≤ ‖bdgCouplingMat μ ν‖ := le_of_mul_le_mul_right hle hv_pos
    have hsum : |μ + s * ν| = |μ| + |ν| := by
      have hsq : |μ + s * ν| ^ 2 = (|μ| + |ν|) ^ 2 := by
        rw [sq_abs]
        by_cases h : 0 ≤ μ * ν
        · simp only [s, h, ↓reduceIte, one_mul]
          rw [add_sq, add_sq, sq_abs, sq_abs, mul_assoc 2 |μ| |ν|, ← abs_mul, abs_of_nonneg h]
          ring
        · simp only [s, h, ↓reduceIte, neg_mul, one_mul]
          have hneg : -(μ * ν) = |μ * ν| := (abs_of_neg (lt_of_not_ge h)).symm
          rw [add_sq, add_sq, sq_abs, sq_abs, mul_assoc 2 |μ| |ν|, ← abs_mul, ← hneg]
          ring
      exact (sq_eq_sq₀ (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))).mp hsq
    rwa [← hsum]

/-- **Supplemental Material Section S2 (`arxiv_v3.tex:1190`) coupling-norm discrepancy**:
whenever both $\mu \ne 0$ and $\nu \ne 0$, the strict inequality
$\sqrt{\mu^2 + \nu^2} < \|V\|_2 = |\mu| + |\nu|$ holds, so $\|V\|_2 \ne \sqrt{\mu^2 + \nu^2}$. -/
theorem erratum_sec_S2_couplingNorm_ne_sqrt {μ ν : ℝ} (hμ : μ ≠ 0) (hν : ν ≠ 0) :
    Real.sqrt (μ ^ 2 + ν ^ 2) < ‖bdgCouplingMat μ ν‖ ∧
      ‖bdgCouplingMat μ ν‖ ≠ Real.sqrt (μ ^ 2 + ν ^ 2) := by
  rw [l2_opNorm_bdgCouplingMat]
  have hlt : Real.sqrt (μ ^ 2 + ν ^ 2) < |μ| + |ν| := by
    refine (Real.sqrt_lt' (add_pos (abs_pos.mpr hμ) (abs_pos.mpr hν))).mpr ?_
    have hprod : 0 < 2 * |μ| * |ν| := by positivity
    linarith [show (|μ| + |ν|) ^ 2 = μ ^ 2 + ν ^ 2 + 2 * |μ| * |ν| by
      rw [add_sq, sq_abs, sq_abs]; ring]
  exact ⟨hlt, ne_of_gt hlt⟩

/-- Exact spectral norm of `bdgCouplingMat (1 / 2) (1 / 2)` at the paper's benchmark:
$\|V\|_2 = 1$. -/
theorem l2_opNorm_bdgCouplingMat_benchmark : ‖bdgCouplingMat (1 / 2) (1 / 2)‖ = 1 := by
  rw [l2_opNorm_bdgCouplingMat]; norm_num

/-- Explicit numerical counterexample to $\|V\|_2 = \sqrt{\mu^2 + \nu^2}$ (`arxiv_v3.tex:1190`) at
$\mu = \nu = 1/2$: $\sqrt{(1/2)^2 + (1/2)^2} < \|V\|_2 = 1$. -/
theorem erratum_sec_S2_couplingNorm_benchmark_lt :
    Real.sqrt ((1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2) < ‖bdgCouplingMat (1 / 2) (1 / 2)‖ :=
  (erratum_sec_S2_couplingNorm_ne_sqrt (by norm_num) (by norm_num)).1

/-- Exact squared Frobenius norm of `bdgCouplingMat μ ν`:
$\|V\|_F^2 = \sum_{i,j} \|V_{ij}\|^2 = 2(\mu^2 + \nu^2)$. -/
theorem frobenius_sq_bdgCouplingMat (μ ν : ℝ) :
    ∑ i : Fin 2, ∑ j : Fin 2, ‖bdgCouplingMat μ ν i j‖ ^ 2 = 2 * (μ ^ 2 + ν ^ 2) := by
  have h01 : (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := Matrix.one_apply_ne (by decide)
  have h10 : (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := Matrix.one_apply_ne (by decide)
  simp only [Fin.sum_univ_two, bdgCouplingMat_def, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, h01, h10, QuantumInformation.pauliVecMat_apply_zero_zero,
    QuantumInformation.pauliVecMat_apply_zero_one,
    QuantumInformation.pauliVecMat_apply_one_zero,
    QuantumInformation.pauliVecMat_apply_one_one, smul_eq_mul, mul_one, mul_zero,
    add_zero, zero_add, sub_zero, neg_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

/-- Explanation of the `arxiv_v3.tex:1190` expression $\sqrt{\mu^2 + \nu^2}$: it equals the
normalized Frobenius norm $\|V\|_F / \sqrt{2}$ rather than the spectral norm $\|V\|_2$. -/
theorem sqrt_sum_sq_eq_frobenius_div_sqrt_two (μ ν : ℝ) :
    Real.sqrt (μ ^ 2 + ν ^ 2) =
      Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, ‖bdgCouplingMat μ ν i j‖ ^ 2) / Real.sqrt 2 := by
  rw [frobenius_sq_bdgCouplingMat, Real.sqrt_mul zero_le_two, mul_div_cancel_left₀ _
    (Real.sqrt_ne_zero'.mpr two_pos)]

end L2CouplingNorm

/-! ### Section 3: Diagonalizable Resolvent Bound (Supp. Mat. S2 Eq. (S28)) -/

section ResolventBound

open scoped Matrix.Norms.L2Operator

/-- **Supplemental Material Eq. (S28) (`\label{eq:G-bound}`, `arxiv_v3.tex:1210–1216`)**:
For a diagonalizable matrix $H = X \mathrm{diag}(d) X^{-1}$ with $X$ invertible and
spectral separation $\Delta_{\mathrm{loc}} \le \|d_i - E_0\|$ ($\Delta_{\mathrm{loc}} > 0$) for all
$i$, the shifted matrix $H - E_0 \mathbb{1}$ is invertible and its resolvent satisfies
$\|(H - E_0 \mathbb{1})^{-1}\|_2 \le \kappa(X) / \Delta_{\mathrm{loc}}$. -/
theorem isUnit_sub_scalar_and_l2_opNorm_inv_le_of_diagonalizable
    {n : Type*} [Fintype n] [DecidableEq n]
    {H X : Matrix n n ℂ} {d : n → ℂ} (hX : IsUnit X) (hH : H = X * Matrix.diagonal d * X⁻¹)
    (E₀ : ℂ) {Δ_loc : ℝ} (hΔ : 0 < Δ_loc) (hdist : ∀ i : n, Δ_loc ≤ ‖d i - E₀‖) :
    IsUnit (H - E₀ • 1) ∧ ‖(H - E₀ • 1)⁻¹‖ ≤ X.l2CondNumber / Δ_loc := by
  have hdetX : IsUnit X.det := X.isUnit_iff_isUnit_det.mp hX
  have hXinv : IsUnit X⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hX
  have hXX : X * X⁻¹ = 1 := Matrix.mul_nonsing_inv X hdetX
  let w : n → ℂ := fun i ↦ d i - E₀
  have hw_ne : ∀ i : n, w i ≠ 0 := fun i ↦ norm_pos_iff.mp (hΔ.trans_le (hdist i))
  have hfac : H - E₀ • (1 : Matrix n n ℂ) = X * Matrix.diagonal w * X⁻¹ := by
    have hE : E₀ • (1 : Matrix n n ℂ) = X * Matrix.diagonal (fun _ ↦ E₀) * X⁻¹ := by
      rw [show Matrix.diagonal (fun _ : n ↦ E₀) = E₀ • (1 : Matrix n n ℂ) from by
        ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij],
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hXX]
    rw [hH, hE, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
  have hD_mul : Matrix.diagonal w * Matrix.diagonal (fun i ↦ (w i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, Matrix.one_apply, hij, hw_ne]
  have hD_mul' : Matrix.diagonal (fun i ↦ (w i)⁻¹) * Matrix.diagonal w = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, Matrix.one_apply, hij, hw_ne]
  have hD_unit : IsUnit (Matrix.diagonal w) :=
    ⟨⟨Matrix.diagonal w, Matrix.diagonal (fun i ↦ (w i)⁻¹), hD_mul, hD_mul'⟩, rfl⟩
  have hunit : IsUnit (H - E₀ • (1 : Matrix n n ℂ)) := hfac ▸ (hX.mul hD_unit).mul hXinv
  have hinv_eq : (H - E₀ • (1 : Matrix n n ℂ))⁻¹ =
      X * Matrix.diagonal (fun i ↦ (w i)⁻¹) * X⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hfac]
    calc (X * Matrix.diagonal w * X⁻¹) * (X * Matrix.diagonal (fun i ↦ (w i)⁻¹) * X⁻¹)
        = X * Matrix.diagonal w * (X⁻¹ * X) * Matrix.diagonal (fun i ↦ (w i)⁻¹) * X⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = X * (Matrix.diagonal w * Matrix.diagonal (fun i ↦ (w i)⁻¹)) * X⁻¹ := by
          rw [Matrix.nonsing_inv_mul X hdetX, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = X * 1 * X⁻¹ := by rw [hD_mul]
      _ = 1 := by rw [Matrix.mul_one, hXX]
  have hwinv_le : ‖fun i : n ↦ (w i)⁻¹‖ ≤ Δ_loc⁻¹ := by
    refine (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hΔ.le)).mpr fun i ↦ ?_
    rw [norm_inv]
    exact inv_anti₀ hΔ (hdist i)
  refine ⟨hunit, ?_⟩
  rw [hinv_eq]
  calc
    ‖X * Matrix.diagonal (fun i ↦ (w i)⁻¹) * X⁻¹‖
      ≤ ‖X * Matrix.diagonal (fun i ↦ (w i)⁻¹)‖ * ‖X⁻¹‖ := norm_mul_le _ _
    _ ≤ (‖X‖ * ‖Matrix.diagonal (fun i ↦ (w i)⁻¹)‖) * ‖X⁻¹‖ :=
      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ = X.l2CondNumber * ‖fun i : n ↦ (w i)⁻¹‖ := by
      rw [Matrix.l2_opNorm_diagonal, Matrix.l2CondNumber_def]; ring
    _ ≤ X.l2CondNumber * Δ_loc⁻¹ := mul_le_mul_of_nonneg_left hwinv_le X.l2CondNumber_nonneg
    _ = X.l2CondNumber / Δ_loc := (div_eq_mul_inv _ _).symm

end ResolventBound

/-! ### Section 4: End-to-End Boundary Self-Energy Bound (Supp. Mat. S2 Eqs. (S27)–(S30)) -/

section EndToEndSelfEnergy

open scoped Matrix Matrix.Norms.L2Operator

/-- End-to-end boundary self-energy $R(L; E_0) = B_L^\dagger G_{1L}(E_0) B_R + \mathrm{h.c.}$
from Supplemental Material Eq. (S27) (`\label{eq:C-endtoend}`, `arxiv_v3.tex:1205–1208`). -/
def endToEndSelfEnergy {n : Type*} [Fintype n] (B_L G B_R : Matrix n n ℂ) : Matrix n n ℂ :=
  B_Lᴴ * G * B_R + (B_Lᴴ * G * B_R)ᴴ

/-- Definitional expansion of `endToEndSelfEnergy`. -/
theorem endToEndSelfEnergy_def {n : Type*} [Fintype n] (B_L G B_R : Matrix n n ℂ) :
    endToEndSelfEnergy B_L G B_R = B_Lᴴ * G * B_R + (B_Lᴴ * G * B_R)ᴴ := by rfl

/-- `endToEndSelfEnergy B_L G B_R` is always Hermitian. -/
theorem isHermitian_endToEndSelfEnergy {n : Type*} [Fintype n] (B_L G B_R : Matrix n n ℂ) :
    (endToEndSelfEnergy B_L G B_R).IsHermitian := by
  rw [Matrix.IsHermitian, endToEndSelfEnergy_def, Matrix.conjTranspose_add,
    Matrix.conjTranspose_conjTranspose, add_comm]

/-- Spectral norm bound on `endToEndSelfEnergy` in terms of `‖B_L‖`, `‖B_R‖`, and `‖G‖`. -/
theorem l2_opNorm_endToEndSelfEnergy_le_mul {n : Type*} [Fintype n] [DecidableEq n]
    (B_L G B_R : Matrix n n ℂ) :
    ‖endToEndSelfEnergy B_L G B_R‖ ≤ 2 * ‖B_L‖ * ‖B_R‖ * ‖G‖ := by
  rw [endToEndSelfEnergy_def]
  have h1 : ‖B_Lᴴ * G * B_R‖ ≤ ‖B_L‖ * ‖B_R‖ * ‖G‖ := by
    calc
      ‖B_Lᴴ * G * B_R‖ ≤ ‖B_Lᴴ * G‖ * ‖B_R‖ := norm_mul_le _ _
      _ ≤ (‖B_Lᴴ‖ * ‖G‖) * ‖B_R‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ = ‖B_L‖ * ‖B_R‖ * ‖G‖ := by rw [Matrix.l2_opNorm_conjTranspose]; ring
  calc
    ‖B_Lᴴ * G * B_R + (B_Lᴴ * G * B_R)ᴴ‖
      ≤ ‖B_Lᴴ * G * B_R‖ + ‖(B_Lᴴ * G * B_R)ᴴ‖ := norm_add_le _ _
    _ = 2 * ‖B_Lᴴ * G * B_R‖ := by rw [Matrix.l2_opNorm_conjTranspose]; ring
    _ ≤ 2 * (‖B_L‖ * ‖B_R‖ * ‖G‖) := mul_le_mul_of_nonneg_left h1 zero_le_two
    _ = 2 * ‖B_L‖ * ‖B_R‖ * ‖G‖ := by ring

/-- **Supplemental Material Eq. (S29) (`\label{eq:R-bound}`, `arxiv_v3.tex:1217–1223`)**:
under `‖G‖ ≤ c * Real.exp (-L / ξ)`, the end-to-end self-energy obeys
`‖endToEndSelfEnergy B_L G B_R‖ ≤ (2 * ‖B_L‖ * ‖B_R‖ * c) * Real.exp (-L / ξ)`. -/
theorem l2_opNorm_endToEndSelfEnergy_le {n : Type*} [Fintype n] [DecidableEq n]
    (B_L G B_R : Matrix n n ℂ) {c L ξ : ℝ} (hG : ‖G‖ ≤ c * Real.exp (-L / ξ)) :
    ‖endToEndSelfEnergy B_L G B_R‖ ≤ (2 * ‖B_L‖ * ‖B_R‖ * c) * Real.exp (-L / ξ) := by
  calc
    ‖endToEndSelfEnergy B_L G B_R‖ ≤ 2 * ‖B_L‖ * ‖B_R‖ * ‖G‖ :=
      l2_opNorm_endToEndSelfEnergy_le_mul B_L G B_R
    _ ≤ 2 * ‖B_L‖ * ‖B_R‖ * (c * Real.exp (-L / ξ)) :=
      mul_le_mul_of_nonneg_left hG (by positivity)
    _ = (2 * ‖B_L‖ * ‖B_R‖ * c) * Real.exp (-L / ξ) := by ring

/-- **Supplemental Material Eqs. (S28)–(S30) (`arxiv_v3.tex:1210–1230`)**:
combining `isUnit_sub_scalar_and_l2_opNorm_inv_le_of_diagonalizable` with
`l2_opNorm_endToEndSelfEnergy_le`, if `H = X * diagonal d * X⁻¹` has distance at least
`Δ_loc > 0` from `E₀` and `‖G‖ ≤ ‖(H - E₀ • 1)⁻¹‖ * Real.exp (-L / ξ)`, then
`‖endToEndSelfEnergy B_L G B_R‖ ≤ (2 * ‖B_L‖ * ‖B_R‖ * (X.l2CondNumber / Δ_loc)) * exp (-L / ξ)`. -/
theorem l2_opNorm_endToEndSelfEnergy_le_of_diagonalizable
    {n : Type*} [Fintype n] [DecidableEq n]
    (B_L G B_R : Matrix n n ℂ) {H X : Matrix n n ℂ} {d : n → ℂ} (hX : IsUnit X)
    (hH : H = X * Matrix.diagonal d * X⁻¹) (E₀ : ℂ) {Δ_loc L ξ : ℝ} (hΔ : 0 < Δ_loc)
    (hdist : ∀ i : n, Δ_loc ≤ ‖d i - E₀‖)
    (hG : ‖G‖ ≤ ‖(H - E₀ • 1)⁻¹‖ * Real.exp (-L / ξ)) :
    ‖endToEndSelfEnergy B_L G B_R‖ ≤
      (2 * ‖B_L‖ * ‖B_R‖ * (X.l2CondNumber / Δ_loc)) * Real.exp (-L / ξ) := by
  have hres :=
    (isUnit_sub_scalar_and_l2_opNorm_inv_le_of_diagonalizable hX hH E₀ hΔ hdist).2
  have hG' : ‖G‖ ≤ (X.l2CondNumber / Δ_loc) * Real.exp (-L / ξ) :=
    hG.trans (mul_le_mul_of_nonneg_right hres (Real.exp_pos _).le)
  exact l2_opNorm_endToEndSelfEnergy_le B_L G B_R hG'

end EndToEndSelfEnergy

/-! ### Section 5: Combined Double-OBC Bulk Bound & $L = 40$ Benchmark (Eqs. (S26), (S31)–(S32)) -/

section CombinedObcBound

open scoped Matrix.Norms.L2Operator

/-- Stated double-OBC bulk imaginary-part bound from Supplemental Material Eq. (S26)
(`\label{eq:OBC-bound}`, `arxiv_v3.tex:1191–1200`):
$\frac{\gamma(\mu^2 + \nu^2)}{\Delta E_\ast^2} + C e^{-L / \xi}$. -/
noncomputable def obcBulkImBound (γ μ ν ΔE C L ξ : ℝ) : ℝ :=
  γ * (μ ^ 2 + ν ^ 2) / ΔE ^ 2 + C * Real.exp (-L / ξ)

/-- Definitional expansion of `obcBulkImBound`. -/
theorem obcBulkImBound_def (γ μ ν ΔE C L ξ : ℝ) :
    obcBulkImBound γ μ ν ΔE C L ξ = γ * (μ ^ 2 + ν ^ 2) / ΔE ^ 2 + C * Real.exp (-L / ξ) := by
  rfl

/-- Sharp double-OBC bulk imaginary-part bound using the exact spectral operator norm
$\|V\|_2 = |\mu| + |\nu|$ in place of $\sqrt{\mu^2 + \nu^2}$:
$\frac{\gamma(|\mu| + |\nu|)^2}{\Delta E_\ast^2} + C e^{-L / \xi}$. -/
noncomputable def obcBulkImBoundSharp (γ μ ν ΔE C L ξ : ℝ) : ℝ :=
  γ * (|μ| + |ν|) ^ 2 / ΔE ^ 2 + C * Real.exp (-L / ξ)

/-- Definitional expansion of `obcBulkImBoundSharp`. -/
theorem obcBulkImBoundSharp_def (γ μ ν ΔE C L ξ : ℝ) :
    obcBulkImBoundSharp γ μ ν ΔE C L ξ =
      γ * (|μ| + |ν|) ^ 2 / ΔE ^ 2 + C * Real.exp (-L / ξ) := by
  rfl

/-- Operator-norm form of `obcBulkImBoundSharp`:
`obcBulkImBoundSharp γ μ ν ΔE C L ξ = γ * ‖bdgCouplingMat μ ν‖ ^ 2 / ΔE ^ 2 + C * exp (-L / ξ)`. -/
theorem obcBulkImBoundSharp_eq_l2_opNorm (γ μ ν ΔE C L ξ : ℝ) :
    obcBulkImBoundSharp γ μ ν ΔE C L ξ =
      γ * ‖bdgCouplingMat μ ν‖ ^ 2 / ΔE ^ 2 + C * Real.exp (-L / ξ) := by
  rw [obcBulkImBoundSharp_def, l2_opNorm_bdgCouplingMat]

/-- For $\gamma \ge 0$, `obcBulkImBound ≤ obcBulkImBoundSharp`. -/
theorem obcBulkImBound_le_sharp {γ : ℝ} (hγ : 0 ≤ γ) (μ ν ΔE C L ξ : ℝ) :
    obcBulkImBound γ μ ν ΔE C L ξ ≤ obcBulkImBoundSharp γ μ ν ΔE C L ξ := by
  rw [obcBulkImBound_def, obcBulkImBoundSharp_def]
  have hsq : μ ^ 2 + ν ^ 2 ≤ (|μ| + |ν|) ^ 2 := by
    rw [add_sq, sq_abs, sq_abs]
    linarith [mul_nonneg (abs_nonneg μ) (abs_nonneg ν)]
  exact add_le_add_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hγ) (sq_nonneg ΔE)) _

/-- Whenever $\gamma > 0$, $\mu \ne 0$, $\nu \ne 0$, and $\Delta E \ne 0$, the strict inequality
`obcBulkImBound < obcBulkImBoundSharp` holds. -/
theorem obcBulkImBound_lt_sharp {γ μ ν ΔE : ℝ} (hγ : 0 < γ) (hμ : μ ≠ 0) (hν : ν ≠ 0)
    (hΔ : ΔE ≠ 0) (C L ξ : ℝ) :
    obcBulkImBound γ μ ν ΔE C L ξ < obcBulkImBoundSharp γ μ ν ΔE C L ξ := by
  rw [obcBulkImBound_def, obcBulkImBoundSharp_def]
  have hsq : μ ^ 2 + ν ^ 2 < (|μ| + |ν|) ^ 2 := by
    rw [add_sq, sq_abs, sq_abs]
    have : 0 < 2 * |μ| * |ν| := by positivity
    linarith
  exact add_lt_add_left
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hsq hγ) (sq_pos_iff.mpr hΔ)) _

private lemma tendsto_const_mul_exp_neg_div (C : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    Filter.Tendsto (fun L : ℝ ↦ C * Real.exp (-L / ξ)) Filter.atTop (nhds 0) := by
  have hlin : Filter.Tendsto (fun L : ℝ ↦ -L / ξ) Filter.atTop Filter.atBot := by
    have hneg : Filter.Tendsto (fun L : ℝ ↦ L * (-ξ⁻¹)) Filter.atTop Filter.atBot :=
      Filter.Tendsto.atTop_mul_const_of_neg (neg_lt_zero.mpr (inv_pos.mpr hξ))
        Filter.tendsto_id
    simpa [div_eq_mul_inv, neg_div] using hneg
  simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hlin)

/-- Thermodynamic limit ($L \to \infty$, $\xi > 0$) of `obcBulkImBound`:
converges to the size-independent Schrieffer–Wolff remainder $\gamma(\mu^2 +
  \nu^2) / \Delta E^2$. -/
theorem tendsto_obcBulkImBound (γ μ ν ΔE C : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    Filter.Tendsto (fun L : ℝ ↦ obcBulkImBound γ μ ν ΔE C L ξ) Filter.atTop
      (nhds (γ * (μ ^ 2 + ν ^ 2) / ΔE ^ 2)) := by
  simpa [obcBulkImBound_def] using
    tendsto_const_nhds.add (tendsto_const_mul_exp_neg_div C hξ)

/-- Thermodynamic limit ($L \to \infty$, $\xi > 0$) of `obcBulkImBoundSharp`:
converges to $\gamma(|\mu| + |\nu|)^2 / \Delta E^2$. -/
theorem tendsto_obcBulkImBoundSharp (γ μ ν ΔE C : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    Filter.Tendsto (fun L : ℝ ↦ obcBulkImBoundSharp γ μ ν ΔE C L ξ) Filter.atTop
      (nhds (γ * (|μ| + |ν|) ^ 2 / ΔE ^ 2)) := by
  simpa [obcBulkImBoundSharp_def] using
    tendsto_const_nhds.add (tendsto_const_mul_exp_neg_div C hξ)

/-- **Supplemental Material Eq. (S31) (`arxiv_v3.tex:1234–1236`)**:
at $\gamma = 1/50, \mu = \nu = 1/2, \Delta E_\ast = 2$, the paper's Schrieffer–Wolff term equals
$1 / 400 = 2.5 \times 10^{-3}$. -/
theorem obcBulkImBound_sw_benchmark :
    (1 / 50 : ℝ) * ((1 / 2) ^ 2 + (1 / 2) ^ 2) / 2 ^ 2 = 1 / 400 := by norm_num

/-- Sharp $\ell^2$ operator-norm Schrieffer–Wolff term at $\gamma = 1/50, \mu = \nu = 1/2,
\Delta E_\ast = 2$: equals $1 / 200 = 5 \times 10^{-3}$. -/
theorem obcBulkImBoundSharp_sw_benchmark :
    (1 / 50 : ℝ) * ‖bdgCouplingMat (1 / 2) (1 / 2)‖ ^ 2 / 2 ^ 2 = 1 / 200 := by
  rw [l2_opNorm_bdgCouplingMat_benchmark]; norm_num

/-- Quantitative bound $e^{-8} < 4 / 10000$ derived from `Real.exp_one_gt_d9`. -/
theorem exp_neg_eight_lt : Real.exp (-8) < 4 / 10000 := by
  have he : (27 / 10 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he8 : (2500 : ℝ) < Real.exp 8 := by
    have hpow : ((27 / 10 : ℝ) ^ 8) < (Real.exp 1) ^ 8 :=
      pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    have h8 : (Real.exp 1) ^ 8 = Real.exp 8 := by
      rw [← Real.exp_nsmul]; norm_num
    rw [h8] at hpow
    exact lt_trans (by norm_num) hpow
  rw [Real.exp_neg, show (4 / 10000 : ℝ) = (2500 : ℝ)⁻¹ by norm_num]
  exact inv_strictAnti₀ (by norm_num) he8

/-- **Supplemental Material Eq. (S32) (`arxiv_v3.tex:1237–1242`)**:
at $L = 40$, for all $C \in [1, 5]$ and $\xi \in [3, 5]$, $C e^{-40 / \xi} < 2 / 1000$. -/
theorem boundary_tail_benchmark_lt {C ξ : ℝ} (hC : C ∈ Set.Icc 1 5) (hξ : ξ ∈ Set.Icc 3 5) :
    C * Real.exp (-40 / ξ) < 2 / 1000 := by
  have hξ_pos : 0 < ξ := lt_of_lt_of_le (by norm_num) hξ.1
  have harg : -40 / ξ ≤ -8 := by
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ hξ_pos]
    linarith [hξ.2]
  have hexp : Real.exp (-40 / ξ) ≤ Real.exp (-8) := Real.exp_le_exp.mpr harg
  have htail : C * Real.exp (-40 / ξ) ≤ 5 * Real.exp (-8) :=
    mul_le_mul hC.2 hexp (Real.exp_pos _).le (by norm_num)
  linarith [exp_neg_eight_lt]

/-- **Supplemental Material Eq. (S26) & Eqs. (S31)–(S32) (`arxiv_v3.tex:1191–1243`)**:
at $L = 40, \gamma = 1/50, \mu = \nu = 1/2, \Delta E_\ast = 2$ and all $C \in [1, 5],
\xi \in [3, 5]$, `obcBulkImBound` satisfies `< 7 / 1000 < γ = 1 / 50`. -/
theorem obcBulkImBound_benchmark_lt {C ξ : ℝ} (hC : C ∈ Set.Icc 1 5) (hξ : ξ ∈ Set.Icc 3 5) :
    obcBulkImBound (1 / 50) (1 / 2) (1 / 2) 2 C 40 ξ < 7 / 1000 ∧
      obcBulkImBound (1 / 50) (1 / 2) (1 / 2) 2 C 40 ξ < (1 / 50 : ℝ) := by
  rw [obcBulkImBound_def, obcBulkImBound_sw_benchmark]
  have htail := boundary_tail_benchmark_lt hC hξ
  exact ⟨by linarith, by linarith⟩

/-- Sharp operator-norm version of the $L = 40$ benchmark: even using $\|V\|_2 = 1$ (giving SW
term $1/200$), `obcBulkImBoundSharp` satisfies `< 7 / 1000 < γ = 1 / 50` for all
$C \in [1, 5], \xi \in [3, 5]$. -/
theorem obcBulkImBoundSharp_benchmark_lt {C ξ : ℝ} (hC : C ∈ Set.Icc 1 5)
    (hξ : ξ ∈ Set.Icc 3 5) :
    obcBulkImBoundSharp (1 / 50) (1 / 2) (1 / 2) 2 C 40 ξ < 7 / 1000 ∧
      obcBulkImBoundSharp (1 / 50) (1 / 2) (1 / 2) 2 C 40 ξ < (1 / 50 : ℝ) := by
  rw [obcBulkImBoundSharp_eq_l2_opNorm, obcBulkImBoundSharp_sw_benchmark]
  have htail := boundary_tail_benchmark_lt hC hξ
  exact ⟨by linarith, by linarith⟩

end CombinedObcBound

end Papers.arxiv_2507_17295
