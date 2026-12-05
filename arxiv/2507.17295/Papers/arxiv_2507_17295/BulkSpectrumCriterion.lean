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

public import Papers.arxiv_2507_17295.CylinderAndSkinDepth
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Bulk Spectral Reality Criterion in Double Periodic Boundary Conditions

This module formalizes Supplemental Material Section S1
(`arxiv_v3.tex`, lines 977–1156, Eqs. (S1)–(S23)) and the
analytical bulk momentum-space spectral claims of
Figure 1(a2, b2, c2, c3) for the non-Hermitian Chern, QSH, and four-layer stacked-QSH models at
$\mathbf{k}^\star = (\pi / 2, 0), m = 1$ under standard Lean axioms. Full $8 \times 8$ Bloch
benchmarks, Eq. (S20) counterexamples, and main-text line 201 common-offset $\gamma'$ obstructions
live in `Papers.arxiv_2507_17295.BulkSpectrumBenchmarks`.

## Main declarations

1. **Single-layer Chern Bloch Hamiltonian at $\mathbf{k}^\star = (\pi / 2, 0)$ (Eqs. (S1)–(S4))**:
   - `chernBlochHam_pi_div_two_zero`, `chernBlochHam_pi_div_two_zero_pauli`,
     `chernBlochHam_pi_div_two_zero_charpoly`, `chernBlochHam_pi_div_two_zero_isRoot_iff`,
     `chernBlochHam_pi_div_two_zero_im_ne_zero`,
     `chernBlochHam_pi_div_two_zero_exists_nonreal_root`.
   - `erratum_eq_S1_claimed_eigenvalues_ne`, `erratum_eq_S1_claimed_im_ne`.
2. **Bogoliubov–de Gennes $4 \times 4$ block model, Schrieffer–Wolff operator & $\mathcal{PT}$
   dimer (Eqs. (S7)–(S20) & Eq. (S24))**:
   - `bdgCouplingMat`, `bdgCouplingMat_def`, `isHermitian_bdgCouplingMat`.
   - `bdgBlockHam`, `bdgBlockHam_def`, `bdgBlockHam_charpoly`,
     `bdgBlockHam_eigenvalues_real_iff`.
   - `schriefferWolffBlock`, `schriefferWolffBlock_def`, `schriefferWolffBlock_eq`,
     `schriefferWolffBlock_sub_real_shift_trace`, `schriefferWolffBlock_add_real_shift_trace`,
     `schriefferWolffBlock_sub_real_shift_trace_ne_zero`, `schriefferWolffBlock_isRoot_iff`,
     `erratum_eq_S3_schriefferWolff_im_eq`, `erratum_eq_S3_schriefferWolff_ne_ptDimer`.
   - `ptDimerHam`, `ptDimerHam_def`, `ptDimerHam_eq_of`, `ptDimerHam_trace`,
     `ptDimerHam_charpoly`, `ptDimerHam_eigenvalues_real_iff`,
     `ptDimerHam_eigenvalues_real_iff_of_nonneg`.
3. **Single-QSH & decoupled $8 \times 8$ non-reality at $\mathbf{k}^\star = (\pi / 2, 0)$
   (Fig. 1(b2, c3))**:
   - `qshBlochHam_pi_div_two_zero_det_im`, `qshBlochHam_pi_div_two_zero_exists_nonreal_root`.
   - `stackedQshBlochHam_pi_div_two_zero_nonreal_of_nu_zero`,
     `stackedQshBlochHam_pi_div_two_zero_nonreal_of_mu_zero`.

## Source correspondence

* `arxiv_v3.tex` (`arXiv:2507.17295v3`):
  * Fig. 1(a2): `chernBlochHam_pi_div_two_zero_im_ne_zero`,
    `chernBlochHam_pi_div_two_zero_exists_nonreal_root`.
  * Fig. 1(b2): `qshBlochHam_pi_div_two_zero_det_im`,
    `qshBlochHam_pi_div_two_zero_exists_nonreal_root`.
  * Fig. 1(c3) coupling necessity ($\nu = 0$, $\mu = 0$):
    `stackedQshBlochHam_pi_div_two_zero_nonreal_of_nu_zero`,
    `stackedQshBlochHam_pi_div_two_zero_nonreal_of_mu_zero`.
  * Supplemental Material Section S1 (lines 977–1156): Eqs. (S1)–(S4) (lines 985–1005) and Sec. S2
    line 1167 (`chernBlochHam_pi_div_two_zero`, `erratum_eq_S1_*`); Eqs. (S7)–(S8) & (S24)
    (`bdgCouplingMat`, `bdgBlockHam`); Eqs. (S13)–(S15) (`schriefferWolffBlock`,
    `erratum_eq_S3_*`); Eq. (S16) `\label{eq:PT_dimer_reply}` (lines 1089–1098, `ptDimerHam`) and
    Eqs. (S18)–(S20) `\label{eq:criterion_simple_reply}` (lines 1108–1121,
    `ptDimerHam_eigenvalues_real_iff_of_nonneg`).

## Formalization notes

* **Supplemental Material Section S1, Eq. (S4) & Section S2 (lines 997–1005 & 1167,
  `arXiv:2507.17295v3`)**: For
  $H_{\mathrm{Ch}}(\mathbf{k}^\star) = 2\sigma_x + (1 + i\gamma)\sigma_y$
  (Eq. (S3)), Eq. (S4) (line 1004) writes eigenvalues
  $\varepsilon_\pm = E_\pm^{\mathrm{(Re)}} + i\gamma$ and Section S2 (line 1167) writes
  $\varepsilon_\pm = \pm 2 + i\gamma$. Because $\sigma_x$ and $\sigma_y$ anticommute and
  $\sin(\pi / 2) = 1$, the exact eigenvalues satisfy $E^2 = 4 + (1 + i\gamma)^2$
  (`chernBlochHam_pi_div_two_zero_isRoot_iff`); neither $\pm 2 + i\gamma$ is an eigenvalue
  (`erratum_eq_S1_claimed_eigenvalues_ne`) and for $\gamma \ne 0$ no eigenvalue has imaginary
  part $\gamma$ (`erratum_eq_S1_claimed_im_ne`).
* **Supplemental Material Section S1, Eqs. (S13)–(S16) & Section S2 Eq. (S25) (lines 1065–1098 &
  1180–1187, `arXiv:2507.17295v3`)**: In Eqs. (S13)/(S15) and
  Eq. (S25), $H' = +i\gamma\,\mathbb{1}_2 - \frac{1}{\Delta E} V V^\dagger$
  ($\Delta E = 2$, $V = \mu\mathbb{1}_2 + \nu\sigma_x$) has $+i\gamma\,\mathbb{1}_2$ rather than
  $i\gamma\,\sigma_z$, so subtracting any real scalar multiple $c\,\mathbb{1}_2$ leaves trace
  $-(\mu^2 + \nu^2 + 2c) + 2i\gamma \ne 0$ for $\gamma \ne 0$ rather than the traceless
  $\mathcal{PT}$ dimer $H_{\mathcal{PT}}$ of Eq. (S16) (`\label{eq:PT_dimer_reply}`, lines
  1089–1098; `erratum_eq_S3_schriefferWolff_ne_ptDimer`, `erratum_eq_S3_schriefferWolff_im_eq`).
-/

public section

namespace Papers.arxiv_2507_17295

open scoped ComplexOrder Matrix

/-! ### Section 1: Single-Layer Chern Bloch Hamiltonian at $\mathbf{k}^\star = (\pi / 2, 0)$ -/

section SingleLayerPiDivTwo

/-- Evaluation of `chernBlochHam` at $m = 1$ and $\mathbf{k}^\star = (\pi / 2, 0)$
(Supplemental Material Eqs. (S1)–(S3), `arxiv_v3.tex:985–1001`):
$H_{\mathrm{Ch}}(\mathbf{k}^\star) = P(2,\, 1 + i\gamma,\, 0)$. -/
theorem chernBlochHam_pi_div_two_zero (γ : ℝ) :
    chernBlochHam (Real.pi / 2) 0 1 γ =
      QuantumInformation.pauliVecMat 2 (1 + Complex.I * γ) 0 := by
  rw [chernBlochHam_def]
  simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_zero, Real.sin_zero,
    Complex.ofReal_zero]
  congr 1; exacts [by norm_num, by push_cast; ring]

/-- Explicit Pauli-matrix decomposition of `chernBlochHam` at $\mathbf{k}^\star = (\pi / 2, 0),
m = 1$ (Supplemental Material Eq. (S3), `arxiv_v3.tex:997–1001`):
$H_{\mathrm{Ch}}(\mathbf{k}^\star) = 2\sigma_x + (1 + i\gamma)\sigma_y$. -/
theorem chernBlochHam_pi_div_two_zero_pauli (γ : ℝ) :
    chernBlochHam (Real.pi / 2) 0 1 γ =
      (2 : ℂ) • QuantumInformation.pauliXMat.map Complex.ofReal +
        (1 + Complex.I * γ) • QuantumInformation.pauliYMat := by
  rw [chernBlochHam_pi_div_two_zero, QuantumInformation.pauliVecMat_def, zero_smul, add_zero]

/-- Exact characteristic polynomial of $H_{\mathrm{Ch}}(\mathbf{k}^\star)$ at
$\mathbf{k}^\star = (\pi / 2, 0), m = 1$:
$\chi_{H_{\mathrm{Ch}}(\mathbf{k}^\star)}(X) = X^2 - (5 - \gamma^2 + 2i\gamma)$. -/
theorem chernBlochHam_pi_div_two_zero_charpoly (γ : ℝ) :
    (chernBlochHam (Real.pi / 2) 0 1 γ).charpoly =
      Polynomial.X ^ 2 - Polynomial.C ((5 - (γ : ℂ) ^ 2) + 2 * Complex.I * γ) := by
  rw [chernBlochHam_pi_div_two_zero, QuantumInformation.pauliVecMat_charpoly]
  congr 2; ring_nf; simp [Complex.I_sq]; ring

/-- Exact eigenvalue equation at $\mathbf{k}^\star = (\pi / 2, 0), m = 1$:
$E \in \mathbb{C}$ is a characteristic root of $H_{\mathrm{Ch}}(\mathbf{k}^\star)$ if and only if
$E^2 = 4 + (1 + i\gamma)^2$. -/
theorem chernBlochHam_pi_div_two_zero_isRoot_iff (γ : ℝ) (E : ℂ) :
    (chernBlochHam (Real.pi / 2) 0 1 γ).charpoly.IsRoot E ↔
      E ^ 2 = 4 + (1 + Complex.I * γ) ^ 2 := by
  rw [Polynomial.IsRoot.def, chernBlochHam_pi_div_two_zero_charpoly, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]
  rw [show (5 - (γ : ℂ) ^ 2) + 2 * Complex.I * γ = 4 + (1 + Complex.I * γ) ^ 2 by
    ring_nf; simp [Complex.I_sq]; ring]

/-- For every $\gamma \ne 0$, every eigenvalue of `chernBlochHam (Real.pi / 2) 0 1 γ` has nonzero
imaginary part (Fig. 1(a2)). -/
theorem chernBlochHam_pi_div_two_zero_im_ne_zero {γ : ℝ} (hγ : γ ≠ 0) {E : ℂ}
    (hE : (chernBlochHam (Real.pi / 2) 0 1 γ).charpoly.IsRoot E) :
    E.im ≠ 0 := by
  intro him
  have him2 := congrArg Complex.im ((chernBlochHam_pi_div_two_zero_isRoot_iff γ E).mp hE)
  simp [sq, Complex.mul_im, him] at him2
  exact hγ (by linarith)

private lemma exists_complex_sq_eq (z : ℂ) : ∃ E : ℂ, E * E = z := by
  let r : ℝ := Real.sqrt (z.re ^ 2 + z.im ^ 2)
  have hr : |z.re| ≤ r := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg z.im))
  have hru : 0 ≤ (r + z.re) / 2 := div_nonneg (by linarith [neg_abs_le z.re]) zero_le_two
  have hrv : 0 ≤ (r - z.re) / 2 := div_nonneg (by linarith [le_abs_self z.re]) zero_le_two
  let x : ℝ := Real.sqrt ((r + z.re) / 2); let y : ℝ := Real.sqrt ((r - z.re) / 2)
  have hx2 : x ^ 2 = (r + z.re) / 2 := Real.sq_sqrt hru
  have hy2 : y ^ 2 = (r - z.re) / 2 := Real.sq_sqrt hrv
  have hxy2 : (2 * x * y) ^ 2 = z.im ^ 2 := by
    have hr2 : r ^ 2 = z.re ^ 2 + z.im ^ 2 :=
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
    calc (2 * x * y) ^ 2 = 4 * x ^ 2 * y ^ 2 := by ring
      _ = 4 * ((r + z.re) / 2) * ((r - z.re) / 2) := by rw [hx2, hy2]
      _ = r ^ 2 - z.re ^ 2 := by ring
      _ = z.im ^ 2 := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hxy2 with hxy | hxy
  · refine ⟨(x : ℂ) + Complex.I * y, Complex.ext ?_ ?_⟩ <;>
      simp [Complex.mul_re, Complex.mul_im, show x * x - y * y = x ^ 2 - y ^ 2 by ring,
        show x * y + y * x = 2 * x * y by ring, hx2, hy2, hxy]; ring
  · refine ⟨(x : ℂ) - Complex.I * y, Complex.ext ?_ ?_⟩ <;>
      simp [Complex.mul_re, Complex.mul_im, show x * x - y * y = x ^ 2 - y ^ 2 by ring,
        show -(x * y) + -(y * x) = -(2 * x * y) by ring, hx2, hy2, hxy]; ring

/-- Existence of a non-real characteristic root of `chernBlochHam (Real.pi / 2) 0 1 γ` for every
$\gamma \ne 0$ (Fig. 1(a2)). -/
theorem chernBlochHam_pi_div_two_zero_exists_nonreal_root {γ : ℝ} (hγ : γ ≠ 0) :
    ∃ E : ℂ, (chernBlochHam (Real.pi / 2) 0 1 γ).charpoly.IsRoot E ∧ E.im ≠ 0 := by
  obtain ⟨E, hE⟩ := exists_complex_sq_eq (4 + (1 + Complex.I * γ) ^ 2)
  have hroot : (chernBlochHam (Real.pi / 2) 0 1 γ).charpoly.IsRoot E :=
    (chernBlochHam_pi_div_two_zero_isRoot_iff γ E).mpr (by rw [sq, hE])
  exact ⟨E, hroot, chernBlochHam_pi_div_two_zero_im_ne_zero hγ hroot⟩

/-- **Supplemental Material Sec. S2 (`arxiv_v3.tex:1167`, cf. Sec. S1 Eq. (S3)
`arxiv_v3.tex:998`)**:
For $H_{\mathrm{Ch}}(\mathbf{k}^\star) = 2\sigma_x + (1 + i\gamma)\sigma_y$, neither
$2 + i\gamma$ nor $-2 + i\gamma$ is an eigenvalue for any $\gamma \in \mathbb{R}$. -/
theorem erratum_eq_S1_claimed_eigenvalues_ne (γ : ℝ) (s : ℝ) (hs : s = 2 ∨ s = -2) :
    ¬ (chernBlochHam (Real.pi / 2) 0 1 γ).charpoly.IsRoot ((s : ℂ) + Complex.I * γ) := by
  intro hroot
  have hre := congrArg Complex.re
    ((chernBlochHam_pi_div_two_zero_isRoot_iff γ ((s : ℂ) + Complex.I * γ)).mp hroot)
  simp only [sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.I_re,
    Complex.I_im, Complex.re_ofNat] at hre
  rcases hs with rfl | rfl <;> (ring_nf at hre; linarith)

/-- **Supplemental Material Eq. (S4) & Sec. S2 (`arxiv_v3.tex:1003–1005, 1012, 1167`)**:
For any $\gamma \ne 0$, no eigenvalue of $H_{\mathrm{Ch}}(\mathbf{k}^\star) =
2\sigma_x + (1 + i\gamma)\sigma_y$ has imaginary part $\gamma$. -/
theorem erratum_eq_S1_claimed_im_ne {γ : ℝ} (hγ : γ ≠ 0) {E : ℂ}
    (hE : (chernBlochHam (Real.pi / 2) 0 1 γ).charpoly.IsRoot E) :
    E.im ≠ γ := by
  intro him
  have hsq := (chernBlochHam_pi_div_two_zero_isRoot_iff γ E).mp hE
  have him2 := congrArg Complex.im hsq
  have hre2 := congrArg Complex.re hsq
  simp only [sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.I_re,
    Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, him] at him2 hre2
  have hre1 : E.re = 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp (by linarith : (E.re - 1) * γ = 0)).resolve_right hγ)
  rw [hre1] at hre2; linarith

end SingleLayerPiDivTwo

/-! ### Section 2: BdG Block Model, Schrieffer–Wolff Operator & $\mathcal{PT}$-Dimer Criterion -/

section BdgAndPtDimer

private lemma quad_sq_roots_real_iff (a b : ℝ) :
    (∀ E : ℂ, (Polynomial.X ^ 2 - Polynomial.C ((a : ℂ) ^ 2 - (b : ℂ) ^ 2)).IsRoot E →
      E.im = 0) ↔ |b| ≤ |a| := by
  constructor
  · intro hreal
    by_contra hlt; push Not at hlt
    have hdiff_pos : 0 < b ^ 2 - a ^ 2 := sub_pos.mpr (sq_lt_sq.mpr hlt)
    let ω : ℝ := Real.sqrt (b ^ 2 - a ^ 2)
    have hω_sq : (ω : ℂ) ^ 2 = ((b ^ 2 - a ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (le_of_lt hdiff_pos)]
    have hroot :
        (Polynomial.X ^ 2 - Polynomial.C ((a : ℂ) ^ 2 - (b : ℂ) ^ 2)).IsRoot (Complex.I * ω) := by
      rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, mul_pow, Complex.I_sq, hω_sq]; push_cast; ring
    have him := hreal (Complex.I * ω) hroot
    simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero, Complex.I_im,
      Complex.ofReal_re, one_mul, zero_add] at him
    exact absurd him (ne_of_gt (Real.sqrt_pos.mpr hdiff_pos))
  · intro hle E hroot
    rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at hroot
    let ω : ℝ := Real.sqrt (a ^ 2 - b ^ 2)
    have hω_sq : (ω : ℂ) ^ 2 = (a : ℂ) ^ 2 - (b : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (sub_nonneg.mpr (sq_le_sq.mpr hle))]; push_cast; ring
    have hfac : (E - (ω : ℂ)) * (E + (ω : ℂ)) = 0 := by
      rw [show (E - (ω : ℂ)) * (E + (ω : ℂ)) = E ^ 2 - (ω : ℂ) ^ 2 by ring, hroot, hω_sq, sub_self]
    rcases mul_eq_zero.mp hfac with h1 | h2
    · rw [sub_eq_zero.mp h1, Complex.ofReal_im]
    · rw [add_eq_zero_iff_eq_neg.mp h2, Complex.neg_im, Complex.ofReal_im, neg_zero]

/-- Inter-sector coupling matrix $V = \mu \mathbb{1}_2 + \nu \sigma_x$ in Supplemental Material
Eq. (S8) (`\label{eq:V_specific_reply}`, `arxiv_v3.tex:1034–1037`) and Eq. (S24)
(`\label{eq:OBC-block}`, `arxiv_v3.tex:1176`). -/
noncomputable def bdgCouplingMat (μ ν : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (μ : ℂ) • 1 + QuantumInformation.pauliVecMat (ν : ℂ) 0 0

/-- Definitional expansion of `bdgCouplingMat`. -/
theorem bdgCouplingMat_def (μ ν : ℝ) :
    bdgCouplingMat μ ν = (μ : ℂ) • 1 + QuantumInformation.pauliVecMat (ν : ℂ) 0 0 := by rfl

/-- `bdgCouplingMat μ ν` is Hermitian for all real couplings $\mu, \nu \in \mathbb{R}$. -/
theorem isHermitian_bdgCouplingMat (μ ν : ℝ) : (bdgCouplingMat μ ν).IsHermitian := by
  rw [Matrix.IsHermitian, bdgCouplingMat_def, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, QuantumInformation.pauliVecMat_conjTranspose]; simp

private lemma bdgCouplingMat_mul_self (μ ν : ℝ) :
    bdgCouplingMat μ ν * bdgCouplingMat μ ν =
      (((μ ^ 2 + ν ^ 2 : ℝ) : ℂ)) • 1 +
        QuantumInformation.pauliVecMat (((2 * μ * ν : ℝ) : ℂ)) 0 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bdgCouplingMat_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> ring

/-- Bogoliubov–de Gennes $4 \times 4$ block Hamiltonian
$$\mathcal{H} = \begin{pmatrix} +i\gamma \mathbb{1}_2 & V \\ V & -i\gamma \mathbb{1}_2
\end{pmatrix}, \qquad V = \mu \mathbb{1}_2 + \nu \sigma_x$$
from Supplemental Material Eq. (S7) (`\label{eq:bdg_block_general_reply}`,
`arxiv_v3.tex:1024–1031`, zero Hermitian offset) and Eq. (S24) (`\label{eq:OBC-block}`,
`arxiv_v3.tex:1168–1178`). -/
noncomputable def bdgBlockHam (γ μ ν : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.reindex (finSumFinEquiv (m := 2) (n := 2)) (finSumFinEquiv (m := 2) (n := 2))
    (Matrix.fromBlocks ((Complex.I * γ) • 1) (bdgCouplingMat μ ν)
      (bdgCouplingMat μ ν) ((-Complex.I * γ) • 1))

/-- Definitional expansion of `bdgBlockHam`. -/
theorem bdgBlockHam_def (γ μ ν : ℝ) :
    bdgBlockHam γ μ ν =
      Matrix.reindex (finSumFinEquiv (m := 2) (n := 2)) (finSumFinEquiv (m := 2) (n := 2))
        (Matrix.fromBlocks ((Complex.I * γ) • 1) (bdgCouplingMat μ ν)
          (bdgCouplingMat μ ν) ((-Complex.I * γ) • 1)) := by rfl

/-- Exact characteristic polynomial of the $4 \times 4$ block Hamiltonian `bdgBlockHam γ μ ν`:
$\chi_{\mathcal{H}}(X) = \bigl(X^2 - ((\mu + \nu)^2 - \gamma^2)\bigr)
\bigl(X^2 - ((\mu - \nu)^2 - \gamma^2)\bigr)$. -/
theorem bdgBlockHam_charpoly (γ μ ν : ℝ) :
    (bdgBlockHam γ μ ν).charpoly =
      (Polynomial.X ^ 2 - Polynomial.C (((μ + ν : ℝ) : ℂ) ^ 2 - (γ : ℂ) ^ 2)) *
        (Polynomial.X ^ 2 - Polynomial.C (((μ - ν : ℝ) : ℂ) ^ 2 - (γ : ℂ) ^ 2)) := by
  refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ)) (fun a b h ↦ by simpa using h) fun n ↦ ?_)
  let z : ℂ := ((n + 1 : ℕ) : ℂ)
  have hz_ne : z + Complex.I * γ ≠ 0 := by
    intro h; have hre := congrArg Complex.re h
    simp only [z, Complex.add_re, Complex.natCast_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero,
      Complex.zero_re] at hre
    exact Nat.succ_ne_zero n (Nat.cast_eq_zero.mp hre)
  change (bdgBlockHam γ μ ν).charpoly.eval z =
    ((Polynomial.X ^ 2 - Polynomial.C (((μ + ν : ℝ) : ℂ) ^ 2 - (γ : ℂ) ^ 2)) *
      (Polynomial.X ^ 2 - Polynomial.C (((μ - ν : ℝ) : ℂ) ^ 2 - (γ : ℂ) ^ 2))).eval z
  rw [bdgBlockHam_def, Matrix.charpoly_reindex, Matrix.eval_charpoly]
  let V := bdgCouplingMat μ ν
  let a : ℂ := z - Complex.I * γ
  let d : ℂ := z + Complex.I * γ
  have hsub : Matrix.scalar (Fin 2 ⊕ Fin 2) z -
      Matrix.fromBlocks ((Complex.I * γ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) V V
        ((-Complex.I * γ) • 1) = Matrix.fromBlocks (a • 1) (-V) (-V) (d • 1) := by
    ext (i | i) (j | j) <;> by_cases hij : i = j <;>
      simp [a, d, Matrix.scalar_apply, hij, sub_neg_eq_add]
  have hmul : Matrix.fromBlocks (a • 1) (-V) (-V) (d • 1) *
      Matrix.fromBlocks (d • 1) 0 V 1 =
      Matrix.fromBlocks ((a * d) • 1 - V * V) (-V) 0 (d • 1) := by
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero,
      zero_add, neg_zero, neg_mul, smul_smul, sub_eq_add_neg, neg_add_cancel, mul_comm d a]
  have hDdet : (d • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det ≠ 0 := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
    exact pow_ne_zero 2 hz_ne
  have hdet_blk : (Matrix.fromBlocks (a • 1) (-V) (-V) (d • 1)).det =
      ((a * d) • 1 - V * V).det := by
    have h1 := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_one, mul_one] at h1
    exact mul_right_cancel₀ hDdet h1
  rw [hsub, hdet_blk, show (a * d) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - V * V =
      !![z ^ 2 + ((γ : ℂ) ^ 2 - ((μ ^ 2 + ν ^ 2 : ℝ) : ℂ)), -((2 * μ * ν : ℝ) : ℂ);
         -((2 * μ * ν : ℝ) : ℂ), z ^ 2 + ((γ : ℂ) ^ 2 - ((μ ^ 2 + ν ^ 2 : ℝ) : ℂ))] by
    have had : a * d = z ^ 2 + (γ : ℂ) ^ 2 := by
      dsimp only [a, d]
      rw [show (z - Complex.I * γ) * (z + Complex.I * γ) = z ^ 2 - Complex.I ^ 2 * γ ^ 2 by ring,
        Complex.I_sq]; ring
    rw [had, bdgCouplingMat_mul_self]
    ext i j; fin_cases i <;> fin_cases j <;>
      first | (simp; done) | (apply Complex.ext <;> simp [sq]; ring),
    Matrix.det_fin_two_of]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C]; push_cast; ring

/-- Exact spectral reality criterion for `bdgBlockHam γ μ ν`: every characteristic root of
$\mathcal{H}$ is real if and only if $|\gamma| \le |\mu + \nu|$ and $|\gamma| \le |\mu - \nu|$. -/
theorem bdgBlockHam_eigenvalues_real_iff (γ μ ν : ℝ) :
    (∀ E : ℂ, (bdgBlockHam γ μ ν).charpoly.IsRoot E → E.im = 0) ↔
      |γ| ≤ |μ + ν| ∧ |γ| ≤ |μ - ν| := by
  rw [← quad_sq_roots_real_iff (μ + ν) γ, ← quad_sq_roots_real_iff (μ - ν) γ]
  refine ⟨fun h ↦ ⟨fun E hE ↦ h E ?_, fun E hE ↦ h E ?_⟩, fun ⟨h1, h2⟩ E hE ↦ ?_⟩
  · rw [Polynomial.IsRoot.def, bdgBlockHam_charpoly, Polynomial.eval_mul, hE.eq_zero, zero_mul]
  · rw [Polynomial.IsRoot.def, bdgBlockHam_charpoly, Polynomial.eval_mul, hE.eq_zero, mul_zero]
  · rw [Polynomial.IsRoot.def, bdgBlockHam_charpoly, Polynomial.eval_mul, mul_eq_zero] at hE
    exact hE.elim (h1 E) (h2 E)

/-- Second-order Schrieffer–Wolff upper-block operator
$H' = +i\gamma \mathbb{1}_2 - \frac{1}{2} V V^\dagger$ ($\Delta E = 2$, Supplemental Material
Eqs. (S13)–(S15) `\label{eq:Heff_before_detail_reply}`, `arxiv_v3.tex:1065–1087`, and Eq. (S25)
`\label{eq:Heff-OBC}`, `arxiv_v3.tex:1180–1187`). -/
noncomputable def schriefferWolffBlock (γ μ ν : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Complex.I * γ) • 1 - (1 / (2 : ℂ)) • (bdgCouplingMat μ ν * (bdgCouplingMat μ ν)ᴴ)

/-- Definitional expansion of `schriefferWolffBlock`. -/
theorem schriefferWolffBlock_def (γ μ ν : ℝ) : schriefferWolffBlock γ μ ν =
    (Complex.I * γ) • 1 - (1 / (2 : ℂ)) • (bdgCouplingMat μ ν * (bdgCouplingMat μ ν)ᴴ) := by rfl

/-- Exact algebraic expansion of `schriefferWolffBlock` (Supplemental Material Eqs. (S14)–(S15),
`arxiv_v3.tex:1074–1087`):
$H' = \bigl(i\gamma - \frac{\mu^2 + \nu^2}{2}\bigr)\mathbb{1}_2 - \mu\nu\,\sigma_x$. -/
theorem schriefferWolffBlock_eq (γ μ ν : ℝ) :
    schriefferWolffBlock γ μ ν =
      (Complex.I * γ - ((μ ^ 2 + ν ^ 2 : ℝ) : ℂ) / 2) • 1 -
        QuantumInformation.pauliVecMat ((μ * ν : ℝ) : ℂ) 0 0 := by
  rw [schriefferWolffBlock_def, (isHermitian_bdgCouplingMat μ ν).eq, bdgCouplingMat_mul_self]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Effective $2 \times 2$ $\mathcal{PT}$-symmetric dimer Hamiltonian from Supplemental Material
Section S1 Eq. (S16) (`\label{eq:PT_dimer_reply}`, `arxiv_v3.tex:1089–1098`, at $\Delta E = 2$):
$$H_{\mathcal{PT}} = \begin{pmatrix} i\gamma & \mu\nu \\ \mu\nu & -i\gamma \end{pmatrix}
= \mu\nu\,\sigma_x + i\gamma\,\sigma_z.$$ -/
noncomputable def ptDimerHam (γ μ ν : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  QuantumInformation.pauliVecMat ((μ * ν : ℝ) : ℂ) 0 (Complex.I * γ)

/-- Definitional expansion of `ptDimerHam` via `QuantumInformation.pauliVecMat`. -/
theorem ptDimerHam_def (γ μ ν : ℝ) : ptDimerHam γ μ ν =
    QuantumInformation.pauliVecMat ((μ * ν : ℝ) : ℂ) 0 (Complex.I * γ) := by rfl

/-- Explicit $2 \times 2$ matrix-literal form of `ptDimerHam` matching Supplemental Material
Eq. (S16) (`\label{eq:PT_dimer_reply}`, `arxiv_v3.tex:1089–1098`, at $\Delta E = 2$). -/
theorem ptDimerHam_eq_of (γ μ ν : ℝ) :
    ptDimerHam γ μ ν =
      !![Complex.I * γ, ((μ * ν : ℝ) : ℂ); ((μ * ν : ℝ) : ℂ), -Complex.I * γ] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ptDimerHam_def]

/-- `ptDimerHam γ μ ν` is traceless for all $\gamma, \mu, \nu \in \mathbb{R}$. -/
@[simp]
theorem ptDimerHam_trace (γ μ ν : ℝ) : (ptDimerHam γ μ ν).trace = 0 := by
  rw [ptDimerHam_def, QuantumInformation.pauliVecMat_trace]

/-- Trace of `schriefferWolffBlock γ μ ν - (c : ℂ) • 1` for an arbitrary real scalar shift
$c \in \mathbb{R}$. -/
theorem schriefferWolffBlock_sub_real_shift_trace (γ μ ν c : ℝ) :
    (schriefferWolffBlock γ μ ν - (c : ℂ) • 1).trace =
      ((-(μ ^ 2 + ν ^ 2 + 2 * c) : ℝ) : ℂ) + 2 * Complex.I * γ := by
  rw [schriefferWolffBlock_eq]
  simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    QuantumInformation.pauliVecMat_trace]
  push_cast; ring

/-- Removing the exact real identity shift $-\frac{\mu^2 + \nu^2}{2}\mathbb{1}_2$ from
`schriefferWolffBlock` leaves pure imaginary trace $2i\gamma$. -/
theorem schriefferWolffBlock_add_real_shift_trace (γ μ ν : ℝ) :
    (schriefferWolffBlock γ μ ν - ((-((μ ^ 2 + ν ^ 2) / 2) : ℝ) : ℂ) • 1).trace =
      2 * Complex.I * γ := by
  rw [schriefferWolffBlock_sub_real_shift_trace]; push_cast; ring

/-- **Supplemental Material Eqs. (S13)–(S16) (trace obstruction, `arxiv_v3.tex:1065–1098`)**:
For any $\gamma \ne 0$ and any real shift $c \in \mathbb{R}$,
`(schriefferWolffBlock γ μ ν - (c : ℂ) • 1).trace ≠ 0`. -/
theorem schriefferWolffBlock_sub_real_shift_trace_ne_zero {γ : ℝ} (hγ : γ ≠ 0) (μ ν c : ℝ) :
    (schriefferWolffBlock γ μ ν - (c : ℂ) • 1).trace ≠ 0 := by
  intro htr; have him := congrArg Complex.im htr
  rw [schriefferWolffBlock_sub_real_shift_trace] at him
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
    Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.zero_im] at him
  exact hγ (by linarith)

/-- **Supplemental Material Eqs. (S13)–(S16) & Eq. (S25) (`arxiv_v3.tex:1065–1098, 1180–1187`)**:
Whenever $\gamma \ne 0$, no real identity shift $c \in \mathbb{R}$ turns `schriefferWolffBlock`
into `ptDimerHam`. -/
theorem erratum_eq_S3_schriefferWolff_ne_ptDimer {γ : ℝ} (hγ : γ ≠ 0) (μ ν c : ℝ) :
    schriefferWolffBlock γ μ ν - (c : ℂ) • 1 ≠ ptDimerHam γ μ ν := by
  intro heq; have htr := congrArg Matrix.trace heq; rw [ptDimerHam_trace] at htr
  exact schriefferWolffBlock_sub_real_shift_trace_ne_zero hγ μ ν c htr

/-- Exact eigenvalues of `schriefferWolffBlock γ μ ν`:
$E = -\frac{\mu^2 + \nu^2}{2} \pm \mu\nu + i\gamma$. -/
theorem schriefferWolffBlock_isRoot_iff (γ μ ν : ℝ) (E : ℂ) :
    (schriefferWolffBlock γ μ ν).charpoly.IsRoot E ↔
      E = ((-(μ ^ 2 + ν ^ 2) / 2 + μ * ν : ℝ) : ℂ) + Complex.I * γ ∨
        E = ((-(μ ^ 2 + ν ^ 2) / 2 - μ * ν : ℝ) : ℂ) + Complex.I * γ := by
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly]
  let d : ℂ := Complex.I * γ - ((μ ^ 2 + ν ^ 2 : ℝ) : ℂ) / 2
  have hmat : Matrix.scalar (Fin 2) E - schriefferWolffBlock γ μ ν =
      !![E - d, ((μ * ν : ℝ) : ℂ); ((μ * ν : ℝ) : ℂ), E - d] := by
    rw [schriefferWolffBlock_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [d,
      Matrix.scalar_apply]
  rw [hmat, Matrix.det_fin_two_of, show (E - d) * (E - d) -
      ((μ * ν : ℝ) : ℂ) * ((μ * ν : ℝ) : ℂ) =
      (E - (((-(μ ^ 2 + ν ^ 2) / 2 + μ * ν : ℝ) : ℂ) + Complex.I * γ)) *
        (E - (((-(μ ^ 2 + ν ^ 2) / 2 - μ * ν : ℝ) : ℂ) + Complex.I * γ)) by
    dsimp only [d]; push_cast; ring, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- **Supplemental Material Eqs. (S13)–(S15) (`arxiv_v3.tex:1065–1087`)**:
Every characteristic root of `schriefferWolffBlock γ μ ν` has imaginary part equal to $\gamma$
for all $\mu, \nu \in \mathbb{R}$. -/
theorem erratum_eq_S3_schriefferWolff_im_eq {γ μ ν : ℝ} {E : ℂ}
    (hE : (schriefferWolffBlock γ μ ν).charpoly.IsRoot E) : E.im = γ := by
  rcases (schriefferWolffBlock_isRoot_iff γ μ ν E).mp hE with rfl | rfl <;>
    (simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re]; ring)

/-- Characteristic polynomial of the $2 \times 2$ $\mathcal{PT}$-symmetric dimer `ptDimerHam`:
$\chi_{H_{\mathcal{PT}}}(X) = X^2 + (\gamma^2 - (\mu\nu)^2)$. -/
theorem ptDimerHam_charpoly (γ μ ν : ℝ) :
    (ptDimerHam γ μ ν).charpoly =
      Polynomial.X ^ 2 + Polynomial.C ((γ : ℂ) ^ 2 - ((μ * ν : ℝ) : ℂ) ^ 2) := by
  rw [ptDimerHam_def, QuantumInformation.pauliVecMat_charpoly]
  rw [sub_eq_add_neg, ← Polynomial.C_neg, show -(((μ * ν : ℝ) : ℂ) ^ 2 + 0 ^ 2 +
      (Complex.I * (γ : ℂ)) ^ 2) = (γ : ℂ) ^ 2 - ((μ * ν : ℝ) : ℂ) ^ 2 by
    ring_nf; simp [Complex.I_sq]]

/-- Unconditional spectral reality criterion for `ptDimerHam γ μ ν`: every characteristic root of
$H_{\mathcal{PT}}$ is real if and only if $|\gamma| \le |\mu \nu|$. -/
theorem ptDimerHam_eigenvalues_real_iff (γ μ ν : ℝ) :
    (∀ E : ℂ, (ptDimerHam γ μ ν).charpoly.IsRoot E → E.im = 0) ↔ |γ| ≤ |μ * ν| := by
  simpa [ptDimerHam_charpoly, sub_eq_add_neg, ← Polynomial.C_neg,
    show -((γ : ℂ) ^ 2 - ((μ * ν : ℝ) : ℂ) ^ 2) =
      ((μ * ν : ℝ) : ℂ) ^ 2 - (γ : ℂ) ^ 2 by ring] using quad_sq_roots_real_iff (μ * ν) γ

/-- **Supplemental Material Eq. (S20) (`\label{eq:criterion_simple_reply}`,
`arxiv_v3.tex:1118–1121`)**: For nonnegative $\gamma, \mu, \nu \ge 0$, every characteristic root
of `ptDimerHam γ μ ν` is purely real if and only if $\gamma \le \mu \nu$. -/
theorem ptDimerHam_eigenvalues_real_iff_of_nonneg {γ μ ν : ℝ}
    (hγ : 0 ≤ γ) (hμ : 0 ≤ μ) (hν : 0 ≤ ν) :
    (∀ E : ℂ, (ptDimerHam γ μ ν).charpoly.IsRoot E → E.im = 0) ↔ γ ≤ μ * ν := by
  rw [ptDimerHam_eigenvalues_real_iff, abs_of_nonneg hγ, abs_of_nonneg (mul_nonneg hμ hν)]

end BdgAndPtDimer

/-! ### Section 3: Single-QSH & Decoupled $8 \times 8$ Non-Reality at $\mathbf{k}^\star$ -/

section DecoupledNonreality

private lemma qshBlochHam_pi_div_two_zero_eq (γ μ : ℝ) :
    qshBlochHam (Real.pi / 2) 0 1 1 γ μ =
      !![0, (2 + γ : ℂ) - Complex.I, (μ : ℂ), 0;
         (2 - γ : ℂ) + Complex.I, 0, 0, (μ : ℂ);
         (μ : ℂ), 0, 0, (-γ : ℂ) - Complex.I;
         0, (μ : ℂ), (γ : ℂ) + Complex.I, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [qshBlochHam_apply, qshLayerIdx_def, qshSpinIdx_def, chernBlochHam_apply_zero_zero,
      chernBlochHam_apply_zero_one, chernBlochHam_apply_one_zero, chernBlochHam_apply_one_one,
      Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_zero, Real.sin_zero, one_add_one_eq_two]

/-- Exact imaginary part of the determinant of the $4 \times 4$ single-QSH Bloch Hamiltonian at
$\mathbf{k}^\star = (\pi / 2, 0)$ with $m_1 = m_2 = 1$:
$\mathrm{Im}\,\det H_{\mathrm{QSH}}(\mathbf{k}^\star) = -8\gamma$. -/
theorem qshBlochHam_pi_div_two_zero_det_im (γ μ : ℝ) :
    (qshBlochHam (Real.pi / 2) 0 1 1 γ μ).det.im = -8 * γ := by
  let H := qshBlochHam (Real.pi / 2) 0 1 1 γ μ
  have hdet : H.det =
      (H 0 0 * H 1 1 - H 0 1 * H 1 0) * (H 2 2 * H 3 3 - H 2 3 * H 3 2) -
      (H 0 0 * H 1 2 - H 0 2 * H 1 0) * (H 2 1 * H 3 3 - H 2 3 * H 3 1) +
      (H 0 0 * H 1 3 - H 0 3 * H 1 0) * (H 2 1 * H 3 2 - H 2 2 * H 3 1) +
      (H 0 1 * H 1 2 - H 0 2 * H 1 1) * (H 2 0 * H 3 3 - H 2 3 * H 3 0) -
      (H 0 1 * H 1 3 - H 0 3 * H 1 1) * (H 2 0 * H 3 2 - H 2 2 * H 3 0) +
      (H 0 2 * H 1 3 - H 0 3 * H 1 2) * (H 2 0 * H 3 1 - H 2 1 * H 3 0) := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove, Fin.isValue,
      Fin.castSucc_zero, Fin.castSucc_one, Nat.reduceAdd]; ring
  rw [hdet]; simp only [H, qshBlochHam_pi_div_two_zero_eq, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Complex.sub_im, Complex.add_im, Complex.mul_im,
    Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re,
    Complex.zero_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

private lemma exists_nonreal_root_of_even_quartic_im {b d : ℂ} (hbd : b.im ≠ 0 ∨ d.im ≠ 0) :
    ∃ E : ℂ,
      (Polynomial.X ^ 4 + Polynomial.C b * Polynomial.X ^ 2 + Polynomial.C d).IsRoot E ∧
        E.im ≠ 0 := by
  obtain ⟨δ, hδ⟩ := exists_complex_sq_eq (b ^ 2 - 4 * d)
  let w₁ : ℂ := (-b + δ) / 2; let w₂ : ℂ := (-b - δ) / 2
  have hw : ∃ w : ℂ, w ^ 2 + b * w + d = 0 ∧ w.im ≠ 0 := by
    by_cases h1 : w₁.im ≠ 0
    · refine ⟨w₁, ?_, h1⟩
      calc w₁ ^ 2 + b * w₁ + d = (δ * δ - (b ^ 2 - 4 * d)) / 4 := by dsimp [w₁]; ring
        _ = 0 := by rw [hδ, sub_self, zero_div]
    · by_cases h2 : w₂.im ≠ 0
      · refine ⟨w₂, ?_, h2⟩
        calc w₂ ^ 2 + b * w₂ + d = (δ * δ - (b ^ 2 - 4 * d)) / 4 := by dsimp [w₂]; ring
          _ = 0 := by rw [hδ, sub_self, zero_div]
      · exfalso; push Not at h1 h2
        have hsum : (w₁ + w₂).im = (-b).im := congrArg Complex.im (by dsimp [w₁, w₂]; ring)
        have hprod : (w₁ * w₂).im = d.im := congrArg Complex.im (by
          calc w₁ * w₂ = (b ^ 2 - δ * δ) / 4 := by dsimp [w₁, w₂]; ring
            _ = d := by rw [hδ]; ring)
        simp only [Complex.add_im, Complex.neg_im, Complex.mul_im, h1, h2] at hsum hprod
        exact hbd.elim (fun h ↦ h (by linarith)) (fun h ↦ h (by linarith))
  obtain ⟨w, hw_eq, hw_im⟩ := hw; obtain ⟨E, hE⟩ := exists_complex_sq_eq w
  refine ⟨E, ?_, fun him ↦ hw_im (by rw [← hE, Complex.mul_im, him]; ring)⟩
  simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, show E ^ 4 = (E * E) ^ 2 by ring,
    show E ^ 2 = E * E by ring, hE]; exact hw_eq

private def fin4BipartiteEquiv : Fin 4 ≃ (Fin 2 ⊕ Fin 2) where
  toFun | 0 => .inl 0 | 1 => .inr 0 | 2 => .inr 1 | 3 => .inl 1
  invFun | .inl 0 => 0 | .inl 1 => 3 | .inr 0 => 1 | .inr 1 => 2
  left_inv a := by fin_cases a <;> rfl
  right_inv a := by rcases a with a | a <;> fin_cases a <;> rfl

private lemma bipartite4_charpoly_eq (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℂ) A B 0).charpoly =
      Polynomial.X ^ 4 + Polynomial.C (-(A * B).trace) * Polynomial.X ^ 2 +
        Polynomial.C (A * B).det := by
  refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ)) (fun a b h ↦ by simpa using h) fun n ↦ ?_)
  let z : ℂ := ((n + 1 : ℕ) : ℂ)
  have hz_ne : z ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  change (Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℂ) A B 0).charpoly.eval z =
    (Polynomial.X ^ 4 + Polynomial.C (-(A * B).trace) * Polynomial.X ^ 2 +
      Polynomial.C (A * B).det).eval z
  rw [Matrix.eval_charpoly]
  have hsub : Matrix.scalar (Fin 2 ⊕ Fin 2) z -
      Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℂ) A B 0 =
      Matrix.fromBlocks (z • 1) (-A) (-B) (z • 1) := by
    ext (i | i) (j | j) <;> by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
  have hmul : Matrix.fromBlocks (z • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (-A) (-B) (z • 1) *
      Matrix.fromBlocks (z • 1) 0 B 1 =
      Matrix.fromBlocks ((z ^ 2) • 1 - A * B) (-A) 0 (z • 1) := by
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero,
      zero_add, neg_zero, neg_mul, smul_smul, sq, sub_eq_add_neg, neg_add_cancel]
  have hz_det : (z • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det ≠ 0 := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]; exact pow_ne_zero 2 hz_ne
  have hdet_blk : (Matrix.fromBlocks (z • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (-A) (-B)
      (z • 1)).det = ((z ^ 2) • 1 - A * B).det := by
    have h1 := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_one, mul_one] at h1
    exact mul_right_cancel₀ hz_det h1
  rw [hsub, hdet_blk, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.det_fin_two]
  norm_num; ring

/-- **Figure 1(b2) (Single QSH Bilayer Always Has Complex Bulk Spectrum at $\mathbf{k}^\star$)**:
For every $\gamma \ne 0$ and every parallel coupling $\mu \in \mathbb{R}$,
`qshBlochHam (Real.pi / 2) 0 1 1 γ μ` strictly possesses a non-real characteristic root. -/
theorem qshBlochHam_pi_div_two_zero_exists_nonreal_root {γ : ℝ} (hγ : γ ≠ 0) (μ : ℝ) :
    ∃ E : ℂ, (qshBlochHam (Real.pi / 2) 0 1 1 γ μ).charpoly.IsRoot E ∧ E.im ≠ 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℂ :=
    !![(2 + γ : ℂ) - Complex.I, (μ : ℂ); (μ : ℂ), (γ : ℂ) + Complex.I]
  let B : Matrix (Fin 2) (Fin 2) ℂ :=
    !![(2 - γ : ℂ) + Complex.I, (μ : ℂ); (μ : ℂ), (-γ : ℂ) - Complex.I]
  have hblk : Matrix.reindex fin4BipartiteEquiv fin4BipartiteEquiv
      (qshBlochHam (Real.pi / 2) 0 1 1 γ μ) = Matrix.fromBlocks 0 A B 0 := by
    rw [qshBlochHam_pi_div_two_zero_eq]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [fin4BipartiteEquiv, A, B]
  have hcp : (qshBlochHam (Real.pi / 2) 0 1 1 γ μ).charpoly =
      Polynomial.X ^ 4 + Polynomial.C (-(A * B).trace) * Polynomial.X ^ 2 +
        Polynomial.C (A * B).det := by
    rw [← Matrix.charpoly_reindex fin4BipartiteEquiv, hblk, bipartite4_charpoly_eq]
  have hdet_im : (A * B).det.im = -8 * γ := by
    rw [Matrix.det_mul, Matrix.det_fin_two_of, Matrix.det_fin_two_of]
    simp only [Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  obtain ⟨E, hE, him⟩ := exists_nonreal_root_of_even_quartic_im
    (b := -(A * B).trace) (d := (A * B).det)
    (Or.inr (by rw [hdet_im]; exact mul_ne_zero (by norm_num) hγ))
  exact ⟨E, by rwa [hcp], him⟩

private lemma block_charpoly_eq_mul {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Matrix α α ℂ) (D : Matrix β β ℂ) :
    (Matrix.fromBlocks A 0 0 D).charpoly = A.charpoly * D.charpoly := by
  rw [Matrix.charpoly, Matrix.charpoly, Matrix.charpoly,
    show (Matrix.fromBlocks A 0 0 D).charmatrix =
      Matrix.fromBlocks A.charmatrix 0 0 D.charmatrix by
    ext (i | i) (j | j) <;> (try by_cases hij : i = j <;> simp [Matrix.charmatrix, hij]) <;>
      simp [Matrix.charmatrix], Matrix.det_fromBlocks_zero₂₁]

private def fin8SplitEquiv : Fin 8 ≃ (Fin 4 ⊕ Fin 4) where
  toFun | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3
        | 4 => .inr 0 | 5 => .inr 1 | 6 => .inr 2 | 7 => .inr 3
  invFun | .inl 0 => 0 | .inl 1 => 1 | .inl 2 => 2 | .inl 3 => 3
         | .inr 0 => 4 | .inr 1 => 5 | .inr 2 => 6 | .inr 3 => 7
  left_inv a := by fin_cases a <;> rfl
  right_inv a := by rcases a with a | a <;> fin_cases a <;> rfl

/-- **Necessity of Nonzero Inter-QSH Coupling $\nu \ne 0$ (Fig. 1(c3), `arxiv_v3.tex:203`)**:
For every $\gamma \ne 0$ and every $\mu \in \mathbb{R}$, at $\nu = 0$ the $8 \times 8$ Bloch
Hamiltonian `stackedQshBlochHam (Real.pi / 2) 0 1 1 1 1 γ (-γ) μ 0` possesses non-real
eigenvalues. -/
theorem stackedQshBlochHam_pi_div_two_zero_nonreal_of_nu_zero {γ : ℝ} (hγ : γ ≠ 0) (μ : ℝ) :
    ∃ E : ℂ,
      (stackedQshBlochHam (Real.pi / 2) 0 1 1 1 1 γ (-γ) μ 0).charpoly.IsRoot E ∧ E.im ≠ 0 := by
  have hblk : Matrix.reindex fin8SplitEquiv fin8SplitEquiv
      (stackedQshBlochHam (Real.pi / 2) 0 1 1 1 1 γ (-γ) μ 0) =
      Matrix.fromBlocks (qshBlochHam (Real.pi / 2) 0 1 1 γ μ) 0 0
        (qshBlochHam (Real.pi / 2) 0 1 1 (-γ) μ) := by
    ext (i | i) (j | j)
    · fin_cases i <;> fin_cases j <;>
        simp [fin8SplitEquiv, stackedQshBlochHam_apply, stackCopyIdx_def, stackQshIdx_def]
    · fin_cases i <;> fin_cases j <;>
        simp [fin8SplitEquiv, stackedQshBlochHam_apply, stackCopyIdx_def]
    · fin_cases i <;> fin_cases j <;>
        simp [fin8SplitEquiv, stackedQshBlochHam_apply, stackCopyIdx_def]
    · fin_cases i <;> fin_cases j <;>
        simp [fin8SplitEquiv, stackedQshBlochHam_apply, stackCopyIdx_def, stackQshIdx_def]
  have hcp : (stackedQshBlochHam (Real.pi / 2) 0 1 1 1 1 γ (-γ) μ 0).charpoly =
      (qshBlochHam (Real.pi / 2) 0 1 1 γ μ).charpoly *
        (qshBlochHam (Real.pi / 2) 0 1 1 (-γ) μ).charpoly := by
    rw [← Matrix.charpoly_reindex fin8SplitEquiv, hblk, block_charpoly_eq_mul]
  obtain ⟨E, hE, him⟩ := qshBlochHam_pi_div_two_zero_exists_nonreal_root hγ μ
  exact ⟨E, by rw [Polynomial.IsRoot.def, hcp, Polynomial.eval_mul, hE.eq_zero, zero_mul], him⟩

private def pairOneFourEquiv : Fin 8 ≃ (Fin 4 ⊕ Fin 4) where
  toFun | 0 => .inl 0 | 1 => .inl 1 | 2 => .inr 0 | 3 => .inr 1
        | 4 => .inr 2 | 5 => .inr 3 | 6 => .inl 2 | 7 => .inl 3
  invFun | .inl 0 => 0 | .inl 1 => 1 | .inl 2 => 6 | .inl 3 => 7
         | .inr 0 => 2 | .inr 1 => 3 | .inr 2 => 4 | .inr 3 => 5
  left_inv a := by fin_cases a <;> rfl
  right_inv a := by rcases a with a | a <;> fin_cases a <;> rfl

/-- **Necessity of Nonzero Intra-QSH Coupling $\mu \ne 0$ (Fig. 1(c3), `arxiv_v3.tex:203`)**:
For every $\gamma \ne 0$ and every $\nu \in \mathbb{R}$, at $\mu = 0$ the $8 \times 8$ Bloch
Hamiltonian `stackedQshBlochHam (Real.pi / 2) 0 1 1 1 1 γ (-γ) 0 ν` possesses non-real
eigenvalues. -/
theorem stackedQshBlochHam_pi_div_two_zero_nonreal_of_mu_zero {γ : ℝ} (hγ : γ ≠ 0) (ν : ℝ) :
    ∃ E : ℂ,
      (stackedQshBlochHam (Real.pi / 2) 0 1 1 1 1 γ (-γ) 0 ν).charpoly.IsRoot E ∧ E.im ≠ 0 := by
  set H := stackedQshBlochHam (Real.pi / 2) 0 1 1 1 1 γ (-γ) 0 ν
  let B14 : Matrix (Fin 4) (Fin 4) ℂ :=
    !![0, (2 + γ - Complex.I : ℂ), (ν : ℂ), 0; (2 - γ + Complex.I : ℂ), 0, 0, (ν : ℂ);
       (ν : ℂ), 0, 0, (γ - Complex.I : ℂ); 0, (ν : ℂ), (-γ + Complex.I : ℂ), 0]
  let B23 : Matrix (Fin 4) (Fin 4) ℂ :=
    !![0, (-γ - Complex.I : ℂ), (ν : ℂ), 0; (γ + Complex.I : ℂ), 0, 0, (ν : ℂ);
       (ν : ℂ), 0, 0, (2 - γ - Complex.I : ℂ); 0, (ν : ℂ), (2 + γ + Complex.I : ℂ), 0]
  have hblk : Matrix.reindex pairOneFourEquiv pairOneFourEquiv H =
      Matrix.fromBlocks B14 0 0 B23 := by
    have hq1 := qshBlochHam_pi_div_two_zero_eq γ 0
    have hq2 := qshBlochHam_pi_div_two_zero_eq (-γ) 0
    ext (i | i) (j | j)
    · fin_cases i <;> fin_cases j <;>
        simp [-qshBlochHam_apply, H, pairOneFourEquiv, stackedQshBlochHam_apply,
          stackCopyIdx_def, stackQshIdx_def, stackChernIdx_def, stackSpinIdx_def, hq1, hq2, B14]
    · fin_cases i <;> fin_cases j <;>
        simp [-qshBlochHam_apply, H, pairOneFourEquiv, stackedQshBlochHam_apply,
          stackCopyIdx_def, stackQshIdx_def, stackChernIdx_def, stackSpinIdx_def, hq1, hq2]
    · fin_cases i <;> fin_cases j <;>
        simp [-qshBlochHam_apply, H, pairOneFourEquiv, stackedQshBlochHam_apply,
          stackCopyIdx_def, stackQshIdx_def, stackChernIdx_def, stackSpinIdx_def, hq1, hq2]
    · fin_cases i <;> fin_cases j <;>
        simp [-qshBlochHam_apply, H, pairOneFourEquiv, stackedQshBlochHam_apply,
          stackCopyIdx_def, stackQshIdx_def, stackChernIdx_def, stackSpinIdx_def, hq1, hq2, B23,
          sub_eq_add_neg]
  have hcp : H.charpoly = B14.charpoly * B23.charpoly := by
    rw [← Matrix.charpoly_reindex pairOneFourEquiv, hblk, block_charpoly_eq_mul]
  let A₁ : Matrix (Fin 2) (Fin 2) ℂ :=
    !![(2 + γ - Complex.I : ℂ), (ν : ℂ); (ν : ℂ), (-γ + Complex.I : ℂ)]
  let B₁ : Matrix (Fin 2) (Fin 2) ℂ :=
    !![(2 - γ + Complex.I : ℂ), (ν : ℂ); (ν : ℂ), (γ - Complex.I : ℂ)]
  have hblk14 : Matrix.reindex fin4BipartiteEquiv fin4BipartiteEquiv B14 =
      Matrix.fromBlocks 0 A₁ B₁ 0 := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [fin4BipartiteEquiv, B14, A₁, B₁]
  have hcp14 : B14.charpoly =
      Polynomial.X ^ 4 + Polynomial.C (-(A₁ * B₁).trace) * Polynomial.X ^ 2 +
        Polynomial.C (A₁ * B₁).det := by
    rw [← Matrix.charpoly_reindex fin4BipartiteEquiv, hblk14, bipartite4_charpoly_eq]
  have htr_im : (-(A₁ * B₁).trace).im = -4 * γ := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, A₁, B₁,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Complex.neg_im, Complex.add_im, Complex.mul_im, Complex.sub_im, Complex.sub_re,
      Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  obtain ⟨E, hE, him⟩ := exists_nonreal_root_of_even_quartic_im
    (b := -(A₁ * B₁).trace) (d := (A₁ * B₁).det)
    (Or.inl (by rw [htr_im]; exact mul_ne_zero (by norm_num) hγ))
  exact ⟨E, by rw [Polynomial.IsRoot.def, hcp, Polynomial.eval_mul,
    (by rw [hcp14]; exact hE : B14.charpoly.IsRoot E).eq_zero, zero_mul], him⟩

end DecoupledNonreality

end Papers.arxiv_2507_17295
